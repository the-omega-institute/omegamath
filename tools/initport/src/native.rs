use super::*;
use build::{Inventory, files, has, reachable};
use omega_audit::Graph;
use rayon::prelude::*;
use regex::Regex;

// verus-boundary 69a86ab5f3480f10bdb5ec887b5b2817020e0e3b074cd4e2a4fa3e76de09783d Match Lean C symbol definitions in generated translation units
pub fn macro_entry(source: &str, name: &str) -> Result<String> {
    let re = Regex::new(&format!(
        r"(?m)^LEAN_EXPORT (?:lean_object\*|lean_obj_res) ((?:l_|lp_\w+_)Omega_Lean_Macro_{name})\([^;\n]*\)[ \t]*\{{"
    ))?;
    let names = re
        .captures_iter(source)
        .map(|c| c[1].to_owned())
        .collect::<Vec<_>>();
    ensure!(
        names.len() == 1,
        "expected one native definition for Lean.Macro.{name}, found {names:?}"
    );
    Ok(names[0].clone())
}
// verus-boundary f3577b71b000c438955a30259a3b870d8e82b7aa8f68c1696d4ec89682357816 Read native C initializer names from the compiler output
fn suffix(source: &Path) -> Result<Option<String>> {
    let re = Regex::new(
        r"(?m)^LEAN_EXPORT lean_object\* runtime_initialize_(\w+)\(uint8_t builtin\) \{",
    )?;
    Ok(re
        .captures(&fs::read_to_string(source)?)
        .map(|c| c[1].to_owned()))
}
// verus-boundary f960ca79b2d80f5f7bf70d0b956897f7b0ccc99635df6f2c80fc575b3fbe981f Compile one generated C file using leanc
fn object(source: &Path, obj: &Path) -> Result<()> {
    fs::create_dir_all(obj.parent().unwrap())?;
    cmd!(
        "leanc",
        "-DLEAN_EXPORTING",
        "-I",
        HERE,
        "-c",
        source,
        "-o",
        obj
    )
    .run()
}
// verus-boundary 745dc92bc8db6e58adc9b0cd3610be0e78f867d0df8aa17399a58f0b0f224498 Emit and link dispatch code for native Lean initializers
fn link(out: &Path, dir: &Path, parts: &[PathBuf]) -> Result<()> {
    fs::create_dir_all(dir)?;
    let phases = ["runtime_initialize_", "meta_initialize_", "initialize_"];
    let base = suffix(&parts[0])?.context("missing native initializer")?;
    let mut objects = vec![];
    let mut dispatch = String::from("#include <lean/lean.h>\n");
    for (i, part) in parts.iter().enumerate() {
        ensure!(
            suffix(part)?.as_ref() == Some(&base),
            "inconsistent native module initializers in {parts:?}"
        );
        let mut call = cmd!(
            "leanc",
            "-DLEAN_EXPORTING",
            "-I",
            HERE,
            "-I",
            part.parent().unwrap()
        );
        for phase in phases {
            let renamed = format!("omega_part_{i}_{phase}{base}");
            call.arg(format!("-D{phase}{base}={renamed}"));
            dispatch += &format!("extern lean_obj_res {renamed}(uint8_t);\n");
        }
        let obj = dir.join(format!("{i}.o"));
        call.arg("-c").arg(part).arg("-o").arg(&obj).run()?;
        objects.push(obj);
    }
    let last = parts.len() - 1;
    for phase in phases {
        let name = format!("{phase}{base}");
        dispatch += &format!(
            "LEAN_EXPORT lean_obj_res {name}(uint8_t builtin) {{\n  lean_obj_res result;\n"
        );
        for i in 0..last {
            dispatch += &format!(
                "  result = omega_part_{i}_{name}(builtin);\n  if (lean_io_result_is_error(result)) return result;\n  lean_dec_ref(result);\n"
            );
        }
        dispatch += &format!("  return omega_part_{last}_{name}(builtin);\n}}\n");
    }
    fs::write(dir.join("init.c"), dispatch)?;
    let init = dir.join("init.o");
    object(&dir.join("init.c"), &init)?;
    let combined = dir.join("combined.o");
    cmd!("ld", "-r", "-o", &combined)
        .args(objects)
        .arg(init)
        .run()?;
    fs::create_dir_all(out.parent().unwrap())?;
    fs::rename(combined, out)?;
    Ok(())
}

struct Native<'a> {
    stage: &'a Path,
    lib: PathBuf,
    native: PathBuf,
    inv: &'a Inventory,
    graph: &'a Graph,
    selected: Set<String>,
    seeds: Set<String>,
    modes: Map<String, &'static str>,
    adapters: Map<String, (PathBuf, PathBuf)>,
    objects: Map<String, PathBuf>,
}
impl Native<'_> {
    // verus-boundary 9833df30edd211ac20ade711e553055433448d0f55b5013c508cb2eb8e95cecf Compile the selected Lean consumer to C or olean artifacts
    fn strict(&self, tool: &str, c: Option<&Path>, olean: Option<&Path>) -> Result<()> {
        let mut call = cmd!("lean", "-R", STRICT);
        if let Some(c) = c {
            call.arg("-c").arg(c);
        }
        if let Some(o) = olean {
            call.arg("-o").arg(o);
        }
        call.arg(Path::new(STRICT).join(format!("{tool}Consumer.lean")))
            .env("LEAN_PATH", &self.lib)
            .run()
    }
    // verus-boundary 3b1fd005e18b5a9c11fe3eeb047a9024e054227dfa2fe953213c2f274df51538 Read source and check compiler rejection diagnostics for unsafe declarations
    fn reject_safe(&self, tool: &str, unsafe_names: &str) -> Result<()> {
        let source = fs::read_to_string(Path::new(STRICT).join(format!("{tool}Consumer.lean")))?
            .replace("public unsafe def", "public def");
        let result = cmd!("lean", "--stdin")
            .env("LEAN_PATH", &self.lib)
            .input(source)
            .output()?;
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&result.stdout),
            String::from_utf8_lossy(&result.stderr)
        );
        for name in unsafe_names.split_whitespace() {
            ensure!(
                !result.status.success()
                    && text.contains(&format!("uses unsafe declaration 'Omega.{name}'")),
                "safe client did not reject Omega.{name}: {text}"
            );
        }
        Ok(())
    }
    // verus-boundary 5b5d6f16a7de3ddba75375aa489aaef9090fb9959f92282e19ca6e4b54bad781 Compile, link and run a native consumer
    fn check(&self, tool: &str, stem: &str, inputs: &[PathBuf]) -> Result<()> {
        let c = self.stage.join(format!("{stem}-consumer.c"));
        self.strict(tool, Some(&c), None)?;
        let app = self.stage.join(format!("check-{stem}"));
        cmd!("leanc", "-I", HERE, c)
            .args(inputs)
            .arg(here(&format!("consumers/{stem}_consumer.c")))
            .arg("-o")
            .arg(&app)
            .run()?;
        let mut call = Call::new(app);
        if tool == "Thunk" {
            call.timeout = Some(30);
        }
        call.run()
    }
    // verus-boundary f9ae621bba9ced9e062047f9ae98409e5812a10971de1d717728721fc1e77fbe Invoke Lean runtime bridge emitters and compile native objects
    fn install(&self, tool: &str, stem: &str) -> Result<Vec<PathBuf>> {
        let c = self.stage.join(format!("{stem}.c"));
        let mut call = helper(false, &format!("{tool}Native"));
        call.arg(&self.lib);
        if tool == "Task" {
            call.arg(self.stage.join("raw-task.c"));
        }
        call.arg(&c).run()?;
        if !c.is_file() {
            return Ok(vec![]);
        }
        fs::create_dir_all(&self.native)?;
        let obj = self.native.join(format!("{stem}.o"));
        let mut objects = vec![obj.clone()];
        if tool == "Promise" {
            cmd!(
                "lean",
                "-R",
                HERE,
                "-c",
                self.stage.join("promise-result-d.c"),
                here("PromiseResultD.lean")
            )
            .run()?;
            let pinned = self.native.join("promise-result-d.o");
            cmd!(
                "leanc",
                "-DLEAN_EXPORTING",
                "-I",
                self.stage,
                "-c",
                here("promise_result_d.c"),
                "-o",
                &pinned
            )
            .run()?;
            objects.push(pinned);
        }
        if tool == "TypeName" {
            cmd!("leanc", "-fPIC", "-c", c, "-o", &obj).run()?;
        } else {
            object(&c, &obj)?;
        }
        Ok(objects)
    }
    // verus-boundary 79b5e8e8887e7a16e82e17f0797d35f689fc5d24865b71e20ae271980870f2e1 Produce an interpreter shim and the matching Lake command
    fn interpreter(&self, dir: &Path, adapter: &str, consumer: &str) -> Result<Call> {
        let source = dir.join("extern.c");
        helper(false, &format!("{adapter}Native"))
            .arg("--interpreter")
            .arg(&self.lib)
            .arg(&source)
            .run()?;
        let shim = dir.join(format!("extern{}", std::env::consts::DLL_SUFFIX));
        cmd!(
            "leanc",
            "-shared",
            "-fPIC",
            "-DLEAN_EXPORTING",
            "-I",
            HERE,
            source,
            "-o",
            &shim
        )
        .run()?;
        Ok(cmd!(
            "lake",
            "env",
            "lean",
            format!("--load-dynlib={}", shim.display()),
            "--run",
            here(&format!("consumers/{consumer}IRConsumer.lean")),
            &self.lib,
            dir
        ))
    }
    // verus-boundary 520321cc082d5681c64378ef11b6aacf156096eb704fec25d7c9c082f42feb9d Generate and run packaged IR consumers
    fn ir(&self, adapter: &str, consumer: &str) -> Result<()> {
        let dir = self.stage.join(format!("{consumer}-ir"));
        fs::create_dir(&dir)?;
        let mut call = self.interpreter(&dir, adapter, consumer)?;
        self.strict(
            consumer,
            None,
            Some(&dir.join(format!("{consumer}Consumer.olean"))),
        )?;
        call.run()
    }
    // verus-boundary e7aaa3267aa1d25d40788fadd48ee01763e8e8a66d9537432a46bb568402d9e7 Run native and interpreter filesystem clients in temporary UTF-8 directories
    fn paths(&self, path: &Path) -> Result<()> {
        let dir = self.stage.join("path-io-check");
        fs::create_dir(&dir)?;
        let c = dir.join("consumer.c");
        self.strict("PathIO", Some(&c), Some(&dir.join("PathIOConsumer.olean")))?;
        let app = dir.join("consumer");
        let mut compile = Call::new("leanc");
        if has(self.inv, "Init.System.IO", "IO.FS.Handle.readBinToEndInto") {
            compile.arg("-DOMEGA_TEST_READ_INTO");
        }
        compile.arg("-I").arg(HERE).arg(c).arg(path);
        let io = self.native.join("task_io.o");
        if io.is_file() {
            compile.arg(io);
        }
        compile
            .arg(here("consumers/path_io_consumer.c"))
            .arg("-o")
            .arg(&app)
            .run()?;
        for (i, mut call) in [Call::new(app), self.interpreter(&dir, "PathIO", "PathIO")?]
            .into_iter()
            .enumerate()
        {
            let root = dir.join(i.to_string());
            fs::create_dir(&root)?;
            fs::write(root.join("文件"), b"fixture")?;
            call.command.env_remove("OMEGA_PATH_TEST_ABSENT");
            call.env("OMEGA_PATH_TEST_VALUE", "héλ界")
                .args(["旧-λ", "新-é", "文件", "链接"].map(|n| root.join(n)))
                .arg(&root)
                .run()?;
            ensure!(
                fs::read_dir(root)?.next().is_none(),
                "path consumer left a directory or file behind"
            );
        }
        Ok(())
    }
    // verus-boundary bae9930b76fa988fa8b77c703946ec1dbb8fdbeaaec5567d454e8481a714156f Install runtime objects and exercise state, task, promise and filesystem clients
    fn state(&self) -> Result<()> {
        let inv = self.inv;
        let st = "Init.System.ST";
        let io = "Init.System.IO";
        for (owner, tool, stem, required) in [
            (
                "Init.Core",
                "Task",
                "task",
                "Task.spawn Task.map Task.bind Task.get Task.pure Task.Priority.default Task.Priority.max Task.Priority.dedicated",
            ),
            (
                "Init.Dynamic",
                "TypeName",
                "type_name",
                "TypeName.mk TypeName.typeName",
            ),
            (
                st,
                "Reference",
                "reference",
                "ST.Prim.mkRef ST.mkRef ST.Ref.swap ST.Ref.set ST.Ref.ptrEq",
            ),
            ("Init.Data.Random", "Random", "random-state", ""),
            (
                "Init.Control.StateRef",
                "StateRef",
                "state_ref",
                "StateRefT'.set",
            ),
            (
                io,
                "TaskIO",
                "task_io",
                "IO.getTaskState IO.hasFinished IO.wait IO.waitAny IO.waitAny' IO.cancel IO.checkCanceled",
            ),
            (
                io,
                "PathIO",
                "path_io",
                "IO.getEnv IO.FS.createDir IO.FS.removeDir IO.FS.removeFile IO.FS.rename IO.FS.hardLink IO.FS.realPath IO.FS.createTempDir IO.appPath IO.currentDir IO.Process.getCurrentDir IO.Process.setCurrentDir System.FilePath.readDir IO.FS.Handle.mk IO.FS.Handle.lock IO.FS.Handle.tryLock IO.FS.Handle.unlock IO.FS.Handle.isTty IO.FS.Handle.flush IO.FS.Handle.rewind IO.FS.Handle.truncate IO.FS.Handle.read IO.FS.Handle.write IO.FS.Handle.getLine IO.FS.Handle.putStr",
            ),
            (
                "Init.System.Promise",
                "Promise",
                "promise",
                "IO.Promise.new IO.Promise.resolve IO.Promise.isResolved IO.Promise.result? IO.Promise.resultD",
            ),
        ] {
            if !self.graph.contains_key(&format!("Omega{owner}")) {
                continue;
            }
            let mut inputs = self.install(
                tool,
                if tool == "TypeName" {
                    "type-name"
                } else {
                    stem
                },
            )?;
            let ready = match tool {
                "Random" => false,
                "StateRef" => {
                    inputs.push(self.native.join("reference.o"));
                    inputs.len() > 1 && has(inv, st, "ST.mkRef ST.Ref.set ST.Ref.swap")
                }
                "TaskIO" => ["BaseIO", "EIO", "IO"].iter().all(|ns| {
                    ["asTask", "mapTask", "bindTask", "chainTask", "mapTasks"]
                        .iter()
                        .all(|op| has(inv, io, &format!("{ns}.{op}")))
                }),
                "Promise" => {
                    inputs.push(self.stage.join("raw-task.c"));
                    inputs.len() > 1
                        && has(inv, "Init.Core", "Task.pure Task.get Task.map Task.bind")
                }
                _ => true,
            };
            if ready && !inputs.is_empty() && has(inv, owner, required) {
                if tool == "PathIO" {
                    self.paths(&inputs[0])?;
                } else {
                    self.check(tool, stem, &inputs)?;
                }
                if tool == "TypeName" {
                    self.reject_safe(tool, "TypeName.mk")?;
                }
            }
            if tool == "Reference" {
                let obj = [self.native.join("reference.o")];
                if has(inv, st, "ST.Prim.Ref.put ST.Ref.put") {
                    self.check("ReferencePut", "ref_put", &obj)?;
                    self.reject_safe("ReferencePut", "ST.Prim.Ref.put ST.Ref.put")?;
                }
                if has(inv, st, "ST.Prim.Ref.modifyUnsafe") {
                    self.check("ReferenceModify", "ref_modify", &obj)?;
                }
                if has(
                    inv,
                    st,
                    "Void.mk ST.pure ST.bind EST.pure EST.bind EST.throw EST.tryCatch runST runEST EST.Out.ok.elim EST.Out.error.elim instMonadST instMonadEST instMonadExceptOfEST instMonadAttachST instMonadAttachEST instInhabitedST instInhabitedEST instMonadFinallyST instMonadFinallyEST instMonadLiftSTEST",
                ) {
                    self.check("PureState", "pure_state", &obj)?;
                    self.ir("Reference", "PureState")?;
                }
            }
        }
        Ok(())
    }
    // verus-boundary 060b3fc7d075b9ec1262b60093c61d782706acae0005e8e368b55fe2d00650b2 Resolve compiler-generated seed C file paths
    fn seed_file(&self, owner: &str) -> PathBuf {
        module(&self.stage.join("seed-native"), owner, "c")
    }
    // verus-boundary d213d5b9bd8fd320d962c1e089740cf5cb8be3bca1c33eed861f2887ddde9a73 Invoke literal and macro emitters and combine the resulting native objects
    fn generate(&mut self) -> Result<Vec<PathBuf>> {
        let stage = self.stage;

        let mut string_sources = vec![];
        for (owner, stem) in [
            ("OmegaInit.Prelude", "literal"),
            ("OmegaInit.Data.String.Bootstrap", "string-bootstrap"),
            ("OmegaInit.Data.String.Defs", "string-defs"),
            ("OmegaInit.Data.String.Basic", "string-list"),
        ] {
            if !self.selected.contains(owner) {
                continue;
            }
            let c = stage.join(format!("{stem}.c"));
            helper(false, "LiteralNative")
                .env("LEAN_ABORT_ON_PANIC", "1")
                .arg(&self.lib)
                .arg(&c)
                .arg(owner)
                .run()?;
            if c.is_file() {
                object(&c, &self.native.join(format!("{stem}.o")))?;
                string_sources.push(c);
                if !self.seeds.contains(owner) {
                    self.modes.insert(owner.into(), "mixed=");
                }
            }
        }
        for (owner, file) in [
            ("OmegaInit.Data.Random", "random-state.c"),
            ("OmegaInit.Dynamic", "type-name.c"),
        ] {
            if stage.join(file).is_file() {
                self.modes.insert(owner.into(), "mixed=");
            }
        }
        if self.selected.contains("OmegaInit.Prelude") {
            self.emit(&["layouts=OmegaInit.Prelude".into()])?;
            let mac = stage.join("macro-methods.c");
            helper(false, "MacroMethodsNative")
                .arg(&self.lib)
                .arg(&mac)
                .env("LEAN_ABORT_ON_PANIC", "1")
                .run()?;
            if mac.is_file() {
                let client = stage.join("macro-methods-consumer.c");
                self.strict("MacroMethods", Some(&client), None)?;
                let app = stage.join("check-macro-methods");
                let source = fs::read_to_string(&mac)?;
                let mut call = Call::new("leanc");
                for (which, flag) in [("getMethodsImp", "GET"), ("mkMethodsImp", "MK")] {
                    if has(self.inv, "Init.Prelude", &format!("Lean.Macro.{which}")) {
                        call.arg(format!(
                            "-DOMEGA_MACRO_{flag}_METHODS_IMP={}",
                            macro_entry(&source, which)?
                        ));
                    }
                }
                call.arg(&mac)
                    .arg(client)
                    .arg(here("consumers/macro_methods_consumer.c"))
                    .arg("-o")
                    .arg(&app)
                    .run()?;
                Call::new(app).run()?;
                let literal = stage.join("literal.c");
                if literal.is_file() {
                    link(
                        &self.native.join("literal.o"),
                        &stage.join("prelude-bridges"),
                        &[literal, mac],
                    )?;
                } else {
                    object(&mac, &self.native.join("macro-methods.o"))?;
                }
            }
        }

        Ok(string_sources)
    }
    // verus-boundary 4c98c4c9c1c79f78c1c019e4a90c9dc311cc829f5ab57751f2338ac8359aa74e Run batched GeneratedNative.lean requests
    fn emit(&self, pending: &[String]) -> Result<()> {
        if !pending.is_empty() {
            helper(false, "GeneratedNative")
                .arg(&self.lib)
                .arg(self.stage.join("generated-native"))
                .args(pending)
                .env("LEAN_ABORT_ON_PANIC", "1")
                .run()?;
        }
        Ok(())
    }
    // verus-boundary 3877d421a608675dd4796bf1f1ce2e1c29a2b7ed318175e55b4a0b2a14ffd296 Combine seed and generated C objects with matching initializers
    fn compile_owner(&self, source: &Path) -> Result<(String, PathBuf)> {
        let relative = source.strip_prefix(self.stage.join("generated-native"))?;
        let owner = relative
            .with_extension("")
            .to_string_lossy()
            .replace('/', ".");
        let mut obj = self
            .native
            .join("generated")
            .join(relative)
            .with_extension("o");
        if self.modes.get(&owner) == Some(&"mixed=") {
            let mut parts = Vec::new();
            if self.seeds.contains(&owner) {
                parts.push(self.seed_file(&owner));
            }
            if let Some((adapter, target)) = suffix(source)?.and_then(|key| self.adapters.get(&key))
            {
                obj = target.clone();
                parts.push(adapter.clone());
                let mac = self.stage.join("macro-methods.c");
                if owner == "OmegaInit.Prelude"
                    && *adapter == self.stage.join("literal.c")
                    && mac.is_file()
                {
                    parts.push(mac);
                }
            }
            parts.push(source.to_owned());
            link(&obj, &self.stage.join("mixed-native").join(&owner), &parts)?;
        } else {
            object(source, &obj)?;
        }
        Ok((owner, obj))
    }
    // verus-boundary a9bfaf0491c0599a9731fde96c675bf60291dec8a7f717e7fff5c98530ff88e3 Resolve native object paths and recompile missing dependencies from seed files
    fn inputs(&self, deps: &Set<String>) -> Result<Vec<PathBuf>> {
        let mut objects = Vec::new();
        for owner in deps {
            if let Some(obj) = self.objects.get(owner) {
                objects.push(obj.clone());
                continue;
            }
            let key = owner.replace('.', "_");
            let mut candidates = self
                .adapters
                .iter()
                .filter(|(k, _)| **k == key || k.ends_with(&format!("_{key}")));
            if let Some((_, (_, obj))) = candidates.next() {
                ensure!(
                    candidates.next().is_none(),
                    "multiple native adapters for {owner}"
                );
                objects.push(obj.clone());
            } else {
                let c = self.seed_file(owner);
                ensure!(c.is_file(), "missing native dependency {owner}");
                let obj = module(&self.stage.join("original-native"), owner, "o");
                object(&c, &obj)?;
                objects.push(obj);
            }
        }
        Ok(objects)
    }
    // verus-boundary 3e9eb8312b2d97323db3eb0991df842c3a29261047cc6de3a04647a372ac57a0 Inspect module sets and seed paths for check_native
    fn available(&self, enabled: bool, owner: &str, deps: &Set<String>) -> bool {
        policy::check_native(
            enabled,
            self.selected.contains(owner),
            deps.is_subset(&self.selected),
            deps.intersection(&self.seeds)
                .any(|d| !self.seed_file(d).is_file()),
        )
    }
    // verus-boundary c997b23aaa98b66824407efafce41944ab58b904efab2a6bb4ecd7c6624b1ff6 Link native observers and inspect unsafe Lean diagnostics
    fn observations(&self) -> Result<()> {
        let inv = self.inv;
        let util = "Init.Util";
        let share = "Init.ShareCommon";
        let prelude = "Init.Prelude";
        let arr = "Init.Data.Array.Basic";
        let io = "Init.System.IO";
        for (owner, tool, stem, names, reject) in [
            (
                arr,
                "BorrowedArray",
                "borrowed_array",
                "Array.ugetBorrowed",
                "",
            ),
            (
                "Init.Core",
                "Thunk",
                "thunk",
                "Thunk.mk Thunk.pure Thunk.get Thunk.map Thunk.bind Thunk.fn Thunk.fnImpl instInhabitedThunk",
                "",
            ),
            (
                prelude,
                "SyntaxArray",
                "syntaxarray",
                "Lean.TSyntaxArray.mkImpl Lean.TSyntaxArray.rawImpl",
                "Lean.TSyntaxArray.mkImpl Lean.TSyntaxArray.rawImpl",
            ),
            (
                arr,
                "UnsafeArrayMap",
                "unsafearraymap",
                "Array.mapMUnsafe Array.mapFinIdxMUnsafe",
                "Array.mapMUnsafe Array.mapFinIdxMUnsafe",
            ),
            (
                "Init.Dynamic",
                "DynamicValue",
                "dynamicvalue",
                "TypeName.mk Dynamic.mk Dynamic.typeName Dynamic.get?",
                "",
            ),
            (
                io,
                "Persistent",
                "persistent",
                "Runtime.markPersistent",
                "Runtime.markPersistent",
            ),
            (util, "Address", "address", "ptrAddrUnsafe", "ptrAddrUnsafe"),
            (
                util,
                "Exclusive",
                "exclusive",
                "isExclusiveUnsafe",
                "isExclusiveUnsafe",
            ),
            (
                util,
                "AddressCallback",
                "addresscallback",
                "withPtrAddrUnsafe",
                "withPtrAddrUnsafe",
            ),
            (util, "ListPointer", "listpointer", "ptrEqList", "ptrEqList"),
            (
                share,
                "PointerHash",
                "pointerhash",
                "ShareCommon.Object.ptrHash",
                "ShareCommon.Object.ptrHash",
            ),
            (
                share,
                "SharedPointer",
                "sharedpointer",
                "ShareCommon.Object.ptrEq",
                "ShareCommon.Object.ptrEq",
            ),
            (
                util,
                "PointerComparison",
                "pointercomparison",
                "ptrEq withPtrEqUnsafe",
                "ptrEq withPtrEqUnsafe",
            ),
            (util, "GuardedPointer", "guardedpointer", "withPtrEq", ""),
            (
                io,
                "EffectRun",
                "effectrun",
                "unsafeBaseIO unsafeEIO unsafeIO",
                "unsafeBaseIO unsafeEIO unsafeIO",
            ),
            (
                share,
                "ShareCommon",
                "share_common",
                "ShareCommon.StateFactory.mk ShareCommon.State.mk ShareCommon.State.shareCommon ShareCommonM.run",
                "",
            ),
            (
                share,
                "ShareObject",
                "share_object",
                "ShareCommon.Object.eq ShareCommon.Object.hash",
                "",
            ),
        ] {
            if !has(inv, owner, names)
                || tool == "BorrowedArray"
                    && !has(
                        inv,
                        prelude,
                        "Array.getInternalBorrowed Array.get!InternalBorrowed",
                    )
            {
                continue;
            }
            let sharing = matches!(tool, "ShareObject" | "ShareCommon");
            if sharing && !self.stage.join("share_common.c").is_file() {
                continue;
            }
            let root = format!("Omega{owner}");
            let deps = reachable(self.graph, &[&root]);
            if !self.available(true, &root, &deps) {
                if sharing {
                    self.ir("ShareCommon", tool)?;
                }
                continue;
            }
            self.check(tool, stem, &self.inputs(&deps)?)?;
            if !reject.is_empty() {
                self.reject_safe(tool, reject)?;
            }
            if tool == "EffectRun" {
                let oracle = self.stage.join("effect-oracle");
                fs::create_dir(&oracle)?;
                let client = oracle.join("EffectRunConsumer.lean");
                fs::write(
                    &client,
                    fs::read_to_string(Path::new(STRICT).join("EffectRunConsumer.lean"))?
                        .replace("OmegaInit.", "Init.")
                        .replace("Omega.", ""),
                )?;
                let c = oracle.join("consumer.c");
                let app = oracle.join("check");
                cmd!("lean", "-R", oracle, "-c", &c, client).run()?;
                cmd!(
                    "leanc",
                    c,
                    here("consumers/effectrun_consumer.c"),
                    "-o",
                    &app
                )
                .run()?;
                Call::new(app).run()?;
            }
        }
        Ok(())
    }
    // verus-boundary 39a5776bdde6c92a9539ae3f1806cca35a3b6b2f79c67b9ccfaa17194ec3d2d7 Compare native and strict linearity observer subprocess results
    fn marks(&self, kind: &str, stem: &str, inputs: &[PathBuf]) -> Result<()> {
        let c = self.stage.join(format!("{stem}-mark-consumer.c"));
        self.strict(kind, Some(&c), None)?;
        let app = self.stage.join(format!("check-{stem}-mark"));
        cmd!(
            "leanc",
            "-I",
            HERE,
            c,
            here(&format!("consumers/{stem}_mark_consumer.c"))
        )
        .args(inputs)
        .arg("-o")
        .arg(&app)
        .run()?;
        let mut operations = vec![
            "mark",
            "remark",
            "propagate",
            "propagate-fresh",
            "propagate-unmarked",
            "push",
        ];
        if stem == "byte" {
            operations.extend(["set", "set-out", "copy", "text"]);
        }
        for value in ["", "hé中"] {
            for abort in [false, true] {
                for op in &operations {
                    for prefix in ["", "shared-"] {
                        let run = |variant: &str| {
                            let mut call = cmd!(&app, variant, format!("{prefix}{op}"), value);
                            if abort {
                                call.env("LEAN_ABORT_ON_NONLINEAR", "1");
                            } else {
                                call.command.env_remove("LEAN_ABORT_ON_NONLINEAR");
                            }
                            call.output()
                        };
                        let a = run("native")?;
                        let b = run("strict")?;
                        ensure!(
                            policy::matching_observation(
                                a.status == b.status,
                                a.stdout == b.stdout,
                                a.status.success(),
                                abort,
                                !prefix.is_empty(),
                                matches!(*op, "remark" | "propagate" | "push" | "set" | "copy")
                            ),
                            "{stem} {prefix}{op} {value:?} abort={abort} differs: {a:?} / {b:?}"
                        );
                    }
                }
            }
        }
        Ok(())
    }
    // verus-boundary a628b814e73d2e64c154f3225a7a65e50c145a77207c365954e74ea56fd46790 Compile UTF-8 string bridges and execute Lean interpreter clients
    fn strings(&self, sources: &[PathBuf]) -> Result<()> {
        let inv = self.inv;
        let boot = "Init.Data.String.Bootstrap";
        let defs = "Init.Data.String.Defs";
        let basic = "Init.Data.String.Basic";
        let prelude = "Init.Prelude";
        let deps = reachable(self.graph, &["OmegaInit.Data.String.Defs"]);
        let string = has(inv, defs, "String.markLinear String.propagateMark")
            && has(inv, boot, "String.push");
        let byte = has(
            inv,
            "Init.Data.ByteArray.Basic",
            "ByteArray.markLinear ByteArray.propagateMark ByteArray.set! ByteArray.copySlice",
        ) && has(inv, prelude, "ByteArray.push String.ofByteArray")
            && has(inv, defs, "String.toUTF8");
        if self.available(string || byte, "OmegaInit.Data.String.Defs", &deps) {
            let inputs = self.inputs(&deps)?;
            if string {
                self.marks("StringMark", "string", &inputs)?;
            }
            if byte {
                self.marks("ByteMark", "byte", &inputs)?;
            }
        }
        if sources.len() == 4
            && has(
                inv,
                boot,
                "String.push String.mk String.Internal.length String.Internal.extract String.Internal.append",
            )
            && has(inv, defs, "String.append String.toUTF8")
            && has(
                inv,
                prelude,
                "String.ofList String.utf8ByteSize String.toByteArray String.decEq String.hash",
            )
            && has(
                inv,
                basic,
                "String.toList String.data String.decidableLT ByteArray.validateUTF8 String.Pos.Raw.get String.Pos.Raw.next String.Pos.Raw.prev String.Pos.Raw.atEnd String.Pos.Raw.isValid",
            )
        {
            let c = self.stage.join("string-list-consumer.c");
            self.strict(
                "StringList",
                Some(&c),
                Some(&self.stage.join("StringListConsumer.olean")),
            )?;
            let deps = reachable(self.graph, &["OmegaInit.Data.String.Basic"]);
            let complete = deps
                .intersection(&self.seeds)
                .all(|d| self.seed_file(d).is_file());
            let inputs = if complete {
                self.inputs(&deps)?
            } else {
                sources.to_vec()
            };
            let app = self.stage.join("check-string-list");
            cmd!(
                "leanc",
                "-I",
                HERE,
                c,
                here("consumers/string_list_consumer.c")
            )
            .args(&inputs)
            .arg("-o")
            .arg(&app)
            .run()?;
            Call::new(app).run()?;
            let shim = self
                .stage
                .join(format!("string-extern{}", std::env::consts::DLL_SUFFIX));
            let decode = complete
                && has(inv, basic, "ByteArray.utf8Decode? String.Pos.Raw.get?")
                && has(
                    inv,
                    "Init.Data.String.Decode",
                    "ByteArray.utf8DecodeChar? String.utf8EncodeCharFast",
                );
            let loader = if decode {
                cmd!("leanc", "-shared", "-fPIC", "-DLEAN_EXPORTING")
                    .args(inputs)
                    .arg("-o")
                    .arg(&shim)
                    .run()?;
                let initializer = suffix(&self.stage.join("string-list.c"))?
                    .context("missing strict String.Basic initializer")?;
                let flag = format!(
                    "--plugin={}=runtime_initialize_{initializer}",
                    shim.display()
                );
                if deps.contains("OmegaInit.Meta.Defs")
                    && has(
                        inv,
                        "Init.Meta.Defs",
                        "Lean.getGithash Lean.githash Lean.version.getSpecialDesc Lean.version.specialDesc Lean.version.getIsRelease Lean.version.isRelease Lean.Internal.isStage0 Lean.Internal.hasLLVMBackend",
                    )
                {
                    cmd!(
                        "lake",
                        "env",
                        "lean",
                        &flag,
                        "--run",
                        here("ToolchainInfo.lean"),
                        &self.lib
                    )
                    .run()?;
                }
                flag
            } else {
                cmd!("leanc", "-shared", "-fPIC", "-DLEAN_EXPORTING", "-I", HERE)
                    .args(sources)
                    .arg("-o")
                    .arg(&shim)
                    .run()?;
                format!("--load-dynlib={}", shim.display())
            };
            let mut call = cmd!(
                "lake",
                "env",
                "lean",
                loader,
                "--run",
                here("consumers/StringListIRConsumer.lean"),
                &self.lib,
                self.stage
            );
            if decode {
                call.arg("--decode");
            }
            call.run()?;
        }
        if self.stage.join("literal.c").is_file() {
            for (owner, tool, stem, enabled) in [
                (
                    "OmegaInit.Data.List.Control",
                    "ListSearch",
                    "list_search",
                    has(inv, "Init.Data.List.Control", "List.anyM List.allM")
                        && has(inv, "Init.Control.Id", "Id.instMonad")
                        && has(inv, prelude, "ite"),
                ),
                (
                    "OmegaInit.Data.String.Bootstrap",
                    "StringBootstrap",
                    "string_bootstrap",
                    has(
                        inv,
                        boot,
                        "String.Internal.nextWhile Substring.Raw.Internal.takeWhile String.Internal.foldl String.push Substring.Raw.Internal.toString String.Internal.intercalate",
                    ),
                ),
                (
                    "OmegaInit.Data.Rat.Basic",
                    "RatFormat",
                    "rat_format",
                    has(
                        inv,
                        "Init.Data.Rat.Basic",
                        "mkRat instReprRat instToStringRat",
                    ) && has(inv, defs, "String.append")
                        && has(inv, "Init.Data.Nat.Gcd", "Nat.gcd"),
                ),
            ] {
                let mut roots = vec![owner];
                if tool == "ListSearch" {
                    roots.push("OmegaInit.Control.Id");
                }
                let deps = reachable(self.graph, &roots);
                if self.objects.contains_key(owner) && self.available(enabled, owner, &deps) {
                    self.check(tool, stem, &self.inputs(&deps)?)?;
                }
            }
        }
        Ok(())
    }
    // verus-boundary 6c07f1b4fa7aab52d3b783c71a120716e865e99487ffcd8f8c308383480c1f8e Compile native control clients or replay packaged IR for detached seeds
    fn control(&self) -> Result<()> {
        let roots = [
            "OmegaInit.Control.Except",
            "OmegaInit.Control.Option",
            "OmegaInit.Control.State",
        ];
        if !roots.iter().all(|r| self.selected.contains(*r)) {
            return Ok(());
        }
        let deps = reachable(self.graph, &roots);
        let dir = self.stage.join("generated-native");
        fs::create_dir_all(&dir)?;
        let client = dir.join("consumer.c");
        self.strict(
            "GeneratedControl",
            Some(&client),
            Some(&dir.join("GeneratedControlConsumer.olean")),
        )?;
        if deps
            .intersection(&self.seeds)
            .any(|n| !self.seed_file(n).is_file())
        {
            return helper(false, "GeneratedNative")
                .arg("--check-control")
                .arg(&self.lib)
                .arg(dir)
                .env("LEAN_ABORT_ON_PANIC", "1")
                .run();
        }
        let mut call = cmd!(
            "leanc",
            "-I",
            HERE,
            client,
            here("consumers/generated_control_consumer.c")
        );
        let mixed = has(
            self.inv,
            "Init.Prelude",
            "Lean.Macro.instMonadQuotationMacroM Lean.Syntax Lean.Syntax.getNumArgs Lean.defaultMaxRecDepth",
        ) && ["OmegaInit.Prelude", "OmegaInit.Control.Basic"]
            .iter()
            .all(|o| self.modes.get(*o) == Some(&"mixed=") && self.objects.contains_key(*o));
        let literals = self.stage.join("literal.c").is_file();
        for (enabled, tool, flag) in [
            (mixed, "GeneratedMixed", "MIXED"),
            (
                mixed
                    && literals
                    && has(
                        self.inv,
                        "Init.Prelude",
                        "Lean.Name.append Lean.addMacroScope Lean.extractMacroScopes Lean.MacroScopesView.review",
                    ),
                "NameScope",
                "NAMES",
            ),
            (
                literals && has(self.inv, "Init.Prelude", "String.ofList Char.ofNat"),
                "Literal",
                "LITERALS",
            ),
        ] {
            if enabled {
                let c = dir.join(format!("{tool}.c"));
                self.strict(tool, Some(&c), None)?;
                call.arg(format!("-DOMEGA_TEST_{flag}")).arg(c);
            }
        }
        let mut inputs = Vec::new();
        for owner in &deps {
            if let Some(obj) = self.objects.get(owner) {
                inputs.push(obj.clone());
            } else if self.seeds.contains(owner) {
                let obj = module(&self.stage.join("original-native"), owner, "o");
                object(&self.seed_file(owner), &obj)?;
                inputs.push(obj);
            }
        }
        let app = dir.join("consumer");
        call.args(inputs).arg("-o").arg(&app).run()?;
        Call::new(app).run()
    }
}

// verus-boundary e4114ce221190d6b87898edf5cbd8b0675e0846c935c13e7c3b264ba121b3723 Manage native staging paths, parallel C compilation and consumer execution
pub fn compile(
    stage: &Path,
    product: &Path,
    graph: &Graph,
    ordered: &[String],
    inv: &Inventory,
) -> Result<()> {
    let selected = graph
        .keys()
        .filter(|o| o.split('.').next() == Some("OmegaInit"))
        .cloned()
        .collect::<Set<_>>();
    let seeds = selected
        .iter()
        .filter(|n| module(&stage.join("seed"), n, "olean").is_file())
        .cloned()
        .collect::<Set<_>>();
    let mut runtime = Native {
        stage,
        lib: product.join("lib"),
        native: product.join("native"),
        inv,
        graph,
        selected,
        seeds,
        modes: Map::new(),
        adapters: Map::new(),
        objects: Map::new(),
    };
    runtime.state()?;
    if runtime.selected.is_empty() {
        return Ok(());
    }
    for n in &runtime.seeds {
        runtime.modes.insert(
            n.clone(),
            if runtime.seed_file(n).is_file() {
                "mixed="
            } else {
                "layouts="
            },
        );
    }
    let strings = runtime.generate()?;
    let mut batch = Vec::new();
    for owner in ordered.iter().filter(|n| runtime.selected.contains(*n)) {
        if owner == "OmegaInit.ShareCommon" {
            runtime.emit(&batch)?;
            batch.clear();
            runtime.install("ShareCommon", "share_common")?;
        }
        let file = match owner.as_str() {
            "OmegaInit.Control.StateRef" => Some("state_ref.c"),
            "OmegaInit.Dynamic" => Some("type-name.c"),
            "OmegaInit.ShareCommon" => Some("share_common.c"),
            _ => None,
        };
        if !runtime.seeds.contains(owner) && file.is_some_and(|f| stage.join(f).is_file()) {
            runtime.modes.insert(owner.clone(), "mixed=");
        }
        batch.push(format!(
            "{}{owner}",
            runtime.modes.get(owner).copied().unwrap_or("")
        ));
        if batch.len() == 32 {
            runtime.emit(&batch)?;
            batch.clear();
        }
    }
    runtime.emit(&batch)?;
    if runtime.native.exists() {
        for obj in fs::read_dir(&runtime.native)? {
            let obj = obj?.path();
            if obj.extension().is_none_or(|e| e != "o") {
                continue;
            }
            let source = stage.join(obj.file_name().unwrap()).with_extension("c");
            if source.is_file()
                && let Some(key) = suffix(&source)?
            {
                runtime.adapters.insert(key, (source, obj));
            }
        }
    }
    let sources = files(&stage.join("generated-native"), "c")?;
    runtime.objects = rayon::ThreadPoolBuilder::new()
        .num_threads(4)
        .build()?
        .install(|| {
            sources
                .par_iter()
                .map(|s| runtime.compile_owner(s))
                .collect::<Result<Map<_, _>>>()
        })?;
    runtime.observations()?;
    runtime.strings(&strings)?;
    runtime.control()
}
