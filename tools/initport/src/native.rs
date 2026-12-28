#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use build::{Inventory, files, has, reachable};
#[cfg(not(verus_keep_ghost))]
use omega_audit::Graph;
#[cfg(not(verus_keep_ghost))]
use rayon::prelude::*;
#[cfg(not(verus_keep_ghost))]
use regex::Regex;

#[cfg(not(verus_keep_ghost))]
// verus-boundary bb3736220ccd167c091be0813e54ae33346dd4efbff4cff6b8d5a6901395ab3b Match Lean C symbol definitions in generated translation units
pub fn macro_entry(source: &str, name: &str) -> Result<String> {
    native_entry(source, &format!("Omega_Lean_Macro_{name}"))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 156cbfcd8b28ea2f8397a99dea33e00bf1039374d67767ee86ce595dc4d22ebe Extract a unique exported object-returning definition using the pinned Lean C naming convention.
pub fn native_entry(source: &str, name: &str) -> Result<String> {
    let name = regex::escape(name);
    let re = Regex::new(&format!(
        r"(?m)^LEAN_EXPORT (?:lean_object\*|lean_obj_res) ((?:l_|lp_\w+_){name})\([^;\n]*\)[ \t]*\{{"
    ))?;
    let names = re
        .captures_iter(source)
        .map(|c| c[1].to_owned())
        .collect::<Vec<_>>();
    ensure!(
        unique_symbol(names.len()),
        "expected one native definition for {name}, found {names:?}"
    );
    Ok(names[0].clone())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary ed6a6c64f4464900a558f63158c02cfe1ac33246cdf3f2270fbb69c0d78ee406 Read native C initializer names from the compiler output
fn suffix(source: &Path) -> Result<Option<String>> {
    let re = Regex::new(
        r"(?m)^LEAN_EXPORT lean_object\* runtime_initialize_(\w+)\(uint8_t builtin\) \{",
    )?;
    Ok(re
        .captures(&fs::read_to_string(source)?)
        .map(|c| c[1].to_owned()))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary de76559399ecd2e1e13bb1657bcec0113e779793173301095bd01dda97da259c Compile one generated C file using leanc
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
#[cfg(not(verus_keep_ghost))]
// verus-boundary 922f860b4f9c45c00cec4fc4e244fdc2f372a2917e266f591ef9bdb694debe48 Emit and link dispatch code for native Lean initializers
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

#[cfg(not(verus_keep_ghost))]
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
#[cfg(not(verus_keep_ghost))]
impl Native<'_> {
    // verus-boundary 93d7c0a7fb07962fd20f8bf26993d98e41601cb6610331afda93a1a35014397c Compile the selected Lean consumer to C or olean artifacts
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
    // verus-boundary f7af5658eb1db8e10e97f0b37740fa232db616582589ac8f0b064f71046d0013 Read source and check compiler rejection diagnostics for unsafe declarations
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
    // verus-boundary 34d09db5686393efcc16ec5ed2036c9d4ebaa254b6167416a59ede2bdc884a81 Compile, link and run a native consumer
    fn check(&self, tool: &str, stem: &str, inputs: &[PathBuf]) -> Result<()> {
        let c = self.stage.join(format!("{stem}-consumer.c"));
        self.strict(tool, Some(&c), None)?;
        let app = self.stage.join(format!("check-{stem}"));
        let mut link = cmd!("leanc", "-I", HERE);
        if tool == "ShareCommon"
            && has(self.inv, "Init.ShareCommon", "ShareCommon.StateFactory.get")
        {
            let reader = self.stage.join("factory-reader.c");
            self.strict("FactoryRead", Some(&reader), None)?;
            link.arg("-DOMEGA_FACTORY_READER").arg(reader);
        }
        if tool == "TypeName" || tool == "Promise" {
            let (file, names) = if tool == "Promise" {
                (
                    "promise.c",
                    [
                        ("PROMISE_RESULT", "Omega_IO_Promise_result_x3f___boxed"),
                        ("PROMISE_DEFAULT", "Omega_IO_Promise_resultD___boxed"),
                    ],
                )
            } else {
                (
                    "type-name.c",
                    [
                        ("TYPE_NAME_MK", "Omega_TypeName_mk"),
                        (
                            "TYPE_NAME_READ",
                            "__private_OmegaInit_Dynamic_0__Omega_TypeName_typeNameImpl",
                        ),
                    ],
                )
            };
            let source = fs::read_to_string(self.stage.join(file))?;
            for (flag, symbol) in names {
                link.arg(format!("-DOMEGA_{flag}={}", native_entry(&source, symbol)?));
            }
        }
        link.arg(c)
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
    // verus-boundary 3ba593a4255808616a2a2e671fd9cafbf1ca2dd10ac4956e320eec3d5f6904e3 Invoke Lean runtime bridge emitters and compile native objects
    fn install(&self, tool: &str, stem: &str) -> Result<Vec<PathBuf>> {
        let c = self.stage.join(format!("{stem}.c"));
        let mut call = helper(false, &format!("{tool}Native"));
        call.arg(&self.lib);
        if tool == "Task" {
            call.arg(self.stage.join("raw-task.c"));
        }
        call.arg(&c);
        let owner = match tool {
            "Task" => Some("Core"),
            "Reference" => Some("System.ST"),
            "StateRef" => Some("Control.StateRef"),
            "TaskIO" => Some("System.IO"),
            "Promise" => Some("System.Promise"),
            "ShareCommon" => Some("ShareCommon"),
            "Random" => Some("Data.Random"),
            "TypeName" => Some("Dynamic"),
            _ => None,
        };
        if owner.is_some_and(|n| self.seed_file(&format!("OmegaInit.{n}")).is_file()) {
            call.arg(self.stage.join("seed"))
                .arg(self.stage.join(format!("{stem}-mixed.c")));
        }
        call.run()?;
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
    // verus-boundary 9e883164d81d73f211a1dbd45116148a341e9a71f877a92182d0ac17d5ebbac3 Produce an interpreter shim and the matching Lake command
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
    // verus-boundary 175e1c3b42d68009dee2404ef736a58c429d8a5d87ff91ee018c033c5c730a2e Generate and run packaged IR consumers
    fn ir(&self, adapter: &str, consumer: &str) -> Result<()> {
        let dir = self.stage.join(format!("{consumer}-ir"));
        fs::create_dir(&dir)?;
        let mut call = self.interpreter(&dir, adapter, consumer)?;
        if consumer == "ShareCommon"
            && has(self.inv, "Init.ShareCommon", "ShareCommon.StateFactory.get")
        {
            self.strict(
                "FactoryRead",
                None,
                Some(&dir.join("FactoryReadConsumer.olean")),
            )?;
        }
        self.strict(
            consumer,
            None,
            Some(&dir.join(format!("{consumer}Consumer.olean"))),
        )?;
        call.run()
    }
    // verus-boundary 9e15691218d53c759cb7498990b4c19ca55c180032e915b1597eac63d32739e7 Run native and interpreter filesystem clients in temporary UTF-8 directories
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
    // verus-boundary 0bdc289acf9451f9f65543b54f38b1d239da051bbb8ab37d81c559397464d02f Install runtime objects and exercise state, task, promise and filesystem clients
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
            let adapter = if tool == "TypeName" {
                "type-name"
            } else {
                stem
            };
            let mut inputs = self.install(tool, adapter)?;
            let emitted = !inputs.is_empty();
            let ready = match tool {
                "Random" => false,
                "StateRef" => {
                    inputs.push(self.native.join("reference.o"));
                    has(inv, st, "ST.mkRef ST.Ref.set ST.Ref.swap")
                }
                "TaskIO" => ["BaseIO", "EIO", "IO"].iter().all(|ns| {
                    ["asTask", "mapTask", "bindTask", "chainTask", "mapTasks"]
                        .iter()
                        .all(|op| has(inv, io, &format!("{ns}.{op}")))
                }),
                "Promise" => {
                    inputs.push(self.stage.join("raw-task.c"));
                    inputs.push(self.native.join("task.o"));
                    has(inv, "Init.Core", "Task.pure Task.get Task.map Task.bind")
                }
                _ => true,
            };
            if state_client(ready, has(inv, owner, required)) {
                ensure!(emitted, "{owner}: {tool} missing native bridge {adapter}.c");
                for path in &inputs {
                    ensure!(
                        path.is_file(),
                        "{owner}: {tool} missing native input {}",
                        path.display()
                    );
                }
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
    // verus-boundary 7636caf2000519a98b96231a7e18f8b0ef91fa263a0f06e2c46d4845fce388e4 Resolve compiler-generated seed C file paths
    fn seed_file(&self, owner: &str) -> PathBuf {
        module(&self.stage.join("seed-native"), owner, "c")
    }
    // verus-boundary 541f8783669d0d9522a1572043aefeee7c8df7f4eaf8a946b7f9f437a08ca473 Invoke literal and macro emitters and combine the resulting native objects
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
            let seeded = self.seeds.contains(owner);
            let supplement =
                literal_supplement(owner, seeded).then(|| stage.join(format!("{stem}-mixed.c")));
            helper(false, "LiteralNative")
                .env("LEAN_ABORT_ON_PANIC", "1")
                .arg(&self.lib)
                .arg(&c)
                .arg(owner)
                .args(&supplement)
                .run()?;
            if c.is_file() {
                if let Some(path) = supplement {
                    ensure!(
                        path.is_file(),
                        "missing mixed string adapter: {}",
                        path.display()
                    );
                }
                object(&c, &self.native.join(format!("{stem}.o")))?;
                string_sources.push(c);
                if !seeded {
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
    // verus-boundary 3dc94acce38039aa69c4d37ee28591d09e2aed9dfa6bdfd4b1caa60f12b46152 Run batched GeneratedNative.lean requests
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
    // verus-boundary 2934e64d3790af6a8c1ad062d4606f07f8b995734903657b0b706203a4d3e960 Combine seed and generated C objects with matching initializers
    fn compile_owner(&self, source: &Path) -> Result<(String, PathBuf)> {
        let relative = source.strip_prefix(self.stage.join("generated-native"))?;
        let owner = relative
            .with_extension("")
            .to_string_lossy()
            .replace('/', ".");
        // A mixed module needs its import closure. The public adapter at
        // native/<stem>.o was linked and run on its own by state().
        let obj = self
            .native
            .join("generated")
            .join(relative)
            .with_extension("o");
        if let Some(include_seed) = mixed_inputs(
            self.modes.get(&owner) == Some(&"mixed="),
            self.seeds.contains(&owner),
        ) {
            let mut parts = Vec::new();
            if include_seed {
                parts.push(self.seed_file(&owner));
            }
            if let Some((adapter, _)) = suffix(source)?.and_then(|key| self.adapters.get(&key)) {
                let mixed = adapter.with_file_name(format!(
                    "{}-mixed.c",
                    adapter.file_stem().unwrap().to_string_lossy()
                ));
                parts.push(if mixed.is_file() {
                    mixed
                } else {
                    adapter.clone()
                });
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
    // verus-boundary 9585575209036eceecfeb3a7dfe3903ec9365c83bdfbafc3fba3e49d34342376 Resolve native object paths and recompile missing dependencies from seed files
    fn inputs(&self, deps: &Set<String>) -> Result<Vec<PathBuf>> {
        let mut objects = Vec::new();
        for owner in deps {
            if let Some(obj) = self.objects.get(owner) {
                ensure!(
                    obj.is_file(),
                    "missing native object for {owner}: {}",
                    obj.display()
                );
                objects.push(obj.clone());
                continue;
            }
            let key = owner.replace('.', "_");
            let c = self.seed_file(owner);
            let mut adapter = self.adapters.get(&key);
            if adapter.is_none() && c.is_file() {
                adapter = suffix(&c)?.and_then(|s| self.adapters.get(&s));
            }
            if let Some((_, obj)) = adapter {
                ensure!(
                    obj.is_file(),
                    "missing native object for {owner}: {}",
                    obj.display()
                );
                objects.push(obj.clone());
            } else {
                ensure!(c.is_file(), "missing native dependency {owner}");
                let obj = module(&self.stage.join("original-native"), owner, "o");
                object(&c, &obj)?;
                objects.push(obj);
            }
        }
        Ok(objects)
    }
    // verus-boundary e1d79bcb7e9c5e5e72b611510781e59e84b15595e62df0ab293904b86c06d809 Inspect module sets and seed paths for check_native
    fn available(&self, enabled: bool, owner: &str, deps: &Set<String>) -> bool {
        check_native(
            enabled,
            self.selected.contains(owner),
            deps.is_subset(&self.selected),
            deps.intersection(&self.seeds)
                .any(|d| !self.seed_file(d).is_file()),
        )
    }
    // verus-boundary 6aa4411ca92789f7cee8333b58f3c1a5a728c9d830c9593d8ab6ca6cd441ff02 Link native observers and inspect unsafe Lean diagnostics
    fn observations(&self) -> Result<()> {
        let inv = self.inv;
        let util = "Init.Util";
        let share = "Init.ShareCommon";
        let prelude = "Init.Prelude";
        let arr = "Init.Data.Array.Basic";
        let io = "Init.System.IO";
        for (owner, tool, stem, names, reject) in [
            (
                "Init.Data.BitVec.Basic",
                "BitVec",
                "bitvec",
                "BitVec.hash BitVec.instToString",
                "",
            ),
            (
                "Init.Data.Array.Set",
                "ArraySet",
                "arrayset",
                "Array.set Array.setIfInBounds Array.set!",
                "",
            ),
            (
                "Init.Data.Queue",
                "QueueArray",
                "queuearray",
                "Std.Queue.toArray",
                "",
            ),
            (
                "Init.Data.Char.Basic",
                "CharBasic",
                "charbasic",
                "Char.ofUInt8 Char.toUpper",
                "",
            ),
            (
                "Init.Data.Ord.Vector",
                "VectorOrd",
                "vectorord",
                "Vector.compareLex Vector.instOrd",
                "",
            ),
            (
                "Init.Data.String.PosRaw",
                "PosRaw",
                "posraw",
                "String.getUTF8Byte String.Pos.Raw.offsetBy String.Pos.Raw.unoffsetBy String.Pos.Raw.byteDistance",
                "",
            ),
            (
                "Init.System.Platform",
                "Platform",
                "platform",
                "System.Platform.target System.Platform.Internal.getHardwareConcurrency",
                "",
            ),
            (
                "Init.Data.UInt.BasicAux",
                "UIntBasic",
                "uintbasic",
                "UInt64.ofNatClamp USize.decLe",
                "",
            ),
            (
                "Init.Data.Array.InsertionSort",
                "InsertionSort",
                "insertionsort",
                "Array.insertionSort",
                "",
            ),
            (
                "Init.Data.List.SplitOn.Basic",
                "SplitOn",
                "spliton",
                "List.splitOn List.splitOnPTR",
                "",
            ),
            (
                "Init.Task",
                "TaskMapList",
                "taskmaplist",
                "Task.mapList",
                "",
            ),
            (
                "Init.Data.Array.BasicAux",
                "ArrayBasicAux",
                "arraybasicaux",
                "Array.mapM' Array.mapMonoM Array.mapMono",
                "",
            ),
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
                || tool == "QueueArray" && !has(inv, arr, "Array.swap Array.reverse")
                || tool == "PosRaw"
                    && !(has(inv, "Init.Data.ByteArray.Basic", "ByteArray.get")
                        && has(inv, "Init.Data.UInt.BasicAux", "UInt8.toNat"))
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
    // verus-boundary b53c344b00ebfe5b2d445c0109a7ef13dd3b1c72e6700af24c2c7569fb039342 Compare native and strict linearity observer subprocess results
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
                            matching_observation(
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
    // verus-boundary 0d72f3bf024abbe2eb60d3468a4d0f20301c1c29dba75c256f547761696eacd1 Compile UTF-8 string bridges and execute Lean interpreter clients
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
    // verus-boundary 4f457f892212f02dfb6b557b701262ca3975fe9c51146bffac72dd90a76c38f2 Compile native control clients or replay packaged IR for detached seeds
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

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0cd1e840860c8252cf70360d8925c9b274dd1bf9ac5f7e367a456f9fb0fd2d2d Manage native staging paths, parallel C compilation and consumer execution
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
            if !source.is_file() {
                continue;
            }
            if let Some(key) = suffix(&source)? {
                ensure!(
                    runtime
                        .adapters
                        .insert(key.clone(), (source, obj))
                        .is_none(),
                    "multiple native adapters for {key}"
                );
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

#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn unique_symbol(count: usize) -> (ok: bool)
    ensures ok == (count == 1),
{
    count == 1
}

pub fn state_client(dependencies: bool, interface: bool) -> (selected: bool)
    ensures selected == (dependencies && interface),
{
    dependencies && interface
}

/// Without a Bootstrap seed, GeneratedNative supplies the string word exports
/// in the mixed object. The standalone adapter still needs its own exports.
pub fn literal_supplement(owner: &str, seeded: bool) -> (needed: bool)
    ensures needed == (owner@ == "OmegaInit.Data.String.Bootstrap"@ && !seeded),
{
    owner == "OmegaInit.Data.String.Bootstrap" && !seeded
}

/// A standalone translation compiles directly. Mixed links include the
/// seed exactly for owners that have original native code.
pub fn mixed_inputs(mixed: bool, seeded: bool) -> (include_seed: Option<bool>)
    ensures
        (include_seed is None) == !mixed,
        (include_seed == Some(true)) == (mixed && seeded),
        (include_seed == Some(false)) == (mixed && !seeded),
{
    if mixed { Some(seeded) } else { None }
}

pub fn check_native(enabled: bool, selected: bool, closure_present: bool,
    missing_seed: bool) -> (ok: bool)
    ensures ok == (enabled && selected && closure_present && !missing_seed),
{
    enabled && selected && closure_present && !missing_seed
}

pub fn matching_observation(status_equal: bool, output_equal: bool, success: bool,
    abort: bool, shared: bool, may_abort: bool) -> (ok: bool)
    ensures ok == (status_equal && output_equal && (success || (abort && shared && may_abort))),
{
    status_equal && output_equal && (success || abort && shared && may_abort)
}
}

#[cfg(test)]
#[test]
fn string_bootstrap_selects_a_supplement_only_without_the_seed_owner() -> Result<()> {
    const BOOT: &str = "OmegaInit.Data.String.Bootstrap";
    for (owner, stem, seeded, needs_part) in [
        (BOOT, "string-bootstrap", false, true),
        (BOOT, "string-bootstrap", true, false),
        ("OmegaInit.Data.String.Defs", "string-defs", false, false),
    ] {
        let tmp = tempfile::tempdir()?;
        let stage = tmp.path();
        let adapter = stage.join(format!("{stem}.c"));
        let part = stage.join(format!("{stem}-mixed.c"));
        let key = owner.replace('.', "_");
        let init = format!("LEAN_EXPORT lean_object* runtime_initialize_{key}(uint8_t builtin) {{");
        // Seed the mock's output files. Only the standalone runtime owns this
        // export in a seeded build. In an unseeded mix GeneratedNative owns it.
        fs::write(&adapter, format!("{init}\nomega_word_String_Internal_drop"))?;
        if needs_part {
            fs::write(&part, &init)?;
        }
        let mut runtime = Native {
            stage,
            lib: stage.join("lib"),
            native: stage.join("native"),
            inv: &Inventory::new(),
            graph: &Graph::new(),
            selected: Set::from([owner.into()]),
            seeds: if seeded {
                Set::from([owner.into()])
            } else {
                Set::new()
            },
            modes: if seeded {
                Map::from([(owner.into(), "mixed=")])
            } else {
                Map::new()
            },
            adapters: Map::new(),
            objects: Map::new(),
        };
        crate::tests::response(0, "");
        crate::tests::response(0, "");
        assert_eq!(runtime.generate()?, [adapter.clone()]);
        let calls = crate::tests::CALLS.take();
        assert_eq!(calls.len(), 2);
        assert_eq!(
            &calls[0][..5],
            [
                "lake",
                "env",
                "lean",
                "--run",
                "src/OmegaChecks/InitPort/LiteralNative.lean"
            ]
        );
        assert_eq!(Path::new(&calls[0][5]), runtime.lib);
        assert_eq!(Path::new(&calls[0][6]), adapter);
        assert_eq!(calls[0][7], owner);
        assert_eq!(calls[0].len(), if needs_part { 9 } else { 8 });
        if needs_part {
            assert_eq!(Path::new(&calls[0][8]), part);
        }
        assert_eq!(calls[1][0], "leanc");
        assert!(calls[1].iter().any(|s| Path::new(s) == adapter));
        assert_eq!(runtime.modes[owner], "mixed=");
        if needs_part {
            let src = module(&stage.join("generated-native"), owner, "c");
            fs::create_dir_all(src.parent().unwrap())?;
            fs::write(&src, format!("{init}\nomega_word_String_Internal_drop"))?;
            runtime.adapters.insert(
                key,
                (adapter.clone(), runtime.native.join(format!("{stem}.o"))),
            );
            let dir = stage.join("mixed-native").join(owner);
            fs::create_dir_all(&dir)?;
            fs::write(dir.join("combined.o"), "mixed")?;
            for _ in 0..4 {
                crate::tests::response(0, "");
            }
            runtime.compile_owner(&src)?;
            let calls = crate::tests::CALLS.take();
            assert_eq!(calls.len(), 4);
            assert!(calls[0].iter().any(|s| Path::new(s) == part));
            assert!(calls[1].iter().any(|s| Path::new(s) == src));
            assert_eq!(&calls[3][..3], ["ld", "-r", "-o"]);
            assert!(!calls.iter().flatten().any(|s| Path::new(s) == adapter));
            fs::remove_file(&part)?;
            crate::tests::response(0, "");
            let err = runtime.generate().unwrap_err();
            assert!(err.to_string().contains("string-bootstrap-mixed.c"));
            assert_eq!(crate::tests::CALLS.take().len(), 1);
            crate::tests::response(1, "");
            let err = runtime.generate().unwrap_err();
            assert!(err.to_string().contains("diagnostic"));
            assert_eq!(crate::tests::CALLS.take().len(), 1);
        }
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn mixed_owner_does_not_replace_the_checked_standalone_adapter() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let stage = tmp.path();
    for (owner, key, stem) in [
        (
            "OmegaInit.System.ST",
            "omegamath_OmegaInit_System_ST",
            "reference",
        ),
        ("OmegaInit.Core", "omegamath_OmegaInit_Core", "task"),
    ] {
        let obj = stage.join("native").join(format!("{stem}.o"));
        let adapter = stage.join(format!("{stem}.c"));
        let supplement = stage.join(format!("{stem}-mixed.c"));
        let src = module(&stage.join("generated-native"), owner, "c");
        let seed = module(&stage.join("seed-native"), owner, "c");
        let fixture =
            format!("LEAN_EXPORT lean_object* runtime_initialize_{key}(uint8_t builtin) {{");
        for f in [&adapter, &supplement, &src, &seed] {
            fs::create_dir_all(f.parent().unwrap())?;
            fs::write(f, &fixture)?;
        }
        fs::create_dir_all(obj.parent().unwrap())?;
        fs::write(&obj, "checked standalone ABI")?;
        let mut runtime = Native {
            stage,
            lib: stage.join("lib"),
            native: stage.join("native"),
            inv: &Inventory::new(),
            graph: &Graph::new(),
            selected: Set::from([owner.into()]),
            seeds: Set::from([owner.into()]),
            modes: Map::from([(owner.into(), "mixed=")]),
            adapters: Map::from([(key.into(), (adapter, obj.clone()))]),
            objects: Map::new(),
        };
        // The command boundary is mocked. Only the production rename publishes this file.
        let link_dir = stage.join("mixed-native").join(owner);
        fs::create_dir_all(&link_dir)?;
        fs::write(link_dir.join("combined.o"), "requires dependency closure")?;
        for _ in 0..5 {
            crate::tests::response(0, "");
        }
        let (name, generated) = runtime.compile_owner(&src)?;
        crate::tests::CALLS.with_borrow_mut(|calls| {
            assert_eq!(calls.len(), 5);
            for (call, path) in
                calls
                    .iter()
                    .zip([&seed, &supplement, &src, &link_dir.join("init.c")])
            {
                assert_eq!(call[0], "leanc");
                assert!(call.iter().any(|arg| Path::new(arg) == path));
            }
            assert_eq!(&calls[4][..3], ["ld", "-r", "-o"]);
            assert_eq!(Path::new(&calls[4][3]), link_dir.join("combined.o"));
            calls.clear();
        });
        assert_eq!(
            fs::read_to_string(&obj)?,
            "checked standalone ABI",
            "{owner}"
        );
        assert_eq!(
            generated,
            module(&stage.join("native/generated"), owner, "o")
        );
        assert_eq!(
            fs::read_to_string(&generated)?,
            "requires dependency closure"
        );
        runtime.objects.insert(name, generated.clone());
        assert_eq!(runtime.inputs(&runtime.selected)?, [generated]);
        runtime.objects.clear();
        assert_eq!(runtime.inputs(&runtime.selected)?, [obj]);
    }
    Ok(())
}
