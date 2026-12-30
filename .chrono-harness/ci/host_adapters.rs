//! Deployment checks for the files selected by this host.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

mod setup_sequence;
pub use self::setup_sequence::setup_sequence;
verus! {


pub fn mise_manifest() -> (s: &'static str) {
    include_str!("../../.config/mise/conf.d/chrono-harness.toml")
}

/// The template renders these same rows into both mise platform tables.
pub fn installed_asset(linux: bool) -> (fields: (&'static str, usize))
    ensures linux ==> fields.0@ == "linux-x86_64"@ && fields.1 == 1,
        !linux ==> fields.0@ == "macos-aarch64"@ && fields.1 == 2,
{
    if linux {
        ("linux-x86_64", 1)
    } else {
        ("macos-aarch64", 2)
    }
}

/// mise reports file/key presence and applies the selected Rust-regex expression.
#[derive(Clone, Copy)]
pub enum InstalledValue { Pin, Use, Reject }

pub fn installed_value(present: bool, matches: bool) -> (action: InstalledValue)
    ensures !present ==> action == InstalledValue::Pin,
        present && matches ==> action == InstalledValue::Use,
        present && !matches ==> action == InstalledValue::Reject,
{
    if !present { InstalledValue::Pin } else if matches { InstalledValue::Use }
    else { InstalledValue::Reject }
}

pub fn installed_pattern(is_version: bool) -> (pattern: &'static str)
    ensures is_version ==> pattern@ == "^[0-9]+[.][0-9]+[.][0-9]+(-[A-Za-z0-9-]+([.][A-Za-z0-9-]+)*)?$"@,
        !is_version ==> pattern@ == "^sha256:[a-f0-9]{64}$"@,
{
    if is_version { "^[0-9]+[.][0-9]+[.][0-9]+(-[A-Za-z0-9-]+([.][A-Za-z0-9-]+)*)?$" } else { "^sha256:[a-f0-9]{64}$" }
}

pub fn installed_config() -> (s: &'static str) {
    include_str!("../../.config/mise/conf.d/selected-chrono-harness.toml")
}

pub fn registered_ci_workflow() -> (source: &'static str) {
    include_str!("../../.github/workflows/file-checks.yml")
}

pub fn installed_auto_merge_workflow() -> (source: &'static str) {
    include_str!("../../.github/workflows/dependabot-auto-merge.yml")
}

pub fn deployed_ci_bootstrap() -> (&'static str, &'static str, &'static str) {
    (
        include_str!("bootstrap.sh"),
        include_str!("launch-hosted.sh"),
        include_str!("../installer/fetch.sh"),
    )
}

pub fn deployed_installation_check() -> (source: &'static str) {
    include_str!("../check-installation.sh")
}


pub fn deployed_tool_installer() -> (source: &'static str) {
    include_str!("../install-tools.sh")
}

pub fn deployed_launchers() -> (sources: [&'static str; 3]) {
    [include_str!("launch-hosted.sh"), include_str!("../installer/fetch.sh"), include_str!("exec.sh")]
}

pub fn comparison_scripts() -> (sources: [&'static str; 2]) {
    [include_str!("omega-library-check.sh"), include_str!("omega-library-check-test.sh")]
}

pub fn comparison_scripts_match(adapter: &str, mock: &str) -> (accepted: bool)
    ensures accepted == (adapter@ == "b8703f2e9055533a47c90648ca8654e11d513d7ca83c85d98bb437cb3b8d6254"@
        && mock@ == "4ef66f39b4ae4e8aa3d1a8351e397f951082a8818ecef87a1d366619838c1047"@),
{
    adapter == "b8703f2e9055533a47c90648ca8654e11d513d7ca83c85d98bb437cb3b8d6254"
        && mock == "4ef66f39b4ae4e8aa3d1a8351e397f951082a8818ecef87a1d366619838c1047"
}

pub fn launchers_match(host: &String, fetch: &String, forward: &String) -> (accepted: bool)
    ensures accepted == (host@ == "d6a411e66ac3809237122fc1019e12fd7b0786afb50159cd95f82cb8123d01ef"@
        && fetch@ == "85a1ffdd09d1ee4bc069af0311ea6e4821f1993f27b92cc41ff9f0b3b6cec100"@
        && forward@ == "7f812349eb1017d2122230d2daf3592fc5952efee881ffc42585d876687a97ee"@),
{
    *host == "d6a411e66ac3809237122fc1019e12fd7b0786afb50159cd95f82cb8123d01ef".to_string()
        && *fetch == "85a1ffdd09d1ee4bc069af0311ea6e4821f1993f27b92cc41ff9f0b3b6cec100".to_string()
        && *forward == "7f812349eb1017d2122230d2daf3592fc5952efee881ffc42585d876687a97ee".to_string()
}

pub fn compiler_attempt_scripts() -> (sources: [&'static str; 2]) {
    [
        include_str!("../../.github/actions/compiler-tools/attempt-tools.sh"),
        include_str!("attempt-tools-test.sh"),
    ]
}

pub fn compiler_attempt_scripts_match(helper: &str, mock: &str) -> (accepted: bool)
    ensures accepted == (helper@ == "677390ac9e9904fb9ca267a682a0c04d17c519360d649204426a42665e86e8bd"@
        && mock@ == "f90a95570159ac6c6e93e84bde26d60c041ba8f56ac61f68a4cde01caa12e9a6"@),
{
    helper == "677390ac9e9904fb9ca267a682a0c04d17c519360d649204426a42665e86e8bd"
        && mock == "f90a95570159ac6c6e93e84bde26d60c041ba8f56ac61f68a4cde01caa12e9a6"
}

pub fn installer_digest_matches(digest: &str) -> (accepted: bool)
    ensures accepted == (digest@ == "bc433828336f0da0ff464ab0f80612d239ebd94a53e5d220189e692f36125ed4"@),
{
    digest == "bc433828336f0da0ff464ab0f80612d239ebd94a53e5d220189e692f36125ed4"
}

}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;

    #[test]
    fn compiler_attempt_scripts_match_the_registered_inputs() {
        use sha2::{Digest, Sha256};
        let [helper, mock] = compiler_attempt_scripts()
            .map(|s| format!("{:x}", Sha256::digest(s.as_bytes())));
        assert!(compiler_attempt_scripts_match(&helper, &mock));
        assert!(!compiler_attempt_scripts_match(&mock, &helper));
    }

    #[test]
    fn launchers_match_the_pinned_bootstrap_and_argument_forwarder() {
        use sha2::{Digest, Sha256};
        let [host, fetch, forward] = deployed_launchers().map(|s| format!("{:x}", Sha256::digest(s.as_bytes())));
        assert!(launchers_match(&host, &fetch, &forward));
        assert!(!launchers_match(&host, &forward, &fetch));
    }

    #[test]
    fn comparison_adapter_and_its_mock_match_the_registered_inputs() {
        use sha2::{Digest, Sha256};
        let [adapter, mock] = comparison_scripts().map(|s| format!("{:x}", Sha256::digest(s.as_bytes())));
        assert!(comparison_scripts_match(&adapter, &mock));
        assert!(!comparison_scripts_match(&mock, &adapter));
    }

    #[test]
    fn deployed_tool_installer_matches_the_selected_template() {
        use sha2::{Digest, Sha256};
        let digest = Sha256::digest(deployed_tool_installer().as_bytes())
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>();
        assert!(
            installer_digest_matches(&digest),
            "install-tools.sh differs from the selected template"
        );
    }

    fn when_selected(condition: &str, installed: &str, pinned: &str) -> String {
        format!("{{% if {condition} %}}{installed}{{% else %}}{pinned}{{% endif %}}")
    }

    // Reconstruct the actions of the host's actual mise expressions for every
    // outcome of its built-in file, TOML lookup and regex operations.
    fn installed_field_expression(is_version: bool, command: &str, index: usize) -> String {
        let (value, lookup, field) = if is_version {
            ("version", format!(r#"data["{command}"][0]"#), "version")
        } else {
            (
                "hash",
                format!(r#"data["{command}"][{index}]"#),
                "checksum",
            )
        };
        let action = |present, matches| match installed_value(present, matches) {
            InstalledValue::Pin if is_version => String::new(),
            InstalledValue::Pin => r#"{{ PLATFORM["checksum"] }}"#.to_owned(),
            InstalledValue::Use => format!("{{{{ {value} }}}}"),
            InstalledValue::Reject => {
                format!(r#"{{{{ throw(message="Invalid installed release {field}") }}}}"#)
            }
        };
        let assign = format!("{{% set {value} = {lookup} %}}");
        let pattern = installed_pattern(is_version);
        let check = format!(r#"{{% if {value} is matching(pat="{pattern}") %}}"#);
        let yes = action(true, true);
        let no = action(true, false);
        let fallback = action(false, false);
        let end = "{% endif %}";
        let otherwise = "{% else %}";
        let inner = format!("{assign}{check}{yes}{otherwise}{no}{end}");
        let read = concat!(
            "{% set data = read_toml(path=vars.chrono_receipt) %}",
            "{% set digest = vars.chrono_receipt | hash_file(len=64) %}",
            r#"{% if digest != vars.chrono_snapshot %}{{ throw(message="Installed selection changed while reading") }}{% endif %}"#
        );
        if is_version {
            let file = format!("{{% if vars.chrono_selection %}}{read}{{% endif %}}");
            let has = format!(r#"{{% if data is defined and "{command}" in data %}}"#);
            format!("{file}{has}{inner}{end}{fallback}")
        } else {
            when_selected("SELECTED", &format!("{read}{inner}"), &fallback)
        }
    }

    #[test]
    fn installed_assets_use_the_verified_platforms() {
        let document: toml::Value = toml::from_str(installed_config()).unwrap();
        assert_eq!(
            document["vars"]["chrono_receipt"].as_str(),
            Some("{{ config_root }}/.chrono-harness/state/tool-selection/versions.toml")
        );
        assert_eq!(
            document["vars"]["chrono_request"].as_str(),
            Some("{{ config_root }}/.chrono-harness/installer/request.json")
        );
        assert_eq!(
            document["vars"]["chrono_selection"].as_str(),
            Some("{% if vars.chrono_snapshot %}{{ vars.chrono_receipt }}{% endif %}")
        );
        assert_eq!(
            document["vars"]["chrono_snapshot"].as_str(),
            Some(concat!(
                "{% if vars.chrono_receipt is exists %}",
                "{% set snapshot = vars.chrono_receipt | hash_file(len=64) %}",
                "{% set receipt = read_toml(path=vars.chrono_receipt) %}",
                r#"{% if "_chrono_pins_sha256" in receipt and "_chrono_request_sha256" in receipt %}"#,
                "{% set pins = read_file(path=vars.chrono_pins) | hash(len=64) %}",
                "{% set request = read_file(path=vars.chrono_request) | hash(len=64) %}",
                r#"{% if receipt["_chrono_pins_sha256"] == pins and receipt["_chrono_request_sha256"] == request %}"#,
                "{{ snapshot }}{% endif %}{% endif %}{% endif %}"
            ))
        );
        assert_eq!(
            document["vars"]["chrono_pins"].as_str(),
            Some("{{ config_root }}/.config/mise/conf.d/chrono-harness.toml")
        );
        let entries = document["tools"].as_table().unwrap();
        assert_eq!(entries.len(), 21);
        for (key, tool) in entries {
            let command = key.strip_prefix("http:").unwrap();
            let repository = match command {
                "chrono-cache" => "chrono-harness/chrono-harness-cache",
                "chrono-ci" => "chrono-harness/chrono-harness-ci",
                "chrono-diagnostics" => "chrono-harness/chrono-harness-diagnostics",
                "chrono-distribution" => "chrono-harness/chrono-harness-distribution",
                "chrono-harness" => "chrono-harness/chrono-harness-runner",
                "chrono-host-bootstrap" => "chrono-harness/chrono-harness-host-bootstrap",
                "chrono-host-release" => "chrono-harness/chrono-harness-host-release",
                "chrono-inputs" => "chrono-harness/chrono-harness-inputs",
                "chrono-instructions" => "chrono-harness/chrono-harness-instructions",
                "chrono-judge-ci" => "chrono-harness/chrono-harness-judge-ci",
                "chrono-judge-cost" => "chrono-harness/chrono-harness-judge-cost",
                "chrono-judge-filemap" => "chrono-harness/chrono-harness-judge-filemap",
                "chrono-judge-mixed" => "chrono-harness/chrono-harness-judge-mixed",
                "chrono-judge-projects" => "chrono-harness/chrono-harness-judge-projects",
                "chrono-judge-registration" => "chrono-harness/chrono-harness-judge-registration",
                "chrono-judge-routes" => "chrono-harness/chrono-harness-judge-routes",
                "chrono-judge-workflow" => "chrono-harness/chrono-harness-judge-workflow",
                "chrono-pr" => "chrono-harness/chrono-harness-pr",
                "chrono-test-git" => "chrono-harness/chrono-harness-test-git",
                "chrono-test-git-profile" => "chrono-harness/chrono-harness-test-git",
                "chrono-worktree" => "chrono-harness/chrono-harness-worktree",
                _ => panic!("unexpected selected tool {command}"),
            };
            let variable = format!("selected_{}", command.replace('-', "_"));
            assert_eq!(
                document["vars"][&variable].as_str(),
                Some(installed_field_expression(true, command, 0).as_str())
            );
            let selected = format!("vars.{variable}");
            let value = format!("{{{{ {selected} }}}}");
            let pin_tool =
                format!(r#"read_toml(path=vars.chrono_pins)["tools"]["http:{command}"]"#);
            let pinned_version = format!(r#"{{{{ {pin_tool}["version"] }}}}"#);
            let version = when_selected(&selected, &value, &pinned_version);
            assert_eq!(tool["version"].as_str(), Some(version.as_str()));
            let platforms = tool["platforms"].as_table().unwrap();
            assert_eq!(platforms.len(), 2);
            for (name, linux) in [("linux-x64", true), ("macos-arm64", false)] {
                let (suffix, index) = installed_asset(linux);
                let pin = format!(r#"{pin_tool}["platforms"]["{name}"]"#);
                let asset = format!(
                    "https://github.com/{repository}/releases/download/v{value}/{command}-{suffix}"
                );
                let pinned_url = format!(r#"{{{{ {pin}["url"] }}}}"#);
                let url = when_selected(&selected, &asset, &pinned_url);
                let checksum = installed_field_expression(false, command, index)
                    .replace("SELECTED", &selected)
                    .replace("PLATFORM", &pin);
                assert_eq!(platforms[name]["url"].as_str(), Some(url.as_str()));
                assert_eq!(
                    platforms[name]["checksum"].as_str(),
                    Some(checksum.as_str())
                );
            }
        }
    }
    fn setup_matches(source: &str, instructions: bool) -> bool {
        let Ok(doc) = source.parse::<toml::Table>() else {
            return false;
        };
        let instruction_tool = doc
            .get("tools")
            .and_then(toml::Value::as_table)
            .is_some_and(|tools| tools.contains_key("http:chrono-instructions"));
        let Some(setup) = doc
            .get("tasks")
            .and_then(|tasks| tasks.get("harness-setup"))
            .and_then(toml::Value::as_table)
        else {
            return false;
        };
        if instruction_tool != instructions
            || setup.keys().any(|key| key != "run" && key != "description")
        {
            return false;
        }
        let commands: Vec<String> = match setup.get("run") {
            Some(toml::Value::String(one)) => vec![one.clone()],
            Some(toml::Value::Array(steps)) => {
                let Some(all) = steps
                    .iter()
                    .map(|value| value.as_str().map(str::to_owned))
                    .collect::<Option<Vec<_>>>()
                else {
                    return false;
                };
                all
            }
            _ => return false,
        };
        setup_sequence(&commands, instructions)
    }

    #[test]
    fn mise_installs_the_selected_tools_before_refreshing_instructions() {
        let original = mise_manifest();
        let selected = true;
        assert!(setup_matches(original, selected));
        assert!(!setup_matches(
            &original.replace(
                "sh .chrono-harness/install-tools.sh",
                "sh .chrono-harness/install-tools.sh --dry-run"
            ),
            selected
        ));
        assert!(!setup_matches(
            &original.replace(
                "[tasks.harness-setup]",
                "[tasks.harness-setup]\ndepends = ['other']"
            ),
            selected
        ));
        let install_only =
            "[tools]\n[tasks.harness-setup]\nrun = 'sh .chrono-harness/install-tools.sh'";
        assert!(setup_matches(install_only, false));
        assert!(!setup_matches(install_only, true));
        let reverse = "[tools.'http:chrono-instructions']\n[tasks.harness-setup]\nrun=['mise exec -- chrono-instructions sync-rules --host-root .','sh .chrono-harness/install-tools.sh']";
        assert!(!setup_matches(reverse, true));
        let extra = "[tools]\n[tasks.harness-setup]\nrun = ['sh .chrono-harness/install-tools.sh', 'another-command']";
        assert!(!setup_matches(extra, false));
    }
}
