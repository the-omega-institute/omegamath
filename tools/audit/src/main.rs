// verus-boundary 037b21a6656775c03c0a25b4d7b81702c4664657b4cf7c95ed182edae5c5e2a2 Expose diagnostics and child status through stderr and the process exit code.
fn main() -> std::process::ExitCode {
    match omega_audit::entry() {
        Ok(code) => std::process::ExitCode::from(code),
        Err(error) => {
            eprintln!("{error:#}");
            let status = error
                .downcast_ref::<omega_audit::Failure>()
                .map(|e| e.0 as u8)
                .unwrap_or(1);
            std::process::ExitCode::from(status)
        }
    }
}
