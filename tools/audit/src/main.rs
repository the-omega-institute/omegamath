#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub(crate) fn failure_code(status: Option<u8>) -> (code: u8)
    ensures code == match status { Some(c) => c, None => 1u8 },
{
    match status { Some(c) => c, None => 1 }
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6aeb18e6fcc2546681e29958464a178110922297721b46368c8c56ef2685518e Expose diagnostics and child status through stderr and the process exit code.
fn main() -> std::process::ExitCode {
    match omega_audit::entry() {
        Ok(code) => std::process::ExitCode::from(code),
        Err(error) => {
            eprintln!("{error:#}");
            let status = failure_code(
                error
                    .downcast_ref::<omega_audit::Failure>()
                    .map(|e| e.0 as u8),
            );
            std::process::ExitCode::from(status)
        }
    }
}
