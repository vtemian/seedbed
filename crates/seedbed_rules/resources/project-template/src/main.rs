mod guarded_routes;

use std::process::ExitCode;

use guarded_routes::GUARDED_ROUTES;

fn main() -> ExitCode {
    seedbed_cli::run(&[&GUARDED_ROUTES])
}
