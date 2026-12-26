#[path = "../../../rattle/python/examples/projects/driver.rt"]
mod driver;
#[path = "../../../rattle/python/examples/projects/seedbed.rt"]
mod seedbed;

use seedbed::parse;

fn main() -> std::io::Result<()> {
    driver::run(parse)
}
