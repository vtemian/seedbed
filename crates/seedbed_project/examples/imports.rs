use std::collections::BTreeSet;
use std::env;
use std::error::Error;
use std::path::Path;
use std::process::ExitCode;

use seedbed_project::{
    Config, FileFacts, ModuleRoots, ProjectIndex, SourceFile, discover, read_file,
};
use seedbed_python_ast::Ast;
use seedbed_python_semantic::{Annotations, Semantic};

fn facts(
    project: &Path,
    roots: &ModuleRoots,
    file: &SourceFile,
) -> Result<FileFacts, Box<dyn Error>> {
    let ast = Ast::read(read_file(&project.join(&file.path))?)
        .map_err(|_| format!("{} is refused", file.path))?;
    let semantic = Semantic::new(&ast, Annotations::Deferred);
    let module = roots.module_of(&file.path);
    Ok(FileFacts::new(file, module, &ast, &semantic))
}

fn listing(project: &Path) -> Result<String, Box<dyn Error>> {
    let config = Config::load(project)?;
    let roots = ModuleRoots::new(project, &config);
    let files = discover(project, &config)?;
    let facts = files.iter().map(|file| facts(project, &roots, file));
    let index = ProjectIndex::new(facts.collect::<Result<_, _>>()?);
    let graph = index.graph();
    let mut rows = BTreeSet::new();
    for module in graph.modules() {
        let name = graph.name(module);
        rows.insert(format!("module\t{name}\n"));
        for edge in graph.imports(module) {
            rows.insert(format!("import\t{name}\t{}\n", graph.name(edge.imported)));
        }
    }
    Ok(rows.into_iter().collect())
}

#[expect(
    clippy::print_stdout,
    clippy::print_stderr,
    reason = "this example exists to print the import edges of a project"
)]
fn main() -> ExitCode {
    let Some(project) = env::args_os().nth(1) else {
        return ExitCode::from(2);
    };
    match listing(Path::new(&project)) {
        Ok(listed) => {
            print!("{listed}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("{error}");
            ExitCode::from(2)
        }
    }
}
