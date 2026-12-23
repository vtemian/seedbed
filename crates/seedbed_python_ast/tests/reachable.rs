#[cfg(test)]
mod tests {
    use std::collections::HashMap;
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::{env, fs};

    use seedbed_python::NodeId;
    use seedbed_python_ast::{Ast, Field, LineIndex};

    const FOLDER: &str = "import sysconfig; print(sysconfig.get_path('stdlib'))";

    fn standard_library() -> PathBuf {
        if let Some(folder) = env::var_os("SEEDBED_STDLIB") {
            return PathBuf::from(folder);
        }
        let done = Command::new("python3.14")
            .args(["-c", FOLDER])
            .output()
            .unwrap();
        assert!(done.status.success());
        PathBuf::from(String::from_utf8(done.stdout).unwrap().trim())
    }

    fn entries(folder: &Path) -> Vec<PathBuf> {
        fs::read_dir(folder)
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .collect()
    }

    fn python_files(folder: &Path) -> Vec<PathBuf> {
        let mut folders = vec![folder.to_path_buf()];
        let mut files = Vec::new();
        while let Some(folder) = folders.pop() {
            let (inner, found): (Vec<PathBuf>, Vec<PathBuf>) =
                entries(&folder).into_iter().partition(|path| path.is_dir());
            folders.extend(
                inner
                    .into_iter()
                    .filter(|path| !path.ends_with("site-packages")),
            );
            files.extend(
                found
                    .into_iter()
                    .filter(|path| path.extension().is_some_and(|suffix| suffix == "py")),
            );
        }
        files.sort();
        files
    }

    fn repeated(ast: &Ast) -> Vec<NodeId> {
        let mut visits: HashMap<u32, usize> = HashMap::new();
        for id in ast.nodes() {
            *visits.entry(id.0).or_default() += 1;
        }
        ast.nodes().filter(|id| visits[&id.0] > 1).collect()
    }

    fn describe(ast: &Ast, id: NodeId) -> String {
        let range = ast.range(id);
        let line = LineIndex::new(ast.source().as_bytes())
            .position(range.start)
            .line;
        let field = ast.field(id).map_or("root", Field::name);
        format!("line {line}, field {field}: {}", ast.text(range))
    }

    #[test]
    #[ignore = "reads the whole python3.14 standard library, run by make rules-corpus"]
    fn no_node_of_the_standard_library_is_reached_twice() {
        let files = python_files(&standard_library());
        let total = files.len();
        assert!(total > 500, "only {total} files");
        let mut refused = Vec::new();
        let mut shared = Vec::new();
        for path in files {
            let Ok(ast) = Ast::read(fs::read(&path).unwrap()) else {
                refused.push(path);
                continue;
            };
            if let Some(id) = repeated(&ast).first() {
                shared.push(format!("{}: {}", path.display(), describe(&ast, *id)));
            }
        }
        assert!(shared.is_empty(), "{}", shared.join("\n"));
        assert!(refused.len() * 100 < total, "refused: {refused:?}");
    }
}
