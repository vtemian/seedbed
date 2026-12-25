from typing import Annotated, Literal


class DepsLoader:
    pass


class RuntimeConfig(Deps):
    pass


class Control:
    pass


def one(
    runtime: float,
    deps: RuntimeError,
    solver: Depsolver,
    mode: Literal["Runtime"],
    quoted: "Literal['Deps']",
    marked: Annotated[int, "Deps"],
    prose: "a bag of Deps",
    controls: Controls,
    plain=Deps,
) -> Deps:
    held: Deps = plain
    return lambda Deps: held
