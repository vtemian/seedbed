import app
from app import AppDependencies, Deps, ToolRuntime


def one(deps: Deps) -> None:
    pass


def two(a, /, b: AppDependencies, *c: ToolRuntime, d: app.RunDeps = None, **e: "Deps") -> None:
    pass


async def three(
    held: list["app.Dependencies"],
    other: Optional[Deps] | None,
    marked: "Annotated['Deps', 1]",
    tagged: Annotated[int, Depends(app.ToolRuntime)],
) -> None:
    pass
