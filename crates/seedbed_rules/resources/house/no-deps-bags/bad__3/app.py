class Box:
    class InnerDeps:
        pass

    def load(self, deps: Deps) -> None:
        pass

    def save(
        self,
        deps: Optional[
            Deps
        ],
    ) -> None:
        pass


class OuterDeps:
    pass
