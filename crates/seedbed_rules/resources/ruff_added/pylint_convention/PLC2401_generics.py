type Álias[Ŧ] = int


def generic[Ť](one: Ť) -> Ť:
    return one


class Generic[*Ŧs, **Ṕ]:
    pass
