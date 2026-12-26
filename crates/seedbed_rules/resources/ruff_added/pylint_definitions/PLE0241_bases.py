class A(B, C, B, B):
    pass


class D(E.F, E.F, G[1], G[1], *H, *H, metaclass=I):
    pass


class J(K, metaclass=K):
    pass
