import typing
from typing import Generic as G, TypeVar

import typing_extensions

T = TypeVar("T")


class A[S](G[T]): ...


class B[S](int, typing_extensions.Generic[T], str): ...


class C[S](typing.Generic): ...


class D(G[T]): ...


class E[S](list[T]): ...


class F[S](Generic[T]): ...
