import ast
import typing
from http.server import BaseHTTPRequestHandler
from typing import overload

try:
    from typing import override
except ImportError:
    from typing_extensions import override


def camelCase():
    pass


async def asyncCase():
    pass


def Ünicode():
    pass


def setUp():
    pass


class Base(ast.NodeVisitor):
    pass


class Visitor(Base):
    def visit_Name(self):
        pass

    def do_GET(self):
        pass

    if True:

        def visit_Call(self):
            pass


class Handler(BaseHTTPRequestHandler):
    def do_GET(self):
        pass

    def visit_Name(self):
        pass


class Outer:
    class Inner(ast.NodeTransformer):
        pass


class Nested(Outer.Inner):
    def visit_Name(self):
        pass


class Plain:
    @override
    def doThing(self):
        pass

    @typing.override
    def doOther(self):
        pass

    @overload
    def doMore(self):
        pass

    def doLess(self):
        pass
