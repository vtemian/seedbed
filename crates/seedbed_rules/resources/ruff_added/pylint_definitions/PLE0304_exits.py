class Exhaustive:
    def __bool__(self):
        if self.a:
            return 1
        elif self.b:
            raise ValueError
        else:
            return "no"


class ElseIf:
    def __bool__(self):
        if self.a:
            return True
        else:
            if self.b:
                return 1


class ElifOpen:
    def __bool__(self):
        if self.a:
            raise ValueError
        elif self.b:
            raise ValueError


class ElifRaises:
    def __bool__(self):
        if self.a:
            raise ValueError
        elif self.b:
            raise ValueError
        else:
            raise NotImplementedError


class Loops:
    def __bool__(self):
        while True:
            return 1


class Broken:
    def __bool__(self):
        for item in self.items:
            break


class SometimesBroken:
    def __bool__(self):
        for item in self.items:
            if item:
                break
        else:
            return 1


class ElseOfLoop:
    def __bool__(self):
        while self.a:
            with self.lock:
                pass
        else:
            return 2


class NestedReturnBeforeBreak:
    def __bool__(self):
        while self.a:
            for item in self.items:
                return 3
            break
        else:
            return 4


class Matched:
    def __bool__(self):
        match self.a:
            case 1:
                return 5
            case _:
                return 6


class MatchedOr:
    def __bool__(self):
        match self.a:
            case 1:
                raise ValueError
            case 2 | _:
                raise ValueError


class Guarded:
    def __bool__(self):
        match self.a:
            case _ if self.b:
                raise ValueError


class Tried:
    def __bool__(self):
        try:
            return 7
        except ValueError:
            raise
        finally:
            pass


class TriedElse:
    def __bool__(self):
        try:
            pass
        except ValueError:
            return 8
        else:
            raise ValueError


class TriedOnlyRaises:
    def __bool__(self):
        try:
            raise ValueError
        except ValueError:
            raise


class FinallyRaises:
    def __bool__(self):
        try:
            pass
        finally:
            raise ValueError


class Nested:
    def __bool__(self):
        def inner():
            return 9

        class Other:
            pass

        return inner()


class Generator:
    def __bool__(self):
        yield 1


class Stubs:
    def __bool__(self):
        """doc"""
        ...
        raise NotImplementedError("x")

    async def __bool__(self):
        raise NotImplemented


if True:

    class Inside:
        if True:

            async def __bool__(self):
                return


def __bool__(self):
    return 1


class Outer:
    def method(self):
        def __bool__(self):
            return 1
