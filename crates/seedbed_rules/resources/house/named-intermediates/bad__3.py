a.__getitem__(1)
a.__setitem__(1, 2)
a.__delitem__(1)
a.__getattr__("x")
object.__setattr__(a, "x", 1)
a.__delattr__("x")


class B:
    def c(self):
        super().__contains__(1)
