match = 1
case = 2
type = 3
_ = 4
type X = int
match x:
    case 1:
        pass
    case _:
        pass
match(case, type, _)
