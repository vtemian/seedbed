try:
    run()
except ValueError as e:
    pass
match value:
    case [a, *b]:
        pass
    case {"key": c, **d}:
        pass
    case Point(x=0) as f:
        pass
