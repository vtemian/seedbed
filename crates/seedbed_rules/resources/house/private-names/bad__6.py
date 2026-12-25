match value:
    case {"a": 1, **_rest}:
        pass
    case [{**_inner}]:
        pass
