import builtins


def shapes(*args, plain, annotated: list, **kwargs):
    listed = [1]
    texts = "a" + "b"
    formatted = "%s" % plain
    repeated = "a" * 3
    wrong = "a" * True
    mixed = [] or ()
    chosen = [] if plain else []
    made = sorted(plain)
    made_too = builtins.list(plain)
    first, second = [], {}
    walrus = (inner := {1})
    with range(3) as ranged:
        pass
    if len(listed):
        pass
    if len(texts) and len(formatted) and len(repeated):
        pass
    if len(wrong) or len(mixed) or len(chosen):
        pass
    while not len(made):
        pass
    assert len(made_too), len(listed)
    x = len(first) if len(second) else len(walrus)
    y = not len(inner)
    z = bool(len(ranged))
    w = bool(len(args)), bool(len(kwargs)), bool(len(plain)), bool(len(annotated))
    v = [i for i in listed if len(listed)]
    u = bool(len([1]) or len({}.keys()) or len(x for x in listed))
    t = f(len(listed))
    s = len(listed) and len(listed)
    if (n := len(listed)):
        pass
    if len(listed) > 0:
        pass
    if len(listed, 1) or len(obj=listed) or len(*listed):
        pass
    match plain:
        case _ if len(listed):
            pass
    if len(listed):
        pass
    elif len(texts):
        pass
    return builtins.len(listed) if builtins.len(listed) else 0


def rebound():
    data = [1]
    data = other()
    if len(data):
        pass
    later = other()
    if len(later):
        pass
    later = []
    del made
    total += []
    if len(total):
        pass


module_level = []


def reads_outer():
    if len(module_level):
        pass
    if [1 for _ in range(3) if len(module_level)]:
        pass


if len(module_level):
    pass


def shadowed(len):
    if len([]):
        pass
quoted_test: "Literal[not len([])]"
