RULES = {"a": lambda: "x"}
ORDERED = [1, (2, lambda: 3)]
PICKED = sorted(["a"], key=lambda value: value)
LAZY: object = None or (lambda: "x")
FINE = "x"
