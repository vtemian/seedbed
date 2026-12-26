table = "t"
value = 1

q = "SELECT * FROM " + table
q = "select " + value + " from t"
q = "select a from t " "where x " + value
q = "select a" " from t " + value
q = value + "select a from t "
q = value + value
q = "delete from " + table + value
q = ("delete\n" + "from " + table)
q = "insert into t values " + value
q = "replace into t values " + value
q = "update t set a=" + value
q = "xselect a from t " + value
q = "select a from" + value
q = "select  from t" + value
q = "select from t" + value
q = "select a\nfrom t " + value
q = "select a from t" % value
q = "select a from t " % value
q = "select a\nfrom t " % value
q = "select a\n    from t " % value
q = "\nselect a from t " % value
q = "é select a from t " % value
q = "éselect a from t " % value
q = "select a from t " % value % value
q = "select a from t {}".format(value)
q = "select a from t {}".format
q = b"select a from t " % value
q = value % "select a from t "
q = f"select a from t {value}"
q = f"select a from t "
q = f"select a from t " f"{value}"
q = "select a " f"from t {value}"
q = f"""select a
from t {value}"""
q = f"select a\nfrom t {value}"
q = f"{value} select a from t "
q = f"select a from {value}"
q = f"select {value} from t"
q = f"select {value:from t } x"
q = f"select a from t {value}" + value
q = "a" + f"select a from t {value}"
q = ["select a from t "] + value
q = "select a from t " * 2 + value
q = "select a from t " + (value or 1)
q = (value or "select a from t ") + value
q = ("select a from t " if value else 1) + value
q = str("select a from t ") + value
q = "select " + str(value) + " from t"
q = "select " + value.name + " from " + table[0]
q = "select " + {"a": value}["a"] + " from t"
q = "select " + (lambda: value)() + " from t"
q = "select " + [a for a in value][0] + " from t"
q = "select " + call(a, b=1, *c, **d) + " from t"
q = "select " + (-value) + " from t"
q = "select" + select + from_ + "t"
q = -value + "select a from t "
q = not "select a from t "
q = "select a from t " + value + "x"


def annotated(x: "'select a from t ' + y"):
    return x
