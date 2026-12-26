f(password="x")
f(password="")
f(password=b"x")
f(password=f"x")
f(passwd=x)
f(**{"password": "x"})
f(a, token="a" "b")


class A(B, password="x"):
    pass


@decorator(secret="x")
def g():
    pass


y: "f(password='x')"
