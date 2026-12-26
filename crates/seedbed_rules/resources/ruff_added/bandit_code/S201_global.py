from flask import Flask

app = Flask(x)
other = 1
made = Flask(x)
bare: int


def a():
    app.run(debug=True)


def b():
    global app, other, made
    app = 1
    other = Flask(x)
    made = Flask(x)


def c():
    other.run(debug=True)

    def d():
        app.run(debug=True)


def e():
    global later
    later = Flask(x)


def f():
    later.run(debug=True)


def g():
    global app
    app.run(debug=True)
    app = 1


def h():
    global app
    app = 1
    app.run(debug=True)


def i():
    global own
    own = Flask(x)
    own.run(debug=True)


def j():
    held = 1

    def k():
        nonlocal held
        held = Flask(x)

    held.run(debug=True)


def l():
    kept = Flask(x)

    def m():
        nonlocal kept
        kept = 1

    kept.run(debug=True)


app.run(debug=True)
other.run(debug=True)
