from app import app, get, table, task


@get
def first():
    return 1


@app.getter
def second():
    return 2


@table["get"]
def third():
    return 3


@app.get.other
def fourth():
    return 4


@app.get("/")
def fifth(request):
    return 5


@task
def sixth():
    return 6


@app.get
class Seventh:
    pass


@validator_of
def eighth():
    return 8
