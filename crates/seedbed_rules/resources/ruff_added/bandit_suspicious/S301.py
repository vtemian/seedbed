import pickle
import dill as pickle_like
import jsonpickle.unpickler
from typing import Annotated, cast

pickle.load(value)
pickle_like.Unpickler(value)
jsonpickle.unpickler.decode(value)
x: pickle.loads(value) = 1
y: Annotated[int, pickle.loads(value)] = 1
z: list[pickle.loads(value)] = []
cast("pickle.loads(value)", value)
cast(value, pickle.loads(value))
pickle.loads
pickle.dumps(value)


@pickle.load
def decorated():
    pass


def f(a=pickle.load(value)) -> "pickle.loads(value)":
    return a
