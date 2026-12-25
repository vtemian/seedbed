from app import app, attribute, validator
import pydantic
from pydantic import (
    field_serializer,
    field_validator,
    model_serializer,
    model_validator,
    root_validator,
)
from pytest import fixture


@app.get
def on_get():
    return 1


@app.post(1)
def on_post():
    return 1


@app.put
def on_put():
    return 1


@app.patch(1)
def on_patch():
    return 1


@app.delete
def on_delete():
    return 1


@app.head(1)
def on_head():
    return 1


@app.options
def on_options():
    return 1


@app.route(1)
def on_route():
    return 1


@app.websocket
def on_websocket():
    return 1


@app.middleware(1)
def on_middleware():
    return 1


@app.exception_handler
def on_exception_handler():
    return 1


@app.on_event(1)
def on_on_event():
    return 1


@app.task
def on_task():
    return 1


@app.command(1)
def on_command():
    return 1


@app.callback
def on_callback():
    return 1


@app.fixture(1)
def on_fixture():
    return 1


@app.listens_for
def on_listens_for():
    return 1


@app.api.v1.get("/")
async def nested():
    return 1


@fixture
def bare():
    return 1


@fixture(scope="session")
def scoped():
    return 1


class Checks:
    @validator
    def one(self):
        return 1

    @field_validator("a")
    @classmethod
    def two(cls):
        return cls

    @model_serializer
    def three(self):
        return 1

    @property
    @app.callback
    def four(self):
        return 1


print(Checks)


class Models:
    @root_validator
    def five(cls):
        return cls

    @model_validator(mode="after")
    def six(self):
        return self

    @pydantic.field_validator("b")
    def seven(cls):
        return cls

    @field_serializer("a")
    def eight(self):
        return 1

    @attribute.validator
    def nine(self):
        return 1


print(Models)
