import fastapi.testclient
import starlette.testclient as st
from fastapi import testclient
from fastapi.testclient import TestClient
from starlette.testclient import TestClient as Client


def test_api(app):
    fastapi.testclient.TestClient(app)
