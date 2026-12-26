import httpx
import requests
import requests.adapters
from requests import get as fetch
from .requests import post

requests.get(url)
fetch(url)
post(url)
requests.get(url, **options)
requests.get(url, timeout=0)
requests.get(url, timeout=None)
requests.get(
    url,
    timeout=None,
)
requests.Session()
requests.adapters.get(url)
requests.stream(url)
httpx.get(url)
httpx.get(url, timeout=None)
httpx.stream("GET", url)
httpx.Client()
httpx.AsyncClient(timeout=None)
httpx.Request(url)
session.get(url)


z: "requests.get(url)"
