import httpx
import requests
import requests as r
from typing import Literal

requests.get("a", verify=False)
r.post("a", verify=False)
requests.get("a", verify=0)
requests.get("a", verify=None)
requests.request("a", verify=False, verify_ssl=False)
requests.session("a", verify=False)
requests.stream("a", verify=False)
httpx.stream("a", verify=False)
httpx.AsyncClient(verify=False)
httpx.Client(**kwargs, verify=False)
x: "requests.get('a', verify=False)"
y: list["httpx.get('a', verify=False)"]
