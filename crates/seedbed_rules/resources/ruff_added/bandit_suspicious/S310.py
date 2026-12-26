import urllib.request
from six.moves.urllib.request import urlopen as six_open
from urllib.request import Request, urlopen, urlretrieve

web = "http://x"
twice = "http://x"
twice = value
walrus = (other := "https://x")
pair, second = "http://a", "file://b"
annotated: str = "  http://x"

urlopen(web)
urlopen(twice)
urlopen(walrus)
urlopen(other)
urlopen(pair)
urlopen(second)
urlopen(annotated)
urlopen(url="https://x")
urlopen("https://x" + value)
urlopen(f"https://{value}")
urlopen(f"{value}https://")
urlopen("https://x", *value)
urlopen("https://x", **value)
urlopen(b"https://x")
urlopen("HTTP://x")
urlopen("x" + "https://x")
urlopen()
urlopen(Request("https://x"))
urlopen(Request(web))
urlopen(Request(value))
urlopen(Request("https://x", *value))
urlopen(urllib.request.Request(url="http://x"))
urlopen(urllib.request.urlopen("http://x"))
Request("https://x")
Request(web)
Request(value)
Request("http://x", *value)
Request(Request("http://x"))
six_open("http://x")
urlretrieve("ftp://x")
urllib.request.URLopener()
urllib.request.FancyURLopener("http://x")


def late():
    local = "http://x"
    urlopen(local)
    urlopen(web)
    urlopen(twice)


with "https://x" as opened:
    urlopen(opened)
for looped in ["http://x"]:
    urlopen(looped)
