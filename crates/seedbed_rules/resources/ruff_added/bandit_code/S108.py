import tempfile
import tempfile as tf
from tempfile import mkstemp

open("/tmp/a")
open(f"/var/tmp/{x}")
open(f"{x}/dev/shm")
open(f"/tmpx{x}/tmp")
tempfile.mkdtemp(dir="/tmp")
tf.mkdtemp("/tmp")
mkstemp(dir="/tmp")
mkstemp(f"/tmp{x}")
mkstemp(["/tmp"])
mkstemp(x or "/tmp")
tempfile("/tmp")
f(*"/tmp")
f(b"/tmp", "/tmp")
x = "/tmpfoo"
x = "tmp"
x = "\x2ftmp"
x: "/tmp/x"


class A(B, c="/tmp"):
    """/tmp"""


def annotated(a: "/tmp", *b: "/var/tmp") -> "/dev/shm":
    c: "/tmp/local" = "/tmp/value"
    d: list["/tmp/inner"]
    e: "/tmp" | None


y: "list['/tmp/nested']"
z: "'/tmp/twice'"
T = TypeVar("T", bound="/tmp/bound")
