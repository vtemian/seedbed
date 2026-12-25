import tempfile
from tempfile import mktemp

tempfile.mktemp()
mktemp(suffix=".txt")
tempfile.mkstemp()
tempfile.mkdtemp()
