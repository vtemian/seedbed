import tempfile

a: "tempfile.mkdtemp('/tmp')"
b: "open('/tmp/x')"
c: "tempfile.mkdtemp(dir='/tmp')"
