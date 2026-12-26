"\400".encode("utf-8")
"\377".encode("utf-8")
"\7".encode()
"é\400".encode(encoding="utf8")
"\\N".encode()
"\x41".encode("UTF-8")
r"\N{x}".encode()
"é".encode()
f"é{1}".encode()
f"a{1}".encode("u8")
"a" f"b".encode("utf")
("a" "b").encode("cp65001")
x: "'a'.encode()"
y: "list['a'.encode('utf-8')]"
