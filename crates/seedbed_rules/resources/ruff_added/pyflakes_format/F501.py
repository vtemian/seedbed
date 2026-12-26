from typing import Annotated

x = 0
"%" % x
"%(a" % x
"%(a)" % x
"%99999999999d" % x
"%.99999999999d" % x
"%lld" % x
"% %" % x
"%b" % x
b"%" % x
f"%{x}" % x
"%" "" % x
x % "%"

quoted: Annotated[int, "Annotated[int, '%' % x]"]
