from typing import Annotated

x = y = 0
"%s %s" % {}
"%s %s" % (x,)
"%s %s" % (*x,)
"%s %s" % "a"
"%s %s" % ("a" if x else "b")
"%s %s" % (1 if x else "b")
"%s %s" % (1 if x else 1.0)
"%s %s" % (x or 1)
"%s %s" % (-True)
"%s %s" % (~1.0)
"%s %s" % (1 + "")
"%s %s" % (1 + 2)
"%s %s" % (x + 2)
"%s %s" % ("%s" % x)
"%s %s" % (x % "a")
"%s %s" % (y := [1])
"%s %s" % (lambda: 0)
"%s %s" % f"a"
"%s %s" % (1, 2) % 3
"nothing" % x
"nothing" % 1
"nothing" % ()
"%(a)s" % 1
"%% %s" % (1, 2)

quoted: Annotated[int, "Annotated[int, '%s %s' % (1,)]"]
