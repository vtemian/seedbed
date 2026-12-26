from subprocess import run as execute

execute("ls")
execute("ls", **options)
execute("ls", check=None)
x: "execute('ls')"

try:
    from other import execute as fallback
except ImportError:
    from subprocess import run as fallback

fallback("ls")
