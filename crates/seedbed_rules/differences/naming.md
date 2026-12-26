# Differences from ruff: naming

## invalid-function-name

### stub-package

ruff takes a folder for a package only when it holds `__init__.py`. In a package of stubs, with
`__init__.pyi` alone, it does not know that `BaseHTTPRequestHandler` in `http/server.pyi` is
`http.server.BaseHTTPRequestHandler`, so it reports `do_GET` in a class with that base. PEP 561 stub
packages have no `__init__.py`. seedbed takes either file.
