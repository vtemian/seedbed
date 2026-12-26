# Differences from ruff: bandit_suspicious

## suspicious-xml-element-tree-usage

### stub-package

ruff takes a folder for a package only when it holds `__init__.py`, so it resolves no relative
import in a package of stubs with `__init__.pyi` alone. seedbed takes either file and reports
`from .ElementTree import fromstring` followed by `fromstring(path)` in `xml/etree/ElementInclude.pyi`.

## suspicious-xml-expat-reader-usage

### stub-package

See `suspicious-xml-element-tree-usage`: `from .expatreader import create_parser` in
`xml/sax/__init__.pyi`.
