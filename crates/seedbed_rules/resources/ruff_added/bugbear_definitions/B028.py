import warnings
from warnings import warn

warnings.warn("a")
warn("a", UserWarning)
warn("a", UserWarning, 2)
warn("a", stacklevel=2)
warn("a", skip_file_prefixes=())
warn("a", skip_file_prefixes=("a",))
warn("a", skip_file_prefixes=x)
warn(*a)
warn("a", **k)
x: "warn('a')" = 1
