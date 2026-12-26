import selfpkg.inner.leaf
import selfpkg.inner.leaf as other
import selfpkg.inner
import selfpkg.leaf
from selfpkg.inner import leaf
from selfpkg.inner import other, leaf as renamed
from selfpkg import leaf
from . import leaf
from .. import leaf
from .. import inner
from ..inner import leaf
from ... import leaf
from .leaf import leaf
from selfpkg.inner.leaf import leaf


def load():
    from . import leaf
    return leaf
