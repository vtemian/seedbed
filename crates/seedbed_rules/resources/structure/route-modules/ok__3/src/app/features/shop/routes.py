from __future__ import annotations

from typing import TYPE_CHECKING

import starlette.routing as routing

from app.web import Route

from . import views as pages
from .views import find

if TYPE_CHECKING:
    from collections.abc import Sequence

ROUTES: Sequence[routing.Route] = [routing.Route("/shop", pages.show), Route("/find", endpoint=find)]
