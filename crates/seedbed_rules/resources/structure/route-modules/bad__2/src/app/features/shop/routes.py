from starlette.routing import Mount, Route

from app.features.shop import views

PREFIX = "/shop"
ROUTES = [Route(PREFIX, views.show), Mount("/files")]
ROUTES = [Route(path, views.show) for path in ("/a", "/b")]
ROUTES: list[Route]
ROUTES += [Route("/c", views.show)]
PAGES = [Route("/d", views.show)]
ROUTES = [Route("/e", lambda request: None), Route((path := "/f"), views.show)]


def helper():
    return ROUTES
