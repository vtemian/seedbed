from starlette.routing import Route

from app.features.shop import views

ROUTES = [Route("/shop", views.show), Route("/later", views.later)]
