import fastapi.routing
from fastapi import Depends

from app.features.cart import views
from app.routers import shared

router: fastapi.routing.APIRouter = fastapi.routing.APIRouter(dependencies=[Depends(views.guard)])
router.add_api_route("/cart", views.show, dependencies=[Depends(views.limited(3))])
shared.add_api_route("/shared", views.show)
