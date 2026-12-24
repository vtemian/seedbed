from fastapi import APIRouter

from app import registry
from app.features.shop import views

router = APIRouter()
table = registry.APIRouter()

router.add_api_route("/shop", views.show)
table.add_api_route("/shop", views.show)
router.include_router(router)
router.add_api_route("/lambda", lambda: None)


@router.get("/inline")
async def inline():
    return None


for path in ("/a", "/b"):
    router.add_api_route(path, views.show)
