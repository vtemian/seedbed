from fastapi import APIRouter

from app.features.shop import views

router = APIRouter()
router.add_api_route("/shop", views.show)
