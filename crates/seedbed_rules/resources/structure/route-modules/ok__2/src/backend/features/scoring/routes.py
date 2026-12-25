from fastapi import APIRouter, Depends

from backend.features.scoring import views
from backend.kernel import guards

router = APIRouter()
admin_router = APIRouter(dependencies=[Depends(guards.require_admin)])

router.add_api_route("/session/score", views.own_score, methods=["GET"], response_model=str)
admin_router.add_api_route(
    "/admin/sessions/{session_id}/rescore", views.rescore, methods=["POST"], status_code=204
)
