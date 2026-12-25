from fastapi import Request

from backend.features.scoring import messages
from backend.kernel.errors import NotFoundError


async def own_score(request: Request) -> str:
    score = request.state.score
    if score is None:
        raise NotFoundError(messages.SCORE_NOT_READY)

    return score


async def rescore(session_id: str) -> None:
    return None
