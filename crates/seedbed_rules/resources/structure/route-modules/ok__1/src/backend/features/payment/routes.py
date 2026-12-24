from backend.features.payment import views
from backend.features.payment.schemas import Receipt
from backend.kernel import stripe
from backend.kernel.web import NO_CONTENT, Route

ROUTES = (
    Route("GET", "/payments", views.payments, returns=list[Receipt]),
    Route("POST", stripe.WEBHOOK_PATH.removeprefix("/api"), views.webhook, status=NO_CONTENT),
)
