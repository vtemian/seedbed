from backend.features.payment.schemas import MAX_NAME

NOT_SET_UP = "payments are not set up"
TOO_LONG = f"a name holds {MAX_NAME:,} characters"
PROBLEMS = {
    "name": TOO_LONG,
}
KEYS: str = ", ".join(PROBLEMS)
