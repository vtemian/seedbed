from app.kernel.events import Telemetry
from app.kernel.events import Other as Telemetry
import app.Telemetry.inner


async def score(events, Telemetry=None):
    return events.Telemetry, Telemetry


def late(x: "list[Telemetry]") -> None:
    match x:
        case Telemetry():
            f"{Telemetry}"
