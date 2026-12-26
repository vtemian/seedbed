import datetime
from datetime import timezone as zone

a: "datetime.timezone.utc"
b: "list[zone.utc]"
zone.utc = 1
f"{datetime.timezone.utc}"
