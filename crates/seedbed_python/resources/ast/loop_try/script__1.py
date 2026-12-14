import os

total = 0
for i, item in enumerate(items):
    try:
        total += int(item)
    except ValueError as e:
        print(f"bad {item!r}: {e}")
        continue
    except (TypeError, KeyError):
        break
    else:
        total += 1
    finally:
        print(total)
