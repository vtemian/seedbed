for item in items:
    try:
        load(item)
    except ValueError:
        skip(item)

while waiting:
    try:
        step()
    except ValueError:
        stop()

for item in items:
    try:
        load(item)
    except ValueError:
        break

for item in items:
    try:
        load(item)
    finally:
        close(item)

try:
    for item in items:
        load(item)
except ValueError:
    pass
