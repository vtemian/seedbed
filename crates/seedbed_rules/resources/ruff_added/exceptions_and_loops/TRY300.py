def effects(x):
    try:
        run()
        return list()
    except E:
        pass
    try:
        run()
        return x.y
    except E:
        pass
    try:
        run()
        return x[0]
    except E:
        pass
    try:
        run()
        return f"{x}"
    except E:
        pass
    try:
        run()
        return "a" + "b"
    except E:
        pass
    try:
        run()
        return x + 1
    except E:
        pass
    try:
        run()
        return
    except E:
        pass
    try:
        run()
        return lambda y=run(): y
    except E:
        pass
