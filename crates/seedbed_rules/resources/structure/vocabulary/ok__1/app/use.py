ONE = ["done", "other"]
NONE = {"status": "done", "other": "queued"}
call("queued", "done")
name = "done"
text = f"done {name} queued"
if name == "Done":
    pass
if name.startswith("done"):
    pass
match name:
    case {"queued": _}:
        pass
    case _:
        pass
