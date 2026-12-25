def save(row):
    a = {"status": "done"}
    b = {
        "id": 1,
        "status": row,
    }
    return {**row, "status": None}
