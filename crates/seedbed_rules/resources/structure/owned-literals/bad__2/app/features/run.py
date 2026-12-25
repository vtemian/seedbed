def run(name):
    """/tmp/ is where it goes"""
    path = "/tmp/" + name
    other = f"/tmp/{name}/out"
    return path, other, r"/tmp/é"
