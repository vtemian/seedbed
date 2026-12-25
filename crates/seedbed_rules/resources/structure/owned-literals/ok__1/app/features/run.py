def run(row, name):
    status = row.status
    value = row["status"]
    call(status=status, value={status: 1}, other={"state": 2})
    path = f"{name}/tmp/"
    bytes_path = b"/tmp/x"
    telemetry = "see /tmp/ Telemetry"
    return TelemetryKind, path, bytes_path, telemetry
