from dataclasses import dataclass

@dataclass
class BaseHealthCheckBackend:
    errors: list[str]
