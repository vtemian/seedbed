from django.db.models import Model
from health_check.backends import BaseHealthCheckBackend


class Base(BaseHealthCheckBackend):
    def check_status(self) -> None:
        print(self)


class Disk(Base):
    def check_status(self) -> None:
        self.errors.append("full")


class Reading(Model):
    class Meta(Model.Meta):
        ordering = ["id"]

    def close(self) -> None:
        self.save()
