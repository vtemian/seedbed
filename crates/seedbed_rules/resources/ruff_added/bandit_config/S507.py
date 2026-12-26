import paramiko
from paramiko import client, AutoAddPolicy

a = paramiko.SSHClient()
a.set_missing_host_key_policy(AutoAddPolicy)
a.set_missing_host_key_policy(client.WarningPolicy())
a.set_missing_host_key_policy(policy=paramiko.AutoAddPolicy())
a.set_missing_host_key_policy(paramiko.RejectPolicy())
a.set_missing_host_key_policy()
a.other(AutoAddPolicy)
b.set_missing_host_key_policy(AutoAddPolicy)
paramiko.SSHClient().set_missing_host_key_policy(AutoAddPolicy)

with paramiko.SSHClient() as c:
    c.set_missing_host_key_policy(AutoAddPolicy)


def d():
    e: client.SSHClient = client.SSHClient()
    e.set_missing_host_key_policy(AutoAddPolicy)
    f = paramiko.SSHClient()
    f = other()
    f.set_missing_host_key_policy(AutoAddPolicy)


class G:
    def __init__(self):
        self.h = paramiko.SSHClient()
        self.h.set_missing_host_key_policy(AutoAddPolicy)


x: "a.set_missing_host_key_policy(AutoAddPolicy)"
