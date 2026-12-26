import paramiko
from paramiko import exec_command as run_remote

paramiko.exec_command("ls")
run_remote("ls")
client = paramiko.SSHClient()
client.exec_command("ls")
paramiko.client.exec_command("ls")
