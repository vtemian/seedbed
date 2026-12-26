import os
import subprocess
from builtins import list as listing


def run(command, shell=False):
    return command


run("ls", shell=True)
run("ls", shell="yes")
run("ls", shell=False)
run("ls", shell=command)
run("ls", shell=listing([1]))
os.system("ls", shell=True)
os.execl("ls", shell=1)
subprocess.run("ls", shell=True)
subprocess.getoutput("ls", shell=True)
thing.run("ls", shell=True)
