import commands
import os
import popen2
import subprocess
from os import system

command = "ls"
os.system("ls")
os.system(command)
os.system(f"ls {command}")
os.system(*command)
os.system()
os.system(command=command)
system("/bin/ls")
os.popen("ls")
os.popen4("./ls")
popen2.Popen3("ls")
commands.getstatusoutput("ls")
subprocess.getoutput("ls")
os.execl("ls")
os.spawnvpe(1, "ls")
os.startfile("C:ls")
os.system("C:\\ls")
os.system("é:")
os.system("1:")
os.system("")
os.system(b"ls")
os.system(["ls"])
os.system(("/ls", "a"))
os.system([command])
os.system("l" "s")
