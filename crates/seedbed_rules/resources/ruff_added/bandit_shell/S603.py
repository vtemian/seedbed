import subprocess
import sys
from subprocess import Popen

command = "ls"
subprocess.run(command, shell=True)
subprocess.run("ls", shell=1)
subprocess.run(command, shell=[1])
subprocess.run(command, shell=[*command])
subprocess.run(command, shell={**command})
subprocess.run(command, shell={"a": 1})
subprocess.run(command, shell=list([1]))
subprocess.run(command, shell=list([]))
subprocess.run(command, shell=list(command))
subprocess.run(command, shell=tuple("x"))
subprocess.run(command, shell=set(True))
subprocess.run(command, shell=0)
subprocess.run(command, shell=0.0)
subprocess.run(command, shell=2.5)
subprocess.run(command, shell=0j)
subprocess.run(command, shell=None)
subprocess.run(command, shell=False)
subprocess.run(command, shell=...)
subprocess.run(command, shell="")
subprocess.run(command, shell=b"x")
subprocess.run(command, shell=f"")
subprocess.run(command, shell=f"{''}")
subprocess.run(command, shell=f"{1}")
subprocess.run(command, shell=f"{command}")
subprocess.run(command, shell=f"{command=}")
subprocess.run(command, shell=f"a{command}")
subprocess.run(command, shell=f"{[command]}")
subprocess.run(command, shell=f"{command if 1 else 'a'}")
subprocess.run(command, shell=f"{f'{1}'}")
subprocess.run(command, shell=lambda: 1)
subprocess.run(command, shell=command)
subprocess.run(command, shell=not command)
subprocess.run(*command, shell=True)
subprocess.run(args=command, shell=True)
subprocess.run(shell=True)
Popen(["ls", "-l"])
Popen(["ls", command])
Popen([sys.executable, "-m"])
Popen(("ls",))
Popen(sys.executable)
Popen(value := "ls")
Popen(value := command)
Popen(*command)
Popen("a", *command)
Popen(command, **command)


def nested():
    from subprocess import check_output

    check_output(command, shell=True)


def quoted(a: "subprocess.run(command, shell=True)"):
    return a


subprocess.getoutput(command)
