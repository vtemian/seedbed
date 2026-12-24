import os
import os as layer

os.system("ls")
os.popen("ls")
os.execv("/bin/ls", [])
os.execlpe("ls", "ls", {})
os.spawnlp(os.P_WAIT, "ls", "ls")
os.posix_spawnp("ls", [], {})
os.fork()
os.forkpty()
layer.system("ls")
runner = os.execvp
schedule(os.system, "ls")
alias = os
alias.fork()
