from subprocess import Popen

Popen(preexec_fn=f)
Popen(preexec_fn=False)
Popen(**{"preexec_fn": f})
x: "Popen(preexec_fn=f)"
