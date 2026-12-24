from helpers import subprocess

subprocess.run(["ls"])
launch(subprocess.Popen, ["ls"])
launch(using=subprocess.check_output)
