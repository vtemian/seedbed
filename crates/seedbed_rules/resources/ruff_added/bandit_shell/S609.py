import os
import subprocess

os.system("tar *")
os.system("chmod 777 *")
os.system(["chown", "*"])
os.system(("chown", "*"))
os.system("ls *")
os.system("tar x")
os.popen("rsync a/* b")
os.execl("tar *")
subprocess.run("tar *", shell=True)
subprocess.run("tar *", shell="y")
subprocess.run("tar *")
subprocess.run(["tar", "*", value], shell=True)
subprocess.run(args=["chmod", "*.py"], shell=True)
os.system(f"tar {value} *")
