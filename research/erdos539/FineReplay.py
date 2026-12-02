"""Check both #539 results using prebuilt FormalConjectures/Mathlib libraries.

Usage: python FineReplay.py FC LOWER UPPER NEW_BUILD_DIRECTORY
Pass local paths of the three pinned git checkouts listed in README.md.
No network operation, mutation of source checkouts, or package installation.
"""
import os
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
fc, lower, upper, build = [Path(s).resolve() for s in sys.argv[1:]]
sources = {
    fc: "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    lower: "78e0a02a462321e110c182b58e48dbbb8280ad4b",
    upper: "79897cf9241390eb168572f4a481e29e0e64b5f7",
}
for repo, pin in sources.items():
    current = subprocess.check_output(["git","-C",str(repo),"rev-parse","HEAD"], text=True).strip()
    if pin != current:
        raise ValueError("Wrong checkout revision: "+str(repo))
build.mkdir(parents=True,exist_ok=False)
libs = [build,fc/".lake/build/lib/lean"]
libs += [p/".lake/build/lib/lean" for p in (fc/".lake/packages").iterdir() if p.is_dir()]
env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,libs)),LEAN_NUM_THREADS="2")
local = set("FineBridge FineScalar FineGrowth FineInduction FineUpper FineBounds CompressAxes SparseProjection AnchorComb AnchorInduction AnchorScalar Boxes CofactorBridge CofactorGrowth FixedBeta FixedJoin FixedLower FixedOrders FixedScale FixedUpper FixedValues MinComb Stretched StretchedLower UniformUpper".split())
done = set()
def external(repo, path):
    return subprocess.check_output(["git","-C",str(repo),"show",sources[repo]+":"+path]).decode("utf-8").replace("\r\n","\n")
def run(key):
    key = key.replace("«","").replace("»","")
    if key in done: return
    if not re.fullmatch(r"\w+(\.\w+)*",key): raise ValueError(key)
    name=key.replace(".","/")+".lean"
    if key in local:
        source=(root/name).read_text(encoding="utf-8")
    elif key=="FormalConjectures.ErdosProblems.539":
        source=external(fc,name)
    elif key.startswith("Erdos539."):
        source=external(upper,"lean/"+name)
        if key=="Erdos539.Iteration":
            source=source.replace("simp [IterIndex]\n      infer_instance","change Fintype Bool\n      infer_instance")
            source=re.sub(r"simpa \[iterFamily, iter[AB], iter\w+Const\] using (card_\w+ W hW)",r"exact \1",source)
    elif (lower/"lean"/name).is_file():
        source=external(lower,"lean/"+name)
    elif (lower/"vendor/pfr"/name).is_file():
        source=external(lower,"vendor/pfr/"+name)
    else:
        return  # Mathlib, Lean, and other prebuilt FC dependencies.
    done.add(key)
    for dep in re.findall(r"^(?:(?:private|public|meta) )*import (\S+)",source,re.M):
        run(dep)
    dest=build/name
    dest.parent.mkdir(parents=True,exist_ok=True)
    dest.write_text(source,encoding="utf-8")
    print("Checking",key,flush=True)
    log=dest.with_suffix(".audit.txt")
    with log.open("wb") as f:
        subprocess.run(["lean","+leanprover/lean4:v4.33.1","-o",str(dest.with_suffix(".olean")),name],
            env=env,cwd=build,stdout=f,stderr=subprocess.STDOUT,check=True)
    return log.read_text(encoding="utf-8")
for mod in ["FineBounds","FixedOrders","FixedValues"]:
    run(mod)
# Make the audit independent of which files include #print directives.
names=["Erdos539.fine_bounds","Erdos539.fine_log_correction","Fixed539.exists_fixed_orders",
       "Fixed539.beta_lower","Fixed539.beta_pow_two","Fixed539.beta_three","Fixed539.beta_four"]
src="import FineBounds\nimport FixedOrders\nimport FixedValues\n\n/-! Audit target statements and their axioms. -/\n"
src+="".join("#check "+n+"\n#print axioms "+n+"\n" for n in names)
(build/"FineAudit.lean").write_text(src,encoding="utf-8")
output=subprocess.check_output(["lean","+leanprover/lean4:v4.33.1","FineAudit.lean"],env=env,cwd=build)
(build/"FineAudit.txt").write_bytes(output)
text=output.decode("utf-8")
for name in names:
    match=re.search("'"+re.escape(name)+r"' depends on axioms:\s*\[([^\]]*)\]",text)
    if not match or not set(x.strip() for x in match[1].split(",")) <= {"propext","Classical.choice","Quot.sound"}:
        raise RuntimeError("Unexpected audit for "+name)
print("PASS",len(done),"rebuilt modules and",len(names),"axiom checks")

