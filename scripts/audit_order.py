"""Build the pinned project with a shared Lake package directory and independently audit order rectangles."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

def run(project,cache,out):
    project,cache=project.resolve(),cache.resolve()
    chain=(project/"lean-toolchain").read_text().strip()
    assert chain==(cache/"lean-toolchain").read_text().strip()
    packages=cache/".lake/packages"
    for row in json.loads((project/"lake-manifest.json").read_bytes())["packages"]:
        assert subprocess.check_output(["git","-C",packages/row["name"],"rev-parse","HEAD"],text=True).strip()==row["rev"]
    lake=Path.home()/".elan/toolchains"/chain.replace("/",'--').replace(":","---")/"bin/lake"
    env=dict(os.environ,PATH=str(lake.parent)+os.pathsep+os.environ["PATH"],LEAN_NUM_THREADS="1")
    module=project/"AllocationCertificates/OrderRectangles.lean"
    text=module.read_text();targets=["OrderRectangles."+t for t in re.findall(r"^theorem (\w+)",text,re.M)]
    assert targets and not re.search(r"\b(axiom|admit|sorry|native_decide)\b",text)
    out.mkdir()
    with TemporaryDirectory(dir=Path.home(),prefix="order-covers-") as tmp:
        tmp=Path(tmp)
        for name in ["lean-toolchain","lake-manifest.json","lakefile.toml","AllocationCertificates.lean"]:
            shutil.copy2(project/name,tmp/name)
        shutil.copytree(project/"AllocationCertificates",tmp/"AllocationCertificates")
        (tmp/".lake").mkdir();(tmp/".lake/packages").symlink_to(packages,target_is_directory=True)
        pins="import AllocationCertificates.OrderRectangles\nopen OrderRectangles\nexample (i j : ℕ) : (merged 0 1 i j ∧ ¬i≤j) ↔ i=1 ∧ j=0 := unique_false 0 1 i j (by decide)\n"
        (tmp/"Audit.lean").write_text(pins+"".join("#print axioms "+t+"\n" for t in targets))
        for name,args in [("build",["--old","--wfail","build"]),("axioms",["env","lean","-j1","-DwarningAsError=true","Audit.lean"])]:
            with (out/(name+".log")).open("x") as f:
                code=subprocess.run([lake,*args],cwd=tmp,env=env,stdout=f,stderr=subprocess.STDOUT,stdin=subprocess.DEVNULL,timeout=300).returncode
            log=(out/(name+".log")).read_text()
            if code or re.search(r"(?:^|\s)(warning|error):",log):raise RuntimeError(log[-5000:])
        ax={name:sorted(x.strip() for x in vals.split(",") if x.strip()) for name,vals in re.findall(
            r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)}
        assert set(ax)==set(targets) and all(set(a)<={"Classical.choice","propext","Quot.sound"} for a in ax.values())
    (out/"verified.json").write_text(json.dumps(dict(axioms=ax,module_sha256=sha256(module.read_bytes()).hexdigest(),toolchain=chain,warnings=0,pins=1),indent=2,sort_keys=True)+"\n")
    print(len(targets),"audited")
if __name__=="__main__":
    p=ArgumentParser()
    for name in ("project","cache","out"):p.add_argument(name,type=Path)
    a=p.parse_args();run(a.project,a.cache,a.out)
