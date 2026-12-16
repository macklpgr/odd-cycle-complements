#!/usr/bin/env python3
"""Build all project and port sources afresh, from the pinned Mathlib cache."""
from __future__ import annotations
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PORT = ROOT / "majorization/src"
PROJECT = (ROOT / "lean", ROOT / "formal", PORT)
if not all(os.environ.get(k) for k in ("MATHLIB_ROOT", "LEAN4_ROOT")):
    sys.exit("Set MATHLIB_ROOT and LEAN4_ROOT first. See README.md.")
LIB = Path(os.environ["MATHLIB_ROOT"]).resolve()
CACHE = LIB / ".lake/build/lib/lean"
LEAN = Path(os.environ["LEAN4_ROOT"]).resolve() / "bin/lean"
PIN = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
ENGINE = "797c613eb9b6d4ec95db23e3e00af9ac6657f24b"
PORT_FLAGS = ["-DautoImplicit=false","-DrelaxedAutoImplicit=false",
              "-DElab.async=false","-DmaxHeartbeats=1600000"]
HEADLINES = json.loads((ROOT / "headlines.json").read_text())
TARGETS = json.loads((ROOT / "roots.json").read_text())
BAD = re.compile(r"\b(?:axiom|admit|sorry|sorryAx|unsafe|native_decide|implemented_by|implementedBy|ofReduceBool|extern|run_cmd|compile_inductive)\b|debug\.skipKernelTC")
ALLOWED = {"propext","Classical.choice","Quot.sound"}
IMPORTS = re.compile(r"^(?:public )?import\s+([a-zA-Z][a-zA-Z_0-9.]*)",re.M)

def say(*args):
    print(*args,flush=True)

def need(ok,reason):
    if not ok:
        raise RuntimeError(reason)

def digest(data):
    return sha256(data).hexdigest()

def pin(folder,rev):
    def git(*args):
        return subprocess.check_output(["git",*args],cwd=folder,text=True).strip()
    actual = git("rev-parse","HEAD")
    need(actual == rev and not git("status","--porcelain","--untracked-files=no"),
         f"Unexpected revision or tracked changes under {folder}")
    say("dependency","Mathlib" if folder == LIB else folder.name,actual)

def prepare(names):
    sources,missing,seen,visiting = {},{},set(),set()
    def visit(name):
        if name in seen:
            return
        need(name not in visiting,f"Cycle at {name}")
        visiting.add(name)
        need(re.fullmatch("[a-zA-Z][a-zA-Z_0-9]*(?:[.][a-zA-Z][a-zA-Z_0-9]*)*",name),
             f"Invalid module {name}")
        rel = Path(*name.split("."))
        if name.startswith("Mathlib."):
            if not (CACHE / rel.with_suffix(".olean")).is_file():
                src = LIB / rel.with_suffix(".lean")
                data = src.read_bytes()
                for dep in IMPORTS.findall(data.decode()):
                    if dep.startswith("Mathlib."):
                        visit(dep)
                missing[rel] = (src,data)
        else:
            hits = [d / rel.with_suffix(".lean") for d in PROJECT if (d / rel.with_suffix(".lean")).is_file()]
            need(len(hits)==1,f"Missing or ambiguous {name}: {hits}")
            src = hits[0]
            data = src.read_bytes()
            txt = data.decode()
            for line,body in enumerate(txt.splitlines(),1):
                if BAD.search(body):
                    # The two prose uses of "tree axiom" in the upstream RTree file.
                    if src.name=="RTree.lean" and body.strip().startswith(("by the tree axiom","-- the tree axiom")):
                        continue
                    raise RuntimeError(f"Source review required {src}:{line} {body}")
            for dep in IMPORTS.findall(txt):
                visit(dep)
            sources[name] = (rel,src,data)
        visiting.remove(name)
        seen.add(name)
    for name in names:
        visit(name)
    return sources,missing

def overlay(tree,missing):
    folders = {tree}
    for rel in missing:
        d = tree
        for part in rel.parent.parts:
            d = d / part
            folders.add(d)
    for d in folders:
        d.mkdir(parents=True,exist_ok=True)
    for d in folders:
        base = CACHE / d.relative_to(tree)
        if not base.is_dir():
            continue
        for src in base.iterdir():
            if d==tree and src.name!="Mathlib":
                continue
            link = d / src.name
            if (src.is_dir() or src.suffix in (".olean",".ilean")) and not link.exists():
                link.symlink_to(src,target_is_directory=src.is_dir())

def compile_one(tmp,build,env,threads,rel,src,data,tag,extra):
    local = tmp / rel.with_suffix(".lean")
    local.parent.mkdir(parents=True,exist_ok=True)
    local.write_bytes(data)
    out = build / rel.with_suffix(".olean")
    need(build in out.resolve().parents and not out.exists(),f"Non-fresh output {out}")
    out.parent.mkdir(parents=True,exist_ok=True)
    cmd = [str(LEAN),"-j",str(threads),*extra,"-o",str(out.relative_to(tmp)),str(local.relative_to(tmp))]
    say(tag,digest(data),src.relative_to(LIB if tag=="Mathlib" else ROOT))
    say("+ lean",*cmd[1:])
    proc = subprocess.run(cmd,cwd=tmp,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(proc.stdout,end="",flush=True)
    need(proc.returncode==0,f"Compilation failed for {rel}")
    need(local.read_bytes()==data,f"Staged file changed for {rel}")
    return proc.stdout

def main():
    say("UTC",datetime.now(timezone.utc).isoformat())
    say("command python3 -B check.py")
    for fn in ("check.py","roots.json","headlines.json","lean-toolchain"):
        say("input",digest((ROOT/fn).read_bytes()),fn)
    version = subprocess.check_output([str(LEAN),"--version"],text=True).strip()
    need("version 4.24.0," in version and ENGINE in version,version)
    say(version)
    pin(LIB,PIN)
    manifest = (LIB/"lake-manifest.json").read_bytes()
    need(manifest==(ROOT/"lake-manifest.mathlib.json").read_bytes(),
         "Mathlib manifest has changed")
    say("manifest sha256",digest(manifest))
    base = []
    for item in json.loads(manifest)["packages"]:
        folder=LIB/".lake/packages"/item["name"]
        pin(folder,item["rev"])
        base.append(folder/".lake/build/lib/lean")
    base.extend([CACHE,LEAN.parent.parent/"lib/lean"])
    need(all(":" not in str(p) for p in base),"colon in library path")
    pinned = ":".join(map(str,base))
    sources,missing = prepare(TARGETS)
    files = {p for d in PROJECT for p in d.rglob("*.lean")}
    need({src for _,src,_ in sources.values()}==files, "uncovered local source")
    need(set(HEADLINES)<=set(sources),"missing headline module")
    asked = sorted({decl for group in HEADLINES.values() for decl in group})
    need(all(re.fullmatch(r"[a-zA-Z0-9_.]+",n) for n in asked),"invalid name")
    probe = "".join("import "+n+"\n" for n in TARGETS)
    probe += "".join("#print axioms "+n+"\n" for n in asked)
    say("targets", TARGETS, "local",len(sources),"overlay",len(missing))
    checks = dict(sources)
    checks["CheckPaper"]=(Path("CheckPaper"),ROOT/"CheckPaper.lean",probe.encode())
    reports, warnings = [], []
    with tempfile.TemporaryDirectory(prefix="odd-") as name:
        tmp=Path(name).resolve()
        math=tmp/"extra"
        objects=tmp/"objects"
        objects.mkdir()
        overlay(math,missing)
        env=dict(os.environ,LEAN_PATH=f"{objects}:{math}:{pinned}",LEAN_NUM_THREADS="1")
        for rel,(src,data) in missing.items():
            compile_one(tmp,math,env,1,rel,src,data,"Mathlib",[])
        for module,(rel,src,data) in checks.items():
            flags=PORT_FLAGS if PORT in src.parents else []
            log=compile_one(tmp,objects,env,1,rel,src,data,"source",flags)
            expected=re.findall(r"^#print axioms\s+([^\s]+)",data.decode(),re.M)
            ax=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$",log,re.M)
            pure=re.findall(r"^'([^']+)' does not depend on any axioms$",log,re.M)
            need(len(ax)+len(pure)==len(expected),f"Report mismatch for {module}")
            for theorem,raw in ax:
                got=set(raw.split(", "))
                need(got<=ALLOWED,f"Unexpected axioms for {theorem}: {got-ALLOWED}")
                reports.append(theorem)
            reports.extend(pure)
            ws=[s for s in log.splitlines() if "warning:" in s]
            need(not ws,f"Unexpected linter output in {module}: {ws}")
            need(len(log.splitlines())==len(expected),f"Unexpected diagnostic in {module}")
            warnings.extend(ws)
            if module=="CheckPaper":
                need(sorted([t for t,_ in ax]+pure)==asked,"name mismatch in joint import")
        for key,must in HEADLINES.items():
            if key in sources:
                need(set(must)<=set(reports),f"Missing headline {set(must)-set(reports)}")
        for src,data in [*missing.values(),*((s,d) for _,s,d in sources.values())]:
            need(src.read_bytes()==data,f"Source changed during replay {src}")
    say("PASS",len(missing),"missing Mathlib imports,",len(sources),"proof modules + joint import,",
        len(reports),"axiom reports,",len(warnings),"port linter warnings. Source hashes stable.")
    say("PASS",len(asked),"distinct headline declarations rechecked together.")
    say("UTC",datetime.now(timezone.utc).isoformat())

if __name__=="__main__":
    main()
