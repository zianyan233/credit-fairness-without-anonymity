"""Fresh, fail-closed build of the main assertions and exact numerical checks."""
from pathlib import Path
import json, os, re, subprocess, sys, tempfile

ROOT=Path(__file__).resolve().parents[1]
modules={
    "Model": ["saturation", "update"],
    "Five": ["Five.role", "Five.total", "Five.single", "Five.common", "Five.project", "Five.generated"],
    "Forcing": ["Five.exact_row", "Five.zero_middle", "Five.truth_prefix",
                "Five.truth_last", "Five.report_last"],
    "Impossibility": ["online_rows", "Five.evaluate", "Five.individual", "Five.both", "Five.unavoidable",
                      "Five.impossible"],
    "Block": ["Block." + n for n in ("unilateral","under","loaded","shared","generate")],
    "Dynamics": ["Block." + n for n in ("initial","repay","idle","final_truth","first_lie","debt","final_lie")],
    "Horizon": ["Block." + n for n in ("paired","honest","worth","menu","linear_gain","impossible")],
}

def require(b,msg):
    if not b:
        raise RuntimeError(msg)

def replay():
    version=subprocess.check_output(["lean","--version"],text=True).strip()
    print(version,flush=True)
    require("version 4.33.1," in version,"expected Lean 4.33.1")
    done=0
    require({f.stem for f in (ROOT/"lean").glob("*.lean")} == set(modules),"unexpected modules")
    with tempfile.TemporaryDirectory() as d:
        env=dict(os.environ,LEAN_NUM_THREADS="2")
        external=[str(Path(x).resolve()) for x in os.environ.get("LEAN_PATH","").split(os.pathsep) if x]
        env["LEAN_PATH"]=os.pathsep.join([d]+external)
        for mod,wanted in modules.items():
            src=ROOT/"lean"/(mod+".lean")
            data=src.read_text()
            forbidden=r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by|partial|extern|run_tac|elab|macro)\b"
            require(re.search(forbidden,data) is None,mod+": forbidden syntax")
            (Path(d)/src.name).write_text(data)
            job=subprocess.run(["lean","-DwarningAsError=true","-o",mod+".olean",src.name],
                               cwd=d,env=env,capture_output=True,text=True)
            log=(job.stdout+job.stderr).strip()
            print(log,flush=True)
            require(job.returncode==0 and not re.search(r"warning:|error:|sorryAx",log),mod+": build")
            reports=re.findall(r"'Credit\.([^']+)' depends on axioms: \[([^\]]*)\]",log)
            require(len(reports)==data.count("#print axioms") and [n for n,_ in reports]==wanted,
                    mod+": missing report")
            for n,axs in reports:
                require(set(axs.split(", ")) <= {"propext","Classical.choice","Quot.sound"},n)
                done+=1
    print(f"PASS {len(modules)} Lean modules, {done} explicit axiom reports",flush=True)
    for name in ("exact","horizon"):
        src=ROOT/"verification"/(name+".py")
        got=json.loads(subprocess.check_output([sys.executable,"-B",str(src)],text=True))
        require(got==json.loads(src.with_suffix(".json").read_text()),name+": mismatched replay")
        print(name, json.dumps(got,sort_keys=True),flush=True)
    print("Independent exact checks PASS",flush=True)

if __name__=="__main__":
    replay()
