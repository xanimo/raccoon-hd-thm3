import json, sys
sys.path.insert(0, "/est")
from estimator import SIS
from estimator.sis_parameters import SISParameters
for name, p in json.load(open("/run/sets-sis.json")).items():
    sp = SISParameters(n=p["N"] * p["k"], q=int(p["q"]), length_bound=p["BM"], m=p["N"] * (p["k"] + p["l"] + 1), norm=2, tag=name)
    print("==", name, "sis bound", p["BM"], "my block", p["mine"], flush=True)
    SIS.estimate(sp)
