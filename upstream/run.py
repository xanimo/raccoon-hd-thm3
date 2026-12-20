import json, sys
sys.path.insert(0, "/est")
from estimator import LWE, SIS, ND
from estimator.lwe_parameters import LWEParameters
from estimator.sis_parameters import SISParameters
sets = json.load(open("/run/sets.json"))
for name, p in sets.items():
    n, m, q = p["N"] * p["l"], p["N"] * p["k"], int(p["q"])
    print("==", name, "my blocks", p["mine"], flush=True)
    for tag, s in (("key", p["sigma_t"]), ("hint", p["sigma"])):
        prm = LWEParameters(n=n, q=q, Xs=ND.DiscreteGaussian(s), Xe=ND.DiscreteGaussian(s), m=m, tag=name + " " + tag)
        print("-- lwe", tag, "sigma", s, flush=True)
        r = LWE.estimate(prm, jobs=4)
    sp = SISParameters(n=m, q=q, length_bound=p["BM"], m=p["N"] * (p["k"] + p["l"] + 1), norm=2, tag=name + " sis")
    print("-- sis bound", p["BM"], flush=True)
    r = SIS.estimate(sp)
