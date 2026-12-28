"""Mutate every leaf and remove every top-level field."""
from pathlib import Path
import json,verify
from copy import deepcopy
def edits(x):
    if type(x) in (list,dict):
        for k in (range(len(x)) if type(x)==list else x):
            for val in edits(x[k]):
                z=deepcopy(x)
                z[k]=val
                yield z
    elif type(x)==int:yield x+1
    else:yield x+'!'
x=json.loads(Path(__file__).with_name('certificate.json').read_text())
model=verify.compute()
verify.check(x,model)
n=0
for mutation in list(edits(x))+[{k:v for k,v in x.items() if k!=i} for i in x]:
    try:verify.check(mutation,model)
    except ValueError:n+=1
    else:raise SystemExit('accepted a tampered certificate')
print('PASS rejected',n,'of',n,'mutations')
