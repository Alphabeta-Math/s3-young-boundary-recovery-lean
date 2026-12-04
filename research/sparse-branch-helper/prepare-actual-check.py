import re
from pathlib import Path
p=Path(__file__).resolve().parent
root=p.parent.parent
paths=[root/'research/physical-model-bridges/Bridges.lean',p/'Transitions.lean',p/'ActualBranch.lean.in']
chunks=[x.read_text() for x in paths]
imports=list(dict.fromkeys(['Mathlib']+[n for s in chunks for n in re.findall(r'^import (\S+)',s,re.M)]))
source='\n'.join('import '+n for n in imports)+'\n'+'\n'.join(re.sub(r'^import [^\n]+\n','',s,flags=re.M) for s in chunks)
(p/'ActualCheck.lean').write_text(source)
