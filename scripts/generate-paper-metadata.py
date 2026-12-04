#!/usr/bin/env python3
from pathlib import Path
import re, json, hashlib
r=Path(__file__).resolve().parents[1]
index=[]
for name in ['Conversion','Crossover','Amortization','Empirical','ElectricalChain','AIEvidence','ThinkingSystems','LearningBridge','Impedance','GlucoseEvidence','MentalSystem','MentalAdvantage','GoverningLaws','Manuscript']:
    if name in ['ElectricalChain','ThinkingSystems','MentalSystem','GoverningLaws']: index.append('\\clearpage\n')
    source=(r/f'Proof/{name}.lean').read_text()
    index.append('\\textbf{Proof.'+name+'}\\par{\\small\n')
    names = re.findall(r'^theorem (\w+)', source, re.M)
    if name == 'Manuscript':
        for start in range(0, len(names), 3):
            row = names[start:start+3]
            index.append(''.join(r'\makebox[0.33\linewidth][l]{\nolinkurl{' + n + '}}' for n in row) + '\\par\n')
    else:
        for theorem in names:
            index.append('\\nolinkurl{'+theorem+'}\\par\n')
    index.append('}\n\\medskip\n')
(r/'paper/theorem-index.tex').write_text(''.join(index))
files=[r/'Proof.lean',*sorted((r/'Proof').glob('*.lean')),r/'paper/evidence/published-values.json',r/'lake-manifest.json',*sorted((r/'paper').glob('*.tex')),r/'scripts/generate-evidence.py',r/'scripts/check',r/'scripts/check-axioms.py',r/'scripts/check-paper-equations.py',r/'scripts/check-equation-algebra.py',*sorted((r/'paper/equations').glob('*.*')),r/'scripts/plot-lift.py',r/'scripts/plot-conversion.py',r/'scripts/plot-transfer.py',r/'scripts/plot-transmission.py',r/'paper/evidence/related-work.json',*sorted((r/'paper').glob('*.pdf'))]
manifest={'lean':'4.35.0','mathlib':'4.35.0','files':{str(p.relative_to(r)):hashlib.sha256(p.read_bytes()).hexdigest() for p in files}}
(r/'paper/verification-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
