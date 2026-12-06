#!/usr/bin/env python3
from pathlib import Path
import re, json, hashlib
r=Path(__file__).resolve().parents[1]
index=[]
for name in ['Fundamentals','LinearElements','Correspondence','RelaxationSpectrum','ManyShotLearning','DerivingAIEquations','Conversion','Crossover','Amortization','Empirical','ElectricalChain','AIEvidence','ThinkingSystems','LearningBridge','Impedance','GlucoseEvidence','CognitiveSystem','CognitiveAdvantage','GoverningLaws','Manuscript']:
    if name in ['ElectricalChain','ThinkingSystems','CognitiveSystem','GoverningLaws']: index.append('\\clearpage\n')
    source=(r/f'Proof/{name}.lean').read_text()
    namespace = re.search(r'^namespace Proof\.(\w+)$', source, re.M)[1]
    index.append('\\textbf{Proof.'+namespace+'} ('+name+'.lean)\\par{\\small\n')
    names = re.findall(r'^theorem (\w+)', source, re.M)
    if name == 'Manuscript':
        for start in range(0, len(names), 3):
            row = names[start:start+3]
            index.append(''.join(r'\makebox[0.33\linewidth][l]{\nolinkurl{' + n + '}}' for n in row) + '\\par\n')
    else:
        for theorem in names:
            index.append('\\nolinkurl{'+theorem+'}\\par\n')
    index.append('}\n\\medskip\n')
(r/'papers/cognitive-systems/theorem-index.tex').write_text(''.join(index))
files=[r/'Proof.lean',*sorted((r/'Proof').glob('*.lean')),r/'papers/cognitive-systems/evidence/published-values.json',r/'lake-manifest.json',*sorted((r/'papers/cognitive-systems').glob('*.tex')),r/'scripts/generate-evidence.py',r/'scripts/check',r/'scripts/check-axioms.py',r/'scripts/check-paper-equations.py',r/'scripts/check-equation-algebra.py',*sorted((r/'papers/cognitive-systems/equations').glob('*.*')),r/'scripts/plot-lift.py',r/'scripts/plot-conversion.py',r/'scripts/plot-transfer.py',r/'scripts/plot-transmission.py',r/'papers/cognitive-systems/evidence/related-work.json',*sorted((r/'papers/cognitive-systems').glob('*.pdf'))]
files += [p for p in sorted((r/'papers/deriving-ai-01').rglob('*')) if p.is_file() and 'build' not in p.parts]
files += [r/'scripts/check-dependencies.py']
manifest={'lean':'4.35.0','mathlib':'4.35.0','files':{str(p.relative_to(r)):hashlib.sha256(p.read_bytes()).hexdigest() for p in files}}
(r/'papers/cognitive-systems/verification-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
