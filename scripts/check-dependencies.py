#!/usr/bin/env python3
"""Keep generic laws independent of tasks, data and publication wrappers."""
from pathlib import Path
import re
import sys
root = Path(__file__).resolve().parents[1]
graph = {}
for path in (root / 'Proof').glob('*.lean'):
    graph[path.stem] = set(re.findall(r'^(?:public )?import Proof\.(\w+)$', path.read_text(), re.M))
allowed = {
    'Fundamentals': set(),
    'LinearElements': {'Fundamentals'},
    'Correspondence': {'LinearElements'},
    'RelaxationSpectrum': {'LinearElements'},
    'CognitiveSystem': {'Fundamentals'},
    'ManyShotLearning': {'Correspondence', 'RelaxationSpectrum'},
    'DerivingAIEquations': {'ManyShotLearning'},
}
for name, dependencies in allowed.items():
    if graph[name] != dependencies:
        sys.exit(f'{name}: expected project imports {sorted(dependencies)}, got {sorted(graph[name])}')
visiting, done = set(), set()
def visit(name):
    if name in visiting:
        sys.exit(f'Cyclic project dependency at {name}')
    if name in done:
        return
    if name not in graph:
        sys.exit(f'Missing project module {name}')
    visiting.add(name)
    for dependency in graph[name]:
        visit(dependency)
    visiting.remove(name)
    done.add(name)
for name in graph:
    visit(name)
# Extracted declarations retain their established namespace and paper references.
assert 'namespace Proof.GoverningLaws' in (root/'Proof/Fundamentals.lean').read_text()
print(f'Dependency check passed: {len(graph)} modules; shared foundations do not import applications.')
