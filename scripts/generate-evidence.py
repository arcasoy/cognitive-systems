#!/usr/bin/env python3
'''Generate Lean constants and a LaTeX table from one transcribed data file.
--check detects stale generated files; it cannot verify the original experiment.
'''
from pathlib import Path
from fractions import Fraction
import json, sys
root=Path(__file__).resolve().parents[1]
data=json.loads((root/'papers/cognitive-systems/evidence/published-values.json').read_text())
records={x['id']:x['values'] for x in data['studies']}
p,k=records['poldrack2005'],records['koski2014']
a,b=records['vit2021'],records['snell2024v1']
def rat(x):
 f=Fraction(str(x));return f'({f.numerator} / {f.denominator} : ℚ)'
vals={'trainingBefore':p['training_before_ms'],'trainingAfter':p['training_after_ms'],'scanningBefore':p['scanning_before_ms'],'scanningAfter':p['scanning_after_ms'],'koskiAll':k['all_cycles_extracted_work'],'koskiSuccessful':k['successful_cycles_extracted_work']}
vals.update({'vitAccuracy':a['vit_accuracy_percent'],'bitAccuracy':a['bit_accuracy_percent'],'vitCoreDays':a['vit_core_days'],'bitCoreDays':a['bit_core_days'],'adaptiveGenerations':b['adaptive_generations'],'baselineGenerations':b['baseline_generations']})
e = records['ernestine1993']
s = records['beilock2002']
vals.update(callPrediction=e['predicted_seconds'], callObserved=e['observed_seconds'],
            leftContact=s['left_contact'], leftWords=s['left_words'],
            rightContact=s['right_contact'], rightWords=s['right_words'])
h=records['pontzer2012']
vals.update({'hadzaWomen':h['women_n'],'hadzaMen':h['men_n'],
             'hadzaWomenKcalDay':h['women_kcal_day'],'hadzaMenKcalDay':h['men_kcal_day'],
             'brainGlucoseWatts':records['levyCalvert2021']['brain_glucose_watts']})
g=records['xue2026v1']
vals.update({'mazeBeforeBound':g['maze_before_lower_seconds'],'mazeAfterBound':g['maze_after_upper_seconds'],'reachBeforePercent':g['reaching_success_before_percent'],'reachAfterPercent':g['reaching_success_after_percent'],'glucoseSuccessR2':g['glucose_success_marginal_r_squared']})
lean='module\n\npublic import Mathlib.Data.Rat.Defs\n\n@[expose] public section\nnamespace Proof.PublishedData\n\n-- GENERATED from papers/cognitive-systems/evidence/published-values.json. Do not edit.\n-- Exact representations of reported rounded summaries, not true parameters.\n'
lean+='\n'.join(f'def {name} : ℚ := {rat(value)}' for name,value in vals.items())+'\n'

def freehand_tables(rows):
    """Supply Lean with both the source means and the exact decimals sent to TeX."""
    definitions = ["""
structure FreehandRow where
  standardPercent : ℚ
  freehandPercent : ℚ
  standardMinutes : ℚ
  freehandMinutes : ℚ
  printedGap : ℚ
  printedStandardTime : ℚ
  printedFreehandTime : ℚ
  printedGain : ℚ
  printedTimeChange : ℚ
"""]
    scores = [r"\begin{tabular}{lllrrr}\toprule",
              r"Model & Tier & Harness & Standard & Freehand & Gap (points)\\\midrule"]
    times = [r"\begin{tabular}{lrrrr}\toprule",
             r"& \multicolumn{2}{c}{Minutes per attempt} & \multicolumn{2}{c}{Minutes per pass}\\",
             r"\cmidrule(lr){2-3}\cmidrule(lr){4-5}",
             r"Model & Standard & Freehand & Standard & Freehand\\\midrule"]
    gains = [r"\begin{tabular}{lrrrl}\toprule",
             r"& \multicolumn{2}{c}{Minutes per pass} & & \\",
             r"\cmidrule(lr){2-3}",
             r"Model & Standard & Freehand & \(K_{\mathrm{cog},t}\) & Time with standard harness\\\midrule"]
    for key, row in rows.items():
        model = row["model"]
        standard = row["standard_percent"]
        freehand = row["freehand_percent"]
        before = row["standard_minutes"]
        after = row["freehand_minutes"]
        standard_time = 100 * Fraction(before) / Fraction(standard)
        freehand_time = 100 * Fraction(after) / Fraction(freehand)
        gain = freehand_time / standard_time
        gap = f"{float(Fraction(freehand) - Fraction(standard)):+.1f}"
        left = f"{float(standard_time):.1f}"
        right = f"{float(freehand_time):.1f}"
        ratio = f"{float(gain):.2f}"
        tier = {"sol": "Lower", "astra": "Higher", "sonnet": "Lower", "opus": "Higher"}[key.lower()]
        change = 100 * (standard_time / freehand_time - 1)
        printed = f"{float(change):.1f}"
        effect = f"{abs(float(printed)):.1f}\\% " + ("longer" if change > 0 else "shorter")
        scores.append(f"{model} & {tier} & {row['standard']} & {standard}\\% & {freehand}\\% & {gap} " + r"\\")
        times.append(f"{model} & {before} & {after} & {left} & {right} " + r"\\")
        gains.append(f"{model} & {left} & {right} & {ratio} & {effect} " + r"\\")
        values = [standard, freehand, before, after, gap, left, right, ratio, printed]
        definitions.append(f"def freehand{key.title()} : FreehandRow :=\n  ⟨" +
                           ", ".join(map(rat, values)) + "⟩\n")
    tables = {}
    for name, lines in [("scores", scores), ("times", times), ("gains", gains)]:
        tables[f"papers/cognitive-systems/freehand-{name}.tex"] = "\n".join(
            ["% Generated by scripts/generate-evidence.py", *lines, r"\bottomrule\end{tabular}", ""])
    return "\n".join(definitions), tables

def gpu_rates(rows):
    """Use the same rounded observations for the printed table and Lean comparisons."""
    from decimal import Decimal
    lines = [r'% Generated by scripts/generate-evidence.py',
             r'\begin{tabular}{rrrrr}\toprule',
             r'Chat limit & GPU power & Total output & Energy per token & Median token gap\\',
             r' & (W) & (tokens/s) & (J) & (ms)\\\midrule']
    definitions = ['structure ChatRun where',
                   '  watts : ℚ', '  tokensPerSecond : ℚ', '  joulesPerToken : ℚ',
                   '  medianGapMs : ℚ', '']
    for row in rows:
        limit = row['limit']
        values = [f'{Decimal(row[key]):.{digits}f}' for key, digits in
                  [('avg_power_watts', 0), ('output_throughput_tokens_per_sec', 1),
                   ('energy_per_token_joules', 2), ('median_itl_ms', 1)]]
        lines.append(' & '.join([str(limit), *values]) + r'\\')
        definitions.append(f'def chat{limit} : ChatRun := ⟨' + ', '.join(map(rat, values)) + '⟩')
    return '\n'.join(definitions), '\n'.join([*lines, r'\bottomrule\end{tabular}', ''])

gpu_lean, gpu_tex = gpu_rates(records['mlEnergyChat'])
freehand_lean, freehand_tex = freehand_tables(records['freehand2026v1'])
lean += gpu_lean + '\n\n' + freehand_lean + '\nend Proof.PublishedData\n'
tex=r'''% GENERATED from papers/cognitive-systems/evidence/published-values.json. Do not edit.
\begin{tabular}{lll}
\toprule
Reported quantity & Before / all cycles & After / successful only \\
\midrule
'''
tex+=f"Training dual-task cost & {p['training_before_ms']} ms & {p['training_after_ms']} ms \\\\\n"
tex+=f"Scanning dual-task cost & {p['scanning_before_ms']} ms & {p['scanning_after_ms']} ms \\\\\n"
tex+=f"Extracted work / $(k_BT\\ln 2)$ & $\\sim {k['all_cycles_extracted_work']}$ & $\\sim {k['successful_cycles_extracted_work']}$ \\\\\n"
tex+=r'\bottomrule\end{tabular}'+'\n'
ai_tex = r"\begin{tabular}{lrr}\toprule Quantity & ViT-H/14 & BiT-L \\ \midrule" + "\n"
ai_tex += f"ImageNet accuracy (\\%) & {a['vit_accuracy_percent']} & {a['bit_accuracy_percent']} \\\\ \n"
ai_tex += f"Training core-days & {a['vit_core_days']} & {a['bit_core_days']} \\\\ \n"
ai_tex += r"\bottomrule\end{tabular}" + "\n"
ai_tex += f"\\par\\smallskip Generation budgets (adaptive / baseline): {b['adaptive_generations']} / {b['baseline_generations']}.\n"

glucose_tex = r"% GENERATED from papers/cognitive-systems/evidence/published-values.json. Do not edit." + "\n"
glucose_tex += r"\begin{tabular}{p{0.56\linewidth}p{0.32\linewidth}}\toprule Reported summary & Value\\\midrule" + "\n"
glucose_tex += f"Maze time (narrative bounds) & $>{g['maze_before_lower_seconds']}$ to $<{g['maze_after_upper_seconds']}$ s \\\\\n"
glucose_tex += f"Maze behavior / paired sensors & $n={g['maze_behavior_n']}$ / $n={g['maze_paired_sensor_n']}$ \\\\\n"
glucose_tex += f"Reaching success (approximate) & {g['reaching_success_before_percent']}\\% to {g['reaching_success_after_percent']}\\% \\\\\n"
glucose_tex += f"Glucose-recorded reaching cohort & $n={g['reaching_glucose_n']}$ \\\\\n"
glucose_tex += f"Glucose slope / success, marginal $R^2$ & ${g['glucose_success_marginal_r_squared']}$ \\\\\n"
glucose_tex += f"Reported association $p$ & ${g['glucose_success_p']}$ \\\\\n"
glucose_tex += r"\bottomrule\end{tabular}" + "\n"

c=records['coconut2025v3']
coconut_tex=r"% GENERATED from papers/cognitive-systems/evidence/published-values.json. Do not edit."+"\n"
coconut_tex+=r"\begin{tabular}{lrr}\toprule Method & Accuracy (\%) & Time (s)\\\midrule"+"\n"
coconut_tex+=f"Language chain-of-thought & ${c['prosqa_cot_accuracy_percent']}\\pm{c['prosqa_cot_accuracy_pm']}$ & {c['prosqa_cot_seconds']} \\\\\n"
coconut_tex+=f"Coconut & ${c['prosqa_coconut_accuracy_percent']}\\pm{c['prosqa_coconut_accuracy_pm']}$ & {c['prosqa_coconut_seconds']} \\\\\n"
coconut_tex+=r"\bottomrule\end{tabular}"+"\n"
outputs={'Proof/PublishedData.lean':lean,'papers/cognitive-systems/published-values.tex':tex,'papers/cognitive-systems/ai-values.tex':ai_tex,'papers/cognitive-systems/glucose-values.tex':glucose_tex,'papers/cognitive-systems/coconut-values.tex':coconut_tex}
outputs['papers/cognitive-systems/gpu-rates.tex'] = gpu_tex
outputs.update(freehand_tex)
for name,content in outputs.items():
 path=root/name
 if '--check' in sys.argv:
  if not path.exists() or path.read_text()!=content:
   raise SystemExit('Stale generated file: '+name)
 else:
  path.parent.mkdir(parents=True,exist_ok=True);path.write_text(content)
print('Evidence generation check passed.' if '--check' in sys.argv else 'Generated Lean and LaTeX evidence files.')
