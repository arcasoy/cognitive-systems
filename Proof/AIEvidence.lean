module
public import Proof.PublishedData
public import Proof.CognitiveAdvantage
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace Proof.AIEvidence
open Proof.PublishedData
/-- Printed mean gap in percentage points, not a causal power effect. -/
theorem vit_accuracy_gap : vitAccuracy-bitAccuracy = 101/100 := by
  norm_num [vitAccuracy, bitAccuracy]
/-- Ratio of rounded training core-days; not watts, energy, or equal recipes. -/
theorem vit_training_resource_ratio : bitCoreDays/vitCoreDays = 99/25 := by
  norm_num [bitCoreDays, vitCoreDays]
/-- Exact budget ratio only; no claim of measured electrical efficiency. -/
theorem adaptive_generation_ratio : baselineGenerations/adaptiveGenerations = 4 := by
  norm_num [baselineGenerations, adaptiveGenerations]

/-- Mean minutes across all attempts divided by the fraction passing. -/
noncomputable def minutesPerPass (minutes percent : ℝ) : ℝ :=
  minutes / (percent / 100)

noncomputable def standardTime (r : FreehandRow) : ℝ :=
  minutesPerPass r.standardMinutes r.standardPercent

noncomputable def freehandTime (r : FreehandRow) : ℝ :=
  minutesPerPass r.freehandMinutes r.freehandPercent

/-- Freehand is the reference. A gain above one favors the standard harness. -/
noncomputable def standardGain (r : FreehandRow) : ℝ :=
  CognitiveAdvantage.advantage (freehandTime r) (standardTime r)

/-- Strict half-unit bounds exclude rounding ties. -/
def roundsTo (actual printed scale : ℝ) : Prop :=
  -1 < 2 * scale * (actual - printed) ∧ 2 * scale * (actual - printed) < 1

def matchesTable (r : FreehandRow) : Prop :=
  0 < r.standardPercent ∧ r.standardPercent ≤ 100 ∧
  0 < r.freehandPercent ∧ r.freehandPercent ≤ 100 ∧
  0 < r.standardMinutes ∧ 0 < r.freehandMinutes ∧
  r.freehandPercent - r.standardPercent = r.printedGap ∧
  roundsTo (standardTime r) r.printedStandardTime 10 ∧
  roundsTo (freehandTime r) r.printedFreehandTime 10 ∧
  roundsTo (standardGain r) r.printedGain 100 ∧
  roundsTo (100 * (standardTime r / freehandTime r - 1)) r.printedTimeChange 10

/-- Both higher tiers pass more tasks with either harness. Within each family,
the standard harness helps the lower tier and hurts the higher tier on both
reported outcomes. Capability here is an observed ordering, not measured power. -/
def tierReversal (lo hi : FreehandRow) : Prop :=
  lo.standardPercent < hi.standardPercent ∧ lo.freehandPercent < hi.freehandPercent ∧
  lo.freehandPercent < lo.standardPercent ∧ hi.standardPercent < hi.freehandPercent ∧
  standardTime lo < freehandTime lo ∧ freehandTime hi < standardTime hi

theorem freehand_reversal :
    tierReversal freehandSol freehandAstra ∧ tierReversal freehandSonnet freehandOpus ∧
    standardTime freehandSonnet < standardTime freehandOpus ∧
    freehandTime freehandOpus < freehandTime freehandSonnet := by
  norm_num [tierReversal, standardTime, freehandTime, minutesPerPass,
    freehandSol, freehandAstra, freehandSonnet, freehandOpus]

/-- These comparisons concern the reported means under the benchmark pass rule. -/
theorem freehand_gpt :
    matchesTable freehandSol ∧ matchesTable freehandAstra ∧
    1 < standardGain freehandSol ∧ standardGain freehandAstra < 1 ∧
    standardTime freehandSol < freehandTime freehandSol ∧
    freehandTime freehandAstra < standardTime freehandAstra := by
  norm_num [matchesTable, roundsTo, standardGain, CognitiveAdvantage.advantage,
    standardTime, freehandTime, minutesPerPass, freehandSol, freehandAstra]

theorem freehand_claude :
    matchesTable freehandSonnet ∧ matchesTable freehandOpus ∧
    1 < standardGain freehandSonnet ∧ standardGain freehandOpus < 1 ∧
    standardTime freehandSonnet < freehandTime freehandSonnet ∧
    freehandTime freehandOpus < standardTime freehandOpus ∧
    roundsTo (100 * (standardTime freehandOpus / freehandTime freehandOpus - 1)) 25 1 := by
  norm_num [matchesTable, roundsTo, standardGain, CognitiveAdvantage.advantage,
    standardTime, freehandTime, minutesPerPass, freehandSonnet, freehandOpus]
/-- These are comparisons of printed summaries from two runs. Aggregate token
throughput and the median gap within generation can both rise. -/
theorem chat_rate_comparison :
    chat16.watts < chat8.watts ∧
    chat8.tokensPerSecond < chat16.tokensPerSecond ∧
    chat16.joulesPerToken < chat8.joulesPerToken ∧
    chat8.medianGapMs < chat16.medianGapMs := by
  norm_num [chat8, chat16]

/-- The ordering per attempt differs from the ordering per pass. -/
theorem freehand_attempts :
    freehandSol.freehandMinutes < freehandSol.standardMinutes ∧
    freehandAstra.freehandMinutes < freehandAstra.standardMinutes ∧
    freehandSonnet.freehandMinutes < freehandSonnet.standardMinutes ∧
    freehandOpus.freehandMinutes < freehandOpus.standardMinutes := by
  norm_num [freehandSol, freehandAstra, freehandSonnet, freehandOpus]

/-- Sensitivity at printed times. Check the reconstructed pass counts against
the rounded scores before changing one outcome at fixed total time. -/
theorem sol_margin :
    let n : ℚ := 63 * 5
    let r := freehandSol
    |100 * 110 / n - r.standardPercent| < 1/20 ∧
    |100 * 92 / n - r.freehandPercent| < 1/20 ∧
    n * r.standardMinutes / 110 < n * r.freehandMinutes / 92 ∧
    n * r.freehandMinutes / 93 < n * r.standardMinutes / 110 := by
  norm_num [freehandSol, abs_lt]

end Proof.AIEvidence
