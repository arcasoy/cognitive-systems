module
public import Proof.PublishedData
public import Proof.Conversion
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace Proof.GlucoseEvidence
open Proof.PublishedData

/-- Arithmetic on approximate printed success percentages, not a power ratio. -/
theorem reported_success_change :
    reachAfterPercent-reachBeforePercent = 30 ∧
    reachAfterPercent/reachBeforePercent = 5/2 := by
  norm_num [reachAfterPercent, reachBeforePercent]

/-- Conditional interpretation of narrative bounds, not raw mouse measurements. -/
theorem maze_time_ratio_bound (before after : ℝ)
    (hb : (mazeBeforeBound:ℝ) < before) (ha : after < (mazeAfterBound:ℝ))
    (hpos : 0 < after) : 3 < before/after := by
  norm_num [mazeBeforeBound, mazeAfterBound] at hb ha
  apply (lt_div_iff₀ hpos).mpr
  linarith

end Proof.GlucoseEvidence
