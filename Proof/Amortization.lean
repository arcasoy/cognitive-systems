module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Proof.Amortization



/-- Learning cost is recovered iff accumulated savings exceed it. -/
theorem break_even (learning baseline trained uses : ℝ) :
    learning + uses*trained < uses*baseline ↔
    learning < uses*(baseline-trained) := by
  constructor <;> intro h <;> nlinarith

/-- A positive per-use saving determines the strict break-even threshold. -/
theorem use_threshold (learning baseline trained uses : ℝ)
    (hsave : trained < baseline) :
    learning + uses*trained < uses*baseline ↔
    learning/(baseline-trained) < uses := by
  rw [break_even, div_lt_iff₀ (sub_pos.mpr hsave)]

end Proof.Amortization
