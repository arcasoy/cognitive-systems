module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Proof.Crossover



/-- Fixed overhead becomes slower precisely beyond the crossover.
Counts and rates are real-valued idealizations; quality equivalence is external. -/
theorem fixed_overhead_crossover (N n C h : ℝ) (hC : 0 < C) (hh : 0 < h) :
    N/C < n/C + h ↔ (N-n)/h < C := by
  have heq : N/C - n/C = (N-n)/C := by ring
  have hstep : N/C < n/C+h ↔ (N-n)/C < h := by
    rw [← heq]
    constructor <;> intro ht <;> linarith
  rw [hstep, div_lt_iff₀ hC, div_lt_iff₀ hh]
  constructor <;> intro ht <;> nlinarith

/-- If all overhead scales as operations, throughput cancels. -/
theorem scalable_overhead (N n m C : ℝ) (hC : 0 < C) :
    N/C < (n+m)/C ↔ N < n+m := by
  exact div_lt_div_iff_of_pos_right hC

end Proof.Crossover
