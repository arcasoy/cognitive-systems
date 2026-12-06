module

public import Proof.Fundamentals
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section
namespace Proof.LinearElements
open GoverningLaws

/-- Signed internal storage displacement. This is not the cumulative processing
coordinate a. In the cognitive domain z is measured in arcs, E in work per arc. -/
structure StorageDisplacement (d : Domain) where
  z : ℝ

/-- Linear restoring element: k (cognitive k_m) has units effort/displacement. -/
structure Storage (d : Domain) where
  k : ℝ
  positive : 0 < k

/-- Linear resistance: R has units effort/flow. -/
structure Resistance (d : Domain) where
  R : ℝ
  positive : 0 < R

noncomputable def restoring (s : Storage d) (z : StorageDisplacement d) : Reading d .effort :=
  ⟨s.k * z.z⟩

noncomputable def storedWork (s : Storage d) (z : StorageDisplacement d) : Reading d .work :=
  ⟨s.k * z.z ^ 2 / 2⟩

noncomputable def resisting (r : Resistance d) (f : Reading d .flow) : Reading d .effort :=
  ⟨r.R * f.value⟩

theorem storedWork_nonnegative (s : Storage d) (z : StorageDisplacement d) :
    0 ≤ (storedWork s z).value := by
  exact div_nonneg (mul_nonneg s.positive.le (sq_nonneg _)) (by norm_num)

theorem storage_derivative (s : Storage d) (z : ℝ) :
    HasDerivAt (fun x => s.k * x ^ 2 / 2) (s.k * z) z := by
  convert (((hasDerivAt_id z).pow 2).const_mul s.k).div_const 2 using 1 <;> simp
  ring

theorem resistance_dissipation (r : Resistance d) (f : Reading d .flow) :
    (portPower (resisting r f) f).value = r.R * f.value ^ 2 ∧
    0 ≤ (portPower (resisting r f) f).value := by
  constructor
  · simp [portPower, resisting]; ring
  · change 0 ≤ r.R * f.value * f.value
    nlinarith [mul_nonneg r.positive.le (sq_nonneg f.value)]

/-- Unforced connection: the storage decreases at the release flow, dz/dt=-f.
Balance is a connection premise, not part of the work definition. -/
theorem relaxation_balance (k R z f dz : ℝ) (hStorage : k * z = R * f)
    (hRelease : dz = -f) : R * dz + k * z = 0 := by
  rw [hRelease, hStorage]; ring

theorem relaxation_rate (k R z dz : ℝ) (hR : 0 < R)
    (balance : R * dz + k * z = 0) : dz = -(k / R) * z := by
  field_simp
  nlinarith [balance]

/-- The passive storage--resistance connection cannot increase stored work. -/
theorem relaxation_work (k R z dz : ℝ) (hR : 0 < R)
    (balance : R * dz + k * z = 0) :
    k * z * dz = -(k * z) ^ 2 / R ∧ k * z * dz ≤ 0 := by
  have rate := relaxation_rate k R z dz hR balance
  have identity : k * z * dz = -(k * z) ^ 2 / R := by rw [rate]; ring
  refine ⟨identity, ?_⟩
  rw [identity, neg_div]
  exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) hR.le)

noncomputable def response (k R z₀ t : ℝ) : ℝ := z₀ * Real.exp (-(k / R) * t)

theorem response_initial (k R z₀ : ℝ) : response k R z₀ 0 = z₀ := by
  simp [response]

theorem response_derivative (k R z₀ t : ℝ) :
    HasDerivAt (response k R z₀) (-(k / R) * response k R z₀ t) t := by
  unfold response
  convert (((hasDerivAt_id t).const_mul (-(k / R))).exp.const_mul z₀) using 1 <;> simp only [id_eq, mul_one]
  ring

theorem response_balance (k R z₀ t : ℝ) (hR : 0 < R) :
    R * deriv (response k R z₀) t + k * response k R z₀ t = 0 := by
  rw [(response_derivative k R z₀ t).deriv]
  field_simp
  ring

end Proof.LinearElements
