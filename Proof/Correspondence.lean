module

public import Proof.LinearElements

@[expose] public section
namespace Proof.Correspondence
open GoverningLaws LinearElements

/-- A normalized effort--flow analogy with a fixed time coordinate. The positive
coordinate scale is c; effort scales by 1/c, preserving work and power numerically
in the declared work units. This is not an empirical conversion to joules. -/
structure Scale (source target : Domain) where
  c : ℝ
  positive : 0 < c

noncomputable def coordinate (s : Scale d e) (q : Reading d .coordinate) : Reading e .coordinate :=
  ⟨s.c * q.value⟩
noncomputable def effort (s : Scale d e) (E : Reading d .effort) : Reading e .effort :=
  ⟨E.value / s.c⟩
noncomputable def flow (s : Scale d e) (f : Reading d .flow) : Reading e .flow :=
  ⟨s.c * f.value⟩
noncomputable def storageState (s : Scale d e) (z : StorageDisplacement d) : StorageDisplacement e :=
  ⟨s.c * z.z⟩
noncomputable def stiffness (s : Scale d e) (k : ℝ) : ℝ := k / s.c ^ 2
noncomputable def resistance (s : Scale d e) (R : ℝ) : ℝ := R / s.c ^ 2

theorem work_preserved (s : Scale d e) (E : Reading d .effort) (q : Reading d .coordinate) :
    (constantWork (effort s E) (coordinate s q)).value = (constantWork E q).value := by
  simp only [constantWork, effort, coordinate]
  field_simp [s.positive.ne']

theorem power_preserved (s : Scale d e) (E : Reading d .effort) (f : Reading d .flow) :
    (portPower (effort s E) (flow s f)).value = (portPower E f).value := by
  simp only [portPower, effort, flow]
  field_simp [s.positive.ne']

theorem storage_law_preserved (s : Scale d e) (k : ℝ) (z : StorageDisplacement d) :
    stiffness s k * (storageState s z).z = (k * z.z) / s.c := by
  simp only [stiffness, storageState]
  field_simp [s.positive.ne']

theorem resistance_law_preserved (s : Scale d e) (R : ℝ) (f : Reading d .flow) :
    resistance s R * (flow s f).value = (R * f.value) / s.c := by
  simp only [resistance, flow]
  field_simp [s.positive.ne']

theorem relaxation_rate_preserved (s : Scale d e) (k R : ℝ) :
    stiffness s k / resistance s R = k / R := by
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 s.positive.ne') _ _

/-- Every row uses the same parameterized theorem; no mechanical result is
re-proved with renamed symbols for the cognitive domain. -/
theorem domain_relaxation (s : Storage d) (r : Resistance d) (z₀ t : ℝ) :
    r.R * deriv (response s.k r.R z₀) t + s.k * response s.k r.R z₀ t = 0 :=
  response_balance s.k r.R z₀ t r.positive

noncomputable def inverse (s : Scale d e) : Scale e d :=
  ⟨1 / s.c, one_div_pos.mpr s.positive⟩

theorem coordinate_roundtrip (s : Scale d e) (q : Reading d .coordinate) :
    coordinate (inverse s) (coordinate s q) = q := by
  cases q
  simp [coordinate, inverse, s.positive.ne']

theorem effort_roundtrip (s : Scale d e) (E : Reading d .effort) :
    effort (inverse s) (effort s E) = E := by
  cases E
  simp [effort, inverse, s.positive.ne']

/-- The mapped flow is the derivative of the mapped coordinate, at fixed time. -/
theorem coordinate_flow (s : Scale d e) (q : ℝ → Reading d .coordinate) (t : ℝ)
    (hq : DifferentiableAt ℝ (fun u => (q u).value) t) :
    (GoverningLaws.flow (fun u => coordinate s (q u)) t).value =
      (flow s (GoverningLaws.flow q t)).value := by
  exact (hq.hasDerivAt.const_mul s.c).deriv

end Proof.Correspondence
