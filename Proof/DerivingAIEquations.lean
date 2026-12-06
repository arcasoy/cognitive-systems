module

public import Proof.ManyShotLearning

-- Generated from papers/deriving-ai-01/equations/algebra.txt.
@[expose] public section
namespace Proof.DerivingAIEquations
open GoverningLaws

theorem derivingPortPower (E f : ℝ) :
    ((((portPower (d := .cognitive) ⟨E⟩ ⟨f⟩).value) = ((E) * (f)))) := by rfl

theorem derivingBalance (k_m R z f dz : ℝ) (hStorage : k_m*z = R*f) (hRelease : dz = -f) :
    (((((R) * (dz)) + ((k_m) * (z))) = (0 : ℝ))) := by exact LinearElements.relaxation_balance k_m R z f dz hStorage hRelease

theorem derivingResponse (k_m R z0 t : ℝ) (hR : 0 < R) :
    (((LinearElements.response k_m R z0 t) = ((z0) * (Real.exp (-(k_m/R)*t))))) ∧ (((((R) * (deriv (LinearElements.response k_m R z0) t)) + ((k_m) * (LinearElements.response k_m R z0 t))) = (0 : ℝ))) := by exact ⟨rfl, LinearElements.response_balance k_m R z0 t hR⟩

theorem derivingWorkLoss (k_m R z dz : ℝ) (hR : 0 < R) (balance : R*dz+k_m*z=0) :
    (((((k_m) * (z)) * (dz)) = (-((((k_m) * (z)) ^ 2)) / (R)))) ∧ (((((k_m) * (z)) * (dz)) ≤ (0 : ℝ))) := by exact LinearElements.relaxation_work k_m R z dz hR balance

theorem derivingExamples (k_m R z0 δ v_a n : ℝ) :
    (((LinearElements.response k_m R z0 (δ*n/v_a)) = ((z0) * (Real.exp (-(ManyShotLearning.ratePerExample k_m R δ v_a*n)))))) ∧ (((ManyShotLearning.ratePerExample k_m R δ v_a) = (((δ) * (k_m)) / ((v_a) * (R))))) := by exact ⟨ManyShotLearning.response_by_examples k_m R z0 δ v_a n, rfl⟩

theorem derivingDensity (α n_c lam : ℝ) :
    (((RelaxationSpectrum.density α n_c lam) = ((((n_c ^ α) / (Real.Gamma α)) * (lam ^ (α-1))) * (Real.exp (-(n_c*lam)))))) := by rfl

theorem derivingNormalized (α n_c : ℝ) (hα : 0 < α) (hc : 0 < n_c) :
    (((∫ lam : ℝ in Set.Ioi 0, RelaxationSpectrum.density α n_c lam) = (1 : ℝ))) := by exact RelaxationSpectrum.density_normalized α n_c hα hc

theorem derivingMixture (α n_c n : ℝ) (hα : 0 < α) (hc : 0 < n_c) (hn : 0 ≤ n) :
    (((RelaxationSpectrum.residual α n_c n) = ((1+n/n_c)^(-α)))) := by exact RelaxationSpectrum.gamma_mixture α n_c n hα hc hn

theorem derivingLoss (C K α n_c n : ℝ) (hα : 0 < α) (hc : 0 < n_c) (hn : 0 ≤ n) :
    ((((ManyShotLearning.loss C K α n_c n) - (K)) = ((C) * (RelaxationSpectrum.residual α n_c n)))) ∧ (((ManyShotLearning.loss C K α n_c n) = (((C) * ((1+n/n_c)^(-α))) + (K)))) := by constructor; simp [ManyShotLearning.loss]; exact ManyShotLearning.bounded_power_law C K α n_c n hα hc hn

theorem derivingStorage (s : LinearElements.Storage .cognitive) (z : LinearElements.StorageDisplacement .cognitive) :
    ((((LinearElements.restoring s z).value) = ((s.k) * (z.z)))) ∧ ((((LinearElements.storedWork s z).value) = (((s.k) * ((z.z) ^ 2)) / (2 : ℝ)))) := by exact ⟨rfl, rfl⟩

theorem derivingDissipation (r : LinearElements.Resistance .cognitive) (f : Reading .cognitive .flow) :
    ((((LinearElements.resisting r f).value) = ((r.R) * (f.value)))) ∧ ((((portPower (LinearElements.resisting r f) f).value) = ((r.R) * ((f.value) ^ 2)))) := by exact ⟨rfl, (LinearElements.resistance_dissipation r f).1⟩

theorem derivingScale (C K α n_c n s : ℝ) (hα : 0 < α) (hc : 0 < n_c) (hn : 0 ≤ n) (hs : 0 < s) :
    (((ManyShotLearning.loss C K α (s*n_c) n) = (ManyShotLearning.loss C K α n_c (n/s)))) := by exact ManyShotLearning.scaled_curve C K α n_c n s hα hc hn hs

end Proof.DerivingAIEquations
