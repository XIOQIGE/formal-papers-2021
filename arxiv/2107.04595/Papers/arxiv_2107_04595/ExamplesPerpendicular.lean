module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "Energy balance for
   nonholonomic nonlinear systems", arXiv:2107.04595 (v1), https://arxiv.org/abs/2107.04595.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2107_04595.VoronecEquations
public import Papers.arxiv_2107_04595.ExamplesEnergy
public import Papers.arxiv_2107_04595.ExamplesVelocityNorm
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-!
# Perpendicular-Velocity and Constant-Speed Equations-of-Motion Examples
Explicit second-order coefficients (`coeffC`, `coeffD`, `coeffE`, `coeffG`), Voronec coefficients
(`coeffB`), equations of motion, termwise Voronec cancellation, and Hessian reductions for
Section 2 Examples 2–3 (`arXiv:2107.04595v1`, standard Lean axioms).
## Main declarations
* Ex. 2 (perpendicular velocities): `ex2System`..`scalarC_ex2System`, `ex2Alpha`,
  `ex2_constraint_iff`, `ex2_coeffC_00`..`21`, `ex2_coeffD`, `ex2_coeffE`, `ex2_coeffG`,
  `ex2_projected_newton_iff_vnl2`, `ex2_restrictedKinetic`,
  `ex2_phasePartialV_restrictedKinetic_0`..`2`, `ex2_depMomentum`, `ex2_coeffB_0`..`2`,
  `ex2_projected_newton_iff_voronec`, `ex2_voronec_cancel_0`..`2`.
* Ex. 3 (`singleParticle3DSystem`, `ex6Alpha`): `ex3_phasePartialV_restrictedKinetic`,
  `ex3_phasePartialQ_restrictedKinetic`, `ex3_deriv_phasePartialV_restrictedKinetic`,
  `ex3_coeffC_00`..`10`, `ex3_coeffD`, `ex3_coeffE`, `ex3_coeffG`,
  `ex3_projected_newton_iff_velcost`, `ex3_coeffB_eq_hessian`,
  `ex3_neg_coeffB_mul_depMomentum_0`..`1`, `ex3_voronec_lhs_eq_velcost_0`..`1`.
## Source correspondence & errata
* Sec. 2.2 Ex. 2 (`\label{velperp}`,
  `main.tex:570-643`): `main.tex:576` prints `q_2 = y_2`; `main.tex:586, 606` print `M_1` in
  `C_3^3`; `main.tex:588` prints spurious `\dot q_3^2`; `main.tex:602-603` prints `-\dot q_1 \ddot
  q_3`; `main.tex:604, 608` print `\mathcal{F}^{(q_1)}`; `main.tex:616, 630` omit `2` in `B_2^1`.
* Sec. 2.2 Ex. 3 (`\label{velcost}`, `main.tex:645-679`): `main.tex:651` prints extra `M` in
  `C_i^i`; `main.tex:666` prints `\mathcal{F}^{(q_1)}`; `main.tex:671, 674` write `m` for `M`.
-/
namespace Papers.arxiv_2107_04595
public section
open scoped Topology ContDiff RealInnerProductSpace
/-! ### Diagonal stationary linear-configuration reductions for single constraints -/
private lemma christoffelXi_of_clm {N n : ℕ} (sys : HolonomicSystem N n)
    (L : ConfigTime n →L[ℝ] ParticleSpace N) (hcfg : sys.config = L) (i j l : Fin n)
    (pc : ConfigTime n) : christoffelXi sys i j l pc = 0 := by
  have hmw : partialQ (fun x ↦ massWeight sys.mass (sys.config x)) j =
      fun _ ↦ massWeight sys.mass (L (Pi.single j 1, 0)) := by
    ext x a c; rw [partialQ_massWeight_fn, partialQ_apply, hcfg, L.hasFDerivAt.fderiv]
  rw [christoffelXi_def, hmw, partialQ_const, euclidDot_zero_left]
private lemma partialT_of_clm {N n : ℕ} (sys : HolonomicSystem N n)
    (L : ConfigTime n →L[ℝ] ParticleSpace N) (hcfg : sys.config = L) (ht0 : L (0, 1) = 0)
    (pc : ConfigTime n) : partialT sys.config pc = 0 := by
  rw [partialT_apply, hcfg, L.hasFDerivAt.fderiv, ht0]
private lemma castAdd_ne_natAdd_zero {m : ℕ} (s : Fin m) : Fin.castAdd 1 s ≠ Fin.natAdd m 0 :=
  fun h ↦ by have := congr_arg Fin.val h; simp at this; omega
private lemma coeffC_of_diag {N m : ℕ} (sys : HolonomicSystem N (m + 1)) (diag : Fin (m + 1) → ℝ)
    (α : Fin 1 → PhaseTime (m + 1) m → ℝ)
    (hg : ∀ i j pc, metricG sys i j pc = if i = j then diag i else 0)
    (p : PhaseTime (m + 1) m) (i r : Fin m) :
    coeffC sys α p i r = (if i = r then diag (Fin.castAdd 1 i) else 0) +
      diag (Fin.natAdd m 0) * phasePartialV (α 0) i p * phasePartialV (α 0) r p := by
  rw [coeffC_apply, Fin.sum_univ_one]
  simp [hg, Fin.castAdd_inj, castAdd_ne_natAdd_zero i, (castAdd_ne_natAdd_zero r).symm]
private lemma coeffD_of_clm {N m : ℕ} (sys : HolonomicSystem N (m + 1))
    (L : ConfigTime (m + 1) →L[ℝ] ParticleSpace N) (hcfg : sys.config = L)
    (α : Fin 1 → PhaseTime (m + 1) m → ℝ) (i r s : Fin m) (p : PhaseTime (m + 1) m) :
    coeffD sys α i r s p = 0 := by simp [coeffD_def, christoffelXi_of_clm sys L hcfg]
private lemma coeffE_of_diag_clm {N m : ℕ} (sys : HolonomicSystem N (m + 1))
    (L : ConfigTime (m + 1) →L[ℝ] ParticleSpace N) (diag : Fin (m + 1) → ℝ)
    (hcfg : sys.config = L) (ht0 : L (0, 1) = 0)
    (hg : ∀ i j pc, metricG sys i j pc = if i = j then diag i else 0)
    (α : Fin 1 → PhaseTime (m + 1) m → ℝ) (i r : Fin m) (p : PhaseTime (m + 1) m) :
    coeffE sys α i r p = diag (Fin.natAdd m 0) *
      phasePartialQ (α 0) (Fin.castAdd 1 r) p * phasePartialV (α 0) i p := by
  rw [coeffE_def]; simp only [Fin.sum_univ_one, Fin.isValue, christoffelXi_of_clm sys L hcfg,
    rheonomicEta_eq_zero_of_partialT_eq_zero sys (partialT_of_clm sys L hcfg ht0), hg,
    (castAdd_ne_natAdd_zero i).symm, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add]
private lemma coeffG_of_diag_clm {N m : ℕ} (sys : HolonomicSystem N (m + 1))
    (L : ConfigTime (m + 1) →L[ℝ] ParticleSpace N) (diag : Fin (m + 1) → ℝ)
    (hcfg : sys.config = L) (ht0 : L (0, 1) = 0)
    (hg : ∀ i j pc, metricG sys i j pc = if i = j then diag i else 0)
    (α : Fin 1 → PhaseTime (m + 1) m → ℝ) (i : Fin m) (p : PhaseTime (m + 1) m) :
    coeffG sys α i p = diag (Fin.natAdd m 0) *
      (α 0 p * phasePartialQ (α 0) (Fin.natAdd m 0) p + phasePartialT (α 0) p) *
        phasePartialV (α 0) i p := by
  have hs := partialT_of_clm sys L hcfg ht0
  rw [coeffG_def]; simp only [Fin.sum_univ_one, Fin.isValue, christoffelXi_of_clm sys L hcfg,
    rheonomicEta_eq_zero_of_partialT_eq_zero sys hs,
    rheonomicZeta_eq_zero_of_partialT_eq_zero sys hs, hg, (castAdd_ne_natAdd_zero i).symm,
    ↓reduceIte, zero_mul, add_zero, zero_add]; ring
private lemma depMomentum_of_diag_clm {N m : ℕ} (sys : HolonomicSystem N (m + 1))
    (diag : Fin (m + 1) → ℝ) (α : Fin 1 → PhaseTime (m + 1) m → ℝ) (hc : ContDiff ℝ ⊤ sys.config)
    (hg : ∀ i j pc, metricG sys i j pc = if i = j then diag i else 0)
    (hb : ∀ i pc, linearB sys i pc = 0) (p : PhaseTime (m + 1) m) :
    depMomentum (kineticEnergy sys) α 0 p = diag (Fin.natAdd m 0) * α 0 p := by
  rw [depMomentum_def, phasePartialV_kineticEnergy sys (hc.contDiffAt.of_le le_top)
    (Fin.natAdd m 0), hb, add_zero]; simp [hg, eq_comm]
private lemma phasePartialQ_velOnly {n m : ℕ} (g : (Fin m → ℝ) → ℝ) (j : Fin n)
    (p : PhaseTime n m) : phasePartialQ (fun x : PhaseTime n m ↦ g x.1.2) j p = 0 := by
  by_cases h : DifferentiableAt ℝ (fun x : PhaseTime n m ↦ g x.1.2) p
  · rw [phasePartialQ_eq_deriv_update h j]; simp
  · rw [phasePartialQ_apply, fderiv_zero_of_not_differentiableAt h]; simp
private lemma coeffB_of_velOnly_eq {m : ℕ} {α : Fin 1 → PhaseTime (m + 1) m → ℝ}
    (g : (Fin m → ℝ) → ℝ) (dg : Fin m → (Fin m → ℝ) → ℝ) (i : Fin m) {p : PhaseTime (m + 1) m}
    (hα : α 0 = fun x : PhaseTime (m + 1) m ↦ g x.1.2)
    (hdg : (fun x : PhaseTime (m + 1) m ↦ phasePartialV (α 0) i x) =ᶠ[𝓝 p] fun x ↦ dg i x.1.2)
    (accel : Fin m → ℝ) : coeffB α i 0 p accel =
      ∑ r : Fin m, accel r * phasePartialV (fun x : PhaseTime (m + 1) m ↦ dg i x.1.2) r p := by
  have hQ0 (j : Fin (m + 1)) : phasePartialQ (α 0) j p = 0 := by
    rw [hα]; exact phasePartialQ_velOnly (n := m + 1) g j p
  have hQ1 (j : Fin (m + 1)) : phasePartialQ (phasePartialV (α 0) i) j p = 0 := by
    rw [phasePartialQ_apply, hdg.fderiv_eq, ← phasePartialQ_apply]
    exact phasePartialQ_velOnly _ j p
  have hT1 : phasePartialT (phasePartialV (α 0) i) p = 0 := by
    rw [phasePartialT_apply, hdg.fderiv_eq, ← phasePartialT_apply]
    exact phasePartialT_indep_time (fun uv : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦ dg i uv.2) p
  have hV1 (r : Fin m) : phasePartialV (phasePartialV (α 0) i) r p =
      phasePartialV (fun x : PhaseTime (m + 1) m ↦ dg i x.1.2) r p := by
    rw [phasePartialV_apply, hdg.fderiv_eq, ← phasePartialV_apply]
  rw [coeffB_def, Fin.sum_univ_one]; simp [hQ0, hQ1, hT1, hV1]
private lemma hasDerivAt_indepVel_coord {m k : ℕ} {q : ℝ → Fin (m + k) → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) (r : Fin m) :
    HasDerivAt (fun s ↦ indepVel q s r) (indepAccel q t r) t := by
  rw [indepAccel_def]
  exact ((differentiableAt_pi.mp (differentiableAt_indepVel hq) r).hasDerivAt).congr_deriv rfl
/-! ### Two planar particles with perpendicular velocities -/
section Ex2
variable (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
/-- Planar two-particle system `(q₀, q₁, q₂, q₃) = (x₁, y₁, x₂, y₂)` with masses `M₁, M₂ > 0`. -/
noncomputable def ex2System : HolonomicSystem 2 (3 + 1) where
  mass := ![M₁, M₂]
  mass_pos := fun a ↦ by fin_cases a <;> simpa using ‹_›
  config := fun p a ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm
    (Fin.cases ![p.1 0, p.1 1, 0] (fun _ ↦ ![p.1 2, p.1 3, 0]) a)
/-- Mass vector of `ex2System`. -/
@[simp] theorem ex2System_mass : (ex2System M₁ M₂ hM₁ hM₂).mass = ![M₁, M₂] := by rfl
/-- Configuration map of `ex2System`. -/
@[simp] theorem ex2System_config (p : ConfigTime (3 + 1)) (a : Fin 2) :
    (ex2System M₁ M₂ hM₁ hM₂).config p a = (EuclideanSpace.equiv (Fin 3) ℝ).symm
      (Fin.cases ![p.1 0, p.1 1, 0] (fun _ ↦ ![p.1 2, p.1 3, 0]) a) := by rfl
private noncomputable def localEx2CLM : ConfigTime (3 + 1) →L[ℝ] ParticleSpace 2 :=
  ContinuousLinearMap.pi fun a ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun c : Fin 3 ↦ ((if a = 0 then
      ![ContinuousLinearMap.proj (0 : Fin 4), ContinuousLinearMap.proj 1, 0] c
      else ![ContinuousLinearMap.proj (2 : Fin 4), ContinuousLinearMap.proj 3, 0] c)).comp
      (ContinuousLinearMap.fst ℝ _ _))
private lemma localEx2_cfg : (ex2System M₁ M₂ hM₁ hM₂).config = localEx2CLM := by
  ext p a c; rw [ex2System_config]; fin_cases a <;> fin_cases c <;> rfl
private lemma localEx2_t0 : localEx2CLM (0, 1) = 0 := by
  ext a c; fin_cases a <;> fin_cases c <;> simp [localEx2CLM]
private def ex2Slot : Fin (3 + 1) → Fin 2 × Fin 3 := ![(0, 0), (0, 1), (1, 0), (1, 1)]
private lemma ex2Slot_injective : Function.Injective ex2Slot := fun i j h ↦ by
  fin_cases i <;> fin_cases j <;> simp_all [ex2Slot]
private lemma ex2CLM_basis (k : Fin (3 + 1)) (a : Fin 2) (c : Fin 3) :
    (localEx2CLM (Pi.single k 1, 0) a).ofLp c = if (a, c) = ex2Slot k then 1 else 0 := by
  fin_cases k <;> fin_cases a <;> fin_cases c <;> simp [localEx2CLM, ex2Slot]
/-- Smoothness of `ex2System`. -/
theorem contDiff_ex2System : ContDiff ℝ ⊤ (ex2System M₁ M₂ hM₁ hM₂).config := by
  rw [localEx2_cfg]; exact localEx2CLM.contDiff
/-- Regularity of `ex2System` at every configuration-time point. -/
theorem isRegularAt_ex2System (p : ConfigTime (3 + 1)) : (ex2System M₁ M₂ hM₁ hM₂).IsRegularAt p :=
  isRegularAt_of_slot _ localEx2CLM ex2Slot (localEx2_cfg M₁ M₂ hM₁ hM₂) ex2Slot_injective
    ex2CLM_basis p
/-- Mass-metric tensor entries of `ex2System`: diagonal with `(M₁, M₁, M₂, M₂)`. -/
theorem metricG_ex2System (i j : Fin (3 + 1)) (p : ConfigTime (3 + 1)) :
    metricG (ex2System M₁ M₂ hM₁ hM₂) i j p = if i = j then ![M₁, M₁, M₂, M₂] i else 0 := by
  rw [metricG_of_slot _ localEx2CLM ex2Slot (localEx2_cfg M₁ M₂ hM₁ hM₂) ex2Slot_injective
    ex2CLM_basis i j p]
  split_ifs with hij
  · subst hij; fin_cases i <;> simp [ex2Slot]
  · rfl
/-- Linear velocity coefficients `b_i` of `ex2System` vanish identically. -/
theorem linearB_ex2System (i : Fin (3 + 1)) (p : ConfigTime (3 + 1)) :
    linearB (ex2System M₁ M₂ hM₁ hM₂) i p = 0 :=
  linearB_of_clm_zero _ localEx2CLM (localEx2_cfg M₁ M₂ hM₁ hM₂) localEx2_t0 i p
/-- Zeroth-order kinetic term `c` of `ex2System` vanishes identically. -/
theorem scalarC_ex2System (p : ConfigTime (3 + 1)) : scalarC (ex2System M₁ M₂ hM₁ hM₂) p = 0 :=
  scalarC_of_clm_zero _ localEx2CLM (localEx2_cfg M₁ M₂ hM₁ hM₂) localEx2_t0 p
end Ex2
/-- Explicit perpendicular-velocity constraint `q̇₃ = -(q̇₀ q̇₂) / q̇₁`. -/
noncomputable def ex2Alpha : Fin 1 → PhaseTime (3 + 1) 3 → ℝ :=
  fun _ p ↦ -(p.1.2 0 * p.1.2 2) / p.1.2 1
/-- Definitional formula for `ex2Alpha`. -/
theorem ex2Alpha_def : ex2Alpha = fun _ p ↦ -(p.1.2 0 * p.1.2 2) / p.1.2 1 := by rfl
/-- Pointwise evaluation formula for `ex2Alpha`. -/
@[simp, grind =] theorem ex2Alpha_apply (ν : Fin 1) (p : PhaseTime (3 + 1) 3) :
    ex2Alpha ν p = -(p.1.2 0 * p.1.2 2) / p.1.2 1 := by rfl
/-- Equivalence between `v₀ v₂ + v₁ w₀ = 0` and `w₀ = -(v₀ v₂) / v₁` when `v₁ ≠ 0`. -/
theorem ex2_constraint_iff {v₀ v₁ v₂ w₀ : ℝ} (hv₁ : v₁ ≠ 0) :
    v₀ * v₂ + v₁ * w₀ = 0 ↔ w₀ = -(v₀ * v₂) / v₁ := by
  constructor <;> intro h
  · apply mul_left_cancel₀ hv₁; field_simp; linarith
  · subst h; field_simp; ring
private lemma ex2Alpha_fn :
    ex2Alpha 0 = fun x : PhaseTime (3 + 1) 3 ↦ -(x.1.2 0 * x.1.2 2) / x.1.2 1 :=
  funext (ex2Alpha_apply 0)
private lemma contDiffAt_ex2Alpha {p : PhaseTime (3 + 1) 3} (hv₁ : p.1.2 1 ≠ 0) :
    ContDiffAt ℝ ⊤ (ex2Alpha 0) p := by
  rw [ex2Alpha_fn]; exact ContDiffAt.div (by fun_prop) (by fun_prop) hv₁
private lemma phasePartialV_ex2Alpha {p : PhaseTime (3 + 1) 3} (hv₁ : p.1.2 1 ≠ 0) :
    phasePartialV (ex2Alpha 0) 0 p = -(p.1.2 2 / p.1.2 1) ∧
      phasePartialV (ex2Alpha 0) 1 p = p.1.2 0 * p.1.2 2 / (p.1.2 1) ^ 2 ∧
      phasePartialV (ex2Alpha 0) 2 p = -(p.1.2 0 / p.1.2 1) := by
  have hgen (r : Fin 3) : phasePartialV (ex2Alpha 0) r p =
      (-(((if r = 0 then 1 else 0) * p.1.2 2 + p.1.2 0 * if r = 2 then 1 else 0) * p.1.2 1) +
        (p.1.2 0 * p.1.2 2) * if r = 1 then 1 else 0) / (p.1.2 1) ^ 2 := by
    rw [ex2Alpha_fn, phasePartialV_div r (by fun_prop) (by fun_prop) hv₁, phasePartialV_neg,
      phasePartialV_mul r (by fun_prop) (by fun_prop)]; simp only [phasePartialV_vel]; ring
  refine ⟨?_, ?_, ?_⟩ <;> [rw [hgen 0]; rw [hgen 1]; rw [hgen 2]] <;>
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> field_simp <;> ring
private lemma phasePartialQ_ex2Alpha (j : Fin 4) (p : PhaseTime (3 + 1) 3) :
    phasePartialQ (ex2Alpha 0) j p = 0 := by
  rw [ex2Alpha_fn]; exact phasePartialQ_velOnly (fun v ↦ -(v 0 * v 2) / v 1) j p
private lemma phasePartialT_ex2Alpha (p : PhaseTime (3 + 1) 3) :
    phasePartialT (ex2Alpha 0) p = 0 := by
  rw [ex2Alpha_fn]
  exact phasePartialT_indep_time (n := 3 + 1) (m := 3) (fun uv ↦ -(uv.2 0 * uv.2 2) / uv.2 1) p
private lemma fin3_forall_iff (P : Fin 3 → Prop) : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
section Ex2Coeffs
variable (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
/-- Vanishing of `coeffD` for perpendicular-velocity planar particles. -/
theorem ex2_coeffD (i r s : Fin 3) (p : PhaseTime (3 + 1) 3) :
    coeffD (ex2System M₁ M₂ hM₁ hM₂) ex2Alpha i r s p = 0 :=
  coeffD_of_clm _ localEx2CLM (localEx2_cfg M₁ M₂ hM₁ hM₂) ex2Alpha i r s p
/-- Vanishing of `coeffE` for perpendicular-velocity planar particles. -/
theorem ex2_coeffE (i r : Fin 3) (p : PhaseTime (3 + 1) 3) :
    coeffE (ex2System M₁ M₂ hM₁ hM₂) ex2Alpha i r p = 0 := by
  rw [coeffE_of_diag_clm _ localEx2CLM ![M₁, M₁, M₂, M₂] (localEx2_cfg M₁ M₂ hM₁ hM₂) localEx2_t0
    (metricG_ex2System M₁ M₂ hM₁ hM₂), phasePartialQ_ex2Alpha, mul_zero, zero_mul]
/-- Vanishing of `coeffG` for perpendicular-velocity planar particles. -/
theorem ex2_coeffG (i : Fin 3) (p : PhaseTime (3 + 1) 3) :
    coeffG (ex2System M₁ M₂ hM₁ hM₂) ex2Alpha i p = 0 := by
  rw [coeffG_of_diag_clm _ localEx2CLM ![M₁, M₁, M₂, M₂] (localEx2_cfg M₁ M₂ hM₁ hM₂) localEx2_t0
    (metricG_ex2System M₁ M₂ hM₁ hM₂), phasePartialQ_ex2Alpha, phasePartialT_ex2Alpha]; ring
section Ex2AtPoint
variable {p : PhaseTime (3 + 1) 3} (hv₁ : p.1.2 1 ≠ 0)
include M₁ M₂ hM₁ hM₂ p hv₁
private lemma ex2_coeffC_formula (i r : Fin 3) :
    coeffC (ex2System M₁ M₂ hM₁ hM₂) ex2Alpha p i r = (if i = r then ![M₁, M₁, M₂] i else 0) +
      M₂ * ![-(p.1.2 2 / p.1.2 1), p.1.2 0 * p.1.2 2 / (p.1.2 1) ^ 2, -(p.1.2 0 / p.1.2 1)] i *
        ![-(p.1.2 2 / p.1.2 1), p.1.2 0 * p.1.2 2 / (p.1.2 1) ^ 2, -(p.1.2 0 / p.1.2 1)] r := by
  obtain ⟨h0, h1, h2⟩ := phasePartialV_ex2Alpha hv₁
  rw [coeffC_of_diag _ ![M₁, M₁, M₂, M₂] ex2Alpha (metricG_ex2System M₁ M₂ hM₁ hM₂)]
  fin_cases i <;> fin_cases r <;> simp [h0, h1, h2]
/-- Entry `(0, 0)` of `coeffC` for perpendicular-velocity planar particles. -/
theorem ex2_coeffC_00 :
    coeffC (ex2System M₁ M₂ hM₁ hM₂) ex2Alpha p 0 0 = M₁ + M₂ * (p.1.2 2 / p.1.2 1) ^ 2 := by
  rw [ex2_coeffC_formula M₁ M₂ hM₁ hM₂ hv₁ 0 0]; simp; ring
/-- Entry `(1, 1)` of `coeffC` for perpendicular-velocity planar particles. -/
theorem ex2_coeffC_11 : coeffC (ex2System M₁ M₂ hM₁ hM₂) ex2Alpha p 1 1 =
    M₁ + M₂ * (p.1.2 0 * p.1.2 2 / (p.1.2 1) ^ 2) ^ 2 := by
  rw [ex2_coeffC_formula M₁ M₂ hM₁ hM₂ hv₁ 1 1]; simp; ring
/-- Entry `(2, 2)` of `coeffC` (with `M₂` for `g_{3,3}`) for perpendicular-velocity particles. -/
theorem ex2_coeffC_22 :
    coeffC (ex2System M₁ M₂ hM₁ hM₂) ex2Alpha p 2 2 = M₂ + M₂ * (p.1.2 0 / p.1.2 1) ^ 2 := by
  rw [ex2_coeffC_formula M₁ M₂ hM₁ hM₂ hv₁ 2 2]; simp; ring
/-- Entry `(0, 1)` of `coeffC` for perpendicular-velocity planar particles. -/
theorem ex2_coeffC_01 : coeffC (ex2System M₁ M₂ hM₁ hM₂) ex2Alpha p 0 1 =
    -M₂ * p.1.2 0 * (p.1.2 2) ^ 2 / (p.1.2 1) ^ 3 := by
  rw [ex2_coeffC_formula M₁ M₂ hM₁ hM₂ hv₁ 0 1]; simp; ring
/-- Entry `(1, 0)` of `coeffC` for perpendicular-velocity planar particles. -/
theorem ex2_coeffC_10 : coeffC (ex2System M₁ M₂ hM₁ hM₂) ex2Alpha p 1 0 =
    -M₂ * p.1.2 0 * (p.1.2 2) ^ 2 / (p.1.2 1) ^ 3 := by
  rw [coeffC_symm, ex2_coeffC_01 M₁ M₂ hM₁ hM₂ hv₁]
/-- Entry `(0, 2)` of `coeffC` (without spurious square) for perpendicular-velocity particles. -/
theorem ex2_coeffC_02 :
    coeffC (ex2System M₁ M₂ hM₁ hM₂) ex2Alpha p 0 2 = M₂ * p.1.2 0 * p.1.2 2 / (p.1.2 1) ^ 2 := by
  rw [ex2_coeffC_formula M₁ M₂ hM₁ hM₂ hv₁ 0 2]; simp; ring
/-- Entry `(2, 0)` of `coeffC` (without spurious square) for perpendicular-velocity particles. -/
theorem ex2_coeffC_20 :
    coeffC (ex2System M₁ M₂ hM₁ hM₂) ex2Alpha p 2 0 = M₂ * p.1.2 0 * p.1.2 2 / (p.1.2 1) ^ 2 := by
  rw [coeffC_symm, ex2_coeffC_02 M₁ M₂ hM₁ hM₂ hv₁]
/-- Entry `(1, 2)` of `coeffC` for perpendicular-velocity planar particles. -/
theorem ex2_coeffC_12 : coeffC (ex2System M₁ M₂ hM₁ hM₂) ex2Alpha p 1 2 =
    -M₂ * (p.1.2 0) ^ 2 * p.1.2 2 / (p.1.2 1) ^ 3 := by
  rw [ex2_coeffC_formula M₁ M₂ hM₁ hM₂ hv₁ 1 2]; simp; ring
/-- Entry `(2, 1)` of `coeffC` for perpendicular-velocity planar particles. -/
theorem ex2_coeffC_21 : coeffC (ex2System M₁ M₂ hM₁ hM₂) ex2Alpha p 2 1 =
    -M₂ * (p.1.2 0) ^ 2 * p.1.2 2 / (p.1.2 1) ^ 3 := by
  rw [coeffC_symm, ex2_coeffC_12 M₁ M₂ hM₁ hM₂ hv₁]
private lemma ex2_phasePartialV_restrictedKinetic_formula (r : Fin 3) :
    phasePartialV (restrictedKinetic (kineticEnergy (ex2System M₁ M₂ hM₁ hM₂)) ex2Alpha) r p =
      (if r = 0 then p.1.2 0 * (M₁ + M₂ * (p.1.2 2 / p.1.2 1) ^ 2)
       else if r = 1 then p.1.2 1 * (M₁ - M₂ * (p.1.2 0 * p.1.2 2 / (p.1.2 1) ^ 2) ^ 2)
       else M₂ * p.1.2 2 * (1 + (p.1.2 0 / p.1.2 1) ^ 2)) := by
  have hTd := (contDiff_kineticEnergy_of_diag _ ![M₁, M₁, M₂, M₂] (metricG_ex2System M₁ M₂ hM₁ hM₂)
    (linearB_ex2System M₁ M₂ hM₁ hM₂) (scalarC_ex2System M₁ M₂ hM₁ hM₂)).contDiffAt.differentiableAt
    (x := ((p.1.1, liftVel p.1.2 (fun ν ↦ ex2Alpha ν p)), p.2)) (by simp)
  rw [restrictedKinetic_def, phasePartialV_restrictToConstraints hTd
    (fun ν ↦ by fin_cases ν; exact (contDiffAt_ex2Alpha hv₁).differentiableAt (by simp)) r,
    Fin.sum_univ_one]
  simp only [phasePartialV_kineticEnergy _ ((contDiff_ex2System M₁ M₂ hM₁ hM₂).contDiffAt.of_le
      le_top), metricG_ex2System, linearB_ex2System, add_zero, Fin.sum_univ_add, Fin.sum_univ_three,
    Fin.sum_univ_one, liftVel_castAdd, liftVel_natAdd, ex2Alpha_apply]
  have hpv := phasePartialV_ex2Alpha hv₁
  fin_cases r <;> [(simp [hpv.1]; ring); (simp [hpv.2.1]; field_simp; ring); (simp [hpv.2.2]; ring)]
/-- Velocity partial derivative `∂T*/∂q̇₀` for perpendicular-velocity planar particles. -/
theorem ex2_phasePartialV_restrictedKinetic_0 :
    phasePartialV (restrictedKinetic (kineticEnergy (ex2System M₁ M₂ hM₁ hM₂)) ex2Alpha) 0 p =
      p.1.2 0 * (M₁ + M₂ * (p.1.2 2 / p.1.2 1) ^ 2) := by
  simpa using ex2_phasePartialV_restrictedKinetic_formula M₁ M₂ hM₁ hM₂ hv₁ 0
/-- Velocity partial derivative `∂T*/∂q̇₁` for perpendicular-velocity planar particles. -/
theorem ex2_phasePartialV_restrictedKinetic_1 :
    phasePartialV (restrictedKinetic (kineticEnergy (ex2System M₁ M₂ hM₁ hM₂)) ex2Alpha) 1 p =
      p.1.2 1 * (M₁ - M₂ * (p.1.2 0 * p.1.2 2 / (p.1.2 1) ^ 2) ^ 2) := by
  simpa using ex2_phasePartialV_restrictedKinetic_formula M₁ M₂ hM₁ hM₂ hv₁ 1
/-- Velocity partial derivative `∂T*/∂q̇₂` for perpendicular-velocity planar particles. -/
theorem ex2_phasePartialV_restrictedKinetic_2 :
    phasePartialV (restrictedKinetic (kineticEnergy (ex2System M₁ M₂ hM₁ hM₂)) ex2Alpha) 2 p =
      M₂ * p.1.2 2 * (1 + (p.1.2 0 / p.1.2 1) ^ 2) := by
  simpa using ex2_phasePartialV_restrictedKinetic_formula M₁ M₂ hM₁ hM₂ hv₁ 2
end Ex2AtPoint
/-- Projected Newton–d'Alembert equivalence with explicit second-order equations for Example 2. -/
theorem ex2_projected_newton_iff_vnl2 {q : ℝ → Fin (3 + 1) → ℝ} (F_act : ℝ → ParticleSpace 2)
    {I : Set ℝ} {t : ℝ} (hcon : SatisfiesConstraints ex2Alpha q I) (hIt : I ∈ 𝓝 t)
    (hq : ContDiffAt ℝ 2 q t) (hv₁ : indepVel q t 1 ≠ 0) :
    (∀ i : Fin 3, euclidDot (trajMomentumRate (ex2System M₁ M₂ hM₁ hM₂) q t - F_act t)
        (virtualBasis (ex2System M₁ M₂ hM₁ hM₂) ex2Alpha i (phasePoint q t)) = 0) ↔
      let v := indepVel q t; let a := indepAccel q t
      let F := fun j : Fin 4 ↦ genForce (ex2System M₁ M₂ hM₁ hM₂) (F_act t) j (q t, t)
      ((M₁ + M₂ * (v 2 / v 1) ^ 2) * a 0 -
          M₂ * (v 0 * v 2 / (v 1) ^ 3) * (v 2 * a 1 - v 1 * a 2) = F 0 - F 3 * v 2 / v 1) ∧
      ((M₁ + M₂ * (v 0 * v 2 / (v 1) ^ 2) ^ 2) * a 1 -
          M₂ * (v 0 * v 2 / (v 1) ^ 3) * (v 2 * a 0 + v 0 * a 2) =
        F 1 + F 3 * v 0 * v 2 / (v 1) ^ 2) ∧
      ((M₂ + M₂ * (v 0 / v 1) ^ 2) * a 2 +
          M₂ * (v 0 * v 2 / (v 1) ^ 3) * (v 1 * a 0 - v 0 * a 1) = F 2 - F 3 * v 0 / v 1) := by
  have hv1p : (phasePoint q t).1.2 1 ≠ 0 := by simpa only [phasePoint_fst_snd] using hv₁
  refine (projected_newton_iff_vnl2 (ex2System M₁ M₂ hM₁ hM₂) F_act hcon hIt hq
    ((contDiff_ex2System M₁ M₂ hM₁ hM₂).contDiffAt.of_le le_top)
    (fun ν ↦ by fin_cases ν; exact (contDiffAt_ex2Alpha hv1p).of_le le_top)).trans ?_
  have hpv := phasePartialV_ex2Alpha hv1p
  simp only [fin3_forall_iff, Fin.isValue, Fin.sum_univ_three, Fin.sum_univ_one, ex2_coeffD,
    ex2_coeffE, ex2_coeffG, zero_mul, add_zero, Finset.sum_const_zero,
    ex2_coeffC_00 M₁ M₂ hM₁ hM₂ hv1p, ex2_coeffC_01 M₁ M₂ hM₁ hM₂ hv1p,
    ex2_coeffC_02 M₁ M₂ hM₁ hM₂ hv1p, ex2_coeffC_10 M₁ M₂ hM₁ hM₂ hv1p,
    ex2_coeffC_11 M₁ M₂ hM₁ hM₂ hv1p, ex2_coeffC_12 M₁ M₂ hM₁ hM₂ hv1p,
    ex2_coeffC_20 M₁ M₂ hM₁ hM₂ hv1p, ex2_coeffC_21 M₁ M₂ hM₁ hM₂ hv1p,
    ex2_coeffC_22 M₁ M₂ hM₁ hM₂ hv1p, hpv.1, hpv.2.1, hpv.2.2, phasePoint_fst_snd,
    show (Fin.castAdd 1 (0 : Fin 3) : Fin 4) = 0 from rfl,
    show (Fin.castAdd 1 (1 : Fin 3) : Fin 4) = 1 from rfl,
    show (Fin.castAdd 1 (2 : Fin 3) : Fin 4) = 2 from rfl,
    show (Fin.natAdd 3 (0 : Fin 1) : Fin 4) = 3 from rfl]
  constructor <;> rintro ⟨h0, h1, h2⟩ <;> refine ⟨?_, ?_, ?_⟩ <;>
    first | (field_simp at h0 ⊢; linarith) | (field_simp at h1 ⊢; linarith) |
      (field_simp at h2 ⊢; linarith)
/-- Explicit restricted kinetic energy `T*` for perpendicular-velocity planar particles. -/
theorem ex2_restrictedKinetic (p : PhaseTime (3 + 1) 3) :
    restrictedKinetic (kineticEnergy (ex2System M₁ M₂ hM₁ hM₂)) ex2Alpha p =
      (1 / 2 : ℝ) * M₁ * ((p.1.2 0) ^ 2 + (p.1.2 1) ^ 2) +
        (1 / 2 : ℝ) * M₂ * (p.1.2 2) ^ 2 * (1 + (p.1.2 0 / p.1.2 1) ^ 2) := by
  rw [restrictedKinetic_of_diag _ ![M₁, M₁, M₂, M₂] ex2Alpha (metricG_ex2System M₁ M₂ hM₁ hM₂)
    (linearB_ex2System M₁ M₂ hM₁ hM₂) (scalarC_ex2System M₁ M₂ hM₁ hM₂) p,
    Fin.sum_univ_three, Fin.sum_univ_one]
  change (1 / 2 : ℝ) * ((M₁ * (p.1.2 0) ^ 2 + M₁ * (p.1.2 1) ^ 2 + M₂ * (p.1.2 2) ^ 2) +
    M₂ * (ex2Alpha 0 p) ^ 2) = _; rw [ex2Alpha_apply]; ring
private lemma ex2_restrictedKinetic_fn :
    restrictedKinetic (kineticEnergy (ex2System M₁ M₂ hM₁ hM₂)) ex2Alpha = fun p ↦
      (1 / 2 : ℝ) * M₁ * ((p.1.2 0) ^ 2 + (p.1.2 1) ^ 2) +
        (1 / 2 : ℝ) * M₂ * (p.1.2 2) ^ 2 * (1 + (p.1.2 0 / p.1.2 1) ^ 2) :=
  funext (ex2_restrictedKinetic M₁ M₂ hM₁ hM₂)
/-- Dependent momentum `∂T/∂q̇₃|_{q̇₃ = α₀}` for perpendicular-velocity planar particles. -/
theorem ex2_depMomentum (p : PhaseTime (3 + 1) 3) :
    depMomentum (kineticEnergy (ex2System M₁ M₂ hM₁ hM₂)) ex2Alpha 0 p =
      -M₂ * p.1.2 0 * p.1.2 2 / p.1.2 1 := by
  rw [depMomentum_of_diag_clm _ ![M₁, M₁, M₂, M₂] ex2Alpha (contDiff_ex2System M₁ M₂ hM₁ hM₂)
    (metricG_ex2System M₁ M₂ hM₁ hM₂) (linearB_ex2System M₁ M₂ hM₁ hM₂), ex2Alpha_apply]
  change M₂ * (-(p.1.2 0 * p.1.2 2) / p.1.2 1) = _; ring
end Ex2Coeffs
private noncomputable def ex2Dg : Fin 3 → (Fin 3 → ℝ) → ℝ :=
  ![fun v ↦ -(v 2 / v 1), fun v ↦ v 0 * v 2 / (v 1) ^ 2, fun v ↦ -(v 0 / v 1)]
private lemma ex2_coeffB_aux (i : Fin 3) {p : PhaseTime (3 + 1) 3} (hv₁ : p.1.2 1 ≠ 0)
    (accel : Fin 3 → ℝ) : coeffB ex2Alpha i 0 p accel =
      ∑ r : Fin 3, accel r * phasePartialV (fun x : PhaseTime (3 + 1) 3 ↦ ex2Dg i x.1.2) r p := by
  have hdg : (fun x : PhaseTime (3 + 1) 3 ↦ phasePartialV (ex2Alpha 0) i x) =ᶠ[𝓝 p]
      fun x ↦ ex2Dg i x.1.2 := by
    refine Filter.eventually_of_mem ((isOpen_ne.preimage
      (by fun_prop : Continuous fun x : PhaseTime (3 + 1) 3 ↦ x.1.2 1)).mem_nhds hv₁)
      fun x hx ↦ ?_
    have hp := phasePartialV_ex2Alpha hx; fin_cases i <;> [exact hp.1; exact hp.2.1; exact hp.2.2]
  exact coeffB_of_velOnly_eq (fun v ↦ -(v 0 * v 2) / v 1) ex2Dg i
    (funext fun _ ↦ ex2Alpha_apply 0 _) hdg accel
/-- Voronec coefficient `B₀⁰` for two planar particles with perpendicular velocities. -/
theorem ex2_coeffB_0 {p : PhaseTime (3 + 1) 3} (hv₁ : p.1.2 1 ≠ 0) (accel : Fin 3 → ℝ) :
    coeffB ex2Alpha 0 0 p accel = (p.1.2 2 * accel 1 - p.1.2 1 * accel 2) / (p.1.2 1) ^ 2 := by
  rw [ex2_coeffB_aux 0 hv₁ accel, Fin.sum_univ_three]
  have h0 (r : Fin 3) : phasePartialV (fun x : PhaseTime (3 + 1) 3 ↦ ex2Dg 0 x.1.2) r p =
      -((if r = 2 then 1 else 0) * p.1.2 1 - p.1.2 2 * if r = 1 then 1 else 0) / (p.1.2 1) ^ 2 := by
    change phasePartialV (fun x : PhaseTime (3 + 1) 3 ↦ -(x.1.2 2 / x.1.2 1)) r p = _
    rw [phasePartialV_neg, phasePartialV_div r (by fun_prop) (by fun_prop) hv₁]
    simp only [phasePartialV_vel]; ring
  simp only [h0, Fin.isValue, ↓reduceIte, Fin.reduceEq]; ring
/-- Voronec coefficient `B₁⁰` (with repaired factor `2`) for perpendicular-velocity particles. -/
theorem ex2_coeffB_1 {p : PhaseTime (3 + 1) 3} (hv₁ : p.1.2 1 ≠ 0) (accel : Fin 3 → ℝ) :
    coeffB ex2Alpha 1 0 p accel =
      (p.1.2 0 * accel 2 + p.1.2 2 * accel 0) / (p.1.2 1) ^ 2 -
        2 * (p.1.2 0 * p.1.2 2 / (p.1.2 1) ^ 3) * accel 1 := by
  rw [ex2_coeffB_aux 1 hv₁ accel, Fin.sum_univ_three]
  have h1 (r : Fin 3) : phasePartialV (fun x : PhaseTime (3 + 1) 3 ↦ ex2Dg 1 x.1.2) r p =
      (((if r = 0 then 1 else 0) * p.1.2 2 + p.1.2 0 * if r = 2 then 1 else 0) * (p.1.2 1) ^ 2 -
        p.1.2 0 * p.1.2 2 * (2 * p.1.2 1 * if r = 1 then 1 else 0)) / (p.1.2 1) ^ 4 := by
    change phasePartialV (fun x : PhaseTime (3 + 1) 3 ↦ x.1.2 0 * x.1.2 2 / (x.1.2 1) ^ 2) r p = _
    rw [phasePartialV_div r (by fun_prop) (by fun_prop) (pow_ne_zero 2 hv₁),
      phasePartialV_mul r (by fun_prop) (by fun_prop), phasePartialV_sq r (by fun_prop)]
    simp only [phasePartialV_vel]; ring
  simp only [h1, Fin.isValue, ↓reduceIte, Fin.reduceEq]; field_simp; ring
/-- Voronec coefficient `B₂⁰` for two planar particles with perpendicular velocities. -/
theorem ex2_coeffB_2 {p : PhaseTime (3 + 1) 3} (hv₁ : p.1.2 1 ≠ 0) (accel : Fin 3 → ℝ) :
    coeffB ex2Alpha 2 0 p accel = (-p.1.2 1 * accel 0 + p.1.2 0 * accel 1) / (p.1.2 1) ^ 2 := by
  rw [ex2_coeffB_aux 2 hv₁ accel, Fin.sum_univ_three]
  have h2 (r : Fin 3) : phasePartialV (fun x : PhaseTime (3 + 1) 3 ↦ ex2Dg 2 x.1.2) r p =
      -((if r = 0 then 1 else 0) * p.1.2 1 - p.1.2 0 * if r = 1 then 1 else 0) / (p.1.2 1) ^ 2 := by
    change phasePartialV (fun x : PhaseTime (3 + 1) 3 ↦ -(x.1.2 0 / x.1.2 1)) r p = _
    rw [phasePartialV_neg, phasePartialV_div r (by fun_prop) (by fun_prop) hv₁]
    simp only [phasePartialV_vel]; ring
  simp only [h2, Fin.isValue, ↓reduceIte, Fin.reduceEq]; ring
/-- Projected Newton–d'Alembert equivalence with the explicit Voronec equations for Example 2. -/
theorem ex2_projected_newton_iff_voronec (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    {q : ℝ → Fin (3 + 1) → ℝ} (F_act : ℝ → ParticleSpace 2) {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints ex2Alpha q I) (hIt : I ∈ 𝓝 t) (hq : ContDiffAt ℝ 2 q t)
    (hv₁ : indepVel q t 1 ≠ 0) :
    (∀ i : Fin 3, euclidDot (trajMomentumRate (ex2System M₁ M₂ hM₁ hM₂) q t - F_act t)
        (virtualBasis (ex2System M₁ M₂ hM₁ hM₂) ex2Alpha i (phasePoint q t)) = 0) ↔
      let v := indepVel q t; let a := indepAccel q t
      let F := fun j : Fin 4 ↦ genForce (ex2System M₁ M₂ hM₁ hM₂) (F_act t) j (q t, t)
      (deriv (fun s ↦ indepVel q s 0 * (M₁ + M₂ * (indepVel q s 2 / indepVel q s 1) ^ 2)) t +
          M₂ * (v 0 * v 2 / (v 1) ^ 3) * (v 2 * a 1 - v 1 * a 2) =
        F 0 - F 3 * v 2 / v 1) ∧
      (deriv (fun s ↦ indepVel q s 1 *
            (M₁ - M₂ * (indepVel q s 0 * indepVel q s 2 / (indepVel q s 1) ^ 2) ^ 2)) t +
          M₂ * (v 0 * v 2 / (v 1) ^ 3) * (v 2 * a 0 + v 0 * a 2 - 2 * (v 0 * v 2 / v 1) * a 1) =
        F 1 + F 3 * v 0 * v 2 / (v 1) ^ 2) ∧
      (deriv (fun s ↦ M₂ * indepVel q s 2 * (1 + (indepVel q s 0 / indepVel q s 1) ^ 2)) t -
          M₂ * (v 0 * v 2 / (v 1) ^ 3) * (v 1 * a 0 - v 0 * a 1) =
        F 2 - F 3 * v 0 / v 1) := by
  have hv1p : (phasePoint q t).1.2 1 ≠ 0 := by simpa only [phasePoint_fst_snd] using hv₁
  have hnhds : ∀ᶠ s in 𝓝 t, (phasePoint q s).1.2 1 ≠ 0 :=
    (continuousAt_phasePoint hq).eventually ((isOpen_ne.preimage
      (by fun_prop : Continuous fun x : PhaseTime (3 + 1) 3 ↦ x.1.2 1)).mem_nhds hv1p)
  refine (projected_newton_iff_voronec (ex2System M₁ M₂ hM₁ hM₂) F_act hcon hIt hq
    ((contDiff_ex2System M₁ M₂ hM₁ hM₂).contDiffAt.of_le le_top)
    (fun ν ↦ by fin_cases ν; exact (contDiffAt_ex2Alpha hv1p).of_le le_top)).trans ?_
  have hqT (j : Fin 4) :
      phasePartialQ (restrictedKinetic (kineticEnergy (ex2System M₁ M₂ hM₁ hM₂)) ex2Alpha) j
        (phasePoint q t) = 0 := by
    rw [ex2_restrictedKinetic_fn]
    exact phasePartialQ_velOnly (fun v ↦ (1 / 2 : ℝ) * M₁ * ((v 0) ^ 2 + (v 1) ^ 2) +
      (1 / 2 : ℝ) * M₂ * (v 2) ^ 2 * (1 + (v 0 / v 1) ^ 2)) j (phasePoint q t)
  have hd (r : Fin 3) (f : ℝ → ℝ) (hf : ∀ s, (phasePoint q s).1.2 1 ≠ 0 → phasePartialV
      (restrictedKinetic (kineticEnergy (ex2System M₁ M₂ hM₁ hM₂)) ex2Alpha) r
      (phasePoint q s) = f s) : deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy
        (ex2System M₁ M₂ hM₁ hM₂)) ex2Alpha) r (phasePoint q s)) t = deriv f t :=
    Filter.EventuallyEq.deriv_eq (hnhds.mono fun s hs ↦ hf s hs)
  have hpv := phasePartialV_ex2Alpha hv1p
  simp only [fin3_forall_iff, Fin.isValue, Fin.sum_univ_one, hqT, sub_zero, zero_mul,
    ex2_depMomentum, show (Fin.natAdd 3 (0 : Fin 1) : Fin 4) = 3 from rfl,
    hd 0 _ (fun s hs ↦ by rw [ex2_phasePartialV_restrictedKinetic_0 M₁ M₂ hM₁ hM₂ hs,
      phasePoint_fst_snd]),
    hd 1 _ (fun s hs ↦ by rw [ex2_phasePartialV_restrictedKinetic_1 M₁ M₂ hM₁ hM₂ hs,
      phasePoint_fst_snd]),
    hd 2 _ (fun s hs ↦ by rw [ex2_phasePartialV_restrictedKinetic_2 M₁ M₂ hM₁ hM₂ hs,
      phasePoint_fst_snd]),
    ex2_coeffB_0 hv1p (indepAccel q t), ex2_coeffB_1 hv1p (indepAccel q t),
    ex2_coeffB_2 hv1p (indepAccel q t), hpv.1, hpv.2.1, hpv.2.2, phasePoint_fst_snd,
    show (Fin.castAdd 1 (0 : Fin 3) : Fin 4) = 0 from rfl,
    show (Fin.castAdd 1 (1 : Fin 3) : Fin 4) = 1 from rfl,
    show (Fin.castAdd 1 (2 : Fin 3) : Fin 4) = 2 from rfl]
  constructor <;> rintro ⟨h0, h1, h2⟩ <;> refine ⟨?_, ?_, ?_⟩ <;>
    first | (field_simp at h0 ⊢; linarith) | (field_simp at h1 ⊢; linarith) |
      (field_simp at h2 ⊢; linarith)
/-- Voronec termwise cancellation in row `0` for perpendicular-velocity planar particles. -/
theorem ex2_voronec_cancel_0 (M₁ M₂ : ℝ)
    {q : ℝ → Fin (3 + 1) → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t) (hv₁ : indepVel q t 1 ≠ 0) :
    let v := indepVel q t; let a := indepAccel q t
    deriv (fun s ↦ indepVel q s 0 * (M₁ + M₂ * (indepVel q s 2 / indepVel q s 1) ^ 2)) t +
        M₂ * (v 0 * v 2 / (v 1) ^ 3) * (v 2 * a 1 - v 1 * a 2) =
      (M₁ + M₂ * (v 2 / v 1) ^ 2) * a 0 -
        M₂ * (v 0 * v 2 / (v 1) ^ 3) * (v 2 * a 1 - v 1 * a 2) := by
  have hd := fun r ↦ hasDerivAt_indepVel_coord hq r
  rw [((hd 0).fun_mul ((hasDerivAt_const t M₁).fun_add
    (((((hd 2).fun_div (hd 1) hv₁).fun_pow 2).const_mul M₂)))).deriv]
  dsimp only; norm_num; field_simp; ring
/-- Voronec termwise cancellation in row `1` (with repaired factor `2`). -/
theorem ex2_voronec_cancel_1 (M₁ M₂ : ℝ)
    {q : ℝ → Fin (3 + 1) → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t) (hv₁ : indepVel q t 1 ≠ 0) :
    let v := indepVel q t; let a := indepAccel q t
    deriv (fun s ↦ indepVel q s 1 *
          (M₁ - M₂ * (indepVel q s 0 * indepVel q s 2 / (indepVel q s 1) ^ 2) ^ 2)) t +
        M₂ * (v 0 * v 2 / (v 1) ^ 3) * (v 2 * a 0 + v 0 * a 2 - 2 * (v 0 * v 2 / v 1) * a 1) =
      (M₁ + M₂ * (v 0 * v 2 / (v 1) ^ 2) ^ 2) * a 1 -
        M₂ * (v 0 * v 2 / (v 1) ^ 3) * (v 2 * a 0 + v 0 * a 2) := by
  have hd := fun r ↦ hasDerivAt_indepVel_coord hq r
  rw [((hd 1).fun_mul ((hasDerivAt_const t M₁).fun_sub ((((((hd 0).fun_mul (hd 2)).fun_div
    ((hd 1).fun_pow 2) (pow_ne_zero 2 hv₁)).fun_pow 2).const_mul M₂)))).deriv]
  dsimp only; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_sub]; field_simp; ring
/-- Voronec termwise cancellation in row `2` for perpendicular-velocity planar particles. -/
theorem ex2_voronec_cancel_2 (M₂ : ℝ)
    {q : ℝ → Fin (3 + 1) → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t) (hv₁ : indepVel q t 1 ≠ 0) :
    let v := indepVel q t; let a := indepAccel q t
    deriv (fun s ↦ M₂ * indepVel q s 2 * (1 + (indepVel q s 0 / indepVel q s 1) ^ 2)) t -
        M₂ * (v 0 * v 2 / (v 1) ^ 3) * (v 1 * a 0 - v 0 * a 1) =
      (M₂ + M₂ * (v 0 / v 1) ^ 2) * a 2 +
        M₂ * (v 0 * v 2 / (v 1) ^ 3) * (v 1 * a 0 - v 0 * a 1) := by
  have hd := fun r ↦ hasDerivAt_indepVel_coord hq r
  rw [(((hd 2).const_mul M₂).fun_mul ((hasDerivAt_const t 1).fun_add
    (((hd 0).fun_div (hd 1) hv₁).fun_pow 2))).deriv]
  dsimp only; norm_num; field_simp; ring
/-! ### Constant-speed three-dimensional particle (degenerate `T*`) -/
private noncomputable def localSingle3DCLM : ConfigTime (2 + 1) →L[ℝ] ParticleSpace 1 :=
  ContinuousLinearMap.pi fun _ ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ)
private lemma localSingle3D_cfg (M : ℝ) (hM : 0 < M) :
    (singleParticle3DSystem M hM).config = localSingle3DCLM := by
  ext p _ c; rw [singleParticle3DSystem_config]; rfl
private lemma localSingle3D_t0 : localSingle3DCLM (0, 1) = 0 := by
  ext _ c; simp [localSingle3DCLM]
private lemma ex6Alpha_fn (sgn C : ℝ) : ex6Alpha sgn C 0 = fun x : PhaseTime (2 + 1) 2 ↦
    sgn * Real.sqrt (C ^ 2 - (x.1.2 0) ^ 2 - (x.1.2 1) ^ 2) :=
  funext (ex6Alpha_apply sgn C 0)
private lemma contDiffAt_ex6Alpha' (sgn C : ℝ) {p : PhaseTime (2 + 1) 2}
    (hC : 0 < C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) : ContDiffAt ℝ ⊤ (ex6Alpha sgn C 0) p := by
  rw [ex6Alpha_fn]; exact contDiffAt_const.mul ((ContDiffAt.sqrt (by fun_prop) hC.ne'))
private lemma phasePartialV_ex3Rad (C : ℝ) (r : Fin 2) (p : PhaseTime (2 + 1) 2) :
    phasePartialV (fun x : PhaseTime (2 + 1) 2 ↦ C ^ 2 - (x.1.2 0) ^ 2 - (x.1.2 1) ^ 2) r p =
      -2 * p.1.2 r := by
  rw [phasePartialV_sub r (by fun_prop) (by fun_prop), phasePartialV_sub r (by fun_prop)
    (by fun_prop), phasePartialV_const, phasePartialV_sq r (by fun_prop),
    phasePartialV_sq r (by fun_prop)]; simp only [phasePartialV_vel]; fin_cases r <;> simp
private lemma phasePartialV_ex6Alpha (sgn C : ℝ) {p : PhaseTime (2 + 1) 2}
    (hC : 0 < C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) (r : Fin 2) :
    phasePartialV (ex6Alpha sgn C 0) r p =
      -sgn * p.1.2 r / Real.sqrt (C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) := by
  have hu : DifferentiableAt ℝ
      (fun x : PhaseTime (2 + 1) 2 ↦ C ^ 2 - (x.1.2 0) ^ 2 - (x.1.2 1) ^ 2) p := by fun_prop
  rw [ex6Alpha_fn, phasePartialV_const_mul sgn r (hu.sqrt hC.ne'),
    phasePartialV_sqrt r hu hC.ne', phasePartialV_ex3Rad]; ring
private lemma phasePartialQ_ex6Alpha (sgn C : ℝ) (j : Fin 3) (p : PhaseTime (2 + 1) 2) :
    phasePartialQ (ex6Alpha sgn C 0) j p = 0 := by
  rw [ex6Alpha_fn]
  exact phasePartialQ_velOnly (fun v ↦ sgn * Real.sqrt (C ^ 2 - (v 0) ^ 2 - (v 1) ^ 2)) j p
private lemma phasePartialT_ex6Alpha (sgn C : ℝ) (p : PhaseTime (2 + 1) 2) :
    phasePartialT (ex6Alpha sgn C 0) p = 0 := by
  rw [ex6Alpha_fn]; exact phasePartialT_indep_time (n := 2 + 1) (m := 2)
    (fun uv ↦ sgn * Real.sqrt (C ^ 2 - (uv.2 0) ^ 2 - (uv.2 1) ^ 2)) p
private noncomputable def ex3Dg (sgn C : ℝ) : Fin 2 → (Fin 2 → ℝ) → ℝ :=
  fun i v ↦ -sgn * v i / Real.sqrt (C ^ 2 - (v 0) ^ 2 - (v 1) ^ 2)
private lemma isOpen_ex3Ball (C : ℝ) :
    IsOpen {x : PhaseTime (2 + 1) 2 | 0 < C ^ 2 - (x.1.2 0) ^ 2 - (x.1.2 1) ^ 2} :=
  isOpen_lt continuous_const (by fun_prop)
/-- Hessian expansion of the Voronec coefficient `coeffB (ex6Alpha sgn C) i 0 p accel`. -/
theorem ex3_coeffB_eq_hessian (sgn C : ℝ) {p : PhaseTime (2 + 1) 2}
    (hC : 0 < C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) (i : Fin 2) (accel : Fin 2 → ℝ) :
    coeffB (ex6Alpha sgn C) i 0 p accel =
      ∑ r : Fin 2, accel r * phasePartialV (phasePartialV (ex6Alpha sgn C 0) i) r p := by
  have hdg : (fun x : PhaseTime (2 + 1) 2 ↦ phasePartialV (ex6Alpha sgn C 0) i x) =ᶠ[𝓝 p]
      fun x ↦ ex3Dg sgn C i x.1.2 :=
    Filter.eventually_of_mem ((isOpen_ex3Ball C).mem_nhds hC) fun _ hx ↦
      phasePartialV_ex6Alpha sgn C hx i
  have hQ1 (j : Fin 3) : phasePartialQ (phasePartialV (ex6Alpha sgn C 0) i) j p = 0 := by
    rw [phasePartialQ_apply, hdg.fderiv_eq, ← phasePartialQ_apply]
    exact phasePartialQ_velOnly _ j p
  have hT1 : phasePartialT (phasePartialV (ex6Alpha sgn C 0) i) p = 0 := by
    rw [phasePartialT_apply, hdg.fderiv_eq, ← phasePartialT_apply]
    exact phasePartialT_indep_time (fun uv : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ ex3Dg sgn C i uv.2) p
  rw [coeffB_def, Fin.sum_univ_one]; simp [phasePartialQ_ex6Alpha, hQ1, hT1]
section Ex3
variable (M : ℝ) (hM : 0 < M) (sgn C : ℝ)
include M hM sgn C
/-- Vanishing of `coeffD` for the constant-speed 3D particle. -/
theorem ex3_coeffD (i r s : Fin 2) (p : PhaseTime (2 + 1) 2) :
    coeffD (singleParticle3DSystem M hM) (ex6Alpha sgn C) i r s p = 0 :=
  coeffD_of_clm _ localSingle3DCLM (localSingle3D_cfg M hM) (ex6Alpha sgn C) i r s p
/-- Vanishing of `coeffE` for the constant-speed 3D particle. -/
theorem ex3_coeffE (i r : Fin 2) (p : PhaseTime (2 + 1) 2) :
    coeffE (singleParticle3DSystem M hM) (ex6Alpha sgn C) i r p = 0 := by
  rw [coeffE_of_diag_clm _ localSingle3DCLM (fun _ ↦ M) (localSingle3D_cfg M hM) localSingle3D_t0
    (metricG_singleParticle3DSystem M hM), phasePartialQ_ex6Alpha, mul_zero, zero_mul]
/-- Vanishing of `coeffG` for the constant-speed 3D particle. -/
theorem ex3_coeffG (i : Fin 2) (p : PhaseTime (2 + 1) 2) :
    coeffG (singleParticle3DSystem M hM) (ex6Alpha sgn C) i p = 0 := by
  rw [coeffG_of_diag_clm _ localSingle3DCLM (fun _ ↦ M) (localSingle3D_cfg M hM) localSingle3D_t0
    (metricG_singleParticle3DSystem M hM), phasePartialQ_ex6Alpha, phasePartialT_ex6Alpha]; ring
section Ex3Unit
variable (hsgn : sgn ^ 2 = 1)
include hsgn
private lemma ex3_restrictedKinetic_eventually {p : PhaseTime (2 + 1) 2}
    (hC : 0 < C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) :
    restrictedKinetic (kineticEnergy (singleParticle3DSystem M hM))
      (ex6Alpha sgn C) =ᶠ[𝓝 p] fun _ ↦ (1 / 2 : ℝ) * M * C ^ 2 :=
  Filter.eventually_of_mem ((isOpen_ex3Ball C).mem_nhds hC) fun _ hx ↦
    ex6_restrictedKinetic M hM sgn C hsgn hx
/-- Vanishing velocity derivative `∂T*/∂q̇_i = 0` for the constant-speed 3D particle. -/
theorem ex3_phasePartialV_restrictedKinetic {p : PhaseTime (2 + 1) 2}
    (hC : 0 < C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) (i : Fin 2) :
    phasePartialV (restrictedKinetic (kineticEnergy (singleParticle3DSystem M hM))
      (ex6Alpha sgn C)) i p = 0 := by
  rw [phasePartialV_apply, (ex3_restrictedKinetic_eventually M hM sgn C hsgn hC).fderiv_eq,
    ← phasePartialV_apply, phasePartialV_const]
/-- Vanishing configuration derivative `∂T*/∂q_j = 0` for the constant-speed 3D particle. -/
theorem ex3_phasePartialQ_restrictedKinetic {p : PhaseTime (2 + 1) 2}
    (hC : 0 < C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) (j : Fin 3) :
    phasePartialQ (restrictedKinetic (kineticEnergy (singleParticle3DSystem M hM))
      (ex6Alpha sgn C)) j p = 0 := by
  rw [phasePartialQ_apply, (ex3_restrictedKinetic_eventually M hM sgn C hsgn hC).fderiv_eq,
    ← phasePartialQ_apply, phasePartialQ_const]
/-- Vanishing time derivative `d/dt(∂T*/∂q̇_i) = 0` along a `C^2` constant-speed trajectory. -/
theorem ex3_deriv_phasePartialV_restrictedKinetic {q : ℝ → Fin (2 + 1) → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) (hC : 0 < C ^ 2 - (indepVel q t 0) ^ 2 - (indepVel q t 1) ^ 2)
    (i : Fin 2) :
    deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy (singleParticle3DSystem M hM))
      (ex6Alpha sgn C)) i (phasePoint q s)) t = 0 := by
  have hev : (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy (singleParticle3DSystem M hM))
      (ex6Alpha sgn C)) i (phasePoint q s)) =ᶠ[𝓝 t] fun _ ↦ 0 :=
    ((continuousAt_phasePoint hq).eventually ((isOpen_ex3Ball C).mem_nhds
      (show phasePoint q t ∈ _ by
        simpa only [Set.mem_ofPred_eq, phasePoint_fst_snd] using hC))).mono
      fun _ hs ↦ ex3_phasePartialV_restrictedKinetic M hM sgn C hsgn hs i
  rw [hev.deriv_eq]; exact deriv_const t 0
private lemma ex3_coeffC_formula {p : PhaseTime (2 + 1) 2}
    (hC : 0 < C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) (i r : Fin 2) :
    coeffC (singleParticle3DSystem M hM) (ex6Alpha sgn C) p i r =
      ((if i = r then M else 0) * (C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) +
        M * p.1.2 i * p.1.2 r) / (C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) := by
  rw [coeffC_of_diag _ (fun _ ↦ M) (ex6Alpha sgn C) (metricG_singleParticle3DSystem M hM),
    phasePartialV_ex6Alpha sgn C hC i, phasePartialV_ex6Alpha sgn C hC r]
  have hne : Real.sqrt (C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
  have hne2 : C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2 ≠ 0 := hC.ne'
  field_simp; rw [Real.sq_sqrt hC.le, show sgn ^ 2 = 1 from hsgn]; ring
/-- Entry `(0, 0)` of `coeffC` for the constant-speed 3D particle. -/
theorem ex3_coeffC_00 {p : PhaseTime (2 + 1) 2} (hC : 0 < C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) :
    coeffC (singleParticle3DSystem M hM) (ex6Alpha sgn C) p 0 0 =
      M * (C ^ 2 - (p.1.2 1) ^ 2) / (C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) := by
  rw [ex3_coeffC_formula M hM sgn C hsgn hC 0 0]; simp only [↓reduceIte]; congr 1; ring
/-- Entry `(1, 1)` of `coeffC` for the constant-speed 3D particle. -/
theorem ex3_coeffC_11 {p : PhaseTime (2 + 1) 2} (hC : 0 < C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) :
    coeffC (singleParticle3DSystem M hM) (ex6Alpha sgn C) p 1 1 =
      M * (C ^ 2 - (p.1.2 0) ^ 2) / (C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) := by
  rw [ex3_coeffC_formula M hM sgn C hsgn hC 1 1]; simp only [↓reduceIte]; congr 1; ring
/-- Entry `(0, 1)` of `coeffC` for the constant-speed 3D particle. -/
theorem ex3_coeffC_01 {p : PhaseTime (2 + 1) 2} (hC : 0 < C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) :
    coeffC (singleParticle3DSystem M hM) (ex6Alpha sgn C) p 0 1 =
      M * p.1.2 0 * p.1.2 1 / (C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) := by
  rw [ex3_coeffC_formula M hM sgn C hsgn hC 0 1]; simp only [Fin.reduceEq, ↓reduceIte]; ring
/-- Entry `(1, 0)` of `coeffC` for the constant-speed 3D particle. -/
theorem ex3_coeffC_10 {p : PhaseTime (2 + 1) 2} (hC : 0 < C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) :
    coeffC (singleParticle3DSystem M hM) (ex6Alpha sgn C) p 1 0 =
      M * p.1.2 0 * p.1.2 1 / (C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) := by
  rw [coeffC_symm, ex3_coeffC_01 M hM sgn C hsgn hC]
/-- Equivalence between projected Newton–d'Alembert and explicit equations for Example 3. -/
theorem ex3_projected_newton_iff_velcost {q : ℝ → Fin (2 + 1) → ℝ} (F_act : ℝ → ParticleSpace 1)
    {I : Set ℝ} {t : ℝ} (hcon : SatisfiesConstraints (ex6Alpha sgn C) q I) (hIt : I ∈ 𝓝 t)
    (hq : ContDiffAt ℝ 2 q t) (hC : 0 < C ^ 2 - (indepVel q t 0) ^ 2 - (indepVel q t 1) ^ 2) :
    (∀ i : Fin 2, euclidDot (trajMomentumRate (singleParticle3DSystem M hM) q t - F_act t)
        (virtualBasis (singleParticle3DSystem M hM) (ex6Alpha sgn C) i (phasePoint q t)) = 0) ↔
      let v := indepVel q t; let a := indepAccel q t
      let F := fun j : Fin 3 ↦ genForce (singleParticle3DSystem M hM) (F_act t) j (q t, t)
      let den := C ^ 2 - (v 0) ^ 2 - (v 1) ^ 2
      (M * ((C ^ 2 - (v 1) ^ 2) / den) * a 0 + M * (v 0 * v 1 / den) * a 1 =
        F 0 - sgn * F 2 * v 0 / Real.sqrt den) ∧
      (M * (v 0 * v 1 / den) * a 0 + M * ((C ^ 2 - (v 0) ^ 2) / den) * a 1 =
        F 1 - sgn * F 2 * v 1 / Real.sqrt den) := by
  have hCp : 0 < C ^ 2 - ((phasePoint q t).1.2 0) ^ 2 - ((phasePoint q t).1.2 1) ^ 2 := by
    simpa only [phasePoint_fst_snd] using hC
  refine (projected_newton_iff_vnl2 (singleParticle3DSystem M hM) F_act hcon hIt hq
    ((contDiff_singleParticle3DSystem M hM).contDiffAt.of_le le_top)
    (fun ν ↦ by fin_cases ν; exact (contDiffAt_ex6Alpha' sgn C hCp).of_le le_top)).trans ?_
  have hc00 := ex3_coeffC_00 M hM sgn C hsgn hCp; have hc01 := ex3_coeffC_01 M hM sgn C hsgn hCp
  have hc10 := ex3_coeffC_10 M hM sgn C hsgn hCp; have hc11 := ex3_coeffC_11 M hM sgn C hsgn hCp
  simp only [Fin.forall_fin_two, Fin.isValue, Fin.sum_univ_two, Fin.sum_univ_one, ex3_coeffD,
    ex3_coeffE, ex3_coeffG, zero_mul, add_zero, Finset.sum_const_zero, hc00, hc01, hc10, hc11,
    phasePartialV_ex6Alpha sgn C hCp 0, phasePartialV_ex6Alpha sgn C hCp 1, phasePoint_fst_snd,
    show (Fin.castAdd 1 (0 : Fin 2) : Fin 3) = 0 from rfl,
    show (Fin.castAdd 1 (1 : Fin 2) : Fin 3) = 1 from rfl,
    show (Fin.natAdd 2 (0 : Fin 1) : Fin 3) = 2 from rfl]
  have hne : Real.sqrt (C ^ 2 - (indepVel q t 0) ^ 2 - (indepVel q t 1) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hC).ne'
  have hne2 : C ^ 2 - (indepVel q t 0) ^ 2 - (indepVel q t 1) ^ 2 ≠ 0 := hC.ne'
  constructor <;> rintro ⟨h0, h1⟩ <;> refine ⟨?_, ?_⟩ <;>
    first | (field_simp at h0 ⊢; linarith) | (field_simp at h1 ⊢; linarith)
private lemma ex3_neg_coeffB_mul_depMomentum {p : PhaseTime (2 + 1) 2}
    (hC : 0 < C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) (i : Fin 2) (accel : Fin 2 → ℝ) :
    -(coeffB (ex6Alpha sgn C) i 0 p accel *
        depMomentum (kineticEnergy (singleParticle3DSystem M hM)) (ex6Alpha sgn C) 0 p) =
      ((if i = 0 then M * ((C ^ 2 - (p.1.2 1) ^ 2) / (C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2))
        else M * (p.1.2 0 * p.1.2 1 / (C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2))) * accel 0) +
      ((if i = 0 then M * (p.1.2 0 * p.1.2 1 / (C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2))
        else M * ((C ^ 2 - (p.1.2 0) ^ 2) /
          (C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2))) * accel 1) := by
  have hdg : (fun x : PhaseTime (2 + 1) 2 ↦ phasePartialV (ex6Alpha sgn C 0) i x) =ᶠ[𝓝 p]
      fun x ↦ ex3Dg sgn C i x.1.2 :=
    Filter.eventually_of_mem ((isOpen_ex3Ball C).mem_nhds hC) fun _ hx ↦
      phasePartialV_ex6Alpha sgn C hx i
  have hu : DifferentiableAt ℝ
      (fun x : PhaseTime (2 + 1) 2 ↦ C ^ 2 - (x.1.2 0) ^ 2 - (x.1.2 1) ^ 2) p := by fun_prop
  have hhes (r : Fin 2) : phasePartialV (phasePartialV (ex6Alpha sgn C 0) i) r p =
      (-sgn * (if r = i then 1 else 0) * Real.sqrt (C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) -
        (-sgn * p.1.2 i) * (-2 * p.1.2 r /
          (2 * Real.sqrt (C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2)))) /
        (Real.sqrt (C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2)) ^ 2 := by
    rw [phasePartialV_apply, hdg.fderiv_eq, ← phasePartialV_apply]
    change phasePartialV (fun x : PhaseTime (2 + 1) 2 ↦
        -sgn * x.1.2 i / Real.sqrt (C ^ 2 - (x.1.2 0) ^ 2 - (x.1.2 1) ^ 2)) r p = _
    rw [phasePartialV_div r (by fun_prop) (hu.sqrt hC.ne') (Real.sqrt_pos.mpr hC).ne',
      phasePartialV_const_mul (-sgn) r (by fun_prop), phasePartialV_sqrt r hu hC.ne',
      phasePartialV_ex3Rad]; simp only [phasePartialV_vel, Fin.isValue]
  rw [ex3_coeffB_eq_hessian sgn C hC i accel, Fin.sum_univ_two, hhes 0, hhes 1,
    depMomentum_of_diag_clm _ (fun _ ↦ M) (ex6Alpha sgn C)
      (contDiff_singleParticle3DSystem M hM)
      (metricG_singleParticle3DSystem M hM) (linearB_singleParticle3DSystem M hM), ex6Alpha_apply]
  have hsq := Real.sq_sqrt hC.le
  have hne : Real.sqrt (C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
  have hne2 : C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2 ≠ 0 := hC.ne'
  fin_cases i <;>
    · simp; field_simp; rw [hsq]; simp only [mul_comm]; rw [show sgn ^ 2 = 1 from hsgn]; ring
/-- Explicit evaluation of `-B₀⁰ (∂T/∂q̇₂)` for the constant-speed 3D particle. -/
theorem ex3_neg_coeffB_mul_depMomentum_0 {p : PhaseTime (2 + 1) 2}
    (hC : 0 < C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) (accel : Fin 2 → ℝ) :
    -(coeffB (ex6Alpha sgn C) 0 0 p accel *
        depMomentum (kineticEnergy (singleParticle3DSystem M hM)) (ex6Alpha sgn C) 0 p) =
      M * ((C ^ 2 - (p.1.2 1) ^ 2) / (C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2)) * accel 0 +
        M * (p.1.2 0 * p.1.2 1 / (C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2)) * accel 1 := by
  simpa using ex3_neg_coeffB_mul_depMomentum M hM sgn C hsgn hC 0 accel
/-- Explicit evaluation of `-B₁⁰ (∂T/∂q̇₂)` for the constant-speed 3D particle. -/
theorem ex3_neg_coeffB_mul_depMomentum_1 {p : PhaseTime (2 + 1) 2}
    (hC : 0 < C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) (accel : Fin 2 → ℝ) :
    -(coeffB (ex6Alpha sgn C) 1 0 p accel *
        depMomentum (kineticEnergy (singleParticle3DSystem M hM)) (ex6Alpha sgn C) 0 p) =
      M * (p.1.2 0 * p.1.2 1 / (C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2)) * accel 0 +
        M * ((C ^ 2 - (p.1.2 0) ^ 2) / (C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2)) * accel 1 := by
  simpa using ex3_neg_coeffB_mul_depMomentum M hM sgn C hsgn hC 1 accel
private lemma ex3_voronec_lhs_eq_velcost_gen {q : ℝ → Fin (2 + 1) → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) (hC : 0 < C ^ 2 - (indepVel q t 0) ^ 2 - (indepVel q t 1) ^ 2)
    (i : Fin 2) :
    deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy (singleParticle3DSystem M hM))
          (ex6Alpha sgn C)) i (phasePoint q s)) t -
        phasePartialQ (restrictedKinetic (kineticEnergy (singleParticle3DSystem M hM))
          (ex6Alpha sgn C)) (Fin.castAdd 1 i) (phasePoint q t) -
        phasePartialQ (restrictedKinetic (kineticEnergy (singleParticle3DSystem M hM))
          (ex6Alpha sgn C)) (Fin.natAdd 2 0) (phasePoint q t) *
          phasePartialV (ex6Alpha sgn C 0) i (phasePoint q t) -
        coeffB (ex6Alpha sgn C) i 0 (phasePoint q t) (indepAccel q t) *
          depMomentum (kineticEnergy (singleParticle3DSystem M hM))
            (ex6Alpha sgn C) 0 (phasePoint q t) =
      -(coeffB (ex6Alpha sgn C) i 0 (phasePoint q t) (indepAccel q t) *
        depMomentum (kineticEnergy (singleParticle3DSystem M hM))
          (ex6Alpha sgn C) 0 (phasePoint q t)) := by
  have hCp : 0 < C ^ 2 - ((phasePoint q t).1.2 0) ^ 2 - ((phasePoint q t).1.2 1) ^ 2 := by
    simpa only [phasePoint_fst_snd] using hC
  rw [ex3_deriv_phasePartialV_restrictedKinetic M hM sgn C hsgn hq hC i,
    ex3_phasePartialQ_restrictedKinetic M hM sgn C hsgn hCp _,
    ex3_phasePartialQ_restrictedKinetic M hM sgn C hsgn hCp _]; simp
/-- Voronec left-hand side reduction for coordinate `0` of the constant-speed 3D particle. -/
theorem ex3_voronec_lhs_eq_velcost_0 {q : ℝ → Fin (2 + 1) → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t)
    (hC : 0 < C ^ 2 - (indepVel q t 0) ^ 2 - (indepVel q t 1) ^ 2) :
    let v := indepVel q t; let a := indepAccel q t; let den := C ^ 2 - (v 0) ^ 2 - (v 1) ^ 2
    deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy (singleParticle3DSystem M hM))
          (ex6Alpha sgn C)) 0 (phasePoint q s)) t -
        phasePartialQ (restrictedKinetic (kineticEnergy (singleParticle3DSystem M hM))
          (ex6Alpha sgn C)) (Fin.castAdd 1 0) (phasePoint q t) -
        phasePartialQ (restrictedKinetic (kineticEnergy (singleParticle3DSystem M hM))
          (ex6Alpha sgn C)) (Fin.natAdd 2 0) (phasePoint q t) *
          phasePartialV (ex6Alpha sgn C 0) 0 (phasePoint q t) -
        coeffB (ex6Alpha sgn C) 0 0 (phasePoint q t) (indepAccel q t) *
          depMomentum (kineticEnergy (singleParticle3DSystem M hM))
            (ex6Alpha sgn C) 0 (phasePoint q t) =
      M * ((C ^ 2 - (v 1) ^ 2) / den) * a 0 + M * (v 0 * v 1 / den) * a 1 := by
  rw [ex3_voronec_lhs_eq_velcost_gen M hM sgn C hsgn hq hC 0]
  simpa only [phasePoint_fst_snd] using ex3_neg_coeffB_mul_depMomentum_0 M hM sgn C hsgn
    (p := phasePoint q t) (by simpa only [phasePoint_fst_snd] using hC) (indepAccel q t)
/-- Voronec left-hand side reduction for coordinate `1` of the constant-speed 3D particle. -/
theorem ex3_voronec_lhs_eq_velcost_1 {q : ℝ → Fin (2 + 1) → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t)
    (hC : 0 < C ^ 2 - (indepVel q t 0) ^ 2 - (indepVel q t 1) ^ 2) :
    let v := indepVel q t; let a := indepAccel q t; let den := C ^ 2 - (v 0) ^ 2 - (v 1) ^ 2
    deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy (singleParticle3DSystem M hM))
          (ex6Alpha sgn C)) 1 (phasePoint q s)) t -
        phasePartialQ (restrictedKinetic (kineticEnergy (singleParticle3DSystem M hM))
          (ex6Alpha sgn C)) (Fin.castAdd 1 1) (phasePoint q t) -
        phasePartialQ (restrictedKinetic (kineticEnergy (singleParticle3DSystem M hM))
          (ex6Alpha sgn C)) (Fin.natAdd 2 0) (phasePoint q t) *
          phasePartialV (ex6Alpha sgn C 0) 1 (phasePoint q t) -
        coeffB (ex6Alpha sgn C) 1 0 (phasePoint q t) (indepAccel q t) *
          depMomentum (kineticEnergy (singleParticle3DSystem M hM))
            (ex6Alpha sgn C) 0 (phasePoint q t) =
      M * (v 0 * v 1 / den) * a 0 + M * ((C ^ 2 - (v 0) ^ 2) / den) * a 1 := by
  rw [ex3_voronec_lhs_eq_velcost_gen M hM sgn C hsgn hq hC 1]
  simpa only [phasePoint_fst_snd] using ex3_neg_coeffB_mul_depMomentum_1 M hM sgn C hsgn
    (p := phasePoint q t) (by simpa only [phasePoint_fst_snd] using hC) (indepAccel q t)
end Ex3Unit
end Ex3
end
end Papers.arxiv_2107_04595
