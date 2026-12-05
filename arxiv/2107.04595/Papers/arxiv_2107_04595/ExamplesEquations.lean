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

/-!
# Nonholonomic Pendulum Second-Order Equations-of-Motion Example

Geometric normal-intersection constraint equivalence and explicit second-order coefficients
(`coeffC`, `coeffD`, `coeffE`, `coeffG`) for Section 2 Example 1 (`arXiv:2107.04595v1`,
standard Lean axioms).

## Main declarations

* `ex1_normal_intercept_eq_iff`, `ex1_constraint_iff`, `ex1_intercept_iff_ex4Alpha`,
  `ex1Phi`, `ex1Phi_def`, `ex1Phi_apply`, `ex1Psi`, `ex1Psi_def`, `ex1Psi_apply`,
  `ex1_coeffC_00`, `ex1_coeffC_01`, `ex1_coeffC_10`, `ex1_coeffC_02`, `ex1_coeffC_20`,
  `ex1_coeffC_11`, `ex1_coeffC_12`, `ex1_coeffC_21`, `ex1_coeffC_22`, `ex1_coeffD`,
  `ex1_coeffE_00`, `ex1_coeffE_01`, `ex1_coeffE_02`, `ex1_coeffE_10`, `ex1_coeffE_11`,
  `ex1_coeffE_12`, `ex1_coeffE_20`, `ex1_coeffE_21`, `ex1_coeffE_22`,
  `ex1_coeffG_0`, `ex1_coeffG_1`, `ex1_coeffG_2`.

## Source correspondence & errata

* Sec. 2.1 Ex. 1 (`main.tex:343-393`): `main.tex:346` prints `{\dot y}_1{\dot y}_1` for
  `y_1{\dot y}_1`; `main.tex:376` writes `m_2` for `M_2`; `main.tex:390` omits `-` in the second
  component of `G`.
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

/-! ### Nonholonomic pendulum second-order coefficients -/
/-- Normal-line `y`-intercept equality iff the bilinear velocity-position relation holds. -/
theorem ex1_normal_intercept_eq_iff {x₁ y₁ x₂ y₂ vx₁ vy₁ vx₂ vy₂ : ℝ}
    (hvy₁ : vy₁ ≠ 0) (hvy₂ : vy₂ ≠ 0) :
    y₁ + x₁ * vx₁ / vy₁ = y₂ + x₂ * vx₂ / vy₂ ↔
      vy₂ * (x₁ * vx₁ + y₁ * vy₁) - vy₁ * (x₂ * vx₂ + y₂ * vy₂) = 0 := by
  constructor <;> intro h
  · field_simp at h; linarith
  · field_simp; linarith
/-- Equivalence between bilinear normal-intersection relation and `w₀ = ex4Alpha 0 p`. -/
theorem ex1_constraint_iff {p : PhaseTime (3 + 1) 3} {w₀ : ℝ}
    (hq₃ : p.1.1 3 ≠ 0) (hv₁ : p.1.2 1 ≠ 0) :
    p.1.2 2 * (p.1.1 0 * p.1.2 0 + p.1.1 1 * p.1.2 1) -
        p.1.2 1 * (p.1.1 3 * w₀ + p.1.1 2 * p.1.2 2) = 0 ↔ w₀ = ex4Alpha 0 p := by
  rw [ex4Alpha_apply]; constructor <;> intro h
  · apply mul_left_cancel₀ hq₃; apply mul_left_cancel₀ hv₁; field_simp; linarith
  · subst h; field_simp; ring
/-- Equivalence between normal-line `y`-axis intercept equality and `w₀ = ex4Alpha 0 p`. -/
theorem ex1_intercept_iff_ex4Alpha {p : PhaseTime (3 + 1) 3} {w₀ : ℝ}
    (hq₃ : p.1.1 3 ≠ 0) (hv₁ : p.1.2 1 ≠ 0) (hv₂ : p.1.2 2 ≠ 0) :
    p.1.1 1 + p.1.1 0 * p.1.2 0 / p.1.2 1 = p.1.1 2 + p.1.1 3 * w₀ / p.1.2 2 ↔
      w₀ = ex4Alpha 0 p :=
  (ex1_normal_intercept_eq_iff hv₁ hv₂).trans (ex1_constraint_iff hq₃ hv₁)
/-- First auxiliary coefficient `Φ = q₀ q̇₂ / (q₃ q̇₁)` for the nonholonomic pendulum. -/
noncomputable def ex1Phi (p : PhaseTime (3 + 1) 3) : ℝ := p.1.1 0 * p.1.2 2 / (p.1.1 3 * p.1.2 1)
/-- Definitional formula for `ex1Phi`. -/
theorem ex1Phi_def : ex1Phi = fun p ↦ p.1.1 0 * p.1.2 2 / (p.1.1 3 * p.1.2 1) := by rfl
/-- Pointwise evaluation formula for `ex1Phi`. -/
@[simp, grind =] theorem ex1Phi_apply (p : PhaseTime (3 + 1) 3) :
    ex1Phi p = p.1.1 0 * p.1.2 2 / (p.1.1 3 * p.1.2 1) := by rfl
/-- Second auxiliary coefficient `Ψ = (q₁ - q₂ + q₀ q̇₀ / q̇₁) / q₃`. -/
noncomputable def ex1Psi (p : PhaseTime (3 + 1) 3) : ℝ :=
  (p.1.1 1 - p.1.1 2 + p.1.1 0 * p.1.2 0 / p.1.2 1) / p.1.1 3
/-- Definitional formula for `ex1Psi`. -/
theorem ex1Psi_def :
    ex1Psi = fun p ↦ (p.1.1 1 - p.1.1 2 + p.1.1 0 * p.1.2 0 / p.1.2 1) / p.1.1 3 := by rfl
/-- Pointwise evaluation formula for `ex1Psi`. -/
@[simp, grind =] theorem ex1Psi_apply (p : PhaseTime (3 + 1) 3) :
    ex1Psi p = (p.1.1 1 - p.1.1 2 + p.1.1 0 * p.1.2 0 / p.1.2 1) / p.1.1 3 := by rfl
private noncomputable def localEx4CLM : ConfigTime (3 + 1) →L[ℝ] ParticleSpace 2 :=
  ContinuousLinearMap.pi fun a ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun c : Fin 3 ↦ ((if a = 0 then
      ![ContinuousLinearMap.proj (0 : Fin 4), ContinuousLinearMap.proj 1, 0] c
      else ![ContinuousLinearMap.proj (3 : Fin 4), ContinuousLinearMap.proj 2, 0] c)).comp
      (ContinuousLinearMap.fst ℝ _ _))
private lemma localEx4_cfg (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    (ex4System M₁ M₂ hM₁ hM₂).config = localEx4CLM := by
  ext p a c; rw [ex4System_config]; fin_cases a <;> fin_cases c <;> rfl
private lemma localEx4_t0 : localEx4CLM (0, 1) = 0 := by
  ext a c; fin_cases a <;> fin_cases c <;> simp [localEx4CLM]
private lemma ex4Alpha_fn : ex4Alpha 0 = fun x : PhaseTime (3 + 1) 3 ↦
    (x.1.2 2 / x.1.1 3) * (x.1.1 1 - x.1.1 2 + x.1.1 0 * x.1.2 0 / x.1.2 1) :=
  funext (ex4Alpha_apply 0)
private lemma phasePartialV_ex4Alpha {p : PhaseTime (3 + 1) 3}
    (hq₃ : p.1.1 3 ≠ 0) (hv₁ : p.1.2 1 ≠ 0) :
    phasePartialV (ex4Alpha 0) 0 p = ex1Phi p ∧
      phasePartialV (ex4Alpha 0) 1 p = -(p.1.2 0 / p.1.2 1) * ex1Phi p ∧
      phasePartialV (ex4Alpha 0) 2 p = ex1Psi p := by
  have hca : ContDiffAt ℝ ⊤ (fun x : PhaseTime (3 + 1) 3 ↦ x.1.2 2 / x.1.1 3) p :=
    ContDiffAt.div (by fun_prop) (by fun_prop) hq₃
  have hcq : ContDiffAt ℝ ⊤ (fun x : PhaseTime (3 + 1) 3 ↦ x.1.1 0 * x.1.2 0 / x.1.2 1) p :=
    ContDiffAt.div (by fun_prop) (by fun_prop) hv₁
  have hda := hca.differentiableAt (by simp)
  have hdq := hcq.differentiableAt (by simp)
  have hdb : DifferentiableAt ℝ
      (fun x : PhaseTime (3 + 1) 3 ↦ x.1.1 1 - x.1.1 2 + x.1.1 0 * x.1.2 0 / x.1.2 1) p :=
    (by fun_prop : DifferentiableAt ℝ (fun x : PhaseTime (3 + 1) 3 ↦ x.1.1 1 - x.1.1 2) p).add hdq
  have hgen (r : Fin 3) : phasePartialV (ex4Alpha 0) r p =
      ((if r = 2 then 1 else 0) / p.1.1 3) * (p.1.1 1 - p.1.1 2 + p.1.1 0 * p.1.2 0 / p.1.2 1) +
        (p.1.2 2 / p.1.1 3) * (p.1.1 0 * (((if r = 0 then 1 else 0) * p.1.2 1 -
          p.1.2 0 * (if r = 1 then 1 else 0)) / (p.1.2 1) ^ 2)) := by
    rw [ex4Alpha_fn, phasePartialV_mul r hda hdb, phasePartialV_div r (by fun_prop) (by fun_prop)
      hq₃, phasePartialV_add r (by fun_prop) hdq, phasePartialV_sub r (by fun_prop) (by fun_prop),
      phasePartialV_div r (by fun_prop) (by fun_prop) hv₁,
      phasePartialV_mul r (by fun_prop) (by fun_prop)]
    simp only [phasePartialV_coord, phasePartialV_vel]
    fin_cases r <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceEq, ↓reduceIte] <;> field_simp <;> ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hgen 0, ex1Phi_apply]; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]; field_simp; ring
  · rw [hgen 1, ex1Phi_apply]; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]; field_simp; ring
  · rw [hgen 2, ex1Psi_apply]; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]; field_simp; ring
private lemma phasePartialQ_ex4Alpha {p : PhaseTime (3 + 1) 3}
    (hq₃ : p.1.1 3 ≠ 0) (hv₁ : p.1.2 1 ≠ 0) :
    phasePartialQ (ex4Alpha 0) 0 p = p.1.2 0 * p.1.2 2 / (p.1.1 3 * p.1.2 1) ∧
      phasePartialQ (ex4Alpha 0) 1 p = p.1.2 2 / p.1.1 3 ∧
      phasePartialQ (ex4Alpha 0) 2 p = -(p.1.2 2 / p.1.1 3) ∧
      phasePartialQ (ex4Alpha 0) 3 p = -(p.1.2 2 / p.1.1 3) * ex1Psi p := by
  have hca : ContDiffAt ℝ ⊤ (fun x : PhaseTime (3 + 1) 3 ↦ x.1.2 2 / x.1.1 3) p :=
    ContDiffAt.div (by fun_prop) (by fun_prop) hq₃
  have hcq : ContDiffAt ℝ ⊤ (fun x : PhaseTime (3 + 1) 3 ↦ x.1.1 0 * x.1.2 0 / x.1.2 1) p :=
    ContDiffAt.div (by fun_prop) (by fun_prop) hv₁
  have hda := hca.differentiableAt (by simp)
  have hdq := hcq.differentiableAt (by simp)
  have hdb : DifferentiableAt ℝ
      (fun x : PhaseTime (3 + 1) 3 ↦ x.1.1 1 - x.1.1 2 + x.1.1 0 * x.1.2 0 / x.1.2 1) p :=
    (by fun_prop : DifferentiableAt ℝ (fun x : PhaseTime (3 + 1) 3 ↦ x.1.1 1 - x.1.1 2) p).add hdq
  have hgen (j : Fin 4) : phasePartialQ (ex4Alpha 0) j p =
      (-(p.1.2 2 * if j = 3 then 1 else 0) / (p.1.1 3) ^ 2) *
          (p.1.1 1 - p.1.1 2 + p.1.1 0 * p.1.2 0 / p.1.2 1) +
        (p.1.2 2 / p.1.1 3) * ((if j = 1 then 1 else 0) - (if j = 2 then 1 else 0) +
          (if j = 0 then 1 else 0) * p.1.2 0 / p.1.2 1) := by
    rw [ex4Alpha_fn, phasePartialQ_mul j hda hdb, phasePartialQ_div j (by fun_prop) (by fun_prop)
      hq₃, phasePartialQ_add j (by fun_prop) hdq, phasePartialQ_sub j (by fun_prop) (by fun_prop),
      phasePartialQ_div j (by fun_prop) (by fun_prop) hv₁,
      phasePartialQ_mul j (by fun_prop) (by fun_prop)]
    simp only [phasePartialQ_coord, phasePartialQ_vel]
    fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceEq, ↓reduceIte] <;> field_simp <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hgen 0]; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]; field_simp; ring
  · rw [hgen 1]; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]; field_simp; ring
  · rw [hgen 2]; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]; field_simp; ring
  · rw [hgen 3, ex1Psi_apply]; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]; field_simp; ring
private lemma phasePartialT_ex4Alpha (p : PhaseTime (3 + 1) 3) :
    phasePartialT (ex4Alpha 0) p = 0 := by
  rw [ex4Alpha_fn]; exact phasePartialT_indep_time (n := 3 + 1) (m := 3)
    (fun uv ↦ (uv.2 2 / uv.1 3) * (uv.1 1 - uv.1 2 + uv.1 0 * uv.2 0 / uv.2 1)) p
section Ex1Coeffs
variable (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
/-- Vanishing of `coeffD` for the nonholonomic pendulum. -/
theorem ex1_coeffD (i r s : Fin 3) (p : PhaseTime (3 + 1) 3) :
    coeffD (ex4System M₁ M₂ hM₁ hM₂) ex4Alpha i r s p = 0 :=
  coeffD_of_clm _ localEx4CLM (localEx4_cfg M₁ M₂ hM₁ hM₂) ex4Alpha i r s p
section Ex1AtPoint
variable {p : PhaseTime (3 + 1) 3} (hq₃ : p.1.1 3 ≠ 0) (hv₁ : p.1.2 1 ≠ 0)
include M₁ M₂ hM₁ hM₂ p hq₃ hv₁
private lemma ex1_coeffC_formula (i r : Fin 3) :
    coeffC (ex4System M₁ M₂ hM₁ hM₂) ex4Alpha p i r = (if i = r then ![M₁, M₁, M₂] i else 0) +
      M₂ * ![ex1Phi p, -(p.1.2 0 / p.1.2 1) * ex1Phi p, ex1Psi p] i *
        ![ex1Phi p, -(p.1.2 0 / p.1.2 1) * ex1Phi p, ex1Psi p] r := by
  obtain ⟨h0, h1, h2⟩ := phasePartialV_ex4Alpha hq₃ hv₁
  rw [coeffC_of_diag _ ![M₁, M₁, M₂, M₂] ex4Alpha (metricG_ex4System M₁ M₂ hM₁ hM₂)]
  fin_cases i <;> fin_cases r <;> simp [h0, h1, h2]
/-- Entry `(0, 0)` of the inertia matrix `coeffC` for the nonholonomic pendulum. -/
theorem ex1_coeffC_00 :
    coeffC (ex4System M₁ M₂ hM₁ hM₂) ex4Alpha p 0 0 = M₁ + M₂ * (ex1Phi p) ^ 2 := by
  rw [ex1_coeffC_formula M₁ M₂ hM₁ hM₂ hq₃ hv₁ 0 0]; simp; ring
/-- Entry `(0, 1)` of the inertia matrix `coeffC` for the nonholonomic pendulum. -/
theorem ex1_coeffC_01 : coeffC (ex4System M₁ M₂ hM₁ hM₂) ex4Alpha p 0 1 =
    -M₂ * (p.1.2 0 / p.1.2 1) * (ex1Phi p) ^ 2 := by
  rw [ex1_coeffC_formula M₁ M₂ hM₁ hM₂ hq₃ hv₁ 0 1]; simp; ring
/-- Entry `(1, 0)` of the inertia matrix `coeffC` for the nonholonomic pendulum. -/
theorem ex1_coeffC_10 : coeffC (ex4System M₁ M₂ hM₁ hM₂) ex4Alpha p 1 0 =
    -M₂ * (p.1.2 0 / p.1.2 1) * (ex1Phi p) ^ 2 := by
  rw [coeffC_symm, ex1_coeffC_01 M₁ M₂ hM₁ hM₂ hq₃ hv₁]
/-- Entry `(0, 2)` of the inertia matrix `coeffC` for the nonholonomic pendulum. -/
theorem ex1_coeffC_02 :
    coeffC (ex4System M₁ M₂ hM₁ hM₂) ex4Alpha p 0 2 = M₂ * ex1Phi p * ex1Psi p := by
  rw [ex1_coeffC_formula M₁ M₂ hM₁ hM₂ hq₃ hv₁ 0 2]; simp
/-- Entry `(2, 0)` of the inertia matrix `coeffC` for the nonholonomic pendulum. -/
theorem ex1_coeffC_20 :
    coeffC (ex4System M₁ M₂ hM₁ hM₂) ex4Alpha p 2 0 = M₂ * ex1Phi p * ex1Psi p := by
  rw [coeffC_symm, ex1_coeffC_02 M₁ M₂ hM₁ hM₂ hq₃ hv₁]
/-- Entry `(1, 1)` of the inertia matrix `coeffC` for the nonholonomic pendulum. -/
theorem ex1_coeffC_11 : coeffC (ex4System M₁ M₂ hM₁ hM₂) ex4Alpha p 1 1 =
    M₁ + M₂ * (p.1.2 0 / p.1.2 1) ^ 2 * (ex1Phi p) ^ 2 := by
  rw [ex1_coeffC_formula M₁ M₂ hM₁ hM₂ hq₃ hv₁ 1 1]; simp; ring
/-- Entry `(1, 2)` of the inertia matrix `coeffC` for the nonholonomic pendulum. -/
theorem ex1_coeffC_12 : coeffC (ex4System M₁ M₂ hM₁ hM₂) ex4Alpha p 1 2 =
    -M₂ * (p.1.2 0 / p.1.2 1) * ex1Phi p * ex1Psi p := by
  rw [ex1_coeffC_formula M₁ M₂ hM₁ hM₂ hq₃ hv₁ 1 2]
  simp only [Fin.reduceEq, ↓reduceIte, zero_add, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]; ring
/-- Entry `(2, 1)` of the inertia matrix `coeffC` for the nonholonomic pendulum. -/
theorem ex1_coeffC_21 : coeffC (ex4System M₁ M₂ hM₁ hM₂) ex4Alpha p 2 1 =
    -M₂ * (p.1.2 0 / p.1.2 1) * ex1Phi p * ex1Psi p := by
  rw [coeffC_symm, ex1_coeffC_12 M₁ M₂ hM₁ hM₂ hq₃ hv₁]
/-- Entry `(2, 2)` of the inertia matrix `coeffC` for the nonholonomic pendulum. -/
theorem ex1_coeffC_22 :
    coeffC (ex4System M₁ M₂ hM₁ hM₂) ex4Alpha p 2 2 = M₂ + M₂ * (ex1Psi p) ^ 2 := by
  rw [ex1_coeffC_formula M₁ M₂ hM₁ hM₂ hq₃ hv₁ 2 2]; simp; ring
private lemma ex1_coeffE_formula (i r : Fin 3) : coeffE (ex4System M₁ M₂ hM₁ hM₂) ex4Alpha i r p =
    M₂ * ![p.1.2 0 * p.1.2 2 / (p.1.1 3 * p.1.2 1), p.1.2 2 / p.1.1 3, -(p.1.2 2 / p.1.1 3)] r *
      ![ex1Phi p, -(p.1.2 0 / p.1.2 1) * ex1Phi p, ex1Psi p] i := by
  obtain ⟨hv0, hv1, hv2⟩ := phasePartialV_ex4Alpha hq₃ hv₁
  obtain ⟨hq0, hq1, hq2, _⟩ := phasePartialQ_ex4Alpha hq₃ hv₁
  rw [coeffE_of_diag_clm _ localEx4CLM ![M₁, M₁, M₂, M₂] (localEx4_cfg M₁ M₂ hM₁ hM₂) localEx4_t0
    (metricG_ex4System M₁ M₂ hM₁ hM₂)]
  fin_cases i <;> fin_cases r <;> simp [hv0, hv1, hv2, hq0, hq1, hq2]
/-- Entry `(0, 1)` of `coeffE` for the nonholonomic pendulum. -/
theorem ex1_coeffE_01 :
    coeffE (ex4System M₁ M₂ hM₁ hM₂) ex4Alpha 0 1 p = M₂ * ex1Phi p * (p.1.2 2 / p.1.1 3) := by
  rw [ex1_coeffE_formula M₁ M₂ hM₁ hM₂ hq₃ hv₁ 0 1]; simp [ex1Phi_apply]; ring
/-- Entry `(0, 2)` of `coeffE` for the nonholonomic pendulum. -/
theorem ex1_coeffE_02 :
    coeffE (ex4System M₁ M₂ hM₁ hM₂) ex4Alpha 0 2 p = M₂ * ex1Phi p * (-(p.1.2 2 / p.1.1 3)) := by
  rw [ex1_coeffE_formula M₁ M₂ hM₁ hM₂ hq₃ hv₁ 0 2]; simp [ex1Phi_apply]; ring
private lemma ex1_coeffG_formula (i : Fin 3) : coeffG (ex4System M₁ M₂ hM₁ hM₂) ex4Alpha i p =
    -(M₂ * (p.1.2 2) ^ 2 / p.1.1 3) * (ex1Psi p) ^ 2 *
      ![ex1Phi p, -(p.1.2 0 / p.1.2 1) * ex1Phi p, ex1Psi p] i := by
  obtain ⟨hv0, hv1, hv2⟩ := phasePartialV_ex4Alpha hq₃ hv₁
  have hdiag3 : (![M₁, M₁, M₂, M₂] : Fin 4 → ℝ) (Fin.natAdd 3 (0 : Fin 1)) = M₂ := rfl
  rw [coeffG_of_diag_clm _ localEx4CLM ![M₁, M₁, M₂, M₂] (localEx4_cfg M₁ M₂ hM₁ hM₂) localEx4_t0
    (metricG_ex4System M₁ M₂ hM₁ hM₂), phasePartialT_ex4Alpha, add_zero, hdiag3,
    show (Fin.natAdd 3 (0 : Fin 1) : Fin 4) = 3 from rfl,
    (phasePartialQ_ex4Alpha hq₃ hv₁).2.2.2, ex4Alpha_apply]
  fin_cases i
  · simp only [Fin.zero_eta, hv0, Matrix.cons_val_zero, ex1Psi_apply]; ring
  · simp only [Fin.mk_one, hv1, Matrix.cons_val_one, Matrix.cons_val_zero, ex1Psi_apply]; ring
  · simp only [Fin.reduceFinMk, hv2, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      ex1Psi_apply]; ring
/-- Component `0` of `coeffG` for the nonholonomic pendulum. -/
theorem ex1_coeffG_0 : coeffG (ex4System M₁ M₂ hM₁ hM₂) ex4Alpha 0 p =
    -(M₂ * (p.1.2 2) ^ 2 / p.1.1 3) * (ex1Psi p) ^ 2 * ex1Phi p := by
  simpa using ex1_coeffG_formula M₁ M₂ hM₁ hM₂ hq₃ hv₁ 0
/-- Component `1` of `coeffG` for the nonholonomic pendulum (with repaired minus sign). -/
theorem ex1_coeffG_1 : coeffG (ex4System M₁ M₂ hM₁ hM₂) ex4Alpha 1 p =
    -(M₂ * (p.1.2 2) ^ 2 / p.1.1 3) * (ex1Psi p) ^ 2 * (-(p.1.2 0 / p.1.2 1) * ex1Phi p) := by
  simpa using ex1_coeffG_formula M₁ M₂ hM₁ hM₂ hq₃ hv₁ 1
/-- Component `2` of `coeffG` for the nonholonomic pendulum. -/
theorem ex1_coeffG_2 : coeffG (ex4System M₁ M₂ hM₁ hM₂) ex4Alpha 2 p =
    -(M₂ * (p.1.2 2) ^ 2 / p.1.1 3) * (ex1Psi p) ^ 2 * ex1Psi p := by
  simpa using ex1_coeffG_formula M₁ M₂ hM₁ hM₂ hq₃ hv₁ 2
end Ex1AtPoint
/-- Entry `(0, 0)` of `coeffE` for the nonholonomic pendulum. -/
theorem ex1_coeffE_00 {p : PhaseTime (3 + 1) 3} (hq₀ : p.1.1 0 ≠ 0) (hq₃ : p.1.1 3 ≠ 0)
    (hv₁ : p.1.2 1 ≠ 0) : coeffE (ex4System M₁ M₂ hM₁ hM₂) ex4Alpha 0 0 p =
      M₂ * ex1Phi p * (p.1.2 0 / p.1.1 0 * ex1Phi p) := by
  rw [ex1_coeffE_formula M₁ M₂ hM₁ hM₂ hq₃ hv₁ 0 0]; simp [ex1Phi_apply]; field_simp
/-- Entry `(1, 0)` of `coeffE` for the nonholonomic pendulum. -/
theorem ex1_coeffE_10 {p : PhaseTime (3 + 1) 3} (hq₀ : p.1.1 0 ≠ 0) (hq₃ : p.1.1 3 ≠ 0)
    (hv₁ : p.1.2 1 ≠ 0) : coeffE (ex4System M₁ M₂ hM₁ hM₂) ex4Alpha 1 0 p =
      M₂ * ex1Phi p * (-(p.1.2 0 / p.1.1 0) * (p.1.2 0 / p.1.2 1) * ex1Phi p) := by
  rw [ex1_coeffE_formula M₁ M₂ hM₁ hM₂ hq₃ hv₁ 1 0]; simp [ex1Phi_apply]; field_simp
/-- Entry `(1, 1)` of `coeffE` for the nonholonomic pendulum. -/
theorem ex1_coeffE_11 {p : PhaseTime (3 + 1) 3} (hq₀ : p.1.1 0 ≠ 0) (hq₃ : p.1.1 3 ≠ 0)
    (hv₁ : p.1.2 1 ≠ 0) : coeffE (ex4System M₁ M₂ hM₁ hM₂) ex4Alpha 1 1 p =
      M₂ * ex1Phi p * (-(p.1.2 0 / p.1.1 0) * ex1Phi p) := by
  rw [ex1_coeffE_formula M₁ M₂ hM₁ hM₂ hq₃ hv₁ 1 1]; simp [ex1Phi_apply]; field_simp
/-- Entry `(1, 2)` of `coeffE` for the nonholonomic pendulum. -/
theorem ex1_coeffE_12 {p : PhaseTime (3 + 1) 3} (hq₀ : p.1.1 0 ≠ 0) (hq₃ : p.1.1 3 ≠ 0)
    (hv₁ : p.1.2 1 ≠ 0) : coeffE (ex4System M₁ M₂ hM₁ hM₂) ex4Alpha 1 2 p =
      M₂ * ex1Phi p * (p.1.2 0 / p.1.1 0 * ex1Phi p) := by
  rw [ex1_coeffE_formula M₁ M₂ hM₁ hM₂ hq₃ hv₁ 1 2]; simp [ex1Phi_apply]; field_simp
/-- Entry `(2, 0)` of `coeffE` for the nonholonomic pendulum. -/
theorem ex1_coeffE_20 {p : PhaseTime (3 + 1) 3} (hq₀ : p.1.1 0 ≠ 0) (hq₃ : p.1.1 3 ≠ 0)
    (hv₁ : p.1.2 1 ≠ 0) : coeffE (ex4System M₁ M₂ hM₁ hM₂) ex4Alpha 2 0 p =
      M₂ * ex1Phi p * (p.1.2 0 / p.1.1 0 * ex1Psi p) := by
  rw [ex1_coeffE_formula M₁ M₂ hM₁ hM₂ hq₃ hv₁ 2 0]; simp [ex1Phi_apply]; field_simp
/-- Entry `(2, 1)` of `coeffE` for the nonholonomic pendulum. -/
theorem ex1_coeffE_21 {p : PhaseTime (3 + 1) 3} (hq₀ : p.1.1 0 ≠ 0) (hq₃ : p.1.1 3 ≠ 0)
    (hv₁ : p.1.2 1 ≠ 0) : coeffE (ex4System M₁ M₂ hM₁ hM₂) ex4Alpha 2 1 p =
      M₂ * ex1Phi p * (p.1.2 1 / p.1.1 0 * ex1Psi p) := by
  rw [ex1_coeffE_formula M₁ M₂ hM₁ hM₂ hq₃ hv₁ 2 1]; simp [ex1Phi_apply]; field_simp
/-- Entry `(2, 2)` of `coeffE` for the nonholonomic pendulum. -/
theorem ex1_coeffE_22 {p : PhaseTime (3 + 1) 3} (hq₀ : p.1.1 0 ≠ 0) (hq₃ : p.1.1 3 ≠ 0)
    (hv₁ : p.1.2 1 ≠ 0) : coeffE (ex4System M₁ M₂ hM₁ hM₂) ex4Alpha 2 2 p =
      M₂ * ex1Phi p * (-(p.1.2 1 / p.1.1 0) * ex1Psi p) := by
  rw [ex1_coeffE_formula M₁ M₂ hM₁ hM₂ hq₃ hv₁ 2 2]; simp [ex1Phi_apply]; field_simp
end Ex1Coeffs


end

end Papers.arxiv_2107_04595
