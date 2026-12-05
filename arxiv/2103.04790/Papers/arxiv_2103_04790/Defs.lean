module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yining Gu, Yanjun Wang, "Distributionally
   Robust Joint Chance-Constrained Programming with Wasserstein Metric", arXiv:2103.04790,
   https://arxiv.org/abs/2103.04790. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ChanceConstrained.Basic
public import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm
public import PaperLib.Optimization.WassersteinDRO.DualNorm
public import PaperLib.Probability.Decision.RiskMeasure

/-!
# Core Definitions for Distributionally Robust Joint Chance-Constrained Programming

Canonical shared-carrier definitions for the distributionally robust joint chance-constrained
programming (DRCCP) models of Yining Gu and Yanjun Wang, *Distributionally Robust Joint
Chance-Constrained Programming with Wasserstein Metric* (`arXiv:2103.04790`):

- The empirical 1-Wasserstein ambiguity ball `wassersteinBall` with an arbitrary norm on
  `ℝ^m` represented by a normed space `E` with linear equivalence `e : E ≃ₗ[ℝ] (Fin m → ℝ)`,
  built on `ChanceConstrained.empiricalWassersteinBall` and `Optimization.coordDotFunctional`.
- The distributionally robust joint chance-constrained feasible set `Z_D` via
  `ChanceConstrained.IsDRJCCFeasible`.
- The extended-real support-regularized conjugate functional `G_f`, the active constraint index
  set `activeIdx`, and the exact reformulation feasible set `Z_D_exact` (eqs. (8a)–(8d)).
- The Rockafellar–Uryasev CVaR objective `cvarObj`, `cvarValue`, the scaled single-constraint
  worst-case CVaR feasible sets `Z_C_alpha` and `Z_C`, and the disjunctive components `Z_C1`
  (eq. (13)) and `Z_C2` (eqs. (14a)–(14d)).
- The convex outer approximation `Z_C2_tilde` (eqs. (24a)–(24c)) and the McCormick mixed-integer
  convex lifting `Z_C2_hat` (eqs. (28a)–(28e)) for bi-affine constraints.

## Main declarations

- `Papers.«arxiv-2103.04790».dualNorm`
- `Papers.«arxiv-2103.04790».wassersteinBall`
- `Papers.«arxiv-2103.04790».Z_D`
- `Papers.«arxiv-2103.04790».G_f`
- `Papers.«arxiv-2103.04790».activeIdx`
- `Papers.«arxiv-2103.04790».IsZDExactFeasible`, `Papers.«arxiv-2103.04790».Z_D_exact`
- `Papers.«arxiv-2103.04790».cvarObj`, `Papers.«arxiv-2103.04790».cvarValue`
- `Papers.«arxiv-2103.04790».scaledLoss`
- `Papers.«arxiv-2103.04790».Z_C_alpha`, `Papers.«arxiv-2103.04790».Z_C`
- `Papers.«arxiv-2103.04790».Z_C1`
- `Papers.«arxiv-2103.04790».IsZC2Feasible`, `Papers.«arxiv-2103.04790».Z_C2`
- `Papers.«arxiv-2103.04790».IsZC2TildeFeasible`, `Papers.«arxiv-2103.04790».Z_C2_tilde`
- `Papers.«arxiv-2103.04790».affineConstraint`, `Papers.«arxiv-2103.04790».f_hat`,
  `Papers.«arxiv-2103.04790».G_f_hat`, `Papers.«arxiv-2103.04790».IsZC2HatFeasible`,
  `Papers.«arxiv-2103.04790».Z_C2_hat`

## Source correspondence

Anchored to `Manuscript.tex` (`arXiv:2103.04790`):
- Section 1.1 (eqs. (1)–(5), lines 57–93): `dualNorm`, `wassersteinBall`, `Z_D`.
- Section 2 (Theorem 1 `\label{8}`, eqs. (8a)–(8d), lines 148–168): `G_f`, `activeIdx`,
  `IsZDExactFeasible`, `Z_D_exact`.
- Section 3 (eqs. (12)–(14), lines 210–264): `cvarObj`, `cvarValue`, `scaledLoss`,
  `Z_C_alpha`, `Z_C`, `Z_C1`, `IsZC2Feasible`, `Z_C2`.
- Section 3 (Theorem 2 `\label{10077}`, eqs. (24a)–(24c), lines 382–398):
  `IsZC2TildeFeasible`, `Z_C2_tilde`.
- Section 3 (Theorem 3 `\label{11}`, eqs. (28a)–(28e), lines 524–547): `affineConstraint`,
  `f_hat`, `G_f_hat`, `IsZC2HatFeasible`, `Z_C2_hat`.

## Formalization notes

None in the core definitions of this file; statement discrepancies in Lemma 3, Corollary 2, and
Examples 1–2 are documented in `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_04790

open MeasureTheory Set
open scoped ENNReal Matrix

/-! ### Dual norm and empirical 1-Wasserstein ambiguity ball -/

section DualNormAndBall

variable {m N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Dual norm `‖z‖_* = sup_{‖ξ‖ ≤ 1} zᵀ ξ` on `Fin m → ℝ` induced by an arbitrary norm on
`E ≃ₗ[ℝ] (Fin m → ℝ)`, realized via the operator norm of `Optimization.coordDotFunctional e z`. -/
def dualNorm (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (z : Fin m → ℝ) : ℝ :=
  ‖Optimization.coordDotFunctional e z‖

theorem dualNorm_def (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (z : Fin m → ℝ) :
    dualNorm e z = ‖Optimization.coordDotFunctional e z‖ := by
  unfold dualNorm; rfl

@[simp]
theorem dualNorm_zero (e : E ≃ₗ[ℝ] (Fin m → ℝ)) : dualNorm e 0 = 0 := by
  have h0 : Optimization.coordDotFunctional e 0 = 0 := by
    ext v
    simp [Optimization.coordDotFunctional_apply]
  simp [dualNorm_def, h0]

@[simp]
theorem dualNorm_neg (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (z : Fin m → ℝ) :
    dualNorm e (-z) = dualNorm e z := by
  rw [dualNorm_def, dualNorm_def, Optimization.coordDotFunctional_neg_eq, norm_neg]

/-- Nonnegativity of `dualNorm`. -/
theorem dualNorm_nonneg (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (z : Fin m → ℝ) : 0 ≤ dualNorm e z :=
  norm_nonneg _

/-- Positive homogeneity of `dualNorm`. -/
theorem dualNorm_smul (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (c : ℝ) (z : Fin m → ℝ) :
    dualNorm e (c • z) = |c| * dualNorm e z := by
  have hsmul : Optimization.coordDotFunctional e (c • z) =
      c • Optimization.coordDotFunctional e z := by
    ext v
    simp [Optimization.coordDotFunctional_apply, smul_dotProduct, smul_eq_mul]
  rw [dualNorm_def, hsmul, norm_smul, Real.norm_eq_abs, dualNorm_def]

/-- Triangle inequality for `dualNorm`. -/
theorem dualNorm_add_le (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (z₁ z₂ : Fin m → ℝ) :
    dualNorm e (z₁ + z₂) ≤ dualNorm e z₁ + dualNorm e z₂ := by
  have hadd : Optimization.coordDotFunctional e (z₁ + z₂) =
      Optimization.coordDotFunctional e z₁ + Optimization.coordDotFunctional e z₂ := by
    ext v
    simp [Optimization.coordDotFunctional_apply, add_dotProduct]
  rw [dualNorm_def, hadd]
  exact norm_add_le _ _

/-- Definiteness of `dualNorm`: `dualNorm e z = 0 ↔ z = 0`. -/
@[simp]
theorem dualNorm_eq_zero_iff (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (z : Fin m → ℝ) :
    dualNorm e z = 0 ↔ z = 0 := by
  rw [dualNorm_def, norm_eq_zero]
  constructor
  · intro h
    funext k
    have hk := congrArg (fun φ : StrongDual ℝ E ↦ φ (e.symm (Pi.single k 1))) h
    rw [Optimization.coordDotFunctional_apply, LinearEquiv.apply_symm_apply,
      dotProduct_single, mul_one] at hk
    simpa only [zero_apply, Pi.zero_apply] using hk
  · rintro rfl
    ext v
    simp [Optimization.coordDotFunctional_apply]

/-- Generalized Cauchy–Schwarz / dual-norm inequality `|z ⬝ᵥ e v| ≤ dualNorm e z * ‖v‖`. -/
theorem abs_dotProduct_le_dualNorm_mul (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (z : Fin m → ℝ) (v : E) :
    |z ⬝ᵥ e v| ≤ dualNorm e z * ‖v‖ := by
  have h := (Optimization.coordDotFunctional e z).le_opNorm v
  simpa [Optimization.coordDotFunctional_apply, dualNorm_def, Real.norm_eq_abs] using h

/-- Coordinate form of the dual-norm inequality:
`z ⬝ᵥ (ξ - ζ) ≤ dualNorm e z * ‖e.symm ξ - e.symm ζ‖`. -/
theorem dotProduct_sub_le_dualNorm_mul (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (z ξ ζ : Fin m → ℝ) :
    z ⬝ᵥ (ξ - ζ) ≤ dualNorm e z * ‖e.symm ξ - e.symm ζ‖ := by
  have h := (le_abs_self _).trans
    (abs_dotProduct_le_dualNorm_mul e z (e.symm ξ - e.symm ζ))
  simpa [map_sub] using h

/-- Empirical 1-Wasserstein ambiguity ball `𝒫_W` of radius `δ` centered at the empirical
distribution of `ζ : Fin N → (Fin m → ℝ)` and supported on `Ξ ⊆ ℝ^m`, built on
`ChanceConstrained.empiricalWassersteinBall` via the norm equivalence `e : E ≃ₗ[ℝ] (Fin m → ℝ)`. -/
def wassersteinBall [MeasurableSpace E] (e : E ≃ₗ[ℝ] (Fin m → ℝ))
    (Ξ : Set (Fin m → ℝ)) (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ) : Set (Measure E) :=
  ChanceConstrained.empiricalWassersteinBall 1 (e.symm '' Ξ) (e.symm ∘ ζ) δ

theorem wassersteinBall_def [MeasurableSpace E] (e : E ≃ₗ[ℝ] (Fin m → ℝ))
    (Ξ : Set (Fin m → ℝ)) (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ) :
    wassersteinBall e Ξ ζ δ =
      ChanceConstrained.empiricalWassersteinBall 1 (e.symm '' Ξ) (e.symm ∘ ζ) δ := by
  unfold wassersteinBall; rfl

@[simp]
theorem mem_wassersteinBall_iff [MeasurableSpace E] {e : E ≃ₗ[ℝ] (Fin m → ℝ)}
    {Ξ : Set (Fin m → ℝ)} {ζ : Fin N → (Fin m → ℝ)} {δ : ℝ} {P : Measure E} :
    P ∈ wassersteinBall e Ξ ζ δ ↔
      IsProbabilityMeasure P ∧ P (e.symm '' Ξ)ᶜ = 0 ∧
        TauCeti.wassersteinEDist 1 P
          (TauCeti.Probability.empiricalFiniteMeasure (e.symm ∘ ζ) : Measure E) ≤
          ENNReal.ofReal δ := by
  rw [wassersteinBall_def, ChanceConstrained.mem_empiricalWassersteinBall_iff]

end DualNormAndBall

/-! ### Exact DRCCP feasible region and support-regularized conjugate functional -/

section ExactDefs

variable {n m T N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Distributionally robust joint chance-constrained feasible set `Z_D` (eq. (2)):
`inf_{P ∈ 𝒫_W} P {ξ | ∀ t, f_t(x, ξ) ≥ 0} ≥ 1 - ε`, built directly on
`ChanceConstrained.IsDRJCCFeasible`. -/
def Z_D [MeasurableSpace E] (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (Ξ : Set (Fin m → ℝ))
    (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (ε : ℝ) : Set (Fin n → ℝ) :=
  {x | ChanceConstrained.IsDRJCCFeasible (wassersteinBall e Ξ ζ δ)
    (fun t x v ↦ -f t x (e v)) ε x}

theorem Z_D_def [MeasurableSpace E] (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (Ξ : Set (Fin m → ℝ))
    (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (ε : ℝ) :
    Z_D e Ξ ζ δ f ε =
      {x | ChanceConstrained.IsDRJCCFeasible (wassersteinBall e Ξ ζ δ)
        (fun t x v ↦ -f t x (e v)) ε x} := by
  unfold Z_D; rfl

@[simp]
theorem mem_Z_D_iff [MeasurableSpace E] {e : E ≃ₗ[ℝ] (Fin m → ℝ)} {Ξ : Set (Fin m → ℝ)}
    {ζ : Fin N → (Fin m → ℝ)} {δ : ℝ} {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {ε : ℝ} {x : Fin n → ℝ} :
    x ∈ Z_D e Ξ ζ δ f ε ↔
      ∀ P ∈ wassersteinBall e Ξ ζ δ, 1 - ε ≤ P.real {v : E | ∀ t : Fin T, 0 ≤ f t x (e v)} := by
  simp only [Z_D_def, Set.mem_ofPred_eq, ChanceConstrained.isDRJCCFeasible_iff,
    ChanceConstrained.isMeasureJCCFeasible_iff, ChanceConstrained.jointSatisfiedEvent_def,
    ChanceConstrained.jointSatisfied_iff, neg_nonpos]

/-- Extended-real support-regularized conjugate functional
`G_{f_t}(z, η, x) = sup_{ξ ∈ Ξ} (zᵀ ξ - η f_t(x, ξ))` valued in `EReal` so unbounded suprema
faithfully take value `⊤`. -/
def G_f (Ξ : Set (Fin m → ℝ)) (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (t : Fin T) (z : Fin m → ℝ) (η : ℝ) (x : Fin n → ℝ) : EReal :=
  ⨆ ξ ∈ Ξ, (((z ⬝ᵥ ξ - η * f t x ξ : ℝ) : EReal))

theorem G_f_def (Ξ : Set (Fin m → ℝ)) (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (t : Fin T) (z : Fin m → ℝ) (η : ℝ) (x : Fin n → ℝ) :
    G_f Ξ f t z η x = ⨆ ξ ∈ Ξ, (((z ⬝ᵥ ξ - η * f t x ξ : ℝ) : EReal)) := by
  unfold G_f; rfl

/-- Characterization of upper bounds on `G_f` in `EReal`. -/
theorem G_f_le_iff {Ξ : Set (Fin m → ℝ)} {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {t : Fin T} {z : Fin m → ℝ} {η : ℝ} {x : Fin n → ℝ} {r : EReal} :
    G_f Ξ f t z η x ≤ r ↔ ∀ ξ ∈ Ξ, (((z ⬝ᵥ ξ - η * f t x ξ : ℝ) : EReal)) ≤ r := by
  simp only [G_f_def, iSup_le_iff]

/-- Characterization of real upper bounds on `G_f`. -/
@[simp]
theorem G_f_le_coe_iff {Ξ : Set (Fin m → ℝ)} {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {t : Fin T} {z : Fin m → ℝ} {η : ℝ} {x : Fin n → ℝ} {r : ℝ} :
    G_f Ξ f t z η x ≤ (r : EReal) ↔ ∀ ξ ∈ Ξ, z ⬝ᵥ ξ - η * f t x ξ ≤ r := by
  simp only [G_f_le_iff, EReal.coe_le_coe_iff]

/-- Characterization of `G_f Ξ f t z η x + (c : EReal) ≤ 0` as a pointwise real inequality
over `Ξ`. -/
@[simp]
theorem G_f_add_coe_le_zero_iff {Ξ : Set (Fin m → ℝ)}
    {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {t : Fin T} {z : Fin m → ℝ} {η : ℝ} {x : Fin n → ℝ} {c : ℝ} :
    G_f Ξ f t z η x + (c : EReal) ≤ 0 ↔ ∀ ξ ∈ Ξ, z ⬝ᵥ ξ - η * f t x ξ + c ≤ 0 := by
  constructor
  · intro h ξ hξ
    have hle : (((z ⬝ᵥ ξ - η * f t x ξ : ℝ) : EReal)) ≤ G_f Ξ f t z η x := by
      rw [G_f_def]
      exact le_iSup₂ (f := fun ξ (_ : ξ ∈ Ξ) ↦ (((z ⬝ᵥ ξ - η * f t x ξ : ℝ) : EReal))) ξ hξ
    have hsum : (((z ⬝ᵥ ξ - η * f t x ξ + c : ℝ) : EReal)) ≤ 0 := by
      rw [EReal.coe_add]
      exact (add_le_add_left hle (c : EReal)).trans h
    exact_mod_cast hsum
  · intro h
    have hle : G_f Ξ f t z η x ≤ ((-c : ℝ) : EReal) :=
      G_f_le_coe_iff.mpr fun ξ hξ ↦ by linarith [h ξ hξ]
    calc
      G_f Ξ f t z η x + (c : EReal) ≤ ((-c : ℝ) : EReal) + (c : EReal) :=
        add_le_add_left hle (c : EReal)
      _ = 0 := by
        rw [← EReal.coe_add]
        simp

private lemma ereal_coe_pos_mul_le_mul_left {a : ℝ} (ha : 0 < a) {x y : EReal} (hxy : x ≤ y) :
    (a : EReal) * x ≤ (a : EReal) * y := by
  induction x using EReal.rec with
  | bot =>
    rw [EReal.mul_bot_of_pos (by exact_mod_cast ha)]
    exact bot_le
  | coe rx =>
    induction y using EReal.rec with
    | bot => exact absurd hxy (not_le_of_gt (EReal.bot_lt_coe rx))
    | coe ry =>
      rw [← EReal.coe_mul, ← EReal.coe_mul]
      exact_mod_cast mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hxy) ha.le
    | top =>
      rw [EReal.mul_top_of_pos (by exact_mod_cast ha)]
      exact le_top
  | top =>
    have hy : y = ⊤ := top_unique hxy
    rw [hy]

/-- Positive scaling identity `G_f Ξ f t (a • z) (a * η) x = a * G_f Ξ f t z η x` for `0 < a`. -/
theorem G_f_smul_pos {Ξ : Set (Fin m → ℝ)}
    (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (t : Fin T) (z : Fin m → ℝ) (η : ℝ) (x : Fin n → ℝ) {a : ℝ} (ha : 0 < a) :
    G_f Ξ f t (a • z) (a * η) x = (a : EReal) * G_f Ξ f t z η x := by
  apply le_antisymm
  · rw [G_f_le_iff]
    intro ξ hξ
    have hle : (((z ⬝ᵥ ξ - η * f t x ξ : ℝ) : EReal)) ≤ G_f Ξ f t z η x := by
      rw [G_f_def]
      exact le_iSup₂ (f := fun ξ (_ : ξ ∈ Ξ) ↦ (((z ⬝ᵥ ξ - η * f t x ξ : ℝ) : EReal))) ξ hξ
    have heq : (a • z) ⬝ᵥ ξ - (a * η) * f t x ξ = a * (z ⬝ᵥ ξ - η * f t x ξ) := by
      rw [smul_dotProduct, smul_eq_mul]
      ring
    rw [heq, EReal.coe_mul]
    exact ereal_coe_pos_mul_le_mul_left ha hle
  · have hle_inv : G_f Ξ f t z η x ≤ ((a⁻¹ : ℝ) : EReal) * G_f Ξ f t (a • z) (a * η) x := by
      rw [G_f_le_iff]
      intro ξ hξ
      have hξ_le : ((((a • z) ⬝ᵥ ξ - (a * η) * f t x ξ : ℝ) : EReal)) ≤
          G_f Ξ f t (a • z) (a * η) x := by
        rw [G_f_def]
        exact le_iSup₂ (f := fun ξ (_ : ξ ∈ Ξ) ↦
          ((((a • z) ⬝ᵥ ξ - (a * η) * f t x ξ : ℝ) : EReal))) ξ hξ
      have hmul := ereal_coe_pos_mul_le_mul_left (inv_pos.mpr ha) hξ_le
      rw [← EReal.coe_mul] at hmul
      have hsimp : a⁻¹ * ((a • z) ⬝ᵥ ξ - (a * η) * f t x ξ) =
          z ⬝ᵥ ξ - η * f t x ξ := by
        rw [smul_dotProduct, smul_eq_mul]
        field_simp [ha.ne']
      rwa [hsimp] at hmul
    have hmul2 := ereal_coe_pos_mul_le_mul_left ha hle_inv
    calc
      (a : EReal) * G_f Ξ f t z η x
          ≤ (a : EReal) * (((a⁻¹ : ℝ) : EReal) * G_f Ξ f t (a • z) (a * η) x) := hmul2
      _ = ((a : EReal) * ((a⁻¹ : ℝ) : EReal)) * G_f Ξ f t (a • z) (a * η) x := by
        rw [mul_assoc]
      _ = G_f Ξ f t (a • z) (a * η) x := by
        rw [← EReal.coe_mul, mul_inv_cancel₀ ha.ne', EReal.coe_one, one_mul]

/-- The set `T(x) = {t ∈ [T] | ∃ ξ ∈ Ξ, f_t(x, ξ) < 0}` of uncertain constraints that can be
strictly violated on `Ξ`. -/
def activeIdx (Ξ : Set (Fin m → ℝ)) (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) : Set (Fin T) :=
  {t | ∃ ξ ∈ Ξ, f t x ξ < 0}

theorem activeIdx_def (Ξ : Set (Fin m → ℝ)) (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    activeIdx Ξ f x = {t | ∃ ξ ∈ Ξ, f t x ξ < 0} := by
  unfold activeIdx; rfl

@[simp]
theorem mem_activeIdx_iff {Ξ : Set (Fin m → ℝ)} {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {x : Fin n → ℝ} {t : Fin T} :
    t ∈ activeIdx Ξ f x ↔ ∃ ξ ∈ Ξ, f t x ξ < 0 := by
  rw [activeIdx_def, Set.mem_ofPred_eq]

/-- Feasibility predicate for the exact reformulation constraint system (8a)–(8d). -/
def IsZDExactFeasible (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (Ξ : Set (Fin m → ℝ))
    (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (ε : ℝ) (x : Fin n → ℝ)
    (lam : ℝ) (s : Fin N → ℝ) (z : Fin N → Fin T → Fin m → ℝ)
    (η : Fin N → Fin T → ℝ) : Prop :=
  lam * δ + (N : ℝ)⁻¹ * ∑ i : Fin N, s i ≤ ε ∧
  (∀ i : Fin N, ∀ t ∈ activeIdx Ξ f x,
    G_f Ξ f t (z i t) (η i t) x + ((1 - z i t ⬝ᵥ ζ i - s i : ℝ) : EReal) ≤ 0) ∧
  (∀ i : Fin N, ∀ t ∈ activeIdx Ξ f x, dualNorm e (z i t) - lam ≤ 0) ∧
  0 ≤ lam ∧ (∀ i : Fin N, ∀ t ∈ activeIdx Ξ f x, 0 ≤ η i t) ∧ (∀ i : Fin N, 0 ≤ s i)

theorem isZDExactFeasible_def (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (Ξ : Set (Fin m → ℝ))
    (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (ε : ℝ) (x : Fin n → ℝ)
    (lam : ℝ) (s : Fin N → ℝ) (z : Fin N → Fin T → Fin m → ℝ)
    (η : Fin N → Fin T → ℝ) :
    IsZDExactFeasible e Ξ ζ δ f ε x lam s z η ↔
      lam * δ + (N : ℝ)⁻¹ * ∑ i : Fin N, s i ≤ ε ∧
      (∀ i : Fin N, ∀ t ∈ activeIdx Ξ f x,
        G_f Ξ f t (z i t) (η i t) x + ((1 - z i t ⬝ᵥ ζ i - s i : ℝ) : EReal) ≤ 0) ∧
      (∀ i : Fin N, ∀ t ∈ activeIdx Ξ f x, dualNorm e (z i t) - lam ≤ 0) ∧
      0 ≤ lam ∧ (∀ i : Fin N, ∀ t ∈ activeIdx Ξ f x, 0 ≤ η i t) ∧ (∀ i : Fin N, 0 ≤ s i) := by
  unfold IsZDExactFeasible; exact Iff.rfl

@[simp]
theorem isZDExactFeasible_iff {e : E ≃ₗ[ℝ] (Fin m → ℝ)} {Ξ : Set (Fin m → ℝ)}
    {ζ : Fin N → (Fin m → ℝ)} {δ : ℝ} {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {ε : ℝ} {x : Fin n → ℝ} {lam : ℝ} {s : Fin N → ℝ} {z : Fin N → Fin T → Fin m → ℝ}
    {η : Fin N → Fin T → ℝ} :
    IsZDExactFeasible e Ξ ζ δ f ε x lam s z η ↔
      lam * δ + (N : ℝ)⁻¹ * ∑ i : Fin N, s i ≤ ε ∧
      (∀ i : Fin N, ∀ t ∈ activeIdx Ξ f x,
        G_f Ξ f t (z i t) (η i t) x + ((1 - z i t ⬝ᵥ ζ i - s i : ℝ) : EReal) ≤ 0) ∧
      (∀ i : Fin N, ∀ t ∈ activeIdx Ξ f x, dualNorm e (z i t) - lam ≤ 0) ∧
      0 ≤ lam ∧ (∀ i : Fin N, ∀ t ∈ activeIdx Ξ f x, 0 ≤ η i t) ∧ (∀ i : Fin N, 0 ≤ s i) :=
  isZDExactFeasible_def ..

/-- Feasible set defined by the exact reformulation system (8a)–(8d). -/
def Z_D_exact (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (Ξ : Set (Fin m → ℝ))
    (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (ε : ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ lam s z η, IsZDExactFeasible e Ξ ζ δ f ε x lam s z η}

theorem Z_D_exact_def (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (Ξ : Set (Fin m → ℝ))
    (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (ε : ℝ) :
    Z_D_exact e Ξ ζ δ f ε = {x | ∃ lam s z η, IsZDExactFeasible e Ξ ζ δ f ε x lam s z η} := by
  unfold Z_D_exact; rfl

@[simp]
theorem mem_Z_D_exact_iff {e : E ≃ₗ[ℝ] (Fin m → ℝ)} {Ξ : Set (Fin m → ℝ)}
    {ζ : Fin N → (Fin m → ℝ)} {δ : ℝ} {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {ε : ℝ} {x : Fin n → ℝ} :
    x ∈ Z_D_exact e Ξ ζ δ f ε ↔ ∃ lam s z η, IsZDExactFeasible e Ξ ζ δ f ε x lam s z η := by
  rw [Z_D_exact_def, Set.mem_ofPred_eq]

end ExactDefs

/-! ### Worst-case CVaR approximation, disjunctive reformulation, and convex relaxations -/

section CVaRDefs

variable {n m T N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rockafellar–Uryasev CVaR objective `β + ε⁻¹ E_P[(L - β)_+]` at risk level `ε ∈ (0, 1)`. -/
def cvarObj {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε : ℝ)
    (L : Ω → ℝ) (β : ℝ) : ℝ :=
  β + ε⁻¹ * ∫ ω, max (L ω - β) 0 ∂P

theorem cvarObj_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε : ℝ)
    (L : Ω → ℝ) (β : ℝ) :
    cvarObj P ε L β = β + ε⁻¹ * ∫ ω, max (L ω - β) 0 ∂P := by
  unfold cvarObj; rfl

@[simp]
theorem cvarObj_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε : ℝ)
    (L : Ω → ℝ) (β : ℝ) :
    cvarObj P ε L β = β + ε⁻¹ * ∫ ω, max (L ω - β) 0 ∂P :=
  cvarObj_def ..

/-- Bridge connecting `cvarObj` to the canonical `ProbabilityTheory.rockafellarUryasevObj`
at confidence level `1 - ε`. -/
theorem cvarObj_eq_rockafellarUryasevObj {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ε : ℝ) {L : Ω → ℝ} (hL : AEMeasurable L P) (β : ℝ) :
    cvarObj P ε L β = ProbabilityTheory.rockafellarUryasevObj (P.map L) (1 - ε) β := by
  rw [cvarObj_apply, ProbabilityTheory.rockafellarUryasevObj_apply, sub_sub_cancel]
  have hcont : Continuous (fun y : ℝ ↦ max (y - β) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  rw [integral_map hL hcont.aestronglyMeasurable]

/-- Conditional value-at-risk `CVaR_{1 - ε}(L) = inf_{β ∈ ℝ} (β + ε⁻¹ E_P[(L - β)_+])`. -/
def cvarValue {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε : ℝ) (L : Ω → ℝ) : ℝ :=
  sInf (Set.range (cvarObj P ε L))

theorem cvarValue_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε : ℝ) (L : Ω → ℝ) :
    cvarValue P ε L = sInf (Set.range (cvarObj P ε L)) := by
  unfold cvarValue; rfl

/-- Bridge connecting `cvarValue` to `ProbabilityTheory.rvExpectedShortfall` when `L` is
integrable under a probability measure `P` and `ε ∈ (0, 1)`. -/
theorem cvarValue_eq_rvExpectedShortfall {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {L : Ω → ℝ} (hL : Integrable L P) :
    cvarValue P ε L = ProbabilityTheory.rvExpectedShortfall P (1 - ε) L := by
  have hmap_prob : IsProbabilityMeasure (P.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  have hmap_int : Integrable id (P.map L) :=
    (integrable_map_measure aestronglyMeasurable_id hL.aemeasurable).mpr hL
  have hrange : Set.range (cvarObj P ε L) =
      Set.range (ProbabilityTheory.rockafellarUryasevObj (P.map L) (1 - ε)) := by
    ext y
    simp only [Set.mem_range, cvarObj_eq_rockafellarUryasevObj P ε hL.aemeasurable]
  rw [cvarValue_def, hrange, ProbabilityTheory.rvExpectedShortfall_apply]
  exact (ProbabilityTheory.isLeast_range_rockafellarUryasevObj hmap_int
    ⟨by linarith, by linarith⟩).csInf_eq

/-- Scaled pointwise maximum loss `max_{t ∈ [T]} (α_t (-f_t(x, ξ)))` from eq. (12). -/
def scaledLoss [NeZero T] (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (α : Fin T → ℝ) (x : Fin n → ℝ) (ξ : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun t : Fin T ↦ α t * (-f t x ξ))

theorem scaledLoss_def [NeZero T] (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (α : Fin T → ℝ) (x : Fin n → ℝ) (ξ : Fin m → ℝ) :
    scaledLoss f α x ξ =
      Finset.univ.sup' Finset.univ_nonempty (fun t : Fin T ↦ α t * (-f t x ξ)) := by
  unfold scaledLoss; rfl

@[simp]
theorem scaledLoss_le_iff [NeZero T] {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {α : Fin T → ℝ} {x : Fin n → ℝ} {ξ : Fin m → ℝ} {r : ℝ} :
    scaledLoss f α x ξ ≤ r ↔ ∀ t : Fin T, α t * (-f t x ξ) ≤ r := by
  simp [scaledLoss_def]

/-- Fixed-scaling worst-case CVaR feasible set `Z_C(α)` (Section 3, eq. after (12)). -/
def Z_C_alpha [NeZero T] [MeasurableSpace E] (e : E ≃ₗ[ℝ] (Fin m → ℝ))
    (Ξ : Set (Fin m → ℝ)) (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (ε : ℝ) (α : Fin T → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ P ∈ wassersteinBall e Ξ ζ δ,
    cvarValue P ε (fun v ↦ scaledLoss f α x (e v)) ≤ 0}

theorem Z_C_alpha_def [NeZero T] [MeasurableSpace E] (e : E ≃ₗ[ℝ] (Fin m → ℝ))
    (Ξ : Set (Fin m → ℝ)) (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (ε : ℝ) (α : Fin T → ℝ) :
    Z_C_alpha e Ξ ζ δ f ε α =
      {x | ∀ P ∈ wassersteinBall e Ξ ζ δ,
        cvarValue P ε (fun v ↦ scaledLoss f α x (e v)) ≤ 0} := by
  unfold Z_C_alpha; rfl

@[simp]
theorem mem_Z_C_alpha_iff [NeZero T] [MeasurableSpace E] {e : E ≃ₗ[ℝ] (Fin m → ℝ)}
    {Ξ : Set (Fin m → ℝ)} {ζ : Fin N → (Fin m → ℝ)} {δ : ℝ}
    {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {ε : ℝ} {α : Fin T → ℝ} {x : Fin n → ℝ} :
    x ∈ Z_C_alpha e Ξ ζ δ f ε α ↔
      ∀ P ∈ wassersteinBall e Ξ ζ δ, cvarValue P ε (fun v ↦ scaledLoss f α x (e v)) ≤ 0 := by
  rw [Z_C_alpha_def, Set.mem_ofPred_eq]

/-- Union over positive scalings `Z_C = ⋃_{α ∈ ℝ_{++}^T} Z_C(α)`. -/
def Z_C [NeZero T] [MeasurableSpace E] (e : E ≃ₗ[ℝ] (Fin m → ℝ))
    (Ξ : Set (Fin m → ℝ)) (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (ε : ℝ) : Set (Fin n → ℝ) :=
  ⋃ (α : Fin T → ℝ) (_ : ∀ t : Fin T, 0 < α t), Z_C_alpha e Ξ ζ δ f ε α

theorem Z_C_def [NeZero T] [MeasurableSpace E] (e : E ≃ₗ[ℝ] (Fin m → ℝ))
    (Ξ : Set (Fin m → ℝ)) (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (ε : ℝ) :
    Z_C e Ξ ζ δ f ε =
      ⋃ (α : Fin T → ℝ) (_ : ∀ t : Fin T, 0 < α t), Z_C_alpha e Ξ ζ δ f ε α := by
  unfold Z_C; rfl

@[simp]
theorem mem_Z_C_iff [NeZero T] [MeasurableSpace E] {e : E ≃ₗ[ℝ] (Fin m → ℝ)}
    {Ξ : Set (Fin m → ℝ)} {ζ : Fin N → (Fin m → ℝ)} {δ : ℝ}
    {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {ε : ℝ} {x : Fin n → ℝ} :
    x ∈ Z_C e Ξ ζ δ f ε ↔
      ∃ α : Fin T → ℝ, (∀ t : Fin T, 0 < α t) ∧ x ∈ Z_C_alpha e Ξ ζ δ f ε α := by
  simp [Z_C_def]

/-- Robustly feasible component `Z_{C_1} = {x ∈ ℝ^n | ∀ ξ ∈ Ξ, ∀ t, f_t(x, ξ) ≥ 0}` (eq. (13)). -/
def Z_C1 (Ξ : Set (Fin m → ℝ)) (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) :
    Set (Fin n → ℝ) :=
  {x | ∀ ξ ∈ Ξ, ∀ t : Fin T, 0 ≤ f t x ξ}

theorem Z_C1_def (Ξ : Set (Fin m → ℝ)) (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) :
    Z_C1 Ξ f = {x | ∀ ξ ∈ Ξ, ∀ t : Fin T, 0 ≤ f t x ξ} := by
  unfold Z_C1; rfl

@[simp]
theorem mem_Z_C1_iff {Ξ : Set (Fin m → ℝ)} {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {x : Fin n → ℝ} :
    x ∈ Z_C1 Ξ f ↔ ∀ ξ ∈ Ξ, ∀ t : Fin T, 0 ≤ f t x ξ := by
  rw [Z_C1_def, Set.mem_ofPred_eq]

/-- Feasibility predicate for the biconvex constraint system (14a)–(14d) defining `Z_{C_2}`. -/
def IsZC2Feasible (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (Ξ : Set (Fin m → ℝ))
    (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (ε : ℝ) (x : Fin n → ℝ)
    (lam : ℝ) (s : Fin N → ℝ) (z : Fin N → Fin T → Fin m → ℝ) (α : Fin T → ℝ) : Prop :=
  lam * δ + (N : ℝ)⁻¹ * ∑ i : Fin N, s i ≤ ε ∧
  (∀ i : Fin N, ∀ t : Fin T,
    G_f Ξ f t (z i t) (α t) x + ((1 - z i t ⬝ᵥ ζ i - s i : ℝ) : EReal) ≤ 0) ∧
  (∀ i : Fin N, ∀ t : Fin T, dualNorm e (z i t) - lam ≤ 0) ∧
  0 ≤ lam ∧ (∀ t : Fin T, 0 ≤ α t) ∧ (∀ i : Fin N, 0 ≤ s i)

theorem isZC2Feasible_def (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (Ξ : Set (Fin m → ℝ))
    (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (ε : ℝ) (x : Fin n → ℝ)
    (lam : ℝ) (s : Fin N → ℝ) (z : Fin N → Fin T → Fin m → ℝ) (α : Fin T → ℝ) :
    IsZC2Feasible e Ξ ζ δ f ε x lam s z α ↔
      lam * δ + (N : ℝ)⁻¹ * ∑ i : Fin N, s i ≤ ε ∧
      (∀ i : Fin N, ∀ t : Fin T,
        G_f Ξ f t (z i t) (α t) x + ((1 - z i t ⬝ᵥ ζ i - s i : ℝ) : EReal) ≤ 0) ∧
      (∀ i : Fin N, ∀ t : Fin T, dualNorm e (z i t) - lam ≤ 0) ∧
      0 ≤ lam ∧ (∀ t : Fin T, 0 ≤ α t) ∧ (∀ i : Fin N, 0 ≤ s i) := by
  unfold IsZC2Feasible; exact Iff.rfl

@[simp]
theorem isZC2Feasible_iff {e : E ≃ₗ[ℝ] (Fin m → ℝ)} {Ξ : Set (Fin m → ℝ)}
    {ζ : Fin N → (Fin m → ℝ)} {δ : ℝ} {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {ε : ℝ} {x : Fin n → ℝ} {lam : ℝ} {s : Fin N → ℝ}
    {z : Fin N → Fin T → Fin m → ℝ} {α : Fin T → ℝ} :
    IsZC2Feasible e Ξ ζ δ f ε x lam s z α ↔
      lam * δ + (N : ℝ)⁻¹ * ∑ i : Fin N, s i ≤ ε ∧
      (∀ i : Fin N, ∀ t : Fin T,
        G_f Ξ f t (z i t) (α t) x + ((1 - z i t ⬝ᵥ ζ i - s i : ℝ) : EReal) ≤ 0) ∧
      (∀ i : Fin N, ∀ t : Fin T, dualNorm e (z i t) - lam ≤ 0) ∧
      0 ≤ lam ∧ (∀ t : Fin T, 0 ≤ α t) ∧ (∀ i : Fin N, 0 ≤ s i) :=
  isZC2Feasible_def ..

/-- Biconvex CVaR component `Z_{C_2}` defined by system (14a)–(14d). -/
def Z_C2 (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (Ξ : Set (Fin m → ℝ))
    (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (ε : ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ lam s z α, IsZC2Feasible e Ξ ζ δ f ε x lam s z α}

theorem Z_C2_def (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (Ξ : Set (Fin m → ℝ))
    (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (ε : ℝ) :
    Z_C2 e Ξ ζ δ f ε = {x | ∃ lam s z α, IsZC2Feasible e Ξ ζ δ f ε x lam s z α} := by
  unfold Z_C2; rfl

@[simp]
theorem mem_Z_C2_iff {e : E ≃ₗ[ℝ] (Fin m → ℝ)} {Ξ : Set (Fin m → ℝ)}
    {ζ : Fin N → (Fin m → ℝ)} {δ : ℝ} {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {ε : ℝ} {x : Fin n → ℝ} :
    x ∈ Z_C2 e Ξ ζ δ f ε ↔ ∃ lam s z α, IsZC2Feasible e Ξ ζ δ f ε x lam s z α := by
  rw [Z_C2_def, Set.mem_ofPred_eq]

/-- Feasibility predicate for the convex outer relaxation system (24a)–(24c) defining
`Z̃_{C_2}`. -/
def IsZC2TildeFeasible (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (Ξ : Set (Fin m → ℝ))
    (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (ε : ℝ) (x : Fin n → ℝ)
    (v : Fin N → Fin T → Fin m → ℝ) (q : Fin N → Fin T → ℝ) (α : Fin T → ℝ) : Prop :=
  (∀ i : Fin N, ∀ t : Fin T,
    dualNorm e (v i t) * δ + (N : ℝ)⁻¹ * ∑ j : Fin N, q j t ≤ ε * α t) ∧
  (∀ i : Fin N, ∀ t : Fin T,
    G_f Ξ f t (v i t) 1 x + ((α t - v i t ⬝ᵥ ζ i - q i t : ℝ) : EReal) ≤ 0) ∧
  (∀ t : Fin T, 0 < α t) ∧ (∀ i : Fin N, ∀ t : Fin T, 0 ≤ q i t)

theorem isZC2TildeFeasible_def (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (Ξ : Set (Fin m → ℝ))
    (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (ε : ℝ) (x : Fin n → ℝ)
    (v : Fin N → Fin T → Fin m → ℝ) (q : Fin N → Fin T → ℝ) (α : Fin T → ℝ) :
    IsZC2TildeFeasible e Ξ ζ δ f ε x v q α ↔
      (∀ i : Fin N, ∀ t : Fin T,
        dualNorm e (v i t) * δ + (N : ℝ)⁻¹ * ∑ j : Fin N, q j t ≤ ε * α t) ∧
      (∀ i : Fin N, ∀ t : Fin T,
        G_f Ξ f t (v i t) 1 x + ((α t - v i t ⬝ᵥ ζ i - q i t : ℝ) : EReal) ≤ 0) ∧
      (∀ t : Fin T, 0 < α t) ∧ (∀ i : Fin N, ∀ t : Fin T, 0 ≤ q i t) := by
  unfold IsZC2TildeFeasible; exact Iff.rfl

@[simp]
theorem isZC2TildeFeasible_iff {e : E ≃ₗ[ℝ] (Fin m → ℝ)} {Ξ : Set (Fin m → ℝ)}
    {ζ : Fin N → (Fin m → ℝ)} {δ : ℝ} {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {ε : ℝ} {x : Fin n → ℝ} {v : Fin N → Fin T → Fin m → ℝ}
    {q : Fin N → Fin T → ℝ} {α : Fin T → ℝ} :
    IsZC2TildeFeasible e Ξ ζ δ f ε x v q α ↔
      (∀ i : Fin N, ∀ t : Fin T,
        dualNorm e (v i t) * δ + (N : ℝ)⁻¹ * ∑ j : Fin N, q j t ≤ ε * α t) ∧
      (∀ i : Fin N, ∀ t : Fin T,
        G_f Ξ f t (v i t) 1 x + ((α t - v i t ⬝ᵥ ζ i - q i t : ℝ) : EReal) ≤ 0) ∧
      (∀ t : Fin T, 0 < α t) ∧ (∀ i : Fin N, ∀ t : Fin T, 0 ≤ q i t) :=
  isZC2TildeFeasible_def ..

/-- Convex outer relaxation `Z̃_{C_2}` defined by system (24a)–(24c). -/
def Z_C2_tilde (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (Ξ : Set (Fin m → ℝ))
    (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (ε : ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ v q α, IsZC2TildeFeasible e Ξ ζ δ f ε x v q α}

theorem Z_C2_tilde_def (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (Ξ : Set (Fin m → ℝ))
    (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (ε : ℝ) :
    Z_C2_tilde e Ξ ζ δ f ε = {x | ∃ v q α, IsZC2TildeFeasible e Ξ ζ δ f ε x v q α} := by
  unfold Z_C2_tilde; rfl

@[simp]
theorem mem_Z_C2_tilde_iff {e : E ≃ₗ[ℝ] (Fin m → ℝ)} {Ξ : Set (Fin m → ℝ)}
    {ζ : Fin N → (Fin m → ℝ)} {δ : ℝ} {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {ε : ℝ} {x : Fin n → ℝ} :
    x ∈ Z_C2_tilde e Ξ ζ δ f ε ↔ ∃ v q α, IsZC2TildeFeasible e Ξ ζ δ f ε x v q α := by
  rw [Z_C2_tilde_def, Set.mem_ofPred_eq]

end CVaRDefs

/-! ### Bi-affine constraints and McCormick mixed-integer convex lifting -/

section BinaryDefs

variable {n m T N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bi-affine uncertain constraint function
`f_t(x, ξ) = (A^t x + a^t)ᵀ ξ + (b^t)ᵀ x + h^t`. -/
def affineConstraint (A : Fin T → Matrix (Fin m) (Fin n) ℝ) (a : Fin T → Fin m → ℝ)
    (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ) (t : Fin T)
    (x : Fin n → ℝ) (ξ : Fin m → ℝ) : ℝ :=
  (A t *ᵥ x + a t) ⬝ᵥ ξ + b t ⬝ᵥ x + h t

theorem affineConstraint_def (A : Fin T → Matrix (Fin m) (Fin n) ℝ) (a : Fin T → Fin m → ℝ)
    (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ) (t : Fin T)
    (x : Fin n → ℝ) (ξ : Fin m → ℝ) :
    affineConstraint A a b h t x ξ = (A t *ᵥ x + a t) ⬝ᵥ ξ + b t ⬝ᵥ x + h t := by
  unfold affineConstraint; rfl

@[simp]
theorem affineConstraint_apply (A : Fin T → Matrix (Fin m) (Fin n) ℝ) (a : Fin T → Fin m → ℝ)
    (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ) (t : Fin T)
    (x : Fin n → ℝ) (ξ : Fin m → ℝ) :
    affineConstraint A a b h t x ξ = (A t *ᵥ x + a t) ⬝ᵥ ξ + b t ⬝ᵥ x + h t :=
  affineConstraint_def ..

/-- Homogenized lifted constraint
`f̂_t((α_t, y^t), ξ) = (A^t y^t + a^t α_t)ᵀ ξ + (b^t)ᵀ y^t + h^t α_t`. -/
def f_hat (A : Fin T → Matrix (Fin m) (Fin n) ℝ) (a : Fin T → Fin m → ℝ)
    (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ) (t : Fin T)
    (α : ℝ) (y : Fin n → ℝ) (ξ : Fin m → ℝ) : ℝ :=
  (A t *ᵥ y + α • a t) ⬝ᵥ ξ + b t ⬝ᵥ y + h t * α

theorem f_hat_def (A : Fin T → Matrix (Fin m) (Fin n) ℝ) (a : Fin T → Fin m → ℝ)
    (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ) (t : Fin T)
    (α : ℝ) (y : Fin n → ℝ) (ξ : Fin m → ℝ) :
    f_hat A a b h t α y ξ = (A t *ᵥ y + α • a t) ⬝ᵥ ξ + b t ⬝ᵥ y + h t * α := by
  unfold f_hat; rfl

@[simp]
theorem f_hat_apply (A : Fin T → Matrix (Fin m) (Fin n) ℝ) (a : Fin T → Fin m → ℝ)
    (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ) (t : Fin T)
    (α : ℝ) (y : Fin n → ℝ) (ξ : Fin m → ℝ) :
    f_hat A a b h t α y ξ = (A t *ᵥ y + α • a t) ⬝ᵥ ξ + b t ⬝ᵥ y + h t * α :=
  f_hat_def ..

/-- Homogeneity identity `f̂_t((α, α • x), ξ) = α * f_t(x, ξ)`. -/
theorem f_hat_smul_eq (A : Fin T → Matrix (Fin m) (Fin n) ℝ) (a : Fin T → Fin m → ℝ)
    (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ) (t : Fin T)
    (α : ℝ) (x : Fin n → ℝ) (ξ : Fin m → ℝ) :
    f_hat A a b h t α (α • x) ξ = α * affineConstraint A a b h t x ξ := by
  simp only [f_hat_apply, affineConstraint_apply, Matrix.mulVec_smul, ← smul_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- Support-regularized conjugate `G_{f̂_t}(z, 1, (α_t, y^t))` in `EReal` (eq. (28b)). -/
def G_f_hat (Ξ : Set (Fin m → ℝ)) (A : Fin T → Matrix (Fin m) (Fin n) ℝ)
    (a : Fin T → Fin m → ℝ) (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ)
    (t : Fin T) (z : Fin m → ℝ) (α : ℝ) (y : Fin n → ℝ) : EReal :=
  ⨆ ξ ∈ Ξ, (((z ⬝ᵥ ξ - f_hat A a b h t α y ξ : ℝ) : EReal))

theorem G_f_hat_def (Ξ : Set (Fin m → ℝ)) (A : Fin T → Matrix (Fin m) (Fin n) ℝ)
    (a : Fin T → Fin m → ℝ) (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ)
    (t : Fin T) (z : Fin m → ℝ) (α : ℝ) (y : Fin n → ℝ) :
    G_f_hat Ξ A a b h t z α y = ⨆ ξ ∈ Ξ, (((z ⬝ᵥ ξ - f_hat A a b h t α y ξ : ℝ) : EReal)) := by
  unfold G_f_hat; rfl

@[simp]
theorem G_f_hat_add_coe_le_zero_iff {Ξ : Set (Fin m → ℝ)}
    {A : Fin T → Matrix (Fin m) (Fin n) ℝ} {a : Fin T → Fin m → ℝ}
    {b : Fin T → Fin n → ℝ} {h : Fin T → ℝ} {t : Fin T} {z : Fin m → ℝ}
    {α : ℝ} {y : Fin n → ℝ} {c : ℝ} :
    G_f_hat Ξ A a b h t z α y + (c : EReal) ≤ 0 ↔
      ∀ ξ ∈ Ξ, z ⬝ᵥ ξ - f_hat A a b h t α y ξ + c ≤ 0 := by
  constructor
  · intro hle ξ hξ
    have h1 : (((z ⬝ᵥ ξ - f_hat A a b h t α y ξ : ℝ) : EReal)) ≤
        G_f_hat Ξ A a b h t z α y := by
      rw [G_f_hat_def]
      exact le_iSup₂ (f := fun ξ (_ : ξ ∈ Ξ) ↦
        (((z ⬝ᵥ ξ - f_hat A a b h t α y ξ : ℝ) : EReal))) ξ hξ
    have h2 : (((z ⬝ᵥ ξ - f_hat A a b h t α y ξ + c : ℝ) : EReal)) ≤ 0 := by
      rw [EReal.coe_add]
      exact (add_le_add_left h1 (c : EReal)).trans hle
    exact_mod_cast h2
  · intro hle
    have h1 : G_f_hat Ξ A a b h t z α y ≤ ((-c : ℝ) : EReal) := by
      rw [G_f_hat_def, iSup₂_le_iff]
      intro ξ hξ
      exact_mod_cast (by linarith [hle ξ hξ] : z ⬝ᵥ ξ - f_hat A a b h t α y ξ ≤ -c)
    calc
      G_f_hat Ξ A a b h t z α y + (c : EReal) ≤ ((-c : ℝ) : EReal) + (c : EReal) :=
        add_le_add_left h1 (c : EReal)
      _ = 0 := by
        rw [← EReal.coe_add]
        simp

/-- Feasibility predicate for the McCormick convex lifted system (28a)–(28e). -/
def IsZC2HatFeasible (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (Ξ : Set (Fin m → ℝ))
    (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (A : Fin T → Matrix (Fin m) (Fin n) ℝ) (a : Fin T → Fin m → ℝ)
    (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ) (M : Fin T → ℝ) (ε : ℝ) (x : Fin n → ℝ)
    (lam : ℝ) (s : Fin N → ℝ) (z : Fin N → Fin T → Fin m → ℝ)
    (α : Fin T → ℝ) (y : Fin T → Fin n → ℝ) : Prop :=
  lam * δ + (N : ℝ)⁻¹ * ∑ i : Fin N, s i ≤ ε ∧
  (∀ i : Fin N, ∀ t : Fin T,
    G_f_hat Ξ A a b h t (z i t) (α t) (y t) + ((1 - z i t ⬝ᵥ ζ i - s i : ℝ) : EReal) ≤ 0) ∧
  (∀ r : Fin n, ∀ t : Fin T,
    0 ≤ y t r ∧ y t r ≤ M t * x r ∧ α t - M t * (1 - x r) ≤ y t r ∧ y t r ≤ α t) ∧
  (∀ i : Fin N, ∀ t : Fin T, dualNorm e (z i t) - lam ≤ 0) ∧
  0 ≤ lam ∧ (∀ t : Fin T, 0 ≤ α t) ∧ (∀ i : Fin N, 0 ≤ s i)

theorem isZC2HatFeasible_def (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (Ξ : Set (Fin m → ℝ))
    (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (A : Fin T → Matrix (Fin m) (Fin n) ℝ) (a : Fin T → Fin m → ℝ)
    (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ) (M : Fin T → ℝ) (ε : ℝ) (x : Fin n → ℝ)
    (lam : ℝ) (s : Fin N → ℝ) (z : Fin N → Fin T → Fin m → ℝ)
    (α : Fin T → ℝ) (y : Fin T → Fin n → ℝ) :
    IsZC2HatFeasible e Ξ ζ δ A a b h M ε x lam s z α y ↔
      lam * δ + (N : ℝ)⁻¹ * ∑ i : Fin N, s i ≤ ε ∧
      (∀ i : Fin N, ∀ t : Fin T,
        G_f_hat Ξ A a b h t (z i t) (α t) (y t) +
          ((1 - z i t ⬝ᵥ ζ i - s i : ℝ) : EReal) ≤ 0) ∧
      (∀ r : Fin n, ∀ t : Fin T,
        0 ≤ y t r ∧ y t r ≤ M t * x r ∧ α t - M t * (1 - x r) ≤ y t r ∧ y t r ≤ α t) ∧
      (∀ i : Fin N, ∀ t : Fin T, dualNorm e (z i t) - lam ≤ 0) ∧
      0 ≤ lam ∧ (∀ t : Fin T, 0 ≤ α t) ∧ (∀ i : Fin N, 0 ≤ s i) := by
  unfold IsZC2HatFeasible; exact Iff.rfl

@[simp]
theorem isZC2HatFeasible_iff {e : E ≃ₗ[ℝ] (Fin m → ℝ)} {Ξ : Set (Fin m → ℝ)}
    {ζ : Fin N → (Fin m → ℝ)} {δ : ℝ} {A : Fin T → Matrix (Fin m) (Fin n) ℝ}
    {a : Fin T → Fin m → ℝ} {b : Fin T → Fin n → ℝ} {h : Fin T → ℝ}
    {M : Fin T → ℝ} {ε : ℝ} {x : Fin n → ℝ} {lam : ℝ} {s : Fin N → ℝ}
    {z : Fin N → Fin T → Fin m → ℝ} {α : Fin T → ℝ} {y : Fin T → Fin n → ℝ} :
    IsZC2HatFeasible e Ξ ζ δ A a b h M ε x lam s z α y ↔
      lam * δ + (N : ℝ)⁻¹ * ∑ i : Fin N, s i ≤ ε ∧
      (∀ i : Fin N, ∀ t : Fin T,
        G_f_hat Ξ A a b h t (z i t) (α t) (y t) +
          ((1 - z i t ⬝ᵥ ζ i - s i : ℝ) : EReal) ≤ 0) ∧
      (∀ r : Fin n, ∀ t : Fin T,
        0 ≤ y t r ∧ y t r ≤ M t * x r ∧ α t - M t * (1 - x r) ≤ y t r ∧ y t r ≤ α t) ∧
      (∀ i : Fin N, ∀ t : Fin T, dualNorm e (z i t) - lam ≤ 0) ∧
      0 ≤ lam ∧ (∀ t : Fin T, 0 ≤ α t) ∧ (∀ i : Fin N, 0 ≤ s i) :=
  isZC2HatFeasible_def ..

/-- Convex lifted feasible set `Ẑ_{C_2}` defined by system (28a)–(28e). -/
def Z_C2_hat (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (Ξ : Set (Fin m → ℝ))
    (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (A : Fin T → Matrix (Fin m) (Fin n) ℝ) (a : Fin T → Fin m → ℝ)
    (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ) (M : Fin T → ℝ) (ε : ℝ) :
    Set (Fin n → ℝ) :=
  {x | ∃ lam s z α y, IsZC2HatFeasible e Ξ ζ δ A a b h M ε x lam s z α y}

theorem Z_C2_hat_def (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (Ξ : Set (Fin m → ℝ))
    (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (A : Fin T → Matrix (Fin m) (Fin n) ℝ) (a : Fin T → Fin m → ℝ)
    (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ) (M : Fin T → ℝ) (ε : ℝ) :
    Z_C2_hat e Ξ ζ δ A a b h M ε =
      {x | ∃ lam s z α y, IsZC2HatFeasible e Ξ ζ δ A a b h M ε x lam s z α y} := by
  unfold Z_C2_hat; rfl

@[simp]
theorem mem_Z_C2_hat_iff {e : E ≃ₗ[ℝ] (Fin m → ℝ)} {Ξ : Set (Fin m → ℝ)}
    {ζ : Fin N → (Fin m → ℝ)} {δ : ℝ} {A : Fin T → Matrix (Fin m) (Fin n) ℝ}
    {a : Fin T → Fin m → ℝ} {b : Fin T → Fin n → ℝ} {h : Fin T → ℝ}
    {M : Fin T → ℝ} {ε : ℝ} {x : Fin n → ℝ} :
    x ∈ Z_C2_hat e Ξ ζ δ A a b h M ε ↔
      ∃ lam s z α y, IsZC2HatFeasible e Ξ ζ δ A a b h M ε x lam s z α y := by
  rw [Z_C2_hat_def, Set.mem_ofPred_eq]

end BinaryDefs

end Papers.arxiv_2103_04790
