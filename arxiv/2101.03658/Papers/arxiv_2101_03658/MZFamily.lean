module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanting Lu, Heping Wang, "Approximation and
   quadrature by weighted least squares polynomials on the sphere", arXiv:2101.03658,
   https://arxiv.org/abs/2101.03658. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.MarcinkiewiczZygmund.Approximation
public import Papers.arxiv_2101_03658.SphericalPoly

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Marcinkiewicz–Zygmund Families, Weighted Least Squares Polynomials, and Discrete Kernels

Formalizes Definition 1.1 (`IsMZLayer`, `MZFamily`, `MZFamily.condNumber`, weight sum bound (3.12))
and Subsection 2.3 (`discreteInner`, `discreteNorm`, `wlsPoly`, variational optimality (1.3),
`discreteKernel`, `(2.21)`, `(2.22)`, and Gram–Schmidt existence of discrete orthonormal bases) of
Wanting Lu and Heping Wang, `arXiv:2101.03658`.

## Main declarations

* `Papers.arxiv_2101_03658.discreteInner`, `Papers.arxiv_2101_03658.discreteNormSq`,
  `Papers.arxiv_2101_03658.discreteNorm`
* `Papers.arxiv_2101_03658.IsMZLayer`, `Papers.arxiv_2101_03658.MZFamily`,
  `Papers.arxiv_2101_03658.MZFamily.condNumber`
* `Papers.arxiv_2101_03658.IsMZLayer.sum_weights_bounds`
* `Papers.arxiv_2101_03658.sphereONBCont`, `Papers.arxiv_2101_03658.sphereONBFun`,
  `Papers.arxiv_2101_03658.IsMZLayer.massMatrix_posDef`
* `Papers.arxiv_2101_03658.wlsPoly`, `Papers.arxiv_2101_03658.discreteNormSq_sub_wlsPoly_le`
* `Papers.arxiv_2101_03658.discreteKernel`, `Papers.arxiv_2101_03658.discreteKernelCont`,
  `Papers.arxiv_2101_03658.wlsPoly_eq_sum_kernel`,
  `Papers.arxiv_2101_03658.eq_discreteInner_kernel_of_mem`,
  `Papers.arxiv_2101_03658.exists_discreteOnb`

## Source correspondence

* `main.tex:268-278` (Definition 1.1, `(1.2)`): `IsMZLayer`,
  `MZFamily`, `MZFamily.condNumber`.
* `main.tex:303-325` (`(1.3)`): `wlsPoly`,
  `IsMZLayer.eq_zero_of_discreteNormSq_eq_zero`, `discreteNormSq_sub_wlsPoly_le`.
* `main.tex:625-675` (`(2.20)`–`(2.22)`): `discreteInner`,
  `discreteKernel`, `wlsPoly_eq_discreteInner_kernel`, `eq_discreteInner_kernel_of_mem`,
  `exists_discreteOnb`.
* `main.tex:922-924` (`(3.12)`): `IsMZLayer.sum_weights_bounds`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_03658

open MeasureTheory Metric MvPolynomial Set
open scoped ENNReal Matrix RealInnerProductSpace Topology

/-! ### 1. Discrete Inner Product, MZ Layer, and MZ Family -/

/-- Weighted discrete inner product `⟨f, g⟩_{(n)} = ∑ k, τ k * f (x k) * g (x k)` (`(2.20)`). -/
def discreteInner {d l : ℕ} (x : Fin l → Sphere d) (τ : Fin l → ℝ) (f g : Sphere d → ℝ) : ℝ :=
  Quadrature.quadInner τ x f g

theorem discreteInner_def {d l : ℕ} (x : Fin l → Sphere d) (τ : Fin l → ℝ) (f g : Sphere d → ℝ) :
    discreteInner x τ f g = Quadrature.quadInner τ x f g := (rfl)

@[simp]
theorem discreteInner_apply {d l : ℕ} (x : Fin l → Sphere d) (τ : Fin l → ℝ) (f g : Sphere d → ℝ) :
    discreteInner x τ f g = ∑ k : Fin l, τ k * f (x k) * g (x k) := (rfl)

theorem discreteInner_comm {d l : ℕ} (x : Fin l → Sphere d) (τ : Fin l → ℝ) (f g : Sphere d → ℝ) :
    discreteInner x τ f g = discreteInner x τ g f := Quadrature.quadInner_comm τ x f g

theorem discreteInner_add_left {d l : ℕ} (x : Fin l → Sphere d) (τ : Fin l → ℝ)
    (f₁ f₂ g : Sphere d → ℝ) :
    discreteInner x τ (f₁ + f₂) g = discreteInner x τ f₁ g + discreteInner x τ f₂ g :=
  Quadrature.quadInner_add_left τ x f₁ f₂ g

theorem discreteInner_add_right {d l : ℕ} (x : Fin l → Sphere d) (τ : Fin l → ℝ)
    (f g₁ g₂ : Sphere d → ℝ) :
    discreteInner x τ f (g₁ + g₂) = discreteInner x τ f g₁ + discreteInner x τ f g₂ :=
  Quadrature.quadInner_add_right τ x f g₁ g₂

theorem discreteInner_smul_left {d l : ℕ} (x : Fin l → Sphere d) (τ : Fin l → ℝ) (c : ℝ)
    (f g : Sphere d → ℝ) : discreteInner x τ (c • f) g = c * discreteInner x τ f g :=
  Quadrature.quadInner_smul_left τ x c f g

theorem discreteInner_smul_right {d l : ℕ} (x : Fin l → Sphere d) (τ : Fin l → ℝ) (c : ℝ)
    (f g : Sphere d → ℝ) : discreteInner x τ f (c • g) = c * discreteInner x τ f g :=
  Quadrature.quadInner_smul_right τ x c f g

theorem discreteInner_sub_left {d l : ℕ} (x : Fin l → Sphere d) (τ : Fin l → ℝ)
    (f₁ f₂ g : Sphere d → ℝ) :
    discreteInner x τ (f₁ - f₂) g = discreteInner x τ f₁ g - discreteInner x τ f₂ g :=
  Quadrature.quadInner_sub_left τ x f₁ f₂ g

theorem discreteInner_sub_right {d l : ℕ} (x : Fin l → Sphere d) (τ : Fin l → ℝ)
    (f g₁ g₂ : Sphere d → ℝ) :
    discreteInner x τ f (g₁ - g₂) = discreteInner x τ f g₁ - discreteInner x τ f g₂ := by
  rw [discreteInner_comm, discreteInner_sub_left, discreteInner_comm x τ g₁ f,
    discreteInner_comm x τ g₂ f]

theorem discreteInner_sum_left {d l : ℕ} {ι : Type*} (s : Finset ι) (x : Fin l → Sphere d)
    (τ : Fin l → ℝ) (f : ι → Sphere d → ℝ) (g : Sphere d → ℝ) :
    discreteInner x τ (∑ i ∈ s, f i) g = ∑ i ∈ s, discreteInner x τ (f i) g :=
  Quadrature.quadInner_sum_left s τ x f g

theorem discreteInner_sum_right {d l : ℕ} {ι : Type*} (s : Finset ι) (x : Fin l → Sphere d)
    (τ : Fin l → ℝ) (f : Sphere d → ℝ) (g : ι → Sphere d → ℝ) :
    discreteInner x τ f (∑ i ∈ s, g i) = ∑ i ∈ s, discreteInner x τ f (g i) :=
  Quadrature.quadInner_sum_right s τ x f g

/-- Weighted discrete squared seminorm `‖f‖_{(n)}² = ⟨f, f⟩_{(n)}`. -/
def discreteNormSq {d l : ℕ} (x : Fin l → Sphere d) (τ : Fin l → ℝ) (f : Sphere d → ℝ) : ℝ :=
  discreteInner x τ f f

theorem discreteNormSq_def {d l : ℕ} (x : Fin l → Sphere d) (τ : Fin l → ℝ) (f : Sphere d → ℝ) :
    discreteNormSq x τ f = discreteInner x τ f f := (rfl)

theorem discreteNormSq_eq_sum {d l : ℕ} (x : Fin l → Sphere d) (τ : Fin l → ℝ) (f : Sphere d → ℝ) :
    discreteNormSq x τ f = ∑ k : Fin l, τ k * f (x k) * f (x k) := (rfl)

theorem discreteNormSq_nonneg {d l : ℕ} (x : Fin l → Sphere d) {τ : Fin l → ℝ}
    (hτ : ∀ k : Fin l, 0 ≤ τ k) (f : Sphere d → ℝ) : 0 ≤ discreteNormSq x τ f :=
  Quadrature.quadInner_self_nonneg hτ x f

/-- Weighted discrete seminorm `‖f‖_{(n)} = √(discreteNormSq x τ f)`. -/
def discreteNorm {d l : ℕ} (x : Fin l → Sphere d) (τ : Fin l → ℝ) (f : Sphere d → ℝ) : ℝ :=
  Real.sqrt (discreteNormSq x τ f)

theorem discreteNorm_def {d l : ℕ} (x : Fin l → Sphere d) (τ : Fin l → ℝ) (f : Sphere d → ℝ) :
    discreteNorm x τ f = Real.sqrt (discreteNormSq x τ f) := (rfl)

theorem discreteNorm_nonneg {d l : ℕ} (x : Fin l → Sphere d) (τ : Fin l → ℝ) (f : Sphere d → ℝ) :
    0 ≤ discreteNorm x τ f := Real.sqrt_nonneg _

theorem discreteNorm_sq {d l : ℕ} (x : Fin l → Sphere d) {τ : Fin l → ℝ}
    (hτ : ∀ k : Fin l, 0 ≤ τ k) (f : Sphere d → ℝ) :
    discreteNorm x τ f ^ 2 = discreteNormSq x τ f := Real.sq_sqrt (discreteNormSq_nonneg x hτ f)

/-- Layer-`n` Marcinkiewicz–Zygmund inequality (`(1.2)`) on `Π_n^d` with positive weights `τ`. -/
def IsMZLayer (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) (A B : ℝ) : Prop :=
  0 < A ∧ (∀ k : Fin l, 0 < τ k) ∧ ∀ p ∈ spherePolySubmodule d n,
    A * sphereL2NormSq d p ≤ discreteNormSq x τ p ∧ discreteNormSq x τ p ≤ B * sphereL2NormSq d p

theorem isMZLayer_def (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) (A B : ℝ) :
    IsMZLayer d n l x τ A B = (0 < A ∧ (∀ k : Fin l, 0 < τ k) ∧ ∀ p ∈ spherePolySubmodule d n,
      A * sphereL2NormSq d p ≤ discreteNormSq x τ p ∧
        discreteNormSq x τ p ≤ B * sphereL2NormSq d p) := (rfl)

@[simp]
theorem isMZLayer_iff {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ} :
    IsMZLayer d n l x τ A B ↔ 0 < A ∧ (∀ k : Fin l, 0 < τ k) ∧ ∀ p ∈ spherePolySubmodule d n,
      A * sphereL2NormSq d p ≤ discreteNormSq x τ p ∧
        discreteNormSq x τ p ≤ B * sphereL2NormSq d p := Iff.rfl

theorem sphereL2NormSq_one (d : ℕ) : sphereL2NormSq d (1 : C(Sphere d, ℝ)) = 1 := by
  rw [sphereL2NormSq_def]; simp [probReal_univ]

theorem IsMZLayer.lower_pos {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) : 0 < A := h.1

theorem IsMZLayer.weights_pos {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) (k : Fin l) : 0 < τ k := h.2.1 k

theorem IsMZLayer.weights_nonneg {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) (k : Fin l) : 0 ≤ τ k := (h.weights_pos k).le

/-- Equation `(3.12)`: `A ≤ ∑ k, τ k ≤ B`. -/
theorem IsMZLayer.sum_weights_bounds {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) : A ≤ ∑ k : Fin l, τ k ∧ ∑ k : Fin l, τ k ≤ B := by
  have h1 := h.2.2 1 (one_mem_spherePolySubmodule d n)
  rw [sphereL2NormSq_one, mul_one, mul_one, discreteNormSq_eq_sum] at h1
  simpa using h1

theorem IsMZLayer.lower_le_upper {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) : A ≤ B := h.sum_weights_bounds.1.trans h.sum_weights_bounds.2

theorem IsMZLayer.upper_pos {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) : 0 < B := h.lower_pos.trans_le h.lower_le_upper

theorem IsMZLayer.one_le_card {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) : 1 ≤ l := by
  by_contra hl; obtain rfl : l = 0 := by omega
  have hsum := h.sum_weights_bounds.1; simp at hsum; linarith [h.lower_pos]

/-- Injectivity of node restriction on `Π_n^d` (`main.tex:321`): `‖p‖_{(n)}² = 0 → p = 0`. -/
theorem IsMZLayer.eq_zero_of_discreteNormSq_eq_zero {d n l : ℕ} {x : Fin l → Sphere d}
    {τ : Fin l → ℝ} {A B : ℝ} (h : IsMZLayer d n l x τ A B) {p : C(Sphere d, ℝ)}
    (hp : p ∈ spherePolySubmodule d n) (hp0 : discreteNormSq x τ p = 0) : p = 0 := by
  have hsq : sphereL2NormSq d p = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right (hp0 ▸ (h.2.2 p hp).1) h.lower_pos) (sphereL2NormSq_nonneg d p)
  rw [sphereL2NormSq_cont_eq_norm_sq_toLp, sq_eq_zero_iff, norm_eq_zero] at hsq
  exact ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (sphereMeasure d) (by simpa using hsq)

theorem IsMZLayer.eq_zero_of_eval_eq_zero {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ}
    {A B : ℝ} (h : IsMZLayer d n l x τ A B) {p : C(Sphere d, ℝ)} (hp : p ∈ spherePolySubmodule d n)
    (hpx : ∀ k : Fin l, p (x k) = 0) : p = 0 :=
  h.eq_zero_of_discreteNormSq_eq_zero hp (by simp [discreteNormSq_def, hpx])

theorem IsMZLayer.mono_deg {d m n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ}
    (hmn : m ≤ n) (h : IsMZLayer d n l x τ A B) : IsMZLayer d m l x τ A B :=
  ⟨h.1, h.2.1, fun p hp ↦ h.2.2 p (spherePolySubmodule_mono hmn hp)⟩

/-- Equivalence between `IsMZLayer` and `Quadrature.HasWeakMZBounds` on `Π_n^d`. -/
theorem IsMZLayer.hasWeakMZBounds_iff {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ} :
    IsMZLayer d n l x τ A B ↔ 0 < A ∧ (∀ k : Fin l, 0 < τ k) ∧ Quadrature.HasWeakMZBounds τ x
      (sphereMeasure d) ((spherePolySubmodule d n).map (ContinuousMap.coeFnLinearMap ℝ)) A B := by
  refine ⟨fun ⟨hA, hτ, hMZ⟩ ↦ ⟨hA, hτ, ?_⟩, fun ⟨hA, hτ, hMZ⟩ ↦ ⟨hA, hτ, fun p hp ↦ ?_⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hint : Integrable (fun a : Sphere d ↦ p a ^ 2) (sphereMeasure d) :=
      (p.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simpa [sphereL2NormSq_def, discreteNormSq_def, discreteInner_def] using
      And.intro hint (hMZ p hp)
  · simpa [sphereL2NormSq_def, discreteNormSq_def, discreteInner_def] using
      (hMZ (p : Sphere d → ℝ) ⟨p, hp, rfl⟩).2

/-- Marcinkiewicz–Zygmund (MZ) family on `𝕊^d` (Definition 1.1, `main.tex:268-278`). -/
structure MZFamily (d : ℕ) where
  /-- Number of sample points `l_n` in the `n`-th layer. -/
  l : ℕ → ℕ
  /-- Sample nodes `x_{n,k} ∈ 𝕊^d` in the `n`-th layer. -/
  pts : (n : ℕ) → Fin (l n) → Sphere d
  /-- Positive quadrature/sampling weights `τ_{n,k}` in the `n`-th layer. -/
  weights : (n : ℕ) → Fin (l n) → ℝ
  /-- Uniform lower Marcinkiewicz–Zygmund frame bound `A > 0`. -/
  lower : ℝ
  /-- Uniform upper Marcinkiewicz–Zygmund frame bound `B ≥ A`. -/
  upper : ℝ
  /-- Layer-`n` Marcinkiewicz–Zygmund inequality (`(1.2)`) for every `n ≥ 1`. -/
  isLayer : ∀ {n : ℕ}, 1 ≤ n → IsMZLayer d n (l n) (pts n) (weights n) lower upper

/-- Global condition number `κ = B / A` of an MZ family (`main.tex:275-276`). -/
def MZFamily.condNumber {d : ℕ} (F : MZFamily d) : ℝ := F.upper / F.lower

theorem MZFamily.condNumber_def {d : ℕ} (F : MZFamily d) : F.condNumber = F.upper / F.lower := (rfl)
theorem MZFamily.lower_pos {d : ℕ} (F : MZFamily d) : 0 < F.lower := (F.isLayer le_rfl).lower_pos
theorem MZFamily.upper_pos {d : ℕ} (F : MZFamily d) : 0 < F.upper := (F.isLayer le_rfl).upper_pos
theorem MZFamily.lower_le_upper {d : ℕ} (F : MZFamily d) : F.lower ≤ F.upper :=
  (F.isLayer le_rfl).lower_le_upper

theorem MZFamily.one_le_condNumber {d : ℕ} (F : MZFamily d) : 1 ≤ F.condNumber := by
  rw [MZFamily.condNumber_def, one_le_div F.lower_pos]; exact F.lower_le_upper

theorem MZFamily.condNumber_pos {d : ℕ} (F : MZFamily d) : 0 < F.condNumber :=
  lt_of_lt_of_le zero_lt_one F.one_le_condNumber

/-! ### 2. Weighted Least Squares Polynomial `L_n f` and Discrete Kernel `D_n` -/

/-- Canonical `L²(σ)`-orthonormal basis of `Π_n^d` as continuous functions on `𝕊^d`. -/
def sphereONBCont (d n : ℕ)
    (j : Fin (Module.finrank ℝ (spherePolyLpSubmodule d n))) : C(Sphere d, ℝ) :=
  ((spherePolyEquivLp d n).symm
    (stdOrthonormalBasis ℝ (spherePolyLpSubmodule d n) j) : C(Sphere d, ℝ))

theorem sphereONBCont_def (d n : ℕ) (j : Fin (Module.finrank ℝ (spherePolyLpSubmodule d n))) :
    sphereONBCont d n j = ((spherePolyEquivLp d n).symm
      (stdOrthonormalBasis ℝ (spherePolyLpSubmodule d n) j) : C(Sphere d, ℝ)) := (rfl)

theorem sphereONBCont_mem (d n : ℕ) (j : Fin (Module.finrank ℝ (spherePolyLpSubmodule d n))) :
    sphereONBCont d n j ∈ spherePolySubmodule d n :=
  ((spherePolyEquivLp d n).symm (stdOrthonormalBasis ℝ (spherePolyLpSubmodule d n) j)).2

/-- Plain-function form of the canonical `L²(σ)`-orthonormal basis of `Π_n^d`. -/
def sphereONBFun (d n : ℕ)
    (j : Fin (Module.finrank ℝ (spherePolyLpSubmodule d n))) (u : Sphere d) : ℝ :=
  sphereONBCont d n j u

theorem sphereONBFun_def (d n : ℕ) (j : Fin (Module.finrank ℝ (spherePolyLpSubmodule d n))) :
    sphereONBFun d n j = fun u ↦ sphereONBCont d n j u := (rfl)

@[simp]
theorem sphereONBFun_apply (d n : ℕ) (j : Fin (Module.finrank ℝ (spherePolyLpSubmodule d n)))
    (u : Sphere d) : sphereONBFun d n j u = sphereONBCont d n j u := (rfl)

/-- The canonical basis `sphereONBFun d n` is `L²(sphereMeasure d)`-orthonormal. -/
theorem isL2Orthonormal_sphereONBFun (d n : ℕ) :
    Quadrature.IsL2Orthonormal (sphereMeasure d) (sphereONBFun d n) := by
  refine Quadrature.IsL2Orthonormal.of_ite (fun i j ↦
    ((sphereONBCont d n i).continuous.mul
      (sphereONBCont d n j).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) fun i j ↦ ?_
  simp only [sphereONBFun_apply]; rw [← sphereL2Inner_def, sphereL2Inner_cont_eq_inner_toLp]
  have hcoe (k : Fin (Module.finrank ℝ (spherePolyLpSubmodule d n))) :
      ContinuousMap.toLp 2 (sphereMeasure d) ℝ (sphereONBCont d n k) =
        ((stdOrthonormalBasis ℝ (spherePolyLpSubmodule d n) k :
          spherePolyLpSubmodule d n) : Lp ℝ 2 (sphereMeasure d)) := by
    rw [sphereONBCont_def, ← coe_spherePolyEquivLp_apply, LinearEquiv.apply_symm_apply]
  rw [hcoe i, hcoe j, ← Submodule.coe_inner]
  exact orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ (spherePolyLpSubmodule d n)).orthonormal i j

theorem span_range_sphereONBCont (d n : ℕ) :
    Submodule.span ℝ (Set.range (sphereONBCont d n)) = spherePolySubmodule d n := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun p hp ↦ ?_
  · rintro _ ⟨j, rfl⟩; exact sphereONBCont_mem d n j
  · let b := stdOrthonormalBasis ℝ (spherePolyLpSubmodule d n)
    have hsum := congrArg (fun x : spherePolySubmodule d n ↦ (x : C(Sphere d, ℝ)))
      (congrArg (spherePolyEquivLp d n).symm (b.sum_repr' (spherePolyEquivLp d n ⟨p, hp⟩)))
    rw [LinearEquiv.symm_apply_apply, map_sum] at hsum
    have hp_eq : p = ∑ j, ⟪b j, spherePolyEquivLp d n ⟨p, hp⟩⟫ • sphereONBCont d n j := by
      simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower, sphereONBCont_def, b] using hsum.symm
    rw [hp_eq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem span_range_sphereONBFun (d n : ℕ) :
    Submodule.span ℝ (Set.range (sphereONBFun d n)) =
      (spherePolySubmodule d n).map (ContinuousMap.coeFnLinearMap ℝ) := by
  have himg : Set.range (sphereONBFun d n) =
      (ContinuousMap.coeFnLinearMap ℝ) '' Set.range (sphereONBCont d n) := by
    ext f; simp only [Set.mem_range, Set.mem_image]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨sphereONBCont d n j, ⟨j, rfl⟩, hj⟩, fun ⟨_, ⟨j, rfl⟩, hj⟩ ↦ ⟨j, hj⟩⟩
  rw [himg, ← Submodule.map_span, span_range_sphereONBCont]

theorem linearIndependent_sphereONBFun (d n : ℕ) : LinearIndependent ℝ (sphereONBFun d n) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hcC : ∑ i, c i • sphereONBCont d n i = 0 := by
    ext u; simpa [Finset.sum_apply, smul_eq_mul, sphereONBFun_def] using congrFun hc u
  have hcLp := congrArg (ContinuousMap.toLp 2 (sphereMeasure d) ℝ) hcC
  simp only [map_sum, map_smul, map_zero, sphereONBCont_def, ← coe_spherePolyEquivLp_apply,
    LinearEquiv.apply_symm_apply] at hcLp
  have hsub : ∑ i, c i • stdOrthonormalBasis ℝ (spherePolyLpSubmodule d n) i = 0 :=
    Subtype.ext (by simpa using hcLp)
  exact Fintype.linearIndependent_iff.mp
    (stdOrthonormalBasis ℝ (spherePolyLpSubmodule d n)).orthonormal.linearIndependent c hsub

theorem IsMZLayer.hasWeakMZBounds_span {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ}
    {A B : ℝ} (h : IsMZLayer d n l x τ A B) : Quadrature.HasWeakMZBounds τ x (sphereMeasure d)
      (Submodule.span ℝ (Set.range (sphereONBFun d n))) A B := by
  rw [span_range_sphereONBFun]; exact (IsMZLayer.hasWeakMZBounds_iff.mp h).2.2

/-- Positive definiteness of `massMatrix τ x (sphereONBFun d n)` under `IsMZLayer`. -/
theorem IsMZLayer.massMatrix_posDef {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) : (Quadrature.massMatrix τ x (sphereONBFun d n)).PosDef := by
  have : Nonempty (Fin (Module.finrank ℝ (spherePolyLpSubmodule d n))) :=
    ⟨⟨0, (spherePolyEquivLp d n).finrank_eq ▸ finrank_spherePolySubmodule_pos d n⟩⟩
  have hle := ((Quadrature.hasWeakMZBounds_span_iff (isL2Orthonormal_sphereONBFun d n)).mp
    h.hasWeakMZBounds_span).1
  exact (Quadrature.posDef_massMatrix_iff_mzLowerConst_pos τ x (sphereONBFun d n)).mpr
    (h.lower_pos.trans_le hle)

/-- Weighted least squares polynomial `L_n f ∈ Π_n^d` (`(1.3)`), via the inverse Gram matrix. -/
def wlsPoly (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ)
    (f : C(Sphere d, ℝ)) : C(Sphere d, ℝ) :=
  ∑ j, ((Quadrature.massMatrix τ x (sphereONBFun d n))⁻¹ *ᵥ
    fun k ↦ discreteInner x τ f (sphereONBFun d n k)) j • sphereONBCont d n j

theorem wlsPoly_def (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) (f : C(Sphere d, ℝ)) :
    wlsPoly d n l x τ f = ∑ j, ((Quadrature.massMatrix τ x (sphereONBFun d n))⁻¹ *ᵥ
      fun k ↦ discreteInner x τ f (sphereONBFun d n k)) j • sphereONBCont d n j := (rfl)

theorem wlsPoly_eq_lsApprox (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ)
    (f : C(Sphere d, ℝ)) :
    (wlsPoly d n l x τ f : Sphere d → ℝ) = Quadrature.lsApprox τ x (sphereONBFun d n) f := by
  ext u; simp [wlsPoly_def, Quadrature.lsApprox_apply, sphereONBFun_def]

@[simp]
theorem wlsPoly_apply (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) (f : C(Sphere d, ℝ))
    (u : Sphere d) :
    wlsPoly d n l x τ f u = ∑ j, ((Quadrature.massMatrix τ x (sphereONBFun d n))⁻¹ *ᵥ
      fun k ↦ ∑ r : Fin l, τ r * f (x r) * sphereONBCont d n k (x r)) j *
      sphereONBCont d n j u := by simp [wlsPoly_def]

theorem wlsPoly_mem (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) (f : C(Sphere d, ℝ)) :
    wlsPoly d n l x τ f ∈ spherePolySubmodule d n :=
  Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (sphereONBCont_mem d n j)

/-- Discrete Galerkin orthogonality: `⟨f - L_n f, p⟩_{(n)} = 0` for all `p ∈ Π_n^d`. -/
theorem discreteInner_sub_wlsPoly_eq_zero {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ}
    {A B : ℝ} (h : IsMZLayer d n l x τ A B) (f : C(Sphere d, ℝ)) {p : C(Sphere d, ℝ)}
    (hp : p ∈ spherePolySubmodule d n) : discreteInner x τ (f - wlsPoly d n l x τ f) p = 0 := by
  have hp_span : (p : Sphere d → ℝ) ∈ Submodule.span ℝ (Set.range (sphereONBFun d n)) := by
    rw [span_range_sphereONBFun]; exact ⟨p, hp, rfl⟩
  simpa [discreteInner_def, wlsPoly_eq_lsApprox] using
    Quadrature.quadInner_sub_lsApprox_right h.massMatrix_posDef f hp_span

/-- Uniqueness of the discrete orthogonal projection `L_n f`. -/
theorem wlsPoly_eq_of_discreteInner_sub_eq_zero {d n l : ℕ} {x : Fin l → Sphere d}
    {τ : Fin l → ℝ} {A B : ℝ} (h : IsMZLayer d n l x τ A B) {f q : C(Sphere d, ℝ)}
    (hq : q ∈ spherePolySubmodule d n)
    (horth : ∀ p ∈ spherePolySubmodule d n, discreteInner x τ (f - q) p = 0) :
    q = wlsPoly d n l x τ f := by
  let r : C(Sphere d, ℝ) := q - wlsPoly d n l x τ f
  have hr_mem : r ∈ spherePolySubmodule d n := sub_mem hq (wlsPoly_mem d n l x τ f)
  have hr0 : discreteNormSq x τ r = 0 := by
    have hdiff : discreteInner x τ r r = discreteInner x τ (f - wlsPoly d n l x τ f) r -
        discreteInner x τ (f - q) r := by
      rw [← discreteInner_sub_left]; congr 1; ext u; simp [r]
    rw [discreteNormSq_def, hdiff, discreteInner_sub_wlsPoly_eq_zero h f hr_mem,
      horth r hr_mem, sub_self]
  exact sub_eq_zero.mp (h.eq_zero_of_discreteNormSq_eq_zero hr_mem hr0)

private lemma discreteNormSq_sub_eq_add {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ}
    {A B : ℝ} (h : IsMZLayer d n l x τ A B) (f : C(Sphere d, ℝ)) {q : C(Sphere d, ℝ)}
    (hq : q ∈ spherePolySubmodule d n) :
    discreteNormSq x τ (f - q) = discreteNormSq x τ (f - wlsPoly d n l x τ f) +
      discreteNormSq x τ (wlsPoly d n l x τ f - q) := by
  let r : C(Sphere d, ℝ) := wlsPoly d n l x τ f - q
  have hcross := discreteInner_sub_wlsPoly_eq_zero h f (sub_mem (wlsPoly_mem d n l x τ f) hq)
  have hsplit : ((f : Sphere d → ℝ) - (q : Sphere d → ℝ)) =
      ((f : Sphere d → ℝ) - (wlsPoly d n l x τ f : Sphere d → ℝ)) + (r : Sphere d → ℝ) := by
    ext u; simp [r]
  rw [discreteNormSq_def, hsplit, discreteInner_add_left, discreteInner_add_right,
    discreteInner_add_right, hcross, discreteInner_comm x τ r _, hcross]
  simp [discreteNormSq_def, r]

/-- Variational optimality `(1.3)`: `‖f - L_n f‖_{(n)}² ≤ ‖f - p‖_{(n)}²` for all `p ∈ Π_n^d`. -/
theorem discreteNormSq_sub_wlsPoly_le {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ}
    {A B : ℝ} (h : IsMZLayer d n l x τ A B) (f : C(Sphere d, ℝ)) {p : C(Sphere d, ℝ)}
    (hp : p ∈ spherePolySubmodule d n) :
    discreteNormSq x τ (f - wlsPoly d n l x τ f) ≤ discreteNormSq x τ (f - p) := by
  rw [discreteNormSq_sub_eq_add h f hp]
  linarith [discreteNormSq_nonneg x h.weights_nonneg (wlsPoly d n l x τ f - p)]

/-- Strict uniqueness of the minimizer in `(1.3)`: equality forces `q = wlsPoly d n l x τ f`. -/
theorem eq_wlsPoly_of_discreteNormSq_sub_eq {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ}
    {A B : ℝ} (h : IsMZLayer d n l x τ A B) {f q : C(Sphere d, ℝ)}
    (hq : q ∈ spherePolySubmodule d n)
    (heq : discreteNormSq x τ (f - q) = discreteNormSq x τ (f - wlsPoly d n l x τ f)) :
    q = wlsPoly d n l x τ f := by
  rw [discreteNormSq_sub_eq_add h f hq] at heq
  exact (sub_eq_zero.mp (h.eq_zero_of_discreteNormSq_eq_zero
    (sub_mem (wlsPoly_mem d n l x τ f) hq) (by simpa using (by linarith :
      discreteNormSq x τ (wlsPoly d n l x τ f - q) = 0)))).symm

theorem eq_wlsPoly_of_isMin_discreteNormSq_sub {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ}
    {A B : ℝ} (h : IsMZLayer d n l x τ A B) {f q : C(Sphere d, ℝ)}
    (hq : q ∈ spherePolySubmodule d n)
    (hmin : ∀ p ∈ spherePolySubmodule d n,
      discreteNormSq x τ (f - q) ≤ discreteNormSq x τ (f - p)) : q = wlsPoly d n l x τ f :=
  eq_wlsPoly_of_discreteNormSq_sub_eq h hq
    (le_antisymm (hmin _ (wlsPoly_mem d n l x τ f)) (discreteNormSq_sub_wlsPoly_le h f hq))

/-- Reproduction property: `L_n p = p` for every `p ∈ Π_n^d`. -/
theorem wlsPoly_eq_self_of_mem {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) {p : C(Sphere d, ℝ)} (hp : p ∈ spherePolySubmodule d n) :
    wlsPoly d n l x τ p = p := by
  ext u
  have hp_span : (p : Sphere d → ℝ) ∈ Submodule.span ℝ (Set.range (sphereONBFun d n)) := by
    rw [span_range_sphereONBFun]; exact ⟨p, hp, rfl⟩
  simpa [wlsPoly_eq_lsApprox] using
    congrFun (Quadrature.lsApprox_eq_self_of_mem_span h.massMatrix_posDef hp_span) u

/-- Discrete reproducing kernel `D_n(u, v)` (`main.tex:655-664`). -/
def discreteKernel (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) (u v : Sphere d) : ℝ :=
  ∑ i, ∑ j, (Quadrature.massMatrix τ x (sphereONBFun d n))⁻¹ i j *
    sphereONBCont d n i u * sphereONBCont d n j v

theorem discreteKernel_def (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) (u v : Sphere d) :
    discreteKernel d n l x τ u v = ∑ i, ∑ j, (Quadrature.massMatrix τ x (sphereONBFun d n))⁻¹ i j *
      sphereONBCont d n i u * sphereONBCont d n j v := (rfl)

theorem discreteKernel_symm (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) (u v : Sphere d) :
    discreteKernel d n l x τ u v = discreteKernel d n l x τ v u := by
  have hsymm := (Quadrature.massMatrix_isSymm τ x (sphereONBFun d n)).inv
  simp only [discreteKernel_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : (Quadrature.massMatrix τ x (sphereONBFun d n))⁻¹ i j =
      (Quadrature.massMatrix τ x (sphereONBFun d n))⁻¹ j i := congrFun (congrFun hsymm j) i
  rw [hij]; ring

/-- Continuous slice `D_n(·, v) : C(𝕊^d, ℝ)` of the discrete reproducing kernel. -/
def discreteKernelCont (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ)
    (v : Sphere d) : C(Sphere d, ℝ) :=
  ∑ i, (∑ j, (Quadrature.massMatrix τ x (sphereONBFun d n))⁻¹ i j *
    sphereONBCont d n j v) • sphereONBCont d n i

theorem discreteKernelCont_def (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) (v : Sphere d) :
    discreteKernelCont d n l x τ v = ∑ i, (∑ j,
      (Quadrature.massMatrix τ x (sphereONBFun d n))⁻¹ i j *
        sphereONBCont d n j v) • sphereONBCont d n i := (rfl)

@[simp]
theorem discreteKernelCont_apply (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ)
    (v u : Sphere d) : discreteKernelCont d n l x τ v u = discreteKernel d n l x τ u v := by
  simp only [discreteKernelCont_def, discreteKernel_def, ContinuousMap.coe_sum,
    ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem discreteKernelCont_mem (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) (v : Sphere d) :
    discreteKernelCont d n l x τ v ∈ spherePolySubmodule d n :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (sphereONBCont_mem d n i)

theorem continuous_discreteKernel_uncurry (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) :
    Continuous (fun p : Sphere d × Sphere d ↦ discreteKernel d n l x τ p.1 p.2) := by
  change Continuous (fun p : Sphere d × Sphere d ↦ ∑ i, ∑ j,
    (Quadrature.massMatrix τ x (sphereONBFun d n))⁻¹ i j *
      sphereONBCont d n i p.1 * sphereONBCont d n j p.2)
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (continuous_const.mul ((sphereONBCont d n i).continuous.comp continuous_fst)).mul
      ((sphereONBCont d n j).continuous.comp continuous_snd)

/-- Equation `(2.21)` (inner-product form): `L_n f u = ⟨f, D_n(·, u)⟩_{(n)}`. -/
theorem wlsPoly_eq_discreteInner_kernel (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ)
    (f : C(Sphere d, ℝ)) (u : Sphere d) :
    wlsPoly d n l x τ f u = discreteInner x τ f (discreteKernelCont d n l x τ u) := by
  have hsymm := (Quadrature.massMatrix_isSymm τ x (sphereONBFun d n)).inv
  simp only [wlsPoly_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
    discreteInner_apply, discreteKernelCont_apply, discreteKernel_def]
  conv_lhs => enter [2, j]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, r]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  have hjk : (Quadrature.massMatrix τ x (sphereONBFun d n))⁻¹ j k =
      (Quadrature.massMatrix τ x (sphereONBFun d n))⁻¹ k j := congrFun (congrFun hsymm k) j
  rw [hjk]; ring

/-- Equation `(2.21)` (explicit sum form): `L_n f u = ∑ k, f(x_k) D_n(x_k, u) τ_k`. -/
theorem wlsPoly_eq_sum_kernel (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ)
    (f : C(Sphere d, ℝ)) (u : Sphere d) :
    wlsPoly d n l x τ f u = ∑ k : Fin l, f (x k) * discreteKernel d n l x τ (x k) u * τ k := by
  rw [wlsPoly_eq_discreteInner_kernel, discreteInner_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [discreteKernelCont_apply]; ring

/-- Equation `(2.22)`: discrete reproducing property `p u = L_n p u = ⟨p, D_n(·, u)⟩_{(n)}`. -/
theorem eq_discreteInner_kernel_of_mem {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ}
    {A B : ℝ} (h : IsMZLayer d n l x τ A B) {p : C(Sphere d, ℝ)}
    (hp : p ∈ spherePolySubmodule d n) (u : Sphere d) :
    p u = wlsPoly d n l x τ p u ∧
      wlsPoly d n l x τ p u = discreteInner x τ p (discreteKernelCont d n l x τ u) :=
  ⟨by rw [wlsPoly_eq_self_of_mem h hp], wlsPoly_eq_discreteInner_kernel d n l x τ p u⟩

/-- Basis-independence of `D_n`: `D_n(u, v) = ∑ j, φ_j(u) φ_j(v)` for any
`discreteInner`-orthonormal basis `φ` spanning `Π_n^d`. -/
theorem discreteKernel_eq_sum_discreteOnb {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ}
    {A B : ℝ} (h : IsMZLayer d n l x τ A B) {J : Type*} [Fintype J] [DecidableEq J]
    (φ : J → C(Sphere d, ℝ)) (hφ_mem : ∀ j : J, φ j ∈ spherePolySubmodule d n)
    (hφ_span : spherePolySubmodule d n ≤ Submodule.span ℝ (Set.range φ))
    (hφ_orth : ∀ i j : J, discreteInner x τ (φ i) (φ j) = if i = j then 1 else 0)
    (u v : Sphere d) : discreteKernel d n l x τ u v = ∑ j : J, φ j u * φ j v := by
  let Kv := discreteKernelCont d n l x τ v
  let K'v : C(Sphere d, ℝ) := ∑ j : J, φ j v • φ j
  have hinner_eq (p : C(Sphere d, ℝ)) (hp : p ∈ spherePolySubmodule d n) :
      discreteInner x τ p Kv = discreteInner x τ p K'v := by
    have hp_l : discreteInner x τ p Kv = p v :=
      ((eq_discreteInner_kernel_of_mem h hp v).1.trans
        (eq_discreteInner_kernel_of_mem h hp v).2).symm
    have hmem : p ∈ Submodule.span ℝ (Set.range φ) := hφ_span hp
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, rfl⟩ := hmem
    have h1 : ((∑ i : J, c i • φ i : C(Sphere d, ℝ)) : Sphere d → ℝ) =
        ∑ i : J, c i • (φ i : Sphere d → ℝ) := by ext y; simp [Finset.sum_apply, smul_eq_mul]
    have h2 : (K'v : Sphere d → ℝ) = ∑ j : J, φ j v • (φ j : Sphere d → ℝ) := by
      ext y; simp [K'v, Finset.sum_apply, smul_eq_mul]
    rw [hp_l, h1, h2, discreteInner_sum_left]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm
    rw [discreteInner_smul_left, discreteInner_sum_right]
    simp_rw [discreteInner_smul_right, hφ_orth i]; simp
  have hdiff_mem : Kv - K'v ∈ spherePolySubmodule d n :=
    sub_mem (discreteKernelCont_mem d n l x τ v)
      (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hφ_mem j))
  have hdiff_norm : discreteNormSq x τ (Kv - K'v) = 0 := by
    have hsub : ((Kv - K'v : C(Sphere d, ℝ)) : Sphere d → ℝ) =
        (Kv : Sphere d → ℝ) - (K'v : Sphere d → ℝ) := rfl
    rw [discreteNormSq_def, discreteInner_sub_right, ← hsub, hinner_eq _ hdiff_mem, sub_self]
  have hev := congrArg (fun q : C(Sphere d, ℝ) ↦ q u)
    (sub_eq_zero.mp (h.eq_zero_of_discreteNormSq_eq_zero hdiff_mem hdiff_norm))
  simp only [Kv, K'v, discreteKernelCont_apply, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hev
  exact hev.trans (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)

section DiscreteGramSchmidt

private structure DiscretePoly (d n : ℕ) where
  ofSub ::
  toSub : spherePolySubmodule d n

@[ext]
private lemma DiscretePoly.ext {d n : ℕ} {p q : DiscretePoly d n}
    (h : p.toSub = q.toSub) : p = q := by
  cases p; cases q; simp only at h; subst h; rfl

private local instance instAddCommGroupDiscretePoly (d n : ℕ) :
    AddCommGroup (DiscretePoly d n) where
  add p q := ⟨p.toSub + q.toSub⟩
  add_assoc a b c := DiscretePoly.ext (add_assoc a.toSub b.toSub c.toSub)
  zero := ⟨0⟩
  zero_add a := DiscretePoly.ext (zero_add a.toSub)
  add_zero a := DiscretePoly.ext (add_zero a.toSub)
  nsmul k a := ⟨k • a.toSub⟩
  nsmul_zero a := DiscretePoly.ext (zero_smul ℕ a.toSub)
  nsmul_succ k a := DiscretePoly.ext (succ_nsmul a.toSub k)
  neg a := ⟨-a.toSub⟩
  zsmul k a := ⟨k • a.toSub⟩
  zsmul_zero' a := DiscretePoly.ext (zero_smul ℤ a.toSub)
  zsmul_succ' k a := DiscretePoly.ext (by
    change ((k : ℤ) + 1) • a.toSub = (k : ℤ) • a.toSub + a.toSub
    rw [add_zsmul, one_zsmul])
  zsmul_neg' k a := DiscretePoly.ext (by
    change (Int.negSucc k) • a.toSub = -(((k + 1 : ℕ) : ℤ) • a.toSub)
    rw [Int.negSucc_eq, neg_zsmul]; push_cast; rfl)
  neg_add_cancel a := DiscretePoly.ext (neg_add_cancel a.toSub)
  add_comm a b := DiscretePoly.ext (add_comm a.toSub b.toSub)

private local instance instModuleDiscretePoly (d n : ℕ) : Module ℝ (DiscretePoly d n) where
  smul c a := ⟨c • a.toSub⟩
  one_smul a := DiscretePoly.ext (one_smul ℝ a.toSub)
  mul_smul c₁ c₂ a := DiscretePoly.ext (mul_smul c₁ c₂ a.toSub)
  smul_zero c := DiscretePoly.ext (smul_zero c)
  smul_add c a b := DiscretePoly.ext (smul_add c a.toSub b.toSub)
  add_smul c₁ c₂ a := DiscretePoly.ext (add_smul c₁ c₂ a.toSub)
  zero_smul a := DiscretePoly.ext (zero_smul ℝ a.toSub)

@[simp]
private lemma DiscretePoly.toSub_add {d n : ℕ} (p q : DiscretePoly d n) :
    (p + q).toSub = p.toSub + q.toSub := rfl

@[simp]
private lemma DiscretePoly.toSub_smul {d n : ℕ} (c : ℝ) (p : DiscretePoly d n) :
    (c • p).toSub = c • p.toSub := rfl

/-- Existence of a `discreteInner`-orthonormal basis of `Π_n^d` via Gram–Schmidt
orthogonalization (`main.tex:643-656`). -/
theorem exists_discreteOnb {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) :
    ∃ φ : Fin (Module.finrank ℝ (spherePolySubmodule d n)) → C(Sphere d, ℝ),
      (∀ j, φ j ∈ spherePolySubmodule d n) ∧
      (∀ i j, discreteInner x τ (φ i) (φ j) = if i = j then 1 else 0) ∧
      (spherePolySubmodule d n ≤ Submodule.span ℝ (Set.range φ)) ∧
      ∀ u v : Sphere d, discreteKernel d n l x τ u v = ∑ j, φ j u * φ j v := by
  let core : InnerProductSpace.Core ℝ (DiscretePoly d n) :=
    { inner := fun p q ↦ discreteInner x τ (p.toSub : C(Sphere d, ℝ)) (q.toSub : C(Sphere d, ℝ))
      conj_inner_symm := fun p q ↦ by
        simp only [starRingEnd_apply, star_trivial]; exact discreteInner_comm x τ _ _
      re_inner_nonneg := fun p ↦ discreteNormSq_nonneg x h.weights_nonneg _
      add_left := fun p q r ↦ discreteInner_add_left x τ _ _ _
      smul_left := fun p q r ↦ by
        simp only [DiscretePoly.toSub_smul, SetLike.val_smul, ContinuousMap.coe_smul,
          starRingEnd_apply, star_trivial]
        exact discreteInner_smul_left x τ r _ _
      definite := fun p hp ↦
        DiscretePoly.ext (Subtype.ext (h.eq_zero_of_discreteNormSq_eq_zero p.toSub.2 hp)) }
  let _instNorm := @InnerProductSpace.Core.toNormedAddCommGroup ℝ (DiscretePoly d n) _ _ _ core
  let _instInner := InnerProductSpace.ofCore core.toCore
  let b₀ := Module.finBasis ℝ (spherePolySubmodule d n)
  let valEquiv : DiscretePoly d n ≃ₗ[ℝ] spherePolySubmodule d n :=
    { toFun := DiscretePoly.toSub, invFun := DiscretePoly.ofSub,
      left_inv := fun ⟨_⟩ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let v : Fin (Module.finrank ℝ (spherePolySubmodule d n)) → DiscretePoly d n :=
    fun j ↦ valEquiv.symm (b₀ j)
  have hv_lin : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hmap := congrArg valEquiv hc; rw [map_sum, map_zero] at hmap
    simp_rw [map_smul, show ∀ j, valEquiv (v j) = b₀ j from
      fun j ↦ valEquiv.apply_symm_apply (b₀ j)] at hmap
    exact Fintype.linearIndependent_iff.mp b₀.linearIndependent c hmap
  let w := InnerProductSpace.gramSchmidtNormed ℝ v
  have hw_orth := InnerProductSpace.gramSchmidtNormed_orthonormal hv_lin
  have hw_span : Submodule.span ℝ (Set.range w) = ⊤ := by
    rw [InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt,
      eq_top_iff]
    intro p _
    have hp : p.toSub ∈ Submodule.span ℝ (Set.range b₀) := by rw [b₀.span_eq]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hp; obtain ⟨c, hc⟩ := hp
    have hval : p = ∑ j, c j • v j := by
      apply valEquiv.injective; rw [map_sum]; simp_rw [map_smul]
      change p.toSub = ∑ j, c j • valEquiv (v j)
      simpa [v] using hc.symm
    rw [hval]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let φ : Fin (Module.finrank ℝ (spherePolySubmodule d n)) → C(Sphere d, ℝ) :=
    fun j ↦ ((w j).toSub : C(Sphere d, ℝ))
  have hφ_mem : ∀ j, φ j ∈ spherePolySubmodule d n := fun j ↦ (w j).toSub.2
  have hφ_orth : ∀ i j, discreteInner x τ (φ i) (φ j) = if i = j then 1 else 0 := fun i j ↦
    orthonormal_iff_ite.mp hw_orth i j
  have hφ_span : spherePolySubmodule d n ≤ Submodule.span ℝ (Set.range φ) := fun p hp ↦ by
    have hmem : DiscretePoly.ofSub ⟨p, hp⟩ ∈ Submodule.span ℝ (Set.range w) := by
      rw [hw_span]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem; obtain ⟨c, hc⟩ := hmem
    have hval : ∑ j, c j • (w j).toSub = (⟨p, hp⟩ : spherePolySubmodule d n) := by
      have hm := congrArg valEquiv hc; rw [map_sum] at hm
      simpa [valEquiv] using hm
    have h2 := congrArg (fun q : spherePolySubmodule d n ↦ (q : C(Sphere d, ℝ))) hval
    have hp_eq : p = ∑ j, c j • φ j := by
      simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower, φ] using h2.symm
    rw [hp_eq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact ⟨φ, hφ_mem, hφ_orth, hφ_span, discreteKernel_eq_sum_discreteOnb h φ hφ_mem hφ_span hφ_orth⟩

end DiscreteGramSchmidt

end Papers.arxiv_2101_03658
