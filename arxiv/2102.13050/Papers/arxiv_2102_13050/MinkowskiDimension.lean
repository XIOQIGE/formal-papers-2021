module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Machiel van Frankenhuijsen, Clayton Moore
   Williams, "The Fractal Dimension of Product Sets", arXiv:2102.13050 (v2),
   https://arxiv.org/abs/2102.13050. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import PaperLib.Topology.MetricSpace.ProductBoxDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp

import Mathlib.Order.Filter.ENNReal

/-!
# Standard Minkowski Dimension and Product-Summability Preliminaries

Formalizes the Introduction definition of product-summability (`Section 1`, Definition 1.1) and
Section 2 covering numbers and upper/lower/standard Minkowski dimensions (Definitions 2.1–2.2,
bridged to Mathlib/PaperLib box dimension) of Machiel van Frankenhuijsen and Clayton Moore
Williams, *The Fractal Dimension of Product Sets* (arXiv:2102.13050v2).
Covering dimension, Minkowski outer content, and the Hausdorff-dimension comparison live in
`Papers.«arxiv-2102.13050».MinkowskiOuterContent`.

## Main declarations

* `euclideanProdEquiv`, `euclideanProdSet`, `IsProductSummable`, `IsProductSummableAll`,
  `not_isProductSummableAll_of_empty_const`
* `ballCoverNumber`, `exists_finset_closedBall_cover_card_eq_ballCoverNumber`
* `minkowskiLogRatio`, `upperMinkowskiDim`, `lowerMinkowskiDim`, `HasMinkowskiDim`, `minkowskiDim`,
  `hasFiniteUpperBoxDim_of_isBounded_euclidean`, `exists_bound_minkowskiLogRatio`,
  `ennreal_ofReal_upperMinkowskiDim_eq_upperBoxDim`, `upperMinkowskiDim_eq_realUpperBoxDim`,
  `ennreal_ofReal_lowerMinkowskiDim_eq_lowerBoxDim`

## Source correspondence

* `main.tex` (arXiv:2102.13050v2):
  - Section 1, Definition 1.1 (lines 176–178): `euclideanProdEquiv`, `euclideanProdSet`,
    `IsProductSummable`, `IsProductSummableAll`, `not_isProductSummableAll_of_empty_const`
  - Section 2, Definition 2.1 (`\label{coveringnum}`, lines 199–203) and Definition 2.2
    (`\label{mink}`, lines 204–210): `ballCoverNumber`, `minkowskiLogRatio`, `upperMinkowskiDim`,
    `lowerMinkowskiDim`, `HasMinkowskiDim`, `minkowskiDim`
-/

@[expose] public section

namespace Papers.arxiv_2102_13050

open Bornology Filter MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal Topology

/-! ### Euclidean Concatenation and Product-Summability -/

section ProductSummability

/-- Linear isometric equivalence identifying
`WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))` with
`EuclideanSpace ℝ (Fin (m + n))` via `Fin.append`. -/
noncomputable def euclideanProdEquiv (m n : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (m + n)) where
  toFun p := WithLp.toLp 2 (Fin.append p.ofLp.1.ofLp p.ofLp.2.ofLp)
  invFun z := WithLp.toLp 2 (WithLp.toLp 2 fun i : Fin m ↦ z.ofLp (Fin.castAdd n i),
    WithLp.toLp 2 fun j : Fin n ↦ z.ofLp (Fin.natAdd m j))
  left_inv p := by
    apply WithLp.ofLp_injective 2; ext1 <;> apply WithLp.ofLp_injective 2 <;> ext i
    · exact Fin.append_left p.ofLp.1.ofLp p.ofLp.2.ofLp i
    · exact Fin.append_right p.ofLp.1.ofLp p.ofLp.2.ofLp i
  right_inv z := by
    apply WithLp.ofLp_injective 2; ext k
    exact congrFun (Fin.append_castAdd_natAdd (f := z.ofLp)) k
  map_add' p q := by
    apply WithLp.ofLp_injective 2; ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · change Fin.append (p + q).ofLp.1.ofLp (p + q).ofLp.2.ofLp (Fin.castAdd n i) =
        Fin.append p.ofLp.1.ofLp p.ofLp.2.ofLp (Fin.castAdd n i) +
          Fin.append q.ofLp.1.ofLp q.ofLp.2.ofLp (Fin.castAdd n i)
      simp only [Fin.append_left]; rfl
    · change Fin.append (p + q).ofLp.1.ofLp (p + q).ofLp.2.ofLp (Fin.natAdd m j) =
        Fin.append p.ofLp.1.ofLp p.ofLp.2.ofLp (Fin.natAdd m j) +
          Fin.append q.ofLp.1.ofLp q.ofLp.2.ofLp (Fin.natAdd m j)
      simp only [Fin.append_right]; rfl
  map_smul' c p := by
    apply WithLp.ofLp_injective 2; ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · change Fin.append (c • p).ofLp.1.ofLp (c • p).ofLp.2.ofLp (Fin.castAdd n i) =
        c • Fin.append p.ofLp.1.ofLp p.ofLp.2.ofLp (Fin.castAdd n i)
      simp only [Fin.append_left]; rfl
    · change Fin.append (c • p).ofLp.1.ofLp (c • p).ofLp.2.ofLp (Fin.natAdd m j) =
        c • Fin.append p.ofLp.1.ofLp p.ofLp.2.ofLp (Fin.natAdd m j)
      simp only [Fin.append_right]; rfl
  norm_map' p := by
    rw [EuclideanSpace.norm_eq, WithLp.prod_norm_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    congr 1; rw [Fin.sum_univ_add]; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖Fin.append p.ofLp.1.ofLp p.ofLp.2.ofLp (Fin.castAdd n i)‖ ^ 2 = ‖p.ofLp.1 i‖ ^ 2
      simp only [Fin.append_left]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ‖Fin.append p.ofLp.1.ofLp p.ofLp.2.ofLp (Fin.natAdd m j)‖ ^ 2 = ‖p.ofLp.2 j‖ ^ 2
      simp only [Fin.append_right]

/-- Pointwise evaluation formula for `euclideanProdEquiv`. -/
theorem euclideanProdEquiv_apply (m n : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))) :
    euclideanProdEquiv m n p = WithLp.toLp 2 (Fin.append p.ofLp.1.ofLp p.ofLp.2.ofLp) := rfl

@[simp] theorem euclideanProdEquiv_apply_castAdd {m n : ℕ}
    (p : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))) (i : Fin m) :
    euclideanProdEquiv m n p (Fin.castAdd n i) = p.ofLp.1 i := by
  rw [euclideanProdEquiv_apply]; exact Fin.append_left p.ofLp.1.ofLp p.ofLp.2.ofLp i

@[simp] theorem euclideanProdEquiv_apply_natAdd {m n : ℕ}
    (p : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))) (j : Fin n) :
    euclideanProdEquiv m n p (Fin.natAdd m j) = p.ofLp.2 j := by
  rw [euclideanProdEquiv_apply]; exact Fin.append_right p.ofLp.1.ofLp p.ofLp.2.ofLp j

@[simp] theorem euclideanProdEquiv_symm_apply {m n : ℕ} (z : EuclideanSpace ℝ (Fin (m + n))) :
    (euclideanProdEquiv m n).symm z = WithLp.toLp 2
      (WithLp.toLp 2 fun i : Fin m ↦ z.ofLp (Fin.castAdd n i),
        WithLp.toLp 2 fun j : Fin n ↦ z.ofLp (Fin.natAdd m j)) := rfl

/-- Cartesian product `A × B` embedded into `EuclideanSpace ℝ (Fin (m + n))`. -/
def euclideanProdSet {m n : ℕ} (A : Set (EuclideanSpace ℝ (Fin m)))
    (B : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin (m + n))) :=
  {z | (WithLp.toLp 2 fun i ↦ z.ofLp (Fin.castAdd n i)) ∈ A ∧
    (WithLp.toLp 2 fun j ↦ z.ofLp (Fin.natAdd m j)) ∈ B}

/-- Definitional unfolding of `euclideanProdSet`. -/
theorem euclideanProdSet_def {m n : ℕ} (A : Set (EuclideanSpace ℝ (Fin m)))
    (B : Set (EuclideanSpace ℝ (Fin n))) :
    euclideanProdSet A B = {z | (WithLp.toLp 2 fun i ↦ z.ofLp (Fin.castAdd n i)) ∈ A ∧
      (WithLp.toLp 2 fun j ↦ z.ofLp (Fin.natAdd m j)) ∈ B} := rfl

@[simp, grind =] theorem mem_euclideanProdSet_iff {m n : ℕ} {A : Set (EuclideanSpace ℝ (Fin m))}
    {B : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin (m + n))} :
    z ∈ euclideanProdSet A B ↔ (WithLp.toLp 2 fun i ↦ z.ofLp (Fin.castAdd n i)) ∈ A ∧
      (WithLp.toLp 2 fun j ↦ z.ofLp (Fin.natAdd m j)) ∈ B := Iff.rfl

/-- `euclideanProdSet A B` equals the image of `A ×ˢ B` under `WithLp.toLp 2` and
`euclideanProdEquiv m n`. -/
theorem euclideanProdSet_eq_image {m n : ℕ} (A : Set (EuclideanSpace ℝ (Fin m)))
    (B : Set (EuclideanSpace ℝ (Fin n))) :
    euclideanProdSet A B = euclideanProdEquiv m n '' (WithLp.toLp 2 '' (A ×ˢ B)) := by
  ext z; simp only [mem_euclideanProdSet_iff, Set.mem_image, Set.mem_prod, Prod.exists]
  constructor
  · rintro ⟨hzA, hzB⟩
    exact ⟨WithLp.toLp 2 (WithLp.toLp 2 fun i ↦ z.ofLp (Fin.castAdd n i),
      WithLp.toLp 2 fun j ↦ z.ofLp (Fin.natAdd m j)), ⟨_, _, ⟨hzA, hzB⟩, rfl⟩,
      (euclideanProdEquiv m n).right_inv z⟩
  · rintro ⟨_, ⟨a, b, ⟨ha, hb⟩, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · convert ha using 2; ext i; exact euclideanProdEquiv_apply_castAdd (WithLp.toLp 2 (a, b)) i
    · convert hb using 2; ext j; exact euclideanProdEquiv_apply_natAdd (WithLp.toLp 2 (a, b)) j

/-- Boundedness is preserved under `euclideanProdSet`. -/
theorem isBounded_euclideanProdSet {m n : ℕ} {A : Set (EuclideanSpace ℝ (Fin m))}
    {B : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A)
    (hB : Bornology.IsBounded B) : Bornology.IsBounded (euclideanProdSet A B) := by
  rw [Metric.isBounded_iff] at hA hB ⊢
  obtain ⟨D₁, hD₁⟩ := hA; obtain ⟨D₂, hD₂⟩ := hB
  refine ⟨max D₁ 0 + max D₂ 0, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have h1 : dist ((euclideanProdEquiv m n).symm z₁).fst ((euclideanProdEquiv m n).symm z₂).fst ≤
      max D₁ 0 := (hD₁ hz₁.1 hz₂.1).trans (le_max_left _ _)
  have h2 : dist ((euclideanProdEquiv m n).symm z₁).snd ((euclideanProdEquiv m n).symm z₂).snd ≤
      max D₂ 0 := (hD₂ hz₁.2 hz₂.2).trans (le_max_left _ _)
  rw [← ((euclideanProdEquiv m n).symm.dist_map z₁ z₂), WithLp.prod_dist_eq_of_L2]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by
    have ha : 0 ≤ dist ((euclideanProdEquiv m n).symm z₁).fst
      ((euclideanProdEquiv m n).symm z₂).fst := dist_nonneg
    have hb : 0 ≤ dist ((euclideanProdEquiv m n).symm z₁).snd
      ((euclideanProdEquiv m n).symm z₂).snd := dist_nonneg
    nlinarith⟩

/-- Nonemptiness is preserved under `euclideanProdSet`. -/
theorem nonempty_euclideanProdSet {m n : ℕ} {A : Set (EuclideanSpace ℝ (Fin m))}
    {B : Set (EuclideanSpace ℝ (Fin n))} (hA : A.Nonempty) (hB : B.Nonempty) :
    (euclideanProdSet A B).Nonempty := by
  obtain ⟨a, ha⟩ := hA; obtain ⟨b, hb⟩ := hB; rw [euclideanProdSet_eq_image]
  exact ⟨euclideanProdEquiv m n (WithLp.toLp 2 (a, b)),
    mem_image_of_mem _ (mem_image_of_mem _ ⟨ha, hb⟩)⟩

@[simp] theorem euclideanProdSet_empty_left {m n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n))) :
    euclideanProdSet (∅ : Set (EuclideanSpace ℝ (Fin m))) B = ∅ := by ext; simp

@[simp] theorem euclideanProdSet_empty_right {m n : ℕ} (A : Set (EuclideanSpace ℝ (Fin m))) :
    euclideanProdSet A (∅ : Set (EuclideanSpace ℝ (Fin n))) = ∅ := by ext; simp

/- Nonempty bounded sets form the standard domain for Cartesian-product dimension additivity,
since `A × ∅ = ∅` would force `f(∅) + f(B) = f(∅)`. -/

/-- Product-summability over nonempty bounded Euclidean subsets across all ambient dimensions. -/
def IsProductSummable {R : Type*} [Add R]
    (f : ∀ k : ℕ, Set (EuclideanSpace ℝ (Fin k)) → R) : Prop :=
  ∀ ⦃m n : ℕ⦄ ⦃A : Set (EuclideanSpace ℝ (Fin m))⦄ ⦃B : Set (EuclideanSpace ℝ (Fin n))⦄,
    Bornology.IsBounded A → Bornology.IsBounded B → A.Nonempty → B.Nonempty →
      f m A + f n B = f (m + n) (euclideanProdSet A B)

/-- Definitional unfolding of `IsProductSummable`. -/
theorem isProductSummable_def {R : Type*} [Add R]
    (f : ∀ k : ℕ, Set (EuclideanSpace ℝ (Fin k)) → R) :
    IsProductSummable f =
      (∀ ⦃m n : ℕ⦄ ⦃A : Set (EuclideanSpace ℝ (Fin m))⦄ ⦃B : Set (EuclideanSpace ℝ (Fin n))⦄,
        Bornology.IsBounded A → Bornology.IsBounded B → A.Nonempty → B.Nonempty →
          f m A + f n B = f (m + n) (euclideanProdSet A B)) := rfl

@[simp, grind =] theorem isProductSummable_iff {R : Type*} [Add R]
    (f : ∀ k : ℕ, Set (EuclideanSpace ℝ (Fin k)) → R) :
    IsProductSummable f ↔
      ∀ ⦃m n : ℕ⦄ ⦃A : Set (EuclideanSpace ℝ (Fin m))⦄ ⦃B : Set (EuclideanSpace ℝ (Fin n))⦄,
        Bornology.IsBounded A → Bornology.IsBounded B → A.Nonempty → B.Nonempty →
          f m A + f n B = f (m + n) (euclideanProdSet A B) := Iff.rfl

/-- Unconditional product-summability quantifying over all bounded Euclidean subsets including `∅`.
-/
def IsProductSummableAll {R : Type*} [Add R]
    (f : ∀ k : ℕ, Set (EuclideanSpace ℝ (Fin k)) → R) : Prop :=
  ∀ ⦃m n : ℕ⦄ ⦃A : Set (EuclideanSpace ℝ (Fin m))⦄ ⦃B : Set (EuclideanSpace ℝ (Fin n))⦄,
    Bornology.IsBounded A → Bornology.IsBounded B →
      f m A + f n B = f (m + n) (euclideanProdSet A B)

/-- Definitional unfolding of `IsProductSummableAll`. -/
theorem isProductSummableAll_def {R : Type*} [Add R]
    (f : ∀ k : ℕ, Set (EuclideanSpace ℝ (Fin k)) → R) :
    IsProductSummableAll f =
      (∀ ⦃m n : ℕ⦄ ⦃A : Set (EuclideanSpace ℝ (Fin m))⦄ ⦃B : Set (EuclideanSpace ℝ (Fin n))⦄,
        Bornology.IsBounded A → Bornology.IsBounded B →
          f m A + f n B = f (m + n) (euclideanProdSet A B)) := rfl

@[simp, grind =] theorem isProductSummableAll_iff {R : Type*} [Add R]
    (f : ∀ k : ℕ, Set (EuclideanSpace ℝ (Fin k)) → R) :
    IsProductSummableAll f ↔
      ∀ ⦃m n : ℕ⦄ ⦃A : Set (EuclideanSpace ℝ (Fin m))⦄ ⦃B : Set (EuclideanSpace ℝ (Fin n))⦄,
        Bornology.IsBounded A → Bornology.IsBounded B →
          f m A + f n B = f (m + n) (euclideanProdSet A B) := Iff.rfl

private lemma isBounded_euclideanUnitInterval :
    Bornology.IsBounded {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1} := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1)))
    (r := 1)).subset fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_one.mpr ?_
  simp only [Fin.sum_univ_one, Real.norm_of_nonneg hx.1]; nlinarith [hx.1, hx.2]

/-- Any real-valued set function assigning a constant value `c` to `∅` across all dimensions and
a nonzero value to `[0, 1] ⊆ ℝ¹` cannot satisfy `IsProductSummableAll`. -/
theorem not_isProductSummableAll_of_empty_const
    (f : ∀ k : ℕ, Set (EuclideanSpace ℝ (Fin k)) → ℝ) {c : ℝ}
    (hc : ∀ k : ℕ, f k ∅ = c)
    (h1 : f 1 {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1} ≠ 0) :
    ¬ IsProductSummableAll f := fun hf ↦ by
  have heq := hf (m := 0) (n := 1) (A := ∅)
    (B := {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1})
    isBounded_empty isBounded_euclideanUnitInterval
  rw [euclideanProdSet_empty_left, hc 0, hc (0 + 1)] at heq
  exact h1 (by linarith)

end ProductSummability

/-! ### Ball Covering Number -/

section CoveringNumber

variable {X : Type*} [PseudoMetricSpace X]

private lemma externalCoveringNumber_ne_top_of_totallyBounded {A : Set X} (hA : TotallyBounded A)
    {ε : ℝ} (hε : 0 < ε) : Metric.externalCoveringNumber (Real.toNNReal ε) A ≠ ⊤ := by
  obtain ⟨N, -, hN_fin, hN_cov⟩ :=
    Metric.exists_finite_isCover_of_totallyBounded (Real.toNNReal_pos.mpr hε).ne' hA
  exact ne_top_of_le_ne_top hN_fin.encard_lt_top.ne hN_cov.externalCoveringNumber_le_encard

/-- Minimum number of closed balls of radius `ε` in `X` needed to cover `A`. -/
noncomputable def ballCoverNumber (A : Set X) (ε : ℝ) : ℕ :=
  (Metric.externalCoveringNumber (Real.toNNReal ε) A).toNat

/-- Definitional unfolding of `ballCoverNumber`. -/
theorem ballCoverNumber_def (A : Set X) (ε : ℝ) :
    ballCoverNumber A ε = (Metric.externalCoveringNumber (Real.toNNReal ε) A).toNat := rfl

@[simp] theorem ballCoverNumber_empty (ε : ℝ) : ballCoverNumber (∅ : Set X) ε = 0 := by
  simp [ballCoverNumber_def]

/-- A nonempty totally bounded set requires at least one ball of positive radius `ε` to cover it.
-/
theorem ballCoverNumber_pos_of_nonempty {A : Set X} (hA : TotallyBounded A) (hne : A.Nonempty)
    {ε : ℝ} (hε : 0 < ε) : 0 < ballCoverNumber A ε := by
  have hfin := externalCoveringNumber_ne_top_of_totallyBounded hA hε
  have hpos : 0 < Metric.externalCoveringNumber (Real.toNNReal ε) A :=
    Metric.externalCoveringNumber_pos_iff.mpr hne
  rw [← ENat.natCast_toNat hfin] at hpos; rw [ballCoverNumber_def]; exact Nat.cast_pos.mp hpos

/-- Antitonicity of `ballCoverNumber` in the radius on totally bounded sets. -/
theorem ballCoverNumber_anti {A : Set X} (hA : TotallyBounded A) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁)
    (hε : ε₁ ≤ ε₂) : ballCoverNumber A ε₂ ≤ ballCoverNumber A ε₁ :=
  ENat.toNat_le_toNat (Metric.externalCoveringNumber_anti (Real.toNNReal_le_toNNReal hε))
    (externalCoveringNumber_ne_top_of_totallyBounded hA hε₁)

/-- For totally bounded `A` and `ε > 0`, `A` is covered by `ballCoverNumber A ε` closed balls of
radius `ε` and by no fewer. -/
theorem exists_finset_closedBall_cover_card_eq_ballCoverNumber {A : Set X} (hA : TotallyBounded A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Finset X, C.card = ballCoverNumber A ε ∧
      A ⊆ ⋃ x ∈ C, Metric.closedBall x ε ∧
      ∀ D : Finset X, A ⊆ ⋃ x ∈ D, Metric.closedBall x ε → ballCoverNumber A ε ≤ D.card := by
  have hfin := externalCoveringNumber_ne_top_of_totallyBounded hA hε
  have hε_coe : (Real.toNNReal ε : ℝ) = ε := Real.coe_toNNReal ε hε.le
  have hne : Nonempty {C : Set X // Metric.IsCover (Real.toNNReal ε) A C} := by
    obtain ⟨N, -, _, hNc⟩ :=
      Metric.exists_finite_isCover_of_totallyBounded (Real.toNNReal_pos.mpr hε).ne' hA
    exact ⟨⟨N, hNc⟩⟩
  obtain ⟨C, hC⟩ := ENat.exists_eq_iInf
    (fun C : {C : Set X // Metric.IsCover (Real.toNNReal ε) A C} ↦ (C : Set X).encard)
  have hC_eq : (C : Set X).encard = Metric.externalCoveringNumber (Real.toNNReal ε) A := by
    rw [hC, Metric.externalCoveringNumber, iInf_subtype]
  have hC_fin : (C : Set X).Finite := Set.encard_lt_top_iff.mp (hC_eq ▸ hfin.lt_top)
  refine ⟨hC_fin.toFinset, ?_, ?_, ?_⟩
  · rw [← ENat.natCast_inj, ← Set.encard_coe_eq_coe_finsetCard, hC_fin.coe_toFinset, hC_eq,
      ballCoverNumber_def, ENat.natCast_toNat hfin]
  · simpa only [hε_coe, hC_fin.mem_toFinset] using
      Metric.isCover_iff_subset_iUnion_closedBall.mp C.2
  · intro D hD
    have hD_cov : Metric.IsCover (Real.toNNReal ε) A (D : Set X) :=
      Metric.isCover_iff_subset_iUnion_closedBall.mpr fun x hx ↦ by
        obtain ⟨y, hyD, hxy⟩ := Set.mem_iUnion₂.mp (hD hx)
        exact Set.mem_iUnion₂.mpr ⟨y, Finset.mem_coe.mpr hyD, by simpa only [hε_coe] using hxy⟩
    have hle := hD_cov.externalCoveringNumber_le_encard
    rw [Set.encard_coe_eq_coe_finsetCard] at hle
    exact (ENat.toNat_le_toNat hle (ENat.natCast_ne_top D.card)).trans_eq
      (ENat.toNat_natCast D.card)

end CoveringNumber

/-! ### Upper, Lower, and Standard Minkowski Dimension and Bridge to Box Dimension -/

section MinkowskiDimension

section GeneralMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Logarithmic covering-number ratio `log (ballCoverNumber A ε) / log (1 / ε)`. -/
noncomputable def minkowskiLogRatio (A : Set X) (ε : ℝ) : ℝ :=
  Real.log (ballCoverNumber A ε : ℝ) / Real.log (1 / ε)

/-- Definitional unfolding of `minkowskiLogRatio`. -/
theorem minkowskiLogRatio_def (A : Set X) (ε : ℝ) :
    minkowskiLogRatio A ε = Real.log (ballCoverNumber A ε : ℝ) / Real.log (1 / ε) := rfl

private lemma minkowskiLogRatio_eq_div_neg_log (A : Set X) (ε : ℝ) :
    minkowskiLogRatio A ε = Real.log (ballCoverNumber A ε : ℝ) / (-Real.log ε) := by
  rw [minkowskiLogRatio_def, one_div, Real.log_inv]

/-- The upper Minkowski dimension `Filter.limsup (minkowskiLogRatio A) (𝓝[>] 0)`. -/
noncomputable def upperMinkowskiDim (A : Set X) : ℝ := Filter.limsup (minkowskiLogRatio A) (𝓝[>] 0)

/-- Definitional unfolding of `upperMinkowskiDim`. -/
theorem upperMinkowskiDim_def (A : Set X) :
    upperMinkowskiDim A = Filter.limsup (minkowskiLogRatio A) (𝓝[>] 0) := rfl

/-- The lower Minkowski dimension `Filter.liminf (minkowskiLogRatio A) (𝓝[>] 0)`. -/
noncomputable def lowerMinkowskiDim (A : Set X) : ℝ := Filter.liminf (minkowskiLogRatio A) (𝓝[>] 0)

/-- Definitional unfolding of `lowerMinkowskiDim`. -/
theorem lowerMinkowskiDim_def (A : Set X) :
    lowerMinkowskiDim A = Filter.liminf (minkowskiLogRatio A) (𝓝[>] 0) := rfl

/-- Predicate expressing that the standard Minkowski dimension limit exists and equals `d`. -/
def HasMinkowskiDim (A : Set X) (d : ℝ) : Prop :=
  Filter.Tendsto (minkowskiLogRatio A) (𝓝[>] 0) (𝓝 d)

/-- Definitional unfolding of `HasMinkowskiDim`. -/
theorem hasMinkowskiDim_def (A : Set X) (d : ℝ) :
    HasMinkowskiDim A d = Filter.Tendsto (minkowskiLogRatio A) (𝓝[>] 0) (𝓝 d) := rfl

@[simp, grind =] theorem hasMinkowskiDim_iff (A : Set X) (d : ℝ) :
    HasMinkowskiDim A d ↔ Filter.Tendsto (minkowskiLogRatio A) (𝓝[>] 0) (𝓝 d) := Iff.rfl

/-- The standard Minkowski dimension `limUnder (𝓝[>] 0) (minkowskiLogRatio A)`. -/
noncomputable def minkowskiDim (A : Set X) : ℝ := limUnder (𝓝[>] 0) (minkowskiLogRatio A)

/-- Definitional unfolding of `minkowskiDim`. -/
theorem minkowskiDim_def (A : Set X) :
    minkowskiDim A = limUnder (𝓝[>] 0) (minkowskiLogRatio A) := rfl

/-- When `HasMinkowskiDim A d` holds, `minkowskiDim A = d`. -/
theorem HasMinkowskiDim.minkowskiDim_eq {A : Set X} {d : ℝ} (h : HasMinkowskiDim A d) :
    minkowskiDim A = d := h.limUnder_eq

/-- When `HasMinkowskiDim A d` holds, `upperMinkowskiDim A = d`. -/
theorem HasMinkowskiDim.upperMinkowskiDim_eq {A : Set X} {d : ℝ} (h : HasMinkowskiDim A d) :
    upperMinkowskiDim A = d := h.limsup_eq

/-- When `HasMinkowskiDim A d` holds, `lowerMinkowskiDim A = d`. -/
theorem HasMinkowskiDim.lowerMinkowskiDim_eq {A : Set X} {d : ℝ} (h : HasMinkowskiDim A d) :
    lowerMinkowskiDim A = d := h.liminf_eq

/-- If `minkowskiLogRatio A` is bounded on `(0, δ)` and `lowerMinkowskiDim A =
upperMinkowskiDim A`, then `HasMinkowskiDim A (upperMinkowskiDim A)`. -/
theorem hasMinkowskiDim_of_lower_eq_upper {A : Set X} {δ : ℝ} (hδ : 0 < δ)
    (hbdd : ∃ M : ℝ, ∀ ε ∈ Set.Ioo (0 : ℝ) δ, |minkowskiLogRatio A ε| ≤ M)
    (heq : lowerMinkowskiDim A = upperMinkowskiDim A) :
    HasMinkowskiDim A (upperMinkowskiDim A) := by
  obtain ⟨M, hM⟩ := hbdd
  exact tendsto_of_liminf_eq_limsup heq rfl
    (Filter.isBoundedUnder_of_eventually_le (a := M) <|
      Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun ε hε ↦ (le_abs_self _).trans (hM ε hε))
    (Filter.isBoundedUnder_of_eventually_ge (a := -M) <|
      Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun ε hε ↦ neg_le_of_abs_le (hM ε hε))

private lemma log_natCast_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · exact Real.log_nonneg (by exact_mod_cast h)

private lemma log_natCast_mono {m n : ℕ} (h : m ≤ n) : Real.log (m : ℝ) ≤ Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using log_natCast_nonneg n
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

private lemma ballCoverNumber_le_rpow_of_ratio_lt {A : Set X} {ε α : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (h : minkowskiLogRatio A ε < α) :
    (ballCoverNumber A ε : ℝ) ≤ (1 / ε) ^ α := by
  rcases Nat.eq_zero_or_pos (ballCoverNumber A ε) with h0 | hpos
  · rw [h0, Nat.cast_zero]; exact Real.rpow_nonneg (one_div_pos.mpr hε0).le α
  · have hlog_pos : 0 < Real.log (1 / ε) := by
      rw [one_div, Real.log_inv]; exact neg_pos.mpr (Real.log_neg hε0 hε1)
    rw [minkowskiLogRatio_def, div_lt_iff₀ hlog_pos] at h
    have hexp := Real.exp_lt_exp.mpr h
    rw [Real.exp_log (by exact_mod_cast hpos), mul_comm,
      ← Real.rpow_def_of_pos (one_div_pos.mpr hε0) α] at hexp
    exact hexp.le

private lemma rpow_lt_ballCoverNumber_of_lt_ratio {A : Set X} (hA : TotallyBounded A)
    (hne : A.Nonempty) {ε α : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (h : α < minkowskiLogRatio A ε) :
    (1 / ε) ^ α ≤ (ballCoverNumber A ε : ℝ) := by
  have hlog_pos : 0 < Real.log (1 / ε) := by
    rw [one_div, Real.log_inv]; exact neg_pos.mpr (Real.log_neg hε0 hε1)
  have hpos : 0 < (ballCoverNumber A ε : ℝ) := by
    exact_mod_cast ballCoverNumber_pos_of_nonempty hA hne hε0
  rw [minkowskiLogRatio_def, lt_div_iff₀ hlog_pos] at h
  have hexp := Real.exp_lt_exp.mpr h
  rw [Real.exp_log hpos, mul_comm, ← Real.rpow_def_of_pos (one_div_pos.mpr hε0) α] at hexp
  exact hexp.le

private lemma coveringNumber_le_ballCoverNumber {A : Set X} (hA : TotallyBounded A)
    {ε : ℝ} (hε : 0 < ε) :
    Metric.coveringNumber (Real.toNNReal (2 * ε)) A ≤ (ballCoverNumber A ε : ℕ∞) := by
  rw [ballCoverNumber_def,
    ENat.natCast_toNat (externalCoveringNumber_ne_top_of_totallyBounded hA hε),
    Real.toNNReal_mul zero_le_two, show Real.toNNReal 2 = (2 : ℝ≥0) by ext; simp]
  exact Metric.coveringNumber_two_mul_le_externalCoveringNumber (Real.toNNReal ε) A

private lemma ballCoverNumber_le_packingNumber {A : Set X} (hA : TotallyBounded A)
    {ε : ℝ} (hε : 0 < ε) :
    (ballCoverNumber A ε : ℕ∞) ≤ Metric.packingNumber (Real.toNNReal (1 * ε)) A := by
  rw [ballCoverNumber_def,
    ENat.natCast_toNat (externalCoveringNumber_ne_top_of_totallyBounded hA hε), one_mul]
  exact (Metric.externalCoveringNumber_le_coveringNumber (Real.toNNReal ε) A).trans
    (Metric.coveringNumber_le_packingNumber (Real.toNNReal ε) A)

private lemma upperBoxDim_eq_limsup_ofReal_minkowskiLogRatio {A : Set X}
    (hA : Metric.HasFiniteUpperBoxDim A) :
    Metric.upperBoxDim A =
      Filter.limsup (fun ρ : ℝ ↦ ENNReal.ofReal (minkowskiLogRatio A ρ)) (𝓝[>] 0) :=
  (Metric.upperBoxDim_eq_limsup_log_div_neg_log hA.totallyBounded.isBounded one_pos two_pos one_pos
    (fun ρ hρ ↦ coveringNumber_le_ballCoverNumber hA.totallyBounded hρ.1)
    (fun ρ hρ ↦ ballCoverNumber_le_packingNumber hA.totallyBounded hρ.1)).trans
    (Filter.limsup_congr (Filter.Eventually.of_forall fun ρ ↦
      by rw [minkowskiLogRatio_eq_div_neg_log A ρ]))

/-- For `A` with `Metric.HasFiniteUpperBoxDim A`, `minkowskiLogRatio A` is bounded in
`[0, M]` on `Set.Ioo (0 : ℝ) (1 / 2)`. -/
theorem exists_bound_minkowskiLogRatio {A : Set X} (hA : Metric.HasFiniteUpperBoxDim A) :
    ∃ M : ℝ, ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      0 ≤ minkowskiLogRatio A ε ∧ minkowskiLogRatio A ε ≤ M := by
  have hlt_top := Metric.hasFiniteUpperBoxDim_iff_upperBoxDim_lt_top.mp hA
  let B₀ : ℝ := (Metric.upperBoxDim A).toReal + 1
  have hlt_B₀ : Filter.limsup (fun ρ : ℝ ↦ ENNReal.ofReal (minkowskiLogRatio A ρ)) (𝓝[>] 0) <
      ENNReal.ofReal B₀ := by
    rw [← upperBoxDim_eq_limsup_ofReal_minkowskiLogRatio hA, ← ENNReal.ofReal_toReal hlt_top.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one _)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp
    (Filter.eventually_lt_of_limsup_lt hlt_B₀ (by isBoundedDefault))
  let δ : ℝ := min δ₀ (1 / 4)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by norm_num)
  refine ⟨max B₀ (Real.log (ballCoverNumber A δ : ℝ) / Real.log 2), fun ε hε ↦ ⟨?_, ?_⟩⟩
  · rw [minkowskiLogRatio_eq_div_neg_log]
    exact div_nonneg (log_natCast_nonneg _)
      (neg_pos.mpr (Real.log_neg hε.1 (hε.2.trans (by norm_num)))).le
  · rcases lt_or_ge ε δ with hlt | hge
    · have hlt_enn := hδ₀ ⟨hε.1, hlt.trans_le (min_le_left _ _)⟩
      have hlt_real : minkowskiLogRatio A ε < B₀ := by
        by_contra! hle; exact (ENNReal.ofReal_le_ofReal hle).not_gt hlt_enn
      exact hlt_real.le.trans (le_max_left _ _)
    · have hlog_div : Real.log 2 ≤ Real.log (1 / ε) :=
        Real.log_le_log two_pos ((le_one_div two_pos hε.1).mpr hε.2.le)
      have hdiv_le : minkowskiLogRatio A ε ≤
          Real.log (ballCoverNumber A δ : ℝ) / Real.log (1 / ε) :=
        div_le_div_of_nonneg_right
          (log_natCast_mono (ballCoverNumber_anti hA.totallyBounded hδ_pos hge))
          ((Real.log_pos one_lt_two).trans_le hlog_div).le
      exact (hdiv_le.trans (div_le_div_of_nonneg_left (log_natCast_nonneg _)
        (Real.log_pos one_lt_two) hlog_div)).trans (le_max_right _ _)

private lemma minkowskiLogRatio_bdd {A : Set X} (hA : Metric.HasFiniteUpperBoxDim A) :
    ∃ M : ℝ, Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (minkowskiLogRatio A) ∧
      Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] 0) (minkowskiLogRatio A) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ minkowskiLogRatio A ε ∧ minkowskiLogRatio A ε ≤ M) := by
  obtain ⟨M, hM⟩ := exists_bound_minkowskiLogRatio hA
  have hev := Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) hM
  exact ⟨M, Filter.isBoundedUnder_of_eventually_le (a := M) (hev.mono fun _ h ↦ h.2),
    Filter.isBoundedUnder_of_eventually_ge (a := 0) (hev.mono fun _ h ↦ h.1), hev⟩

/-- For `A` with `Metric.HasFiniteUpperBoxDim A`, `ENNReal.ofReal (upperMinkowskiDim A) =
Metric.upperBoxDim A`. -/
theorem ennreal_ofReal_upperMinkowskiDim_eq_upperBoxDim {A : Set X}
    (hA : Metric.HasFiniteUpperBoxDim A) :
    ENNReal.ofReal (upperMinkowskiDim A) = Metric.upperBoxDim A := by
  obtain ⟨_, hle, hge, _⟩ := minkowskiLogRatio_bdd hA
  rw [upperMinkowskiDim_def, ENNReal.ofReal_limsup hge.isCoboundedUnder_le hle,
    upperBoxDim_eq_limsup_ofReal_minkowskiLogRatio hA]

/-- For `A` with `Metric.HasFiniteUpperBoxDim A`, `upperMinkowskiDim A =
Metric.realUpperBoxDim A`. -/
theorem upperMinkowskiDim_eq_realUpperBoxDim {A : Set X} (hA : Metric.HasFiniteUpperBoxDim A) :
    upperMinkowskiDim A = Metric.realUpperBoxDim A := by
  obtain ⟨_, hle, _, hev⟩ := minkowskiLogRatio_bdd hA
  have h0 : 0 ≤ upperMinkowskiDim A :=
    Filter.le_limsup_of_frequently_le (hev.mono fun _ h ↦ h.1).frequently hle
  rw [Metric.realUpperBoxDim_eq_toReal_upperBoxDim hA,
    ← ennreal_ofReal_upperMinkowskiDim_eq_upperBoxDim hA, ENNReal.toReal_ofReal h0]

/-- For `A` with `Metric.HasFiniteUpperBoxDim A`, `ENNReal.ofReal (lowerMinkowskiDim A) =
Metric.lowerBoxDim A`. -/
theorem ennreal_ofReal_lowerMinkowskiDim_eq_lowerBoxDim {A : Set X}
    (hA : Metric.HasFiniteUpperBoxDim A) :
    ENNReal.ofReal (lowerMinkowskiDim A) = Metric.lowerBoxDim A := by
  obtain ⟨M, _, _, hev⟩ := minkowskiLogRatio_bdd hA
  have hlim := ENNReal.liminf_toReal_eq ENNReal.ofReal_ne_top
    (hev.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h.2)
  have hcongr :
      Filter.liminf (fun ε ↦ (ENNReal.ofReal (minkowskiLogRatio A ε)).toReal) (𝓝[>] 0) =
        lowerMinkowskiDim A := Filter.liminf_congr (hev.mono fun _ h ↦ ENNReal.toReal_ofReal h.1)
  have hlow_eq :
      Metric.lowerBoxDim A =
        Filter.liminf (fun ρ : ℝ ↦ ENNReal.ofReal (minkowskiLogRatio A ρ)) (𝓝[>] 0) :=
    (Metric.lowerBoxDim_eq_liminf_log_div_neg_log hA.totallyBounded.isBounded
      one_pos two_pos one_pos
      (fun ρ hρ ↦ coveringNumber_le_ballCoverNumber hA.totallyBounded hρ.1)
      (fun ρ hρ ↦ ballCoverNumber_le_packingNumber hA.totallyBounded hρ.1)).trans
      (Filter.liminf_congr (Filter.Eventually.of_forall fun ρ ↦
        by rw [minkowskiLogRatio_eq_div_neg_log A ρ]))
  have hlt := (Metric.lowerBoxDim_le_upperBoxDim A).trans_lt
    (Metric.hasFiniteUpperBoxDim_iff_upperBoxDim_lt_top.mp hA)
  rw [← hcongr, hlim, ← hlow_eq, ENNReal.ofReal_toReal hlt.ne]

/-- Nonnegativity of `lowerMinkowskiDim` under `Metric.HasFiniteUpperBoxDim`. -/
theorem lowerMinkowskiDim_nonneg {A : Set X} (hA : Metric.HasFiniteUpperBoxDim A) :
    0 ≤ lowerMinkowskiDim A := by
  obtain ⟨_, hle, _, hev⟩ := minkowskiLogRatio_bdd hA
  exact Filter.le_liminf_of_le hle.isCoboundedUnder_ge (hev.mono fun _ h ↦ h.1)

/-- Inequality `lowerMinkowskiDim A ≤ upperMinkowskiDim A` under `Metric.HasFiniteUpperBoxDim`. -/
theorem lowerMinkowskiDim_le_upperMinkowskiDim {A : Set X} (hA : Metric.HasFiniteUpperBoxDim A) :
    lowerMinkowskiDim A ≤ upperMinkowskiDim A := by
  obtain ⟨_, hle, hge, _⟩ := minkowskiLogRatio_bdd hA
  exact Filter.liminf_le_limsup hle hge

/-- Nonnegativity of `upperMinkowskiDim` under `Metric.HasFiniteUpperBoxDim`. -/
theorem upperMinkowskiDim_nonneg {A : Set X} (hA : Metric.HasFiniteUpperBoxDim A) :
    0 ≤ upperMinkowskiDim A :=
  (lowerMinkowskiDim_nonneg hA).trans (lowerMinkowskiDim_le_upperMinkowskiDim hA)

@[simp] theorem upperMinkowskiDim_empty : upperMinkowskiDim (∅ : Set X) = 0 := by
  have h : minkowskiLogRatio (∅ : Set X) = fun _ ↦ 0 := by ext; simp [minkowskiLogRatio_def]
  rw [upperMinkowskiDim_def, h, limsup_const]

@[simp] theorem lowerMinkowskiDim_empty : lowerMinkowskiDim (∅ : Set X) = 0 := by
  have h : minkowskiLogRatio (∅ : Set X) = fun _ ↦ 0 := by ext; simp [minkowskiLogRatio_def]
  rw [lowerMinkowskiDim_def, h, liminf_const]

/-- The empty set has standard Minkowski dimension `0`. -/
theorem hasMinkowskiDim_empty : HasMinkowskiDim (∅ : Set X) 0 := by
  have h : minkowskiLogRatio (∅ : Set X) = fun _ ↦ 0 := by ext; simp [minkowskiLogRatio_def]
  rw [hasMinkowskiDim_iff, h]; exact tendsto_const_nhds

@[simp] theorem minkowskiDim_empty : minkowskiDim (∅ : Set X) = 0 :=
  hasMinkowskiDim_empty.minkowskiDim_eq

end GeneralMetric

section EuclideanAndReal

private lemma upperBoxDim_euclideanUnitCube_le (n : ℕ) :
    Metric.upperBoxDim {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} ≤ n := by
  let Q : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hQ_fin : Q.Finite :=
      (Set.finite_singleton (0 : EuclideanSpace ℝ (Fin 0))).subset fun x _ ↦
        Set.mem_singleton_iff.mpr (WithLp.ofLp_injective 2 (funext fun i ↦ Fin.elim0 i))
    rw [hQ_fin.upperBoxDim_eq_zero]; simp
  · let C : ℝ≥0 := Real.toNNReal (Real.sqrt n + 1) ^ n
    have hQ_bdd : Bornology.IsBounded Q :=
      (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := Real.sqrt n)).subset
        fun x hx ↦ by
          rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
          refine Real.sqrt_le_sqrt <|
            (Finset.sum_le_sum fun i _ ↦ (?_ : ‖x i‖ ^ 2 ≤ 1)).trans_eq (by simp)
          obtain ⟨hx0, hx1⟩ := hx i
          rw [Real.norm_of_nonneg hx0]; nlinarith
    have hscale : Metric.HasBoxScaling C n Q := by
      refine ⟨hQ_bdd, fun ε hε0 hε1 ↦ ?_⟩
      have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε0
      let m : ℕ := ⌊Real.sqrt n / (2 * (ε : ℝ))⌋₊ + 1
      have hm_pos : 0 < m := Nat.succ_pos _
      have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      let center : (Fin n → Fin m) → EuclideanSpace ℝ (Fin n) := fun j ↦
        WithLp.toLp 2 fun i ↦ ((j i : ℝ) + 1 / 2) / (m : ℝ)
      let S : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image center
      have hS_sub : (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ Q := by
        intro y hy i
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        have hj_lt : (j i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (j i).isLt
        exact ⟨div_nonneg (by positivity) hm_real.le, (div_le_one hm_real).mpr (by linarith)⟩
      have hcov : Metric.IsCover ε Q (S : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [Metric.isCover_iff_subset_iUnion_closedBall]
        intro x hx
        let idx : Fin n → ℕ := fun i ↦ min ⌊x i * (m : ℝ)⌋₊ (m - 1)
        let j : Fin n → Fin m := fun i ↦
          ⟨idx i, lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm_pos zero_lt_one)⟩
        refine mem_iUnion₂.mpr ⟨center j,
          Finset.mem_coe.mpr (Finset.mem_image_of_mem center (Finset.mem_univ j)), ?_⟩
        rw [Metric.mem_closedBall, EuclideanSpace.dist_eq]
        have hcoord : ∀ i : Fin n, dist (x i) (center j i) ^ 2 ≤ (1 / (2 * (m : ℝ))) ^ 2 := by
          intro i
          obtain ⟨hx0, hx1⟩ := hx i
          have hxm_nn : 0 ≤ x i * (m : ℝ) := mul_nonneg hx0 hm_real.le
          have hxm_le : x i * (m : ℝ) ≤ (m : ℝ) := by nlinarith
          have hbounds : (idx i : ℝ) ≤ x i * (m : ℝ) ∧ x i * (m : ℝ) ≤ (idx i : ℝ) + 1 := by
            by_cases hfl : ⌊x i * (m : ℝ)⌋₊ ≤ m - 1
            · rw [show idx i = ⌊x i * (m : ℝ)⌋₊ from min_eq_left hfl]
              exact ⟨Nat.floor_le hxm_nn, (Nat.lt_floor_add_one _).le⟩
            · have hge : (m : ℝ) ≤ ⌊x i * (m : ℝ)⌋₊ := by exact_mod_cast (by omega : m ≤ _)
              rw [show idx i =
                m - 1 from min_eq_right (by omega), Nat.cast_sub hm_pos, Nat.cast_one]
              exact ⟨by linarith [hge.trans (Nat.floor_le hxm_nn)], by linarith⟩
          have hdiff : |x i - center j i| ≤ 1 / (2 * (m : ℝ)) := by
            rw [show x i - center j i = (x i * (m : ℝ) - ((idx i : ℝ) + 1 / 2)) / (m : ℝ) by
              change x i - ((idx i : ℝ) + 1 / 2) / (m : ℝ) = _; field_simp [hm_real.ne'],
              show 1 / (2 * (m : ℝ)) = (1 / 2 : ℝ) / (m : ℝ) by ring, abs_div, abs_of_pos hm_real]
            exact div_le_div_of_nonneg_right
              (abs_le.mpr ⟨by linarith [hbounds.1], by linarith [hbounds.2]⟩) hm_real.le
          rw [Real.dist_eq, sq_abs]
          exact sq_le_sq' (abs_le.mp hdiff).1 (abs_le.mp hdiff).2
        have hsum_le : ∑ i : Fin n, dist (x i) (center j i) ^ 2 ≤
          (n : ℝ) * (1 / (2 * (m : ℝ))) ^ 2 :=
          (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq (by simp)
        have hm_gt : Real.sqrt n / (2 * (ε : ℝ)) < (m : ℝ) := by
          dsimp [m]; exact_mod_cast Nat.lt_floor_add_one _
        calc Real.sqrt (∑ i : Fin n, dist (x i) (center j i) ^ 2)
          _ ≤ Real.sqrt ((n : ℝ) * (1 / (2 * (m : ℝ))) ^ 2) := Real.sqrt_le_sqrt hsum_le
          _ = Real.sqrt n * (1 / (2 * (m : ℝ))) := by
              rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by positivity)]
          _ ≤ (ε : ℝ) := by
              rw [mul_one_div, div_le_iff₀ (by positivity)]
              linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (ε : ℝ))).mp hm_gt]
      have hcov_le : Metric.coveringNumber ε Q ≤ (m ^ n : ℕ) :=
        (hcov.coveringNumber_le_encard hS_sub).trans <|
          (Set.encard_coe_eq_coe_finsetCard S).trans_le
            (Nat.cast_le.mpr (Finset.card_image_le.trans_eq (by simp)))
      have hm_le : (m : ℝ) ≤ (Real.sqrt n + 1) * (ε : ℝ)⁻¹ := by
        have hfl : (⌊Real.sqrt n / (2 * (ε : ℝ))⌋₊ : ℝ) ≤ Real.sqrt n / (2 * (ε : ℝ)) :=
          Nat.floor_le (by positivity)
        have hhalf : Real.sqrt n / (2 * (ε : ℝ)) ≤ Real.sqrt n * (ε : ℝ)⁻¹ := by
          rw [div_eq_mul_inv, mul_inv]; nlinarith [Real.sqrt_nonneg n, inv_nonneg.mpr hε_pos.le]
        have h1_le : (1 : ℝ) ≤ (ε : ℝ)⁻¹ := (one_le_inv₀ hε_pos).mpr (by exact_mod_cast hε1)
        have : (m : ℝ) = (⌊Real.sqrt n / (2 * (ε : ℝ))⌋₊ : ℝ) + 1 := by dsimp [m]; push_cast; rfl
        linarith
      have hpow_le : ((m ^ n : ℕ) : ℝ≥0) ≤ C * ε⁻¹ ^ (n : ℝ) := by
        rw [← NNReal.coe_le_coe]; dsimp [C]; push_cast
        rw [Real.rpow_natCast, max_eq_left (by positivity), ← mul_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le n
      exact (ENat.toENNReal_mono hcov_le).trans <|
        (by simp : ((m ^ n : ℕ) : ℝ≥0∞) = ↑((m ^ n : ℕ) : ℝ≥0)).trans_le
          (ENNReal.coe_le_coe.mpr hpow_le)
    simpa only [ENNReal.coe_natCast] using Metric.upperBoxDim_le_of_hasBoxScaling hscale

/-- Every bounded `A ⊆ EuclideanSpace ℝ (Fin n)` satisfies `Metric.HasFiniteUpperBoxDim A` and
`Metric.upperBoxDim A ≤ n`. -/
theorem hasFiniteUpperBoxDim_and_upperBoxDim_le_euclidean {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A) :
    Metric.HasFiniteUpperBoxDim A ∧ Metric.upperBoxDim A ≤ n := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall 0
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := zero_lt_one.trans_le (le_max_right R 1)
  let Q : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
  let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ R'
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ (2 * R') • y - c
  have hA_sub : A ⊆ f '' Q := fun x hx ↦ by
    have hx_ball : ‖x‖ ≤ R' := (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 1)
    refine ⟨WithLp.toLp 2 fun i ↦ (x i + R') / (2 * R'), fun i ↦ ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := abs_le.mp ((Real.norm_eq_abs (x i) ▸ PiLp.norm_apply_le x i).trans hx_ball)
      exact ⟨div_nonneg (by linarith) (by positivity),
        (div_le_one (by positivity)).mpr (by linarith)⟩
    · apply WithLp.ofLp_injective 2; ext i; have h2R' : 2 * R' ≠ 0 := by positivity
      change 2 * R' * ((x i + R') / (2 * R')) - R' = x i; field_simp [h2R']; ring
  have hf_bi : BiLipschitzOnWith (Real.toNNReal (2 * R')⁻¹) (Real.toNNReal (2 * R')) f Q := by
    refine biLipschitzOnWith_iff_dist.mpr fun y₁ _ y₂ _ ↦ ?_
    have hdist_eq : dist (f y₁) (f y₂) = (2 * R') * dist y₁ y₂ := by
      dsimp [f]; rw [dist_sub_right, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), hdist_eq]
    exact ⟨by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul], le_rfl⟩
  have hdim_le : Metric.upperBoxDim A ≤ n :=
    (Metric.upperBoxDim_mono hA_sub).trans
      (hf_bi.upperBoxDim_image.trans_le (upperBoxDim_euclideanUnitCube_le n))
  exact ⟨Metric.hasFiniteUpperBoxDim_iff_upperBoxDim_lt_top.mpr
    (hdim_le.trans_lt (ENNReal.natCast_lt_top n)), hdim_le⟩

/-- Every bounded subset `A` of `EuclideanSpace ℝ (Fin n)` has finite upper box-counting dimension.
-/
theorem hasFiniteUpperBoxDim_of_isBounded_euclidean {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A) :
    Metric.HasFiniteUpperBoxDim A :=
  (hasFiniteUpperBoxDim_and_upperBoxDim_le_euclidean hA).1

/-- Every bounded subset `A` of `ℝ` has finite upper box-counting dimension and `upperBoxDim A ≤ 1`.
-/
theorem hasFiniteUpperBoxDim_and_upperBoxDim_le_real {A : Set ℝ} (hA : Bornology.IsBounded A) :
    Metric.HasFiniteUpperBoxDim A ∧ Metric.upperBoxDim A ≤ 1 := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall 0
  have hsub : A ⊆ Set.Icc (-R) R := fun x hx ↦ by
    have h := mem_closedBall_zero_iff.mp (hR hx); rwa [Real.norm_eq_abs, abs_le] at h
  have hIcc := Metric.hasFiniteUpperBoxDim_Icc (-R) R
  have hfin : Metric.HasFiniteUpperBoxDim A := hIcc.mono hsub
  have he := (Metric.eUpperBoxDim_mono hsub hIcc.totallyBounded).trans
    (Metric.eUpperBoxDim_Icc_le_one (-R) R)
  rw [Metric.eUpperBoxDim_eq_coe_upperBoxDim hfin.totallyBounded] at he
  exact ⟨hfin, EReal.coe_ennreal_le_coe_ennreal_iff.mp (by simpa using he)⟩

/-- Ambient Euclidean upper bound `upperMinkowskiDim A ≤ n` for bounded `A ⊆ ℝⁿ`. -/
theorem upperMinkowskiDim_le_euclidean {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Bornology.IsBounded A) : upperMinkowskiDim A ≤ n := by
  obtain ⟨hfin, hle⟩ := hasFiniteUpperBoxDim_and_upperBoxDim_le_euclidean hA
  rw [← ennreal_ofReal_upperMinkowskiDim_eq_upperBoxDim hfin, ← ENNReal.ofReal_natCast] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg n)).mp hle

/-- Ambient real-line upper bound `upperMinkowskiDim A ≤ 1` for bounded `A ⊆ ℝ`. -/
theorem upperMinkowskiDim_le_one_real {A : Set ℝ} (hA : Bornology.IsBounded A) :
    upperMinkowskiDim A ≤ 1 := by
  obtain ⟨hfin, hle⟩ := hasFiniteUpperBoxDim_and_upperBoxDim_le_real hA
  rw [← ennreal_ofReal_upperMinkowskiDim_eq_upperBoxDim hfin, ← ENNReal.ofReal_one] at hle
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle

/-- For bounded `A ⊆ ℝⁿ`, `ENNReal.ofReal (upperMinkowskiDim A) = Metric.upperBoxDim A`. -/
theorem ennreal_ofReal_upperMinkowskiDim_eq_upperBoxDim_euclidean {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A) :
    ENNReal.ofReal (upperMinkowskiDim A) = Metric.upperBoxDim A :=
  ennreal_ofReal_upperMinkowskiDim_eq_upperBoxDim (hasFiniteUpperBoxDim_of_isBounded_euclidean hA)

/-- For bounded `A ⊆ ℝⁿ`, `upperMinkowskiDim A = Metric.realUpperBoxDim A`. -/
theorem upperMinkowskiDim_eq_realUpperBoxDim_euclidean {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A) :
    upperMinkowskiDim A = Metric.realUpperBoxDim A :=
  upperMinkowskiDim_eq_realUpperBoxDim (hasFiniteUpperBoxDim_of_isBounded_euclidean hA)

/-- For bounded `A ⊆ ℝⁿ`, `ENNReal.ofReal (lowerMinkowskiDim A) = Metric.lowerBoxDim A`. -/
theorem ennreal_ofReal_lowerMinkowskiDim_eq_lowerBoxDim_euclidean {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A) :
    ENNReal.ofReal (lowerMinkowskiDim A) = Metric.lowerBoxDim A :=
  ennreal_ofReal_lowerMinkowskiDim_eq_lowerBoxDim (hasFiniteUpperBoxDim_of_isBounded_euclidean hA)

/-- For bounded `A ⊆ ℝⁿ`, `minkowskiLogRatio A` is bounded in `[0, M]` on `(0, 1 / 2)`. -/
theorem exists_bound_minkowskiLogRatio_euclidean {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A) :
    ∃ M : ℝ, ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      0 ≤ minkowskiLogRatio A ε ∧ minkowskiLogRatio A ε ≤ M :=
  exists_bound_minkowskiLogRatio (hasFiniteUpperBoxDim_of_isBounded_euclidean hA)

/-- For bounded `A ⊆ ℝⁿ`, `lowerMinkowskiDim A = upperMinkowskiDim A` implies `HasMinkowskiDim`. -/
theorem hasMinkowskiDim_of_lower_eq_upper_euclidean {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A)
    (heq : lowerMinkowskiDim A = upperMinkowskiDim A) :
    HasMinkowskiDim A (upperMinkowskiDim A) := by
  obtain ⟨M, hM⟩ := exists_bound_minkowskiLogRatio_euclidean hA
  exact hasMinkowskiDim_of_lower_eq_upper (δ := 1 / 2) (by norm_num)
    ⟨M, fun ε hε ↦ by rw [abs_of_nonneg (hM ε hε).1]; exact (hM ε hε).2⟩ heq

/-- Every nondegenerate closed interval `[a, b] ⊆ ℝ` has upper Minkowski dimension `1`. -/
theorem upperMinkowskiDim_Icc {a b : ℝ} (hab : a < b) : upperMinkowskiDim (Set.Icc a b) = 1 := by
  rw [upperMinkowskiDim_eq_realUpperBoxDim (Metric.hasFiniteUpperBoxDim_Icc a b),
    Metric.realUpperBoxDim_Icc hab]

/-- The unit interval `[0, 1] ⊆ ℝ` has standard Minkowski dimension `1`. -/
theorem hasMinkowskiDim_Icc_zero_one : HasMinkowskiDim (Set.Icc (0 : ℝ) 1) 1 := by
  have hlow : lowerMinkowskiDim (Set.Icc (0 : ℝ) 1) = 1 := by
    have h1 := ennreal_ofReal_lowerMinkowskiDim_eq_lowerBoxDim (Metric.hasFiniteUpperBoxDim_Icc 0 1)
    rw [Metric.lowerBoxDim_Icc_zero_one] at h1; exact ENNReal.ofReal_eq_one.mp h1
  have hup := upperMinkowskiDim_Icc zero_lt_one
  obtain ⟨M, hM⟩ := exists_bound_minkowskiLogRatio (Metric.hasFiniteUpperBoxDim_Icc 0 1)
  have hhas := hasMinkowskiDim_of_lower_eq_upper (A := Set.Icc (0 : ℝ) 1) (δ := 1 / 2)
    (by norm_num) ⟨M, fun ε hε ↦ by rw [abs_of_nonneg (hM ε hε).1]; exact (hM ε hε).2⟩
    (hlow.trans hup.symm)
  rwa [hup] at hhas

/-- `upperMinkowskiDim` fails `IsProductSummableAll` due to empty-set behavior. -/
theorem not_isProductSummableAll_upperMinkowskiDim :
    ¬ IsProductSummableAll
      (fun k (A : Set (EuclideanSpace ℝ (Fin k))) ↦ upperMinkowskiDim A) := by
  refine not_isProductSummableAll_of_empty_const _ (fun _ ↦ upperMinkowskiDim_empty) ?_
  let I : Set (EuclideanSpace ℝ (Fin 1)) := {x | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1}
  let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
  have hf_img : f '' Set.Icc (0 : ℝ) 1 = I := by
    ext x; simp only [Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq, I]
    refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ht, fun hx ↦ ⟨x.ofLp 0, hx, ?_⟩⟩
    apply WithLp.ofLp_injective 2; ext i; rw [Fin.eq_zero i]
  have hf_bi : BiLipschitzOnWith 1 1 f (Set.Icc (0 : ℝ) 1) := by
    refine biLipschitzOnWith_iff_dist.mpr fun t₁ _ t₂ _ ↦ ?_
    have hdist : dist (f t₁) (f t₂) = dist t₁ t₂ := by
      rw [EuclideanSpace.dist_eq]; simp [f, Real.sqrt_sq dist_nonneg]
    simp [hdist]
  have hdim_I : Metric.upperBoxDim I = 1 := by
    rw [← hf_img, hf_bi.upperBoxDim_image, Metric.upperBoxDim_Icc_zero_one]
  have h1 := ennreal_ofReal_upperMinkowskiDim_eq_upperBoxDim_euclidean (A := I)
    isBounded_euclideanUnitInterval
  rw [hdim_I] at h1
  rw [ENNReal.ofReal_eq_one.mp h1]
  exact one_ne_zero

end EuclideanAndReal

end MinkowskiDimension

end Papers.arxiv_2102_13050

end
