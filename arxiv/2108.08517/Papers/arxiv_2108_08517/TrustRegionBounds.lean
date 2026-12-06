module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Song and Yong Xia,
   "Polyak's convexity theorem, Yuan's lemma and S-lemma: extensions and applications",
   arXiv:2108.08517 (v1), https://arxiv.org/abs/2108.08517. Original paper copyright (c) 2021
   Mengmeng Song and Yong Xia, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.Conic.YakubovichSLemma
public import Papers.arxiv_2108_08517.BilateralQuadratic

/-!
# Interval-Bounded Generalized Trust-Region Subproblem `(bGTRS)`

Formalizes Example 1 (`SOC3.tex`, lines 844–871) of Mengmeng Song
and Yong Xia, *"Polyak's convexity theorem, Yuan's lemma and S-lemma: extensions and
applications"* (`arXiv:2108.08517v1`):

1. **Original `(bGTRS)` and Homogenized `(HbGTRS)` Formulations**:
   defines `bgtrsQuad`, `bgtrsFeasibleSet`, `bgtrsVal`, `IsBgtrsGlobalMin`, `hbgtrsObj`,
   `hbgtrsFeasibleSet`, `hbgtrsVal`, `IsHbgtrsGlobalMin`, and the `(n ⊕ Unit)` block matrices
   `hbgtrsMat` and `hbgtrsUnitMat`.
2. **Exact Value and Global Minimizer Equivalence**:
   proves equality of the extended-real optimal values (`hbgtrsVal_eq_bgtrsVal`) and the exact
   global minimizer correspondence (`isHbgtrsGlobalMin_iff_sq_eq_one_and_isBgtrsGlobalMin`:
   `(x*, t*)` globally solves `(HbGTRS)` iff `t*^2 = 1` and `t* • x*` globally solves `(bGTRS)`).
3. **`(HQPB)` Regularity Verification and Strong Duality**:
   verifies that `(HbGTRS)` satisfies every `(HQPB)` hypothesis whenever `2 ≤ Fintype.card n`,
   `A₀, A₁` are symmetric with a positive definite linear combination, `m < M`, and Slater's
   condition holds (`hbgtrs_satisfies_hqpb_assumptions`), establishing both `EReal` strong duality
   (`bgtrsVal_eq_hqpbDualVal`) and finite `ℝ` strong duality (`bgtrs_strong_duality_real`).

## Main declarations

- `bgtrsQuad`, `bgtrsQuad_def`, `bgtrsQuad_apply`, `bgtrsFeasibleSet`, `bgtrsFeasibleSet_def`,
  `mem_bgtrsFeasibleSet_iff`, `bgtrsVal`, `bgtrsVal_def`, `IsBgtrsGlobalMin`,
  `isBgtrsGlobalMin_def`, `isBgtrsGlobalMin_iff`, `hbgtrsObj`, `hbgtrsObj_def`,
  `hbgtrsObj_apply`, `hbgtrsFeasibleSet`, `hbgtrsFeasibleSet_def`, `mem_hbgtrsFeasibleSet_iff`,
  `hbgtrsVal`, `hbgtrsVal_def`, `IsHbgtrsGlobalMin`, `isHbgtrsGlobalMin_def`,
  `isHbgtrsGlobalMin_iff`, `hbgtrsMat`, `hbgtrsMat_def`, `hbgtrsUnitMat`, `hbgtrsUnitMat_def`:
  `(bGTRS)` and `(HbGTRS)` definitions.
- `image_hbgtrsObj_eq_image_bgtrsQuad`, `image_hqpb_hbgtrs_eq_image_hbgtrsObj`,
  `hbgtrsVal_eq_bgtrsVal`, `isHbgtrsGlobalMin_iff_sq_eq_one_and_isBgtrsGlobalMin`,
  `exists_bgtrsGlobalMin_not_hbgtrsGlobalMin_of_sq_ne_one`: optimal value equality, global
  minimizer correspondence, and necessity of the `tStar ^ 2 = 1` feasibility guard.
- `hbgtrs_satisfies_hqpb_assumptions`, `bgtrsVal_eq_hqpbDualVal`, `bgtrs_strong_duality_real`:
  `(HQPB)` assumption verification and strong duality for `(bGTRS)`.

## Source correspondence

Section 4 of `SOC3.tex` (lines 844–871):
- Example 1 (`(bGTRS)` and `(HbGTRS)`): `bgtrsQuad`, `bgtrsFeasibleSet`,
  `bgtrsVal`, `IsBgtrsGlobalMin`, `hbgtrsObj`, `hbgtrsFeasibleSet`, `hbgtrsVal`,
  `IsHbgtrsGlobalMin`, `hbgtrsVal_eq_bgtrsVal`,
  `isHbgtrsGlobalMin_iff_sq_eq_one_and_isBgtrsGlobalMin`,
  `exists_bgtrsGlobalMin_not_hbgtrsGlobalMin_of_sq_ne_one`, `hbgtrs_satisfies_hqpb_assumptions`,
  `bgtrsVal_eq_hqpbDualVal`, `bgtrs_strong_duality_real`.

## Formalization Notes

- In `isHbgtrsGlobalMin_iff_sq_eq_one_and_isBgtrsGlobalMin` (`SOC3.tex` line 862), the equivalence
  between `(xStar, tStar)` solving `(HbGTRS)` and `tStar • xStar` solving `(bGTRS)` explicitly
  includes `tStar ^ 2 = 1` on the right-hand side, since `(xStar, tStar)` is infeasible for
  `(HbGTRS)` whenever `tStar ^ 2 ≠ 1` (witnessed by
  `exists_bgtrsGlobalMin_not_hbgtrsGlobalMin_of_sq_ne_one`).
- Extended-real strong duality `bgtrsVal_eq_hqpbDualVal` holds unconditionally in `EReal`, whereas
  real-valued strong duality `bgtrs_strong_duality_real` explicitly takes `BddBelow` because
  `(bGTRS)` can be unbounded below even when `A₀, A₁` admit a positive definite linear combination.
-/

public section

namespace Papers.arxiv_2108_08517

open Set Matrix
open scoped Matrix Pointwise

/-! ### Interval-Bounded Generalized Trust-Region Subproblem `(bGTRS)` and `(HbGTRS)` -/

section BGTRS

/-- Inhomogeneous constant-free quadratic function `x ⬝ᵥ A *ᵥ x + 2 * (a ⬝ᵥ x)` appearing in
`(bGTRS)`. -/
@[nolint defsWithUnderscore]
def bgtrsQuad {n : Type*} [Fintype n] (A : Matrix n n ℝ) (a : n → ℝ) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ A *ᵥ x + 2 * (a ⬝ᵥ x)

lemma bgtrsQuad_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) (a : n → ℝ) :
    bgtrsQuad A a = fun x ↦ x ⬝ᵥ A *ᵥ x + 2 * (a ⬝ᵥ x) := by rfl

@[simp, grind =]
lemma bgtrsQuad_apply {n : Type*} [Fintype n] (A : Matrix n n ℝ) (a : n → ℝ) (x : n → ℝ) :
    bgtrsQuad A a x = x ⬝ᵥ A *ᵥ x + 2 * (a ⬝ᵥ x) := by rfl

/-- Feasible set `{x | m ≤ bgtrsQuad A₁ a₁ x ≤ M}` of `(bGTRS)`. -/
@[nolint defsWithUnderscore]
def bgtrsFeasibleSet {n : Type*} [Fintype n] (A₁ : Matrix n n ℝ) (a₁ : n → ℝ) (m M : ℝ) :
    Set (n → ℝ) :=
  {x : n → ℝ | m ≤ bgtrsQuad A₁ a₁ x ∧ bgtrsQuad A₁ a₁ x ≤ M}

lemma bgtrsFeasibleSet_def {n : Type*} [Fintype n] (A₁ : Matrix n n ℝ) (a₁ : n → ℝ)
    (m M : ℝ) :
    bgtrsFeasibleSet A₁ a₁ m M =
      {x : n → ℝ | m ≤ bgtrsQuad A₁ a₁ x ∧ bgtrsQuad A₁ a₁ x ≤ M} := by rfl

@[grind =]
lemma mem_bgtrsFeasibleSet_iff {n : Type*} [Fintype n] {A₁ : Matrix n n ℝ} {a₁ : n → ℝ}
    {m M : ℝ} {x : n → ℝ} :
    x ∈ bgtrsFeasibleSet A₁ a₁ m M ↔ m ≤ bgtrsQuad A₁ a₁ x ∧ bgtrsQuad A₁ a₁ x ≤ M := Iff.rfl

/-- Extended-real optimal value of `(bGTRS)`. -/
@[nolint defsWithUnderscore]
noncomputable def bgtrsVal {n : Type*} [Fintype n] (A₀ A₁ : Matrix n n ℝ) (a₀ a₁ : n → ℝ)
    (m M : ℝ) : EReal :=
  sInf ((fun x : n → ℝ ↦ ((bgtrsQuad A₀ a₀ x : ℝ) : EReal)) '' bgtrsFeasibleSet A₁ a₁ m M)

lemma bgtrsVal_def {n : Type*} [Fintype n] (A₀ A₁ : Matrix n n ℝ) (a₀ a₁ : n → ℝ) (m M : ℝ) :
    bgtrsVal A₀ A₁ a₀ a₁ m M =
      sInf ((fun x : n → ℝ ↦ ((bgtrsQuad A₀ a₀ x : ℝ) : EReal)) ''
        bgtrsFeasibleSet A₁ a₁ m M) := by rfl

/-- Global minimizer predicate for `(bGTRS)`. -/
@[nolint defsWithUnderscore]
def IsBgtrsGlobalMin {n : Type*} [Fintype n] (A₀ A₁ : Matrix n n ℝ) (a₀ a₁ : n → ℝ)
    (m M : ℝ) (xStar : n → ℝ) : Prop :=
  xStar ∈ bgtrsFeasibleSet A₁ a₁ m M ∧
    ∀ x ∈ bgtrsFeasibleSet A₁ a₁ m M, bgtrsQuad A₀ a₀ xStar ≤ bgtrsQuad A₀ a₀ x

lemma isBgtrsGlobalMin_def {n : Type*} [Fintype n] (A₀ A₁ : Matrix n n ℝ) (a₀ a₁ : n → ℝ)
    (m M : ℝ) (xStar : n → ℝ) :
    IsBgtrsGlobalMin A₀ A₁ a₀ a₁ m M xStar =
      (xStar ∈ bgtrsFeasibleSet A₁ a₁ m M ∧
        ∀ x ∈ bgtrsFeasibleSet A₁ a₁ m M, bgtrsQuad A₀ a₀ xStar ≤ bgtrsQuad A₀ a₀ x) := by rfl

@[grind =]
lemma isBgtrsGlobalMin_iff {n : Type*} [Fintype n] {A₀ A₁ : Matrix n n ℝ} {a₀ a₁ : n → ℝ}
    {m M : ℝ} {xStar : n → ℝ} :
    IsBgtrsGlobalMin A₀ A₁ a₀ a₁ m M xStar ↔
      xStar ∈ bgtrsFeasibleSet A₁ a₁ m M ∧
        ∀ x ∈ bgtrsFeasibleSet A₁ a₁ m M, bgtrsQuad A₀ a₀ xStar ≤ bgtrsQuad A₀ a₀ x := Iff.rfl

/-- Homogenized quadratic form `x ⬝ᵥ A *ᵥ x + 2 * (a ⬝ᵥ x) * t` of `(HbGTRS)` on `(n → ℝ) × ℝ`. -/
@[nolint defsWithUnderscore]
def hbgtrsObj {n : Type*} [Fintype n] (A : Matrix n n ℝ) (a : n → ℝ) (p : (n → ℝ) × ℝ) : ℝ :=
  p.1 ⬝ᵥ A *ᵥ p.1 + 2 * (a ⬝ᵥ p.1) * p.2

lemma hbgtrsObj_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) (a : n → ℝ) :
    hbgtrsObj A a = fun p : (n → ℝ) × ℝ ↦ p.1 ⬝ᵥ A *ᵥ p.1 + 2 * (a ⬝ᵥ p.1) * p.2 := by rfl

@[simp, grind =]
lemma hbgtrsObj_apply {n : Type*} [Fintype n] (A : Matrix n n ℝ) (a : n → ℝ)
    (p : (n → ℝ) × ℝ) :
    hbgtrsObj A a p = p.1 ⬝ᵥ A *ᵥ p.1 + 2 * (a ⬝ᵥ p.1) * p.2 := by rfl

/-- Feasible set `{(x, t) | m ≤ x ⬝ᵥ A₁ *ᵥ x + 2 * (a₁ ⬝ᵥ x) * t ≤ M ∧ t ^ 2 = 1}` of
`(HbGTRS)`. -/
@[nolint defsWithUnderscore]
def hbgtrsFeasibleSet {n : Type*} [Fintype n] (A₁ : Matrix n n ℝ) (a₁ : n → ℝ) (m M : ℝ) :
    Set ((n → ℝ) × ℝ) :=
  {p : (n → ℝ) × ℝ | m ≤ hbgtrsObj A₁ a₁ p ∧ hbgtrsObj A₁ a₁ p ≤ M ∧ p.2 ^ 2 = 1}

lemma hbgtrsFeasibleSet_def {n : Type*} [Fintype n] (A₁ : Matrix n n ℝ) (a₁ : n → ℝ)
    (m M : ℝ) :
    hbgtrsFeasibleSet A₁ a₁ m M =
      {p : (n → ℝ) × ℝ | m ≤ hbgtrsObj A₁ a₁ p ∧ hbgtrsObj A₁ a₁ p ≤ M ∧ p.2 ^ 2 = 1} := by rfl

@[grind =]
lemma mem_hbgtrsFeasibleSet_iff {n : Type*} [Fintype n] {A₁ : Matrix n n ℝ} {a₁ : n → ℝ}
    {m M : ℝ} {p : (n → ℝ) × ℝ} :
    p ∈ hbgtrsFeasibleSet A₁ a₁ m M ↔
      m ≤ hbgtrsObj A₁ a₁ p ∧ hbgtrsObj A₁ a₁ p ≤ M ∧ p.2 ^ 2 = 1 := Iff.rfl

/-- Extended-real optimal value of `(HbGTRS)`. -/
@[nolint defsWithUnderscore]
noncomputable def hbgtrsVal {n : Type*} [Fintype n] (A₀ A₁ : Matrix n n ℝ) (a₀ a₁ : n → ℝ)
    (m M : ℝ) : EReal :=
  sInf ((fun p : (n → ℝ) × ℝ ↦ ((hbgtrsObj A₀ a₀ p : ℝ) : EReal)) ''
    hbgtrsFeasibleSet A₁ a₁ m M)

lemma hbgtrsVal_def {n : Type*} [Fintype n] (A₀ A₁ : Matrix n n ℝ) (a₀ a₁ : n → ℝ)
    (m M : ℝ) :
    hbgtrsVal A₀ A₁ a₀ a₁ m M =
      sInf ((fun p : (n → ℝ) × ℝ ↦ ((hbgtrsObj A₀ a₀ p : ℝ) : EReal)) ''
        hbgtrsFeasibleSet A₁ a₁ m M) := by rfl

/-- Global minimizer predicate for `(HbGTRS)` at `(xStar, tStar)`. -/
@[nolint defsWithUnderscore]
def IsHbgtrsGlobalMin {n : Type*} [Fintype n] (A₀ A₁ : Matrix n n ℝ) (a₀ a₁ : n → ℝ)
    (m M : ℝ) (xStar : n → ℝ) (tStar : ℝ) : Prop :=
  (xStar, tStar) ∈ hbgtrsFeasibleSet A₁ a₁ m M ∧
    ∀ p ∈ hbgtrsFeasibleSet A₁ a₁ m M, hbgtrsObj A₀ a₀ (xStar, tStar) ≤ hbgtrsObj A₀ a₀ p

lemma isHbgtrsGlobalMin_def {n : Type*} [Fintype n] (A₀ A₁ : Matrix n n ℝ) (a₀ a₁ : n → ℝ)
    (m M : ℝ) (xStar : n → ℝ) (tStar : ℝ) :
    IsHbgtrsGlobalMin A₀ A₁ a₀ a₁ m M xStar tStar =
      ((xStar, tStar) ∈ hbgtrsFeasibleSet A₁ a₁ m M ∧
        ∀ p ∈ hbgtrsFeasibleSet A₁ a₁ m M,
          hbgtrsObj A₀ a₀ (xStar, tStar) ≤ hbgtrsObj A₀ a₀ p) := by rfl

@[grind =]
lemma isHbgtrsGlobalMin_iff {n : Type*} [Fintype n] {A₀ A₁ : Matrix n n ℝ} {a₀ a₁ : n → ℝ}
    {m M : ℝ} {xStar : n → ℝ} {tStar : ℝ} :
    IsHbgtrsGlobalMin A₀ A₁ a₀ a₁ m M xStar tStar ↔
      (xStar, tStar) ∈ hbgtrsFeasibleSet A₁ a₁ m M ∧
        ∀ p ∈ hbgtrsFeasibleSet A₁ a₁ m M,
          hbgtrsObj A₀ a₀ (xStar, tStar) ≤ hbgtrsObj A₀ a₀ p := Iff.rfl

/-- Homogenized `(n ⊕ Unit)` block matrix `Matrix.homogQuadMatrix A a 0` representing
`x ⬝ᵥ A *ᵥ x + 2 * (a ⬝ᵥ x) * t` in `(HbGTRS)`. -/
@[nolint defsWithUnderscore]
def hbgtrsMat {n : Type*} (A : Matrix n n ℝ) (a : n → ℝ) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  Matrix.homogQuadMatrix A a 0

lemma hbgtrsMat_def {n : Type*} (A : Matrix n n ℝ) (a : n → ℝ) :
    hbgtrsMat A a = Matrix.homogQuadMatrix A a 0 := by rfl

/-- Homogenizing coordinate matrix `Matrix.homogQuadMatrix 0 0 1` representing `t ^ 2` on
`n ⊕ Unit`. -/
@[nolint defsWithUnderscore]
def hbgtrsUnitMat (n : Type*) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  Matrix.homogQuadMatrix (0 : Matrix n n ℝ) 0 1

lemma hbgtrsUnitMat_def (n : Type*) :
    hbgtrsUnitMat n = Matrix.homogQuadMatrix (0 : Matrix n n ℝ) 0 1 := by rfl

private lemma bgtrsQuad_smul_of_sq_eq_one {n : Type*} [Fintype n] (A : Matrix n n ℝ) (a : n → ℝ)
    (x : n → ℝ) {t : ℝ} (ht : t ^ 2 = 1) :
    bgtrsQuad A a (t • x) = hbgtrsObj A a (x, t) := by
  simp only [bgtrsQuad_apply, hbgtrsObj_apply, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  linear_combination (x ⬝ᵥ A *ᵥ x) * ht

private lemma dotProduct_hbgtrsMat_mulVec {n : Type*} [Fintype n] (A : Matrix n n ℝ) (a : n → ℝ)
    (z : n ⊕ Unit → ℝ) :
    z ⬝ᵥ hbgtrsMat A a *ᵥ z = hbgtrsObj A a (z ∘ Sum.inl, z (Sum.inr ())) := by
  have hz : z = Sum.elim (z ∘ Sum.inl) (fun _ : Unit ↦ z (Sum.inr ())) := by
    ext (i | ⟨⟩) <;> rfl
  rw [hz, hbgtrsMat_def, Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec]
  simp [hbgtrsObj_apply]; ring

private lemma dotProduct_hbgtrsUnitMat_mulVec {n : Type*} [Fintype n] (z : n ⊕ Unit → ℝ) :
    z ⬝ᵥ hbgtrsUnitMat n *ᵥ z = (z (Sum.inr ())) ^ 2 := by
  have hz : z = Sum.elim (z ∘ Sum.inl) (fun _ : Unit ↦ z (Sum.inr ())) := by
    ext (i | ⟨⟩) <;> rfl
  rw [hz, hbgtrsUnitMat_def, Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec]
  simp

/-- Exact equality of objective value sets between `(HbGTRS)` and `(bGTRS)`. -/
theorem image_hbgtrsObj_eq_image_bgtrsQuad {n : Type*} [Fintype n]
    (A₀ A₁ : Matrix n n ℝ) (a₀ a₁ : n → ℝ) (m M : ℝ) :
    hbgtrsObj A₀ a₀ '' hbgtrsFeasibleSet A₁ a₁ m M =
      bgtrsQuad A₀ a₀ '' bgtrsFeasibleSet A₁ a₁ m M := by
  ext v; constructor
  · rintro ⟨⟨x, t⟩, ⟨hm, hM, ht⟩, rfl⟩
    refine ⟨t • x, ⟨?_, ?_⟩, bgtrsQuad_smul_of_sq_eq_one A₀ a₀ x ht⟩
    · rwa [bgtrsQuad_smul_of_sq_eq_one A₁ a₁ x ht]
    · rwa [bgtrsQuad_smul_of_sq_eq_one A₁ a₁ x ht]
  · rintro ⟨y, ⟨hm, hM⟩, rfl⟩
    refine ⟨(y, 1), ⟨?_, ?_, by norm_num⟩, ?_⟩ <;> simp [bgtrsQuad_apply] at hm hM ⊢ <;> linarith

/-- Exact equality of objective value sets between the `(HQPB)` block-matrix representation of
`(HbGTRS)` on `n ⊕ Unit` and `(HbGTRS)` on `(n → ℝ) × ℝ`. -/
theorem image_hqpb_hbgtrs_eq_image_hbgtrsObj {n : Type*} [Fintype n]
    (A₀ A₁ : Matrix n n ℝ) (a₀ a₁ : n → ℝ) (m M : ℝ) :
    (fun z : n ⊕ Unit → ℝ ↦ z ⬝ᵥ hbgtrsMat A₀ a₀ *ᵥ z) ''
        hqpbFeasibleSet (hbgtrsMat A₁ a₁) (hbgtrsUnitMat n) m M 1 1 =
      hbgtrsObj A₀ a₀ '' hbgtrsFeasibleSet A₁ a₁ m M := by
  ext v; constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_hqpbFeasibleSet_iff] at hz
    rcases hz with ⟨hm, hM, ht1, ht2⟩
    change z ⬝ᵥ hbgtrsMat A₀ a₀ *ᵥ z ∈ _
    rw [dotProduct_hbgtrsMat_mulVec] at hm hM ⊢
    rw [dotProduct_hbgtrsUnitMat_mulVec] at ht1 ht2
    exact ⟨(z ∘ Sum.inl, z (Sum.inr ())), ⟨hm, hM, le_antisymm ht2 ht1⟩, rfl⟩
  · rintro ⟨⟨x, t⟩, ⟨hm, hM, ht⟩, rfl⟩
    let z : n ⊕ Unit → ℝ := Sum.elim x (fun _ : Unit ↦ t)
    have hzx : z ∘ Sum.inl = x := rfl
    have hzt : z (Sum.inr ()) = t := rfl
    refine ⟨z, mem_hqpbFeasibleSet_iff.mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rwa [dotProduct_hbgtrsMat_mulVec, hzx, hzt]
    · rwa [dotProduct_hbgtrsMat_mulVec, hzx, hzt]
    · rw [dotProduct_hbgtrsUnitMat_mulVec, hzt, ht]
    · rw [dotProduct_hbgtrsUnitMat_mulVec, hzt, ht]
    · change z ⬝ᵥ hbgtrsMat A₀ a₀ *ᵥ z = _
      rw [dotProduct_hbgtrsMat_mulVec, hzx, hzt]

/-- The extended-real optimal values of `(HbGTRS)` and `(bGTRS)` are equal. -/
theorem hbgtrsVal_eq_bgtrsVal {n : Type*} [Fintype n] (A₀ A₁ : Matrix n n ℝ) (a₀ a₁ : n → ℝ)
    (m M : ℝ) :
    hbgtrsVal A₀ A₁ a₀ a₁ m M = bgtrsVal A₀ A₁ a₀ a₁ m M := by
  rw [hbgtrsVal_def, bgtrsVal_def]
  congr 1
  change ((fun r : ℝ ↦ (r : EReal)) ∘ hbgtrsObj A₀ a₀) '' _ =
    ((fun r : ℝ ↦ (r : EReal)) ∘ bgtrsQuad A₀ a₀) '' _
  rw [Set.image_comp, Set.image_comp, image_hbgtrsObj_eq_image_bgtrsQuad]

/-- Global minimizer correspondence between `(HbGTRS)` and `(bGTRS)`: `(xStar, tStar)` is a
global minimizer of `(HbGTRS)` if and only if `tStar ^ 2 = 1` and `tStar • xStar` is a global
minimizer of `(bGTRS)`. -/
theorem isHbgtrsGlobalMin_iff_sq_eq_one_and_isBgtrsGlobalMin {n : Type*} [Fintype n]
    {A₀ A₁ : Matrix n n ℝ} {a₀ a₁ : n → ℝ} {m M : ℝ} {xStar : n → ℝ} {tStar : ℝ} :
    IsHbgtrsGlobalMin A₀ A₁ a₀ a₁ m M xStar tStar ↔
      tStar ^ 2 = 1 ∧ IsBgtrsGlobalMin A₀ A₁ a₀ a₁ m M (tStar • xStar) := by
  rw [isHbgtrsGlobalMin_iff, isBgtrsGlobalMin_iff]
  constructor
  · rintro ⟨⟨hm, hM, ht⟩, hopt⟩
    refine ⟨ht, ⟨⟨?_, ?_⟩, fun y hy ↦ ?_⟩⟩
    · rwa [bgtrsQuad_smul_of_sq_eq_one A₁ a₁ xStar ht]
    · rwa [bgtrsQuad_smul_of_sq_eq_one A₁ a₁ xStar ht]
    · rw [bgtrsQuad_smul_of_sq_eq_one A₀ a₀ xStar ht]
      have h1 := hopt (y, 1) ⟨by simpa [bgtrsQuad_apply] using hy.1,
        by simpa [bgtrsQuad_apply] using hy.2, by norm_num⟩
      simpa [hbgtrsObj_apply, bgtrsQuad_apply] using h1
  · rintro ⟨ht, ⟨hm, hM⟩, hopt⟩
    refine ⟨⟨?_, ?_, ht⟩, ?_⟩
    · rwa [← bgtrsQuad_smul_of_sq_eq_one A₁ a₁ xStar ht]
    · rwa [← bgtrsQuad_smul_of_sq_eq_one A₁ a₁ xStar ht]
    · rintro ⟨x, t⟩ ⟨hxm, hxM, hxt⟩
      rw [← bgtrsQuad_smul_of_sq_eq_one A₀ a₀ xStar ht,
        ← bgtrsQuad_smul_of_sq_eq_one A₀ a₀ x hxt]
      exact hopt (t • x) ⟨by rwa [bgtrsQuad_smul_of_sq_eq_one A₁ a₁ x hxt],
        by rwa [bgtrsQuad_smul_of_sq_eq_one A₁ a₁ x hxt]⟩

/-- **Necessity of `tStar ^ 2 = 1` in `isHbgtrsGlobalMin_iff_sq_eq_one_and_isBgtrsGlobalMin`**:
`tStar • xStar` can be a global minimizer of `(bGTRS)` while `(xStar, tStar)` fails to be a global
minimizer (or even feasible) for `(HbGTRS)` when `tStar ^ 2 ≠ 1`. -/
theorem exists_bgtrsGlobalMin_not_hbgtrsGlobalMin_of_sq_ne_one :
    ∃ (A₀ A₁ : Matrix (Fin 1) (Fin 1) ℝ) (a₀ a₁ : Fin 1 → ℝ)
      (m M : ℝ) (xStar : Fin 1 → ℝ) (tStar : ℝ),
      m < M ∧
      IsBgtrsGlobalMin A₀ A₁ a₀ a₁ m M (tStar • xStar) ∧
      ¬ IsHbgtrsGlobalMin A₀ A₁ a₀ a₁ m M xStar tStar := by
  refine ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ), (1 : Matrix (Fin 1) (Fin 1) ℝ), 0, 0,
    0, 1, 0, 2, by norm_num, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, fun x _ ↦ ?_⟩
    · simp only [smul_zero, bgtrsQuad_apply, mulVec_zero, dotProduct_zero, mul_zero, add_zero,
        le_refl]
    · simp only [smul_zero, bgtrsQuad_apply, mulVec_zero, dotProduct_zero, mul_zero, add_zero,
        zero_le_one]
    · simp only [smul_zero, bgtrsQuad_apply, mulVec_zero, dotProduct_zero, zero_dotProduct,
        mul_zero, add_zero, one_mulVec]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  · rintro ⟨⟨_, _, ht⟩, -⟩
    norm_num at ht

/-- Verification that `(HbGTRS)` satisfies every `(HQPB)` hypothesis whenever
`2 ≤ Fintype.card n`, `A₀` and `A₁` are symmetric with a positive definite linear combination
`s₀ • A₀ + s₁ • A₁`, `m < M`, and `(bGTRS)` satisfies Slater's condition
`∃ xBar, m < bgtrsQuad A₁ a₁ xBar < M`. -/
theorem hbgtrs_satisfies_hqpb_assumptions {n : Type*} [Fintype n]
    (hn : 2 ≤ Fintype.card n) {A₀ A₁ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm)
    (a₀ a₁ : n → ℝ) {m M : ℝ} (hmM : m < M)
    (hPD : ∃ s₀ s₁ : ℝ, (s₀ • A₀ + s₁ • A₁).PosDef)
    (hSlater : ∃ xBar : n → ℝ, m < bgtrsQuad A₁ a₁ xBar ∧ bgtrsQuad A₁ a₁ xBar < M) :
    3 ≤ Fintype.card (n ⊕ Unit) ∧ m < M ∧
    (hbgtrsMat A₀ a₀).IsSymm ∧ (hbgtrsMat A₁ a₁).IsSymm ∧ (hbgtrsUnitMat n).IsSymm ∧
    (∃ s₀ s₁ s₂ : ℝ,
      (s₀ • hbgtrsMat A₀ a₀ + s₁ • hbgtrsMat A₁ a₁ + s₂ • hbgtrsUnitMat n).PosDef) ∧
    (∃ zBar zBar' : n ⊕ Unit → ℝ,
      m < zBar ⬝ᵥ hbgtrsMat A₁ a₁ *ᵥ zBar ∧ zBar ⬝ᵥ hbgtrsMat A₁ a₁ *ᵥ zBar < M ∧
        zBar ⬝ᵥ hbgtrsUnitMat n *ᵥ zBar < 1 ∧
      m < zBar' ⬝ᵥ hbgtrsMat A₁ a₁ *ᵥ zBar' ∧ zBar' ⬝ᵥ hbgtrsMat A₁ a₁ *ᵥ zBar' < M ∧
        1 < zBar' ⬝ᵥ hbgtrsUnitMat n *ᵥ zBar') := by
  classical
  have hcard : 3 ≤ Fintype.card (n ⊕ Unit) := by
    rw [Fintype.card_sum]; have : Fintype.card Unit = 1 := Fintype.card_unique; omega
  refine ⟨hcard, hmM, hA₀.homogQuadMatrix a₀ 0, hA₁.homogQuadMatrix a₁ 0,
    Matrix.isSymm_zero.homogQuadMatrix 0 1, ?_, ?_⟩
  · obtain ⟨s₀, s₁, hP⟩ := hPD
    let P : Matrix n n ℝ := s₀ • A₀ + s₁ • A₁
    let q : n → ℝ := s₀ • a₀ + s₁ • a₁
    have hPsymm : P.IsSymm := (hA₀.smul s₀).add (hA₁.smul s₁)
    let _ : Invertible P := hP.isUnit.invertible
    let u : n → ℝ := P⁻¹ *ᵥ q
    have hPu : P *ᵥ u = q := by simp [u, Matrix.mulVec_mulVec]
    let s₂ : ℝ := u ⬝ᵥ P *ᵥ u + 1
    refine ⟨s₀, s₁, s₂, ?_⟩
    have hcomb : s₀ • hbgtrsMat A₀ a₀ + s₁ • hbgtrsMat A₁ a₁ + s₂ • hbgtrsUnitMat n =
        Matrix.homogQuadMatrix P q s₂ := by
      rw [hbgtrsMat_def, hbgtrsMat_def, hbgtrsUnitMat_def, ← Matrix.homogQuadMatrix_smul,
        ← Matrix.homogQuadMatrix_smul, ← Matrix.homogQuadMatrix_smul,
        ← Matrix.homogQuadMatrix_add, ← Matrix.homogQuadMatrix_add]
      simp [P, q]
    rw [hcomb, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (hPsymm.homogQuadMatrix q s₂), fun z hz ↦ ?_⟩
    let x : n → ℝ := z ∘ Sum.inl
    let t : ℝ := z (Sum.inr ())
    have hz_eq : z = Sum.elim x (fun _ : Unit ↦ t) := by ext (i | ⟨⟩) <;> rfl
    rw [star_trivial, hz_eq, Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec]
    have hsq_id : x ⬝ᵥ P *ᵥ x + 2 * t * (q ⬝ᵥ x) + s₂ * t ^ 2 =
        (x + t • u) ⬝ᵥ P *ᵥ (x + t • u) + t ^ 2 := by
      have hux : x ⬝ᵥ P *ᵥ u = u ⬝ᵥ P *ᵥ x := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPsymm.eq, dotProduct_comm]
      have hqx : q ⬝ᵥ x = u ⬝ᵥ P *ᵥ x := by
        rw [← hPu, dotProduct_comm, hux]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hux, hqx, s₂]
      ring
    rw [hsq_id]
    have hnn : 0 ≤ (x + t • u) ⬝ᵥ P *ᵥ (x + t • u) := by
      simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg (x + t • u)
    by_cases ht0 : t = 0
    · rw [ht0]
      simp only [zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      have hx_ne : x ≠ 0 := fun hx0 ↦ hz (by rw [hz_eq, hx0, ht0]; ext (i | ⟨⟩) <;> rfl)
      simpa only [star_trivial] using hP.dotProduct_mulVec_pos hx_ne
    · have htsq : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
      linarith
  · obtain ⟨xBar, hgt, hlt⟩ := hSlater
    let d : ℝ := min (bgtrsQuad A₁ a₁ xBar - m) (M - bgtrsQuad A₁ a₁ xBar)
    have hd_pos : 0 < d := lt_min (by linarith) (by linarith)
    let L : ℝ := 2 * |a₁ ⬝ᵥ xBar| + 1
    let ε : ℝ := min (1 / 2) (d / (2 * L))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hd_pos (by positivity))
    have hε_half : ε ≤ 1 / 2 := min_le_left _ _
    have hεL : ε * (2 * |a₁ ⬝ᵥ xBar|) < d := by
      calc ε * (2 * |a₁ ⬝ᵥ xBar|)
          < ε * L := mul_lt_mul_of_pos_left (by dsimp [L]; linarith) hε_pos
        _ ≤ (d / (2 * L)) * L := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = d / 2 := by field_simp [show L ≠ 0 by positivity]
        _ < d := by linarith
    let z₁ : n ⊕ Unit → ℝ := Sum.elim xBar (fun _ : Unit ↦ 1 - ε)
    let z₂ : n ⊕ Unit → ℝ := Sum.elim xBar (fun _ : Unit ↦ 1 + ε)
    have hz₁_val : z₁ ⬝ᵥ hbgtrsMat A₁ a₁ *ᵥ z₁ = bgtrsQuad A₁ a₁ xBar - ε * (2 * (a₁ ⬝ᵥ xBar)) := by
      rw [dotProduct_hbgtrsMat_mulVec]
      change xBar ⬝ᵥ A₁ *ᵥ xBar + 2 * (a₁ ⬝ᵥ xBar) * (1 - ε) = _
      rw [bgtrsQuad_apply]; ring
    have hz₂_val : z₂ ⬝ᵥ hbgtrsMat A₁ a₁ *ᵥ z₂ = bgtrsQuad A₁ a₁ xBar + ε * (2 * (a₁ ⬝ᵥ xBar)) := by
      rw [dotProduct_hbgtrsMat_mulVec]
      change xBar ⬝ᵥ A₁ *ᵥ xBar + 2 * (a₁ ⬝ᵥ xBar) * (1 + ε) = _
      rw [bgtrsQuad_apply]; ring
    have habs_bd : |ε * (2 * (a₁ ⬝ᵥ xBar))| < d := by
      rwa [abs_mul, abs_of_pos hε_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hd1 : d ≤ bgtrsQuad A₁ a₁ xBar - m := min_le_left _ _
    have hd2 : d ≤ M - bgtrsQuad A₁ a₁ xBar := min_le_right _ _
    refine ⟨z₁, z₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hz₁_val]; linarith [le_abs_self (ε * (2 * (a₁ ⬝ᵥ xBar)))]
    · rw [hz₁_val]; linarith [neg_abs_le (ε * (2 * (a₁ ⬝ᵥ xBar)))]
    · rw [dotProduct_hbgtrsUnitMat_mulVec]; change (1 - ε) ^ 2 < 1; nlinarith
    · rw [hz₂_val]; linarith [neg_abs_le (ε * (2 * (a₁ ⬝ᵥ xBar)))]
    · rw [hz₂_val]; linarith [le_abs_self (ε * (2 * (a₁ ⬝ᵥ xBar)))]
    · rw [dotProduct_hbgtrsUnitMat_mulVec]; change 1 < (1 + ε) ^ 2; nlinarith

/-- **Extended-real strong duality for `(bGTRS)` and `(HbGTRS)`**: under `2 ≤ Fintype.card n`,
symmetric `A₀, A₁` with a positive definite linear combination, `m < M`, and Slater strict
feasibility, the optimal value of `(bGTRS)` equals the `(HQPB)` semidefinite dual value of
`(HbGTRS)`. -/
theorem bgtrsVal_eq_hqpbDualVal {n : Type*} [Fintype n] (hn : 2 ≤ Fintype.card n)
    {A₀ A₁ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (a₀ a₁ : n → ℝ)
    {m M : ℝ} (hmM : m < M) (hPD : ∃ s₀ s₁ : ℝ, (s₀ • A₀ + s₁ • A₁).PosDef)
    (hSlater : ∃ xBar : n → ℝ, m < bgtrsQuad A₁ a₁ xBar ∧ bgtrsQuad A₁ a₁ xBar < M) :
    bgtrsVal A₀ A₁ a₀ a₁ m M =
      hqpbDualVal (hbgtrsMat A₀ a₀) (hbgtrsMat A₁ a₁) (hbgtrsUnitMat n) m M 1 1 := by
  obtain ⟨hcard, hmM', hH₀, hH₁, hH₂, hHPD, hHSl⟩ :=
    hbgtrs_satisfies_hqpb_assumptions hn hA₀ hA₁ a₀ a₁ hmM hPD hSlater
  have hprimal_eq :
      hqpbPrimalVal (hbgtrsMat A₀ a₀) (hbgtrsMat A₁ a₁) (hbgtrsUnitMat n) m M 1 1 =
        hbgtrsVal A₀ A₁ a₀ a₁ m M := by
    rw [hqpbPrimalVal_def, hbgtrsVal_def]
    congr 1
    change ((fun r : ℝ ↦ (r : EReal)) ∘ fun z : n ⊕ Unit → ℝ ↦ z ⬝ᵥ hbgtrsMat A₀ a₀ *ᵥ z) '' _ =
      ((fun r : ℝ ↦ (r : EReal)) ∘ hbgtrsObj A₀ a₀) '' _
    rw [Set.image_comp, Set.image_comp, image_hqpb_hbgtrs_eq_image_hbgtrsObj]
  rw [← hbgtrsVal_eq_bgtrsVal, ← hprimal_eq]
  exact hqpbPrimalVal_eq_hqpbDualVal hcard hH₀ hH₁ hH₂ (Or.inl hHPD) hmM' le_rfl
    (by simp only [lt_irrefl, ↓reduceIte]; exact hHSl)

/-- **Real-valued strong duality for `(bGTRS)`**: when bounded below, the `ℝ`-valued primal
infimum of `(bGTRS)` equals both the `ℝ`-valued primal infimum of `(HbGTRS)` and its `(HQPB)`
semidefinite dual supremum. -/
theorem bgtrs_strong_duality_real {n : Type*} [Fintype n] (hn : 2 ≤ Fintype.card n)
    {A₀ A₁ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (a₀ a₁ : n → ℝ)
    {m M : ℝ} (hmM : m < M) (hPD : ∃ s₀ s₁ : ℝ, (s₀ • A₀ + s₁ • A₁).PosDef)
    (hSlater : ∃ xBar : n → ℝ, m < bgtrsQuad A₁ a₁ xBar ∧ bgtrsQuad A₁ a₁ xBar < M)
    (hBdd : BddBelow (bgtrsQuad A₀ a₀ '' bgtrsFeasibleSet A₁ a₁ m M)) :
    sInf (bgtrsQuad A₀ a₀ '' bgtrsFeasibleSet A₁ a₁ m M) =
      sInf (hbgtrsObj A₀ a₀ '' hbgtrsFeasibleSet A₁ a₁ m M) ∧
    sInf (bgtrsQuad A₀ a₀ '' bgtrsFeasibleSet A₁ a₁ m M) =
      sSup (hqpbDualObj m M 1 1 ''
        hqpbDualFeasibleSet (hbgtrsMat A₀ a₀) (hbgtrsMat A₁ a₁) (hbgtrsUnitMat n)) := by
  have himg1 := image_hbgtrsObj_eq_image_bgtrsQuad A₀ A₁ a₀ a₁ m M
  have himg2 := image_hqpb_hbgtrs_eq_image_hbgtrsObj A₀ A₁ a₀ a₁ m M
  obtain ⟨hcard, hmM', hH₀, hH₁, hH₂, hHPD, hHSl⟩ :=
    hbgtrs_satisfies_hqpb_assumptions hn hA₀ hA₁ a₀ a₁ hmM hPD hSlater
  have hBdd_hqpb : BddBelow ((fun z : n ⊕ Unit → ℝ ↦ z ⬝ᵥ hbgtrsMat A₀ a₀ *ᵥ z) ''
      hqpbFeasibleSet (hbgtrsMat A₁ a₁) (hbgtrsUnitMat n) m M 1 1) := by
    rwa [himg2, himg1]
  obtain ⟨_, _, _, hsd⟩ := hqpb_strong_duality_real hcard hH₀ hH₁ hH₂ (Or.inl hHPD) hmM' le_rfl
    (by simp only [lt_irrefl, ↓reduceIte]; exact hHSl) hBdd_hqpb
  rw [himg2, himg1] at hsd
  exact ⟨by rw [himg1], hsd⟩

end BGTRS

end Papers.arxiv_2108_08517
