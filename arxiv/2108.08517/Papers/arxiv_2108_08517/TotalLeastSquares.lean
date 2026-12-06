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

public import Papers.arxiv_2108_08517.TrustRegionBounds

/-!
# Two-Sided Regularized Total Least Squares `(TRTLS)` and Charnes--Cooper Duality

Formalizes Example 2 (`SOC3.tex`, lines 873–915) of Mengmeng Song and Yong Xia,
*"Polyak's convexity theorem, Yuan's lemma and S-lemma: extensions and applications"*
(`arXiv:2108.08517v1`):

1. **Original `(TRTLS)` and Charnes--Cooper Homogenized Formulations**:
   defines `trtlsFeasibleSet`, `trtlsObj`, `IsTrtlsGlobalMin`, `trtlsHomogFeasibleSet`,
   `trtlsHomogObj`, `IsTrtlsHomogGlobalMin`, and the `(n ⊕ Unit)` block matrices `trtlsMat₀` and
   `trtlsSphereMat`.
2. **Charnes--Cooper Constraint Equivalence and Unconditional `(HQPB)` Regularity**:
   proves the unit-sphere bilateral bound equivalence `trtls_cone_bounds_iff_z_sq_bounds`
   ($m z^2 \le y^T y \le M z^2 \iff \frac{1}{M+1} \le z^2 \le \frac{1}{m+1}$ when
   $y^T y + z^2 = 1$) and verifies that the Charnes--Cooper `(HQPB)` reformulation satisfies
   every `(HQPB)` regularity hypothesis and is bounded below whenever $n \ge 2$ and $0 \le m < M$
   (`trtls_satisfies_hqpb_assumptions_and_bddBelow`).
3. **Global Minimizer Correspondence and Strong Duality**:
   proves exact equality of objective value sets (`image_trtlsHomogObj_eq_image_trtlsObj`),
   infimum equality (`sInf_trtlsHomog_eq_sInf_trtls`), bidirectional global minimizer correspondence
   (`isTrtlsHomogGlobalMin_iff_charnesCooper`, `isTrtlsGlobalMin_iff_charnesCooper`), and
   unconditional finite `ℝ`-valued strong duality (`trtls_strong_duality_real`).

## Main declarations

- `trtlsFeasibleSet`, `trtlsFeasibleSet_def`, `mem_trtlsFeasibleSet_iff`, `trtlsObj`,
  `trtlsObj_def`, `trtlsObj_apply`, `IsTrtlsGlobalMin`, `isTrtlsGlobalMin_def`,
  `isTrtlsGlobalMin_iff`, `trtlsHomogFeasibleSet`, `trtlsHomogFeasibleSet_def`,
  `mem_trtlsHomogFeasibleSet_iff`, `trtlsHomogObj`, `trtlsHomogObj_def`, `trtlsHomogObj_apply`,
  `trtlsHomogObj_eq_expanded`, `IsTrtlsHomogGlobalMin`, `isTrtlsHomogGlobalMin_def`,
  `isTrtlsHomogGlobalMin_iff`, `trtlsMat₀`, `trtlsMat₀_def`, `trtlsSphereMat`,
  `trtlsSphereMat_def`: `(TRTLS)` and Charnes--Cooper homogenized definitions.
- `trtls_cone_bounds_iff_z_sq_bounds`, `exists_trtls_cone_bounds_ne_z_sq_bounds_of_lt_neg_one`,
  `trtls_satisfies_hqpb_assumptions_and_bddBelow`: Charnes--Cooper bound equivalence, necessity of
  excluding `m ≤ -1`, and unconditional `(HQPB)` regularity verification.
- `image_trtlsHomogObj_eq_image_trtlsObj`, `sInf_trtlsHomog_eq_sInf_trtls`,
  `isTrtlsHomogGlobalMin_iff_charnesCooper`, `isTrtlsGlobalMin_iff_charnesCooper`,
  `trtls_strong_duality_real`: global minimizer correspondence and finite `ℝ`-valued strong
  duality for `(TRTLS)`.

## Source correspondence

Section 4 of `SOC3.tex` (lines 873–915):
- Example 2 (`(TRTLS)`): `trtlsFeasibleSet`, `trtlsObj`, `IsTrtlsGlobalMin`,
  `trtlsHomogFeasibleSet`, `trtlsHomogObj`, `IsTrtlsHomogGlobalMin`,
  `trtls_cone_bounds_iff_z_sq_bounds`, `exists_trtls_cone_bounds_ne_z_sq_bounds_of_lt_neg_one`,
  `trtls_satisfies_hqpb_assumptions_and_bddBelow`, `sInf_trtlsHomog_eq_sInf_trtls`,
  `isTrtlsHomogGlobalMin_iff_charnesCooper`, `isTrtlsGlobalMin_iff_charnesCooper`,
  `trtls_strong_duality_real`.

## Formalization Notes

- `SOC3.tex` Example 2 writes `m < M` for the constraint `m ≤ ‖x‖^2 ≤ M` while using the
  Charnes--Cooper reformulation `m z^2 ≤ y^T y ≤ M z^2 ↔ 1/(M+1) ≤ z^2 ≤ 1/(m+1)` (lines
  901–902) and `(HQPB)` Slater regularity. If `m ≤ -1` then `1/(m+1)` is undefined or negative
  (witnessed by `exists_trtls_cone_bounds_ne_z_sq_bounds_of_lt_neg_one`), and if `M ≤ 0` then
  `1/(M+1) ≥ 1` violates Slater feasibility on `y^T y + z^2 < 1`. Following the standard `(TRTLS)`
  formulation, we make the implicit nonnegativity bound `0 ≤ m` explicit.
- The matrix `A` is generalized from symmetric `S^n` in `SOC3.tex` line 879 to an arbitrary
  `A : Matrix n n ℝ`, since `Aᵀ * A` is symmetric for any real square matrix `A`.
-/

public section

namespace Papers.arxiv_2108_08517

open Set Matrix
open scoped Matrix Pointwise

/-! ### Two-Sided Regularized Total Least Squares `(TRTLS)` and Charnes--Cooper Duality -/

section TRTLS

/-- Feasible annulus `{x : n → ℝ | m ≤ x ⬝ᵥ x ∧ x ⬝ᵥ x ≤ M}` of `(TRTLS)`. -/
@[nolint defsWithUnderscore]
def trtlsFeasibleSet (n : Type*) [Fintype n] (m M : ℝ) : Set (n → ℝ) :=
  {x : n → ℝ | m ≤ x ⬝ᵥ x ∧ x ⬝ᵥ x ≤ M}

lemma trtlsFeasibleSet_def (n : Type*) [Fintype n] (m M : ℝ) :
    trtlsFeasibleSet n m M = {x : n → ℝ | m ≤ x ⬝ᵥ x ∧ x ⬝ᵥ x ≤ M} := by rfl

@[grind =]
lemma mem_trtlsFeasibleSet_iff {n : Type*} [Fintype n] {m M : ℝ} {x : n → ℝ} :
    x ∈ trtlsFeasibleSet n m M ↔ m ≤ x ⬝ᵥ x ∧ x ⬝ᵥ x ≤ M := Iff.rfl

/-- Objective `((A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b)) / (x ⬝ᵥ x + 1)` of `(TRTLS)`. Note that
`0 < x ⬝ᵥ x + 1` holds unconditionally for all `x : n → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def trtlsObj {n : Type*} [Fintype n] (A : Matrix n n ℝ) (b : n → ℝ)
    (x : n → ℝ) : ℝ :=
  ((A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b)) / (x ⬝ᵥ x + 1)

lemma trtlsObj_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) (b : n → ℝ) :
    trtlsObj A b = fun x ↦ ((A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b)) / (x ⬝ᵥ x + 1) := by rfl

@[simp, grind =]
lemma trtlsObj_apply {n : Type*} [Fintype n] (A : Matrix n n ℝ) (b : n → ℝ) (x : n → ℝ) :
    trtlsObj A b x = ((A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b)) / (x ⬝ᵥ x + 1) := by rfl

/-- Global minimizer predicate for `(TRTLS)`. -/
@[nolint defsWithUnderscore]
def IsTrtlsGlobalMin {n : Type*} [Fintype n] (A : Matrix n n ℝ) (b : n → ℝ) (m M : ℝ)
    (xStar : n → ℝ) : Prop :=
  xStar ∈ trtlsFeasibleSet n m M ∧
    ∀ x ∈ trtlsFeasibleSet n m M, trtlsObj A b xStar ≤ trtlsObj A b x

lemma isTrtlsGlobalMin_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) (b : n → ℝ) (m M : ℝ)
    (xStar : n → ℝ) :
    IsTrtlsGlobalMin A b m M xStar =
      (xStar ∈ trtlsFeasibleSet n m M ∧
        ∀ x ∈ trtlsFeasibleSet n m M, trtlsObj A b xStar ≤ trtlsObj A b x) := by rfl

@[grind =]
lemma isTrtlsGlobalMin_iff {n : Type*} [Fintype n] {A : Matrix n n ℝ} {b : n → ℝ} {m M : ℝ}
    {xStar : n → ℝ} :
    IsTrtlsGlobalMin A b m M xStar ↔
      xStar ∈ trtlsFeasibleSet n m M ∧
        ∀ x ∈ trtlsFeasibleSet n m M, trtlsObj A b xStar ≤ trtlsObj A b x := Iff.rfl

/-- Charnes--Cooper homogenized feasible set
`{(y, z) | m * z ^ 2 ≤ y ⬝ᵥ y ∧ y ⬝ᵥ y ≤ M * z ^ 2 ∧ y ⬝ᵥ y + z ^ 2 = 1}` of `(TRTLS)`. -/
@[nolint defsWithUnderscore]
def trtlsHomogFeasibleSet (n : Type*) [Fintype n] (m M : ℝ) : Set ((n → ℝ) × ℝ) :=
  {p : (n → ℝ) × ℝ |
    m * p.2 ^ 2 ≤ p.1 ⬝ᵥ p.1 ∧ p.1 ⬝ᵥ p.1 ≤ M * p.2 ^ 2 ∧ p.1 ⬝ᵥ p.1 + p.2 ^ 2 = 1}

lemma trtlsHomogFeasibleSet_def (n : Type*) [Fintype n] (m M : ℝ) :
    trtlsHomogFeasibleSet n m M =
      {p : (n → ℝ) × ℝ |
        m * p.2 ^ 2 ≤ p.1 ⬝ᵥ p.1 ∧ p.1 ⬝ᵥ p.1 ≤ M * p.2 ^ 2 ∧ p.1 ⬝ᵥ p.1 + p.2 ^ 2 = 1} := by rfl

@[grind =]
lemma mem_trtlsHomogFeasibleSet_iff {n : Type*} [Fintype n] {m M : ℝ} {p : (n → ℝ) × ℝ} :
    p ∈ trtlsHomogFeasibleSet n m M ↔
      m * p.2 ^ 2 ≤ p.1 ⬝ᵥ p.1 ∧ p.1 ⬝ᵥ p.1 ≤ M * p.2 ^ 2 ∧ p.1 ⬝ᵥ p.1 + p.2 ^ 2 = 1 := Iff.rfl

/-- Charnes--Cooper homogenized objective `(A *ᵥ y - z • b) ⬝ᵥ (A *ᵥ y - z • b)` of `(TRTLS)`. -/
@[nolint defsWithUnderscore]
def trtlsHomogObj {n : Type*} [Fintype n] (A : Matrix n n ℝ) (b : n → ℝ)
    (p : (n → ℝ) × ℝ) : ℝ :=
  (A *ᵥ p.1 - p.2 • b) ⬝ᵥ (A *ᵥ p.1 - p.2 • b)

lemma trtlsHomogObj_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) (b : n → ℝ) :
    trtlsHomogObj A b =
      fun p : (n → ℝ) × ℝ ↦ (A *ᵥ p.1 - p.2 • b) ⬝ᵥ (A *ᵥ p.1 - p.2 • b) := by rfl

@[simp, grind =]
lemma trtlsHomogObj_apply {n : Type*} [Fintype n] (A : Matrix n n ℝ) (b : n → ℝ)
    (p : (n → ℝ) × ℝ) :
    trtlsHomogObj A b p = (A *ᵥ p.1 - p.2 • b) ⬝ᵥ (A *ᵥ p.1 - p.2 • b) := by rfl

/-- Expanded quadratic form identity `y ⬝ᵥ (Aᵀ * A) *ᵥ y - 2 * ((Aᵀ *ᵥ b) ⬝ᵥ y) * z + (b ⬝ᵥ b) * z²`
for `trtlsHomogObj`. -/
theorem trtlsHomogObj_eq_expanded {n : Type*} [Fintype n] (A : Matrix n n ℝ) (b : n → ℝ)
    (y : n → ℝ) (z : ℝ) :
    trtlsHomogObj A b (y, z) =
      y ⬝ᵥ (Aᵀ * A) *ᵥ y - 2 * ((Aᵀ *ᵥ b) ⬝ᵥ y) * z + (b ⬝ᵥ b) * z ^ 2 := by
  rw [trtlsHomogObj_apply]
  have h1 : (A *ᵥ y) ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (Aᵀ * A) *ᵥ y := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct_comm]
  have h2 : (A *ᵥ y) ⬝ᵥ b = (Aᵀ *ᵥ b) ⬝ᵥ y := by
    rw [dotProduct_comm (A *ᵥ y) b, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct_comm]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm b (A *ᵥ y), h1, h2]
  ring

/-- Global minimizer predicate for Charnes--Cooper homogenized `(TRTLS)`. -/
@[nolint defsWithUnderscore]
def IsTrtlsHomogGlobalMin {n : Type*} [Fintype n] (A : Matrix n n ℝ) (b : n → ℝ) (m M : ℝ)
    (yStar : n → ℝ) (zStar : ℝ) : Prop :=
  (yStar, zStar) ∈ trtlsHomogFeasibleSet n m M ∧
    ∀ p ∈ trtlsHomogFeasibleSet n m M, trtlsHomogObj A b (yStar, zStar) ≤ trtlsHomogObj A b p

lemma isTrtlsHomogGlobalMin_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) (b : n → ℝ)
    (m M : ℝ) (yStar : n → ℝ) (zStar : ℝ) :
    IsTrtlsHomogGlobalMin A b m M yStar zStar =
      ((yStar, zStar) ∈ trtlsHomogFeasibleSet n m M ∧
        ∀ p ∈ trtlsHomogFeasibleSet n m M,
          trtlsHomogObj A b (yStar, zStar) ≤ trtlsHomogObj A b p) := by rfl

@[grind =]
lemma isTrtlsHomogGlobalMin_iff {n : Type*} [Fintype n] {A : Matrix n n ℝ} {b : n → ℝ}
    {m M : ℝ} {yStar : n → ℝ} {zStar : ℝ} :
    IsTrtlsHomogGlobalMin A b m M yStar zStar ↔
      (yStar, zStar) ∈ trtlsHomogFeasibleSet n m M ∧
        ∀ p ∈ trtlsHomogFeasibleSet n m M,
          trtlsHomogObj A b (yStar, zStar) ≤ trtlsHomogObj A b p := Iff.rfl

/-- Homogenized `(n ⊕ Unit)` objective matrix
`Matrix.homogQuadMatrix (Aᵀ * A) (-(Aᵀ *ᵥ b)) (b ⬝ᵥ b)` for `(TRTLS)`. -/
@[nolint defsWithUnderscore]
def trtlsMat₀ {n : Type*} [Fintype n] (A : Matrix n n ℝ) (b : n → ℝ) :
    Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  Matrix.homogQuadMatrix (Aᵀ * A) (-(Aᵀ *ᵥ b)) (b ⬝ᵥ b)

lemma trtlsMat₀_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) (b : n → ℝ) :
    trtlsMat₀ A b = Matrix.homogQuadMatrix (Aᵀ * A) (-(Aᵀ *ᵥ b)) (b ⬝ᵥ b) := by rfl

/-- Unit-sphere `(n ⊕ Unit)` identity matrix representing `y ⬝ᵥ y + z ^ 2` without requiring a
`[DecidableEq n]` binder. -/
@[nolint defsWithUnderscore]
noncomputable def trtlsSphereMat (n : Type*) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  Matrix.of fun p q ↦ by classical exact if p = q then 1 else 0

lemma trtlsSphereMat_def (n : Type*) :
    trtlsSphereMat n = Matrix.of fun p q ↦ by classical exact if p = q then 1 else 0 := by rfl

private lemma dotProduct_self_nonneg {n : Type*} [Fintype n] (x : n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_trtlsMat₀_mulVec {n : Type*} [Fintype n] (A : Matrix n n ℝ) (b : n → ℝ)
    (w : n ⊕ Unit → ℝ) :
    w ⬝ᵥ trtlsMat₀ A b *ᵥ w = trtlsHomogObj A b (w ∘ Sum.inl, w (Sum.inr ())) := by
  have hw : w = Sum.elim (w ∘ Sum.inl) (fun _ : Unit ↦ w (Sum.inr ())) := by
    ext (i | ⟨⟩) <;> rfl
  conv_lhs => rw [hw]
  rw [trtlsMat₀_def, Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec,
    trtlsHomogObj_eq_expanded]
  simp only [neg_dotProduct]
  ring

private lemma dotProduct_trtlsSphereMat_mulVec {n : Type*} [Fintype n] (w : n ⊕ Unit → ℝ) :
    w ⬝ᵥ trtlsSphereMat n *ᵥ w = (w ∘ Sum.inl) ⬝ᵥ (w ∘ Sum.inl) + (w (Sum.inr ())) ^ 2 := by
  classical
  have h1 : trtlsSphereMat n = 1 := by ext p q; simp [trtlsSphereMat, Matrix.one_apply]
  rw [h1, Matrix.one_mulVec]
  have hw : w = Sum.elim (w ∘ Sum.inl) (fun _ : Unit ↦ w (Sum.inr ())) := by
    ext (i | ⟨⟩) <;> rfl
  rw [hw, sumElim_dotProduct_sumElim]
  simp [dotProduct, sq]

private lemma dotProduct_hbgtrsUnitMat_mulVec {n : Type*} [Fintype n] (z : n ⊕ Unit → ℝ) :
    z ⬝ᵥ hbgtrsUnitMat n *ᵥ z = (z (Sum.inr ())) ^ 2 := by
  have hz : z = Sum.elim (z ∘ Sum.inl) (fun _ : Unit ↦ z (Sum.inr ())) := by
    ext (i | ⟨⟩) <;> rfl
  rw [hz, hbgtrsUnitMat_def, Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec]
  simp [dotProduct, sq]

/-- **Charnes--Cooper bilateral bound equivalence**: for `0 ≤ m`, `m < M`, and unit-sphere pair
`(y, z)` satisfying `y ⬝ᵥ y + z ^ 2 = 1`, the cone constraints
`m * z ^ 2 ≤ y ⬝ᵥ y ∧ y ⬝ᵥ y ≤ M * z ^ 2` are equivalent to
`1 / (M + 1) ≤ z ^ 2 ∧ z ^ 2 ≤ 1 / (m + 1)`. -/
theorem trtls_cone_bounds_iff_z_sq_bounds {n : Type*} [Fintype n] {m M : ℝ}
    (hm : 0 ≤ m) (hmM : m < M) {y : n → ℝ} {z : ℝ} (hsphere : y ⬝ᵥ y + z ^ 2 = 1) :
    (m * z ^ 2 ≤ y ⬝ᵥ y ∧ y ⬝ᵥ y ≤ M * z ^ 2) ↔
      (1 / (M + 1) ≤ z ^ 2 ∧ z ^ 2 ≤ 1 / (m + 1)) := by
  have hm1_pos : 0 < m + 1 := by linarith
  have hM1_pos : 0 < M + 1 := by linarith
  have hy_eq : y ⬝ᵥ y = 1 - z ^ 2 := by linarith
  rw [hy_eq, div_le_iff₀ hM1_pos, le_div_iff₀ hm1_pos]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- **Necessity of excluding `m ≤ -1` in the Charnes--Cooper bound equivalence**: for `m = -2` and
`M = 1`, the unit-sphere pair `(y, z) = (0, 1)` satisfies `m * z ^ 2 ≤ y ⬝ᵥ y ≤ M * z ^ 2`
while `z ^ 2 ≤ 1 / (m + 1)` fails (`1 ≤ -1` is false). -/
theorem exists_trtls_cone_bounds_ne_z_sq_bounds_of_lt_neg_one :
    ∃ (y : Fin 1 → ℝ) (z m M : ℝ),
      m < M ∧ y ⬝ᵥ y + z ^ 2 = 1 ∧
      (m * z ^ 2 ≤ y ⬝ᵥ y ∧ y ⬝ᵥ y ≤ M * z ^ 2) ∧
      ¬ (1 / (M + 1) ≤ z ^ 2 ∧ z ^ 2 ≤ 1 / (m + 1)) := by
  refine ⟨0, 1, -2, 1, by norm_num, by simp, ⟨by simp, by simp⟩, ?_⟩
  rintro ⟨_, hz⟩
  norm_num at hz

/-- **Unconditional `(HQPB)` regularity and boundedness below for `(TRTLS)`**: for
`2 ≤ Fintype.card n`, `0 ≤ m`, and `m < M`, the Charnes--Cooper `(HQPB)` reformulation
`(trtlsMat₀ A b, hbgtrsUnitMat n, trtlsSphereMat n)` with bounds
`(1 / (M + 1), 1 / (m + 1), 1, 1)` satisfies every `(HQPB)` hypothesis and is bounded below by
`0`. -/
theorem trtls_satisfies_hqpb_assumptions_and_bddBelow {n : Type*} [Fintype n]
    (hn : 2 ≤ Fintype.card n) (A : Matrix n n ℝ) (b : n → ℝ) {m M : ℝ}
    (hm : 0 ≤ m) (hmM : m < M) :
    3 ≤ Fintype.card (n ⊕ Unit) ∧
    (trtlsMat₀ A b).IsSymm ∧ (hbgtrsUnitMat n).IsSymm ∧ (trtlsSphereMat n).IsSymm ∧
    (∃ s₀ s₁ s₂ : ℝ,
      (s₀ • trtlsMat₀ A b + s₁ • hbgtrsUnitMat n + s₂ • trtlsSphereMat n).PosDef) ∧
    1 / (M + 1) < 1 / (m + 1) ∧
    (∃ wBar wBar' : n ⊕ Unit → ℝ,
      1 / (M + 1) < wBar ⬝ᵥ hbgtrsUnitMat n *ᵥ wBar ∧
        wBar ⬝ᵥ hbgtrsUnitMat n *ᵥ wBar < 1 / (m + 1) ∧
        wBar ⬝ᵥ trtlsSphereMat n *ᵥ wBar < 1 ∧
      1 / (M + 1) < wBar' ⬝ᵥ hbgtrsUnitMat n *ᵥ wBar' ∧
        wBar' ⬝ᵥ hbgtrsUnitMat n *ᵥ wBar' < 1 / (m + 1) ∧
        1 < wBar' ⬝ᵥ trtlsSphereMat n *ᵥ wBar') ∧
    BddBelow ((fun w : n ⊕ Unit → ℝ ↦ w ⬝ᵥ trtlsMat₀ A b *ᵥ w) ''
      hqpbFeasibleSet (hbgtrsUnitMat n) (trtlsSphereMat n) (1 / (M + 1)) (1 / (m + 1)) 1 1) := by
  classical
  have hcard : 3 ≤ Fintype.card (n ⊕ Unit) := by
    rw [Fintype.card_sum]; have : Fintype.card Unit = 1 := Fintype.card_unique; omega
  have hAtA_symm : (Aᵀ * A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hsphere_eq_one : trtlsSphereMat n = 1 := by
    ext p q; simp [trtlsSphereMat, Matrix.one_apply]
  have hm1_pos : 0 < m + 1 := by linarith
  have hM1_pos : 0 < M + 1 := by linarith
  have hlt_inv : 1 / (M + 1) < 1 / (m + 1) :=
    one_div_lt_one_div_of_lt hm1_pos (by linarith)
  have hle_one : 1 / (m + 1) ≤ 1 := by rw [div_le_iff₀ hm1_pos]; linarith
  let c : ℝ := (1 / (M + 1) + 1 / (m + 1)) / 2
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_lt1 : c < 1 := by dsimp [c]; linarith
  let z₀ : ℝ := Real.sqrt c
  have hz₀_sq : z₀ ^ 2 = c := Real.sq_sqrt hc_pos.le
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card n)
  let y' : n → ℝ := (2 : ℝ) • Pi.single i₀ 1
  have hy'_dot : y' ⬝ᵥ y' = 4 := by
    simp [y', dotProduct, Pi.single_apply]; norm_num
  let wBar : n ⊕ Unit → ℝ := Sum.elim 0 (fun _ : Unit ↦ z₀)
  let wBar' : n ⊕ Unit → ℝ := Sum.elim y' (fun _ : Unit ↦ z₀)
  refine ⟨hcard, hAtA_symm.homogQuadMatrix _ _,
    by rw [hbgtrsUnitMat_def]; exact Matrix.isSymm_zero.homogQuadMatrix 0 1,
    by rw [hsphere_eq_one]; exact Matrix.isSymm_one,
    ⟨0, 0, 1, by simpa [hsphere_eq_one] using Matrix.PosDef.one⟩,
    hlt_inv, ⟨wBar, wBar', ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨0, ?_⟩⟩
  · rw [dotProduct_hbgtrsUnitMat_mulVec]; change 1 / (M + 1) < z₀ ^ 2
    rw [hz₀_sq]; dsimp [c]; linarith
  · rw [dotProduct_hbgtrsUnitMat_mulVec]; change z₀ ^ 2 < 1 / (m + 1)
    rw [hz₀_sq]; dsimp [c]; linarith
  · rw [dotProduct_trtlsSphereMat_mulVec]; change (0 : n → ℝ) ⬝ᵥ 0 + z₀ ^ 2 < 1
    simp [hz₀_sq, hc_lt1]
  · rw [dotProduct_hbgtrsUnitMat_mulVec]; change 1 / (M + 1) < z₀ ^ 2
    rw [hz₀_sq]; dsimp [c]; linarith
  · rw [dotProduct_hbgtrsUnitMat_mulVec]; change z₀ ^ 2 < 1 / (m + 1)
    rw [hz₀_sq]; dsimp [c]; linarith
  · rw [dotProduct_trtlsSphereMat_mulVec]; change y' ⬝ᵥ y' + z₀ ^ 2 > 1; linarith
  · rintro _ ⟨w, -, rfl⟩
    change 0 ≤ w ⬝ᵥ trtlsMat₀ A b *ᵥ w
    rw [dotProduct_trtlsMat₀_mulVec, trtlsHomogObj_apply]
    exact dotProduct_self_nonneg _

private lemma trtlsHomogObj_eq_trtlsObj_of_sphere {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (b : n → ℝ) {y : n → ℝ} {z : ℝ} (hz : z ≠ 0)
    (hsphere : y ⬝ᵥ y + z ^ 2 = 1) :
    trtlsHomogObj A b (y, z) = trtlsObj A b (z⁻¹ • y) := by
  have hy_eq : y = z • (z⁻¹ • y) := (smul_inv_smul₀ hz y).symm
  have hdenom : (z⁻¹ • y) ⬝ᵥ (z⁻¹ • y) + 1 = 1 / z ^ 2 := by
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp [hz]
    linarith
  rw [trtlsObj_apply, hdenom, trtlsHomogObj_apply]
  have hvec : A *ᵥ y - z • b = z • (A *ᵥ (z⁻¹ • y) - b) := by
    conv_lhs => rw [hy_eq]
    rw [Matrix.mulVec_smul, smul_sub]
  rw [hvec, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  field_simp [hz]; ring

/-- Exact equality of objective value sets across `(TRTLS)`, its Charnes--Cooper homogenization,
and its `(HQPB)` matrix representation under `0 ≤ m` and `m < M`. -/
theorem image_trtlsHomogObj_eq_image_trtlsObj {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (b : n → ℝ) {m M : ℝ} (hm : 0 ≤ m) (hmM : m < M) :
    trtlsHomogObj A b '' trtlsHomogFeasibleSet n m M =
      trtlsObj A b '' trtlsFeasibleSet n m M ∧
    (fun w : n ⊕ Unit → ℝ ↦ w ⬝ᵥ trtlsMat₀ A b *ᵥ w) ''
        hqpbFeasibleSet (hbgtrsUnitMat n) (trtlsSphereMat n) (1 / (M + 1)) (1 / (m + 1)) 1 1 =
      trtlsHomogObj A b '' trtlsHomogFeasibleSet n m M := by
  refine ⟨?_, ?_⟩
  · ext v; constructor
    · rintro ⟨⟨y, z⟩, ⟨hmz, hMz, hsph⟩, rfl⟩
      have hbounds := (trtls_cone_bounds_iff_z_sq_bounds hm hmM hsph).mp ⟨hmz, hMz⟩
      have hM1_pos : 0 < 1 / (M + 1) := div_pos zero_lt_one (by linarith)
      have hz_sq_pos : 0 < z ^ 2 := hM1_pos.trans_le hbounds.1
      have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_sq_pos
      have hx_dot : (z⁻¹ • y) ⬝ᵥ (z⁻¹ • y) = (y ⬝ᵥ y) / z ^ 2 := by
        simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]; field_simp [hz_ne]
      refine ⟨z⁻¹ • y, ⟨?_, ?_⟩, (trtlsHomogObj_eq_trtlsObj_of_sphere A b hz_ne hsph).symm⟩
      · rw [hx_dot, le_div_iff₀ hz_sq_pos]; exact hmz
      · rw [hx_dot, div_le_iff₀ hz_sq_pos]; exact hMz
    · rintro ⟨x, ⟨hxm, hxM⟩, rfl⟩
      have hden_pos : 0 < x ⬝ᵥ x + 1 := by linarith [dotProduct_self_nonneg x]
      let z : ℝ := (Real.sqrt (x ⬝ᵥ x + 1))⁻¹
      have hz_ne : z ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hden_pos).ne'
      have hz_sq : z ^ 2 = 1 / (x ⬝ᵥ x + 1) := by
        dsimp [z]; rw [inv_pow, Real.sq_sqrt hden_pos.le, one_div]
      let y : n → ℝ := z • x
      have hy_dot : y ⬝ᵥ y = z ^ 2 * (x ⬝ᵥ x) := by
        simp only [y, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      have hsph : y ⬝ᵥ y + z ^ 2 = 1 := by
        rw [hy_dot, hz_sq]; field_simp [hden_pos.ne']
      have hz_inv_y : z⁻¹ • y = x := inv_smul_smul₀ hz_ne x
      refine ⟨(y, z), ⟨?_, ?_, hsph⟩, ?_⟩
      · rw [hy_dot]; nlinarith [sq_nonneg z]
      · rw [hy_dot]; nlinarith [sq_nonneg z]
      · rw [trtlsHomogObj_eq_trtlsObj_of_sphere A b hz_ne hsph, hz_inv_y]
  · ext v; constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_hqpbFeasibleSet_iff] at hw
      rcases hw with ⟨hz1, hz2, hs1, hs2⟩
      rw [dotProduct_hbgtrsUnitMat_mulVec] at hz1 hz2
      rw [dotProduct_trtlsSphereMat_mulVec] at hs1 hs2
      have hsph : (w ∘ Sum.inl) ⬝ᵥ (w ∘ Sum.inl) + (w (Sum.inr ())) ^ 2 = 1 :=
        le_antisymm hs2 hs1
      have hcone := (trtls_cone_bounds_iff_z_sq_bounds hm hmM hsph).mpr ⟨hz1, hz2⟩
      exact ⟨(w ∘ Sum.inl, w (Sum.inr ())), ⟨hcone.1, hcone.2, hsph⟩,
        (dotProduct_trtlsMat₀_mulVec A b w).symm⟩
    · rintro ⟨⟨y, z⟩, ⟨hmz, hMz, hsph⟩, rfl⟩
      have hbounds := (trtls_cone_bounds_iff_z_sq_bounds hm hmM hsph).mp ⟨hmz, hMz⟩
      let w : n ⊕ Unit → ℝ := Sum.elim y (fun _ : Unit ↦ z)
      have hwy : w ∘ Sum.inl = y := rfl
      have hwz : w (Sum.inr ()) = z := rfl
      refine ⟨w, mem_hqpbFeasibleSet_iff.mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [dotProduct_hbgtrsUnitMat_mulVec, hwz]; exact hbounds.1
      · rw [dotProduct_hbgtrsUnitMat_mulVec, hwz]; exact hbounds.2
      · rw [dotProduct_trtlsSphereMat_mulVec, hwy, hwz, hsph]
      · rw [dotProduct_trtlsSphereMat_mulVec, hwy, hwz, hsph]
      · change w ⬝ᵥ trtlsMat₀ A b *ᵥ w = trtlsHomogObj A b (y, z)
        rw [dotProduct_trtlsMat₀_mulVec, hwy, hwz]

/-- Equal `ℝ` optimal values between Charnes--Cooper homogenized `(TRTLS)` and `(TRTLS)` under
`0 ≤ m` and `m < M`. -/
theorem sInf_trtlsHomog_eq_sInf_trtls {n : Type*} [Fintype n] (A : Matrix n n ℝ) (b : n → ℝ)
    {m M : ℝ} (hm : 0 ≤ m) (hmM : m < M) :
    sInf (trtlsHomogObj A b '' trtlsHomogFeasibleSet n m M) =
      sInf (trtlsObj A b '' trtlsFeasibleSet n m M) := by
  rw [(image_trtlsHomogObj_eq_image_trtlsObj A b hm hmM).1]

/-- **Charnes--Cooper global minimizer correspondence (homogenized to original)**: under `0 ≤ m`
and `m < M`, `(yStar, zStar)` is a global minimizer of Charnes--Cooper homogenized `(TRTLS)` if
and only if `yStar ⬝ᵥ yStar + zStar ^ 2 = 1`, `zStar ≠ 0`, and `zStar⁻¹ • yStar` is a global
minimizer of `(TRTLS)`. -/
theorem isTrtlsHomogGlobalMin_iff_charnesCooper {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} {b : n → ℝ} {m M : ℝ} (hm : 0 ≤ m) (hmM : m < M)
    {yStar : n → ℝ} {zStar : ℝ} :
    IsTrtlsHomogGlobalMin A b m M yStar zStar ↔
      yStar ⬝ᵥ yStar + zStar ^ 2 = 1 ∧ zStar ≠ 0 ∧
        IsTrtlsGlobalMin A b m M (zStar⁻¹ • yStar) := by
  rw [isTrtlsHomogGlobalMin_iff, isTrtlsGlobalMin_iff]
  constructor
  · rintro ⟨⟨hmz, hMz, hsph⟩, hopt⟩
    have hbounds := (trtls_cone_bounds_iff_z_sq_bounds hm hmM hsph).mp ⟨hmz, hMz⟩
    have hz_sq_pos : 0 < zStar ^ 2 :=
      (div_pos zero_lt_one (by linarith : 0 < M + 1)).trans_le hbounds.1
    have hz_ne : zStar ≠ 0 := fun h0 ↦ by simp [h0] at hz_sq_pos
    have hx_dot : (zStar⁻¹ • yStar) ⬝ᵥ (zStar⁻¹ • yStar) = (yStar ⬝ᵥ yStar) / zStar ^ 2 := by
      simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]; field_simp [hz_ne]
    refine ⟨hsph, hz_ne, ⟨⟨?_, ?_⟩, fun x hx ↦ ?_⟩⟩
    · rw [hx_dot, le_div_iff₀ hz_sq_pos]; exact hmz
    · rw [hx_dot, div_le_iff₀ hz_sq_pos]; exact hMz
    · rw [← trtlsHomogObj_eq_trtlsObj_of_sphere A b hz_ne hsph]
      have hden_pos : 0 < x ⬝ᵥ x + 1 := by linarith [dotProduct_self_nonneg x]
      let z : ℝ := (Real.sqrt (x ⬝ᵥ x + 1))⁻¹
      have hz'_ne : z ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hden_pos).ne'
      have hz'_sq : z ^ 2 = 1 / (x ⬝ᵥ x + 1) := by
        dsimp [z]; rw [inv_pow, Real.sq_sqrt hden_pos.le, one_div]
      let y : n → ℝ := z • x
      have hy_dot : y ⬝ᵥ y = z ^ 2 * (x ⬝ᵥ x) := by
        simp only [y, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      have hsph' : y ⬝ᵥ y + z ^ 2 = 1 := by
        rw [hy_dot, hz'_sq]; field_simp [hden_pos.ne']
      have hfeas : (y, z) ∈ trtlsHomogFeasibleSet n m M :=
        ⟨by change m * z ^ 2 ≤ y ⬝ᵥ y; rw [hy_dot, mul_comm m (z ^ 2)];
            exact mul_le_mul_of_nonneg_left hx.1 (sq_nonneg z),
         by change y ⬝ᵥ y ≤ M * z ^ 2; rw [hy_dot, mul_comm M (z ^ 2)];
            exact mul_le_mul_of_nonneg_left hx.2 (sq_nonneg z),
         hsph'⟩
      have hle := hopt (y, z) hfeas
      rwa [trtlsHomogObj_eq_trtlsObj_of_sphere A b hz'_ne hsph', inv_smul_smul₀ hz'_ne x] at hle
  · rintro ⟨hsph, hz_ne, ⟨hxm, hxM⟩, hopt⟩
    have hy_dot : yStar ⬝ᵥ yStar = zStar ^ 2 * ((zStar⁻¹ • yStar) ⬝ᵥ (zStar⁻¹ • yStar)) := by
      have hy_eq : yStar = zStar • (zStar⁻¹ • yStar) := (smul_inv_smul₀ hz_ne yStar).symm
      conv_lhs => rw [hy_eq]
      simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
    refine ⟨⟨by rw [hy_dot]; nlinarith [sq_nonneg zStar],
      by rw [hy_dot]; nlinarith [sq_nonneg zStar], hsph⟩, ?_⟩
    rintro ⟨y, z⟩ ⟨hym, hyM, hysph⟩
    have hbounds := (trtls_cone_bounds_iff_z_sq_bounds hm hmM hysph).mp ⟨hym, hyM⟩
    have hz'_sq_pos : 0 < z ^ 2 :=
      (div_pos zero_lt_one (by linarith : 0 < M + 1)).trans_le hbounds.1
    have hz'_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz'_sq_pos
    have hx'_dot : (z⁻¹ • y) ⬝ᵥ (z⁻¹ • y) = (y ⬝ᵥ y) / z ^ 2 := by
      simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]; field_simp [hz'_ne]
    rw [trtlsHomogObj_eq_trtlsObj_of_sphere A b hz_ne hsph,
      trtlsHomogObj_eq_trtlsObj_of_sphere A b hz'_ne hysph]
    exact hopt (z⁻¹ • y) ⟨by rw [hx'_dot, le_div_iff₀ hz'_sq_pos]; exact hym,
      by rw [hx'_dot, div_le_iff₀ hz'_sq_pos]; exact hyM⟩

/-- **Charnes--Cooper global minimizer correspondence (original to homogenized)**: under `0 ≤ m`
and `m < M`, `xStar` is a global minimizer of `(TRTLS)` if and only if its Charnes--Cooper lift
`((Real.sqrt (xStar ⬝ᵥ xStar + 1))⁻¹ • xStar, (Real.sqrt (xStar ⬝ᵥ xStar + 1))⁻¹)` is a global
minimizer of Charnes--Cooper homogenized `(TRTLS)`. -/
theorem isTrtlsGlobalMin_iff_charnesCooper {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} {b : n → ℝ} {m M : ℝ} (hm : 0 ≤ m) (hmM : m < M) (xStar : n → ℝ) :
    IsTrtlsGlobalMin A b m M xStar ↔
      IsTrtlsHomogGlobalMin A b m M ((Real.sqrt (xStar ⬝ᵥ xStar + 1))⁻¹ • xStar)
        (Real.sqrt (xStar ⬝ᵥ xStar + 1))⁻¹ := by
  have hden_pos : 0 < xStar ⬝ᵥ xStar + 1 := by linarith [dotProduct_self_nonneg xStar]
  let zStar : ℝ := (Real.sqrt (xStar ⬝ᵥ xStar + 1))⁻¹
  have hz_ne : zStar ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hden_pos).ne'
  have hz_sq : zStar ^ 2 = 1 / (xStar ⬝ᵥ xStar + 1) := by
    dsimp [zStar]; rw [inv_pow, Real.sq_sqrt hden_pos.le, one_div]
  have hsph : (zStar • xStar) ⬝ᵥ (zStar • xStar) + zStar ^ 2 = 1 := by
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have : zStar * (zStar * (xStar ⬝ᵥ xStar)) + zStar ^ 2 = zStar ^ 2 * (xStar ⬝ᵥ xStar + 1) := by
      ring
    rw [this, hz_sq]; field_simp [hden_pos.ne']
  rw [isTrtlsHomogGlobalMin_iff_charnesCooper hm hmM]
  change IsTrtlsGlobalMin A b m M xStar ↔
    (zStar • xStar) ⬝ᵥ (zStar • xStar) + zStar ^ 2 = 1 ∧ zStar ≠ 0 ∧
      IsTrtlsGlobalMin A b m M (zStar⁻¹ • (zStar • xStar))
  rw [inv_smul_smul₀ hz_ne xStar]
  exact ⟨fun h ↦ ⟨hsph, hz_ne, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

/-- **Unconditional finite `ℝ`-valued strong duality for `(TRTLS)`**: for `2 ≤ Fintype.card n`,
`0 ≤ m`, and `m < M`, both the primal objective image of `(TRTLS)` and the `(HQPB)` semidefinite
dual objective image are nonempty and bounded, and the finite primal infimum of `(TRTLS)` equals
the `(HQPB)` semidefinite dual supremum. -/
theorem trtls_strong_duality_real {n : Type*} [Fintype n] (hn : 2 ≤ Fintype.card n)
    (A : Matrix n n ℝ) (b : n → ℝ) {m M : ℝ} (hm : 0 ≤ m) (hmM : m < M) :
    (trtlsObj A b '' trtlsFeasibleSet n m M).Nonempty ∧
    BddBelow (trtlsObj A b '' trtlsFeasibleSet n m M) ∧
    (hqpbDualObj (1 / (M + 1)) (1 / (m + 1)) 1 1 ''
      hqpbDualFeasibleSet (trtlsMat₀ A b) (hbgtrsUnitMat n) (trtlsSphereMat n)).Nonempty ∧
    BddAbove (hqpbDualObj (1 / (M + 1)) (1 / (m + 1)) 1 1 ''
      hqpbDualFeasibleSet (trtlsMat₀ A b) (hbgtrsUnitMat n) (trtlsSphereMat n)) ∧
    sInf (trtlsObj A b '' trtlsFeasibleSet n m M) =
      sSup (hqpbDualObj (1 / (M + 1)) (1 / (m + 1)) 1 1 ''
        hqpbDualFeasibleSet (trtlsMat₀ A b) (hbgtrsUnitMat n) (trtlsSphereMat n)) := by
  obtain ⟨hcard, hH₀, hH₁, hH₂, hHPD, hlt_inv, hHSl, hBdd⟩ :=
    trtls_satisfies_hqpb_assumptions_and_bddBelow hn A b hm hmM
  obtain ⟨himg_hom, himg_hqpb⟩ := image_trtlsHomogObj_eq_image_trtlsObj A b hm hmM
  have heq_img : (fun w : n ⊕ Unit → ℝ ↦ w ⬝ᵥ trtlsMat₀ A b *ᵥ w) ''
      hqpbFeasibleSet (hbgtrsUnitMat n) (trtlsSphereMat n) (1 / (M + 1)) (1 / (m + 1)) 1 1 =
      trtlsObj A b '' trtlsFeasibleSet n m M := himg_hqpb.trans himg_hom
  obtain ⟨hP_ne, hD_ne, hD_bdd, hsd⟩ := hqpb_strong_duality_real hcard hH₀ hH₁ hH₂
    (Or.inl hHPD) hlt_inv le_rfl (by simp only [lt_irrefl, ↓reduceIte]; exact hHSl) hBdd
  rw [heq_img] at hP_ne hBdd hsd
  exact ⟨hP_ne, hBdd, hD_ne, hD_bdd, hsd⟩

end TRTLS

end Papers.arxiv_2108_08517
