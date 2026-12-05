module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingzhai Fan, Xiaochun Fang, "Comparison
   properties of asymptotically tracially approximation C*-algebras", arXiv:2101.09881,
   https://arxiv.org/abs/2101.09881. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09881.CutDownCalculus

import PaperLib.Analysis.OperatorSpace.KadisonSchwarz

/-!
# Matrix Completely Positive Maps and Asymptotic Norm Preservation

Composition and matrix amplification of completely positive maps (`compCP`, `cstarMatrixCP`),
operator-norm bounds for $C^*$-algebra matrices and powers, and asymptotic multiplicativity and
isometry transfer from $\beta_n : B \to_{\mathrm{CP}} A$ to
$\beta_n \otimes \mathrm{id}_{\mathrm{M}_m} : \mathrm{M}_m(B) \to_{\mathrm{CP}} \mathrm{M}_m(A)$
(used in Lemma 2.4 of `arXiv:2101.09881v1`), formalized in Lean with standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.09881».compCP`, `Papers.«arxiv-2101.09881».map_star_cp`,
  `Papers.«arxiv-2101.09881».cstarMatrixCP`,
  `Papers.«arxiv-2101.09881».isContractiveCP_cstarMatrixCP`,
  `Papers.«arxiv-2101.09881».cstarMatrixCP_star`,
  `Papers.«arxiv-2101.09881».isStarProjection_cstarMatrixCP_one`: CP map composition,
  star-preservation, matrix lifting $\varphi \otimes \mathrm{id}_{\mathrm{M}_m}$, contractivity,
  and unit projection preservation.
- `Papers.«arxiv-2101.09881».norm_cstarMatrix_le_card_sq_mul`,
  `Papers.«arxiv-2101.09881».exists_entry_norm_ge`,
  `Papers.«arxiv-2101.09881».norm_star_mul_self_pow_two_pow`,
  `Papers.«arxiv-2101.09881».norm_pow_le_of_le_cstar`,
  `Papers.«arxiv-2101.09881».norm_pow_sub_pow_le_cstar`,
  `Papers.«arxiv-2101.09881».norm_cstarMatrixCP_mul_sub_le`,
  `Papers.«arxiv-2101.09881».map_pow_approx_cstarMatrix`,
  `Papers.«arxiv-2101.09881».lt_norm_cstarMatrixCP_of_pow_approx`: quantitative matrix-entry and
  $2^d$-power norm stability bounds for $C^*$-matrix CP maps.
- `Papers.«arxiv-2101.09881».tendsto_sum_zero`,
  `Papers.«arxiv-2101.09881».tendsto_cstarMatrixCP_mul_sub`,
  `Papers.«arxiv-2101.09881».tendsto_cstarMatrixCP_norm`,
  `Papers.«arxiv-2101.09881».exists_diag_pos_and_le_ofMatrixPos`,
  `Papers.«arxiv-2101.09881».nsmul_ofLevelOne_le_cstarMatrix`: asymptotic multiplicativity and
  isometry transfer to $\mathrm{M}_m(-)$, plus diagonal Cuntz subequivalence below matrix positives.

## Source correspondence

Source: Qingzhai Fan and Xiaochun Fang, `arXiv:2101.09881v1`.
- Section 2, Lemma 2.4 (`\label{lem:2.6}`, lines 172--176): matrix lifting of completely positive
  approximations and asymptotic isometry.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter
open scoped CStarAlgebra ComplexOrder Matrix Topology WithCStarModule

namespace Papers.arxiv_2101_09881

section MatrixCPHelpers

/-- Composition $\psi \circ \varphi$ of completely positive linear maps. -/
@[expose] def compCP {A₁ A₂ A₃ : Type*}
    [NonUnitalCStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
    [NonUnitalCStarAlgebra A₂] [PartialOrder A₂] [StarOrderedRing A₂]
    [NonUnitalCStarAlgebra A₃] [PartialOrder A₃] [StarOrderedRing A₃]
    (ψ : A₂ →CP A₃) (φ : A₁ →CP A₂) : A₁ →CP A₃ where
  toLinearMap := ψ.toLinearMap.comp φ.toLinearMap
  map_cstarMatrix_nonneg' _ M hM := by
    have hmap : M.map (ψ.toLinearMap.comp φ.toLinearMap) = (M.map φ).map ψ := by ext; rfl
    rw [hmap]; exact ψ.map_cstarMatrix_nonneg _ (φ.map_cstarMatrix_nonneg _ hM)

/-- Definitional equation for `compCP`. -/
lemma compCP_def {A₁ A₂ A₃ : Type*}
    [NonUnitalCStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
    [NonUnitalCStarAlgebra A₂] [PartialOrder A₂] [StarOrderedRing A₂]
    [NonUnitalCStarAlgebra A₃] [PartialOrder A₃] [StarOrderedRing A₃]
    (ψ : A₂ →CP A₃) (φ : A₁ →CP A₂) :
    ⇑(compCP ψ φ) = fun x ↦ ψ (φ x) := rfl

/-- Evaluation of `compCP ψ φ` at an element `x`. -/
@[simp, grind =] lemma compCP_apply {A₁ A₂ A₃ : Type*}
    [NonUnitalCStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
    [NonUnitalCStarAlgebra A₂] [PartialOrder A₂] [StarOrderedRing A₂]
    [NonUnitalCStarAlgebra A₃] [PartialOrder A₃] [StarOrderedRing A₃]
    (ψ : A₂ →CP A₃) (φ : A₁ →CP A₂) (x : A₁) : compCP ψ φ x = ψ (φ x) := rfl

/-- Every completely positive map between (possibly non-unital) $C^*$-algebras preserves $*$. -/
theorem map_star_cp {A₁ A₂ : Type*}
    [NonUnitalCStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
    [NonUnitalCStarAlgebra A₂] [PartialOrder A₂] [StarOrderedRing A₂]
    (φ : A₁ →CP A₂) (x : A₁) : φ (star x) = star (φ x) :=
  LinearMap.map_star_of_cstarMatrix_fin_two φ.toLinearMap
    (CompletelyPositiveMapClass.map_cstarMatrix_nonneg' φ 2) x

/-- Matrix amplification $\varphi \otimes \mathrm{id}_{\mathrm{M}_m} : \mathrm{M}_m(A_1) \to
\mathrm{M}_m(A_2)$ of a completely positive linear map $\varphi : A_1 \to A_2$. -/
@[expose] def cstarMatrixCP {A₁ A₂ : Type*}
    [NonUnitalCStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
    [NonUnitalCStarAlgebra A₂] [PartialOrder A₂] [StarOrderedRing A₂]
    (m : ℕ) (φ : A₁ →CP A₂) :
    CStarMatrix (Fin m) (Fin m) A₁ →CP CStarMatrix (Fin m) (Fin m) A₂ where
  toLinearMap := CStarMatrix.mapₗ φ.toLinearMap
  map_cstarMatrix_nonneg' _ M hM := by
    have hflat := φ.map_cstarMatrix_nonneg _
      ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff M).mpr hM)
    have hback := (CStarMatrix.blockNonUnitalStarAlgEquiv_symm_nonneg_iff _).mpr hflat
    have heq : CStarMatrix.blockNonUnitalStarAlgEquiv.symm
        ((CStarMatrix.blockNonUnitalStarAlgEquiv M).map φ) =
        M.map (CStarMatrix.mapₗ φ.toLinearMap) := by ext; rfl
    rwa [heq] at hback

/-- Definitional equation for `cstarMatrixCP`. -/
lemma cstarMatrixCP_def {A₁ A₂ : Type*}
    [NonUnitalCStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
    [NonUnitalCStarAlgebra A₂] [PartialOrder A₂] [StarOrderedRing A₂]
    (m : ℕ) (φ : A₁ →CP A₂) (X : CStarMatrix (Fin m) (Fin m) A₁) :
    cstarMatrixCP m φ X = CStarMatrix.mapₗ φ.toLinearMap X := rfl

/-- Entrywise evaluation of `cstarMatrixCP m φ`. -/
@[simp, grind =] lemma cstarMatrixCP_apply {A₁ A₂ : Type*}
    [NonUnitalCStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
    [NonUnitalCStarAlgebra A₂] [PartialOrder A₂] [StarOrderedRing A₂]
    (m : ℕ) (φ : A₁ →CP A₂) (X : CStarMatrix (Fin m) (Fin m) A₁) (i j : Fin m) :
    cstarMatrixCP m φ X i j = φ (X i j) := rfl

/-- Contractivity of `cstarMatrixCP m φ` for contractive CP maps $\varphi$. -/
theorem isContractiveCP_cstarMatrixCP {A₁ A₂ : Type*}
    [CStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
    [CStarAlgebra A₂] [PartialOrder A₂] [StarOrderedRing A₂]
    (m : ℕ) {φ : A₁ →CP A₂} (hφ : IsContractiveCP φ) :
    IsContractiveCP (cstarMatrixCP m φ) := by
  rw [isContractiveCP_iff_norm_map_one_le] at hφ ⊢
  have h1 : cstarMatrixCP m φ 1 =
      CStarMatrix.ofMatrix (Matrix.of fun i j : Fin m ↦ if i = j then φ 1 else 0) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [h1]; exact (CStarMatrix.norm_ofMatrix_diag_const_le m (φ 1)).trans hφ

/-- Star-preservation of `cstarMatrixCP m φ`. -/
theorem cstarMatrixCP_star {A₁ A₂ : Type*}
    [NonUnitalCStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
    [NonUnitalCStarAlgebra A₂] [PartialOrder A₂] [StarOrderedRing A₂]
    (m : ℕ) (φ : A₁ →CP A₂) (X : CStarMatrix (Fin m) (Fin m) A₁) :
    cstarMatrixCP m φ (star X) = star (cstarMatrixCP m φ X) := by
  ext i j; simp [CStarMatrix.star_apply, map_star_cp]

/-- If $\varphi(1)$ is a $*$-projection, then $(\varphi \otimes \mathrm{id}_{\mathrm{M}_m})(1)$ is
a $*$-projection. -/
theorem isStarProjection_cstarMatrixCP_one {A₁ A₂ : Type*}
    [CStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
    [CStarAlgebra A₂] [PartialOrder A₂] [StarOrderedRing A₂]
    (m : ℕ) {φ : A₁ →CP A₂} (hp : IsStarProjection (φ 1)) :
    IsStarProjection (cstarMatrixCP m φ 1) := by
  refine ⟨?_, ?_⟩
  · ext i j; simp only [CStarMatrix.mul_apply, cstarMatrixCP_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp [hp.isIdempotentElem.eq]
      · simp [hij]
    · intro k _ hk; simp [hk.symm]
    · simp
  · ext i j; by_cases hij : i = j
    · subst hij; simp [CStarMatrix.star_apply, hp.isSelfAdjoint.star_eq]
    · simp [CStarMatrix.star_apply, hij, Ne.symm hij]

/-- Matrix norm bound $\|M\| \le m^2 C$ when every entry of $M \in \mathrm{M}_m(A)$ satisfies
$\|M_{ij}\| \le C$. -/
theorem norm_cstarMatrix_le_card_sq_mul {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {m : ℕ} (M : CStarMatrix (Fin m) (Fin m) A) {C : ℝ}
    (h : ∀ i j : Fin m, ‖M i j‖ ≤ C) : ‖M‖ ≤ (m : ℝ) ^ 2 * C := by
  calc ‖M‖ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖M i j‖ := norm_cstarMatrix_rect_le_sum_entry M
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, C :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h i j
    _ = (m : ℝ) ^ 2 * C := by simp [sq, mul_assoc]

/-- For $m \ge 1$, every matrix $M \in \mathrm{M}_m(A)$ has an entry of norm at least $\|M\| / m^2$.
-/
theorem exists_entry_norm_ge {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {m : ℕ} (hm : 1 ≤ m) (M : CStarMatrix (Fin m) (Fin m) A) :
    ∃ i j : Fin m, ‖M‖ / (m : ℝ) ^ 2 ≤ ‖M i j‖ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    positivity
  by_contra hall; push Not at hall
  have hsum : ∑ i : Fin m, ∑ j : Fin m, ‖M i j‖ < ∑ _i : Fin m, ∑ _j : Fin m, ‖M‖ / (m : ℝ) ^ 2 :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun i _ ↦
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun j _ ↦ hall i j
  have hrhs : (∑ _i : Fin m, ∑ _j : Fin m, ‖M‖ / (m : ℝ) ^ 2) = ‖M‖ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, ← sq, mul_div_cancel₀ ‖M‖ hm_pos.ne']
  linarith [norm_cstarMatrix_rect_le_sum_entry M]

/-- Repeated $C^*$-identity $\|(X^* X)^{2^d}\| = \|X\|^{2^{d+1}}$. -/
theorem norm_star_mul_self_pow_two_pow {C : Type*} [CStarAlgebra C] (X : C) (d : ℕ) :
    ‖(star X * X) ^ (2 ^ d)‖ = ‖X‖ ^ (2 ^ (d + 1)) := by
  induction d with
  | zero => simp [sq, CStarRing.norm_star_mul_self]
  | succ d ih =>
    have hsa : IsSelfAdjoint ((star X * X) ^ (2 ^ d)) :=
      (IsSelfAdjoint.star_mul_self X).pow (2 ^ d)
    calc ‖(star X * X) ^ (2 ^ (d + 1))‖
        = ‖star ((star X * X) ^ (2 ^ d)) * (star X * X) ^ (2 ^ d)‖ := by
          rw [pow_succ, mul_two, pow_add, hsa.star_eq]
      _ = ‖X‖ ^ (2 ^ (d + 2)) := by
          rw [CStarRing.norm_star_mul_self, ← sq, ih, ← pow_mul, ← pow_succ]

/-- Submultiplicative power bound $\|v^k\| \le M^k$ when $\|v\| \le M$ and $1 \le M$. -/
theorem norm_pow_le_of_le_cstar {C : Type*} [CStarAlgebra C] (v : C) {M : ℝ} (hM1 : 1 ≤ M)
    (hv : ‖v‖ ≤ M) (k : ℕ) : ‖v ^ k‖ ≤ M ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero]
    by_cases hC : Nontrivial C
    · exact norm_one.le
    · have : Subsingleton C := not_nontrivial_iff_subsingleton.mp hC
      rw [Subsingleton.elim (1 : C) 0, norm_zero]; exact zero_le_one
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans
      (mul_le_mul ih hv (norm_nonneg _) (pow_nonneg (zero_le_one.trans hM1) k))

/-- Quantitative power stability $\|u^k - v^k\| \le k M^k \|u - v\|$ for $\|u\|, \|v\| \le M$
with $1 \le M$. -/
theorem norm_pow_sub_pow_le_cstar {C : Type*} [CStarAlgebra C] (u v : C) {M : ℝ}
    (hM1 : 1 ≤ M) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) (k : ℕ) :
    ‖u ^ k - v ^ k‖ ≤ (k : ℝ) * M ^ k * ‖u - v‖ := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : u ^ (k + 1) - v ^ (k + 1) = (u ^ k - v ^ k) * u + v ^ k * (u - v) := by
      rw [pow_succ, pow_succ]; noncomm_ring
    have h1 : ‖(u ^ k - v ^ k) * u‖ ≤ (k : ℝ) * M ^ (k + 1) * ‖u - v‖ :=
      (norm_mul_le _ _).trans ((mul_le_mul ih hu (norm_nonneg _) (by positivity)).trans_eq
        (by rw [pow_succ]; ring))
    have h2 : ‖v ^ k * (u - v)‖ ≤ M ^ (k + 1) * ‖u - v‖ :=
      (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right
        ((norm_pow_le_of_le_cstar v hM1 hv k).trans (pow_le_pow_right₀ hM1 (Nat.le_succ k)))
        (norm_nonneg _)))
    calc ‖u ^ (k + 1) - v ^ (k + 1)‖
        ≤ ‖(u ^ k - v ^ k) * u‖ + ‖v ^ k * (u - v)‖ := hsplit ▸ norm_add_le _ _
      _ ≤ (k : ℝ) * M ^ (k + 1) * ‖u - v‖ + M ^ (k + 1) * ‖u - v‖ := add_le_add h1 h2
      _ = ((k + 1 : ℕ) : ℝ) * M ^ (k + 1) * ‖u - v‖ := by push_cast; ring

/-- Multiplicative defect bound for `cstarMatrixCP m φ` from entrywise bounds. -/
theorem norm_cstarMatrixCP_mul_sub_le {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {m : ℕ} (φ : A →CP B) (X Y : CStarMatrix (Fin m) (Fin m) A) {δ : ℝ}
    (hmul : ∀ i j l : Fin m, ‖φ (X i l * Y l j) - φ (X i l) * φ (Y l j)‖ ≤ δ) :
    ‖cstarMatrixCP m φ (X * Y) - cstarMatrixCP m φ X * cstarMatrixCP m φ Y‖ ≤
      (m : ℝ) ^ 3 * δ := by
  have h1 : ‖cstarMatrixCP m φ (X * Y) - cstarMatrixCP m φ X * cstarMatrixCP m φ Y‖ ≤
      (m : ℝ) ^ 2 * ((m : ℝ) * δ) :=
    norm_cstarMatrix_le_card_sq_mul _ fun i j ↦ by
      have hij : (cstarMatrixCP m φ (X * Y) - cstarMatrixCP m φ X * cstarMatrixCP m φ Y) i j =
          ∑ l : Fin m, (φ (X i l * Y l j) - φ (X i l) * φ (Y l j)) := by
        simp [CStarMatrix.mul_apply, map_sum, Finset.sum_sub_distrib]
      rw [hij]
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ ↦ hmul i j l).trans_eq (by simp))
  linarith [show (m : ℝ) ^ 2 * ((m : ℝ) * δ) = (m : ℝ) ^ 3 * δ by ring]

/-- Matrix-power defect bound for `cstarMatrixCP m φ` from entrywise multiplicative defects. -/
theorem map_pow_approx_cstarMatrix {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {m : ℕ} (φ : A →CP B) (hφc : IsContractiveCP φ) {W : CStarMatrix (Fin m) (Fin m) A}
    {M : ℝ} (hM1 : 1 ≤ M) (hWM : ‖W‖ ≤ M) :
    ∀ (k : ℕ) {δ : ℝ}, 0 ≤ δ →
      (∀ r ≤ k, ∀ i j l : Fin m, ‖φ ((W ^ r) i l * W l j) - φ ((W ^ r) i l) * φ (W l j)‖ ≤ δ) →
      ‖cstarMatrixCP m φ (W ^ (k + 1)) - (cstarMatrixCP m φ W) ^ (k + 1)‖ ≤
        (k : ℝ) * M ^ (k + 1) * (m : ℝ) ^ 3 * δ := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hφWM : ‖cstarMatrixCP m φ W‖ ≤ M := (isContractiveCP_cstarMatrixCP m hφc W).trans hWM
  intro k; induction k with
  | zero => intro _ _ _; simp
  | succ k ih =>
    intro δ hδ hmul
    have hsplit : cstarMatrixCP m φ (W ^ (k + 2)) - (cstarMatrixCP m φ W) ^ (k + 2) =
        (cstarMatrixCP m φ (W ^ (k + 1) * W) -
          cstarMatrixCP m φ (W ^ (k + 1)) * cstarMatrixCP m φ W) +
        (cstarMatrixCP m φ (W ^ (k + 1)) - (cstarMatrixCP m φ W) ^ (k + 1)) *
          cstarMatrixCP m φ W := by
      rw [pow_succ W (k + 1), pow_succ (cstarMatrixCP m φ W) (k + 1), sub_mul]; abel
    have hterm1 : ‖cstarMatrixCP m φ (W ^ (k + 1) * W) -
        cstarMatrixCP m φ (W ^ (k + 1)) * cstarMatrixCP m φ W‖ ≤
        M ^ (k + 2) * (m : ℝ) ^ 3 * δ := by
      have hm1 := norm_cstarMatrixCP_mul_sub_le φ (W ^ (k + 1)) W (hmul (k + 1) le_rfl)
      have h1M : 1 ≤ M ^ (k + 2) := one_le_pow₀ hM1
      calc _ ≤ (m : ℝ) ^ 3 * δ := hm1
        _ ≤ M ^ (k + 2) * ((m : ℝ) ^ 3 * δ) :=
            le_mul_of_one_le_left (by positivity) h1M
        _ = M ^ (k + 2) * (m : ℝ) ^ 3 * δ := by ring
    have hterm2 : ‖(cstarMatrixCP m φ (W ^ (k + 1)) - (cstarMatrixCP m φ W) ^ (k + 1)) *
        cstarMatrixCP m φ W‖ ≤ (k : ℝ) * M ^ (k + 2) * (m : ℝ) ^ 3 * δ := by
      have hih := ih hδ fun r hr i j l ↦ hmul r (hr.trans (Nat.le_succ k)) i j l
      exact (norm_mul_le _ _).trans ((mul_le_mul hih hφWM (norm_nonneg _) (by positivity)).trans_eq
        (by rw [pow_succ M (k + 1)]; ring))
    calc ‖cstarMatrixCP m φ (W ^ (k + 2)) - (cstarMatrixCP m φ W) ^ (k + 2)‖
        ≤ _ + _ := hsplit ▸ norm_add_le _ _
      _ ≤ M ^ (k + 2) * (m : ℝ) ^ 3 * δ + (k : ℝ) * M ^ (k + 2) * (m : ℝ) ^ 3 * δ :=
            add_le_add hterm1 hterm2
      _ = ((k + 1 : ℕ) : ℝ) * M ^ (k + 2) * (m : ℝ) ^ 3 * δ := by push_cast; ring

/-- A finite sum of sequences converging to $0$ converges to $0$. -/
theorem tendsto_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Asymptotic multiplicativity transfers from $\beta_n : B \to_{\mathrm{CP}} A$ to
`cstarMatrixCP m (β n)`. -/
theorem tendsto_cstarMatrixCP_mul_sub {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {m : ℕ} {β : ℕ → B →CP A}
    (hβmul : ∀ x y : B, Tendsto (fun n ↦ ‖β n (x * y) - β n x * β n y‖) atTop (𝓝 0))
    (X Y : CStarMatrix (Fin m) (Fin m) B) :
    Tendsto (fun n ↦
      ‖cstarMatrixCP m (β n) (X * Y) - cstarMatrixCP m (β n) X * cstarMatrixCP m (β n) Y‖)
      atTop (𝓝 0) := by
  have hbound (n : ℕ) :
      ‖cstarMatrixCP m (β n) (X * Y) - cstarMatrixCP m (β n) X * cstarMatrixCP m (β n) Y‖ ≤
        ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m, ‖β n (X i l * Y l j) - β n (X i l) * β n (Y l j)‖ :=
    (norm_cstarMatrix_rect_le_sum_entry _).trans <|
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        have hij : (cstarMatrixCP m (β n) (X * Y) -
            cstarMatrixCP m (β n) X * cstarMatrixCP m (β n) Y) i j =
            ∑ l : Fin m, (β n (X i l * Y l j) - β n (X i l) * β n (Y l j)) := by
          simp [CStarMatrix.mul_apply, map_sum, Finset.sum_sub_distrib]
        rw [hij]; exact norm_sum_le _ _
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound <|
    tendsto_sum_zero Finset.univ fun i _ ↦ tendsto_sum_zero Finset.univ fun j _ ↦
      tendsto_sum_zero Finset.univ fun l _ ↦ hβmul (X i l) (Y l j)

private lemma tendsto_cstarMatrixCP_pow_sub {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {m : ℕ} {β : ℕ → B →CP A} (hβc : ∀ n, IsContractiveCP (β n))
    (hβmul : ∀ x y : B, Tendsto (fun n ↦ ‖β n (x * y) - β n x * β n y‖) atTop (𝓝 0))
    (W : CStarMatrix (Fin m) (Fin m) B) :
    ∀ k : ℕ, Tendsto (fun n ↦
      ‖cstarMatrixCP m (β n) (W ^ (k + 1)) - (cstarMatrixCP m (β n) W) ^ (k + 1)‖) atTop (𝓝 0) := by
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    have h1 := tendsto_cstarMatrixCP_mul_sub (m := m) hβmul (W ^ (k + 1)) W
    have hbound (n : ℕ) :
        ‖cstarMatrixCP m (β n) (W ^ (k + 2)) - (cstarMatrixCP m (β n) W) ^ (k + 2)‖ ≤
          ‖cstarMatrixCP m (β n) (W ^ (k + 1) * W) -
            cstarMatrixCP m (β n) (W ^ (k + 1)) * cstarMatrixCP m (β n) W‖ +
          ‖cstarMatrixCP m (β n) (W ^ (k + 1)) - (cstarMatrixCP m (β n) W) ^ (k + 1)‖ * ‖W‖ := by
      have hsplit : cstarMatrixCP m (β n) (W ^ (k + 2)) - (cstarMatrixCP m (β n) W) ^ (k + 2) =
          (cstarMatrixCP m (β n) (W ^ (k + 1) * W) -
            cstarMatrixCP m (β n) (W ^ (k + 1)) * cstarMatrixCP m (β n) W) +
          (cstarMatrixCP m (β n) (W ^ (k + 1)) - (cstarMatrixCP m (β n) W) ^ (k + 1)) *
            cstarMatrixCP m (β n) W := by
        rw [pow_succ W (k + 1), pow_succ (cstarMatrixCP m (β n) W) (k + 1), sub_mul]; abel
      have hm_le := (norm_mul_le
        (cstarMatrixCP m (β n) (W ^ (k + 1)) - (cstarMatrixCP m (β n) W) ^ (k + 1))
        (cstarMatrixCP m (β n) W)).trans
        (mul_le_mul_of_nonneg_left (isContractiveCP_cstarMatrixCP m (hβc n) W) (norm_nonneg _))
      linarith [hsplit ▸ norm_add_le
        (cstarMatrixCP m (β n) (W ^ (k + 1) * W) -
          cstarMatrixCP m (β n) (W ^ (k + 1)) * cstarMatrixCP m (β n) W)
        ((cstarMatrixCP m (β n) (W ^ (k + 1)) - (cstarMatrixCP m (β n) W) ^ (k + 1)) *
          cstarMatrixCP m (β n) W)]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound (by simpa using h1.add (ih.mul_const ‖W‖))

/-- Lower norm estimate for `cstarMatrixCP m φ X` via $2^d$-th powers of $X^* X$. -/
theorem lt_norm_cstarMatrixCP_of_pow_approx {C₁ C₂ : Type*}
    [CStarAlgebra C₁] [PartialOrder C₁] [StarOrderedRing C₁]
    [CStarAlgebra C₂] [PartialOrder C₂] [StarOrderedRing C₂]
    {m : ℕ} (hm : 1 ≤ m) (φ : C₁ →CP C₂) (X : CStarMatrix (Fin m) (Fin m) C₁)
    {r : ℝ} (d : ℕ)
    (hr_pow : r ^ (2 ^ (d + 1)) < ‖X‖ ^ (2 ^ (d + 1)) / (4 * (m : ℝ) ^ 2))
    (h1 : ‖cstarMatrixCP m φ ((star X * X) ^ (2 ^ d)) -
      (cstarMatrixCP m φ (star X * X)) ^ (2 ^ d)‖ ≤ ‖X‖ ^ (2 ^ (d + 1)) / (4 * (m : ℝ) ^ 2))
    (h2 : ‖(cstarMatrixCP m φ (star X * X)) ^ (2 ^ d) -
      (star (cstarMatrixCP m φ X) * cstarMatrixCP m φ X) ^ (2 ^ d)‖ ≤
      ‖X‖ ^ (2 ^ (d + 1)) / (4 * (m : ℝ) ^ 2))
    {i₀ j₀ : Fin m}
    (h3 : ‖X‖ ^ (2 ^ (d + 1)) / (m : ℝ) ^ 2 - ‖X‖ ^ (2 ^ (d + 1)) / (4 * (m : ℝ) ^ 2) <
      ‖φ (((star X * X) ^ (2 ^ d)) i₀ j₀)‖) :
    r < ‖cstarMatrixCP m φ X‖ := by
  let W : CStarMatrix (Fin m) (Fin m) C₁ := star X * X
  let Z : CStarMatrix (Fin m) (Fin m) C₁ := W ^ (2 ^ d)
  let δ : ℝ := ‖X‖ ^ (2 ^ (d + 1)) / (4 * (m : ℝ) ^ 2)
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    positivity
  have hZ_lower : ‖X‖ ^ (2 ^ (d + 1)) / (m : ℝ) ^ 2 - δ < ‖cstarMatrixCP m φ Z‖ :=
    h3.trans_le (CStarMatrix.norm_entry_le_norm (M := cstarMatrixCP m φ Z) (i := i₀) (j := j₀))
  have hY_pow : ‖(star (cstarMatrixCP m φ X) * cstarMatrixCP m φ X) ^ (2 ^ d)‖ =
      ‖cstarMatrixCP m φ X‖ ^ (2 ^ (d + 1)) :=
    norm_star_mul_self_pow_two_pow (cstarMatrixCP m φ X) d
  have hdecomp : cstarMatrixCP m φ Z =
      (cstarMatrixCP m φ Z - (cstarMatrixCP m φ W) ^ (2 ^ d)) +
      ((cstarMatrixCP m φ W) ^ (2 ^ d) -
        (star (cstarMatrixCP m φ X) * cstarMatrixCP m φ X) ^ (2 ^ d)) +
      (star (cstarMatrixCP m φ X) * cstarMatrixCP m φ X) ^ (2 ^ d) := by abel
  have htri : ‖cstarMatrixCP m φ Z‖ ≤
      ‖cstarMatrixCP m φ Z - (cstarMatrixCP m φ W) ^ (2 ^ d)‖ +
      ‖(cstarMatrixCP m φ W) ^ (2 ^ d) -
        (star (cstarMatrixCP m φ X) * cstarMatrixCP m φ X) ^ (2 ^ d)‖ +
      ‖cstarMatrixCP m φ X‖ ^ (2 ^ (d + 1)) := by
    rw [← hY_pow]
    have ha1 := norm_add_le
      ((cstarMatrixCP m φ Z - (cstarMatrixCP m φ W) ^ (2 ^ d)) +
        ((cstarMatrixCP m φ W) ^ (2 ^ d) -
          (star (cstarMatrixCP m φ X) * cstarMatrixCP m φ X) ^ (2 ^ d)))
      ((star (cstarMatrixCP m φ X) * cstarMatrixCP m φ X) ^ (2 ^ d))
    have ha2 := norm_add_le
      (cstarMatrixCP m φ Z - (cstarMatrixCP m φ W) ^ (2 ^ d))
      ((cstarMatrixCP m φ W) ^ (2 ^ d) -
        (star (cstarMatrixCP m φ X) * cstarMatrixCP m φ X) ^ (2 ^ d))
    rw [← hdecomp] at ha1; linarith
  have hmid : ‖X‖ ^ (2 ^ (d + 1)) / (m : ℝ) ^ 2 - 3 * δ = δ := by dsimp [δ]; field_simp; ring
  have hpow_gt : r ^ (2 ^ (d + 1)) < ‖cstarMatrixCP m φ X‖ ^ (2 ^ (d + 1)) := by
    change ‖cstarMatrixCP m φ Z - (cstarMatrixCP m φ W) ^ (2 ^ d)‖ ≤ δ at h1
    change ‖(cstarMatrixCP m φ W) ^ (2 ^ d) -
      (star (cstarMatrixCP m φ X) * cstarMatrixCP m φ X) ^ (2 ^ d)‖ ≤ δ at h2
    linarith [show r ^ (2 ^ (d + 1)) < δ from hr_pow]
  by_contra hle; push Not at hle
  exact not_le_of_gt hpow_gt (pow_le_pow_left₀ (norm_nonneg _) hle _)

/-- Asymptotic isometry transfers from $\beta_n : B \to_{\mathrm{CP}} A$ to `cstarMatrixCP m (β n)`
for $m \ge 1$. -/
theorem tendsto_cstarMatrixCP_norm {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {m : ℕ} (hm : 1 ≤ m) {β : ℕ → B →CP A} (hβc : ∀ n, IsContractiveCP (β n))
    (hβmul : ∀ x y : B, Tendsto (fun n ↦ ‖β n (x * y) - β n x * β n y‖) atTop (𝓝 0))
    (hβnorm : ∀ x : B, Tendsto (fun n ↦ ‖β n x‖) atTop (𝓝 ‖x‖))
    (X : CStarMatrix (Fin m) (Fin m) B) :
    Tendsto (fun n ↦ ‖cstarMatrixCP m (β n) X‖) atTop (𝓝 ‖X‖) := by
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦
    Eventually.of_forall fun n ↦ (isContractiveCP_cstarMatrixCP m (hβc n) X).trans_lt hb⟩
  by_cases hb0 : b < 0
  · exact Eventually.of_forall fun _ ↦ hb0.trans_le (norm_nonneg _)
  · push Not at hb0
    have hX_pos : 0 < ‖X‖ := lt_of_le_of_lt hb0 hb
    let r : ℝ := (b + ‖X‖) / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hr_lt : r < ‖X‖ := by dsimp [r]; linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by
      have : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      positivity
    have hpow_lim : Tendsto (fun d : ℕ ↦ (r / ‖X‖) ^ (2 ^ (d + 1))) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr_pos.le hX_pos.le)
        ((div_lt_one hX_pos).mpr hr_lt)).comp
        ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1))
    obtain ⟨d, hd_lt⟩ := (tendsto_order.mp hpow_lim).2 (1 / (4 * (m : ℝ) ^ 2)) (by positivity)
      |>.exists
    have hr_pow : r ^ (2 ^ (d + 1)) < ‖X‖ ^ (2 ^ (d + 1)) / (4 * (m : ℝ) ^ 2) := by
      rw [div_pow] at hd_lt
      have h1 := (div_lt_iff₀ (pow_pos hX_pos (2 ^ (d + 1)))).mp hd_lt
      linarith [show 1 / (4 * (m : ℝ) ^ 2) * ‖X‖ ^ (2 ^ (d + 1)) =
        ‖X‖ ^ (2 ^ (d + 1)) / (4 * (m : ℝ) ^ 2) by ring]
    let W : CStarMatrix (Fin m) (Fin m) B := star X * X
    let Z : CStarMatrix (Fin m) (Fin m) B := W ^ (2 ^ d)
    obtain ⟨i₀, j₀, hij₀⟩ := exists_entry_norm_ge hm Z
    rw [norm_star_mul_self_pow_two_pow X d] at hij₀
    have h1 : Tendsto (fun n ↦
        ‖cstarMatrixCP m (β n) (W ^ (2 ^ d)) - (cstarMatrixCP m (β n) W) ^ (2 ^ d)‖)
        atTop (𝓝 0) := by
      have hk : 2 ^ d = (2 ^ d - 1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
      simpa only [← hk] using tendsto_cstarMatrixCP_pow_sub hβc hβmul W (2 ^ d - 1)
    let M : ℝ := ‖X‖ ^ 2 + 1
    have hM1 : 1 ≤ M := by dsimp [M]; linarith [sq_nonneg ‖X‖]
    have h2 : Tendsto (fun n ↦
        ‖(cstarMatrixCP m (β n) W) ^ (2 ^ d) -
          (star (cstarMatrixCP m (β n) X) * cstarMatrixCP m (β n) X) ^ (2 ^ d)‖)
        atTop (𝓝 0) := by
      have hdiff0 := tendsto_cstarMatrixCP_mul_sub (m := m) hβmul (star X) X
      have hbound (n : ℕ) :
          ‖(cstarMatrixCP m (β n) W) ^ (2 ^ d) -
            (star (cstarMatrixCP m (β n) X) * cstarMatrixCP m (β n) X) ^ (2 ^ d)‖ ≤
          ((2 ^ d : ℕ) : ℝ) * M ^ (2 ^ d) *
            ‖cstarMatrixCP m (β n) (star X * X) -
              cstarMatrixCP m (β n) (star X) * cstarMatrixCP m (β n) X‖ := by
        have hβc_m := isContractiveCP_cstarMatrixCP m (hβc n)
        have hW_norm : ‖W‖ = ‖X‖ ^ 2 := by dsimp [W]; rw [CStarRing.norm_star_mul_self, sq]
        have hu : ‖cstarMatrixCP m (β n) W‖ ≤ M :=
          (hβc_m W).trans (by rw [hW_norm]; dsimp [M]; linarith)
        have hv : ‖star (cstarMatrixCP m (β n) X) * cstarMatrixCP m (β n) X‖ ≤ M := by
          rw [CStarRing.norm_star_mul_self, ← sq]
          exact (pow_le_pow_left₀ (norm_nonneg _) (hβc_m X) 2).trans (by dsimp [M]; linarith)
        simpa only [cstarMatrixCP_star] using norm_pow_sub_pow_le_cstar _ _ hM1 hu hv (2 ^ d)
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
        (by simpa using hdiff0.const_mul (((2 ^ d : ℕ) : ℝ) * M ^ (2 ^ d)))
    let δ : ℝ := ‖X‖ ^ (2 ^ (d + 1)) / (4 * (m : ℝ) ^ 2)
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    filter_upwards [(tendsto_order.mp h1).2 δ hδ_pos, (tendsto_order.mp h2).2 δ hδ_pos,
      (tendsto_order.mp (hβnorm (Z i₀ j₀))).1 (‖X‖ ^ (2 ^ (d + 1)) / (m : ℝ) ^ 2 - δ)
        (by linarith)] with n hn1 hn2 hn3
    exact (show b < r by dsimp [r]; linarith).trans
      (lt_norm_cstarMatrixCP_of_pow_approx hm (β n) X d hr_pow hn1.le hn2.le hn3)

/-- Any nonzero $a \in \mathrm{M}_m(A)_+$ has a nonzero diagonal entry $a_{j_0 j_0} \in A_+$ with
$\langle a_{j_0 j_0} \rangle \le \langle a \rangle$ in $\mathrm{W}(A)$. -/
theorem exists_diag_pos_and_le_ofMatrixPos {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {m : ℕ} {a : CStarMatrix (Fin m) (Fin m) A}
    (ha : 0 ≤ a) (ha0 : a ≠ 0) :
    ∃ (j₀ : Fin m) (hd₁ : 0 ≤ a j₀ j₀), a j₀ j₀ ≠ 0 ∧
      CuntzSemigroup.ofLevelOne (a j₀ j₀) hd₁ ≤ CuntzSemigroup.ofMatrixPos a ha := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  have hdiag (j : Fin m) : 0 ≤ a j j := by
    rw [hR, CStarMatrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ by
      rw [CStarMatrix.star_apply]; exact star_mul_self_nonneg (R k j)
  have hex : ∃ j₀ : Fin m, a j₀ j₀ ≠ 0 := by
    by_contra hall; push Not at hall; apply ha0; rw [hR]
    have hR0 : R = 0 := CStarMatrix.ext fun k j ↦ by
      have hsum : ∑ l : Fin m, star (R l j) * R l j = 0 := by
        have hjj : a j j = ∑ l : Fin m, star (R l j) * R l j := by
          rw [hR, CStarMatrix.mul_apply]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [CStarMatrix.star_apply]
        rw [← hjj]; exact hall j
      have hle : star (R k j) * R k j ≤ 0 :=
        hsum ▸ Finset.single_le_sum (fun l _ ↦ star_mul_self_nonneg (R l j)) (Finset.mem_univ k)
      exact star_mul_self_eq_zero.mp (le_antisymm hle (star_mul_self_nonneg (R k j)))
    rw [hR0, mul_zero]
  obtain ⟨j₀, hj₀⟩ := hex
  refine ⟨j₀, hdiag j₀, hj₀, ?_⟩
  rw [CuntzSemigroup.ofLevelOne_def, CuntzSemigroup.ofMatrixPos_def, MatrixPositive.ofLevelOne_def,
    CuntzSemigroup.mk_le_mk_iff]
  intro ε hε
  let V : CStarMatrix (Fin 1) (Fin m) A :=
    CStarMatrix.ofMatrix (Matrix.of fun _ j ↦ if j = j₀ then 1 else 0)
  simp only [MatrixPositive.size_mk, MatrixPositive.mat_mk]
  refine ⟨V, ?_⟩
  have hzero : V * a * V.conjTranspose -
      CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ a j₀ j₀) = 0 := by
    ext r s
    rw [Subsingleton.elim r 0, Subsingleton.elim s 0]
    simp only [V, CStarMatrix.sub_apply, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
      CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.zero_apply]
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hj]) (by simp)]
    rw [Finset.sum_eq_single j₀ (fun k _ hk ↦ by simp [hk]) (by simp)]
    simp
  change ‖V * a * V.conjTranspose -
    (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ a j₀ j₀) :
      CStarMatrix (Fin 1) (Fin 1) A)‖ < ε
  rw [show V * a * V.conjTranspose -
      (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ a j₀ j₀) :
        CStarMatrix (Fin 1) (Fin 1) A) = 0 from hzero, norm_zero]
  exact hε

/-- Constant $m \times m$ diagonal matrices represent $m \langle a_0 \rangle$ in
$\mathrm{W}(A)$. -/
theorem nsmul_ofLevelOne_le_cstarMatrix {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {m : ℕ} {a₀ : A} (ha₀ : 0 ≤ a₀) :
    CuntzSemigroup.ofMatrixPos (CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin m ↦ a₀))
      (MatrixPositive.nonneg_ofMatrix_diagonal fun _ ↦ ha₀) ≤
      m • CuntzSemigroup.ofLevelOne a₀ ha₀ :=
  (CuntzSemigroup.nsmul_ofLevelOne m a₀ ha₀).symm.le

end MatrixCPHelpers

end Papers.arxiv_2101_09881
