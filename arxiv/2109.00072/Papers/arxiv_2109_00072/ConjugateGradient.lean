module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shen Peng, Gianpiero Canessa, David Ek,
   Anders Forsgren, "Quasi-Newton methods for minimizing a quadratic function subject to
   uncertainty", arXiv:2109.00072v2, https://arxiv.org/abs/2109.00072, DOI:
   https://doi.org/10.1007/s10589-025-00661-4. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00072.QuadraticKrylov

/-!
# Krylov-Correct Search Directions and Method of Conjugate Gradients

Formalization of the search-direction characterization `(1.2a)`--`(1.2b)`,
finite termination, and the Conjugate Gradient recursion `(1.3)`
from Section 1 (`\label{sec-intro}`, lines 105--143) of Shen Peng, Gianpiero Canessa, David Ek, and
Anders Forsgren, *Quasi-Newton methods for minimizing a quadratic function subject to uncertainty*
(`arXiv:2109.00072v2`), under standard Lean axioms.

## Main declarations

- **Krylov-correct search directions (`(1.2a)`--`(1.2b)`) and finite termination**:
  `IsKrylovCorrectDir`, `exactKrylovDir`, `exactKrylovDir_mem_span`,
  `isKrylovCorrectDir_zero_iff`, `isKrylovCorrectDir_iff_eq_exactKrylovDir`,
  `krylovCorrectDir_trajectory`, `exists_le_card_quadraticGrad_eq_zero`.
- **Method of Conjugate Gradients (`(1.3)`) and `Fin 2` witness**:
  `cgNextDir`, `cgState`, `isKrylovCorrectDir_cgState`, `cgState_fst_eq_cgIterate`,
  `exists_le_card_cgState_quadraticGrad_eq_zero`, `exists_fin_two_cgState_witness`.

## Source correspondence

Anchored to `sqn.tex`, Section 1:
- Search direction characterization `\label{eqn-pkcorrect}` (`(1.2a)`--`(1.2b)`, `lines 118–130`):
  `IsKrylovCorrectDir`, `exactKrylovDir`, `isKrylovCorrectDir_iff_eq_exactKrylovDir`,
  `krylovCorrectDir_trajectory`, `exists_le_card_quadraticGrad_eq_zero`.
- Conjugate Gradient recursion `\label{eqn-pkCG}` (`(1.3)`, `lines 131–143`):
  `cgNextDir`, `cgState`, `isKrylovCorrectDir_cgState`, `cgState_fst_eq_cgIterate`,
  `exists_le_card_cgState_quadraticGrad_eq_zero`.

## Formalization notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix
open Optimization

namespace Papers.arxiv_2109_00072

/-! ### Search direction characterization (`(1.2a)`--`(1.2b)`) and finite termination -/

section KrylovDir

variable {ι : Type*} [Fintype ι]

/-- Characterization `(1.2a)`--`(1.2b)` of a Krylov-correct search
direction $p_k$ with respect to gradients $g_0, \dots, g_k$:
$p_k \in \mathrm{span}\{g_0, \dots, g_k\}$ and $\langle g_i, p_k \rangle = -\|g_k\|^2$ for all
$0 \le i \le k$. -/
def IsKrylovCorrectDir (g : ℕ → EuclideanSpace ℝ ι) (k : ℕ) (p : EuclideanSpace ℝ ι) : Prop :=
  p ∈ Submodule.span ℝ (g '' {i | i ≤ k}) ∧ ∀ i ≤ k, ⟪g i, p⟫_ℝ = -‖g k‖ ^ 2

/-- Definitional unfolding of `IsKrylovCorrectDir`. -/
theorem isKrylovCorrectDir_def (g : ℕ → EuclideanSpace ℝ ι) (k : ℕ) (p : EuclideanSpace ℝ ι) :
    IsKrylovCorrectDir g k p =
      (p ∈ Submodule.span ℝ (g '' {i | i ≤ k}) ∧ ∀ i ≤ k, ⟪g i, p⟫_ℝ = -‖g k‖ ^ 2) := rfl

@[simp, grind =]
theorem isKrylovCorrectDir_iff {g : ℕ → EuclideanSpace ℝ ι} {k : ℕ} {p : EuclideanSpace ℝ ι} :
    IsKrylovCorrectDir g k p ↔
      p ∈ Submodule.span ℝ (g '' {i | i ≤ k}) ∧ ∀ i ≤ k, ⟪g i, p⟫_ℝ = -‖g k‖ ^ 2 := Iff.rfl

/-- Explicit orthogonal-gradient representation
$p_k = -\|g_k\|^2 \sum_{i=0}^k \frac{1}{\|g_i\|^2} g_i$ of the search direction satisfying
`(1.2a)`--`(1.2b)`. -/
noncomputable def exactKrylovDir (g : ℕ → EuclideanSpace ℝ ι) (k : ℕ) : EuclideanSpace ℝ ι :=
  (-‖g k‖ ^ 2) • ∑ i ∈ Finset.range (k + 1), (1 / ‖g i‖ ^ 2) • g i

/-- Definitional unfolding of `exactKrylovDir`. -/
theorem exactKrylovDir_def (g : ℕ → EuclideanSpace ℝ ι) (k : ℕ) :
    exactKrylovDir g k =
      (-‖g k‖ ^ 2) • ∑ i ∈ Finset.range (k + 1), (1 / ‖g i‖ ^ 2) • g i := rfl

/-- `exactKrylovDir g k` always belongs to $\mathrm{span}_{\mathbb{R}}\{g_0, \dots, g_k\}$. -/
theorem exactKrylovDir_mem_span (g : ℕ → EuclideanSpace ℝ ι) (k : ℕ) :
    exactKrylovDir g k ∈ Submodule.span ℝ (g '' {i | i ≤ k}) := by
  rw [exactKrylovDir_def]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i hi ↦ ?_)
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), rfl⟩)

private lemma image_le_zero {α : Type*} (f : ℕ → α) : f '' {i : ℕ | i ≤ 0} = {f 0} := by
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Nat.le_zero, Set.mem_singleton_iff, exists_eq_left]
  exact eq_comm

private lemma inner_eq_zero_of_mem_span_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : Set E} {v w : E} (hv : v ∈ Submodule.span ℝ s)
    (h : ∀ u ∈ s, ⟪u, w⟫_ℝ = 0) : ⟪v, w⟫_ℝ = 0 := by
  induction hv using Submodule.span_induction with
  | mem u hu => exact h u hu
  | zero => exact inner_zero_left w
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_left, RCLike.conj_to_real, hx, mul_zero]

private lemma inner_eq_zero_of_mem_span_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : Set E} {v w : E} (hw : w ∈ Submodule.span ℝ s)
    (h : ∀ u ∈ s, ⟪v, u⟫_ℝ = 0) : ⟪v, w⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact inner_eq_zero_of_mem_span_right hw fun u hu ↦ by rw [real_inner_comm]; exact h u hu

/-- At step `k = 0`, `IsKrylovCorrectDir g 0 p` holds if and only if `p = -g 0`. -/
theorem isKrylovCorrectDir_zero_iff (g : ℕ → EuclideanSpace ℝ ι) (p : EuclideanSpace ℝ ι) :
    IsKrylovCorrectDir g 0 p ↔ p = -g 0 := by
  rw [isKrylovCorrectDir_iff, image_le_zero, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨⟨a, rfl⟩, hip⟩
    rcases eq_or_ne (g 0) 0 with hg0 | hg0
    · simp [hg0]
    · have h0 := hip 0 le_rfl
      rw [inner_smul_right, real_inner_self_eq_norm_sq] at h0
      have hnorm : ‖g 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg0)
      have ha : a = -1 := mul_right_cancel₀ hnorm (by linarith)
      rw [ha, neg_one_smul]
  · rintro rfl
    refine ⟨⟨-1, neg_one_smul ℝ (g 0)⟩, fun i hi ↦ ?_⟩
    rw [Nat.eq_zero_of_le_zero hi, inner_neg_right, real_inner_self_eq_norm_sq]

/-- When $g_0, \dots, g_k$ are pairwise orthogonal nonzero vectors, `(1.2a)`--`(1.2b)` uniquely
determines $p = \mathrm{exactKrylovDir}\ g\ k$. -/
theorem isKrylovCorrectDir_iff_eq_exactKrylovDir {g : ℕ → EuclideanSpace ℝ ι} {k : ℕ}
    (hnz : ∀ i ≤ k, g i ≠ 0)
    (horth : ∀ i ≤ k, ∀ j ≤ k, i ≠ j → ⟪g i, g j⟫_ℝ = 0)
    {p : EuclideanSpace ℝ ι} :
    IsKrylovCorrectDir g k p ↔ p = exactKrylovDir g k := by
  have hexact : IsKrylovCorrectDir g k (exactKrylovDir g k) := by
    refine ⟨exactKrylovDir_mem_span g k, fun i hi ↦ ?_⟩
    rw [exactKrylovDir_def, inner_smul_right, inner_sum]
    have hsum : (∑ j ∈ Finset.range (k + 1), ⟪g i, (1 / ‖g j‖ ^ 2) • g j⟫_ℝ) = 1 := by
      rw [Finset.sum_eq_single i]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq, one_div,
          inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hnz i hi)))]
      · intro j hj hji
        rw [inner_smul_right,
          horth i hi j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hji.symm, mul_zero]
      · intro hi_not
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hi_not
    rw [hsum, mul_one]
  constructor
  · intro hp
    have hdiff_mem : p - exactKrylovDir g k ∈ Submodule.span ℝ (g '' {i | i ≤ k}) :=
      Submodule.sub_mem _ hp.1 hexact.1
    have hdiff_orth : ∀ u ∈ g '' {i | i ≤ k}, ⟪u, p - exactKrylovDir g k⟫_ℝ = 0 := by
      rintro _ ⟨i, hi, rfl⟩
      rw [inner_sub_right, hp.2 i hi, hexact.2 i hi, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp
      (inner_eq_zero_of_mem_span_right hdiff_mem hdiff_orth))
  · rintro rfl
    exact hexact

private lemma exactKrylovDir_solve_last {g : ℕ → EuclideanSpace ℝ ι} {p : EuclideanSpace ℝ ι}
    {m : ℕ} (hg_nz : ∀ i ≤ m + 1, g i ≠ 0)
    (horth : ∀ i ≤ m + 1, ∀ j ≤ m + 1, i ≠ j → ⟪g i, g j⟫_ℝ = 0)
    (hcorr : IsKrylovCorrectDir g (m + 1) p) :
    g (m + 1) = -p - (‖g (m + 1)‖ ^ 2) • ∑ i ∈ Finset.range (m + 1), (1 / ‖g i‖ ^ 2) • g i := by
  have hneg1 : (-‖g (m + 1)‖ ^ 2) * (1 / ‖g (m + 1)‖ ^ 2) = -1 := by
    rw [neg_mul, mul_one_div_cancel (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hg_nz (m + 1) le_rfl)))]
  have h0 := (isKrylovCorrectDir_iff_eq_exactKrylovDir hg_nz horth).mp hcorr
  rw [exactKrylovDir_def, Finset.sum_range_succ, smul_add, smul_smul, hneg1, neg_one_smul,
    neg_smul] at h0
  calc g (m + 1)
      = -p + (p + g (m + 1)) := by abel
    _ = -p - (‖g (m + 1)‖ ^ 2) • ∑ i ∈ Finset.range (m + 1), (1 / ‖g i‖ ^ 2) • g i := by
        rw [h0]; abel

end KrylovDir

section KrylovTrajectory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_euclideanSpace_eq_dotProduct {κ : Type*} [Fintype κ]
    (u v : EuclideanSpace ℝ κ) : ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]

private lemma inner_toEuclideanLin_eq_dotProduct (H : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, H.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ (H *ᵥ y.ofLp) := by
  rw [inner_euclideanSpace_eq_dotProduct]
  rfl

private lemma inner_toEuclideanLin_left {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (x y : EuclideanSpace ℝ ι) :
    ⟪H.toEuclideanLin x, y⟫_ℝ = ⟪x, H.toEuclideanLin y⟫_ℝ := by
  have hHerm : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hHerm.eq]

private lemma inner_toEuclideanLin_symm {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (x y : EuclideanSpace ℝ ι) :
    ⟪x, H.toEuclideanLin y⟫_ℝ = ⟪y, H.toEuclideanLin x⟫_ℝ := by
  rw [← inner_toEuclideanLin_left hH, real_inner_comm]

private lemma span_singleton_neg_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (u : E) :
    (ℝ ∙ (-u)) = (ℝ ∙ u) :=
  le_antisymm
    ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (Submodule.neg_mem _ (Submodule.mem_span_singleton_self u)))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (by simpa using Submodule.neg_mem _ (Submodule.mem_span_singleton_self (-u))))

private lemma apply_mem_krylovSubspace_succ {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (f : Module.End R M) (v : M) (k : ℕ) {w : M}
    (hw : w ∈ f.krylovSubspace v k) : f w ∈ f.krylovSubspace v (k + 1) := by
  have hle : (f.krylovSubspace v k).map f ≤ f.krylovSubspace v (k + 1) := by
    rw [Module.End.krylovSubspace_def, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    have hpow : f ((f ^ j) v) = (f ^ (j + 1)) v := by rw [pow_succ']; rfl
    rw [hpow]
    exact f.pow_apply_mem_krylovSubspace v (Nat.succ_lt_succ hj)
  exact hle (Submodule.mem_map_of_mem hw)

private lemma krylovSubspace_succ_le {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {f : Module.End R M} {v : M} {k : ℕ} {S : Submodule R M}
    (hv : v ∈ S) (hmap : ∀ w ∈ f.krylovSubspace v k, f w ∈ S) :
    f.krylovSubspace v (k + 1) ≤ S := by
  rw [Module.End.krylovSubspace_def, Submodule.span_le]
  rintro _ ⟨_ | j, hj, rfl⟩
  · simpa using hv
  · have hpow : (f ^ (j + 1)) v = f ((f ^ j) v) := by rw [pow_succ']; rfl
    change (f ^ (j + 1)) v ∈ S
    rw [hpow]
    exact hmap _ (f.pow_apply_mem_krylovSubspace v (Nat.lt_of_succ_lt_succ hj))

private lemma span_image_mono_le {E : Type*} [AddCommGroup E] [Module ℝ E] (f : ℕ → E)
    {a b : ℕ} (hab : a ≤ b) :
    Submodule.span ℝ (f '' {i | i ≤ a}) ≤ Submodule.span ℝ (f '' {i | i ≤ b}) :=
  Submodule.span_mono (Set.image_mono fun _ hi ↦ hi.trans hab)

private lemma mem_span_image_le {E : Type*} [AddCommGroup E] [Module ℝ E] (f : ℕ → E)
    {i k : ℕ} (hi : i ≤ k) : f i ∈ Submodule.span ℝ (f '' {j | j ≤ k}) :=
  Submodule.subset_span ⟨i, hi, rfl⟩

private lemma krylovCorrectDir_trajectory_zero {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c : EuclideanSpace ℝ ι) {x p : ℕ → EuclideanSpace ℝ ι}
    (hx : ∀ j ≤ 0, x (j + 1) =
      x j + quadraticExactStep H (quadraticGrad H c (x j)) (p j) • p j)
    (hg_nz : ∀ j ≤ 0, quadraticGrad H c (x j) ≠ 0)
    (hp_corr : ∀ j ≤ 0, IsKrylovCorrectDir (fun i ↦ quadraticGrad H c (x i)) j (p j)) :
    let g := fun j ↦ quadraticGrad H c (x j)
    let K := fun r ↦ Module.End.krylovSubspace H.toEuclideanLin (g 0) r
    (∀ j ≤ 0, p j ≠ 0 ∧ 0 < quadraticExactStep H (g j) (p j)) ∧
    (∀ i ≤ 1, ∀ j ≤ 1, i ≠ j → ⟪g i, g j⟫_ℝ = 0) ∧
    (∀ j ≤ 0, Submodule.span ℝ (g '' {i | i ≤ j}) = K (j + 1) ∧
      Submodule.span ℝ (p '' {i | i ≤ j}) = K (j + 1)) ∧
    (∀ i ≤ 0, ∀ j ≤ 0, i ≠ j → ⟪p i, H.toEuclideanLin (p j)⟫_ℝ = 0) ∧
    (∀ j ≤ 1, x j - x 0 ∈ K j ∧ ∀ w ∈ K j, ⟪g j, w⟫_ℝ = 0) := by
  intro g K
  have hp0_eq : p 0 = -g 0 := (isKrylovCorrectDir_zero_iff g (p 0)).mp (hp_corr 0 le_rfl)
  have hg0_nz : g 0 ≠ 0 := hg_nz 0 le_rfl
  have hgp0 : ⟪g 0, p 0⟫_ℝ < 0 := by
    rw [(hp_corr 0 le_rfl).2 0 le_rfl]
    exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hg0_nz))
  have hp0_nz : p 0 ≠ 0 := by rw [hp0_eq]; exact neg_ne_zero.mpr hg0_nz
  have hα0_pos : 0 < quadraticExactStep H (g 0) (p 0) := quadraticExactStep_pos hH hgp0
  have hspan_g0 : Submodule.span ℝ (g '' {i | i ≤ 0}) = K 1 := by
    rw [image_le_zero]; exact (Module.End.krylovSubspace_one H.toEuclideanLin (g 0)).symm
  have hspan_p0 : Submodule.span ℝ (p '' {i | i ≤ 0}) = K 1 := by
    rw [image_le_zero, hp0_eq, span_singleton_neg_eq]
    exact (Module.End.krylovSubspace_one H.toEuclideanLin (g 0)).symm
  have hg1_p0 : ⟪g 1, p 0⟫_ℝ = 0 := by
    change ⟪quadraticGrad H c (x 1), p 0⟫_ℝ = 0
    rw [hx 0 le_rfl]
    exact (inner_quadraticGrad_add_smul_eq_zero_iff hH c (x 0) hp0_nz).mpr rfl
  have hg1_g0 : ⟪g 1, g 0⟫_ℝ = 0 := by
    rw [hp0_eq, inner_neg_right, neg_eq_zero] at hg1_p0; exact hg1_p0
  refine ⟨fun j hj ↦ ?_, fun i hi j hj hij ↦ ?_, fun j hj ↦ ?_, fun i hi j hj hij ↦ ?_,
    fun j hj ↦ ?_⟩
  · rw [Nat.eq_zero_of_le_zero hj]; exact ⟨hp0_nz, hα0_pos⟩
  · interval_cases i <;> interval_cases j
    · exact absurd rfl hij
    · rw [real_inner_comm]; exact hg1_g0
    · exact hg1_g0
    · exact absurd rfl hij
  · rw [Nat.eq_zero_of_le_zero hj]; exact ⟨hspan_g0, hspan_p0⟩
  · exact absurd ((Nat.eq_zero_of_le_zero hi).trans (Nat.eq_zero_of_le_zero hj).symm) hij
  · interval_cases j
    · change x 0 - x 0 ∈ Module.End.krylovSubspace H.toEuclideanLin (g 0) 0 ∧
        ∀ w ∈ Module.End.krylovSubspace H.toEuclideanLin (g 0) 0, ⟪g 0, w⟫_ℝ = 0
      simp
    · refine ⟨?_, fun w hw ↦ ?_⟩
      · rw [hx 0 le_rfl, add_sub_cancel_left]
        exact Submodule.smul_mem _ _ (hspan_p0 ▸ mem_span_image_le p le_rfl)
      · rw [← hspan_p0] at hw
        exact inner_eq_zero_of_mem_span_left hw fun u hu ↦ by
          rcases hu with ⟨i, hi, rfl⟩
          rw [Nat.eq_zero_of_le_zero hi]; exact hg1_p0

private lemma krylovCorrectDir_trajectory_core {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c : EuclideanSpace ℝ ι) {x p : ℕ → EuclideanSpace ℝ ι} (k : ℕ) :
    let g := fun j ↦ quadraticGrad H c (x j)
    let K := fun r ↦ Module.End.krylovSubspace H.toEuclideanLin (g 0) r
    (∀ j ≤ k, x (j + 1) = x j + quadraticExactStep H (g j) (p j) • p j) →
    (∀ j ≤ k, g j ≠ 0) →
    (∀ j ≤ k, IsKrylovCorrectDir g j (p j)) →
    (∀ j ≤ k, p j ≠ 0 ∧ 0 < quadraticExactStep H (g j) (p j)) ∧
    (∀ i ≤ k + 1, ∀ j ≤ k + 1, i ≠ j → ⟪g i, g j⟫_ℝ = 0) ∧
    (∀ j ≤ k, Submodule.span ℝ (g '' {i | i ≤ j}) = K (j + 1) ∧
      Submodule.span ℝ (p '' {i | i ≤ j}) = K (j + 1)) ∧
    (∀ i ≤ k, ∀ j ≤ k, i ≠ j → ⟪p i, H.toEuclideanLin (p j)⟫_ℝ = 0) ∧
    (∀ j ≤ k + 1, x j - x 0 ∈ K j ∧ ∀ w ∈ K j, ⟪g j, w⟫_ℝ = 0) := by
  intro g K
  induction k with
  | zero => exact krylovCorrectDir_trajectory_zero hH c
  | succ m ih =>
    intro hx hg_nz hp_corr
    obtain ⟨ih_pos, ih_g_orth, ih_span, ih_conj, ih_krylov⟩ :=
      ih (fun j hj ↦ hx j (Nat.le_succ_of_le hj))
        (fun j hj ↦ hg_nz j (Nat.le_succ_of_le hj))
        (fun j hj ↦ hp_corr j (Nat.le_succ_of_le hj))
    have hcorr_m1 : IsKrylovCorrectDir g (m + 1) (p (m + 1)) := hp_corr (m + 1) le_rfl
    have hgp_m1 : ⟪g (m + 1), p (m + 1)⟫_ℝ < 0 := by
      rw [hcorr_m1.2 (m + 1) le_rfl]
      exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr (hg_nz (m + 1) le_rfl)))
    have hp_m1_nz : p (m + 1) ≠ 0 := by rintro h0; simp [h0] at hgp_m1
    have hpos_all : ∀ j ≤ m + 1, p j ≠ 0 ∧ 0 < quadraticExactStep H (g j) (p j) := fun j hj ↦ by
      rcases Nat.of_le_succ hj with hjm | rfl
      · exact ih_pos j hjm
      · exact ⟨hp_m1_nz, quadraticExactStep_pos hH hgp_m1⟩
    have hg_step : ∀ j ≤ m + 1,
        g (j + 1) = g j + quadraticExactStep H (g j) (p j) • H.toEuclideanLin (p j) :=
      fun j hj ↦ by
        change quadraticGrad H c (x (j + 1)) = _
        rw [hx j hj, quadraticGrad_add_smul]
    have hHp_eq : ∀ j ≤ m, H.toEuclideanLin (p j) =
        (quadraticExactStep H (g j) (p j))⁻¹ • (g (j + 1) - g j) := fun j hj ↦ by
      have hα_ne : quadraticExactStep H (g j) (p j) ≠ 0 := (ih_pos j hj).2.ne'
      have hsub : g (j + 1) - g j =
          quadraticExactStep H (g j) (p j) • H.toEuclideanLin (p j) := by
        rw [hg_step j (Nat.le_succ_of_le hj), add_sub_cancel_left]
      rw [hsub, inv_smul_smul₀ hα_ne]
    have hspan_g_m1 : Submodule.span ℝ (g '' {i | i ≤ m + 1}) = K (m + 2) := by
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        rcases Nat.of_le_succ hi with him | rfl
        · have hgi_K : g i ∈ K (m + 1) := (ih_span m le_rfl).1 ▸ mem_span_image_le g him
          exact Module.End.krylovSubspace_mono H.toEuclideanLin (g 0) (Nat.le_succ (m + 1)) hgi_K
        · rw [hg_step m (Nat.le_succ m)]
          have hgm_K : g m ∈ K (m + 1) := (ih_span m le_rfl).1 ▸ mem_span_image_le g le_rfl
          have hpm_K : p m ∈ K (m + 1) := (ih_span m le_rfl).2 ▸ mem_span_image_le p le_rfl
          exact Submodule.add_mem _
            (Module.End.krylovSubspace_mono H.toEuclideanLin (g 0) (Nat.le_succ (m + 1)) hgm_K)
            (Submodule.smul_mem _ _ (apply_mem_krylovSubspace_succ _ _ _ hpm_K))
      · refine krylovSubspace_succ_le (mem_span_image_le g (Nat.zero_le (m + 1))) fun w hw ↦ ?_
        change w ∈ K (m + 1) at hw
        rw [← (ih_span m le_rfl).2] at hw
        change w ∈ (Submodule.span ℝ (g '' {i | i ≤ m + 1})).comap H.toEuclideanLin
        refine Submodule.span_le.mpr ?_ hw
        rintro _ ⟨j, hj, rfl⟩
        change H.toEuclideanLin (p j) ∈ Submodule.span ℝ (g '' {i | i ≤ m + 1})
        rw [hHp_eq j hj]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (mem_span_image_le g (Nat.succ_le_succ hj))
          (mem_span_image_le g (Nat.le_succ_of_le hj)))
    have hconj_m1_left : ∀ j ≤ m, ⟪p j, H.toEuclideanLin (p (m + 1))⟫_ℝ = 0 := fun j hj ↦ by
      rw [← inner_toEuclideanLin_left hH.isHermitian.isSymm (p j) (p (m + 1)), hHp_eq j hj,
        inner_smul_left, RCLike.conj_to_real, inner_sub_left,
        hcorr_m1.2 (j + 1) (Nat.succ_le_succ hj),
        hcorr_m1.2 j (Nat.le_succ_of_le hj), sub_self, mul_zero]
    have hconj_all : ∀ i ≤ m + 1, ∀ j ≤ m + 1, i ≠ j →
        ⟪p i, H.toEuclideanLin (p j)⟫_ℝ = 0 := fun i hi j hj hij ↦ by
      rcases Nat.of_le_succ hi with him | rfl
      · rcases Nat.of_le_succ hj with hjm | rfl
        · exact ih_conj i him j hjm hij
        · exact hconj_m1_left i him
      · rcases Nat.of_le_succ hj with hjm | rfl
        · rw [inner_toEuclideanLin_symm hH.isHermitian.isSymm]; exact hconj_m1_left j hjm
        · exact absurd rfl hij
    have hspan_p_m1 : Submodule.span ℝ (p '' {i | i ≤ m + 1}) = K (m + 2) := by
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        rcases Nat.of_le_succ hj with hjm | rfl
        · have hpj_K : p j ∈ K (m + 1) := (ih_span m le_rfl).2 ▸ mem_span_image_le p hjm
          exact Module.End.krylovSubspace_mono H.toEuclideanLin (g 0) (Nat.le_succ (m + 1)) hpj_K
        · exact hspan_g_m1 ▸ hcorr_m1.1
      · rw [← hspan_g_m1, Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        rcases Nat.of_le_succ hi with him | rfl
        · exact span_image_mono_le p (Nat.le_succ m)
            ((ih_span m le_rfl).2 ▸ (ih_span m le_rfl).1 ▸ mem_span_image_le g him)
        · rw [exactKrylovDir_solve_last hg_nz ih_g_orth hcorr_m1]
          refine Submodule.sub_mem _ (Submodule.neg_mem _ (mem_span_image_le p le_rfl))
            (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i hi_r ↦ ?_))
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_r)
          exact Submodule.smul_mem _ _ (span_image_mono_le p (Nat.le_succ m)
            ((ih_span m le_rfl).2 ▸ (ih_span m le_rfl).1 ▸ mem_span_image_le g him))
    have hx_m2_mem : x (m + 2) - x 0 ∈ K (m + 2) := by
      rw [hx (m + 1) le_rfl, show x (m + 1) +
          quadraticExactStep H (g (m + 1)) (p (m + 1)) • p (m + 1) - x 0 =
          (x (m + 1) - x 0) + quadraticExactStep H (g (m + 1)) (p (m + 1)) • p (m + 1) by abel]
      exact Submodule.add_mem _
        (Module.End.krylovSubspace_mono H.toEuclideanLin (g 0) (Nat.le_succ (m + 1))
          (ih_krylov (m + 1) le_rfl).1)
        (Submodule.smul_mem _ _ (hspan_p_m1 ▸ mem_span_image_le p le_rfl))
    have hg_m2_orth : ∀ w ∈ K (m + 2), ⟪g (m + 2), w⟫_ℝ = 0 := fun w hw ↦ by
      rw [← hspan_p_m1] at hw
      refine inner_eq_zero_of_mem_span_left hw fun u hu ↦ ?_
      rcases hu with ⟨j, hj, rfl⟩
      rcases Nat.of_le_succ hj with hjm | rfl
      · rw [hg_step (m + 1) le_rfl, inner_add_left, inner_smul_left, RCLike.conj_to_real]
        have h1 : ⟪g (m + 1), p j⟫_ℝ = 0 :=
          (ih_krylov (m + 1) le_rfl).2 (p j) ((ih_span m le_rfl).2 ▸ mem_span_image_le p hjm)
        have h2 : ⟪H.toEuclideanLin (p (m + 1)), p j⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact hconj_m1_left j hjm
        rw [h1, h2, mul_zero, add_zero]
      · change ⟪quadraticGrad H c (x (m + 2)), p (m + 1)⟫_ℝ = 0
        rw [hx (m + 1) le_rfl]
        exact (inner_quadraticGrad_add_smul_eq_zero_iff hH c (x (m + 1)) hp_m1_nz).mpr rfl
    refine ⟨hpos_all, fun i hi j hj hij ↦ ?_, fun j hj ↦ ?_, hconj_all, fun j hj ↦ ?_⟩
    · rcases Nat.of_le_succ hi with him1 | rfl
      · rcases Nat.of_le_succ hj with hjm1 | rfl
        · exact ih_g_orth i him1 j hjm1 hij
        · rw [real_inner_comm]; exact hg_m2_orth (g i) (hspan_g_m1 ▸ mem_span_image_le g him1)
      · rcases Nat.of_le_succ hj with hjm1 | rfl
        · exact hg_m2_orth (g j) (hspan_g_m1 ▸ mem_span_image_le g hjm1)
        · exact absurd rfl hij
    · rcases Nat.of_le_succ hj with hjm | rfl
      · exact ih_span j hjm
      · exact ⟨hspan_g_m1, hspan_p_m1⟩
    · rcases Nat.of_le_succ hj with hjm1 | rfl
      · exact ih_krylov j hjm1
      · exact ⟨hx_m2_mem, hg_m2_orth⟩

/-- **Inductive exact-linesearch Krylov trajectory theorem**:
if $H > 0$, $x_{j+1} = x_j + \alpha_j p_j$ uses exact line search `(1.1)`, and $g_j \ne 0$ with
`IsKrylovCorrectDir g j (p j)` holds for all $j \le k$, then:
1. Every $p_j$ ($j \le k$) is nonzero with positive step length $\alpha_j > 0$;
2. The gradients $g_0, \dots, g_{k+1}$ are pairwise orthogonal;
3. Both $\{g_0, \dots, g_j\}$ and $\{p_0, \dots, p_j\}$ span $\mathcal{K}_{j+1}(H, g_0)$
   ($j \le k$);
4. The search directions $p_0, \dots, p_k$ are mutually $H$-conjugate;
5. Every iterate $x_j$ ($j \le k + 1$) equals `H.cgIterate (-c) (x 0) j` and minimizes $q$ over
   $x_0 + \mathcal{K}_j(H, g_0)$. -/
theorem krylovCorrectDir_trajectory {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c : EuclideanSpace ℝ ι) (d : ℝ) {x p : ℕ → EuclideanSpace ℝ ι} {k : ℕ}
    (hx : ∀ j ≤ k, x (j + 1) =
      x j + quadraticExactStep H (quadraticGrad H c (x j)) (p j) • p j)
    (hg_nz : ∀ j ≤ k, quadraticGrad H c (x j) ≠ 0)
    (hp_corr : ∀ j ≤ k, IsKrylovCorrectDir (fun i ↦ quadraticGrad H c (x i)) j (p j)) :
    let g := fun j ↦ quadraticGrad H c (x j)
    let K := fun r ↦ Module.End.krylovSubspace H.toEuclideanLin (g 0) r
    (∀ j ≤ k, p j ≠ 0 ∧ 0 < quadraticExactStep H (g j) (p j)) ∧
    (∀ i ≤ k + 1, ∀ j ≤ k + 1, i ≠ j → ⟪g i, g j⟫_ℝ = 0) ∧
    (∀ j ≤ k, Submodule.span ℝ (g '' {i | i ≤ j}) = K (j + 1)) ∧
    (∀ j ≤ k, Submodule.span ℝ (p '' {i | i ≤ j}) = K (j + 1)) ∧
    (∀ i ≤ k, ∀ j ≤ k, i ≠ j → ⟪p i, H.toEuclideanLin (p j)⟫_ℝ = 0) ∧
    (∀ j ≤ k + 1, x j = H.cgIterate (-c) (x 0) j ∧
      IsMinOn (quadraticObj H c d) {y | y - x 0 ∈ K j} (x j)) := by
  obtain ⟨hpos, horth, hspan, hconj, hkrylov⟩ :=
    krylovCorrectDir_trajectory_core hH c k hx hg_nz hp_corr
  refine ⟨hpos, horth, fun j hj ↦ (hspan j hj).1, fun j hj ↦ (hspan j hj).2, hconj,
    fun j hj ↦ ?_⟩
  obtain ⟨hmem, hg_orth⟩ := hkrylov j hj
  exact ⟨(orthog_affineKrylov_iff_eq_cgIterate hH c (x 0) j hmem).mp hg_orth,
    (isMinOn_quadraticObj_affineKrylov_iff hH c d (x 0) j hmem).mpr hg_orth⟩

/-- **Finite termination** of exact-linesearch methods with Krylov-correct search directions
(`sqn.tex`, `lines 107–110`): in dimension $n = |\iota|$, some iterate $r \le |\iota|$ satisfies
$g_r = 0$, $x_r = -H^{-1} c$, and globally minimizes $q$. -/
theorem exists_le_card_quadraticGrad_eq_zero {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c : EuclideanSpace ℝ ι) (d : ℝ) {x p : ℕ → EuclideanSpace ℝ ι}
    (hx : ∀ j, x (j + 1) =
      x j + quadraticExactStep H (quadraticGrad H c (x j)) (p j) • p j)
    (hp : ∀ j, (∀ m ≤ j, quadraticGrad H c (x m) ≠ 0) →
      IsKrylovCorrectDir (fun i ↦ quadraticGrad H c (x i)) j (p j)) :
    ∃ r ≤ Fintype.card ι, quadraticGrad H c (x r) = 0 ∧
      x r = -H⁻¹.toEuclideanLin c ∧ IsMinOn (quadraticObj H c d) Set.univ (x r) := by
  suffices hex : ∃ r ≤ Fintype.card ι, quadraticGrad H c (x r) = 0 by
    rcases hex with ⟨r, hr, hgr⟩
    exact ⟨r, hr, hgr, (quadraticGrad_eq_zero_iff hH).mp hgr,
      (isMinOn_quadraticObj_univ_iff hH).mpr hgr⟩
  by_contra! hno
  cases hn : Fintype.card ι with
  | zero =>
    have hEmpty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
    exact hno 0 (Nat.zero_le _) (WithLp.ofLp_injective 2 (funext fun i ↦ hEmpty.elim i))
  | succ k =>
    have hg_le : ∀ j ≤ k, quadraticGrad H c (x j) ≠ 0 :=
      fun j hj ↦ hno j (hn ▸ Nat.le_succ_of_le hj)
    have hp_le : ∀ j ≤ k, IsKrylovCorrectDir (fun i ↦ quadraticGrad H c (x i)) j (p j) :=
      fun j hj ↦ hp j fun m hm ↦ hg_le m (hm.trans hj)
    have hx_le : ∀ j ≤ k, x (j + 1) =
        x j + quadraticExactStep H (quadraticGrad H c (x j)) (p j) • p j :=
      fun j _ ↦ hx j
    have hcg : x (k + 1) = H.cgIterate (-c) (x 0) (k + 1) :=
      ((krylovCorrectDir_trajectory hH c d hx_le hg_le hp_le).2.2.2.2.2 (k + 1) le_rfl).1
    have hterm : H.cgIterate (-c) (x 0) (k + 1) = -H⁻¹.toEuclideanLin c := by
      rw [Matrix.cgIterate_eq_of_card_le hH (-c) (x 0) (by omega), map_neg H⁻¹.toEuclideanLin c]
    have hgk1 : quadraticGrad H c (x (k + 1)) = 0 :=
      (quadraticGrad_eq_zero_iff hH).mpr (hcg.trans hterm)
    exact hno (k + 1) (by omega) hgk1

end KrylovTrajectory

/-! ### Method of Conjugate Gradients (`(1.3)`) -/

section CgNextDir

variable {ι : Type*} [Fintype ι]

/-- Fletcher--Reeves Conjugate Gradient search-direction update (`\label{eqn-pkCG}`, `(1.3)`):
$p_k = -g_k + \frac{\|g_k\|^2}{\|g_{k-1}\|^2} p_{k-1}$. -/
noncomputable def cgNextDir (g_prev g_curr p_prev : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  -g_curr + (‖g_curr‖ ^ 2 / ‖g_prev‖ ^ 2) • p_prev

/-- Definitional unfolding of `cgNextDir`. -/
theorem cgNextDir_def (g_prev g_curr p_prev : EuclideanSpace ℝ ι) :
    cgNextDir g_prev g_curr p_prev = -g_curr + (‖g_curr‖ ^ 2 / ‖g_prev‖ ^ 2) • p_prev := rfl

@[simp, grind =]
theorem cgNextDir_zero_curr (g_prev p_prev : EuclideanSpace ℝ ι) :
    cgNextDir g_prev 0 p_prev = 0 := by
  simp [cgNextDir_def]

end CgNextDir

section CgState

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact-linesearch Conjugate Gradient state sequence $(x_k, p_k)$ (`(1.1)`, `(1.3)`),
initialized at $x_0$ and $p_0 = -(H x_0 + c)$ and advancing via `cgNextDir`. -/
noncomputable def cgState (H : Matrix ι ι ℝ) (c x₀ : EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  | 0 => (x₀, -quadraticGrad H c x₀)
  | k + 1 =>
    let xp := cgState H c x₀ k
    let g_k := quadraticGrad H c xp.1
    let x_next := xp.1 + quadraticExactStep H g_k xp.2 • xp.2
    let g_next := quadraticGrad H c x_next
    (x_next, cgNextDir g_k g_next xp.2)

@[simp, grind =]
theorem cgState_zero (H : Matrix ι ι ℝ) (c x₀ : EuclideanSpace ℝ ι) :
    cgState H c x₀ 0 = (x₀, -quadraticGrad H c x₀) := rfl

/-- Step recursion for the iterate component `(cgState H c x₀ (k + 1)).1`. -/
@[simp, grind =]
theorem cgState_fst_succ (H : Matrix ι ι ℝ) (c x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    (cgState H c x₀ (k + 1)).1 =
      (cgState H c x₀ k).1 +
        quadraticExactStep H (quadraticGrad H c (cgState H c x₀ k).1)
          (cgState H c x₀ k).2 • (cgState H c x₀ k).2 := rfl

/-- Step recursion for the search-direction component `(cgState H c x₀ (k + 1)).2`. -/
@[simp, grind =]
theorem cgState_snd_succ (H : Matrix ι ι ℝ) (c x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    (cgState H c x₀ (k + 1)).2 =
      cgNextDir (quadraticGrad H c (cgState H c x₀ k).1)
        (quadraticGrad H c (cgState H c x₀ (k + 1)).1) (cgState H c x₀ k).2 := rfl

/-- The Conjugate Gradient recursion `(1.3)` satisfies the Krylov search-direction
characterization `(1.2a)`--`(1.2b)` (`IsKrylovCorrectDir`) at every step prior to termination. -/
theorem isKrylovCorrectDir_cgState {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c x₀ : EuclideanSpace ℝ ι) :
    ∀ {k : ℕ}, (∀ m ≤ k, quadraticGrad H c (cgState H c x₀ m).1 ≠ 0) →
      IsKrylovCorrectDir (fun j ↦ quadraticGrad H c (cgState H c x₀ j).1) k
        (cgState H c x₀ k).2
  | 0, _ => (isKrylovCorrectDir_zero_iff _ _).mpr rfl
  | k + 1, hg => by
    let x := fun j ↦ (cgState H c x₀ j).1
    let p := fun j ↦ (cgState H c x₀ j).2
    let g := fun j ↦ quadraticGrad H c (x j)
    have hg_k : ∀ j ≤ k, g j ≠ 0 := fun j hj ↦ hg j (Nat.le_succ_of_le hj)
    have hp_k : ∀ j ≤ k, IsKrylovCorrectDir g j (p j) :=
      fun j hj ↦ isKrylovCorrectDir_cgState hH c x₀ (fun m hm ↦ hg_k m (hm.trans hj))
    have hx_k : ∀ j ≤ k, x (j + 1) = x j + quadraticExactStep H (g j) (p j) • p j :=
      fun _ _ ↦ rfl
    obtain ⟨hpos, hg_orth, -, -, -⟩ := krylovCorrectDir_trajectory_core hH c k hx_k hg_k hp_k
    have hcorr_k : IsKrylovCorrectDir g k (p k) := hp_k k le_rfl
    change IsKrylovCorrectDir g (k + 1) (cgNextDir (g k) (g (k + 1)) (p k))
    rw [isKrylovCorrectDir_iff, cgNextDir_def]
    refine ⟨Submodule.add_mem _ (Submodule.neg_mem _ (mem_span_image_le g le_rfl))
      (Submodule.smul_mem _ _ (span_image_mono_le g (Nat.le_succ k) hcorr_k.1)), fun i hi ↦ ?_⟩
    rw [inner_add_right, inner_neg_right, inner_smul_right]
    rcases Nat.of_le_succ hi with hik | rfl
    · have hgi_gk1 : ⟪g i, g (k + 1)⟫_ℝ = 0 :=
        hg_orth i (Nat.le_succ_of_le hik) (k + 1) le_rfl (by omega)
      have hgk_ne : ‖g k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hg_k k le_rfl))
      rw [hgi_gk1, hcorr_k.2 i hik, neg_zero, zero_add, div_mul_eq_mul_div, mul_neg, neg_div,
        mul_div_cancel_right₀ _ hgk_ne]
    · have hgk1_pk : ⟪g (k + 1), p k⟫_ℝ = 0 := by
        change ⟪quadraticGrad H c (x (k + 1)), p k⟫_ℝ = 0
        rw [hx_k k le_rfl]
        exact (inner_quadraticGrad_add_smul_eq_zero_iff hH c (x k) (hpos k le_rfl).1).mpr rfl
      rw [real_inner_self_eq_norm_sq, hgk1_pk, mul_zero, add_zero]

/-- Prior to termination (`∀ m ≤ k, g m ≠ 0`), every Conjugate Gradient iterate
`(cgState H c x₀ j).1` for `j ≤ k + 1` coincides with `H.cgIterate (-c) x₀ j`. -/
theorem cgState_fst_eq_cgIterate {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c x₀ : EuclideanSpace ℝ ι) {k : ℕ}
    (hg : ∀ m ≤ k, quadraticGrad H c (cgState H c x₀ m).1 ≠ 0) {j : ℕ} (hj : j ≤ k + 1) :
    (cgState H c x₀ j).1 = H.cgIterate (-c) x₀ j := by
  have hp_k : ∀ r ≤ k, IsKrylovCorrectDir
      (fun i ↦ quadraticGrad H c (cgState H c x₀ i).1) r (cgState H c x₀ r).2 :=
    fun r hr ↦ isKrylovCorrectDir_cgState hH c x₀ (fun m hm ↦ hg m (hm.trans hr))
  exact ((krylovCorrectDir_trajectory hH c 0 (fun _ _ ↦ rfl) hg hp_k).2.2.2.2.2 j hj).1

/-- **Finite termination of Conjugate Gradients**: for $H > 0$, there exists
$r \le |\iota|$ such that the $r$-th CG iterate has zero gradient and equals $-H^{-1} c$. -/
theorem exists_le_card_cgState_quadraticGrad_eq_zero {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c x₀ : EuclideanSpace ℝ ι) :
    ∃ r ≤ Fintype.card ι,
      quadraticGrad H c (cgState H c x₀ r).1 = 0 ∧
        (cgState H c x₀ r).1 = -H⁻¹.toEuclideanLin c := by
  obtain ⟨r, hr, hgr, hxr, -⟩ := exists_le_card_quadraticGrad_eq_zero hH c 0
    (x := fun j ↦ (cgState H c x₀ j).1) (p := fun j ↦ (cgState H c x₀ j).2)
    (fun _ ↦ rfl) (fun _ h ↦ isKrylovCorrectDir_cgState hH c x₀ h)
  exact ⟨r, hr, hgr, hxr⟩

end CgState

/-! ### Concrete `Fin 2` non-vacuity witness -/

section FinTwoWitness

private lemma inner_euclid_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]

/-- Concrete two-dimensional Conjugate Gradient witness on `H = Matrix.diagonal ![4, 1]`:
`H` is positive definite with `H ≠ 1`, the CG trajectory starts with two nonzero orthogonal
gradients `g 0 ≠ 0` and `g 1 ≠ 0`, generates `H`-conjugate directions `p 0` and `p 1`, and
terminates exactly at step `2` (`g 2 = 0`). -/
theorem exists_fin_two_cgState_witness :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    ∃ c x₀ : EuclideanSpace ℝ (Fin 2),
      let g := fun k ↦ quadraticGrad H c (cgState H c x₀ k).1
      let p := fun k ↦ (cgState H c x₀ k).2
      H.PosDef ∧ H ≠ 1 ∧ g 0 ≠ 0 ∧ g 1 ≠ 0 ∧ g 2 = 0 ∧
        ⟪g 0, g 1⟫_ℝ = 0 ∧ ⟪p 0, H.toEuclideanLin (p 1)⟫_ℝ = 0 := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 5]
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  have hH : H.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by
    fin_cases i <;> norm_num
  have hH_ne : H ≠ 1 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    norm_num [H] at h00
  refine ⟨c, x₀, ?_⟩
  let g := fun k ↦ quadraticGrad H c (cgState H c x₀ k).1
  let p := fun k ↦ (cgState H c x₀ k).2
  have hg0 : g 0 ≠ 0 := fun h0 ↦ by
    have hc0 := congr_fun (congr_arg WithLp.ofLp h0) 0
    simp [g, x₀, c] at hc0
  have hα0 : quadraticExactStep H (g 0) (p 0) = 2 / 5 := by
    have hgp : ⟪g 0, p 0⟫_ℝ = -50 := by
      rw [inner_euclid_fin2]
      simp [g, p, x₀, c]
      norm_num
    have hpHp : ⟪p 0, H.toEuclideanLin (p 0)⟫_ℝ = 125 := by
      rw [inner_euclid_fin2]
      simp [p, x₀, c, H, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      norm_num
    rw [quadraticExactStep_def, hgp, hpHp]
    norm_num
  have hg1 : g 1 ≠ 0 := fun h1 ↦ by
    have hc1 := congr_fun (congr_arg WithLp.ofLp h1) 0
    change (quadraticGrad H c ((cgState H c x₀ 0).1 +
      quadraticExactStep H (g 0) (p 0) • p 0)).ofLp 0 = 0 at hc1
    rw [hα0] at hc1
    simp [p, x₀, c, H, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hc1
    norm_num at hc1
  have hg_le1 : ∀ m ≤ 1, g m ≠ 0 := fun m hm ↦ by
    interval_cases m
    · exact hg0
    · exact hg1
  have hp_le1 : ∀ j ≤ 1, IsKrylovCorrectDir g j (p j) :=
    fun j hj ↦ isKrylovCorrectDir_cgState hH c x₀ (fun m hm ↦ hg_le1 m (hm.trans hj))
  obtain ⟨-, hg_orth, -, -, hconj, hcg⟩ :=
    krylovCorrectDir_trajectory hH c 0 (fun _ _ ↦ rfl) hg_le1 hp_le1
  have hg2 : g 2 = 0 := by
    have hx2 : (cgState H c x₀ 2).1 = -H⁻¹.toEuclideanLin c := by
      rw [(hcg 2 (by omega)).1, cgState_zero,
        Matrix.cgIterate_eq_of_card_le hH (-c) x₀ (by simp), map_neg H⁻¹.toEuclideanLin c]
    exact (quadraticGrad_eq_zero_iff hH).mpr hx2
  exact ⟨hH, hH_ne, hg0, hg1, hg2, hg_orth 0 (by omega) 1 (by omega) (by omega),
    hconj 0 (by omega) 1 (by omega) (by omega)⟩

end FinTwoWitness

end Papers.arxiv_2109_00072
