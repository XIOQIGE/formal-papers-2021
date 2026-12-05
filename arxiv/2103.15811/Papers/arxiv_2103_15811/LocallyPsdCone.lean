module

/- Source paper attribution (adapted work):
   Adapted from: Khazhgali Kozhasov, "On eigenvalues of symmetric matrices with PSD
   principal submatrices", arXiv:2103.15811 (v1, 2021-03-29), https://arxiv.org/abs/2103.15811.
   Copyright (c) 2021 Khazhgali Kozhasov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5 of the license). Modifications: formalized in Lean 4 with additional
   constructive proofs; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2103_15811.Defs

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Locally Positive Semidefinite Matrix Cones and Eigenvalue Sets

Structural properties of the cones `S^{n,k}` of real symmetric `k`-locally positive semidefinite
matrices and basic characterizations of their ordered and permuted eigenvalue sets
`λ_≤(S^{n,k})` and `λ(S^{n,k})`.

## Main declarations

- Submatrix inheritance, monotonicity, and `2 × 2` minor criteria:
  `Papers.arxiv_2103_15811.IsLocallyPosSemidef.posSemidef_submatrix_le`,
  `Papers.arxiv_2103_15811.IsLocallyPosSemidef.mono`,
  `Papers.arxiv_2103_15811.isLocallyPosSemidef_card_iff`,
  `Papers.arxiv_2103_15811.IsLocallyPosSemidef.diag_nonneg`,
  `Papers.arxiv_2103_15811.IsLocallyPosSemidef.two_by_two_minor_nonneg`,
  `Papers.arxiv_2103_15811.isLocallyPosSemidef_two_of_diag_and_minors`.
- Closed convex cone structure and strict hierarchy `S^{n,k+1} ⊂ S^{n,k}`:
  `Papers.arxiv_2103_15811.locallyPosSemidefCone`,
  `Papers.arxiv_2103_15811.isClosed_locallyPosSemidefSet`,
  `Papers.arxiv_2103_15811.convex_locallyPosSemidefSet`,
  `Papers.arxiv_2103_15811.locallyPosSemidefSet_succ_ssubset`.
- Eigenvalue set characterizations, cone scaling, and `λ(S^{n,n}) = ℝ^n_{≥ 0}`:
  `Papers.arxiv_2103_15811.orderedEigenvalues_eq_iff_charpoly_eq`,
  `Papers.arxiv_2103_15811.mem_permutedEigenvalueSet_iff_exists_charpoly_eq`,
  `Papers.arxiv_2103_15811.orderedEigenvalueSet_eq_inter_antitone`,
  `Papers.arxiv_2103_15811.permutedEigenvalueSet_self_eq`,
  `Papers.arxiv_2103_15811.smul_mem_permutedEigenvalueSet`.

## Source correspondence

Corresponds to `locally_symmetric_matrices.tex` (`arXiv:2103.15811v1`), Section 1 (lines 38–78).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_15811

open Finset Matrix Polynomial

section LocallyPosSemidef

variable {ι : Type*}

/-- Every principal submatrix of size `≤ k` of a `k`-locally PSD matrix (with `k ≤ |ι|`) is
positive semidefinite. -/
theorem IsLocallyPosSemidef.posSemidef_submatrix_le [Fintype ι] {k : ℕ} {A : Matrix ι ι ℝ}
    (hk : k ≤ Fintype.card ι) (hA : IsLocallyPosSemidef k A) {S : Finset ι}
    (hS : S.card ≤ k) :
    (A.submatrix (Subtype.val : S → ι) Subtype.val).PosSemidef := by
  classical
  have hk' : k ≤ (Finset.univ : Finset ι).card := by simpa using hk
  obtain ⟨T, hST, hTcard⟩ := Finset.exists_superset_card_eq hS hk'
  have hT := hA.submatrix_posSemidef hTcard
  let incl : S → T := fun x ↦ ⟨x.1, hST x.2⟩
  have hsub := hT.submatrix incl
  rwa [Matrix.submatrix_submatrix, show (Subtype.val ∘ incl) = Subtype.val from rfl] at hsub

/-- A `k`-locally PSD matrix is `m`-locally PSD for every `m ≤ k` (provided `k ≤ |ι|`). -/
theorem IsLocallyPosSemidef.mono [Fintype ι] {m k : ℕ} {A : Matrix ι ι ℝ}
    (hmk : m ≤ k) (hk : k ≤ Fintype.card ι) (hA : IsLocallyPosSemidef k A) :
    IsLocallyPosSemidef m A :=
  isLocallyPosSemidef_iff.mpr
    ⟨hA.isHermitian, fun _ hS ↦ hA.posSemidef_submatrix_le hk (hS.le.trans hmk)⟩

/-- A matrix is `|ι|`-locally PSD if and only if it is positive semidefinite. -/
theorem isLocallyPosSemidef_card_iff [Fintype ι] {A : Matrix ι ι ℝ} :
    IsLocallyPosSemidef (Fintype.card ι) A ↔ A.PosSemidef := by
  refine ⟨fun hA ↦ ?_, isLocallyPosSemidef_of_posSemidef⟩
  have hU := hA.submatrix_posSemidef (S := Finset.univ) (by simp)
  let e : ι ≃ (Finset.univ : Finset ι) :=
    { toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hsub := hU.submatrix e
  rwa [Matrix.submatrix_submatrix, show (Subtype.val ∘ ⇑e) = id from rfl,
    Matrix.submatrix_id_id] at hsub

/-- Every diagonal entry of a `k`-locally PSD matrix (`1 ≤ k ≤ |ι|`) is nonnegative. -/
theorem IsLocallyPosSemidef.diag_nonneg [Fintype ι] {k : ℕ} {A : Matrix ι ι ℝ}
    (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) (hA : IsLocallyPosSemidef k A) (i : ι) :
    0 ≤ A i i := by
  have hS := hA.posSemidef_submatrix_le hk (S := {i}) (by simp [hk1])
  exact hS.diag_nonneg (i := ⟨i, Finset.mem_singleton_self i⟩)

/-- Every `2 × 2` principal minor of a `k`-locally PSD matrix (`2 ≤ k ≤ |ι|`) is nonnegative. -/
theorem IsLocallyPosSemidef.two_by_two_minor_nonneg [Fintype ι] {k : ℕ} {A : Matrix ι ι ℝ}
    (hk2 : 2 ≤ k) (hk : k ≤ Fintype.card ι) (hA : IsLocallyPosSemidef k A)
    {i j : ι} (hij : i ≠ j) : 0 ≤ A i i * A j j - A i j ^ 2 := by
  classical
  have hS := hA.posSemidef_submatrix_le hk (S := {i, j}) (by rw [Finset.card_pair hij]; exact hk2)
  let xi : ({i, j} : Finset ι) := ⟨i, Finset.mem_insert_self i {j}⟩
  let xj : ({i, j} : Finset ι) := ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
  have hxij : xi ≠ xj := fun h ↦ hij (congrArg Subtype.val h)
  have huniv : (Finset.univ : Finset ({i, j} : Finset ι)) = {xi, xj} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases Finset.mem_insert.mp x.2 with h1 | h2
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h2))
  have hAji : A j i = A i j := by
    have h := congr_fun (congr_fun hA.isHermitian.eq j) i
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hj_ne_i : j ≠ i := hij.symm
  have hq := hS.dotProduct_mulVec_nonneg
    (fun x : ({i, j} : Finset ι) ↦ if x.1 = i then A j j else -A i j)
  have hsum :
      (star (fun x : ({i, j} : Finset ι) ↦ if x.1 = i then A j j else -A i j) ⬝ᵥ
          (A.submatrix (Subtype.val : ({i, j} : Finset ι) → ι) Subtype.val) *ᵥ
            (fun x : ({i, j} : Finset ι) ↦ if x.1 = i then A j j else -A i j)) =
        A j j * (A i i * A j j - A i j ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Matrix.submatrix_apply,
      huniv, Finset.sum_insert (Finset.notMem_singleton.mpr hxij), Finset.sum_singleton, xi, xj,
      ↓reduceIte, hj_ne_i, hAji]
    ring
  rw [hsum] at hq
  have hAjj : 0 ≤ A j j := hA.diag_nonneg (by omega) hk j
  rcases hAjj.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, zero_sub]
    have hS0 : (A.submatrix (Subtype.val : ({i, j} : Finset ι) → ι)
          (Subtype.val : ({i, j} : Finset ι) → ι)) *ᵥ
        (fun x : ({i, j} : Finset ι) ↦ if x.1 = i then 0 else 1) = 0 := by
      rw [← hS.dotProduct_mulVec_zero_iff]
      simp [dotProduct, Matrix.mulVec, huniv, Finset.sum_insert (Finset.notMem_singleton.mpr hxij),
        xi, xj, hj_ne_i, ← h0]
    have hrow := congr_fun hS0 xi
    simp only [Matrix.mulVec, dotProduct, huniv,
      Finset.sum_insert (Finset.notMem_singleton.mpr hxij), Finset.sum_singleton,
      Matrix.submatrix_apply, xi, xj, ↓reduceIte, hj_ne_i, mul_zero, zero_add, mul_one,
      Pi.zero_apply] at hrow
    simp [hrow]
  · exact nonneg_of_mul_nonneg_right hq hpos

/-- A real symmetric matrix with nonnegative diagonal entries and nonnegative `2 × 2` principal
minors is `2`-locally positive semidefinite. -/
theorem isLocallyPosSemidef_two_of_diag_and_minors {ι : Type*} {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hdiag : ∀ i, 0 ≤ A i i)
    (hminor : ∀ i j, i ≠ j → 0 ≤ A i i * A j j - A i j ^ 2) :
    IsLocallyPosSemidef 2 A := by
  classical
  rw [isLocallyPosSemidef_iff]
  refine ⟨hA, fun S hS ↦ ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA.submatrix _, fun v ↦ ?_⟩
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
  have hsym (p q : ι) : A q p = A p q := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA.eq p) q
  have hmin_ab : 0 ≤ A a a * A b b - A a b ^ 2 := hminor a b hab
  let xa : ({a, b} : Finset ι) := ⟨a, Finset.mem_insert_self a {b}⟩
  let xb : ({a, b} : Finset ι) :=
    ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
  have hxab : xa ≠ xb := fun h ↦ hab (congrArg Subtype.val h)
  have huniv : (Finset.univ : Finset ({a, b} : Finset ι)) = {xa, xb} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases Finset.mem_insert.mp x.2 with h1 | h2
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h2))
  have hquad :
      (star v ⬝ᵥ (A.submatrix (Subtype.val : ({a, b} : Finset ι) → ι)
          (Subtype.val : ({a, b} : Finset ι) → ι)) *ᵥ v) =
        A a a * v xa ^ 2 + 2 * A a b * v xa * v xb + A b b * v xb ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Matrix.submatrix_apply,
      huniv, Finset.sum_insert (Finset.notMem_singleton.mpr hxab), Finset.sum_singleton, xa, xb,
      hsym a b]
    ring
  rw [hquad]
  have hAa := hdiag a
  have hAb := hdiag b
  rcases hAa.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, zero_sub] at hmin_ab
    have hAab0 : A a b = 0 := by nlinarith [sq_nonneg (A a b)]
    rw [← h0, hAab0]
    nlinarith [sq_nonneg (v xb)]
  · have hid :
        A a a * (A a a * v xa ^ 2 + 2 * A a b * v xa * v xb + A b b * v xb ^ 2) =
          (A a a * v xa + A a b * v xb) ^ 2 + (A a a * A b b - A a b ^ 2) * v xb ^ 2 := by
      ring
    have hrhs :
        0 ≤ (A a a * v xa + A a b * v xb) ^ 2 + (A a a * A b b - A a b ^ 2) * v xb ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg hmin_ab (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right (hid ▸ hrhs) hpos

end LocallyPosSemidef

section ConesAndHierarchy

/-- `S^{n,k}` is closed in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isClosed_locallyPosSemidefSet (n k : ℕ) : IsClosed (locallyPosSemidefSet n k) := by
  have hherm : IsClosed {A : Matrix (Fin n) (Fin n) ℝ | A.IsHermitian} := by
    have heq : {A : Matrix (Fin n) (Fin n) ℝ | A.IsHermitian} =
        ⋂ p : Fin n × Fin n, {A : Matrix (Fin n) (Fin n) ℝ | A p.2 p.1 = A p.1 p.2} := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.IsHermitian, Prod.forall]
      refine ⟨fun h i j ↦ congr_fun (congr_fun h i) j, fun h ↦ ?_⟩
      ext i j
      exact h i j
    rw [heq]
    refine isClosed_iInter fun p ↦ ?_
    exact isClosed_eq
      ((continuous_apply p.1).comp (continuous_apply p.2))
      ((continuous_apply p.2).comp (continuous_apply p.1))
  have hsub : ∀ S : Finset (Fin n),
      IsClosed {A : Matrix (Fin n) (Fin n) ℝ |
        (A.submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n)).PosSemidef} := fun S ↦ by
    have hcont : Continuous
        (fun A : Matrix (Fin n) (Fin n) ℝ ↦
          A.submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n)) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply j.1).comp (continuous_apply i.1)
    exact isClosed_setOfPred_posSemidef.preimage hcont
  have heq : locallyPosSemidefSet n k =
      {A | A.IsHermitian} ∩
        ⋂ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          {A : Matrix (Fin n) (Fin n) ℝ |
            (A.submatrix (Subtype.val : S → Fin n) Subtype.val).PosSemidef} := by
    ext A
    simp [mem_locallyPosSemidefSet_iff, isLocallyPosSemidef_iff, Finset.mem_powersetCard]
  rw [heq]
  exact hherm.inter (isClosed_biInter fun S _ ↦ hsub S)

/-- `S^{n,k}` as a proper (closed, pointed, convex) cone in `Matrix (Fin n) (Fin n) ℝ`. -/
def locallyPosSemidefCone (n k : ℕ) : ProperCone ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := locallyPosSemidefSet n k
  add_mem' hA hB :=
    mem_locallyPosSemidefSet_iff.mpr
      ((mem_locallyPosSemidefSet_iff.mp hA).add (mem_locallyPosSemidefSet_iff.mp hB))
  zero_mem' := mem_locallyPosSemidefSet_iff.mpr (isLocallyPosSemidef_zero k)
  smul_mem' c _ hA :=
    mem_locallyPosSemidefSet_iff.mpr ((mem_locallyPosSemidefSet_iff.mp hA).smul c.2)
  isClosed' := isClosed_locallyPosSemidefSet n k

/-- Carrier identity for `locallyPosSemidefCone`. -/
@[simp, grind =]
theorem coe_locallyPosSemidefCone (n k : ℕ) :
    (locallyPosSemidefCone n k : Set (Matrix (Fin n) (Fin n) ℝ)) = locallyPosSemidefSet n k := by
  ext A
  rfl

/-- `S^{n,k}` is a convex subset of `Matrix (Fin n) (Fin n) ℝ`. -/
theorem convex_locallyPosSemidefSet (n k : ℕ) : Convex ℝ (locallyPosSemidefSet n k) :=
  (locallyPosSemidefCone n k).convex

/-- `S^{n,n}` coincides with the positive semidefinite cone in `Sym_n`. -/
theorem locallyPosSemidefSet_self_eq (n : ℕ) :
    locallyPosSemidefSet n n = {A : Matrix (Fin n) (Fin n) ℝ | A.PosSemidef} := by
  ext A
  simpa [mem_locallyPosSemidefSet_iff] using (isLocallyPosSemidef_card_iff (A := A))

/-- Every `n × n` positive semidefinite matrix belongs to `S^{n,k}`. -/
theorem posSemidefSet_subset_locallyPosSemidefSet (n k : ℕ) :
    {A : Matrix (Fin n) (Fin n) ℝ | A.PosSemidef} ⊆ locallyPosSemidefSet n k :=
  fun _ hA ↦ mem_locallyPosSemidefSet_iff.mpr (isLocallyPosSemidef_of_posSemidef hA)

/-- For `k + 1 ≤ n`, `S^{n, k+1} ⊆ S^{n, k}`. -/
theorem locallyPosSemidefSet_succ_subset {n k : ℕ} (hk : k + 1 ≤ n) :
    locallyPosSemidefSet n (k + 1) ⊆ locallyPosSemidefSet n k :=
  fun _ hA ↦ mem_locallyPosSemidefSet_iff.mpr
    ((mem_locallyPosSemidefSet_iff.mp hA).mono (Nat.le_succ k) (by simpa using hk))

private def localSeparationWitness (n k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.1 < k + 1 ∧ j.1 < k + 1 then (if i = j then (k : ℝ) - 1 else -1) else 0

private lemma isHermitian_localSeparationWitness (n k : ℕ) :
    (localSeparationWitness n k).IsHermitian := by
  ext i j
  simp only [localSeparationWitness, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij, and_comm]

private lemma localSeparationWitness_mem (n k : ℕ) :
    localSeparationWitness n k ∈ locallyPosSemidefSet n k := by
  rw [mem_locallyPosSemidefSet_iff, isLocallyPosSemidef_iff]
  refine ⟨isHermitian_localSeparationWitness n k, fun S hS ↦ ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_localSeparationWitness n k).submatrix _, fun x ↦ ?_⟩
  let T : Finset S := (Finset.univ : Finset S).filter fun a ↦ a.1.1 < k + 1
  have hTcard : (T.card : ℝ) ≤ k := by
    have hle : T.card ≤ (Finset.univ : Finset S).card := Finset.card_filter_le _ _
    rw [Finset.card_univ, Fintype.card_coe] at hle
    exact_mod_cast hle.trans hS.le
  have hquad :
      (star x ⬝ᵥ (localSeparationWitness n k).submatrix Subtype.val Subtype.val *ᵥ x) =
        (k : ℝ) * (∑ a ∈ T, x a ^ 2) - (∑ a ∈ T, x a) ^ 2 := by
    have hexpand :
        (star x ⬝ᵥ (localSeparationWitness n k).submatrix Subtype.val Subtype.val *ᵥ x) =
          ∑ a ∈ T, ∑ b ∈ T, x a * (if a = b then (k : ℝ) - 1 else -1) * x b := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Matrix.submatrix_apply,
        localSeparationWitness, Matrix.of_apply, Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.filter_subset (fun a : S ↦ a.1.1 < k + 1) Finset.univ)]
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha' : a.1.1 < k + 1 := (Finset.mem_filter.mp ha).2
        rw [← Finset.sum_subset (Finset.filter_subset (fun b : S ↦ b.1.1 < k + 1) Finset.univ)]
        · refine Finset.sum_congr rfl fun b hb ↦ ?_
          have hb' : b.1.1 < k + 1 := (Finset.mem_filter.mp hb).2
          have h1 : (a.1 = b.1 ↔ a = b) := Subtype.ext_iff.symm
          simp only [ha', hb', and_self, ↓reduceIte, h1, mul_assoc]
        · intro b _ hnb
          have hnb' : ¬ b.1.1 < k + 1 := fun h ↦ hnb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [hnb']
      · intro a _ hna
        have hna' : ¬ a.1.1 < k + 1 := fun h ↦ hna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact Finset.sum_eq_zero fun b _ ↦ by simp [hna']
    rw [hexpand]
    have hsplit :
        (∑ a ∈ T, ∑ b ∈ T, x a * (if a = b then (k : ℝ) - 1 else -1) * x b) =
          ∑ a ∈ T, ((k : ℝ) * x a ^ 2 - x a * ∑ b ∈ T, x b) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hrow :
          (∑ b ∈ T, x a * (if a = b then (k : ℝ) - 1 else -1) * x b) =
            (k : ℝ) * x a ^ 2 - ∑ b ∈ T, x a * x b := by
        rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha]
        simp only [↓reduceIte, mul_sub, mul_one]
        have hrest :
            ∑ b ∈ T.erase a, x a * (if a = b then (k : ℝ) - 1 else -1) * x b =
              - ∑ b ∈ T.erase a, x a * x b := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          simp only [(Finset.ne_of_mem_erase hb).symm, ↓reduceIte]
          ring
        rw [hrest]
        ring
      rw [hrow, ← Finset.mul_sum]
    rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [hquad]
  have hcs : (∑ a ∈ T, x a) ^ 2 ≤ (T.card : ℝ) * ∑ a ∈ T, x a ^ 2 := by
    simpa [one_mul, mul_one] using
      (Finset.sum_mul_sq_le_sq_mul_sq T (fun _ ↦ (1 : ℝ)) x)
  have hsum_nn : 0 ≤ ∑ a ∈ T, x a ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith

private lemma localSeparationWitness_notMem {n k : ℕ} (hkn : k < n) :
    localSeparationWitness n k ∉ locallyPosSemidefSet n (k + 1) := by
  intro hmem
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ i.1 < k + 1
  have hScard : S.card = k + 1 := by
    have himg : S.image Fin.val = Finset.range (k + 1) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range, S]
      exact ⟨fun ⟨_, hi, hm⟩ ↦ hm ▸ hi, fun hm ↦ ⟨⟨m, by omega⟩, hm, rfl⟩⟩
    rw [← Finset.card_image_of_injective S Fin.val_injective, himg, Finset.card_range]
  have hS := (mem_locallyPosSemidefSet_iff.mp hmem).submatrix_posSemidef hScard
  have hquad := hS.dotProduct_mulVec_nonneg (fun _ : S ↦ (1 : ℝ))
  have heval :
      (star (fun _ : S ↦ (1 : ℝ)) ⬝ᵥ
          (localSeparationWitness n k).submatrix Subtype.val Subtype.val *ᵥ fun _ : S ↦ (1 : ℝ)) =
        -((k : ℝ) + 1) := by
    have hdiag_sum :
        (∑ a : S, ∑ b : S, (if a = b then (k : ℝ) else 0)) = (k : ℝ) * (k + 1) := by
      have h1 : ∀ a : S, (∑ b : S, if a = b then (k : ℝ) else 0) = k := fun a ↦ by simp
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hScard, nsmul_eq_mul]
      push_cast
      ring
    have hall_sum : (∑ _a : S, ∑ _b : S, (1 : ℝ)) = ((k : ℝ) + 1) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hScard, nsmul_eq_mul,
        mul_one]
      push_cast
      ring
    have heq :
        (star (fun _ : S ↦ (1 : ℝ)) ⬝ᵥ
            (localSeparationWitness n k).submatrix Subtype.val Subtype.val *ᵥ
              fun _ : S ↦ (1 : ℝ)) =
          (∑ a : S, ∑ b : S, (if a = b then (k : ℝ) else 0)) - (∑ _a : S, ∑ _b : S, (1 : ℝ)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_one, one_mul, mul_one,
        Matrix.submatrix_apply, localSeparationWitness, Matrix.of_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have ha : a.1.1 < k + 1 := (Finset.mem_filter.mp a.2).2
      have hb : b.1.1 < k + 1 := (Finset.mem_filter.mp b.2).2
      by_cases hab : a = b
      · subst hab; simp [ha]
      · have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
        simp only [ha, hb, and_self, ↓reduceIte, hne, hab]
        ring
    rw [heq, hdiag_sum, hall_sum]
    ring
  rw [heval] at hquad
  linarith

/-- Strict cone containment `S^{n, k+1} ⊂ S^{n, k}` for every `k < n`. -/
theorem locallyPosSemidefSet_succ_ssubset {n k : ℕ} (hkn : k < n) :
    locallyPosSemidefSet n (k + 1) ⊂ locallyPosSemidefSet n k :=
  ⟨locallyPosSemidefSet_succ_subset (by omega), fun hsub ↦
    localSeparationWitness_notMem hkn (hsub (localSeparationWitness_mem n k))⟩

end ConesAndHierarchy

section EigenvalueSets

private lemma roots_prod_X_sub_C {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∏ i : ι, (Polynomial.X - Polynomial.C (f i))).roots = Finset.univ.val.map f := by
  have hprod : (∏ i : ι, (Polynomial.X - Polynomial.C (f i))) =
      ((Finset.univ.val.map f).map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]

private lemma exists_perm_of_multiset_map_eq_real {n : ℕ} {f g : Fin n → ℝ}
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ σ : Equiv.Perm (Fin n), f = g ∘ σ := by
  have hcount (u : Fin n → ℝ) (y : ℝ) :
      Fintype.card {i : Fin n // u i = y} = Multiset.count y (Finset.univ.val.map u) := by
    rw [Fintype.card_subtype, Finset.card_def, Multiset.count_map]
    simp [Finset.filter_val, eq_comm]
  let eFiber (y : ℝ) : {i : Fin n // f i = y} ≃ {i : Fin n // g i = y} :=
    Fintype.equivOfCardEq (by rw [hcount f y, hcount g y, h])
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight eFiber).trans (Equiv.sigmaFiberEquiv g)),
    funext fun i ↦ (eFiber (f i) ⟨i, rfl⟩).2.symm⟩

/-- An antitone tuple `lam` equals `orderedEigenvalues A hA` if and only if
`A.charpoly = ∏ i, (X - C (lam i))`. -/
theorem orderedEigenvalues_eq_iff_charpoly_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {lam : Fin n → ℝ} (hlam : Antitone lam) :
    orderedEigenvalues A hA = lam ↔
      A.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i)) := by
  refine ⟨fun heq ↦ heq ▸ orderedEigenvalues_charpoly A hA, fun hcp ↦ ?_⟩
  have hroots : Finset.univ.val.map (orderedEigenvalues A hA) = Finset.univ.val.map lam := by
    rw [← roots_prod_X_sub_C, ← orderedEigenvalues_charpoly A hA, hcp, roots_prod_X_sub_C]
  obtain ⟨σ, hσ⟩ := exists_perm_of_multiset_map_eq_real hroots
  rw [hσ]
  exact Tuple.unique_antitone (σ := σ) (τ := 1)
    (hσ ▸ orderedEigenvalues_antitone A hA) hlam

/-- A tuple `lam` belongs to `λ(S^{n,k})` if and only if there is a `k`-locally PSD matrix `A`
with characteristic polynomial `∏ i, (X - C (lam i))`. -/
theorem mem_permutedEigenvalueSet_iff_exists_charpoly_eq {n k : ℕ} {lam : Fin n → ℝ} :
    lam ∈ permutedEigenvalueSet n k ↔
      ∃ A : Matrix (Fin n) (Fin n) ℝ,
        IsLocallyPosSemidef k A ∧
          A.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i)) := by
  constructor
  · rintro hmem
    obtain ⟨A, hA, σ, rfl⟩ := mem_permutedEigenvalueSet_iff.mp hmem
    refine ⟨A, hA, ?_⟩
    rw [orderedEigenvalues_charpoly A hA.isHermitian]
    exact (Fintype.prod_equiv σ _ _ fun _ ↦ rfl).symm
  · rintro ⟨A, hA, hcp⟩
    have hroots : Finset.univ.val.map lam =
        Finset.univ.val.map (orderedEigenvalues A hA.isHermitian) := by
      rw [← roots_prod_X_sub_C, ← hcp, orderedEigenvalues_charpoly A hA.isHermitian,
        roots_prod_X_sub_C]
    obtain ⟨σ, hσ⟩ := exists_perm_of_multiset_map_eq_real hroots
    exact mem_permutedEigenvalueSet_iff.mpr ⟨A, hA, σ, hσ.symm⟩

/-- `λ_≤(S^{n,k})` is the intersection of `λ(S^{n,k})` with the antitone chamber. -/
theorem orderedEigenvalueSet_eq_inter_antitone (n k : ℕ) :
    orderedEigenvalueSet n k = {lam ∈ permutedEigenvalueSet n k | Antitone lam} := by
  ext lam
  simp only [mem_orderedEigenvalueSet_iff, Set.mem_ofPred_eq, mem_permutedEigenvalueSet_iff]
  refine ⟨fun ⟨A, hA, hlam⟩ ↦
      ⟨⟨A, hA, 1, hlam⟩, hlam ▸ orderedEigenvalues_antitone A hA.isHermitian⟩,
    fun ⟨⟨A, hA, σ, hσ⟩, hanti⟩ ↦ ⟨A, hA, ?_⟩⟩
  rw [← hσ]
  exact Tuple.unique_antitone (σ := (1 : Equiv.Perm (Fin n))) (τ := σ)
    (by simpa using orderedEigenvalues_antitone A hA.isHermitian) (hσ ▸ hanti)

/-- Every nonnegative vector in `ℝ^n` belongs to `λ(S^{n,k})`. -/
theorem mem_permutedEigenvalueSet_of_nonneg {n k : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) : lam ∈ permutedEigenvalueSet n k := by
  rw [mem_permutedEigenvalueSet_iff_exists_charpoly_eq]
  exact ⟨Matrix.diagonal lam, isLocallyPosSemidef_of_posSemidef (Matrix.PosSemidef.diagonal hlam),
    Matrix.charpoly_diagonal lam⟩

/-- The permuted eigenvalue set `λ(S^{n,n})` of the positive semidefinite cone coincides with the
nonnegative orthant `ℝ^n_{≥ 0}`. -/
theorem permutedEigenvalueSet_self_eq (n : ℕ) :
    permutedEigenvalueSet n n = {lam : Fin n → ℝ | ∀ i, 0 ≤ lam i} := by
  ext lam
  refine ⟨fun hmem i ↦ ?_, mem_permutedEigenvalueSet_of_nonneg⟩
  obtain ⟨A, hA, σ, rfl⟩ := mem_permutedEigenvalueSet_iff.mp hmem
  have hPSD : A.PosSemidef := isLocallyPosSemidef_card_iff.mp (by simpa using hA)
  simpa [orderedEigenvalues_def] using
    hPSD.eigenvalues_nonneg (Tuple.sortDesc hA.isHermitian.eigenvalues (σ i))

/-- `λ(S^{n,k})` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_permutedEigenvalueSet {n k : ℕ} {c : ℝ} (hc : 0 ≤ c) {lam : Fin n → ℝ}
    (hlam : lam ∈ permutedEigenvalueSet n k) : c • lam ∈ permutedEigenvalueSet n k := by
  rw [mem_permutedEigenvalueSet_iff_exists_charpoly_eq] at hlam ⊢
  obtain ⟨A, hA, hcp⟩ := hlam
  refine ⟨c • A, hA.smul hc, ?_⟩
  rcases hc.eq_or_lt with rfl | hcpos
  · simp [Matrix.charpoly_zero]
  · have hc0 : c ≠ 0 := hcpos.ne'
    let f : ℝ[X] →+* ℝ[X] := Polynomial.compRingHom (Polynomial.C c⁻¹ * Polynomial.X)
    have hcm : Matrix.charmatrix (c • A) =
        Polynomial.C c • f.mapMatrix (Matrix.charmatrix A) := by
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp only [f, Matrix.charmatrix_apply_eq, Matrix.smul_apply, smul_eq_mul,
          RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_compRingHom,
          Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_mul]
        rw [mul_sub, ← mul_assoc, ← Polynomial.C_mul (a := c) (b := c⁻¹), mul_inv_cancel₀ hc0,
          map_one, one_mul]
      · simp only [f, Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.smul_apply, smul_eq_mul,
          RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_compRingHom,
          Polynomial.neg_comp, Polynomial.C_comp, map_mul, mul_neg]
    rw [Matrix.charpoly, hcm, Matrix.det_smul, ← Finset.card_univ, ← Finset.prod_const,
      ← RingHom.map_det, ← Matrix.charpoly, hcp, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [f, Polynomial.coe_compRingHom, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.C_comp, Pi.smul_apply, smul_eq_mul, map_mul]
    rw [mul_sub, ← mul_assoc, ← Polynomial.C_mul (a := c) (b := c⁻¹), mul_inv_cancel₀ hc0,
      map_one, one_mul]

end EigenvalueSets

end Papers.arxiv_2103_15811

end
