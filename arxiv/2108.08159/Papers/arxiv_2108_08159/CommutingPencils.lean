module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hieu Ha Van, Vu Le Anh, and Hoa Duong Quang,
"Classification of a Class of Solvable Real Lie Algebras by using Techniques in Matrix Theory",
arXiv:2108.08159 (staged source HieuVuHoa_Ver10.tex), https://arxiv.org/abs/2108.08159.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2108_08159.Triangularization

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Nonsingular Pencils, Odd-Rank Singular Operators, and Planar Commuting Bounds

This module formalizes the commuting-pencil, real-root, and 2-dimensional commuting subspace bounds
of Hieu Ha Van, Vu Le Anh, and Hoa Duong Quang, *Classification of a Class of Solvable Real Lie
Algebras by using Techniques in Matrix Theory* (`arXiv:2108.08159`, staged source
`HieuVuHoa_Ver10.tex`), proved under standard Lean axioms:

1. **Nonsingular linear combinations of commuting upper-triangular matrices**: over any infinite
   field $K$, if upper-triangular $m \times m$ matrices $A_1, \dots, A_s$ commute pairwise and
   their column spaces span $K^m$, some linear combination $\sum_i \alpha_i A_i$ is nonsingular;
   commutativity cannot be omitted even for $m = 2$. By simultaneous unitary triangularization and
   multivariate polynomial descent, any finite commuting family of real endomorphisms whose ranges
   span the space admits a bijective real linear combination.
2. **Odd-dimensional singular pencils and $2$-dimensional commuting dimension bounds**: every
   odd-degree real polynomial has a real root, so any subspace $W \le \mathrm{End}_{\mathbb{R}}(V)$
   of dimension $\ge 2$ on an odd-dimensional real space contains a nonzero non-bijective operator;
   moreover, any commuting subspace on a $2$-dimensional vector space has dimension at most $2$.

## Main declarations

- `Papers.arxiv_2108_08159.exists_isUnit_sum_smul_of_commute_isUpperTriangular`,
  `Papers.arxiv_2108_08159.exists_isUnit_sum_smul_of_commute_isUpperTriangular_finset`:
  nonsingular linear combination of commuting upper-triangular spanning matrices.
- `Papers.arxiv_2108_08159.not_exists_isUnit_sum_smul_single_fin_two`: $2 \times 2$
  counterexample showing commutativity is essential.
- `Papers.arxiv_2108_08159.exists_bijective_sum_smul_of_commute_iSup_range_eq_top`: existence
  of a bijective real linear combination of a finite commuting spanning family of endomorphisms.
- `Papers.arxiv_2108_08159.exists_isRoot_of_odd_natDegree_real`,
  `Papers.arxiv_2108_08159.exists_ne_zero_not_bijective_of_odd_finrank`: odd-degree real roots
  and existence of a nonzero singular operator in any $\ge 2$-dimensional subspace on odd rank.
- `Papers.arxiv_2108_08159.mem_span_one_pair_of_commute_fin_two`,
  `Papers.arxiv_2108_08159.finrank_le_two_of_commute_fin_two`,
  `Papers.arxiv_2108_08159.finrank_le_two_of_commute_of_finrank_eq_two`: $\dim_K W \le 2$ for
  any subspace of pairwise commuting $2 \times 2$ matrices or endomorphisms in dimension $2$.

## Source correspondence

In `HieuVuHoa_Ver10.tex` (`arXiv:2108.08159`):
- Lemma 3.3 (lines 332–370):
  `Papers.arxiv_2108_08159.exists_isUnit_sum_smul_of_commute_isUpperTriangular`,
  `Papers.arxiv_2108_08159.exists_isUnit_sum_smul_of_commute_isUpperTriangular_finset`,
  `Papers.arxiv_2108_08159.not_exists_isUnit_sum_smul_single_fin_two`.
- Theorem 3.2 (item (2) linear-algebra engine, lines 391–400):
  `Papers.arxiv_2108_08159.exists_bijective_sum_smul_of_commute_iSup_range_eq_top`.
- Theorem 3.4 (item (3)) and Theorem 3.6 (Cases 2–3 helpers):
  `Papers.arxiv_2108_08159.exists_isRoot_of_odd_natDegree_real`,
  `Papers.arxiv_2108_08159.exists_ne_zero_not_bijective_of_odd_finrank`,
  `Papers.arxiv_2108_08159.mem_span_one_pair_of_commute_fin_two`,
  `Papers.arxiv_2108_08159.finrank_le_two_of_commute_fin_two`,
  `Papers.arxiv_2108_08159.finrank_le_two_of_commute_of_finrank_eq_two`.
-/

@[expose] public section

namespace Papers.arxiv_2108_08159

open Matrix
open scoped Matrix

/-! ### Nonsingular Linear Combinations of Commuting Upper-Triangular Matrices -/

private lemma mem_iSup_range_iff_exists_sum {R V W : Type*} [Semiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    {s : ℕ} (f : Fin s → V →ₗ[R] W) (w : W) :
    w ∈ (⨆ i, LinearMap.range (f i)) ↔ ∃ x : Fin s → V, ∑ i, f i (x i) = w := by
  constructor
  · intro hw
    let M : Submodule R W :=
      { carrier := {u : W | ∃ x : Fin s → V, ∑ i, f i (x i) = u}
        add_mem' := by
          rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
          exact ⟨x₁ + x₂, by simp [Finset.sum_add_distrib]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro c _ ⟨x, rfl⟩
          exact ⟨c • x, by simp [Finset.smul_sum]⟩ }
    have hle : (⨆ i, LinearMap.range (f i)) ≤ M := by
      refine iSup_le fun i₀ _ ⟨v, hv⟩ ↦ ⟨Pi.single i₀ v, ?_⟩
      rw [← hv, Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · exact fun h ↦ absurd (Finset.mem_univ i₀) h
    exact hle hw
  · rintro ⟨x, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨x i, rfl⟩

private lemma isUpperTriangular_smul {K n : Type*} [MulZeroClass K] [LT n]
    {M : Matrix n n K} (hM : M.IsUpperTriangular) (c : K) :
    (c • M).IsUpperTriangular :=
  fun _ _ hji ↦ by simp [hM hji]

private lemma isUpperTriangular_sum_smul {K ι n : Type*} [Semiring K] [LT n]
    (s : Finset ι) (α : ι → K) (M : ι → Matrix n n K)
    (hM : ∀ i ∈ s, (M i).IsUpperTriangular) :
    (∑ i ∈ s, α i • M i).IsUpperTriangular := fun a b hba ↦ by
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun i hi ↦ by simp [hM i hi hba]

private lemma exists_diag_last_ne_zero_of_iSup_range_eq_top {K : Type*} [Field K] {d s : ℕ}
    {A : Fin s → Matrix (Fin (d + 1)) (Fin (d + 1)) K}
    (htri : ∀ i, (A i).IsUpperTriangular)
    (hspan : (⨆ i, LinearMap.range (A i).mulVecLin) = ⊤) :
    ∃ i₀ : Fin s, A i₀ (Fin.last d) (Fin.last d) ≠ 0 := by
  by_contra! hall
  have hmem : Pi.single (Fin.last d) (1 : K) ∈ (⨆ i, LinearMap.range (A i).mulVecLin) :=
    hspan ▸ Submodule.mem_top
  obtain ⟨x, hx⟩ := (mem_iSup_range_iff_exists_sum _ _).mp hmem
  have hlast := congrFun hx (Fin.last d)
  simp only [Finset.sum_apply, mulVecLin_apply, mulVec, dotProduct, Pi.single_eq_same] at hlast
  have hzero : ∑ i : Fin s, ∑ j : Fin (d + 1), A i (Fin.last d) j * x i j = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rcases lt_or_eq_of_le (Fin.le_last j) with hj_lt | rfl
      · have h0 : A i (Fin.last d) j = 0 := htri i hj_lt
        rw [h0, zero_mul]
      · rw [hall i, zero_mul]
  exact one_ne_zero (hlast.symm.trans hzero)

private lemma submatrix_castSucc_iSup_range_eq_top {K : Type*} [Field K] {d s : ℕ}
    {A' : Fin s → Matrix (Fin (d + 1)) (Fin (d + 1)) K} {i₀ : Fin s}
    (htri' : ∀ i, (A' i).IsUpperTriangular)
    (hcomm' : ∀ i j, A' i * A' j = A' j * A' i)
    (hc : A' i₀ (Fin.last d) (Fin.last d) ≠ 0)
    (hlast_zero : ∀ i, i ≠ i₀ → A' i (Fin.last d) (Fin.last d) = 0)
    (hspan' : (⨆ i, LinearMap.range (A' i).mulVecLin) = ⊤) :
    (⨆ i, LinearMap.range ((A' i).submatrix Fin.castSucc Fin.castSucc).mulVecLin) = ⊤ := by
  classical
  let c : K := A' i₀ (Fin.last d) (Fin.last d)
  have hcol_last : ∀ i : Fin s, i ≠ i₀ → ∀ j : Fin (d + 1),
      A' i j (Fin.last d) =
        c⁻¹ * ((∑ a : Fin d, A' i₀ j a.castSucc * A' i a.castSucc (Fin.last d)) -
          (∑ a : Fin d, A' i j a.castSucc * A' i₀ a.castSucc (Fin.last d))) := by
    intro i hi j
    have heq := congrFun (congrFun (hcomm' i₀ i) j) (Fin.last d)
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      hlast_zero i hi, mul_zero, add_zero] at heq
    have hsolve : A' i j (Fin.last d) * c =
        (∑ a : Fin d, A' i₀ j a.castSucc * A' i a.castSucc (Fin.last d)) -
          (∑ a : Fin d, A' i j a.castSucc * A' i₀ a.castSucc (Fin.last d)) :=
      eq_sub_iff_add_eq'.mpr heq.symm
    exact (mul_inv_cancel_right₀ hc _).symm.trans (by rw [hsolve, mul_comm])
  rw [eq_top_iff]
  intro u _
  let w : Fin (d + 1) → K := Fin.snoc u 0
  have hw_mem : w ∈ (⨆ i, LinearMap.range (A' i).mulVecLin) := hspan' ▸ Submodule.mem_top
  obtain ⟨x, hx⟩ := (mem_iSup_range_iff_exists_sum _ w).mp hw_mem
  let z₀ : Fin d → K := fun a ↦ x i₀ a.castSucc +
    ∑ k ∈ Finset.univ.erase i₀, x k (Fin.last d) * c⁻¹ * A' k a.castSucc (Fin.last d)
  let y : Fin s → Fin d → K := fun i a ↦
    if i = i₀ then z₀ a else x i a.castSucc - x i (Fin.last d) * c⁻¹ * A' i₀ a.castSucc (Fin.last d)
  have hdecomp : ∀ j : Fin (d + 1),
      (∑ i : Fin s, (A' i *ᵥ x i) j) =
        x i₀ (Fin.last d) * A' i₀ j (Fin.last d) +
          ∑ i : Fin s, (A' i *ᵥ Fin.snoc (y i) 0) j := by
    intro j
    have hsplit_lhs : (∑ i : Fin s, (A' i *ᵥ x i) j) =
        (∑ i : Fin s, ∑ a : Fin d, A' i j a.castSucc * x i a.castSucc) +
          (x i₀ (Fin.last d) * A' i₀ j (Fin.last d) +
            ∑ k ∈ Finset.univ.erase i₀, A' k j (Fin.last d) * x k (Fin.last d)) := by
      have h1 : ∀ i : Fin s, (A' i *ᵥ x i) j =
          (∑ a : Fin d, A' i j a.castSucc * x i a.castSucc) +
            A' i j (Fin.last d) * x i (Fin.last d) := fun i ↦ by
        simp [mulVec, dotProduct, Fin.sum_univ_castSucc]
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), mul_comm (A' i₀ j (Fin.last d))]
    have hsplit_rhs : (∑ i : Fin s, (A' i *ᵥ Fin.snoc (y i) 0) j) =
        ∑ i : Fin s, ∑ a : Fin d, A' i j a.castSucc * y i a :=
      Finset.sum_congr rfl fun i _ ↦ by simp [mulVec, dotProduct, Fin.sum_univ_castSucc]
    rw [hsplit_lhs, hsplit_rhs,
      ← Finset.add_sum_erase _ (fun i ↦ ∑ a : Fin d, A' i j a.castSucc * y i a)
        (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ (fun i ↦ ∑ a : Fin d, A' i j a.castSucc * x i a.castSucc)
        (Finset.mem_univ i₀)]
    have hy_i0 : (∑ a : Fin d, A' i₀ j a.castSucc * y i₀ a) =
        (∑ a : Fin d, A' i₀ j a.castSucc * x i₀ a.castSucc) +
          ∑ k ∈ Finset.univ.erase i₀, x k (Fin.last d) * c⁻¹ *
            ∑ a : Fin d, A' i₀ j a.castSucc * A' k a.castSucc (Fin.last d) := by
      simp only [y, ↓reduceIte, z₀, mul_add, Finset.sum_add_distrib]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    have hy_erase : (∑ k ∈ Finset.univ.erase i₀, ∑ a : Fin d, A' k j a.castSucc * y k a) =
        (∑ k ∈ Finset.univ.erase i₀, ∑ a : Fin d, A' k j a.castSucc * x k a.castSucc) -
          ∑ k ∈ Finset.univ.erase i₀, x k (Fin.last d) * c⁻¹ *
            ∑ a : Fin d, A' k j a.castSucc * A' i₀ a.castSucc (Fin.last d) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [y, (Finset.mem_erase.mp hk).1, ↓reduceIte, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    have hlast_erase : (∑ k ∈ Finset.univ.erase i₀, A' k j (Fin.last d) * x k (Fin.last d)) =
        (∑ k ∈ Finset.univ.erase i₀, x k (Fin.last d) * c⁻¹ *
            ∑ a : Fin d, A' i₀ j a.castSucc * A' k a.castSucc (Fin.last d)) -
          (∑ k ∈ Finset.univ.erase i₀, x k (Fin.last d) * c⁻¹ *
            ∑ a : Fin d, A' k j a.castSucc * A' i₀ a.castSucc (Fin.last d)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [hcol_last k (Finset.mem_erase.mp hk).1 j]; ring
    rw [hy_i0, hy_erase, hlast_erase]
    ring
  have ht0 : x i₀ (Fin.last d) = 0 := by
    have hlast_eq := hdecomp (Fin.last d)
    have hlhs0 : (∑ i : Fin s, (A' i *ᵥ x i) (Fin.last d)) = 0 := by
      simpa [w] using congrFun hx (Fin.last d)
    have hrhs0 : (∑ i : Fin s, (A' i *ᵥ Fin.snoc (y i) 0) (Fin.last d)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
          mul_zero, add_zero]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have h0 : A' i (Fin.last d) a.castSucc = 0 := htri' i (Fin.castSucc_lt_last a)
        rw [h0, zero_mul]
    rw [hlhs0, hrhs0, add_zero] at hlast_eq
    exact (mul_eq_zero.mp hlast_eq.symm).resolve_right hc
  rw [mem_iSup_range_iff_exists_sum]
  refine ⟨y, funext fun a ↦ ?_⟩
  have ha_eq := hdecomp a.castSucc
  have hlhs_a : (∑ i : Fin s, (A' i *ᵥ x i) a.castSucc) = u a := by
    simpa [w] using congrFun hx a.castSucc
  rw [hlhs_a, ht0, zero_mul, zero_add] at ha_eq
  rw [Finset.sum_apply, ha_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mulVec, dotProduct, Fin.sum_univ_castSucc]

private lemma exists_isUnit_sum_smul_with_ne_zero {K : Type*} [Field K] [Infinite K] {d s : ℕ}
    {B : Fin s → Matrix (Fin d) (Fin d) K} (htriB : ∀ i, (B i).IsUpperTriangular)
    {δ : Fin s → K} (hδ : IsUnit (∑ i, δ i • B i)) (i₀ : Fin s) :
    ∃ γ : Fin s → K, γ i₀ ≠ 0 ∧ IsUnit (∑ i, γ i • B i) := by
  classical
  by_cases hδ0 : δ i₀ ≠ 0
  · exact ⟨δ, hδ0, hδ⟩
  push Not at hδ0
  let M₀ : Matrix (Fin d) (Fin d) K := ∑ i, δ i • B i
  have hM₀_tri : M₀.IsUpperTriangular :=
    isUpperTriangular_sum_smul Finset.univ δ B (fun i _ ↦ htriB i)
  have hM₀_det : M₀.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det M₀).mp hδ)
  rw [det_of_isUpperTriangular hM₀_tri] at hM₀_det
  have hM₀_diag : ∀ a : Fin d, M₀ a a ≠ 0 := fun a ↦
    (Finset.prod_ne_zero_iff.mp hM₀_det) a (Finset.mem_univ a)
  let bad : Finset K :=
    insert 0 (Finset.univ.image (fun a : Fin d ↦ -(M₀ a a * (B i₀ a a)⁻¹)))
  obtain ⟨t, ht_not_mem⟩ := Infinite.exists_notMem_finset bad
  have ht_ne : t ≠ 0 := fun h ↦ ht_not_mem (by simp [bad, h])
  let γ : Fin s → K := Function.update δ i₀ t
  refine ⟨γ, by simp [γ, ht_ne], ?_⟩
  have hsum : (∑ i, γ i • B i) = t • B i₀ + M₀ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    simp only [γ, Function.update_self]
    have herase : ∑ i ∈ Finset.univ.erase i₀, Function.update δ i₀ t i • B i = M₀ := by
      conv_rhs => rw [show M₀ = ∑ i, δ i • B i from rfl,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hδ0, zero_smul, zero_add]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [herase]
  have htri_sum : (t • B i₀ + M₀).IsUpperTriangular :=
    (isUpperTriangular_smul (htriB i₀) t).add hM₀_tri
  rw [hsum, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_of_isUpperTriangular htri_sum,
    Finset.prod_ne_zero_iff]
  intro a _ hzero
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hzero
  by_cases hBa : B i₀ a a = 0
  · rw [hBa, mul_zero, zero_add] at hzero
    exact hM₀_diag a hzero
  · have ht_eq : t = -(M₀ a a * (B i₀ a a)⁻¹) := by
      have h1 : t * B i₀ a a = -M₀ a a := eq_neg_of_add_eq_zero_left hzero
      calc t = (t * B i₀ a a) * (B i₀ a a)⁻¹ := (mul_inv_cancel_right₀ hBa t).symm
        _ = -(M₀ a a * (B i₀ a a)⁻¹) := by rw [h1, neg_mul]
    exact ht_not_mem
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ht_eq.symm⟩))

/-- **Nonsingular linear combination of commuting upper-triangular matrices**: over any infinite
field `K`, if `A : Fin s → Matrix (Fin m) (Fin m) K` is a pairwise commuting family of
upper-triangular matrices whose column spaces span `Fin m → K`, then there exist scalars
`α : Fin s → K` such that `∑ i, α i • A i` is invertible. -/
theorem exists_isUnit_sum_smul_of_commute_isUpperTriangular
    {K : Type*} [Field K] [Infinite K] {m s : ℕ}
    (A : Fin s → Matrix (Fin m) (Fin m) K)
    (htri : ∀ i, (A i).IsUpperTriangular)
    (hcomm : ∀ i j, A i * A j = A j * A i)
    (hspan : (⨆ i, LinearMap.range (A i).mulVecLin) = ⊤) :
    ∃ α : Fin s → K, IsUnit (∑ i, α i • A i) := by
  induction m with
  | zero => exact ⟨0, by rw [isUnit_iff_isUnit_det]; simp [det_isEmpty]⟩
  | succ d ih =>
    obtain ⟨i₀, hc⟩ := exists_diag_last_ne_zero_of_iSup_range_eq_top htri hspan
    let c : K := A i₀ (Fin.last d) (Fin.last d)
    let β : Fin s → K := fun i ↦ if i = i₀ then 0 else A i (Fin.last d) (Fin.last d) * c⁻¹
    let A' : Fin s → Matrix (Fin (d + 1)) (Fin (d + 1)) K := fun i ↦ A i - β i • A i₀
    have htri' : ∀ i, (A' i).IsUpperTriangular :=
      fun i ↦ (htri i).sub (isUpperTriangular_smul (htri i₀) (β i))
    have hcomm' : ∀ i j, A' i * A' j = A' j * A' i := fun i j ↦ by
      simp only [A', sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hcomm i j, hcomm i i₀,
        hcomm i₀ j]
      ext a b; dsimp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hA'_i0 : A' i₀ = A i₀ := by simp [A', β]
    have hlast_zero : ∀ i, i ≠ i₀ → A' i (Fin.last d) (Fin.last d) = 0 := fun i hi ↦ by
      simp [A', β, hi, c, inv_mul_cancel_right₀ hc]
    have hspan' : (⨆ i, LinearMap.range (A' i).mulVecLin) = ⊤ := by
      rw [eq_top_iff, ← hspan, iSup_le_iff]
      rintro i _ ⟨x, rfl⟩
      have hAi : A i = A' i + β i • A' i₀ := by simp [A', hA'_i0]
      have hx_eq : (A i).mulVecLin x = (A' i).mulVecLin x + (A' i₀).mulVecLin (β i • x) := by
        ext a; simp [hAi]
      rw [hx_eq]
      exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem i ⟨x, rfl⟩)
        (Submodule.mem_iSup_of_mem i₀ ⟨β i • x, rfl⟩)
    let B : Fin s → Matrix (Fin d) (Fin d) K := fun i ↦ (A' i).submatrix Fin.castSucc Fin.castSucc
    have htriB : ∀ i, (B i).IsUpperTriangular := fun i _ _ hba ↦
      htri' i (Fin.castSucc_lt_castSucc_iff.mpr hba)
    have hsub_mul : ∀ i j, B i * B j = ((A' i * A' j).submatrix Fin.castSucc Fin.castSucc) := by
      intro i j; ext a b
      simp only [B, submatrix_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
      have h0 : A' j (Fin.last d) b.castSucc = 0 := htri' j (Fin.castSucc_lt_last b)
      rw [h0, mul_zero, add_zero]
    have hcommB : ∀ i j, B i * B j = B j * B i := fun i j ↦ by
      rw [hsub_mul, hsub_mul, hcomm']
    have hspanB : (⨆ i, LinearMap.range (B i).mulVecLin) = ⊤ :=
      submatrix_castSucc_iSup_range_eq_top htri' hcomm' (hA'_i0.symm ▸ hc) hlast_zero hspan'
    obtain ⟨δ, hδ⟩ := ih B htriB hcommB hspanB
    obtain ⟨γ, hγ_i0, hγ_unit⟩ := exists_isUnit_sum_smul_with_ne_zero htriB hδ i₀
    let α : Fin s → K := fun i ↦ γ i - if i = i₀ then ∑ k, γ k * β k else 0
    refine ⟨α, ?_⟩
    have hsum_eq : (∑ i, α i • A i) = ∑ i, γ i • A' i := by
      ext a b
      rw [Matrix.sum_apply, Matrix.sum_apply]
      simp only [Matrix.smul_apply, smul_eq_mul, α, A', Matrix.sub_apply, sub_mul, mul_sub,
        Finset.sum_sub_distrib]
      congr 1
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_eq, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have hM_tri : (∑ i, γ i • A' i).IsUpperTriangular :=
      isUpperTriangular_sum_smul Finset.univ γ A' (fun i _ ↦ htri' i)
    rw [det_of_isUpperTriangular hM_tri, Fin.prod_univ_castSucc]
    have hB_tri : (∑ i, γ i • B i).IsUpperTriangular :=
      isUpperTriangular_sum_smul Finset.univ γ B (fun i _ ↦ htriB i)
    have hB_det : (∑ i, γ i • B i).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hγ_unit)
    rw [det_of_isUpperTriangular hB_tri] at hB_det
    have hprod_eq : (∏ a : Fin d, (∑ i, γ i • A' i) a.castSucc a.castSucc) =
        ∏ a : Fin d, (∑ i, γ i • B i) a a :=
      Finset.prod_congr rfl fun a _ ↦ by rw [Matrix.sum_apply, Matrix.sum_apply]; rfl
    have hlast_val : (∑ i, γ i • A' i) (Fin.last d) (Fin.last d) = γ i₀ * c := by
      rw [Matrix.sum_apply, Finset.sum_eq_single i₀]
      · simp [hA'_i0, c]
      · intro i _ hi; simp [hlast_zero i hi]
      · exact fun h ↦ absurd (Finset.mem_univ i₀) h
    rw [hprod_eq, hlast_val]
    exact mul_ne_zero hB_det (mul_ne_zero hγ_i0 hc)

/-- Finite-set complex formulation of `exists_isUnit_sum_smul_of_commute_isUpperTriangular`:
for any finite set `S` of pairwise commuting upper-triangular complex `m × m` matrices whose column
spaces span `Fin m → ℂ`, some `ℂ`-linear combination `∑ A ∈ S, α A • A` is nonsingular. -/
theorem exists_isUnit_sum_smul_of_commute_isUpperTriangular_finset
    {m : ℕ} (S : Finset (Matrix (Fin m) (Fin m) ℂ))
    (htri : ∀ A ∈ S, A.IsUpperTriangular)
    (hcomm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A)
    (hspan : (⨆ A ∈ S, LinearMap.range A.mulVecLin) = ⊤) :
    ∃ α : Matrix (Fin m) (Fin m) ℂ → ℂ, IsUnit (∑ A ∈ S, α A • A) := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  let A : Fin S.card → Matrix (Fin m) (Fin m) ℂ := fun i ↦ (e i).1
  have hspan_fin : (⨆ i, LinearMap.range (A i).mulVecLin) = ⊤ := by
    rw [← hspan]
    exact le_antisymm (iSup_le fun i ↦ le_iSup₂_of_le (e i).1 (e i).2 le_rfl)
      (iSup₂_le fun M hM ↦ le_iSup_of_le (e.symm ⟨M, hM⟩) (by simp [A]))
  obtain ⟨α₀, hα₀⟩ := exists_isUnit_sum_smul_of_commute_isUpperTriangular A
    (fun i ↦ htri (e i).1 (e i).2) (fun i j ↦ hcomm (e i).1 (e i).2 (e j).1 (e j).2) hspan_fin
  classical
  refine ⟨fun M ↦ if hM : M ∈ S then α₀ (e.symm ⟨M, hM⟩) else 0, ?_⟩
  have hsum : (∑ M ∈ S, (if hM : M ∈ S then α₀ (e.symm ⟨M, hM⟩) else 0) • M) =
      ∑ i : Fin S.card, α₀ i • A i := by
    rw [← Finset.sum_coe_sort S]
    exact Fintype.sum_equiv e.symm _ _ fun x ↦ by simp [A, x.2]
  rwa [hsum]

/-- **Sharpness of commutativity**: on `Fin 2`, the non-commuting upper-triangular matrix units
`E₀₁ = single 0 1 1` and `E₁₁ = single 1 1 1` have column spaces spanning `Fin 2 → K`, yet every
linear combination `α 0 • E₀₁ + α 1 • E₁₁` has zero first column and is therefore singular. -/
theorem not_exists_isUnit_sum_smul_single_fin_two {K : Type*} [Field K] :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) K :=
      ![Matrix.single (0 : Fin 2) (1 : Fin 2) 1, Matrix.single (1 : Fin 2) (1 : Fin 2) 1]
    (∀ i, (A i).IsUpperTriangular) ∧
      (⨆ i, LinearMap.range (A i).mulVecLin) = ⊤ ∧
      ¬ ∃ α : Fin 2 → K, IsUnit (∑ i, α i • A i) := by
  intro A
  refine ⟨?_, ?_, ?_⟩
  · intro i r s hrs; fin_cases i <;> fin_cases r <;> fin_cases s <;> simp_all [A]
  · rw [eq_top_iff]
    intro v _
    rw [mem_iSup_range_iff_exists_sum]
    refine ⟨![![0, v 0], ![0, v 1]], ?_⟩
    ext j; fin_cases j <;> simp [A, Fin.sum_univ_two, mulVec, dotProduct]
  · rintro ⟨α, hunit⟩
    have hdet : (∑ i, α i • A i).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hunit)
    apply hdet
    rw [det_fin_two]
    simp [A, Fin.sum_univ_two]

/-! ### Nonsingular Real Linear Combinations of Commuting Spanning Endomorphisms -/

/-- **Real nonsingular linear combination of commuting spanning endomorphisms**: if `f` is a finite
family of pairwise commuting endomorphisms of a finite-dimensional real vector space `V` whose
ranges span `V`, then some real linear combination `∑ i, α i • f i` is bijective. -/
theorem exists_bijective_sum_smul_of_commute_iSup_range_eq_top
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] (f : ι → Module.End ℝ V)
    (hcomm : ∀ i j, f i ∘ₗ f j = f j ∘ₗ f i)
    (hspan : (⨆ i, LinearMap.range (f i)) = ⊤) :
    ∃ α : ι → ℝ, Function.Bijective (∑ i, α i • f i : Module.End ℝ V) := by
  let m := Module.finrank ℝ V
  let s := Fintype.card ι
  let eV : Module.Basis (Fin m) ℝ V := Module.finBasis ℝ V
  let eι : Fin s ≃ ι := (Fintype.equivFin ι).symm
  let M : Fin s → Matrix (Fin m) (Fin m) ℝ := fun k ↦ LinearMap.toMatrix eV eV (f (eι k))
  have hM_span : ∀ u : Fin m → ℝ, ∃ y : Fin s → Fin m → ℝ, ∑ k, M k *ᵥ y k = u := by
    intro u
    have htop : (⨆ k : Fin s, LinearMap.range (f (eι k))) = ⊤ := by
      rw [← hspan]
      exact le_antisymm (iSup_le fun k ↦ le_iSup (fun i ↦ LinearMap.range (f i)) (eι k))
        (iSup_le fun i ↦ le_iSup_of_le (eι.symm i) (by simp))
    have hv : eV.equivFun.symm u ∈ (⨆ k : Fin s, LinearMap.range (f (eι k))) :=
      htop ▸ Submodule.mem_top
    obtain ⟨x, hx⟩ := (mem_iSup_range_iff_exists_sum (fun k ↦ f (eι k)) _).mp hv
    refine ⟨fun k ↦ eV.equivFun (x k), ?_⟩
    have hu := congrArg eV.equivFun hx
    rw [map_sum, LinearEquiv.apply_symm_apply] at hu
    rw [← hu]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext a
    simpa [M, Module.Basis.equivFun_apply] using
      congrFun (LinearMap.toMatrix_mulVec_repr eV eV (f (eι k)) (x k)) a
  let φ_ℂ : Matrix (Fin m) (Fin m) ℝ →+* Matrix (Fin m) (Fin m) ℂ :=
    RingHom.mapMatrix Complex.ofRealHom
  let M_ℂ : Fin s → Matrix (Fin m) (Fin m) ℂ := fun k ↦ φ_ℂ (M k)
  have hcomm_ℂ : ∀ A ∈ Set.range M_ℂ, ∀ B ∈ Set.range M_ℂ, A * B = B * A := by
    rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
    change φ_ℂ (M k) * φ_ℂ (M l) = φ_ℂ (M l) * φ_ℂ (M k)
    rw [← map_mul φ_ℂ, ← map_mul φ_ℂ]
    congr 1; dsimp only [M]
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, hcomm]
  obtain ⟨T, hT, hT_tri⟩ :=
    exists_mem_unitaryGroup_forall_inv_mul_mul_isUpperTriangular hcomm_ℂ
  have hT_inv : T⁻¹ = star T := Matrix.inv_eq_left_inv (Unitary.star_mul_self_of_mem hT)
  have hT_mul_inv : T * T⁻¹ = 1 := hT_inv ▸ Matrix.mem_unitaryGroup_iff.mp hT
  have hT_inv_mul : T⁻¹ * T = 1 := hT_inv ▸ Unitary.star_mul_self_of_mem hT
  let R : Fin s → Matrix (Fin m) (Fin m) ℂ := fun k ↦ T⁻¹ * M_ℂ k * T
  have hR_tri : ∀ k, (R k).IsUpperTriangular := fun k ↦ hT_tri (M_ℂ k) ⟨k, rfl⟩
  have hR_comm : ∀ k l, R k * R l = R l * R k := fun k l ↦ by
    have hkl : M_ℂ k * M_ℂ l = M_ℂ l * M_ℂ k := hcomm_ℂ (M_ℂ k) ⟨k, rfl⟩ (M_ℂ l) ⟨l, rfl⟩
    calc R k * R l
        = T⁻¹ * M_ℂ k * (T * T⁻¹) * M_ℂ l * T := by simp only [R, Matrix.mul_assoc]
      _ = T⁻¹ * (M_ℂ l * M_ℂ k) * T := by
          simp only [hT_mul_inv, Matrix.mul_one, Matrix.mul_assoc, hkl]
      _ = T⁻¹ * M_ℂ l * (T * T⁻¹) * M_ℂ k * T := by
          simp only [hT_mul_inv, Matrix.mul_one, Matrix.mul_assoc]
      _ = R l * R k := by simp only [R, Matrix.mul_assoc]
  have hM_ℂ_span : (⨆ k, LinearMap.range (M_ℂ k).mulVecLin) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hreal_mem : ∀ u : Fin m → ℝ,
        (fun a ↦ (u a : ℂ)) ∈ (⨆ k, LinearMap.range (M_ℂ k).mulVecLin) := by
      intro u
      obtain ⟨y, hy⟩ := hM_span u
      rw [mem_iSup_range_iff_exists_sum]
      refine ⟨fun k b ↦ (y k b : ℂ), funext fun a ↦ ?_⟩
      simpa [M_ℂ, φ_ℂ, Matrix.mulVec, dotProduct] using
        congrArg (Complex.ofRealHom : ℝ →+* ℂ) (congrFun hy a)
    have hz_eq : z = (fun a ↦ ((z a).re : ℂ)) + Complex.I • (fun a ↦ ((z a).im : ℂ)) := by
      ext a; simp [mul_comm Complex.I, Complex.re_add_im]
    rw [hz_eq]
    exact Submodule.add_mem _ (hreal_mem fun a ↦ (z a).re)
      (Submodule.smul_mem _ Complex.I (hreal_mem fun a ↦ (z a).im))
  have hR_span : (⨆ k, LinearMap.range (R k).mulVecLin) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    obtain ⟨y, hy⟩ := (mem_iSup_range_iff_exists_sum _ (T *ᵥ w)).mp
      (hM_ℂ_span ▸ Submodule.mem_top)
    rw [mem_iSup_range_iff_exists_sum]
    refine ⟨fun k ↦ T⁻¹ *ᵥ y k, ?_⟩
    have hmul := congrArg (T⁻¹ *ᵥ ·) hy
    rw [Matrix.mulVec_mulVec, hT_inv_mul, Matrix.one_mulVec] at hmul
    rw [← hmul]
    change ∑ k, (R k).mulVecLin (T⁻¹ *ᵥ y k) = (Matrix.mulVecLin T⁻¹) (∑ k, (M_ℂ k).mulVecLin (y k))
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp [R, Matrix.mulVec_mulVec, Matrix.mul_assoc, hT_mul_inv]
  obtain ⟨ζ, hζ_unit⟩ :=
    exists_isUnit_sum_smul_of_commute_isUpperTriangular R hR_tri hR_comm hR_span
  have hdet_ℂ : (∑ k, ζ k • M_ℂ k).det ≠ 0 := by
    have hconj : (∑ k, ζ k • R k) = T⁻¹ * (∑ k, ζ k • M_ℂ k) * T := by
      simp only [R, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc]
    have hdetR : (∑ k, ζ k • R k).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hζ_unit)
    rw [hconj, Matrix.det_mul, Matrix.det_mul] at hdetR
    exact fun h0 ↦ hdetR (by rw [h0, mul_zero, zero_mul])
  let P_mat : Matrix (Fin m) (Fin m) (MvPolynomial (Fin s) ℝ) :=
    ∑ k : Fin s, (MvPolynomial.X k : MvPolynomial (Fin s) ℝ) • (M k).map MvPolynomial.C
  let P : MvPolynomial (Fin s) ℝ := P_mat.det
  have hP_ne_zero : P ≠ 0 := by
    intro hP0
    let ev_ζ : MvPolynomial (Fin s) ℝ →+* ℂ := MvPolynomial.eval₂Hom Complex.ofRealHom ζ
    have hev_zero : ev_ζ P = 0 := by rw [hP0, map_zero]
    have hev_mat : ev_ζ.mapMatrix P_mat = ∑ k, ζ k • M_ℂ k := by
      ext a b; simp [P_mat, ev_ζ, M_ℂ, φ_ℂ, Matrix.sum_apply]
    rw [show P = P_mat.det from rfl, RingHom.map_det, hev_mat] at hev_zero
    exact hdet_ℂ hev_zero
  have hex_real : ∃ β : Fin s → ℝ, MvPolynomial.eval β P ≠ 0 := by
    by_contra! hall
    exact hP_ne_zero (MvPolynomial.funext fun β ↦ by rw [hall β, map_zero])
  obtain ⟨β, hβ⟩ := hex_real
  have hdet_real : (∑ k, β k • M k).det ≠ 0 := by
    have hev_mat : (MvPolynomial.eval β).mapMatrix P_mat = ∑ k, β k • M k := by
      ext a b; simp [P_mat, Matrix.sum_apply]
    rwa [show P = P_mat.det from rfl, RingHom.map_det, hev_mat] at hβ
  refine ⟨fun i ↦ β (eι.symm i), ?_⟩
  rw [← Module.End.isUnit_iff]
  have hmat_sum : LinearMap.toMatrix eV eV (∑ i, β (eι.symm i) • f i) = ∑ k, β k • M k := by
    rw [map_sum]
    exact Fintype.sum_equiv eι.symm _ _ fun i ↦ by simp [M]
  have hM_unit : IsUnit (LinearMap.toMatrixAlgEquiv eV (∑ i, β (eι.symm i) • f i)) := by
    change IsUnit (LinearMap.toMatrix eV eV (∑ i, β (eι.symm i) • f i))
    rw [hmat_sum, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact hdet_real
  simpa only [AlgEquiv.symm_apply_apply] using hM_unit.map (LinearMap.toMatrixAlgEquiv eV).symm

/-! ### Odd-Degree Real Roots, Singular Pencils, and Planar Commuting Dimension Bounds -/

section RealPolynomialRoots

open Polynomial

/-- Every real polynomial `p : ℝ[X]` of odd natural degree admits a real root `t : ℝ`. -/
theorem exists_isRoot_of_odd_natDegree_real {p : ℝ[X]} (hp : Odd p.natDegree) :
    ∃ t : ℝ, p.IsRoot t := by
  suffices h : ∀ d : ℕ, ∀ q : ℝ[X], q.natDegree = d → Odd d → ∃ t : ℝ, q.IsRoot t from
    h p.natDegree p rfl hp
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro q hqd hodd
    have hd_pos : 0 < q.natDegree := hqd ▸ hodd.pos
    have hq_ne : q ≠ 0 := ne_zero_of_natDegree_gt hd_pos
    obtain ⟨f, hf_irr, r, hqr⟩ :=
      WfDvdMonoid.exists_irreducible_factor (not_isUnit_of_natDegree_pos q hd_pos) hq_ne
    have hf_ne : f ≠ 0 := hf_irr.ne_zero
    have hr_ne : r ≠ 0 := fun hr0 ↦ hq_ne (by rw [hqr, hr0, mul_zero])
    have hdeg_mul : q.natDegree = f.natDegree + r.natDegree := by
      rw [hqr, natDegree_mul hf_ne hr_ne]
    have hf_pos : 0 < f.natDegree := hf_irr.natDegree_pos
    have hf_le : f.natDegree ≤ 2 := hf_irr.natDegree_le_two
    rcases (by omega : f.natDegree = 1 ∨ f.natDegree = 2) with hf1 | hf2
    · have hc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf_ne
      let t₀ : ℝ := -f.coeff 0 / f.leadingCoeff
      have hf_eq : f = C f.leadingCoeff * X + C (f.coeff 0) :=
        eq_X_add_C_of_degree_eq_one ((degree_eq_iff_natDegree_eq_of_pos Nat.zero_lt_one).mpr hf1)
      refine ⟨t₀, ?_⟩
      rw [IsRoot.def, hqr, eval_mul, mul_eq_zero]
      refine Or.inl ?_
      rw [hf_eq]
      simp only [eval_add, eval_mul, eval_C, eval_X, t₀]
      field_simp [hc]; ring
    · have hr_lt : r.natDegree < d := by omega
      have hr_odd : Odd r.natDegree := by obtain ⟨k, hk⟩ := hodd; exact ⟨k - 1, by omega⟩
      obtain ⟨t, ht⟩ := ih r.natDegree hr_lt r rfl hr_odd
      exact ⟨t, by rw [IsRoot.def, hqr, eval_mul, ht.eq_zero, mul_zero]⟩

end RealPolynomialRoots

/-- On a finite-dimensional real vector space `V` of odd dimension, every subspace
`W ≤ Module.End ℝ V` with `2 ≤ Module.finrank ℝ W` contains a nonzero endomorphism that is not
bijective. -/
theorem exists_ne_zero_not_bijective_of_odd_finrank
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (hodd : Odd (Module.finrank ℝ V))
    (W : Submodule ℝ (Module.End ℝ V)) (hW : 2 ≤ Module.finrank ℝ W) :
    ∃ f ∈ W, f ≠ 0 ∧ ¬ Function.Bijective f := by
  let bW : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W := Module.finBasis ℝ W
  let i0 : Fin (Module.finrank ℝ W) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank ℝ W) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1]
  let f₁ : Module.End ℝ V := (bW i0).1
  let f₂ : Module.End ℝ V := (bW i1).1
  have hf₂_ne : f₂ ≠ 0 := fun h0 ↦ bW.ne_zero i1 (Subtype.ext h0)
  by_cases hf₂_bij : Function.Bijective f₂
  · let m := Module.finrank ℝ V
    let eV : Module.Basis (Fin m) ℝ V := Module.finBasis ℝ V
    let M₁ : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix eV eV f₁
    let M₂ : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix eV eV f₂
    have hM₂_det : IsUnit M₂.det := (Matrix.isUnit_iff_isUnit_det M₂).mp <|
      ((Module.End.isUnit_iff f₂).mpr hf₂_bij).map (LinearMap.toMatrixAlgEquiv eV)
    let N : Matrix (Fin m) (Fin m) ℝ := M₂⁻¹ * M₁
    have hN_odd : Odd N.charpoly.natDegree := by
      simpa [Matrix.charpoly_natDegree_eq_dim, m] using hodd
    obtain ⟨t, ht⟩ := exists_isRoot_of_odd_natDegree_real hN_odd
    have hdet_N : (Matrix.scalar (Fin m) t - N).det = 0 := by rwa [← Matrix.eval_charpoly]
    let f : Module.End ℝ V := f₁ - t • f₂
    have hf_ne : f ≠ 0 := fun hf0 ↦ by
      have hcoord := congrArg (fun x ↦ bW.repr x i0) (Subtype.ext hf0 : bW i0 - t • bW i1 = 0)
      simp [hi01.symm] at hcoord
    have hf_not_bij : ¬ Function.Bijective f := by
      rw [← Module.End.isUnit_iff]
      intro hf_unit
      have hM_det : (LinearMap.toMatrix eV eV f).det ≠ 0 :=
        isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
          (hf_unit.map (LinearMap.toMatrixAlgEquiv eV)))
      have hM_eq : LinearMap.toMatrix eV eV f = -(M₂ * (Matrix.scalar (Fin m) t - N)) := by
        have hmul : M₂ * (Matrix.scalar (Fin m) t - N) = t • M₂ - M₁ := by
          rw [Matrix.mul_sub, show M₂ * Matrix.scalar (Fin m) t = t • M₂ by ext; simp [mul_comm],
            show M₂ * N = M₁ by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv M₂ hM₂_det,
              Matrix.one_mul]]
        calc LinearMap.toMatrix eV eV f
            = M₁ - t • M₂ := by simp [f, M₁, M₂]
          _ = -(t • M₂ - M₁) := (neg_sub _ _).symm
          _ = -(M₂ * (Matrix.scalar (Fin m) t - N)) := by rw [hmul]
      exact hM_det (by rw [hM_eq, Matrix.det_neg, Matrix.det_mul, hdet_N, mul_zero, mul_zero])
    exact ⟨f, W.sub_mem (bW i0).2 (W.smul_mem t (bW i1).2), hf_ne, hf_not_bij⟩
  · exact ⟨f₂, (bW i1).2, hf₂_ne, hf₂_bij⟩

private lemma mul_sub_smul_comm_of_commute {K : Type*} [Field K] {n : Type*} [Fintype n]
    [DecidableEq n] {A B : Matrix n n K} (hcomm : A * B = B * A) (c₀ c₁ : K) :
    A * (B - (c₀ • 1 + c₁ • A)) = (B - (c₀ • 1 + c₁ • A)) * A := by
  rw [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    mul_smul_comm, smul_mul_assoc, hcomm]

/-- Over any field `K`, if a `2 × 2` matrix `A` is non-scalar (`A ∉ Submodule.span K {1}`) and
commutes with `B`, then `B` lies in the `K`-linear span of `{1, A}`. -/
theorem mem_span_one_pair_of_commute_fin_two {K : Type*} [Field K]
    {A B : Matrix (Fin 2) (Fin 2) K}
    (hnonscalar : A ∉ Submodule.span K ({1} : Set (Matrix (Fin 2) (Fin 2) K)))
    (hcomm : A * B = B * A) :
    B ∈ Submodule.span K ({1, A} : Set (Matrix (Fin 2) (Fin 2) K)) := by
  suffices hex : ∃ c₀ c₁ : K, B = c₀ • 1 + c₁ • A by
    obtain ⟨c₀, c₁, rfl⟩ := hex
    exact Submodule.add_mem _
      (Submodule.smul_mem _ c₀ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ c₁ (Submodule.subset_span (by simp)))
  by_cases h01 : A 0 1 ≠ 0
  · let c₁ : K := B 0 1 * (A 0 1)⁻¹
    let c₀ : K := B 0 0 - c₁ * A 0 0
    refine ⟨c₀, c₁, ?_⟩
    let D : Matrix (Fin 2) (Fin 2) K := B - (c₀ • 1 + c₁ • A)
    suffices hD : D = 0 from sub_eq_zero.mp hD
    have hAD : A * D = D * A := mul_sub_smul_comm_of_commute hcomm c₀ c₁
    have hD00 : D 0 0 = 0 := by simp [D, c₀]
    have hD01 : D 0 1 = 0 := by simp [D, c₁, inv_mul_cancel_right₀ h01]
    have hD10 : D 1 0 = 0 := (mul_eq_zero.mp (by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hD00, hD01] using
        congrFun (congrFun hAD 0) 0)).resolve_left h01
    have hD11 : D 1 1 = 0 := (mul_eq_zero.mp (by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hD00, hD01] using
        congrFun (congrFun hAD 0) 1)).resolve_left h01
    ext i j; fin_cases i <;> fin_cases j <;> simp [hD00, hD01, hD10, hD11]
  push Not at h01
  by_cases h10 : A 1 0 ≠ 0
  · let c₁ : K := B 1 0 * (A 1 0)⁻¹
    let c₀ : K := B 1 1 - c₁ * A 1 1
    refine ⟨c₀, c₁, ?_⟩
    let D : Matrix (Fin 2) (Fin 2) K := B - (c₀ • 1 + c₁ • A)
    suffices hD : D = 0 from sub_eq_zero.mp hD
    have hAD : A * D = D * A := mul_sub_smul_comm_of_commute hcomm c₀ c₁
    have hD10 : D 1 0 = 0 := by simp [D, c₁, inv_mul_cancel_right₀ h10]
    have hD11 : D 1 1 = 0 := by simp [D, c₀]
    have hD00 : D 0 0 = 0 := (mul_eq_zero.mp (by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hD10, hD11] using
        congrFun (congrFun hAD 1) 0)).resolve_left h10
    have hD01 : D 0 1 = 0 := (mul_eq_zero.mp (by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hD10, hD11] using
        congrFun (congrFun hAD 1) 1)).resolve_left h10
    ext i j; fin_cases i <;> fin_cases j <;> simp [hD00, hD01, hD10, hD11]
  push Not at h10
  have hdiff : A 1 1 - A 0 0 ≠ 0 := by
    intro h0
    have h11 : A 1 1 = A 0 0 := sub_eq_zero.mp h0
    apply hnonscalar
    rw [show A = A 0 0 • (1 : Matrix (Fin 2) (Fin 2) K) by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, h11]]
    exact Submodule.smul_mem _ (A 0 0) (Submodule.subset_span (Set.mem_singleton 1))
  let c₁ : K := (B 1 1 - B 0 0) * (A 1 1 - A 0 0)⁻¹
  let c₀ : K := B 0 0 - c₁ * A 0 0
  refine ⟨c₀, c₁, ?_⟩
  let D : Matrix (Fin 2) (Fin 2) K := B - (c₀ • 1 + c₁ • A)
  suffices hD : D = 0 from sub_eq_zero.mp hD
  have hAD : A * D = D * A := mul_sub_smul_comm_of_commute hcomm c₀ c₁
  have hD00 : D 0 0 = 0 := by simp [D, c₀]
  have hD11 : D 1 1 = 0 := by
    change B 1 1 - (c₀ * (1 : Matrix (Fin 2) (Fin 2) K) 1 1 + c₁ * A 1 1) = 0
    rw [one_apply_eq, mul_one]
    have hcalc : B 1 1 - (c₀ + c₁ * A 1 1) = (B 1 1 - B 0 0) - c₁ * (A 1 1 - A 0 0) := by
      simp only [c₀]; ring
    rw [hcalc]
    simp [c₁, inv_mul_cancel_right₀ hdiff]
  have hD01 : D 0 1 = 0 := by
    have h := congrFun (congrFun hAD 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h01, hD00, hD11, mul_zero, zero_add,
      add_zero] at h
    exact (mul_eq_zero.mp (by linear_combination -h : (A 1 1 - A 0 0) * D 0 1 = 0)).resolve_left
      hdiff
  have hD10 : D 1 0 = 0 := by
    have h := congrFun (congrFun hAD 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h10, hD00, hD11, mul_zero, zero_add,
      add_zero] at h
    exact (mul_eq_zero.mp (by linear_combination h : (A 1 1 - A 0 0) * D 1 0 = 0)).resolve_left
      hdiff
  ext i j; fin_cases i <;> fin_cases j <;> simp [hD00, hD01, hD10, hD11]

/-- Over any field `K`, any subspace `W` of pairwise commuting `2 × 2` matrices has dimension at
most `2`. -/
theorem finrank_le_two_of_commute_fin_two
    {K : Type*} [Field K] (W : Submodule K (Matrix (Fin 2) (Fin 2) K))
    (hcomm : ∀ A ∈ W, ∀ B ∈ W, A * B = B * A) :
    Module.finrank K W ≤ 2 := by
  classical
  by_cases hle : W ≤ Submodule.span K ({1} : Set (Matrix (Fin 2) (Fin 2) K))
  · exact (Submodule.finrank_mono hle).trans
      ((finrank_span_le_card ({1} : Set (Matrix (Fin 2) (Fin 2) K))).trans (by simp))
  · obtain ⟨A, hAW, hAnon⟩ := Set.not_subset.mp hle
    have hle₂ : W ≤ Submodule.span K ({1, A} : Set (Matrix (Fin 2) (Fin 2) K)) :=
      fun B hBW ↦ mem_span_one_pair_of_commute_fin_two hAnon (hcomm A hAW B hBW)
    exact (Submodule.finrank_mono hle₂).trans
      ((finrank_span_le_card ({1, A} : Set (Matrix (Fin 2) (Fin 2) K))).trans
        (by simpa using Finset.card_insert_le (1 : Matrix (Fin 2) (Fin 2) K) {A}))

/-- Over any field `K`, any subspace `W ≤ Module.End K V` of pairwise commuting endomorphisms on a
`2`-dimensional `K`-vector space `V` (`Module.finrank K V = 2`) satisfies
`Module.finrank K W ≤ 2`. -/
theorem finrank_le_two_of_commute_of_finrank_eq_two
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hV : Module.finrank K V = 2) (W : Submodule K (Module.End K V))
    (hcomm : ∀ f ∈ W, ∀ g ∈ W, f ∘ₗ g = g ∘ₗ f) :
    Module.finrank K W ≤ 2 := by
  let e : Module.Basis (Fin 2) K V := Module.finBasisOfFinrankEq K V hV
  let φ : Module.End K V ≃ₐ[K] Matrix (Fin 2) (Fin 2) K := LinearMap.toMatrixAlgEquiv e
  let W_mat : Submodule K (Matrix (Fin 2) (Fin 2) K) := W.map φ.toLinearMap
  have hcomm_mat : ∀ A ∈ W_mat, ∀ B ∈ W_mat, A * B = B * A := by
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
    change φ f * φ g = φ g * φ f
    rw [← map_mul, ← map_mul]
    exact congrArg φ (hcomm f hf g hg)
  rw [(LinearEquiv.finrank_map_eq φ.toLinearEquiv W).symm]
  exact finrank_le_two_of_commute_fin_two W_mat hcomm_mat

end Papers.arxiv_2108_08159
