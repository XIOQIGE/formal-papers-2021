module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "The
   Harmless Set Problem", arXiv:2111.06267, https://arxiv.org/abs/2111.06267. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-Subdeterminant ILP Proximity and LP Vertex Attainment

This module proves the two purely algebraic theorems needed to solve the `{-1, 0, 1}`-coefficient
integer linear programs arising in Sections 2 and 3 of Gaikwad and Maity (*The Harmless Set
Problem*, `arXiv:2111.06267`) unconditionally in fixed-parameter tractable time under standard
Lean axioms:

1. **LP Vertex Attainment (`lp_exists_bfs_optimal`)**: Every nonempty bounded rational polyhedron
   `{x : Fin p → ℚ | A *ᵥ x ≤ b}` attains the maximum of any linear objective `c ⬝ᵥ x` at a basic
   feasible solution `x_σ` given by Cramer's rule on an invertible `p × p` row subsystem `A_σ`.
2. **Cook–Gerards–Schrijver–Tardos Proximity (`cgst_proximity`)**: If `A` has integer entries in
   `{-1, 0, 1}`, `x*` is LP-optimal, and `z : Fin p → ℤ` is ILP-feasible, then there exists an
   ILP-feasible `z* : Fin p → ℤ` with `c ⬝ᵥ z ≤ c ⬝ᵥ z*` and `|z* j - x* j| ≤ p * p!` for all `j`.

All results are proved purely over `ℚ` and `ℤ` using finite-dimensional linear algebra and
Cramer's rule, with zero topological or external axioms.
-/

public section

namespace Papers.arxiv_2111_06267

open Matrix BigOperators

section SubdeterminantBounds

/-- Determinant commutes with `Int.castRingHom ℚ`. -/
private lemma det_map_intCast {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (M.map (Int.castRingHom ℚ)).det = (M.det : ℚ) :=
  (RingHom.map_det (Int.castRingHom ℚ) M).symm

/-- Range of `M.mulVecLin` equals the span of the columns of `M`. -/
private lemma range_mulVecLin_eq_span_cols {α β : Type*} [Fintype β]
    (M : Matrix α β ℚ) :
    LinearMap.range M.mulVecLin = Submodule.span ℚ (Set.range fun j : β => Mᵀ j) := by
  classical
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    have h : M.mulVecLin x = ∑ j : β, x j • Mᵀ j := by
      ext i; simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [h]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro hy
    induction hy using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j, rfl⟩ := hv
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      simp [mulVec, dotProduct, Pi.single_apply]
    | zero => exact ⟨0, map_zero _⟩
    | add u v _ _ hu hv =>
      obtain ⟨x, rfl⟩ := hu; obtain ⟨z, rfl⟩ := hv; exact ⟨x + z, map_add _ _ _⟩
    | smul a u _ hu => obtain ⟨x, rfl⟩ := hu; exact ⟨a • x, map_smul _ _ _⟩

/-- Submodule of vectors orthogonal to `v : Fin p → ℚ`. -/
private def orthSub {p : ℕ} (v : Fin p → ℚ) : Submodule ℚ (Fin p → ℚ) where
  carrier := {w | ∑ j : Fin p, w j * v j = 0}
  add_mem' {a b} ha hb := by
    change ∑ j : Fin p, (a j + b j) * v j = 0
    simp only [add_mul, Finset.sum_add_distrib]
    rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' r a ha := by
    change ∑ j : Fin p, (r * a j) * v j = 0
    have : ∑ j : Fin p, (r * a j) * v j = r * ∑ j : Fin p, a j * v j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [this, ha, mul_zero]

/-- Linearly independent rows of a square rational matrix imply nonzero determinant. -/
private lemma det_ne_zero_of_linearIndependent_rows {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (hli : LinearIndependent ℚ (fun i : Fin n => M i)) : M.det ≠ 0 := by
  obtain ⟨u, hu⟩ := Matrix.linearIndependent_row_iff_isUnit.mp hli
  have hmul : M * (u⁻¹ : (Matrix (Fin n) (Fin n) ℚ)ˣ) = 1 := by rw [← hu, Units.mul_inv]
  have hdet : M.det * ((u⁻¹ : (Matrix (Fin n) (Fin n) ℚ)ˣ) : Matrix (Fin n) (Fin n) ℚ).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact left_ne_zero_of_mul_eq_one hdet

/-- Extract `k` linearly independent vectors indexed by `σ : Fin k → Fin m` from a finite set
`S : Finset (Fin m)` whose image under `row` spans a `k`-dimensional subspace of `Fin p → ℚ`. -/
private lemma exists_fin_basis_of_span_finset {m p k : ℕ} (S : Finset (Fin m))
    (row : Fin m → Fin p → ℚ)
    (hfr : Module.finrank ℚ (Submodule.span ℚ (row '' (S : Set (Fin m)))) = k) :
    ∃ σ : Fin k → Fin m, (∀ r, σ r ∈ S) ∧ LinearIndependent ℚ (fun r => row (σ r)) := by
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ := exists_linearIndependent ℚ (row '' (S : Set (Fin m)))
  have hI_fin : I.Finite := ((Finset.finite_toSet S).image row).subset hI_sub
  let _ : Fintype I := hI_fin.fintype
  have hI_card : Fintype.card I = k := by
    have h1 := finrank_span_eq_card hI_li
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hI_span, hfr] at h1
    exact h1.symm
  choose idx hidx_mem hidx_eq using fun u : I => hI_sub u.2
  let e : Fin k ≃ I := (Fintype.equivFinOfCardEq hI_card).symm
  refine ⟨fun r => idx (e r), fun r => hidx_mem (e r), ?_⟩
  have hcomp := hI_li.comp e e.injective
  convert hcomp using 1
  ext r j
  exact congrFun (hidx_eq (e r)) j

/-- Every `p × p` integer matrix with entries in `{-1, 0, 1}` has determinant bounded in absolute
value by `p!`. -/
theorem abs_det_le_factorial {p : ℕ} (B : Matrix (Fin p) (Fin p) ℤ)
    (hB : ∀ i j, |B i j| ≤ 1) : |B.det| ≤ (p.factorial : ℤ) := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin p), Equiv.Perm.sign σ • ∏ i : Fin p, B (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin p), |Equiv.Perm.sign σ • ∏ i : Fin p, B (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin p), (1 : ℤ) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hprod : ∀ s : Finset (Fin p), |∏ i ∈ s, B (σ i) i| ≤ 1 := by
          intro s
          induction s using Finset.induction with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, abs_mul]
            exact (mul_le_mul (hB (σ a) a) ih (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
        · simp [h, hprod Finset.univ]
        · simp [h, hprod Finset.univ]
    _ = (p.factorial : ℤ) := by
        simp [Fintype.card_perm]

/-- Cofactor vector of a `(p - 1) × p` integer matrix: entry `j` is `(-1)^j` times the
determinant of the `(p - 1) × (p - 1)` submatrix obtained by deleting column `j`. -/
def cofactorVec {n : ℕ} (M : Matrix (Fin n) (Fin (n + 1)) ℤ) : Fin (n + 1) → ℤ :=
  fun j => (-1 : ℤ) ^ j.val * (M.submatrix id j.succAbove).det

/-- The cofactor vector is orthogonal to every row of `M`. -/
theorem mulVec_cofactorVec {n : ℕ} (M : Matrix (Fin n) (Fin (n + 1)) ℤ) :
    M *ᵥ cofactorVec M = 0 := by
  ext i
  simp only [mulVec, dotProduct, Pi.zero_apply, cofactorVec]
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Matrix.of fun r c => Fin.cases (M i c) (fun r' => M r' c) r
  have hdet0 : N.det = 0 := by
    refine Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm ?_
    ext c; simp [N]
  have hexp := Matrix.det_succ_row_zero N
  rw [hdet0] at hexp
  have hsub : ∀ j : Fin (n + 1),
      N.submatrix Fin.succ j.succAbove = M.submatrix id j.succAbove := by
    intro j; ext r c; simp [N]
  have hrow0 : ∀ j : Fin (n + 1), N 0 j = M i j := fun _ => rfl
  simp only [hsub, hrow0] at hexp
  calc ∑ j : Fin (n + 1), M i j * ((-1 : ℤ) ^ j.val * (M.submatrix id j.succAbove).det)
      = ∑ j : Fin (n + 1), (-1 : ℤ) ^ j.val * M i j * (M.submatrix id j.succAbove).det :=
        Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := hexp.symm

/-- Every coordinate of `cofactorVec M` is bounded in absolute value by `n!` when `M` has entries
in `{-1, 0, 1}`. -/
theorem abs_cofactorVec_le {n : ℕ} (M : Matrix (Fin n) (Fin (n + 1)) ℤ)
    (hM : ∀ i j, |M i j| ≤ 1) (j : Fin (n + 1)) :
    |cofactorVec M j| ≤ (n.factorial : ℤ) := by
  unfold cofactorVec
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact abs_det_le_factorial (M.submatrix id j.succAbove) (fun r c => hM r (j.succAbove c))

/-- If the rows of `M : Matrix (Fin n) (Fin (n + 1)) ℤ` are linearly independent over `ℚ`, then
`cofactorVec M ≠ 0`. -/
theorem cofactorVec_ne_zero_of_linearIndependent {n : ℕ}
    (M : Matrix (Fin n) (Fin (n + 1)) ℤ)
    (hli : LinearIndependent ℚ (fun i : Fin n => (fun j : Fin (n + 1) => (M i j : ℚ)))) :
    cofactorVec M ≠ 0 := by
  intro hzero
  let Mq : Matrix (Fin n) (Fin (n + 1)) ℚ := M.map (Int.castRingHom ℚ)
  have hcol_det : ∀ j : Fin (n + 1), (Mq.submatrix id j.succAbove).det = 0 := by
    intro j
    have hj : cofactorVec M j = 0 := congrFun hzero j
    unfold cofactorVec at hj
    have hdetZ : (M.submatrix id j.succAbove).det = 0 := by
      rcases mul_eq_zero.mp hj with h1 | h2
      · exfalso; exact pow_ne_zero j.val (by norm_num) h1
      · exact h2
    have hmap : Mq.submatrix id j.succAbove =
        (M.submatrix id j.succAbove).map (Int.castRingHom ℚ) := by ext r c; rfl
    rw [hmap, det_map_intCast, hdetZ, Int.cast_zero]
  have hrow_rank : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun i => Mq i))) = n := by
    have hli' : LinearIndependent ℚ (fun i : Fin n => Mq i) := hli
    rw [finrank_span_eq_card hli', Fintype.card_fin]
  have hrank : Mq.rank = n := by
    rw [← Matrix.rank_transpose, Matrix.rank, range_mulVecLin_eq_span_cols]
    exact hrow_rank
  have hcol_fr :
      Module.finrank ℚ (Submodule.span ℚ ((fun c : Fin (n + 1) => Mqᵀ c) ''
        ((Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))))) = n := by
    rw [Finset.coe_univ, Set.image_univ, ← range_mulVecLin_eq_span_cols]
    exact hrank
  obtain ⟨σ, _, hσ_li⟩ :=
    exists_fin_basis_of_span_finset (Finset.univ : Finset (Fin (n + 1))) (fun c => Mqᵀ c) hcol_fr
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    by_contra hne
    have hdep := hσ_li.injective
    exact hne (hdep (by dsimp only; rw [hab]))
  let s : Finset (Fin (n + 1)) := Finset.univ.image σ
  have hs_card : s.card = n := by
    rw [Finset.card_image_of_injective _ hσ_inj, Finset.card_univ, Fintype.card_fin]
  have hcompl_card : sᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hs_card]; omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcompl_card
  have hs_eq : s = Finset.univ.erase j := by
    ext x
    have hx : x ∈ sᶜ ↔ x = j := by rw [hj, Finset.mem_singleton]
    simp only [Finset.mem_compl, Finset.mem_univ, Finset.mem_erase, and_true] at hx ⊢
    tauto
  have hmem_range : ∀ k : Fin n, ∃ r : Fin n, σ r = j.succAbove k := by
    intro k
    have hk : j.succAbove k ∈ s := by
      rw [hs_eq]; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne j k, Finset.mem_univ _⟩
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hk
    exact ⟨r, hr⟩
  choose g hg using hmem_range
  have hg_inj : Function.Injective g := fun a b hab =>
    Fin.succAbove_right_injective (by rw [← hg a, ← hg b, hab])
  have hcol_li : LinearIndependent ℚ (fun k : Fin n => Mqᵀ (j.succAbove k)) := by
    have hcomp := hσ_li.comp g hg_inj
    convert hcomp using 1
    ext k r; dsimp only [Function.comp_apply]; rw [hg k]
  have hdet_ne : (Mq.submatrix id j.succAbove).det ≠ 0 := by
    rw [← Matrix.det_transpose]
    have htr : (Mq.submatrix id j.succAbove)ᵀ = Matrix.of (fun k r => Mqᵀ (j.succAbove k) r) := by
      ext k r; rfl
    rw [htr]
    exact det_ne_zero_of_linearIndependent_rows _ hcol_li
  exact hdet_ne (hcol_det j)

end SubdeterminantBounds

/-! ### Part 1: Rational LP Vertex Attainment (Basic Feasible Solutions) -/

section LPVertex

/-- Rational feasibility of `x : Fin p → ℚ` for `A *ᵥ x ≤ b`. -/
@[expose] def IsLPFeasible {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℤ) (b : Fin m → ℤ)
    (x : Fin p → ℚ) : Prop :=
  ∀ i : Fin m, ∑ j : Fin p, (A i j : ℚ) * x j ≤ (b i : ℚ)

/-- A basic feasible solution specified by a `p`-tuple of constraint indices `σ : Fin p → Fin m`. -/
@[expose] def IsBFS {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℤ) (b : Fin m → ℤ) (x : Fin p → ℚ) :
    Prop :=
  IsLPFeasible A b x ∧
    ∃ σ : Fin p → Fin m, (A.submatrix σ id).det ≠ 0 ∧
      ∀ k : Fin p, ∑ j : Fin p, (A (σ k) j : ℚ) * x j = (b (σ k) : ℚ)

/-- Cramer's formula recovers the unique solution of an invertible `p × p` integer system. -/
theorem bfs_eq_cramer {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℤ) (b : Fin m → ℤ)
    (σ : Fin p → Fin m) (hdet : (A.submatrix σ id).det ≠ 0) (x : Fin p → ℚ)
    (hx : ∀ k : Fin p, ∑ j : Fin p, (A (σ k) j : ℚ) * x j = (b (σ k) : ℚ)) :
    ∀ j : Fin p, x j =
      (((A.submatrix σ id).updateCol j (b ∘ σ)).det : ℚ) / ((A.submatrix σ id).det : ℚ) := by
  let B : Matrix (Fin p) (Fin p) ℤ := A.submatrix σ id
  let Bq : Matrix (Fin p) (Fin p) ℚ := B.map (Int.castRingHom ℚ)
  let bq : Fin p → ℚ := fun k => (b (σ k) : ℚ)
  have hBq_det : Bq.det ≠ 0 := by
    rw [det_map_intCast]
    exact Int.cast_ne_zero.mpr hdet
  have hmul : Bq *ᵥ x = bq := by
    ext k; simpa [Bq, bq, B, mulVec, dotProduct] using hx k
  have hcramer : Bq *ᵥ (Bq.det⁻¹ • Bq.cramer bq) = bq := by
    rw [mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hBq_det, one_smul]
  have hunit : IsUnit Bq.det := isUnit_iff_ne_zero.mpr hBq_det
  have huniq : x = Bq.det⁻¹ • Bq.cramer bq := by
    have hinv := congrArg (Bq⁻¹ *ᵥ ·) (hmul.trans hcramer.symm)
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using hinv
  intro j
  rw [huniq, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, Matrix.cramer_apply]
  have h1 : Bq.updateCol j bq = (B.updateCol j (b ∘ σ)).map (Int.castRingHom ℚ) := by
    ext r c
    by_cases hcj : c = j
    · subst hcj; simp [Bq, bq]
    · simp [Bq, Matrix.updateCol_ne hcj]
  rw [h1, det_map_intCast, det_map_intCast]

/-- Active constraints of `x` in `A *ᵥ x ≤ b`. -/
private def activeSet {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℤ) (b : Fin m → ℤ)
    (x : Fin p → ℚ) : Finset (Fin m) :=
  Finset.univ.filter fun i => ∑ j : Fin p, (A i j : ℚ) * x j = (b i : ℚ)

/-- Subspace spanned by the rows of `A` active at `x`. -/
private def activeSpan {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℤ) (b : Fin m → ℤ)
    (x : Fin p → ℚ) : Submodule ℚ (Fin p → ℚ) :=
  Submodule.span ℚ
    ((fun i : Fin m => (fun j : Fin p => (A i j : ℚ))) '' (activeSet A b x : Set (Fin m)))

/-- If `x` is feasible for a bounded polyhedron `A *ᵥ x ≤ b` (meaning every nonzero direction
violates at least one constraint), then some basic feasible solution `v` has `c ⬝ᵥ x ≤ c ⬝ᵥ v`. -/
theorem exists_bfs_ge_objective {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℤ) (b : Fin m → ℤ)
    (c : Fin p → ℤ)
    (hbdd : ∀ d : Fin p → ℚ, d ≠ 0 → ∃ i : Fin m, 0 < ∑ j : Fin p, (A i j : ℚ) * d j)
    {x : Fin p → ℚ} (hx : IsLPFeasible A b x) :
    ∃ v : Fin p → ℚ, IsBFS A b v ∧
      ∑ j : Fin p, (c j : ℚ) * x j ≤ ∑ j : Fin p, (c j : ℚ) * v j := by
  suffices h : ∀ k : ℕ, ∀ x : Fin p → ℚ, IsLPFeasible A b x →
      p - Module.finrank ℚ (activeSpan A b x) ≤ k →
      ∃ v : Fin p → ℚ, IsBFS A b v ∧
        ∑ j : Fin p, (c j : ℚ) * x j ≤ ∑ j : Fin p, (c j : ℚ) * v j from
    h p x hx (Nat.sub_le _ _)
  intro k
  induction k with
  | zero =>
    intro x hx hrank0
    have hle : Module.finrank ℚ (activeSpan A b x) ≤ p := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (activeSpan A b x)
    have hfr : Module.finrank ℚ (activeSpan A b x) = p := by omega
    obtain ⟨σ, hσ_mem, hli_σ⟩ := exists_fin_basis_of_span_finset
      (activeSet A b x) (fun i j => (A i j : ℚ)) hfr
    refine ⟨x, ⟨hx, σ, ?_, fun r => (Finset.mem_filter.mp (hσ_mem r)).2⟩, le_rfl⟩
    have hdetq : ((A.submatrix σ id).map (Int.castRingHom ℚ)).det ≠ 0 :=
      det_ne_zero_of_linearIndependent_rows _ hli_σ
    intro hdet0
    rw [det_map_intCast, hdet0, Int.cast_zero] at hdetq
    exact hdetq rfl
  | succ k ih =>
    intro x hx hrank
    by_cases hfull : Module.finrank ℚ (activeSpan A b x) = p
    · exact ih x hx (by omega)
    have hlt : Module.finrank ℚ (activeSpan A b x) < p := by
      have hle : Module.finrank ℚ (activeSpan A b x) ≤ p := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le (activeSpan A b x)
      omega
    let Mf : Matrix (activeSet A b x) (Fin p) ℚ := Matrix.of fun i j => (A i.val j : ℚ)
    have hker_pos : 0 < Module.finrank ℚ (LinearMap.ker Mf.mulVecLin) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker Mf.mulVecLin
      rw [Module.finrank_fin_fun] at hrn
      have hrf : Module.finrank ℚ (LinearMap.range Mf.mulVecLin) ≤
          Module.finrank ℚ (activeSpan A b x) := by
        rw [← Matrix.rank, ← Matrix.rank_transpose, Matrix.rank, range_mulVecLin_eq_span_cols]
        refine Submodule.finrank_mono ?_
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i.val, i.2, rfl⟩
      omega
    obtain ⟨⟨d₀, hd₀_ker⟩, hd₀_ne⟩ :=
      (Module.finrank_pos_iff_exists_ne_zero (R := ℚ) (M := LinearMap.ker Mf.mulVecLin)).mp hker_pos
    have hd₀_nz : d₀ ≠ 0 := fun h => hd₀_ne (Subtype.ext h)
    have hd₀_orth : ∀ i ∈ activeSet A b x, ∑ j : Fin p, (A i j : ℚ) * d₀ j = 0 := by
      intro i hi
      simpa [Mf, mulVec, dotProduct] using congrFun (LinearMap.mem_ker.mp hd₀_ker) ⟨i, hi⟩
    let d : Fin p → ℚ := if 0 ≤ ∑ j : Fin p, (c j : ℚ) * d₀ j then d₀ else -d₀
    have hd_nz : d ≠ 0 := by
      dsimp only [d]; split_ifs
      · exact hd₀_nz
      · exact neg_ne_zero.mpr hd₀_nz
    have hd_obj : 0 ≤ ∑ j : Fin p, (c j : ℚ) * d j := by
      dsimp only [d]; split_ifs with hpos
      · exact hpos
      · have : ∑ j : Fin p, (c j : ℚ) * (-d₀) j = -(∑ j : Fin p, (c j : ℚ) * d₀ j) := by
          simp [mul_neg, Finset.sum_neg_distrib]
        rw [this]; linarith
    have hd_orth : ∀ i ∈ activeSet A b x, ∑ j : Fin p, (A i j : ℚ) * d j = 0 := by
      intro i hi
      dsimp only [d]; split_ifs
      · exact hd₀_orth i hi
      · simp [mul_neg, Finset.sum_neg_distrib, hd₀_orth i hi]
    let posSet : Finset (Fin m) :=
      Finset.univ.filter fun i => 0 < ∑ j : Fin p, (A i j : ℚ) * d j
    have hpos_ne : posSet.Nonempty := by
      obtain ⟨i₀, hi₀⟩ := hbdd d hd_nz
      exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    let ratio : Fin m → ℚ := fun i =>
      ((b i : ℚ) - ∑ j : Fin p, (A i j : ℚ) * x j) / (∑ j : Fin p, (A i j : ℚ) * d j)
    obtain ⟨iStar, hiStar_mem, hiStar_min⟩ := Finset.exists_min_image posSet ratio hpos_ne
    have hiStar_pos : 0 < ∑ j : Fin p, (A iStar j : ℚ) * d j :=
      (Finset.mem_filter.mp hiStar_mem).2
    have hiStar_not_act : iStar ∉ activeSet A b x := fun hmem => by linarith [hd_orth iStar hmem]
    have hiStar_slack : 0 < (b iStar : ℚ) - ∑ j : Fin p, (A iStar j : ℚ) * x j := by
      have hne : ∑ j : Fin p, (A iStar j : ℚ) * x j ≠ (b iStar : ℚ) := fun heq =>
        hiStar_not_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
      have hlt_i := lt_of_le_of_ne (hx iStar) hne
      linarith
    let tStar : ℚ := ratio iStar
    have htStar_pos : 0 < tStar := div_pos hiStar_slack hiStar_pos
    let x' : Fin p → ℚ := fun j => x j + tStar * d j
    have hlin_row : ∀ i, ∑ j : Fin p, (A i j : ℚ) * x' j =
        (∑ j : Fin p, (A i j : ℚ) * x j) + tStar * (∑ j : Fin p, (A i j : ℚ) * d j) := by
      intro i
      simp only [x', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    have hx' : IsLPFeasible A b x' := by
      intro i; rw [hlin_row i]
      by_cases hdi : 0 < ∑ j : Fin p, (A i j : ℚ) * d j
      · have hmin : tStar ≤ ratio i := hiStar_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi⟩)
        have hmul := (le_div_iff₀ hdi).mp hmin
        linarith
      · have hmul : tStar * (∑ j : Fin p, (A i j : ℚ) * d j) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt htStar_pos) (le_of_not_gt hdi)
        linarith [hx i]
    have hobj' : ∑ j : Fin p, (c j : ℚ) * x j ≤ ∑ j : Fin p, (c j : ℚ) * x' j := by
      have hlin : ∑ j : Fin p, (c j : ℚ) * x' j =
          (∑ j : Fin p, (c j : ℚ) * x j) + tStar * (∑ j : Fin p, (c j : ℚ) * d j) := by
        simp only [x', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hlin]
      linarith [mul_nonneg (le_of_lt htStar_pos) hd_obj]
    have hsub_act : activeSet A b x ⊆ activeSet A b x' := by
      intro i hi
      rw [activeSet, Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hlin_row i, hi.2, hd_orth i (Finset.mem_filter.mpr hi), mul_zero, add_zero]
    have hiStar_act' : iStar ∈ activeSet A b x' := by
      rw [activeSet, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hlin_row iStar]
      dsimp only [tStar, ratio]
      rw [div_mul_cancel₀ _ (ne_of_gt hiStar_pos)]
      ring
    have hspan_le : activeSpan A b x ≤ activeSpan A b x' :=
      Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hsub_act))
    have hnot_mem : (fun j : Fin p => (A iStar j : ℚ)) ∉ activeSpan A b x := by
      intro hmem
      have hle_orth : activeSpan A b x ≤ orthSub d := by
        rw [activeSpan, Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        exact hd_orth i hi
      have h0 : ∑ j : Fin p, (A iStar j : ℚ) * d j = 0 := hle_orth hmem
      linarith
    have hspan_lt : activeSpan A b x < activeSpan A b x' := by
      refine lt_of_le_of_ne hspan_le fun heq => hnot_mem ?_
      rw [heq]; exact Submodule.subset_span ⟨iStar, hiStar_act', rfl⟩
    have hfr_lt : Module.finrank ℚ (activeSpan A b x) < Module.finrank ℚ (activeSpan A b x') :=
      Submodule.finrank_lt_finrank_of_lt hspan_lt
    obtain ⟨v, hv_bfs, hv_obj⟩ := ih x' hx' (by omega)
    exact ⟨v, hv_bfs, hobj'.trans hv_obj⟩

/-- Existence of a globally LP-optimal basic feasible solution on any nonempty bounded rational
polyhedron `A *ᵥ x ≤ b`. -/
theorem lp_exists_bfs_optimal {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℤ) (b : Fin m → ℤ)
    (c : Fin p → ℤ)
    (hbdd : ∀ d : Fin p → ℚ, d ≠ 0 → ∃ i : Fin m, 0 < ∑ j : Fin p, (A i j : ℚ) * d j)
    (hne : ∃ x : Fin p → ℚ, IsLPFeasible A b x) :
    ∃ xStar : Fin p → ℚ, IsBFS A b xStar ∧
      ∀ x : Fin p → ℚ, IsLPFeasible A b x →
        ∑ j : Fin p, (c j : ℚ) * x j ≤ ∑ j : Fin p, (c j : ℚ) * xStar j := by
  classical
  let cramerPt : (Fin p → Fin m) → (Fin p → ℚ) := fun σ j =>
    (((A.submatrix σ id).updateCol j (b ∘ σ)).det : ℚ) / ((A.submatrix σ id).det : ℚ)
  let validSigmas : Finset (Fin p → Fin m) :=
    Finset.univ.filter fun σ => (A.submatrix σ id).det ≠ 0 ∧ IsLPFeasible A b (cramerPt σ)
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨v₀, ⟨hv₀_feas, σ₀, hσ₀_det, hσ₀_eq⟩, _⟩ := exists_bfs_ge_objective A b c hbdd hx₀
  have hv₀_eq : v₀ = cramerPt σ₀ := funext (bfs_eq_cramer A b σ₀ hσ₀_det v₀ hσ₀_eq)
  have hvalid_ne : validSigmas.Nonempty :=
    ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₀_det, hv₀_eq ▸ hv₀_feas⟩⟩
  obtain ⟨σStar, hσStar_mem, hσStar_max⟩ :=
    Finset.exists_max_image validSigmas (fun σ => ∑ j : Fin p, (c j : ℚ) * cramerPt σ j) hvalid_ne
  have hσStar_det : (A.submatrix σStar id).det ≠ 0 := (Finset.mem_filter.mp hσStar_mem).2.1
  have hσStar_feas : IsLPFeasible A b (cramerPt σStar) := (Finset.mem_filter.mp hσStar_mem).2.2
  have hσStar_eq : ∀ k : Fin p,
      ∑ j : Fin p, (A (σStar k) j : ℚ) * cramerPt σStar j = (b (σStar k) : ℚ) := by
    let B : Matrix (Fin p) (Fin p) ℤ := A.submatrix σStar id
    let Bq : Matrix (Fin p) (Fin p) ℚ := B.map (Int.castRingHom ℚ)
    let bq : Fin p → ℚ := fun k => (b (σStar k) : ℚ)
    have hBq_det : Bq.det ≠ 0 := by
      rw [det_map_intCast]; exact Int.cast_ne_zero.mpr hσStar_det
    have hcramer_eq : cramerPt σStar = Bq.det⁻¹ • Bq.cramer bq := by
      ext j
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, Matrix.cramer_apply]
      have h1 : Bq.updateCol j bq = (B.updateCol j (b ∘ σStar)).map (Int.castRingHom ℚ) := by
        ext r s
        by_cases hsj : s = j
        · subst hsj; simp [Bq, bq]
        · simp [Bq, Matrix.updateCol_ne hsj]
      rw [h1, det_map_intCast, det_map_intCast]
    have hmul : Bq *ᵥ cramerPt σStar = bq := by
      rw [hcramer_eq, mulVec_smul, Matrix.mulVec_cramer, smul_smul,
        inv_mul_cancel₀ hBq_det, one_smul]
    intro k
    simpa [Bq, bq, B, mulVec, dotProduct] using congrFun hmul k
  refine ⟨cramerPt σStar, ⟨hσStar_feas, σStar, hσStar_det, hσStar_eq⟩, ?_⟩
  intro x hx
  obtain ⟨v, ⟨hv_feas, σ, hσ_det, hσ_eq⟩, hxv⟩ := exists_bfs_ge_objective A b c hbdd hx
  have hv_eq : v = cramerPt σ := funext (bfs_eq_cramer A b σ hσ_det v hσ_eq)
  have hσ_mem : σ ∈ validSigmas :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_det, hv_eq ▸ hv_feas⟩
  exact hxv.trans (hv_eq ▸ hσStar_max σ hσ_mem)

end LPVertex

/-! ### Part 2: Conic Carathéodory Decomposition and Cook–Gerards–Schrijver–Tardos Proximity -/

section Proximity

/-- A vector `y : Fin p → ℚ` lies in the pointed rational cone `{y | M *ᵥ y ≥ 0}`. -/
private def InCone {r p : ℕ} (M : Matrix (Fin r) (Fin p) ℤ) (y : Fin p → ℚ) : Prop :=
  ∀ i : Fin r, 0 ≤ ∑ j : Fin p, (M i j : ℚ) * y j

private def zeroRows {r p : ℕ} (M : Matrix (Fin r) (Fin p) ℤ) (y : Fin p → ℚ) : Finset (Fin r) :=
  Finset.univ.filter fun i => ∑ j : Fin p, (M i j : ℚ) * y j = 0

private def zeroSpan {r p : ℕ} (M : Matrix (Fin r) (Fin p) ℤ) (y : Fin p → ℚ) :
    Submodule ℚ (Fin p → ℚ) :=
  Submodule.span ℚ
    ((fun i : Fin r => (fun j : Fin p => (M i j : ℚ))) '' (zeroRows M y : Set (Fin r)))

/-- Carathéodory pruning: any positive linear combination of `t` vectors in `ℚ^p` can be pruned to
at most `p` vectors from the same set with positive coefficients. -/
private theorem conic_caratheodory_prune {p : ℕ} (rays : List (Fin p → ℤ))
    (coeffs : List ℚ) (hlen : coeffs.length = rays.length)
    (hpos : ∀ q ∈ coeffs, 0 < q)
    (y : Fin p → ℚ)
    (hsum : y = ∑ idx : Fin rays.length,
      (coeffs.get (idx.cast hlen.symm)) • (fun j => (rays.get idx j : ℚ))) :
    ∃ (S : List (Fin p → ℤ)) (L : List ℚ) (hL : L.length = S.length),
      S.length ≤ p ∧ (∀ r ∈ S, r ∈ rays) ∧ (∀ q ∈ L, 0 < q) ∧
      y = ∑ idx : Fin S.length,
        (L.get (idx.cast hL.symm)) • (fun j => (S.get idx j : ℚ)) := by
  induction hN : rays.length using Nat.strong_induction_on generalizing rays coeffs with
  | ind N ih =>
    by_cases hle : N ≤ p
    · exact ⟨rays, coeffs, hlen, hN ▸ hle, fun _ h => h, hpos, hsum⟩
    have hgt : p < N := lt_of_not_ge hle
    have hnot_li : ¬ LinearIndependent ℚ
        (fun idx : Fin rays.length => (fun j : Fin p => (rays.get idx j : ℚ))) := by
      intro hli
      have hcard := hli.fintype_card_le_finrank
      rw [Fintype.card_fin, Module.finrank_fin_fun, hN] at hcard
      omega
    rw [Fintype.not_linearIndependent_iff] at hnot_li
    obtain ⟨g, hg_sum, idx₀, hg_ne⟩ := hnot_li
    let g' : Fin rays.length → ℚ := if 0 < g idx₀ then g else -g
    have hg'_sum :
        ∑ idx : Fin rays.length, g' idx • (fun j : Fin p => (rays.get idx j : ℚ)) = 0 := by
      dsimp only [g']; split_ifs
      · exact hg_sum
      · simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, neg_eq_zero]
        exact hg_sum
    have hg'_pos_ex : ∃ idx : Fin rays.length, 0 < g' idx := by
      refine ⟨idx₀, ?_⟩
      dsimp only [g']; split_ifs with h
      · exact h
      · simp only [Pi.neg_apply]
        have : g idx₀ < 0 := lt_of_le_of_ne (le_of_not_gt h) hg_ne
        linarith
    let posIdx : Finset (Fin rays.length) := Finset.univ.filter fun idx => 0 < g' idx
    have hposIdx_ne : posIdx.Nonempty := by
      obtain ⟨i, hi⟩ := hg'_pos_ex
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let lam : Fin rays.length → ℚ := fun idx => coeffs.get (idx.cast hlen.symm)
    have hlam_pos : ∀ idx, 0 < lam idx := fun idx => hpos _ (List.get_mem _ _)
    obtain ⟨iDrop, hiDrop_mem, hiDrop_min⟩ :=
      Finset.exists_min_image posIdx (fun idx => lam idx / g' idx) hposIdx_ne
    have hgiDrop_pos : 0 < g' iDrop := (Finset.mem_filter.mp hiDrop_mem).2
    let α : ℚ := lam iDrop / g' iDrop
    have hα_pos : 0 < α := div_pos (hlam_pos iDrop) hgiDrop_pos
    let lam' : Fin rays.length → ℚ := fun idx => lam idx - α * g' idx
    have hlam'_nonneg : ∀ idx, 0 ≤ lam' idx := by
      intro idx
      dsimp only [lam']
      by_cases hgi : 0 < g' idx
      · have hmin : α ≤ lam idx / g' idx :=
          hiDrop_min idx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgi⟩)
        have hmul := (le_div_iff₀ hgi).mp hmin
        linarith
      · have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hα_pos) (le_of_not_gt hgi)
        linarith [hlam_pos idx]
    have hlam'_zero : lam' iDrop = 0 := by
      dsimp only [lam', α]
      rw [div_mul_cancel₀ _ (ne_of_gt hgiDrop_pos), sub_self]
    have hsum' : y = ∑ idx : Fin rays.length,
        lam' idx • (fun j : Fin p => (rays.get idx j : ℚ)) := by
      rw [hsum]
      have hsub : ∑ idx : Fin rays.length, lam' idx • (fun j : Fin p => (rays.get idx j : ℚ)) =
          (∑ idx : Fin rays.length, lam idx • (fun j : Fin p => (rays.get idx j : ℚ))) -
            α • (∑ idx : Fin rays.length, g' idx • (fun j : Fin p => (rays.get idx j : ℚ))) := by
        simp only [lam', sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
      rw [hsub, hg'_sum, smul_zero, sub_zero]
    let kept : List (Fin rays.length) :=
      (List.finRange rays.length).filter fun idx => decide (0 < lam' idx)
    let rays' : List (Fin p → ℤ) := kept.map (rays.get ·)
    let coeffs' : List ℚ := kept.map lam'
    have hlen' : coeffs'.length = rays'.length := by simp [coeffs', rays']
    have hkept_nodup : kept.Nodup := (List.nodup_finRange _).filter _
    have hdrop_not_mem : iDrop ∉ kept := by simp [kept, hlam'_zero]
    have hlt_N : rays'.length < N := by
      rw [← hN]; simp only [rays', List.length_map]
      have hcard_lt : kept.toFinset.card < (Finset.univ : Finset (Fin rays.length)).card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩)
        intro heq
        have : iDrop ∈ kept.toFinset := by rw [heq]; exact Finset.mem_univ _
        exact hdrop_not_mem (List.mem_toFinset.mp this)
      rw [List.toFinset_card_of_nodup hkept_nodup, Finset.card_fin] at hcard_lt
      exact hcard_lt
    have hpos' : ∀ q ∈ coeffs', 0 < q := by
      intro q hq
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hq
      exact of_decide_eq_true (List.mem_filter.mp hidx).2
    have hsum'' : y = ∑ idx : Fin rays'.length,
        (coeffs'.get (idx.cast hlen'.symm)) • (fun j => (rays'.get idx j : ℚ)) := by
      rw [hsum']
      have hfilter_sum :
          ∑ idx : Fin rays.length, lam' idx • (fun j : Fin p => (rays.get idx j : ℚ)) =
          ∑ idx ∈ kept.toFinset, lam' idx • (fun j : Fin p => (rays.get idx j : ℚ)) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hnot => ?_
        have hnot_pos : ¬ (0 < lam' idx) := fun hpos_idx =>
          hnot (List.mem_toFinset.mpr
            (List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hpos_idx⟩))
        rw [le_antisymm (le_of_not_gt hnot_pos) (hlam'_nonneg idx), zero_smul]
      have htofin : ∀ (l : List (Fin rays.length)), l.Nodup →
          (l.map fun idx => lam' idx • (fun j : Fin p => (rays.get idx j : ℚ))).sum =
          ∑ idx ∈ l.toFinset, lam' idx • (fun j : Fin p => (rays.get idx j : ℚ)) := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a t ih =>
          intro hnd
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.sum_cons, List.toFinset_cons,
            Finset.sum_insert (mt List.mem_toFinset.mp hnd.1), ih hnd.2]
      have hlist_get : ∀ (l : List (Fin rays.length)),
          (l.map fun idx => lam' idx • (fun j : Fin p => (rays.get idx j : ℚ))).sum =
          ∑ k : Fin l.length,
            lam' (l.get k) • (fun j : Fin p => (rays.get (l.get k) j : ℚ)) := by
        intro l
        induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.map_cons, List.sum_cons, ih]
          exact (Fin.sum_univ_succ (fun k : Fin (t.length + 1) =>
            lam' ((a :: t).get k) • (fun j : Fin p => (rays.get ((a :: t).get k) j : ℚ)))).symm
      rw [hfilter_sum, ← htofin kept hkept_nodup, hlist_get kept]
      have hlen_rays' : rays'.length = kept.length := List.length_map _
      refine (Fintype.sum_equiv (finCongr hlen_rays'.symm) _ _ fun idx => ?_)
      simp only [coeffs', rays', List.get_eq_getElem, List.getElem_map, finCongr_apply,
        Fin.val_cast]
    obtain ⟨S, L, hL_len, hS_le, hS_sub, hL_pos, hS_sum⟩ :=
      ih rays'.length hlt_N rays' coeffs' hlen' hpos' hsum'' rfl
    refine ⟨S, L, hL_len, hS_le, fun r hr => ?_, hL_pos, hS_sum⟩
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp (hS_sub r hr)
    exact List.get_mem _ _

/-- If `zeroSpan M y = ⊤`, then `y = 0`. -/
private lemma eq_zero_of_zeroSpan_eq_top {r p : ℕ} (M : Matrix (Fin r) (Fin p) ℤ) (y : Fin p → ℚ)
    (htop : zeroSpan M y = ⊤) : y = 0 := by
  have hle_orth : zeroSpan M y ≤ orthSub y := by
    rw [zeroSpan, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact (Finset.mem_filter.mp hi).2
  ext j
  have hej : Pi.single (M := fun _ : Fin p => ℚ) j (1 : ℚ) ∈ zeroSpan M y := by rw [htop]; trivial
  have hdot : Pi.single (M := fun _ : Fin p => ℚ) j (1 : ℚ) ∈ orthSub y := hle_orth hej
  change ∑ k : Fin p, Pi.single (M := fun _ : Fin p => ℚ) j (1 : ℚ) k * y k = 0 at hdot
  simpa [Pi.single_apply] using hdot

/-- Every vector in a pointed `{-1, 0, 1}`-defined rational cone `K = {y | M *ᵥ y ≥ 0}` is a
nonnegative linear combination of integral cone vectors with `‖r‖_∞ ≤ (p - 1)! ≤ p!`. -/
private theorem cone_decomp_integral_rays {r p : ℕ} (M : Matrix (Fin r) (Fin p) ℤ)
    (hM : ∀ i j, |M i j| ≤ 1)
    (hpointed : ∀ y : Fin p → ℚ, InCone M y → InCone M (-y) → y = 0)
    (y : Fin p → ℚ) (hy : InCone M y) :
    ∃ (rays : List (Fin p → ℤ)) (coeffs : List ℚ) (hlen : coeffs.length = rays.length),
      (∀ v ∈ rays, v ≠ 0 ∧ InCone M (fun j => (v j : ℚ)) ∧ ∀ j, |v j| ≤ (p.factorial : ℤ)) ∧
      (∀ q ∈ coeffs, 0 < q) ∧
      y = ∑ idx : Fin rays.length,
        (coeffs.get (idx.cast hlen.symm)) • (fun j => (rays.get idx j : ℚ)) := by
  suffices h : ∀ k : ℕ, ∀ y : Fin p → ℚ, InCone M y →
      p - Module.finrank ℚ (zeroSpan M y) ≤ k →
      ∃ (rays : List (Fin p → ℤ)) (coeffs : List ℚ) (hlen : coeffs.length = rays.length),
        (∀ v ∈ rays, v ≠ 0 ∧ InCone M (fun j => (v j : ℚ)) ∧ ∀ j, |v j| ≤ (p.factorial : ℤ)) ∧
        (∀ q ∈ coeffs, 0 < q) ∧
        y = ∑ idx : Fin rays.length,
          (coeffs.get (idx.cast hlen.symm)) • (fun j => (rays.get idx j : ℚ)) from
    h p y hy (Nat.sub_le _ _)
  intro k
  induction k with
  | zero =>
    intro y hy h0
    have hle : Module.finrank ℚ (zeroSpan M y) ≤ p := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (zeroSpan M y)
    have htop : zeroSpan M y = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
    exact ⟨[], [], rfl, by simp, by simp, by simp [eq_zero_of_zeroSpan_eq_top M y htop]⟩
  | succ k ih =>
    intro y hy hrank
    by_cases hy0 : y = 0
    · exact ⟨[], [], rfl, by simp, by simp, by simp [hy0]⟩
    have hle_p : Module.finrank ℚ (zeroSpan M y) ≤ p := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (zeroSpan M y)
    have hfr_lt_p : Module.finrank ℚ (zeroSpan M y) < p := by
      by_contra hge
      have htop : zeroSpan M y = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
      exact hy0 (eq_zero_of_zeroSpan_eq_top M y htop)
    by_cases hray : Module.finrank ℚ (zeroSpan M y) + 1 = p
    · cases p with
      | zero => omega
      | succ n =>
        have hfr_n : Module.finrank ℚ (zeroSpan M y) = n := by omega
        obtain ⟨σ, hσ_mem, hσ_li⟩ := exists_fin_basis_of_span_finset
          (zeroRows M y) (fun i j => (M i j : ℚ)) hfr_n
        let B : Matrix (Fin n) (Fin (n + 1)) ℤ := Matrix.of fun a b => M (σ a) b
        have hB_li : LinearIndependent ℚ
            (fun a : Fin n => (fun j : Fin (n + 1) => (B a j : ℚ))) := hσ_li
        let v₀ : Fin (n + 1) → ℤ := cofactorVec B
        have hv₀_ne : v₀ ≠ 0 := cofactorVec_ne_zero_of_linearIndependent B hB_li
        have hv₀_orth : ∀ a : Fin n, ∑ j : Fin (n + 1), (B a j : ℚ) * (v₀ j : ℚ) = 0 := by
          intro a
          have hz := congrFun (mulVec_cofactorVec B) a
          have hz' : ((∑ j : Fin (n + 1), B a j * v₀ j : ℤ) : ℚ) = 0 := by
            simpa [mulVec, dotProduct, v₀] using congrArg (Int.cast : ℤ → ℚ) hz
          simpa [Int.cast_sum, Int.cast_mul] using hz'
        have hy_orth : ∀ a : Fin n, ∑ j : Fin (n + 1), (B a j : ℚ) * y j = 0 := fun a =>
          (Finset.mem_filter.mp (hσ_mem a)).2
        let Bq : Matrix (Fin n) (Fin (n + 1)) ℚ := B.map (Int.castRingHom ℚ)
        have hker_dim : Module.finrank ℚ (LinearMap.ker Bq.mulVecLin) = 1 := by
          have hrn := LinearMap.finrank_range_add_finrank_ker Bq.mulVecLin
          rw [Module.finrank_fin_fun] at hrn
          have hrankB : Module.finrank ℚ (LinearMap.range Bq.mulVecLin) = n := by
            rw [← Matrix.rank, ← Matrix.rank_transpose, Matrix.rank, range_mulVecLin_eq_span_cols]
            have htr : (fun j : Fin n => Bqᵀᵀ j) = fun a j => (B a j : ℚ) := rfl
            rw [htr, finrank_span_eq_card hB_li, Fintype.card_fin]
          omega
        have hv₀_mem : (fun j => (v₀ j : ℚ)) ∈ LinearMap.ker Bq.mulVecLin := by
          rw [LinearMap.mem_ker]; ext a; simpa [Bq, mulVec, dotProduct] using hv₀_orth a
        have hy_mem : y ∈ LinearMap.ker Bq.mulVecLin := by
          rw [LinearMap.mem_ker]; ext a; simpa [Bq, mulVec, dotProduct] using hy_orth a
        have hv₀_qne : (⟨fun j => (v₀ j : ℚ), hv₀_mem⟩ : LinearMap.ker Bq.mulVecLin) ≠ 0 := by
          intro h0; apply hv₀_ne; ext j
          exact Int.cast_eq_zero.mp (congrFun (congrArg Subtype.val h0) j)
        have hspan_v₀ : Submodule.span ℚ
            {(⟨fun j => (v₀ j : ℚ), hv₀_mem⟩ : LinearMap.ker Bq.mulVecLin)} = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv₀_qne, hker_dim])
        have hy_in_span : (⟨y, hy_mem⟩ : LinearMap.ker Bq.mulVecLin) ∈
            Submodule.span ℚ {(⟨fun j => (v₀ j : ℚ), hv₀_mem⟩ : LinearMap.ker Bq.mulVecLin)} := by
          rw [hspan_v₀]; trivial
        obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hy_in_span
        have hq_eq : ∀ j, y j = q * (v₀ j : ℚ) := fun j =>
          (congrFun (congrArg Subtype.val hq) j).symm
        have hq_ne : q ≠ 0 := by
          intro hq0; apply hy0; ext j; rw [hq_eq j, hq0, zero_mul]; rfl
        let v : Fin (n + 1) → ℤ := if 0 < q then v₀ else -v₀
        let q' : ℚ := if 0 < q then q else -q
        have hq'_pos : 0 < q' := by
          dsimp only [q']; split_ifs with h
          · exact h
          · have : q < 0 := lt_of_le_of_ne (le_of_not_gt h) hq_ne
            linarith
        have hy_eq_v : y = q' • (fun j => (v j : ℚ)) := by
          ext j; rw [hq_eq j, Pi.smul_apply, smul_eq_mul]; dsimp only [v, q']; split_ifs <;> simp
        have hv_cone : InCone M (fun j => (v j : ℚ)) := by
          intro i
          have hyi := hy i
          rw [hy_eq_v] at hyi
          have hlin : ∑ j : Fin (n + 1), (M i j : ℚ) * (q' • fun j => (v j : ℚ)) j =
              q' * ∑ j : Fin (n + 1), (M i j : ℚ) * (v j : ℚ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp; ring
          rw [hlin] at hyi
          exact nonneg_of_mul_nonneg_right hyi hq'_pos
        have hv_ne : v ≠ 0 := by
          dsimp only [v]; split_ifs
          · exact hv₀_ne
          · exact neg_ne_zero.mpr hv₀_ne
        have hv_bdd : ∀ j, |v j| ≤ ((n + 1).factorial : ℤ) := by
          intro j
          have h1 : |v j| = |v₀ j| := by dsimp only [v]; split_ifs <;> simp
          rw [h1]
          have h2 := abs_cofactorVec_le B (fun a b => hM (σ a) b) j
          have h3 : n.factorial ≤ (n + 1).factorial := Nat.factorial_le (Nat.le_succ n)
          exact h2.trans (by exact_mod_cast h3)
        refine ⟨[v], [q'], rfl, ?_, ?_, ?_⟩
        · intro u hu; simp only [List.mem_singleton] at hu; subst hu; exact ⟨hv_ne, hv_cone, hv_bdd⟩
        · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hq'_pos
        · simp [hy_eq_v]
    have hfr_le2 : Module.finrank ℚ (zeroSpan M y) + 2 ≤ p := by omega
    let Mf : Matrix (zeroRows M y) (Fin p) ℚ := Matrix.of fun i j => (M i.val j : ℚ)
    have hker_ge2 : 2 ≤ Module.finrank ℚ (LinearMap.ker Mf.mulVecLin) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker Mf.mulVecLin
      rw [Module.finrank_fin_fun] at hrn
      have hrf : Module.finrank ℚ (LinearMap.range Mf.mulVecLin) ≤
          Module.finrank ℚ (zeroSpan M y) := by
        rw [← Matrix.rank, ← Matrix.rank_transpose, Matrix.rank, range_mulVecLin_eq_span_cols]
        refine Submodule.finrank_mono ?_
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i.val, i.2, rfl⟩
      omega
    have hy_ker : y ∈ LinearMap.ker Mf.mulVecLin := by
      rw [LinearMap.mem_ker]; ext i; simpa [Mf, mulVec,
        dotProduct] using (Finset.mem_filter.mp i.2).2
    have hspan_ne : Submodule.span ℚ {(⟨y, hy_ker⟩ : LinearMap.ker Mf.mulVecLin)} ≠ ⊤ := by
      intro htop
      have h1 : Module.finrank ℚ
          (Submodule.span ℚ {(⟨y, hy_ker⟩ : LinearMap.ker Mf.mulVecLin)}) ≤ 1 := by
        by_cases hyk : (⟨y, hy_ker⟩ : LinearMap.ker Mf.mulVecLin) = 0
        · exfalso; exact hy0 (congrArg Subtype.val hyk)
        · rw [finrank_span_singleton hyk]
      rw [htop, finrank_top] at h1
      omega
    have hex_w : ∃ w : Fin p → ℚ, w ∈ LinearMap.ker Mf.mulVecLin ∧ ∀ s : ℚ, w ≠ s • y := by
      by_contra hall; push Not at hall; apply hspan_ne; rw [eq_top_iff]
      intro ⟨w, hw⟩ _
      obtain ⟨s, hs⟩ := hall w hw
      exact Submodule.mem_span_singleton.mpr ⟨s, Subtype.ext hs.symm⟩
    obtain ⟨w₀, hw₀_ker, hw₀_indep⟩ := hex_w
    have hw₀_nz : w₀ ≠ 0 := fun h => hw₀_indep 0 (by simp [h])
    have hw₀_orth : ∀ i ∈ zeroRows M y, ∑ j : Fin p, (M i j : ℚ) * w₀ j = 0 := fun i hi => by
      simpa [Mf, mulVec, dotProduct] using congrFun (LinearMap.mem_ker.mp hw₀_ker) ⟨i, hi⟩
    have hstrict_rank : ∀ z : Fin p → ℚ, (∀ i ∈ zeroRows M y, ∑ j, (M i j : ℚ) * z j = 0) →
        (∃ iStar : Fin r, iStar ∉ zeroRows M y ∧ ∑ j, (M iStar j : ℚ) * z j = 0) →
        Module.finrank ℚ (zeroSpan M y) < Module.finrank ℚ (zeroSpan M z) := by
      intro z hsub ⟨iStar, hiStar_not, hiStar_z⟩
      have hsub_rows : zeroRows M y ⊆ zeroRows M z := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub i hi⟩
      have hle_span : zeroSpan M y ≤ zeroSpan M z :=
        Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hsub_rows))
      have hnot_mem : (fun j : Fin p => (M iStar j : ℚ)) ∉ zeroSpan M y := by
        intro hmem
        have hle_orth : zeroSpan M y ≤ orthSub y := by
          rw [zeroSpan, Submodule.span_le]
          rintro _ ⟨i, hi, rfl⟩
          exact (Finset.mem_filter.mp hi).2
        exact hiStar_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_orth hmem⟩)
      have hlt_span : zeroSpan M y < zeroSpan M z := by
        refine lt_of_le_of_ne hle_span fun heq => hnot_mem ?_
        rw [heq]
        exact Submodule.subset_span ⟨iStar, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiStar_z⟩,
          rfl⟩
      exact Submodule.finrank_lt_finrank_of_lt hlt_span
    have hcombine : ∀ (y₁ y₂ : Fin p → ℚ) (a b : ℚ),
        0 < a → 0 < b → InCone M y₁ → InCone M y₂ →
        Module.finrank ℚ (zeroSpan M y) < Module.finrank ℚ (zeroSpan M y₁) →
        Module.finrank ℚ (zeroSpan M y) < Module.finrank ℚ (zeroSpan M y₂) →
        y = a • y₁ + b • y₂ →
        ∃ (rays : List (Fin p → ℤ)) (coeffs : List ℚ) (hlen : coeffs.length = rays.length),
          (∀ v ∈ rays, v ≠ 0 ∧ InCone M (fun j => (v j : ℚ)) ∧ ∀ j, |v j| ≤ (p.factorial : ℤ)) ∧
          (∀ q ∈ coeffs, 0 < q) ∧
          y = ∑ idx : Fin rays.length,
            (coeffs.get (idx.cast hlen.symm)) • (fun j => (rays.get idx j : ℚ)) := by
      intro y₁ y₂ a b ha hb hy₁ hy₂ hr₁ hr₂ hy_eq
      obtain ⟨r₁, c₁, hl₁, hvr₁, hpc₁, hs₁⟩ := ih y₁ hy₁ (by omega)
      obtain ⟨r₂, c₂, hl₂, hvr₂, hpc₂, hs₂⟩ := ih y₂ hy₂ (by omega)
      let rays := r₁ ++ r₂
      let coeffs := c₁.map (a * ·) ++ c₂.map (b * ·)
      have hlen : coeffs.length = rays.length := by simp [coeffs, rays, hl₁, hl₂]
      refine ⟨rays, coeffs, hlen, ?_, ?_, ?_⟩
      · intro v hv
        rcases List.mem_append.mp hv with h1 | h2
        · exact hvr₁ v h1
        · exact hvr₂ v h2
      · intro q hq
        rcases List.mem_append.mp hq with h1 | h2
        · obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.mp h1; exact mul_pos ha (hpc₁ q₁ hq₁)
        · obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.mp h2; exact mul_pos hb (hpc₂ q₂ hq₂)
      · rw [hy_eq, hs₁, hs₂, Finset.smul_sum, Finset.smul_sum]
        have hlen_app : rays.length = r₁.length + r₂.length := List.length_append
        let e : Fin r₁.length ⊕ Fin r₂.length ≃ Fin rays.length :=
          finSumFinEquiv.trans (finCongr hlen_app.symm)
        rw [← Fintype.sum_equiv e
          (fun z => (coeffs.get ((e z).cast hlen.symm)) • (fun j => (rays.get (e z) j : ℚ)))
          (fun z => (coeffs.get (z.cast hlen.symm)) • (fun j => (rays.get z j : ℚ)))
          (fun _ => rfl)]
        rw [Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun idx _ => ?_
          rw [smul_smul]
          have hcl : (e (.inl idx)).val < (c₁.map (a * ·)).length := by
            simp [e, hl₁]
          have hrl : (e (.inl idx)).val < r₁.length := by
            simp [e]
          congr 1
          · simp only [List.get_eq_getElem, coeffs, Fin.val_cast]
            rw [List.getElem_append_left hcl, List.getElem_map]
            simp [e]
          · ext j; simp only [List.get_eq_getElem, rays]
            rw [List.getElem_append_left hrl]
            rfl
        · refine Finset.sum_congr rfl fun idx _ => ?_
          rw [smul_smul]
          have hcl1 : (c₁.map (a * ·)).length = r₁.length := by simp [hl₁]
          have hge_c : (c₁.map (a * ·)).length ≤ (e (.inr idx)).val := by
            simp [e, hcl1]
          have hge_r : r₁.length ≤ (e (.inr idx)).val := by
            simp [e]
          congr 1
          · simp only [List.get_eq_getElem, coeffs, Fin.val_cast]
            rw [List.getElem_append_right hge_c, List.getElem_map]
            simp [e, hcl1]
          · ext j; simp only [List.get_eq_getElem, rays]
            rw [List.getElem_append_right hge_r]
            have hidx : idx.val = (e (.inr idx)).val - r₁.length := by simp [e]
            exact congrArg (fun f : Fin p → ℤ => (f j : ℚ)) (by congr 1)
    have hex_pos_or_neg :
        (∃ i, 0 < ∑ j, (M i j : ℚ) * w₀ j) ∨ (∃ i, ∑ j, (M i j : ℚ) * w₀ j < 0) := by
      by_contra hnone; push Not at hnone
      have h0 : ∀ i, ∑ j, (M i j : ℚ) * w₀ j = 0 := fun i => le_antisymm (hnone.1 i) (hnone.2 i)
      exact hw₀_nz (hpointed w₀ (fun i => by rw [h0 i])
        (fun i => by simp [mul_neg, Finset.sum_neg_distrib, h0 i]))
    let w : Fin p → ℚ := if ∃ i, 0 < ∑ j, (M i j : ℚ) * w₀ j then w₀ else -w₀
    have hw_orth : ∀ i ∈ zeroRows M y, ∑ j : Fin p, (M i j : ℚ) * w j = 0 := by
      intro i hi; dsimp only [w]; split_ifs
      · exact hw₀_orth i hi
      · simp [mul_neg, Finset.sum_neg_distrib, hw₀_orth i hi]
    have hw_indep : ∀ s : ℚ, w ≠ s • y := by
      intro s heq; dsimp only [w] at heq; split_ifs at heq
      · exact hw₀_indep s heq
      · exact hw₀_indep (-s) (by rw [neg_smul, ← heq, neg_neg])
    have hw_pos : ∃ i, 0 < ∑ j, (M i j : ℚ) * w j := by
      dsimp only [w]; split_ifs with hp
      · exact hp
      · rcases hex_pos_or_neg with h1 | ⟨i, hi⟩
        · exact (hp h1).elim
        · refine ⟨i, ?_⟩
          simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]; linarith
    by_cases hneg : ∃ i : Fin r, ∑ j : Fin p, (M i j : ℚ) * w j < 0
    · let posW : Finset (Fin r) := Finset.univ.filter fun i => 0 < ∑ j, (M i j : ℚ) * w j
      let negW : Finset (Fin r) := Finset.univ.filter fun i => ∑ j, (M i j : ℚ) * w j < 0
      have hposW_ne : posW.Nonempty := by
        obtain ⟨i, hi⟩ := hw_pos; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      have hnegW_ne : negW.Nonempty := by
        obtain ⟨i, hi⟩ := hneg; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      obtain ⟨i₁, hi₁_mem, hi₁_min⟩ := Finset.exists_min_image posW
        (fun i => (∑ j, (M i j : ℚ) * y j) / (∑ j, (M i j : ℚ) * w j)) hposW_ne
      obtain ⟨i₂, hi₂_mem, hi₂_min⟩ := Finset.exists_min_image negW
        (fun i => (∑ j, (M i j : ℚ) * y j) / (-(∑ j, (M i j : ℚ) * w j))) hnegW_ne
      have hi₁_pos : 0 < ∑ j, (M i₁ j : ℚ) * w j := (Finset.mem_filter.mp hi₁_mem).2
      have hi₂_neg : ∑ j, (M i₂ j : ℚ) * w j < 0 := (Finset.mem_filter.mp hi₂_mem).2
      have hi₁_not : i₁ ∉ zeroRows M y := fun h => by linarith [hw_orth i₁ h]
      have hi₂_not : i₂ ∉ zeroRows M y := fun h => by linarith [hw_orth i₂ h]
      have hi₁_ypos : 0 < ∑ j, (M i₁ j : ℚ) * y j :=
        lt_of_le_of_ne (hy i₁) (fun h => hi₁_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          h.symm⟩))
      have hi₂_ypos : 0 < ∑ j, (M i₂ j : ℚ) * y j :=
        lt_of_le_of_ne (hy i₂) (fun h => hi₂_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          h.symm⟩))
      let sStar := (∑ j, (M i₁ j : ℚ) * y j) / (∑ j, (M i₁ j : ℚ) * w j)
      let tStar := (∑ j, (M i₂ j : ℚ) * y j) / (-(∑ j, (M i₂ j : ℚ) * w j))
      have hs_pos : 0 < sStar := div_pos hi₁_ypos hi₁_pos
      have ht_pos : 0 < tStar := div_pos hi₂_ypos (by linarith)
      let y₁ : Fin p → ℚ := fun j => y j - sStar * w j
      let y₂ : Fin p → ℚ := fun j => y j + tStar * w j
      have hlin₁ : ∀ i, ∑ j, (M i j : ℚ) * y₁ j =
          (∑ j, (M i j : ℚ) * y j) - sStar * (∑ j, (M i j : ℚ) * w j) := by
        intro i; simp only [y₁, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      have hlin₂ : ∀ i, ∑ j, (M i j : ℚ) * y₂ j =
          (∑ j, (M i j : ℚ) * y j) + tStar * (∑ j, (M i j : ℚ) * w j) := by
        intro i; simp only [y₂, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      have hy₁_cone : InCone M y₁ := by
        intro i; rw [hlin₁ i]
        by_cases hwi : 0 < ∑ j, (M i j : ℚ) * w j
        · have hle := (le_div_iff₀ hwi).mp (hi₁_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hwi⟩))
          dsimp only [sStar]; linarith
        · have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs_pos) (le_of_not_gt hwi)
          linarith [hy i]
      have hy₂_cone : InCone M y₂ := by
        intro i; rw [hlin₂ i]
        by_cases hwi : ∑ j, (M i j : ℚ) * w j < 0
        · have hle := (le_div_iff₀ (by linarith : 0 < -(∑ j, (M i j : ℚ) * w j))).mp
            (hi₂_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩))
          dsimp only [tStar]; linarith
        · have := mul_nonneg (le_of_lt ht_pos) (le_of_not_gt hwi)
          linarith [hy i]
      have hr₁ : Module.finrank ℚ (zeroSpan M y) < Module.finrank ℚ (zeroSpan M y₁) := by
        refine hstrict_rank y₁ (fun i hi => ?_) ⟨i₁, hi₁_not, ?_⟩
        · rw [hlin₁ i, (Finset.mem_filter.mp hi).2, hw_orth i hi, mul_zero, sub_zero]
        · rw [hlin₁ i₁]; dsimp only [sStar]; rw [div_mul_cancel₀ _ (ne_of_gt hi₁_pos), sub_self]
      have hr₂ : Module.finrank ℚ (zeroSpan M y) < Module.finrank ℚ (zeroSpan M y₂) := by
        refine hstrict_rank y₂ (fun i hi => ?_) ⟨i₂, hi₂_not, ?_⟩
        · rw [hlin₂ i, (Finset.mem_filter.mp hi).2, hw_orth i hi, mul_zero, add_zero]
        · rw [hlin₂ i₂]; dsimp only [tStar]
          have hne : ∑ j, (M i₂ j : ℚ) * w j ≠ 0 := ne_of_lt hi₂_neg
          rw [div_neg, neg_mul, div_mul_cancel₀ _ hne]; ring
      refine hcombine y₁ y₂ (tStar / (sStar + tStar)) (sStar / (sStar + tStar))
        (div_pos ht_pos (by linarith)) (div_pos hs_pos (by linarith))
        hy₁_cone hy₂_cone hr₁ hr₂ ?_
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, y₁, y₂]
      have hne : sStar + tStar ≠ 0 := by linarith
      field_simp [hne]; ring
    · have hw_cone : InCone M w := fun i => le_of_not_gt fun h => hneg ⟨i, h⟩
      let posY : Finset (Fin r) := Finset.univ.filter fun i => 0 < ∑ j, (M i j : ℚ) * y j
      have hposY_ne : posY.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hy_neg : InCone M (-y) := fun i => by
          have hle0 : ∑ j, (M i j : ℚ) * y j ≤ 0 := le_of_not_gt fun h => by
            have : i ∈ posY := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            rw [hemp] at this; exact Finset.notMem_empty _ this
          simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]; linarith
        exact hy0 (hpointed y hy hy_neg)
      obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image posY
        (fun i => (∑ j, (M i j : ℚ) * w j) / (∑ j, (M i j : ℚ) * y j)) hposY_ne
      have hi₀_ypos : 0 < ∑ j, (M i₀ j : ℚ) * y j := (Finset.mem_filter.mp hi₀_mem).2
      have hi₀_not : i₀ ∉ zeroRows M y := fun h => by linarith [(Finset.mem_filter.mp h).2]
      let t₀ : ℚ := (∑ j, (M i₀ j : ℚ) * w j) / (∑ j, (M i₀ j : ℚ) * y j)
      let w' : Fin p → ℚ := fun j => w j - t₀ * y j
      have hlin_w' : ∀ i, ∑ j, (M i j : ℚ) * w' j =
          (∑ j, (M i j : ℚ) * w j) - t₀ * (∑ j, (M i j : ℚ) * y j) := by
        intro i; simp only [w', mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      have hw'_cone : InCone M w' := by
        intro i; rw [hlin_w' i]
        by_cases hyi : 0 < ∑ j, (M i j : ℚ) * y j
        · have hle := (le_div_iff₀ hyi).mp (hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hyi⟩))
          dsimp only [t₀]; linarith
        · have h0 : ∑ j, (M i j : ℚ) * y j = 0 := le_antisymm (le_of_not_gt hyi) (hy i)
          rw [h0, mul_zero, sub_zero]; exact hw_cone i
      have hw'_nz : w' ≠ 0 := by
        intro h0; apply hw_indep t₀; ext j
        have := congrFun h0 j
        simp only [w', Pi.zero_apply] at this
        simp only [Pi.smul_apply, smul_eq_mul]; linarith
      have hw'_orth : ∀ i ∈ zeroRows M y, ∑ j : Fin p, (M i j : ℚ) * w' j = 0 := fun i hi => by
        rw [hlin_w' i, hw_orth i hi, (Finset.mem_filter.mp hi).2, mul_zero, sub_zero]
      have hr_w' : Module.finrank ℚ (zeroSpan M y) < Module.finrank ℚ (zeroSpan M w') := by
        refine hstrict_rank w' hw'_orth ⟨i₀, hi₀_not, ?_⟩
        rw [hlin_w' i₀]; dsimp only [t₀]; rw [div_mul_cancel₀ _ (ne_of_gt hi₀_ypos), sub_self]
      let posW' : Finset (Fin r) := Finset.univ.filter fun i => 0 < ∑ j, (M i j : ℚ) * w' j
      have hposW'_ne : posW'.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hw'_neg : InCone M (-w') := fun i => by
          have hle0 : ∑ j, (M i j : ℚ) * w' j ≤ 0 := le_of_not_gt fun h => by
            have : i ∈ posW' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            rw [hemp] at this; exact Finset.notMem_empty _ this
          simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]; linarith
        exact hw'_nz (hpointed w' hw'_cone hw'_neg)
      obtain ⟨i₁, hi₁_mem, hi₁_min⟩ := Finset.exists_min_image posW'
        (fun i => (∑ j, (M i j : ℚ) * y j) / (∑ j, (M i j : ℚ) * w' j)) hposW'_ne
      have hi₁_wpos : 0 < ∑ j, (M i₁ j : ℚ) * w' j := (Finset.mem_filter.mp hi₁_mem).2
      have hi₁_not : i₁ ∉ zeroRows M y := fun h => by linarith [hw'_orth i₁ h]
      have hi₁_ypos : 0 < ∑ j, (M i₁ j : ℚ) * y j :=
        lt_of_le_of_ne (hy i₁) (fun h => hi₁_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          h.symm⟩))
      let uStar : ℚ := (∑ j, (M i₁ j : ℚ) * y j) / (∑ j, (M i₁ j : ℚ) * w' j)
      have hu_pos : 0 < uStar := div_pos hi₁_ypos hi₁_wpos
      let y₁ : Fin p → ℚ := fun j => y j - uStar * w' j
      have hlin_y₁ : ∀ i, ∑ j, (M i j : ℚ) * y₁ j =
          (∑ j, (M i j : ℚ) * y j) - uStar * (∑ j, (M i j : ℚ) * w' j) := by
        intro i; simp only [y₁, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      have hy₁_cone : InCone M y₁ := by
        intro i; rw [hlin_y₁ i]
        by_cases hwi : 0 < ∑ j, (M i j : ℚ) * w' j
        · have hle := (le_div_iff₀ hwi).mp (hi₁_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hwi⟩))
          dsimp only [uStar]; linarith
        · have h0 : ∑ j, (M i j : ℚ) * w' j = 0 := le_antisymm (le_of_not_gt hwi) (hw'_cone i)
          rw [h0, mul_zero, sub_zero]; exact hy i
      have hr_y₁ : Module.finrank ℚ (zeroSpan M y) < Module.finrank ℚ (zeroSpan M y₁) := by
        refine hstrict_rank y₁ (fun i hi => ?_) ⟨i₁, hi₁_not, ?_⟩
        · rw [hlin_y₁ i, (Finset.mem_filter.mp hi).2, hw'_orth i hi, mul_zero, sub_zero]
        · rw [hlin_y₁ i₁]; dsimp only [uStar]; rw [div_mul_cancel₀ _ (ne_of_gt hi₁_wpos), sub_self]
      refine hcombine y₁ w' 1 uStar one_pos hu_pos hy₁_cone hw'_cone hr_y₁ hr_w' ?_
      ext j; simp [y₁]

/-- **Cook–Gerards–Schrijver–Tardos Proximity Theorem** for `{-1, 0, 1}` integer matrices:
if `x*` is LP-optimal for `max {c · x | A x ≤ b}` and `z` is ILP-feasible, then there exists an
ILP-feasible `z*` with `c · z ≤ c · z*` and `|z* j - x* j| ≤ p * p!` for all `j : Fin p`. -/
theorem cgst_proximity {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℤ) (b : Fin m → ℤ)
    (c : Fin p → ℤ) (hA : ∀ i j, |A i j| ≤ 1)
    {xStar : Fin p → ℚ} (hxStar : IsLPFeasible A b xStar)
    (hopt : ∀ x : Fin p → ℚ, IsLPFeasible A b x →
      ∑ j : Fin p, (c j : ℚ) * x j ≤ ∑ j : Fin p, (c j : ℚ) * xStar j)
    {z : Fin p → ℤ} (hz : IsLPFeasible A b (fun j => (z j : ℚ))) :
    ∃ zStar : Fin p → ℤ,
      IsLPFeasible A b (fun j => (zStar j : ℚ)) ∧
      ∑ j : Fin p, c j * z j ≤ ∑ j : Fin p, c j * zStar j ∧
      ∀ j : Fin p, |(zStar j : ℚ) - xStar j| ≤ (p * p.factorial : ℚ) := by
  let D : ℕ := (Finset.univ.prod fun j : Fin p => (xStar j).den)
  have hD_pos : 0 < D := Finset.prod_pos fun j _ => (xStar j).pos
  have hD_mul_int : ∀ j : Fin p, ∃ q : ℤ, (D : ℚ) * xStar j = (q : ℚ) := by
    intro j
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j : Fin p => (xStar j).den) (Finset.mem_univ j)
    refine ⟨(xStar j).num * (k : ℤ), ?_⟩
    have hq : xStar j = ((xStar j).num : ℚ) / ((xStar j).den : ℚ) := (Rat.num_div_den _).symm
    have hden_ne : ((xStar j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (xStar j).den_nz
    dsimp only [D]
    conv_lhs => rw [hq, hk]
    push_cast
    field_simp [hden_ne]
  have hmeas_nat : ∀ z' : Fin p → ℤ, ∃ N : ℕ,
      (N : ℚ) = ∑ j : Fin p, (D : ℚ) * |xStar j - (z' j : ℚ)| := by
    intro z'
    choose q hq using hD_mul_int
    refine ⟨∑ j : Fin p, (q j - (D : ℤ) * z' j).natAbs, ?_⟩
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (D : ℚ) * |xStar j - (z' j : ℚ)| =
        |(D : ℚ) * xStar j - (D : ℚ) * (z' j : ℚ)| := by
      conv_lhs => rw [← abs_of_pos (Nat.cast_pos.mpr hD_pos : (0 : ℚ) < D)]
      rw [← abs_mul, mul_sub]
    rw [h1, hq j, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast]
  suffices h : ∀ N : ℕ, ∀ z' : Fin p → ℤ,
      IsLPFeasible A b (fun j => (z' j : ℚ)) →
      (N : ℚ) = ∑ j : Fin p, (D : ℚ) * |xStar j - (z' j : ℚ)| →
      ∃ zStar : Fin p → ℤ,
        IsLPFeasible A b (fun j => (zStar j : ℚ)) ∧
        ∑ j : Fin p, c j * z' j ≤ ∑ j : Fin p, c j * zStar j ∧
        ∀ j : Fin p, |(zStar j : ℚ) - xStar j| ≤ (p * p.factorial : ℚ) by
    obtain ⟨N, hN⟩ := hmeas_nat z
    exact h N z hz hN
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro z' hz' hN
    let d : Fin p → ℚ := fun j => xStar j - (z' j : ℚ)
    let rowSign : Fin m → ℤ := fun i => if 0 ≤ ∑ j : Fin p, (A i j : ℚ) * d j then 1 else -1
    let colSign : Fin p → ℤ := fun j => if 0 ≤ d j then 1 else -1
    let M : Matrix (Fin (m + p)) (Fin p) ℤ :=
      Matrix.of fun idx j =>
        match finSumFinEquiv.symm idx with
        | Sum.inl i => rowSign i * A i j
        | Sum.inr k => if k = j then colSign k else 0
    have hM_entries : ∀ idx j, |M idx j| ≤ 1 := by
      intro idx j; simp only [M, Matrix.of_apply]
      cases finSumFinEquiv.symm idx with
      | inl i =>
        dsimp only
        rw [abs_mul]
        have hs : |rowSign i| = 1 := by dsimp only [rowSign]; split_ifs <;> norm_num
        rw [hs, one_mul]; exact hA i j
      | inr k =>
        dsimp only
        split_ifs
        · dsimp only [colSign]; split_ifs <;> norm_num
        · norm_num
    have hM_inl : ∀ (i : Fin m) (y : Fin p → ℚ),
        ∑ j : Fin p, (M (finSumFinEquiv (.inl i)) j : ℚ) * y j =
          (rowSign i : ℚ) * ∑ j : Fin p, (A i j : ℚ) * y j := by
      intro i y
      simp only [M, Matrix.of_apply, Equiv.symm_apply_apply, Int.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hM_inr : ∀ (k : Fin p) (y : Fin p → ℚ),
        ∑ j : Fin p, (M (finSumFinEquiv (.inr k)) j : ℚ) * y j = (colSign k : ℚ) * y k := by
      intro k y; simp only [M, Matrix.of_apply, Equiv.symm_apply_apply]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Ne.symm hjk]
      · intro h; exact (h (Finset.mem_univ k)).elim
    have hM_pointed : ∀ y : Fin p → ℚ, InCone M y → InCone M (-y) → y = 0 := by
      intro y hy1 hy2; ext k
      have h1 := hy1 (finSumFinEquiv (.inr k))
      have h2 := hy2 (finSumFinEquiv (.inr k))
      rw [hM_inr] at h1 h2; simp only [Pi.neg_apply, mul_neg] at h2
      have h0 : (colSign k : ℚ) * y k = 0 := by linarith
      have hs : (colSign k : ℚ) ≠ 0 := by dsimp only [colSign]; split_ifs <;> norm_num
      exact (mul_eq_zero.mp h0).resolve_left hs
    have hd_cone : InCone M d := by
      intro idx
      rw [← Equiv.apply_symm_apply finSumFinEquiv idx]
      cases finSumFinEquiv.symm idx with
      | inl i =>
        rw [hM_inl]; dsimp only [rowSign]; split_ifs with h
        · simpa using h
        · have : ∑ j, (A i j : ℚ) * d j < 0 := lt_of_not_ge h; push_cast; linarith
      | inr k =>
        rw [hM_inr]; dsimp only [colSign]; split_ifs with h
        · simpa using h
        · have : d k < 0 := lt_of_not_ge h; push_cast; linarith
    obtain ⟨rays0, coeffs0, hlen0, hvr0, hpc0, hsum0⟩ :=
      cone_decomp_integral_rays M hM_entries hM_pointed d hd_cone
    obtain ⟨rays, coeffs, hlen, hrays_le, hsub, hpc, hsum⟩ :=
      conic_caratheodory_prune rays0 coeffs0 hlen0 hpc0 d hsum0
    by_cases hlt1 : ∀ idx : Fin rays.length, coeffs.get (idx.cast hlen.symm) < 1
    · refine ⟨z', hz', le_rfl, fun j => ?_⟩
      have hdj : |(z' j : ℚ) - xStar j| = |d j| := by rw [← abs_neg]; simp [d]
      rw [hdj]
      have hval : d j = ∑ idx : Fin rays.length,
          coeffs.get (idx.cast hlen.symm) * (rays.get idx j : ℚ) := by
        simpa [Finset.sum_apply, smul_eq_mul] using congrFun hsum j
      rw [hval]
      calc |∑ idx : Fin rays.length, coeffs.get (idx.cast hlen.symm) * (rays.get idx j : ℚ)|
          ≤ ∑ idx : Fin rays.length, |coeffs.get (idx.cast hlen.symm) * (rays.get idx j : ℚ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _idx : Fin rays.length, (p.factorial : ℚ) := by
            refine Finset.sum_le_sum fun idx _ => ?_
            rw [abs_mul, abs_of_pos (hpc _ (List.get_mem _ _))]
            have hr_le : |(rays.get idx j : ℚ)| ≤ (p.factorial : ℚ) := by
              exact_mod_cast (hvr0 _ (hsub _ (List.get_mem _ _))).2.2 j
            calc coeffs.get (idx.cast hlen.symm) * |(rays.get idx j : ℚ)|
                ≤ 1 * (p.factorial : ℚ) :=
                  mul_le_mul (le_of_lt (hlt1 idx)) hr_le (abs_nonneg _) zero_le_one
              _ = (p.factorial : ℚ) := one_mul _
        _ = (rays.length : ℚ) * (p.factorial : ℚ) := by simp
        _ ≤ (p : ℚ) * (p.factorial : ℚ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hrays_le) (by positivity)
        _ = (p * p.factorial : ℚ) := rfl
    push Not at hlt1
    obtain ⟨s0, hs0_ge1⟩ := hlt1
    let r : Fin p → ℤ := rays.get s0
    have hr_props := hvr0 r (hsub r (List.get_mem _ _))
    have hr_nz : r ≠ 0 := hr_props.1
    have hrow_same_sign : ∀ i : Fin m,
        (0 ≤ ∑ j, (A i j : ℚ) * d j → 0 ≤ ∑ j, (A i j : ℚ) * (r j : ℚ) ∧
          ∑ j, (A i j : ℚ) * (r j : ℚ) ≤ ∑ j, (A i j : ℚ) * d j) ∧
        (∑ j, (A i j : ℚ) * d j < 0 → ∑ j, (A i j : ℚ) * (r j : ℚ) ≤ 0 ∧
          ∑ j, (A i j : ℚ) * d j ≤ ∑ j, (A i j : ℚ) * (r j : ℚ)) := by
      intro i
      have hall_ray : ∀ idx : Fin rays.length,
          0 ≤ (rowSign i : ℚ) * ∑ j, (A i j : ℚ) * (rays.get idx j : ℚ) := fun idx => by
        have hrc := (hvr0 _ (hsub _ (List.get_mem rays idx))).2.1 (finSumFinEquiv (.inl i))
        rw [← hM_inl]
        exact hrc
      have hsum_row : (rowSign i : ℚ) * ∑ j, (A i j : ℚ) * d j =
          ∑ idx : Fin rays.length,
            coeffs.get (idx.cast hlen.symm) *
              ((rowSign i : ℚ) * ∑ j, (A i j : ℚ) * (rays.get idx j : ℚ)) := by
        have hd_eq : ∑ j, (A i j : ℚ) * d j =
            ∑ idx : Fin rays.length,
              coeffs.get (idx.cast hlen.symm) * ∑ j, (A i j : ℚ) * (rays.get idx j : ℚ) := by
          calc ∑ j, (A i j : ℚ) * d j
              = ∑ j, ∑ idx : Fin rays.length,
                  (A i j : ℚ) * (coeffs.get (idx.cast hlen.symm) * (rays.get idx j : ℚ)) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [congrFun hsum j, Finset.sum_apply, Finset.mul_sum]
                refine Finset.sum_congr rfl fun idx _ => by simp [smul_eq_mul]
            _ = ∑ idx : Fin rays.length, ∑ j,
                  (A i j : ℚ) * (coeffs.get (idx.cast hlen.symm) * (rays.get idx j : ℚ)) :=
                Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun idx _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hd_eq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun idx _ => by ring
      have hsingle : (rowSign i : ℚ) * ∑ j, (A i j : ℚ) * (r j : ℚ) ≤
          (rowSign i : ℚ) * ∑ j, (A i j : ℚ) * d j := by
        rw [hsum_row]
        calc (rowSign i : ℚ) * ∑ j, (A i j : ℚ) * (r j : ℚ)
            = 1 * ((rowSign i : ℚ) * ∑ j, (A i j : ℚ) * (rays.get s0 j : ℚ)) := by simp [r]
          _ ≤ coeffs.get (s0.cast hlen.symm) *
                ((rowSign i : ℚ) * ∑ j, (A i j : ℚ) * (rays.get s0 j : ℚ)) :=
              mul_le_mul_of_nonneg_right hs0_ge1 (hall_ray s0)
          _ ≤ _ := Finset.single_le_sum (fun idx _ =>
              mul_nonneg (le_of_lt (hpc _ (List.get_mem _ _))) (hall_ray idx)) (Finset.mem_univ s0)
      constructor
      · intro hge
        have hrs : (rowSign i : ℚ) = 1 := by simp [rowSign, hge]
        have hnonneg := hall_ray s0
        rw [hrs, one_mul] at hnonneg
        rw [hrs, one_mul, one_mul] at hsingle
        exact ⟨hnonneg, hsingle⟩
      · intro hlt
        have hrs : (rowSign i : ℚ) = -1 := by simp [rowSign, not_le.mpr hlt]
        have hnonneg := hall_ray s0
        rw [hrs] at hnonneg hsingle; exact ⟨by linarith, by linarith⟩
    let z'' : Fin p → ℤ := fun j => z' j + r j
    have hz'' : IsLPFeasible A b (fun j => (z'' j : ℚ)) := by
      intro i
      have hlin : ∑ j, (A i j : ℚ) * (z'' j : ℚ) =
          (∑ j, (A i j : ℚ) * (z' j : ℚ)) + (∑ j, (A i j : ℚ) * (r j : ℚ)) := by
        simp only [z'', Int.cast_add, mul_add, Finset.sum_add_distrib]
      have hd_row : ∑ j, (A i j : ℚ) * d j =
          (∑ j, (A i j : ℚ) * xStar j) - (∑ j, (A i j : ℚ) * (z' j : ℚ)) := by
        simp only [d, mul_sub, Finset.sum_sub_distrib]
      rw [hlin]
      by_cases hge : 0 ≤ ∑ j, (A i j : ℚ) * d j
      · linarith [(hrow_same_sign i).1 hge |>.2, hxStar i]
      · linarith [(hrow_same_sign i).2 (lt_of_not_ge hge) |>.1, hz' i]
    let x' : Fin p → ℚ := fun j => xStar j - (r j : ℚ)
    have hx' : IsLPFeasible A b x' := by
      intro i
      have hlin : ∑ j, (A i j : ℚ) * x' j =
          (∑ j, (A i j : ℚ) * xStar j) - (∑ j, (A i j : ℚ) * (r j : ℚ)) := by
        simp only [x', mul_sub, Finset.sum_sub_distrib]
      have hd_row : ∑ j, (A i j : ℚ) * d j =
          (∑ j, (A i j : ℚ) * xStar j) - (∑ j, (A i j : ℚ) * (z' j : ℚ)) := by
        simp only [d, mul_sub, Finset.sum_sub_distrib]
      rw [hlin]
      by_cases hge : 0 ≤ ∑ j, (A i j : ℚ) * d j
      · linarith [(hrow_same_sign i).1 hge |>.1, hxStar i]
      · linarith [(hrow_same_sign i).2 (lt_of_not_ge hge) |>.2, hz' i]
    have hcr_nonneg : 0 ≤ ∑ j : Fin p, c j * r j := by
      have hopt' := hopt x' hx'
      have hlin : ∑ j, (c j : ℚ) * x' j =
          (∑ j, (c j : ℚ) * xStar j) - (∑ j, (c j : ℚ) * (r j : ℚ)) := by
        simp only [x', mul_sub, Finset.sum_sub_distrib]
      rw [hlin] at hopt'
      have hq : (0 : ℚ) ≤ ((∑ j : Fin p, c j * r j : ℤ) : ℚ) := by push_cast; linarith
      exact_mod_cast hq
    have hobj_ge : ∑ j : Fin p, c j * z' j ≤ ∑ j : Fin p, c j * z'' j := by
      have hlin : ∑ j : Fin p, c j * z'' j = (∑ j, c j * z' j) + (∑ j, c j * r j) := by
        simp only [z'', mul_add, Finset.sum_add_distrib]
      linarith
    obtain ⟨N', hN'⟩ := hmeas_nat z''
    have hN'_lt : N' < N := by
      have hcoord : ∀ j : Fin p, |xStar j - (z'' j : ℚ)| = |d j| - |(r j : ℚ)| := by
        intro j
        have hall_col : ∀ idx : Fin rays.length, 0 ≤ (colSign j : ℚ) * (rays.get idx j : ℚ) :=
          fun idx => by
            have hrc := (hvr0 _ (hsub _ (List.get_mem rays idx))).2.1 (finSumFinEquiv (.inr j))
            rw [hM_inr] at hrc
            exact hrc
        have hsum_col : (colSign j : ℚ) * d j =
            ∑ idx : Fin rays.length,
              coeffs.get (idx.cast hlen.symm) * ((colSign j : ℚ) * (rays.get idx j : ℚ)) := by
          rw [congrFun hsum j, Finset.sum_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun idx _ => by simp [smul_eq_mul]; ring
        have hr_le_d : (colSign j : ℚ) * (r j : ℚ) ≤ (colSign j : ℚ) * d j := by
          rw [hsum_col]
          calc (colSign j : ℚ) * (r j : ℚ)
              = 1 * ((colSign j : ℚ) * (rays.get s0 j : ℚ)) := by simp [r]
            _ ≤ coeffs.get (s0.cast hlen.symm) * ((colSign j : ℚ) * (rays.get s0 j : ℚ)) :=
                mul_le_mul_of_nonneg_right hs0_ge1 (hall_col s0)
            _ ≤ _ := Finset.single_le_sum
                (fun idx _ => mul_nonneg (le_of_lt (hpc _ (List.get_mem _ _))) (hall_col idx))
                (Finset.mem_univ s0)
        have hdiff : xStar j - (z'' j : ℚ) = d j - (r j : ℚ) := by
          simp only [z'', d, Int.cast_add]; ring
        rw [hdiff]
        by_cases hdj : 0 ≤ d j
        · have hs : (colSign j : ℚ) = 1 := by simp [colSign, hdj]
          have hr0 := hall_col s0; rw [hs, one_mul] at hr0 hr_le_d
          rw [abs_of_nonneg (by linarith), abs_of_nonneg hdj, abs_of_nonneg hr0]
        · have hs : (colSign j : ℚ) = -1 := by simp [colSign, hdj]
          have hr0 := hall_col s0; rw [hs] at hr0 hr_le_d
          have hdj_lt : d j < 0 := lt_of_not_ge hdj
          rw [abs_of_nonpos (by linarith), abs_of_neg hdj_lt, abs_of_nonpos (by linarith)]; ring
      have hr_sum_pos : 0 < ∑ j : Fin p, (D : ℚ) * |(r j : ℚ)| := by
        obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin p, r j₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact hr_nz (funext hall)
        refine Finset.sum_pos' (fun j _ => by positivity) ⟨j₀, Finset.mem_univ _, ?_⟩
        exact mul_pos (Nat.cast_pos.mpr hD_pos) (abs_pos.mpr (Int.cast_ne_zero.mpr hj₀))
      have hcast_lt : (N' : ℚ) < (N : ℚ) := by
        rw [hN', hN]
        have heq : ∑ j : Fin p, (D : ℚ) * |xStar j - (z'' j : ℚ)| =
            (∑ j : Fin p, (D : ℚ) * |d j|) - (∑ j : Fin p, (D : ℚ) * |(r j : ℚ)|) := by
          simp only [hcoord, mul_sub, Finset.sum_sub_distrib]
        rw [heq]; linarith
      exact_mod_cast hcast_lt
    obtain ⟨zStar, hzStar_feas, hzStar_obj, hzStar_prox⟩ := ih N' hN'_lt z'' hz'' hN'
    exact ⟨zStar, hzStar_feas, hobj_ge.trans hzStar_obj, hzStar_prox⟩

end Proximity

end Papers.arxiv_2111_06267
