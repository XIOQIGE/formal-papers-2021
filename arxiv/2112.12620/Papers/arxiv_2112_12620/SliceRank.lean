module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dion Gijswijt, "Excluding affine
   configurations over a finite field", arXiv:2112.12620, https://arxiv.org/abs/2112.12620, DOI:
   https://doi.org/10.19086/da.91186. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Papers.arxiv_2112_12620.BalancedSystems

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.FieldTheory.Finite.Basic

/-!
# Slice Rank, Croot–Lev–Pach Rank Bound, and Nontrivial Solutions

This module formalizes the polynomial-method and slice-rank foundations under standard Lean
axioms for Dion Gijswijt, *Excluding affine configurations over a finite field*
(`arXiv:2112.12620`):

- Reduced monomial sets `reducedMonomialSet`, counts `reducedMonomialCount`, the Chernoff-type
  infimum base `sliceRankBase`, exponential upper bounds on `reducedMonomialCount`, and strict
  sub-`q` decay `sliceRankBase q δ < q` for `2 ≤ q` and `δ < 1 / 2`.
- Finite-field exponent reduction `exists_reducedMonomial_expansion`, bivariate outer-product
  matrix rank bounds `rank_matrix_of_reduced_bivariate_le`, and the Croot–Lev–Pach matrix rank
  lemma `clp_matrix_rank_le`.
- General `k`-tuple slice rank `HasTupleSliceRankLe`, Tao's diagonal tensor rank lemma
  `card_le_of_diagonal_hasTupleSliceRankLe`, the balanced-system slice-rank upper bound
  `card_le_of_not_hasNontrivialSolutionIn`, the `k ≥ 2m + 1` exponential saving
  `sliceRankBase_div_lt_of_two_mul_add_one_le`, the tensor-power corollary
  `card_le_sliceRankBase_pow_of_not_hasNontrivialSolutionIn`, and the uniform asymptotic bound
  `exists_eps_reducedMonomialCount_lt`.

## Main declarations

- `Papers.arxiv_2112_12620.reducedMonomialSet`,
  `Papers.arxiv_2112_12620.reducedMonomialCount`,
  `Papers.arxiv_2112_12620.sliceRankBase`,
  `Papers.arxiv_2112_12620.reducedMonomialCount_le_sliceRankBase_pow`,
  `Papers.arxiv_2112_12620.sliceRankBase_lt_of_lt_half`: `q`-reduced monomial counts and
  exponential Chernoff bounds.
- `Papers.arxiv_2112_12620.exists_reducedMonomial_expansion`,
  `Papers.arxiv_2112_12620.rank_matrix_of_reduced_bivariate_le`,
  `Papers.arxiv_2112_12620.clp_matrix_rank_le`: finite-field reduced monomial expansion and the
  Croot–Lev–Pach rank bound.
- `Papers.arxiv_2112_12620.IsTupleSlice`,
  `Papers.arxiv_2112_12620.HasTupleSliceRankLe`,
  `Papers.arxiv_2112_12620.card_le_of_diagonal_hasTupleSliceRankLe`: `k`-tuple slice rank and
  Tao's diagonal lemma.
- `Papers.arxiv_2112_12620.card_le_of_not_hasNontrivialSolutionIn`,
  `Papers.arxiv_2112_12620.sliceRankBase_div_lt_of_two_mul_add_one_le`,
  `Papers.arxiv_2112_12620.card_le_sliceRankBase_pow_of_not_hasNontrivialSolutionIn`,
  `Papers.arxiv_2112_12620.exists_eps_reducedMonomialCount_lt`: upper bounds on subsets avoiding
  nontrivial solutions to balanced linear systems and uniform asymptotic monomial-count decay.

## Source correspondence

- Section 1, Lemma 1.1 (lines 133–142): `reducedMonomialSet`, `reducedMonomialCount`,
  `sliceRankBase`, `reducedMonomialCount_le_sliceRankBase_pow`, `sliceRankBase_lt_of_lt_half`.
- Section 1, Theorem 1.2 (lines 145–152): `IsTupleSlice`,
  `HasTupleSliceRankLe`, `card_le_of_diagonal_hasTupleSliceRankLe`,
  `card_le_of_not_hasNontrivialSolutionIn`, `sliceRankBase_div_lt_of_two_mul_add_one_le`,
  `card_le_sliceRankBase_pow_of_not_hasNontrivialSolutionIn`.
- Section 2, Croot–Lev–Pach Lemma (lines 263–283): `exists_reducedMonomial_expansion`,
  `rank_matrix_of_reduced_bivariate_le`, `clp_matrix_rank_le`.
- Section 5, asymptotic monomial-count bound (line 920): `exists_eps_reducedMonomialCount_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_12620

open Function
open scoped Matrix

/-! ### 1. Reduced Monomial Sets, Counts, and Chernoff Base -/

/-- The finite set of `q`-reduced multi-indices `α : Fin n → Fin q` whose coordinate sum
`∑ i, α i` is at most `d : ℝ`. -/
noncomputable def reducedMonomialSet (q n : ℕ) (d : ℝ) : Finset (Fin n → Fin q) :=
  @Finset.filter (Fin n → Fin q)
    (fun α : Fin n → Fin q ↦ ((∑ i : Fin n, (α i : ℕ) : ℕ) : ℝ) ≤ d)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `reducedMonomialSet`. -/
theorem reducedMonomialSet_def (q n : ℕ) (d : ℝ) :
    reducedMonomialSet q n d =
      @Finset.filter (Fin n → Fin q)
        (fun α : Fin n → Fin q ↦ ((∑ i : Fin n, (α i : ℕ) : ℕ) : ℝ) ≤ d)
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `reducedMonomialSet q n d`. -/
@[simp, grind =]
theorem mem_reducedMonomialSet_iff {q n : ℕ} {d : ℝ} {α : Fin n → Fin q} :
    α ∈ reducedMonomialSet q n d ↔ ((∑ i : Fin n, (α i : ℕ) : ℕ) : ℝ) ≤ d := by
  classical
  simp [reducedMonomialSet]

/-- Monotonicity of `reducedMonomialSet q n` in the degree bound `d`. -/
theorem reducedMonomialSet_mono (q n : ℕ) {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂) :
    reducedMonomialSet q n d₁ ⊆ reducedMonomialSet q n d₂ := by
  intro α hα
  exact mem_reducedMonomialSet_iff.mpr ((mem_reducedMonomialSet_iff.mp hα).trans hd)

/-- The number `m_{q, n, d}` of `q`-reduced monomials in `n` variables of total degree at most
`d : ℝ`. -/
noncomputable def reducedMonomialCount (q n : ℕ) (d : ℝ) : ℕ :=
  (reducedMonomialSet q n d).card

/-- Definitional unfolding of `reducedMonomialCount`. -/
theorem reducedMonomialCount_def (q n : ℕ) (d : ℝ) :
    reducedMonomialCount q n d = (reducedMonomialSet q n d).card := rfl

/-- Monotonicity of `reducedMonomialCount q n` in the degree bound `d`. -/
theorem reducedMonomialCount_mono (q n : ℕ) {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂) :
    reducedMonomialCount q n d₁ ≤ reducedMonomialCount q n d₂ :=
  Finset.card_le_card (reducedMonomialSet_mono q n hd)

/-- In dimension `0`, `reducedMonomialCount q 0 d` equals `1` if `0 ≤ d` and `0` otherwise. -/
@[simp]
theorem reducedMonomialCount_zero_dim (q : ℕ) (d : ℝ) :
    reducedMonomialCount q 0 d = if 0 ≤ d then 1 else 0 := by
  rw [reducedMonomialCount_def, reducedMonomialSet_def]
  split_ifs with hd
  · have hset :
        @Finset.filter (Fin 0 → Fin q)
          (fun α : Fin 0 → Fin q ↦ ((∑ i : Fin 0, (α i : ℕ) : ℕ) : ℝ) ≤ d)
          (Classical.decPred _) Finset.univ = Finset.univ :=
      Finset.filter_eq_self.mpr fun _ _ ↦ by simp [hd]
    rw [hset]
    simp
  · have hset :
        @Finset.filter (Fin 0 → Fin q)
          (fun α : Fin 0 → Fin q ↦ ((∑ i : Fin 0, (α i : ℕ) : ℕ) : ℝ) ≤ d)
          (Classical.decPred _) Finset.univ = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun _ _ ↦ by simp [hd]
    rw [hset, Finset.card_empty]

/-- When `d < 0`, no multi-index has degree at most `d`, so `reducedMonomialCount q n d = 0`. -/
theorem reducedMonomialCount_eq_zero_of_lt_zero (q n : ℕ) {d : ℝ} (hd : d < 0) :
    reducedMonomialCount q n d = 0 := by
  rw [reducedMonomialCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro α hα
  have hle := mem_reducedMonomialSet_iff.mp hα
  have hnn : (0 : ℝ) ≤ ((∑ i : Fin n, (α i : ℕ) : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

/-- When `1 ≤ q` and `0 ≤ d`, the zero multi-index belongs to `reducedMonomialSet q n d`, so
`0 < reducedMonomialCount q n d`. -/
theorem reducedMonomialCount_pos {q : ℕ} (hq : 1 ≤ q) (n : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    0 < reducedMonomialCount q n d := by
  rw [reducedMonomialCount_def, Finset.card_pos]
  refine ⟨fun _ ↦ ⟨0, hq⟩, mem_reducedMonomialSet_iff.mpr ?_⟩
  simpa using hd

/-- `reducedMonomialCount q n d` is at most the ambient cardinality `q ^ n`. -/
theorem reducedMonomialCount_le_pow (q n : ℕ) (d : ℝ) :
    reducedMonomialCount q n d ≤ q ^ n := by
  calc reducedMonomialCount q n d
      ≤ (Finset.univ : Finset (Fin n → Fin q)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = q ^ n := by simp

private noncomputable def chernoffFun (q : ℕ) (δ t : ℝ) : ℝ :=
  (∑ j ∈ Finset.range q, t ^ j) * t ^ (-δ * ((q : ℝ) - 1))

private lemma chernoffFun_nonneg (q : ℕ) (δ : ℝ) {t : ℝ} (ht : 0 < t) :
    0 ≤ chernoffFun q δ t := by
  refine mul_nonneg ?_ (Real.rpow_nonneg ht.le _)
  exact Finset.sum_nonneg fun j _ ↦ pow_nonneg ht.le j

private lemma chernoffFun_one (q : ℕ) (δ : ℝ) :
    chernoffFun q δ 1 = (q : ℝ) := by
  simp [chernoffFun]

private lemma bddBelow_chernoffFun_Ioc (q : ℕ) (δ : ℝ) :
    BddBelow (chernoffFun q δ '' Set.Ioc 0 1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact chernoffFun_nonneg q δ ht.1

/-- The Chernoff-type base `c_{q, δ} = inf_{0 < t ≤ 1} (∑_{j < q} t^j) · t^{-δ (q - 1)}`
governing the exponential growth of `q`-reduced monomials of relative degree `δ`. -/
noncomputable def sliceRankBase (q : ℕ) (δ : ℝ) : ℝ :=
  sInf ((fun t : ℝ ↦ (∑ j ∈ Finset.range q, t ^ j) * t ^ (-δ * ((q : ℝ) - 1))) '' Set.Ioc 0 1)

/-- Definitional unfolding of `sliceRankBase`. -/
theorem sliceRankBase_def (q : ℕ) (δ : ℝ) :
    sliceRankBase q δ =
      sInf ((fun t : ℝ ↦ (∑ j ∈ Finset.range q, t ^ j) * t ^ (-δ * ((q : ℝ) - 1))) ''
        Set.Ioc 0 1) := rfl

/-- Pointwise upper bound on `sliceRankBase q δ` at any test parameter `t ∈ (0, 1]`. -/
theorem sliceRankBase_le_of_mem_Ioc (q : ℕ) (δ : ℝ) {t : ℝ} (ht : t ∈ Set.Ioc 0 1) :
    sliceRankBase q δ ≤ (∑ j ∈ Finset.range q, t ^ j) * t ^ (-δ * ((q : ℝ) - 1)) :=
  csInf_le (bddBelow_chernoffFun_Ioc q δ) ⟨t, ht, rfl⟩

/-- `sliceRankBase q δ` is always nonnegative. -/
theorem sliceRankBase_nonneg (q : ℕ) (δ : ℝ) : 0 ≤ sliceRankBase q δ := by
  refine le_csInf ⟨chernoffFun q δ 1, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact chernoffFun_nonneg q δ ht.1

/-- Evaluating the infimum at `t = 1` shows `sliceRankBase q δ ≤ q`. -/
theorem sliceRankBase_le_card (q : ℕ) (δ : ℝ) : sliceRankBase q δ ≤ (q : ℝ) := by
  have h1 := sliceRankBase_le_of_mem_Ioc q δ (t := 1) ⟨zero_lt_one, le_rfl⟩
  simpa using h1

/-- When `1 ≤ q` and `0 ≤ δ`, every `t ∈ (0, 1]` satisfies `(∑_{j < q} t^j) · t^{-δ (q - 1)} ≥ 1`,
so `1 ≤ sliceRankBase q δ`. -/
theorem one_le_sliceRankBase {q : ℕ} {δ : ℝ} (hq : 1 ≤ q) (hδ : 0 ≤ δ) :
    1 ≤ sliceRankBase q δ := by
  refine le_csInf ⟨chernoffFun q δ 1, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  have hsum : 1 ≤ ∑ j ∈ Finset.range q, t ^ j := by
    have h0 : 0 ∈ Finset.range q := Finset.mem_range.mpr hq
    calc (1 : ℝ) = t ^ 0 := (pow_zero t).symm
      _ ≤ ∑ j ∈ Finset.range q, t ^ j :=
        Finset.single_le_sum (fun j _ ↦ pow_nonneg ht.1.le j) h0
  have hexp : -δ * ((q : ℝ) - 1) ≤ 0 := by
    have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hq)
    nlinarith
  have hrpow : 1 ≤ t ^ (-δ * ((q : ℝ) - 1)) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 hexp
  exact one_le_mul_of_one_le_of_one_le hsum hrpow

/-- When `1 ≤ q` and `0 ≤ δ`, `sliceRankBase q δ` is strictly positive. -/
theorem sliceRankBase_pos {q : ℕ} {δ : ℝ} (hq : 1 ≤ q) (hδ : 0 ≤ δ) :
    0 < sliceRankBase q δ :=
  lt_of_lt_of_le zero_lt_one (one_le_sliceRankBase hq hδ)

private lemma sum_pow_sum_fin_eq_pow (q n : ℕ) (t : ℝ) :
    (∑ α : Fin n → Fin q, t ^ (∑ i : Fin n, (α i : ℕ))) =
      (∑ j ∈ Finset.range q, t ^ j) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e : Fin q × (Fin n → Fin q) ≃ (Fin (n + 1) → Fin q) :=
      Fin.consEquiv (fun _ ↦ Fin q)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hstep : ∀ a : Fin q,
        (∑ β : Fin n → Fin q, t ^ (∑ i : Fin (n + 1), (e (a, β) i : ℕ))) =
          t ^ (a : ℕ) * (∑ j ∈ Finset.range q, t ^ j) ^ n := fun a ↦ by
      have h1 : ∀ β : Fin n → Fin q,
          t ^ (∑ i : Fin (n + 1), (e (a, β) i : ℕ)) =
            t ^ (a : ℕ) * t ^ (∑ i : Fin n, (β i : ℕ)) := fun β ↦ by
        rw [Fin.sum_univ_succ]
        change t ^ ((a : ℕ) + ∑ i : Fin n, (β i : ℕ)) = _
        rw [pow_add]
      simp_rw [h1, ← Finset.mul_sum, ih]
    simp_rw [hstep, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j ↦ t ^ j) q, pow_succ']

private lemma reducedMonomialCount_le_chernoffFun_pow (q n : ℕ) (δ : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioc 0 1) :
    (reducedMonomialCount q n (δ * ((q : ℝ) - 1) * (n : ℝ)) : ℝ) ≤ chernoffFun q δ t ^ n := by
  let d : ℝ := δ * ((q : ℝ) - 1) * (n : ℝ)
  have hterm : ∀ α ∈ reducedMonomialSet q n d,
      (1 : ℝ) ≤ t ^ (∑ i : Fin n, (α i : ℕ)) * t ^ (-d) := by
    intro α hα
    have hdeg : ((∑ i : Fin n, (α i : ℕ) : ℕ) : ℝ) ≤ d := mem_reducedMonomialSet_iff.mp hα
    have h1 : t ^ d ≤ t ^ (((∑ i : Fin n, (α i : ℕ) : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 hdeg
    rw [Real.rpow_natCast] at h1
    have htd_pos : 0 < t ^ (-d) := Real.rpow_pos_of_pos ht.1 (-d)
    have hprod : t ^ d * t ^ (-d) = 1 := by
      rw [← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero]
    calc (1 : ℝ) = t ^ d * t ^ (-d) := hprod.symm
      _ ≤ t ^ (∑ i : Fin n, (α i : ℕ)) * t ^ (-d) :=
        mul_le_mul_of_nonneg_right h1 htd_pos.le
  have hsum_sub :
      (reducedMonomialCount q n d : ℝ) ≤
        (∑ α : Fin n → Fin q, t ^ (∑ i : Fin n, (α i : ℕ))) * t ^ (-d) := by
    classical
    have hcard : (reducedMonomialCount q n d : ℝ) =
        ∑ _α ∈ reducedMonomialSet q n d, (1 : ℝ) := by
      simp [reducedMonomialCount]
    rw [hcard, Finset.sum_mul]
    calc ∑ α ∈ reducedMonomialSet q n d, (1 : ℝ)
        ≤ ∑ α ∈ reducedMonomialSet q n d, t ^ (∑ i : Fin n, (α i : ℕ)) * t ^ (-d) :=
          Finset.sum_le_sum hterm
      _ = ∑ α : Fin n → Fin q,
            if ((∑ i : Fin n, (α i : ℕ) : ℕ) : ℝ) ≤ d
            then t ^ (∑ i : Fin n, (α i : ℕ)) * t ^ (-d) else 0 := by
          rw [reducedMonomialSet_def, Finset.sum_filter]
      _ ≤ ∑ α : Fin n → Fin q, t ^ (∑ i : Fin n, (α i : ℕ)) * t ^ (-d) :=
          Finset.sum_le_sum fun α _ ↦ by
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (pow_nonneg ht.1.le _) (Real.rpow_nonneg ht.1.le _)
  have hprod_sum := sum_pow_sum_fin_eq_pow q n t
  have hrpow_pow : t ^ (-d) = (t ^ (-δ * ((q : ℝ) - 1))) ^ n := by
    have hexp : -d = (-δ * ((q : ℝ) - 1)) * (n : ℝ) := by dsimp [d]; ring
    rw [hexp, Real.rpow_mul ht.1.le, Real.rpow_natCast]
  calc (reducedMonomialCount q n d : ℝ)
      ≤ (∑ α : Fin n → Fin q, t ^ (∑ i : Fin n, (α i : ℕ))) * t ^ (-d) := hsum_sub
    _ = (∑ j ∈ Finset.range q, t ^ j) ^ n * (t ^ (-δ * ((q : ℝ) - 1))) ^ n := by
        rw [hprod_sum, hrpow_pow]
    _ = chernoffFun q δ t ^ n := by rw [← mul_pow]; rfl

/-- Exponential Chernoff bound on reduced monomial counts: for all `q, n : ℕ` and `δ : ℝ`,
`m_{q, n, δ (q - 1) n} ≤ c_{q, δ}^n`. -/
theorem reducedMonomialCount_le_sliceRankBase_pow (q n : ℕ) (δ : ℝ) :
    (reducedMonomialCount q n (δ * ((q : ℝ) - 1) * (n : ℝ)) : ℝ) ≤ sliceRankBase q δ ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let M : ℝ := (reducedMonomialCount q n (δ * ((q : ℝ) - 1) * (n : ℝ)) : ℝ)
    have hM_nn : 0 ≤ M := Nat.cast_nonneg _
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hroot_le : M ^ (1 / (n : ℝ)) ≤ sliceRankBase q δ := by
      refine le_csInf ⟨chernoffFun q δ 1, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      have hpow := reducedMonomialCount_le_chernoffFun_pow q n δ ht
      have hc_nn : 0 ≤ chernoffFun q δ t := chernoffFun_nonneg q δ ht.1
      calc M ^ (1 / (n : ℝ))
          ≤ (chernoffFun q δ t ^ n) ^ (1 / (n : ℝ)) :=
            Real.rpow_le_rpow hM_nn hpow (by positivity)
        _ = chernoffFun q δ t := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hc_nn, mul_one_div_cancel hn_ne,
              Real.rpow_one]
    have hM_eq : (M ^ (1 / (n : ℝ))) ^ n = M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM_nn, one_div_mul_cancel hn_ne, Real.rpow_one]
    calc M = (M ^ (1 / (n : ℝ))) ^ n := hM_eq.symm
      _ ≤ sliceRankBase q δ ^ n := pow_le_pow_left₀ (Real.rpow_nonneg hM_nn _) hroot_le n

private lemma sum_range_cast_real (q : ℕ) :
    (∑ j ∈ Finset.range q, (j : ℝ)) = (q : ℝ) * ((q : ℝ) - 1) / 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma hasDerivAt_sum_pow_one (q : ℕ) :
    HasDerivAt (fun t : ℝ ↦ ∑ j ∈ Finset.range q, t ^ j)
      ((q : ℝ) * ((q : ℝ) - 1) / 2) 1 := by
  have h : HasDerivAt (fun t : ℝ ↦ ∑ j ∈ Finset.range q, t ^ j)
      (∑ j ∈ Finset.range q, (j : ℝ) * (1 : ℝ) ^ (j - 1)) 1 := by
    simpa using HasDerivAt.fun_sum (u := Finset.range q)
      (A := fun j (t : ℝ) ↦ t ^ j) (fun j _ ↦ hasDerivAt_pow j (1 : ℝ))
  have hsimp : (∑ j ∈ Finset.range q, (j : ℝ) * (1 : ℝ) ^ (j - 1)) =
      (q : ℝ) * ((q : ℝ) - 1) / 2 := by
    simp [sum_range_cast_real]
  rwa [hsimp] at h

/-- Strict sub-`q` bound on the Chernoff base: whenever `2 ≤ q` and `δ < 1 / 2`,
`sliceRankBase q δ < q`. -/
theorem sliceRankBase_lt_of_lt_half {q : ℕ} {δ : ℝ} (hq : 2 ≤ q) (hδ : δ < 1 / 2) :
    sliceRankBase q δ < (q : ℝ) := by
  let r : ℝ := -δ * ((q : ℝ) - 1)
  have hd1 : HasDerivAt (fun t : ℝ ↦ ∑ j ∈ Finset.range q, t ^ j)
      ((q : ℝ) * ((q : ℝ) - 1) / 2) 1 := hasDerivAt_sum_pow_one q
  have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ r) r 1 := by
    simpa using Real.hasDerivAt_rpow_const (p := r) (x := 1) (Or.inl one_ne_zero)
  have hsum1 : (∑ j ∈ Finset.range q, (1 : ℝ) ^ j) = (q : ℝ) := by simp
  have hrpow1 : (1 : ℝ) ^ r = 1 := Real.one_rpow r
  have hderiv : HasDerivAt (chernoffFun q δ)
      (((q : ℝ) * ((q : ℝ) - 1) / 2) * 1 + (q : ℝ) * r) 1 := by
    refine (hd1.fun_mul hd2).congr_deriv ?_
    rw [hsum1, hrpow1]
  have hL_pos : 0 < ((q : ℝ) * ((q : ℝ) - 1) / 2) * 1 + (q : ℝ) * r := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
    have hfac : ((q : ℝ) * ((q : ℝ) - 1) / 2) * 1 + (q : ℝ) * r =
        (q : ℝ) * ((q : ℝ) - 1) * (1 / 2 - δ) := by simp [r]; ring
    rw [hfac]
    have h1 : 0 < (q : ℝ) := by linarith
    have h2 : 0 < (q : ℝ) - 1 := by linarith
    have h3 : 0 < 1 / 2 - δ := by linarith
    positivity
  have htend := hderiv.tendsto_slope_zero
  have hev : ∀ᶠ h : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
      0 < h⁻¹ • (chernoffFun q δ (1 + h) - chernoffFun q δ 1) :=
    (tendsto_order.mp htend).1 0 hL_pos
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨ε, hε_pos, hball⟩ := hev
  let η : ℝ := min (ε / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hε_pos) (by norm_num)
  have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
  have hη_lt_ε : η < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
  have hdist : (-η) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hη_pos]
    exact hη_lt_ε
  have hne : (-η) ≠ 0 := neg_ne_zero.mpr hη_pos.ne'
  have hslope_pos : 0 < (-η)⁻¹ * (chernoffFun q δ (1 + -η) - chernoffFun q δ 1) := by
    simpa [smul_eq_mul] using hball ⟨hdist, hne⟩
  have hinv_neg : (-η)⁻¹ < 0 := inv_lt_zero.mpr (neg_lt_zero.mpr hη_pos)
  have hdiff_neg : chernoffFun q δ (1 - η) - chernoffFun q δ 1 < 0 := by
    by_contra hge
    push Not at hge
    have hle : (-η)⁻¹ * (chernoffFun q δ (1 + -η) - chernoffFun q δ 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hinv_neg.le (by simpa [sub_eq_add_neg] using hge)
    linarith
  have ht_mem : 1 - η ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  calc sliceRankBase q δ
      ≤ chernoffFun q δ (1 - η) := sliceRankBase_le_of_mem_Ioc q δ ht_mem
    _ < chernoffFun q δ 1 := sub_lt_zero.mp hdiff_neg
    _ = (q : ℝ) := chernoffFun_one q δ

/-- Combined interval bound for `sliceRankBase`: for `2 ≤ q` and `0 ≤ δ < 1 / 2`,
`sliceRankBase q δ ∈ [1, q)`. -/
theorem sliceRankBase_mem_Ico_of_lt_half {q : ℕ} {δ : ℝ} (hq : 2 ≤ q) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1 / 2) :
    sliceRankBase q δ ∈ Set.Ico (1 : ℝ) (q : ℝ) :=
  ⟨one_le_sliceRankBase (by omega) hδ0, sliceRankBase_lt_of_lt_half hq hδ1⟩

/-! ### 2. Reduced Multivariate Polynomial Expansion and Croot–Lev–Pach Lemma -/

private def redExp (q e : ℕ) (hq : 2 ≤ q) : Fin q :=
  if e = 0 then ⟨0, by omega⟩
  else ⟨(e - 1) % (q - 1) + 1, by
    have := Nat.mod_lt (e - 1) (by omega : 0 < q - 1)
    omega⟩

private lemma redExp_le (q e : ℕ) (hq : 2 ≤ q) : (redExp q e hq : ℕ) ≤ e := by
  unfold redExp
  split_ifs with he
  · simp
  · dsimp
    have hle := Nat.mod_le (e - 1) (q - 1)
    omega

private lemma pow_eq_pow_redExp {F : Type*} [Field F] [Fintype F] (a : F) (e : ℕ) :
    a ^ e = a ^ (redExp (Fintype.card F) e Fintype.one_lt_card : ℕ) := by
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  change a ^ e = a ^ (redExp q e hq : ℕ)
  unfold redExp
  split_ifs with he
  · subst he; rfl
  · dsimp
    by_cases ha : a = 0
    · subst ha
      rw [zero_pow he, zero_pow (by omega)]
    · have hdiv := Nat.div_add_mod (e - 1) (q - 1)
      have he_eq : e = (q - 1) * ((e - 1) / (q - 1)) + ((e - 1) % (q - 1) + 1) := by omega
      conv_lhs => rw [he_eq]
      rw [pow_add, pow_mul, FiniteField.pow_card_sub_one_eq_one a ha, one_pow, one_mul]

/-- Every multivariate polynomial `P : MvPolynomial σ F` of total degree at most `D` over a finite
field `F` admits a `q`-reduced monomial representation (`q = Fintype.card F`) whose support lies on
multi-indices of coordinate sum at most `D` and which agrees with `MvPolynomial.eval · P` on all of
`σ → F`. -/
theorem exists_reducedMonomial_expansion {F σ : Type*} [Field F] [Fintype F] [Fintype σ]
    [DecidableEq σ] (P : MvPolynomial σ F) {D : ℕ} (hdeg : P.totalDegree ≤ D) :
    ∃ c : (σ → Fin (Fintype.card F)) → F,
      (∀ α : σ → Fin (Fintype.card F), D < ∑ v : σ, (α v : ℕ) → c α = 0) ∧
      ∀ x : σ → F,
        MvPolynomial.eval x P =
          ∑ α : σ → Fin (Fintype.card F), c α * ∏ v : σ, x v ^ (α v : ℕ) := by
  classical
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  let ρ : (σ →₀ ℕ) → (σ → Fin q) := fun m v ↦ redExp q (m v) hq
  let c : (σ → Fin q) → F := fun α ↦ ∑ m ∈ P.support.filter (fun m ↦ ρ m = α), P.coeff m
  refine ⟨c, fun α hα ↦ ?_, fun x ↦ ?_⟩
  · refine Finset.sum_eq_zero fun m hm ↦ ?_
    obtain ⟨hmP, hρm⟩ := Finset.mem_filter.mp hm
    have hle1 : (∑ v : σ, (α v : ℕ)) ≤ ∑ v : σ, m v := by
      rw [← hρm]
      exact Finset.sum_le_sum fun v _ ↦ redExp_le q (m v) hq
    have hle2 : (∑ v : σ, m v) ≤ D := by
      have hfinsupp : (m.sum fun _ e ↦ e) = ∑ v : σ, m v :=
        Finsupp.sum_fintype m _ (fun _ ↦ rfl)
      exact hfinsupp ▸ (MvPolynomial.le_totalDegree hmP).trans hdeg
    omega
  · rw [MvPolynomial.eval_eq]
    have hterm : ∀ m ∈ P.support,
        P.coeff m * (∏ v ∈ m.support, x v ^ m v) =
          P.coeff m * ∏ v : σ, x v ^ (ρ m v : ℕ) := by
      intro m _
      congr 1
      have hsupp : (∏ v ∈ m.support, x v ^ m v) = ∏ v : σ, x v ^ m v := by
        refine Finset.prod_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
        rw [Finsupp.notMem_support_iff.mp hv, pow_zero]
      rw [hsupp]
      exact Finset.prod_congr rfl fun v _ ↦ pow_eq_pow_redExp (x v) (m v)
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_fiberwise_of_maps_to
      (g := ρ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hpull : ∀ m ∈ P.support.filter (fun m ↦ ρ m = α),
        P.coeff m * (∏ v : σ, x v ^ (ρ m v : ℕ)) =
          P.coeff m * ∏ v : σ, x v ^ (α v : ℕ) := by
      intro m hm
      rw [(Finset.mem_filter.mp hm).2]
    rw [Finset.sum_congr rfl hpull, ← Finset.sum_mul]

private lemma matrix_rank_add_le {I J F : Type*} [Field F] [Fintype J]
    (A B : Matrix I J F) : (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  have hle : LinearMap.range (A.mulVecLin + B.mulVecLin) ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono := Submodule.finrank_mono hle
  omega

private lemma matrix_rank_sum_le {I J F α : Type*} [Field F] [Fintype J]
    (s : Finset α) (M : α → Matrix I J F) :
    (∑ a ∈ s, M a).rank ≤ ∑ a ∈ s, (M a).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (matrix_rank_add_le (M a) (∑ b ∈ s, M b)).trans (Nat.add_le_add_left ih _)

private lemma matrix_rank_outerProd_le_one {I J F : Type*} [Field F] [Fintype J]
    (u : I → F) (v : J → F) :
    (Matrix.of fun (x : I) (y : J) ↦ u x * v y).rank ≤ 1 := by
  let M : Matrix I J F := Matrix.of fun x y ↦ u x * v y
  have hle : LinearMap.range M.mulVecLin ≤ Submodule.span F {u} := by
    rintro _ ⟨w, rfl⟩
    have heq : M.mulVecLin w = (∑ y : J, v y * w y) • u := by
      ext x
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
  exact (Submodule.finrank_mono hle).trans (finrank_span_le_card ({u} : Set (I → F)) |>.trans
    (by simp))

/-- Rank bound for any matrix defined by a `q`-reduced bivariate polynomial expansion of total
degree at most `d`: if `c α β = 0` whenever `|α| + |β| > d`, then the `I × J` matrix
`(x, y) ↦ ∑_{α, β} c α β (φ x)^α (ψ y)^β` has rank at most
`2 · reducedMonomialCount |F| N (d / 2)`. -/
theorem rank_matrix_of_reduced_bivariate_le {F I J : Type*} [Field F] [Fintype F]
    [Fintype J] {N : ℕ} (φ : I → (Fin N → F)) (ψ : J → (Fin N → F)) (d : ℝ)
    (c : (Fin N → Fin (Fintype.card F)) → (Fin N → Fin (Fintype.card F)) → F)
    (hc : ∀ α β : Fin N → Fin (Fintype.card F),
      d < ((∑ i : Fin N, (α i : ℕ) + ∑ i : Fin N, (β i : ℕ) : ℕ) : ℝ) → c α β = 0) :
    (Matrix.of fun (x : I) (y : J) ↦
      ∑ α : Fin N → Fin (Fintype.card F), ∑ β : Fin N → Fin (Fintype.card F),
        c α β * (∏ i : Fin N, φ x i ^ (α i : ℕ)) * (∏ i : Fin N, ψ y i ^ (β i : ℕ))).rank ≤
      2 * reducedMonomialCount (Fintype.card F) N (d / 2) := by
  classical
  let q := Fintype.card F
  let Low : Finset (Fin N → Fin q) := reducedMonomialSet q N (d / 2)
  let U : (Fin N → Fin q) → I → F := fun α x ↦ ∏ i : Fin N, φ x i ^ (α i : ℕ)
  let V : (Fin N → Fin q) → J → F := fun β y ↦ ∏ i : Fin N, ψ y i ^ (β i : ℕ)
  let M₁ : (Fin N → Fin q) → Matrix I J F := fun α ↦
    Matrix.of fun x y ↦ U α x * (∑ β : Fin N → Fin q, c α β * V β y)
  let M₂ : (Fin N → Fin q) → Matrix I J F := fun β ↦
    Matrix.of fun x y ↦ (∑ α ∈ Finset.univ \ Low, c α β * U α x) * V β y
  have hdecomp :
      (Matrix.of fun (x : I) (y : J) ↦
        ∑ α : Fin N → Fin q, ∑ β : Fin N → Fin q, c α β * U α x * V β y) =
        (∑ α ∈ Low, M₁ α) + (∑ β ∈ Low, M₂ β) := by
    ext x y
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply, M₁, M₂]
    rw [← Finset.sum_sdiff (Finset.subset_univ Low), add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ ↦ by ring
    · have hhigh : ∀ α ∈ Finset.univ \ Low,
          (∑ β : Fin N → Fin q, c α β * U α x * V β y) =
            ∑ β ∈ Low, c α β * U α x * V β y := by
        intro α hα
        have hα_not : ¬ ((∑ i : Fin N, (α i : ℕ) : ℕ) : ℝ) ≤ d / 2 :=
          mem_reducedMonomialSet_iff.not.mp (Finset.mem_sdiff.mp hα).2
        refine (Finset.sum_subset (Finset.subset_univ Low) fun β _ hβ ↦ ?_).symm
        have hβ_not : ¬ ((∑ i : Fin N, (β i : ℕ) : ℕ) : ℝ) ≤ d / 2 :=
          mem_reducedMonomialSet_iff.not.mp hβ
        have hgt : d < ((∑ i : Fin N, (α i : ℕ) + ∑ i : Fin N, (β i : ℕ) : ℕ) : ℝ) := by
          rw [Nat.cast_add]; linarith
        rw [hc α β hgt, zero_mul, zero_mul]
      rw [Finset.sum_congr rfl hhigh, Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.sum_mul]
  rw [hdecomp]
  have hr₁ : (∑ α ∈ Low, M₁ α).rank ≤ Low.card := by
    calc (∑ α ∈ Low, M₁ α).rank
        ≤ ∑ α ∈ Low, (M₁ α).rank := matrix_rank_sum_le Low M₁
      _ ≤ ∑ _α ∈ Low, 1 := Finset.sum_le_sum fun α _ ↦ matrix_rank_outerProd_le_one _ _
      _ = Low.card := by simp
  have hr₂ : (∑ β ∈ Low, M₂ β).rank ≤ Low.card := by
    calc (∑ β ∈ Low, M₂ β).rank
        ≤ ∑ β ∈ Low, (M₂ β).rank := matrix_rank_sum_le Low M₂
      _ ≤ ∑ _β ∈ Low, 1 := Finset.sum_le_sum fun β _ ↦ matrix_rank_outerProd_le_one _ _
      _ = Low.card := by simp
  calc ((∑ α ∈ Low, M₁ α) + (∑ β ∈ Low, M₂ β)).rank
      ≤ (∑ α ∈ Low, M₁ α).rank + (∑ β ∈ Low, M₂ β).rank := matrix_rank_add_le _ _
    _ ≤ Low.card + Low.card := Nat.add_le_add hr₁ hr₂
    _ = 2 * reducedMonomialCount q N (d / 2) := by rw [← two_mul]; rfl

/-- Croot–Lev–Pach matrix rank bound: for any `q`-reduced polynomial
`f : MvPolynomial (Fin n ⊕ Fin n) F` (`q = Fintype.card F`) of total degree at most `d : ℝ`, the
`F^n × F^n` evaluation matrix `(a, b) ↦ f(a, b)` has rank at most
`2 · reducedMonomialCount |F| n (d / 2)`. -/
theorem clp_matrix_rank_le {F : Type*} [Field F] [Fintype F] (n : ℕ) (d : ℝ)
    (f : MvPolynomial (Fin n ⊕ Fin n) F)
    (hdeg_var : ∀ v : Fin n ⊕ Fin n, f.degreeOf v ≤ Fintype.card F - 1)
    (hdeg_tot : (f.totalDegree : ℝ) ≤ d) :
    (Matrix.of fun a b : Fin n → F ↦ MvPolynomial.eval (Sum.elim a b) f).rank ≤
      2 * reducedMonomialCount (Fintype.card F) n (d / 2) := by
  classical
  let q := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos
  let monOf : (Fin n → Fin q) → (Fin n → Fin q) → ((Fin n ⊕ Fin n) →₀ ℕ) :=
    fun α β ↦ Finsupp.equivFunOnFinite.symm
      (Sum.elim (fun i ↦ (α i : ℕ)) (fun i ↦ (β i : ℕ)))
  let c : (Fin n → Fin q) → (Fin n → Fin q) → F := fun α β ↦ f.coeff (monOf α β)
  have hc : ∀ α β : Fin n → Fin q,
      d < ((∑ i : Fin n, (α i : ℕ) + ∑ i : Fin n, (β i : ℕ) : ℕ) : ℝ) → c α β = 0 := by
    intro α β hgt
    by_contra hne
    have hmem : monOf α β ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
    have htot := MvPolynomial.le_totalDegree hmem
    have hsum : ((monOf α β).sum fun _ e ↦ e) =
        ∑ i : Fin n, (α i : ℕ) + ∑ i : Fin n, (β i : ℕ) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
      rfl
    have hle : ((∑ i : Fin n, (α i : ℕ) + ∑ i : Fin n, (β i : ℕ) : ℕ) : ℝ) ≤ d :=
      (Nat.cast_le.mpr (hsum ▸ htot)).trans hdeg_tot
    linarith
  have heval : ∀ a b : Fin n → F,
      MvPolynomial.eval (Sum.elim a b) f =
        ∑ α : Fin n → Fin q, ∑ β : Fin n → Fin q,
          c α β * (∏ i : Fin n, a i ^ (α i : ℕ)) * (∏ i : Fin n, b i ^ (β i : ℕ)) := by
    intro a b
    rw [MvPolynomial.eval_eq]
    let emb : (Fin n → Fin q) × (Fin n → Fin q) ↪ ((Fin n ⊕ Fin n) →₀ ℕ) :=
      { toFun := fun p ↦ monOf p.1 p.2
        inj' := by
          rintro ⟨α₁, β₁⟩ ⟨α₂, β₂⟩ heq
          have hfn := congr_arg Finsupp.equivFunOnFinite heq
          simp only [monOf, Equiv.apply_symm_apply] at hfn
          ext i
          · exact congr_fun hfn (Sum.inl i)
          · exact congr_fun hfn (Sum.inr i) }
    have hsub : f.support ⊆ Finset.univ.map emb := by
      intro m hm
      have hlt : ∀ v : Fin n ⊕ Fin n, m v < q := fun v ↦
        Nat.lt_of_le_of_lt ((MvPolynomial.degreeOf_le_iff.mp (hdeg_var v)) m hm)
          (Nat.sub_lt hq_pos zero_lt_one)
      refine Finset.mem_map.mpr ⟨(fun i ↦ ⟨m (Sum.inl i), hlt (Sum.inl i)⟩,
        fun i ↦ ⟨m (Sum.inr i), hlt (Sum.inr i)⟩), Finset.mem_univ _, ?_⟩
      ext v
      cases v <;> rfl
    rw [Finset.sum_subset hsub (fun m _ hm ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]), Finset.sum_map, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    have hprod : (∏ v ∈ (monOf α β).support, Sum.elim a b v ^ monOf α β v) =
        (∏ i : Fin n, a i ^ (α i : ℕ)) * (∏ i : Fin n, b i ^ (β i : ℕ)) := by
      have hall : (∏ v ∈ (monOf α β).support, Sum.elim a b v ^ monOf α β v) =
          ∏ v : Fin n ⊕ Fin n, Sum.elim a b v ^ monOf α β v :=
        Finset.prod_subset (Finset.subset_univ _) fun v _ hv ↦ by
          rw [Finsupp.notMem_support_iff.mp hv, pow_zero]
      rw [hall, Fintype.prod_sum_type]
      rfl
    change f.coeff (monOf α β) * (∏ v ∈ (monOf α β).support, Sum.elim a b v ^ monOf α β v) =
      c α β * _ * _
    rw [hprod, mul_assoc]
  have hmat : (Matrix.of fun a b : Fin n → F ↦ MvPolynomial.eval (Sum.elim a b) f) =
      Matrix.of fun a b : Fin n → F ↦
        ∑ α : Fin n → Fin q, ∑ β : Fin n → Fin q,
          c α β * (∏ i : Fin n, a i ^ (α i : ℕ)) * (∏ i : Fin n, b i ^ (β i : ℕ)) := by
    ext a b
    exact heval a b
  rw [hmat]
  exact rank_matrix_of_reduced_bivariate_le id id d c hc

/-! ### 3. Tuple Slice Rank and Tao's Diagonal Tensor Lemma -/

/-- A `k`-tuple function `S : (Fin k → I) → F` is a slice if it factors as `g (x j) * h (x|_{≠ j})`
for some coordinate `j : Fin k`. -/
def IsTupleSlice {I F : Type*} [Mul F] {k : ℕ} (S : (Fin k → I) → F) : Prop :=
  ∃ (j : Fin k) (g : I → F) (h : ({u : Fin k // u ≠ j} → I) → F),
    ∀ x : Fin k → I, S x = g (x j) * h (fun t ↦ x t.1)

/-- Definitional unfolding of `IsTupleSlice`. -/
theorem isTupleSlice_def {I F : Type*} [Mul F] {k : ℕ} (S : (Fin k → I) → F) :
    IsTupleSlice S =
      ∃ (j : Fin k) (g : I → F) (h : ({u : Fin k // u ≠ j} → I) → F),
        ∀ x : Fin k → I, S x = g (x j) * h (fun t ↦ x t.1) := rfl

/-- A `k`-tuple tensor `T : (Fin k → I) → F` has tuple slice rank at most `r` if it is a sum of at
most `r` tuple slices. -/
def HasTupleSliceRankLe {I F : Type*} [CommSemiring F] {k : ℕ}
    (T : (Fin k → I) → F) (r : ℕ) : Prop :=
  ∃ (r' : ℕ) (_ : r' ≤ r) (S : Fin r' → (Fin k → I) → F),
    (∀ a : Fin r', IsTupleSlice (S a)) ∧ ∀ x : Fin k → I, T x = ∑ a : Fin r', S a x

/-- Definitional unfolding of `HasTupleSliceRankLe`. -/
theorem hasTupleSliceRankLe_def {I F : Type*} [CommSemiring F] {k : ℕ}
    (T : (Fin k → I) → F) (r : ℕ) :
    HasTupleSliceRankLe T r =
      ∃ (r' : ℕ) (_ : r' ≤ r) (S : Fin r' → (Fin k → I) → F),
        (∀ a : Fin r', IsTupleSlice (S a)) ∧ ∀ x : Fin k → I, T x = ∑ a : Fin r', S a x := rfl

/-- Monotonicity of `HasTupleSliceRankLe` in the rank bound `r`. -/
theorem HasTupleSliceRankLe.mono {I F : Type*} [CommSemiring F] {k r₁ r₂ : ℕ}
    {T : (Fin k → I) → F} (h : HasTupleSliceRankLe T r₁) (hle : r₁ ≤ r₂) :
    HasTupleSliceRankLe T r₂ := by
  obtain ⟨r', hr', S, hS, hsum⟩ := h
  exact ⟨r', hr'.trans hle, S, hS, hsum⟩

/-- A sum over a finite index set `s : Finset α` of tuple slices has tuple slice rank at most
`s.card`. -/
theorem hasTupleSliceRankLe_finset_sum_of_isTupleSlice {I F α : Type*} [CommSemiring F] {k : ℕ}
    (s : Finset α) (f : α → (Fin k → I) → F) (hf : ∀ a ∈ s, IsTupleSlice (f a)) :
    HasTupleSliceRankLe (fun x ↦ ∑ a ∈ s, f a x) s.card := by
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  refine ⟨s.card, le_rfl, fun b ↦ f (e b).1, fun b ↦ hf (e b).1 (e b).2, fun x ↦ ?_⟩
  dsimp only
  rw [← Finset.sum_coe_sort s, ← e.sum_comp]

private lemma card_le_of_diagonal_aux.{u, v} {F : Type v} [Field F] :
    ∀ k ≥ 2, ∀ (I' : Type u) [Fintype I'] {r : ℕ} {T : (Fin k → I') → F},
      (∀ s : I', T (fun _ ↦ s) ≠ 0) →
      (∀ x : Fin k → I', T x ≠ 0 → ∀ i j : Fin k, x i = x j) →
      HasTupleSliceRankLe T r →
      Fintype.card I' ≤ r := by
  refine Nat.le_induction ?_ ?_
  · intro I' _ r T hdiag hoff ⟨r', hr', S, hS, hsum⟩
    classical
    let pairVec : I' → I' → (Fin 2 → I') := fun s₁ s₂ ↦ Fin.cases s₁ (fun _ ↦ s₂)
    let M : Matrix I' I' F := Matrix.of fun s₁ s₂ ↦ T (pairVec s₁ s₂)
    have hM_diag : M = Matrix.diagonal (fun s : I' ↦ T (fun _ ↦ s)) := by
      ext s₁ s₂
      simp only [M, Matrix.of_apply, Matrix.diagonal_apply]
      by_cases hs : s₁ = s₂
      · subst hs
        have hconst : pairVec s₁ s₁ = fun _ ↦ s₁ :=
          funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
        simp [hconst]
      · simp only [hs, ↓reduceIte]
        by_contra hne
        exact hs (hoff (pairVec s₁ s₂) hne 0 1)
    have hM_rank : M.rank = Fintype.card I' := by
      rw [hM_diag, Matrix.rank_diagonal]
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv hdiag)
    let M_slice : Fin r' → Matrix I' I' F := fun a ↦
      Matrix.of fun s₁ s₂ ↦ S a (pairVec s₁ s₂)
    have hM_eq_sum : M = ∑ a : Fin r', M_slice a := by
      ext s₁ s₂
      simp [M, M_slice, Matrix.sum_apply, hsum (pairVec s₁ s₂)]
    have hslice_rk : ∀ a : Fin r', (M_slice a).rank ≤ 1 := fun a ↦ by
      obtain ⟨j, g, h, hSa⟩ := hS a
      by_cases hj0 : j = 0
      · subst hj0
        have heq : M_slice a = Matrix.of (fun s₁ s₂ ↦ g s₁ * h (fun _ ↦ s₂)) := by
          ext s₁ s₂
          simp only [M_slice, Matrix.of_apply, hSa (pairVec s₁ s₂)]
          have harg : (fun t : {u : Fin 2 // u ≠ 0} ↦ pairVec s₁ s₂ t.1) = fun _ ↦ s₂ := by
            funext ⟨u, hu⟩
            have hu1 : u = 1 := by omega
            subst hu1; rfl
          rw [harg]; rfl
        rw [heq]
        exact matrix_rank_outerProd_le_one _ _
      · have hj1 : j = 1 := by omega
        subst hj1
        have heq : M_slice a = Matrix.of (fun s₁ s₂ ↦ h (fun _ ↦ s₁) * g s₂) := by
          ext s₁ s₂
          simp only [M_slice, Matrix.of_apply, hSa (pairVec s₁ s₂)]
          have harg : (fun t : {u : Fin 2 // u ≠ 1} ↦ pairVec s₁ s₂ t.1) = fun _ ↦ s₁ := by
            funext ⟨u, hu⟩
            have hu0 : u = 0 := by omega
            subst hu0; rfl
          rw [harg, mul_comm]; rfl
        rw [heq]
        exact matrix_rank_outerProd_le_one _ _
    calc Fintype.card I' = M.rank := hM_rank.symm
      _ = (∑ a : Fin r', M_slice a).rank := by rw [hM_eq_sum]
      _ ≤ ∑ a : Fin r', (M_slice a).rank := matrix_rank_sum_le Finset.univ M_slice
      _ ≤ ∑ _a : Fin r', 1 := Finset.sum_le_sum fun a _ ↦ hslice_rk a
      _ = r' := by simp
      _ ≤ r := hr'
  · intro k hk ih I' _ r T hdiag hoff ⟨r', hr', S, hS, hsum⟩
    classical
    by_contra hgt
    push Not at hgt
    let j : Fin r' → Fin (k + 1) := fun a ↦ (hS a).choose
    let g : Fin r' → I' → F := fun a ↦ (hS a).choose_spec.choose
    let h : ∀ a : Fin r', ({u : Fin (k + 1) // u ≠ j a} → I') → F :=
      fun a ↦ (hS a).choose_spec.choose_spec.choose
    have hSa_eq : ∀ (a : Fin r') (x : Fin (k + 1) → I'),
        S a x = g a (x (j a)) * h a (fun t ↦ x t.1) :=
      fun a ↦ (hS a).choose_spec.choose_spec.choose_spec
    let A₀ : Finset (Fin r') := Finset.univ.filter fun a : Fin r' ↦ j a = 0
    let A₁ : Finset (Fin r') := Finset.univ \ A₀
    have hcard_split : A₁.card + A₀.card = r' := by
      simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A₀)
    let Φ : (I' → F) →ₗ[F] (A₀ → F) :=
      { toFun := fun w a ↦ ∑ s : I', w s * g a.1 s
        map_add' := fun w₁ w₂ ↦ funext fun a ↦ by
          simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c w ↦ funext fun a ↦ by
          simp [mul_assoc, ← Finset.mul_sum] }
    let W : Submodule F (I' → F) := LinearMap.ker Φ
    have hW_dim : Fintype.card I' - A₀.card ≤ Module.finrank F W := by
      have hrn := LinearMap.finrank_range_add_finrank_ker Φ
      have hrng : Module.finrank F (LinearMap.range Φ) ≤ A₀.card := by
        exact (Submodule.finrank_le _).trans_eq (by rw [Module.finrank_pi, Fintype.card_coe])
      rw [Module.finrank_pi] at hrn
      change Module.finrank F (LinearMap.range Φ) + Module.finrank F W = Fintype.card I' at hrn
      omega
    obtain ⟨I₀, hI₀_card, hI₀_bij⟩ := exists_submodRestrict_bijective W
    obtain ⟨w, hw_ones⟩ := hI₀_bij.2 (fun _ : I₀ ↦ (1 : F))
    have hw_ker : ∀ a ∈ A₀, ∑ s : I', w.1 s * g a s = 0 := fun a ha ↦ by
      have h0 : Φ w.1 = 0 := w.2
      exact congr_fun h0 ⟨a, ha⟩
    have hw_on_I₀ : ∀ u : I₀, w.1 u.1 = 1 := fun u ↦ by
      simpa [submodRestrict_apply] using congr_fun hw_ones u
    let consVec : I' → (Fin k → I₀) → Fin (k + 1) → I' :=
      fun s y ↦ @Fin.cons k (fun _ ↦ I') s (fun i ↦ (y i).1)
    have hcons_zero : ∀ (s : I') (y : Fin k → I₀), consVec s y 0 = s := fun _ _ ↦ rfl
    have hcons_succ : ∀ (s : I') (y : Fin k → I₀) (i : Fin k),
        consVec s y i.succ = (y i).1 := fun _ _ _ ↦ rfl
    let T' : (Fin k → I₀) → F := fun y ↦
      ∑ s : I', w.1 s * T (consVec s y)
    have hT'_diag : ∀ u : I₀, T' (fun _ ↦ u) ≠ 0 := fun u ↦ by
      have hsingle : T' (fun _ ↦ u) = w.1 u.1 * T (fun _ ↦ u.1) := by
        simp only [T']
        rw [Finset.sum_eq_single u.1]
        · have hcons : consVec u.1 (fun _ : Fin k ↦ u) = fun _ ↦ u.1 :=
            funext (Fin.cases rfl (fun _ ↦ rfl))
          rw [hcons]
        · intro s _ hs_ne
          have h0 : T (consVec s (fun _ : Fin k ↦ u)) = 0 := by
            by_contra hne
            have heq := hoff (consVec s (fun _ : Fin k ↦ u)) hne 0 ⟨1, by omega⟩
            exact hs_ne heq
          rw [h0, mul_zero]
        · intro hu; exact absurd (Finset.mem_univ u.1) hu
      rw [hsingle, hw_on_I₀ u, one_mul]
      exact hdiag u.1
    have hT'_off : ∀ y : Fin k → I₀, T' y ≠ 0 → ∀ i₁ i₂ : Fin k, y i₁ = y i₂ := by
      intro y hy i₁ i₂
      obtain ⟨s, _, hs_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
      have hT_ne : T (consVec s y) ≠ 0 := right_ne_zero_of_mul hs_ne
      have heq := hoff (consVec s y) hT_ne i₁.succ i₂.succ
      exact Subtype.ext heq
    have hT'_rank : HasTupleSliceRankLe T' A₁.card := by
      let f : Fin r' → (Fin k → I₀) → F := fun a y ↦
        ∑ s : I', w.1 s * S a (consVec s y)
      have hT'_eq : ∀ y : Fin k → I₀, T' y = ∑ a ∈ A₁, f a y := fun y ↦ by
        simp only [T', hsum, Finset.mul_sum]
        rw [Finset.sum_comm]
        change (∑ a : Fin r', f a y) = ∑ a ∈ A₁, f a y
        rw [← Finset.sum_sdiff (Finset.subset_univ A₀)]
        have hA₀_zero : (∑ a ∈ A₀, f a y) = 0 := by
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          have hja0 : j a = 0 := (Finset.mem_filter.mp ha).2
          let c_y : F := h a (fun t ↦ (y (Fin.pred t.1 (hja0 ▸ t.2))).1)
          have hterm : ∀ s : I',
              w.1 s * S a (consVec s y) = (w.1 s * g a s) * c_y := fun s ↦ by
            rw [hSa_eq]
            have hg_eq : g a (consVec s y (j a)) = g a s := by
              rw [hja0, hcons_zero]
            have hh_eq : h a (fun t ↦ consVec s y t.1) = c_y := by
              congr 1; funext t
              have ht0 : t.1 ≠ 0 := hja0 ▸ t.2
              conv_lhs => rw [← Fin.succ_pred t.1 ht0, hcons_succ]
            rw [hg_eq, hh_eq, mul_assoc]
          simp only [f, hterm, ← Finset.sum_mul, hw_ker a ha, zero_mul]
        change (∑ a ∈ A₁, f a y) + (∑ a ∈ A₀, f a y) = ∑ a ∈ A₁, f a y
        rw [hA₀_zero, add_zero]
      have hf_slice : ∀ a ∈ A₁, IsTupleSlice (f a) := fun a ha ↦ by
        have hja : j a ≠ 0 := by simpa [A₁, A₀] using ha
        let j' : Fin k := Fin.pred (j a) hja
        let extVec : I' → ({v : Fin k // v ≠ j'} → I₀) → ({u : Fin (k + 1) // u ≠ j a} → I') :=
          fun s z t ↦
            if ht0 : t.1 = 0 then s
            else (z ⟨Fin.pred t.1 ht0, fun hp ↦ t.2 (by
              rw [← Fin.succ_pred t.1 ht0, hp, Fin.succ_pred (j a) hja])⟩).1
        refine ⟨j', fun u : I₀ ↦ g a u.1,
          fun z ↦ ∑ s : I', w.1 s * h a (extVec s z), fun y ↦ ?_⟩
        simp only [f, hSa_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hg_eq : g a (consVec s y (j a)) = g a (y j').1 := by
          conv_lhs => rw [← Fin.succ_pred (j a) hja, hcons_succ]
        have hh_eq : h a (fun t ↦ consVec s y t.1) =
            h a (extVec s (fun v ↦ y v.1)) := by
          congr 1; funext t
          simp only [extVec]
          split_ifs with ht0
          · rw [ht0, hcons_zero]
          · conv_lhs => rw [← Fin.succ_pred t.1 ht0, hcons_succ]
        rw [hg_eq, hh_eq]
        ring
      obtain ⟨r'', hr'', S', hS', hsum'⟩ :=
        hasTupleSliceRankLe_finset_sum_of_isTupleSlice A₁ f hf_slice
      exact ⟨r'', hr'', S', hS', fun y ↦ (hT'_eq y).trans (hsum' y)⟩
    have hcard_le : Fintype.card I₀ ≤ A₁.card :=
      ih I₀ hT'_diag hT'_off hT'_rank
    rw [Fintype.card_coe, hI₀_card] at hcard_le
    omega

/-- **Tao's Diagonal Tensor Lemma**: over a field `F`, if `2 ≤ k` and `T : (Fin k → I) → F`
over a finite index set `I` is nonzero on the main diagonal `fun _ ↦ s` and vanishes on all
non-constant tuples, then `HasTupleSliceRankLe T r` implies `Fintype.card I ≤ r`. -/
theorem card_le_of_diagonal_hasTupleSliceRankLe {I F : Type*} [Field F] [Fintype I]
    {k r : ℕ} (hk : 2 ≤ k) {T : (Fin k → I) → F}
    (hdiag_ne : ∀ s : I, T (fun _ ↦ s) ≠ 0)
    (hoff_diag : ∀ x : Fin k → I, T x ≠ 0 → ∀ i j : Fin k, x i = x j)
    (hrank : HasTupleSliceRankLe T r) :
    Fintype.card I ≤ r :=
  card_le_of_diagonal_aux k hk I hdiag_ne hoff_diag hrank

/-- Dot-notation packaging of Tao's diagonal tensor lemma for `HasTupleSliceRankLe`. -/
theorem HasTupleSliceRankLe.card_le_of_diagonal {I F : Type*} [Field F] [Fintype I]
    {k r : ℕ} (hk : 2 ≤ k) {T : (Fin k → I) → F}
    (hrank : HasTupleSliceRankLe T r)
    (hdiag_ne : ∀ s : I, T (fun _ ↦ s) ≠ 0)
    (hoff_diag : ∀ x : Fin k → I, T x ≠ 0 → ∀ i j : Fin k, x i = x j) :
    Fintype.card I ≤ r :=
  card_le_of_diagonal_hasTupleSliceRankLe hk hdiag_ne hoff_diag hrank

/-! ### 4. Balanced-System Slice-Rank Bound, Power Trick, and Asymptotics -/

private noncomputable def solutionIndicatorPoly {F : Type*} [CommRing F] [Fintype F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (n : ℕ) : MvPolynomial (Fin k × Fin n) F :=
  ∏ i : Fin m, ∏ ℓ : Fin n,
    (1 - (∑ j : Fin k, MvPolynomial.C (A i j) * MvPolynomial.X (j, ℓ)) ^ (Fintype.card F - 1))

private lemma totalDegree_solutionIndicatorPoly_le {F : Type*} [Field F] [Fintype F]
    {m k : ℕ} (A : Matrix (Fin m) (Fin k) F) (n : ℕ) :
    (solutionIndicatorPoly A n).totalDegree ≤ m * n * (Fintype.card F - 1) := by
  unfold solutionIndicatorPoly
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hrow : ∀ i : Fin m,
      (∏ ℓ : Fin n,
        (1 - (∑ j : Fin k, MvPolynomial.C (A i j) * MvPolynomial.X (j, ℓ)) ^
          (Fintype.card F - 1))).totalDegree ≤ n * (Fintype.card F - 1) := fun i ↦ by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    have hcoord : ∀ ℓ : Fin n,
        (1 - (∑ j : Fin k, MvPolynomial.C (A i j) * MvPolynomial.X (j, ℓ)) ^
          (Fintype.card F - 1)).totalDegree ≤ Fintype.card F - 1 := fun ℓ ↦ by
      have hlin : (∑ j : Fin k, MvPolynomial.C (A i j) *
          MvPolynomial.X (σ := Fin k × Fin n) (j, ℓ)).totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
        exact (MvPolynomial.totalDegree_mul _ _).trans
          (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
      have hpow : ((∑ j : Fin k, MvPolynomial.C (A i j) *
          MvPolynomial.X (σ := Fin k × Fin n) (j, ℓ)) ^
          (Fintype.card F - 1)).totalDegree ≤ Fintype.card F - 1 :=
        (MvPolynomial.totalDegree_pow _ _).trans
          ((Nat.mul_le_mul_left _ hlin).trans (Nat.mul_one _).le)
      exact (MvPolynomial.totalDegree_sub _ _).trans (by simp [hpow])
    calc ∑ ℓ : Fin n, _ ≤ ∑ _ℓ : Fin n, (Fintype.card F - 1) :=
          Finset.sum_le_sum fun ℓ _ ↦ hcoord ℓ
      _ = n * (Fintype.card F - 1) := by simp
  calc ∑ i : Fin m, _ ≤ ∑ _i : Fin m, (n * (Fintype.card F - 1)) :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = m * n * (Fintype.card F - 1) := by simp [Nat.mul_assoc]

private lemma eval_solutionIndicatorPoly_of_isSolution {F : Type*} [Field F] [Fintype F]
    {m k n : ℕ} {A : Matrix (Fin m) (Fin k) F} {x : Fin k → (Fin n → F)}
    (hsol : IsSolution A x) :
    MvPolynomial.eval (fun p : Fin k × Fin n ↦ x p.1 p.2) (solutionIndicatorPoly A n) = 1 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1_ne : Fintype.card F - 1 ≠ 0 := by omega
  unfold solutionIndicatorPoly
  simp only [map_prod, map_sub, map_one, map_pow, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun ℓ _ ↦ ?_
  have h0 : ∑ j : Fin k, A i j * x j ℓ = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun (hsol i) ℓ
  rw [h0, zero_pow hq1_ne, sub_zero]

private lemma eval_solutionIndicatorPoly_of_not_isSolution {F : Type*} [Field F] [Fintype F]
    {m k n : ℕ} {A : Matrix (Fin m) (Fin k) F} {x : Fin k → (Fin n → F)}
    (hsol : ¬ IsSolution A x) :
    MvPolynomial.eval (fun p : Fin k × Fin n ↦ x p.1 p.2) (solutionIndicatorPoly A n) = 0 := by
  unfold solutionIndicatorPoly
  simp only [map_prod, map_sub, map_one, map_pow, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  rw [isSolution_iff] at hsol
  push Not at hsol
  obtain ⟨i₀, hi₀⟩ := hsol
  have hex_ℓ : ∃ ℓ : Fin n, ∑ j : Fin k, A i₀ j * x j ℓ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hi₀
    ext ℓ
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hall ℓ
  obtain ⟨ℓ₀, hℓ₀⟩ := hex_ℓ
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  refine Finset.prod_eq_zero (Finset.mem_univ ℓ₀) ?_
  rw [FiniteField.pow_card_sub_one_eq_one _ hℓ₀, sub_self]

/-- Slice-rank upper bound for subsets avoiding nontrivial solutions to a balanced linear system:
for a row-balanced `m × k` matrix `A` (`1 ≤ m`) of rank `m` over a finite field `F` and any subset
`S ⊆ F^n` with `¬ HasNontrivialSolutionIn A S`,
`|S| ≤ k · m_{|F|, n, (|F| - 1) n m / k}` and `|S| ≤ k · c_{|F|, m / k}^n`. -/
theorem card_le_of_not_hasNontrivialSolutionIn {F : Type*} [Field F] [Fintype F]
    {m k n : ℕ} (hm : 1 ≤ m) {A : Matrix (Fin m) (Fin k) F} (hbal : IsRowBalanced A)
    (hrank : A.rank = m) {S : Finset (Fin n → F)} (hS : ¬ HasNontrivialSolutionIn A S) :
    S.card ≤ k * reducedMonomialCount (Fintype.card F) n
        (((Fintype.card F : ℝ) - 1) * (n : ℝ) * (m : ℝ) / (k : ℝ)) ∧
      (S.card : ℝ) ≤ (k : ℝ) * sliceRankBase (Fintype.card F) ((m : ℝ) / (k : ℝ)) ^ n := by
  classical
  obtain ⟨_, hk2⟩ := rank_add_one_le_and_two_le_of_isRowBalanced hm hbal hrank
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  let d₀ : ℝ := ((q : ℝ) - 1) * (n : ℝ) * (m : ℝ) / (k : ℝ)
  have hfirst : S.card ≤ k * reducedMonomialCount q n d₀ := by
    obtain ⟨c, hc_deg, hc_eval⟩ := exists_reducedMonomial_expansion
      (solutionIndicatorPoly A n) (totalDegree_solutionIndicatorPoly_le A n)
    let Low : Finset (Fin n → Fin q) := reducedMonomialSet q n d₀
    have hpigeon : ∀ α : Fin k × Fin n → Fin q, c α ≠ 0 →
        ∃ j : Fin k, (fun ℓ : Fin n ↦ α (j, ℓ)) ∈ Low := by
      intro α hne
      have htot_le : (∑ p : Fin k × Fin n, (α p : ℕ)) ≤ m * n * (q - 1) := by
        by_contra hgt
        exact hne (hc_deg α (Nat.lt_of_not_ge hgt))
      by_contra hall
      push Not at hall
      have hlt_each : ∀ j : Fin k, d₀ < ((∑ ℓ : Fin n, (α (j, ℓ) : ℕ) : ℕ) : ℝ) := fun j ↦
        lt_of_not_ge (mem_reducedMonomialSet_iff.not.mp (hall j))
      have hne_k : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hsum_gt : ∑ _j ∈ (Finset.univ : Finset (Fin k)), d₀ <
          ∑ j : Fin k, ((∑ ℓ : Fin n, (α (j, ℓ) : ℕ) : ℕ) : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hne_k fun j _ ↦ hlt_each j
      have hlhs : (∑ _j ∈ (Finset.univ : Finset (Fin k)), d₀) =
          ((q : ℝ) - 1) * (n : ℝ) * (m : ℝ) := by
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, d₀]
        exact mul_div_cancel₀ _ hk_ne
      have hrhs : (∑ j : Fin k, ((∑ ℓ : Fin n, (α (j, ℓ) : ℕ) : ℕ) : ℝ)) ≤
          ((q : ℝ) - 1) * (n : ℝ) * (m : ℝ) := by
        have hnat : (∑ j : Fin k, ∑ ℓ : Fin n, (α (j, ℓ) : ℕ)) ≤ m * n * (q - 1) := by
          rwa [Fintype.sum_prod_type] at htot_le
        have hcast : (((∑ j : Fin k, ∑ ℓ : Fin n, (α (j, ℓ) : ℕ) : ℕ)) : ℝ) ≤
            ((m * n * (q - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        have hq_sub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 :=
          (Nat.cast_sub (by omega : 1 ≤ q)).trans (by norm_num)
        simpa [Nat.cast_sum, Nat.cast_mul, hq_sub, mul_comm, mul_left_comm, mul_assoc] using hcast
      linarith
    let chosenJ : (Fin k × Fin n → Fin q) → Fin k := fun α ↦
      if hc0 : c α ≠ 0 then (hpigeon α hc0).choose else ⟨0, by omega⟩
    let T : (Fin k → ↥S) → F := fun y ↦
      MvPolynomial.eval (fun p : Fin k × Fin n ↦ (y p.1).1 p.2) (solutionIndicatorPoly A n)
    have hdiag : ∀ s : ↥S, T (fun _ ↦ s) ≠ 0 := fun s ↦ by
      change MvPolynomial.eval (fun p : Fin k × Fin n ↦ (fun _ : Fin k ↦ s.1) p.1 p.2)
        (solutionIndicatorPoly A n) ≠ 0
      rw [eval_solutionIndicatorPoly_of_isSolution (isSolution_const hbal s.1)]
      exact one_ne_zero
    have hoff : ∀ y : Fin k → ↥S, T y ≠ 0 → ∀ i₁ i₂ : Fin k, y i₁ = y i₂ := by
      intro y hy i₁ i₂
      have hsol : IsSolution A (fun j ↦ (y j).1) := by
        by_contra hns
        exact hy (eval_solutionIndicatorPoly_of_not_isSolution hns)
      by_contra hne
      have hval_ne : (y i₁).1 ≠ (y i₂).1 := fun h ↦ hne (Subtype.ext h)
      exact hS ⟨fun j ↦ (y j).1, fun j ↦ (y j).2, hsol, i₁, i₂, hval_ne⟩
    let idxSet : Finset (Fin k × (Fin n → Fin q)) := Finset.univ ×ˢ Low
    let sliceFn : Fin k × (Fin n → Fin q) → (Fin k → ↥S) → F := fun jb y ↦
      (∏ ℓ : Fin n, (y jb.1).1 ℓ ^ (jb.2 ℓ : ℕ)) *
        ∑ α ∈ Finset.univ.filter (fun α : Fin k × Fin n → Fin q ↦
            c α ≠ 0 ∧ chosenJ α = jb.1 ∧ (fun ℓ ↦ α (jb.1, ℓ)) = jb.2),
          c α * ∏ t : {u : Fin k // u ≠ jb.1}, ∏ ℓ : Fin n, (y t.1).1 ℓ ^ (α (t.1, ℓ) : ℕ)
    have hslice : ∀ jb ∈ idxSet, IsTupleSlice (sliceFn jb) := fun jb _ ↦
      ⟨jb.1, fun s : ↥S ↦ ∏ ℓ : Fin n, s.1 ℓ ^ (jb.2 ℓ : ℕ),
        fun z ↦ ∑ α ∈ Finset.univ.filter (fun α : Fin k × Fin n → Fin q ↦
            c α ≠ 0 ∧ chosenJ α = jb.1 ∧ (fun ℓ ↦ α (jb.1, ℓ)) = jb.2),
          c α * ∏ t : {u : Fin k // u ≠ jb.1}, ∏ ℓ : Fin n, (z t).1 ℓ ^ (α (t.1, ℓ) : ℕ),
        fun _ ↦ rfl⟩
    have hT_eq : ∀ y : Fin k → ↥S, T y = ∑ jb ∈ idxSet, sliceFn jb y := fun y ↦ by
      simp only [T, hc_eval]
      let suppC := Finset.univ.filter (fun α : Fin k × Fin n → Fin q ↦ c α ≠ 0)
      have hsupp : (∑ α : Fin k × Fin n → Fin q,
          c α * ∏ p : Fin k × Fin n, (y p.1).1 p.2 ^ (α p : ℕ)) =
          ∑ α ∈ suppC, c α * ∏ p : Fin k × Fin n, (y p.1).1 p.2 ^ (α p : ℕ) := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun α _ hα ↦ ?_).symm
        have hc0 : c α = 0 := by simpa [suppC] using hα
        rw [hc0, zero_mul]
      rw [hsupp]
      let φ : (Fin k × Fin n → Fin q) → Fin k × (Fin n → Fin q) :=
        fun α ↦ (chosenJ α, fun ℓ ↦ α (chosenJ α, ℓ))
      have hmaps : ∀ α ∈ suppC, φ α ∈ idxSet := fun α hα ↦ by
        have hc0 : c α ≠ 0 := (Finset.mem_filter.mp hα).2
        have hmem : (fun ℓ ↦ α (chosenJ α, ℓ)) ∈ Low := by
          simpa [chosenJ, hc0] using (hpigeon α hc0).choose_spec
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hmem⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun jb _ ↦ ?_
      simp only [sliceFn, Finset.mul_sum]
      have hfilt_eq : suppC.filter (fun α ↦ φ α = jb) =
          Finset.univ.filter (fun α : Fin k × Fin n → Fin q ↦
            c α ≠ 0 ∧ chosenJ α = jb.1 ∧ (fun ℓ ↦ α (jb.1, ℓ)) = jb.2) := by
        ext α
        simp only [suppC, φ, Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h2 ▸ h3⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h2.symm ▸ h3⟩⟩
      rw [hfilt_eq]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      obtain ⟨_, _, hβ⟩ := (Finset.mem_filter.mp hα).2
      have hprod_split : (∏ p : Fin k × Fin n, (y p.1).1 p.2 ^ (α p : ℕ)) =
          (∏ ℓ : Fin n, (y jb.1).1 ℓ ^ (jb.2 ℓ : ℕ)) *
            ∏ t : {u : Fin k // u ≠ jb.1}, ∏ ℓ : Fin n, (y t.1).1 ℓ ^ (α (t.1, ℓ) : ℕ) := by
        rw [Fintype.prod_prod_type, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jb.1)]
        congr 1
        · exact Finset.prod_congr rfl fun ℓ _ ↦ by rw [← hβ]
        · refine Finset.prod_bij (fun u hu ↦ (⟨u, (Finset.mem_erase.mp hu).1⟩ :
              {u : Fin k // u ≠ jb.1}))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
            (fun t _ ↦ ⟨t.1, Finset.mem_erase.mpr ⟨t.2, Finset.mem_univ _⟩, rfl⟩)
            (fun _ _ ↦ rfl)
      rw [hprod_split]
      ring
    obtain ⟨r', hr', S', hS', hsum'⟩ :=
      hasTupleSliceRankLe_finset_sum_of_isTupleSlice idxSet sliceFn hslice
    have hTrank : HasTupleSliceRankLe T (k * reducedMonomialCount q n d₀) := by
      have hcard_idx : idxSet.card = k * reducedMonomialCount q n d₀ := by
        simp [idxSet, Low, reducedMonomialCount]
      exact ⟨r', hr'.trans_eq hcard_idx, S', hS', fun y ↦ (hT_eq y).trans (hsum' y)⟩
    have hcard := hTrank.card_le_of_diagonal hk2 hdiag hoff
    simpa using hcard
  refine ⟨hfirst, ?_⟩
  have hd_eq : d₀ = ((m : ℝ) / (k : ℝ)) * ((q : ℝ) - 1) * (n : ℝ) := by simp [d₀]; ring
  have hbase := reducedMonomialCount_le_sliceRankBase_pow q n ((m : ℝ) / (k : ℝ))
  rw [← hd_eq] at hbase
  calc (S.card : ℝ)
      ≤ ((k * reducedMonomialCount q n d₀ : ℕ) : ℝ) := Nat.cast_le.mpr hfirst
    _ = (k : ℝ) * (reducedMonomialCount q n d₀ : ℝ) := Nat.cast_mul _ _
    _ ≤ (k : ℝ) * sliceRankBase q ((m : ℝ) / (k : ℝ)) ^ n :=
        mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg k)

/-- When `2 ≤ q` and `2 * m + 1 ≤ k`, the relative degree `m / k` is strictly below `1 / 2`, so
`sliceRankBase q (m / k) < q`. -/
theorem sliceRankBase_div_lt_of_two_mul_add_one_le {q m k : ℕ} (hq : 2 ≤ q)
    (hk : 2 * m + 1 ≤ k) :
    sliceRankBase q ((m : ℝ) / (k : ℝ)) < (q : ℝ) := by
  have hk_cast : 2 * (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlt : (m : ℝ) / (k : ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ hk_pos two_pos]
    linarith
  exact sliceRankBase_lt_of_lt_half hq hlt

private lemma le_of_pow_le_const_mul_pow {A C K : ℝ} (hC : 0 < C)
    (hbound : ∀ N : ℕ, 1 ≤ N → A ^ N ≤ K * C ^ N) : A ≤ C := by
  by_contra hgt
  push Not at hgt
  let δ : ℝ := A / C - 1
  have hδ_pos : 0 < δ := sub_pos.mpr ((one_lt_div hC).mpr hgt)
  have hbernoulli : ∀ N : ℕ, 1 + (N : ℝ) * δ ≤ (1 + δ) ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [pow_succ]
      have h1 : (1 + (N : ℝ) * δ) * (1 + δ) ≤ (1 + δ) ^ N * (1 + δ) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have h2 : 1 + ((N + 1 : ℕ) : ℝ) * δ ≤ (1 + (N : ℝ) * δ) * (1 + δ) := by
        push_cast
        have hnn : 0 ≤ (N : ℝ) * δ ^ 2 := mul_nonneg (Nat.cast_nonneg N) (sq_nonneg δ)
        linarith
      exact h2.trans h1
  let N : ℕ := ⌊max 0 K / δ⌋₊ + 1
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hN_gt : max 0 K / δ < (N : ℝ) := by
    simpa [N] using Nat.lt_floor_add_one (max 0 K / δ)
  have hK_lt : K < 1 + (N : ℝ) * δ := by
    have hmul : max 0 K < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN_gt
    linarith [le_max_right 0 K]
  have hAC : 1 + δ = A / C := by simp [δ]
  have hdiv_pow : K < (A / C) ^ N := by
    calc K < 1 + (N : ℝ) * δ := hK_lt
      _ ≤ (1 + δ) ^ N := hbernoulli N
      _ = (A / C) ^ N := by rw [hAC]
  have hCN_pos : 0 < C ^ N := pow_pos hC N
  have hAN_gt : K * C ^ N < A ^ N := by
    have := mul_lt_mul_of_pos_right hdiv_pow hCN_pos
    rwa [div_pow, div_mul_cancel₀ _ hCN_pos.ne'] at this
  linarith [hbound N hN1]

/-- Tensor-power removal of the prefactor `k`: under the same hypotheses as
`card_le_of_not_hasNontrivialSolutionIn`, `|S| ≤ c_{|F|, m / k}^n`. -/
theorem card_le_sliceRankBase_pow_of_not_hasNontrivialSolutionIn {F : Type*} [Field F] [Fintype F]
    {m k n : ℕ} (hm : 1 ≤ m) {A : Matrix (Fin m) (Fin k) F} (hbal : IsRowBalanced A)
    (hrank : A.rank = m) {S : Finset (Fin n → F)} (hS : ¬ HasNontrivialSolutionIn A S) :
    (S.card : ℝ) ≤ sliceRankBase (Fintype.card F) ((m : ℝ) / (k : ℝ)) ^ n := by
  let q := Fintype.card F
  let B := sliceRankBase q ((m : ℝ) / (k : ℝ))
  have hB_pos : 0 < B :=
    sliceRankBase_pos Fintype.card_pos (div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg k))
  have hBN_pos : 0 < B ^ n := pow_pos hB_pos n
  refine le_of_pow_le_const_mul_pow (K := (k : ℝ)) hBN_pos fun N _ ↦ ?_
  let eN : (Fin N → (Fin n → F)) ≃ (Fin (N * n) → F) :=
    { toFun := fun v p ↦ v (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
      invFun := fun w t ℓ ↦ w (finProdFinEquiv (t, ℓ))
      left_inv := fun v ↦ funext fun t ↦ funext fun ℓ ↦ by
        dsimp only
        rw [Equiv.symm_apply_apply]
      right_inv := fun w ↦ funext fun p ↦ by
        dsimp only
        rw [Prod.mk.eta, Equiv.apply_symm_apply] }
  let SN : Finset (Fin (N * n) → F) := (Fintype.piFinset fun _ : Fin N ↦ S).map eN.toEmbedding
  have hSN_card : SN.card = S.card ^ N := by
    simp [SN]
  have hSN_free : ¬ HasNontrivialSolutionIn A SN := by
    rintro ⟨x, hxSN, hx_sol, j₁, j₂, hne⟩
    have hex_p : ∃ p : Fin (N * n), x j₁ p ≠ x j₂ p := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨p, hp⟩ := hex_p
    let t : Fin N := (finProdFinEquiv.symm p).1
    let ℓ : Fin n := (finProdFinEquiv.symm p).2
    let xt : Fin k → (Fin n → F) := fun j r ↦ x j (finProdFinEquiv (t, r))
    have hxt_S : ContainedInTuple S xt := fun j ↦ by
      obtain ⟨v, hv, hv_eq⟩ := Finset.mem_map.mp (hxSN j)
      have hvS : v t ∈ S := Fintype.mem_piFinset.mp hv t
      have heq : xt j = v t := funext fun r ↦ by
        change x j (finProdFinEquiv (t, r)) = v t r
        rw [← hv_eq]
        change v (finProdFinEquiv.symm (finProdFinEquiv (t, r))).1
          (finProdFinEquiv.symm (finProdFinEquiv (t, r))).2 = v t r
        rw [Equiv.symm_apply_apply]
      rwa [heq]
    have hxt_sol : IsSolution A xt := fun i ↦ funext fun r ↦ by
      simpa [xt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        congr_fun (hx_sol i) (finProdFinEquiv (t, r))
    have hxt_ne : xt j₁ ≠ xt j₂ := by
      intro heq
      have hr := congr_fun heq ℓ
      simp only [xt, t, ℓ, Prod.mk.eta, Equiv.apply_symm_apply] at hr
      exact hp hr
    exact hS ⟨xt, hxt_S, hxt_sol, j₁, j₂, hxt_ne⟩
  have hbound := (card_le_of_not_hasNontrivialSolutionIn hm hbal hrank hSN_free).2
  calc (S.card : ℝ) ^ N
      = ((S.card ^ N : ℕ) : ℝ) := (Nat.cast_pow _ _).symm
    _ = (SN.card : ℝ) := by rw [hSN_card]
    _ ≤ (k : ℝ) * B ^ (N * n) := hbound
    _ = (k : ℝ) * (B ^ n) ^ N := by rw [pow_mul']

/-- Uniform asymptotic monomial-count bound for balanced `m × (2m + 1)` systems: for every finite
field `F` and `m : ℕ`, there exists `ε ∈ (0, 1)` such that for every `r ≥ 1` and `C > 0`, all
sufficiently large `n` satisfy
`C · m_{|F|, r n, r (n (|F| - 1) m / (2m + 1))} < |F|^{r n - ε n}`. -/
theorem exists_eps_reducedMonomialCount_lt (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ r : ℕ, 1 ≤ r → ∀ C : ℝ, 0 < C →
      ∃ N₀ : ℕ, ∀ n ≥ N₀,
        C * (reducedMonomialCount (Fintype.card F) (r * n)
          ((r : ℝ) * ((n : ℝ) * ((Fintype.card F : ℝ) - 1) *
            ((m : ℝ) / (2 * (m : ℝ) + 1)))) : ℝ) <
          (Fintype.card F : ℝ) ^ ((r : ℝ) * (n : ℝ) - ε * (n : ℝ)) := by
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1 : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr hq2
  have hq_pos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq1
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  let δ : ℝ := (m : ℝ) / (2 * (m : ℝ) + 1)
  have hδ0 : 0 ≤ δ := div_nonneg (Nat.cast_nonneg m) (by positivity)
  have hδ_half : δ < 1 / 2 := by
    have hden : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ hden two_pos]
    linarith
  let B : ℝ := sliceRankBase q δ
  obtain ⟨hB1, hB_lt_q⟩ := sliceRankBase_mem_Ico_of_lt_half hq2 hδ0 hδ_half
  have hB_pos : 0 < B := zero_lt_one.trans_le hB1
  let c : ℝ := Real.log B / Real.log (q : ℝ)
  have hc0 : 0 ≤ c := div_nonneg (Real.log_nonneg hB1) hlogq_pos.le
  have hc1 : c < 1 := (div_lt_one hlogq_pos).mpr (Real.log_lt_log hB_pos hB_lt_q)
  have hqc_eq : (q : ℝ) ^ c = B := by
    rw [Real.rpow_def_of_pos hq_pos, mul_div_cancel₀ _ hlogq_pos.ne', Real.exp_log hB_pos]
  let ε : ℝ := (1 - c) / 2
  have hε_pos : 0 < ε := by simp only [ε]; linarith
  have hε_lt1 : ε < 1 := by simp only [ε]; linarith
  refine ⟨ε, ⟨hε_pos, hε_lt1⟩, fun r hr C hC ↦ ?_⟩
  have hden_pos : 0 < ε * Real.log (q : ℝ) := mul_pos hε_pos hlogq_pos
  let N₀ : ℕ := ⌊max 0 (Real.log C / (ε * Real.log (q : ℝ)))⌋₊ + 1
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hn_gt : max 0 (Real.log C / (ε * Real.log (q : ℝ))) < (n : ℝ) := by
    have hlt := Nat.lt_floor_add_one (max 0 (Real.log C / (ε * Real.log (q : ℝ))))
    have hn_cast : (⌊max 0 (Real.log C / (ε * Real.log (q : ℝ)))⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast hn
    exact hlt.trans_le hn_cast
  have hlogC_lt : Real.log C < Real.log (q : ℝ) * (ε * (n : ℝ)) := by
    have hdiv_lt : Real.log C / (ε * Real.log (q : ℝ)) < (n : ℝ) :=
      (le_max_right _ _).trans_lt hn_gt
    have := (div_lt_iff₀ hden_pos).mp hdiv_lt
    linarith
  have hC_lt : C < (q : ℝ) ^ (ε * (n : ℝ)) := by
    rw [← Real.exp_log hC, Real.rpow_def_of_pos hq_pos]
    exact Real.exp_lt_exp.mpr hlogC_lt
  have hd_eq : (r : ℝ) * ((n : ℝ) * ((q : ℝ) - 1) * ((m : ℝ) / (2 * (m : ℝ) + 1))) =
      δ * ((q : ℝ) - 1) * ((r * n : ℕ) : ℝ) := by
    push_cast; simp [δ]; ring
  have hm_le : (reducedMonomialCount q (r * n)
      ((r : ℝ) * ((n : ℝ) * ((q : ℝ) - 1) * ((m : ℝ) / (2 * (m : ℝ) + 1)))) : ℝ) ≤
      B ^ (r * n) := by
    rw [hd_eq]
    exact reducedMonomialCount_le_sliceRankBase_pow q (r * n) δ
  have hBrn_eq : B ^ (r * n) = (q : ℝ) ^ (c * (r : ℝ) * (n : ℝ)) := by
    rw [← hqc_eq, ← Real.rpow_natCast ((q : ℝ) ^ c), ← Real.rpow_mul hq_pos.le]
    push_cast
    ring_nf
  have hr_cast : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hexp_le : ε * (n : ℝ) + c * (r : ℝ) * (n : ℝ) ≤ (r : ℝ) * (n : ℝ) - ε * (n : ℝ) := by
    have hcoeff : ε + c * (r : ℝ) ≤ (r : ℝ) - ε := by
      have h1 : 1 - c ≤ (1 - c) * (r : ℝ) :=
        le_mul_of_one_le_right (by linarith) hr_cast
      simp only [ε]
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg n)
    linarith
  have hBrn_pos : 0 < B ^ (r * n) := pow_pos hB_pos (r * n)
  calc C * (reducedMonomialCount q (r * n)
        ((r : ℝ) * ((n : ℝ) * ((q : ℝ) - 1) * ((m : ℝ) / (2 * (m : ℝ) + 1)))) : ℝ)
      ≤ C * B ^ (r * n) := mul_le_mul_of_nonneg_left hm_le hC.le
    _ < (q : ℝ) ^ (ε * (n : ℝ)) * B ^ (r * n) :=
        mul_lt_mul_of_pos_right hC_lt hBrn_pos
    _ = (q : ℝ) ^ (ε * (n : ℝ) + c * (r : ℝ) * (n : ℝ)) := by
        rw [hBrn_eq, ← Real.rpow_add hq_pos]
    _ ≤ (q : ℝ) ^ ((r : ℝ) * (n : ℝ) - ε * (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hq1.le hexp_le

/-! ### 5. Concrete Cap-Set Benchmark Instantiation (`(q, m, k) = (3, 1, 3)`) -/

/-- The `1 × 3` balanced `3`-AP matrix `[1, 1, 1]` over `ZMod 3`. -/
def capSetMatrix : Matrix (Fin 1) (Fin 3) (ZMod 3) :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `capSetMatrix`. -/
theorem capSetMatrix_def : capSetMatrix = Matrix.of (fun _ _ ↦ (1 : ZMod 3)) := rfl

private lemma zmod3_add_eq_zero_of_ne_two :
    ∀ a b c : ZMod 3, a ≠ 2 → b ≠ 2 → c ≠ 2 → a + b + c = 0 → a = b ∧ b = c := by
  decide

/-- `capSetMatrix` is row-balanced of full row rank `1`, and the `4`-element unit square in
`Fin 2 → ZMod 3` avoids nontrivial solutions while satisfying the slice-rank bound
`4 ≤ sliceRankBase 3 (1 / 3) ^ 2` with `sliceRankBase 3 (1 / 3) < 3`. -/
theorem capSetMatrix_benchmark :
    IsRowBalanced capSetMatrix ∧
      capSetMatrix.rank = 1 ∧
      sliceRankBase 3 (1 / 3 : ℝ) < 3 ∧
      ∃ S : Finset (Fin 2 → ZMod 3),
        S.card = 4 ∧ ¬ HasNontrivialSolutionIn capSetMatrix S ∧
          (S.card : ℝ) ≤ sliceRankBase 3 (1 / 3 : ℝ) ^ 2 := by
  have hbal : IsRowBalanced capSetMatrix := by
    rw [isRowBalanced_iff]
    decide
  have hrank : capSetMatrix.rank = 1 := by
    have hle : capSetMatrix.rank ≤ 1 := capSetMatrix.rank_le_height
    have hne : capSetMatrix.mulVecLin (Pi.single 0 1) ≠ 0 := by decide
    have hne_zero : capSetMatrix.rank ≠ 0 := by
      intro h0
      have hbot : LinearMap.range capSetMatrix.mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp h0
      have hmem : capSetMatrix.mulVecLin (Pi.single 0 1) ∈ (⊥ : Submodule (ZMod 3) _) :=
        hbot ▸ LinearMap.mem_range_self _ _
      exact hne ((Submodule.mem_bot (ZMod 3)).mp hmem)
    omega
  have hlt : sliceRankBase 3 (1 / 3 : ℝ) < 3 := by
    simpa using sliceRankBase_div_lt_of_two_mul_add_one_le (q := 3) (m := 1) (k := 3)
      (by omega) (by omega)
  let S : Finset (Fin 2 → ZMod 3) :=
    Finset.univ.filter fun v : Fin 2 → ZMod 3 ↦ v 0 ≠ 2 ∧ v 1 ≠ 2
  have hScard : S.card = 4 := by decide
  have hSfree : ¬ HasNontrivialSolutionIn capSetMatrix S := by
    rintro ⟨x, hxS, hx_sol, i, j, hne⟩
    have hcoord_eq : ∀ ℓ : Fin 2, x 0 ℓ = x 1 ℓ ∧ x 1 ℓ = x 2 ℓ := fun ℓ ↦ by
      have h0 := (Finset.mem_filter.mp (hxS 0)).2
      have h1 := (Finset.mem_filter.mp (hxS 1)).2
      have h2 := (Finset.mem_filter.mp (hxS 2)).2
      have hsum : x 0 ℓ + x 1 ℓ + x 2 ℓ = 0 := by
        have hr := congr_fun (hx_sol 0) ℓ
        rw [Fin.sum_univ_three] at hr
        simpa [capSetMatrix] using hr
      fin_cases ℓ
      · exact zmod3_add_eq_zero_of_ne_two _ _ _ h0.1 h1.1 h2.1 hsum
      · exact zmod3_add_eq_zero_of_ne_two _ _ _ h0.2 h1.2 h2.2 hsum
    have hx01 : x 0 = x 1 := funext fun ℓ ↦ (hcoord_eq ℓ).1
    have hx12 : x 1 = x 2 := funext fun ℓ ↦ (hcoord_eq ℓ).2
    have hall : ∀ u : Fin 3, x u = x 0 := fun u ↦ by
      fin_cases u
      · rfl
      · exact hx01.symm
      · exact hx12.symm.trans hx01.symm
    exact hne ((hall i).trans (hall j).symm)
  have hbound : (S.card : ℝ) ≤ sliceRankBase 3 (1 / 3 : ℝ) ^ 2 := by
    simpa [ZMod.card] using
      card_le_sliceRankBase_pow_of_not_hasNontrivialSolutionIn (m := 1) (k := 3) (n := 2)
        le_rfl hbal hrank hSfree
  exact ⟨hbal, hrank, hlt, S, hScard, hSfree, hbound⟩

end Papers.arxiv_2112_12620
