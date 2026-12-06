module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gal Yehuda, Amir Yehudayoff, "A Lower Bound
   for Essential Covers of the Cube", arXiv:2105.13615 (v1), https://arxiv.org/abs/2105.13615,
   DOI: https://doi.org/10.1007/s00493-024-00093-4. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13615.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2105_13615.ColumnPeeling

/-!
# Matrix Decomposition for Essential Covers

This module formalizes the main matrix decomposition theorem from Gal Yehuda and Amir Yehudayoff,
*A lower bound for essential covers of the cube* (`arXiv:2105.13615v1`, Sections 2.1 and 3):

Given an essential cover `(V, μ)` of the `n`-dimensional sign hypercube `{-1, 1}^n` by
`k ≤ n^{0.52} / 10` hyperplanes (for sufficiently large `n`), the rows `Fin k` partition into four
sets `K₁, K₂, K₃, K₄` and the columns `Fin n` partition into three sets `N₁, N₂, N₃` with
`|N₁| ≥ n / 2` packaged in `MatrixDecomp V`:
1. Every column in `N₁ ∪ N₂` has support size at most `n^{0.04}`.
2. Rows in `K₁` vanish identically on `N₁ ∪ N₂`.
3. Rows in `K₂` vanish on `N₁` and have at least `4 |K₂|^2` nonzero entries on `N₂`.
4. After normalizing rows in `K₃` to have unit `ℓ₂`-norm on `N₁`, every column in `N₁` has
   squared `ℓ₂`-norm `< n^{-0.196}` and `ℓ₁`-norm `< n^{-0.078}` across `K₃`.
5. Every row in `K₄` is nonzero on `N₁` and admits `scaleCount n = ⌊n^{0.001}⌋` scales on
   `N₁ ∪ N₂` whose smallest scale contains `N₁`.

## Main declarations

- `Papers.arxiv_2105_13615.exists_matrix_decomp`

## Source correspondence

- `main.tex`:
  - Section 2.1 (`Lemma 3`, ``, ``,
    ``, ``, lines 250–273) and Section 3
    (`Proof of Lemma \ref{main_dcomposition}`, ``,
    ``, lines 602–743): `exists_matrix_decomp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_13615

open Filter ProbabilityTheory Real
open PaperLib
open scoped BigOperators Finset Topology

section Proof

private noncomputable def maxTypeBCols (n : ℕ) : ℝ :=
  4 * (((n : ℝ) ^ ((7171 : ℝ) / 10000)) ^ ((332 : ℝ) / 1000)) ^ 2

private lemma maxTypeBCols_nonneg (n : ℕ) : 0 ≤ maxTypeBCols n := by
  dsimp [maxTypeBCols]; positivity

private lemma exists_large_n_threshold :
    ∃ N₀ : ℕ, 1000 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      (n : ℝ) ^ ((52 : ℝ) / 100) / 10 <
        (((n : ℝ) / 8) / (2 * (n : ℝ) ^ ((7171 : ℝ) / 10000))) *
          ((n : ℝ) ^ ((7171 : ℝ) / 10000)) ^ ((332 : ℝ) / 1000) ∧
      ((n : ℝ) ^ ((52 : ℝ) / 100) / 10) * maxTypeBCols n < (n : ℝ) / 8 ∧
      (n : ℝ) ^ ((7171 : ℝ) / 10000) < (n : ℝ) / 8 := by
  have h2 : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((52 : ℝ) / 100) / 10 <
        (((n : ℝ) / 8) / (2 * (n : ℝ) ^ ((7171 : ℝ) / 10000))) *
          ((n : ℝ) ^ ((7171 : ℝ) / 10000)) ^ ((332 : ℝ) / 1000) := by
    have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9772 / 10000000)).comp
      tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 10 / 16)),
      eventually_gt_atTop 0] with n hn hn0
    dsimp only [Function.comp_apply] at hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hpow_pos : 0 < (n : ℝ) ^ ((5209772 : ℝ) / 10000000) := Real.rpow_pos_of_pos hnpos _
    calc
      (n : ℝ) ^ ((52 : ℝ) / 100) / 10
          = ((n : ℝ) ^ (-((9772 : ℝ) / 10000000)) / 10) *
              (n : ℝ) ^ ((5209772 : ℝ) / 10000000) := by
            rw [div_mul_eq_mul_div, ← Real.rpow_add hnpos]
            norm_num
      _ < ((10 / 16) / 10) * (n : ℝ) ^ ((5209772 : ℝ) / 10000000) :=
            mul_lt_mul_of_pos_right (by linarith) hpow_pos
      _ = (((n : ℝ) / 8) / (2 * (n : ℝ) ^ ((7171 : ℝ) / 10000))) *
            ((n : ℝ) ^ ((7171 : ℝ) / 10000)) ^ ((332 : ℝ) / 1000) := by
            rw [← Real.rpow_mul hnpos.le,
              show (n : ℝ) / 8 / (2 * (n : ℝ) ^ ((7171 : ℝ) / 10000)) =
                (1 / 16) * ((n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ ((7171 : ℝ) / 10000)) by
                rw [Real.rpow_one]; ring,
              ← Real.rpow_sub hnpos, mul_assoc, ← Real.rpow_add hnpos]
            norm_num
  have h3 : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) ^ ((52 : ℝ) / 100) / 10) * maxTypeBCols n < (n : ℝ) / 8 := by
    have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 38456 / 10000000)).comp
      tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 5 / 16)),
      eventually_gt_atTop 0] with n hn hn0
    dsimp only [Function.comp_apply] at hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    calc
      ((n : ℝ) ^ ((52 : ℝ) / 100) / 10) * maxTypeBCols n
          = (4 / 10) * (n : ℝ) ^ (-((38456 : ℝ) / 10000000)) * (n : ℝ) := by
            dsimp [maxTypeBCols]
            rw [← Real.rpow_mul hnpos.le, sq, ← Real.rpow_add hnpos]
            have hassoc : ((n : ℝ) ^ ((52 : ℝ) / 100) / 10) *
                (4 * (n : ℝ) ^ ((7171 : ℝ) / 10000 * ((332 : ℝ) / 1000) +
                  (7171 : ℝ) / 10000 * ((332 : ℝ) / 1000))) =
                (4 / 10) * ((n : ℝ) ^ ((52 : ℝ) / 100) *
                  (n : ℝ) ^ ((7171 : ℝ) / 10000 * ((332 : ℝ) / 1000) +
                    (7171 : ℝ) / 10000 * ((332 : ℝ) / 1000))) := by ring
            rw [hassoc, ← Real.rpow_add hnpos]
            have h1 : (n : ℝ) ^ ((52 : ℝ) / 100 +
                ((7171 : ℝ) / 10000 * ((332 : ℝ) / 1000) +
                  (7171 : ℝ) / 10000 * ((332 : ℝ) / 1000))) =
                (n : ℝ) ^ (-((38456 : ℝ) / 10000000)) * (n : ℝ) ^ (1 : ℝ) := by
              rw [← Real.rpow_add hnpos]; norm_num
            rw [h1, Real.rpow_one, mul_assoc]
      _ < (4 / 10) * (5 / 16) * (n : ℝ) :=
            mul_lt_mul_of_pos_right
              (mul_lt_mul_of_pos_left hn (by norm_num : (0 : ℝ) < 4 / 10)) hnpos
      _ = (n : ℝ) / 8 := by ring
  have h4 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ((7171 : ℝ) / 10000) < (n : ℝ) / 8 := by
    have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2829 / 10000)).comp
      tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
      eventually_gt_atTop 0] with n hn hn0
    dsimp only [Function.comp_apply] at hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    calc
      (n : ℝ) ^ ((7171 : ℝ) / 10000)
          = (n : ℝ) ^ (-((2829 : ℝ) / 10000)) * (n : ℝ) ^ (1 : ℝ) := by
            rw [← Real.rpow_add hnpos]; norm_num
      _ = (n : ℝ) ^ (-((2829 : ℝ) / 10000)) * (n : ℝ) := by rw [Real.rpow_one]
      _ < (1 / 8) * (n : ℝ) := mul_lt_mul_of_pos_right hn hnpos
      _ = (n : ℝ) / 8 := by ring
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (h2.and (h3.and h4))
  exact ⟨max 1000 N₁, le_max_left _ _, fun n hn ↦ hN₁ n ((le_max_right _ _).trans hn)⟩

private noncomputable def denseCols {n k : ℕ} (V : Fin k → Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦
    (n : ℝ) ^ ((4 : ℝ) / 100) < ((BooleanCube.colSupport V j).card : ℝ)

private lemma card_denseCols_le {n k : ℕ} {V : Fin k → Fin n → ℝ} {μ : Fin k → ℝ}
    (hn : 1000 ≤ n) (hcov : SignCube.IsEssentialCover V μ)
    (hk : (k : ℝ) ≤ (n : ℝ) ^ ((52 : ℝ) / 100) / 10) :
    ((denseCols V).card : ℝ) ≤ (n : ℝ) / 50 := by
  classical
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let ind : Fin k → Fin n → ℝ := fun i j ↦ if V i j ≠ 0 then 1 else 0
  have hrow_sum : ∀ i : Fin k,
      ∑ j : Fin n, ind i j = ((BooleanCube.rowSupport V i).card : ℝ) := fun i ↦ by
    rw [BooleanCube.rowSupport_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [ind]; split_ifs <;> simp
  have hcol_sum : ∀ j : Fin n,
      ∑ i : Fin k, ind i j = ((BooleanCube.colSupport V j).card : ℝ) := fun j ↦ by
    rw [congrArg Finset.card (BooleanCube.colSupport_def V j), Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [ind]; split_ifs <;> simp
  have hnnz_ub : ∑ i : Fin k, ∑ j : Fin n, ind i j ≤ (1 / 50) * (n : ℝ) ^ ((104 : ℝ) / 100) := by
    have h1 : ∑ i : Fin k, ∑ j : Fin n, ind i j ≤ ∑ _i : Fin k, (2 * (k : ℝ)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hrow_sum i]
      have hlt := card_rowSupport_lt_two_mul_of_isEssentialCover hcov i
      rw [Fintype.card_fin] at hlt
      exact_mod_cast hlt.le
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : (k : ℝ) * (2 * (k : ℝ)) ≤ 2 * ((n : ℝ) ^ ((52 : ℝ) / 100) / 10) ^ 2 := by
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hsq : (k : ℝ) ^ 2 ≤ ((n : ℝ) ^ ((52 : ℝ) / 100) / 10) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg hk0, abs_of_nonneg (by positivity)]; exact hk)
      linarith [show (k : ℝ) * (2 * (k : ℝ)) = 2 * (k : ℝ) ^ 2 by ring]
    have h3 : 2 * ((n : ℝ) ^ ((52 : ℝ) / 100) / 10) ^ 2 =
        (1 / 50) * (n : ℝ) ^ ((104 : ℝ) / 100) := by
      calc
        2 * ((n : ℝ) ^ ((52 : ℝ) / 100) / 10) ^ 2
            = (1 / 50) * ((n : ℝ) ^ ((52 : ℝ) / 100) * (n : ℝ) ^ ((52 : ℝ) / 100)) := by ring
        _ = (1 / 50) * (n : ℝ) ^ ((104 : ℝ) / 100) := by
            rw [← Real.rpow_add hnpos]; norm_num
    linarith
  have hnnz_lb : ((denseCols V).card : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 100) ≤
      ∑ i : Fin k, ∑ j : Fin n, ind i j := by
    rw [Finset.sum_comm]
    have hsub : ∑ j ∈ denseCols V, ∑ i : Fin k, ind i j ≤
        ∑ j ∈ (Finset.univ : Finset (Fin n)), ∑ i : Fin k, ind i j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by dsimp [ind]; split_ifs <;> norm_num
    have hdense : ((denseCols V).card : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 100) ≤
        ∑ j ∈ denseCols V, ∑ i : Fin k, ind i j := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [hcol_sum j]
      exact ((Finset.mem_filter.mp hj).2).le
    exact hdense.trans hsub
  have hrpow04_pos : 0 < (n : ℝ) ^ ((4 : ℝ) / 100) := Real.rpow_pos_of_pos hnpos _
  have hprod : ((denseCols V).card : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 100) ≤
      (1 / 50) * (n : ℝ) ^ ((104 : ℝ) / 100) := hnnz_lb.trans hnnz_ub
  have hsplit : (1 / 50) * (n : ℝ) ^ ((104 : ℝ) / 100) =
      ((n : ℝ) / 50) * (n : ℝ) ^ ((4 : ℝ) / 100) := by
    calc
      (1 / 50) * (n : ℝ) ^ ((104 : ℝ) / 100)
          = (1 / 50) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 100)) := by
            rw [← Real.rpow_add hnpos]; norm_num
      _ = ((n : ℝ) / 50) * (n : ℝ) ^ ((4 : ℝ) / 100) := by
            rw [Real.rpow_one]; ring
  exact le_of_mul_le_mul_right (by linarith) hrpow04_pos

private structure DecompState (k n : ℕ) where
  R : Finset (Fin k)
  C : Finset (Fin n)
  typeASizes : List ℝ
  typeBSteps : ℕ

private def DecompState.Inv {k n : ℕ} (V : Fin k → Fin n → ℝ) (st : DecompState k n) : Prop :=
  st.C ⊆ Finset.univ \ denseCols V ∧
  (∀ i ∉ st.R, ∀ j ∈ st.C, V i j = 0) ∧
  (∀ x ∈ st.typeASizes, 0 ≤ x ∧ x ≤ (n : ℝ) ^ ((7171 : ℝ) / 10000)) ∧
  (st.typeASizes.map (fun x ↦ x ^ ((332 : ℝ) / 1000))).sum ≤
    ((Finset.univ \ st.R).card : ℝ) ∧
  st.typeBSteps ≤ (Finset.univ \ st.R).card ∧
  (((Finset.univ \ denseCols V) \ st.C).card : ℝ) ≤
    st.typeASizes.sum + (st.typeBSteps : ℝ) * maxTypeBCols n

private lemma initDecompState_inv {k n : ℕ} (V : Fin k → Fin n → ℝ) :
    DecompState.Inv V ⟨Finset.univ, Finset.univ \ denseCols V, [], 0⟩ := by
  refine ⟨Finset.Subset.rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; simp at hi
  · intro x hx; simp at hx
  · simp
  · simp
  · simp

private lemma exists_terminal_decompState :
    ∃ N₁ : ℕ, 1000 ≤ N₁ ∧
      ∀ {n k : ℕ}, N₁ ≤ n →
        ∀ (V : Fin k → Fin n → ℝ),
          (k : ℝ) ≤ (n : ℝ) ^ ((52 : ℝ) / 100) / 10 →
          ∃ (st : DecompState k n) (L₁ L₂ : Finset (Fin k)) (M₁ M₂ : Finset (Fin n)),
            st.Inv V ∧
            Disjoint L₁ L₂ ∧ L₁ ∪ L₂ = st.R ∧
            Disjoint M₁ M₂ ∧ M₁ ∪ M₂ = st.C ∧
            (M₂.card : ℝ) ≤ (n : ℝ) ^ ((7171 : ℝ) / 10000) ∧
            (∀ j ∈ M₁,
              ∑ i ∈ L₁,
                (if ∑ j' ∈ M₁, V i j' ^ 2 = 0 then (0 : ℝ)
                 else V i j ^ 2 / ∑ j' ∈ M₁, V i j' ^ 2) <
                (n : ℝ) ^ (-(196 : ℝ) / 1000)) ∧
            (∀ i ∈ L₂, ∃ (hS : 0 < scaleCount n) (P : Fin (scaleCount n) → Finset st.C),
              ProbabilityTheory.HasScalesPartition (fun j : st.C ↦ V i j.1) P ∧
              ∀ (j : st.C), j.1 ∈ M₁ →
                j ∈ P ⟨scaleCount n - 1, Nat.sub_lt hS zero_lt_one⟩) ∧
            (((st.R.filter (fun i ↦ ∀ j ∈ M₁, V i j = 0)).card : ℝ) ≤
              (M₂.card : ℝ) ^ ((332 : ℝ) / 1000)) ∧
            (∀ i ∈ st.R.filter (fun i ↦ ∀ j ∈ M₁, V i j = 0),
              4 * (st.R.filter (fun i ↦ ∀ j ∈ M₁, V i j = 0)).card ^ 2 ≤
                (M₂.filter (fun j ↦ V i j ≠ 0)).card) := by
  classical
  obtain ⟨N₁, hN₁_ge, hpeel⟩ := exists_column_peeling_decomp_on
  refine ⟨N₁, hN₁_ge, fun {n k} hn V hk ↦ ?_⟩
  have hn1000 : 1000 ≤ n := hN₁_ge.trans hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  suffices h : ∀ m : ℕ, ∀ st : DecompState k n, st.R.card = m → st.Inv V →
      ∃ (st' : DecompState k n) (L₁ L₂ : Finset (Fin k)) (M₁ M₂ : Finset (Fin n)),
        st'.Inv V ∧
        Disjoint L₁ L₂ ∧ L₁ ∪ L₂ = st'.R ∧
        Disjoint M₁ M₂ ∧ M₁ ∪ M₂ = st'.C ∧
        (M₂.card : ℝ) ≤ (n : ℝ) ^ ((7171 : ℝ) / 10000) ∧
        (∀ j ∈ M₁,
          ∑ i ∈ L₁,
            (if ∑ j' ∈ M₁, V i j' ^ 2 = 0 then (0 : ℝ)
             else V i j ^ 2 / ∑ j' ∈ M₁, V i j' ^ 2) <
            (n : ℝ) ^ (-(196 : ℝ) / 1000)) ∧
        (∀ i ∈ L₂, ∃ (hS : 0 < scaleCount n) (P : Fin (scaleCount n) → Finset st'.C),
          ProbabilityTheory.HasScalesPartition (fun j : st'.C ↦ V i j.1) P ∧
          ∀ (j : st'.C), j.1 ∈ M₁ →
            j ∈ P ⟨scaleCount n - 1, Nat.sub_lt hS zero_lt_one⟩) ∧
        (((st'.R.filter (fun i ↦ ∀ j ∈ M₁, V i j = 0)).card : ℝ) ≤
          (M₂.card : ℝ) ^ ((332 : ℝ) / 1000)) ∧
        (∀ i ∈ st'.R.filter (fun i ↦ ∀ j ∈ M₁, V i j = 0),
          4 * (st'.R.filter (fun i ↦ ∀ j ∈ M₁, V i j = 0)).card ^ 2 ≤
            (M₂.filter (fun j ↦ V i j ≠ 0)).card) from
    h _ _ rfl (initDecompState_inv V)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro st hcard hinv
    obtain ⟨hC_sub, houtside_zero, hA_mem, hA_rpow, hB_steps, hcol_removed⟩ := hinv
    have hR_ub : (st.R.card : ℝ) ≤ (n : ℝ) ^ ((52 : ℝ) / 100) := by
      have h1 : (st.R.card : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (Finset.card_le_univ st.R).trans_eq (Fintype.card_fin k)
      have h2 : (n : ℝ) ^ ((52 : ℝ) / 100) / 10 ≤ (n : ℝ) ^ ((52 : ℝ) / 100) := by
        have hp : 0 ≤ (n : ℝ) ^ ((52 : ℝ) / 100) := Real.rpow_nonneg hnpos.le _
        linarith
      exact h1.trans (hk.trans h2)
    obtain ⟨L₁, L₂, M₁, M₂, hL_disj, hL_union, hM_disj, hM_union, hM₂_ub, hL₁_mass, hL₂_full⟩ :=
      hpeel hn V st.R st.C hR_ub
    have hL₂_scales : ∀ i ∈ L₂,
        ∃ (hS : 0 < scaleCount n) (P : Fin (scaleCount n) → Finset st.C),
          ProbabilityTheory.HasScalesPartition (fun j : st.C ↦ V i j.1) P ∧
          ∀ (j : st.C), j.1 ∈ M₁ →
            j ∈ P ⟨scaleCount n - 1, Nat.sub_lt hS zero_lt_one⟩ :=
      fun i hi ↦ (hL₂_full i hi).2
    let Z : Finset (Fin k) := st.R.filter (fun i ↦ ∀ j ∈ M₁, V i j = 0)
    have hM₁_sub_C : M₁ ⊆ st.C := by rw [← hM_union]; exact Finset.subset_union_left
    by_cases hcondA : ((M₂.card : ℝ) ^ ((332 : ℝ) / 1000)) < (Z.card : ℝ)
    · have hZ_pos : 0 < Z.card := Nat.cast_pos.mp
        (lt_of_le_of_lt (Real.rpow_nonneg (Nat.cast_nonneg _) _) hcondA)
      have hZ_sub_R : Z ⊆ st.R := Finset.filter_subset _ _
      have hZ_le_R : Z.card ≤ st.R.card := Finset.card_le_card hZ_sub_R
      have hcard_lt : (st.R \ Z).card < m := by
        rw [← hcard, Finset.card_sdiff_of_subset hZ_sub_R]; omega
      let st' : DecompState k n :=
        { R := st.R \ Z
          C := M₁
          typeASizes := (M₂.card : ℝ) :: st.typeASizes
          typeBSteps := st.typeBSteps }
      have hcompl_eq : Finset.univ \ (st.R \ Z) = (Finset.univ \ st.R) ∪ Z := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
        by_cases hxR : x ∈ st.R <;> tauto
      have hcompl_disj : Disjoint (Finset.univ \ st.R) Z :=
        Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ (Finset.mem_sdiff.mp hx1).2 (hZ_sub_R hx2)
      have hcompl_card : ((Finset.univ \ (st.R \ Z)).card : ℝ) =
          ((Finset.univ \ st.R).card : ℝ) + (Z.card : ℝ) := by
        rw [hcompl_eq, Finset.card_union_of_disjoint hcompl_disj, Nat.cast_add]
      have hinv' : st'.Inv V := by
        refine ⟨hM₁_sub_C.trans hC_sub, ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi j hjM₁
          rw [Finset.mem_sdiff] at hi
          by_cases hiR : i ∈ st.R
          · have hiZ : i ∈ Z := by by_contra hnotZ; exact hi ⟨hiR, hnotZ⟩
            exact (Finset.mem_filter.mp hiZ).2 j hjM₁
          · exact houtside_zero i hiR j (hM₁_sub_C hjM₁)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨Nat.cast_nonneg _, hM₂_ub⟩
          · exact hA_mem x hx'
        · dsimp [st']; rw [List.map_cons, List.sum_cons, hcompl_card]; linarith [hcondA.le]
        · dsimp [st']; rw [hcompl_eq, Finset.card_union_of_disjoint hcompl_disj]; omega
        · dsimp [st']
          have hsub_col : (Finset.univ \ denseCols V) \ M₁ ⊆
              ((Finset.univ \ denseCols V) \ st.C) ∪ M₂ := fun j hj ↦ by
            rw [Finset.mem_sdiff] at hj; rw [Finset.mem_union, Finset.mem_sdiff]
            by_cases hjC : j ∈ st.C
            · rw [← hM_union, Finset.mem_union] at hjC
              exact Or.inr (hjC.resolve_left hj.2)
            · exact Or.inl ⟨hj.1, hjC⟩
          have hcard_col : (((Finset.univ \ denseCols V) \ M₁).card : ℝ) ≤
              (((Finset.univ \ denseCols V) \ st.C).card : ℝ) + (M₂.card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hsub_col).trans
              (Finset.card_union_le ((Finset.univ \ denseCols V) \ st.C) M₂)
          linarith
      exact ih st'.R.card hcard_lt st' rfl hinv'
    · push Not at hcondA
      by_cases hcondB : ∃ iStar ∈ Z,
          (M₂.filter (fun j ↦ V iStar j ≠ 0)).card ≤ 4 * Z.card ^ 2
      · obtain ⟨iStar, hiStarZ, hsparseB⟩ := hcondB
        have hiStarR : iStar ∈ st.R := (Finset.mem_filter.mp hiStarZ).1
        have hcard_lt : (st.R.erase iStar).card < m := by
          rw [← hcard]; exact Finset.card_erase_lt_of_mem hiStarR
        let C' : Finset (Fin n) := st.C.filter (fun j ↦ V iStar j = 0)
        let st' : DecompState k n :=
          { R := st.R.erase iStar
            C := C'
            typeASizes := st.typeASizes
            typeBSteps := st.typeBSteps + 1 }
        have hcompl_eq : Finset.univ \ st.R.erase iStar = insert iStar (Finset.univ \ st.R) := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase,
            Finset.mem_insert]
          by_cases hxi : x = iStar <;> simp [hxi, hiStarR]
        have hiStar_not_compl : iStar ∉ Finset.univ \ st.R := by simp [hiStarR]
        have hinv' : st'.Inv V := by
          refine ⟨(Finset.filter_subset _ _).trans hC_sub, ?_, hA_mem, ?_, ?_, ?_⟩
          · intro i hi j hjC'
            obtain ⟨hjC, hj0⟩ := Finset.mem_filter.mp hjC'
            by_cases hxi : i = iStar
            · subst hxi; exact hj0
            · exact houtside_zero i (fun hr ↦ hi (Finset.mem_erase.mpr ⟨hxi, hr⟩)) j hjC
          · dsimp [st']
            rw [hcompl_eq, Finset.card_insert_of_notMem hiStar_not_compl]; push_cast; linarith
          · dsimp [st']
            rw [hcompl_eq, Finset.card_insert_of_notMem hiStar_not_compl]; omega
          · dsimp [st']
            have hstep_sub : st.C \ C' ⊆ M₂.filter (fun j ↦ V iStar j ≠ 0) := fun j hj ↦ by
              obtain ⟨hjC, hjnotC'⟩ := Finset.mem_sdiff.mp hj
              have hne0 : V iStar j ≠ 0 := fun h0 ↦ hjnotC' (Finset.mem_filter.mpr ⟨hjC, h0⟩)
              rw [← hM_union, Finset.mem_union] at hjC
              rcases hjC with hjM₁ | hjM₂
              · exact False.elim (hne0 ((Finset.mem_filter.mp hiStarZ).2 j hjM₁))
              · exact Finset.mem_filter.mpr ⟨hjM₂, hne0⟩
            have hstep_card : ((st.C \ C').card : ℝ) ≤ maxTypeBCols n := by
              have h1 : ((st.C \ C').card : ℝ) ≤ 4 * (Z.card : ℝ) ^ 2 := by
                exact_mod_cast (Finset.card_le_card hstep_sub).trans hsparseB
              have hZ_sq : (Z.card : ℝ) ^ 2 ≤ ((M₂.card : ℝ) ^ ((332 : ℝ) / 1000)) ^ 2 :=
                sq_le_sq.mpr (by
                  rw [abs_of_nonneg (Nat.cast_nonneg _),
                    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
                  exact hcondA)
              have hM₂_pow : (M₂.card : ℝ) ^ ((332 : ℝ) / 1000) ≤
                  ((n : ℝ) ^ ((7171 : ℝ) / 10000)) ^ ((332 : ℝ) / 1000) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hM₂_ub (by norm_num)
              have hM₂_sq : ((M₂.card : ℝ) ^ ((332 : ℝ) / 1000)) ^ 2 ≤
                  (((n : ℝ) ^ ((7171 : ℝ) / 10000)) ^ ((332 : ℝ) / 1000)) ^ 2 :=
                sq_le_sq.mpr (by
                  rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
                    abs_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hnpos.le _) _)]
                  exact hM₂_pow)
              dsimp [maxTypeBCols]; linarith
            have hcol_split : (Finset.univ \ denseCols V) \ C' ⊆
                ((Finset.univ \ denseCols V) \ st.C) ∪ (st.C \ C') := fun j hj ↦ by
              obtain ⟨hj0, hjnotC'⟩ := Finset.mem_sdiff.mp hj
              rw [Finset.mem_union]
              exact if hjC : j ∈ st.C then Or.inr (Finset.mem_sdiff.mpr ⟨hjC, hjnotC'⟩)
                else Or.inl (Finset.mem_sdiff.mpr ⟨hj0, hjC⟩)
            have hcol_le : (((Finset.univ \ denseCols V) \ C').card : ℝ) ≤
                (((Finset.univ \ denseCols V) \ st.C).card : ℝ) + ((st.C \ C').card : ℝ) := by
              exact_mod_cast (Finset.card_le_card hcol_split).trans (Finset.card_union_le _ _)
            push_cast; linarith
        exact ih st'.R.card hcard_lt st' rfl hinv'
      · push Not at hcondB
        exact ⟨st, L₁, L₂, M₁, M₂,
          ⟨hC_sub, houtside_zero, hA_mem, hA_rpow, hB_steps, hcol_removed⟩,
          hL_disj, hL_union, hM_disj, hM_union, hM₂_ub, hL₁_mass, hL₂_scales,
          hcondA, fun i hi ↦ (hcondB i hi).le⟩

/-- There exists an explicit dimension threshold `N₀ ≥ 1000` such that for every `n ≥ N₀` and
every essential cover `(V, μ)` of `{-1, 1}^n` with `k ≤ n^{0.52} / 10` hyperplanes, `V` admits
a structured decomposition `MatrixDecomp V`. -/
theorem exists_matrix_decomp :
    ∃ N₀ : ℕ, 1000 ≤ N₀ ∧
      ∀ {n k : ℕ}, N₀ ≤ n →
        ∀ {V : Fin k → Fin n → ℝ} {μ : Fin k → ℝ},
          SignCube.IsEssentialCover V μ →
          (k : ℝ) ≤ (n : ℝ) ^ ((52 : ℝ) / 100) / 10 →
          Nonempty (MatrixDecomp V) := by
  classical
  obtain ⟨N₁, hN₁_ge, hdecomp⟩ := exists_terminal_decompState
  obtain ⟨N₂, _, hN₂⟩ := exists_large_n_threshold
  refine ⟨max N₁ N₂, hN₁_ge.trans (le_max_left _ _), fun {n k} hn {V μ} hcov hk ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans hn
  have hn1000 : 1000 ≤ n := hN₁_ge.trans hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨htypeA_asymp, htypeB_asymp, hM₂_asymp⟩ := hN₂ n hn2
  obtain ⟨st, L₁, L₂, M₁, M₂, hinv, hL_disj, hL_union, hM_disj, hM_union, hM₂_ub,
    hL₁_mass, hL₂_scales, _, hZ_sparse⟩ := hdecomp hn1 V hk
  obtain ⟨hC_sub, houtside_zero, hA_mem, hA_rpow, hB_steps, hcol_removed⟩ := hinv
  let Z : Finset (Fin k) := st.R.filter (fun i ↦ ∀ j ∈ M₁, V i j = 0)
  have hZ_sub_R : Z ⊆ st.R := Finset.filter_subset _ _
  have hL₁_sub_R : L₁ ⊆ st.R := by rw [← hL_union]; exact Finset.subset_union_left
  have hL₂_sub_R : L₂ ⊆ st.R := by rw [← hL_union]; exact Finset.subset_union_right
  have hM₁_sub_C : M₁ ⊆ st.C := by rw [← hM_union]; exact Finset.subset_union_left
  have hM₂_sub_C : M₂ ⊆ st.C := by rw [← hM_union]; exact Finset.subset_union_right
  let K₁ : Finset (Fin k) := Finset.univ \ st.R
  let K₂ : Finset (Fin k) := Z
  let K₃ : Finset (Fin k) := L₁ \ Z
  let K₄ : Finset (Fin k) := L₂ \ Z
  let N₁_set : Finset (Fin n) := M₁
  let N₂_set : Finset (Fin n) := M₂
  let N₃_set : Finset (Fin n) := Finset.univ \ st.C
  let φ : Fin k → ℝ := fun i ↦
    if ∑ j ∈ M₁, V i j ^ 2 = 0 then 1 else 1 / Real.sqrt (∑ j ∈ M₁, V i j ^ 2)
  have hcol_sparse : ∀ j ∈ N₁_set ∪ N₂_set,
      ((BooleanCube.colSupport V j).card : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 100) := by
    intro j hj
    have hjC : j ∈ st.C := by rwa [← hM_union]
    have hj_not_dense : j ∉ denseCols V := (Finset.mem_sdiff.mp (hC_sub hjC)).2
    rw [denseCols, Finset.mem_filter] at hj_not_dense
    push Not at hj_not_dense
    exact hj_not_dense (Finset.mem_univ j)
  have hK₃_nz : ∀ i ∈ K₃, ∃ j ∈ N₁_set, V i j ≠ 0 := by
    intro i hi
    obtain ⟨hiL₁, hiZ⟩ := Finset.mem_sdiff.mp hi
    by_contra hall; push Not at hall
    exact hiZ (Finset.mem_filter.mpr ⟨hL₁_sub_R hiL₁, hall⟩)
  have hK₃_sum_pos : ∀ i ∈ K₃, 0 < ∑ j ∈ N₁_set, V i j ^ 2 := by
    intro i hi
    obtain ⟨j₀, hj₀, hv₀⟩ := hK₃_nz i hi
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hv₀)
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hj₀)
  have hφ_pos : ∀ i ∈ K₃, 0 < φ i := fun i _ ↦ by
    dsimp [φ]; split_ifs with h0
    · exact zero_lt_one
    · exact one_div_pos.mpr (Real.sqrt_pos.mpr
        (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm h0)))
  have hφ_norm : ∀ i ∈ K₃, φ i ^ 2 * ∑ j ∈ N₁_set, V i j ^ 2 = 1 := by
    intro i hi
    have hspos := hK₃_sum_pos i hi
    dsimp [φ, N₁_set]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hspos.ne'), div_pow, one_pow,
      Real.sq_sqrt hspos.le, one_div_mul_cancel hspos.ne']
  have hK₃_l2 :
      ∀ j ∈ N₁_set, ∑ i ∈ K₃, φ i ^ 2 * V i j ^ 2 < (n : ℝ) ^ (-(196 : ℝ) / 1000) := by
    intro j hj
    have hterm_eq : ∀ i ∈ K₃, φ i ^ 2 * V i j ^ 2 =
        if ∑ j' ∈ M₁, V i j' ^ 2 = 0 then (0 : ℝ) else V i j ^ 2 / ∑ j' ∈ M₁, V i j' ^ 2 := by
      intro i hi
      have hspos := hK₃_sum_pos i hi
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hspos.ne')]
      have hfn := hφ_norm i hi
      dsimp [N₁_set] at hfn
      rw [div_eq_mul_one_div, mul_comm]
      congr 1
      rw [eq_one_div_of_mul_eq_one_left hfn]
    rw [Finset.sum_congr rfl hterm_eq]
    have hsub_sum : ∑ i ∈ K₃,
        (if ∑ j' ∈ M₁, V i j' ^ 2 = 0 then (0 : ℝ) else V i j ^ 2 / ∑ j' ∈ M₁, V i j' ^ 2) ≤
        ∑ i ∈ L₁,
          (if ∑ j' ∈ M₁, V i j' ^ 2 = 0 then (0 : ℝ)
           else V i j ^ 2 / ∑ j' ∈ M₁, V i j' ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ by
        split_ifs
        · exact le_rfl
        · exact div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact hsub_sum.trans_lt (hL₁_mass j hj)
  have hK₃_linf :
      ∀ j ∈ N₁_set, ∑ i ∈ K₃, |φ i * V i j| < (n : ℝ) ^ (-(78 : ℝ) / 1000) := by
    intro j hj
    let S : Finset (Fin k) := K₃.filter (fun i : Fin k ↦ V i j ≠ 0)
    have hsum_abs_eq : ∑ i ∈ K₃, |φ i * V i j| = ∑ i ∈ S, |φ i * V i j| := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiS ↦ ?_
      have hv0 : V i j = 0 := by
        by_contra hne; exact hiS (Finset.mem_filter.mpr ⟨‹_›, hne⟩)
      simp [hv0]
    have hsum_sq_eq : ∑ i ∈ S, |φ i * V i j| ^ 2 = ∑ i ∈ K₃, φ i ^ 2 * V i j ^ 2 := by
      simp_rw [sq_abs, mul_pow]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiS ↦ ?_
      have hv0 : V i j = 0 := by
        by_contra hne; exact hiS (Finset.mem_filter.mpr ⟨‹_›, hne⟩)
      simp [hv0]
    have hScard_le : (S.card : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 100) := by
      have hsub : S ⊆ BooleanCube.colSupport V j :=
        fun _ hi ↦ BooleanCube.mem_colSupport_iff.mpr (Finset.mem_filter.mp hi).2
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (hcol_sparse j (Finset.mem_union_left _ hj))
    have hcs : (∑ i ∈ S, |φ i * V i j|) ^ 2 ≤
        (S.card : ℝ) * ∑ i ∈ S, |φ i * V i j| ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun i ↦ |φ i * V i j|)
    have hprod_lt : (S.card : ℝ) * ∑ i ∈ S, |φ i * V i j| ^ 2 <
        ((n : ℝ) ^ (-(78 : ℝ) / 1000)) ^ 2 := by
      rw [hsum_sq_eq]
      have h1 : (S.card : ℝ) * ∑ i ∈ K₃, φ i ^ 2 * V i j ^ 2 ≤
          (n : ℝ) ^ ((4 : ℝ) / 100) * ∑ i ∈ K₃, φ i ^ 2 * V i j ^ 2 :=
        mul_le_mul_of_nonneg_right hScard_le
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have h2 : (n : ℝ) ^ ((4 : ℝ) / 100) * ∑ i ∈ K₃, φ i ^ 2 * V i j ^ 2 <
          (n : ℝ) ^ ((4 : ℝ) / 100) * (n : ℝ) ^ (-(196 : ℝ) / 1000) :=
        mul_lt_mul_of_pos_left (hK₃_l2 j hj) (Real.rpow_pos_of_pos hnpos _)
      have h3 : (n : ℝ) ^ ((4 : ℝ) / 100) * (n : ℝ) ^ (-(196 : ℝ) / 1000) =
          ((n : ℝ) ^ (-(78 : ℝ) / 1000)) ^ 2 := by
        rw [sq, ← Real.rpow_add hnpos, ← Real.rpow_add hnpos]; norm_num
      linarith
    rw [hsum_abs_eq]
    have hsq_lt : (∑ i ∈ S, |φ i * V i j|) ^ 2 < ((n : ℝ) ^ (-(78 : ℝ) / 1000)) ^ 2 :=
      hcs.trans_lt hprod_lt
    have hrhs_pos : 0 < (n : ℝ) ^ (-(78 : ℝ) / 1000) := Real.rpow_pos_of_pos hnpos _
    have hlhs_nonneg : 0 ≤ ∑ i ∈ S, |φ i * V i j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith
  have hcompl_le_k : ((Finset.univ \ st.R).card : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Finset.card_le_univ (Finset.univ \ st.R)).trans_eq (Fintype.card_fin k)
  have hhalf_N₁ : (n : ℝ) / 2 ≤ N₁_set.card := by
    have htypeA_lt : st.typeASizes.sum < (n : ℝ) / 8 := by
      by_contra hge; push Not at hge
      let ξ : Fin st.typeASizes.length → ℝ := fun t ↦ st.typeASizes[t]
      have hξ0 : ∀ t, 0 ≤ ξ t := fun t ↦ (hA_mem _ (List.getElem_mem t.2)).1
      have hξA : ∀ t, ξ t ≤ (n : ℝ) ^ ((7171 : ℝ) / 10000) :=
        fun t ↦ (hA_mem _ (List.getElem_mem t.2)).2
      have hξsum : (n : ℝ) / 8 ≤ ∑ t : Fin st.typeASizes.length, ξ t := by
        simpa [ξ, Fin.sum_univ_getElem] using hge
      have hclaim := sum_rpow_ge_of_sum_ge (by norm_num : (0 : ℝ) < 332 / 1000)
        (by norm_num : (332 : ℝ) / 1000 ≤ 1) (Real.rpow_pos_of_pos hnpos _) hξ0 hξA hξsum
      have hpow_sum_eq : ∑ t : Fin st.typeASizes.length, (ξ t) ^ ((332 : ℝ) / 1000) =
          (st.typeASizes.map (fun x ↦ x ^ ((332 : ℝ) / 1000))).sum := by
        rw [← List.sum_ofFn]
        congr 1
        apply List.ext_getElem
        · simp
        · intro i _ _; simp [ξ]
      rw [hpow_sum_eq] at hclaim
      linarith
    have htypeB_lt : (st.typeBSteps : ℝ) * maxTypeBCols n < (n : ℝ) / 8 := by
      have hB_le_k : (st.typeBSteps : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast hB_steps.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))
      have hprod := mul_le_mul_of_nonneg_right (hB_le_k.trans hk) (maxTypeBCols_nonneg n)
      linarith
    have hN₂_lt : (N₂_set.card : ℝ) < (n : ℝ) / 8 := hM₂_ub.trans_lt hM₂_asymp
    have hN₄_le : ((denseCols V).card : ℝ) ≤ (n : ℝ) / 50 := card_denseCols_le hn1000 hcov hk
    have hN₃_sub : N₃_set ⊆ denseCols V ∪ ((Finset.univ \ denseCols V) \ st.C) := fun j hj ↦ by
      obtain ⟨hj_univ, hjnotC⟩ := Finset.mem_sdiff.mp hj
      rw [Finset.mem_union]
      exact if hjd : j ∈ denseCols V then Or.inl hjd
        else Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hj_univ, hjd⟩, hjnotC⟩)
    have hN₃_le : (N₃_set.card : ℝ) ≤ ((denseCols V).card : ℝ) +
        (((Finset.univ \ denseCols V) \ st.C).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hN₃_sub).trans (Finset.card_union_le _ _)
    have htot_card : (N₁_set.card : ℝ) + (N₂_set.card : ℝ) + (N₃_set.card : ℝ) = (n : ℝ) := by
      have h1 : (N₁_set ∪ N₂_set).card = N₁_set.card + N₂_set.card :=
        Finset.card_union_of_disjoint hM_disj
      have hdisj12_3 : Disjoint (N₁_set ∪ N₂_set) N₃_set := by
        rw [hM_union]; exact Finset.disjoint_sdiff
      have h2 : (N₁_set ∪ N₂_set ∪ N₃_set).card = (N₁_set ∪ N₂_set).card + N₃_set.card :=
        Finset.card_union_of_disjoint hdisj12_3
      have h3 : (N₁_set ∪ N₂_set ∪ N₃_set).card = n := by
        rw [hM_union, Finset.union_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin]
      exact_mod_cast (by omega : N₁_set.card + N₂_set.card + N₃_set.card = n)
    linarith
  exact
    ⟨{ K₁ := K₁, K₂ := K₂, K₃ := K₃, K₄ := K₄,
       N₁ := N₁_set, N₂ := N₂_set, N₃ := N₃_set, φ := φ,
       disj_K₁₂ := Finset.disjoint_sdiff.symm.mono_right hZ_sub_R
       disj_K₁₃ := Finset.disjoint_sdiff.symm.mono_right (Finset.sdiff_subset.trans hL₁_sub_R)
       disj_K₁₄ := Finset.disjoint_sdiff.symm.mono_right (Finset.sdiff_subset.trans hL₂_sub_R)
       disj_K₂₃ := Finset.disjoint_sdiff
       disj_K₂₄ := Finset.disjoint_sdiff
       disj_K₃₄ := hL_disj.mono Finset.sdiff_subset Finset.sdiff_subset
       union_K := by
         ext i
         simp only [K₁, K₂, K₃, K₄, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
         have hmemR : i ∈ st.R ↔ i ∈ L₁ ∨ i ∈ L₂ := by rw [← hL_union, Finset.mem_union]
         by_cases hiR : i ∈ st.R <;> by_cases hiZ : i ∈ Z <;> tauto
       disj_N₁₂ := hM_disj
       disj_N₁₃ := Finset.disjoint_sdiff.mono_left hM₁_sub_C
       disj_N₂₃ := Finset.disjoint_sdiff.mono_left hM₂_sub_C
       union_N := by
         dsimp [N₁_set, N₂_set, N₃_set]
         rw [hM_union, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
       half_le_card_N₁ := hhalf_N₁
       col_sparse := hcol_sparse
       K₁_zero := fun i hi j hj ↦ houtside_zero i (Finset.mem_sdiff.mp hi).2 j (hM_union ▸ hj)
       K₂_zero_N₁ := fun i hi j hj ↦ (Finset.mem_filter.mp hi).2 j hj
       K₂_sparse_N₂ := hZ_sparse
       K₃_nonzero := hK₃_nz
       φ_pos := hφ_pos
       φ_norm := hφ_norm
       K₃_small_l2 := hK₃_l2
       K₃_small_linf := hK₃_linf
       K₄_nonzero := by
         intro i hi
         obtain ⟨hiL₂, hiZ⟩ := Finset.mem_sdiff.mp hi
         by_contra hall; push Not at hall
         exact hiZ (Finset.mem_filter.mpr ⟨hL₂_sub_R hiL₂, hall⟩)
       K₄_many_scales := by
         intro i hi
         obtain ⟨hiL₂, _⟩ := Finset.mem_sdiff.mp hi
         obtain ⟨hS, P, hP, hsub⟩ := hL₂_scales i hiL₂
         let e : st.C ≃ ↥(N₁_set ∪ N₂_set) :=
           { toFun := fun x ↦ ⟨x.1, hM_union.symm ▸ x.2⟩
             invFun := fun x ↦ ⟨x.1, hM_union ▸ x.2⟩
             left_inv := fun _ ↦ rfl
             right_inv := fun _ ↦ rfl }
         refine ⟨hS, fun r ↦ (P r).map e.toEmbedding, hP.equiv e, fun j hj ↦ ?_⟩
         rw [Finset.mem_map]
         exact ⟨⟨j, hM_union.symm ▸ Finset.mem_union_left _ hj⟩,
           hsub ⟨j, hM_union.symm ▸ Finset.mem_union_left _ hj⟩ hj, rfl⟩ }⟩

end Proof

end Papers.arxiv_2105_13615
