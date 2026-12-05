module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Erhard, Guilherme Reis, "Stochastic
   processes with competing reinforcements", arXiv:2105.00880, https://arxiv.org/abs/2105.00880,
   DOI: https://doi.org/10.1214/24-aap2073. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00880.AntLocalization
import Mathlib.Analysis.PSeries

/-!
# Ant Random Walk: Theorem 1.2, Remark 1.3, and Figure 3–4 Examples

This module formalizes Theorem 1.2, Remark 1.3, and the 10-vertex
ladder example of Figure 3 and Figure 4 from Dirk Erhard and
Guilherme Reis, *Stochastic processes with competing reinforcements*, `arXiv:2105.00880`
(*Ann. Appl. Probab.*, DOI `10.1214/24-aap2073`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_00880.ant_rpow_add_one_phase_transition`,
  `ant_nczrCreateWeight_phase_transition`: **Theorem 1.2** for both
  $k^p + 1, k^q + 1$ and pure power weights $k^p, k^q$ ($0^p = 1$).
- `Papers.arxiv_2105_00880.ant_remark_1_3`: **Remark 1.3** showing summability of $W_1^{-1}$
  alone does not imply circuit trapping ($p = 2, q = 3$).
- `Papers.arxiv_2105_00880.fig1Graph`, `fig4CycleRHS`, `fig4CycleLHS`,
  `fig1Graph_joint_nonvacuity`: exact 10-vertex graph of **Figure 3**, disjoint
  directed 4-cycles of **Figure 4**, and joint non-vacuity witness for Theorems
  4.3 and 1.2.
- `Papers.arxiv_2105_00880.AntExpLocalizationConjecture`,
  `ant_exp_localization_of_maxDegree_mul_lt`: **Remark 4.5** open expectation for exponential
  weights $W_1(k) = e^{\beta k}$, $W_2(k) \le e^{\alpha k}$ under $\beta > \alpha > 0$, together
  with the unconditionally proved $\beta > \Delta(G)\alpha$ regime.

## Source correspondence

- `ER_Polynomial_Reinforcement_RW-R2.tex`, Section 1 (`\label{thm:example2}`, Remark 1.3, lines
  256--433) and Section 4 (Remark 4.5, lines 1029--1030).

## Formalization Notes

See `README.md#formalization-notes` (Theorem 1.2(1) for `nczrCreateWeight` requires
$0 \le p$ so `MemPLe` holds under $0^p = 1$).
-/

public section

namespace Papers.arxiv_2105_00880

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-! ### Section 1: Polynomial & Power Weights — Theorem 1.2
and Remark 1.3 -/
section Theorem12AndRemark13

variable {V : Type*}

private lemma not_isAcyclic_of_not_subsingleton_undirectedCircuit {G : SimpleGraph V}
    (htwo : ¬ Subsingleton (UndirectedCircuit G)) : ¬ G.IsAcyclic := by
  intro hacyc
  apply htwo
  refine ⟨fun C₁ _ ↦ ?_⟩
  rcases C₁.exists_walk with ⟨_, c, hc, _⟩
  exact False.elim (hacyc c hc)

private lemma rpow_add_one_bounds_of_nonpos {p : ℝ} (hp : p ≤ 0) (k : ℕ) :
    1 ≤ (k : ℝ) ^ p + 1 ∧ (k : ℝ) ^ p + 1 ≤ 2 := by
  have hnn : 0 ≤ (k : ℝ) ^ p := Real.rpow_nonneg (Nat.cast_nonneg k) p
  have hle : (k : ℝ) ^ p ≤ 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [Nat.cast_zero]; rcases eq_or_lt_of_le hp with rfl | hlt
      · simp
      · simp [Real.zero_rpow hlt.ne]
    · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk) hp
  exact ⟨by linarith, by linarith⟩

theorem memPLe_rpow_add_one_all {p : ℝ} : MemPLe (fun k : ℕ ↦ (k : ℝ) ^ p + 1) := by
  rcases le_or_gt 0 p with hp | hp
  · exact memPLe_rpow_add_one hp
  · rw [memPLe_def]
    refine ⟨fun k ↦ by linarith [(rpow_add_one_bounds_of_nonpos hp.le k).1], fun i hi ↦ ?_⟩
    refine ⟨2 * (i : ℝ), by exact_mod_cast mul_pos two_pos hi, fun a ↦ ?_⟩
    calc ∑ j : Fin i, ((a j : ℝ) ^ p + 1) ≤ ∑ _ : Fin i, (2 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ (rpow_add_one_bounds_of_nonpos hp.le (a j)).2
      _ = 2 * (i : ℝ) * 1 := by simp [mul_comm]
      _ ≤ 2 * (i : ℝ) * (((∑ j : Fin i, a j : ℕ) : ℝ) ^ p + 1) :=
          mul_le_mul_of_nonneg_left
            (rpow_add_one_bounds_of_nonpos hp.le (∑ j : Fin i, a j)).1
            (by positivity)

theorem memPGe_rpow_add_one_all {p : ℝ} : MemPGe (fun k : ℕ ↦ (k : ℝ) ^ p + 1) := by
  rcases le_or_gt 0 p with hp | hp
  · exact memPGe_rpow_add_one hp
  · rw [memPGe_def]
    refine ⟨fun k ↦ by linarith [(rpow_add_one_bounds_of_nonpos hp.le k).1], fun i hi ↦ ?_⟩
    refine ⟨1 / 2, by norm_num, fun a ↦ ?_⟩
    have hsum : (1 : ℝ) ≤ ∑ j : Fin i, ((a j : ℝ) ^ p + 1) := calc
      (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
      _ = ∑ _ : Fin i, (1 : ℝ) := by simp
      _ ≤ ∑ j : Fin i, ((a j : ℝ) ^ p + 1) :=
          Finset.sum_le_sum fun j _ ↦ (rpow_add_one_bounds_of_nonpos hp.le (a j)).1
    have h2 : ((∑ j : Fin i, a j : ℕ) : ℝ) ^ p + 1 ≤ 2 :=
      (rpow_add_one_bounds_of_nonpos hp.le (∑ j : Fin i, a j)).2
    linarith

theorem shiftBounded_rpow_add_one_all (p : ℝ) (N : ℕ) :
    ShiftBounded (fun k : ℕ ↦ (k : ℝ) ^ p + 1) N := by
  rcases le_or_gt 0 p with hp | hp
  · exact shiftBounded_rpow_add_one hp N
  · rw [shiftBounded_iff_abs_sub_le]
    refine ⟨2, by norm_num, fun m n _ ↦ ?_⟩
    have hm := (rpow_add_one_bounds_of_nonpos hp.le m).2
    have hn := (rpow_add_one_bounds_of_nonpos hp.le n).1
    linarith

theorem seriesSum_rpow_add_one_eq_top {p q : ℝ} (hpq : p ≤ 1 + q) :
    seriesSum (fun k : ℕ ↦ ((k : ℝ) ^ q + 1) / ((k : ℝ) ^ p + 1)) = ⊤ := by
  by_contra hne
  have hpos1 (k : ℕ) : 0 < (k : ℝ) ^ p + 1 := by
    have := Real.rpow_nonneg (Nat.cast_nonneg k) p; positivity
  have hpos2 (k : ℕ) : 0 < (k : ℝ) ^ q + 1 := by
    have := Real.rpow_nonneg (Nat.cast_nonneg k) q; positivity
  have hs := (seriesSum_lt_top_iff fun k ↦ div_nonneg (hpos2 k).le (hpos1 k).le).mp
    (lt_top_iff_ne_top.mpr hne)
  rcases le_or_gt p 0 with hp0 | hp0
  · have hhalf : ∀ k : ℕ, (1 / 2 : ℝ) ≤ ((k : ℝ) ^ q + 1) / ((k : ℝ) ^ p + 1) := fun k ↦ by
      have h1 := (rpow_add_one_bounds_of_nonpos hp0 k).2
      have h2 : (1 : ℝ) ≤ (k : ℝ) ^ q + 1 := by
        linarith [Real.rpow_nonneg (Nat.cast_nonneg k) q]
      rw [div_le_div_iff₀ (by norm_num) (hpos1 k)]; linarith
    have hlim := hs.tendsto_atTop_zero
    have hge : 1 / 2 ≤ (0 : ℝ) := ge_of_tendsto hlim (Filter.Eventually.of_forall hhalf)
    norm_num at hge
  · have hm_lt : ∀ k : ℕ, (1 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ))⁻¹ ≤
        (((k + 1 : ℕ) : ℝ) ^ q + 1) / (((k + 1 : ℕ) : ℝ) ^ p + 1) := fun k ↦ by
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rcases le_or_gt q 0 with hq0 | hq0
      · have hp1 : p ≤ 1 := by linarith
        have hden : ((k + 1 : ℕ) : ℝ) ^ p + 1 ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
          have := Real.rpow_le_rpow_of_exponent_le hk1 hp1
          rw [Real.rpow_one] at this; linarith
        have hnum : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ q + 1 := by
          linarith [Real.rpow_nonneg (Nat.cast_nonneg (k + 1)) q]
        calc (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹
            = 1 / (2 * ((k + 1 : ℕ) : ℝ)) := by ring
          _ ≤ (((k + 1 : ℕ) : ℝ) ^ q + 1) / (((k + 1 : ℕ) : ℝ) ^ p + 1) :=
              div_le_div₀ (by linarith) hnum (by positivity) hden
      · have hden : ((k + 1 : ℕ) : ℝ) ^ p + 1 ≤ 2 * ((k + 1 : ℕ) : ℝ) ^ p := by
          linarith [Real.one_le_rpow hk1 hp0.le]
        have hnum : ((k + 1 : ℕ) : ℝ) ^ q ≤ ((k + 1 : ℕ) : ℝ) ^ q + 1 := by linarith
        have hexp : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ ((k + 1 : ℕ) : ℝ) ^ (q - p) := by
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
        have hsub : ((k + 1 : ℕ) : ℝ) ^ (q - p) =
            ((k + 1 : ℕ) : ℝ) ^ q / ((k + 1 : ℕ) : ℝ) ^ p :=
          Real.rpow_sub hkpos q p
        calc (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹
            ≤ (1 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ q / ((k + 1 : ℕ) : ℝ) ^ p) := by
              rw [← hsub]; exact mul_le_mul_of_nonneg_left hexp (by norm_num)
          _ = ((k + 1 : ℕ) : ℝ) ^ q / (2 * ((k + 1 : ℕ) : ℝ) ^ p) := by ring
          _ ≤ (((k + 1 : ℕ) : ℝ) ^ q + 1) / (((k + 1 : ℕ) : ℝ) ^ p + 1) :=
              div_le_div₀ (by linarith [Real.rpow_nonneg hkpos.le q]) hnum (by positivity) hden
    have hs_inv : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) := by
      have h1 := ((summable_nat_add_iff 1).mpr hs).of_nonneg_of_le
        (fun k ↦ mul_nonneg (by norm_num) (inv_nonneg.mpr (Nat.cast_nonneg _))) hm_lt
      simpa using h1.const_smul (2 : ℝ)
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hs_inv)

theorem satisfiesA2_rpow_add_one_all {Δ N : ℕ} {p q : ℝ} (hpq : 1 + max q 0 < p) :
    SatisfiesA2 Δ N (fun k : ℕ ↦ (k : ℝ) ^ p + 1) (fun k : ℕ ↦ (k : ℝ) ^ q + 1) := by
  have hp1 : 1 < p := by linarith [le_max_right q 0]
  rcases le_or_gt 0 q with hq | hq
  · exact satisfiesA2_rpow_add_one (by linarith) hq (by linarith [le_max_left q 0])
  · let W₁ : ℕ → ℝ := fun k ↦ (k : ℝ) ^ p + 1
    let W₂ : ℕ → ℝ := fun k ↦ (k : ℝ) ^ q + 1
    have hW₁ : ∀ k, 0 < W₁ k := fun k ↦ by
      have := Real.rpow_nonneg (Nat.cast_nonneg k) p; dsimp only [W₁]; positivity
    have hW₂ : ∀ k, 0 < W₂ k := fun k ↦ by
      have := Real.rpow_nonneg (Nat.cast_nonneg k) q; dsimp only [W₂]; positivity
    have hsum1 : Summable (fun k : ℕ ↦ (W₁ k)⁻¹) := by
      rw [← summable_nat_add_iff 1]
      refine ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hp1)).of_nonneg_of_le
        (fun k ↦ inv_nonneg.mpr (hW₁ _).le) fun k ↦ ?_
      rw [one_div]; exact inv_anti₀ (by positivity) (by dsimp only [W₁]; linarith)
    have hA2_c := satisfiesA2_of_summable_inv_of_antitone (Δ := Δ) (N := N)
      hW₁ (fun _ ↦ zero_lt_two) hsum1 (fun _ _ _ ↦ le_rfl)
    obtain ⟨B, hB0, hB⟩ := (satisfiesA2_iff_exists_bound hW₁ (fun _ ↦ zero_lt_two)).mp hA2_c
    rw [satisfiesA2_iff_exists_bound hW₁ hW₂]
    refine ⟨B, hB0, fun d hd1 hd2 φ hφ ↦ ?_⟩
    obtain ⟨hs, htsum⟩ := hB d hd1 hd2 φ hφ
    have hterm : ∀ n : ℕ, upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n) ≤
        upsilonMinus (fun _ ↦ (2 : ℝ)) (φ n) / upsilonPlus W₁ (φ n) := fun n ↦ by
      refine div_le_div_of_nonneg_right ?_ (hφ.upsilonPlus_pos hW₁ n).le
      rw [upsilonMinus_def, upsilonMinus_def]
      exact Finset.sum_le_sum fun i _ ↦ by
        split_ifs
        · exact (rpow_add_one_bounds_of_nonpos hq.le _).2
        · exact le_rfl
    have hs' := hs.of_nonneg_of_le (fun n ↦ div_nonneg (IsPhiSeq.upsilonMinus_nonneg _ hW₂)
      (hφ.upsilonPlus_pos hW₁ n).le) hterm
    exact ⟨hs', (hs'.tsum_le_tsum hterm hs).trans htsum⟩

theorem memPGe_nczrCreateWeight_all {q : ℝ} : MemPGe (nczrCreateWeight q) := by
  rcases le_or_gt 0 q with hq | hq
  · exact memPGe_nczrCreateWeight hq
  · rw [memPGe_def]
    refine ⟨nczrCreateWeight_pos q, fun i hi ↦ ⟨1, zero_lt_one, fun a ↦ ?_⟩⟩
    have hanti : Antitone (nczrCreateWeight q) := fun m n hmn ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact le_rfl
        · rw [nczrCreateWeight_zero, nczrCreateWeight_of_pos q hn]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) hq.le
      · rw [nczrCreateWeight_of_pos q hm, nczrCreateWeight_of_pos q (lt_of_lt_of_le hm hmn)]
        exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hm) (by exact_mod_cast hmn) hq.le
    rw [one_mul]
    have hj : Fin i := ⟨0, hi⟩
    have hle : a hj ≤ ∑ j : Fin i, a j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ hj)
    exact (hanti hle).trans (Finset.single_le_sum (f := fun j : Fin i ↦ nczrCreateWeight q (a j))
      (fun _ _ ↦ (nczrCreateWeight_pos q _).le) (Finset.mem_univ hj))

theorem shiftBounded_nczrCreateWeight_all (q : ℝ) (N : ℕ) :
    ShiftBounded (nczrCreateWeight q) N := by
  rcases le_or_gt 0 q with hq | hq
  · exact shiftBounded_nczrCreateWeight hq N
  · rw [shiftBounded_iff_abs_sub_le]
    refine ⟨((N : ℝ) + 1) ^ (-q), by positivity, fun m n hmn ↦ ?_⟩
    rw [abs_le] at hmn
    have hle : n ≤ m + N := by omega
    have h1pow : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ (-q) :=
      Real.one_le_rpow (by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]) (by linarith)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [nczrCreateWeight_zero]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using h1pow
      · rw [nczrCreateWeight_of_pos q hn]
        have hn_le : (n : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ N + 1)
        calc (1 : ℝ) = ((n : ℝ) ^ (-q)) * (n : ℝ) ^ q := by
              rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
          _ ≤ ((N : ℝ) + 1) ^ (-q) * (n : ℝ) ^ q :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hn_le (by linarith))
                (Real.rpow_nonneg (by positivity) q)
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [nczrCreateWeight_zero, nczrCreateWeight_of_pos q hm]
        exact (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm) hq.le).trans
          (by simpa using h1pow)
      · rw [nczrCreateWeight_of_pos q hm, nczrCreateWeight_of_pos q hn]
        have hnm : (n : ℝ) ≤ ((N : ℝ) + 1) * (m : ℝ) := by
          have : (n : ℝ) ≤ (m : ℝ) + (N : ℝ) := by exact_mod_cast hle
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          nlinarith
        have hdn : ((n : ℝ) / ((N : ℝ) + 1)) ≤ (m : ℝ) := (div_le_iff₀' (by positivity)).mpr hnm
        calc (m : ℝ) ^ q ≤ ((n : ℝ) / ((N : ℝ) + 1)) ^ q :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hdn hq.le
          _ = ((N : ℝ) + 1) ^ (-q) * (n : ℝ) ^ q := by
              rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
                div_eq_mul_inv, mul_comm]

theorem seriesSum_nczrCreateWeight_eq_top {p q : ℝ} (hpq : p ≤ 1 + q) :
    seriesSum (fun k : ℕ ↦ nczrCreateWeight q k / nczrCreateWeight p k) = ⊤ := by
  by_contra hne
  have hs := (seriesSum_lt_top_iff fun k ↦
    div_nonneg (nczrCreateWeight_pos q k).le (nczrCreateWeight_pos p k).le).mp
    (lt_top_iff_ne_top.mpr hne)
  have hshift := ((summable_nat_add_iff 1).mpr hs).of_nonneg_of_le
    (fun k ↦ inv_nonneg.mpr (Nat.cast_nonneg (k + 1))) fun k ↦ by
      rw [nczrCreateWeight_of_pos q (Nat.succ_pos k), nczrCreateWeight_of_pos p (Nat.succ_pos k),
        ← Real.rpow_sub (by positivity), ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos k) (by linarith)
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hshift)

/-- **Theorem 1.2 (`\label{thm:example2}`, `ER_Polynomial_Reinforcement_RW-R2.tex`, line 256)** for
polynomial-plus-one weights $W_1(k) = k^p + 1$, $W_2(k) = k^q + 1$: on any finite connected graph
with at least two circuits (`¬ Subsingleton (UndirectedCircuit G)`),
1. if $p \le 1 + q$, then $\mathbb{P}(\mathrm{Monot}) = 0$;
2. if $p > 1 + \max\{q, 0\}$, then $\mathbb{P}(\mathrm{LocTrapp}) = 1$. -/
theorem ant_rpow_add_one_phase_transition [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) (htwo : ¬ Subsingleton (UndirectedCircuit G))
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (p q : ℝ)
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (x₀ : Fin N → V) :
    let W₁ : ℕ → ℝ := fun k ↦ (k : ℝ) ^ p + 1
    let W₂ : ℕ → ℝ := fun k ↦ (k : ℝ) ^ q + 1
    let hW₁ : ∀ k, 0 < W₁ k := fun k ↦ by
      have := Real.rpow_nonneg (Nat.cast_nonneg k) p; positivity
    let hW₂ : ∀ k, 0 < W₂ k := fun k ↦ by
      have := Real.rpow_nonneg (Nat.cast_nonneg k) q; positivity
    (p ≤ 1 + q → antLaw G hdeg N W₁ W₂ hW₁ hW₂ (antInitState x₀) (antMonotEvent V N) = 0) ∧
    (1 + max q 0 < p →
      antLaw G hdeg N W₁ W₂ hW₁ hW₂ (antInitState x₀) (antLocTrappEvent G N) = 1) := by
  classical
  let _ := Fintype.ofFinite V
  have hcyc := not_isAcyclic_of_not_subsingleton_undirectedCircuit htwo
  refine ⟨fun hpq ↦ ant_monotEvent_eq_zero_of_seriesSum_eq_top G hconn hcyc hdeg N _ _ _ _
    memPLe_rpow_add_one_all memPGe_rpow_add_one_all (shiftBounded_rpow_add_one_all q N)
    (seriesSum_rpow_add_one_eq_top hpq) x₀,
    fun hpq ↦ (ant_very_strong_localization G hconn hcyc hdeg N _ _ _ _
      (satisfiesA2_rpow_add_one_all hpq) x₀).2.2⟩

/-- **Theorem 1.2** for pure power weights `nczrCreateWeight p` ($0^p = 1$)
and `nczrCreateWeight q` ($0^q = 1$), requiring $0 \le p$ in part (1) so `MemPLe` holds. -/
theorem ant_nczrCreateWeight_phase_transition [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) (htwo : ¬ Subsingleton (UndirectedCircuit G))
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (p q : ℝ)
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (x₀ : Fin N → V) :
    (0 ≤ p → p ≤ 1 + q →
      antLaw G hdeg N (nczrCreateWeight p) (nczrCreateWeight q)
        (nczrCreateWeight_pos p) (nczrCreateWeight_pos q)
        (antInitState x₀) (antMonotEvent V N) = 0) ∧
    (1 + max q 0 < p →
      antLaw G hdeg N (nczrCreateWeight p) (nczrCreateWeight q)
        (nczrCreateWeight_pos p) (nczrCreateWeight_pos q)
        (antInitState x₀) (antLocTrappEvent G N) = 1) := by
  classical
  let _ := Fintype.ofFinite V
  have hcyc := not_isAcyclic_of_not_subsingleton_undirectedCircuit htwo
  refine ⟨fun hp0 hpq ↦ ant_monotEvent_eq_zero_of_seriesSum_eq_top G hconn hcyc hdeg N _ _ _ _
    (memPLe_nczrCreateWeight hp0) memPGe_nczrCreateWeight_all
    (shiftBounded_nczrCreateWeight_all q N) (seriesSum_nczrCreateWeight_eq_top hpq) x₀,
    fun hpq ↦ (ant_very_strong_localization G hconn hcyc hdeg N _ _ _ _
      (satisfiesA2_nczrCreateWeight hpq) x₀).2.2⟩

/-- **Remark 1.3 (`ER_Polynomial_Reinforcement_RW-R2.tex`, lines 302--304)**: summability of
$W_1^{-1}$ alone does not imply circuit trapping (`p = 2, q = 3` gives $\Sigma(W_1^{-1}) < \infty$
while $\mathbb{P}(\mathrm{Monot}) = 0$). -/
theorem ant_remark_1_3 [Finite V] (G : SimpleGraph V) (hconn : G.Connected)
    (hcyc : ¬ G.IsAcyclic) (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (x₀ : Fin N → V) :
    let W₁ : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (2 : ℝ) + 1
    let W₂ : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (3 : ℝ) + 1
    let hW₁ : ∀ k, 0 < W₁ k := fun k ↦ by positivity
    let hW₂ : ∀ k, 0 < W₂ k := fun k ↦ by positivity
    Summable (fun k : ℕ ↦ (W₁ k)⁻¹) ∧
      antLaw G hdeg N W₁ W₂ hW₁ hW₂ (antInitState x₀) (antMonotEvent V N) = 0 := by
  intro W₁ W₂ hW₁ hW₂
  have hs1 : Summable (fun k : ℕ ↦ (W₁ k)⁻¹) := by
    rw [← summable_nat_add_iff 1]
    refine ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 2))).of_nonneg_of_le
      (fun k ↦ inv_nonneg.mpr (hW₁ _).le) fun k ↦ ?_
    rw [one_div]; exact inv_anti₀ (by positivity) (by dsimp only [W₁]; linarith)
  refine ⟨hs1, ant_monotEvent_eq_zero_of_seriesSum_eq_top G hconn hcyc hdeg N W₁ W₂ hW₁ hW₂
    (memPLe_rpow_add_one (by norm_num)) (memPGe_rpow_add_one (by norm_num))
    (shiftBounded_rpow_add_one (by norm_num) N) (seriesSum_rpow_add_one_eq_top (by norm_num)) x₀⟩

end Theorem12AndRemark13

/-! ### Section 2: Figure 3 and Figure 4
10-Vertex Witness -/
section Figure3And4

private def fig1EdgePairs : List (Fin 10 × Fin 10) :=
  [(0, 1), (0, 2), (1, 3), (2, 3), (2, 4), (3, 5), (4, 5),
   (0, 6), (1, 7), (6, 7), (6, 8), (7, 9), (8, 9)]

/-- Exact 10-vertex graph from **Figure 3** (`\label{fig:1}`,
`ER_Polynomial_Reinforcement_RW-R2.tex`, lines 308--371), indexing vertices `a..j` as `0..9`. -/
def fig1Graph : SimpleGraph (Fin 10) where
  Adj u v := (u, v) ∈ fig1EdgePairs ∨ (v, u) ∈ fig1EdgePairs
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by
    rcases h with h | h <;> fin_cases v <;> simp [fig1EdgePairs] at h⟩

theorem fig1Graph_adj (u v : Fin 10) :
    fig1Graph.Adj u v ↔
      (u, v) ∈ ([(0, 1), (0, 2), (1, 3), (2, 3), (2, 4), (3, 5), (4, 5),
        (0, 6), (1, 7), (6, 7), (6, 8), (7, 9), (8, 9)] : List (Fin 10 × Fin 10)) ∨
      (v, u) ∈ ([(0, 1), (0, 2), (1, 3), (2, 3), (2, 4), (3, 5), (4, 5),
        (0, 6), (1, 7), (6, 7), (6, 8), (7, 9), (8, 9)] : List (Fin 10 × Fin 10)) := by
  rfl

/-- Decidable adjacency relation for `fig1Graph`. -/
instance instDecidableRelFig1GraphAdj : DecidableRel fig1Graph.Adj := fun u v ↦
  decidable_of_iff _ (fig1Graph_adj u v).symm

private lemma fig1_adj_01 : fig1Graph.Adj 0 1 := by rw [fig1Graph_adj]; decide
private lemma fig1_adj_02 : fig1Graph.Adj 0 2 := by rw [fig1Graph_adj]; decide
private lemma fig1_adj_13 : fig1Graph.Adj 1 3 := by rw [fig1Graph_adj]; decide
private lemma fig1_adj_24 : fig1Graph.Adj 2 4 := by rw [fig1Graph_adj]; decide
private lemma fig1_adj_35 : fig1Graph.Adj 3 5 := by rw [fig1Graph_adj]; decide
private lemma fig1_adj_06 : fig1Graph.Adj 0 6 := by rw [fig1Graph_adj]; decide
private lemma fig1_adj_67 : fig1Graph.Adj 6 7 := by rw [fig1Graph_adj]; decide
private lemma fig1_adj_68 : fig1Graph.Adj 6 8 := by rw [fig1Graph_adj]; decide
private lemma fig1_adj_79 : fig1Graph.Adj 7 9 := by rw [fig1Graph_adj]; decide

theorem fig1Graph_connected : fig1Graph.Connected := by
  have h0 : ∀ x : Fin 10, fig1Graph.Reachable 0 x := fun x ↦ by
    fin_cases x
    · exact SimpleGraph.Reachable.refl 0
    · exact fig1_adj_01.reachable
    · exact fig1_adj_02.reachable
    · exact fig1_adj_01.reachable.trans fig1_adj_13.reachable
    · exact fig1_adj_02.reachable.trans fig1_adj_24.reachable
    · exact (fig1_adj_01.reachable.trans fig1_adj_13.reachable).trans fig1_adj_35.reachable
    · exact fig1_adj_06.reachable
    · exact fig1_adj_06.reachable.trans fig1_adj_67.reachable
    · exact fig1_adj_06.reachable.trans fig1_adj_68.reachable
    · exact (fig1_adj_06.reachable.trans fig1_adj_67.reachable).trans fig1_adj_79.reachable
  exact SimpleGraph.Connected.mk fun u v ↦ (h0 u).symm.trans (h0 v)

theorem fig1Graph_maxDegree [DecidableRel fig1Graph.Adj] : fig1Graph.maxDegree = 3 := by
  have hnf : ∀ v : Fin 10, fig1Graph.neighborFinset v = match v with
      | 0 => {1, 2, 6}
      | 1 => {0, 3, 7}
      | 2 => {0, 3, 4}
      | 3 => {1, 2, 5}
      | 4 => {2, 5}
      | 5 => {3, 4}
      | 6 => {0, 7, 8}
      | 7 => {1, 6, 9}
      | 8 => {6, 9}
      | 9 => {7, 8} := fun v ↦ by
    ext w
    rw [SimpleGraph.mem_neighborFinset, fig1Graph_adj]
    fin_cases v <;> fin_cases w <;> simp [Fin.ext_iff]
  have hdeg : ∀ v : Fin 10, fig1Graph.degree v ≤ 3 := fun v ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf v]
    fin_cases v <;> decide
  have hdeg0 : fig1Graph.degree 0 = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf 0]; decide
  exact le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le fig1Graph 3 hdeg)
    (hdeg0 ▸ fig1Graph.degree_le_maxDegree 0)

/-- Right-hand directed 4-cycle `(c, d, f, e)` from **Figure 4**
(`ER_Polynomial_Reinforcement_RW-R2.tex`, lines 420--423). -/
def fig4CycleRHS : List (Fin 10) := [2, 3, 5, 4]

/-- Left-hand directed 4-cycle `(g, i, j, h)` from **Figure 4**
(`ER_Polynomial_Reinforcement_RW-R2.tex`, lines 425--428). -/
def fig4CycleLHS : List (Fin 10) := [6, 8, 9, 7]

private theorem fig4CycleRHS_def : fig4CycleRHS = [2, 3, 5, 4] := by rfl
private theorem fig4CycleLHS_def : fig4CycleLHS = [6, 8, 9, 7] := by rfl

theorem fig4Cycles_properties :
    fig1Graph.toDigraph.IsDirectedCycle fig4CycleRHS ∧
    fig1Graph.toDigraph.IsDirectedCycle fig4CycleLHS ∧
    List.Disjoint fig4CycleRHS fig4CycleLHS ∧
    ¬ fig1Graph.IsAcyclic ∧
    ¬ Subsingleton (UndirectedCircuit fig1Graph) := by
  have hR : fig1Graph.toDigraph.IsDirectedCycle fig4CycleRHS := by
    rw [fig4CycleRHS_def]
    refine ⟨by decide, by decide, ?_, ?_⟩ <;>
      simp [List.isChain_cons_cons, SimpleGraph.toDigraph_adj, fig1Graph_adj]
  have hL : fig1Graph.toDigraph.IsDirectedCycle fig4CycleLHS := by
    rw [fig4CycleLHS_def]
    refine ⟨by decide, by decide, ?_, ?_⟩ <;>
      simp [List.isChain_cons_cons, SimpleGraph.toDigraph_adj, fig1Graph_adj]
  have hD : List.Disjoint fig4CycleRHS fig4CycleLHS := by
    intro v hv1 hv2
    rw [fig4CycleRHS_def] at hv1
    rw [fig4CycleLHS_def] at hv2
    fin_cases v <;> simp at hv1 hv2
  let wR : fig1Graph.Walk 2 2 :=
    .cons (by rw [fig1Graph_adj]; decide : fig1Graph.Adj 2 3)
      (.cons (by rw [fig1Graph_adj]; decide : fig1Graph.Adj 3 5)
        (.cons (by rw [fig1Graph_adj]; decide : fig1Graph.Adj 5 4)
          (.cons (by rw [fig1Graph_adj]; decide : fig1Graph.Adj 4 2) .nil)))
  let wL : fig1Graph.Walk 6 6 :=
    .cons (by rw [fig1Graph_adj]; decide : fig1Graph.Adj 6 8)
      (.cons (by rw [fig1Graph_adj]; decide : fig1Graph.Adj 8 9)
        (.cons (by rw [fig1Graph_adj]; decide : fig1Graph.Adj 9 7)
          (.cons (by rw [fig1Graph_adj]; decide : fig1Graph.Adj 7 6) .nil)))
  have hcR : wR.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨?_, ?_, by decide⟩
    · simp [wR]
    · simp [wR]
  have hcL : wL.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨?_, ?_, by decide⟩
    · simp [wL]
    · simp [wL]
  have htwo : ¬ Subsingleton (UndirectedCircuit fig1Graph) := fun hsub ↦ by
    have heq := congrArg (fun C : UndirectedCircuit fig1Graph ↦ s((2 : Fin 10), 3) ∈ C.edgeSet)
      (hsub.elim (UndirectedCircuit.ofWalk wR hcR) (UndirectedCircuit.ofWalk wL hcL))
    rw [UndirectedCircuit.edgeSet_ofWalk, UndirectedCircuit.edgeSet_ofWalk] at heq
    have hmemR : s((2 : Fin 10), 3) ∈ wR.edges := by simp [wR]
    have hmemL : s((2 : Fin 10), 3) ∉ wL.edges := by simp [wL]
    exact hmemL ((eq_iff_iff.mp heq).mp hmemR)
  exact ⟨hR, hL, hD, not_isAcyclic_of_not_subsingleton_undirectedCircuit htwo, htwo⟩

/-- Alternating 8-periodic two-walker trajectory on Figure 4 cycling around `[2, 3, 5, 4]` and
`[6, 8, 9, 7]`. -/
def fig4Positions (n : ℕ) : Fin 2 → Fin 10
  | 0 => fig4CycleRHS.get ⟨(n / 2 + n % 2) % 4, Nat.mod_lt _ (by decide)⟩
  | 1 => fig4CycleLHS.get ⟨(n / 2) % 4, Nat.mod_lt _ (by decide)⟩

/-- Crossing-number sequence generated along `fig4Positions` from zero initial crossings. -/
noncomputable def fig4Cross (n : ℕ) : Fin 10 → Fin 10 → ℤ :=
  Nat.rec (fun _ _ ↦ 0) (fun k c ↦
    let j : Fin 2 := ⟨k % 2, Nat.mod_lt _ (by decide)⟩
    antCrossUpdate c (fig4Positions k j) (fig4Positions (k + 1) j)) n

private lemma fig4Positions_mod8 (n : ℕ) : fig4Positions n = fig4Positions (n % 8) := by
  funext j
  fin_cases j
  · simp only [fig4Positions]
    congr 2; omega
  · simp only [fig4Positions]
    congr 2; omega

private lemma fig4Positions_eval_cases (n : ℕ) :
    (n % 8 = 0 ∧ fig4Positions n = ![2, 6] ∧ fig4Positions (n + 1) = ![3, 6]) ∨
    (n % 8 = 1 ∧ fig4Positions n = ![3, 6] ∧ fig4Positions (n + 1) = ![3, 8]) ∨
    (n % 8 = 2 ∧ fig4Positions n = ![3, 8] ∧ fig4Positions (n + 1) = ![5, 8]) ∨
    (n % 8 = 3 ∧ fig4Positions n = ![5, 8] ∧ fig4Positions (n + 1) = ![5, 9]) ∨
    (n % 8 = 4 ∧ fig4Positions n = ![5, 9] ∧ fig4Positions (n + 1) = ![4, 9]) ∨
    (n % 8 = 5 ∧ fig4Positions n = ![4, 9] ∧ fig4Positions (n + 1) = ![4, 7]) ∨
    (n % 8 = 6 ∧ fig4Positions n = ![4, 7] ∧ fig4Positions (n + 1) = ![2, 7]) ∨
    (n % 8 = 7 ∧ fig4Positions n = ![2, 7] ∧ fig4Positions (n + 1) = ![2, 6]) := by
  have h1 : (n + 1) % 8 = (n % 8 + 1) % 8 := by omega
  rw [fig4Positions_mod8 n, fig4Positions_mod8 (n + 1), h1]
  rcases (by omega : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
    n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) with
    h | h | h | h | h | h | h | h <;> rw [h]
  · left; exact ⟨rfl, by ext j; fin_cases j <;> simp [fig4Positions, fig4CycleRHS_def,
      fig4CycleLHS_def], by ext j; fin_cases j <;> simp [fig4Positions, fig4CycleRHS_def,
      fig4CycleLHS_def]⟩
  · right; left; exact ⟨rfl, by ext j; fin_cases j <;> simp [fig4Positions, fig4CycleRHS_def,
      fig4CycleLHS_def], by ext j; fin_cases j <;> simp [fig4Positions, fig4CycleRHS_def,
      fig4CycleLHS_def]⟩
  · right; right; left; exact ⟨rfl, by ext j; fin_cases j <;> simp [fig4Positions,
      fig4CycleRHS_def, fig4CycleLHS_def], by ext j; fin_cases j <;> simp [fig4Positions,
      fig4CycleRHS_def, fig4CycleLHS_def]⟩
  · right; right; right; left; exact ⟨rfl, by ext j; fin_cases j <;> simp [fig4Positions,
      fig4CycleRHS_def, fig4CycleLHS_def], by ext j; fin_cases j <;> simp [fig4Positions,
      fig4CycleRHS_def, fig4CycleLHS_def]⟩
  · right; right; right; right; left; exact ⟨rfl, by ext j; fin_cases j <;> simp [fig4Positions,
      fig4CycleRHS_def, fig4CycleLHS_def], by ext j; fin_cases j <;> simp [fig4Positions,
      fig4CycleRHS_def, fig4CycleLHS_def]⟩
  · right; right; right; right; right; left; exact ⟨rfl, by ext j; fin_cases j <;>
      simp [fig4Positions, fig4CycleRHS_def, fig4CycleLHS_def], by ext j; fin_cases j <;>
      simp [fig4Positions, fig4CycleRHS_def, fig4CycleLHS_def]⟩
  · right; right; right; right; right; right; left; exact ⟨rfl, by ext j; fin_cases j <;>
      simp [fig4Positions, fig4CycleRHS_def, fig4CycleLHS_def], by ext j; fin_cases j <;>
      simp [fig4Positions, fig4CycleRHS_def, fig4CycleLHS_def]⟩
  · right; right; right; right; right; right; right; exact ⟨rfl, by ext j; fin_cases j <;>
      simp [fig4Positions, fig4CycleRHS_def, fig4CycleLHS_def], by ext j; fin_cases j <;>
      simp [fig4Positions, fig4CycleRHS_def, fig4CycleLHS_def]⟩

private lemma cycleRHS_arcSet_eq :
    cycleListArcSet fig4CycleRHS = {(2, 3), (3, 5), (5, 4), (4, 2)} := by
  ext ⟨u, v⟩; rw [mem_cycleListArcSet_iff, fig4CycleRHS_def]; fin_cases u <;> fin_cases v <;> decide

private lemma cycleLHS_arcSet_eq :
    cycleListArcSet fig4CycleLHS = {(6, 8), (8, 9), (9, 7), (7, 6)} := by
  ext ⟨u, v⟩; rw [mem_cycleListArcSet_iff, fig4CycleLHS_def]; fin_cases u <;> fin_cases v <;> decide

private lemma fig4Positions_mem_cycles (n : ℕ) :
    fig4Positions n 0 ∈ fig4CycleRHS ∧ fig4Positions n 1 ∈ fig4CycleLHS := by
  rw [fig4CycleRHS_def, fig4CycleLHS_def]
  rcases fig4Positions_eval_cases n with
    ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ |
    ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ <;>
    · rw [h0]; exact ⟨by decide, by decide⟩

private lemma fig4Positions_step_cases (n : ℕ) :
    (fig4Positions n 0 = fig4Positions (n + 1) 0 ∨
      (fig4Positions n 0, fig4Positions (n + 1) 0) ∈ cycleListArcSet fig4CycleRHS) ∧
    (fig4Positions n 1 = fig4Positions (n + 1) 1 ∨
      (fig4Positions n 1, fig4Positions (n + 1) 1) ∈ cycleListArcSet fig4CycleLHS) := by
  rw [cycleRHS_arcSet_eq, cycleLHS_arcSet_eq]
  rcases fig4Positions_eval_cases n with
    ⟨_, h0, h1⟩ | ⟨_, h0, h1⟩ | ⟨_, h0, h1⟩ | ⟨_, h0, h1⟩ |
    ⟨_, h0, h1⟩ | ⟨_, h0, h1⟩ | ⟨_, h0, h1⟩ | ⟨_, h0, h1⟩ <;>
    · rw [h0, h1]; simp

/-- Joint non-vacuity witness on the 10-vertex **Figure 3–4** graph with $N = 2$ walkers and $p
= 3, q = 1$: all hypotheses of **Theorem 4.3** and
**Theorem 1.2** hold simultaneously with $\mathbb{P}(\mathrm{Monot}) = 1$,
$\mathbb{P}(\mathrm{LocTrapp}) = 1$, and a concrete non-empty trajectory in `antLocTrappEvent`
localized on the two disjoint Figure 4 directed 4-cycles `[c, d, f, e]` and `[g, i, j, h]`. -/
theorem fig1Graph_joint_nonvacuity :
    let hdeg : ∀ v : Fin 10, (fig1Graph.neighborSet v).Nonempty :=
      nonempty_neighborSet_of_connected fig1Graph_connected
    let W₁ : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (3 : ℝ) + 1
    let W₂ : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (1 : ℝ) + 1
    let hW₁ : ∀ k, 0 < W₁ k := fun k ↦ by positivity
    let hW₂ : ∀ k, 0 < W₂ k := fun k ↦ by positivity
    let x₀ : Fin 2 → Fin 10 := ![2, 6]
    fig1Graph.Connected ∧ fig1Graph.maxDegree = 3 ∧
      ¬ fig1Graph.IsAcyclic ∧ ¬ Subsingleton (UndirectedCircuit fig1Graph) ∧
      SatisfiesA2 fig1Graph.maxDegree 2 W₁ W₂ ∧ Summable (fun k : ℕ ↦ (W₁ k)⁻¹) ∧
      antLaw fig1Graph hdeg 2 W₁ W₂ hW₁ hW₂ (antInitState x₀) (antMonotEvent (Fin 10) 2) = 1 ∧
      antLaw fig1Graph hdeg 2 W₁ W₂ hW₁ hW₂ (antInitState x₀) (antLocTrappEvent fig1Graph 2) = 1 ∧
      (fun n : ℕ ↦ (fig4Positions n, fig4Cross n)) ∈ antLocTrappEvent fig1Graph 2 := by
  intro hdeg W₁ W₂ hW₁ hW₂ x₀
  have hcyc := fig4Cycles_properties.2.2.2.1
  have htwo := fig4Cycles_properties.2.2.2.2
  have hA2 : SatisfiesA2 fig1Graph.maxDegree 2 W₁ W₂ :=
    satisfiesA2_rpow_add_one (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hmon, hsum, hloc⟩ :=
    ant_very_strong_localization fig1Graph fig1Graph_connected hcyc hdeg 2 W₁ W₂ hW₁ hW₂ hA2 x₀
  have hstep_arc : ∀ n : ℕ,
      let j : Fin 2 := ⟨n % 2, Nat.mod_lt _ (by decide)⟩
      fig4Positions n j ≠ fig4Positions (n + 1) j ∧
      (fig4Positions n j, fig4Positions (n + 1) j) ∈
        cycleListArcSet fig4CycleRHS ∪ cycleListArcSet fig4CycleLHS ∧
      (fig4Positions (n + 1) j, fig4Positions n j) ∉
        cycleListArcSet fig4CycleRHS ∪ cycleListArcSet fig4CycleLHS := fun n ↦ by
    dsimp only
    have hmod2 : (⟨n % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
        ⟨(n % 8) % 2, Nat.mod_lt _ (by decide)⟩ := Fin.ext (by simp)
    rw [hmod2, cycleRHS_arcSet_eq, cycleLHS_arcSet_eq]
    rcases fig4Positions_eval_cases n with
      ⟨hm, h0, h1⟩ | ⟨hm, h0, h1⟩ | ⟨hm, h0, h1⟩ | ⟨hm, h0, h1⟩ |
      ⟨hm, h0, h1⟩ | ⟨hm, h0, h1⟩ | ⟨hm, h0, h1⟩ | ⟨hm, h0, h1⟩ <;>
      · rw [hm, h0, h1]; decide
  have hmon_fig4 : (fun n : ℕ ↦ (fig4Positions n, fig4Cross n)) ∈ antMonotEvent (Fin 10) 2 := by
    rw [antMonotEvent_def]
    refine ⟨0, fun u v ↦ ?_⟩
    by_cases huv : (u, v) ∈ cycleListArcSet fig4CycleRHS ∪ cycleListArcSet fig4CycleLHS
    · left
      have hstep_le : ∀ n : ℕ, fig4Cross n u v ≤ fig4Cross (n + 1) u v := fun n ↦ by
        set j : Fin 2 := ⟨n % 2, Nat.mod_lt _ (by decide)⟩
        set a := fig4Positions n j
        set b := fig4Positions (n + 1) j
        change fig4Cross n u v ≤ antCrossUpdate (fig4Cross n) a b u v
        obtain ⟨hne_ab, _, hnot_rev⟩ := hstep_arc n
        by_cases hvu : u = b ∧ v = a
        · exfalso; rw [hvu.1, hvu.2] at huv; exact hnot_rev huv
        · by_cases huv' : u = a ∧ v = b
          · rcases huv' with ⟨rfl, rfl⟩; rw [antCrossUpdate_self _ (show a ≠ b from hne_ab)]; omega
          · rw [antCrossUpdate_other _ huv' hvu]
      intro n₁ n₂ _ hn₂
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn₂
      induction d with
      | zero => simp
      | succ d ih => exact (ih (Nat.le_add_right n₁ d)).trans (hstep_le (n₁ + d))
    · right
      have hstep_le : ∀ n : ℕ, fig4Cross (n + 1) u v ≤ fig4Cross n u v := fun n ↦ by
        set j : Fin 2 := ⟨n % 2, Nat.mod_lt _ (by decide)⟩
        set a := fig4Positions n j
        set b := fig4Positions (n + 1) j
        change antCrossUpdate (fig4Cross n) a b u v ≤ fig4Cross n u v
        obtain ⟨hne_ab, harc, _⟩ := hstep_arc n
        by_cases huv' : u = a ∧ v = b
        · exfalso; rw [huv'.1, huv'.2] at huv; exact huv harc
        · by_cases hvu : u = b ∧ v = a
          · rcases hvu with ⟨rfl, rfl⟩; rw [antCrossUpdate_symm _ (show a ≠ b from hne_ab)]; omega
          · rw [antCrossUpdate_other _ huv' hvu]
      intro n₁ n₂ _ hn₂
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn₂
      induction d with
      | zero => simp
      | succ d ih => exact (hstep_le (n₁ + d)).trans (ih (Nat.le_add_right n₁ d))
  let Cfn : Fin 2 → List (Fin 10) := ![fig4CycleRHS, fig4CycleLHS]
  have hV_fig4 : antInfVertices fig4Positions = ⋃ i : Fin 2, {v : Fin 10 | v ∈ Cfn i} := by
    ext v
    simp only [mem_antInfVertices_iff, Set.mem_iUnion, Set.mem_ofPred_eq, Fin.exists_fin_two, Cfn,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · rintro (h0 | h1)
      · obtain ⟨n, _, hnv⟩ := h0 0
        exact Or.inl (hnv ▸ (fig4Positions_mem_cycles n).1)
      · obtain ⟨n, _, hnv⟩ := h1 0
        exact Or.inr (hnv ▸ (fig4Positions_mem_cycles n).2)
    · rintro (hR | hL)
      · rw [fig4CycleRHS_def] at hR
        rcases (by simpa using hR : v = 2 ∨ v = 3 ∨ v = 5 ∨ v = 4) with
          rfl | rfl | rfl | rfl
        · refine Or.inl fun m ↦ ⟨8 * m + 0, by omega, ?_⟩
          rcases fig4Positions_eval_cases (8 * m + 0) with ⟨_, h0, _⟩ | hrest
          · rw [h0]; simp
          · exfalso; rcases hrest with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ |
              ⟨hm, _⟩ | ⟨hm, _⟩ <;> omega
        · refine Or.inl fun m ↦ ⟨8 * m + 1, by omega, ?_⟩
          rcases fig4Positions_eval_cases (8 * m + 1) with
            ⟨hm, _⟩ | ⟨_, h0, _⟩ | hrest
          · omega
          · rw [h0]; simp
          · exfalso; rcases hrest with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ |
              ⟨hm, _⟩ <;> omega
        · refine Or.inl fun m ↦ ⟨8 * m + 3, by omega, ?_⟩
          rcases fig4Positions_eval_cases (8 * m + 3) with
            ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, h0, _⟩ | hrest
          · omega
          · omega
          · omega
          · rw [h0]; simp
          · exfalso; rcases hrest with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ <;> omega
        · refine Or.inl fun m ↦ ⟨8 * m + 5, by omega, ?_⟩
          rcases fig4Positions_eval_cases (8 * m + 5) with
            ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, h0, _⟩ | hrest
          · omega
          · omega
          · omega
          · omega
          · omega
          · rw [h0]; simp
          · exfalso; rcases hrest with ⟨hm, _⟩ | ⟨hm, _⟩ <;> omega
      · rw [fig4CycleLHS_def] at hL
        rcases (by simpa using hL : v = 6 ∨ v = 8 ∨ v = 9 ∨ v = 7) with
          rfl | rfl | rfl | rfl
        · refine Or.inr fun m ↦ ⟨8 * m + 0, by omega, ?_⟩
          rcases fig4Positions_eval_cases (8 * m + 0) with ⟨_, h0, _⟩ | hrest
          · rw [h0]; simp
          · exfalso; rcases hrest with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ |
              ⟨hm, _⟩ | ⟨hm, _⟩ <;> omega
        · refine Or.inr fun m ↦ ⟨8 * m + 2, by omega, ?_⟩
          rcases fig4Positions_eval_cases (8 * m + 2) with
            ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, h0, _⟩ | hrest
          · omega
          · omega
          · rw [h0]; simp
          · exfalso; rcases hrest with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ <;> omega
        · refine Or.inr fun m ↦ ⟨8 * m + 4, by omega, ?_⟩
          rcases fig4Positions_eval_cases (8 * m + 4) with
            ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, h0, _⟩ | hrest
          · omega
          · omega
          · omega
          · omega
          · rw [h0]; simp
          · exfalso; rcases hrest with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ <;> omega
        · refine Or.inr fun m ↦ ⟨8 * m + 6, by omega, ?_⟩
          rcases fig4Positions_eval_cases (8 * m + 6) with
            ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, h0, _⟩ | ⟨hm, _⟩
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · rw [h0]; simp
          · omega
  have hE_fig4 : (antInfArcDigraph fig4Positions).arcSet =
      ⋃ i : Fin 2, cycleListArcSet (Cfn i) := by
    ext ⟨u, v⟩
    simp only [Digraph.mem_arcSet_iff, antInfArcDigraph_adj, Set.mem_iUnion, Fin.exists_fin_two,
      Cfn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · rintro ⟨hne, hall⟩
      obtain ⟨n, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hall 0
      · rcases (fig4Positions_step_cases n).1 with heq | harc
        · exact absurd (h1.symm.trans (heq.trans h2)) hne
        · exact Or.inl (h1 ▸ h2 ▸ harc)
      · rcases (fig4Positions_step_cases n).2 with heq | harc
        · exact absurd (h1.symm.trans (heq.trans h2)) hne
        · exact Or.inr (h1 ▸ h2 ▸ harc)
    · rintro (hR | hL)
      · rw [cycleRHS_arcSet_eq] at hR
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hR
        rcases hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨by decide, fun m ↦ ⟨8 * m + 0, by omega, Or.inl ?_⟩⟩
          rcases fig4Positions_eval_cases (8 * m + 0) with ⟨_, h0, h1⟩ | hrest
          · rw [h0, h1]; simp
          · exfalso; rcases hrest with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ |
              ⟨hm, _⟩ | ⟨hm, _⟩ <;> omega
        · refine ⟨by decide, fun m ↦ ⟨8 * m + 2, by omega, Or.inl ?_⟩⟩
          rcases fig4Positions_eval_cases (8 * m + 2) with
            ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, h0, h1⟩ | hrest
          · omega
          · omega
          · rw [h0, h1]; simp
          · exfalso; rcases hrest with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ <;> omega
        · refine ⟨by decide, fun m ↦ ⟨8 * m + 4, by omega, Or.inl ?_⟩⟩
          rcases fig4Positions_eval_cases (8 * m + 4) with
            ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, h0, h1⟩ | hrest
          · omega
          · omega
          · omega
          · omega
          · rw [h0, h1]; simp
          · exfalso; rcases hrest with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ <;> omega
        · refine ⟨by decide, fun m ↦ ⟨8 * m + 6, by omega, Or.inl ?_⟩⟩
          rcases fig4Positions_eval_cases (8 * m + 6) with
            ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, h0, h1⟩ | ⟨hm, _⟩
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · rw [h0, h1]; simp
          · omega
      · rw [cycleLHS_arcSet_eq] at hL
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hL
        rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨by decide, fun m ↦ ⟨8 * m + 1, by omega, Or.inr ?_⟩⟩
          rcases fig4Positions_eval_cases (8 * m + 1) with
            ⟨hm, _⟩ | ⟨_, h0, h1⟩ | hrest
          · omega
          · rw [h0, h1]; simp
          · exfalso; rcases hrest with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ |
              ⟨hm, _⟩ <;> omega
        · refine ⟨by decide, fun m ↦ ⟨8 * m + 3, by omega, Or.inr ?_⟩⟩
          rcases fig4Positions_eval_cases (8 * m + 3) with
            ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, h0, h1⟩ | hrest
          · omega
          · omega
          · omega
          · rw [h0, h1]; simp
          · exfalso; rcases hrest with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ <;> omega
        · refine ⟨by decide, fun m ↦ ⟨8 * m + 5, by omega, Or.inr ?_⟩⟩
          rcases fig4Positions_eval_cases (8 * m + 5) with
            ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, h0, h1⟩ | hrest
          · omega
          · omega
          · omega
          · omega
          · omega
          · rw [h0, h1]; simp
          · exfalso; rcases hrest with ⟨hm, _⟩ | ⟨hm, _⟩ <;> omega
        · refine ⟨by decide, fun m ↦ ⟨8 * m + 7, by omega, Or.inr ?_⟩⟩
          rcases fig4Positions_eval_cases (8 * m + 7) with
            ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, h0, h1⟩
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · rw [h0, h1]; simp
  have hloc_fig4 : (fun n : ℕ ↦ (fig4Positions n, fig4Cross n)) ∈ antLocTrappEvent fig1Graph 2 := by
    rw [antLocTrappEvent_def]
    exact ⟨hmon_fig4, 2, Cfn, by norm_num, le_rfl,
      fun i ↦ by fin_cases i; exacts [fig4Cycles_properties.1, fig4Cycles_properties.2.1],
      fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact fig4Cycles_properties.2.2.1
        · exact fig4Cycles_properties.2.2.1.symm
        · exact absurd rfl hij,
      hV_fig4, hE_fig4⟩
  exact ⟨fig1Graph_connected, fig1Graph_maxDegree, hcyc, htwo, hA2, hsum htwo, hmon, hloc,
    hloc_fig4⟩

end Figure3And4

/-! ### Section 3: Exponential Weights Open Expectation — Remark 4.5 -/
section Remark45

/-- **Remark 4.5** (`ER_Polynomial_Reinforcement_RW-R2.tex`, lines 1029--1030): open expectation
that the conclusion of Theorem 4.3 (`ant_very_strong_localization`) holds for the exponential
weights of Proposition 4.4(e) ($W_1(k) = e^{\beta k}$, $0 < W_2(k) \le e^{\alpha k}$) under the
relaxed condition $\beta > \alpha > 0$ (rather than $\beta > \Delta(G)\alpha$). -/
def AntExpLocalizationConjecture.{u} : Prop :=
  ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
    G.Connected → ¬ G.IsAcyclic → (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) →
    ∀ (N : ℕ) [NeZero N] (α β : ℝ), 0 < α → α < β →
    ∀ (W₂ : ℕ → ℝ) (hW₂ : ∀ k, 0 < W₂ k), (∀ k : ℕ, W₂ k ≤ Real.exp (α * (k : ℝ))) →
    ∀ [MeasurableSpace V] [DiscreteMeasurableSpace V] (x₀ : Fin N → V),
      let W₁ : ℕ → ℝ := fun k ↦ Real.exp (β * (k : ℝ))
      let hW₁ : ∀ k, 0 < W₁ k := fun _ ↦ Real.exp_pos _
      antLaw G hdeg N W₁ W₂ hW₁ hW₂ (antInitState x₀) (antMonotEvent V N) = 1 ∧
        (¬ Subsingleton (UndirectedCircuit G) → Summable (fun k : ℕ ↦ (W₁ k)⁻¹)) ∧
        antLaw G hdeg N W₁ W₂ hW₁ hW₂ (antInitState x₀) (antLocTrappEvent G N) = 1

/-- Definitional characterization of `AntExpLocalizationConjecture`. -/
theorem antExpLocalizationConjecture_iff.{u} :
    AntExpLocalizationConjecture.{u} ↔
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
        G.Connected → ¬ G.IsAcyclic → (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) →
        ∀ (N : ℕ) [NeZero N] (α β : ℝ), 0 < α → α < β →
        ∀ (W₂ : ℕ → ℝ) (hW₂ : ∀ k, 0 < W₂ k), (∀ k : ℕ, W₂ k ≤ Real.exp (α * (k : ℝ))) →
        ∀ [MeasurableSpace V] [DiscreteMeasurableSpace V] (x₀ : Fin N → V),
          let W₁ : ℕ → ℝ := fun k ↦ Real.exp (β * (k : ℝ))
          let hW₁ : ∀ k, 0 < W₁ k := fun _ ↦ Real.exp_pos _
          antLaw G hdeg N W₁ W₂ hW₁ hW₂ (antInitState x₀) (antMonotEvent V N) = 1 ∧
            (¬ Subsingleton (UndirectedCircuit G) → Summable (fun k : ℕ ↦ (W₁ k)⁻¹)) ∧
            antLaw G hdeg N W₁ W₂ hW₁ hW₂ (antInitState x₀) (antLocTrappEvent G N) = 1 :=
  Iff.rfl

/-- Unconditional verification of the exponential-weight regime of Proposition 4.4(e) and
Theorem 4.3 (`ER_Polynomial_Reinforcement_RW-R2.tex`, lines 1026--1030) whenever
$\beta > \Delta(G)\alpha$. -/
theorem ant_exp_localization_of_maxDegree_mul_lt {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hcyc : ¬ G.IsAcyclic)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] {α β : ℝ}
    (hα : 0 < α) (hβ : (G.maxDegree : ℝ) * α < β) {W₂ : ℕ → ℝ}
    (hW₂ : ∀ k, 0 < W₂ k) (hW₂_le : ∀ k : ℕ, W₂ k ≤ Real.exp (α * (k : ℝ)))
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (x₀ : Fin N → V) :
    let W₁ : ℕ → ℝ := fun k ↦ Real.exp (β * (k : ℝ))
    let hW₁ : ∀ k, 0 < W₁ k := fun _ ↦ Real.exp_pos _
    antLaw G hdeg N W₁ W₂ hW₁ hW₂ (antInitState x₀) (antMonotEvent V N) = 1 ∧
      (¬ Subsingleton (UndirectedCircuit G) → Summable (fun k : ℕ ↦ (W₁ k)⁻¹)) ∧
      antLaw G hdeg N W₁ W₂ hW₁ hW₂ (antInitState x₀) (antLocTrappEvent G N) = 1 := by
  intro W₁ hW₁
  exact ant_very_strong_localization G hconn hcyc hdeg N W₁ W₂ hW₁ hW₂
    (satisfiesA2_exp hα hβ (fun _ ↦ rfl) fun k ↦ ⟨hW₂ k, hW₂_le k⟩) x₀

end Remark45

end Papers.arxiv_2105_00880
