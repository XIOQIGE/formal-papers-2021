module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Kuen Cheung, Stefanos Leonardos,
   Georgios Piliouras, Shyam Sridhar, "From Griefing to Stability in Blockchain Mining
   Economies", arXiv:2106.12332 (v1), https://arxiv.org/abs/2106.12332. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12332.ShmyrevProgram
public import Papers.arxiv_2106_12332.ProfitabilityRatios

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Shmyrev Market Equilibrium Equivalence and Market-Clearing Allocations

Full bidirectional equivalence between global minimizers of `SH-QCES` and quasi-CES Fisher market
equilibrium spendings for $\rho_i \in (0, 1]$, existence of market equilibria and market-clearing
primal allocations, and equilibrium spending-share laws under standard Lean axioms
(`arXiv:2106.12332v1`, *From Griefing to Stability in Blockchain Mining Economies*).

## Main declarations

- `Papers.arxiv_2106_12332.marketPrice_pos_of_isMinOn_shmyrevObj`,
  `Papers.arxiv_2106_12332.isMarketEquilibriumSpending_of_isMinOn_shmyrevObj`,
  `Papers.arxiv_2106_12332.isMinOn_shmyrevObj_of_isMarketEquilibriumSpending`,
  `Papers.arxiv_2106_12332.isMinOn_shmyrevObj_iff_isMarketEquilibriumSpending`,
  `Papers.arxiv_2106_12332.exists_isMarketEquilibriumSpending`,
  `Papers.arxiv_2106_12332.exists_marketClearing_allocation_of_isMinOn_shmyrevObj`
- `Papers.arxiv_2106_12332.isMarketEquilibriumSpending_share_eq_quasiCESShare_of_coinCost`,
  `Papers.arxiv_2106_12332.isMarketEquilibriumSpending_share_eq_quasiCESShare`,
  `Papers.arxiv_2106_12332.isMarketEquilibriumSpending_half_share_eq_propProfitabilityRatio`

## Source correspondence

- `Griefing_arxiv.tex`, `arXiv:2106.12332v1`:
  - `\label{lem:engineer}` (Lemma 11, Appendix B, lines 646–695):
    `marketPrice_pos_of_isMinOn_shmyrevObj`, `isMarketEquilibriumSpending_of_isMinOn_shmyrevObj`,
    `isMinOn_shmyrevObj_of_isMarketEquilibriumSpending`,
    `isMinOn_shmyrevObj_iff_isMarketEquilibriumSpending`, `exists_isMarketEquilibriumSpending`,
    `exists_marketClearing_allocation_of_isMinOn_shmyrevObj`.
  - `\label{def:ppr}`, `\label{eq:pprk}` (Section 4.2, lines 469–488):
    `isMarketEquilibriumSpending_share_eq_quasiCESShare_of_coinCost`,
    `isMarketEquilibriumSpending_share_eq_quasiCESShare`,
    `isMarketEquilibriumSpending_half_share_eq_propProfitabilityRatio`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Topology

namespace Papers.arxiv_2106_12332

variable {ι κ : Type*}

private lemma contAt_sum {X β : Type*} [TopologicalSpace X] {s : Finset β} {x₀ : X}
    {f : β → X → ℝ} (hf : ∀ b ∈ s, ContinuousAt (f b) x₀) :
    ContinuousAt (fun x ↦ ∑ b ∈ s, f b x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma contAt_log_affine {a d : ℝ} (ha : a ≠ 0) :
    ContinuousAt (fun t : ℝ ↦ Real.log (a + t * d)) 0 :=
  (Real.continuousAt_log (by simpa using ha)).comp
    (continuousAt_const.add (continuousAt_id.mul continuousAt_const))

private lemma single_le_marketPrice [Fintype ι] {b : ι → κ → ℝ}
    (hb : ∀ i j, 0 ≤ b i j) (i : ι) (j : κ) : b i j ≤ marketPrice b j := by
  rw [marketPrice_def]; exact Finset.single_le_sum (fun i' _ ↦ hb i' j) (Finset.mem_univ i)

private lemma eq_of_log_div_sum_nonneg [Fintype κ] {a u : κ → ℝ}
    (ha : ∀ j, 0 < a j) (hu : ∀ j, 0 < u j)
    (hnonneg : 0 ≤ ∑ j, Real.log (a j / u j) * (u j - a j)) : ∀ j, a j = u j := by
  have hterm_nonpos : ∀ j, Real.log (a j / u j) * (u j - a j) ≤ 0 := fun j ↦ by
    rcases lt_trichotomy (a j) (u j) with hlt | heq | hgt
    · exact mul_nonpos_of_nonpos_of_nonneg
        (Real.log_neg (div_pos (ha j) (hu j)) ((div_lt_one (hu j)).mpr hlt)).le (by linarith)
    · simp [heq]
    · exact mul_nonpos_of_nonneg_of_nonpos
        (Real.log_pos ((one_lt_div (hu j)).mpr hgt)).le (by linarith)
  have hsum_neg_zero : ∑ j : κ, -(Real.log (a j / u j) * (u j - a j)) = 0 := by
    rw [Finset.sum_neg_distrib]
    linarith [Finset.sum_nonpos fun j (_ : j ∈ Finset.univ) ↦ hterm_nonpos j]
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    neg_nonneg.mpr (hterm_nonpos j)).mp hsum_neg_zero
  intro j
  rcases mul_eq_zero.mp (neg_eq_zero.mp (hall_zero j (Finset.mem_univ j))) with hlog0 | hsub0
  · have hexp := congrArg Real.exp hlog0
    rw [Real.exp_log (div_pos (ha j) (hu j)), Real.exp_zero] at hexp
    exact (div_eq_one_iff_eq (hu j).ne').mp hexp
  · linarith

/-! ### 1. Positivity of Equilibrium Prices and Optimality of `SH-QCES` Minimizers -/

/-- Every global minimizer of `shmyrevObj` on `shmyrevDomain K` induces strictly positive market
prices $p_j = \sum_i b_{ij}^* > 0$ on every coin $j$. -/
theorem marketPrice_pos_of_isMinOn_shmyrevObj [Fintype ι] [Fintype κ] [Nonempty ι]
    {v : ι → κ → ℝ} {ρ : ι → ℝ} (hρ_pos : ∀ i, 0 < ρ i) (hρ_le : ∀ i, ρ i ≤ 1)
    {K : ι → ℝ} (hK : ∀ i, 0 < K i) {bStar : ι → κ → ℝ} (hbStar_mem : bStar ∈ shmyrevDomain K)
    (hmin : IsMinOn (shmyrevObj v ρ K) (shmyrevDomain K) bStar) (j₀ : κ) :
    0 < marketPrice bStar j₀ := by
  classical
  have hb_nn : ∀ i j, 0 ≤ bStar i j := fun i j ↦ ((mem_shmyrevDomain_iff.mp hbStar_mem) i).1 j
  by_contra hnot_pos
  have hpj₀ : marketPrice bStar j₀ = 0 := le_antisymm (not_lt.mp hnot_pos)
    (by rw [marketPrice_def]; exact Finset.sum_nonneg fun i _ ↦ hb_nn i j₀)
  have hb_zero : ∀ i, bStar i j₀ = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hb_nn i' j₀).mp
      (by rwa [← marketPrice_def]) i (Finset.mem_univ i)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hi₀_mem := (mem_shmyrevDomain_iff.mp hbStar_mem) i₀
  let q₀ := totalSpent bStar i₀
  have hq_nn : 0 ≤ q₀ := by
    dsimp [q₀]; rw [totalSpent_def]; exact Finset.sum_nonneg fun j _ ↦ hi₀_mem.1 j
  have hρ_ne : ρ i₀ ≠ 0 := (hρ_pos i₀).ne'
  rcases lt_or_eq_of_le hi₀_mem.2 with hq_lt | hq_eq
  · rcases eq_or_lt_of_le hq_nn with hq0 | hq_pos
    · have hq0' : totalSpent bStar i₀ = 0 := hq0.symm
      let A : ℝ := Real.log (v i₀ j₀) / ρ i₀; let t : ℝ := min (K i₀) (Real.exp A)
      have ht_pos : 0 < t := lt_min (hK i₀) (Real.exp_pos A)
      obtain ⟨hb'_mem, hsub⟩ := shmyrevObj_single_zero_add v ρ K hbStar_mem i₀ j₀ (hb_zero i₀)
        hpj₀ ht_pos.le (by rw [hq0', zero_add]; exact min_le_left _ _)
      have hmin_le : 0 ≤ shmyrevObj v ρ K _ - shmyrevObj v ρ K bStar :=
        sub_nonneg.mpr (hmin hb'_mem)
      rw [hsub, hq0'] at hmin_le
      have hsimpl : -(1 / ρ i₀) * t * Real.log (v i₀ j₀) + ((1 - ρ i₀) / ρ i₀) * (t * Real.log t) +
          t * Real.log t - t + ((ρ i₀ - 1) / ρ i₀) * ((0 + t) * Real.log (0 + t) - 0 * Real.log 0) =
          t * (Real.log t - 1 - A) := by
        dsimp [A]; rw [zero_add, zero_mul, sub_zero]; field_simp [hρ_ne]; ring
      have hlog_le : Real.log t ≤ A :=
        (Real.log_le_log ht_pos (min_le_right _ _)).trans_eq (Real.log_exp A)
      linarith [mul_neg_of_pos_of_neg ht_pos (by linarith : Real.log t - 1 - A < 0)]
    · let C : ℝ := Real.log (v i₀ j₀) / ρ i₀ + 1 - ((ρ i₀ - 1) / ρ i₀) * Real.log q₀
      let t : ℝ := min (K i₀ - q₀) (Real.exp (ρ i₀ * (C - 1)))
      have ht_pos : 0 < t := lt_min (sub_pos.mpr hq_lt) (Real.exp_pos _)
      obtain ⟨hb'_mem, hsub⟩ := shmyrevObj_single_zero_add v ρ K hbStar_mem i₀ j₀ (hb_zero i₀)
        hpj₀ ht_pos.le (by have : t ≤ K i₀ - totalSpent bStar i₀ := min_le_left _ _; linarith)
      have hmin_le : 0 ≤ shmyrevObj v ρ K _ - shmyrevObj v ρ K bStar :=
        sub_nonneg.mpr (hmin hb'_mem)
      rw [hsub] at hmin_le
      have hq_term : ((ρ i₀ - 1) / ρ i₀) * ((q₀ + t) * Real.log (q₀ + t) - q₀ * Real.log q₀) ≤
          ((ρ i₀ - 1) / ρ i₀) * (t * (Real.log q₀ + 1)) := by
        simpa [add_sub_cancel_left] using mul_le_mul_of_nonpos_left
          (mul_log_sub_bounds hq_pos (add_pos hq_pos ht_pos)).1
          (div_nonpos_of_nonpos_of_nonneg (by linarith [hρ_le i₀]) (hρ_pos i₀).le)
      have hid : -(1 / ρ i₀) * t * Real.log (v i₀ j₀) + ((1 - ρ i₀) / ρ i₀) * (t * Real.log t) +
          t * Real.log t - t + ((ρ i₀ - 1) / ρ i₀) * (t * (Real.log q₀ + 1)) =
          t * ((1 / ρ i₀) * Real.log t - C + (ρ i₀ - 1) / ρ i₀) := by
        dsimp [C]; field_simp [hρ_ne]; ring
      have hlog_le : (1 / ρ i₀) * Real.log t ≤ C - 1 := by
        have hl := (Real.log_le_log ht_pos (min_le_right _ _)).trans_eq (Real.log_exp _)
        rw [one_div_mul_eq_div, div_le_iff₀ (hρ_pos i₀)]; nlinarith
      have hratio_lt : (ρ i₀ - 1) / ρ i₀ < 1 := by rw [div_lt_one (hρ_pos i₀)]; linarith
      dsimp [q₀] at hq_term hid
      linarith [mul_neg_of_pos_of_neg ht_pos
        (by linarith : (1 / ρ i₀) * Real.log t - C + (ρ i₀ - 1) / ρ i₀ < 0)]
  · obtain ⟨k₀, hk₀_pos⟩ := exists_pos_of_sum_pos hi₀_mem.1
      (by rw [← totalSpent_def, hq_eq]; exact hK i₀)
    have hjk : j₀ ≠ k₀ := fun heq ↦ by subst heq; linarith [hb_zero i₀]
    let C : ℝ := Real.log (v i₀ j₀) / ρ i₀ - Real.log (v i₀ k₀) / ρ i₀ +
      ((1 - ρ i₀) / ρ i₀) * Real.log (bStar i₀ k₀) + Real.log (marketPrice bStar k₀)
    let t : ℝ := min (bStar i₀ k₀ / 2) (Real.exp (ρ i₀ * (C - 1)))
    have ht_pos : 0 < t := lt_min (half_pos hk₀_pos) (Real.exp_pos _)
    have ht_lt_b : t < bStar i₀ k₀ := (min_le_left _ _).trans_lt (half_lt_self hk₀_pos)
    obtain ⟨hb'_mem, hsub_eq⟩ := shmyrevObj_transfer_sub v ρ K hbStar_mem i₀ hjk
      (hb_zero i₀) ht_pos ht_lt_b
    have hmin_le : 0 ≤ shmyrevObj v ρ K _ - shmyrevObj v ρ K bStar := sub_nonneg.mpr (hmin hb'_mem)
    rw [hsub_eq, hpj₀] at hmin_le
    have hb_term := mul_le_mul_of_nonneg_left (mul_log_sub_self_le ht_pos ht_lt_b)
      (div_nonneg (by linarith [hρ_le i₀] : 0 ≤ 1 - ρ i₀) (hρ_pos i₀).le)
    have hp_term :=
      mul_log_sub_self_le ht_pos (ht_lt_b.trans_le (single_le_marketPrice hb_nn i₀ k₀))
    have hid : (-(1 / ρ i₀) * t * Real.log (v i₀ j₀) + ((1 - ρ i₀) / ρ i₀) * (t * Real.log t)) +
        ((1 / ρ i₀) * t * Real.log (v i₀ k₀) +
          ((1 - ρ i₀) / ρ i₀) * (-t * Real.log (bStar i₀ k₀))) +
        ((0 + t) * Real.log (0 + t) - 0 * Real.log 0) + (-t * Real.log (marketPrice bStar k₀)) =
        t * ((1 / ρ i₀) * Real.log t - C) := by
      dsimp [C]; rw [zero_add, zero_mul, sub_zero]; field_simp [hρ_ne]; ring
    have hlog_le : (1 / ρ i₀) * Real.log t ≤ C - 1 := by
      have hl := (Real.log_le_log ht_pos (min_le_right _ _)).trans_eq (Real.log_exp _)
      rw [one_div_mul_eq_div, div_le_iff₀ (hρ_pos i₀)]; nlinarith
    linarith [mul_neg_of_pos_of_neg ht_pos (by linarith : (1 / ρ i₀) * Real.log t - C < 0)]

private lemma rho_eq_one_linear_opt [Fintype ι] [Fintype κ] [Nonempty κ]
    {v : ι → κ → ℝ} (hv : ∀ i j, 0 < v i j)
    {K : ι → ℝ} {bStar : ι → κ → ℝ} (hbStar_mem : bStar ∈ shmyrevDomain K)
    (hp_pos : ∀ j, 0 < marketPrice bStar j) (i : ι)
    (φ : ℝ → ℝ) (hφ_mono : ∀ {x y : ℝ}, 0 < x → 0 < y → x < y → φ x < φ y) (hφ_one : φ 1 = 0)
    (hlin : ∀ bi_alt ∈ buyerBudgetSet (K i),
      ∑ j, φ (v i j / marketPrice bStar j) * bi_alt j ≤
        ∑ j, φ (v i j / marketPrice bStar j) * bStar i j)
    (ψ : ℝ → ℝ) (hψ_mono : ∀ {x y : ℝ}, 0 < x → 0 < y → x ≤ y → ψ x ≤ ψ y) (hψ_one : ψ 1 = 0)
    {bi' : κ → ℝ} (hbi'_mem : bi' ∈ buyerBudgetSet (K i)) :
    ∑ j, ψ (v i j / marketPrice bStar j) * bi' j ≤
      ∑ j, ψ (v i j / marketPrice bStar j) * bStar i j := by
  classical
  have hi_mem : bStar i ∈ buyerBudgetSet (K i) := by
    rw [shmyrevDomain_def] at hbStar_mem; exact hbStar_mem i
  let r : κ → ℝ := fun j ↦ v i j / marketPrice bStar j
  have hr_pos : ∀ j, 0 < r j := fun j ↦ div_pos (hv i j) (hp_pos j)
  obtain ⟨jMax, _, hjMax_all⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  have hjMax : ∀ j, r j ≤ r jMax := fun j ↦ hjMax_all j (Finset.mem_univ j)
  have hconc_max : ∀ j, 0 < bStar i j → r j = r jMax := fun j hbj_pos ↦ by
    by_contra hne
    obtain ⟨hmem_alt, _, hgain⟩ :=
      transfer_buyerBudgetSet hi_mem (show jMax ≠ j from fun heq ↦ hne (heq ▸ rfl))
        hbj_pos.le le_rfl (fun m ↦ φ (r m))
    linarith [hlin _ hmem_alt, mul_pos hbj_pos
      (sub_pos.mpr (hφ_mono (hr_pos j) (hr_pos jMax) (lt_of_le_of_ne (hjMax j) hne)))]
  have hge_one : ∀ j, 0 < bStar i j → 1 ≤ r j := fun j hbj_pos ↦ by
    by_contra hlt1; push Not at hlt1
    let bi_alt : κ → ℝ := Function.update (bStar i) j 0
    have hbi_alt_mem : bi_alt ∈ buyerBudgetSet (K i) := by
      rw [mem_buyerBudgetSet_iff]; dsimp [bi_alt]; rw [sum_single_update]
      refine ⟨fun m ↦ ?_, by linarith [(mem_buyerBudgetSet_iff.mp hi_mem).2]⟩
      rcases eq_or_ne m j with hm | hm
      · subst hm; simp
      · simp [Function.update_of_ne hm, (mem_buyerBudgetSet_iff.mp hi_mem).1 m]
    have hmul_upd : (fun m ↦ φ (r m) * bi_alt m) =
        Function.update (fun m ↦ φ (r m) * bStar i m) j 0 := by
      ext m; rcases eq_or_ne m j with hm | hm
      · subst hm; simp [bi_alt]
      · simp [bi_alt, Function.update_of_ne hm]
    have hgain : (∑ m, φ (r m) * bi_alt m) - ∑ m, φ (r m) * bStar i m = -φ (r j) * bStar i j := by
      rw [congrArg (Finset.sum Finset.univ) hmul_upd, sum_single_update]; ring
    linarith [hlin bi_alt hbi_alt_mem,
      mul_pos (neg_pos.mpr (hφ_one ▸ hφ_mono (hr_pos j) zero_lt_one hlt1)) hbj_pos]
  rcases le_or_gt (r jMax) 1 with hle1 | hgt1
  · have hlhs : ∑ j, ψ (r j) * bi' j ≤ 0 := Finset.sum_nonpos fun j _ ↦
      mul_nonpos_of_nonpos_of_nonneg
        (hψ_one ▸ hψ_mono (hr_pos j) zero_lt_one ((hjMax j).trans hle1))
        ((mem_buyerBudgetSet_iff.mp hbi'_mem).1 j)
    have hrhs : ∑ j, ψ (r j) * bStar i j = 0 := Finset.sum_eq_zero fun j _ ↦ by
      rcases eq_or_lt_of_le ((mem_buyerBudgetSet_iff.mp hi_mem).1 j) with hj0 | hj_pos
      · simp [← hj0]
      · have hr1 : r j = 1 := le_antisymm ((hjMax j).trans hle1) (hge_one j hj_pos)
        simp [hr1, hψ_one]
    linarith
  · have hfull : ∑ j, bStar i j = K i := by
      have hle_K := (mem_buyerBudgetSet_iff.mp hi_mem).2; by_contra hne_K
      let δ : ℝ := K i - ∑ j, bStar i j
      have hδ_pos : 0 < δ := sub_pos.mpr (lt_of_le_of_ne hle_K hne_K)
      let bi_alt : κ → ℝ := Function.update (bStar i) jMax (bStar i jMax + δ)
      have hbi_alt_mem : bi_alt ∈ buyerBudgetSet (K i) := by
        rw [mem_buyerBudgetSet_iff]; dsimp [bi_alt]; rw [sum_single_update]
        refine ⟨fun m ↦ ?_, by dsimp [δ]; ring_nf; exact le_rfl⟩
        rcases eq_or_ne m jMax with hm | hm
        · subst hm; simp; linarith [(mem_buyerBudgetSet_iff.mp hi_mem).1 m]
        · simp [Function.update_of_ne hm, (mem_buyerBudgetSet_iff.mp hi_mem).1 m]
      have hmul_upd : (fun m ↦ φ (r m) * bi_alt m) =
          Function.update (fun m ↦ φ (r m) * bStar i m) jMax
            (φ (r jMax) * (bStar i jMax + δ)) := by
        ext m; rcases eq_or_ne m jMax with hm | hm
        · subst hm; simp [bi_alt]
        · simp [bi_alt, Function.update_of_ne hm]
      have hgain : (∑ m, φ (r m) * bi_alt m) - ∑ m, φ (r m) * bStar i m = φ (r jMax) * δ := by
        rw [congrArg (Finset.sum Finset.univ) hmul_upd, sum_single_update]; ring
      linarith [hlin bi_alt hbi_alt_mem,
        mul_pos (hφ_one ▸ hφ_mono zero_lt_one (zero_lt_one.trans hgt1) hgt1) hδ_pos]
    have hbStar_val : ∑ j, ψ (r j) * bStar i j = ψ (r jMax) * K i := by
      rw [← hfull, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases eq_or_lt_of_le ((mem_buyerBudgetSet_iff.mp hi_mem).1 j) with hj0 | hj_pos
      · simp [← hj0]
      · have hreq : r j = r jMax := hconc_max j hj_pos; rw [hreq]
    rw [hbStar_val]
    calc
      ∑ j, ψ (r j) * bi' j ≤ ∑ j, ψ (r jMax) * bi' j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
          (hψ_mono (hr_pos j) (hr_pos jMax) (hjMax j)) ((mem_buyerBudgetSet_iff.mp hbi'_mem).1 j)
      _ = ψ (r jMax) * ∑ j, bi' j := by rw [← Finset.mul_sum]
      _ ≤ ψ (r jMax) * K i := mul_le_mul_of_nonneg_left (mem_buyerBudgetSet_iff.mp hbi'_mem).2
        (hψ_one ▸ hψ_mono zero_lt_one (zero_lt_one.trans hgt1) hgt1.le)

private lemma buyer_optimal_of_rho_eq_one [Fintype ι] [Fintype κ] [Nonempty κ]
    {v : ι → κ → ℝ} (hv : ∀ i j, 0 < v i j) {ρ K : ι → ℝ}
    {bStar : ι → κ →
      ℝ} (hbStar_mem : bStar ∈ shmyrevDomain K) (hp_pos : ∀ j, 0 < marketPrice bStar j)
    (hmin : IsMinOn (shmyrevObj v ρ K) (shmyrevDomain K) bStar)
    {i : ι} (hρi : ρ i = 1) {bi' : κ → ℝ} (hbi'_mem : bi' ∈ buyerBudgetSet (K i)) :
    fisherBuyerPayoff v ρ (marketPrice bStar) i bi' ≤
      fisherBuyerPayoff v ρ (marketPrice bStar) i (bStar i) := by
  classical
  set p := marketPrice bStar
  have hi_mem : bStar i ∈ buyerBudgetSet (K i) := by
    rw [shmyrevDomain_def] at hbStar_mem; exact hbStar_mem i
  have hlin : ∀ bi_alt ∈ buyerBudgetSet (K i),
      ∑ j, Real.log (v i j / p j) * bi_alt j ≤ ∑ j, Real.log (v i j / p j) * bStar i j := by
    intro bi_alt hbi_alt
    let d : κ → ℝ := fun j ↦ bi_alt j - bStar i j
    let g : ℝ → ℝ := fun t ↦ ∑ j, d j * (Real.log (p j + t * d j) - Real.log (v i j))
    have hg_nonneg : 0 ≤ g 0 := by
      refine nonneg_of_pos_bound zero_lt_one (contAt_sum fun j _ ↦
        continuousAt_const.mul ((contAt_log_affine (hp_pos j).ne').sub continuousAt_const))
        fun t ht0 ht1 ↦ ?_
      let bt_i : κ → ℝ := (1 - t) • bStar i + t • bi_alt
      have hmin_le := sub_nonneg.mpr (hmin (update_mem_shmyrevDomain hbStar_mem i
        (convex_buyerBudgetSet (K i) hi_mem hbi_alt (sub_nonneg.mpr ht1.le) ht0.le (by ring))))
      rw [shmyrevObj_update_sub, hρi] at hmin_le
      have hdiff_j : ∀ j, bt_i j - bStar i j = t * d j := fun j ↦ by dsimp [bt_i, d]; ring
      have hp_t_pos : ∀ j, 0 < p j + t * d j := fun j ↦ by
        have hle := single_le_marketPrice
          (fun i' j' ↦ ((mem_shmyrevDomain_iff.mp hbStar_mem) i').1 j') i j
        have hnn := (mem_buyerBudgetSet_iff.mp hbi_alt).1 j; dsimp [d]; nlinarith [hp_pos j]
      have hp_upper : (∑ j, ((p j + (bt_i j - bStar i j)) * Real.log (p j + (bt_i j - bStar i j)) -
          p j * Real.log (p j))) ≤ ∑ j, t * d j * (Real.log (p j + t * d j) + 1) :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [hdiff_j j]
          simpa [add_sub_cancel_left] using (mul_log_sub_bounds (hp_pos j) (hp_t_pos j)).2
      have hs1_simpl : (∑ j, (-(1 / (1 : ℝ)) * (bt_i j - bStar i j) * Real.log (v i j) +
          ((1 - (1 : ℝ)) / (1 : ℝ)) *
            (bt_i j * Real.log (bt_i j) - bStar i j * Real.log (bStar i j)))) =
          ∑ j, (-t * d j * Real.log (v i j)) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hdiff_j j]; ring
      have hs3_simpl : -((∑ j, bt_i j) - totalSpent bStar i) + (((1 : ℝ) - 1) / (1 : ℝ)) *
          ((∑ j, bt_i j) * Real.log (∑ j, bt_i j) -
            totalSpent bStar i * Real.log (totalSpent bStar i)) = ∑ j, -(t * d j) := by
        rw [totalSpent_def, ← Finset.sum_sub_distrib, Finset.sum_neg_distrib,
          show ∑ j, (bt_i j - bStar i j) = ∑ j, t * d j from
            Finset.sum_congr rfl fun j _ ↦ hdiff_j j]; ring
      have hcomb : (∑ j, (-t * d j * Real.log (v i j))) +
          (∑ j, t * d j * (Real.log (p j + t * d j) + 1)) + (∑ j, -(t * d j)) = t * g t := by
        dsimp [g]; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      exact nonneg_of_mul_nonneg_right (by linarith) ht0
    have hrew : g 0 = (∑ j, Real.log (v i j / p j) * bStar i j) -
        ∑ j, Real.log (v i j / p j) * bi_alt j := by
      dsimp [g, d]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [zero_mul, add_zero, Real.log_div (hv i j).ne' (hp_pos j).ne']; ring
    linarith
  have hpayoff_one : ∀ b_vec : κ → ℝ,
      fisherBuyerPayoff v ρ p i b_vec = ∑ j, (v i j / p j - 1) * b_vec j := fun b_vec ↦ by
    rw [fisherBuyerPayoff_def, hρi, div_self one_ne_zero, Real.rpow_one,
      show ∑ j, v i j * (b_vec j / p j) ^ (1 : ℝ) = ∑ j, (v i j / p j) * b_vec j from
        Finset.sum_congr rfl fun j _ ↦ by rw [Real.rpow_one]; ring,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpayoff_one bi', hpayoff_one (bStar i)]
  exact rho_eq_one_linear_opt hv hbStar_mem hp_pos i Real.log
    (fun hx hy hxy ↦ Real.log_lt_log hx hxy) Real.log_one hlin
    (fun x ↦ x - 1) (fun _ _ hxy ↦ sub_le_sub_right hxy 1) (sub_self 1) hbi'_mem

private lemma ces_price_weights [Fintype κ] [Nonempty κ]
    {v : ι → κ → ℝ} (hv : ∀ i j, 0 < v i j) {ρ : ι → ℝ} {p : κ → ℝ} (hp_pos : ∀ j, 0 < p j)
    {i : ι} (hρ0 : 0 < ρ i) (hρ1 : ρ i < 1) :
    let w : κ → ℝ := fun j ↦ (v i j / p j ^ ρ i) ^ (1 / (1 - ρ i))
    let W : ℝ := ∑ j, w j
    let c_ρ : ℝ := (1 - ρ i) / ρ i
    (∀ j, 0 < w j) ∧ 0 < W ∧ (∀ j, w j ^ (1 - ρ i) = v i j / p j ^ ρ i) ∧
      (∀ j, c_ρ * Real.log (w j) = (1 / ρ i) * Real.log (v i j) - Real.log (p j)) ∧
      (∀ b_vec : κ → ℝ, (∀ j, 0 ≤ b_vec j) →
        fisherBuyerPayoff v ρ p i b_vec ≤ (W ^ c_ρ - 1) * ∑ j, b_vec j) ∧
      (∀ q_val : ℝ, 0 ≤ q_val →
        fisherBuyerPayoff v ρ p i (fun j ↦ q_val * (w j / W)) = (W ^ c_ρ - 1) * q_val) ∧
      (W ^ c_ρ ≤ 1 → Real.log W ≤ 0) ∧ (1 ≤ W ^ c_ρ → 0 ≤ Real.log W) := by
  intro w W c_ρ
  have hw_pos : ∀ j, 0 < w j := fun j ↦
    Real.rpow_pos_of_pos (div_pos (hv i j) (Real.rpow_pos_of_pos (hp_pos j) _)) _
  have hW_pos : 0 < W := Finset.sum_pos (fun j _ ↦ hw_pos j) Finset.univ_nonempty
  have hc_ρ_pos : 0 < c_ρ := div_pos (by linarith) hρ0
  have hw_rpow : ∀ j, w j ^ (1 - ρ i) = v i j / p j ^ ρ i := fun j ↦ by
    dsimp [w]; rw [← Real.rpow_mul (div_pos (hv i j) (Real.rpow_pos_of_pos (hp_pos j) _)).le,
      one_div_mul_cancel (by linarith), Real.rpow_one]
  have hw_log : ∀ j, c_ρ * Real.log (w j) = (1 / ρ i) * Real.log (v i j) - Real.log (p j) :=
    fun j ↦ by
    dsimp [c_ρ, w]
    rw [Real.log_rpow (div_pos (hv i j) (Real.rpow_pos_of_pos (hp_pos j) _)),
      Real.log_div (hv i j).ne' (Real.rpow_pos_of_pos (hp_pos j) _).ne', Real.log_rpow (hp_pos j)]
    have h1 : 1 - ρ i ≠ 0 := by linarith
    have h2 : ρ i ≠ 0 := hρ0.ne'; field_simp [h1, h2]
  have hrew_sum : ∀ b_vec : κ → ℝ, (∀ j, 0 ≤ b_vec j) →
      ∑ j, v i j * (b_vec j / p j) ^ ρ i = ∑ j, w j ^ (1 - ρ i) * b_vec j ^ ρ i :=
        fun b_vec hb_nn ↦ by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hw_rpow j, Real.div_rpow (hb_nn j) (hp_pos j).le]
    have hp_ne : p j ^ ρ i ≠ 0 := (Real.rpow_pos_of_pos (hp_pos j) _).ne'; field_simp [hp_ne]
  refine ⟨hw_pos, hW_pos, hw_rpow, hw_log, ?_, ?_, ?_, ?_⟩
  · intro b_vec hb_nn; rw [fisherBuyerPayoff_def, hrew_sum b_vec hb_nn]
    linarith [ces_weighted_rpow_le hρ0 hρ1 hw_pos hb_nn]
  · intro q_val hq_nn; set bi_s : κ → ℝ := fun j ↦ q_val * (w j / W)
    have hsum_s : ∑ j, bi_s j = q_val := by
      dsimp [bi_s]; rw [← Finset.mul_sum, ← Finset.sum_div, div_self hW_pos.ne', mul_one]
    have hs_nn : ∀ j, 0 ≤ bi_s j := fun j ↦ mul_nonneg hq_nn (div_pos (hw_pos j) hW_pos).le
    rw [fisherBuyerPayoff_def, hrew_sum bi_s hs_nn, hsum_s]
    rcases eq_or_lt_of_le hq_nn with rfl | hq_pos
    · simp [bi_s, Real.zero_rpow hρ0.ne', Real.zero_rpow (inv_ne_zero hρ0.ne')]
    · have hshare : ∀ j, bi_s j / ∑ k, bi_s k = w j / W := fun j ↦ by
        rw [hsum_s]; dsimp [bi_s]; exact mul_div_cancel_left₀ _ hq_pos.ne'
      rw [(ces_weighted_rpow_eq_iff hρ0 hρ1 hw_pos hs_nn (by rwa [hsum_s])).mpr hshare, hsum_s]
      dsimp [c_ρ]; ring
  · intro hWc_le
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg hW_pos.le _) hWc_le (one_div_pos.mpr hc_ρ_pos).le
    rw [← Real.rpow_mul hW_pos.le, mul_one_div_cancel hc_ρ_pos.ne', Real.rpow_one,
      Real.one_rpow] at hp; exact Real.log_nonpos hW_pos.le hp
  · intro hWc_ge
    have hp := Real.rpow_le_rpow zero_le_one hWc_ge (one_div_pos.mpr hc_ρ_pos).le
    rw [← Real.rpow_mul hW_pos.le, mul_one_div_cancel hc_ρ_pos.ne', Real.rpow_one,
      Real.one_rpow] at hp; exact Real.log_nonneg hp

private lemma buyer_pos_of_isMinOn_of_totalSpent_pos [Fintype ι] [Fintype κ]
    {v : ι → κ → ℝ} {ρ K : ι → ℝ} {bStar : ι → κ → ℝ} (hbStar_mem : bStar ∈ shmyrevDomain K)
    (hp_pos : ∀ j, 0 < marketPrice bStar j)
    (hmin : IsMinOn (shmyrevObj v ρ K) (shmyrevDomain K) bStar)
    {i : ι} (hρ0 : 0 < ρ i) (hρ1 : ρ i < 1) (hq_pos : 0 < totalSpent bStar i) (j₀ : κ) :
    0 < bStar i j₀ := by
  classical
  have hi_mem := (mem_shmyrevDomain_iff.mp hbStar_mem) i
  by_contra hnot_pos
  have hbj₀ : bStar i j₀ = 0 := le_antisymm (not_lt.mp hnot_pos) (hi_mem.1 j₀)
  obtain ⟨k₀, hk₀_pos⟩ := exists_pos_of_sum_pos hi_mem.1 (by rwa [← totalSpent_def])
  have hjk : j₀ ≠ k₀ := fun heq ↦ by subst heq; linarith
  let c_ρ : ℝ := (1 - ρ i) / ρ i; have hc_ρ_pos : 0 < c_ρ := div_pos (by linarith) hρ0
  let C : ℝ := (1 / ρ i) * Real.log (v i j₀) - (1 / ρ i) * Real.log (v i k₀) +
    c_ρ * Real.log (bStar i k₀) - (Real.log (2 * marketPrice bStar j₀) + 1) +
    Real.log (marketPrice bStar k₀)
  let t : ℝ := min (min (bStar i k₀ / 2) (marketPrice bStar j₀)) (Real.exp ((C - 1) / c_ρ))
  have ht_pos : 0 < t := lt_min (lt_min (half_pos hk₀_pos) (hp_pos j₀)) (Real.exp_pos _)
  have ht_lt_b : t < bStar i k₀ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hk₀_pos)
  have ht_le_pj₀ : t ≤ marketPrice bStar j₀ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨hb'_mem, hsub_eq⟩ := shmyrevObj_transfer_sub v ρ K hbStar_mem i hjk hbj₀ ht_pos ht_lt_b
  have hmin_le := sub_nonneg.mpr (hmin hb'_mem); rw [hsub_eq] at hmin_le
  have hb_term := mul_le_mul_of_nonneg_left (mul_log_sub_self_le ht_pos ht_lt_b) hc_ρ_pos.le
  have hpj₀_term : (marketPrice bStar j₀ + t) * Real.log (marketPrice bStar j₀ + t) -
      marketPrice bStar j₀ * Real.log (marketPrice bStar j₀) ≤
      t * (Real.log (2 * marketPrice bStar j₀) + 1) := by
    have hbnd := (mul_log_sub_bounds (hp_pos j₀) (add_pos (hp_pos j₀) ht_pos)).2
    rw [add_sub_cancel_left] at hbnd
    have hlog_le : Real.log (marketPrice bStar j₀ + t) ≤ Real.log (2 * marketPrice bStar j₀) :=
      Real.log_le_log (add_pos (hp_pos j₀) ht_pos) (by linarith)
    exact hbnd.trans (mul_le_mul_of_nonneg_left (by linarith) ht_pos.le)
  have hpk₀_term := mul_log_sub_self_le ht_pos (ht_lt_b.trans_le (single_le_marketPrice
    (fun i' j' ↦ ((mem_shmyrevDomain_iff.mp hbStar_mem) i').1 j') i k₀))
  have hid : (-(1 / ρ i) * t * Real.log (v i j₀) + ((1 - ρ i) / ρ i) * (t * Real.log t)) +
      ((1 / ρ i) * t * Real.log (v i k₀) + c_ρ * (-t * Real.log (bStar i k₀))) +
      t * (Real.log (2 * marketPrice bStar j₀) + 1) + (-t * Real.log (marketPrice bStar k₀)) =
      t * (c_ρ * Real.log t - C) := by dsimp [C, c_ρ]; ring
  have hlog_le : c_ρ * Real.log t ≤ C - 1 := by
    have hl := (Real.log_le_log ht_pos (min_le_right _ _)).trans_eq (Real.log_exp _)
    rwa [le_div_iff₀ hc_ρ_pos, mul_comm] at hl
  linarith [mul_neg_of_pos_of_neg ht_pos (by linarith : c_ρ * Real.log t - C < 0)]

private lemma share_and_W_of_hfoc [Fintype κ] [Nonempty κ]
    {K : ℝ} (hK : 0 < K) {bStar_i w : κ → ℝ} (hi_mem : bStar_i ∈ buyerBudgetSet K)
    (hb_pos : ∀ j, 0 < bStar_i j) (hw_pos : ∀ j, 0 < w j)
    (hfoc : ∀ bi_alt ∈ buyerBudgetSet K,
      0 ≤ ∑ j, Real.log (bStar_i j / ((∑ k, bStar_i k) * w j)) * (bi_alt j - bStar_i j)) :
    let W := ∑ j, w j
    let qi := ∑ j, bStar_i j
    (∀ j, bStar_i j = qi * (w j / W)) ∧ 1 ≤ W ∧ (qi < K → W = 1) := by
  intro W qi
  have hq_pos : 0 < qi := Finset.sum_pos (fun j _ ↦ hb_pos j) Finset.univ_nonempty
  have hW_pos : 0 < W := Finset.sum_pos (fun j _ ↦ hw_pos j) Finset.univ_nonempty
  let bi_target : κ → ℝ := fun j ↦ qi * (w j / W)
  have htarget_pos : ∀ j, 0 < bi_target j := fun j ↦ mul_pos hq_pos (div_pos (hw_pos j) hW_pos)
  have htarget_sum : ∑ j, bi_target j = qi := by
    dsimp [bi_target]; rw [← Finset.mul_sum, ← Finset.sum_div, div_self hW_pos.ne', mul_one]
  have hfoc_target := hfoc bi_target (mem_buyerBudgetSet_iff.mpr
    ⟨fun j ↦ (htarget_pos j).le, htarget_sum.le.trans (mem_buyerBudgetSet_iff.mp hi_mem).2⟩)
  have hkl_nonneg : 0 ≤ ∑ j, Real.log (bStar_i j / bi_target j) * (bi_target j - bStar_i j) := by
    have hsum_diff : ∑ j, (bi_target j - bStar_i j) = 0 := by
      rw [Finset.sum_sub_distrib, htarget_sum]; ring
    have hrew : (∑ j, Real.log (bStar_i j / (qi * w j)) * (bi_target j - bStar_i j)) =
        (∑ j, Real.log (bStar_i j / bi_target j) * (bi_target j - bStar_i j)) -
          Real.log W * ∑ j, (bi_target j - bStar_i j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hq_eq : bStar_i j / (qi * w j) = (bStar_i j / bi_target j) / W := by
        dsimp [bi_target]; field_simp [hq_pos.ne', (hw_pos j).ne', hW_pos.ne']
      rw [hq_eq, Real.log_div (div_pos (hb_pos j) (htarget_pos j)).ne' hW_pos.ne']; ring
    rw [hrew, hsum_diff, mul_zero, sub_zero] at hfoc_target; exact hfoc_target
  have hb_eq := eq_of_log_div_sum_nonneg hb_pos htarget_pos hkl_nonneg
  have hfoc_W : ∀ bi_alt : κ → ℝ, bi_alt ∈ buyerBudgetSet K →
      0 ≤ -Real.log W * ((∑ j, bi_alt j) - qi) := fun bi_alt hbi_alt ↦ by
    have hf := hfoc bi_alt hbi_alt
    have hconst : ∀ j, Real.log (bStar_i j / (qi * w j)) = -Real.log W := fun j ↦ by
      rw [hb_eq j]; dsimp [bi_target]
      rw [show qi * (w j / W) / (qi * w j) = W⁻¹ by field_simp [hq_pos.ne', (hw_pos j).ne'],
        Real.log_inv]
    have hs : (∑ j, Real.log (bStar_i j / (qi * w j)) * (bi_alt j - bStar_i j)) =
        -Real.log W * ((∑ j, bi_alt j) - qi) := by
      rw [Finset.sum_congr rfl fun j _ ↦ by rw [hconst j], ← Finset.mul_sum,
        Finset.sum_sub_distrib]
    rwa [hs] at hf
  have hlogW_nn : 0 ≤ Real.log W := by
    have hf0 := hfoc_W 0 (by simp [mem_buyerBudgetSet_iff, hK.le])
    simp only [Pi.zero_apply, Finset.sum_const_zero, zero_sub] at hf0
    exact nonneg_of_mul_nonneg_left (by linarith : 0 ≤ Real.log W * qi) hq_pos
  have hW_ge_one : 1 ≤ W := by
    have hexp := Real.exp_le_exp.mpr hlogW_nn; rwa [Real.exp_zero, Real.exp_log hW_pos] at hexp
  refine ⟨hb_eq, hW_ge_one, fun hq_lt_K ↦ ?_⟩
  let bi_full : κ → ℝ := fun j ↦ K * (w j / W)
  have hfull_sum : ∑ j, bi_full j = K := by
    dsimp [bi_full]; rw [← Finset.mul_sum, ← Finset.sum_div, div_self hW_pos.ne', mul_one]
  have hffull := hfoc_W bi_full (mem_buyerBudgetSet_iff.mpr
    ⟨fun j ↦ mul_nonneg hK.le (div_pos (hw_pos j) hW_pos).le, hfull_sum.le⟩)
  rw [hfull_sum] at hffull
  have hneg_nn := nonneg_of_mul_nonneg_left
    (by linarith : 0 ≤ (-Real.log W) * (K - qi)) (sub_pos.mpr hq_lt_K)
  have hexp := congrArg Real.exp (le_antisymm (by linarith) hlogW_nn)
  rwa [Real.exp_log hW_pos, Real.exp_zero] at hexp

private lemma buyer_optimal_of_rho_lt_one [Fintype ι] [Fintype κ] [Nonempty κ]
    {v : ι → κ → ℝ} (hv : ∀ i j, 0 < v i j) {ρ K : ι → ℝ} (hK : ∀ i, 0 < K i)
    {bStar : ι → κ →
      ℝ} (hbStar_mem : bStar ∈ shmyrevDomain K) (hp_pos : ∀ j, 0 < marketPrice bStar j)
    (hmin : IsMinOn (shmyrevObj v ρ K) (shmyrevDomain K) bStar)
    {i : ι} (hρ0 : 0 < ρ i) (hρ1 : ρ i < 1) {bi' : κ → ℝ} (hbi'_mem : bi' ∈ buyerBudgetSet (K i)) :
    fisherBuyerPayoff v ρ (marketPrice bStar) i bi' ≤
      fisherBuyerPayoff v ρ (marketPrice bStar) i (bStar i) := by
  classical
  have hi_mem := (mem_shmyrevDomain_iff.mp hbStar_mem) i; set p : κ → ℝ := marketPrice bStar
  obtain ⟨hw_pos, hW_pos, _, hw_log, hpayoff_upper, hpayoff_eval_share, _, _⟩ :=
    ces_price_weights hv hp_pos hρ0 hρ1
  set w : κ → ℝ := fun j ↦ (v i j / p j ^ ρ i) ^ (1 / (1 - ρ i)); set W : ℝ := ∑ j, w j
  let qi := totalSpent bStar i
  have hq_nonneg : 0 ≤ qi := by
    dsimp [qi]; rw [totalSpent_def]; exact Finset.sum_nonneg fun j _ ↦ hi_mem.1 j
  rcases eq_or_lt_of_le hq_nonneg with hq0 | hq_pos
  · have hq0' : totalSpent bStar i = 0 := hq0.symm
    have hb_i_zero : ∀ j, bStar i j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hi_mem.1 k).mp
        (by rw [← totalSpent_def, hq0']) j (Finset.mem_univ j)
    let α : κ → ℝ := fun j ↦ w j / W
    have hα_pos : ∀ j, 0 < α j := fun j ↦ div_pos (hw_pos j) hW_pos
    have hα_sum : ∑ j, α j = 1 := by dsimp [α]; rw [← Finset.sum_div, div_self hW_pos.ne']
    let g : ℝ → ℝ := fun t ↦ ∑ j, α j * (-(1 / ρ i) * Real.log (v i j) +
      ((1 - ρ i) / ρ i) * Real.log (α j) + Real.log (p j + t * α j))
    have hg0_nonneg : 0 ≤ g 0 := by
      refine nonneg_of_pos_bound (hK i) (contAt_sum fun j _ ↦ continuousAt_const.mul
        (continuousAt_const.add (contAt_log_affine (hp_pos j).ne'))) fun t ht0 htK ↦ ?_
      let bt_i : κ → ℝ := fun j ↦ t * α j
      have hbt_sum : ∑ j, bt_i j = t := by dsimp [bt_i]; rw [← Finset.mul_sum, hα_sum, mul_one]
      have hmin_le := sub_nonneg.mpr (hmin (update_mem_shmyrevDomain hbStar_mem i
        (mem_buyerBudgetSet_iff.mpr ⟨fun j ↦ mul_nonneg ht0.le (hα_pos j).le,
          hbt_sum.le.trans htK.le⟩)))
      rw [shmyrevObj_update_sub] at hmin_le
      have hs1 : (∑ j, (-(1 / ρ i) * (bt_i j - bStar i j) * Real.log (v i j) +
          ((1 - ρ i) / ρ i) * (bt_i j * Real.log (bt_i j) - bStar i j * Real.log (bStar i j)))) =
          t * (∑ j, α j * (-(1 / ρ i) * Real.log (v i j) + ((1 - ρ i) / ρ i) * Real.log (α j))) +
            ((1 - ρ i) / ρ i) * (t * Real.log t) := by
        rw [Finset.sum_congr rfl fun j _ ↦ show -(1 / ρ i) * (bt_i j -
          bStar i j) * Real.log (v i j) +
            ((1 - ρ i) / ρ i) * (bt_i j * Real.log (bt_i j) - bStar i j * Real.log (bStar i j)) =
            t * (α j * (-(1 / ρ i) * Real.log (v i j) + ((1 - ρ i) / ρ i) * Real.log (α j))) +
              α j * (((1 - ρ i) / ρ i) * (t * Real.log t)) from by
            rw [hb_i_zero j]; dsimp [bt_i]; rw [Real.log_mul ht0.ne' (hα_pos j).ne']; ring,
          Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hα_sum, one_mul]
      have hp_upper : (∑ j, ((p j + (bt_i j - bStar i j)) * Real.log (p j + (bt_i j - bStar i j)) -
          p j * Real.log (p j))) ≤ ∑ j, t * α j * (Real.log (p j + t * α j) + 1) :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [hb_i_zero j, sub_zero]
          simpa [bt_i, add_sub_cancel_left] using
            (mul_log_sub_bounds (hp_pos j) (add_pos (hp_pos j) (mul_pos ht0 (hα_pos j)))).2
      rw [hs1, hbt_sum, hq0'] at hmin_le
      have hid : t * (∑ j, α j * (-(1 / ρ i) * Real.log (v i j) +
          ((1 - ρ i) / ρ i) * Real.log (α j))) + ((1 - ρ i) / ρ i) * (t * Real.log t) +
          (∑ j, t * α j * (Real.log (p j + t * α j) + 1)) +
          (-(t - 0) + ((ρ i - 1) / ρ i) * (t * Real.log t - 0 * Real.log 0)) = t * g t := by
        rw [show (∑ j, t * α j * (Real.log (p j + t * α j) + 1)) =
            t * (∑ j, α j * Real.log (p j + t * α j)) + t * ∑ j, α j from by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by ring,
          hα_sum, show g t = (∑ j, α j * (-(1 / ρ i) * Real.log (v i j) +
            ((1 - ρ i) / ρ i) * Real.log (α j))) + ∑ j, α j * Real.log (p j + t * α j) from by
              dsimp [g]; rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by ring]
        have hρ_ne : ρ i ≠ 0 := hρ0.ne'; field_simp [hρ_ne]; ring
      exact nonneg_of_mul_nonneg_right (by linarith) ht0
    have hg0_val : g 0 = -((1 - ρ i) / ρ i) * Real.log W := by
      dsimp [g]; rw [Finset.sum_congr rfl fun j _ ↦ show α j * (-(1 / ρ i) * Real.log (v i j) +
        ((1 - ρ i) / ρ i) * Real.log (α j) + Real.log (p j + 0 * α j)) =
        α j * (-((1 - ρ i) / ρ i) * Real.log W) from by
          dsimp [α]; rw [zero_mul, add_zero, Real.log_div (hw_pos j).ne' hW_pos.ne', mul_sub,
            hw_log j]; ring,
        ← Finset.sum_mul, hα_sum, one_mul]
    rw [hg0_val] at hg0_nonneg
    have hW_le_one : W ≤ 1 := by
      have hexp := Real.exp_le_exp.mpr
        (by nlinarith [div_pos (by linarith : 0 < 1 - ρ i) hρ0] : Real.log W ≤ 0)
      rwa [Real.exp_log hW_pos, Real.exp_zero] at hexp
    have hWpow_le_one : W ^ ((1 - ρ i) / ρ i) ≤ 1 :=
      (Real.rpow_le_rpow hW_pos.le hW_le_one (div_pos (by linarith) hρ0).le).trans_eq
        (Real.one_rpow _)
    have hrhs_zero : fisherBuyerPayoff v ρ p i (bStar i) = 0 := by
      rw [fisherBuyerPayoff_def]
      simp [hb_i_zero, Real.zero_rpow hρ0.ne', Real.zero_rpow (inv_ne_zero hρ0.ne')]
    rw [hrhs_zero]
    exact (hpayoff_upper bi' (mem_buyerBudgetSet_iff.mp hbi'_mem).1).trans
      (mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (Finset.sum_nonneg fun j _ ↦ (mem_buyerBudgetSet_iff.mp hbi'_mem).1 j))
  · have hi_bset : bStar i ∈ buyerBudgetSet (K i) := by
      rw [shmyrevDomain_def] at hbStar_mem; exact hbStar_mem i
    have hb_pos := buyer_pos_of_isMinOn_of_totalSpent_pos hbStar_mem hp_pos hmin hρ0 hρ1 hq_pos
    have hfoc : ∀ bi_alt ∈ buyerBudgetSet (K i),
        0 ≤ ∑ j, Real.log (bStar i j / ((∑ k, bStar i k) * w j)) * (bi_alt j - bStar i j) := by
      intro bi_alt hbi_alt
      let d : κ → ℝ := fun j ↦ bi_alt j - bStar i j
      let g : ℝ → ℝ := fun t ↦ ∑ j, d j * (-(1 / ρ i) * Real.log (v i j) +
        ((1 - ρ i) / ρ i) * Real.log (bStar i j + t * d j) +
        Real.log (p j + t * d j) - ((1 - ρ i) / ρ i) * Real.log qi)
      have hg0_nonneg : 0 ≤ g 0 := by
        refine nonneg_of_pos_bound zero_lt_one (contAt_sum fun j _ ↦ continuousAt_const.mul
          (((continuousAt_const.add (continuousAt_const.mul (contAt_log_affine (hb_pos j).ne'))).add
            (contAt_log_affine (hp_pos j).ne')).sub continuousAt_const)) fun t ht0 ht1 ↦ ?_
        let bt_i : κ → ℝ := (1 - t) • bStar i + t • bi_alt
        have hmin_le := sub_nonneg.mpr (hmin (update_mem_shmyrevDomain hbStar_mem i
          (convex_buyerBudgetSet (K i) hi_bset hbi_alt (sub_nonneg.mpr ht1.le) ht0.le (by ring))))
        rw [shmyrevObj_update_sub] at hmin_le
        have hdiff_j : ∀ j, bt_i j - bStar i j = t * d j := fun j ↦ by dsimp [bt_i, d]; ring
        have hbt_pos : ∀ j, 0 < bStar i j + t * d j := fun j ↦ by
          dsimp [d]; nlinarith [hb_pos j, (mem_buyerBudgetSet_iff.mp hbi_alt).1 j]
        have hpt_pos : ∀ j, 0 < p j + t * d j := fun j ↦ by
          have hle := single_le_marketPrice
            (fun i' j' ↦ ((mem_shmyrevDomain_iff.mp hbStar_mem) i').1 j') i j
          dsimp [d]; nlinarith [hp_pos j, (mem_buyerBudgetSet_iff.mp hbi_alt).1 j]
        have hqt_eq : ∑ j, bt_i j = qi + t * ∑ j, d j := by
          rw [Finset.sum_congr rfl fun j _ ↦
              (by linarith [hdiff_j j] : bt_i j = bStar i j + t * d j),
            Finset.sum_add_distrib, ← Finset.mul_sum, ← totalSpent_def]
        have hqt_pos : 0 < qi + t * ∑ j, d j := by
          have hsum_nn : 0 ≤ ∑ j, bi_alt j :=
            Finset.sum_nonneg fun j _ ↦ (mem_buyerBudgetSet_iff.mp hbi_alt).1 j
          rw [show ∑ j, d j = (∑ j, bi_alt j) - qi from by
            dsimp [d]; rw [Finset.sum_sub_distrib, ← totalSpent_def]]; nlinarith
        have hs1_upper : (∑ j, (-(1 / ρ i) * (bt_i j - bStar i j) * Real.log (v i j) +
            ((1 - ρ i) / ρ i) * (bt_i j * Real.log (bt_i j) - bStar i j * Real.log (bStar i j)))) ≤
            ∑ j, (-(1 / ρ i) * (t * d j) * Real.log (v i j) +
              ((1 - ρ i) / ρ i) * (t * d j * (Real.log (bStar i j + t * d j) + 1))) :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [hdiff_j j, (by linarith [hdiff_j j] : bt_i j = bStar i j + t * d j)]
            have hbnd := (mul_log_sub_bounds (hb_pos j) (hbt_pos j)).2
            rw [add_sub_cancel_left] at hbnd
            linarith [mul_le_mul_of_nonneg_left hbnd (div_nonneg (by linarith : 0 ≤
              1 - ρ i) hρ0.le)]
        have hs2_upper : (∑ j, ((p j + (bt_i j - bStar i j)) * Real.log (p j +
          (bt_i j - bStar i j)) -
            p j * Real.log (p j))) ≤ ∑ j, t * d j * (Real.log (p j + t * d j) + 1) :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [hdiff_j j]
            simpa [add_sub_cancel_left] using (mul_log_sub_bounds (hp_pos j) (hpt_pos j)).2
        have hs3_upper : -((∑ j, bt_i j) - totalSpent bStar i) +
            ((ρ i - 1) / ρ i) * ((∑ j, bt_i j) * Real.log (∑ j, bt_i j) -
              totalSpent bStar i * Real.log (totalSpent bStar i)) ≤
            -(t * ∑ j, d j) + ((ρ i - 1) / ρ i) * ((t * ∑ j, d j) * (Real.log qi + 1)) := by
          change -((∑ j, bt_i j) - qi) + ((ρ i - 1) / ρ i) *
            ((∑ j, bt_i j) * Real.log (∑ j, bt_i j) - qi * Real.log qi) ≤ _
          rw [hqt_eq, add_sub_cancel_left]
          have hbnd := (mul_log_sub_bounds hq_pos hqt_pos).1; rw [add_sub_cancel_left] at hbnd
          linarith [mul_le_mul_of_nonpos_left hbnd
            (div_nonpos_of_nonpos_of_nonneg (by linarith : ρ i - 1 ≤ 0) hρ0.le)]
        have hid : (∑ j, (-(1 / ρ i) * (t * d j) * Real.log (v i j) +
            ((1 - ρ i) / ρ i) * (t * d j * (Real.log (bStar i j + t * d j) + 1)))) +
            (∑ j, t * d j * (Real.log (p j + t * d j) + 1)) +
            (-(t * ∑ j, d j) + ((ρ i - 1) / ρ i) * ((t * ∑ j, d j) * (Real.log qi + 1))) =
            t * g t := by
          rw [show -(t * ∑ j, d j) = ∑ j, -(t * d j) by rw [Finset.mul_sum, Finset.sum_neg_distrib],
            show ((ρ i - 1) / ρ i) * ((t * ∑ j, d j) * (Real.log qi + 1)) =
              ∑ j, ((ρ i - 1) / ρ i) * (t * d j * (Real.log qi + 1)) by
                rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum],
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          dsimp [g]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hρ_ne : ρ i ≠ 0 := hρ0.ne'; field_simp [hρ_ne]; ring
        exact nonneg_of_mul_nonneg_right (by linarith) ht0
      have hg0_eq : g 0 = ((1 - ρ i) / ρ i) *
          ∑ j, Real.log (bStar i j / ((∑ k, bStar i k) * w j)) * (bi_alt j - bStar i j) := by
        dsimp [g, d]; rw [Finset.mul_sum, ← totalSpent_def]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hvi : -(1 / ρ i) * Real.log (v i j) =
            -(((1 - ρ i) / ρ i) * Real.log (w j)) - Real.log (p j) := by linarith [hw_log j]
        rw [zero_mul, add_zero, add_zero, hvi,
          Real.log_div (hb_pos j).ne' (mul_pos hq_pos (hw_pos j)).ne',
          Real.log_mul hq_pos.ne' (hw_pos j).ne']; ring
      rw [hg0_eq] at hg0_nonneg
      exact nonneg_of_mul_nonneg_right hg0_nonneg (div_pos (by linarith) hρ0)
    obtain ⟨hb_eq, hW_ge_one, hW_one_of_lt⟩ :=
      share_and_W_of_hfoc (hK i) hi_bset hb_pos hw_pos hfoc
    have hbStar_payoff :
        fisherBuyerPayoff v ρ p i (bStar i) = (W ^ ((1 - ρ i) / ρ i) - 1) * qi := by
      have heq : bStar i = fun j ↦ qi * (w j / W) := funext fun j ↦ by
        rw [hb_eq j, ← totalSpent_def]
      rw [heq]; exact hpayoff_eval_share qi hq_nonneg
    rw [hbStar_payoff]
    rcases lt_or_eq_of_le hi_mem.2 with hq_lt_K | hq_eq_K
    · have hW_one : W = 1 := hW_one_of_lt (by rwa [← totalSpent_def])
      have hup := hpayoff_upper bi' (mem_buyerBudgetSet_iff.mp hbi'_mem).1
      rw [hW_one, Real.one_rpow] at hup ⊢; simp only [sub_self, zero_mul] at hup ⊢; exact hup
    · have hWpow_ge_one : 1 ≤ W ^ ((1 - ρ i) / ρ i) :=
        (Real.one_rpow _).symm.trans_le
          (Real.rpow_le_rpow zero_le_one hW_ge_one (div_pos (by linarith) hρ0).le)
      calc
        fisherBuyerPayoff v ρ p i bi' ≤ (W ^ ((1 - ρ i) / ρ i) - 1) * ∑ j, bi' j :=
          hpayoff_upper bi' (mem_buyerBudgetSet_iff.mp hbi'_mem).1
        _ ≤ (W ^ ((1 - ρ i) / ρ i) - 1) * K i :=
          mul_le_mul_of_nonneg_left (mem_buyerBudgetSet_iff.mp hbi'_mem).2 (by linarith)
        _ = (W ^ ((1 - ρ i) / ρ i) - 1) * qi := by rw [← hq_eq_K]

/-- **Market Equilibrium Optimality of `SH-QCES`**: Every minimum point of the Shmyrev convex
program `SH-QCES` on `shmyrevDomain K` is a quasi-CES Fisher market equilibrium spending. -/
theorem isMarketEquilibriumSpending_of_isMinOn_shmyrevObj
    [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {v : ι → κ → ℝ} (hv : ∀ i j, 0 < v i j)
    {ρ : ι → ℝ} (hρ_pos : ∀ i, 0 < ρ i) (hρ_le : ∀ i, ρ i ≤ 1) {K : ι → ℝ} (hK : ∀ i, 0 < K i)
    {bStar : ι → κ → ℝ} (hbStar_mem : bStar ∈ shmyrevDomain K)
    (hmin : IsMinOn (shmyrevObj v ρ K) (shmyrevDomain K) bStar) :
    IsMarketEquilibriumSpending v ρ K bStar := by
  have hp_pos := marketPrice_pos_of_isMinOn_shmyrevObj hρ_pos hρ_le hK hbStar_mem hmin
  rw [isMarketEquilibriumSpending_iff]
  refine ⟨hbStar_mem, hp_pos, fun i bi' hbi'_mem ↦ ?_⟩
  rcases lt_or_eq_of_le (hρ_le i) with hρ_lt | hρ_eq
  · exact buyer_optimal_of_rho_lt_one hv hK hbStar_mem hp_pos hmin (hρ_pos i) hρ_lt hbi'_mem
  · exact buyer_optimal_of_rho_eq_one hv hbStar_mem hp_pos hmin hρ_eq hbi'_mem

/-! ### 2. Exact Converse: Every Market Equilibrium Spending Minimizes `SH-QCES` -/

private noncomputable def buyerFullDiff [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (ρ : ι → ℝ) (b bStar : ι → κ → ℝ) (i : ι) : ℝ :=
  (∑ j, (-(1 / ρ i) * (b i j - bStar i j) * Real.log (v i j) +
      (b i j - bStar i j) * Real.log (marketPrice bStar j) +
      ((1 - ρ i) / ρ i) * (b i j * Real.log (b i j) - bStar i j * Real.log (bStar i j)))) +
    ((ρ i - 1) / ρ i) *
      (totalSpent b i * Real.log (totalSpent b i) -
        totalSpent bStar i * Real.log (totalSpent bStar i))

private lemma price_log_sum_lower_bound [Fintype ι] [Fintype κ]
    {b bStar : ι → κ → ℝ} (hb : ∀ i j, 0 ≤ b i j) (hp_pos : ∀ j, 0 < marketPrice bStar j) :
    (∑ i, ∑ j, (b i j - bStar i j) * Real.log (marketPrice bStar j)) +
        ∑ i, (totalSpent b i - totalSpent bStar i) ≤
      ∑ j, (marketPrice b j * Real.log (marketPrice b j) -
        marketPrice bStar j * Real.log (marketPrice bStar j)) := by
  have hterm : ∀ j,
      (marketPrice b j - marketPrice bStar j) * (Real.log (marketPrice bStar j) + 1) ≤
        marketPrice b j * Real.log (marketPrice b j) -
          marketPrice bStar j * Real.log (marketPrice bStar j) := fun j ↦ by
    have hy_nn : 0 ≤ marketPrice b j := by
      rw [marketPrice_def]; exact Finset.sum_nonneg fun i _ ↦ hb i j
    rcases eq_or_lt_of_le hy_nn with hy0 | hy_pos
    · rw [← hy0]; simp only [zero_mul, zero_sub]; linarith [hp_pos j]
    · exact mul_log_sub_ge (hp_pos j) hy_pos
  have hsum_j := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  have hsplit :
      (∑ j, (marketPrice b j - marketPrice bStar j) * (Real.log (marketPrice bStar j) + 1)) =
        (∑ i, ∑ j, (b i j - bStar i j) * Real.log (marketPrice bStar j)) +
          ∑ i, (totalSpent b i - totalSpent bStar i) := by
    rw [show (∑ j, (marketPrice b j - marketPrice bStar j) * (Real.log (marketPrice bStar j) + 1)) =
        (∑ j, (marketPrice b j - marketPrice bStar j) * Real.log (marketPrice bStar j)) +
          ∑ j, (marketPrice b j - marketPrice bStar j) from by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
      show (∑ j, (marketPrice b j - marketPrice bStar j) * Real.log (marketPrice bStar j)) =
        ∑ i, ∑ j, (b i j - bStar i j) * Real.log (marketPrice bStar j) from by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [marketPrice_def, marketPrice_def, ← Finset.sum_sub_distrib, Finset.sum_mul],
      show (∑ j, (marketPrice b j - marketPrice bStar j)) =
        ∑ i, (totalSpent b i - totalSpent bStar i) from by
          simp_rw [marketPrice_def, totalSpent_def,
            ← Finset.sum_sub_distrib]; exact Finset.sum_comm]
  linarith

private lemma buyerDiff_nonneg_of_rho_eq_one [Fintype ι] [Fintype κ] [Nonempty κ]
    {v : ι → κ → ℝ} (hv : ∀ i j, 0 < v i j) {ρ K : ι → ℝ}
    {bStar : ι → κ →
      ℝ} (hbStar_mem : bStar ∈ shmyrevDomain K) (hp_pos : ∀ j, 0 < marketPrice bStar j)
    {i : ι} (hρi : ρ i = 1) (hopt_i : ∀ bi' ∈ buyerBudgetSet (K i),
      fisherBuyerPayoff v ρ (marketPrice bStar) i bi' ≤
        fisherBuyerPayoff v ρ (marketPrice bStar) i (bStar i))
    {b : ι → κ → ℝ} (hbi_mem : b i ∈ buyerBudgetSet (K i)) :
    0 ≤ buyerFullDiff v ρ b bStar i := by
  set p := marketPrice bStar
  have hpayoff_one : ∀ b_vec : κ → ℝ,
      fisherBuyerPayoff v ρ p i b_vec = ∑ j, (v i j / p j - 1) * b_vec j := fun b_vec ↦ by
    rw [fisherBuyerPayoff_def, hρi, div_self one_ne_zero, Real.rpow_one,
      show ∑ j, v i j * (b_vec j / p j) ^ (1 : ℝ) = ∑ j, (v i j / p j) * b_vec j from
        Finset.sum_congr rfl fun j _ ↦ by rw [Real.rpow_one]; ring,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hlin1 : ∀ bi_alt ∈ buyerBudgetSet (K i),
      ∑ j, (v i j / p j - 1) * bi_alt j ≤ ∑ j, (v i j / p j - 1) * bStar i j :=
    fun bi_alt hbi_alt ↦ by have hle := hopt_i bi_alt hbi_alt; rwa [hpayoff_one, hpayoff_one] at hle
  have hobj_eq : buyerFullDiff v ρ b bStar i =
      (∑ j, Real.log (v i j / p j) * bStar i j) - ∑ j, Real.log (v i j / p j) * b i j := by
    dsimp [buyerFullDiff]; rw [hρi, ← Finset.sum_sub_distrib]
    simp only [one_div_one, sub_self, zero_div, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.log_div (hv i j).ne' (hp_pos j).ne']; ring
  rw [hobj_eq, sub_nonneg]
  exact rho_eq_one_linear_opt hv hbStar_mem hp_pos i (fun x ↦ x - 1)
    (fun _ _ hxy ↦ sub_lt_sub_right hxy 1) (sub_self 1) hlin1
    Real.log (fun hx hy hxy ↦ Real.log_le_log hx hxy) Real.log_one hbi_mem

private lemma entropyTerm_eq_kl_sub_log [Fintype κ] [Nonempty κ]
    {w x : κ → ℝ} (hw : ∀ j, 0 < w j) (hx : ∀ j, 0 ≤ x j) :
    (∑ j, (x j * Real.log (x j) - x j * Real.log (w j))) -
        (∑ j, x j) * Real.log (∑ j, x j) =
      (if (∑ j, x j) = 0 then 0
        else ∑ j, Optimization.klDivergenceScalar (x j) ((∑ k, x k) * w j / ∑ k, w k)) -
        (∑ j, x j) * Real.log (∑ k, w k) := by
  set W := ∑ k, w k; set q := ∑ k, x k
  by_cases hq0 : q = 0
  · have hx0 : ∀ j, x j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hx k).mp hq0 j (Finset.mem_univ j)
    simp [hx0, hq0]
  · have hq_pos : 0 < q := lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ hx j) (Ne.symm hq0)
    have hW_pos : 0 < W := Finset.sum_pos (fun j _ ↦ hw j) Finset.univ_nonempty
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq0]
    have hterm : ∀ j, Optimization.klDivergenceScalar (x j) (q * w j / W) =
        (x j * Real.log (x j) - x j * Real.log (w j)) -
          x j * Real.log q + x j * Real.log W + (q * w j / W - x j) := fun j ↦ by
      rw [Optimization.klDivergenceScalar_def]
      rcases eq_or_lt_of_le (hx j) with hxj0 | hxj_pos
      · simp [← hxj0]
      · have hy_pos : 0 < q * w j / W := div_pos (mul_pos hq_pos (hw j)) hW_pos
        rw [Real.log_div hxj_pos.ne' hy_pos.ne',
          Real.log_div (mul_pos hq_pos (hw j)).ne' hW_pos.ne',
          Real.log_mul hq_pos.ne' (hw j).ne']; ring
    have hsum_y : ∑ j, (q * w j / W) = q := by
      rw [← Finset.sum_div, ← Finset.mul_sum]; change (q * W) / W = q
      exact mul_div_cancel_right₀ q hW_pos.ne'
    have hzero_diff : ∑ j, (q * w j / W - x j) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_y]; exact sub_self q
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_sub_distrib,
      show ∑ j, x j * Real.log W = q * Real.log W by rw [← Finset.sum_mul],
      show ∑ j, x j * Real.log q = q * Real.log q by rw [← Finset.sum_mul],
      hzero_diff, Finset.sum_sub_distrib]
    ring

private lemma buyerDiff_nonneg_of_rho_lt_one [Fintype ι] [Fintype κ] [Nonempty κ]
    {v : ι → κ → ℝ} (hv : ∀ i j, 0 < v i j) {ρ K : ι → ℝ} (hK : ∀ i, 0 < K i)
    {bStar : ι → κ →
      ℝ} (hbStar_mem : bStar ∈ shmyrevDomain K) (hp_pos : ∀ j, 0 < marketPrice bStar j)
    {i : ι} (hρ0 : 0 < ρ i) (hρ1 : ρ i < 1) (hopt_i : ∀ bi' ∈ buyerBudgetSet (K i),
      fisherBuyerPayoff v ρ (marketPrice bStar) i bi' ≤
        fisherBuyerPayoff v ρ (marketPrice bStar) i (bStar i))
    {b : ι → κ → ℝ} (hbi_mem : b i ∈ buyerBudgetSet (K i)) :
    0 ≤ buyerFullDiff v ρ b bStar i := by
  set p := marketPrice bStar
  have hi_mem : bStar i ∈ buyerBudgetSet (K i) := by
    rw [shmyrevDomain_def] at hbStar_mem; exact hbStar_mem i
  obtain ⟨hw_pos, hW_pos, hw_rpow, hw_log, _, hpayoff_eval_share, hW_log_le,
    hW_log_ge⟩ := ces_price_weights hv hp_pos hρ0 hρ1
  set w : κ → ℝ := fun j ↦ (v i j / p j ^ ρ i) ^ (1 / (1 - ρ i)); set W : ℝ := ∑ j, w j
  let c_ρ : ℝ := (1 - ρ i) / ρ i; have hc_ρ_pos : 0 < c_ρ := div_pos (by linarith) hρ0
  let E : (κ → ℝ) → ℝ := fun x ↦
    (∑ j, (x j * Real.log (x j) - x j * Real.log (w j))) - (∑ j, x j) * Real.log (∑ j, x j)
  have hfactor : buyerFullDiff v ρ b bStar i = c_ρ * (E (b i) - E (bStar i)) := by
    dsimp [buyerFullDiff, E, c_ρ]; rw [totalSpent_def, totalSpent_def, mul_sub, mul_sub]
    have hsum_eq :
        (∑ j, (-(1 / ρ i) * (b i j - bStar i j) * Real.log (v i j) +
            (b i j - bStar i j) * Real.log (p j) +
            ((1 - ρ i) / ρ i) * (b i j * Real.log (b i j) - bStar i j * Real.log (bStar i j)))) =
          ∑ j, ((1 - ρ i) / ρ i) *
            ((b i j * Real.log (b i j) - b i j * Real.log (w j)) -
              (bStar i j * Real.log (bStar i j) - bStar i j * Real.log (w j))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hvw : -(1 / ρ i) * Real.log (v i j) + Real.log (p j) =
          -((1 - ρ i) / ρ i) * Real.log (w j) := by linarith [hw_log j]
      linear_combination (b i j - bStar i j) * hvw
    rw [hsum_eq, ← Finset.mul_sum, Finset.sum_sub_distrib]; ring
  rw [hfactor]; refine mul_nonneg hc_ρ_pos.le (sub_nonneg.mpr ?_)
  set q := ∑ j, b i j; set qStar := ∑ j, bStar i j
  have hE_bi : -q * Real.log W ≤ E (b i) := by
    dsimp [E]; rw [entropyTerm_eq_kl_sub_log hw_pos (mem_buyerBudgetSet_iff.mp hbi_mem).1]
    have hkl_nn : 0 ≤ (if q = 0 then 0
        else ∑ j, Optimization.klDivergenceScalar (b i j) (q * w j / W)) := by
      split_ifs with hq0
      · exact le_rfl
      · have hq_pos : 0 < q := lt_of_le_of_ne
          (Finset.sum_nonneg fun j _ ↦ (mem_buyerBudgetSet_iff.mp hbi_mem).1 j) (Ne.symm hq0)
        exact Finset.sum_nonneg fun j _ ↦ Optimization.klDivergenceScalar_nonneg
          ((mem_buyerBudgetSet_iff.mp hbi_mem).1 j) (div_pos (mul_pos hq_pos (hw_pos j)) hW_pos)
    linarith
  dsimp [E]; rw [entropyTerm_eq_kl_sub_log hw_pos (mem_buyerBudgetSet_iff.mp hi_mem).1]
  have hqStar_nn : 0 ≤ qStar := Finset.sum_nonneg fun j _ ↦ (mem_buyerBudgetSet_iff.mp hi_mem).1 j
  rcases eq_or_lt_of_le hqStar_nn with hqStar0 | hqStar_pos
  · have hqStar0' : qStar = 0 := hqStar0.symm
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hqStar0' h,
      show (∑ j, bStar i j) * Real.log (∑ k, w k) = 0 by
        change qStar * Real.log (∑ k, w k) = 0; rw [hqStar0', zero_mul], sub_zero]
    have hbStar_zero : ∀ j, bStar i j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ (mem_buyerBudgetSet_iff.mp hi_mem).1 k).mp
        hqStar0' j (Finset.mem_univ j)
    let bi_full : κ → ℝ := fun j ↦ K i * (w j / W)
    have hfull_sum : ∑ j, bi_full j = K i := by
      dsimp [bi_full]; rw [← Finset.mul_sum, ← Finset.sum_div, div_self hW_pos.ne', mul_one]
    have hle := hopt_i bi_full (mem_buyerBudgetSet_iff.mpr
      ⟨fun j ↦ mul_nonneg (hK i).le (div_pos (hw_pos j) hW_pos).le, hfull_sum.le⟩)
    rw [hpayoff_eval_share (K i) (hK i).le,
      show fisherBuyerPayoff v ρ p i (bStar i) = 0 by
        rw [fisherBuyerPayoff_def]
        simp [hbStar_zero, Real.zero_rpow hρ0.ne', Real.zero_rpow (inv_ne_zero hρ0.ne')]] at hle
    have hWc_le : W ^ c_ρ ≤ 1 := by nlinarith [nonpos_of_mul_nonpos_left hle (hK i)]
    have hq_nn : 0 ≤ q := Finset.sum_nonneg fun j _ ↦ (mem_buyerBudgetSet_iff.mp hbi_mem).1 j
    linarith [mul_nonpos_of_nonneg_of_nonpos hq_nn (hW_log_le hWc_le)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqStar_pos.ne']
    let bi_target : κ → ℝ := fun j ↦ qStar * (w j / W)
    have htarget_sum : ∑ j, bi_target j = qStar := by
      dsimp [bi_target]; rw [← Finset.mul_sum, ← Finset.sum_div, div_self hW_pos.ne', mul_one]
    have hle_target := hopt_i bi_target (mem_buyerBudgetSet_iff.mpr
      ⟨fun j ↦ mul_nonneg hqStar_pos.le (div_pos (hw_pos j) hW_pos).le,
        htarget_sum.le.trans (mem_buyerBudgetSet_iff.mp hi_mem).2⟩)
    rw [hpayoff_eval_share qStar hqStar_pos.le] at hle_target
    have hbStar_val : fisherBuyerPayoff v ρ p i (bStar i) =
        (∑ j, w j ^ (1 - ρ i) * bStar i j ^ ρ i) ^ (1 / ρ i) - qStar := by
      rw [fisherBuyerPayoff_def]; congr 1; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hw_rpow j, Real.div_rpow ((mem_buyerBudgetSet_iff.mp hi_mem).1 j) (hp_pos j).le]
      have hp_ne : p j ^ ρ i ≠ 0 := (Real.rpow_pos_of_pos (hp_pos j) _).ne'; field_simp [hp_ne]
    have hces_eq : (∑ j, w j ^ (1 - ρ i) * bStar i j ^ ρ i) ^ (1 / ρ i) =
        W ^ ((1 - ρ i) / ρ i) * qStar :=
      le_antisymm (ces_weighted_rpow_le hρ0 hρ1 hw_pos (mem_buyerBudgetSet_iff.mp hi_mem).1)
        (by linarith)
    have hshare := (ces_weighted_rpow_eq_iff hρ0 hρ1 hw_pos
      (mem_buyerBudgetSet_iff.mp hi_mem).1 hqStar_pos).mp hces_eq
    have hbStar_eq : ∀ j, bStar i j = qStar * w j / W := fun j ↦ by
      calc bStar i j = (bStar i j / qStar) * qStar := (div_mul_cancel₀ _ hqStar_pos.ne').symm
        _ = (w j / W) * qStar := by rw [hshare j]
        _ = qStar * w j / W := by ring
    rw [show ∑ j, Optimization.klDivergenceScalar (bStar i j) (qStar * w j / W) = 0 from
      Finset.sum_eq_zero fun j _ ↦ by rw [hbStar_eq j, Optimization.klDivergenceScalar_self],
      zero_sub]
    have hbStar_payoff : fisherBuyerPayoff v ρ p i (bStar i) = (W ^ c_ρ - 1) * qStar := by
      have heq : bStar i = fun j ↦ qStar * (w j / W) := funext fun j ↦ by rw [hbStar_eq j]; ring
      rw [heq]; exact hpayoff_eval_share qStar hqStar_pos.le
    have hlogW_nn : 0 ≤ Real.log W := by
      have hle0 := hopt_i 0 (by simp [mem_buyerBudgetSet_iff, (hK i).le])
      rw [show fisherBuyerPayoff v ρ p i 0 = 0 by
        rw [fisherBuyerPayoff_def]
        simp [Real.zero_rpow hρ0.ne', Real.zero_rpow (inv_ne_zero hρ0.ne')],
        hbStar_payoff] at hle0
      exact hW_log_ge (by nlinarith [nonneg_of_mul_nonneg_left hle0 hqStar_pos])
    rcases lt_or_eq_of_le (mem_buyerBudgetSet_iff.mp hi_mem).2 with hq_lt_K | hq_eq_K
    · let bi_full : κ → ℝ := fun j ↦ K i * (w j / W)
      have hfull_sum : ∑ j, bi_full j = K i := by
        dsimp [bi_full]; rw [← Finset.mul_sum, ← Finset.sum_div, div_self hW_pos.ne', mul_one]
      have hle := hopt_i bi_full (mem_buyerBudgetSet_iff.mpr
        ⟨fun j ↦ mul_nonneg (hK i).le (div_pos (hw_pos j) hW_pos).le, hfull_sum.le⟩)
      rw [hpayoff_eval_share (K i) (hK i).le, hbStar_payoff] at hle
      have hWc_le : W ^ c_ρ ≤ 1 := by
        nlinarith [nonpos_of_mul_nonpos_left (by linarith : (W ^ c_ρ - 1) * (K i - qStar) ≤ 0)
          (sub_pos.mpr hq_lt_K)]
      have hlogW0 : Real.log W = 0 := le_antisymm (hW_log_le hWc_le) hlogW_nn
      rw [hlogW0] at hE_bi ⊢; simp only [mul_zero, neg_zero] at hE_bi ⊢; exact hE_bi
    · have hq_le_qStar : q ≤ qStar := (mem_buyerBudgetSet_iff.mp hbi_mem).2.trans_eq hq_eq_K.symm
      nlinarith [mul_le_mul_of_nonneg_right hq_le_qStar hlogW_nn]

/-- **Converse of Lemma 11**: Every quasi-CES Fisher market equilibrium spending $b^*$ for
$\rho_i \in (0, 1]$ is a global minimizer of the Shmyrev convex program `SH-QCES` on
`shmyrevDomain K`. -/
theorem isMinOn_shmyrevObj_of_isMarketEquilibriumSpending
    [Fintype ι] [Fintype κ] [Nonempty κ]
    {v : ι → κ → ℝ} (hv : ∀ i j, 0 < v i j)
    {ρ : ι → ℝ} (hρ_pos : ∀ i, 0 < ρ i) (hρ_le : ∀ i, ρ i ≤ 1) {K : ι → ℝ} (hK : ∀ i, 0 < K i)
    {bStar : ι → κ → ℝ} (hME : IsMarketEquilibriumSpending v ρ K bStar) :
    IsMinOn (shmyrevObj v ρ K) (shmyrevDomain K) bStar := by
  rcases isMarketEquilibriumSpending_iff.mp hME with ⟨hbStar_mem, hp_pos, hopt⟩
  intro b hb_mem
  let buyerObjDiff : ι → ℝ := fun i ↦
    (∑ j, (-(1 / ρ i) * (b i j - bStar i j) * Real.log (v i j) +
        ((1 - ρ i) / ρ i) * (b i j * Real.log (b i j) - bStar i j * Real.log (bStar i j)))) +
      (-(totalSpent b i - totalSpent bStar i) +
        ((ρ i - 1) / ρ i) *
          (totalSpent b i * Real.log (totalSpent b i) -
            totalSpent bStar i * Real.log (totalSpent bStar i)))
  have hobj_sub : shmyrevObj v ρ K b - shmyrevObj v ρ K bStar =
      (∑ j, (marketPrice b j * Real.log (marketPrice b j) -
        marketPrice bStar j * Real.log (marketPrice bStar j))) + ∑ i, buyerObjDiff i := by
    rw [shmyrevObj_def, shmyrevObj_def]
    have h2 : (∑ j, marketPrice b j * Real.log (marketPrice b j)) -
        (∑ j, marketPrice bStar j * Real.log (marketPrice bStar j)) =
        ∑ j, (marketPrice b j * Real.log (marketPrice b j) -
          marketPrice bStar j * Real.log (marketPrice bStar j)) := by rw [← Finset.sum_sub_distrib]
    have h13 :
        ((∑ i, ∑ j, (-(1 / ρ i) * b i j * Real.log (v i j) +
            ((1 - ρ i) / ρ i) * (b i j * Real.log (b i j)))) -
          (∑ i, ∑ j, (-(1 / ρ i) * bStar i j * Real.log (v i j) +
            ((1 - ρ i) / ρ i) * (bStar i j * Real.log (bStar i j))))) +
        ((∑ i, (unspentBudget K b i +
            ((ρ i - 1) / ρ i) * (totalSpent b i * Real.log (totalSpent b i)))) -
          (∑ i, (unspentBudget K bStar i +
            ((ρ i - 1) / ρ i) * (totalSpent bStar i * Real.log (totalSpent bStar i))))) =
        ∑ i, buyerObjDiff i := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [buyerObjDiff]; rw [← Finset.sum_sub_distrib, unspentBudget_def, unspentBudget_def]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by ring) (by ring)
    linarith
  have hp_lb := price_log_sum_lower_bound (fun i ↦ ((mem_shmyrevDomain_iff.mp hb_mem) i).1) hp_pos
  have hbuyer_nn : ∀ i, 0 ≤ buyerFullDiff v ρ b bStar i := fun i ↦ by
    have hbi_mem : b i ∈ buyerBudgetSet (K i) := by rw [shmyrevDomain_def] at hb_mem; exact hb_mem i
    rcases lt_or_eq_of_le (hρ_le i) with hρ_lt | hρ_eq
    · exact buyerDiff_nonneg_of_rho_lt_one hv hK hbStar_mem hp_pos (hρ_pos i) hρ_lt (hopt i) hbi_mem
    · exact buyerDiff_nonneg_of_rho_eq_one hv hbStar_mem hp_pos hρ_eq (hopt i) hbi_mem
  have hcombine : ∑ i, buyerFullDiff v ρ b bStar i =
      ((∑ i, ∑ j, (b i j - bStar i j) * Real.log (marketPrice bStar j)) +
        ∑ i, (totalSpent b i - totalSpent bStar i)) + ∑ i, buyerObjDiff i := by
    have hstep : ∀ i, buyerFullDiff v ρ b bStar i =
        ((∑ j, (b i j - bStar i j) * Real.log (marketPrice bStar j)) +
          (totalSpent b i - totalSpent bStar i)) + buyerObjDiff i := fun i ↦ by
      dsimp [buyerFullDiff, buyerObjDiff]
      rw [show (∑ j, (-(1 / ρ i) * (b i j - bStar i j) * Real.log (v i j) +
            (b i j - bStar i j) * Real.log (marketPrice bStar j) +
            ((1 - ρ i) / ρ i) * (b i j * Real.log (b i j) - bStar i j * Real.log (bStar i j)))) =
          (∑ j, (b i j - bStar i j) * Real.log (marketPrice bStar j)) +
            ∑ j, (-(1 / ρ i) * (b i j - bStar i j) * Real.log (v i j) +
              ((1 - ρ i) / ρ i) * (b i j * Real.log (b i j) -
                bStar i j * Real.log (bStar i j))) from by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ hstep i, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsum_nn : 0 ≤ ∑ i, buyerFullDiff v ρ b bStar i := Finset.sum_nonneg fun i _ ↦ hbuyer_nn i
  exact sub_nonneg.mp (by linarith)

/-- **Full Equivalence for `SH-QCES` (Lemma 11)**: For $v_{ij} > 0$, $K_i > 0$, and
$\rho_i \in (0, 1]$, a feasible spending profile $b^* \in C$ minimizes `shmyrevObj` on $C$ if and
only if $b^*$ is a quasi-CES Fisher market equilibrium spending. -/
theorem isMinOn_shmyrevObj_iff_isMarketEquilibriumSpending
    [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {v : ι → κ → ℝ} (hv : ∀ i j, 0 < v i j)
    {ρ : ι → ℝ} (hρ_pos : ∀ i, 0 < ρ i) (hρ_le : ∀ i, ρ i ≤ 1) {K : ι → ℝ} (hK : ∀ i, 0 < K i)
    {bStar : ι → κ → ℝ} (hbStar_mem : bStar ∈ shmyrevDomain K) :
    IsMinOn (shmyrevObj v ρ K) (shmyrevDomain K) bStar ↔
      IsMarketEquilibriumSpending v ρ K bStar :=
  ⟨isMarketEquilibriumSpending_of_isMinOn_shmyrevObj hv hρ_pos hρ_le hK hbStar_mem,
    isMinOn_shmyrevObj_of_isMarketEquilibriumSpending hv hρ_pos hρ_le hK⟩

/-! ### 3. Equilibrium Existence, Market-Clearing Allocations, and Share Laws -/

/-- Existence of a market equilibrium spending in any quasi-CES Fisher market with strictly
positive valuations, budgets, and substitution parameters $\rho_i \in (0, 1]$. -/
theorem exists_isMarketEquilibriumSpending
    [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {v : ι → κ → ℝ} (hv : ∀ i j, 0 < v i j)
    {ρ : ι → ℝ} (hρ_pos : ∀ i, 0 < ρ i) (hρ_le : ∀ i, ρ i ≤ 1) {K : ι → ℝ} (hK : ∀ i, 0 < K i) :
    ∃ bStar, IsMarketEquilibriumSpending v ρ K bStar := by
  obtain ⟨bStar, hb_mem, hmin⟩ := exists_isMinOn_shmyrevObj v ρ fun i ↦ (hK i).le
  exact ⟨bStar, isMarketEquilibriumSpending_of_isMinOn_shmyrevObj hv hρ_pos hρ_le hK hb_mem hmin⟩

/-- **Primal Market-Clearing Equilibrium Allocation**: From any minimizer $b^*$ of `shmyrevObj` on
`shmyrevDomain K`, the prices $p_j = \sum_i b_{ij}^* > 0$ and normalized allocations
$x_{ij} = b_{ij}^* / p_j$ satisfy market clearing $\sum_i x_{ij} = 1$, budget feasibility
$\sum_j p_j x_{ij} \le K_i$, and quasi-CES utility maximization over each buyer's budget set. -/
theorem exists_marketClearing_allocation_of_isMinOn_shmyrevObj
    [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {v : ι → κ → ℝ} (hv : ∀ i j, 0 < v i j)
    {ρ : ι → ℝ} (hρ_pos : ∀ i, 0 < ρ i) (hρ_le : ∀ i, ρ i ≤ 1) {K : ι → ℝ} (hK : ∀ i, 0 < K i)
    {bStar : ι → κ → ℝ} (hbStar_mem : bStar ∈ shmyrevDomain K)
    (hmin : IsMinOn (shmyrevObj v ρ K) (shmyrevDomain K) bStar) :
    ∃ p : κ → ℝ, ∃ x : ι → κ → ℝ,
      (∀ j, 0 < p j) ∧ (∀ i j, 0 ≤ x i j) ∧ (∀ j, ∑ i, x i j = 1) ∧
      (∀ i, ∑ j, p j * x i j ≤ K i) ∧
      ∀ i, ∀ xi : κ → ℝ, (∀ j, 0 ≤ xi j) → (∑ j, p j * xi j ≤ K i) →
        (∑ j, v i j * xi j ^ ρ i) ^ (1 / ρ i) - ∑ j, p j * xi j ≤
          (∑ j, v i j * x i j ^ ρ i) ^ (1 / ρ i) - ∑ j, p j * x i j := by
  obtain ⟨_, hp_pos, hopt⟩ := isMarketEquilibriumSpending_iff.mp
    (isMarketEquilibriumSpending_of_isMinOn_shmyrevObj hv hρ_pos hρ_le hK hbStar_mem hmin)
  refine ⟨marketPrice bStar, fun i j ↦ bStar i j / marketPrice bStar j,
    hp_pos, fun i j ↦ div_nonneg (((mem_shmyrevDomain_iff.mp hbStar_mem) i).1 j) (hp_pos j).le,
    fun j ↦ by rw [← Finset.sum_div, ← marketPrice_def, div_self (hp_pos j).ne'],
    fun i ↦ ?_, fun i xi hxi_nn hxi_bud ↦ ?_⟩
  · have hsum : ∑ j, marketPrice bStar j * (bStar i j / marketPrice bStar j) =
        totalSpent bStar i := by
      rw [totalSpent_def]; exact Finset.sum_congr rfl fun j _ ↦ mul_div_cancel₀ _ (hp_pos j).ne'
    rw [hsum]; exact ((mem_shmyrevDomain_iff.mp hbStar_mem) i).2
  · let bi' : κ → ℝ := fun j ↦ marketPrice bStar j * xi j
    have hle := hopt i bi' (mem_buyerBudgetSet_iff.mpr
      ⟨fun j ↦ mul_nonneg (hp_pos j).le (hxi_nn j), hxi_bud⟩)
    rw [fisherBuyerPayoff_def, fisherBuyerPayoff_def] at hle
    have hlhs : (∑ j, v i j * (bi' j / marketPrice bStar j) ^ ρ i) ^ (1 / ρ i) - ∑ j, bi' j =
        (∑ j, v i j * xi j ^ ρ i) ^ (1 / ρ i) - ∑ j, marketPrice bStar j * xi j := by
      dsimp [bi']; congr 1; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [mul_div_cancel_left₀ _ (hp_pos j).ne']
    have hrhs :
        (∑ j, v i j * (bStar i j / marketPrice bStar j) ^ ρ i) ^ (1 / ρ i) - ∑ j, bStar i j =
          (∑ j, v i j * (bStar i j / marketPrice bStar j) ^ ρ i) ^ (1 / ρ i) -
            ∑ j, marketPrice bStar j * (bStar i j / marketPrice bStar j) := by
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ (mul_div_cancel₀ _ (hp_pos j).ne').symm
    linarith

/-- **Equilibrium Spending Share Law (Coin-Specific Unit Costs)**: For coin-specific unit costs
$c_k > 0$, any market equilibrium spending $b^*$ of `economyValuation vCoin (fun _ k ↦ cCoin k) ρ`
with $0 < \rho_i < 1$ and $0 < \sum_k b_{ik}^*$ allocates shares according to
`quasiCESShare (fun j ↦ vCoin j / cCoin j) (marketPrice bStar) (ρ i)`. -/
theorem isMarketEquilibriumSpending_share_eq_quasiCESShare_of_coinCost
    [Fintype ι] [Fintype κ] [Nonempty κ]
    {vCoin cCoin : κ → ℝ} (hv : ∀ k, 0 < vCoin k) (hc : ∀ k, 0 < cCoin k)
    {ρ K : ι → ℝ} {bStar : ι → κ → ℝ}
    (hME : IsMarketEquilibriumSpending (economyValuation vCoin (fun _ k ↦ cCoin k) ρ) ρ K bStar)
    {i : ι} (hρ0 : 0 < ρ i) (hρ1 : ρ i < 1) (hq_pos : 0 < totalSpent bStar i) (k : κ) :
    bStar i k / totalSpent bStar i =
      quasiCESShare (fun j ↦ vCoin j / cCoin j) (marketPrice bStar) (ρ i) k := by
  rcases isMarketEquilibriumSpending_iff.mp hME with ⟨hbStar_mem, hp_pos, hopt⟩
  have hi_mem : bStar i ∈ buyerBudgetSet (K i) := by
    rw [shmyrevDomain_def] at hbStar_mem; exact hbStar_mem i
  let vEff : κ → ℝ := fun j ↦ vCoin j / cCoin j
  have hvEff_pos : ∀ j, 0 < vEff j := fun j ↦ div_pos (hv j) (hc j)
  let rate : κ → ℝ := fun j ↦ 1 * profitabilityRatio vEff (marketPrice bStar) j
  have hpayoff_eq : ∀ x : κ → ℝ, (∀ j, 0 ≤ x j) →
      fisherBuyerPayoff (economyValuation vCoin (fun _ j ↦ cCoin j) ρ) ρ
        (marketPrice bStar) i x = quasiCESPayoff rate (ρ i) x := fun x hx_nn ↦ by
    rw [fisherBuyerPayoff_def, quasiCESPayoff_def]; congr 1; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [economyValuation_def, ← Real.mul_rpow (div_pos (hv j) (hc j)).le
      (div_nonneg (hx_nn j) (hp_pos j).le)]
    congr 1; dsimp [rate, vEff]; rw [profitabilityRatio_def]; ring
  have hmax_qces : IsMaxOn (quasiCESPayoff rate (ρ i)) (buyerBudgetSet (K i)) (bStar i) := by
    intro x hx_mem; change quasiCESPayoff rate (ρ i) x ≤ quasiCESPayoff rate (ρ i) (bStar i)
    rw [← hpayoff_eq x (mem_buyerBudgetSet_iff.mp hx_mem).1,
      ← hpayoff_eq (bStar i) (mem_buyerBudgetSet_iff.mp hi_mem).1]; exact hopt i x hx_mem
  rw [totalSpent_def] at hq_pos ⊢
  exact quasiCESPayoff_isMaxOn_buyerBudgetSet_share_eq hvEff_pos hp_pos zero_lt_one
    (fun _ ↦ rfl) hρ0 hρ1 hi_mem hmax_qces hq_pos k

/-- **Equilibrium Spending Share Law (Uniform Miner Unit Cost)**: For uniform miner unit cost
$c > 0$, any market equilibrium spending $b^*$ of `economyValuation vCoin (fun _ _ ↦ c) ρ` with
$0 < \rho_i < 1$ and $0 < \sum_j b_{ij}^*$ satisfies
$b_{ik}^* / \sum_j b_{ij}^* = \mathrm{quasiCESShare}(v, p, \rho_i)_k$. -/
theorem isMarketEquilibriumSpending_share_eq_quasiCESShare
    [Fintype ι] [Fintype κ] [Nonempty κ]
    {vCoin : κ → ℝ} (hv : ∀ k, 0 < vCoin k) {c : ℝ} (hc : 0 < c) {ρ K : ι → ℝ} {bStar : ι → κ → ℝ}
    (hME : IsMarketEquilibriumSpending (economyValuation vCoin (fun _ _ ↦ c) ρ) ρ K bStar)
    {i : ι} (hρ0 : 0 < ρ i) (hρ1 : ρ i < 1) (hq_pos : 0 < totalSpent bStar i) (k : κ) :
    bStar i k / totalSpent bStar i = quasiCESShare vCoin (marketPrice bStar) (ρ i) k := by
  have hp_pos := (isMarketEquilibriumSpending_iff.mp hME).2.1
  rw [isMarketEquilibriumSpending_share_eq_quasiCESShare_of_coinCost hv (fun _ ↦ hc) hME
    hρ0 hρ1 hq_pos k]
  have hscale : (1 / c) ^ (ρ i / (1 - ρ i)) ≠ 0 :=
    (Real.rpow_pos_of_pos (one_div_pos.mpr hc) _).ne'
  have hterm : ∀ j,
      (profitabilityRatio (fun m ↦ vCoin m / c) (marketPrice bStar) j) ^ (ρ i / (1 - ρ i)) =
        (1 / c) ^ (ρ i / (1 - ρ i)) *
          (profitabilityRatio vCoin (marketPrice bStar) j) ^ (ρ i / (1 - ρ i)) := fun j ↦ by
    have hpr : profitabilityRatio (fun m ↦ vCoin m / c) (marketPrice bStar) j =
        (1 / c) * profitabilityRatio vCoin (marketPrice bStar) j := by
      rw [profitabilityRatio_def, profitabilityRatio_def]; ring
    rw [hpr, Real.mul_rpow (one_div_nonneg.mpr hc.le) (profitabilityRatio_pos hv hp_pos j).le]
  rw [quasiCESShare_def, quasiCESShare_def, Finset.sum_congr rfl fun j _ ↦ hterm j,
    ← Finset.mul_sum, hterm k, mul_div_mul_left _ _ hscale]

/-- **Equilibrium PPR Share Law at $\rho_i = 1/2$**: For uniform miner unit cost $c > 0$ and
$\rho_i = 1/2$, positive equilibrium spending shares coincide with the proportional profitability
ratios $\mathrm{PPR}_k(v, p)$. -/
theorem isMarketEquilibriumSpending_half_share_eq_propProfitabilityRatio
    [Fintype ι] [Fintype κ] [Nonempty κ]
    {vCoin : κ → ℝ} (hv : ∀ k, 0 < vCoin k) {c : ℝ} (hc : 0 < c) {ρ K : ι → ℝ} {bStar : ι → κ → ℝ}
    (hME : IsMarketEquilibriumSpending (economyValuation vCoin (fun _ _ ↦ c) ρ) ρ K bStar)
    {i : ι} (hρi : ρ i = 1 / 2) (hq_pos : 0 < totalSpent bStar i) (k : κ) :
    bStar i k / totalSpent bStar i = propProfitabilityRatio vCoin (marketPrice bStar) k := by
  rw [isMarketEquilibriumSpending_share_eq_quasiCESShare hv hc hME
    (by linarith : 0 < ρ i) (by linarith : ρ i < 1) hq_pos k, hρi, quasiCESShare_half]

end Papers.arxiv_2106_12332
