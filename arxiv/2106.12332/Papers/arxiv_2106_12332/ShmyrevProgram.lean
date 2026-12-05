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

public import Papers.arxiv_2106_12332.FisherMarket

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Shmyrev Convex Program Geometry, Compactness, and Analytic Helpers

Convexity, nonemptiness, compactness, and global minimum attainment for the Shmyrev convex program
`SH-QCES` on `shmyrevDomain K`, together with reusable log-entropy perturbation identities and
weighted CES power-mean inequalities under standard Lean axioms (`arXiv:2106.12332v1`, *From
Griefing to Stability in Blockchain Mining Economies*).

## Main declarations

- `Papers.arxiv_2106_12332.convex_buyerBudgetSet`,
  `Papers.arxiv_2106_12332.convex_shmyrevDomain`,
  `Papers.arxiv_2106_12332.nonempty_buyerBudgetSet`,
  `Papers.arxiv_2106_12332.nonempty_shmyrevDomain`,
  `Papers.arxiv_2106_12332.nonempty_shmyrevInterior`,
  `Papers.arxiv_2106_12332.isCompact_buyerBudgetSet`,
  `Papers.arxiv_2106_12332.isCompact_shmyrevDomain`,
  `Papers.arxiv_2106_12332.exists_isMinOn_shmyrevObj`
- `Papers.arxiv_2106_12332.mul_log_sub_ge`,
  `Papers.arxiv_2106_12332.mul_log_sub_bounds`,
  `Papers.arxiv_2106_12332.mul_log_sub_self_le`,
  `Papers.arxiv_2106_12332.nonneg_of_pos_bound`,
  `Papers.arxiv_2106_12332.shmyrevObj_update_sub`,
  `Papers.arxiv_2106_12332.shmyrevObj_single_zero_add`,
  `Papers.arxiv_2106_12332.transfer_buyerBudgetSet`,
  `Papers.arxiv_2106_12332.shmyrevObj_transfer_sub`,
  `Papers.arxiv_2106_12332.ces_weighted_rpow_le`,
  `Papers.arxiv_2106_12332.ces_weighted_rpow_eq_iff`

## Source correspondence

- `Griefing_arxiv.tex`, `arXiv:2106.12332v1`:
  - `\label{eq:shmyrev-quasiCES}` (lines 634–645): `convex_buyerBudgetSet`,
    `convex_shmyrevDomain`, `nonempty_buyerBudgetSet`, `nonempty_shmyrevDomain`,
    `nonempty_shmyrevInterior`, `isCompact_buyerBudgetSet`, `isCompact_shmyrevDomain`,
    `exists_isMinOn_shmyrevObj`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Topology

namespace Papers.arxiv_2106_12332

variable {ι κ : Type*}

private lemma cont_sum {X β : Type*} [TopologicalSpace X] {s : Finset β}
    {f : β → X → ℝ} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x ↦ ∑ b ∈ s, f b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-! ### 1. Convexity, Compactness, and Minimum Attainment for `SH-QCES` -/

/-- The single-buyer budget simplex `buyerBudgetSet Ki` is convex. -/
theorem convex_buyerBudgetSet [Fintype κ] (Ki : ℝ) :
    Convex ℝ (buyerBudgetSet (κ := κ) Ki) := by
  intro x hx y hy a b ha hb hab
  rw [mem_buyerBudgetSet_iff] at hx hy ⊢
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)), ?_⟩
  calc
    ∑ j, (a * x j + b * y j) = a * (∑ j, x j) + b * ∑ j, y j := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * Ki + b * Ki :=
      add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = Ki := by linear_combination Ki * hab

/-- The Shmyrev feasible spending domain `shmyrevDomain K` is convex. -/
theorem convex_shmyrevDomain [Fintype κ] (K : ι → ℝ) :
    Convex ℝ (shmyrevDomain (κ := κ) K) := by
  intro x hx y hy a b ha hb hab
  rw [shmyrevDomain_def] at hx hy ⊢
  exact fun i ↦ convex_buyerBudgetSet (K i) (hx i) (hy i) ha hb hab

/-- For $K_i \ge 0$, `buyerBudgetSet Ki` is nonempty (containing $0$). -/
theorem nonempty_buyerBudgetSet [Fintype κ] {Ki : ℝ} (hKi : 0 ≤ Ki) :
    (buyerBudgetSet (κ := κ) Ki).Nonempty :=
  ⟨0, by simp [mem_buyerBudgetSet_iff, hKi]⟩

/-- When every buyer budget is nonnegative, `shmyrevDomain K` is nonempty. -/
theorem nonempty_shmyrevDomain [Fintype κ] {K : ι → ℝ} (hK : ∀ i, 0 ≤ K i) :
    (shmyrevDomain (κ := κ) K).Nonempty :=
  ⟨0, by simp [mem_shmyrevDomain_iff, totalSpent_def, hK]⟩

/-- When every buyer budget is strictly positive, the positive-spending interior
`shmyrevInterior K` is nonempty. -/
theorem nonempty_shmyrevInterior [Fintype κ] {K : ι → ℝ} (hK : ∀ i, 0 < K i) :
    (shmyrevInterior (κ := κ) K).Nonempty := by
  refine ⟨fun i _ ↦ K i / ((Fintype.card κ : ℝ) + 1), ?_⟩
  rw [mem_shmyrevInterior_iff, mem_shmyrevDomain_iff]
  have hden : (0 : ℝ) < (Fintype.card κ : ℝ) + 1 := by positivity
  refine ⟨fun i ↦ ⟨fun _ ↦ (div_pos (hK i) hden).le, ?_⟩, fun i _ ↦ div_pos (hK i) hden⟩
  rw [totalSpent_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc,
    div_le_iff₀ hden]
  nlinarith [hK i]

private lemma isClosed_buyerBudgetSet [Fintype κ] (Ki : ℝ) :
    IsClosed (buyerBudgetSet (κ := κ) Ki) := by
  have heq : buyerBudgetSet (κ := κ) Ki =
      (⋂ j : κ, {bi : κ → ℝ | 0 ≤ bi j}) ∩ {bi : κ → ℝ | (∑ j, bi j) ≤ Ki} := by
    ext bi
    simp [mem_buyerBudgetSet_iff]
  rw [heq]
  exact IsClosed.inter
    (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j))
    (isClosed_le (cont_sum fun j _ ↦ continuous_apply j) continuous_const)

/-- The single-buyer budget simplex `buyerBudgetSet Ki` is compact. -/
theorem isCompact_buyerBudgetSet [Fintype κ] (Ki : ℝ) :
    IsCompact (buyerBudgetSet (κ := κ) Ki) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : κ ↦ isCompact_Icc (a := (0 : ℝ)) (b := Ki))
    (isClosed_buyerBudgetSet Ki) fun bi hbi j _ ↦ ?_
  rw [mem_buyerBudgetSet_iff] at hbi
  exact ⟨hbi.1 j, (Finset.single_le_sum (fun k _ ↦ hbi.1 k) (Finset.mem_univ j)).trans hbi.2⟩

/-- The Shmyrev feasible spending domain `shmyrevDomain K` is compact. -/
theorem isCompact_shmyrevDomain [Fintype κ] (K : ι → ℝ) :
    IsCompact (shmyrevDomain (κ := κ) K) := by
  have heq : shmyrevDomain (κ := κ) K = Set.pi Set.univ fun i ↦ buyerBudgetSet (K i) := by
    ext b
    simp [shmyrevDomain_def]
  rw [heq]
  exact isCompact_univ_pi fun i ↦ isCompact_buyerBudgetSet (K i)

/-- Existence of a global minimizer of `shmyrevObj` on `shmyrevDomain K` whenever all buyer
budgets are nonnegative. -/
theorem exists_isMinOn_shmyrevObj [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (ρ : ι → ℝ) {K : ι → ℝ} (hK : ∀ i, 0 ≤ K i) :
    ∃ bStar ∈ shmyrevDomain K, IsMinOn (shmyrevObj v ρ K) (shmyrevDomain K) bStar :=
  (isCompact_shmyrevDomain K).exists_isMinOn (nonempty_shmyrevDomain hK)
    (continuous_shmyrevObj v ρ K).continuousOn

/-! ### 2. Analytic Helpers, Perturbation Identities, and CES Inequalities -/

/-- Tangent lower bound $(y - x)(\ln x + 1) \le y \ln y - x \ln x$ for $x, y > 0$. -/
theorem mul_log_sub_ge {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y - x) * (Real.log x + 1) ≤ y * Real.log y - x * Real.log x := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at hlog
  have hmul : 0 ≤ y * (x / y - 1 - (Real.log x - Real.log y)) :=
    mul_nonneg hy.le (by linarith)
  have hyx : y * (x / y) = x := mul_div_cancel₀ x hy.ne'
  linarith

/-- Two-sided tangent bounds for $y \ln y - x \ln x$ when $x, y > 0$. -/
theorem mul_log_sub_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y - x) * (Real.log x + 1) ≤ y * Real.log y - x * Real.log x ∧
      y * Real.log y - x * Real.log x ≤ (y - x) * (Real.log y + 1) :=
  ⟨mul_log_sub_ge hx hy, by linarith [mul_log_sub_ge hy hx]⟩

/-- Monotonicity bound $(x - t)\ln(x - t) - x\ln x \le -t\ln x$ for $0 < t < x$. -/
theorem mul_log_sub_self_le {x t : ℝ} (ht_pos : 0 < t) (htx : t < x) :
    (x - t) * Real.log (x - t) - x * Real.log x ≤ -t * Real.log x := by
  have hxt : 0 < x - t := sub_pos.mpr htx
  have hlog : Real.log (x - t) ≤ Real.log x := Real.log_le_log hxt (by linarith)
  have hmul : (x - t) * (Real.log (x - t) - Real.log x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hxt.le (sub_nonpos.mpr hlog)
  linarith

/-- Right-limit nonnegativity at $0$ for a function continuous at $0$ and nonnegative on
$(0, \delta)$. -/
theorem nonneg_of_pos_bound {g : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hg : ContinuousAt g 0) (hpos : ∀ t, 0 < t → t < δ → 0 ≤ g t) : 0 ≤ g 0 := by
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ g t := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [gt_mem_nhds hδ] with t ht ht0
    exact hpos t ht0 ht
  exact ge_of_tendsto (hg.tendsto.mono_left nhdsWithin_le_nhds) hev

/-- Updating a single buyer's spending vector within `buyerBudgetSet (K i)` preserves membership in
`shmyrevDomain K`. -/
theorem update_mem_shmyrevDomain [Fintype κ] [DecidableEq ι] {K : ι → ℝ}
    {b : ι → κ → ℝ} (hb : b ∈ shmyrevDomain K) (i : ι) {bi' : κ → ℝ}
    (hbi' : bi' ∈ buyerBudgetSet (K i)) : Function.update b i bi' ∈ shmyrevDomain K := by
  rw [shmyrevDomain_def] at hb ⊢
  intro i'
  rcases eq_or_ne i' i with h | h
  · subst h; simpa using hbi'
  · simpa [Function.update_of_ne h] using hb i'

/-- Sum of a single-coordinate `Function.update` on a finite type. -/
theorem sum_single_update [Fintype κ] [DecidableEq κ] (f : κ → ℝ) (j₀ : κ) (y : ℝ) :
    ∑ j, Function.update f j₀ y j = (∑ j, f j) + (y - f j₀) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase (a := j₀) _ f (Finset.mem_univ j₀), Function.update_self]
  have hrest : ∑ j ∈ Finset.univ.erase j₀, Function.update f j₀ y j =
      ∑ j ∈ Finset.univ.erase j₀, f j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) y f
  linarith

/-- Aggregate market price under a single-buyer spending update. -/
theorem marketPrice_update [Fintype ι] [DecidableEq ι]
    (b : ι → κ → ℝ) (i : ι) (bi' : κ → ℝ) (j : κ) :
    marketPrice (Function.update b i bi') j = marketPrice b j + (bi' j - b i j) := by
  rw [marketPrice_def, marketPrice_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (a := i) _ _ (Finset.mem_univ i), Function.update_self]
  have hrest : (∑ i' ∈ Finset.univ.erase i, Function.update b i bi' i' j) =
      ∑ i' ∈ Finset.univ.erase i, b i' j :=
    Finset.sum_congr rfl fun i' hi' ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi')]
  linarith

/-- Exact change in `shmyrevObj` when replacing buyer $i$'s spending row $b_i$ by $b'_i$. -/
theorem shmyrevObj_update_sub [Fintype ι] [Fintype κ] [DecidableEq ι]
    (v : ι → κ → ℝ) (ρ K : ι → ℝ) (b : ι → κ → ℝ) (i : ι) (bi' : κ → ℝ) :
    shmyrevObj v ρ K (Function.update b i bi') - shmyrevObj v ρ K b =
      (∑ j, (-(1 / ρ i) * (bi' j - b i j) * Real.log (v i j) +
          ((1 - ρ i) / ρ i) * (bi' j * Real.log (bi' j) - b i j * Real.log (b i j)))) +
        (∑ j, ((marketPrice b j + (bi' j - b i j)) *
            Real.log (marketPrice b j + (bi' j - b i j)) -
          marketPrice b j * Real.log (marketPrice b j))) +
        (-((∑ j, bi' j) - totalSpent b i) +
          ((ρ i - 1) / ρ i) *
            ((∑ j, bi' j) * Real.log (∑ j, bi' j) -
              totalSpent b i * Real.log (totalSpent b i))) := by
  set b' := Function.update b i bi'
  rw [shmyrevObj_def, shmyrevObj_def]
  have h1 :
      (∑ i', ∑ j, (-(1 / ρ i') * b' i' j * Real.log (v i' j) +
          ((1 - ρ i') / ρ i') * (b' i' j * Real.log (b' i' j)))) -
        (∑ i', ∑ j, (-(1 / ρ i') * b i' j * Real.log (v i' j) +
          ((1 - ρ i') / ρ i') * (b i' j * Real.log (b i' j)))) =
        ∑ j, (-(1 / ρ i) * (bi' j - b i j) * Real.log (v i j) +
          ((1 - ρ i) / ρ i) * (bi' j * Real.log (bi' j) - b i j * Real.log (b i j))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      Finset.sum_eq_zero (s := Finset.univ.erase i) fun i' hi' ↦ by
        simp [b', Function.update_of_ne (Finset.ne_of_mem_erase hi')],
      add_zero, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [b', Function.update_self]; ring
  have h2 :
      (∑ j, marketPrice b' j * Real.log (marketPrice b' j)) -
        (∑ j, marketPrice b j * Real.log (marketPrice b j)) =
        ∑ j, ((marketPrice b j + (bi' j - b i j)) *
            Real.log (marketPrice b j + (bi' j - b i j)) -
          marketPrice b j * Real.log (marketPrice b j)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [marketPrice_update]
  have h3 :
      (∑ i', (unspentBudget K b' i' +
          ((ρ i' - 1) / ρ i') * (totalSpent b' i' * Real.log (totalSpent b' i')))) -
        (∑ i', (unspentBudget K b i' +
          ((ρ i' - 1) / ρ i') * (totalSpent b i' * Real.log (totalSpent b i')))) =
        -((∑ j, bi' j) - totalSpent b i) +
          ((ρ i - 1) / ρ i) *
            ((∑ j, bi' j) * Real.log (∑ j, bi' j) -
              totalSpent b i * Real.log (totalSpent b i)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      Finset.sum_eq_zero fun i' hi' ↦ by
        simp [b', unspentBudget_def, totalSpent_def,
          Function.update_of_ne (Finset.ne_of_mem_erase hi')], add_zero]
    have htot : totalSpent b' i = ∑ j, bi' j := by simp [b', totalSpent_def]
    rw [unspentBudget_def, unspentBudget_def, htot]; ring
  linarith

/-- Perturbing a zero-price coin $j_0$ by $+t$ for buyer $i$ preserves feasibility and yields an
exact `shmyrevObj` increment. -/
theorem shmyrevObj_single_zero_add [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (v : ι → κ → ℝ) (ρ K : ι → ℝ) {b : ι → κ → ℝ} (hb : b ∈ shmyrevDomain K)
    (i : ι) (j₀ : κ) (hb_j₀ : b i j₀ = 0) (hp_j₀ : marketPrice b j₀ = 0)
    {t : ℝ} (ht_nn : 0 ≤ t) (ht_le : totalSpent b i + t ≤ K i) :
    let bi' := Function.update (b i) j₀ t
    Function.update b i bi' ∈ shmyrevDomain K ∧
      shmyrevObj v ρ K (Function.update b i bi') - shmyrevObj v ρ K b =
        -(1 / ρ i) * t * Real.log (v i j₀) + ((1 - ρ i) / ρ i) * (t * Real.log t) +
          t * Real.log t - t +
          ((ρ i - 1) / ρ i) *
            ((totalSpent b i + t) * Real.log (totalSpent b i + t) -
              totalSpent b i * Real.log (totalSpent b i)) := by
  intro bi'
  have hi_mem := (mem_shmyrevDomain_iff.mp hb) i
  have hsum : ∑ j, bi' j = totalSpent b i + t := by
    dsimp [bi']; rw [sum_single_update, hb_j₀, sub_zero, ← totalSpent_def]
  have hbi'_mem : bi' ∈ buyerBudgetSet (K i) := by
    rw [mem_buyerBudgetSet_iff, hsum]
    refine ⟨fun j ↦ ?_, ht_le⟩
    rcases eq_or_ne j j₀ with h | h
    · subst h; simp [bi', ht_nn]
    · simp [bi', Function.update_of_ne h, hi_mem.1 j]
  refine ⟨update_mem_shmyrevDomain hb i hbi'_mem, ?_⟩
  rw [shmyrevObj_update_sub, hsum]
  have hs1 :
      (∑ j, (-(1 / ρ i) * (bi' j - b i j) * Real.log (v i j) +
          ((1 - ρ i) / ρ i) * (bi' j * Real.log (bi' j) - b i j * Real.log (b i j)))) =
        -(1 / ρ i) * t * Real.log (v i j₀) + ((1 - ρ i) / ρ i) * (t * Real.log t) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      Finset.sum_eq_zero fun j hj ↦ by
        simp [bi', Function.update_of_ne (Finset.ne_of_mem_erase hj)], add_zero]
    simp [bi', hb_j₀]
  have hs2 :
      (∑ j, ((marketPrice b j + (bi' j - b i j)) *
            Real.log (marketPrice b j + (bi' j - b i j)) -
          marketPrice b j * Real.log (marketPrice b j))) = t * Real.log t := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      Finset.sum_eq_zero fun j hj ↦ by
        simp [bi', Function.update_of_ne (Finset.ne_of_mem_erase hj)], add_zero]
    simp [bi', hb_j₀, hp_j₀]
  rw [hs1, hs2]; ring

/-- Sum of a function supported on at most two distinct indices $j_0 \ne k_0$. -/
theorem sum_two_updates [Fintype κ] {f : κ → ℝ} {j₀ k₀ : κ}
    (hjk : j₀ ≠ k₀) (hf_rest : ∀ m, m ≠ j₀ → m ≠ k₀ → f m = 0) :
    ∑ m, f m = f j₀ + f k₀ := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k₀⟩)]
  have hrest : ∑ m ∈ (Finset.univ.erase j₀).erase k₀, f m = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rcases Finset.mem_erase.mp hm with ⟨hmk, hmj⟩
    exact hf_rest m (Finset.ne_of_mem_erase hmj) hmk
  rw [hrest, add_zero]

/-- Shifting budget $t \in [0, b_{ik_0}]$ from coin $k_0$ to coin $j_0$ preserves
`buyerBudgetSet Ki`, keeps total spending invariant, and changes linear payoffs by
$t(c_{j_0} - c_{k_0})$. -/
theorem transfer_buyerBudgetSet [Fintype κ] [DecidableEq κ] {Ki : ℝ}
    {bi : κ → ℝ} (hbi : bi ∈ buyerBudgetSet Ki) {j₀ k₀ : κ} (hjk : j₀ ≠ k₀)
    {t : ℝ} (ht0 : 0 ≤ t) (htk : t ≤ bi k₀) (c : κ → ℝ) :
    let bi' := Function.update (Function.update bi k₀ (bi k₀ - t)) j₀ (bi j₀ + t)
    bi' ∈ buyerBudgetSet Ki ∧ ∑ m, bi' m = ∑ m, bi m ∧
      (∑ m, c m * bi' m) - ∑ m, c m * bi m = t * (c j₀ - c k₀) := by
  intro bi'
  have hbi_nn := (mem_buyerBudgetSet_iff.mp hbi).1
  have hj₀ : bi' j₀ = bi j₀ + t := by simp [bi']
  have hk₀ : bi' k₀ = bi k₀ - t := by simp [bi', Function.update_of_ne hjk.symm]
  have hoth : ∀ m, m ≠ j₀ → m ≠ k₀ → bi' m = bi m := fun m h1 h2 ↦ by
    simp [bi', Function.update_of_ne h1, Function.update_of_ne h2]
  have hdiff0 : ∑ m, (bi' m - bi m) = 0 := by
    rw [sum_two_updates hjk (fun m h1 h2 ↦ by simp [hoth m h1 h2]), hj₀, hk₀]; ring
  have hsum : ∑ m, bi' m = ∑ m, bi m := by
    rw [Finset.sum_sub_distrib] at hdiff0; linarith
  refine ⟨?_, hsum, ?_⟩
  · rw [mem_buyerBudgetSet_iff, hsum]
    refine ⟨fun m ↦ ?_, (mem_buyerBudgetSet_iff.mp hbi).2⟩
    rcases eq_or_ne m j₀ with h1 | h1
    · subst h1; linarith [hj₀, hbi_nn m]
    · rcases eq_or_ne m k₀ with h2 | h2
      · subst h2; linarith [hk₀]
      · rw [hoth m h1 h2]; exact hbi_nn m
  · rw [← Finset.sum_sub_distrib,
      sum_two_updates hjk (fun m h1 h2 ↦ by simp [hoth m h1 h2]), hj₀, hk₀]
    ring

/-- Exact `shmyrevObj` increment under a bilateral spending transfer of $t \in (0, b_{ik_0})$ from
coin $k_0$ to an unused coin $j_0$ ($b_{ij_0} = 0$). -/
theorem shmyrevObj_transfer_sub [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (v : ι → κ → ℝ) (ρ K : ι → ℝ) {b : ι → κ → ℝ} (hb : b ∈ shmyrevDomain K)
    (i : ι) {j₀ k₀ : κ} (hjk : j₀ ≠ k₀) (hb_j₀ : b i j₀ = 0) {t : ℝ}
    (ht_pos : 0 < t) (ht_lt : t < b i k₀) :
    let bi' := Function.update (Function.update (b i) k₀ (b i k₀ - t)) j₀ (b i j₀ + t)
    Function.update b i bi' ∈ shmyrevDomain K ∧
      shmyrevObj v ρ K (Function.update b i bi') - shmyrevObj v ρ K b =
        (-(1 / ρ i) * t * Real.log (v i j₀) + ((1 - ρ i) / ρ i) * (t * Real.log t)) +
          ((1 / ρ i) * t * Real.log (v i k₀) +
            ((1 - ρ i) / ρ i) *
              ((b i k₀ - t) * Real.log (b i k₀ - t) - b i k₀ * Real.log (b i k₀))) +
          ((marketPrice b j₀ + t) * Real.log (marketPrice b j₀ + t) -
            marketPrice b j₀ * Real.log (marketPrice b j₀)) +
          ((marketPrice b k₀ - t) * Real.log (marketPrice b k₀ - t) -
            marketPrice b k₀ * Real.log (marketPrice b k₀)) := by
  intro bi'
  have hi_mem : b i ∈ buyerBudgetSet (K i) := by rw [shmyrevDomain_def] at hb; exact hb i
  obtain ⟨hbi'_mem, hsum_eq, _⟩ := transfer_buyerBudgetSet hi_mem hjk ht_pos.le ht_lt.le (fun _ ↦ 0)
  have hj₀ : bi' j₀ = t := by simp [bi', hb_j₀]
  have hk₀ : bi' k₀ = b i k₀ - t := by simp [bi', Function.update_of_ne hjk.symm]
  have hoth : ∀ m, m ≠ j₀ → m ≠ k₀ → bi' m = b i m := fun m h1 h2 ↦ by
    simp [bi', Function.update_of_ne h1, Function.update_of_ne h2]
  refine ⟨update_mem_shmyrevDomain hb i hbi'_mem, ?_⟩
  rw [shmyrevObj_update_sub, hsum_eq, ← totalSpent_def]
  have hs1 :
      (∑ j, (-(1 / ρ i) * (bi' j - b i j) * Real.log (v i j) +
          ((1 - ρ i) / ρ i) * (bi' j * Real.log (bi' j) - b i j * Real.log (b i j)))) =
        (-(1 / ρ i) * t * Real.log (v i j₀) + ((1 - ρ i) / ρ i) * (t * Real.log t)) +
          ((1 / ρ i) * t * Real.log (v i k₀) +
            ((1 - ρ i) / ρ i) *
              ((b i k₀ - t) * Real.log (b i k₀ - t) - b i k₀ * Real.log (b i k₀))) := by
    rw [sum_two_updates hjk (fun m h1 h2 ↦ by simp [hoth m h1 h2]), hj₀, hk₀, hb_j₀]
    ring
  have hs2 :
      (∑ j, ((marketPrice b j + (bi' j - b i j)) *
            Real.log (marketPrice b j + (bi' j - b i j)) -
          marketPrice b j * Real.log (marketPrice b j))) =
        ((marketPrice b j₀ + t) * Real.log (marketPrice b j₀ + t) -
          marketPrice b j₀ * Real.log (marketPrice b j₀)) +
        ((marketPrice b k₀ - t) * Real.log (marketPrice b k₀ - t) -
          marketPrice b k₀ * Real.log (marketPrice b k₀)) := by
    rw [sum_two_updates hjk (fun m h1 h2 ↦ by simp [hoth m h1 h2]), hj₀, hk₀, hb_j₀]
    have hsub_eq : marketPrice b k₀ + (b i k₀ - t - b i k₀) = marketPrice b k₀ - t := by ring
    rw [sub_zero, hsub_eq]
  rw [hs1, hs2]
  ring

/-- A nonnegative family with strictly positive finite sum admits a strictly positive coordinate. -/
theorem exists_pos_of_sum_pos [Fintype κ] {f : κ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hsum : 0 < ∑ k, f k) : ∃ k, 0 < f k := by
  by_contra! hall
  linarith [Finset.sum_eq_zero fun k (_ : k ∈ Finset.univ) ↦ le_antisymm (hall k) (hf k)]

/-- Weighted CES power-mean inequality
$(\sum_j w_j^{1 - \rho} b_j^\rho)^{1/\rho} \le (\sum_j w_j)^{(1 - \rho)/\rho} \sum_j b_j$ for
$0 < \rho < 1$, $w > 0$, and $b \ge 0$. -/
theorem ces_weighted_rpow_le [Fintype κ] {w b : κ → ℝ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hw : ∀ j, 0 < w j) (hb : ∀ j, 0 ≤ b j) :
    (∑ j, w j ^ (1 - ρ) * b j ^ ρ) ^ (1 / ρ) ≤
      (∑ j, w j) ^ ((1 - ρ) / ρ) * ∑ j, b j := by
  set W := ∑ j, w j
  set q := ∑ j, b j
  rcases (Finset.univ : Finset κ).eq_empty_or_nonempty with hempty | hne
  · simp [W, q, hempty, Real.zero_rpow (inv_ne_zero hρ0.ne')]
  have hW_pos : 0 < W := Finset.sum_pos (fun j _ ↦ hw j) hne
  have hq_nonneg : 0 ≤ q := Finset.sum_nonneg fun j _ ↦ hb j
  rcases eq_or_lt_of_le hq_nonneg with hq0 | hq_pos
  · have hb0 : ∀ j, b j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hb k).mp hq0.symm j (Finset.mem_univ j)
    simp [hb0, ← hq0, Real.zero_rpow hρ0.ne', Real.zero_rpow (inv_ne_zero hρ0.ne')]
  · have hsum_le : ∑ j, (w j / W) ^ (1 - ρ) * (b j / q) ^ ρ ≤ 1 := by
      calc
        ∑ j, (w j / W) ^ (1 - ρ) * (b j / q) ^ ρ ≤
            ∑ j, ((1 - ρ) * (w j / W) + ρ * (b j / q)) :=
          Finset.sum_le_sum fun j _ ↦ Real.geom_mean_le_arith_mean2_weighted (by linarith) hρ0.le
            (div_nonneg (hw j).le hW_pos.le) (div_nonneg (hb j) hq_pos.le) (by ring)
        _ = (1 - ρ) * ((∑ j, w j) / W) + ρ * ((∑ j, b j) / q) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.sum_div, ← Finset.sum_div]
        _ = 1 := by rw [div_self hW_pos.ne', div_self hq_pos.ne']; ring
    have hinner : ∑ j, w j ^ (1 - ρ) * b j ^ ρ ≤ W ^ (1 - ρ) * q ^ ρ := by
      have heq : ∑ j, w j ^ (1 - ρ) * b j ^ ρ =
          W ^ (1 - ρ) * q ^ ρ * ∑ j, (w j / W) ^ (1 - ρ) * (b j / q) ^ ρ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.div_rpow (hw j).le hW_pos.le, Real.div_rpow (hb j) hq_pos.le]
        have h1 : W ^ (1 - ρ) ≠ 0 := (Real.rpow_pos_of_pos hW_pos _).ne'
        have h2 : q ^ ρ ≠ 0 := (Real.rpow_pos_of_pos hq_pos _).ne'
        field_simp [h1, h2]
      rw [heq]
      exact (mul_le_mul_of_nonneg_left hsum_le
        (mul_nonneg (Real.rpow_nonneg hW_pos.le _) (Real.rpow_nonneg hq_pos.le _))).trans_eq
        (mul_one _)
    have hnn : 0 ≤ ∑ j, w j ^ (1 - ρ) * b j ^ ρ := Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Real.rpow_nonneg (hw j).le _) (Real.rpow_nonneg (hb j) _)
    refine (Real.rpow_le_rpow hnn hinner (one_div_pos.mpr hρ0).le).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hW_pos.le _) (Real.rpow_nonneg hq_pos.le _),
      ← Real.rpow_mul hW_pos.le, ← Real.rpow_mul hq_pos.le,
      mul_one_div, mul_one_div_cancel hρ0.ne', Real.rpow_one]

/-- Equality characterization in the weighted CES power-mean inequality: equality holds if and
only if normalized shares match $b_j / \sum_k b_k = w_j / \sum_k w_k$. -/
theorem ces_weighted_rpow_eq_iff [Fintype κ] [Nonempty κ] {w b : κ → ℝ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hw : ∀ j, 0 < w j) (hb : ∀ j, 0 ≤ b j)
    (hq_pos : 0 < ∑ j, b j) :
    (∑ j, w j ^ (1 - ρ) * b j ^ ρ) ^ (1 / ρ) =
        (∑ j, w j) ^ ((1 - ρ) / ρ) * ∑ j, b j ↔
      ∀ j, b j / (∑ k, b k) = w j / ∑ k, w k := by
  set W := ∑ k, w k
  set q := ∑ k, b k
  have hW_pos : 0 < W := Finset.sum_pos (fun k _ ↦ hw k) Finset.univ_nonempty
  have hScale_pos : 0 < W ^ (1 - ρ) * q ^ ρ :=
    mul_pos (Real.rpow_pos_of_pos hW_pos _) (Real.rpow_pos_of_pos hq_pos _)
  have hsum_fac : ∑ j, w j ^ (1 - ρ) * b j ^ ρ =
      W ^ (1 - ρ) * q ^ ρ * ∑ j, (w j / W) ^ (1 - ρ) * (b j / q) ^ ρ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.div_rpow (hw j).le hW_pos.le, Real.div_rpow (hb j) hq_pos.le]
    have h1 : W ^ (1 - ρ) ≠ 0 := (Real.rpow_pos_of_pos hW_pos _).ne'
    have h2 : q ^ ρ ≠ 0 := (Real.rpow_pos_of_pos hq_pos _).ne'
    field_simp [h1, h2]
  have hrhs_pow : (W ^ (1 - ρ) * q ^ ρ) ^ (1 / ρ) = W ^ ((1 - ρ) / ρ) * q := by
    rw [Real.mul_rpow (Real.rpow_nonneg hW_pos.le _) (Real.rpow_nonneg hq_pos.le _),
      ← Real.rpow_mul hW_pos.le, ← Real.rpow_mul hq_pos.le,
      mul_one_div, mul_one_div_cancel hρ0.ne', Real.rpow_one]
  have hlhs_nn : 0 ≤ ∑ j, w j ^ (1 - ρ) * b j ^ ρ := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (Real.rpow_nonneg (hw j).le _) (Real.rpow_nonneg (hb j) _)
  have hsum_arith : ∑ j, ((1 - ρ) * (w j / W) + ρ * (b j / q)) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_div, ← Finset.sum_div, div_self hW_pos.ne', div_self hq_pos.ne']; ring
  constructor
  · intro heq
    rw [← hrhs_pow, Real.rpow_left_inj hlhs_nn hScale_pos.le (one_div_ne_zero hρ0.ne')] at heq
    have hsum1 : ∑ j, (w j / W) ^ (1 - ρ) * (b j / q) ^ ρ = 1 :=
      mul_left_cancel₀ hScale_pos.ne' (by rw [← hsum_fac, heq, mul_one])
    have hpt := (Finset.sum_eq_sum_iff_of_le fun j _ ↦ Real.geom_mean_le_arith_mean2_weighted
      (by linarith) hρ0.le (div_nonneg (hw j).le hW_pos.le) (div_nonneg (hb j) hq_pos.le)
      (by ring)).mp (hsum1.trans hsum_arith.symm)
    exact fun j ↦ ((Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos (by linarith) hρ0
      (div_nonneg (hw j).le hW_pos.le) (div_nonneg (hb j) hq_pos.le) (by ring)).mp
      (hpt j (Finset.mem_univ j))).symm
  · intro hshare
    rw [← hrhs_pow, Real.rpow_left_inj hlhs_nn hScale_pos.le (one_div_ne_zero hρ0.ne'), hsum_fac]
    have h1 : ∑ j, (w j / W) ^ (1 - ρ) * (b j / q) ^ ρ = ∑ j, (w j / W) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [hshare j, ← Real.rpow_add (div_pos (hw j) hW_pos), (by ring : 1 - ρ + ρ = 1),
          Real.rpow_one]
    rw [h1, ← Finset.sum_div, div_self hW_pos.ne', mul_one]

end Papers.arxiv_2106_12332
