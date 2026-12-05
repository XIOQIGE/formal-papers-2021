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

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Coin Profitability Ratios and Quasi-CES Optimal Spending Share Laws

Closed-form optimal spending shares in terms of coin profitability ratios ($\mathrm{PFR}_k$,
$\mathrm{PPR}_k$) across substitution regimes $\rho \in (0, 1)$, $\rho = 1/2$, $\rho = 1$, and
the Cobb-Douglas / risk-averse limit $\rho \to 0^+$ under standard Lean axioms
(`arXiv:2106.12332v1`, *From Griefing to Stability in Blockchain Mining Economies*).

## Main declarations

- `Papers.arxiv_2106_12332.profitabilityRatio_pos`,
  `Papers.arxiv_2106_12332.propProfitabilityRatio_pos`,
  `Papers.arxiv_2106_12332.sum_propProfitabilityRatio`,
  `Papers.arxiv_2106_12332.dailyUnitHashCost_pos`
- `Papers.arxiv_2106_12332.quasiCESShare`,
  `Papers.arxiv_2106_12332.quasiCESShare_def`,
  `Papers.arxiv_2106_12332.quasiCESShare_pos`,
  `Papers.arxiv_2106_12332.sum_quasiCESShare`,
  `Papers.arxiv_2106_12332.quasiCESShare_half`,
  `Papers.arxiv_2106_12332.quasiCESShare_eq_ppr_rpow_div`
- `Papers.arxiv_2106_12332.quasiCESPayoff_max_on_slice_iff_share_eq`,
  `Papers.arxiv_2106_12332.quasiCESPayoff_isMaxOn_buyerBudgetSet_share_eq`,
  `Papers.arxiv_2106_12332.quasiCESPayoff_half_share_eq_propProfitabilityRatio`
- `Papers.arxiv_2106_12332.tendsto_quasiCESShare_nhdsGT_zero`,
  `Papers.arxiv_2106_12332.tendsto_powerMean_cobbDouglas`,
  `Papers.arxiv_2106_12332.quasiCESPayoff_one_optimal_concentrates_on_max_ppr`

## Source correspondence

- `Griefing_arxiv.tex`, `arXiv:2106.12332v1`:
  - `\label{eq:ces}` (Section 3.1): `tendsto_powerMean_cobbDouglas`.
  - `\label{def:ppr}`, `\label{fig:abstract}`
    (Definition 10, Section 4.2, lines 469–488): `profitabilityRatio_pos`,
    `propProfitabilityRatio_pos`, `sum_propProfitabilityRatio`, `dailyUnitHashCost_pos`,
    `quasiCESShare`, `quasiCESShare_half`, `quasiCESShare_eq_ppr_rpow_div`,
    `quasiCESPayoff_max_on_slice_iff_share_eq`,
    `quasiCESPayoff_isMaxOn_buyerBudgetSet_share_eq`,
    `quasiCESPayoff_half_share_eq_propProfitabilityRatio`,
    `tendsto_quasiCESShare_nhdsGT_zero`,
    `quasiCESPayoff_one_optimal_concentrates_on_max_ppr`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Topology

namespace Papers.arxiv_2106_12332

variable {κ : Type*}

private lemma contAt_sum {X β : Type*} [TopologicalSpace X] {s : Finset β} {x₀ : X}
    {f : β → X → ℝ} (hf : ∀ b ∈ s, ContinuousAt (f b) x₀) :
    ContinuousAt (fun x ↦ ∑ b ∈ s, f b x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Strict positivity of coin profitability ratios $\mathrm{PFR}_k = v_k / b_k$ under positive
network revenues and spendings. -/
theorem profitabilityRatio_pos {v b : κ → ℝ} (hv : ∀ k, 0 < v k) (hb : ∀ k, 0 < b k)
    (k : κ) : 0 < profitabilityRatio v b k := by
  rw [profitabilityRatio_def]; exact div_pos (hv k) (hb k)

/-- Strict positivity of proportional profitability ratios $\mathrm{PPR}_k$. -/
theorem propProfitabilityRatio_pos [Fintype κ] {v b : κ → ℝ}
    (hv : ∀ k, 0 < v k) (hb : ∀ k, 0 < b k) (k : κ) :
    0 < propProfitabilityRatio v b k := by
  have : Nonempty κ := ⟨k⟩
  rw [propProfitabilityRatio_def]
  exact div_pos (profitabilityRatio_pos hv hb k)
    (Finset.sum_pos (fun j _ ↦ profitabilityRatio_pos hv hb j) Finset.univ_nonempty)

/-- The proportional profitability ratios $\mathrm{PPR}_k$ form a probability simplex summing to
$1$ across coins. -/
theorem sum_propProfitabilityRatio [Fintype κ] [Nonempty κ] {v b : κ → ℝ}
    (hv : ∀ k, 0 < v k) (hb : ∀ k, 0 < b k) :
    ∑ k, propProfitabilityRatio v b k = 1 := by
  have hrew : ∑ k, propProfitabilityRatio v b k =
      (∑ k, profitabilityRatio v b k) / ∑ j, profitabilityRatio v b j := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ propProfitabilityRatio_def v b k
  rw [hrew]
  exact div_self (Finset.sum_pos (fun j _ ↦ profitabilityRatio_pos hv hb j)
    Finset.univ_nonempty).ne'

/-- Strict positivity of estimated daily unit hashrate cost `dailyUnitHashCost` under positive
hardware price, lifespan, and hashrate and nonnegative power draw and electricity cost. -/
theorem dailyUnitHashCost_pos {P Ls Hs W cKwh : ℝ}
    (hP : 0 < P) (hLs : 0 < Ls) (hHs : 0 < Hs) (hW : 0 ≤ W) (hc : 0 ≤ cKwh) :
    0 < dailyUnitHashCost P Ls Hs W cKwh := by
  rw [dailyUnitHashCost_def]
  positivity

/-- Theoretical quasi-CES optimal spending share
$\frac{\mathrm{PFR}_k^{\rho / (1 - \rho)}}{\sum_{j \in \kappa} \mathrm{PFR}_j^{\rho / (1 - \rho)}}$
induced by coin profitability ratios at substitution parameter $\rho$. -/
noncomputable def quasiCESShare [Fintype κ] (v b : κ → ℝ) (ρ : ℝ) (k : κ) : ℝ :=
  (profitabilityRatio v b k) ^ (ρ / (1 - ρ)) /
    ∑ j, (profitabilityRatio v b j) ^ (ρ / (1 - ρ))

theorem quasiCESShare_def [Fintype κ] (v b : κ → ℝ) (ρ : ℝ) (k : κ) :
    quasiCESShare v b ρ k =
      (profitabilityRatio v b k) ^ (ρ / (1 - ρ)) /
        ∑ j, (profitabilityRatio v b j) ^ (ρ / (1 - ρ)) := by rfl

theorem quasiCESShare_pos [Fintype κ] {v b : κ → ℝ}
    (hv : ∀ k, 0 < v k) (hb : ∀ k, 0 < b k) (ρ : ℝ) (k : κ) :
    0 < quasiCESShare v b ρ k := by
  have : Nonempty κ := ⟨k⟩
  rw [quasiCESShare_def]
  exact div_pos (Real.rpow_pos_of_pos (profitabilityRatio_pos hv hb k) _)
    (Finset.sum_pos (fun j _ ↦ Real.rpow_pos_of_pos (profitabilityRatio_pos hv hb j) _)
      Finset.univ_nonempty)

theorem sum_quasiCESShare [Fintype κ] [Nonempty κ] {v b : κ → ℝ}
    (hv : ∀ k, 0 < v k) (hb : ∀ k, 0 < b k) (ρ : ℝ) :
    ∑ k, quasiCESShare v b ρ k = 1 := by
  have hrew : ∑ k, quasiCESShare v b ρ k =
      (∑ k, (profitabilityRatio v b k) ^ (ρ / (1 - ρ))) /
        ∑ j, (profitabilityRatio v b j) ^ (ρ / (1 - ρ)) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ quasiCESShare_def v b ρ k
  rw [hrew]
  exact div_self (Finset.sum_pos (fun j _ ↦
    Real.rpow_pos_of_pos (profitabilityRatio_pos hv hb j) _) Finset.univ_nonempty).ne'

theorem quasiCESShare_half [Fintype κ] (v b : κ → ℝ) (k : κ) :
    quasiCESShare v b (1 / 2) k = propProfitabilityRatio v b k := by
  rw [quasiCESShare_def, propProfitabilityRatio_def]
  have hexp : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  rw [hexp, Real.rpow_one]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Real.rpow_one _

/-- Scale invariance of `quasiCESShare`: replacing $\mathrm{PFR}_k$ by normalized
$\mathrm{PPR}_k$ leaves the optimal spending share unchanged. -/
theorem quasiCESShare_eq_ppr_rpow_div [Fintype κ] [Nonempty κ]
    {v b : κ → ℝ} (hv : ∀ k, 0 < v k) (hb : ∀ k, 0 < b k) (ρ : ℝ) (k : κ) :
    quasiCESShare v b ρ k =
      (propProfitabilityRatio v b k) ^ (ρ / (1 - ρ)) /
        ∑ j, (propProfitabilityRatio v b j) ^ (ρ / (1 - ρ)) := by
  set S := ∑ j, profitabilityRatio v b j
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun j _ ↦ profitabilityRatio_pos hv hb j) Finset.univ_nonempty
  have hSpow_ne : S ^ (ρ / (1 - ρ)) ≠ 0 := (Real.rpow_pos_of_pos hS_pos _).ne'
  have hterm : ∀ j, (propProfitabilityRatio v b j) ^ (ρ / (1 - ρ)) =
      (profitabilityRatio v b j) ^ (ρ / (1 - ρ)) / S ^ (ρ / (1 - ρ)) := fun j ↦ by
    rw [propProfitabilityRatio_def, Real.div_rpow (profitabilityRatio_pos hv hb j).le hS_pos.le]
  rw [quasiCESShare_def, Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_div, hterm k,
    div_div_div_cancel_right₀ hSpow_ne]

/-- For $0 < \rho < 1$, return rates $r_k = \alpha \cdot \mathrm{PFR}_k$ ($\alpha > 0$), and fixed
positive total spending $q = \sum_k b_{ik} > 0$, a nonnegative allocation $b_i$ maximizes
`quasiCESPayoff rate ρ` among all nonnegative allocations of total spending $q$ if and only if its
spending shares satisfy
$b_{ik} / q = \mathrm{PFR}_k^{\rho / (1 - \rho)} / \sum_j \mathrm{PFR}_j^{\rho / (1 - \rho)}$. -/
theorem quasiCESPayoff_max_on_slice_iff_share_eq [Fintype κ] [Nonempty κ]
    {v b rate : κ → ℝ} {α ρ q : ℝ}
    (hv : ∀ k, 0 < v k) (hb : ∀ k, 0 < b k)
    (hα : 0 < α) (hrate : ∀ k, rate k = α * profitabilityRatio v b k)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hq : 0 < q)
    {bi : κ → ℝ} (hbi_nn : ∀ k, 0 ≤ bi k) (hbi_sum : ∑ k, bi k = q) :
    (∀ bi' : κ → ℝ, (∀ k, 0 ≤ bi' k) → ∑ k, bi' k = q →
        quasiCESPayoff rate ρ bi' ≤ quasiCESPayoff rate ρ bi) ↔
      ∀ k, bi k / q = quasiCESShare v b ρ k := by
  let w : κ → ℝ := fun k ↦ (profitabilityRatio v b k) ^ (ρ / (1 - ρ))
  have hw_pos : ∀ k, 0 < w k := fun k ↦
    Real.rpow_pos_of_pos (profitabilityRatio_pos hv hb k) _
  set W : ℝ := ∑ j, w j
  have hW_pos : 0 < W := Finset.sum_pos (fun j _ ↦ hw_pos j) Finset.univ_nonempty
  have hw_rpow : ∀ k, w k ^ (1 - ρ) = (profitabilityRatio v b k) ^ ρ := fun k ↦ by
    dsimp [w]; rw [← Real.rpow_mul (profitabilityRatio_pos hv hb k).le,
      div_mul_cancel₀ ρ (by linarith)]
  have hpayoff_eval : ∀ b_vec : κ → ℝ, (∀ k, 0 ≤ b_vec k) → ∑ k, b_vec k = q →
      quasiCESPayoff rate ρ b_vec =
        α * (∑ k, w k ^ (1 - ρ) * b_vec k ^ ρ) ^ (1 / ρ) - q := by
    intro b_vec hb_nn hb_s
    rw [quasiCESPayoff_def, hb_s]
    congr 1
    have hsum_eq : ∑ k, (rate k * b_vec k) ^ ρ =
        α ^ ρ * ∑ k, w k ^ (1 - ρ) * b_vec k ^ ρ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hrate k, mul_assoc, Real.mul_rpow hα.le
        (mul_nonneg (profitabilityRatio_pos hv hb k).le (hb_nn k)),
        Real.mul_rpow (profitabilityRatio_pos hv hb k).le (hb_nn k), hw_rpow k]
    have hinner_nn : 0 ≤ ∑ k, w k ^ (1 - ρ) * b_vec k ^ ρ :=
      Finset.sum_nonneg fun k _ ↦
        mul_nonneg (Real.rpow_nonneg (hw_pos k).le _) (Real.rpow_nonneg (hb_nn k) _)
    rw [hsum_eq, Real.mul_rpow (Real.rpow_nonneg hα.le _) hinner_nn,
      ← Real.rpow_mul hα.le, mul_one_div_cancel hρ0.ne', Real.rpow_one]
  let biStar : κ → ℝ := fun k ↦ q * quasiCESShare v b ρ k
  have hbiStar_nn : ∀ k, 0 ≤ biStar k := fun k ↦
    mul_nonneg hq.le (quasiCESShare_pos hv hb ρ k).le
  have hbiStar_sum : ∑ k, biStar k = q := by
    dsimp [biStar]; rw [← Finset.mul_sum, sum_quasiCESShare hv hb ρ, mul_one]
  have hbiStar_share : ∀ k, biStar k / (∑ j, biStar j) = w k / W := fun k ↦ by
    rw [hbiStar_sum]; dsimp [biStar, w, W]; rw [quasiCESShare_def, mul_div_cancel_left₀ _ hq.ne']
  have hbiStar_val :
      (∑ k, w k ^ (1 - ρ) * biStar k ^ ρ) ^ (1 / ρ) = W ^ ((1 - ρ) / ρ) * q := by
    have heq := (ces_weighted_rpow_eq_iff hρ0 hρ1 hw_pos hbiStar_nn
      (by rwa [hbiStar_sum])).mpr hbiStar_share
    rwa [hbiStar_sum] at heq
  constructor
  · intro hmax
    have hge := hmax biStar hbiStar_nn hbiStar_sum
    rw [hpayoff_eval biStar hbiStar_nn hbiStar_sum, hpayoff_eval bi hbi_nn hbi_sum,
      hbiStar_val] at hge
    have hle : (∑ k, w k ^ (1 - ρ) * bi k ^ ρ) ^ (1 / ρ) ≤ W ^ ((1 - ρ) / ρ) * q := by
      simpa [W, hbi_sum] using ces_weighted_rpow_le hρ0 hρ1 hw_pos hbi_nn
    have hsub : 0 ≤ α * ((∑ k, w k ^ (1 - ρ) * bi k ^ ρ) ^ (1 / ρ) -
        W ^ ((1 - ρ) / ρ) * q) := by linarith
    have heq : (∑ k, w k ^ (1 - ρ) * bi k ^ ρ) ^ (1 / ρ) = W ^ ((1 - ρ) / ρ) * q :=
      le_antisymm hle (by linarith [nonneg_of_mul_nonneg_right hsub hα])
    have hshare := (ces_weighted_rpow_eq_iff hρ0 hρ1 hw_pos hbi_nn (by rwa [hbi_sum])).mp
      (by rwa [hbi_sum])
    exact fun k ↦ by simpa [hbi_sum, quasiCESShare_def, w, W] using hshare k
  · intro hshare bi' hbi'_nn hbi'_sum
    rw [hpayoff_eval bi' hbi'_nn hbi'_sum, hpayoff_eval bi hbi_nn hbi_sum]
    have hbi_val : (∑ k, w k ^ (1 - ρ) * bi k ^ ρ) ^ (1 / ρ) = W ^ ((1 - ρ) / ρ) * q := by
      have heq := (ces_weighted_rpow_eq_iff hρ0 hρ1 hw_pos hbi_nn (by rwa [hbi_sum])).mpr
        (fun k ↦ by simpa [hbi_sum, quasiCESShare_def, w, W] using hshare k)
      rwa [hbi_sum] at heq
    have hbi'_le : (∑ k, w k ^ (1 - ρ) * bi' k ^ ρ) ^ (1 / ρ) ≤ W ^ ((1 - ρ) / ρ) * q := by
      simpa [W, hbi'_sum] using ces_weighted_rpow_le hρ0 hρ1 hw_pos hbi'_nn
    rw [hbi_val]
    linarith [mul_le_mul_of_nonneg_left hbi'_le hα.le]

/-- Any maximizer $b_i$ of `quasiCESPayoff rate ρ` ($0 < \rho < 1$) on `buyerBudgetSet Ki` with
strictly positive total spending allocates spending shares according to `quasiCESShare v b ρ`. -/
theorem quasiCESPayoff_isMaxOn_buyerBudgetSet_share_eq [Fintype κ] [Nonempty κ]
    {v b rate : κ → ℝ} {α ρ Ki : ℝ}
    (hv : ∀ k, 0 < v k) (hb : ∀ k, 0 < b k)
    (hα : 0 < α) (hrate : ∀ k, rate k = α * profitabilityRatio v b k)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {bi : κ → ℝ} (hbi_mem : bi ∈ buyerBudgetSet Ki)
    (hmax : IsMaxOn (quasiCESPayoff rate ρ) (buyerBudgetSet Ki) bi)
    (hq_pos : 0 < ∑ k, bi k) (k : κ) :
    bi k / (∑ j, bi j) = quasiCESShare v b ρ k := by
  have hslice : ∀ bi' : κ → ℝ, (∀ m, 0 ≤ bi' m) → ∑ m, bi' m = ∑ j, bi j →
      quasiCESPayoff rate ρ bi' ≤ quasiCESPayoff rate ρ bi := fun bi' hnn hsum ↦
    hmax (mem_buyerBudgetSet_iff.mpr ⟨hnn, hsum.le.trans (mem_buyerBudgetSet_iff.mp hbi_mem).2⟩)
  exact (quasiCESPayoff_max_on_slice_iff_share_eq hv hb hα hrate hρ0 hρ1 hq_pos
    (mem_buyerBudgetSet_iff.mp hbi_mem).1 rfl).mp hslice k

/-- **Exact PPR Share Law at $\rho = 1/2$**: For substitution parameter $\rho = 1/2$ and return
rates $r_k = \alpha \cdot \mathrm{PFR}_k$ ($\alpha > 0$), a nonnegative allocation $b_i$ of total
spending $q > 0$ maximizes `quasiCESPayoff rate (1 / 2)` on the total-spending-$q$ slice if and
only if its spending shares equal the proportional profitability ratios $\mathrm{PPR}_k$. -/
theorem quasiCESPayoff_half_share_eq_propProfitabilityRatio [Fintype κ] [Nonempty κ]
    {v b rate : κ → ℝ} {α q : ℝ}
    (hv : ∀ k, 0 < v k) (hb : ∀ k, 0 < b k)
    (hα : 0 < α) (hrate : ∀ k, rate k = α * profitabilityRatio v b k) (hq : 0 < q)
    {bi : κ → ℝ} (hbi_nn : ∀ k, 0 ≤ bi k) (hbi_sum : ∑ k, bi k = q) :
    (∀ bi' : κ → ℝ, (∀ k, 0 ≤ bi' k) → ∑ k, bi' k = q →
        quasiCESPayoff rate (1 / 2) bi' ≤ quasiCESPayoff rate (1 / 2) bi) ↔
      ∀ k, bi k / q = propProfitabilityRatio v b k := by
  rw [quasiCESPayoff_max_on_slice_iff_share_eq hv hb hα hrate (by norm_num) (by norm_num)
    hq hbi_nn hbi_sum]
  simp only [quasiCESShare_half]

/-- **Risk-Averse Limit $\rho \to 0^+$**: As $\rho \to 0^+$, the optimal quasi-CES spending share
`quasiCESShare v b ρ k` converges to the uniform allocation $1 / |\kappa|$. -/
theorem tendsto_quasiCESShare_nhdsGT_zero [Fintype κ] [Nonempty κ]
    {v b : κ → ℝ} (hv : ∀ k, 0 < v k) (hb : ∀ k, 0 < b k) (k : κ) :
    Filter.Tendsto (fun ρ ↦ quasiCESShare v b ρ k) (𝓝[>] 0)
      (𝓝 (1 / (Fintype.card κ : ℝ))) := by
  have hrpow_cont : ∀ j : κ,
      ContinuousAt (fun ρ : ℝ ↦ (profitabilityRatio v b j) ^ (ρ / (1 - ρ))) 0 := by
    intro j
    have heq : (fun ρ : ℝ ↦ (profitabilityRatio v b j) ^ (ρ / (1 - ρ))) =
        fun ρ : ℝ ↦ Real.exp (Real.log (profitabilityRatio v b j) * (ρ / (1 - ρ))) :=
      funext fun _ ↦ Real.rpow_def_of_pos (profitabilityRatio_pos hv hb j) _
    rw [heq]
    exact Real.continuous_exp.continuousAt.comp (continuousAt_const.mul
      (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)))
  have hden0 : (∑ j : κ, (profitabilityRatio v b j) ^ ((0 : ℝ) / (1 - 0))) =
      (Fintype.card κ : ℝ) := by simp
  have hcard_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcont : ContinuousAt (fun ρ ↦ quasiCESShare v b ρ k) 0 := by
    have hfun : (fun ρ ↦ quasiCESShare v b ρ k) =
        fun ρ ↦ (profitabilityRatio v b k) ^ (ρ / (1 - ρ)) /
          ∑ j, (profitabilityRatio v b j) ^ (ρ / (1 - ρ)) :=
      funext fun ρ ↦ quasiCESShare_def v b ρ k
    rw [hfun]
    exact (hrpow_cont k).div (contAt_sum fun j _ ↦ hrpow_cont j)
      (by rw [hden0]; exact hcard_pos.ne')
  have hval0 : quasiCESShare v b 0 k = 1 / (Fintype.card κ : ℝ) := by
    rw [quasiCESShare_def, hden0]; simp
  rw [← hval0]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- **Cobb-Douglas Limit $\rho \to 0^+$**: As $\rho \to 0^+$, the CES power mean
$(\frac{1}{|\kappa|} \sum_k (r_k b_k)^\rho)^{1/\rho}$ converges to the symmetric Cobb-Douglas
geometric mean $\prod_k (r_k b_k)^{1/|\kappa|}$ for strictly positive rates and spendings. -/
theorem tendsto_powerMean_cobbDouglas [Fintype κ] [Nonempty κ]
    {r b : κ → ℝ} (hr : ∀ k, 0 < r k) (hb : ∀ k, 0 < b k) :
    Filter.Tendsto
      (fun ρ : ℝ ↦ ((∑ k, (r k * b k) ^ ρ) / (Fintype.card κ : ℝ)) ^ (1 / ρ))
      (𝓝[>] 0) (𝓝 (∏ k, (r k * b k) ^ (1 / (Fintype.card κ : ℝ)))) := by
  have hn_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card κ : ℝ)
  let a : κ → ℝ := fun k ↦ r k * b k
  have ha_pos : ∀ k, 0 < a k := fun k ↦ mul_pos (hr k) (hb k)
  let g : ℝ → ℝ := fun ρ ↦ (∑ k, Real.exp (ρ * Real.log (a k))) / n
  let f : ℝ → ℝ := fun ρ ↦ Real.log (g ρ)
  have hg0 : g 0 = 1 := by
    dsimp [g]
    simp only [zero_mul, Real.exp_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self hn_pos.ne'
  have hf0 : f 0 = 0 := by
    dsimp [f]; rw [hg0, Real.log_one]
  have hg_deriv : HasDerivAt g ((∑ k, Real.log (a k)) / n) 0 := by
    have hterm : ∀ k : κ, HasDerivAt (fun ρ : ℝ ↦ Real.exp (ρ * Real.log (a k)))
        (Real.log (a k)) 0 := fun k ↦ by
      have hlin : HasDerivAt (fun ρ : ℝ ↦ ρ * Real.log (a k)) (1 * Real.log (a k)) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul_const (Real.log (a k))
      simpa using hlin.exp
    have hsum : HasDerivAt (fun ρ : ℝ ↦ ∑ k, Real.exp (ρ * Real.log (a k)))
        (∑ k, Real.log (a k)) 0 := by
      simpa using HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k
    exact hsum.div_const n
  have hf_deriv : HasDerivAt f ((∑ k, Real.log (a k)) / n) 0 := by
    have hlog := hg_deriv.log (by rw [hg0]; exact one_ne_zero)
    rwa [hg0, div_one] at hlog
  have hslope : Filter.Tendsto (fun ρ : ℝ ↦ f ρ / ρ) (𝓝[>] 0)
      (𝓝 ((∑ k, Real.log (a k)) / n)) := by
    have hs := hf_deriv.tendsto_slope_zero_right
    refine hs.congr fun ρ ↦ ?_
    simp [hf0, smul_eq_mul, inv_mul_eq_div]
  have hexp_tendsto : Filter.Tendsto (fun ρ : ℝ ↦ Real.exp (f ρ / ρ)) (𝓝[>] 0)
      (𝓝 (Real.exp ((∑ k, Real.log (a k)) / n))) :=
    (Real.continuous_exp.tendsto _).comp hslope
  have hev_eq :
      (fun ρ : ℝ ↦ Real.exp (f ρ / ρ)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun ρ : ℝ ↦ ((∑ k, (r k * b k) ^ ρ) / n) ^ (1 / ρ) := by
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    have hg_pos : 0 < g ρ :=
      div_pos (Finset.sum_pos (fun k _ ↦ Real.exp_pos _) Finset.univ_nonempty) hn_pos
    have hsum_eq : (∑ k, (r k * b k) ^ ρ) / n = g ρ := by
      dsimp [g, a]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.rpow_def_of_pos (ha_pos k), mul_comm]
    rw [hsum_eq, Real.rpow_def_of_pos hg_pos]
    dsimp [f]
    rw [div_eq_mul_one_div]
  have hlim_eq : Real.exp ((∑ k, Real.log (a k)) / n) = ∏ k, (r k * b k) ^ (1 / n) := by
    rw [Finset.sum_div, Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [div_eq_mul_one_div, ← Real.rpow_def_of_pos (ha_pos k)]
  rw [← hlim_eq]
  exact hexp_tendsto.congr' hev_eq

/-- **Risk-Neutral Concentration at $\rho = 1$**: Any maximizer $b_i$ of `quasiCESPayoff rate 1`
(with $r_k = \alpha \cdot \mathrm{PFR}_k$, $\alpha > 0$) on `buyerBudgetSet Ki` places positive
spending exclusively on coins attaining the maximum proportional profitability ratio
$\mathrm{PPR}_k$. -/
theorem quasiCESPayoff_one_optimal_concentrates_on_max_ppr [Fintype κ]
    {v b rate : κ → ℝ} {α Ki : ℝ}
    (hv : ∀ k, 0 < v k) (hb : ∀ k, 0 < b k)
    (hα : 0 < α) (hrate : ∀ k, rate k = α * profitabilityRatio v b k)
    {bi : κ → ℝ} (hbi_mem : bi ∈ buyerBudgetSet Ki)
    (hmax : IsMaxOn (quasiCESPayoff rate 1) (buyerBudgetSet Ki) bi)
    {k : κ} (hbi_pos : 0 < bi k) (j : κ) :
    propProfitabilityRatio v b j ≤ propProfitabilityRatio v b k := by
  classical
  have : Nonempty κ := ⟨k⟩
  by_contra hnot_le
  push Not at hnot_le
  have hjk : j ≠ k := fun heq ↦ (lt_irrefl _) (heq ▸ hnot_le)
  have hS_pos : 0 < ∑ m, profitabilityRatio v b m :=
    Finset.sum_pos (fun m _ ↦ profitabilityRatio_pos hv hb m) Finset.univ_nonempty
  have hpfr_lt : profitabilityRatio v b k < profitabilityRatio v b j := by
    rw [propProfitabilityRatio_def, propProfitabilityRatio_def] at hnot_le
    exact (div_lt_div_iff_of_pos_right hS_pos).mp hnot_le
  have hrate_lt : rate k < rate j := by
    rw [hrate k, hrate j]; exact mul_lt_mul_of_pos_left hpfr_lt hα
  obtain ⟨hbi'_mem, hsum_eq, hgain⟩ :=
    transfer_buyerBudgetSet hbi_mem hjk hbi_pos.le le_rfl rate
  have hpayoff_one : ∀ b_vec : κ → ℝ,
      quasiCESPayoff rate 1 b_vec = (∑ m, rate m * b_vec m) - ∑ m, b_vec m := fun b_vec ↦ by
    rw [quasiCESPayoff_def, div_self one_ne_zero, Real.rpow_one]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Real.rpow_one _
  have hle : quasiCESPayoff rate 1 _ ≤ quasiCESPayoff rate 1 bi := hmax hbi'_mem
  rw [hpayoff_one, hpayoff_one, hsum_eq] at hle
  linarith [mul_pos hbi_pos (sub_pos.mpr hrate_lt)]

end Papers.arxiv_2106_12332
