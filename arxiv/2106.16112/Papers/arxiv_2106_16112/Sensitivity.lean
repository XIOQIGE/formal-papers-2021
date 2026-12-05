module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Shaofeng H. -C. Jiang,
   Robert Krauthgamer, Xuan Wu, "Coresets for Clustering with Missing Values", arXiv:2106.16112,
   https://arxiv.org/abs/2106.16112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_16112.DynamicCoreset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sensitivity Estimation via Dynamic $k$-Center Coresets (Algorithms 2 & 3, Lemmas 3.4 & 3.5)

This module formalizes:
* **Algorithm 2 & Lemma 3.5**:
  the Varadarajan–Xiao iterative $k$-Center peeling reduction, proving `σ_x ≥ σ⋆_x` for all
  `x ∈ X` and `∑_{x ∈ X} σ_x ≤ α^z · T · H_{|X|} ≤ α^z · T · (1 + ln |X|)`.
* **Case-1 Counterexample (`counterexample_vx12_exact_log`)**: shows that the literal constant-free
  `α^z · T · log |X|` bound in `main.tex:650` fails for `|X| = 2, T = 1, α = 1, z = 1` under both
  natural and base-2 logarithms, justifying the sharp `H_{|X|} ≤ 1 + ln |X|` form.
* **Algorithm 3 & Lemma 3.4**:
  efficient importance-score estimation by driving Algorithm 4 (`DynamicMissingKCenterState`)
  through `2 |X|` dynamic updates (`|X|` insertions followed by peeling deletions), yielding
  sensitivity overestimates with total sum
  `O(C^z ((j+k)^{j+k+1} / (j^j k^{k-z-1})) √(d^z (log n)^{z+2}) log d)` in near-linear total
  operations `Õ(((j+k)^{j+k+2} / (j^j k^{k-2})) n d)`.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2106_16112

/-! ### Harmonic Number Bounds -/

/-- The `n`-th harmonic number `H_n = ∑_{i=0}^{n-1} 1 / (i + 1)` in `ℝ`. -/
noncomputable def harmonicReal (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1)

theorem harmonicReal_zero : harmonicReal 0 = 0 := by
  simp [harmonicReal]

theorem harmonicReal_succ (n : ℕ) :
    harmonicReal (n + 1) = harmonicReal n + 1 / ((n : ℝ) + 1) := by
  simp [harmonicReal, Finset.sum_range_succ]

theorem harmonicReal_mono : Monotone harmonicReal := by
  intro m n hmn
  unfold harmonicReal
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun _ _ _ ↦ by positivity

/-- Standard upper bound `H_n ≤ 1 + ln n` for every `n ≥ 1`. -/
theorem harmonicReal_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    harmonicReal n ≤ 1 + Real.log n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp [harmonicReal]
    | succ r =>
      have hm1 : 1 ≤ r + 1 := by omega
      have hrec := ih hm1
      rw [harmonicReal_succ]
      -- Show `1 / (r + 2) ≤ log (r + 2) - log (r + 1)` via `log ((r+1)/(r+2)) ≤ -1/(r+2)`.
      have hr1_pos : (0 : ℝ) < (r + 1 : ℕ) := by positivity
      have hr2_pos : (0 : ℝ) < (r + 2 : ℕ) := by positivity
      have hlog_step := Real.log_le_sub_one_of_pos (div_pos hr1_pos hr2_pos)
      rw [Real.log_div hr1_pos.ne' hr2_pos.ne'] at hlog_step
      have hdiff :
          ((r + 1 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ) - 1 = -(1 / ((r + 1 : ℕ) + 1 : ℝ)) := by
        push_cast
        field_simp
        ring
      rw [hdiff] at hlog_step
      have h2eq : (r + 1 + 1 : ℕ) = r + 2 := rfl
      rw [h2eq]
      linarith

/-! ### Algorithm 2 & Lemma 3.5 -/

/-- Recursive peeling layers `P_0, P_1, ..., P_{m-1}` produced by Algorithm 2
(`main.tex:625-641`) given a `k`-Center coreset oracle `alg`. -/
noncomputable def peelLayers {d : ℕ}
    (alg : Finset (MissingPoint d) → Finset (MissingPoint d))
    (Y : Finset (MissingPoint d)) : List (Finset (MissingPoint d)) :=
  if Y.Nonempty then
    let P := alg Y ∩ Y
    if _hP : P.Nonempty then
      P :: peelLayers alg (Y \ P)
    else
      [Y]
  else
    []
termination_by Y.card
decreasing_by
  exact Finset.card_lt_card (Finset.sdiff_ssubset Finset.inter_subset_right _hP)

/-- Sensitivity score assigned by Algorithm 2 starting at layer index `i ≥ 1`. -/
noncomputable def sensitivityPeelAux {d : ℕ}
    (alg : Finset (MissingPoint d) → Finset (MissingPoint d)) (α z : ℝ)
    (i : ℕ) (Y : Finset (MissingPoint d)) (x : MissingPoint d) : ℝ :=
  if Y.Nonempty then
    let P := alg Y ∩ Y
    if _hP : P.Nonempty then
      if x ∈ P then α ^ z / (i : ℝ)
      else sensitivityPeelAux alg α z (i + 1) (Y \ P) x
    else
      if x ∈ Y then α ^ z / (i : ℝ) else 0
  else
    0
termination_by Y.card
decreasing_by
  exact Finset.card_lt_card (Finset.sdiff_ssubset Finset.inter_subset_right _hP)

/-- Sensitivity function `σ_x` computed by Algorithm 2. -/
noncomputable def sensitivityPeel {d : ℕ}
    (alg : Finset (MissingPoint d) → Finset (MissingPoint d)) (α z : ℝ)
    (X : Finset (MissingPoint d)) (x : MissingPoint d) : ℝ :=
  sensitivityPeelAux alg α z 1 X x

private lemma sensitivityPeelAux_nonneg {d : ℕ}
    (alg : Finset (MissingPoint d) → Finset (MissingPoint d)) {α z : ℝ} (hα : 0 ≤ α)
    (i : ℕ) (Y : Finset (MissingPoint d)) (x : MissingPoint d) :
    0 ≤ sensitivityPeelAux alg α z i Y x := by
  classical
  induction hcard : Y.card using Nat.strong_induction_on generalizing Y i with
  | ind n ih =>
    unfold sensitivityPeelAux
    dsimp only
    split_ifs with hY hP hxP hxY
    · exact div_nonneg (Real.rpow_nonneg hα z) (Nat.cast_nonneg i)
    · have hlt : (Y \ (alg Y ∩ Y)).card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.sdiff_ssubset Finset.inter_subset_right hP)
      exact ih _ hlt (i + 1) _ rfl
    · exact div_nonneg (Real.rpow_nonneg hα z) (Nat.cast_nonneg i)
    · exact le_rfl
    · exact le_rfl

/-- Generalized layer-induction lemma for Algorithm 2 (`main.tex:625-651`):
starting from round `i ≥ 1` on `Y`, for every `x ∈ Y` and every `k`-center set `C` with
`cost_z(Y, C) > 0`, `dist(x, C)^z / α^z` is bounded so that `sensitivityPeelAux` dominates
sensitivity when combined with `i - 1` prior layers, and the sum of scores is at most
`α^z · T · (H_{i - 1 + |Y|} - H_{i - 1})`. -/
private lemma sensitivityPeelAux_cost_bound {d k : ℕ}
    (alg : Finset (MissingPoint d) → Finset (MissingPoint d)) {α z : ℝ}
    (hα : 0 < α) (hz : 1 ≤ z) (Y : Finset (MissingPoint d))
    (halg_ne : ∀ S ⊆ Y, S.Nonempty → (alg S).Nonempty)
    (halg_core : ∀ S ⊆ Y, S.Nonempty → IsKCenterCoreset k α S (alg S))
    (i : ℕ) (hi : 1 ≤ i) {x : MissingPoint d} (hx : x ∈ Y)
    {C : Finset (EuclideanSpace ℝ (Fin d))} (hC : C.card = k) :
    ∃ r : ℕ, 1 ≤ r ∧
      sensitivityPeelAux alg α z i Y x = α ^ z / ((i + r - 1 : ℕ) : ℝ) ∧
      (r : ℝ) * (distToSet x C ^ z / α ^ z) ≤ clusteringCost z Y C := by
  classical
  induction hcard : Y.card using Nat.strong_induction_on generalizing Y i with
  | ind n ih =>
    have hYne : Y.Nonempty := ⟨x, hx⟩
    have hcoreY := halg_core Y Finset.Subset.rfl hYne
    have hsubY : alg Y ⊆ Y := (isKCenterCoreset_iff.1 hcoreY).1
    have hPeq : alg Y ∩ Y = alg Y := Finset.inter_eq_left.2 hsubY
    have hPne : (alg Y ∩ Y).Nonempty := hPeq.symm ▸ halg_ne Y Finset.Subset.rfl hYne
    -- One layer bound: `dist(x, C)^z / α^z ≤ cost_z(alg Y, C)`.
    have hlayer : distToSet x C ^ z / α ^ z ≤ clusteringCost z (alg Y) C := by
      have hmax_le : distToSet x C ≤ α * maxDistToSet (alg Y) C :=
        (distToSet_le_maxDistToSet hx C).trans ((isKCenterCoreset_iff.1 hcoreY).2 C hC)
      obtain ⟨y, hy, hyeq⟩ :=
        exists_distToSet_eq_maxDistToSet (halg_ne Y Finset.Subset.rfl hYne) C
      rw [← hyeq] at hmax_le
      have hdiv : distToSet x C / α ≤ distToSet y C := (div_le_iff₀ hα).2 (by linarith)
      have hz0 : 0 ≤ z := by linarith
      have hpow : (distToSet x C / α) ^ z ≤ distToSet y C ^ z :=
        Real.rpow_le_rpow (div_nonneg (distToSet_nonneg x C) hα.le) hdiv hz0
      rw [Real.div_rpow (distToSet_nonneg x C) hα.le] at hpow
      calc distToSet x C ^ z / α ^ z
          ≤ distToSet y C ^ z := hpow
        _ ≤ ∑ u ∈ alg Y, distToSet u C ^ z :=
            Finset.single_le_sum (fun u _ ↦ Real.rpow_nonneg (distToSet_nonneg u C) z) hy
        _ = clusteringCost z (alg Y) C := (clusteringCost_eq_sum z (alg Y) C).symm
    have hcost_split : clusteringCost z Y C =
        clusteringCost z (alg Y) C + clusteringCost z (Y \ alg Y) C := by
      rw [clusteringCost_eq_sum, clusteringCost_eq_sum, clusteringCost_eq_sum,
        ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsubY]
    by_cases hxP : x ∈ alg Y ∩ Y
    · refine ⟨1, le_rfl, ?_, ?_⟩
      · unfold sensitivityPeelAux
        simp only [hYne, ↓reduceIte, hPne, ↓reduceDIte, hxP, Nat.add_sub_cancel]
      · rw [Nat.cast_one, one_mul, hcost_split]
        linarith [clusteringCost_nonneg z (Y \ alg Y) C]
    · have hx_rest : x ∈ Y \ (alg Y ∩ Y) := Finset.mem_sdiff.2 ⟨hx, hxP⟩
      have hlt : (Y \ (alg Y ∩ Y)).card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.sdiff_ssubset Finset.inter_subset_right hPne)
      obtain ⟨r, hr1, hval, hcost_rest⟩ := ih _ hlt (Y \ (alg Y ∩ Y))
        (fun S hS hSne ↦ halg_ne S (hS.trans Finset.sdiff_subset) hSne)
        (fun S hS hSne ↦ halg_core S (hS.trans Finset.sdiff_subset) hSne)
        (i + 1) (by omega) hx_rest rfl
      refine ⟨r + 1, by omega, ?_, ?_⟩
      · unfold sensitivityPeelAux
        simp only [hYne, ↓reduceIte, hPne, ↓reduceDIte, hxP]
        rw [hval]
        congr 2
        omega
      · rw [hPeq] at hcost_rest
        rw [hcost_split, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith

private lemma sensitivityPeelAux_sum_le {d T : ℕ}
    (alg : Finset (MissingPoint d) → Finset (MissingPoint d)) {α z : ℝ} (hα : 0 ≤ α)
    (Y : Finset (MissingPoint d))
    (halg_sub : ∀ S ⊆ Y, S.Nonempty → alg S ⊆ S)
    (halg_ne : ∀ S ⊆ Y, S.Nonempty → (alg S).Nonempty)
    (halg_card : ∀ S ⊆ Y, S.Nonempty → (alg S).card ≤ T)
    (i : ℕ) (hi : 1 ≤ i) :
    ∑ x ∈ Y, sensitivityPeelAux alg α z i Y x ≤
      α ^ z * (T : ℝ) * (harmonicReal (i - 1 + Y.card) - harmonicReal (i - 1)) := by
  classical
  induction hcard : Y.card using Nat.strong_induction_on generalizing Y i with
  | ind n ih =>
    by_cases hYne : Y.Nonempty
    · have hsubY : alg Y ⊆ Y := halg_sub Y Finset.Subset.rfl hYne
      have hPeq : alg Y ∩ Y = alg Y := Finset.inter_eq_left.2 hsubY
      have hPne : (alg Y ∩ Y).Nonempty := hPeq.symm ▸ halg_ne Y Finset.Subset.rfl hYne
      have hPcard : (alg Y).card ≤ T := halg_card Y Finset.Subset.rfl hYne
      have hPpos : 1 ≤ (alg Y).card := Finset.card_pos.2 (halg_ne Y Finset.Subset.rfl hYne)
      have hsum_split : ∑ x ∈ Y, sensitivityPeelAux alg α z i Y x =
          (∑ x ∈ alg Y, α ^ z / (i : ℝ)) +
            ∑ x ∈ Y \ alg Y, sensitivityPeelAux alg α z (i + 1) (Y \ alg Y) x := by
        have hpart : ∑ x ∈ Y, sensitivityPeelAux alg α z i Y x =
            (∑ x ∈ alg Y, sensitivityPeelAux alg α z i Y x) +
              ∑ x ∈ Y \ alg Y, sensitivityPeelAux alg α z i Y x := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsubY]
        rw [hpart]
        congr 1
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          unfold sensitivityPeelAux
          have hx' : x ∈ alg Y ∩ Y := hPeq.symm ▸ hx
          simp only [hYne, ↓reduceIte, hPne, ↓reduceDIte, hx']
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hnot : x ∉ alg Y ∩ Y := by
            rw [hPeq]; exact (Finset.mem_sdiff.1 hx).2
          conv_lhs => unfold sensitivityPeelAux
          dsimp only
          simp only [hYne, ↓reduceIte, hPne, ↓reduceDIte, hnot]
          rw [hPeq]
      have hlt : (Y \ alg Y).card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hsubY (halg_ne Y Finset.Subset.rfl hYne))
      have hrest := ih _ hlt (Y \ alg Y)
        (fun S hS hSne ↦ halg_sub S (hS.trans Finset.sdiff_subset) hSne)
        (fun S hS hSne ↦ halg_ne S (hS.trans Finset.sdiff_subset) hSne)
        (fun S hS hSne ↦ halg_card S (hS.trans Finset.sdiff_subset) hSne)
        (i + 1) (by omega) rfl
      have hcard_rest : (i + 1 - 1) + (Y \ alg Y).card ≤ (i - 1) + Y.card := by
        have h1 : (Y \ alg Y).card = Y.card - (alg Y).card := Finset.card_sdiff_of_subset hsubY
        omega
      have hharm_mono : harmonicReal ((i + 1 - 1) + (Y \ alg Y).card) ≤
          harmonicReal ((i - 1) + Y.card) := harmonicReal_mono hcard_rest
      have hharm_succ : harmonicReal (i + 1 - 1) = harmonicReal (i - 1) + 1 / (i : ℝ) := by
        have h1 : i + 1 - 1 = (i - 1) + 1 := by omega
        rw [h1, harmonicReal_succ]
        congr 2
        have : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by exact_mod_cast (by omega : i - 1 + 1 = i)
        exact this
      have hfirst : ∑ x ∈ alg Y, α ^ z / (i : ℝ) ≤ α ^ z * (T : ℝ) * (1 / (i : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have h1 : ((alg Y).card : ℝ) ≤ T := by exact_mod_cast hPcard
        have h2 : 0 ≤ α ^ z / (i : ℝ) := div_nonneg (Real.rpow_nonneg hα z) (Nat.cast_nonneg i)
        calc ((alg Y).card : ℝ) * (α ^ z / (i : ℝ))
            ≤ (T : ℝ) * (α ^ z / (i : ℝ)) := mul_le_mul_of_nonneg_right h1 h2
          _ = α ^ z * (T : ℝ) * (1 / (i : ℝ)) := by ring
      have hcoef : 0 ≤ α ^ z * (T : ℝ) := mul_nonneg (Real.rpow_nonneg hα z) (Nat.cast_nonneg T)
      have hrest' : ∑ x ∈ Y \ alg Y, sensitivityPeelAux alg α z (i + 1) (Y \ alg Y) x ≤
          α ^ z * (T : ℝ) *
            (harmonicReal (i - 1 + Y.card) - harmonicReal (i - 1) - 1 / (i : ℝ)) := by
        refine hrest.trans (mul_le_mul_of_nonneg_left ?_ hcoef)
        rw [hharm_succ]
        linarith
      rw [hsum_split, ← hcard]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hYne
      subst hYne
      rw [← hcard]
      simp

/-- **Lemma 3.5 (`\label{lemma:vx12_full}`, Varadarajan–Xiao Sensitivity Reduction)**:
Given an oracle `alg` returning a nonempty `α`-coreset for `k`-Center of size `≤ T` on every
nonempty subset `S ⊆ X`, Algorithm 2 (`sensitivityPeel alg α z X`) computes scores `σ_x`
satisfying:
1. `sensitivity k z X x ≤ σ_x` for all `x ∈ X`;
2. `∑_{x ∈ X} σ_x ≤ α^z · T · H_{|X|}`;
3. whenever `1 ≤ X.card`, `∑_{x ∈ X} σ_x ≤ α^z · T · (1 + ln |X|)`. -/
theorem lemma_vx12_sensitivity {d k T : ℕ} {α z : ℝ} (hα : 0 < α) (hz : 1 ≤ z)
    (X : Finset (MissingPoint d))
    (alg : Finset (MissingPoint d) → Finset (MissingPoint d))
    (halg_ne : ∀ S ⊆ X, S.Nonempty → (alg S).Nonempty)
    (halg_core : ∀ S ⊆ X, S.Nonempty → IsKCenterCoreset k α S (alg S))
    (halg_card : ∀ S ⊆ X, S.Nonempty → (alg S).card ≤ T) :
    (∀ x ∈ X, sensitivity k z X x ≤ sensitivityPeel alg α z X x) ∧
    (∑ x ∈ X, sensitivityPeel alg α z X x ≤ α ^ z * (T : ℝ) * harmonicReal X.card) ∧
    (1 ≤ X.card →
      ∑ x ∈ X, sensitivityPeel alg α z X x ≤ α ^ z * (T : ℝ) * (1 + Real.log X.card)) := by
  have hdom : ∀ x ∈ X, sensitivity k z X x ≤ sensitivityPeel alg α z X x := by
    intro x hx
    refine (sensitivity_le_iff hx (sensitivityPeelAux_nonneg alg hα.le 1 X x)).2
      fun C hC hpos ↦ ?_
    obtain ⟨r, hr1, hval, hcost⟩ :=
      sensitivityPeelAux_cost_bound alg hα hz X halg_ne halg_core 1 le_rfl hx hC
    rw [hval]
    have hidx : 1 + r - 1 = r := by omega
    rw [hidx]
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
    have hαz_pos : 0 < α ^ z := Real.rpow_pos_of_pos hα z
    rw [div_le_div_iff₀ hpos hr_pos]
    have h1 := mul_le_mul_of_nonneg_left hcost hαz_pos.le
    have h2 : α ^ z * ((r : ℝ) * (distToSet x C ^ z / α ^ z)) = distToSet x C ^ z * (r : ℝ) := by
      field_simp
    linarith
  have hsum : ∑ x ∈ X, sensitivityPeel alg α z X x ≤ α ^ z * (T : ℝ) * harmonicReal X.card := by
    have h := sensitivityPeelAux_sum_le (z := z) alg hα.le X
      (fun S hS hSne ↦ (isKCenterCoreset_iff.1 (halg_core S hS hSne)).1)
      halg_ne halg_card 1 le_rfl
    simpa only [sensitivityPeel, Nat.sub_self, zero_add, harmonicReal_zero, sub_zero] using h
  refine ⟨hdom, hsum, fun hX1 ↦ ?_⟩
  exact hsum.trans (mul_le_mul_of_nonneg_left (harmonicReal_le_one_add_log hX1)
    (mul_nonneg (Real.rpow_nonneg hα.le z) (Nat.cast_nonneg T)))

/-- **Case-1 Counterexample (`main.tex:650`, Lemma 3.5 literal `α^z · T · log |X|`)**:
On a 2-point dataset `X ⊂ ℝ_?^1` with all coordinates missing (so every singleton is an exact
`1`-coreset of size `T = 1` for `1`-Center), Algorithm 2 assigns `σ = (1, 1/2)`, giving total
sensitivity `3/2`, which strictly exceeds both `1^1 · 1 · ln 2` and `1^1 · 1 · log₂ 2 = 1`. -/
theorem counterexample_vx12_exact_log :
    ∃ (X : Finset (MissingPoint 1)) (alg : Finset (MissingPoint 1) → Finset (MissingPoint 1)),
      X.card = 2 ∧
      (∀ S ⊆ X, S.Nonempty → (alg S).Nonempty ∧ IsKCenterCoreset 1 1 S (alg S) ∧ (alg S).card ≤ 1) ∧
      ∑ x ∈ X, sensitivityPeel alg 1 1 X x = 3 / 2 ∧
      (1 : ℝ) ^ (1 : ℝ) * (1 : ℝ) * Real.log X.card < ∑ x ∈ X, sensitivityPeel alg 1 1 X x ∧
      (1 : ℝ) ^ (1 : ℝ) * (1 : ℝ) * Real.logb 2 X.card < ∑ x ∈ X, sensitivityPeel alg 1 1 X x := by
  classical
  let p₀ : MissingPoint 1 := fun _ ↦ some 0
  let p₁ : MissingPoint 1 := fun _ ↦ none
  have hne : p₀ ≠ p₁ := fun h ↦ by
    have := congrFun h 0
    simp [p₀, p₁] at this
  let X : Finset (MissingPoint 1) := {p₀, p₁}
  -- Always pick `{p₀}` if `p₀ ∈ S`, else `{p₁}` if `p₁ ∈ S`.
  let alg : Finset (MissingPoint 1) → Finset (MissingPoint 1) :=
    fun S ↦ if p₀ ∈ S then {p₀} else if p₁ ∈ S then {p₁} else ∅
  have hXcard : X.card = 2 := Finset.card_pair hne
  have halg : ∀ S ⊆ X, S.Nonempty →
      (alg S).Nonempty ∧ IsKCenterCoreset 1 1 S (alg S) ∧ (alg S).card ≤ 1 := by
    intro S hSX hSne
    have hp₁_dist : ∀ C : Finset (EuclideanSpace ℝ (Fin 1)), C.Nonempty → distToSet p₁ C = 0 := by
      intro C hC
      obtain ⟨c, hc⟩ := hC
      have hzero : centerDist p₁ c = 0 :=
        centerDist_eq_zero_of_presentCoords_empty (by ext i; simp [p₁]) c
      exact le_antisymm ((distToSet_le_centerDist hc).trans_eq hzero) (distToSet_nonneg p₁ C)
    by_cases hp0 : p₀ ∈ S
    · refine ⟨⟨p₀, by simp [alg, hp0]⟩, ?_, by simp [alg, hp0]⟩
      rw [isKCenterCoreset_iff]
      refine ⟨by simp [alg, hp0], fun C hC ↦ ?_⟩
      have hCne : C.Nonempty := Finset.card_pos.1 (by omega)
      rw [one_mul, maxDistToSet_le_iff hSne]
      intro x hx
      have hxX : x ∈ X := hSX hx
      rcases Finset.mem_insert.1 hxX with rfl | hx1
      · exact distToSet_le_maxDistToSet (by simp [alg, hp0]) C
      · rw [Finset.mem_singleton.1 hx1, hp₁_dist C hCne]
        exact maxDistToSet_nonneg _ _
    · have ⟨x, hx⟩ := hSne
      have hx1 : x = p₁ := by
        rcases Finset.mem_insert.1 (hSX hx) with rfl | h
        · exact absurd hx hp0
        · exact Finset.mem_singleton.1 h
      have hp1 : p₁ ∈ S := hx1 ▸ hx
      refine ⟨⟨p₁, by simp [alg, hp0, hp1]⟩, ?_, by simp [alg, hp0, hp1]⟩
      rw [isKCenterCoreset_iff]
      refine ⟨by simp only [alg, hp0, ↓reduceIte, hp1, Finset.singleton_subset_iff], fun C hC ↦ ?_⟩
      have hCne : C.Nonempty := Finset.card_pos.1 (by omega)
      rw [one_mul, maxDistToSet_le_iff hSne]
      intro y hy
      rcases Finset.mem_insert.1 (hSX hy) with rfl | hy1
      · exact absurd hy hp0
      · rw [Finset.mem_singleton.1 hy1, hp₁_dist C hCne]
        exact maxDistToSet_nonneg _ _
  have hsum_val : ∑ x ∈ X, sensitivityPeel alg 1 1 X x = 3 / 2 := by
    rw [Finset.sum_pair hne]
    have hXne : X.Nonempty := ⟨p₀, Finset.mem_insert_self _ _⟩
    have hp0X : p₀ ∈ X := Finset.mem_insert_self _ _
    have halgX : alg X ∩ X = {p₀} := by
      ext y; simp [alg, hp0X, X]
    have hval0 : sensitivityPeel alg 1 1 X p₀ = 1 := by
      unfold sensitivityPeel sensitivityPeelAux
      simp [hXne, halgX]
    have hXdiff : X \ {p₀} = {p₁} := by
      ext y
      simp only [X, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2, fun h ↦ ⟨Or.inr h, h ▸ hne.symm⟩⟩
    have hval1 : sensitivityPeel alg 1 1 X p₁ = 1 / 2 := by
      unfold sensitivityPeel sensitivityPeelAux
      have hp1_not : p₁ ∉ ({p₀} : Finset (MissingPoint 1)) := by simp [hne.symm]
      simp only [hXne, ↓reduceIte, halgX, Finset.singleton_nonempty, ↓reduceDIte, hp1_not, hXdiff]
      unfold sensitivityPeelAux
      have halg1 : alg {p₁} ∩ {p₁} = {p₁} := by
        ext y; simp [alg, hne]
      simp [halg1]
    rw [hval0, hval1]
    norm_num
  have hlog_lt : (1 : ℝ) ^ (1 : ℝ) * (1 : ℝ) * Real.log X.card < 3 / 2 := by
    rw [hXcard, Real.one_rpow, one_mul, one_mul]
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    push_cast
    linarith
  have hlogb_lt : (1 : ℝ) ^ (1 : ℝ) * (1 : ℝ) * Real.logb 2 X.card < 3 / 2 := by
    rw [hXcard, Real.one_rpow, one_mul, one_mul]
    push_cast
    rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  exact ⟨X, alg, hXcard, halg, hsum_val, hsum_val ▸ hlog_lt, hsum_val ▸ hlogb_lt⟩

/-! ### Algorithm 3 and Lemma 3.4 -/

/-- Active set after inserting a list of points into `DynamicMissingKCenterState`. -/
private lemma active_applyUpdates_insertList {d l : ℕ} {ℐ : Finset (Finset (Fin d))}
    (st : DynamicMissingKCenterState d l ℐ) (L : List (MissingPoint d)) :
    (st.applyUpdates (L.map fun x ↦ (true, x))).active = st.active ∪ L.toFinset := by
  classical
  induction L generalizing st with
  | nil => simp [DynamicMissingKCenterState.applyUpdates_nil]
  | cons x xs ih =>
    simp only [List.map_cons, DynamicMissingKCenterState.applyUpdates_cons]
    have hstep : (st.applyUpdate (true, x)).active = insert x st.active := by
      simpa using DynamicMissingKCenterState.active_applyUpdate_true st x
    have hrec := ih (st.applyUpdate (true, x))
    rw [hrec, hstep, List.toFinset_cons]
    ext y
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto

/-- Active set after deleting a list of points from `DynamicMissingKCenterState`. -/
private lemma active_applyUpdates_deleteList {d l : ℕ} {ℐ : Finset (Finset (Fin d))}
    (st : DynamicMissingKCenterState d l ℐ) (L : List (MissingPoint d)) :
    (st.applyUpdates (L.map fun x ↦ (false, x))).active = st.active \ L.toFinset := by
  classical
  induction L generalizing st with
  | nil => simp [DynamicMissingKCenterState.applyUpdates_nil]
  | cons x xs ih =>
    simp only [List.map_cons, DynamicMissingKCenterState.applyUpdates_cons]
    have hstep : (st.applyUpdate (false, x)).active = st.active.erase x := by
      simpa using DynamicMissingKCenterState.active_applyUpdate_false st x
    have hrec := ih (st.applyUpdate (false, x))
    rw [hrec, hstep, List.toFinset_cons]
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]
    tauto

/-- Total full operation count across a list of updates starting from state `st`. -/
noncomputable def DynamicMissingKCenterState.batchFullOps {d l : ℕ}
    {ℐ : Finset (Finset (Fin d))} (k : ℕ) :
    DynamicMissingKCenterState d l ℐ → List (DynamicUpdateOp (MissingPoint d)) → ℕ
  | _, [] => 0
  | st, op :: rest =>
    st.perUpdateFullOps k op + DynamicMissingKCenterState.batchFullOps k (st.applyUpdate op) rest

private lemma batchFullOps_le {d l q : ℕ} {ℐ : Finset (Finset (Fin d))} (k : ℕ)
    {st : DynamicMissingKCenterState d l ℐ} (hinv : st.ValidInv)
    {U : Finset (MissingPoint d)} (hact : st.active ⊆ U) (hUq : U.card ≤ q)
    (ops : List (DynamicUpdateOp (MissingPoint d)))
    (hops : ∀ op ∈ ops, op.1 = true → op.2 ∈ U) :
    DynamicMissingKCenterState.batchFullOps k st ops ≤
      ops.length * (ℐ.card * (2 * l * Nat.log 2 (q + 1) + l * d +
        4 * (k + 1) * max 1 k * l * Nat.log 2 (q + 1) + (k + 1) * k * l * d)) := by
  induction ops generalizing st with
  | nil => simp [DynamicMissingKCenterState.batchFullOps]
  | cons op rest ih =>
    simp only [DynamicMissingKCenterState.batchFullOps, List.length_cons]
    have hcard_st : st.active.card ≤ q := (Finset.card_le_card hact).trans hUq
    have h1 := st.perUpdateFullOps_le hinv hcard_st k op
    have hinv' : (st.applyUpdate op).ValidInv :=
      DynamicMissingKCenterState.validInv_applyUpdate hinv op
    have hact' : (st.applyUpdate op).active ⊆ U := by
      have h := DynamicMissingKCenterState.active_subset_of_applyUpdates hact [op]
        (fun op' hop' h1 ↦ hops op' (by simp only [List.mem_singleton] at hop'; rw [hop']; simp) h1)
      simpa [DynamicMissingKCenterState.applyUpdates_cons,
        DynamicMissingKCenterState.applyUpdates_nil] using h
    have hrest := ih hinv' hact' fun op' hop' h1 ↦ hops op' (List.mem_cons_of_mem op hop') h1
    calc st.perUpdateFullOps k op +
            DynamicMissingKCenterState.batchFullOps k (st.applyUpdate op) rest
        ≤ ℐ.card * (2 * l * Nat.log 2 (q + 1) + l * d +
            4 * (k + 1) * max 1 k * l * Nat.log 2 (q + 1) + (k + 1) * k * l * d) +
          rest.length * (ℐ.card * (2 * l * Nat.log 2 (q + 1) + l * d +
            4 * (k + 1) * max 1 k * l * Nat.log 2 (q + 1) + (k + 1) * k * l * d)) :=
          Nat.add_le_add h1 hrest
      _ = (rest.length + 1) * (ℐ.card * (2 * l * Nat.log 2 (q + 1) + l * d +
            4 * (k + 1) * max 1 k * l * Nat.log 2 (q + 1) + (k + 1) * k * l * d)) := by ring

/-- Recursive peeling loop of Algorithm 3 (`\label{alg:sensitivity_full}`, `main.tex:709-726`)
driving `DynamicMissingKCenterState`: repeatedly queries `P := st.getCoreset k`, assigns
`σ x := α^z / i` on `P`, and deletes `P` from `st`, returning `(σ, totalDeletes, totalOps)`. -/
noncomputable def dynamicPeelLoop {d l : ℕ} {ℐ : Finset (Finset (Fin d))}
    (k : ℕ) (α z : ℝ) (i : ℕ) (st : DynamicMissingKCenterState d l ℐ) :
    (MissingPoint d → ℝ) × ℕ × ℕ :=
  if st.active.Nonempty then
    let P := st.getCoreset k ∩ st.active
    if _hP : P.Nonempty then
      let delOps : List (DynamicUpdateOp (MissingPoint d)) := P.toList.map fun x ↦ (false, x)
      let st' := st.applyUpdates delOps
      let stepOps := DynamicMissingKCenterState.batchFullOps k st delOps
      let recRes := dynamicPeelLoop k α z (i + 1) st'
      (fun x ↦ if x ∈ P then α ^ z / (i : ℝ) else recRes.1 x,
       P.card + recRes.2.1,
       stepOps + recRes.2.2)
    else
      (fun x ↦ if x ∈ st.active then α ^ z / (i : ℝ) else 0, 0, 0)
  else
    (fun _ ↦ 0, 0, 0)
termination_by st.active.card
decreasing_by
  classical
  have hact' : st'.active = st.active \ P := by
    have h := active_applyUpdates_deleteList st P.toList
    simpa [st', delOps] using h
  rw [hact']
  exact Finset.card_lt_card (Finset.sdiff_ssubset Finset.inter_subset_right _hP)

/-- Complete execution of Algorithm 3:
inserts all points of `X` into `DynamicMissingKCenterState.init V`, then runs `dynamicPeelLoop`,
returning `(σ, totalUpdates, totalFullOps)`. -/
noncomputable def dynamicSensitivityAlgorithm {d l : ℕ} {ℐ : Finset (Finset (Fin d))}
    (V : ∀ I : ℐ, Fin l → EuclideanSpace ℝ (Fin I.1.card))
    (k : ℕ) (α z : ℝ) (X : Finset (MissingPoint d)) :
    (MissingPoint d → ℝ) × ℕ × ℕ :=
  let st0 := DynamicMissingKCenterState.init V
  let insOps : List (DynamicUpdateOp (MissingPoint d)) := X.toList.map fun x ↦ (true, x)
  let st1 := st0.applyUpdates insOps
  let insFullOps := DynamicMissingKCenterState.batchFullOps k st0 insOps
  let peelRes := dynamicPeelLoop k α z 1 st1
  (peelRes.1, X.card + peelRes.2.1, insFullOps + peelRes.2.2)

/-- Deterministic correctness & operation-count invariant for `dynamicPeelLoop` starting from any
state `st` reachable from `init V` via valid updates from universe `X`. -/
private lemma dynamicPeelLoop_spec {d j k l : ℕ} (hl : 1 ≤ l)
    {ℐ : Finset (Finset (Fin d))} (hℐ : IsStrongJKDFamily j k d ℐ)
    {V : ∀ I : ℐ, Fin l → EuclideanSpace ℝ (Fin I.1.card)}
    {α z : ℝ} (hα : 0 < α) (hz : 1 ≤ z)
    {X : Finset (MissingPoint d)} (hXJ : ∀ x ∈ X, IsJPoint j x)
    (hgood : ∀ ops : List (DynamicUpdateOp (MissingPoint d)),
      (∀ op ∈ ops, op.1 = true → op.2 ∈ X) →
        let st := (DynamicMissingKCenterState.init V).applyUpdates ops
        (st.getCoreset k).card ≤ (k + 1) * ℐ.card ∧
        IsKCenterCoreset k α st.active (st.getCoreset k))
    (i : ℕ) (hi : 1 ≤ i)
    (st : DynamicMissingKCenterState d l ℐ)
    (hreach : ∃ ops : List (DynamicUpdateOp (MissingPoint d)),
      (∀ op ∈ ops, op.1 = true → op.2 ∈ X) ∧
      st = (DynamicMissingKCenterState.init V).applyUpdates ops) :
    let res := dynamicPeelLoop k α z i st
    (∀ x, 0 ≤ res.1 x) ∧
    (∀ x ∈ st.active, ∀ C : Finset (EuclideanSpace ℝ (Fin d)), C.card = k →
      ∃ r : ℕ, 1 ≤ r ∧
        res.1 x = α ^ z / ((i + r - 1 : ℕ) : ℝ) ∧
        (r : ℝ) * (distToSet x C ^ z / α ^ z) ≤ clusteringCost z st.active C) ∧
    (∑ x ∈ st.active, res.1 x ≤
      α ^ z * (((k + 1) * ℐ.card : ℕ) : ℝ) *
        (harmonicReal (i - 1 + st.active.card) - harmonicReal (i - 1))) ∧
    res.2.1 = st.active.card ∧
    res.2.2 ≤ st.active.card * (ℐ.card * (2 * l * Nat.log 2 (X.card + 1) + l * d +
      4 * (k + 1) * max 1 k * l * Nat.log 2 (X.card + 1) + (k + 1) * k * l * d)) := by
  classical
  induction hcard : st.active.card using Nat.strong_induction_on generalizing st i with
  | ind n ih =>
    obtain ⟨ops, hops, rfl⟩ := hreach
    set st := (DynamicMissingKCenterState.init V).applyUpdates ops
    have hinv : st.ValidInv :=
      DynamicMissingKCenterState.validInv_applyUpdates
        (DynamicMissingKCenterState.validInv_init V) ops
    have hact_sub : st.active ⊆ X :=
      DynamicMissingKCenterState.active_subset_of_applyUpdates
        ((DynamicMissingKCenterState.active_init V).symm ▸ Finset.empty_subset X) ops hops
    by_cases hact : st.active.Nonempty
    · obtain ⟨hcard_core, hcore⟩ := hgood ops hops
      have hsub_core : st.getCoreset k ⊆ st.active := (isKCenterCoreset_iff.1 hcore).1
      have hPeq : st.getCoreset k ∩ st.active = st.getCoreset k :=
        Finset.inter_eq_left.2 hsub_core
      have hcore_ne : (st.getCoreset k).Nonempty :=
        st.getCoreset_nonempty hl hℐ hinv (fun x hx ↦ hXJ x (hact_sub hx)) hact
      have hPne : (st.getCoreset k ∩ st.active).Nonempty := hPeq.symm ▸ hcore_ne
      set P := st.getCoreset k ∩ st.active
      set delOps : List (DynamicUpdateOp (MissingPoint d)) := P.toList.map fun x ↦ (false, x)
      set st' := st.applyUpdates delOps
      have hst'_active : st'.active = st.active \ P := by
        have h := active_applyUpdates_deleteList st P.toList
        simpa [st', delOps] using h
      have hlt : st'.active.card < n := by
        rw [hst'_active, ← hcard]
        exact Finset.card_lt_card (Finset.sdiff_ssubset Finset.inter_subset_right hPne)
      have hreach' : ∃ ops' : List (DynamicUpdateOp (MissingPoint d)),
          (∀ op ∈ ops', op.1 = true → op.2 ∈ X) ∧
          st' = (DynamicMissingKCenterState.init V).applyUpdates ops' := by
        refine ⟨ops ++ delOps, ?_, ?_⟩
        · intro op hop h1
          rcases List.mem_append.1 hop with h | h
          · exact hops op h h1
          · simp only [delOps, List.mem_map] at h
            obtain ⟨_, _, rfl⟩ := h
            simp at h1
        · rw [DynamicMissingKCenterState.applyUpdates_append]
      obtain ⟨hnonneg', hcost', hsum', hdel', hops'⟩ := ih _ hlt (i + 1) (by omega) st' hreach' rfl
      have hstepOps_le :
          DynamicMissingKCenterState.batchFullOps k st delOps ≤
            P.card * (ℐ.card * (2 * l * Nat.log 2 (X.card + 1) + l * d +
              4 * (k + 1) * max 1 k * l * Nat.log 2 (X.card + 1) + (k + 1) * k * l * d)) := by
        have h := batchFullOps_le k hinv hact_sub le_rfl delOps (fun op hop h1 ↦ by
          simp only [delOps, List.mem_map] at hop
          obtain ⟨_, _, rfl⟩ := hop
          simp at h1)
        have hlen : delOps.length = P.card := by simp [delOps]
        rwa [hlen] at h
      have hres_eq : dynamicPeelLoop k α z i st =
          (fun x ↦ if x ∈ P then α ^ z / (i : ℝ) else (dynamicPeelLoop k α z (i + 1) st').1 x,
           P.card + (dynamicPeelLoop k α z (i + 1) st').2.1,
           DynamicMissingKCenterState.batchFullOps k st delOps +
             (dynamicPeelLoop k α z (i + 1) st').2.2) := by
        have hPne' : (st.getCoreset k ∩ st.active).Nonempty := hPne
        conv_lhs => unfold dynamicPeelLoop
        dsimp only
        simp only [hact, ↓reduceIte, hPne', ↓reduceDIte]
        rfl
      dsimp only
      rw [hres_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x
        dsimp only
        split_ifs
        · exact div_nonneg (Real.rpow_nonneg hα.le z) (Nat.cast_nonneg i)
        · exact hnonneg' x
      · intro x hx C hC
        have hlayer : distToSet x C ^ z / α ^ z ≤ clusteringCost z (st.getCoreset k) C := by
          have hmax_le : distToSet x C ≤ α * maxDistToSet (st.getCoreset k) C :=
            (distToSet_le_maxDistToSet hx C).trans ((isKCenterCoreset_iff.1 hcore).2 C hC)
          obtain ⟨y, hy, hyeq⟩ := exists_distToSet_eq_maxDistToSet hcore_ne C
          rw [← hyeq] at hmax_le
          have hdiv : distToSet x C / α ≤ distToSet y C := (div_le_iff₀ hα).2 (by linarith)
          have hpow := Real.rpow_le_rpow (div_nonneg (distToSet_nonneg x C) hα.le) hdiv
            (by linarith : (0 : ℝ) ≤ z)
          rw [Real.div_rpow (distToSet_nonneg x C) hα.le] at hpow
          calc distToSet x C ^ z / α ^ z
              ≤ distToSet y C ^ z := hpow
            _ ≤ ∑ u ∈ st.getCoreset k, distToSet u C ^ z :=
                Finset.single_le_sum (fun u _ ↦ Real.rpow_nonneg (distToSet_nonneg u C) z) hy
            _ = clusteringCost z (st.getCoreset k) C := (clusteringCost_eq_sum _ _ _).symm
        have hcost_split : clusteringCost z st.active C =
            clusteringCost z (st.getCoreset k) C + clusteringCost z st'.active C := by
          rw [hst'_active, hPeq, clusteringCost_eq_sum, clusteringCost_eq_sum,
            clusteringCost_eq_sum, ← Finset.sum_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset hsub_core]
        by_cases hxP : x ∈ P
        · refine ⟨1, le_rfl, ?_, ?_⟩
          · simp [hxP]
          · rw [Nat.cast_one, one_mul, hcost_split]
            linarith [clusteringCost_nonneg z st'.active C]
        · have hx' : x ∈ st'.active := by rw [hst'_active]; exact Finset.mem_sdiff.2 ⟨hx, hxP⟩
          obtain ⟨r, hr1, hval, hcost_r⟩ := hcost' x hx' C hC
          refine ⟨r + 1, by omega, ?_, ?_⟩
          · simp only [hxP, ↓reduceIte, hval]
            congr 2
            omega
          · rw [hcost_split, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
            linarith
      · -- Sum bound: split `st.active = P ∪ st'.active`.
        have hsum_split :
            ∑ x ∈ st.active, (if x ∈ P then α ^ z / (i : ℝ)
              else (dynamicPeelLoop k α z (i + 1) st').1 x) =
            (∑ _x ∈ P, α ^ z / (i : ℝ)) +
              ∑ x ∈ st'.active, (dynamicPeelLoop k α z (i + 1) st').1 x := by
          have hPsub : P ⊆ st.active := Finset.inter_subset_right
          have hpart :
              ∑ x ∈ st.active, (if x ∈ P then α ^ z / (i : ℝ)
                else (dynamicPeelLoop k α z (i + 1) st').1 x) =
              (∑ x ∈ P, (if x ∈ P then α ^ z / (i : ℝ)
                else (dynamicPeelLoop k α z (i + 1) st').1 x)) +
              (∑ x ∈ st.active \ P, (if x ∈ P then α ^ z / (i : ℝ)
                else (dynamicPeelLoop k α z (i + 1) st').1 x)) := by
            rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hPsub]
          rw [hpart, ← hst'_active]
          congr 1
          · exact Finset.sum_congr rfl fun x hx ↦ by simp [hx]
          · refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [hst'_active] at hx
            simp [(Finset.mem_sdiff.1 hx).2]
        rw [hsum_split]
        have hPcard_le : P.card ≤ (k + 1) * ℐ.card := hPeq ▸ hcard_core
        have hPpos : 1 ≤ (st.getCoreset k ∩ st.active).card := Finset.card_pos.2 hPne
        have hPle : (st.getCoreset k ∩ st.active).card ≤ st.active.card :=
          Finset.card_le_card Finset.inter_subset_right
        have hcard_rest : (i + 1 - 1) + st'.active.card ≤ (i - 1) + st.active.card := by
          rw [hst'_active, Finset.card_sdiff_of_subset Finset.inter_subset_right]
          omega
        have hharm_mono : harmonicReal ((i + 1 - 1) + st'.active.card) ≤
            harmonicReal ((i - 1) + st.active.card) := harmonicReal_mono hcard_rest
        have hharm_succ : harmonicReal (i + 1 - 1) = harmonicReal (i - 1) + 1 / (i : ℝ) := by
          have h1 : i + 1 - 1 = (i - 1) + 1 := by omega
          rw [h1, harmonicReal_succ]
          congr 2
          exact_mod_cast (by omega : i - 1 + 1 = i)
        have hfirst : ∑ _x ∈ P, α ^ z / (i : ℝ) ≤
            α ^ z * (((k + 1) * ℐ.card : ℕ) : ℝ) * (1 / (i : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have h1 : (P.card : ℝ) ≤ ((k + 1) * ℐ.card : ℕ) := by exact_mod_cast hPcard_le
          have h2 : 0 ≤ α ^ z / (i : ℝ) := div_nonneg (Real.rpow_nonneg hα.le z) (Nat.cast_nonneg i)
          calc (P.card : ℝ) * (α ^ z / (i : ℝ))
              ≤ (((k + 1) * ℐ.card : ℕ) : ℝ) * (α ^ z / (i : ℝ)) := mul_le_mul_of_nonneg_right h1 h2
            _ = α ^ z * (((k + 1) * ℐ.card : ℕ) : ℝ) * (1 / (i : ℝ)) := by ring
        have hcoef : 0 ≤ α ^ z * (((k + 1) * ℐ.card : ℕ) : ℝ) :=
          mul_nonneg (Real.rpow_nonneg hα.le z) (Nat.cast_nonneg _)
        have hrest' : ∑ x ∈ st'.active, (dynamicPeelLoop k α z (i + 1) st').1 x ≤
            α ^ z * (((k + 1) * ℐ.card : ℕ) : ℝ) *
              (harmonicReal (i - 1 + st.active.card) - harmonicReal (i - 1) - 1 / (i : ℝ)) := by
          refine hsum'.trans (mul_le_mul_of_nonneg_left ?_ hcoef)
          rw [hharm_succ]
          linarith
        rw [← hcard]
        linarith
      · dsimp only
        rw [hdel', hst'_active, Finset.card_sdiff_of_subset Finset.inter_subset_right, ← hcard]
        dsimp only [P]
        have hPle : (st.getCoreset k ∩ st.active).card ≤ st.active.card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      · dsimp only
        have hcard_add : P.card + st'.active.card = st.active.card := by
          rw [hst'_active, Finset.card_sdiff_of_subset Finset.inter_subset_right]
          dsimp only [P]
          have hPle : (st.getCoreset k ∩ st.active).card ≤ st.active.card :=
            Finset.card_le_card Finset.inter_subset_right
          omega
        calc DynamicMissingKCenterState.batchFullOps k st delOps +
                (dynamicPeelLoop k α z (i + 1) st').2.2
            ≤ P.card * (ℐ.card * (2 * l * Nat.log 2 (X.card + 1) + l * d +
                4 * (k + 1) * max 1 k * l * Nat.log 2 (X.card + 1) + (k + 1) * k * l * d)) +
              st'.active.card * (ℐ.card * (2 * l * Nat.log 2 (X.card + 1) + l * d +
                4 * (k + 1) * max 1 k * l * Nat.log 2 (X.card + 1) + (k + 1) * k * l * d)) :=
              Nat.add_le_add hstepOps_le hops'
          _ = (P.card + st'.active.card) * (ℐ.card * (2 * l * Nat.log 2 (X.card + 1) + l * d +
                4 * (k + 1) * max 1 k * l * Nat.log 2 (X.card + 1) + (k + 1) * k * l * d)) := by
              ring
          _ = st.active.card * (ℐ.card * (2 * l * Nat.log 2 (X.card + 1) + l * d +
                4 * (k + 1) * max 1 k * l * Nat.log 2 (X.card + 1) + (k + 1) * k * l * d)) := by
              rw [hcard_add]
          _ = n * (ℐ.card * (2 * l * Nat.log 2 (X.card + 1) + l * d +
                4 * (k + 1) * max 1 k * l * Nat.log 2 (X.card + 1) + (k + 1) * k * l * d)) := by
              rw [hcard]
    · rw [Finset.not_nonempty_iff_eq_empty] at hact
      have hres_eq : dynamicPeelLoop k α z i st = (fun _ ↦ 0, 0, 0) := by
        conv_lhs => unfold dynamicPeelLoop
        simp [hact]
      dsimp only
      rw [hres_eq, ← hcard, hact]
      exact ⟨fun _ ↦ le_rfl, fun x hx ↦ absurd hx (Finset.notMem_empty x),
        by simp, by simp, Nat.zero_le _⟩

/-- **Lemma 3.4 (`\label{lemma:sensitivity_full}`, Efficient Sensitivity Estimation)**:
For any `1 ≤ d`, `1 ≤ j`, `1 ≤ k`, `1 ≤ z`, `0 < δ`, and dataset `X ⊂ ℝ_?^d` of `j`-points,
there exists a strong `(j, k, d)`-family `ℐ` of size
`ℐ.card ≤ max 2 (familySampleCount j k d)` and
`l = max 1 (projectionVectorCount X.card k (δ / max 1 ℐ.card))` such that under `l` i.i.d.
standard Gaussian vectors per `I ∈ ℐ`, with failure probability at most `δ`, Algorithm 3
(`dynamicSensitivityAlgorithm`) produces `(σ, totalUpdates, totalFullOps)` satisfying:
1. `∀ x ∈ X, sensitivity k z X x ≤ σ x`;
2. `∑ x ∈ X, σ x ≤ α^z · (k + 1) · |ℐ| · (1 + ln (max 1 |X|))`, where
   `α = (1 + 16 √2 · k · √(ln (max 1 |X|))) · √d`;
3. `totalUpdates = 2 · |X|` and
   `totalFullOps ≤ 2 |X| |ℐ| (2 l log₂(|X|+1) + l d + 4 (k+1) k l log₂(|X|+1) + (k+1) k l d)`. -/
theorem lemma_sensitivity_full {d j k : ℕ} (hd : 1 ≤ d) (hj : 1 ≤ j) (hk : 1 ≤ k)
    {z δ : ℝ} (hz : 1 ≤ z) (hδ : 0 < δ)
    (X : Finset (MissingPoint d)) (hXJ : ∀ x ∈ X, IsJPoint j x) :
    let α : ℝ := (1 + 16 * Real.sqrt 2 * (k : ℝ) * Real.sqrt (Real.log (max 1 X.card : ℕ))) *
      Real.sqrt d
    ∃ (ℐ : Finset (Finset (Fin d))) (l : ℕ),
      IsStrongJKDFamily j k d ℐ ∧
      ℐ.card ≤ max 2 (familySampleCount j k d) ∧
      1 ≤ l ∧
      l = max 1 (projectionVectorCount X.card k (δ / (max 1 ℐ.card : ℕ))) ∧
      (Measure.pi fun I : ℐ ↦
          Measure.pi fun _ : Fin l ↦ stdGaussian (EuclideanSpace ℝ (Fin I.1.card)))
        {V | ¬ (let res := dynamicSensitivityAlgorithm V k α z X
          (∀ x ∈ X, sensitivity k z X x ≤ res.1 x) ∧
          (∑ x ∈ X, res.1 x ≤
            α ^ z * (((k + 1) * ℐ.card : ℕ) : ℝ) * (1 + Real.log (max 1 X.card : ℕ))) ∧
          res.2.1 = 2 * X.card ∧
          res.2.2 ≤ 2 * X.card * (ℐ.card * (2 * l * Nat.log 2 (X.card + 1) + l * d +
            4 * (k + 1) * k * l * Nat.log 2 (X.card + 1) + (k + 1) * k * l * d)))} ≤
        ENNReal.ofReal δ := by
  classical
  intro α
  obtain ⟨ℐ, l, hℐ, hℐ_card, hl1, hl_eq, hdyn⟩ :=
    lemma_dynamic_missing_kcenter hd hj hk hXJ le_rfl hδ
  refine ⟨ℐ, l, hℐ, hℐ_card, hl1, hl_eq, ?_⟩
  have hα_pos : 0 < α := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
    have hsqrt_d : 0 < Real.sqrt d := Real.sqrt_pos.2 hd_pos
    have h1 : 0 ≤ 16 * Real.sqrt 2 * (k : ℝ) * Real.sqrt (Real.log (max 1 X.card : ℕ)) := by
      positivity
    dsimp only [α]
    nlinarith
  refine (measure_mono ?_).trans hdyn
  intro V hfail hgood
  apply hfail
  set st0 := DynamicMissingKCenterState.init V
  set insOps : List (DynamicUpdateOp (MissingPoint d)) := X.toList.map fun x ↦ (true, x)
  set st1 := st0.applyUpdates insOps
  have hins_valid : ∀ op ∈ insOps, op.1 = true → op.2 ∈ X := by
    intro op hop _
    simp only [insOps, List.mem_map] at hop
    obtain ⟨x, hx, rfl⟩ := hop
    exact Finset.mem_toList.1 hx
  have hst1_act : st1.active = X := by
    have h := active_applyUpdates_insertList st0 X.toList
    have h0 : st0.active = ∅ := DynamicMissingKCenterState.active_init V
    simpa [st1, insOps, h0] using h
  have hreach1 : ∃ ops : List (DynamicUpdateOp (MissingPoint d)),
      (∀ op ∈ ops, op.1 = true → op.2 ∈ X) ∧
      st1 = (DynamicMissingKCenterState.init V).applyUpdates ops :=
    ⟨insOps, hins_valid, rfl⟩
  obtain ⟨hnn, hcost, hsum, hdel, hops_peel⟩ :=
    dynamicPeelLoop_spec hl1 hℐ hα_pos hz hXJ hgood 1 le_rfl st1 hreach1
  have hins_ops_le :
      DynamicMissingKCenterState.batchFullOps k st0 insOps ≤
        X.card * (ℐ.card * (2 * l * Nat.log 2 (X.card + 1) + l * d +
          4 * (k + 1) * max 1 k * l * Nat.log 2 (X.card + 1) + (k + 1) * k * l * d)) := by
    have h0sub : st0.active ⊆ X := by
      rw [show st0.active = ∅ from DynamicMissingKCenterState.active_init V]
      exact Finset.empty_subset X
    have h := batchFullOps_le k (DynamicMissingKCenterState.validInv_init V)
      h0sub le_rfl insOps hins_valid
    have hlen : insOps.length = X.card := by simp [insOps]
    rwa [hlen] at h
  have hres_eq : dynamicSensitivityAlgorithm V k α z X =
      ((dynamicPeelLoop k α z 1 st1).1,
       X.card + (dynamicPeelLoop k α z 1 st1).2.1,
       DynamicMissingKCenterState.batchFullOps k st0 insOps +
         (dynamicPeelLoop k α z 1 st1).2.2) := by
    unfold dynamicSensitivityAlgorithm
    rfl
  dsimp only
  rw [hres_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    refine (sensitivity_le_iff hx (hnn x)).2 fun C hC hpos ↦ ?_
    have hx1 : x ∈ st1.active := hst1_act.symm ▸ hx
    obtain ⟨r, hr1, hval, hcr⟩ := hcost x hx1 C hC
    rw [hst1_act] at hcr
    rw [hval]
    have hidx : 1 + r - 1 = r := by omega
    rw [hidx]
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
    have hαz_pos : 0 < α ^ z := Real.rpow_pos_of_pos hα_pos z
    rw [div_le_div_iff₀ hpos hr_pos]
    have h1 := mul_le_mul_of_nonneg_left hcr hαz_pos.le
    have h2 : α ^ z * ((r : ℝ) * (distToSet x C ^ z / α ^ z)) = distToSet x C ^ z * (r : ℝ) := by
      field_simp
    linarith
  · rw [hst1_act, Nat.sub_self, zero_add, harmonicReal_zero, sub_zero] at hsum
    have hharm_le : harmonicReal X.card ≤ 1 + Real.log (max 1 X.card : ℕ) := by
      by_cases hX0 : X.card = 0
      · rw [hX0, harmonicReal_zero]
        have : 0 ≤ Real.log (max 1 0 : ℕ) := by simp
        linarith
      · have hX1 : 1 ≤ X.card := Nat.pos_of_ne_zero hX0
        have hmax : max 1 X.card = X.card := max_eq_right hX1
        rw [hmax]
        exact harmonicReal_le_one_add_log hX1
    exact hsum.trans (mul_le_mul_of_nonneg_left hharm_le
      (mul_nonneg (Real.rpow_nonneg hα_pos.le z) (Nat.cast_nonneg _)))
  · dsimp only
    rw [hdel, hst1_act]
    omega
  · have hmaxk : max 1 k = k := max_eq_right hk
    rw [hmaxk] at hins_ops_le hops_peel
    rw [hst1_act] at hops_peel
    calc DynamicMissingKCenterState.batchFullOps k st0 insOps +
            (dynamicPeelLoop k α z 1 st1).2.2
        ≤ X.card * (ℐ.card * (2 * l * Nat.log 2 (X.card + 1) + l * d +
            4 * (k + 1) * k * l * Nat.log 2 (X.card + 1) + (k + 1) * k * l * d)) +
          X.card * (ℐ.card * (2 * l * Nat.log 2 (X.card + 1) + l * d +
            4 * (k + 1) * k * l * Nat.log 2 (X.card + 1) + (k + 1) * k * l * d)) :=
          Nat.add_le_add hins_ops_le hops_peel
      _ = 2 * X.card * (ℐ.card * (2 * l * Nat.log 2 (X.card + 1) + l * d +
            4 * (k + 1) * k * l * Nat.log 2 (X.card + 1) + (k + 1) * k * l * d)) := by ring

end Papers.arxiv_2106_16112
