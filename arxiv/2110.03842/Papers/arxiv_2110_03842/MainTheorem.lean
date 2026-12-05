module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Guan-Ru Yu,
"A Short Note on the Exact Counting of Tree-Child Networks", arXiv:2110.03842 (v1),
https://arxiv.org/abs/2110.03842. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import «Papers».arxiv_2110_03842.RightInverse
public import «Papers».arxiv_2110_03842.LeftInverse
public import «Papers».arxiv_2110_03842.WordEnumeration
public import «Papers».arxiv_2110_03842.CentralLimit

/-!
# Main Results of Fuchs--Liu--Yu (`arXiv:2110.03842v1`)

This module assembles the headline theorems and corollaries of Michael Fuchs, Hexuan Liu, and
Guan-Ru Yu, *"A Short Note on the Exact Counting of Tree-Child Networks"* (`arXiv:2110.03842v1`),
under standard Lean axioms:

1. **Theorem 1 (`oneComponentTreeChildNetworkEquiv`, `card_oneComponentTreeChildNetwork`)**:
   For $0 \le k < n$, there is an explicit bijection
   $$\mathcal{OTC}_{n, k} \simeq \mathcal{H}_{n - 1, k} \times \{1, \dots, n\}^{\underline{k}},$$
   and consequently for all $n \ge 1$ and $k \in \mathbb{N}$,
   $$|\mathcal{OTC}_{n, k}| = \frac{n!}{(n - k)!} |\mathcal{H}_{n - 1, k}|.$$
2. **Corollary 1 (`card_oneComponentTreeChildNetwork_eq`)**:
   Combining Theorem 1 with Lemma 2 (`card_hWord`), for all $n \ge 1$ and $k \in \mathbb{N}$,
   $$|\mathcal{OTC}_{n, k}| = \frac{n!}{(n - k)!} \binom{n - 1}{k} (2n - 3)!!,$$
   recovering the Cardona--Zhang counting formula bijectively.
3. **Theorem 2 (`tendstoInDistribution_standardized_randomReticulationCount`)**:
   Let $R_n$ be the number of reticulation nodes of a one-component tree-child network chosen
   uniformly at random from all one-component tree-child networks with $n$ leaves.
   As $n \to \infty$,
   $$\frac{R_n - \mathbb{E}(R_n)}{\sqrt{\mathrm{Var}(R_n)}} \xrightarrow{d} \mathcal{N}(0, 1).$$
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Nat Topology

namespace Papers.arxiv_2110_03842

/-! ### Theorem 1: Bijection and Exact Counting Formula -/

/-- **Theorem 1 of `arXiv:2110.03842v1` (bijection)**: for $0 \le k < n$, there is an explicit
bijection between isomorphism classes of one-component tree-child networks
`OneComponentTreeChildNetwork n k` ($\mathcal{OTC}_{n, k}$) and
`HWord (n - 1) k × KTuple n k` ($\mathcal{H}_{n - 1, k} \times \{1, \dots, n\}^{\underline{k}}$). -/
@[expose] noncomputable def oneComponentTreeChildNetworkEquiv {n k : ℕ} (hk : k < n) :
    OneComponentTreeChildNetwork n k ≃ HWord (n - 1) k × KTuple n k where
  toFun := forwardMap
  invFun := inverseMap hk
  left_inv := inverseMap_forwardMap hk
  right_inv := forwardMap_inverseMap hk

/-- Evaluation of `oneComponentTreeChildNetworkEquiv` in the forward direction. -/
@[simp, grind =]
theorem oneComponentTreeChildNetworkEquiv_apply {n k : ℕ} (hk : k < n)
    (N : OneComponentTreeChildNetwork n k) :
    oneComponentTreeChildNetworkEquiv hk N = forwardMap N :=
  rfl

/-- Evaluation of `(oneComponentTreeChildNetworkEquiv hk).symm` in the inverse direction. -/
@[simp, grind =]
theorem oneComponentTreeChildNetworkEquiv_symm_apply {n k : ℕ} (hk : k < n)
    (p : HWord (n - 1) k × KTuple n k) :
    (oneComponentTreeChildNetworkEquiv hk).symm p = inverseMap hk p :=
  rfl

/-- **Theorem 1 of `arXiv:2110.03842v1` (cardinality formula)**: for all $n \ge 1$ and
$k \in \mathbb{N}$,
$$|\mathcal{OTC}_{n, k}| = \frac{n!}{(n - k)!} |\mathcal{H}_{n - 1, k}|.$$
For $k < n$ this follows directly from `oneComponentTreeChildNetworkEquiv`, while for $n \le k$
both sides equal $0$. -/
theorem card_oneComponentTreeChildNetwork {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Fintype.card (OneComponentTreeChildNetwork n k) =
      n.descFactorial k * Fintype.card (HWord (n - 1) k) := by
  by_cases hk : k < n
  · rw [Fintype.card_congr (oneComponentTreeChildNetworkEquiv hk), Fintype.card_prod,
      card_kTuple, mul_comm]
  · have : IsEmpty (OneComponentTreeChildNetwork n k) :=
      OneComponentTreeChildNetwork.isEmpty_of_le (by omega)
    rw [Fintype.card_eq_zero]
    by_cases hlt : n < k
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, zero_mul]
    · have : IsEmpty (HWord (n - 1) k) := ⟨fun w ↦ by have := w.2.1.le; omega⟩
      rw [Fintype.card_eq_zero, mul_zero]

/-! ### Corollary 1: Closed-Form Enumeration of $\mathcal{OTC}_{n, k}$ -/

/-- **Corollary 1 of `arXiv:2110.03842v1`**: for all $n \ge 1$ and $k \in \mathbb{N}$, the number of
one-component tree-child networks with $n$ leaves and $k$ reticulation nodes equals
$$|\mathcal{OTC}_{n, k}| = \frac{n!}{(n - k)!} \binom{n - 1}{k} (2n - 3)!!$$ -/
theorem card_oneComponentTreeChildNetwork_eq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Fintype.card (OneComponentTreeChildNetwork n k) =
      n.descFactorial k * (n - 1).choose k * (2 * n - 3)‼ := by
  rw [card_oneComponentTreeChildNetwork hn, descFactorial_mul_card_hWord_pred hn]

/-- **Corollary 1 of `arXiv:2110.03842v1`** in the non-empty range $0 \le k < n$. -/
theorem card_oneComponentTreeChildNetwork_eq_of_lt {n k : ℕ} (hk : k < n) :
    Fintype.card (OneComponentTreeChildNetwork n k) =
      n.descFactorial k * (n - 1).choose k * (2 * n - 3)‼ :=
  card_oneComponentTreeChildNetwork_eq (by omega) k

/-- Unconditional identity relating the total number of one-component tree-child networks on $n$
leaves ($n \ge 1$) to the generating polynomial `otcGenPoly n` evaluated at $1$:
$$|\mathcal{OTC}_n| = (2n - 3)!! \, P_n(1).$$ -/
theorem card_oneComponentTreeChildNetworkWithLeaves_eq_doubleFactorial_mul_eval_one
    {n : ℕ} (hn : 1 ≤ n) :
    (Fintype.card (OneComponentTreeChildNetworkWithLeaves n) : ℝ) =
      ((2 * n - 3)‼ : ℝ) * (otcGenPoly n).eval 1 :=
  card_oneComponentTreeChildNetworkWithLeaves_cast_eq fun k _ ↦
    card_oneComponentTreeChildNetwork_eq hn k

/-! ### Theorem 2: Asymptotic Normality of the Reticulation Count $R_n$ -/

/-- For every $n \ge 1$, `uniformOTCMeasure n` is a probability measure. -/
instance instIsProbabilityMeasureUniformOTCMeasurePos (n : {n : ℕ // 1 ≤ n}) :
    IsProbabilityMeasure (uniformOTCMeasure n.1) :=
  isProbabilityMeasure_uniformOTCMeasure_of_card_eq n.2 fun k _ ↦
    card_oneComponentTreeChildNetwork_eq n.2 k

/-- For every $n \in \mathbb{N}$, `uniformOTCMeasure (n + 1)` is a probability measure. -/
instance instIsProbabilityMeasureUniformOTCMeasureSucc (n : ℕ) :
    IsProbabilityMeasure (uniformOTCMeasure (n + 1)) :=
  instIsProbabilityMeasureUniformOTCMeasurePos ⟨n + 1, Nat.succ_pos n⟩

/-- For every $n \ge 2$, the variance $\mathrm{Var}(R_n)$ of `randomReticulationCount` under
`uniformOTCMeasure n` is strictly positive, guarding the standardization denominator of
Theorem 2. -/
theorem variance_randomReticulationCount_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < variance randomReticulationCount (uniformOTCMeasure n) := by
  rw [variance_randomReticulationCount_eq_polyVariance (by omega) fun k _ ↦
    card_oneComponentTreeChildNetwork_eq (by omega) k]
  have hsqrt : 0 < Real.sqrt (n : ℝ) / 27 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    positivity
  exact lt_of_lt_of_le hsqrt (div_mul_sqrt_le_polyVariance_otcGenPoly hn)

/-- **Theorem 2 of `arXiv:2110.03842v1` (sequential index $n + 1$)**: let $R_{n + 1}$ be the number
of reticulation nodes of a one-component tree-child network chosen uniformly at random from all
one-component tree-child networks with $n + 1$ leaves. Then as $n \to \infty$,
$$\frac{R_{n + 1} - \mathbb{E}(R_{n + 1})}{\sqrt{\mathrm{Var}(R_{n + 1})}}
  \xrightarrow{d} \mathcal{N}(0, 1).$$ -/
theorem tendstoInDistribution_standardized_randomReticulationCount :
    TendstoInDistribution
      (fun n (N : OneComponentTreeChildNetworkWithLeaves (n + 1)) ↦
        (randomReticulationCount N -
            ∫ M, randomReticulationCount M ∂(uniformOTCMeasure (n + 1))) /
          √(variance randomReticulationCount (uniformOTCMeasure (n + 1))))
      atTop id (fun n ↦ uniformOTCMeasure (n + 1)) (gaussianReal 0 1) where
  forall_aemeasurable _ := Measurable.of_discrete.aemeasurable
  aemeasurable_limit := tendstoInDistribution_otcGenPoly_succ.aemeasurable_limit
  tendsto :=
    tendstoInDistribution_otcGenPoly_succ.tendsto.congr fun n ↦
      Subtype.ext
        (map_standardized_randomReticulationCount_eq (Nat.succ_pos n) fun k _ ↦
          card_oneComponentTreeChildNetwork_eq (Nat.succ_pos n) k).symm

/-- **Theorem 2 of `arXiv:2110.03842v1` (filter over $\{n \in \mathbb{N} \mid 1 \le n\}$)**:
as $n \to \infty$ along $n \ge 1$, the standardized random reticulation count
$(R_n - \mathbb{E}(R_n)) / \sqrt{\mathrm{Var}(R_n)}$ under `uniformOTCMeasure n` converges in
distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_standardized_randomReticulationCount_pos :
    TendstoInDistribution
      (fun (n : {n : ℕ // 1 ≤ n}) ↦ fun (N : OneComponentTreeChildNetworkWithLeaves n.1) ↦
        (randomReticulationCount N -
            ∫ M, randomReticulationCount M ∂(uniformOTCMeasure n.1)) /
          √(variance randomReticulationCount (uniformOTCMeasure n.1)))
      atTop id (fun n : {n : ℕ // 1 ≤ n} ↦ uniformOTCMeasure n.1) (gaussianReal 0 1) where
  forall_aemeasurable _ := Measurable.of_discrete.aemeasurable
  aemeasurable_limit := tendstoInDistribution_otcGenPoly_succ.aemeasurable_limit
  tendsto := by
    have hsub : Tendsto (fun m : {n : ℕ // 1 ≤ n} ↦ m.1 - 1) atTop atTop := by
      rw [tendsto_atTop]
      intro b
      refine eventually_atTop.mpr ⟨⟨b + 1, by omega⟩, fun m hm ↦ ?_⟩
      have hle : b + 1 ≤ m.1 := hm
      omega
    refine (tendstoInDistribution_standardized_randomReticulationCount.tendsto.comp hsub).congr
      fun m ↦ ?_
    rcases m with ⟨_ | k, hm1⟩
    · omega
    · rfl

end Papers.arxiv_2110_03842
