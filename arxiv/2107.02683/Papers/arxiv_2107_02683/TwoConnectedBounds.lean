module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mindaugas Bloznelis, Joona Karjalainen,
   Lasse Leskelä, "Normal and stable approximation to subgraph counts in superpositions of
   Bernoulli random graphs", arXiv:2107.02683, https://arxiv.org/abs/2107.02683, DOI:
   https://doi.org/10.1017/jpr.2023.48. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02683.TwoConnectedComponents

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Polychromatic Coloring Bounds for 2-Connected Graphs

Truncated mixed-moment asymptotics (`\eqref{fact_1}`), descending-factorial ratio bounds,
canonical-copy polychromatic expectation expansions, and asymptotic upper bounds (`Lemma 1`) for
`2`-vertex-connected subgraphs in superpositions of Bernoulli random
graphs.

All results are proved under standard Lean axioms.

## Main declarations

- `tendsto_integral_min_rpow_mul_div_rpow_zero`, `isLittleO_integral_min_rpow_mul`,
  `tendsto_integral_min_rpow_mul_div_rpow_zero_nat`
- `descFactorial_div_descFactorial_le_rpow_div`
- `expectedPolyColorings_eq_sum_canonicalCopy`, `sum_classEdgeCount_eq_ncard`,
  `classVertCount_le_card`
- `tendsto_expectedPolyColorings_mul_rpow_zero_of_isTwoConnected`,
  `isLittleO_expectedPolyColorings_of_isTwoConnected`,
  `isLittleO_expectedPolyColorings_normal_of_isTwoConnected`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.02683`), Section 2.2
(`\eqref{fact_1}`, `\eqref{2021-06-28+6}`, `\eqref{2021-06-29}`, and `Lemma \ref{two_connected}`).

## Formalization Notes

None.
-/

public section

open Asymptotics Filter MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval
open scoped BigOperators Finset Topology

namespace Papers.arxiv_2107_02683

/-! ### 1. Truncated Mixed-Moment Asymptotic -/

section TruncatedMoments

private lemma norm_min_rpow_mul_div_rpow_le {x n : ℕ} (hn : 1 ≤ n) {s τ : ℝ}
    (hs : 0 ≤ s) (hτ : 0 < τ) :
    ‖((min x n : ℕ) : ℝ) ^ (s + τ)‖ / (n : ℝ) ^ τ ≤ (x : ℝ) ^ s := by
  have h1 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm0 : 0 ≤ ((min x n : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hm0 _)]
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [Nat.zero_min, Nat.cast_zero, Real.zero_rpow (add_pos_of_nonneg_of_pos hs hτ).ne',
      zero_div]
    exact Real.rpow_nonneg le_rfl s
  · have hx0 : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx
    rw [div_le_iff₀ (Real.rpow_pos_of_pos h1 τ)]
    by_cases hxn : x ≤ n
    · rw [Nat.min_eq_left hxn, Real.rpow_add hx0]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg x) (Nat.cast_le.mpr hxn) hτ.le)
        (Real.rpow_nonneg hx0.le s)
    · have hnx : n ≤ x := (Nat.lt_of_not_ge hxn).le
      rw [Nat.min_eq_right hnx, Real.rpow_add h1]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (Nat.cast_nonneg n) (Nat.cast_le.mpr hnx) hs)
        (Real.rpow_nonneg h1.le τ)

/-- Truncated mixed-moment decay `\eqref{fact_1}` (for real exponents `0 ≤ t`, `0 < τ`, and
`0 ≤ s + τ`, including `s ≤ 0`): if `0 ≤ s → E[X^s Q^t] < ∞`, then
`E[(min(X, n))^{s+τ} Q^t] / n^τ → 0`. -/
theorem tendsto_integral_min_rpow_mul_div_rpow_zero {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval}
    (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) {s t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 < τ)
    (hsτ : 0 ≤ s + τ)
    (hInt : 0 ≤ s → Integrable (fun ω₀ ↦ (X ω₀ : ℝ) ^ s * (Q ω₀ : ℝ) ^ t) P₀) :
    Tendsto (fun n : ℕ ↦
      (∫ ω₀, ((min (X ω₀) n : ℕ) : ℝ) ^ (s + τ) * (Q ω₀ : ℝ) ^ t ∂P₀) / (n : ℝ) ^ τ)
      atTop (𝓝 0) := by
  have hX : Measurable X := measurable_fst.comp hXQ
  have hQ : Measurable Q := measurable_snd.comp hXQ
  by_cases hs : 0 ≤ s
  · have hbound := hInt hs
    let f : ℕ → Ω₀ → ℝ := fun n ω₀ ↦
      ((min (X ω₀) n : ℕ) : ℝ) ^ (s + τ) * (Q ω₀ : ℝ) ^ t / (n : ℝ) ^ τ
    have hconv : (fun n : ℕ ↦
        (∫ ω₀, ((min (X ω₀) n : ℕ) : ℝ) ^ (s + τ) * (Q ω₀ : ℝ) ^ t ∂P₀) / (n : ℝ) ^ τ) =
        fun n ↦ ∫ ω₀, f n ω₀ ∂P₀ := by
      ext n; simp [f, integral_div]
    rw [hconv, show (0 : ℝ) = ∫ _ : Ω₀, (0 : ℝ) ∂P₀ by simp]
    refine tendsto_integral_of_dominated_convergence
      (fun ω₀ ↦ (X ω₀ : ℝ) ^ s * (Q ω₀ : ℝ) ^ t + 1) ?_ (hbound.add (integrable_const 1)) ?_ ?_
    · intro n
      exact ((((measurable_of_countable _).comp (hX.min measurable_const)).pow_const _).mul
        ((hQ.subtype_coe).pow_const t) |>.div_const _).aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun ω₀ ↦ ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [f, Nat.cast_zero, Real.zero_rpow hτ.ne', div_zero, norm_zero]
        exact add_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) s)
          (Real.rpow_nonneg (Q ω₀).2.1 t)) zero_le_one
      · have hqnn : 0 ≤ (Q ω₀ : ℝ) ^ t := Real.rpow_nonneg (Q ω₀).2.1 t
        have hmain := norm_min_rpow_mul_div_rpow_le (x := X ω₀) hn hs hτ
        have hnorm : ‖f n ω₀‖ =
            (‖((min (X ω₀) n : ℕ) : ℝ) ^ (s + τ)‖ / (n : ℝ) ^ τ) * (Q ω₀ : ℝ) ^ t := by
          simp only [f, Real.norm_eq_abs, abs_div, abs_mul,
            abs_of_nonneg hqnn,
            abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
          ring
        rw [hnorm]
        exact (mul_le_mul_of_nonneg_right hmain hqnn).trans (le_add_of_le_of_nonneg le_rfl
          zero_le_one)
    · refine ae_of_all _ fun ω₀ ↦ ?_
      have hpow_neg : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-τ)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hτ).comp tendsto_natCast_atTop_atTop
      have htend : Tendsto (fun n : ℕ ↦
          ((X ω₀ : ℝ) ^ (s + τ) * (Q ω₀ : ℝ) ^ t) * (n : ℝ) ^ (-τ)) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul hpow_neg
      refine htend.congr' ?_
      filter_upwards [eventually_ge_atTop (max (X ω₀) 1)] with n hn
      have hxn : X ω₀ ≤ n := (le_max_left _ _).trans hn
      have hn1 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right _ _).trans hn)
      simp only [f, Nat.min_eq_left hxn, div_eq_mul_inv, Real.rpow_neg hn1.le]
  · have hs_neg : s < 0 := lt_of_not_ge hs
    have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s) atTop (𝓝 0) := by
      have hcomp : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(-s))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (neg_pos.mpr hs_neg)).comp tendsto_natCast_atTop_atTop
      simpa only [neg_neg] using hcomp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
      (Filter.Eventually.of_forall fun n ↦ div_nonneg (integral_nonneg fun ω₀ ↦
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Q ω₀).2.1 t))
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hle : ∫ ω₀, ((min (X ω₀) n : ℕ) : ℝ) ^ (s + τ) * (Q ω₀ : ℝ) ^ t ∂P₀ ≤
        (n : ℝ) ^ (s + τ) := by
      have hint : Integrable (fun ω₀ ↦
          ((min (X ω₀) n : ℕ) : ℝ) ^ (s + τ) * (Q ω₀ : ℝ) ^ t) P₀ :=
        Integrable.of_bound ((((measurable_of_countable _).comp
          (hX.min measurable_const)).pow_const _).mul
          ((hQ.subtype_coe).pow_const t)).aestronglyMeasurable ((n : ℝ) ^ (s + τ))
          (ae_of_all _ fun ω₀ ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              (Real.rpow_nonneg (Q ω₀).2.1 t))]
            exact mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              (Real.rpow_le_one (Q ω₀).2.1 (Q ω₀).2.2 ht) |>.trans
              (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.min_le_right _ _))
                hsτ))
      calc ∫ ω₀, ((min (X ω₀) n : ℕ) : ℝ) ^ (s + τ) * (Q ω₀ : ℝ) ^ t ∂P₀
          ≤ ∫ _ : Ω₀, (n : ℝ) ^ (s + τ) ∂P₀ := by
            refine integral_mono hint (integrable_const _) fun ω₀ ↦ ?_
            exact (mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              (Real.rpow_le_one (Q ω₀).2.1 (Q ω₀).2.2 ht)).trans
              (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.min_le_right _ _))
                hsτ)
        _ = (n : ℝ) ^ (s + τ) := by simp
    calc (∫ ω₀, ((min (X ω₀) n : ℕ) : ℝ) ^ (s + τ) * (Q ω₀ : ℝ) ^ t ∂P₀) / (n : ℝ) ^ τ
        ≤ (n : ℝ) ^ (s + τ) / (n : ℝ) ^ τ :=
          div_le_div_of_nonneg_right hle (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ s := by rw [← Real.rpow_sub hn_pos, add_sub_cancel_right]

/-- Landau `=o` form of `\eqref{fact_1}` for real exponents `0 ≤ t`, `0 < τ`, and `0 ≤ s + τ`:
`E[(min(X, n))^{s+τ} Q^t] = o(n^τ)`. -/
theorem isLittleO_integral_min_rpow_mul {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval}
    (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) {s t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 < τ)
    (hsτ : 0 ≤ s + τ)
    (hInt : 0 ≤ s → Integrable (fun ω₀ ↦ (X ω₀ : ℝ) ^ s * (Q ω₀ : ℝ) ^ t) P₀) :
    (fun n : ℕ ↦ ∫ ω₀, ((min (X ω₀) n : ℕ) : ℝ) ^ (s + τ) * (Q ω₀ : ℝ) ^ t ∂P₀) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ τ :=
  Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [eventually_ge_atTop 1] with n hn h0
    exact False.elim ((Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) τ).ne' h0)) |>.mpr
    (tendsto_integral_min_rpow_mul_div_rpow_zero P₀ hXQ ht hτ hsτ hInt)

/-- Natural-number `Q`-exponent specialization of `tendsto_integral_min_rpow_mul_div_rpow_zero`. -/
theorem tendsto_integral_min_rpow_mul_div_rpow_zero_nat {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval}
    (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) {s τ : ℝ} (t : ℕ) (hτ : 0 < τ) (hsτ : 0 ≤ s + τ)
    (hInt : 0 ≤ s → Integrable (fun ω₀ ↦ (X ω₀ : ℝ) ^ s * (Q ω₀ : ℝ) ^ t) P₀) :
    Tendsto (fun n : ℕ ↦
      (∫ ω₀, ((min (X ω₀) n : ℕ) : ℝ) ^ (s + τ) * (Q ω₀ : ℝ) ^ t ∂P₀) / (n : ℝ) ^ τ)
      atTop (𝓝 0) := by
  simpa only [Real.rpow_natCast] using
    tendsto_integral_min_rpow_mul_div_rpow_zero P₀ hXQ (Nat.cast_nonneg t) hτ hsτ fun hs ↦ by
      simpa only [Real.rpow_natCast] using hInt hs

end TruncatedMoments

/-! ### 2. Descending Factorial Bound and Canonical-Copy Partition Expansion -/

section FactorialAndCanonicalCopy

/-- Ratio bound for descending factorials: `(x)_v / (n)_v ≤ (x / n)^v` whenever `x ≤ n` and
`v ≤ n`. -/
theorem descFactorial_div_descFactorial_le_rpow_div {x n v : ℕ} (hx : x ≤ n) (hv : v ≤ n) :
    ((x.descFactorial v : ℝ) / (n.descFactorial v : ℝ)) ≤ (x : ℝ) ^ v / (n : ℝ) ^ v := by
  induction v with
  | zero => simp
  | succ v ih =>
    by_cases hxv : v + 1 ≤ x
    · have hv_le : v ≤ n := Nat.le_of_succ_le hv
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos v) hv)
      have hnv_pos : (0 : ℝ) < (n : ℝ) - (v : ℝ) := by
        have h0 : (0 : ℝ) < ((n - v : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hv)
        rwa [Nat.cast_sub hv_le] at h0
      have hsub_cast_x : ((x - v : ℕ) : ℝ) = (x : ℝ) - (v : ℝ) := Nat.cast_sub (by omega)
      have hsub_cast_n : ((n - v : ℕ) : ℝ) = (n : ℝ) - (v : ℝ) := Nat.cast_sub hv_le
      have hstep : ((x - v : ℕ) : ℝ) / ((n - v : ℕ) : ℝ) ≤ (x : ℝ) / (n : ℝ) := by
        rw [hsub_cast_x, hsub_cast_n, div_le_div_iff₀ hnv_pos hn_pos]
        have hxn : (x : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hx
        have hxv_mul : (x : ℝ) * (v : ℝ) ≤ (n : ℝ) * (v : ℝ) :=
          mul_le_mul_of_nonneg_right hxn (Nat.cast_nonneg v)
        linarith
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_comm, pow_succ', pow_succ', mul_div_mul_comm]
      exact mul_le_mul hstep (ih hv_le)
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (div_nonneg (Nat.cast_nonneg x) (Nat.cast_nonneg n))
    · have hzero : x.descFactorial (v + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hxv)
      rw [hzero, Nat.cast_zero, zero_div]
      exact div_nonneg (pow_nonneg (Nat.cast_nonneg x) (v + 1))
        (pow_nonneg (Nat.cast_nonneg n) (v + 1))

private noncomputable def subgraphEdgeSetEquiv {n : ℕ}
    (H : (⊤ : SimpleGraph (Fin n)).Subgraph) : H.coe.edgeSet ≃ H.edgeSet :=
  (Equiv.Set.image (Sym2.map (Subtype.val : H.verts → Fin n)) H.coe.edgeSet
    (Sym2.map.injective Subtype.val_injective)).trans
    (Set.equivOfEq H.image_coe_edgeSet_coe)

private lemma mem_subgraphEdgeSetEquiv_iff {n : ℕ}
    (H : (⊤ : SimpleGraph (Fin n)).Subgraph) (v : H.verts) (y : H.coe.edgeSet) :
    v.1 ∈ (subgraphEdgeSetEquiv H y).1 ↔ v ∈ y.1 := by
  have heq : (subgraphEdgeSetEquiv H y).1 = Sym2.map Subtype.val y.1 := rfl
  rw [heq]
  simp only [Sym2.mem_map, Subtype.coe_inj, exists_eq_right]

private noncomputable def isoEdgeSetEquiv {n₁ n₂ : ℕ}
    {H₁ : (⊤ : SimpleGraph (Fin n₁)).Subgraph} {H₂ : (⊤ : SimpleGraph (Fin n₂)).Subgraph}
    (e : H₁.coe ≃g H₂.coe) :
    H₁.edgeSet ≃ H₂.edgeSet :=
  let eCoe : H₁.coe.edgeSet ≃ H₂.coe.edgeSet :=
    { toFun := fun y ↦ ⟨Sym2.map e y.1, by
        rcases y with ⟨y, hy⟩
        induction y using Sym2.ind with | _ a b => exact e.map_adj_iff.mpr hy⟩
      invFun := fun y ↦ ⟨Sym2.map e.symm y.1, by
        rcases y with ⟨y, hy⟩
        induction y using Sym2.ind with | _ a b => exact e.symm.map_adj_iff.mpr hy⟩
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by induction y using Sym2.ind; simp)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by induction y using Sym2.ind; simp) }
  (subgraphEdgeSetEquiv H₁).symm.trans (eCoe.trans (subgraphEdgeSetEquiv H₂))

private lemma mem_isoEdgeSetEquiv_iff {n₁ n₂ : ℕ}
    {H₁ : (⊤ : SimpleGraph (Fin n₁)).Subgraph} {H₂ : (⊤ : SimpleGraph (Fin n₂)).Subgraph}
    (e : H₁.coe ≃g H₂.coe) (v : H₁.verts) (x : H₁.edgeSet) :
    (e v).1 ∈ (isoEdgeSetEquiv e x).1 ↔ v.1 ∈ x.1 := by
  let y := (subgraphEdgeSetEquiv H₁).symm x
  have hx : subgraphEdgeSetEquiv H₁ y = x := (subgraphEdgeSetEquiv H₁).apply_symm_apply x
  have h1 : (e v).1 ∈ (isoEdgeSetEquiv e x).1 ↔ e v ∈ Sym2.map e y.1 :=
    mem_subgraphEdgeSetEquiv_iff H₂ (e v) _
  have h2 : e v ∈ Sym2.map e y.1 ↔ v ∈ y.1 := by simp
  exact h1.trans (h2.trans (hx ▸ (mem_subgraphEdgeSetEquiv_iff H₁ v y).symm))

private lemma iso_poly_sum_eq_across {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} {n₁ n₂ N m : ℕ}
    {H₁ : (⊤ : SimpleGraph (Fin n₁)).Subgraph} {H₂ : (⊤ : SimpleGraph (Fin n₂)).Subgraph}
    (e : H₁.coe ≃g H₂.coe) :
    (∑ s ∈ nontrivialEdgePartitions H₁.edgeSet,
        (m.descFactorial (quotientCard s) : ℝ) *
          ∏ q ∈ quotientClasses s,
            (N.descFactorial (classVertCount s q) : ℝ)⁻¹ *
              ∫ ω₀, ((min (X ω₀) N).descFactorial (classVertCount s q) : ℝ) *
                (Q ω₀ : ℝ) ^ (classEdgeCount s q) ∂P₀) =
      ∑ s ∈ nontrivialEdgePartitions H₂.edgeSet,
        (m.descFactorial (quotientCard s) : ℝ) *
          ∏ q ∈ quotientClasses s,
            (N.descFactorial (classVertCount s q) : ℝ)⁻¹ *
              ∫ ω₀, ((min (X ω₀) N).descFactorial (classVertCount s q) : ℝ) *
                (Q ω₀ : ℝ) ^ (classEdgeCount s q) ∂P₀ := by
  classical
  let eEdge := isoEdgeSetEquiv e
  let mapS : Setoid H₁.edgeSet ≃ Setoid H₂.edgeSet :=
    { toFun := fun s ↦ Setoid.comap eEdge.symm s
      invFun := fun s ↦ Setoid.comap eEdge s
      left_inv := fun s ↦ Setoid.ext fun a b ↦ by
        change s.r (eEdge.symm (eEdge a)) (eEdge.symm (eEdge b)) ↔ s.r a b; simp
      right_inv := fun s ↦ Setoid.ext fun a b ↦ by
        change s.r (eEdge (eEdge.symm a)) (eEdge (eEdge.symm b)) ↔ s.r a b; simp }
  refine Finset.sum_nbij' mapS mapS.symm ?_ ?_ (fun _ _ ↦ mapS.left_inv _)
    (fun _ _ ↦ mapS.right_inv _) ?_
  · intro s hs
    have hq : Quotient s ≃ Quotient (mapS s) :=
      Quotient.congr eEdge fun a b ↦ by
        change s.r a b ↔ s.r (eEdge.symm (eEdge a)) (eEdge.symm (eEdge b)); simp
    rw [mem_nontrivialEdgePartitions_iff] at hs ⊢; rwa [← Nat.card_congr hq]
  · intro s hs
    have hq : Quotient s ≃ Quotient (mapS.symm s) :=
      Quotient.congr eEdge.symm fun a b ↦ by
        change s.r a b ↔ s.r (eEdge (eEdge.symm a)) (eEdge (eEdge.symm b)); simp
    rw [mem_nontrivialEdgePartitions_iff] at hs ⊢; rwa [← Nat.card_congr hq]
  · intro s _
    let hq : Quotient s ≃ Quotient (mapS s) :=
      Quotient.congr eEdge fun a b ↦ by
        change s.r a b ↔ s.r (eEdge.symm (eEdge a)) (eEdge.symm (eEdge b)); simp
    have hq_mk (x : H₁.edgeSet) : hq (Quotient.mk s x) = Quotient.mk (mapS s) (eEdge x) := rfl
    rw [show quotientCard s = quotientCard (mapS s) from Nat.card_congr hq]; congr 1
    refine Finset.prod_nbij' (fun q ↦ hq q) (fun q ↦ hq.symm q)
      (fun _ _ ↦ by simp [quotientClasses_def]) (fun _ _ ↦ by simp [quotientClasses_def])
      (fun _ _ ↦ hq.symm_apply_apply _) (fun _ _ ↦ hq.apply_symm_apply _) fun q _ ↦ ?_
    have hce : classEdgeCount s q = classEdgeCount (mapS s) (hq q) := Nat.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ ⟨eEdge x, by rw [← hx, hq_mk]⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨eEdge.symm y,
          hq.injective (by rw [hq_mk, eEdge.apply_symm_apply, hy])⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (eEdge.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (eEdge.apply_symm_apply y) }
    have hcv : classVertCount s q = classVertCount (mapS s) (hq q) := Nat.card_congr
      { toFun := fun v ↦
          ⟨(e ⟨v.1, by obtain ⟨x, _, hv⟩ := v.2; exact H₁.mem_verts_of_mem_edge x.2 hv⟩).1, by
            obtain ⟨x, hx, hv⟩ := v.2
            exact ⟨eEdge x, by rw [← hx, hq_mk],
              (mem_isoEdgeSetEquiv_iff e ⟨v.1, H₁.mem_verts_of_mem_edge x.2 hv⟩ x).mpr hv⟩⟩
        invFun := fun w ↦
          ⟨(e.symm ⟨w.1, by obtain ⟨y, _, hw⟩ := w.2; exact H₂.mem_verts_of_mem_edge y.2 hw⟩).1, by
            obtain ⟨y, hy, hw⟩ := w.2
            refine ⟨eEdge.symm y, hq.injective (by rw [hq_mk, eEdge.apply_symm_apply, hy]), ?_⟩
            have hw' : (e (e.symm ⟨w.1, H₂.mem_verts_of_mem_edge y.2 hw⟩)).1 ∈
                (isoEdgeSetEquiv e (eEdge.symm y)).1 := by
              simpa [eEdge, e.apply_symm_apply] using hw
            exact (mem_isoEdgeSetEquiv_iff e
              (e.symm ⟨w.1, H₂.mem_verts_of_mem_edge y.2 hw⟩) (eEdge.symm y)).mp hw'⟩
        left_inv := fun v ↦ Subtype.ext (by simp)
        right_inv := fun w ↦ Subtype.ext (by simp) }
    rw [hce, hcv]

/-- Fixed-size canonical-copy expansion of `expectedPolyColorings F X Q n m P₀`:
transporting the partition sum from `canonicalCopy F n hn` to the fixed copy
`canonicalCopy F (Fintype.card W) le_rfl` makes the outer sum and class invariants independent of
`n`. -/
theorem expectedPolyColorings_eq_sum_canonicalCopy {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {n : ℕ} (hn : Fintype.card W ≤ n) (m : ℕ) :
    expectedPolyColorings F X Q n m P₀ =
      ∑ s ∈ nontrivialEdgePartitions (canonicalCopy F (Fintype.card W) le_rfl).edgeSet,
        (m.descFactorial (quotientCard s) : ℝ) *
          ∏ q ∈ quotientClasses s,
            (n.descFactorial (classVertCount s q) : ℝ)⁻¹ *
              ∫ ω₀, ((min (X ω₀) n).descFactorial (classVertCount s q) : ℝ) *
                (Q ω₀ : ℝ) ^ (classEdgeCount s q) ∂P₀ := by
  rw [expectedPolyColorings_eq_sum P₀ F hXQ hn m]
  exact iso_poly_sum_eq_across P₀
    ((canonicalCopy_iso F n hn).some.symm.trans (canonicalCopy_iso F (Fintype.card W) le_rfl).some)

/-- For any edge partition `s` of `canonicalCopy F (Fintype.card W) le_rfl`, the class edge counts
sum to `e_F = F.edgeSet.ncard`. -/
theorem sum_classEdgeCount_eq_ncard {W : Type*} [Fintype W] {F : SimpleGraph W}
    (s : Setoid (canonicalCopy F (Fintype.card W) le_rfl).edgeSet) :
    ∑ q ∈ quotientClasses s, classEdgeCount s q = F.edgeSet.ncard := by
  classical
  let H₀ := canonicalCopy F (Fintype.card W) le_rfl
  let _ : Fintype H₀.edgeSet := Fintype.ofFinite H₀.edgeSet
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun e : H₀.edgeSet ↦ Quotient.mk s e)
    (s := (Finset.univ : Finset H₀.edgeSet))
    (t := quotientClasses s)
    (fun e _ ↦ by simp [quotientClasses_def])
  have hsum_eq : ∑ q ∈ quotientClasses s, classEdgeCount s q = Fintype.card H₀.edgeSet := by
    rw [Finset.card_univ] at hfib
    rw [hfib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [classEdgeCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have eIso : F ≃g H₀.coe := (canonicalCopy_iso F (Fintype.card W) le_rfl).some
  let eEdge : F.edgeSet ≃ H₀.coe.edgeSet :=
    { toFun := fun y ↦ ⟨Sym2.map eIso y.1, by
        rcases y with ⟨y, hy⟩
        induction y using Sym2.ind with | _ a b => exact eIso.map_adj_iff.mpr hy⟩
      invFun := fun y ↦ ⟨Sym2.map eIso.symm y.1, by
        rcases y with ⟨y, hy⟩
        induction y using Sym2.ind with | _ a b => exact eIso.symm.map_adj_iff.mpr hy⟩
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by induction y using Sym2.ind; simp)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by induction y using Sym2.ind; simp) }
  have hcard_eq : F.edgeSet.ncard = Fintype.card H₀.edgeSet := by
    rw [← Nat.card_coe_set_eq]
    exact (Nat.card_congr (eEdge.trans (subgraphEdgeSetEquiv H₀))).trans Nat.card_eq_fintype_card
  exact hsum_eq.trans hcard_eq.symm

/-- Each color class `q` in `canonicalCopy F (Fintype.card W) le_rfl` touches at most `v_F`
vertices. -/
theorem classVertCount_le_card {W : Type*} [Fintype W] {F : SimpleGraph W}
    (s : Setoid (canonicalCopy F (Fintype.card W) le_rfl).edgeSet) (q : Quotient s) :
    classVertCount s q ≤ Fintype.card W := by
  classical
  rw [classVertCount_def, Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_le _).trans (by simp)

end FactorialAndCanonicalCopy

/-! ### 3. Lemma 1: `h_F` Bound for 2-Connected Subgraphs -/

section LemmaTwoConnected

private lemma tendsto_finset_sum_zero {ι : Type*} (S : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ S, f i k) atTop (𝓝 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have h1 := hf a (Finset.mem_insert_self a S)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

private lemma tendsto_finset_prod_zero {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    {f : ι → ℕ → ℝ} (hf : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∏ i ∈ S, f i k) atTop (𝓝 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hS)
  | insert a S ha ih =>
    have h1 := hf a (Finset.mem_insert_self a S)
    by_cases hS' : S.Nonempty
    · have h2 := ih hS' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simpa [Finset.prod_insert ha] using h1.mul h2
    · rw [Finset.not_nonempty_iff_eq_empty] at hS'
      subst hS'
      simpa using h1

private lemma tendsto_partitionTerm_zero {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {F : SimpleGraph W} (hF : F.IsVertexConnected 2)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {m n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {C : ℝ} (hC : 0 < C) (hm_le : ∀ᶠ k in atTop, (m k : ℝ) ≤ C * (n k : ℝ))
    {α : ℝ} (hα : 0 < α)
    (hMom : ∀ s ∈ Finset.Icc 1 (Fintype.card W - 1),
      Integrable (fun ω₀ ↦
        (X ω₀ : ℝ) ^ (1 + (s : ℝ) * (1 - 1 / (α * (F.edgeSet.ncard : ℝ)))) *
          (Q ω₀ : ℝ) ^ s) P₀)
    (s : Setoid (canonicalCopy F (Fintype.card W) le_rfl).edgeSet)
    (hs : s ∈ nontrivialEdgePartitions (canonicalCopy F (Fintype.card W) le_rfl).edgeSet) :
    Tendsto (fun k : ℕ ↦
      (n k : ℝ) ^ ((Fintype.card W : ℝ) - 1 / α) *
        ((m k).descFactorial (quotientCard s) : ℝ) *
          ∏ q ∈ quotientClasses s,
            ((n k).descFactorial (classVertCount s q) : ℝ)⁻¹ *
              ∫ ω₀, (((min (X ω₀) (n k)).descFactorial (classVertCount s q) : ℝ) *
                (Q ω₀ : ℝ) ^ (classEdgeCount s q)) ∂P₀)
      atTop (𝓝 0) := by
  classical
  have hX : Measurable X := measurable_fst.comp hXQ
  have hQ : Measurable Q := measurable_snd.comp hXQ
  let H₀ := canonicalCopy F (Fintype.card W) le_rfl
  have e₀ : F ≃g H₀.coe := (canonicalCopy_iso F (Fintype.card W) le_rfl).some
  have hH₀ : H₀.coe.IsVertexConnected 2 := (e₀.isVertexConnected_iff).mpr hF
  have hH₀_verts : Nat.card H₀.verts = Fintype.card W :=
    (Nat.card_congr e₀.toEquiv.symm).trans Nat.card_eq_fintype_card
  have hvF3 : 3 ≤ Fintype.card W := by
    have := hF.add_one_le_natCard; rwa [Nat.card_eq_fintype_card] at this
  have heF3 : 3 ≤ F.edgeSet.ncard :=
    hvF3.trans (card_le_ncard_edgeSet_of_isTwoConnected hF)
  have heF_pos : (0 : ℝ) < (F.edgeSet.ncard : ℝ) := Nat.cast_pos.mpr (by omega)
  let r : ℕ := quotientCard s
  let v : Quotient s → ℕ := fun q ↦ classVertCount s q
  let b : Quotient s → ℕ := fun q ↦ classEdgeCount s q
  let ρ : Quotient s → ℕ := fun q ↦ classComponentCount s q
  let t : Quotient s → ℕ := fun q ↦ v q - ρ q
  have h2r : 2 ≤ r := (mem_nontrivialEdgePartitions_iff s).mp hs
  have hr_card : #(quotientClasses s) = r := by
    rw [quotientClasses_def]
    exact (@Finset.card_univ _ (Fintype.ofFinite (Quotient s))).trans
      (@Nat.card_eq_fintype_card _ (Fintype.ofFinite (Quotient s))).symm
  have hq_ne : (quotientClasses s).Nonempty := by
    rw [← Finset.card_pos, hr_card]; omega
  have hsum_b : ∑ q ∈ quotientClasses s, b q = F.edgeSet.ncard :=
    sum_classEdgeCount_eq_ncard s
  have hsum_ρ_v : Fintype.card W + ∑ q ∈ quotientClasses s, ρ q ≤
      ∑ q ∈ quotientClasses s, v q := by
    have h0 := card_verts_add_sum_componentCount_le_sum_classVertCount hH₀ s hs
    rwa [hH₀_verts] at h0
  have hq_props : ∀ q ∈ quotientClasses s,
      1 ≤ ρ q ∧ t q ≤ b q ∧ 2 * ρ q ≤ v q ∧
        t q ∈ Finset.Icc 1 (Fintype.card W - 1) := by
    intro q _
    obtain ⟨h1, h2, h3, h4⟩ := classComponentCount_bounds s q
    have hv_le : v q ≤ Fintype.card W := classVertCount_le_card s q
    dsimp only [t, v, ρ] at hv_le ⊢
    refine ⟨h1, h2, h3, Finset.mem_Icc.mpr ⟨h4, by omega⟩⟩
  let g : Quotient s → ℕ → ℝ := fun q k ↦
    (n k : ℝ) ^ (1 - (ρ q : ℝ) - (b q : ℝ) / (α * (F.edgeSet.ncard : ℝ))) *
      ((n k : ℝ) ^ (v q) *
        (((n k).descFactorial (v q) : ℝ)⁻¹ *
          ∫ ω₀, (((min (X ω₀) (n k)).descFactorial (v q) : ℝ) *
            (Q ω₀ : ℝ) ^ (b q)) ∂P₀))
  have hdom : ∀ᶠ k in atTop,
      ‖(n k : ℝ) ^ ((Fintype.card W : ℝ) - 1 / α) *
        ((m k).descFactorial r : ℝ) *
          ∏ q ∈ quotientClasses s,
            ((n k).descFactorial (v q) : ℝ)⁻¹ *
              ∫ ω₀, (((min (X ω₀) (n k)).descFactorial (v q) : ℝ) *
                (Q ω₀ : ℝ) ^ (b q)) ∂P₀‖ ≤
        C ^ r * ∏ q ∈ quotientClasses s, g q k := by
    filter_upwards [hn.eventually_ge_atTop (max (Fintype.card W) 1), hm_le] with k hnk hmk
    have hnk_pos : (0 : ℝ) < (n k : ℝ) :=
      Nat.cast_pos.mpr ((le_max_right _ _).trans hnk)
    have hnk_ge1 : (1 : ℝ) ≤ (n k : ℝ) := by exact_mod_cast (le_max_right _ _).trans hnk
    have hprod_nn : 0 ≤ ∏ q ∈ quotientClasses s,
        ((n k).descFactorial (v q) : ℝ)⁻¹ *
          ∫ ω₀, (((min (X ω₀) (n k)).descFactorial (v q) : ℝ) *
            (Q ω₀ : ℝ) ^ (b q)) ∂P₀ :=
      Finset.prod_nonneg fun q _ ↦
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (integral_nonneg fun ω₀ ↦
            mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Q ω₀).2.1 _))
    rw [Real.norm_of_nonneg (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hnk_pos.le _) (Nat.cast_nonneg _)) hprod_nn)]
    have hm_bound : ((m k).descFactorial r : ℝ) ≤ C ^ r * (n k : ℝ) ^ r := by
      have h1 : ((m k).descFactorial r : ℝ) ≤ (m k : ℝ) ^ r := by
        exact_mod_cast Nat.descFactorial_le_pow (m k) r
      exact h1.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hmk r).trans_eq (mul_pow C _ r))
    have hsum_b_real : (∑ q ∈ quotientClasses s, (b q : ℝ)) / (α * (F.edgeSet.ncard : ℝ)) =
        1 / α := by
      have : ∑ q ∈ quotientClasses s, (b q : ℝ) = (F.edgeSet.ncard : ℝ) := by
        exact_mod_cast hsum_b
      rw [this]
      field_simp [hα.ne', heF_pos.ne']
    have hexp_le : (Fintype.card W : ℝ) - 1 / α + (r : ℝ) ≤
        ∑ q ∈ quotientClasses s,
          (1 - (ρ q : ℝ) - (b q : ℝ) / (α * (F.edgeSet.ncard : ℝ)) + (v q : ℝ)) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, hr_card, nsmul_eq_mul, mul_one, ← Finset.sum_div, hsum_b_real]
      have hsum_cast : (Fintype.card W : ℝ) + ∑ q ∈ quotientClasses s, (ρ q : ℝ) ≤
          ∑ q ∈ quotientClasses s, (v q : ℝ) := by exact_mod_cast hsum_ρ_v
      linarith
    have hpow_le : (n k : ℝ) ^ ((Fintype.card W : ℝ) - 1 / α) * (n k : ℝ) ^ r ≤
        ∏ q ∈ quotientClasses s,
          (n k : ℝ) ^ (1 - (ρ q : ℝ) - (b q : ℝ) / (α * (F.edgeSet.ncard : ℝ)) + (v q : ℝ)) := by
      rw [← Real.rpow_natCast (n k : ℝ) r, ← Real.rpow_add hnk_pos,
        ← Real.rpow_sum_of_pos hnk_pos]
      exact Real.rpow_le_rpow_of_exponent_le hnk_ge1 hexp_le
    have hprod_split : (∏ q ∈ quotientClasses s,
          (n k : ℝ) ^ (1 - (ρ q : ℝ) - (b q : ℝ) / (α * (F.edgeSet.ncard : ℝ)) + (v q : ℝ))) *
        (∏ q ∈ quotientClasses s,
          ((n k).descFactorial (v q) : ℝ)⁻¹ *
            ∫ ω₀, (((min (X ω₀) (n k)).descFactorial (v q) : ℝ) *
              (Q ω₀ : ℝ) ^ (b q)) ∂P₀) =
        ∏ q ∈ quotientClasses s, g q k := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      dsimp only [g]
      rw [Real.rpow_add hnk_pos, Real.rpow_natCast]
      ring
    calc (n k : ℝ) ^ ((Fintype.card W : ℝ) - 1 / α) * ((m k).descFactorial r : ℝ) *
            ∏ q ∈ quotientClasses s,
              ((n k).descFactorial (v q) : ℝ)⁻¹ *
                ∫ ω₀, (((min (X ω₀) (n k)).descFactorial (v q) : ℝ) *
                  (Q ω₀ : ℝ) ^ (b q)) ∂P₀
        ≤ (n k : ℝ) ^ ((Fintype.card W : ℝ) - 1 / α) * (C ^ r * (n k : ℝ) ^ r) *
            ∏ q ∈ quotientClasses s,
              ((n k).descFactorial (v q) : ℝ)⁻¹ *
                ∫ ω₀, (((min (X ω₀) (n k)).descFactorial (v q) : ℝ) *
                  (Q ω₀ : ℝ) ^ (b q)) ∂P₀ := by
          gcongr
      _ = C ^ r *
            (((n k : ℝ) ^ ((Fintype.card W : ℝ) - 1 / α) * (n k : ℝ) ^ r) *
              ∏ q ∈ quotientClasses s,
                ((n k).descFactorial (v q) : ℝ)⁻¹ *
                  ∫ ω₀, (((min (X ω₀) (n k)).descFactorial (v q) : ℝ) *
                    (Q ω₀ : ℝ) ^ (b q)) ∂P₀) := by ring
      _ ≤ C ^ r *
            ((∏ q ∈ quotientClasses s,
                (n k : ℝ) ^ (1 - (ρ q : ℝ) - (b q : ℝ) / (α * (F.edgeSet.ncard : ℝ)) +
                  (v q : ℝ))) *
              ∏ q ∈ quotientClasses s,
                ((n k).descFactorial (v q) : ℝ)⁻¹ *
                  ∫ ω₀, (((min (X ω₀) (n k)).descFactorial (v q) : ℝ) *
                    (Q ω₀ : ℝ) ^ (b q)) ∂P₀) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow_le hprod_nn) (pow_nonneg hC.le r)
      _ = C ^ r * ∏ q ∈ quotientClasses s, g q k := by rw [hprod_split]
  have hg_bound : ∀ q ∈ quotientClasses s,
      ∀ᶠ k in atTop,
        g q k ≤
          (∫ ω₀, ((min (X ω₀) (n k) : ℕ) : ℝ) ^
              (1 + (t q : ℝ) * (1 - 1 / (α * (F.edgeSet.ncard : ℝ))) +
                (t q : ℝ) / (α * (F.edgeSet.ncard : ℝ))) *
              (Q ω₀ : ℝ) ^ (t q) ∂P₀) /
            (n k : ℝ) ^ ((t q : ℝ) / (α * (F.edgeSet.ncard : ℝ))) := by
    intro q hq
    obtain ⟨hρ1, htb, _, ht_mem⟩ := hq_props q hq
    have hv_le : v q ≤ Fintype.card W := classVertCount_le_card s q
    have hρ_le_v : ρ q ≤ v q := by
      have := (hq_props q hq).2.2.1; omega
    have hv_eq : (v q : ℝ) = (t q : ℝ) + (ρ q : ℝ) := by
      have : t q + ρ q = v q := Nat.sub_add_cancel hρ_le_v
      exact_mod_cast this.symm
    filter_upwards [hn.eventually_ge_atTop (max (Fintype.card W) 1)] with k hnk
    have hnk_pos : (0 : ℝ) < (n k : ℝ) :=
      Nat.cast_pos.mpr ((le_max_right _ _).trans hnk)
    have hnk_ge1 : (1 : ℝ) ≤ (n k : ℝ) := by exact_mod_cast (le_max_right _ _).trans hnk
    have hv_le_nk : v q ≤ n k := hv_le.trans ((le_max_left _ _).trans hnk)
    have hdesc_pos : (0 : ℝ) < ((n k).descFactorial (v q) : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hv_le_nk)
    have hmeas_min : Measurable (fun ω₀ ↦ ((min (X ω₀) (n k) : ℕ) : ℝ)) :=
      (measurable_of_countable _).comp (hX.min measurable_const)
    have hmeas_desc : Measurable (fun ω₀ ↦ (((min (X ω₀) (n k)).descFactorial (v q) : ℝ))) :=
      (measurable_of_countable (fun x : ℕ ↦ (x.descFactorial (v q) : ℝ))).comp
        (hX.min measurable_const)
    have hint_lhs : Integrable (fun ω₀ ↦
        (((min (X ω₀) (n k)).descFactorial (v q) : ℝ) * (Q ω₀ : ℝ) ^ (b q))) P₀ :=
      Integrable.of_bound
        (hmeas_desc.mul ((hQ.subtype_coe).pow_const (b q))).aestronglyMeasurable
        (((n k).descFactorial (v q) : ℝ))
        (ae_of_all _ fun ω₀ ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Q ω₀).2.1 _))]
          exact (mul_le_of_le_one_right (Nat.cast_nonneg _)
            (pow_le_one₀ (Q ω₀).2.1 (Q ω₀).2.2)).trans (by
              exact_mod_cast Nat.descFactorial_le (v q) (Nat.min_le_right (X ω₀) (n k))))
    have hint_rhs : Integrable (fun ω₀ ↦
        ((min (X ω₀) (n k) : ℕ) : ℝ) ^ (v q) * (Q ω₀ : ℝ) ^ (t q) /
          (n k : ℝ) ^ (v q)) P₀ :=
      Integrable.of_bound
        (((hmeas_min.pow_const (v q)).mul ((hQ.subtype_coe).pow_const (t q))).div_const
          _).aestronglyMeasurable
        1
        (ae_of_all _ fun ω₀ ↦ by
          rw [Real.norm_of_nonneg (div_nonneg
            (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Q ω₀).2.1 _))
            (pow_nonneg hnk_pos.le _))]
          rw [div_le_one (pow_pos hnk_pos (v q))]
          have hmin_pow : ((min (X ω₀) (n k) : ℕ) : ℝ) ^ (v q) ≤ (n k : ℝ) ^ (v q) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _)
              (Nat.cast_le.mpr (Nat.min_le_right _ _)) (v q)
          exact (mul_le_of_le_one_right (pow_nonneg (Nat.cast_nonneg _) _)
            (pow_le_one₀ (Q ω₀).2.1 (Q ω₀).2.2)).trans hmin_pow)
    have hint_step : ((n k).descFactorial (v q) : ℝ)⁻¹ *
        ∫ ω₀, (((min (X ω₀) (n k)).descFactorial (v q) : ℝ) *
          (Q ω₀ : ℝ) ^ (b q)) ∂P₀ ≤
        (∫ ω₀, ((min (X ω₀) (n k) : ℕ) : ℝ) ^ (v q) * (Q ω₀ : ℝ) ^ (t q) ∂P₀) /
          (n k : ℝ) ^ (v q) := by
      rw [← integral_const_mul, ← integral_div]
      refine integral_mono (hint_lhs.const_mul _) hint_rhs fun ω₀ ↦ ?_
      have hratio := descFactorial_div_descFactorial_le_rpow_div
        (Nat.min_le_right (X ω₀) (n k)) hv_le_nk
      have hq_le : (Q ω₀ : ℝ) ^ (b q) ≤ (Q ω₀ : ℝ) ^ (t q) :=
        pow_le_pow_of_le_one (Q ω₀).2.1 (Q ω₀).2.2 htb
      calc ((n k).descFactorial (v q) : ℝ)⁻¹ *
              (((min (X ω₀) (n k)).descFactorial (v q) : ℝ) * (Q ω₀ : ℝ) ^ (b q))
          = (((min (X ω₀) (n k)).descFactorial (v q) : ℝ) /
              ((n k).descFactorial (v q) : ℝ)) * (Q ω₀ : ℝ) ^ (b q) := by ring
        _ ≤ (((min (X ω₀) (n k) : ℕ) : ℝ) ^ (v q) / (n k : ℝ) ^ (v q)) *
              (Q ω₀ : ℝ) ^ (t q) :=
            mul_le_mul hratio hq_le (pow_nonneg (Q ω₀).2.1 _)
              (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hnk_pos.le _))
        _ = ((min (X ω₀) (n k) : ℕ) : ℝ) ^ (v q) * (Q ω₀ : ℝ) ^ (t q) /
              (n k : ℝ) ^ (v q) := by ring
    have hexp_b_le : -(b q : ℝ) / (α * (F.edgeSet.ncard : ℝ)) ≤
        -(t q : ℝ) / (α * (F.edgeSet.ncard : ℝ)) := by
      refine div_le_div_of_nonneg_right ?_ (mul_pos hα heF_pos).le
      have htb_real : (t q : ℝ) ≤ (b q : ℝ) := Nat.cast_le.mpr htb
      linarith
    have hrpow_b_le : (n k : ℝ) ^ (-(b q : ℝ) / (α * (F.edgeSet.ncard : ℝ))) ≤
        (n k : ℝ) ^ (-(t q : ℝ) / (α * (F.edgeSet.ncard : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le hnk_ge1 hexp_b_le
    have h1_sub_ρ : 1 - (ρ q : ℝ) ≤ 0 := by
      have : (1 : ℝ) ≤ (ρ q : ℝ) := Nat.one_le_cast.mpr hρ1
      linarith
    have hpt_min : ∀ ω₀ : Ω₀,
        (n k : ℝ) ^ (1 - (ρ q : ℝ)) *
            (((min (X ω₀) (n k) : ℕ) : ℝ) ^ (v q) * (Q ω₀ : ℝ) ^ (t q)) ≤
          ((min (X ω₀) (n k) : ℕ) : ℝ) ^ ((t q : ℝ) + 1) * (Q ω₀ : ℝ) ^ (t q) := by
      intro ω₀
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Q ω₀).2.1 _)
      rcases Nat.eq_zero_or_pos (min (X ω₀) (n k)) with hm0 | hm_pos
      · have ht_pos : 0 < (t q : ℝ) + 1 := by positivity
        rw [hm0, Nat.cast_zero, Real.zero_rpow ht_pos.ne']
        have hv_pos : v q ≠ 0 := by omega
        rw [zero_pow hv_pos, mul_zero]
      · have hm_pos_r : (0 : ℝ) < ((min (X ω₀) (n k) : ℕ) : ℝ) := Nat.cast_pos.mpr hm_pos
        have hm_le_nk : ((min (X ω₀) (n k) : ℕ) : ℝ) ≤ (n k : ℝ) :=
          Nat.cast_le.mpr (Nat.min_le_right _ _)
        have hrpow_nk : (n k : ℝ) ^ (1 - (ρ q : ℝ)) ≤
            ((min (X ω₀) (n k) : ℕ) : ℝ) ^ (1 - (ρ q : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hm_pos_r hm_le_nk h1_sub_ρ
        calc (n k : ℝ) ^ (1 - (ρ q : ℝ)) * ((min (X ω₀) (n k) : ℕ) : ℝ) ^ (v q)
            ≤ ((min (X ω₀) (n k) : ℕ) : ℝ) ^ (1 - (ρ q : ℝ)) *
                ((min (X ω₀) (n k) : ℕ) : ℝ) ^ (v q) :=
              mul_le_mul_of_nonneg_right hrpow_nk (pow_nonneg hm_pos_r.le _)
          _ = ((min (X ω₀) (n k) : ℕ) : ℝ) ^ ((1 - (ρ q : ℝ)) + (v q : ℝ)) := by
              rw [← Real.rpow_natCast ((min (X ω₀) (n k) : ℕ) : ℝ) (v q),
                ← Real.rpow_add hm_pos_r]
          _ = ((min (X ω₀) (n k) : ℕ) : ℝ) ^ ((t q : ℝ) + 1) := by
              congr 1; rw [hv_eq]; ring
    have hint_t1 : Integrable (fun ω₀ ↦
        ((min (X ω₀) (n k) : ℕ) : ℝ) ^ ((t q : ℝ) + 1) * (Q ω₀ : ℝ) ^ (t q)) P₀ :=
      Integrable.of_bound
        (((hmeas_min.pow_const ((t q : ℝ) + 1)).mul
          ((hQ.subtype_coe).pow_const (t q)))).aestronglyMeasurable
        ((n k : ℝ) ^ ((t q : ℝ) + 1))
        (ae_of_all _ fun ω₀ ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (pow_nonneg (Q ω₀).2.1 _))]
          exact (mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (pow_le_one₀ (Q ω₀).2.1 (Q ω₀).2.2)).trans
            (Real.rpow_le_rpow (Nat.cast_nonneg _)
              (Nat.cast_le.mpr (Nat.min_le_right _ _)) (by positivity)))
    have hint_left_t : Integrable (fun ω₀ ↦
        (n k : ℝ) ^ (1 - (ρ q : ℝ)) *
          (((min (X ω₀) (n k) : ℕ) : ℝ) ^ (v q) * (Q ω₀ : ℝ) ^ (t q))) P₀ := by
      have hm : Measurable (fun ω₀ ↦
          ((min (X ω₀) (n k) : ℕ) : ℝ) ^ (v q) * (Q ω₀ : ℝ) ^ (t q)) :=
        (hmeas_min.pow_const (v q)).mul ((hQ.subtype_coe).pow_const (t q))
      exact (Integrable.of_bound hm.aestronglyMeasurable ((n k : ℝ) ^ (v q))
        (ae_of_all _ fun ω₀ ↦ by
          have hnn : 0 ≤ ((min (X ω₀) (n k) : ℕ) : ℝ) ^ (v q) * (Q ω₀ : ℝ) ^ (t q) :=
            mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Q ω₀).2.1 _)
          rw [Real.norm_of_nonneg hnn]
          exact (mul_le_of_le_one_right (pow_nonneg (Nat.cast_nonneg _) _)
            (pow_le_one₀ (Q ω₀).2.1 (Q ω₀).2.2)).trans
            (pow_le_pow_left₀ (Nat.cast_nonneg _)
              (Nat.cast_le.mpr (Nat.min_le_right _ _)) (v q)))).const_mul _
    have hint_min : (n k : ℝ) ^ (1 - (ρ q : ℝ)) *
        ∫ ω₀, ((min (X ω₀) (n k) : ℕ) : ℝ) ^ (v q) * (Q ω₀ : ℝ) ^ (t q) ∂P₀ ≤
        ∫ ω₀, ((min (X ω₀) (n k) : ℕ) : ℝ) ^ ((t q : ℝ) + 1) * (Q ω₀ : ℝ) ^ (t q) ∂P₀ := by
      rw [← integral_const_mul]
      exact integral_mono hint_left_t hint_t1 hpt_min
    have hexp_split : 1 - (ρ q : ℝ) - (b q : ℝ) / (α * (F.edgeSet.ncard : ℝ)) =
        (1 - (ρ q : ℝ)) + (-(b q : ℝ) / (α * (F.edgeSet.ncard : ℝ))) := by ring
    have hexp_t_cancel :
        1 + (t q : ℝ) * (1 - 1 / (α * (F.edgeSet.ncard : ℝ))) +
          (t q : ℝ) / (α * (F.edgeSet.ncard : ℝ)) = (t q : ℝ) + 1 := by ring
    rw [hexp_t_cancel]
    calc g q k
        = (n k : ℝ) ^ (1 - (ρ q : ℝ)) *
            (n k : ℝ) ^ (-(b q : ℝ) / (α * (F.edgeSet.ncard : ℝ))) *
            ((n k : ℝ) ^ (v q) *
              (((n k).descFactorial (v q) : ℝ)⁻¹ *
                ∫ ω₀, (((min (X ω₀) (n k)).descFactorial (v q) : ℝ) *
                  (Q ω₀ : ℝ) ^ (b q)) ∂P₀)) := by
          dsimp only [g]; rw [hexp_split, Real.rpow_add hnk_pos]
      _ ≤ (n k : ℝ) ^ (1 - (ρ q : ℝ)) *
            (n k : ℝ) ^ (-(t q : ℝ) / (α * (F.edgeSet.ncard : ℝ))) *
            ((n k : ℝ) ^ (v q) *
              ((∫ ω₀, ((min (X ω₀) (n k) : ℕ) : ℝ) ^ (v q) * (Q ω₀ : ℝ) ^ (t q) ∂P₀) /
                (n k : ℝ) ^ (v q))) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left hrpow_b_le (Real.rpow_nonneg hnk_pos.le _))
            (mul_le_mul_of_nonneg_left hint_step (pow_nonneg hnk_pos.le _))
            (mul_nonneg (pow_nonneg hnk_pos.le _)
              (mul_nonneg (inv_nonneg.mpr hdesc_pos.le)
                (integral_nonneg fun ω₀ ↦
                  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Q ω₀).2.1 _))))
            (mul_nonneg (Real.rpow_nonneg hnk_pos.le _) (Real.rpow_nonneg hnk_pos.le _))
      _ = ((n k : ℝ) ^ (1 - (ρ q : ℝ)) *
              ∫ ω₀, ((min (X ω₀) (n k) : ℕ) : ℝ) ^ (v q) * (Q ω₀ : ℝ) ^ (t q) ∂P₀) *
            (n k : ℝ) ^ (-(t q : ℝ) / (α * (F.edgeSet.ncard : ℝ))) := by
          rw [mul_div_cancel₀ _ (pow_pos hnk_pos (v q)).ne']
          ring
      _ ≤ (∫ ω₀, ((min (X ω₀) (n k) : ℕ) : ℝ) ^ ((t q : ℝ) + 1) * (Q ω₀ : ℝ) ^ (t q) ∂P₀) *
            (n k : ℝ) ^ (-(t q : ℝ) / (α * (F.edgeSet.ncard : ℝ))) := by
          exact mul_le_mul_of_nonneg_right hint_min (Real.rpow_nonneg hnk_pos.le _)
      _ = (∫ ω₀, ((min (X ω₀) (n k) : ℕ) : ℝ) ^ ((t q : ℝ) + 1) * (Q ω₀ : ℝ) ^ (t q) ∂P₀) /
            (n k : ℝ) ^ ((t q : ℝ) / (α * (F.edgeSet.ncard : ℝ))) := by
          rw [neg_div, Real.rpow_neg hnk_pos.le, ← div_eq_mul_inv]
  have hg_tendsto : ∀ q ∈ quotientClasses s, Tendsto (g q) atTop (𝓝 0) := by
    intro q hq
    obtain ⟨_, _, _, ht_mem⟩ := hq_props q hq
    have ht_pos : (0 : ℝ) < (t q : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp ht_mem).1
    have hτ_pos : 0 < (t q : ℝ) / (α * (F.edgeSet.ncard : ℝ)) :=
      div_pos ht_pos (mul_pos hα heF_pos)
    let sExp : ℝ := 1 + (t q : ℝ) * (1 - 1 / (α * (F.edgeSet.ncard : ℝ)))
    have hsτ_nn : 0 ≤ sExp + (t q : ℝ) / (α * (F.edgeSet.ncard : ℝ)) := by
      have : sExp + (t q : ℝ) / (α * (F.edgeSet.ncard : ℝ)) = (t q : ℝ) + 1 := by
        dsimp only [sExp]; ring
      rw [this]; positivity
    have hlim_nat := tendsto_integral_min_rpow_mul_div_rpow_zero_nat P₀ hXQ (t q) hτ_pos hsτ_nn
      (fun _ ↦ hMom (t q) ht_mem)
    have hlim_k := hlim_nat.comp hn
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_k ?_ (hg_bound q hq)
    filter_upwards [hn.eventually_ge_atTop 1] with k hnk
    have hnk_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hnk
    exact mul_nonneg (Real.rpow_nonneg hnk_pos.le _)
      (mul_nonneg (pow_nonneg hnk_pos.le _)
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (integral_nonneg fun ω₀ ↦
            mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Q ω₀).2.1 _))))
  have hprod_tendsto : Tendsto (fun k ↦ ∏ q ∈ quotientClasses s, g q k) atTop (𝓝 0) :=
    tendsto_finset_prod_zero (quotientClasses s) hq_ne hg_tendsto
  have hCr_tendsto : Tendsto (fun k ↦ C ^ r * ∏ q ∈ quotientClasses s, g q k) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hprod_tendsto
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCr_tendsto
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hdom)

/-- **Lemma 1** (`\label{two_connected}`, convergence form): if `F` is `2`-vertex-connected,
`m_k = O(n_k)`, `n_k → ∞`, and `E[X^{1 + s(1 - 1/(α e_F))} Q^s] < ∞` for all
`1 ≤ s ≤ v_F - 1`, then `n_k^{v_F - 1/α} h_F(n_k, m_k) → 0`. -/
theorem tendsto_expectedPolyColorings_mul_rpow_zero_of_isTwoConnected
    {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {F : SimpleGraph W} (hF : F.IsVertexConnected 2)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {m n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hmn : (fun k ↦ (m k : ℝ)) =O[atTop] fun k ↦ (n k : ℝ))
    {α : ℝ} (hα : 0 < α)
    (hMom : ∀ s ∈ Finset.Icc 1 (Fintype.card W - 1),
      Integrable (fun ω₀ ↦
        (X ω₀ : ℝ) ^ (1 + (s : ℝ) * (1 - 1 / (α * (F.edgeSet.ncard : ℝ)))) *
          (Q ω₀ : ℝ) ^ s) P₀) :
    Tendsto (fun k ↦
      (n k : ℝ) ^ ((Fintype.card W : ℝ) - 1 / α) *
        expectedPolyColorings F X Q (n k) (m k) P₀)
      atTop (𝓝 0) := by
  classical
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hmn
  let C : ℝ := max c 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
  have hm_le : ∀ᶠ k in atTop, (m k : ℝ) ≤ C * (n k : ℝ) := by
    filter_upwards [hc] with k hk
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hk
    exact hk.trans (mul_le_mul_of_nonneg_right (le_max_left c 1) (Nat.cast_nonneg _))
  let H₀ := canonicalCopy F (Fintype.card W) le_rfl
  have hsum_tendsto :
      Tendsto (fun k : ℕ ↦
        ∑ s ∈ nontrivialEdgePartitions H₀.edgeSet,
          (n k : ℝ) ^ ((Fintype.card W : ℝ) - 1 / α) *
            ((m k).descFactorial (quotientCard s) : ℝ) *
              ∏ q ∈ quotientClasses s,
                ((n k).descFactorial (classVertCount s q) : ℝ)⁻¹ *
                  ∫ ω₀, (((min (X ω₀) (n k)).descFactorial (classVertCount s q) : ℝ) *
                    (Q ω₀ : ℝ) ^ (classEdgeCount s q)) ∂P₀)
        atTop (𝓝 0) :=
    tendsto_finset_sum_zero (nontrivialEdgePartitions H₀.edgeSet) fun s hs ↦
      tendsto_partitionTerm_zero P₀ hF hXQ hn hC hm_le hα hMom s hs
  refine hsum_tendsto.congr' ?_
  filter_upwards [hn.eventually_ge_atTop (Fintype.card W)] with k hnk
  rw [expectedPolyColorings_eq_sum_canonicalCopy P₀ F hXQ hnk (m k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- **Lemma 1** (`\label{two_connected}`, Landau `=o` form):
`h_F(n_k, m_k) = o(n_k^{1/α - v_F})`. -/
theorem isLittleO_expectedPolyColorings_of_isTwoConnected
    {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {F : SimpleGraph W} (hF : F.IsVertexConnected 2)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {m n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hmn : (fun k ↦ (m k : ℝ)) =O[atTop] fun k ↦ (n k : ℝ))
    {α : ℝ} (hα : 0 < α)
    (hMom : ∀ s ∈ Finset.Icc 1 (Fintype.card W - 1),
      Integrable (fun ω₀ ↦
        (X ω₀ : ℝ) ^ (1 + (s : ℝ) * (1 - 1 / (α * (F.edgeSet.ncard : ℝ)))) *
          (Q ω₀ : ℝ) ^ s) P₀) :
    (fun k ↦ expectedPolyColorings F X Q (n k) (m k) P₀) =o[atTop]
      fun k ↦ (n k : ℝ) ^ (1 / α - (Fintype.card W : ℝ)) := by
  have htend := tendsto_expectedPolyColorings_mul_rpow_zero_of_isTwoConnected
    P₀ hF hXQ hn hmn hα hMom
  refine Asymptotics.isLittleO_iff_tendsto' ?_ |>.mpr ?_
  · filter_upwards [hn.eventually_ge_atTop 1] with k hnk h0
    exact False.elim ((Real.rpow_pos_of_pos (Nat.cast_pos.mpr hnk) _).ne' h0)
  · refine htend.congr' ?_
    filter_upwards [hn.eventually_ge_atTop 1] with k hnk
    have hnk_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hnk
    rw [div_eq_mul_inv, mul_comm]
    congr 1
    rw [← Real.rpow_neg hnk_pos.le, neg_sub]

/-- **Lemma 1** (`\label{two_connected}`, normal-regime specialization `\eqref{2021-06-29}` with
`α = 2`): if `E[X^{1 + s(1 - 1/(2 e_F))} Q^s] < ∞` for all `1 ≤ s ≤ v_F - 1`, then
`h_F(n_k, m_k) = o(n_k^{1/2 - v_F})`. -/
theorem isLittleO_expectedPolyColorings_normal_of_isTwoConnected
    {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {F : SimpleGraph W} (hF : F.IsVertexConnected 2)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {m n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hmn : (fun k ↦ (m k : ℝ)) =O[atTop] fun k ↦ (n k : ℝ))
    (hMom : ∀ s ∈ Finset.Icc 1 (Fintype.card W - 1),
      Integrable (fun ω₀ ↦
        (X ω₀ : ℝ) ^ (1 + (s : ℝ) * (1 - 1 / (2 * (F.edgeSet.ncard : ℝ)))) *
          (Q ω₀ : ℝ) ^ s) P₀) :
    (fun k ↦ expectedPolyColorings F X Q (n k) (m k) P₀) =o[atTop]
      fun k ↦ (n k : ℝ) ^ ((1 : ℝ) / 2 - (Fintype.card W : ℝ)) :=
  isLittleO_expectedPolyColorings_of_isTwoConnected P₀ hF hXQ hn hmn two_pos hMom

end LemmaTwoConnected

end Papers.arxiv_2107_02683
