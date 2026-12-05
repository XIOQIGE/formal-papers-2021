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

public import Papers.arxiv_2107_02683.NormalLimit
public import Papers.arxiv_2107_02683.PowerLawTails

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Subgraph Counts with Independent Marginals

Specialization of the normal and stable subgraph-count limit theorems to the case where the
community size `X` and edge density `Q` are independent with `P(Q > 0) > 0`:

1. Equivalence between finite second moment `MemLp N_F 2` and `E[X^{2 v_F}] < ∞` without requiring
   graph balancedness.
2. Moment domination in the normal regime and asymptotic normality under `E[X^{2 v_F}] < ∞` or
   solely `0 < Var[N_F]` when `X` and `Q` are independent.
3. Disintegration and regularly varying tail transfer from `P(X > t) ~ b t^{-γ}` to
   `P(N_F^* > t) ~ a t^{-α}` (`α = γ / v_F`), deduction `E[X] < ∞ → 1 < γ`, and mixed-moment
   integrability in the stable regime.

All results are proved under standard Lean axioms.

## Main declarations

- `memLp_two_singleCopyCount_of_integrable_pow`,
  `memLp_two_singleCopyCount_iff_integrable_pow_of_indepFun`
- `integrable_normal_moments_of_integrable_pow`,
  `measureReal_pos_of_variance_singleCopyCount_pos`,
  `corollary_normal`, `corollary_normal_of_indepFun`
- `tendsto_rpow_mul_condExpCopyCount_of_indepFun`,
  `one_lt_of_integrable_of_tendsto_rpow_mul`,
  `one_lt_div_card_mul_ncard_edgeSet`,
  `integrable_stable_moments_of_tail`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.02683`), Section 1.2
(`Independent marginals`, `\eqref{2021-07-05}`, `\eqref{xxx}`, and `Corollary \ref{Corollary}`
part `(i)` together with the moment and tail reductions for part `(ii)`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval
open scoped BigOperators ENNReal Finset NNReal Topology

namespace Papers.arxiv_2107_02683

/-! ### 1. Second-Moment Equivalence under Independent `(X, Q)` -/

section IndependentSecondMoment

private lemma choose_le_pow_nat (n v : ℕ) : n.choose v ≤ n ^ v := by
  calc n.choose v ≤ n.choose v * v.factorial :=
        Nat.le_mul_of_pos_right _ (Nat.factorial_pos v)
    _ = n.descFactorial v := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ n ^ v := Nat.descFactorial_le_pow n v

/-- If `P₀(Q > 0) > 0`, then `Q ^ k` is not `P₀`-almost-everywhere zero for any `k : ℕ`. -/
theorem not_ae_eq_zero_pow_of_measureReal_pos {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) {Q : Ω₀ → unitInterval}
    (hQpos : 0 < P₀.real {ω₀ | (0 : ℝ) < (Q ω₀ : ℝ)}) (k : ℕ) :
    ¬ ((fun ω₀ ↦ (Q ω₀ : ℝ) ^ k) =ᵐ[P₀] 0) := by
  intro hzero
  have hsub : {ω₀ | (0 : ℝ) < (Q ω₀ : ℝ)} ⊆ {ω₀ | (Q ω₀ : ℝ) ^ k ≠ 0} := fun ω₀ hω₀ ↦
    (pow_pos hω₀ k).ne'
  have hmeas0 : P₀ {ω₀ | (0 : ℝ) < (Q ω₀ : ℝ)} = 0 :=
    measure_mono_null hsub (ae_iff.mp hzero)
  have hreal0 : P₀.real {ω₀ | (0 : ℝ) < (Q ω₀ : ℝ)} = 0 := by
    rw [measureReal_def, hmeas0, ENNReal.toReal_zero]
  exact hQpos.ne' hreal0

/-- For any measurable `Q : Ω₀ → unitInterval` and `0 ≤ p`, `Q ^ p` is integrable on any
probability space. -/
theorem integrable_rpow_unitInterval {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {Q : Ω₀ → unitInterval} (hQ : Measurable Q)
    {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun ω₀ ↦ (Q ω₀ : ℝ) ^ p) P₀ :=
  Integrable.of_bound ((hQ.subtype_coe).pow_const p).aestronglyMeasurable 1
    (ae_of_all _ fun ω₀ ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Q ω₀).2.1 p)]
      exact Real.rpow_le_one (Q ω₀).2.1 (Q ω₀).2.2 hp)

/-- If `Q : Ω₀ → unitInterval` is measurable with `P₀(Q > 0) > 0` and `0 ≤ p`, then
`0 < E[Q ^ p]`. -/
theorem integral_rpow_pos_of_measureReal_pos {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {Q : Ω₀ → unitInterval} (hQ : Measurable Q)
    (hQpos : 0 < P₀.real {ω₀ | (0 : ℝ) < (Q ω₀ : ℝ)}) {p : ℝ} (hp : 0 ≤ p) :
    0 < ∫ ω₀, (Q ω₀ : ℝ) ^ p ∂P₀ := by
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun ω₀ ↦ Real.rpow_nonneg (Q ω₀).2.1 p)
    (integrable_rpow_unitInterval P₀ hQ hp)]
  have hsub : {ω₀ | (0 : ℝ) < (Q ω₀ : ℝ)} ⊆
      Function.support (fun ω₀ ↦ (Q ω₀ : ℝ) ^ p) := fun ω₀ hω₀ ↦
    (Real.rpow_pos_of_pos hω₀ p).ne'
  have hpos_meas : 0 < P₀ {ω₀ | (0 : ℝ) < (Q ω₀ : ℝ)} := by
    rw [pos_iff_ne_zero]
    intro h0
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hQpos
    exact lt_irrefl 0 hQpos
  exact hpos_meas.trans_le (measure_mono hsub)

/-- Finite `2 v_F`-th moment `E[X^{2 v_F}] < ∞` unconditionally implies finite second moment of
the single-layer subgraph count `N_F` via `N_F ≤ C(X, v_F) * a_F ≤ a_F * X^{v_F}`. -/
theorem memLp_two_singleCopyCount_of_integrable_pow
    {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    (F : SimpleGraph W) {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval}
    (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    (hX2v : Integrable (fun ω₀ ↦ (X ω₀ : ℝ) ^ (2 * Fintype.card W)) P₀) :
    MemLp (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) 2 (layerMeasure P₀) := by
  let v := Fintype.card W
  have hm_single : Measurable (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_singleCopyCount F hXQ)
  rw [memLp_two_iff_integrable_sq hm_single.aestronglyMeasurable]
  have hdom : Integrable
      (((fun ω₀ ↦ (copyConst F : ℝ) ^ 2 * (X ω₀ : ℝ) ^ (2 * v)) ∘ Prod.fst :
        LayerSample Ω₀ → ℝ))
      (layerMeasure P₀) := by
    rw [layerMeasure_def]
    exact (measurePreserving_fst (μ := P₀)
      (ν := Measure.infinitePi fun _ : Sym2 ℕ ↦ unitLebesgue)).integrable_comp_of_integrable
      (hX2v.const_mul ((copyConst F : ℝ) ^ 2))
  refine Integrable.mono' hdom (hm_single.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  dsimp only [Function.comp_apply]
  have hle_nat : singleCopyCount F X Q ω ≤ (X ω.1) ^ v * copyConst F :=
    (singleCopyCount_le_choose_mul_copyConst F X Q ω).trans
      (Nat.mul_le_mul_right _ (choose_le_pow_nat (X ω.1) v))
  have hle_real : (singleCopyCount F X Q ω : ℝ) ≤ (copyConst F : ℝ) * (X ω.1 : ℝ) ^ v := by
    calc (singleCopyCount F X Q ω : ℝ)
        ≤ (((X ω.1) ^ v * copyConst F : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
      _ = (copyConst F : ℝ) * (X ω.1 : ℝ) ^ v := by push_cast; ring
  calc (singleCopyCount F X Q ω : ℝ) ^ 2
      ≤ ((copyConst F : ℝ) * (X ω.1 : ℝ) ^ v) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hle_real 2
    _ = (copyConst F : ℝ) ^ 2 * (X ω.1 : ℝ) ^ (2 * v) := by
        rw [mul_pow, ← pow_mul, mul_comm v 2]

/-- When `X` and `Q` are independent and `P₀(Q > 0) > 0`, `N_F` has finite second moment under
`layerMeasure P₀` if and only if `E[X^{2 v_F}] < ∞` (with no balancedness assumption on `F`). -/
theorem memLp_two_singleCopyCount_iff_integrable_pow_of_indepFun
    {W Ω₀ : Type*} [Fintype W] [mΩ₀ : MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] (F : SimpleGraph W) {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval}
    (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) (hIndep : IndepFun X Q P₀)
    (hQpos : 0 < P₀.real {ω₀ | (0 : ℝ) < (Q ω₀ : ℝ)}) :
    MemLp (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) 2 (layerMeasure P₀) ↔
      Integrable (fun ω₀ ↦ (X ω₀ : ℝ) ^ (2 * Fintype.card W)) P₀ := by
  refine ⟨fun hmem ↦ ?_, memLp_two_singleCopyCount_of_integrable_pow P₀ F hXQ⟩
  have hX : Measurable X := measurable_fst.comp hXQ
  have hQ : Measurable Q := measurable_snd.comp hXQ
  have hm_ce : Measurable (condExpCopyCount F X Q) := measurable_condExpCopyCount F hXQ
  have hint1 : Integrable (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) (layerMeasure P₀) :=
    hmem.integrable one_le_two
  have hint_ce : Integrable (condExpCopyCount F X Q) P₀ :=
    (integrable_singleCopyCount_iff P₀ F hXQ).mp hint1
  have hce_mem : MemLp (fun ω : LayerSample Ω₀ ↦ condExpCopyCount F X Q ω.1) 2
      (layerMeasure P₀) :=
    MemLp.ae_eq (condExp_singleCopyCount_eq P₀ F hXQ hint_ce)
      (hmem.condExp (m := mΩ₀.comap Prod.fst) one_le_two)
  have hsq_layer : Integrable
      (((fun ω₀ ↦ (condExpCopyCount F X Q ω₀) ^ 2) ∘ Prod.fst : LayerSample Ω₀ → ℝ))
      (layerMeasure P₀) := hce_mem.integrable_sq
  rw [layerMeasure_def] at hsq_layer
  have hce2 : Integrable (fun ω₀ ↦ (condExpCopyCount F X Q ω₀) ^ 2) P₀ :=
    ((measurePreserving_fst (μ := P₀)
      (ν := Measure.infinitePi fun _ : Sym2 ℕ ↦ unitLebesgue)).integrable_comp
      (hm_ce.pow_const 2).aestronglyMeasurable).mp hsq_layer
  have hprod : Integrable (fun ω₀ ↦
      (X ω₀ : ℝ) ^ (2 * Fintype.card W) * (Q ω₀ : ℝ) ^ (2 * F.edgeSet.ncard)) P₀ :=
    (integrable_sq_condExpCopyCount_iff_integrable_pow P₀ F hXQ).mp hce2
  let φ : ℕ → ℝ := fun x ↦ (x : ℝ) ^ (2 * Fintype.card W)
  let ψ : unitInterval → ℝ := fun q ↦ (q : ℝ) ^ (2 * F.edgeSet.ncard)
  have hφ_meas : Measurable φ := measurable_of_countable φ
  have hψ_meas : Measurable ψ := measurable_subtype_coe.pow_const (2 * F.edgeSet.ncard)
  have hind_fg : IndepFun (φ ∘ X) (ψ ∘ Q) P₀ := hIndep.comp hφ_meas hψ_meas
  exact hind_fg.integrable_left_of_integrable_op (· * ·) 1 one_ne_zero
    (fun x y ↦ by simp) hprod
    (hφ_meas.comp hX).aestronglyMeasurable
    (hψ_meas.comp hQ).aestronglyMeasurable
    (not_ae_eq_zero_pow_of_measureReal_pos P₀ hQpos (2 * F.edgeSet.ncard))

end IndependentSecondMoment

/-! ### 2. Normal-Regime Moment Domination and Asymptotic Normality -/

section NormalCorollary

/-- If `1 ≤ v_F` and `E[X^{2 v_F}] < ∞`, then `E[X] < ∞` and all mixed moments
`E[X^{1 + s(1 - 1/(2 e_F))} Q^s]` (`1 ≤ s ≤ v_F - 1`) in the normal regime are integrable. -/
theorem integrable_normal_moments_of_integrable_pow
    {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {F : SimpleGraph W} (hW : 1 ≤ Fintype.card W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    (hX2v : Integrable (fun ω₀ ↦ (X ω₀ : ℝ) ^ (2 * Fintype.card W)) P₀) :
    Integrable (fun ω₀ ↦ (X ω₀ : ℝ)) P₀ ∧
      ∀ s ∈ Finset.Icc 1 (Fintype.card W - 1),
        Integrable (fun ω₀ ↦
          (X ω₀ : ℝ) ^ (1 + (s : ℝ) * (1 - 1 / (2 * (F.edgeSet.ncard : ℝ)))) *
            (Q ω₀ : ℝ) ^ s) P₀ := by
  let v := Fintype.card W
  have hX : Measurable X := measurable_fst.comp hXQ
  have hQ : Measurable Q := measurable_snd.comp hXQ
  have hX_real : Measurable (fun ω₀ ↦ (X ω₀ : ℝ)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hX
  have hdom : Integrable (fun ω₀ ↦ (1 : ℝ) + (X ω₀ : ℝ) ^ (2 * v)) P₀ :=
    (integrable_const (1 : ℝ)).add hX2v
  refine ⟨?_, fun s hs ↦ ?_⟩
  · refine Integrable.mono' hdom hX_real.aestronglyMeasurable (ae_of_all _ fun ω₀ ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    by_cases hx0 : X ω₀ = 0
    · simp only [hx0, Nat.cast_zero]
      positivity
    · have hx1 : (1 : ℝ) ≤ (X ω₀ : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hx0)
      have hpow : (X ω₀ : ℝ) ≤ (X ω₀ : ℝ) ^ (2 * v) := by
        simpa using pow_le_pow_right₀ hx1 (by omega : 1 ≤ 2 * v)
      linarith
  · rw [Finset.mem_Icc] at hs
    let p : ℝ := 1 + (s : ℝ) * (1 - 1 / (2 * (F.edgeSet.ncard : ℝ)))
    have hdiv_nn : 0 ≤ 1 / (2 * (F.edgeSet.ncard : ℝ)) :=
      div_nonneg zero_le_one (by positivity)
    have hdiv_le1 : 1 / (2 * (F.edgeSet.ncard : ℝ)) ≤ 1 := by
      by_cases he0 : F.edgeSet.ncard = 0
      · simp [he0]
      · have he1 : (1 : ℝ) ≤ 2 * (F.edgeSet.ncard : ℝ) := by
          have : 1 ≤ F.edgeSet.ncard := Nat.pos_of_ne_zero he0
          exact_mod_cast (by omega : 1 ≤ 2 * F.edgeSet.ncard)
        exact div_le_one_of_le₀ he1 (by positivity)
    have hp_pos : 0 < p := by
      have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      have h1_sub : 0 ≤ 1 - 1 / (2 * (F.edgeSet.ncard : ℝ)) := sub_nonneg.mpr hdiv_le1
      have hmul_nn : 0 ≤ (s : ℝ) * (1 - 1 / (2 * (F.edgeSet.ncard : ℝ))) :=
        mul_nonneg hs_nn h1_sub
      dsimp only [p]
      linarith
    have hp_le : p ≤ ((2 * v : ℕ) : ℝ) := by
      have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      have h1_le : 1 - 1 / (2 * (F.edgeSet.ncard : ℝ)) ≤ 1 := sub_le_self 1 hdiv_nn
      have hmul_le : (s : ℝ) * (1 - 1 / (2 * (F.edgeSet.ncard : ℝ))) ≤ (s : ℝ) :=
        (mul_le_mul_of_nonneg_left h1_le hs_nn).trans_eq (mul_one _)
      have hsv : 1 + s ≤ 2 * v := by omega
      have hsv_real : (1 : ℝ) + (s : ℝ) ≤ ((2 * v : ℕ) : ℝ) := by exact_mod_cast hsv
      dsimp only [p]
      linarith
    have hm : Measurable (fun ω₀ ↦ (X ω₀ : ℝ) ^ p * (Q ω₀ : ℝ) ^ s) :=
      (hX_real.pow_const p).mul ((hQ.subtype_coe).pow_const s)
    refine Integrable.mono' hdom hm.aestronglyMeasurable (ae_of_all _ fun ω₀ ↦ ?_)
    have hnn : 0 ≤ (X ω₀ : ℝ) ^ p * (Q ω₀ : ℝ) ^ s :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) p) (pow_nonneg (Q ω₀).2.1 s)
    rw [Real.norm_of_nonneg hnn]
    have hQ_le : (X ω₀ : ℝ) ^ p * (Q ω₀ : ℝ) ^ s ≤ (X ω₀ : ℝ) ^ p :=
      mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg _) p)
        (pow_le_one₀ (Q ω₀).2.1 (Q ω₀).2.2)
    by_cases hx0 : X ω₀ = 0
    · have h0 : (X ω₀ : ℝ) ^ p = 0 := by simp [hx0, Real.zero_rpow hp_pos.ne']
      have hnn2 : 0 ≤ (X ω₀ : ℝ) ^ (2 * v) := pow_nonneg (Nat.cast_nonneg (X ω₀) : (0 : ℝ) ≤ _) _
      linarith
    · have hx1 : (1 : ℝ) ≤ (X ω₀ : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hx0)
      have hrpow : (X ω₀ : ℝ) ^ p ≤ (X ω₀ : ℝ) ^ (2 * v) := by
        calc (X ω₀ : ℝ) ^ p ≤ (X ω₀ : ℝ) ^ ((2 * v : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hx1 hp_le
          _ = (X ω₀ : ℝ) ^ (2 * v) := Real.rpow_natCast _ _
      linarith

/-- Non-vanishing variance of `N_F` for a graph with at least one edge forces `P₀(Q > 0) > 0`. -/
theorem measureReal_pos_of_variance_singleCopyCount_pos
    {W Ω₀ : Type*} [Finite W] [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {F : SimpleGraph W} (he : F.edgeSet.Nonempty)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    (hvar : 0 < Var[fun ω ↦ (singleCopyCount F X Q ω : ℝ); layerMeasure P₀]) :
    0 < P₀.real {ω₀ | (0 : ℝ) < (Q ω₀ : ℝ)} := by
  let _ : Fintype W := Fintype.ofFinite W
  by_contra hnot
  have hreal0 : P₀.real {ω₀ | (0 : ℝ) < (Q ω₀ : ℝ)} = 0 :=
    le_antisymm (le_of_not_gt hnot) measureReal_nonneg
  have hmeas0 : P₀ {ω₀ | (0 : ℝ) < (Q ω₀ : ℝ)} = 0 :=
    (measureReal_eq_zero_iff (h := measure_ne_top P₀ _)).mp hreal0
  have hQ_ae0 : ∀ᵐ ω₀ ∂P₀, (Q ω₀ : ℝ) = 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun ω₀ hne ↦ ?_) hmeas0
    exact lt_of_le_of_ne (Q ω₀).2.1 (Ne.symm hne)
  have he_ne : F.edgeSet.ncard ≠ 0 := fun h0 ↦ he.ne_empty ((Set.ncard_eq_zero).mp h0)
  have hce_ae0 : condExpCopyCount F X Q =ᵐ[P₀] 0 := by
    filter_upwards [hQ_ae0] with ω₀ hω₀
    rw [Pi.zero_apply, condExpCopyCount_def, hω₀, zero_pow he_ne, mul_zero]
  have hint_ce : Integrable (condExpCopyCount F X Q) P₀ :=
    (integrable_zero _ _ P₀).congr hce_ae0.symm
  have hint_single : Integrable (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) (layerMeasure P₀) :=
    (integrable_singleCopyCount_iff P₀ F hXQ).mpr hint_ce
  have hint_eq0 : ∫ ω, (singleCopyCount F X Q ω : ℝ) ∂(layerMeasure P₀) = 0 := by
    rw [integral_singleCopyCount_eq_integral_condExpCopyCount P₀ F hXQ,
      integral_congr_ae hce_ae0]
    simp
  have hsingle_ae0 : (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) =ᵐ[layerMeasure P₀] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
      hint_single).mp hint_eq0
  have hvar0 : Var[fun ω ↦ (singleCopyCount F X Q ω : ℝ); layerMeasure P₀] = 0 := by
    rw [variance_congr hsingle_ae0, variance_zero]
  exact hvar.ne' hvar0

/-- Asymptotic normality of subgraph counts for `2`-vertex-connected graphs under the unmixed
moment bound `E[X^{2 v_F}] < ∞` and non-degenerate variance `0 < Var[N_F]`:
`(𝒩_F - E[𝒩_F]) / (σ_F √m_k)` converges in distribution to `N(0, 1)`. -/
theorem corollary_normal
    {W Ω₀ Ω' : Type*} [Fintype W] [MeasurableSpace Ω₀] [MeasurableSpace Ω']
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (P' : Measure Ω') [IsProbabilityMeasure P']
    {F : SimpleGraph W} (hF : F.IsVertexConnected 2)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    (hX2v : Integrable (fun ω₀ ↦ (X ω₀ : ℝ) ^ (2 * Fintype.card W)) P₀)
    (hvar : 0 < Var[fun ω ↦ (singleCopyCount F X Q ω : ℝ); layerMeasure P₀])
    {m n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {ν : ℝ} (hν : 0 < ν)
    (hdiv : Tendsto (fun k ↦ (m k : ℝ) / (n k : ℝ)) atTop (𝓝 ν))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun k ω ↦
        ((superpositionCopyCount F X Q (n k) (m k) ω : ℝ) -
          ∫ ω', (superpositionCopyCount F X Q (n k) (m k) ω' : ℝ)
            ∂(superpositionMeasure P₀ (n k))) /
          (Real.sqrt Var[fun ω ↦ (singleCopyCount F X Q ω : ℝ); layerMeasure P₀] *
            Real.sqrt (m k)))
      atTop Z (fun k ↦ superpositionMeasure P₀ (n k)) P' := by
  have hW3 : 3 ≤ Fintype.card W := by
    have := hF.add_one_le_natCard
    rwa [Nat.card_eq_fintype_card] at this
  obtain ⟨hXint, hMom⟩ :=
    integrable_normal_moments_of_integrable_pow P₀ (by omega : 1 ≤ Fintype.card W) hXQ hX2v
  exact normal_limit_B P₀ P' hF hXQ hXint hvar hn hν hdiv hMom hZ

/-- Minimal second-moment asymptotic normality for independent `(X, Q)`: if `F` is
`2`-vertex-connected, `X` and `Q` are independent, and `0 < Var[N_F]`, then `P₀(Q > 0) > 0` and
`E[X^{2 v_F}] < ∞` follow automatically, so `(𝒩_F - E[𝒩_F]) / (σ_F √m_k)` converges in
distribution to `N(0, 1)`. -/
theorem corollary_normal_of_indepFun
    {W Ω₀ Ω' : Type*} [Finite W] [MeasurableSpace Ω₀] [MeasurableSpace Ω']
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (P' : Measure Ω') [IsProbabilityMeasure P']
    {F : SimpleGraph W} (hF : F.IsVertexConnected 2)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    (hIndep : IndepFun X Q P₀)
    (hvar : 0 < Var[fun ω ↦ (singleCopyCount F X Q ω : ℝ); layerMeasure P₀])
    {m n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {ν : ℝ} (hν : 0 < ν)
    (hdiv : Tendsto (fun k ↦ (m k : ℝ) / (n k : ℝ)) atTop (𝓝 ν))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun k ω ↦
        ((superpositionCopyCount F X Q (n k) (m k) ω : ℝ) -
          ∫ ω', (superpositionCopyCount F X Q (n k) (m k) ω' : ℝ)
            ∂(superpositionMeasure P₀ (n k))) /
          (Real.sqrt Var[fun ω ↦ (singleCopyCount F X Q ω : ℝ); layerMeasure P₀] *
            Real.sqrt (m k)))
      atTop Z (fun k ↦ superpositionMeasure P₀ (n k)) P' := by
  let _ : Fintype W := Fintype.ofFinite W
  have he3 : 3 ≤ F.edgeSet.ncard := three_le_ncard_edgeSet_of_isTwoConnected hF
  have he_nonempty : F.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hQpos : 0 < P₀.real {ω₀ | (0 : ℝ) < (Q ω₀ : ℝ)} :=
    measureReal_pos_of_variance_singleCopyCount_pos P₀ he_nonempty hXQ hvar
  have hm_single : Measurable (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_singleCopyCount F hXQ)
  have hN2 : MemLp (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) 2 (layerMeasure P₀) :=
    memLp_two_of_variance_ne_zero hm_single.aestronglyMeasurable hvar.ne'
  have hX2v : Integrable (fun ω₀ ↦ (X ω₀ : ℝ) ^ (2 * Fintype.card W)) P₀ :=
    (memLp_two_singleCopyCount_iff_integrable_pow_of_indepFun P₀ F hXQ hIndep hQpos).mp hN2
  exact corollary_normal P₀ P' hF hXQ hX2v hvar hn hν hdiv hZ

end NormalCorollary

/-! ### 3. Power-Law Tail Transfer and Stable-Regime Moment Reductions -/

section StableReductions

private lemma condExpCopyCount_eq_div_factorial_mul_descFactorial
    {W Ω₀ : Type*} [Fintype W] (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (ω₀ : Ω₀) :
    condExpCopyCount F X Q ω₀ =
      ((copyConst F : ℝ) / ((Fintype.card W).factorial : ℝ)) *
        ((X ω₀).descFactorial (Fintype.card W) : ℝ) * (Q ω₀ : ℝ) ^ F.edgeSet.ncard := by
  have hdesc : ((X ω₀).descFactorial (Fintype.card W) : ℝ) =
      ((Fintype.card W).factorial : ℝ) * ((X ω₀).choose (Fintype.card W) : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (X ω₀) (Fintype.card W)
  have hfac_ne : ((Fintype.card W).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [condExpCopyCount_def, hdesc]
  field_simp [hfac_ne]

/-- Fubini disintegration of the upper tail `P₀(t < N_F^*)` when `X` and `Q` are independent. -/
theorem measureReal_gt_condExpCopyCount_eq_integral_of_indepFun
    {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (F : SimpleGraph W) {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval}
    (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) (hIndep : IndepFun X Q P₀) (t : ℝ) :
    P₀.real {ω₀ | t < condExpCopyCount F X Q ω₀} =
      ∫ ω₀, P₀.real {ω₁ | t < ((copyConst F : ℝ) / ((Fintype.card W).factorial : ℝ)) *
        ((X ω₁).descFactorial (Fintype.card W) : ℝ) * (Q ω₀ : ℝ) ^ F.edgeSet.ncard} ∂P₀ := by
  let v := Fintype.card W
  let e := F.edgeSet.ncard
  let c : ℝ := (copyConst F : ℝ) / (v.factorial : ℝ)
  have hX : Measurable X := measurable_fst.comp hXQ
  have hQ : Measurable Q := measurable_snd.comp hXQ
  have hQX : Measurable (fun ω₀ ↦ (Q ω₀, X ω₀)) := hQ.prodMk hX
  have _ : IsProbabilityMeasure (P₀.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hmap : P₀.map (fun ω₀ ↦ (Q ω₀, X ω₀)) = (P₀.map Q).prod (P₀.map X) :=
    (indepFun_iff_map_prod_eq_prod_map_map hQ.aemeasurable hX.aemeasurable).mp hIndep.symm
  let S : Set (unitInterval × ℕ) :=
    {p | t < c * (p.2.descFactorial v : ℝ) * (p.1 : ℝ) ^ e}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const
      (((measurable_of_countable (fun x : ℕ ↦ c * (x.descFactorial v : ℝ))).comp
        measurable_snd).mul ((measurable_subtype_coe.comp measurable_fst).pow_const e))
  have hpre : {ω₀ | t < condExpCopyCount F X Q ω₀} = (fun ω₀ ↦ (Q ω₀, X ω₀)) ⁻¹' S := by
    ext ω₀
    change (t < condExpCopyCount F X Q ω₀) ↔
      (t < c * ((X ω₀).descFactorial v : ℝ) * (Q ω₀ : ℝ) ^ e)
    rw [condExpCopyCount_eq_div_factorial_mul_descFactorial]
  have hslice_eq : ∀ q : unitInterval,
      (P₀.map X) (Prod.mk q ⁻¹' S) =
        P₀ {ω₁ | t < c * ((X ω₁).descFactorial v : ℝ) * (q : ℝ) ^ e} := fun q ↦ by
    rw [Measure.map_apply hX trivial]
    rfl
  have hm_slice : Measurable (fun q : unitInterval ↦ (P₀.map X) (Prod.mk q ⁻¹' S)) :=
    measurable_measure_prodMk_left hS_meas
  have hm_real : Measurable (fun q : unitInterval ↦
      P₀.real {ω₁ | t < c * ((X ω₁).descFactorial v : ℝ) * (q : ℝ) ^ e}) := by
    have hfun : (fun q : unitInterval ↦
        P₀.real {ω₁ | t < c * ((X ω₁).descFactorial v : ℝ) * (q : ℝ) ^ e}) =
        fun q ↦ ((P₀.map X) (Prod.mk q ⁻¹' S)).toReal := by
      ext q; rw [measureReal_def, hslice_eq]
    rw [hfun]
    exact hm_slice.ennreal_toReal
  have hlin : P₀ {ω₀ | t < condExpCopyCount F X Q ω₀} =
      ∫⁻ ω₀, P₀ {ω₁ | t < c * ((X ω₁).descFactorial v : ℝ) * (Q ω₀ : ℝ) ^ e} ∂P₀ := by
    rw [hpre, ← Measure.map_apply hQX hS_meas, hmap, Measure.prod_apply hS_meas,
      lintegral_map hm_slice hQ]
    congr 1 with ω₀
    exact hslice_eq (Q ω₀)
  have hofReal : (fun ω₀ ↦ ENNReal.ofReal
      (P₀.real {ω₁ | t < c * ((X ω₁).descFactorial v : ℝ) * (Q ω₀ : ℝ) ^ e})) =
      fun ω₀ ↦ P₀ {ω₁ | t < c * ((X ω₁).descFactorial v : ℝ) * (Q ω₀ : ℝ) ^ e} := by
    ext ω₀
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P₀ _)]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ measureReal_nonneg)
    (hm_real.comp hQ).aestronglyMeasurable, hofReal, ← hlin, measureReal_def]

private lemma fiber_scale_bounds {Ω₀ : Type*} {X : Ω₀ → ℕ} {v e : ℕ} (hv : 1 ≤ v)
    {c γ t : ℝ} (hc : 0 < c) (ht : 0 < t) {q : unitInterval} (hq : 0 < (q : ℝ)) :
    let u : ℝ := (t / (c * (q : ℝ) ^ e)) ^ (1 / (v : ℝ))
    0 < u ∧
      t ^ (γ / (v : ℝ)) = c ^ (γ / (v : ℝ)) * (q : ℝ) ^ ((γ / (v : ℝ)) * (e : ℝ)) * u ^ γ ∧
      {ω₁ | u + (v : ℝ) < (X ω₁ : ℝ)} ⊆
        {ω₁ | t < c * ((X ω₁).descFactorial v : ℝ) * (q : ℝ) ^ e} ∧
      {ω₁ | t < c * ((X ω₁).descFactorial v : ℝ) * (q : ℝ) ^ e} ⊆ {ω₁ | u < (X ω₁ : ℝ)} := by
  intro u
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  have hqe_pos : 0 < (q : ℝ) ^ e := pow_pos hq e
  have hdenom_pos : 0 < c * (q : ℝ) ^ e := mul_pos hc hqe_pos
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (div_pos ht hdenom_pos) _
  have huv : u ^ v = t / (c * (q : ℝ) ^ e) := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos ht hdenom_pos).le,
      one_div_mul_cancel hv_pos.ne', Real.rpow_one]
  have ht_eq : t = c * (q : ℝ) ^ e * u ^ (v : ℝ) := by
    rw [Real.rpow_natCast, huv, mul_div_cancel₀ _ hdenom_pos.ne']
  refine ⟨hu_pos, ?_, ?_, ?_⟩
  · calc t ^ (γ / (v : ℝ))
        = (c * (q : ℝ) ^ e * u ^ (v : ℝ)) ^ (γ / (v : ℝ)) := congr_arg (· ^ _) ht_eq
      _ = c ^ (γ / (v : ℝ)) * (q : ℝ) ^ ((γ / (v : ℝ)) * (e : ℝ)) * u ^ γ := by
          rw [Real.mul_rpow hdenom_pos.le (Real.rpow_nonneg hu_pos.le _),
            Real.mul_rpow hc.le hqe_pos.le, ← Real.rpow_natCast (q : ℝ) e,
            ← Real.rpow_mul q.2.1, mul_comm (e : ℝ) (γ / (v : ℝ)), ← Real.rpow_mul hu_pos.le,
            mul_div_cancel₀ γ hv_pos.ne']
  · intro ω₁ (hω₁ : u + (v : ℝ) < (X ω₁ : ℝ))
    have hv_lt_X : v < X ω₁ := by exact_mod_cast (lt_add_of_pos_left (v : ℝ) hu_pos).trans hω₁
    have hprod_lt : u ^ v < ((X ω₁).descFactorial v : ℝ) := by
      have hrange_ne : (Finset.range v).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
      calc u ^ v = ∏ _i ∈ Finset.range v, u := by simp
        _ < ∏ i ∈ Finset.range v, ((X ω₁ - i : ℕ) : ℝ) := by
            refine Finset.prod_lt_prod_of_nonempty₀ (fun _ _ ↦ hu_pos) (fun i hi ↦ ?_) hrange_ne
            have hiv : i < v := Finset.mem_range.mp hi
            rw [Nat.cast_sub (by omega : i ≤ X ω₁)]
            linarith [Nat.cast_lt (α := ℝ).mpr hiv]
        _ = ((X ω₁).descFactorial v : ℝ) := by
            rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    calc t = c * u ^ v * (q : ℝ) ^ e := by rw [huv]; field_simp [hdenom_pos.ne']
      _ < c * ((X ω₁).descFactorial v : ℝ) * (q : ℝ) ^ e :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hprod_lt hc) hqe_pos
  · intro ω₁ (hω₁ : t < c * ((X ω₁).descFactorial v : ℝ) * (q : ℝ) ^ e)
    have hdesc_le : ((X ω₁).descFactorial v : ℝ) ≤ (X ω₁ : ℝ) ^ v := by
      exact_mod_cast Nat.descFactorial_le_pow (X ω₁) v
    have hlt_pow : c * u ^ v * (q : ℝ) ^ e < c * (X ω₁ : ℝ) ^ v * (q : ℝ) ^ e := by
      calc c * u ^ v * (q : ℝ) ^ e = t := by rw [huv]; field_simp [hdenom_pos.ne']
        _ < c * ((X ω₁).descFactorial v : ℝ) * (q : ℝ) ^ e := hω₁
        _ ≤ c * (X ω₁ : ℝ) ^ v * (q : ℝ) ^ e :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdesc_le hc.le) hqe_pos.le
    have hupow : u ^ v < (X ω₁ : ℝ) ^ v :=
      lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_right hlt_pow hqe_pos.le) hc.le
    by_contra hnot
    exact hupow.not_ge (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_of_not_gt hnot) v)

private lemma fiber_rpow_mul_descFactorial_tail_le
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsFiniteMeasure P₀] {X : Ω₀ → ℕ}
    {v e : ℕ} (hv : 1 ≤ v) (he : 1 ≤ e) {c γ K : ℝ} (hc : 0 < c) (hγ : 0 < γ) (hK : 0 < K)
    (hXbd : ∀ u > 0, u ^ γ * P₀.real {ω₁ | u < (X ω₁ : ℝ)} ≤ K)
    {t : ℝ} (ht : 0 < t) (q : unitInterval) :
    t ^ (γ / (v : ℝ)) *
        P₀.real {ω₁ | t < c * ((X ω₁).descFactorial v : ℝ) * (q : ℝ) ^ e} ≤
      c ^ (γ / (v : ℝ)) * K := by
  let α : ℝ := γ / (v : ℝ)
  have hα_pos : 0 < α := div_pos hγ (Nat.cast_pos.mpr hv)
  by_cases hq0 : (q : ℝ) = 0
  · have hempty : {ω₁ | t < c * ((X ω₁).descFactorial v : ℝ) * (q : ℝ) ^ e} = ∅ := by
      ext ω₁
      simp only [hq0, zero_pow (by omega : e ≠ 0), mul_zero, Set.mem_empty_iff_false, iff_false]
      exact not_lt.mpr ht.le
    rw [hempty, measureReal_empty, mul_zero]
    exact mul_nonneg (Real.rpow_nonneg hc.le α) hK.le
  · have hq_pos : 0 < (q : ℝ) := lt_of_le_of_ne q.2.1 (Ne.symm hq0)
    obtain ⟨hu_pos, htα, -, hsub_up⟩ := fiber_scale_bounds (X := X) (e := e) (γ := γ) hv hc ht
      hq_pos
    let u : ℝ := (t / (c * (q : ℝ) ^ e)) ^ (1 / (v : ℝ))
    have hq_rpow_le : (q : ℝ) ^ (α * (e : ℝ)) ≤ 1 :=
      Real.rpow_le_one q.2.1 q.2.2 (mul_nonneg hα_pos.le (Nat.cast_nonneg e))
    calc t ^ α * P₀.real {ω₁ | t < c * ((X ω₁).descFactorial v : ℝ) * (q : ℝ) ^ e}
        ≤ (c ^ α * (q : ℝ) ^ (α * (e : ℝ)) * u ^ γ) * P₀.real {ω₁ | u < (X ω₁ : ℝ)} := by
          rw [← htα]
          exact mul_le_mul_of_nonneg_left (measureReal_mono hsub_up) (Real.rpow_nonneg ht.le α)
      _ = c ^ α * (q : ℝ) ^ (α * (e : ℝ)) * (u ^ γ * P₀.real {ω₁ | u < (X ω₁ : ℝ)}) := by ring
      _ ≤ c ^ α * 1 * K :=
          mul_le_mul (mul_le_mul_of_nonneg_left hq_rpow_le (Real.rpow_nonneg hc.le α))
            (hXbd u hu_pos) (mul_nonneg (Real.rpow_nonneg hu_pos.le γ) measureReal_nonneg)
            (mul_nonneg (Real.rpow_nonneg hc.le α) zero_le_one)
      _ = c ^ α * K := by ring

private lemma tendsto_fiber_rpow_mul_descFactorial_tail
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {X : Ω₀ → ℕ} {v e : ℕ} (hv : 1 ≤ v) (he : 1 ≤ e)
    {b c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (hXtail : Tendsto (fun u : ℝ ↦ u ^ γ * P₀.real {ω₁ | u < (X ω₁ : ℝ)}) atTop (𝓝 b))
    (q : unitInterval) :
    Tendsto
      (fun t : ℝ ↦
        t ^ (γ / (v : ℝ)) *
          P₀.real {ω₁ | t < c * ((X ω₁).descFactorial v : ℝ) * (q : ℝ) ^ e})
      atTop
      (𝓝 (b * c ^ (γ / (v : ℝ)) * (q : ℝ) ^ ((γ / (v : ℝ)) * (e : ℝ)))) := by
  let α : ℝ := γ / (v : ℝ)
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  have hαe_pos : 0 < α * (e : ℝ) := mul_pos (div_pos hγ hv_pos) (Nat.cast_pos.mpr he)
  by_cases hq0 : (q : ℝ) = 0
  · rw [show b * c ^ α * (q : ℝ) ^ (α * (e : ℝ)) = 0 by
      rw [hq0, Real.zero_rpow hαe_pos.ne', mul_zero]]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hempty : {ω₁ | t < c * ((X ω₁).descFactorial v : ℝ) * (q : ℝ) ^ e} = ∅ := by
      ext ω₁
      simp only [hq0, zero_pow (by omega : e ≠ 0), mul_zero, Set.mem_empty_iff_false, iff_false]
      exact not_lt.mpr ht.le
    rw [hempty, measureReal_empty, mul_zero]
  · have hq_pos : 0 < (q : ℝ) := lt_of_le_of_ne q.2.1 (Ne.symm hq0)
    have hdenom_pos : 0 < c * (q : ℝ) ^ e := mul_pos hc (pow_pos hq_pos e)
    let u : ℝ → ℝ := fun t ↦ (t / (c * (q : ℝ) ^ e)) ^ (1 / (v : ℝ))
    have hu_atTop : Tendsto u atTop atTop :=
      (tendsto_rpow_atTop (one_div_pos.mpr hv_pos)).comp
        (Tendsto.atTop_div_const hdenom_pos tendsto_id)
    have hu_shift_atTop : Tendsto (fun t ↦ u t + (v : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right atTop (v : ℝ) hu_atTop
    have hratio : Tendsto (fun t ↦ (u t / (u t + (v : ℝ))) ^ γ) atTop (𝓝 1) := by
      have hinv : Tendsto (fun z : ℝ ↦ (1 + (v : ℝ) / z)⁻¹) atTop (𝓝 1) := by
        have h0 : Tendsto (fun z : ℝ ↦ 1 + (v : ℝ) / z) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
        rw [add_zero] at h0
        simpa only [inv_one] using h0.inv₀ one_ne_zero
      have h1 : Tendsto (fun t ↦ u t / (u t + (v : ℝ))) atTop (𝓝 1) := by
        refine (hinv.comp hu_atTop).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hu_pos : 0 < u t := Real.rpow_pos_of_pos (div_pos ht hdenom_pos) _
        have huv_pos : 0 < u t + (v : ℝ) := add_pos hu_pos hv_pos
        dsimp only [Function.comp_apply]
        field_simp [hu_pos.ne', huv_pos.ne']
      simpa only [Function.comp_def, Real.one_rpow] using
        (Real.continuousAt_rpow_const 1 γ (Or.inl one_ne_zero)).tendsto.comp h1
    let Cq : ℝ := c ^ α * (q : ℝ) ^ (α * (e : ℝ))
    let U : ℝ → ℝ := fun t ↦ Cq * ((u t) ^ γ * P₀.real {ω₁ | u t < (X ω₁ : ℝ)})
    let L : ℝ → ℝ := fun t ↦ Cq * ((u t / (u t + (v : ℝ))) ^ γ *
      ((u t + (v : ℝ)) ^ γ * P₀.real {ω₁ | u t + (v : ℝ) < (X ω₁ : ℝ)}))
    have hU : Tendsto U atTop (𝓝 (b * c ^ α * (q : ℝ) ^ (α * (e : ℝ)))) := by
      simpa only [U, Cq, Function.comp_apply, show Cq * b = b * c ^ α * (q : ℝ) ^ (α * (e : ℝ))
        by dsimp only [Cq]; ring] using (hXtail.comp hu_atTop).const_mul Cq
    have hL : Tendsto L atTop (𝓝 (b * c ^ α * (q : ℝ) ^ (α * (e : ℝ)))) := by
      simpa only [L, Cq, one_mul, Function.comp_apply,
        show Cq * b = b * c ^ α * (q : ℝ) ^ (α * (e : ℝ)) by dsimp only [Cq]; ring] using
        (hratio.mul (hXtail.comp hu_shift_atTop)).const_mul Cq
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      obtain ⟨hu_pos, htα, hsub_low, -⟩ := fiber_scale_bounds (X := X) (e := e) (γ := γ) hv hc ht
        hq_pos
      have huv_pos : 0 < u t + (v : ℝ) := add_pos hu_pos hv_pos
      have hL_eq : L t = Cq * (u t) ^ γ * P₀.real {ω₁ | u t + (v : ℝ) < (X ω₁ : ℝ)} := by
        dsimp only [L]
        rw [Real.div_rpow hu_pos.le huv_pos.le, ← mul_assoc _ ((u t + (v : ℝ)) ^ γ),
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos huv_pos γ).ne', ← mul_assoc]
      rw [hL_eq, show t ^ α = Cq * (u t) ^ γ from htα]
      exact mul_le_mul_of_nonneg_left (measureReal_mono hsub_low)
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hc.le α)
          (Real.rpow_nonneg q.2.1 _)) (Real.rpow_nonneg hu_pos.le γ))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      obtain ⟨hu_pos, htα, -, hsub_up⟩ := fiber_scale_bounds (X := X) (e := e) (γ := γ) hv hc ht
        hq_pos
      rw [show t ^ α = Cq * (u t) ^ γ from htα, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (measureReal_mono hsub_up) (Real.rpow_nonneg hu_pos.le γ))
        (mul_nonneg (Real.rpow_nonneg hc.le α) (Real.rpow_nonneg q.2.1 _))

/-- If `X` and `Q` are independent with `P₀(Q > 0) > 0` and `t ^ γ * P₀(X > t) → b > 0` (`0 < γ`),
then `a := b * (a_F / v_F!) ^ α * E[Q ^ (α e_F)]` (`α = γ / v_F`) is strictly positive and
`t ^ α * P₀(N_F^* > t) → a` as `t → ∞`. -/
theorem tendsto_rpow_mul_condExpCopyCount_of_indepFun
    {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {F : SimpleGraph W} (hW : 1 ≤ Fintype.card W) (he : 1 ≤ F.edgeSet.ncard)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    (hIndep : IndepFun X Q P₀)
    (hQpos : 0 < P₀.real {ω₀ | (0 : ℝ) < (Q ω₀ : ℝ)})
    {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hXtail : Tendsto (fun t : ℝ ↦ t ^ γ * P₀.real {ω₀ | t < (X ω₀ : ℝ)}) atTop (𝓝 b)) :
    0 < b * ((copyConst F : ℝ) / ((Fintype.card W).factorial : ℝ)) ^
          (γ / (Fintype.card W : ℝ)) *
        (∫ ω₀, (Q ω₀ : ℝ) ^ ((γ / (Fintype.card W : ℝ)) * (F.edgeSet.ncard : ℝ)) ∂P₀) ∧
      Tendsto
        (fun t : ℝ ↦
          t ^ (γ / (Fintype.card W : ℝ)) * P₀.real {ω₀ | t < condExpCopyCount F X Q ω₀})
        atTop
        (𝓝 (b * ((copyConst F : ℝ) / ((Fintype.card W).factorial : ℝ)) ^
              (γ / (Fintype.card W : ℝ)) *
            (∫ ω₀, (Q ω₀ : ℝ) ^ ((γ / (Fintype.card W : ℝ)) * (F.edgeSet.ncard : ℝ)) ∂P₀))) := by
  let v := Fintype.card W
  let e := F.edgeSet.ncard
  let α : ℝ := γ / (v : ℝ)
  let c : ℝ := (copyConst F : ℝ) / (v.factorial : ℝ)
  have hX : Measurable X := measurable_fst.comp hXQ
  have hQ : Measurable Q := measurable_snd.comp hXQ
  have hX_real : Measurable (fun ω₀ ↦ (X ω₀ : ℝ)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hX
  have _ : IsProbabilityMeasure (P₀.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hW
  have hα_pos : 0 < α := div_pos hγ hv_pos
  have hc_pos : 0 < c :=
    div_pos (Nat.cast_pos.mpr (copyConst_pos F)) (Nat.cast_pos.mpr (Nat.factorial_pos v))
  have hintQ_pos : 0 < ∫ ω₀, (Q ω₀ : ℝ) ^ (α * (e : ℝ)) ∂P₀ :=
    integral_rpow_pos_of_measureReal_pos P₀ hQ hQpos (mul_nonneg hα_pos.le (Nat.cast_nonneg e))
  refine ⟨mul_pos (mul_pos hb (Real.rpow_pos_of_pos hc_pos α)) hintQ_pos, ?_⟩
  let μX : Measure ℝ := P₀.map (fun ω₀ ↦ (X ω₀ : ℝ))
  have hμX_prob : IsProbabilityMeasure μX :=
    (Measure.isProbabilityMeasure_map_iff hX_real.aemeasurable).mpr inferInstance
  have hμX_tail : Tendsto (fun u : ℝ ↦ u ^ γ * μX.real (Set.Ioi u)) atTop (𝓝 b) := by
    refine hXtail.congr fun u ↦ ?_
    rw [map_measureReal_apply hX_real measurableSet_Ioi]
    rfl
  obtain ⟨K, hK_pos, hK_bd⟩ :=
    ProbabilityTheory.SmallShape.exists_rpow_mul_le_of_tendsto hγ hμX_tail
  have hXbd : ∀ u > 0, u ^ γ * P₀.real {ω₁ | u < (X ω₁ : ℝ)} ≤ K := fun u hu ↦ by
    have h := hK_bd u hu
    rwa [map_measureReal_apply hX_real measurableSet_Ioi] at h
  let F_int : ℝ → Ω₀ → ℝ := fun t ω₀ ↦
    t ^ α * P₀.real {ω₁ | t < c * ((X ω₁).descFactorial v : ℝ) * (Q ω₀ : ℝ) ^ e}
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F_int t) P₀ := fun t ↦ by
    let S : Set (unitInterval × ℕ) :=
      {p | t < c * (p.2.descFactorial v : ℝ) * (p.1 : ℝ) ^ e}
    have hS_meas : MeasurableSet S :=
      measurableSet_lt measurable_const
        (((measurable_of_countable (fun x : ℕ ↦ c * (x.descFactorial v : ℝ))).comp
          measurable_snd).mul ((measurable_subtype_coe.comp measurable_fst).pow_const e))
    have hm_slice : Measurable (fun q : unitInterval ↦ ((P₀.map X) (Prod.mk q ⁻¹' S)).toReal) :=
      (measurable_measure_prodMk_left hS_meas).ennreal_toReal
    have hfun : F_int t = fun ω₀ ↦ t ^ α * ((P₀.map X) (Prod.mk (Q ω₀) ⁻¹' S)).toReal := by
      ext ω₀
      dsimp only [F_int]
      rw [Measure.map_apply hX trivial, ← measureReal_def]
      rfl
    rw [hfun]
    exact (measurable_const.mul (hm_slice.comp hQ)).aestronglyMeasurable
  have hdom : Tendsto (fun t : ℝ ↦ ∫ ω₀, F_int t ω₀ ∂P₀) atTop
      (𝓝 (∫ ω₀, b * c ^ α * (Q ω₀ : ℝ) ^ (α * (e : ℝ)) ∂P₀)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ c ^ α * K)
      (Eventually.of_forall hF_meas) ?_ (integrable_const (c ^ α * K)) ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      refine ae_of_all _ fun ω₀ ↦ ?_
      have hnn : 0 ≤ F_int t ω₀ :=
        mul_nonneg (Real.rpow_nonneg ht.le α) measureReal_nonneg
      rw [Real.norm_of_nonneg hnn]
      exact fiber_rpow_mul_descFactorial_tail_le P₀ hW he hc_pos hγ hK_pos hXbd ht (Q ω₀)
    · exact ae_of_all _ fun ω₀ ↦
        tendsto_fiber_rpow_mul_descFactorial_tail P₀ hW he hc_pos hγ hXtail (Q ω₀)
  have hint_eq : ∫ ω₀, b * c ^ α * (Q ω₀ : ℝ) ^ (α * (e : ℝ)) ∂P₀ =
      b * c ^ α * ∫ ω₀, (Q ω₀ : ℝ) ^ (α * (e : ℝ)) ∂P₀ :=
    integral_const_mul (b * c ^ α) _
  rw [hint_eq] at hdom
  refine hdom.congr fun t ↦ ?_
  dsimp only [F_int, c]
  rw [integral_const_mul, ← measureReal_gt_condExpCopyCount_eq_integral_of_indepFun P₀ F hXQ hIndep]

/-- If `Y` is integrable and `t ^ γ * P₀(Y > t) → b` with `0 < b`, then necessarily `1 < γ`. -/
theorem one_lt_of_integrable_of_tendsto_rpow_mul
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    {Y : Ω₀ → ℝ} (hYint : Integrable Y P₀) {b γ : ℝ} (hb : 0 < b)
    (htail : Tendsto (fun t : ℝ ↦ t ^ γ * P₀.real {ω₀ | t < Y ω₀}) atTop (𝓝 b)) :
    1 < γ := by
  by_contra hnot
  have hγ_le : γ ≤ 1 := le_of_not_gt hnot
  have hYm : AEMeasurable Y P₀ := hYint.aemeasurable
  let f : ℕ → Ω₀ → ℝ := fun k ↦ {ω₀ | (k : ℝ) < Y ω₀}.indicator Y
  have hf_meas : ∀ k : ℕ, AEStronglyMeasurable (f k) P₀ := fun k ↦ by
    refine AEStronglyMeasurable.congr
      (f := {ω₀ | (k : ℝ) < hYm.mk Y ω₀}.indicator (hYm.mk Y))
      (hYm.measurable_mk.indicator
        (measurableSet_lt measurable_const hYm.measurable_mk)).aestronglyMeasurable ?_
    filter_upwards [hYm.ae_eq_mk] with ω₀ hω₀
    dsimp only [f]
    by_cases hk : ω₀ ∈ {ω₀' | (k : ℝ) < Y ω₀'}
    · have hk' : ω₀ ∈ {ω₀' | (k : ℝ) < hYm.mk Y ω₀'} :=
        Set.mem_ofPred.mpr (hω₀ ▸ Set.mem_ofPred.mp hk)
      rw [Set.indicator_of_mem hk', Set.indicator_of_mem hk, hω₀]
    · have hk' : ω₀ ∉ {ω₀' | (k : ℝ) < hYm.mk Y ω₀'} := fun h' ↦
        hk (Set.mem_ofPred.mpr (hω₀.symm ▸ Set.mem_ofPred.mp h'))
      rw [Set.indicator_of_notMem hk', Set.indicator_of_notMem hk]
  have htail_zero : Tendsto (fun k : ℕ ↦ ∫ ω₀, f k ω₀ ∂P₀) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : Ω₀, (0 : ℝ) ∂P₀ by simp]
    refine tendsto_integral_of_dominated_convergence (fun ω₀ ↦ ‖Y ω₀‖) hf_meas hYint.norm
      (fun k ↦ ae_of_all _ fun ω₀ ↦ ?_)
      (ae_of_all _ fun ω₀ ↦ tendsto_const_nhds.congr' ?_)
    · dsimp only [f]
      rw [Set.indicator_apply]
      split_ifs <;> simp
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Y ω₀)] with k hk
      dsimp only [f]
      rw [Set.indicator_apply]
      split_ifs with hlt
      · exact absurd (Set.mem_ofPred.mp hlt) hk.not_gt
      · rfl
  have hlim_nat : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ γ * P₀.real {ω₀ | (k : ℝ) < Y ω₀})
      atTop (𝓝 b) :=
    htail.comp tendsto_natCast_atTop_atTop
  have hgt_half : ∀ᶠ k : ℕ in atTop,
      b / 2 < (k : ℝ) ^ γ * P₀.real {ω₀ | (k : ℝ) < Y ω₀} :=
    hlim_nat.eventually (Ioi_mem_nhds (half_lt_self hb))
  have hlt_half : ∀ᶠ k : ℕ in atTop, ∫ ω₀, f k ω₀ ∂P₀ < b / 2 :=
    htail_zero.eventually (Iio_mem_nhds (half_pos hb))
  obtain ⟨k, hk1, hk_gt, hk_lt⟩ :=
    ((eventually_ge_atTop 1).and (hgt_half.and hlt_half)).exists
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  have hrpow_le : (k : ℝ) ^ γ ≤ (k : ℝ) := by
    calc (k : ℝ) ^ γ ≤ (k : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk_ge1 hγ_le
      _ = (k : ℝ) := Real.rpow_one _
  have hmarkov : (k : ℝ) * P₀.real {ω₀ | (k : ℝ) < Y ω₀} ≤ ∫ ω₀, f k ω₀ ∂P₀ := by
    have hf_int : Integrable (f k) P₀ :=
      Integrable.mono' hYint.norm (hf_meas k) (ae_of_all _ fun ω₀ ↦ by
        dsimp only [f]; rw [Set.indicator_apply]; split_ifs <;> simp)
    have hf_nn : 0 ≤ᵐ[P₀] f k := ae_of_all _ fun ω₀ ↦
      Set.indicator_nonneg (fun _ hlt ↦ (Nat.cast_nonneg k).trans (Set.mem_ofPred.mp hlt).le) ω₀
    have hsub : {ω₀ | (k : ℝ) < Y ω₀} ⊆
        {ω₀ | ENNReal.ofReal (k : ℝ) ≤ ENNReal.ofReal (f k ω₀)} := fun ω₀ hω₀ ↦ by
      refine Set.mem_ofPred.mpr ?_
      dsimp only [f]
      rw [Set.indicator_of_mem hω₀]
      exact ENNReal.ofReal_le_ofReal (Set.mem_ofPred.mp hω₀).le
    have hlin : ENNReal.ofReal (k : ℝ) * P₀ {ω₀ | (k : ℝ) < Y ω₀} ≤
        ENNReal.ofReal (∫ ω₀, f k ω₀ ∂P₀) := by
      calc ENNReal.ofReal (k : ℝ) * P₀ {ω₀ | (k : ℝ) < Y ω₀}
          ≤ ENNReal.ofReal (k : ℝ) *
              P₀ {ω₀ | ENNReal.ofReal (k : ℝ) ≤ ENNReal.ofReal (f k ω₀)} :=
            mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
        _ ≤ ∫⁻ ω₀, ENNReal.ofReal (f k ω₀) ∂P₀ :=
            mul_meas_ge_le_lintegral₀ (hf_meas k).aemeasurable.ennreal_ofReal _
        _ = ENNReal.ofReal (∫ ω₀, f k ω₀ ∂P₀) :=
            (ofReal_integral_eq_lintegral_ofReal hf_int hf_nn).symm
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg k), ← measureReal_def,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hf_nn)] at htoReal
  have h1 : (k : ℝ) ^ γ * P₀.real {ω₀ | (k : ℝ) < Y ω₀} ≤
      (k : ℝ) * P₀.real {ω₀ | (k : ℝ) < Y ω₀} :=
    mul_le_mul_of_nonneg_right hrpow_le measureReal_nonneg
  linarith

/-- For any `2`-vertex-connected finite graph `F` and `1 < γ`, `(γ / v_F) * e_F > 1`. -/
theorem one_lt_div_card_mul_ncard_edgeSet {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hF : F.IsVertexConnected 2) {γ : ℝ} (hγ1 : 1 < γ) :
    1 < (γ / (Fintype.card W : ℝ)) * (F.edgeSet.ncard : ℝ) := by
  have hv3 : 3 ≤ Fintype.card W := by
    have := hF.add_one_le_natCard
    rwa [Nat.card_eq_fintype_card] at this
  have hve : (Fintype.card W : ℝ) ≤ (F.edgeSet.ncard : ℝ) :=
    Nat.cast_le.mpr (card_le_ncard_edgeSet_of_isTwoConnected hF)
  have hv_pos : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr (by omega)
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ1
  calc (1 : ℝ) < γ := hγ1
    _ = (γ / (Fintype.card W : ℝ)) * (Fintype.card W : ℝ) :=
        (div_mul_cancel₀ γ hv_pos.ne').symm
    _ ≤ (γ / (Fintype.card W : ℝ)) * (F.edgeSet.ncard : ℝ) :=
        mul_le_mul_of_nonneg_left hve (div_nonneg hγ_pos.le hv_pos.le)

/-- Under a power-law right tail `t ^ γ * P₀(X > t) → b` with `1 < γ` and
`1 + (v_F - 1)(1 - 1 / (α e_F)) < γ` (`α = γ / v_F`) for a `2`-vertex-connected graph `F`,
both `E[X] < ∞` and all stable-regime mixed moments `E[X^{1 + s(1 - 1/(α e_F))} Q^s]`
(`1 ≤ s ≤ v_F - 1`) hold. -/
theorem integrable_stable_moments_of_tail
    {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {F : SimpleGraph W} (hF : F.IsVertexConnected 2)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {b γ : ℝ} (hγ1 : 1 < γ)
    (hXtail : Tendsto (fun t : ℝ ↦ t ^ γ * P₀.real {ω₀ | t < (X ω₀ : ℝ)}) atTop (𝓝 b))
    (hxxx : 1 + ((Fintype.card W : ℝ) - 1) *
      (1 - 1 / ((γ / (Fintype.card W : ℝ)) * (F.edgeSet.ncard : ℝ))) < γ) :
    Integrable (fun ω₀ ↦ (X ω₀ : ℝ)) P₀ ∧
      ∀ s ∈ Finset.Icc 1 (Fintype.card W - 1),
        Integrable (fun ω₀ ↦
          (X ω₀ : ℝ) ^
              (1 + (s : ℝ) * (1 - 1 / ((γ / (Fintype.card W : ℝ)) * (F.edgeSet.ncard : ℝ)))) *
            (Q ω₀ : ℝ) ^ s) P₀ := by
  have hX : Measurable X := measurable_fst.comp hXQ
  have hQ : Measurable Q := measurable_snd.comp hXQ
  have hX_real : Measurable (fun ω₀ ↦ (X ω₀ : ℝ)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hX
  have hXint : Integrable (fun ω₀ ↦ (X ω₀ : ℝ)) P₀ :=
    integrable_of_tendsto_rpow_mul (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
      hX_real.aemeasurable hγ1 hXtail
  refine ⟨hXint, fun s hs ↦ ?_⟩
  rw [Finset.mem_Icc] at hs
  have hv3 : 3 ≤ Fintype.card W := by
    have := hF.add_one_le_natCard
    rwa [Nat.card_eq_fintype_card] at this
  let αe : ℝ := (γ / (Fintype.card W : ℝ)) * (F.edgeSet.ncard : ℝ)
  have hαe_gt1 : 1 < αe := one_lt_div_card_mul_ncard_edgeSet hF hγ1
  have h1_sub_pos : 0 < 1 - 1 / αe := by
    have hdiv_lt1 : 1 / αe < 1 := (div_lt_one (zero_lt_one.trans hαe_gt1)).mpr hαe_gt1
    linarith
  let p : ℝ := 1 + (s : ℝ) * (1 - 1 / αe)
  have hp0 : 0 ≤ p := by
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have hmul_nn : 0 ≤ (s : ℝ) * (1 - 1 / αe) := mul_nonneg hs_nn h1_sub_pos.le
    dsimp only [p]
    linarith
  have hpγ : p < γ := by
    have hs_le : (s : ℝ) ≤ (Fintype.card W : ℝ) - 1 := by
      have h1 : (s : ℝ) ≤ ((Fintype.card W - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hs.2
      rwa [Nat.cast_sub (by omega : 1 ≤ Fintype.card W), Nat.cast_one] at h1
    have hmul_le : (s : ℝ) * (1 - 1 / αe) ≤ ((Fintype.card W : ℝ) - 1) * (1 - 1 / αe) :=
      mul_le_mul_of_nonneg_right hs_le h1_sub_pos.le
    dsimp only [p, αe] at hmul_le ⊢
    linarith
  have hXp : Integrable (fun ω₀ ↦ (X ω₀ : ℝ) ^ p) P₀ :=
    integrable_rpow_of_tendsto_rpow_mul (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
      hX_real.aemeasurable hXtail hp0 hpγ
  have hm : Measurable (fun ω₀ ↦ (X ω₀ : ℝ) ^ p * (Q ω₀ : ℝ) ^ s) :=
    (hX_real.pow_const p).mul ((hQ.subtype_coe).pow_const s)
  refine Integrable.mono' hXp hm.aestronglyMeasurable (ae_of_all _ fun ω₀ ↦ ?_)
  have hnn : 0 ≤ (X ω₀ : ℝ) ^ p * (Q ω₀ : ℝ) ^ s :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) p) (pow_nonneg (Q ω₀).2.1 s)
  rw [Real.norm_of_nonneg hnn]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg _) p)
    (pow_le_one₀ (Q ω₀).2.1 (Q ω₀).2.2)

end StableReductions

end Papers.arxiv_2107_02683
