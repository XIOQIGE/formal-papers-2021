module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Hanin, "Random neural networks in the
   infinite width limit as Gaussian processes", arXiv:2107.01562,
   https://arxiv.org/abs/2107.01562, DOI: https://doi.org/10.1214/23-aap1933. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Tight
public import Papers.arxiv_2107_01562.NetworkDefs

import PaperLib.Probability.Process.MetricKolmogorovChentsov
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Papers.arxiv_2107_01562.MomentsAndPrep

/-!
# Tightness, Hölder Equicontinuity, and Smooth Equi-Lipschitz Bounds

Uniform high-probability `γ`-Hölder equicontinuity and equiboundedness, tightness of network
pre-activation laws on `C(T, ℝ^{nOut})`, and the smooth `C¹` equi-Lipschitz repair for random
fully connected neural networks.

## Main declarations

- `Papers.«arxiv-2107.01562».preActContOut` (with `_def`, `_apply`, `continuous_`, `measurable_`,
  `norm_..._eq`, `enorm_..._eq`, `dist_..._eq`, `edist_..._eq`): output-cast continuous network
  realization into `C(T, ℝ^{nOut})`.
- `Papers.«arxiv-2107.01562».exists_holder_and_norm_bound_prob_ge_netMeasure`:
  uniform high-probability `γ`-Hölder equicontinuity and supremum norm bound for any `γ ∈ (0, 1)`
  under `IsPolyBoundedAbsCont`.
- `Papers.«arxiv-2107.01562».isTightMeasureSet_preActContOut_netMeasure`:
  tightness of the pushforward laws of `preActContOut` on `C(T, ℝ^{nOut})` across all positive
  hidden-layer width tuples.
- `Papers.«arxiv-2107.01562».isPolyBoundedAbsCont_of_differentiable_deriv`:
  deduces `IsPolyBoundedAbsCont σ` from global differentiability and
  `IsPolyBoundedAbsCont (deriv σ)`.
- `Papers.«arxiv-2107.01562».exists_lipschitz_and_norm_bound_prob_ge_netMeasure_of_smooth`:
  uniform high-probability Lipschitz (`γ = 1`) and supremum norm bound for smooth `C¹` activations
  with `IsPolyBoundedAbsCont (deriv σ)`.
- `Papers.«arxiv-2107.01562».exists_lipschitz_and_norm_bound_prob_ge_netMeasure_sin_witness`:
  non-vacuity witness on the smooth non-linear activation `Real.sin`.

## Source correspondence

Formalizes the repaired tightness and high-probability equicontinuity results corresponding to
Proposition 2.2 (Eq. (2.1), Section 2.2) of Boris Hanin, *Random Neural Networks in the Infinite
Width Limit as Gaussian Processes* (`NN_GP.tex`).

## Formalization notes

Proposition 2.2 (Eq. (2.1)) asserts a uniform high-probability Lipschitz (`γ = 1`) bound under
the general activation hypothesis Eq. (1.2) (`IsPolyBoundedAbsCont`). Here we establish both the
universal repaired form—uniform high-probability `γ`-Hölder equicontinuity for every `γ ∈ (0, 1)`
together with tightness of laws in `C(T, ℝ^{nOut})` under `IsPolyBoundedAbsCont`—and the exact
`γ = 1` equi-Lipschitz bound under the stronger `C¹` hypothesis `Differentiable ℝ σ` and
`IsPolyBoundedAbsCont (deriv σ)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2107_01562

/-! ### Output-cast continuous realization `preActContOut` -/

section PreActContOut

variable (σ : ℝ → ℝ) (hσ : Continuous σ) (C_W : ℝ) {n₀ nOut L : ℕ}
  (w : Fin L → ℕ) (T : Set (EuclideanSpace ℝ (Fin n₀)))

/-- Canonical continuous realization `NetParams (fullWidths n₀ nOut w) → C(T, ℝ^{nOut})` obtained
by restricting `preAct` to `T` and casting the final layer width to `nOut` via `fullWidths_last`. -/
noncomputable def preActContOut (θ : NetParams (fullWidths n₀ nOut w)) :
    C(T, EuclideanSpace ℝ (Fin nOut)) :=
  ⟨fun x ↦ WithLp.toLp 2 fun i : Fin nOut ↦
      preAct σ C_W (fullWidths n₀ nOut w) θ x.1 (Fin.cast (fullWidths_last n₀ nOut w).symm i),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (PiLp.continuous_apply 2 _ (Fin.cast (fullWidths_last n₀ nOut w).symm i)).comp
        ((continuous_preAct hσ C_W (fullWidths n₀ nOut w) θ).comp continuous_subtype_val))⟩

theorem preActContOut_def (θ : NetParams (fullWidths n₀ nOut w)) :
    preActContOut σ hσ C_W w T θ =
      ⟨fun x ↦ WithLp.toLp 2 fun i : Fin nOut ↦
          preAct σ C_W (fullWidths n₀ nOut w) θ x.1 (Fin.cast (fullWidths_last n₀ nOut w).symm i),
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
          (PiLp.continuous_apply 2 _ (Fin.cast (fullWidths_last n₀ nOut w).symm i)).comp
            ((continuous_preAct hσ C_W (fullWidths n₀ nOut w) θ).comp continuous_subtype_val))⟩ :=
  rfl

@[simp, grind =]
theorem preActContOut_apply (θ : NetParams (fullWidths n₀ nOut w)) (x : T) (i : Fin nOut) :
    preActContOut σ hσ C_W w T θ x i =
      preAct σ C_W (fullWidths n₀ nOut w) θ x.1 (Fin.cast (fullWidths_last n₀ nOut w).symm i) := rfl

/-- `θ ↦ preActContOut` is continuous into `C(T, ℝ^{nOut})` with the compact-open topology. -/
theorem continuous_preActContOut : Continuous (preActContOut (nOut := nOut) σ hσ C_W w T) := by
  have hval : Continuous (fun q : NetParams (fullWidths n₀ nOut w) × T ↦
      (q.2.1 : EuclideanSpace ℝ (Fin (fullWidths n₀ nOut w 0)))) :=
    (continuous_subtype_val : Continuous fun x : T ↦ x.1).comp continuous_snd
  exact ContinuousMap.continuous_of_continuous_uncurry _ <|
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (PiLp.continuous_apply 2 _ (Fin.cast (fullWidths_last n₀ nOut w).symm i)).comp <|
        (continuous_preAct_uncurry hσ C_W (fullWidths n₀ nOut w)).comp
          (continuous_fst.prodMk hval))

/-- `θ ↦ preActContOut` is Borel measurable into `C(T, ℝ^{nOut})`. -/
theorem measurable_preActContOut : Measurable (preActContOut (nOut := nOut) σ hσ C_W w T) :=
  (continuous_preActContOut (nOut := nOut) σ hσ C_W w T).measurable

private lemma norm_toLp_finCast {m k : ℕ} (h : m = k) (v : EuclideanSpace ℝ (Fin m)) :
    ‖(WithLp.toLp 2 fun i : Fin k ↦ v (Fin.cast h.symm i) : EuclideanSpace ℝ (Fin k))‖ = ‖v‖ := by
  subst h; rfl

private lemma dist_toLp_finCast {m k : ℕ} (h : m = k) (u v : EuclideanSpace ℝ (Fin m)) :
    dist (WithLp.toLp 2 fun i : Fin k ↦ u (Fin.cast h.symm i) : EuclideanSpace ℝ (Fin k))
      (WithLp.toLp 2 fun i : Fin k ↦ v (Fin.cast h.symm i)) = dist u v := by subst h; rfl

/-- `preActContOut` preserves Euclidean norms pointwise relative to `preAct`. -/
theorem norm_preActContOut_eq (θ : NetParams (fullWidths n₀ nOut w)) (x : T) :
    ‖preActContOut σ hσ C_W w T θ x‖ = ‖preAct σ C_W (fullWidths n₀ nOut w) θ x.1‖ :=
  norm_toLp_finCast (fullWidths_last n₀ nOut w) (preAct σ C_W (fullWidths n₀ nOut w) θ x.1)

/-- `preActContOut` preserves extended norms pointwise relative to `preAct`. -/
theorem enorm_preActContOut_eq (θ : NetParams (fullWidths n₀ nOut w)) (x : T) :
    ‖preActContOut σ hσ C_W w T θ x‖ₑ = ‖preAct σ C_W (fullWidths n₀ nOut w) θ x.1‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_preActContOut_eq]

/-- `preActContOut` preserves Euclidean distances pointwise relative to `preAct`. -/
theorem dist_preActContOut_eq (θ : NetParams (fullWidths n₀ nOut w)) (x y : T) :
    dist (preActContOut σ hσ C_W w T θ x) (preActContOut σ hσ C_W w T θ y) =
      dist (preAct σ C_W (fullWidths n₀ nOut w) θ x.1)
        (preAct σ C_W (fullWidths n₀ nOut w) θ y.1) :=
  dist_toLp_finCast (fullWidths_last n₀ nOut w) _ _

/-- `preActContOut` preserves extended distances pointwise relative to `preAct`. -/
theorem edist_preActContOut_eq (θ : NetParams (fullWidths n₀ nOut w)) (x y : T) :
    edist (preActContOut σ hσ C_W w T θ x) (preActContOut σ hσ C_W w T θ y) =
      edist (preAct σ C_W (fullWidths n₀ nOut w) θ x.1)
        (preAct σ C_W (fullWidths n₀ nOut w) θ y.1) := by
  rw [edist_dist, edist_dist, dist_preActContOut_eq]

end PreActContOut

/-! ### Repaired high-probability Hölder equicontinuity and tightness on `C(T, ℝ^{nOut})` -/

/-- **Uniform High-Probability Hölder Equicontinuity and Equiboundedness**: for any activation
satisfying `IsPolyBoundedAbsCont`, centered unit-variance finite-all-moments weight laws `μ₁` and
`μDeep`, `0 ≤ C_W`, `C_b : ℝ≥0`, compact `T ⊆ ℝ^{n₀}`, Hölder exponent `γ ∈ (0, 1)`, and tolerance
`ε > 0`, there exists `C > 0` independent of all hidden-layer widths `w` such that the network
realization on `T` is simultaneously `γ`-Hölder with constant `C` and bounded in norm by `C` with
probability at least `1 - ENNReal.ofReal ε`. -/
theorem exists_holder_and_norm_bound_prob_ge_netMeasure
    {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0)
    {n₀ nOut L : ℕ} {T : Set (EuclideanSpace ℝ (Fin n₀))} (hT : IsCompact T)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (w : Fin L → ℕ), (∀ l, 0 < w l) →
      1 - ENNReal.ofReal ε ≤
        netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut w)
          {θ | (∀ s t : T, dist (preAct σ C_W (fullWidths n₀ nOut w) θ s.1)
                  (preAct σ C_W (fullWidths n₀ nOut w) θ t.1) ≤ C * dist s t ^ γ) ∧
                (∀ t : T, ‖preAct σ C_W (fullWidths n₀ nOut w) θ t.1‖ ≤ C)} := by
  have _ := hμ₁.isProbabilityMeasure; have _ := hμDeep.isProbabilityMeasure
  set p : ℕ := 2 * (Nat.ceil ((n₀ : ℝ) / (1 - γ)) + 1)
  have hp_even : Even p := even_two_mul _; have hp2 : 2 ≤ p := by omega
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  have hceil_nn : (0 : ℝ) ≤ (Nat.ceil ((n₀ : ℝ) / (1 - γ)) : ℝ) := Nat.cast_nonneg _
  have hdiv_lt : (n₀ : ℝ) / (1 - γ) < (p : ℝ) :=
    (Nat.le_ceil _).trans_lt (by dsimp only [p]; push_cast; linarith)
  have hq : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n₀)) : ℝ) < (p : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    exact ((le_div_iff₀ h1γ_pos).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n₀])).trans_lt hdiv_lt
  have hγ_lt : γ < ((p : ℝ) - (Module.finrank ℝ (EuclideanSpace ℝ (Fin n₀)) : ℝ)) / (p : ℝ) := by
    rw [finrank_euclideanSpace_fin, lt_div_iff₀ (by positivity : (0 : ℝ) < (p : ℝ))]
    linarith [(div_lt_iff₀ h1γ_pos).mp hdiv_lt]
  obtain ⟨M, hkol, hnorm⟩ := exists_uniform_kolmogorov_increment_bound_netMeasure
    hσ hμ₁ hμDeep hCW C_b (nOut := nOut) (L := L) hT hp_even hp2
  obtain ⟨C, hC_pos, hprob⟩ := ProbabilityTheory.exists_holder_and_norm_bound_prob_ge_of_kolmogorov
    hT hp1 hq hγ0 hγ_lt M M hε
  refine ⟨C, hC_pos, fun w hw ↦ ?_⟩
  let X := preActCont σ hσ.continuous C_W (fullWidths n₀ nOut w) T
  have hX := continuous_preActCont σ hσ.continuous C_W (fullWidths n₀ nOut w) T
  exact hprob (P := netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut w)) X
    (fun s t ↦ (((continuous_eval_const s).edist (continuous_eval_const t)).comp hX).measurable)
    (fun t ↦ (continuous_eNorm.comp ((continuous_eval_const t).comp hX)).measurable)
    (hkol w hw) (hnorm w hw)

/-- **Tightness of Pre-Activation Laws on `C(T, ℝ^{nOut})`**: under `IsPolyBoundedAbsCont` and
centered unit-variance finite-all-moments weight distributions, the family of pushforward laws of
`preActContOut` across all positive hidden-layer width tuples `w : Fin L → ℕ` is tight in
`C(T, ℝ^{nOut})`. -/
theorem isTightMeasureSet_preActContOut_netMeasure
    {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0)
    {n₀ nOut L : ℕ} {T : Set (EuclideanSpace ℝ (Fin n₀))} (hT : IsCompact T) :
    IsTightMeasureSet (Set.range fun w : {w : Fin L → ℕ // ∀ l, 0 < w l} ↦
      (netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut w.1)).map
        (preActContOut σ hσ.continuous C_W w.1 T)) := by
  set p : ℕ := 2 * (n₀ + 1); have hp_even : Even p := even_two_mul _; have hp2 : 2 ≤ p := by omega
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hq : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n₀)) : ℝ) < (p : ℝ) := by
    rw [finrank_euclideanSpace_fin]; exact_mod_cast (by omega : n₀ < p)
  obtain ⟨M, hkol, hnorm⟩ := exists_uniform_kolmogorov_increment_bound_netMeasure
    hσ hμ₁ hμDeep hCW C_b (nOut := nOut) (L := L) hT hp_even hp2
  refine ProbabilityTheory.isTightMeasureSet_continuousMap_of_kolmogorov hT hp1 hq
    (M := M) (B := M) (P := fun w : {w : Fin L → ℕ // ∀ l, 0 < w l} ↦
      netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut w.1))
    (fun w ↦ preActContOut σ hσ.continuous C_W w.1 T)
    (fun w ↦ measurable_preActContOut (nOut := nOut) σ hσ.continuous C_W w.1 T)
    (fun w s t ↦ by simp_rw [edist_preActContOut_eq]; exact hkol w.1 w.2 s t)
    (fun w t ↦ by simp_rw [enorm_preActContOut_eq]; exact hnorm w.1 w.2 t)

/-! ### Smooth `C¹` activation helper and directional derivatives -/

/-- If `σ : ℝ → ℝ` is differentiable everywhere and `deriv σ` satisfies `IsPolyBoundedAbsCont`,
then `σ` itself satisfies `IsPolyBoundedAbsCont`. -/
theorem isPolyBoundedAbsCont_of_differentiable_deriv {σ : ℝ → ℝ}
    (hσ_diff : Differentiable ℝ σ) (hσ' : IsPolyBoundedAbsCont (deriv σ)) :
    IsPolyBoundedAbsCont σ := by
  refine ⟨fun a b ↦ ?_, ?_⟩
  · obtain ⟨K, hK⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
      hσ'.continuous.continuousOn
    exact ((convex_uIcc a b).lipschitzOnWith_of_nnNorm_deriv_le (fun x _ ↦ hσ_diff x) fun x hx ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
      exact (hK x hx).trans (le_max_left K 0)).absolutelyContinuousOnInterval
  · obtain ⟨C, k, hC, hbound⟩ := hσ'.exists_nat_poly_bound
    refine ⟨((k + 1 : ℕ) : ℝ), by positivity, ?_⟩
    have hden_pos : ∀ x : ℝ, 0 < 1 + |x| ^ ((k + 1 : ℕ) : ℝ) := fun x ↦
      add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg (abs_nonneg x) _)
    have hmeas : AEStronglyMeasurable
        (fun x : ℝ ↦ deriv σ x / (1 + |x| ^ ((k + 1 : ℕ) : ℝ))) volume :=
      (hσ'.continuous.div (continuous_const.add
        (continuous_abs.rpow_const fun _ ↦ Or.inr (Nat.cast_nonneg _)))
        fun x ↦ ne_of_gt (hden_pos x)).aestronglyMeasurable
    rw [eLpNorm_exponent_top hmeas]
    refine eLpNormEssSup_lt_top_of_ae_bound (C := 2 * C) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hden_pos x), div_le_iff₀ (hden_pos x),
      Real.rpow_natCast]
    have hpow_le : 1 + |x| ^ k ≤ 2 * (1 + |x| ^ (k + 1)) := by
      rcases le_total |x| 1 with hx1 | hx1
      · linarith [pow_le_one₀ (abs_nonneg x) hx1 (n := k), pow_nonneg (abs_nonneg x) (k + 1)]
      · linarith [pow_le_pow_right₀ hx1 (Nat.le_add_right k 1), pow_nonneg (abs_nonneg x) (k + 1)]
    nlinarith [hbound x, hpow_le, hC]

private noncomputable def dPreAct (σ : ℝ → ℝ) (C_W : ℝ) :
    ∀ {d : ℕ} (n : Fin (d + 2) → ℕ),
      NetParams n → EuclideanSpace ℝ (Fin (n 0)) → EuclideanSpace ℝ (Fin (n 0)) →
        EuclideanSpace ℝ (Fin (n (Fin.last (d + 1))))
  | 0, n, θ, _, v =>
      WithLp.toLp 2 fun i ↦ Real.sqrt (C_W / (n 0 : ℝ)) * ∑ j : Fin (n 0), θ.1 i j * v j
  | d + 1, n, θ, x, v =>
      WithLp.toLp 2 fun i ↦ Real.sqrt (C_W / (n (Fin.last (d + 1)).castSucc : ℝ)) *
        ∑ j : Fin (n (Fin.last (d + 1)).castSucc), θ.2.1 i j *
          (deriv σ (preAct σ C_W (Fin.init n) θ.1 x j) * dPreAct σ C_W (Fin.init n) θ.1 x v j)

private lemma dPreAct_zero_apply (σ : ℝ → ℝ) (C_W : ℝ) (n : Fin 2 → ℕ) (θ : NetParams n)
    (x v : EuclideanSpace ℝ (Fin (n 0))) (i : Fin (n (Fin.last 1))) :
    dPreAct σ C_W n θ x v i = Real.sqrt (C_W / (n 0 : ℝ)) * ∑ j : Fin (n 0), θ.1 i j * v j := rfl

private lemma dPreAct_succ_apply (σ : ℝ → ℝ) (C_W : ℝ) {d : ℕ} (n : Fin (d + 3) → ℕ)
    (θ : NetParams n) (x v : EuclideanSpace ℝ (Fin (n 0))) (i : Fin (n (Fin.last (d + 2)))) :
    dPreAct σ C_W n θ x v i = Real.sqrt (C_W / (n (Fin.last (d + 1)).castSucc : ℝ)) *
      ∑ j : Fin (n (Fin.last (d + 1)).castSucc), θ.2.1 i j *
        (deriv σ (preAct σ C_W (Fin.init n) θ.1 x j) * dPreAct σ C_W (Fin.init n) θ.1 x v j) := rfl

private lemma dPreAct_add (σ : ℝ → ℝ) (C_W : ℝ) :
    ∀ {d : ℕ} (n : Fin (d + 2) → ℕ) (θ : NetParams n) (x v w : EuclideanSpace ℝ (Fin (n 0))),
      dPreAct σ C_W n θ x (v + w) = dPreAct σ C_W n θ x v + dPreAct σ C_W n θ x w
  | 0, n, θ, x, v, w => by
      ext i; simp only [dPreAct_zero_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  | _ + 1, n, (θ₁, θ₂), x, v, w => by
      let x' : EuclideanSpace ℝ (Fin (Fin.init n 0)) := x
      let v' : EuclideanSpace ℝ (Fin (Fin.init n 0)) := v
      let w' : EuclideanSpace ℝ (Fin (Fin.init n 0)) := w
      have hih := dPreAct_add σ C_W (Fin.init n) θ₁ x' v' w'
      ext i
      change Real.sqrt _ * ∑ j, θ₂.1 i j * (deriv σ (preAct σ C_W (Fin.init n) θ₁ x' j) *
          dPreAct σ C_W (Fin.init n) θ₁ x' (v' + w') j) =
        Real.sqrt _ * ∑ j, θ₂.1 i j * (deriv σ (preAct σ C_W (Fin.init n) θ₁ x' j) *
          dPreAct σ C_W (Fin.init n) θ₁ x' v' j) +
        Real.sqrt _ * ∑ j, θ₂.1 i j * (deriv σ (preAct σ C_W (Fin.init n) θ₁ x' j) *
          dPreAct σ C_W (Fin.init n) θ₁ x' w' j)
      rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : dPreAct σ C_W (Fin.init n) θ₁ x' (v' + w') j =
          dPreAct σ C_W (Fin.init n) θ₁ x' v' j + dPreAct σ C_W (Fin.init n) θ₁ x' w' j :=
        congrArg (fun f : EuclideanSpace ℝ (Fin (Fin.init n (Fin.last _))) ↦ f j) hih
      rw [hj]; ring

private lemma dPreAct_smul (σ : ℝ → ℝ) (C_W : ℝ) :
    ∀ {d : ℕ} (n : Fin (d + 2) → ℕ) (θ : NetParams n) (x : EuclideanSpace ℝ (Fin (n 0)))
      (c : ℝ) (v : EuclideanSpace ℝ (Fin (n 0))),
      dPreAct σ C_W n θ x (c • v) = c • dPreAct σ C_W n θ x v
  | 0, n, θ, x, c, v => by
      ext i; simp only [dPreAct_zero_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  | _ + 1, n, (θ₁, θ₂), x, c, v => by
      let x' : EuclideanSpace ℝ (Fin (Fin.init n 0)) := x
      let v' : EuclideanSpace ℝ (Fin (Fin.init n 0)) := v
      have hih := dPreAct_smul σ C_W (Fin.init n) θ₁ x' c v'
      ext i
      change Real.sqrt _ * ∑ j, θ₂.1 i j * (deriv σ (preAct σ C_W (Fin.init n) θ₁ x' j) *
          dPreAct σ C_W (Fin.init n) θ₁ x' (c • v') j) =
        c * (Real.sqrt _ * ∑ j, θ₂.1 i j * (deriv σ (preAct σ C_W (Fin.init n) θ₁ x' j) *
          dPreAct σ C_W (Fin.init n) θ₁ x' v' j))
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : dPreAct σ C_W (Fin.init n) θ₁ x' (c • v') j =
          c * dPreAct σ C_W (Fin.init n) θ₁ x' v' j :=
        congrArg (fun f : EuclideanSpace ℝ (Fin (Fin.init n (Fin.last _))) ↦ f j) hih
      rw [hj]; ring

private noncomputable def dPreActCLM (σ : ℝ → ℝ) (C_W : ℝ) {d : ℕ} (n : Fin (d + 2) → ℕ)
    (θ : NetParams n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    EuclideanSpace ℝ (Fin (n 0)) →L[ℝ] EuclideanSpace ℝ (Fin (n (Fin.last (d + 1)))) :=
  LinearMap.toContinuousLinearMap
    { toFun := dPreAct σ C_W n θ x, map_add' := dPreAct_add σ C_W n θ x
      map_smul' := dPreAct_smul σ C_W n θ x }

private lemma hasFDerivAt_preAct {σ : ℝ → ℝ} (hσ_diff : Differentiable ℝ σ) (C_W : ℝ) :
    ∀ {d : ℕ} (n : Fin (d + 2) → ℕ) (θ : NetParams n) (x : EuclideanSpace ℝ (Fin (n 0))),
      HasFDerivAt (preAct σ C_W n θ) (dPreActCLM σ C_W n θ x) x
  | 0, n, θ, x => by
      rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
      intro i; rw [hasFDerivWithinAt_univ]
      have hproj : ∀ j : Fin (n 0), HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin (n 0)) ↦ θ.1 i j * y j)
          (θ.1 i j • PiLp.proj 2 (fun _ : Fin (n 0) ↦ ℝ) j) x := fun j ↦
        (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : Fin (n 0) ↦ ℝ) 2 x j).const_mul (θ.1 i j)
      have htot := (hasFDerivAt_const (θ.2 i) x).add
        ((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hproj j).const_mul
          (Real.sqrt (C_W / (n 0 : ℝ))))
      have hderiv : PiLp.proj 2 (fun _ : Fin (n (Fin.last 1)) ↦ ℝ) i ∘L dPreActCLM σ C_W n θ x =
          0 + Real.sqrt (C_W / (n 0 : ℝ)) •
            ∑ j : Fin (n 0), θ.1 i j • PiLp.proj 2 (fun _ : Fin (n 0) ↦ ℝ) j := by
        ext v; simp [dPreActCLM, dPreAct_zero_apply, ContinuousLinearMap.comp_apply, sum_apply]
      rw [hderiv]; exact htot
  | _ + 1, n, (θ₁, θ₂), x => by
      let x' : EuclideanSpace ℝ (Fin (Fin.init n 0)) := x
      have hih := hasFDerivAt_preAct hσ_diff C_W (Fin.init n) θ₁ x'
      have hih_coord : ∀ j, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (Fin.init n 0)) ↦
          preAct σ C_W (Fin.init n) θ₁ y j)
          (PiLp.proj 2 _ j ∘L dPreActCLM σ C_W (Fin.init n) θ₁ x') x' := fun j ↦
        hasFDerivWithinAt_univ.mp ((hasFDerivWithinAt_piLp (p := 2)).mp
          (hasFDerivWithinAt_univ.mpr hih) j)
      rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
      intro i; rw [hasFDerivWithinAt_univ]
      have hterm : ∀ j, HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin (Fin.init n 0)) ↦
            θ₂.1 i j * σ (preAct σ C_W (Fin.init n) θ₁ y j))
          (θ₂.1 i j • (deriv σ (preAct σ C_W (Fin.init n) θ₁ x' j) •
            (PiLp.proj 2 _ j ∘L dPreActCLM σ C_W (Fin.init n) θ₁ x'))) x' := fun j ↦
        ((hσ_diff (preAct σ C_W (Fin.init n) θ₁ x' j)).hasDerivAt.comp_hasFDerivAt x'
          (hih_coord j)).const_mul (θ₂.1 i j)
      have htot := (hasFDerivAt_const (θ₂.2 i) x').add
        ((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j).const_mul
          (Real.sqrt (C_W / (n (Fin.last (_ + 1)).castSucc : ℝ))))
      let L_act : EuclideanSpace ℝ (Fin (Fin.init n 0)) →L[ℝ] ℝ :=
        PiLp.proj 2 _ i ∘L dPreActCLM σ C_W n (θ₁, θ₂) x
      have hderiv : L_act = 0 + Real.sqrt (C_W / (n (Fin.last (_ + 1)).castSucc : ℝ)) •
            ∑ j, θ₂.1 i j • (deriv σ (preAct σ C_W (Fin.init n) θ₁ x' j) •
              (PiLp.proj 2 _ j ∘L dPreActCLM σ C_W (Fin.init n) θ₁ x')) := by
        ext v; simp only [L_act, zero_add, smul_apply, sum_apply, smul_eq_mul]; rfl
      change HasFDerivAt _ L_act x'
      rw [hderiv]; exact htot

private lemma continuous_dPreAct_uncurry {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hσ' : Continuous (deriv σ)) (C_W : ℝ) :
    ∀ {d : ℕ} (n : Fin (d + 2) → ℕ) (v : EuclideanSpace ℝ (Fin (n 0))),
      Continuous (fun p : NetParams n × EuclideanSpace ℝ (Fin (n 0)) ↦ dPreAct σ C_W n p.1 p.2 v)
  | 0, n, v => by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      have hw : ∀ j, Continuous (fun p : NetParams n × EuclideanSpace ℝ (Fin (n 0)) ↦ p.1.1 i j) :=
        fun j ↦ (continuous_apply j).comp ((continuous_apply i).comp
          (continuous_fst.comp continuous_fst))
      exact continuous_const.mul (continuous_finsetSum _ fun j _ ↦ (hw j).mul continuous_const)
  | _ + 1, n, v => by
      have hih := continuous_dPreAct_uncurry hσ hσ' C_W (Fin.init n) v
      have hprev_z : Continuous (fun p : NetParams n × EuclideanSpace ℝ (Fin (n 0)) ↦
          preAct σ C_W (Fin.init n) p.1.1 p.2) :=
        (continuous_preAct_uncurry hσ C_W (Fin.init n)).comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
      have hprev_dz : Continuous (fun p : NetParams n × EuclideanSpace ℝ (Fin (n 0)) ↦
          dPreAct σ C_W (Fin.init n) p.1.1 p.2 v) :=
        hih.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      have hw : ∀ j, Continuous (fun p : NetParams n × EuclideanSpace ℝ (Fin (n 0)) ↦
          p.1.2.1 i j) := fun j ↦ (continuous_apply j).comp ((continuous_apply i).comp
        (continuous_fst.comp (continuous_snd.comp continuous_fst)))
      exact continuous_const.mul (continuous_finsetSum _ fun j _ ↦
        (hw j).mul ((hσ'.comp ((PiLp.continuous_apply 2 _ j).comp hprev_z)).mul
          ((PiLp.continuous_apply 2 _ j).comp hprev_dz)))

private lemma opNorm_dPreActCLM_le_frobenius (σ : ℝ → ℝ) (C_W : ℝ) {d : ℕ}
    (n : Fin (d + 2) → ℕ) (θ : NetParams n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    ‖dPreActCLM σ C_W n θ x‖ ≤
      ‖(WithLp.toLp 2 fun ai : Fin (n 0) × Fin (n (Fin.last (d + 1))) ↦
          dPreAct σ C_W n θ x (EuclideanSpace.single ai.1 1) ai.2 :
        EuclideanSpace ℝ (Fin (n 0) × Fin (n (Fin.last (d + 1)))))‖ := by
  let J : EuclideanSpace ℝ (Fin (n 0) × Fin (n (Fin.last (d + 1)))) :=
    WithLp.toLp 2 fun ai ↦ dPreAct σ C_W n θ x (EuclideanSpace.single ai.1 1) ai.2
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg J) fun u ↦ ?_
  have hu_decomp : u = ∑ a : Fin (n 0), u a • EuclideanSpace.single a (1 : ℝ) := by
    ext b; rw [WithLp.ofLp_sum, Finset.sum_apply]; simp
  have hAu : dPreActCLM σ C_W n θ x u =
      ∑ a : Fin (n 0), u a • dPreActCLM σ C_W n θ x (EuclideanSpace.single a (1 : ℝ)) := by
    conv_lhs => rw [hu_decomp]
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ map_smul _ _ _
  have hsq : ‖dPreActCLM σ C_W n θ x u‖ ^ 2 ≤ (‖J‖ * ‖u‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq J,
      EuclideanSpace.norm_sq_eq u]
    simp only [Real.norm_eq_abs, sq_abs]
    have hcoord : ∀ k : Fin (n (Fin.last (d + 1))),
        (dPreActCLM σ C_W n θ x u k) ^ 2 ≤ (∑ a : Fin (n 0), u a ^ 2) *
            ∑ a : Fin (n 0), (dPreAct σ C_W n θ x (EuclideanSpace.single a 1) k) ^ 2 := fun k ↦ by
      rw [show dPreActCLM σ C_W n θ x u k =
          ∑ a : Fin (n 0), u a * dPreAct σ C_W n θ x (EuclideanSpace.single a 1) k from by
        rw [hAu, WithLp.ofLp_sum, Finset.sum_apply]
        simp [PiLp.smul_apply, smul_eq_mul, dPreActCLM]]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a ↦ u a)
        (fun a ↦ dPreAct σ C_W n θ x (EuclideanSpace.single a 1) k)
    refine (Finset.sum_le_sum fun k _ ↦ hcoord k).trans_eq ?_
    rw [← Finset.mul_sum, mul_comm, Fintype.sum_prod_type_right]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-! ### Row-projection reduction and uniform `L^p` bounds for `dPreAct` -/

private lemma measurePreserving_eval_finOne {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] :
    MeasurePreserving (fun x : α ↦ fun _ : Fin 1 ↦ x) ν (Measure.pi fun _ : Fin 1 ↦ ν) := by
  have hmeas : Measurable (fun x : α ↦ fun _ : Fin 1 ↦ x) :=
    Measurable.of_eval fun _ ↦ measurable_id
  refine ⟨hmeas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs),
    show (fun x : α ↦ fun _ : Fin 1 ↦ x) ⁻¹' Set.univ.pi s = s 0 by
      ext x; simp [Fin.forall_fin_one], Fin.prod_univ_one]

private lemma exists_measurePreserving_projRowLayer (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (C_b : ℝ≥0) {m₁ m₂ k₁ k₂ : ℕ} (hm : m₁ = m₂) (hk₂ : k₂ = 1) (j : Fin k₁) :
    ∃ g : LayerParams m₁ k₁ → LayerParams m₂ k₂,
      MeasurePreserving g (layerMeasure μ C_b m₁ k₁) (layerMeasure μ C_b m₂ k₂) ∧
      (∀ p : LayerParams m₁ k₁, (g p).2 (Fin.cast hk₂.symm 0) = p.2 j) ∧
      (∀ (p : LayerParams m₁ k₁) (a : Fin m₁),
        (g p).1 (Fin.cast hk₂.symm 0) (Fin.cast hm a) = p.1 j a) := by
  subst hm; subst hk₂
  refine ⟨fun p ↦ (fun _ ↦ p.1 j, fun _ ↦ p.2 j), ?_, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  rw [layerMeasure_def, layerMeasure_def]
  exact ((measurePreserving_eval_finOne _).comp (measurePreserving_eval _ j)).prod
    ((measurePreserving_eval_finOne _).comp (measurePreserving_eval _ j))

private lemma measurePreserving_netParams_cast {μ₁ μDeep : Measure ℝ} (C_b : ℝ≥0)
    {d : ℕ} {m₁ m₂ : Fin (d + 2) → ℕ} (h : m₁ = m₂) :
    MeasurePreserving (cast (congrArg NetParams h))
      (netMeasure μ₁ μDeep C_b m₁) (netMeasure μ₁ μDeep C_b m₂) := by
  subst h; exact MeasurePreserving.id _

private lemma preAct_cast_eq (σ : ℝ → ℝ) (C_W : ℝ) {d : ℕ} {m₁ m₂ : Fin (d + 2) → ℕ}
    (h : m₁ = m₂) (θ : NetParams m₁) (y₁ : EuclideanSpace ℝ (Fin (m₁ 0)))
    (y₂ : EuclideanSpace ℝ (Fin (m₂ 0)))
    (hy : ∀ a : Fin (m₁ 0), y₁ a = y₂ (Fin.cast (congrFun h 0) a))
    (k : Fin (m₁ (Fin.last (d + 1)))) :
    preAct σ C_W m₂ (cast (congrArg NetParams h) θ) y₂ (Fin.cast (by rw [h]) k) =
      preAct σ C_W m₁ θ y₁ k := by
  subst h; have hy' : y₂ = y₁ := by ext a; exact (hy a).symm
  rw [hy']; rfl

private lemma exists_measurePreserving_projRow_fullWidths (σ : ℝ → ℝ) (C_W : ℝ)
    (μ₁ μDeep : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μDeep] (C_b : ℝ≥0)
    {n₀ nOut : ℕ} :
    ∀ {L : ℕ} (w : Fin L → ℕ) (j : Fin (fullWidths n₀ nOut w (Fin.last (L + 1)))),
      ∃ f : NetParams (fullWidths n₀ nOut w) → NetParams (fullWidths n₀ 1 w),
        MeasurePreserving f (netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut w))
          (netMeasure μ₁ μDeep C_b (fullWidths n₀ 1 w)) ∧
        ∀ (θ : NetParams (fullWidths n₀ nOut w)) (y : EuclideanSpace ℝ (Fin n₀)),
          preAct σ C_W (fullWidths n₀ nOut w) θ y j =
            preAct σ C_W (fullWidths n₀ 1 w) (f θ) y (Fin.cast (fullWidths_last n₀ 1 w).symm 0)
  | 0, w, j => by
      obtain ⟨g, hg_mp, hg_b, hg_w⟩ := exists_measurePreserving_projRowLayer μ₁ C_b
        (m₁ := fullWidths n₀ nOut w 0) (m₂ := fullWidths n₀ 1 w 0) rfl (fullWidths_last n₀ 1 w) j
      refine ⟨g, hg_mp, fun θ y ↦ ?_⟩
      let θ' : LayerParams (fullWidths n₀ nOut w 0) (fullWidths n₀ nOut w (Fin.last 1)) := θ
      change θ'.2 j + Real.sqrt (C_W / (fullWidths n₀ nOut w 0 : ℝ)) *
          ∑ a : Fin (fullWidths n₀ nOut w 0), θ'.1 j a * y a =
        (g θ').2 (Fin.cast (fullWidths_last n₀ 1 w).symm 0) +
          Real.sqrt (C_W / (fullWidths n₀ 1 w 0 : ℝ)) * ∑ a : Fin (fullWidths n₀ 1 w 0),
            (g θ').1 (Fin.cast (fullWidths_last n₀ 1 w).symm 0) a * y a
      rw [hg_b θ']; congr 2
      exact Finset.sum_congr rfl fun a _ ↦ congrArg (· * y a) (hg_w θ' a).symm
  | d + 1, w, j => by
      have hinit : Fin.init (fullWidths n₀ nOut w) = Fin.init (fullWidths n₀ 1 w) := by
        rw [init_fullWidths_succ, init_fullWidths_succ]
      have hm : fullWidths n₀ nOut w (Fin.last (d + 1)).castSucc =
          fullWidths n₀ 1 w (Fin.last (d + 1)).castSucc := congrFun hinit (Fin.last (d + 1))
      obtain ⟨g, hg_mp, hg_b, hg_w⟩ := exists_measurePreserving_projRowLayer μDeep C_b
        hm (fullWidths_last n₀ 1 w) j
      refine ⟨Prod.map (cast (congrArg NetParams hinit)) g,
        (measurePreserving_netParams_cast C_b hinit).prod hg_mp, fun ⟨θ₁, θ₂⟩ y ↦ ?_⟩
      have hsc : Real.sqrt (C_W / (fullWidths n₀ nOut w (Fin.last (d + 1)).castSucc : ℝ)) =
          Real.sqrt (C_W / (fullWidths n₀ 1 w (Fin.last (d + 1)).castSucc : ℝ)) := by rw [hm]
      change θ₂.2 j + Real.sqrt (C_W / (fullWidths n₀ nOut w (Fin.last (d + 1)).castSucc : ℝ)) *
          ∑ a, θ₂.1 j a * σ (preAct σ C_W (Fin.init (fullWidths n₀ nOut w)) θ₁ y a) =
        (g θ₂).2 (Fin.cast (fullWidths_last n₀ 1 w).symm 0) +
          Real.sqrt (C_W / (fullWidths n₀ 1 w (Fin.last (d + 1)).castSucc : ℝ)) *
            ∑ a', (g θ₂).1 (Fin.cast (fullWidths_last n₀ 1 w).symm 0) a' *
              σ (preAct σ C_W (Fin.init (fullWidths n₀ 1 w))
                (cast (congrArg NetParams hinit) θ₁) y a')
      rw [hg_b θ₂, hsc]; congr 2
      refine Fintype.sum_equiv (finCongr hm) _ _ fun a ↦ ?_
      change θ₂.1 j a * σ (preAct σ C_W (Fin.init (fullWidths n₀ nOut w)) θ₁ y a) =
        (g θ₂).1 (Fin.cast (fullWidths_last n₀ 1 w).symm 0) (Fin.cast hm a) *
          σ (preAct σ C_W (Fin.init (fullWidths n₀ 1 w)) (cast (congrArg NetParams hinit) θ₁) y
            (Fin.cast hm a))
      rw [hg_w θ₂ a]
      exact congrArg (fun t ↦ θ₂.1 j a * σ t)
        (preAct_cast_eq σ C_W hinit θ₁ y y (fun _ ↦ rfl) a).symm

private lemma fullWidths_eq_self {L : ℕ} (n : Fin (L + 2) → ℕ) :
    fullWidths (n 0) (n (Fin.last (L + 1))) (fun l : Fin L ↦ n l.castSucc.succ) = n := by
  ext i; refine Fin.lastCases (by simp) (fun j ↦ ?_) i
  refine Fin.cases (by change fullWidths _ _ _ 0 = n 0; simp) (fun k ↦ ?_) j
  rw [fullWidths_succ_castSucc, Fin.castSucc_succ]

private lemma edist_finOne_eq {k : ℕ} (hk : k = 1) (u v : EuclideanSpace ℝ (Fin k)) :
    edist u v = ENNReal.ofReal |u (Fin.cast hk.symm 0) - v (Fin.cast hk.symm 0)| := by
  subst hk
  rw [edist_dist, EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq,
    Real.sqrt_sq (abs_nonneg _)]; rfl

private lemma exists_uniform_preAct_moment_gen {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep) {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0)
    (n₀ : ℕ) (R : ℝ) (L r : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (n : Fin (L + 2) → ℕ), n 0 = n₀ → (∀ l : Fin L, 0 < n l.castSucc.succ) →
        ∀ (x : EuclideanSpace ℝ (Fin (n 0))), ‖x‖ ≤ R →
          ∀ (j : Fin (n (Fin.last (L + 1)))),
            ∫ θ : NetParams n, |preAct σ C_W n θ x j| ^ r ∂(netMeasure μ₁ μDeep C_b n) ≤ M := by
  have _ := hμ₁.isProbabilityMeasure; have _ := hμDeep.isProbabilityMeasure
  obtain ⟨M, hM_nn, hM_bd⟩ := exists_uniform_moment_bound_netMeasure hσ hμ₁ hμDeep hCW C_b
    (nOut := 1) (L := L) (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n₀)) R) r
  have hfull : ∀ (nOut : ℕ) (w : Fin L → ℕ), (∀ l, 0 < w l) →
      ∀ (x : EuclideanSpace ℝ (Fin n₀)), ‖x‖ ≤ R →
        ∀ (j : Fin (fullWidths n₀ nOut w (Fin.last (L + 1)))),
          ∫ θ, |preAct σ C_W (fullWidths n₀ nOut w) θ x j| ^ r
            ∂(netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut w)) ≤ M := fun nOut w hw x hxR j ↦ by
    obtain ⟨f, hf_mp, hf_eq⟩ := exists_measurePreserving_projRow_fullWidths σ C_W μ₁ μDeep C_b w j
    have hasm : AEStronglyMeasurable (fun θ' : NetParams (fullWidths n₀ 1 w) ↦
        |preAct σ C_W (fullWidths n₀ 1 w) θ' x (Fin.cast (fullWidths_last n₀ 1 w).symm 0)| ^ r)
        ((netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut w)).map f) := hf_mp.map_eq ▸
      ((continuous_abs.pow r).measurable.comp
        (measurable_preAct_apply hσ.measurable C_W (fullWidths n₀ 1 w) x _)).aestronglyMeasurable
    have him := integral_map hf_mp.aemeasurable hasm; rw [hf_mp.map_eq] at him
    rw [show (fun θ ↦ |preAct σ C_W (fullWidths n₀ nOut w) θ x j| ^ r) = fun θ ↦
        |preAct σ C_W (fullWidths n₀ 1 w) (f θ) x (Fin.cast (fullWidths_last n₀ 1 w).symm 0)| ^ r
      from by ext θ; rw [hf_eq θ x], ← him]
    exact hM_bd w hw ⟨x, mem_closedBall_zero_iff.mpr hxR⟩ 0
  refine ⟨M, hM_nn, fun n hn0 hn_pos x hxR j ↦ ?_⟩
  let w : Fin L → ℕ := fun l ↦ n l.castSucc.succ; let nOut : ℕ := n (Fin.last (L + 1))
  have hn_eq : fullWidths n₀ nOut w = n := by have := fullWidths_eq_self n; rwa [hn0] at this
  exact (show ∀ (n' : Fin (L + 2) → ℕ), fullWidths n₀ nOut w = n' →
      ∀ (x' : EuclideanSpace ℝ (Fin (n' 0))), ‖x'‖ ≤ R → ∀ (j' : Fin (n' (Fin.last (L + 1)))),
        ∫ θ : NetParams n', |preAct σ C_W n' θ x' j'| ^ r ∂(netMeasure μ₁ μDeep C_b n') ≤ M from by
    rintro _ rfl x' hx' j'; exact hfull nOut w hn_pos x' hx' j') n hn_eq x hxR j

private lemma exists_uniform_preAct_inc_gen {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep) {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0)
    (n₀ : ℕ) (R : ℝ) (L p : ℕ) (hp_even : Even p) (hp2 : 2 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : Fin (L + 2) → ℕ), n 0 = n₀ → (∀ l : Fin L, 0 < n l.castSucc.succ) →
        ∀ (x y : EuclideanSpace ℝ (Fin (n 0))), ‖x‖ ≤ R → ‖y‖ ≤ R →
          ∀ (j : Fin (n (Fin.last (L + 1)))),
            ∫ θ : NetParams n, |preAct σ C_W n θ x j - preAct σ C_W n θ y j| ^ p
              ∂(netMeasure μ₁ μDeep C_b n) ≤ C * ‖x - y‖ ^ p := by
  have _ := hμ₁.isProbabilityMeasure; have _ := hμDeep.isProbabilityMeasure
  obtain ⟨M, hkol, _⟩ := exists_uniform_kolmogorov_increment_bound_netMeasure hσ hμ₁ hμDeep hCW C_b
    (nOut := 1) (L := L) (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n₀)) R) hp_even hp2
  have hfull : ∀ (nOut : ℕ) (w : Fin L → ℕ), (∀ l, 0 < w l) →
      ∀ (x y : EuclideanSpace ℝ (Fin n₀)), ‖x‖ ≤ R → ‖y‖ ≤ R →
        ∀ (j : Fin (fullWidths n₀ nOut w (Fin.last (L + 1)))),
          ∫ θ, |preAct σ C_W (fullWidths n₀ nOut w) θ x j -
              preAct σ C_W (fullWidths n₀ nOut w) θ y j| ^ p
            ∂(netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut w)) ≤ (M : ℝ) * ‖x - y‖ ^ p :=
    fun nOut w hw x y hxR hyR j ↦ by
      obtain ⟨f, hf_mp, hf_eq⟩ := exists_measurePreserving_projRow_fullWidths σ C_W μ₁ μDeep C_b w j
      let i₀ : Fin (fullWidths n₀ 1 w (Fin.last (L + 1))) :=
        Fin.cast (fullWidths_last n₀ 1 w).symm 0
      let P₁ := netMeasure μ₁ μDeep C_b (fullWidths n₀ 1 w)
      have hasm : AEStronglyMeasurable (fun θ' : NetParams (fullWidths n₀ 1 w) ↦
          |preAct σ C_W (fullWidths n₀ 1 w) θ' x i₀ -
            preAct σ C_W (fullWidths n₀ 1 w) θ' y i₀| ^ p)
          ((netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut w)).map f) := hf_mp.map_eq ▸
        ((continuous_abs.pow p).measurable.comp
          ((measurable_preAct_apply hσ.measurable C_W (fullWidths n₀ 1 w) x i₀).sub
            (measurable_preAct_apply hσ.measurable C_W (fullWidths n₀ 1 w) y
              i₀))).aestronglyMeasurable
      have him := integral_map hf_mp.aemeasurable hasm; rw [hf_mp.map_eq] at him
      rw [show (fun θ ↦ |preAct σ C_W (fullWidths n₀ nOut w) θ x j -
            preAct σ C_W (fullWidths n₀ nOut w) θ y j| ^ p) = fun θ ↦
          |preAct σ C_W (fullWidths n₀ 1 w) (f θ) x i₀ -
            preAct σ C_W (fullWidths n₀ 1 w) (f θ) y i₀| ^ p from by
          ext θ; rw [hf_eq θ x, hf_eq θ y], ← him]
      have hint : Integrable (fun θ' : NetParams (fullWidths n₀ 1 w) ↦
          |preAct σ C_W (fullWidths n₀ 1 w) θ' x i₀ -
            preAct σ C_W (fullWidths n₀ 1 w) θ' y i₀| ^ p) P₁ := by
        simpa [Real.norm_eq_abs] using
          ((memLp_preAct_apply_netMeasure hσ hμ₁ hμDeep C_W C_b _ x i₀ p).sub
            (memLp_preAct_apply_netMeasure hσ hμ₁ hμDeep C_W C_b _ y i₀ p)).integrable_norm_pow
            (by omega)
      have hof : ENNReal.ofReal (∫ θ', |preAct σ C_W (fullWidths n₀ 1 w) θ' x i₀ -
            preAct σ C_W (fullWidths n₀ 1 w) θ' y i₀| ^ p ∂P₁) ≤
          ENNReal.ofReal ((M : ℝ) * ‖x - y‖ ^ p) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity)]
        simp_rw [show ∀ θ', ENNReal.ofReal (|preAct σ C_W (fullWidths n₀ 1 w) θ' x i₀ -
            preAct σ C_W (fullWidths n₀ 1 w) θ' y i₀| ^ p) =
            edist (preAct σ C_W (fullWidths n₀ 1 w) θ' x)
              (preAct σ C_W (fullWidths n₀ 1 w) θ' y) ^ (p : ℝ) from fun θ' ↦ by
          rw [edist_finOne_eq (fullWidths_last n₀ 1 w),
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (Nat.cast_nonneg p), Real.rpow_natCast]]
        refine (hkol w hw ⟨x, mem_closedBall_zero_iff.mpr hxR⟩
          ⟨y, mem_closedBall_zero_iff.mpr hyR⟩).trans_eq ?_
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg M), ENNReal.ofReal_coe_nnreal,
          edist_dist, Subtype.dist_eq, dist_eq_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (Nat.cast_nonneg p), Real.rpow_natCast]
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hof
  refine ⟨(M : ℝ), NNReal.coe_nonneg M, fun n hn0 hn_pos x y hxR hyR j ↦ ?_⟩
  let w : Fin L → ℕ := fun l ↦ n l.castSucc.succ; let nOut : ℕ := n (Fin.last (L + 1))
  have hn_eq : fullWidths n₀ nOut w = n := by have := fullWidths_eq_self n; rwa [hn0] at this
  exact (show ∀ (n' : Fin (L + 2) → ℕ), fullWidths n₀ nOut w = n' →
      ∀ (x' y' : EuclideanSpace ℝ (Fin (n' 0))), ‖x'‖ ≤ R → ‖y'‖ ≤ R →
        ∀ (j' : Fin (n' (Fin.last (L + 1)))),
          ∫ θ : NetParams n', |preAct σ C_W n' θ x' j' - preAct σ C_W n' θ y' j'| ^ p
            ∂(netMeasure μ₁ μDeep C_b n') ≤ (M : ℝ) * ‖x' - y'‖ ^ p from by
    rintro _ rfl x' y' hx' hy' j'; exact hfull nOut w hn_pos x' y' hx' hy' j') n hn_eq x y hxR hyR j

private lemma enorm_rpow_euclidean_le_sum {ι : Type*} [Fintype ι] {m : ℕ} (hm : 1 ≤ m)
    (v : EuclideanSpace ℝ ι) :
    ‖v‖ ^ (2 * m) ≤ (Fintype.card ι : ℝ) ^ (m - 1) * ∑ i : ι, |v i| ^ (2 * m) := by
  have hsq : ‖v‖ ^ 2 = ∑ i : ι, |v i| ^ 2 := by
    simpa [Real.norm_eq_abs] using EuclideanSpace.norm_sq_eq v
  have hrpow := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := (Finset.univ : Finset ι)) (f := fun i ↦ |v i| ^ 2)
    (by exact_mod_cast hm : (1 : ℝ) ≤ (m : ℝ)) (fun _ _ ↦ sq_nonneg _)
  simp only [Finset.card_univ] at hrpow
  rw [← hsq, Real.rpow_natCast, ← pow_mul, mul_comm 2 m] at hrpow
  have hr1 : ((Fintype.card ι : ℝ)) ^ ((m : ℝ) - 1) = (Fintype.card ι : ℝ) ^ (m - 1) := by
    rw [← Real.rpow_natCast (Fintype.card ι : ℝ) (m - 1), Nat.cast_sub hm, Nat.cast_one]
  simp_rw [hr1, show ∀ i : ι, (|v i| ^ 2) ^ (m : ℝ) = |v i| ^ (2 * m) from fun i ↦ by
    rw [Real.rpow_natCast, ← pow_mul, mul_comm 2 m]] at hrpow
  simpa only [mul_comm m 2] using hrpow

private lemma measurePreserving_layer_row (μ : Measure ℝ) [IsProbabilityMeasure μ] (C_b : ℝ≥0)
    (m k : ℕ) (i : Fin k) :
    MeasurePreserving (fun θ : LayerParams m k ↦ θ.1 i) (layerMeasure μ C_b m k)
      (Measure.pi fun _ : Fin m ↦ μ) := by
  rw [layerMeasure_def]
  exact (MeasureTheory.measurePreserving_eval _ i).comp (MeasureTheory.measurePreserving_fst
    (μ := Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin m ↦ μ)
    (ν := Measure.pi fun _ : Fin k ↦ gaussianReal 0 C_b))

private lemma memLp_layer_weight_eval {μ : Measure ℝ} (hμ : IsCenteredUnitVarAllMoments μ)
    (C_b : ℝ≥0) (m k : ℕ) (i : Fin k) (j : Fin m) (r : ℕ) :
    MemLp (fun θ : LayerParams m k ↦ θ.1 i j) r (layerMeasure μ C_b m k) := by
  have _ := hμ.isProbabilityMeasure
  exact (hμ.2.2.2 r).comp_measurePreserving
    ((MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ μ) j).comp
      (measurePreserving_layer_row μ C_b m k i))

private lemma memLp_abs_pow_of_memLp_all {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {f : Ω → ℝ} (hf : ∀ p : ℕ, MemLp f p ν) (k q : ℕ) (hq0 : q ≠ 0) :
    MemLp (fun ω ↦ |f ω| ^ k) q ν := by
  have hmeas_p : AEStronglyMeasurable (fun ω ↦ |f ω| ^ k) ν :=
    ((continuous_abs.pow k).measurable.comp_aemeasurable (hf 1).aemeasurable).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas_p (Nat.cast_ne_zero.mpr hq0) (ENNReal.natCast_ne_top q),
    ENNReal.toReal_natCast, show (fun ω ↦ ‖|f ω| ^ k‖ ^ (q : ℝ)) = fun ω ↦ ‖f ω‖ ^ (k * q) from by
      ext ω; rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) k), Real.rpow_natCast,
        ← pow_mul, Real.norm_eq_abs]]
  rcases eq_or_ne (k * q) 0 with h0 | hne
  · simp [(mul_eq_zero.mp h0).resolve_right hq0]
  · exact (hf (k * q)).integrable_norm_pow hne

private lemma memLp_poly_comp_of_memLp_all {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {g : ℝ → ℝ} (hg : IsPolyBoundedAbsCont g) {f : Ω → ℝ}
    (hf : ∀ p : ℕ, MemLp f p ν) (q : ℕ) : MemLp (fun ω ↦ g (f ω)) q ν := by
  obtain ⟨C, k, _, hbound⟩ := hg.exists_nat_poly_bound
  have hmeas : AEStronglyMeasurable (fun ω ↦ g (f ω)) ν :=
    (hg.measurable.comp_aemeasurable (hf 1).aemeasurable).aestronglyMeasurable
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [Nat.cast_zero]; exact memLp_zero_iff_aestronglyMeasurable.mpr hmeas
  · exact (((memLp_const (1 : ℝ)).add (memLp_abs_pow_of_memLp_all hf k q hq0)).const_mul C).mono'
      hmeas (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs, Pi.add_apply] using hbound (f ω))

private lemma memLp_mul_of_memLp_two_mul {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f g : Ω → ℝ} {r : ℕ} (hf : MemLp f ((2 * r : ℕ) : ℝ≥0∞) ν)
    (hg : MemLp g ((2 * r : ℕ) : ℝ≥0∞) ν) : MemLp (fun ω ↦ f ω * g ω) r ν := by
  rcases eq_or_ne r 0 with rfl | _
  · exact hf.fun_mul hg (hpqr := ⟨by simp⟩)
  · have _ : ENNReal.HolderTriple ((2 * r : ℕ) : ℝ≥0∞) ((2 * r : ℕ) : ℝ≥0∞) (r : ℝ≥0∞) :=
      ⟨by rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_inv (Or.inl (by norm_num))
        (Or.inl (by norm_num)), ← two_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
    exact hf.fun_mul hg

private lemma memLp_dPreAct_apply_netMeasure {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    (hσ' : IsPolyBoundedAbsCont (deriv σ)) {μ₁ μDeep : Measure ℝ}
    (hμ₁ : IsCenteredUnitVarAllMoments μ₁) (hμDeep : IsCenteredUnitVarAllMoments μDeep)
    (C_W : ℝ) (C_b : ℝ≥0) :
    ∀ {d : ℕ} (n : Fin (d + 2) → ℕ) (x v : EuclideanSpace ℝ (Fin (n 0)))
      (i : Fin (n (Fin.last (d + 1)))) (r : ℕ),
      MemLp (fun θ : NetParams n ↦ dPreAct σ C_W n θ x v i) r (netMeasure μ₁ μDeep C_b n)
  | 0, n, x, v, i, r => by
      have _ := hμ₁.isProbabilityMeasure; rw [netMeasure_zero]
      rw [show (fun θ : NetParams n ↦ dPreAct σ C_W n θ x v i) = fun θ : LayerParams (n 0) (n 1) ↦
          Real.sqrt (C_W / (n 0 : ℝ)) * ∑ j : Fin (n 0), θ.1 i j * v j
        from by ext θ; exact dPreAct_zero_apply σ C_W n θ x v i]
      exact (memLp_finsetSum Finset.univ fun j _ ↦
        (memLp_layer_weight_eval hμ₁ C_b (n 0) (n 1) i j r).mul_const (v j)).const_mul _
  | d + 1, n, x, v, i, r => by
      have _ := hμ₁.isProbabilityMeasure; have _ := hμDeep.isProbabilityMeasure
      rw [netMeasure_succ]
      let nPrev := n (Fin.last (d + 1)).castSucc; let nOut := n (Fin.last (d + 2))
      let P_prev := netMeasure μ₁ μDeep C_b (Fin.init n)
      let P_layer := layerMeasure μDeep C_b nPrev nOut
      have hterm : ∀ j : Fin nPrev, MemLp (fun θ : NetParams n ↦ θ.2.1 i j *
          (deriv σ (preAct σ C_W (Fin.init n) θ.1 x j) * dPreAct σ C_W (Fin.init n) θ.1 x v j)) r
          (P_prev.prod P_layer) := fun j ↦
        memLp_mul_of_memLp_two_mul
          ((memLp_layer_weight_eval hμDeep C_b nPrev nOut i j (2 * r)).comp_measurePreserving
            (MeasureTheory.measurePreserving_snd (μ := P_prev) (ν := P_layer)))
          (memLp_mul_of_memLp_two_mul
            ((memLp_poly_comp_of_memLp_all hσ'
              (memLp_preAct_apply_netMeasure hσ hμ₁ hμDeep C_W C_b (Fin.init n) x j)
              (2 * (2 * r))).comp_measurePreserving
              (MeasureTheory.measurePreserving_fst (μ := P_prev) (ν := P_layer)))
            ((memLp_dPreAct_apply_netMeasure hσ hσ' hμ₁ hμDeep C_W C_b (Fin.init n) x v j
              (2 * (2 * r))).comp_measurePreserving
              (MeasureTheory.measurePreserving_fst (μ := P_prev) (ν := P_layer))))
      rw [show (fun θ : NetParams n ↦ dPreAct σ C_W n θ x v i) = fun θ : NetParams n ↦
          Real.sqrt (C_W / (nPrev : ℝ)) * ∑ j : Fin nPrev, θ.2.1 i j *
            (deriv σ (preAct σ C_W (Fin.init n) θ.1 x j) * dPreAct σ C_W (Fin.init n) θ.1 x v j)
        from by ext θ; exact dPreAct_succ_apply σ C_W n θ x v i]
      exact (memLp_finsetSum Finset.univ fun j _ ↦ hterm j).const_mul _

private lemma layerMeasure_abs_inner_pow_le {μ : Measure ℝ} (hμ : IsCenteredUnitVarAllMoments μ)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) {m : ℕ} (hm : 1 ≤ m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (nPrev nOut : ℕ), 0 < nPrev →
      ∀ (v : Fin nPrev → ℝ) (i : Fin nOut),
        ∫ θ : LayerParams nPrev nOut,
          |Real.sqrt (C_W / (nPrev : ℝ)) * ∑ j : Fin nPrev, θ.1 i j * v j| ^ (2 * m)
          ∂(layerMeasure μ C_b nPrev nOut) ≤
        B * ((nPrev : ℝ)⁻¹ * ∑ j : Fin nPrev, |v j| ^ (2 * m)) := by
  have _ := hμ.isProbabilityMeasure
  obtain ⟨C_marg, _, hCmarg_bd⟩ := sup_unit_ball_integral_abs_inner_pow_le (p := 2 * m)
    (even_two_mul m) (by omega) hμ.2.1 (hμ.2.2.2 (2 * m))
  refine ⟨C_marg * C_W ^ m, by positivity, fun nPrev nOut hnPrev v i ↦ ?_⟩
  let P_l := layerMeasure μ C_b nPrev nOut
  let P_row : Measure (Fin nPrev → ℝ) := Measure.pi fun _ ↦ μ
  have hmp := measurePreserving_layer_row μ C_b nPrev nOut i
  have hasm : AEStronglyMeasurable (fun w : Fin nPrev → ℝ ↦
      (Real.sqrt (C_W / (nPrev : ℝ))) ^ (2 * m) * |∑ j : Fin nPrev, w j * v j| ^ (2 * m))
      (Measure.map (fun θ : LayerParams nPrev nOut ↦ θ.1 i) P_l) := hmp.map_eq ▸
    (continuous_const.mul ((continuous_finsetSum _ fun j _ ↦
      (continuous_apply j).mul continuous_const).abs.pow (2 * m))).aestronglyMeasurable
  have him := integral_map hmp.aemeasurable hasm; rw [hmp.map_eq] at him
  rw [show ∫ θ, |Real.sqrt (C_W / (nPrev : ℝ)) * ∑ j : Fin nPrev, θ.1 i j * v j| ^ (2 * m) ∂P_l =
      ∫ θ, (fun w : Fin nPrev → ℝ ↦ (Real.sqrt (C_W / (nPrev : ℝ))) ^ (2 * m) *
        |∑ j : Fin nPrev, w j * v j| ^ (2 * m)) (θ.1 i) ∂P_l from by
      congr 1; ext θ; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow],
    ← him, integral_const_mul]
  let vec : EuclideanSpace ℝ (Fin nPrev) := WithLp.toLp 2 v
  have hinner_bd : ∫ w : Fin nPrev → ℝ, |∑ j : Fin nPrev, w j * v j| ^ (2 * m) ∂P_row ≤
      C_marg * ‖vec‖ ^ (2 * m) := by
    by_cases hvec0 : vec = 0
    · have hv0 : ∀ j, v j = 0 := fun j ↦ by
        simpa [vec] using congr_fun (congrArg WithLp.ofLp hvec0) j
      simp [hv0, hvec0, zero_pow (by omega : 2 * m ≠ 0)]
    · have hvec_pos : 0 < ‖vec‖ := norm_pos_iff.mpr hvec0
      let u : EuclideanSpace ℝ (Fin nPrev) := ‖vec‖⁻¹ • vec
      have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvec_pos.ne']
      rw [show (fun w : Fin nPrev → ℝ ↦ |∑ j : Fin nPrev, w j * v j| ^ (2 * m)) =
          fun w : Fin nPrev → ℝ ↦ ‖vec‖ ^ (2 * m) * |∑ j : Fin nPrev, w j * u j| ^ (2 * m)
        from by ext w; rw [show ∑ j : Fin nPrev, w j * v j = ‖vec‖ * ∑ j, w j * u j from by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          change w j * v j = ‖vec‖ * (w j * (‖vec‖⁻¹ * v j)); field_simp [hvec_pos.ne'],
          abs_mul, abs_of_nonneg hvec_pos.le, mul_pow], integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (hCmarg_bd nPrev u hu)
        (pow_nonneg hvec_pos.le (2 * m))).trans_eq (mul_comm _ _)
  have hnp : (nPrev : ℝ) ^ m = (nPrev : ℝ) * (nPrev : ℝ) ^ (m - 1) := by
    have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm; conv_lhs => rw [← hsub, pow_succ']
  calc Real.sqrt (C_W / (nPrev : ℝ)) ^ (2 * m) * ∫ w, |∑ j, w j * v j| ^ (2 * m) ∂P_row
      ≤ (C_W / (nPrev : ℝ)) ^ m * (C_marg * ‖vec‖ ^ (2 * m)) := by
        rw [pow_mul, Real.sq_sqrt (div_nonneg hCW (Nat.cast_nonneg _))]
        exact mul_le_mul_of_nonneg_left hinner_bd (by positivity)
    _ ≤ (C_W / (nPrev : ℝ)) ^ m * (C_marg * ((nPrev : ℝ) ^ (m - 1) *
          ∑ j : Fin nPrev, |v j| ^ (2 * m))) := by
        have hsum_eq : (Fintype.card (Fin nPrev) : ℝ) ^ (m - 1) *
            ∑ j : Fin nPrev, |vec j| ^ (2 * m) =
            (nPrev : ℝ) ^ (m - 1) * ∑ j : Fin nPrev, |v j| ^ (2 * m) := by simp [vec]
        rw [← hsum_eq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (enorm_rpow_euclidean_le_sum hm vec) (by positivity)) (by positivity)
    _ = C_marg * C_W ^ m * ((nPrev : ℝ)⁻¹ * ∑ j : Fin nPrev, |v j| ^ (2 * m)) := by
        rw [div_pow, hnp]; field_simp [(Nat.cast_pos.mpr hnPrev).ne']

private lemma layer_succ_inner_pow_integral_le {Ω : Type*} [MeasurableSpace Ω] {P_prev : Measure Ω}
    [IsProbabilityMeasure P_prev] {μ : Measure ℝ} [IsProbabilityMeasure μ] {C_W : ℝ}
    (C_b : ℝ≥0) {nPrev nOut m : ℕ} (hnPrev : 0 < nPrev) {B K : ℝ} (hB : 0 ≤ B)
    (hlayer : ∀ (v : Fin nPrev → ℝ) (i : Fin nOut),
      ∫ θ₂ : LayerParams nPrev nOut, |Real.sqrt (C_W / (nPrev : ℝ)) *
          ∑ j : Fin nPrev, θ₂.1 i j * v j| ^ (2 * m) ∂(layerMeasure μ C_b nPrev nOut) ≤
        B * ((nPrev : ℝ)⁻¹ * ∑ j : Fin nPrev, |v j| ^ (2 * m)))
    (i : Fin nOut) (F : Fin nPrev → Ω → ℝ)
    (hint_prod : Integrable (fun q : Ω × LayerParams nPrev nOut ↦
      |Real.sqrt (C_W / (nPrev : ℝ)) * ∑ j : Fin nPrev, q.2.1 i j * F j q.1| ^ (2 * m))
      (P_prev.prod (layerMeasure μ C_b nPrev nOut)))
    (hF_int : ∀ j : Fin nPrev, Integrable (fun ω ↦ |F j ω| ^ (2 * m)) P_prev)
    (hF_bd : ∀ j : Fin nPrev, ∫ ω, |F j ω| ^ (2 * m) ∂P_prev ≤ K) :
    ∫ q : Ω × LayerParams nPrev nOut, |Real.sqrt (C_W / (nPrev : ℝ)) *
        ∑ j : Fin nPrev, q.2.1 i j * F j q.1| ^ (2 * m)
        ∂(P_prev.prod (layerMeasure μ C_b nPrev nOut)) ≤ B * K := by
  calc ∫ q : Ω × LayerParams nPrev nOut, |Real.sqrt (C_W / (nPrev : ℝ)) *
        ∑ j : Fin nPrev, q.2.1 i j * F j q.1| ^ (2 * m)
        ∂(P_prev.prod (layerMeasure μ C_b nPrev nOut))
      = ∫ ω, (∫ θ₂ : LayerParams nPrev nOut, |Real.sqrt (C_W / (nPrev : ℝ)) *
          ∑ j : Fin nPrev, θ₂.1 i j * F j ω| ^ (2 * m)
          ∂(layerMeasure μ C_b nPrev nOut)) ∂P_prev := integral_prod _ hint_prod
    _ ≤ ∫ ω, B * ((nPrev : ℝ)⁻¹ * ∑ j : Fin nPrev, |F j ω| ^ (2 * m)) ∂P_prev :=
        integral_mono hint_prod.integral_prod_left (((integrable_finsetSum Finset.univ
          fun j _ ↦ hF_int j).const_mul _).const_mul B) fun ω ↦ hlayer (fun j ↦ F j ω) i
    _ = B * ((nPrev : ℝ)⁻¹ * ∑ j : Fin nPrev, ∫ ω, |F j ω| ^ (2 * m) ∂P_prev) := by
        rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ ↦ hF_int j]
    _ ≤ B * ((nPrev : ℝ)⁻¹ * ∑ _j : Fin nPrev, K) := by gcongr with j _; exact hF_bd j
    _ = B * K := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [(Nat.cast_pos.mpr hnPrev).ne']

private lemma integral_abs_pow_le_one_add_even {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {r m : ℕ} (hr_le : r ≤ 2 * m) (hm_ne : 2 * m ≠ 0)
    (hf_r : MemLp f r P) (hf_even : MemLp f ((2 * m : ℕ) : ℝ≥0∞) P) :
    ∫ ω, |f ω| ^ r ∂P ≤ 1 + ∫ ω, |f ω| ^ (2 * m) ∂P := by
  have hint_even : Integrable (fun ω ↦ |f ω| ^ (2 * m)) P := by
    simpa [Real.norm_eq_abs] using hf_even.integrable_norm_pow hm_ne
  have hint_r : Integrable (fun ω ↦ |f ω| ^ r) P := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simpa only [pow_zero] using (integrable_const (1 : ℝ) : Integrable (fun _ : Ω ↦ (1 : ℝ)) P)
    · simpa [Real.norm_eq_abs] using hf_r.integrable_norm_pow hr0
  calc ∫ ω, |f ω| ^ r ∂P ≤ ∫ ω, (1 + |f ω| ^ (2 * m)) ∂P :=
        integral_mono hint_r ((integrable_const (1 : ℝ)).add hint_even) fun ω ↦ by
          rcases le_total |f ω| 1 with h1 | h1
          · linarith [pow_le_one₀ (abs_nonneg _) h1 (n := r), pow_nonneg (abs_nonneg (f ω)) (2 * m)]
          · linarith [pow_le_pow_right₀ h1 hr_le]
    _ = 1 + ∫ ω, |f ω| ^ (2 * m) ∂P := by
        rw [integral_add (integrable_const (1 : ℝ)) hint_even, integral_const,
          probReal_univ, one_smul]

private lemma fin_last_castSucc_pos {L : ℕ} {n : Fin (L + 3) → ℕ}
    (hn : ∀ l : Fin (L + 1), 0 < n l.castSucc.succ) : 0 < n (Fin.last (L + 1)).castSucc := by
  rw [show (Fin.last (L + 1)).castSucc = (Fin.last L).castSucc.succ from by ext; simp]
  exact hn (Fin.last L)

private lemma fin_init_castSucc_succ_pos {L : ℕ} {n : Fin (L + 3) → ℕ}
    (hn : ∀ l : Fin (L + 1), 0 < n l.castSucc.succ) (l : Fin L) :
    0 < (Fin.init n) l.castSucc.succ := by
  change 0 < n (l.castSucc.succ).castSucc
  rw [show (l.castSucc.succ).castSucc = l.castSucc.castSucc.succ from by ext; simp]
  exact hn l.castSucc

private lemma integral_mul_abs_pow_cs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} {p : ℕ} (hp0 : p ≠ 0)
    (hf : MemLp f ((2 * p : ℕ) : ℝ≥0∞) P) (hg : MemLp g ((2 * p : ℕ) : ℝ≥0∞) P)
    {A B : ℝ} (hA : ∫ ω, |f ω| ^ (2 * p) ∂P ≤ A) (hB : ∫ ω, |g ω| ^ (2 * p) ∂P ≤ B) :
    ∫ ω, |f ω| ^ p * |g ω| ^ p ∂P ≤ Real.sqrt A * Real.sqrt B := by
  have hmem : ∀ {h : Ω → ℝ}, MemLp h ((2 * p : ℕ) : ℝ≥0∞) P →
      MemLp (fun ω ↦ |h ω| ^ p) (ENNReal.ofReal 2) P := fun {h} hh ↦ by
    have hmeas : AEStronglyMeasurable (fun ω ↦ |h ω| ^ p) P :=
      ((continuous_abs.pow p).measurable.comp_aemeasurable hh.aemeasurable).aestronglyMeasurable
    rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num, memLp_two_iff_integrable_sq_norm hmeas]
    exact (hh.integrable_norm_pow (by omega)).congr (.of_forall fun ω ↦ by
      dsimp only; rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) p),
        ← pow_mul, mul_comm p 2])
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ : (2 : ℝ).HolderConjugate 2)
    (.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) p)
    (.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) p) (hmem hf) (hmem hg)
  have hrt : ∀ {h : Ω → ℝ} {C : ℝ}, ∫ ω, |h ω| ^ (2 * p) ∂P ≤ C →
      (∫ ω, (|h ω| ^ p) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤ Real.sqrt C := fun hC ↦ by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (hC.trans_eq' (integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only; rw [Real.rpow_two, ← pow_mul, mul_comm p 2])))
  exact hcs.trans (mul_le_mul (hrt hA) (hrt hB)
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _) (Real.sqrt_nonneg A))

private lemma integral_poly_comp_pow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : ℝ → ℝ} {C : ℝ} {k q : ℕ} (hq0 : q ≠ 0) (hC : 0 ≤ C)
    (hbound : ∀ u : ℝ, |g u| ≤ C * (1 + |u| ^ k)) {z : Ω → ℝ} (hz_lp : ∀ r : ℕ, MemLp z r P)
    (hg_int : Integrable (fun ω ↦ |g (z ω)| ^ q) P) {M : ℝ} (hM : ∫ ω, |z ω| ^ (q * k) ∂P ≤ M) :
    ∫ ω, |g (z ω)| ^ q ∂P ≤ (2 * C) ^ q * (1 + M) := by
  have hint_k : Integrable (fun ω ↦ |z ω| ^ (q * k)) P := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · simpa [Real.norm_eq_abs] using (hz_lp (q * k)).integrable_norm_pow (by positivity)
  have hmono : ∫ ω, |g (z ω)| ^ q ∂P ≤ ∫ ω, (2 * C) ^ q * (1 + |z ω| ^ (q * k)) ∂P :=
    integral_mono hg_int (((integrable_const (1 : ℝ)).add hint_k).const_mul _) fun ω ↦ by
      have h3 : (max 1 (|z ω| ^ k)) ^ q ≤ 1 + |z ω| ^ (q * k) := by
        rcases le_total (|z ω| ^ k) 1 with ha | ha
        · rw [max_eq_left ha, one_pow]; exact le_add_of_nonneg_right (by positivity)
        · rw [max_eq_right ha, ← pow_mul, mul_comm k q]; linarith
      have h1 : |g (z ω)| ≤ (2 * C) * max 1 (|z ω| ^ k) :=
        (hbound (z ω)).trans (by nlinarith [le_max_left 1 (|z ω| ^ k), le_max_right 1 (|z ω| ^ k)])
      exact ((pow_le_pow_left₀ (abs_nonneg _) h1 q).trans_eq (mul_pow _ _ q)).trans
        (mul_le_mul_of_nonneg_left h3 (by positivity))
  rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hint_k, integral_const,
    probReal_univ, one_smul] at hmono
  exact hmono.trans (by gcongr)

private lemma three_term_add_pow_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (N : ℕ) :
    (1 + a + b) ^ N ≤ 3 ^ N * (1 + a ^ N + b ^ N) := by
  have h2 : (max 1 (max a b)) ^ N ≤ 1 + a ^ N + b ^ N := by
    rcases le_total 1 (max a b) with h | h
    · rw [max_eq_right h]; rcases le_total a b with hab | hab
      · rw [max_eq_right hab]; linarith [pow_nonneg ha N]
      · rw [max_eq_left hab]; linarith [pow_nonneg hb N]
    · rw [max_eq_left h, one_pow]; linarith [pow_nonneg ha N, pow_nonneg hb N]
  have h1 : 1 + a + b ≤ 3 * max 1 (max a b) := by
    linarith [le_max_left 1 (max a b), (le_max_left a b).trans (le_max_right 1 (max a b)),
      (le_max_right a b).trans (le_max_right 1 (max a b))]
  exact ((pow_le_pow_left₀ (by linarith) h1 N).trans_eq (mul_pow 3 _ N)).trans
    (mul_le_mul_of_nonneg_left h2 (by positivity))

private lemma poly_lip_diff_pow_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : ℝ → ℝ} {C_g : ℝ} {k_g q : ℕ} (hq0 : q ≠ 0) (hCg : 0 ≤ C_g)
    (hlip : ∀ u v : ℝ, |g u - g v| ≤ C_g * (1 + |u| ^ k_g + |v| ^ k_g) * |u - v|)
    {zx zy : Ω → ℝ} (hzx_lp : ∀ r : ℕ, MemLp zx r P) (hzy_lp : ∀ r : ℕ, MemLp zy r P)
    (hg_int : Integrable (fun ω ↦ |g (zx ω) - g (zy ω)| ^ q) P) {M_mom D : ℝ}
    (hzx_mom : ∫ ω, |zx ω| ^ (2 * q * k_g) ∂P ≤ M_mom)
    (hzy_mom : ∫ ω, |zy ω| ^ (2 * q * k_g) ∂P ≤ M_mom)
    (hdiff_bd : ∫ ω, |zx ω - zy ω| ^ (2 * q) ∂P ≤ D) :
    ∫ ω, |g (zx ω) - g (zy ω)| ^ q ∂P ≤
      (3 * C_g) ^ q * Real.sqrt (1 + 2 * M_mom) * Real.sqrt D := by
  let f : Ω → ℝ := fun ω ↦ C_g * (1 + |zx ω| ^ k_g + |zy ω| ^ k_g)
  have hf_nn : ∀ ω, 0 ≤ f ω := fun _ ↦ by positivity
  have hf_lp : MemLp f ((2 * q : ℕ) : ℝ≥0∞) P :=
    (((memLp_const (1 : ℝ)).add (memLp_abs_pow_of_memLp_all hzx_lp k_g (2 * q) (by omega))).add
      (memLp_abs_pow_of_memLp_all hzy_lp k_g (2 * q) (by omega))).const_mul C_g
  have hdiff_lp : MemLp (fun ω ↦ zx ω - zy ω) ((2 * q : ℕ) : ℝ≥0∞) P :=
    (hzx_lp (2 * q)).sub (hzy_lp (2 * q))
  have hint_pow : ∀ z : Ω → ℝ, (∀ r : ℕ, MemLp z r P) →
      Integrable (fun ω ↦ |z ω| ^ (2 * q * k_g)) P := fun z hz ↦ by
    rcases eq_or_ne k_g 0 with rfl | hk0
    · simp
    · simpa [Real.norm_eq_abs] using (hz (2 * q * k_g)).integrable_norm_pow (by positivity)
  have hzx_2qk := hint_pow zx hzx_lp; have hzy_2qk := hint_pow zy hzy_lp
  have hf_bd : ∫ ω, |f ω| ^ (2 * q) ∂P ≤ (3 * C_g) ^ (2 * q) * (1 + 2 * M_mom) := by
    calc ∫ ω, |f ω| ^ (2 * q) ∂P
        ≤ ∫ ω, (3 * C_g) ^ (2 * q) * (1 + |zx ω| ^ (2 * q * k_g) + |zy ω| ^ (2 * q * k_g)) ∂P :=
          integral_mono (by simpa [Real.norm_eq_abs] using hf_lp.integrable_norm_pow (by omega))
            ((((integrable_const (1 : ℝ)).add hzx_2qk).add hzy_2qk).const_mul _) fun ω ↦ by
              have hd := three_term_add_pow_le (pow_nonneg (abs_nonneg (zx ω)) k_g)
                (pow_nonneg (abs_nonneg (zy ω)) k_g) (2 * q)
              rw [← pow_mul, mul_comm k_g (2 * q), ← pow_mul, mul_comm k_g (2 * q)] at hd
              rw [abs_of_nonneg (hf_nn ω), show f ω ^ (2 * q) =
                C_g ^ (2 * q) * (1 + |zx ω| ^ k_g + |zy ω| ^ k_g) ^ (2 * q) from mul_pow _ _ _]
              exact (mul_le_mul_of_nonneg_left hd (pow_nonneg hCg _)).trans_eq (by ring)
      _ = (3 * C_g) ^ (2 * q) *
            (1 + ∫ ω, |zx ω| ^ (2 * q * k_g) ∂P + ∫ ω, |zy ω| ^ (2 * q * k_g) ∂P) := by
          rw [integral_const_mul,
            integral_add (f := fun ω ↦ 1 + |zx ω| ^ (2 * q * k_g))
              (g := fun ω ↦ |zy ω| ^ (2 * q * k_g))
              ((integrable_const (1 : ℝ)).add hzx_2qk) hzy_2qk,
            integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun ω ↦ |zx ω| ^ (2 * q * k_g))
              (integrable_const (1 : ℝ)) hzx_2qk, integral_const, probReal_univ, one_smul]
      _ ≤ (3 * C_g) ^ (2 * q) * (1 + 2 * M_mom) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hprod_int : Integrable (fun ω ↦ |f ω| ^ q * |zx ω - zy ω| ^ q) P := by
    simpa [Real.norm_eq_abs, abs_mul, mul_pow] using
      (memLp_mul_of_memLp_two_mul hf_lp hdiff_lp).integrable_norm_pow hq0
  have hle : ∫ ω, |g (zx ω) - g (zy ω)| ^ q ∂P ≤ ∫ ω, |f ω| ^ q * |zx ω - zy ω| ^ q ∂P :=
    integral_mono hg_int hprod_int fun ω ↦ by
      rw [abs_of_nonneg (hf_nn ω), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hlip (zx ω) (zy ω)) q
  refine (hle.trans (integral_mul_abs_pow_cs hq0 hf_lp hdiff_lp hf_bd hdiff_bd)).trans_eq ?_
  rw [show (3 * C_g) ^ (2 * q) = ((3 * C_g) ^ q) ^ 2 by rw [← pow_mul, mul_comm q 2],
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

private lemma exists_uniform_dPreAct_moment_bound_gen
    {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ) (hσ' : IsPolyBoundedAbsCont (deriv σ))
    {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep) {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0)
    (n₀ : ℕ) (R : ℝ) :
    ∀ (L r : ℕ), ∃ M : ℝ, 0 ≤ M ∧
      ∀ (n : Fin (L + 2) → ℕ), n 0 = n₀ → (∀ l : Fin L, 0 < n l.castSucc.succ) →
        ∀ (x v : EuclideanSpace ℝ (Fin (n 0))), ‖x‖ ≤ R → ‖v‖ ≤ 1 →
          ∀ (i : Fin (n (Fin.last (L + 1)))),
            ∫ θ : NetParams n, |dPreAct σ C_W n θ x v i| ^ r ∂(netMeasure μ₁ μDeep C_b n) ≤ M
  | 0, r => by
      have _ := hμ₁.isProbabilityMeasure; have _ := hμDeep.isProbabilityMeasure
      set m : ℕ := max r 1; have hm1 : 1 ≤ m := le_max_right r 1
      obtain ⟨B, hB_nn, hlayer_bd⟩ := layerMeasure_abs_inner_pow_le hμ₁ hCW C_b hm1
      refine ⟨1 + B, by positivity, fun n _ _ x v _ hv1 i ↦ ?_⟩
      have hr_to_even := integral_abs_pow_le_one_add_even
        ((le_max_left r 1).trans (Nat.le_mul_of_pos_left m (by norm_num))) (by omega)
        (memLp_dPreAct_apply_netMeasure hσ hσ' hμ₁ hμDeep C_W C_b n x v i r)
        (memLp_dPreAct_apply_netMeasure hσ hσ' hμ₁ hμDeep C_W C_b n x v i (2 * m))
      have heven : ∫ θ : NetParams n, |dPreAct σ C_W n θ x v i| ^ (2 * m)
            ∂(netMeasure μ₁ μDeep C_b n) ≤ B := by
        rw [netMeasure_zero, show (fun θ : NetParams n ↦ |dPreAct σ C_W n θ x v i| ^ (2 * m)) =
            fun θ : LayerParams (n 0) (n 1) ↦ |Real.sqrt (C_W / (n 0 : ℝ)) *
              ∑ j : Fin (n 0), θ.1 i j * v j| ^ (2 * m) from by ext θ; rw [dPreAct_zero_apply]]
        rcases Nat.eq_zero_or_pos (n 0) with hn0 | hn0
        · rw [show (fun θ : LayerParams (n 0) (n 1) ↦
              |Real.sqrt (C_W / (n 0 : ℝ)) * ∑ j : Fin (n 0), θ.1 i j * v j| ^ (2 * m)) = 0
            from by ext θ; simp [hn0, zero_pow (by omega : 2 * m ≠ 0)]]
          change ∫ _ : LayerParams (n 0) (n 1), (0 : ℝ) ∂(layerMeasure μ₁ C_b (n 0) (n 1)) ≤ B
          rw [integral_zero]; exact hB_nn
        · refine (hlayer_bd (n 0) (n 1) hn0 (fun j ↦ v j) i).trans ?_
          have hv_avg : (n 0 : ℝ)⁻¹ * ∑ j : Fin (n 0), |v j| ^ (2 * m) ≤ 1 := by
            calc (n 0 : ℝ)⁻¹ * ∑ j : Fin (n 0), |v j| ^ (2 * m)
                ≤ (n 0 : ℝ)⁻¹ * ∑ _j : Fin (n 0), (1 : ℝ) := mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun j _ ↦ pow_le_one₀ (abs_nonneg _)
                    ((PiLp.norm_apply_le v j).trans hv1)) (by positivity)
              _ = 1 := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    nsmul_eq_mul, mul_one]; exact inv_mul_cancel₀ (Nat.cast_pos.mpr hn0).ne'
          exact (mul_le_mul_of_nonneg_left hv_avg hB_nn).trans_eq (mul_one B)
      exact hr_to_even.trans (by linarith)
  | L + 1, r => by
      have _ := hμ₁.isProbabilityMeasure; have _ := hμDeep.isProbabilityMeasure
      obtain ⟨C', k', hC', hbound'⟩ := hσ'.exists_nat_poly_bound
      set m : ℕ := max r 1; have hm1 : 1 ≤ m := le_max_right r 1
      obtain ⟨B, hB_nn, hlayer_bd⟩ := layerMeasure_abs_inner_pow_le hμDeep hCW C_b hm1
      obtain ⟨M_z, _, hMz_bd⟩ :=
        exists_uniform_preAct_moment_gen hσ hμ₁ hμDeep hCW C_b n₀ R L (4 * m * k')
      obtain ⟨M_dz, _, hMdz_bd⟩ :=
        exists_uniform_dPreAct_moment_bound_gen hσ hσ' hμ₁ hμDeep hCW C_b n₀ R L (4 * m)
      set C_step : ℝ := (2 * C') ^ (2 * m) * Real.sqrt (1 + M_z) * Real.sqrt M_dz
      refine ⟨1 + B * C_step, by positivity, fun n hn0 hn_pos x v hxR hv1 i ↦ ?_⟩
      let nPrev := n (Fin.last (L + 1)).castSucc; let nOut := n (Fin.last (L + 2))
      have hnPrev_pos : 0 < nPrev := fin_last_castSucc_pos hn_pos
      have hinit_pos := fin_init_castSucc_succ_pos hn_pos
      let P_prev := netMeasure μ₁ μDeep C_b (Fin.init n)
      let P_layer := layerMeasure μDeep C_b nPrev nOut
      let F (j : Fin nPrev) (θ₁ : NetParams (Fin.init n)) : ℝ :=
        deriv σ (preAct σ C_W (Fin.init n) θ₁ x j) * dPreAct σ C_W (Fin.init n) θ₁ x v j
      have hr_to_even := integral_abs_pow_le_one_add_even
        ((le_max_left r 1).trans (Nat.le_mul_of_pos_left m (by norm_num))) (by omega)
        (memLp_dPreAct_apply_netMeasure hσ hσ' hμ₁ hμDeep C_W C_b n x v i r)
        (memLp_dPreAct_apply_netMeasure hσ hσ' hμ₁ hμDeep C_W C_b n x v i (2 * m))
      have hint_prod : Integrable (fun q : NetParams (Fin.init n) × LayerParams nPrev nOut ↦
          |Real.sqrt (C_W / (nPrev : ℝ)) * ∑ j : Fin nPrev, q.2.1 i j * F j q.1| ^ (2 * m))
          (P_prev.prod P_layer) :=
        ((memLp_dPreAct_apply_netMeasure hσ hσ' hμ₁ hμDeep C_W C_b n x v i
          (2 * m)).integrable_norm_pow (by omega)).congr
          (.of_forall fun _ ↦ by dsimp only [F]; rw [Real.norm_eq_abs, dPreAct_succ_apply])
      let hsd_lp (j : Fin nPrev) := memLp_poly_comp_of_memLp_all hσ'
        (memLp_preAct_apply_netMeasure hσ hμ₁ hμDeep C_W C_b (Fin.init n) x j) (2 * (2 * m))
      let hdz_lp (j : Fin nPrev) := memLp_dPreAct_apply_netMeasure hσ hσ' hμ₁ hμDeep C_W C_b
        (Fin.init n) x v j (2 * (2 * m))
      have hF_int : ∀ j : Fin nPrev, Integrable (fun θ₁ ↦ |F j θ₁| ^ (2 * m)) P_prev := fun j ↦ by
        simpa [Real.norm_eq_abs, F] using
          (memLp_mul_of_memLp_two_mul (hsd_lp j) (hdz_lp j)).integrable_norm_pow (by omega)
      have hF_bd : ∀ j : Fin nPrev, ∫ θ₁, |F j θ₁| ^ (2 * m) ∂P_prev ≤ C_step := fun j ↦ by
        have hsd_bd : ∫ θ₁, |deriv σ (preAct σ C_W (Fin.init n) θ₁ x j)| ^ (2 * (2 * m)) ∂P_prev ≤
            (2 * C') ^ (2 * (2 * m)) * (1 + M_z) :=
          integral_poly_comp_pow_le (by omega) hC' hbound'
            (memLp_preAct_apply_netMeasure hσ hμ₁ hμDeep C_W C_b (Fin.init n) x j)
            (by simpa [Real.norm_eq_abs] using (hsd_lp j).integrable_norm_pow (by omega))
            (by rw [show 2 * (2 * m) * k' = 4 * m * k' by ring]
                exact hMz_bd _ hn0 hinit_pos x hxR j)
        have hdz_bd : ∫ θ₁, |dPreAct σ C_W (Fin.init n) θ₁ x v j| ^ (2 * (2 * m)) ∂P_prev ≤ M_dz :=
          by rw [show 2 * (2 * m) = 4 * m by ring]; exact hMdz_bd _ hn0 hinit_pos x v hxR hv1 j
        have hcs := integral_mul_abs_pow_cs (p := 2 * m) (by omega) (hsd_lp j) (hdz_lp j)
          hsd_bd hdz_bd
        rw [show (fun θ₁ ↦ |F j θ₁| ^ (2 * m)) = fun θ₁ ↦
            |deriv σ (preAct σ C_W (Fin.init n) θ₁ x j)| ^ (2 * m) *
              |dPreAct σ C_W (Fin.init n) θ₁ x v j| ^ (2 * m) from by
          ext θ₁; dsimp only [F]; rw [abs_mul, mul_pow]]
        refine hcs.trans_eq ?_
        rw [show (2 * C') ^ (2 * (2 * m)) = ((2 * C') ^ (2 * m)) ^ 2 by
            rw [← pow_mul, mul_comm (2 * m) 2],
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have heven : ∫ θ : NetParams n, |dPreAct σ C_W n θ x v i| ^ (2 * m)
            ∂(netMeasure μ₁ μDeep C_b n) ≤ B * C_step :=
        layer_succ_inner_pow_integral_le C_b hnPrev_pos hB_nn (hlayer_bd nPrev nOut hnPrev_pos)
          i F hint_prod hF_int hF_bd
      exact hr_to_even.trans (by linarith)

private lemma exists_uniform_dPreAct_increment_bound_gen
    {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ) (hσ' : IsPolyBoundedAbsCont (deriv σ))
    {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep) {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0)
    (n₀ : ℕ) (R : ℝ) :
    ∀ (L p : ℕ), Even p → 2 ≤ p → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : Fin (L + 2) → ℕ), n 0 = n₀ → (∀ l : Fin L, 0 < n l.castSucc.succ) →
        ∀ (x y v : EuclideanSpace ℝ (Fin (n 0))), ‖x‖ ≤ R → ‖y‖ ≤ R → ‖v‖ ≤ 1 →
          ∀ (i : Fin (n (Fin.last (L + 1)))),
            ∫ θ : NetParams n, |dPreAct σ C_W n θ x v i - dPreAct σ C_W n θ y v i| ^ p
              ∂(netMeasure μ₁ μDeep C_b n) ≤ C * ‖x - y‖ ^ p
  | 0, p, _, hp2 =>
      ⟨0, le_rfl, fun n _ _ x y v _ _ _ i ↦ by
        simp only [dPreAct_zero_apply, sub_self, abs_zero, zero_pow (by omega : p ≠ 0),
          integral_zero, zero_mul, le_rfl]⟩
  | L + 1, p, hp_even, hp2 => by
      have _ := hμ₁.isProbabilityMeasure; have _ := hμDeep.isProbabilityMeasure
      obtain ⟨C_lip', k_lip', hClip', hlip'⟩ := hσ'.exists_nat_lipschitz_poly_bound
      obtain ⟨C_bd', k_bd', hCbd', hbd'⟩ := hσ'.exists_nat_poly_bound
      set m : ℕ := p / 2; have hm_eq : 2 * m = p := by obtain ⟨k, hk⟩ := hp_even; omega
      obtain ⟨B, hB_nn, hlayer_bd⟩ :=
        layerMeasure_abs_inner_pow_le hμDeep hCW C_b (by omega : 1 ≤ m)
      obtain ⟨M_z1, _, hMz1_bd⟩ :=
        exists_uniform_preAct_moment_gen hσ hμ₁ hμDeep hCW C_b n₀ R L (4 * p * k_lip')
      obtain ⟨C_z, hCz_nn, hCz_bd⟩ :=
        exists_uniform_preAct_inc_gen hσ hμ₁ hμDeep hCW C_b n₀ R L (4 * p)
          ⟨2 * p, by ring⟩ (by omega)
      obtain ⟨M_dz, _, hMdz_bd⟩ :=
        exists_uniform_dPreAct_moment_bound_gen hσ hσ' hμ₁ hμDeep hCW C_b n₀ R L (2 * p)
      obtain ⟨M_z2, _, hMz2_bd⟩ :=
        exists_uniform_preAct_moment_gen hσ hμ₁ hμDeep hCW C_b n₀ R L (2 * p * k_bd')
      obtain ⟨C_prev, hCprev_nn, hCprev_bd⟩ := exists_uniform_dPreAct_increment_bound_gen hσ hσ'
        hμ₁ hμDeep hCW C_b n₀ R L (2 * p) (even_two_mul p) (by omega)
      set C_sd : ℝ := (3 * C_lip') ^ (2 * p) * Real.sqrt (1 + 2 * M_z1) * Real.sqrt C_z
      set C_t1 : ℝ := Real.sqrt C_sd * Real.sqrt M_dz
      set C_t2 : ℝ := (2 * C_bd') ^ p * Real.sqrt (1 + M_z2) * Real.sqrt C_prev
      set C_tot : ℝ := B * (2 ^ p * (C_t1 + C_t2))
      refine ⟨C_tot, by positivity, fun n hn0 hn_pos x y v hxR hyR hv1 i ↦ ?_⟩
      let nPrev := n (Fin.last (L + 1)).castSucc; let nOut := n (Fin.last (L + 2))
      have hnPrev_pos : 0 < nPrev := fin_last_castSucc_pos hn_pos
      have hinit_pos := fin_init_castSucc_succ_pos hn_pos
      let P_prev := netMeasure μ₁ μDeep C_b (Fin.init n)
      let P_layer := layerMeasure μDeep C_b nPrev nOut
      let x' : EuclideanSpace ℝ (Fin (Fin.init n 0)) := x
      let y' : EuclideanSpace ℝ (Fin (Fin.init n 0)) := y
      let v' : EuclideanSpace ℝ (Fin (Fin.init n 0)) := v
      let termFn (j : Fin nPrev) (θ₁ : NetParams (Fin.init n)) : ℝ :=
        deriv σ (preAct σ C_W (Fin.init n) θ₁ x' j) * dPreAct σ C_W (Fin.init n) θ₁ x' v' j -
          deriv σ (preAct σ C_W (Fin.init n) θ₁ y' j) * dPreAct σ C_W (Fin.init n) θ₁ y' v' j
      have hdiff_eq : ∀ q : NetParams (Fin.init n) × LayerParams nPrev nOut,
          |dPreAct σ C_W n q x v i - dPreAct σ C_W n q y v i| ^ p =
            |Real.sqrt (C_W / (nPrev : ℝ)) * ∑ j : Fin nPrev, q.2.1 i j * termFn j q.1| ^ (2 * m) :=
        fun q ↦ by
          rw [hm_eq, show dPreAct σ C_W n q x v i - dPreAct σ C_W n q y v i =
              Real.sqrt (C_W / (nPrev : ℝ)) * ∑ j : Fin nPrev, q.2.1 i j * termFn j q.1 from by
            have hx := dPreAct_succ_apply σ C_W n q x v i
            have hy := dPreAct_succ_apply σ C_W n q y v i
            change (dPreAct σ C_W n q x v).ofLp i - (dPreAct σ C_W n q y v).ofLp i = _
            rw [hx, hy]; simp only [termFn, mul_sub, Finset.sum_sub_distrib]; ring]
      have hint_prod : Integrable (fun q : NetParams (Fin.init n) × LayerParams nPrev nOut ↦
          |Real.sqrt (C_W / (nPrev : ℝ)) * ∑ j : Fin nPrev, q.2.1 i j * termFn j q.1| ^ (2 * m))
          (P_prev.prod P_layer) :=
        (((memLp_dPreAct_apply_netMeasure hσ hσ' hμ₁ hμDeep C_W C_b n x v i p).sub
          (memLp_dPreAct_apply_netMeasure hσ hσ' hμ₁ hμDeep C_W C_b n y v i
            p)).integrable_norm_pow (by omega)).congr
          (.of_forall fun q ↦ by dsimp only [Pi.sub_apply]; rw [Real.norm_eq_abs]; exact hdiff_eq q)
      let hmemZ (z : EuclideanSpace ℝ (Fin (Fin.init n 0))) (j : Fin nPrev) :=
        memLp_preAct_apply_netMeasure hσ hμ₁ hμDeep C_W C_b (Fin.init n) z j
      let hmemDZ (z : EuclideanSpace ℝ (Fin (Fin.init n 0))) (j : Fin nPrev) :=
        memLp_dPreAct_apply_netMeasure hσ hσ' hμ₁ hμDeep C_W C_b (Fin.init n) z v' j
      have hterm_int : ∀ j : Fin nPrev, Integrable (fun θ₁ ↦ |termFn j θ₁| ^ (2 * m)) P_prev :=
        fun j ↦ by
          rw [hm_eq]
          simpa [Real.norm_eq_abs, termFn] using ((memLp_mul_of_memLp_two_mul (r := p)
            (memLp_poly_comp_of_memLp_all hσ' (hmemZ x' j) (2 * p)) (hmemDZ x' j (2 * p))).sub
            (memLp_mul_of_memLp_two_mul (r := p)
              (memLp_poly_comp_of_memLp_all hσ' (hmemZ y' j) (2 * p))
              (hmemDZ y' j (2 * p)))).integrable_norm_pow (by omega)
      have hterm_bd : ∀ j : Fin nPrev, ∫ θ₁, |termFn j θ₁| ^ (2 * m) ∂P_prev ≤
          2 ^ p * (C_t1 + C_t2) * ‖x' - y'‖ ^ p := fun j ↦ by
        rw [hm_eq]
        let f₁ : NetParams (Fin.init n) → ℝ := fun θ₁ ↦
          deriv σ (preAct σ C_W (Fin.init n) θ₁ x' j) - deriv σ (preAct σ C_W (Fin.init n) θ₁ y' j)
        let g₁ : NetParams (Fin.init n) → ℝ := fun θ₁ ↦ dPreAct σ C_W (Fin.init n) θ₁ x' v' j
        let f₂ : NetParams (Fin.init n) → ℝ := fun θ₁ ↦ deriv σ (preAct σ C_W (Fin.init n) θ₁ y' j)
        let g₂ : NetParams (Fin.init n) → ℝ := fun θ₁ ↦
          dPreAct σ C_W (Fin.init n) θ₁ x' v' j - dPreAct σ C_W (Fin.init n) θ₁ y' v' j
        have hf₁_lp : MemLp f₁ ((2 * p : ℕ) : ℝ≥0∞) P_prev :=
          (memLp_poly_comp_of_memLp_all hσ' (hmemZ x' j) (2 * p)).sub
            (memLp_poly_comp_of_memLp_all hσ' (hmemZ y' j) (2 * p))
        have hg₁_lp : MemLp g₁ ((2 * p : ℕ) : ℝ≥0∞) P_prev := hmemDZ x' j (2 * p)
        have hf₂_lp : MemLp f₂ ((2 * p : ℕ) : ℝ≥0∞) P_prev :=
          memLp_poly_comp_of_memLp_all hσ' (hmemZ y' j) (2 * p)
        have hg₂_lp : MemLp g₂ ((2 * p : ℕ) : ℝ≥0∞) P_prev :=
          (hmemDZ x' j (2 * p)).sub (hmemDZ y' j (2 * p))
        have hint₁ : Integrable (fun θ₁ ↦ |f₁ θ₁| ^ p * |g₁ θ₁| ^ p) P_prev := by
          simpa [Real.norm_eq_abs, abs_mul, mul_pow] using
            (memLp_mul_of_memLp_two_mul hf₁_lp hg₁_lp).integrable_norm_pow (by omega)
        have hint₂ : Integrable (fun θ₁ ↦ |f₂ θ₁| ^ p * |g₂ θ₁| ^ p) P_prev := by
          simpa [Real.norm_eq_abs, abs_mul, mul_pow] using
            (memLp_mul_of_memLp_two_mul hf₂_lp hg₂_lp).integrable_norm_pow (by omega)
        have hsq_p : Real.sqrt (‖x' - y'‖ ^ (2 * p)) = ‖x' - y'‖ ^ p := by
          rw [mul_comm 2 p, pow_mul, Real.sqrt_sq (pow_nonneg (norm_nonneg _) _)]
        have hf₁_bd : ∫ θ₁, |f₁ θ₁| ^ (2 * p) ∂P_prev ≤ C_sd * ‖x' - y'‖ ^ (2 * p) := by
          have hxm : ∫ θ₁, |preAct σ C_W (Fin.init n) θ₁ x' j| ^ (2 * (2 * p) * k_lip') ∂P_prev ≤
              M_z1 := by
            rw [show 2 * (2 * p) * k_lip' = 4 * p * k_lip' by ring]
            exact hMz1_bd _ hn0 hinit_pos x' hxR j
          have hym : ∫ θ₁, |preAct σ C_W (Fin.init n) θ₁ y' j| ^ (2 * (2 * p) * k_lip') ∂P_prev ≤
              M_z1 := by
            rw [show 2 * (2 * p) * k_lip' = 4 * p * k_lip' by ring]
            exact hMz1_bd _ hn0 hinit_pos y' hyR j
          have hxy : ∫ θ₁, |preAct σ C_W (Fin.init n) θ₁ x' j -
              preAct σ C_W (Fin.init n) θ₁ y' j| ^ (2 * (2 * p)) ∂P_prev ≤
              C_z * ‖x' - y'‖ ^ (4 * p) := by
            rw [show 2 * (2 * p) = 4 * p by ring]; exact hCz_bd _ hn0 hinit_pos x' y' hxR hyR j
          refine (poly_lip_diff_pow_integral_le (g := deriv σ) (q := 2 * p) (by omega) hClip' hlip'
            (hmemZ x' j) (hmemZ y' j)
            (by simpa [Real.norm_eq_abs] using hf₁_lp.integrable_norm_pow (by omega))
            hxm hym hxy).trans_eq ?_
          rw [Real.sqrt_mul hCz_nn, show Real.sqrt (‖x' - y'‖ ^ (4 * p)) = ‖x' - y'‖ ^ (2 * p)
            from by rw [show 4 * p = (2 * p) * 2 by ring, pow_mul,
              Real.sqrt_sq (pow_nonneg (norm_nonneg _) _)]]; dsimp only [C_sd]; ring
        have h1_bd : ∫ θ₁, |f₁ θ₁| ^ p * |g₁ θ₁| ^ p ∂P_prev ≤ C_t1 * ‖x' - y'‖ ^ p := by
          refine (integral_mul_abs_pow_cs (by omega) hf₁_lp hg₁_lp hf₁_bd
            (hMdz_bd _ hn0 hinit_pos x' v' hxR hv1 j)).trans_eq ?_
          rw [Real.sqrt_mul (by positivity : 0 ≤ C_sd), hsq_p]; dsimp only [C_t1]; ring
        have hf₂_bd : ∫ θ₁, |f₂ θ₁| ^ (2 * p) ∂P_prev ≤ (2 * C_bd') ^ (2 * p) * (1 + M_z2) :=
          integral_poly_comp_pow_le (by omega) hCbd' hbd' (hmemZ y' j)
            (by simpa [Real.norm_eq_abs] using hf₂_lp.integrable_norm_pow (by omega))
            (hMz2_bd _ hn0 hinit_pos y' hyR j)
        have h2_bd : ∫ θ₁, |f₂ θ₁| ^ p * |g₂ θ₁| ^ p ∂P_prev ≤ C_t2 * ‖x' - y'‖ ^ p := by
          refine (integral_mul_abs_pow_cs (by omega) hf₂_lp hg₂_lp hf₂_bd
            (hCprev_bd _ hn0 hinit_pos x' y' v' hxR hyR hv1 j)).trans_eq ?_
          rw [show (2 * C_bd') ^ (2 * p) = ((2 * C_bd') ^ p) ^ 2 by rw [← pow_mul, mul_comm p 2],
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
            Real.sqrt_mul hCprev_nn, hsq_p]; dsimp only [C_t2]; ring
        have hmono : ∫ θ₁, |termFn j θ₁| ^ p ∂P_prev ≤
            ∫ θ₁, 2 ^ p * (|f₁ θ₁| ^ p * |g₁ θ₁| ^ p + |f₂ θ₁| ^ p * |g₂ θ₁| ^ p) ∂P_prev :=
          integral_mono (hm_eq ▸ hterm_int j) ((hint₁.add hint₂).const_mul _) fun θ₁ ↦ by
            have hsplit : termFn j θ₁ = f₁ θ₁ * g₁ θ₁ + f₂ θ₁ * g₂ θ₁ := by
              dsimp only [termFn, f₁, g₁, f₂, g₂]; ring
            set a := |f₁ θ₁ * g₁ θ₁|; set b := |f₂ θ₁ * g₂ θ₁|
            have hmax : (max a b) ^ p ≤ a ^ p + b ^ p := by
              rcases le_total a b with h | h
              · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
              · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
            have hle0 : |termFn j θ₁| ≤ 2 * max a b := by
              rw [hsplit]; linarith [abs_add_le (f₁ θ₁ * g₁ θ₁) (f₂ θ₁ * g₂ θ₁),
                le_max_left a b, le_max_right a b]
            have h1 : |termFn j θ₁| ^ p ≤ 2 ^ p * (a ^ p + b ^ p) :=
              ((pow_le_pow_left₀ (abs_nonneg (termFn j θ₁)) hle0 p).trans_eq (mul_pow 2 _ p)).trans
                (mul_le_mul_of_nonneg_left hmax (by positivity))
            simpa only [a, b, abs_mul, mul_pow] using h1
        rw [integral_const_mul, integral_add hint₁ hint₂] at hmono
        exact hmono.trans ((mul_le_mul_of_nonneg_left (add_le_add h1_bd h2_bd)
          (by positivity)).trans_eq (by ring))
      change ∫ q : NetParams (Fin.init n) × LayerParams nPrev nOut,
          |dPreAct σ C_W n q x v i - dPreAct σ C_W n q y v i| ^ p ∂(P_prev.prod P_layer) ≤
        C_tot * ‖x' - y'‖ ^ p
      rw [integral_congr_ae (.of_forall hdiff_eq)]
      exact (layer_succ_inner_pow_integral_le C_b hnPrev_pos hB_nn
        (hlayer_bd nPrev nOut hnPrev_pos) i termFn hint_prod hterm_int hterm_bd).trans_eq
        (by dsimp only [C_tot]; ring)

/-! ### Smooth `C¹` equi-Lipschitz bound and non-vacuity witness -/

private lemma lintegral_enorm_euclidean_rpow_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {p : ℕ} (hp_even : Even p) (hp2 : 2 ≤ p) (V : Ω → EuclideanSpace ℝ ι)
    (hV_int : ∀ i : ι, Integrable (fun θ ↦ |V θ i| ^ p) P)
    {B_coord : ℝ} (hV_bd : ∀ i : ι, ∫ θ, |V θ i| ^ p ∂P ≤ B_coord) :
    ∫⁻ θ, ‖V θ‖ₑ ^ (p : ℝ) ∂P ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) ^ (p / 2) * B_coord) := by
  set m : ℕ := p / 2; have hm_eq : 2 * m = p := by obtain ⟨k, hk⟩ := hp_even; omega
  have hm1 : 1 ≤ m := by omega
  have hm_pow : (Fintype.card ι : ℝ) ^ (m - 1) * (Fintype.card ι : ℝ) =
      (Fintype.card ι : ℝ) ^ m := by
    have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm1; conv_rhs => rw [← hsub, pow_succ]
  calc ∫⁻ θ, ‖V θ‖ₑ ^ (p : ℝ) ∂P
      ≤ ∫⁻ θ, ENNReal.ofReal ((Fintype.card ι : ℝ) ^ (m - 1) * ∑ i : ι, |V θ i| ^ p) ∂P :=
        lintegral_mono fun θ ↦ by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (Nat.cast_nonneg p),
            Real.rpow_natCast]
          exact ENNReal.ofReal_le_ofReal
            (by simpa only [hm_eq] using enorm_rpow_euclidean_le_sum hm1 (V θ))
    _ = ENNReal.ofReal ((Fintype.card ι : ℝ) ^ (m - 1) * ∑ i : ι, ∫ θ, |V θ i| ^ p ∂P) := by
        rw [← ofReal_integral_eq_lintegral_ofReal
            ((integrable_finsetSum Finset.univ fun i _ ↦ hV_int i).const_mul _)
            (.of_forall fun _ ↦ by positivity),
          integral_const_mul, integral_finsetSum _ fun i _ ↦ hV_int i]
    _ ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) ^ m * B_coord) := ENNReal.ofReal_le_ofReal (by
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hV_bd i)
          (by positivity)).trans_eq ?_
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rw [← mul_assoc, hm_pow])

private lemma prob_compl_le_of_one_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (hs : MeasurableSet s) {a : ℝ≥0∞}
    (h : 1 - a ≤ P s) : P sᶜ ≤ a := by
  have h1 : (1 : ℝ≥0∞) ≤ P s + a := tsub_le_iff_right.mp h
  rw [← measure_univ (μ := P), ← Set.union_compl_self s,
    measure_union disjoint_compl_right hs.compl] at h1
  exact (ENNReal.add_le_add_iff_left (measure_ne_top P s)).mp h1

private lemma measurableSet_holder_and_norm_bound {Ω ι F : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [PseudoMetricSpace ι] [NormedAddCommGroup F]
    {X : Ω → ι → F} (hX : ∀ t : ι, Continuous fun ω ↦ X ω t) (C γ : ℝ) :
    MeasurableSet {ω | (∀ s t : ι, dist (X ω s) (X ω t) ≤ C * dist s t ^ γ) ∧
      (∀ t : ι, ‖X ω t‖ ≤ C)} := by
  refine IsClosed.measurableSet ?_
  rw [show {ω | (∀ s t : ι, dist (X ω s) (X ω t) ≤ C * dist s t ^ γ) ∧ (∀ t : ι, ‖X ω t‖ ≤ C)} =
      (⋂ s : ι, ⋂ t : ι, {ω | dist (X ω s) (X ω t) ≤ C * dist s t ^ γ}) ∩
      (⋂ t : ι, {ω | ‖X ω t‖ ≤ C}) by ext ω; simp]
  exact (isClosed_iInter fun s ↦ isClosed_iInter fun t ↦
    isClosed_le ((hX s).dist (hX t)) continuous_const).inter
    (isClosed_iInter fun t ↦ isClosed_le (hX t).norm continuous_const)

/-- **Smooth `C¹` Uniform High-Probability Equi-Lipschitz and Equiboundedness Bound**: if `σ` is
everywhere differentiable and `deriv σ` satisfies `IsPolyBoundedAbsCont`, then for every compact
`T ⊆ ℝ^{n₀}` and every `ε > 0`, there exists `C > 0` independent of all hidden-layer widths `w`
such that the network realization on `T` is simultaneously `C`-Lipschitz (`γ = 1`) and bounded in
norm by `C` with probability at least `1 - ENNReal.ofReal ε`. -/
theorem exists_lipschitz_and_norm_bound_prob_ge_netMeasure_of_smooth
    {σ : ℝ → ℝ} (hσ_diff : Differentiable ℝ σ) (hσ' : IsPolyBoundedAbsCont (deriv σ))
    {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0)
    {n₀ nOut L : ℕ} {T : Set (EuclideanSpace ℝ (Fin n₀))} (hT : IsCompact T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (w : Fin L → ℕ), (∀ l, 0 < w l) →
      1 - ENNReal.ofReal ε ≤
        netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut w)
          {θ | (∀ s t : T, dist (preAct σ C_W (fullWidths n₀ nOut w) θ s.1)
                  (preAct σ C_W (fullWidths n₀ nOut w) θ t.1) ≤ C * dist s t) ∧
                (∀ t : T, ‖preAct σ C_W (fullWidths n₀ nOut w) θ t.1‖ ≤ C)} := by
  have _ := hμ₁.isProbabilityMeasure; have _ := hμDeep.isProbabilityMeasure
  have hσ : IsPolyBoundedAbsCont σ := isPolyBoundedAbsCont_of_differentiable_deriv hσ_diff hσ'
  rcases Nat.eq_zero_or_pos n₀ with rfl | _
  · obtain ⟨C, hC_pos, hprob⟩ := exists_holder_and_norm_bound_prob_ge_netMeasure hσ hμ₁ hμDeep
      hCW C_b (nOut := nOut) (L := L) hT (γ := 1 / 2) (by norm_num) (by norm_num) hε
    refine ⟨C, hC_pos, fun w hw ↦ (hprob w hw).trans (measure_mono fun θ hθ ↦ ⟨fun s t ↦ ?_, hθ.2⟩)⟩
    rw [Subsingleton.elim s.1 t.1, dist_self]; exact mul_nonneg hC_pos.le dist_nonneg
  · obtain ⟨R₀, hR₀⟩ :=
      (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n₀))).mp hT.isBounded
    set R : ℝ := max R₀ 0; set B : Set (EuclideanSpace ℝ (Fin n₀)) := Metric.closedBall 0 R
    have hT_sub : T ⊆ B := hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
    set p : ℕ := 2 * (n₀ + 1); have hp_even : Even p := even_two_mul _
    have hp2 : 2 ≤ p := by omega
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    have hq : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n₀)) : ℝ) < (p : ℝ) := by
      rw [finrank_euclideanSpace_fin]; exact_mod_cast (by omega : n₀ < p)
    have hγ_lt : (1 / 4 : ℝ) <
        ((p : ℝ) - (Module.finrank ℝ (EuclideanSpace ℝ (Fin n₀)) : ℝ)) / (p : ℝ) := by
      rw [finrank_euclideanSpace_fin, lt_div_iff₀ (by positivity : (0 : ℝ) < (p : ℝ))]
      dsimp only [p]; push_cast; linarith
    obtain ⟨C_inc, hCinc_nn, hCinc_bd⟩ := exists_uniform_dPreAct_increment_bound_gen hσ hσ'
      hμ₁ hμDeep hCW C_b n₀ R L p hp_even hp2
    obtain ⟨C_mom, hCmom_nn, hCmom_bd⟩ :=
      exists_uniform_dPreAct_moment_bound_gen hσ hσ' hμ₁ hμDeep hCW C_b n₀ R L p
    set M_J : ℝ≥0 := Real.toNNReal (max
      (((n₀ * nOut : ℕ) : ℝ) ^ (p / 2) * C_inc) (((n₀ * nOut : ℕ) : ℝ) ^ (p / 2) * C_mom))
    have hMJ_eq : (M_J : ℝ) = max (((n₀ * nOut : ℕ) : ℝ) ^ (p / 2) * C_inc)
        (((n₀ * nOut : ℕ) : ℝ) ^ (p / 2) * C_mom) := Real.coe_toNNReal _ (by positivity)
    obtain ⟨C₁, hC₁_pos, hprob₁⟩ :=
      ProbabilityTheory.exists_holder_and_norm_bound_prob_ge_of_kolmogorov
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n₀)) R) hp1 hq
        (by norm_num : (0 : ℝ) < 1 / 4) hγ_lt M_J M_J (half_pos hε)
    obtain ⟨C₂, _, hprob₂⟩ := exists_holder_and_norm_bound_prob_ge_netMeasure hσ hμ₁ hμDeep
      hCW C_b (nOut := nOut) (L := L) hT (γ := 1 / 2) (by norm_num) (by norm_num) (half_pos hε)
    set C : ℝ := max C₁ C₂
    refine ⟨C, lt_of_lt_of_le hC₁_pos (le_max_left _ _), fun w hw ↦ ?_⟩
    let nw := fullWidths n₀ nOut w; let P := netMeasure μ₁ μDeep C_b nw
    let ιJ := Fin (nw 0) × Fin (nw (Fin.last (L + 1)))
    have hcard_ιJ : Fintype.card ιJ = n₀ * nOut := by
      simp [ιJ, nw, fullWidths_zero, fullWidths_last]
    have hw_pos : ∀ l : Fin L, 0 < nw l.castSucc.succ := fun l ↦ by
      dsimp only [nw]; rw [fullWidths_castSucc_succ]; exact hw l
    have hval_cont : Continuous (fun q : NetParams nw × B ↦
        (q.2.1 : EuclideanSpace ℝ (Fin (nw 0)))) :=
      (continuous_subtype_val : Continuous fun x : B ↦ x.1).comp continuous_snd
    have hJ_uncurry : Continuous (fun q : NetParams nw × B ↦ (WithLp.toLp 2 fun ai : ιJ ↦
        dPreAct σ C_W nw q.1 q.2.1 (EuclideanSpace.single ai.1 1) ai.2 : EuclideanSpace ℝ ιJ)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ai ↦
        (PiLp.continuous_apply 2 _ ai.2).comp <|
          (continuous_dPreAct_uncurry hσ.continuous hσ'.continuous C_W nw
            (EuclideanSpace.single ai.1 1)).comp (continuous_fst.prodMk hval_cont))
    let J : NetParams nw → C(B, EuclideanSpace ℝ ιJ) := fun θ ↦
      ⟨fun x ↦ WithLp.toLp 2 fun ai : ιJ ↦
          dPreAct σ C_W nw θ x.1 (EuclideanSpace.single ai.1 1) ai.2,
        hJ_uncurry.comp (continuous_const.prodMk continuous_id)⟩
    have hJ_cont : Continuous J := ContinuousMap.continuous_of_continuous_uncurry _ hJ_uncurry
    have hsingle_le : ∀ a : Fin (nw 0), ‖EuclideanSpace.single a (1 : ℝ)‖ ≤ 1 := fun a ↦
      ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (nw 0))).1 a).le
    have hkol_J : ∀ s t : B, ∫⁻ θ, edist (J θ s) (J θ t) ^ (p : ℝ) ∂P ≤
        (M_J : ℝ≥0∞) * edist s t ^ (p : ℝ) := fun s t ↦ by
      simp_rw [eDist_eq_eNorm_sub]
      have hle := lintegral_enorm_euclidean_rpow_le (P := P) hp_even hp2 (fun θ ↦ J θ s - J θ t)
        (fun ai ↦ by simpa only [PiLp.sub_apply, Pi.sub_apply, Real.norm_eq_abs, J,
            ContinuousMap.coe_mk] using
          ((memLp_dPreAct_apply_netMeasure hσ hσ' hμ₁ hμDeep C_W C_b nw s.1
              (EuclideanSpace.single ai.1 1) ai.2 p).sub
            (memLp_dPreAct_apply_netMeasure hσ hσ' hμ₁ hμDeep C_W C_b nw t.1
              (EuclideanSpace.single ai.1 1) ai.2 p)).integrable_norm_pow (by omega))
        (fun ai ↦ hCinc_bd nw (fullWidths_zero n₀ nOut w) hw_pos s.1 t.1
          (EuclideanSpace.single ai.1 1) (mem_closedBall_zero_iff.mp s.2)
          (mem_closedBall_zero_iff.mp t.2) (hsingle_le ai.1) ai.2)
      have hle_real : (Fintype.card ιJ : ℝ) ^ (p / 2) * (C_inc * ‖s.1 - t.1‖ ^ p) ≤
          (M_J : ℝ) * ‖s.1 - t.1‖ ^ p := by
        rw [hcard_ιJ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hMJ_eq ▸ le_max_left _ _) (pow_nonneg (norm_nonneg _) p)
      refine hle.trans ((ENNReal.ofReal_le_ofReal hle_real).trans_eq ?_)
      rw [ENNReal.ofReal_mul (NNReal.coe_nonneg M_J), ENNReal.ofReal_coe_nnreal,
        edist_dist, Subtype.dist_eq, dist_eq_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (Nat.cast_nonneg p), Real.rpow_natCast]
    have hnorm_J : ∀ t : B, ∫⁻ θ, ‖J θ t‖ₑ ^ (p : ℝ) ∂P ≤ (M_J : ℝ≥0∞) := fun t ↦ by
      have hle := lintegral_enorm_euclidean_rpow_le (P := P) hp_even hp2 (fun θ ↦ J θ t)
        (fun ai ↦ by simpa only [Real.norm_eq_abs, J, ContinuousMap.coe_mk] using
          (memLp_dPreAct_apply_netMeasure hσ hσ' hμ₁ hμDeep C_W C_b nw t.1
            (EuclideanSpace.single ai.1 1) ai.2 p).integrable_norm_pow (by omega))
        (fun ai ↦ hCmom_bd nw (fullWidths_zero n₀ nOut w) hw_pos t.1
          (EuclideanSpace.single ai.1 1) (mem_closedBall_zero_iff.mp t.2) (hsingle_le ai.1) ai.2)
      rw [hcard_ιJ] at hle
      exact hle.trans ((ENNReal.ofReal_le_ofReal (hMJ_eq ▸ le_max_right _ _)).trans_eq
        ENNReal.ofReal_coe_nnreal)
    let E₁ : Set (NetParams nw) :=
      {θ | (∀ s t : B, dist (J θ s) (J θ t) ≤ C₁ * dist s t ^ (1 / 4 : ℝ)) ∧
        (∀ t : B, ‖J θ t‖ ≤ C₁)}
    let E₂ : Set (NetParams nw) :=
      {θ | (∀ s t : T, dist (preAct σ C_W nw θ s.1) (preAct σ C_W nw θ t.1) ≤
              C₂ * dist s t ^ (1 / 2 : ℝ)) ∧ (∀ t : T, ‖preAct σ C_W nw θ t.1‖ ≤ C₂)}
    let Agood : Set (NetParams nw) :=
      {θ | (∀ s t : T, dist (preAct σ C_W nw θ s.1) (preAct σ C_W nw θ t.1) ≤ C * dist s t) ∧
            (∀ t : T, ‖preAct σ C_W nw θ t.1‖ ≤ C)}
    have hsub : E₁ ∩ E₂ ⊆ Agood := fun θ ⟨h₁, h₂⟩ ↦ by
      refine ⟨fun s t ↦ ?_, fun t ↦ (h₂.2 t).trans (le_max_right C₁ C₂)⟩
      have hmvt := (convex_closedBall (0 : EuclideanSpace ℝ (Fin (nw 0)))
        R).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := preAct σ C_W nw θ) (f' := dPreActCLM σ C_W nw θ)
        (fun x _ ↦ (hasFDerivAt_preAct hσ_diff C_W nw θ x).hasFDerivWithinAt)
        (fun x hx ↦ (opNorm_dPreActCLM_le_frobenius σ C_W nw θ x).trans (h₁.2 ⟨x, hx⟩))
        (hT_sub t.2) (hT_sub s.2)
      rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
      exact hmvt.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (norm_nonneg _))
    have hcompl : P Agoodᶜ ≤ ENNReal.ofReal ε := by
      calc P Agoodᶜ ≤ P (E₁ ∩ E₂)ᶜ := measure_mono (Set.compl_subset_compl.mpr hsub)
        _ = P (E₁ᶜ ∪ E₂ᶜ) := by rw [Set.compl_inter]
        _ ≤ P E₁ᶜ + P E₂ᶜ := measure_union_le _ _
        _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add
            (prob_compl_le_of_one_sub_le
              (measurableSet_holder_and_norm_bound
                (fun t ↦ (continuous_eval_const t).comp hJ_cont) C₁ _)
              (hprob₁ (P := P) J
                (fun s t ↦ ((continuous_eval_const s).edist
                  (continuous_eval_const t)).measurable.comp hJ_cont.measurable)
                (fun t ↦ continuous_eNorm.measurable.comp
                  ((continuous_eval_const t).measurable.comp hJ_cont.measurable)) hkol_J hnorm_J))
            (prob_compl_le_of_one_sub_le (measurableSet_holder_and_norm_bound
              (fun x : T ↦ (continuous_preAct_uncurry hσ.continuous C_W nw).comp
                (continuous_id.prodMk continuous_const)) C₂ _) (hprob₂ w hw))
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    exact tsub_le_iff_right.mpr <| (by rw [Set.union_compl_self, measure_univ] :
      (1 : ℝ≥0∞) = P (Agood ∪ Agoodᶜ)).trans_le <|
        (measure_union_le _ _).trans (add_le_add le_rfl hcompl)

/-- Non-vacuity witness for `exists_lipschitz_and_norm_bound_prob_ge_netMeasure_of_smooth` on the
smooth non-linear activation `Real.sin` with standard Gaussian weights and biases on the closed
unit ball in `ℝ²`. -/
theorem exists_lipschitz_and_norm_bound_prob_ge_netMeasure_sin_witness :
    ∃ C > (0 : ℝ), ∀ (w : Fin 1 → ℕ), (∀ l, 0 < w l) →
      1 - ENNReal.ofReal (1 / 2 : ℝ) ≤
        netMeasure (gaussianReal 0 1) (gaussianReal 0 1) 1 (fullWidths 2 1 w)
          {θ | (∀ s t : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
                  dist (preAct Real.sin 1 (fullWidths 2 1 w) θ s.1)
                    (preAct Real.sin 1 (fullWidths 2 1 w) θ t.1) ≤ C * dist s t) ∧
                (∀ t : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
                  ‖preAct Real.sin 1 (fullWidths 2 1 w) θ t.1‖ ≤ C)} := by
  have hcos_lip : LipschitzWith 1 (deriv Real.sin) := by
    rw [Real.deriv_sin]
    refine lipschitzWith_of_nnNorm_deriv_le Real.differentiable_cos fun x ↦ ?_
    rw [Real.deriv_cos, nnNorm_neg, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one,
      Real.norm_eq_abs]; exact Real.abs_sin_le_one x
  exact exists_lipschitz_and_norm_bound_prob_ge_netMeasure_of_smooth Real.differentiable_sin
    (IsPolyBoundedAbsCont.of_lipschitzWith hcos_lip)
    isCenteredUnitVarAllMoments_gaussianReal isCenteredUnitVarAllMoments_gaussianReal
    zero_le_one 1 (isCompact_closedBall 0 1) (by norm_num)

end Papers.arxiv_2107_01562
