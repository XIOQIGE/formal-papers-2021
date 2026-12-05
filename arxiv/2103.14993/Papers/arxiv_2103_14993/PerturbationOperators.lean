module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdolreza Tahmasebi Birgani, Mohammad
   Sadegh Asgari, "(p, q)-Frame measures on LCA groups: Perturbations and construction",
   arXiv:2103.14993, https://arxiv.org/abs/2103.14993, DOI:
   https://doi.org/10.1016/j.jmaa.2021.125183. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Papers.arxiv_2103_14993.Defs
public import Papers.arxiv_2103_14993.SupportAndLp

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Group.CompactOpen
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.MeasureTheory.Function.Lp.Dual

/-!
# Perturbation Lemma, Analysis Operator, and Synthesis Operator

This module formalizes the operator-theoretic foundations of Section 4 of `arXiv:2103.14993`:

* Proposition 4.1 (`pro4.1`): counterexample (`pro4_1_counterexample`) showing that `U : X → Y`
  between distinct Banach spaces need not be surjective or invertible, together with the repaired
  bounded-invertibility theorem (`pro4_1_repaired` and `pro4_1_repaired_linearMap`) on a single
  Banach space `X` proved by uniform lower-bound homotopy continuation.
* Definition 4.2 (`def4.2`): analysis operator `analysisOp` (`U_{μ,ν} : L^p(μ) →L[ℂ] L^q(ν)`).
* Definition 4.3 (`def4.3`): synthesis operator `synthesisOp`
  (`T_{μ,ν} : L^{q'}(ν) →L[ℂ] L^{p'}(μ)`).
* Corollary 4.0001 (`cor4.0001`): sesquilinear duality between `analysisOp` and `synthesisOp`.
* Proposition 4.001 (`pro4.001`): counterexample (`pro4_001_counterexample`) when `ν` is infinite,
  and the sharp `L^1 ∩ L^{q'}` identification (`pro4_001_repaired`) via Fubini's theorem.
* Corollaries 4.4 and 4.5 (`cor4.4`, `cor4.5`): `L^2` adjoint identity `U_{μ,ν}^* = T_{μ,ν}`
  (`cor4_4`, `cor4_4_general`) and invertibility/bounds for `T_{μ,ν} ∘ T_{μ,ν}^*` (`cor4_5`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2103_14993

/-! ### Proposition 4.1: Counterexample and repaired operator perturbation lemma -/

section OperatorPerturbation

/-- Counterexample showing Proposition 4.1 (`pro4.1`) fails when `X` and `Y` are distinct Banach
spaces: for `ι : ℝ →L[ℝ] ℝ × ℝ` and `U = ι`, `‖ι x - U x‖ ≤ 0` yet `U` is not surjective or
invertible. -/
theorem pro4_1_counterexample :
    ∃ (ι U : ℝ →L[ℝ] ℝ × ℝ),
      Isometry ι ∧ (∀ x : ℝ, ‖ι x - U x‖ ≤ 0 * ‖x‖ + 0 * ‖U x‖) ∧
        ¬ Function.Surjective U ∧ ¬ U.IsInvertible := by
  let ι : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inl ℝ ℝ ℝ
  refine ⟨ι, ι, AddMonoidHomClass.isometry_of_norm ι fun x ↦ ?_, fun _ ↦ by simp, ?_, ?_⟩
  · simp [ι, Prod.norm_def]
  · intro hsurj; obtain ⟨_, hx⟩ := hsurj (0, 1); have : (0 : ℝ) = 1 := congrArg Prod.snd hx
    norm_num at this
  · intro ⟨e, he⟩; obtain ⟨_, hx⟩ := (he ▸ e.surjective : Function.Surjective ι) (0, 1)
    have : (0 : ℝ) = 1 := congrArg Prod.snd hx; norm_num at this

/-- **Repaired Proposition 4.1 (`pro4.1`)**: on a Banach space `X` over `𝕜` (`ℝ` or `ℂ`), if
`U : X →L[𝕜] X` satisfies `‖x - U x‖ ≤ C * ‖x‖ + D * ‖U x‖` with `0 ≤ C, D < 1`, then `U` is a
unit (`IsUnit U`) with continuous linear inverse `V.symm` satisfying all four sharp norm bounds. -/
theorem pro4_1_repaired {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] {U : X →L[𝕜] X} {C D : ℝ} (hC0 : 0 ≤ C) (hC1 : C < 1) (hD0 : 0 ≤ D)
    (hD1 : D < 1) (hU : ∀ x : X, ‖x - U x‖ ≤ C * ‖x‖ + D * ‖U x‖) :
    IsUnit U ∧ ∃ V : X ≃L[𝕜] X, V.toContinuousLinearMap = U ∧
      (∀ x : X, ((1 - C) / (1 + D)) * ‖x‖ ≤ ‖U x‖ ∧ ‖U x‖ ≤ ((1 + C) / (1 - D)) * ‖x‖) ∧
      (∀ x : X, ((1 - D) / (1 + C)) * ‖x‖ ≤ ‖V.symm x‖ ∧
        ‖V.symm x‖ ≤ ((1 + D) / (1 - C)) * ‖x‖) := by
  let T : ℝ → (X →L[𝕜] X) := fun t ↦
    ((1 - t : ℝ) : 𝕜) • (1 : X →L[𝕜] X) + ((t : ℝ) : 𝕜) • U
  let c₀ : ℝ := (1 - max C D) / (1 + D)
  have h1D_pos : 0 < 1 + D := by linarith
  have h1mD_pos : 0 < 1 - D := by linarith
  have h1C_pos : 0 < 1 + C := by linarith
  have h1mC_pos : 0 < 1 - C := by linarith
  have hc₀_pos : 0 < c₀ := div_pos (sub_pos.mpr (max_lt hC1 hD1)) h1D_pos
  have hT_low : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : X, c₀ * ‖x‖ ≤ ‖T t x‖ := by
    intro t ⟨ht0, ht1⟩ x
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have ht_U : t * ‖U x‖ ≤ ‖T t x‖ + (1 - t) * ‖x‖ := by
      have hsplit : ((t : ℝ) : 𝕜) • U x = T t x - ((1 - t : ℝ) : 𝕜) • x := by
        change ((t : ℝ) : 𝕜) • U x = (((1 - t : ℝ) : 𝕜) • x + ((t : ℝ) : 𝕜) • U x) - _; abel
      calc t * ‖U x‖ = ‖((t : ℝ) : 𝕜) • U x‖ := by
            rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht0]
        _ = ‖T t x - ((1 - t : ℝ) : 𝕜) • x‖ := congrArg norm hsplit
        _ ≤ ‖T t x‖ + ‖((1 - t : ℝ) : 𝕜) • x‖ := norm_sub_le _ _
        _ = ‖T t x‖ + (1 - t) * ‖x‖ := by
            rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg h1t]
    have hx_split : x = T t x + ((t : ℝ) : 𝕜) • (x - U x) := by
      change x = (((1 - t : ℝ) : 𝕜) • x + ((t : ℝ) : 𝕜) • U x) + ((t : ℝ) : 𝕜) • (x - U x)
      have h1 : ((1 - t : ℝ) : 𝕜) • x + ((t : ℝ) : 𝕜) • x = x := by
        rw [← add_smul, show ((1 - t : ℝ) : 𝕜) + ((t : ℝ) : 𝕜) = 1 by norm_cast; ring, one_smul]
      rw [smul_sub]; calc x = ((1 - t : ℝ) : 𝕜) • x + ((t : ℝ) : 𝕜) • x := h1.symm
        _ = _ := by abel
    have hx_bound : ‖x‖ ≤ (1 + D) * ‖T t x‖ + (t * C + (1 - t) * D) * ‖x‖ := by
      have hadd := norm_add_le (T t x) (((t : ℝ) : 𝕜) • (x - U x))
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht0] at hadd
      calc ‖x‖ = ‖T t x + ((t : ℝ) : 𝕜) • (x - U x)‖ := congrArg norm hx_split
        _ ≤ ‖T t x‖ + t * ‖x - U x‖ := hadd
        _ ≤ ‖T t x‖ + t * (C * ‖x‖ + D * ‖U x‖) := by gcongr; exact hU x
        _ = ‖T t x‖ + (t * C) * ‖x‖ + D * (t * ‖U x‖) := by ring
        _ ≤ ‖T t x‖ + (t * C) * ‖x‖ + D * (‖T t x‖ + (1 - t) * ‖x‖) := by gcongr
        _ = (1 + D) * ‖T t x‖ + (t * C + (1 - t) * D) * ‖x‖ := by ring
    have hconvex : t * C + (1 - t) * D ≤ max C D := by
      calc t * C + (1 - t) * D ≤ t * max C D + (1 - t) * max C D := by
            gcongr; exacts [le_max_left C D, le_max_right C D]
        _ = max C D := by ring
    have hfinal : (1 - max C D) * ‖x‖ ≤ (1 + D) * ‖T t x‖ := by nlinarith [norm_nonneg x]
    rw [div_mul_eq_mul_div, div_le_iff₀ h1D_pos]; linarith
  obtain ⟨N, hN_pos, hN_lt⟩ : ∃ N : ℕ, 0 < N ∧ ‖U - 1‖ / (N : ℝ) < c₀ / 2 := by
    obtain ⟨n, hn⟩ := exists_nat_gt (‖U - (1 : X →L[𝕜] X)‖ / (c₀ / 2))
    refine ⟨n + 1, Nat.succ_pos n, ?_⟩
    rw [div_lt_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos n)), mul_comm,
      ← div_lt_iff₀ (half_pos hc₀_pos)]
    exact hn.trans (by push_cast; linarith)
  have hT_unit : ∀ k : ℕ, k ≤ N → IsUnit (T ((k : ℝ) / (N : ℝ))) := by
    intro k hk
    induction k with
    | zero =>
      have h0 : T ((0 : ℕ) / (N : ℝ)) = 1 := by simp [T]
      rw [h0]; exact isUnit_one
    | succ k ih =>
      have hs_mem : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hN_pos)).2 (by exact_mod_cast hk)⟩
      have hdiff :
          T (((k + 1 : ℕ) : ℝ) / (N : ℝ)) - T ((k : ℝ) / (N : ℝ)) =
            (((1 : ℝ) / (N : ℝ) : ℝ) : 𝕜) • (U - 1) := by
        have hc1 : ((1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : 𝕜) -
            ((1 - (k : ℝ) / (N : ℝ) : ℝ) : 𝕜) = -(((1 / (N : ℝ)) : ℝ) : 𝕜) := by
          push_cast; ring
        have hc2 : ((((k + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : 𝕜) - (((k : ℝ) / (N : ℝ) : ℝ) : 𝕜) =
            (((1 / (N : ℝ)) : ℝ) : 𝕜) := by
          push_cast; ring
        ext x
        change (((1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : 𝕜) • x +
            ((((k + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : 𝕜) • U x) -
          (((1 - (k : ℝ) / (N : ℝ) : ℝ) : 𝕜) • x + (((k : ℝ) / (N : ℝ) : ℝ) : 𝕜) • U x) =
          (((1 : ℝ) / (N : ℝ) : ℝ) : 𝕜) • (U x - x)
        calc
          _ = (((1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : 𝕜) -
                ((1 - (k : ℝ) / (N : ℝ) : ℝ) : 𝕜)) • x +
              (((((k + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : 𝕜) -
                (((k : ℝ) / (N : ℝ) : ℝ) : 𝕜)) • U x := by
            simp only [sub_smul]; abel
          _ = _ := by rw [hc1, hc2, smul_sub, neg_smul]; abel
      have hnorm_diff :
          ‖T (((k + 1 : ℕ) : ℝ) / (N : ℝ)) - T ((k : ℝ) / (N : ℝ))‖ < c₀ / 2 := by
        rw [hdiff, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity), one_div,
          inv_mul_eq_div]
        exact hN_lt
      exact ContinuousLinearMap.isUnit_of_forall_mul_norm_le_of_norm_sub_lt
        (hT_low _ hs_mem) (ih (Nat.le_of_succ_le hk)) hnorm_diff
  have hU_unit : IsUnit U := by
    have hNN : (N : ℝ) / (N : ℝ) = 1 := div_self (Nat.cast_ne_zero.mpr hN_pos.ne')
    have h1 : T ((N : ℝ) / (N : ℝ)) = U := by simp [T, hNN]
    simpa [h1] using hT_unit N le_rfl
  obtain ⟨u, hu⟩ := hU_unit
  let V : X ≃L[𝕜] X := ContinuousLinearEquiv.unitsEquiv 𝕜 X u
  have hV_coe : V.toContinuousLinearMap = U := by ext x; exact congrFun (congrArg (⇑) hu) x
  have hU_bounds : ∀ y : X,
      ((1 - C) / (1 + D)) * ‖y‖ ≤ ‖U y‖ ∧ ‖U y‖ ≤ ((1 + C) / (1 - D)) * ‖y‖ := fun y ↦ by
    have hy1 : ‖y‖ - ‖U y‖ ≤ C * ‖y‖ + D * ‖U y‖ := (norm_sub_norm_le y (U y)).trans (hU y)
    have hy2 : ‖U y‖ - ‖y‖ ≤ C * ‖y‖ + D * ‖U y‖ :=
      (norm_sub_norm_le (U y) y).trans (by simpa only [norm_sub_rev] using hU y)
    exact ⟨by rw [div_mul_eq_mul_div, div_le_iff₀ h1D_pos]; linarith,
      by rw [div_mul_eq_mul_div, le_div_iff₀ h1mD_pos]; linarith⟩
  refine ⟨hu ▸ u.isUnit, V, hV_coe, hU_bounds, fun x ↦ ?_⟩
  have hVx : U (V.symm x) = x := by
    calc U (V.symm x) = V (V.symm x) := by rw [← hV_coe]; rfl
      _ = x := V.apply_symm_apply x
  obtain ⟨hlow, hupp⟩ := hU_bounds (V.symm x)
  rw [hVx] at hlow hupp
  rw [div_mul_eq_mul_div, div_le_iff₀ h1D_pos] at hlow
  rw [div_mul_eq_mul_div, le_div_iff₀ h1mD_pos] at hupp
  exact ⟨by rw [div_mul_eq_mul_div, div_le_iff₀ h1C_pos]; linarith,
    by rw [div_mul_eq_mul_div, le_div_iff₀ h1mC_pos]; linarith⟩

/-- Linear-map form of repaired Proposition 4.1 (`pro4.1`): the perturbation inequality
`‖x - U x‖ ≤ C * ‖x‖ + D * ‖U x‖` with `0 ≤ C, D < 1` automatically forces `U` to be bounded,
so the operator is invertible with the same sharp four bounds. -/
theorem pro4_1_repaired_linearMap {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] {U : X →ₗ[𝕜] X} {C D : ℝ} (hC0 : 0 ≤ C) (hC1 : C < 1)
    (hD0 : 0 ≤ D) (hD1 : D < 1) (hU : ∀ x : X, ‖x - U x‖ ≤ C * ‖x‖ + D * ‖U x‖) :
    ∃ V : X ≃L[𝕜] X, (∀ x : X, V x = U x) ∧
      (∀ x : X, ((1 - C) / (1 + D)) * ‖x‖ ≤ ‖U x‖ ∧ ‖U x‖ ≤ ((1 + C) / (1 - D)) * ‖x‖) ∧
      (∀ x : X, ((1 - D) / (1 + C)) * ‖x‖ ≤ ‖V.symm x‖ ∧
        ‖V.symm x‖ ≤ ((1 + D) / (1 - C)) * ‖x‖) := by
  have h1mD : 0 < 1 - D := by linarith
  have hbdd : ∀ x : X, ‖U x‖ ≤ ((1 + C) / (1 - D)) * ‖x‖ := fun x ↦ by
    have hx : ‖U x‖ - ‖x‖ ≤ C * ‖x‖ + D * ‖U x‖ :=
      (norm_sub_norm_le (U x) x).trans (by simpa only [norm_sub_rev] using hU x)
    rw [div_mul_eq_mul_div, le_div_iff₀ h1mD]; linarith
  let U_clm : X →L[𝕜] X := U.mkContinuous ((1 + C) / (1 - D)) hbdd
  obtain ⟨_, V, hV, hU_b, hV_b⟩ := pro4_1_repaired hC0 hC1 hD0 hD1 (U := U_clm) hU
  exact ⟨V, fun x ↦ by calc V x = U_clm x := by rw [← hV]; rfl
    _ = U x := rfl, hU_b, hV_b⟩

end OperatorPerturbation

/-! ### Private `ENNReal`, `Bessel`, and `Lp` helpers -/

section PrivateHelpers

section BesselProj
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]
  [MeasurableSpace (PontryaginDual (Multiplicative G))] {p q B : ℝ} {μ : Measure G}
  {ν : Measure (PontryaginDual (Multiplicative G))}

private lemma bessel_hp (h : IsPQBesselMeasureWith p q B μ ν) : 1 < p :=
  (isPQBesselMeasureWith_iff.1 h).1
private lemma bessel_hq (h : IsPQBesselMeasureWith p q B μ ν) : 1 < q :=
  (isPQBesselMeasureWith_iff.1 h).2.1
private lemma bessel_hB (h : IsPQBesselMeasureWith p q B μ ν) : 0 < B :=
  (isPQBesselMeasureWith_iff.1 h).2.2.1
private lemma bessel_spec (h : IsPQBesselMeasureWith p q B μ ν) {f : G → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    MemLp (fourierTransform μ f) (ENNReal.ofReal q) ν ∧
      eLpNorm (fourierTransform μ f) (ENNReal.ofReal q) ν ^ q ≤
        ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) μ ^ q :=
  (isPQBesselMeasureWith_iff.1 h).2.2.2 f hf
end BesselProj

private lemma one_lt_ofReal_of_one_lt {r : ℝ} (hr : 1 < r) : (1 : ℝ≥0∞) < ENNReal.ofReal r := by
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hr)).2 hr

private lemma fact_one_le_ofReal {r : ℝ} (hr : 1 < r) : Fact (1 ≤ ENNReal.ofReal r) :=
  ⟨(one_lt_ofReal_of_one_lt hr).le⟩

private lemma ennreal_holderConjugate {p p' : ℝ} (hp : p.HolderConjugate p') :
    (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal p') := by
  refine ENNReal.HolderConjugate.of_toReal ?_
  rw [ENNReal.toReal_ofReal hp.pos.le, ENNReal.toReal_ofReal hp.symm.pos.le]; exact hp

private lemma lp_star_add {α : Type*} [MeasurableSpace α] {m : Measure α} {r : ℝ≥0∞}
    (u v : Lp ℂ r m) : star (u + v) = star u + star v := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (u + v), Lp.coeFn_add u v, Lp.coeFn_add (star u) (star v),
    Lp.coeFn_star u, Lp.coeFn_star v] with x h1 h2 h3 h4 h5
  rw [h1, Pi.star_apply, h2, Pi.add_apply, h3, Pi.add_apply, h4, h5, Pi.star_apply,
    Pi.star_apply, star_add]

private lemma lp_star_smul {α : Type*} [MeasurableSpace α] {m : Measure α} {r : ℝ≥0∞}
    (c : ℂ) (u : Lp ℂ r m) : star (c • u) = star c • star u := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (c • u), Lp.coeFn_smul c u, Lp.coeFn_smul (star c) (star u),
    Lp.coeFn_star u] with x h1 h2 h3 h4
  rw [h1, Pi.star_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4,
    Pi.star_apply, star_mul']

private lemma norm_lp_star {α : Type*} [MeasurableSpace α] {m : Measure α} {r : ℝ≥0∞}
    (u : Lp ℂ r m) : ‖star u‖ = ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_star u)]
  congr 1
  exact eLpNorm_congr_norm_ae
    (continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
    (Lp.aestronglyMeasurable u) (ae_of_all _ fun _ ↦ norm_star _)

private lemma enorm_rpow_two (z : ℂ) : ‖z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]

private lemma fourierTransform_add_ae {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsFiniteMeasure μ] {p : ℝ} (hp : 1 < p)
    (u v : Lp ℂ (ENNReal.ofReal p) μ)
    (γ : PontryaginDual (Multiplicative G)) :
    fourierTransform μ (⇑(u + v)) γ = fourierTransform μ (⇑u) γ + fourierTransform μ (⇑v) γ := by
  rw [fourierTransform_congr_ae (Lp.coeFn_add u v) γ]
  exact fourierTransform_add (integrable_of_memLp_of_one_lt hp (Lp.memLp u))
    (integrable_of_memLp_of_one_lt hp (Lp.memLp v)) γ

private lemma fourierTransform_smul_ae {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] {μ : Measure G} {p : ℝ} (c : ℂ)
    (u : Lp ℂ (ENNReal.ofReal p) μ) (γ : PontryaginDual (Multiplicative G)) :
    fourierTransform μ (⇑(c • u)) γ = c * fourierTransform μ (⇑u) γ := by
  rw [fourierTransform_congr_ae (Lp.coeFn_smul c u) γ]
  exact fourierTransform_smul μ c (⇑u) γ

private lemma norm_toLp_le_of_bessel {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableSpace (PontryaginDual (Multiplicative G))] {p q B : ℝ}
    {μ : Measure G} {ν : Measure (PontryaginDual (Multiplicative G))}
    (hBessel : IsPQBesselMeasureWith p q B μ ν) {f : G → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) μ)
    (hhat : MemLp (fourierTransform μ f) (ENNReal.ofReal q) ν)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    ‖hhat.toLp (fourierTransform μ f)‖ ≤ B ^ (1 / q) * ‖hf.toLp f‖ := by
  have hB : 0 < B := bessel_hB hBessel
  have hq0 : 0 < q := by linarith [bessel_hq hBessel]
  have hrpow : ‖hhat.toLp (fourierTransform μ f)‖ ^ q ≤ B * ‖hf.toLp f‖ ^ q :=
    (norm_toLp_fourierTransform_rpow_le_iff (bessel_hq hBessel) hB.le hf hhat).2
      (bessel_spec hBessel hf).2
  calc ‖hhat.toLp (fourierTransform μ f)‖
        = (‖hhat.toLp (fourierTransform μ f)‖ ^ q) ^ (1 / q) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one]
    _ ≤ (B * ‖hf.toLp f‖ ^ q) ^ (1 / q) := Real.rpow_le_rpow (by positivity) hrpow (by positivity)
    _ = B ^ (1 / q) * (‖hf.toLp f‖ ^ q) ^ (1 / q) :=
          Real.mul_rpow hB.le (Real.rpow_nonneg (norm_nonneg _) q)
    _ = B ^ (1 / q) * ‖hf.toLp f‖ := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one]

end PrivateHelpers

/-! ### Definitions 4.2 and 4.3, Corollary 4.0001, and Proposition 4.001 -/

section AnalysisAndSynthesis

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [MeasurableSpace (PontryaginDual (Multiplicative G))]

/-- **Definition 4.2 (`def4.2`)**: the analysis operator
`U_{μ,ν} : L^p(μ) →L[ℂ] L^q(ν)` sending `f` to `fourierTransform μ f` when `ν` is `(p, q)`-Bessel
for the finite Borel measure `μ`. -/
def analysisOp {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))} {p q B : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hBessel : IsPQBesselMeasureWith p q B μ ν) :
    Lp ℂ (ENNReal.ofReal p) μ →L[ℂ] Lp ℂ (ENNReal.ofReal q) ν :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (bessel_spec hBessel (Lp.memLp u)).1.toLp (fourierTransform μ (⇑u))
      map_add' := fun u v ↦ by
        refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
        filter_upwards [Lp.coeFn_add ((bessel_spec hBessel (Lp.memLp u)).1.toLp _)
            ((bessel_spec hBessel (Lp.memLp v)).1.toLp _),
          MemLp.coeFn_toLp (bessel_spec hBessel (Lp.memLp u)).1,
          MemLp.coeFn_toLp (bessel_spec hBessel (Lp.memLp v)).1] with γ hadd hu hv
        rw [hadd, Pi.add_apply, hu, hv, fourierTransform_add_ae (bessel_hp hBessel) u v γ]
      map_smul' := fun c u ↦ by
        refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
        filter_upwards [Lp.coeFn_smul c ((bessel_spec hBessel (Lp.memLp u)).1.toLp _),
          MemLp.coeFn_toLp (bessel_spec hBessel (Lp.memLp u)).1] with γ hsmul hu
        simp only [hsmul, Pi.smul_apply, smul_eq_mul, hu, fourierTransform_smul_ae,
          RingHom.id_apply] }
    (B ^ (1 / q))
    (fun u ↦ by
      have hu_eq : (Lp.memLp u).toLp (⇑u) = u := Lp.toLp_coeFn u (Lp.memLp u)
      change ‖(bessel_spec hBessel (Lp.memLp u)).1.toLp (fourierTransform μ (⇑u))‖ ≤
        B ^ (1 / q) * ‖u‖
      simpa only [hu_eq] using
        norm_toLp_le_of_bessel hBessel (Lp.memLp u) (bessel_spec hBessel (Lp.memLp u)).1)

theorem analysisOp_coeFn {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))} {p q B : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hBessel : IsPQBesselMeasureWith p q B μ ν) (u : Lp ℂ (ENNReal.ofReal p) μ) :
    ⇑(analysisOp hBessel u) =ᵐ[ν] fourierTransform μ (⇑u) :=
  MemLp.coeFn_toLp (bessel_spec hBessel (Lp.memLp u)).1

theorem analysisOp_apply_toLp {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))} {p q B : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hBessel : IsPQBesselMeasureWith p q B μ ν) {f : G → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    ⇑(analysisOp hBessel (hf.toLp f)) =ᵐ[ν] fourierTransform μ f := by
  filter_upwards [analysisOp_coeFn hBessel (hf.toLp f)] with γ hγ
  rw [hγ, fourierTransform_congr_ae hf.coeFn_toLp γ]

theorem analysisOp_toLp_eq {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))} {p q B : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hBessel : IsPQBesselMeasureWith p q B μ ν) {f : G → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) μ)
    (hhat : MemLp (fourierTransform μ f) (ENNReal.ofReal q) ν) :
    analysisOp hBessel (hf.toLp f) = hhat.toLp (fourierTransform μ f) :=
  Lp.ext <| (analysisOp_apply_toLp hBessel hf).trans hhat.coeFn_toLp.symm

theorem norm_analysisOp_le {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))} {p q B : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hBessel : IsPQBesselMeasureWith p q B μ ν) :
    ‖analysisOp hBessel‖ ≤ B ^ (1 / q) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg (bessel_hB hBessel).le _) _

private def synthesisLinearMap {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))} [SigmaFinite ν] {p p' q q' B : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p')] [Fact (1 ≤ ENNReal.ofReal q')]
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    (hBessel : IsPQBesselMeasureWith p q B μ ν) :
    Lp ℂ (ENNReal.ofReal q') ν →ₗ[ℂ] Lp ℂ (ENNReal.ofReal p') μ :=
  let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal (bessel_hp hBessel)
  let _ : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal (bessel_hq hBessel)
  let _ : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal p') := ennreal_holderConjugate hp
  let _ : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal q') := ennreal_holderConjugate hq
  let hp1 := one_lt_ofReal_of_one_lt (bessel_hp hBessel)
  let hq1 := one_lt_ofReal_of_one_lt (bessel_hq hBessel)
  let eμ := Lp.dualEquiv ℂ μ (ENNReal.ofReal p') (ENNReal.ofReal p) hp1 ENNReal.ofReal_ne_top
  let eν := Lp.dualEquiv ℂ ν (ENNReal.ofReal q') (ENNReal.ofReal q) hq1 ENNReal.ofReal_ne_top
  { toFun := fun ψ ↦ star (eμ.symm ((eν (star ψ)).comp (analysisOp hBessel)))
    map_add' := fun ψ₁ ψ₂ ↦ by
      rw [lp_star_add, map_add, ContinuousLinearMap.add_comp, map_add, lp_star_add]
    map_smul' := fun c ψ ↦ by
      have hc : (eν (star (c • ψ))).comp (analysisOp hBessel) =
          star c • (eν (star ψ)).comp (analysisOp hBessel) := by
        ext u; rw [lp_star_smul, map_smul, ContinuousLinearMap.comp_apply, smul_apply, smul_apply,
          ContinuousLinearMap.comp_apply]
      rw [hc, map_smul, lp_star_smul, star_star, RingHom.id_apply] }

private lemma synthesisLinearMap_norm_le {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))} [SigmaFinite ν] {p p' q q' B : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p')] [Fact (1 ≤ ENNReal.ofReal q')]
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    (hBessel : IsPQBesselMeasureWith p q B μ ν) (ψ : Lp ℂ (ENNReal.ofReal q') ν) :
    ‖synthesisLinearMap hp hq hBessel ψ‖ ≤ B ^ (1 / q) * ‖ψ‖ := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal (bessel_hp hBessel)
  let _ : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal (bessel_hq hBessel)
  let _ : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal p') := ennreal_holderConjugate hp
  let _ : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal q') := ennreal_holderConjugate hq
  let hp1 := one_lt_ofReal_of_one_lt (bessel_hp hBessel)
  let hq1 := one_lt_ofReal_of_one_lt (bessel_hq hBessel)
  let eμ := Lp.dualEquiv ℂ μ (ENNReal.ofReal p') (ENNReal.ofReal p) hp1 ENNReal.ofReal_ne_top
  let eν := Lp.dualEquiv ℂ ν (ENNReal.ofReal q') (ENNReal.ofReal q) hq1 ENNReal.ofReal_ne_top
  change ‖star (eμ.symm ((eν (star ψ)).comp (analysisOp hBessel)))‖ ≤ _
  rw [norm_lp_star, eμ.symm.norm_map]
  calc ‖(eν (star ψ)).comp (analysisOp hBessel)‖
      ≤ ‖eν (star ψ)‖ * ‖analysisOp hBessel‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖ψ‖ * ‖analysisOp hBessel‖ := by rw [eν.norm_map, norm_lp_star]
    _ ≤ ‖ψ‖ * B ^ (1 / q) := mul_le_mul_of_nonneg_left (norm_analysisOp_le hBessel) (norm_nonneg _)
    _ = B ^ (1 / q) * ‖ψ‖ := mul_comm _ _

/-- **Definition 4.3 (`def4.3`)**: the synthesis operator
`T_{μ,ν} : L^{q'}(ν) →L[ℂ] L^{p'}(μ)` defined via `Lp` duality as the adjoint transpose of
`analysisOp` whenever `μ` is finite, `ν` is `σ`-finite, and `ν` is `(p, q)`-Bessel for `μ`. -/
def synthesisOp {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))} [SigmaFinite ν] {p p' q q' B : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p')] [Fact (1 ≤ ENNReal.ofReal q')]
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    (hBessel : IsPQBesselMeasureWith p q B μ ν) :
    Lp ℂ (ENNReal.ofReal q') ν →L[ℂ] Lp ℂ (ENNReal.ofReal p') μ :=
  (synthesisLinearMap hp hq hBessel).mkContinuous (B ^ (1 / q))
    (synthesisLinearMap_norm_le hp hq hBessel)

theorem norm_synthesisOp_le {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))} [SigmaFinite ν] {p p' q q' B : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p')] [Fact (1 ≤ ENNReal.ofReal q')]
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    (hBessel : IsPQBesselMeasureWith p q B μ ν) :
    ‖synthesisOp hp hq hBessel‖ ≤ B ^ (1 / q) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg (bessel_hB hBessel).le _) _

/-- **Corollary 4.0001 (`cor4.0001`)**: sesquilinear duality identity between `analysisOp` and
`synthesisOp`. -/
theorem cor4_0001 {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))} [SigmaFinite ν] {p p' q q' B : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    [Fact (1 ≤ ENNReal.ofReal p')] [Fact (1 ≤ ENNReal.ofReal q')]
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    (hBessel : IsPQBesselMeasureWith p q B μ ν)
    (u : Lp ℂ (ENNReal.ofReal p) μ) (ψ : Lp ℂ (ENNReal.ofReal q') ν) :
    ∫ γ, (analysisOp hBessel u) γ * star (ψ γ) ∂ν =
      ∫ x, u x * star ((synthesisOp hp hq hBessel ψ) x) ∂μ := by
  let _ : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal p') := ennreal_holderConjugate hp
  let _ : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal q') := ennreal_holderConjugate hq
  let hp1 := one_lt_ofReal_of_one_lt (bessel_hp hBessel)
  let hq1 := one_lt_ofReal_of_one_lt (bessel_hq hBessel)
  let eμ := Lp.dualEquiv ℂ μ (ENNReal.ofReal p') (ENNReal.ofReal p) hp1 ENNReal.ofReal_ne_top
  let eν := Lp.dualEquiv ℂ ν (ENNReal.ofReal q') (ENNReal.ofReal q) hq1 ENNReal.ofReal_ne_top
  let w : Lp ℂ (ENNReal.ofReal p') μ := eμ.symm ((eν (star ψ)).comp (analysisOp hBessel))
  have hsyn : synthesisOp hp hq hBessel ψ = star w := rfl
  have hrhs : ∫ x, u x * star ((synthesisOp hp hq hBessel ψ) x) ∂μ = ∫ x, w x * u x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hsyn ▸ Lp.coeFn_star w] with x hx
    rw [hx, Pi.star_apply, star_star, mul_comm]
  have hlhs : ∫ γ, (analysisOp hBessel u) γ * star (ψ γ) ∂ν =
      ∫ γ, (star ψ) γ * (analysisOp hBessel u) γ ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_star ψ] with γ hγ; rw [hγ, Pi.star_apply, mul_comm]
  rw [hlhs, hrhs, ← Lp.dualEquiv_apply hq1 ENNReal.ofReal_ne_top (star ψ) (analysisOp hBessel u)]
  exact (Lp.integral_dualEquiv_symm_mul hp1 ENNReal.ofReal_ne_top
    ((eν (star ψ)).comp (analysisOp hBessel)) u).symm

/-- Counterexample refuting Proposition 4.001 (`pro4.001`) when `ν` is not finite: on `AddCircle 1`
with Haar measure `μ` and dual counting measure `ν`, `φ(e_n) = (|n| + 1)⁻¹` lies in `L^2(ν)`, yet
`inverseFourierTransform ν φ = 0` everywhere while `synthesisOp` sends `φ` to a nonzero element of
`L^2(μ)`. -/
theorem pro4_001_counterexample :
    let _ : MeasurableSpace (PontryaginDual (Multiplicative (AddCircle (1 : ℝ)))) := borel _
    ∃ (ν : Measure (PontryaginDual (Multiplicative (AddCircle (1 : ℝ)))))
      (_ : SigmaFinite ν)
      (hFrame : IsFrameMeasureWith 1 1 (AddCircle.haarAddCircle (T := (1 : ℝ))) ν)
      (φ : PontryaginDual (Multiplicative (AddCircle (1 : ℝ))) → ℂ)
      (hφ : MemLp φ (ENNReal.ofReal 2) ν),
      (∀ x : AddCircle (1 : ℝ), ¬ Integrable (fun γ ↦ φ γ * charPairing x γ) ν) ∧
      (∀ x : AddCircle (1 : ℝ), inverseFourierTransform ν φ x = 0) ∧
      ∀ (h1 : Fact (1 ≤ ENNReal.ofReal 2)), let _ := h1
        synthesisOp Real.HolderConjugate.two_two Real.HolderConjugate.two_two
          (isFrameMeasureWith_iff.1 hFrame).toBessel (hφ.toLp φ) ≠ 0 := by
  let _ : MeasurableSpace (PontryaginDual (Multiplicative (AddCircle (1 : ℝ)))) := borel _
  have _ : BorelSpace (PontryaginDual (Multiplicative (AddCircle (1 : ℝ)))) := ⟨rfl⟩
  let _ : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let μ : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle
  let ν : Measure (PontryaginDual (Multiplicative (AddCircle (1 : ℝ)))) := Measure.count
  let e : ℤ ≃ PontryaginDual (Multiplicative (AddCircle (1 : ℝ))) :=
    Multiplicative.ofAdd.trans (TauCeti.fourierPontryaginDualEquiv (T := (1 : ℝ))).toEquiv
  have _ : Countable (PontryaginDual (Multiplicative (AddCircle (1 : ℝ)))) :=
    Function.Injective.countable e.symm.injective
  have hchar : ∀ (x : AddCircle (1 : ℝ)) (n : ℤ), charPairing x (e n) = fourier n x := fun x n ↦ by
    simp [e, TauCeti.fourierPontryaginDualEquiv_apply, TauCeti.coe_fourierPontryaginDual]
  have haesm : ∀ f : AddCircle (1 : ℝ) → ℂ, MemLp f (ENNReal.ofReal 2) μ →
      AEStronglyMeasurable (fourierTransform μ f) ν := fun f _ ↦
    (measurable_of_countable (fourierTransform μ f)).aestronglyMeasurable
  have hFrame : IsFrameMeasureWith 1 1 μ ν := by
    rw [isFrameMeasureWith_iff,
      isPQFrameMeasureWith_iff_lintegral one_lt_two one_lt_two zero_lt_one le_rfl haesm]
    intro f hf
    have hf2 : MemLp f 2 μ := (by norm_num : ENNReal.ofReal 2 = 2) ▸ hf
    let u : Lp ℂ 2 μ := hf2.toLp f
    have hcoeff : ∀ n : ℤ, fourierTransform μ f (e n) = fourierCoeff (⇑u) n := fun n ↦ by
      rw [fourierTransform_congr_ae hf2.coeFn_toLp.symm (e n), fourierTransform_def, fourierCoeff]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; rw [hchar x n, fourier_neg, smul_eq_mul, mul_comm, RCLike.star_def]
    have hlhs : ∫⁻ γ, ‖fourierTransform μ f γ‖ₑ ^ (2 : ℝ) ∂ν =
        ENNReal.ofReal (∑' n : ℤ, ‖fourierCoeff (⇑u) n‖ ^ 2) := by
      rw [lintegral_count, ← e.tsum_eq]; simp_rw [hcoeff, enorm_rpow_two]
      exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
        (hasSum_sq_fourierCoeff (T := (1 : ℝ)) u).summable).symm
    have hrhs : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((2 : ℝ) / 2) =
        ENNReal.ofReal (∑' n : ℤ, ‖fourierCoeff (⇑u) n‖ ^ 2) := by
      rw [div_self two_ne_zero, ENNReal.rpow_one, tsum_sq_fourierCoeff (T := (1 : ℝ)) u]
      have hint_sq : Integrable (fun x ↦ ‖u x‖ ^ 2) μ := by
        simpa [RCLike.inner_apply, mul_comm, Complex.conj_mul', ← Complex.ofReal_pow] using
          (L2.integrable_inner (𝕜 := ℂ) u u).re
      have hlint : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) ∂μ :=
        lintegral_congr_ae <| hf2.coeFn_toLp.mono fun x hx ↦ by
          dsimp only; rw [← hx, enorm_rpow_two]
      rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hint_sq (.of_forall fun _ ↦ sq_nonneg _)]
    rw [hlhs, hrhs, ENNReal.ofReal_one, one_mul]; exact ⟨le_rfl, le_rfl⟩
  let φ : PontryaginDual (Multiplicative (AddCircle (1 : ℝ))) → ℂ :=
    fun γ ↦ ((((Int.natAbs (e.symm γ) : ℝ) + 1)⁻¹ : ℝ) : ℂ)
  have hφ_norm : ∀ γ, ‖φ γ‖ = ((Int.natAbs (e.symm γ) : ℝ) + 1)⁻¹ := fun γ ↦ by
    dsimp [φ]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hφ_mem : MemLp φ (ENNReal.ofReal 2) ν := by
    rw [memLp_iff, ← ENNReal.rpow_lt_top_iff_of_pos zero_lt_two,
      eLpNorm_ofReal_rpow_eq_lintegral one_lt_two (measurable_of_countable φ).aestronglyMeasurable,
      lintegral_count, ← e.tsum_eq]
    have hsum_nat : Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ ^ (2 : ℝ)) := by
      refine ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 one_lt_two)).congr
        fun k ↦ ?_
      rw [Nat.cast_add, Nat.cast_one, Real.rpow_two, Real.rpow_two, inv_pow]
    have hsum_int : Summable (fun n : ℤ ↦ ((Int.natAbs n : ℝ) + 1)⁻¹ ^ (2 : ℝ)) :=
      summable_int_iff_summable_nat_and_neg.2 ⟨hsum_nat, hsum_nat.congr fun n ↦ by simp⟩
    have hterm : ∀ n : ℤ, ‖φ (e n)‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (((Int.natAbs n : ℝ) + 1)⁻¹ ^ (2 : ℝ)) := fun n ↦ by
      rw [enorm_rpow_two, hφ_norm (e n), Equiv.symm_apply_apply, Real.rpow_two]
    simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_int]
    exact ENNReal.ofReal_lt_top
  have hnot_int : ∀ x : AddCircle (1 : ℝ), ¬ Integrable (fun γ ↦ φ γ * charPairing x γ) ν := by
    intro x hx; rw [integrable_count_iff] at hx
    have hx_norm : Summable (fun γ ↦ ((Int.natAbs (e.symm γ) : ℝ) + 1)⁻¹) :=
      hx.congr fun γ ↦ by rw [norm_mul, norm_charPairing, mul_one, hφ_norm]
    have hx_nat : Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) :=
      (hx_norm.comp_injective fun a b hab ↦ Int.ofNat.inj (e.injective hab)).congr
        fun k ↦ by simp
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff 1).1 (hx_nat.congr fun k ↦ by push_cast; rw [one_div]))
  dsimp only
  refine ⟨ν, inferInstance, hFrame, φ, hφ_mem, hnot_int,
    fun x ↦ by rw [inverseFourierTransform_def, integral_undef (hnot_int x)], ?_⟩
  intro h1 hsyn_zero
  have _ : Fact (1 ≤ ENNReal.ofReal 2) := h1
  have hu_mem : MemLp (fun _ : AddCircle (1 : ℝ) ↦ (1 : ℂ)) (ENNReal.ofReal 2) μ :=
    memLp_const (1 : ℂ)
  let u : Lp ℂ (ENNReal.ofReal 2) μ := hu_mem.toLp (fun _ ↦ (1 : ℂ))
  have hpair := cor4_0001 Real.HolderConjugate.two_two Real.HolderConjugate.two_two
    (isFrameMeasureWith_iff.1 hFrame).toBessel u (hφ_mem.toLp φ)
  rw [hsyn_zero] at hpair
  have hrhs_zero : ∫ x, u x * star (((0 : Lp ℂ (ENNReal.ofReal 2) μ)) x) ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℂ (ENNReal.ofReal 2) μ] with x hx
    simp only [hx, Pi.zero_apply, star_zero, mul_zero]
  have hU_ae := analysisOp_apply_toLp (isFrameMeasureWith_iff.1 hFrame).toBessel hu_mem
  have hφ_ae := hφ_mem.coeFn_toLp
  have hU_pt : ∀ γ, (analysisOp (isFrameMeasureWith_iff.1 hFrame).toBessel u) γ =
      fourierTransform μ (fun _ ↦ (1 : ℂ)) γ := fun γ ↦ by
    by_contra hne
    have h0 : ν {γ} = 0 := measure_mono_null (Set.singleton_subset_iff.2 hne) (ae_iff.1 hU_ae)
    simp [ν] at h0
  have hφ_pt : ∀ γ, (hφ_mem.toLp φ) γ = φ γ := fun γ ↦ by
    by_contra hne
    have h0 : ν {γ} = 0 := measure_mono_null (Set.singleton_subset_iff.2 hne) (ae_iff.1 hφ_ae)
    simp [ν] at h0
  have hU_one : ∀ n : ℤ, (analysisOp (isFrameMeasureWith_iff.1 hFrame).toBessel u) (e n) =
      if n = 0 then (1 : ℂ) else 0 := fun n ↦ by
    rw [hU_pt (e n), fourierTransform_def]
    have hfc : fourierCoeff (fun _ : AddCircle (1 : ℝ) ↦ (1 : ℂ)) n =
        if n = 0 then (1 : ℂ) else 0 := by
      rw [fourierCoeff_const]; split_ifs with hn <;> simp [hn]
    rw [← hfc, fourierCoeff]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [hchar x n, fourier_neg, smul_eq_mul, mul_comm, RCLike.star_def]
  classical
  have heq : (fun γ ↦ (analysisOp (isFrameMeasureWith_iff.1 hFrame).toBessel u) γ *
        star ((hφ_mem.toLp φ) γ)) = fun γ ↦ if γ = e 0 then (1 : ℂ) else 0 := by
    ext γ; obtain ⟨n, rfl⟩ := e.surjective γ; rw [hU_one n, hφ_pt (e n)]
    by_cases hn : n = 0 <;> by_cases heq0 : e n = e 0
    · simp [hn, φ]
    · exact absurd (congrArg e hn) heq0
    · exact absurd (e.injective heq0) hn
    · simp [hn, heq0]
  have hint_single : Integrable (fun γ ↦ if γ = e 0 then (1 : ℂ) else 0) ν := by
    rw [integrable_count_iff]
    exact summable_of_ne_finset_zero (s := {e 0}) fun γ hγ ↦ by
      rw [ite_eq_right (Finset.mem_singleton.not.1 hγ), norm_zero]
  have hlhs_one : ∫ γ, (analysisOp (isFrameMeasureWith_iff.1 hFrame).toBessel u) γ *
        star ((hφ_mem.toLp φ) γ) ∂ν = 1 := by
    rw [heq, integral_countable hint_single]
    have hreal : ∀ γ, ν.real {γ} = 1 := fun γ ↦ by simp [ν, Measure.real_def]
    simp_rw [hreal, one_smul]; exact tsum_ite_eq (e 0) (fun _ ↦ (1 : ℂ))
  rw [hrhs_zero, hlhs_one] at hpair; exact one_ne_zero hpair

/-- **Repaired Proposition 4.001 (`pro4.001`)**: when `ν` is `σ`-finite and `(p, q)`-Bessel for
the finite Borel measure `μ`, for every `φ ∈ L^1(ν) ∩ L^{q'}(ν)`, the synthesis operator applied
to `φ` agrees `μ`-a.e. with the inverse Fourier transform `inverseFourierTransform ν φ`. -/
theorem pro4_001_repaired [LocallyCompactSpace G]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    [SecondCountableTopologyEither G (PontryaginDual (Multiplicative G))]
    {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))} [SigmaFinite ν]
    {p p' q q' B : ℝ} [Fact (1 ≤ ENNReal.ofReal p')] [Fact (1 ≤ ENNReal.ofReal q')]
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    (hBessel : IsPQBesselMeasureWith p q B μ ν)
    {φ : PontryaginDual (Multiplicative G) → ℂ} (hφ_int : Integrable φ ν)
    (hφ_mem : MemLp φ (ENNReal.ofReal q') ν) :
    ⇑(synthesisOp hp hq hBessel (hφ_mem.toLp φ)) =ᵐ[μ] inverseFourierTransform ν φ := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal (bessel_hp hBessel)
  let _ : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal (bessel_hq hBessel)
  have _ : LocallyCompactSpace (Multiplicative G) :=
    (Homeomorph.locallyCompactSpace_iff (multiplicativeHomeomorph G)).2 ‹_›
  have hchar_cont : Continuous (fun z : G × PontryaginDual (Multiplicative G) ↦
      charPairing z.1 z.2) := by
    have h_eval : Continuous (fun p : (Multiplicative G →ₜ* Circle) × Multiplicative G ↦ p.1 p.2) :=
      continuous_eval
    have h_pair : Continuous (fun z : G × PontryaginDual (Multiplicative G) ↦
        ((z.2 : Multiplicative G →ₜ* Circle), Multiplicative.ofAdd z.1)) := by
      have heq : (fun z : G × PontryaginDual (Multiplicative G) ↦
          ((z.2 : Multiplicative G →ₜ* Circle), Multiplicative.ofAdd z.1)) =
          fun z ↦ (z.2, (multiplicativeHomeomorph G).symm z.1) := by ext z <;> simp
      rw [heq]
      exact continuous_snd.prodMk ((multiplicativeHomeomorph G).symm.continuous.comp continuous_fst)
    have hchar_eq : (fun z : G × PontryaginDual (Multiplicative G) ↦ charPairing z.1 z.2) =
        fun z ↦ ((z.2 : Multiplicative G →ₜ* Circle) (Multiplicative.ofAdd z.1) : ℂ) :=
      funext fun z ↦ charPairing_def z.1 z.2
    rw [hchar_eq]; exact continuous_subtype_val.comp (h_eval.comp h_pair)
  have hF_aesm : AEStronglyMeasurable
      (fun z : G × PontryaginDual (Multiplicative G) ↦ φ z.2 * charPairing z.1 z.2)
      (μ.prod ν) :=
    (hφ_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      hchar_cont.aestronglyMeasurable
  have hinv_eq : inverseFourierTransform ν φ = fun x ↦ ∫ γ, φ γ * charPairing x γ ∂ν :=
    funext fun x ↦ inverseFourierTransform_def ν φ x
  have hinv_aesm : AEStronglyMeasurable (inverseFourierTransform ν φ) μ := by
    rw [hinv_eq]; exact hF_aesm.integral_prod_right'
  have hinv_int : Integrable (inverseFourierTransform ν φ) μ :=
    (integrable_const (∫ γ, ‖φ γ‖ ∂ν)).mono' hinv_aesm
      (ae_of_all _ fun x ↦ norm_inverseFourierTransform_le ν φ x)
  let Tφ : Lp ℂ (ENNReal.ofReal p') μ := synthesisOp hp hq hBessel (hφ_mem.toLp φ)
  have hT_int : Integrable (⇑Tφ) μ := integrable_of_memLp_of_one_lt hp.symm.lt (Lp.memLp Tφ)
  have hzero : (fun x ↦ Tφ x - inverseFourierTransform ν φ x) =ᵐ[μ] 0 := by
    refine (hT_int.sub hinv_int).ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ ?_
    let ind : G → ℂ := s.indicator (fun _ ↦ (1 : ℂ))
    have hind_meas : Measurable ind := measurable_const.indicator hs
    have hind_le : ∀ x, ‖ind x‖ ≤ 1 := fun x ↦ by dsimp [ind]; by_cases hx : x ∈ s <;> simp [hx]
    have hind_mem : MemLp ind (ENNReal.ofReal p) μ :=
      MemLp.of_bound hind_meas.aestronglyMeasurable 1 (ae_of_all _ hind_le)
    let u : Lp ℂ (ENNReal.ofReal p) μ := hind_mem.toLp ind
    have hpair := cor4_0001 hp hq hBessel u (hφ_mem.toLp φ)
    have hrhs : ∫ x, u x * star (Tφ x) ∂μ = star (∫ x in s, Tφ x ∂μ) := by
      have heq : (fun x ↦ u x * star (Tφ x)) =ᵐ[μ] s.indicator (fun x ↦ star (Tφ x)) := by
        filter_upwards [hind_mem.coeFn_toLp] with x hx
        rw [hx]; dsimp [ind]; by_cases hxs : x ∈ s <;> simp [hxs]
      rw [integral_congr_ae heq, integral_indicator hs]
      simp_rw [RCLike.star_def]; exact _root_.integral_conj
    have hprod_int : Integrable (fun z : G × PontryaginDual (Multiplicative G) ↦
        ind z.1 * star (φ z.2 * charPairing z.1 z.2)) (μ.prod ν) := by
      refine ((integrable_const (1 : ℝ)).mul_prod hφ_int.norm).mono'
        (((hind_meas.comp measurable_fst).aestronglyMeasurable).mul hF_aesm.star)
        (.of_forall fun z ↦ ?_)
      rw [norm_mul, norm_star, norm_mul, norm_charPairing, mul_one, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hind_le z.1)
    have hlhs : ∫ γ, (analysisOp hBessel u) γ * star ((hφ_mem.toLp φ) γ) ∂ν =
        star (∫ x in s, inverseFourierTransform ν φ x ∂μ) := by
      have heq1 : (fun γ ↦ (analysisOp hBessel u) γ * star ((hφ_mem.toLp φ) γ)) =ᵐ[ν]
          (fun γ ↦ ∫ x, ind x * star (φ γ * charPairing x γ) ∂μ) := by
        filter_upwards [analysisOp_apply_toLp hBessel hind_mem, hφ_mem.coeFn_toLp] with γ h1 h2
        rw [h1, h2, fourierTransform_def, ← integral_mul_const]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only; rw [star_mul']; ring
      rw [integral_congr_ae heq1, (integral_integral_swap hprod_int).symm]
      have heq3 : (fun x ↦ ∫ γ, ind x * star (φ γ * charPairing x γ) ∂ν) =
          s.indicator (fun x ↦ star (inverseFourierTransform ν φ x)) := by
        ext x; rw [integral_const_mul]
        have hconj : ∫ γ, star (φ γ * charPairing x γ) ∂ν =
            star (inverseFourierTransform ν φ x) := by
          rw [inverseFourierTransform_def]; simp_rw [RCLike.star_def]; exact _root_.integral_conj
        rw [hconj]; dsimp [ind]; by_cases hxs : x ∈ s <;> simp [hxs]
      rw [heq3, integral_indicator hs]; simp_rw [RCLike.star_def]; exact _root_.integral_conj
    have hset_eq : ∫ x in s, Tφ x ∂μ = ∫ x in s, inverseFourierTransform ν φ x ∂μ :=
      (star_injective (hlhs.symm.trans (hpair.trans hrhs))).symm
    change ∫ x in s, Tφ x - inverseFourierTransform ν φ x ∂μ = 0
    rw [integral_sub hT_int.integrableOn hinv_int.integrableOn, hset_eq, sub_self]
  exact hzero.mono fun x hx ↦ sub_eq_zero.mp hx

/-- When `ν` is finite, every `φ ∈ L^{q'}(ν)` is automatically in `L^1(ν)`, so `synthesisOp`
agrees `μ`-a.e. with `inverseFourierTransform ν φ` on all of `L^{q'}(ν)`. -/
theorem pro4_001_repaired_of_isFiniteMeasure [LocallyCompactSpace G]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    [SecondCountableTopologyEither G (PontryaginDual (Multiplicative G))]
    {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))} [IsFiniteMeasure ν]
    {p p' q q' B : ℝ} [Fact (1 ≤ ENNReal.ofReal p')] [Fact (1 ≤ ENNReal.ofReal q')]
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    (hBessel : IsPQBesselMeasureWith p q B μ ν)
    {φ : PontryaginDual (Multiplicative G) → ℂ} (hφ_mem : MemLp φ (ENNReal.ofReal q') ν) :
    ⇑(synthesisOp hp hq hBessel (hφ_mem.toLp φ)) =ᵐ[μ] inverseFourierTransform ν φ :=
  pro4_001_repaired hp hq hBessel (integrable_of_memLp_of_one_lt hq.symm.lt hφ_mem) hφ_mem

end AnalysisAndSynthesis

/-! ### Corollaries 4.4 and 4.5: `L^2` adjoint identity and frame operator invertibility -/

section HilbertCorollaries

private lemma memLp_cast {α : Type*} [MeasurableSpace α] {m : Measure α} {r s : ℝ≥0∞}
    (hrs : r = s) {f : α → ℂ} (hf : MemLp f r m) : MemLp f s m := hrs ▸ hf

/-- Linear isometric equivalence between `Lp ℂ r m` and `Lp ℂ s m` for equal exponents `r = s`. -/
def lpEquivOfEq {α : Type*} [MeasurableSpace α] (m : Measure α) {r s : ℝ≥0∞} (hrs : r = s)
    [Fact (1 ≤ r)] [Fact (1 ≤ s)] :
    Lp ℂ r m ≃ₗᵢ[ℂ] Lp ℂ s m where
  toFun u := (memLp_cast hrs (Lp.memLp u)).toLp u
  invFun v := (memLp_cast hrs.symm (Lp.memLp v)).toLp v
  left_inv u := Lp.ext <| (MemLp.coeFn_toLp _).trans (MemLp.coeFn_toLp _)
  right_inv v := Lp.ext <| (MemLp.coeFn_toLp _).trans (MemLp.coeFn_toLp _)
  map_add' u₁ u₂ := by
    refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
    filter_upwards [Lp.coeFn_add u₁ u₂,
      (Lp.coeFn_add ((memLp_cast hrs (Lp.memLp u₁)).toLp u₁)
        ((memLp_cast hrs (Lp.memLp u₂)).toLp u₂)).symm,
      MemLp.coeFn_toLp (memLp_cast hrs (Lp.memLp u₁)),
      MemLp.coeFn_toLp (memLp_cast hrs (Lp.memLp u₂))] with x hx hadd h1 h2
    rw [hx, Pi.add_apply, ← h1, ← h2]; exact hadd
  map_smul' c u := by
    refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
    filter_upwards [Lp.coeFn_smul c u,
      (Lp.coeFn_smul c ((memLp_cast hrs (Lp.memLp u)).toLp u)).symm,
      MemLp.coeFn_toLp (memLp_cast hrs (Lp.memLp u))] with x hx hsmul h1
    rw [hx, RingHom.id_apply, Pi.smul_apply, ← h1]; exact hsmul
  norm_map' u := by
    rw [Lp.norm_def, Lp.norm_def]
    change (eLpNorm ⇑((memLp_cast hrs (Lp.memLp u)).toLp u) s m).toReal = _
    rw [eLpNorm_congr_ae (MemLp.coeFn_toLp _), ← hrs]

theorem lpEquivOfEq_coeFn {α : Type*} [MeasurableSpace α] (m : Measure α) {r s : ℝ≥0∞}
    (hrs : r = s) [Fact (1 ≤ r)] [Fact (1 ≤ s)] (u : Lp ℂ r m) :
    ⇑(lpEquivOfEq m hrs u) =ᵐ[m] ⇑u := by
  change ⇑((memLp_cast hrs (Lp.memLp u)).toLp u) =ᵐ[m] ⇑u; exact MemLp.coeFn_toLp _

theorem lpEquivOfEq_symm_coeFn {α : Type*} [MeasurableSpace α] (m : Measure α) {r s : ℝ≥0∞}
    (hrs : r = s) [Fact (1 ≤ r)] [Fact (1 ≤ s)] (v : Lp ℂ s m) :
    ⇑((lpEquivOfEq m hrs).symm v) =ᵐ[m] ⇑v := by
  change ⇑((memLp_cast hrs.symm (Lp.memLp v)).toLp v) =ᵐ[m] ⇑v; exact MemLp.coeFn_toLp _

private lemma ofReal_two_eq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [MeasurableSpace (PontryaginDual (Multiplicative G))]

/-- Hilbert-space (`p = q = 2`) analysis operator `U_{μ,ν} : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν`. -/
def analysisOpL2 {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))} {B : ℝ}
    (hBessel : IsPQBesselMeasureWith 2 2 B μ ν) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν :=
  have _ : Fact (1 ≤ ENNReal.ofReal 2) := fact_one_le_ofReal one_lt_two
  (lpEquivOfEq ν ofReal_two_eq).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((analysisOp hBessel).comp
      (lpEquivOfEq μ ofReal_two_eq).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem analysisOpL2_coeFn {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))} {B : ℝ}
    (hBessel : IsPQBesselMeasureWith 2 2 B μ ν) (u : Lp ℂ 2 μ) :
    ⇑(analysisOpL2 hBessel u) =ᵐ[ν] fourierTransform μ (⇑u) := by
  have _ : Fact (1 ≤ ENNReal.ofReal 2) := fact_one_le_ofReal one_lt_two
  filter_upwards [lpEquivOfEq_coeFn ν ofReal_two_eq _,
    analysisOp_coeFn hBessel ((lpEquivOfEq μ ofReal_two_eq).symm u)] with γ h1 h2
  change ⇑(lpEquivOfEq ν ofReal_two_eq
    (analysisOp hBessel ((lpEquivOfEq μ ofReal_two_eq).symm u))) γ = fourierTransform μ (⇑u) γ
  rw [h1, h2, fourierTransform_congr_ae (lpEquivOfEq_symm_coeFn μ ofReal_two_eq u) γ]

theorem norm_analysisOpL2_le {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))} {B : ℝ}
    (hBessel : IsPQBesselMeasureWith 2 2 B μ ν) :
    ‖analysisOpL2 hBessel‖ ≤ Real.sqrt B := by
  have _ : Fact (1 ≤ ENNReal.ofReal 2) := fact_one_le_ofReal one_lt_two
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg B) fun u ↦ ?_
  change ‖lpEquivOfEq ν ofReal_two_eq
    (analysisOp hBessel ((lpEquivOfEq μ ofReal_two_eq).symm u))‖ ≤ Real.sqrt B * ‖u‖
  rw [(lpEquivOfEq ν ofReal_two_eq).norm_map]
  calc ‖analysisOp hBessel ((lpEquivOfEq μ ofReal_two_eq).symm u)‖
      ≤ ‖analysisOp hBessel‖ * ‖(lpEquivOfEq μ ofReal_two_eq).symm u‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖analysisOp hBessel‖ * ‖u‖ := by rw [(lpEquivOfEq μ ofReal_two_eq).symm.norm_map]
    _ ≤ B ^ (1 / (2 : ℝ)) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (norm_analysisOp_le hBessel) (norm_nonneg u)
    _ = Real.sqrt B * ‖u‖ := by rw [← Real.sqrt_eq_rpow]

/-- Hilbert-space (`p = q = 2`) synthesis operator `T_{μ,ν} : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ`. -/
def synthesisOpL2 {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))} [SigmaFinite ν] {B : ℝ}
    (hBessel : IsPQBesselMeasureWith 2 2 B μ ν) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ :=
  have _ : Fact (1 ≤ ENNReal.ofReal 2) := fact_one_le_ofReal one_lt_two
  (lpEquivOfEq μ ofReal_two_eq).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((synthesisOp Real.HolderConjugate.two_two Real.HolderConjugate.two_two hBessel).comp
      (lpEquivOfEq ν ofReal_two_eq).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem norm_synthesisOpL2_le {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))} [SigmaFinite ν] {B : ℝ}
    (hBessel : IsPQBesselMeasureWith 2 2 B μ ν) :
    ‖synthesisOpL2 hBessel‖ ≤ Real.sqrt B := by
  have _ : Fact (1 ≤ ENNReal.ofReal 2) := fact_one_le_ofReal one_lt_two
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg B) fun ψ ↦ ?_
  change ‖lpEquivOfEq μ ofReal_two_eq
      (synthesisOp Real.HolderConjugate.two_two Real.HolderConjugate.two_two hBessel
        ((lpEquivOfEq ν ofReal_two_eq).symm ψ))‖ ≤ Real.sqrt B * ‖ψ‖
  rw [(lpEquivOfEq μ ofReal_two_eq).norm_map]
  calc ‖synthesisOp Real.HolderConjugate.two_two Real.HolderConjugate.two_two hBessel
        ((lpEquivOfEq ν ofReal_two_eq).symm ψ)‖
      ≤ ‖synthesisOp Real.HolderConjugate.two_two Real.HolderConjugate.two_two hBessel‖ *
          ‖(lpEquivOfEq ν ofReal_two_eq).symm ψ‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖synthesisOp Real.HolderConjugate.two_two Real.HolderConjugate.two_two hBessel‖ * ‖ψ‖ := by
        rw [(lpEquivOfEq ν ofReal_two_eq).symm.norm_map]
    _ ≤ B ^ (1 / (2 : ℝ)) * ‖ψ‖ :=
        mul_le_mul_of_nonneg_right
          (norm_synthesisOp_le Real.HolderConjugate.two_two Real.HolderConjugate.two_two hBessel)
          (norm_nonneg ψ)
    _ = Real.sqrt B * ‖ψ‖ := by rw [← Real.sqrt_eq_rpow]

/-- **Corollary 4.4 (`cor4.4`, general `(p, q)` transpose form)**: for conjugate exponents
`(p, p')` and `(q, q')`, `synthesisOp` realizes the Banach-space conjugate-transpose of
`analysisOp` under the `L^p`/`L^{p'}` and `L^q`/`L^{q'}` integral pairings. -/
theorem cor4_4_general {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))} [SigmaFinite ν] {p p' q q' B : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    [Fact (1 ≤ ENNReal.ofReal p')] [Fact (1 ≤ ENNReal.ofReal q')]
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    (hBessel : IsPQBesselMeasureWith p q B μ ν)
    (u : Lp ℂ (ENNReal.ofReal p) μ) (ψ : Lp ℂ (ENNReal.ofReal q') ν) :
    ∫ γ, (analysisOp hBessel u) γ * star (ψ γ) ∂ν =
      ∫ x, u x * star ((synthesisOp hp hq hBessel ψ) x) ∂μ :=
  cor4_0001 hp hq hBessel u ψ

/-- **Corollary 4.4 (`cor4.4`, Hilbert `L^2` form)**: for a `(2, 2)`-Bessel measure `ν`, the
Hilbert-space adjoint of `analysisOpL2` equals `synthesisOpL2`. -/
theorem cor4_4 {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))} [SigmaFinite ν] {B : ℝ}
    (hBessel : IsPQBesselMeasureWith 2 2 B μ ν) :
    (analysisOpL2 hBessel).adjoint = synthesisOpL2 hBessel := by
  have _ : Fact (1 ≤ ENNReal.ofReal 2) := fact_one_le_ofReal one_lt_two
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro ψ u
  have hpair := cor4_0001 Real.HolderConjugate.two_two Real.HolderConjugate.two_two hBessel
    ((lpEquivOfEq μ ofReal_two_eq).symm u) ((lpEquivOfEq ν ofReal_two_eq).symm ψ)
  have hlhs_ae : (fun γ ↦ (analysisOp hBessel ((lpEquivOfEq μ ofReal_two_eq).symm u)) γ *
        star (((lpEquivOfEq ν ofReal_two_eq).symm ψ) γ)) =ᵐ[ν]
      (fun γ ↦ (analysisOpL2 hBessel u) γ * star (ψ γ)) := by
    filter_upwards [lpEquivOfEq_coeFn ν ofReal_two_eq _,
      lpEquivOfEq_symm_coeFn ν ofReal_two_eq ψ] with γ h1 h2
    change (analysisOp hBessel ((lpEquivOfEq μ ofReal_two_eq).symm u)) γ *
        star (((lpEquivOfEq ν ofReal_two_eq).symm ψ) γ) =
      (lpEquivOfEq ν ofReal_two_eq (analysisOp hBessel ((lpEquivOfEq μ ofReal_two_eq).symm u))) γ *
        star (ψ γ)
    rw [h1, h2]
  have hrhs_ae : (fun x ↦ ((lpEquivOfEq μ ofReal_two_eq).symm u) x *
        star ((synthesisOp Real.HolderConjugate.two_two Real.HolderConjugate.two_two hBessel
          ((lpEquivOfEq ν ofReal_two_eq).symm ψ)) x)) =ᵐ[μ]
      (fun x ↦ u x * star ((synthesisOpL2 hBessel ψ) x)) := by
    filter_upwards [lpEquivOfEq_symm_coeFn μ ofReal_two_eq u,
      lpEquivOfEq_coeFn μ ofReal_two_eq _] with x h1 h2
    change ((lpEquivOfEq μ ofReal_two_eq).symm u) x *
        star ((synthesisOp Real.HolderConjugate.two_two Real.HolderConjugate.two_two hBessel
          ((lpEquivOfEq ν ofReal_two_eq).symm ψ)) x) =
      u x * star ((lpEquivOfEq μ ofReal_two_eq (synthesisOp Real.HolderConjugate.two_two
        Real.HolderConjugate.two_two hBessel ((lpEquivOfEq ν ofReal_two_eq).symm ψ))) x)
    rw [h1, h2]
  rw [integral_congr_ae hlhs_ae, integral_congr_ae hrhs_ae] at hpair
  have hL : ⟪synthesisOpL2 hBessel ψ, u⟫_ℂ =
      ∫ x, star ((synthesisOpL2 hBessel ψ) x) * u x ∂μ := by
    rw [L2.inner_def]
    exact integral_congr_ae (.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm])
  have hR : ⟪ψ, analysisOpL2 hBessel u⟫_ℂ =
      ∫ γ, star (ψ γ) * (analysisOpL2 hBessel u) γ ∂ν := by
    rw [L2.inner_def]
    exact integral_congr_ae (.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm])
  rw [hL, hR]; simpa only [mul_comm] using hpair.symm

/-- **Corollary 4.5 (`cor4.5`)**: if `ν` is a frame measure (`p = q = 2`) for `μ` with bounds
`0 < A ≤ B` and `ν` is `σ`-finite, then for `T := synthesisOpL2 hFrame.toBessel`, the frame
operator `T ∘L T.adjoint` is invertible (`IsUnit (T ∘L T.adjoint)`, realized by a
`ContinuousLinearEquiv` with `‖V.symm‖ ≤ A⁻¹`) and satisfies
`A * ‖f‖^2 ≤ Re ⟪(T ∘L T.adjoint) f, f⟫_ℂ ≤ B * ‖f‖^2`. -/
theorem cor4_5 {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))} [SigmaFinite ν] {A B : ℝ}
    (hFrame : IsFrameMeasureWith A B μ ν) :
    let T := synthesisOpL2 (isFrameMeasureWith_iff.1 hFrame).toBessel
    IsUnit (T.comp T.adjoint) ∧
      (∃ V : Lp ℂ 2 μ ≃L[ℂ] Lp ℂ 2 μ,
        V.toContinuousLinearMap = T.comp T.adjoint ∧
        ‖V.symm.toContinuousLinearMap‖ ≤ A⁻¹) ∧
      (∀ f : Lp ℂ 2 μ, A * ‖f‖ ^ 2 ≤ Complex.re ⟪(T.comp T.adjoint) f, f⟫_ℂ ∧
        Complex.re ⟪(T.comp T.adjoint) f, f⟫_ℂ ≤ B * ‖f‖ ^ 2) := by
  intro T
  have _ : Fact (1 ≤ ENNReal.ofReal 2) := fact_one_le_ofReal one_lt_two
  have hBessel : IsPQBesselMeasureWith 2 2 B μ ν := (isFrameMeasureWith_iff.1 hFrame).toBessel
  rcases isPQFrameMeasureWith_iff.1 (isFrameMeasureWith_iff.1 hFrame) with ⟨_, _, hA, hAB, hbounds⟩
  have hB : 0 < B := lt_of_lt_of_le hA hAB
  have hT : T = (analysisOpL2 hBessel).adjoint := (cor4_4 hBessel).symm
  have hquad : ∀ f : Lp ℂ 2 μ,
      A * ‖f‖ ^ 2 ≤ Complex.re ⟪(T.comp T.adjoint) f, f⟫_ℂ ∧
        Complex.re ⟪(T.comp T.adjoint) f, f⟫_ℂ ≤ B * ‖f‖ ^ 2 := fun f ↦ by
    have hre : Complex.re ⟪(T.comp T.adjoint) f, f⟫_ℂ = ‖analysisOpL2 hBessel f‖ ^ 2 := by
      rw [hT, ContinuousLinearMap.adjoint_adjoint, ← RCLike.re_to_complex,
        ← ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left]
    rw [hre]
    let f' : Lp ℂ (ENNReal.ofReal 2) μ := (lpEquivOfEq μ ofReal_two_eq).symm f
    have hf'_mem : MemLp (⇑f') (ENNReal.ofReal 2) μ := Lp.memLp f'
    obtain ⟨hhat_mem, hlow_enn, hupp_enn⟩ := hbounds (⇑f') hf'_mem
    have hf'_eq : hf'_mem.toLp (⇑f') = f' := Lp.toLp_coeFn f' hf'_mem
    have hlow_r : A * ‖f‖ ^ 2 ≤ ‖hhat_mem.toLp (fourierTransform μ (⇑f'))‖ ^ 2 := by
      have h := (norm_toLp_fourierTransform_rpow_ge_iff one_lt_two hA.le hf'_mem hhat_mem).2
        hlow_enn
      rw [hf'_eq, (lpEquivOfEq μ ofReal_two_eq).symm.norm_map, Real.rpow_two, Real.rpow_two] at h
      exact h
    have hupp_r : ‖hhat_mem.toLp (fourierTransform μ (⇑f'))‖ ^ 2 ≤ B * ‖f‖ ^ 2 := by
      have h := (norm_toLp_fourierTransform_rpow_le_iff one_lt_two hB.le hf'_mem hhat_mem).2
        hupp_enn
      rw [hf'_eq, (lpEquivOfEq μ ofReal_two_eq).symm.norm_map, Real.rpow_two, Real.rpow_two] at h
      exact h
    have hnorm_eq : ‖analysisOpL2 hBessel f‖ = ‖hhat_mem.toLp (fourierTransform μ (⇑f'))‖ := by
      change ‖lpEquivOfEq ν ofReal_two_eq (analysisOp hBessel f')‖ = _
      rw [(lpEquivOfEq ν ofReal_two_eq).norm_map]
      conv_lhs => rw [← hf'_eq, analysisOp_toLp_eq hBessel hf'_mem hhat_mem]
    rw [hnorm_eq]; exact ⟨hlow_r, hupp_r⟩
  have hlower : ∀ f : Lp ℂ 2 μ, ‖f‖ ≤ A⁻¹ * ‖(T.comp T.adjoint) f‖ := fun f ↦ by
    by_cases hf : f = 0
    · subst hf; simp
    · have h1 : A * ‖f‖ ^ 2 ≤ ‖(T.comp T.adjoint) f‖ * ‖f‖ :=
        (hquad f).1.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
      have h2 : A * ‖f‖ ≤ ‖(T.comp T.adjoint) f‖ := by
        rw [sq, mul_comm ‖f‖ ‖f‖, ← mul_assoc] at h1
        exact le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hf)
      rw [← div_eq_inv_mul, le_div_iff₀ hA, mul_comm]; exact h2
  have hadj_inj : Function.Injective (T.comp T.adjoint).adjoint := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    exact ContinuousLinearMap.injective_of_forall_norm_le hlower
  obtain ⟨hunit, hinv⟩ := ContinuousLinearMap.isUnit_and_norm_ringInverse_le_of_forall_norm_le
    (inv_nonneg.mpr hA.le) hlower hadj_inj
  obtain ⟨u, hu⟩ := hunit
  let V : Lp ℂ 2 μ ≃L[ℂ] Lp ℂ 2 μ := ContinuousLinearEquiv.unitsEquiv ℂ (Lp ℂ 2 μ) u
  have hV_coe : V.toContinuousLinearMap = T.comp T.adjoint :=
    ContinuousLinearMap.ext fun f ↦ congrFun (congrArg (⇑) hu) f
  have hV_symm : ‖V.symm.toContinuousLinearMap‖ ≤ A⁻¹ := by
    have hsymm : V.symm.toContinuousLinearMap = Ring.inverse (T.comp T.adjoint) := by
      rw [← hu, Ring.inverse_unit]; ext f; rfl
    exact hsymm ▸ hinv
  exact ⟨hu ▸ u.isUnit, ⟨V, hV_coe, hV_symm⟩, hquad⟩

end HilbertCorollaries

end Papers.arxiv_2103_14993
