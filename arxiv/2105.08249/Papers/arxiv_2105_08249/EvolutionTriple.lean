module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Bokalo, O. Sus, "Optimal Control
   Problems for Evolutionary Variational Inequalities with Volterra type Operators",
   arXiv:2105.08249, https://arxiv.org/abs/2105.08249. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Papers.arxiv_2105_08249.Defs

import PaperLib.Analysis.Sobolev.BanachAubinLions
import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Topology.ExtendFrom
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Oscillation
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Evolution Triple Calculus and Aubin Compactness

Functional-analytic infrastructure for Section 2 of M. Bokalo and O. Sus, *Optimal Control Problems
for Evolutionary Variational Inequalities with Volterra type Operators* (`arXiv:2105.08249`),
proved under standard Lean axioms: Gelfand-triple calculus and continuous embedding
`W_q^1(0, T; V) ↪ C([0, T]; H)` for all `1 < q`, energy identity, weak and
weak-$*$ norm lower semicontinuity (Proposition 1), and Aubin compactness (Proposition 2).

## Main declarations

* `Papers.arxiv_2105_08249.hasWeakLineDerivOn_norm_sq_of_gelfandDual_Lp`,
  `Papers.arxiv_2105_08249.Wp1Evolution.sub`,
  `Papers.arxiv_2105_08249.Wp1Evolution.existsUnique_continuousMap`,
  `Papers.arxiv_2105_08249.Wp1Evolution.toContinuousMap`,
  `Papers.arxiv_2105_08249.Wp1Evolution.value_ae_eq_toContinuousMap`,
  `Papers.arxiv_2105_08249.Wp1Evolution.toContinuousMap_eq_iff`,
  `Papers.arxiv_2105_08249.Wp1Evolution.toContinuousMap_injective`,
  `Papers.arxiv_2105_08249.Wp1Evolution.toContinuousMap_sub`,
  `Papers.arxiv_2105_08249.Wp1Evolution.integrableOn_timeDeriv_apply_value`,
  `Papers.arxiv_2105_08249.Wp1Evolution.norm_sq_sub_norm_sq_eq_integral`,
  `Papers.arxiv_2105_08249.Wp1Evolution.norm_sq_sub_norm_sq_eq_integral_diff`.
* `Papers.arxiv_2105_08249.norm_le_liminf_of_tendsto_toWeakSpace`,
  `Papers.arxiv_2105_08249.norm_le_liminf_of_tendsto_toWeakDual`,
  `Papers.arxiv_2105_08249.exists_subseq_tendsto_compLp_and_continuous_of_hasWeakLineDerivOn`.

## Source correspondence

* Section 2 (`W_q^1(0,T;V)`): `hasWeakLineDerivOn_norm_sq_of_gelfandDual_Lp`,
  `Wp1Evolution.existsUnique_continuousMap`, `Wp1Evolution.toContinuousMap`,
  `Wp1Evolution.norm_sq_sub_norm_sq_eq_integral`,
  `Wp1Evolution.norm_sq_sub_norm_sq_eq_integral_diff`.
* Section 2:
  `norm_le_liminf_of_tendsto_toWeakSpace`, `norm_le_liminf_of_tendsto_toWeakDual`,
  `exists_subseq_tendsto_compLp_and_continuous_of_hasWeakLineDerivOn`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology intervalIntegral
open scoped Convolution ENNReal InnerProductSpace Interval NNReal

namespace Papers.arxiv_2105_08249

/-! ### Part 1: Gelfand-Triple Calculus for `W_p^1(0, T; V)` (`1 < p`) -/

section Wp1GelfandTriple

private lemma holderConjugate_conj {p : ℝ} (hp : 1 < p) : p.HolderConjugate (p / (p - 1)) := by
  rw [Real.holderConjugate_iff]
  refine ⟨hp, ?_⟩
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  field_simp [hp0, hp1]; ring

private lemma holderTriple_conj_ennreal {p : ℝ} (hp : 1 < p) :
    ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 := by
  have hconj := holderConjugate_conj hp
  have hinv : (p / (p - 1))⁻¹ + p⁻¹ = 1 := by
    have hp0 : p ≠ 0 := by linarith
    have hp1 : p - 1 ≠ 0 := by linarith
    field_simp [hp0, hp1]; ring
  refine ⟨?_⟩
  rw [inv_one, ← ENNReal.ofReal_inv_of_pos hconj.symm.pos, ← ENNReal.ofReal_inv_of_pos hconj.pos,
    ← ENNReal.ofReal_add (inv_nonneg.2 hconj.symm.pos.le) (inv_nonneg.2 hconj.pos.le),
    hinv, ENNReal.ofReal_one]

section WeakProductRule
open scoped ContDiff

private theorem hasWeakLineDerivOn_bilin_self_convolution {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {Ω W : Opens ℝ} {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : B.flip = B)
    {U : ℝ → V} {U' : ℝ → StrongDual ℝ V}
    (hind : TauCeti.HasWeakLineDerivOn volume Ω (fun y ↦ B (U y)) U' 1)
    (hUloc : LocallyIntegrable U volume) (hU'loc : LocallyIntegrable U' volume)
    {ρ : ContDiffBump (0 : ℝ)}
    (hsupp : ∀ x ∈ (W : Set ℝ), ∀ y ∈ tsupport (ρ.normed volume), x - y ∈ Ω) :
    TauCeti.HasWeakLineDerivOn volume W
      (fun y ↦ B ((ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U) y)
        ((ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U) y))
      (fun y ↦ 2 * (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U') y
        ((ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U) y)) 1 := by
  set g := ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U with hg_def
  set k := ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U'
  have hgc : Continuous g :=
    ρ.hasCompactSupport_normed.continuous_convolution_left _ ρ.continuous_normed hUloc
  have hkc : Continuous k :=
    ρ.hasCompactSupport_normed.continuous_convolution_left _ ρ.continuous_normed hU'loc
  refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    ((B.continuous₂.comp (hgc.prodMk hgc)).locallyIntegrable.locallyIntegrableOn _)
    ((continuous_const.mul ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).continuous₂.comp
      (hkc.prodMk hgc))).locallyIntegrable.locallyIntegrableOn _) fun x hx ↦ ?_
  have hgd : HasFDerivAt g (fderiv ℝ g x) x :=
    ((ρ.hasCompactSupport_normed.contDiff_convolution_left _
      ((ρ.contDiff_normed (n := (⊤ : ℕ∞))).of_le (by simp))
      hUloc : ContDiff ℝ 1 g).differentiable one_ne_zero x).hasFDerivAt
  have hBg : (fun y ↦ B (g y)) =
      (fun y ↦ B (U y)) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ.normed volume := by
    ext1 y
    rw [convolution_flip, hg_def, B.convolution_lsmul_comp_comm
      (ρ.hasCompactSupport_normed.convolutionExists_left _ ρ.continuous_normed hUloc y)]
  have h₁ : HasLineDerivAt ℝ (fun y ↦ B (g y))
      ((U' ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ.normed volume) x) x 1 :=
    hBg ▸ hind.hasLineDerivAt_convolution_right (fun y ↦ B.integrableAtFilter_comp (hUloc y))
      (ρ.normed volume) ρ.contDiff_normed ρ.hasCompactSupport_normed x (hsupp x hx)
  have hkx : k x = B (fderiv ℝ g x 1) := by
    dsimp only [k]
    rw [← convolution_flip]
    exact h₁.unique ((B.hasFDerivAt.comp x hgd).hasLineDerivAt 1)
  convert (B.hasFDerivAt_of_bilinear hgd hgd).hasLineDerivAt 1 using 1
  simp only [hkx, add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv, one_smul, two_mul]
  rw [← ContinuousLinearMap.flip_apply B, hB]

end WeakProductRule

/-- **Weak product rule for `‖ι u‖²` in `W_p^1(0, T; V)` (`1 < p`)**: if `u ∈ L^p(0, T; V)` and
`ι.gelfandDual ∘ ι ∘ u` has weak derivative `u' ∈ L^{p'}(0, T; V')` (`p' = p / (p - 1)`), then
`t ↦ ‖ι (u t)‖²` has weak derivative `t ↦ 2 * u' t (u t)` on `(0, T)`. -/
theorem hasWeakLineDerivOn_norm_sq_of_gelfandDual_Lp
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : V →L[ℝ] H} {T p : ℝ} (hp : 1 < p)
    {u : ℝ → V} {u' : ℝ → StrongDual ℝ V}
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u t))) u' 1)
    (hu : MemLp u (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) T)))
    (hu' : MemLp u' (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ioo (0 : ℝ) T))) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      (fun t ↦ ‖ι (u t)‖ ^ 2) (fun t ↦ 2 * u' t (u t)) 1 := by
  have hconj := holderConjugate_conj hp
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / (p - 1))) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hconj.symm.lt.le⟩
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    holderTriple_conj_ennreal hp
  let Ω : Opens ℝ := ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
  let B : V →L[ℝ] V →L[ℝ] ℝ := ι.gelfandDual.comp ι
  have hΩm : NullMeasurableSet (Ω : Set ℝ) volume := measurableSet_Ioo.nullMeasurableSet
  set U : ℝ → V := (Ω : Set ℝ).indicator u
  set U' : ℝ → StrongDual ℝ V := (Ω : Set ℝ).indicator u'
  have hUp : MemLp U (ENNReal.ofReal p) volume := (memLp_indicator_iff_restrict hΩm).2 hu
  have hU'p' : MemLp U' (ENNReal.ofReal (p / (p - 1))) volume :=
    (memLp_indicator_iff_restrict hΩm).2 hu'
  have hind : TauCeti.HasWeakLineDerivOn volume Ω (fun x ↦ B (U x)) U' 1 := by
    have hBU : (fun x ↦ B (U x)) = (Ω : Set ℝ).indicator fun x ↦ B (u x) := by
      ext1 x; by_cases hx : x ∈ (Ω : Set ℝ) <;> simp [U, hx]
    rw [hBU]; exact h.indicator
  have hlim' : IntegrableOn (fun x ↦ 2 * u' x (u x)) Ω volume :=
    (memLp_one_iff_integrable.1
      ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).memLp_of_bilin 1 hu' hu)).const_mul 2
  have hBweak : TauCeti.HasWeakLineDerivOn volume Ω (fun x ↦ B (u x) (u x))
      (fun x ↦ 2 * u' x (u x)) 1 := by
    rw [TauCeti.hasWeakLineDerivOn_iff_locally]
    intro x₀ hx₀
    have hx₀I : x₀ ∈ Ioo (0 : ℝ) T := hx₀
    let a : ℝ := x₀ / 2; let b : ℝ := (x₀ + T) / 2
    let a' : ℝ := x₀ / 4; let b' : ℝ := (x₀ + 3 * T) / 4
    have hab : a < b := by dsimp only [a, b]; linarith [hx₀I.1, hx₀I.2]
    have hab' : a' < b' := by dsimp only [a', b']; linarith [hx₀I.1, hx₀I.2]
    let V_loc : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
    let W_loc : Opens ℝ := ⟨Ioo a' b', isOpen_Ioo⟩
    refine ⟨V_loc, ⟨by dsimp only [a]; linarith [hx₀I.1], by dsimp only [b]; linarith [hx₀I.2]⟩, ?_⟩
    have hIcc_W : Icc a b ⊆ Ioo a' b' := Icc_subset_Ioo
      (by dsimp only [a, a']; linarith [hx₀I.1]) (by dsimp only [b, b']; linarith [hx₀I.2])
    have hV_W : V_loc ≤ W_loc := Ioo_subset_Icc_self.trans hIcc_W
    have hV_Ω : (V_loc : Set ℝ) ⊆ Ω := Ioo_subset_Ioo
      (by dsimp only [a]; linarith [hx₀I.1]) (by dsimp only [b]; linarith [hx₀I.2])
    have hWc : IsCompact (closure (W_loc : Set ℝ)) := (closure_Ioo hab'.ne).symm ▸ isCompact_Icc
    have hWΩ : closure (W_loc : Set ℝ) ⊆ Ω := (closure_Ioo hab'.ne).trans_subset (Icc_subset_Ioo
      (by dsimp only [a']; linarith [hx₀I.1]) (by dsimp only [b']; linarith [hx₀I.2]))
    obtain ⟨φ, hφ, hsupp⟩ := ContDiffBump.exists_seq_sub_tsupport_subset (μ := volume) hWc hWΩ
    let g (n : ℕ) : ℝ → V := (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U
    let k (n : ℕ) : ℝ → StrongDual ℝ V :=
      (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U'
    have hg_cont (n : ℕ) : Continuous (g n) :=
      (φ n).hasCompactSupport_normed.continuous_convolution_left _ (φ n).continuous_normed
        (hUp.locallyIntegrable Fact.out)
    have hk_cont (n : ℕ) : Continuous (k n) :=
      (φ n).hasCompactSupport_normed.continuous_convolution_left _ (φ n).continuous_normed
        (hU'p'.locallyIntegrable Fact.out)
    have hw_W (n : ℕ) : TauCeti.HasWeakLineDerivOn volume W_loc (fun y ↦ B (g n y) (g n y))
        (fun y ↦ 2 * k n y (g n y)) 1 :=
      hasWeakLineDerivOn_bilin_self_convolution ι.flip_gelfandDual_comp hind
        (hUp.locallyIntegrable Fact.out) (hU'p'.locallyIntegrable Fact.out) (hsupp n)
    have hVμ : volume (V_loc : Set ℝ) < ⊤ := measure_Ioo_lt_top
    have hderiv_lint : Tendsto (fun n ↦
        ∫⁻ y in (V_loc : Set ℝ), ‖2 * k n y (g n y) - 2 * u' y (u y)‖ₑ) atTop (𝓝 0) :=
      (TauCeti.tendsto_setLIntegral_enorm_bilin_sub (r := 1)
        ((2 : ℝ) • ContinuousLinearMap.id ℝ (StrongDual ℝ V)) hVμ
        (TauCeti.tendsto_normedBumpLp (mu := volume) ENNReal.ofReal_ne_top hφ (hU'p'.toLp U'))
        (TauCeti.tendsto_normedBumpLp (mu := volume) ENNReal.ofReal_ne_top hφ (hUp.toLp U))
        (fun n ↦ TauCeti.normedBumpLp_ae_eq_convolution ENNReal.ofReal_ne_top (φ n) hU'p')
        (hU'p'.coeFn_toLp_indicator_restrict V_loc.isOpen.measurableSet hV_Ω)
        (fun n ↦ TauCeti.normedBumpLp_ae_eq_convolution ENNReal.ofReal_ne_top (φ n) hUp)
        (hUp.coeFn_toLp_indicator_restrict V_loc.isOpen.measurableSet hV_Ω)).congr fun n ↦ by
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; rfl
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hderiv_lint.eventually (gt_mem_nhds zero_lt_one))
    have hg_Lp := TauCeti.tendsto_normedBumpLp (mu := volume) ENNReal.ofReal_ne_top hφ (hUp.toLp U)
    obtain ⟨ψ₀, hψ₀_mono, hψ₀_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hg_Lp).exists_seq_tendsto_ae
    let ψ (j : ℕ) : ℕ := ψ₀ (j + N₁)
    have hψ_tendsto : Tendsto ψ atTop atTop :=
      hψ₀_mono.tendsto_atTop.comp (tendsto_add_atTop_nat N₁)
    have hψ_ge (j : ℕ) : N₁ ≤ ψ j := (Nat.le_add_left N₁ j).trans (hψ₀_mono.id_le _)
    have hg_ae : ∀ᵐ y ∂volume, y ∈ Ioo a b → Tendsto (fun j ↦ g (ψ j) y) atTop (𝓝 (u y)) := by
      filter_upwards [hψ₀_ae, ae_all_iff.mpr fun n ↦
        TauCeti.normedBumpLp_ae_eq_convolution ENNReal.ofReal_ne_top (φ n) hUp,
        hUp.coeFn_toLp] with y hy hconv hU_eq hyI
      rw [show u y = U y from (indicator_of_mem (hV_Ω hyI) u).symm, ← hU_eq]
      exact (hy.comp (tendsto_add_atTop_nat N₁)).congr fun j ↦ hconv (ψ j)
    obtain ⟨s₀, hs₀, hs₀_lim⟩ : ∃ s₀ ∈ Ioo a b,
        Tendsto (fun j ↦ B (g (ψ j) s₀) (g (ψ j) s₀)) atTop (𝓝 (B (u s₀) (u s₀))) := by
      have hex : ∃ s₀ ∈ Ioo a b, Tendsto (fun j ↦ g (ψ j) s₀) atTop (𝓝 (u s₀)) := by
        by_contra! hnone
        have hnull : volume (Ioo a b) = 0 :=
          measure_mono_null (fun y hy ↦ by
            simp only [mem_ofPred_eq, not_imp]; exact ⟨hy, hnone y hy⟩) (ae_iff.mp hg_ae)
        rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull; linarith
      obtain ⟨s₀, hs₀, hlim₀⟩ := hex
      exact ⟨s₀, hs₀, B.continuous₂.continuousAt.tendsto.comp (hlim₀.prodMk_nhds hlim₀)⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (hs₀_lim.norm.eventually_le_const (lt_add_one ‖B (u s₀) (u s₀)‖))
    let M₀ : ℝ := max (‖B (u s₀) (u s₀)‖ + 1) ((Finset.range (N₀ + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₀)⟩ fun j ↦ ‖B (g (ψ j) s₀) (g (ψ j) s₀)‖)
    have hM₀ (j : ℕ) : ‖B (g (ψ j) s₀) (g (ψ j) s₀)‖ ≤ M₀ := by
      rcases le_or_gt N₀ j with hj | hj
      · exact (hN₀ j hj).trans (le_max_left _ _)
      · exact (Finset.le_sup' (f := fun m ↦ ‖B (g (ψ m) s₀) (g (ψ m) s₀)‖)
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt hj))).trans (le_max_right _ _)
    let C₁_enn : ℝ≥0∞ := 1 + ∫⁻ y in (V_loc : Set ℝ), ‖2 * u' y (u y)‖ₑ
    have hC₁_lt : C₁_enn < ⊤ := ENNReal.add_lt_top.mpr
      ⟨ENNReal.one_lt_top, (hlim'.mono_set hV_Ω).2⟩
    let M_tot : ℝ := M₀ + C₁_enn.toReal
    have hM_tot_nn : 0 ≤ M_tot := add_nonneg ((norm_nonneg _).trans (hM₀ 0)) ENNReal.toReal_nonneg
    have hpt_bd (j : ℕ) (t : ℝ) (ht : t ∈ Ioo a b) : ‖B (g (ψ j) t) (g (ψ j) t)‖ ≤ M_tot := by
      have hkg_cont : Continuous (fun r ↦ 2 * k (ψ j) r (g (ψ j) r)) :=
        continuous_const.mul ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).continuous₂.comp
          ((hk_cont (ψ j)).prodMk (hg_cont (ψ j))))
      have hkg_int : IntegrableOn (fun r ↦ 2 * k (ψ j) r (g (ψ j) r)) (Ioo a b) :=
        hkg_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hftc : B (g (ψ j) t) (g (ψ j) t) - B (g (ψ j) s₀) (g (ψ j) s₀) =
          ∫ r in s₀..t, 2 * k (ψ j) r (g (ψ j) r) :=
        ((hw_W (ψ j)).mono hV_W).integral_eq_sub hkg_int
          (B.continuous₂.comp ((hg_cont (ψ j)).prodMk (hg_cont (ψ j)))).continuousOn
          EventuallyEq.rfl (Ioo_subset_Icc_self hs₀) (Ioo_subset_Icc_self ht) |>.symm
      have hlint_le : ∫⁻ y in Ioo a b, ‖2 * k (ψ j) y (g (ψ j) y)‖ₑ ≤ C₁_enn := by
        have htri : ∀ y, ‖2 * k (ψ j) y (g (ψ j) y)‖ₑ ≤
            ‖2 * k (ψ j) y (g (ψ j) y) - 2 * u' y (u y)‖ₑ + ‖2 * u' y (u y)‖ₑ := fun y ↦ by
          simpa only [sub_add_cancel] using eNorm_add_le
            (2 * k (ψ j) y (g (ψ j) y) - 2 * u' y (u y)) (2 * u' y (u y))
        calc ∫⁻ y in Ioo a b, ‖2 * k (ψ j) y (g (ψ j) y)‖ₑ
            ≤ (∫⁻ y in Ioo a b, ‖2 * k (ψ j) y (g (ψ j) y) - 2 * u' y (u y)‖ₑ) +
                ∫⁻ y in Ioo a b, ‖2 * u' y (u y)‖ₑ :=
              (lintegral_mono htri).trans_eq (lintegral_add_right' _
                ((hlim'.mono_set hV_Ω).aestronglyMeasurable.eNorm))
          _ ≤ C₁_enn := add_le_add (hN₁ (ψ j) (hψ_ge j)).le le_rfl
      have hint_le : ‖∫ r in s₀..t, 2 * k (ψ j) r (g (ψ j) r)‖ ≤ C₁_enn.toReal := by
        have hsub : uIoc s₀ t ⊆ Ioo a b :=
          uIoc_subset_uIcc.trans (ordConnected_Ioo.uIcc_subset hs₀ ht)
        calc ‖∫ r in s₀..t, 2 * k (ψ j) r (g (ψ j) r)‖
            ≤ ∫ r in uIoc s₀ t, ‖2 * k (ψ j) r (g (ψ j) r)‖ := norm_integral_le_integral_norm_uIoc
          _ ≤ ∫ r in Ioo a b, ‖2 * k (ψ j) r (g (ψ j) r)‖ :=
              setIntegral_mono_set hkg_int.norm
                (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hsub)
          _ = (∫⁻ r in Ioo a b, ‖2 * k (ψ j) r (g (ψ j) r)‖ₑ).toReal :=
              integral_norm_eq_lintegral_eNorm hkg_int.aestronglyMeasurable
          _ ≤ C₁_enn.toReal := ENNReal.toReal_mono hC₁_lt.ne hlint_le
      rw [eq_add_of_sub_eq hftc]
      exact (norm_add_le _ _).trans ((add_le_add hint_le (hM₀ j)).trans_eq (add_comm _ _))
    have hu_bd : ∀ᵐ y ∂volume.restrict V_loc, ‖B (u y) (u y)‖ ≤ M_tot := by
      change ∀ᵐ y ∂volume.restrict (Ioo a b), ‖B (u y) (u y)‖ ≤ M_tot
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hg_ae] with y hy hyI
      exact le_of_tendsto (B.continuous₂.continuousAt.tendsto.comp
        ((hy hyI).prodMk_nhds (hy hyI))).norm (Eventually.of_forall fun j ↦ hpt_bd j y hyI)
    have : IsFiniteMeasure (volume.restrict (V_loc : Set ℝ)) := isFiniteMeasure_restrict.2 hVμ.ne
    have hu_meas : AEStronglyMeasurable u (volume.restrict V_loc) :=
      hu.aestronglyMeasurable.mono_set hV_Ω
    have hBu_int : IntegrableOn (fun y ↦ B (u y) (u y)) V_loc volume :=
      Integrable.of_bound
        (B.continuous₂.comp_aestronglyMeasurable (hu_meas.prodMk hu_meas)) M_tot hu_bd
    have hB_lint : Tendsto (fun j ↦
        ∫⁻ y in (V_loc : Set ℝ), ‖B (g (ψ j) y) (g (ψ j) y) - B (u y) (u y)‖ₑ) atTop (𝓝 0) := by
      have hzero : (0 : ℝ≥0∞) = ∫⁻ _ in (V_loc : Set ℝ), 0 := by simp
      rw [hzero]
      have hconst_ne : (∫⁻ _ in (V_loc : Set ℝ), ENNReal.ofReal (2 * M_tot)) ≠ ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVμ.ne
      refine tendsto_lintegral_of_dominated_convergence'
        (fun _ ↦ ENNReal.ofReal (2 * M_tot))
        (fun j ↦ ((B.continuous₂.comp ((hg_cont (ψ j)).prodMk
          (hg_cont (ψ j)))).aestronglyMeasurable.restrict.sub hBu_int.aestronglyMeasurable).eNorm)
        (fun j ↦ ?_) hconst_ne ?_
      · filter_upwards [hu_bd, ae_restrict_mem measurableSet_Ioo] with y hy hyI
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans
          ((add_le_add (hpt_bd j y hyI) hy).trans_eq (by ring)))
      · change ∀ᵐ y ∂volume.restrict (Ioo a b),
          Tendsto (fun n ↦ ‖B (g (ψ n) y) (g (ψ n) y) - B (u y) (u y)‖ₑ) atTop (𝓝 0)
        rw [ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [hg_ae] with y hy hyI
        have hlim_y := (B.continuous₂.continuousAt.tendsto.comp
          ((hy hyI).prodMk_nhds (hy hyI))).sub_const (B (u y) (u y))
        simpa [Function.uncurry] using hlim_y.eNorm
    exact TauCeti.hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub
      hBu_int.locallyIntegrableOn (hlim'.mono_set hV_Ω).locallyIntegrableOn
      (fun j ↦ (hw_W (ψ j)).mono hV_W) hB_lint (hderiv_lint.comp hψ_tendsto)
  simpa only [B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.gelfandDual_apply,
    real_inner_self_eq_norm_sq] using hBweak

private theorem norm_sub_sq_le_Lp {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H} {T p : ℝ} (hp : 1 < p)
    {u : ℝ → V} {u' : ℝ → StrongDual ℝ V} {t₀ c₁ α β s s' : ℝ} {c₂ : StrongDual ℝ V}
    (hp_int : IntegrableOn (fun r ↦ u' r (u r)) (Ioo (0 : ℝ) T))
    (hu'i : IntegrableOn u' (Ioo (0 : ℝ) T))
    (hg : IntegrableOn
      (fun r ↦ (4 / (p / (p - 1))) * ‖u' r‖ ^ (p / (p - 1)) + (2 / p) * ‖u r‖ ^ p) (Ioo (0 : ℝ) T))
    (hJ : Ioo α β ⊆ Ioo (0 : ℝ) T) (ht₀ : t₀ ∈ Ioo (0 : ℝ) T)
    (hs : s ∈ Ioo α β) (hs' : s' ∈ Ioo α β)
    (hs₁ : ‖ι (u s)‖ ^ 2 = c₁ + ∫ r in t₀..s, 2 * u' r (u r))
    (hs₂ : ι.gelfandDual (ι (u s)) = c₂ + ∫ r in t₀..s, u' r)
    (hs'₁ : ‖ι (u s')‖ ^ 2 = c₁ + ∫ r in t₀..s', 2 * u' r (u r))
    (hs'₂ : ι.gelfandDual (ι (u s')) = c₂ + ∫ r in t₀..s', u' r) :
    ‖ι (u s) - ι (u s')‖ ^ 2 ≤
      (∫ r in Ioo α β, ((4 / (p / (p - 1))) * ‖u' r‖ ^ (p / (p - 1)) + (2 / p) * ‖u r‖ ^ p)) +
        (2 / p) * (β - α) * ‖u s'‖ ^ p := by
  have hconj := holderConjugate_conj hp
  have hsub {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) T) (hy : y ∈ Ioo (0 : ℝ) T) :
      uIcc x y ⊆ Ioo (0 : ℝ) T := ordConnected_Ioo.uIcc_subset hx hy
  have hp2 : IntegrableOn (fun r ↦ 2 * u' r (u r)) (Ioo (0 : ℝ) T) := hp_int.const_mul 2
  have hc : IntegrableOn (fun r ↦ 2 * u' r (u s')) (Ioo (0 : ℝ) T) :=
    ((ContinuousLinearMap.apply ℝ ℝ (u s')).integrable_comp hu'i).const_mul 2
  have key : ‖ι (u s) - ι (u s')‖ ^ 2 = ∫ r in s'..s, (2 * u' r (u r) - 2 * u' r (u s')) := by
    have e₁ : ‖ι (u s)‖ ^ 2 - ‖ι (u s')‖ ^ 2 = ∫ r in s'..s, 2 * u' r (u r) := by
      rw [hs₁, hs'₁, add_sub_add_left_eq_sub, integral_interval_sub_left
        ((hp2.mono_set (hsub ht₀ (hJ hs))).intervalIntegrable)
        ((hp2.mono_set (hsub ht₀ (hJ hs'))).intervalIntegrable)]
    have e₂ : ⟪ι (u s), ι (u s')⟫_ℝ - ‖ι (u s')‖ ^ 2 = ∫ r in s'..s, u' r (u s') := by
      rw [← real_inner_self_eq_norm_sq, ← ι.gelfandDual_apply, ← ι.gelfandDual_apply, hs₂, hs'₂,
        ← sub_apply, add_sub_add_left_eq_sub, integral_interval_sub_left
          ((hu'i.mono_set (hsub ht₀ (hJ hs))).intervalIntegrable)
          ((hu'i.mono_set (hsub ht₀ (hJ hs'))).intervalIntegrable),
        ContinuousLinearMap.intervalIntegral_apply (φ := u')
          ((hu'i.mono_set (hsub (hJ hs') (hJ hs))).intervalIntegrable)]
    rw [norm_sub_sq_real, intervalIntegral.integral_sub
      ((hp2.mono_set (hsub (hJ hs') (hJ hs))).intervalIntegrable)
      ((hc.mono_set (hsub (hJ hs') (hJ hs))).intervalIntegrable), ← e₁,
      intervalIntegral.integral_const_mul, ← e₂]; ring
  have hpt (r : ℝ) : ‖2 * u' r (u r) - 2 * u' r (u s')‖ ≤
      (4 / (p / (p - 1))) * ‖u' r‖ ^ (p / (p - 1)) + (2 / p) * ‖u r‖ ^ p +
        (2 / p) * ‖u s'‖ ^ p := by
    rw [← mul_sub, ← map_sub, norm_mul, Real.norm_two]
    have h₁ : ‖u' r (u r - u s')‖ ≤ ‖u' r‖ * (‖u r‖ + ‖u s'‖) :=
      ((u' r).le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
    have hy1 := Real.young_inequality_of_nonneg (norm_nonneg (u' r)) (norm_nonneg (u r)) hconj.symm
    have hy2 := Real.young_inequality_of_nonneg (norm_nonneg (u' r)) (norm_nonneg (u s')) hconj.symm
    calc 2 * ‖u' r (u r - u s')‖
        ≤ 2 * (‖u' r‖ ^ (p / (p - 1)) / (p / (p - 1)) + ‖u r‖ ^ p / p) +
          2 * (‖u' r‖ ^ (p / (p - 1)) / (p / (p - 1)) + ‖u s'‖ ^ p / p) := by linarith
      _ = (4 / (p / (p - 1))) * ‖u' r‖ ^ (p / (p - 1)) + (2 / p) * ‖u r‖ ^ p +
            (2 / p) * ‖u s'‖ ^ p := by ring
  have hG : IntegrableOn (fun r ↦ (4 / (p / (p - 1))) * ‖u' r‖ ^ (p / (p - 1)) +
      (2 / p) * ‖u r‖ ^ p + (2 / p) * ‖u s'‖ ^ p) (Ioo α β) :=
    (hg.mono_set hJ).add (integrableOn_const measure_Ioo_lt_top.ne)
  have hΙ : Ι s' s ⊆ Ioo α β := uIoc_subset_uIcc.trans (ordConnected_Ioo.uIcc_subset hs' hs)
  have hp_pos : 0 < p := hconj.pos
  have hp'_pos : 0 < p / (p - 1) := hconj.symm.pos
  calc ‖ι (u s) - ι (u s')‖ ^ 2
      ≤ ‖∫ r in s'..s, (2 * u' r (u r) - 2 * u' r (u s'))‖ := key.le.trans (le_abs_self _)
    _ ≤ ∫ r in Ι s' s, ‖2 * u' r (u r) - 2 * u' r (u s')‖ := norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ r in Ι s' s, ((4 / (p / (p - 1))) * ‖u' r‖ ^ (p / (p - 1)) + (2 / p) * ‖u r‖ ^ p +
          (2 / p) * ‖u s'‖ ^ p) :=
        setIntegral_mono_on (((hp2.sub hc).mono_set (hΙ.trans hJ)).norm) (hG.mono_set hΙ)
          measurableSet_uIoc fun r _ ↦ hpt r
    _ ≤ ∫ r in Ioo α β, ((4 / (p / (p - 1))) * ‖u' r‖ ^ (p / (p - 1)) + (2 / p) * ‖u r‖ ^ p +
          (2 / p) * ‖u s'‖ ^ p) :=
        setIntegral_mono_set hG (Eventually.of_forall fun r ↦ by positivity)
          (Eventually.of_forall hΙ)
    _ = (∫ r in Ioo α β, ((4 / (p / (p - 1))) * ‖u' r‖ ^ (p / (p - 1)) + (2 / p) * ‖u r‖ ^ p)) +
          (2 / p) * (β - α) * ‖u s'‖ ^ p := by
        rw [integral_add (hg.mono_set hJ) (integrableOn_const measure_Ioo_lt_top.ne),
          setIntegral_const, Real.volume_real_Ioo_of_le (hs.1.trans hs.2).le, smul_eq_mul]; ring

private theorem exists_continuousOn_ae_eq_of_gelfandDual_Lp {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : V →L[ℝ] H} {T p : ℝ} (hT : 0 < T) (hp : 1 < p)
    {u : ℝ → V} {u' : ℝ → StrongDual ℝ V}
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u t))) u' 1)
    (hu : MemLp u (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) T)))
    (hu' : MemLp u' (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ioo (0 : ℝ) T))) :
    ∃ w : ℝ → H, ContinuousOn w (Icc (0 : ℝ) T) ∧
      (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] w := by
  have hconj := holderConjugate_conj hp
  have hp_pos : 0 < p := hconj.pos
  have hp'_pos : 0 < p / (p - 1) := hconj.symm.pos
  have hp'_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / (p - 1)) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hconj.symm.lt.le
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    holderTriple_conj_ennreal hp
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hp_int : IntegrableOn (fun r ↦ u' r (u r)) (Ioo (0 : ℝ) T) :=
    memLp_one_iff_integrable.1
      ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).memLp_of_bilin 1 hu' hu)
  have hu'i : IntegrableOn u' (Ioo (0 : ℝ) T) := hu'.integrable hp'_ge1
  have hup : IntegrableOn (fun r ↦ ‖u r‖ ^ p) (Ioo (0 : ℝ) T) := by
    have h1 := hu.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp_pos).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp_pos.le] at h1
  have hu'p' : IntegrableOn (fun r ↦ ‖u' r‖ ^ (p / (p - 1))) (Ioo (0 : ℝ) T) := by
    have h1 := hu'.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp'_pos).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp'_pos.le] at h1
  have ht₀ : T / 2 ∈ Ioo (0 : ℝ) T := ⟨by linarith, by linarith⟩
  obtain ⟨c₁, hc₁⟩ :=
    (hasWeakLineDerivOn_norm_sq_of_gelfandDual_Lp hp h hu hu').exists_ae_eq_add_intervalIntegral ht₀
  obtain ⟨c₂, hc₂⟩ := h.exists_ae_eq_add_intervalIntegral ht₀
  set P : ℝ → Prop := fun t ↦ ‖ι (u t)‖ ^ 2 = c₁ + ∫ r in T / 2..t, 2 * u' r (u r) ∧
    ι.gelfandDual (ι (u t)) = c₂ + ∫ r in T / 2..t, u' r
  set N := toMeasurable volume {t | ¬(t ∈ Ioo (0 : ℝ) T → P t)} with hN_def
  have hN : volume N = 0 := by
    rw [hN_def, measure_toMeasurable, ← ae_iff]
    exact (ae_restrict_iff' measurableSet_Ioo).1 (hc₁.and hc₂)
  set S₀ := Ioo (0 : ℝ) T \ N
  have hS₀ (t : ℝ) (ht : t ∈ S₀) : P t := by
    by_contra hc; exact ht.2 (subset_toMeasurable _ _ fun h' ↦ hc (h' ht.1))
  have hG_int : IntegrableOn
      (fun r ↦ (4 / (p / (p - 1))) * ‖u' r‖ ^ (p / (p - 1)) + (4 / p) * ‖u r‖ ^ p)
      (Ioo (0 : ℝ) T) := (hu'p'.const_mul _).add (hup.const_mul _)
  have hosc : ∀ α β : ℝ, 0 ≤ α → α < β → β ≤ T → ∃ s' ∈ S₀ ∩ Ioo α β,
      ∀ s ∈ S₀ ∩ Ioo α β, dist (ι (u s)) (ι (u s')) ^ 2 ≤
        ∫ r in Ioo α β, ((4 / (p / (p - 1))) * ‖u' r‖ ^ (p / (p - 1)) + (4 / p) * ‖u r‖ ^ p) := by
    intro α β h0α hαβ hβT
    have hJ : Ioo α β ⊆ Ioo (0 : ℝ) T := Ioo_subset_Ioo h0α hβT
    have hK : S₀ ∩ Ioo α β = Ioo α β \ N := by
      ext t; exact ⟨fun ⟨⟨_, htN⟩, ht⟩ ↦ ⟨ht, htN⟩, fun ⟨ht, htN⟩ ↦ ⟨⟨hJ ht, htN⟩, ht⟩⟩
    have hμK : volume (S₀ ∩ Ioo α β) = ENNReal.ofReal (β - α) := by
      rw [hK, measure_sdiff_null hN, Real.volume_Ioo]
    obtain ⟨s', hs'K, hs'le⟩ := exists_le_setAverage (μ := volume) (f := fun r ↦ ‖u r‖ ^ p)
      (by rw [hμK]; simpa using hαβ) (by rw [hμK]; exact ENNReal.ofReal_ne_top)
      (hup.mono_set (inter_subset_right.trans hJ))
    have hav : (β - α) * ‖u s'‖ ^ p ≤ ∫ r in Ioo α β, ‖u r‖ ^ p := by
      rw [setAverage_eq, measureReal_def, hμK, ENNReal.toReal_ofReal (sub_nonneg.2 hαβ.le),
        smul_eq_mul, setIntegral_congr_set (hK ▸ sdiff_null_ae_eq_self hN)] at hs'le
      have hpos := sub_pos.2 hαβ
      calc (β - α) * ‖u s'‖ ^ p ≤ (β - α) * ((β - α)⁻¹ * ∫ r in Ioo α β, ‖u r‖ ^ p) := by gcongr
        _ = ∫ r in Ioo α β, ‖u r‖ ^ p := by field_simp
    refine ⟨s', hs'K, fun s hsK ↦ ?_⟩
    rw [dist_eq_norm]
    have hg2 : IntegrableOn
        (fun r ↦ (4 / (p / (p - 1))) * ‖u' r‖ ^ (p / (p - 1)) + (2 / p) * ‖u r‖ ^ p)
        (Ioo (0 : ℝ) T) := (hu'p'.const_mul _).add (hup.const_mul _)
    have hup2 : IntegrableOn (fun r ↦ (2 / p) * ‖u r‖ ^ p) (Ioo (0 : ℝ) T) := hup.const_mul (2 / p)
    have hest := norm_sub_sq_le_Lp (ι := ι) hp hp_int hu'i hg2 hJ ht₀ hsK.2 hs'K.2
      (hS₀ s hsK.1).1 (hS₀ s hsK.1).2 (hS₀ s' hs'K.1).1 (hS₀ s' hs'K.1).2
    have hsplit :
        ∫ r in Ioo α β, ((4 / (p / (p - 1))) * ‖u' r‖ ^ (p / (p - 1)) + (4 / p) * ‖u r‖ ^ p) =
        (∫ r in Ioo α β, ((4 / (p / (p - 1))) * ‖u' r‖ ^ (p / (p - 1)) + (2 / p) * ‖u r‖ ^ p)) +
          (2 / p) * ∫ r in Ioo α β, ‖u r‖ ^ p := by
      rw [← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_add (hg2.mono_set hJ) (hup2.mono_set hJ)]
      congr 1 with r; ring
    have hav2 : (2 / p) * (β - α) * ‖u s'‖ ^ p ≤ (2 / p) * ∫ r in Ioo α β, ‖u r‖ ^ p := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hav (by positivity)
    linarith
  obtain ⟨hdense, hL4⟩ := TauCeti.dense_and_dist_lt_of_oscillation (f := fun t ↦ ι (u t)) hT
    sdiff_subset hG_int hosc
  have hlim (x : ℝ) (hx : x ∈ Icc (0 : ℝ) T) :
      ∃ y, Tendsto (fun t ↦ ι (u t)) (𝓝[S₀] x) (𝓝 y) := by
    have := mem_closure_iff_nhdsWithin_neBot.1 (hdense hx)
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε ↦ ?_⟩)
    obtain ⟨δ, hδ, hosc'⟩ := hL4 x hx ε hε
    refine ⟨(fun t ↦ ι (u t)) '' (S₀ ∩ ball x δ),
      image_mem_map (inter_mem_nhdsWithin _ (ball_mem_nhds x hδ)), ?_⟩
    rintro _ ⟨s, ⟨hs, hsd⟩, rfl⟩ _ ⟨r, ⟨hr, hrd⟩, rfl⟩
    exact hosc' s hs r hr hsd hrd
  refine ⟨extendFrom S₀ (fun t ↦ ι (u t)), continuousOn_extendFrom hdense hlim, ?_⟩
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with t htN htI
  have ht : t ∈ S₀ := ⟨htI, htN⟩
  refine (extendFrom_eq (subset_closure ht) (Metric.tendsto_nhdsWithin_nhds.2 fun ε hε ↦ ?_)).symm
  obtain ⟨δ, hδ, h'⟩ := hL4 t (Ioo_subset_Icc_self htI) ε hε
  exact ⟨δ, hδ, fun r hr hrd ↦ h' r hr t ht hrd (by simpa using hδ)⟩

section Wp1EvolutionAPI
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H} {T p : ℝ}

/-- Pointwise difference `y₁ - y₂` of two trajectories in `W_p^1(0, T; V)`. -/
def Wp1Evolution.sub (y₁ y₂ : Wp1Evolution ι T p) : Wp1Evolution ι T p where
  value := y₁.value - y₂.value
  timeDeriv := y₁.timeDeriv - y₂.timeDeriv
  hasWeakDeriv := by
    refine ((y₁.hasWeakDeriv.sub y₂.hasWeakDeriv).congr_ae ?_).congr_ae_deriv
      (Lp.coeFn_sub y₁.timeDeriv y₂.timeDeriv).symm
    filter_upwards [Lp.coeFn_sub y₁.value y₂.value] with t ht
    change ι.gelfandDual (ι (y₁.value t)) - ι.gelfandDual (ι (y₂.value t)) =
      ι.gelfandDual (ι ((y₁.value - y₂.value) t))
    rw [ht, Pi.sub_apply, map_sub, map_sub]

/-- The value trajectory of `y₁.sub y₂` is `y₁.value - y₂.value`. -/
@[simp] theorem Wp1Evolution.sub_value (y₁ y₂ : Wp1Evolution ι T p) :
    (y₁.sub y₂).value = y₁.value - y₂.value := by rfl

/-- The weak time derivative of `y₁.sub y₂` is `y₁.timeDeriv - y₂.timeDeriv`. -/
@[simp] theorem Wp1Evolution.sub_timeDeriv (y₁ y₂ : Wp1Evolution ι T p) :
    (y₁.sub y₂).timeDeriv = y₁.timeDeriv - y₂.timeDeriv := by rfl

/-- Integrability of the duality pairing `r ↦ y.timeDeriv r (y.value r)` on `(0, T)`. -/
theorem Wp1Evolution.integrableOn_timeDeriv_apply_value (hp : 1 < p) (y : Wp1Evolution ι T p) :
    IntegrableOn (fun r ↦ y.timeDeriv r (y.value r)) (Ioo (0 : ℝ) T) := by
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    holderTriple_conj_ennreal hp
  exact memLp_one_iff_integrable.1
    ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).memLp_of_bilin 1
      (Lp.memLp y.timeDeriv) (Lp.memLp y.value))

variable [CompleteSpace V] [CompleteSpace H]

/-- **Continuous embedding `W_p^1(0, T; V) ↪ C([0, T]; H)`**: for `1 < p` and `0 < T`, every
`y ∈ W_p^1(0, T; V)` admits a unique continuous representative `yC ∈ C([0, T]; H)` agreeing a.e.
on `(0, T)` with `ι ∘ y.value`. -/
theorem Wp1Evolution.existsUnique_continuousMap (hT : 0 < T) (hp : 1 < p)
    (y : Wp1Evolution ι T p) :
    ∃! yC : C(Icc (0 : ℝ) T, H),
      (fun t ↦ ι (y.value t)) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
        fun t ↦ yC (projIcc 0 T hT.le t) := by
  obtain ⟨w, hw, hae⟩ := exists_continuousOn_ae_eq_of_gelfandDual_Lp hT hp y.hasWeakDeriv
    (Lp.memLp y.value) (Lp.memLp y.timeDeriv)
  let yC : C(Icc (0 : ℝ) T, H) :=
    ⟨fun t ↦ w t.1, hw.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  have hyC_ae : (fun t ↦ ι (y.value t)) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ yC (projIcc 0 T hT.le t) := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht htIoo
    simpa only [yC, ContinuousMap.coe_mk, projIcc_of_mem hT.le (Ioo_subset_Icc_self htIoo)] using ht
  refine ⟨yC, hyC_ae, fun z hz ↦ ?_⟩
  have hae' : (fun t ↦ z (projIcc 0 T hT.le t)) =ᵐ[volume.restrict (Icc (0 : ℝ) T)]
      fun t ↦ yC (projIcc 0 T hT.le t) := by
    rw [← restrict_Ioo_eq_restrict_Icc]; exact hz.symm.trans hyC_ae
  have heq := Measure.eqOn_Icc_of_ae_eq volume hT.ne hae'
    (z.continuous.comp continuous_projIcc).continuousOn
    (yC.continuous.comp continuous_projIcc).continuousOn
  ext t; simpa only [projIcc_of_mem hT.le t.2] using heq t.2

/-- The canonical continuous `H`-valued trace `yC ∈ C([0, T]; H)` of `y ∈ W_p^1(0, T; V)`. -/
def Wp1Evolution.toContinuousMap (hT : 0 < T) (hp : 1 < p)
    (y : Wp1Evolution ι T p) : C(Icc (0 : ℝ) T, H) :=
  (y.existsUnique_continuousMap hT hp).choose

/-- The canonical trace `y.toContinuousMap hT hp` agrees a.e. on `(0, T)` with `ι ∘ y.value`. -/
theorem Wp1Evolution.value_ae_eq_toContinuousMap (hT : 0 < T) (hp : 1 < p)
    (y : Wp1Evolution ι T p) :
    (fun t ↦ ι (y.value t)) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ y.toContinuousMap hT hp (projIcc 0 T hT.le t) :=
  (y.existsUnique_continuousMap hT hp).choose_spec.1

/-- A map `w ∈ C([0, T]; H)` equals `y.toContinuousMap hT hp` iff it agrees a.e. with `ι ∘ y`. -/
theorem Wp1Evolution.toContinuousMap_eq_iff (hT : 0 < T) (hp : 1 < p)
    (y : Wp1Evolution ι T p) (w : C(Icc (0 : ℝ) T, H)) :
    y.toContinuousMap hT hp = w ↔
      (fun t ↦ ι (y.value t)) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
        fun t ↦ w (projIcc 0 T hT.le t) :=
  ⟨fun h ↦ h ▸ y.value_ae_eq_toContinuousMap hT hp,
    fun h ↦ ((y.existsUnique_continuousMap hT hp).choose_spec.2 w h).symm⟩

/-- Injectivity of `Wp1Evolution.toContinuousMap` when `ι : V →L[ℝ] H` is injective. -/
theorem Wp1Evolution.toContinuousMap_injective (hT : 0 < T) (hp : 1 < p)
    (hι : Function.Injective ι) :
    Function.Injective (Wp1Evolution.toContinuousMap (ι := ι) hT hp) := fun y₁ y₂ h ↦
  Wp1Evolution.ext <| Lp.ext <| ((y₁.value_ae_eq_toContinuousMap hT hp).trans
    (h ▸ y₂.value_ae_eq_toContinuousMap hT hp).symm).mono fun _ ht ↦ hι ht

/-- Linearity of `Wp1Evolution.toContinuousMap` with respect to `Wp1Evolution.sub`. -/
theorem Wp1Evolution.toContinuousMap_sub (hT : 0 < T) (hp : 1 < p)
    (y₁ y₂ : Wp1Evolution ι T p) :
    (y₁.sub y₂).toContinuousMap hT hp = y₁.toContinuousMap hT hp - y₂.toContinuousMap hT hp := by
  rw [Wp1Evolution.toContinuousMap_eq_iff]
  filter_upwards [y₁.value_ae_eq_toContinuousMap hT hp, y₂.value_ae_eq_toContinuousMap hT hp,
    Lp.coeFn_sub y₁.value y₂.value] with t ht₁ ht₂ hsub
  simp only [Wp1Evolution.sub_value, hsub, Pi.sub_apply, map_sub, ContinuousMap.sub_apply, ht₁, ht₂]

/-- **Energy identity**: for `y ∈ W_p^1(0, T; V)` (`1 < p`, `0 < T`) and all
`s, t ∈ [0, T]`, `‖y(t)‖_H² - ‖y(s)‖_H² = 2 ∫_s^t ⟨y'(r), y(r)⟩ dr`. -/
theorem Wp1Evolution.norm_sq_sub_norm_sq_eq_integral (hT : 0 < T) (hp : 1 < p)
    (y : Wp1Evolution ι T p) (s t : Icc (0 : ℝ) T) :
    ‖y.toContinuousMap hT hp t‖ ^ 2 - ‖y.toContinuousMap hT hp s‖ ^ 2 =
      2 * ∫ r in (s : ℝ)..(t : ℝ), y.timeDeriv r (y.value r) := by
  rw [← intervalIntegral.integral_const_mul]
  simpa only [Function.comp_apply, Pi.pow_apply, projIcc_of_mem hT.le t.2,
    projIcc_of_mem hT.le s.2] using
    ((hasWeakLineDerivOn_norm_sq_of_gelfandDual_Lp hp y.hasWeakDeriv
      (Lp.memLp y.value) (Lp.memLp y.timeDeriv)).integral_eq_sub
      ((y.integrableOn_timeDeriv_apply_value hp).const_mul 2)
      (((y.toContinuousMap hT hp).continuous.comp continuous_projIcc).continuousOn.norm.pow 2)
      ((y.value_ae_eq_toContinuousMap hT hp).fun_comp fun z ↦ ‖z‖ ^ 2) s.2 t.2).symm

/-- **Difference energy identity (`\label{8I_dy}` for `y₁ - y₂`)**: for `y₁, y₂ ∈ W_p^1(0, T; V)`
(`1 < p`, `0 < T`) and `s, t ∈ [0, T]`,
`‖y₁(t) - y₂(t)‖_H² - ‖y₁(s) - y₂(s)‖_H² = 2 ∫_s^t ⟨y₁'(r) - y₂'(r), y₁(r) - y₂(r)⟩ dr`. -/
theorem Wp1Evolution.norm_sq_sub_norm_sq_eq_integral_diff (hT : 0 < T) (hp : 1 < p)
    (y₁ y₂ : Wp1Evolution ι T p) (s t : Icc (0 : ℝ) T) :
    ‖y₁.toContinuousMap hT hp t - y₂.toContinuousMap hT hp t‖ ^ 2 -
      ‖y₁.toContinuousMap hT hp s - y₂.toContinuousMap hT hp s‖ ^ 2 =
      2 * ∫ r in (s : ℝ)..(t : ℝ),
        (y₁.timeDeriv r - y₂.timeDeriv r) (y₁.value r - y₂.value r) := by
  have hdiff := (y₁.sub y₂).norm_sq_sub_norm_sq_eq_integral hT hp s t
  rw [Wp1Evolution.toContinuousMap_sub] at hdiff
  refine hdiff.trans (congrArg (2 * ·) (intervalIntegral.integral_congr_ae_restrict ?_))
  refine ae_restrict_of_ae_restrict_of_subset
    (uIoc_subset_uIcc.trans (ordConnected_Icc.uIcc_subset s.2 t.2)) ?_
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [Lp.coeFn_sub y₁.timeDeriv y₂.timeDeriv, Lp.coeFn_sub y₁.value y₂.value]
    with r hd hv
  simp only [Wp1Evolution.sub_timeDeriv, Wp1Evolution.sub_value, hd, hv, Pi.sub_apply]

end Wp1EvolutionAPI
end Wp1GelfandTriple

/-! ### Part 2: Propositions 1 and 2 (Weak Norm LSC & Aubin Compactness) -/

section Propositions1And2

/-- **Proposition 1 (weak sequential lower semicontinuity of the norm)**: if `v_k ⇀ v₀` weakly in
a real normed space `Y`, then `‖v₀‖ ≤ liminf_{k → ∞} ‖v_k‖`. -/
theorem norm_le_liminf_of_tendsto_toWeakSpace {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {v : ℕ → Y} {v₀ : Y}
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ Y (v k)) atTop (𝓝 (toWeakSpace ℝ Y v₀))) :
    ‖v₀‖ ≤ liminf (fun k ↦ ‖v k‖) atTop :=
  TauCeti.norm_le_liminf_of_tendsto_toWeakSpace hlim

/-- **Proposition 1 (weak-$*$ sequential lower semicontinuity of the dual norm)**: if `φ_k ⇀* φ₀`
weak-$*$ in `StrongDual ℝ Y` for a real Banach space `Y`, then `‖φ₀‖ ≤ liminf_{k → ∞} ‖φ_k‖`. -/
theorem norm_le_liminf_of_tendsto_toWeakDual {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {φ : ℕ → StrongDual ℝ Y} {φ₀ : StrongDual ℝ Y}
    (hlim : Tendsto (fun k ↦ StrongDual.toWeakDual (φ k)) atTop (𝓝 (StrongDual.toWeakDual φ₀))) :
    ‖φ₀‖ ≤ liminf (fun k ↦ ‖φ k‖) atTop := by
  have heval (y : Y) : Tendsto (fun k ↦ φ k y) atTop (𝓝 (φ₀ y)) :=
    (WeakDual.eval_continuous (𝕜 := ℝ) y).continuousAt.tendsto.comp hlim
  obtain ⟨C', hC'⟩ := banach_steinhaus fun y ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((heval y).norm.eventually_le_const (lt_add_one ‖φ₀ y‖))
    refine ⟨max (‖φ₀ y‖ + 1) ((Finset.range (N + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ fun k ↦ ‖φ k y‖), fun k ↦ ?_⟩
    rcases le_or_gt N k with hNk | hkN
    · exact (hN k hNk).trans (le_max_left _ _)
    · exact (Finset.le_sup' (f := fun k ↦ ‖φ k y‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hkN))).trans (le_max_right _ _)
  have hliminf_nn : 0 ≤ liminf (fun k ↦ ‖φ k‖) atTop :=
    le_liminf_of_le (isCoboundedUnder_ge_of_le atTop hC')
      (Eventually.of_forall fun k ↦ norm_nonneg (φ k))
  refine ContinuousLinearMap.opNorm_le_bound _ hliminf_nn fun y ↦ ?_
  rcases (norm_nonneg y).eq_or_lt with hy0 | hy_pos
  · simp [norm_eq_zero.mp hy0.symm]
  · let u : Y := ‖y‖⁻¹ • y
    have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hy_pos.ne']
    have hle_u : ‖φ₀ u‖ ≤ liminf (fun k ↦ ‖φ k‖) atTop := by
      rw [← (heval u).norm.liminf_eq]
      refine liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)
        ⟨0, eventually_map.mpr (Eventually.of_forall fun k ↦ norm_nonneg (φ k u))⟩
        (isCoboundedUnder_ge_of_le atTop hC')
      simpa only [hu_norm, mul_one] using (φ k).le_opNorm u
    have hφ₀u : ‖φ₀ u‖ = ‖y‖⁻¹ * ‖φ₀ y‖ := by simp [u, map_smul]
    rw [hφ₀u] at hle_u
    exact ((inv_mul_le_iff₀ hy_pos).mp hle_u).trans_eq (mul_comm _ _)

private lemma holder_of_hasWeakLineDerivOn_Lp {B₂ : Type*}
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    {r T : ℝ} (hr : 1 < r) (hT : 0 < T)
    {g : ℝ → B₂} {v : Lp B₂ (ENNReal.ofReal r) (volume.restrict (Ioo 0 T))}
    {w : C(Icc (0 : ℝ) T, B₂)} {B₁_bound : ℝ} (hB₁ : ‖v‖ ≤ B₁_bound) (hB₁_nn : 0 ≤ B₁_bound)
    (hw_ae : g =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ w (projIcc 0 T hT.le t))
    (hderiv : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ g v 1)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖w ⟨t, ht⟩ - w ⟨s, hs⟩‖ ≤ |t - s| ^ (1 - 1 / r) * B₁_bound := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr.le
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hftc : w ⟨t, ht⟩ - w ⟨s, hs⟩ = ∫ τ in s..t, (v : ℝ → B₂) τ := by
    simpa only [Function.comp_apply, projIcc_of_mem hT.le hs, projIcc_of_mem hT.le ht] using
      (hderiv.integral_eq_sub ((Lp.memLp v).integrable hr1)
        (w.continuous.comp continuous_projIcc).continuousOn hw_ae hs ht).symm
  rw [hftc]
  have huIoc_sub : uIoc s t ⊆ Icc 0 T := uIoc_subset_uIcc.trans (ordConnected_Icc.uIcc_subset hs ht)
  have : IsFiniteMeasure (volume.restrict (uIoc s t)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hv_uIoc : MemLp (v : ℝ → B₂) (ENNReal.ofReal r) (volume.restrict (uIoc s t)) := by
    have hv_Icc : MemLp (v : ℝ → B₂) (ENNReal.ofReal r) (volume.restrict (Icc 0 T)) := by
      rw [← restrict_Ioo_eq_restrict_Icc]; exact Lp.memLp v
    simpa [Measure.restrict_restrict_of_subset huIoc_sub] using hv_Icc.restrict (uIoc s t)
  have hvol : volume.real (uIoc s t) = |t - s| := by
    rw [uIoc, Real.volume_real_Ioc_of_le inf_le_sup]
    rcases le_total s t with h | h
    · rw [sup_eq_right.2 h, inf_eq_left.2 h, abs_of_nonneg (sub_nonneg.2 h)]
    · rw [sup_eq_left.2 h, inf_eq_right.2 h, abs_of_nonpos (sub_nonpos.2 h), neg_sub]
  have hnorm_le : eLpNorm (v : ℝ → B₂) (ENNReal.ofReal r) (volume.restrict (uIoc s t)) ≤
      ENNReal.ofReal B₁_bound :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono huIoc_sub le_rfl)).trans <| by
      rw [← restrict_Ioo_eq_restrict_Icc]
      have h1 := ENNReal.ofReal_le_ofReal hB₁
      rwa [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top v)] at h1
  refine norm_integral_le_integral_norm_uIoc.trans ((hv_uIoc.integral_norm_le_mul_eLpNorm hr1).trans
    ?_)
  rw [← ENNReal.toReal_rpow, ← measureReal_def, measureReal_restrict_apply_univ, hvol,
    ENNReal.toReal_ofReal hr0.le]
  gcongr
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm_le).trans_eq (ENNReal.toReal_ofReal hB₁_nn)

private lemma cauchySeq_continuousMap_of_cauchySeq_Lp {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [CompleteSpace B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [CompleteSpace B₂]
    {q r T B₁_bound : ℝ} (hq : 1 < q) (hr : 1 < r) (hT : 0 < T) (hB₁_nn : 0 ≤ B₁_bound)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q)] {ι₂ : B₁ →L[ℝ] B₂}
    {z : ℕ → Lp B₁ (ENNReal.ofReal q) (volume.restrict (Ioo 0 T))}
    {w : ℕ → C(Icc (0 : ℝ) T, B₂)} (hz_cauchy : CauchySeq z)
    (hw_ae : ∀ k, (fun t ↦ ι₂ (z k t)) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ w k (projIcc 0 T hT.le t))
    (hw_holder : ∀ k {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T),
      ‖w k ⟨t, ht⟩ - w k ⟨s, hs⟩‖ ≤ |t - s| ^ (1 - 1 / r) * B₁_bound) :
    CauchySeq w := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hr0 : 0 < r := zero_lt_one.trans hr
  let αr : ℝ := 1 - 1 / r; let αq : ℝ := 1 - 1 / q
  have hαr_pos : 0 < αr := sub_pos.mpr ((div_lt_one hr0).mpr hr)
  have hαq_nn : 0 ≤ αq := sub_nonneg.mpr ((div_le_one hq0).mpr hq.le)
  rw [Metric.cauchySeq_iff]; intro ε hε
  let δ₀ : ℝ := (ε / (4 * (B₁_bound + 1))) ^ (1 / αr)
  let δ : ℝ := min (T / 2) δ₀
  have hδ_pos : 0 < δ := lt_min (half_pos hT) (Real.rpow_pos_of_pos (div_pos hε (by positivity)) _)
  have hδ_rpow : δ ^ αr * B₁_bound < ε / 4 := by
    have h1 : δ ^ αr ≤ ε / (4 * (B₁_bound + 1)) := by
      refine (Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hαr_pos.le).trans_eq ?_
      dsimp only [δ₀]; rw [← Real.rpow_mul (div_nonneg hε.le (by positivity)),
        one_div_mul_cancel hαr_pos.ne', Real.rpow_one]
    calc δ ^ αr * B₁_bound ≤ (ε / (4 * (B₁_bound + 1))) * B₁_bound := by gcongr
      _ < (ε / (4 * (B₁_bound + 1))) * (B₁_bound + 1) := by gcongr; linarith
      _ = ε / 4 := by field_simp [(by positivity : 4 * (B₁_bound + 1) ≠ 0)]
  let C_int : ℝ := δ⁻¹ * ‖ι₂‖ * T ^ αq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hz_cauchy (ε / (2 * (C_int + 1))) (by positivity)
  refine ⟨N, fun k hk m hm ↦ (ContinuousMap.dist_lt_iff hε).2 fun t ↦ ?_⟩
  let a_t : ℝ := if t.1 ≤ T / 2 then t.1 else t.1 - δ
  let b_t : ℝ := a_t + δ
  have hsub_Icc : Icc a_t b_t ⊆ Icc 0 T := Icc_subset_Icc
    (by
      dsimp only [a_t]; split_ifs
      · exact t.2.1
      · linarith [min_le_left (T / 2) δ₀])
    (by
      dsimp only [b_t, a_t]; split_ifs
      · linarith [min_le_left (T / 2) δ₀]
      · linarith [t.2.2])
  have ht_mem : t.1 ∈ Icc a_t b_t := by
    dsimp only [b_t, a_t]; split_ifs
    · exact ⟨le_rfl, le_add_of_nonneg_right hδ_pos.le⟩
    · exact ⟨sub_le_self _ hδ_pos.le, by linarith⟩
  have hvol_cell : volume.real (Icc a_t b_t) = δ := by
    rw [Real.volume_real_Icc_of_le (le_add_of_nonneg_right hδ_pos.le)]; ring
  have hfin_cell : volume (Icc a_t b_t) ≠ ⊤ := measure_Icc_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Icc a_t b_t)) := isFiniteMeasure_restrict.2 hfin_cell
  let avg (n : ℕ) : B₂ := δ⁻¹ • ∫ s in Icc a_t b_t, w n (projIcc 0 T hT.le s)
  have havg_err (n : ℕ) : ‖w n t - avg n‖ < ε / 4 := by
    have hint_w : IntegrableOn (fun s ↦ w n (projIcc 0 T hT.le s)) (Icc a_t b_t) volume :=
      ((w n).continuous.comp continuous_projIcc).integrableOn_Icc
    have hconst : w n t = δ⁻¹ • ∫ _ in Icc a_t b_t, w n t := by
      rw [setIntegral_const, hvol_cell, inv_smul_smul₀ hδ_pos.ne']
    dsimp only [avg]; nth_rw 1 [hconst]
    rw [← smul_sub, ← integral_sub (integrableOn_const hfin_cell) hint_w,
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ_pos]
    have hpt (s : ℝ) (hs : s ∈ Icc a_t b_t) :
        ‖w n t - w n (projIcc 0 T hT.le s)‖ ≤ δ ^ αr * B₁_bound := by
      rw [projIcc_of_mem hT.le (hsub_Icc hs)]
      have hdist_le : |t.1 - s| ≤ δ := abs_le.2
        ⟨by dsimp only [b_t] at hs; linarith [hs.2, ht_mem.1], by linarith [hs.1, ht_mem.2]⟩
      exact (hw_holder n (hsub_Icc hs) t.2).trans
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hdist_le hαr_pos.le) hB₁_nn)
    have hmono := setIntegral_mono_on ((integrableOn_const hfin_cell).sub hint_w).norm
      (integrableOn_const hfin_cell) measurableSet_Icc hpt
    calc δ⁻¹ * ‖∫ s in Icc a_t b_t, (w n t - w n (projIcc 0 T hT.le s))‖
        ≤ δ⁻¹ * ∫ _ in Icc a_t b_t, (δ ^ αr * B₁_bound) := mul_le_mul_of_nonneg_left
          ((MeasureTheory.norm_integral_le_integral_norm _).trans hmono) (inv_nonneg.mpr hδ_pos.le)
      _ = δ ^ αr * B₁_bound := by
          rw [setIntegral_const, hvol_cell, smul_eq_mul, inv_mul_cancel_left₀ hδ_pos.ne']
      _ < ε / 4 := hδ_rpow
  have havg_diff : ‖avg k - avg m‖ < ε / 2 := by
    let diffLp := z k - z m
    have hdiff_cell : MemLp (diffLp : ℝ → B₁) (ENNReal.ofReal q) (volume.restrict (Icc a_t b_t)) :=
      by
        have hIcc : MemLp (diffLp : ℝ → B₁) (ENNReal.ofReal q) (volume.restrict (Icc 0 T)) := by
          rw [← restrict_Ioo_eq_restrict_Icc]; exact Lp.memLp diffLp
        simpa [Measure.restrict_restrict_of_subset hsub_Icc] using hIcc.restrict (Icc a_t b_t)
    have hae_cell (n : ℕ) : (fun s ↦ w n (projIcc 0 T hT.le s)) =ᵐ[volume.restrict (Icc a_t b_t)]
        fun s ↦ ι₂ (z n s) := ae_restrict_of_ae_restrict_of_subset hsub_Icc <| by
      rw [← restrict_Ioo_eq_restrict_Icc]; exact (hw_ae n).symm
    have hae_sub : (fun s ↦ ι₂ (z k s) - ι₂ (z m s)) =ᵐ[volume.restrict (Icc a_t b_t)]
        fun s ↦ ι₂ (diffLp s) :=
      (ae_restrict_of_ae_restrict_of_subset hsub_Icc <| by
        rw [← restrict_Ioo_eq_restrict_Icc]; exact Lp.coeFn_sub (z k) (z m)).mono fun s hs ↦ by
        dsimp only; rw [hs, Pi.sub_apply, map_sub]
    have hint_k : IntegrableOn (fun s ↦ ι₂ (z k s)) (Icc a_t b_t) volume :=
      (((w k).continuous.comp continuous_projIcc).integrableOn_Icc).congr_fun_ae (hae_cell k)
    have hint_m : IntegrableOn (fun s ↦ ι₂ (z m s)) (Icc a_t b_t) volume :=
      (((w m).continuous.comp continuous_projIcc).integrableOn_Icc).congr_fun_ae (hae_cell m)
    dsimp only [avg]
    rw [integral_congr_ae (hae_cell k), integral_congr_ae (hae_cell m), ← smul_sub,
      ← integral_sub hint_k hint_m, integral_congr_ae hae_sub,
      ι₂.integral_comp_comm (hdiff_cell.integrable Fact.out),
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ_pos]
    have hnorm_diff_le : eLpNorm (diffLp : ℝ → B₁) (ENNReal.ofReal q)
        (volume.restrict (Icc a_t b_t)) ≤ ENNReal.ofReal ‖diffLp‖ :=
      (eLpNorm_mono_measure _ (Measure.restrict_mono hsub_Icc le_rfl)).trans_eq <| by
        rw [← restrict_Ioo_eq_restrict_Icc, Lp.norm_def,
          ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    have hint_bound : ∫ s in Icc a_t b_t, ‖diffLp s‖ ≤ ‖diffLp‖ * T ^ αq := by
      refine (hdiff_cell.integral_norm_le_mul_eLpNorm Fact.out).trans ?_
      rw [← ENNReal.toReal_rpow, ← measureReal_def, measureReal_restrict_apply_univ, hvol_cell,
        ENNReal.toReal_ofReal hq0.le, mul_comm]
      have h1 : (eLpNorm (diffLp : ℝ → B₁) (ENNReal.ofReal q)
          (volume.restrict (Icc a_t b_t))).toReal ≤ ‖diffLp‖ :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm_diff_le).trans_eq
          (ENNReal.toReal_ofReal (norm_nonneg _))
      have hδT : δ ≤ T := (min_le_left (T / 2) δ₀).trans (by linarith)
      gcongr
    have hd_lt : ‖diffLp‖ < ε / (2 * (C_int + 1)) := by
      simpa only [diffLp, dist_eq_norm] using hN k hk m hm
    calc δ⁻¹ * ‖ι₂ (∫ s in Icc a_t b_t, diffLp s)‖
        ≤ δ⁻¹ * (‖ι₂‖ * (‖diffLp‖ * T ^ αq)) := mul_le_mul_of_nonneg_left
          ((ι₂.le_opNorm _).trans (mul_le_mul_of_nonneg_left
            ((MeasureTheory.norm_integral_le_integral_norm _).trans hint_bound) (norm_nonneg _)))
          (inv_nonneg.mpr hδ_pos.le)
      _ = C_int * ‖diffLp‖ := by dsimp only [C_int]; ring
      _ ≤ C_int * (ε / (2 * (C_int + 1))) := mul_le_mul_of_nonneg_left hd_lt.le (by positivity)
      _ < (C_int + 1) * (ε / (2 * (C_int + 1))) := by gcongr; linarith
      _ = ε / 2 := by
          have hC1 : C_int + 1 ≠ 0 := by positivity
          field_simp [hC1]
  calc dist (w k t) (w m t)
      ≤ dist (w k t) (avg k) + dist (avg k) (avg m) + dist (avg m) (w m t) :=
        dist_triangle4 _ _ _ _
    _ < ε / 4 + ε / 2 + ε / 4 := by
        rw [dist_eq_norm, dist_eq_norm, dist_comm, dist_eq_norm]
        linarith [havg_err k, havg_err m]
    _ = ε := by ring

/-- **Proposition 2 (Aubin compactness theorem)**: for `1 < q < ∞`, `1 < r < ∞`, a compact
operator `ι₁ : B₀ →L[ℝ] B₁`, and an injective operator `ι₂ : B₁ →L[ℝ] B₂`, any sequence `(u_n)`
bounded in `L^q(0, T; B₀)` whose continuous `B₂`-representatives `(w_n)` have weak derivatives
`(v_n)` bounded in `L^r(0, T; B₂)` admits a subsequence `(u_{φ(k)})` such that `ι₁ ∘ u_{φ(k)}`
converges strongly in `L^q(0, T; B₁)` to `u_lim`, `w_{φ(k)}` converges uniformly in `C([0, T]; B₂)`
to `w_lim`, and `ι₂ (u_lim t) = w_lim t` for a.e. `t ∈ (0, T)`. -/
theorem exists_subseq_tendsto_compLp_and_continuous_of_hasWeakLineDerivOn
    {B₀ B₁ B₂ : Type*}
    [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [CompleteSpace B₀]
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [CompleteSpace B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [CompleteSpace B₂]
    {q r T : ℝ} (hq : 1 < q) (hr : 1 < r) (hT : 0 < T)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q)]
    {ι₁ : B₀ →L[ℝ] B₁} (hι₁ : IsCompactOperator ι₁)
    {ι₂ : B₁ →L[ℝ] B₂} (hι₂ : Function.Injective ι₂)
    {u : ℕ → Lp B₀ (ENNReal.ofReal q) (volume.restrict (Ioo 0 T))}
    {v : ℕ → Lp B₂ (ENNReal.ofReal r) (volume.restrict (Ioo 0 T))}
    {w : ℕ → C(Icc (0 : ℝ) T, B₂)}
    {M₀ M₁ : ℝ} (hu_bdd : ∀ n, ‖u n‖ ≤ M₀) (hv_bdd : ∀ n, ‖v n‖ ≤ M₁)
    (hw_ae : ∀ n, (fun t ↦ ι₂ (ι₁ (u n t))) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ w n (projIcc 0 T hT.le t))
    (hderiv : ∀ n, TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ι₂ (ι₁ (u n t))) (v n) 1) :
    ∃ (φ : ℕ → ℕ)
      (u_lim : Lp B₁ (ENNReal.ofReal q) (volume.restrict (Ioo 0 T)))
      (w_lim : C(Icc (0 : ℝ) T, B₂)),
      StrictMono φ ∧
      Tendsto (fun k ↦ ι₁.compLp (u (φ k))) atTop (𝓝 u_lim) ∧
      Tendsto (fun k ↦ w (φ k)) atTop (𝓝 w_lim) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ι₂ (u_lim t) = w_lim (projIcc 0 T hT.le t) := by
  have hr1 : (1 : ℝ≥0∞) < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hr)).mpr hr
  obtain ⟨φ, u_lim, hφ_mono, hu_tendsto⟩ :=
    TauCeti.exists_subseq_tendsto_compLp_of_hasWeakLineDerivOn
      ENNReal.ofReal_ne_top hr1 hι₁ hι₂ hT hu_bdd hv_bdd hderiv
  have hcauchy : CauchySeq (fun k ↦ w (φ k)) :=
    cauchySeq_continuousMap_of_cauchySeq_Lp hq hr hT (le_max_right M₁ 0) (ι₂ := ι₂)
      (z := fun k ↦ ι₁.compLp (u (φ k))) hu_tendsto.cauchySeq
      (fun k ↦ by
        filter_upwards [ι₁.coeFn_compLp (u (φ k)), hw_ae (φ k)] with t ht1 ht2
        rw [ht1, ht2])
      (fun k {_ _} hs ht ↦ holder_of_hasWeakLineDerivOn_Lp hr hT
        ((hv_bdd (φ k)).trans (le_max_left _ _)) (le_max_right M₁ 0)
        (hw_ae (φ k)) (hderiv (φ k)) hs ht)
  obtain ⟨w_lim, hw_tendsto⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨φ, u_lim, w_lim, hφ_mono, hu_tendsto, hw_tendsto, ?_⟩
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hu_tendsto).exists_seq_tendsto_ae
  have hcomp_ae := ae_all_iff.mpr fun m ↦ ι₁.coeFn_compLp (u (φ (ψ m)))
  have hw_sub_ae := ae_all_iff.mpr fun m ↦ hw_ae (φ (ψ m))
  filter_upwards [hψ_ae, hcomp_ae, hw_sub_ae] with t ht hcomp hwt
  exact tendsto_nhds_unique
    (((ι₂.continuous.tendsto (u_lim t)).comp ht).congr fun m ↦ by
      simp only [Function.comp_apply, ContinuousMap.evalCLM_apply, hcomp m, hwt m])
    (((ContinuousMap.evalCLM ℝ (projIcc 0 T hT.le t)).continuous.tendsto w_lim).comp
      (hw_tendsto.comp hψ_mono.tendsto_atTop))

end Propositions1And2

end Papers.arxiv_2105_08249
