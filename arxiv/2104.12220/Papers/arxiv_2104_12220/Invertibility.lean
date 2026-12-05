module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Mas, Dragan Vukotić, "Invertible
   and isometric weighted composition operators", arXiv:2104.12220,
   https://arxiv.org/abs/2104.12220, DOI: https://doi.org/10.1007/s00009-022-02071-w. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12220.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Invertibility and Surjectivity of Weighted Composition Operators (Theorem 1)

This module proves Theorem 1 of Mas and Vukotić:
- **Part (a)**: Under Axioms **(A1)**--**(A4)** on a bounded planar domain
  $\Omega \subset \mathbb{C}$, if a bounded weighted composition operator $W_{F,\varphi}$ is
  surjective (equivalently, invertible) on $X$, then $\varphi$ is an automorphism of $\Omega$, $F$
  does not vanish on $\Omega$, and $W_{F,\varphi}^{-1} = W_{G,\psi}$ where
  $G = 1 / (F \circ \varphi^{-1})$ and $\psi = \varphi^{-1}$.
- **Part (b)**: Assuming all Axioms **(A1)**--**(A5)**, $W_{F,\varphi}$ is invertible on $X$ if and
  only if $\varphi$ is an automorphism of $\Omega$, $F$ does not vanish on $\Omega$, and
  $1/F \in \mathcal{M}(X)$, in which case $F \in \mathcal{M}(X)$ as well and
  $W_{F,\varphi}^{-1} = W_{G,\psi}$.

## Main declarations

- `Papers.arxiv_2104_12220.continuousLinearMap_of_axiomA1`: Closed Graph Theorem consequence of
  Axiom **(A1)**: any linear operator on $X$ whose pointwise values depend continuously on $f$
  is bounded (`X →L[ℂ] X`).
- `Papers.arxiv_2104_12220.surjective_wco_nonvanishing_and_injOn`: under **(A1)**--**(A3)**,
  surjectivity of $W_{F,\varphi}$ implies $F(z) \ne 0$ for all $z \in \Omega$ and $\varphi$ is
  injective on $\Omega$.
- `Papers.arxiv_2104_12220.not_analyticOn_fractional_power_branch`: non-analyticity on $\Omega$
  of any non-integer positive power branch $(z - \omega)^\alpha$ around $\omega \in \Omega$.
- `Papers.arxiv_2104_12220.surjective_wco_isDomainAutomorphism`: under **(A1)**--**(A4)** on a
  bounded planar domain $\Omega$, surjectivity of $W_{F,\varphi}$ forces $\varphi$ to be a
  biholomorphic automorphism of $\Omega$.
- `Papers.arxiv_2104_12220.invertible_wco_part_a`,
  `Papers.arxiv_2104_12220.surjective_wco_iff_isUnit`: Theorem 1(a).
- `Papers.arxiv_2104_12220.invertible_wco_iff`,
  `Papers.arxiv_2104_12220.multiplier_self_of_invertible_wco`: Theorem 1(b).

## Source correspondence

In `main.tex`:
- Section 2.1 (`\label{subsec-axioms}`, line 146): `continuousLinearMap_of_axiomA1`.
- Section 2.3 (`\label{subsec-invert}`, lines
  337--386): `surjective_wco_nonvanishing_and_injOn`, `surjective_wco_bijective`,
  `not_analyticOn_fractional_power_branch`, `surjective_wco_isDomainAutomorphism`,
  `invertible_wco_part_a`, `surjective_wco_iff_isUnit`, `invertible_wco_iff`,
  `multiplier_self_of_invertible_wco`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_12220

open Complex Filter Metric Set Topology

section ClosedGraph

variable {Ω : Set ℂ} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [FunLike X ℂ ℂ]
  [IsAnalyticFunctionSpace Ω X]

/-- Closed Graph Theorem under Axiom **(A1)**: any $\mathbb{C}$-linear map
$S : X \toₗ[\mathbb{C}] X$ whose evaluation at each $z \in \Omega$ is continuous is bounded
(`X →L[ℂ] X`). -/
noncomputable def continuousLinearMap_of_axiomA1 (hA1 : SatisfiesAxiomA1 Ω X)
    (S : X →ₗ[ℂ] X) (hS : ∀ z ∈ Ω, Continuous fun f : X ↦ S f z) : X →L[ℂ] X :=
  ContinuousLinearMap.ofSeqClosedGraph fun u x y hux huy ↦ by
    apply IsAnalyticFunctionSpace.ext_on (Ω := Ω)
    intro z hz
    have hy1 : Tendsto (fun n ↦ S (u n) z) atTop (𝓝 (y z)) :=
      ((satisfiesAxiomA1_iff.mp hA1 z hz).continuousAt).tendsto.comp huy
    have hy2 : Tendsto (fun n ↦ S (u n) z) atTop (𝓝 (S x z)) :=
      ((hS z hz).continuousAt).tendsto.comp hux
    exact tendsto_nhds_unique hy1 hy2

/-- Underlying linear map of `continuousLinearMap_of_axiomA1`. -/
@[simp]
lemma continuousLinearMap_of_axiomA1_apply (hA1 : SatisfiesAxiomA1 Ω X)
    (S : X →ₗ[ℂ] X) (hS : ∀ z ∈ Ω, Continuous fun f : X ↦ S f z) (f : X) :
    continuousLinearMap_of_axiomA1 hA1 S hS f = S f := by
  simp [continuousLinearMap_of_axiomA1]

end ClosedGraph

section PartA

variable {Ω : Set ℂ} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [FunLike X ℂ ℂ]
  [IsAnalyticFunctionSpace Ω X]

omit [CompleteSpace X] [IsAnalyticFunctionSpace Ω X] in
/-- Under Axioms **(A1)**--**(A3)**, if $W_{F,\varphi}$ is surjective on $X$, then $F$ does not
vanish on $\Omega$ and $\varphi$ is injective on $\Omega$. -/
theorem surjective_wco_nonvanishing_and_injOn
    (hA2 : SatisfiesAxiomA2 Ω X) (hA3 : SatisfiesAxiomA3 Ω X)
    {F φ : ℂ → ℂ} {T : X →L[ℂ] X} (hT : IsWeightedCompositionOp Ω X F φ T)
    (hSurj : Function.Surjective T) :
    (∀ z ∈ Ω, F z ≠ 0) ∧ InjOn φ Ω := by
  obtain ⟨_, _, hφ_maps, hTeval⟩ := isWeightedCompositionOp_iff.mp hT
  obtain ⟨f₁, hf₁⟩ := hSurj (unitElement hA2)
  have hF_ne : ∀ z ∈ Ω, F z ≠ 0 := by
    intro z hz hFz
    have h1 : (T f₁) z = unitElement hA2 z := congrArg (fun g : X ↦ g z) hf₁
    rw [hTeval f₁ hz, unitElement_apply_of_mem hA2 hz, hFz, zero_mul] at h1
    exact zero_ne_one h1
  let gχ : X := shiftElement hA3 (T (unitElement hA2))
  obtain ⟨fχ, hfχ⟩ := hSurj gχ
  have hleft : ∀ z ∈ Ω, fχ (φ z) = z := by
    intro z hz
    have heq : (T fχ) z = gχ z := congrArg (fun g : X ↦ g z) hfχ
    rw [hTeval fχ hz, shiftElement_apply_of_mem hA3 _ hz,
      hTeval (unitElement hA2) hz, unitElement_apply_of_mem hA2 (hφ_maps hz), mul_one] at heq
    exact mul_left_cancel₀ (hF_ne z hz) (heq.trans (mul_comm z (F z)))
  refine ⟨hF_ne, fun a ha b hb hab ↦ ?_⟩
  rw [← hleft a ha, hab, hleft b hb]

/-- Under Axioms **(A1)**--**(A3)** on a planar domain $\Omega$, any surjective weighted
composition operator $W_{F,\varphi}$ is bijective, hence invertible (`IsUnit T`). -/
theorem surjective_wco_bijective (hΩ : IsPlanarDomain Ω)
    (hA2 : SatisfiesAxiomA2 Ω X) (hA3 : SatisfiesAxiomA3 Ω X)
    {F φ : ℂ → ℂ} {T : X →L[ℂ] X} (hT : IsWeightedCompositionOp Ω X F φ T)
    (hSurj : Function.Surjective T) :
    Function.Bijective T := by
  obtain ⟨hΩ_open, hΩ_conn⟩ := isPlanarDomain_iff.mp hΩ
  obtain ⟨_, hφ_diff, hφ_maps, hTeval⟩ := isWeightedCompositionOp_iff.mp hT
  refine ⟨?_, hSurj⟩
  obtain ⟨hF_ne, hinj⟩ := surjective_wco_nonvanishing_and_injOn hA2 hA3 hT hSurj
  rw [injective_iff_map_eq_zero]
  intro f hf
  apply IsAnalyticFunctionSpace.ext_on (Ω := Ω)
  have hV_open : IsOpen (φ '' Ω) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn hΩ_open hφ_diff hinj
  obtain ⟨z₀, hz₀⟩ := hΩ_conn.1
  have h_eqOn_V : EqOn (f : ℂ → ℂ) (fun _ ↦ (0 : ℂ)) (φ '' Ω) := by
    rintro _ ⟨z, hz, rfl⟩
    have h0 : (T f) z = (0 : X) z := congrArg (fun g : X ↦ g z) hf
    rw [hTeval f hz, zero_apply_of_mem (Ω := Ω) hz] at h0
    exact (mul_eq_zero.mp h0).resolve_left (hF_ne z hz)
  have h_ev : (f : ℂ → ℂ) =ᶠ[𝓝 (φ z₀)] (fun _ ↦ (0 : ℂ)) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨φ '' Ω, hV_open.mem_nhds (mem_image_of_mem φ hz₀), h_eqOn_V⟩
  have h_zero : EqOn (f : ℂ → ℂ) (fun _ ↦ (0 : ℂ)) Ω :=
    (IsAnalyticFunctionSpace.holomorphic f).analyticOnNhd hΩ_open
      |>.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hΩ_conn.2
        (hφ_maps hz₀) h_ev
  intro z hz
  rw [h_zero hz, zero_apply_of_mem (Ω := Ω) hz]

/-- Non-analyticity on $\Omega$ of a non-integer positive power branch $(w - \omega)^\alpha$
around a point $\omega \in \Omega$: no function $f$ holomorphic on a planar domain $\Omega$ can
agree with $\exp(\alpha L(w))$ on a nonempty open subset $V \subseteq \Omega \setminus \{\omega\}$
where $\exp(L(w)) = w - \omega$ and $\alpha > 0$ is not an integer. -/
theorem not_analyticOn_fractional_power_branch (hΩ : IsPlanarDomain Ω)
    {ω : ℂ} (hω : ω ∈ Ω) {V : Set ℂ} (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    (hV_sub : V ⊆ Ω \ {ω}) {L : ℂ → ℂ} (hL_diff : DifferentiableOn ℂ L V)
    (hL_exp : ∀ w ∈ V, Complex.exp (L w) = w - ω)
    {α : ℝ} (hα_nonint : ∀ n : ℕ, α ≠ n)
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f Ω)
    (hf_eq : ∀ w ∈ V, f w = Complex.exp ((α : ℂ) * L w)) :
    False := by
  obtain ⟨hΩ_open, hΩ_conn⟩ := isPlanarDomain_iff.mp hΩ
  have h_ode_V : EqOn (fun w ↦ (w - ω) * deriv f w) (fun w ↦ (α : ℂ) * f w) V := by
    intro w hw
    have hL_at : HasDerivAt L (deriv L w) w :=
      (hL_diff.differentiableAt (hV_open.mem_nhds hw)).hasDerivAt
    have hexp_at : HasDerivAt (Complex.exp ∘ L) (Complex.exp (L w) * deriv L w) w :=
      (Complex.hasDerivAt_exp (L w)).comp w hL_at
    have hev_L : (Complex.exp ∘ L) =ᶠ[𝓝 w] (fun z ↦ z - ω) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_open.mem_nhds hw, hL_exp⟩
    have hsub_at : HasDerivAt (fun z ↦ z - ω) 1 w := (hasDerivAt_id w).sub_const ω
    have h1 : Complex.exp (L w) * deriv L w = 1 :=
      (hexp_at.congr_of_eventuallyEq hev_L.symm).unique hsub_at
    rw [hL_exp w hw] at h1
    have hαL_at : HasDerivAt (fun z ↦ Complex.exp ((α : ℂ) * L z))
        (Complex.exp ((α : ℂ) * L w) * ((α : ℂ) * deriv L w)) w :=
      (Complex.hasDerivAt_exp ((α : ℂ) * L w)).comp w (hL_at.const_mul (α : ℂ))
    have hev_f : f =ᶠ[𝓝 w] (fun z ↦ Complex.exp ((α : ℂ) * L z)) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_open.mem_nhds hw, hf_eq⟩
    have hf_at : HasDerivAt f (Complex.exp ((α : ℂ) * L w) * ((α : ℂ) * deriv L w)) w :=
      hαL_at.congr_of_eventuallyEq hev_f
    dsimp only
    rw [hf_at.deriv, hf_eq w hw]
    calc
      (w - ω) * (Complex.exp ((α : ℂ) * L w) * ((α : ℂ) * deriv L w)) =
          (α : ℂ) * Complex.exp ((α : ℂ) * L w) * ((w - ω) * deriv L w) := by ring
      _ = (α : ℂ) * Complex.exp ((α : ℂ) * L w) := by rw [h1, mul_one]
  have hf_an : AnalyticOnNhd ℂ f Ω := hf_diff.analyticOnNhd hΩ_open
  have hlhs_an : AnalyticOnNhd ℂ (fun w ↦ (w - ω) * deriv f w) Ω :=
    (analyticOnNhd_id.sub analyticOnNhd_const).mul hf_an.deriv
  have hrhs_an : AnalyticOnNhd ℂ (fun w ↦ (α : ℂ) * f w) Ω :=
    analyticOnNhd_const.mul hf_an
  obtain ⟨w₀, hw₀⟩ := hV_ne
  have h_ode_Ω : EqOn (fun w ↦ (w - ω) * deriv f w) (fun w ↦ (α : ℂ) * f w) Ω :=
    hlhs_an.eqOn_of_preconnected_of_eventuallyEq hrhs_an hΩ_conn.2 (hV_sub hw₀).1
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_open.mem_nhds hw₀, h_ode_V⟩)
  have hf_ne_zero : ∃ z ∈ Ω, f z ≠ 0 := by
    refine ⟨w₀, (hV_sub hw₀).1, ?_⟩
    rw [hf_eq w₀ hw₀]
    exact Complex.exp_ne_zero _
  have hord_ne_top : analyticOrderAt f ω ≠ ⊤ := by
    intro htop
    have hev0 : f =ᶠ[𝓝 ω] 0 := analyticOrderAt_eq_top.mp htop
    have hzero : EqOn f 0 Ω :=
      hf_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hΩ_conn.2 hω hev0
    obtain ⟨z, hz, hfz⟩ := hf_ne_zero
    exact hfz (hzero hz)
  obtain ⟨m, hm_ord⟩ := ENat.ne_top_iff_exists.mp hord_ne_top
  obtain ⟨g, hg_an, hg_ne, hg_fac⟩ :=
    (hf_an ω hω).analyticOrderAt_eq_natCast.mp hm_ord.symm
  have hg_fac_mul : f =ᶠ[𝓝 ω] fun z ↦ (z - ω) ^ m * g z := by
    filter_upwards [hg_fac] with z hz
    simpa [smul_eq_mul] using hz
  have h_ode_nhds : ∀ᶠ w in 𝓝 ω,
      (w - ω) * deriv (fun z ↦ (z - ω) ^ m * g z) w =
        (α : ℂ) * ((w - ω) ^ m * g w) := by
    filter_upwards [hΩ_open.mem_nhds hω, hg_fac_mul,
      Filter.EventuallyEq.deriv hg_fac_mul] with w hwΩ hfw hdfw
    have hode := h_ode_Ω hwΩ
    dsimp only at hode
    rw [hdfw, hfw] at hode
    exact hode
  have h_lim : Filter.Tendsto
      (fun w ↦ (m : ℂ) * g w + (w - ω) * deriv g w) (𝓝[≠] ω)
      (𝓝 ((m : ℂ) * g ω + (ω - ω) * deriv g ω)) := by
    have hg_cont : ContinuousAt g ω := hg_an.continuousAt
    have hdg_cont : ContinuousAt (deriv g) ω := hg_an.deriv.continuousAt
    exact (tendsto_const_nhds.mul hg_cont.continuousWithinAt).add
      (((continuous_id.sub continuous_const).continuousWithinAt).mul
        hdg_cont.continuousWithinAt)
  have h_lim_rhs : Filter.Tendsto
      (fun w ↦ (α : ℂ) * g w) (𝓝[≠] ω) (𝓝 ((α : ℂ) * g ω)) :=
    tendsto_const_nhds.mul hg_an.continuousAt.continuousWithinAt
  have h_ev_eq :
      (fun w ↦ (m : ℂ) * g w + (w - ω) * deriv g w) =ᶠ[𝓝[≠] ω]
        (fun w ↦ (α : ℂ) * g w) := by
    have hg_diff_nhds : ∀ᶠ w in 𝓝 ω, DifferentiableAt ℂ g w :=
      hg_an.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds h_ode_nhds,
      nhdsWithin_le_nhds hg_diff_nhds] with w hw_ne hode hg_at
    have hw_sub_ne : w - ω ≠ 0 := sub_ne_zero.mpr hw_ne
    have hprod : HasDerivAt (fun z ↦ (z - ω) ^ m * g z)
        ((m : ℂ) * (w - ω) ^ (m - 1) * g w + (w - ω) ^ m * deriv g w) w := by
      have hp : HasDerivAt (fun z ↦ (z - ω) ^ m)
          ((m : ℂ) * (w - ω) ^ (m - 1) * 1) w :=
        ((hasDerivAt_id w).sub_const ω).pow m
      convert hp.mul hg_at.hasDerivAt using 1
      ring
    rw [hprod.deriv] at hode
    rcases m with _ | m
    · simp only [Nat.cast_zero, zero_mul, pow_zero, one_mul, zero_add] at hode ⊢
      exact hode
    · have hpow : (w - ω) ^ (m + 1) = (w - ω) * (w - ω) ^ m := pow_succ' (w - ω) m
      have hsub_nat : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hsub_nat] at hode
      have hfactor : (w - ω) ^ (m + 1) *
          (((m + 1 : ℕ) : ℂ) * g w + (w - ω) * deriv g w) =
          (w - ω) ^ (m + 1) * ((α : ℂ) * g w) := by
        calc
          (w - ω) ^ (m + 1) * (((m + 1 : ℕ) : ℂ) * g w + (w - ω) * deriv g w) =
              (w - ω) * (((m + 1 : ℕ) : ℂ) * (w - ω) ^ m * g w +
                (w - ω) ^ (m + 1) * deriv g w) := by
                rw [hpow]; ring
          _ = (α : ℂ) * ((w - ω) ^ (m + 1) * g w) := hode
          _ = (w - ω) ^ (m + 1) * ((α : ℂ) * g w) := by ring
      exact mul_left_cancel₀ (pow_ne_zero (m + 1) hw_sub_ne) hfactor
  have heq_at_ω : (m : ℂ) * g ω + (ω - ω) * deriv g ω = (α : ℂ) * g ω :=
    tendsto_nhds_unique (h_lim.congr' h_ev_eq) h_lim_rhs
  simp only [sub_self, zero_mul, add_zero] at heq_at_ω
  have hm_eq_α : (m : ℂ) = (α : ℂ) := mul_right_cancel₀ hg_ne heq_at_ω
  have hreal : (m : ℝ) = α := Complex.ofReal_inj.mp hm_eq_α
  exact hα_nonint m hreal.symm

private lemma finset_sum_apply_of_mem {ι : Type*} (s : Finset ι) (g : ι → X)
    {z : ℂ} (hz : z ∈ Ω) : (∑ k ∈ s, g k) z = ∑ k ∈ s, g k z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact zero_apply_of_mem (Ω := Ω) (X := X) hz
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, add_apply_of_mem _ _ hz, ih, Finset.sum_insert ha]

private noncomputable def binomialWcoElement
    (hA2 : SatisfiesAxiomA2 Ω X) (hA3 : SatisfiesAxiomA3 Ω X)
    (T : X →L[ℂ] X) (ω : ℂ) (n : ℕ) : X :=
  ∑ k ∈ Finset.range (n + 1),
    ((n.choose k : ℂ) * (-ω) ^ (n - k)) • T (monomialElement hA2 hA3 k)

private lemma binomialWcoElement_apply_of_mem
    (hA2 : SatisfiesAxiomA2 Ω X) (hA3 : SatisfiesAxiomA3 Ω X)
    {F φ : ℂ → ℂ} {T : X →L[ℂ] X} (hT : IsWeightedCompositionOp Ω X F φ T)
    (ω : ℂ) (n : ℕ) {z : ℂ} (hz : z ∈ Ω) :
    binomialWcoElement hA2 hA3 T ω n z = F z * (φ z - ω) ^ n := by
  obtain ⟨_, _, hφ_maps, hTeval⟩ := isWeightedCompositionOp_iff.mp hT
  rw [binomialWcoElement, finset_sum_apply_of_mem (Ω := Ω) _ _ hz]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (((n.choose k : ℂ) * (-ω) ^ (n - k)) • T (monomialElement hA2 hA3 k)) z =
        F z * ((φ z) ^ k * (-ω) ^ (n - k) * (n.choose k : ℂ)) := by
    intro k _
    rw [smul_apply_of_mem _ _ hz, hTeval _ hz,
      monomialElement_apply_of_mem hA2 hA3 k (hφ_maps hz)]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow (φ z) (-ω) n, sub_eq_add_neg]

private lemma isBoundedHolomorphicOn_sub_const_of_mapsTo {φ : ℂ → ℂ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hφ_diff : DifferentiableOn ℂ φ Ω)
    (hφ_maps : MapsTo φ Ω Ω) (ω : ℂ) :
    Complex.IsBoundedHolomorphicOn Ω (fun z ↦ φ z - ω) := by
  rw [Complex.isBoundedHolomorphicOn_iff]
  refine ⟨hφ_diff.sub (differentiableOn_const ω), ?_⟩
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall 0
  refine ⟨max R 0 + ‖ω‖, add_nonneg (le_max_right R 0) (norm_nonneg ω), fun z hz ↦ ?_⟩
  have hφz : ‖φ z‖ ≤ max R 0 :=
    (mem_closedBall_zero_iff.mp (hR (hφ_maps hz))).trans (le_max_left R 0)
  calc
    ‖φ z - ω‖ ≤ ‖φ z‖ + ‖ω‖ := norm_sub_le _ _
    _ ≤ max R 0 + ‖ω‖ := add_le_add hφz le_rfl

/-- Under Axioms **(A1)**--**(A4)** on a bounded planar domain $\Omega$, if $W_{F,\varphi}$ is
surjective on $X$, then $\varphi$ is a biholomorphic automorphism of $\Omega$. -/
theorem surjective_wco_isDomainAutomorphism (hΩ : IsBoundedPlanarDomain Ω)
    (hA2 : SatisfiesAxiomA2 Ω X) (hA3 : SatisfiesAxiomA3 Ω X)
    (hA4 : SatisfiesAxiomA4 Ω X)
    {F φ : ℂ → ℂ} {T : X →L[ℂ] X} (hT : IsWeightedCompositionOp Ω X F φ T)
    (hSurj : Function.Surjective T) :
    IsDomainAutomorphism Ω φ := by
  obtain ⟨hΩ_open, hΩ_conn, hΩ_bdd⟩ := isBoundedPlanarDomain_iff.mp hΩ
  obtain ⟨_, hφ_diff, hφ_maps, hTeval⟩ := isWeightedCompositionOp_iff.mp hT
  obtain ⟨hF_ne, hinj⟩ := surjective_wco_nonvanishing_and_injOn hA2 hA3 hT hSurj
  have hsurj_Ω : SurjOn φ Ω Ω := by
    intro ω hω
    by_contra hnot_mem
    have hu_ne : ∀ z ∈ Ω, φ z - ω ≠ 0 := fun z hz hsub ↦
      hnot_mem ⟨z, hz, sub_eq_zero.mp hsub⟩
    have hu_bdd : Complex.IsBoundedHolomorphicOn Ω (fun z ↦ φ z - ω) :=
      isBoundedHolomorphicOn_sub_const_of_mapsTo hΩ_bdd hφ_diff hφ_maps ω
    have hpow_mem : ∀ n : ℕ, 1 ≤ n →
        ∃ fn : X, ∀ z ∈ Ω, fn z = T (unitElement hA2) z * (φ z - ω) ^ n := by
      intro n _
      refine ⟨binomialWcoElement hA2 hA3 T ω n, fun z hz ↦ ?_⟩
      rw [binomialWcoElement_apply_of_mem hA2 hA3 hT ω n hz,
        hTeval _ hz, unitElement_apply_of_mem hA2 (hφ_maps hz), mul_one]
    obtain ⟨α, h, g, hα_pos, hα_nonint, hh_diff, hh_exp, hg_eq⟩ :=
      (satisfiesAxiomA4_iff.mp hA4) (fun z ↦ φ z - ω) hu_bdd hu_ne
        (T (unitElement hA2)) hpow_mem
    obtain ⟨f, hf⟩ := hSurj g
    have hf_comp : ∀ z ∈ Ω, f (φ z) = Complex.exp ((α : ℂ) * h z) := by
      intro z hz
      have heq : (T f) z = g z := congrArg (fun k : X ↦ k z) hf
      rw [hTeval f hz, hg_eq z hz,
        hTeval (unitElement hA2) hz, unitElement_apply_of_mem hA2 (hφ_maps hz), mul_one] at heq
      exact mul_left_cancel₀ (hF_ne z hz) heq
    let V : Set ℂ := φ '' Ω
    have hV_open : IsOpen V :=
      TauCeti.isOpen_image_of_differentiableOn_of_injOn hΩ_open hφ_diff hinj
    have hV_ne : V.Nonempty := hΩ_conn.1.image φ
    have hV_sub : V ⊆ Ω \ {ω} := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨hφ_maps hz, fun hmem ↦ hnot_mem ⟨z, hz, mem_singleton_iff.mp hmem⟩⟩
    let L : ℂ → ℂ := h ∘ Function.invFunOn φ Ω
    have hL_diff : DifferentiableOn ℂ L V :=
      hh_diff.comp (hφ_diff.invFunOn hΩ_open hinj) (by
        rintro _ ⟨z, hz, rfl⟩
        rw [hinj.leftInvOn_invFunOn hz]
        exact hz)
    have hL_exp : ∀ w ∈ V, Complex.exp (L w) = w - ω := by
      rintro _ ⟨z, hz, rfl⟩
      simp only [L, Function.comp_apply, hinj.leftInvOn_invFunOn hz]
      exact hh_exp z hz
    have hf_on_V : ∀ w ∈ V, f w = Complex.exp ((α : ℂ) * L w) := by
      rintro _ ⟨z, hz, rfl⟩
      simp only [L, Function.comp_apply, hinj.leftInvOn_invFunOn hz]
      exact hf_comp z hz
    exact not_analyticOn_fractional_power_branch hΩ.isPlanarDomain hω hV_open hV_ne
      hV_sub hL_diff hL_exp hα_nonint (IsAnalyticFunctionSpace.holomorphic f) hf_on_V
  exact isDomainAutomorphism_of_differentiableOn_bijOn hΩ_open hφ_diff
    ⟨hφ_maps, hinj, hsurj_Ω⟩

/-- **Theorem 1(a)**: under Axioms
**(A1)**--**(A4)** on a bounded planar domain $\Omega$, if a bounded weighted composition operator
$W_{F,\varphi}$ is surjective on $X$, then $\varphi$ is an automorphism of $\Omega$, $F$ does not
vanish in $\Omega$, and $W_{F,\varphi}$ has a bounded inverse $W_{G,\psi} : X \toL[\mathbb{C}] X$
whose symbols are $G = 1 / (F \circ \psi)$ and $\psi = \varphi^{-1}$. -/
theorem invertible_wco_part_a (hΩ : IsBoundedPlanarDomain Ω)
    (hA2 : SatisfiesAxiomA2 Ω X) (hA3 : SatisfiesAxiomA3 Ω X)
    (hA4 : SatisfiesAxiomA4 Ω X)
    {F φ : ℂ → ℂ} {T : X →L[ℂ] X} (hT : IsWeightedCompositionOp Ω X F φ T)
    (hSurj : Function.Surjective T) :
    IsDomainAutomorphism Ω φ ∧ (∀ z ∈ Ω, F z ≠ 0) ∧
      ∃ (ψ : ℂ → ℂ) (S : X →L[ℂ] X),
        InvOn ψ φ Ω Ω ∧
        IsWeightedCompositionOp Ω X (fun z ↦ (F (ψ z))⁻¹) ψ S ∧
        S.comp T = ContinuousLinearMap.id ℂ X ∧
        T.comp S = ContinuousLinearMap.id ℂ X := by
  obtain ⟨hF_diff, _, _, hTeval⟩ := isWeightedCompositionOp_iff.mp hT
  obtain ⟨hF_ne, _⟩ := surjective_wco_nonvanishing_and_injOn hA2 hA3 hT hSurj
  have hφ : IsDomainAutomorphism Ω φ :=
    surjective_wco_isDomainAutomorphism hΩ hA2 hA3 hA4 hT hSurj
  obtain ⟨_, _, ψ, hψ_diff, hψ_bij, hinv⟩ := isDomainAutomorphism_iff.mp hφ
  have hbij_T : Function.Bijective T :=
    surjective_wco_bijective hΩ.isPlanarDomain hA2 hA3 hT hSurj
  let e : X ≃L[ℂ] X := ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr hbij_T.1) (LinearMap.range_eq_top.mpr hbij_T.2)
  let S : X →L[ℂ] X := e.symm.toContinuousLinearMap
  have hST : S.comp T = ContinuousLinearMap.id ℂ X :=
    ContinuousLinearMap.ext fun f ↦ e.symm_apply_apply f
  have hTS : T.comp S = ContinuousLinearMap.id ℂ X :=
    ContinuousLinearMap.ext fun g ↦ e.apply_symm_apply g
  have hG_diff : DifferentiableOn ℂ (fun z ↦ (F (ψ z))⁻¹) Ω :=
    (hF_diff.comp hψ_diff hψ_bij.mapsTo).inv fun z hz ↦ hF_ne (ψ z) (hψ_bij.mapsTo hz)
  have hS_wco : IsWeightedCompositionOp Ω X (fun z ↦ (F (ψ z))⁻¹) ψ S := by
    rw [isWeightedCompositionOp_iff]
    refine ⟨hG_diff, hψ_diff, hψ_bij.mapsTo, fun g z hz ↦ ?_⟩
    have hTg : T (S g) = g := e.apply_symm_apply g
    have hev : (T (S g)) (ψ z) = g (ψ z) := congrArg (fun k : X ↦ k (ψ z)) hTg
    rw [hTeval (S g) (hψ_bij.mapsTo hz), hinv.2 hz] at hev
    have hFψ : F (ψ z) ≠ 0 := hF_ne (ψ z) (hψ_bij.mapsTo hz)
    calc
      S g z = (F (ψ z))⁻¹ * (F (ψ z) * S g z) := by
        rw [← mul_assoc, inv_mul_cancel₀ hFψ, one_mul]
      _ = (F (ψ z))⁻¹ * g (ψ z) := by rw [hev]
  exact ⟨hφ, hF_ne, ψ, S, hinv, hS_wco, hST, hTS⟩

/-- Equivalence between surjectivity and operator invertibility (`IsUnit T`) for a bounded
weighted composition operator under Axioms **(A1)**--**(A3)** on a planar domain. -/
theorem surjective_wco_iff_isUnit (hΩ : IsPlanarDomain Ω)
    (hA2 : SatisfiesAxiomA2 Ω X) (hA3 : SatisfiesAxiomA3 Ω X)
    {F φ : ℂ → ℂ} {T : X →L[ℂ] X} (hT : IsWeightedCompositionOp Ω X F φ T) :
    Function.Surjective T ↔ IsUnit T := by
  constructor
  · intro hSurj
    have hbij_T := surjective_wco_bijective hΩ hA2 hA3 hT hSurj
    let e : X ≃L[ℂ] X := ContinuousLinearEquiv.ofBijective T
      (LinearMap.ker_eq_bot.mpr hbij_T.1) (LinearMap.range_eq_top.mpr hbij_T.2)
    refine ⟨⟨T, e.symm.toContinuousLinearMap,
      ContinuousLinearMap.ext fun g ↦ e.apply_symm_apply g,
      ContinuousLinearMap.ext fun f ↦ e.symm_apply_apply f⟩, rfl⟩
  · rintro ⟨⟨T', S, hTS, _⟩, rfl⟩ g
    exact ⟨S g, ContinuousLinearMap.ext_iff.mp hTS g⟩

end PartA

section PartB

variable {Ω : Set ℂ} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [FunLike X ℂ ℂ]
  [IsAnalyticFunctionSpace Ω X]

private noncomputable def invMulLinearMap {F : ℂ → ℂ}
    (hMult : IsPointwiseMultiplier Ω X (fun z ↦ (F z)⁻¹)) : X →ₗ[ℂ] X where
  toFun f := (isPointwiseMultiplier_iff.mp hMult f).choose
  map_add' f g := by
    apply IsAnalyticFunctionSpace.ext_on (Ω := Ω)
    intro z hz
    have hfg := (isPointwiseMultiplier_iff.mp hMult (f + g)).choose_spec z hz
    have hf := (isPointwiseMultiplier_iff.mp hMult f).choose_spec z hz
    have hg := (isPointwiseMultiplier_iff.mp hMult g).choose_spec z hz
    rw [hfg, add_apply_of_mem f g hz, add_apply_of_mem _ _ hz, hf, hg, mul_add]
  map_smul' c f := by
    apply IsAnalyticFunctionSpace.ext_on (Ω := Ω)
    intro z hz
    simp only [RingHom.id_apply]
    have hcf := (isPointwiseMultiplier_iff.mp hMult (c • f)).choose_spec z hz
    have hf := (isPointwiseMultiplier_iff.mp hMult f).choose_spec z hz
    rw [hcf, smul_apply_of_mem c f hz, smul_apply_of_mem _ _ hz, hf]
    ring

private lemma invMulLinearMap_apply_of_mem {F : ℂ → ℂ}
    (hMult : IsPointwiseMultiplier Ω X (fun z ↦ (F z)⁻¹)) (f : X) {z : ℂ} (hz : z ∈ Ω) :
    invMulLinearMap hMult f z = (F z)⁻¹ * f z :=
  (isPointwiseMultiplier_iff.mp hMult f).choose_spec z hz

/-- **Theorem 1(b)**: assuming Axioms
**(A1)**--**(A5)** on a bounded planar domain $\Omega$, a bounded weighted composition operator
$W_{F,\varphi}$ is invertible (equivalently, surjective) on $X$ if and only if $\varphi$ is an
automorphism of $\Omega$, $F$ does not vanish in $\Omega$, and $1/F \in \mathcal{M}(X)$, in which
case $F \in \mathcal{M}(X)$ as well and $W_{F,\varphi}^{-1} = W_{G,\psi}$ where
$G = 1 / (F \circ \varphi^{-1})$ and $\psi = \varphi^{-1}$. -/
theorem invertible_wco_iff (hΩ : IsBoundedPlanarDomain Ω)
    (hA1 : SatisfiesAxiomA1 Ω X) (hA2 : SatisfiesAxiomA2 Ω X)
    (hA3 : SatisfiesAxiomA3 Ω X) (hA4 : SatisfiesAxiomA4 Ω X)
    (hA5 : SatisfiesAxiomA5 Ω X)
    {F φ : ℂ → ℂ} {T : X →L[ℂ] X} (hT : IsWeightedCompositionOp Ω X F φ T) :
    IsUnit T ↔
      IsDomainAutomorphism Ω φ ∧ (∀ z ∈ Ω, F z ≠ 0) ∧
        IsPointwiseMultiplier Ω X (fun z ↦ (F z)⁻¹) := by
  obtain ⟨_, _, hφ_maps, hTeval⟩ := isWeightedCompositionOp_iff.mp hT
  rw [← surjective_wco_iff_isUnit hΩ.isPlanarDomain hA2 hA3 hT]
  constructor
  · intro hSurj
    obtain ⟨hφ, hF_ne, _⟩ := invertible_wco_part_a hΩ hA2 hA3 hA4 hT hSurj
    obtain ⟨Cφ, hCφ⟩ := (satisfiesAxiomA5_iff.mp hA5) φ hφ
    refine ⟨hφ, hF_ne, ?_⟩
    rw [isPointwiseMultiplier_iff]
    intro g
    obtain ⟨f, hf⟩ := hSurj g
    refine ⟨Cφ f, fun z hz ↦ ?_⟩
    have heq : (T f) z = g z := congrArg (fun k : X ↦ k z) hf
    rw [hTeval f hz] at heq
    rw [hCφ f hz, ← heq, ← mul_assoc, inv_mul_cancel₀ (hF_ne z hz), one_mul]
  · rintro ⟨hφ, hF_ne, hMult⟩
    obtain ⟨_, _, ψ, hψ_diff, hψ_bij, hinv⟩ := isDomainAutomorphism_iff.mp hφ
    have hψ_auto : IsDomainAutomorphism Ω ψ := hφ.symm hψ_diff hinv
    obtain ⟨Cψ, hCψ⟩ := (satisfiesAxiomA5_iff.mp hA5) ψ hψ_auto
    let M : X →ₗ[ℂ] X := invMulLinearMap hMult
    let Slin : X →ₗ[ℂ] X := Cψ.toLinearMap.comp M
    have hSlin_cont : ∀ z ∈ Ω, Continuous fun f : X ↦ Slin f z := by
      intro z hz
      have hψz : ψ z ∈ Ω := hψ_bij.mapsTo hz
      have heq : (fun f : X ↦ Slin f z) = (fun f : X ↦ (F (ψ z))⁻¹ * f (ψ z)) := by
        ext f
        simp only [Slin, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
        rw [hCψ (M f) hz, invMulLinearMap_apply_of_mem hMult f hψz]
      rw [heq]
      exact continuous_const.mul (satisfiesAxiomA1_iff.mp hA1 (ψ z) hψz)
    let S : X →L[ℂ] X := continuousLinearMap_of_axiomA1 hA1 Slin hSlin_cont
    intro g
    refine ⟨S g, IsAnalyticFunctionSpace.ext_on (Ω := Ω) _ _ fun z hz ↦ ?_⟩
    have hφz : φ z ∈ Ω := hφ_maps hz
    rw [hTeval (S g) hz]
    simp only [S, continuousLinearMap_of_axiomA1_apply, Slin, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe]
    rw [hCψ (M g) hφz, invMulLinearMap_apply_of_mem hMult g (hψ_bij.mapsTo hφz),
      hinv.1 hz, ← mul_assoc, mul_inv_cancel₀ (hF_ne z hz), one_mul]

/-- When $W_{F,\varphi}$ is invertible under Axioms **(A1)**--**(A5)**, $F$ itself belongs to the
multiplier algebra $\mathcal{M}(X)$. -/
theorem multiplier_self_of_invertible_wco (hΩ : IsBoundedPlanarDomain Ω)
    (hA2 : SatisfiesAxiomA2 Ω X) (hA3 : SatisfiesAxiomA3 Ω X)
    (hA4 : SatisfiesAxiomA4 Ω X) (hA5 : SatisfiesAxiomA5 Ω X)
    {F φ : ℂ → ℂ} {T : X →L[ℂ] X} (hT : IsWeightedCompositionOp Ω X F φ T)
    (hUnit : IsUnit T) :
    IsPointwiseMultiplier Ω X F := by
  obtain ⟨_, _, hφ_maps, hTeval⟩ := isWeightedCompositionOp_iff.mp hT
  have hSurj : Function.Surjective T :=
    (surjective_wco_iff_isUnit hΩ.isPlanarDomain hA2 hA3 hT).mpr hUnit
  obtain ⟨hφ, _⟩ := invertible_wco_part_a hΩ hA2 hA3 hA4 hT hSurj
  obtain ⟨_, _, ψ, hψ_diff, _, hinv⟩ := isDomainAutomorphism_iff.mp hφ
  obtain ⟨Cψ, hCψ⟩ := (satisfiesAxiomA5_iff.mp hA5) ψ (hφ.symm hψ_diff hinv)
  rw [isPointwiseMultiplier_iff]
  intro f
  refine ⟨T (Cψ f), fun z hz ↦ ?_⟩
  rw [hTeval (Cψ f) hz, hCψ f (hφ_maps hz), hinv.1 hz]

end PartB

end Papers.arxiv_2104_12220
