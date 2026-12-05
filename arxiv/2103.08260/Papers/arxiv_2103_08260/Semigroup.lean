module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter I. Kogut, Olha P. Kupenko, Günter
   Leugering, "On Boundary Exact Controllability of One-Dimensional Wave Equations with Weak and
   Strong Interior Degeneration", arXiv:2103.08260, https://arxiv.org/abs/2103.08260, DOI:
   https://doi.org/10.1002/mma.7811. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08260.StrongDegeneracy
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
public import TauCeti.Analysis.Semigroups.Group.Generator
public import TauCeti.Analysis.Semigroups.Group.InverseSemigroups

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generator.Neg
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Semigroup Well-Posedness and Energy Conservation (`Section 2`)

This module formalizes Section 2 (`main.tex:696-867`) of `arXiv:2103.08260`:
* State Hilbert space `\mathcal{H}_a = V¹_{a,0}(Ω) ×₂ L²(Ω)` (`StateSpace V`) with inner product
  `main.tex:705-706`.
* Riesz and Lax–Milgram solvability of the degenerate elliptic problems `-(a u_x)_x = h` and
  `u - (a u_x)_x = h` (`(2.24)`, `main.tex:828-846`), plus density of the flux domain in
  `V¹_{a,0}(Ω)` and density of `V¹_{a,0}(Ω)` in `L²(Ω)`.
* Wave generator `\mathcal{A}` (`waveOperator V`, `(2.1)`) on the repaired domain
  `D(\mathcal{A}) = { (u, v) ∈ V¹_{a,0}(Ω) × V¹_{a,0}(Ω) : HasW12Flux D W u.jet }`, automatic
  validity of the interior transmission conditions `(2.1a)` and `(2.1b)`, and a formal
  counterexample (`exists_literal_domain_2_1_not_mem_w1a0`) refuting the literal boundary condition
  omission `u(c) = 0` in `(2.1a)` and `(2.1b)`.
* Skew-symmetry, skew-adjointness `\mathcal{A}^* = -\mathcal{A}` (`main.tex:785`), m-dissipativity
  of `±\mathcal{A}`, `Lemma 2.1.2` (`waveSemigroup V : ContractionSemigroup (StateSpace V)`),
  two-sided isometric group generation (`waveGroup V : StronglyContinuousGroup (StateSpace V)`),
  mild and classical solutions of `(2.4aa)` and `(2.5.a)`–`(2.5.d)`, and energy conservation
  `Proposition 2.2` (`waveEnergy_waveGroup_eq`).

## Formalization notes

* Equations `(2.1a)` and `(2.1b)` (`main.tex:717-735`) write `[u; v] ∈ W²_a(Ω) × V¹_{a,0}(Ω)` with
  only `u(d) = 0`, omitting `u(c) = 0` / `u ∈ V¹_{a,0}(Ω)`, so the literal set is not even a
  subset of `\mathcal{H}_a = V¹_{a,0}(Ω) × L²(Ω)` (`exists_literal_domain_2_1_not_mem_w1a0`).
  Replacing `u ∈ W²_a(Ω), u(d) = 0` by `u ∈ V¹_{a,0}(Ω)` with `a u_x ∈ W^{1,2}(Ω)` (matching
  `D(A_a)` in `main.tex:1095`) restores `D(\mathcal{A}) ⊆ \mathcal{H}_a`, skew-adjointness, and
  all results of Sections 2–5.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08260

open Filter MeasureTheory Set TopologicalSpace TauCeti TauCeti.Semigroups
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology


lemma HasW12Flux.fluxW1p_congr {D : SpatialDomain} {W : DegenerateWeight D}
    {u v : WeightedH1Jet D W} (hu : HasW12Flux D W u) (hv : HasW12Flux D W v) (h : u = v) :
    hu.fluxW1p = hv.fluxW1p := by
  subst h
  exact (hu.fluxW1p_unique hv.fluxW1p_value_ae).symm

lemma HasW12Flux.fluxDeriv_congr {D : SpatialDomain} {W : DegenerateWeight D}
    {u v : WeightedH1Jet D W} (hu : HasW12Flux D W u) (hv : HasW12Flux D W v) (h : u = v) :
    hu.fluxDeriv = hv.fluxDeriv := by
  rw [HasW12Flux.fluxDeriv_def, HasW12Flux.fluxDeriv_def, hu.fluxW1p_congr hv h]

lemma HasW12Flux.fluxCont_congr {D : SpatialDomain} {W : DegenerateWeight D}
    {u v : WeightedH1Jet D W} (hu : HasW12Flux D W u) (hv : HasW12Flux D W v) (h : u = v)
    (x : ℝ) : hu.fluxCont x = hv.fluxCont x := by
  rw [HasW12Flux.fluxCont_def, HasW12Flux.fluxCont_def, hu.fluxW1p_congr hv h]

lemma linearPMap_congr_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {A B : E →ₗ.[ℝ] E}
    (h : A = B) {x : E} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst h; rfl

/-! ### State Hilbert space `\mathcal{H}_a = V¹_{a,0}(Ω) ×₂ L²(Ω)` (`main.tex:703-706`) -/

/-- State Hilbert space `\mathcal{H}_a = V¹_{a,0}(Ω) × L²(Ω)` equipped with the inner product
`⟪(u, v), (ũ, ṽ)⟫_{\mathcal{H}_a} = ∫_Ω a u' ũ' dx + ∫_Ω v ṽ dx` (`main.tex:705-706`). -/
abbrev StateSpace {D : SpatialDomain} {W : DegenerateWeight D} (V : V1a0Space D W) : Type :=
  WithLp 2 (V1a0Energy V × Lp ℝ 2 (volume.restrict D.omega))

namespace StateSpace

variable {D : SpatialDomain} {W : DegenerateWeight D} {V : V1a0Space D W}

/-- Continuous linear projection onto the displacement component `u ∈ V¹_{a,0}(Ω)`. -/
def dispL (V : V1a0Space D W) : StateSpace V →L[ℝ] V1a0Energy V :=
  WithLp.fstL 2 ℝ (V1a0Energy V) (Lp ℝ 2 (volume.restrict D.omega))

/-- Continuous linear projection onto the velocity component `v ∈ L²(Ω)`. -/
def velL (V : V1a0Space D W) : StateSpace V →L[ℝ] Lp ℝ 2 (volume.restrict D.omega) :=
  WithLp.sndL 2 ℝ (V1a0Energy V) (Lp ℝ 2 (volume.restrict D.omega))

/-- Displacement component `u ∈ V¹_{a,0}(Ω)` of a state `U ∈ \mathcal{H}_a`. -/
def disp (U : StateSpace V) : V1a0Energy V := dispL V U

/-- Velocity component `v ∈ L²(Ω)` of a state `U ∈ \mathcal{H}_a`. -/
def vel (U : StateSpace V) : Lp ℝ 2 (volume.restrict D.omega) := velL V U

/-- Assemble a state `[u; v] ∈ \mathcal{H}_a` from `u ∈ V¹_{a,0}(Ω)` and `v ∈ L²(Ω)`. -/
def mk (u : V1a0Energy V) (v : Lp ℝ 2 (volume.restrict D.omega)) : StateSpace V :=
  WithLp.toLp 2 (u, v)

@[simp] lemma dispL_apply (U : StateSpace V) : dispL V U = U.disp := by rfl
@[simp] lemma velL_apply (U : StateSpace V) : velL V U = U.vel := by rfl
@[simp] lemma disp_mk (u : V1a0Energy V) (v : Lp ℝ 2 (volume.restrict D.omega)) :
    (mk u v).disp = u := by rfl
@[simp] lemma vel_mk (u : V1a0Energy V) (v : Lp ℝ 2 (volume.restrict D.omega)) :
    (mk u v).vel = v := by rfl
@[simp] lemma mk_disp_vel (U : StateSpace V) : mk U.disp U.vel = U := by rfl

@[simp] lemma disp_zero : (0 : StateSpace V).disp = 0 := map_zero (dispL V)
@[simp] lemma vel_zero : (0 : StateSpace V).vel = 0 := map_zero (velL V)
@[simp] lemma disp_add (U Z : StateSpace V) : (U + Z).disp = U.disp + Z.disp :=
  map_add (dispL V) U Z
@[simp] lemma vel_add (U Z : StateSpace V) : (U + Z).vel = U.vel + Z.vel := map_add (velL V) U Z
@[simp] lemma disp_sub (U Z : StateSpace V) : (U - Z).disp = U.disp - Z.disp :=
  map_sub (dispL V) U Z
@[simp] lemma vel_sub (U Z : StateSpace V) : (U - Z).vel = U.vel - Z.vel := map_sub (velL V) U Z
@[simp] lemma disp_neg (U : StateSpace V) : (-U).disp = -U.disp := map_neg (dispL V) U
@[simp] lemma vel_neg (U : StateSpace V) : (-U).vel = -U.vel := map_neg (velL V) U
@[simp] lemma disp_smul (c : ℝ) (U : StateSpace V) : (c • U).disp = c • U.disp :=
  map_smul (dispL V) c U
@[simp] lemma vel_smul (c : ℝ) (U : StateSpace V) : (c • U).vel = c • U.vel :=
  map_smul (velL V) c U

@[ext]
lemma ext {U Z : StateSpace V} (hd : U.disp = Z.disp) (hv : U.vel = Z.vel) : U = Z := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
  exact Prod.ext hd hv

lemma norm_sq_eq (U : StateSpace V) : ‖U‖ ^ 2 = ‖U.disp‖ ^ 2 + ‖U.vel‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 U

lemma inner_eq (U Z : StateSpace V) : ⟪U, Z⟫_ℝ = ⟪U.disp, Z.disp⟫_ℝ + ⟪U.vel, Z.vel⟫_ℝ :=
  WithLp.prod_inner_apply U Z

/-- Explicit integral formula (`main.tex:705-706`) for the state-space inner product on
`\mathcal{H}_a`. -/
theorem inner_eq_integral (U Z : StateSpace V) :
    ⟪U, Z⟫_ℝ = (∫ x in D.omega, W.a x * (U.disp.jet.deriv x * Z.disp.jet.deriv x)) +
      ∫ x in D.omega, U.vel x * Z.vel x := by
  rw [inner_eq, V1a0Energy.inner_eq_integral, L2.inner_def]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

end StateSpace

/-! ### Degenerate elliptic solvability `-(a u_x)_x = h`, `u - (a u_x)_x = h`, and density -/

section EllipticAndDensity

variable {D : SpatialDomain} {W : DegenerateWeight D} (V : V1a0Space D W)

/-- For every `u ∈ WeightedH1Jet D W`, the weighted flux `a u_x` belongs to `L²(Ω)`. -/
lemma memLp_flux_omega (u : WeightedH1Jet D W) :
    MemLp (fun x ↦ W.a x * u.deriv x) 2 (volume.restrict D.omega) := by
  obtain ⟨M, hM, hMle⟩ := W.exists_upper_bound
  have ha_meas : AEStronglyMeasurable W.a (volume.restrict D.omega) :=
    (W.a_continuousOn.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hd_meas : AEStronglyMeasurable (u.deriv : ℝ → ℝ) (volume.restrict D.omega) :=
    (Lp.memLp u.deriv).aestronglyMeasurable.mono_ac
      (restrict_omega_absolutelyContinuous_weightedMeasure D W)
  refine (memLp_two_iff_integrable_sq (ha_meas.mul hd_meas)).2 ?_
  have hint_w : IntegrableOn (fun x ↦ W.a x * (u.deriv x) ^ 2) D.omega := by
    rw [← integrable_weightedMeasure_iff]
    exact (Lp.memLp u.deriv).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)
  refine (hint_w.const_mul M).mono' ((ha_meas.mul hd_meas).pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have ha_nn : 0 ≤ W.a x := W.a_nonneg_omegaClosure (Ioo_subset_Icc_self hx)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    (W.a x * u.deriv x) ^ 2 = W.a x * (W.a x * (u.deriv x) ^ 2) := by ring
    _ ≤ M * (W.a x * (u.deriv x) ^ 2) :=
        mul_le_mul_of_nonneg_right (hMle x (Ioo_subset_Icc_self hx))
          (mul_nonneg ha_nn (sq_nonneg _))

/-- Variational-to-flux regularity: if `u ∈ V¹_{a,0}(Ω)` satisfies
`⟪u, v⟫_{V¹_{a,0}} = ⟪g, v⟫_{L²(Ω)}` for all `v ∈ V¹_{a,0}(Ω)` with `g ∈ L²(Ω)`, then
`a u_x ∈ W^{1,2}(Ω)` and `(a u_x)_x = -g`. -/
theorem hasW12Flux_of_forall_inner_eq {V : V1a0Space D W} (u : V1a0Energy V)
    (g : Lp ℝ 2 (volume.restrict D.omega))
    (hvar : ∀ v : V1a0Energy V, ⟪u, v⟫_ℝ = ⟪g, V1a0Energy.valueCLM V v⟫_ℝ) :
    ∃ hu : HasW12Flux D W u.jet, hu.fluxDeriv = -g := by
  have hf_mem : MemLp (fun x ↦ W.a x * u.jet.deriv x) 2
      (volume.restrict (D.omegaOpens : Set ℝ)) := memLp_flux_omega u.jet
  let f_lp : Lp ℝ 2 (volume.restrict (D.omegaOpens : Set ℝ)) :=
    hf_mem.toLp (fun x ↦ W.a x * u.jet.deriv x)
  let g_neg : Lp ℝ 2 (volume.restrict (D.omegaOpens : Set ℝ)) := -g
  have : IsFiniteMeasure (volume.restrict D.omega) := isFiniteMeasure_restrict_omega D
  have : IsFiniteMeasure (volume.restrict (D.omegaOpens : Set ℝ)) :=
    isFiniteMeasure_restrict_omega D
  have hwd : HasWeakLineDerivOn volume D.omegaOpens
      (fun x ↦ W.a x * u.jet.deriv x) (fun x ↦ -g x) 1 := by
    rw [hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, ?_, ?_, fun φ ↦ ?_⟩
    · have hint_f : IntegrableOn (fun x ↦ W.a x * u.jet.deriv x) (D.omegaOpens : Set ℝ) :=
        hf_mem.integrable one_le_two
      exact hint_f.locallyIntegrableOn
    · have hint_g : IntegrableOn (fun x ↦ -g x) (D.omegaOpens : Set ℝ) :=
        (Lp.memLp g).neg.integrable one_le_two
      exact hint_g.locallyIntegrableOn
    · let vφ : V1a0Energy V :=
        ⟨⟨ofTestFunctionL D W φ, V.h1a0_le (ofTestFunctionL_mem_h1a0Submodule φ)⟩⟩
      have hv_eq := hvar vφ
      rw [V1a0Energy.inner_eq_integral, V1a0Energy.valueCLM_apply, L2.inner_def] at hv_eq
      have hv_val : (vφ.jet.value : ℝ → ℝ) =ᵐ[volume.restrict D.omega] (φ : ℝ → ℝ) := by
        rw [V1a0Energy.jet_def]
        dsimp only [vφ]
        rw [ofTestFunctionL_eq_ofSmoothFun]
        exact WeightedH1Jet.ofSmoothFun_value_ae D W (φ : ℝ → ℝ) φ.contDiff.contDiffOn
      have hv_der : (vφ.jet.deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega] deriv (φ : ℝ → ℝ) := by
        rw [V1a0Energy.jet_def]
        dsimp only [vφ]
        exact (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
          (ofTestFunctionL_deriv_ae φ)
      have hint1 : ∫ x in D.omega, W.a x * (u.jet.deriv x * vφ.jet.deriv x) =
          ∫ x in D.omega, lineDeriv ℝ (φ : ℝ → ℝ) x 1 * (W.a x * u.jet.deriv x) := by
        refine integral_congr_ae (hv_der.mono fun x hx ↦ ?_)
        have hld : lineDeriv ℝ (φ : ℝ → ℝ) x 1 = deriv (φ : ℝ → ℝ) x := by
          have hd : HasLineDerivAt ℝ (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ) x) x 1 := by
            simpa using
              ((φ.contDiff.differentiable (by simp) x).hasDerivAt.hasFDerivAt.hasLineDerivAt 1)
          exact hd.lineDeriv
        dsimp only at hx ⊢
        rw [hx, hld]; ring
      have hint2 : ∫ x in D.omega, ⟪g x, vφ.jet.value x⟫_ℝ =
          ∫ x in D.omega, (φ : ℝ → ℝ) x * g x := by
        refine integral_congr_ae (hv_val.mono fun x hx ↦ ?_)
        dsimp only at hx ⊢
        rw [hx, RCLike.inner_apply, conj_trivial]
      rw [hint1, hint2] at hv_eq
      have hset1 : (∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (W.a x * u.jet.deriv x)) =
          ∫ x in D.omega, lineDeriv ℝ (φ : ℝ → ℝ) x 1 * (W.a x * u.jet.deriv x) := by
        simp only [smul_eq_mul]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have hx_ts : x ∉ tsupport (φ : ℝ → ℝ) := fun h ↦ hx (φ.tsupport_subset h)
          rw [lineDeriv_of_notMem_tsupport hx_ts, zero_mul]).symm
      have hset2 : (∫ x, (φ : ℝ → ℝ) x • (-g x)) =
          -∫ x in D.omega, (φ : ℝ → ℝ) x * g x := by
        have h : (∫ x, (φ : ℝ → ℝ) x * (-g x)) =
            ∫ x in D.omega, (φ : ℝ → ℝ) x * (-g x) :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            have hx_ts : x ∉ tsupport (φ : ℝ → ℝ) := fun h ↦ hx (φ.tsupport_subset h)
            rw [image_eq_zero_of_notMem_tsupport hx_ts, zero_mul]).symm
        simp only [smul_eq_mul]
        rw [h]
        simp only [mul_neg, integral_neg]
      rw [hset1, hset2, neg_neg, hv_eq]
  have hweak : HasWeakFDerivOn volume D.omegaOpens (f_lp : ℝ → ℝ)
      (fun x ↦ innerSL ℝ (g_neg x)) := by
    refine hasWeakFDerivOn_iff.2 fun c ↦ ?_
    have hc : HasWeakLineDerivOn volume D.omegaOpens
        (fun x ↦ W.a x * u.jet.deriv x) (c • fun x ↦ -g x) c := by
      simpa only [smul_eq_mul, mul_one] using hwd.smul_direction c
    refine (hc.congr_ae hf_mem.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [Lp.coeFn_neg g] with x hx
    rw [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
    change c * (-g x) = c * g_neg x
    have hx' : (g_neg : ℝ → ℝ) x = -g x := hx
    rw [hx']
  let F : W1p volume D.omegaOpens 2 := W1p.mk f_lp g_neg hweak
  have hF_val : (W1p.value F : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
      fun x ↦ W.a x * u.jet.deriv x := by
    dsimp only [F]
    rw [W1p.value_mk]
    exact hf_mem.coeFn_toLp
  have hu : HasW12Flux D W u.jet := (hasW12Flux_iff u.jet).2 ⟨F, hF_val⟩
  refine ⟨hu, ?_⟩
  have hF_eq : F = hu.fluxW1p := hu.fluxW1p_unique hF_val
  rw [HasW12Flux.fluxDeriv_def, ← hF_eq]
  dsimp only [F]
  rw [W1p.gradient_mk]

/-- Unique Riesz solvability of the homogeneous Dirichlet Poisson problem `-(a u_x)_x = h` in
`V¹_{a,0}(Ω)` for every `h ∈ L²(Ω)`. -/
theorem existsUnique_elliptic_eq (h : Lp ℝ 2 (volume.restrict D.omega)) :
    ∃! u : V1a0Energy V, ∀ v : V1a0Energy V, ⟪u, v⟫_ℝ = ⟪h, V1a0Energy.valueCLM V v⟫_ℝ := by
  let ℓ : StrongDual ℝ (V1a0Energy V) := (innerSL ℝ h).comp (V1a0Energy.valueCLM V)
  let u₀ : V1a0Energy V := (InnerProductSpace.toDual ℝ (V1a0Energy V)).symm ℓ
  refine ⟨u₀, fun v ↦ ?_, fun u hu ↦ ?_⟩
  · rw [InnerProductSpace.toDual_symm_apply]; rfl
  · apply (InnerProductSpace.toDual ℝ (V1a0Energy V)).injective
    ext v
    rw [InnerProductSpace.toDual_apply_apply, hu v,
      LinearIsometryEquiv.apply_symm_apply]
    rfl

/-- Lax–Milgram solvability of the resolvent boundary value problem `u - (a u_x)_x = h`
(`(2.24)`, `main.tex:828-846`) for every `h ∈ L²(Ω)`. -/
theorem exists_helmholtz_eq (h : Lp ℝ 2 (volume.restrict D.omega)) :
    ∃ (u : V1a0Energy V) (hu : HasW12Flux D W u.jet),
      V1a0Energy.valueCLM V u - hu.fluxDeriv = h := by
  let E := V1a0Energy V
  let valL := V1a0Energy.valueCLM V
  let B₀ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v ↦ ⟪u, v⟫_ℝ + ⟪valL u, valL v⟫_ℝ)
      (fun u₁ u₂ v ↦ by rw [map_add, inner_add_left, inner_add_left]; ring)
      (fun c u v ↦ by rw [map_smul, real_inner_smul_left, real_inner_smul_left]; ring)
      (fun u v₁ v₂ ↦ by rw [map_add, inner_add_right, inner_add_right]; ring)
      (fun c u v ↦ by rw [map_smul, real_inner_smul_right, real_inner_smul_right]; ring)
  let B : E →L[ℝ] E →L[ℝ] ℝ :=
    B₀.mkContinuous₂ (1 + ‖valL‖ ^ 2) fun u v ↦ by
      dsimp only [B₀, LinearMap.mk₂_apply]
      have h1 : |⟪u, v⟫_ℝ| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
      have h2 : |⟪valL u, valL v⟫_ℝ| ≤ (‖valL‖ * ‖u‖) * (‖valL‖ * ‖v‖) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (valL.le_opNorm u) (valL.le_opNorm v) (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      rw [Real.norm_eq_abs]
      calc
        |⟪u, v⟫_ℝ + ⟪valL u, valL v⟫_ℝ|
            ≤ |⟪u, v⟫_ℝ| + |⟪valL u, valL v⟫_ℝ| := abs_add_le _ _
        _ ≤ ‖u‖ * ‖v‖ + (‖valL‖ * ‖u‖) * (‖valL‖ * ‖v‖) := add_le_add h1 h2
        _ = (1 + ‖valL‖ ^ 2) * ‖u‖ * ‖v‖ := by ring
  have hB_apply : ∀ u v : E, B u v = ⟪u, v⟫_ℝ + ⟪valL u, valL v⟫_ℝ := fun _ _ ↦
    LinearMap.mkContinuous₂_apply _ _ _ _
  have hB_coercive : IsCoercive B := by
    refine ⟨1, zero_lt_one, fun u ↦ ?_⟩
    rw [hB_apply, one_mul, real_inner_self_eq_norm_mul_norm, real_inner_self_eq_norm_mul_norm]
    nlinarith [mul_self_nonneg ‖valL u‖]
  let ℓ : StrongDual ℝ E := (innerSL ℝ h).comp valL
  obtain ⟨u, hu_var, -⟩ := hB_coercive.existsUnique_forall_eq ℓ
  have hshift : ∀ v : E, ⟪u, v⟫_ℝ = ⟪h - valL u, valL v⟫_ℝ := fun v ↦ by
    have hv := hu_var v
    rw [hB_apply] at hv
    have hℓ : ℓ v = ⟪h, valL v⟫_ℝ := rfl
    rw [hℓ] at hv
    rw [inner_sub_left]
    linarith
  obtain ⟨hu, hflux⟩ := hasW12Flux_of_forall_inner_eq u (h - valL u) hshift
  refine ⟨u, hu, ?_⟩
  rw [hflux, neg_sub, sub_sub_cancel]

/-- Submodule `D(A_a) = { u ∈ V¹_{a,0}(Ω) : HasW12Flux D W u.jet }` of `V1a0Energy V`. -/
def fluxEnergySubmodule : Submodule ℝ (V1a0Energy V) where
  carrier := { u | HasW12Flux D W u.jet }
  zero_mem' := by rw [Set.mem_ofPred_eq, V1a0Energy.jet_zero]; exact HasW12Flux.zero
  add_mem' hu hv := by rw [Set.mem_ofPred_eq, V1a0Energy.jet_add]; exact hu.add hv
  smul_mem' c _ hu := by rw [Set.mem_ofPred_eq, V1a0Energy.jet_smul]; exact hu.smul c

/-- Density of `D(A_a)` in `V¹_{a,0}(Ω)`. -/
theorem dense_fluxEnergySubmodule :
    Dense (fluxEnergySubmodule V : Set (V1a0Energy V)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro w hw
  obtain ⟨u, hu_var, -⟩ := existsUnique_elliptic_eq V (V1a0Energy.valueCLM V w)
  obtain ⟨hu_flux, -⟩ := hasW12Flux_of_forall_inner_eq u (V1a0Energy.valueCLM V w) hu_var
  have hu_mem : u ∈ fluxEnergySubmodule V := hu_flux
  have h_orth : ⟪u, w⟫_ℝ = 0 := hw u hu_mem
  have hval_norm : ⟪V1a0Energy.valueCLM V w, V1a0Energy.valueCLM V w⟫_ℝ = 0 := by
    rw [← hu_var w, h_orth]
  have hval0 : w.jet.value = 0 := by
    rw [← V1a0Energy.valueCLM_apply]
    exact inner_self_eq_zero.1 hval_norm
  have h0v : (0 : WeightedH1Jet D W).value = 0 :=
    (WeightedH1Jet.valueL_apply (0 : WeightedH1Jet D W)).symm.trans
      (map_zero (WeightedH1Jet.valueL D W))
  have hjet0 : w.jet = 0 :=
    mem_w1aSubmodule_ext w.jet_mem_w1a (w1aSubmodule D W).zero_mem (hval0.trans h0v.symm)
  have hsub0 : (w.toSubmodule : WeightedH1Jet D W) = 0 := by
    rw [← V1a0Energy.jet_def, hjet0]
  exact V1a0Energy.ext (Subtype.ext hsub0)

/-- Density of `V¹_{a,0}(Ω)` in `L²(Ω)` via `V1a0Energy.valueCLM V`. -/
theorem denseRange_valueCLM : DenseRange (V1a0Energy.valueCLM V) := by
  have hd0 : DenseRange (W1p0.valueL (mu := volume) (Omega := D.omegaOpens) (p := 2)) :=
    W1p0.denseRange_valueL_two
  rw [DenseRange] at hd0 ⊢
  refine hd0.mono ?_
  rintro f ⟨u0, rfl⟩
  let u : V1a0Energy V :=
    ⟨⟨WeightedH1Jet.ofW1pL D W u0.1, V.h1a0_le (ofW1p0L_mem_h1a0Submodule u0.2)⟩⟩
  refine ⟨u, ?_⟩
  rw [V1a0Energy.valueCLM_apply, W1p0.valueL_apply, V1a0Energy.jet_def]
  exact WeightedH1Jet.ofW1pL_value (D := D) (W := W) u0.1

end EllipticAndDensity

/-! ### Wave operator `\mathcal{A}` (`(2.1)`), transmission conditions, and Erratum 3 disproof -/

section WaveOperator

variable {D : SpatialDomain} {W : DegenerateWeight D} (V : V1a0Space D W)

/-- Repaired domain `D(\mathcal{A}) = { (u, v) ∈ V¹_{a,0}(Ω) × V¹_{a,0}(Ω) : a u_x ∈ W^{1,2}(Ω) }`
as a submodule of `\mathcal{H}_a = StateSpace V`. -/
@[expose] def waveDomain : Submodule ℝ (StateSpace V) where
  carrier := { U | HasW12Flux D W U.disp.jet ∧ U.vel ∈ Set.range (V1a0Energy.valueCLM V) }
  zero_mem' := by
    refine ⟨?_, 0, map_zero _⟩
    rw [StateSpace.disp_zero, V1a0Energy.jet_zero]
    exact HasW12Flux.zero
  add_mem' := by
    rintro U Z ⟨hu, vU, hvU⟩ ⟨hz, vZ, hvZ⟩
    refine ⟨?_, vU + vZ, by rw [map_add, hvU, hvZ, StateSpace.vel_add]⟩
    rw [StateSpace.disp_add, V1a0Energy.jet_add]
    exact hu.add hz
  smul_mem' := by
    rintro c U ⟨hu, vU, hvU⟩
    refine ⟨?_, c • vU, by rw [map_smul, hvU, StateSpace.vel_smul]⟩
    rw [StateSpace.disp_smul, V1a0Energy.jet_smul]
    exact hu.smul c

lemma valueCLM_injective : Function.Injective (V1a0Energy.valueCLM V) := by
  intro u v huv
  have hsub : (u - v).jet.value = (0 : WeightedH1Jet D W).value := by
    have h0v : (0 : WeightedH1Jet D W).value = 0 :=
      (WeightedH1Jet.valueL_apply (0 : WeightedH1Jet D W)).symm.trans
        (map_zero (WeightedH1Jet.valueL D W))
    rw [V1a0Energy.valueCLM_apply, V1a0Energy.valueCLM_apply] at huv
    rw [V1a0Energy.jet_sub, WeightedH1Jet.value_sub, h0v]
    exact sub_eq_zero.2 huv
  have hjet := mem_w1aSubmodule_ext (u - v).jet_mem_w1a (w1aSubmodule D W).zero_mem hsub
  have hsub0 : ((u - v).toSubmodule : WeightedH1Jet D W) = 0 := by
    rw [← V1a0Energy.jet_def, hjet]
  exact sub_eq_zero.1 (V1a0Energy.ext (Subtype.ext hsub0))

/-- Unique lift in `V¹_{a,0}(Ω)` of the velocity component `U.vel` for `U ∈ D(\mathcal{A})`. -/
def velLift {V : V1a0Space D W} (U : waveDomain V) : V1a0Energy V :=
  U.2.2.choose

lemma valueCLM_velLift {V : V1a0Space D W} (U : waveDomain V) :
    V1a0Energy.valueCLM V (velLift U) = U.1.vel :=
  U.2.2.choose_spec

lemma velLift_eq_of_eq {V : V1a0Space D W} (U : waveDomain V) {v : V1a0Energy V}
    (hv : V1a0Energy.valueCLM V v = U.1.vel) : velLift U = v :=
  valueCLM_injective V ((valueCLM_velLift U).trans hv.symm)

/-- Unbounded wave generator `\mathcal{A}[u; v] = [v; (a u_x)_x]` (`(2.1)`, `main.tex:715`) on
`StateSpace V`. -/
@[expose] def waveOperator : StateSpace V →ₗ.[ℝ] StateSpace V where
  domain := waveDomain V
  toFun :=
    { toFun := fun U ↦ StateSpace.mk (velLift U) U.2.1.fluxDeriv
      map_add' := fun U Z ↦ by
        apply StateSpace.ext
        · rw [StateSpace.disp_add, StateSpace.disp_mk, StateSpace.disp_mk, StateSpace.disp_mk]
          refine velLift_eq_of_eq (U + Z) ?_
          rw [map_add, valueCLM_velLift, valueCLM_velLift, Submodule.coe_add, StateSpace.vel_add]
        · rw [StateSpace.vel_add, StateSpace.vel_mk, StateSpace.vel_mk, StateSpace.vel_mk]
          have hjet : ((U + Z : waveDomain V) : StateSpace V).disp.jet =
              U.1.disp.jet + Z.1.disp.jet := by
            rw [Submodule.coe_add, StateSpace.disp_add, V1a0Energy.jet_add]
          rw [(U + Z).2.1.fluxDeriv_congr (U.2.1.add Z.2.1) hjet, HasW12Flux.fluxDeriv_add]
      map_smul' := fun c U ↦ by
        apply StateSpace.ext
        · rw [RingHom.id_apply, StateSpace.disp_smul, StateSpace.disp_mk, StateSpace.disp_mk]
          refine velLift_eq_of_eq (c • U) ?_
          rw [map_smul, valueCLM_velLift, Submodule.coe_smul, StateSpace.vel_smul]
        · rw [RingHom.id_apply, StateSpace.vel_smul, StateSpace.vel_mk, StateSpace.vel_mk]
          have hjet : ((c • U : waveDomain V) : StateSpace V).disp.jet = c • U.1.disp.jet := by
            rw [Submodule.coe_smul, StateSpace.disp_smul, V1a0Energy.jet_smul]
          rw [(c • U).2.1.fluxDeriv_congr (U.2.1.smul c) hjet, HasW12Flux.fluxDeriv_smul] }

@[simp]
lemma waveOperator_domain : (waveOperator V).domain = waveDomain V := by rfl

lemma waveOperator_apply (U : (waveOperator V).domain) :
    waveOperator V U = StateSpace.mk (velLift U) U.2.1.fluxDeriv := by rfl

/-- Automatic validity of the weak-degeneration transmission and boundary conditions `(2.1a)`
(`main.tex:718-724`) for every `U ∈ D(\mathcal{A})`. -/
theorem waveDomain_weak_transmission (hweak : W.IsWeakDegeneration) (U : waveDomain V) :
    let uW := U.1.disp.toW1a
    traceLeftL D W uW = 0 ∧ traceRightL D W uW = 0 ∧
      (∃ L₁ : ℝ, Tendsto (leftRep D W uW) (𝓝[<] 1) (𝓝 L₁) ∧
        Tendsto (rightRep D W uW) (𝓝[>] 1) (𝓝 L₁)) ∧
      (∃ L₂ : ℝ, Tendsto (fun x ↦ W.a x * deriv (leftRep D W uW) x) (𝓝[<] 1) (𝓝 L₂) ∧
        Tendsto (fun x ↦ W.a x * deriv (rightRep D W uW) x) (𝓝[>] 1) (𝓝 L₂)) := by
  dsimp only
  have hu_h1a : U.1.disp.jet ∈ h1aSubmodule D W := by
    rw [h1aSubmodule_eq_w1aSubmodule hweak]
    exact U.1.disp.jet_mem_w1a
  have hu_w2a : U.1.disp.jet ∈ w2aSubmodule D W := ⟨U.1.disp.jet_mem_w1a, U.2.1⟩
  refine ⟨V1a0Energy.traceLeft_eq_zero _, V1a0Energy.traceRight_eq_zero _, ?_, ?_⟩
  · rw [V1a0Energy.toW1a_def]
    exact ⟨_, tendsto_rep_at_one_of_weak hweak hu_h1a⟩
  · rw [V1a0Energy.toW1a_def]
    exact ⟨_, tendsto_flux_at_one_of_mem_w2a hu_w2a⟩

/-- Automatic validity of the strong-degeneration boundary and zero-flux transmission conditions of
`(2.1b)` (`main.tex:729-735`) together with `(1.1.1a)` for every `U ∈ D(\mathcal{A})`. -/
theorem waveDomain_strong_transmission (hstrong : W.IsStrongDegeneration) (U : waveDomain V) :
    let uW := U.1.disp.toW1a
    traceLeftL D W uW = 0 ∧ traceRightL D W uW = 0 ∧
      Tendsto (fun x ↦ |x - 1| * (leftRep D W uW x) ^ 2) (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (fun x ↦ |x - 1| * (rightRep D W uW x) ^ 2) (𝓝[>] 1) (𝓝 0) ∧
      Tendsto (fun x ↦ W.a x * deriv (leftRep D W uW) x) (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (fun x ↦ W.a x * deriv (rightRep D W uW) x) (𝓝[>] 1) (𝓝 0) := by
  dsimp only
  have hu_v2a : U.1.disp.jet ∈ v2aSubmodule (V1aSpace.ofW1a D W) :=
    ⟨U.1.disp.jet_mem_w1a, U.2.1⟩
  obtain ⟨h1L, h1R⟩ :=
    tendsto_abs_sub_one_mul_rep_sq_at_one (V1aSpace.ofW1a D W) U.1.disp.jet_mem_w1a
  obtain ⟨-, hfL, hfR⟩ :=
    tendsto_flux_eq_zero_at_one_of_strong hstrong (V1aSpace.ofW1a D W) hu_v2a
  refine ⟨V1a0Energy.traceLeft_eq_zero _, V1a0Energy.traceRight_eq_zero _, ?_⟩
  rw [V1a0Energy.toW1a_def]
  exact ⟨h1L, h1R, hfL, hfR⟩

/-- **Formal Counterexample to the literal domain in `(2.1a)` and `(2.1b)`**
(`main.tex:717-735`): for *every* spatial domain `D` and *every* degenerate weight `W` (both weak
and strong degeneration!), there exists `u ∈ H¹_a(Ω) ∩ W²_a(Ω)` satisfying `u(d) = 0` and *all*
interior continuity / weighted-trace / zero-flux conditions of both `(2.1a)` and `(2.1b)`, yet
`u(c) > 0` so `u ∉ W¹_{a,0}(Ω)` (and `u ∉ V.submodule` for every `V : V1a0Space D W`). -/
theorem exists_literal_domain_2_1_not_mem_w1a0 (D : SpatialDomain) (W : DegenerateWeight D) :
    ∃ (u : WeightedH1Jet D W) (hu_w1a : u ∈ w1aSubmodule D W) (_ : HasW12Flux D W u),
      let uW : W1a D W := ⟨u, hu_w1a⟩
      u ∈ h1aSubmodule D W ∧
      traceRightL D W uW = 0 ∧
      Tendsto (leftRep D W uW) (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (rightRep D W uW) (𝓝[>] 1) (𝓝 0) ∧
      Tendsto (fun x ↦ Real.sqrt (W.a x) * leftRep D W uW x) (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (fun x ↦ Real.sqrt (W.a x) * rightRep D W uW x) (𝓝[>] 1) (𝓝 0) ∧
      Tendsto (fun x ↦ W.a x * deriv (leftRep D W uW) x) (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (fun x ↦ W.a x * deriv (rightRep D W uW) x) (𝓝[>] 1) (𝓝 0) ∧
      0 < traceLeftL D W uW ∧
      u ∉ w1a0Submodule D W := by
  let b : ℝ := (D.c + 1) / 2
  have hcb : D.c < b := by dsimp only [b]; linarith [D.hc_lt_one]
  have hb1 : b < 1 := by dsimp only [b]; linarith [D.hc_lt_one]
  have hbd : b < D.d := hb1.trans D.one_lt_hd
  let ψ : ℝ → ℝ := fun x ↦ if x ≤ b then -(b - x) ^ 2 else 0
  let ψ' : ℝ → ℝ := fun x ↦ if x ≤ b then 2 * (b - x) else 0
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (ψ' x) x := fun x ↦ by
    rcases lt_trichotomy x b with hlt | rfl | hgt
    · have hd : HasDerivAt (fun t : ℝ ↦ -(b - t) ^ 2) (2 * (b - x)) x :=
        ((((hasDerivAt_id x).const_sub b).pow 2).neg).congr_deriv (by rw [id_eq]; ring)
      have hev : ψ =ᶠ[𝓝 x] fun t : ℝ ↦ -(b - t) ^ 2 := by
        filter_upwards [Iio_mem_nhds hlt] with t ht
        simp [ψ, ht.le]
      exact (hd.congr_of_eventuallyEq hev).congr_deriv (by simp [ψ', hlt.le])
    · rw [hasDerivAt_iff_isLittleO_nhds_zero]
      refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : ℝ ↦ h ^ 2) ?_
        (by simpa using (Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2)))
      refine Asymptotics.isBigO_iff.2 ⟨1, Eventually.of_forall fun h ↦ ?_⟩
      have h0 : ψ b = 0 := by simp [ψ]
      have h0' : ψ' b = 0 := by simp [ψ']
      rw [h0, h0', sub_zero, smul_zero, sub_zero, one_mul]
      dsimp only [ψ]
      split_ifs with hh
      · have hsub : b - (b + h) = -h := by ring
        rw [hsub, neg_sq, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (sq_nonneg h)]
      · rw [norm_zero, Real.norm_eq_abs]
        exact abs_nonneg _
    · have hev : ψ =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt] with t ht
        simp [ψ, not_le.2 ht]
      exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).congr_deriv
        (by simp [ψ', not_le.2 hgt])
  have hψ'_cont : Continuous ψ' := by
    refine Continuous.if_le (by fun_prop) continuous_zero continuous_id continuous_const ?_
    intro x hx; subst hx; ring
  have hψ_ac : AbsolutelyContinuousOnInterval ψ D.c D.d := by
    have hint : IntervalIntegrable ψ' volume D.c D.d := hψ'_cont.intervalIntegrable D.c D.d
    have hac := (hint.absolutelyContinuousOnInterval_intervalIntegral'
      (by rw [uIcc_of_le D.c_le_d]; exact left_mem_Icc.2 D.c_le_d)).add
      ((LipschitzWith.const (ψ D.c)).lipschitzOnWith.absolutelyContinuousOnInterval)
    refine hac.congr fun x _ ↦ ?_
    dsimp only [Pi.add_apply]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := D.c) (b := x)
      (fun t _ ↦ hψ_deriv t) (hψ'_cont.intervalIntegrable D.c x)
    linarith
  have hψ'_memLp : MemLp (deriv ψ) 2 (volume.restrict (Ioo D.c D.d)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo D.c D.d)) := isFiniteMeasure_restrict_omega D
    have hbd_ψ' : ∀ x ∈ Icc D.c D.d, ‖deriv ψ x‖ ≤ 2 * (D.d - D.c) := fun x hx ↦ by
      rw [(hψ_deriv x).deriv]
      dsimp only [ψ']
      split_ifs with hxb
      · rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hxb])]
        linarith [hx.1, hbd]
      · simp [sub_nonneg.2 D.c_le_d]
    have hcont_d : Continuous (deriv ψ) := by
      have heq : deriv ψ = ψ' := funext fun x ↦ (hψ_deriv x).deriv
      rwa [heq]
    exact MemLp.of_bound hcont_d.aestronglyMeasurable (2 * (D.d - D.c))
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hbd_ψ' x (Ioo_subset_Icc_self hx))
  obtain ⟨F_w1p, hFv, -⟩ := hψ_ac.exists_w1p_value_gradient_ae_eq hψ'_memLp
  have hsub_cb : Icc D.c b ⊆ D.omegaClosure \ {1} := fun s hs ↦
    ⟨⟨hs.1, hs.2.trans (hb1.le.trans D.one_lt_hd.le)⟩, fun h ↦ by linarith [h ▸ hs.2, hb1]⟩
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.2 fun x ↦ (hψ_deriv x).continuousAt
  let a_proj : ℝ → ℝ := fun s ↦ W.a (projIcc D.c b hcb.le s)
  have ha_proj_cont : Continuous a_proj :=
    (W.a_continuousOn.mono (hsub_cb.trans sdiff_subset)).comp_continuous
      (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (projIcc D.c b hcb.le s).2
  have ha_proj_pos : ∀ s : ℝ, 0 < a_proj s := fun s ↦ by
    have hmem := hsub_cb (projIcc D.c b hcb.le s).2
    exact W.a_pos _ hmem.1 hmem.2
  let g : ℝ → ℝ := fun s ↦ ψ s / a_proj s
  have hg_cont : Continuous g := hψ_cont.div ha_proj_cont fun s ↦ (ha_proj_pos s).ne'
  let ufun : ℝ → ℝ := fun x ↦ ∫ s in b..x, g s
  have hufun_deriv : ∀ x : ℝ, HasDerivAt ufun (g x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable b x)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hg_cont.continuousAt
  have hufun_ac : AbsolutelyContinuousOnInterval ufun D.c D.d := by
    have hint : IntervalIntegrable g volume D.c D.d := hg_cont.intervalIntegrable D.c D.d
    have hac := (hint.absolutelyContinuousOnInterval_intervalIntegral'
      (by rw [uIcc_of_le D.c_le_d]; exact left_mem_Icc.2 D.c_le_d)).add
      ((LipschitzWith.const (ufun D.c)).lipschitzOnWith.absolutelyContinuousOnInterval)
    refine hac.congr fun x _ ↦ ?_
    dsimp only [Pi.add_apply]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := D.c) (b := x)
      (fun t _ ↦ hufun_deriv t) (hg_cont.intervalIntegrable D.c x)
    linarith
  have hg_memLp : MemLp (deriv ufun) 2 (volume.restrict (Ioo D.c D.d)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo D.c D.d)) := isFiniteMeasure_restrict_omega D
    have hcont_d : Continuous (deriv ufun) := by
      have heq : deriv ufun = g := funext fun x ↦ (hufun_deriv x).deriv
      rwa [heq]
    obtain ⟨x₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨D.c, left_mem_Icc.2 D.c_le_d⟩
      hcont_d.norm.continuousOn
    exact MemLp.of_bound hcont_d.aestronglyMeasurable ‖deriv ufun x₀‖
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hmax (Ioo_subset_Icc_self hx))
  obtain ⟨u_w1p0, huv_ae, hug_ae⟩ := hufun_ac.exists_w1p_value_gradient_ae_eq hg_memLp
  let u_w1p : W1p volume D.omegaOpens 2 := u_w1p0
  let u : WeightedH1Jet D W := WeightedH1Jet.ofW1pL D W u_w1p
  have hu_h1a : u ∈ h1aSubmodule D W := ofW1pL_mem_h1aSubmodule u_w1p
  have hu_w1a : u ∈ w1aSubmodule D W := h1aSubmodule_le_w1aSubmodule hu_h1a
  let uW : W1a D W := ⟨u, hu_w1a⟩
  have hu_val_ae : (u.value : ℝ → ℝ) =ᵐ[volume.restrict D.omega] ufun := by
    have hval : u.value = W1p.value u_w1p := WeightedH1Jet.ofW1pL_value (D := D) (W := W) u_w1p
    rw [hval]
    exact huv_ae
  have hu_der_ae : (u.deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega] g := by
    refine EventuallyEq.trans
      ((restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
        (WeightedH1Jet.ofW1pL_deriv_ae (D := D) (W := W) u_w1p)) ?_
    exact hug_ae.trans (Eventually.of_forall fun x ↦ (hufun_deriv x).deriv)
  have hu_flux : HasW12Flux D W u := by
    rw [hasW12Flux_iff]
    refine ⟨F_w1p, ?_⟩
    refine (hFv : (W1p.value F_w1p : ℝ → ℝ) =ᵐ[volume.restrict D.omega] ψ).trans ?_
    filter_upwards [hu_der_ae, ae_restrict_mem measurableSet_Ioo] with x hx_d hx_om
    rw [hx_d]
    dsimp only [g, ψ]
    split_ifs with hxb
    · have hmem_cb : x ∈ Icc D.c b := ⟨hx_om.1.le, hxb⟩
      have hap : a_proj x = W.a x := by simp [a_proj, projIcc_of_mem hcb.le hmem_cb]
      have hax_ne : W.a x ≠ 0 := by
        have h := ha_proj_pos x; rw [hap] at h; exact h.ne'
      rw [hap, mul_div_cancel₀ _ hax_ne]
    · simp
  have hufun_zero_ge_b : ∀ x : ℝ, b ≤ x → ufun x = 0 := fun x hbx ↦ by
    dsimp only [ufun]
    rw [intervalIntegral.integral_of_le hbx]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hsb : b < s := hs.1
    simp [g, ψ, not_le.2 hsb]
  have hleftRep_eq : ∀ x ∈ D.omega1, leftRep D W uW x = ufun x := fun x hx ↦ by
    let b' : ℝ := (max b x + 1) / 2
    have hxb' : x < b' := by dsimp only [b']; linarith [hx.2, le_max_right b x]
    have hcb' : D.c < b' := hx.1.trans_lt hxb'
    have hb'1 : b' < 1 := by dsimp only [b']; linarith [hb1, hx.2, max_lt hb1 hx.2]
    have hae_cc : leftRep D W uW =ᵐ[volume.restrict (Icc D.c b')] ufun := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact ((leftRep_ae_eq_value D W uW).filter_mono
        (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hb'1.le) le_rfl))).trans
        (hu_val_ae.filter_mono
          (ae_mono (Measure.restrict_mono
            (Ioo_subset_Ioo_right (hb'1.le.trans D.one_lt_hd.le)) le_rfl)))
    exact Measure.eqOn_Icc_of_ae_eq volume hcb'.ne hae_cc
      ((leftRep_continuousOn D W uW).mono fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hb'1⟩)
      (continuous_iff_continuousAt.2 fun t ↦ (hufun_deriv t).continuousAt).continuousOn
      ⟨hx.1, hxb'.le⟩
  have hrightRep_eq : ∀ x ∈ D.omega2, rightRep D W uW x = 0 := fun x hx ↦ by
    let a' : ℝ := (1 + x) / 2
    have ha'1 : 1 < a' := by dsimp only [a']; linarith [hx.1]
    have ha'x : a' < x := by dsimp only [a']; linarith [hx.1]
    have ha'd : a' < D.d := ha'x.trans_le hx.2
    have hae_cc : rightRep D W uW =ᵐ[volume.restrict (Icc a' D.d)] (fun _ ↦ (0 : ℝ)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      refine ((rightRep_ae_eq_value D W uW).filter_mono
        (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left ha'1.le) le_rfl))).trans ?_
      refine (hu_val_ae.filter_mono
        (ae_mono (Measure.restrict_mono
          (Ioo_subset_Ioo_left (D.hc_lt_one.le.trans ha'1.le)) le_rfl))).trans ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hufun_zero_ge_b t (hb1.le.trans (ha'1.le.trans ht.1.le))
    exact Measure.eqOn_Icc_of_ae_eq volume ha'd.ne hae_cc
      ((rightRep_continuousOn D W uW).mono fun _ ht ↦ ⟨ha'1.trans_le ht.1, ht.2⟩)
      continuousOn_const ⟨ha'x.le, hx.2⟩
  have htr_d : traceRightL D W uW = 0 := by
    rw [← rightRep_d D W uW]
    exact hrightRep_eq D.d ⟨D.one_lt_hd, le_rfl⟩
  have htr_c_pos : 0 < traceLeftL D W uW := by
    rw [← leftRep_c D W uW, hleftRep_eq D.c ⟨le_rfl, D.hc_lt_one⟩]
    dsimp only [ufun]
    rw [intervalIntegral.integral_symm D.c b]
    have hpos_int : ∫ s in D.c..b, -g s = -∫ s in D.c..b, g s := intervalIntegral.integral_neg
    rw [← hpos_int, intervalIntegral.integral_of_le hcb.le]
    let mpt : ℝ := (D.c + b) / 2
    let r : ℝ := (b - D.c) / 4
    have hr_pos : 0 < r := by dsimp only [r]; linarith [hcb]
    have hsub_ball : Icc (mpt - r) (mpt + r) ⊆ Ioc D.c b := fun s hs ↦ by
      refine ⟨?_, ?_⟩ <;> dsimp only [mpt, r] at hs <;> linarith [hs.1, hs.2, hcb]
    have hmpt_mem : mpt ∈ Icc (mpt - r) (mpt + r) :=
      ⟨by linarith [hr_pos], by linarith [hr_pos]⟩
    obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨mpt, hmpt_mem⟩ (hg_cont.neg.continuousOn (s := Icc (mpt - r) (mpt + r)))
    have hs₀_pos : 0 < -g s₀ := by
      have hs_cb : s₀ ∈ Icc D.c b := Ioc_subset_Icc_self (hsub_ball hs₀_mem)
      have hs_lt_b : s₀ < b := by
        have h2 := hs₀_mem.2
        dsimp only [mpt, r] at h2
        linarith [hcb]
      dsimp only [g, ψ]
      simp only [hs_cb.2, ↓reduceIte, neg_div, neg_neg]
      exact div_pos (sq_pos_of_pos (sub_pos.2 hs_lt_b)) (ha_proj_pos s₀)
    have hlow : (2 * r) * (-g s₀) ≤ ∫ s in Ioc D.c b, -g s := by
      calc
        (2 * r) * (-g s₀) = ∫ _ in Icc (mpt - r) (mpt + r), (-g s₀) := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith [hr_pos]), smul_eq_mul]
          ring
        _ ≤ ∫ s in Icc (mpt - r) (mpt + r), -g s :=
          setIntegral_mono_on
            (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
            (hg_cont.neg.integrableOn_Icc) measurableSet_Icc fun s hs ↦ hs₀_min hs
        _ ≤ ∫ s in Ioc D.c b, -g s :=
          setIntegral_mono_set (hg_cont.neg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
              dsimp only [g, ψ]
              simp only [hs.2, ↓reduceIte, neg_div, neg_neg]
              exact div_nonneg (sq_nonneg _) (ha_proj_pos s).le)
            (Eventually.of_forall hsub_ball)
    exact lt_of_lt_of_le (mul_pos (by linarith [hr_pos]) hs₀_pos) hlow
  have hnot_w1a0 : u ∉ w1a0Submodule D W := fun hmem ↦
    htr_c_pos.ne' (traceLeftL_eq_zero_of_mem_w1a0 hmem)
  have hL_ev0 : leftRep D W uW =ᶠ[𝓝[<] 1] fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsLT hb1] with x hx
    rw [hleftRep_eq x ⟨(hcb.trans hx.1).le, hx.2⟩]
    exact hufun_zero_ge_b x hx.1.le
  have hR_ev0 : rightRep D W uW =ᶠ[𝓝[>] 1] fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT D.one_lt_hd] with x hx
    exact hrightRep_eq x ⟨hx.1, hx.2.le⟩
  have hdL_ev0 : (fun x ↦ W.a x * deriv (leftRep D W uW) x) =ᶠ[𝓝[<] 1] fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsLT hb1] with x hx
    have hloc : leftRep D W uW =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      rw [hleftRep_eq t ⟨(hcb.trans ht.1).le, ht.2⟩]
      exact hufun_zero_ge_b t ht.1.le
    change W.a x * deriv (leftRep D W uW) x = 0
    rw [hloc.deriv_eq, deriv_const, mul_zero]
  have hdR_ev0 : (fun x ↦ W.a x * deriv (rightRep D W uW) x) =ᶠ[𝓝[>] 1] fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT D.one_lt_hd] with x hx
    have hloc : rightRep D W uW =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      exact hrightRep_eq t ⟨ht.1, ht.2.le⟩
    change W.a x * deriv (rightRep D W uW) x = 0
    rw [hloc.deriv_eq, deriv_const, mul_zero]
  refine ⟨u, hu_w1a, hu_flux, hu_h1a, htr_d,
    tendsto_const_nhds.congr' hL_ev0.symm,
    tendsto_const_nhds.congr' hR_ev0.symm,
    tendsto_const_nhds.congr' (hL_ev0.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, mul_zero]),
    tendsto_const_nhds.congr' (hR_ev0.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, mul_zero]),
    tendsto_const_nhds.congr' hdL_ev0.symm,
    tendsto_const_nhds.congr' hdR_ev0.symm,
    htr_c_pos, hnot_w1a0⟩

/-! ### Skew-symmetry, skew-adjointness `\mathcal{A}^* = -\mathcal{A}`, and `Lemma 2.1.2` -/

/-- Density of `D(\mathcal{A})` in `StateSpace V = \mathcal{H}_a` (`main.tex:790`). -/
theorem dense_waveDomain : Dense (waveDomain V : Set (StateSpace V)) := by
  intro U
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨u, hu_mem, hu_dist⟩ := Metric.mem_closure_iff.1
    (dense_fluxEnergySubmodule V U.disp) (ε / 2) hε2
  obtain ⟨f, ⟨v, rfl⟩, hv_dist⟩ := Metric.mem_closure_iff.1
    (denseRange_valueCLM V U.vel) (ε / 2) hε2
  refine ⟨StateSpace.mk u (V1a0Energy.valueCLM V v), ⟨hu_mem, v, rfl⟩, ?_⟩
  rw [dist_eq_norm] at hu_dist hv_dist ⊢
  have hsq : ‖U - StateSpace.mk u (V1a0Energy.valueCLM V v)‖ ^ 2 ≤
      (‖U.disp - u‖ + ‖U.vel - V1a0Energy.valueCLM V v‖) ^ 2 := by
    rw [StateSpace.norm_sq_eq, StateSpace.disp_sub, StateSpace.disp_mk,
      StateSpace.vel_sub, StateSpace.vel_mk]
    nlinarith [norm_nonneg (U.disp - u), norm_nonneg (U.vel - V1a0Energy.valueCLM V v)]
  have hle := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  linarith

/-- Skew-symmetry of `\mathcal{A}` on `D(\mathcal{A})` (`main.tex:752-783`):
`⟪\mathcal{A} U, Z⟫_{\mathcal{H}_a} = -⟪U, \mathcal{A} Z⟫_{\mathcal{H}_a}`. -/
theorem inner_waveOperator_eq_neg (U Z : (waveOperator V).domain) :
    ⟪waveOperator V U, (Z : StateSpace V)⟫_ℝ = -⟪(U : StateSpace V), waveOperator V Z⟫_ℝ := by
  rw [waveOperator_apply, waveOperator_apply, StateSpace.inner_eq, StateSpace.inner_eq,
    StateSpace.disp_mk, StateSpace.vel_mk, StateSpace.disp_mk, StateSpace.vel_mk]
  have hibpU := integral_fluxDeriv_mul_add_weighted_deriv_eq_boundary
    (φ := U.1.disp.jet) (y := (velLift Z).jet)
    ⟨U.1.disp.jet_mem_w1a, U.2.1⟩ (velLift Z).jet_mem_w1a
  have hibpZ := integral_fluxDeriv_mul_add_weighted_deriv_eq_boundary
    (φ := Z.1.disp.jet) (y := (velLift U).jet)
    ⟨Z.1.disp.jet_mem_w1a, Z.2.1⟩ (velLift U).jet_mem_w1a
  dsimp only at hibpU hibpZ
  have htr_Z_d : traceRightL D W ⟨(velLift Z).jet, (velLift Z).jet_mem_w1a⟩ = 0 := by
    rw [← V1a0Energy.toW1a_def]; exact V1a0Energy.traceRight_eq_zero (velLift Z)
  have htr_Z_c : traceLeftL D W ⟨(velLift Z).jet, (velLift Z).jet_mem_w1a⟩ = 0 := by
    rw [← V1a0Energy.toW1a_def]; exact V1a0Energy.traceLeft_eq_zero (velLift Z)
  have htr_U_d : traceRightL D W ⟨(velLift U).jet, (velLift U).jet_mem_w1a⟩ = 0 := by
    rw [← V1a0Energy.toW1a_def]; exact V1a0Energy.traceRight_eq_zero (velLift U)
  have htr_U_c : traceLeftL D W ⟨(velLift U).jet, (velLift U).jet_mem_w1a⟩ = 0 := by
    rw [← V1a0Energy.toW1a_def]; exact V1a0Energy.traceLeft_eq_zero (velLift U)
  rw [htr_Z_d, htr_Z_c, mul_zero, mul_zero, sub_self] at hibpU
  rw [htr_U_d, htr_U_c, mul_zero, mul_zero, sub_self] at hibpZ
  have h1 : ⟪velLift U, Z.1.disp⟫_ℝ =
      ∫ x in D.omega, W.a x * (Z.1.disp.jet.deriv x * (velLift U).jet.deriv x) := by
    rw [real_inner_comm, V1a0Energy.inner_eq_integral]
  have h2 : ⟪U.2.1.fluxDeriv, Z.1.vel⟫_ℝ =
      ∫ x in D.omega, U.2.1.fluxDeriv x * (velLift Z).jet.value x := by
    rw [← valueCLM_velLift Z, V1a0Energy.valueCLM_apply, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
  have h3 : ⟪U.1.disp, velLift Z⟫_ℝ =
      ∫ x in D.omega, W.a x * (U.1.disp.jet.deriv x * (velLift Z).jet.deriv x) :=
    V1a0Energy.inner_eq_integral _ _
  have h4 : ⟪U.1.vel, Z.2.1.fluxDeriv⟫_ℝ =
      ∫ x in D.omega, Z.2.1.fluxDeriv x * (velLift U).jet.value x := by
    rw [real_inner_comm, ← valueCLM_velLift U, V1a0Energy.valueCLM_apply, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
  rw [h1, h2, h3, h4]
  linarith

/-- Quadratic form identity `⟪\mathcal{A} U, U⟫_{\mathcal{H}_a} = 0` (`(2.22)`, `main.tex:824`). -/
theorem inner_waveOperator_self (U : (waveOperator V).domain) :
    ⟪waveOperator V U, (U : StateSpace V)⟫_ℝ = 0 := by
  have h := inner_waveOperator_eq_neg V U U
  have hc : ⟪(U : StateSpace V), waveOperator V U⟫_ℝ = ⟪waveOperator V U, (U : StateSpace V)⟫_ℝ :=
    real_inner_comm _ _
  linarith

/-- Dissipativity of `\mathcal{A}` on `\mathcal{H}_a` (`main.tex:825`). -/
theorem isDissipative_waveOperator : IsDissipative (waveOperator V) := by
  rw [isDissipative_iff_real_inner_nonpos]
  intro U
  rw [inner_waveOperator_self]

/-- Dissipativity of `-\mathcal{A}` on `\mathcal{H}_a`. -/
theorem isDissipative_neg_waveOperator : IsDissipative (-waveOperator V) := by
  rw [isDissipative_iff_real_inner_nonpos]
  intro U
  have hmem : (U : StateSpace V) ∈ (waveOperator V).domain := U.2
  have heq : (-waveOperator V) U = -waveOperator V ⟨U.1, hmem⟩ := rfl
  rw [heq, inner_neg_left, inner_waveOperator_self V ⟨U.1, hmem⟩, neg_zero]

/-- Surjectivity of `I - \mathcal{A}` onto `\mathcal{H}_a` (`main.tex:826-848`). -/
theorem one_smul_sub_waveOperator_surjective :
    Function.Surjective fun U : (waveOperator V).domain ↦
      (1 : ℝ) • (U : StateSpace V) - waveOperator V U := by
  intro F
  obtain ⟨u, hu_flux, hu_eq⟩ := exists_helmholtz_eq V (V1a0Energy.valueCLM V F.disp + F.vel)
  let v : V1a0Energy V := u - F.disp
  let U₀ : StateSpace V := StateSpace.mk u (V1a0Energy.valueCLM V v)
  have hU_dom : U₀ ∈ waveDomain V := ⟨hu_flux, v, rfl⟩
  have hU_mem : U₀ ∈ (waveOperator V).domain := hU_dom
  refine ⟨⟨U₀, hU_mem⟩, ?_⟩
  dsimp only
  have hw_eq : waveOperator V ⟨U₀, hU_mem⟩ = StateSpace.mk v hu_flux.fluxDeriv := by
    rw [waveOperator_apply]
    have hv_lift : velLift ⟨U₀, hU_dom⟩ = v := velLift_eq_of_eq ⟨U₀, hU_dom⟩ rfl
    have hfd : (⟨U₀, hU_dom⟩ : waveDomain V).2.1.fluxDeriv = hu_flux.fluxDeriv :=
      HasW12Flux.fluxDeriv_congr _ hu_flux rfl
    exact StateSpace.ext hv_lift hfd
  rw [one_smul, hw_eq]
  apply StateSpace.ext
  · rw [StateSpace.disp_sub, StateSpace.disp_mk, StateSpace.disp_mk]
    dsimp only [v]
    abel
  · rw [StateSpace.vel_sub, StateSpace.vel_mk, StateSpace.vel_mk]
    dsimp only [v]
    rw [map_sub]
    calc
      V1a0Energy.valueCLM V u - V1a0Energy.valueCLM V F.disp - hu_flux.fluxDeriv
          = (V1a0Energy.valueCLM V u - hu_flux.fluxDeriv) - V1a0Energy.valueCLM V F.disp := by abel
      _ = (V1a0Energy.valueCLM V F.disp + F.vel) - V1a0Energy.valueCLM V F.disp := by rw [hu_eq]
      _ = F.vel := add_sub_cancel_left _ _

/-- Surjectivity of `I + \mathcal{A} = I - (-\mathcal{A})` onto `\mathcal{H}_a`. -/
theorem one_smul_sub_neg_waveOperator_surjective :
    Function.Surjective fun U : (-waveOperator V).domain ↦
      (1 : ℝ) • (U : StateSpace V) - (-waveOperator V) U := by
  intro F
  obtain ⟨u, hu_flux, hu_eq⟩ := exists_helmholtz_eq V (V1a0Energy.valueCLM V F.disp - F.vel)
  let v : V1a0Energy V := F.disp - u
  let U₀ : StateSpace V := StateSpace.mk u (V1a0Energy.valueCLM V v)
  have hU_dom : U₀ ∈ waveDomain V := ⟨hu_flux, v, rfl⟩
  have hU_mem : U₀ ∈ (-waveOperator V).domain := hU_dom
  refine ⟨⟨U₀, hU_mem⟩, ?_⟩
  dsimp only
  have hU_mem' : U₀ ∈ (waveOperator V).domain := hU_dom
  have hneg_eq : (-waveOperator V) ⟨U₀, hU_mem⟩ = -waveOperator V ⟨U₀, hU_mem'⟩ := rfl
  have hw_eq : waveOperator V ⟨U₀, hU_mem'⟩ = StateSpace.mk v hu_flux.fluxDeriv := by
    rw [waveOperator_apply]
    have hv_lift : velLift ⟨U₀, hU_dom⟩ = v := velLift_eq_of_eq ⟨U₀, hU_dom⟩ rfl
    have hfd : (⟨U₀, hU_dom⟩ : waveDomain V).2.1.fluxDeriv = hu_flux.fluxDeriv :=
      HasW12Flux.fluxDeriv_congr _ hu_flux rfl
    exact StateSpace.ext hv_lift hfd
  rw [one_smul, hneg_eq, sub_neg_eq_add, hw_eq]
  apply StateSpace.ext
  · rw [StateSpace.disp_add, StateSpace.disp_mk, StateSpace.disp_mk]
    dsimp only [v]
    abel
  · rw [StateSpace.vel_add, StateSpace.vel_mk, StateSpace.vel_mk]
    dsimp only [v]
    rw [map_sub]
    calc
      V1a0Energy.valueCLM V F.disp - V1a0Energy.valueCLM V u + hu_flux.fluxDeriv
          = V1a0Energy.valueCLM V F.disp - (V1a0Energy.valueCLM V u - hu_flux.fluxDeriv) := by abel
      _ = V1a0Energy.valueCLM V F.disp - (V1a0Energy.valueCLM V F.disp - F.vel) := by rw [hu_eq]
      _ = F.vel := sub_sub_cancel _ _

/-- Maximal dissipativity of `\mathcal{A}` (`main.tex:820-849`). -/
theorem isMDissipative_waveOperator : IsMDissipative (waveOperator V) :=
  (isDissipative_waveOperator V).isMDissipative one_pos (one_smul_sub_waveOperator_surjective V)

/-- Maximal dissipativity of `-\mathcal{A}`. -/
theorem isMDissipative_neg_waveOperator : IsMDissipative (-waveOperator V) :=
  (isDissipative_neg_waveOperator V).isMDissipative one_pos
    (one_smul_sub_neg_waveOperator_surjective V)

/-- Skew-adjointness `\mathcal{A}^* = -\mathcal{A}` (`main.tex:785`). -/
theorem waveOperator_adjoint_eq_neg : (waveOperator V).adjoint = -waveOperator V := by
  have hd : Dense ((waveOperator V).domain : Set (StateSpace V)) := dense_waveDomain V
  have hformal : (-waveOperator V).IsFormalAdjoint (waveOperator V) := by
    intro U Z
    have hU : (U : StateSpace V) ∈ (waveOperator V).domain := U.2
    have heq : (-waveOperator V) U = -waveOperator V ⟨U.1, hU⟩ := rfl
    rw [heq, inner_neg_left, inner_waveOperator_eq_neg V ⟨U.1, hU⟩ Z, neg_neg]
  have hle : -waveOperator V ≤ (waveOperator V).adjoint := hformal.symm.le_adjoint hd
  have hdom_eq : ((waveOperator V).adjoint).domain = (-waveOperator V).domain := by
    refine le_antisymm ?_ hle.1
    intro Y hY
    let Z : StateSpace V := (waveOperator V).adjoint ⟨Y, hY⟩
    have hZ_adj : ∀ X : (waveOperator V).domain,
        ⟪Z, (X : StateSpace V)⟫_ℝ = ⟪Y, waveOperator V X⟫_ℝ :=
      fun X ↦ (waveOperator V).adjoint_isFormalAdjoint hd ⟨Y, hY⟩ X
    obtain ⟨X₀, hX₀⟩ := one_smul_sub_neg_waveOperator_surjective V (Y - Z)
    dsimp only at hX₀
    have hX₀_mem : (X₀ : StateSpace V) ∈ (waveOperator V).domain := X₀.2
    let X₀' : (waveOperator V).domain := ⟨X₀.1, hX₀_mem⟩
    have hneg_eq : (-waveOperator V) X₀ = -waveOperator V X₀' := rfl
    have hX₀_eq : (X₀' : StateSpace V) + waveOperator V X₀' = Y - Z := by
      rw [one_smul, hneg_eq, sub_neg_eq_add] at hX₀
      exact hX₀
    have horth : ∀ X : (waveOperator V).domain,
        ⟪Y - (X₀' : StateSpace V), (X : StateSpace V) - waveOperator V X⟫_ℝ = 0 := fun X ↦ by
      have hskew := inner_waveOperator_eq_neg V X₀' X
      have hcomm : ⟪(X₀' : StateSpace V), waveOperator V X⟫_ℝ =
          -⟪waveOperator V X₀', (X : StateSpace V)⟫_ℝ := by linarith
      have hexp1 : ⟪Y - (X₀' : StateSpace V), (X : StateSpace V) - waveOperator V X⟫_ℝ =
          ⟪Y - (X₀' : StateSpace V), (X : StateSpace V)⟫_ℝ -
            ⟪Y, waveOperator V X⟫_ℝ + ⟪(X₀' : StateSpace V), waveOperator V X⟫_ℝ := by
        rw [inner_sub_right, inner_sub_left (x := Y) (y := (X₀' : StateSpace V))
          (z := waveOperator V X)]
        linarith
      have hexp2 : ⟪(Y - (X₀' : StateSpace V)) - Z - waveOperator V X₀', (X : StateSpace V)⟫_ℝ =
          ⟪Y - (X₀' : StateSpace V), (X : StateSpace V)⟫_ℝ -
            ⟪Z, (X : StateSpace V)⟫_ℝ - ⟪waveOperator V X₀', (X : StateSpace V)⟫_ℝ := by
        rw [inner_sub_left, inner_sub_left]
      have hzero : (Y - (X₀' : StateSpace V)) - Z - waveOperator V X₀' = 0 := by
        calc
          Y - (X₀' : StateSpace V) - Z - waveOperator V X₀'
              = (Y - Z) - ((X₀' : StateSpace V) + waveOperator V X₀') := by abel
          _ = 0 := sub_eq_zero.2 hX₀_eq.symm
      have h0_in : ⟪(Y - (X₀' : StateSpace V)) - Z - waveOperator V X₀', (X : StateSpace V)⟫_ℝ =
          0 := by rw [hzero, inner_zero_left]
      linarith [hZ_adj X]
    obtain ⟨X₁, hX₁⟩ := one_smul_sub_waveOperator_surjective V (Y - (X₀' : StateSpace V))
    dsimp only at hX₁
    rw [one_smul] at hX₁
    have hself : ⟪Y - (X₀' : StateSpace V), Y - (X₀' : StateSpace V)⟫_ℝ = 0 := by
      have h := horth X₁
      rwa [hX₁] at h
    have hY_eq : Y = (X₀' : StateSpace V) := sub_eq_zero.1 (inner_self_eq_zero.1 hself)
    rw [hY_eq]
    exact X₀.2
  refine LinearPMap.ext hdom_eq fun x hf hg ↦ ?_
  exact (@hle.2 ⟨x, hg⟩ ⟨x, hf⟩ rfl).symm

/-- `Lemma 2.1.2` (`main.tex:813-818`): `\mathcal{A}` generates a strongly continuous semigroup of
contractions `waveSemigroup V` on `\mathcal{H}_a = StateSpace V`. -/
def waveSemigroup : ContractionSemigroup (StateSpace V) :=
  (isMDissipative_waveOperator V).yosidaLimitSemigroup (dense_waveDomain V)

@[simp]
theorem waveSemigroup_generator :
    (waveSemigroup V).toStronglyContinuousSemigroup.generator = waveOperator V :=
  (isMDissipative_waveOperator V).yosidaLimitSemigroup_generator (dense_waveDomain V)

/-- Backward contraction semigroup generated by `-\mathcal{A}`. -/
def waveBackwardSemigroup : ContractionSemigroup (StateSpace V) :=
  (isMDissipative_neg_waveOperator V).yosidaLimitSemigroup (by
    change Dense ((waveDomain V : Set (StateSpace V)))
    exact dense_waveDomain V)

@[simp]
theorem waveBackwardSemigroup_generator :
    (waveBackwardSemigroup V).toStronglyContinuousSemigroup.generator = -waveOperator V :=
  (isMDissipative_neg_waveOperator V).yosidaLimitSemigroup_generator (by
    change Dense ((waveDomain V : Set (StateSpace V)))
    exact dense_waveDomain V)

/-- Two-sided strongly continuous group of isometries `e^{t\mathcal{A}}` on `\mathcal{H}_a`
generated by `\mathcal{A}` (`main.tex:785-792`). -/
def waveGroup : StronglyContinuousGroup (StateSpace V) :=
  (waveSemigroup V).toStronglyContinuousSemigroup.toGroupOfInverse
    (waveBackwardSemigroup V).toStronglyContinuousSemigroup
    (StronglyContinuousSemigroup.comp_eq_id_of_generator_eq_neg (by
      rw [waveBackwardSemigroup_generator, waveSemigroup_generator]))
    (StronglyContinuousSemigroup.comp_eq_id_of_generator_eq_neg' (by
      rw [waveBackwardSemigroup_generator, waveSemigroup_generator]))

@[simp]
theorem waveGroup_toSemigroup :
    (waveGroup V).toSemigroup = (waveSemigroup V).toStronglyContinuousSemigroup := by
  unfold waveGroup
  exact StronglyContinuousSemigroup.toGroupOfInverse_toSemigroup _ _ _ _

@[simp]
theorem waveGroup_reflect_toSemigroup :
    (waveGroup V).reflect.toSemigroup =
      (waveBackwardSemigroup V).toStronglyContinuousSemigroup := by
  unfold waveGroup
  exact StronglyContinuousSemigroup.toGroupOfInverse_reflect_toSemigroup _ _ _ _

@[simp]
theorem waveGroup_generator : (waveGroup V).generator = waveOperator V := by
  rw [StronglyContinuousGroup.generator_def, waveGroup_toSemigroup, waveSemigroup_generator]

@[simp]
theorem waveGroup_domain : (waveGroup V).domain = waveDomain V := by
  rw [← (waveGroup V).generator_domain, waveGroup_generator, waveOperator_domain]

theorem norm_waveGroup_le_one (t : ℝ) : ‖waveGroup V t‖ ≤ 1 := by
  unfold waveGroup
  rcases le_or_gt 0 t with ht | ht
  · rw [StronglyContinuousSemigroup.toGroupOfInverse_apply_of_nonneg _ _ _ _ ht]
    exact (waveSemigroup V).contracting_real t
  · rw [StronglyContinuousSemigroup.toGroupOfInverse_apply_of_nonpos _ _ _ _ ht.le]
    exact (waveBackwardSemigroup V).contracting_real (-t)

/-- Every operator `waveGroup V t` (`t ∈ ℝ`) is a norm-preserving linear isometry on
`\mathcal{H}_a` (`main.tex:791-792`). -/
theorem norm_waveGroup_apply (t : ℝ) (U₀ : StateSpace V) :
    ‖waveGroup V t U₀‖ = ‖U₀‖ :=
  (waveGroup V).norm_map_apply_eq_of_norm_le_one t
    (norm_waveGroup_le_one V t) (norm_waveGroup_le_one V (-t)) U₀

theorem isometry_waveGroup (t : ℝ) : Isometry (waveGroup V t) :=
  (waveGroup V).isometry_of_forall_norm_le_one (norm_waveGroup_le_one V) t

/-! ### Mild & classical solutions (`(2.4aa)`, `(2.5.a)`–`(2.5.d)`) and `Proposition 2.2` -/

/-- For every initial state `U₀ = [y₀; y₁] ∈ V¹_{a,0}(Ω) × L²(Ω)`, the orbit `t ↦ waveGroup V t U₀`
is the unique mild solution of the Cauchy problem `(2.4aa)` (`main.tex:701, 795-797`). -/
theorem isMildSolution_waveGroup (U₀ : StateSpace V) :
    IsMildSolution (waveOperator V) U₀ (fun t ↦ waveGroup V t U₀) ∧
      ∀ U : ℝ → StateSpace V, IsMildSolution (waveOperator V) U₀ U →
        EqOn U (fun t ↦ waveGroup V t U₀) (Ici 0) := by
  have hmild0 := (waveGroup V).toSemigroup.isMildSolution_realOperator U₀
  rw [← StronglyContinuousGroup.generator_def, waveGroup_generator] at hmild0
  have hcongr : ∀ t ≥ (0 : ℝ), (waveGroup V).toSemigroup.realOperator t U₀ =
      waveGroup V t U₀ := fun t ht ↦
    congrArg (fun L : StateSpace V →L[ℝ] StateSpace V ↦ L U₀)
      ((waveGroup V).toSemigroup_realOperator_of_nonneg ht)
  have heqOn : EqOn (fun t ↦ (waveGroup V).toSemigroup.realOperator t U₀)
      (fun t ↦ waveGroup V t U₀) (Ici 0) := fun t ht ↦ hcongr t ht
  have hmild : IsMildSolution (waveOperator V) U₀ (fun t ↦ waveGroup V t U₀) := by
    rw [isMildSolution_iff] at hmild0 ⊢
    refine ⟨hmild0.1, hmild0.2.1.congr heqOn.symm, ?_, fun t ht ↦ ?_⟩
    · rw [← hcongr 0 le_rfl]; exact hmild0.2.2.1
    · have h_int : ∫ s in Ioc 0 t, waveGroup V s U₀ =
          ∫ s in Ioc 0 t, (waveGroup V).toSemigroup.realOperator s U₀ :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (hcongr s hs.1.le).symm
      obtain ⟨hmem, heq⟩ := hmild0.2.2.2 t ht
      refine ⟨h_int ▸ hmem, ?_⟩
      have hsub : (⟨∫ s in Ioc 0 t, waveGroup V s U₀, h_int ▸ hmem⟩ :
          (waveOperator V).domain) = ⟨_, hmem⟩ := Subtype.ext h_int
      rw [hsub, heq, hcongr t ht]
  refine ⟨hmild, fun U hU t ht ↦ ?_⟩
  have hU' : IsMildSolution (waveGroup V).toSemigroup.generator U₀ U := by
    rwa [← StronglyContinuousGroup.generator_def, waveGroup_generator]
  have hm' : IsMildSolution (waveGroup V).toSemigroup.generator U₀ (fun s ↦ waveGroup V s U₀) := by
    rwa [← StronglyContinuousGroup.generator_def, waveGroup_generator]
  exact hU'.unique hm' ht

theorem waveGroup_mem_waveDomain (U₀ : (waveOperator V).domain) (t : ℝ) :
    waveGroup V t (U₀ : StateSpace V) ∈ waveDomain V := by
  have hU₀ : (U₀ : StateSpace V) ∈ (waveGroup V).domain :=
    (waveGroup_domain V).symm ▸ U₀.2
  have hm : waveGroup V t (U₀ : StateSpace V) ∈ (waveGroup V).domain :=
    (waveGroup V).map_mem_domain ⟨U₀.1, hU₀⟩ t
  exact (waveGroup_domain V) ▸ hm

theorem waveOperator_waveGroup_eq (U₀ : (waveOperator V).domain) (t : ℝ) :
    waveOperator V ⟨waveGroup V t (U₀ : StateSpace V), waveGroup_mem_waveDomain V U₀ t⟩ =
      waveGroup V t (waveOperator V U₀) := by
  let U₀G : (waveGroup V).domain := ⟨U₀.1, (waveGroup_domain V).symm ▸ U₀.2⟩
  have hgen := (waveGroup V).generator_map U₀G t
  have heq1 := linearPMap_congr_apply (waveGroup_generator V)
    (by rw [(waveGroup V).generator_domain]; exact (waveGroup V).map_mem_domain U₀G t)
    (waveGroup_mem_waveDomain V U₀ t)
  have heq2 := linearPMap_congr_apply (waveGroup_generator V)
    (by rw [(waveGroup V).generator_domain]; exact U₀G.2) U₀.2
  rw [heq1, heq2] at hgen
  exact hgen

/-- For every regular initial state `U₀ = [y₀; y₁] ∈ D(\mathcal{A})`, `t ↦ waveGroup V t U₀`
is the unique classical solution of `(2.4aa)` satisfying regularity `(2.5.a)`–`(2.5.d)`
(`main.tex:804-812`) on all of `ℝ`. -/
theorem isClassicalSolution_waveGroup (U₀ : (waveOperator V).domain) :
    (∀ t : ℝ, waveGroup V t (U₀ : StateSpace V) ∈ waveDomain V) ∧
    (∀ t : ℝ, HasDerivAt (fun s ↦ waveGroup V s (U₀ : StateSpace V))
      (waveOperator V ⟨waveGroup V t (U₀ : StateSpace V), waveGroup_mem_waveDomain V U₀ t⟩) t) ∧
    IsClassicalSolution (waveOperator V) (U₀ : StateSpace V)
      (fun t ↦ waveGroup V t (U₀ : StateSpace V)) ∧
    ∀ U : ℝ → StateSpace V, IsClassicalSolution (waveOperator V) (U₀ : StateSpace V) U →
      EqOn U (fun t ↦ waveGroup V t (U₀ : StateSpace V)) (Ici 0) := by
  let U₀G : (waveGroup V).domain := ⟨U₀.1, (waveGroup_domain V).symm ▸ U₀.2⟩
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ waveGroup V s (U₀ : StateSpace V))
      (waveOperator V ⟨waveGroup V t (U₀ : StateSpace V), waveGroup_mem_waveDomain V U₀ t⟩) t :=
    fun t ↦ by
      have hd := (waveGroup V).hasDerivAt U₀G t
      have heq_u0 := linearPMap_congr_apply (waveGroup_generator V)
        (by rw [(waveGroup V).generator_domain]; exact U₀G.2) U₀.2
      rw [heq_u0, ← waveOperator_waveGroup_eq V U₀ t] at hd
      exact hd
  have hclass : IsClassicalSolution (waveOperator V) (U₀ : StateSpace V)
      (fun t ↦ waveGroup V t (U₀ : StateSpace V)) := by
    rw [isClassicalSolution_iff]
    refine ⟨(waveGroup V).map_zero_apply _,
      fun t ↦ waveGroup V t (waveOperator V U₀),
      ((waveGroup V).continuous_orbit (waveOperator V U₀)).continuousOn,
      fun t _ ↦ ⟨waveGroup_mem_waveDomain V U₀ t, ?_, (waveOperator_waveGroup_eq V U₀ t).symm⟩⟩
    have hd := hderiv t
    rw [waveOperator_waveGroup_eq V U₀ t] at hd
    exact hd.hasDerivWithinAt
  refine ⟨waveGroup_mem_waveDomain V U₀, hderiv, hclass, fun U hU t ht ↦ ?_⟩
  have hU' : IsClassicalSolution (waveGroup V).toSemigroup.generator (U₀ : StateSpace V) U := by
    rwa [← StronglyContinuousGroup.generator_def, waveGroup_generator]
  have hc' : IsClassicalSolution (waveGroup V).toSemigroup.generator (U₀ : StateSpace V)
      (fun s ↦ waveGroup V s (U₀ : StateSpace V)) := by
    rwa [← StronglyContinuousGroup.generator_def, waveGroup_generator]
  exact hU'.unique hc' ht

/-- Wave energy functional `E_y(t) = (1/2) ∫_Ω [y_t² + a(x) y_x²] dx` (`(2.6)`, `main.tex:853`). -/
def waveEnergy {V : V1a0Space D W} (U : StateSpace V) : ℝ :=
  (1 / 2 : ℝ) * ((∫ x in D.omega, (U.vel x) ^ 2) +
    ∫ x in D.omega, W.a x * (U.disp.jet.deriv x) ^ 2)

lemma waveEnergy_def {V : V1a0Space D W} (U : StateSpace V) :
    waveEnergy U = (1 / 2 : ℝ) * ((∫ x in D.omega, (U.vel x) ^ 2) +
      ∫ x in D.omega, W.a x * (U.disp.jet.deriv x) ^ 2) := by rfl

lemma waveEnergy_eq_half_norm_sq {V : V1a0Space D W} (U : StateSpace V) :
    waveEnergy U = (1 / 2 : ℝ) * ‖U‖ ^ 2 := by
  rw [waveEnergy, StateSpace.norm_sq_eq, V1a0Energy.norm_sq_eq_integral,
    ← Lp.integral_norm_sq_eq_norm_sq U.vel]
  have hv : ∫ x in D.omega, ‖U.vel x‖ ^ 2 = ∫ x in D.omega, (U.vel x) ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  rw [hv, add_comm]

/-- `Proposition 2.2` (`(2.6a)`, `main.tex:855-866`): for every weak/mild (and classical) initial
state `U₀ = [y₀; y₁] ∈ V¹_{a,0}(Ω) × L²(Ω)` and every `t ∈ ℝ` (in particular all `t ∈ [0, T]`),
the wave energy `E_y(t)` is conserved: `E_y(t) = E_y(0)`. -/
theorem waveEnergy_waveGroup_eq (U₀ : StateSpace V) (t : ℝ) :
    waveEnergy (waveGroup V t U₀) = waveEnergy U₀ := by
  rw [waveEnergy_eq_half_norm_sq, waveEnergy_eq_half_norm_sq, norm_waveGroup_apply]

end WaveOperator

end Papers.arxiv_2103_08260

