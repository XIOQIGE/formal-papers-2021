module
/- Source paper attribution (adapted work):
   Adapted from Choon-Lin Ho (https://arxiv.org/abs/2109.03854); copyright (c) 2021 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   README.md. -/
public import PaperLib.Analysis.Calculus.PlanarPartial
public import PaperLib.Analysis.ODE.CrumDarboux
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-!
# Time-Dependent Darboux Transformation and Fokker–Planck Correspondence
Formalization of the Fokker–Planck to time-dependent Schrödinger correspondence, time-dependent
Darboux transformation, generalized Riccati equations, and Darboux partner Fokker–Planck
solutions from Section II of Choon-Lin Ho, *Time-dependent Darboux transformation and
supersymmetric hierarchy of Fokker-Planck equations* (`arXiv:2109.03854v2`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2109_03854.fokkerPlanckOp`, `Papers.arxiv_2109_03854.prepotentialDrift`,
  `Papers.arxiv_2109_03854.IsFokkerPlanckSolOn`: constant-diffusion Fokker–Planck operator,
  prepotential drift `D^{(1)} = -2 ∂_x W`, solution predicate (`.mono`, `zero`, `.add`, `.smul`,
  `.congrOn`), and scaling reductions (`isFokkerPlanckSolOn_of_rescaled_time`,
  `isFokkerPlanckSolOn_of_rescaled_space`).
* `Papers.arxiv_2109_03854.prepotentialPotential`, `Papers.arxiv_2109_03854.timeDepSchrodingerOp`,
  `Papers.arxiv_2109_03854.IsTimeDepSchrodingerSolOn`: generalized time-dependent Schrödinger
  equation (`\label{gen}`, `\label{S-like-1}`), horizontal-slice bridge
  `timeDepSchrodingerOp_eq_ode`, exact correspondence `isFokkerPlanckSolOn_prepotentialDrift_iff`,
  inverse form `isFokkerPlanckSolOn_prepotentialDrift_iff_mul_exp`, stationary iff forms
  (`isTimeDepSchrodingerSolOn_exp_neg_iff_partialSnd_eq_zero`,
  `isFokkerPlanckSolOn_stationary_exp_neg_two_mul_iff`,
  `isFokkerPlanckSolOn_stationary_exp_neg_two_mul`), and non-stationary obstruction
  `not_stationary_exp_neg_solOn_of_partialSnd_ne_zero`.
* `Papers.arxiv_2109_03854.darbouxLogDeriv`, `Papers.arxiv_2109_03854.darbouxPotentialTD`,
  `Papers.arxiv_2109_03854.darbouxTransformTD`,
  `Papers.arxiv_2109_03854.IsTimeDepSchrodingerSolOn.darboux`,
  `Papers.arxiv_2109_03854.isTimeDepSchrodingerSolOn_darboux_log_abs`: time-dependent Darboux
  transformation over `[RCLike 𝕜]`, horizontal-slice bridges (`darbouxPotentialTD_eq_ode`,
  `darbouxTransformTD_eq_ode`), regularity preservation, and real `log |ψ₀|` form.
* `Papers.arxiv_2109_03854.IsGenRiccatiOneOn`, `Papers.arxiv_2109_03854.IsGenRiccatiTwoOn`,
  `Papers.arxiv_2109_03854.darbouxPartnerFPE`,
  `Papers.arxiv_2109_03854.isTimeDepSchrodingerSolOn_exp_neg_iff_isGenRiccatiOneOn`,
  `Papers.arxiv_2109_03854.isGenRiccatiTwoOn_neg`,
  `Papers.arxiv_2109_03854.darbouxPotentialTD_exp_neg_eq_prepotentialPotential`,
  `Papers.arxiv_2109_03854.isFokkerPlanckSolOn_darbouxPartnerFPE`,
  `Papers.arxiv_2109_03854.isFokkerPlanckSolOn_darbouxPartnerFPE_neg`: generalized Riccati equations
  and partner Fokker–Planck theorem (`\label{R1}`, `\label{R2}`, `\label{P1-1}`).
* `Papers.arxiv_2109_03854.heat_linearExp_partner_witness`,
  `Papers.arxiv_2109_03854.heat_linearExp_partner_witness_two`,
  `Papers.arxiv_2109_03854.nonstationary_exp_neg_not_sol_witness`,
  `Papers.arxiv_2109_03854.complex_schrodinger_darboux_witness`,
  `Papers.arxiv_2109_03854.complex_schrodinger_forward_darboux_witness`: non-vacuity and sharpness
  witnesses for real Fokker–Planck (`α = -1`) and complex Schrödinger (`α = ±i`) equations.

## Source correspondence

* `main.tex` (Section II, lines 92–168):
  `\label{tFPE}` (`fokkerPlanckOp`, `prepotentialDrift`, `IsFokkerPlanckSolOn`,
  `isFokkerPlanckSolOn_of_rescaled_time`, `isFokkerPlanckSolOn_of_rescaled_space`),
  `\label{S-like-1}` (`prepotentialPotential`, `isFokkerPlanckSolOn_prepotentialDrift_iff`,
  `isFokkerPlanckSolOn_prepotentialDrift_iff_mul_exp`; lines 113, 142:
  `isTimeDepSchrodingerSolOn_exp_neg_iff_partialSnd_eq_zero`,
  `isFokkerPlanckSolOn_stationary_exp_neg_two_mul_iff`,
  `isFokkerPlanckSolOn_stationary_exp_neg_two_mul`, `nonstationary_exp_neg_not_sol_witness`,
  `not_stationary_exp_neg_solOn_of_partialSnd_ne_zero`), `\label{gen}`, `\label{Darboux}`
  (`timeDepSchrodingerOp`, `IsTimeDepSchrodingerSolOn`, `darbouxLogDeriv`, `darbouxPotentialTD`,
  `darbouxTransformTD`, `IsTimeDepSchrodingerSolOn.darboux`,
  `isTimeDepSchrodingerSolOn_darboux_log_abs`), `\label{R1}`, `\label{R2}`, `\label{P1-1}`
  (`IsGenRiccatiOneOn`, `IsGenRiccatiTwoOn`, `darbouxPartnerFPE`,
  `isTimeDepSchrodingerSolOn_exp_neg_iff_isGenRiccatiOneOn`, `isGenRiccatiTwoOn_neg`,
  `darbouxPotentialTD_exp_neg_eq_prepotentialPotential`, `darbouxPartnerFPE_eq_sub`,
  `isFokkerPlanckSolOn_darbouxPartnerFPE`, `isFokkerPlanckSolOn_darbouxPartnerFPE_neg`).
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2109_03854

/-! ### 1. Private Slicewise Calculus Helpers -/

section PrivateHelpers

private lemma partialFst_mul_field {𝕜 : Type*} [RCLike 𝕜] {F G : ℝ × ℝ → 𝕜} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ (fun x ↦ F (x, p.2)) p.1)
    (hG : DifferentiableAt ℝ (fun x ↦ G (x, p.2)) p.1) :
    partialFst (fun q ↦ F q * G q) p = partialFst F p * G p + F p * partialFst G p :=
  deriv_fun_mul hF hG

private lemma partialSnd_mul_field {𝕜 : Type*} [RCLike 𝕜] {F G : ℝ × ℝ → 𝕜} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ (fun t ↦ F (p.1, t)) p.2)
    (hG : DifferentiableAt ℝ (fun t ↦ G (p.1, t)) p.2) :
    partialSnd (fun q ↦ F q * G q) p = partialSnd F p * G p + F p * partialSnd G p :=
  deriv_fun_mul hF hG

private lemma partialFst_div_field {𝕜 : Type*} [RCLike 𝕜] {F G : ℝ × ℝ → 𝕜} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ (fun x ↦ F (x, p.2)) p.1)
    (hG : DifferentiableAt ℝ (fun x ↦ G (x, p.2)) p.1) (h0 : G p ≠ 0) :
    partialFst (fun q ↦ F q / G q) p =
      (partialFst F p * G p - F p * partialFst G p) / G p ^ 2 :=
  deriv_fun_div hF hG h0

private lemma partialSnd_div_field {𝕜 : Type*} [RCLike 𝕜] {F G : ℝ × ℝ → 𝕜} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ (fun t ↦ F (p.1, t)) p.2)
    (hG : DifferentiableAt ℝ (fun t ↦ G (p.1, t)) p.2) (h0 : G p ≠ 0) :
    partialSnd (fun q ↦ F q / G q) p =
      (partialSnd F p * G p - F p * partialSnd G p) / G p ^ 2 :=
  deriv_fun_div hF hG h0

private lemma partialFst_const_mul_field {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) (F : ℝ × ℝ → 𝕜)
    (p : ℝ × ℝ) : partialFst (fun q ↦ c * F q) p = c * partialFst F p :=
  deriv_const_mul_field c

private lemma partialSnd_const_mul_field {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) (F : ℝ × ℝ → 𝕜)
    (p : ℝ × ℝ) : partialSnd (fun q ↦ c * F q) p = c * partialSnd F p :=
  deriv_const_mul_field c

private lemma partialFst_zero_fn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    partialFst (0 : ℝ × ℝ → E) = 0 := funext fun p ↦ by rw [partialFst_def]; simp

private lemma partialSnd_zero_fn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    partialSnd (0 : ℝ × ℝ → E) = 0 := funext fun p ↦ by rw [partialSnd_def]; simp

private lemma differentiableAt_fst_congrOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (F G : ℝ × ℝ → E) {p : ℝ × ℝ} (hp : p ∈ Ω)
    (hF : DifferentiableAt ℝ (fun x ↦ F (x, p.2)) p.1) (h : EqOn F G Ω) :
    DifferentiableAt ℝ (fun x ↦ G (x, p.2)) p.1 :=
  hF.congr_of_eventuallyEq <| Eventually.mono
    ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp))
    fun _ hx ↦ (h hx).symm

private lemma differentiableAt_snd_congrOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (F G : ℝ × ℝ → E) {p : ℝ × ℝ} (hp : p ∈ Ω)
    (hF : DifferentiableAt ℝ (fun t ↦ F (p.1, t)) p.2) (h : EqOn F G Ω) :
    DifferentiableAt ℝ (fun t ↦ G (p.1, t)) p.2 :=
  hF.congr_of_eventuallyEq <| Eventually.mono
    ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp))
    fun _ ht ↦ (h ht).symm

private lemma differentiableAt_comp_const_mul_iff {f : ℝ → ℝ} {s x : ℝ} (hs : s ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ f (s * y)) x ↔ DifferentiableAt ℝ f (s * x) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp x (differentiableAt_id.const_mul s)⟩
  have h' : DifferentiableAt ℝ (fun y ↦ f (s * y)) (s⁻¹ * (s * x)) := by
    simpa [inv_mul_cancel_left₀ hs] using h
  exact (h'.comp (s * x) (differentiableAt_id.const_mul s⁻¹)).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ by dsimp only [Function.comp_def]; rw [mul_inv_cancel_left₀ hs])

private lemma deriv_comp_const_mul_eq {f : ℝ → ℝ} {s x : ℝ} (hs : s ≠ 0) :
    deriv (fun y ↦ f (s * y)) x = s * deriv f (s * x) := by
  by_cases hf : DifferentiableAt ℝ f (s * x)
  · have hd : HasDerivAt (fun y ↦ f (s * y)) (deriv f (s * x) * s) x :=
      hf.hasDerivAt.comp x (by simpa using (hasDerivAt_id' x).const_mul s)
    rw [hd.deriv, mul_comm]
  · rw [deriv_zero_of_not_differentiableAt hf, mul_zero, deriv_zero_of_not_differentiableAt]
    rwa [differentiableAt_comp_const_mul_iff hs]

private lemma partialFst_exp_mul_eq {W F : ℝ × ℝ → ℝ} (c : ℝ) {p : ℝ × ℝ}
    (hWx : DifferentiableAt ℝ (fun x ↦ W (x, p.2)) p.1)
    (hFx : DifferentiableAt ℝ (fun x ↦ F (x, p.2)) p.1) :
    partialFst (fun q ↦ Real.exp (c * W q) * F q) p =
      Real.exp (c * W p) * (c * partialFst W p * F p + partialFst F p) := by
  have hE : HasDerivAt (fun x ↦ Real.exp (c * W (x, p.2)))
      (Real.exp (c * W p) * (c * partialFst W p)) p.1 := (hWx.hasDerivAt.const_mul c).exp
  rw [partialFst_mul hE.differentiableAt hFx, partialFst_def, hE.deriv]; ring

private lemma partialFst_partialFst_exp_mul {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {W F : ℝ × ℝ → ℝ} (c : ℝ)
    (hWx : ∀ q ∈ Ω, DifferentiableAt ℝ (fun x ↦ W (x, q.2)) q.1)
    (hWxx : ∀ q ∈ Ω, DifferentiableAt ℝ (fun x ↦ partialFst W (x, q.2)) q.1)
    (hFx : ∀ q ∈ Ω, DifferentiableAt ℝ (fun x ↦ F (x, q.2)) q.1)
    (hFxx : ∀ q ∈ Ω, DifferentiableAt ℝ (fun x ↦ partialFst F (x, q.2)) q.1)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    DifferentiableAt ℝ (fun x ↦ partialFst (fun q ↦ Real.exp (c * W q) * F q) (x, p.2)) p.1 ∧
      partialFst (partialFst (fun q ↦ Real.exp (c * W q) * F q)) p =
        Real.exp (c * W p) *
          ((c ^ 2 * partialFst W p ^ 2 + c * partialFst (partialFst W) p) * F p +
            2 * c * partialFst W p * partialFst F p + partialFst (partialFst F) p) := by
  let G : ℝ × ℝ → ℝ := fun q ↦
    Real.exp (c * W q) * (c * partialFst W q * F q + partialFst F q)
  have hmem : {x : ℝ | (x, p.2) ∈ Ω} ∈ 𝓝 p.1 :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
  have hev : (fun x ↦ partialFst (fun q ↦ Real.exp (c * W q) * F q) (x, p.2)) =ᶠ[𝓝 p.1]
      fun x ↦ G (x, p.2) :=
    Eventually.mono hmem fun _ hx ↦ partialFst_exp_mul_eq c (hWx _ hx) (hFx _ hx)
  have hE := ((hWx p hp).const_mul c).exp
  have hB := (((hWxx p hp).const_mul c).mul (hFx p hp)).add (hFxx p hp)
  refine ⟨(hE.mul hB).congr_of_eventuallyEq hev, ?_⟩
  rw [partialFst_congr_of_eventuallyEq hev]
  have hE_d : partialFst (fun q ↦ Real.exp (c * W q)) p =
      Real.exp (c * W p) * (c * partialFst W p) :=
    ((hWx p hp).hasDerivAt.const_mul c).exp.deriv
  have hB_d : partialFst (fun q ↦ c * partialFst W q * F q + partialFst F q) p =
      c * partialFst (partialFst W) p * F p + c * partialFst W p * partialFst F p +
        partialFst (partialFst F) p := by
    rw [partialFst_add (((hWxx p hp).const_mul c).mul (hFx p hp)) (hFxx p hp),
      partialFst_mul ((hWxx p hp).const_mul c) (hFx p hp), partialFst_const_mul_field]
  change partialFst (fun q ↦ Real.exp (c * W q) *
      (c * partialFst W q * F q + partialFst F q)) p = _
  rw [partialFst_mul hE hB, hE_d, hB_d]; ring

private lemma partialFst_partialFst_exp_neg {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {W : ℝ × ℝ → ℝ}
    (hWx : ∀ q ∈ Ω, DifferentiableAt ℝ (fun x ↦ W (x, q.2)) q.1)
    (hWxx : ∀ q ∈ Ω, DifferentiableAt ℝ (fun x ↦ partialFst W (x, q.2)) q.1)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    DifferentiableAt ℝ (fun x ↦ partialFst (fun q ↦ Real.exp (-W q)) (x, p.2)) p.1 ∧
      partialFst (partialFst (fun q ↦ Real.exp (-W q))) p =
        Real.exp (-W p) * (partialFst W p ^ 2 - partialFst (partialFst W) p) := by
  have hsub := partialFst_partialFst_exp_mul hΩ (W := W) (F := fun _ ↦ 1) (-1)
    hWx hWxx (fun _ _ ↦ differentiableAt_const 1)
    (fun q _ ↦ by
      rw [show (fun x ↦ partialFst (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (x, q.2)) = 0 from
        funext fun _ ↦ partialFst_const 1 _]
      exact differentiableAt_const 0) hp
  rw [show (fun q ↦ Real.exp ((-1) * W q) * (1 : ℝ)) = fun q ↦ Real.exp (-W q) from
    funext fun _ ↦ by simp] at hsub
  have h1xx : partialFst (partialFst (fun _ : ℝ × ℝ ↦ (1 : ℝ))) p = 0 := by
    rw [show partialFst (fun _ : ℝ × ℝ ↦ (1 : ℝ)) = 0 from funext fun _ ↦ partialFst_const 1 _,
      partialFst_zero_fn]; rfl
  refine ⟨hsub.1, ?_⟩
  rw [hsub.2, partialFst_const, h1xx]; simp only [neg_one_mul]; ring

private lemma partialSnd_exp_neg_mul {W F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hWt : DifferentiableAt ℝ (fun t ↦ W (p.1, t)) p.2)
    (hFt : DifferentiableAt ℝ (fun t ↦ F (p.1, t)) p.2) :
    partialSnd (fun q ↦ Real.exp (-W q) * F q) p =
      Real.exp (-W p) * (-partialSnd W p * F p + partialSnd F p) := by
  have hE : HasDerivAt (fun t ↦ Real.exp (-W (p.1, t)))
      (Real.exp (-W p) * (-partialSnd W p)) p.2 := (hWt.hasDerivAt.neg).exp
  rw [partialSnd_mul hE.differentiableAt hFt, partialSnd_def, hE.deriv]; ring

end PrivateHelpers

/-! ### 2. Fokker–Planck Operator and Scaling Reductions -/

section FokkerPlanck

/-- Spatial Fokker–Planck operator `-∂_x (D1 P)(p) + D2 ∂_x^2 P(p)` (`\label{tFPE}`). -/
noncomputable def fokkerPlanckOp (D1 : ℝ × ℝ → ℝ) (D2 : ℝ) (P : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -partialFst (fun q ↦ D1 q * P q) p + D2 * partialFst (partialFst P) p

/-- Definitional unfolding of `fokkerPlanckOp`. -/
theorem fokkerPlanckOp_def (D1 : ℝ × ℝ → ℝ) (D2 : ℝ) (P : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    fokkerPlanckOp D1 D2 P p =
      -partialFst (fun q ↦ D1 q * P q) p + D2 * partialFst (partialFst P) p := by rfl

/-- Pointwise evaluation formula for `fokkerPlanckOp`. -/
@[simp, grind =]
theorem fokkerPlanckOp_apply (D1 : ℝ × ℝ → ℝ) (D2 : ℝ) (P : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    fokkerPlanckOp D1 D2 P p =
      -partialFst (fun q ↦ D1 q * P q) p + D2 * partialFst (partialFst P) p := by rfl

/-- The Fokker–Planck operator annihilates the zero function. -/
theorem fokkerPlanckOp_zero (D1 : ℝ × ℝ → ℝ) (D2 : ℝ) (p : ℝ × ℝ) :
    fokkerPlanckOp D1 D2 0 p = 0 := by
  rw [fokkerPlanckOp_def, show (fun q ↦ D1 q * (0 : ℝ × ℝ → ℝ) q) = 0 from funext fun _ ↦ by simp,
    partialFst_zero_fn, partialFst_zero_fn]; simp

/-- Scalar homogeneity of `fokkerPlanckOp`. -/
theorem fokkerPlanckOp_smul (D1 : ℝ × ℝ → ℝ) (D2 c : ℝ) (P : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    fokkerPlanckOp D1 D2 (fun q ↦ c * P q) p = c * fokkerPlanckOp D1 D2 P p := by
  have hDP : partialFst (fun q ↦ D1 q * (c * P q)) p = c * partialFst (fun q ↦ D1 q * P q) p := by
    rw [show (fun q ↦ D1 q * (c * P q)) = fun q ↦ c * (D1 q * P q) from funext fun _ ↦ by ring]
    exact partialFst_const_mul_field c (fun q ↦ D1 q * P q) p
  have hPxx : partialFst (partialFst (fun q ↦ c * P q)) p = c * partialFst (partialFst P) p := by
    rw [show partialFst (fun q ↦ c * P q) = fun q ↦ c * partialFst P q from
      funext fun q ↦ partialFst_const_mul_field c P q]
    exact partialFst_const_mul_field c (partialFst P) p
  rw [fokkerPlanckOp_def, hDP, hPxx, fokkerPlanckOp_def]; ring

/-- Local congruence of `fokkerPlanckOp` on an open set `Ω`. -/
theorem fokkerPlanckOp_congrOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {D1₁ D1₂ P₁ P₂ : ℝ × ℝ → ℝ} {D2 : ℝ} {p : ℝ × ℝ} (hp : p ∈ Ω)
    (hD1 : EqOn D1₁ D1₂ Ω) (hP : EqOn P₁ P₂ Ω) :
    fokkerPlanckOp D1₁ D2 P₁ p = fokkerPlanckOp D1₂ D2 P₂ p := by
  rw [fokkerPlanckOp_def, partialFst_congrOn hΩ hp (fun q hq ↦ by rw [hD1 hq, hP hq]),
    partialFst_congrOn hΩ hp (fun q hq ↦ partialFst_congrOn hΩ hq hP), fokkerPlanckOp_def]

/-- Drift coefficient `D^{(1)}(x, t) = -2 ∂_x W(x, t)` induced by a prepotential `W`. -/
noncomputable def prepotentialDrift (W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := -2 * partialFst W p

/-- Definitional unfolding of `prepotentialDrift`. -/
theorem prepotentialDrift_def (W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    prepotentialDrift W p = -2 * partialFst W p := by rfl

/-- Pointwise evaluation formula for `prepotentialDrift`. -/
@[simp, grind =]
theorem prepotentialDrift_apply (W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    prepotentialDrift W p = -2 * partialFst W p := by rfl

/-- Classical slicewise solution predicate for `\label{tFPE}` on `Ω ⊆ ℝ × ℝ`. -/
def IsFokkerPlanckSolOn (Ω : Set (ℝ × ℝ)) (D1 : ℝ × ℝ → ℝ) (D2 : ℝ) (P : ℝ × ℝ → ℝ) : Prop :=
  (∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ P (p.1, t)) p.2) ∧
    (∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ D1 (x, p.2) * P (x, p.2)) p.1) ∧
    (∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ P (x, p.2)) p.1) ∧
    (∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ partialFst P (x, p.2)) p.1) ∧
    ∀ p ∈ Ω, partialSnd P p = fokkerPlanckOp D1 D2 P p

/-- Definitional unfolding of `IsFokkerPlanckSolOn`. -/
theorem isFokkerPlanckSolOn_def (Ω : Set (ℝ × ℝ)) (D1 : ℝ × ℝ → ℝ) (D2 : ℝ) (P : ℝ × ℝ → ℝ) :
    IsFokkerPlanckSolOn Ω D1 D2 P =
      ((∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ P (p.1, t)) p.2) ∧
        (∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ D1 (x, p.2) * P (x, p.2)) p.1) ∧
        (∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ P (x, p.2)) p.1) ∧
        (∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ partialFst P (x, p.2)) p.1) ∧
        ∀ p ∈ Ω, partialSnd P p = fokkerPlanckOp D1 D2 P p) := by rfl

/-- Characterization of `IsFokkerPlanckSolOn`. -/
@[simp, grind =]
theorem isFokkerPlanckSolOn_iff (Ω : Set (ℝ × ℝ)) (D1 : ℝ × ℝ → ℝ) (D2 : ℝ) (P : ℝ × ℝ → ℝ) :
    IsFokkerPlanckSolOn Ω D1 D2 P ↔
      (∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ P (p.1, t)) p.2) ∧
        (∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ D1 (x, p.2) * P (x, p.2)) p.1) ∧
        (∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ P (x, p.2)) p.1) ∧
        (∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ partialFst P (x, p.2)) p.1) ∧
        ∀ p ∈ Ω, partialSnd P p = fokkerPlanckOp D1 D2 P p := by exact Iff.rfl

/-- Domain monotonicity of `IsFokkerPlanckSolOn`. -/
theorem IsFokkerPlanckSolOn.mono {Ω Ω' : Set (ℝ × ℝ)} {D1 : ℝ × ℝ → ℝ} {D2 : ℝ}
    {P : ℝ × ℝ → ℝ} (h : IsFokkerPlanckSolOn Ω D1 D2 P) (hsub : Ω' ⊆ Ω) :
    IsFokkerPlanckSolOn Ω' D1 D2 P :=
  ⟨fun p hp ↦ h.1 p (hsub hp), fun p hp ↦ h.2.1 p (hsub hp), fun p hp ↦ h.2.2.1 p (hsub hp),
    fun p hp ↦ h.2.2.2.1 p (hsub hp), fun p hp ↦ h.2.2.2.2 p (hsub hp)⟩

/-- The zero function solves the Fokker–Planck equation on any domain. -/
theorem isFokkerPlanckSolOn_zero (Ω : Set (ℝ × ℝ)) (D1 : ℝ × ℝ → ℝ) (D2 : ℝ) :
    IsFokkerPlanckSolOn Ω D1 D2 0 := by
  refine ⟨fun _ _ ↦ differentiableAt_const 0, fun _ _ ↦ by simp,
    fun _ _ ↦ differentiableAt_const 0,
    fun _ _ ↦ by rw [partialFst_zero_fn]; exact differentiableAt_const 0,
    fun _ _ ↦ by rw [partialSnd_zero_fn, fokkerPlanckOp_zero]; rfl⟩

/-- Sum of two Fokker–Planck solutions on an open set `Ω`. -/
theorem IsFokkerPlanckSolOn.add {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {D1 : ℝ × ℝ → ℝ} {D2 : ℝ}
    {P₁ P₂ : ℝ × ℝ → ℝ} (h1 : IsFokkerPlanckSolOn Ω D1 D2 P₁)
    (h2 : IsFokkerPlanckSolOn Ω D1 D2 P₂) :
    IsFokkerPlanckSolOn Ω D1 D2 (fun q ↦ P₁ q + P₂ q) := by
  rcases h1 with ⟨ht1, hDP1, hx1, hxx1, heq1⟩
  rcases h2 with ⟨ht2, hDP2, hx2, hxx2, heq2⟩
  have hfst_add : EqOn (partialFst (fun q ↦ P₁ q + P₂ q))
      (fun q ↦ partialFst P₁ q + partialFst P₂ q) Ω := fun q hq ↦
    partialFst_add (hx1 q hq) (hx2 q hq)
  refine ⟨fun p hp ↦ (ht1 p hp).add (ht2 p hp), fun p hp ↦ ?_, fun p hp ↦ (hx1 p hp).add (hx2 p hp),
    fun p hp ↦ differentiableAt_fst_congrOn hΩ _ _ hp ((hxx1 p hp).add (hxx2 p hp)) hfst_add.symm,
    fun p hp ↦ ?_⟩
  · rw [show (fun x ↦ D1 (x, p.2) * (P₁ (x, p.2) + P₂ (x, p.2))) =
      fun x ↦ D1 (x, p.2) * P₁ (x, p.2) + D1 (x, p.2) * P₂ (x, p.2) from funext fun _ ↦ by ring]
    exact (hDP1 p hp).add (hDP2 p hp)
  · have hDP : partialFst (fun q ↦ D1 q * (P₁ q + P₂ q)) p =
        partialFst (fun q ↦ D1 q * P₁ q) p + partialFst (fun q ↦ D1 q * P₂ q) p := by
      rw [show (fun q ↦ D1 q * (P₁ q + P₂ q)) = fun q ↦ D1 q * P₁ q + D1 q * P₂ q from
        funext fun _ ↦ by ring]
      exact partialFst_add (hDP1 p hp) (hDP2 p hp)
    have hxx : partialFst (partialFst (fun q ↦ P₁ q + P₂ q)) p =
        partialFst (partialFst P₁) p + partialFst (partialFst P₂) p := by
      rw [partialFst_congrOn hΩ hp hfst_add]; exact partialFst_add (hxx1 p hp) (hxx2 p hp)
    rw [partialSnd_add (ht1 p hp) (ht2 p hp), heq1 p hp, heq2 p hp,
      fokkerPlanckOp_def, fokkerPlanckOp_def, fokkerPlanckOp_def, hDP, hxx]; ring

/-- Scalar multiple of a Fokker–Planck solution. -/
theorem IsFokkerPlanckSolOn.smul {Ω : Set (ℝ × ℝ)} {D1 : ℝ × ℝ → ℝ} {D2 : ℝ}
    {P : ℝ × ℝ → ℝ} (c : ℝ) (h : IsFokkerPlanckSolOn Ω D1 D2 P) :
    IsFokkerPlanckSolOn Ω D1 D2 (fun q ↦ c * P q) := by
  rcases h with ⟨ht, hDP, hx, hxx, heq⟩
  refine ⟨fun p hp ↦ (ht p hp).const_mul c, fun p hp ↦ ?_, fun p hp ↦ (hx p hp).const_mul c,
    fun p hp ↦ ?_, fun p hp ↦ by rw [partialSnd_const_mul_field, fokkerPlanckOp_smul, heq p hp]⟩
  · rw [show (fun x ↦ D1 (x, p.2) * (c * P (x, p.2))) = fun x ↦ c * (D1 (x, p.2) * P (x, p.2))
      from funext fun _ ↦ by ring]; exact (hDP p hp).const_mul c
  · rw [show (fun x ↦ partialFst (fun q ↦ c * P q) (x, p.2)) = fun x ↦ c * partialFst P (x, p.2)
      from funext fun x ↦ partialFst_const_mul_field c P (x, p.2)]; exact (hxx p hp).const_mul c

/-- Local congruence of `IsFokkerPlanckSolOn` on an open set `Ω`. -/
theorem IsFokkerPlanckSolOn.congrOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {D1₁ D1₂ P₁ P₂ : ℝ × ℝ → ℝ} {D2 : ℝ} (h : IsFokkerPlanckSolOn Ω D1₁ D2 P₁)
    (hD1 : EqOn D1₁ D1₂ Ω) (hP : EqOn P₁ P₂ Ω) :
    IsFokkerPlanckSolOn Ω D1₂ D2 P₂ := by
  rcases h with ⟨ht, hDP, hx, hxx, heq⟩
  refine ⟨fun p hp ↦ differentiableAt_snd_congrOn hΩ P₁ P₂ hp (ht p hp) hP,
    fun p hp ↦ differentiableAt_fst_congrOn hΩ (fun q ↦ D1₁ q * P₁ q) (fun q ↦ D1₂ q * P₂ q)
      hp (hDP p hp) (fun q hq ↦ by dsimp only; rw [hD1 hq, hP hq]),
    fun p hp ↦ differentiableAt_fst_congrOn hΩ P₁ P₂ hp (hx p hp) hP,
    fun p hp ↦ differentiableAt_fst_congrOn hΩ (partialFst P₁) (partialFst P₂) hp (hxx p hp)
      (fun q hq ↦ partialFst_congrOn hΩ hq hP),
    fun p hp ↦ by
      rw [partialSnd_congrOn hΩ hp hP.symm, heq p hp, fokkerPlanckOp_congrOn hΩ hp hD1 hP]⟩

/-- Bidirectional time-rescaling equivalence reducing `D2 ≠ 0` to `1` via `t ↦ t / D2`. -/
theorem isFokkerPlanckSolOn_rescaled_time_iff {Ω : Set (ℝ × ℝ)} {D1 : ℝ × ℝ → ℝ}
    {D2 : ℝ} {P : ℝ × ℝ → ℝ} (hD2 : D2 ≠ 0) :
    IsFokkerPlanckSolOn Ω D1 D2 P ↔
      IsFokkerPlanckSolOn ((fun q : ℝ × ℝ ↦ (q.1, q.2 / D2)) ⁻¹' Ω)
        (fun q ↦ D1 (q.1, q.2 / D2) / D2) 1 (fun q ↦ P (q.1, q.2 / D2)) := by
  let P' : ℝ × ℝ → ℝ := fun q ↦ P (q.1, q.2 / D2)
  let D1' : ℝ × ℝ → ℝ := fun q ↦ D1 (q.1, q.2 / D2) / D2
  have hinv : D2⁻¹ ≠ 0 := inv_ne_zero hD2
  have hPt_iff : ∀ x τ, DifferentiableAt ℝ (fun t ↦ P' (x, t)) τ ↔
      DifferentiableAt ℝ (fun u ↦ P (x, u)) (τ / D2) := fun x τ ↦ by
    simpa [P', div_eq_inv_mul] using
      differentiableAt_comp_const_mul_iff (f := fun u ↦ P (x, u)) (x := τ) hinv
  have hSnd_eq : ∀ q : ℝ × ℝ, partialSnd P' q = partialSnd P (q.1, q.2 / D2) / D2 := fun q ↦ by
    rw [partialSnd_def, partialSnd_def]
    simpa [P', div_eq_inv_mul] using
      deriv_comp_const_mul_eq (f := fun u ↦ P (q.1, u)) (x := q.2) hinv
  have hDP_iff : ∀ x τ, DifferentiableAt ℝ (fun y ↦ D1' (y, τ) * P' (y, τ)) x ↔
      DifferentiableAt ℝ (fun y ↦ D1 (y, τ / D2) * P (y, τ / D2)) x := fun x τ ↦ by
    rw [show (fun y ↦ D1' (y, τ) * P' (y, τ)) =
      fun y ↦ D2⁻¹ * (D1 (y, τ / D2) * P (y, τ / D2)) from funext fun _ ↦ by simp [D1', P']; ring]
    exact ⟨fun h ↦ by simpa [mul_inv_cancel_left₀ hD2] using h.const_mul D2,
      fun h ↦ h.const_mul D2⁻¹⟩
  have hDP_fst : ∀ q : ℝ × ℝ, partialFst (fun r ↦ D1' r * P' r) q =
      partialFst (fun r ↦ D1 r * P r) (q.1, q.2 / D2) / D2 := fun q ↦ by
    have hfn : (fun r ↦ D1' r * P' r) =
        fun r ↦ D2⁻¹ * (D1 (r.1, r.2 / D2) * P (r.1, r.2 / D2)) := funext fun _ ↦ by
      simp [D1', P']; ring
    rw [hfn, partialFst_const_mul_field, partialFst_def, partialFst_def]; ring
  rw [isFokkerPlanckSolOn_iff, isFokkerPlanckSolOn_iff]
  refine ⟨fun ⟨ht, hDP, hx, hxx, heq⟩ ↦ ⟨fun q hq ↦ (hPt_iff q.1 q.2).mpr (ht _ hq),
    fun q hq ↦ (hDP_iff q.1 q.2).mpr (hDP _ hq), fun q hq ↦ hx _ hq, fun q hq ↦ hxx _ hq,
    fun q hq ↦ ?_⟩, fun ⟨ht', hDP', hx', hxx', heq'⟩ ↦ ?_⟩
  · rw [hSnd_eq, heq _ hq, fokkerPlanckOp_def, fokkerPlanckOp_def, hDP_fst,
      show partialFst (partialFst P') q = partialFst (partialFst P) (q.1, q.2 / D2) from rfl]
    field_simp
  · have hmem : ∀ p ∈ Ω, (p.1, D2 * p.2) ∈ (fun q : ℝ × ℝ ↦ (q.1, q.2 / D2)) ⁻¹' Ω :=
      fun p hp ↦ by simp [mem_preimage, mul_div_cancel_left₀ _ hD2, hp]
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · simpa [mul_div_cancel_left₀ _ hD2] using (hPt_iff p.1 (D2 * p.2)).mp (ht' _ (hmem p hp))
    · simpa [mul_div_cancel_left₀ _ hD2] using (hDP_iff p.1 (D2 * p.2)).mp (hDP' _ (hmem p hp))
    · simpa [P', mul_div_cancel_left₀ _ hD2] using hx' _ (hmem p hp)
    · have h1 := hxx' (p.1, D2 * p.2) (hmem p hp); dsimp only at h1
      rwa [show (fun x ↦ partialFst P' (x, D2 * p.2)) = fun x ↦ partialFst P (x, (D2 * p.2) / D2)
        from rfl, mul_div_cancel_left₀ _ hD2] at h1
    · have h0 := heq' (p.1, D2 * p.2) (hmem p hp)
      change partialSnd P' (p.1, D2 * p.2) = fokkerPlanckOp D1' 1 P' (p.1, D2 * p.2) at h0
      rw [hSnd_eq, fokkerPlanckOp_def, hDP_fst,
        show partialFst (partialFst P') (p.1, D2 * p.2) =
          partialFst (partialFst P) (p.1, (D2 * p.2) / D2) from rfl,
        mul_div_cancel_left₀ _ hD2, show (p.1, p.2) = p from rfl] at h0
      rw [fokkerPlanckOp_def, show partialSnd P p = D2 * (partialSnd P p / D2) by field_simp, h0]
      field_simp

/-- Time-rescaling reduction setting diffusion to unity (`D2 = 1`) whenever `D2 ≠ 0`
(`\label{tFPE}`, line 104). -/
theorem isFokkerPlanckSolOn_of_rescaled_time {Ω : Set (ℝ × ℝ)} {D1 : ℝ × ℝ → ℝ}
    {D2 : ℝ} {P : ℝ × ℝ → ℝ} (hD2 : D2 ≠ 0) (h : IsFokkerPlanckSolOn Ω D1 D2 P) :
    IsFokkerPlanckSolOn ((fun q : ℝ × ℝ ↦ (q.1, q.2 / D2)) ⁻¹' Ω)
      (fun q ↦ D1 (q.1, q.2 / D2) / D2) 1 (fun q ↦ P (q.1, q.2 / D2)) :=
  (isFokkerPlanckSolOn_rescaled_time_iff hD2).mp h

/-- Bidirectional space-rescaling equivalence reducing `0 < D2` to `1` via `x ↦ √D2 * x`. -/
theorem isFokkerPlanckSolOn_rescaled_space_iff {Ω : Set (ℝ × ℝ)} {D1 : ℝ × ℝ → ℝ}
    {D2 : ℝ} {P : ℝ × ℝ → ℝ} (hD2 : 0 < D2) :
    IsFokkerPlanckSolOn Ω D1 D2 P ↔
      IsFokkerPlanckSolOn ((fun q : ℝ × ℝ ↦ (Real.sqrt D2 * q.1, q.2)) ⁻¹' Ω)
        (fun q ↦ D1 (Real.sqrt D2 * q.1, q.2) / Real.sqrt D2) 1
        (fun q ↦ P (Real.sqrt D2 * q.1, q.2)) := by
  let s : ℝ := Real.sqrt D2
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hD2).ne'
  let P' : ℝ × ℝ → ℝ := fun q ↦ P (s * q.1, q.2)
  let D1' : ℝ × ℝ → ℝ := fun q ↦ D1 (s * q.1, q.2) / s
  have hPx_iff : ∀ ξ t, DifferentiableAt ℝ (fun x ↦ P' (x, t)) ξ ↔
      DifferentiableAt ℝ (fun u ↦ P (u, t)) (s * ξ) := fun _ t ↦
    differentiableAt_comp_const_mul_iff (f := fun u ↦ P (u, t)) hs
  have hFst_eq : ∀ q : ℝ × ℝ, partialFst P' q = s * partialFst P (s * q.1, q.2) := fun q ↦ by
    rw [partialFst_def, partialFst_def]; exact deriv_comp_const_mul_eq (f := fun u ↦ P (u, q.2)) hs
  have hPxx_iff : ∀ ξ t, DifferentiableAt ℝ (fun x ↦ partialFst P' (x, t)) ξ ↔
      DifferentiableAt ℝ (fun u ↦ partialFst P (u, t)) (s * ξ) := fun ξ t ↦ by
    rw [show (fun x ↦ partialFst P' (x, t)) = fun x ↦ s * partialFst P (s * x, t) from
      funext fun x ↦ hFst_eq (x, t)]
    refine ⟨fun h ↦ ?_, fun h ↦ ((differentiableAt_comp_const_mul_iff hs).mpr h).const_mul s⟩
    have h1 : DifferentiableAt ℝ (fun x ↦ s⁻¹ * (s * partialFst P (s * x, t))) ξ := h.const_mul s⁻¹
    simp only [inv_mul_cancel_left₀ hs] at h1
    exact (differentiableAt_comp_const_mul_iff hs).mp h1
  have hPxx_eq : ∀ q : ℝ × ℝ, partialFst (partialFst P') q =
      D2 * partialFst (partialFst P) (s * q.1, q.2) := fun q ↦ by
    have hfn : (fun x ↦ partialFst P' (x, q.2)) = fun x ↦ s * partialFst P (s * x, q.2) :=
      funext fun x ↦ hFst_eq (x, q.2)
    rw [partialFst_def, hfn, deriv_const_mul_field,
      deriv_comp_const_mul_eq (f := fun u ↦ partialFst P (u, q.2)) hs, partialFst_def,
      ← mul_assoc, ← sq, Real.sq_sqrt hD2.le]
  have hDP_iff : ∀ ξ t, DifferentiableAt ℝ (fun x ↦ D1' (x, t) * P' (x, t)) ξ ↔
      DifferentiableAt ℝ (fun u ↦ D1 (u, t) * P (u, t)) (s * ξ) := fun ξ t ↦ by
    rw [show (fun x ↦ D1' (x, t) * P' (x, t)) = fun x ↦ s⁻¹ * (D1 (s * x, t) * P (s * x, t)) from
      funext fun _ ↦ by simp [D1', P']; ring]
    refine ⟨fun h ↦ ?_, fun h ↦ ((differentiableAt_comp_const_mul_iff hs).mpr h).const_mul s⁻¹⟩
    have h1 : DifferentiableAt ℝ (fun x ↦ s * (s⁻¹ * (D1 (s * x, t) * P (s * x, t)))) ξ :=
      h.const_mul s
    simp only [mul_inv_cancel_left₀ hs] at h1
    exact (differentiableAt_comp_const_mul_iff hs).mp h1
  have hDP_fst : ∀ q : ℝ × ℝ, partialFst (fun r ↦ D1' r * P' r) q =
      partialFst (fun r ↦ D1 r * P r) (s * q.1, q.2) := fun q ↦ by
    have hfn : (fun x ↦ D1' (x, q.2) * P' (x, q.2)) =
        fun x ↦ s⁻¹ * (D1 (s * x, q.2) * P (s * x, q.2)) := funext fun _ ↦ by
      simp [D1', P']; ring
    rw [partialFst_def, hfn, deriv_const_mul_field,
      deriv_comp_const_mul_eq (f := fun u ↦ D1 (u, q.2) * P (u, q.2)) hs,
      inv_mul_cancel_left₀ hs, partialFst_def]
  rw [isFokkerPlanckSolOn_iff, isFokkerPlanckSolOn_iff]
  refine ⟨fun ⟨ht, hDP, hx, hxx, heq⟩ ↦ ⟨fun q hq ↦ ht _ hq,
    fun q hq ↦ (hDP_iff q.1 q.2).mpr (hDP _ hq), fun q hq ↦ (hPx_iff q.1 q.2).mpr (hx _ hq),
    fun q hq ↦ (hPxx_iff q.1 q.2).mpr (hxx _ hq), fun q hq ↦ ?_⟩,
    fun ⟨ht', hDP', hx', hxx', heq'⟩ ↦ ?_⟩
  · change partialSnd P' q = fokkerPlanckOp D1' 1 P' q
    rw [show partialSnd P' q = partialSnd P (s * q.1, q.2) from rfl, heq _ hq,
      fokkerPlanckOp_def, fokkerPlanckOp_def, hDP_fst, hPxx_eq]; ring
  · have hmem : ∀ p ∈ Ω, (s⁻¹ * p.1, p.2) ∈ (fun q : ℝ × ℝ ↦ (s * q.1, q.2)) ⁻¹' Ω :=
      fun p hp ↦ by simp [mem_preimage, mul_inv_cancel_left₀ hs, hp]
    have hss : ∀ x : ℝ, s * (s⁻¹ * x) = x := fun x ↦ mul_inv_cancel_left₀ hs x
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · have h1 := ht' (s⁻¹ * p.1, p.2) (hmem p hp); dsimp only at h1; rwa [hss p.1] at h1
    · have h1 := (hDP_iff (s⁻¹ * p.1) p.2).mp (hDP' _ (hmem p hp)); rwa [hss p.1] at h1
    · have h1 := (hPx_iff (s⁻¹ * p.1) p.2).mp (hx' _ (hmem p hp)); rwa [hss p.1] at h1
    · have h1 := (hPxx_iff (s⁻¹ * p.1) p.2).mp (hxx' _ (hmem p hp)); rwa [hss p.1] at h1
    · have h0 := heq' (s⁻¹ * p.1, p.2) (hmem p hp)
      change partialSnd P' (s⁻¹ * p.1, p.2) = fokkerPlanckOp D1' 1 P' (s⁻¹ * p.1, p.2) at h0
      have hSnd : partialSnd P' (s⁻¹ * p.1, p.2) = partialSnd P p := by
        simp [partialSnd_def, P', hss p.1]
      rw [hSnd, fokkerPlanckOp_def, hDP_fst, hPxx_eq, hss p.1] at h0
      rw [fokkerPlanckOp_def, h0]; ring

/-- Space-rescaling reduction setting positive diffusion `0 < D2` to unity (`D2 = 1`)
(`\label{tFPE}`, line 104). -/
theorem isFokkerPlanckSolOn_of_rescaled_space {Ω : Set (ℝ × ℝ)} {D1 : ℝ × ℝ → ℝ}
    {D2 : ℝ} {P : ℝ × ℝ → ℝ} (hD2 : 0 < D2) (h : IsFokkerPlanckSolOn Ω D1 D2 P) :
    IsFokkerPlanckSolOn ((fun q : ℝ × ℝ ↦ (Real.sqrt D2 * q.1, q.2)) ⁻¹' Ω)
      (fun q ↦ D1 (Real.sqrt D2 * q.1, q.2) / Real.sqrt D2) 1
      (fun q ↦ P (Real.sqrt D2 * q.1, q.2)) :=
  (isFokkerPlanckSolOn_rescaled_space_iff hD2).mp h

end FokkerPlanck

/-! ### 3. Time-Dependent Schrödinger Equation and Fokker–Planck Correspondence -/

section SchrodingerCorrespondence

/-- Time-dependent Schrödinger potential `V = (∂_x W)^2 - ∂_x^2 W - ∂_t W` (`\label{S-like-1}`). -/
noncomputable def prepotentialPotential (W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialFst W p ^ 2 - partialFst (partialFst W) p - partialSnd W p

/-- Definitional unfolding of `prepotentialPotential`. -/
theorem prepotentialPotential_def (W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    prepotentialPotential W p =
      partialFst W p ^ 2 - partialFst (partialFst W) p - partialSnd W p := by rfl

/-- Pointwise evaluation formula for `prepotentialPotential`. -/
@[simp, grind =]
theorem prepotentialPotential_apply (W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    prepotentialPotential W p =
      partialFst W p ^ 2 - partialFst (partialFst W) p - partialSnd W p := by rfl

/-- Spatial time-dependent Schrödinger operator `-∂_x^2 ψ + V ψ` over `[RCLike 𝕜]`. -/
noncomputable def timeDepSchrodingerOp {𝕜 : Type*} [RCLike 𝕜] (V ψ : ℝ × ℝ → 𝕜) (p : ℝ × ℝ) :
    𝕜 :=
  -partialFst (partialFst ψ) p + V p * ψ p

/-- Definitional unfolding of `timeDepSchrodingerOp`. -/
theorem timeDepSchrodingerOp_def {𝕜 : Type*} [RCLike 𝕜] (V ψ : ℝ × ℝ → 𝕜) (p : ℝ × ℝ) :
    timeDepSchrodingerOp V ψ p = -partialFst (partialFst ψ) p + V p * ψ p := by rfl

/-- Pointwise evaluation formula for `timeDepSchrodingerOp`. -/
@[simp, grind =]
theorem timeDepSchrodingerOp_apply {𝕜 : Type*} [RCLike 𝕜] (V ψ : ℝ × ℝ → 𝕜) (p : ℝ × ℝ) :
    timeDepSchrodingerOp V ψ p = -partialFst (partialFst ψ) p + V p * ψ p := by rfl

/-- Horizontal-slice bridge identifying `timeDepSchrodingerOp` (`𝕜 = ℝ`) with
`ODE.schrodingerOp`. -/
theorem timeDepSchrodingerOp_eq_ode (V ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    timeDepSchrodingerOp V ψ p =
      ODE.schrodingerOp (fun x ↦ V (x, p.2)) (fun x ↦ ψ (x, p.2)) p.1 := by rfl

/-- `timeDepSchrodingerOp` annihilates the zero wavefunction. -/
theorem timeDepSchrodingerOp_zero {𝕜 : Type*} [RCLike 𝕜] (V : ℝ × ℝ → 𝕜) (p : ℝ × ℝ) :
    timeDepSchrodingerOp V 0 p = 0 := by
  rw [timeDepSchrodingerOp_def, partialFst_zero_fn, partialFst_zero_fn]; simp

/-- Scalar homogeneity of `timeDepSchrodingerOp`. -/
theorem timeDepSchrodingerOp_smul {𝕜 : Type*} [RCLike 𝕜] (V : ℝ × ℝ → 𝕜) (c : 𝕜)
    (ψ : ℝ × ℝ → 𝕜) (p : ℝ × ℝ) :
    timeDepSchrodingerOp V (fun q ↦ c * ψ q) p = c * timeDepSchrodingerOp V ψ p := by
  have hxx : partialFst (partialFst (fun q ↦ c * ψ q)) p = c * partialFst (partialFst ψ) p := by
    rw [show partialFst (fun q ↦ c * ψ q) = fun q ↦ c * partialFst ψ q from
      funext fun q ↦ partialFst_const_mul_field c ψ q]
    exact partialFst_const_mul_field c (partialFst ψ) p
  rw [timeDepSchrodingerOp_def, hxx, timeDepSchrodingerOp_def]; ring

/-- Local congruence of `timeDepSchrodingerOp` on an open set `Ω`. -/
theorem timeDepSchrodingerOp_congrOn {𝕜 : Type*} [RCLike 𝕜] {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {V₁ V₂ ψ₁ ψ₂ : ℝ × ℝ → 𝕜} {p : ℝ × ℝ} (hp : p ∈ Ω)
    (hV : EqOn V₁ V₂ Ω) (hψ : EqOn ψ₁ ψ₂ Ω) :
    timeDepSchrodingerOp V₁ ψ₁ p = timeDepSchrodingerOp V₂ ψ₂ p := by
  rw [timeDepSchrodingerOp_def, partialFst_congrOn hΩ hp fun q hq ↦ partialFst_congrOn hΩ hq hψ,
    hV hp, hψ hp, timeDepSchrodingerOp_def]

/-- Classical slicewise solution predicate for `α ∂_t ψ = -∂_x^2 ψ + V ψ` (`\label{gen}`). -/
def IsTimeDepSchrodingerSolOn {𝕜 : Type*} [RCLike 𝕜] (Ω : Set (ℝ × ℝ)) (α : 𝕜)
    (V ψ : ℝ × ℝ → 𝕜) : Prop :=
  (∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ ψ (p.1, t)) p.2) ∧
    (∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ ψ (x, p.2)) p.1) ∧
    (∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ partialFst ψ (x, p.2)) p.1) ∧
    ∀ p ∈ Ω, α * partialSnd ψ p = timeDepSchrodingerOp V ψ p

/-- Definitional unfolding of `IsTimeDepSchrodingerSolOn`. -/
theorem isTimeDepSchrodingerSolOn_def {𝕜 : Type*} [RCLike 𝕜] (Ω : Set (ℝ × ℝ)) (α : 𝕜)
    (V ψ : ℝ × ℝ → 𝕜) :
    IsTimeDepSchrodingerSolOn Ω α V ψ =
      ((∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ ψ (p.1, t)) p.2) ∧
        (∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ ψ (x, p.2)) p.1) ∧
        (∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ partialFst ψ (x, p.2)) p.1) ∧
        ∀ p ∈ Ω, α * partialSnd ψ p = timeDepSchrodingerOp V ψ p) := by rfl

/-- Characterization of `IsTimeDepSchrodingerSolOn`. -/
@[simp, grind =]
theorem isTimeDepSchrodingerSolOn_iff {𝕜 : Type*} [RCLike 𝕜] (Ω : Set (ℝ × ℝ)) (α : 𝕜)
    (V ψ : ℝ × ℝ → 𝕜) :
    IsTimeDepSchrodingerSolOn Ω α V ψ ↔
      (∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ ψ (p.1, t)) p.2) ∧
        (∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ ψ (x, p.2)) p.1) ∧
        (∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ partialFst ψ (x, p.2)) p.1) ∧
        ∀ p ∈ Ω, α * partialSnd ψ p = timeDepSchrodingerOp V ψ p := by exact Iff.rfl

/-- Domain monotonicity of `IsTimeDepSchrodingerSolOn`. -/
theorem IsTimeDepSchrodingerSolOn.mono {𝕜 : Type*} [RCLike 𝕜] {Ω Ω' : Set (ℝ × ℝ)}
    {α : 𝕜} {V ψ : ℝ × ℝ → 𝕜} (h : IsTimeDepSchrodingerSolOn Ω α V ψ) (hsub : Ω' ⊆ Ω) :
    IsTimeDepSchrodingerSolOn Ω' α V ψ :=
  ⟨fun p hp ↦ h.1 p (hsub hp), fun p hp ↦ h.2.1 p (hsub hp), fun p hp ↦ h.2.2.1 p (hsub hp),
    fun p hp ↦ h.2.2.2 p (hsub hp)⟩

/-- The zero wavefunction solves the time-dependent Schrödinger equation on any domain. -/
theorem isTimeDepSchrodingerSolOn_zero {𝕜 : Type*} [RCLike 𝕜] (Ω : Set (ℝ × ℝ))
    (α : 𝕜) (V : ℝ × ℝ → 𝕜) :
    IsTimeDepSchrodingerSolOn Ω α V 0 :=
  ⟨fun _ _ ↦ differentiableAt_const 0, fun _ _ ↦ differentiableAt_const 0,
    fun _ _ ↦ by rw [partialFst_zero_fn]; exact differentiableAt_const 0,
    fun _ _ ↦ by rw [partialSnd_zero_fn, Pi.zero_apply, mul_zero, timeDepSchrodingerOp_zero]⟩

/-- Sum of two solutions to the time-dependent Schrödinger equation on an open set `Ω`. -/
theorem IsTimeDepSchrodingerSolOn.add {𝕜 : Type*} [RCLike 𝕜] {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {α : 𝕜} {V ψ₁ ψ₂ : ℝ × ℝ → 𝕜} (h1 : IsTimeDepSchrodingerSolOn Ω α V ψ₁)
    (h2 : IsTimeDepSchrodingerSolOn Ω α V ψ₂) :
    IsTimeDepSchrodingerSolOn Ω α V (fun q ↦ ψ₁ q + ψ₂ q) := by
  rcases h1 with ⟨ht1, hx1, hxx1, heq1⟩
  rcases h2 with ⟨ht2, hx2, hxx2, heq2⟩
  have hfst_add : EqOn (partialFst (fun q ↦ ψ₁ q + ψ₂ q))
      (fun q ↦ partialFst ψ₁ q + partialFst ψ₂ q) Ω := fun q hq ↦
    partialFst_add (hx1 q hq) (hx2 q hq)
  refine ⟨fun p hp ↦ (ht1 p hp).add (ht2 p hp), fun p hp ↦ (hx1 p hp).add (hx2 p hp),
    fun p hp ↦ differentiableAt_fst_congrOn hΩ _ _ hp ((hxx1 p hp).add (hxx2 p hp)) hfst_add.symm,
    fun p hp ↦ ?_⟩
  have hxx : partialFst (partialFst (fun q ↦ ψ₁ q + ψ₂ q)) p =
      partialFst (partialFst ψ₁) p + partialFst (partialFst ψ₂) p := by
    rw [partialFst_congrOn hΩ hp hfst_add]; exact partialFst_add (hxx1 p hp) (hxx2 p hp)
  rw [partialSnd_add (ht1 p hp) (ht2 p hp), mul_add, heq1 p hp, heq2 p hp,
    timeDepSchrodingerOp_def, timeDepSchrodingerOp_def, timeDepSchrodingerOp_def, hxx]; ring

/-- Scalar multiple of a solution to the time-dependent Schrödinger equation. -/
theorem IsTimeDepSchrodingerSolOn.smul {𝕜 : Type*} [RCLike 𝕜] {Ω : Set (ℝ × ℝ)}
    {α : 𝕜} {V ψ : ℝ × ℝ → 𝕜} (c : 𝕜) (h : IsTimeDepSchrodingerSolOn Ω α V ψ) :
    IsTimeDepSchrodingerSolOn Ω α V (fun q ↦ c * ψ q) := by
  rcases h with ⟨ht, hx, hxx, heq⟩
  refine ⟨fun p hp ↦ (ht p hp).const_mul c, fun p hp ↦ (hx p hp).const_mul c,
    fun p hp ↦ ?_,
    fun p hp ↦ by rw [partialSnd_const_mul_field, timeDepSchrodingerOp_smul, ← heq p hp]; ring⟩
  rw [show (fun x ↦ partialFst (fun q ↦ c * ψ q) (x, p.2)) = fun x ↦ c * partialFst ψ (x, p.2)
    from funext fun x ↦ partialFst_const_mul_field c ψ (x, p.2)]
  exact (hxx p hp).const_mul c

/-- Local congruence of `IsTimeDepSchrodingerSolOn` on an open set `Ω`. -/
theorem IsTimeDepSchrodingerSolOn.congrOn {𝕜 : Type*} [RCLike 𝕜] {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) {α : 𝕜} {V₁ V₂ ψ₁ ψ₂ : ℝ × ℝ → 𝕜}
    (h : IsTimeDepSchrodingerSolOn Ω α V₁ ψ₁) (hV : EqOn V₁ V₂ Ω) (hψ : EqOn ψ₁ ψ₂ Ω) :
    IsTimeDepSchrodingerSolOn Ω α V₂ ψ₂ := by
  rcases h with ⟨ht, hx, hxx, heq⟩
  refine ⟨fun p hp ↦ differentiableAt_snd_congrOn hΩ ψ₁ ψ₂ hp (ht p hp) hψ,
    fun p hp ↦ differentiableAt_fst_congrOn hΩ ψ₁ ψ₂ hp (hx p hp) hψ,
    fun p hp ↦ differentiableAt_fst_congrOn hΩ (partialFst ψ₁) (partialFst ψ₂) hp (hxx p hp)
      (fun q hq ↦ partialFst_congrOn hΩ hq hψ),
    fun p hp ↦ by rw [partialSnd_congrOn hΩ hp hψ.symm, heq p hp,
      timeDepSchrodingerOp_congrOn hΩ hp hV hψ]⟩

private lemma partialFst_prepotentialDrift_mul_exp {W ψ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hWx : DifferentiableAt ℝ (fun x ↦ W (x, p.2)) p.1)
    (hWxx : DifferentiableAt ℝ (fun x ↦ partialFst W (x, p.2)) p.1)
    (hψx : DifferentiableAt ℝ (fun x ↦ ψ (x, p.2)) p.1) :
    partialFst (fun q ↦ prepotentialDrift W q * (Real.exp (-W q) * ψ q)) p =
      Real.exp (-W p) * (-2 * partialFst (partialFst W) p * ψ p +
        2 * partialFst W p ^ 2 * ψ p - 2 * partialFst W p * partialFst ψ p) := by
  have hFstP : partialFst (fun q ↦ Real.exp (-W q) * ψ q) p =
      Real.exp (-W p) * (-partialFst W p * ψ p + partialFst ψ p) := by
    simpa [neg_one_mul] using partialFst_exp_mul_eq (-1) hWx hψx
  rw [partialFst_mul (hWxx.const_mul (-2)) ((hWx.neg.exp).mul hψx), hFstP,
    show partialFst (prepotentialDrift W) p = -2 * partialFst (partialFst W) p from
      partialFst_const_mul_field (-2) (partialFst W) p, prepotentialDrift_def]
  ring

/-- Exact equivalence between the Fokker–Planck equation `\label{tFPE}` (`D2 = 1`,
`D1 = -2 ∂_x W`) for `P = exp (-W) * ψ` and `\label{S-like-1}` for `ψ` on an open set `Ω`,
under minimal slicewise `C^{2,1}` regularity on `W`. -/
theorem isFokkerPlanckSolOn_prepotentialDrift_iff {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {W ψ : ℝ × ℝ → ℝ}
    (hWt : ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ W (p.1, t)) p.2)
    (hWx : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ W (x, p.2)) p.1)
    (hWxx : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ partialFst W (x, p.2)) p.1) :
    IsFokkerPlanckSolOn Ω (prepotentialDrift W) 1 (fun q ↦ Real.exp (-W q) * ψ q) ↔
      IsTimeDepSchrodingerSolOn Ω (-1 : ℝ) (prepotentialPotential W) ψ := by
  let P : ℝ × ℝ → ℝ := fun q ↦ Real.exp (-W q) * ψ q
  have hP_eq : P = fun q ↦ Real.exp ((-1) * W q) * ψ q := funext fun q ↦ by simp [P]
  have hψ_eq : ψ = fun q ↦ Real.exp (1 * W q) * P q := funext fun q ↦ by
    simp [P, ← mul_assoc, ← Real.exp_add]
  have hPt_iff : ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ P (p.1, t)) p.2 ↔
      DifferentiableAt ℝ (fun t ↦ ψ (p.1, t)) p.2 := fun p hp ↦
    ⟨fun h ↦ (((hWt p hp).exp).mul h).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [P, ← mul_assoc, ← Real.exp_add]),
      fun h ↦ ((hWt p hp).neg.exp).mul h⟩
  have hPx_iff : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ P (x, p.2)) p.1 ↔
      DifferentiableAt ℝ (fun x ↦ ψ (x, p.2)) p.1 := fun p hp ↦
    ⟨fun h ↦ (((hWx p hp).exp).mul h).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [P, ← mul_assoc, ← Real.exp_add]),
      fun h ↦ ((hWx p hp).neg.exp).mul h⟩
  rw [isFokkerPlanckSolOn_iff, isTimeDepSchrodingerSolOn_iff]
  refine ⟨fun ⟨hPt, _, hPx, hPxx, heq⟩ ↦ ?_, fun ⟨hψt, hψx, hψxx, heq⟩ ↦ ?_⟩
  · have hψx' : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ ψ (x, p.2)) p.1 := fun p hp ↦
      (hPx_iff p hp).mp (hPx p hp)
    have hψxx' : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ partialFst ψ (x, p.2)) p.1 := fun p hp ↦ by
      have hsub := partialFst_partialFst_exp_mul hΩ (W := W) (F := P) 1 hWx hWxx hPx hPxx hp
      rw [← hψ_eq] at hsub; exact hsub.1
    refine ⟨fun p hp ↦ (hPt_iff p hp).mp (hPt p hp), hψx', hψxx', fun p hp ↦ ?_⟩
    have hPxx_eq := (partialFst_partialFst_exp_mul hΩ (W := W) (F := ψ) (-1)
      hWx hWxx hψx' hψxx' hp).2
    rw [← hP_eq] at hPxx_eq; simp only [neg_one_mul] at hPxx_eq
    have h1 := heq p hp
    rw [partialSnd_exp_neg_mul (hWt p hp) ((hPt_iff p hp).mp (hPt p hp)), fokkerPlanckOp_def,
      partialFst_prepotentialDrift_mul_exp (hWx p hp) (hWxx p hp) (hψx' p hp), hPxx_eq] at h1
    have hcancel : Real.exp (-W p) * (-partialSnd W p * ψ p + partialSnd ψ p) =
        Real.exp (-W p) * (partialFst (partialFst ψ) p -
          (partialFst W p ^ 2 - partialFst (partialFst W) p) * ψ p) := by rw [h1]; ring
    have hcore := mul_left_cancel₀ (Real.exp_ne_zero (-W p)) hcancel
    rw [timeDepSchrodingerOp_def, prepotentialPotential_def]; linarith
  · have hPx' : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ P (x, p.2)) p.1 := fun p hp ↦
      (hPx_iff p hp).mpr (hψx p hp)
    have hPxx_all : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ partialFst P (x, p.2)) p.1 ∧
        partialFst (partialFst P) p = Real.exp (-W p) *
          ((partialFst W p ^ 2 - partialFst (partialFst W) p) * ψ p -
            2 * partialFst W p * partialFst ψ p + partialFst (partialFst ψ) p) := fun p hp ↦ by
      have hsub := partialFst_partialFst_exp_mul hΩ (W := W) (F := ψ) (-1) hWx hWxx hψx hψxx hp
      rw [← hP_eq] at hsub; simp only [neg_one_mul] at hsub
      exact ⟨hsub.1, by rw [hsub.2]; ring⟩
    refine ⟨fun p hp ↦ (hPt_iff p hp).mpr (hψt p hp),
      fun p hp ↦ ((hWxx p hp).const_mul (-2)).mul (hPx' p hp), hPx',
      fun p hp ↦ (hPxx_all p hp).1, fun p hp ↦ ?_⟩
    have h1 := heq p hp; rw [timeDepSchrodingerOp_def, prepotentialPotential_def] at h1
    rw [partialSnd_exp_neg_mul (hWt p hp) (hψt p hp), fokkerPlanckOp_def,
      partialFst_prepotentialDrift_mul_exp (hWx p hp) (hWxx p hp) (hψx p hp), (hPxx_all p hp).2]
    have hlin : -partialSnd W p * ψ p + partialSnd ψ p =
        partialFst (partialFst ψ) p -
          (partialFst W p ^ 2 - partialFst (partialFst W) p) * ψ p := by linarith
    rw [hlin]; ring

/-- Inverse form of the `\label{tFPE}` ↔ `\label{S-like-1}` equivalence (`ψ = exp W * P`). -/
theorem isFokkerPlanckSolOn_prepotentialDrift_iff_mul_exp {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {W P : ℝ × ℝ → ℝ}
    (hWt : ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ W (p.1, t)) p.2)
    (hWx : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ W (x, p.2)) p.1)
    (hWxx : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ partialFst W (x, p.2)) p.1) :
    IsFokkerPlanckSolOn Ω (prepotentialDrift W) 1 P ↔
      IsTimeDepSchrodingerSolOn Ω (-1 : ℝ) (prepotentialPotential W)
        (fun q ↦ Real.exp (W q) * P q) := by
  simpa only [show (fun q ↦ Real.exp (-W q) * (Real.exp (W q) * P q)) = P from funext fun q ↦ by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]] using
    isFokkerPlanckSolOn_prepotentialDrift_iff hΩ (ψ := fun q ↦ Real.exp (W q) * P q) hWt hWx hWxx

/-- Stationary equivalence (lines 113, 142): on open `Ω`, `exp (-W)` solves `\label{S-like-1}`
iff `∂_t W = 0` on `Ω`. -/
theorem isTimeDepSchrodingerSolOn_exp_neg_iff_partialSnd_eq_zero {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) {W : ℝ × ℝ → ℝ}
    (hWt : ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ W (p.1, t)) p.2)
    (hWx : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ W (x, p.2)) p.1)
    (hWxx : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ partialFst W (x, p.2)) p.1) :
    IsTimeDepSchrodingerSolOn Ω (-1 : ℝ) (prepotentialPotential W) (fun q ↦ Real.exp (-W q)) ↔
      ∀ p ∈ Ω, partialSnd W p = 0 := by
  have hxx (p : ℝ × ℝ) (hp : p ∈ Ω) := partialFst_partialFst_exp_neg hΩ hWx hWxx hp
  have hSnd (p : ℝ × ℝ) (hp : p ∈ Ω) : partialSnd (fun q ↦ Real.exp (-W q)) p =
      Real.exp (-W p) * (-partialSnd W p) := (hWt p hp).hasDerivAt.neg.exp.deriv
  refine ⟨fun h p hp ↦ ?_, fun hs ↦ ⟨fun p hp ↦ (hWt p hp).neg.exp,
    fun p hp ↦ (hWx p hp).neg.exp, fun p hp ↦ (hxx p hp).1, fun p hp ↦ ?_⟩⟩
  · have h1 := h.2.2.2 p hp
    rw [hSnd p hp, timeDepSchrodingerOp_def, (hxx p hp).2, prepotentialPotential_def] at h1
    linarith [mul_left_cancel₀ (Real.exp_ne_zero (-W p))
      (show Real.exp (-W p) * partialSnd W p = Real.exp (-W p) * (-partialSnd W p) by linarith)]
  · rw [hSnd p hp, hs p hp, neg_zero, mul_zero, mul_zero, timeDepSchrodingerOp_def,
      (hxx p hp).2, prepotentialPotential_def, hs p hp]; ring

/-- Stationary Fokker–Planck equivalence (lines 113, 142): on open `Ω`, `exp (-2 * W)` solves
`\label{tFPE}` with drift `-2 ∂_x W` iff `∂_t W = 0` on `Ω`. -/
theorem isFokkerPlanckSolOn_stationary_exp_neg_two_mul_iff {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {W : ℝ × ℝ → ℝ}
    (hWt : ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ W (p.1, t)) p.2)
    (hWx : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ W (x, p.2)) p.1)
    (hWxx : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ partialFst W (x, p.2)) p.1) :
    IsFokkerPlanckSolOn Ω (prepotentialDrift W) 1 (fun q ↦ Real.exp (-2 * W q)) ↔
      ∀ p ∈ Ω, partialSnd W p = 0 := by
  rw [show (fun q ↦ Real.exp (-2 * W q)) = fun q ↦ Real.exp (-W q) * Real.exp (-W q) from
      funext fun q ↦ by rw [← Real.exp_add]; ring_nf,
    isFokkerPlanckSolOn_prepotentialDrift_iff hΩ hWt hWx hWxx,
    isTimeDepSchrodingerSolOn_exp_neg_iff_partialSnd_eq_zero hΩ hWt hWx hWxx]

/-- Stationary solution (line 113): if `∂_t W = 0` on open `Ω` with slicewise `C^{2,1}`
regularity, then `exp (-W)` solves `\label{S-like-1}` and `exp (-2 * W)` solves `\label{tFPE}`. -/
theorem isFokkerPlanckSolOn_stationary_exp_neg_two_mul {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {W : ℝ × ℝ → ℝ}
    (hWt : ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ W (p.1, t)) p.2)
    (hWx : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ W (x, p.2)) p.1)
    (hWxx : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ partialFst W (x, p.2)) p.1)
    (hstat : ∀ p ∈ Ω, partialSnd W p = 0) :
    IsTimeDepSchrodingerSolOn Ω (-1 : ℝ) (prepotentialPotential W) (fun q ↦ Real.exp (-W q)) ∧
      IsFokkerPlanckSolOn Ω (prepotentialDrift W) 1 (fun q ↦ Real.exp (-2 * W q)) :=
  ⟨(isTimeDepSchrodingerSolOn_exp_neg_iff_partialSnd_eq_zero hΩ hWt hWx hWxx).mpr hstat,
    (isFokkerPlanckSolOn_stationary_exp_neg_two_mul_iff hΩ hWt hWx hWxx).mpr hstat⟩

/-- Non-stationary obstruction (lines 113, 142): if `∂_t W p ≠ 0` at some `p ∈ Ω`, then
`exp (-W)` does not solve `\label{S-like-1}` and `exp (-2 * W)` does not solve `\label{tFPE}`. -/
theorem not_stationary_exp_neg_solOn_of_partialSnd_ne_zero {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {W : ℝ × ℝ → ℝ}
    (hWt : ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ W (p.1, t)) p.2)
    (hWx : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ W (x, p.2)) p.1)
    (hWxx : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ partialFst W (x, p.2)) p.1)
    (hne : ∃ p ∈ Ω, partialSnd W p ≠ 0) :
    ¬ IsTimeDepSchrodingerSolOn Ω (-1 : ℝ) (prepotentialPotential W) (fun q ↦ Real.exp (-W q)) ∧
      ¬ IsFokkerPlanckSolOn Ω (prepotentialDrift W) 1 (fun q ↦ Real.exp (-2 * W q)) := by
  obtain ⟨p, hp, hne⟩ := hne
  exact ⟨fun h ↦ hne ((isTimeDepSchrodingerSolOn_exp_neg_iff_partialSnd_eq_zero hΩ hWt hWx hWxx).mp
      h p hp),
    fun h ↦ hne ((isFokkerPlanckSolOn_stationary_exp_neg_two_mul_iff hΩ hWt hWx hWxx).mp h p hp)⟩

end SchrodingerCorrespondence

/-! ### 4. Time-Dependent Darboux Transformation (`\label{gen}`, `\label{Darboux}`) -/

section TimeDepDarboux

/-- Spatial logarithmic derivative `∂_x ψ₀ / ψ₀` of `ψ₀ : ℝ × ℝ → 𝕜`. -/
noncomputable def darbouxLogDeriv {𝕜 : Type*} [RCLike 𝕜] (ψ₀ : ℝ × ℝ → 𝕜) (p : ℝ × ℝ) : 𝕜 :=
  partialFst ψ₀ p / ψ₀ p

/-- Definitional unfolding of `darbouxLogDeriv`. -/
theorem darbouxLogDeriv_def {𝕜 : Type*} [RCLike 𝕜] (ψ₀ : ℝ × ℝ → 𝕜) (p : ℝ × ℝ) :
    darbouxLogDeriv ψ₀ p = partialFst ψ₀ p / ψ₀ p := by rfl

/-- Pointwise evaluation formula for `darbouxLogDeriv`. -/
@[simp, grind =]
theorem darbouxLogDeriv_apply {𝕜 : Type*} [RCLike 𝕜] (ψ₀ : ℝ × ℝ → 𝕜) (p : ℝ × ℝ) :
    darbouxLogDeriv ψ₀ p = partialFst ψ₀ p / ψ₀ p := by rfl

/-- For real nonvanishing `ψ₀`, `darbouxLogDeriv ψ₀` equals `∂_x (log |ψ₀|)`. -/
theorem darbouxLogDeriv_eq_partialFst_log_abs {ψ₀ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hψ₀ : DifferentiableAt ℝ (fun x ↦ ψ₀ (x, p.2)) p.1) (h0 : ψ₀ p ≠ 0) :
    darbouxLogDeriv ψ₀ p = partialFst (fun q ↦ Real.log |ψ₀ q|) p := by
  have hlog : HasDerivAt (fun x ↦ Real.log |ψ₀ (x, p.2)|) (partialFst ψ₀ p / ψ₀ p) p.1 := by
    rw [show (fun x ↦ Real.log |ψ₀ (x, p.2)|) = fun x ↦ Real.log (ψ₀ (x, p.2)) from
      funext fun _ ↦ Real.log_abs _]
    exact hψ₀.hasDerivAt.log h0
  rw [darbouxLogDeriv_def, partialFst_def (fun q ↦ Real.log |ψ₀ q|) p, hlog.deriv, partialFst_def]

/-- Positive specialization: when `0 < ψ₀ p`, `darbouxLogDeriv ψ₀ p = ∂_x (log ψ₀)(p)`. -/
theorem darbouxLogDeriv_eq_partialFst_log {ψ₀ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hψ₀ : DifferentiableAt ℝ (fun x ↦ ψ₀ (x, p.2)) p.1) (h0 : 0 < ψ₀ p) :
    darbouxLogDeriv ψ₀ p = partialFst (fun q ↦ Real.log (ψ₀ q)) p := by
  rw [darbouxLogDeriv_eq_partialFst_log_abs hψ₀ h0.ne', partialFst_def, partialFst_def]
  simp only [Real.log_abs]

/-- Spatial logarithmic derivative of `exp (-W)`. -/
theorem darbouxLogDeriv_exp_neg {W : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hW : DifferentiableAt ℝ (fun x ↦ W (x, p.2)) p.1) :
    darbouxLogDeriv (fun q ↦ Real.exp (-W q)) p = -partialFst W p := by
  have hE : HasDerivAt (fun x ↦ Real.exp (-W (x, p.2)))
      (Real.exp (-W p) * (-partialFst W p)) p.1 := hW.hasDerivAt.neg.exp
  rw [darbouxLogDeriv_def, partialFst_def, hE.deriv, mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]

/-- Time-dependent Darboux partner potential `Ṽ = V - 2 ∂_x (∂_x ψ₀ / ψ₀)` (`\label{Darboux}`). -/
noncomputable def darbouxPotentialTD {𝕜 : Type*} [RCLike 𝕜] (V ψ₀ : ℝ × ℝ → 𝕜) (p : ℝ × ℝ) :
    𝕜 :=
  V p - 2 * partialFst (darbouxLogDeriv ψ₀) p

/-- Definitional unfolding of `darbouxPotentialTD`. -/
theorem darbouxPotentialTD_def {𝕜 : Type*} [RCLike 𝕜] (V ψ₀ : ℝ × ℝ → 𝕜) (p : ℝ × ℝ) :
    darbouxPotentialTD V ψ₀ p = V p - 2 * partialFst (darbouxLogDeriv ψ₀) p := by rfl

/-- Pointwise evaluation formula for `darbouxPotentialTD`. -/
@[simp, grind =]
theorem darbouxPotentialTD_apply {𝕜 : Type*} [RCLike 𝕜] (V ψ₀ : ℝ × ℝ → 𝕜) (p : ℝ × ℝ) :
    darbouxPotentialTD V ψ₀ p = V p - 2 * partialFst (darbouxLogDeriv ψ₀) p := by rfl

/-- Horizontal-slice bridge connecting `darbouxPotentialTD` (`𝕜 = ℝ`) to `ODE.darbouxPotential`. -/
theorem darbouxPotentialTD_eq_ode {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {V ψ₀ : ℝ × ℝ → ℝ}
    (hψ₀ : ContDiffOn ℝ 2 ψ₀ Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) (h0 : ψ₀ p ≠ 0) :
    darbouxPotentialTD V ψ₀ p =
      ODE.darbouxPotential (fun x ↦ V (x, p.2)) (fun x ↦ ψ₀ (x, p.2)) p.1 := by
  have hmem : {x : ℝ | (x, p.2) ∈ Ω} ∈ 𝓝 p.1 :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
  have hcont : ContinuousAt (fun x ↦ ψ₀ (x, p.2)) p.1 :=
    (hψ₀.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ hx).continuousAt hmem
  have hev : (fun x ↦ darbouxLogDeriv ψ₀ (x, p.2)) =ᶠ[𝓝 p.1]
      fun x ↦ deriv (fun s ↦ Real.log |ψ₀ (s, p.2)|) x := by
    filter_upwards [hmem, hcont.eventually_ne h0] with x hx hnx
    rw [darbouxLogDeriv_eq_partialFst_log_abs (hψ₀.differentiableAt_fst hΩ (by norm_num) hx) hnx,
      partialFst_def]
  rw [darbouxPotentialTD_def, ODE.darbouxPotential_def, partialFst_def, hev.deriv_eq]

/-- Time-dependent Darboux transform `ψ̃ = ∂_x ψ - (∂_x ψ₀ / ψ₀) ψ` (`\label{Darboux}`). -/
noncomputable def darbouxTransformTD {𝕜 : Type*} [RCLike 𝕜] (ψ₀ ψ : ℝ × ℝ → 𝕜) (p : ℝ × ℝ) : 𝕜 :=
  partialFst ψ p - darbouxLogDeriv ψ₀ p * ψ p

/-- Definitional unfolding of `darbouxTransformTD`. -/
theorem darbouxTransformTD_def {𝕜 : Type*} [RCLike 𝕜] (ψ₀ ψ : ℝ × ℝ → 𝕜) (p : ℝ × ℝ) :
    darbouxTransformTD ψ₀ ψ p = partialFst ψ p - darbouxLogDeriv ψ₀ p * ψ p := by rfl

/-- Pointwise evaluation formula for `darbouxTransformTD`. -/
@[simp, grind =]
theorem darbouxTransformTD_apply {𝕜 : Type*} [RCLike 𝕜] (ψ₀ ψ : ℝ × ℝ → 𝕜) (p : ℝ × ℝ) :
    darbouxTransformTD ψ₀ ψ p = partialFst ψ p - darbouxLogDeriv ψ₀ p * ψ p := by rfl

/-- Horizontal-slice bridge connecting `darbouxTransformTD` (`𝕜 = ℝ`) to `ODE.darbouxTransform`. -/
theorem darbouxTransformTD_eq_ode {ψ₀ ψ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h0 : ψ₀ p ≠ 0) :
    darbouxTransformTD ψ₀ ψ p =
      ODE.darbouxTransform (fun x ↦ ψ₀ (x, p.2)) (fun x ↦ ψ (x, p.2)) p.1 := by
  rw [darbouxTransformTD_def, darbouxLogDeriv_def, ODE.darbouxTransform_eq_sub h0]; rfl

/-- Regularity preservation for `darbouxLogDeriv`. -/
theorem contDiffOn_darbouxLogDeriv {𝕜 : Type*} [RCLike 𝕜] {m : WithTop ℕ∞}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψ₀ : ℝ × ℝ → 𝕜}
    (hψ₀ : ContDiffOn ℝ (m + 1) ψ₀ Ω) (h0 : ∀ p ∈ Ω, ψ₀ p ≠ 0) :
    ContDiffOn ℝ m (darbouxLogDeriv ψ₀) Ω :=
  ((hψ₀.partialFst hΩ).mul ((hψ₀.of_le le_self_add).fun_inv h0)).congr fun _ _ ↦ by
    rw [darbouxLogDeriv_def, div_eq_mul_inv]

/-- Regularity preservation for `darbouxTransformTD` (`C^(m+1)` → `C^m`). -/
theorem contDiffOn_darbouxTransformTD {𝕜 : Type*} [RCLike 𝕜] {m : WithTop ℕ∞}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψ₀ ψ : ℝ × ℝ → 𝕜}
    (hψ₀ : ContDiffOn ℝ (m + 1) ψ₀ Ω) (hψ : ContDiffOn ℝ (m + 1) ψ Ω)
    (h0 : ∀ p ∈ Ω, ψ₀ p ≠ 0) :
    ContDiffOn ℝ m (darbouxTransformTD ψ₀ ψ) Ω :=
  ((hψ.partialFst hΩ).sub
    ((contDiffOn_darbouxLogDeriv hΩ hψ₀ h0).mul (hψ.of_le le_self_add))).congr fun _ _ ↦ by
      rw [darbouxTransformTD_def]

/-- Regularity preservation for `darbouxPotentialTD` (`V ∈ C^m`, `ψ₀ ∈ C^(m+2)` → `C^m`). -/
theorem contDiffOn_darbouxPotentialTD {𝕜 : Type*} [RCLike 𝕜] {m : WithTop ℕ∞}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {V ψ₀ : ℝ × ℝ → 𝕜}
    (hV : ContDiffOn ℝ m V Ω) (hψ₀ : ContDiffOn ℝ (m + 2) ψ₀ Ω)
    (h0 : ∀ p ∈ Ω, ψ₀ p ≠ 0) :
    ContDiffOn ℝ m (darbouxPotentialTD V ψ₀) Ω := by
  have hψ₀' : ContDiffOn ℝ ((m + 1) + 1) ψ₀ Ω := by
    rwa [show (m + 1 : WithTop ℕ∞) + 1 = m + 2 from by rw [add_assoc, one_add_one_eq_two]]
  have hL : ContDiffOn ℝ (m + 1) (darbouxLogDeriv ψ₀) Ω := contDiffOn_darbouxLogDeriv hΩ hψ₀' h0
  exact (hV.sub (contDiffOn_const.mul (hL.partialFst hΩ))).congr fun _ _ ↦ by
    rw [darbouxPotentialTD_def]

private lemma schrodinger_alpha_partialFst_partialSnd {𝕜 : Type*} [RCLike 𝕜]
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {α : 𝕜} {V φ : ℝ × ℝ → 𝕜}
    (hφ : ContDiffOn ℝ 3 φ Ω) (hVx : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ V (x, p.2)) p.1)
    (hsol : IsTimeDepSchrodingerSolOn Ω α V φ) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    α * partialFst (partialSnd φ) p =
      -partialFst (partialFst (partialFst φ)) p + partialFst V p * φ p +
        V p * partialFst φ p := by
  have hφxx : ContDiffOn ℝ 1 (partialFst (partialFst φ)) Ω :=
    ((hφ.of_le (by norm_num)).partialFst hΩ).partialFst hΩ
  have hφxx_d := hφxx.differentiableAt_fst hΩ le_rfl hp
  have hφx_d := hφ.differentiableAt_fst hΩ (by norm_num) hp
  have heq : EqOn (fun q ↦ α * partialSnd φ q)
      (fun q ↦ -partialFst (partialFst φ) q + V q * φ q) Ω := fun q hq ↦ by
    simpa [timeDepSchrodingerOp_def] using hsol.2.2.2 q hq
  rw [← partialFst_const_mul_field α (partialSnd φ) p, partialFst_congrOn hΩ hp heq,
    partialFst_add hφxx_d.neg ((hVx p hp).mul hφx_d), partialFst_neg,
    partialFst_mul_field (hVx p hp) hφx_d]
  ring

/-- **Time-dependent Darboux theorem** (`\label{gen}`, `\label{Darboux}`): over any `[RCLike 𝕜]`
and constant `α : 𝕜`, if `ψ₀` and `ψ` are `C³` solutions on an open set `Ω` with `V` horizontally
differentiable and `ψ₀` nonvanishing, then `darbouxTransformTD ψ₀ ψ` solves the partner equation
with potential `darbouxPotentialTD V ψ₀` on `Ω`. -/
theorem IsTimeDepSchrodingerSolOn.darboux {𝕜 : Type*} [RCLike 𝕜] {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) {α : 𝕜} {V ψ₀ ψ : ℝ × ℝ → 𝕜}
    (hψ₀ : ContDiffOn ℝ 3 ψ₀ Ω) (hψ : ContDiffOn ℝ 3 ψ Ω)
    (hVx : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ V (x, p.2)) p.1)
    (h0 : ∀ p ∈ Ω, ψ₀ p ≠ 0)
    (hsol₀ : IsTimeDepSchrodingerSolOn Ω α V ψ₀)
    (hsol : IsTimeDepSchrodingerSolOn Ω α V ψ) :
    IsTimeDepSchrodingerSolOn Ω α (darbouxPotentialTD V ψ₀) (darbouxTransformTD ψ₀ ψ) := by
  have h23 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  let L : ℝ × ℝ → 𝕜 := darbouxLogDeriv ψ₀
  have hψ0_3' : ContDiffOn ℝ (2 + 1) ψ₀ Ω := by convert hψ₀ using 2; norm_num
  have hψ_3' : ContDiffOn ℝ (2 + 1) ψ Ω := by convert hψ using 2; norm_num
  have hL_cd : ContDiffOn ℝ 2 L Ω := contDiffOn_darbouxLogDeriv hΩ hψ0_3' h0
  have hLx_cd : ContDiffOn ℝ 1 (partialFst L) Ω := hL_cd.partialFst hΩ
  have hψt_cd : ContDiffOn ℝ 2 (darbouxTransformTD ψ₀ ψ) Ω :=
    contDiffOn_darbouxTransformTD hΩ hψ0_3' hψ_3' h0
  have hψ0_2 := hψ₀.of_le h23; have hψ_2 := hψ.of_le h23
  have hψ0x_cd : ContDiffOn ℝ 2 (partialFst ψ₀) Ω := hψ0_3'.partialFst hΩ
  have hψ0xx_cd : ContDiffOn ℝ 1 (partialFst (partialFst ψ₀)) Ω := hψ0x_cd.partialFst hΩ
  have hψx_cd : ContDiffOn ℝ 2 (partialFst ψ) Ω := hψ_3'.partialFst hΩ
  have hψxx_cd : ContDiffOn ℝ 1 (partialFst (partialFst ψ)) Ω := hψx_cd.partialFst hΩ
  refine ⟨fun p hp ↦ hψt_cd.differentiableAt_snd hΩ h12 hp,
    fun p hp ↦ hψt_cd.differentiableAt_fst hΩ h12 hp,
    fun p hp ↦ (hψt_cd.partialFst hΩ).differentiableAt_fst hΩ le_rfl hp, fun p hp ↦ ?_⟩
  have hfn_t : darbouxTransformTD ψ₀ ψ = fun q ↦ partialFst ψ q - L q * ψ q :=
    funext fun q ↦ darbouxTransformTD_def ψ₀ ψ q
  have hfn_L : L = fun q ↦ partialFst ψ₀ q / ψ₀ q := funext fun q ↦ darbouxLogDeriv_def ψ₀ q
  have hSnd_tilde : partialSnd (darbouxTransformTD ψ₀ ψ) p =
      partialFst (partialSnd ψ) p - (partialSnd L p * ψ p + L p * partialSnd ψ p) := by
    rw [hfn_t, partialSnd_sub (hψx_cd.differentiableAt_snd hΩ h12 hp)
        ((hL_cd.differentiableAt_snd hΩ h12 hp).mul (hψ_2.differentiableAt_snd hΩ h12 hp)),
      partialSnd_mul_field (hL_cd.differentiableAt_snd hΩ h12 hp)
        (hψ_2.differentiableAt_snd hΩ h12 hp),
      partialFst_partialSnd_eq_partialSnd_partialFst hΩ hψ_2 hp]
  have hSnd_L : partialSnd L p =
      (partialFst (partialSnd ψ₀) p * ψ₀ p - partialFst ψ₀ p * partialSnd ψ₀ p) / ψ₀ p ^ 2 := by
    rw [hfn_L, partialSnd_div_field (hψ0x_cd.differentiableAt_snd hΩ h12 hp)
        (hψ0_2.differentiableAt_snd hΩ h12 hp) (h0 p hp),
      partialFst_partialSnd_eq_partialSnd_partialFst hΩ hψ0_2 hp]
  have hFst_tilde_eq : EqOn (partialFst (darbouxTransformTD ψ₀ ψ))
      (fun q ↦ partialFst (partialFst ψ) q - (partialFst L q * ψ q + L q * partialFst ψ q)) Ω :=
    fun q hq ↦ by
      rw [hfn_t, partialFst_sub (hψx_cd.differentiableAt_fst hΩ h12 hq)
          ((hL_cd.differentiableAt_fst hΩ h12 hq).mul (hψ_2.differentiableAt_fst hΩ h12 hq)),
        partialFst_mul_field (hL_cd.differentiableAt_fst hΩ h12 hq)
          (hψ_2.differentiableAt_fst hΩ h12 hq)]
  have hFst2_tilde : partialFst (partialFst (darbouxTransformTD ψ₀ ψ)) p =
      partialFst (partialFst (partialFst ψ)) p -
        (partialFst (partialFst L) p * ψ p + 2 * partialFst L p * partialFst ψ p +
          L p * partialFst (partialFst ψ) p) := by
    have hLx_d := hLx_cd.differentiableAt_fst hΩ le_rfl hp
    have hL_d := hL_cd.differentiableAt_fst hΩ h12 hp
    have hψ_d := hψ_2.differentiableAt_fst hΩ h12 hp
    have hψx_d := hψx_cd.differentiableAt_fst hΩ h12 hp
    rw [partialFst_congrOn hΩ hp hFst_tilde_eq,
      partialFst_sub (hψxx_cd.differentiableAt_fst hΩ le_rfl hp)
        ((hLx_d.mul hψ_d).add (hL_d.mul hψx_d)),
      partialFst_add (hLx_d.mul hψ_d) (hL_d.mul hψx_d),
      partialFst_mul_field hLx_d hψ_d, partialFst_mul_field hL_d hψx_d]; ring
  have hLx_eq : EqOn (partialFst L)
      (fun q ↦ partialFst (partialFst ψ₀) q / ψ₀ q - L q * L q) Ω := fun q hq ↦ by
    rw [hfn_L, partialFst_div_field (hψ0x_cd.differentiableAt_fst hΩ h12 hq)
        (hψ0_2.differentiableAt_fst hΩ h12 hq) (h0 q hq)]
    have hnq := h0 q hq; dsimp only [L, darbouxLogDeriv_def]; field_simp
  have hLxx : partialFst (partialFst L) p =
      (partialFst (partialFst (partialFst ψ₀)) p * ψ₀ p -
          partialFst (partialFst ψ₀) p * partialFst ψ₀ p) / ψ₀ p ^ 2 -
        2 * L p * partialFst L p := by
    have h0xx_d := hψ0xx_cd.differentiableAt_fst hΩ le_rfl hp
    have h0_d := hψ0_2.differentiableAt_fst hΩ h12 hp
    have hL_d := hL_cd.differentiableAt_fst hΩ h12 hp
    rw [partialFst_congrOn hΩ hp hLx_eq, partialFst_sub (h0xx_d.div h0_d (h0 p hp)) (hL_d.mul hL_d),
      partialFst_div_field h0xx_d h0_d (h0 p hp), partialFst_mul_field hL_d hL_d]; ring
  have hαψ := schrodinger_alpha_partialFst_partialSnd hΩ hψ hVx hsol hp
  have hαψ₀ := schrodinger_alpha_partialFst_partialSnd hΩ hψ₀ hVx hsol₀ hp
  have hsol_p := hsol.2.2.2 p hp; have hsol₀_p := hsol₀.2.2.2 p hp
  rw [timeDepSchrodingerOp_def] at hsol_p hsol₀_p
  have hL_val : partialFst ψ₀ p = L p * ψ₀ p := by
    dsimp only [L]; rw [darbouxLogDeriv_def, div_mul_cancel₀ _ (h0 p hp)]
  have hnz : ψ₀ p ≠ 0 := h0 p hp
  rw [hSnd_tilde, hSnd_L, timeDepSchrodingerOp_def, darbouxPotentialTD_def, darbouxTransformTD_def,
    hFst2_tilde, hLxx, hLx_eq hp]
  have hLHS : α * (partialFst (partialSnd ψ) p -
      ((partialFst (partialSnd ψ₀) p * ψ₀ p - partialFst ψ₀ p * partialSnd ψ₀ p) / ψ₀ p ^ 2 * ψ p +
        L p * partialSnd ψ p)) =
      (α * partialFst (partialSnd ψ) p) -
        ((α * partialFst (partialSnd ψ₀) p * ψ₀ p - partialFst ψ₀ p * (α * partialSnd ψ₀ p)) /
          ψ₀ p ^ 2 * ψ p + L p * (α * partialSnd ψ p)) := by field_simp
  rw [hLHS, hαψ, hαψ₀, hsol_p, hsol₀_p, hL_val]; field_simp; ring

/-- Real `α = -1` specialization of `IsTimeDepSchrodingerSolOn.darboux` in terms of
`Real.log |ψ₀ ·|` (`\label{Darboux}`). -/
theorem isTimeDepSchrodingerSolOn_darboux_log_abs {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {V ψ₀ ψ : ℝ × ℝ → ℝ}
    (hψ₀ : ContDiffOn ℝ 3 ψ₀ Ω) (hψ : ContDiffOn ℝ 3 ψ Ω)
    (hV : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ V (x, p.2)) p.1)
    (h0 : ∀ p ∈ Ω, ψ₀ p ≠ 0)
    (hsol₀ : IsTimeDepSchrodingerSolOn Ω (-1 : ℝ) V ψ₀)
    (hsol : IsTimeDepSchrodingerSolOn Ω (-1 : ℝ) V ψ) :
    IsTimeDepSchrodingerSolOn Ω (-1 : ℝ)
      (fun p ↦ V p - 2 * partialFst (partialFst (fun q ↦ Real.log |ψ₀ q|)) p)
      (fun p ↦ partialFst ψ p - partialFst (fun q ↦ Real.log |ψ₀ q|) p * ψ p) := by
  have hL_eq : EqOn (darbouxLogDeriv ψ₀) (partialFst (fun q ↦ Real.log |ψ₀ q|)) Ω := fun q hq ↦
    darbouxLogDeriv_eq_partialFst_log_abs (hψ₀.differentiableAt_fst hΩ (by norm_num) hq) (h0 q hq)
  exact (hsol₀.darboux hΩ hψ₀ hψ hV h0 hsol).congrOn hΩ
    (fun q hq ↦ by rw [darbouxPotentialTD_def, partialFst_congrOn hΩ hq hL_eq])
    (fun q hq ↦ by rw [darbouxTransformTD_def, hL_eq hq])

end TimeDepDarboux

/-! ### 5. Generalized Riccati Equations and Partner Fokker–Planck Solutions -/

section GeneralizedRiccati

/-- First generalized Riccati equation `\label{R1}`:
`(∂_x W₀)^2 - ∂_x^2 W₀ - ∂_t W₀ = (∂_x Wₜ)^2 - ∂_x^2 Wₜ + ∂_t Wₜ` on `Ω`. -/
def IsGenRiccatiOneOn (Ω : Set (ℝ × ℝ)) (W₀ Wₜ : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ Ω,
    partialFst W₀ p ^ 2 - partialFst (partialFst W₀) p - partialSnd W₀ p =
      partialFst Wₜ p ^ 2 - partialFst (partialFst Wₜ) p + partialSnd Wₜ p

/-- Definitional unfolding of `IsGenRiccatiOneOn`. -/
theorem isGenRiccatiOneOn_def (Ω : Set (ℝ × ℝ)) (W₀ Wₜ : ℝ × ℝ → ℝ) :
    IsGenRiccatiOneOn Ω W₀ Wₜ =
      ∀ p ∈ Ω,
        partialFst W₀ p ^ 2 - partialFst (partialFst W₀) p - partialSnd W₀ p =
          partialFst Wₜ p ^ 2 - partialFst (partialFst Wₜ) p + partialSnd Wₜ p := by rfl

/-- Characterization of `IsGenRiccatiOneOn`. -/
@[simp, grind =]
theorem isGenRiccatiOneOn_iff (Ω : Set (ℝ × ℝ)) (W₀ Wₜ : ℝ × ℝ → ℝ) :
    IsGenRiccatiOneOn Ω W₀ Wₜ ↔
      ∀ p ∈ Ω,
        partialFst W₀ p ^ 2 - partialFst (partialFst W₀) p - partialSnd W₀ p =
          partialFst Wₜ p ^ 2 - partialFst (partialFst Wₜ) p + partialSnd Wₜ p := by exact Iff.rfl

/-- Domain monotonicity of `IsGenRiccatiOneOn`. -/
theorem IsGenRiccatiOneOn.mono {Ω Ω' : Set (ℝ × ℝ)} {W₀ Wₜ : ℝ × ℝ → ℝ}
    (h : IsGenRiccatiOneOn Ω W₀ Wₜ) (hsub : Ω' ⊆ Ω) : IsGenRiccatiOneOn Ω' W₀ Wₜ :=
  fun p hp ↦ h p (hsub hp)

/-- Second generalized Riccati equation `\label{R2}`:
`(∂_x Wₜ)^2 + ∂_x^2 Wₜ + ∂_t Wₜ = (∂_x W₁)^2 - ∂_x^2 W₁ - ∂_t W₁` on `Ω`. -/
def IsGenRiccatiTwoOn (Ω : Set (ℝ × ℝ)) (Wₜ W₁ : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ Ω,
    partialFst Wₜ p ^ 2 + partialFst (partialFst Wₜ) p + partialSnd Wₜ p =
      partialFst W₁ p ^ 2 - partialFst (partialFst W₁) p - partialSnd W₁ p

/-- Definitional unfolding of `IsGenRiccatiTwoOn`. -/
theorem isGenRiccatiTwoOn_def (Ω : Set (ℝ × ℝ)) (Wₜ W₁ : ℝ × ℝ → ℝ) :
    IsGenRiccatiTwoOn Ω Wₜ W₁ =
      ∀ p ∈ Ω,
        partialFst Wₜ p ^ 2 + partialFst (partialFst Wₜ) p + partialSnd Wₜ p =
          partialFst W₁ p ^ 2 - partialFst (partialFst W₁) p - partialSnd W₁ p := by rfl

/-- Characterization of `IsGenRiccatiTwoOn`. -/
@[simp, grind =]
theorem isGenRiccatiTwoOn_iff (Ω : Set (ℝ × ℝ)) (Wₜ W₁ : ℝ × ℝ → ℝ) :
    IsGenRiccatiTwoOn Ω Wₜ W₁ ↔
      ∀ p ∈ Ω,
        partialFst Wₜ p ^ 2 + partialFst (partialFst Wₜ) p + partialSnd Wₜ p =
          partialFst W₁ p ^ 2 - partialFst (partialFst W₁) p - partialSnd W₁ p := by
  exact Iff.rfl

/-- Domain monotonicity of `IsGenRiccatiTwoOn`. -/
theorem IsGenRiccatiTwoOn.mono {Ω Ω' : Set (ℝ × ℝ)} {Wₜ W₁ : ℝ × ℝ → ℝ}
    (h : IsGenRiccatiTwoOn Ω Wₜ W₁) (hsub : Ω' ⊆ Ω) : IsGenRiccatiTwoOn Ω' Wₜ W₁ :=
  fun p hp ↦ h p (hsub hp)

/-- Darboux partner Fokker–Planck solution (`\label{P1-1}`):
`P_1 = exp (-W_1) * (∂_x (exp W_0 * P_0) + (∂_x W_t) * exp W_0 * P_0)`. -/
noncomputable def darbouxPartnerFPE (W₀ Wₜ W₁ P₀ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-W₁ p) *
    (partialFst (fun q ↦ Real.exp (W₀ q) * P₀ q) p +
      partialFst Wₜ p * (Real.exp (W₀ p) * P₀ p))

/-- Definitional unfolding of `darbouxPartnerFPE`. -/
theorem darbouxPartnerFPE_def (W₀ Wₜ W₁ P₀ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    darbouxPartnerFPE W₀ Wₜ W₁ P₀ p =
      Real.exp (-W₁ p) *
        (partialFst (fun q ↦ Real.exp (W₀ q) * P₀ q) p +
          partialFst Wₜ p * (Real.exp (W₀ p) * P₀ p)) := by rfl

/-- Pointwise evaluation formula for `darbouxPartnerFPE`. -/
@[simp, grind =]
theorem darbouxPartnerFPE_apply (W₀ Wₜ W₁ P₀ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    darbouxPartnerFPE W₀ Wₜ W₁ P₀ p =
      Real.exp (-W₁ p) *
        (partialFst (fun q ↦ Real.exp (W₀ q) * P₀ q) p +
          partialFst Wₜ p * (Real.exp (W₀ p) * P₀ p)) := by rfl

/-- `exp (-Wₜ)` solves `\label{S-like-1}` with potential `prepotentialPotential W₀` on open
`Ω` iff `(W₀, Wₜ)` satisfies `\label{R1}` on `Ω`. -/
theorem isTimeDepSchrodingerSolOn_exp_neg_iff_isGenRiccatiOneOn {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) {W₀ Wₜ : ℝ × ℝ → ℝ}
    (hWt_t : ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ Wₜ (p.1, t)) p.2)
    (hWt_x : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ Wₜ (x, p.2)) p.1)
    (hWt_xx : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ partialFst Wₜ (x, p.2)) p.1) :
    IsTimeDepSchrodingerSolOn Ω (-1 : ℝ) (prepotentialPotential W₀)
        (fun q ↦ Real.exp (-Wₜ q)) ↔
      IsGenRiccatiOneOn Ω W₀ Wₜ := by
  have hxx (p : ℝ × ℝ) (hp : p ∈ Ω) := partialFst_partialFst_exp_neg hΩ hWt_x hWt_xx hp
  have hSnd_eq : ∀ p ∈ Ω, partialSnd (fun q ↦ Real.exp (-Wₜ q)) p =
      Real.exp (-Wₜ p) * (-partialSnd Wₜ p) := fun p hp ↦ (hWt_t p hp).hasDerivAt.neg.exp.deriv
  rw [isTimeDepSchrodingerSolOn_iff, isGenRiccatiOneOn_iff]
  refine ⟨fun ⟨_, _, _, heq⟩ p hp ↦ ?_, fun hR1 ↦
    ⟨fun p hp ↦ (hWt_t p hp).neg.exp, fun p hp ↦ (hWt_x p hp).neg.exp,
      fun p hp ↦ (hxx p hp).1, fun p hp ↦ by
        rw [hSnd_eq p hp, timeDepSchrodingerOp_def, (hxx p hp).2, prepotentialPotential_def,
          hR1 p hp]; ring⟩⟩
  have h1 := heq p hp
  rw [hSnd_eq p hp, timeDepSchrodingerOp_def, (hxx p hp).2, prepotentialPotential_def] at h1
  have hcancel : Real.exp (-Wₜ p) * partialSnd Wₜ p =
      Real.exp (-Wₜ p) * (-(partialFst Wₜ p ^ 2 - partialFst (partialFst Wₜ) p) +
        (partialFst W₀ p ^ 2 - partialFst (partialFst W₀) p - partialSnd W₀ p)) := by linarith
  linarith [mul_left_cancel₀ (Real.exp_ne_zero (-Wₜ p)) hcancel]

/-- The canonical choice `W₁ = -Wₜ` solves `\label{R2}` unconditionally on any set `Ω`. -/
theorem isGenRiccatiTwoOn_neg (Ω : Set (ℝ × ℝ)) (Wₜ : ℝ × ℝ → ℝ) :
    IsGenRiccatiTwoOn Ω Wₜ (-Wₜ) := by
  intro p _
  have h2 : partialFst (partialFst (-Wₜ)) p = -partialFst (partialFst Wₜ) p := by
    rw [show partialFst (-Wₜ) = fun q ↦ -partialFst Wₜ q from funext fun q ↦ partialFst_neg Wₜ q]
    exact partialFst_neg (partialFst Wₜ) p
  rw [show partialFst (-Wₜ) p = -partialFst Wₜ p from partialFst_neg Wₜ p, h2,
    show partialSnd (-Wₜ) p = -partialSnd Wₜ p from partialSnd_neg Wₜ p]; ring

/-- Under `\label{R1}` and `\label{R2}`, the Darboux partner potential built from `exp (-Wₜ)`
reduces to `prepotentialPotential W₁` on an open set `Ω`. -/
theorem darbouxPotentialTD_exp_neg_eq_prepotentialPotential {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {W₀ Wₜ W₁ : ℝ × ℝ → ℝ} (hWt_x : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ Wₜ (x, p.2)) p.1)
    (hR1 : IsGenRiccatiOneOn Ω W₀ Wₜ) (hR2 : IsGenRiccatiTwoOn Ω Wₜ W₁)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    darbouxPotentialTD (prepotentialPotential W₀) (fun q ↦ Real.exp (-Wₜ q)) p =
      prepotentialPotential W₁ p := by
  have hL : EqOn (darbouxLogDeriv (fun q ↦ Real.exp (-Wₜ q))) (fun q ↦ -partialFst Wₜ q) Ω :=
    fun q hq ↦ darbouxLogDeriv_exp_neg (hWt_x q hq)
  rw [darbouxPotentialTD_def, partialFst_congrOn hΩ hp hL, partialFst_neg,
    prepotentialPotential_def, prepotentialPotential_def]
  linarith [hR1 p hp, hR2 p hp]

/-- Alternate form of `darbouxPartnerFPE` (`\label{P1-1}`) when `W₁ = -Wₜ`:
`exp (-W₁) * (∂_x - ∂_x W₁)(exp W₀ * P₀)`. -/
theorem darbouxPartnerFPE_eq_sub {W₀ Wₜ W₁ P₀ : ℝ × ℝ → ℝ} (hW : W₁ = -Wₜ) (p : ℝ × ℝ) :
    darbouxPartnerFPE W₀ Wₜ W₁ P₀ p =
      Real.exp (-W₁ p) *
        (partialFst (fun q ↦ Real.exp (W₀ q) * P₀ q) p -
          partialFst W₁ p * (Real.exp (W₀ p) * P₀ p)) := by
  subst hW
  rw [darbouxPartnerFPE_def, show (-Wₜ) = fun q ↦ -Wₜ q from rfl, partialFst_neg]; ring

/-- Regularity preservation for `darbouxPartnerFPE` (`C^(m + 1)` → `C^m`). -/
theorem contDiffOn_darbouxPartnerFPE {m : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {W₀ Wₜ W₁ P₀ : ℝ × ℝ → ℝ}
    (hW₀ : ContDiffOn ℝ (m + 1) W₀ Ω) (hWₜ : ContDiffOn ℝ (m + 1) Wₜ Ω)
    (hW₁ : ContDiffOn ℝ m W₁ Ω) (hP₀ : ContDiffOn ℝ (m + 1) P₀ Ω) :
    ContDiffOn ℝ m (darbouxPartnerFPE W₀ Wₜ W₁ P₀) Ω := by
  have hmul : ContDiffOn ℝ (m + 1) (fun q ↦ Real.exp (W₀ q) * P₀ q) Ω := hW₀.exp.mul hP₀
  have hinner := (hmul.partialFst hΩ).add ((hWₜ.partialFst hΩ).mul (hmul.of_le le_self_add))
  exact (hW₁.neg.exp.mul hinner).congr fun q _ ↦ by rw [darbouxPartnerFPE_def]

/-- **Darboux partner Fokker–Planck theorem** (`\label{P1-1}`): if `P₀` solves `\label{tFPE}` with
drift `-2 ∂_x W₀` and diffusion `1` on open `Ω`, `(W₀, Wₜ)` solves `\label{R1}`, and `(Wₜ, W₁)`
solves `\label{R2}`, then `darbouxPartnerFPE W₀ Wₜ W₁ P₀` solves `\label{tFPE}` with drift
`-2 ∂_x W₁` and diffusion `1` on `Ω`. -/
theorem isFokkerPlanckSolOn_darbouxPartnerFPE {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {W₀ Wₜ W₁ P₀ : ℝ × ℝ → ℝ}
    (hW₀ : ContDiffOn ℝ 3 W₀ Ω) (hWₜ : ContDiffOn ℝ 3 Wₜ Ω) (hP₀ : ContDiffOn ℝ 3 P₀ Ω)
    (hW1_t : ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ W₁ (p.1, t)) p.2)
    (hW1_x : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ W₁ (x, p.2)) p.1)
    (hW1_xx : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ partialFst W₁ (x, p.2)) p.1)
    (hP₀_sol : IsFokkerPlanckSolOn Ω (prepotentialDrift W₀) 1 P₀)
    (hR1 : IsGenRiccatiOneOn Ω W₀ Wₜ) (hR2 : IsGenRiccatiTwoOn Ω Wₜ W₁) :
    IsFokkerPlanckSolOn Ω (prepotentialDrift W₁) 1 (darbouxPartnerFPE W₀ Wₜ W₁ P₀) := by
  have h13 : (1 : WithTop ℕ∞) ≤ 3 := by norm_num
  have hW₀_cd : ContDiffOn ℝ (2 + 1) W₀ Ω := by convert hW₀ using 2; norm_num
  have hWₜ_cd : ContDiffOn ℝ (2 + 1) Wₜ Ω := by convert hWₜ using 2; norm_num
  have hWₜ_x : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ Wₜ (x, p.2)) p.1 := fun p hp ↦
    hWₜ.differentiableAt_fst hΩ h13 hp
  have hψ_sol := (isFokkerPlanckSolOn_prepotentialDrift_iff_mul_exp hΩ
    (fun p hp ↦ hW₀.differentiableAt_snd hΩ h13 hp)
    (fun p hp ↦ hW₀.differentiableAt_fst hΩ h13 hp)
    (fun p hp ↦ (hW₀_cd.partialFst hΩ).differentiableAt_fst hΩ (by norm_num) hp)).mp hP₀_sol
  have hψ₀_sol := (isTimeDepSchrodingerSolOn_exp_neg_iff_isGenRiccatiOneOn hΩ
    (fun p hp ↦ hWₜ.differentiableAt_snd hΩ h13 hp) hWₜ_x
    (fun p hp ↦ (hWₜ_cd.partialFst hΩ).differentiableAt_fst hΩ (by norm_num) hp)).mpr hR1
  have hVx : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ prepotentialPotential W₀ (x, p.2)) p.1 := by
    intro p hp
    have hW₀x_cd := hW₀_cd.partialFst hΩ
    have hcd_V : ContDiffOn ℝ 1 (prepotentialPotential W₀) Ω :=
      ((((hW₀x_cd.of_le (by norm_num)).pow 2).sub (hW₀x_cd.partialFst hΩ)).sub
        ((hW₀_cd.partialSnd hΩ).of_le (by norm_num))).congr fun _ _ ↦ by
          rw [prepotentialPotential_def]
    exact hcd_V.differentiableAt_fst hΩ le_rfl hp
  let ψ₁ : ℝ × ℝ → ℝ := fun q ↦
    partialFst (fun r ↦ Real.exp (W₀ r) * P₀ r) q + partialFst Wₜ q * (Real.exp (W₀ q) * P₀ q)
  have hS1 : IsTimeDepSchrodingerSolOn Ω (-1 : ℝ) (prepotentialPotential W₁) ψ₁ :=
    (hψ₀_sol.darboux hΩ hWₜ.neg.exp (hW₀.exp.mul hP₀) hVx
      (fun _ _ ↦ Real.exp_ne_zero _) hψ_sol).congrOn hΩ
      (fun p hp ↦ darbouxPotentialTD_exp_neg_eq_prepotentialPotential hΩ hWₜ_x hR1 hR2 hp)
      (fun p hp ↦ by
        rw [darbouxTransformTD_def, darbouxLogDeriv_exp_neg (hWₜ_x p hp)]; dsimp only [ψ₁]; ring)
  have hFPE := (isFokkerPlanckSolOn_prepotentialDrift_iff hΩ hW1_t hW1_x hW1_xx).mpr hS1
  rwa [show (fun q ↦ Real.exp (-W₁ q) * ψ₁ q) = darbouxPartnerFPE W₀ Wₜ W₁ P₀ from
    funext fun _ ↦ rfl] at hFPE

/-- Specialization of `isFokkerPlanckSolOn_darbouxPartnerFPE` to `W₁ = -Wₜ`. -/
theorem isFokkerPlanckSolOn_darbouxPartnerFPE_neg {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {W₀ Wₜ P₀ : ℝ × ℝ → ℝ}
    (hW₀ : ContDiffOn ℝ 3 W₀ Ω) (hWₜ : ContDiffOn ℝ 3 Wₜ Ω) (hP₀ : ContDiffOn ℝ 3 P₀ Ω)
    (hP₀_sol : IsFokkerPlanckSolOn Ω (prepotentialDrift W₀) 1 P₀)
    (hR1 : IsGenRiccatiOneOn Ω W₀ Wₜ) :
    IsFokkerPlanckSolOn Ω (prepotentialDrift (-Wₜ)) 1 (darbouxPartnerFPE W₀ Wₜ (-Wₜ) P₀) := by
  have h13 : (1 : WithTop ℕ∞) ≤ 3 := by norm_num
  have hWneg : ContDiffOn ℝ 3 (-Wₜ) Ω := hWₜ.neg
  have hWneg_cd : ContDiffOn ℝ (2 + 1) (-Wₜ) Ω := by convert hWneg using 2; norm_num
  exact isFokkerPlanckSolOn_darbouxPartnerFPE hΩ hW₀ hWₜ hP₀
    (fun p hp ↦ hWneg.differentiableAt_snd hΩ h13 hp)
    (fun p hp ↦ hWneg.differentiableAt_fst hΩ h13 hp)
    (fun p hp ↦ (hWneg_cd.partialFst hΩ).differentiableAt_fst hΩ (by norm_num) hp)
    hP₀_sol hR1 (isGenRiccatiTwoOn_neg Ω Wₜ)

end GeneralizedRiccati

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Real linear-exponential heat-equation partner witness (`W₀ = 0`, `Wₜ (x, t) = -a^2 * t - a * x`,
`P₀ (x, t) = exp (x + t)`) on `Set.univ`, with nonzero partner drift for `a ≠ 0` and nonvanishing
`darbouxPartnerFPE` for `a ≠ 1`. -/
theorem heat_linearExp_partner_witness (a : ℝ) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    let W₀ : ℝ × ℝ → ℝ := fun _ ↦ 0
    let Wₜ : ℝ × ℝ → ℝ := fun p ↦ -a ^ 2 * p.2 - a * p.1
    let P₀ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (p.1 + p.2)
    IsFokkerPlanckSolOn Set.univ (prepotentialDrift W₀) 1 P₀ ∧
      IsGenRiccatiOneOn Set.univ W₀ Wₜ ∧ IsGenRiccatiTwoOn Set.univ Wₜ (-Wₜ) ∧
      IsFokkerPlanckSolOn Set.univ (prepotentialDrift (-Wₜ)) 1
        (darbouxPartnerFPE W₀ Wₜ (-Wₜ) P₀) ∧
      (∀ p, prepotentialDrift (-Wₜ) p ≠ 0) ∧
      (∀ p, darbouxPartnerFPE W₀ Wₜ (-Wₜ) P₀ p ≠ 0) := by
  intro W₀ Wₜ P₀
  have hW₀_cd : ContDiffOn ℝ 3 W₀ Set.univ := contDiffOn_const
  have hWₜ_cd : ContDiffOn ℝ 3 Wₜ Set.univ :=
    (contDiffOn_const.mul contDiffOn_snd).sub (contDiffOn_const.mul contDiffOn_fst)
  have hP₀_cd : ContDiffOn ℝ 3 P₀ Set.univ := (contDiffOn_fst.add contDiffOn_snd).exp
  have hP₀_fst : ∀ q : ℝ × ℝ, partialFst P₀ q = P₀ q := fun q ↦ by simp [partialFst_def, P₀]
  have hP₀_snd : ∀ q : ℝ × ℝ, partialSnd P₀ q = P₀ q := fun q ↦ by
    simp [partialSnd_def, P₀, add_comm]
  have hWₜ_fst : ∀ q : ℝ × ℝ, partialFst Wₜ q = -a := fun q ↦ by simp [partialFst_def, Wₜ]
  have hWₜ_snd : ∀ q : ℝ × ℝ, partialSnd Wₜ q = -a ^ 2 := fun q ↦ by simp [partialSnd_def, Wₜ]
  have h13 : (1 : WithTop ℕ∞) ≤ 3 := by norm_num
  have hP₀_sol : IsFokkerPlanckSolOn Set.univ (prepotentialDrift W₀) 1 P₀ :=
    ⟨fun p hp ↦ hP₀_cd.differentiableAt_snd isOpen_univ h13 hp,
      fun _ _ ↦ by simp [W₀, partialFst_const],
      fun p hp ↦ hP₀_cd.differentiableAt_fst isOpen_univ h13 hp,
      fun p hp ↦ by simpa [funext fun x ↦ hP₀_fst (x, p.2)] using
        hP₀_cd.differentiableAt_fst isOpen_univ h13 hp,
      fun p _ ↦ by
        rw [show prepotentialDrift W₀ = 0 from funext fun _ ↦ by simp [W₀, partialFst_const],
          fokkerPlanckOp_def, hP₀_snd, show partialFst P₀ = P₀ from funext hP₀_fst, hP₀_fst]; simp⟩
  have hR1 : IsGenRiccatiOneOn Set.univ W₀ Wₜ := fun p _ ↦ by
    have h0xx : partialFst (partialFst W₀) p = 0 := by
      rw [show partialFst W₀ = 0 from funext fun _ ↦ partialFst_const 0 _, partialFst_zero_fn]; rfl
    have hWₜ_xx : partialFst (partialFst Wₜ) p = 0 := by
      rw [show partialFst Wₜ = fun _ ↦ -a from funext hWₜ_fst, partialFst_const]
    rw [partialFst_const 0 p, h0xx, partialSnd_const 0 p, hWₜ_fst, hWₜ_xx, hWₜ_snd]; ring
  have hP₁_sol := isFokkerPlanckSolOn_darbouxPartnerFPE_neg isOpen_univ hW₀_cd hWₜ_cd hP₀_cd
    hP₀_sol hR1
  refine ⟨hP₀_sol, hR1, isGenRiccatiTwoOn_neg Set.univ Wₜ, hP₁_sol, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [prepotentialDrift_def, show (-Wₜ) = fun q ↦ -Wₜ q from rfl, partialFst_neg, hWₜ_fst]
    simp [ha0]
  · rw [darbouxPartnerFPE_def, hWₜ_fst,
      show (fun q ↦ Real.exp (W₀ q) * P₀ q) = P₀ from funext fun _ ↦ by simp [W₀],
      hP₀_fst, show Real.exp (W₀ p) = 1 from by simp [W₀], one_mul,
      show P₀ p + (-a) * P₀ p = (1 - a) * P₀ p by ring]
    exact mul_ne_zero (Real.exp_ne_zero _) (mul_ne_zero (sub_ne_zero.mpr ha1.symm)
      (Real.exp_ne_zero _))

/-- Unconditional concrete specialization of `heat_linearExp_partner_witness` at `a = 2`. -/
theorem heat_linearExp_partner_witness_two :
    let W₀ : ℝ × ℝ → ℝ := fun _ ↦ 0
    let Wₜ : ℝ × ℝ → ℝ := fun p ↦ -4 * p.2 - 2 * p.1
    let P₀ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (p.1 + p.2)
    IsFokkerPlanckSolOn Set.univ (prepotentialDrift W₀) 1 P₀ ∧
      IsGenRiccatiOneOn Set.univ W₀ Wₜ ∧ IsGenRiccatiTwoOn Set.univ Wₜ (-Wₜ) ∧
      IsFokkerPlanckSolOn Set.univ (prepotentialDrift (-Wₜ)) 1
        (darbouxPartnerFPE W₀ Wₜ (-Wₜ) P₀) ∧
      (∀ p, prepotentialDrift (-Wₜ) p ≠ 0) ∧
      (∀ p, darbouxPartnerFPE W₀ Wₜ (-Wₜ) P₀ p ≠ 0) := by
  simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using
    heat_linearExp_partner_witness 2 (by norm_num) (by norm_num)

/-- Non-stationary witness `W(x, t) = t * x^2 / 4` on `Set.univ` (lines 113, 142):
`∂_t W (1, 0) = 1 / 4 ≠ 0`, so `exp (-W)` and `exp (-2 * W)` fail to be solutions. -/
theorem nonstationary_exp_neg_not_sol_witness :
    let W : ℝ × ℝ → ℝ := fun p ↦ p.2 * p.1 ^ 2 / 4
    (1, 0) ∈ (Set.univ : Set (ℝ × ℝ)) ∧ partialSnd W (1, 0) = 1 / 4 ∧ partialSnd W (1, 0) ≠ 0 ∧
      ¬ IsTimeDepSchrodingerSolOn Set.univ (-1 : ℝ) (prepotentialPotential W)
        (fun q ↦ Real.exp (-W q)) ∧
      ¬ IsFokkerPlanckSolOn Set.univ (prepotentialDrift W) 1 (fun q ↦ Real.exp (-2 * W q)) := by
  intro W
  have hW : ContDiffOn ℝ (1 + 1) W Set.univ :=
    ((contDiff_snd.mul (contDiff_fst.pow 2)).div_const 4).contDiffOn
  have hSnd : partialSnd W (1, 0) = 1 / 4 := by simp [partialSnd_def, W]
  have hne : partialSnd W (1, 0) ≠ 0 := by rw [hSnd]; norm_num
  have hnot := not_stationary_exp_neg_solOn_of_partialSnd_ne_zero isOpen_univ
    (fun _ hp ↦ hW.differentiableAt_snd isOpen_univ (by norm_num) hp)
    (fun _ hp ↦ hW.differentiableAt_fst isOpen_univ (by norm_num) hp)
    (fun _ hp ↦ (hW.partialFst isOpen_univ).differentiableAt_fst isOpen_univ le_rfl hp)
    ⟨(1, 0), mem_univ _, hne⟩
  exact ⟨mem_univ _, hSnd, hne, hnot.1, hnot.2⟩

private lemma planeWave_isTimeDepSchrodingerSolOn (α k freq : ℂ)
    (hdisp : α * Complex.I * freq = k ^ 2) :
    let φ : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (Complex.I * (k * (p.1 : ℂ) + freq * (p.2 : ℂ)))
    IsTimeDepSchrodingerSolOn Set.univ α 0 φ ∧
      (∀ p, partialFst φ p = Complex.I * k * φ p) ∧ (∀ p, φ p ≠ 0) := by
  intro φ
  have hφ_cd : ContDiffOn ℝ 3 φ Set.univ :=
    (contDiff_const.mul ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)))).cexp.contDiffOn
  have hφ_fst : ∀ q : ℝ × ℝ, partialFst φ q = Complex.I * k * φ q := fun q ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (k * (x : ℂ) + freq * (q.2 : ℂ)))
        (Complex.I * k) q.1 := by
      simpa using (((Complex.ofRealCLM.hasFDerivAt.hasDerivAt.const_mul k).add_const
        (freq * (q.2 : ℂ))).const_mul Complex.I)
    rw [partialFst_def, h1.cexp.deriv]; dsimp only [φ]; ring
  have hφ_snd : ∀ q : ℝ × ℝ, partialSnd φ q = Complex.I * freq * φ q := fun q ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (k * (q.1 : ℂ) + freq * (t : ℂ)))
        (Complex.I * freq) q.2 := by
      simpa using (((Complex.ofRealCLM.hasFDerivAt.hasDerivAt.const_mul freq).const_add
        (k * (q.1 : ℂ))).const_mul Complex.I)
    rw [partialSnd_def, h1.cexp.deriv]; dsimp only [φ]; ring
  have h13 : (1 : WithTop ℕ∞) ≤ 3 := by norm_num
  refine ⟨⟨fun p hp ↦ hφ_cd.differentiableAt_snd isOpen_univ h13 hp,
    fun p hp ↦ hφ_cd.differentiableAt_fst isOpen_univ h13 hp,
    fun p hp ↦ by
      rw [show (fun x ↦ partialFst φ (x, p.2)) = fun x ↦ Complex.I * k * φ (x, p.2) from
        funext fun x ↦ hφ_fst (x, p.2)]
      exact (hφ_cd.differentiableAt_fst isOpen_univ h13 hp).const_mul (Complex.I * k),
    fun p _ ↦ by
      have hxx : partialFst (partialFst φ) p = -k ^ 2 * φ p := by
        rw [show partialFst φ = fun q ↦ Complex.I * k * φ q from funext hφ_fst,
          partialFst_const_mul_field, hφ_fst,
          show Complex.I * k * (Complex.I * k * φ p) = Complex.I ^ 2 * k ^ 2 * φ p by ring,
          Complex.I_sq]; ring
      rw [hφ_snd, timeDepSchrodingerOp_def, hxx, Pi.zero_apply, zero_mul, add_zero,
        show α * (Complex.I * freq * φ p) = (α * Complex.I * freq) * φ p by ring, hdisp]; ring⟩,
    hφ_fst, fun _ ↦ Complex.exp_ne_zero _⟩

private lemma complex_schrodinger_darboux_pair (α ω₀ ω₁ : ℂ)
    (h0 : α * Complex.I * ω₀ = 1 ^ 2) (h1 : α * Complex.I * ω₁ = 2 ^ 2) :
    let ψ₀ : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (Complex.I * ((p.1 : ℂ) + ω₀ * (p.2 : ℂ)))
    let ψ : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (Complex.I * (2 * (p.1 : ℂ) + ω₁ * (p.2 : ℂ)))
    IsTimeDepSchrodingerSolOn Set.univ α 0 ψ₀ ∧ IsTimeDepSchrodingerSolOn Set.univ α 0 ψ ∧
      IsTimeDepSchrodingerSolOn Set.univ α (darbouxPotentialTD 0 ψ₀) (darbouxTransformTD ψ₀ ψ) ∧
      (∀ p, darbouxPotentialTD 0 ψ₀ p = 0) ∧ (∀ p, darbouxTransformTD ψ₀ ψ p ≠ 0) := by
  have hw0 := planeWave_isTimeDepSchrodingerSolOn α 1 ω₀ h0
  have hw1 := planeWave_isTimeDepSchrodingerSolOn α 2 ω₁ h1
  dsimp only at hw0 hw1
  let ψ₀ : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (Complex.I * ((p.1 : ℂ) + ω₀ * (p.2 : ℂ)))
  let ψ : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (Complex.I * (2 * (p.1 : ℂ) + ω₁ * (p.2 : ℂ)))
  simp only [one_mul] at hw0
  have hcd0 : ContDiffOn ℝ 3 ψ₀ Set.univ :=
    (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)))).cexp.contDiffOn
  have hcd1 : ContDiffOn ℝ 3 ψ Set.univ :=
    (contDiff_const.mul ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)))).cexp.contDiffOn
  have hD := hw0.1.darboux isOpen_univ hcd0 hcd1
    (fun _ _ ↦ differentiableAt_const (0 : ℂ)) (fun p _ ↦ hw0.2.2 p) hw1.1
  have hL : ∀ p, darbouxLogDeriv ψ₀ p = Complex.I := fun p ↦ by
    rw [darbouxLogDeriv_def, hw0.2.1 p]; simp [ψ₀]
  refine ⟨hw0.1, hw1.1, hD, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [darbouxPotentialTD_def, show darbouxLogDeriv ψ₀ = fun _ ↦ Complex.I from funext hL]
    simp [partialFst_const]
  · rw [darbouxTransformTD_def, hw1.2.1 p, hL p,
      show Complex.I * 2 * ψ p - Complex.I * ψ p = Complex.I * ψ p by ring]
    exact mul_ne_zero Complex.I_ne_zero (hw1.2.2 p)

/-- Complex quantum Schrödinger Darboux witness (`𝕜 = ℂ`, `α = -Complex.I`, `V = 0`,
`ψ₀(x, t) = exp (I * (x + t))`, `ψ(x, t) = exp (I * (2 * x + 4 * t))`). -/
theorem complex_schrodinger_darboux_witness :
    let ψ₀ : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (Complex.I * (p.1 + p.2))
    let ψ : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (Complex.I * (2 * p.1 + 4 * p.2))
    IsTimeDepSchrodingerSolOn Set.univ (-Complex.I) 0 ψ₀ ∧
      IsTimeDepSchrodingerSolOn Set.univ (-Complex.I) 0 ψ ∧
      IsTimeDepSchrodingerSolOn Set.univ (-Complex.I)
        (darbouxPotentialTD 0 ψ₀) (darbouxTransformTD ψ₀ ψ) ∧
      (∀ p, darbouxPotentialTD 0 ψ₀ p = 0) ∧ (∀ p, darbouxTransformTD ψ₀ ψ p ≠ 0) := by
  simpa [one_mul] using complex_schrodinger_darboux_pair (-Complex.I) 1 4
    (by ring_nf; rw [Complex.I_sq]; norm_num) (by ring_nf; rw [Complex.I_sq]; norm_num)

/-- Forward-time complex quantum Schrödinger Darboux witness (`𝕜 = ℂ`, `α = Complex.I`, `V = 0`,
`ψ₀(x, t) = exp (I * (x - t))`, `ψ(x, t) = exp (I * (2 * x - 4 * t))`). -/
theorem complex_schrodinger_forward_darboux_witness :
    let ψ₀ : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (Complex.I * (p.1 - p.2))
    let ψ : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (Complex.I * (2 * p.1 - 4 * p.2))
    IsTimeDepSchrodingerSolOn Set.univ Complex.I 0 ψ₀ ∧
      IsTimeDepSchrodingerSolOn Set.univ Complex.I 0 ψ ∧
      IsTimeDepSchrodingerSolOn Set.univ Complex.I
        (darbouxPotentialTD 0 ψ₀) (darbouxTransformTD ψ₀ ψ) ∧
      (∀ p, darbouxPotentialTD 0 ψ₀ p = 0) ∧ (∀ p, darbouxTransformTD ψ₀ ψ p ≠ 0) := by
  simpa [sub_eq_add_neg, neg_mul] using complex_schrodinger_darboux_pair Complex.I (-1) (-4)
    (by ring_nf; rw [Complex.I_sq]; norm_num) (by ring_nf; rw [Complex.I_sq]; norm_num)

end Witnesses

end Papers.arxiv_2109_03854
