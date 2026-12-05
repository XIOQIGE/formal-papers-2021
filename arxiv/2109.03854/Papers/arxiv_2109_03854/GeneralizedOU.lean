module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Choon-Lin Ho, "Time-dependent Darboux
   transformation and supersymmetric hierarchy of Fokker-Planck equations", arXiv:2109.03854,
   https://arxiv.org/abs/2109.03854, DOI: https://doi.org/10.1016/j.cjph.2021.12.028. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03854.Correspondence
public import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# Generalized Ornstein–Uhlenbeck Process and Supersymmetric Hierarchy

Formalization of the generalized Ornstein–Uhlenbeck prepotential, gauge removal, solvable
Riccati reduction, self-similar solution, first-step Darboux partner, shape invariance, and
supersymmetric Fokker–Planck hierarchy from Sections III, IV (opening), and IV.C of Choon-Lin Ho,
*Time-dependent Darboux transformation and supersymmetric hierarchy of Fokker-Planck equations*
(`arXiv:2109.03854v2`, `main.tex`).

## Main declarations

* `Papers.arxiv_2109_03854.genOUPrepotential`, `Papers.arxiv_2109_03854.genOUPotential`,
  `Papers.arxiv_2109_03854.isFokkerPlanckSolOn_genOU_iff`,
  `Papers.arxiv_2109_03854.isTimeDepSchrodingerSolOn_genOU_mul_exp_iff`,
  `Papers.arxiv_2109_03854.genOUPrepotential_shapeInvariant`.
* `Papers.arxiv_2109_03854.genOUOmega`, `Papers.arxiv_2109_03854.genOUPosOmega`,
  `Papers.arxiv_2109_03854.solvableGamma`, `Papers.arxiv_2109_03854.isDiffusionSolOn`,
  `Papers.arxiv_2109_03854.genOUPFromDiffusion`, `Papers.arxiv_2109_03854.selfSimDiffusion`,
  `Papers.arxiv_2109_03854.genOUP0`, `Papers.arxiv_2109_03854.isFokkerPlanckSolOn_genOUP0`,
  `Papers.arxiv_2109_03854.integral_genOUP0`.
* `Papers.arxiv_2109_03854.genOUAuxDiffusion`, `Papers.arxiv_2109_03854.genOUAuxPsi`,
  `Papers.arxiv_2109_03854.genOUAuxW`, `Papers.arxiv_2109_03854.genOUP1Paper`,
  `Papers.arxiv_2109_03854.darbouxPartnerFPE_genOU_eq_neg_paper`,
  `Papers.arxiv_2109_03854.isFokkerPlanckSolOn_genOUP1Paper`,
  `Papers.arxiv_2109_03854.isDiffusionSolOn_genOUP1Paper_zero`,
  `Papers.arxiv_2109_03854.genOUP1Paper_sign_change_witness`.
* `Papers.arxiv_2109_03854.genOUStepW`,
  `Papers.arxiv_2109_03854.isGenRiccatiOneOn_genOUStepW`,
  `Papers.arxiv_2109_03854.genOUHierarchyRec`,
  `Papers.arxiv_2109_03854.isFokkerPlanckSolOn_genOUHierarchyRec`,
  `Papers.arxiv_2109_03854.genOUHierarchyPaper1`,
  `Papers.arxiv_2109_03854.genOUHierarchyPaper2`,
  `Papers.arxiv_2109_03854.genOUHierarchyRec_one_eq`,
  `Papers.arxiv_2109_03854.genOUHierarchyRec_two_eq`,
  `Papers.arxiv_2109_03854.isFokkerPlanckSolOn_genOUHierarchyPaper1`,
  `Papers.arxiv_2109_03854.isFokkerPlanckSolOn_genOUHierarchyPaper2`,
  `Papers.arxiv_2109_03854.genOUHierarchy_one_witness`.

## Source correspondence

* `main.tex`: Section III (lines 173–230), Section IV opening
  `\label{SI-osc}` (lines 234–239), and Section IV.C (lines 312–325).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Laplacian Topology

namespace Papers.arxiv_2109_03854

/-! ### 1. Generalized Ornstein–Uhlenbeck Prepotential and Gauge Removal -/

section GeneralizedOUCore

/-- Generalized Ornstein–Uhlenbeck prepotential `W₀(x, t) = γ(t) x^2 / 4` (line 177). -/
noncomputable def genOUPrepotential (γ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  γ p.2 * p.1 ^ 2 / 4

/-- Definitional unfolding of `genOUPrepotential`. -/
theorem genOUPrepotential_def (γ : ℝ → ℝ) (p : ℝ × ℝ) :
    genOUPrepotential γ p = γ p.2 * p.1 ^ 2 / 4 := by rfl

/-- Pointwise evaluation formula for `genOUPrepotential`. -/
@[simp, grind =]
theorem genOUPrepotential_apply (γ : ℝ → ℝ) (p : ℝ × ℝ) :
    genOUPrepotential γ p = γ p.2 * p.1 ^ 2 / 4 := by rfl

/-- Regularity of `genOUPrepotential γ` inherited from `γ`. -/
theorem contDiffOn_genOUPrepotential {m : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)} {S : Set ℝ}
    {γ : ℝ → ℝ} (hγ : ContDiffOn ℝ m γ S) (hmaps : ∀ p ∈ Ω, p.2 ∈ S) :
    ContDiffOn ℝ m (genOUPrepotential γ) Ω :=
  (((hγ.comp contDiffOn_snd hmaps).mul (contDiffOn_fst.pow 2)).div_const 4).congr fun _ _ ↦ by
    dsimp only [Function.comp_def]
    rw [genOUPrepotential_def]

/-- First spatial derivative of `genOUPrepotential γ`. -/
theorem partialFst_genOUPrepotential (γ : ℝ → ℝ) (p : ℝ × ℝ) :
    partialFst (genOUPrepotential γ) p = γ p.2 * p.1 / 2 := by
  have h1 : HasDerivAt (fun x : ℝ ↦ γ p.2 * x ^ 2 / 4) (γ p.2 * p.1 / 2) p.1 := by
    convert (((hasDerivAt_pow 2 p.1).const_mul (γ p.2)).div_const 4) using 1
    ring
  rw [partialFst_def]
  exact h1.deriv

/-- Second spatial derivative of `genOUPrepotential γ`. -/
theorem partialFst_partialFst_genOUPrepotential (γ : ℝ → ℝ) (p : ℝ × ℝ) :
    partialFst (partialFst (genOUPrepotential γ)) p = γ p.2 / 2 := by
  have hfn : partialFst (genOUPrepotential γ) = fun q ↦ γ q.2 * q.1 / 2 :=
    funext (partialFst_genOUPrepotential γ)
  have h1 : HasDerivAt (fun x : ℝ ↦ γ p.2 * x / 2) (γ p.2 / 2) p.1 := by
    convert (((hasDerivAt_id' p.1).const_mul (γ p.2)).div_const 2) using 1
    ring
  rw [hfn, partialFst_def]
  exact h1.deriv

/-- Time derivative of `genOUPrepotential γ`. -/
theorem partialSnd_genOUPrepotential {γ : ℝ → ℝ} {p : ℝ × ℝ}
    (hγ : DifferentiableAt ℝ γ p.2) :
    partialSnd (genOUPrepotential γ) p = deriv γ p.2 * p.1 ^ 2 / 4 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ γ t * p.1 ^ 2 / 4) (deriv γ p.2 * p.1 ^ 2 / 4) p.2 :=
    (hγ.hasDerivAt.mul_const (p.1 ^ 2)).div_const 4
  rw [partialSnd_def]
  exact h1.deriv

/-- Drift coefficient `D^{(1)}(x, t) = -γ(t) * x` induced by `genOUPrepotential γ` (line 177). -/
theorem prepotentialDrift_genOUPrepotential (γ : ℝ → ℝ) (p : ℝ × ℝ) :
    prepotentialDrift (genOUPrepotential γ) p = -γ p.2 * p.1 := by
  rw [prepotentialDrift_def, partialFst_genOUPrepotential]
  ring

/-- Time-dependent Schrödinger potential `V(x, t) = (1/4)(γ(t)^2 - γ'(t)) x^2 - (1/2) γ(t)`
associated with the generalized Ornstein–Uhlenbeck process (`\label{psi1}`). -/
noncomputable def genOUPotential (γ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  1 / 4 * (γ p.2 ^ 2 - deriv γ p.2) * p.1 ^ 2 - 1 / 2 * γ p.2

/-- Definitional unfolding of `genOUPotential`. -/
theorem genOUPotential_def (γ : ℝ → ℝ) (p : ℝ × ℝ) :
    genOUPotential γ p =
      1 / 4 * (γ p.2 ^ 2 - deriv γ p.2) * p.1 ^ 2 - 1 / 2 * γ p.2 := by rfl

/-- Pointwise evaluation formula for `genOUPotential`. -/
@[simp, grind =]
theorem genOUPotential_apply (γ : ℝ → ℝ) (p : ℝ × ℝ) :
    genOUPotential γ p =
      1 / 4 * (γ p.2 ^ 2 - deriv γ p.2) * p.1 ^ 2 - 1 / 2 * γ p.2 := by rfl

/-- Matching `prepotentialPotential (genOUPrepotential γ)` with `genOUPotential γ`. -/
theorem prepotentialPotential_genOUPrepotential {γ : ℝ → ℝ} {p : ℝ × ℝ}
    (hγ : DifferentiableAt ℝ γ p.2) :
    prepotentialPotential (genOUPrepotential γ) p = genOUPotential γ p := by
  rw [prepotentialPotential_def, partialFst_genOUPrepotential,
    partialFst_partialFst_genOUPrepotential, partialSnd_genOUPrepotential hγ, genOUPotential_def]
  ring

/-- Generalized Ornstein–Uhlenbeck Fokker–Planck ↔ Schrödinger correspondence (`\label{psi1}`). -/
theorem isFokkerPlanckSolOn_genOU_iff {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {γ : ℝ → ℝ} (hγ : ∀ p ∈ Ω, DifferentiableAt ℝ γ p.2) (ψ : ℝ × ℝ → ℝ) :
    IsFokkerPlanckSolOn Ω (fun q ↦ -γ q.2 * q.1) 1
        (fun q ↦ Real.exp (-genOUPrepotential γ q) * ψ q) ↔
      IsTimeDepSchrodingerSolOn Ω (-1 : ℝ) (genOUPotential γ) ψ := by
  have hWt : ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ genOUPrepotential γ (p.1, t)) p.2 :=
    fun p hp ↦ ((hγ p hp).mul_const (p.1 ^ 2)).div_const 4
  have hWx : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ genOUPrepotential γ (x, p.2)) p.1 :=
    fun p _ ↦ ((differentiableAt_pow 2).const_mul (γ p.2)).div_const 4
  have hWxx : ∀ p ∈ Ω,
      DifferentiableAt ℝ (fun x ↦ partialFst (genOUPrepotential γ) (x, p.2)) p.1 := fun p _ ↦ by
    rw [show (fun x ↦ partialFst (genOUPrepotential γ) (x, p.2)) = fun x ↦ γ p.2 * x / 2 from
      funext fun x ↦ partialFst_genOUPrepotential γ (x, p.2)]
    exact (differentiableAt_id.const_mul (γ p.2)).div_const 2
  have hdrift : EqOn (prepotentialDrift (genOUPrepotential γ)) (fun q ↦ -γ q.2 * q.1) Ω :=
    fun q _ ↦ prepotentialDrift_genOUPrepotential γ q
  have hpot : EqOn (prepotentialPotential (genOUPrepotential γ)) (genOUPotential γ) Ω :=
    fun q hq ↦ prepotentialPotential_genOUPrepotential (hγ q hq)
  constructor
  · intro h
    exact ((isFokkerPlanckSolOn_prepotentialDrift_iff hΩ hWt hWx hWxx).mp
      (h.congrOn hΩ hdrift.symm (fun _ _ ↦ rfl))).congrOn hΩ hpot (fun _ _ ↦ rfl)
  · intro h
    exact ((isFokkerPlanckSolOn_prepotentialDrift_iff hΩ hWt hWx hWxx).mpr
      (h.congrOn hΩ hpot.symm (fun _ _ ↦ rfl))).congrOn hΩ hdrift (fun _ _ ↦ rfl)

/-- Gauge factor removal `\label{phi1}`: `ψ = exp (G t) * φ` solves `\label{psi1}` iff `φ`
solves the Schrödinger-like equation without the `-(1/2) γ(t)` shift, whenever `G' = γ / 2`. -/
theorem isTimeDepSchrodingerSolOn_genOU_mul_exp_iff {Ω : Set (ℝ × ℝ)}
    {γ G : ℝ → ℝ} (hG : ∀ p ∈ Ω, HasDerivAt G (γ p.2 / 2) p.2) (φ : ℝ × ℝ → ℝ) :
    IsTimeDepSchrodingerSolOn Ω (-1 : ℝ) (genOUPotential γ)
        (fun q ↦ Real.exp (G q.2) * φ q) ↔
      IsTimeDepSchrodingerSolOn Ω (-1 : ℝ)
        (fun q ↦ 1 / 4 * (γ q.2 ^ 2 - deriv γ q.2) * q.1 ^ 2) φ := by
  let ψ : ℝ × ℝ → ℝ := fun q ↦ Real.exp (G q.2) * φ q
  have hφ_eq : φ = fun q ↦ Real.exp (-G q.2) * ψ q := funext fun q ↦ by
    simp [ψ, ← mul_assoc, ← Real.exp_add]
  have hfst_eq : ∀ q : ℝ × ℝ, partialFst ψ q = Real.exp (G q.2) * partialFst φ q := fun q ↦ by
    rw [partialFst_def, partialFst_def]
    exact deriv_const_mul_field (Real.exp (G q.2))
  have hfst2_eq : ∀ q : ℝ × ℝ,
      partialFst (partialFst ψ) q = Real.exp (G q.2) * partialFst (partialFst φ) q := fun q ↦ by
    rw [show partialFst ψ = fun r ↦ Real.exp (G r.2) * partialFst φ r from funext hfst_eq,
      partialFst_def, partialFst_def]
    exact deriv_const_mul_field (Real.exp (G q.2))
  have hsnd_eq : ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ φ (p.1, t)) p.2 →
      partialSnd ψ p = Real.exp (G p.2) * (γ p.2 / 2 * φ p + partialSnd φ p) := by
    intro p hp hφt
    have hE : HasDerivAt (fun t ↦ Real.exp (G t)) (Real.exp (G p.2) * (γ p.2 / 2)) p.2 :=
      (hG p hp).exp
    rw [partialSnd_def, show (fun t ↦ ψ (p.1, t)) = fun t ↦ Real.exp (G t) * φ (p.1, t) from rfl,
      deriv_fun_mul hE.differentiableAt hφt, hE.deriv, partialSnd_def]
    ring
  rw [isTimeDepSchrodingerSolOn_iff, isTimeDepSchrodingerSolOn_iff]
  refine ⟨fun ⟨ht, hx, hxx, heq⟩ ↦ ?_, fun ⟨ht, hx, hxx, heq⟩ ↦ ?_⟩
  · have ht' : ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ φ (p.1, t)) p.2 := fun p hp ↦ by
      rw [hφ_eq]; exact ((hG p hp).differentiableAt.neg.exp).mul (ht p hp)
    have hx' : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ φ (x, p.2)) p.1 := fun p hp ↦ by
      rw [hφ_eq]; exact (hx p hp).const_mul (Real.exp (-G p.2))
    have hxx' : ∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ partialFst φ (x, p.2)) p.1 := fun p hp ↦ by
      have hfn : (fun x ↦ partialFst φ (x, p.2)) =
          fun x ↦ Real.exp (-G p.2) * partialFst ψ (x, p.2) := funext fun x ↦ by
        rw [hfst_eq (x, p.2), ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      rw [hfn]
      exact (hxx p hp).const_mul (Real.exp (-G p.2))
    refine ⟨ht', hx', hxx', fun p hp ↦ ?_⟩
    have h1 := heq p hp
    rw [hsnd_eq p hp (ht' p hp), timeDepSchrodingerOp_def, hfst2_eq, genOUPotential_def] at h1
    have hcancel : Real.exp (G p.2) * (-(γ p.2 / 2 * φ p + partialSnd φ p)) =
        Real.exp (G p.2) * (-partialFst (partialFst φ) p +
          (1 / 4 * (γ p.2 ^ 2 - deriv γ p.2) * p.1 ^ 2 - 1 / 2 * γ p.2) * φ p) := by
      linarith
    have hcore := mul_left_cancel₀ (Real.exp_ne_zero (G p.2)) hcancel
    rw [timeDepSchrodingerOp_def]
    linarith
  · refine ⟨fun p hp ↦ ((hG p hp).differentiableAt.exp).mul (ht p hp),
      fun p hp ↦ (hx p hp).const_mul (Real.exp (G p.2)),
      fun p hp ↦ by
        rw [show (fun x ↦ partialFst ψ (x, p.2)) = fun x ↦ Real.exp (G p.2) * partialFst φ (x, p.2)
          from funext fun x ↦ hfst_eq (x, p.2)]
        exact (hxx p hp).const_mul _,
      fun p hp ↦ ?_⟩
    have h1 := heq p hp
    rw [timeDepSchrodingerOp_def] at h1
    rw [hsnd_eq p hp (ht p hp), timeDepSchrodingerOp_def, hfst2_eq, genOUPotential_def]
    calc (-1 : ℝ) * (Real.exp (G p.2) * (γ p.2 / 2 * φ p + partialSnd φ p))
        = Real.exp (G p.2) * (-γ p.2 / 2 * φ p + (-1 : ℝ) * partialSnd φ p) := by ring
      _ = Real.exp (G p.2) * (-γ p.2 / 2 * φ p + (-partialFst (partialFst φ) p +
            1 / 4 * (γ p.2 ^ 2 - deriv γ p.2) * p.1 ^ 2 * φ p)) := by rw [h1]
      _ = -(Real.exp (G p.2) * partialFst (partialFst φ) p) +
          (1 / 4 * (γ p.2 ^ 2 - deriv γ p.2) * p.1 ^ 2 - 1 / 2 * γ p.2) *
            (Real.exp (G p.2) * φ p) := by ring

/-- Antiderivative identity for the gauge phase `t ↦ 1 / 2 * ∫ s in t₀..t, γ s` on an open convex
interval `J` when `γ` is continuous on `J` (`\label{phi1}`, line 187). -/
theorem hasDerivAt_half_intervalIntegral {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) {γ : ℝ → ℝ} (hγ : ContinuousOn γ J) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun u ↦ 1 / 2 * ∫ s in t₀..u, γ s) (γ t / 2) t := by
  have hint : HasDerivAt (fun u ↦ ∫ s in t₀..u, γ s) (γ t) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((hγ.mono (hJc.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable)
      (hγ.stronglyMeasurableAtFilter hJ t ht) (hγ.continuousAt (hJ.mem_nhds ht))
  convert hint.const_mul (1 / 2 : ℝ) using 1
  ring

/-- Gauge-removal equivalence using the explicit integral antiderivative `1 / 2 * ∫ s in t₀..t, γ s`
on an open convex rectangle `I ×ˢ J` (`\label{phi1}`). -/
theorem isTimeDepSchrodingerSolOn_genOU_integral_exp_iff {I J : Set ℝ}
    (hJ : IsOpen J) (hJc : Convex ℝ J) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    {γ : ℝ → ℝ} (hγ : ContinuousOn γ J) (φ : ℝ × ℝ → ℝ) :
    IsTimeDepSchrodingerSolOn (I ×ˢ J) (-1 : ℝ) (genOUPotential γ)
        (fun q ↦ Real.exp (1 / 2 * ∫ s in t₀..q.2, γ s) * φ q) ↔
      IsTimeDepSchrodingerSolOn (I ×ˢ J) (-1 : ℝ)
        (fun q ↦ 1 / 4 * (γ q.2 ^ 2 - deriv γ q.2) * q.1 ^ 2) φ :=
  isTimeDepSchrodingerSolOn_genOU_mul_exp_iff
    (fun _ hp ↦ hasDerivAt_half_intervalIntegral hJ hJc ht₀ hγ (mem_prod.mp hp).2) φ

/-- Existence of a gauge antiderivative `G` on any nonempty open convex rectangle `I ×ˢ J`
for continuous `γ` on `J` (`\label{phi1}`). -/
theorem exists_hasDerivAt_genOU_gauge {I J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hne : J.Nonempty) {γ : ℝ → ℝ} (hγ : ContinuousOn γ J) :
    ∃ G : ℝ → ℝ, ∀ p ∈ I ×ˢ J, HasDerivAt G (γ p.2 / 2) p.2 := by
  obtain ⟨t₀, ht₀⟩ := hne
  exact ⟨fun t ↦ 1 / 2 * ∫ s in t₀..t, γ s,
    fun _ hp ↦ hasDerivAt_half_intervalIntegral hJ hJc ht₀ hγ (mem_prod.mp hp).2⟩

/-- Shape invariance of the generalized Ornstein–Uhlenbeck prepotential (`\label{SI-osc}`):
`(∂_x W₀)^2 + ∂_x^2 W₀ = (∂_x W₀)^2 - ∂_x^2 W₀ + γ(t)`, unconditionally for all `γ, p`. -/
theorem genOUPrepotential_shapeInvariant (γ : ℝ → ℝ) (p : ℝ × ℝ) :
    partialFst (genOUPrepotential γ) p ^ 2 +
        partialFst (partialFst (genOUPrepotential γ)) p =
      partialFst (genOUPrepotential γ) p ^ 2 -
        partialFst (partialFst (genOUPrepotential γ)) p + γ p.2 := by
  rw [partialFst_partialFst_genOUPrepotential]
  ring

end GeneralizedOUCore

/-! ### 2. Solvable Riccati Case and Self-Similar Solution (`\label{phi2}`, `\label{uo}`) -/

section SolvableRiccati

/-- Half-plane domain `{p | 0 < p.2 + C}` where `t + C > 0` (`\label{phi2}`). -/
def genOUOmega (C : ℝ) : Set (ℝ × ℝ) := {p | 0 < p.2 + C}

/-- Definitional unfolding of `genOUOmega`. -/
theorem genOUOmega_def (C : ℝ) : genOUOmega C = {p : ℝ × ℝ | 0 < p.2 + C} := by rfl

/-- Membership characterization for `genOUOmega`. -/
@[simp, grind =]
theorem mem_genOUOmega_iff (C : ℝ) (p : ℝ × ℝ) : p ∈ genOUOmega C ↔ 0 < p.2 + C := by exact Iff.rfl

/-- `genOUOmega C` is an open subset of `ℝ × ℝ`. -/
theorem isOpen_genOUOmega (C : ℝ) : IsOpen (genOUOmega C) := by
  rw [genOUOmega_def]
  exact isOpen_lt continuous_const (continuous_snd.add continuous_const)

/-- Positive-time domain `{p | 0 < p.2 ∧ 0 < p.2 + C}` for the self-similar solution
(`\label{uo}`). -/
def genOUPosOmega (C : ℝ) : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ 0 < p.2 + C}

/-- Definitional unfolding of `genOUPosOmega`. -/
theorem genOUPosOmega_def (C : ℝ) :
    genOUPosOmega C = {p : ℝ × ℝ | 0 < p.2 ∧ 0 < p.2 + C} := by rfl

/-- Membership characterization for `genOUPosOmega`. -/
@[simp, grind =]
theorem mem_genOUPosOmega_iff (C : ℝ) (p : ℝ × ℝ) :
    p ∈ genOUPosOmega C ↔ 0 < p.2 ∧ 0 < p.2 + C := by exact Iff.rfl

/-- `genOUPosOmega C` is an open subset of `ℝ × ℝ`. -/
theorem isOpen_genOUPosOmega (C : ℝ) : IsOpen (genOUPosOmega C) := by
  rw [genOUPosOmega_def]
  exact (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_const (continuous_snd.add continuous_const))

/-- `genOUPosOmega C` is contained in `genOUOmega C`. -/
theorem genOUPosOmega_subset_genOUOmega (C : ℝ) : genOUPosOmega C ⊆ genOUOmega C := fun _ hp ↦
  ((mem_genOUPosOmega_iff C _).mp hp).2

/-- Solvable Riccati parameter `γ(t) = -1 / (t + C)` (line 194). -/
noncomputable def solvableGamma (C t : ℝ) : ℝ := -1 / (t + C)

/-- Definitional unfolding of `solvableGamma`. -/
theorem solvableGamma_def (C t : ℝ) : solvableGamma C t = -1 / (t + C) := by rfl

/-- Pointwise evaluation formula for `solvableGamma`. -/
@[simp, grind =]
theorem solvableGamma_apply (C t : ℝ) : solvableGamma C t = -1 / (t + C) := by rfl

/-- Derivative of `solvableGamma C` away from `t + C = 0`. -/
theorem hasDerivAt_solvableGamma {C t : ℝ} (ht : t + C ≠ 0) :
    HasDerivAt (solvableGamma C) (1 / (t + C) ^ 2) t := by
  have hinv := ((hasDerivAt_id' t).add_const C).inv ht
  convert hinv.neg using 1
  · funext s
    simp only [Pi.neg_apply, Pi.inv_apply, solvableGamma_def]
    ring
  · ring

/-- The Riccati identity `γ(t)^2 - γ'(t) = 0` for `γ(t) = -1 / (t + C)` when `t + C ≠ 0`
(line 194). -/
theorem solvableGamma_sq_sub_deriv {C t : ℝ} (ht : t + C ≠ 0) :
    solvableGamma C t ^ 2 - deriv (solvableGamma C) t = 0 := by
  rw [(hasDerivAt_solvableGamma ht).deriv, solvableGamma_def]
  field_simp
  ring

/-- Explicit antiderivative `-(1 / 2) * log (t + C)` for `solvableGamma C t / 2` on `0 < t + C`. -/
theorem hasDerivAt_half_log_solvableGamma {C t : ℝ} (ht : 0 < t + C) :
    HasDerivAt (fun s ↦ -(1 / 2) * Real.log (s + C)) (solvableGamma C t / 2) t := by
  have hlog := (((hasDerivAt_id' t).add_const C).log ht.ne').const_mul (-(1 / 2 : ℝ))
  convert hlog using 1
  rw [solvableGamma_def]
  ring

/-- Smoothness of `solvableGamma C` away from `t + C = 0`. -/
theorem contDiffOn_solvableGamma (C : ℝ) {S : Set ℝ} (hS : ∀ t ∈ S, t + C ≠ 0) :
    ContDiffOn ℝ ⊤ (solvableGamma C) S := by
  have hinv : ContDiffOn ℝ ⊤ (fun t : ℝ ↦ (t + C)⁻¹) S :=
    (contDiffOn_id.add contDiffOn_const).inv hS
  exact hinv.neg.congr fun t _ ↦ by rw [solvableGamma_def, neg_div, one_div]

/-- Classical diffusion equation `\label{phi2}` (`∂_t φ = ∂_x^2 φ`, i.e. Schrödinger-like
equation with `α = -1` and `V = 0`). -/
def isDiffusionSolOn (Ω : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ) : Prop :=
  IsTimeDepSchrodingerSolOn Ω (-1 : ℝ) 0 φ

/-- Definitional unfolding of `isDiffusionSolOn`. -/
theorem isDiffusionSolOn_def (Ω : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ) :
    isDiffusionSolOn Ω φ = IsTimeDepSchrodingerSolOn Ω (-1 : ℝ) 0 φ := by rfl

/-- Characterization of `isDiffusionSolOn`. -/
@[simp, grind =]
theorem isDiffusionSolOn_iff (Ω : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ) :
    isDiffusionSolOn Ω φ ↔ IsTimeDepSchrodingerSolOn Ω (-1 : ℝ) 0 φ := by exact Iff.rfl

/-- Explicit PDE characterization `∂_t φ = ∂_x^2 φ` for `isDiffusionSolOn` (`\label{phi2}`). -/
theorem isDiffusionSolOn_iff_partialSnd_eq (Ω : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ) :
    isDiffusionSolOn Ω φ ↔
      (∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ φ (p.1, t)) p.2) ∧
        (∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ φ (x, p.2)) p.1) ∧
        (∀ p ∈ Ω, DifferentiableAt ℝ (fun x ↦ partialFst φ (x, p.2)) p.1) ∧
        ∀ p ∈ Ω, partialSnd φ p = partialFst (partialFst φ) p := by
  rw [isDiffusionSolOn_def, isTimeDepSchrodingerSolOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun p _ ↦ ?_
  rw [timeDepSchrodingerOp_def, Pi.zero_apply, zero_mul, add_zero]
  constructor <;> intro h <;> linarith

/-- Equivalence between the zero-drift unit-diffusion Fokker–Planck equation and the diffusion
equation. -/
theorem isFokkerPlanckSolOn_zero_iff_isDiffusionSolOn (Ω : Set (ℝ × ℝ)) (P : ℝ × ℝ → ℝ) :
    IsFokkerPlanckSolOn Ω 0 1 P ↔ isDiffusionSolOn Ω P := by
  rw [isFokkerPlanckSolOn_iff, isDiffusionSolOn_iff_partialSnd_eq]
  refine and_congr_right fun _ ↦ ?_
  simp only [Pi.zero_apply, zero_mul, differentiableAt_const, implies_true, true_and]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun p _ ↦ ?_
  rw [fokkerPlanckOp_def, show (fun q ↦ (0 : ℝ × ℝ → ℝ) q * P q) = 0 from funext fun _ ↦ by simp,
    show partialFst (0 : ℝ × ℝ → ℝ) p = 0 from by rw [partialFst_def]; simp]
  constructor <;> intro h <;> linarith

/-- Fokker–Planck solution `P₀(x, t) = (√(t + C))⁻¹ * exp (x^2 / (4 (t + C))) * φ(x, t)`
generated from a diffusion solution `φ` (line 201). -/
noncomputable def genOUPFromDiffusion (C : ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (Real.sqrt (p.2 + C))⁻¹ * Real.exp (p.1 ^ 2 / (4 * (p.2 + C))) * φ p

/-- Definitional unfolding of `genOUPFromDiffusion`. -/
theorem genOUPFromDiffusion_def (C : ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    genOUPFromDiffusion C φ p =
      (Real.sqrt (p.2 + C))⁻¹ * Real.exp (p.1 ^ 2 / (4 * (p.2 + C))) * φ p := by rfl

/-- Pointwise evaluation formula for `genOUPFromDiffusion`. -/
@[simp, grind =]
theorem genOUPFromDiffusion_apply (C : ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    genOUPFromDiffusion C φ p =
      (Real.sqrt (p.2 + C))⁻¹ * Real.exp (p.1 ^ 2 / (4 * (p.2 + C))) * φ p := by rfl

private lemma exp_neg_half_log_eq_inv_sqrt {u : ℝ} (hu : 0 < u) :
    Real.exp (-(1 / 2) * Real.log u) = (Real.sqrt u)⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hu.le, Real.rpow_def_of_pos hu]
  ring_nf

private lemma exp_half_log_eq_sqrt {u : ℝ} (hu : 0 < u) :
    Real.exp (1 / 2 * Real.log u) = Real.sqrt u := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hu]
  ring_nf

private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Equivalence between `genOUPFromDiffusion C φ` solving the generalized OU Fokker–Planck equation
with drift `x / (t + C)` and `φ` solving the diffusion equation on `Ω ⊆ genOUOmega C` (lines
199–203). -/
theorem isFokkerPlanckSolOn_genOUPFromDiffusion_iff {C : ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hsub : Ω ⊆ genOUOmega C) (φ : ℝ × ℝ → ℝ) :
    IsFokkerPlanckSolOn Ω (fun q ↦ q.1 / (q.2 + C)) 1 (genOUPFromDiffusion C φ) ↔
      isDiffusionSolOn Ω φ := by
  let G : ℝ → ℝ := fun t ↦ -(1 / 2) * Real.log (t + C)
  have hpos : ∀ p ∈ Ω, 0 < p.2 + C := fun p hp ↦ (mem_genOUOmega_iff C p).mp (hsub hp)
  have hγ : ∀ p ∈ Ω, DifferentiableAt ℝ (solvableGamma C) p.2 := fun p hp ↦
    (hasDerivAt_solvableGamma (hpos p hp).ne').differentiableAt
  have hG : ∀ p ∈ Ω, HasDerivAt G (solvableGamma C p.2 / 2) p.2 := fun p hp ↦
    hasDerivAt_half_log_solvableGamma (hpos p hp)
  have hdrift : EqOn (fun q ↦ -solvableGamma C q.2 * q.1) (fun q ↦ q.1 / (q.2 + C)) Ω :=
    fun q _ ↦ by dsimp only; rw [solvableGamma_def]; ring
  have hsol_eq : EqOn
      (fun q ↦ Real.exp (-genOUPrepotential (solvableGamma C) q) * (Real.exp (G q.2) * φ q))
      (genOUPFromDiffusion C φ) Ω := by
    intro q hq
    have hq0 : q.2 + C ≠ 0 := (hpos q hq).ne'
    dsimp only
    rw [genOUPrepotential_def, solvableGamma_def, genOUPFromDiffusion_def,
      show -(-1 / (q.2 + C) * q.1 ^ 2 / 4) = q.1 ^ 2 / (4 * (q.2 + C)) by field_simp,
      show G q.2 = -(1 / 2) * Real.log (q.2 + C) by rfl,
      exp_neg_half_log_eq_inv_sqrt (hpos q hq)]
    ring
  have hpot : EqOn
      (fun q ↦ 1 / 4 * (solvableGamma C q.2 ^ 2 - deriv (solvableGamma C) q.2) * q.1 ^ 2)
      0 Ω := fun q hq ↦ by
    dsimp only
    rw [solvableGamma_sq_sub_deriv (hpos q hq).ne']
    simp
  have h1 : IsFokkerPlanckSolOn Ω (fun q ↦ q.1 / (q.2 + C)) 1 (genOUPFromDiffusion C φ) ↔
      IsFokkerPlanckSolOn Ω (fun q ↦ -solvableGamma C q.2 * q.1) 1
        (fun q ↦ Real.exp (-genOUPrepotential (solvableGamma C) q) *
          (Real.exp (G q.2) * φ q)) :=
    ⟨fun h ↦ h.congrOn hΩ hdrift.symm hsol_eq.symm, fun h ↦ h.congrOn hΩ hdrift hsol_eq⟩
  have h4 : IsTimeDepSchrodingerSolOn Ω (-1 : ℝ)
      (fun q ↦ 1 / 4 * (solvableGamma C q.2 ^ 2 - deriv (solvableGamma C) q.2) * q.1 ^ 2) φ ↔
      isDiffusionSolOn Ω φ := by
    rw [isDiffusionSolOn_def]
    exact ⟨fun h ↦ h.congrOn hΩ hpot (fun _ _ ↦ rfl),
      fun h ↦ h.congrOn hΩ hpot.symm (fun _ _ ↦ rfl)⟩
  exact h1.trans ((isFokkerPlanckSolOn_genOU_iff hΩ hγ _).trans
    ((isTimeDepSchrodingerSolOn_genOU_mul_exp_iff hG φ).trans h4))

/-- Self-similar solution `(x, t) ↦ TauCeti.heatKernel t x` of the diffusion equation (line 207). -/
noncomputable def selfSimDiffusion (p : ℝ × ℝ) : ℝ := TauCeti.heatKernel p.2 p.1

/-- Definitional unfolding of `selfSimDiffusion`. -/
theorem selfSimDiffusion_def (p : ℝ × ℝ) :
    selfSimDiffusion p = TauCeti.heatKernel p.2 p.1 := by rfl

/-- Pointwise evaluation formula for `selfSimDiffusion`. -/
@[simp, grind =]
theorem selfSimDiffusion_apply (p : ℝ × ℝ) :
    selfSimDiffusion p = TauCeti.heatKernel p.2 p.1 := by rfl

/-- Explicit Gaussian formula for `selfSimDiffusion` at `0 < p.2` (line 207). -/
theorem selfSimDiffusion_eq {p : ℝ × ℝ} (ht : 0 < p.2) :
    selfSimDiffusion p =
      (Real.sqrt (4 * Real.pi * p.2))⁻¹ * Real.exp (-(p.1 ^ 2 / (4 * p.2))) := by
  rw [selfSimDiffusion_def, TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one,
    Real.norm_eq_abs, sq_abs, neg_div, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  ring_nf

/-- `selfSimDiffusion` solves the diffusion equation on `{p | 0 < p.2}` (`\label{phi2}`,
line 207). -/
theorem isDiffusionSolOn_selfSimDiffusion :
    isDiffusionSolOn {p : ℝ × ℝ | 0 < p.2} selfSimDiffusion := by
  rw [isDiffusionSolOn_iff_partialSnd_eq]
  refine ⟨fun p hp ↦ (TauCeti.hasDerivAt_heatKernel hp p.1).differentiableAt,
    fun p _ ↦ (TauCeti.contDiff_heatKernel (k := ⊤) p.2).differentiable (by simp) p.1,
    fun p _ ↦ ?_, fun p hp ↦ ?_⟩
  · have hfn : (fun x ↦ partialFst selfSimDiffusion (x, p.2)) =
        deriv (TauCeti.heatKernel p.2 : ℝ → ℝ) := funext fun x ↦ by
      rw [partialFst_def]; rfl
    rw [hfn]
    exact ((TauCeti.contDiff_heatKernel (k := ⊤) p.2).of_le (by simp)).differentiable_deriv_two p.1
  · have hSnd : partialSnd selfSimDiffusion p = Δ (TauCeti.heatKernel p.2 : ℝ → ℝ) p.1 := by
      rw [partialSnd_def]
      exact (TauCeti.hasDerivAt_heatKernel hp p.1).deriv
    have hFst2 : partialFst (partialFst selfSimDiffusion) p =
        Δ (TauCeti.heatKernel p.2 : ℝ → ℝ) p.1 := by
      rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ,
        iteratedDeriv_one]
      rfl
    rw [hSnd, hFst2]

/-- Spatial integral of `selfSimDiffusion` equals `1` for every `0 < t`. -/
theorem integral_selfSimDiffusion {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, selfSimDiffusion (x, t) = 1 := by
  simpa only [selfSimDiffusion_def] using TauCeti.integral_heatKernel (E := ℝ) ht

/-- Self-similar solution `P₀(x, t)` (`\label{uo}`, line 211) of the solvable generalized
Ornstein–Uhlenbeck Fokker–Planck equation. -/
noncomputable def genOUP0 (C : ℝ) (p : ℝ × ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * p.2 * (p.2 + C)))⁻¹ *
    Real.exp (-(C * p.1 ^ 2 / (4 * p.2 * (p.2 + C))))

/-- Definitional unfolding of `genOUP0`. -/
theorem genOUP0_def (C : ℝ) (p : ℝ × ℝ) :
    genOUP0 C p =
      (Real.sqrt (4 * Real.pi * p.2 * (p.2 + C)))⁻¹ *
        Real.exp (-(C * p.1 ^ 2 / (4 * p.2 * (p.2 + C)))) := by rfl

/-- Pointwise evaluation formula for `genOUP0`. -/
@[simp, grind =]
theorem genOUP0_apply (C : ℝ) (p : ℝ × ℝ) :
    genOUP0 C p =
      (Real.sqrt (4 * Real.pi * p.2 * (p.2 + C)))⁻¹ *
        Real.exp (-(C * p.1 ^ 2 / (4 * p.2 * (p.2 + C)))) := by rfl

/-- On `genOUPosOmega C`, `genOUP0 C` agrees with `genOUPFromDiffusion C selfSimDiffusion`. -/
theorem genOUP0_eq_genOUPFromDiffusion {C : ℝ} {p : ℝ × ℝ} (hp : p ∈ genOUPosOmega C) :
    genOUP0 C p = genOUPFromDiffusion C selfSimDiffusion p := by
  rw [mem_genOUPosOmega_iff] at hp
  rcases hp with ⟨ht, htc⟩
  rw [genOUP0_def, genOUPFromDiffusion_def, selfSimDiffusion_eq ht]
  have hsqrt : Real.sqrt (4 * Real.pi * p.2 * (p.2 + C)) =
      Real.sqrt (p.2 + C) * Real.sqrt (4 * Real.pi * p.2) := by
    rw [mul_comm (4 * Real.pi * p.2) (p.2 + C)]
    exact Real.sqrt_mul htc.le (4 * Real.pi * p.2)
  have hexp : -(C * p.1 ^ 2 / (4 * p.2 * (p.2 + C))) =
      p.1 ^ 2 / (4 * (p.2 + C)) + -(p.1 ^ 2 / (4 * p.2)) := by
    field_simp
    ring
  rw [hsqrt, mul_inv, hexp, Real.exp_add]
  ring

/-- `genOUP0 C` is strictly positive on `genOUPosOmega C`. -/
theorem genOUP0_pos {C : ℝ} {p : ℝ × ℝ} (hp : p ∈ genOUPosOmega C) : 0 < genOUP0 C p := by
  rw [mem_genOUPosOmega_iff] at hp
  rcases hp with ⟨ht, htc⟩
  rw [genOUP0_def]
  positivity

/-- Smoothness of `genOUP0 C` on `genOUPosOmega C`. -/
theorem contDiffOn_genOUP0 (C : ℝ) : ContDiffOn ℝ ⊤ (genOUP0 C) (genOUPosOmega C) := by
  have hden : ∀ p ∈ genOUPosOmega C, 4 * Real.pi * p.2 * (p.2 + C) ≠ 0 := fun p hp ↦ by
    rcases (mem_genOUPosOmega_iff C p).mp hp with ⟨ht, htc⟩; positivity
  have hq0 : ∀ p ∈ genOUPosOmega C, 4 * p.2 * (p.2 + C) ≠ 0 := fun p hp ↦ by
    rcases (mem_genOUPosOmega_iff C p).mp hp with ⟨ht, htc⟩; positivity
  have hrad : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ 4 * Real.pi * p.2 * (p.2 + C)) (genOUPosOmega C) :=
    (contDiffOn_const.mul contDiffOn_snd).mul (contDiffOn_snd.add contDiffOn_const)
  have hsqrt : ContDiffOn ℝ ⊤
      (fun p : ℝ × ℝ ↦ (Real.sqrt (4 * Real.pi * p.2 * (p.2 + C)))⁻¹) (genOUPosOmega C) :=
    (hrad.sqrt hden).inv fun p hp ↦ Real.sqrt_ne_zero'.mpr (by
      rcases (mem_genOUPosOmega_iff C p).mp hp with ⟨ht, htc⟩; positivity)
  have hexp : ContDiffOn ℝ ⊤
      (fun p : ℝ × ℝ ↦ Real.exp (-(C * p.1 ^ 2 / (4 * p.2 * (p.2 + C))))) (genOUPosOmega C) :=
    ((contDiffOn_const.mul (contDiffOn_fst.pow 2)).div
      ((contDiffOn_const.mul contDiffOn_snd).mul (contDiffOn_snd.add contDiffOn_const))
      hq0).neg.exp
  exact (hsqrt.mul hexp).congr fun _ _ ↦ by rw [genOUP0_def]

/-- `genOUP0 C` solves the generalized Ornstein–Uhlenbeck Fokker–Planck equation on
`genOUPosOmega C` (`\label{uo}`, line 211). -/
theorem isFokkerPlanckSolOn_genOUP0 (C : ℝ) :
    IsFokkerPlanckSolOn (genOUPosOmega C) (fun q ↦ q.1 / (q.2 + C)) 1 (genOUP0 C) := by
  have hdiff : isDiffusionSolOn (genOUPosOmega C) selfSimDiffusion := by
    rw [isDiffusionSolOn_def]
    exact isDiffusionSolOn_selfSimDiffusion.mono fun _ hp ↦ (mem_genOUPosOmega_iff C _).mp hp |>.1
  have hfpe := (isFokkerPlanckSolOn_genOUPFromDiffusion_iff (isOpen_genOUPosOmega C)
    (genOUPosOmega_subset_genOUOmega C) selfSimDiffusion).mpr hdiff
  exact hfpe.congrOn (isOpen_genOUPosOmega C) (fun _ _ ↦ rfl)
    fun _ hp ↦ (genOUP0_eq_genOUPFromDiffusion hp).symm

/-- Spatial integral of `genOUP0 C (x, t)` equals `(√C)⁻¹` for `0 < C` and `0 < t`. -/
theorem integral_genOUP0 {C t : ℝ} (hC : 0 < C) (ht : 0 < t) :
    ∫ x : ℝ, genOUP0 C (x, t) = (Real.sqrt C)⁻¹ := by
  have htc : 0 < t + C := by positivity
  have hfn : (fun x : ℝ ↦ genOUP0 C (x, t)) =
      fun x : ℝ ↦ (Real.sqrt (4 * Real.pi * t * (t + C)))⁻¹ *
        Real.exp (-(C / (4 * t * (t + C))) * x ^ 2) := funext fun x ↦ by
    rw [genOUP0_def]; congr 2; ring
  rw [hfn, integral_const_mul, integral_gaussian (C / (4 * t * (t + C)))]
  have hpi : Real.pi / (C / (4 * t * (t + C))) = (4 * Real.pi * t * (t + C)) / C := by
    field_simp
  rw [hpi, Real.sqrt_div (by positivity)]
  have hs : Real.sqrt (4 * Real.pi * t * (t + C)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

end SolvableRiccati

/-! ### 3. Darboux Partner of Generalized OU I (lines 215–229) -/

section GeneralizedOUDarbouxI

/-- Auxiliary exponential diffusion solution `exp (a^2 t + a x)` (line 215). -/
noncomputable def genOUAuxDiffusion (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (a ^ 2 * p.2 + a * p.1)

/-- Definitional unfolding of `genOUAuxDiffusion`. -/
theorem genOUAuxDiffusion_def (a : ℝ) (p : ℝ × ℝ) :
    genOUAuxDiffusion a p = Real.exp (a ^ 2 * p.2 + a * p.1) := by rfl

/-- Pointwise evaluation formula for `genOUAuxDiffusion`. -/
@[simp, grind =]
theorem genOUAuxDiffusion_apply (a : ℝ) (p : ℝ × ℝ) :
    genOUAuxDiffusion a p = Real.exp (a ^ 2 * p.2 + a * p.1) := by rfl

/-- `genOUAuxDiffusion a` solves the diffusion equation on `Set.univ` (line 215). -/
theorem isDiffusionSolOn_genOUAuxDiffusion (a : ℝ) :
    isDiffusionSolOn Set.univ (genOUAuxDiffusion a) := by
  have hcd : ContDiffOn ℝ 3 (genOUAuxDiffusion a) Set.univ :=
    ((contDiffOn_const.mul contDiffOn_snd).add (contDiffOn_const.mul contDiffOn_fst)).exp.congr
      fun _ _ ↦ by rw [genOUAuxDiffusion_def]
  have hfst : ∀ q : ℝ × ℝ, partialFst (genOUAuxDiffusion a) q = a * genOUAuxDiffusion a q := by
    intro q
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (a ^ 2 * q.2 + a * x))
        (Real.exp (a ^ 2 * q.2 + a * q.1) * a) q.1 := by
      convert (((hasDerivAt_id' q.1).const_mul a).const_add (a ^ 2 * q.2)).exp using 1; ring
    rw [partialFst_def, show (fun x ↦ genOUAuxDiffusion a (x, q.2)) =
        fun x ↦ Real.exp (a ^ 2 * q.2 + a * x) from funext fun _ ↦ genOUAuxDiffusion_def _ _,
      h1.deriv, genOUAuxDiffusion_def]
    ring
  have hsnd : ∀ q : ℝ × ℝ, partialSnd (genOUAuxDiffusion a) q = a ^ 2 * genOUAuxDiffusion a q := by
    intro q
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (a ^ 2 * t + a * q.1))
        (Real.exp (a ^ 2 * q.2 + a * q.1) * a ^ 2) q.2 := by
      convert (((hasDerivAt_id' q.2).const_mul (a ^ 2)).add_const (a * q.1)).exp using 1; ring
    rw [partialSnd_def, show (fun t ↦ genOUAuxDiffusion a (q.1, t)) =
        fun t ↦ Real.exp (a ^ 2 * t + a * q.1) from funext fun _ ↦ genOUAuxDiffusion_def _ _,
      h1.deriv, genOUAuxDiffusion_def]
    ring
  rw [isDiffusionSolOn_iff_partialSnd_eq]
  refine ⟨fun p hp ↦ hcd.differentiableAt_snd isOpen_univ (by norm_num) hp,
    fun p hp ↦ hcd.differentiableAt_fst isOpen_univ (by norm_num) hp,
    fun p hp ↦ ?_, fun p _ ↦ ?_⟩
  · rw [show (fun x ↦ partialFst (genOUAuxDiffusion a) (x, p.2)) =
        fun x ↦ a * genOUAuxDiffusion a (x, p.2) from funext fun x ↦ hfst (x, p.2)]
    exact (hcd.differentiableAt_fst isOpen_univ (by norm_num) hp).const_mul a
  · have hxx : partialFst (partialFst (genOUAuxDiffusion a)) p =
        a ^ 2 * genOUAuxDiffusion a p := by
      rw [show partialFst (genOUAuxDiffusion a) = fun q ↦ a * genOUAuxDiffusion a q from
          funext hfst, partialFst_def, deriv_const_mul_field, ← partialFst_def, hfst]
      ring
    rw [hsnd, hxx]

/-- Auxiliary Schrödinger solution `\widetilde{ψ}_0 = (√(t + C))⁻¹ exp (a^2 t + a x)`
(line 217). -/
noncomputable def genOUAuxPsi (C a : ℝ) (p : ℝ × ℝ) : ℝ :=
  (Real.sqrt (p.2 + C))⁻¹ * Real.exp (a ^ 2 * p.2 + a * p.1)

/-- Definitional unfolding of `genOUAuxPsi`. -/
theorem genOUAuxPsi_def (C a : ℝ) (p : ℝ × ℝ) :
    genOUAuxPsi C a p = (Real.sqrt (p.2 + C))⁻¹ * Real.exp (a ^ 2 * p.2 + a * p.1) := by rfl

/-- Pointwise evaluation formula for `genOUAuxPsi`. -/
@[simp, grind =]
theorem genOUAuxPsi_apply (C a : ℝ) (p : ℝ × ℝ) :
    genOUAuxPsi C a p = (Real.sqrt (p.2 + C))⁻¹ * Real.exp (a ^ 2 * p.2 + a * p.1) := by rfl

/-- Auxiliary prepotential `\widetilde{W}_0 = (1/2) log (t + C) - a^2 t - a x = -W₁` (line 221). -/
noncomputable def genOUAuxW (C a : ℝ) (p : ℝ × ℝ) : ℝ :=
  1 / 2 * Real.log (p.2 + C) - a ^ 2 * p.2 - a * p.1

/-- Definitional unfolding of `genOUAuxW`. -/
theorem genOUAuxW_def (C a : ℝ) (p : ℝ × ℝ) :
    genOUAuxW C a p = 1 / 2 * Real.log (p.2 + C) - a ^ 2 * p.2 - a * p.1 := by rfl

/-- Pointwise evaluation formula for `genOUAuxW`. -/
@[simp, grind =]
theorem genOUAuxW_apply (C a : ℝ) (p : ℝ × ℝ) :
    genOUAuxW C a p = 1 / 2 * Real.log (p.2 + C) - a ^ 2 * p.2 - a * p.1 := by rfl

/-- On `genOUOmega C`, `genOUAuxPsi C a p = exp (-genOUAuxW C a p)`. -/
theorem genOUAuxPsi_eq_exp_neg {C a : ℝ} {p : ℝ × ℝ} (hp : p ∈ genOUOmega C) :
    genOUAuxPsi C a p = Real.exp (-genOUAuxW C a p) := by
  rw [mem_genOUOmega_iff] at hp
  rw [genOUAuxPsi_def, genOUAuxW_def,
    show -(1 / 2 * Real.log (p.2 + C) - a ^ 2 * p.2 - a * p.1) =
      -(1 / 2) * Real.log (p.2 + C) + (a ^ 2 * p.2 + a * p.1) by ring,
    Real.exp_add (-(1 / 2) * Real.log (p.2 + C)) _, exp_neg_half_log_eq_inv_sqrt hp]

/-- `genOUAuxPsi C a` solves the generalized OU Schrödinger equation `\label{psi1}` on
`genOUOmega C` (line 217). -/
theorem isTimeDepSchrodingerSolOn_genOUAuxPsi (C a : ℝ) :
    IsTimeDepSchrodingerSolOn (genOUOmega C) (-1 : ℝ) (genOUPotential (solvableGamma C))
      (genOUAuxPsi C a) := by
  let G : ℝ → ℝ := fun t ↦ -(1 / 2) * Real.log (t + C)
  have hpos : ∀ p ∈ genOUOmega C, 0 < p.2 + C := fun _ hp ↦ (mem_genOUOmega_iff C _).mp hp
  have hG : ∀ p ∈ genOUOmega C, HasDerivAt G (solvableGamma C p.2 / 2) p.2 := fun p hp ↦
    hasDerivAt_half_log_solvableGamma (hpos p hp)
  have hdiff : IsTimeDepSchrodingerSolOn (genOUOmega C) (-1 : ℝ)
      (fun q ↦ 1 / 4 * (solvableGamma C q.2 ^ 2 - deriv (solvableGamma C) q.2) * q.1 ^ 2)
      (genOUAuxDiffusion a) := by
    have h0 := (isDiffusionSolOn_genOUAuxDiffusion a).mono (subset_univ (genOUOmega C))
    refine h0.congrOn (isOpen_genOUOmega C) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
    simp only [Pi.zero_apply, solvableGamma_sq_sub_deriv (hpos q hq).ne', mul_zero,
      zero_mul]
  have hS := (isTimeDepSchrodingerSolOn_genOU_mul_exp_iff hG (genOUAuxDiffusion a)).mpr hdiff
  refine hS.congrOn (isOpen_genOUOmega C) (fun _ _ ↦ rfl) fun q hq ↦ ?_
  dsimp only [G]
  rw [exp_neg_half_log_eq_inv_sqrt (hpos q hq), genOUAuxDiffusion_def, genOUAuxPsi_def]

/-- Smoothness of `genOUAuxW C a` on `genOUOmega C`. -/
theorem contDiffOn_genOUAuxW (C a : ℝ) : ContDiffOn ℝ ⊤ (genOUAuxW C a) (genOUOmega C) := by
  have hlog : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.log (p.2 + C)) (genOUOmega C) :=
    (contDiffOn_snd.add contDiffOn_const).log fun p hp ↦
      ((mem_genOUOmega_iff C p).mp hp).ne'
  exact (((contDiffOn_const.mul hlog).sub (contDiffOn_const.mul contDiffOn_snd)).sub
    (contDiffOn_const.mul contDiffOn_fst)).congr fun _ _ ↦ by rw [genOUAuxW_def]

/-- First spatial derivative of `genOUAuxW C a`. -/
theorem partialFst_genOUAuxW (C a : ℝ) (p : ℝ × ℝ) :
    partialFst (genOUAuxW C a) p = -a := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 / 2 * Real.log (p.2 + C) - a ^ 2 * p.2 - a * x)
      (-a) p.1 := by
    convert (hasDerivAt_const p.1 (1 / 2 * Real.log (p.2 + C) - a ^ 2 * p.2)).sub
      ((hasDerivAt_id' p.1).const_mul a) using 1; ring
  rw [partialFst_def, show (fun x ↦ genOUAuxW C a (x, p.2)) =
    fun x ↦ 1 / 2 * Real.log (p.2 + C) - a ^ 2 * p.2 - a * x from
    funext fun _ ↦ genOUAuxW_def _ _ _]
  exact h1.deriv

/-- Constant drift `-2 * a` of the Darboux partner FPE (line 223). -/
theorem prepotentialDrift_neg_genOUAuxW (C a : ℝ) (p : ℝ × ℝ) :
    prepotentialDrift (-genOUAuxW C a) p = -2 * a := by
  rw [prepotentialDrift_def, show (-genOUAuxW C a) = fun q ↦ -genOUAuxW C a q from rfl,
    partialFst_neg, partialFst_genOUAuxW]
  ring

/-- `genOUAuxW C a` solves the first generalized Riccati equation `\label{R1}` relative to
`genOUPrepotential (solvableGamma C)` on `genOUOmega C`. -/
theorem isGenRiccatiOneOn_genOUAuxW (C a : ℝ) :
    IsGenRiccatiOneOn (genOUOmega C) (genOUPrepotential (solvableGamma C)) (genOUAuxW C a) := by
  have h13 : (1 : WithTop ℕ∞) ≤ ⊤ := le_top
  have hWt_cd := contDiffOn_genOUAuxW C a
  have hWt_2 : ContDiffOn ℝ (1 + 1) (genOUAuxW C a) (genOUOmega C) := hWt_cd.of_le le_top
  have hψ : IsTimeDepSchrodingerSolOn (genOUOmega C) (-1 : ℝ)
      (prepotentialPotential (genOUPrepotential (solvableGamma C)))
      (fun q ↦ Real.exp (-genOUAuxW C a q)) := by
    refine (isTimeDepSchrodingerSolOn_genOUAuxPsi C a).congrOn (isOpen_genOUOmega C)
      (fun q hq ↦ (prepotentialPotential_genOUPrepotential
        (hasDerivAt_solvableGamma ((mem_genOUOmega_iff C q).mp hq).ne').differentiableAt).symm)
      (fun _ hq ↦ genOUAuxPsi_eq_exp_neg hq)
  exact (isTimeDepSchrodingerSolOn_exp_neg_iff_isGenRiccatiOneOn (isOpen_genOUOmega C)
    (fun p hp ↦ hWt_cd.differentiableAt_snd (isOpen_genOUOmega C) h13 hp)
    (fun p hp ↦ hWt_cd.differentiableAt_fst (isOpen_genOUOmega C) h13 hp)
    (fun p hp ↦ (hWt_2.partialFst (isOpen_genOUOmega C)).differentiableAt_fst
      (isOpen_genOUOmega C) le_rfl hp)).mp hψ

/-- Partner Fokker–Planck expression `P₁(x, t)` in line 227:
`(x + 2 a t) / (4 √π t √t) * exp (- (x + 2 a t)^2 / (4 t))`. -/
noncomputable def genOUP1Paper (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 + 2 * a * p.2) / (4 * Real.sqrt Real.pi * (p.2 * Real.sqrt p.2)) *
    Real.exp (-((p.1 + 2 * a * p.2) ^ 2 / (4 * p.2)))

/-- Definitional unfolding of `genOUP1Paper`. -/
theorem genOUP1Paper_def (a : ℝ) (p : ℝ × ℝ) :
    genOUP1Paper a p =
      (p.1 + 2 * a * p.2) / (4 * Real.sqrt Real.pi * (p.2 * Real.sqrt p.2)) *
        Real.exp (-((p.1 + 2 * a * p.2) ^ 2 / (4 * p.2))) := by rfl

/-- Pointwise evaluation formula for `genOUP1Paper`. -/
@[simp, grind =]
theorem genOUP1Paper_apply (a : ℝ) (p : ℝ × ℝ) :
    genOUP1Paper a p =
      (p.1 + 2 * a * p.2) / (4 * Real.sqrt Real.pi * (p.2 * Real.sqrt p.2)) *
        Real.exp (-((p.1 + 2 * a * p.2) ^ 2 / (4 * p.2))) := by rfl

/-- Fractional-power `t ^ (3 / 2 : ℝ)` form of `genOUP1Paper` for `0 < p.2` (line 227). -/
theorem genOUP1Paper_eq_rpow {a : ℝ} {p : ℝ × ℝ} (ht : 0 < p.2) :
    genOUP1Paper a p =
      (p.1 + 2 * a * p.2) / (4 * Real.sqrt Real.pi * p.2 ^ (3 / 2 : ℝ)) *
        Real.exp (-((p.1 + 2 * a * p.2) ^ 2 / (4 * p.2))) := by
  have hpow : p.2 * Real.sqrt p.2 = p.2 ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' ht.le (by norm_num)]
    norm_num
  rw [genOUP1Paper_def, hpow]

private lemma partialFst_gaussian_slice {t x : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2 / (4 * t))))
      (-(x / (2 * t)) * Real.exp (-(x ^ 2 / (4 * t)))) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / (4 * t))) (-(x / (2 * t))) x := by
    convert ((hasDerivAt_pow 2 x).div_const (4 * t)).neg using 1; field_simp; ring
  convert h1.exp using 1; ring

private lemma partialFst_mul_gaussian_slice {t x : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ y * Real.exp (-(y ^ 2 / (4 * t))))
      ((1 - x ^ 2 / (2 * t)) * Real.exp (-(x ^ 2 / (4 * t)))) x := by
  convert (hasDerivAt_id' x).mul (partialFst_gaussian_slice (t := t) (x := x) ht) using 1
  field_simp; ring

private lemma exp_genOUPrepotential_mul_genOUP0 {C : ℝ} {q : ℝ × ℝ} (hq : q ∈ genOUPosOmega C) :
    Real.exp (genOUPrepotential (solvableGamma C) q) * genOUP0 C q =
      (Real.sqrt (4 * Real.pi * q.2 * (q.2 + C)))⁻¹ * Real.exp (-(q.1 ^ 2 / (4 * q.2))) := by
  rcases (mem_genOUPosOmega_iff C q).mp hq with ⟨ht, htc⟩
  rw [genOUPrepotential_def, solvableGamma_def, genOUP0_def,
    show -1 / (q.2 + C) * q.1 ^ 2 / 4 = -(q.1 ^ 2 / (4 * (q.2 + C))) by field_simp]
  have hexp : -(q.1 ^ 2 / (4 * (q.2 + C))) + -(C * q.1 ^ 2 / (4 * q.2 * (q.2 + C))) =
      -(q.1 ^ 2 / (4 * q.2)) := by field_simp; ring
  rw [mul_left_comm, ← Real.exp_add, hexp]

/-- Exact Darboux partner equality on `genOUPosOmega C`:
`darbouxPartnerFPE (genOUPrepotential (solvableGamma C)) (genOUAuxW C a) (-genOUAuxW C a)`
`(genOUP0 C) p = -genOUP1Paper a p` (line 227, resolving `\sim` to exact `-1` factor). -/
theorem darbouxPartnerFPE_genOU_eq_neg_paper {C a : ℝ} {p : ℝ × ℝ} (hp : p ∈ genOUPosOmega C) :
    darbouxPartnerFPE (genOUPrepotential (solvableGamma C)) (genOUAuxW C a) (-genOUAuxW C a)
        (genOUP0 C) p = -genOUP1Paper a p := by
  rcases (mem_genOUPosOmega_iff C p).mp hp with ⟨ht, htc⟩
  have hcongr : partialFst (fun q ↦ Real.exp (genOUPrepotential (solvableGamma C) q) *
        genOUP0 C q) p =
      partialFst (fun q ↦ (Real.sqrt (4 * Real.pi * q.2 * (q.2 + C)))⁻¹ *
        Real.exp (-(q.1 ^ 2 / (4 * q.2)))) p :=
    partialFst_congrOn (isOpen_genOUPosOmega C) hp fun _ hq ↦ exp_genOUPrepotential_mul_genOUP0 hq
  have hfst : partialFst (fun q ↦ Real.exp (genOUPrepotential (solvableGamma C) q) *
      genOUP0 C q) p =
      (Real.sqrt (4 * Real.pi * p.2 * (p.2 + C)))⁻¹ *
        (-(p.1 / (2 * p.2)) * Real.exp (-(p.1 ^ 2 / (4 * p.2)))) := by
    rw [hcongr, partialFst_def]
    dsimp only
    exact ((partialFst_gaussian_slice (t := p.2) (x := p.1) ht.ne').const_mul _).deriv
  have hexpW : Real.exp (-(-genOUAuxW C a p)) =
      Real.sqrt (p.2 + C) * Real.exp (-a ^ 2 * p.2 - a * p.1) := by
    rw [neg_neg, genOUAuxW_def,
      show 1 / 2 * Real.log (p.2 + C) - a ^ 2 * p.2 - a * p.1 =
        1 / 2 * Real.log (p.2 + C) + (-a ^ 2 * p.2 - a * p.1) by ring,
      Real.exp_add (1 / 2 * Real.log (p.2 + C)) _, exp_half_log_eq_sqrt htc]
  have hsqrt_split : Real.sqrt (4 * Real.pi * p.2 * (p.2 + C)) =
      2 * Real.sqrt Real.pi * Real.sqrt p.2 * Real.sqrt (p.2 + C) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by norm_num), sqrt_four_eq_two]
  have hexp_comb : Real.exp (-a ^ 2 * p.2 - a * p.1) * Real.exp (-(p.1 ^ 2 / (4 * p.2))) =
      Real.exp (-((p.1 + 2 * a * p.2) ^ 2 / (4 * p.2))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hsq1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq2 : Real.sqrt p.2 ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hsq3 : Real.sqrt (p.2 + C) ≠ 0 := (Real.sqrt_pos.mpr htc).ne'
  rw [darbouxPartnerFPE_def, hfst,
    show Real.exp (-(-genOUAuxW C a) p) = Real.exp (-(-genOUAuxW C a p)) by rfl, hexpW,
    exp_genOUPrepotential_mul_genOUP0 hp, partialFst_genOUAuxW, hsqrt_split, genOUP1Paper_def]
  calc Real.sqrt (p.2 + C) * Real.exp (-a ^ 2 * p.2 - a * p.1) *
        ((2 * Real.sqrt Real.pi * Real.sqrt p.2 * Real.sqrt (p.2 + C))⁻¹ *
            (-(p.1 / (2 * p.2)) * Real.exp (-(p.1 ^ 2 / (4 * p.2)))) +
          -a * ((2 * Real.sqrt Real.pi * Real.sqrt p.2 * Real.sqrt (p.2 + C))⁻¹ *
            Real.exp (-(p.1 ^ 2 / (4 * p.2)))))
      = -(p.1 + 2 * a * p.2) / (4 * Real.sqrt Real.pi * (p.2 * Real.sqrt p.2)) *
          (Real.exp (-a ^ 2 * p.2 - a * p.1) * Real.exp (-(p.1 ^ 2 / (4 * p.2)))) := by
        field_simp; ring
    _ = -((p.1 + 2 * a * p.2) / (4 * Real.sqrt Real.pi * (p.2 * Real.sqrt p.2)) *
          Real.exp (-((p.1 + 2 * a * p.2) ^ 2 / (4 * p.2)))) := by
        rw [hexp_comb]; ring

/-- `genOUP1Paper a` solves the constant-drift `-2 * a` Fokker–Planck equation on `{p | 0 < p.2}`
(line 227). -/
theorem isFokkerPlanckSolOn_genOUP1Paper (a : ℝ) :
    IsFokkerPlanckSolOn {p : ℝ × ℝ | 0 < p.2} (fun _ ↦ -2 * a) 1 (genOUP1Paper a) := by
  have hsub : {p : ℝ × ℝ | 0 < p.2} ⊆ genOUPosOmega 1 := fun p hp ↦
    (mem_genOUPosOmega_iff 1 p).mpr ⟨hp, by linarith [show (0 : ℝ) < p.2 from hp]⟩
  have hW0_cd : ContDiffOn ℝ 3 (genOUPrepotential (solvableGamma 1)) (genOUPosOmega 1) :=
    (contDiffOn_genOUPrepotential (contDiffOn_solvableGamma 1 (S := {t : ℝ | 0 < t + 1})
      fun _ ht ↦ ne_of_gt ht) (fun _ hp ↦ ((mem_genOUPosOmega_iff 1 _).mp hp).2)).of_le
      (by norm_num)
  have hWt_cd : ContDiffOn ℝ 3 (genOUAuxW 1 a) (genOUPosOmega 1) :=
    ((contDiffOn_genOUAuxW 1 a).mono (genOUPosOmega_subset_genOUOmega 1)).of_le (by norm_num)
  have hP0_sol : IsFokkerPlanckSolOn (genOUPosOmega 1)
      (prepotentialDrift (genOUPrepotential (solvableGamma 1))) 1 (genOUP0 1) :=
    (isFokkerPlanckSolOn_genOUP0 1).congrOn (isOpen_genOUPosOmega 1) (fun q _ ↦ by
      dsimp only; rw [prepotentialDrift_genOUPrepotential, solvableGamma_def]; ring)
      (fun _ _ ↦ rfl)
  have hpart := isFokkerPlanckSolOn_darbouxPartnerFPE_neg (isOpen_genOUPosOmega 1)
    hW0_cd hWt_cd ((contDiffOn_genOUP0 1).of_le (by norm_num)) hP0_sol
    ((isGenRiccatiOneOn_genOUAuxW 1 a).mono (genOUPosOmega_subset_genOUOmega 1))
  exact ((hpart.smul (-1)).congrOn (isOpen_genOUPosOmega 1)
    (fun q _ ↦ prepotentialDrift_neg_genOUAuxW 1 a q)
    (fun q hq ↦ by rw [darbouxPartnerFPE_genOU_eq_neg_paper hq]; ring)).mono hsub

/-- At `a = 0`, `genOUP1Paper 0` solves the diffusion equation on `{p | 0 < p.2}` (line 229). -/
theorem isDiffusionSolOn_genOUP1Paper_zero :
    isDiffusionSolOn {p : ℝ × ℝ | 0 < p.2} (genOUP1Paper 0) := by
  have hzero : EqOn (fun _ : ℝ × ℝ ↦ (-2 : ℝ) * 0) (0 : ℝ × ℝ → ℝ)
      {p : ℝ × ℝ | 0 < p.2} := fun _ _ ↦ by simp
  have h := (isFokkerPlanckSolOn_genOUP1Paper 0).congrOn
    (isOpen_lt continuous_const continuous_snd) hzero (fun _ _ ↦ rfl)
  exact (isFokkerPlanckSolOn_zero_iff_isDiffusionSolOn {p : ℝ × ℝ | 0 < p.2}
    (genOUP1Paper 0)).mp h

/-- Non-triviality and sign-change witness for `genOUP1Paper a` on `genOUPosOmega C`: for every
`C, a : ℝ`, `genOUP1Paper a` takes both strictly positive and strictly negative values on
`genOUPosOmega C` (witnessing lines 167 and 424). -/
theorem genOUP1Paper_sign_change_witness (C a : ℝ) :
    (∃ p ∈ genOUPosOmega C, 0 < genOUP1Paper a p) ∧
      (∃ p ∈ genOUPosOmega C, genOUP1Paper a p < 0) := by
  let t : ℝ := max 1 (1 - C)
  have ht : 0 < t := lt_of_lt_of_le one_pos (le_max_left 1 (1 - C))
  have htc : 0 < t + C := by linarith [le_max_right 1 (1 - C)]
  refine ⟨⟨(1 - 2 * a * t, t), (mem_genOUPosOmega_iff C _).mpr ⟨ht, htc⟩, ?_⟩,
      ⟨(-1 - 2 * a * t, t), (mem_genOUPosOmega_iff C _).mpr ⟨ht, htc⟩, ?_⟩⟩
  · rw [genOUP1Paper_def, show (1 - 2 * a * t) + 2 * a * t = 1 by ring]; positivity
  · rw [genOUP1Paper_def, show (-1 - 2 * a * t) + 2 * a * t = -1 by ring]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) (by positivity))
      (Real.exp_pos _)

end GeneralizedOUDarbouxI

/-! ### 4. Section IV.C — Generalized Uhlenbeck–Ornstein II (lines 312–324) -/

section GeneralizedOUHierarchy

/-- Iterated SUSY prepotential `W_k(x, t) = -(x^2 / (4 (t + C))) - k log (t + C)` for the
solvable generalized Ornstein–Uhlenbeck hierarchy (Section IV.B–C, lines 306 and 314–316). -/
noncomputable def genOUStepW (C : ℝ) (k : ℕ) (p : ℝ × ℝ) : ℝ :=
  genOUPrepotential (solvableGamma C) p - (k : ℝ) * Real.log (p.2 + C)

/-- Definitional unfolding of `genOUStepW`. -/
theorem genOUStepW_def (C : ℝ) (k : ℕ) (p : ℝ × ℝ) :
    genOUStepW C k p = genOUPrepotential (solvableGamma C) p - (k : ℝ) * Real.log (p.2 + C) := by
  rfl

/-- Pointwise evaluation formula for `genOUStepW`. -/
@[simp, grind =]
theorem genOUStepW_apply (C : ℝ) (k : ℕ) (p : ℝ × ℝ) :
    genOUStepW C k p = genOUPrepotential (solvableGamma C) p - (k : ℝ) * Real.log (p.2 + C) := by
  rfl

/-- At `k = 0`, `genOUStepW C 0` reduces to `genOUPrepotential (solvableGamma C)`. -/
theorem genOUStepW_zero (C : ℝ) (p : ℝ × ℝ) :
    genOUStepW C 0 p = genOUPrepotential (solvableGamma C) p := by simp

/-- First spatial derivative of `genOUStepW C k`. -/
theorem partialFst_genOUStepW (C : ℝ) (k : ℕ) (p : ℝ × ℝ) :
    partialFst (genOUStepW C k) p = -(p.1 / (2 * (p.2 + C))) := by
  have hW : DifferentiableAt ℝ (fun x ↦ genOUPrepotential (solvableGamma C) (x, p.2)) p.1 := by
    simp only [genOUPrepotential_def]
    exact ((differentiableAt_pow 2).const_mul (solvableGamma C p.2)).div_const 4
  rw [partialFst_def, show (fun x ↦ genOUStepW C k (x, p.2)) =
      fun x ↦ genOUPrepotential (solvableGamma C) (x, p.2) - (k : ℝ) * Real.log (p.2 + C) from
      funext fun _ ↦ genOUStepW_def _ _ _,
    hW.hasDerivAt.sub_const _ |>.deriv, ← partialFst_def,
    partialFst_genOUPrepotential, solvableGamma_def]
  simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- Second spatial derivative of `genOUStepW C k`. -/
theorem partialFst_partialFst_genOUStepW (C : ℝ) (k : ℕ) (p : ℝ × ℝ) :
    partialFst (partialFst (genOUStepW C k)) p = -(1 / (2 * (p.2 + C))) := by
  rw [show partialFst (genOUStepW C k) = fun q ↦ -(q.1 / (2 * (q.2 + C))) from
    funext (partialFst_genOUStepW C k), partialFst_def]
  exact (((hasDerivAt_id' p.1).div_const (2 * (p.2 + C))).neg).deriv

/-- Every `genOUStepW C k` induces the same drift `x / (t + C)` (line 314). -/
theorem prepotentialDrift_genOUStepW (C : ℝ) (k : ℕ) (p : ℝ × ℝ) :
    prepotentialDrift (genOUStepW C k) p = p.1 / (p.2 + C) := by
  rw [prepotentialDrift_def, partialFst_genOUStepW]
  simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- Smoothness of `genOUStepW C k` on `genOUOmega C`. -/
theorem contDiffOn_genOUStepW (C : ℝ) (k : ℕ) :
    ContDiffOn ℝ ⊤ (genOUStepW C k) (genOUOmega C) := by
  have hpos : ∀ p ∈ genOUOmega C, p.2 + C ≠ 0 := fun p hp ↦ ((mem_genOUOmega_iff C p).mp hp).ne'
  have hW0 : ContDiffOn ℝ ⊤ (genOUPrepotential (solvableGamma C)) (genOUOmega C) :=
    contDiffOn_genOUPrepotential
      (contDiffOn_solvableGamma C (S := {t : ℝ | 0 < t + C}) fun _ ht ↦ ne_of_gt ht)
      (fun p hp ↦ (mem_genOUOmega_iff C p).mp hp)
  have hlog : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.log (p.2 + C)) (genOUOmega C) :=
    (contDiffOn_snd.add contDiffOn_const).log hpos
  exact (hW0.sub (contDiffOn_const.mul hlog)).congr fun _ _ ↦ by rw [genOUStepW_def]

/-- Time derivative of `genOUStepW C k` on `genOUOmega C`. -/
theorem partialSnd_genOUStepW {C : ℝ} (k : ℕ) {p : ℝ × ℝ} (hp : p ∈ genOUOmega C) :
    partialSnd (genOUStepW C k) p =
      p.1 ^ 2 / (4 * (p.2 + C) ^ 2) - (k : ℝ) / (p.2 + C) := by
  have htc : 0 < p.2 + C := (mem_genOUOmega_iff C p).mp hp
  have hW0 : HasDerivAt (fun t : ℝ ↦ solvableGamma C t * p.1 ^ 2 / 4)
      (1 / (p.2 + C) ^ 2 * p.1 ^ 2 / 4) p.2 :=
    ((hasDerivAt_solvableGamma htc.ne').mul_const (p.1 ^ 2)).div_const 4
  have hlog : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * Real.log (t + C))
      ((k : ℝ) * (1 / (p.2 + C))) p.2 :=
    (((hasDerivAt_id' p.2).add_const C).log htc.ne').const_mul (k : ℝ)
  have hsub : HasDerivAt (fun t : ℝ ↦ solvableGamma C t * p.1 ^ 2 / 4 - (k : ℝ) * Real.log (t + C))
      (1 / (p.2 + C) ^ 2 * p.1 ^ 2 / 4 - (k : ℝ) * (1 / (p.2 + C))) p.2 := hW0.sub hlog
  rw [partialSnd_def, show (fun t ↦ genOUStepW C k (p.1, t)) =
      fun t ↦ solvableGamma C t * p.1 ^ 2 / 4 - (k : ℝ) * Real.log (t + C) from
      funext fun _ ↦ by rw [genOUStepW_def, genOUPrepotential_def], hsub.deriv]
  field_simp

/-- The step pair `(genOUStepW C k, -genOUStepW C (k + 1))` solves the first generalized
Riccati equation `\label{R1}` on `genOUOmega C`. -/
theorem isGenRiccatiOneOn_genOUStepW (C : ℝ) (k : ℕ) :
    IsGenRiccatiOneOn (genOUOmega C) (genOUStepW C k) (-genOUStepW C (k + 1)) := by
  rw [isGenRiccatiOneOn_iff]
  intro p hp
  have htc : p.2 + C ≠ 0 := ((mem_genOUOmega_iff C p).mp hp).ne'
  have hneg_fst : partialFst (-genOUStepW C (k + 1)) p = p.1 / (2 * (p.2 + C)) := by
    rw [show (-genOUStepW C (k + 1)) = fun q ↦ -genOUStepW C (k + 1) q from rfl,
      partialFst_neg, partialFst_genOUStepW]; ring
  have hneg_fst2 : partialFst (partialFst (-genOUStepW C (k + 1))) p = 1 / (2 * (p.2 + C)) := by
    rw [show (-genOUStepW C (k + 1)) = fun q ↦ -genOUStepW C (k + 1) q from rfl,
      show partialFst (fun q ↦ -genOUStepW C (k + 1) q) =
          fun q ↦ -partialFst (genOUStepW C (k + 1)) q from funext fun q ↦ partialFst_neg _ q,
      partialFst_neg, partialFst_partialFst_genOUStepW]; ring
  have hneg_snd : partialSnd (-genOUStepW C (k + 1)) p =
      -(p.1 ^ 2 / (4 * (p.2 + C) ^ 2) - ((k + 1 : ℕ) : ℝ) / (p.2 + C)) := by
    rw [show (-genOUStepW C (k + 1)) = fun q ↦ -genOUStepW C (k + 1) q from rfl,
      partialSnd_neg, partialSnd_genOUStepW (k + 1) hp]
  rw [partialFst_genOUStepW, partialFst_partialFst_genOUStepW, partialSnd_genOUStepW k hp,
    hneg_fst, hneg_fst2, hneg_snd]
  push_cast; field_simp; ring

/-- Recursive SUSY hierarchy `P_k` for the solvable generalized Ornstein–Uhlenbeck process
(Section IV.C, lines 316–324). -/
noncomputable def genOUHierarchyRec (C : ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => genOUP0 C
  | k + 1 =>
    darbouxPartnerFPE (genOUStepW C k) (-genOUStepW C (k + 1)) (genOUStepW C (k + 1))
      (genOUHierarchyRec C k)

/-- Base case `genOUHierarchyRec C 0 = genOUP0 C`. -/
@[simp, grind =]
theorem genOUHierarchyRec_zero (C : ℝ) : genOUHierarchyRec C 0 = genOUP0 C := by rfl

/-- Inductive step of `genOUHierarchyRec`. -/
@[simp, grind =]
theorem genOUHierarchyRec_succ (C : ℝ) (k : ℕ) :
    genOUHierarchyRec C (k + 1) =
      darbouxPartnerFPE (genOUStepW C k) (-genOUStepW C (k + 1)) (genOUStepW C (k + 1))
        (genOUHierarchyRec C k) := by rfl

/-- Smoothness of `genOUHierarchyRec C k` on `genOUPosOmega C` for every `k : ℕ`. -/
theorem contDiffOn_genOUHierarchyRec (C : ℝ) :
    ∀ k : ℕ, ContDiffOn ℝ ⊤ (genOUHierarchyRec C k) (genOUPosOmega C)
  | 0 => by rw [genOUHierarchyRec_zero]; exact contDiffOn_genOUP0 C
  | k + 1 => by
    rw [genOUHierarchyRec_succ]
    have htop : (⊤ : WithTop ℕ∞) + 1 = ⊤ := rfl
    have hW1 : ContDiffOn ℝ ⊤ (genOUStepW C (k + 1)) (genOUPosOmega C) :=
      (contDiffOn_genOUStepW C (k + 1)).mono (genOUPosOmega_subset_genOUOmega C)
    exact contDiffOn_darbouxPartnerFPE (isOpen_genOUPosOmega C)
      (by rw [htop]; exact (contDiffOn_genOUStepW C k).mono (genOUPosOmega_subset_genOUOmega C))
      (by rw [htop]; exact hW1.neg)
      hW1
      (by rw [htop]; exact contDiffOn_genOUHierarchyRec C k)

/-- Every member `genOUHierarchyRec C k` solves the same generalized Ornstein–Uhlenbeck
Fokker–Planck equation with drift `x / (t + C)` on `genOUPosOmega C` (line 314). -/
theorem isFokkerPlanckSolOn_genOUHierarchyRec (C : ℝ) :
    ∀ k : ℕ, IsFokkerPlanckSolOn (genOUPosOmega C) (fun q ↦ q.1 / (q.2 + C)) 1
      (genOUHierarchyRec C k)
  | 0 => by rw [genOUHierarchyRec_zero]; exact isFokkerPlanckSolOn_genOUP0 C
  | k + 1 => by
    rw [genOUHierarchyRec_succ]
    have h13 : (1 : WithTop ℕ∞) ≤ 3 := by norm_num
    have hW1_cd : ContDiffOn ℝ 3 (genOUStepW C (k + 1)) (genOUPosOmega C) :=
      ((contDiffOn_genOUStepW C (k + 1)).mono (genOUPosOmega_subset_genOUOmega C)).of_le le_top
    have hW1_2 : ContDiffOn ℝ (2 + 1) (genOUStepW C (k + 1)) (genOUPosOmega C) := by
      convert hW1_cd using 2; norm_num
    have hR2 : IsGenRiccatiTwoOn (genOUPosOmega C) (-genOUStepW C (k + 1))
        (genOUStepW C (k + 1)) := by
      have h := isGenRiccatiTwoOn_neg (genOUPosOmega C) (-genOUStepW C (k + 1))
      rwa [neg_neg] at h
    have hstep := isFokkerPlanckSolOn_darbouxPartnerFPE (isOpen_genOUPosOmega C)
      (((contDiffOn_genOUStepW C k).mono (genOUPosOmega_subset_genOUOmega C)).of_le le_top)
      hW1_cd.neg ((contDiffOn_genOUHierarchyRec C k).of_le le_top)
      (fun p hp ↦ hW1_cd.differentiableAt_snd (isOpen_genOUPosOmega C) h13 hp)
      (fun p hp ↦ hW1_cd.differentiableAt_fst (isOpen_genOUPosOmega C) h13 hp)
      (fun p hp ↦ (hW1_2.partialFst (isOpen_genOUPosOmega C)).differentiableAt_fst
        (isOpen_genOUPosOmega C) (by norm_num) hp)
      ((isFokkerPlanckSolOn_genOUHierarchyRec C k).congrOn (isOpen_genOUPosOmega C)
        (fun q _ ↦ (prepotentialDrift_genOUStepW C k q).symm) (fun _ _ ↦ rfl))
      ((isGenRiccatiOneOn_genOUStepW C k).mono (genOUPosOmega_subset_genOUOmega C))
      hR2
    exact hstep.congrOn (isOpen_genOUPosOmega C)
      (fun q _ ↦ prepotentialDrift_genOUStepW C (k + 1) q) (fun _ _ ↦ rfl)

/-- First hierarchy partner `P₁(x, t)` in line 319:
`(C x / (4 t √(π t (t + C)))) * exp (- C x^2 / (4 t (t + C)))`. -/
noncomputable def genOUHierarchyPaper1 (C : ℝ) (p : ℝ × ℝ) : ℝ :=
  C * p.1 / (4 * p.2 * Real.sqrt (Real.pi * p.2 * (p.2 + C))) *
    Real.exp (-(C * p.1 ^ 2 / (4 * p.2 * (p.2 + C))))

/-- Definitional unfolding of `genOUHierarchyPaper1`. -/
theorem genOUHierarchyPaper1_def (C : ℝ) (p : ℝ × ℝ) :
    genOUHierarchyPaper1 C p =
      C * p.1 / (4 * p.2 * Real.sqrt (Real.pi * p.2 * (p.2 + C))) *
        Real.exp (-(C * p.1 ^ 2 / (4 * p.2 * (p.2 + C)))) := by rfl

/-- Pointwise evaluation formula for `genOUHierarchyPaper1`. -/
@[simp, grind =]
theorem genOUHierarchyPaper1_apply (C : ℝ) (p : ℝ × ℝ) :
    genOUHierarchyPaper1 C p =
      C * p.1 / (4 * p.2 * Real.sqrt (Real.pi * p.2 * (p.2 + C))) *
        Real.exp (-(C * p.1 ^ 2 / (4 * p.2 * (p.2 + C)))) := by rfl

/-- Second hierarchy partner `P₂(x, t)` in line 323:
`(C (C x^2 - 2 C t - 2 t^2) / (8 t^2 √(π t (t + C)))) * exp (- C x^2 / (4 t (t + C)))`. -/
noncomputable def genOUHierarchyPaper2 (C : ℝ) (p : ℝ × ℝ) : ℝ :=
  C * (C * p.1 ^ 2 - 2 * C * p.2 - 2 * p.2 ^ 2) /
      (8 * p.2 ^ 2 * Real.sqrt (Real.pi * p.2 * (p.2 + C))) *
    Real.exp (-(C * p.1 ^ 2 / (4 * p.2 * (p.2 + C))))

/-- Definitional unfolding of `genOUHierarchyPaper2`. -/
theorem genOUHierarchyPaper2_def (C : ℝ) (p : ℝ × ℝ) :
    genOUHierarchyPaper2 C p =
      C * (C * p.1 ^ 2 - 2 * C * p.2 - 2 * p.2 ^ 2) /
          (8 * p.2 ^ 2 * Real.sqrt (Real.pi * p.2 * (p.2 + C))) *
        Real.exp (-(C * p.1 ^ 2 / (4 * p.2 * (p.2 + C)))) := by rfl

/-- Pointwise evaluation formula for `genOUHierarchyPaper2`. -/
@[simp, grind =]
theorem genOUHierarchyPaper2_apply (C : ℝ) (p : ℝ × ℝ) :
    genOUHierarchyPaper2 C p =
      C * (C * p.1 ^ 2 - 2 * C * p.2 - 2 * p.2 ^ 2) /
          (8 * p.2 ^ 2 * Real.sqrt (Real.pi * p.2 * (p.2 + C))) *
        Real.exp (-(C * p.1 ^ 2 / (4 * p.2 * (p.2 + C)))) := by rfl

private lemma exp_neg_genOUStepW_eq {C : ℝ} {k : ℕ} {p : ℝ × ℝ} (htc : 0 < p.2 + C) :
    Real.exp (-genOUStepW C k p) =
      (p.2 + C) ^ k * Real.exp (p.1 ^ 2 / (4 * (p.2 + C))) := by
  have htc0 : p.2 + C ≠ 0 := htc.ne'
  rw [genOUStepW_def, genOUPrepotential_def, solvableGamma_def,
    show -(-1 / (p.2 + C) * p.1 ^ 2 / 4 - (k : ℝ) * Real.log (p.2 + C)) =
      (k : ℝ) * Real.log (p.2 + C) + p.1 ^ 2 / (4 * (p.2 + C)) by field_simp; ring,
    Real.exp_add ((k : ℝ) * Real.log (p.2 + C)) _, mul_comm (k : ℝ) (Real.log (p.2 + C)),
    ← Real.rpow_def_of_pos htc, Real.rpow_natCast]

private lemma sqrt_four_mul_pi_t_tc {t C : ℝ} :
    Real.sqrt (4 * Real.pi * t * (t + C)) = 2 * Real.sqrt (Real.pi * t * (t + C)) := by
  rw [show 4 * Real.pi * t * (t + C) = 4 * (Real.pi * t * (t + C)) by ring,
    Real.sqrt_mul (by norm_num), sqrt_four_eq_two]

/-- Exact match at `k = 1` on `genOUPosOmega C`:
`genOUHierarchyRec C 1 p = -genOUHierarchyPaper1 C p` (line 319, `-1` proportionality factor). -/
theorem genOUHierarchyRec_one_eq {C : ℝ} {p : ℝ × ℝ} (hp : p ∈ genOUPosOmega C) :
    genOUHierarchyRec C 1 p = -genOUHierarchyPaper1 C p := by
  rcases (mem_genOUPosOmega_iff C p).mp hp with ⟨ht, htc⟩
  have hcongr : partialFst (fun q ↦ Real.exp (genOUStepW C 0 q) * genOUP0 C q) p =
      partialFst (fun q ↦ (Real.sqrt (4 * Real.pi * q.2 * (q.2 + C)))⁻¹ *
        Real.exp (-(q.1 ^ 2 / (4 * q.2)))) p :=
    partialFst_congrOn (isOpen_genOUPosOmega C) hp fun _ hq ↦ by
      rw [genOUStepW_zero]; exact exp_genOUPrepotential_mul_genOUP0 hq
  have hfst : partialFst (fun q ↦ Real.exp (genOUStepW C 0 q) * genOUP0 C q) p =
      (Real.sqrt (4 * Real.pi * p.2 * (p.2 + C)))⁻¹ *
        (-(p.1 / (2 * p.2)) * Real.exp (-(p.1 ^ 2 / (4 * p.2)))) := by
    rw [hcongr, partialFst_def]
    dsimp only
    exact ((partialFst_gaussian_slice (t := p.2) (x := p.1) ht.ne').const_mul _).deriv
  have hmul_p : Real.exp (genOUStepW C 0 p) * genOUP0 C p =
      (Real.sqrt (4 * Real.pi * p.2 * (p.2 + C)))⁻¹ * Real.exp (-(p.1 ^ 2 / (4 * p.2))) := by
    rw [genOUStepW_zero]; exact exp_genOUPrepotential_mul_genOUP0 hp
  have hneg_fst : partialFst (-genOUStepW C 1) p = p.1 / (2 * (p.2 + C)) := by
    rw [show (-genOUStepW C 1) = fun q ↦ -genOUStepW C 1 q from rfl,
      partialFst_neg, partialFst_genOUStepW]; ring
  have hexp_comb : Real.exp (p.1 ^ 2 / (4 * (p.2 + C))) * Real.exp (-(p.1 ^ 2 / (4 * p.2))) =
      Real.exp (-(C * p.1 ^ 2 / (4 * p.2 * (p.2 + C)))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hsq : Real.sqrt (Real.pi * p.2 * (p.2 + C)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [genOUHierarchyRec_succ, genOUHierarchyRec_zero, darbouxPartnerFPE_def,
    hfst, hmul_p, hneg_fst, exp_neg_genOUStepW_eq (k := 1) htc, pow_one,
    sqrt_four_mul_pi_t_tc, genOUHierarchyPaper1_def]
  calc (p.2 + C) * Real.exp (p.1 ^ 2 / (4 * (p.2 + C))) *
        ((2 * Real.sqrt (Real.pi * p.2 * (p.2 + C)))⁻¹ *
            (-(p.1 / (2 * p.2)) * Real.exp (-(p.1 ^ 2 / (4 * p.2)))) +
          p.1 / (2 * (p.2 + C)) * ((2 * Real.sqrt (Real.pi * p.2 * (p.2 + C)))⁻¹ *
            Real.exp (-(p.1 ^ 2 / (4 * p.2)))))
      = -(C * p.1 / (4 * p.2 * Real.sqrt (Real.pi * p.2 * (p.2 + C)))) *
          (Real.exp (p.1 ^ 2 / (4 * (p.2 + C))) * Real.exp (-(p.1 ^ 2 / (4 * p.2)))) := by
        field_simp; ring
    _ = -(C * p.1 / (4 * p.2 * Real.sqrt (Real.pi * p.2 * (p.2 + C))) *
          Real.exp (-(C * p.1 ^ 2 / (4 * p.2 * (p.2 + C))))) := by
        rw [hexp_comb]; ring

private lemma exp_genOUStepW_one_mul_rec_one {C : ℝ} {q : ℝ × ℝ} (hq : q ∈ genOUPosOmega C) :
    Real.exp (genOUStepW C 1 q) * genOUHierarchyRec C 1 q =
      -(C / (4 * q.2 * (q.2 + C) * Real.sqrt (Real.pi * q.2 * (q.2 + C)))) *
        (q.1 * Real.exp (-(q.1 ^ 2 / (4 * q.2)))) := by
  rcases (mem_genOUPosOmega_iff C q).mp hq with ⟨ht, htc⟩
  have hqtc : q.2 + C ≠ 0 := htc.ne'
  rw [genOUHierarchyRec_one_eq hq, genOUHierarchyPaper1_def, genOUStepW_def,
    genOUPrepotential_def, solvableGamma_def,
    show -1 / (q.2 + C) * q.1 ^ 2 / 4 - ((1 : ℕ) : ℝ) * Real.log (q.2 + C) =
      -Real.log (q.2 + C) + -(q.1 ^ 2 / (4 * (q.2 + C))) by field_simp; ring,
    Real.exp_add (-Real.log (q.2 + C)) _, Real.exp_neg, Real.exp_log htc]
  have hcomb : Real.exp (-(q.1 ^ 2 / (4 * (q.2 + C)))) *
      Real.exp (-(C * q.1 ^ 2 / (4 * q.2 * (q.2 + C)))) =
      Real.exp (-(q.1 ^ 2 / (4 * q.2))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  calc (q.2 + C)⁻¹ * Real.exp (-(q.1 ^ 2 / (4 * (q.2 + C)))) *
        -(C * q.1 / (4 * q.2 * Real.sqrt (Real.pi * q.2 * (q.2 + C))) *
          Real.exp (-(C * q.1 ^ 2 / (4 * q.2 * (q.2 + C)))))
      = -(C * q.1 / (4 * q.2 * (q.2 + C) * Real.sqrt (Real.pi * q.2 * (q.2 + C)))) *
          (Real.exp (-(q.1 ^ 2 / (4 * (q.2 + C)))) *
            Real.exp (-(C * q.1 ^ 2 / (4 * q.2 * (q.2 + C))))) := by
        field_simp
    _ = -(C / (4 * q.2 * (q.2 + C) * Real.sqrt (Real.pi * q.2 * (q.2 + C)))) *
          (q.1 * Real.exp (-(q.1 ^ 2 / (4 * q.2)))) := by
        rw [hcomb]; ring

/-- Exact match at `k = 2` on `genOUPosOmega C`:
`genOUHierarchyRec C 2 p = genOUHierarchyPaper2 C p` (line 323, `+1` proportionality factor). -/
theorem genOUHierarchyRec_two_eq {C : ℝ} {p : ℝ × ℝ} (hp : p ∈ genOUPosOmega C) :
    genOUHierarchyRec C 2 p = genOUHierarchyPaper2 C p := by
  rcases (mem_genOUPosOmega_iff C p).mp hp with ⟨ht, htc⟩
  have hcongr : partialFst (fun q ↦ Real.exp (genOUStepW C 1 q) * genOUHierarchyRec C 1 q) p =
      partialFst (fun q ↦
        -(C / (4 * q.2 * (q.2 + C) * Real.sqrt (Real.pi * q.2 * (q.2 + C)))) *
          (q.1 * Real.exp (-(q.1 ^ 2 / (4 * q.2))))) p :=
    partialFst_congrOn (isOpen_genOUPosOmega C) hp fun _ hq ↦ exp_genOUStepW_one_mul_rec_one hq
  have hfst : partialFst (fun q ↦ Real.exp (genOUStepW C 1 q) * genOUHierarchyRec C 1 q) p =
      -(C / (4 * p.2 * (p.2 + C) * Real.sqrt (Real.pi * p.2 * (p.2 + C)))) *
        ((1 - p.1 ^ 2 / (2 * p.2)) * Real.exp (-(p.1 ^ 2 / (4 * p.2)))) := by
    rw [hcongr, partialFst_def]
    dsimp only
    exact ((partialFst_mul_gaussian_slice (t := p.2) (x := p.1) ht.ne').const_mul _).deriv
  have hneg_fst : partialFst (-genOUStepW C 2) p = p.1 / (2 * (p.2 + C)) := by
    rw [show (-genOUStepW C 2) = fun q ↦ -genOUStepW C 2 q from rfl,
      partialFst_neg, partialFst_genOUStepW]; ring
  have hexp_comb : Real.exp (p.1 ^ 2 / (4 * (p.2 + C))) * Real.exp (-(p.1 ^ 2 / (4 * p.2))) =
      Real.exp (-(C * p.1 ^ 2 / (4 * p.2 * (p.2 + C)))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hsq : Real.sqrt (Real.pi * p.2 * (p.2 + C)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have htc0 : p.2 + C ≠ 0 := htc.ne'
  rw [genOUHierarchyRec_succ, darbouxPartnerFPE_def, hfst, exp_genOUStepW_one_mul_rec_one hp,
    hneg_fst, exp_neg_genOUStepW_eq (k := 2) htc, genOUHierarchyPaper2_def]
  calc (p.2 + C) ^ 2 * Real.exp (p.1 ^ 2 / (4 * (p.2 + C))) *
        (-(C / (4 * p.2 * (p.2 + C) * Real.sqrt (Real.pi * p.2 * (p.2 + C)))) *
            ((1 - p.1 ^ 2 / (2 * p.2)) * Real.exp (-(p.1 ^ 2 / (4 * p.2)))) +
          p.1 / (2 * (p.2 + C)) *
            (-(C / (4 * p.2 * (p.2 + C) * Real.sqrt (Real.pi * p.2 * (p.2 + C)))) *
              (p.1 * Real.exp (-(p.1 ^ 2 / (4 * p.2))))))
      = C * (C * p.1 ^ 2 - 2 * C * p.2 - 2 * p.2 ^ 2) /
            (8 * p.2 ^ 2 * Real.sqrt (Real.pi * p.2 * (p.2 + C))) *
          (Real.exp (p.1 ^ 2 / (4 * (p.2 + C))) * Real.exp (-(p.1 ^ 2 / (4 * p.2)))) := by
        field_simp; ring
    _ = C * (C * p.1 ^ 2 - 2 * C * p.2 - 2 * p.2 ^ 2) /
            (8 * p.2 ^ 2 * Real.sqrt (Real.pi * p.2 * (p.2 + C))) *
          Real.exp (-(C * p.1 ^ 2 / (4 * p.2 * (p.2 + C)))) := by
        rw [hexp_comb]

/-- `genOUHierarchyPaper1 C` solves the generalized OU Fokker–Planck equation on
`genOUPosOmega C` (line 319). -/
theorem isFokkerPlanckSolOn_genOUHierarchyPaper1 (C : ℝ) :
    IsFokkerPlanckSolOn (genOUPosOmega C) (fun q ↦ q.1 / (q.2 + C)) 1
      (genOUHierarchyPaper1 C) := by
  have h := (isFokkerPlanckSolOn_genOUHierarchyRec C 1).smul (-1)
  exact h.congrOn (isOpen_genOUPosOmega C) (fun _ _ ↦ rfl) fun q hq ↦ by
    dsimp only; rw [genOUHierarchyRec_one_eq hq]; ring

/-- `genOUHierarchyPaper2 C` solves the generalized OU Fokker–Planck equation on
`genOUPosOmega C` (line 323). -/
theorem isFokkerPlanckSolOn_genOUHierarchyPaper2 (C : ℝ) :
    IsFokkerPlanckSolOn (genOUPosOmega C) (fun q ↦ q.1 / (q.2 + C)) 1
      (genOUHierarchyPaper2 C) :=
  (isFokkerPlanckSolOn_genOUHierarchyRec C 2).congrOn (isOpen_genOUPosOmega C)
    (fun _ _ ↦ rfl) fun _ hq ↦ genOUHierarchyRec_two_eq hq

/-- Concrete non-vanishing witness for the generalized OU hierarchy at `C = 1`:
`(1, 1)`, `(3, 1)`, and `(-1, 1)` lie in `genOUPosOmega 1`, `genOUP0 1`, `genOUHierarchyPaper1 1`,
and `genOUHierarchyPaper2 1` all solve the FPE on `genOUPosOmega 1`, `genOUP0 1` integrates to `1`,
and the hierarchy members are nonzero (with sign changes) at these concrete points. -/
theorem genOUHierarchy_one_witness :
    IsFokkerPlanckSolOn (genOUPosOmega 1) (fun q ↦ q.1 / (q.2 + 1)) 1 (genOUP0 1) ∧
      IsFokkerPlanckSolOn (genOUPosOmega 1) (fun q ↦ q.1 / (q.2 + 1)) 1
        (genOUHierarchyPaper1 1) ∧
      IsFokkerPlanckSolOn (genOUPosOmega 1) (fun q ↦ q.1 / (q.2 + 1)) 1
        (genOUHierarchyPaper2 1) ∧
      (1, 1) ∈ genOUPosOmega 1 ∧
      0 < genOUP0 1 (1, 1) ∧
      0 < genOUHierarchyPaper1 1 (1, 1) ∧
      genOUHierarchyPaper1 1 (-1, 1) < 0 ∧
      genOUHierarchyPaper2 1 (1, 1) < 0 ∧
      0 < genOUHierarchyPaper2 1 (3, 1) ∧
      ∫ x : ℝ, genOUP0 1 (x, 1) = 1 := by
  have hp11 : ((1 : ℝ), (1 : ℝ)) ∈ genOUPosOmega 1 := by
    rw [mem_genOUPosOmega_iff]; norm_num
  refine ⟨isFokkerPlanckSolOn_genOUP0 1, isFokkerPlanckSolOn_genOUHierarchyPaper1 1,
    isFokkerPlanckSolOn_genOUHierarchyPaper2 1, hp11, genOUP0_pos hp11, ?_, ?_, ?_, ?_, ?_⟩
  · rw [genOUHierarchyPaper1_def]; positivity
  · rw [genOUHierarchyPaper1_def]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) (by positivity))
      (Real.exp_pos _)
  · rw [genOUHierarchyPaper2_def]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) (by positivity))
      (Real.exp_pos _)
  · rw [genOUHierarchyPaper2_def]
    exact mul_pos (div_pos (by norm_num) (by positivity)) (Real.exp_pos _)
  · rw [integral_genOUP0 one_pos one_pos, Real.sqrt_one, inv_one]

end GeneralizedOUHierarchy

end Papers.arxiv_2109_03854
