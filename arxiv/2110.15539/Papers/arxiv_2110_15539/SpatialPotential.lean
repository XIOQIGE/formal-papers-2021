module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Hansol Park, Seoyeon Yang,
   "Relaxation dynamics of SIR-flocks with random epidemic states", arXiv:2110.15539 (v1),
   https://arxiv.org/abs/2110.15539. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import «Papers».arxiv_2110_15539.Distances
public import «Papers».arxiv_2110_15539.EpidemicRelaxation

import PaperLib.Analysis.GradientFlow.PerturbedAnalytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.Gradient

/-!
# Perturbed Analytic Gradient Flow and Asymptotic SIR-Flock Potential

Formalizes Proposition 6.1 (`\label{P4.9}`, `\eqref{F-1}`), the unified real-analytic pair and
ensemble potentials (`pairPotential`, `flockPotential`) covering Cases A, B, and C of Section 6
(`SIR.tex` lines 1167–1252) of Ha, Park, and Yang (`arXiv:2110.15539v1`), their exact gradient
identity and infection-forcing perturbation bound, and asymptotic spatial convergence from uniform
distance bounds and exponential infection decay (`spatial_relaxation_of_bounds_and_exp_decay`).

## Main declarations

- `Papers.arxiv_2110_15539.proposition_6_1`
- `Papers.arxiv_2110_15539.pairPotential`,
  `Papers.arxiv_2110_15539.analyticAt_pairPotential`,
  `Papers.arxiv_2110_15539.hasDerivAt_pairPotential`
- `Papers.arxiv_2110_15539.flockSpaceIsometry`, `Papers.arxiv_2110_15539.flockSpaceCLE`,
  `Papers.arxiv_2110_15539.particleProj`, `Papers.arxiv_2110_15539.noncollisionalSet`
- `Papers.arxiv_2110_15539.flockPotential`, `Papers.arxiv_2110_15539.asympPosDeriv`,
  `Papers.arxiv_2110_15539.analyticOnNhd_flockPotential`,
  `Papers.arxiv_2110_15539.neg_gradient_flockPotential_eq`,
  `Papers.arxiv_2110_15539.particleProj_neg_gradient_flockPotential`,
  `Papers.arxiv_2110_15539.norm_posDeriv_sub_asympPosDeriv_le`
- `Papers.arxiv_2110_15539.spatial_relaxation_of_bounds_and_exp_decay_equilibrium`,
  `Papers.arxiv_2110_15539.spatial_relaxation_of_bounds_and_exp_decay`
-/

public section

namespace Papers.arxiv_2110_15539

open Filter InnerProductSpace Set Topology
open scoped BigOperators Gradient NNReal RealInnerProductSpace

/-! ### Proposition 6.1: Convergence of Exponentially Perturbed Analytic Gradient Systems -/

/-- **Proposition 6.1 (`\label{P4.9}`, `\eqref{F-1}`)**: if `x : ℝ → EuclideanSpace ℝ ι` is a
continuous trajectory on `[0, ∞)` contained in a compact set `K` on which `V` is real-analytic,
satisfies `x'(t) = -gradient V (x t) + f t` for `t > 0` with `‖f t‖ ≤ C * exp(-lam * t)` (`C > 0`,
`lam > 0`), and `t ↦ ‖gradient V (x t)‖^2` is uniformly continuous on `[0, ∞)`, then `x(t)`
converges as `t → +∞` to a critical point `x_inf ∈ K` (`gradient V x_inf = 0`). -/
theorem proposition_6_1 {ι : Type*} [Fintype ι]
    {V : EuclideanSpace ℝ ι → ℝ} {f x : ℝ → EuclideanSpace ℝ ι}
    {K : Set (EuclideanSpace ℝ ι)} {C lam : ℝ}
    (hC : 0 < C) (hlam : 0 < lam)
    (hf : ∀ t > (0 : ℝ), ‖f t‖ ≤ C * Real.exp (-lam * t))
    (hK : IsCompact K) (hx_mem : ∀ t ≥ (0 : ℝ), x t ∈ K)
    (hV_an : AnalyticOnNhd ℝ V K)
    (hgrad_uc : UniformContinuousOn (fun t : ℝ ↦ ‖gradient V (x t)‖ ^ 2) (Ici 0))
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_ode : ∀ t > (0 : ℝ), HasDerivAt x (-gradient V (x t) + f t) t) :
    ∃ x_inf ∈ K, gradient V x_inf = 0 ∧ Tendsto x atTop (𝓝 x_inf) := by
  exact ODE.exists_tendsto_of_perturbed_gradient_analytic
    hC hlam hf hK hx_mem hV_an hgrad_uc hx_cont hx_ode

/-! ### Unified Real-Analytic Pair Potential (`Case A`, `Case B`, `Case C`) -/

/-- Unified pair interaction profile `ϕ_p(r^2)` on squared inter-particle distance `r^2 > 0`:
`(1 / 2) log(r^2) = log r` when `p = 2` (`Case B` / `Case C`) and
`(r^2)^((2 - p) / 2) / (2 - p) = r^(2 - p) / (2 - p)` when `p ≠ 2` (`Case A`), satisfying
`ϕ_p'(r^2) = (1 / 2) (r^2)^(-p / 2)` for every exponent `p : ℝ`. -/
noncomputable def pairPotential (p r_sq : ℝ) : ℝ :=
  if p = 2 then (1 / 2) * Real.log r_sq else r_sq ^ ((2 - p) / 2) / (2 - p)

/-- Definitional unfolding of `pairPotential`. -/
lemma pairPotential_def (p r_sq : ℝ) :
    pairPotential p r_sq =
      if p = 2 then (1 / 2) * Real.log r_sq else r_sq ^ ((2 - p) / 2) / (2 - p) := by rfl

private lemma analyticAt_rpow_const (q : ℝ) {r_sq : ℝ} (hr_sq : 0 < r_sq) :
    AnalyticAt ℝ (fun s : ℝ ↦ s ^ q) r_sq := by
  have han : AnalyticAt ℝ (fun s : ℝ ↦ Real.exp (Real.log s * q)) r_sq :=
    analyticAt_rexp.comp ((analyticAt_log hr_sq).mul analyticAt_const)
  exact han.congr ((eventually_gt_nhds hr_sq).mono fun s hs ↦ (Real.rpow_def_of_pos hs q).symm)

/-- Real-analyticity of `pairPotential p` at every `r_sq > 0`, uniformly in `p : ℝ`. -/
theorem analyticAt_pairPotential (p : ℝ) {r_sq : ℝ} (hr_sq : 0 < r_sq) :
    AnalyticAt ℝ (pairPotential p) r_sq := by
  by_cases hp : p = 2
  · have hfn : pairPotential p = fun s ↦ (1 / 2) * Real.log s := by ext s; simp [pairPotential, hp]
    rw [hfn]; exact analyticAt_const.mul (analyticAt_log hr_sq)
  · have hfn : pairPotential p = fun s ↦ (1 / (2 - p)) * s ^ ((2 - p) / 2) := by
      ext s; simp only [pairPotential, hp, ↓reduceIte]; ring
    rw [hfn]; exact analyticAt_const.mul (analyticAt_rpow_const ((2 - p) / 2) hr_sq)

/-- Unified derivative formula `ϕ_p'(r_sq) = (1 / 2) * r_sq ^ (-p / 2)` for all `p : ℝ` and
`r_sq > 0`. -/
theorem hasDerivAt_pairPotential (p : ℝ) {r_sq : ℝ} (hr_sq : 0 < r_sq) :
    HasDerivAt (pairPotential p) ((1 / 2) * r_sq ^ (-p / 2)) r_sq := by
  by_cases hp : p = 2
  · subst hp
    have hfn : pairPotential 2 = fun s ↦ (1 / 2) * Real.log s := by ext s; simp [pairPotential]
    rw [hfn]
    refine ((Real.hasDerivAt_log hr_sq.ne').const_mul (1 / 2)).congr_deriv ?_
    rw [show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  · have h2p : 2 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
    have hfn : pairPotential p = fun s ↦ (1 / (2 - p)) * s ^ ((2 - p) / 2) := by
      ext s; simp only [pairPotential, hp, ↓reduceIte]; ring
    rw [hfn]
    refine ((Real.hasDerivAt_rpow_const (p := (2 - p) / 2)
      (Or.inl hr_sq.ne')).const_mul (1 / (2 - p))).congr_deriv ?_
    rw [show (2 - p) / 2 - 1 = -p / 2 by ring]
    field_simp [h2p]

/-! ### Configuration Space Isometry, Particle Projections, and Non-Collisional Open Set -/

/-- Linear isometric equivalence between the `L²` ensemble space
`PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))` and `EuclideanSpace ℝ (Fin N × Fin d)`. -/
noncomputable def flockSpaceIsometry (N d : ℕ) :
    PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin N × Fin d) :=
  (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin N) (_ : Fin d) ↦ ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.sigmaEquivProd (Fin N) (Fin d)))

/-- Continuous linear equivalence between particle configurations
`Fin N → EuclideanSpace ℝ (Fin d)` and `EuclideanSpace ℝ (Fin N × Fin d)`. -/
noncomputable def flockSpaceCLE (N d : ℕ) :
    (Fin N → EuclideanSpace ℝ (Fin d)) ≃L[ℝ] EuclideanSpace ℝ (Fin N × Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))).symm.trans
    (flockSpaceIsometry N d).toContinuousLinearEquiv

/-- Continuous linear projection extracting particle `i`'s position in `EuclideanSpace ℝ (Fin d)`
from `X : EuclideanSpace ℝ (Fin N × Fin d)`. -/
noncomputable def particleProj {N d : ℕ} (i : Fin N) :
    EuclideanSpace ℝ (Fin N × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.proj i).comp (flockSpaceCLE N d).symm.toContinuousLinearMap

lemma particleProj_apply {N d : ℕ} (i : Fin N) (X : EuclideanSpace ℝ (Fin N × Fin d)) :
    particleProj i X = (flockSpaceCLE N d).symm X i := by rfl

@[simp]
lemma particleProj_flockSpaceCLE {N d : ℕ} (i : Fin N)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    particleProj i (flockSpaceCLE N d x) = x i := by
  simp [particleProj_apply]

lemma inner_flockSpace_eq_sum {N d : ℕ} (X Y : EuclideanSpace ℝ (Fin N × Fin d)) :
    ⟪X, Y⟫ = ∑ i : Fin N, ⟪particleProj i X, particleProj i Y⟫ := by
  have hiso := (flockSpaceIsometry N d).symm.inner_map_map X Y
  rw [← hiso, PiLp.inner_apply]
  rfl

lemma norm_sq_flockSpaceCLE_eq_sum {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    ‖flockSpaceCLE N d x‖ ^ 2 = ∑ i : Fin N, ‖x i‖ ^ 2 := by
  change ‖flockSpaceIsometry N d (WithLp.toLp 2 x)‖ ^ 2 = ∑ i : Fin N, ‖x i‖ ^ 2
  rw [(flockSpaceIsometry N d).norm_map,
    PiLp.norm_sq_eq_of_L2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))]

/-- Non-collisional open subset `{X | ∀ i ≠ j, 0 < ‖x_i - x_j‖}` of configuration space
`EuclideanSpace ℝ (Fin N × Fin d)` (`\mathbb{R}^{Nd} \setminus \bigcup_{i ≠ j} E_{ij}`). -/
def noncollisionalSet (N d : ℕ) : Set (EuclideanSpace ℝ (Fin N × Fin d)) :=
  {X | IsNoncollisional ((flockSpaceCLE N d).symm X)}

lemma mem_noncollisionalSet_iff {N d : ℕ} {X : EuclideanSpace ℝ (Fin N × Fin d)} :
    X ∈ noncollisionalSet N d ↔
      ∀ i j : Fin N, i ≠ j → 0 < ‖particleProj i X - particleProj j X‖ := by
  change IsNoncollisional ((flockSpaceCLE N d).symm X) ↔ _
  simp only [isNoncollisional_iff, particleProj_apply, norm_pos_iff, sub_ne_zero]

lemma isOpen_noncollisionalSet (N d : ℕ) : IsOpen (noncollisionalSet N d) := by
  have h_eq : noncollisionalSet N d =
      ⋂ i : Fin N, ⋂ j ∈ Finset.univ.erase i,
        {X | 0 < ‖particleProj i X - particleProj j X‖} := by
    ext X
    simp only [mem_noncollisionalSet_iff, mem_iInter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h i j hji ↦ h i j hji.symm, fun h i j hij ↦ h i j hij.symm⟩
  rw [h_eq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_biInter_finset fun j _ ↦
    isOpen_lt continuous_const (((particleProj i).continuous.sub
      (particleProj j).continuous).norm)

/-! ### Asymptotic SIR-Flock Potential, Analyticity, Gradient, and Forcing Bound -/

/-- Unified asymptotic SIR-flock potential `V(X)` on `EuclideanSpace ℝ (Fin N × Fin d)` covering
Cases A, B, and C of the proof of Theorem 6.1 (`SIR.tex` lines 1206–1251), scaled by `1 / 2` across
ordered pairs `(i, j)` (`j ≠ i`) so `-∇ V(X)` equals the exact asymptotic spatial vector field. -/
noncomputable def flockPotential {N d : ℕ} (P : FlockInteraction N)
    (X : EuclideanSpace ℝ (Fin N × Fin d)) : ℝ :=
  (P.κ₂ * (1 + P.ε_a) / (2 * N)) *
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        pairPotential P.α (‖particleProj j X - particleProj i X‖ ^ 2)) -
    (P.κ₃ * P.ε_r / (2 * N)) *
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        pairPotential P.β (‖particleProj j X - particleProj i X‖ ^ 2))

/-- Definitional unfolding of `flockPotential`. -/
lemma flockPotential_def {N d : ℕ} (P : FlockInteraction N)
    (X : EuclideanSpace ℝ (Fin N × Fin d)) :
    flockPotential P X =
      (P.κ₂ * (1 + P.ε_a) / (2 * N)) *
          (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            pairPotential P.α (‖particleProj j X - particleProj i X‖ ^ 2)) -
        (P.κ₃ * P.ε_r / (2 * N)) *
          (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            pairPotential P.β (‖particleProj j X - particleProj i X‖ ^ 2)) := by rfl

/-- Infection-free asymptotic spatial velocity of particle `i`, corresponding to `(W_k)_I ≡ 0`
(`Ψ_a ≡ 1 + ε_a`, `Ψ_r ≡ ε_r`). -/
noncomputable def asympPosDeriv {N d : ℕ} (P : FlockInteraction N)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  (P.κ₂ / N) • ∑ j ∈ Finset.univ.erase i,
      ((1 + P.ε_a) * ‖x j - x i‖ ^ (-P.α)) • (x j - x i) +
    (P.κ₃ / N) • ∑ j ∈ Finset.univ.erase i,
      (P.ε_r * ‖x i - x j‖ ^ (-P.β)) • (x i - x j)

/-- Definitional unfolding of `asympPosDeriv`. -/
lemma asympPosDeriv_def {N d : ℕ} (P : FlockInteraction N)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    asympPosDeriv P x i =
      (P.κ₂ / N) • ∑ j ∈ Finset.univ.erase i,
          ((1 + P.ε_a) * ‖x j - x i‖ ^ (-P.α)) • (x j - x i) +
        (P.κ₃ / N) • ∑ j ∈ Finset.univ.erase i,
          (P.ε_r * ‖x i - x j‖ ^ (-P.β)) • (x i - x j) := by rfl

private lemma analyticAt_norm_sq_particleSub {N d : ℕ} (i j : Fin N)
    (X : EuclideanSpace ℝ (Fin N × Fin d)) :
    AnalyticAt ℝ (fun Y ↦ ‖particleProj j Y - particleProj i Y‖ ^ 2) X := by
  have hfn : (fun Y ↦ ‖particleProj j Y - particleProj i Y‖ ^ 2) =
      fun Y ↦ ∑ m : Fin d,
        ((EuclideanSpace.proj m).comp (particleProj j - particleProj i) Y) ^ 2 := by
    ext Y; simp [EuclideanSpace.real_norm_sq_eq]
  rw [hfn]
  exact Finset.univ.analyticAt_fun_sum fun m _ ↦
    (((EuclideanSpace.proj m).comp (particleProj j - particleProj i)).analyticAt X).pow 2

/-- Real-analyticity of `flockPotential P` on the open non-collision domain `noncollisionalSet N d`
(`SIR.tex` lines 1214–1218). -/
theorem analyticOnNhd_flockPotential {N d : ℕ} (P : FlockInteraction N) :
    AnalyticOnNhd ℝ (flockPotential P) (noncollisionalSet N d) := by
  intro X hX
  have hsum : ∀ p : ℝ, AnalyticAt ℝ
      (fun Y ↦ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        pairPotential p (‖particleProj j Y - particleProj i Y‖ ^ 2)) X := fun p ↦
    Finset.univ.analyticAt_fun_sum fun i _ ↦ (Finset.univ.erase i).analyticAt_fun_sum fun j hj ↦ by
      exact AnalyticAt.comp (f := fun Y ↦ ‖particleProj j Y - particleProj i Y‖ ^ 2)
        (g := pairPotential p)
        (analyticAt_pairPotential p (sq_pos_of_pos
          (mem_noncollisionalSet_iff.mp hX j i (Finset.ne_of_mem_erase hj))))
        (analyticAt_norm_sq_particleSub i j X)
  exact ((hsum P.α).const_smul (c := P.κ₂ * (1 + P.ε_a) / (2 * (N : ℝ)))).sub
    ((hsum P.β).const_smul (c := P.κ₃ * P.ε_r / (2 * (N : ℝ))))

private lemma hasFDerivAt_half_sum_pairPotential {N d : ℕ} (p : ℝ)
    {X : EuclideanSpace ℝ (Fin N × Fin d)} (hX : X ∈ noncollisionalSet N d) :
    HasFDerivAt
      (fun Y ↦ (1 / 2 : ℝ) * ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a,
        pairPotential p (‖particleProj b Y - particleProj a Y‖ ^ 2))
      (toDual ℝ (EuclideanSpace ℝ (Fin N × Fin d))
        (flockSpaceCLE N d fun i ↦
          -∑ j ∈ Finset.univ.erase i,
            (‖particleProj j X - particleProj i X‖ ^ (-p)) •
              (particleProj j X - particleProj i X))) X := by
  let x : Fin N → EuclideanSpace ℝ (Fin d) := fun k ↦ particleProj k X
  have hx_pos : ∀ a b : Fin N, b ≠ a → 0 < ‖x b - x a‖ := fun a b hba ↦
    mem_noncollisionalSet_iff.mp hX b a hba
  have hterm : ∀ a : Fin N, ∀ b ∈ Finset.univ.erase a,
      HasFDerivAt (fun Y ↦ pairPotential p (‖particleProj b Y - particleProj a Y‖ ^ 2))
        (((1 / 2 : ℝ) * (‖x b - x a‖ ^ 2) ^ (-p / 2)) •
          (2 • (innerSL ℝ (x b - x a)).comp (particleProj b - particleProj a))) X :=
    fun a b hb ↦ by
      exact (hasDerivAt_pairPotential p
        (sq_pos_of_pos (hx_pos a b (Finset.ne_of_mem_erase hb)))).comp_hasFDerivAt X
          ((particleProj b - particleProj a).hasFDerivAt.norm_sq)
  refine (((HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.fun_sum fun b hb ↦ hterm a b hb).const_mul
    (1 / 2 : ℝ))).congr_fderiv ?_
  ext H
  let h : Fin N → EuclideanSpace ℝ (Fin d) := fun k ↦ particleProj k H
  let w : Fin N → Fin N → EuclideanSpace ℝ (Fin d) := fun a b ↦
    if b = a then 0 else (‖x b - x a‖ ^ (-p)) • (x b - x a)
  have hw_skew : ∀ a b : Fin N, w b a = -w a b := fun a b ↦ by
    by_cases hba : b = a
    · subst hba; simp [w]
    · simp only [w, hba, Ne.symm hba, ↓reduceIte, norm_sub_rev (x a) (x b), ← smul_neg, neg_sub]
  have hlhs : ((1 / 2 : ℝ) • ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a,
      (((1 / 2 : ℝ) * (‖x b - x a‖ ^ 2) ^ (-p / 2)) •
        (2 • (innerSL ℝ (x b - x a)).comp (particleProj b - particleProj a)))) H =
      (1 / 2 : ℝ) * ∑ a : Fin N, ∑ b : Fin N, (⟪w a b, h b⟫ - ⟪w a b, h a⟫) := by
    simp only [_root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
      _root_.sub_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun b ↦ ⟪w a b, h b⟫ - ⟪w a b, h a⟫)
      (Finset.mem_univ a)]
    simp only [w, ↓reduceIte, inner_zero_left, sub_self, zero_add]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hba : b ≠ a := Finset.ne_of_mem_erase hb
    have hpos := hx_pos a b hba
    have hrpow : (‖x b - x a‖ ^ 2) ^ (-p / 2) = ‖x b - x a‖ ^ (-p) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hpos.le, show 2 * (-p / 2) = -p by ring]
    simp only [hba, ↓reduceIte, x, h, hrpow, inner_sub_right, inner_smul_left,
      RCLike.conj_to_real]
    ring
  have hsum_b : (∑ a : Fin N, ∑ b : Fin N, ⟪w a b, h b⟫) =
      -(∑ i : Fin N, ∑ j : Fin N, ⟪w i j, h i⟫) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hw_skew i j, inner_neg_left]
  have hrhs : (toDual ℝ (EuclideanSpace ℝ (Fin N × Fin d))
      (flockSpaceCLE N d fun i ↦
        -∑ j ∈ Finset.univ.erase i, (‖x j - x i‖ ^ (-p)) • (x j - x i))) H =
      -(∑ i : Fin N, ∑ j : Fin N, ⟪w i j, h i⟫) := by
    rw [toDual_apply_apply, inner_flockSpace_eq_sum]
    simp only [particleProj_flockSpaceCLE, inner_neg_left, Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_inner, ← Finset.add_sum_erase Finset.univ (fun j ↦ ⟪w i j, h i⟫) (Finset.mem_univ i)]
    simp only [w, ↓reduceIte, inner_zero_left, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by simp only [Finset.ne_of_mem_erase hj, ↓reduceIte, h]
  rw [hlhs, hrhs]
  simp_rw [Finset.sum_sub_distrib, hsum_b]
  ring

/-- Exact `HasGradientAt` formula for `flockPotential P` on `noncollisionalSet N d`. -/
theorem hasGradientAt_flockPotential {N d : ℕ} (P : FlockInteraction N)
    {X : EuclideanSpace ℝ (Fin N × Fin d)} (hX : X ∈ noncollisionalSet N d) :
    HasGradientAt (flockPotential P)
      (-(flockSpaceCLE N d (asympPosDeriv P (fun k ↦ particleProj k X)))) X := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfn : flockPotential (d := d) P = fun Y : EuclideanSpace ℝ (Fin N × Fin d) ↦
      (P.κ₂ * (1 + P.ε_a) / N) * ((1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          pairPotential P.α (‖particleProj j Y - particleProj i Y‖ ^ 2)) -
        (P.κ₃ * P.ε_r / N) * ((1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          pairPotential P.β (‖particleProj j Y - particleProj i Y‖ ^ 2)) := by
    ext Y; simp only [flockPotential_def]; ring
  rw [hfn]
  refine (((hasFDerivAt_half_sum_pairPotential P.α hX).const_mul (P.κ₂ * (1 + P.ε_a) / N)).sub
    ((hasFDerivAt_half_sum_pairPotential P.β hX).const_mul (P.κ₃ * P.ε_r / N))).congr_fderiv ?_
  let D := toDual ℝ (EuclideanSpace ℝ (Fin N × Fin d))
  change _ • D _ - _ • D _ = D _
  rw [← D.map_smul, ← D.map_smul, ← D.map_sub]
  congr 1
  rw [← map_neg, ← (flockSpaceCLE N d).map_smul, ← (flockSpaceCLE N d).map_smul,
    ← (flockSpaceCLE N d).map_sub]
  congr 1
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, asympPosDeriv_def, smul_neg, sub_neg_eq_add,
    neg_add, Finset.smul_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, smul_smul]; congr 1; ring
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_sub_rev (particleProj i X) (particleProj j X), smul_smul, smul_smul,
      show particleProj i X - particleProj j X = -(particleProj j X - particleProj i X) by abel,
      smul_neg, neg_neg]
    congr 1; ring

/-- On any non-collisional configuration `x`, `-gradient (flockPotential P)` equals
`flockSpaceCLE N d (asympPosDeriv P x)`. -/
theorem neg_gradient_flockPotential_eq {N d : ℕ} (P : FlockInteraction N)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hx : IsNoncollisional x) :
    -gradient (flockPotential P) (flockSpaceCLE N d x) = flockSpaceCLE N d (asympPosDeriv P x) := by
  have hX : flockSpaceCLE N d x ∈ noncollisionalSet N d := by
    simpa [noncollisionalSet] using hx
  have hg := (hasGradientAt_flockPotential P hX).gradient
  simp only [particleProj_flockSpaceCLE] at hg
  rw [hg, neg_neg]

/-- Componentwise formula for `-gradient (flockPotential P) X` on `noncollisionalSet N d`. -/
theorem particleProj_neg_gradient_flockPotential {N d : ℕ} (P : FlockInteraction N)
    {X : EuclideanSpace ℝ (Fin N × Fin d)} (hX : X ∈ noncollisionalSet N d) (i : Fin N) :
    particleProj i (-gradient (flockPotential P) X) =
      (P.κ₂ / N) • ∑ j ∈ Finset.univ.erase i,
          ((1 + P.ε_a) * ‖particleProj j X - particleProj i X‖ ^ (-P.α)) •
            (particleProj j X - particleProj i X) +
        (P.κ₃ / N) • ∑ j ∈ Finset.univ.erase i,
          (P.ε_r * ‖particleProj i X - particleProj j X‖ ^ (-P.β)) •
            (particleProj i X - particleProj j X) := by
  rw [(hasGradientAt_flockPotential P hX).gradient, neg_neg, particleProj_flockSpaceCLE,
    asympPosDeriv_def]

private lemma norm_rpow_neg_mul_norm_le {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} {p δ₁ : ℝ}
    (hp : 1 ≤ p) (hδ₁ : 0 < δ₁) (hu : δ₁ ≤ ‖u‖) :
    ‖u‖ ^ (-p) * ‖u‖ ≤ 1 / δ₁ ^ (p - 1) := by
  have hu_pos : 0 < ‖u‖ := hδ₁.trans_le hu
  have hrpow : ‖u‖ ^ (-p) * ‖u‖ = (‖u‖ ^ (p - 1))⁻¹ := by
    rw [← Real.rpow_add_one hu_pos.ne', show -p + 1 = -(p - 1) by ring, Real.rpow_neg hu_pos.le]
  rw [hrpow, one_div]
  exact inv_anti₀ (Real.rpow_pos_of_pos hδ₁ (p - 1))
    (Real.rpow_le_rpow hδ₁.le hu (sub_nonneg.mpr hp))

/-- **Infection-forcing perturbation bound (`SIR.tex` lines 1231–1240)**: when `δ₁ ≤ minDist x`
(`0 < δ₁`) and `W j ∈ epidemicSimplex` for all `j`, the discrepancy between `posDeriv P W x i` and
the asymptotic gradient vector field `asympPosDeriv P x i` is linearly controlled by total
infection `∑ j, (W j).I`. -/
theorem norm_posDeriv_sub_asympPosDeriv_le {N d : ℕ} (P : FlockInteraction N)
    {W : Fin N → SIRCompartment} {x : Fin N → EuclideanSpace ℝ (Fin d)} {δ₁ : ℝ}
    (hδ₁ : 0 < δ₁) (hmin : δ₁ ≤ minDist x) (hW : ∀ j, W j ∈ epidemicSimplex) (i : Fin N) :
    ‖posDeriv P W x i - asympPosDeriv P x i‖ ≤
      2 * (P.κ₂ / δ₁ ^ (P.α - 1) + P.κ₃ / δ₁ ^ (P.β - 1)) * ∑ j : Fin N, (W j).I := by
  let SI : ℝ := ∑ k : Fin N, (W k).I
  have hI_nn : ∀ k : Fin N, 0 ≤ (W k).I := fun k ↦ (mem_epidemicSimplex_iff.mp (hW k)).2.2.1
  have hSI_nn : 0 ≤ SI := Finset.sum_nonneg fun k _ ↦ hI_nn k
  have hI_pair : ∀ j : Fin N, (W i).I + (W j).I ≤ 2 * SI := fun j ↦ by
    have hi := Finset.single_le_sum (fun k _ ↦ hI_nn k) (Finset.mem_univ i)
    have hj := Finset.single_le_sum (fun k _ ↦ hI_nn k) (Finset.mem_univ j)
    linarith
  have hcard_le : ((Finset.univ.erase i).card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_erase_le (s := Finset.univ) (a := i)).trans_eq (by simp)
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two P.hN)
  have hsub_eq : posDeriv P W x i - asympPosDeriv P x i =
      (P.κ₂ / N) • (∑ j ∈ Finset.univ.erase i,
          ((attrWeight P.ε_a (W i) (W j) - (1 + P.ε_a)) * ‖x j - x i‖ ^ (-P.α)) • (x j - x i)) +
        (P.κ₃ / N) • (∑ j ∈ Finset.univ.erase i,
          ((repWeight P.ε_r (W i) (W j) - P.ε_r) * ‖x i - x j‖ ^ (-P.β)) • (x i - x j)) := by
    rw [posDeriv_def, asympPosDeriv_def, add_sub_add_comm, ← smul_sub, ← smul_sub,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 2 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;>
      rw [← sub_smul, ← sub_mul]
  rw [hsub_eq]
  refine (norm_add_le _ _).trans ?_
  have hbound_sum : ∀ (K : Fin N → ℝ) (p : ℝ) (u : Fin N → EuclideanSpace ℝ (Fin d)),
      1 ≤ p → (∀ j ∈ Finset.univ.erase i, |K j| ≤ (W i).I + (W j).I ∧ δ₁ ≤ ‖u j‖) →
      ‖∑ j ∈ Finset.univ.erase i, (K j * ‖u j‖ ^ (-p)) • u j‖ ≤
        (N : ℝ) * (2 * SI / δ₁ ^ (p - 1)) := fun K p u hp hKu ↦ by
    have hsum1 : ∑ j ∈ Finset.univ.erase i, ‖(K j * ‖u j‖ ^ (-p)) • u j‖ ≤
        ∑ _ ∈ Finset.univ.erase i, (2 * SI / δ₁ ^ (p - 1)) := Finset.sum_le_sum fun j hj ↦ by
      obtain ⟨hKj, huj⟩ := hKu j hj
      have hu_pos : 0 < ‖u j‖ := hδ₁.trans_le huj
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu_pos.le _),
        mul_assoc]
      exact (mul_le_mul (hKj.trans (hI_pair j)) (norm_rpow_neg_mul_norm_le hp hδ₁ huj)
        (mul_nonneg (Real.rpow_nonneg hu_pos.le _) (norm_nonneg _)) (by linarith)).trans_eq
        (mul_one_div _ _)
    refine (norm_sum_le _ _).trans (hsum1.trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard_le (div_nonneg (by linarith) (by positivity))
  have hb_a := hbound_sum (fun j ↦ attrWeight P.ε_a (W i) (W j) - (1 + P.ε_a)) P.α
    (fun j ↦ x j - x i) P.hα fun j hj ↦
      ⟨abs_attrWeight_sub_max_le (hW i) (hW j), hmin.trans (minDist_le_norm x
        (Finset.ne_of_mem_erase hj))⟩
  have hb_r := hbound_sum (fun j ↦ repWeight P.ε_r (W i) (W j) - P.ε_r) P.β
    (fun j ↦ x i - x j) P.one_lt_β.le fun j hj ↦
      ⟨abs_repWeight_sub_min_le (hW i) (hW j), hmin.trans (minDist_le_norm x
        (Finset.ne_of_mem_erase hj).symm)⟩
  have hc₂ : 0 ≤ P.κ₂ / (N : ℝ) := div_nonneg P.hκ₂ hN_pos.le
  have hc₃ : 0 ≤ P.κ₃ / (N : ℝ) := div_nonneg P.hκ₃ hN_pos.le
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hc₂, abs_of_nonneg hc₃]
  have hmul_a := mul_le_mul_of_nonneg_left hb_a hc₂
  have hmul_r := mul_le_mul_of_nonneg_left hb_r hc₃
  have hrew : (P.κ₂ / (N : ℝ)) * ((N : ℝ) * (2 * SI / δ₁ ^ (P.α - 1))) +
      (P.κ₃ / (N : ℝ)) * ((N : ℝ) * (2 * SI / δ₁ ^ (P.β - 1))) =
      2 * (P.κ₂ / δ₁ ^ (P.α - 1) + P.κ₃ / δ₁ ^ (P.β - 1)) * SI := by
    field_simp [hN_pos.ne']
  linarith

/-! ### Asymptotic Spatial Convergence under Uniform Distance Bounds and Infection Decay -/

private lemma norm_posDeriv_le_of_minDist {N d : ℕ} (P : FlockInteraction N)
    {W : Fin N → SIRCompartment} {x : Fin N → EuclideanSpace ℝ (Fin d)} {δ₁ : ℝ}
    (hδ₁ : 0 < δ₁) (hmin : δ₁ ≤ minDist x) (hW : ∀ j, W j ∈ epidemicSimplex) (i : Fin N) :
    ‖posDeriv P W x i‖ ≤ P.κ₂ * P.Ma / δ₁ ^ (P.α - 1) + P.κ₃ * P.Mr / δ₁ ^ (P.β - 1) := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two P.hN)
  have hcard_le : ((Finset.univ.erase i).card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_erase_le (s := Finset.univ) (a := i)).trans_eq (by simp)
  rw [posDeriv_def]
  refine (norm_add_le _ _).trans ?_
  have hpart : ∀ (K : Fin N → ℝ) (M p : ℝ) (u : Fin N → EuclideanSpace ℝ (Fin d)),
      0 ≤ M → 1 ≤ p → (∀ j ∈ Finset.univ.erase i, 0 ≤ K j ∧ K j ≤ M ∧ δ₁ ≤ ‖u j‖) →
      ‖∑ j ∈ Finset.univ.erase i, (K j * ‖u j‖ ^ (-p)) • u j‖ ≤
        (N : ℝ) * (M / δ₁ ^ (p - 1)) := fun K M p u hM hp hKu ↦ by
    have hsum1 : ∑ j ∈ Finset.univ.erase i, ‖(K j * ‖u j‖ ^ (-p)) • u j‖ ≤
        ∑ _ ∈ Finset.univ.erase i, (M / δ₁ ^ (p - 1)) := Finset.sum_le_sum fun j hj ↦ by
      obtain ⟨hK0, hKM, huj⟩ := hKu j hj
      have hu_pos : 0 < ‖u j‖ := hδ₁.trans_le huj
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hK0 (Real.rpow_nonneg hu_pos.le _)), mul_assoc]
      exact (mul_le_mul hKM (norm_rpow_neg_mul_norm_le hp hδ₁ huj)
        (mul_nonneg (Real.rpow_nonneg hu_pos.le _) (norm_nonneg _)) hM).trans_eq (mul_one_div _ _)
    refine (norm_sum_le _ _).trans (hsum1.trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard_le (div_nonneg hM (by positivity))
  have hb_a := hpart (fun j ↦ attrWeight P.ε_a (W i) (W j)) P.Ma P.α (fun j ↦ x j - x i)
    P.Ma_pos.le P.hα fun j hj ↦
      ⟨P.hε_a.le.trans (attrWeight_mem_Icc (hW i) (hW j)).1,
        by rw [FlockInteraction.Ma_def]; exact (attrWeight_mem_Icc (hW i) (hW j)).2,
        hmin.trans (minDist_le_norm x (Finset.ne_of_mem_erase hj))⟩
  have hb_r := hpart (fun j ↦ repWeight P.ε_r (W i) (W j)) P.Mr P.β (fun j ↦ x i - x j)
    P.Mr_pos.le P.one_lt_β.le fun j hj ↦
      ⟨P.hε_r.le.trans (repWeight_mem_Icc (hW i) (hW j)).1,
        by rw [FlockInteraction.Mr_def]; exact (repWeight_mem_Icc (hW i) (hW j)).2,
        hmin.trans (minDist_le_norm x (Finset.ne_of_mem_erase hj).symm)⟩
  have hc₂ : 0 ≤ P.κ₂ / (N : ℝ) := div_nonneg P.hκ₂ hN_pos.le
  have hc₃ : 0 ≤ P.κ₃ / (N : ℝ) := div_nonneg P.hκ₃ hN_pos.le
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hc₂, abs_of_nonneg hc₃]
  have hmul_a := mul_le_mul_of_nonneg_left hb_a hc₂
  have hmul_r := mul_le_mul_of_nonneg_left hb_r hc₃
  have hrew : (P.κ₂ / (N : ℝ)) * ((N : ℝ) * (P.Ma / δ₁ ^ (P.α - 1))) +
      (P.κ₃ / (N : ℝ)) * ((N : ℝ) * (P.Mr / δ₁ ^ (P.β - 1))) =
      P.κ₂ * P.Ma / δ₁ ^ (P.α - 1) + P.κ₃ * P.Mr / δ₁ ^ (P.β - 1) := by
    field_simp [hN_pos.ne']
  linarith

private lemma norm_particle_le_of_sum_and_maxDist {N d : ℕ} (hN : 2 ≤ N)
    {x x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {δ_inf : ℝ}
    (hsum : ∑ k : Fin N, x k = ∑ k : Fin N, x₀ k) (hmax : maxDist x ≤ δ_inf) (i : Fin N) :
    ‖x i‖ ≤ ‖(1 / (N : ℝ)) • ∑ k : Fin N, x₀ k‖ + δ_inf := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two hN)
  have hdecomp : x i = (1 / (N : ℝ)) • (∑ k : Fin N, x₀ k) +
      (1 / (N : ℝ)) • ∑ k : Fin N, (x i - x k) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ N (x i), hsum, smul_sub, smul_smul,
      one_div_mul_cancel hN_pos.ne', one_smul, add_sub_cancel]
  rw [hdecomp]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hN_pos)]
  have hsum_le : ‖∑ k : Fin N, (x i - x k)‖ ≤ (N : ℝ) * δ_inf :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun k _ ↦
      (norm_le_maxDist x i k).trans hmax).trans_eq (by simp)
  exact (mul_le_mul_of_nonneg_left hsum_le (one_div_pos.mpr hN_pos).le).trans_eq
    (by field_simp [hN_pos.ne'])

private lemma continuousOn_gradient_of_analyticOnNhd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {V : E → ℝ} {K : Set E}
    (hV_an : AnalyticOnNhd ℝ V K) : ContinuousOn (gradient V) K := by
  intro y hy
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hV_an y hy).eventually_analyticAt
  have hfd_an : AnalyticAt ℝ (fderiv ℝ V) y :=
    AnalyticOnNhd.fderiv_of_isOpen hball Metric.isOpen_ball y (Metric.mem_ball_self hr)
  have hgrad_eq : gradient V = (toDual ℝ E).symm ∘ fderiv ℝ V := funext fun _ ↦ rfl
  rw [hgrad_eq]
  exact ((toDual ℝ E).symm.continuous.continuousAt.comp hfd_an.continuousAt).continuousWithinAt

/-- **Spatial relaxation with asymptotic equilibrium (`\label{T6.1}` core)**: along any global
SIR-flock solution `(W, x)` with uniform positive separation `δ₁ ≤ minDist (x t)`, uniform diameter
bound `maxDist (x t) ≤ δ_inf`, and exponential infection decay `∑ i, (W t i).I ≤ C * exp(-lam * t)`
(`δ₁, δ_inf, C, lam > 0`), `x(t)` converges as `t → +∞` to an equilibrium configuration `x_inf`
satisfying `asympPosDeriv P x_inf i = 0`, `δ₁ ≤ minDist x_inf`, and `maxDist x_inf ≤ δ_inf`. -/
theorem spatial_relaxation_of_bounds_and_exp_decay_equilibrium {N d : ℕ} (P : FlockInteraction N)
    {W₀ : Fin N → SIRCompartment} {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {W : ℝ → Fin N → SIRCompartment} {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    {δ₁ δ_inf C lam : ℝ} (hSol : IsSIRFlockSolution P W₀ x₀ W x)
    (hδ₁ : 0 < δ₁) (hmin : ∀ t ≥ 0, δ₁ ≤ minDist (x t))
    (hδ_inf : 0 < δ_inf) (hmax : ∀ t ≥ 0, maxDist (x t) ≤ δ_inf)
    (hC : 0 < C) (hlam : 0 < lam)
    (hI_decay : ∀ t ≥ 0, (∑ i : Fin N, (W t i).I) ≤ C * Real.exp (-lam * t)) :
    ∃ x_inf : Fin N → EuclideanSpace ℝ (Fin d),
      (∀ i, Tendsto (fun t ↦ x t i) atTop (𝓝 (x_inf i))) ∧
      (∀ i, asympPosDeriv P x_inf i = 0) ∧
      δ₁ ≤ minDist x_inf ∧ maxDist x_inf ≤ δ_inf := by
  let E := EuclideanSpace ℝ (Fin N × Fin d)
  have hL41 := lemma_4_1 hSol
  let R₀ : ℝ := ‖(1 / (N : ℝ)) • ∑ k : Fin N, x₀ k‖ + δ_inf
  have hR₀_pos : 0 < R₀ := add_pos_of_nonneg_of_pos (norm_nonneg _) hδ_inf
  let R_max : ℝ := Real.sqrt N * R₀
  let K : Set E := Metric.closedBall 0 R_max ∩ {Y | δ₁ ≤ minDist ((flockSpaceCLE N d).symm Y)}
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : E) R_max).inter_right
    (isClosed_le continuous_const (continuous_minDist.comp (flockSpaceCLE N d).symm.continuous))
  have hK_sub_nc : K ⊆ noncollisionalSet N d := fun Y hY ↦
    (minDist_pos_iff P.hN).mp (hδ₁.trans_le hY.2)
  have hV_an : AnalyticOnNhd ℝ (flockPotential P) K :=
    (analyticOnNhd_flockPotential P).mono hK_sub_nc
  let X : ℝ → E := fun t ↦ flockSpaceCLE N d (x t)
  have hX_cont : ContinuousOn X (Ici 0) :=
    (flockSpaceCLE N d).continuous.comp_continuousOn hSol.continuousOn_x
  have hX_mem : ∀ t ≥ (0 : ℝ), X t ∈ K := fun t ht ↦ by
    refine ⟨?_, by simpa [X] using hmin t ht⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖X t‖ ^ 2 ≤ R_max ^ 2 := by
      rw [norm_sq_flockSpaceCLE_eq_sum]
      have hterm : ∀ i : Fin N, ‖x t i‖ ^ 2 ≤ R₀ ^ 2 := fun i ↦
        (sq_le_sq₀ (norm_nonneg _) hR₀_pos.le).mpr
          (norm_particle_le_of_sum_and_maxDist P.hN (hL41.2.2 t ht) (hmax t ht) i)
      refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, R_max,
        mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hR₀_pos.le)
  let X' : ℝ → E := fun t ↦ flockSpaceCLE N d (posDeriv P (W t) (x t))
  have hX_d_within : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt X (X' t) (Ici 0) t := fun t ht ↦
    ((flockSpaceCLE N d).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
      (hasDerivWithinAt_pi.mpr fun i ↦ hSol.hasDerivWithinAt_x ht i))
  let B_vel : ℝ := P.κ₂ * P.Ma / δ₁ ^ (P.α - 1) + P.κ₃ * P.Mr / δ₁ ^ (P.β - 1)
  have hB_vel_nn : 0 ≤ B_vel := by
    have := P.hκ₂; have := P.hκ₃; have := P.Ma_pos; have := P.Mr_pos; positivity
  let M_vel : ℝ := Real.sqrt N * B_vel
  have hM_vel_nn : 0 ≤ M_vel := mul_nonneg (Real.sqrt_nonneg _) hB_vel_nn
  have hX'_le : ∀ t ∈ Ici (0 : ℝ), ‖X' t‖ ≤ M_vel := fun t ht ↦ by
    have hsq : ‖X' t‖ ^ 2 ≤ M_vel ^ 2 := by
      rw [norm_sq_flockSpaceCLE_eq_sum]
      have hterm : ∀ i : Fin N, ‖posDeriv P (W t) (x t) i‖ ^ 2 ≤ B_vel ^ 2 := fun i ↦
        (sq_le_sq₀ (norm_nonneg _) hB_vel_nn).mpr
          (norm_posDeriv_le_of_minDist P hδ₁ (hmin t ht) (hL41.1 t ht) i)
      refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, M_vel,
        mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    exact le_of_sq_le_sq hsq hM_vel_nn
  have hX_uc : UniformContinuousOn X (Ici 0) :=
    ((convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (C := M_vel.toNNReal)
      hX_d_within fun t ht ↦ NNReal.coe_le_coe.mp
        (by rw [coe_nnNorm, Real.coe_toNNReal _ hM_vel_nn]; exact hX'_le t ht)).uniformContinuousOn
  have hgrad_uc : UniformContinuousOn
      (fun t : ℝ ↦ ‖gradient (flockPotential P) (X t)‖ ^ 2) (Ici 0) := by
    have hg_cont : ContinuousOn (fun Y : E ↦ ‖gradient (flockPotential P) Y‖ ^ 2) K :=
      (continuous_norm.pow 2).comp_continuousOn (continuousOn_gradient_of_analyticOnNhd hV_an)
    exact (hK_compact.uniformContinuousOn_of_continuous hg_cont).comp hX_uc fun t ht ↦ hX_mem t ht
  let f : ℝ → E := fun t ↦
    flockSpaceCLE N d (fun i ↦ posDeriv P (W t) (x t) i - asympPosDeriv P (x t) i)
  let B_f : ℝ := 2 * (P.κ₂ / δ₁ ^ (P.α - 1) + P.κ₃ / δ₁ ^ (P.β - 1))
  have hB_f_nn : 0 ≤ B_f := by have := P.hκ₂; have := P.hκ₃; positivity
  let M_f : ℝ := Real.sqrt N * B_f
  have hM_f_nn : 0 ≤ M_f := mul_nonneg (Real.sqrt_nonneg _) hB_f_nn
  let C_f : ℝ := (M_f + 1) * C
  have hC_f_pos : 0 < C_f := mul_pos (by linarith) hC
  have hf_le : ∀ t > (0 : ℝ), ‖f t‖ ≤ C_f * Real.exp (-lam * t) := fun t ht ↦ by
    have hSI_nn : 0 ≤ ∑ j : Fin N, (W t j).I := Finset.sum_nonneg fun j _ ↦
      (mem_epidemicSimplex_iff.mp (hL41.1 t ht.le j)).2.2.1
    have hsq : ‖f t‖ ^ 2 ≤ (M_f * ∑ j : Fin N, (W t j).I) ^ 2 := by
      rw [norm_sq_flockSpaceCLE_eq_sum]
      have hterm : ∀ i : Fin N, ‖posDeriv P (W t) (x t) i - asympPosDeriv P (x t) i‖ ^ 2 ≤
          (B_f * ∑ j : Fin N, (W t j).I) ^ 2 := fun i ↦
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB_f_nn hSI_nn)).mpr
          (norm_posDeriv_sub_asympPosDeriv_le P hδ₁ (hmin t ht.le) (hL41.1 t ht.le) i)
      refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, M_f,
        mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      ring
    have hft : ‖f t‖ ≤ M_f * ∑ j : Fin N, (W t j).I :=
      le_of_sq_le_sq hsq (mul_nonneg hM_f_nn hSI_nn)
    have h1 : M_f * (∑ j : Fin N, (W t j).I) ≤ (M_f + 1) * (∑ j : Fin N, (W t j).I) :=
      mul_le_mul_of_nonneg_right (by linarith) hSI_nn
    have h2 : (M_f + 1) * (∑ j : Fin N, (W t j).I) ≤ C_f * Real.exp (-lam * t) := by
      dsimp only [C_f]; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hI_decay t ht.le) (by linarith)
    exact hft.trans (h1.trans h2)
  have hX_ode : ∀ t > (0 : ℝ),
      HasDerivAt X (-gradient (flockPotential P) (X t) + f t) t := fun t ht ↦ by
    have hd : HasDerivAt X (X' t) t :=
      (flockSpaceCLE N d).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_pi.mpr fun i ↦ hSol.hasDerivAt_x ht i)
    refine hd.congr_deriv ?_
    dsimp only [X, X', f]
    rw [neg_gradient_flockPotential_eq P (hSol.noncollisional ht.le), ← map_add]
    congr 1; ext i m; simp
  obtain ⟨X_inf, hX_inf_K, hgrad_zero, hX_tendsto⟩ :=
    proposition_6_1 hC_f_pos hlam hf_le hK_compact hX_mem hV_an hgrad_uc hX_cont hX_ode
  let x_inf : Fin N → EuclideanSpace ℝ (Fin d) := (flockSpaceCLE N d).symm X_inf
  have hx_tendsto : Tendsto x atTop (𝓝 x_inf) := by
    have h := ((flockSpaceCLE N d).symm.continuous.tendsto X_inf).comp hX_tendsto
    exact h.congr fun t ↦ by simp [X]
  have heq_zero : ∀ i, asympPosDeriv P x_inf i = 0 := fun i ↦ by
    have hnc_inf : IsNoncollisional x_inf := (minDist_pos_iff P.hN).mp (hδ₁.trans_le hX_inf_K.2)
    have hneg := neg_gradient_flockPotential_eq P hnc_inf
    rw [show flockSpaceCLE N d x_inf = X_inf from (flockSpaceCLE N d).apply_symm_apply X_inf,
      hgrad_zero, neg_zero] at hneg
    have hi := congr_arg (particleProj i) hneg.symm
    rwa [particleProj_flockSpaceCLE, map_zero] at hi
  have hmax_inf : maxDist x_inf ≤ δ_inf :=
    le_of_tendsto ((continuous_maxDist.tendsto x_inf).comp hx_tendsto)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hmax t ht)
  exact ⟨x_inf, fun i ↦ tendsto_pi_nhds.mp hx_tendsto i, heq_zero, hX_inf_K.2, hmax_inf⟩

/-- **Asymptotic spatial relaxation from distance bounds and exponential infection decay**: along
any global SIR-flock solution `(W, x)` with `0 < δ₁ ≤ minDist (x t)`, `maxDist (x t) ≤ δ_inf`, and
`∑ i, (W t i).I ≤ C * exp(-lam * t)` (`δ₁, δ_inf, C, lam > 0`), `x_i(t) → x_inf i` as `t → +∞`
for all `i`, with `δ₁ ≤ minDist x_inf` and `maxDist x_inf ≤ δ_inf`. -/
theorem spatial_relaxation_of_bounds_and_exp_decay {N d : ℕ} (P : FlockInteraction N)
    {W₀ : Fin N → SIRCompartment} {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {W : ℝ → Fin N → SIRCompartment} {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    {δ₁ δ_inf C lam : ℝ} (hSol : IsSIRFlockSolution P W₀ x₀ W x)
    (hδ₁ : 0 < δ₁) (hmin : ∀ t ≥ 0, δ₁ ≤ minDist (x t))
    (hδ_inf : 0 < δ_inf) (hmax : ∀ t ≥ 0, maxDist (x t) ≤ δ_inf)
    (hC : 0 < C) (hlam : 0 < lam)
    (hI_decay : ∀ t ≥ 0, (∑ i : Fin N, (W t i).I) ≤ C * Real.exp (-lam * t)) :
    ∃ x_inf : Fin N → EuclideanSpace ℝ (Fin d),
      (∀ i, Tendsto (fun t ↦ x t i) atTop (𝓝 (x_inf i))) ∧
      δ₁ ≤ minDist x_inf ∧ maxDist x_inf ≤ δ_inf := by
  obtain ⟨x_inf, hlim, _, hmin_inf, hmax_inf⟩ :=
    spatial_relaxation_of_bounds_and_exp_decay_equilibrium P hSol hδ₁ hmin hδ_inf hmax
      hC hlam hI_decay
  exact ⟨x_inf, hlim, hmin_inf, hmax_inf⟩

end Papers.arxiv_2110_15539
