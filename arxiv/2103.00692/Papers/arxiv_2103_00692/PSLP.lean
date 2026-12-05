module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Ranjan Jha, Anamika Dubey,
   "Network-Level Optimization for Unbalanced Power Distribution System: Approximation and
   Relaxation", arXiv:2103.00692v1, https://arxiv.org/abs/2103.00692v1. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
 -/

public import PaperLib.Optimization.TrustRegion.PenaltyTrustRegion
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2103_00692.BranchFlow

/-!
# Penalty Successive Linear Programming (PSLP) for Three-Phase D-OPF

Formalizes Section IV-A of Rahul Ranjan Jha and Anamika Dubey, *Network-Level Optimization for
Unbalanced Power Distribution System: Approximation and Relaxation* (`arXiv:2103.00692v1`,
2021-02-28):

1. First-order Taylor series linearization `(17)`–`(18)` of the quadratic diagonal and
   off-diagonal branch current equations `(8)`–`(9)` around an operating point `x₀`, together with
   exact Fréchet-derivative / Taylor-expansion identities.
2. The PSLP subproblem `(19)`–`(23)` with `ℓ₁` exact penalty weight `W ≥ 0`, box constraints
   `l ≤ x^k + Δx^{(k+1)} ≤ u`, and trust-region step bounds `-s^{(k+1)} ≤ Δx^{(k+1)} ≤ s^{(k+1)}`.
3. Algorithm 1 trust-region radius update rule and specialization of the PSLP predicted-reduction
   nonnegativity and trust-region subsequence stationarity theorems to `DistOPFVec net`.

## Main declarations

- `Papers.arxiv_2103_00692.linearizedDiagCurrent`,
  `Papers.arxiv_2103_00692.linearizedDiagCurrent_eq_taylor`.
- `Papers.arxiv_2103_00692.linearizedCrossCurrent`,
  `Papers.arxiv_2103_00692.linearizedCrossCurrent_eq_taylor`.
- `Papers.arxiv_2103_00692.DOPFConstraintIdx`, `Papers.arxiv_2103_00692.dopfConstraint`.
- `Papers.arxiv_2103_00692.exists_isDOPFPSLPSubproblemOptimal`,
  `Papers.arxiv_2103_00692.dopf_pslpPredRed_nonneg`,
  `Papers.arxiv_2103_00692.dopf_pslp_clusterSet_nonempty_and_stationary`.

## Source correspondence

Anchored to `main.tex`:
- Section IV-A1 (Equations `(17)`–`(18)`, lines 291–307): `linearizedDiagCurrent`,
  `linearizedCrossCurrent`, `linearizedDiagCurrent_eq_taylor`, `linearizedCrossCurrent_eq_taylor`,
  `IsLinearizedPowerFlowFeasible`.
- Section IV-A2 (Algorithm 1 and Equations `(19)`–`(23)`, lines 330–392):
  `DOPFConstraintIdx`, `dopfConstraint`, `dopfL1Penalty`, `IsDOPFPSLPSubproblemFeasible`,
  `IsDOPFPSLPSubproblemOptimal`, `pslpNextRadius`, `exists_isDOPFPSLPSubproblemOptimal`,
  `dopf_pslpPredRed_nonneg`, `dopf_pslp_clusterSet_nonempty_and_stationary`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `Papers/arxiv_2103_00692/WitnessesAndErrata.lean`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2103_00692

variable {V : Type*} (net : RadialDistNetwork V)

/-! ### 1. First-Order Taylor Linearization of `(8)`–`(9)` (`(17)`–`(18)`) -/

/-- First-order Taylor linearization `(17)` of `l_{ij}^{pp} = ((P_{ij}^{pp})^2 + (Q_{ij}^{pp})^2)
/ v_i^p` around an operating point `x₀`:
`2 (P_{ij,0}^{pp} P_{ij}^{pp} + Q_{ij,0}^{pp} Q_{ij}^{pp}) / v_{i,0}^p -
(S_{ij,0}^{pp})^2 v_i^p / (v_{i,0}^p)^2`. -/
noncomputable def linearizedDiagCurrent (e : Branch net) (p : Fin 3)
    (hp : p ∈ net.phases e.child) (x₀ x : DistOPFVec net) : ℝ :=
  let hp_parent : p ∈ net.phases e.parent := net.phases_mono e.adj hp
  let p₀ := PProj e p hp x₀
  let q₀ := QProj e p hp x₀
  let v₀ := vProj e.parent p hp_parent x₀
  2 * (p₀ * PProj e p hp x + q₀ * QProj e p hp x) / v₀ -
    (p₀ ^ 2 + q₀ ^ 2) * vProj e.parent p hp_parent x / (v₀ ^ 2)

lemma linearizedDiagCurrent_def (e : Branch net) (p : Fin 3)
    (hp : p ∈ net.phases e.child) (x₀ x : DistOPFVec net) :
    linearizedDiagCurrent net e p hp x₀ x =
      let hp_parent : p ∈ net.phases e.parent := net.phases_mono e.adj hp
      let p₀ := PProj e p hp x₀
      let q₀ := QProj e p hp x₀
      let v₀ := vProj e.parent p hp_parent x₀
      2 * (p₀ * PProj e p hp x + q₀ * QProj e p hp x) / v₀ -
        (p₀ ^ 2 + q₀ ^ 2) * vProj e.parent p hp_parent x / (v₀ ^ 2) := rfl

/-- Continuous linear functional realizing `linearizedDiagCurrent net e p hp x₀`. -/
noncomputable def linearizedDiagCurrentCLM (e : Branch net) (p : Fin 3)
    (hp : p ∈ net.phases e.child) (x₀ : DistOPFVec net) : DistOPFVec net →L[ℝ] ℝ :=
  let hp_parent : p ∈ net.phases e.parent := net.phases_mono e.adj hp
  let p₀ := PProj e p hp x₀
  let q₀ := QProj e p hp x₀
  let v₀ := vProj e.parent p hp_parent x₀
  (2 * p₀ / v₀) • PProj e p hp + (2 * q₀ / v₀) • QProj e p hp -
    ((p₀ ^ 2 + q₀ ^ 2) / (v₀ ^ 2)) • vProj e.parent p hp_parent

lemma linearizedDiagCurrent_eq_clm (e : Branch net) (p : Fin 3)
    (hp : p ∈ net.phases e.child) (x₀ x : DistOPFVec net) :
    linearizedDiagCurrent net e p hp x₀ x = linearizedDiagCurrentCLM net e p hp x₀ x := by
  simp only [linearizedDiagCurrent, linearizedDiagCurrentCLM, add_apply, sub_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma linearizedDiagCurrent_self (e : Branch net) (p : Fin 3)
    (hp : p ∈ net.phases e.child) {x₀ : DistOPFVec net}
    (hv₀ : vProj e.parent p (net.phases_mono e.adj hp) x₀ ≠ 0) :
    linearizedDiagCurrent net e p hp x₀ x₀ =
      ((PProj e p hp x₀) ^ 2 + (QProj e p hp x₀) ^ 2) /
        vProj e.parent p (net.phases_mono e.adj hp) x₀ := by
  simp only [linearizedDiagCurrent]
  field_simp [hv₀]
  ring

/-- Nonlinear rational current-squared expression `((P_{ij}^{pp})^2 + (Q_{ij}^{pp})^2) / v_i^p`. -/
noncomputable def nonlinearDiagCurrent (e : Branch net) (p : Fin 3)
    (hp : p ∈ net.phases e.child) (x : DistOPFVec net) : ℝ :=
  ((PProj e p hp x) ^ 2 + (QProj e p hp x) ^ 2) /
    vProj e.parent p (net.phases_mono e.adj hp) x

private lemma hasFDerivAt_nonlinearDiagCurrent [Finite V] (e : Branch net) (p : Fin 3)
    (hp : p ∈ net.phases e.child) {x₀ : DistOPFVec net}
    (hv₀ : vProj e.parent p (net.phases_mono e.adj hp) x₀ ≠ 0) :
    HasFDerivAt (nonlinearDiagCurrent net e p hp)
      ((1 / (vProj e.parent p (net.phases_mono e.adj hp) x₀) ^ 2) •
        (vProj e.parent p (net.phases_mono e.adj hp) x₀ •
            ((2 * PProj e p hp x₀) • PProj e p hp + (2 * QProj e p hp x₀) • QProj e p hp) -
          ((PProj e p hp x₀) ^ 2 + (QProj e p hp x₀) ^ 2) •
            vProj e.parent p (net.phases_mono e.adj hp))) x₀ := by
  set hp_parent : p ∈ net.phases e.parent := net.phases_mono e.adj hp
  have hP := (PProj e p hp).hasFDerivAt (x := x₀)
  have hQ := (QProj e p hp).hasFDerivAt (x := x₀)
  have hv := (vProj e.parent p hp_parent).hasFDerivAt (x := x₀)
  have hP2 : HasFDerivAt (fun y ↦ (PProj e p hp y) ^ 2)
      ((2 * PProj e p hp x₀) • PProj e p hp) x₀ := by
    convert hP.mul hP using 1
    · ext y; simp [sq]
    · ext v; simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hQ2 : HasFDerivAt (fun y ↦ (QProj e p hp y) ^ 2)
      ((2 * QProj e p hp x₀) • QProj e p hp) x₀ := by
    convert hQ.mul hQ using 1
    · ext y; simp [sq]
    · ext v; simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hdiv := (hP2.add hQ2).mul ((hasDerivAt_inv hv₀).comp_hasFDerivAt x₀ hv)
  convert hdiv using 1
  · ext y; simp [nonlinearDiagCurrent, div_eq_mul_inv]
  · ext w
    simp only [add_apply, sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      div_eq_inv_mul, Function.comp_apply, Pi.add_apply]
    field_simp [hv₀]
    ring

/-- Exact first-order Taylor series verification of `(17)`: `linearizedDiagCurrent` equals
`f(x₀) + fderiv ℝ f x₀ (x - x₀)` for `f(x) = ((P_{ij}^{pp})^2 + (Q_{ij}^{pp})^2) / v_i^p`
whenever `v_i^p(x₀) ≠ 0`. -/
theorem linearizedDiagCurrent_eq_taylor [Finite V]
    (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child)
    {x₀ : DistOPFVec net} (hv₀ : vProj e.parent p (net.phases_mono e.adj hp) x₀ ≠ 0)
    (x : DistOPFVec net) :
    nonlinearDiagCurrent net e p hp x₀ +
      fderiv ℝ (nonlinearDiagCurrent net e p hp) x₀ (x - x₀) =
      linearizedDiagCurrent net e p hp x₀ x := by
  rw [(hasFDerivAt_nonlinearDiagCurrent net e p hp hv₀).fderiv]
  simp only [nonlinearDiagCurrent, linearizedDiagCurrent, add_apply, sub_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, map_sub]
  field_simp [hv₀]
  ring

/-- First-order Taylor linearization `(18)` of `l_{ij}^{pq}` around an operating point `x₀`:
`(1/2) * ((S_{ij,0}^{qq} / S_{ij,0}^{pp}) * √(v_{i,0}^p / v_{i,0}^q) * l̂_{ij}^{pp}(x₀; x) +
(S_{ij,0}^{pp} / S_{ij,0}^{qq}) * √(v_{i,0}^q / v_{i,0}^p) * l̂_{ij}^{qq}(x₀; x))`. -/
noncomputable def linearizedCrossCurrent (e : Branch net) (p q : Fin 3)
    (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child)
    (x₀ x : DistOPFVec net) : ℝ :=
  let hp_parent : p ∈ net.phases e.parent := net.phases_mono e.adj hp
  let hq_parent : q ∈ net.phases e.parent := net.phases_mono e.adj hq
  let s₀p := Real.sqrt ((PProj e p hp x₀) ^ 2 + (QProj e p hp x₀) ^ 2)
  let s₀q := Real.sqrt ((PProj e q hq x₀) ^ 2 + (QProj e q hq x₀) ^ 2)
  let v₀p := vProj e.parent p hp_parent x₀
  let v₀q := vProj e.parent q hq_parent x₀
  (1 / 2 : ℝ) *
    ((s₀q / s₀p) * Real.sqrt (v₀p / v₀q) * linearizedDiagCurrent net e p hp x₀ x +
      (s₀p / s₀q) * Real.sqrt (v₀q / v₀p) * linearizedDiagCurrent net e q hq x₀ x)

lemma linearizedCrossCurrent_def (e : Branch net) (p q : Fin 3)
    (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child)
    (x₀ x : DistOPFVec net) :
    linearizedCrossCurrent net e p q hp hq x₀ x =
      let hp_parent : p ∈ net.phases e.parent := net.phases_mono e.adj hp
      let hq_parent : q ∈ net.phases e.parent := net.phases_mono e.adj hq
      let s₀p := Real.sqrt ((PProj e p hp x₀) ^ 2 + (QProj e p hp x₀) ^ 2)
      let s₀q := Real.sqrt ((PProj e q hq x₀) ^ 2 + (QProj e q hq x₀) ^ 2)
      let v₀p := vProj e.parent p hp_parent x₀
      let v₀q := vProj e.parent q hq_parent x₀
      (1 / 2 : ℝ) *
        ((s₀q / s₀p) * Real.sqrt (v₀p / v₀q) * linearizedDiagCurrent net e p hp x₀ x +
          (s₀p / s₀q) * Real.sqrt (v₀q / v₀p) * linearizedDiagCurrent net e q hq x₀ x) := rfl

/-- Continuous linear functional realizing `linearizedCrossCurrent net e p q hp hq x₀`. -/
noncomputable def linearizedCrossCurrentCLM (e : Branch net) (p q : Fin 3)
    (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child)
    (x₀ : DistOPFVec net) : DistOPFVec net →L[ℝ] ℝ :=
  let hp_parent : p ∈ net.phases e.parent := net.phases_mono e.adj hp
  let hq_parent : q ∈ net.phases e.parent := net.phases_mono e.adj hq
  let s₀p := Real.sqrt ((PProj e p hp x₀) ^ 2 + (QProj e p hp x₀) ^ 2)
  let s₀q := Real.sqrt ((PProj e q hq x₀) ^ 2 + (QProj e q hq x₀) ^ 2)
  let v₀p := vProj e.parent p hp_parent x₀
  let v₀q := vProj e.parent q hq_parent x₀
  ((1 / 2 : ℝ) * ((s₀q / s₀p) * Real.sqrt (v₀p / v₀q))) • linearizedDiagCurrentCLM net e p hp x₀ +
    ((1 / 2 : ℝ) * ((s₀p / s₀q) * Real.sqrt (v₀q / v₀p))) •
      linearizedDiagCurrentCLM net e q hq x₀

lemma linearizedCrossCurrent_eq_clm (e : Branch net) (p q : Fin 3)
    (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child)
    (x₀ x : DistOPFVec net) :
    linearizedCrossCurrent net e p q hp hq x₀ x =
      linearizedCrossCurrentCLM net e p q hp hq x₀ x := by
  simp only [linearizedCrossCurrent, linearizedCrossCurrentCLM, add_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, linearizedDiagCurrent_eq_clm]
  ring

/-- Nonlinear off-diagonal current-product expression `√(l_{ij}^{pp}(x) * l_{ij}^{qq}(x))`. -/
noncomputable def nonlinearCrossCurrent (e : Branch net) (p q : Fin 3)
    (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child)
    (x : DistOPFVec net) : ℝ :=
  Real.sqrt (nonlinearDiagCurrent net e p hp x * nonlinearDiagCurrent net e q hq x)

/-- Exact first-order Taylor series verification of `(18)`: `linearizedCrossCurrent` equals
`g(x₀) + fderiv ℝ g x₀ (x - x₀)` for `g(x) = √(nonlinearDiagCurrent p x * nonlinearDiagCurrent q x)`
at any nondegenerate operating point (`S_{ij,0}^{pp} > 0`, `S_{ij,0}^{qq} > 0`,
`v_{i,0}^p > 0`, `v_{i,0}^q > 0`). -/
theorem linearizedCrossCurrent_eq_taylor [Finite V]
    (e : Branch net) (p q : Fin 3) (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child)
    {x₀ : DistOPFVec net}
    (hs₀p : 0 < Real.sqrt ((PProj e p hp x₀) ^ 2 + (QProj e p hp x₀) ^ 2))
    (hs₀q : 0 < Real.sqrt ((PProj e q hq x₀) ^ 2 + (QProj e q hq x₀) ^ 2))
    (hv₀p : 0 < vProj e.parent p (net.phases_mono e.adj hp) x₀)
    (hv₀q : 0 < vProj e.parent q (net.phases_mono e.adj hq) x₀)
    (x : DistOPFVec net) :
    nonlinearCrossCurrent net e p q hp hq x₀ +
      fderiv ℝ (nonlinearCrossCurrent net e p q hp hq) x₀ (x - x₀) =
      linearizedCrossCurrent net e p q hp hq x₀ x := by
  set fp := nonlinearDiagCurrent net e p hp
  set fq := nonlinearDiagCurrent net e q hq
  set s₀p := Real.sqrt ((PProj e p hp x₀) ^ 2 + (QProj e p hp x₀) ^ 2)
  set s₀q := Real.sqrt ((PProj e q hq x₀) ^ 2 + (QProj e q hq x₀) ^ 2)
  set v₀p := vProj e.parent p (net.phases_mono e.adj hp) x₀
  set v₀q := vProj e.parent q (net.phases_mono e.adj hq) x₀
  have hfp_val : fp x₀ = s₀p ^ 2 / v₀p := by
    simp only [fp, nonlinearDiagCurrent, s₀p, v₀p]
    rw [Real.sq_sqrt (by positivity)]
  have hfq_val : fq x₀ = s₀q ^ 2 / v₀q := by
    simp only [fq, nonlinearDiagCurrent, s₀q, v₀q]
    rw [Real.sq_sqrt (by positivity)]
  have hfp_pos : 0 < fp x₀ := by rw [hfp_val]; positivity
  have hfq_pos : 0 < fq x₀ := by rw [hfq_val]; positivity
  have hprod_ne : fp x₀ * fq x₀ ≠ 0 := mul_ne_zero hfp_pos.ne' hfq_pos.ne'
  have hfp_has := hasFDerivAt_nonlinearDiagCurrent net e p hp hv₀p.ne'
  have hfq_has := hasFDerivAt_nonlinearDiagCurrent net e q hq hv₀q.ne'
  have hfp_fd : fderiv ℝ fp x₀ = _ := hfp_has.fderiv
  have hfq_fd : fderiv ℝ fq x₀ = _ := hfq_has.fderiv
  have hprod_has := hfp_has.mul hfq_has
  have hsqrt_has :
      HasFDerivAt (nonlinearCrossCurrent net e p q hp hq)
        ((2 * Real.sqrt (fp x₀ * fq x₀))⁻¹ •
          (fp x₀ • fderiv ℝ fq x₀ + fq x₀ • fderiv ℝ fp x₀)) x₀ := by
    convert (Real.hasDerivAt_sqrt hprod_ne).comp_hasFDerivAt x₀ hprod_has using 1
    · ext y; rfl
    · ext w
      rw [hfp_fd, hfq_fd]
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, one_div, fp, fq]
  rw [hsqrt_has.fderiv]
  simp only [nonlinearCrossCurrent, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, add_apply,
    map_sub]
  have htay_p : fp x₀ + (fderiv ℝ fp x₀ x - fderiv ℝ fp x₀ x₀) =
      linearizedDiagCurrent net e p hp x₀ x := by
    simpa [fp, map_sub] using linearizedDiagCurrent_eq_taylor net e p hp hv₀p.ne' x
  have htay_q : fq x₀ + (fderiv ℝ fq x₀ x - fderiv ℝ fq x₀ x₀) =
      linearizedDiagCurrent net e q hq x₀ x := by
    simpa [fq, map_sub] using linearizedDiagCurrent_eq_taylor net e q hq hv₀q.ne' x
  have hsqrt_prod : Real.sqrt (fp x₀ * fq x₀) = (s₀p * s₀q) / Real.sqrt (v₀p * v₀q) := by
    rw [hfp_val, hfq_val, div_mul_div_comm, Real.sqrt_div (by positivity), ← mul_pow,
      Real.sqrt_sq (mul_nonneg hs₀p.le hs₀q.le)]
  have hsqrt_v_pq : Real.sqrt (v₀p / v₀q) = Real.sqrt v₀p / Real.sqrt v₀q :=
    Real.sqrt_div hv₀p.le v₀q
  have hsqrt_v_qp : Real.sqrt (v₀q / v₀p) = Real.sqrt v₀q / Real.sqrt v₀p :=
    Real.sqrt_div hv₀q.le v₀p
  have hsqrt_v_mul : Real.sqrt (v₀p * v₀q) = Real.sqrt v₀p * Real.sqrt v₀q :=
    Real.sqrt_mul hv₀p.le v₀q
  have hlin_p : fderiv ℝ fp x₀ x - fderiv ℝ fp x₀ x₀ =
      linearizedDiagCurrent net e p hp x₀ x - fp x₀ := by linarith
  have hlin_q : fderiv ℝ fq x₀ x - fderiv ℝ fq x₀ x₀ =
      linearizedDiagCurrent net e q hq x₀ x - fq x₀ := by linarith
  have hregroup :
      (2 * Real.sqrt (fp x₀ * fq x₀))⁻¹ * (fp x₀ * fderiv ℝ fq x₀ x + fq x₀ * fderiv ℝ fp x₀ x) -
        (2 * Real.sqrt (fp x₀ * fq x₀))⁻¹ *
          (fp x₀ * fderiv ℝ fq x₀ x₀ + fq x₀ * fderiv ℝ fp x₀ x₀) =
      (2 * Real.sqrt (fp x₀ * fq x₀))⁻¹ *
        (fp x₀ * (fderiv ℝ fq x₀ x - fderiv ℝ fq x₀ x₀) +
          fq x₀ * (fderiv ℝ fp x₀ x - fderiv ℝ fp x₀ x₀)) := by ring
  rw [hregroup, hlin_p, hlin_q, linearizedCrossCurrent, hsqrt_prod, hfp_val, hfq_val, hsqrt_v_pq,
    hsqrt_v_qp, hsqrt_v_mul]
  dsimp only [s₀p, s₀q, v₀p, v₀q]
  have hsp_ne : Real.sqrt ((PProj e p hp x₀) ^ 2 + (QProj e p hp x₀) ^ 2) ≠ 0 := hs₀p.ne'
  have hsq_ne : Real.sqrt ((PProj e q hq x₀) ^ 2 + (QProj e q hq x₀) ^ 2) ≠ 0 := hs₀q.ne'
  have hvp_ne : Real.sqrt (vProj e.parent p (net.phases_mono e.adj hp) x₀) ≠ 0 :=
    (Real.sqrt_pos.mpr hv₀p).ne'
  have hvq_ne : Real.sqrt (vProj e.parent q (net.phases_mono e.adj hq) x₀) ≠ 0 :=
    (Real.sqrt_pos.mpr hv₀q).ne'
  have hv₀p' : vProj e.parent p (net.phases_mono e.adj hp) x₀ ≠ 0 := hv₀p.ne'
  have hv₀q' : vProj e.parent q (net.phases_mono e.adj hq) x₀ ≠ 0 := hv₀q.ne'
  field_simp [hsp_ne, hsq_ne, hvp_ne, hvq_ne, hv₀p', hv₀q']
  rw [Real.sq_sqrt hv₀p.le, Real.sq_sqrt hv₀q.le]
  ring

/-- Linearized AC power flow feasibility around a nondegenerate operating point `x₀`:
positive operating-point parent bus voltages `v_{i,0}^p > 0` and apparent power magnitudes
`S_{ij,0}^{pp} > 0` (guarding denominators in `(17)`–`(18)`), linear equations `(5)`–`(7)`, and
Taylor-linearized current equations `(17)`–`(18)`. -/
def IsLinearizedPowerFlowFeasible [Finite V] (x₀ x : DistOPFVec net) : Prop :=
  (∀ (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child),
    0 < vProj e.parent p (net.phases_mono e.adj hp) x₀ ∧
      0 < Real.sqrt ((PProj e p hp x₀) ^ 2 + (QProj e p hp x₀) ^ 2)) ∧
  IsLinearPowerFlowFeasible net x ∧
  (∀ (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child),
    lDiagProj e p hp x = linearizedDiagCurrent net e p hp x₀ x) ∧
  (∀ (e : Branch net) (p q : Fin 3) (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child),
    lCrossProj e p q hp hq x = linearizedCrossCurrent net e p q hp hq x₀ x)

/-! ### 2. D-OPF Equality Constraint Family, PSLP Subproblem `(19)`–`(23)` & Convergence -/

/-- Index type for all scalar equality constraints `(5)`–`(9)` of the three-phase D-OPF NLP. -/
inductive DOPFConstraintIdx : Type _
  | activeBal (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child)
  | reactiveBal (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child)
  | voltDrop (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child)
  | powerGap (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child)
  | crossGap (e : Branch net) (p q : Fin 3) (hpq : p < q)
      (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child)

instance [Finite V] : Finite (DOPFConstraintIdx net) := by
  let emb : DOPFConstraintIdx net →
      (Branch net × Fin 3) ⊕ (Branch net × Fin 3) ⊕ (Branch net × Fin 3) ⊕
        (Branch net × Fin 3) ⊕ (Branch net × Fin 3 × Fin 3) := fun
    | .activeBal e p _ => Sum.inl (e, p)
    | .reactiveBal e p _ => Sum.inr (Sum.inl (e, p))
    | .voltDrop e p _ => Sum.inr (Sum.inr (Sum.inl (e, p)))
    | .powerGap e p _ => Sum.inr (Sum.inr (Sum.inr (Sum.inl (e, p))))
    | .crossGap e p q _ _ _ => Sum.inr (Sum.inr (Sum.inr (Sum.inr (e, p, q))))
  refine Finite.of_injective emb fun a b h ↦ ?_
  cases a <;> cases b <;> cases h <;> rfl

noncomputable instance [Finite V] : Fintype (DOPFConstraintIdx net) := Fintype.ofFinite _

/-- Scalar equality residual map `g(x)` representing `(5)`–`(9)` with target `b = 0`. -/
noncomputable def dopfConstraint [Finite V] (i : DOPFConstraintIdx net)
    (x : DistOPFVec net) : ℝ :=
  match i with
  | .activeBal e p hp => activeBalanceResidual net e p hp x
  | .reactiveBal e p hp => reactiveBalanceResidual net e p hp x
  | .voltDrop e p hp => voltageDropResidual net e p hp x
  | .powerGap e p hp => branchPowerGap net e p hp x
  | .crossGap e p q _ hp hq => branchCrossGap net e p q hp hq x

lemma dopfConstraint_eq_zero_iff [Finite V] (x : DistOPFVec net) :
    (∀ i : DOPFConstraintIdx net, dopfConstraint net i x = 0) ↔
      IsLinearPowerFlowFeasible net x ∧
      (∀ (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child),
        branchPowerGap net e p hp x = 0) ∧
      (∀ (e : Branch net) (p q : Fin 3) (hp : p ∈ net.phases e.child)
        (hq : q ∈ net.phases e.child), branchCrossGap net e p q hp hq x = 0) := by
  constructor
  · intro h
    refine ⟨⟨fun e p hp ↦ h (.activeBal e p hp), fun e p hp ↦ h (.reactiveBal e p hp),
      fun e p hp ↦ h (.voltDrop e p hp)⟩, fun e p hp ↦ h (.powerGap e p hp), ?_⟩
    intro e p q hp hq
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · exact h (.crossGap e p q hpq hp hq)
    · simp [branchCrossGap_def, lCrossProj_self, sq]
    · rw [branchCrossGap_def, lCrossProj_symm, mul_comm (lDiagProj e p hp x)]
      exact h (.crossGap e q p hqp hq hp)
  · rintro ⟨⟨ha, hr, hv⟩, hp, hc⟩ i
    cases i with
    | activeBal e p h => exact ha e p h
    | reactiveBal e p h => exact hr e p h
    | voltDrop e p h => exact hv e p h
    | powerGap e p h => exact hp e p h
    | crossGap e p q _ h1 h2 => exact hc e p q h1 h2

theorem isNLPFeasible_iff_dopfConstraint [Finite V] (x : DistOPFVec net) :
    IsNLPFeasible net x ↔
      (∀ i : DOPFConstraintIdx net, dopfConstraint net i x = 0) ∧
        x ∈ Optimization.feasibleBox (opfLower net) (opfUpper net) := by
  rw [isNLPFeasible_iff, dopfConstraint_eq_zero_iff]
  tauto

theorem contDiff_dopfConstraint [Finite V]
    (i : DOPFConstraintIdx net) : ContDiff ℝ 1 (dopfConstraint net i) := by
  cases i with
  | activeBal e p hp => exact contDiff_activeBalanceResidual net e p hp
  | reactiveBal e p hp => exact contDiff_reactiveBalanceResidual net e p hp
  | voltDrop e p hp => exact contDiff_voltageDropResidual net e p hp
  | powerGap e p hp => exact contDiff_branchPowerGap net e p hp
  | crossGap e p q _ hp hq => exact contDiff_branchCrossGap net e p q hp hq

/-- Exact `ℓ₁` penalty objective `f(x) + W ∑_i |g_i(x)|` for D-OPF (`(19)`). -/
noncomputable def dopfL1Penalty [Finite V] (W : ℝ) (x : DistOPFVec net) : ℝ :=
  Optimization.l1Penalty (cvrObjective net) (dopfConstraint net) 0 W x

/-- Linearized `ℓ₁` penalty model around `x` for step `d` in PSLP (`(19)`–`(20)`). -/
noncomputable def dopfL1PenaltyModel [Finite V] (W : ℝ) (x d : DistOPFVec net) : ℝ :=
  Optimization.l1PenaltyModel (cvrObjective net) (dopfConstraint net) 0 W x d

/-- Feasibility of a step `(d, m, n)` for the `(k+1)`-th PSLP subproblem `(20)`–`(23)`. -/
def IsDOPFPSLPSubproblemFeasible [Finite V] (x : DistOPFVec net) (s : ℝ)
    (d : DistOPFVec net) (m n : DOPFConstraintIdx net → ℝ) : Prop :=
  Optimization.IsPSLPSubproblemFeasible (opfLower net) (opfUpper net)
    (dopfConstraint net) 0 x s d m n

/-- Optimality of `(dStar, mStar, nStar)` for the `(k+1)`-th PSLP subproblem `(19)`–`(23)`. -/
def IsDOPFPSLPSubproblemOptimal [Finite V] (W : ℝ) (x : DistOPFVec net) (s : ℝ)
    (dStar : DistOPFVec net) (mStar nStar : DOPFConstraintIdx net → ℝ) : Prop :=
  Optimization.IsPSLPSubproblemOptimal (opfLower net) (opfUpper net)
    (cvrObjective net) (dopfConstraint net) 0 W x s dStar mStar nStar

/-- Algorithm 1 step error `ε^{(k+1)} = f(x^{(k)}) - f(x^{(k+1)})` (lines 352, 391). -/
noncomputable def pslpStepError [Finite V] (xCurr xNext : DistOPFVec net) : ℝ :=
  cvrObjective net xCurr - cvrObjective net xNext

/-- Algorithm 1 trust-region radius update rule (lines 353–358): halve `s^{(k)}` when
`ε^{(k+1)} > 0` and double `s^{(k)}` otherwise. -/
noncomputable def pslpNextRadius (epsVal s : ℝ) : ℝ :=
  if 0 < epsVal then s / 2 else 2 * s

lemma pslpNextRadius_pos {s : ℝ} (hs : 0 < s) (epsVal : ℝ) :
    0 < pslpNextRadius epsVal s := by
  unfold pslpNextRadius
  split_ifs <;> linarith

/-- Existence of an optimal solution `(dStar, mStar, nStar)` to the D-OPF PSLP subproblem
`(19)`–`(23)` at every box-feasible iterate `x` and trust-region radius `s ≥ 0`. -/
theorem exists_isDOPFPSLPSubproblemOptimal [Finite V] {W : ℝ} (hW : 0 ≤ W)
    {x : DistOPFVec net} (hx : x ∈ Optimization.feasibleBox (opfLower net) (opfUpper net))
    {s : ℝ} (hs : 0 ≤ s) :
    ∃ (dStar : DistOPFVec net) (mStar nStar : DOPFConstraintIdx net → ℝ),
      IsDOPFPSLPSubproblemOptimal net W x s dStar mStar nStar := by
  obtain ⟨dStar, mStar, nStar, _, _, _, _, hopt⟩ :=
    Optimization.exists_isPSLPSubproblemOptimal (cvrObjective net) (dopfConstraint net) 0 W hx hs
  exact ⟨dStar, mStar, nStar, hopt hW⟩

/-- **PSLP Theorem A (Section IV-A2, line 331)**: for `W ≥ 0`, every optimal step `dStar` of the
D-OPF PSLP subproblem `(19)`–`(23)` achieves nonnegative predicted reduction
`dopfL1Penalty net W x - dopfL1PenaltyModel net W x dStar ≥ 0`. -/
theorem dopf_pslpPredRed_nonneg [Finite V] {W : ℝ} (hW : 0 ≤ W)
    {x : DistOPFVec net} (hx : x ∈ Optimization.feasibleBox (opfLower net) (opfUpper net))
    {s : ℝ} (hs : 0 ≤ s) {dStar : DistOPFVec net} {mStar nStar : DOPFConstraintIdx net → ℝ}
    (hopt : IsDOPFPSLPSubproblemOptimal net W x s dStar mStar nStar) :
    0 ≤ Optimization.pslpPredRed (cvrObjective net) (dopfConstraint net) 0 W x dStar :=
  Optimization.pslpPredRed_nonneg_of_isPSLPSubproblemOptimal hW hx hs hopt

/-- Compactness of every constrained sublevel set `{x ∈ [l, u] | dopfL1Penalty net W x ≤ c}` of
the D-OPF exact `ℓ₁` penalty function, discharging the boundedness hypothesis of PSLP Theorem B
unconditionally from `(13)`–`(16)`. -/
theorem isCompact_dopfL1Penalty_levelSet [Finite V] (W c : ℝ) :
    IsCompact {x ∈ Optimization.feasibleBox (opfLower net) (opfUpper net) |
      dopfL1Penalty net W x ≤ c} := by
  have hcont : Continuous (dopfL1Penalty net W) :=
    Optimization.continuous_l1Penalty 0 W (contDiff_cvrObjective net).continuous
      fun i ↦ (contDiff_dopfConstraint net i).continuous
  exact (Optimization.isCompact_feasibleBox (opfLower net) (opfUpper net)).inter_right
    (isClosed_le hcont continuous_const)

/-- **PSLP Theorem B (Section IV-A2, line 331)**: for any infinite trust-region PSLP iterate
sequence `(x^{(k)}, s^{(k)}, d^{(k)})` on the three-phase D-OPF problem with `W ≥ 0`, the set of
cluster points `Optimization.clusterSet x` is nonempty and compact, and every cluster point
`xStar ∈ Optimization.clusterSet x` is a box-constrained stationary point of the D-OPF `ℓ₁` exact
penalty function (`IsL1PenaltyBoxStationary`). Moreover, if `xStar` has zero constraint residual,
then `xStar ∈ nlpFeasibleSet net`. -/
theorem dopf_pslp_clusterSet_nonempty_and_stationary [Finite V]
    {W η β : ℝ} (hW : 0 ≤ W)
    {x : ℕ → DistOPFVec net} {s : ℕ → ℝ} {d : ℕ → DistOPFVec net}
    (hseq : Optimization.IsTrustRegionPSLPSeq (opfLower net) (opfUpper net)
      (cvrObjective net) (dopfConstraint net) 0 W η β x s d) :
    (Optimization.clusterSet x).Nonempty ∧
      IsCompact (Optimization.clusterSet x) ∧
      ∀ xStar ∈ Optimization.clusterSet x,
        Optimization.IsL1PenaltyBoxStationary (opfLower net) (opfUpper net)
          (cvrObjective net) (dopfConstraint net) 0 W xStar ∧
        ((∀ i : DOPFConstraintIdx net, dopfConstraint net i xStar = 0) →
          xStar ∈ nlpFeasibleSet net) := by
  obtain ⟨hne, hcomp, _, hstat⟩ :=
    Optimization.forall_mem_clusterSet_isL1PenaltyBoxStationary_of_box hW
      (contDiff_cvrObjective net) (fun i ↦ contDiff_dopfConstraint net i) hseq
  exact ⟨hne, hcomp, fun xStar hxStar ↦
    ⟨hstat xStar hxStar, fun h0 ↦ (isNLPFeasible_iff_dopfConstraint net xStar).mpr
      ⟨h0, (hstat xStar hxStar).1⟩⟩⟩

end Papers.arxiv_2103_00692
