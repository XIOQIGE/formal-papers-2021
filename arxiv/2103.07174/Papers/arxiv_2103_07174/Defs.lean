module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghui Zhang, Zhiqing Han, "Normalized
   ground states for Kirchhoff equations in R3 with a critical nonlinearity", arXiv:2103.07174,
   https://arxiv.org/abs/2103.07174, DOI: https://doi.org/10.1063/5.0067520. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07174.FiberMap

import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Variational Functionals, Manifolds, Weak Solutions, and Erratum Disproof

Defines the Kirchhoff energy $E$, mass functional $\Psi$, auxiliary functional $I(u, s)$,
Pohozaev functional $P$, fiber energy $\Phi_u$, mass spheres $S(c)$ and $S_r(c)$, separating sets
$A_c$ and $B_c$, repaired Pohozaev manifold $V(c)$, mountain-pass path classes and minimax levels,
weak solution predicates (Eqs. (1.1) and (4.5)), weighted action/Pohozaev functionals
$J_\lambda, P_\lambda$, critical threshold $\gamma^*_c$, and the compiling counterexample for
`main.tex:196`.

## Main declarations

* `kirchhoffEnergy`, `massFunctional`, `auxiliaryFunctionalI`,
  `kirchhoffP`, `fiberEnergyPhi`: variational functionals and 1D derivatives.
* `massSphereS`, `radialMassSphere`, `sublevelSet`,
  `setA`, `setB`, `pohozaevManifold`,
  `literalPohozaevSet`, `errata_literalPohozaevSet_inf_nonpos`:
  constraint sets and literal-$V(c)$ counterexample.
* `tangentSpace`, `auxTangentSpace`, `mountainPassPaths`,
  `auxMountainPassPaths`, `radialMountainPassPaths`,
  `radialAuxMountainPassPaths`, `mountainPassLevel`,
  `auxMountainPassLevel`, `radialMountainPassLevel`,
  `radialAuxMountainPassLevel`, `pohozaevInfimum`,
  `radialPohozaevInfimum`: tangent spaces and minimax levels.
* `IsWeakKirchhoffSol`, `IsWeightedWeakEllipticSol`,
  `weightedActionJ`, `weightedPohozaevP`, `gammaStar`:
  weak solution predicates, weighted functionals, and threshold $\gamma^*_c$.

## Source correspondence

Corresponds to:
* Eq. (1.1) (`IsWeakKirchhoffSol`)
* Lemma 2.1 (`kirchhoffP`, `pohozaevManifold`)
* Proposition 3.3 (`mountainPassPaths`, `auxMountainPassPaths`,
  `mountainPassLevel`, `auxMountainPassLevel`)
* Eq. (4.5) (`IsWeightedWeakEllipticSol`, `weightedActionJ`, `weightedPohozaevP`)
* Lemma 3.6 (`gammaStar`)

## Formalization notes

* `main.tex:196` (Lemma 2.1): `V(c) ≜ {u ∈ H : P(u) = 0}` omits `u ∈ S(c)`,
  yielding `0 ∈ V(c)` and `inf_{V(c)} E = 0` (`errata_literalPohozaevSet_inf_nonpos`).
  Repaired via `pohozaevManifold` requiring `u ∈ massSphereS c`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_07174

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma ae_top_iff {P : R3 → Prop} :
    (∀ᵐ x ∂((volume : Measure R3).restrict ((⊤ : Opens R3) : Set R3)), P x) ↔
      ∀ᵐ x ∂(volume : Measure R3), P x := by
  simp only [Opens.coe_top, Measure.restrict_univ]

private lemma ae_eq_top_iff {F : Type*} {f g : R3 → F} :
    (f =ᵐ[(volume : Measure R3).restrict ((⊤ : Opens R3) : Set R3)] g) ↔ (f =ᵐ[volume] g) :=
  ae_top_iff

/-! ### Variational functionals and 1D fiber derivatives -/

section Functionals

/-- Kirchhoff energy functional
$E(u) = \frac{a}{2} \|\nabla u\|_2^2 + \frac{b}{4} \|\nabla u\|_2^4 -
\frac{1}{p} \|u\|_p^p - \frac{1}{6} \|u\|_6^6$. -/
def kirchhoffEnergy (a b p : ℝ) (u : H1R3) : ℝ :=
  (a / 2) * gradNormSq u + (b / 4) * (gradNormSq u) ^ 2 -
    (1 / p) * lpIntegral p u - (1 / 6) * lpIntegral 6 u

theorem kirchhoffEnergy_def (a b p : ℝ) (u : H1R3) :
    kirchhoffEnergy a b p u = (a / 2) * gradNormSq u + (b / 4) * (gradNormSq u) ^ 2 -
      (1 / p) * lpIntegral p u - (1 / 6) * lpIntegral 6 u := by rfl

@[simp, grind =]
theorem kirchhoffEnergy_zero (a b : ℝ) {p : ℝ} (hp : 0 < p) :
    kirchhoffEnergy a b p 0 = 0 := by
  simp [kirchhoffEnergy_def, lpIntegral_zero hp, lpIntegral_zero (by norm_num : (0 : ℝ) < 6)]

@[simp, grind =]
theorem kirchhoffEnergy_neg (a b p : ℝ) (u : H1R3) :
    kirchhoffEnergy a b p (-u) = kirchhoffEnergy a b p u := by
  simp [kirchhoffEnergy_def]

/-- Mass constraint functional $\Psi(u) = \frac{1}{2} \|u\|_2^2$. -/
def massFunctional (u : H1R3) : ℝ := (1 / 2 : ℝ) * l2NormSq u

theorem massFunctional_def (u : H1R3) : massFunctional u = (1 / 2 : ℝ) * l2NormSq u := by rfl

@[simp, grind =]
theorem massFunctional_zero : massFunctional 0 = 0 := by
  simp [massFunctional_def]

@[simp, grind =]
theorem massFunctional_neg (u : H1R3) : massFunctional (-u) = massFunctional u := by
  simp [massFunctional_def]

/-- Auxiliary functional $I(u, s) = E(H(u, s))$ on
$\mathbb{H} = H^1(\mathbb{R}^3) \times \mathbb{R}$. -/
def auxiliaryFunctionalI (a b p : ℝ) (z : ProductH) : ℝ :=
  (a / 2) * Real.exp (2 * z.snd) * gradNormSq z.fst +
    (b / 4) * Real.exp (4 * z.snd) * (gradNormSq z.fst) ^ 2 -
    (Real.exp (p * betaP p * z.snd) / p) * lpIntegral p z.fst -
    (Real.exp (6 * z.snd) / 6) * lpIntegral 6 z.fst

theorem auxiliaryFunctionalI_def (a b p : ℝ) (z : ProductH) :
    auxiliaryFunctionalI a b p z =
      (a / 2) * Real.exp (2 * z.snd) * gradNormSq z.fst +
      (b / 4) * Real.exp (4 * z.snd) * (gradNormSq z.fst) ^ 2 -
      (Real.exp (p * betaP p * z.snd) / p) * lpIntegral p z.fst -
      (Real.exp (6 * z.snd) / 6) * lpIntegral 6 z.fst := by rfl

theorem auxiliaryFunctionalI_eq_kirchhoffEnergy_fiberMap (a b : ℝ) {p : ℝ} (hp : p ≠ 0)
    (z : ProductH) :
    auxiliaryFunctionalI a b p z = kirchhoffEnergy a b p (fiberMap z.fst z.snd) := by
  rw [auxiliaryFunctionalI_def, kirchhoffEnergy_def, fiberMap_gradNormSq,
    fiberMap_lpIntegral p z.fst z.snd, fiberMap_lpIntegral 6 z.fst z.snd]
  have hp_exp : 3 * (p - 2) / 2 * z.snd = p * betaP p * z.snd := by
    rw [betaP_def]; field_simp [hp]
  have h6_exp : 3 * ((6 : ℝ) - 2) / 2 * z.snd = 6 * z.snd := by ring
  have h4_exp : (Real.exp (2 * z.snd) * gradNormSq z.fst) ^ 2 =
      Real.exp (4 * z.snd) * (gradNormSq z.fst) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (Real.exp (2 * z.snd)) 2, ← Real.exp_mul]
    congr 2; push_cast; ring
  rw [hp_exp, h6_exp, h4_exp]
  ring

/-- Pohozaev functional
$P(u) = a \|\nabla u\|_2^2 + b \|\nabla u\|_2^4 - \beta_p \|u\|_p^p - \|u\|_6^6$
(Lemma 2.1). -/
def kirchhoffP (a b p : ℝ) (u : H1R3) : ℝ :=
  a * gradNormSq u + b * (gradNormSq u) ^ 2 - betaP p * lpIntegral p u - lpIntegral 6 u

theorem kirchhoffP_def (a b p : ℝ) (u : H1R3) :
    kirchhoffP a b p u =
      a * gradNormSq u + b * (gradNormSq u) ^ 2 - betaP p * lpIntegral p u -
        lpIntegral 6 u := by rfl

@[simp, grind =]
theorem kirchhoffP_zero (a b : ℝ) {p : ℝ} (hp : 0 < p) : kirchhoffP a b p 0 = 0 := by
  simp [kirchhoffP_def, lpIntegral_zero hp, lpIntegral_zero (by norm_num : (0 : ℝ) < 6)]

@[simp, grind =]
theorem kirchhoffP_neg (a b p : ℝ) (u : H1R3) : kirchhoffP a b p (-u) = kirchhoffP a b p u := by
  simp [kirchhoffP_def]

/-- Fiber energy function $\Phi_u(s) = I(u, s)$. -/
def fiberEnergyPhi (a b p : ℝ) (u : H1R3) (s : ℝ) : ℝ :=
  auxiliaryFunctionalI a b p (WithLp.toLp 2 (u, s))

theorem fiberEnergyPhi_def (a b p : ℝ) (u : H1R3) (s : ℝ) :
    fiberEnergyPhi a b p u s = auxiliaryFunctionalI a b p (WithLp.toLp 2 (u, s)) := by rfl

theorem fiberEnergyPhi_eq_kirchhoffEnergy_fiberMap (a b : ℝ) {p : ℝ} (hp : p ≠ 0)
    (u : H1R3) (s : ℝ) :
    fiberEnergyPhi a b p u s = kirchhoffEnergy a b p (fiberMap u s) :=
  auxiliaryFunctionalI_eq_kirchhoffEnergy_fiberMap a b hp (WithLp.toLp 2 (u, s))

theorem hasDerivAt_fiberEnergyPhi (a b : ℝ) {p : ℝ} (hp : p ≠ 0) (u : H1R3) (s : ℝ) :
    HasDerivAt (fiberEnergyPhi a b p u) (kirchhoffP a b p (fiberMap u s)) s := by
  have heq : fiberEnergyPhi a b p u = fun t ↦
      (a / 2 * gradNormSq u) * Real.exp (2 * t) + (b / 4 * (gradNormSq u) ^ 2) * Real.exp (4 * t) -
        (lpIntegral p u / p) * Real.exp (p * betaP p * t) -
        (lpIntegral 6 u / 6) * Real.exp (6 * t) := by
    ext t
    rw [fiberEnergyPhi_def, auxiliaryFunctionalI_def, WithLp.toLp_fst, WithLp.toLp_snd]
    ring
  rw [heq]
  have hd (k : ℝ) : HasDerivAt (fun t ↦ Real.exp (k * t)) (k * Real.exp (k * s)) s := by
    have h := (Real.hasDerivAt_exp (k * s)).comp s ((hasDerivAt_id s).const_mul k)
    simpa only [Function.comp_def, id_eq, mul_one, mul_comm (Real.exp (k * s)) k] using h
  have h1 := ((hd 2).const_mul (a / 2 * gradNormSq u)).add
    ((hd 4).const_mul (b / 4 * (gradNormSq u) ^ 2))
  have h2 := (h1.sub ((hd (p * betaP p)).const_mul (lpIntegral p u / p))).sub
    ((hd 6).const_mul (lpIntegral 6 u / 6))
  refine h2.congr_deriv ?_
  rw [kirchhoffP_def, fiberMap_gradNormSq, fiberMap_lpIntegral p u s, fiberMap_lpIntegral 6 u s]
  have hp_exp : 3 * (p - 2) / 2 * s = p * betaP p * s := by
    rw [betaP_def]; field_simp [hp]
  have h6_exp : 3 * ((6 : ℝ) - 2) / 2 * s = 6 * s := by ring
  have h4_exp : (Real.exp (2 * s) * gradNormSq u) ^ 2 =
      Real.exp (4 * s) * (gradNormSq u) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (Real.exp (2 * s)) 2, ← Real.exp_mul]
    congr 2; push_cast; ring
  rw [hp_exp, h6_exp, h4_exp]
  have hp_cancel : lpIntegral p u / p * (p * betaP p * Real.exp (p * betaP p * s)) =
      betaP p * (Real.exp (p * betaP p * s) * lpIntegral p u) := by
    field_simp [hp]
  calc a / 2 * gradNormSq u * (2 * Real.exp (2 * s)) +
        b / 4 * (gradNormSq u) ^ 2 * (4 * Real.exp (4 * s)) -
        lpIntegral p u / p * (p * betaP p * Real.exp (p * betaP p * s)) -
        lpIntegral 6 u / 6 * (6 * Real.exp (6 * s))
      = a * (Real.exp (2 * s) * gradNormSq u) +
        b * (Real.exp (4 * s) * (gradNormSq u) ^ 2) -
        betaP p * (Real.exp (p * betaP p * s) * lpIntegral p u) -
        Real.exp (6 * s) * lpIntegral 6 u := by rw [hp_cancel]; ring

theorem hasDerivAt_fiberEnergyPhi_deriv (a b : ℝ) {p : ℝ} (hp : p ≠ 0) (u : H1R3) (s : ℝ) :
    HasDerivAt (fun t ↦ kirchhoffP a b p (fiberMap u t))
      (2 * a * gradNormSq (fiberMap u s) + 4 * b * (gradNormSq (fiberMap u s)) ^ 2 -
        p * (betaP p) ^ 2 * lpIntegral p (fiberMap u s) - 6 * lpIntegral 6 (fiberMap u s)) s := by
  have heq : (fun t ↦ kirchhoffP a b p (fiberMap u t)) = fun t ↦
      (a * gradNormSq u) * Real.exp (2 * t) + (b * (gradNormSq u) ^ 2) * Real.exp (4 * t) -
        (betaP p * lpIntegral p u) * Real.exp (p * betaP p * t) -
        lpIntegral 6 u * Real.exp (6 * t) := by
    ext t
    rw [kirchhoffP_def, fiberMap_gradNormSq, fiberMap_lpIntegral p u t, fiberMap_lpIntegral 6 u t]
    have hp_exp : 3 * (p - 2) / 2 * t = p * betaP p * t := by
      rw [betaP_def]; field_simp [hp]
    have h6_exp : 3 * ((6 : ℝ) - 2) / 2 * t = 6 * t := by ring
    have h4_exp : (Real.exp (2 * t) * gradNormSq u) ^ 2 =
        Real.exp (4 * t) * (gradNormSq u) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (Real.exp (2 * t)) 2, ← Real.exp_mul]
      congr 2; push_cast; ring
    rw [hp_exp, h6_exp, h4_exp]; ring
  rw [heq]
  have hd (k : ℝ) : HasDerivAt (fun t ↦ Real.exp (k * t)) (k * Real.exp (k * s)) s := by
    have h := (Real.hasDerivAt_exp (k * s)).comp s ((hasDerivAt_id s).const_mul k)
    simpa only [Function.comp_def, id_eq, mul_one, mul_comm (Real.exp (k * s)) k] using h
  have h1 := ((hd 2).const_mul (a * gradNormSq u)).add
    ((hd 4).const_mul (b * (gradNormSq u) ^ 2))
  have h2 := (h1.sub ((hd (p * betaP p)).const_mul (betaP p * lpIntegral p u))).sub
    ((hd 6).const_mul (lpIntegral 6 u))
  refine h2.congr_deriv ?_
  rw [fiberMap_gradNormSq, fiberMap_lpIntegral p u s, fiberMap_lpIntegral 6 u s]
  have hp_exp : 3 * (p - 2) / 2 * s = p * betaP p * s := by
    rw [betaP_def]; field_simp [hp]
  have h6_exp : 3 * ((6 : ℝ) - 2) / 2 * s = 6 * s := by ring
  have h4_exp : (Real.exp (2 * s) * gradNormSq u) ^ 2 =
      Real.exp (4 * s) * (gradNormSq u) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (Real.exp (2 * s)) 2, ← Real.exp_mul]
    congr 2; push_cast; ring
  rw [hp_exp, h6_exp, h4_exp]; ring

end Functionals

/-! ### Constraint manifolds, errata disproof, and minimax levels -/

section ConstraintSetsAndErrata

/-- Mass sphere $S(c) = \{u \in H^1(\mathbb{R}^3) \mid \Psi(u) = \frac{1}{2} c^2\}$. -/
def massSphereS (c : ℝ) : Set H1R3 :=
  {u : H1R3 | massFunctional u = (1 / 2 : ℝ) * c ^ 2}

theorem massSphereS_def (c : ℝ) :
    massSphereS c = {u : H1R3 | massFunctional u = (1 / 2 : ℝ) * c ^ 2} := by rfl

@[simp, grind =]
theorem mem_massSphereS_iff {c : ℝ} {u : H1R3} :
    u ∈ massSphereS c ↔ massFunctional u = (1 / 2 : ℝ) * c ^ 2 := by
  rw [massSphereS_def]; rfl

theorem mem_massSphereS_iff_l2NormSq {c : ℝ} {u : H1R3} :
    u ∈ massSphereS c ↔ l2NormSq u = c ^ 2 := by
  rw [mem_massSphereS_iff, massFunctional_def]
  constructor <;> intro h <;> linarith

theorem mem_massSphereS_iff_norm {c : ℝ} (hc : 0 ≤ c) {u : H1R3} :
    u ∈ massSphereS c ↔ ‖TauCeti.W1p.value u.1‖ = c := by
  rw [mem_massSphereS_iff_l2NormSq, l2NormSq_def, sq_eq_sq₀ (norm_nonneg _) hc]

theorem isClosed_massSphereS (c : ℝ) : IsClosed (massSphereS c) := by
  rw [massSphereS_def]
  simp_rw [massFunctional_def]
  exact isClosed_eq (continuous_const.mul continuous_l2NormSq) continuous_const

theorem fiberMap_mem_massSphereS_iff {c : ℝ} {u : H1R3} {s : ℝ} :
    fiberMap u s ∈ massSphereS c ↔ u ∈ massSphereS c := by
  simp only [mem_massSphereS_iff_l2NormSq, fiberMap_l2NormSq]

theorem neg_mem_massSphereS_iff {c : ℝ} {u : H1R3} :
    -u ∈ massSphereS c ↔ u ∈ massSphereS c := by
  simp only [mem_massSphereS_iff, massFunctional_neg]

/-- Radial mass sphere $S_r(c) = S(c) \cap H_r^1(\mathbb{R}^3)$. -/
def radialMassSphere (c : ℝ) : Set H1R3 :=
  massSphereS c ∩ (radialSubmodule : Set H1R3)

theorem radialMassSphere_def (c : ℝ) :
    radialMassSphere c = massSphereS c ∩ (radialSubmodule : Set H1R3) := by rfl

@[simp, grind =]
theorem mem_radialMassSphere_iff {c : ℝ} {u : H1R3} :
    u ∈ radialMassSphere c ↔ u ∈ massSphereS c ∧ TauCeti.IsRadialW1p u.1 := by
  rw [radialMassSphere_def, mem_inter_iff, SetLike.mem_coe, mem_radialSubmodule_iff]

theorem isClosed_radialMassSphere (c : ℝ) : IsClosed (radialMassSphere c) :=
  (isClosed_massSphereS c).inter radialSubmodule.isClosed

/-- Sublevel set $E^d = \{u \in S(c) \mid E(u) \le d\}$. -/
def sublevelSet (a b p c d : ℝ) : Set H1R3 :=
  {u ∈ massSphereS c | kirchhoffEnergy a b p u ≤ d}

theorem sublevelSet_def (a b p c d : ℝ) :
    sublevelSet a b p c d = {u ∈ massSphereS c | kirchhoffEnergy a b p u ≤ d} := by rfl

@[simp, grind =]
theorem mem_sublevelSet_iff {a b p c d : ℝ} {u : H1R3} :
    u ∈ sublevelSet a b p c d ↔ u ∈ massSphereS c ∧ kirchhoffEnergy a b p u ≤ d := by
  rw [sublevelSet_def]; rfl

/-- Lower barrier set $A_c = \{u \in S(c) \mid \|\nabla u\|_2^2 \le K_c\}$. -/
def setA (c K : ℝ) : Set H1R3 :=
  {u ∈ massSphereS c | gradNormSq u ≤ K}

theorem setA_def (c K : ℝ) : setA c K = {u ∈ massSphereS c | gradNormSq u ≤ K} := by rfl

@[simp, grind =]
theorem mem_setA_iff {c K : ℝ} {u : H1R3} :
    u ∈ setA c K ↔ u ∈ massSphereS c ∧ gradNormSq u ≤ K := by
  rw [setA_def]; rfl

theorem isClosed_setA (c K : ℝ) : IsClosed (setA c K) := by
  rw [setA_def]
  exact (isClosed_massSphereS c).inter (isClosed_le continuous_gradNormSq continuous_const)

/-- Mountain-pass separating sphere $B_c = \{u \in S(c) \mid \|\nabla u\|_2^2 = 2 K_c\}$. -/
def setB (c K : ℝ) : Set H1R3 :=
  {u ∈ massSphereS c | gradNormSq u = 2 * K}

theorem setB_def (c K : ℝ) : setB c K = {u ∈ massSphereS c | gradNormSq u = 2 * K} := by rfl

@[simp, grind =]
theorem mem_setB_iff {c K : ℝ} {u : H1R3} :
    u ∈ setB c K ↔ u ∈ massSphereS c ∧ gradNormSq u = 2 * K := by
  rw [setB_def]; rfl

theorem isClosed_setB (c K : ℝ) : IsClosed (setB c K) := by
  rw [setB_def]
  exact (isClosed_massSphereS c).inter (isClosed_eq continuous_gradNormSq continuous_const)

/-- Repaired Pohozaev manifold $V(c) = \{u \in S(c) \mid P(u) = 0\}$ (Lemma 2.1). -/
def pohozaevManifold (a b p c : ℝ) : Set H1R3 :=
  {u ∈ massSphereS c | kirchhoffP a b p u = 0}

theorem pohozaevManifold_def (a b p c : ℝ) :
    pohozaevManifold a b p c = {u ∈ massSphereS c | kirchhoffP a b p u = 0} := by rfl

@[simp, grind =]
theorem mem_pohozaevManifold_iff {a b p c : ℝ} {u : H1R3} :
    u ∈ pohozaevManifold a b p c ↔ u ∈ massSphereS c ∧ kirchhoffP a b p u = 0 := by
  rw [pohozaevManifold_def]; rfl

/-- Literal source set $\{u \in H^1(\mathbb{R}^3) \mid P(u) = 0\}$ from `main.tex:196`
omitting the mass constraint $u \in S(c)$. -/
def literalPohozaevSet (a b p : ℝ) : Set H1R3 :=
  {u : H1R3 | kirchhoffP a b p u = 0}

theorem literalPohozaevSet_def (a b p : ℝ) :
    literalPohozaevSet a b p = {u : H1R3 | kirchhoffP a b p u = 0} := by rfl

@[simp, grind =]
theorem mem_literalPohozaevSet_iff {a b p : ℝ} {u : H1R3} :
    u ∈ literalPohozaevSet a b p ↔ kirchhoffP a b p u = 0 := by
  rw [literalPohozaevSet_def]; rfl

/-- **Counterexample for `main.tex:196` (Lemma 2.1):**
Without the mass constraint $u \in S(c)$ inside $V(c)$, $0 \in V(c)$ with $E(0) = 0$ and
$\inf_{u \in V(c)} E(u) = 0 \le 0$, contradicting $\inf_{V(c)} E = m(c) = \gamma_c > 0$. -/
theorem errata_literalPohozaevSet_inf_nonpos {a b p : ℝ} (ha : 0 < a) (hp14 : 14 / 3 ≤ p) :
    (0 : H1R3) ∈ literalPohozaevSet a b p ∧
    kirchhoffEnergy a b p 0 = 0 ∧
    sInf (kirchhoffEnergy a b p '' literalPohozaevSet a b p) = 0 := by
  have hp0 : 0 < p := by linarith
  have h0_mem : (0 : H1R3) ∈ literalPohozaevSet a b p := by
    simp [literalPohozaevSet_def, kirchhoffP_zero a b hp0]
  have hE0 : kirchhoffEnergy a b p 0 = 0 := kirchhoffEnergy_zero a b hp0
  have hnonneg : ∀ u ∈ literalPohozaevSet a b p, 0 ≤ kirchhoffEnergy a b p u := by
    intro u hu
    rw [mem_literalPohozaevSet_iff] at hu
    have hdiff : kirchhoffEnergy a b p u =
        kirchhoffEnergy a b p u - (1 / 4 : ℝ) * kirchhoffP a b p u := by
      rw [hu, mul_zero, sub_zero]
    rw [hdiff, kirchhoffEnergy_def, kirchhoffP_def]
    have hc_eq : (betaP p / 4 - 1 / p) = (3 * p - 14) / (8 * p) := by
      rw [betaP_def]; field_simp [hp0.ne']; ring
    have halg : (a / 2 * gradNormSq u + b / 4 * (gradNormSq u) ^ 2 - 1 / p * lpIntegral p u -
          1 / 6 * lpIntegral 6 u) -
        1 / 4 * (a * gradNormSq u + b * (gradNormSq u) ^ 2 - betaP p * lpIntegral p u -
          lpIntegral 6 u) =
        (a / 4) * gradNormSq u + (betaP p / 4 - 1 / p) * lpIntegral p u +
          (1 / 12 : ℝ) * lpIntegral 6 u := by ring
    rw [halg, hc_eq]
    have hc_nn : 0 ≤ (3 * p - 14) / (8 * p) := div_nonneg (by linarith) (by positivity)
    exact add_nonneg (add_nonneg (mul_nonneg (by linarith) (gradNormSq_nonneg u))
      (mul_nonneg hc_nn (lpIntegral_nonneg p u))) (mul_nonneg (by norm_num) (lpIntegral_nonneg 6 u))
  have hsInf : sInf (kirchhoffEnergy a b p '' literalPohozaevSet a b p) = 0 := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact hnonneg u hu⟩
        ⟨0, h0_mem, hE0⟩
    · exact le_csInf ⟨kirchhoffEnergy a b p 0, ⟨0, h0_mem, rfl⟩⟩
        (by rintro _ ⟨u, hu, rfl⟩; exact hnonneg u hu)
  exact ⟨h0_mem, hE0, hsInf⟩

/-- Tangent space $T_u = \{h \in H^1(\mathbb{R}^3) \mid \langle u, h \rangle_{L^2} = 0\}$
along $S(c)$. -/
def tangentSpace (u : H1R3) : Submodule ℝ H1R3 where
  carrier := {h : H1R3 | ⟪TauCeti.W1p.value u.1, TauCeti.W1p.value h.1⟫_ℝ = 0}
  add_mem' {h₁ h₂} hh₁ hh₂ := by
    change ⟪TauCeti.W1p.value u.1, TauCeti.W1p.value (h₁ + h₂).1⟫_ℝ = 0
    rw [Submodule.coe_add, TauCeti.W1p.value_add, inner_add_right, hh₁, hh₂, add_zero]
  zero_mem' := by
    change ⟪TauCeti.W1p.value u.1, TauCeti.W1p.value (0 : H1R3).1⟫_ℝ = 0
    rw [Submodule.coe_zero, TauCeti.W1p.value_zero, inner_zero_right]
  smul_mem' c {h} hh := by
    change ⟪TauCeti.W1p.value u.1, TauCeti.W1p.value (c • h).1⟫_ℝ = 0
    rw [Submodule.coe_smul, TauCeti.W1p.value_smul, inner_smul_right, hh, mul_zero]

@[simp, grind =]
theorem mem_tangentSpace_iff {u h : H1R3} :
    h ∈ tangentSpace u ↔ ⟪TauCeti.W1p.value u.1, TauCeti.W1p.value h.1⟫_ℝ = 0 := by
  exact Iff.rfl

/-- Tangent space $\widetilde{T}_{(u, s)} = \{(z_1, z_2) \in \mathbb{H} \mid
\langle u, z_1 \rangle_{L^2} = 0\}$ along $S(c) \times \mathbb{R}$. -/
def auxTangentSpace (u : H1R3) : Submodule ℝ ProductH where
  carrier := {z : ProductH | z.fst ∈ tangentSpace u}
  add_mem' {_ _} hz₁ hz₂ := (tangentSpace u).add_mem hz₁ hz₂
  zero_mem' := (tangentSpace u).zero_mem
  smul_mem' c {_} hz := (tangentSpace u).smul_mem c hz

@[simp, grind =]
theorem mem_auxTangentSpace_iff {u : H1R3} {z : ProductH} :
    z ∈ auxTangentSpace u ↔ z.fst ∈ tangentSpace u := by
  exact Iff.rfl

/-- Mountain-pass path class $\Gamma_c$ on $S(c)$. -/
def mountainPassPaths (a b p c K : ℝ) : Set C(Icc (0 : ℝ) 1, H1R3) :=
  {h : C(Icc (0 : ℝ) 1, H1R3) |
    (∀ t, h t ∈ massSphereS c) ∧
    h ⟨0, by norm_num, by norm_num⟩ ∈ setA c K ∧
    h ⟨1, by norm_num, by norm_num⟩ ∈ sublevelSet a b p c 0}

theorem mountainPassPaths_def (a b p c K : ℝ) :
    mountainPassPaths a b p c K = {h : C(Icc (0 : ℝ) 1, H1R3) |
      (∀ t, h t ∈ massSphereS c) ∧
      h ⟨0, by norm_num, by norm_num⟩ ∈ setA c K ∧
      h ⟨1, by norm_num, by norm_num⟩ ∈ sublevelSet a b p c 0} := by rfl

/-- Auxiliary mountain-pass path class $\widetilde{\Gamma}_c$ on $S(c) \times \mathbb{R}$. -/
def auxMountainPassPaths (a b p c K : ℝ) : Set C(Icc (0 : ℝ) 1, ProductH) :=
  {h : C(Icc (0 : ℝ) 1, ProductH) |
    (∀ t, (h t).fst ∈ massSphereS c) ∧
    (h ⟨0, by norm_num, by norm_num⟩).fst ∈ setA c K ∧
    (h ⟨0, by norm_num, by norm_num⟩).snd = 0 ∧
    (h ⟨1, by norm_num, by norm_num⟩).fst ∈ sublevelSet a b p c 0 ∧
    (h ⟨1, by norm_num, by norm_num⟩).snd = 0}

theorem auxMountainPassPaths_def (a b p c K : ℝ) :
    auxMountainPassPaths a b p c K = {h : C(Icc (0 : ℝ) 1, ProductH) |
      (∀ t, (h t).fst ∈ massSphereS c) ∧
      (h ⟨0, by norm_num, by norm_num⟩).fst ∈ setA c K ∧
      (h ⟨0, by norm_num, by norm_num⟩).snd = 0 ∧
      (h ⟨1, by norm_num, by norm_num⟩).fst ∈ sublevelSet a b p c 0 ∧
      (h ⟨1, by norm_num, by norm_num⟩).snd = 0} := by rfl

/-- Radial mountain-pass path class $\Gamma_{c,r}$ on $S_r(c)$. -/
def radialMountainPassPaths (a b p c K : ℝ) : Set C(Icc (0 : ℝ) 1, H1R3) :=
  {h ∈ mountainPassPaths a b p c K | ∀ t, TauCeti.IsRadialW1p (h t).1}

theorem radialMountainPassPaths_def (a b p c K : ℝ) :
    radialMountainPassPaths a b p c K =
      {h ∈ mountainPassPaths a b p c K | ∀ t, TauCeti.IsRadialW1p (h t).1} := by rfl

/-- Radial auxiliary mountain-pass path class $\widetilde{\Gamma}_{c,r}$ on
$S_r(c) \times \mathbb{R}$. -/
def radialAuxMountainPassPaths (a b p c K : ℝ) : Set C(Icc (0 : ℝ) 1, ProductH) :=
  {h ∈ auxMountainPassPaths a b p c K | ∀ t, TauCeti.IsRadialW1p (h t).fst.1}

theorem radialAuxMountainPassPaths_def (a b p c K : ℝ) :
    radialAuxMountainPassPaths a b p c K =
      {h ∈ auxMountainPassPaths a b p c K | ∀ t, TauCeti.IsRadialW1p (h t).fst.1} := by rfl

/-- Mountain-pass minimax level
$\gamma_c = \inf_{h \in \Gamma_c} \max_{t \in [0, 1]} E(h(t))$. -/
def mountainPassLevel (a b p c K : ℝ) : ℝ :=
  sInf ((fun h : C(Icc (0 : ℝ) 1, H1R3) ↦
    sSup (range (fun t ↦ kirchhoffEnergy a b p (h t)))) ''
    mountainPassPaths a b p c K)

theorem mountainPassLevel_def (a b p c K : ℝ) :
    mountainPassLevel a b p c K =
      sInf ((fun h : C(Icc (0 : ℝ) 1, H1R3) ↦
        sSup (range (fun t ↦ kirchhoffEnergy a b p (h t)))) ''
        mountainPassPaths a b p c K) := by rfl

/-- Auxiliary mountain-pass minimax level
$\widetilde{\gamma}_c = \inf_{\widetilde{h} \in \widetilde{\Gamma}_c}
\max_{t \in [0, 1]} I(\widetilde{h}(t))$. -/
def auxMountainPassLevel (a b p c K : ℝ) : ℝ :=
  sInf ((fun h : C(Icc (0 : ℝ) 1, ProductH) ↦
      sSup (range (fun t ↦ auxiliaryFunctionalI a b p (h t)))) ''
    auxMountainPassPaths a b p c K)

theorem auxMountainPassLevel_def (a b p c K : ℝ) :
    auxMountainPassLevel a b p c K =
      sInf ((fun h : C(Icc (0 : ℝ) 1, ProductH) ↦
        sSup (range (fun t ↦ auxiliaryFunctionalI a b p (h t)))) ''
        auxMountainPassPaths a b p c K) := by rfl

/-- Radial mountain-pass minimax level $\gamma_{c,r}$. -/
def radialMountainPassLevel (a b p c K : ℝ) : ℝ :=
  sInf ((fun h : C(Icc (0 : ℝ) 1, H1R3) ↦
    sSup (range (fun t ↦ kirchhoffEnergy a b p (h t)))) ''
    radialMountainPassPaths a b p c K)

theorem radialMountainPassLevel_def (a b p c K : ℝ) :
    radialMountainPassLevel a b p c K =
      sInf ((fun h : C(Icc (0 : ℝ) 1, H1R3) ↦
        sSup (range (fun t ↦ kirchhoffEnergy a b p (h t)))) ''
        radialMountainPassPaths a b p c K) := by rfl

/-- Radial auxiliary mountain-pass minimax level $\widetilde{\gamma}_{c,r}$. -/
def radialAuxMountainPassLevel (a b p c K : ℝ) : ℝ :=
  sInf ((fun h : C(Icc (0 : ℝ) 1, ProductH) ↦
      sSup (range (fun t ↦ auxiliaryFunctionalI a b p (h t)))) ''
    radialAuxMountainPassPaths a b p c K)

theorem radialAuxMountainPassLevel_def (a b p c K : ℝ) :
    radialAuxMountainPassLevel a b p c K =
      sInf ((fun h : C(Icc (0 : ℝ) 1, ProductH) ↦
        sSup (range (fun t ↦ auxiliaryFunctionalI a b p (h t)))) ''
        radialAuxMountainPassPaths a b p c K) := by rfl

/-- Ground-state Pohozaev infimum $m(c) = \inf_{u \in V(c)} E(u)$. -/
def pohozaevInfimum (a b p c : ℝ) : ℝ :=
  sInf (kirchhoffEnergy a b p '' pohozaevManifold a b p c)

theorem pohozaevInfimum_def (a b p c : ℝ) :
    pohozaevInfimum a b p c = sInf (kirchhoffEnergy a b p '' pohozaevManifold a b p c) := by rfl

/-- Radial Pohozaev infimum $m_r(c) = \inf_{u \in V(c) \cap H_r^1(\mathbb{R}^3)} E(u)$. -/
def radialPohozaevInfimum (a b p c : ℝ) : ℝ :=
  sInf (kirchhoffEnergy a b p '' (pohozaevManifold a b p c ∩ (radialSubmodule : Set H1R3)))

theorem radialPohozaevInfimum_def (a b p c : ℝ) :
    radialPohozaevInfimum a b p c =
      sInf (kirchhoffEnergy a b p '' (pohozaevManifold a b p c ∩ (radialSubmodule : Set H1R3))) :=
  by rfl

end ConstraintSetsAndErrata

/-! ### Weak solutions, weighted action/Pohozaev functionals, and $\gamma^*_c$ -/

section WeakSolutionsAndThresholds

/-- Weak solution predicate for the Kirchhoff equation (Eq. (1.1)):
$-(a + b \|\nabla u\|_2^2) \Delta u = \lambda u + |u|^{p-2} u + u^5$ in $H^1(\mathbb{R}^3)$. -/
def IsWeakKirchhoffSol (a b p : ℝ) (u : H1R3) (lam : ℝ) : Prop :=
  ∀ phi : H1R3,
    (a + b * gradNormSq u) * ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient phi.1⟫_ℝ =
      lam * ⟪TauCeti.W1p.value u.1, TauCeti.W1p.value phi.1⟫_ℝ +
      (∫ x : R3, |TauCeti.W1p.value u.1 x| ^ (p - 2) *
        TauCeti.W1p.value u.1 x * TauCeti.W1p.value phi.1 x) +
      ∫ x : R3, (TauCeti.W1p.value u.1 x) ^ 5 * TauCeti.W1p.value phi.1 x

theorem isWeakKirchhoffSol_def (a b p : ℝ) (u : H1R3) (lam : ℝ) :
    IsWeakKirchhoffSol a b p u lam = (∀ phi : H1R3,
      (a + b * gradNormSq u) * ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient phi.1⟫_ℝ =
        lam * ⟪TauCeti.W1p.value u.1, TauCeti.W1p.value phi.1⟫_ℝ +
        (∫ x : R3, |TauCeti.W1p.value u.1 x| ^ (p - 2) *
          TauCeti.W1p.value u.1 x * TauCeti.W1p.value phi.1 x) +
        ∫ x : R3, (TauCeti.W1p.value u.1 x) ^ 5 * TauCeti.W1p.value phi.1 x) := by rfl

/-- Weak solution predicate for the frozen-coefficient limit equation (Eq. (4.5)):
$-(a + b A^2) \Delta v = \lambda v + |v|^{p-2} v + v^5$ in $H^1(\mathbb{R}^3)$. -/
def IsWeightedWeakEllipticSol (a b A p lam : ℝ) (v : H1R3) : Prop :=
  ∀ phi : H1R3,
    (a + b * A ^ 2) * ⟪TauCeti.W1p.gradient v.1, TauCeti.W1p.gradient phi.1⟫_ℝ -
      lam * ⟪TauCeti.W1p.value v.1, TauCeti.W1p.value phi.1⟫_ℝ -
      (∫ x : R3, |TauCeti.W1p.value v.1 x| ^ (p - 2) *
        TauCeti.W1p.value v.1 x * TauCeti.W1p.value phi.1 x) -
      (∫ x : R3, (TauCeti.W1p.value v.1 x) ^ 5 * TauCeti.W1p.value phi.1 x) = 0

theorem isWeightedWeakEllipticSol_def (a b A p lam : ℝ) (v : H1R3) :
    IsWeightedWeakEllipticSol a b A p lam v = (∀ phi : H1R3,
      (a + b * A ^ 2) * ⟪TauCeti.W1p.gradient v.1, TauCeti.W1p.gradient phi.1⟫_ℝ -
        lam * ⟪TauCeti.W1p.value v.1, TauCeti.W1p.value phi.1⟫_ℝ -
        (∫ x : R3, |TauCeti.W1p.value v.1 x| ^ (p - 2) *
          TauCeti.W1p.value v.1 x * TauCeti.W1p.value phi.1 x) -
        (∫ x : R3, (TauCeti.W1p.value v.1 x) ^ 5 * TauCeti.W1p.value phi.1 x) = 0) := by rfl

theorem isWeakKirchhoffSol_iff_weighted (a b p : ℝ) (u : H1R3) (lam : ℝ) :
    IsWeakKirchhoffSol a b p u lam ↔
      IsWeightedWeakEllipticSol a b ‖TauCeti.W1p.gradient u.1‖ p lam u := by
  rw [isWeakKirchhoffSol_def, isWeightedWeakEllipticSol_def, ← gradNormSq_def u]
  constructor <;> intro h phi <;> linarith [h phi]

private lemma nemytskii_memLp {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) (u : H1R3) :
    MemLp (fun x : R3 ↦ |TauCeti.W1p.value u.1 x| ^ (p - 2) * TauCeti.W1p.value u.1 x)
      (ENNReal.ofReal (p / (p - 1))) volume := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hq_pos : 0 < p / (p - 1) := div_pos hp0 hp1
  have hm := memLp_value_of_two_le_six hp2 hp6 u
  have hmeas : AEStronglyMeasurable
      (fun x : R3 ↦ |TauCeti.W1p.value u.1 x| ^ (p - 2) * TauCeti.W1p.value u.1 x) volume :=
    ((hm.aestronglyMeasurable.norm.aemeasurable.pow_const (p - 2)).aestronglyMeasurable).mul
      hm.aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq_pos.le]
  refine (integrable_abs_rpow_of_two_le_six hp2 hp6 u).congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  rcases eq_or_lt_of_le (abs_nonneg (TauCeti.W1p.value u.1 x)) with h0 | hpos
  · rw [← h0, Real.zero_rpow hp0.ne']
    by_cases h2 : p = 2
    · subst h2; norm_num
    · simp [Real.zero_rpow (sub_ne_zero.mpr h2), Real.zero_rpow hq_pos.ne']
  · have heq1 : |TauCeti.W1p.value u.1 x| ^ (p - 2) * |TauCeti.W1p.value u.1 x| =
        |TauCeti.W1p.value u.1 x| ^ (p - 1) := by
      conv_rhs => rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
    rw [heq1, ← Real.rpow_mul hpos.le]
    congr 1; field_simp [hp1.ne']

private lemma nemytskii_abs_integral_le {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) (u w : H1R3) :
    ∫ x : R3, |(|TauCeti.W1p.value u.1 x| ^ (p - 2) *
        TauCeti.W1p.value u.1 x * TauCeti.W1p.value w.1 x)| ≤
      (eLpNorm (fun x : R3 ↦ |TauCeti.W1p.value u.1 x| ^ (p - 2) * TauCeti.W1p.value u.1 x)
        (ENNReal.ofReal (p / (p - 1))) volume).toReal *
      (eLpNorm (TauCeti.W1p.value w.1 : R3 → ℝ) (ENNReal.ofReal p) volume).toReal := by
  let g : R3 → ℝ := fun x ↦ |TauCeti.W1p.value u.1 x| ^ (p - 2) * TauCeti.W1p.value u.1 x
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hq_pos : 0 < p / (p - 1) := div_pos hp0 hp1
  have hconj : (p / (p - 1)).HolderConjugate p := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [one_lt_div hp1]; linarith
    · field_simp [hp0.ne', hp1.ne']; ring
  have hg_mem := nemytskii_memLp hp2 hp6 u
  have hw_mem := memLp_value_of_two_le_six hp2 hp6 w
  have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Eventually.of_forall fun x ↦ abs_nonneg (g x))
    (Eventually.of_forall fun x ↦ abs_nonneg (TauCeti.W1p.value w.1 x))
    hg_mem.abs hw_mem.abs
  have hg_eq : (∫ x : R3, |g x| ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) =
      (eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume).toReal := by
    rw [hg_mem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hq_pos).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _),
      ENNReal.toReal_ofReal hq_pos.le, one_div]
    simp only [Real.norm_eq_abs]
    rfl
  have hw_eq : (∫ x : R3, |TauCeti.W1p.value w.1 x| ^ p) ^ (1 / p) =
      (eLpNorm (TauCeti.W1p.value w.1 : R3 → ℝ) (ENNReal.ofReal p) volume).toReal := by
    rw [hw_mem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _),
      ENNReal.toReal_ofReal hp0.le, one_div]
    simp only [Real.norm_eq_abs]
  have hcongr : ∫ x : R3, |g x * TauCeti.W1p.value w.1 x| =
      ∫ x : R3, |g x| * |TauCeti.W1p.value w.1 x| :=
    integral_congr_ae (Eventually.of_forall fun x ↦ abs_mul _ _)
  change ∫ x : R3, |g x * TauCeti.W1p.value w.1 x| ≤ _
  rw [hcongr, ← hg_eq, ← hw_eq]
  exact hhold

private lemma lipschitz_nemytskii_cont {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) (u : H1R3) :
    Continuous (fun w : H1R3 ↦
      ∫ x : R3, |TauCeti.W1p.value u.1 x| ^ (p - 2) *
        TauCeti.W1p.value u.1 x * TauCeti.W1p.value w.1 x) := by
  let g : R3 → ℝ := fun x ↦ |TauCeti.W1p.value u.1 x| ^ (p - 2) * TauCeti.W1p.value u.1 x
  let qE : ℝ≥0∞ := ENNReal.ofReal (p / (p - 1))
  let pE : ℝ≥0∞ := ENNReal.ofReal p
  obtain ⟨C_gn, _, hbd⟩ := TauCeti.exists_eLpNorm_value_le_of_two_le_le_six hp2 hp6
  have h_lip : ∀ w₁ w₂ : H1R3,
      |(∫ x : R3, g x * TauCeti.W1p.value w₁.1 x) -
       ∫ x : R3, g x * TauCeti.W1p.value w₂.1 x| ≤
        (eLpNorm g qE volume).toReal * C_gn * ‖w₁ - w₂‖ := fun w₁ w₂ ↦ by
    have hi1 : Integrable (fun x : R3 ↦ g x * TauCeti.W1p.value w₁.1 x) volume :=
      integrable_rpow_mul_value hp2 hp6 u w₁
    have hi2 : Integrable (fun x : R3 ↦ g x * TauCeti.W1p.value w₂.1 x) volume :=
      integrable_rpow_mul_value hp2 hp6 u w₂
    rw [← integral_sub hi1 hi2]
    have hsub := ae_eq_top_iff.mp (TauCeti.W1p.value_sub_ae w₁.1 w₂.1)
    have hdiff_ae : (fun x : R3 ↦ g x * TauCeti.W1p.value w₁.1 x -
        g x * TauCeti.W1p.value w₂.1 x) =ᵐ[volume]
        fun x ↦ g x * TauCeti.W1p.value (w₁ - w₂).1 x :=
      hsub.mono fun x hx ↦ by dsimp only; rw [Submodule.coe_sub, hx, Pi.sub_apply]; ring
    rw [integral_congr_ae hdiff_ae]
    have hreal := nemytskii_abs_integral_le hp2 hp6 u (w₁ - w₂)
    have hbd' := hbd (w₁ - w₂).1
    rw [← ofReal_norm] at hbd'
    have hnorm_sub : ‖(w₁ - w₂ : H1R3).1‖ = ‖w₁ - w₂‖ := rfl
    have hbd_real : (eLpNorm (TauCeti.W1p.value (w₁ - w₂).1 : R3 → ℝ) pE volume).toReal ≤
        (C_gn : ℝ) * ‖w₁ - w₂‖ := by
      rw [← hnorm_sub]
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.ofReal_lt_top).ne) hbd'
      rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal
        (norm_nonneg _)] at hto
    exact (abs_integral_le_integral_abs).trans (hreal.trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbd_real ENNReal.toReal_nonneg))
  exact (LipschitzWith.of_dist_le_mul (K := ((eLpNorm g qE volume).toReal * C_gn).toNNReal)
    (fun w₁ w₂ ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      change |(∫ x : R3, g x * TauCeti.W1p.value w₁.1 x) -
        ∫ x : R3, g x * TauCeti.W1p.value w₂.1 x| ≤ _
      exact (h_lip w₁ w₂).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _)))).continuous

private def weakKirchhoffResidual (a b p : ℝ) (u : H1R3) (lam : ℝ) (w : H1R3) : ℝ :=
  (a + b * gradNormSq u) * ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient w.1⟫_ℝ -
    lam * ⟪TauCeti.W1p.value u.1, TauCeti.W1p.value w.1⟫_ℝ -
    (∫ x : R3, |TauCeti.W1p.value u.1 x| ^ (p - 2) *
      TauCeti.W1p.value u.1 x * TauCeti.W1p.value w.1 x) -
    ∫ x : R3, (TauCeti.W1p.value u.1 x) ^ 5 * TauCeti.W1p.value w.1 x

private lemma continuous_weakKirchhoffResidual {a b p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6)
    (u : H1R3) (lam : ℝ) : Continuous (weakKirchhoffResidual a b p u lam) := by
  have hgrad_c := continuous_inner_gradient u
  have hval_c := continuous_inner_value u
  have h_nem_c := lipschitz_nemytskii_cont hp2 hp6 u
  have h_five_raw := lipschitz_nemytskii_cont (p := 6) (by norm_num) le_rfl u
  have h_five_c : Continuous (fun w : H1R3 ↦
      ∫ x : R3, (TauCeti.W1p.value u.1 x) ^ 5 * TauCeti.W1p.value w.1 x) := by
    refine h_five_raw.congr fun w ↦ integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hpow : |TauCeti.W1p.value u.1 x| ^ ((6 : ℝ) - 2) * TauCeti.W1p.value u.1 x =
        (TauCeti.W1p.value u.1 x) ^ 5 := by
      rw [show (6 : ℝ) - 2 = (4 : ℕ) by norm_num, Real.rpow_natCast,
        show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
      ring
    rw [hpow]
  exact (((continuous_const.mul hgrad_c).sub (continuous_const.mul hval_c)).sub h_nem_c).sub
    h_five_c

private lemma testFunction_nemytskii_congr {p : ℝ} (u : H1R3) (phi : 𝓓((⊤ : Opens R3), ℝ)) :
    (∫ x : R3, |TauCeti.W1p.value u.1 x| ^ (p - 2) * TauCeti.W1p.value u.1 x *
      TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi) x) =
      ∫ x : R3, |TauCeti.W1p.value u.1 x| ^ (p - 2) * TauCeti.W1p.value u.1 x * phi x :=
  integral_congr_ae ((TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) phi).mono
    fun x hx ↦ by dsimp only; exact congrArg (_ * ·) hx)

private lemma testFunction_five_congr (u : H1R3) (phi : 𝓓((⊤ : Opens R3), ℝ)) :
    (∫ x : R3, (TauCeti.W1p.value u.1 x) ^ 5 *
      TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi) x) =
      ∫ x : R3, (TauCeti.W1p.value u.1 x) ^ 5 * phi x :=
  integral_congr_ae ((TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) phi).mono
    fun x hx ↦ by dsimp only; exact congrArg (_ * ·) hx)

/-- Equivalence between `H^1(\mathbb{R}^3)` weak testing and $C_c^\infty(\mathbb{R}^3)$
test-function testing for `IsWeakKirchhoffSol` when $2 \le p \le 6$. -/
theorem isWeakKirchhoffSol_iff_testFunction {a b p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6)
    (u : H1R3) (lam : ℝ) :
    IsWeakKirchhoffSol a b p u lam ↔ ∀ phi : 𝓓((⊤ : Opens R3), ℝ),
      (a + b * gradNormSq u) *
        ⟪TauCeti.W1p.gradient u.1,
          TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi)⟫_ℝ =
        lam * ⟪TauCeti.W1p.value u.1,
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi)⟫_ℝ +
        (∫ x : R3, |TauCeti.W1p.value u.1 x| ^ (p - 2) * TauCeti.W1p.value u.1 x * phi x) +
        ∫ x : R3, (TauCeti.W1p.value u.1 x) ^ 5 * phi x := by
  rw [isWeakKirchhoffSol_def]
  constructor
  · intro h phi
    have h1 := h ⟨TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
    change (a + b * gradNormSq u) *
        ⟪TauCeti.W1p.gradient u.1,
          TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi)⟫_ℝ =
      lam * ⟪TauCeti.W1p.value u.1,
        TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi)⟫_ℝ +
      (∫ x : R3, |TauCeti.W1p.value u.1 x| ^ (p - 2) * TauCeti.W1p.value u.1 x *
        TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi) x) +
      ∫ x : R3, (TauCeti.W1p.value u.1 x) ^ 5 *
        TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi) x at h1
    rwa [testFunction_nemytskii_congr u phi, testFunction_five_congr u phi] at h1
  · intro h w
    have hdense := TauCeti.W1p.denseRange_ofTestFunctionₗ_top (E := R3) (mu := volume) (p := 2)
      ENNReal.ofNat_ne_top
    let emb : 𝓓((⊤ : Opens R3), ℝ) → H1R3 := fun phi ↦
      ⟨TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
    have h_sub : ∀ phi : 𝓓((⊤ : Opens R3), ℝ), weakKirchhoffResidual a b p u lam (emb phi) = 0 := by
      intro phi
      change (a + b * gradNormSq u) *
          ⟪TauCeti.W1p.gradient u.1,
            TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi)⟫_ℝ -
        lam * ⟪TauCeti.W1p.value u.1,
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi)⟫_ℝ -
        (∫ x : R3, |TauCeti.W1p.value u.1 x| ^ (p - 2) * TauCeti.W1p.value u.1 x *
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi) x) -
        (∫ x : R3, (TauCeti.W1p.value u.1 x) ^ 5 *
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi) x) = 0
      rw [testFunction_nemytskii_congr u phi, testFunction_five_congr u phi]
      linarith [h phi]
    have hw_mem : w ∈ closure (Set.range emb) := by
      rw [Metric.mem_closure_range_iff]
      intro ε hε
      obtain ⟨phi, hphi⟩ := Metric.mem_closure_range_iff.mp (hdense w.1) ε hε
      exact ⟨phi, hphi⟩
    have hL0 : weakKirchhoffResidual a b p u lam w = 0 :=
      closure_minimal (by rintro _ ⟨phi, rfl⟩; exact h_sub phi)
        (isClosed_eq (continuous_weakKirchhoffResidual hp2 hp6 u lam) continuous_const) hw_mem
    unfold weakKirchhoffResidual at hL0
    linarith

/-- Weighted action functional $J_\lambda(u)$ (Section 4, Step 3). -/
def weightedActionJ (a b A p lam : ℝ) (u : H1R3) : ℝ :=
  (a / 2) * gradNormSq u - (lam / 2) * l2NormSq u + (b * A ^ 2 / 2) * gradNormSq u -
    (1 / p) * lpIntegral p u - (1 / 6) * lpIntegral 6 u

theorem weightedActionJ_def (a b A p lam : ℝ) (u : H1R3) :
    weightedActionJ a b A p lam u =
      (a / 2) * gradNormSq u - (lam / 2) * l2NormSq u + (b * A ^ 2 / 2) * gradNormSq u -
        (1 / p) * lpIntegral p u - (1 / 6) * lpIntegral 6 u := by rfl

/-- Weighted Pohozaev functional $P_\lambda(u)$ (Eq. (4.6)). -/
def weightedPohozaevP (a b A p lam : ℝ) (u : H1R3) : ℝ :=
  (a / 2) * gradNormSq u - (3 * lam / 2) * l2NormSq u + (b * A ^ 2 / 2) * gradNormSq u -
    (3 / p) * lpIntegral p u - (1 / 2) * lpIntegral 6 u

theorem weightedPohozaevP_def (a b A p lam : ℝ) (u : H1R3) :
    weightedPohozaevP a b A p lam u =
      (a / 2) * gradNormSq u - (3 * lam / 2) * l2NormSq u + (b * A ^ 2 / 2) * gradNormSq u -
        (3 / p) * lpIntegral p u - (1 / 2) * lpIntegral 6 u := by rfl

/-- Critical energy threshold
$\gamma^*_c = \frac{ab S^3}{4} + \frac{b^3 S^6}{24} + \frac{(4a S + b^2 S^4)^{3/2}}{24}$
(Lemma 3.6). -/
def gammaStar (a b : ℝ) : ℝ :=
  a * b * sobolevBestConstS ^ 3 / 4 + b ^ 3 * sobolevBestConstS ^ 6 / 24 +
    (4 * a * sobolevBestConstS + b ^ 2 * sobolevBestConstS ^ 4) ^ ((3 : ℝ) / 2) / 24

theorem gammaStar_def (a b : ℝ) :
    gammaStar a b = a * b * sobolevBestConstS ^ 3 / 4 + b ^ 3 * sobolevBestConstS ^ 6 / 24 +
      (4 * a * sobolevBestConstS + b ^ 2 * sobolevBestConstS ^ 4) ^ ((3 : ℝ) / 2) / 24 := by rfl

theorem gammaStar_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < gammaStar a b := by
  rw [gammaStar_def]
  have hS := sobolevBestConstS_pos
  positivity

end WeakSolutionsAndThresholds

end Papers.arxiv_2103_07174
