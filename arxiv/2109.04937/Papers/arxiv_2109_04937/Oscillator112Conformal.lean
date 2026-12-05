module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose F. Carinena, Manuel F. Ranada, Mariano
   Santander, "Superintegrability of 3-dimensional Hamiltonian systems with conformally
   Euclidean metrics. Oscillator-related and Kepler-related systems", arXiv:2109.04937v1,
   https://arxiv.org/abs/2109.04937. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04937.Oscillator112Euclidean

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Conformally Euclidean 1:1:2 Anisotropic Oscillator (`H_μ`)

Formalization under standard Lean axioms of the conformal multiplier $\mu = (1 - \lambda f)^{-1}$,
Lagrangian $L_\mu$, Hamiltonian $H_\mu = \mu H_{k234}$, deformed Cartesian quadratic integrals
$(K_{1\lambda}, K_{2\lambda}, K_{3\lambda})$, $\lambda$-independent fourth integral $K_4 = K_{J3}$,
deformed Runge–Lenz observables $(K_{RL1\mu}, K_{RL2\mu})$, coupled Poisson brackets, complex
factorization $(M_{1\mu}, M_{2\mu})$, cubic integral $K_{5\lambda}$, quartic integrals
$(K_{6a\lambda}, K_{6b\lambda}, K_{6c\lambda})$, symmetric matrix $[M_{K6\lambda}]$, Euclidean
limits $\lambda \to 0$, and the sign witness for `K_{5λ}` versus `Im(M_{1μ} M_{2μ}^*)` from
Section 3.2 of J. F. Cariñena, M. F. Rañada, and M. Santander, *Superintegrability of 3-dimensional
Hamiltonian systems with conformally Euclidean metrics. Oscillator-related and Kepler-related
systems* (`arXiv:2109.04937v1`). Functional dependence of $K_{5\lambda}$ and maximal
superintegrability (Proposition 4) are proved in `Oscillator112ConformalSuperint`.

## Main declarations

- **Conformal multiplier & domain**: `anisoF`, `anisoDenom`, `anisoMu`, `anisoPhaseDomain`,
  `anisoOctant`, `isPreconnected_anisoOctant`.
- **Lagrangian, Hamiltonian & quadratic integrals**: `lagrangian112Mu`, `ham112Mu`, `ham112MuOn`,
  `ham112Mu_eq_mul_hamK234`, `tendsto_ham112Mu_zero`, `k1Lam`, `k2Lam`, `k3Lam`, `k123Lam`,
  `k123LamOn`, `k1Lam_add_k2Lam_add_k3Lam`, `isFirstIntegral_k123Lam`, `poissonBracket_k123Lam`,
  `isFirstIntegral_k4Aniso_ham112Mu`.
- **Deformed Runge–Lenz & coupled brackets**: `kRL1Mu`, `kRL2Mu`, `lamMu`, `tendsto_kRL1Mu_zero`,
  `tendsto_kRL2Mu_zero`, `poissonBracket_kRL1Mu_ham112Mu`, `poissonBracket_xpxDivZ_ham112Mu`,
  `poissonBracket_kRL2Mu_ham112Mu`, `poissonBracket_ypyDivZ_ham112Mu`.
- **Complex method, cubic `K_{5λ}`, quartics `K_{6xλ}`, matrix & sign witness**: `m1Mu`, `m2Mu`,
  `k5RawLam`, `k5Lam`, `k6aLam`, `k6bLam`, `k6cLam`, `matK6Lam`, `matK6Lam_isSymm`, `matK6Lam_det`,
  `matK6Lam_det_eq_k5Lam_sq`, `im_m1Mu_mul_star_m2Mu_eq_neg_k5Lam`, `erratum_eq32_im_ne_k5Lam`,
  `tendsto_k6aLam_zero`, `tendsto_k6bLam_zero`, `tendsto_k6cLam_zero`.
-/

public section

open Filter Function Module Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2109_04937

/-! ### 1. Anisotropic Conformal Multiplier and Phase-Space Domain -/

section ConformalDomain

private lemma contDiff_qCoord_conf (i : Fin 3) : ContDiff ℝ ω (fun u : Phase3 ↦ u.1 i) := by
  have h : (fun u : Phase3 ↦ u.1 i) = qProj i := funext fun u ↦ (qProj_apply i u).symm
  rw [h]; exact (qProj i).contDiff

private lemma hasFDerivAt_zero_phase (u : Phase3) :
    HasFDerivAt (fun _ : Phase3 ↦ (0 : ℝ)) ((innerSL ℝ (0 : E3)).coprod 0) u := by
  refine (hasFDerivAt_const (0 : ℝ) u).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp

/-- Anisotropic quadratic form `f(q) = x² + y² + 4 z²` governing the conformal multiplier. -/
def anisoF (q : E3) : ℝ := q 0 ^ 2 + q 1 ^ 2 + 4 * q 2 ^ 2

/-- Definitional expansion of `anisoF`. -/
theorem anisoF_def (q : E3) : anisoF q = q 0 ^ 2 + q 1 ^ 2 + 4 * q 2 ^ 2 := by rfl

/-- Nonnegativity of `anisoF`. -/
theorem anisoF_nonneg (q : E3) : 0 ≤ anisoF q := by rw [anisoF_def]; positivity

/-- Sign-reflection invariance of `anisoF`. -/
theorem anisoF_signReflect (b : Fin 3 → Bool) (u : Phase3) :
    anisoF (signReflect b u).1 = anisoF u.1 := by
  simp only [anisoF_def, signReflect_fst, mul_pow, signCoord_sq, one_mul]

/-- Conformal denominator `1 - λ (x² + y² + 4 z²)`. -/
def anisoDenom (lam : ℝ) (q : E3) : ℝ := 1 - lam * anisoF q

/-- Definitional expansion of `anisoDenom`. -/
theorem anisoDenom_def (lam : ℝ) (q : E3) : anisoDenom lam q = 1 - lam * anisoF q := by rfl

/-- At `λ = 0`, `anisoDenom` is identically `1`. -/
@[simp] theorem anisoDenom_zero (q : E3) : anisoDenom 0 q = 1 := by simp [anisoDenom]

/-- Sign-reflection invariance of `anisoDenom`. -/
theorem anisoDenom_signReflect (lam : ℝ) (b : Fin 3 → Bool) (u : Phase3) :
    anisoDenom lam (signReflect b u).1 = anisoDenom lam u.1 := by
  simp only [anisoDenom_def, anisoF_signReflect]

/-- Conformal multiplier `μ = 1 / (1 - λ (x² + y² + 4 z²))`. -/
def anisoMu (lam : ℝ) (q : E3) : ℝ := 1 / anisoDenom lam q

/-- Definitional expansion of `anisoMu`. -/
theorem anisoMu_def (lam : ℝ) (q : E3) : anisoMu lam q = 1 / anisoDenom lam q := by rfl

/-- At `λ = 0`, `anisoMu` is identically `1`. -/
@[simp] theorem anisoMu_zero (q : E3) : anisoMu 0 q = 1 := by simp [anisoMu]

/-- Sign-reflection invariance of `anisoMu`. -/
theorem anisoMu_signReflect (lam : ℝ) (b : Fin 3 → Bool) (u : Phase3) :
    anisoMu lam (signReflect b u).1 = anisoMu lam u.1 := by
  simp only [anisoMu_def, anisoDenom_signReflect]

/-- Configuration-space gradient `∇_q f = (2x, 2y, 8z)` of `anisoF`. -/
def anisoFGrad (q : E3) : E3 := (2 * q 0) • e3 0 + (2 * q 1) • e3 1 + (8 * q 2) • e3 2

/-- Definitional expansion of `anisoFGrad`. -/
theorem anisoFGrad_def (q : E3) :
    anisoFGrad q = (2 * q 0) • e3 0 + (2 * q 1) • e3 1 + (8 * q 2) • e3 2 := by rfl

/-- Real-analyticity of `u ↦ anisoF u.1` on `Phase3`. -/
theorem contDiff_anisoF_phase : ContDiff ℝ ω (fun u : Phase3 ↦ anisoF u.1) := by
  rw [show (fun u : Phase3 ↦ anisoF u.1) = fun u ↦ u.1 0 ^ 2 + u.1 1 ^ 2 + 4 * u.1 2 ^ 2 from
    funext fun u ↦ anisoF_def u.1]
  exact (((contDiff_qCoord_conf 0).pow 2).add ((contDiff_qCoord_conf 1).pow 2)).add
    (contDiff_const.mul ((contDiff_qCoord_conf 2).pow 2))

/-- Real-analyticity of `u ↦ anisoDenom lam u.1` on `Phase3`. -/
theorem contDiff_anisoDenom_phase (lam : ℝ) :
    ContDiff ℝ ω (fun u : Phase3 ↦ anisoDenom lam u.1) :=
  contDiff_const.sub (contDiff_const.mul contDiff_anisoF_phase)

/-- Open phase-space domain `{u : Phase3 | x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ 0 < 1 - λ f(q)}`. -/
def anisoPhaseDomain (lam : ℝ) : TopologicalSpace.Opens Phase3 :=
  ⟨{u : Phase3 | u.1 0 ≠ 0 ∧ u.1 1 ≠ 0 ∧ u.1 2 ≠ 0 ∧ 0 < anisoDenom lam u.1}, by
    have h0 : IsOpen {u : Phase3 | u.1 0 ≠ 0} :=
      isOpen_ne.preimage (contDiff_qCoord_conf 0).continuous
    have h1 : IsOpen {u : Phase3 | u.1 1 ≠ 0} :=
      isOpen_ne.preimage (contDiff_qCoord_conf 1).continuous
    have h2 : IsOpen {u : Phase3 | u.1 2 ≠ 0} :=
      isOpen_ne.preimage (contDiff_qCoord_conf 2).continuous
    have h3 : IsOpen {u : Phase3 | 0 < anisoDenom lam u.1} :=
      isOpen_Ioi.preimage (contDiff_anisoDenom_phase lam).continuous
    simpa only [Set.ofPred_and] using h0.inter (h1.inter (h2.inter h3))⟩

/-- Membership characterization for `anisoPhaseDomain`. -/
@[simp, grind =]
theorem mem_anisoPhaseDomain_iff (lam : ℝ) (u : Phase3) :
    u ∈ anisoPhaseDomain lam ↔
      u.1 0 ≠ 0 ∧ u.1 1 ≠ 0 ∧ u.1 2 ≠ 0 ∧ 0 < anisoDenom lam u.1 := by rfl

/-- Every point of `anisoPhaseDomain lam` has nonzero position coordinates. -/
theorem anisoPhaseDomain_coord_ne_zero {lam : ℝ} {u : Phase3} (hu : u ∈ anisoPhaseDomain lam)
    (i : Fin 3) : u.1 i ≠ 0 := by rw [mem_anisoPhaseDomain_iff] at hu; fin_cases i <;> tauto

/-- Positivity of `anisoDenom lam` on `anisoPhaseDomain lam`. -/
theorem anisoPhaseDomain_denom_pos {lam : ℝ} {u : Phase3} (hu : u ∈ anisoPhaseDomain lam) :
    0 < anisoDenom lam u.1 := ((mem_anisoPhaseDomain_iff lam u).1 hu).2.2.2

/-- Nonvanishing of `anisoDenom lam` on `anisoPhaseDomain lam`. -/
theorem anisoPhaseDomain_denom_ne_zero {lam : ℝ} {u : Phase3} (hu : u ∈ anisoPhaseDomain lam) :
    anisoDenom lam u.1 ≠ 0 := (anisoPhaseDomain_denom_pos hu).ne'

/-- Inclusion `anisoPhaseDomain lam ⊆ octantPhaseDomain`. -/
theorem anisoPhaseDomain_subset_octantPhaseDomain (lam : ℝ) :
    (anisoPhaseDomain lam : Set Phase3) ⊆ octantPhaseDomain := fun u hu ↦
  (mem_octantPhaseDomain_iff u).2 ⟨anisoPhaseDomain_coord_ne_zero hu 0,
    anisoPhaseDomain_coord_ne_zero hu 1, anisoPhaseDomain_coord_ne_zero hu 2⟩

/-- Convexity of the configuration locus `{q : E3 | 0 < 1 - λ (x² + y² + 4 z²)}` for all `λ : ℝ`. -/
theorem convex_anisoDenom_pos (lam : ℝ) : Convex ℝ {q : E3 | 0 < anisoDenom lam q} := by
  rcases le_or_gt lam 0 with hlam | hlam
  · have huniv : {q : E3 | 0 < anisoDenom lam q} = Set.univ := by
      ext q; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, anisoDenom_def]
      nlinarith [anisoF_nonneg q]
    rw [huniv]; exact convex_univ
  · intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, anisoDenom_def, anisoF_def, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul] at hq₁ hq₂ ⊢
    have hsq : ∀ t₁ t₂ : ℝ, (a * t₁ + b * t₂) ^ 2 ≤ a * t₁ ^ 2 + b * t₂ ^ 2 := fun t₁ t₂ ↦ by
      have hid : a * t₁ ^ 2 + b * t₂ ^ 2 - (a * t₁ + b * t₂) ^ 2 =
          a * b * (t₁ - t₂) ^ 2 + (1 - (a + b)) * (a * t₁ ^ 2 + b * t₂ ^ 2) := by ring
      rw [hab, sub_self, zero_mul, add_zero] at hid
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (t₁ - t₂))]
    have hF := add_le_add (add_le_add (hsq (q₁ 0) (q₂ 0)) (hsq (q₁ 1) (q₂ 1)))
      (mul_le_mul_of_nonneg_left (hsq (q₁ 2) (q₂ 2)) (by norm_num : (0 : ℝ) ≤ 4))
    have hmul := mul_le_mul_of_nonneg_left hF hlam.le
    rcases eq_or_lt_of_le ha with rfl | _ <;> nlinarith

/-- Sign-selected strict octant inside `anisoPhaseDomain lam`. -/
def anisoOctant (lam : ℝ) (ε : Fin 3 → Bool) : Set Phase3 :=
  octantPhaseSet ε (fun q ↦ 0 < anisoDenom lam q)

/-- Definitional formula for `anisoOctant`. -/
theorem anisoOctant_def (lam : ℝ) (ε : Fin 3 → Bool) :
    anisoOctant lam ε = octantPhaseSet ε (fun q ↦ 0 < anisoDenom lam q) := by rfl

/-- Membership characterization for `anisoOctant`. -/
@[simp, grind =]
theorem mem_anisoOctant_iff (lam : ℝ) (ε : Fin 3 → Bool) (u : Phase3) :
    u ∈ anisoOctant lam ε ↔
      (∀ i : Fin 3, if ε i then 0 < u.1 i else u.1 i < 0) ∧ 0 < anisoDenom lam u.1 := by
  simp [anisoOctant]

/-- Each octant `anisoOctant lam ε` is open in `Phase3`. -/
theorem isOpen_anisoOctant (lam : ℝ) (ε : Fin 3 → Bool) : IsOpen (anisoOctant lam ε) := by
  have hcont : Continuous (fun q : E3 ↦ anisoDenom lam q) := by
    rw [show (fun q : E3 ↦ anisoDenom lam q) =
        fun q ↦ 1 - lam * (coord 0 q ^ 2 + coord 1 q ^ 2 + 4 * coord 2 q ^ 2) by
      ext q; simp [anisoDenom_def, anisoF_def]]
    exact continuous_const.sub (continuous_const.mul
      ((((contDiff_coord 0).continuous.pow 2).add ((contDiff_coord 1).continuous.pow 2)).add
        (continuous_const.mul ((contDiff_coord 2).continuous.pow 2))))
  exact isOpen_octantPhaseSet ε (isOpen_Ioi.preimage hcont)

/-- Each octant `anisoOctant lam ε` is preconnected for every `λ : ℝ`. -/
theorem isPreconnected_anisoOctant (lam : ℝ) (ε : Fin 3 → Bool) :
    IsPreconnected (anisoOctant lam ε) :=
  isPreconnected_octantPhaseSet_convex ε (convex_anisoDenom_pos lam)

/-- Inclusion of each sign octant in `anisoPhaseDomain lam`. -/
theorem anisoOctant_subset_anisoPhaseDomain (lam : ℝ) (ε : Fin 3 → Bool) :
    anisoOctant lam ε ⊆ anisoPhaseDomain lam := fun u hu ↦ by
  rw [mem_anisoOctant_iff] at hu
  have hne : ∀ i : Fin 3, u.1 i ≠ 0 := fun i ↦ by
    have h := hu.1 i; cases hε : ε i <;> simp only [hε, Bool.false_eq_true, ↓reduceIte] at h
    · exact ne_of_lt h
    · exact ne_of_gt h
  exact (mem_anisoPhaseDomain_iff lam u).2 ⟨hne 0, hne 1, hne 2, hu.2⟩

/-- The eight sign octants cover `anisoPhaseDomain lam`. -/
theorem anisoPhaseDomain_subset_iUnion (lam : ℝ) :
    (anisoPhaseDomain lam : Set Phase3) ⊆ ⋃ ε : Fin 3 → Bool, anisoOctant lam ε := fun u hu ↦ by
  obtain ⟨ε, hε⟩ := exists_octantPhaseSet_of_ne_zero (P := fun q ↦ 0 < anisoDenom lam q)
    (anisoPhaseDomain_coord_ne_zero hu) (anisoPhaseDomain_denom_pos hu)
  exact Set.mem_iUnion.2 ⟨ε, hε⟩

/-- Fréchet derivative of `u ↦ anisoF u.1` on `Phase3`. -/
theorem hasFDerivAt_anisoF_phase (u : Phase3) :
    HasFDerivAt (fun y : Phase3 ↦ anisoF y.1) ((innerSL ℝ (anisoFGrad u.1)).coprod 0) u := by
  rw [show (fun y : Phase3 ↦ anisoF y.1) = fun y ↦ y.1 0 ^ 2 + y.1 1 ^ 2 + 4 * y.1 2 ^ 2 from
    funext fun y ↦ anisoF_def y.1]
  refine (((hasFDerivAt_qSq 0 u).add (hasFDerivAt_qSq 1 u)).add
    ((hasFDerivAt_qSq 2 u).const_mul 4)).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [anisoFGrad_def, add_apply, smul_apply, ContinuousLinearMap.coprod_apply,
    innerSL_apply_apply, zero_apply, add_zero, smul_eq_mul, inner_add_left, inner_smul_left,
    inner_e3_left, conj_trivial]; ring

/-- Fréchet derivative of `u ↦ anisoMu lam u.1` whenever `anisoDenom lam u.1 ≠ 0`. -/
theorem hasFDerivAt_anisoMu_phase (lam : ℝ) {u : Phase3} (hD : anisoDenom lam u.1 ≠ 0) :
    HasFDerivAt (fun y : Phase3 ↦ anisoMu lam y.1)
      ((innerSL ℝ ((lam * anisoMu lam u.1 ^ 2) • anisoFGrad u.1)).coprod 0) u := by
  have hden : HasFDerivAt (fun y : Phase3 ↦ anisoDenom lam y.1)
      ((-lam) • ((innerSL ℝ (anisoFGrad u.1)).coprod 0)) u :=
    ((hasFDerivAt_const (1 : ℝ) u).sub ((hasFDerivAt_anisoF_phase u).const_mul lam)).congr_fderiv
      (ContinuousLinearMap.ext fun ξ ↦ by simp [smul_eq_mul])
  rw [show (fun y : Phase3 ↦ anisoMu lam y.1) = fun y ↦ (anisoDenom lam y.1)⁻¹ from
    funext fun y ↦ by simp [anisoMu_def]]
  refine ((hasDerivAt_inv hD).comp_hasFDerivAt u hden).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [anisoMu_def, smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
    zero_apply, add_zero, smul_eq_mul, inner_smul_left, conj_trivial]; field_simp [hD]

/-- Real-analyticity of `u ↦ anisoMu lam u.1` on `anisoPhaseDomain lam`. -/
theorem contDiffOn_anisoMu_phase (lam : ℝ) :
    ContDiffOn ℝ ω (fun y : Phase3 ↦ anisoMu lam y.1) (anisoPhaseDomain lam) :=
  contDiffOn_const.div (contDiff_anisoDenom_phase lam).contDiffOn fun _ hu ↦
    anisoPhaseDomain_denom_ne_zero hu

end ConformalDomain

/-! ### 2. Conformal Lagrangian, Hamiltonian `H_μ`, and Quadratic Integrals -/

section ConformalHamiltonianAndQuadratics

/-- Conformal 1:1:2 oscillator Lagrangian `L_μ` (Section 3.2, `main.tex:661`). -/
def lagrangian112Mu (lam k₁ k₂ k₃ k₄ : ℝ) (qv : Phase3) : ℝ :=
  (1 / 2 : ℝ) * anisoDenom lam qv.1 * (qv.2 0 ^ 2 + qv.2 1 ^ 2 + qv.2 2 ^ 2) -
    (k₁ * anisoF qv.1 / anisoDenom lam qv.1 +
      (k₂ / qv.1 0 ^ 2 + k₃ / qv.1 1 ^ 2 + k₄ / qv.1 2 ^ 2) / anisoDenom lam qv.1)

/-- Definitional expansion of `lagrangian112Mu`. -/
theorem lagrangian112Mu_def (lam k₁ k₂ k₃ k₄ : ℝ) (qv : Phase3) :
    lagrangian112Mu lam k₁ k₂ k₃ k₄ qv =
      (1 / 2 : ℝ) * anisoDenom lam qv.1 * (qv.2 0 ^ 2 + qv.2 1 ^ 2 + qv.2 2 ^ 2) -
        (k₁ * anisoF qv.1 / anisoDenom lam qv.1 +
          (k₂ / qv.1 0 ^ 2 + k₃ / qv.1 1 ^ 2 + k₄ / qv.1 2 ^ 2) / anisoDenom lam qv.1) := by rfl

/-- Conformal 1:1:2 oscillator Hamiltonian `H_μ = μ H_{k234}` (`main.tex:667,672`). -/
def ham112Mu (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) : ℝ :=
  anisoMu lam u.1 * hamK234 k₁ k₂ k₃ k₄ u

/-- Definitional expansion `H_μ = μ H_{k234}`. -/
theorem ham112Mu_eq_mul_hamK234 (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    ham112Mu lam k₁ k₂ k₃ k₄ u = anisoMu lam u.1 * hamK234 k₁ k₂ k₃ k₄ u := by rfl

/-- Explicit coordinate formula for `H_μ` matching `main.tex:672`. -/
theorem ham112Mu_eq_explicit (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    ham112Mu lam k₁ k₂ k₃ k₄ u =
      (1 / 2 : ℝ) * ((u.2 0 ^ 2 + u.2 1 ^ 2 + u.2 2 ^ 2) / anisoDenom lam u.1) +
        (k₁ * anisoF u.1 / anisoDenom lam u.1 +
          (k₂ / u.1 0 ^ 2 + k₃ / u.1 1 ^ 2 + k₄ / u.1 2 ^ 2) / anisoDenom lam u.1) := by
  simp only [ham112Mu, anisoMu_def, anisoF_def, hamK234_def]; ring

/-- Restriction of `ham112Mu` to `anisoPhaseDomain lam`. -/
def ham112MuOn (lam k₁ k₂ k₃ k₄ : ℝ) (u : anisoPhaseDomain lam) : ℝ :=
  ham112Mu lam k₁ k₂ k₃ k₄ u.1

/-- Evaluation lemma for `ham112MuOn`. -/
@[simp, grind =]
theorem ham112MuOn_apply (lam k₁ k₂ k₃ k₄ : ℝ) (u : anisoPhaseDomain lam) :
    ham112MuOn lam k₁ k₂ k₃ k₄ u = ham112Mu lam k₁ k₂ k₃ k₄ u.1 := by rfl

/-- Setting `λ = 0` in `ham112Mu` recovers `hamK234`. -/
theorem ham112Mu_zero_eq_hamK234 (k₁ k₂ k₃ k₄ : ℝ) :
    ham112Mu 0 k₁ k₂ k₃ k₄ = hamK234 k₁ k₂ k₃ k₄ := by ext u; simp [ham112Mu]

/-- Euclidean limit `lim_{λ → 0} H_μ = H_{k234}` (`main.tex:668`). -/
theorem tendsto_ham112Mu_zero (k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    Filter.Tendsto (fun lam ↦ ham112Mu lam k₁ k₂ k₃ k₄ u) (nhds 0)
      (nhds (hamK234 k₁ k₂ k₃ k₄ u)) := by
  have hc : ContinuousAt (fun lam : ℝ ↦ ham112Mu lam k₁ k₂ k₃ k₄ u) 0 := by
    unfold ham112Mu anisoMu anisoDenom; fun_prop (disch := norm_num)
  simpa [ham112Mu] using hc.tendsto

/-- Sign-reflection invariance of `ham112Mu`. -/
theorem ham112Mu_signReflect (lam k₁ k₂ k₃ k₄ : ℝ) (b : Fin 3 → Bool) (u : Phase3) :
    ham112Mu lam k₁ k₂ k₃ k₄ (signReflect b u) = ham112Mu lam k₁ k₂ k₃ k₄ u := by
  simp only [ham112Mu, anisoMu_signReflect, hamK234_def, signReflect_fst, signReflect_snd,
    mul_pow, signCoord_sq, one_mul]

/-- Position gradient `∇_q H_μ` of `ham112Mu`. -/
def ham112MuGradQ (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) : E3 :=
  anisoMu lam u.1 • hamK234GradQ k₁ k₂ k₃ k₄ u +
    (hamK234 k₁ k₂ k₃ k₄ u * lam * anisoMu lam u.1 ^ 2) • anisoFGrad u.1

/-- Definitional expansion of `ham112MuGradQ`. -/
theorem ham112MuGradQ_def (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    ham112MuGradQ lam k₁ k₂ k₃ k₄ u =
      anisoMu lam u.1 • hamK234GradQ k₁ k₂ k₃ k₄ u +
        (hamK234 k₁ k₂ k₃ k₄ u * lam * anisoMu lam u.1 ^ 2) • anisoFGrad u.1 := by rfl

/-- Explicit Fréchet derivative of `ham112Mu` on `anisoPhaseDomain lam`. -/
theorem hasFDerivAt_ham112Mu (lam k₁ k₂ k₃ k₄ : ℝ) {u : Phase3} (hu : u ∈ anisoPhaseDomain lam) :
    HasFDerivAt (ham112Mu lam k₁ k₂ k₃ k₄)
      ((innerSL ℝ (ham112MuGradQ lam k₁ k₂ k₃ k₄ u)).coprod
        (innerSL ℝ (anisoMu lam u.1 • u.2))) u := by
  have hμ := hasFDerivAt_anisoMu_phase lam (anisoPhaseDomain_denom_ne_zero hu)
  have hH := hasFDerivAt_hamK234 k₁ k₂ k₃ k₄ (anisoPhaseDomain_subset_octantPhaseDomain lam hu)
  refine (hμ.mul hH).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [ham112MuGradQ_def, add_apply, smul_apply, ContinuousLinearMap.coprod_apply,
    innerSL_apply_apply, zero_apply, add_zero, smul_eq_mul, inner_add_left, inner_smul_left,
    conj_trivial]; ring

/-- Real-analyticity of `ham112Mu` on `anisoPhaseDomain lam`. -/
theorem contDiffOn_ham112Mu (lam k₁ k₂ k₃ k₄ : ℝ) :
    ContDiffOn ℝ ω (ham112Mu lam k₁ k₂ k₃ k₄) (anisoPhaseDomain lam) :=
  (contDiffOn_anisoMu_phase lam).mul
    ((contDiffOn_hamK234 k₁ k₂ k₃ k₄).mono (anisoPhaseDomain_subset_octantPhaseDomain lam))

/-- First deformed quadratic integral `K_{1λ} = K₁ + 2 λ x² H_μ` (`main.tex:680`). -/
def k1Lam (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) : ℝ :=
  k1Euc k₁ k₂ u + 2 * lam * u.1 0 ^ 2 * ham112Mu lam k₁ k₂ k₃ k₄ u

/-- Second deformed quadratic integral `K_{2λ} = K₂ + 2 λ y² H_μ` (`main.tex:681`). -/
def k2Lam (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) : ℝ :=
  k2Euc k₁ k₃ u + 2 * lam * u.1 1 ^ 2 * ham112Mu lam k₁ k₂ k₃ k₄ u

/-- Third deformed quadratic integral `K_{3λ} = K₃ + 8 λ z² H_μ` (`main.tex:684`). -/
def k3Lam (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) : ℝ :=
  k3Euc k₁ k₄ u + 8 * lam * u.1 2 ^ 2 * ham112Mu lam k₁ k₂ k₃ k₄ u

/-- Definitional expansion of `k1Lam`. -/
theorem k1Lam_def (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    k1Lam lam k₁ k₂ k₃ k₄ u =
      k1Euc k₁ k₂ u + 2 * lam * u.1 0 ^ 2 * ham112Mu lam k₁ k₂ k₃ k₄ u := by rfl

/-- Definitional expansion of `k2Lam`. -/
theorem k2Lam_def (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    k2Lam lam k₁ k₂ k₃ k₄ u =
      k2Euc k₁ k₃ u + 2 * lam * u.1 1 ^ 2 * ham112Mu lam k₁ k₂ k₃ k₄ u := by rfl

/-- Definitional expansion of `k3Lam`. -/
theorem k3Lam_def (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    k3Lam lam k₁ k₂ k₃ k₄ u =
      k3Euc k₁ k₄ u + 8 * lam * u.1 2 ^ 2 * ham112Mu lam k₁ k₂ k₃ k₄ u := by rfl

/-- The deformed involutive triple `(K_{1λ}, K_{2λ}, K_{3λ})` on `Phase3`. -/
def k123Lam (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) : Fin 3 → ℝ :=
  ![k1Lam lam k₁ k₂ k₃ k₄ u, k2Lam lam k₁ k₂ k₃ k₄ u, k3Lam lam k₁ k₂ k₃ k₄ u]

/-- Definitional expansion of `k123Lam`. -/
theorem k123Lam_def (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    k123Lam lam k₁ k₂ k₃ k₄ u =
      ![k1Lam lam k₁ k₂ k₃ k₄ u, k2Lam lam k₁ k₂ k₃ k₄ u, k3Lam lam k₁ k₂ k₃ k₄ u] := by rfl

/-- Restriction of `(K_{1λ}, K_{2λ}, K_{3λ})` to `anisoPhaseDomain lam`. -/
def k123LamOn (lam k₁ k₂ k₃ k₄ : ℝ) (u : anisoPhaseDomain lam) : Fin 3 → ℝ :=
  k123Lam lam k₁ k₂ k₃ k₄ u.1

/-- Evaluation lemma for `k123LamOn`. -/
@[simp, grind =]
theorem k123LamOn_apply (lam k₁ k₂ k₃ k₄ : ℝ) (u : anisoPhaseDomain lam) (i : Fin 3) :
    k123LamOn lam k₁ k₂ k₃ k₄ u i = k123Lam lam k₁ k₂ k₃ k₄ u.1 i := by rfl

/-- Energy sum identity `K_{1λ} + K_{2λ} + K_{3λ} = 2 H_μ` whenever `anisoDenom lam u.1 ≠ 0`
(`main.tex:688`). -/
theorem k1Lam_add_k2Lam_add_k3Lam (lam k₁ k₂ k₃ k₄ : ℝ) {u : Phase3}
    (hD : anisoDenom lam u.1 ≠ 0) :
    k1Lam lam k₁ k₂ k₃ k₄ u + k2Lam lam k₁ k₂ k₃ k₄ u + k3Lam lam k₁ k₂ k₃ k₄ u =
      2 * ham112Mu lam k₁ k₂ k₃ k₄ u := by
  have hsum := k1Euc_add_k2Euc_add_k3Euc k₁ k₂ k₃ k₄ u
  simp only [k1Lam_def, k2Lam_def, k3Lam_def, ham112Mu_eq_mul_hamK234, anisoMu_def]
  have hD' : 1 - lam * (u.1 0 ^ 2 + u.1 1 ^ 2 + 4 * u.1 2 ^ 2) ≠ 0 := by
    simpa [anisoDenom_def, anisoF_def] using hD
  rw [anisoDenom_def, anisoF_def]; field_simp [hD']
  linear_combination (1 - lam * (u.1 0 ^ 2 + u.1 1 ^ 2 + 4 * u.1 2 ^ 2)) * hsum

/-- Sign-reflection invariance of `(K_{1λ}, K_{2λ}, K_{3λ})`. -/
theorem k123Lam_signReflect (lam k₁ k₂ k₃ k₄ : ℝ) (b : Fin 3 → Bool) (u : Phase3) (i : Fin 3) :
    k123Lam lam k₁ k₂ k₃ k₄ (signReflect b u) i = k123Lam lam k₁ k₂ k₃ k₄ u i := by
  have hk := k123Euc_signReflect k₁ k₂ k₃ k₄ b u
  fin_cases i
  · have h0 := hk 0; simp only [k123Euc_def, Matrix.cons_val_zero] at h0
    simp [k123Lam_def, k1Lam_def, h0, ham112Mu_signReflect, signReflect_fst, mul_pow]
  · have h1 := hk 1; simp only [k123Euc_def, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    simp [k123Lam_def, k2Lam_def, h1, ham112Mu_signReflect, signReflect_fst, mul_pow]
  · have h2 := hk 2; simp only [k123Euc_def, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h2
    simp [k123Lam_def, k3Lam_def, h2, ham112Mu_signReflect, signReflect_fst, mul_pow]

/-- Real-analyticity of `k1Lam` on `anisoPhaseDomain lam`. -/
theorem contDiffOn_k1Lam (lam k₁ k₂ k₃ k₄ : ℝ) :
    ContDiffOn ℝ ω (k1Lam lam k₁ k₂ k₃ k₄) (anisoPhaseDomain lam) :=
  ((contDiffOn_k1Euc k₁ k₂).mono (anisoPhaseDomain_subset_octantPhaseDomain lam)).add
    (((contDiff_const.mul ((contDiff_qCoord_conf 0).pow 2)).contDiffOn).mul
      (contDiffOn_ham112Mu lam k₁ k₂ k₃ k₄))

/-- Real-analyticity of `k2Lam` on `anisoPhaseDomain lam`. -/
theorem contDiffOn_k2Lam (lam k₁ k₂ k₃ k₄ : ℝ) :
    ContDiffOn ℝ ω (k2Lam lam k₁ k₂ k₃ k₄) (anisoPhaseDomain lam) :=
  ((contDiffOn_k2Euc k₁ k₃).mono (anisoPhaseDomain_subset_octantPhaseDomain lam)).add
    (((contDiff_const.mul ((contDiff_qCoord_conf 1).pow 2)).contDiffOn).mul
      (contDiffOn_ham112Mu lam k₁ k₂ k₃ k₄))

/-- Real-analyticity of `k3Lam` on `anisoPhaseDomain lam`. -/
theorem contDiffOn_k3Lam (lam k₁ k₂ k₃ k₄ : ℝ) :
    ContDiffOn ℝ ω (k3Lam lam k₁ k₂ k₃ k₄) (anisoPhaseDomain lam) :=
  ((contDiffOn_k3Euc k₁ k₄).mono (anisoPhaseDomain_subset_octantPhaseDomain lam)).add
    (((contDiff_const.mul ((contDiff_qCoord_conf 2).pow 2)).contDiffOn).mul
      (contDiffOn_ham112Mu lam k₁ k₂ k₃ k₄))

private lemma hasFDerivAt_shiftSq (c : ℝ) (i : Fin 3) (u : Phase3) :
    HasFDerivAt (fun y : Phase3 ↦ c * y.1 i ^ 2)
      ((innerSL ℝ ((2 * c * u.1 i) • e3 i)).coprod 0) u :=
  ((hasFDerivAt_qSq i u).const_mul c).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ by
    simp only [smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, zero_apply,
      add_zero, smul_eq_mul, inner_smul_left, inner_e3_left, conj_trivial]; ring)

private lemma hasFDerivAt_kAxisLam {F : Phase3 → ℝ} (lam k₁ k₂ k₃ k₄ c c2 qg : ℝ) (i : Fin 3)
    {u : Phase3} (hu : u ∈ anisoPhaseDomain lam) (hc2 : c2 = 2 * c)
    (hF : HasFDerivAt F ((innerSL ℝ (qg • e3 i)).coprod (innerSL ℝ ((2 * u.2 i) • e3 i))) u) :
    HasFDerivAt (fun y ↦ F y + c * lam * y.1 i ^ 2 * ham112Mu lam k₁ k₂ k₃ k₄ y)
      ((innerSL ℝ ((qg + c2 * lam * u.1 i * ham112Mu lam k₁ k₂ k₃ k₄ u) • e3 i +
          (c * lam * u.1 i ^ 2) • ham112MuGradQ lam k₁ k₂ k₃ k₄ u)).coprod
        (innerSL ℝ ((2 * u.2 i) • e3 i + (c * lam * u.1 i ^ 2 * anisoMu lam u.1) • u.2))) u := by
  subst hc2
  refine (hF.add ((hasFDerivAt_shiftSq (c * lam) i u).mul
    (hasFDerivAt_ham112Mu lam k₁ k₂ k₃ k₄ hu))).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ by
      simp only [add_apply, smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
        zero_apply, add_zero, smul_eq_mul, inner_add_left, inner_smul_left, inner_e3_left,
        conj_trivial]; ring)

/-- Explicit Fréchet derivative of `k1Lam` on `anisoPhaseDomain lam`. -/
theorem hasFDerivAt_k1Lam (lam k₁ k₂ k₃ k₄ : ℝ) {u : Phase3} (hu : u ∈ anisoPhaseDomain lam) :
    HasFDerivAt (k1Lam lam k₁ k₂ k₃ k₄)
      ((innerSL ℝ ((4 * k₁ * u.1 0 - 4 * k₂ / u.1 0 ^ 3 +
          4 * lam * u.1 0 * ham112Mu lam k₁ k₂ k₃ k₄ u) • e3 0 +
          (2 * lam * u.1 0 ^ 2) • ham112MuGradQ lam k₁ k₂ k₃ k₄ u)).coprod
        (innerSL ℝ ((2 * u.2 0) • e3 0 + (2 * lam * u.1 0 ^ 2 * anisoMu lam u.1) • u.2))) u :=
  hasFDerivAt_kAxisLam lam k₁ k₂ k₃ k₄ 2 4 _ 0 hu (by norm_num)
    (hasFDerivAt_k1Euc k₁ k₂ (anisoPhaseDomain_coord_ne_zero hu 0))

/-- Explicit Fréchet derivative of `k2Lam` on `anisoPhaseDomain lam`. -/
theorem hasFDerivAt_k2Lam (lam k₁ k₂ k₃ k₄ : ℝ) {u : Phase3} (hu : u ∈ anisoPhaseDomain lam) :
    HasFDerivAt (k2Lam lam k₁ k₂ k₃ k₄)
      ((innerSL ℝ ((4 * k₁ * u.1 1 - 4 * k₃ / u.1 1 ^ 3 +
          4 * lam * u.1 1 * ham112Mu lam k₁ k₂ k₃ k₄ u) • e3 1 +
          (2 * lam * u.1 1 ^ 2) • ham112MuGradQ lam k₁ k₂ k₃ k₄ u)).coprod
        (innerSL ℝ ((2 * u.2 1) • e3 1 + (2 * lam * u.1 1 ^ 2 * anisoMu lam u.1) • u.2))) u :=
  hasFDerivAt_kAxisLam lam k₁ k₂ k₃ k₄ 2 4 _ 1 hu (by norm_num)
    (hasFDerivAt_k2Euc k₁ k₃ (anisoPhaseDomain_coord_ne_zero hu 1))

/-- Explicit Fréchet derivative of `k3Lam` on `anisoPhaseDomain lam`. -/
theorem hasFDerivAt_k3Lam (lam k₁ k₂ k₃ k₄ : ℝ) {u : Phase3} (hu : u ∈ anisoPhaseDomain lam) :
    HasFDerivAt (k3Lam lam k₁ k₂ k₃ k₄)
      ((innerSL ℝ ((16 * k₁ * u.1 2 - 4 * k₄ / u.1 2 ^ 3 +
          16 * lam * u.1 2 * ham112Mu lam k₁ k₂ k₃ k₄ u) • e3 2 +
          (8 * lam * u.1 2 ^ 2) • ham112MuGradQ lam k₁ k₂ k₃ k₄ u)).coprod
        (innerSL ℝ ((2 * u.2 2) • e3 2 + (8 * lam * u.1 2 ^ 2 * anisoMu lam u.1) • u.2))) u :=
  hasFDerivAt_kAxisLam lam k₁ k₂ k₃ k₄ 8 16 _ 2 hu (by norm_num)
    (hasFDerivAt_k3Euc k₁ k₄ (anisoPhaseDomain_coord_ne_zero hu 2))

private lemma poissonBracket_kAxisLam_ham {F : Phase3 → ℝ} (lam k₁ k₂ k₃ k₄ c qg : ℝ) (i : Fin 3)
    {u : Phase3} (hu : u ∈ anisoPhaseDomain lam)
    (hF : HasFDerivAt F ((innerSL ℝ (qg • e3 i)).coprod (innerSL ℝ ((2 * u.2 i) • e3 i))) u)
    (hqg : qg = 2 * (hamK234GradQ k₁ k₂ k₃ k₄ u) i) (hc : 2 * c * u.1 i = 2 * (anisoFGrad u.1) i) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (fun y ↦ F y + (c * lam * y.1 i ^ 2) * ham112Mu lam k₁ k₂ k₃ k₄ y)
      (ham112Mu lam k₁ k₂ k₃ k₄) u = 0 := by
  have h := Dynamics.stdSymplecticForm_poissonBracket_conformal_ham
    (hasFDerivAt_hamK234 k₁ k₂ k₃ k₄ (anisoPhaseDomain_subset_octantPhaseDomain lam hu)) hF
    (hasFDerivAt_anisoMu_phase lam (anisoPhaseDomain_denom_ne_zero hu))
    (hasFDerivAt_shiftSq (c * lam) i u)
  change (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (fun y ↦ F y + (c * lam * y.1 i ^ 2) * (anisoMu lam y.1 * hamK234 k₁ k₂ k₃ k₄ y))
      (fun y ↦ anisoMu lam y.1 * hamK234 k₁ k₂ k₃ k₄ y) u = 0
  rw [h]; simp only [inner_smul_left, inner_smul_right, inner_e3_left, conj_trivial]; rw [hqg]
  linear_combination lam * anisoMu lam u.1 ^ 2 * u.2 i * hamK234 k₁ k₂ k₃ k₄ u * hc

/-- Ambient Poisson bracket `{K_{1λ}, H_μ} = 0` on `anisoPhaseDomain lam`. -/
theorem stdSymplecticForm_poissonBracket_k1Lam_ham112Mu (lam k₁ k₂ k₃ k₄ : ℝ) {u : Phase3}
    (hu : u ∈ anisoPhaseDomain lam) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (k1Lam lam k₁ k₂ k₃ k₄) (ham112Mu lam k₁ k₂ k₃ k₄) u = 0 :=
  poissonBracket_kAxisLam_ham lam k₁ k₂ k₃ k₄ 2 _ 0 hu
    (hasFDerivAt_k1Euc k₁ k₂ (anisoPhaseDomain_coord_ne_zero hu 0))
    (by simp [hamK234GradQ_def]; ring) (by simp [anisoFGrad_def]; ring)

/-- Ambient Poisson bracket `{K_{2λ}, H_μ} = 0` on `anisoPhaseDomain lam`. -/
theorem stdSymplecticForm_poissonBracket_k2Lam_ham112Mu (lam k₁ k₂ k₃ k₄ : ℝ) {u : Phase3}
    (hu : u ∈ anisoPhaseDomain lam) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (k2Lam lam k₁ k₂ k₃ k₄) (ham112Mu lam k₁ k₂ k₃ k₄) u = 0 :=
  poissonBracket_kAxisLam_ham lam k₁ k₂ k₃ k₄ 2 _ 1 hu
    (hasFDerivAt_k2Euc k₁ k₃ (anisoPhaseDomain_coord_ne_zero hu 1))
    (by simp [hamK234GradQ_def]; ring) (by simp [anisoFGrad_def]; ring)

/-- Ambient Poisson bracket `{K_{3λ}, H_μ} = 0` on `anisoPhaseDomain lam`. -/
theorem stdSymplecticForm_poissonBracket_k3Lam_ham112Mu (lam k₁ k₂ k₃ k₄ : ℝ) {u : Phase3}
    (hu : u ∈ anisoPhaseDomain lam) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (k3Lam lam k₁ k₂ k₃ k₄) (ham112Mu lam k₁ k₂ k₃ k₄) u = 0 :=
  poissonBracket_kAxisLam_ham lam k₁ k₂ k₃ k₄ 8 _ 2 hu
    (hasFDerivAt_k3Euc k₁ k₄ (anisoPhaseDomain_coord_ne_zero hu 2))
    (by simp [hamK234GradQ_def]; ring) (by simp [anisoFGrad_def]; ring)

/-- Each deformed Cartesian integral `K_{iλ}` (`i : Fin 3`) is a first integral of `H_μ`. -/
theorem isFirstIntegral_k123Lam (lam k₁ k₂ k₃ k₄ : ℝ) (i : Fin 3) :
    (Dynamics.stdSymplecticFormOn E3 (anisoPhaseDomain lam)).IsFirstIntegral
      (ham112MuOn lam k₁ k₂ k₃ k₄)
      (fun u : anisoPhaseDomain lam ↦ k123LamOn lam k₁ k₂ k₃ k₄ u i) := by
  rw [TauCeti.SmoothTwoForm.isFirstIntegral_iff]; intro u
  have hH := (hasFDerivAt_ham112Mu lam k₁ k₂ k₃ k₄ u.2).differentiableAt
  fin_cases i
  · exact (stdSymplecticFormOn_poissonBracket_eq (Ω := anisoPhaseDomain lam)
      (hasFDerivAt_k1Lam lam k₁ k₂ k₃ k₄ u.2).differentiableAt hH).trans
      (stdSymplecticForm_poissonBracket_k1Lam_ham112Mu lam k₁ k₂ k₃ k₄ u.2)
  · exact (stdSymplecticFormOn_poissonBracket_eq (Ω := anisoPhaseDomain lam)
      (hasFDerivAt_k2Lam lam k₁ k₂ k₃ k₄ u.2).differentiableAt hH).trans
      (stdSymplecticForm_poissonBracket_k2Lam_ham112Mu lam k₁ k₂ k₃ k₄ u.2)
  · exact (stdSymplecticFormOn_poissonBracket_eq (Ω := anisoPhaseDomain lam)
      (hasFDerivAt_k3Lam lam k₁ k₂ k₃ k₄ u.2).differentiableAt hH).trans
      (stdSymplecticForm_poissonBracket_k3Lam_ham112Mu lam k₁ k₂ k₃ k₄ u.2)

private lemma poissonBracket_kAxisLam_pair {F₁ F₂ : Phase3 → ℝ}
    (lam k₁ k₂ k₃ k₄ c₁ c₂ qg₁ qg₂ : ℝ) (i j : Fin 3) {u : Phase3} (hu : u ∈ anisoPhaseDomain lam)
    (hF₁ : HasFDerivAt F₁ ((innerSL ℝ (qg₁ • e3 i)).coprod (innerSL ℝ ((2 * u.2 i) • e3 i))) u)
    (hF₂ : HasFDerivAt F₂ ((innerSL ℝ (qg₂ • e3 j)).coprod (innerSL ℝ ((2 * u.2 j) • e3 j))) u)
    (hb₁ : (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (fun y ↦ F₁ y + (c₁ * lam * y.1 i ^ 2) * ham112Mu lam k₁ k₂ k₃ k₄ y)
      (ham112Mu lam k₁ k₂ k₃ k₄) u = 0)
    (hb₂ : (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (fun y ↦ F₂ y + (c₂ * lam * y.1 j ^ 2) * ham112Mu lam k₁ k₂ k₃ k₄ y)
      (ham112Mu lam k₁ k₂ k₃ k₄) u = 0)
    (hdiag : i = j → qg₁ = qg₂ ∧ c₁ = c₂) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (fun y ↦ F₁ y + (c₁ * lam * y.1 i ^ 2) * ham112Mu lam k₁ k₂ k₃ k₄ y)
      (fun y ↦ F₂ y + (c₂ * lam * y.1 j ^ 2) * ham112Mu lam k₁ k₂ k₃ k₄ y) u = 0 := by
  have h := Dynamics.stdSymplecticForm_poissonBracket_conformal_pair
    (hasFDerivAt_ham112Mu lam k₁ k₂ k₃ k₄ hu) hF₁ hF₂
    (hasFDerivAt_shiftSq (c₁ * lam) i u) (hasFDerivAt_shiftSq (c₂ * lam) j u)
  rw [h, hb₁, hb₂]
  by_cases hij : i = j
  · subst hij; obtain ⟨hq, hc⟩ := hdiag rfl; subst hq hc
    simp only [inner_smul_left, inner_smul_right, inner_e3_left, e3_apply, ↓reduceIte,
      conj_trivial]; ring
  · simp only [inner_smul_left, inner_smul_right, inner_e3_left, e3_apply, hij, ↓reduceIte,
      conj_trivial]; ring

/-- Pairwise Poisson involution `{K_{iλ}, K_{jλ}} = 0` on `anisoPhaseDomain lam`
(`main.tex:690`). -/
theorem poissonBracket_k123Lam (lam k₁ k₂ k₃ k₄ : ℝ) (i j : Fin 3) (u : anisoPhaseDomain lam) :
    (Dynamics.stdSymplecticFormOn E3 (anisoPhaseDomain lam)).poissonBracket
      (fun y : anisoPhaseDomain lam ↦ k123LamOn lam k₁ k₂ k₃ k₄ y i)
      (fun y : anisoPhaseDomain lam ↦ k123LamOn lam k₁ k₂ k₃ k₄ y j) u = 0 := by
  have h1 := hasFDerivAt_k1Euc k₁ k₂ (anisoPhaseDomain_coord_ne_zero u.2 0)
  have h2 := hasFDerivAt_k2Euc k₁ k₃ (anisoPhaseDomain_coord_ne_zero u.2 1)
  have h3 := hasFDerivAt_k3Euc k₁ k₄ (anisoPhaseDomain_coord_ne_zero u.2 2)
  have hb1 := stdSymplecticForm_poissonBracket_k1Lam_ham112Mu lam k₁ k₂ k₃ k₄ u.2
  have hb2 := stdSymplecticForm_poissonBracket_k2Lam_ham112Mu lam k₁ k₂ k₃ k₄ u.2
  have hb3 := stdSymplecticForm_poissonBracket_k3Lam_ham112Mu lam k₁ k₂ k₃ k₄ u.2
  have hd1 := (hasFDerivAt_k1Lam lam k₁ k₂ k₃ k₄ u.2).differentiableAt
  have hd2 := (hasFDerivAt_k2Lam lam k₁ k₂ k₃ k₄ u.2).differentiableAt
  have hd3 := (hasFDerivAt_k3Lam lam k₁ k₂ k₃ k₄ u.2).differentiableAt
  fin_cases i <;> fin_cases j
  · exact (stdSymplecticFormOn_poissonBracket_eq (Ω := anisoPhaseDomain lam) hd1 hd1).trans
      (poissonBracket_kAxisLam_pair lam k₁ k₂ k₃ k₄ 2 2 _ _ 0 0 u.2 h1 h1 hb1 hb1
        fun _ ↦ ⟨rfl, rfl⟩)
  · exact (stdSymplecticFormOn_poissonBracket_eq (Ω := anisoPhaseDomain lam) hd1 hd2).trans
      (poissonBracket_kAxisLam_pair lam k₁ k₂ k₃ k₄ 2 2 _ _ 0 1 u.2 h1 h2 hb1 hb2
        fun h ↦ absurd h (by decide))
  · exact (stdSymplecticFormOn_poissonBracket_eq (Ω := anisoPhaseDomain lam) hd1 hd3).trans
      (poissonBracket_kAxisLam_pair lam k₁ k₂ k₃ k₄ 2 8 _ _ 0 2 u.2 h1 h3 hb1 hb3
        fun h ↦ absurd h (by decide))
  · exact (stdSymplecticFormOn_poissonBracket_eq (Ω := anisoPhaseDomain lam) hd2 hd1).trans
      (poissonBracket_kAxisLam_pair lam k₁ k₂ k₃ k₄ 2 2 _ _ 1 0 u.2 h2 h1 hb2 hb1
        fun h ↦ absurd h (by decide))
  · exact (stdSymplecticFormOn_poissonBracket_eq (Ω := anisoPhaseDomain lam) hd2 hd2).trans
      (poissonBracket_kAxisLam_pair lam k₁ k₂ k₃ k₄ 2 2 _ _ 1 1 u.2 h2 h2 hb2 hb2
        fun _ ↦ ⟨rfl, rfl⟩)
  · exact (stdSymplecticFormOn_poissonBracket_eq (Ω := anisoPhaseDomain lam) hd2 hd3).trans
      (poissonBracket_kAxisLam_pair lam k₁ k₂ k₃ k₄ 2 8 _ _ 1 2 u.2 h2 h3 hb2 hb3
        fun h ↦ absurd h (by decide))
  · exact (stdSymplecticFormOn_poissonBracket_eq (Ω := anisoPhaseDomain lam) hd3 hd1).trans
      (poissonBracket_kAxisLam_pair lam k₁ k₂ k₃ k₄ 8 2 _ _ 2 0 u.2 h3 h1 hb3 hb1
        fun h ↦ absurd h (by decide))
  · exact (stdSymplecticFormOn_poissonBracket_eq (Ω := anisoPhaseDomain lam) hd3 hd2).trans
      (poissonBracket_kAxisLam_pair lam k₁ k₂ k₃ k₄ 8 2 _ _ 2 1 u.2 h3 h2 hb3 hb2
        fun h ↦ absurd h (by decide))
  · exact (stdSymplecticFormOn_poissonBracket_eq (Ω := anisoPhaseDomain lam) hd3 hd3).trans
      (poissonBracket_kAxisLam_pair lam k₁ k₂ k₃ k₄ 8 8 _ _ 2 2 u.2 h3 h3 hb3 hb3
        fun _ ↦ ⟨rfl, rfl⟩)

/-- Ambient Poisson bracket `{K_4, H_μ} = 0` on `anisoPhaseDomain lam` (`main.tex:695`). -/
theorem stdSymplecticForm_poissonBracket_k4Aniso_ham112Mu (lam k₁ k₂ k₃ k₄ : ℝ) {u : Phase3}
    (hu : u ∈ anisoPhaseDomain lam) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (k4Aniso k₂ k₃) (ham112Mu lam k₁ k₂ k₃ k₄) u = 0 := by
  have hx := anisoPhaseDomain_coord_ne_zero hu 0; have hy := anisoPhaseDomain_coord_ne_zero hu 1
  have h4 : k4Aniso k₂ k₃ = centrifugalAng 0 1 k₂ k₃ :=
    funext fun y ↦ (k4Aniso_def k₂ k₃ y).trans (kj3_eq_centrifugalAng k₂ k₃ y)
  have h := Dynamics.stdSymplecticForm_poissonBracket_conformal_ham
    (hasFDerivAt_hamK234 k₁ k₂ k₃ k₄ (anisoPhaseDomain_subset_octantPhaseDomain lam hu))
    (hasFDerivAt_centrifugalAng 0 1 k₂ k₃ hx hy)
    (hasFDerivAt_anisoMu_phase lam (anisoPhaseDomain_denom_ne_zero hu)) (hasFDerivAt_zero_phase u)
  rw [h4]
  rw [show (fun y : Phase3 ↦ centrifugalAng 0 1 k₂ k₃ y +
      (0 : ℝ) * (anisoMu lam y.1 * hamK234 k₁ k₂ k₃ k₄ y)) = centrifugalAng 0 1 k₂ k₃ by
    ext y; ring] at h
  change (TauCeti.stdSymplecticForm (V := E3)).poissonBracket (centrifugalAng 0 1 k₂ k₃)
      (fun y ↦ anisoMu lam y.1 * hamK234 k₁ k₂ k₃ k₄ y) u = 0
  rw [h]; simp only [hamK234GradQ_def, anisoFGrad_def, inner_zero_left, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, inner_e3_left, inner_e3_right, e3_apply,
    conj_trivial, Fin.reduceEq, ↓reduceIte]; field_simp [hx, hy]; ring

/-- `K_4 = K_{J3}` is a `λ`-independent first integral of `H_μ` on `anisoPhaseDomain lam`. -/
theorem isFirstIntegral_k4Aniso_ham112Mu (lam k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 (anisoPhaseDomain lam)).IsFirstIntegral
      (ham112MuOn lam k₁ k₂ k₃ k₄) (Set.domRestrict (anisoPhaseDomain lam) (k4Aniso k₂ k₃)) := by
  rw [TauCeti.SmoothTwoForm.isFirstIntegral_iff]; intro u
  have h4 : DifferentiableAt ℝ (k4Aniso k₂ k₃) u.1 := by
    rw [show k4Aniso k₂ k₃ = centrifugalAng 0 1 k₂ k₃ from
      funext fun y ↦ (k4Aniso_def k₂ k₃ y).trans (kj3_eq_centrifugalAng k₂ k₃ y)]
    exact (hasFDerivAt_centrifugalAng 0 1 k₂ k₃ (anisoPhaseDomain_coord_ne_zero u.2 0)
      (anisoPhaseDomain_coord_ne_zero u.2 1)).differentiableAt
  exact (stdSymplecticFormOn_poissonBracket_eq (Ω := anisoPhaseDomain lam) h4
    (hasFDerivAt_ham112Mu lam k₁ k₂ k₃ k₄ u.2).differentiableAt).trans
    (stdSymplecticForm_poissonBracket_k4Aniso_ham112Mu lam k₁ k₂ k₃ k₄ u.2)

end ConformalHamiltonianAndQuadratics

/-! ### 3. Deformed Runge–Lenz Observables and Coupled Poisson Brackets -/

section ConformalRungeLenzAndCoupledBrackets

/-- First deformed Runge–Lenz observable `K_{RL1μ} = K_{RL1} + 2 λ x² z H_μ` (`main.tex:701`). -/
def kRL1Mu (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) : ℝ :=
  kRL1 k₁ k₂ u + 2 * lam * u.1 0 ^ 2 * u.1 2 * ham112Mu lam k₁ k₂ k₃ k₄ u

/-- Second deformed Runge–Lenz observable `K_{RL2μ} = K_{RL2} + 2 λ y² z H_μ` (`main.tex:705`). -/
def kRL2Mu (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) : ℝ :=
  kRL2 k₁ k₃ u + 2 * lam * u.1 1 ^ 2 * u.1 2 * ham112Mu lam k₁ k₂ k₃ k₄ u

/-- Definitional expansion of `kRL1Mu`. -/
theorem kRL1Mu_def (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    kRL1Mu lam k₁ k₂ k₃ k₄ u =
      kRL1 k₁ k₂ u + 2 * lam * u.1 0 ^ 2 * u.1 2 * ham112Mu lam k₁ k₂ k₃ k₄ u := by rfl

/-- Definitional expansion of `kRL2Mu`. -/
theorem kRL2Mu_def (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    kRL2Mu lam k₁ k₂ k₃ k₄ u =
      kRL2 k₁ k₃ u + 2 * lam * u.1 1 ^ 2 * u.1 2 * ham112Mu lam k₁ k₂ k₃ k₄ u := by rfl

/-- Deformed frequency factor `λ_μ = μ / z²` (`main.tex:712`). -/
def lamMu (lam : ℝ) (u : Phase3) : ℝ := anisoMu lam u.1 * lamZ u

/-- Definitional expansion of `lamMu`. -/
theorem lamMu_def (lam : ℝ) (u : Phase3) : lamMu lam u = anisoMu lam u.1 * lamZ u := by rfl

/-- Limit `lim_{λ → 0} K_{RL1μ} = K_{RL1}` (`main.tex:702`). -/
theorem tendsto_kRL1Mu_zero (k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    Filter.Tendsto (fun lam ↦ kRL1Mu lam k₁ k₂ k₃ k₄ u) (nhds 0) (nhds (kRL1 k₁ k₂ u)) := by
  have hc : ContinuousAt (fun lam : ℝ ↦ kRL1Mu lam k₁ k₂ k₃ k₄ u) 0 := by
    unfold kRL1Mu ham112Mu anisoMu anisoDenom; fun_prop (disch := norm_num)
  simpa [kRL1Mu] using hc.tendsto

/-- Limit `lim_{λ → 0} K_{RL2μ} = K_{RL2}` (`main.tex:706`). -/
theorem tendsto_kRL2Mu_zero (k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    Filter.Tendsto (fun lam ↦ kRL2Mu lam k₁ k₂ k₃ k₄ u) (nhds 0) (nhds (kRL2 k₁ k₃ u)) := by
  have hc : ContinuousAt (fun lam : ℝ ↦ kRL2Mu lam k₁ k₂ k₃ k₄ u) 0 := by
    unfold kRL2Mu ham112Mu anisoMu anisoDenom; fun_prop (disch := norm_num)
  simpa [kRL2Mu] using hc.tendsto

/-- Sign-reflection covariance of `kRL1Mu`. -/
theorem kRL1Mu_signReflect (lam k₁ k₂ k₃ k₄ : ℝ) (b : Fin 3 → Bool) (u : Phase3) :
    kRL1Mu lam k₁ k₂ k₃ k₄ (signReflect b u) = signCoord b 2 * kRL1Mu lam k₁ k₂ k₃ k₄ u := by
  simp only [kRL1Mu_def, kRL1_signReflect, ham112Mu_signReflect, signReflect_fst, mul_pow,
    signCoord_sq, one_mul]; ring

/-- Sign-reflection covariance of `kRL2Mu`. -/
theorem kRL2Mu_signReflect (lam k₁ k₂ k₃ k₄ : ℝ) (b : Fin 3 → Bool) (u : Phase3) :
    kRL2Mu lam k₁ k₂ k₃ k₄ (signReflect b u) = signCoord b 2 * kRL2Mu lam k₁ k₂ k₃ k₄ u := by
  simp only [kRL2Mu_def, kRL2_signReflect, ham112Mu_signReflect, signReflect_fst, mul_pow,
    signCoord_sq, one_mul]; ring

/-- Real-analyticity of `kRL1Mu` on `anisoPhaseDomain lam`. -/
theorem contDiffOn_kRL1Mu (lam k₁ k₂ k₃ k₄ : ℝ) :
    ContDiffOn ℝ ω (kRL1Mu lam k₁ k₂ k₃ k₄) (anisoPhaseDomain lam) :=
  ((contDiffOn_kRL1 k₁ k₂).mono (anisoPhaseDomain_subset_octantPhaseDomain lam)).add
    ((((contDiff_const.mul ((contDiff_qCoord_conf 0).pow 2)).mul
      (contDiff_qCoord_conf 2)).contDiffOn).mul (contDiffOn_ham112Mu lam k₁ k₂ k₃ k₄))

/-- Real-analyticity of `kRL2Mu` on `anisoPhaseDomain lam`. -/
theorem contDiffOn_kRL2Mu (lam k₁ k₂ k₃ k₄ : ℝ) :
    ContDiffOn ℝ ω (kRL2Mu lam k₁ k₂ k₃ k₄) (anisoPhaseDomain lam) :=
  ((contDiffOn_kRL2 k₁ k₃).mono (anisoPhaseDomain_subset_octantPhaseDomain lam)).add
    ((((contDiff_const.mul ((contDiff_qCoord_conf 1).pow 2)).mul
      (contDiff_qCoord_conf 2)).contDiffOn).mul (contDiffOn_ham112Mu lam k₁ k₂ k₃ k₄))

private lemma hasFDerivAt_shiftSqZ (lam : ℝ) (i : Fin 3) (u : Phase3) :
    HasFDerivAt (fun y : Phase3 ↦ 2 * lam * y.1 i ^ 2 * y.1 2)
      ((innerSL ℝ ((4 * lam * u.1 i * u.1 2) • e3 i + (2 * lam * u.1 i ^ 2) • e3 2)).coprod 0) u :=
  (((hasFDerivAt_qSq i u).const_mul (2 * lam)).mul (hasFDerivAt_qCoord 2 u)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ by
      simp only [add_apply, smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
        zero_apply, add_zero, smul_eq_mul, inner_add_left, inner_smul_left, inner_e3_left,
        conj_trivial]; ring)

/-- Explicit Fréchet derivative of `kRL1Mu` on `anisoPhaseDomain lam`. -/
theorem hasFDerivAt_kRL1Mu (lam k₁ k₂ k₃ k₄ : ℝ) {u : Phase3} (hu : u ∈ anisoPhaseDomain lam) :
    HasFDerivAt (kRL1Mu lam k₁ k₂ k₃ k₄)
      ((innerSL ℝ ((u.2 0 * u.2 2 + 4 * k₁ * u.1 0 * u.1 2 + 4 * k₂ * u.1 2 / u.1 0 ^ 3 +
          4 * lam * u.1 0 * u.1 2 * ham112Mu lam k₁ k₂ k₃ k₄ u) • e3 0 +
          (-u.2 0 ^ 2 + 2 * k₁ * u.1 0 ^ 2 - 2 * k₂ / u.1 0 ^ 2 +
          2 * lam * u.1 0 ^ 2 * ham112Mu lam k₁ k₂ k₃ k₄ u) • e3 2 +
          (2 * lam * u.1 0 ^ 2 * u.1 2) • ham112MuGradQ lam k₁ k₂ k₃ k₄ u)).coprod
        (innerSL ℝ ((u.1 0 * u.2 2 - 2 * u.1 2 * u.2 0) • e3 0 + (u.1 0 * u.2 0) • e3 2 +
          (2 * lam * u.1 0 ^ 2 * u.1 2 * anisoMu lam u.1) • u.2))) u := by
  have h1 := hasFDerivAt_kRL1 k₁ k₂ (anisoPhaseDomain_coord_ne_zero hu 0)
  have hH := hasFDerivAt_ham112Mu lam k₁ k₂ k₃ k₄ hu
  refine (h1.add ((hasFDerivAt_shiftSqZ lam 0 u).mul hH)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ by
      simp only [add_apply, smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
        zero_apply, add_zero, smul_eq_mul, inner_add_left, inner_smul_left, inner_e3_left,
        conj_trivial]; ring)

/-- Explicit Fréchet derivative of `kRL2Mu` on `anisoPhaseDomain lam`. -/
theorem hasFDerivAt_kRL2Mu (lam k₁ k₂ k₃ k₄ : ℝ) {u : Phase3} (hu : u ∈ anisoPhaseDomain lam) :
    HasFDerivAt (kRL2Mu lam k₁ k₂ k₃ k₄)
      ((innerSL ℝ ((u.2 1 * u.2 2 + 4 * k₁ * u.1 1 * u.1 2 + 4 * k₃ * u.1 2 / u.1 1 ^ 3 +
          4 * lam * u.1 1 * u.1 2 * ham112Mu lam k₁ k₂ k₃ k₄ u) • e3 1 +
          (-u.2 1 ^ 2 + 2 * k₁ * u.1 1 ^ 2 - 2 * k₃ / u.1 1 ^ 2 +
          2 * lam * u.1 1 ^ 2 * ham112Mu lam k₁ k₂ k₃ k₄ u) • e3 2 +
          (2 * lam * u.1 1 ^ 2 * u.1 2) • ham112MuGradQ lam k₁ k₂ k₃ k₄ u)).coprod
        (innerSL ℝ ((u.1 1 * u.2 2 - 2 * u.1 2 * u.2 1) • e3 1 + (u.1 1 * u.2 1) • e3 2 +
          (2 * lam * u.1 1 ^ 2 * u.1 2 * anisoMu lam u.1) • u.2))) u := by
  have h2 := hasFDerivAt_kRL2 k₁ k₃ (anisoPhaseDomain_coord_ne_zero hu 1)
  have hH := hasFDerivAt_ham112Mu lam k₁ k₂ k₃ k₄ hu
  refine (h2.add ((hasFDerivAt_shiftSqZ lam 1 u).mul hH)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ by
      simp only [add_apply, smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
        zero_apply, add_zero, smul_eq_mul, inner_add_left, inner_smul_left, inner_e3_left,
        conj_trivial]; ring)

/-- Ambient coupled bracket `{K_{RL1μ}, H_μ} = 2 k₄ λ_μ (x p_x / z)` (`main.tex:710`). -/
theorem stdSymplecticForm_poissonBracket_kRL1Mu_ham112Mu (lam k₁ k₂ k₃ k₄ : ℝ) {u : Phase3}
    (hu : u ∈ anisoPhaseDomain lam) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (kRL1Mu lam k₁ k₂ k₃ k₄) (ham112Mu lam k₁ k₂ k₃ k₄) u =
      2 * k₄ * lamMu lam u * xpxDivZ u := by
  have hx := anisoPhaseDomain_coord_ne_zero hu 0; have hz := anisoPhaseDomain_coord_ne_zero hu 2
  have h := Dynamics.stdSymplecticForm_poissonBracket_conformal_ham
    (hasFDerivAt_hamK234 k₁ k₂ k₃ k₄ (anisoPhaseDomain_subset_octantPhaseDomain lam hu))
    (hasFDerivAt_kRL1 k₁ k₂ hx) (hasFDerivAt_anisoMu_phase lam (anisoPhaseDomain_denom_ne_zero hu))
    (hasFDerivAt_shiftSqZ lam 0 u)
  change (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (fun y ↦ kRL1 k₁ k₂ y +
        (2 * lam * y.1 0 ^ 2 * y.1 2) * (anisoMu lam y.1 * hamK234 k₁ k₂ k₃ k₄ y))
      (fun y ↦ anisoMu lam y.1 * hamK234 k₁ k₂ k₃ k₄ y) u = _
  rw [h]; simp only [hamK234GradQ_def, anisoFGrad_def, lamMu_def, lamZ_def, xpxDivZ_def,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_e3_left,
    inner_e3_right, e3_apply, conj_trivial, Fin.reduceEq, ↓reduceIte]
  field_simp [hx, hz]; ring

/-- Ambient coupled bracket `{x p_x / z, H_μ} = -λ_μ K_{RL1μ}` (`main.tex:711`). -/
theorem stdSymplecticForm_poissonBracket_xpxDivZ_ham112Mu (lam k₁ k₂ k₃ k₄ : ℝ) {u : Phase3}
    (hu : u ∈ anisoPhaseDomain lam) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      xpxDivZ (ham112Mu lam k₁ k₂ k₃ k₄) u = -(lamMu lam u * kRL1Mu lam k₁ k₂ k₃ k₄ u) := by
  have hx := anisoPhaseDomain_coord_ne_zero hu 0; have hz := anisoPhaseDomain_coord_ne_zero hu 2
  have h := Dynamics.stdSymplecticForm_poissonBracket_conformal_ham
    (hasFDerivAt_hamK234 k₁ k₂ k₃ k₄ (anisoPhaseDomain_subset_octantPhaseDomain lam hu))
    (hasFDerivAt_xpxDivZ hz) (hasFDerivAt_anisoMu_phase lam (anisoPhaseDomain_denom_ne_zero hu))
    (hasFDerivAt_zero_phase u)
  rw [show (fun y : Phase3 ↦ xpxDivZ y +
      (0 : ℝ) * (anisoMu lam y.1 * hamK234 k₁ k₂ k₃ k₄ y)) = xpxDivZ by ext y; ring] at h
  change (TauCeti.stdSymplecticForm (V := E3)).poissonBracket xpxDivZ
      (fun y ↦ anisoMu lam y.1 * hamK234 k₁ k₂ k₃ k₄ y) u = _
  rw [h]; simp only [hamK234GradQ_def, anisoFGrad_def, lamMu_def, lamZ_def, kRL1Mu_def, kRL1_def,
    ham112Mu_eq_mul_hamK234, inner_zero_left, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_e3_left, inner_e3_right, e3_apply, conj_trivial,
    Fin.reduceEq, ↓reduceIte]; field_simp [hx, hz]; ring

/-- Ambient coupled bracket `{K_{RL2μ}, H_μ} = 2 k₄ λ_μ (y p_y / z)` (`main.tex:715`). -/
theorem stdSymplecticForm_poissonBracket_kRL2Mu_ham112Mu (lam k₁ k₂ k₃ k₄ : ℝ) {u : Phase3}
    (hu : u ∈ anisoPhaseDomain lam) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (kRL2Mu lam k₁ k₂ k₃ k₄) (ham112Mu lam k₁ k₂ k₃ k₄) u =
      2 * k₄ * lamMu lam u * ypyDivZ u := by
  have hy := anisoPhaseDomain_coord_ne_zero hu 1; have hz := anisoPhaseDomain_coord_ne_zero hu 2
  have h := Dynamics.stdSymplecticForm_poissonBracket_conformal_ham
    (hasFDerivAt_hamK234 k₁ k₂ k₃ k₄ (anisoPhaseDomain_subset_octantPhaseDomain lam hu))
    (hasFDerivAt_kRL2 k₁ k₃ hy) (hasFDerivAt_anisoMu_phase lam (anisoPhaseDomain_denom_ne_zero hu))
    (hasFDerivAt_shiftSqZ lam 1 u)
  change (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (fun y ↦ kRL2 k₁ k₃ y +
        (2 * lam * y.1 1 ^ 2 * y.1 2) * (anisoMu lam y.1 * hamK234 k₁ k₂ k₃ k₄ y))
      (fun y ↦ anisoMu lam y.1 * hamK234 k₁ k₂ k₃ k₄ y) u = _
  rw [h]; simp only [hamK234GradQ_def, anisoFGrad_def, lamMu_def, lamZ_def, ypyDivZ_def,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_e3_left,
    inner_e3_right, e3_apply, conj_trivial, Fin.reduceEq, ↓reduceIte]; field_simp [hy, hz]; ring

/-- Ambient coupled bracket `{y p_y / z, H_μ} = -λ_μ K_{RL2μ}` (`main.tex:716`). -/
theorem stdSymplecticForm_poissonBracket_ypyDivZ_ham112Mu (lam k₁ k₂ k₃ k₄ : ℝ) {u : Phase3}
    (hu : u ∈ anisoPhaseDomain lam) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      ypyDivZ (ham112Mu lam k₁ k₂ k₃ k₄) u = -(lamMu lam u * kRL2Mu lam k₁ k₂ k₃ k₄ u) := by
  have hy := anisoPhaseDomain_coord_ne_zero hu 1; have hz := anisoPhaseDomain_coord_ne_zero hu 2
  have h := Dynamics.stdSymplecticForm_poissonBracket_conformal_ham
    (hasFDerivAt_hamK234 k₁ k₂ k₃ k₄ (anisoPhaseDomain_subset_octantPhaseDomain lam hu))
    (hasFDerivAt_ypyDivZ hz) (hasFDerivAt_anisoMu_phase lam (anisoPhaseDomain_denom_ne_zero hu))
    (hasFDerivAt_zero_phase u)
  rw [show (fun y : Phase3 ↦ ypyDivZ y +
      (0 : ℝ) * (anisoMu lam y.1 * hamK234 k₁ k₂ k₃ k₄ y)) = ypyDivZ by ext y; ring] at h
  change (TauCeti.stdSymplecticForm (V := E3)).poissonBracket ypyDivZ
      (fun y ↦ anisoMu lam y.1 * hamK234 k₁ k₂ k₃ k₄ y) u = _
  rw [h]; simp only [hamK234GradQ_def, anisoFGrad_def, lamMu_def, lamZ_def, kRL2Mu_def, kRL2_def,
    ham112Mu_eq_mul_hamK234, inner_zero_left, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_e3_left, inner_e3_right, e3_apply, conj_trivial,
    Fin.reduceEq, ↓reduceIte]; field_simp [hy, hz]; ring

/-- Coupled bracket `{K_{RL1μ}, H_μ} = 2 k₄ λ_μ (x p_x / z)` on `anisoPhaseDomain lam`. -/
theorem poissonBracket_kRL1Mu_ham112Mu (lam k₁ k₂ k₃ k₄ : ℝ) (u : anisoPhaseDomain lam) :
    (Dynamics.stdSymplecticFormOn E3 (anisoPhaseDomain lam)).poissonBracket
      (Set.domRestrict (anisoPhaseDomain lam) (kRL1Mu lam k₁ k₂ k₃ k₄))
      (ham112MuOn lam k₁ k₂ k₃ k₄) u = 2 * k₄ * lamMu lam u.1 * xpxDivZ u.1 :=
  (stdSymplecticFormOn_poissonBracket_eq (hasFDerivAt_kRL1Mu lam k₁ k₂ k₃ k₄ u.2).differentiableAt
    (hasFDerivAt_ham112Mu lam k₁ k₂ k₃ k₄ u.2).differentiableAt).trans
    (stdSymplecticForm_poissonBracket_kRL1Mu_ham112Mu lam k₁ k₂ k₃ k₄ u.2)

/-- Coupled bracket `{x p_x / z, H_μ} = -λ_μ K_{RL1μ}` on `anisoPhaseDomain lam`. -/
theorem poissonBracket_xpxDivZ_ham112Mu (lam k₁ k₂ k₃ k₄ : ℝ) (u : anisoPhaseDomain lam) :
    (Dynamics.stdSymplecticFormOn E3 (anisoPhaseDomain lam)).poissonBracket
      (Set.domRestrict (anisoPhaseDomain lam) xpxDivZ) (ham112MuOn lam k₁ k₂ k₃ k₄) u =
      -(lamMu lam u.1 * kRL1Mu lam k₁ k₂ k₃ k₄ u.1) :=
  (stdSymplecticFormOn_poissonBracket_eq
    (hasFDerivAt_xpxDivZ (anisoPhaseDomain_coord_ne_zero u.2 2)).differentiableAt
    (hasFDerivAt_ham112Mu lam k₁ k₂ k₃ k₄ u.2).differentiableAt).trans
    (stdSymplecticForm_poissonBracket_xpxDivZ_ham112Mu lam k₁ k₂ k₃ k₄ u.2)

/-- Coupled bracket `{K_{RL2μ}, H_μ} = 2 k₄ λ_μ (y p_y / z)` on `anisoPhaseDomain lam`. -/
theorem poissonBracket_kRL2Mu_ham112Mu (lam k₁ k₂ k₃ k₄ : ℝ) (u : anisoPhaseDomain lam) :
    (Dynamics.stdSymplecticFormOn E3 (anisoPhaseDomain lam)).poissonBracket
      (Set.domRestrict (anisoPhaseDomain lam) (kRL2Mu lam k₁ k₂ k₃ k₄))
      (ham112MuOn lam k₁ k₂ k₃ k₄) u = 2 * k₄ * lamMu lam u.1 * ypyDivZ u.1 :=
  (stdSymplecticFormOn_poissonBracket_eq (hasFDerivAt_kRL2Mu lam k₁ k₂ k₃ k₄ u.2).differentiableAt
    (hasFDerivAt_ham112Mu lam k₁ k₂ k₃ k₄ u.2).differentiableAt).trans
    (stdSymplecticForm_poissonBracket_kRL2Mu_ham112Mu lam k₁ k₂ k₃ k₄ u.2)

/-- Coupled bracket `{y p_y / z, H_μ} = -λ_μ K_{RL2μ}` on `anisoPhaseDomain lam`. -/
theorem poissonBracket_ypyDivZ_ham112Mu (lam k₁ k₂ k₃ k₄ : ℝ) (u : anisoPhaseDomain lam) :
    (Dynamics.stdSymplecticFormOn E3 (anisoPhaseDomain lam)).poissonBracket
      (Set.domRestrict (anisoPhaseDomain lam) ypyDivZ) (ham112MuOn lam k₁ k₂ k₃ k₄) u =
      -(lamMu lam u.1 * kRL2Mu lam k₁ k₂ k₃ k₄ u.1) :=
  (stdSymplecticFormOn_poissonBracket_eq
    (hasFDerivAt_ypyDivZ (anisoPhaseDomain_coord_ne_zero u.2 2)).differentiableAt
    (hasFDerivAt_ham112Mu lam k₁ k₂ k₃ k₄ u.2).differentiableAt).trans
    (stdSymplecticForm_poissonBracket_ypyDivZ_ham112Mu lam k₁ k₂ k₃ k₄ u.2)

end ConformalRungeLenzAndCoupledBrackets

/-! ### 4. Complex Method, Cubic `K_{5λ}`, Quartics `K_{6xλ}`, Matrix & Sign Witness -/

section ConformalComplexAndHigherOrder

/-- First deformed complex observable `M_{1μ} = K_{RL1μ} + i √(2 k₄) (x p_x / z)`
(`main.tex:723`). -/
def m1Mu (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) : ℂ :=
  ⟨kRL1Mu lam k₁ k₂ k₃ k₄ u, Real.sqrt (2 * k₄) * xpxDivZ u⟩

/-- Second deformed complex observable `M_{2μ} = K_{RL2μ} + i √(2 k₄) (y p_y / z)`
(`main.tex:725`). -/
def m2Mu (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) : ℂ :=
  ⟨kRL2Mu lam k₁ k₂ k₃ k₄ u, Real.sqrt (2 * k₄) * ypyDivZ u⟩

/-- Complex Poisson bracket `{M_{1μ}, H_μ} = -i √(2 k₄) λ_μ M_{1μ}` for `0 ≤ k₄`
(`main.tex:729`). -/
theorem complexPoissonBracket_m1Mu (lam k₁ k₂ k₃ k₄ : ℝ) (hk₄ : 0 ≤ k₄)
    (u : anisoPhaseDomain lam) :
    complexPoissonBracket (anisoPhaseDomain lam) (fun y ↦ m1Mu lam k₁ k₂ k₃ k₄ y.1)
      (ham112MuOn lam k₁ k₂ k₃ k₄) u =
      -(Complex.I * ↑(Real.sqrt (2 * k₄) * lamMu lam u.1) * m1Mu lam k₁ k₂ k₃ k₄ u.1) := by
  simpa [m1Mu, Complex.ofReal_mul, mul_assoc] using complexPoissonBracket_of_pair
    (Ω := anisoPhaseDomain lam)
    (A := Set.domRestrict (anisoPhaseDomain lam) (kRL1Mu lam k₁ k₂ k₃ k₄))
    (B := Set.domRestrict (anisoPhaseDomain lam) xpxDivZ) (H := ham112MuOn lam k₁ k₂ k₃ k₄)
    (Λ := Set.domRestrict (anisoPhaseDomain lam) (lamMu lam)) (c := 2 * k₄) (by linarith) u
    (poissonBracket_kRL1Mu_ham112Mu lam k₁ k₂ k₃ k₄ u)
    (poissonBracket_xpxDivZ_ham112Mu lam k₁ k₂ k₃ k₄ u)

/-- Complex Poisson bracket `{M_{2μ}, H_μ} = -i √(2 k₄) λ_μ M_{2μ}` for `0 ≤ k₄`
(`main.tex:731`). -/
theorem complexPoissonBracket_m2Mu (lam k₁ k₂ k₃ k₄ : ℝ) (hk₄ : 0 ≤ k₄)
    (u : anisoPhaseDomain lam) :
    complexPoissonBracket (anisoPhaseDomain lam) (fun y ↦ m2Mu lam k₁ k₂ k₃ k₄ y.1)
      (ham112MuOn lam k₁ k₂ k₃ k₄) u =
      -(Complex.I * ↑(Real.sqrt (2 * k₄) * lamMu lam u.1) * m2Mu lam k₁ k₂ k₃ k₄ u.1) := by
  simpa [m2Mu, Complex.ofReal_mul, mul_assoc] using complexPoissonBracket_of_pair
    (Ω := anisoPhaseDomain lam)
    (A := Set.domRestrict (anisoPhaseDomain lam) (kRL2Mu lam k₁ k₂ k₃ k₄))
    (B := Set.domRestrict (anisoPhaseDomain lam) ypyDivZ) (H := ham112MuOn lam k₁ k₂ k₃ k₄)
    (Λ := Set.domRestrict (anisoPhaseDomain lam) (lamMu lam)) (c := 2 * k₄) (by linarith) u
    (poissonBracket_kRL2Mu_ham112Mu lam k₁ k₂ k₃ k₄ u)
    (poissonBracket_ypyDivZ_ham112Mu lam k₁ k₂ k₃ k₄ u)

private lemma mdifferentiableAt_m1Mu (lam k₁ k₂ k₃ k₄ : ℝ) (u : anisoPhaseDomain lam) :
    MDifferentiableAt 𝓘(ℝ, Phase3) 𝓘(ℝ)
      (fun y : anisoPhaseDomain lam ↦ (m1Mu lam k₁ k₂ k₃ k₄ y.1).re) u ∧
    MDifferentiableAt 𝓘(ℝ, Phase3) 𝓘(ℝ)
      (fun y : anisoPhaseDomain lam ↦ (m1Mu lam k₁ k₂ k₃ k₄ y.1).im) u :=
  ⟨(contMDiff_on_open (contDiffOn_kRL1Mu lam k₁ k₂ k₃ k₄) u).mdifferentiableAt (by simp),
   (contMDiff_on_open (contDiffOn_const.mul
     (contDiffOn_xpxDivZ.mono (anisoPhaseDomain_subset_octantPhaseDomain lam))) u).mdifferentiableAt
     (by simp)⟩

private lemma mdifferentiableAt_m2Mu (lam k₁ k₂ k₃ k₄ : ℝ) (u : anisoPhaseDomain lam) :
    MDifferentiableAt 𝓘(ℝ, Phase3) 𝓘(ℝ)
      (fun y : anisoPhaseDomain lam ↦ (m2Mu lam k₁ k₂ k₃ k₄ y.1).re) u ∧
    MDifferentiableAt 𝓘(ℝ, Phase3) 𝓘(ℝ)
      (fun y : anisoPhaseDomain lam ↦ (m2Mu lam k₁ k₂ k₃ k₄ y.1).im) u :=
  ⟨(contMDiff_on_open (contDiffOn_kRL2Mu lam k₁ k₂ k₃ k₄) u).mdifferentiableAt (by simp),
   (contMDiff_on_open (contDiffOn_const.mul
     (contDiffOn_ypyDivZ.mono (anisoPhaseDomain_subset_octantPhaseDomain lam))) u).mdifferentiableAt
     (by simp)⟩

/-- Hermitian product `{M_{1μ} M_{1μ}*, H_μ} = 0` for `0 ≤ k₄` (`main.tex:735`). -/
theorem complexPoissonBracket_m1Mu_mul_conj (lam k₁ k₂ k₃ k₄ : ℝ) (hk₄ : 0 ≤ k₄)
    (u : anisoPhaseDomain lam) :
    complexPoissonBracket (anisoPhaseDomain lam)
      (fun y ↦ m1Mu lam k₁ k₂ k₃ k₄ y.1 * star (m1Mu lam k₁ k₂ k₃ k₄ y.1))
      (ham112MuOn lam k₁ k₂ k₃ k₄) u = 0 :=
  have ⟨hre, him⟩ := mdifferentiableAt_m1Mu lam k₁ k₂ k₃ k₄ u
  complexPoissonBracket_mul_conj_zero
    (α := fun y : anisoPhaseDomain lam ↦ Real.sqrt (2 * k₄) * lamMu lam y.1) u hre him hre him
    (complexPoissonBracket_m1Mu lam k₁ k₂ k₃ k₄ hk₄ u)
    (complexPoissonBracket_m1Mu lam k₁ k₂ k₃ k₄ hk₄ u)

/-- Hermitian product `{M_{2μ} M_{2μ}*, H_μ} = 0` for `0 ≤ k₄` (`main.tex:740`). -/
theorem complexPoissonBracket_m2Mu_mul_conj (lam k₁ k₂ k₃ k₄ : ℝ) (hk₄ : 0 ≤ k₄)
    (u : anisoPhaseDomain lam) :
    complexPoissonBracket (anisoPhaseDomain lam)
      (fun y ↦ m2Mu lam k₁ k₂ k₃ k₄ y.1 * star (m2Mu lam k₁ k₂ k₃ k₄ y.1))
      (ham112MuOn lam k₁ k₂ k₃ k₄) u = 0 :=
  have ⟨hre, him⟩ := mdifferentiableAt_m2Mu lam k₁ k₂ k₃ k₄ u
  complexPoissonBracket_mul_conj_zero
    (α := fun y : anisoPhaseDomain lam ↦ Real.sqrt (2 * k₄) * lamMu lam y.1) u hre him hre him
    (complexPoissonBracket_m2Mu lam k₁ k₂ k₃ k₄ hk₄ u)
    (complexPoissonBracket_m2Mu lam k₁ k₂ k₃ k₄ hk₄ u)

/-- Mixed Hermitian product `{M_{1μ} M_{2μ}*, H_μ} = 0` for `0 ≤ k₄` (`main.tex:745`). -/
theorem complexPoissonBracket_m1Mu_mul_conj_m2Mu (lam k₁ k₂ k₃ k₄ : ℝ) (hk₄ : 0 ≤ k₄)
    (u : anisoPhaseDomain lam) :
    complexPoissonBracket (anisoPhaseDomain lam)
      (fun y ↦ m1Mu lam k₁ k₂ k₃ k₄ y.1 * star (m2Mu lam k₁ k₂ k₃ k₄ y.1))
      (ham112MuOn lam k₁ k₂ k₃ k₄) u = 0 :=
  have ⟨h1re, h1im⟩ := mdifferentiableAt_m1Mu lam k₁ k₂ k₃ k₄ u
  have ⟨h2re, h2im⟩ := mdifferentiableAt_m2Mu lam k₁ k₂ k₃ k₄ u
  complexPoissonBracket_mul_conj_zero
    (α := fun y : anisoPhaseDomain lam ↦ Real.sqrt (2 * k₄) * lamMu lam y.1) u h1re h1im h2re h2im
    (complexPoissonBracket_m1Mu lam k₁ k₂ k₃ k₄ hk₄ u)
    (complexPoissonBracket_m2Mu lam k₁ k₂ k₃ k₄ hk₄ u)

/-- Unscaled deformed cubic integral `(y p_y K_{RL1μ} - x p_x K_{RL2μ}) / z`. -/
def k5RawLam (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) : ℝ :=
  (u.1 1 * u.2 1 * kRL1Mu lam k₁ k₂ k₃ k₄ u - u.1 0 * u.2 0 * kRL2Mu lam k₁ k₂ k₃ k₄ u) / u.1 2

/-- Definitional expansion of `k5RawLam`. -/
theorem k5RawLam_def (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    k5RawLam lam k₁ k₂ k₃ k₄ u =
      (u.1 1 * u.2 1 * kRL1Mu lam k₁ k₂ k₃ k₄ u -
        u.1 0 * u.2 0 * kRL2Mu lam k₁ k₂ k₃ k₄ u) / u.1 2 := by rfl

/-- Deformed cubic integral `K_{5λ} = (√(2 k₄) / z) (y p_y K_{RL1μ} - x p_x K_{RL2μ})`
(`main.tex:759`). -/
def k5Lam (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) : ℝ :=
  Real.sqrt (2 * k₄) * k5RawLam lam k₁ k₂ k₃ k₄ u

/-- Definitional expansion of `k5Lam`. -/
theorem k5Lam_def (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    k5Lam lam k₁ k₂ k₃ k₄ u = Real.sqrt (2 * k₄) * k5RawLam lam k₁ k₂ k₃ k₄ u := by rfl

/-- First deformed quartic integral `K_{6aλ} = K_{RL1μ} K_{RL2μ} + (2 k₄ / z²) (x p_x)(y p_y)`
(`main.tex:766`). -/
def k6aLam (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) : ℝ :=
  kRL1Mu lam k₁ k₂ k₃ k₄ u * kRL2Mu lam k₁ k₂ k₃ k₄ u + 2 * k₄ * xpxDivZ u * ypyDivZ u

/-- Definitional expansion of `k6aLam`. -/
theorem k6aLam_def (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    k6aLam lam k₁ k₂ k₃ k₄ u =
      kRL1Mu lam k₁ k₂ k₃ k₄ u * kRL2Mu lam k₁ k₂ k₃ k₄ u + 2 * k₄ * xpxDivZ u * ypyDivZ u := by rfl

/-- Second deformed quartic integral `K_{6bλ} = K_{RL1μ}² + (2 k₄ / z²) (x p_x)²`
(`main.tex:768`). -/
def k6bLam (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) : ℝ :=
  kRL1Mu lam k₁ k₂ k₃ k₄ u ^ 2 + 2 * k₄ * xpxDivZ u ^ 2

/-- Definitional expansion of `k6bLam`. -/
theorem k6bLam_def (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    k6bLam lam k₁ k₂ k₃ k₄ u = kRL1Mu lam k₁ k₂ k₃ k₄ u ^ 2 + 2 * k₄ * xpxDivZ u ^ 2 := by rfl

/-- Third deformed quartic integral `K_{6cλ} = K_{RL2μ}² + (2 k₄ / z²) (y p_y)²`
(`main.tex:770`). -/
def k6cLam (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) : ℝ :=
  kRL2Mu lam k₁ k₂ k₃ k₄ u ^ 2 + 2 * k₄ * ypyDivZ u ^ 2

/-- Definitional expansion of `k6cLam`. -/
theorem k6cLam_def (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    k6cLam lam k₁ k₂ k₃ k₄ u = kRL2Mu lam k₁ k₂ k₃ k₄ u ^ 2 + 2 * k₄ * ypyDivZ u ^ 2 := by rfl

/-- Real-analyticity of `k5RawLam` on `anisoPhaseDomain lam`. -/
theorem contDiffOn_k5RawLam (lam k₁ k₂ k₃ k₄ : ℝ) :
    ContDiffOn ℝ ω (k5RawLam lam k₁ k₂ k₃ k₄) (anisoPhaseDomain lam) := by
  rw [show k5RawLam lam k₁ k₂ k₃ k₄ =
      fun u ↦ ypyDivZ u * kRL1Mu lam k₁ k₂ k₃ k₄ u - xpxDivZ u * kRL2Mu lam k₁ k₂ k₃ k₄ u by
    ext u; simp only [k5RawLam_def, xpxDivZ_def, ypyDivZ_def]; ring]
  exact ((contDiffOn_ypyDivZ.mono (anisoPhaseDomain_subset_octantPhaseDomain lam)).mul
    (contDiffOn_kRL1Mu lam k₁ k₂ k₃ k₄)).sub
    ((contDiffOn_xpxDivZ.mono (anisoPhaseDomain_subset_octantPhaseDomain lam)).mul
      (contDiffOn_kRL2Mu lam k₁ k₂ k₃ k₄))

/-- Real-analyticity of `k6aLam` on `anisoPhaseDomain lam`. -/
theorem contDiffOn_k6aLam (lam k₁ k₂ k₃ k₄ : ℝ) :
    ContDiffOn ℝ ω (k6aLam lam k₁ k₂ k₃ k₄) (anisoPhaseDomain lam) :=
  ((contDiffOn_kRL1Mu lam k₁ k₂ k₃ k₄).mul (contDiffOn_kRL2Mu lam k₁ k₂ k₃ k₄)).add
    ((contDiffOn_const.mul
      (contDiffOn_xpxDivZ.mono (anisoPhaseDomain_subset_octantPhaseDomain lam))).mul
      (contDiffOn_ypyDivZ.mono (anisoPhaseDomain_subset_octantPhaseDomain lam)))

/-- Real-analyticity of `k6bLam` on `anisoPhaseDomain lam`. -/
theorem contDiffOn_k6bLam (lam k₁ k₂ k₃ k₄ : ℝ) :
    ContDiffOn ℝ ω (k6bLam lam k₁ k₂ k₃ k₄) (anisoPhaseDomain lam) :=
  ((contDiffOn_kRL1Mu lam k₁ k₂ k₃ k₄).pow 2).add
    (contDiffOn_const.mul
      ((contDiffOn_xpxDivZ.mono (anisoPhaseDomain_subset_octantPhaseDomain lam)).pow 2))

/-- Real-analyticity of `k6cLam` on `anisoPhaseDomain lam`. -/
theorem contDiffOn_k6cLam (lam k₁ k₂ k₃ k₄ : ℝ) :
    ContDiffOn ℝ ω (k6cLam lam k₁ k₂ k₃ k₄) (anisoPhaseDomain lam) :=
  ((contDiffOn_kRL2Mu lam k₁ k₂ k₃ k₄).pow 2).add
    (contDiffOn_const.mul
      ((contDiffOn_ypyDivZ.mono (anisoPhaseDomain_subset_octantPhaseDomain lam)).pow 2))

/-- `k5RawLam` is a first integral of `H_μ` for all `λ, k₁, k₂, k₃, k₄ : ℝ`. -/
theorem isFirstIntegral_k5RawLam (lam k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 (anisoPhaseDomain lam)).IsFirstIntegral
      (ham112MuOn lam k₁ k₂ k₃ k₄)
      (Set.domRestrict (anisoPhaseDomain lam) (k5RawLam lam k₁ k₂ k₃ k₄)) := by
  have h := Dynamics.isFirstIntegral_mul_sub_mul
    (σ := Dynamics.stdSymplecticFormOn E3 (anisoPhaseDomain lam))
    (H := ham112MuOn lam k₁ k₂ k₃ k₄) (Λ := Set.domRestrict (anisoPhaseDomain lam) (lamMu lam))
    (2 * k₄) (contMDiff_on_open (contDiffOn_kRL2Mu lam k₁ k₂ k₃ k₄))
    (contMDiff_on_open (contDiffOn_ypyDivZ.mono (anisoPhaseDomain_subset_octantPhaseDomain lam)))
    (contMDiff_on_open (contDiffOn_kRL1Mu lam k₁ k₂ k₃ k₄))
    (contMDiff_on_open (contDiffOn_xpxDivZ.mono (anisoPhaseDomain_subset_octantPhaseDomain lam)))
    (poissonBracket_kRL2Mu_ham112Mu lam k₁ k₂ k₃ k₄)
    (poissonBracket_ypyDivZ_ham112Mu lam k₁ k₂ k₃ k₄)
    (poissonBracket_kRL1Mu_ham112Mu lam k₁ k₂ k₃ k₄)
    (poissonBracket_xpxDivZ_ham112Mu lam k₁ k₂ k₃ k₄)
  rwa [show (fun y : anisoPhaseDomain lam ↦
      ypyDivZ y.1 * kRL1Mu lam k₁ k₂ k₃ k₄ y.1 - xpxDivZ y.1 * kRL2Mu lam k₁ k₂ k₃ k₄ y.1) =
      Set.domRestrict (anisoPhaseDomain lam) (k5RawLam lam k₁ k₂ k₃ k₄) by
    ext y; simp only [Set.domRestrict_apply, k5RawLam_def, xpxDivZ_def, ypyDivZ_def]; ring] at h

/-- `K_{5λ}` is a first integral of `H_μ` for all `λ, k₁, k₂, k₃, k₄ : ℝ` (`main.tex:761`). -/
theorem isFirstIntegral_k5Lam (lam k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 (anisoPhaseDomain lam)).IsFirstIntegral
      (ham112MuOn lam k₁ k₂ k₃ k₄)
      (Set.domRestrict (anisoPhaseDomain lam) (k5Lam lam k₁ k₂ k₃ k₄)) := by
  rw [TauCeti.SmoothTwoForm.isFirstIntegral_iff]; intro u
  have hsm := (Dynamics.stdSymplecticFormOn E3
      (anisoPhaseDomain lam)).poissonBracket_const_smul_left
    (f := Set.domRestrict (anisoPhaseDomain lam) (k5RawLam lam k₁ k₂ k₃ k₄))
    (g := ham112MuOn lam k₁ k₂ k₃ k₄) (Real.sqrt (2 * k₄)) u
  rw [show (Real.sqrt (2 * k₄) •
        Set.domRestrict (anisoPhaseDomain lam) (k5RawLam lam k₁ k₂ k₃ k₄)) =
      Set.domRestrict (anisoPhaseDomain lam) (k5Lam lam k₁ k₂ k₃ k₄) from rfl,
    (TauCeti.SmoothTwoForm.isFirstIntegral_iff.1 (isFirstIntegral_k5RawLam lam k₁ k₂ k₃ k₄)) u,
    smul_zero] at hsm; exact hsm

/-- `K_{6aλ}` is a first integral of `H_μ` for all `λ, k₁, k₂, k₃, k₄ : ℝ` (`main.tex:767`). -/
theorem isFirstIntegral_k6aLam (lam k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 (anisoPhaseDomain lam)).IsFirstIntegral
      (ham112MuOn lam k₁ k₂ k₃ k₄)
      (Set.domRestrict (anisoPhaseDomain lam) (k6aLam lam k₁ k₂ k₃ k₄)) :=
  Dynamics.isFirstIntegral_mul_add_mul
    (σ := Dynamics.stdSymplecticFormOn E3 (anisoPhaseDomain lam))
    (H := ham112MuOn lam k₁ k₂ k₃ k₄) (Λ := Set.domRestrict (anisoPhaseDomain lam) (lamMu lam))
    (2 * k₄) (contMDiff_on_open (contDiffOn_kRL1Mu lam k₁ k₂ k₃ k₄))
    (contMDiff_on_open (contDiffOn_xpxDivZ.mono (anisoPhaseDomain_subset_octantPhaseDomain lam)))
    (contMDiff_on_open (contDiffOn_kRL2Mu lam k₁ k₂ k₃ k₄))
    (contMDiff_on_open (contDiffOn_ypyDivZ.mono (anisoPhaseDomain_subset_octantPhaseDomain lam)))
    (poissonBracket_kRL1Mu_ham112Mu lam k₁ k₂ k₃ k₄)
    (poissonBracket_xpxDivZ_ham112Mu lam k₁ k₂ k₃ k₄)
    (poissonBracket_kRL2Mu_ham112Mu lam k₁ k₂ k₃ k₄)
    (poissonBracket_ypyDivZ_ham112Mu lam k₁ k₂ k₃ k₄)

/-- `K_{6bλ}` is a first integral of `H_μ` for all `λ, k₁, k₂, k₃, k₄ : ℝ` (`main.tex:769`). -/
theorem isFirstIntegral_k6bLam (lam k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 (anisoPhaseDomain lam)).IsFirstIntegral
      (ham112MuOn lam k₁ k₂ k₃ k₄)
      (Set.domRestrict (anisoPhaseDomain lam) (k6bLam lam k₁ k₂ k₃ k₄)) :=
  Dynamics.isFirstIntegral_sq_add_mul_sq
    (σ := Dynamics.stdSymplecticFormOn E3 (anisoPhaseDomain lam))
    (H := ham112MuOn lam k₁ k₂ k₃ k₄) (Λ := Set.domRestrict (anisoPhaseDomain lam) (lamMu lam))
    (2 * k₄) (contMDiff_on_open (contDiffOn_kRL1Mu lam k₁ k₂ k₃ k₄))
    (contMDiff_on_open (contDiffOn_xpxDivZ.mono (anisoPhaseDomain_subset_octantPhaseDomain lam)))
    (poissonBracket_kRL1Mu_ham112Mu lam k₁ k₂ k₃ k₄)
    (poissonBracket_xpxDivZ_ham112Mu lam k₁ k₂ k₃ k₄)

/-- `K_{6cλ}` is a first integral of `H_μ` for all `λ, k₁, k₂, k₃, k₄ : ℝ` (`main.tex:771`). -/
theorem isFirstIntegral_k6cLam (lam k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 (anisoPhaseDomain lam)).IsFirstIntegral
      (ham112MuOn lam k₁ k₂ k₃ k₄)
      (Set.domRestrict (anisoPhaseDomain lam) (k6cLam lam k₁ k₂ k₃ k₄)) :=
  Dynamics.isFirstIntegral_sq_add_mul_sq
    (σ := Dynamics.stdSymplecticFormOn E3 (anisoPhaseDomain lam))
    (H := ham112MuOn lam k₁ k₂ k₃ k₄) (Λ := Set.domRestrict (anisoPhaseDomain lam) (lamMu lam))
    (2 * k₄) (contMDiff_on_open (contDiffOn_kRL2Mu lam k₁ k₂ k₃ k₄))
    (contMDiff_on_open (contDiffOn_ypyDivZ.mono (anisoPhaseDomain_subset_octantPhaseDomain lam)))
    (poissonBracket_kRL2Mu_ham112Mu lam k₁ k₂ k₃ k₄)
    (poissonBracket_ypyDivZ_ham112Mu lam k₁ k₂ k₃ k₄)

/-- For `0 ≤ k₄`, `K_{6aλ} = Re(M_{1μ} M_{2μ}*)` (`main.tex:752`). -/
theorem k6aLam_eq_re_m1Mu_mul_star_m2Mu (lam k₁ k₂ k₃ k₄ : ℝ) (hk₄ : 0 ≤ k₄) (u : Phase3) :
    k6aLam lam k₁ k₂ k₃ k₄ u =
      (m1Mu lam k₁ k₂ k₃ k₄ u * star (m2Mu lam k₁ k₂ k₃ k₄ u)).re := by
  simp only [k6aLam, m1Mu, m2Mu, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  linear_combination -(xpxDivZ u * ypyDivZ u) * Real.mul_self_sqrt (show 0 ≤ 2 * k₄ by linarith)

/-- For `0 ≤ k₄`, `K_{6bλ} = |M_{1μ}|²` (`main.tex:753`). -/
theorem k6bLam_eq_normSq_m1Mu (lam k₁ k₂ k₃ k₄ : ℝ) (hk₄ : 0 ≤ k₄) (u : Phase3) :
    k6bLam lam k₁ k₂ k₃ k₄ u = Complex.normSq (m1Mu lam k₁ k₂ k₃ k₄ u) := by
  simp only [k6bLam, m1Mu, Complex.normSq_apply]
  linear_combination -(xpxDivZ u ^ 2) * Real.mul_self_sqrt (show 0 ≤ 2 * k₄ by linarith)

/-- For `0 ≤ k₄`, `K_{6cλ} = |M_{2μ}|²` (`main.tex:753`). -/
theorem k6cLam_eq_normSq_m2Mu (lam k₁ k₂ k₃ k₄ : ℝ) (hk₄ : 0 ≤ k₄) (u : Phase3) :
    k6cLam lam k₁ k₂ k₃ k₄ u = Complex.normSq (m2Mu lam k₁ k₂ k₃ k₄ u) := by
  simp only [k6cLam, m2Mu, Complex.normSq_apply]
  linear_combination -(ypyDivZ u ^ 2) * Real.mul_self_sqrt (show 0 ≤ 2 * k₄ by linarith)

/-- Exact sign identity relating `main.tex:751` and `main.tex:759`:
`Im(M_{1μ} M_{2μ}*) = -K_{5λ}`. -/
theorem im_m1Mu_mul_star_m2Mu_eq_neg_k5Lam (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    (m1Mu lam k₁ k₂ k₃ k₄ u * star (m2Mu lam k₁ k₂ k₃ k₄ u)).im = -k5Lam lam k₁ k₂ k₃ k₄ u := by
  simp only [m1Mu, m2Mu, k5Lam, k5RawLam, xpxDivZ_def, ypyDivZ_def, Complex.star_def,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

/-- **Source discrepancy witness (Eqs. (32)–(33), `main.tex:751,759` in `arXiv:2109.04937v1`).**
At nondegenerate parameters `(λ, k₁, k₂, k₃, k₄) = (1/12, 1, 1, 1, 1/2)` and
`u = ((1, 1, 1), (1, 2, 3)) ∈ anisoPhaseDomain (1/12)`, `Im(M_{1μ} M_{2μ}*) = -43/6` whereas the
explicit cubic formula gives `K_{5λ} = +43/6`, so `Im(M_{1μ} M_{2μ}*) ≠ K_{5λ}`. -/
theorem erratum_eq32_im_ne_k5Lam :
    ∃ u : Phase3, u ∈ anisoPhaseDomain (1 / 12) ∧
      (m1Mu (1 / 12) 1 1 1 (1 / 2) u * star (m2Mu (1 / 12) 1 1 1 (1 / 2) u)).im ≠
        k5Lam (1 / 12) 1 1 1 (1 / 2) u := by
  refine ⟨(!₂[1, 1, 1], !₂[1, 2, 3]), ?_, ?_⟩
  · simp only [mem_anisoPhaseDomain_iff, anisoDenom_def, anisoF_def]; norm_num
  · rw [im_m1Mu_mul_star_m2Mu_eq_neg_k5Lam]
    simp only [k5Lam_def, k5RawLam_def, kRL1Mu_def, kRL2Mu_def, kRL1_def, kRL2_def,
      ham112Mu_eq_mul_hamK234, anisoMu_def, anisoDenom_def, anisoF_def, hamK234_def]; norm_num

/-- Euclidean limit `lim_{λ → 0} K_{6aλ} = K_{6a}`. -/
theorem tendsto_k6aLam_zero (k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    Filter.Tendsto (fun lam ↦ k6aLam lam k₁ k₂ k₃ k₄ u) (nhds 0) (nhds (k6aEuc k₁ k₂ k₃ k₄ u)) := by
  have hc : ContinuousAt (fun lam : ℝ ↦ k6aLam lam k₁ k₂ k₃ k₄ u) 0 := by
    unfold k6aLam kRL1Mu kRL2Mu ham112Mu anisoMu anisoDenom; fun_prop (disch := norm_num)
  simpa [k6aLam, kRL1Mu, kRL2Mu, k6aEuc_def] using hc.tendsto

/-- Euclidean limit `lim_{λ → 0} K_{6bλ} = K_{6b}`. -/
theorem tendsto_k6bLam_zero (k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    Filter.Tendsto (fun lam ↦ k6bLam lam k₁ k₂ k₃ k₄ u) (nhds 0) (nhds (k6bEuc k₁ k₂ k₄ u)) := by
  have hc : ContinuousAt (fun lam : ℝ ↦ k6bLam lam k₁ k₂ k₃ k₄ u) 0 := by
    unfold k6bLam kRL1Mu ham112Mu anisoMu anisoDenom; fun_prop (disch := norm_num)
  simpa [k6bLam, kRL1Mu, k6bEuc_def] using hc.tendsto

/-- Euclidean limit `lim_{λ → 0} K_{6cλ} = K_{6c}`. -/
theorem tendsto_k6cLam_zero (k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    Filter.Tendsto (fun lam ↦ k6cLam lam k₁ k₂ k₃ k₄ u) (nhds 0) (nhds (k6cEuc k₁ k₃ k₄ u)) := by
  have hc : ContinuousAt (fun lam : ℝ ↦ k6cLam lam k₁ k₂ k₃ k₄ u) 0 := by
    unfold k6cLam kRL2Mu ham112Mu anisoMu anisoDenom; fun_prop (disch := norm_num)
  simpa [k6cLam, kRL2Mu, k6cEuc_def] using hc.tendsto

/-- Symmetric `2 × 2` matrix `[M_{K6λ}]` of deformed quartic integrals (`main.tex:774`). -/
def matK6Lam (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![k6bLam lam k₁ k₂ k₃ k₄ u, k6aLam lam k₁ k₂ k₃ k₄ u;
     k6aLam lam k₁ k₂ k₃ k₄ u, k6cLam lam k₁ k₂ k₃ k₄ u]

/-- The matrix `[M_{K6λ}]` is symmetric. -/
theorem matK6Lam_isSymm (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    (matK6Lam lam k₁ k₂ k₃ k₄ u).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- General determinant identity `det [M_{K6λ}] = 2 k₄ (k5RawLam)²` for all `k₄ : ℝ`. -/
theorem matK6Lam_det (lam k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    (matK6Lam lam k₁ k₂ k₃ k₄ u).det = 2 * k₄ * k5RawLam lam k₁ k₂ k₃ k₄ u ^ 2 := by
  simp only [matK6Lam, Matrix.det_fin_two_of, k6aLam, k6bLam, k6cLam, k5RawLam, xpxDivZ_def,
    ypyDivZ_def]; ring

/-- Determinant identity `det [M_{K6λ}] = K_{5λ}²` for `0 ≤ k₄` (`main.tex:778`). -/
theorem matK6Lam_det_eq_k5Lam_sq (lam k₁ k₂ k₃ k₄ : ℝ) (hk₄ : 0 ≤ k₄) (u : Phase3) :
    (matK6Lam lam k₁ k₂ k₃ k₄ u).det = k5Lam lam k₁ k₂ k₃ k₄ u ^ 2 := by
  rw [matK6Lam_det, k5Lam, mul_pow, Real.sq_sqrt (by linarith)]

end ConformalComplexAndHigherOrder

end Papers.arxiv_2109_04937

end
