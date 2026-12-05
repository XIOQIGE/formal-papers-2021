module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Munshi, Rongwei Yang, "Maxwell's
   Equations in Complex Variables", arXiv:2101.09534, https://arxiv.org/abs/2101.09534. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Papers.arxiv_2101_09534.Maxwell

/-!
# Section 4.1: Maxwell's Equations in Complex Variables under the Euclidean Metric

This module formalizes Section 4.1 of Sachin Munshi and Rongwei Yang,
*Maxwell's Equations in Complex Variables* (`arXiv:2101.09534v1`):

1. **Euclidean Hodge Dual & Self-Duality (Equations (4.8)–(4.10), Corollary 4.1)**:
   - Explicit expansion of $\star_{\mathrm{Eucl}} F_\omega$ (eq. (4.8)).
   - Component criteria for Euclidean self-duality (eq. (4.9)) and anti-self-duality
     (eq. (4.10)), and Corollary 4.1 ($\langle \mathbf{E}, \mathbf{B} \rangle \ge 0$ with
     equality iff $F_\omega = 0$).
2. **Holomorphic / Conjugate-Holomorphic Potentials & 1D Dynamics (Proposition 4.2,
   Corollary 4.3, Example 4.4)**:
   - Proposition 4.2 (`hol1`, eq. (4.11)) and Corollary 4.3 (`hol2`): when $f_1, f_2$ are
     holomorphic and $f_{\bar{1}}, f_{\bar{2}}$ are conjugate holomorphic, $F_\omega$ is a
     Euclidean self-dual vacuum solution and $\mathbf{E} = \mathbf{B}$.
   - Non-holomorphic self-dual and anti-self-dual examples (lines 586–587) and Example 4.4
     (eqs. (4.12)–(4.14)) characterizing self-dual $\tau = f_1(dz_1 + d\bar{z}_1) +
     f_2(dz_2 + d\bar{z}_2)$.
3. **General Current Form & Main Euclidean Theorem (Equations (4.15)–(4.17), Theorem 4.5 /
   Theorem 1.1)**:
   - Explicit formulas for $d\star_{\mathrm{Eucl}} F_\omega$ (eq. (4.15)) and
     $\star_{\mathrm{Eucl}} d\star_{\mathrm{Eucl}} F_\omega = J$ (eqs. (4.16)–(4.17)).
   - Theorem 4.5 (`thm:main1`): for harmonic $f_j, f_{\bar{j}}$ ($\nabla^2 f_j = \nabla^2
     f_{\bar{j}} = 0$), $\omega$ solves the source-free Euclidean Maxwell equations iff
     $\bar{\partial}_1 f_1 + \bar{\partial}_2 f_2 + \partial_1 f_{\bar{1}} +
     \partial_2 f_{\bar{2}}$ is constant.
4. **Dirac Monopole & Non-Self-Dual Vacuum Solutions (Examples 4.6 and 4.7)**:
   - Example 4.6 (`monople`, eq. (4.19)): $\omega = \frac{1}{2}(\eta - \bar{\eta})$ with
     $\mathbf{E} = \mathbf{B} = (-2i, 0, 0)$ and $\langle \mathbf{E}, \mathbf{B} \rangle = 4$.
   - Example 4.7: verification that the printed coefficients in line 713 are actually self-dual,
     together with the repaired non-self-dual harmonic vacuum solution $f_{\bar{1}} =
     2z_1 + \bar{z}_1$.
-/

namespace Papers.arxiv_2101_09534

open scoped Manifold

@[expose] public section

/-! ### 1. Euclidean Hodge Star of $F_\omega$ and Self-Duality (Eqs. (4.8)–(4.10)) -/

section EuclideanSelfDuality

/-- **Equation (4.8)**: Euclidean Hodge dual of the curvature $2$-form $F_\omega$:
$\star_{\mathrm{Eucl}} F_\omega = (\partial_1 f_2 - \partial_2 f_1)\,dz_1\wedge dz_2 +
(\bar{\partial}_1 f_{\bar{2}} - \bar{\partial}_2 f_{\bar{1}})\,d\bar{z}_1\wedge d\bar{z}_2 -
(\partial_1 f_{\bar{2}} - \bar{\partial}_2 f_1)\,dz_1\wedge d\bar{z}_2 -
(\partial_2 f_{\bar{1}} - \bar{\partial}_1 f_2)\,dz_2\wedge d\bar{z}_1 +
(\partial_2 f_{\bar{2}} - \bar{\partial}_2 f_2)\,dz_1\wedge d\bar{z}_1 +
(\partial_1 f_{\bar{1}} - \bar{\partial}_1 f_1)\,dz_2\wedge d\bar{z}_2$. -/
theorem hodgeEucl2_curvatureForm (f₁ f₂ fb₁ fb₂ : C2 → ℂ) (z : C2) :
    hodgeEucl2 (curvatureForm f₁ f₂ fb₁ fb₂ z) =
      F12 f₁ f₂ z • dz1_dz2 +
      Fb1b2 fb₁ fb₂ z • dzBar1_dzBar2 -
      F1b2 f₁ fb₂ z • dz1_dzBar2 -
      F2b1 f₂ fb₁ z • dz2_dzBar1 +
      F2b2 f₂ fb₂ z • dz1_dzBar1 +
      F1b1 f₁ fb₁ z • dz2_dzBar2 := by
  rw [curvatureForm_def, hodgeEucl2_basis]
  module

/-- **Equation (4.9)**: In the Euclidean metric, $F_\omega$ is self-dual at $z$ if and only if
$\partial_1 f_{\bar{1}} - \bar{\partial}_1 f_1 = \partial_2 f_{\bar{2}} - \bar{\partial}_2 f_2$
and $\partial_1 f_{\bar{2}} - \bar{\partial}_2 f_1 = \partial_2 f_{\bar{1}} -
\bar{\partial}_1 f_2 = 0$. -/
theorem isEuclSelfDual2_curvatureForm_iff (f₁ f₂ fb₁ fb₂ : C2 → ℂ) (z : C2) :
    IsEuclSelfDual2 (curvatureForm f₁ f₂ fb₁ fb₂ z) ↔
      del1 fb₁ z - delBar1 f₁ z = del2 fb₂ z - delBar2 f₂ z ∧
      del1 fb₂ z - delBar2 f₁ z = 0 ∧
      del2 fb₁ z - delBar1 f₂ z = 0 := by
  rw [curvatureForm_def, isEuclSelfDual2_basis_iff]
  rfl

/-- **Equation (4.10)**: In the Euclidean metric, $F_\omega$ is anti-self-dual at $z$ if and only
if $\partial_1 f_{\bar{1}} - \bar{\partial}_1 f_1 = -(\partial_2 f_{\bar{2}} -
\bar{\partial}_2 f_2)$ and $\partial_1 f_2 - \partial_2 f_1 = \bar{\partial}_1 f_{\bar{2}} -
\bar{\partial}_2 f_{\bar{1}} = 0$. -/
theorem isEuclAntiSelfDual2_curvatureForm_iff (f₁ f₂ fb₁ fb₂ : C2 → ℂ) (z : C2) :
    IsEuclAntiSelfDual2 (curvatureForm f₁ f₂ fb₁ fb₂ z) ↔
      del1 fb₁ z - delBar1 f₁ z = -(del2 fb₂ z - delBar2 f₂ z) ∧
      del1 f₂ z - del2 f₁ z = 0 ∧
      delBar1 fb₂ z - delBar2 fb₁ z = 0 := by
  rw [curvatureForm_def, isEuclAntiSelfDual2_basis_iff,
    F1b1_def, F2b2_def, F12_def, Fb1b2_def, add_eq_zero_iff_eq_neg]
  tauto

/-- **Corollary 4.1**: If $F_\omega$ is Euclidean self-dual at $z$, then
$\langle \mathbf{E}, \mathbf{B} \rangle = 2(2|F_{1\bar{1}}|^2 + |F_{12}|^2 +
|F_{\bar{1}\bar{2}}|^2) \ge 0$, with equality if and only if $F_\omega(z) = 0$. -/
theorem cor_4_1 {f₁ f₂ fb₁ fb₂ : C2 → ℂ} {z : C2}
    (hsd : IsEuclSelfDual2 (curvatureForm f₁ f₂ fb₁ fb₂ z)) :
    ebInner (electricField f₁ f₂ fb₁ fb₂ z) (magneticField f₁ f₂ fb₁ fb₂ z) =
      ((2 * (2 * Complex.normSq (F1b1 f₁ fb₁ z) + Complex.normSq (F12 f₁ f₂ z) +
        Complex.normSq (Fb1b2 fb₁ fb₂ z)) : ℝ) : ℂ) ∧
    (ebInner (electricField f₁ f₂ fb₁ fb₂ z) (magneticField f₁ f₂ fb₁ fb₂ z) = 0 ↔
      curvatureForm f₁ f₂ fb₁ fb₂ z = 0) := by
  obtain ⟨h11, h12, h21⟩ := (isEuclSelfDual2_curvatureForm_iff f₁ f₂ fb₁ fb₂ z).mp hsd
  have h11' : F2b2 f₂ fb₂ z = F1b1 f₁ fb₁ z := h11.symm
  have h12' : F1b2 f₁ fb₂ z = 0 := h12
  have h21' : F2b1 f₂ fb₁ z = 0 := h21
  have hinner : ebInner (electricField f₁ f₂ fb₁ fb₂ z) (magneticField f₁ f₂ fb₁ fb₂ z) =
      ((2 * (2 * Complex.normSq (F1b1 f₁ fb₁ z) + Complex.normSq (F12 f₁ f₂ z) +
        Complex.normSq (Fb1b2 fb₁ fb₂ z)) : ℝ) : ℂ) := by
    rw [ebInner_eq, h11', h12', h21']
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat,
      Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
    ring
  refine ⟨hinner, ?_⟩
  rw [hinner, Complex.ofReal_eq_zero]
  constructor
  · intro h0
    have hns : 2 * Complex.normSq (F1b1 f₁ fb₁ z) + Complex.normSq (F12 f₁ f₂ z) +
        Complex.normSq (Fb1b2 fb₁ fb₂ z) = 0 := by linarith
    have n1 : 0 ≤ Complex.normSq (F1b1 f₁ fb₁ z) := Complex.normSq_nonneg _
    have n2 : 0 ≤ Complex.normSq (F12 f₁ f₂ z) := Complex.normSq_nonneg _
    have n3 : 0 ≤ Complex.normSq (Fb1b2 fb₁ fb₂ z) := Complex.normSq_nonneg _
    have c1 : F1b1 f₁ fb₁ z = 0 := Complex.normSq_eq_zero.mp (by linarith)
    have c2 : F12 f₁ f₂ z = 0 := Complex.normSq_eq_zero.mp (by linarith)
    have c3 : Fb1b2 fb₁ fb₂ z = 0 := Complex.normSq_eq_zero.mp (by linarith)
    rw [curvatureForm_def]; dsimp only; rw [c1, c2, c3, h11', c1, h12', h21']
    module
  · intro hF
    rw [curvatureForm_def] at hF
    have h0 : (0 : FormC2 2) = (0 : ℂ) • dz1_dz2 + (0 : ℂ) • dzBar1_dzBar2 +
        (0 : ℂ) • dz1_dzBar1 + (0 : ℂ) • dz2_dzBar2 + (0 : ℂ) • dz1_dzBar2 +
        (0 : ℂ) • dz2_dzBar1 := by module
    rw [h0] at hF
    obtain ⟨c12, cb12, c1b1, _, _, _⟩ := basis_2form_inj hF
    simp [c12, cb12, c1b1]

end EuclideanSelfDuality

/-! ### 2. Holomorphic Potentials and 1-Dimensional Dynamics (Prop. 4.2, Cor. 4.3, Ex. 4.4) -/

section HolomorphicAndOneDim

private theorem contDiff_complexPotentialForm {f₁ f₂ fb₁ fb₂ : C2 → ℂ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hfb₁ : ContDiff ℝ 2 fb₁) (hfb₂ : ContDiff ℝ 2 fb₂) :
    ContDiff ℝ 2 (complexPotentialForm f₁ f₂ fb₁ fb₂) := by
  rw [complexPotentialForm_def]
  exact (((hf₁.smul contDiff_const).add (hf₂.smul contDiff_const)).add
    (hfb₁.smul contDiff_const)).add (hfb₂.smul contDiff_const)

/-- **Proposition 4.2 (`hol1`)**: If $f_1, f_2$ are holomorphic and $f_{\bar{1}}, f_{\bar{2}}$ are
conjugate holomorphic on $\mathbb{C}^2$, then $F_\omega$ is a Euclidean self-dual solution to
the source-free Maxwell equations and satisfies **Equation (4.11)**:
$F_\omega = (\partial_1 f_2 - \partial_2 f_1)\,dz_1\wedge dz_2 +
(\bar{\partial}_1 f_{\bar{2}} - \bar{\partial}_2 f_{\bar{1}})\,d\bar{z}_1\wedge d\bar{z}_2$. -/
theorem prop_4_2 {f₁ f₂ fb₁ fb₂ : C2 → ℂ}
    (hf₁ : IsHolomorphicC2 f₁) (hf₂ : IsHolomorphicC2 f₂)
    (hfb₁ : IsAntiHolomorphicC2 fb₁) (hfb₂ : IsAntiHolomorphicC2 fb₂) :
    (∀ z : C2, IsEuclSelfDual2 (curvatureForm f₁ f₂ fb₁ fb₂ z)) ∧
    IsEuclVacuumMaxwell (curvatureForm f₁ f₂ fb₁ fb₂) ∧
    (∀ z : C2, curvatureForm f₁ f₂ fb₁ fb₂ z =
      (del1 f₂ z - del2 f₁ z) • dz1_dz2 +
      (delBar1 fb₂ z - delBar2 fb₁ z) • dzBar1_dzBar2) := by
  have c1 : ContDiff ℝ 2 f₁ := (contDiff_of_isHolomorphicC2 hf₁).of_le le_top
  have c2 : ContDiff ℝ 2 f₂ := (contDiff_of_isHolomorphicC2 hf₂).of_le le_top
  have cb1 : ContDiff ℝ 2 fb₁ := (contDiff_of_isAntiHolomorphicC2 hfb₁).of_le le_top
  have cb2 : ContDiff ℝ 2 fb₂ := (contDiff_of_isAntiHolomorphicC2 hfb₂).of_le le_top
  have hsd : ∀ z : C2, IsEuclSelfDual2 (curvatureForm f₁ f₂ fb₁ fb₂ z) := fun z ↦ by
    rw [isEuclSelfDual2_curvatureForm_iff]
    simp [hf₁.2.1, hf₁.2.2, hf₂.2.1, hf₂.2.2, hfb₁.2.1, hfb₁.2.2, hfb₂.2.1, hfb₂.2.2]
  have hcurv : curvatureForm f₁ f₂ fb₁ fb₂ =
      extDeriv (complexPotentialForm f₁ f₂ fb₁ fb₂) :=
    funext fun z ↦ (extDeriv_complexPotentialForm (c1.differentiable two_ne_zero z)
      (c2.differentiable two_ne_zero z) (cb1.differentiable two_ne_zero z)
      (cb2.differentiable two_ne_zero z)).symm
  refine ⟨hsd, ?_, fun z ↦ ?_⟩
  · rw [hcurv]
    refine remark_3_1_eucl_selfDual (contDiff_complexPotentialForm c1 c2 cb1 cb2) fun z ↦ ?_
    rw [← hcurv]
    exact hsd z
  · simp [curvatureForm_def, F12_def, Fb1b2_def, F1b1_def, F2b2_def, F1b2_def, F2b1_def,
      hf₁.2.1, hf₁.2.2, hf₂.2.1, hf₂.2.2, hfb₁.2.1, hfb₁.2.2, hfb₂.2.1, hfb₂.2.2]

/-- **Corollary 4.3 (`hol2`)**: Under the hypotheses of Proposition 4.2, the electric and magnetic
fields coincide ($\mathbf{E} = \mathbf{B}$) and satisfy
$E_1 = B_1 = 0$,
$E_2 = B_2 = -((\partial_1 f_2 - \partial_2 f_1) + (\bar{\partial}_1 f_{\bar{2}} -
\bar{\partial}_2 f_{\bar{1}}))$,
$E_3 = B_3 = -i((\partial_1 f_2 - \partial_2 f_1) - (\bar{\partial}_1 f_{\bar{2}} -
\bar{\partial}_2 f_{\bar{1}}))$. -/
theorem cor_4_3 {f₁ f₂ fb₁ fb₂ : C2 → ℂ}
    (hf₁ : IsHolomorphicC2 f₁) (hf₂ : IsHolomorphicC2 f₂)
    (hfb₁ : IsAntiHolomorphicC2 fb₁) (hfb₂ : IsAntiHolomorphicC2 fb₂) (z : C2) :
    electricField f₁ f₂ fb₁ fb₂ z = magneticField f₁ f₂ fb₁ fb₂ z ∧
    electricField f₁ f₂ fb₁ fb₂ z 0 = 0 ∧
    electricField f₁ f₂ fb₁ fb₂ z 1 =
      -((del1 f₂ z - del2 f₁ z) + (delBar1 fb₂ z - delBar2 fb₁ z)) ∧
    electricField f₁ f₂ fb₁ fb₂ z 2 =
      -Complex.I * ((del1 f₂ z - del2 f₁ z) - (delBar1 fb₂ z - delBar2 fb₁ z)) := by
  have hb1 : delBar1 f₁ z = 0 := congr_fun hf₁.2.1 z
  have hb2 : delBar2 f₁ z = 0 := congr_fun hf₁.2.2 z
  have hb3 : delBar1 f₂ z = 0 := congr_fun hf₂.2.1 z
  have hb4 : delBar2 f₂ z = 0 := congr_fun hf₂.2.2 z
  have ha1 : del1 fb₁ z = 0 := congr_fun hfb₁.2.1 z
  have ha2 : del2 fb₁ z = 0 := congr_fun hfb₁.2.2 z
  have ha3 : del1 fb₂ z = 0 := congr_fun hfb₂.2.1 z
  have ha4 : del2 fb₂ z = 0 := congr_fun hfb₂.2.2 z
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
    · simp only [electricField_def, magneticField_def, vec3CField_def,
        F12_def, Fb1b2_def, F1b1_def, F2b2_def, F1b2_def, F2b1_def,
        hb1, hb2, hb3, hb4, ha1, ha2, ha3, ha4]
      ring
  · simp [electricField_def, F1b1_def, hb1, ha1]
  · simp only [electricField_def, F12_def, Fb1b2_def, F1b2_def, F2b1_def, vec3CField_apply_one,
      hb2, hb3, ha2, ha3]
    ring
  · simp only [electricField_def, F12_def, Fb1b2_def, F1b2_def, F2b1_def, vec3CField_apply_two,
      hb2, hb3, ha2, ha3]
    ring

private noncomputable def z1CLM : C2 →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := z1
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun r u ↦ by simp [z1_def, Complex.real_smul] } : C2 →ₗ[ℝ] ℂ)
    1
    (fun u ↦ by
      rw [one_mul]
      exact PiLp.norm_apply_le u 0)

private noncomputable def z2CLM : C2 →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := z2
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun r u ↦ by simp [z2_def, Complex.real_smul] } : C2 →ₗ[ℝ] ℂ)
    1
    (fun u ↦ by
      rw [one_mul]
      exact PiLp.norm_apply_le u 1)

private lemma z1CLM_apply (u : C2) : z1CLM u = z1 u := rfl
private lemma z2CLM_apply (u : C2) : z2CLM u = z2 u := rfl

private lemma contDiff_z1 : ContDiff ℝ ⊤ z1 := z1CLM.contDiff
private lemma contDiff_z2 : ContDiff ℝ ⊤ z2 := z2CLM.contDiff
private lemma diff_z1 : Differentiable ℝ z1 := z1CLM.differentiable
private lemma diff_z2 : Differentiable ℝ z2 := z2CLM.differentiable
private lemma diff_conj_z1 : Differentiable ℝ (fun z : C2 ↦ star (z1 z)) :=
  Complex.conjCLE.differentiable.comp diff_z1
private lemma diff_conj_z2 : Differentiable ℝ (fun z : C2 ↦ star (z2 z)) :=
  Complex.conjCLE.differentiable.comp diff_z2

private lemma del1_z1 (z : C2) : del1 z1 z = 1 := by
  have hf : fderiv ℝ (fun y ↦ z1 y) z = z1CLM := z1CLM.fderiv
  rw [del1_eq, dx0Op_apply, dx1Op_apply, hf]
  simp [z1CLM_apply, z1_def, ez1_def, c2Pt_def]

private lemma del2_z1 (z : C2) : del2 z1 z = 0 := by
  have hf : fderiv ℝ (fun y ↦ z1 y) z = z1CLM := z1CLM.fderiv
  rw [del2_eq, dx2Op_apply, dx3Op_apply, hf]
  simp [z1CLM_apply, z1_def, ez2_def, c2Pt_def]

private lemma delBar1_z1 (z : C2) : delBar1 z1 z = 0 := by
  have hf : fderiv ℝ (fun y ↦ z1 y) z = z1CLM := z1CLM.fderiv
  rw [delBar1_eq, dx0Op_apply, dx1Op_apply, hf]
  simp [z1CLM_apply, z1_def, ez1_def, c2Pt_def]

private lemma delBar2_z1 (z : C2) : delBar2 z1 z = 0 := by
  have hf : fderiv ℝ (fun y ↦ z1 y) z = z1CLM := z1CLM.fderiv
  rw [delBar2_eq, dx2Op_apply, dx3Op_apply, hf]
  simp [z1CLM_apply, z1_def, ez2_def, c2Pt_def]

private lemma del1_z2 (z : C2) : del1 z2 z = 0 := by
  have hf : fderiv ℝ (fun y ↦ z2 y) z = z2CLM := z2CLM.fderiv
  rw [del1_eq, dx0Op_apply, dx1Op_apply, hf]
  simp [z2CLM_apply, z2_def, ez1_def, c2Pt_def]

private lemma del2_z2 (z : C2) : del2 z2 z = 1 := by
  have hf : fderiv ℝ (fun y ↦ z2 y) z = z2CLM := z2CLM.fderiv
  rw [del2_eq, dx2Op_apply, dx3Op_apply, hf]
  simp [z2CLM_apply, z2_def, ez2_def, c2Pt_def]

private lemma delBar1_z2 (z : C2) : delBar1 z2 z = 0 := by
  have hf : fderiv ℝ (fun y ↦ z2 y) z = z2CLM := z2CLM.fderiv
  rw [delBar1_eq, dx0Op_apply, dx1Op_apply, hf]
  simp [z2CLM_apply, z2_def, ez1_def, c2Pt_def]

private lemma delBar2_z2 (z : C2) : delBar2 z2 z = 0 := by
  have hf : fderiv ℝ (fun y ↦ z2 y) z = z2CLM := z2CLM.fderiv
  rw [delBar2_eq, dx2Op_apply, dx3Op_apply, hf]
  simp [z2CLM_apply, z2_def, ez2_def, c2Pt_def]

private lemma del1_conj_z1 (z : C2) : del1 (fun y : C2 ↦ star (z1 y)) z = 0 := by
  rw [del1_conj (diff_z1 z), delBar1_z1, star_zero]

private lemma delBar1_conj_z1 (z : C2) : delBar1 (fun y : C2 ↦ star (z1 y)) z = 1 := by
  rw [delBar1_conj (diff_z1 z), del1_z1, star_one]

private lemma del2_conj_z1 (z : C2) : del2 (fun y : C2 ↦ star (z1 y)) z = 0 := by
  rw [del2_conj (diff_z1 z), delBar2_z1, star_zero]

private lemma delBar2_conj_z1 (z : C2) : delBar2 (fun y : C2 ↦ star (z1 y)) z = 0 := by
  rw [delBar2_conj (diff_z1 z), del2_z1, star_zero]

private lemma del1_conj_z2 (z : C2) : del1 (fun y : C2 ↦ star (z2 y)) z = 0 := by
  rw [del1_conj (diff_z2 z), delBar1_z2, star_zero]

private lemma delBar1_conj_z2 (z : C2) : delBar1 (fun y : C2 ↦ star (z2 y)) z = 0 := by
  rw [delBar1_conj (diff_z2 z), del1_z2, star_zero]

private lemma del2_conj_z2 (z : C2) : del2 (fun y : C2 ↦ star (z2 y)) z = 0 := by
  rw [del2_conj (diff_z2 z), delBar2_z2, star_zero]

private lemma delBar2_conj_z2 (z : C2) : delBar2 (fun y : C2 ↦ star (z2 y)) z = 1 := by
  rw [delBar2_conj (diff_z2 z), del2_z2, star_one]

/-- **Lines 586–587**: Explicit non-holomorphic Euclidean self-dual and anti-self-dual examples:
- $f_1 = z_1 + \bar{z}_1, f_2 = z_2 + \bar{z}_2, f_{\bar{1}} = \bar{z}_1 - z_1,
  f_{\bar{2}} = \bar{z}_2 - z_2$ is Euclidean self-dual;
- $f_1 = z_1 - \bar{z}_2, f_2 = z_2 - \bar{z}_1, f_{\bar{1}} = \bar{z}_1 - z_1,
  f_{\bar{2}} = z_2 - \bar{z}_2$ is Euclidean anti-self-dual. -/
theorem nonHolomorphic_eucl_selfDual_and_antiSelfDual (z : C2) :
    IsEuclSelfDual2 (curvatureForm
      (fun y ↦ z1 y + star (z1 y)) (fun y ↦ z2 y + star (z2 y))
      (fun y ↦ star (z1 y) - z1 y) (fun y ↦ star (z2 y) - z2 y) z) ∧
    IsEuclAntiSelfDual2 (curvatureForm
      (fun y ↦ z1 y - star (z2 y)) (fun y ↦ z2 y - star (z1 y))
      (fun y ↦ star (z1 y) - z1 y) (fun y ↦ z2 y - star (z2 y)) z) := by
  refine ⟨?_, ?_⟩
  · rw [isEuclSelfDual2_curvatureForm_iff,
      del1_sub (diff_conj_z1 z) (diff_z1 z), delBar1_add (diff_z1 z) (diff_conj_z1 z),
      del2_sub (diff_conj_z2 z) (diff_z2 z), delBar2_add (diff_z2 z) (diff_conj_z2 z),
      del1_sub (diff_conj_z2 z) (diff_z2 z), delBar2_add (diff_z1 z) (diff_conj_z1 z),
      del2_sub (diff_conj_z1 z) (diff_z1 z), delBar1_add (diff_z2 z) (diff_conj_z2 z),
      del1_z1, del1_conj_z1, delBar1_z1, delBar1_conj_z1,
      del2_z2, del2_conj_z2, delBar2_z2, delBar2_conj_z2,
      del1_z2, del1_conj_z2, delBar1_z2, delBar1_conj_z2,
      del2_z1, del2_conj_z1, delBar2_z1, delBar2_conj_z1]
    norm_num
  · rw [isEuclAntiSelfDual2_curvatureForm_iff,
      del1_sub (diff_conj_z1 z) (diff_z1 z), delBar1_sub (diff_z1 z) (diff_conj_z2 z),
      del2_sub (diff_z2 z) (diff_conj_z2 z), delBar2_sub (diff_z2 z) (diff_conj_z1 z),
      del1_sub (diff_z2 z) (diff_conj_z1 z), del2_sub (diff_z1 z) (diff_conj_z2 z),
      delBar1_sub (diff_z2 z) (diff_conj_z2 z), delBar2_sub (diff_conj_z1 z) (diff_z1 z),
      del1_z1, del1_conj_z1, delBar1_z1, delBar1_conj_z2,
      del2_z2, del2_conj_z2, delBar2_z2, delBar2_conj_z1,
      del1_z2, delBar1_z2,
      del2_z1, delBar2_z1]
    norm_num

/-- **Example 4.4** $1$-form $\tau(z) = f_1(z)(dz_1 + d\bar{z}_1) + f_2(z)(dz_2 + d\bar{z}_2)$. -/
noncomputable def tauForm (f₁ f₂ : C2 → ℂ) : FormFieldC2 1 := fun z ↦
  f₁ z • (dz1Form + dzBar1Form) + f₂ z • (dz2Form + dzBar2Form)

private theorem tauForm_eq_complexPotentialForm (f₁ f₂ : C2 → ℂ) :
    tauForm f₁ f₂ = complexPotentialForm f₁ f₂ f₁ f₂ := by
  ext z v; simp [tauForm, complexPotentialForm_def]; ring

/-- **Example 4.4 (lines 588–618)**: For holomorphic $f_1, f_2$ on $\mathbb{C}^2$ and
$\tau(z) = f_1(z)(dz_1 + d\bar{z}_1) + f_2(z)(dz_2 + d\bar{z}_2)$:
1. **Equation (4.12)**: $d\tau = \partial_1 f_1\,dz_1\wedge d\bar{z}_1 +
   (\partial_1 f_2 - \partial_2 f_1)\,dz_1\wedge dz_2 + \partial_1 f_2\,dz_1\wedge d\bar{z}_2 +
   \partial_2 f_1\,dz_2\wedge d\bar{z}_1 + \partial_2 f_2\,dz_2\wedge d\bar{z}_2$.
2. **Equation (4.13)** and affine classification: $F = d\tau$ is Euclidean self-dual
   everywhere iff $\partial_1 f_1 = \partial_2 f_2$ and $\partial_1 f_2 = \partial_2 f_1 = 0$,
   iff there exist constants $m, c_1, c_2 \in \mathbb{C}$ such that
   $f_1(z) = m z_1 + c_1$ and $f_2(z) = m z_2 + c_2$.
3. **Equation (4.14)** & 1D fields: for $f_1(z) = m z_1 + c_1$ and $f_2(z) = m z_2 + c_2$,
   $d\tau = m(dz_1\wedge d\bar{z}_1 + dz_2\wedge d\bar{z}_2) =
   -2im(dx_0\wedge dx_1 + dx_2\wedge dx_3)$ and $E_1 = B_1 = 2im$,
   $E_2 = B_2 = E_3 = B_3 = 0$. -/
theorem example_4_4 {f₁ f₂ : C2 → ℂ} (hf₁ : IsHolomorphicC2 f₁) (hf₂ : IsHolomorphicC2 f₂) :
    (∀ z : C2, extDeriv (tauForm f₁ f₂) z =
      del1 f₁ z • dz1_dzBar1 + (del1 f₂ z - del2 f₁ z) • dz1_dz2 +
      del1 f₂ z • dz1_dzBar2 + del2 f₁ z • dz2_dzBar1 + del2 f₂ z • dz2_dzBar2) ∧
    ((∀ z : C2, IsEuclSelfDual2 (extDeriv (tauForm f₁ f₂) z)) ↔
      ∃ m c₁ c₂ : ℂ, ∀ z : C2, f₁ z = m * z1 z + c₁ ∧ f₂ z = m * z2 z + c₂) ∧
    (∀ (m c₁ c₂ : ℂ) (z : C2),
      extDeriv (tauForm (fun y ↦ m * z1 y + c₁) (fun y ↦ m * z2 y + c₂)) z =
        m • (dz1_dzBar1 + dz2_dzBar2) ∧
      electricField (fun y ↦ m * z1 y + c₁) (fun y ↦ m * z2 y + c₂)
        (fun y ↦ m * z1 y + c₁) (fun y ↦ m * z2 y + c₂) z =
        vec3CField (fun _ ↦ 2 * Complex.I * m) 0 0 z ∧
      magneticField (fun y ↦ m * z1 y + c₁) (fun y ↦ m * z2 y + c₂)
        (fun y ↦ m * z1 y + c₁) (fun y ↦ m * z2 y + c₂) z =
        vec3CField (fun _ ↦ 2 * Complex.I * m) 0 0 z) := by
  have heq_curv : ∀ z, extDeriv (tauForm f₁ f₂) z = curvatureForm f₁ f₂ f₁ f₂ z := fun z ↦ by
    rw [tauForm_eq_complexPotentialForm,
      extDeriv_complexPotentialForm (hf₁.1 z) (hf₂.1 z) (hf₁.1 z) (hf₂.1 z)]
  have h328 : ∀ z : C2, extDeriv (tauForm f₁ f₂) z =
      del1 f₁ z • dz1_dzBar1 + (del1 f₂ z - del2 f₁ z) • dz1_dz2 +
      del1 f₂ z • dz1_dzBar2 + del2 f₁ z • dz2_dzBar1 + del2 f₂ z • dz2_dzBar2 := fun z ↦ by
    rw [heq_curv z, curvatureForm_def]
    dsimp only
    rw [F12_def, Fb1b2_def, F1b1_def, F2b2_def, F1b2_def, F2b1_def]
    simp only [congr_fun hf₁.2.1 z, congr_fun hf₁.2.2 z, congr_fun hf₂.2.1 z, congr_fun hf₂.2.2 z,
      Pi.zero_apply, sub_zero, zero_smul]
    module
  have haff : ∀ (m c₁ c₂ : ℂ) (z : C2),
      extDeriv (tauForm (fun y ↦ m * z1 y + c₁) (fun y ↦ m * z2 y + c₂)) z =
        m • (dz1_dzBar1 + dz2_dzBar2) ∧
      electricField (fun y ↦ m * z1 y + c₁) (fun y ↦ m * z2 y + c₂)
        (fun y ↦ m * z1 y + c₁) (fun y ↦ m * z2 y + c₂) z =
        vec3CField (fun _ ↦ 2 * Complex.I * m) 0 0 z ∧
      magneticField (fun y ↦ m * z1 y + c₁) (fun y ↦ m * z2 y + c₂)
        (fun y ↦ m * z1 y + c₁) (fun y ↦ m * z2 y + c₂) z =
        vec3CField (fun _ ↦ 2 * Complex.I * m) 0 0 z := by
    intro m c₁ c₂ z
    have d1 : DifferentiableAt ℝ (fun y ↦ m * z1 y + c₁) z :=
      ((diff_z1 z).const_mul m).add (differentiableAt_const c₁)
    have d2 : DifferentiableAt ℝ (fun y ↦ m * z2 y + c₂) z :=
      ((diff_z2 z).const_mul m).add (differentiableAt_const c₂)
    have h11 : del1 (fun y ↦ m * z1 y + c₁) z = m := by
      rw [del1_add ((diff_z1 z).const_mul m) (differentiableAt_const c₁),
        del1_const_smul m (diff_z1 z), del1_z1, del1_const]; ring
    have h12 : del2 (fun y ↦ m * z1 y + c₁) z = 0 := by
      rw [del2_add ((diff_z1 z).const_mul m) (differentiableAt_const c₁),
        del2_const_smul m (diff_z1 z), del2_z1, del2_const]; ring
    have hb11 : delBar1 (fun y ↦ m * z1 y + c₁) z = 0 := by
      rw [delBar1_add ((diff_z1 z).const_mul m) (differentiableAt_const c₁),
        delBar1_const_smul m (diff_z1 z), delBar1_z1, delBar1_const]; ring
    have hb12 : delBar2 (fun y ↦ m * z1 y + c₁) z = 0 := by
      rw [delBar2_add ((diff_z1 z).const_mul m) (differentiableAt_const c₁),
        delBar2_const_smul m (diff_z1 z), delBar2_z1, delBar2_const]; ring
    have h21 : del1 (fun y ↦ m * z2 y + c₂) z = 0 := by
      rw [del1_add ((diff_z2 z).const_mul m) (differentiableAt_const c₂),
        del1_const_smul m (diff_z2 z), del1_z2, del1_const]; ring
    have h22 : del2 (fun y ↦ m * z2 y + c₂) z = m := by
      rw [del2_add ((diff_z2 z).const_mul m) (differentiableAt_const c₂),
        del2_const_smul m (diff_z2 z), del2_z2, del2_const]; ring
    have hb21 : delBar1 (fun y ↦ m * z2 y + c₂) z = 0 := by
      rw [delBar1_add ((diff_z2 z).const_mul m) (differentiableAt_const c₂),
        delBar1_const_smul m (diff_z2 z), delBar1_z2, delBar1_const]; ring
    have hb22 : delBar2 (fun y ↦ m * z2 y + c₂) z = 0 := by
      rw [delBar2_add ((diff_z2 z).const_mul m) (differentiableAt_const c₂),
        delBar2_const_smul m (diff_z2 z), delBar2_z2, delBar2_const]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [tauForm_eq_complexPotentialForm, extDeriv_complexPotentialForm d1 d2 d1 d2,
        curvatureForm_def]
      dsimp only
      rw [F12_def, Fb1b2_def, F1b1_def, F2b2_def, F1b2_def, F2b1_def,
        h11, h12, hb11, hb12, h21, h22, hb21, hb22]
      module
    · ext i; fin_cases i <;>
      · simp [electricField_def, F12_def, Fb1b2_def, F1b1_def, F1b2_def, F2b1_def,
          h11, h12, hb11, hb12, h21, hb21]
    · ext i; fin_cases i <;>
      · simp [magneticField_def, F12_def, Fb1b2_def, F2b2_def, F1b2_def, F2b1_def,
          h12, hb12, h21, h22, hb21, hb22]
  refine ⟨h328, ?_, haff⟩
  constructor
  · intro hsd
    have h329 : ∀ z : C2, del1 f₁ z = del2 f₂ z ∧ del1 f₂ z = 0 ∧ del2 f₁ z = 0 := by
      intro z
      have h := (isEuclSelfDual2_curvatureForm_iff f₁ f₂ f₁ f₂ z).mp (heq_curv z ▸ hsd z)
      rw [congr_fun hf₁.2.1 z, congr_fun hf₁.2.2 z, congr_fun hf₂.2.1 z,
        congr_fun hf₂.2.2 z] at h
      simpa using h
    have c1 : ContDiff ℝ 2 f₁ := (contDiff_of_isHolomorphicC2 hf₁).of_le (by norm_num)
    have c2 : ContDiff ℝ 2 f₂ := (contDiff_of_isHolomorphicC2 hf₂).of_le (by norm_num)
    have hdel1_f1_const : ∀ z : C2, del1 f₁ z = del1 f₁ 0 := by
      refine isConst_of_wirtinger_eq_zero
        (fun z ↦ differentiableAt_del1 (c1.contDiffAt (x := z)))
        (fun z ↦ ?_) (fun z ↦ ?_) (fun z ↦ ?_) (fun z ↦ ?_)
      · have h12 : del1 f₁ = del2 f₂ := funext fun y ↦ (h329 y).1
        have h0 : del1 f₂ = fun _ ↦ (0 : ℂ) := funext fun y ↦ (h329 y).2.1
        rw [h12, del1_del2_comm (c2.contDiffAt (x := z)), h0, del2_const]
      · have hb : delBar1 f₁ = fun _ ↦ (0 : ℂ) := funext fun y ↦ congr_fun hf₁.2.1 y
        rw [← del1_delBar1_comm (c1.contDiffAt (x := z)), hb, del1_const]
      · have h0 : del2 f₁ = fun _ ↦ (0 : ℂ) := funext fun y ↦ (h329 y).2.2
        rw [← del1_del2_comm (c1.contDiffAt (x := z)), h0, del1_const]
      · have hb : delBar2 f₁ = fun _ ↦ (0 : ℂ) := funext fun y ↦ congr_fun hf₁.2.2 y
        rw [← del1_delBar2_comm (c1.contDiffAt (x := z)), hb, del1_const]
    refine ⟨del1 f₁ 0, f₁ 0, f₂ 0, fun z ↦ ⟨?_, ?_⟩⟩
    · set g₁ : C2 → ℂ := fun y ↦ f₁ y - (del1 f₁ 0 * z1 y + f₁ 0)
      have hg1 : g₁ z = g₁ 0 := by
        refine isConst_of_wirtinger_eq_zero
          (fun y ↦ (hf₁.1 y).sub (((diff_z1 y).const_mul _).add (differentiableAt_const _)))
          (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_) z
        · change del1 (fun y ↦ f₁ y - (del1 f₁ 0 * z1 y + f₁ 0)) y = 0
          have hd1 : DifferentiableAt ℝ (fun y ↦ del1 f₁ 0 * z1 y + f₁ 0) y :=
            ((diff_z1 y).const_mul _).add (differentiableAt_const _)
          rw [del1_sub (hf₁.1 y) hd1,
            del1_add ((diff_z1 y).const_mul _) (differentiableAt_const _),
            del1_const_smul _ (diff_z1 y), del1_z1, del1_const, hdel1_f1_const y]
          ring
        · change delBar1 (fun y ↦ f₁ y - (del1 f₁ 0 * z1 y + f₁ 0)) y = 0
          have hd1 : DifferentiableAt ℝ (fun y ↦ del1 f₁ 0 * z1 y + f₁ 0) y :=
            ((diff_z1 y).const_mul _).add (differentiableAt_const _)
          rw [delBar1_sub (hf₁.1 y) hd1,
            delBar1_add ((diff_z1 y).const_mul _) (differentiableAt_const _),
            delBar1_const_smul _ (diff_z1 y), delBar1_z1, delBar1_const, congr_fun hf₁.2.1 y,
            Pi.zero_apply]
          ring
        · change del2 (fun y ↦ f₁ y - (del1 f₁ 0 * z1 y + f₁ 0)) y = 0
          have hd1 : DifferentiableAt ℝ (fun y ↦ del1 f₁ 0 * z1 y + f₁ 0) y :=
            ((diff_z1 y).const_mul _).add (differentiableAt_const _)
          rw [del2_sub (hf₁.1 y) hd1,
            del2_add ((diff_z1 y).const_mul _) (differentiableAt_const _),
            del2_const_smul _ (diff_z1 y), del2_z1, del2_const, (h329 y).2.2]
          ring
        · change delBar2 (fun y ↦ f₁ y - (del1 f₁ 0 * z1 y + f₁ 0)) y = 0
          have hd1 : DifferentiableAt ℝ (fun y ↦ del1 f₁ 0 * z1 y + f₁ 0) y :=
            ((diff_z1 y).const_mul _).add (differentiableAt_const _)
          rw [delBar2_sub (hf₁.1 y) hd1,
            delBar2_add ((diff_z1 y).const_mul _) (differentiableAt_const _),
            delBar2_const_smul _ (diff_z1 y), delBar2_z1, delBar2_const, congr_fun hf₁.2.2 y,
            Pi.zero_apply]
          ring
      simp only [g₁, z1_def, WithLp.ofLp_zero, Pi.zero_apply, mul_zero, zero_add, sub_self] at hg1
      exact sub_eq_zero.mp hg1
    · set g₂ : C2 → ℂ := fun y ↦ f₂ y - (del1 f₁ 0 * z2 y + f₂ 0)
      have hg2 : g₂ z = g₂ 0 := by
        refine isConst_of_wirtinger_eq_zero
          (fun y ↦ (hf₂.1 y).sub (((diff_z2 y).const_mul _).add (differentiableAt_const _)))
          (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_) z
        · change del1 (fun y ↦ f₂ y - (del1 f₁ 0 * z2 y + f₂ 0)) y = 0
          have hd2 : DifferentiableAt ℝ (fun y ↦ del1 f₁ 0 * z2 y + f₂ 0) y :=
            ((diff_z2 y).const_mul _).add (differentiableAt_const _)
          rw [del1_sub (hf₂.1 y) hd2,
            del1_add ((diff_z2 y).const_mul _) (differentiableAt_const _),
            del1_const_smul _ (diff_z2 y), del1_z2, del1_const, (h329 y).2.1]
          ring
        · change delBar1 (fun y ↦ f₂ y - (del1 f₁ 0 * z2 y + f₂ 0)) y = 0
          have hd2 : DifferentiableAt ℝ (fun y ↦ del1 f₁ 0 * z2 y + f₂ 0) y :=
            ((diff_z2 y).const_mul _).add (differentiableAt_const _)
          rw [delBar1_sub (hf₂.1 y) hd2,
            delBar1_add ((diff_z2 y).const_mul _) (differentiableAt_const _),
            delBar1_const_smul _ (diff_z2 y), delBar1_z2, delBar1_const, congr_fun hf₂.2.1 y,
            Pi.zero_apply]
          ring
        · change del2 (fun y ↦ f₂ y - (del1 f₁ 0 * z2 y + f₂ 0)) y = 0
          have hd2 : DifferentiableAt ℝ (fun y ↦ del1 f₁ 0 * z2 y + f₂ 0) y :=
            ((diff_z2 y).const_mul _).add (differentiableAt_const _)
          rw [del2_sub (hf₂.1 y) hd2,
            del2_add ((diff_z2 y).const_mul _) (differentiableAt_const _),
            del2_const_smul _ (diff_z2 y), del2_z2, del2_const, ← (h329 y).1, hdel1_f1_const y]
          ring
        · change delBar2 (fun y ↦ f₂ y - (del1 f₁ 0 * z2 y + f₂ 0)) y = 0
          have hd2 : DifferentiableAt ℝ (fun y ↦ del1 f₁ 0 * z2 y + f₂ 0) y :=
            ((diff_z2 y).const_mul _).add (differentiableAt_const _)
          rw [delBar2_sub (hf₂.1 y) hd2,
            delBar2_add ((diff_z2 y).const_mul _) (differentiableAt_const _),
            delBar2_const_smul _ (diff_z2 y), delBar2_z2, delBar2_const, congr_fun hf₂.2.2 y,
            Pi.zero_apply]
          ring
      simp only [g₂, z2_def, WithLp.ofLp_zero, Pi.zero_apply, mul_zero, zero_add, sub_self] at hg2
      exact sub_eq_zero.mp hg2
  · rintro ⟨m, c₁, c₂, hlin⟩ z
    have hf1_eq : f₁ = fun y ↦ m * z1 y + c₁ := funext fun y ↦ (hlin y).1
    have hf2_eq : f₂ = fun y ↦ m * z2 y + c₂ := funext fun y ↦ (hlin y).2
    rw [hf1_eq, hf2_eq, (haff m c₁ c₂ z).1, isEuclSelfDual2_iff]
    have hlin_star : hodgeEucl2 (m • (dz1_dzBar1 + dz2_dzBar2)) =
        m • (dz1_dzBar1 + dz2_dzBar2) := by
      have h1 : m • (dz1_dzBar1 + dz2_dzBar2) =
          (0 : ℂ) • dz1_dz2 + (0 : ℂ) • dzBar1_dzBar2 + m • dz1_dzBar1 +
          m • dz2_dzBar2 + (0 : ℂ) • dz1_dzBar2 + (0 : ℂ) • dz2_dzBar1 := by module
      rw [h1, hodgeEucl2_basis]
      module
    exact hlin_star

/-- **Example 4.4 (sign counterexample, line 611)**: For $m \neq 0$, $f_1(z) = m z_1 + c_1$, and
$f_2(z) = m z_2 + c_2$, matching $F = d\tau = -2im(dx_0\wedge dx_1 + dx_2\wedge dx_3)$ with
eq. (3.10) yields $E_1 = B_1 = +2im \neq -2im$. -/
theorem example_4_4_printed_sign_counterexample {m c₁ c₂ : ℂ} (hm : m ≠ 0) (z : C2) :
    electricField (fun y ↦ m * z1 y + c₁) (fun y ↦ m * z2 y + c₂)
      (fun y ↦ m * z1 y + c₁) (fun y ↦ m * z2 y + c₂) z ≠
      vec3CField (fun _ ↦ -2 * Complex.I * m) 0 0 z ∧
    magneticField (fun y ↦ m * z1 y + c₁) (fun y ↦ m * z2 y + c₂)
      (fun y ↦ m * z1 y + c₁) (fun y ↦ m * z2 y + c₂) z ≠
      vec3CField (fun _ ↦ -2 * Complex.I * m) 0 0 z := by
  have hz1_hol : IsHolomorphicC2 z1 := ⟨diff_z1, funext delBar1_z1, funext delBar2_z1⟩
  have hz2_hol : IsHolomorphicC2 z2 := ⟨diff_z2, funext delBar1_z2, funext delBar2_z2⟩
  obtain ⟨_, _, haff⟩ := example_4_4 hz1_hol hz2_hol
  obtain ⟨_, hE, hB⟩ := haff m c₁ c₂ z
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congr_fun (hE.symm.trans h) 0
    simp only [vec3CField_apply_zero] at h0
    have h4 : (4 * Complex.I) * m = 0 := by linear_combination h0
    rcases mul_eq_zero.mp h4 with h4i | hm0
    · norm_num [Complex.I_ne_zero] at h4i
    · exact hm hm0
  · have h0 := congr_fun (hB.symm.trans h) 0
    simp only [vec3CField_apply_zero] at h0
    have h4 : (4 * Complex.I) * m = 0 := by linear_combination h0
    rcases mul_eq_zero.mp h4 with h4i | hm0
    · norm_num [Complex.I_ne_zero] at h4i
    · exact hm hm0

end HolomorphicAndOneDim

/-! ### 3. General Current Form and Theorem 4.5 / Theorem 1.1 (Eqs. (4.15)–(4.17), `thm:main1`) -/

section EuclideanMainTheorem

/-- Exterior derivative of a scalar-valued function times a constant $2$-form $\alpha$:
$d(g\,\alpha)(z) = (\partial g(z) + \bar{\partial} g(z)) \wedge \alpha$. -/
theorem extDeriv_basis2Form_smul {g : C2 → ℂ} {z : C2} (hg : DifferentiableAt ℝ g z)
    (α : FormC2 2) :
    extDeriv (fun y ↦ g y • α) z = wedge1 (delOp0 g z + delBarOp0 g z) α := by
  rw [extDeriv_complex_smul_const hg α, delOp0_apply, delBarOp0_apply,
    wedge1_add_left, wedge1_add_left, wedge1_add_left]
  simp only [wedge1_smul_left]
  module

private theorem extDeriv_formField_add {n : ℕ} {ω₁ ω₂ : FormFieldC2 n} {z : C2}
    (h₁ : DifferentiableAt ℝ ω₁ z) (h₂ : DifferentiableAt ℝ ω₂ z) :
    extDeriv (ω₁ + ω₂) z = extDeriv ω₁ z + extDeriv ω₂ z :=
  extDeriv_add h₁ h₂

private theorem extDeriv_formField_sub {n : ℕ} {ω₁ ω₂ : FormFieldC2 n} {z : C2}
    (h₁ : DifferentiableAt ℝ ω₁ z) (h₂ : DifferentiableAt ℝ ω₂ z) :
    extDeriv (ω₁ - ω₂) z = extDeriv ω₁ z - extDeriv ω₂ z := by
  have hsub : ω₁ - ω₂ = ω₁ + (-1 : ℂ) • ω₂ := by ext y v; simp; abel
  rw [hsub, extDeriv_add h₁ (h₂.const_smul (-1 : ℂ))]
  change extDeriv ω₁ z + extDeriv (fun y ↦ (-1 : ℂ) • ω₂ y) z = extDeriv ω₁ z - extDeriv ω₂ z
  rw [extDeriv_complex_smul (-1 : ℂ) h₂]
  ext v; simp; abel

private theorem diffAt_F12 {f₁ f₂ : C2 → ℂ} {z : C2}
    (hf₁ : ContDiffAt ℝ 2 f₁ z) (hf₂ : ContDiffAt ℝ 2 f₂ z) :
    DifferentiableAt ℝ (F12 f₁ f₂) z :=
  (differentiableAt_del1 hf₂).sub (differentiableAt_del2 hf₁)

private theorem diffAt_Fb1b2 {fb₁ fb₂ : C2 → ℂ} {z : C2}
    (hfb₁ : ContDiffAt ℝ 2 fb₁ z) (hfb₂ : ContDiffAt ℝ 2 fb₂ z) :
    DifferentiableAt ℝ (Fb1b2 fb₁ fb₂) z :=
  (differentiableAt_delBar1 hfb₂).sub (differentiableAt_delBar2 hfb₁)

private theorem diffAt_F1b1 {f₁ fb₁ : C2 → ℂ} {z : C2}
    (hf₁ : ContDiffAt ℝ 2 f₁ z) (hfb₁ : ContDiffAt ℝ 2 fb₁ z) :
    DifferentiableAt ℝ (F1b1 f₁ fb₁) z :=
  (differentiableAt_del1 hfb₁).sub (differentiableAt_delBar1 hf₁)

private theorem diffAt_F2b2 {f₂ fb₂ : C2 → ℂ} {z : C2}
    (hf₂ : ContDiffAt ℝ 2 f₂ z) (hfb₂ : ContDiffAt ℝ 2 fb₂ z) :
    DifferentiableAt ℝ (F2b2 f₂ fb₂) z :=
  (differentiableAt_del2 hfb₂).sub (differentiableAt_delBar2 hf₂)

private theorem diffAt_F1b2 {f₁ fb₂ : C2 → ℂ} {z : C2}
    (hf₁ : ContDiffAt ℝ 2 f₁ z) (hfb₂ : ContDiffAt ℝ 2 fb₂ z) :
    DifferentiableAt ℝ (F1b2 f₁ fb₂) z :=
  (differentiableAt_del1 hfb₂).sub (differentiableAt_delBar2 hf₁)

private theorem diffAt_F2b1 {f₂ fb₁ : C2 → ℂ} {z : C2}
    (hf₂ : ContDiffAt ℝ 2 f₂ z) (hfb₁ : ContDiffAt ℝ 2 fb₁ z) :
    DifferentiableAt ℝ (F2b1 f₂ fb₁) z :=
  (differentiableAt_del2 hfb₁).sub (differentiableAt_delBar1 hf₂)

private structure Wedge1Basis12 : Prop where
  w1 : wedge1 dz1Form dz1_dz2 = 0
  w2 : wedge1 dz2Form dz1_dz2 = 0
  w3 : wedge1 dzBar1Form dz1_dz2 = dz1_dz2_dzBar1
  w4 : wedge1 dzBar2Form dz1_dz2 = dz1_dz2_dzBar2
  w5 : wedge1 dz1Form dzBar1_dzBar2 = dz1_dzBar1_dzBar2
  w6 : wedge1 dz2Form dzBar1_dzBar2 = dz2_dzBar1_dzBar2
  w7 : wedge1 dzBar1Form dzBar1_dzBar2 = 0
  w8 : wedge1 dzBar2Form dzBar1_dzBar2 = 0
  w9 : wedge1 dz1Form dz1_dzBar2 = 0
  w10 : wedge1 dz2Form dz1_dzBar2 = -dz1_dz2_dzBar2
  w11 : wedge1 dzBar1Form dz1_dzBar2 = -dz1_dzBar1_dzBar2
  w12 : wedge1 dzBar2Form dz1_dzBar2 = 0
  w13 : wedge1 dz1Form dz2_dzBar1 = dz1_dz2_dzBar1
  w14 : wedge1 dz2Form dz2_dzBar1 = 0
  w15 : wedge1 dzBar1Form dz2_dzBar1 = 0
  w16 : wedge1 dzBar2Form dz2_dzBar1 = dz2_dzBar1_dzBar2
  w17 : wedge1 dz1Form dz1_dzBar1 = 0
  w18 : wedge1 dz2Form dz1_dzBar1 = -dz1_dz2_dzBar1
  w19 : wedge1 dzBar1Form dz1_dzBar1 = 0
  w20 : wedge1 dzBar2Form dz1_dzBar1 = dz1_dzBar1_dzBar2
  w21 : wedge1 dz1Form dz2_dzBar2 = dz1_dz2_dzBar2
  w22 : wedge1 dz2Form dz2_dzBar2 = 0
  w23 : wedge1 dzBar1Form dz2_dzBar2 = -dz2_dzBar1_dzBar2
  w24 : wedge1 dzBar2Form dz2_dzBar2 = 0

private theorem wedge1_basis1_basis2 : Wedge1Basis12 := by
  constructor <;> simp

/-- **Equation (4.15)**: Exterior derivative of $\star_{\mathrm{Eucl}} F_\omega$ for $C^2$
potentials:
$d\star_{\mathrm{Eucl}} F_\omega =
(-\partial_2\bar{\partial}_1 f_1 + (2\partial_1\bar{\partial}_1 + \partial_2\bar{\partial}_2) f_2 -
\partial_1\partial_2 f_{\bar{1}} - \partial_2^2 f_{\bar{2}})\,dz_1\wedge dz_2\wedge d\bar{z}_1 +
(-(\partial_1\bar{\partial}_1 + 2\partial_2\bar{\partial}_2) f_1 + \partial_1\bar{\partial}_2 f_2 +
\partial_1^2 f_{\bar{1}} + \partial_1\partial_2 f_{\bar{2}})\,dz_1\wedge dz_2\wedge d\bar{z}_2 +
(-\bar{\partial}_1\bar{\partial}_2 f_1 - \bar{\partial}_2^2 f_2 -
\bar{\partial}_2\partial_1 f_{\bar{1}} + (2\bar{\partial}_1\partial_1 +
\bar{\partial}_2\partial_2) f_{\bar{2}})\,dz_1\wedge d\bar{z}_1\wedge d\bar{z}_2 +
(\bar{\partial}_1^2 f_1 + \bar{\partial}_1\bar{\partial}_2 f_2 -
(\bar{\partial}_1\partial_1 + 2\bar{\partial}_2\partial_2) f_{\bar{1}} +
\bar{\partial}_1\partial_2 f_{\bar{2}})\,dz_2\wedge d\bar{z}_1\wedge d\bar{z}_2$. -/
theorem extDeriv_hodgeEucl2_curvatureForm {f₁ f₂ fb₁ fb₂ : C2 → ℂ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hfb₁ : ContDiff ℝ 2 fb₁) (hfb₂ : ContDiff ℝ 2 fb₂) (z : C2) :
    extDeriv (fun y ↦ hodgeEucl2 (curvatureForm f₁ f₂ fb₁ fb₂ y)) z =
      (-del2 (delBar1 f₁) z + (2 * del1 (delBar1 f₂) z + del2 (delBar2 f₂) z) -
        del1 (del2 fb₁) z - del2 (del2 fb₂) z) • dz1_dz2_dzBar1 +
      (-(del1 (delBar1 f₁) z + 2 * del2 (delBar2 f₁) z) + del1 (delBar2 f₂) z +
        del1 (del1 fb₁) z + del1 (del2 fb₂) z) • dz1_dz2_dzBar2 +
      (-delBar1 (delBar2 f₁) z - delBar2 (delBar2 f₂) z - delBar2 (del1 fb₁) z +
        (2 * delBar1 (del1 fb₂) z + delBar2 (del2 fb₂) z)) • dz1_dzBar1_dzBar2 +
      (delBar1 (delBar1 f₁) z + delBar1 (delBar2 f₂) z -
        (delBar1 (del1 fb₁) z + 2 * delBar2 (del2 fb₁) z) +
        delBar1 (del2 fb₂) z) • dz2_dzBar1_dzBar2 := by
  have c1 := hf₁.contDiffAt (x := z)
  have c2 := hf₂.contDiffAt (x := z)
  have cb1 := hfb₁.contDiffAt (x := z)
  have cb2 := hfb₂.contDiffAt (x := z)
  have d12 := diffAt_F12 c1 c2
  have db12 := diffAt_Fb1b2 cb1 cb2
  have d1b2 := diffAt_F1b2 c1 cb2
  have d2b1 := diffAt_F2b1 c2 cb1
  have d2b2 := diffAt_F2b2 c2 cb2
  have d1b1 := diffAt_F1b1 c1 cb1
  set t1 : FormFieldC2 2 := fun y ↦ F12 f₁ f₂ y • dz1_dz2
  set t2 : FormFieldC2 2 := fun y ↦ Fb1b2 fb₁ fb₂ y • dzBar1_dzBar2
  set t3 : FormFieldC2 2 := fun y ↦ F1b2 f₁ fb₂ y • dz1_dzBar2
  set t4 : FormFieldC2 2 := fun y ↦ F2b1 f₂ fb₁ y • dz2_dzBar1
  set t5 : FormFieldC2 2 := fun y ↦ F2b2 f₂ fb₂ y • dz1_dzBar1
  set t6 : FormFieldC2 2 := fun y ↦ F1b1 f₁ fb₁ y • dz2_dzBar2
  have ht1 : DifferentiableAt ℝ t1 z := d12.smul_const dz1_dz2
  have ht2 : DifferentiableAt ℝ t2 z := db12.smul_const dzBar1_dzBar2
  have ht3 : DifferentiableAt ℝ t3 z := d1b2.smul_const dz1_dzBar2
  have ht4 : DifferentiableAt ℝ t4 z := d2b1.smul_const dz2_dzBar1
  have ht5 : DifferentiableAt ℝ t5 z := d2b2.smul_const dz1_dzBar1
  have ht6 : DifferentiableAt ℝ t6 z := d1b1.smul_const dz2_dzBar2
  have hfun : (fun y ↦ hodgeEucl2 (curvatureForm f₁ f₂ fb₁ fb₂ y)) =
      t1 + t2 - t3 - t4 + t5 + t6 :=
    funext (hodgeEucl2_curvatureForm f₁ f₂ fb₁ fb₂)
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12,
    w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24⟩ := wedge1_basis1_basis2
  rw [hfun,
    extDeriv_formField_add ((((ht1.add ht2).sub ht3).sub ht4).add ht5) ht6,
    extDeriv_formField_add (((ht1.add ht2).sub ht3).sub ht4) ht5,
    extDeriv_formField_sub ((ht1.add ht2).sub ht3) ht4,
    extDeriv_formField_sub (ht1.add ht2) ht3,
    extDeriv_formField_add ht1 ht2]
  dsimp only [t1, t2, t3, t4, t5, t6]
  rw [extDeriv_basis2Form_smul d12, extDeriv_basis2Form_smul db12,
    extDeriv_basis2Form_smul d1b2, extDeriv_basis2Form_smul d2b1,
    extDeriv_basis2Form_smul d2b2, extDeriv_basis2Form_smul d1b1]
  simp only [delOp0_apply, delBarOp0_apply, wedge1_add_left, wedge1_smul_left,
    w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12,
    w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24,
    smul_zero, smul_neg, add_zero, zero_add]
  have h12_b1 : delBar1 (F12 f₁ f₂) z = delBar1 (del1 f₂) z - delBar1 (del2 f₁) z :=
    delBar1_sub (differentiableAt_del1 c2) (differentiableAt_del2 c1)
  have h12_b2 : delBar2 (F12 f₁ f₂) z = delBar2 (del1 f₂) z - delBar2 (del2 f₁) z :=
    delBar2_sub (differentiableAt_del1 c2) (differentiableAt_del2 c1)
  have hb12_1 : del1 (Fb1b2 fb₁ fb₂) z = del1 (delBar1 fb₂) z - del1 (delBar2 fb₁) z :=
    del1_sub (differentiableAt_delBar1 cb2) (differentiableAt_delBar2 cb1)
  have hb12_2 : del2 (Fb1b2 fb₁ fb₂) z = del2 (delBar1 fb₂) z - del2 (delBar2 fb₁) z :=
    del2_sub (differentiableAt_delBar1 cb2) (differentiableAt_delBar2 cb1)
  have h1b2_2 : del2 (F1b2 f₁ fb₂) z = del2 (del1 fb₂) z - del2 (delBar2 f₁) z :=
    del2_sub (differentiableAt_del1 cb2) (differentiableAt_delBar2 c1)
  have h1b2_b1 : delBar1 (F1b2 f₁ fb₂) z = delBar1 (del1 fb₂) z - delBar1 (delBar2 f₁) z :=
    delBar1_sub (differentiableAt_del1 cb2) (differentiableAt_delBar2 c1)
  have h2b1_1 : del1 (F2b1 f₂ fb₁) z = del1 (del2 fb₁) z - del1 (delBar1 f₂) z :=
    del1_sub (differentiableAt_del2 cb1) (differentiableAt_delBar1 c2)
  have h2b1_b2 : delBar2 (F2b1 f₂ fb₁) z = delBar2 (del2 fb₁) z - delBar2 (delBar1 f₂) z :=
    delBar2_sub (differentiableAt_del2 cb1) (differentiableAt_delBar1 c2)
  have h2b2_2 : del2 (F2b2 f₂ fb₂) z = del2 (del2 fb₂) z - del2 (delBar2 f₂) z :=
    del2_sub (differentiableAt_del2 cb2) (differentiableAt_delBar2 c2)
  have h2b2_b2 : delBar2 (F2b2 f₂ fb₂) z = delBar2 (del2 fb₂) z - delBar2 (delBar2 f₂) z :=
    delBar2_sub (differentiableAt_del2 cb2) (differentiableAt_delBar2 c2)
  have h1b1_1 : del1 (F1b1 f₁ fb₁) z = del1 (del1 fb₁) z - del1 (delBar1 f₁) z :=
    del1_sub (differentiableAt_del1 cb1) (differentiableAt_delBar1 c1)
  have h1b1_b1 : delBar1 (F1b1 f₁ fb₁) z = delBar1 (del1 fb₁) z - delBar1 (delBar1 f₁) z :=
    delBar1_sub (differentiableAt_del1 cb1) (differentiableAt_delBar1 c1)
  simp only [h12_b1, h12_b2, hb12_1, hb12_2,
    h1b2_2, h1b2_b1, h2b1_1, h2b1_b2,
    h2b2_2, h2b2_b2, h1b1_1, h1b1_b1,
    del1_del2_comm cb1, del1_del2_comm cb2,
    del1_delBar1_comm c1, del1_delBar1_comm c2, del1_delBar1_comm cb2,
    del1_delBar2_comm c2, del1_delBar2_comm cb1,
    del2_delBar1_comm c1, del2_delBar1_comm cb2,
    del2_delBar2_comm c1, del2_delBar2_comm c2, del2_delBar2_comm cb1,
    delBar1_delBar2_comm c1, delBar1_delBar2_comm c2]
  module

/-- **Equations (4.16)–(4.17)**: Complex Euclidean current $1$-form
$J = \star_{\mathrm{Eucl}} d\star_{\mathrm{Eucl}} F_\omega =
P_1\,dz_1 + P_{\bar{1}}\,d\bar{z}_1 + P_2\,dz_2 + P_{\bar{2}}\,d\bar{z}_2$. -/
noncomputable def euclCurrentForm (f₁ f₂ fb₁ fb₂ : C2 → ℂ) : FormFieldC2 1 := fun z ↦
  (2 * ((del1 (delBar1 f₁) z + 2 * del2 (delBar2 f₁) z) - del1 (delBar2 f₂) z -
    del1 (del1 fb₁) z - del1 (del2 fb₂) z)) • dz1Form +
  (2 * (-delBar1 (delBar1 f₁) z - delBar1 (delBar2 f₂) z +
    (delBar1 (del1 fb₁) z + 2 * delBar2 (del2 fb₁) z) - delBar1 (del2 fb₂) z)) • dzBar1Form +
  (2 * (-del2 (delBar1 f₁) z + (2 * del1 (delBar1 f₂) z + del2 (delBar2 f₂) z) -
    del1 (del2 fb₁) z - del2 (del2 fb₂) z)) • dz2Form +
  (2 * (-delBar1 (delBar2 f₁) z - delBar2 (delBar2 f₂) z - delBar2 (del1 fb₁) z +
    (2 * delBar1 (del1 fb₂) z + delBar2 (del2 fb₂) z))) • dzBar2Form

/-- **Equations (4.16)–(4.17)**: Every $C^2$ complex potential $\omega$ induces a curvature form
$F_\omega$ solving Maxwell's equations $dF_\omega = 0$ and
$\star_{\mathrm{Eucl}} d\star_{\mathrm{Eucl}} F_\omega = J$ with current $1$-form
`euclCurrentForm f₁ f₂ fb₁ fb₂`. -/
theorem isEuclMaxwell_curvatureForm {f₁ f₂ fb₁ fb₂ : C2 → ℂ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hfb₁ : ContDiff ℝ 2 fb₁) (hfb₂ : ContDiff ℝ 2 fb₂) :
    IsEuclMaxwell (curvatureForm f₁ f₂ fb₁ fb₂) (euclCurrentForm f₁ f₂ fb₁ fb₂) := by
  have hcurv : curvatureForm f₁ f₂ fb₁ fb₂ =
      extDeriv (complexPotentialForm f₁ f₂ fb₁ fb₂) :=
    funext fun z ↦ (extDeriv_complexPotentialForm (hf₁.differentiable two_ne_zero z)
      (hf₂.differentiable two_ne_zero z) (hfb₁.differentiable two_ne_zero z)
      (hfb₂.differentiable two_ne_zero z)).symm
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [hcurv]
    exact extDeriv_extDeriv_apply
      ((contDiff_complexPotentialForm hf₁ hf₂ hfb₁ hfb₂).contDiffAt (x := z)) (by simp)
  · rw [extDeriv_hodgeEucl2_curvatureForm hf₁ hf₂ hfb₁ hfb₂ z, hodgeEucl3_basis]
    simp only [euclCurrentForm]
    module

private noncomputable def euclGaugeSum (f₁ f₂ fb₁ fb₂ : C2 → ℂ) (z : C2) : ℂ :=
  delBar1 f₁ z + delBar2 f₂ z + del1 fb₁ z + del2 fb₂ z

/-- **Theorem 4.5 / Theorem 1.1 (`thm:main1`)**: Let $f_j, f_{\bar{j}}$ ($j = 1, 2$) be $C^2$
Euclidean harmonic functions ($\nabla^2 f_j = \nabla^2 f_{\bar{j}} = 0$). Then $\omega$ is a
solution to the source-free Maxwell equations in the Euclidean metric if and only if
$\bar{\partial}_1 f_1 + \bar{\partial}_2 f_2 + \partial_1 f_{\bar{1}} + \partial_2 f_{\bar{2}}$
is constant on $\mathbb{C}^2$. -/
theorem thm_4_5 {f₁ f₂ fb₁ fb₂ : C2 → ℂ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hfb₁ : ContDiff ℝ 2 fb₁) (hfb₂ : ContDiff ℝ 2 fb₂)
    (hh₁ : IsEuclHarmonic f₁) (hh₂ : IsEuclHarmonic f₂)
    (hhb₁ : IsEuclHarmonic fb₁) (hhb₂ : IsEuclHarmonic fb₂) :
    IsEuclVacuumMaxwell (curvatureForm f₁ f₂ fb₁ fb₂) ↔
      ∃ c : ℂ, ∀ z : C2,
        delBar1 f₁ z + delBar2 f₂ z + del1 fb₁ z + del2 fb₂ z = c := by
  have hS_diff : Differentiable ℝ (euclGaugeSum f₁ f₂ fb₁ fb₂) := fun z ↦
    (((differentiableAt_delBar1 (hf₁.contDiffAt (x := z))).add
      (differentiableAt_delBar2 (hf₂.contDiffAt (x := z)))).add
      (differentiableAt_del1 (hfb₁.contDiffAt (x := z)))).add
      (differentiableAt_del2 (hfb₂.contDiffAt (x := z)))
  have hS_derivs : ∀ z : C2,
      del1 (euclGaugeSum f₁ f₂ fb₁ fb₂) z = del1 (delBar1 f₁) z + del1 (delBar2 f₂) z +
        del1 (del1 fb₁) z + del1 (del2 fb₂) z ∧
      delBar1 (euclGaugeSum f₁ f₂ fb₁ fb₂) z = delBar1 (delBar1 f₁) z + delBar1 (delBar2 f₂) z +
        delBar1 (del1 fb₁) z + delBar1 (del2 fb₂) z ∧
      del2 (euclGaugeSum f₁ f₂ fb₁ fb₂) z = del2 (delBar1 f₁) z + del2 (delBar2 f₂) z +
        del2 (del1 fb₁) z + del2 (del2 fb₂) z ∧
      delBar2 (euclGaugeSum f₁ f₂ fb₁ fb₂) z = delBar2 (delBar1 f₁) z + delBar2 (delBar2 f₂) z +
        delBar2 (del1 fb₁) z + delBar2 (del2 fb₂) z := by
    intro z
    have c1 := hf₁.contDiffAt (x := z)
    have c2 := hf₂.contDiffAt (x := z)
    have cb1 := hfb₁.contDiffAt (x := z)
    have cb2 := hfb₂.contDiffAt (x := z)
    have d1 := differentiableAt_delBar1 c1
    have d2 := differentiableAt_delBar2 c2
    have d3 := differentiableAt_del1 cb1
    have d4 := differentiableAt_del2 cb2
    have hfun : euclGaugeSum f₁ f₂ fb₁ fb₂ = fun y ↦
        delBar1 f₁ y + delBar2 f₂ y + del1 fb₁ y + del2 fb₂ y := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hfun,
        del1_add (f := fun y ↦ delBar1 f₁ y + delBar2 f₂ y + del1 fb₁ y) ((d1.add d2).add d3) d4,
        del1_add (f := fun y ↦ delBar1 f₁ y + delBar2 f₂ y) (d1.add d2) d3, del1_add d1 d2]
    · rw [hfun,
        delBar1_add (f := fun y ↦ delBar1 f₁ y + delBar2 f₂ y + del1 fb₁ y) ((d1.add d2).add d3) d4,
        delBar1_add (f := fun y ↦ delBar1 f₁ y + delBar2 f₂ y) (d1.add d2) d3, delBar1_add d1 d2]
    · rw [hfun,
        del2_add (f := fun y ↦ delBar1 f₁ y + delBar2 f₂ y + del1 fb₁ y) ((d1.add d2).add d3) d4,
        del2_add (f := fun y ↦ delBar1 f₁ y + delBar2 f₂ y) (d1.add d2) d3, del2_add d1 d2]
    · rw [hfun,
        delBar2_add (f := fun y ↦ delBar1 f₁ y + delBar2 f₂ y + del1 fb₁ y) ((d1.add d2).add d3) d4,
        delBar2_add (f := fun y ↦ delBar1 f₁ y + delBar2 f₂ y) (d1.add d2) d3, delBar2_add d1 d2]
  have hJ_eq : ∀ z : C2,
      hodgeEucl3 (extDeriv (fun y ↦ hodgeEucl2 (curvatureForm f₁ f₂ fb₁ fb₂ y)) z) =
        (-2 * del1 (euclGaugeSum f₁ f₂ fb₁ fb₂) z) • dz1Form +
        (-2 * del2 (euclGaugeSum f₁ f₂ fb₁ fb₂) z) • dz2Form +
        (-2 * delBar1 (euclGaugeSum f₁ f₂ fb₁ fb₂) z) • dzBar1Form +
        (-2 * delBar2 (euclGaugeSum f₁ f₂ fb₁ fb₂) z) • dzBar2Form := by
    intro z
    have c1 := hf₁.contDiffAt (x := z)
    have c2 := hf₂.contDiffAt (x := z)
    have cb1 := hfb₁.contDiffAt (x := z)
    have cb2 := hfb₂.contDiffAt (x := z)
    have l1 : del1 (delBar1 f₁) z = -del2 (delBar2 f₁) z := by
      have := hh₁ z; rw [euclLaplacian_apply] at this; linear_combination (1 / 4 : ℂ) * this
    have l2 : del2 (delBar2 f₂) z = -del1 (delBar1 f₂) z := by
      have := hh₂ z; rw [euclLaplacian_apply] at this; linear_combination (1 / 4 : ℂ) * this
    have lb1 : delBar2 (del2 fb₁) z = -delBar1 (del1 fb₁) z := by
      have := hhb₁ z; rw [euclLaplacian_apply] at this
      rw [del1_delBar1_comm cb1, del2_delBar2_comm cb1] at this
      linear_combination (1 / 4 : ℂ) * this
    have lb2 : delBar1 (del1 fb₂) z = -delBar2 (del2 fb₂) z := by
      have := hhb₂ z; rw [euclLaplacian_apply] at this
      rw [del1_delBar1_comm cb2, del2_delBar2_comm cb2] at this
      linear_combination (1 / 4 : ℂ) * this
    obtain ⟨ds1, dsb1, ds2, dsb2⟩ := hS_derivs z
    have hmax := (isEuclMaxwell_curvatureForm hf₁ hf₂ hfb₁ hfb₂).2 z
    rw [hmax, euclCurrentForm, ds1, dsb1, ds2, dsb2, l1, l2, lb1, lb2,
      (del1_del2_comm cb1).symm, delBar1_delBar2_comm c1]
    module
  have hcurv_closed : ∀ z : C2, extDeriv (curvatureForm f₁ f₂ fb₁ fb₂) z = 0 :=
    (isEuclMaxwell_curvatureForm hf₁ hf₂ hfb₁ hfb₂).1
  rw [isEuclVacuumMaxwell_iff, isEuclMaxwell_iff]
  have h0 : (0 : FormC2 1) = (0 : ℂ) • dz1Form + (0 : ℂ) • dz2Form +
      (0 : ℂ) • dzBar1Form + (0 : ℂ) • dzBar2Form := by module
  constructor
  · rintro ⟨_, hJ⟩
    refine ⟨euclGaugeSum f₁ f₂ fb₁ fb₂ 0, fun z ↦ ?_⟩
    refine isConst_of_wirtinger_eq_zero hS_diff (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
      (fun y ↦ ?_) z
    · have hy : (-2 * del1 (euclGaugeSum f₁ f₂ fb₁ fb₂) y) • dz1Form +
          (-2 * del2 (euclGaugeSum f₁ f₂ fb₁ fb₂) y) • dz2Form +
          (-2 * delBar1 (euclGaugeSum f₁ f₂ fb₁ fb₂) y) • dzBar1Form +
          (-2 * delBar2 (euclGaugeSum f₁ f₂ fb₁ fb₂) y) • dzBar2Form = 0 :=
        (hJ_eq y).symm.trans (hJ y)
      obtain ⟨c1, _, _, _⟩ := basis_1form_inj (hy.trans h0)
      linear_combination -(1 / 2 : ℂ) * c1
    · have hy : (-2 * del1 (euclGaugeSum f₁ f₂ fb₁ fb₂) y) • dz1Form +
          (-2 * del2 (euclGaugeSum f₁ f₂ fb₁ fb₂) y) • dz2Form +
          (-2 * delBar1 (euclGaugeSum f₁ f₂ fb₁ fb₂) y) • dzBar1Form +
          (-2 * delBar2 (euclGaugeSum f₁ f₂ fb₁ fb₂) y) • dzBar2Form = 0 :=
        (hJ_eq y).symm.trans (hJ y)
      obtain ⟨_, _, cb1, _⟩ := basis_1form_inj (hy.trans h0)
      linear_combination -(1 / 2 : ℂ) * cb1
    · have hy : (-2 * del1 (euclGaugeSum f₁ f₂ fb₁ fb₂) y) • dz1Form +
          (-2 * del2 (euclGaugeSum f₁ f₂ fb₁ fb₂) y) • dz2Form +
          (-2 * delBar1 (euclGaugeSum f₁ f₂ fb₁ fb₂) y) • dzBar1Form +
          (-2 * delBar2 (euclGaugeSum f₁ f₂ fb₁ fb₂) y) • dzBar2Form = 0 :=
        (hJ_eq y).symm.trans (hJ y)
      obtain ⟨_, c2, _, _⟩ := basis_1form_inj (hy.trans h0)
      linear_combination -(1 / 2 : ℂ) * c2
    · have hy : (-2 * del1 (euclGaugeSum f₁ f₂ fb₁ fb₂) y) • dz1Form +
          (-2 * del2 (euclGaugeSum f₁ f₂ fb₁ fb₂) y) • dz2Form +
          (-2 * delBar1 (euclGaugeSum f₁ f₂ fb₁ fb₂) y) • dzBar1Form +
          (-2 * delBar2 (euclGaugeSum f₁ f₂ fb₁ fb₂) y) • dzBar2Form = 0 :=
        (hJ_eq y).symm.trans (hJ y)
      obtain ⟨_, _, _, cb2⟩ := basis_1form_inj (hy.trans h0)
      linear_combination -(1 / 2 : ℂ) * cb2
  · rintro ⟨c, hc⟩
    have hS_const : euclGaugeSum f₁ f₂ fb₁ fb₂ = fun _ ↦ c := funext hc
    refine ⟨hcurv_closed, fun z ↦ ?_⟩
    rw [hJ_eq z, hS_const, del1_const, delBar1_const, del2_const, delBar2_const]
    simp

end EuclideanMainTheorem

/-! ### 4. Dirac Monopole and Non-Self-Dual Examples (Examples 4.6 and 4.7) -/

section EuclideanExamples

/-- **Example 4.6 (`monople`, Equation (4.19))**: For the Dirac monopole potential
$f_1 = \frac{1}{2}\bar{z}_1$, $f_2 = \frac{1}{2}\bar{z}_2$,
$f_{\bar{1}} = -\frac{1}{2}z_1$, $f_{\bar{2}} = -\frac{1}{2}z_2$:
1. $f_1, f_2, f_{\bar{1}}, f_{\bar{2}}$ are harmonic on $\mathbb{C}^2$ (while neither holomorphic
   nor conjugate holomorphic).
2. $F_\omega = -(dz_1\wedge d\bar{z}_1 + dz_2\wedge d\bar{z}_2)$ is Euclidean self-dual and
   solves the source-free Euclidean Maxwell equations.
3. $\bar{\partial}_1 f_1 + \bar{\partial}_2 f_2 + \partial_1 f_{\bar{1}} +
   \partial_2 f_{\bar{2}} = 0$, $\mathbf{E} = \mathbf{B} = (-2i, 0, 0)$, and
   $\langle \mathbf{E}, \mathbf{B} \rangle = \frac{1}{2}(|\mathbf{E}|^2 + |\mathbf{B}|^2) = 4$. -/
theorem example_4_6 :
    let f₁ : C2 → ℂ := fun z ↦ (1 / 2 : ℂ) * star (z1 z)
    let f₂ : C2 → ℂ := fun z ↦ (1 / 2 : ℂ) * star (z2 z)
    let fb₁ : C2 → ℂ := fun z ↦ -(1 / 2 : ℂ) * z1 z
    let fb₂ : C2 → ℂ := fun z ↦ -(1 / 2 : ℂ) * z2 z
    IsEuclHarmonic f₁ ∧ IsEuclHarmonic f₂ ∧ IsEuclHarmonic fb₁ ∧ IsEuclHarmonic fb₂ ∧
    ¬ IsHolomorphicC2 f₁ ∧ ¬ IsAntiHolomorphicC2 fb₁ ∧
    (∀ z : C2, curvatureForm f₁ f₂ fb₁ fb₂ z = -(dz1_dzBar1 + dz2_dzBar2)) ∧
    (∀ z : C2, IsEuclSelfDual2 (curvatureForm f₁ f₂ fb₁ fb₂ z)) ∧
    IsEuclVacuumMaxwell (curvatureForm f₁ f₂ fb₁ fb₂) ∧
    (∀ z : C2, delBar1 f₁ z + delBar2 f₂ z + del1 fb₁ z + del2 fb₂ z = 0) ∧
    (∀ z : C2, electricField f₁ f₂ fb₁ fb₂ z = vec3CField (fun _ ↦ -2 * Complex.I) 0 0 z) ∧
    (∀ z : C2, magneticField f₁ f₂ fb₁ fb₂ z = vec3CField (fun _ ↦ -2 * Complex.I) 0 0 z) ∧
    (∀ z : C2, ebInner (electricField f₁ f₂ fb₁ fb₂ z) (magneticField f₁ f₂ fb₁ fb₂ z) = 4) ∧
    (∀ z : C2,
      ebEnergyDensity (electricField f₁ f₂ fb₁ fb₂ z) (magneticField f₁ f₂ fb₁ fb₂ z) = 4) := by
  intro f₁ f₂ fb₁ fb₂
  have c1 : ContDiff ℝ 2 f₁ :=
    ((Complex.conjCLE.contDiff.comp contDiff_z1).const_smul (1 / 2 : ℂ)).of_le le_top
  have c2 : ContDiff ℝ 2 f₂ :=
    ((Complex.conjCLE.contDiff.comp contDiff_z2).const_smul (1 / 2 : ℂ)).of_le le_top
  have cb1 : ContDiff ℝ 2 fb₁ :=
    (contDiff_z1.const_smul (-(1 / 2 : ℂ))).of_le le_top
  have cb2 : ContDiff ℝ 2 fb₂ :=
    (contDiff_z2.const_smul (-(1 / 2 : ℂ))).of_le le_top
  have h_del1_f1 : ∀ z, del1 f₁ z = 0 := fun z ↦ by
    dsimp only [f₁]; rw [del1_const_smul (1 / 2 : ℂ) (diff_conj_z1 z), del1_conj_z1, mul_zero]
  have h_del2_f1 : ∀ z, del2 f₁ z = 0 := fun z ↦ by
    dsimp only [f₁]; rw [del2_const_smul (1 / 2 : ℂ) (diff_conj_z1 z), del2_conj_z1, mul_zero]
  have h_delBar1_f1 : ∀ z, delBar1 f₁ z = 1 / 2 := fun z ↦ by
    dsimp only [f₁]; rw [delBar1_const_smul (1 / 2 : ℂ) (diff_conj_z1 z), delBar1_conj_z1, mul_one]
  have h_delBar2_f1 : ∀ z, delBar2 f₁ z = 0 := fun z ↦ by
    dsimp only [f₁]; rw [delBar2_const_smul (1 / 2 : ℂ) (diff_conj_z1 z), delBar2_conj_z1, mul_zero]
  have h_del1_f2 : ∀ z, del1 f₂ z = 0 := fun z ↦ by
    dsimp only [f₂]; rw [del1_const_smul (1 / 2 : ℂ) (diff_conj_z2 z), del1_conj_z2, mul_zero]
  have h_del2_f2 : ∀ z, del2 f₂ z = 0 := fun z ↦ by
    dsimp only [f₂]; rw [del2_const_smul (1 / 2 : ℂ) (diff_conj_z2 z), del2_conj_z2, mul_zero]
  have h_delBar1_f2 : ∀ z, delBar1 f₂ z = 0 := fun z ↦ by
    dsimp only [f₂]; rw [delBar1_const_smul (1 / 2 : ℂ) (diff_conj_z2 z), delBar1_conj_z2, mul_zero]
  have h_delBar2_f2 : ∀ z, delBar2 f₂ z = 1 / 2 := fun z ↦ by
    dsimp only [f₂]; rw [delBar2_const_smul (1 / 2 : ℂ) (diff_conj_z2 z), delBar2_conj_z2, mul_one]
  have h_del1_fb1 : ∀ z, del1 fb₁ z = -(1 / 2) := fun z ↦ by
    dsimp only [fb₁]; rw [del1_const_smul (-(1 / 2 : ℂ)) (diff_z1 z), del1_z1, mul_one]
  have h_del2_fb1 : ∀ z, del2 fb₁ z = 0 := fun z ↦ by
    dsimp only [fb₁]; rw [del2_const_smul (-(1 / 2 : ℂ)) (diff_z1 z), del2_z1, mul_zero]
  have h_delBar1_fb1 : ∀ z, delBar1 fb₁ z = 0 := fun z ↦ by
    dsimp only [fb₁]; rw [delBar1_const_smul (-(1 / 2 : ℂ)) (diff_z1 z), delBar1_z1, mul_zero]
  have h_delBar2_fb1 : ∀ z, delBar2 fb₁ z = 0 := fun z ↦ by
    dsimp only [fb₁]; rw [delBar2_const_smul (-(1 / 2 : ℂ)) (diff_z1 z), delBar2_z1, mul_zero]
  have h_del1_fb2 : ∀ z, del1 fb₂ z = 0 := fun z ↦ by
    dsimp only [fb₂]; rw [del1_const_smul (-(1 / 2 : ℂ)) (diff_z2 z), del1_z2, mul_zero]
  have h_del2_fb2 : ∀ z, del2 fb₂ z = -(1 / 2) := fun z ↦ by
    dsimp only [fb₂]; rw [del2_const_smul (-(1 / 2 : ℂ)) (diff_z2 z), del2_z2, mul_one]
  have h_delBar1_fb2 : ∀ z, delBar1 fb₂ z = 0 := fun z ↦ by
    dsimp only [fb₂]; rw [delBar1_const_smul (-(1 / 2 : ℂ)) (diff_z2 z), delBar1_z2, mul_zero]
  have h_delBar2_fb2 : ∀ z, delBar2 fb₂ z = 0 := fun z ↦ by
    dsimp only [fb₂]; rw [delBar2_const_smul (-(1 / 2 : ℂ)) (diff_z2 z), delBar2_z2, mul_zero]
  have hh1 : IsEuclHarmonic f₁ := fun z ↦ by
    have hb1 : delBar1 f₁ = fun _ ↦ (1 / 2 : ℂ) := funext h_delBar1_f1
    have hb2 : delBar2 f₁ = fun _ ↦ (0 : ℂ) := funext h_delBar2_f1
    simp [euclLaplacian_apply, hb1, hb2]
  have hh2 : IsEuclHarmonic f₂ := fun z ↦ by
    have hb1 : delBar1 f₂ = fun _ ↦ (0 : ℂ) := funext h_delBar1_f2
    have hb2 : delBar2 f₂ = fun _ ↦ (1 / 2 : ℂ) := funext h_delBar2_f2
    simp [euclLaplacian_apply, hb1, hb2]
  have hhb1 : IsEuclHarmonic fb₁ := fun z ↦ by
    have hb1 : delBar1 fb₁ = fun _ ↦ (0 : ℂ) := funext h_delBar1_fb1
    have hb2 : delBar2 fb₁ = fun _ ↦ (0 : ℂ) := funext h_delBar2_fb1
    simp [euclLaplacian_apply, hb1, hb2]
  have hhb2 : IsEuclHarmonic fb₂ := fun z ↦ by
    have hb1 : delBar1 fb₂ = fun _ ↦ (0 : ℂ) := funext h_delBar1_fb2
    have hb2 : delBar2 fb₂ = fun _ ↦ (0 : ℂ) := funext h_delBar2_fb2
    simp [euclLaplacian_apply, hb1, hb2]
  have hS0 : ∀ z : C2, delBar1 f₁ z + delBar2 f₂ z + del1 fb₁ z + del2 fb₂ z = 0 := fun z ↦ by
    rw [h_delBar1_f1, h_delBar2_f2, h_del1_fb1, h_del2_fb2]; ring
  have hmax : IsEuclVacuumMaxwell (curvatureForm f₁ f₂ fb₁ fb₂) :=
    (thm_4_5 c1 c2 cb1 cb2 hh1 hh2 hhb1 hhb2).mpr ⟨0, hS0⟩
  have hE : ∀ z, electricField f₁ f₂ fb₁ fb₂ z = vec3CField (fun _ ↦ -2 * Complex.I) 0 0 z := by
    intro z; ext i; fin_cases i
    · simp [electricField_def, F1b1_def, h_del1_fb1, h_delBar1_f1]; ring
    · simp [electricField_def, F12_def, Fb1b2_def, F1b2_def, F2b1_def, h_del2_f1, h_delBar2_f1,
        h_del1_f2, h_delBar1_f2, h_del2_fb1, h_delBar2_fb1, h_del1_fb2, h_delBar1_fb2]
    · simp [electricField_def, F12_def, Fb1b2_def, F1b2_def, F2b1_def, h_del2_f1, h_delBar2_f1,
        h_del1_f2, h_delBar1_f2, h_del2_fb1, h_delBar2_fb1, h_del1_fb2, h_delBar1_fb2]
  have hB : ∀ z, magneticField f₁ f₂ fb₁ fb₂ z = vec3CField (fun _ ↦ -2 * Complex.I) 0 0 z := by
    intro z; ext i; fin_cases i
    · simp [magneticField_def, F2b2_def, h_del2_fb2, h_delBar2_f2]; ring
    · simp [magneticField_def, F12_def, Fb1b2_def, F1b2_def, F2b1_def, h_del2_f1, h_delBar2_f1,
        h_del1_f2, h_delBar1_f2, h_del2_fb1, h_delBar2_fb1, h_del1_fb2, h_delBar1_fb2]
    · simp [magneticField_def, F12_def, Fb1b2_def, F1b2_def, F2b1_def, h_del2_f1, h_delBar2_f1,
        h_del1_f2, h_delBar1_f2, h_del2_fb1, h_delBar2_fb1, h_del1_fb2, h_delBar1_fb2]
  refine ⟨hh1, hh2, hhb1, hhb2, ?_, ?_, fun z ↦ ?_, fun z ↦ ?_, hmax, hS0, hE, hB,
    fun z ↦ ?_, fun z ↦ ?_⟩
  · intro hhol
    have h0 := congr_fun hhol.2.1 0
    rw [h_delBar1_f1] at h0
    norm_num at h0
  · intro hahol
    have h0 := congr_fun hahol.2.1 0
    rw [h_del1_fb1] at h0
    norm_num at h0
  · simp only [curvatureForm_def, F12_def, Fb1b2_def, F1b1_def, F2b2_def, F1b2_def, F2b1_def,
      h_del2_f1, h_delBar1_f1, h_delBar2_f1, h_del1_f2, h_delBar1_f2, h_delBar2_f2,
      h_del1_fb1, h_del2_fb1, h_delBar2_fb1, h_del1_fb2, h_del2_fb2, h_delBar1_fb2]
    module
  · rw [isEuclSelfDual2_curvatureForm_iff, h_del1_fb1, h_delBar1_f1, h_del2_fb2, h_delBar2_f2,
      h_del1_fb2, h_delBar2_f1, h_del2_fb1, h_delBar1_f2]
    norm_num
  · rw [hE, hB]
    simp only [ebInner_def, vec3CField_apply_zero, vec3CField_apply_one, vec3CField_apply_two,
      Pi.zero_apply, star_zero, mul_zero, add_zero, star_mul, star_neg,
      Complex.star_def, Complex.conj_I, Complex.conj_ofNat]
    ring_nf
    simp only [Complex.I_sq]
    norm_num
  · rw [hE, hB]
    simp only [ebEnergyDensity_def,
      vec3CField_apply_zero, vec3CField_apply_one, vec3CField_apply_two,
      Pi.zero_apply, Complex.normSq_zero, add_zero, Complex.normSq_mul, Complex.normSq_neg,
      Complex.normSq_ofNat, Complex.normSq_I]
    norm_num

/-- **Example 4.7 (printed coefficients, line 713)**: With the printed coefficients
$f_1 = 2\bar{z}_1 - z_2$, $f_2 = z_1 + 2\bar{z}_2$, $f_{\bar{1}} = z_1 + \bar{z}_1$,
$f_{\bar{2}} = z_2 + \bar{z}_2$, one has $\partial_1 f_{\bar{1}} - \bar{\partial}_1 f_1 = -1 =
\partial_2 f_{\bar{2}} - \bar{\partial}_2 f_2$ and $\partial_1 f_{\bar{2}} -
\bar{\partial}_2 f_1 = \partial_2 f_{\bar{1}} - \bar{\partial}_1 f_2 = 0$, so $F_\omega$ is in
fact Euclidean self-dual (`IsEuclSelfDual2`) everywhere. -/
theorem example_4_7_printed_is_selfDual (z : C2) :
    IsEuclSelfDual2 (curvatureForm
      (fun y ↦ 2 * star (z1 y) - z2 y) (fun y ↦ z1 y + 2 * star (z2 y))
      (fun y ↦ z1 y + star (z1 y)) (fun y ↦ z2 y + star (z2 y)) z) := by
  rw [isEuclSelfDual2_curvatureForm_iff]
  simp only [del1_add (diff_z1 z) (diff_conj_z1 z), del1_add (diff_z2 z) (diff_conj_z2 z),
    delBar1_sub ((diff_conj_z1 z).const_mul 2) (diff_z2 z),
    delBar1_add (diff_z1 z) ((diff_conj_z2 z).const_mul 2),
    del2_add (diff_z1 z) (diff_conj_z1 z), del2_add (diff_z2 z) (diff_conj_z2 z),
    delBar2_sub ((diff_conj_z1 z).const_mul 2) (diff_z2 z),
    delBar2_add (diff_z1 z) ((diff_conj_z2 z).const_mul 2),
    delBar1_const_smul (2 : ℂ) (diff_conj_z1 z), delBar1_const_smul (2 : ℂ) (diff_conj_z2 z),
    delBar2_const_smul (2 : ℂ) (diff_conj_z1 z), delBar2_const_smul (2 : ℂ) (diff_conj_z2 z),
    del1_z1, del1_conj_z1, delBar1_z1, delBar1_conj_z1,
    del2_z2, del2_conj_z2, delBar2_z2, delBar2_conj_z2,
    del1_z2, del1_conj_z2, delBar1_z2, delBar1_conj_z2,
    del2_z1, del2_conj_z1, delBar2_z1, delBar2_conj_z1]
  norm_num

/-- **Example 4.7 (repaired non-self-dual harmonic vacuum solution)**: Replacing $f_{\bar{1}}$ by
$2z_1 + \bar{z}_1$ while keeping $f_1 = 2\bar{z}_1 - z_2$, $f_2 = z_1 + 2\bar{z}_2$,
$f_{\bar{2}} = z_2 + \bar{z}_2$ yields four Euclidean harmonic functions satisfying the
condition of Theorem 4.5 ($\bar{\partial}_1 f_1 + \bar{\partial}_2 f_2 + \partial_1 f_{\bar{1}} +
\partial_2 f_{\bar{2}} = 7$), hence a genuine solution to the source-free Euclidean Maxwell
equations whose curvature form $F_\omega$ is neither self-dual nor anti-self-dual. -/
theorem example_4_7_repaired :
    let f₁ : C2 → ℂ := fun y ↦ 2 * star (z1 y) - z2 y
    let f₂ : C2 → ℂ := fun y ↦ z1 y + 2 * star (z2 y)
    let fb₁ : C2 → ℂ := fun y ↦ 2 * z1 y + star (z1 y)
    let fb₂ : C2 → ℂ := fun y ↦ z2 y + star (z2 y)
    IsEuclHarmonic f₁ ∧ IsEuclHarmonic f₂ ∧ IsEuclHarmonic fb₁ ∧ IsEuclHarmonic fb₂ ∧
    (∀ z : C2, delBar1 f₁ z + delBar2 f₂ z + del1 fb₁ z + del2 fb₂ z = 7) ∧
    IsEuclVacuumMaxwell (curvatureForm f₁ f₂ fb₁ fb₂) ∧
    (∀ z : C2, ¬ IsEuclSelfDual2 (curvatureForm f₁ f₂ fb₁ fb₂ z)) ∧
    (∀ z : C2, ¬ IsEuclAntiSelfDual2 (curvatureForm f₁ f₂ fb₁ fb₂ z)) := by
  intro f₁ f₂ fb₁ fb₂
  have c1 : ContDiff ℝ 2 f₁ :=
    (((Complex.conjCLE.contDiff.comp contDiff_z1).const_smul (2 : ℂ)).sub contDiff_z2).of_le le_top
  have c2 : ContDiff ℝ 2 f₂ :=
    (contDiff_z1.add ((Complex.conjCLE.contDiff.comp contDiff_z2).const_smul (2 : ℂ))).of_le le_top
  have cb1 : ContDiff ℝ 2 fb₁ :=
    ((contDiff_z1.const_smul (2 : ℂ)).add (Complex.conjCLE.contDiff.comp contDiff_z1)).of_le le_top
  have cb2 : ContDiff ℝ 2 fb₂ :=
    (contDiff_z2.add (Complex.conjCLE.contDiff.comp contDiff_z2)).of_le le_top
  have h_del1_f1 : ∀ z, del1 f₁ z = 0 := fun z ↦ by
    dsimp only [f₁]
    rw [del1_sub ((diff_conj_z1 z).const_mul 2) (diff_z2 z),
      del1_const_smul (2 : ℂ) (diff_conj_z1 z), del1_conj_z1, del1_z2]; norm_num
  have h_del2_f1 : ∀ z, del2 f₁ z = -1 := fun z ↦ by
    dsimp only [f₁]
    rw [del2_sub ((diff_conj_z1 z).const_mul 2) (diff_z2 z),
      del2_const_smul (2 : ℂ) (diff_conj_z1 z), del2_conj_z1, del2_z2]; norm_num
  have h_delBar1_f1 : ∀ z, delBar1 f₁ z = 2 := fun z ↦ by
    dsimp only [f₁]
    rw [delBar1_sub ((diff_conj_z1 z).const_mul 2) (diff_z2 z),
      delBar1_const_smul (2 : ℂ) (diff_conj_z1 z), delBar1_conj_z1, delBar1_z2]; norm_num
  have h_delBar2_f1 : ∀ z, delBar2 f₁ z = 0 := fun z ↦ by
    dsimp only [f₁]
    rw [delBar2_sub ((diff_conj_z1 z).const_mul 2) (diff_z2 z),
      delBar2_const_smul (2 : ℂ) (diff_conj_z1 z), delBar2_conj_z1, delBar2_z2]; norm_num
  have h_del1_f2 : ∀ z, del1 f₂ z = 1 := fun z ↦ by
    dsimp only [f₂]
    rw [del1_add (diff_z1 z) ((diff_conj_z2 z).const_mul 2),
      del1_const_smul (2 : ℂ) (diff_conj_z2 z), del1_z1, del1_conj_z2]; norm_num
  have h_delBar2_f2 : ∀ z, delBar2 f₂ z = 2 := fun z ↦ by
    dsimp only [f₂]
    rw [delBar2_add (diff_z1 z) ((diff_conj_z2 z).const_mul 2),
      delBar2_const_smul (2 : ℂ) (diff_conj_z2 z), delBar2_z1, delBar2_conj_z2]; norm_num
  have h_del1_fb1 : ∀ z, del1 fb₁ z = 2 := fun z ↦ by
    dsimp only [fb₁]
    rw [del1_add ((diff_z1 z).const_mul 2) (diff_conj_z1 z),
      del1_const_smul (2 : ℂ) (diff_z1 z), del1_z1, del1_conj_z1]; norm_num
  have h_delBar1_fb1 : ∀ z, delBar1 fb₁ z = 1 := fun z ↦ by
    dsimp only [fb₁]
    rw [delBar1_add ((diff_z1 z).const_mul 2) (diff_conj_z1 z),
      delBar1_const_smul (2 : ℂ) (diff_z1 z), delBar1_z1, delBar1_conj_z1]; norm_num
  have h_del2_fb2 : ∀ z, del2 fb₂ z = 1 := fun z ↦ by
    dsimp only [fb₂]; rw [del2_add (diff_z2 z) (diff_conj_z2 z), del2_z2, del2_conj_z2]; norm_num
  have h_delBar2_fb2 : ∀ z, delBar2 fb₂ z = 1 := fun z ↦ by
    dsimp only [fb₂]; rw [delBar2_add (diff_z2 z) (diff_conj_z2 z), delBar2_z2, delBar2_conj_z2]
    norm_num
  have hh1 : IsEuclHarmonic f₁ := fun z ↦ by
    have hb1 : delBar1 f₁ = fun _ ↦ (2 : ℂ) := funext h_delBar1_f1
    have hb2 : delBar2 f₁ = fun _ ↦ (0 : ℂ) := funext h_delBar2_f1
    simp [euclLaplacian_apply, hb1, hb2]
  have hh2 : IsEuclHarmonic f₂ := fun z ↦ by
    have hb1 : delBar1 f₂ = fun _ ↦ (0 : ℂ) := funext fun y ↦ by
      dsimp only [f₂]
      rw [delBar1_add (diff_z1 y) ((diff_conj_z2 y).const_mul 2),
        delBar1_const_smul (2 : ℂ) (diff_conj_z2 y), delBar1_z1, delBar1_conj_z2]; norm_num
    have hb2 : delBar2 f₂ = fun _ ↦ (2 : ℂ) := funext h_delBar2_f2
    simp [euclLaplacian_apply, hb1, hb2]
  have hhb1 : IsEuclHarmonic fb₁ := fun z ↦ by
    have hb1 : delBar1 fb₁ = fun _ ↦ (1 : ℂ) := funext h_delBar1_fb1
    have hb2 : delBar2 fb₁ = fun _ ↦ (0 : ℂ) := funext fun y ↦ by
      dsimp only [fb₁]
      rw [delBar2_add ((diff_z1 y).const_mul 2) (diff_conj_z1 y),
        delBar2_const_smul (2 : ℂ) (diff_z1 y), delBar2_z1, delBar2_conj_z1]; norm_num
    simp [euclLaplacian_apply, hb1, hb2]
  have hhb2 : IsEuclHarmonic fb₂ := fun z ↦ by
    have hb1 : delBar1 fb₂ = fun _ ↦ (0 : ℂ) := funext fun y ↦ by
      dsimp only [fb₂]
      rw [delBar1_add (diff_z2 y) (diff_conj_z2 y), delBar1_z2, delBar1_conj_z2]; norm_num
    have hb2 : delBar2 fb₂ = fun _ ↦ (1 : ℂ) := funext h_delBar2_fb2
    simp [euclLaplacian_apply, hb1, hb2]
  have hS7 : ∀ z : C2, delBar1 f₁ z + delBar2 f₂ z + del1 fb₁ z + del2 fb₂ z = 7 := fun z ↦ by
    rw [h_delBar1_f1, h_delBar2_f2, h_del1_fb1, h_del2_fb2]; norm_num
  refine ⟨hh1, hh2, hhb1, hhb2, hS7,
    (thm_4_5 c1 c2 cb1 cb2 hh1 hh2 hhb1 hhb2).mpr ⟨7, hS7⟩, fun z h ↦ ?_, fun z h ↦ ?_⟩
  · obtain ⟨h1, _, _⟩ := (isEuclSelfDual2_curvatureForm_iff f₁ f₂ fb₁ fb₂ z).mp h
    rw [h_del1_fb1, h_delBar1_f1, h_del2_fb2, h_delBar2_f2] at h1
    norm_num at h1
  · obtain ⟨_, h2, _⟩ := (isEuclAntiSelfDual2_curvatureForm_iff f₁ f₂ fb₁ fb₂ z).mp h
    rw [h_del1_f2, h_del2_f1] at h2
    norm_num at h2

end EuclideanExamples

end

end Papers.arxiv_2101_09534
