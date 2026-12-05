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

public import Papers.arxiv_2101_09534.Euclidean
public import Papers.arxiv_2101_09534.MinkowskiSolutions

/-!
# Section 5 (Part 1): Co-Differentials, Hodge Laplacians, Corollary 5.1, and Corollary 5.2

This module formalizes the first half of Section 5 (and Definitions 2.11–2.12 from Section 2.4) of
Sachin Munshi and Rongwei Yang, *Maxwell's Equations in Complex Variables* (`arXiv:2101.09534`,
lines 877–947):

1. **Minkowski Hodge star on $1$- and $4$-forms & co-differentials (eqs. (2.5), (5.1)–(5.4))**:
   - `hodgeMink1` and `hodgeMink4` ($\star_{\mathrm{Mink}}(dx_0\wedge dx_1\wedge dx_2\wedge dx_3)
     = -1$), and the exterior derivative $d\star_{\mathrm{Mink}}\omega$ (eq. (5.3)).
   - Co-differential operators `codiffEucl1`, `codiffMink1`, `codiffEucl2`, `codiffMink2` and
     Hodge Laplacians `hodgeLaplacianEucl1`, `hodgeLaplacianMink1` (Definitions 2.11–2.12).
2. **Co-differential formulas, Corollary 5.1, real Lorenz gauge, and constant shifts**:
   - Corollary 5.1 (`cor_5_1`, eq. (5.4)): the sum of partial derivatives in Theorem 4.5 is
     $-\frac{1}{2} d^*_{\mathrm{Eucl}}\omega$, and that in Theorem 4.15 is
     $-\frac{1}{2} d^*_{\mathrm{Mink}}\omega$ (printed as $+\frac{1}{2} d^*_{\mathrm{Mink}}\omega$
     in the manuscript).
   - Real-variable specialization (lines 922–925):
     $d^*_{\mathrm{Mink}}(\phi\,dx_0 - \mathbf{A}\cdot d\mathbf{x}) =
     -(\partial_{x_0}\phi + \nabla \cdot \mathbf{A})$.
   - Generalized Lorenz gauge (`IsEuclLorenzGauge`, `IsMinkLorenzGauge`: $d^*\omega$ constant)
     and explicit shifts reducing $d^*\omega = k$ to $d^*\omega' = 0$ (lines 926–927).
3. **Unified $d\star F_\omega$ identities & Corollary 5.2 (`omega`, lines 928–947)**:
   - Corrected unified expansions of $d\star_{\mathrm{Eucl}} F_\omega$ and
     $2\,d\star_{\mathrm{Mink}} F_\omega$ in terms of $\nabla^2 f_j, \Box f_j$, and
     $\partial d^*\omega$.
   - Corollary 5.2 (`cor_5_2_eucl`, `cor_5_2_mink`): for a vacuum Maxwell solution $\omega$,
     (a) Lorenz gauge, (b) harmonic / wavelike potential, and (c) HL-harmonic ($\Delta\omega = 0$)
     are pairwise equivalent.
-/

namespace Papers.arxiv_2101_09534

open ContinuousAlternatingMap

@[expose] public section

/-! ### 1. Minkowski Hodge Star on 1- and 4-Forms, Co-Differentials, and Hodge Laplacians -/

section CodifferentialAndLaplacian

/-- Minkowski Hodge star $\star_{\mathrm{Mink}} : \Omega^1(\mathbb{C}^2) \to \Omega^3(\mathbb{C}^2)$
(eq. (5.2)):
$\star(dz_1) = \frac{1}{2} dz_2\wedge d\bar{z}_1\wedge d\bar{z}_2$,
$\star(dz_2) = \frac{1}{2} dz_1\wedge dz_2\wedge d\bar{z}_1$,
$\star(d\bar{z}_1) = \frac{1}{2} dz_1\wedge dz_2\wedge d\bar{z}_2$,
$\star(d\bar{z}_2) = \frac{1}{2} dz_1\wedge d\bar{z}_1\wedge d\bar{z}_2$. -/
noncomputable def hodgeMink1 (ω : FormC2 1) : FormC2 3 :=
  let a₁ := (ω ![ez1] - Complex.I * ω ![Complex.I • ez1]) / 2
  let a₂ := (ω ![ez2] - Complex.I * ω ![Complex.I • ez2]) / 2
  let b₁ := (ω ![ez1] + Complex.I * ω ![Complex.I • ez1]) / 2
  let b₂ := (ω ![ez2] + Complex.I * ω ![Complex.I • ez2]) / 2
  ((1 / 2 : ℂ) * a₁) • dz2_dzBar1_dzBar2 + ((1 / 2 : ℂ) * a₂) • dz1_dz2_dzBar1 +
  ((1 / 2 : ℂ) * b₁) • dz1_dz2_dzBar2 + ((1 / 2 : ℂ) * b₂) • dz1_dzBar1_dzBar2

theorem hodgeMink1_basis (a₁ a₂ b₁ b₂ : ℂ) :
    hodgeMink1 (a₁ • dz1Form + a₂ • dz2Form + b₁ • dzBar1Form + b₂ • dzBar2Form) =
      ((1 / 2 : ℂ) * a₁) • dz2_dzBar1_dzBar2 + ((1 / 2 : ℂ) * a₂) • dz1_dz2_dzBar1 +
      ((1 / 2 : ℂ) * b₁) • dz1_dz2_dzBar2 + ((1 / 2 : ℂ) * b₂) • dz1_dzBar1_dzBar2 := by
  dsimp only [hodgeMink1]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    dz1Form_apply, dz2Form_apply, dzBar1Form_apply, dzBar2Form_apply, smul_eq_mul,
    z1_def, z2_def, ez1_def, ez2_def, c2Pt_def,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    WithLp.ofLp_smul, Pi.smul_apply, mul_one, mul_zero, star_one, star_zero,
    Complex.star_def, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring_nf

/-- **Equation (5.2)**: Minkowski Hodge dual of $\omega = f_1\,dz_1 + f_2\,dz_2 +
f_{\bar{1}}\,d\bar{z}_1 + f_{\bar{2}}\,d\bar{z}_2$. -/
theorem hodgeMink1_complexPotentialForm (f₁ f₂ fb₁ fb₂ : C2 → ℂ) (z : C2) :
    hodgeMink1 (complexPotentialForm f₁ f₂ fb₁ fb₂ z) =
      ((1 / 2 : ℂ) * f₁ z) • dz2_dzBar1_dzBar2 +
      ((1 / 2 : ℂ) * f₂ z) • dz1_dz2_dzBar1 +
      ((1 / 2 : ℂ) * fb₁ z) • dz1_dz2_dzBar2 +
      ((1 / 2 : ℂ) * fb₂ z) • dz1_dzBar1_dzBar2 := by
  rw [complexPotentialForm_def, hodgeMink1_basis]

/-- Minkowski Hodge star $\star_{\mathrm{Mink}} : \Omega^4(\mathbb{C}^2) \to
\Omega^0(\mathbb{C}^2)$ satisfying $\star_{\mathrm{Mink}}(dx_0\wedge dx_1\wedge dx_2\wedge dx_3)
= -1$ and $\star_{\mathrm{Mink}}(dz_1\wedge dz_2\wedge d\bar{z}_1\wedge d\bar{z}_2) = -4$
(line 915). -/
def hodgeMink4 (ω : FormC2 4) : ℂ :=
  -ω ![ez1, Complex.I • ez1, ez2, Complex.I • ez2]

private lemma wedge1_four_apply (η₁ η₂ η₃ η₄ : FormC2 1) (u₀ u₁ u₂ u₃ : C2) :
    wedge1 η₁ (wedge1 η₂ (wedge1 η₃ η₄)) ![u₀, u₁, u₂, u₃] =
      η₁ ![u₀] * wedge1 η₂ (wedge1 η₃ η₄) ![u₁, u₂, u₃] -
      η₁ ![u₁] * wedge1 η₂ (wedge1 η₃ η₄) ![u₀, u₂, u₃] +
      η₁ ![u₂] * wedge1 η₂ (wedge1 η₃ η₄) ![u₀, u₁, u₃] -
      η₁ ![u₃] * wedge1 η₂ (wedge1 η₃ η₄) ![u₀, u₁, u₂] := by
  rw [wedge1_apply, Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul,
    Fin.val_two, neg_one_sq]
  have h0 : Fin.removeNth (0 : Fin 4) ![u₀, u₁, u₂, u₃] = ![u₁, u₂, u₃] := by
    ext i; fin_cases i <;> rfl
  have h1 : Fin.removeNth (1 : Fin 4) ![u₀, u₁, u₂, u₃] = ![u₀, u₂, u₃] := by
    ext i; fin_cases i <;> rfl
  have h2 : Fin.removeNth (2 : Fin 4) ![u₀, u₁, u₂, u₃] = ![u₀, u₁, u₃] := by
    ext i; fin_cases i <;> rfl
  have h3 : Fin.removeNth (3 : Fin 4) ![u₀, u₁, u₂, u₃] = ![u₀, u₁, u₂] := by
    ext i; fin_cases i <;> rfl
  have hv0 : (![u₀, u₁, u₂, u₃] : Fin 4 → C2) 0 = u₀ := rfl
  have hv1 : (![u₀, u₁, u₂, u₃] : Fin 4 → C2) 1 = u₁ := rfl
  have hv2 : (![u₀, u₁, u₂, u₃] : Fin 4 → C2) 2 = u₂ := rfl
  have hv3 : (![u₀, u₁, u₂, u₃] : Fin 4 → C2) 3 = u₃ := rfl
  have hfin3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have hp3 : (-1 : ℂ) ^ (3 : ℕ) = -1 := by norm_num
  rw [h0, h1, h2, h3, hv0, hv1, hv2, hv3, hfin3, hp3]
  ring

/-- **Line 915**: $\star_{\mathrm{Mink}}(dx_0\wedge dx_1\wedge dx_2\wedge dx_3) = -1$. -/
theorem hodgeMink4_dx0123 :
    hodgeMink4 (wedge1 dx0Form (wedge1 dx1Form (wedge1 dx2Form dx3Form))) = -1 := by
  dsimp only [hodgeMink4]
  rw [wedge1_four_apply, wedge1_three_apply, wedge1_three_apply,
    wedge1_three_apply, wedge1_three_apply]
  simp [dx0Form_apply, dx1Form_apply, dx2Form_apply, dx3Form_apply,
    z1_smul_complex, z2_smul_complex, z1_ez1, z1_ez2, z2_ez1, z2_ez2]

private lemma hodgeEucl4_dz12b1b2 : hodgeEucl4 dz1_dz2_dzBar1_dzBar2 = 4 := by
  rw [hodgeEucl4_apply, dz1_dz2_dzBar1_dzBar2_def, dz2_dzBar1_dzBar2_def, dzBar1_dzBar2_def,
    wedge1_four_apply, wedge1_three_apply, wedge1_three_apply,
    wedge1_three_apply, wedge1_three_apply]
  simp only [dz1Form_apply, dz2Form_apply, dzBar1Form_apply, dzBar2Form_apply,
    Matrix.cons_val_zero, z1_smul_complex, z2_smul_complex,
    z1_ez1, z1_ez2, z2_ez1, z2_ez2, mul_one, mul_zero,
    star_one, star_zero, Complex.star_def, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  norm_num

private lemma hodgeMink4_dz12b1b2 : hodgeMink4 dz1_dz2_dzBar1_dzBar2 = -4 := by
  have h : hodgeMink4 dz1_dz2_dzBar1_dzBar2 = -hodgeEucl4 dz1_dz2_dzBar1_dzBar2 := rfl
  rw [h, hodgeEucl4_dz12b1b2]

/-- **Definition 2.11 (eq. (2.5))**: Euclidean co-differential $d^*_{\mathrm{Eucl}} :
$\Omega^1(\mathbb{C}^2) \to \Omega^0(\mathbb{C}^2)$, $d^*_{\mathrm{Eucl}}\omega =
-\star_{\mathrm{Eucl}} d\star_{\mathrm{Eucl}}\omega$. -/
noncomputable def codiffEucl1 (ω : FormFieldC2 1) (z : C2) : ℂ :=
  -hodgeEucl4 (extDeriv (fun y ↦ hodgeEucl1 (ω y)) z)

/-- **Equation (5.1)**: Minkowski co-differential $d^*_{\mathrm{Mink}} :
$\Omega^1(\mathbb{C}^2) \to \Omega^0(\mathbb{C}^2)$, $d^*_{\mathrm{Mink}}\omega =
\star_{\mathrm{Mink}} d\star_{\mathrm{Mink}}\omega$. -/
noncomputable def codiffMink1 (ω : FormFieldC2 1) (z : C2) : ℂ :=
  hodgeMink4 (extDeriv (fun y ↦ hodgeMink1 (ω y)) z)

/-- **Definition 2.11 (eq. (2.5))**: Euclidean co-differential on $2$-forms,
$d^*_{\mathrm{Eucl}} F = -\star_{\mathrm{Eucl}} d\star_{\mathrm{Eucl}} F$. -/
noncomputable def codiffEucl2 (F : FormFieldC2 2) (z : C2) : FormC2 1 :=
  -hodgeEucl3 (extDeriv (fun y ↦ hodgeEucl2 (F y)) z)

/-- Minkowski co-differential on $2$-forms,
$d^*_{\mathrm{Mink}} F = \star_{\mathrm{Mink}} d\star_{\mathrm{Mink}} F$. -/
noncomputable def codiffMink2 (F : FormFieldC2 2) (z : C2) : FormC2 1 :=
  hodgeMink3 (extDeriv (fun y ↦ hodgeMink2 (F y)) z)

/-- **Definition 2.12 (eq. (2.6))**: Euclidean Hodge Laplacian on $1$-forms,
$\Delta_{\mathrm{Eucl}}\omega = (d d^*_{\mathrm{Eucl}} + d^*_{\mathrm{Eucl}} d)\omega$. -/
noncomputable def hodgeLaplacianEucl1 (ω : FormFieldC2 1) (z : C2) : FormC2 1 :=
  extDeriv (fun y ↦ constZeroForm (codiffEucl1 ω y)) z + codiffEucl2 (extDeriv ω) z

/-- **Definition 2.12 (eq. (2.6))**: Minkowski Hodge Laplacian on $1$-forms,
$\Delta_{\mathrm{Mink}}\omega = (d d^*_{\mathrm{Mink}} + d^*_{\mathrm{Mink}} d)\omega$. -/
noncomputable def hodgeLaplacianMink1 (ω : FormFieldC2 1) (z : C2) : FormC2 1 :=
  extDeriv (fun y ↦ constZeroForm (codiffMink1 ω y)) z + codiffMink2 (extDeriv ω) z

/-- **Definition 2.12**: A $1$-form $\omega$ is **Euclidean HL-harmonic** if
$\Delta_{\mathrm{Eucl}}\omega = 0$ everywhere. -/
def IsEuclHLHarmonic1 (ω : FormFieldC2 1) : Prop :=
  ∀ z : C2, hodgeLaplacianEucl1 ω z = 0

/-- **Definition 2.12**: A $1$-form $\omega$ is **Minkowski HL-harmonic** if
$\Delta_{\mathrm{Mink}}\omega = 0$ everywhere. -/
def IsMinkHLHarmonic1 (ω : FormFieldC2 1) : Prop :=
  ∀ z : C2, hodgeLaplacianMink1 ω z = 0

/-- **Section 5 (line 926)**: A $1$-form $\omega$ satisfies the **Euclidean Lorenz gauge
condition** if $d^*_{\mathrm{Eucl}}\omega$ is constant on $\mathbb{C}^2$. -/
def IsEuclLorenzGauge (ω : FormFieldC2 1) : Prop :=
  ∃ c : ℂ, ∀ z : C2, codiffEucl1 ω z = c

/-- **Section 5 (line 926)**: A $1$-form $\omega$ satisfies the **Minkowski Lorenz gauge
condition** if $d^*_{\mathrm{Mink}}\omega$ is constant on $\mathbb{C}^2$. -/
def IsMinkLorenzGauge (ω : FormFieldC2 1) : Prop :=
  ∃ c : ℂ, ∀ z : C2, codiffMink1 ω z = c

end CodifferentialAndLaplacian

/-! ### 2. Co-Differential Identities, Corollary 5.1, and Constant Shifts (Eqs. (5.3)–(5.4)) -/

section LorenzGaugeIdentities

private lemma wedge1_self_right {k : ℕ} (η ξ : FormC2 1) (β : FormC2 k) :
    wedge1 η (wedge1 ξ (wedge1 η β)) = 0 := by
  rw [wedge1_wedge1_swap η ξ (wedge1 η β), wedge1_self, wedge1_zero_right, neg_zero]

private lemma wedge1_neg_right {k : ℕ} (η : FormC2 1) (β : FormC2 k) :
    wedge1 η (-β) = -wedge1 η β := by
  ext v
  simp only [wedge1_apply, ContinuousAlternatingMap.neg_apply, mul_neg, Finset.sum_neg_distrib]

private lemma wedge1_self_right_one (η ξ : FormC2 1) :
    wedge1 η (wedge1 ξ η) = 0 := by
  rw [wedge1_swap_one ξ η, wedge1_neg_right, wedge1_self, neg_zero]

private theorem wedge1_dz1_dz2b1b2 :
    wedge1 dz1Form dz2_dzBar1_dzBar2 = dz1_dz2_dzBar1_dzBar2 := rfl
private theorem wedge1_dz2_dz2b1b2 :
    wedge1 dz2Form dz2_dzBar1_dzBar2 = 0 := wedge1_self _ _
private theorem wedge1_dzb1_dz2b1b2 :
    wedge1 dzBar1Form dz2_dzBar1_dzBar2 = 0 := wedge1_self_right _ _ _
private theorem wedge1_dzb2_dz2b1b2 :
    wedge1 dzBar2Form dz2_dzBar1_dzBar2 = 0 := by
  rw [dz2_dzBar1_dzBar2_def, wedge1_wedge1_swap dzBar2Form dz2Form dzBar1_dzBar2,
    dzBar1_dzBar2_def, wedge1_self_right_one, wedge1_zero_right, neg_zero]
private theorem wedge1_dz1_dz12b1 :
    wedge1 dz1Form dz1_dz2_dzBar1 = 0 := wedge1_self _ _
private theorem wedge1_dz2_dz12b1 :
    wedge1 dz2Form dz1_dz2_dzBar1 = 0 := wedge1_self_right _ _ _
private theorem wedge1_dzb1_dz12b1 :
    wedge1 dzBar1Form dz1_dz2_dzBar1 = 0 := by
  rw [dz1_dz2_dzBar1_def, wedge1_wedge1_swap dzBar1Form dz1Form dz2_dzBar1,
    dz2_dzBar1_def, wedge1_self_right_one, wedge1_zero_right, neg_zero]
private theorem wedge1_dzb2_dz12b1 :
    wedge1 dzBar2Form dz1_dz2_dzBar1 = -dz1_dz2_dzBar1_dzBar2 := by
  rw [dz1_dz2_dzBar1_def, wedge1_wedge1_swap dzBar2Form dz1Form dz2_dzBar1,
    dz2_dzBar1_def, wedge1_wedge1_swap dzBar2Form dz2Form dzBar1Form,
    wedge1_swap_one dzBar2Form dzBar1Form]
  simp only [wedge1_neg_right, neg_neg]
  rfl
private theorem wedge1_dz1_dz12b2 :
    wedge1 dz1Form dz1_dz2_dzBar2 = 0 := wedge1_self _ _
private theorem wedge1_dz2_dz12b2 :
    wedge1 dz2Form dz1_dz2_dzBar2 = 0 := wedge1_self_right _ _ _
private theorem wedge1_dzb1_dz12b2 :
    wedge1 dzBar1Form dz1_dz2_dzBar2 = dz1_dz2_dzBar1_dzBar2 := by
  rw [dz1_dz2_dzBar2_def, wedge1_wedge1_swap dzBar1Form dz1Form dz2_dzBar2,
    dz2_dzBar2_def, wedge1_wedge1_swap dzBar1Form dz2Form dzBar2Form]
  simp only [wedge1_neg_right, neg_neg]
  rfl
private theorem wedge1_dzb2_dz12b2 :
    wedge1 dzBar2Form dz1_dz2_dzBar2 = 0 := by
  rw [dz1_dz2_dzBar2_def, wedge1_wedge1_swap dzBar2Form dz1Form dz2_dzBar2,
    dz2_dzBar2_def, wedge1_self_right_one, wedge1_zero_right, neg_zero]
private theorem wedge1_dz1_dz1b1b2 :
    wedge1 dz1Form dz1_dzBar1_dzBar2 = 0 := wedge1_self _ _
private theorem wedge1_dz2_dz1b1b2 :
    wedge1 dz2Form dz1_dzBar1_dzBar2 = -dz1_dz2_dzBar1_dzBar2 := by
  rw [dz1_dzBar1_dzBar2_def, wedge1_wedge1_swap dz2Form dz1Form dzBar1_dzBar2]
  rfl
private theorem wedge1_dzb1_dz1b1b2 :
    wedge1 dzBar1Form dz1_dzBar1_dzBar2 = 0 := wedge1_self_right _ _ _
private theorem wedge1_dzb2_dz1b1b2 :
    wedge1 dzBar2Form dz1_dzBar1_dzBar2 = 0 := by
  rw [dz1_dzBar1_dzBar2_def, wedge1_wedge1_swap dzBar2Form dz1Form dzBar1_dzBar2,
    dzBar1_dzBar2_def, wedge1_self_right_one, wedge1_zero_right, neg_zero]

private theorem extDeriv_basis3Form_smul {g : C2 → ℂ} {z : C2} (hg : DifferentiableAt ℝ g z)
    (α : FormC2 3) :
    extDeriv (fun y ↦ g y • α) z =
      del1 g z • wedge1 dz1Form α + del2 g z • wedge1 dz2Form α +
      delBar1 g z • wedge1 dzBar1Form α + delBar2 g z • wedge1 dzBar2Form α :=
  extDeriv_complex_smul_const hg α

/-- Euclidean co-differential of $\omega = f_1\,dz_1 + f_2\,dz_2 + f_{\bar{1}}\,d\bar{z}_1 +
f_{\bar{2}}\,d\bar{z}_2$ (lines 894–897):
$d^*_{\mathrm{Eucl}}\omega =
-2(\bar{\partial}_1 f_1 + \bar{\partial}_2 f_2 + \partial_1 f_{\bar{1}} + \partial_2 f_{\bar{2}})$.
-/
theorem codiffEucl1_complexPotentialForm {f₁ f₂ fb₁ fb₂ : C2 → ℂ} {z : C2}
    (hf₁ : DifferentiableAt ℝ f₁ z) (hf₂ : DifferentiableAt ℝ f₂ z)
    (hfb₁ : DifferentiableAt ℝ fb₁ z) (hfb₂ : DifferentiableAt ℝ fb₂ z) :
    codiffEucl1 (complexPotentialForm f₁ f₂ fb₁ fb₂) z =
      -2 * (delBar1 f₁ z + delBar2 f₂ z + del1 fb₁ z + del2 fb₂ z) := by
  have hstar : (fun y ↦ hodgeEucl1 (complexPotentialForm f₁ f₂ fb₁ fb₂ y)) =
      (((fun y ↦ ((1 / 2 : ℂ) * f₁ y) • dz1_dz2_dzBar2) +
        (fun y ↦ (-(1 / 2 : ℂ) * f₂ y) • dz1_dz2_dzBar1)) +
        (fun y ↦ ((1 / 2 : ℂ) * fb₁ y) • dz2_dzBar1_dzBar2)) +
        (fun y ↦ (-(1 / 2 : ℂ) * fb₂ y) • dz1_dzBar1_dzBar2) := by
    ext y v
    rw [complexPotentialForm_def, hodgeEucl1_basis]
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring
  have d1 : DifferentiableAt ℝ (fun y ↦ ((1 / 2 : ℂ) * f₁ y) • dz1_dz2_dzBar2) z :=
    (hf₁.const_mul (1 / 2 : ℂ)).smul_const dz1_dz2_dzBar2
  have d2 : DifferentiableAt ℝ (fun y ↦ (-(1 / 2 : ℂ) * f₂ y) • dz1_dz2_dzBar1) z :=
    (hf₂.const_mul (-(1 / 2 : ℂ))).smul_const dz1_dz2_dzBar1
  have db1 : DifferentiableAt ℝ (fun y ↦ ((1 / 2 : ℂ) * fb₁ y) • dz2_dzBar1_dzBar2) z :=
    (hfb₁.const_mul (1 / 2 : ℂ)).smul_const dz2_dzBar1_dzBar2
  have db2 : DifferentiableAt ℝ (fun y ↦ (-(1 / 2 : ℂ) * fb₂ y) • dz1_dzBar1_dzBar2) z :=
    (hfb₂.const_mul (-(1 / 2 : ℂ))).smul_const dz1_dzBar1_dzBar2
  have hd_star : extDeriv (fun y ↦ hodgeEucl1 (complexPotentialForm f₁ f₂ fb₁ fb₂ y)) z =
      ((1 / 2 : ℂ) * (delBar1 f₁ z + delBar2 f₂ z + del1 fb₁ z + del2 fb₂ z)) •
        dz1_dz2_dzBar1_dzBar2 := by
    rw [hstar, extDeriv_add ((d1.add d2).add db1) db2,
      extDeriv_add (d1.add d2) db1, extDeriv_add d1 d2,
      extDeriv_basis3Form_smul (hf₁.const_mul (1 / 2 : ℂ)),
      extDeriv_basis3Form_smul (hf₂.const_mul (-(1 / 2 : ℂ))),
      extDeriv_basis3Form_smul (hfb₁.const_mul (1 / 2 : ℂ)),
      extDeriv_basis3Form_smul (hfb₂.const_mul (-(1 / 2 : ℂ)))]
    simp only [wedge1_dz1_dz12b2, wedge1_dz2_dz12b2, wedge1_dzb1_dz12b2, wedge1_dzb2_dz12b2,
      wedge1_dz1_dz12b1, wedge1_dz2_dz12b1, wedge1_dzb1_dz12b1, wedge1_dzb2_dz12b1,
      wedge1_dz1_dz2b1b2, wedge1_dz2_dz2b1b2, wedge1_dzb1_dz2b1b2, wedge1_dzb2_dz2b1b2,
      wedge1_dz1_dz1b1b2, wedge1_dz2_dz1b1b2, wedge1_dzb1_dz1b1b2, wedge1_dzb2_dz1b1b2,
      del1_const_smul (1 / 2 : ℂ) hfb₁, del2_const_smul (-(1 / 2 : ℂ)) hfb₂,
      delBar1_const_smul (1 / 2 : ℂ) hf₁, delBar2_const_smul (-(1 / 2 : ℂ)) hf₂,
      smul_zero, smul_neg, add_zero, zero_add]
    module
  dsimp only [codiffEucl1]
  rw [hd_star]
  have hlin : hodgeEucl4
      (((1 / 2 : ℂ) * (delBar1 f₁ z + delBar2 f₂ z + del1 fb₁ z + del2 fb₂ z)) •
        dz1_dz2_dzBar1_dzBar2) =
      ((1 / 2 : ℂ) * (delBar1 f₁ z + delBar2 f₂ z + del1 fb₁ z + del2 fb₂ z)) *
        hodgeEucl4 dz1_dz2_dzBar1_dzBar2 := by
    simp [hodgeEucl4_apply]
  rw [hlin, hodgeEucl4_dz12b1b2]
  ring

/-- **Equation (5.3)** and **Equation (5.4)** (with Eq. (5.1) and line 924): Exterior
derivative of $\star_{\mathrm{Mink}}\omega$ and Minkowski co-differential of
$\omega = f_1\,dz_1 + f_2\,dz_2 + f_{\bar{1}}\,d\bar{z}_1 + f_{\bar{2}}\,d\bar{z}_2$:
$d\star_{\mathrm{Mink}}\omega = \frac{1}{2}(\partial_1 f_1 - \bar{\partial}_2 f_2 +
\bar{\partial}_1 f_{\bar{1}} - \partial_2 f_{\bar{2}})\,dz_1\wedge dz_2\wedge d\bar{z}_1\wedge
d\bar{z}_2$ and
$d^*_{\mathrm{Mink}}\omega = \star_{\mathrm{Mink}} d\star_{\mathrm{Mink}}\omega =
-2(\partial_1 f_1 - \bar{\partial}_2 f_2 + \bar{\partial}_1 f_{\bar{1}} - \partial_2 f_{\bar{2}})$.
-/
theorem extDeriv_hodgeMink1_complexPotentialForm {f₁ f₂ fb₁ fb₂ : C2 → ℂ} {z : C2}
    (hf₁ : DifferentiableAt ℝ f₁ z) (hf₂ : DifferentiableAt ℝ f₂ z)
    (hfb₁ : DifferentiableAt ℝ fb₁ z) (hfb₂ : DifferentiableAt ℝ fb₂ z) :
    extDeriv (fun y ↦ hodgeMink1 (complexPotentialForm f₁ f₂ fb₁ fb₂ y)) z =
      ((1 / 2 : ℂ) * (del1 f₁ z - delBar2 f₂ z + delBar1 fb₁ z - del2 fb₂ z)) •
        dz1_dz2_dzBar1_dzBar2 := by
  have hstar : (fun y ↦ hodgeMink1 (complexPotentialForm f₁ f₂ fb₁ fb₂ y)) =
      (((fun y ↦ ((1 / 2 : ℂ) * f₁ y) • dz2_dzBar1_dzBar2) +
        (fun y ↦ ((1 / 2 : ℂ) * f₂ y) • dz1_dz2_dzBar1)) +
        (fun y ↦ ((1 / 2 : ℂ) * fb₁ y) • dz1_dz2_dzBar2)) +
        (fun y ↦ ((1 / 2 : ℂ) * fb₂ y) • dz1_dzBar1_dzBar2) := by
    ext y v
    rw [complexPotentialForm_def, hodgeMink1_basis]
    simp [add_assoc]
  have d1 : DifferentiableAt ℝ (fun y ↦ ((1 / 2 : ℂ) * f₁ y) • dz2_dzBar1_dzBar2) z :=
    (hf₁.const_mul (1 / 2 : ℂ)).smul_const dz2_dzBar1_dzBar2
  have d2 : DifferentiableAt ℝ (fun y ↦ ((1 / 2 : ℂ) * f₂ y) • dz1_dz2_dzBar1) z :=
    (hf₂.const_mul (1 / 2 : ℂ)).smul_const dz1_dz2_dzBar1
  have db1 : DifferentiableAt ℝ (fun y ↦ ((1 / 2 : ℂ) * fb₁ y) • dz1_dz2_dzBar2) z :=
    (hfb₁.const_mul (1 / 2 : ℂ)).smul_const dz1_dz2_dzBar2
  have db2 : DifferentiableAt ℝ (fun y ↦ ((1 / 2 : ℂ) * fb₂ y) • dz1_dzBar1_dzBar2) z :=
    (hfb₂.const_mul (1 / 2 : ℂ)).smul_const dz1_dzBar1_dzBar2
  rw [hstar, extDeriv_add ((d1.add d2).add db1) db2,
    extDeriv_add (d1.add d2) db1, extDeriv_add d1 d2,
    extDeriv_basis3Form_smul (hf₁.const_mul (1 / 2 : ℂ)),
    extDeriv_basis3Form_smul (hf₂.const_mul (1 / 2 : ℂ)),
    extDeriv_basis3Form_smul (hfb₁.const_mul (1 / 2 : ℂ)),
    extDeriv_basis3Form_smul (hfb₂.const_mul (1 / 2 : ℂ))]
  simp only [wedge1_dz1_dz2b1b2, wedge1_dz2_dz2b1b2, wedge1_dzb1_dz2b1b2, wedge1_dzb2_dz2b1b2,
    wedge1_dz1_dz12b1, wedge1_dz2_dz12b1, wedge1_dzb1_dz12b1, wedge1_dzb2_dz12b1,
    wedge1_dz1_dz12b2, wedge1_dz2_dz12b2, wedge1_dzb1_dz12b2, wedge1_dzb2_dz12b2,
    wedge1_dz1_dz1b1b2, wedge1_dz2_dz1b1b2, wedge1_dzb1_dz1b1b2, wedge1_dzb2_dz1b1b2,
    del1_const_smul (1 / 2 : ℂ) hf₁, del2_const_smul (1 / 2 : ℂ) hfb₂,
    delBar1_const_smul (1 / 2 : ℂ) hfb₁, delBar2_const_smul (1 / 2 : ℂ) hf₂,
    smul_zero, smul_neg, add_zero, zero_add]
  module

theorem codiffMink1_complexPotentialForm {f₁ f₂ fb₁ fb₂ : C2 → ℂ} {z : C2}
    (hf₁ : DifferentiableAt ℝ f₁ z) (hf₂ : DifferentiableAt ℝ f₂ z)
    (hfb₁ : DifferentiableAt ℝ fb₁ z) (hfb₂ : DifferentiableAt ℝ fb₂ z) :
    codiffMink1 (complexPotentialForm f₁ f₂ fb₁ fb₂) z =
      -2 * (del1 f₁ z - delBar2 f₂ z + delBar1 fb₁ z - del2 fb₂ z) := by
  dsimp only [codiffMink1]
  rw [extDeriv_hodgeMink1_complexPotentialForm hf₁ hf₂ hfb₁ hfb₂]
  have hlin : hodgeMink4
      (((1 / 2 : ℂ) * (del1 f₁ z - delBar2 f₂ z + delBar1 fb₁ z - del2 fb₂ z)) •
        dz1_dz2_dzBar1_dzBar2) =
      ((1 / 2 : ℂ) * (del1 f₁ z - delBar2 f₂ z + delBar1 fb₁ z - del2 fb₂ z)) *
        hodgeMink4 dz1_dz2_dzBar1_dzBar2 := by
    simp [hodgeMink4]
  rw [hlin, hodgeMink4_dz12b1b2]
  ring

/-- **Corollary 5.1 (lines 886–889, 897, 917–924)**: For a differentiable $1$-form $\omega$ as
in (4.1):
1. $\bar{\partial}_1 f_1 + \bar{\partial}_2 f_2 + \partial_1 f_{\bar{1}} +
   \partial_2 f_{\bar{2}} = -\frac{1}{2} d^*_{\mathrm{Eucl}}\omega$.
2. $\partial_1 f_1 - \bar{\partial}_2 f_2 + \bar{\partial}_1 f_{\bar{1}} -
   \partial_2 f_{\bar{2}} = -\frac{1}{2} d^*_{\mathrm{Mink}}\omega$. -/
theorem cor_5_1 {f₁ f₂ fb₁ fb₂ : C2 → ℂ} {z : C2}
    (hf₁ : DifferentiableAt ℝ f₁ z) (hf₂ : DifferentiableAt ℝ f₂ z)
    (hfb₁ : DifferentiableAt ℝ fb₁ z) (hfb₂ : DifferentiableAt ℝ fb₂ z) :
    delBar1 f₁ z + delBar2 f₂ z + del1 fb₁ z + del2 fb₂ z =
      -(1 / 2 : ℂ) * codiffEucl1 (complexPotentialForm f₁ f₂ fb₁ fb₂) z ∧
    del1 f₁ z - delBar2 f₂ z + delBar1 fb₁ z - del2 fb₂ z =
      -(1 / 2 : ℂ) * codiffMink1 (complexPotentialForm f₁ f₂ fb₁ fb₂) z := by
  rw [codiffEucl1_complexPotentialForm hf₁ hf₂ hfb₁ hfb₂,
    codiffMink1_complexPotentialForm hf₁ hf₂ hfb₁ hfb₂]
  refine ⟨by ring, by ring⟩

/-- **Lines 922–925**: When $\omega = \phi\,dx_0 - A_1\,dx_1 - A_2\,dx_2 - A_3\,dx_3$,
$d^*_{\mathrm{Mink}}\omega = -(\partial_{x_0}\phi + \partial_{x_1} A_1 +
\partial_{x_2} A_2 + \partial_{x_3} A_3)$. -/
theorem codiffMink1_potentialOneForm {φ : C2 → ℂ} {A : C2 → Vec3C} {z : C2}
    (hφ : DifferentiableAt ℝ φ z) (hA : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ A y i) z) :
    codiffMink1 (potentialOneForm φ A) z = -(dx0Op φ z + div3 A z) := by
  let f₁ : C2 → ℂ := ((2 : ℂ)⁻¹) • (φ + Complex.I • (fun y ↦ A y 0))
  let fb₁ : C2 → ℂ := ((2 : ℂ)⁻¹) • (φ - Complex.I • (fun y ↦ A y 0))
  let f₂ : C2 → ℂ := ((2 : ℂ)⁻¹) • (-(fun y ↦ A y 1) + Complex.I • (fun y ↦ A y 2))
  let fb₂ : C2 → ℂ := ((2 : ℂ)⁻¹) • (-(fun y ↦ A y 1) - Complex.I • (fun y ↦ A y 2))
  have hpot : potentialOneForm φ A = complexPotentialForm f₁ f₂ fb₁ fb₂ := by
    ext y v
    simp only [potentialOneForm_def, complexPotentialForm_def, f₁, fb₁, f₂, fb₂,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
      dz1Form_def, dz2Form_def, dzBar1Form_def, dzBar2Form_def,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have df1 : DifferentiableAt ℝ f₁ z :=
    (hφ.add ((hA 0).const_smul Complex.I)).const_smul ((2 : ℂ)⁻¹)
  have dfb1 : DifferentiableAt ℝ fb₁ z :=
    (hφ.sub ((hA 0).const_smul Complex.I)).const_smul ((2 : ℂ)⁻¹)
  have df2 : DifferentiableAt ℝ f₂ z :=
    ((hA 1).neg.add ((hA 2).const_smul Complex.I)).const_smul ((2 : ℂ)⁻¹)
  have dfb2 : DifferentiableAt ℝ fb₂ z :=
    ((hA 1).neg.sub ((hA 2).const_smul Complex.I)).const_smul ((2 : ℂ)⁻¹)
  rw [hpot, codiffMink1_complexPotentialForm df1 df2 dfb1 dfb2]
  have hd1 : del1 f₁ z = (dx0Op φ z + Complex.I * dx0Op (fun y ↦ A y 0) z -
      Complex.I * dx1Op φ z + dx1Op (fun y ↦ A y 0) z) / 4 := by
    rw [del1_eq]
    have h0 : dx0Op f₁ z = (dx0Op φ z + Complex.I * dx0Op (fun y ↦ A y 0) z) / 2 := by
      simp only [dx0Op_apply, f₁]
      rw [fderiv_const_smul (hφ.add ((hA 0).const_smul Complex.I)) ((2 : ℂ)⁻¹),
        _root_.smul_apply, fderiv_add hφ ((hA 0).const_smul Complex.I), _root_.add_apply,
        fderiv_const_smul (hA 0) Complex.I, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    have h1 : dx1Op f₁ z = (dx1Op φ z + Complex.I * dx1Op (fun y ↦ A y 0) z) / 2 := by
      simp only [dx1Op_apply, f₁]
      rw [fderiv_const_smul (hφ.add ((hA 0).const_smul Complex.I)) ((2 : ℂ)⁻¹),
        _root_.smul_apply, fderiv_add hφ ((hA 0).const_smul Complex.I), _root_.add_apply,
        fderiv_const_smul (hA 0) Complex.I, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [h0, h1]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hdb1 : delBar1 fb₁ z = (dx0Op φ z - Complex.I * dx0Op (fun y ↦ A y 0) z +
      Complex.I * dx1Op φ z + dx1Op (fun y ↦ A y 0) z) / 4 := by
    rw [delBar1_eq]
    have h0 : dx0Op fb₁ z = (dx0Op φ z - Complex.I * dx0Op (fun y ↦ A y 0) z) / 2 := by
      simp only [dx0Op_apply, fb₁]
      rw [fderiv_const_smul (hφ.sub ((hA 0).const_smul Complex.I)) ((2 : ℂ)⁻¹),
        _root_.smul_apply, fderiv_sub hφ ((hA 0).const_smul Complex.I), _root_.sub_apply,
        fderiv_const_smul (hA 0) Complex.I, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    have h1 : dx1Op fb₁ z = (dx1Op φ z - Complex.I * dx1Op (fun y ↦ A y 0) z) / 2 := by
      simp only [dx1Op_apply, fb₁]
      rw [fderiv_const_smul (hφ.sub ((hA 0).const_smul Complex.I)) ((2 : ℂ)⁻¹),
        _root_.smul_apply, fderiv_sub hφ ((hA 0).const_smul Complex.I), _root_.sub_apply,
        fderiv_const_smul (hA 0) Complex.I, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [h0, h1]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hdb2_f2 : delBar2 f₂ z = (-dx2Op (fun y ↦ A y 1) z + Complex.I * dx2Op (fun y ↦ A y 2) z -
      Complex.I * dx3Op (fun y ↦ A y 1) z - dx3Op (fun y ↦ A y 2) z) / 4 := by
    rw [delBar2_eq]
    have h2 : dx2Op f₂ z =
        (-dx2Op (fun y ↦ A y 1) z + Complex.I * dx2Op (fun y ↦ A y 2) z) / 2 := by
      simp only [dx2Op_apply, f₂]
      rw [fderiv_const_smul ((hA 1).neg.add ((hA 2).const_smul Complex.I)) ((2 : ℂ)⁻¹),
        _root_.smul_apply, fderiv_add (hA 1).neg ((hA 2).const_smul Complex.I), _root_.add_apply,
        fderiv_neg, _root_.neg_apply,
        fderiv_const_smul (hA 2) Complex.I, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    have h3 : dx3Op f₂ z =
        (-dx3Op (fun y ↦ A y 1) z + Complex.I * dx3Op (fun y ↦ A y 2) z) / 2 := by
      simp only [dx3Op_apply, f₂]
      rw [fderiv_const_smul ((hA 1).neg.add ((hA 2).const_smul Complex.I)) ((2 : ℂ)⁻¹),
        _root_.smul_apply, fderiv_add (hA 1).neg ((hA 2).const_smul Complex.I), _root_.add_apply,
        fderiv_neg, _root_.neg_apply,
        fderiv_const_smul (hA 2) Complex.I, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [h2, h3]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hd2_fb2 : del2 fb₂ z = (-dx2Op (fun y ↦ A y 1) z - Complex.I * dx2Op (fun y ↦ A y 2) z +
      Complex.I * dx3Op (fun y ↦ A y 1) z - dx3Op (fun y ↦ A y 2) z) / 4 := by
    rw [del2_eq]
    have h2 : dx2Op fb₂ z =
        (-dx2Op (fun y ↦ A y 1) z - Complex.I * dx2Op (fun y ↦ A y 2) z) / 2 := by
      simp only [dx2Op_apply, fb₂]
      rw [fderiv_const_smul ((hA 1).neg.sub ((hA 2).const_smul Complex.I)) ((2 : ℂ)⁻¹),
        _root_.smul_apply, fderiv_sub (hA 1).neg ((hA 2).const_smul Complex.I), _root_.sub_apply,
        fderiv_neg, _root_.neg_apply,
        fderiv_const_smul (hA 2) Complex.I, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    have h3 : dx3Op fb₂ z =
        (-dx3Op (fun y ↦ A y 1) z - Complex.I * dx3Op (fun y ↦ A y 2) z) / 2 := by
      simp only [dx3Op_apply, fb₂]
      rw [fderiv_const_smul ((hA 1).neg.sub ((hA 2).const_smul Complex.I)) ((2 : ℂ)⁻¹),
        _root_.smul_apply, fderiv_sub (hA 1).neg ((hA 2).const_smul Complex.I), _root_.sub_apply,
        fderiv_neg, _root_.neg_apply,
        fderiv_const_smul (hA 2) Complex.I, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [h2, h3]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [hd1, hdb1, hdb2_f2, hd2_fb2, div3_def]
  ring

private noncomputable def z1CLM' : C2 →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := z1
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun r u ↦ by simp [z1_def, Complex.real_smul] } : C2 →ₗ[ℝ] ℂ)
    1 (fun u ↦ by rw [one_mul]; exact PiLp.norm_apply_le u 0)

private lemma diff_z1' : Differentiable ℝ z1 := z1CLM'.differentiable
private lemma diff_conj_z1' : Differentiable ℝ (fun z : C2 ↦ star (z1 z)) :=
  Complex.conjCLE.differentiable.comp diff_z1'

private lemma del1_z1' (z : C2) : del1 z1 z = 1 := by
  have hf : fderiv ℝ (fun y ↦ z1 y) z = z1CLM' := z1CLM'.fderiv
  rw [del1_eq, dx0Op_apply, dx1Op_apply, hf]
  change (z1 ez1 - Complex.I * z1 (Complex.I • ez1)) / 2 = 1
  simp [z1_def, ez1_def, c2Pt_def]

private lemma del2_z1' (z : C2) : del2 z1 z = 0 := by
  have hf : fderiv ℝ (fun y ↦ z1 y) z = z1CLM' := z1CLM'.fderiv
  rw [del2_eq, dx2Op_apply, dx3Op_apply, hf]
  change (z1 ez2 - Complex.I * z1 (Complex.I • ez2)) / 2 = 0
  simp [z1_def, ez2_def, c2Pt_def]

private lemma delBar1_z1' (z : C2) : delBar1 z1 z = 0 := by
  have hf : fderiv ℝ (fun y ↦ z1 y) z = z1CLM' := z1CLM'.fderiv
  rw [delBar1_eq, dx0Op_apply, dx1Op_apply, hf]
  change (z1 ez1 + Complex.I * z1 (Complex.I • ez1)) / 2 = 0
  simp [z1_def, ez1_def, c2Pt_def]

private lemma delBar2_z1' (z : C2) : delBar2 z1 z = 0 := by
  have hf : fderiv ℝ (fun y ↦ z1 y) z = z1CLM' := z1CLM'.fderiv
  rw [delBar2_eq, dx2Op_apply, dx3Op_apply, hf]
  change (z1 ez2 + Complex.I * z1 (Complex.I • ez2)) / 2 = 0
  simp [z1_def, ez2_def, c2Pt_def]

private lemma del1_conj_z1' (z : C2) : del1 (fun y : C2 ↦ star (z1 y)) z = 0 := by
  rw [del1_conj (diff_z1' z), delBar1_z1', star_zero]

private lemma delBar1_conj_z1' (z : C2) : delBar1 (fun y : C2 ↦ star (z1 y)) z = 1 := by
  rw [delBar1_conj (diff_z1' z), del1_z1', star_one]

private lemma del2_conj_z1' (z : C2) : del2 (fun y : C2 ↦ star (z1 y)) z = 0 := by
  rw [del2_conj (diff_z1' z), delBar2_z1', star_zero]

private lemma delBar2_conj_z1' (z : C2) : delBar2 (fun y : C2 ↦ star (z1 y)) z = 0 := by
  rw [delBar2_conj (diff_z1' z), del2_z1', star_zero]

/-- **Lines 926–927** (Euclidean constant shift): If $d^*_{\mathrm{Eucl}}\omega = k$, replacing
$f_1$ by $f_1 + \frac{k}{2}\bar{z}_1$ yields $d^*_{\mathrm{Eucl}}\omega' = 0$. -/
theorem eucl_lorenzGauge_shift_to_zero {f₁ f₂ fb₁ fb₂ : C2 → ℂ} (k : ℂ)
    (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂)
    (hfb₁ : Differentiable ℝ fb₁) (hfb₂ : Differentiable ℝ fb₂)
    (hk : ∀ z : C2, codiffEucl1 (complexPotentialForm f₁ f₂ fb₁ fb₂) z = k) :
    let f₁' : C2 → ℂ := fun z ↦ f₁ z + (k / 2) * star (z1 z)
    ∀ z : C2, codiffEucl1 (complexPotentialForm f₁' f₂ fb₁ fb₂) z = 0 := by
  intro f₁' z
  have hf₁' : Differentiable ℝ f₁' := hf₁.add (diff_conj_z1'.const_mul (k / 2))
  rw [codiffEucl1_complexPotentialForm (hf₁' z) (hf₂ z) (hfb₁ z) (hfb₂ z)]
  have hdb : delBar1 f₁' z = delBar1 f₁ z + k / 2 := by
    dsimp only [f₁']
    rw [delBar1_add (hf₁ z) ((diff_conj_z1' z).const_mul (k / 2)),
      delBar1_const_smul (k / 2) (diff_conj_z1' z), delBar1_conj_z1', mul_one]
  have h0 := hk z
  rw [codiffEucl1_complexPotentialForm (hf₁ z) (hf₂ z) (hfb₁ z) (hfb₂ z)] at h0
  rw [hdb]
  linear_combination h0

/-- **Lines 926–927** (Minkowski constant shift): If $d^*_{\mathrm{Mink}}\omega = k$, replacing
$f_1$ by $f_1 + \frac{k}{2} z_1$ yields $d^*_{\mathrm{Mink}}\omega' = 0$. -/
theorem mink_lorenzGauge_shift_to_zero {f₁ f₂ fb₁ fb₂ : C2 → ℂ} (k : ℂ)
    (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂)
    (hfb₁ : Differentiable ℝ fb₁) (hfb₂ : Differentiable ℝ fb₂)
    (hk : ∀ z : C2, codiffMink1 (complexPotentialForm f₁ f₂ fb₁ fb₂) z = k) :
    let f₁' : C2 → ℂ := fun z ↦ f₁ z + (k / 2) * z1 z
    ∀ z : C2, codiffMink1 (complexPotentialForm f₁' f₂ fb₁ fb₂) z = 0 := by
  intro f₁' z
  have hf₁' : Differentiable ℝ f₁' := hf₁.add (diff_z1'.const_mul (k / 2))
  rw [codiffMink1_complexPotentialForm (hf₁' z) (hf₂ z) (hfb₁ z) (hfb₂ z)]
  have hd : del1 f₁' z = del1 f₁ z + k / 2 := by
    dsimp only [f₁']
    rw [del1_add (hf₁ z) ((diff_z1' z).const_mul (k / 2)),
      del1_const_smul (k / 2) (diff_z1' z), del1_z1', mul_one]
  have h0 := hk z
  rw [codiffMink1_complexPotentialForm (hf₁ z) (hf₂ z) (hfb₁ z) (hfb₂ z)] at h0
  rw [hd]
  linear_combination h0

end LorenzGaugeIdentities

/-! ### 3. Unified $d\star F_\omega$ Identities and Corollary 5.2 (`omega`) -/

section UnifiedAndCorollary52

private theorem differentiableAt_del1' {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (del1 f) z := by
  have hd0 : DifferentiableAt ℝ (dx0Op f) z :=
    ((hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hd1 : DifferentiableAt ℝ (dx1Op f) z :=
    ((hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have heq : del1 f = ((2 : ℂ)⁻¹) • (dx0Op f - Complex.I • dx1Op f) := by
    ext y; simp [del1_eq, div_eq_mul_inv, mul_comm]
  rw [heq]
  exact (hd0.sub (hd1.const_smul Complex.I)).const_smul _

private theorem differentiableAt_del2' {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (del2 f) z := by
  have hd2 : DifferentiableAt ℝ (dx2Op f) z :=
    ((hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hd3 : DifferentiableAt ℝ (dx3Op f) z :=
    ((hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have heq : del2 f = ((2 : ℂ)⁻¹) • (dx2Op f - Complex.I • dx3Op f) := by
    ext y; simp [del2_eq, div_eq_mul_inv, mul_comm]
  rw [heq]
  exact (hd2.sub (hd3.const_smul Complex.I)).const_smul _

private theorem differentiableAt_delBar1' {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (delBar1 f) z := by
  have hd0 : DifferentiableAt ℝ (dx0Op f) z :=
    ((hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hd1 : DifferentiableAt ℝ (dx1Op f) z :=
    ((hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have heq : delBar1 f = ((2 : ℂ)⁻¹) • (dx0Op f + Complex.I • dx1Op f) := by
    ext y; simp [delBar1_eq, div_eq_mul_inv, mul_comm]
  rw [heq]
  exact (hd0.add (hd1.const_smul Complex.I)).const_smul _

private theorem differentiableAt_delBar2' {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (delBar2 f) z := by
  have hd2 : DifferentiableAt ℝ (dx2Op f) z :=
    ((hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hd3 : DifferentiableAt ℝ (dx3Op f) z :=
    ((hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have heq : delBar2 f = ((2 : ℂ)⁻¹) • (dx2Op f + Complex.I • dx3Op f) := by
    ext y; simp [delBar2_eq, div_eq_mul_inv, mul_comm]
  rw [heq]
  exact (hd2.add (hd3.const_smul Complex.I)).const_smul _

private lemma del1_add_fun {g₁ g₂ : C2 → ℂ} {z : C2}
    (h1 : DifferentiableAt ℝ g₁ z) (h2 : DifferentiableAt ℝ g₂ z) :
    del1 (g₁ + g₂) z = del1 g₁ z + del1 g₂ z :=
  del1_add h1 h2

private lemma del2_add_fun {g₁ g₂ : C2 → ℂ} {z : C2}
    (h1 : DifferentiableAt ℝ g₁ z) (h2 : DifferentiableAt ℝ g₂ z) :
    del2 (g₁ + g₂) z = del2 g₁ z + del2 g₂ z :=
  del2_add h1 h2

private lemma delBar1_add_fun {g₁ g₂ : C2 → ℂ} {z : C2}
    (h1 : DifferentiableAt ℝ g₁ z) (h2 : DifferentiableAt ℝ g₂ z) :
    delBar1 (g₁ + g₂) z = delBar1 g₁ z + delBar1 g₂ z :=
  delBar1_add h1 h2

private lemma delBar2_add_fun {g₁ g₂ : C2 → ℂ} {z : C2}
    (h1 : DifferentiableAt ℝ g₁ z) (h2 : DifferentiableAt ℝ g₂ z) :
    delBar2 (g₁ + g₂) z = delBar2 g₁ z + delBar2 g₂ z :=
  delBar2_add h1 h2

private lemma del1_sub_fun {g₁ g₂ : C2 → ℂ} {z : C2}
    (h1 : DifferentiableAt ℝ g₁ z) (h2 : DifferentiableAt ℝ g₂ z) :
    del1 (g₁ - g₂) z = del1 g₁ z - del1 g₂ z :=
  del1_sub h1 h2

private lemma del2_sub_fun {g₁ g₂ : C2 → ℂ} {z : C2}
    (h1 : DifferentiableAt ℝ g₁ z) (h2 : DifferentiableAt ℝ g₂ z) :
    del2 (g₁ - g₂) z = del2 g₁ z - del2 g₂ z :=
  del2_sub h1 h2

private lemma delBar1_sub_fun {g₁ g₂ : C2 → ℂ} {z : C2}
    (h1 : DifferentiableAt ℝ g₁ z) (h2 : DifferentiableAt ℝ g₂ z) :
    delBar1 (g₁ - g₂) z = delBar1 g₁ z - delBar1 g₂ z :=
  delBar1_sub h1 h2

private lemma delBar2_sub_fun {g₁ g₂ : C2 → ℂ} {z : C2}
    (h1 : DifferentiableAt ℝ g₁ z) (h2 : DifferentiableAt ℝ g₂ z) :
    delBar2 (g₁ - g₂) z = delBar2 g₁ z - delBar2 g₂ z :=
  delBar2_sub h1 h2

/-- **Section 5 (lines 930–932, corrected)**: Unified Euclidean expression for
$d\star_{\mathrm{Eucl}} F_\omega$ in terms of $\nabla^2 f_j, \nabla^2 f_{\bar{j}}$ and
$d^*_{\mathrm{Eucl}}\omega$:
$d\star_{\mathrm{Eucl}} F_\omega =
(\frac{1}{2}\nabla^2 f_2 + \frac{1}{2}\partial_2 d^*_{\mathrm{Eucl}}\omega)\,
dz_1\wedge dz_2\wedge d\bar{z}_1 -
(\frac{1}{2}\nabla^2 f_1 + \frac{1}{2}\partial_1 d^*_{\mathrm{Eucl}}\omega)\,
dz_1\wedge dz_2\wedge d\bar{z}_2 +
(\frac{1}{2}\nabla^2 f_{\bar{2}} + \frac{1}{2}\bar{\partial}_2 d^*_{\mathrm{Eucl}}\omega)\,
dz_1\wedge d\bar{z}_1\wedge d\bar{z}_2 -
(\frac{1}{2}\nabla^2 f_{\bar{1}} + \frac{1}{2}\bar{\partial}_1 d^*_{\mathrm{Eucl}}\omega)\,
dz_2\wedge d\bar{z}_1\wedge d\bar{z}_2$. -/
theorem extDeriv_hodgeEucl2_curvatureForm_eq_laplacian_codiff {f₁ f₂ fb₁ fb₂ : C2 → ℂ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hfb₁ : ContDiff ℝ 2 fb₁) (hfb₂ : ContDiff ℝ 2 fb₂) (z : C2) :
    extDeriv (fun y ↦ hodgeEucl2 (curvatureForm f₁ f₂ fb₁ fb₂ y)) z =
      ((1 / 2 : ℂ) * euclLaplacian f₂ z +
        (1 / 2 : ℂ) * del2 (codiffEucl1 (complexPotentialForm f₁ f₂ fb₁ fb₂)) z) •
        dz1_dz2_dzBar1 -
      ((1 / 2 : ℂ) * euclLaplacian f₁ z +
        (1 / 2 : ℂ) * del1 (codiffEucl1 (complexPotentialForm f₁ f₂ fb₁ fb₂)) z) •
        dz1_dz2_dzBar2 +
      ((1 / 2 : ℂ) * euclLaplacian fb₂ z +
        (1 / 2 : ℂ) * delBar2 (codiffEucl1 (complexPotentialForm f₁ f₂ fb₁ fb₂)) z) •
        dz1_dzBar1_dzBar2 -
      ((1 / 2 : ℂ) * euclLaplacian fb₁ z +
        (1 / 2 : ℂ) * delBar1 (codiffEucl1 (complexPotentialForm f₁ f₂ fb₁ fb₂)) z) •
        dz2_dzBar1_dzBar2 := by
  have c1 := hf₁.contDiffAt (x := z)
  have c2 := hf₂.contDiffAt (x := z)
  have cb1 := hfb₁.contDiffAt (x := z)
  have cb2 := hfb₂.contDiffAt (x := z)
  have hcod : codiffEucl1 (complexPotentialForm f₁ f₂ fb₁ fb₂) =
      fun y ↦ -2 * ((delBar1 f₁ + delBar2 f₂ + del1 fb₁ + del2 fb₂) y) :=
    funext fun y ↦ codiffEucl1_complexPotentialForm (hf₁.differentiable two_ne_zero y)
      (hf₂.differentiable two_ne_zero y) (hfb₁.differentiable two_ne_zero y)
      (hfb₂.differentiable two_ne_zero y)
  have d1 := differentiableAt_delBar1' c1
  have d2 := differentiableAt_delBar2' c2
  have d3 := differentiableAt_del1' cb1
  have d4 := differentiableAt_del2' cb2
  have hd1 : del1 (codiffEucl1 (complexPotentialForm f₁ f₂ fb₁ fb₂)) z =
      -2 * (del1 (delBar1 f₁) z + del1 (delBar2 f₂) z +
        del1 (del1 fb₁) z + del1 (del2 fb₂) z) := by
    rw [hcod, del1_const_smul (-2 : ℂ) (((d1.add d2).add d3).add d4),
      del1_add_fun ((d1.add d2).add d3) d4, del1_add_fun (d1.add d2) d3, del1_add_fun d1 d2]
  have hd2 : del2 (codiffEucl1 (complexPotentialForm f₁ f₂ fb₁ fb₂)) z =
      -2 * (del2 (delBar1 f₁) z + del2 (delBar2 f₂) z +
        del2 (del1 fb₁) z + del2 (del2 fb₂) z) := by
    rw [hcod, del2_const_smul (-2 : ℂ) (((d1.add d2).add d3).add d4),
      del2_add_fun ((d1.add d2).add d3) d4, del2_add_fun (d1.add d2) d3, del2_add_fun d1 d2]
  have hdb1 : delBar1 (codiffEucl1 (complexPotentialForm f₁ f₂ fb₁ fb₂)) z =
      -2 * (delBar1 (delBar1 f₁) z + delBar1 (delBar2 f₂) z +
        delBar1 (del1 fb₁) z + delBar1 (del2 fb₂) z) := by
    rw [hcod, delBar1_const_smul (-2 : ℂ) (((d1.add d2).add d3).add d4),
      delBar1_add_fun ((d1.add d2).add d3) d4, delBar1_add_fun (d1.add d2) d3,
      delBar1_add_fun d1 d2]
  have hdb2 : delBar2 (codiffEucl1 (complexPotentialForm f₁ f₂ fb₁ fb₂)) z =
      -2 * (delBar2 (delBar1 f₁) z + delBar2 (delBar2 f₂) z +
        delBar2 (del1 fb₁) z + delBar2 (del2 fb₂) z) := by
    rw [hcod, delBar2_const_smul (-2 : ℂ) (((d1.add d2).add d3).add d4),
      delBar2_add_fun ((d1.add d2).add d3) d4, delBar2_add_fun (d1.add d2) d3,
      delBar2_add_fun d1 d2]
  rw [extDeriv_hodgeEucl2_curvatureForm hf₁ hf₂ hfb₁ hfb₂ z,
    hd1, hd2, hdb1, hdb2,
    euclLaplacian_apply, euclLaplacian_apply, euclLaplacian_apply, euclLaplacian_apply,
    delBar1_delBar2_comm c1, del1_del2_comm cb1, del1_delBar1_comm cb1, del1_delBar1_comm cb2,
    del2_delBar2_comm cb1, del2_delBar2_comm cb2]
  module

/-- **Section 5 (lines 936–937, corrected)**: Unified Minkowski expression for
$2\,d\star_{\mathrm{Mink}} F_\omega$ in terms of $\Box f_j, \Box f_{\bar{j}}$ and
$d^*_{\mathrm{Mink}}\omega$:
$2\,d\star_{\mathrm{Mink}} F_\omega =
(-\Box f_2 - \partial_2 d^*_{\mathrm{Mink}}\omega)\,dz_1\wedge dz_2\wedge d\bar{z}_1 +
(-\Box f_{\bar{1}} - \bar{\partial}_1 d^*_{\mathrm{Mink}}\omega)\,dz_1\wedge dz_2\wedge d\bar{z}_2 +
(-\Box f_{\bar{2}} - \bar{\partial}_2 d^*_{\mathrm{Mink}}\omega)\,dz_1\wedge d\bar{z}_1\wedge
d\bar{z}_2 +
(-\Box f_1 - \partial_1 d^*_{\mathrm{Mink}}\omega)\,dz_2\wedge d\bar{z}_1\wedge d\bar{z}_2$. -/
theorem two_mul_extDeriv_hodgeMink2_curvatureForm_eq_dAlembert_codiff {f₁ f₂ fb₁ fb₂ : C2 → ℂ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hfb₁ : ContDiff ℝ 2 fb₁) (hfb₂ : ContDiff ℝ 2 fb₂) (z : C2) :
    (2 : ℂ) • extDeriv (fun y ↦ hodgeMink2 (curvatureForm f₁ f₂ fb₁ fb₂ y)) z =
      (-dAlembert f₂ z -
        del2 (codiffMink1 (complexPotentialForm f₁ f₂ fb₁ fb₂)) z) •
        dz1_dz2_dzBar1 +
      (-dAlembert fb₁ z -
        delBar1 (codiffMink1 (complexPotentialForm f₁ f₂ fb₁ fb₂)) z) •
        dz1_dz2_dzBar2 +
      (-dAlembert fb₂ z -
        delBar2 (codiffMink1 (complexPotentialForm f₁ f₂ fb₁ fb₂)) z) •
        dz1_dzBar1_dzBar2 +
      (-dAlembert f₁ z -
        del1 (codiffMink1 (complexPotentialForm f₁ f₂ fb₁ fb₂)) z) •
        dz2_dzBar1_dzBar2 := by
  have c1 := hf₁.contDiffAt (x := z)
  have c2 := hf₂.contDiffAt (x := z)
  have cb1 := hfb₁.contDiffAt (x := z)
  have cb2 := hfb₂.contDiffAt (x := z)
  have hcod : codiffMink1 (complexPotentialForm f₁ f₂ fb₁ fb₂) =
      fun y ↦ -2 * ((del1 f₁ - delBar2 f₂ + delBar1 fb₁ - del2 fb₂) y) :=
    funext fun y ↦ codiffMink1_complexPotentialForm (hf₁.differentiable two_ne_zero y)
      (hf₂.differentiable two_ne_zero y) (hfb₁.differentiable two_ne_zero y)
      (hfb₂.differentiable two_ne_zero y)
  have d1 := differentiableAt_del1' c1
  have d2 := differentiableAt_delBar2' c2
  have d3 := differentiableAt_delBar1' cb1
  have d4 := differentiableAt_del2' cb2
  have hd1 : del1 (codiffMink1 (complexPotentialForm f₁ f₂ fb₁ fb₂)) z =
      -2 * (del1 (del1 f₁) z - del1 (delBar2 f₂) z +
        del1 (delBar1 fb₁) z - del1 (del2 fb₂) z) := by
    rw [hcod, del1_const_smul (-2 : ℂ) (((d1.sub d2).add d3).sub d4),
      del1_sub_fun ((d1.sub d2).add d3) d4, del1_add_fun (d1.sub d2) d3, del1_sub_fun d1 d2]
  have hd2 : del2 (codiffMink1 (complexPotentialForm f₁ f₂ fb₁ fb₂)) z =
      -2 * (del2 (del1 f₁) z - del2 (delBar2 f₂) z +
        del2 (delBar1 fb₁) z - del2 (del2 fb₂) z) := by
    rw [hcod, del2_const_smul (-2 : ℂ) (((d1.sub d2).add d3).sub d4),
      del2_sub_fun ((d1.sub d2).add d3) d4, del2_add_fun (d1.sub d2) d3, del2_sub_fun d1 d2]
  have hdb1 : delBar1 (codiffMink1 (complexPotentialForm f₁ f₂ fb₁ fb₂)) z =
      -2 * (delBar1 (del1 f₁) z - delBar1 (delBar2 f₂) z +
        delBar1 (delBar1 fb₁) z - delBar1 (del2 fb₂) z) := by
    rw [hcod, delBar1_const_smul (-2 : ℂ) (((d1.sub d2).add d3).sub d4),
      delBar1_sub_fun ((d1.sub d2).add d3) d4, delBar1_add_fun (d1.sub d2) d3,
      delBar1_sub_fun d1 d2]
  have hdb2 : delBar2 (codiffMink1 (complexPotentialForm f₁ f₂ fb₁ fb₂)) z =
      -2 * (delBar2 (del1 f₁) z - delBar2 (delBar2 f₂) z +
        delBar2 (delBar1 fb₁) z - delBar2 (del2 fb₂) z) := by
    rw [hcod, delBar2_const_smul (-2 : ℂ) (((d1.sub d2).add d3).sub d4),
      delBar2_sub_fun ((d1.sub d2).add d3) d4, delBar2_add_fun (d1.sub d2) d3,
      delBar2_sub_fun d1 d2]
  rw [extDeriv_hodgeMink2_curvatureForm hf₁ hf₂ hfb₁ hfb₂ z,
    hd1, hd2, hdb1, hdb2,
    dAlembert_apply, dAlembert_apply, dAlembert_apply, dAlembert_apply,
    del1_del2_comm c1, del1_delBar1_comm c1, del1_delBar2_comm c1,
    del2_delBar2_comm c2, delBar1_delBar2_comm c2,
    del2_delBar1_comm cb1, delBar1_delBar2_comm cb1,
    del1_del2_comm cb2, del2_delBar1_comm cb2, del2_delBar2_comm cb2]
  module

theorem hodgeEucl3_eq_zero_iff (a₁ a₂ b₁ b₂ : ℂ) :
    hodgeEucl3 (a₁ • dz1_dz2_dzBar1 + a₂ • dz1_dz2_dzBar2 +
      b₁ • dz1_dzBar1_dzBar2 + b₂ • dz2_dzBar1_dzBar2) = 0 ↔
      a₁ = 0 ∧ a₂ = 0 ∧ b₁ = 0 ∧ b₂ = 0 := by
  rw [hodgeEucl3_basis]
  have h0 : (0 : FormC2 1) = (0 : ℂ) • dz1Form + (0 : ℂ) • dz2Form +
      (0 : ℂ) • dzBar1Form + (0 : ℂ) • dzBar2Form := by module
  rw [h0]
  constructor
  · intro h
    obtain ⟨c1, c2, cb1, cb2⟩ := basis_1form_inj h
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (1 / 2 : ℂ) * c2
    · linear_combination -(1 / 2 : ℂ) * c1
    · linear_combination (1 / 2 : ℂ) * cb2
    · linear_combination -(1 / 2 : ℂ) * cb1
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    simp

theorem hodgeMink3_eq_zero_iff (a₁ a₂ b₁ b₂ : ℂ) :
    hodgeMink3 (a₁ • dz1_dz2_dzBar1 + a₂ • dz1_dz2_dzBar2 +
      b₁ • dz1_dzBar1_dzBar2 + b₂ • dz2_dzBar1_dzBar2) = 0 ↔
      a₁ = 0 ∧ a₂ = 0 ∧ b₁ = 0 ∧ b₂ = 0 := by
  rw [hodgeMink3_basis]
  have h0 : (0 : FormC2 1) = (0 : ℂ) • dz1Form + (0 : ℂ) • dz2Form +
      (0 : ℂ) • dzBar1Form + (0 : ℂ) • dzBar2Form := by module
  rw [h0]
  constructor
  · intro h
    obtain ⟨c1, c2, cb1, cb2⟩ := basis_1form_inj h
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (1 / 2 : ℂ) * c2
    · linear_combination (1 / 2 : ℂ) * cb1
    · linear_combination (1 / 2 : ℂ) * cb2
    · linear_combination (1 / 2 : ℂ) * c1
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    simp

/-- **Corollary 5.2 (`omega`, Euclidean metric case, lines 940–947)**: Let
$\omega = f_1\,dz_1 + f_2\,dz_2 + f_{\bar{1}}\,d\bar{z}_1 + f_{\bar{2}}\,d\bar{z}_2$ be a $C^2$
solution to the Maxwell equations in vacuum under the Euclidean metric. Then the following are
equivalent:
1. $\omega$ satisfies the Euclidean Lorenz gauge condition (`IsEuclLorenzGauge ω`);
2. $f_1, f_2, f_{\bar{1}}, f_{\bar{2}}$ are Euclidean harmonic (`IsEuclHarmonic`);
3. $\omega$ is Euclidean HL-harmonic (`IsEuclHLHarmonic1 ω`, i.e., $\Delta_{\mathrm{Eucl}}\omega
   = 0$). -/
theorem cor_5_2_eucl {f₁ f₂ fb₁ fb₂ : C2 → ℂ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hfb₁ : ContDiff ℝ 2 fb₁) (hfb₂ : ContDiff ℝ 2 fb₂)
    (hmax : IsEuclVacuumMaxwell (curvatureForm f₁ f₂ fb₁ fb₂)) :
    (IsEuclLorenzGauge (complexPotentialForm f₁ f₂ fb₁ fb₂) ↔
      (IsEuclHarmonic f₁ ∧ IsEuclHarmonic f₂ ∧ IsEuclHarmonic fb₁ ∧ IsEuclHarmonic fb₂)) ∧
    (IsEuclLorenzGauge (complexPotentialForm f₁ f₂ fb₁ fb₂) ↔
      IsEuclHLHarmonic1 (complexPotentialForm f₁ f₂ fb₁ fb₂)) := by
  let ω := complexPotentialForm f₁ f₂ fb₁ fb₂
  have hcod_eq : codiffEucl1 ω = fun y ↦
      -2 * (delBar1 f₁ y + delBar2 f₂ y + del1 fb₁ y + del2 fb₂ y) :=
    funext fun y ↦ codiffEucl1_complexPotentialForm (hf₁.differentiable two_ne_zero y)
      (hf₂.differentiable two_ne_zero y) (hfb₁.differentiable two_ne_zero y)
      (hfb₂.differentiable two_ne_zero y)
  have hcod_diff : Differentiable ℝ (codiffEucl1 ω) := by
    rw [hcod_eq]
    intro z
    exact (((differentiableAt_delBar1' (hf₁.contDiffAt (x := z))).add
      (differentiableAt_delBar2' (hf₂.contDiffAt (x := z)))).add
      (differentiableAt_del1' (hfb₁.contDiffAt (x := z)))).add
      (differentiableAt_del2' (hfb₂.contDiffAt (x := z))) |>.const_mul (-2)
  have hcurv : extDeriv ω = curvatureForm f₁ f₂ fb₁ fb₂ :=
    funext fun z ↦ extDeriv_complexPotentialForm (hf₁.differentiable two_ne_zero z)
      (hf₂.differentiable two_ne_zero z) (hfb₁.differentiable two_ne_zero z)
      (hfb₂.differentiable two_ne_zero z)
  have hcod2_zero : ∀ z : C2, codiffEucl2 (extDeriv ω) z = 0 := fun z ↦ by
    dsimp only [codiffEucl2]
    rw [hcurv, hmax.2 z, Pi.zero_apply, neg_zero]
  have hlap_eq : ∀ z : C2, hodgeLaplacianEucl1 ω z =
      del1 (codiffEucl1 ω) z • dz1Form + del2 (codiffEucl1 ω) z • dz2Form +
      delBar1 (codiffEucl1 ω) z • dzBar1Form + delBar2 (codiffEucl1 ω) z • dzBar2Form := fun z ↦ by
    dsimp only [hodgeLaplacianEucl1]
    rw [hcod2_zero z, add_zero, extDeriv_zeroForm_eq_del_add_delBar (hcod_diff z),
      delOp0_apply, delBarOp0_apply]
    module
  have h0 : (0 : FormC2 1) = (0 : ℂ) • dz1Form + (0 : ℂ) • dz2Form +
      (0 : ℂ) • dzBar1Form + (0 : ℂ) • dzBar2Form := by module
  have h_ab : IsEuclLorenzGauge ω ↔
      (IsEuclHarmonic f₁ ∧ IsEuclHarmonic f₂ ∧ IsEuclHarmonic fb₁ ∧ IsEuclHarmonic fb₂) := by
    constructor
    · rintro ⟨c, hc⟩
      have hconst : codiffEucl1 ω = fun _ ↦ c := funext hc
      have h3 : ∀ z : C2,
          ((1 / 2 : ℂ) * euclLaplacian f₂ z) • dz1_dz2_dzBar1 +
          (-((1 / 2 : ℂ) * euclLaplacian f₁ z)) • dz1_dz2_dzBar2 +
          ((1 / 2 : ℂ) * euclLaplacian fb₂ z) • dz1_dzBar1_dzBar2 +
          (-((1 / 2 : ℂ) * euclLaplacian fb₁ z)) • dz2_dzBar1_dzBar2 = 0 := by
        intro z
        have hz := hmax.2 z
        rw [extDeriv_hodgeEucl2_curvatureForm_eq_laplacian_codiff hf₁ hf₂ hfb₁ hfb₂ z,
          hconst, del1_const, del2_const, delBar1_const, delBar2_const,
          mul_zero, add_zero, add_zero, add_zero, add_zero] at hz
        have hlin : hodgeEucl3
            (((1 / 2 : ℂ) * euclLaplacian f₂ z) • dz1_dz2_dzBar1 -
              ((1 / 2 : ℂ) * euclLaplacian f₁ z) • dz1_dz2_dzBar2 +
              ((1 / 2 : ℂ) * euclLaplacian fb₂ z) • dz1_dzBar1_dzBar2 -
              ((1 / 2 : ℂ) * euclLaplacian fb₁ z) • dz2_dzBar1_dzBar2) =
            hodgeEucl3
              (((1 / 2 : ℂ) * euclLaplacian f₂ z) • dz1_dz2_dzBar1 +
              (-((1 / 2 : ℂ) * euclLaplacian f₁ z)) • dz1_dz2_dzBar2 +
              ((1 / 2 : ℂ) * euclLaplacian fb₂ z) • dz1_dzBar1_dzBar2 +
              (-((1 / 2 : ℂ) * euclLaplacian fb₁ z)) • dz2_dzBar1_dzBar2) := by
          congr 1; module
        rw [hlin, Pi.zero_apply, hodgeEucl3_eq_zero_iff] at hz
        obtain ⟨c1, c2, cb1, cb2⟩ := hz
        rw [c1, c2, cb1, cb2]
        module
      have h0_3 : hodgeEucl3 0 = 0 := hodgeEucl3_zero
      refine ⟨fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
      · have hz := congr_arg hodgeEucl3 (h3 z)
        rw [h0_3, hodgeEucl3_eq_zero_iff] at hz
        linear_combination -(2 : ℂ) * hz.2.1
      · have hz := congr_arg hodgeEucl3 (h3 z)
        rw [h0_3, hodgeEucl3_eq_zero_iff] at hz
        linear_combination (2 : ℂ) * hz.1
      · have hz := congr_arg hodgeEucl3 (h3 z)
        rw [h0_3, hodgeEucl3_eq_zero_iff] at hz
        linear_combination -(2 : ℂ) * hz.2.2.2
      · have hz := congr_arg hodgeEucl3 (h3 z)
        rw [h0_3, hodgeEucl3_eq_zero_iff] at hz
        linear_combination (2 : ℂ) * hz.2.2.1
    · rintro ⟨hh1, hh2, hhb1, hhb2⟩
      obtain ⟨c, hc⟩ := (thm_4_5 hf₁ hf₂ hfb₁ hfb₂ hh1 hh2 hhb1 hhb2).mp hmax
      refine ⟨-2 * c, fun z ↦ ?_⟩
      rw [hcod_eq]; dsimp only; rw [hc z]
  have h_ac : IsEuclLorenzGauge ω ↔ IsEuclHLHarmonic1 ω := by
    constructor
    · rintro ⟨c, hc⟩ z
      have hconst : codiffEucl1 ω = fun _ ↦ c := funext hc
      rw [hlap_eq z, hconst, del1_const, del2_const, delBar1_const, delBar2_const]
      simp
    · intro hhl
      refine ⟨codiffEucl1 ω 0, fun z ↦ ?_⟩
      refine isConst_of_wirtinger_eq_zero hcod_diff (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
        (fun y ↦ ?_) z
      · have hy := hhl y; rw [hlap_eq y, h0] at hy
        exact (basis_1form_inj hy).1
      · have hy := hhl y; rw [hlap_eq y, h0] at hy
        exact (basis_1form_inj hy).2.2.1
      · have hy := hhl y; rw [hlap_eq y, h0] at hy
        exact (basis_1form_inj hy).2.1
      · have hy := hhl y; rw [hlap_eq y, h0] at hy
        exact (basis_1form_inj hy).2.2.2
  exact ⟨h_ab, h_ac⟩

/-- **Corollary 5.2 (`omega`, Minkowski metric case, lines 940–947)**: Let
$\omega = f_1\,dz_1 + f_2\,dz_2 + f_{\bar{1}}\,d\bar{z}_1 + f_{\bar{2}}\,d\bar{z}_2$ be a $C^2$
solution to the Maxwell equations in vacuum under the Minkowski metric. Then the following are
equivalent:
1. $\omega$ satisfies the Minkowski Lorenz gauge condition (`IsMinkLorenzGauge ω`);
2. $\omega$ is wavelike (`IsWavelikePotential f₁ f₂ fb₁ fb₂`);
3. $\omega$ is Minkowski HL-harmonic (`IsMinkHLHarmonic1 ω`, i.e., $\Delta_{\mathrm{Mink}}\omega
   = 0$). -/
theorem cor_5_2_mink {f₁ f₂ fb₁ fb₂ : C2 → ℂ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hfb₁ : ContDiff ℝ 2 fb₁) (hfb₂ : ContDiff ℝ 2 fb₂)
    (hmax : IsMinkVacuumMaxwell (curvatureForm f₁ f₂ fb₁ fb₂)) :
    (IsMinkLorenzGauge (complexPotentialForm f₁ f₂ fb₁ fb₂) ↔
      IsWavelikePotential f₁ f₂ fb₁ fb₂) ∧
    (IsMinkLorenzGauge (complexPotentialForm f₁ f₂ fb₁ fb₂) ↔
      IsMinkHLHarmonic1 (complexPotentialForm f₁ f₂ fb₁ fb₂)) := by
  let ω := complexPotentialForm f₁ f₂ fb₁ fb₂
  have hcod_eq : codiffMink1 ω = fun y ↦
      -2 * (del1 f₁ y - delBar2 f₂ y + delBar1 fb₁ y - del2 fb₂ y) :=
    funext fun y ↦ codiffMink1_complexPotentialForm (hf₁.differentiable two_ne_zero y)
      (hf₂.differentiable two_ne_zero y) (hfb₁.differentiable two_ne_zero y)
      (hfb₂.differentiable two_ne_zero y)
  have hcod_diff : Differentiable ℝ (codiffMink1 ω) := by
    rw [hcod_eq]
    intro z
    exact (((differentiableAt_del1' (hf₁.contDiffAt (x := z))).sub
      (differentiableAt_delBar2' (hf₂.contDiffAt (x := z)))).add
      (differentiableAt_delBar1' (hfb₁.contDiffAt (x := z)))).sub
      (differentiableAt_del2' (hfb₂.contDiffAt (x := z))) |>.const_mul (-2)
  have hcurv : extDeriv ω = curvatureForm f₁ f₂ fb₁ fb₂ :=
    funext fun z ↦ extDeriv_complexPotentialForm (hf₁.differentiable two_ne_zero z)
      (hf₂.differentiable two_ne_zero z) (hfb₁.differentiable two_ne_zero z)
      (hfb₂.differentiable two_ne_zero z)
  have hcod2_zero : ∀ z : C2, codiffMink2 (extDeriv ω) z = 0 := fun z ↦ by
    dsimp only [codiffMink2]
    rw [hcurv, hmax.2 z, Pi.zero_apply]
  have hlap_eq : ∀ z : C2, hodgeLaplacianMink1 ω z =
      del1 (codiffMink1 ω) z • dz1Form + del2 (codiffMink1 ω) z • dz2Form +
      delBar1 (codiffMink1 ω) z • dzBar1Form + delBar2 (codiffMink1 ω) z • dzBar2Form := fun z ↦ by
    dsimp only [hodgeLaplacianMink1]
    rw [hcod2_zero z, add_zero, extDeriv_zeroForm_eq_del_add_delBar (hcod_diff z),
      delOp0_apply, delBarOp0_apply]
    module
  have h0 : (0 : FormC2 1) = (0 : ℂ) • dz1Form + (0 : ℂ) • dz2Form +
      (0 : ℂ) • dzBar1Form + (0 : ℂ) • dzBar2Form := by module
  have h_ab : IsMinkLorenzGauge ω ↔ IsWavelikePotential f₁ f₂ fb₁ fb₂ := by
    constructor
    · rintro ⟨c, hc⟩
      have hconst : codiffMink1 ω = fun _ ↦ c := funext hc
      have h3 : ∀ z : C2,
          (-dAlembert f₂ z) • dz1_dz2_dzBar1 +
          (-dAlembert fb₁ z) • dz1_dz2_dzBar2 +
          (-dAlembert fb₂ z) • dz1_dzBar1_dzBar2 +
          (-dAlembert f₁ z) • dz2_dzBar1_dzBar2 = 0 := by
        intro z
        have hz : hodgeMink3 ((2 : ℂ) •
            extDeriv (fun y ↦ hodgeMink2 (curvatureForm f₁ f₂ fb₁ fb₂ y)) z) = 0 := by
          have hlin : hodgeMink3 ((2 : ℂ) •
              extDeriv (fun y ↦ hodgeMink2 (curvatureForm f₁ f₂ fb₁ fb₂ y)) z) =
              (2 : ℂ) • hodgeMink3
                (extDeriv (fun y ↦ hodgeMink2 (curvatureForm f₁ f₂ fb₁ fb₂ y)) z) := by
            rw [hodgeMink3_def, hodgeMink3_def]; ext v; simp; ring
          rw [hlin, hmax.2 z, Pi.zero_apply, smul_zero]
        rw [two_mul_extDeriv_hodgeMink2_curvatureForm_eq_dAlembert_codiff hf₁ hf₂ hfb₁ hfb₂ z,
          hconst, del1_const, del2_const, delBar1_const, delBar2_const,
          sub_zero, sub_zero, sub_zero, sub_zero, hodgeMink3_eq_zero_iff] at hz
        obtain ⟨c1, c2, cb1, cb2⟩ := hz
        rw [c1, c2, cb1, cb2]
        module
      have h0_3 : hodgeMink3 0 = 0 := hodgeMink3_zero
      refine ⟨fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
      · have hz := congr_arg hodgeMink3 (h3 z)
        rw [h0_3, hodgeMink3_eq_zero_iff] at hz
        linear_combination -hz.2.2.2
      · have hz := congr_arg hodgeMink3 (h3 z)
        rw [h0_3, hodgeMink3_eq_zero_iff] at hz
        linear_combination -hz.1
      · have hz := congr_arg hodgeMink3 (h3 z)
        rw [h0_3, hodgeMink3_eq_zero_iff] at hz
        linear_combination -hz.2.1
      · have hz := congr_arg hodgeMink3 (h3 z)
        rw [h0_3, hodgeMink3_eq_zero_iff] at hz
        linear_combination -hz.2.2.1
    · intro hw
      obtain ⟨c, hc⟩ := (thm_4_15 hf₁ hf₂ hfb₁ hfb₂ hw).mp hmax
      refine ⟨-2 * c, fun z ↦ ?_⟩
      rw [hcod_eq]; dsimp only; rw [hc z]
  have h_ac : IsMinkLorenzGauge ω ↔ IsMinkHLHarmonic1 ω := by
    constructor
    · rintro ⟨c, hc⟩ z
      have hconst : codiffMink1 ω = fun _ ↦ c := funext hc
      rw [hlap_eq z, hconst, del1_const, del2_const, delBar1_const, delBar2_const]
      simp
    · intro hhl
      refine ⟨codiffMink1 ω 0, fun z ↦ ?_⟩
      refine isConst_of_wirtinger_eq_zero hcod_diff (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
        (fun y ↦ ?_) z
      · have hy := hhl y; rw [hlap_eq y, h0] at hy
        exact (basis_1form_inj hy).1
      · have hy := hhl y; rw [hlap_eq y, h0] at hy
        exact (basis_1form_inj hy).2.2.1
      · have hy := hhl y; rw [hlap_eq y, h0] at hy
        exact (basis_1form_inj hy).2.1
      · have hy := hhl y; rw [hlap_eq y, h0] at hy
        exact (basis_1form_inj hy).2.2.2
  exact ⟨h_ab, h_ac⟩

end UnifiedAndCorollary52

end

end Papers.arxiv_2101_09534
