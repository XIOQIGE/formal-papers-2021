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

public import Papers.arxiv_2101_09534.Forms

/-!
# Maxwell's Equations in Classical, Differential-Form, and Complex-Potential Formulations

This module formalizes Section 3 and the introductory part of Section 4 of Munshi and Yang
(`arXiv:2101.09534`):

1. **Classical 3D Maxwell equations** (`div3`, `curl3`, `grad3`, `IsClassicalMaxwell`,
   `IsClassicalPotential`, `IsClassicalLorenzGauge`, eqs. (3.1a)–(3.1d), (3.2)–(3.7)):
   existence of potentials implies the homogeneous equations, and the Lorenz gauge reduces the
   inhomogeneous equations to the d'Alembert wave equations $\Box \phi = \rho$ and
   $\Box \mathbf{A} = \mathbf{J}$.
2. **Differential-form Maxwell equations** (`potentialOneForm`, `faradayForm`, `currentOneForm`,
   `IsEuclMaxwell`, `IsMinkMaxwell`, eqs. (3.8)–(3.12)): equivalence of the classical Maxwell
   system (3.1a)–(3.1d) with $dF_\omega = 0$ and $\star_{\mathrm{Mink}} d \star_{\mathrm{Mink}}
   F_\omega = J$, and **Remark 3.1** (every self-dual or anti-self-dual exact $2$-form solves
   the vacuum Maxwell equations).
3. **Complex potential $\omega$ and curvature $F_\omega = d\omega$** (`complexPotentialForm`,
   `curvatureForm`, `F12`, `Fb1b2`, `F1b1`, `F2b2`, `F1b2`, `F2b1`, `electricField`,
   `magneticField`, `ebInner`, `ebEnergyDensity`, eqs. (4.1)–(4.7)): explicit Wirtinger formulas
   for $F_\omega$, $\mathbf{E}$, $\mathbf{B}$, $\langle \mathbf{E}, \mathbf{B} \rangle$, the
   electromagnetic energy density $\frac{1}{2}(|\mathbf{E}|^2 + |\mathbf{B}|^2)$, and reality
   conditions when $f_{\bar{j}} = \overline{f_j}$.
-/

@[expose] public section

namespace Papers.arxiv_2101_09534

noncomputable section

open ContinuousAlternatingMap

/-! ### 1. Classical 3D Vector Calculus and Maxwell's Equations (Section 3.1) -/

section ClassicalMaxwell

/-- Helper constructor for a $\mathbb{C}^3$-valued field on $\mathbb{C}^2$. -/
def vec3CField (f₁ f₂ f₃ : C2 → ℂ) : C2 → Vec3C := fun z ↦
  WithLp.toLp 2 ![f₁ z, f₂ z, f₃ z]

/-- Definitional unfolding for `vec3CField`. -/
theorem vec3CField_def (f₁ f₂ f₃ : C2 → ℂ) :
    vec3CField f₁ f₂ f₃ = fun z ↦ (WithLp.toLp 2 ![f₁ z, f₂ z, f₃ z] : Vec3C) := rfl

@[simp] theorem vec3CField_apply_zero (f₁ f₂ f₃ : C2 → ℂ) (z : C2) :
    vec3CField f₁ f₂ f₃ z 0 = f₁ z := rfl

@[simp] theorem vec3CField_apply_one (f₁ f₂ f₃ : C2 → ℂ) (z : C2) :
    vec3CField f₁ f₂ f₃ z 1 = f₂ z := rfl

@[simp] theorem vec3CField_apply_two (f₁ f₂ f₃ : C2 → ℂ) (z : C2) :
    vec3CField f₁ f₂ f₃ z 2 = f₃ z := rfl

@[simp] theorem vec3C_add_apply (u v : Vec3C) (i : Fin 3) : (u + v) i = u i + v i := rfl
@[simp] theorem vec3C_sub_apply (u v : Vec3C) (i : Fin 3) : (u - v) i = u i - v i := rfl
@[simp] theorem vec3C_neg_apply (u : Vec3C) (i : Fin 3) : (-u) i = -u i := rfl
@[simp] theorem vec3C_zero_apply (i : Fin 3) : (0 : Vec3C) i = 0 := rfl

/-- Spatial divergence $\nabla \cdot \mathbf{F} = \partial_{x_1} F_1 + \partial_{x_2} F_2 +
\partial_{x_3} F_3$. -/
def div3 (F : C2 → Vec3C) (z : C2) : ℂ :=
  dx1Op (fun y ↦ F y 0) z + dx2Op (fun y ↦ F y 1) z + dx3Op (fun y ↦ F y 2) z

/-- Definitional unfolding for `div3`. -/
theorem div3_def (F : C2 → Vec3C) (z : C2) :
    div3 F z = dx1Op (fun y ↦ F y 0) z + dx2Op (fun y ↦ F y 1) z + dx3Op (fun y ↦ F y 2) z := rfl

/-- Spatial gradient $\nabla \phi = (\partial_{x_1}\phi, \partial_{x_2}\phi,
\partial_{x_3}\phi)$. -/
def grad3 (φ : C2 → ℂ) : C2 → Vec3C :=
  vec3CField (dx1Op φ) (dx2Op φ) (dx3Op φ)

/-- Spatial curl $\nabla \times \mathbf{F} = (\partial_{x_2} F_3 - \partial_{x_3} F_2,
\partial_{x_3} F_1 - \partial_{x_1} F_3, \partial_{x_1} F_2 - \partial_{x_2} F_1)$. -/
def curl3 (F : C2 → Vec3C) : C2 → Vec3C :=
  vec3CField
    (fun z ↦ dx2Op (fun y ↦ F y 2) z - dx3Op (fun y ↦ F y 1) z)
    (fun z ↦ dx3Op (fun y ↦ F y 0) z - dx1Op (fun y ↦ F y 2) z)
    (fun z ↦ dx1Op (fun y ↦ F y 1) z - dx2Op (fun y ↦ F y 0) z)

/-- Spatial 3D Laplacian $\Delta_3 \phi = \partial_{x_1}^2 \phi + \partial_{x_2}^2 \phi +
\partial_{x_3}^2 \phi$ (eq. (3.4)). -/
def laplacian3 (φ : C2 → ℂ) (z : C2) : ℂ :=
  dx1Op (dx1Op φ) z + dx2Op (dx2Op φ) z + dx3Op (dx3Op φ) z

/-- Time derivative $\partial_{x_0} \mathbf{F}$ of a $\mathbb{C}^3$-valued field (with $c = 1$). -/
def dtVec3 (F : C2 → Vec3C) : C2 → Vec3C :=
  vec3CField (dx0Op (fun y ↦ F y 0)) (dx0Op (fun y ↦ F y 1)) (dx0Op (fun y ↦ F y 2))

/-- **Classical Maxwell's equations** (eqs. (3.1a)–(3.1d), with $c = 1$, $x_0 = t$):
- (3.1a) $\nabla \cdot \mathbf{B} = 0$,
- (3.1b) $\nabla \times \mathbf{E} + \partial_{x_0}\mathbf{B} = 0$,
- (3.1c) $\nabla \cdot \mathbf{E} = \rho$,
- (3.1d) $\nabla \times \mathbf{B} - \partial_{x_0}\mathbf{E} = \mathbf{J}$. -/
def IsClassicalMaxwell (E B : C2 → Vec3C) (ρ : C2 → ℂ) (J : C2 → Vec3C) : Prop :=
  (∀ z : C2, div3 B z = 0) ∧
  (∀ z : C2, curl3 E z + dtVec3 B z = 0) ∧
  (∀ z : C2, div3 E z = ρ z) ∧
  (∀ z : C2, curl3 B z - dtVec3 E z = J z)

/-- Potential representation (eqs. (3.2)–(3.3)): $\mathbf{B} = \nabla \times \mathbf{A}$ and
$\mathbf{E} = -\partial_{x_0}\mathbf{A} - \nabla \phi$. -/
def IsClassicalPotential (E B : C2 → Vec3C) (φ : C2 → ℂ) (A : C2 → Vec3C) : Prop :=
  (∀ z : C2, B z = curl3 A z) ∧
  (∀ z : C2, E z = -dtVec3 A z - grad3 φ z)

/-- Classical Lorenz gauge condition (eq. (3.5)): $\partial_{x_0}\phi + \nabla \cdot \mathbf{A}
= 0$. -/
def IsClassicalLorenzGauge (φ : C2 → ℂ) (A : C2 → Vec3C) : Prop :=
  ∀ z : C2, dx0Op φ z + div3 A z = 0

private theorem differentiableAt_fderiv_apply {f : C2 → ℂ} {z : C2}
    (hf : ContDiffAt ℝ 2 f z) (v : C2) :
    DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y v) z :=
  ((hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)

private theorem sndFDeriv_apply_eq {f : C2 → ℂ} {z : C2}
    (hf : ContDiffAt ℝ 2 f z) (v w : C2) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y v) z w = (fderiv ℝ (fderiv ℝ f) z w) v := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hdf (differentiableAt_const v)]
  simp

private theorem dirDeriv_comm {f : C2 → ℂ} {z : C2}
    (hf : ContDiffAt ℝ 2 f z) (v w : C2) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y w) z v = fderiv ℝ (fun y ↦ fderiv ℝ f y v) z w := by
  rw [sndFDeriv_apply_eq hf w v, sndFDeriv_apply_eq hf v w]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq v w

private theorem dx1_dx2_comm {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) :
    dx1Op (dx2Op f) z = dx2Op (dx1Op f) z :=
  dirDeriv_comm hf (Complex.I • ez1) ez2

private theorem dx1_dx3_comm {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) :
    dx1Op (dx3Op f) z = dx3Op (dx1Op f) z :=
  dirDeriv_comm hf (Complex.I • ez1) (Complex.I • ez2)

private theorem dx2_dx3_comm {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) :
    dx2Op (dx3Op f) z = dx3Op (dx2Op f) z :=
  dirDeriv_comm hf ez2 (Complex.I • ez2)

private theorem dx0_dx1_comm {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) :
    dx0Op (dx1Op f) z = dx1Op (dx0Op f) z :=
  dirDeriv_comm hf ez1 (Complex.I • ez1)

private theorem dx0_dx2_comm {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) :
    dx0Op (dx2Op f) z = dx2Op (dx0Op f) z :=
  dirDeriv_comm hf ez1 ez2

private theorem dx0_dx3_comm {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) :
    dx0Op (dx3Op f) z = dx3Op (dx0Op f) z :=
  dirDeriv_comm hf ez1 (Complex.I • ez2)

private theorem dx1Op_sub {f g : C2 → ℂ} {z : C2}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dx1Op (fun y ↦ f y - g y) z = dx1Op f z - dx1Op g z := by
  simp only [dx1Op_apply, fderiv_fun_sub hf hg, _root_.sub_apply]

private theorem dx2Op_sub {f g : C2 → ℂ} {z : C2}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dx2Op (fun y ↦ f y - g y) z = dx2Op f z - dx2Op g z := by
  simp only [dx2Op_apply, fderiv_fun_sub hf hg, _root_.sub_apply]

private theorem dx3Op_sub {f g : C2 → ℂ} {z : C2}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dx3Op (fun y ↦ f y - g y) z = dx3Op f z - dx3Op g z := by
  simp only [dx3Op_apply, fderiv_fun_sub hf hg, _root_.sub_apply]

private theorem dx0Op_sub {f g : C2 → ℂ} {z : C2}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dx0Op (fun y ↦ f y - g y) z = dx0Op f z - dx0Op g z := by
  simp only [dx0Op_apply, fderiv_fun_sub hf hg, _root_.sub_apply]

private theorem dx1Op_neg {f : C2 → ℂ} {z : C2} :
    dx1Op (fun y ↦ -f y) z = -dx1Op f z := by
  simp only [dx1Op_apply, fderiv_fun_neg, _root_.neg_apply]

private theorem dx2Op_neg {f : C2 → ℂ} {z : C2} :
    dx2Op (fun y ↦ -f y) z = -dx2Op f z := by
  simp only [dx2Op_apply, fderiv_fun_neg, _root_.neg_apply]

private theorem dx3Op_neg {f : C2 → ℂ} {z : C2} :
    dx3Op (fun y ↦ -f y) z = -dx3Op f z := by
  simp only [dx3Op_apply, fderiv_fun_neg, _root_.neg_apply]

private theorem dx0Op_neg {f : C2 → ℂ} {z : C2} :
    dx0Op (fun y ↦ -f y) z = -dx0Op f z := by
  simp only [dx0Op_apply, fderiv_fun_neg, _root_.neg_apply]

private theorem diffAt_dx0 {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (dx0Op f) z :=
  differentiableAt_fderiv_apply hf ez1

private theorem diffAt_dx1 {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (dx1Op f) z :=
  differentiableAt_fderiv_apply hf (Complex.I • ez1)

private theorem diffAt_dx2 {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (dx2Op f) z :=
  differentiableAt_fderiv_apply hf ez2

private theorem diffAt_dx3 {f : C2 → ℂ} {z : C2} (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (dx3Op f) z :=
  differentiableAt_fderiv_apply hf (Complex.I • ez2)

/-- **Section 3.1**: Vector-calculus identities $\nabla \cdot (\nabla \times \mathbf{A}) = 0$
and $\nabla \times (\nabla \phi) = 0$ for $C^2$ fields. -/
theorem div3_curl3 {A : C2 → Vec3C} (hA : ∀ i : Fin 3, ContDiff ℝ 2 (fun y ↦ A y i)) (z : C2) :
    div3 (curl3 A) z = 0 := by
  have hc0 := (hA 0).contDiffAt (x := z)
  have hc1 := (hA 1).contDiffAt (x := z)
  have hc2 := (hA 2).contDiffAt (x := z)
  simp only [div3, curl3, vec3CField_apply_zero, vec3CField_apply_one, vec3CField_apply_two,
    dx1Op_sub (diffAt_dx2 hc2) (diffAt_dx3 hc1),
    dx2Op_sub (diffAt_dx3 hc0) (diffAt_dx1 hc2),
    dx3Op_sub (diffAt_dx1 hc1) (diffAt_dx2 hc0),
    dx1_dx2_comm hc2, dx1_dx3_comm hc1, dx2_dx3_comm hc0]
  ring

theorem curl3_grad3 {φ : C2 → ℂ} (hφ : ContDiff ℝ 2 φ) (z : C2) :
    curl3 (grad3 φ) z = 0 := by
  have hc := hφ.contDiffAt (x := z)
  ext i
  fin_cases i
  · simp [curl3, grad3, dx2_dx3_comm hc]
  · simp [curl3, grad3, dx1_dx3_comm hc]
  · simp [curl3, grad3, dx1_dx2_comm hc]

/-- **Section 3.1**: If $(\mathbf{E}, \mathbf{B})$ admits $C^2$ potentials $(\phi, \mathbf{A})$
via (3.2)–(3.3), then the homogeneous Maxwell equations (3.1a)–(3.1b) hold automatically. -/
theorem homogeneous_of_classicalPotential {E B : C2 → Vec3C} {φ : C2 → ℂ} {A : C2 → Vec3C}
    (hφ : ContDiff ℝ 2 φ) (hA : ∀ i : Fin 3, ContDiff ℝ 2 (fun y ↦ A y i))
    (hpot : IsClassicalPotential E B φ A) (z : C2) :
    div3 B z = 0 ∧ curl3 E z + dtVec3 B z = 0 := by
  have hBfun : B = curl3 A := funext hpot.1
  have hEfun : E = fun y ↦ -dtVec3 A y - grad3 φ y := funext hpot.2
  refine ⟨?_, ?_⟩
  · rw [hBfun]; exact div3_curl3 hA z
  · have hc0 := (hA 0).contDiffAt (x := z)
    have hc1 := (hA 1).contDiffAt (x := z)
    have hc2 := (hA 2).contDiffAt (x := z)
    have hφc := hφ.contDiffAt (x := z)
    ext i
    fin_cases i
    · change (curl3 E z + dtVec3 B z) 0 = (0 : Vec3C) 0
      simp only [vec3C_add_apply, vec3C_zero_apply,
        hEfun, hBfun, curl3, dtVec3, grad3, vec3CField_apply_zero, vec3CField_apply_one,
        vec3CField_apply_two, vec3C_sub_apply, vec3C_neg_apply]
      rw [dx2Op_sub (f := fun y ↦ -dx0Op (fun w ↦ A w 2) y) ((diffAt_dx0 hc2).neg) (diffAt_dx3 hφc),
        dx3Op_sub (f := fun y ↦ -dx0Op (fun w ↦ A w 1) y) ((diffAt_dx0 hc1).neg) (diffAt_dx2 hφc),
        dx0Op_sub (diffAt_dx2 hc2) (diffAt_dx3 hc1),
        dx2Op_neg, dx3Op_neg, dx0_dx2_comm hc2, dx0_dx3_comm hc1, dx2_dx3_comm hφc]
      ring
    · change (curl3 E z + dtVec3 B z) 1 = (0 : Vec3C) 1
      simp only [vec3C_add_apply, vec3C_zero_apply,
        hEfun, hBfun, curl3, dtVec3, grad3, vec3CField_apply_zero, vec3CField_apply_one,
        vec3CField_apply_two, vec3C_sub_apply, vec3C_neg_apply]
      rw [dx3Op_sub (f := fun y ↦ -dx0Op (fun w ↦ A w 0) y) ((diffAt_dx0 hc0).neg) (diffAt_dx1 hφc),
        dx1Op_sub (f := fun y ↦ -dx0Op (fun w ↦ A w 2) y) ((diffAt_dx0 hc2).neg) (diffAt_dx3 hφc),
        dx0Op_sub (diffAt_dx3 hc0) (diffAt_dx1 hc2),
        dx3Op_neg, dx1Op_neg, dx0_dx3_comm hc0, dx0_dx1_comm hc2, dx1_dx3_comm hφc]
      ring
    · change (curl3 E z + dtVec3 B z) 2 = (0 : Vec3C) 2
      simp only [vec3C_add_apply, vec3C_zero_apply,
        hEfun, hBfun, curl3, dtVec3, grad3, vec3CField_apply_zero, vec3CField_apply_one,
        vec3CField_apply_two, vec3C_sub_apply, vec3C_neg_apply]
      rw [dx1Op_sub (f := fun y ↦ -dx0Op (fun w ↦ A w 1) y) ((diffAt_dx0 hc1).neg) (diffAt_dx2 hφc),
        dx2Op_sub (f := fun y ↦ -dx0Op (fun w ↦ A w 0) y) ((diffAt_dx0 hc0).neg) (diffAt_dx1 hφc),
        dx0Op_sub (diffAt_dx1 hc1) (diffAt_dx2 hc0),
        dx1Op_neg, dx2Op_neg, dx0_dx1_comm hc1, dx0_dx2_comm hc0, dx1_dx2_comm hφc]
      ring

/-- **Equation (3.4)** and **Equation (3.6)**: For $\mathbf{E} = -\partial_{x_0}\mathbf{A} -
\nabla \phi$, $\nabla \cdot \mathbf{E} = -\partial_{x_0}(\nabla \cdot \mathbf{A}) -
\Delta_3 \phi$; under the Lorenz gauge $\partial_{x_0}\phi + \nabla \cdot \mathbf{A} = 0$,
$\nabla \cdot \mathbf{E} = \Box_{\mathbb{R}} \phi$. -/
theorem div3_E_eq_potential {E B : C2 → Vec3C} {φ : C2 → ℂ} {A : C2 → Vec3C}
    (hφ : ContDiff ℝ 2 φ) (hA : ∀ i : Fin 3, ContDiff ℝ 2 (fun y ↦ A y i))
    (hpot : IsClassicalPotential E B φ A) (z : C2) :
    div3 E z = -dx0Op (div3 A) z - laplacian3 φ z := by
  have hEfun : E = fun y ↦ -dtVec3 A y - grad3 φ y := funext hpot.2
  have hdivA : div3 A = fun y ↦
      dx1Op (fun w ↦ A w 0) y + dx2Op (fun w ↦ A w 1) y + dx3Op (fun w ↦ A w 2) y := rfl
  have hc0 := (hA 0).contDiffAt (x := z)
  have hc1 := (hA 1).contDiffAt (x := z)
  have hc2 := (hA 2).contDiffAt (x := z)
  have hφc := hφ.contDiffAt (x := z)
  simp only [div3, hEfun, hdivA, dtVec3, grad3, vec3CField_apply_zero, vec3CField_apply_one,
    vec3CField_apply_two, vec3C_sub_apply, vec3C_neg_apply, laplacian3]
  rw [dx1Op_sub (f := fun y ↦ -dx0Op (fun w ↦ A w 0) y) ((diffAt_dx0 hc0).neg) (diffAt_dx1 hφc),
    dx2Op_sub (f := fun y ↦ -dx0Op (fun w ↦ A w 1) y) ((diffAt_dx0 hc1).neg) (diffAt_dx2 hφc),
    dx3Op_sub (f := fun y ↦ -dx0Op (fun w ↦ A w 2) y) ((diffAt_dx0 hc2).neg) (diffAt_dx3 hφc),
    dx1Op_neg, dx2Op_neg, dx3Op_neg,
    dx0Op_add (f := fun y ↦ dx1Op (fun w ↦ A w 0) y + dx2Op (fun w ↦ A w 1) y)
      ((diffAt_dx1 hc0).add (diffAt_dx2 hc1)) (diffAt_dx3 hc2),
    dx0Op_add (diffAt_dx1 hc0) (diffAt_dx2 hc1),
    dx0_dx1_comm hc0, dx0_dx2_comm hc1, dx0_dx3_comm hc2]
  ring

theorem div3_E_of_lorenzGauge {E B : C2 → Vec3C} {φ : C2 → ℂ} {A : C2 → Vec3C}
    (hφ : ContDiff ℝ 2 φ) (hA : ∀ i : Fin 3, ContDiff ℝ 2 (fun y ↦ A y i))
    (hpot : IsClassicalPotential E B φ A) (hlz : IsClassicalLorenzGauge φ A) (z : C2) :
    div3 E z = dAlembertReal φ z := by
  have hdivA : div3 A = fun y ↦ -dx0Op φ y := funext fun y ↦ by
    have := hlz y; linear_combination this
  rw [div3_E_eq_potential hφ hA hpot z, hdivA, dx0Op_neg, laplacian3, dAlembertReal_apply]
  ring

/-- **Equation (3.7)**: Under the classical Lorenz gauge (3.5),
$\nabla \times \mathbf{B} - \partial_{x_0}\mathbf{E} = \Box_{\mathbb{R}} \mathbf{A}$. -/
theorem curl3_B_sub_dt_E_of_lorenzGauge {E B : C2 → Vec3C} {φ : C2 → ℂ} {A : C2 → Vec3C}
    (hφ : ContDiff ℝ 2 φ) (hA : ∀ i : Fin 3, ContDiff ℝ 2 (fun y ↦ A y i))
    (hpot : IsClassicalPotential E B φ A) (hlz : IsClassicalLorenzGauge φ A) (z : C2) :
    curl3 B z - dtVec3 E z =
      vec3CField (dAlembertReal fun y ↦ A y 0) (dAlembertReal fun y ↦ A y 1)
        (dAlembertReal fun y ↦ A y 2) z := by
  have hBfun : B = curl3 A := funext hpot.1
  have hEfun : E = fun y ↦ -dtVec3 A y - grad3 φ y := funext hpot.2
  have hdivA : div3 A = fun y ↦
      dx1Op (fun w ↦ A w 0) y + dx2Op (fun w ↦ A w 1) y + dx3Op (fun w ↦ A w 2) y := rfl
  have h0_eq : dx0Op φ = fun y ↦ -div3 A y := funext fun y ↦ by
    have := hlz y; linear_combination this
  have hc0 := (hA 0).contDiffAt (x := z)
  have hc1 := (hA 1).contDiffAt (x := z)
  have hc2 := (hA 2).contDiffAt (x := z)
  have hφc := hφ.contDiffAt (x := z)
  have hi0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have hi1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have hi2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  ext i
  fin_cases i
  · rw [hi0]
    have hd0 : dx1Op (dx0Op φ) z =
        -dx1Op (dx1Op fun y ↦ A y 0) z - dx1Op (dx2Op fun y ↦ A y 1) z -
        dx1Op (dx3Op fun y ↦ A y 2) z := by
      rw [h0_eq, hdivA, dx1Op_neg,
        dx1Op_add (f := fun y ↦ dx1Op (fun w ↦ A w 0) y + dx2Op (fun w ↦ A w 1) y)
          ((diffAt_dx1 hc0).add (diffAt_dx2 hc1)) (diffAt_dx3 hc2),
        dx1Op_add (diffAt_dx1 hc0) (diffAt_dx2 hc1)]
      ring
    simp only [hBfun, hEfun, curl3, dtVec3, grad3,
      vec3CField_apply_zero, vec3CField_apply_one, vec3CField_apply_two,
      vec3C_sub_apply, vec3C_neg_apply, dAlembertReal_apply]
    rw [dx2Op_sub (diffAt_dx1 hc1) (diffAt_dx2 hc0),
      dx3Op_sub (diffAt_dx3 hc0) (diffAt_dx1 hc2),
      dx0Op_sub (f := fun y ↦ -dx0Op (fun w ↦ A w 0) y) ((diffAt_dx0 hc0).neg) (diffAt_dx1 hφc),
      dx0Op_neg, dx0_dx1_comm hφc, hd0, dx1_dx2_comm hc1, dx1_dx3_comm hc2]
    ring
  · rw [hi1]
    have hd0 : dx2Op (dx0Op φ) z =
        -dx2Op (dx1Op fun y ↦ A y 0) z - dx2Op (dx2Op fun y ↦ A y 1) z -
        dx2Op (dx3Op fun y ↦ A y 2) z := by
      rw [h0_eq, hdivA, dx2Op_neg,
        dx2Op_add (f := fun y ↦ dx1Op (fun w ↦ A w 0) y + dx2Op (fun w ↦ A w 1) y)
          ((diffAt_dx1 hc0).add (diffAt_dx2 hc1)) (diffAt_dx3 hc2),
        dx2Op_add (diffAt_dx1 hc0) (diffAt_dx2 hc1)]
      ring
    simp only [hBfun, hEfun, curl3, dtVec3, grad3,
      vec3CField_apply_zero, vec3CField_apply_one, vec3CField_apply_two,
      vec3C_sub_apply, vec3C_neg_apply, dAlembertReal_apply]
    rw [dx3Op_sub (diffAt_dx2 hc2) (diffAt_dx3 hc1),
      dx1Op_sub (diffAt_dx1 hc1) (diffAt_dx2 hc0),
      dx0Op_sub (f := fun y ↦ -dx0Op (fun w ↦ A w 1) y) ((diffAt_dx0 hc1).neg) (diffAt_dx2 hφc),
      dx0Op_neg, dx0_dx2_comm hφc, hd0, dx1_dx2_comm hc0, dx2_dx3_comm hc2]
    ring
  · rw [hi2]
    have hd0 : dx3Op (dx0Op φ) z =
        -dx3Op (dx1Op fun y ↦ A y 0) z - dx3Op (dx2Op fun y ↦ A y 1) z -
        dx3Op (dx3Op fun y ↦ A y 2) z := by
      rw [h0_eq, hdivA, dx3Op_neg,
        dx3Op_add (f := fun y ↦ dx1Op (fun w ↦ A w 0) y + dx2Op (fun w ↦ A w 1) y)
          ((diffAt_dx1 hc0).add (diffAt_dx2 hc1)) (diffAt_dx3 hc2),
        dx3Op_add (diffAt_dx1 hc0) (diffAt_dx2 hc1)]
      ring
    simp only [hBfun, hEfun, curl3, dtVec3, grad3,
      vec3CField_apply_zero, vec3CField_apply_one, vec3CField_apply_two,
      vec3C_sub_apply, vec3C_neg_apply, dAlembertReal_apply]
    rw [dx1Op_sub (diffAt_dx3 hc0) (diffAt_dx1 hc2),
      dx2Op_sub (diffAt_dx2 hc2) (diffAt_dx3 hc1),
      dx0Op_sub (f := fun y ↦ -dx0Op (fun w ↦ A w 2) y) ((diffAt_dx0 hc2).neg) (diffAt_dx3 hφc),
      dx0Op_neg, dx0_dx3_comm hφc, hd0, dx1_dx3_comm hc0, dx2_dx3_comm hc1]
    ring

end ClassicalMaxwell

/-! ### 2. Differential-Form Maxwell Equations and Remark 3.1 (Section 3.2) -/

section DifferentialFormMaxwell

/-- Magnetic potential $1$-form $\omega = \phi\,dx_0 - A_1\,dx_1 - A_2\,dx_2 - A_3\,dx_3$
(Section 3.2, line 437). -/
def potentialOneForm (φ : C2 → ℂ) (A : C2 → Vec3C) : FormFieldC2 1 := fun z ↦
  φ z • dx0Form - A z 0 • dx1Form - A z 1 • dx2Form - A z 2 • dx3Form

/-- Definitional unfolding for `potentialOneForm`. -/
theorem potentialOneForm_def (φ : C2 → ℂ) (A : C2 → Vec3C) :
    potentialOneForm φ A = fun z ↦
      φ z • dx0Form - A z 0 • dx1Form - A z 1 • dx2Form - A z 2 • dx3Form := rfl

/-- Electric current $1$-form $J = \rho\,dx_0 + J_1\,dx_1 + J_2\,dx_2 + J_3\,dx_3$
(eq. (3.9)). -/
def currentOneForm (ρ : C2 → ℂ) (J : C2 → Vec3C) : FormFieldC2 1 := fun z ↦
  ρ z • dx0Form + J z 0 • dx1Form + J z 1 • dx2Form + J z 2 • dx3Form

/-- Definitional unfolding for `currentOneForm`. -/
theorem currentOneForm_def (ρ : C2 → ℂ) (J : C2 → Vec3C) :
    currentOneForm ρ J = fun z ↦
      ρ z • dx0Form + J z 0 • dx1Form + J z 1 • dx2Form + J z 2 • dx3Form := rfl

/-- Faraday $2$-form $F$ in terms of electric and magnetic fields $(\mathbf{E}, \mathbf{B})$
(eq. (3.10), also eq. (1.4)):
$F = -dx_0 \wedge (E_1\,dx_1 + E_2\,dx_2 + E_3\,dx_3) - B_1\,dx_2\wedge dx_3 + B_2\,dx_1\wedge dx_3
- B_3\,dx_1\wedge dx_2$. -/
def faradayForm (E B : C2 → Vec3C) : FormFieldC2 2 := fun z ↦
  -(E z 0 • wedge1 dx0Form dx1Form) -
  E z 1 • wedge1 dx0Form dx2Form -
  E z 2 • wedge1 dx0Form dx3Form -
  B z 0 • wedge1 dx2Form dx3Form +
  B z 1 • wedge1 dx1Form dx3Form -
  B z 2 • wedge1 dx1Form dx2Form

/-- Definitional unfolding for `faradayForm`. -/
theorem faradayForm_def (E B : C2 → Vec3C) :
    faradayForm E B = fun z ↦
      -(E z 0 • wedge1 dx0Form dx1Form) -
      E z 1 • wedge1 dx0Form dx2Form -
      E z 2 • wedge1 dx0Form dx3Form -
      B z 0 • wedge1 dx2Form dx3Form +
      B z 1 • wedge1 dx1Form dx3Form -
      B z 2 • wedge1 dx1Form dx2Form := rfl

/-- Maxwell's equations in differential-form notation under the Euclidean metric
(eqs. (3.11)–(3.12)): $dF = 0$ and $\star_{\mathrm{Eucl}} d \star_{\mathrm{Eucl}} F = J$. -/
def IsEuclMaxwell (F : FormFieldC2 2) (J : FormFieldC2 1) : Prop :=
  (∀ z : C2, extDeriv F z = 0) ∧
  (∀ z : C2, hodgeEucl3 (extDeriv (fun y ↦ hodgeEucl2 (F y)) z) = J z)

/-- Unfolding equivalence for `IsEuclMaxwell`. -/
theorem isEuclMaxwell_iff (F : FormFieldC2 2) (J : FormFieldC2 1) :
    IsEuclMaxwell F J ↔
      (∀ z : C2, extDeriv F z = 0) ∧
      (∀ z : C2, hodgeEucl3 (extDeriv (fun y ↦ hodgeEucl2 (F y)) z) = J z) := Iff.rfl

/-- Source-free (vacuum) Maxwell's equations under the Euclidean metric ($J = 0$). -/
def IsEuclVacuumMaxwell (F : FormFieldC2 2) : Prop :=
  IsEuclMaxwell F 0

/-- Unfolding equivalence for `IsEuclVacuumMaxwell`. -/
theorem isEuclVacuumMaxwell_iff (F : FormFieldC2 2) :
    IsEuclVacuumMaxwell F ↔ IsEuclMaxwell F 0 := Iff.rfl

/-- Maxwell's equations in differential-form notation under the Minkowski metric
(eqs. (3.11)–(3.12)): $dF = 0$ and $\star_{\mathrm{Mink}} d \star_{\mathrm{Mink}} F = J$. -/
def IsMinkMaxwell (F : FormFieldC2 2) (J : FormFieldC2 1) : Prop :=
  (∀ z : C2, extDeriv F z = 0) ∧
  (∀ z : C2, hodgeMink3 (extDeriv (fun y ↦ hodgeMink2 (F y)) z) = J z)

/-- Unfolding equivalence for `IsMinkMaxwell`. -/
theorem isMinkMaxwell_iff (F : FormFieldC2 2) (J : FormFieldC2 1) :
    IsMinkMaxwell F J ↔
      (∀ z : C2, extDeriv F z = 0) ∧
      (∀ z : C2, hodgeMink3 (extDeriv (fun y ↦ hodgeMink2 (F y)) z) = J z) := Iff.rfl

/-- Source-free (vacuum) Maxwell's equations under the Minkowski metric ($J = 0$). -/
def IsMinkVacuumMaxwell (F : FormFieldC2 2) : Prop :=
  IsMinkMaxwell F 0

/-- Unfolding equivalence for `IsMinkVacuumMaxwell`. -/
theorem isMinkVacuumMaxwell_iff (F : FormFieldC2 2) :
    IsMinkVacuumMaxwell F ↔ IsMinkMaxwell F 0 := Iff.rfl

/-- Complex scalar multiplication commutes with `extDeriv` for real-differentiable form fields. -/
theorem extDeriv_complex_smul {n : ℕ} (c : ℂ) {ω : FormFieldC2 n} {z : C2}
    (hω : DifferentiableAt ℝ ω z) :
    extDeriv (fun y ↦ c • ω y) z = c • extDeriv ω z := by
  have hd : DifferentiableAt ℝ (fun y ↦ c • ω y) z := hω.const_smul c
  ext v
  simp only [extDeriv_apply hd v, extDeriv_apply hω v, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvi : DifferentiableAt ℝ (fun y ↦ ω y (i.removeNth v)) z :=
    (ContinuousAlternatingMap.apply ℝ C2 ℂ (i.removeNth v)).differentiableAt.comp z hω
  have hsmul : (fun y ↦ c * ω y (i.removeNth v)) = c • (fun y ↦ ω y (i.removeNth v)) := rfl
  rw [hsmul, fderiv_const_smul hvi c]
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

private theorem extDeriv_sub_form {n : ℕ} {ω₁ ω₂ : FormFieldC2 n} {z : C2}
    (h₁ : DifferentiableAt ℝ ω₁ z) (h₂ : DifferentiableAt ℝ ω₂ z) :
    extDeriv (ω₁ - ω₂) z = extDeriv ω₁ z - extDeriv ω₂ z := by
  have h : ω₁ - ω₂ = ω₁ + (fun y ↦ (-1 : ℂ) • ω₂ y) := by
    ext y v; simp [sub_eq_add_neg]
  have h2' : DifferentiableAt ℝ (fun y ↦ (-1 : ℂ) • ω₂ y) z := h₂.const_smul (-1 : ℂ)
  rw [h, extDeriv_add h₁ h2', extDeriv_complex_smul (-1 : ℂ) h₂]
  module

private theorem extDeriv_real_smul_const {k : ℕ} {f : C2 → ℂ} {z : C2}
    (hf : DifferentiableAt ℝ f z) (φ : FormC2 k) :
    extDeriv (fun y ↦ f y • φ) z =
      dx0Op f z • wedge1 dx0Form φ + dx1Op f z • wedge1 dx1Form φ +
      dx2Op f z • wedge1 dx2Form φ + dx3Op f z • wedge1 dx3Form φ := by
  rw [extDeriv_complex_smul_const hf φ]
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    wedge1_apply, dz1Form_apply, dz2Form_apply, dzBar1Form_apply, dzBar2Form_apply,
    dx0Form_apply, dx1Form_apply, dx2Form_apply, dx3Form_apply,
    del1_eq, del2_eq, delBar1_eq, delBar2_eq, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hz1 : z1 (![v i] 0) = ((z1 (![v i] 0)).re : ℂ) + Complex.I * ((z1 (![v i] 0)).im : ℂ) := by
    rw [mul_comm Complex.I]; exact (Complex.re_add_im _).symm
  have hz2 : z2 (![v i] 0) = ((z2 (![v i] 0)).re : ℂ) + Complex.I * ((z2 (![v i] 0)).im : ℂ) := by
    rw [mul_comm Complex.I]; exact (Complex.re_add_im _).symm
  rw [hz1, hz2]
  simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- **Exterior derivative of the potential $1$-form (eqs. (3.2)–(3.3) and (3.10))**:
For $\omega = \phi\,dx_0 - A_1\,dx_1 - A_2\,dx_2 - A_3\,dx_3$ with
$\mathbf{B} = \nabla \times \mathbf{A}$ and $\mathbf{E} = -\partial_{x_0}\mathbf{A} - \nabla\phi$,
direct exterior differentiation gives
$d\omega = +dx_0 \wedge (E_1\,dx_1 + E_2\,dx_2 + E_3\,dx_3) - B_1\,dx_2 \wedge dx_3 +
B_2\,dx_1 \wedge dx_3 - B_3\,dx_1 \wedge dx_2 = \mathrm{faradayForm}(-\mathbf{E}, \mathbf{B})$
(differing in the sign on $dx_0 \wedge \mathbf{E}$ from eq. (3.10)). -/
theorem extDeriv_potentialOneForm_eq_faradayForm {E B : C2 → Vec3C} {φ : C2 → ℂ} {A : C2 → Vec3C}
    {z : C2} (hφ : DifferentiableAt ℝ φ z)
    (hA : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ A y i) z)
    (hpot : IsClassicalPotential E B φ A) :
    extDeriv (potentialOneForm φ A) z = faradayForm (fun y ↦ -E y) B z := by
  have hsplit : potentialOneForm φ A =
      (((fun y ↦ φ y • dx0Form) - (fun y ↦ A y 0 • dx1Form)) -
        (fun y ↦ A y 1 • dx2Form)) - (fun y ↦ A y 2 • dx3Form) := by
    ext y v; simp [potentialOneForm_def, sub_eq_add_neg, add_assoc]
  have hd0 := hφ.smul_const dx0Form
  have hd1 := (hA 0).smul_const dx1Form
  have hd2 := (hA 1).smul_const dx2Form
  have hd3 := (hA 2).smul_const dx3Form
  rw [hsplit, extDeriv_sub_form ((hd0.sub hd1).sub hd2) hd3,
    extDeriv_sub_form (hd0.sub hd1) hd2, extDeriv_sub_form hd0 hd1,
    extDeriv_real_smul_const hφ dx0Form, extDeriv_real_smul_const (hA 0) dx1Form,
    extDeriv_real_smul_const (hA 1) dx2Form, extDeriv_real_smul_const (hA 2) dx3Form]
  have h10 : wedge1 dx1Form dx0Form = -wedge1 dx0Form dx1Form := wedge1_swap_one _ _
  have h20 : wedge1 dx2Form dx0Form = -wedge1 dx0Form dx2Form := wedge1_swap_one _ _
  have h30 : wedge1 dx3Form dx0Form = -wedge1 dx0Form dx3Form := wedge1_swap_one _ _
  have h21 : wedge1 dx2Form dx1Form = -wedge1 dx1Form dx2Form := wedge1_swap_one _ _
  have h31 : wedge1 dx3Form dx1Form = -wedge1 dx1Form dx3Form := wedge1_swap_one _ _
  have h32 : wedge1 dx3Form dx2Form = -wedge1 dx2Form dx3Form := wedge1_swap_one _ _
  simp only [wedge1_self_one, smul_zero, h10, h20, h30, h21, h31, h32,
    faradayForm_def, hpot.1 z, hpot.2 z, curl3, dtVec3, grad3,
    vec3CField_apply_zero, vec3CField_apply_one, vec3CField_apply_two,
    vec3C_sub_apply, vec3C_neg_apply]
  module

private theorem real_basis_2form_to_complex :
    wedge1 dx0Form dx1Form = (Complex.I / 2) • dz1_dzBar1 ∧
    wedge1 dx2Form dx3Form = (Complex.I / 2) • dz2_dzBar2 ∧
    wedge1 dx0Form dx2Form = (1 / 4 : ℂ) • dz1_dz2 + (1 / 4 : ℂ) • dzBar1_dzBar2 +
      (1 / 4 : ℂ) • dz1_dzBar2 - (1 / 4 : ℂ) • dz2_dzBar1 ∧
    wedge1 dx0Form dx3Form = -(Complex.I / 4) • dz1_dz2 + (Complex.I / 4) • dzBar1_dzBar2 +
      (Complex.I / 4) • dz1_dzBar2 + (Complex.I / 4) • dz2_dzBar1 ∧
    wedge1 dx1Form dx2Form = -(Complex.I / 4) • dz1_dz2 + (Complex.I / 4) • dzBar1_dzBar2 -
      (Complex.I / 4) • dz1_dzBar2 - (Complex.I / 4) • dz2_dzBar1 ∧
    wedge1 dx1Form dx3Form = -(1 / 4 : ℂ) • dz1_dz2 - (1 / 4 : ℂ) • dzBar1_dzBar2 +
      (1 / 4 : ℂ) • dz1_dzBar2 - (1 / 4 : ℂ) • dz2_dzBar1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext v; have hv : v = ![v 0, v 1] := by ext j; fin_cases j <;> rfl
    rw [hv]; simp only [dz1_dzBar1_def, dz1Form_def, dzBar1Form_def,
      wedge1_two_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring_nf; simp only [Complex.I_sq]; ring
  · ext v; have hv : v = ![v 0, v 1] := by ext j; fin_cases j <;> rfl
    rw [hv]; simp only [dz2_dzBar2_def, dz2Form_def, dzBar2Form_def,
      wedge1_two_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring_nf; simp only [Complex.I_sq]; ring
  · ext v; have hv : v = ![v 0, v 1] := by ext j; fin_cases j <;> rfl
    rw [hv]; simp only [dz1_dz2_def, dzBar1_dzBar2_def,
      dz1_dzBar2_def, dz2_dzBar1_def, dz1Form_def, dz2Form_def, dzBar1Form_def, dzBar2Form_def,
      wedge1_two_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring_nf
  · ext v; have hv : v = ![v 0, v 1] := by ext j; fin_cases j <;> rfl
    rw [hv]; simp only [dz1_dz2_def, dzBar1_dzBar2_def,
      dz1_dzBar2_def, dz2_dzBar1_def, dz1Form_def, dz2Form_def, dzBar1Form_def, dzBar2Form_def,
      wedge1_two_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring_nf; simp only [Complex.I_sq]; ring
  · ext v; have hv : v = ![v 0, v 1] := by ext j; fin_cases j <;> rfl
    rw [hv]; simp only [dz1_dz2_def, dzBar1_dzBar2_def,
      dz1_dzBar2_def, dz2_dzBar1_def, dz1Form_def, dz2Form_def, dzBar1Form_def, dzBar2Form_def,
      wedge1_two_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring_nf; simp only [Complex.I_sq]; ring
  · ext v; have hv : v = ![v 0, v 1] := by ext j; fin_cases j <;> rfl
    rw [hv]; simp only [dz1_dz2_def, dzBar1_dzBar2_def,
      dz1_dzBar2_def, dz2_dzBar1_def, dz1Form_def, dz2Form_def, dzBar1Form_def, dzBar2Form_def,
      wedge1_two_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring_nf; simp only [Complex.I_sq]; ring

private theorem hodgeMink2_faradayForm (E B : C2 → Vec3C) (z : C2) :
    hodgeMink2 (faradayForm E B z) = faradayForm B (fun y ↦ -E y) z := by
  obtain ⟨r01, r23, r02, r03, r12, r13⟩ := real_basis_2form_to_complex
  have h1 : faradayForm E B z =
      (-(1 / 4 : ℂ) * E z 1 + (Complex.I / 4) * E z 2 - (1 / 4 : ℂ) * B z 1 +
        (Complex.I / 4) * B z 2) • dz1_dz2 +
      (-(1 / 4 : ℂ) * E z 1 - (Complex.I / 4) * E z 2 - (1 / 4 : ℂ) * B z 1 -
        (Complex.I / 4) * B z 2) • dzBar1_dzBar2 +
      (-(Complex.I / 2) * E z 0) • dz1_dzBar1 +
      (-(Complex.I / 2) * B z 0) • dz2_dzBar2 +
      (-(1 / 4 : ℂ) * E z 1 - (Complex.I / 4) * E z 2 + (1 / 4 : ℂ) * B z 1 +
        (Complex.I / 4) * B z 2) • dz1_dzBar2 +
      ((1 / 4 : ℂ) * E z 1 - (Complex.I / 4) * E z 2 - (1 / 4 : ℂ) * B z 1 +
        (Complex.I / 4) * B z 2) • dz2_dzBar1 := by
    rw [faradayForm_def]
    dsimp only
    rw [r01, r23, r02, r03, r12, r13]
    module
  rw [h1, hodgeMink2_basis, faradayForm_def]
  dsimp only
  simp only [vec3C_neg_apply]
  rw [r01, r23, r02, r03, r12, r13]
  module

private theorem real_3form_basis_inj {c₀ c₁ c₂ c₃ : ℂ}
    (h : c₀ • wedge1 dx1Form (wedge1 dx2Form dx3Form) +
         c₁ • wedge1 dx0Form (wedge1 dx2Form dx3Form) +
         c₂ • wedge1 dx0Form (wedge1 dx1Form dx3Form) +
         c₃ • wedge1 dx0Form (wedge1 dx1Form dx2Form) = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have hev := fun u v w : C2 ↦ congr_arg (fun ω : FormC2 3 ↦ ω ![u, v, w]) h
  have h123 := hev (Complex.I • ez1) ez2 (Complex.I • ez2)
  have h023 := hev ez1 ez2 (Complex.I • ez2)
  have h013 := hev ez1 (Complex.I • ez1) (Complex.I • ez2)
  have h012 := hev ez1 (Complex.I • ez1) ez2
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply, wedge1_three_apply,
    dx0Form_apply, dx1Form_apply, dx2Form_apply, dx3Form_apply, smul_eq_mul,
    Matrix.cons_val_zero, z1_smul_complex, z2_smul_complex, z1_ez1, z1_ez2, z2_ez1, z2_ez2,
    mul_one, mul_zero, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_one, Complex.ofReal_zero] at h123 h023 h013 h012
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination h123
  · linear_combination h023
  · linear_combination h013
  · linear_combination h012

private theorem hodgeMink3_real_basis (c₀ c₁ c₂ c₃ : ℂ) :
    hodgeMink3 (c₀ • wedge1 dx1Form (wedge1 dx2Form dx3Form) +
      c₁ • wedge1 dx0Form (wedge1 dx2Form dx3Form) +
      c₂ • wedge1 dx0Form (wedge1 dx1Form dx3Form) +
      c₃ • wedge1 dx0Form (wedge1 dx1Form dx2Form)) =
    c₀ • dx0Form + c₁ • dx1Form - c₂ • dx2Form + c₃ • dx3Form := by
  rw [hodgeMink3_def]
  dsimp only
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    wedge1_three_apply, dx0Form_apply, dx1Form_apply, dx2Form_apply, dx3Form_apply,
    dz1Form_def, dz2Form_def, dzBar1Form_def, dzBar2Form_def, smul_eq_mul,
    Matrix.cons_val_zero, z1_smul_complex, z2_smul_complex, z1_ez1, z1_ez2, z2_ez1, z2_ez2,
    mul_one, mul_zero, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_one, Complex.ofReal_zero]
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem real_1form_basis_inj {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℂ}
    (h : a₀ • dx0Form + a₁ • dx1Form + a₂ • dx2Form + a₃ • dx3Form =
         b₀ • dx0Form + b₁ • dx1Form + b₂ • dx2Form + b₃ • dx3Form) :
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  have hev := fun u : C2 ↦ congr_arg (fun ω : FormC2 1 ↦ ω ![u]) h
  have h0 := hev ez1
  have h1 := hev (Complex.I • ez1)
  have h2 := hev ez2
  have h3 := hev (Complex.I • ez2)
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    dx0Form_apply, dx1Form_apply, dx2Form_apply, dx3Form_apply, smul_eq_mul,
    Matrix.cons_val_zero, z1_smul_complex, z2_smul_complex, z1_ez1, z1_ez2, z2_ez1, z2_ez2,
    mul_one, mul_zero, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_one, Complex.ofReal_zero] at h0 h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination h0
  · linear_combination h1
  · linear_combination h2
  · linear_combination h3

private theorem wedge1_neg_right_one {k : ℕ} (η : FormC2 1) (β : FormC2 k) :
    wedge1 η (-β) = -(wedge1 η β) := by
  ext v; simp [wedge1_apply]

private theorem extDeriv_faradayForm (E B : C2 → Vec3C) {z : C2}
    (hE : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ E y i) z)
    (hB : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ B y i) z) :
    extDeriv (faradayForm E B) z =
      (-div3 B z) • wedge1 dx1Form (wedge1 dx2Form dx3Form) +
      ((curl3 E z - dtVec3 B z) 0) • wedge1 dx0Form (wedge1 dx2Form dx3Form) +
      (-(curl3 E z - dtVec3 B z) 1) • wedge1 dx0Form (wedge1 dx1Form dx3Form) +
      ((curl3 E z - dtVec3 B z) 2) • wedge1 dx0Form (wedge1 dx1Form dx2Form) := by
  set ω01 := wedge1 dx0Form dx1Form
  set ω02 := wedge1 dx0Form dx2Form
  set ω03 := wedge1 dx0Form dx3Form
  set ω23 := wedge1 dx2Form dx3Form
  set ω13 := wedge1 dx1Form dx3Form
  set ω12 := wedge1 dx1Form dx2Form
  have hsplit : faradayForm E B =
      (((((fun y ↦ (-E y 0) • ω01) - (fun y ↦ E y 1 • ω02)) -
        (fun y ↦ E y 2 • ω03)) - (fun y ↦ B y 0 • ω23)) +
        (fun y ↦ B y 1 • ω13)) - (fun y ↦ B y 2 • ω12) := by
    ext y v; simp [faradayForm_def, ω01, ω02, ω03, ω23, ω13, ω12]
  have hdE0 : DifferentiableAt ℝ (fun y ↦ -E y 0) z := (hE 0).neg
  have hd01 : DifferentiableAt ℝ (fun y ↦ (-E y 0) • ω01) z := hdE0.smul_const ω01
  have hd02 : DifferentiableAt ℝ (fun y ↦ E y 1 • ω02) z := (hE 1).smul_const ω02
  have hd03 : DifferentiableAt ℝ (fun y ↦ E y 2 • ω03) z := (hE 2).smul_const ω03
  have hd23 : DifferentiableAt ℝ (fun y ↦ B y 0 • ω23) z := (hB 0).smul_const ω23
  have hd13 : DifferentiableAt ℝ (fun y ↦ B y 1 • ω13) z := (hB 1).smul_const ω13
  have hd12 : DifferentiableAt ℝ (fun y ↦ B y 2 • ω12) z := (hB 2).smul_const ω12
  rw [hsplit,
    extDeriv_sub_form ((((hd01.sub hd02).sub hd03).sub hd23).add hd13) hd12,
    extDeriv_add (((hd01.sub hd02).sub hd03).sub hd23) hd13,
    extDeriv_sub_form ((hd01.sub hd02).sub hd03) hd23,
    extDeriv_sub_form (hd01.sub hd02) hd03,
    extDeriv_sub_form hd01 hd02,
    extDeriv_real_smul_const hdE0 ω01,
    extDeriv_real_smul_const (hE 1) ω02,
    extDeriv_real_smul_const (hE 2) ω03,
    extDeriv_real_smul_const (hB 0) ω23,
    extDeriv_real_smul_const (hB 1) ω13,
    extDeriv_real_smul_const (hB 2) ω12]
  have s0_01 : wedge1 dx0Form ω01 = 0 := wedge1_self _ _
  have s1_01 : wedge1 dx1Form ω01 = 0 := by
    rw [show ω01 = -wedge1 dx1Form dx0Form from wedge1_swap_one _ _,
      wedge1_neg_right_one, wedge1_self, neg_zero]
  have s0_02 : wedge1 dx0Form ω02 = 0 := wedge1_self _ _
  have s2_02 : wedge1 dx2Form ω02 = 0 := by
    rw [show ω02 = -wedge1 dx2Form dx0Form from wedge1_swap_one _ _,
      wedge1_neg_right_one, wedge1_self, neg_zero]
  have s0_03 : wedge1 dx0Form ω03 = 0 := wedge1_self _ _
  have s3_03 : wedge1 dx3Form ω03 = 0 := by
    rw [show ω03 = -wedge1 dx3Form dx0Form from wedge1_swap_one _ _,
      wedge1_neg_right_one, wedge1_self, neg_zero]
  have s2_23 : wedge1 dx2Form ω23 = 0 := wedge1_self _ _
  have s3_23 : wedge1 dx3Form ω23 = 0 := by
    rw [show ω23 = -wedge1 dx3Form dx2Form from wedge1_swap_one _ _,
      wedge1_neg_right_one, wedge1_self, neg_zero]
  have s1_13 : wedge1 dx1Form ω13 = 0 := wedge1_self _ _
  have s3_13 : wedge1 dx3Form ω13 = 0 := by
    rw [show ω13 = -wedge1 dx3Form dx1Form from wedge1_swap_one _ _,
      wedge1_neg_right_one, wedge1_self, neg_zero]
  have s1_12 : wedge1 dx1Form ω12 = 0 := wedge1_self _ _
  have s2_12 : wedge1 dx2Form ω12 = 0 := by
    rw [show ω12 = -wedge1 dx2Form dx1Form from wedge1_swap_one _ _,
      wedge1_neg_right_one, wedge1_self, neg_zero]
  have w201 : wedge1 dx2Form ω01 = wedge1 dx0Form ω12 := by
    dsimp only [ω01, ω12]
    rw [wedge1_wedge1_swap dx2Form dx0Form dx1Form,
      wedge1_swap_one dx2Form dx1Form, wedge1_neg_right_one, neg_neg]
  have w301 : wedge1 dx3Form ω01 = wedge1 dx0Form ω13 := by
    dsimp only [ω01, ω13]
    rw [wedge1_wedge1_swap dx3Form dx0Form dx1Form,
      wedge1_swap_one dx3Form dx1Form, wedge1_neg_right_one, neg_neg]
  have w102 : wedge1 dx1Form ω02 = -wedge1 dx0Form ω12 := wedge1_wedge1_swap _ _ _
  have w302 : wedge1 dx3Form ω02 = wedge1 dx0Form ω23 := by
    dsimp only [ω02, ω23]
    rw [wedge1_wedge1_swap dx3Form dx0Form dx2Form,
      wedge1_swap_one dx3Form dx2Form, wedge1_neg_right_one, neg_neg]
  have w103 : wedge1 dx1Form ω03 = -wedge1 dx0Form ω13 := wedge1_wedge1_swap _ _ _
  have w203 : wedge1 dx2Form ω03 = -wedge1 dx0Form ω23 := wedge1_wedge1_swap _ _ _
  have w023 : wedge1 dx0Form ω23 = wedge1 dx0Form (wedge1 dx2Form dx3Form) := rfl
  have w013 : wedge1 dx0Form ω13 = wedge1 dx0Form (wedge1 dx1Form dx3Form) := rfl
  have w012 : wedge1 dx0Form ω12 = wedge1 dx0Form (wedge1 dx1Form dx2Form) := rfl
  have w213 : wedge1 dx2Form ω13 = -wedge1 dx1Form (wedge1 dx2Form dx3Form) :=
    wedge1_wedge1_swap _ _ _
  have w312 : wedge1 dx3Form ω12 = wedge1 dx1Form (wedge1 dx2Form dx3Form) := by
    dsimp only [ω12]
    rw [wedge1_wedge1_swap dx3Form dx1Form dx2Form,
      wedge1_swap_one dx3Form dx2Form, wedge1_neg_right_one, neg_neg]
  simp only [s0_01, s1_01, s0_02, s2_02, s0_03, s3_03, s2_23, s3_23, s1_13, s3_13, s1_12, s2_12,
    w201, w301, w102, w302, w103, w203, w213, w312, w023, w013, w012,
    smul_zero, dx0Op_neg, dx1Op_neg, dx2Op_neg, dx3Op_neg,
    div3_def, curl3, dtVec3, vec3C_sub_apply,
    vec3CField_apply_zero, vec3CField_apply_one, vec3CField_apply_two]
  module

/-- **Equations (3.11)–(3.12) on the Faraday $2$-form (eq. (3.10))**:
Under the Minkowski metric $\mathrm{diag}(1,-1,-1,-1)$ (eq. (2.2), Example 2.9),
for $F = -dx_0 \wedge (E_1\,dx_1 + E_2\,dx_2 + E_3\,dx_3) - B_1\,dx_2 \wedge dx_3 +
B_2\,dx_1 \wedge dx_3 - B_3\,dx_1 \wedge dx_2$ (eq. (3.10)) and
$J = \rho\,dx_0 + J_1\,dx_1 + J_2\,dx_2 + J_3\,dx_3$ (eq. (3.9)), $dF = 0$ and
$\star_{\mathrm{Mink}} d\star_{\mathrm{Mink}} F = J$ are equivalent to
$\nabla \cdot \mathbf{B} = 0$, $\nabla \times \mathbf{E} - \partial_{x_0}\mathbf{B} = 0$,
$\nabla \cdot \mathbf{E} = \rho$, and $\nabla \times \mathbf{B} + \partial_{x_0}\mathbf{E} =
\mathbf{J}$ (matching `IsClassicalMaxwell E (-B) ρ (-J)`). -/
theorem isMinkMaxwell_faradayForm_iff
    {E B : C2 → Vec3C} {ρ : C2 → ℂ} {J : C2 → Vec3C}
    (hE : ∀ (i : Fin 3) (z : C2), DifferentiableAt ℝ (fun y ↦ E y i) z)
    (hB : ∀ (i : Fin 3) (z : C2), DifferentiableAt ℝ (fun y ↦ B y i) z) :
    IsMinkMaxwell (faradayForm E B) (currentOneForm ρ J) ↔
      (∀ z : C2, div3 B z = 0) ∧
      (∀ z : C2, curl3 E z - dtVec3 B z = 0) ∧
      (∀ z : C2, div3 E z = ρ z) ∧
      (∀ z : C2, curl3 B z + dtVec3 E z = J z) := by
  have hstar : (fun y ↦ hodgeMink2 (faradayForm E B y)) = faradayForm B (fun y ↦ -E y) :=
    funext (hodgeMink2_faradayForm E B)
  have hnegE : ∀ (i : Fin 3) (z : C2), DifferentiableAt ℝ (fun y ↦ (-E y) i) z :=
    fun i z ↦ (hE i z).neg
  have hi0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have hi1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have hi2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  rw [isMinkMaxwell_iff]
  constructor
  · rintro ⟨hbianchi, hamp⟩
    refine ⟨fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
    · have hz := hbianchi z
      rw [extDeriv_faradayForm E B (fun i ↦ hE i z) (fun i ↦ hB i z)] at hz
      obtain ⟨hdiv, _, _, _⟩ := real_3form_basis_inj hz
      linear_combination -hdiv
    · have hz := hbianchi z
      rw [extDeriv_faradayForm E B (fun i ↦ hE i z) (fun i ↦ hB i z)] at hz
      obtain ⟨_, hc0, hc1, hc2⟩ := real_3form_basis_inj hz
      ext i; fin_cases i
      · rw [hi0]; simp only [vec3C_zero_apply]; exact hc0
      · rw [hi1]; simp only [vec3C_zero_apply]; linear_combination -hc1
      · rw [hi2]; simp only [vec3C_zero_apply]; exact hc2
    · have hz := hamp z
      rw [hstar, extDeriv_faradayForm B (fun y ↦ -E y) (fun i ↦ hB i z) (fun i ↦ hnegE i z),
        hodgeMink3_real_basis, currentOneForm_def] at hz
      dsimp only at hz
      have hz' :
          (-div3 (fun y ↦ -E y) z) • dx0Form +
          ((curl3 B z - dtVec3 (fun y ↦ -E y) z) 0) • dx1Form +
          ((curl3 B z - dtVec3 (fun y ↦ -E y) z) 1) • dx2Form +
          ((curl3 B z - dtVec3 (fun y ↦ -E y) z) 2) • dx3Form =
          ρ z • dx0Form + J z 0 • dx1Form + J z 1 • dx2Form + J z 2 • dx3Form := by
        rw [← hz]; module
      obtain ⟨hρ, _, _, _⟩ := real_1form_basis_inj hz'
      have hdivE : div3 (fun y ↦ -E y) z = -div3 E z := by
        simp only [div3_def, vec3C_neg_apply, dx1Op_neg, dx2Op_neg, dx3Op_neg]; ring
      rw [hdivE, neg_neg] at hρ
      exact hρ
    · have hz := hamp z
      rw [hstar, extDeriv_faradayForm B (fun y ↦ -E y) (fun i ↦ hB i z) (fun i ↦ hnegE i z),
        hodgeMink3_real_basis, currentOneForm_def] at hz
      dsimp only at hz
      have hz' :
          (-div3 (fun y ↦ -E y) z) • dx0Form +
          ((curl3 B z - dtVec3 (fun y ↦ -E y) z) 0) • dx1Form +
          ((curl3 B z - dtVec3 (fun y ↦ -E y) z) 1) • dx2Form +
          ((curl3 B z - dtVec3 (fun y ↦ -E y) z) 2) • dx3Form =
          ρ z • dx0Form + J z 0 • dx1Form + J z 1 • dx2Form + J z 2 • dx3Form := by
        rw [← hz]; module
      obtain ⟨_, hJ0, hJ1, hJ2⟩ := real_1form_basis_inj hz'
      have hdtE0 : dtVec3 (fun y ↦ -E y) z 0 = -dtVec3 E z 0 := by simp [dtVec3, dx0Op_neg]
      have hdtE1 : dtVec3 (fun y ↦ -E y) z 1 = -dtVec3 E z 1 := by simp [dtVec3, dx0Op_neg]
      have hdtE2 : dtVec3 (fun y ↦ -E y) z 2 = -dtVec3 E z 2 := by simp [dtVec3, dx0Op_neg]
      ext i; fin_cases i
      · rw [hi0]; simp only [vec3C_sub_apply, vec3C_add_apply, hdtE0] at hJ0 ⊢
        linear_combination hJ0
      · rw [hi1]; simp only [vec3C_sub_apply, vec3C_add_apply, hdtE1] at hJ1 ⊢
        linear_combination hJ1
      · rw [hi2]; simp only [vec3C_sub_apply, vec3C_add_apply, hdtE2] at hJ2 ⊢
        linear_combination hJ2
  · rintro ⟨hdivB, hfar, hdivE, hamp⟩
    refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
    · rw [extDeriv_faradayForm E B (fun i ↦ hE i z) (fun i ↦ hB i z),
        hdivB z, hfar z]
      simp
    · rw [hstar, extDeriv_faradayForm B (fun y ↦ -E y) (fun i ↦ hB i z) (fun i ↦ hnegE i z),
        hodgeMink3_real_basis, currentOneForm_def]
      dsimp only
      have hdivE' : div3 (fun y ↦ -E y) z = -div3 E z := by
        simp only [div3_def, vec3C_neg_apply, dx1Op_neg, dx2Op_neg, dx3Op_neg]; ring
      have hdtE0 : dtVec3 (fun y ↦ -E y) z 0 = -dtVec3 E z 0 := by simp [dtVec3, dx0Op_neg]
      have hdtE1 : dtVec3 (fun y ↦ -E y) z 1 = -dtVec3 E z 1 := by simp [dtVec3, dx0Op_neg]
      have hdtE2 : dtVec3 (fun y ↦ -E y) z 2 = -dtVec3 E z 2 := by simp [dtVec3, dx0Op_neg]
      have hcurlB : curl3 B z - dtVec3 (fun y ↦ -E y) z = J z := by
        ext i; fin_cases i
        · rw [hi0]; have h0 := congr_fun (hamp z) 0
          simp only [vec3C_add_apply, vec3C_sub_apply, hdtE0] at h0 ⊢; linear_combination h0
        · rw [hi1]; have h1 := congr_fun (hamp z) 1
          simp only [vec3C_add_apply, vec3C_sub_apply, hdtE1] at h1 ⊢; linear_combination h1
        · rw [hi2]; have h2 := congr_fun (hamp z) 2
          simp only [vec3C_add_apply, vec3C_sub_apply, hdtE2] at h2 ⊢; linear_combination h2
      rw [hdivE', hdivE z, hcurlB]
      module

private theorem div3_neg (F : C2 → Vec3C) (z : C2) :
    div3 (fun y ↦ -F y) z = -div3 F z := by
  simp only [div3_def, vec3C_neg_apply, dx1Op_neg, dx2Op_neg, dx3Op_neg]; ring

private theorem curl3_neg (F : C2 → Vec3C) (z : C2) :
    curl3 (fun y ↦ -F y) z = -curl3 F z := by
  have hi0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have hi1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have hi2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  ext i; fin_cases i
  · rw [hi0]; simp [curl3, dx1Op_neg, dx2Op_neg, dx3Op_neg,
      vec3CField_apply_zero]; ring
  · rw [hi1]; simp [curl3, dx1Op_neg, dx2Op_neg, dx3Op_neg,
      vec3CField_apply_one]; ring
  · rw [hi2]; simp [curl3, dx1Op_neg, dx2Op_neg, dx3Op_neg,
      vec3CField_apply_two]; ring

private theorem dtVec3_neg (F : C2 → Vec3C) (z : C2) :
    dtVec3 (fun y ↦ -F y) z = -dtVec3 F z := by
  have hi0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have hi1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have hi2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  ext i; fin_cases i
  · rw [hi0]; simp [dtVec3, dx0Op_neg, vec3CField_apply_zero]
  · rw [hi1]; simp [dtVec3, dx0Op_neg, vec3CField_apply_one]
  · rw [hi2]; simp [dtVec3, dx0Op_neg, vec3CField_apply_two]

/-- **Source-free equivalence (eqs. (3.11)–(3.12) vs. (3.1a)–(3.1d) in vacuum)**: In vacuum
($\rho = 0$, $\mathbf{J} = 0$), `IsMinkVacuumMaxwell (faradayForm E B)` is equivalent to the
source-free classical Maxwell equations with $x_0$-reversed magnetic field
`IsClassicalMaxwell E (fun y ↦ -B y) 0 0`. -/
theorem isMinkVacuumMaxwell_faradayForm_iff_isClassicalVacuumMaxwell
    {E B : C2 → Vec3C}
    (hE : ∀ (i : Fin 3) (z : C2), DifferentiableAt ℝ (fun y ↦ E y i) z)
    (hB : ∀ (i : Fin 3) (z : C2), DifferentiableAt ℝ (fun y ↦ B y i) z) :
    IsMinkVacuumMaxwell (faradayForm E B) ↔ IsClassicalMaxwell E (fun y ↦ -B y) 0 0 := by
  have h0 : currentOneForm (0 : C2 → ℂ) (0 : C2 → Vec3C) = 0 := by
    ext z v; simp [currentOneForm_def]
  rw [isMinkVacuumMaxwell_iff, ← h0, isMinkMaxwell_faradayForm_iff hE hB]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun z ↦ ?_, fun z ↦ ?_, h3, fun z ↦ ?_⟩
    · rw [div3_neg, h1 z, neg_zero]
    · rw [dtVec3_neg, ← sub_eq_add_neg]; exact h2 z
    · rw [curl3_neg, ← neg_add', h4 z]; ext i; simp
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun z ↦ ?_, fun z ↦ ?_, h3, fun z ↦ ?_⟩
    · have h1' := h1 z; rw [div3_neg] at h1'; exact neg_eq_zero.mp h1'
    · have h2' := h2 z; rw [dtVec3_neg, ← sub_eq_add_neg] at h2'; exact h2'
    · have h4' := h4 z; rw [curl3_neg, ← neg_add'] at h4'; exact neg_eq_zero.mp h4'

/-- **Sign counterexample for eqs. (3.1a)–(3.1d) vs. eqs. (3.11)–(3.12)**: Under the Faraday
$2$-form of eq. (3.10) and Minkowski Hodge star of Example 2.9, any classical solution
$(\mathbf{E}, \mathbf{B}, \rho, \mathbf{J})$ with time-varying electric field
$\partial_{x_0}\mathbf{E}(z) \neq 0$ fails $\star_{\mathrm{Mink}} d\star_{\mathrm{Mink}} F = J$. -/
theorem eq_3_19_current_sign_counterexample
    {E B : C2 → Vec3C} {ρ : C2 → ℂ} {J : C2 → Vec3C}
    (hE : ∀ (i : Fin 3) (z : C2), DifferentiableAt ℝ (fun y ↦ E y i) z)
    (hB : ∀ (i : Fin 3) (z : C2), DifferentiableAt ℝ (fun y ↦ B y i) z)
    (hcl : IsClassicalMaxwell E B ρ J) {z : C2} (hdtE : dtVec3 E z ≠ 0) :
    ¬ IsMinkMaxwell (faradayForm E B) (currentOneForm ρ J) := by
  have hi0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have hi1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have hi2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  intro hm
  have h4 := ((isMinkMaxwell_faradayForm_iff hE hB).mp hm).2.2.2 z
  have hamp := hcl.2.2.2 z
  apply hdtE
  ext i; fin_cases i
  · rw [hi0]; have c1 := congr_fun h4 0; have c2 := congr_fun hamp 0
    simp only [vec3C_add_apply, vec3C_sub_apply, vec3C_zero_apply] at c1 c2 ⊢
    linear_combination (1 / 2 : ℂ) * c1 - (1 / 2 : ℂ) * c2
  · rw [hi1]; have c1 := congr_fun h4 1; have c2 := congr_fun hamp 1
    simp only [vec3C_add_apply, vec3C_sub_apply, vec3C_zero_apply] at c1 c2 ⊢
    linear_combination (1 / 2 : ℂ) * c1 - (1 / 2 : ℂ) * c2
  · rw [hi2]; have c1 := congr_fun h4 2; have c2 := congr_fun hamp 2
    simp only [vec3C_add_apply, vec3C_sub_apply, vec3C_zero_apply] at c1 c2 ⊢
    linear_combination (1 / 2 : ℂ) * c1 - (1 / 2 : ℂ) * c2

private theorem differentiableAt_extDeriv_of_contDiff {n : ℕ} {ω : FormFieldC2 n}
    (hω : ContDiff ℝ 2 ω) (z : C2) :
    DifferentiableAt ℝ (extDeriv ω) z := by
  have h2 : ContDiffAt ℝ 2 ω z := hω.contDiffAt
  have hdf : DifferentiableAt ℝ (fderiv ℝ ω) z :=
    (h2.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt one_ne_zero
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ C2 ℂ (n := n)).differentiableAt.comp
    z hdf

/-- **Remark 3.1** (Euclidean case): In vacuum ($J = 0$), every Euclidean self-dual or
anti-self-dual exact $2$-form $F_\omega = d\omega$ solves the source-free Maxwell equations. -/
theorem remark_3_1_eucl_selfDual {ω : FormFieldC2 1} (hω : ContDiff ℝ 2 ω)
    (hsd : ∀ z : C2, IsEuclSelfDual2 (extDeriv ω z)) :
    IsEuclVacuumMaxwell (extDeriv ω) := by
  refine ⟨fun z ↦ extDeriv_extDeriv_apply (hω.contDiffAt (x := z)) (by simp), fun z ↦ ?_⟩
  have hstar : (fun y ↦ hodgeEucl2 (extDeriv ω y)) = extDeriv ω := funext hsd
  rw [hstar, extDeriv_extDeriv_apply (hω.contDiffAt (x := z)) (by simp), Pi.zero_apply]
  exact hodgeEucl3_zero

theorem remark_3_1_eucl_antiSelfDual {ω : FormFieldC2 1} (hω : ContDiff ℝ 2 ω)
    (hasd : ∀ z : C2, IsEuclAntiSelfDual2 (extDeriv ω z)) :
    IsEuclVacuumMaxwell (extDeriv ω) := by
  refine ⟨fun z ↦ extDeriv_extDeriv_apply (hω.contDiffAt (x := z)) (by simp), fun z ↦ ?_⟩
  have hstar : (fun y ↦ hodgeEucl2 (extDeriv ω y)) = fun y ↦ (-1 : ℂ) • extDeriv ω y := by
    ext y v; rw [hasd y]; simp
  rw [hstar, extDeriv_complex_smul (-1) (differentiableAt_extDeriv_of_contDiff hω z),
    extDeriv_extDeriv_apply (hω.contDiffAt (x := z)) (by simp), Pi.zero_apply, smul_zero]
  exact hodgeEucl3_zero

/-- **Remark 3.1** (Minkowski case): In vacuum ($J = 0$), every Minkowski self-dual or
anti-self-dual exact $2$-form $F_\omega = d\omega$ solves the source-free Maxwell equations. -/
theorem remark_3_1_mink_selfDual {ω : FormFieldC2 1} (hω : ContDiff ℝ 2 ω)
    (hsd : ∀ z : C2, IsMinkSelfDual2 (extDeriv ω z)) :
    IsMinkVacuumMaxwell (extDeriv ω) := by
  refine ⟨fun z ↦ extDeriv_extDeriv_apply (hω.contDiffAt (x := z)) (by simp), fun z ↦ ?_⟩
  have hstar : (fun y ↦ hodgeMink2 (extDeriv ω y)) = fun y ↦ Complex.I • extDeriv ω y :=
    funext hsd
  rw [hstar, extDeriv_complex_smul Complex.I (differentiableAt_extDeriv_of_contDiff hω z),
    extDeriv_extDeriv_apply (hω.contDiffAt (x := z)) (by simp), Pi.zero_apply, smul_zero]
  exact hodgeMink3_zero

theorem remark_3_1_mink_antiSelfDual {ω : FormFieldC2 1} (hω : ContDiff ℝ 2 ω)
    (hasd : ∀ z : C2, IsMinkAntiSelfDual2 (extDeriv ω z)) :
    IsMinkVacuumMaxwell (extDeriv ω) := by
  refine ⟨fun z ↦ extDeriv_extDeriv_apply (hω.contDiffAt (x := z)) (by simp), fun z ↦ ?_⟩
  have hstar : (fun y ↦ hodgeMink2 (extDeriv ω y)) = fun y ↦ (-Complex.I) • extDeriv ω y :=
    funext hasd
  rw [hstar, extDeriv_complex_smul (-Complex.I) (differentiableAt_extDeriv_of_contDiff hω z),
    extDeriv_extDeriv_apply (hω.contDiffAt (x := z)) (by simp), Pi.zero_apply, smul_zero]
  exact hodgeMink3_zero

end DifferentialFormMaxwell

/-! ### 3. Complex Potential $\omega$, Curvature $F_\omega = d\omega$, and $\mathbf{E}, \mathbf{B}$
-/

section ComplexPotential

/-- Complex potential (connection) $1$-form (eq. (4.1)):
$\omega(z) = f_1(z)\,dz_1 + f_2(z)\,dz_2 + f_{\bar{1}}(z)\,d\bar{z}_1 +
f_{\bar{2}}(z)\,d\bar{z}_2$. -/
def complexPotentialForm (f₁ f₂ fb₁ fb₂ : C2 → ℂ) : FormFieldC2 1 := fun z ↦
  f₁ z • dz1Form + f₂ z • dz2Form + fb₁ z • dzBar1Form + fb₂ z • dzBar2Form

/-- Definitional unfolding for `complexPotentialForm`. -/
theorem complexPotentialForm_def (f₁ f₂ fb₁ fb₂ : C2 → ℂ) :
    complexPotentialForm f₁ f₂ fb₁ fb₂ = fun z ↦
      f₁ z • dz1Form + f₂ z • dz2Form + fb₁ z • dzBar1Form + fb₂ z • dzBar2Form := rfl

/-- Curvature component $F_{12} = \partial_1 f_2 - \partial_2 f_1$ (eqs. (4.2), (4.4)). -/
def F12 (f₁ f₂ : C2 → ℂ) (z : C2) : ℂ := del1 f₂ z - del2 f₁ z

/-- Curvature component $F_{\bar{1}\bar{2}} = \bar{\partial}_1 f_{\bar{2}} -
\bar{\partial}_2 f_{\bar{1}}$ (eqs. (4.2), (4.4)). -/
def Fb1b2 (fb₁ fb₂ : C2 → ℂ) (z : C2) : ℂ := delBar1 fb₂ z - delBar2 fb₁ z

/-- Curvature component $F_{1\bar{1}} = \partial_1 f_{\bar{1}} - \bar{\partial}_1 f_1$
(eqs. (4.2), (4.4)). -/
def F1b1 (f₁ fb₁ : C2 → ℂ) (z : C2) : ℂ := del1 fb₁ z - delBar1 f₁ z

/-- Curvature component $F_{2\bar{2}} = \partial_2 f_{\bar{2}} - \bar{\partial}_2 f_2$
(eqs. (4.2), (4.4)). -/
def F2b2 (f₂ fb₂ : C2 → ℂ) (z : C2) : ℂ := del2 fb₂ z - delBar2 f₂ z

/-- Curvature component $F_{1\bar{2}} = \partial_1 f_{\bar{2}} - \bar{\partial}_2 f_1$
(eqs. (4.2), (4.4)). -/
def F1b2 (f₁ fb₂ : C2 → ℂ) (z : C2) : ℂ := del1 fb₂ z - delBar2 f₁ z

/-- Curvature component $F_{2\bar{1}} = \partial_2 f_{\bar{1}} - \bar{\partial}_1 f_2$
(eqs. (4.2), (4.4)). -/
def F2b1 (f₂ fb₁ : C2 → ℂ) (z : C2) : ℂ := del2 fb₁ z - delBar1 f₂ z

/-- Curvature $2$-form $F_\omega$ in the canonical complex basis (eqs. (4.2), (4.4)). -/
def curvatureForm (f₁ f₂ fb₁ fb₂ : C2 → ℂ) : FormFieldC2 2 := fun z ↦
  F12 f₁ f₂ z • dz1_dz2 +
  Fb1b2 fb₁ fb₂ z • dzBar1_dzBar2 +
  F1b1 f₁ fb₁ z • dz1_dzBar1 +
  F2b2 f₂ fb₂ z • dz2_dzBar2 +
  F1b2 f₁ fb₂ z • dz1_dzBar2 +
  F2b1 f₂ fb₁ z • dz2_dzBar1

/-- Definitional unfolding for `F12`. -/
theorem F12_def (f₁ f₂ : C2 → ℂ) (z : C2) : F12 f₁ f₂ z = del1 f₂ z - del2 f₁ z := rfl

/-- Definitional unfolding for `Fb1b2`. -/
theorem Fb1b2_def (fb₁ fb₂ : C2 → ℂ) (z : C2) :
    Fb1b2 fb₁ fb₂ z = delBar1 fb₂ z - delBar2 fb₁ z := rfl

/-- Definitional unfolding for `F1b1`. -/
theorem F1b1_def (f₁ fb₁ : C2 → ℂ) (z : C2) : F1b1 f₁ fb₁ z = del1 fb₁ z - delBar1 f₁ z := rfl

/-- Definitional unfolding for `F2b2`. -/
theorem F2b2_def (f₂ fb₂ : C2 → ℂ) (z : C2) : F2b2 f₂ fb₂ z = del2 fb₂ z - delBar2 f₂ z := rfl

/-- Definitional unfolding for `F1b2`. -/
theorem F1b2_def (f₁ fb₂ : C2 → ℂ) (z : C2) : F1b2 f₁ fb₂ z = del1 fb₂ z - delBar2 f₁ z := rfl

/-- Definitional unfolding for `F2b1`. -/
theorem F2b1_def (f₂ fb₁ : C2 → ℂ) (z : C2) : F2b1 f₂ fb₁ z = del2 fb₁ z - delBar1 f₂ z := rfl

/-- Definitional unfolding for `curvatureForm`. -/
theorem curvatureForm_def (f₁ f₂ fb₁ fb₂ : C2 → ℂ) :
    curvatureForm f₁ f₂ fb₁ fb₂ = fun z ↦
      F12 f₁ f₂ z • dz1_dz2 +
      Fb1b2 fb₁ fb₂ z • dzBar1_dzBar2 +
      F1b1 f₁ fb₁ z • dz1_dzBar1 +
      F2b2 f₂ fb₂ z • dz2_dzBar2 +
      F1b2 f₁ fb₂ z • dz1_dzBar2 +
      F2b1 f₂ fb₁ z • dz2_dzBar1 := rfl

/-- **Equation (4.2)**: For differentiable potentials $f_1, f_2, f_{\bar{1}}, f_{\bar{2}}$,
$d\omega = F_\omega$. -/
theorem extDeriv_complexPotentialForm {f₁ f₂ fb₁ fb₂ : C2 → ℂ} {z : C2}
    (hf₁ : DifferentiableAt ℝ f₁ z) (hf₂ : DifferentiableAt ℝ f₂ z)
    (hfb₁ : DifferentiableAt ℝ fb₁ z) (hfb₂ : DifferentiableAt ℝ fb₂ z) :
    extDeriv (complexPotentialForm f₁ f₂ fb₁ fb₂) z = curvatureForm f₁ f₂ fb₁ fb₂ z := by
  have hsplit : complexPotentialForm f₁ f₂ fb₁ fb₂ =
      ((fun y ↦ f₁ y • dz1Form) + (fun y ↦ f₂ y • dz2Form)) +
      ((fun y ↦ fb₁ y • dzBar1Form) + (fun y ↦ fb₂ y • dzBar2Form)) := by
    ext y v; simp [complexPotentialForm, add_assoc]
  rw [hsplit,
    extDeriv_add ((hf₁.smul_const dz1Form).add (hf₂.smul_const dz2Form))
      ((hfb₁.smul_const dzBar1Form).add (hfb₂.smul_const dzBar2Form)),
    extDeriv_add (hf₁.smul_const dz1Form) (hf₂.smul_const dz2Form),
    extDeriv_add (hfb₁.smul_const dzBar1Form) (hfb₂.smul_const dzBar2Form),
    extDeriv_complex_smul_const hf₁ dz1Form, extDeriv_complex_smul_const hf₂ dz2Form,
    extDeriv_complex_smul_const hfb₁ dzBar1Form, extDeriv_complex_smul_const hfb₂ dzBar2Form]
  have h21 : wedge1 dz2Form dz1Form = -dz1_dz2 := wedge1_swap_one dz2Form dz1Form
  have hb11 : wedge1 dzBar1Form dz1Form = -dz1_dzBar1 := wedge1_swap_one dzBar1Form dz1Form
  have hb21 : wedge1 dzBar2Form dz1Form = -dz1_dzBar2 := wedge1_swap_one dzBar2Form dz1Form
  have hb12 : wedge1 dzBar1Form dz2Form = -dz2_dzBar1 := wedge1_swap_one dzBar1Form dz2Form
  have hb22 : wedge1 dzBar2Form dz2Form = -dz2_dzBar2 := wedge1_swap_one dzBar2Form dz2Form
  have hb2b1 : wedge1 dzBar2Form dzBar1Form = -dzBar1_dzBar2 :=
    wedge1_swap_one dzBar2Form dzBar1Form
  simp only [wedge1_self_one, smul_zero, h21, hb11, hb21, hb12, hb22, hb2b1,
    dz1_dz2_def, dz1_dzBar1_def, dz1_dzBar2_def, dz2_dzBar1_def, dz2_dzBar2_def, dzBar1_dzBar2_def,
    curvatureForm, F12, Fb1b2, F1b1, F2b2, F1b2, F2b1]
  module

/-- Electric field $\mathbf{E} = (E_1, E_2, E_3) : \mathbb{C}^2 \to \mathbb{C}^3$ extracted from
the complex potential $\omega$ (eq. (4.3) / lines 504–506):
$E_1 = 2i\,F_{1\bar{1}}$,
$E_2 = -(F_{12} + F_{\bar{1}\bar{2}} + F_{1\bar{2}} - F_{2\bar{1}})$,
$E_3 = -i(F_{12} - F_{\bar{1}\bar{2}} - F_{1\bar{2}} - F_{2\bar{1}})$. -/
def electricField (f₁ f₂ fb₁ fb₂ : C2 → ℂ) : C2 → Vec3C :=
  vec3CField
    (fun z ↦ 2 * Complex.I * F1b1 f₁ fb₁ z)
    (fun z ↦ -(F12 f₁ f₂ z + Fb1b2 fb₁ fb₂ z + F1b2 f₁ fb₂ z - F2b1 f₂ fb₁ z))
    (fun z ↦ -Complex.I * (F12 f₁ f₂ z - Fb1b2 fb₁ fb₂ z - F1b2 f₁ fb₂ z - F2b1 f₂ fb₁ z))

/-- Definitional unfolding for `electricField`. -/
theorem electricField_def (f₁ f₂ fb₁ fb₂ : C2 → ℂ) :
    electricField f₁ f₂ fb₁ fb₂ =
      vec3CField
        (fun z ↦ 2 * Complex.I * F1b1 f₁ fb₁ z)
        (fun z ↦ -(F12 f₁ f₂ z + Fb1b2 fb₁ fb₂ z + F1b2 f₁ fb₂ z - F2b1 f₂ fb₁ z))
        (fun z ↦ -Complex.I * (F12 f₁ f₂ z - Fb1b2 fb₁ fb₂ z - F1b2 f₁ fb₂ z - F2b1 f₂ fb₁ z)) :=
  rfl

/-- Magnetic field $\mathbf{B} = (B_1, B_2, B_3) : \mathbb{C}^2 \to \mathbb{C}^3$ extracted from
the complex potential $\omega$ (eq. (4.3) / lines 507–509):
$B_1 = 2i\,F_{2\bar{2}}$,
$B_2 = -F_{12} - F_{\bar{1}\bar{2}} + F_{1\bar{2}} - F_{2\bar{1}}$,
$B_3 = -i(F_{12} - F_{\bar{1}\bar{2}} + F_{1\bar{2}} + F_{2\bar{1}})$. -/
def magneticField (f₁ f₂ fb₁ fb₂ : C2 → ℂ) : C2 → Vec3C :=
  vec3CField
    (fun z ↦ 2 * Complex.I * F2b2 f₂ fb₂ z)
    (fun z ↦ -F12 f₁ f₂ z - Fb1b2 fb₁ fb₂ z + F1b2 f₁ fb₂ z - F2b1 f₂ fb₁ z)
    (fun z ↦ -Complex.I * (F12 f₁ f₂ z - Fb1b2 fb₁ fb₂ z + F1b2 f₁ fb₂ z + F2b1 f₂ fb₁ z))

/-- Definitional unfolding for `magneticField`. -/
theorem magneticField_def (f₁ f₂ fb₁ fb₂ : C2 → ℂ) :
    magneticField f₁ f₂ fb₁ fb₂ =
      vec3CField
        (fun z ↦ 2 * Complex.I * F2b2 f₂ fb₂ z)
        (fun z ↦ -F12 f₁ f₂ z - Fb1b2 fb₁ fb₂ z + F1b2 f₁ fb₂ z - F2b1 f₂ fb₁ z)
        (fun z ↦ -Complex.I * (F12 f₁ f₂ z - Fb1b2 fb₁ fb₂ z + F1b2 f₁ fb₂ z + F2b1 f₂ fb₁ z)) :=
  rfl

private theorem dz1_dz2_eq_real :
    dz1_dz2 = wedge1 dx0Form dx2Form + Complex.I • wedge1 dx0Form dx3Form +
      Complex.I • wedge1 dx1Form dx2Form - wedge1 dx1Form dx3Form := by
  ext v
  have hv : v = ![v 0, v 1] := by ext j; fin_cases j <;> rfl
  rw [hv]
  simp only [dz1_dz2_def, dz1Form_def, dz2Form_def, wedge1_two_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring_nf; simp only [Complex.I_sq]; ring

private theorem dzBar1_dzBar2_eq_real :
    dzBar1_dzBar2 = wedge1 dx0Form dx2Form - Complex.I • wedge1 dx0Form dx3Form -
      Complex.I • wedge1 dx1Form dx2Form - wedge1 dx1Form dx3Form := by
  ext v
  have hv : v = ![v 0, v 1] := by ext j; fin_cases j <;> rfl
  rw [hv]
  simp only [dzBar1_dzBar2_def, dzBar1Form_def, dzBar2Form_def, wedge1_two_apply,
    ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring_nf; simp only [Complex.I_sq]; ring

private theorem dz1_dzBar2_eq_real :
    dz1_dzBar2 = wedge1 dx0Form dx2Form - Complex.I • wedge1 dx0Form dx3Form +
      Complex.I • wedge1 dx1Form dx2Form + wedge1 dx1Form dx3Form := by
  ext v
  have hv : v = ![v 0, v 1] := by ext j; fin_cases j <;> rfl
  rw [hv]
  simp only [dz1_dzBar2_def, dz1Form_def, dzBar2Form_def, wedge1_two_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring_nf; simp only [Complex.I_sq]; ring

private theorem dz2_dzBar1_eq_real :
    dz2_dzBar1 = -wedge1 dx0Form dx2Form - Complex.I • wedge1 dx0Form dx3Form +
      Complex.I • wedge1 dx1Form dx2Form - wedge1 dx1Form dx3Form := by
  ext v
  have hv : v = ![v 0, v 1] := by ext j; fin_cases j <;> rfl
  rw [hv]
  simp only [dz2_dzBar1_def, dz2Form_def, dzBar1Form_def, wedge1_two_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.neg_apply, smul_eq_mul]
  ring_nf; simp only [Complex.I_sq]; ring

/-- **Equation (4.3)**: Real $2$-form expansion of $F_\omega$ matching the Faraday $2$-form
`faradayForm (electricField f₁ f₂ fb₁ fb₂) (magneticField f₁ f₂ fb₁ fb₂)`. -/
theorem curvatureForm_eq_faradayForm (f₁ f₂ fb₁ fb₂ : C2 → ℂ) :
    curvatureForm f₁ f₂ fb₁ fb₂ =
      faradayForm (electricField f₁ f₂ fb₁ fb₂) (magneticField f₁ f₂ fb₁ fb₂) := by
  ext z v
  simp only [curvatureForm, faradayForm, electricField, magneticField,
    vec3CField_apply_zero, vec3CField_apply_one, vec3CField_apply_two,
    dz1_dzBar1_eq_real, dz2_dzBar2_eq_real, dz1_dz2_eq_real, dzBar1_dzBar2_eq_real,
    dz1_dzBar2_eq_real, dz2_dzBar1_eq_real,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.neg_apply, smul_eq_mul]
  ring_nf

/-- Spatial Hermitian inner product $\langle \mathbf{E}, \mathbf{B} \rangle =
E_1 \overline{B_1} + E_2 \overline{B_2} + E_3 \overline{B_3}$ (line 514). -/
def ebInner (E B : Vec3C) : ℂ :=
  E 0 * star (B 0) + E 1 * star (B 1) + E 2 * star (B 2)

/-- Definitional unfolding for `ebInner`. -/
theorem ebInner_def (E B : Vec3C) :
    ebInner E B = E 0 * star (B 0) + E 1 * star (B 1) + E 2 * star (B 2) := rfl

/-- Electromagnetic energy density $\frac{1}{2}(|\mathbf{E}|^2 + |\mathbf{B}|^2) =
\frac{1}{2}\sum_{j=1}^3 (|E_j|^2 + |B_j|^2)$ (line 515). -/
def ebEnergyDensity (E B : Vec3C) : ℝ :=
  (1 / 2 : ℝ) * (Complex.normSq (E 0) + Complex.normSq (E 1) + Complex.normSq (E 2) +
    Complex.normSq (B 0) + Complex.normSq (B 1) + Complex.normSq (B 2))

/-- Definitional unfolding for `ebEnergyDensity`. -/
theorem ebEnergyDensity_def (E B : Vec3C) :
    ebEnergyDensity E B =
      (1 / 2 : ℝ) * (Complex.normSq (E 0) + Complex.normSq (E 1) + Complex.normSq (E 2) +
        Complex.normSq (B 0) + Complex.normSq (B 1) + Complex.normSq (B 2)) := rfl

/-- **Equation (4.5)** (`\label{eq:angle}`):
$\langle \mathbf{E}, \mathbf{B} \rangle = 4 F_{1\bar{1}}\overline{F_{2\bar{2}}} +
2\left[(F_{12} - F_{2\bar{1}})(\overline{F_{12} + F_{2\bar{1}}}) +
(F_{\bar{1}\bar{2}} + F_{1\bar{2}})(\overline{F_{\bar{1}\bar{2}} - F_{1\bar{2}}})\right]$. -/
theorem ebInner_eq (f₁ f₂ fb₁ fb₂ : C2 → ℂ) (z : C2) :
    ebInner (electricField f₁ f₂ fb₁ fb₂ z) (magneticField f₁ f₂ fb₁ fb₂ z) =
      4 * F1b1 f₁ fb₁ z * star (F2b2 f₂ fb₂ z) +
      2 * ((F12 f₁ f₂ z - F2b1 f₂ fb₁ z) * star (F12 f₁ f₂ z + F2b1 f₂ fb₁ z) +
           (Fb1b2 fb₁ fb₂ z + F1b2 f₁ fb₂ z) * star (Fb1b2 fb₁ fb₂ z - F1b2 f₁ fb₂ z)) := by
  simp only [ebInner, electricField, magneticField, vec3CField_apply_zero,
    vec3CField_apply_one, vec3CField_apply_two, star_mul, star_add, star_sub, star_neg,
    Complex.star_def, Complex.conj_I, Complex.conj_ofNat]
  ring_nf; simp only [Complex.I_sq]; ring

/-- **Equation (4.6)** (`\label{eq:energy}`):
$\frac{1}{2}(|\mathbf{E}|^2 + |\mathbf{B}|^2) = 2\left(|F_{12}|^2 + |F_{\bar{1}\bar{2}}|^2 +
|F_{1\bar{1}}|^2 + |F_{1\bar{2}}|^2 + |F_{2\bar{1}}|^2 + |F_{2\bar{2}}|^2\right)$. -/
theorem ebEnergyDensity_eq (f₁ f₂ fb₁ fb₂ : C2 → ℂ) (z : C2) :
    ebEnergyDensity (electricField f₁ f₂ fb₁ fb₂ z) (magneticField f₁ f₂ fb₁ fb₂ z) =
      2 * (Complex.normSq (F12 f₁ f₂ z) + Complex.normSq (Fb1b2 fb₁ fb₂ z) +
        Complex.normSq (F1b1 f₁ fb₁ z) + Complex.normSq (F1b2 f₁ fb₂ z) +
        Complex.normSq (F2b1 f₂ fb₁ z) + Complex.normSq (F2b2 f₂ fb₂ z)) := by
  apply Complex.ofReal_injective
  simp only [ebEnergyDensity, electricField, magneticField, vec3CField_apply_zero,
    vec3CField_apply_one, vec3CField_apply_two, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.normSq_eq_conj_mul_self]
  simp only [starRingEnd_apply]
  simp only [star_mul, star_add, star_sub, star_neg, Complex.star_def,
    Complex.conj_I, Complex.conj_ofNat]
  ring_nf; simp only [Complex.I_sq]; ring

private theorem delBar1_conj_aux {f : C2 → ℂ} {z : C2} (hf : DifferentiableAt ℝ f z) :
    delBar1 (fun y ↦ star (f y)) z = star (del1 f z) := by
  have h1 := del1_conj (Complex.conjCLE.differentiableAt.comp z hf)
  have h2 : (fun y ↦ star ((Complex.conjCLE ∘ f) y)) = f := funext fun y ↦ star_star (f y)
  rw [h2] at h1
  have h3 := congr_arg star h1.symm
  rwa [star_star] at h3

private theorem delBar2_conj_aux {f : C2 → ℂ} {z : C2} (hf : DifferentiableAt ℝ f z) :
    delBar2 (fun y ↦ star (f y)) z = star (del2 f z) := by
  have h1 := del2_conj (Complex.conjCLE.differentiableAt.comp z hf)
  have h2 : (fun y ↦ star ((Complex.conjCLE ∘ f) y)) = f := funext fun y ↦ star_star (f y)
  rw [h2] at h1
  have h3 := congr_arg star h1.symm
  rwa [star_star] at h3

/-- **Reality properties (lines 530–534)**: When $f_{\bar{j}} = \overline{f_j}$ ($j = 1, 2$),
$F_{\bar{1}\bar{2}} = \overline{F_{12}}$, $F_{1\bar{2}} = -\overline{F_{2\bar{1}}}$,
$\overline{F_{j\bar{j}}} = -F_{j\bar{j}}$, and **Equation (4.7)** (`\label{rangle}`) holds:
$\langle \mathbf{E}, \mathbf{B} \rangle = 4(F_{1\bar{1}}\overline{F_{2\bar{2}}} +
|F_{12}|^2 - |F_{2\bar{1}}|^2)$. -/
theorem realPotential_curvature_symm {f₁ f₂ fb₁ fb₂ : C2 → ℂ}
    (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂)
    (hreal : IsRealPotential f₁ f₂ fb₁ fb₂) (z : C2) :
    Fb1b2 fb₁ fb₂ z = star (F12 f₁ f₂ z) ∧
    F1b2 f₁ fb₂ z = -star (F2b1 f₂ fb₁ z) ∧
    star (F1b1 f₁ fb₁ z) = -F1b1 f₁ fb₁ z ∧
    star (F2b2 f₂ fb₂ z) = -F2b2 f₂ fb₂ z := by
  have hfb₁ : fb₁ = fun y ↦ star (f₁ y) := funext hreal.1
  have hfb₂ : fb₂ = fun y ↦ star (f₂ y) := funext hreal.2
  rw [hfb₁, hfb₂]
  simp only [Fb1b2, F12, F1b2, F2b1, F1b1, F2b2,
    delBar1_conj_aux (hf₂ z), delBar2_conj_aux (hf₁ z),
    del1_conj (hf₂ z), del1_conj (hf₁ z), del2_conj (hf₁ z), del2_conj (hf₂ z),
    star_sub, star_star]
  refine ⟨trivial, ?_, ?_, ?_⟩ <;> ring

theorem ebInner_realPotential {f₁ f₂ fb₁ fb₂ : C2 → ℂ}
    (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂)
    (hreal : IsRealPotential f₁ f₂ fb₁ fb₂) (z : C2) :
    ebInner (electricField f₁ f₂ fb₁ fb₂ z) (magneticField f₁ f₂ fb₁ fb₂ z) =
      4 * (F1b1 f₁ fb₁ z * star (F2b2 f₂ fb₂ z) +
        (Complex.normSq (F12 f₁ f₂ z) : ℂ) - (Complex.normSq (F2b1 f₂ fb₁ z) : ℂ)) := by
  obtain ⟨h12, h1b2, _, _⟩ := realPotential_curvature_symm hf₁ hf₂ hreal z
  rw [ebInner_eq, h12, h1b2, Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
  simp only [starRingEnd_apply]
  simp only [star_star, star_neg, star_sub, star_add]
  ring

end ComplexPotential

end

end Papers.arxiv_2101_09534
