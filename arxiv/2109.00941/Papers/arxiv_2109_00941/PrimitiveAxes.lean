/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Rowen, Yoav Segev, "Axes in
   non-associative algebras", arXiv:2109.00941, https://arxiv.org/abs/2109.00941. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
module

public import Papers.arxiv_2109_00941.Defs

/-!
# Properties of Primitive Axes of Type $(\lambda, \delta)$

Basic multiplication identities, annihilation of products between distinct primitive axes,
characterization of central primitive axes, and the General Seress' Lemma in non-associative
algebras over a field `F`.

## Main declarations

- `axis_mul_smul_self`, `axis_mul_mem_span_of_mem_zeroOne`, `map_leftMul_span_sup_zero`,
  `axis_mul_eq`, `axisLeftCompLam_eq`, `axis_mul_axis_mul_eq`, `axisLeftCompZero_eq`,
  `rightCompZeroFormula_mem`, `rightCompZeroFormula_eq_sum`, `axis_mul_mul_axis_eq`,
  `axisCompLamDel_eq_formula`: elementary multiplication identities and explicit projection
  formulas for a primitive axis of type $(\lambda, \delta)$.
- `idempotent_mul_rightAxis_not_mem_span_or_eq_zero`,
  `primitiveLeftAxis_mul_rightAxis_eq_zero_or_comp_ne_zero`, `jordanAxis_compLamDel_sq_eq_zero`:
  annihilation results for products with a primitive right axis and self-contained proof that
  $b_{\lambda, \delta}^2 = 0$ for a Jordan-type axis $a$ with $\lambda \ne \delta$.
- `mem_center_iff_jordanTypeAxis`, `commute_primitiveAxes_mul_eq_zero_or_eq`,
  `IsJordanTypeAxis.commute_all_or_mul_eq_zero`: characterization of central primitive axes and
  dichotomy for commuting primitive axes.
- `seress_left_of_decomp`, `seress_left`, `seress_left_of_type`, `seress_right_of_decomp`,
  `seress_right`, `seress_right_of_type`: left and repaired right General Seress' Lemma.

## Source correspondence

- `main.tex` (`arXiv:2109.00941`, Section 2.3):
  - Lemma 2.10 (`\label{lem some computations}`, `ll. 970–1010`): `axis_mul_smul_self`,
    `axis_mul_mem_span_of_mem_zeroOne`, `map_leftMul_span_sup_zero`, `axis_mul_eq`,
    `axisLeftCompLam_eq`, `axis_mul_axis_mul_eq`, `axisLeftCompZero_eq`,
    `rightCompZeroFormula_mem`, `rightCompZeroFormula_eq_sum`, `axis_mul_mul_axis_eq`,
    `axisCompLamDel_eq_formula`
  - Lemma 2.11 (`\label{lem 1.660}`, `ll. 1014–1038`):
    `idempotent_mul_rightAxis_not_mem_span_or_eq_zero`,
    `primitiveLeftAxis_mul_rightAxis_eq_zero_or_comp_ne_zero`, `jordanAxis_compLamDel_sq_eq_zero`
  - Corollary 2.12 (`\label{Jt}`, `ll. 1044–1081`): `mem_center_iff_jordanTypeAxis`,
    `commute_primitiveAxes_mul_eq_zero_or_eq`, `IsJordanTypeAxis.commute_all_or_mul_eq_zero`
  - Lemma 2.13 (`\label{lem seress}`, `ll. 1089–1111`): `seress_left_of_decomp`, `seress_left`,
    `seress_left_of_type`, `seress_right_of_decomp`, `seress_right`, `seress_right_of_type`

## Formalization Notes

- In Lemma 2.10(4) (`\label{lem some computations}`, `main.tex` l. 985), the source writes
  $y_0 = y - \lambda^{-1}(ay - (\lambda + 1)\alpha_y a)$, which evaluates to $2a$ instead of $0$
  at $y = a$; the repaired identity is
  $y_0 = y - \lambda^{-1}(ay + (\lambda - 1)\alpha_y a)$.
- In Lemma 2.11(i)–(ii) (`\label{lem 1.660}`, `main.tex` ll. 1014–1023), the hypothesis
  $a \ne b$ is omitted (without it, $a = b = 1$ in a field gives $ab = a \in \mathbb{F}a \setminus
  \{0\}$ and $b_\lambda = 0$).
- In Corollary 2.12(i) (`\label{Jt}`, `main.tex` ll. 1048–1049), the converse requires
  $A_{0,0}(a)$ to be closed under multiplication (otherwise $u, v \in A_{0,0}(a)$ with $uv \in
  \mathbb{F}a \setminus \{0\}$ violates $(au)v = a(uv)$).
- In Lemma 2.13 (`\label{lem seress}`, `main.tex` l. 1101), the right identity writes
  $a(y \cdot {}_0 x)$ instead of $(y \cdot {}_0 x)a$.
-/

public section

namespace Papers.arxiv_2109_00941

open scoped BigOperators

section BasicAxisComputations

variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
variable [SMulCommClass F A A] [IsScalarTower F A A]

omit [IsScalarTower F A A] in
private lemma left_mul_idempotent_of_mem_span_sup_zero {a z : A} (hidem : IsIdempotentElem a)
    (hz : z ∈ Submodule.span F {a} ⊔ leftEigenspace F a 0) : a * (a * z) = a * z := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hv0 : a * v = 0 := by simpa using (Module.End.mem_eigenspace_iff).mp hv
  rw [mul_add, mul_smul_comm, hidem, hv0, add_zero, mul_smul_comm, hidem]

omit [SMulCommClass F A A] in
private lemma right_mul_idempotent_of_mem_span_sup_zero {a z : A} (hidem : IsIdempotentElem a)
    (hz : z ∈ Submodule.span F {a} ⊔ rightEigenspace F a 0) : (z * a) * a = z * a := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hv0 : v * a = 0 := by simpa using (Module.End.mem_eigenspace_iff).mp hv
  rw [add_mul, smul_mul_assoc, hidem, hv0, add_zero, smul_mul_assoc, hidem]

omit [IsScalarTower F A A] in
private lemma leftAxis_of_type {a : A} {lam : F} (ha : IsPrimitiveLeftAxisOfType F a lam) :
    IsLeftAxis F a {lam} := by
  refine ⟨ha.idempotent, by simp [ha.ne_zero, ha.ne_one], ?_⟩
  have hcomm : leftMul F a * ((leftMul F a - 1) * (leftMul F a - lam • 1)) =
      ((leftMul F a - lam • 1) * (leftMul F a - 1)) * leftMul F a := by
    refine LinearMap.ext fun v ↦ ?_
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, LinearMap.mulLeft_apply, mul_sub, sub_mul, mul_smul_comm]
    module
  simpa only [Finset.prod_singleton, map_mul, map_sub, Polynomial.aeval_X,
    map_one, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, mul_assoc, hcomm]
    using ha.poly_annihilates

omit [SMulCommClass F A A] in
private lemma rightAxis_of_type {b : A} {del : F} (hb : IsPrimitiveRightAxisOfType F b del) :
    IsRightAxis F b {del} := by
  refine ⟨hb.idempotent, by simp [hb.ne_zero, hb.ne_one], ?_⟩
  have hcomm : rightMul F b * ((rightMul F b - 1) * (rightMul F b - del • 1)) =
      ((rightMul F b - del • 1) * (rightMul F b - 1)) * rightMul F b := by
    refine LinearMap.ext fun v ↦ ?_
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, LinearMap.mulRight_apply, mul_sub, sub_mul, smul_mul_assoc]
    module
  simpa only [Finset.prod_singleton, map_mul, map_sub, Polynomial.aeval_X,
    map_one, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, mul_assoc, hcomm]
    using hb.poly_annihilates

/-- Scalar multiplication by `a` on `F ∙ a`: `a * (c • a) = c • a`. -/
theorem axis_mul_smul_self {a : A} {lam del : F} (ha : IsPrimitiveAxisOfType F a lam del)
    (c : F) : a * (c • a) = c • a := by
  rw [mul_smul_comm, ha.left.idempotent]

/-- Left multiplication by `a` maps `F ∙ a ⊔ A_0(L_a)` into `F ∙ a`. -/
theorem axis_mul_mem_span_of_mem_zeroOne {a z : A} {lam del : F}
    (ha : IsPrimitiveAxisOfType F a lam del)
    (hz : z ∈ Submodule.span F {a} ⊔ leftEigenspace F a 0) :
    a * z ∈ Submodule.span F {a} := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hv0 : a * v = 0 := by simpa using (Module.End.mem_eigenspace_iff).mp hv
  rw [mul_add, axis_mul_smul_self ha c, hv0, add_zero]
  exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩

/-- Left multiplication by `a` maps `F ∙ a ⊔ A_0(L_a)` onto `F ∙ a`. -/
theorem map_leftMul_span_sup_zero {a : A} {lam del : F}
    (ha : IsPrimitiveAxisOfType F a lam del) :
    (Submodule.span F {a} ⊔ leftEigenspace F a 0).map (leftMul F a) = Submodule.span F {a} := by
  apply le_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact axis_mul_mem_span_of_mem_zeroOne ha hz
  · intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨c • a, Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩),
      axis_mul_smul_self ha c⟩

/-- Left multiplication identity `a * y = α_y • a + λ • y_λ`. -/
theorem axis_mul_eq {a : A} {lam del : F} (ha : IsPrimitiveAxisOfType F a lam del) (y : A) :
    a * y = axisCoeff F a lam y • a + lam • axisLeftCompLam F a lam y := by
  have hy := eq_left_axis_decomp ha.left y
  have h0 : a * axisLeftCompZero F a lam y = 0 := by
    simpa using (Module.End.mem_eigenspace_iff).mp (axisLeftCompZero_mem ha.left y)
  have hlam : a * axisLeftCompLam F a lam y = lam • axisLeftCompLam F a lam y :=
    (Module.End.mem_eigenspace_iff).mp (axisLeftCompLam_mem ha.left y)
  conv_lhs => rw [hy]
  rw [mul_add, mul_add, axis_mul_smul_self ha, h0, hlam, add_zero]

/-- Explicit formula `y_λ = λ⁻¹ • (a * y - α_y • a)` for the left `λ`-component. -/
theorem axisLeftCompLam_eq {a : A} {lam del : F} (ha : IsPrimitiveAxisOfType F a lam del)
    (y : A) :
    axisLeftCompLam F a lam y = lam⁻¹ • (a * y - axisCoeff F a lam y • a) := by
  rw [axis_mul_eq ha y, add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ ha.left.ne_zero, one_smul]

/-- Quadratic left action `a * (a * y) = (α_y * (1 - λ)) • a + λ • (a * y)`. -/
theorem axis_mul_axis_mul_eq {a : A} {lam del : F} (ha : IsPrimitiveAxisOfType F a lam del)
    (y : A) :
    a * (a * y) = (axisCoeff F a lam y * (1 - lam)) • a + lam • (a * y) := by
  have hlam : a * axisLeftCompLam F a lam y = lam • axisLeftCompLam F a lam y :=
    (Module.End.mem_eigenspace_iff).mp (axisLeftCompLam_mem ha.left y)
  rw [axis_mul_eq ha y, mul_add, axis_mul_smul_self ha, mul_smul_comm, hlam, smul_add]
  module

/-- Repaired formula `y_0 = y - λ⁻¹ • (a * y + (λ - 1) • (α_y • a))` for the left
`0`-component. -/
theorem axisLeftCompZero_eq {a : A} {lam del : F} (ha : IsPrimitiveAxisOfType F a lam del)
    (y : A) :
    axisLeftCompZero F a lam y =
      y - lam⁻¹ • (a * y + (lam - 1) • (axisCoeff F a lam y • a)) := by
  have hy := eq_left_axis_decomp ha.left y
  have h0 : axisLeftCompZero F a lam y =
      y - axisCoeff F a lam y • a - axisLeftCompLam F a lam y := by
    calc
      axisLeftCompZero F a lam y
          = (axisCoeff F a lam y • a + axisLeftCompZero F a lam y + axisLeftCompLam F a lam y) -
              axisCoeff F a lam y • a - axisLeftCompLam F a lam y := by module
      _ = y - axisCoeff F a lam y • a - axisLeftCompLam F a lam y := by rw [← hy]
  have h1 : lam⁻¹ • ((lam - 1) • (axisCoeff F a lam y • a)) =
      (1 - lam⁻¹) • (axisCoeff F a lam y • a) := by
    rw [smul_smul, mul_sub, mul_one, inv_mul_cancel₀ ha.left.ne_zero]
  rw [h0, axisLeftCompLam_eq ha y, smul_add, smul_sub, h1]
  module

/-- Right counterpart `y - δ⁻¹ • (y * a + (δ - 1) • (α_y • a))` equals the right
`0`-component `y_{0, 0} + y_{λ, 0}`. -/
theorem rightCompZeroFormula_eq_sum {a : A} {lam del : F}
    (ha : IsPrimitiveAxisOfType F a lam del) (y : A) :
    y - del⁻¹ • (y * a + (del - 1) • (axisCoeff F a lam y • a)) =
      axisCompZeroZero F a lam del y + axisCompLamZero F a lam del y := by
  have hy := eq_axis_decomp ha y
  obtain ⟨_, h00r⟩ := mem_eigenspace₂_iff.mp (axisCompZeroZero_mem ha y)
  obtain ⟨_, h0dr⟩ := mem_eigenspace₂_iff.mp (axisCompZeroDel_mem ha y)
  obtain ⟨_, hL0r⟩ := mem_eigenspace₂_iff.mp (axisCompLamZero_mem ha y)
  obtain ⟨_, hLdr⟩ := mem_eigenspace₂_iff.mp (axisCompLamDel_mem ha y)
  have hya : y * a = axisCoeff F a lam y • a +
      del • (axisCompZeroDel F a lam del y + axisCompLamDel F a lam del y) := by
    conv_lhs => rw [hy]
    simp only [add_mul, smul_mul_assoc, ha.left.idempotent.eq, h00r, h0dr, hL0r, hLdr]
    module
  have h1 : del⁻¹ • (del • (axisCompZeroDel F a lam del y + axisCompLamDel F a lam del y)) =
      axisCompZeroDel F a lam del y + axisCompLamDel F a lam del y := by
    rw [smul_smul, inv_mul_cancel₀ ha.right.ne_zero, one_smul]
  have h2 : del⁻¹ • ((del - 1) • (axisCoeff F a lam y • a)) =
      (1 - del⁻¹) • (axisCoeff F a lam y • a) := by
    rw [smul_smul, mul_sub, mul_one, inv_mul_cancel₀ ha.right.ne_zero]
  conv_lhs => arg 1; rw [hy]
  conv_lhs => arg 2; arg 2; arg 1; rw [hya]
  rw [smul_add, smul_add, h1, h2]
  module

/-- The right counterpart `y - δ⁻¹ • (y * a + (δ - 1) • (α_y • a))` lies in $A_0(R_a)$. -/
theorem rightCompZeroFormula_mem {a : A} {lam del : F}
    (ha : IsPrimitiveAxisOfType F a lam del) (y : A) :
    y - del⁻¹ • (y * a + (del - 1) • (axisCoeff F a lam y • a)) ∈ rightEigenspace F a 0 := by
  rw [rightCompZeroFormula_eq_sum ha y]
  exact Submodule.add_mem _
    (Module.End.mem_eigenspace_iff.mpr (mem_eigenspace₂_iff.mp (axisCompZeroZero_mem ha y)).2)
    (Module.End.mem_eigenspace_iff.mpr (mem_eigenspace₂_iff.mp (axisCompLamZero_mem ha y)).2)

/-- Two-sided multiplication identity `(a * y) * a = α_y • a + (λ * δ) • y_{λ, δ}`. -/
theorem axis_mul_mul_axis_eq {a : A} {lam del : F} (ha : IsPrimitiveAxisOfType F a lam del)
    (y : A) :
    (a * y) * a = axisCoeff F a lam y • a + (lam * del) • axisCompLamDel F a lam del y := by
  have hy := eq_axis_decomp ha y
  obtain ⟨h00l, h00r⟩ := mem_eigenspace₂_iff.mp (axisCompZeroZero_mem ha y)
  obtain ⟨h0dl, h0dr⟩ := mem_eigenspace₂_iff.mp (axisCompZeroDel_mem ha y)
  obtain ⟨hL0l, hL0r⟩ := mem_eigenspace₂_iff.mp (axisCompLamZero_mem ha y)
  obtain ⟨hLdl, hLdr⟩ := mem_eigenspace₂_iff.mp (axisCompLamDel_mem ha y)
  have hay : a * y = axisCoeff F a lam y • a +
      lam • (axisCompLamZero F a lam del y + axisCompLamDel F a lam del y) := by
    conv_lhs => rw [hy]
    simp only [mul_add, axis_mul_smul_self ha, h00l, h0dl, hL0l, hLdl]
    module
  rw [hay, add_mul, smul_mul_assoc, ha.left.idempotent, smul_mul_assoc, add_mul, hL0r, hLdr]
  module

/-- Explicit formula `y_{λ, δ} = (λ * δ)⁻¹ • ((a * y) * a - α_y • a)` for the two-sided
`(λ, δ)`-component. -/
theorem axisCompLamDel_eq_formula {a : A} {lam del : F} (ha : IsPrimitiveAxisOfType F a lam del)
    (y : A) :
    axisCompLamDel F a lam del y =
      (lam * del)⁻¹ • ((a * y) * a - axisCoeff F a lam y • a) := by
  rw [axis_mul_mul_axis_eq ha y, add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero ha.left.ne_zero ha.right.ne_zero), one_smul]

end BasicAxisComputations

section AxisProductAnnihilation

variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
variable [SMulCommClass F A A] [IsScalarTower F A A]

omit [SMulCommClass F A A] in
private lemma aeval_rightMul_of_mem_eigenspace {b v : A} {γ : F}
    (hv : v ∈ rightEigenspace F b γ) (p : Polynomial F) :
    (Polynomial.aeval (rightMul F b) p) v = (Polynomial.eval γ p) • v := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, LinearMap.add_apply, Polynomial.eval_add, add_smul, ihp, ihq]
  | monomial n c =>
    have hvb : (rightMul F b) v = γ • v := (Module.End.mem_eigenspace_iff).mp hv
    have hpow : ∀ k : ℕ, ((rightMul F b) ^ k) v = γ ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        simp only [pow_succ', mul_apply_eq_comp, ih, map_smul, hvb, smul_smul]
        module
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self, hpow,
      smul_smul, mul_comm c (γ ^ n)]

/-- If `a` is an idempotent and `b ≠ a` is a primitive right axis satisfying the right involutory
fusion rules, then `a * b ∉ F ∙ a` or `a * b = 0`. -/
theorem idempotent_mul_rightAxis_not_mem_span_or_eq_zero {a b : A} {s : Finset F}
    (ha : IsIdempotentElem a) (hb : IsRightAxis F b s)
    (hprim : rightEigenspace F b 1 = Submodule.span F {b})
    (hfus : RightInvolutoryFusionRule F b s)
    (hab : a ≠ b) :
    a * b ∉ Submodule.span F {a} ∨ a * b = 0 := by
  by_cases hspan : a * b ∈ Submodule.span F {a}
  · right
    obtain ⟨γ, hγ⟩ := Submodule.mem_span_singleton.mp hspan
    have ha_eig : a ∈ rightEigenspace F b γ := (Module.End.mem_eigenspace_iff).mpr hγ.symm
    by_cases hγ1 : γ = 1
    · subst hγ1
      rw [hprim, Submodule.mem_span_singleton] at ha_eig
      obtain ⟨c, hc⟩ := ha_eig
      have hb_ne : b ≠ 0 := fun hb0 ↦ hab (by rw [← hc, hb0, smul_zero])
      have hcc : (c * (1 - c)) • b = 0 := by
        calc
          (c * (1 - c)) • b = c • b - (c * c) • (b * b) := by rw [hb.idempotent]; module
          _ = a - (c • b) * (c • b) := by
              rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← hc]
          _ = a - a * a := by rw [hc]
          _ = 0 := by rw [ha, sub_self]
      rcases mul_eq_zero.mp ((smul_eq_zero.mp hcc).resolve_right hb_ne) with rfl | h1'
      · rw [zero_smul] at hc; rw [← hc, zero_mul]
      · rw [← sub_eq_zero.mp h1', one_smul] at hc; exact absurd hc.symm hab
    · by_cases hγ0 : γ = 0
      · rw [← hγ, hγ0, zero_smul]
      · by_cases hγs : γ ∈ s
        · have ha_zo : a ∈ rightZeroOneSubspace F b := by
            rw [← ha]; exact hfus.eigenspace_mul_self γ hγs ha_eig ha_eig
          rw [rightZeroOneSubspace_def, hprim, Submodule.mem_sup] at ha_zo
          obtain ⟨u, hu, v, hv, hauv⟩ := ha_zo
          obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hu
          have hv0 : v * b = 0 := by simpa using (Module.End.mem_eigenspace_iff).mp hv
          have hab_d : a * b = d • b := by
            rw [← hauv, add_mul, smul_mul_assoc, hb.idempotent, hv0, add_zero]
          by_contra hab_ne
          have ha_ne : a ≠ 0 := fun ha0 ↦ hab_ne (by rw [ha0, zero_mul])
          have hd_ne : d ≠ 0 := fun hd0 ↦ hab_ne (by rw [hab_d, hd0, zero_smul])
          set t := d⁻¹ * γ
          have ht_ne : t ≠ 0 := mul_ne_zero (inv_ne_zero hd_ne) hγ0
          have hba_rel : b = t • a := by
            calc
              b = d⁻¹ • (d • b) := by rw [smul_smul, inv_mul_cancel₀ hd_ne, one_smul]
              _ = t • a := by rw [← hab_d, ← hγ, smul_smul]
          have htt : (t * (1 - t)) • a = 0 := by
            calc
              (t * (1 - t)) • a = t • a - (t * t) • (a * a) := by rw [ha]; module
              _ = b - b * b := by rw [hba_rel, smul_mul_assoc, mul_smul_comm, smul_smul]
              _ = 0 := by rw [hb.idempotent, sub_self]
          have h0 := (mul_eq_zero.mp ((smul_eq_zero.mp htt).resolve_right ha_ne)).resolve_left ht_ne
          rw [(sub_eq_zero.mp h0).symm, one_smul] at hba_rel
          exact hab hba_rel.symm
        · let p : Polynomial F :=
            Polynomial.X * (Polynomial.X - 1) * ∏ δ ∈ s, (Polynomial.X - Polynomial.C δ)
          have hp0 : (Polynomial.aeval (rightMul F b) p) a = 0 := by
            rw [hb.annihilates, LinearMap.zero_apply]
          rw [aeval_rightMul_of_mem_eigenspace ha_eig p] at hp0
          have heval : Polynomial.eval γ p ≠ 0 := by
            simp only [p, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
              Polynomial.eval_one, Polynomial.eval_prod, Polynomial.eval_C]
            exact mul_ne_zero (mul_ne_zero hγ0 (sub_ne_zero.mpr hγ1))
              (Finset.prod_ne_zero_iff.mpr fun δ hδ ↦ sub_ne_zero.mpr fun h ↦ hγs (h ▸ hδ))
          rw [(smul_eq_zero.mp hp0).resolve_left heval, zero_mul]
  · exact Or.inl hspan

/-- If `a` is a primitive left axis of type `λ` and `b ≠ a` is a primitive right axis satisfying
the right involutory fusion rules, then `a * b = 0` or `b_λ ≠ 0`. -/
theorem primitiveLeftAxis_mul_rightAxis_eq_zero_or_comp_ne_zero {a b : A} {lam : F}
    {s : Finset F} (ha : IsPrimitiveLeftAxisOfType F a lam)
    (hb : IsRightAxis F b s) (hprim : rightEigenspace F b 1 = Submodule.span F {b})
    (hfus : RightInvolutoryFusionRule F b s)
    (hab : a ≠ b) :
    a * b = 0 ∨ axisLeftCompLam F a lam b ≠ 0 := by
  by_cases hcomp : axisLeftCompLam F a lam b = 0
  · left
    have h0 : a * axisLeftCompZero F a lam b = 0 := by
      simpa using (Module.End.mem_eigenspace_iff).mp (axisLeftCompZero_mem ha b)
    have hab_eq : a * b = axisCoeff F a lam b • a := by
      conv_lhs => rw [eq_left_axis_decomp ha b, hcomp]
      rw [add_zero, mul_add, mul_smul_comm, ha.idempotent, h0, add_zero]
    have hab_span : a * b ∈ Submodule.span F {a} := by
      rw [hab_eq]; exact Submodule.mem_span_singleton.mpr ⟨axisCoeff F a lam b, rfl⟩
    exact (idempotent_mul_rightAxis_not_mem_span_or_eq_zero
      ha.idempotent hb hprim hfus hab).resolve_left (not_not.mpr hab_span)
  · exact Or.inr hcomp

private lemma jordan_axisCompLamDel_eq_zero_of_mem_leftZeroOne {a x : A} {lam del : F}
    (ha : IsJordanTypeAxis F a lam del)
    (hx : x ∈ leftZeroOneSubspace F a) :
    axisCompLamDel F a lam del x = 0 := by
  rw [leftZeroOneSubspace_def, ha.left.primitive, Submodule.mem_sup] at hx
  obtain ⟨u, hu, v, hv, rfl⟩ := hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hv0 : a * v = 0 := by simpa using (Module.End.mem_eigenspace_iff).mp hv
  have hax : a * (c • a + v) = c • a := by
    rw [mul_add, axis_mul_smul_self ha.toIsPrimitiveAxisOfType c, hv0, add_zero]
  have haax : a * (a * (c • a + v)) = c • a := by
    rw [hax, axis_mul_smul_self ha.toIsPrimitiveAxisOfType c]
  have h1m : 1 - lam ≠ 0 := sub_ne_zero.mpr ha.left.ne_one.symm
  have h3 := axis_mul_axis_mul_eq ha.toIsPrimitiveAxisOfType (c • a + v)
  rw [haax, hax] at h3
  have hscaled : (1 - lam) • (axisCoeff F a lam (c • a + v) • a) = (1 - lam) • (c • a) := by
    calc
      (1 - lam) • (axisCoeff F a lam (c • a + v) • a)
          = ((axisCoeff F a lam (c • a + v) * (1 - lam)) • a + lam • (c • a)) -
              lam • (c • a) := by module
      _ = c • a - lam • (c • a) := by rw [← h3]
      _ = (1 - lam) • (c • a) := by module
  have h11 : axisCoeff F a lam (c • a + v) • a = c • a := by
    rw [← one_smul F (axisCoeff F a lam (c • a + v) • a), ← inv_mul_cancel₀ h1m,
      ← smul_smul, hscaled, smul_smul, inv_mul_cancel₀ h1m, one_smul]
  rw [axisCompLamDel_eq_formula ha.toIsPrimitiveAxisOfType, hax,
    smul_mul_assoc, ha.left.idempotent, h11, sub_self, smul_zero]

private lemma jordan_zeroZero_mul_lamDel_mem {a u z : A} {lam del : F}
    (ha : IsJordanTypeAxis F a lam del)
    (hu : u ∈ eigenspace₂ F a 0 0) (hz : z ∈ eigenspace₂ F a lam del) :
    u * z ∈ eigenspace₂ F a lam del ∧ z * u ∈ eigenspace₂ F a lam del := by
  obtain ⟨hul, hur⟩ := mem_eigenspace₂_iff.mp hu
  obtain ⟨hzl, hzr⟩ := mem_eigenspace₂_iff.mp hz
  have hu_l : u ∈ leftZeroOneSubspace F a := by
    rw [leftZeroOneSubspace_def]
    exact Submodule.mem_sup_right ((Module.End.mem_eigenspace_iff).mpr hul)
  have hu_r : u ∈ rightZeroOneSubspace F a := by
    rw [rightZeroOneSubspace_def]
    exact Submodule.mem_sup_right ((Module.End.mem_eigenspace_iff).mpr hur)
  have hz_l : z ∈ leftEigenspace F a lam := (Module.End.mem_eigenspace_iff).mpr hzl
  have hz_r : z ∈ rightEigenspace F a del := (Module.End.mem_eigenspace_iff).mpr hzr
  exact ⟨mem_eigenspace₂_iff.mpr
      ⟨(Module.End.mem_eigenspace_iff).mp (ha.left.zeroOne_mul_eigenspace hu_l hz_l),
       (Module.End.mem_eigenspace_iff).mp (ha.right.zeroOne_mul_eigenspace hu_r hz_r)⟩,
    mem_eigenspace₂_iff.mpr
      ⟨(Module.End.mem_eigenspace_iff).mp (ha.left.eigenspace_mul_zeroOne hz_l hu_l),
       (Module.End.mem_eigenspace_iff).mp (ha.right.eigenspace_mul_zeroOne hz_r hu_r)⟩⟩

/-- If `a` is a primitive axis of Jordan type `(λ, δ)` with `λ ≠ δ` and `b` is a primitive axis
of type `(λ', δ')`, then `b_{λ, δ} * b_{λ, δ} = 0`. -/
theorem jordanAxis_compLamDel_sq_eq_zero {a b : A} {lam del lam' del' : F}
    (ha : IsJordanTypeAxis F a lam del) (hld : lam ≠ del)
    (hb : IsPrimitiveAxisOfType F b lam' del') :
    axisCompLamDel F a lam del b * axisCompLamDel F a lam del b = 0 := by
  set α := axisCoeff F a lam b
  set b₀ := axisCompZeroZero F a lam del b
  set z := axisCompLamDel F a lam del b
  obtain ⟨hzl, hzr⟩ := mem_eigenspace₂_iff.mp (axisCompLamDel_mem ha.toIsPrimitiveAxisOfType b)
  obtain ⟨hb₀l, hb₀r⟩ := mem_eigenspace₂_iff.mp (axisCompZeroZero_mem ha.toIsPrimitiveAxisOfType b)
  have hb_dec : b = α • a + b₀ + z := eq_jordan_axis_decomp ha b
  have hzz_mem_l : z * z ∈ leftZeroOneSubspace F a :=
    ha.left.eigenspace_mul_self ((Module.End.mem_eigenspace_iff).mpr hzl)
      ((Module.End.mem_eigenspace_iff).mpr hzl)
  set γ := axisCoeff F a lam (z * z)
  set u := axisCompZeroZero F a lam del (z * z)
  have hu_mem : u ∈ eigenspace₂ F a 0 0 := axisCompZeroZero_mem ha.toIsPrimitiveAxisOfType (z * z)
  have hzz_dec : z * z = γ • a + u := by
    have h := eq_jordan_axis_decomp ha (z * z)
    rwa [jordan_axisCompLamDel_eq_zero_of_mem_leftZeroOne ha hzz_mem_l, add_zero] at h
  obtain ⟨hb₀z_mem, hzb₀_mem⟩ := jordan_zeroZero_mul_lamDel_mem ha
    (axisCompZeroZero_mem ha.toIsPrimitiveAxisOfType b)
    (axisCompLamDel_mem ha.toIsPrimitiveAxisOfType b)
  have hab : a * b = α • a + lam • z := by
    conv_lhs => rw [hb_dec]
    rw [mul_add, mul_add, axis_mul_smul_self ha.toIsPrimitiveAxisOfType, hb₀l, zero_smul,
      add_zero, hzl]
  have hba : b * a = α • a + del • z := by
    conv_lhs => rw [hb_dec]
    rw [add_mul, add_mul, smul_mul_assoc, ha.left.idempotent, hb₀r, zero_smul, add_zero, hzr]
  have hbab : b * (a * b) =
      (α ^ 2 + lam * γ) • a + lam • u + (0 : A) + (0 : A) +
        ((α * lam ^ 2 + α * del) • z + lam • (b₀ * z)) := by
    conv_lhs => arg 1; rw [hb_dec]
    conv_lhs => arg 2; rw [hab]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ha.left.idempotent.eq]
    rw [hzl, hb₀r, zero_smul, hzr, hzz_dec, smul_add, smul_smul]
    module
  have hbab' : (b * a) * b =
      (α ^ 2 + del * γ) • a + del • u + (0 : A) + (0 : A) +
        ((α * lam + α * del ^ 2) • z + del • (z * b₀)) := by
    conv_lhs => arg 1; rw [hba]
    conv_lhs => arg 2; rw [hb_dec]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ha.left.idempotent.eq]
    rw [hb₀l, zero_smul, hzl, hzr, hzz_dec, smul_add, smul_smul]
    module
  have hcomm_ab : b * (a * b) = (b * a) * b := by
    simpa only [mul_apply_eq_comp,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using LinearMap.congr_fun hb.commute_mul a
  have huniq := axis_decomp_unique ha.toIsPrimitiveAxisOfType
    (Submodule.smul_mem _ lam hu_mem) (Submodule.zero_mem _) (Submodule.zero_mem _)
    (Submodule.add_mem _ (Submodule.smul_mem _ _ (axisCompLamDel_mem ha.toIsPrimitiveAxisOfType b))
      (Submodule.smul_mem _ lam hb₀z_mem))
    hbab
  have huniq' := axis_decomp_unique ha.toIsPrimitiveAxisOfType
    (Submodule.smul_mem _ del hu_mem) (Submodule.zero_mem _) (Submodule.zero_mem _)
    (Submodule.add_mem _ (Submodule.smul_mem _ _ (axisCompLamDel_mem ha.toIsPrimitiveAxisOfType b))
      (Submodule.smul_mem _ del hzb₀_mem))
    (hcomm_ab.trans hbab')
  have hld_ne : lam - del ≠ 0 := sub_ne_zero.mpr hld
  have hga : γ • a = 0 := by
    have h2 : (lam - del) • (γ • a) = 0 := by
      calc
        (lam - del) • (γ • a) = (α ^ 2 + lam * γ) • a - (α ^ 2 + del * γ) • a := by module
        _ = 0 := sub_eq_zero.mpr (huniq.1.trans huniq'.1.symm)
    exact (smul_eq_zero.mp h2).resolve_left hld_ne
  have hu0 : u = 0 := by
    have h2 : (lam - del) • u = 0 := by
      calc
        (lam - del) • u = lam • u - del • u := by module
        _ = 0 := sub_eq_zero.mpr (huniq.2.1.trans huniq'.2.1.symm)
    exact (smul_eq_zero.mp h2).resolve_left hld_ne
  rw [hzz_dec, hga, hu0, add_zero]

end AxisProductAnnihilation

section AxisCenterAndCommutingAxes

variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
variable [SMulCommClass F A A] [IsScalarTower F A A]

/-- Repaired characterization of central primitive axes: a primitive axis `a` of type `(λ, δ)`
lies in `NonUnitalSubalgebra.center F A` if and only if `a` is of Jordan type `(λ, δ)`,
`A_{λ, δ}(a) = ⊥`, and `A_{0, 0}(a)` is closed under multiplication. -/
theorem mem_center_iff_jordanTypeAxis {a : A} {lam del : F}
    (ha : IsPrimitiveAxisOfType F a lam del) :
    a ∈ NonUnitalSubalgebra.center F A ↔
      IsJordanTypeAxis F a lam del ∧ eigenspace₂ F a lam del = ⊥ ∧
        ∀ u v : A, u ∈ eigenspace₂ F a 0 0 → v ∈ eigenspace₂ F a 0 0 →
          u * v ∈ eigenspace₂ F a 0 0 := by
  constructor
  · intro hcent
    have hcomm : ∀ x : A, a * x = x * a := fun x ↦ (hcent.comm x).eq
    have hlassoc : ∀ x y : A, a * (x * y) = (a * x) * y := fun x y ↦ hcent.left_assoc x y
    have hrassoc : ∀ x y : A, (x * y) * a = x * (y * a) := fun x y ↦ hcent.right_assoc x y
    have hcomp_lam : ∀ x : A, axisLeftCompLam F a lam x = 0 := by
      intro x
      have haax : a * (a * x) = a * x := by rw [hlassoc a x, ha.left.idempotent]
      have h3 := axis_mul_axis_mul_eq ha x
      rw [haax, axis_mul_eq ha x] at h3
      have hsub : (lam * (1 - lam)) • axisLeftCompLam F a lam x = 0 := by
        calc
          (lam * (1 - lam)) • axisLeftCompLam F a lam x
              = (axisCoeff F a lam x • a + lam • axisLeftCompLam F a lam x) -
                  ((axisCoeff F a lam x * (1 - lam)) • a +
                    lam • (axisCoeff F a lam x • a + lam • axisLeftCompLam F a lam x)) := by
                module
          _ = 0 := sub_eq_zero.mpr h3
      exact (smul_eq_zero.mp hsub).resolve_left
        (mul_ne_zero ha.left.ne_zero (sub_ne_zero.mpr ha.left.ne_one.symm))
    have hcomp_Ld : ∀ x : A, axisCompLamDel F a lam del x = 0 := by
      intro x
      have h1 : axisCoeff F a lam x • a = a * x := by
        have h := axis_mul_eq ha x
        rwa [hcomp_lam x, smul_zero, add_zero, eq_comm] at h
      rw [axisCompLamDel_eq_formula ha x, hcomm x, hrassoc x a, ha.left.idempotent, ← hcomm x,
        h1, sub_self, smul_zero]
    have hcomp_L0 : ∀ x : A, axisCompLamZero F a lam del x = 0 := by
      intro x
      have h1 := axis_mul_eq ha x
      obtain ⟨h00l, _⟩ := mem_eigenspace₂_iff.mp (axisCompZeroZero_mem ha x)
      obtain ⟨h0dl, _⟩ := mem_eigenspace₂_iff.mp (axisCompZeroDel_mem ha x)
      obtain ⟨hL0l, _⟩ := mem_eigenspace₂_iff.mp (axisCompLamZero_mem ha x)
      obtain ⟨hLdl, _⟩ := mem_eigenspace₂_iff.mp (axisCompLamDel_mem ha x)
      have hax2 : a * x = axisCoeff F a lam x • a +
          lam • (axisCompLamZero F a lam del x + axisCompLamDel F a lam del x) := by
        conv_lhs => rw [eq_axis_decomp ha x]
        simp only [mul_add, axis_mul_smul_self ha, h00l, h0dl, hL0l, hLdl]
        module
      have hdiff : lam • (axisLeftCompLam F a lam x -
          (axisCompLamZero F a lam del x + axisCompLamDel F a lam del x)) = 0 := by
        calc
          lam • (axisLeftCompLam F a lam x -
              (axisCompLamZero F a lam del x + axisCompLamDel F a lam del x))
              = (axisCoeff F a lam x • a + lam • axisLeftCompLam F a lam x) -
                  (axisCoeff F a lam x • a +
                    lam • (axisCompLamZero F a lam del x + axisCompLamDel F a lam del x)) := by
                module
          _ = 0 := by rw [← h1, ← hax2, sub_self]
      have hL_sum := sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left ha.left.ne_zero)
      rwa [hcomp_lam x, hcomp_Ld x, add_zero, eq_comm] at hL_sum
    have hcomp_0d : ∀ x : A, axisCompZeroDel F a lam del x = 0 := by
      intro x
      have hxa : x * a = axisCoeff F a lam x • a := by
        rw [← hcomm x, axis_mul_eq ha x, hcomp_lam x, smul_zero, add_zero]
      obtain ⟨_, h00r⟩ := mem_eigenspace₂_iff.mp (axisCompZeroZero_mem ha x)
      obtain ⟨_, h0dr⟩ := mem_eigenspace₂_iff.mp (axisCompZeroDel_mem ha x)
      obtain ⟨_, hL0r⟩ := mem_eigenspace₂_iff.mp (axisCompLamZero_mem ha x)
      have hxa2 : x * a = axisCoeff F a lam x • a + del • axisCompZeroDel F a lam del x := by
        conv_lhs => rw [eq_axis_decomp ha x, hcomp_Ld x, add_zero]
        simp only [add_mul, smul_mul_assoc, ha.left.idempotent.eq, h00r, h0dr, hL0r]
        module
      have hdiff : del • axisCompZeroDel F a lam del x = 0 := by
        calc
          del • axisCompZeroDel F a lam del x
              = (axisCoeff F a lam x • a + del • axisCompZeroDel F a lam del x) -
                  axisCoeff F a lam x • a := by module
          _ = 0 := by rw [← hxa2, ← hxa, sub_self]
      exact (smul_eq_zero.mp hdiff).resolve_left ha.right.ne_zero
    have hL0_bot : eigenspace₂ F a lam 0 = ⊥ := by
      rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
      have huniq := axis_decomp_unique ha
        (Submodule.zero_mem _) (Submodule.zero_mem _) hx (Submodule.zero_mem _)
        (by simp : x = (0 : F) • a + 0 + 0 + x + 0)
      rw [huniq.2.2.2.1, hcomp_L0 x]
    have h0d_bot : eigenspace₂ F a 0 del = ⊥ := by
      rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
      have huniq := axis_decomp_unique ha
        (Submodule.zero_mem _) hx (Submodule.zero_mem _) (Submodule.zero_mem _)
        (by simp : x = (0 : F) • a + 0 + x + 0 + 0)
      rw [huniq.2.2.1, hcomp_0d x]
    have hLd_bot : eigenspace₂ F a lam del = ⊥ := by
      rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
      have huniq := axis_decomp_unique ha
        (Submodule.zero_mem _) (Submodule.zero_mem _) (Submodule.zero_mem _) hx
        (by simp : x = (0 : F) • a + 0 + 0 + 0 + x)
      rw [huniq.2.2.2.2, hcomp_Ld x]
    refine ⟨⟨ha, hL0_bot, h0d_bot⟩, hLd_bot, fun u v hu hv ↦ ?_⟩
    obtain ⟨hul, _⟩ := mem_eigenspace₂_iff.mp hu
    obtain ⟨_, hvr⟩ := mem_eigenspace₂_iff.mp hv
    rw [mem_eigenspace₂_iff, zero_smul]
    exact ⟨by rw [hlassoc u v, hul, zero_smul, zero_mul],
           by rw [hrassoc u v, hvr, zero_smul, mul_zero]⟩
  · rintro ⟨hJ, hbot, h00⟩
    have hdecomp : ∀ x : A, x = axisCoeff F a lam x • a + axisCompZeroZero F a lam del x := by
      intro x
      have hLd : axisCompLamDel F a lam del x = 0 := by
        have hm := axisCompLamDel_mem ha x
        rwa [hbot, Submodule.mem_bot] at hm
      have h := eq_jordan_axis_decomp hJ x
      rwa [hLd, add_zero] at h
    have hmul_decomp : ∀ x y : A,
        x * y = (axisCoeff F a lam x * axisCoeff F a lam y) • a +
          axisCompZeroZero F a lam del x * axisCompZeroZero F a lam del y := by
      intro x y
      obtain ⟨_, hu0r⟩ := mem_eigenspace₂_iff.mp (axisCompZeroZero_mem ha x)
      obtain ⟨hv0l, _⟩ := mem_eigenspace₂_iff.mp (axisCompZeroZero_mem ha y)
      conv_lhs => arg 1; rw [hdecomp x]
      conv_lhs => arg 2; rw [hdecomp y]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
        ha.left.idempotent.eq, hv0l, hu0r, zero_smul, smul_zero, add_zero, zero_add]
      module
    have hmul_a_l : ∀ x : A, a * x = axisCoeff F a lam x • a := by
      intro x
      obtain ⟨hu0l, _⟩ := mem_eigenspace₂_iff.mp (axisCompZeroZero_mem ha x)
      conv_lhs => rw [hdecomp x]
      rw [mul_add, axis_mul_smul_self ha, hu0l, zero_smul, add_zero]
    have hmul_a_r : ∀ x : A, x * a = axisCoeff F a lam x • a := by
      intro x
      obtain ⟨_, hu0r⟩ := mem_eigenspace₂_iff.mp (axisCompZeroZero_mem ha x)
      conv_lhs => rw [hdecomp x]
      rw [add_mul, smul_mul_assoc, ha.left.idempotent, hu0r, zero_smul, add_zero]
    refine ⟨fun x ↦ (hmul_a_l x).trans (hmul_a_r x).symm, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · obtain ⟨huvl, _⟩ := mem_eigenspace₂_iff.mp
        (h00 _ _ (axisCompZeroZero_mem ha x) (axisCompZeroZero_mem ha y))
      rw [hmul_decomp x y, mul_add, axis_mul_smul_self ha, huvl, zero_smul, add_zero,
        hmul_a_l x, smul_mul_assoc, hmul_a_l y, smul_smul]
    · obtain ⟨_, huvr⟩ := mem_eigenspace₂_iff.mp
        (h00 _ _ (axisCompZeroZero_mem ha x) (axisCompZeroZero_mem ha y))
      rw [hmul_decomp x y, add_mul, smul_mul_assoc, ha.left.idempotent, huvr, zero_smul, add_zero,
        hmul_a_r y, mul_smul_comm, hmul_a_r x, smul_smul]
      module

/-- If `a ≠ b` are commuting primitive axes with `a` of type `(λ, δ)`, then `a * b = 0` or
`λ = δ`. -/
theorem commute_primitiveAxes_mul_eq_zero_or_eq {a b : A} {lam del lam' del' : F}
    (ha : IsPrimitiveAxisOfType F a lam del) (hb : IsPrimitiveAxisOfType F b lam' del')
    (hab : a ≠ b) (hcomm : a * b = b * a) :
    a * b = 0 ∨ lam = del := by
  have hb_dec := eq_axis_decomp ha b
  obtain ⟨h00l, h00r⟩ := mem_eigenspace₂_iff.mp (axisCompZeroZero_mem ha b)
  obtain ⟨h0dl, h0dr⟩ := mem_eigenspace₂_iff.mp (axisCompZeroDel_mem ha b)
  obtain ⟨hL0l, hL0r⟩ := mem_eigenspace₂_iff.mp (axisCompLamZero_mem ha b)
  obtain ⟨hLdl, hLdr⟩ := mem_eigenspace₂_iff.mp (axisCompLamDel_mem ha b)
  have hab_eq : a * b = axisCoeff F a lam b • a +
      lam • axisCompLamZero F a lam del b + lam • axisCompLamDel F a lam del b := by
    conv_lhs => rw [hb_dec]
    simp only [mul_add, axis_mul_smul_self ha, h00l, h0dl, hL0l, hLdl]
    module
  have hba_eq : b * a = axisCoeff F a lam b • a +
      del • axisCompZeroDel F a lam del b + del • axisCompLamDel F a lam del b := by
    conv_lhs => rw [hb_dec]
    simp only [add_mul, smul_mul_assoc, ha.left.idempotent.eq, h00r, h0dr, hL0r, hLdr]
    module
  have huniq := axis_decomp_unique ha
    (Submodule.zero_mem _) (Submodule.zero_mem _)
    (Submodule.smul_mem _ lam (axisCompLamZero_mem ha b))
    (Submodule.smul_mem _ lam (axisCompLamDel_mem ha b))
    (by rw [hab_eq]; module :
      a * b = axisCoeff F a lam b • a + 0 + 0 +
        lam • axisCompLamZero F a lam del b + lam • axisCompLamDel F a lam del b)
  have huniq' := axis_decomp_unique ha
    (Submodule.zero_mem _) (Submodule.smul_mem _ del (axisCompZeroDel_mem ha b))
    (Submodule.zero_mem _) (Submodule.smul_mem _ del (axisCompLamDel_mem ha b))
    (by rw [hcomm, hba_eq]; module :
      a * b = axisCoeff F a lam b • a + 0 +
        del • axisCompZeroDel F a lam del b + 0 + del • axisCompLamDel F a lam del b)
  have hL0_zero : axisCompLamZero F a lam del b = 0 :=
    (smul_eq_zero.mp (huniq.2.2.2.1.trans huniq'.2.2.2.1.symm)).resolve_left ha.left.ne_zero
  have hLd_eq : (lam - del) • axisCompLamDel F a lam del b = 0 := by
    calc
      (lam - del) • axisCompLamDel F a lam del b
          = lam • axisCompLamDel F a lam del b - del • axisCompLamDel F a lam del b := by module
      _ = 0 := sub_eq_zero.mpr (huniq.2.2.2.2.trans huniq'.2.2.2.2.symm)
  rcases smul_eq_zero.mp hLd_eq with hld | hLd_zero
  · exact Or.inr (sub_eq_zero.mp hld)
  · left
    have hab_span : a * b ∈ Submodule.span F {a} := by
      rw [hab_eq, hL0_zero, hLd_zero, smul_zero, add_zero, add_zero]
      exact Submodule.mem_span_singleton.mpr ⟨axisCoeff F a lam b, rfl⟩
    have hb_fus : RightInvolutoryFusionRule F b {del'} :=
      (isPrimitiveRightAxisOfType_iff_singleton.mp hb.right).2
    exact (idempotent_mul_rightAxis_not_mem_span_or_eq_zero ha.left.idempotent
      (rightAxis_of_type hb.right) hb.right.primitive hb_fus hab).resolve_left
      (not_not.mpr hab_span)

/-- If `a` is a primitive axis of Jordan type `(λ, δ)` and `b ≠ a` is a primitive axis
commuting with `a`, then either `a` commutes with all elements of `A` or `a * b = 0`. -/
theorem IsJordanTypeAxis.commute_all_or_mul_eq_zero {a b : A} {lam del lam' del' : F}
    (ha : IsJordanTypeAxis F a lam del) (hb : IsPrimitiveAxisOfType F b lam' del')
    (hab : a ≠ b) (hcomm : a * b = b * a) :
    (∀ x : A, a * x = x * a) ∨ a * b = 0 := by
  rcases commute_primitiveAxes_mul_eq_zero_or_eq
      ha.toIsPrimitiveAxisOfType hb hab hcomm with hab0 | hld
  · exact Or.inr hab0
  · left
    intro x
    have hx := eq_jordan_axis_decomp ha x
    obtain ⟨h00l, h00r⟩ :=
      mem_eigenspace₂_iff.mp (axisCompZeroZero_mem ha.toIsPrimitiveAxisOfType x)
    obtain ⟨hLdl, hLdr⟩ := mem_eigenspace₂_iff.mp (axisCompLamDel_mem ha.toIsPrimitiveAxisOfType x)
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    rw [mul_add, mul_add, add_mul, add_mul, axis_mul_smul_self ha.toIsPrimitiveAxisOfType,
      smul_mul_assoc, ha.left.idempotent, h00l, h00r, hLdl, hLdr, hld]

end AxisCenterAndCommutingAxes

section GeneralSeressLemma

variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
variable [SMulCommClass F A A] [IsScalarTower F A A]

omit [SMulCommClass F A A] [IsScalarTower F A A] in
private lemma exists_sum_mem_eigenspace_of_aeval_prod_eq_zero (φ : Module.End F A) (T : Finset F) :
    ∀ x : A, (Polynomial.aeval φ (∏ r ∈ T, (Polynomial.X - Polynomial.C r))) x = 0 →
      ∃ f : F → A, (∀ r ∈ T, f r ∈ Module.End.eigenspace φ r) ∧ x = ∑ r ∈ T, f r := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro x hx
    simp only [Finset.prod_empty, map_one, one_apply_eq_self] at hx
    exact ⟨fun _ ↦ 0, by simp, by simp [hx]⟩
  | @insert r₀ T hr₀ ih =>
    intro x hx
    rw [Finset.prod_insert hr₀, map_mul, mul_apply_eq_comp] at hx
    let P : Module.End F A := Polynomial.aeval φ (∏ r ∈ T, (Polynomial.X - Polynomial.C r))
    have hPx_eig : P x ∈ Module.End.eigenspace φ r₀ := by
      rw [Module.End.mem_eigenspace_iff]
      simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply_eq_self] at hx
      exact sub_eq_zero.mp hx
    have hP_eig : ∀ (r₀' : F) {w : A}, w ∈ Module.End.eigenspace φ r₀' →
        P w = (∏ r ∈ T, (r₀' - r)) • w := by
      intro r₀' w hw
      have hcomm_prod : ∀ (S : Finset F) {u : A}, u ∈ Module.End.eigenspace φ r₀' →
          (Polynomial.aeval φ (∏ r ∈ S, (Polynomial.X - Polynomial.C r))) u =
            (∏ r ∈ S, (r₀' - r)) • u := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro u _; simp
        | @insert r S hrS ihS =>
          intro u hu
          have hu' : φ u = r₀' • u := (Module.End.mem_eigenspace_iff).mp hu
          simp only [Finset.prod_insert hrS, map_mul, mul_apply_eq_comp, ihS hu, map_smul,
            map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
            LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hu']
          rw [← sub_smul, smul_smul, mul_comm]
      exact hcomm_prod T hw
    let C : F := ∏ r ∈ T, (r₀ - r)
    have hC_ne : C ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r hr ↦
      sub_ne_zero.mpr fun h ↦ hr₀ (h ▸ hr)
    let v₀ : A := C⁻¹ • P x
    have hv₀_eig : v₀ ∈ Module.End.eigenspace φ r₀ := Submodule.smul_mem _ _ hPx_eig
    have hPy : P (x - v₀) = 0 := by
      rw [map_sub, hP_eig r₀ hv₀_eig]
      dsimp only [v₀, C]
      rw [smul_smul, mul_inv_cancel₀ hC_ne, one_smul, sub_self]
    obtain ⟨g, hg_eig, hg_sum⟩ := ih (x - v₀) hPy
    refine ⟨fun r ↦ if r = r₀ then v₀ else g r, ?_, ?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hrT
      · simp [hv₀_eig]
      · have hne : r ≠ r₀ := fun h ↦ hr₀ (h ▸ hrT)
        simp [hne, hg_eig r hrT]
    · have hhead : (if r₀ = r₀ then v₀ else g r₀) = v₀ := by simp
      have hsum_eq : ∑ r ∈ T, (if r = r₀ then v₀ else g r) = ∑ r ∈ T, g r :=
        Finset.sum_congr rfl fun r hrT ↦ by simp [show r ≠ r₀ from fun h ↦ hr₀ (h ▸ hrT)]
      rw [Finset.sum_insert hr₀, hhead, hsum_eq, ← hg_sum, add_sub_cancel]

/-- **General Seress' Lemma (left, decomposed form)**: for a primitive left axis `a` of type `s`
satisfying the left basic fusion rules, any `x = c • a + x₀ + ∑ μ ∈ s, v μ` with
`x₀ ∈ A_0(L_a)` and `v μ ∈ A_μ(L_a)`, and any `y ∈ F ∙ a ⊔ A_0(L_a)`, we have
`a * (x * y) = (a * x) * y + a * (x₀ * y)` and `a * (x * y) - (a * x) * y ∈ F ∙ a`. -/
theorem seress_left_of_decomp {a x x₀ : A} {s : Finset F} {c : F} {v : F → A}
    (ha : IsLeftAxis F a s) (hprim : leftEigenspace F a 1 = Submodule.span F {a})
    (hfus : LeftBasicFusionRule F a s)
    (hx₀ : x₀ ∈ leftEigenspace F a 0) (hv : ∀ μ ∈ s, v μ ∈ leftEigenspace F a μ)
    (hx : x = c • a + x₀ + ∑ μ ∈ s, v μ) {y : A} (hy : y ∈ leftZeroOneSubspace F a) :
    a * (x * y) = (a * x) * y + a * (x₀ * y) ∧
      a * (x * y) - (a * x) * y ∈ Submodule.span F {a} := by
  have hy_span : y ∈ Submodule.span F {a} ⊔ leftEigenspace F a 0 := by
    rwa [leftZeroOneSubspace_def, hprim] at hy
  have ha_term : a * ((c • a) * y) = (a * (c • a)) * y := by
    rw [smul_mul_assoc, mul_smul_comm,
      left_mul_idempotent_of_mem_span_sup_zero ha.idempotent hy_span,
      mul_smul_comm, ha.idempotent, smul_mul_assoc]
  have hx₀_mul : a * x₀ = 0 := by simpa using (Module.End.mem_eigenspace_iff).mp hx₀
  have hsum_term : a * ((∑ μ ∈ s, v μ) * y) = (a * ∑ μ ∈ s, v μ) * y := by
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    have hvμ : a * v μ = μ • v μ := (Module.End.mem_eigenspace_iff).mp (hv μ hμ)
    have hvyμ : a * (v μ * y) = μ • (v μ * y) :=
      (Module.End.mem_eigenspace_iff).mp (hfus.eigenspace_mul_zeroOne μ hμ (hv μ hμ) hy)
    rw [hvyμ, hvμ, smul_mul_assoc]
  have heq : a * (x * y) = (a * x) * y + a * (x₀ * y) := by
    conv_lhs => rw [hx]
    conv_rhs => arg 1; arg 1; rw [hx]
    simp only [add_mul, mul_add, ha_term, hsum_term, hx₀_mul, zero_mul]
    abel
  refine ⟨heq, ?_⟩
  rw [sub_eq_iff_eq_add'.mpr heq]
  have hx₀_zo : x₀ ∈ leftZeroOneSubspace F a := by
    rw [leftZeroOneSubspace_def]; exact Submodule.mem_sup_right hx₀
  have hx₀y_span : x₀ * y ∈ Submodule.span F {a} ⊔ leftEigenspace F a 0 := by
    have hm := hfus.mul_mem_zeroOne hx₀_zo hy
    rwa [leftZeroOneSubspace_def, hprim] at hm
  obtain ⟨u, hu, w, hw, hsum⟩ := Submodule.mem_sup.mp hx₀y_span
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hw0 : a * w = 0 := by simpa using (Module.End.mem_eigenspace_iff).mp hw
  rw [← hsum, mul_add, mul_smul_comm, ha.idempotent, hw0, add_zero]
  exact Submodule.mem_span_singleton.mpr ⟨d, rfl⟩

/-- **General Seress' Lemma (left, existential form)**: for a primitive left axis `a` of type `s`
satisfying the left basic fusion rules, any `x : A`, and any `y ∈ F ∙ a ⊔ A_0(L_a)`, there exists
`x₀ ∈ A_0(L_a)` such that `a * (x * y) = (a * x) * y + a * (x₀ * y)` and
`a * (x * y) - (a * x) * y ∈ F ∙ a`. -/
theorem seress_left {a : A} {s : Finset F} (ha : IsLeftAxis F a s)
    (hprim : leftEigenspace F a 1 = Submodule.span F {a}) (hfus : LeftBasicFusionRule F a s)
    (x : A) {y : A} (hy : y ∈ leftZeroOneSubspace F a) :
    ∃ x₀ ∈ leftEigenspace F a 0,
      a * (x * y) = (a * x) * y + a * (x₀ * y) ∧
        a * (x * y) - (a * x) * y ∈ Submodule.span F {a} := by
  classical
  have h0_not_mem : (0 : F) ∉ s := fun h ↦ (ha.ne_zero_one 0 h).1 rfl
  have h1_not_mem : (1 : F) ∉ s := fun h ↦ (ha.ne_zero_one 1 h).2 rfl
  have h0_not_ins : (0 : F) ∉ insert (1 : F) s := by
    simp only [Finset.mem_insert, zero_ne_one, false_or]; exact h0_not_mem
  have hann : (Polynomial.aeval (leftMul F a)
      (∏ r ∈ insert (0 : F) (insert (1 : F) s), (Polynomial.X - Polynomial.C r))) x = 0 := by
    rw [Finset.prod_insert h0_not_ins, Finset.prod_insert h1_not_mem]
    simp only [map_zero, sub_zero, map_one, ← mul_assoc]
    exact LinearMap.congr_fun ha.annihilates x
  obtain ⟨f, hf_eig, hf_sum⟩ := exists_sum_mem_eigenspace_of_aeval_prod_eq_zero
    (leftMul F a) (insert 0 (insert 1 s)) x hann
  rw [Finset.sum_insert h0_not_ins, Finset.sum_insert h1_not_mem] at hf_sum
  have hf1_span : f 1 ∈ Submodule.span F {a} := by
    rw [← hprim]; exact hf_eig 1 (Finset.mem_insert_of_mem (Finset.mem_insert_self 1 s))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hf1_span
  have hx_dec : x = c • a + f 0 + ∑ μ ∈ s, f μ := by rw [hc, hf_sum]; abel
  refine ⟨f 0, hf_eig 0 (Finset.mem_insert_self 0 _),
    seress_left_of_decomp ha hprim hfus (hf_eig 0 (Finset.mem_insert_self 0 _))
      (fun μ hμ ↦ hf_eig μ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hμ))) hx_dec hy⟩

/-- **General Seress' Lemma (left, single-type form)**: for a primitive left axis `a` of type `λ`,
any `x : A`, and any `y ∈ F ∙ a ⊔ A_0(L_a)`, we have
`a * (x * y) = (a * x) * y + a * (axisLeftCompZero F a lam x * y)` and
`a * (x * y) - (a * x) * y ∈ F ∙ a`. -/
theorem seress_left_of_type {a : A} {lam : F} (ha : IsPrimitiveLeftAxisOfType F a lam)
    (x : A) {y : A} (hy : y ∈ leftZeroOneSubspace F a) :
    a * (x * y) = (a * x) * y + a * (axisLeftCompZero F a lam x * y) ∧
      a * (x * y) - (a * x) * y ∈ Submodule.span F {a} := by
  have ha_fus : LeftInvolutoryFusionRule F a {lam} :=
    (isPrimitiveLeftAxisOfType_iff_singleton.mp ha).2
  have hx_dec : x = axisCoeff F a lam x • a + axisLeftCompZero F a lam x +
      ∑ μ ∈ ({lam} : Finset F), (fun _ ↦ axisLeftCompLam F a lam x) μ := by
    rw [Finset.sum_singleton]; exact eq_left_axis_decomp ha x
  exact seress_left_of_decomp (leftAxis_of_type ha) ha.primitive ha_fus.toLeftBasicFusionRule
    (axisLeftCompZero_mem ha x)
    (fun μ hμ ↦ by rcases Finset.mem_singleton.mp hμ with rfl; exact axisLeftCompLam_mem ha x)
    hx_dec hy

/-- **Repaired General Seress' Lemma (right, decomposed form)**: for a primitive right axis `a` of
type `s` satisfying the right basic fusion rules, any `x = c • a + x₀ + ∑ δ ∈ s, v δ` with
`x₀ ∈ A_0(R_a)` and `v δ ∈ A_δ(R_a)`, and any `y ∈ F ∙ a ⊔ A_0(R_a)`, we have
`(y * x) * a = y * (x * a) + (y * x₀) * a` and `(y * x) * a - y * (x * a) ∈ F ∙ a`. -/
theorem seress_right_of_decomp {a x x₀ : A} {s : Finset F} {c : F} {v : F → A}
    (ha : IsRightAxis F a s) (hprim : rightEigenspace F a 1 = Submodule.span F {a})
    (hfus : RightBasicFusionRule F a s)
    (hx₀ : x₀ ∈ rightEigenspace F a 0) (hv : ∀ δ ∈ s, v δ ∈ rightEigenspace F a δ)
    (hx : x = c • a + x₀ + ∑ δ ∈ s, v δ) {y : A} (hy : y ∈ rightZeroOneSubspace F a) :
    (y * x) * a = y * (x * a) + (y * x₀) * a ∧
      (y * x) * a - y * (x * a) ∈ Submodule.span F {a} := by
  have hy_span : y ∈ Submodule.span F {a} ⊔ rightEigenspace F a 0 := by
    rwa [rightZeroOneSubspace_def, hprim] at hy
  have ha_term : (y * (c • a)) * a = y * ((c • a) * a) := by
    rw [mul_smul_comm, smul_mul_assoc,
      right_mul_idempotent_of_mem_span_sup_zero ha.idempotent hy_span,
      smul_mul_assoc, ha.idempotent, mul_smul_comm]
  have hx₀_mul : x₀ * a = 0 := by simpa using (Module.End.mem_eigenspace_iff).mp hx₀
  have hsum_term : (y * ∑ δ ∈ s, v δ) * a = y * ((∑ δ ∈ s, v δ) * a) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ hδ ↦ ?_
    have hvδ : v δ * a = δ • v δ := (Module.End.mem_eigenspace_iff).mp (hv δ hδ)
    have hyvδ : (y * v δ) * a = δ • (y * v δ) :=
      (Module.End.mem_eigenspace_iff).mp (hfus.zeroOne_mul_eigenspace δ hδ hy (hv δ hδ))
    rw [hyvδ, hvδ, mul_smul_comm]
  have heq : (y * x) * a = y * (x * a) + (y * x₀) * a := by
    conv_lhs => rw [hx]
    conv_rhs => arg 1; arg 2; rw [hx]
    simp only [mul_add, add_mul, ha_term, hsum_term, hx₀_mul, mul_zero]
    abel
  refine ⟨heq, ?_⟩
  rw [sub_eq_iff_eq_add'.mpr heq]
  have hx₀_zo : x₀ ∈ rightZeroOneSubspace F a := by
    rw [rightZeroOneSubspace_def]; exact Submodule.mem_sup_right hx₀
  have hyx₀_span : y * x₀ ∈ Submodule.span F {a} ⊔ rightEigenspace F a 0 := by
    have hm := hfus.mul_mem_zeroOne hy hx₀_zo
    rwa [rightZeroOneSubspace_def, hprim] at hm
  obtain ⟨u, hu, w, hw, hsum⟩ := Submodule.mem_sup.mp hyx₀_span
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hw0 : w * a = 0 := by simpa using (Module.End.mem_eigenspace_iff).mp hw
  rw [← hsum, add_mul, smul_mul_assoc, ha.idempotent, hw0, add_zero]
  exact Submodule.mem_span_singleton.mpr ⟨d, rfl⟩

/-- **Repaired General Seress' Lemma (right, existential form)**: for a primitive right axis `a` of
type `s` satisfying the right basic fusion rules, any `x : A`, and any `y ∈ F ∙ a ⊔ A_0(R_a)`,
there exists `x₀ ∈ A_0(R_a)` such that `(y * x) * a = y * (x * a) + (y * x₀) * a` and
`(y * x) * a - y * (x * a) ∈ F ∙ a`. -/
theorem seress_right {a : A} {s : Finset F} (ha : IsRightAxis F a s)
    (hprim : rightEigenspace F a 1 = Submodule.span F {a}) (hfus : RightBasicFusionRule F a s)
    (x : A) {y : A} (hy : y ∈ rightZeroOneSubspace F a) :
    ∃ x₀ ∈ rightEigenspace F a 0,
      (y * x) * a = y * (x * a) + (y * x₀) * a ∧
        (y * x) * a - y * (x * a) ∈ Submodule.span F {a} := by
  classical
  have h0_not_mem : (0 : F) ∉ s := fun h ↦ (ha.ne_zero_one 0 h).1 rfl
  have h1_not_mem : (1 : F) ∉ s := fun h ↦ (ha.ne_zero_one 1 h).2 rfl
  have h0_not_ins : (0 : F) ∉ insert (1 : F) s := by
    simp only [Finset.mem_insert, zero_ne_one, false_or]; exact h0_not_mem
  have hann : (Polynomial.aeval (rightMul F a)
      (∏ r ∈ insert (0 : F) (insert (1 : F) s), (Polynomial.X - Polynomial.C r))) x = 0 := by
    rw [Finset.prod_insert h0_not_ins, Finset.prod_insert h1_not_mem]
    simp only [map_zero, sub_zero, map_one, ← mul_assoc]
    exact LinearMap.congr_fun ha.annihilates x
  obtain ⟨f, hf_eig, hf_sum⟩ := exists_sum_mem_eigenspace_of_aeval_prod_eq_zero
    (rightMul F a) (insert 0 (insert 1 s)) x hann
  rw [Finset.sum_insert h0_not_ins, Finset.sum_insert h1_not_mem] at hf_sum
  have hf1_span : f 1 ∈ Submodule.span F {a} := by
    rw [← hprim]; exact hf_eig 1 (Finset.mem_insert_of_mem (Finset.mem_insert_self 1 s))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hf1_span
  have hx_dec : x = c • a + f 0 + ∑ δ ∈ s, f δ := by rw [hc, hf_sum]; abel
  refine ⟨f 0, hf_eig 0 (Finset.mem_insert_self 0 _),
    seress_right_of_decomp ha hprim hfus (hf_eig 0 (Finset.mem_insert_self 0 _))
      (fun δ hδ ↦ hf_eig δ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hδ))) hx_dec hy⟩

/-- **Repaired General Seress' Lemma (right, single-type form)**: for a primitive axis `a` of
type `(λ, δ)`, any `x : A`, and any `y ∈ F ∙ a ⊔ A_0(R_a)`, letting
`x_{0,R} = x - δ⁻¹ • (x * a + (δ - 1) • (α_x • a))` be the right `0`-component of `x`, we have
`(y * x) * a = y * (x * a) + (y * x_{0,R}) * a` and
`(y * x) * a - y * (x * a) ∈ F ∙ a`. -/
theorem seress_right_of_type {a : A} {lam del : F} (ha : IsPrimitiveAxisOfType F a lam del)
    (x : A) {y : A} (hy : y ∈ rightZeroOneSubspace F a) :
    let x0R := x - del⁻¹ • (x * a + (del - 1) • (axisCoeff F a lam x • a))
    (y * x) * a = y * (x * a) + (y * x0R) * a ∧
      (y * x) * a - y * (x * a) ∈ Submodule.span F {a} := by
  dsimp only
  obtain ⟨_, ha_fus⟩ := isPrimitiveRightAxisOfType_iff_singleton.mp ha.right
  have hx_dec : x = axisCoeff F a lam x • a +
      (axisCompZeroZero F a lam del x + axisCompLamZero F a lam del x) +
      ∑ δ ∈ ({del} : Finset F), (fun _ ↦ axisCompZeroDel F a lam del x +
        axisCompLamDel F a lam del x) δ := by
    rw [Finset.sum_singleton]
    conv_lhs => rw [eq_axis_decomp ha x]
    abel
  rw [rightCompZeroFormula_eq_sum ha x]
  exact seress_right_of_decomp (rightAxis_of_type ha.right) ha.right.primitive
    ha_fus.toRightBasicFusionRule
    (Submodule.add_mem _
      (Module.End.mem_eigenspace_iff.mpr (mem_eigenspace₂_iff.mp (axisCompZeroZero_mem ha x)).2)
      (Module.End.mem_eigenspace_iff.mpr (mem_eigenspace₂_iff.mp (axisCompLamZero_mem ha x)).2))
    (fun δ hδ ↦ by
      rcases Finset.mem_singleton.mp hδ with rfl
      exact Submodule.add_mem _
        (Module.End.mem_eigenspace_iff.mpr (mem_eigenspace₂_iff.mp (axisCompZeroDel_mem ha x)).2)
        (Module.End.mem_eigenspace_iff.mpr (mem_eigenspace₂_iff.mp (axisCompLamDel_mem ha x)).2))
    hx_dec hy

end GeneralSeressLemma

end Papers.arxiv_2109_00941

end
