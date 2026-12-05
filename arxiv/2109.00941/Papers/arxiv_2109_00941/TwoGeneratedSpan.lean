/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Rowen, Yoav Segev, "Axes in
   non-associative algebras", arXiv:2109.00941, https://arxiv.org/abs/2109.00941. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2109_00941.Defs
public import Papers.arxiv_2109_00941.PrimitiveAxes

/-!
# Two-Generated Axial Algebras: Spanning Subspaces and Theorem A

Formalization of the foundational identities, Lemma 4.1, Proposition 4.2, and Theorem 4.3
(`\label{thm 2-gen}`, **Theorem A**) from Section 4 of
Rowen and Segev (`arXiv:2109.00941`, lines 594–599 and 1255–1437), proved unconditionally over
an arbitrary field `F` without characteristic restrictions.

## Main declarations

- `twoGenSigma`, `twoGenSigma'`, `twoGenSpan4`, `twoGenSpan5`: the auxiliary elements
  $\sigma = ab - \delta' a - \lambda b$ and $\sigma' = ba - \lambda' a - \delta b$ and the
  4- and 5-dimensional spanning candidates $V = F a + F b + F a b + F b a$ and
  $V' = F a + F b + F a b + F b a + F (a b) a$.
- `twoGenSigma_eq_left`, `twoGenSigma_eq_right`, `twoGenSigma_mem_inter`,
  `axis_mul_twoGenSigma`, `twoGenSigma_mul_axis`, `twoGenSigma'_mul_axis`,
  `axis_mul_twoGenSigma'`: Lemma 4.1.
- `axis_mul_axis_mul_mem_span`, `mul_axis_mul_axis_mem_span`,
  `mul_self_sub_axis_mul_mem_twoGenSpan4`, `axis_mul_bab_and_bab_mul_axis_mem_twoGenSpan5`,
  `axis_mul_mem_twoGenSpan5_and_mul_axis`, `axis_mul_mem_twoGenSpan5_and_mul_axis_right`,
  `bab_mem_twoGenSpan5`: Proposition 4.2.
- `twoGenSpan5_mul_mem`, `twoGenSpan5_eq_top`, `finrank_le_five_of_two_axes`:
  Theorem 4.3 (`\label{thm 2-gen}`, **Theorem A**), proving $\dim_F(A) \le 5$ in all
  characteristics.
-/

public section

namespace Papers.arxiv_2109_00941

section TwoGeneratedDefinitions

variable (F : Type*) {A : Type*} [Semiring F] [NonUnitalNonAssocRing A] [Module F A]

/-- Auxiliary element $\sigma = a b - \delta' a - \lambda b$ for two primitive axes `a` of type
`(λ, δ)` and `b` of type `(λ', δ')`. -/
@[expose] def twoGenSigma (a b : A) (lam del' : F) : A :=
  a * b - del' • a - lam • b

/-- Swapped auxiliary element $\sigma' = b a - \lambda' a - \delta b$ for two primitive axes `a` of
type `(λ, δ)` and `b` of type `(λ', δ')`. -/
@[expose] def twoGenSigma' (a b : A) (lam' del : F) : A :=
  b * a - lam' • a - del • b

/-- Four-dimensional candidate subspace $V = F a + F b + F a b + F b a$. -/
@[expose] def twoGenSpan4 (a b : A) : Submodule F A :=
  Submodule.span F {a, b, a * b, b * a}

/-- Five-dimensional candidate subspace $V' = F a + F b + F a b + F b a + F (a b) a$. -/
@[expose] def twoGenSpan5 (a b : A) : Submodule F A :=
  Submodule.span F {a, b, a * b, b * a, (a * b) * a}

theorem twoGenSpan5_fg (a b : A) : (twoGenSpan5 F a b).FG := by
  classical
  exact ⟨{a, b, a * b, b * a, (a * b) * a}, by simp [twoGenSpan5]⟩

theorem twoGenSigma'_eq_twoGenSigma_swap (a b : A) (lam' del : F) :
    twoGenSigma' F a b lam' del = twoGenSigma F b a lam' del :=
  sub_right_comm _ _ _

theorem twoGenSpan4_le_twoGenSpan5 (a b : A) :
    twoGenSpan4 F a b ≤ twoGenSpan5 F a b := by
  refine Submodule.span_mono ?_
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

end TwoGeneratedDefinitions

section AxisComponentHelpers

variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
variable [SMulCommClass F A A] [IsScalarTower F A A]

/-- Left and right multiplication by a two-sided axis `a` associate around any middle element:
$(a x) a = a (x a)$. -/
theorem axis_comm_mul_eq {a x : A} {lam del : F}
    (ha : IsPrimitiveAxisOfType F a lam del) :
    (a * x) * a = a * (x * a) := by
  have hc := (LinearMap.congr_fun ha.commute_mul x).symm
  simpa only [mul_apply_eq_comp,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using hc

/-- Left multiplication formula $a y = \alpha_a(y) a + \lambda (y_{\lambda,0} + y_{\lambda,\delta})$
for a primitive axis `a` of type `(λ, δ)`. -/
theorem axis_mul_eq_three {a : A} {lam del : F}
    (ha : IsPrimitiveAxisOfType F a lam del) (y : A) :
    a * y = axisCoeff F a lam y • a +
      lam • (axisCompLamZero F a lam del y + axisCompLamDel F a lam del y) := by
  have hy := eq_axis_decomp ha y
  obtain ⟨h00l, _⟩ := mem_eigenspace₂_iff.mp (axisCompZeroZero_mem ha y)
  obtain ⟨h0dl, _⟩ := mem_eigenspace₂_iff.mp (axisCompZeroDel_mem ha y)
  obtain ⟨hL0l, _⟩ := mem_eigenspace₂_iff.mp (axisCompLamZero_mem ha y)
  obtain ⟨hLdl, _⟩ := mem_eigenspace₂_iff.mp (axisCompLamDel_mem ha y)
  conv_lhs => rw [hy]
  simp only [mul_add, axis_mul_smul_self ha, h00l, h0dl, hL0l, hLdl]
  module

/-- Right multiplication formula $y a = \alpha_a(y) a + \delta (y_{0,\delta} + y_{\lambda,\delta})$
for a primitive axis `a` of type `(λ, δ)`. -/
theorem mul_axis_eq_three {a : A} {lam del : F}
    (ha : IsPrimitiveAxisOfType F a lam del) (y : A) :
    y * a = axisCoeff F a lam y • a +
      del • (axisCompZeroDel F a lam del y + axisCompLamDel F a lam del y) := by
  have hy := eq_axis_decomp ha y
  obtain ⟨_, h00r⟩ := mem_eigenspace₂_iff.mp (axisCompZeroZero_mem ha y)
  obtain ⟨_, h0dr⟩ := mem_eigenspace₂_iff.mp (axisCompZeroDel_mem ha y)
  obtain ⟨_, hL0r⟩ := mem_eigenspace₂_iff.mp (axisCompLamZero_mem ha y)
  obtain ⟨_, hLdr⟩ := mem_eigenspace₂_iff.mp (axisCompLamDel_mem ha y)
  conv_lhs => rw [hy]
  simp only [add_mul, smul_mul_assoc, ha.left.idempotent.eq, h00r, h0dr, hL0r, hLdr]
  module

/-- Closed-form left projector formula for the $(1,1)$-component of `x` with respect to `a`. -/
theorem axisCompOneOne_eq {a : A} {lam del : F}
    (ha : IsPrimitiveAxisOfType F a lam del) (x : A) :
    axisCompOneOne F a lam x = (1 - lam)⁻¹ • (a * (a * x) - lam • (a * x)) := by
  have h1 : a * (a * x) - lam • (a * x) = (1 - lam) • axisCompOneOne F a lam x := by
    calc
      a * (a * x) - lam • (a * x)
          = (axisCoeff F a lam x * (1 - lam)) • a := by
            rw [axis_mul_axis_mul_eq ha x]; module
      _ = (1 - lam) • (axisCoeff F a lam x • a) := by
            rw [mul_comm, mul_smul]
      _ = (1 - lam) • axisCompOneOne F a lam x := by
            rw [axisCoeff_smul ha.left x]
  rw [h1, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr ha.left.ne_one.symm), one_smul]

/-- Closed-form formula for the $(\lambda,0)$-component $x_{\lambda,0}$ with respect to `a`. -/
theorem axisCompLamZero_eq {a : A} {lam del : F}
    (ha : IsPrimitiveAxisOfType F a lam del) (x : A) :
    axisCompLamZero F a lam del x =
      lam⁻¹ • (a * x - axisCoeff F a lam x • a) - axisCompLamDel F a lam del x := by
  have h1 : a * x - axisCoeff F a lam x • a =
      lam • (axisCompLamZero F a lam del x + axisCompLamDel F a lam del x) := by
    rw [axis_mul_eq_three ha x]; module
  rw [h1, smul_smul, inv_mul_cancel₀ ha.left.ne_zero, one_smul, add_sub_cancel_right]

/-- Closed-form formula for the $(0,\delta)$-component $x_{0,\delta}$ with respect to `a`. -/
theorem axisCompZeroDel_eq {a : A} {lam del : F}
    (ha : IsPrimitiveAxisOfType F a lam del) (x : A) :
    axisCompZeroDel F a lam del x =
      del⁻¹ • (x * a - axisCoeff F a lam x • a) - axisCompLamDel F a lam del x := by
  have h1 : x * a - axisCoeff F a lam x • a =
      del • (axisCompZeroDel F a lam del x + axisCompLamDel F a lam del x) := by
    rw [mul_axis_eq_three ha x]; module
  rw [h1, smul_smul, inv_mul_cancel₀ ha.right.ne_zero, one_smul, add_sub_cancel_right]

/-- Closed-form formula for the $(0,0)$-component $x_{0,0}$ with respect to `a`. -/
theorem axisCompZeroZero_eq {a : A} {lam del : F}
    (ha : IsPrimitiveAxisOfType F a lam del) (x : A) :
    axisCompZeroZero F a lam del x =
      x - axisCoeff F a lam x • a - axisCompZeroDel F a lam del x -
        axisCompLamZero F a lam del x - axisCompLamDel F a lam del x := by
  conv_rhs => arg 1; arg 1; arg 1; arg 1; rw [eq_axis_decomp ha x]
  module

/-- All non-$(1,1)$ Peirce components of `0` vanish. -/
theorem axisComp_zero_all {a : A} {lam del : F}
    (ha : IsPrimitiveAxisOfType F a lam del) :
    axisCompZeroZero F a lam del 0 = 0 ∧
    axisCompZeroDel F a lam del 0 = 0 ∧
    axisCompLamZero F a lam del 0 = 0 ∧
    axisCompLamDel F a lam del 0 = 0 := by
  have u := axis_decomp_unique ha (Submodule.zero_mem _) (Submodule.zero_mem _)
    (Submodule.zero_mem _) (Submodule.zero_mem _)
    (by simp : (0 : A) = (0 : F) • a + 0 + 0 + 0 + 0)
  exact ⟨u.2.1.symm, u.2.2.1.symm, u.2.2.2.1.symm, u.2.2.2.2.symm⟩

/-- Additivity of the four Peirce components $x_{0,0}, x_{0,\delta}, x_{\lambda,0},
x_{\lambda,\delta}$. -/
theorem axisComp_add_all {a : A} {lam del : F}
    (ha : IsPrimitiveAxisOfType F a lam del) (x y : A) :
    axisCompZeroZero F a lam del (x + y) =
      axisCompZeroZero F a lam del x + axisCompZeroZero F a lam del y ∧
    axisCompZeroDel F a lam del (x + y) =
      axisCompZeroDel F a lam del x + axisCompZeroDel F a lam del y ∧
    axisCompLamZero F a lam del (x + y) =
      axisCompLamZero F a lam del x + axisCompLamZero F a lam del y ∧
    axisCompLamDel F a lam del (x + y) =
      axisCompLamDel F a lam del x + axisCompLamDel F a lam del y := by
  have hsum : x + y =
      (axisCoeff F a lam x + axisCoeff F a lam y) • a +
      (axisCompZeroZero F a lam del x + axisCompZeroZero F a lam del y) +
      (axisCompZeroDel F a lam del x + axisCompZeroDel F a lam del y) +
      (axisCompLamZero F a lam del x + axisCompLamZero F a lam del y) +
      (axisCompLamDel F a lam del x + axisCompLamDel F a lam del y) := by
    conv_lhs => rw [eq_axis_decomp ha x, eq_axis_decomp ha y]
    module
  have u := axis_decomp_unique ha
    (Submodule.add_mem _ (axisCompZeroZero_mem ha x) (axisCompZeroZero_mem ha y))
    (Submodule.add_mem _ (axisCompZeroDel_mem ha x) (axisCompZeroDel_mem ha y))
    (Submodule.add_mem _ (axisCompLamZero_mem ha x) (axisCompLamZero_mem ha y))
    (Submodule.add_mem _ (axisCompLamDel_mem ha x) (axisCompLamDel_mem ha y))
    hsum
  exact ⟨u.2.1.symm, u.2.2.1.symm, u.2.2.2.1.symm, u.2.2.2.2.symm⟩

/-- Scalar homogeneity of the four Peirce components $x_{0,0}, x_{0,\delta}, x_{\lambda,0},
x_{\lambda,\delta}$. -/
theorem axisComp_smul_all {a : A} {lam del : F}
    (ha : IsPrimitiveAxisOfType F a lam del) (c : F) (x : A) :
    axisCompZeroZero F a lam del (c • x) = c • axisCompZeroZero F a lam del x ∧
    axisCompZeroDel F a lam del (c • x) = c • axisCompZeroDel F a lam del x ∧
    axisCompLamZero F a lam del (c • x) = c • axisCompLamZero F a lam del x ∧
    axisCompLamDel F a lam del (c • x) = c • axisCompLamDel F a lam del x := by
  have hsmul : c • x =
      (c * axisCoeff F a lam x) • a +
      (c • axisCompZeroZero F a lam del x) +
      (c • axisCompZeroDel F a lam del x) +
      (c • axisCompLamZero F a lam del x) +
      (c • axisCompLamDel F a lam del x) := by
    conv_lhs => rw [eq_axis_decomp ha x]
    module
  have u := axis_decomp_unique ha
    (Submodule.smul_mem _ c (axisCompZeroZero_mem ha x))
    (Submodule.smul_mem _ c (axisCompZeroDel_mem ha x))
    (Submodule.smul_mem _ c (axisCompLamZero_mem ha x))
    (Submodule.smul_mem _ c (axisCompLamDel_mem ha x))
    hsmul
  exact ⟨u.2.1.symm, u.2.2.1.symm, u.2.2.2.1.symm, u.2.2.2.2.symm⟩

/-- An element in $A_1(L_a) \oplus A_0(L_a)$ that is a right $\delta$-eigenvector of `a` lies in
$A_{0,\delta}(a)$. -/
theorem mem_eigenspace₂_zero_del_of_leftZeroOne {a w : A} {lam del : F}
    (ha : IsPrimitiveAxisOfType F a lam del)
    (hwl : w ∈ leftZeroOneSubspace F a) (hwr : w ∈ rightEigenspace F a del) :
    w ∈ eigenspace₂ F a 0 del := by
  have hzo : w ∈ Submodule.span F {a} ⊔ leftEigenspace F a 0 := by
    rw [leftZeroOneSubspace_def, ha.left.primitive] at hwl
    exact hwl
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hzo
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
  have hu₂0 : a * u₂ = 0 := by simpa using (Module.End.mem_eigenspace_iff).mp hu₂
  have hr : (c • a + u₂) * a = del • (c • a + u₂) := (Module.End.mem_eigenspace_iff).mp hwr
  have h1 : (1 - del) • (c • a) = del • u₂ - u₂ * a := by
    calc
      (1 - del) • (c • a) = ((c • a + u₂) * a - del • (c • a + u₂)) +
          (del • u₂ - u₂ * a) := by
        rw [add_mul, smul_mul_assoc, ha.left.idempotent]; module
      _ = del • u₂ - u₂ * a := by rw [hr, sub_self, zero_add]
  have h2 : a * ((1 - del) • (c • a)) = 0 := by
    rw [h1, mul_sub, mul_smul_comm, hu₂0, smul_zero, sub_eq_zero,
      ← axis_comm_mul_eq ha, hu₂0, zero_mul]
  rw [mul_smul_comm, mul_smul_comm, ha.left.idempotent] at h2
  have hc0 : c • a = 0 :=
    (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr ha.right.ne_one.symm)
  rw [hc0, zero_add] at hwr ⊢
  exact mem_eigenspace₂_iff.mpr
    ⟨by rw [hu₂0, zero_smul], (Module.End.mem_eigenspace_iff).mp hwr⟩

/-- An element in $A_1(R_a) \oplus A_0(R_a)$ that is a left $\lambda$-eigenvector of `a` lies in
$A_{\lambda,0}(a)$. -/
theorem mem_eigenspace₂_lam_zero_of_rightZeroOne {a w : A} {lam del : F}
    (ha : IsPrimitiveAxisOfType F a lam del)
    (hwl : w ∈ leftEigenspace F a lam) (hwr : w ∈ rightZeroOneSubspace F a) :
    w ∈ eigenspace₂ F a lam 0 := by
  have hzo : w ∈ Submodule.span F {a} ⊔ rightEigenspace F a 0 := by
    rw [rightZeroOneSubspace_def, ha.right.primitive] at hwr
    exact hwr
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hzo
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
  have hu₂0 : u₂ * a = 0 := by simpa using (Module.End.mem_eigenspace_iff).mp hu₂
  have hl : a * (c • a + u₂) = lam • (c • a + u₂) := (Module.End.mem_eigenspace_iff).mp hwl
  have h1 : (1 - lam) • (c • a) = lam • u₂ - a * u₂ := by
    calc
      (1 - lam) • (c • a) = (a * (c • a + u₂) - lam • (c • a + u₂)) +
          (lam • u₂ - a * u₂) := by
        rw [mul_add, mul_smul_comm, ha.left.idempotent]; module
      _ = lam • u₂ - a * u₂ := by rw [hl, sub_self, zero_add]
  have h2 : ((1 - lam) • (c • a)) * a = 0 := by
    rw [h1, sub_mul, smul_mul_assoc, hu₂0, smul_zero, sub_eq_zero,
      axis_comm_mul_eq ha, hu₂0, mul_zero]
  rw [smul_mul_assoc, smul_mul_assoc, ha.left.idempotent] at h2
  have hc0 : c • a = 0 :=
    (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr ha.left.ne_one.symm)
  rw [hc0, zero_add] at hwl ⊢
  exact mem_eigenspace₂_iff.mpr
    ⟨(Module.End.mem_eigenspace_iff).mp hwl, by rw [hu₂0, zero_smul]⟩

/-- Any element in the intersection of the left and right $(1,0)$-subspaces of `a` has vanishing
$(0,\delta)$-, $(\lambda,0)$-, and $(\lambda,\delta)$-components. -/
theorem comp_zero_of_zeroOne_inter {a w : A} {lam del : F}
    (ha : IsPrimitiveAxisOfType F a lam del)
    (hw : w ∈ leftZeroOneSubspace F a ⊓ rightZeroOneSubspace F a) :
    axisCompZeroDel F a lam del w = 0 ∧
    axisCompLamZero F a lam del w = 0 ∧
    axisCompLamDel F a lam del w = 0 := by
  obtain ⟨hwl, hwr⟩ := Submodule.mem_inf.mp hw
  have hw_l : w ∈ Submodule.span F {a} ⊔ leftEigenspace F a 0 := by
    rw [leftZeroOneSubspace_def, ha.left.primitive] at hwl
    exact hwl
  obtain ⟨u₁, hu₁, u₂, hu₂, hsum⟩ := Submodule.mem_sup.mp hw_l
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
  have hu₂0 : a * u₂ = 0 := by simpa using (Module.End.mem_eigenspace_iff).mp hu₂
  have haw : a * w = c • a := by rw [← hsum, mul_add, axis_mul_smul_self ha, hu₂0, add_zero]
  have haaw : a * (a * w) = c • a := by rw [haw, axis_mul_smul_self ha]
  have h11 : axisCompOneOne F a lam w = c • a := by
    have hsub : c • a - lam • (c • a) = (1 - lam) • (c • a) := by module
    rw [axisCompOneOne_eq ha w, haaw, haw, hsub, smul_smul,
      inv_mul_cancel₀ (sub_ne_zero.mpr ha.left.ne_one.symm), one_smul]
  have h11_coeff : axisCoeff F a lam w • a = c • a := by
    rw [axisCoeff_smul ha.left w, h11]
  have hLd : axisCompLamDel F a lam del w = 0 := by
    rw [axisCompLamDel_eq_formula ha w, haw, axisCoeff_smul ha.left w, h11]
    simp only [smul_mul_assoc, ha.left.idempotent.eq, sub_self, smul_zero]
  have hL0 : axisCompLamZero F a lam del w = 0 := by
    rw [axisCompLamZero_eq ha w, haw, h11_coeff, sub_self, smul_zero, hLd, sub_self]
  have hw_r : w ∈ Submodule.span F {a} ⊔ rightEigenspace F a 0 := by
    rw [rightZeroOneSubspace_def, ha.right.primitive] at hwr
    exact hwr
  obtain ⟨v₁, hv₁, v₂, hv₂, hsum_r⟩ := Submodule.mem_sup.mp hw_r
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
  have hv₂0 : v₂ * a = 0 := by simpa using (Module.End.mem_eigenspace_iff).mp hv₂
  have hwa : w * a = d • a := by
    rw [← hsum_r, add_mul, smul_mul_assoc, ha.left.idempotent, hv₂0, add_zero]
  have h11_r : axisCompOneOne F a lam w = d • a := by
    have h1' : (1 - del) • axisCompOneOne F a lam w = (w * a) * a - del • (w * a) := by
      rw [axisCompOneOne_eq_right ha w, smul_smul,
        mul_inv_cancel₀ (sub_ne_zero.mpr ha.right.ne_one.symm), one_smul]
    have h2' : (1 - del) • axisCompOneOne F a lam w = (1 - del) • (d • a) := by
      rw [h1', hwa, smul_mul_assoc, ha.left.idempotent]; module
    rw [← one_smul F (axisCompOneOne F a lam w),
      ← inv_mul_cancel₀ (sub_ne_zero.mpr ha.right.ne_one.symm),
      ← smul_smul, h2', smul_smul,
      inv_mul_cancel₀ (sub_ne_zero.mpr ha.right.ne_one.symm), one_smul]
  have h11_r_coeff : axisCoeff F a lam w • a = d • a := by
    rw [axisCoeff_smul ha.left w, h11_r]
  have h0d : axisCompZeroDel F a lam del w = 0 := by
    rw [axisCompZeroDel_eq ha w, hwa, h11_r_coeff, sub_self, smul_zero, hLd, sub_self]
  exact ⟨h0d, hL0, hLd⟩

end AxisComponentHelpers

section Lemma41

variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
variable [SMulCommClass F A A] [IsScalarTower F A A]

/-- **Lemma 4.1(i), left form**:
$\sigma = (\alpha_b(1 - \lambda) - \delta') a - \lambda (b_{0,\delta} + b_{0,0})$. -/
theorem twoGenSigma_eq_left {a b : A} {lam del del' : F}
    (ha : IsPrimitiveAxisOfType F a lam del) :
    twoGenSigma F a b lam del' =
      (axisCoeff F a lam b * (1 - lam) - del') • a -
        lam • (axisCompZeroDel F a lam del b + axisCompZeroZero F a lam del b) := by
  dsimp only [twoGenSigma]
  have hab := axis_mul_eq_three ha b
  have hb := eq_axis_decomp ha b
  calc
    a * b - del' • a - lam • b
        = (axisCoeff F a lam b • a +
            lam • (axisCompLamZero F a lam del b + axisCompLamDel F a lam del b)) -
          del' • a -
          lam • (axisCoeff F a lam b • a + axisCompZeroZero F a lam del b +
            axisCompZeroDel F a lam del b + axisCompLamZero F a lam del b +
            axisCompLamDel F a lam del b) := by
          conv_lhs => arg 1; arg 1; rw [hab]
          conv_lhs => arg 2; rw [hb]
    _ = (axisCoeff F a lam b * (1 - lam) - del') • a -
          lam • (axisCompZeroDel F a lam del b + axisCompZeroZero F a lam del b) := by module

/-- **Lemma 4.1(i), right form**:
$\sigma = (\alpha_a(1 - \delta') - \lambda) b - \delta' (a_{0,0} + a_{\lambda',0})$. -/
theorem twoGenSigma_eq_right {a b : A} {lam lam' del' : F}
    (hb : IsPrimitiveAxisOfType F b lam' del') :
    twoGenSigma F a b lam del' =
      (axisCoeff F b lam' a * (1 - del') - lam) • b -
        del' • (axisCompZeroZero F b lam' del' a + axisCompLamZero F b lam' del' a) := by
  dsimp only [twoGenSigma]
  have hab := mul_axis_eq_three hb a
  have ha := eq_axis_decomp hb a
  calc
    a * b - del' • a - lam • b
        = (axisCoeff F b lam' a • b +
            del' • (axisCompZeroDel F b lam' del' a + axisCompLamDel F b lam' del' a)) -
          del' • (axisCoeff F b lam' a • b + axisCompZeroZero F b lam' del' a +
            axisCompZeroDel F b lam' del' a + axisCompLamZero F b lam' del' a +
            axisCompLamDel F b lam' del' a) -
          lam • b := by
          conv_lhs => arg 1; arg 1; rw [hab]
          conv_lhs => arg 1; arg 2; rw [ha]
    _ = (axisCoeff F b lam' a * (1 - del') - lam) • b -
          del' • (axisCompZeroZero F b lam' del' a + axisCompLamZero F b lam' del' a) := by module

/-- **Lemma 4.1(i), intersection membership**:
$\sigma \in (F a \sqcup A_0(L_a)) \sqcap (F b \sqcup A_0(R_b))$. -/
theorem twoGenSigma_mem_inter {a b : A} {lam del lam' del' : F}
    (ha : IsPrimitiveAxisOfType F a lam del) (hb : IsPrimitiveAxisOfType F b lam' del') :
    twoGenSigma F a b lam del' ∈
      (Submodule.span F {a} ⊔ leftEigenspace F a 0) ⊓
        (Submodule.span F {b} ⊔ rightEigenspace F b 0) := by
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
  · rw [twoGenSigma_eq_left (del := del) ha]
    refine Submodule.sub_mem _
      (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)))
    · exact (Module.End.mem_eigenspace_iff).mpr
        (mem_eigenspace₂_iff.mp (axisCompZeroDel_mem ha b)).1
    · exact (Module.End.mem_eigenspace_iff).mpr
        (mem_eigenspace₂_iff.mp (axisCompZeroZero_mem ha b)).1
  · rw [twoGenSigma_eq_right (lam' := lam') hb]
    refine Submodule.sub_mem _
      (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)))
    · exact (Module.End.mem_eigenspace_iff).mpr
        (mem_eigenspace₂_iff.mp (axisCompZeroZero_mem hb a)).2
    · exact (Module.End.mem_eigenspace_iff).mpr
        (mem_eigenspace₂_iff.mp (axisCompLamZero_mem hb a)).2

/-- **Lemma 4.1(ii), left action**:
$a \sigma = (\alpha_b(1 - \lambda) - \delta') a$. -/
theorem axis_mul_twoGenSigma {a b : A} {lam del del' : F}
    (ha : IsPrimitiveAxisOfType F a lam del) :
    a * twoGenSigma F a b lam del' = (axisCoeff F a lam b * (1 - lam) - del') • a := by
  rw [twoGenSigma_eq_left (del := del) ha, mul_sub, axis_mul_smul_self ha, mul_smul_comm, mul_add]
  have h0d : a * axisCompZeroDel F a lam del b = 0 := by
    simpa using (mem_eigenspace₂_iff.mp (axisCompZeroDel_mem ha b)).1
  have h00 : a * axisCompZeroZero F a lam del b = 0 := by
    simpa using (mem_eigenspace₂_iff.mp (axisCompZeroZero_mem ha b)).1
  rw [h0d, h00, add_zero, smul_zero, sub_zero]

/-- **Lemma 4.1(ii), right action**:
$\sigma b = (\alpha_a(1 - \delta') - \lambda) b$. -/
theorem twoGenSigma_mul_axis {a b : A} {lam lam' del' : F}
    (hb : IsPrimitiveAxisOfType F b lam' del') :
    twoGenSigma F a b lam del' * b = (axisCoeff F b lam' a * (1 - del') - lam) • b := by
  rw [twoGenSigma_eq_right (lam' := lam') hb, sub_mul, smul_mul_assoc, hb.left.idempotent,
    smul_mul_assoc, add_mul]
  have h00 : axisCompZeroZero F b lam' del' a * b = 0 := by
    simpa using (mem_eigenspace₂_iff.mp (axisCompZeroZero_mem hb a)).2
  have hL0 : axisCompLamZero F b lam' del' a * b = 0 := by
    simpa using (mem_eigenspace₂_iff.mp (axisCompLamZero_mem hb a)).2
  rw [h00, hL0, add_zero, smul_zero, sub_zero]

/-- **Lemma 4.1(iii), right action on $\sigma'$**:
$\sigma' a \in F a$. -/
theorem twoGenSigma'_mul_axis {a b : A} {lam del lam' : F}
    (ha : IsPrimitiveAxisOfType F a lam del) :
    twoGenSigma' F a b lam' del * a ∈ Submodule.span F {a} := by
  rw [twoGenSigma'_eq_twoGenSigma_swap, twoGenSigma_mul_axis ha]
  exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩

/-- **Lemma 4.1(iii), left action on $\sigma'$**:
$b \sigma' \in F b$. -/
theorem axis_mul_twoGenSigma' {a b : A} {lam' del' del : F}
    (hb : IsPrimitiveAxisOfType F b lam' del') :
    b * twoGenSigma' F a b lam' del ∈ Submodule.span F {b} := by
  rw [twoGenSigma'_eq_twoGenSigma_swap, axis_mul_twoGenSigma hb]
  exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩

end Lemma41

section Proposition42

variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
variable [SMulCommClass F A A] [IsScalarTower F A A]

/-- **Proposition 4.2(i)**: $a (a x) \in F a + F a x$ for all $x \in A$. -/
theorem axis_mul_axis_mul_mem_span {a : A} {lam del : F}
    (ha : IsPrimitiveAxisOfType F a lam del) (x : A) :
    a * (a * x) ∈ Submodule.span F {a, a * x} := by
  rw [axis_mul_axis_mul_eq ha x]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- **Proposition 4.2(ii)**: $(x b) b \in F b + F x b$ for all $x \in A$. -/
theorem mul_axis_mul_axis_mem_span {b : A} {lam' del' : F}
    (hb : IsPrimitiveAxisOfType F b lam' del') (x : A) :
    (x * b) * b ∈ Submodule.span F {b, x * b} := by
  have h1 : (1 - del') • axisCompOneOne F b lam' x = (x * b) * b - del' • (x * b) := by
    rw [axisCompOneOne_eq_right hb x, smul_smul,
      mul_inv_cancel₀ (sub_ne_zero.mpr hb.right.ne_one.symm), one_smul]
  have heq : (x * b) * b =
      (axisCoeff F b lam' x * (1 - del')) • b + del' • (x * b) := by
    calc
      (x * b) * b = ((x * b) * b - del' • (x * b)) + del' • (x * b) := by module
      _ = (1 - del') • axisCompOneOne F b lam' x + del' • (x * b) := by rw [← h1]
      _ = (axisCoeff F b lam' x * (1 - del')) • b + del' • (x * b) := by
            rw [← axisCoeff_smul hb.left x, smul_smul, mul_comm]
  rw [heq]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- **Proposition 4.2(iii)**:
$(a b)(a b) - a((b a) b) \in V = F a + F b + F a b + F b a$. -/
theorem mul_self_sub_axis_mul_mem_twoGenSpan4 {a b : A} {lam del lam' del' : F}
    (ha : IsPrimitiveAxisOfType F a lam del) (hb : IsPrimitiveAxisOfType F b lam' del') :
    (a * b) * (a * b) - a * ((b * a) * b) ∈ twoGenSpan4 F a b := by
  let V := twoGenSpan4 F a b
  have haV : a ∈ V := Submodule.subset_span (by simp)
  have hbV : b ∈ V := Submodule.subset_span (by simp)
  have habV : a * b ∈ V := Submodule.subset_span (by simp)
  have hbaV : b * a ∈ V := Submodule.subset_span (by simp)
  have habbV : (a * b) * b ∈ V := by
    refine Submodule.span_le.mpr ?_ (mul_axis_mul_axis_mem_span hb a)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hbV
    · exact habV
  have hbab_comm : b * (a * b) = (b * a) * b := (axis_comm_mul_eq hb).symm
  have haba_comm : a * (b * a) = (a * b) * a := (axis_comm_mul_eq ha).symm
  let σ := twoGenSigma F a b lam del'
  have h1 : a * (b * σ) - (a * ((b * a) * b) - del' • ((a * b) * a)) ∈ V := by
    have heq : a * (b * σ) - (a * ((b * a) * b) - del' • ((a * b) * a)) = - (lam • (a * b)) := by
      dsimp only [σ, twoGenSigma]
      repeat rw [mul_sub]
      simp only [mul_smul_comm, hb.left.idempotent.eq, hbab_comm, haba_comm]
      module
    rw [heq]
    exact V.neg_mem (V.smul_mem _ habV)
  have h2 : (a * b) * σ - ((a * b) * (a * b) - del' • ((a * b) * a)) ∈ V := by
    have heq : (a * b) * σ - ((a * b) * (a * b) - del' • ((a * b) * a)) =
        - (lam • ((a * b) * b)) := by
      dsimp only [σ, twoGenSigma]
      rw [mul_sub, mul_sub, mul_smul_comm, mul_smul_comm]
      module
    rw [heq]
    exact V.neg_mem (V.smul_mem _ habbV)
  have hσ_mem : σ ∈ leftZeroOneSubspace F a := by
    rw [leftZeroOneSubspace_def, ha.left.primitive]
    exact (Submodule.mem_inf.mp (twoGenSigma_mem_inter ha hb)).1
  have hser := (seress_left_of_type ha.left b hσ_mem).2
  have h3 : a * (b * σ) - (a * b) * σ ∈ V := by
    refine Submodule.span_le.mpr ?_ hser
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact haV
  have hcomb : (a * b) * (a * b) - a * ((b * a) * b) =
      (a * (b * σ) - (a * ((b * a) * b) - del' • ((a * b) * a))) -
      ((a * b) * σ - ((a * b) * (a * b) - del' • ((a * b) * a))) -
      (a * (b * σ) - (a * b) * σ) := by
    module
  rw [hcomb]
  exact V.sub_mem (V.sub_mem h1 h2) h3

/-- **Proposition 4.2(v), left and right action of `a`**:
$a V' \subseteq V'$ and $V' a \subseteq V'$. -/
theorem axis_mul_mem_twoGenSpan5_and_mul_axis {a b : A} {lam del : F}
    (ha : IsPrimitiveAxisOfType F a lam del) :
    ∀ u ∈ twoGenSpan5 F a b, a * u ∈ twoGenSpan5 F a b ∧ u * a ∈ twoGenSpan5 F a b := by
  let V' := twoGenSpan5 F a b
  have haV : a ∈ V' := Submodule.subset_span (by simp)
  have hbV : b ∈ V' := Submodule.subset_span (by simp)
  have habV : a * b ∈ V' := Submodule.subset_span (by simp)
  have hbaV : b * a ∈ V' := Submodule.subset_span (by simp)
  have habaV : (a * b) * a ∈ V' := Submodule.subset_span (by simp)
  intro u hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rw [ha.left.idempotent]
      exact ⟨haV, haV⟩
    · exact ⟨habV, hbaV⟩
    · refine ⟨?_, habaV⟩
      refine Submodule.span_le.mpr ?_ (axis_mul_axis_mul_mem_span ha b)
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact haV
      · exact habV
    · refine ⟨?_, ?_⟩
      · rw [← axis_comm_mul_eq ha]
        exact habaV
      · refine Submodule.span_le.mpr ?_ (mul_axis_mul_axis_mem_span ha b)
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact haV
        · exact hbaV
    · refine ⟨?_, ?_⟩
      · have h1 := axis_mul_axis_mul_mem_span ha (b * a)
        rw [← axis_comm_mul_eq ha] at h1
        refine Submodule.span_le.mpr ?_ h1
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact haV
        · exact habaV
      · refine Submodule.span_le.mpr ?_ (mul_axis_mul_axis_mem_span ha (a * b))
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact haV
        · exact habaV
  | zero => simp
  | add x y _ _ ihx ihy =>
    rw [mul_add, add_mul]
    exact ⟨V'.add_mem ihx.1 ihy.1, V'.add_mem ihx.2 ihy.2⟩
  | smul c x _ ih =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact ⟨V'.smul_mem c ih.1, V'.smul_mem c ih.2⟩

/-- Membership of the five Peirce components of `b` with respect to `a` inside $V'$. -/
theorem axis_comps_mem_twoGenSpan5 {a b : A} {lam del : F}
    (ha : IsPrimitiveAxisOfType F a lam del) :
    axisCompOneOne F a lam b ∈ twoGenSpan5 F a b ∧
    axisCompLamDel F a lam del b ∈ twoGenSpan5 F a b ∧
    axisCompLamZero F a lam del b ∈ twoGenSpan5 F a b ∧
    axisCompZeroDel F a lam del b ∈ twoGenSpan5 F a b ∧
    axisCompZeroZero F a lam del b ∈ twoGenSpan5 F a b := by
  let V' := twoGenSpan5 F a b
  have haV : a ∈ V' := Submodule.subset_span (by simp)
  have hbV : b ∈ V' := Submodule.subset_span (by simp)
  have habV : a * b ∈ V' := Submodule.subset_span (by simp)
  have hbaV : b * a ∈ V' := Submodule.subset_span (by simp)
  have habaV : (a * b) * a ∈ V' := Submodule.subset_span (by simp)
  have haabV : a * (a * b) ∈ V' := (axis_mul_mem_twoGenSpan5_and_mul_axis ha _ habV).1
  have h11 : axisCompOneOne F a lam b ∈ V' := by
    rw [axisCompOneOne_eq ha b]
    exact V'.smul_mem _ (V'.sub_mem haabV (V'.smul_mem _ habV))
  have hLd : axisCompLamDel F a lam del b ∈ V' := by
    rw [axisCompLamDel_eq_formula ha b]
    exact V'.smul_mem _ (V'.sub_mem habaV (V'.smul_mem _ haV))
  have hL0 : axisCompLamZero F a lam del b ∈ V' := by
    rw [axisCompLamZero_eq ha b]
    exact V'.sub_mem (V'.smul_mem _ (V'.sub_mem habV (V'.smul_mem _ haV))) hLd
  have h0d : axisCompZeroDel F a lam del b ∈ V' := by
    rw [axisCompZeroDel_eq ha b]
    exact V'.sub_mem (V'.smul_mem _ (V'.sub_mem hbaV (V'.smul_mem _ haV))) hLd
  have h00 : axisCompZeroZero F a lam del b ∈ V' := by
    rw [axisCompZeroZero_eq ha b]
    exact V'.sub_mem (V'.sub_mem (V'.sub_mem (V'.sub_mem hbV (V'.smul_mem _ haV)) h0d) hL0) hLd
  exact ⟨h11, hLd, hL0, h0d, h00⟩

/-- **Proposition 4.2(iv)**:
$a((b a) b), ((b a) b) a, a((b a) b) a \in V'$. -/
theorem axis_mul_bab_and_bab_mul_axis_mem_twoGenSpan5 {a b : A} {lam del lam' del' : F}
    (ha : IsPrimitiveAxisOfType F a lam del) (hb : IsPrimitiveAxisOfType F b lam' del') :
    a * ((b * a) * b) ∈ twoGenSpan5 F a b ∧
    ((b * a) * b) * a ∈ twoGenSpan5 F a b ∧
    a * (((b * a) * b) * a) ∈ twoGenSpan5 F a b := by
  let V' := twoGenSpan5 F a b
  have haV : a ∈ V' := Submodule.subset_span (by simp)
  have hbaV : b * a ∈ V' := Submodule.subset_span (by simp)
  have habaV : (a * b) * a ∈ V' := Submodule.subset_span (by simp)
  obtain ⟨_, hLd, hL0, h0d, _⟩ := axis_comps_mem_twoGenSpan5 ha
  have habab_left : a * ((b * a) * b) ∈ V' := by
    let w := axisCompLamZero F a lam del b + axisCompLamDel F a lam del b
    have hwV : w ∈ V' := V'.add_mem hL0 hLd
    have hw_lam : w ∈ leftEigenspace F a lam :=
      Submodule.add_mem _
        ((Module.End.mem_eigenspace_iff).mpr (mem_eigenspace₂_iff.mp (axisCompLamZero_mem ha b)).1)
        ((Module.End.mem_eigenspace_iff).mpr (mem_eigenspace₂_iff.mp (axisCompLamDel_mem ha b)).1)
    have hwa : w * a = del • axisCompLamDel F a lam del b := by
      dsimp only [w]
      rw [add_mul, (mem_eigenspace₂_iff.mp (axisCompLamZero_mem ha b)).2,
        (mem_eigenspace₂_iff.mp (axisCompLamDel_mem ha b)).2, zero_smul, zero_add]
    have ha_abab : a * ((a * b) * (a * b)) ∈ V' := by
      have hab_eq := axis_mul_eq_three ha b
      have hww_zo : w * w ∈ leftZeroOneSubspace F a := ha.left.eigenspace_mul_self hw_lam hw_lam
      have hww_zo' : w * w ∈ Submodule.span F {a} ⊔ leftEigenspace F a 0 := by
        rwa [leftZeroOneSubspace_def, ha.left.primitive] at hww_zo
      have ha_ww : a * (w * w) ∈ V' := by
        refine Submodule.span_le.mpr ?_ (axis_mul_mem_span_of_mem_zeroOne ha hww_zo')
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        rw [hz]
        exact haV
      have hexp : a * ((a * b) * (a * b)) =
          (axisCoeff F a lam b ^ 2) • a +
          (axisCoeff F a lam b * lam ^ 3) • w +
          (axisCoeff F a lam b * lam ^ 2 * del) • axisCompLamDel F a lam del b +
          lam ^ 2 • (a * (w * w)) := by
        calc
          a * ((a * b) * (a * b))
              = a * ((axisCoeff F a lam b • a + lam • w) *
                  (axisCoeff F a lam b • a + lam • w)) := by
                rw [hab_eq]
          _ = a * ((axisCoeff F a lam b * axisCoeff F a lam b) • (a * a) +
                (axisCoeff F a lam b * lam) • (a * w) +
                (lam * axisCoeff F a lam b) • (w * a) +
                (lam * lam) • (w * w)) := by
              simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
              module
          _ = (axisCoeff F a lam b ^ 2) • a +
                (axisCoeff F a lam b * lam ^ 3) • w +
                (axisCoeff F a lam b * lam ^ 2 * del) • axisCompLamDel F a lam del b +
                lam ^ 2 • (a * (w * w)) := by
              have haw_eq : a * w = lam • w := by
                simpa using (Module.End.mem_eigenspace_iff).mp hw_lam
              have haLd_eq : a * axisCompLamDel F a lam del b =
                  lam • axisCompLamDel F a lam del b :=
                (mem_eigenspace₂_iff.mp (axisCompLamDel_mem ha b)).1
              rw [ha.left.idempotent, hwa]
              simp only [mul_add, mul_smul_comm, ha.left.idempotent.eq, haw_eq, haLd_eq, smul_smul]
              module
      rw [hexp]
      exact V'.add_mem (V'.add_mem (V'.add_mem (V'.smul_mem _ haV) (V'.smul_mem _ hwV))
        (V'.smul_mem _ hLd)) (V'.smul_mem _ ha_ww)
    have hd_mem :=
      twoGenSpan4_le_twoGenSpan5 F a b (mul_self_sub_axis_mul_mem_twoGenSpan4 ha hb)
    have had_mem : a * ((a * b) * (a * b) - a * ((b * a) * b)) ∈ V' :=
      (axis_mul_mem_twoGenSpan5_and_mul_axis ha _ hd_mem).1
    have haa_bab : a * (a * ((b * a) * b)) ∈ V' := by
      have heq : a * (a * ((b * a) * b)) =
          a * ((a * b) * (a * b)) - a * ((a * b) * (a * b) - a * ((b * a) * b)) := by
        rw [mul_sub]; module
      rw [heq]
      exact V'.sub_mem ha_abab had_mem
    have hquad := axis_mul_axis_mul_eq ha ((b * a) * b)
    have hscaled : lam • (a * ((b * a) * b)) ∈ V' := by
      have heq : lam • (a * ((b * a) * b)) =
          a * (a * ((b * a) * b)) -
            (axisCoeff F a lam ((b * a) * b) * (1 - lam)) • a := by
        rw [hquad]; module
      rw [heq]
      exact V'.sub_mem haa_bab (V'.smul_mem _ haV)
    have hres := V'.smul_mem lam⁻¹ hscaled
    rwa [smul_smul, inv_mul_cancel₀ ha.left.ne_zero, one_smul] at hres
  have hbaba_right : ((b * a) * b) * a ∈ V' := by
    let w' := axisCompZeroDel F a lam del b + axisCompLamDel F a lam del b
    have hw'V : w' ∈ V' := V'.add_mem h0d hLd
    have hw'_del : w' ∈ rightEigenspace F a del :=
      Submodule.add_mem _
        ((Module.End.mem_eigenspace_iff).mpr (mem_eigenspace₂_iff.mp (axisCompZeroDel_mem ha b)).2)
        ((Module.End.mem_eigenspace_iff).mpr (mem_eigenspace₂_iff.mp (axisCompLamDel_mem ha b)).2)
    have haw' : a * w' = lam • axisCompLamDel F a lam del b := by
      dsimp only [w']
      rw [mul_add, (mem_eigenspace₂_iff.mp (axisCompZeroDel_mem ha b)).1,
        (mem_eigenspace₂_iff.mp (axisCompLamDel_mem ha b)).1, zero_smul, zero_add]
    have hbaba_a : ((b * a) * (b * a)) * a ∈ V' := by
      have hba_eq := mul_axis_eq_three ha b
      have hw'w'_zo : w' * w' ∈ rightZeroOneSubspace F a :=
        ha.right.eigenspace_mul_self hw'_del hw'_del
      have hw'w'_a : (w' * w') * a ∈ V' := by
        have hzo : (w' * w') ∈ Submodule.span F {a} ⊔ rightEigenspace F a 0 := by
          rwa [rightZeroOneSubspace_def, ha.right.primitive] at hw'w'_zo
        obtain ⟨u₁, hu₁, u₂, hu₂, hsum⟩ := Submodule.mem_sup.mp hzo
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
        have hu₂0 : u₂ * a = 0 := by simpa using (Module.End.mem_eigenspace_iff).mp hu₂
        rw [← hsum, add_mul, smul_mul_assoc, ha.left.idempotent, hu₂0, add_zero]
        exact V'.smul_mem c haV
      have hexp : ((b * a) * (b * a)) * a =
          (axisCoeff F a lam b ^ 2) • a +
          (axisCoeff F a lam b * del ^ 3) • w' +
          (axisCoeff F a lam b * del ^ 2 * lam) • axisCompLamDel F a lam del b +
          del ^ 2 • ((w' * w') * a) := by
        calc
          ((b * a) * (b * a)) * a
              = ((axisCoeff F a lam b • a + del • w') *
                  (axisCoeff F a lam b • a + del • w')) * a := by
                rw [hba_eq]
          _ = ((axisCoeff F a lam b * axisCoeff F a lam b) • (a * a) +
                (axisCoeff F a lam b * del) • (a * w') +
                (del * axisCoeff F a lam b) • (w' * a) +
                (del * del) • (w' * w')) * a := by
              simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
              module
          _ = (axisCoeff F a lam b ^ 2) • a +
                (axisCoeff F a lam b * del ^ 3) • w' +
                (axisCoeff F a lam b * del ^ 2 * lam) • axisCompLamDel F a lam del b +
                del ^ 2 • ((w' * w') * a) := by
              have hw'a_eq : w' * a = del • w' := by
                simpa using (Module.End.mem_eigenspace_iff).mp hw'_del
              have hLda_eq : axisCompLamDel F a lam del b * a =
                  del • axisCompLamDel F a lam del b :=
                (mem_eigenspace₂_iff.mp (axisCompLamDel_mem ha b)).2
              rw [ha.left.idempotent, haw']
              simp only [add_mul, smul_mul_assoc, ha.left.idempotent.eq, hw'a_eq, hLda_eq,
                smul_smul]
              module
      rw [hexp]
      exact V'.add_mem (V'.add_mem (V'.add_mem (V'.smul_mem _ haV) (V'.smul_mem _ hw'V))
        (V'.smul_mem _ hLd)) (V'.smul_mem _ hw'w'_a)
    let σ' := twoGenSigma' F a b lam' del
    have hσ'_mem : σ' ∈ rightZeroOneSubspace F a := by
      rw [rightZeroOneSubspace_def, ha.right.primitive]
      dsimp only [σ']
      rw [twoGenSigma'_eq_twoGenSigma_swap]
      exact (Submodule.mem_inf.mp (twoGenSigma_mem_inter hb ha)).2
    have hser := (seress_right_of_type ha b hσ'_mem).2
    have hserV : (σ' * b) * a - σ' * (b * a) ∈ V' := by
      refine Submodule.span_le.mpr ?_ hser
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact haV
    have hbb_a : (b * b) * a ∈ V' := by
      rw [hb.left.idempotent]
      exact hbaV
    have hb_ba_V : b * (b * a) ∈ V' := by
      apply twoGenSpan4_le_twoGenSpan5 F a b
      refine Submodule.span_le.mpr ?_ (axis_mul_axis_mul_mem_span hb a)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
    have hdiffV : ((b * a) * b) * a - (b * a) * (b * a) ∈ V' := by
      have heq : ((b * a) * b) * a - (b * a) * (b * a) =
          ((σ' * b) * a - σ' * (b * a)) + del • ((b * b) * a) - del • (b * (b * a)) := by
        dsimp only [σ', twoGenSigma']
        simp only [sub_mul, smul_mul_assoc, axis_comm_mul_eq ha]
        module
      rw [heq]
      exact V'.sub_mem (V'.add_mem hserV (V'.smul_mem _ hbb_a)) (V'.smul_mem _ hb_ba_V)
    have hdiff_a : (((b * a) * b) * a - (b * a) * (b * a)) * a ∈ V' :=
      (axis_mul_mem_twoGenSpan5_and_mul_axis ha _ hdiffV).2
    have hbaba_aa : (((b * a) * b) * a) * a ∈ V' := by
      have heq : (((b * a) * b) * a) * a =
          (((b * a) * b) * a - (b * a) * (b * a)) * a + ((b * a) * (b * a)) * a := by
        rw [sub_mul]; module
      rw [heq]
      exact V'.add_mem hdiff_a hbaba_a
    have h1r : (1 - del) • axisCompOneOne F a lam ((b * a) * b) =
        (((b * a) * b) * a) * a - del • (((b * a) * b) * a) := by
      rw [axisCompOneOne_eq_right ha ((b * a) * b), smul_smul,
        mul_inv_cancel₀ (sub_ne_zero.mpr ha.right.ne_one.symm), one_smul]
    have hscaled : del • (((b * a) * b) * a) ∈ V' := by
      have heq : del • (((b * a) * b) * a) =
          (((b * a) * b) * a) * a -
            (axisCoeff F a lam ((b * a) * b) * (1 - del)) • a := by
        calc
          del • (((b * a) * b) * a)
              = (((b * a) * b) * a) * a -
                  ((((b * a) * b) * a) * a - del • (((b * a) * b) * a)) := by module
          _ = (((b * a) * b) * a) * a - (1 - del) • axisCompOneOne F a lam ((b * a) * b) := by
                rw [← h1r]
          _ = (((b * a) * b) * a) * a -
                (axisCoeff F a lam ((b * a) * b) * (1 - del)) • a := by
                rw [← axisCoeff_smul ha.left ((b * a) * b), smul_smul, mul_comm]
      rw [heq]
      exact V'.sub_mem hbaba_aa (V'.smul_mem _ haV)
    have hres := V'.smul_mem del⁻¹ hscaled
    rwa [smul_smul, inv_mul_cancel₀ ha.right.ne_zero, one_smul] at hres
  exact ⟨habab_left, hbaba_right, (axis_mul_mem_twoGenSpan5_and_mul_axis ha _ hbaba_right).1⟩

/-- **Proposition 4.2(vi)**: $(b a) b \in V'$. -/
theorem bab_mem_twoGenSpan5 {a b : A} {lam del lam' del' : F}
    (ha : IsPrimitiveAxisOfType F a lam del) (hb : IsPrimitiveAxisOfType F b lam' del') :
    (b * a) * b ∈ twoGenSpan5 F a b := by
  let V' := twoGenSpan5 F a b
  have haV : a ∈ V' := Submodule.subset_span (by simp)
  obtain ⟨_, hLd, hL0, h0d, _⟩ := axis_comps_mem_twoGenSpan5 ha
  obtain ⟨habab_left, hbaba_right, _⟩ :=
    axis_mul_bab_and_bab_mul_axis_mem_twoGenSpan5 ha hb
  let z := (b * a) * b
  have haaz : a * (a * z) ∈ V' := (axis_mul_mem_twoGenSpan5_and_mul_axis ha _ habab_left).1
  have hz11 : axisCompOneOne F a lam z ∈ V' := by
    rw [axisCompOneOne_eq ha z]
    exact V'.smul_mem _ (V'.sub_mem haaz (V'.smul_mem _ habab_left))
  have hzLd : axisCompLamDel F a lam del z ∈ V' := by
    rw [axisCompLamDel_eq_formula ha z]
    exact V'.smul_mem _ (V'.sub_mem
      ((axis_mul_mem_twoGenSpan5_and_mul_axis ha (a * z) habab_left).2) (V'.smul_mem _ haV))
  have hzL0 : axisCompLamZero F a lam del z ∈ V' := by
    rw [axisCompLamZero_eq ha z]
    exact V'.sub_mem (V'.smul_mem _ (V'.sub_mem habab_left (V'.smul_mem _ haV))) hzLd
  have hz0d : axisCompZeroDel F a lam del z ∈ V' := by
    rw [axisCompZeroDel_eq ha z]
    exact V'.sub_mem (V'.smul_mem _ (V'.sub_mem hbaba_right (V'.smul_mem _ haV))) hzLd
  have hd_mem :=
    twoGenSpan4_le_twoGenSpan5 F a b (mul_self_sub_axis_mul_mem_twoGenSpan4 ha hb)
  have hab2 : (a * b) * (a * b) ∈ V' := by
    have heq : (a * b) * (a * b) =
        ((a * b) * (a * b) - a * ((b * a) * b)) + a * ((b * a) * b) := by module
    rw [heq]
    exact V'.add_mem hd_mem habab_left
  let w := axisCompLamZero F a lam del b + axisCompLamDel F a lam del b
  have hwV : w ∈ V' := V'.add_mem hL0 hLd
  have hw_lam : w ∈ leftEigenspace F a lam :=
    Submodule.add_mem _
      ((Module.End.mem_eigenspace_iff).mpr (mem_eigenspace₂_iff.mp (axisCompLamZero_mem ha b)).1)
      ((Module.End.mem_eigenspace_iff).mpr (mem_eigenspace₂_iff.mp (axisCompLamDel_mem ha b)).1)
  have hwa : w * a = del • axisCompLamDel F a lam del b := by
    dsimp only [w]
    rw [add_mul, (mem_eigenspace₂_iff.mp (axisCompLamZero_mem ha b)).2,
      (mem_eigenspace₂_iff.mp (axisCompLamDel_mem ha b)).2, zero_smul, zero_add]
  have hwwV : w * w ∈ V' := by
    have hab_eq := axis_mul_eq_three ha b
    have hexp : lam ^ 2 • (w * w) =
        (a * b) * (a * b) - (axisCoeff F a lam b ^ 2) • a -
          (axisCoeff F a lam b * lam ^ 2) • w -
          (axisCoeff F a lam b * lam * del) • axisCompLamDel F a lam del b := by
      calc
        lam ^ 2 • (w * w)
            = ((axisCoeff F a lam b • a + lam • w) *
                (axisCoeff F a lam b • a + lam • w)) -
              (axisCoeff F a lam b ^ 2) • (a * a) -
              (axisCoeff F a lam b * lam) • (a * w) -
              (lam * axisCoeff F a lam b) • (w * a) := by
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
            module
        _ = (a * b) * (a * b) - (axisCoeff F a lam b ^ 2) • a -
              (axisCoeff F a lam b * lam ^ 2) • w -
              (axisCoeff F a lam b * lam * del) • axisCompLamDel F a lam del b := by
            have haw_eq : a * w = lam • w := by
              simpa using (Module.End.mem_eigenspace_iff).mp hw_lam
            rw [← hab_eq, ha.left.idempotent, haw_eq, hwa]
            simp only [smul_smul]
            module
    have hmem : lam ^ 2 • (w * w) ∈ V' := by
      rw [hexp]
      exact V'.sub_mem (V'.sub_mem (V'.sub_mem hab2 (V'.smul_mem _ haV))
        (V'.smul_mem _ hwV)) (V'.smul_mem _ hLd)
    have hres := V'.smul_mem (lam ^ 2)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 ha.left.ne_zero), one_smul] at hres
  have hww_zo : w * w ∈ leftZeroOneSubspace F a := ha.left.eigenspace_mul_self hw_lam hw_lam
  have hww_Ld : axisCompLamDel F a lam del (w * w) = 0 := by
    have hzo : w * w ∈ Submodule.span F {a} ⊔ leftEigenspace F a 0 := by
      rwa [leftZeroOneSubspace_def, ha.left.primitive] at hww_zo
    obtain ⟨u₁, hu₁, u₂, hu₂, hsum⟩ := Submodule.mem_sup.mp hzo
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
    have hu₂0 : a * u₂ = 0 := by simpa using (Module.End.mem_eigenspace_iff).mp hu₂
    have ha_ww : a * (w * w) = c • a := by
      rw [← hsum, mul_add, axis_mul_smul_self ha, hu₂0, add_zero]
    have haa_ww : a * (a * (w * w)) = c • a := by
      rw [ha_ww, axis_mul_smul_self ha]
    have hc11 : axisCompOneOne F a lam (w * w) = c • a := by
      have hsub : c • a - lam • (c • a) = (1 - lam) • (c • a) := by module
      rw [axisCompOneOne_eq ha (w * w), haa_ww, ha_ww, hsub, smul_smul,
        inv_mul_cancel₀ (sub_ne_zero.mpr ha.left.ne_one.symm), one_smul]
    rw [axisCompLamDel_eq_formula ha (w * w), ha_ww, axisCoeff_smul ha.left (w * w), hc11]
    simp only [smul_mul_assoc, ha.left.idempotent.eq, sub_self, smul_zero]
  have hww_L0 : axisCompLamZero F a lam del (w * w) = 0 := by
    have hzo : w * w ∈ Submodule.span F {a} ⊔ leftEigenspace F a 0 := by
      rwa [leftZeroOneSubspace_def, ha.left.primitive] at hww_zo
    obtain ⟨u₁, hu₁, u₂, hu₂, hsum⟩ := Submodule.mem_sup.mp hzo
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
    have hu₂0 : a * u₂ = 0 := by simpa using (Module.End.mem_eigenspace_iff).mp hu₂
    have ha_ww : a * (w * w) = c • a := by
      rw [← hsum, mul_add, axis_mul_smul_self ha, hu₂0, add_zero]
    have haa_ww : a * (a * (w * w)) = c • a := by
      rw [ha_ww, axis_mul_smul_self ha]
    have hc11 : axisCompOneOne F a lam (w * w) = c • a := by
      have hsub : c • a - lam • (c • a) = (1 - lam) • (c • a) := by module
      rw [axisCompOneOne_eq ha (w * w), haa_ww, ha_ww, hsub, smul_smul,
        inv_mul_cancel₀ (sub_ne_zero.mpr ha.left.ne_one.symm), one_smul]
    have h11_coeff : axisCoeff F a lam (w * w) • a = c • a := by
      rw [axisCoeff_smul ha.left (w * w), hc11]
    rw [axisCompLamZero_eq ha (w * w), ha_ww, h11_coeff, sub_self, smul_zero, hww_Ld, sub_self]
  have hww_a : (w * w) * a ∈ V' := (axis_mul_mem_twoGenSpan5_and_mul_axis ha _ hwwV).2
  have hww0d : axisCompZeroDel F a lam del (w * w) ∈ V' := by
    have h11 : axisCoeff F a lam (w * w) • a ∈ V' := V'.smul_mem _ haV
    rw [axisCompZeroDel_eq ha (w * w)]
    exact V'.sub_mem (V'.smul_mem _ (V'.sub_mem hww_a h11))
      (by rw [hww_Ld]; exact V'.zero_mem)
  have hww00 : axisCompZeroZero F a lam del (w * w) ∈ V' := by
    have h11 : axisCoeff F a lam (w * w) • a ∈ V' := V'.smul_mem _ haV
    rw [axisCompZeroZero_eq ha (w * w)]
    exact V'.sub_mem (V'.sub_mem (V'.sub_mem (V'.sub_mem hwwV h11) hww0d)
      (by rw [hww_L0]; exact V'.zero_mem)) (by rw [hww_Ld]; exact V'.zero_mem)
  let b₀ := axisCompZeroZero F a lam del b + axisCompZeroDel F a lam del b
  have hb₀_zo : b₀ ∈ leftZeroOneSubspace F a := by
    rw [leftZeroOneSubspace_def]
    refine Submodule.mem_sup_right (Submodule.add_mem _ ?_ ?_)
    · exact (Module.End.mem_eigenspace_iff).mpr
        (mem_eigenspace₂_iff.mp (axisCompZeroZero_mem ha b)).1
    · exact (Module.End.mem_eigenspace_iff).mpr
        (mem_eigenspace₂_iff.mp (axisCompZeroDel_mem ha b)).1
  have hb₀w_lam : b₀ * w ∈ leftEigenspace F a lam :=
    ha.left.zeroOne_mul_eigenspace hb₀_zo hw_lam
  have hb₀a : b₀ * a = del • axisCompZeroDel F a lam del b := by
    dsimp only [b₀]
    rw [add_mul, (mem_eigenspace₂_iff.mp (axisCompZeroZero_mem ha b)).2,
      (mem_eigenspace₂_iff.mp (axisCompZeroDel_mem ha b)).2, zero_smul, zero_add]
  have hz_exp : z =
      (axisCoeff F a lam b ^ 2 + lam * axisCoeff F a lam (w * w)) • a +
      lam • axisCompZeroZero F a lam del (w * w) +
      ((axisCoeff F a lam b * del) • axisCompZeroDel F a lam del b +
        lam • axisCompZeroDel F a lam del (w * w)) +
      ((axisCoeff F a lam b * lam ^ 2) • axisCompLamZero F a lam del b +
        lam • axisCompLamZero F a lam del (b₀ * w)) +
      ((axisCoeff F a lam b * lam ^ 2 + axisCoeff F a lam b * del) •
        axisCompLamDel F a lam del b +
        lam • axisCompLamDel F a lam del (b₀ * w)) := by
    have hz_bab : z = b * (a * b) := by
      change (b * a) * b = b * (a * b)
      exact axis_comm_mul_eq hb
    have hb_eq : b = axisCoeff F a lam b • a + b₀ + w := by
      dsimp only [b₀, w]
      conv_lhs => rw [eq_axis_decomp ha b]
      module
    have hab_eq := axis_mul_eq_three ha b
    have hww_dec : w * w = axisCoeff F a lam (w * w) • a +
        axisCompZeroZero F a lam del (w * w) + axisCompZeroDel F a lam del (w * w) := by
      conv_lhs => rw [eq_axis_decomp ha (w * w), hww_L0, hww_Ld]
      module
    have hb₀w_dec : b₀ * w = axisCompLamZero F a lam del (b₀ * w) +
        axisCompLamDel F a lam del (b₀ * w) := by
      have ha1 : a * (b₀ * w) = lam • (b₀ * w) :=
        (Module.End.mem_eigenspace_iff).mp hb₀w_lam
      have h1 : axisCompOneOne F a lam (b₀ * w) = 0 := by
        rw [axisCompOneOne_eq ha (b₀ * w), ha1, mul_smul_comm, ha1,
          ← sub_smul, sub_self, zero_smul, smul_zero]
      have hcoeff0 : axisCoeff F a lam (b₀ * w) • a = 0 := by
        rw [axisCoeff_smul ha.left (b₀ * w), h1]
      have hmul3 := axis_mul_eq_three ha (b₀ * w)
      rw [ha1, hcoeff0, zero_add] at hmul3
      calc
        b₀ * w = lam⁻¹ • (lam • (b₀ * w)) := by
              rw [smul_smul, inv_mul_cancel₀ ha.left.ne_zero, one_smul]
        _ = lam⁻¹ • (lam • (axisCompLamZero F a lam del (b₀ * w) +
              axisCompLamDel F a lam del (b₀ * w))) := by rw [hmul3]
        _ = axisCompLamZero F a lam del (b₀ * w) +
              axisCompLamDel F a lam del (b₀ * w) := by
              rw [smul_smul, inv_mul_cancel₀ ha.left.ne_zero, one_smul]
    calc
      z = (axisCoeff F a lam b • a + b₀ + w) * (axisCoeff F a lam b • a + lam • w) := by
            rw [hz_bab]; conv_lhs => arg 1; rw [hb_eq]
            conv_lhs => arg 2; rw [hab_eq]
      _ = (axisCoeff F a lam b * axisCoeff F a lam b) • (a * a) +
            (axisCoeff F a lam b * lam) • (a * w) +
            axisCoeff F a lam b • (b₀ * a) +
            lam • (b₀ * w) +
            axisCoeff F a lam b • (w * a) +
            lam • (w * w) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
          module
      _ = _ := by
          have haw_eq : a * w = lam • w := by
            simpa using (Module.End.mem_eigenspace_iff).mp hw_lam
          conv_lhs => rw [ha.left.idempotent, haw_eq, hb₀a, hwa, hww_dec, hb₀w_dec]
          dsimp only [w]
          simp only [smul_add, smul_smul]
          module
  have huniq := axis_decomp_unique ha
    (Submodule.smul_mem _ lam (axisCompZeroZero_mem ha (w * w)))
    (Submodule.add_mem _
      (Submodule.smul_mem _ _ (axisCompZeroDel_mem ha b))
      (Submodule.smul_mem _ lam (axisCompZeroDel_mem ha (w * w))))
    (Submodule.add_mem _
      (Submodule.smul_mem _ _ (axisCompLamZero_mem ha b))
      (Submodule.smul_mem _ lam (axisCompLamZero_mem ha (b₀ * w))))
    (Submodule.add_mem _
      (Submodule.smul_mem _ _ (axisCompLamDel_mem ha b))
      (Submodule.smul_mem _ lam (axisCompLamDel_mem ha (b₀ * w))))
    hz_exp
  have hz00 : axisCompZeroZero F a lam del z ∈ V' := by
    rw [← huniq.2.1]
    exact V'.smul_mem lam hww00
  change z ∈ V'
  rw [eq_axis_decomp ha z, axisCoeff_smul ha.left z]
  exact V'.add_mem (V'.add_mem (V'.add_mem (V'.add_mem hz11 hz00) hz0d) hzL0) hzLd

/-- **Proposition 4.2(v), left and right action of `b`**:
$b V' \subseteq V'$ and $V' b \subseteq V'$. -/
theorem axis_mul_mem_twoGenSpan5_and_mul_axis_right {a b : A} {lam del lam' del' : F}
    (ha : IsPrimitiveAxisOfType F a lam del) (hb : IsPrimitiveAxisOfType F b lam' del') :
    ∀ u ∈ twoGenSpan5 F a b, b * u ∈ twoGenSpan5 F a b ∧ u * b ∈ twoGenSpan5 F a b := by
  have hswap : twoGenSpan5 F a b = twoGenSpan5 F b a := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact bab_mem_twoGenSpan5 hb ha
    · refine Submodule.span_le.mpr ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact bab_mem_twoGenSpan5 ha hb
  intro u hu
  rw [hswap] at hu ⊢
  exact axis_mul_mem_twoGenSpan5_and_mul_axis hb u hu

end Proposition42

section Theorem43

variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
variable [SMulCommClass F A A] [IsScalarTower F A A]

private lemma all_comp_prods_mem_twoGenSpan5 {a b : A} {lam del lam' del' : F}
    (ha : IsPrimitiveAxisOfType F a lam del) (hb : IsPrimitiveAxisOfType F b lam' del') :
    let c0 := axisCompZeroZero F a lam del b
    let c1 := axisCompZeroDel F a lam del b
    let c2 := axisCompLamZero F a lam del b
    let c3 := axisCompLamDel F a lam del b
    (c0 * c0 ∈ twoGenSpan5 F a b ∧ c1 * c0 ∈ twoGenSpan5 F a b ∧
     c2 * c0 ∈ twoGenSpan5 F a b ∧ c3 * c0 ∈ twoGenSpan5 F a b) ∧
    (c0 * c1 ∈ twoGenSpan5 F a b ∧ c1 * c1 ∈ twoGenSpan5 F a b ∧
     c2 * c1 ∈ twoGenSpan5 F a b ∧ c3 * c1 ∈ twoGenSpan5 F a b) ∧
    (c0 * c2 ∈ twoGenSpan5 F a b ∧ c1 * c2 ∈ twoGenSpan5 F a b ∧
     c2 * c2 ∈ twoGenSpan5 F a b ∧ c3 * c2 ∈ twoGenSpan5 F a b) ∧
    (c0 * c3 ∈ twoGenSpan5 F a b ∧ c1 * c3 ∈ twoGenSpan5 F a b ∧
     c2 * c3 ∈ twoGenSpan5 F a b ∧ c3 * c3 ∈ twoGenSpan5 F a b) := by
  dsimp only
  let V' := twoGenSpan5 F a b
  have haV : a ∈ V' := Submodule.subset_span (by simp)
  obtain ⟨_, hLd, hL0, h0d, h00⟩ := axis_comps_mem_twoGenSpan5 ha
  have hcompV : ∀ z ∈ V',
      axisCompZeroDel F a lam del z ∈ V' ∧
      axisCompLamZero F a lam del z ∈ V' ∧
      axisCompLamDel F a lam del z ∈ V' := by
    intro z hz
    have haz : a * z ∈ V' := (axis_mul_mem_twoGenSpan5_and_mul_axis ha z hz).1
    have hza : z * a ∈ V' := (axis_mul_mem_twoGenSpan5_and_mul_axis ha z hz).2
    have hLd' : axisCompLamDel F a lam del z ∈ V' := by
      rw [axisCompLamDel_eq_formula ha z]
      exact V'.smul_mem _ (V'.sub_mem
        ((axis_mul_mem_twoGenSpan5_and_mul_axis ha _ haz).2) (V'.smul_mem _ haV))
    have h0d' : axisCompZeroDel F a lam del z ∈ V' := by
      rw [axisCompZeroDel_eq ha z]
      exact V'.sub_mem (V'.smul_mem _ (V'.sub_mem hza (V'.smul_mem _ haV))) hLd'
    have hL0' : axisCompLamZero F a lam del z ∈ V' := by
      rw [axisCompLamZero_eq ha z]
      exact V'.sub_mem (V'.smul_mem _ (V'.sub_mem haz (V'.smul_mem _ haV))) hLd'
    exact ⟨h0d', hL0', hLd'⟩
  have h00_l : axisCompZeroZero F a lam del b ∈ leftZeroOneSubspace F a := by
    rw [leftZeroOneSubspace_def]
    exact Submodule.mem_sup_right
      ((Module.End.mem_eigenspace_iff).mpr (mem_eigenspace₂_iff.mp (axisCompZeroZero_mem ha b)).1)
  have h00_r : axisCompZeroZero F a lam del b ∈ rightZeroOneSubspace F a := by
    rw [rightZeroOneSubspace_def]
    exact Submodule.mem_sup_right
      ((Module.End.mem_eigenspace_iff).mpr (mem_eigenspace₂_iff.mp (axisCompZeroZero_mem ha b)).2)
  have h0d_l : axisCompZeroDel F a lam del b ∈ leftZeroOneSubspace F a := by
    rw [leftZeroOneSubspace_def]
    exact Submodule.mem_sup_right
      ((Module.End.mem_eigenspace_iff).mpr (mem_eigenspace₂_iff.mp (axisCompZeroDel_mem ha b)).1)
  have h0d_r : axisCompZeroDel F a lam del b ∈ rightEigenspace F a del :=
    (Module.End.mem_eigenspace_iff).mpr (mem_eigenspace₂_iff.mp (axisCompZeroDel_mem ha b)).2
  have hL0_l : axisCompLamZero F a lam del b ∈ leftEigenspace F a lam :=
    (Module.End.mem_eigenspace_iff).mpr (mem_eigenspace₂_iff.mp (axisCompLamZero_mem ha b)).1
  have hL0_r : axisCompLamZero F a lam del b ∈ rightZeroOneSubspace F a := by
    rw [rightZeroOneSubspace_def]
    exact Submodule.mem_sup_right
      ((Module.End.mem_eigenspace_iff).mpr (mem_eigenspace₂_iff.mp (axisCompLamZero_mem ha b)).2)
  have hLd_l : axisCompLamDel F a lam del b ∈ leftEigenspace F a lam :=
    (Module.End.mem_eigenspace_iff).mpr (mem_eigenspace₂_iff.mp (axisCompLamDel_mem ha b)).1
  have hLd_r : axisCompLamDel F a lam del b ∈ rightEigenspace F a del :=
    (Module.End.mem_eigenspace_iff).mpr (mem_eigenspace₂_iff.mp (axisCompLamDel_mem ha b)).2
  have extract : ∀ {v p00 p0d pL0 pLd : A},
      v ∈ V' →
      p00 ∈ leftZeroOneSubspace F a ⊓ rightZeroOneSubspace F a →
      p0d ∈ eigenspace₂ F a 0 del →
      pL0 ∈ eigenspace₂ F a lam 0 →
      pLd ∈ eigenspace₂ F a lam del →
      p00 + p0d + pL0 + pLd = b * v - axisCoeff F a lam b • (a * v) →
      p00 ∈ V' ∧ p0d ∈ V' ∧ pL0 ∈ V' ∧ pLd ∈ V' := by
    intro v p00 p0d pL0 pLd hvV hp00 hp0d hpL0 hpLd hsum
    let S := b * v - axisCoeff F a lam b • (a * v)
    change p00 + p0d + pL0 + pLd = S at hsum
    have hSV : S ∈ V' := V'.sub_mem
      (axis_mul_mem_twoGenSpan5_and_mul_axis_right ha hb _ hvV).1
      (V'.smul_mem _ (axis_mul_mem_twoGenSpan5_and_mul_axis ha _ hvV).1)
    obtain ⟨hS0d, hSL0, hSLd⟩ := hcompV S hSV
    obtain ⟨h0d_0, hL0_0, hLd_0⟩ := comp_zero_of_zeroOne_inter ha hp00
    have u0d := axis_decomp_unique ha (Submodule.zero_mem _) hp0d
      (Submodule.zero_mem _) (Submodule.zero_mem _) (by simp : p0d = (0 : F) • a + 0 + p0d + 0 + 0)
    have uL0 := axis_decomp_unique ha (Submodule.zero_mem _) (Submodule.zero_mem _)
      hpL0 (Submodule.zero_mem _) (by simp : pL0 = (0 : F) • a + 0 + 0 + pL0 + 0)
    have uLd := axis_decomp_unique ha (Submodule.zero_mem _) (Submodule.zero_mem _)
      (Submodule.zero_mem _) hpLd (by simp : pLd = (0 : F) • a + 0 + 0 + 0 + pLd)
    have h0d_eq : axisCompZeroDel F a lam del S = p0d := by
      rw [← hsum]
      repeat rw [(axisComp_add_all ha _ _).2.1]
      rw [h0d_0, ← u0d.2.2.1, ← uL0.2.2.1, ← uLd.2.2.1]; module
    have hL0_eq : axisCompLamZero F a lam del S = pL0 := by
      rw [← hsum]
      repeat rw [(axisComp_add_all ha _ _).2.2.1]
      rw [hL0_0, ← u0d.2.2.2.1, ← uL0.2.2.2.1, ← uLd.2.2.2.1]; module
    have hLd_eq : axisCompLamDel F a lam del S = pLd := by
      rw [← hsum]
      repeat rw [(axisComp_add_all ha _ _).2.2.2]
      rw [hLd_0, ← u0d.2.2.2.2, ← uL0.2.2.2.2, ← uLd.2.2.2.2]; module
    rw [h0d_eq] at hS0d
    rw [hL0_eq] at hSL0
    rw [hLd_eq] at hSLd
    have hp00_eq : p00 = S - p0d - pL0 - pLd := by rw [← hsum]; module
    rw [hp00_eq]
    exact ⟨V'.sub_mem (V'.sub_mem (V'.sub_mem hSV hS0d) hSL0) hSLd, hS0d, hSL0, hSLd⟩
  have hS_id : ∀ v : A,
      (axisCompZeroZero F a lam del b * v) + (axisCompZeroDel F a lam del b * v) +
      (axisCompLamZero F a lam del b * v) + (axisCompLamDel F a lam del b * v) =
      b * v - axisCoeff F a lam b • (a * v) := by
    intro v
    conv_rhs => arg 1; arg 1; rw [eq_axis_decomp ha b]
    simp only [add_mul, smul_mul_assoc]; module
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact extract h00
      (Submodule.mem_inf.mpr ⟨ha.left.mul_mem_zeroOne h00_l h00_l,
        ha.right.mul_mem_zeroOne h00_r h00_r⟩)
      (mem_eigenspace₂_zero_del_of_leftZeroOne ha
        (ha.left.mul_mem_zeroOne h0d_l h00_l) (ha.right.eigenspace_mul_zeroOne h0d_r h00_r))
      (mem_eigenspace₂_lam_zero_of_rightZeroOne ha
        (ha.left.eigenspace_mul_zeroOne hL0_l h00_l) (ha.right.mul_mem_zeroOne hL0_r h00_r))
      (mem_eigenspace₂_iff.mpr
        ⟨(Module.End.mem_eigenspace_iff).mp (ha.left.eigenspace_mul_zeroOne hLd_l h00_l),
         (Module.End.mem_eigenspace_iff).mp (ha.right.eigenspace_mul_zeroOne hLd_r h00_r)⟩)
      (hS_id _)
  · obtain ⟨h00', h0d', hL0', hLd'⟩ := extract h0d
      (Submodule.mem_inf.mpr ⟨ha.left.mul_mem_zeroOne h0d_l h0d_l,
        ha.right.eigenspace_mul_self h0d_r h0d_r⟩)
      (mem_eigenspace₂_zero_del_of_leftZeroOne ha
        (ha.left.mul_mem_zeroOne h00_l h0d_l) (ha.right.zeroOne_mul_eigenspace h00_r h0d_r))
      (mem_eigenspace₂_lam_zero_of_rightZeroOne ha
        (ha.left.eigenspace_mul_zeroOne hLd_l h0d_l) (ha.right.eigenspace_mul_self hLd_r h0d_r))
      (mem_eigenspace₂_iff.mpr
        ⟨(Module.End.mem_eigenspace_iff).mp (ha.left.eigenspace_mul_zeroOne hL0_l h0d_l),
         (Module.End.mem_eigenspace_iff).mp (ha.right.zeroOne_mul_eigenspace hL0_r h0d_r)⟩)
      (by rw [← hS_id _]; module)
    exact ⟨h0d', h00', hLd', hL0'⟩
  · obtain ⟨h00', h0d', hL0', hLd'⟩ := extract hL0
      (Submodule.mem_inf.mpr ⟨ha.left.eigenspace_mul_self hL0_l hL0_l,
        ha.right.mul_mem_zeroOne hL0_r hL0_r⟩)
      (mem_eigenspace₂_zero_del_of_leftZeroOne ha
        (ha.left.eigenspace_mul_self hLd_l hL0_l) (ha.right.eigenspace_mul_zeroOne hLd_r hL0_r))
      (mem_eigenspace₂_lam_zero_of_rightZeroOne ha
        (ha.left.zeroOne_mul_eigenspace h00_l hL0_l) (ha.right.mul_mem_zeroOne h00_r hL0_r))
      (mem_eigenspace₂_iff.mpr
        ⟨(Module.End.mem_eigenspace_iff).mp (ha.left.zeroOne_mul_eigenspace h0d_l hL0_l),
         (Module.End.mem_eigenspace_iff).mp (ha.right.eigenspace_mul_zeroOne h0d_r hL0_r)⟩)
      (by rw [← hS_id _]; module)
    exact ⟨hL0', hLd', h00', h0d'⟩
  · obtain ⟨h00', h0d', hL0', hLd'⟩ := extract hLd
      (Submodule.mem_inf.mpr ⟨ha.left.eigenspace_mul_self hLd_l hLd_l,
        ha.right.eigenspace_mul_self hLd_r hLd_r⟩)
      (mem_eigenspace₂_zero_del_of_leftZeroOne ha
        (ha.left.eigenspace_mul_self hL0_l hLd_l) (ha.right.zeroOne_mul_eigenspace hL0_r hLd_r))
      (mem_eigenspace₂_lam_zero_of_rightZeroOne ha
        (ha.left.zeroOne_mul_eigenspace h0d_l hLd_l) (ha.right.eigenspace_mul_self h0d_r hLd_r))
      (mem_eigenspace₂_iff.mpr
        ⟨(Module.End.mem_eigenspace_iff).mp (ha.left.zeroOne_mul_eigenspace h00_l hLd_l),
         (Module.End.mem_eigenspace_iff).mp (ha.right.zeroOne_mul_eigenspace h00_r hLd_r)⟩)
      (by rw [← hS_id _]; module)
    exact ⟨hLd', hL0', h0d', h00'⟩

/-- **Theorem 4.3, subalgebra closure** (`\label{thm 2-gen}`, **Theorem A**):
over any field `F`, $V' = F a + F b + F a b + F b a + F (a b) a$ is closed under
multiplication. -/
theorem twoGenSpan5_mul_mem {a b : A} {lam del lam' del' : F}
    (ha : IsPrimitiveAxisOfType F a lam del) (hb : IsPrimitiveAxisOfType F b lam' del') :
    ∀ u ∈ twoGenSpan5 F a b, ∀ v ∈ twoGenSpan5 F a b, u * v ∈ twoGenSpan5 F a b := by
  let V' := twoGenSpan5 F a b
  have haV : a ∈ V' := Submodule.subset_span (by simp)
  obtain ⟨_, hLd, hL0, h0d, h00⟩ := axis_comps_mem_twoGenSpan5 ha
  obtain ⟨p0, p1, p2, p3⟩ :=
    all_comp_prods_mem_twoGenSpan5 ha hb
  let W := Submodule.span F {a, axisCompZeroZero F a lam del b, axisCompZeroDel F a lam del b,
    axisCompLamZero F a lam del b, axisCompLamDel F a lam del b}
  have hVW : V' ≤ W := by
    refine Submodule.span_le.mpr ?_
    intro x hx
    have haW : a ∈ W := Submodule.subset_span (by simp)
    have h00W : axisCompZeroZero F a lam del b ∈ W := Submodule.subset_span (by simp)
    have h0dW : axisCompZeroDel F a lam del b ∈ W := Submodule.subset_span (by simp)
    have hL0W : axisCompLamZero F a lam del b ∈ W := Submodule.subset_span (by simp)
    have hLdW : axisCompLamDel F a lam del b ∈ W := Submodule.subset_span (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact haW
    · rw [eq_axis_decomp ha x]
      exact W.add_mem (W.add_mem (W.add_mem
        (W.add_mem (W.smul_mem (axisCoeff F a lam x) haW) h00W) h0dW) hL0W) hLdW
    · rw [axis_mul_eq_three ha b]
      exact W.add_mem (W.smul_mem (axisCoeff F a lam b) haW)
        (W.smul_mem lam (W.add_mem hL0W hLdW))
    · rw [mul_axis_eq_three ha b]
      exact W.add_mem (W.smul_mem (axisCoeff F a lam b) haW)
        (W.smul_mem del (W.add_mem h0dW hLdW))
    · rw [axis_mul_mul_axis_eq ha b]
      exact W.add_mem (W.smul_mem (axisCoeff F a lam b) haW)
        (W.smul_mem (lam * del) hLdW)
  intro u hu v hv
  have huW := hVW hu
  have hvW := hVW hv
  clear hu hv
  induction huW using Submodule.span_induction with
  | mem x hx =>
    induction hvW using Submodule.span_induction with
    | mem y hy =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · rcases hy with rfl | rfl | rfl | rfl | rfl
        · rw [ha.left.idempotent]; exact haV
        · exact (axis_mul_mem_twoGenSpan5_and_mul_axis ha _ h00).1
        · exact (axis_mul_mem_twoGenSpan5_and_mul_axis ha _ h0d).1
        · exact (axis_mul_mem_twoGenSpan5_and_mul_axis ha _ hL0).1
        · exact (axis_mul_mem_twoGenSpan5_and_mul_axis ha _ hLd).1
      · rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact (axis_mul_mem_twoGenSpan5_and_mul_axis ha _ h00).2
        · exact p0.1
        · exact p1.1
        · exact p2.1
        · exact p3.1
      · rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact (axis_mul_mem_twoGenSpan5_and_mul_axis ha _ h0d).2
        · exact p0.2.1
        · exact p1.2.1
        · exact p2.2.1
        · exact p3.2.1
      · rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact (axis_mul_mem_twoGenSpan5_and_mul_axis ha _ hL0).2
        · exact p0.2.2.1
        · exact p1.2.2.1
        · exact p2.2.2.1
        · exact p3.2.2.1
      · rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact (axis_mul_mem_twoGenSpan5_and_mul_axis ha _ hLd).2
        · exact p0.2.2.2
        · exact p1.2.2.2
        · exact p2.2.2.2
        · exact p3.2.2.2
    | zero => rw [mul_zero]; exact V'.zero_mem
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact V'.add_mem ih₁ ih₂
    | smul c y₁ _ ih => rw [mul_smul_comm]; exact V'.smul_mem c ih
  | zero => rw [zero_mul]; exact V'.zero_mem
  | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul]; exact V'.add_mem ih₁ ih₂
  | smul c x₁ _ ih => rw [smul_mul_assoc]; exact V'.smul_mem c ih

/-- **Theorem 4.3, spanning statement** (`\label{thm 2-gen}`, **Theorem A**):
if $A$ is generated by two primitive axes $a$ and $b$, then $A = F a + F b + F a b + F b a +
F (a b) a$ over any field $F$. -/
theorem twoGenSpan5_eq_top {a b : A} {lam del lam' del' : F}
    (ha : IsPrimitiveAxisOfType F a lam del) (hb : IsPrimitiveAxisOfType F b lam' del')
    (hgen : NonUnitalAlgebra.adjoin F ({a, b} : Set A) = ⊤) :
    twoGenSpan5 F a b = ⊤ := by
  let S : NonUnitalSubalgebra F A :=
    { twoGenSpan5 F a b with
      mul_mem' := fun hu hv ↦
        twoGenSpan5_mul_mem ha hb _ hu _ hv }
  have hle : NonUnitalAlgebra.adjoin F ({a, b} : Set A) ≤ S := by
    refine NonUnitalAlgebra.adjoin_le ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  rw [hgen] at hle
  rw [eq_top_iff]
  intro y _
  exact hle trivial

/-- **Theorem 4.3, dimension bound** (`\label{thm 2-gen}`, **Theorem A**):
if $A$ is generated by two primitive axes $a$ and $b$ of types $(\lambda, \delta)$ and
$(\lambda', \delta')$, then $\dim_F(A) \le 5$ over any field $F$. -/
theorem finrank_le_five_of_two_axes {a b : A} {lam del lam' del' : F}
    (ha : IsPrimitiveAxisOfType F a lam del) (hb : IsPrimitiveAxisOfType F b lam' del')
    (hgen : NonUnitalAlgebra.adjoin F ({a, b} : Set A) = ⊤) :
    FiniteDimensional F A ∧ Module.finrank F A ≤ 5 := by
  let g : Fin 5 → A := ![a, b, a * b, b * a, (a * b) * a]
  have hrange : Set.range g = {a, b, a * b, b * a, (a * b) * a} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Set.mem_insert_iff,
      Set.mem_singleton_iff, g, or_false]
    tauto
  have hspan : Submodule.span F (Set.range g) = ⊤ := by
    rw [hrange]
    exact twoGenSpan5_eq_top ha hb hgen
  have hfin : FiniteDimensional F A := by
    classical
    have hfg : (⊤ : Submodule F A).FG := ⟨Finset.univ.image g, by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hspan⟩
    have : FiniteDimensional F (⊤ : Submodule F A) := Module.Finite.iff_fg.mpr hfg
    exact LinearEquiv.finiteDimensional (Submodule.topEquiv (R := F) (M := A))
  exact ⟨hfin, (finrank_le_of_span_eq_top hspan).trans
    (Nat.le_of_eq (Fintype.card_fin 5))⟩

end Theorem43

end Papers.arxiv_2109_00941

end
