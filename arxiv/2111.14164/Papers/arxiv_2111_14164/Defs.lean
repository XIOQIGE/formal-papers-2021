module

public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Two-Sided Primitive Axes, Fusion Rules, and Miyamoto Involutions

Foundational definitions and structural properties of non-commutative, non-associative,
non-unital primitive axial algebras over a field $F$, following Rowen and Segev
(`arXiv:2111.14164`).

## Main declarations

- `Papers.arxiv_2111_14164.leftEigenspace`, `Papers.arxiv_2111_14164.rightEigenspace`,
  `Papers.arxiv_2111_14164.biEigenspace`, `Papers.arxiv_2111_14164.leftPosSubspace`,
  `Papers.arxiv_2111_14164.rightPosSubspace`, `Papers.arxiv_2111_14164.ppSubspace`,
  `Papers.arxiv_2111_14164.axisPoly`
- `Papers.arxiv_2111_14164.IsZ2Grading`, `Papers.arxiv_2111_14164.IsLeftAxis`,
  `Papers.arxiv_2111_14164.IsPrimitiveLeftAxis`, `Papers.arxiv_2111_14164.IsRightAxis`,
  `Papers.arxiv_2111_14164.IsPrimitiveRightAxis`, `Papers.arxiv_2111_14164.IsPrimitiveAxis`,
  `Papers.arxiv_2111_14164.IsJordanType`, `Papers.arxiv_2111_14164.IsPrimitiveAxialAlgebra`,
  `Papers.arxiv_2111_14164.IsPrimitiveAxialAlgebraOfJordanType`
- `Papers.arxiv_2111_14164.aeval_axisPoly_eq_zero_iff_sup_eigenspace_eq_top`
- `Papers.arxiv_2111_14164.coeff`, `Papers.arxiv_2111_14164.comp00`,
  `Papers.arxiv_2111_14164.compL0`, `Papers.arxiv_2111_14164.comp0D`,
  `Papers.arxiv_2111_14164.compLD`
- `Papers.arxiv_2111_14164.miyamotoLeft`, `Papers.arxiv_2111_14164.miyamotoRight`,
  `Papers.arxiv_2111_14164.miyamotoDiag`, `Papers.arxiv_2111_14164.IsMiyamotoInvolution`
- `Papers.arxiv_2111_14164.IsPrimitiveAxis.map_equiv`,
  `Papers.arxiv_2111_14164.IsPrimitiveAxis.restrict`,
  `Papers.arxiv_2111_14164.span_primitiveAxes_eq_top`

## Source correspondence

- `main.tex` (Introduction):
  - Items (i)–(ii) — `leftEigenspace`, `rightEigenspace`, `biEigenspace`
  - `` (1)–(5) — `axisPoly`, `IsLeftAxis`, `IsPrimitiveLeftAxis`,
    `IsRightAxis`, `IsPrimitiveRightAxis`, `IsPrimitiveAxis`, `IsJordanType`,
    `IsPrimitiveAxialAlgebra`, `IsPrimitiveAxialAlgebraOfJordanType`, eigenspace decomposition
    projections (`coeff`, `comp00`, `compL0`, `comp0D`, `compLD`), and
    $\mathbb{Z}_2 \times \mathbb{Z}_2$-grading rules
  - `` — `miyamotoLeft`, `miyamotoRight`, `miyamotoDiag`, `IsMiyamotoInvolution`
  - Definition (Fusion rules) — `IsZ2Grading`
  - Spanning by primitive axes (cited from `[RoSe2, Theorem 3.3]` in the proof of the Main
    Theorem) — `span_primitiveAxes_eq_top`

## Formalization Notes

In `Definition \ref{maind}` item (4) (`main.tex`, line 399), the source prints
$A_{\lambda, 0} = A_{0, \lambda} = 0$ where the second condition is intended as
$A_{0, \delta} = 0$ for a primitive axis of type $(\lambda, \delta)$ (matching the
decomposition into $A_{1,1} \oplus A_{0,0} \oplus A_{0,\delta} \oplus A_{\lambda,0} \oplus
A_{\lambda,\delta}$ in item (3) and the proof of the Main Theorem, line 1255). Here
`IsJordanType` records `biEigenspace F a l 0 = ⊥ ∧ biEigenspace F a 0 d = ⊥`.
-/

public section

namespace Papers.arxiv_2111_14164

/-! ### 1. Multiplication eigenspaces, subspaces, and axis polynomial -/

section Eigenspaces
variable (F : Type*) {A : Type*} [CommRing F] [NonUnitalNonAssocRing A] [Module F A]

/-- The $\mu$-eigenspace $A_\mu(L_a) = \{v \in A : a v = \mu v\}$ of left multiplication
by `a`. -/
def leftEigenspace [SMulCommClass F A A] (a : A) (μ : F) : Submodule F A :=
  Module.End.eigenspace (LinearMap.mulLeft F a) μ
theorem leftEigenspace_def [SMulCommClass F A A] (a : A) (μ : F) :
    leftEigenspace F a μ = Module.End.eigenspace (LinearMap.mulLeft F a) μ := by rfl
@[simp, grind =] theorem mem_leftEigenspace_iff [SMulCommClass F A A] {a v : A} {μ : F} :
    v ∈ leftEigenspace F a μ ↔ a * v = μ • v := Module.End.mem_eigenspace_iff

/-- The $\nu$-eigenspace $A_\nu(R_a) = \{v \in A : v a = \nu v\}$ of right multiplication
by `a`. -/
def rightEigenspace [IsScalarTower F A A] (a : A) (ν : F) : Submodule F A :=
  Module.End.eigenspace (LinearMap.mulRight F a) ν
theorem rightEigenspace_def [IsScalarTower F A A] (a : A) (ν : F) :
    rightEigenspace F a ν = Module.End.eigenspace (LinearMap.mulRight F a) ν := by rfl
@[simp, grind =] theorem mem_rightEigenspace_iff [IsScalarTower F A A] {a v : A} {ν : F} :
    v ∈ rightEigenspace F a ν ↔ v * a = ν • v := Module.End.mem_eigenspace_iff

/-- The simultaneous $(\mu, \nu)$-eigenspace $A_{\mu,\nu}(a) = A_\mu(L_a) \cap A_\nu(R_a)$. -/
def biEigenspace [IsScalarTower F A A] [SMulCommClass F A A] (a : A) (μ ν : F) : Submodule F A :=
  leftEigenspace F a μ ⊓ rightEigenspace F a ν
theorem biEigenspace_def [IsScalarTower F A A] [SMulCommClass F A A] (a : A) (μ ν : F) :
    biEigenspace F a μ ν = leftEigenspace F a μ ⊓ rightEigenspace F a ν := by rfl
@[simp, grind =] theorem mem_biEigenspace_iff [IsScalarTower F A A] [SMulCommClass F A A]
    {a v : A} {μ ν : F} :
    v ∈ biEigenspace F a μ ν ↔ a * v = μ • v ∧ v * a = ν • v := by simp [biEigenspace]

/-- The positive left-graded subspace $A_1(L_a) + A_0(L_a)$. -/
def leftPosSubspace [SMulCommClass F A A] (a : A) : Submodule F A :=
  leftEigenspace F a 1 ⊔ leftEigenspace F a 0
theorem leftPosSubspace_def [SMulCommClass F A A] (a : A) :
    leftPosSubspace F a = leftEigenspace F a 1 ⊔ leftEigenspace F a 0 := by rfl

/-- The positive right-graded subspace $A_1(R_a) + A_0(R_a)$. -/
def rightPosSubspace [IsScalarTower F A A] (a : A) : Submodule F A :=
  rightEigenspace F a 1 ⊔ rightEigenspace F a 0
theorem rightPosSubspace_def [IsScalarTower F A A] (a : A) :
    rightPosSubspace F a = rightEigenspace F a 1 ⊔ rightEigenspace F a 0 := by rfl

/-- The $++$-subspace $F a + A_{0,0}(a)$ associated with an element `a : A`. -/
def ppSubspace [IsScalarTower F A A] [SMulCommClass F A A] (a : A) : Submodule F A :=
  (F ∙ a) ⊔ biEigenspace F a 0 0
theorem ppSubspace_def [IsScalarTower F A A] [SMulCommClass F A A] (a : A) :
    ppSubspace F a = (F ∙ a) ⊔ biEigenspace F a 0 0 := by rfl
end Eigenspaces

section AxisPoly
/-- The cubic annihilating polynomial $p(t) = t(t - 1)(t - l)$ of an axis of type `l`. -/
noncomputable def axisPoly {F : Type*} [CommRing F] (l : F) : Polynomial F :=
  Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C l)
theorem axisPoly_def {F : Type*} [CommRing F] (l : F) :
    axisPoly l = Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C l) := by rfl
end AxisPoly

/-! ### 2. $\mathbb{Z}_2$-grading (fusion rules) -/

section Z2Grading
variable {F A : Type*} [CommRing F] [NonUnitalNonAssocRing A] [Module F A]

/-- A pair of subspaces `(P, N)` forms a $\mathbb{Z}_2$-grading (fusion rules) if
$P P \subseteq P$, $N N \subseteq P$, $P N \subseteq N$, and $N P \subseteq N$. -/
def IsZ2Grading (P N : Submodule F A) : Prop :=
  (∀ ⦃x y⦄, x ∈ P → y ∈ P → x * y ∈ P) ∧ (∀ ⦃x y⦄, x ∈ N → y ∈ N → x * y ∈ P) ∧
  (∀ ⦃x y⦄, x ∈ P → y ∈ N → x * y ∈ N) ∧ (∀ ⦃x y⦄, x ∈ N → y ∈ P → x * y ∈ N)
@[simp, grind =] theorem isZ2Grading_iff {P N : Submodule F A} :
    IsZ2Grading P N ↔
      (∀ ⦃x y⦄, x ∈ P → y ∈ P → x * y ∈ P) ∧ (∀ ⦃x y⦄, x ∈ N → y ∈ N → x * y ∈ P) ∧
      (∀ ⦃x y⦄, x ∈ P → y ∈ N → x * y ∈ N) ∧ (∀ ⦃x y⦄, x ∈ N → y ∈ P → x * y ∈ N) := Iff.rfl
/-- Even-even multiplication rule $P P \subseteq P$. -/
theorem IsZ2Grading.mul_mem_pos_of_pos_pos {P N : Submodule F A} (h : IsZ2Grading P N)
    {x y : A} (hx : x ∈ P) (hy : y ∈ P) : x * y ∈ P := h.1 hx hy
/-- Odd-odd multiplication rule $N N \subseteq P$. -/
theorem IsZ2Grading.mul_mem_pos_of_neg_neg {P N : Submodule F A} (h : IsZ2Grading P N)
    {x y : A} (hx : x ∈ N) (hy : y ∈ N) : x * y ∈ P := h.2.1 hx hy
/-- Even-odd multiplication rule $P N \subseteq N$. -/
theorem IsZ2Grading.mul_mem_neg_of_pos_neg {P N : Submodule F A} (h : IsZ2Grading P N)
    {x y : A} (hx : x ∈ P) (hy : y ∈ N) : x * y ∈ N := h.2.2.1 hx hy
/-- Odd-even multiplication rule $N P \subseteq N$. -/
theorem IsZ2Grading.mul_mem_neg_of_neg_pos {P N : Submodule F A} (h : IsZ2Grading P N)
    {x y : A} (hx : x ∈ N) (hy : y ∈ P) : x * y ∈ N := h.2.2.2 hx hy
end Z2Grading

/-! ### 3. Cubic polynomial splitting via Lagrange projections -/

section LagrangeSplitting
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private noncomputable def lagrangePoly1 (l : F) : Polynomial F :=
  Polynomial.C (1 - l)⁻¹ * (Polynomial.X * (Polynomial.X - Polynomial.C l))
private noncomputable def lagrangePoly0 (l : F) : Polynomial F :=
  Polynomial.C l⁻¹ * ((Polynomial.X - 1) * (Polynomial.X - Polynomial.C l))
private noncomputable def lagrangePolyL (l : F) : Polynomial F :=
  Polynomial.C (l * (l - 1))⁻¹ * (Polynomial.X * (Polynomial.X - 1))

private noncomputable def lagrangeProj1 (T : Module.End F V) (l : F) : Module.End F V :=
  Polynomial.aeval T (lagrangePoly1 l)
private noncomputable def lagrangeProj0 (T : Module.End F V) (l : F) : Module.End F V :=
  Polynomial.aeval T (lagrangePoly0 l)
private noncomputable def lagrangeProjL (T : Module.End F V) (l : F) : Module.End F V :=
  Polynomial.aeval T (lagrangePolyL l)

private lemma aeval_apply_of_mem_eigenspace {T : Module.End F V} {μ : F} {v : V}
    (hv : v ∈ Module.End.eigenspace T μ) (p : Polynomial F) :
    Polynomial.aeval T p v = Polynomial.eval μ p • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_smul]
  | monomial n c =>
    have hpow : ∀ k : ℕ, (T ^ k) v = μ ^ k • v := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, Module.End.mem_eigenspace_iff.mp hv,
          smul_smul, pow_succ']
        ring_nf
    simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, hpow, smul_smul]

private lemma lagrangeProj_sum (T : Module.End F V) {l : F} (hl0 : l ≠ 0) (hl1 : l ≠ 1) :
    lagrangeProj1 T l + lagrangeProj0 T l + lagrangeProjL T l = 1 := by
  have h1l : (1 : F) - l ≠ 0 := sub_ne_zero.mpr hl1.symm
  have hl1' : l - 1 ≠ 0 := sub_ne_zero.mpr hl1
  have hll1 : l * (l - 1) ≠ 0 := mul_ne_zero hl0 hl1'
  have hc2 : (1 - l)⁻¹ + l⁻¹ + (l * (l - 1))⁻¹ = 0 := by field_simp; ring
  have hc1 : -((1 - l)⁻¹ * l) - l⁻¹ * (1 + l) - (l * (l - 1))⁻¹ = 0 := by field_simp; ring
  have hc0 : l⁻¹ * l = 1 := inv_mul_cancel₀ hl0
  have hp : lagrangePoly1 l + lagrangePoly0 l + lagrangePolyL l = 1 := by
    have h1 : lagrangePoly1 l + lagrangePoly0 l + lagrangePolyL l =
        Polynomial.C ((1 - l)⁻¹ + l⁻¹ + (l * (l - 1))⁻¹) * Polynomial.X ^ 2 +
        Polynomial.C (-((1 - l)⁻¹ * l) - l⁻¹ * (1 + l) - (l * (l - 1))⁻¹) * Polynomial.X +
        Polynomial.C (l⁻¹ * l) := by
      simp only [lagrangePoly1, lagrangePoly0, lagrangePolyL, map_add, map_sub, map_neg,
        map_mul, map_one]; ring
    rw [h1, hc2, hc1, hc0, map_zero, map_one, zero_mul, zero_mul, zero_add, zero_add]
  rw [lagrangeProj1, lagrangeProj0, lagrangeProjL, ← map_add, ← map_add, hp, map_one]

private lemma lagrangeProj1_mem {T : Module.End F V} {l : F}
    (hT : Polynomial.aeval T (axisPoly l) = 0) (v : V) :
    lagrangeProj1 T l v ∈ Module.End.eigenspace T 1 := by
  rw [Module.End.mem_eigenspace_iff, one_smul]
  have h0 : Polynomial.aeval T ((Polynomial.X - 1) * lagrangePoly1 l) = 0 := by
    have hp : (Polynomial.X - 1) * lagrangePoly1 l = Polynomial.C (1 - l)⁻¹ * axisPoly l := by
      simp only [lagrangePoly1, axisPoly]; ring
    rw [hp, map_mul, hT, mul_zero]
  have hv := LinearMap.congr_fun h0 v
  simp only [map_mul, map_sub, Polynomial.aeval_X, map_one, mul_apply_eq_comp,
    LinearMap.sub_apply, one_apply_eq_self, LinearMap.zero_apply] at hv
  exact sub_eq_zero.mp hv

private lemma lagrangeProj0_mem {T : Module.End F V} {l : F}
    (hT : Polynomial.aeval T (axisPoly l) = 0) (v : V) :
    lagrangeProj0 T l v ∈ Module.End.eigenspace T 0 := by
  rw [Module.End.mem_eigenspace_iff, zero_smul]
  have h0 : Polynomial.aeval T (Polynomial.X * lagrangePoly0 l) = 0 := by
    have hp : Polynomial.X * lagrangePoly0 l = Polynomial.C l⁻¹ * axisPoly l := by
      simp only [lagrangePoly0, axisPoly]; ring
    rw [hp, map_mul, hT, mul_zero]
  have hv := LinearMap.congr_fun h0 v
  simpa only [lagrangeProj0, map_mul, Polynomial.aeval_X, mul_apply_eq_comp,
    LinearMap.zero_apply] using hv

private lemma lagrangeProjL_mem {T : Module.End F V} {l : F}
    (hT : Polynomial.aeval T (axisPoly l) = 0) (v : V) :
    lagrangeProjL T l v ∈ Module.End.eigenspace T l := by
  rw [Module.End.mem_eigenspace_iff]
  have h0 : Polynomial.aeval T ((Polynomial.X - Polynomial.C l) * lagrangePolyL l) = 0 := by
    have hp : (Polynomial.X - Polynomial.C l) * lagrangePolyL l =
        Polynomial.C (l * (l - 1))⁻¹ * axisPoly l := by
      simp only [lagrangePolyL, axisPoly]; ring
    rw [hp, map_mul, hT, mul_zero]
  have hv := LinearMap.congr_fun h0 v
  simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, LinearMap.sub_apply,
    LinearMap.smul_apply, one_apply_eq_self, LinearMap.zero_apply] at hv
  exact sub_eq_zero.mp hv

private lemma lagrangeProj1_apply_eig {T : Module.End F V} {l μ : F} {v : V}
    (hv : v ∈ Module.End.eigenspace T μ) :
    lagrangeProj1 T l v = ((1 - l)⁻¹ * (μ * (μ - l))) • v := by
  simpa [lagrangeProj1, lagrangePoly1] using aeval_apply_of_mem_eigenspace hv (lagrangePoly1 l)
private lemma lagrangeProj0_apply_eig {T : Module.End F V} {l μ : F} {v : V}
    (hv : v ∈ Module.End.eigenspace T μ) :
    lagrangeProj0 T l v = (l⁻¹ * ((μ - 1) * (μ - l))) • v := by
  simpa [lagrangeProj0, lagrangePoly0] using aeval_apply_of_mem_eigenspace hv (lagrangePoly0 l)
private lemma lagrangeProjL_apply_eig {T : Module.End F V} {l μ : F} {v : V}
    (hv : v ∈ Module.End.eigenspace T μ) :
    lagrangeProjL T l v = ((l * (l - 1))⁻¹ * (μ * (μ - 1))) • v := by
  simpa [lagrangeProjL, lagrangePolyL] using aeval_apply_of_mem_eigenspace hv (lagrangePolyL l)

/-- An endomorphism `T` over a field `F` is annihilated by `axisPoly l` (with `l ≠ 0` and `l ≠ 1`)
if and only if `V` is the sum of the $1$-, $0$-, and $l$-eigenspaces of `T`. -/
theorem aeval_axisPoly_eq_zero_iff_sup_eigenspace_eq_top (T : Module.End F V) {l : F}
    (hl0 : l ≠ 0) (hl1 : l ≠ 1) :
    Polynomial.aeval T (axisPoly l) = 0 ↔
      Module.End.eigenspace T 1 ⊔ Module.End.eigenspace T 0 ⊔ Module.End.eigenspace T l = ⊤ := by
  constructor
  · intro hT; rw [eq_top_iff]; intro v _
    have hsum : lagrangeProj1 T l v + lagrangeProj0 T l v + lagrangeProjL T l v = v := by
      simpa only [LinearMap.add_apply, one_apply_eq_self] using
        LinearMap.congr_fun (lagrangeProj_sum T hl0 hl1) v
    rw [← hsum]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.mem_sup_left (lagrangeProj1_mem hT v)))
      (Submodule.mem_sup_left (Submodule.mem_sup_right (lagrangeProj0_mem hT v))))
      (Submodule.mem_sup_right (lagrangeProjL_mem hT v))
  · intro htop; ext v; simp only [LinearMap.zero_apply]
    have hv : v ∈ Module.End.eigenspace T 1 ⊔ Module.End.eigenspace T 0 ⊔
        Module.End.eigenspace T l := by rw [htop]; trivial
    rcases Submodule.mem_sup.mp hv with ⟨w, hw, z, hz, rfl⟩
    rcases Submodule.mem_sup.mp hw with ⟨x, hx, y, hy, rfl⟩
    rw [map_add, map_add, aeval_apply_of_mem_eigenspace hx, aeval_apply_of_mem_eigenspace hy,
      aeval_apply_of_mem_eigenspace hz]
    simp [axisPoly]
end LagrangeSplitting

/-! ### 4. Axes, primitive axes, Jordan type, and primitive axial algebras -/

section LeftAxisDefs
variable (F : Type*) {A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
  [SMulCommClass F A A]

/-- An element `a : A` is a left axis of type `l` if `l ≠ 0`, `l ≠ 1`, `a ≠ 0`, `a * a = a`,
`L_a` satisfies `axisPoly l`, and `(A_1(L_a) + A_0(L_a), A_l(L_a))` is a
$\mathbb{Z}_2$-grading of `A`. -/
def IsLeftAxis (l : F) (a : A) : Prop :=
  l ≠ 0 ∧ l ≠ 1 ∧ a ≠ 0 ∧ a * a = a ∧
  Polynomial.aeval (LinearMap.mulLeft F a) (axisPoly l) = 0 ∧
  IsZ2Grading (leftPosSubspace F a) (leftEigenspace F a l)
@[simp, grind =] theorem isLeftAxis_iff {l : F} {a : A} :
    IsLeftAxis F l a ↔ l ≠ 0 ∧ l ≠ 1 ∧ a ≠ 0 ∧ a * a = a ∧
      Polynomial.aeval (LinearMap.mulLeft F a) (axisPoly l) = 0 ∧
      IsZ2Grading (leftPosSubspace F a) (leftEigenspace F a l) := Iff.rfl

/-- A left axis `a` of type `l` is primitive if its left $1$-eigenspace is $F a$. -/
def IsPrimitiveLeftAxis (l : F) (a : A) : Prop :=
  IsLeftAxis F l a ∧ leftEigenspace F a 1 = F ∙ a
@[simp, grind =] theorem isPrimitiveLeftAxis_iff {l : F} {a : A} :
    IsPrimitiveLeftAxis F l a ↔ IsLeftAxis F l a ∧ leftEigenspace F a 1 = F ∙ a := Iff.rfl
end LeftAxisDefs

section RightAxisDefs
variable (F : Type*) {A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A]

/-- An element `a : A` is a right axis of type `d` if `d ≠ 0`, `d ≠ 1`, `a ≠ 0`, `a * a = a`,
`R_a` satisfies `axisPoly d`, and `(A_1(R_a) + A_0(R_a), A_d(R_a))` is a
$\mathbb{Z}_2$-grading of `A`. -/
def IsRightAxis (d : F) (a : A) : Prop :=
  d ≠ 0 ∧ d ≠ 1 ∧ a ≠ 0 ∧ a * a = a ∧
  Polynomial.aeval (LinearMap.mulRight F a) (axisPoly d) = 0 ∧
  IsZ2Grading (rightPosSubspace F a) (rightEigenspace F a d)
@[simp, grind =] theorem isRightAxis_iff {d : F} {a : A} :
    IsRightAxis F d a ↔ d ≠ 0 ∧ d ≠ 1 ∧ a ≠ 0 ∧ a * a = a ∧
      Polynomial.aeval (LinearMap.mulRight F a) (axisPoly d) = 0 ∧
      IsZ2Grading (rightPosSubspace F a) (rightEigenspace F a d) := Iff.rfl

/-- A right axis `a` of type `d` is primitive if its right $1$-eigenspace is $F a$. -/
def IsPrimitiveRightAxis (d : F) (a : A) : Prop :=
  IsRightAxis F d a ∧ rightEigenspace F a 1 = F ∙ a
@[simp, grind =] theorem isPrimitiveRightAxis_iff {d : F} {a : A} :
    IsPrimitiveRightAxis F d a ↔ IsRightAxis F d a ∧ rightEigenspace F a 1 = F ∙ a := Iff.rfl
end RightAxisDefs

section TwoSidedAxisDefs
variable (F : Type*) {A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

/-- A two-sided primitive axis `a` of type `(l, d)` is simultaneously a primitive left axis of
type `l` and a primitive right axis of type `d` whose left and right multiplication operators
commute: `L_a R_a = R_a L_a`. -/
def IsPrimitiveAxis (l d : F) (a : A) : Prop :=
  IsPrimitiveLeftAxis F l a ∧ IsPrimitiveRightAxis F d a ∧
  Commute (LinearMap.mulLeft F a) (LinearMap.mulRight F a)
@[simp, grind =] theorem isPrimitiveAxis_iff {l d : F} {a : A} :
    IsPrimitiveAxis F l d a ↔ IsPrimitiveLeftAxis F l a ∧ IsPrimitiveRightAxis F d a ∧
      Commute (LinearMap.mulLeft F a) (LinearMap.mulRight F a) := Iff.rfl

/-- A primitive axis `a` of type `(l, d)` is of Jordan type if $A_{l, 0}(a) = 0$ and
$A_{0, d}(a) = 0$. -/
def IsJordanType (l d : F) (a : A) : Prop :=
  biEigenspace F a l 0 = ⊥ ∧ biEigenspace F a 0 d = ⊥
@[simp, grind =] theorem isJordanType_iff {l d : F} {a : A} :
    IsJordanType F l d a ↔ biEigenspace F a l 0 = ⊥ ∧ biEigenspace F a 0 d = ⊥ := Iff.rfl
end TwoSidedAxisDefs

section AxialAlgebraDefs
variable (F A : Type*) [Field F] [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

/-- An algebra `A` over `F` is a primitive axial algebra if it is generated as a non-unital
`F`-algebra by a set of two-sided primitive axes (not necessarily of the same type). -/
def IsPrimitiveAxialAlgebra : Prop :=
  ∃ S : Set A, (∀ a ∈ S, ∃ l d : F, IsPrimitiveAxis F l d a) ∧ NonUnitalAlgebra.adjoin F S = ⊤
@[simp, grind =] theorem isPrimitiveAxialAlgebra_iff :
    IsPrimitiveAxialAlgebra F A ↔ ∃ S : Set A, (∀ a ∈ S, ∃ l d : F, IsPrimitiveAxis F l d a) ∧
      NonUnitalAlgebra.adjoin F S = ⊤ := Iff.rfl

/-- An algebra `A` over `F` is a primitive axial algebra of Jordan type if it is generated as a
non-unital `F`-algebra by a set of two-sided primitive axes of Jordan type. -/
def IsPrimitiveAxialAlgebraOfJordanType : Prop :=
  ∃ S : Set A, (∀ a ∈ S, ∃ l d : F, IsPrimitiveAxis F l d a ∧ IsJordanType F l d a) ∧
    NonUnitalAlgebra.adjoin F S = ⊤
@[simp, grind =] theorem isPrimitiveAxialAlgebraOfJordanType_iff :
    IsPrimitiveAxialAlgebraOfJordanType F A ↔
      ∃ S : Set A, (∀ a ∈ S, ∃ l d : F, IsPrimitiveAxis F l d a ∧ IsJordanType F l d a) ∧
        NonUnitalAlgebra.adjoin F S = ⊤ := Iff.rfl
end AxialAlgebraDefs

/-! ### 5. Accessors, eigenspace decomposition, projections, and grading rules -/

section PrimitiveAxisAPI
variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

namespace IsPrimitiveAxis
variable {l d : F} {a : A}

/-- The left eigenvalue `l` of a primitive axis is nonzero. -/
theorem left_ne_zero (ha : IsPrimitiveAxis F l d a) : l ≠ 0 := ha.1.1.1
/-- The left eigenvalue `l` of a primitive axis is not `1`. -/
theorem left_ne_one (ha : IsPrimitiveAxis F l d a) : l ≠ 1 := ha.1.1.2.1
/-- The right eigenvalue `d` of a primitive axis is nonzero. -/
theorem right_ne_zero (ha : IsPrimitiveAxis F l d a) : d ≠ 0 := ha.2.1.1.1
/-- The right eigenvalue `d` of a primitive axis is not `1`. -/
theorem right_ne_one (ha : IsPrimitiveAxis F l d a) : d ≠ 1 := ha.2.1.1.2.1
/-- Every primitive axis is nonzero. -/
theorem ne_zero (ha : IsPrimitiveAxis F l d a) : a ≠ 0 := ha.1.1.2.2.1
/-- Every primitive axis is idempotent: `a * a = a`. -/
theorem mul_self (ha : IsPrimitiveAxis F l d a) : a * a = a := ha.1.1.2.2.2.1
/-- Left multiplication by `a` is annihilated by `axisPoly l`. -/
theorem left_aeval_axisPoly (ha : IsPrimitiveAxis F l d a) :
    Polynomial.aeval (LinearMap.mulLeft F a) (axisPoly l) = 0 := ha.1.1.2.2.2.2.1
/-- Right multiplication by `a` is annihilated by `axisPoly d`. -/
theorem right_aeval_axisPoly (ha : IsPrimitiveAxis F l d a) :
    Polynomial.aeval (LinearMap.mulRight F a) (axisPoly d) = 0 := ha.2.1.1.2.2.2.2.1
/-- Left $\mathbb{Z}_2$-grading (fusion rules) for a primitive axis `a`. -/
theorem left_grading (ha : IsPrimitiveAxis F l d a) :
    IsZ2Grading (leftPosSubspace F a) (leftEigenspace F a l) := ha.1.1.2.2.2.2.2
/-- Right $\mathbb{Z}_2$-grading (fusion rules) for a primitive axis `a`. -/
theorem right_grading (ha : IsPrimitiveAxis F l d a) :
    IsZ2Grading (rightPosSubspace F a) (rightEigenspace F a d) := ha.2.1.1.2.2.2.2.2
/-- Left primitivity: $A_1(L_a) = F a$. -/
theorem leftEigenspace_one (ha : IsPrimitiveAxis F l d a) :
    leftEigenspace F a 1 = F ∙ a := ha.1.2
/-- Right primitivity: $A_1(R_a) = F a$. -/
theorem rightEigenspace_one (ha : IsPrimitiveAxis F l d a) :
    rightEigenspace F a 1 = F ∙ a := ha.2.1.2
/-- Commutativity of left and right multiplication operators by `a`. -/
theorem commute_mul (ha : IsPrimitiveAxis F l d a) :
    Commute (LinearMap.mulLeft F a) (LinearMap.mulRight F a) := ha.2.2
/-- Pointwise associativity `a * (v * a) = (a * v) * a` for a primitive axis `a`. -/
theorem mul_commute (ha : IsPrimitiveAxis F l d a) (v : A) :
    a * (v * a) = (a * v) * a := LinearMap.congr_fun ha.commute_mul v

/-- Simultaneous $(1, 1)$-eigenspace of a primitive axis: $A_{1,1}(a) = F a$. -/
theorem biEigenspace_one_one (ha : IsPrimitiveAxis F l d a) : biEigenspace F a 1 1 = F ∙ a := by
  rw [biEigenspace, ha.leftEigenspace_one, ha.rightEigenspace_one, inf_idem]

/-- For $\nu \ne 1$, the simultaneous $(1, \nu)$-eigenspace vanishes: $A_{1,\nu}(a) = 0$. -/
theorem biEigenspace_one_ne (ha : IsPrimitiveAxis F l d a) {ν : F} (hν : ν ≠ 1) :
    biEigenspace F a 1 ν = ⊥ := by
  rw [eq_bot_iff]; intro v hv; rw [mem_biEigenspace_iff] at hv
  rcases Submodule.mem_span_singleton.mp
    (ha.leftEigenspace_one ▸ (mem_leftEigenspace_iff F).mpr hv.1) with ⟨r, rfl⟩
  have h1 : (r • a) * a = r • a := by rw [smul_mul_assoc, ha.mul_self]
  rw [Submodule.mem_bot]
  exact (smul_eq_zero.mp (by rw [sub_smul, one_smul, ← hv.2, h1, sub_self])).resolve_left
    (sub_ne_zero.mpr hν)

/-- For $\mu \ne 1$, the simultaneous $(\mu, 1)$-eigenspace vanishes: $A_{\mu,1}(a) = 0$. -/
theorem biEigenspace_ne_one (ha : IsPrimitiveAxis F l d a) {μ : F} (hμ : μ ≠ 1) :
    biEigenspace F a μ 1 = ⊥ := by
  rw [eq_bot_iff]; intro v hv; rw [mem_biEigenspace_iff] at hv
  rcases Submodule.mem_span_singleton.mp
    (ha.rightEigenspace_one ▸ (mem_rightEigenspace_iff F).mpr hv.2) with ⟨r, rfl⟩
  have h1 : a * (r • a) = r • a := by rw [mul_smul_comm, ha.mul_self]
  rw [Submodule.mem_bot]
  exact (smul_eq_zero.mp (by rw [sub_smul, one_smul, ← hv.1, h1, sub_self])).resolve_left
    (sub_ne_zero.mpr hμ)
end IsPrimitiveAxis

omit [IsScalarTower F A A] [SMulCommClass F A A] in
private lemma commute_aeval {S T : Module.End F A} (hc : Commute S T) (p : Polynomial F) :
    Commute S (Polynomial.aeval T p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    exact ((Commute.one_right S).smul_right c).mul_right (hc.pow_right n)

omit [SMulCommClass F A A] in
private lemma map_mem_rightEigenspace_of_commute {a : A} {ν : F} {P : Module.End F A}
    (hP : Commute (LinearMap.mulRight F a) P) {v : A} (hv : v ∈ rightEigenspace F a ν) :
    P v ∈ rightEigenspace F a ν := by
  rw [mem_rightEigenspace_iff] at hv ⊢
  rw [show P v * a = P (v * a) from LinearMap.congr_fun hP v, hv, map_smul]

/-- The $F$-linear axis coordinate functional $\alpha_a : A \to F$ extracting the coefficient
of `a` in the $A_{1,1}(a) = F a$ component of the decomposition. -/
noncomputable def coeff {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a) : A →ₗ[F] F :=
  (LinearEquiv.toSpanNonzeroSingleton F A a ha.ne_zero).symm.toLinearMap.comp
    (LinearMap.codRestrict (F ∙ a) (lagrangeProj1 (LinearMap.mulLeft F a) l) fun v ↦ by
      rw [← ha.leftEigenspace_one]; exact lagrangeProj1_mem ha.left_aeval_axisPoly v)
/-- The $F$-linear projection $A \to A$ onto $A_{0,0}(a)$. -/
noncomputable def comp00 {l d : F} {a : A} (_ha : IsPrimitiveAxis F l d a) : A →ₗ[F] A :=
  (lagrangeProj0 (LinearMap.mulLeft F a) l).comp (lagrangeProj0 (LinearMap.mulRight F a) d)
/-- The $F$-linear projection $A \to A$ onto $A_{l,0}(a)$. -/
noncomputable def compL0 {l d : F} {a : A} (_ha : IsPrimitiveAxis F l d a) : A →ₗ[F] A :=
  (lagrangeProjL (LinearMap.mulLeft F a) l).comp (lagrangeProj0 (LinearMap.mulRight F a) d)
/-- The $F$-linear projection $A \to A$ onto $A_{0,d}(a)$. -/
noncomputable def comp0D {l d : F} {a : A} (_ha : IsPrimitiveAxis F l d a) : A →ₗ[F] A :=
  (lagrangeProj0 (LinearMap.mulLeft F a) l).comp (lagrangeProjL (LinearMap.mulRight F a) d)
/-- The $F$-linear projection $A \to A$ onto $A_{l,d}(a)$. -/
noncomputable def compLD {l d : F} {a : A} (_ha : IsPrimitiveAxis F l d a) : A →ₗ[F] A :=
  (lagrangeProjL (LinearMap.mulLeft F a) l).comp (lagrangeProjL (LinearMap.mulRight F a) d)

private lemma coeff_smul_eq_lagrangeProj1 {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a)
    (v : A) : coeff ha v • a = lagrangeProj1 (LinearMap.mulLeft F a) l v :=
  LinearEquiv.toSpanNonzeroSingleton_symm_apply_smul F A a ha.ne_zero
    ⟨lagrangeProj1 (LinearMap.mulLeft F a) l v,
      ha.leftEigenspace_one ▸ lagrangeProj1_mem ha.left_aeval_axisPoly v⟩

private lemma compL0_add_compLD_eq {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a) (v : A) :
    compL0 ha v + compLD ha v = lagrangeProjL (LinearMap.mulLeft F a) l v := by
  have hP1 : lagrangeProjL (LinearMap.mulLeft F a) l
      (lagrangeProj1 (LinearMap.mulRight F a) d v) = 0 := by
    have hm : lagrangeProjL (LinearMap.mulLeft F a) l
        (lagrangeProj1 (LinearMap.mulRight F a) d v) ∈ biEigenspace F a l 1 :=
      ⟨lagrangeProjL_mem ha.left_aeval_axisPoly _,
        map_mem_rightEigenspace_of_commute (commute_aeval ha.commute_mul.symm _)
          (lagrangeProj1_mem ha.right_aeval_axisPoly v)⟩
    rw [ha.biEigenspace_ne_one ha.left_ne_one, Submodule.mem_bot] at hm; exact hm
  have hR : lagrangeProj1 (LinearMap.mulRight F a) d v +
      lagrangeProj0 (LinearMap.mulRight F a) d v +
      lagrangeProjL (LinearMap.mulRight F a) d v = v := by
    simpa only [LinearMap.add_apply, one_apply_eq_self] using
      LinearMap.congr_fun
        (lagrangeProj_sum (LinearMap.mulRight F a) ha.right_ne_zero ha.right_ne_one) v
  conv_rhs => rw [← hR]
  simp only [map_add, hP1, zero_add, compL0, compLD, LinearMap.comp_apply]

namespace IsPrimitiveAxis
variable {l d : F} {a : A}

/-- The projection `comp00 ha v` belongs to $A_{0,0}(a)$. -/
theorem comp00_mem (ha : IsPrimitiveAxis F l d a) (v : A) :
    comp00 ha v ∈ biEigenspace F a 0 0 :=
  ⟨lagrangeProj0_mem ha.left_aeval_axisPoly _,
    map_mem_rightEigenspace_of_commute (commute_aeval ha.commute_mul.symm _)
      (lagrangeProj0_mem ha.right_aeval_axisPoly v)⟩
/-- The projection `compL0 ha v` belongs to $A_{l,0}(a)$. -/
theorem compL0_mem (ha : IsPrimitiveAxis F l d a) (v : A) :
    compL0 ha v ∈ biEigenspace F a l 0 :=
  ⟨lagrangeProjL_mem ha.left_aeval_axisPoly _,
    map_mem_rightEigenspace_of_commute (commute_aeval ha.commute_mul.symm _)
      (lagrangeProj0_mem ha.right_aeval_axisPoly v)⟩
/-- The projection `comp0D ha v` belongs to $A_{0,d}(a)$. -/
theorem comp0D_mem (ha : IsPrimitiveAxis F l d a) (v : A) :
    comp0D ha v ∈ biEigenspace F a 0 d :=
  ⟨lagrangeProj0_mem ha.left_aeval_axisPoly _,
    map_mem_rightEigenspace_of_commute (commute_aeval ha.commute_mul.symm _)
      (lagrangeProjL_mem ha.right_aeval_axisPoly v)⟩
/-- The projection `compLD ha v` belongs to $A_{l,d}(a)$. -/
theorem compLD_mem (ha : IsPrimitiveAxis F l d a) (v : A) :
    compLD ha v ∈ biEigenspace F a l d :=
  ⟨lagrangeProjL_mem ha.left_aeval_axisPoly _,
    map_mem_rightEigenspace_of_commute (commute_aeval ha.commute_mul.symm _)
      (lagrangeProjL_mem ha.right_aeval_axisPoly v)⟩

/-- Five-term eigenspace decomposition of any vector `v : A` relative to a primitive axis `a`:
$v = \alpha_a(v) a + v_{0,0} + v_{l,0} + v_{0,d} + v_{l,d}$. -/
theorem eq_decomp (ha : IsPrimitiveAxis F l d a) (v : A) :
    v = coeff ha v • a + comp00 ha v + compL0 ha v + comp0D ha v + compLD ha v := by
  have hP01 : lagrangeProj0 (LinearMap.mulLeft F a) l
      (lagrangeProj1 (LinearMap.mulRight F a) d v) = 0 := by
    have hm : lagrangeProj0 (LinearMap.mulLeft F a) l
        (lagrangeProj1 (LinearMap.mulRight F a) d v) ∈ biEigenspace F a 0 1 :=
      ⟨lagrangeProj0_mem ha.left_aeval_axisPoly _,
        map_mem_rightEigenspace_of_commute (commute_aeval ha.commute_mul.symm _)
          (lagrangeProj1_mem ha.right_aeval_axisPoly v)⟩
    rw [ha.biEigenspace_ne_one zero_ne_one, Submodule.mem_bot] at hm; exact hm
  have hLsum : lagrangeProj1 (LinearMap.mulLeft F a) l v +
      lagrangeProj0 (LinearMap.mulLeft F a) l v +
      lagrangeProjL (LinearMap.mulLeft F a) l v = v := by
    simpa only [LinearMap.add_apply, one_apply_eq_self] using
      LinearMap.congr_fun
        (lagrangeProj_sum (LinearMap.mulLeft F a) ha.left_ne_zero ha.left_ne_one) v
  have hRsum : lagrangeProj1 (LinearMap.mulRight F a) d v +
      lagrangeProj0 (LinearMap.mulRight F a) d v +
      lagrangeProjL (LinearMap.mulRight F a) d v = v := by
    simpa only [LinearMap.add_apply, one_apply_eq_self] using
      LinearMap.congr_fun
        (lagrangeProj_sum (LinearMap.mulRight F a) ha.right_ne_zero ha.right_ne_one) v
  have h0split : lagrangeProj0 (LinearMap.mulLeft F a) l v = comp00 ha v + comp0D ha v := by
    conv_lhs => rw [← hRsum]
    simp only [map_add, hP01, zero_add, comp00, comp0D, LinearMap.comp_apply]
  rw [coeff_smul_eq_lagrangeProj1 ha v]
  calc v = lagrangeProj1 (LinearMap.mulLeft F a) l v +
        lagrangeProj0 (LinearMap.mulLeft F a) l v +
        lagrangeProjL (LinearMap.mulLeft F a) l v := hLsum.symm
    _ = lagrangeProj1 (LinearMap.mulLeft F a) l v + (comp00 ha v + comp0D ha v) +
        (compL0 ha v + compLD ha v) := by rw [h0split, compL0_add_compLD_eq ha]
    _ = _ := by abel

@[simp, grind =] theorem coeff_self (ha : IsPrimitiveAxis F l d a) : coeff ha a = 1 := by
  have ha1 : a ∈ leftEigenspace F a 1 := by rw [mem_leftEigenspace_iff, ha.mul_self, one_smul]
  have hP : lagrangeProj1 (LinearMap.mulLeft F a) l a = a := by
    rw [lagrangeProj1_apply_eig ha1, one_mul,
      inv_mul_cancel₀ (sub_ne_zero.mpr ha.left_ne_one.symm), one_smul]
  exact sub_eq_zero.mp ((smul_eq_zero.mp (by
    rw [sub_smul, coeff_smul_eq_lagrangeProj1 ha a, hP, one_smul, sub_self])).resolve_right
    ha.ne_zero)
@[simp, grind =] theorem comp00_self (ha : IsPrimitiveAxis F l d a) : comp00 ha a = 0 := by
  have h1 : a ∈ rightEigenspace F a 1 := by rw [mem_rightEigenspace_iff, ha.mul_self, one_smul]
  simp [comp00, lagrangeProj0_apply_eig h1]
@[simp, grind =] theorem compL0_self (ha : IsPrimitiveAxis F l d a) : compL0 ha a = 0 := by
  have h1 : a ∈ rightEigenspace F a 1 := by rw [mem_rightEigenspace_iff, ha.mul_self, one_smul]
  simp [compL0, lagrangeProj0_apply_eig h1]
@[simp, grind =] theorem comp0D_self (ha : IsPrimitiveAxis F l d a) : comp0D ha a = 0 := by
  have h1 : a ∈ rightEigenspace F a 1 := by rw [mem_rightEigenspace_iff, ha.mul_self, one_smul]
  simp [comp0D, lagrangeProjL_apply_eig h1]
@[simp, grind =] theorem compLD_self (ha : IsPrimitiveAxis F l d a) : compLD ha a = 0 := by
  have h1 : a ∈ rightEigenspace F a 1 := by rw [mem_rightEigenspace_iff, ha.mul_self, one_smul]
  simp [compLD, lagrangeProjL_apply_eig h1]

theorem coeff_of_mem_00 (ha : IsPrimitiveAxis F l d a) {v : A} (hv : v ∈ biEigenspace F a 0 0) :
    coeff ha v = 0 :=
  (smul_eq_zero.mp (by rw [coeff_smul_eq_lagrangeProj1 ha v,
    lagrangeProj1_apply_eig hv.1]; simp)).resolve_right ha.ne_zero
theorem comp00_of_mem_00 (ha : IsPrimitiveAxis F l d a) {v : A} (hv : v ∈ biEigenspace F a 0 0) :
    comp00 ha v = v := by
  simp [comp00, lagrangeProj0_apply_eig hv.2, lagrangeProj0_apply_eig hv.1,
    inv_mul_cancel₀ ha.right_ne_zero, inv_mul_cancel₀ ha.left_ne_zero]
theorem compL0_of_mem_00 (ha : IsPrimitiveAxis F l d a) {v : A} (hv : v ∈ biEigenspace F a 0 0) :
    compL0 ha v = 0 := by
  simp [compL0, lagrangeProj0_apply_eig hv.2, lagrangeProjL_apply_eig hv.1,
    inv_mul_cancel₀ ha.right_ne_zero]
theorem comp0D_of_mem_00 (ha : IsPrimitiveAxis F l d a) {v : A} (hv : v ∈ biEigenspace F a 0 0) :
    comp0D ha v = 0 := by simp [comp0D, lagrangeProjL_apply_eig hv.2]
theorem compLD_of_mem_00 (ha : IsPrimitiveAxis F l d a) {v : A} (hv : v ∈ biEigenspace F a 0 0) :
    compLD ha v = 0 := by simp [compLD, lagrangeProjL_apply_eig hv.2]

theorem coeff_of_mem_L0 (ha : IsPrimitiveAxis F l d a) {v : A} (hv : v ∈ biEigenspace F a l 0) :
    coeff ha v = 0 :=
  (smul_eq_zero.mp (by rw [coeff_smul_eq_lagrangeProj1 ha v,
    lagrangeProj1_apply_eig hv.1]; simp)).resolve_right ha.ne_zero
theorem comp00_of_mem_L0 (ha : IsPrimitiveAxis F l d a) {v : A} (hv : v ∈ biEigenspace F a l 0) :
    comp00 ha v = 0 := by
  simp [comp00, lagrangeProj0_apply_eig hv.2, lagrangeProj0_apply_eig hv.1,
    inv_mul_cancel₀ ha.right_ne_zero]
theorem compL0_of_mem_L0 (ha : IsPrimitiveAxis F l d a) {v : A} (hv : v ∈ biEigenspace F a l 0) :
    compL0 ha v = v := by
  have hll1 : l * (l - 1) ≠ 0 := mul_ne_zero ha.left_ne_zero (sub_ne_zero.mpr ha.left_ne_one)
  simp only [compL0, LinearMap.comp_apply, lagrangeProj0_apply_eig hv.2, zero_sub, neg_mul_neg,
    one_mul, inv_mul_cancel₀ ha.right_ne_zero, one_smul, lagrangeProjL_apply_eig hv.1,
    inv_mul_cancel₀ hll1]
theorem comp0D_of_mem_L0 (ha : IsPrimitiveAxis F l d a) {v : A} (hv : v ∈ biEigenspace F a l 0) :
    comp0D ha v = 0 := by simp [comp0D, lagrangeProjL_apply_eig hv.2]
theorem compLD_of_mem_L0 (ha : IsPrimitiveAxis F l d a) {v : A} (hv : v ∈ biEigenspace F a l 0) :
    compLD ha v = 0 := by simp [compLD, lagrangeProjL_apply_eig hv.2]

theorem coeff_of_mem_0D (ha : IsPrimitiveAxis F l d a) {v : A} (hv : v ∈ biEigenspace F a 0 d) :
    coeff ha v = 0 :=
  (smul_eq_zero.mp (by rw [coeff_smul_eq_lagrangeProj1 ha v,
    lagrangeProj1_apply_eig hv.1]; simp)).resolve_right ha.ne_zero
theorem comp00_of_mem_0D (ha : IsPrimitiveAxis F l d a) {v : A} (hv : v ∈ biEigenspace F a 0 d) :
    comp00 ha v = 0 := by simp [comp00, lagrangeProj0_apply_eig hv.2]
theorem compL0_of_mem_0D (ha : IsPrimitiveAxis F l d a) {v : A} (hv : v ∈ biEigenspace F a 0 d) :
    compL0 ha v = 0 := by simp [compL0, lagrangeProj0_apply_eig hv.2]
theorem comp0D_of_mem_0D (ha : IsPrimitiveAxis F l d a) {v : A} (hv : v ∈ biEigenspace F a 0 d) :
    comp0D ha v = v := by
  have hdd1 : d * (d - 1) ≠ 0 := mul_ne_zero ha.right_ne_zero (sub_ne_zero.mpr ha.right_ne_one)
  simp only [comp0D, LinearMap.comp_apply, lagrangeProjL_apply_eig hv.2, inv_mul_cancel₀ hdd1,
    one_smul, lagrangeProj0_apply_eig hv.1, zero_sub, neg_mul_neg, one_mul,
    inv_mul_cancel₀ ha.left_ne_zero]
theorem compLD_of_mem_0D (ha : IsPrimitiveAxis F l d a) {v : A} (hv : v ∈ biEigenspace F a 0 d) :
    compLD ha v = 0 := by
  simp [compLD, lagrangeProjL_apply_eig hv.2, lagrangeProjL_apply_eig hv.1]

theorem coeff_of_mem_LD (ha : IsPrimitiveAxis F l d a) {v : A} (hv : v ∈ biEigenspace F a l d) :
    coeff ha v = 0 :=
  (smul_eq_zero.mp (by rw [coeff_smul_eq_lagrangeProj1 ha v,
    lagrangeProj1_apply_eig hv.1]; simp)).resolve_right ha.ne_zero
theorem comp00_of_mem_LD (ha : IsPrimitiveAxis F l d a) {v : A} (hv : v ∈ biEigenspace F a l d) :
    comp00 ha v = 0 := by simp [comp00, lagrangeProj0_apply_eig hv.2]
theorem compL0_of_mem_LD (ha : IsPrimitiveAxis F l d a) {v : A} (hv : v ∈ biEigenspace F a l d) :
    compL0 ha v = 0 := by simp [compL0, lagrangeProj0_apply_eig hv.2]
theorem comp0D_of_mem_LD (ha : IsPrimitiveAxis F l d a) {v : A} (hv : v ∈ biEigenspace F a l d) :
    comp0D ha v = 0 := by
  simp [comp0D, lagrangeProjL_apply_eig hv.2, lagrangeProj0_apply_eig hv.1]
theorem compLD_of_mem_LD (ha : IsPrimitiveAxis F l d a) {v : A} (hv : v ∈ biEigenspace F a l d) :
    compLD ha v = v := by
  have hdd1 : d * (d - 1) ≠ 0 := mul_ne_zero ha.right_ne_zero (sub_ne_zero.mpr ha.right_ne_one)
  have hll1 : l * (l - 1) ≠ 0 := mul_ne_zero ha.left_ne_zero (sub_ne_zero.mpr ha.left_ne_one)
  simp only [compLD, LinearMap.comp_apply, lagrangeProjL_apply_eig hv.2, inv_mul_cancel₀ hdd1,
    one_smul, lagrangeProjL_apply_eig hv.1, inv_mul_cancel₀ hll1]

/-- Uniqueness of the five-term eigenspace decomposition relative to a primitive axis `a`. -/
theorem decomp_unique (ha : IsPrimitiveAxis F l d a) {r₁ r₂ : F} {c₁ c₂ x₁ x₂ y₁ y₂ z₁ z₂ : A}
    (hc₁ : c₁ ∈ biEigenspace F a 0 0) (hc₂ : c₂ ∈ biEigenspace F a 0 0)
    (hx₁ : x₁ ∈ biEigenspace F a l 0) (hx₂ : x₂ ∈ biEigenspace F a l 0)
    (hy₁ : y₁ ∈ biEigenspace F a 0 d) (hy₂ : y₂ ∈ biEigenspace F a 0 d)
    (hz₁ : z₁ ∈ biEigenspace F a l d) (hz₂ : z₂ ∈ biEigenspace F a l d)
    (heq : r₁ • a + c₁ + x₁ + y₁ + z₁ = r₂ • a + c₂ + x₂ + y₂ + z₂) :
    r₁ = r₂ ∧ c₁ = c₂ ∧ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ :=
  ⟨by simpa [ha.coeff_of_mem_00 hc₁, ha.coeff_of_mem_00 hc₂, ha.coeff_of_mem_L0 hx₁,
      ha.coeff_of_mem_L0 hx₂, ha.coeff_of_mem_0D hy₁, ha.coeff_of_mem_0D hy₂,
      ha.coeff_of_mem_LD hz₁, ha.coeff_of_mem_LD hz₂] using congrArg (coeff ha) heq,
   by simpa [ha.comp00_of_mem_00 hc₁, ha.comp00_of_mem_00 hc₂, ha.comp00_of_mem_L0 hx₁,
      ha.comp00_of_mem_L0 hx₂, ha.comp00_of_mem_0D hy₁, ha.comp00_of_mem_0D hy₂,
      ha.comp00_of_mem_LD hz₁, ha.comp00_of_mem_LD hz₂] using congrArg (comp00 ha) heq,
   by simpa [ha.compL0_of_mem_00 hc₁, ha.compL0_of_mem_00 hc₂, ha.compL0_of_mem_L0 hx₁,
      ha.compL0_of_mem_L0 hx₂, ha.compL0_of_mem_0D hy₁, ha.compL0_of_mem_0D hy₂,
      ha.compL0_of_mem_LD hz₁, ha.compL0_of_mem_LD hz₂] using congrArg (compL0 ha) heq,
   by simpa [ha.comp0D_of_mem_00 hc₁, ha.comp0D_of_mem_00 hc₂, ha.comp0D_of_mem_L0 hx₁,
      ha.comp0D_of_mem_L0 hx₂, ha.comp0D_of_mem_0D hy₁, ha.comp0D_of_mem_0D hy₂,
      ha.comp0D_of_mem_LD hz₁, ha.comp0D_of_mem_LD hz₂] using congrArg (comp0D ha) heq,
   by simpa [ha.compLD_of_mem_00 hc₁, ha.compLD_of_mem_00 hc₂, ha.compLD_of_mem_L0 hx₁,
      ha.compLD_of_mem_L0 hx₂, ha.compLD_of_mem_0D hy₁, ha.compLD_of_mem_0D hy₂,
      ha.compLD_of_mem_LD hz₁, ha.compLD_of_mem_LD hz₂] using congrArg (compLD ha) heq⟩

/-- Uniqueness of the four-term $\mathbb{Z}_2 \times \mathbb{Z}_2$-graded decomposition
$A = A_{++} \oplus A_{l,0} \oplus A_{0,d} \oplus A_{l,d}$. -/
theorem pp_decomp_unique (ha : IsPrimitiveAxis F l d a) {p₁ p₂ x₁ x₂ y₁ y₂ z₁ z₂ : A}
    (hp₁ : p₁ ∈ ppSubspace F a) (hp₂ : p₂ ∈ ppSubspace F a)
    (hx₁ : x₁ ∈ biEigenspace F a l 0) (hx₂ : x₂ ∈ biEigenspace F a l 0)
    (hy₁ : y₁ ∈ biEigenspace F a 0 d) (hy₂ : y₂ ∈ biEigenspace F a 0 d)
    (hz₁ : z₁ ∈ biEigenspace F a l d) (hz₂ : z₂ ∈ biEigenspace F a l d)
    (heq : p₁ + x₁ + y₁ + z₁ = p₂ + x₂ + y₂ + z₂) :
    p₁ = p₂ ∧ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  rcases Submodule.mem_sup.mp hp₁ with ⟨u₁, hu₁, c₁, hc₁, rfl⟩
  rcases Submodule.mem_sup.mp hp₂ with ⟨u₂, hu₂, c₂, hc₂, rfl⟩
  rcases Submodule.mem_span_singleton.mp hu₁ with ⟨r₁, rfl⟩
  rcases Submodule.mem_span_singleton.mp hu₂ with ⟨r₂, rfl⟩
  obtain ⟨hr, hc, hx, hy, hz⟩ := ha.decomp_unique hc₁ hc₂ hx₁ hx₂ hy₁ hy₂ hz₁ hz₂ heq
  exact ⟨by rw [hr, hc], hx, hy, hz⟩

/-- Left multiplication formula $a v = \alpha_a(v) a + l v_{l,0} + l v_{l,d}$. -/
theorem mul_left_eq (ha : IsPrimitiveAxis F l d a) (v : A) :
    a * v = coeff ha v • a + l • compL0 ha v + l • compLD ha v := by
  conv_lhs => rw [ha.eq_decomp v]
  simp only [mul_add, mul_smul_comm, ha.mul_self,
    ((mem_biEigenspace_iff F).mp (ha.comp00_mem v)).1,
    ((mem_biEigenspace_iff F).mp (ha.compL0_mem v)).1,
    ((mem_biEigenspace_iff F).mp (ha.comp0D_mem v)).1,
    ((mem_biEigenspace_iff F).mp (ha.compLD_mem v)).1, zero_smul, add_zero]

/-- Right multiplication formula $v a = \alpha_a(v) a + d v_{0,d} + d v_{l,d}$. -/
theorem mul_right_eq (ha : IsPrimitiveAxis F l d a) (v : A) :
    v * a = coeff ha v • a + d • comp0D ha v + d • compLD ha v := by
  conv_lhs => rw [ha.eq_decomp v]
  simp only [add_mul, smul_mul_assoc, ha.mul_self,
    ((mem_biEigenspace_iff F).mp (ha.comp00_mem v)).2,
    ((mem_biEigenspace_iff F).mp (ha.compL0_mem v)).2,
    ((mem_biEigenspace_iff F).mp (ha.comp0D_mem v)).2,
    ((mem_biEigenspace_iff F).mp (ha.compLD_mem v)).2, zero_smul, add_zero]

/-- Combined left-right multiplication formula $a (v a) = \alpha_a(v) a + l d v_{l,d}$. -/
theorem mul_left_mul_right_eq (ha : IsPrimitiveAxis F l d a) (v : A) :
    a * (v * a) = coeff ha v • a + (l * d) • compLD ha v := by
  rw [ha.mul_right_eq v, mul_add, mul_add, mul_smul_comm, ha.mul_self, mul_smul_comm,
    ((mem_biEigenspace_iff F).mp (ha.comp0D_mem v)).1, zero_smul, smul_zero, add_zero,
    mul_smul_comm, ((mem_biEigenspace_iff F).mp (ha.compLD_mem v)).1, smul_comm, smul_smul]

/-- Characterization of `ppSubspace F a` as `leftPosSubspace F a ⊓ rightPosSubspace F a`. -/
theorem ppSubspace_eq_inf (ha : IsPrimitiveAxis F l d a) :
    ppSubspace F a = leftPosSubspace F a ⊓ rightPosSubspace F a := by
  apply le_antisymm
  · exact sup_le (le_inf (ha.leftEigenspace_one ▸ le_sup_left)
      (ha.rightEigenspace_one ▸ le_sup_left))
      (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right))
  · intro v ⟨hL, hR⟩
    rcases Submodule.mem_sup.mp hL with ⟨u, hu, w, hw, hvL⟩
    rcases Submodule.mem_sup.mp hR with ⟨u', hu', w', hw', hvR⟩
    have hL0 : compL0 ha v = 0 := by
      have h0 : lagrangeProjL (LinearMap.mulLeft F a) l v = 0 := by
        rw [← hvL, map_add, lagrangeProjL_apply_eig hu, lagrangeProjL_apply_eig hw]; simp
      have hcP := (commute_aeval (commute_aeval ha.commute_mul (lagrangePoly0 d)).symm
        (lagrangePolyL l)).symm
      change (Polynomial.aeval (LinearMap.mulLeft F a) (lagrangePolyL l) *
        Polynomial.aeval (LinearMap.mulRight F a) (lagrangePoly0 d)) v = 0
      rw [hcP.eq, mul_apply_eq_comp, ← lagrangeProjL, h0, map_zero]
    have hR0 : lagrangeProjL (LinearMap.mulRight F a) d v = 0 := by
      rw [← hvR, map_add, lagrangeProjL_apply_eig hu', lagrangeProjL_apply_eig hw']; simp
    rw [ha.eq_decomp v, hL0, show comp0D ha v = 0 by simp [comp0D, hR0],
      show compLD ha v = 0 by simp [compLD, hR0], add_zero, add_zero, add_zero]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)))
      (Submodule.mem_sup_right (ha.comp00_mem v))

/-- Characterization of $A_{0,d}(a)$ as `leftPosSubspace F a ⊓ rightEigenspace F a d`. -/
theorem biEigenspace_zero_right_eq_inf (ha : IsPrimitiveAxis F l d a) :
    biEigenspace F a 0 d = leftPosSubspace F a ⊓ rightEigenspace F a d := by
  apply le_antisymm
  · exact le_inf (inf_le_left.trans le_sup_right) inf_le_right
  · intro v ⟨hL, hR⟩; rcases Submodule.mem_sup.mp hL with ⟨u, hu, w, hw, rfl⟩
    have h1 : u ∈ biEigenspace F a 1 d := by
      refine ⟨hu, (mem_rightEigenspace_iff F).mpr ?_⟩
      rcases Submodule.mem_span_singleton.mp (ha.leftEigenspace_one ▸ hu) with ⟨r, rfl⟩
      have hmul := congrArg (a * ·) ((mem_rightEigenspace_iff F).mp hR)
      rw [ha.mul_commute, mul_add, mul_smul_comm, ha.mul_self,
        (mem_leftEigenspace_iff F).mp hw, zero_smul, add_zero, smul_mul_assoc, ha.mul_self,
        mul_smul_comm, mul_add, mul_smul_comm, ha.mul_self,
        (mem_leftEigenspace_iff F).mp hw, zero_smul, add_zero] at hmul
      rw [smul_mul_assoc, ha.mul_self]; exact hmul
    rw [ha.biEigenspace_one_ne ha.right_ne_one, Submodule.mem_bot] at h1
    rw [h1, zero_add] at hR ⊢; exact ⟨hw, hR⟩

/-- Characterization of $A_{l,0}(a)$ as `leftEigenspace F a l ⊓ rightPosSubspace F a`. -/
theorem biEigenspace_left_zero_eq_inf (ha : IsPrimitiveAxis F l d a) :
    biEigenspace F a l 0 = leftEigenspace F a l ⊓ rightPosSubspace F a := by
  apply le_antisymm
  · exact le_inf inf_le_left (inf_le_right.trans le_sup_right)
  · intro v ⟨hL, hR⟩; rcases Submodule.mem_sup.mp hR with ⟨u, hu, w, hw, rfl⟩
    have h1 : u ∈ biEigenspace F a l 1 := by
      refine ⟨(mem_leftEigenspace_iff F).mpr ?_, hu⟩
      rcases Submodule.mem_span_singleton.mp (ha.rightEigenspace_one ▸ hu) with ⟨r, rfl⟩
      have hmul := congrArg (· * a) ((mem_leftEigenspace_iff F).mp hL)
      rw [← ha.mul_commute, add_mul, smul_mul_assoc, ha.mul_self,
        (mem_rightEigenspace_iff F).mp hw, zero_smul, add_zero, mul_smul_comm, ha.mul_self,
        smul_mul_assoc, add_mul, smul_mul_assoc, ha.mul_self,
        (mem_rightEigenspace_iff F).mp hw, zero_smul, add_zero] at hmul
      rw [mul_smul_comm, ha.mul_self]; exact hmul
    rw [ha.biEigenspace_ne_one ha.left_ne_one, Submodule.mem_bot] at h1
    rw [h1, zero_add] at hL ⊢; exact ⟨hL, hw⟩

/-! #### The 16 $\mathbb{Z}_2 \times \mathbb{Z}_2$-grading multiplication rules -/

theorem mul_mem_pp_of_pp_pp (ha : IsPrimitiveAxis F l d a) {x y : A}
    (hx : x ∈ ppSubspace F a) (hy : y ∈ ppSubspace F a) : x * y ∈ ppSubspace F a := by
  rw [ha.ppSubspace_eq_inf] at hx hy ⊢
  exact ⟨ha.left_grading.1 hx.1 hy.1, ha.right_grading.1 hx.2 hy.2⟩
theorem mul_mem_0D_of_pp_0D (ha : IsPrimitiveAxis F l d a) {x y : A}
    (hx : x ∈ ppSubspace F a) (hy : y ∈ biEigenspace F a 0 d) : x * y ∈ biEigenspace F a 0 d := by
  rw [ha.ppSubspace_eq_inf] at hx; rw [ha.biEigenspace_zero_right_eq_inf] at hy ⊢
  exact ⟨ha.left_grading.1 hx.1 hy.1, ha.right_grading.2.2.1 hx.2 hy.2⟩
theorem mul_mem_L0_of_pp_L0 (ha : IsPrimitiveAxis F l d a) {x y : A}
    (hx : x ∈ ppSubspace F a) (hy : y ∈ biEigenspace F a l 0) : x * y ∈ biEigenspace F a l 0 := by
  rw [ha.ppSubspace_eq_inf] at hx; rw [ha.biEigenspace_left_zero_eq_inf] at hy ⊢
  exact ⟨ha.left_grading.2.2.1 hx.1 hy.1, ha.right_grading.1 hx.2 hy.2⟩
theorem mul_mem_LD_of_pp_LD (ha : IsPrimitiveAxis F l d a) {x y : A}
    (hx : x ∈ ppSubspace F a) (hy : y ∈ biEigenspace F a l d) : x * y ∈ biEigenspace F a l d := by
  rw [ha.ppSubspace_eq_inf] at hx
  exact ⟨ha.left_grading.2.2.1 hx.1 hy.1, ha.right_grading.2.2.1 hx.2 hy.2⟩
theorem mul_mem_0D_of_0D_pp (ha : IsPrimitiveAxis F l d a) {x y : A}
    (hx : x ∈ biEigenspace F a 0 d) (hy : y ∈ ppSubspace F a) : x * y ∈ biEigenspace F a 0 d := by
  rw [ha.ppSubspace_eq_inf] at hy; rw [ha.biEigenspace_zero_right_eq_inf] at hx ⊢
  exact ⟨ha.left_grading.1 hx.1 hy.1, ha.right_grading.2.2.2 hx.2 hy.2⟩
theorem mul_mem_pp_of_0D_0D (ha : IsPrimitiveAxis F l d a) {x y : A}
    (hx : x ∈ biEigenspace F a 0 d) (hy : y ∈ biEigenspace F a 0 d) : x * y ∈ ppSubspace F a := by
  rw [ha.biEigenspace_zero_right_eq_inf] at hx hy; rw [ha.ppSubspace_eq_inf]
  exact ⟨ha.left_grading.1 hx.1 hy.1, ha.right_grading.2.1 hx.2 hy.2⟩
theorem mul_mem_LD_of_0D_L0 (ha : IsPrimitiveAxis F l d a) {x y : A}
    (hx : x ∈ biEigenspace F a 0 d) (hy : y ∈ biEigenspace F a l 0) :
    x * y ∈ biEigenspace F a l d := by
  rw [ha.biEigenspace_zero_right_eq_inf] at hx; rw [ha.biEigenspace_left_zero_eq_inf] at hy
  exact ⟨ha.left_grading.2.2.1 hx.1 hy.1, ha.right_grading.2.2.2 hx.2 hy.2⟩
theorem mul_mem_L0_of_0D_LD (ha : IsPrimitiveAxis F l d a) {x y : A}
    (hx : x ∈ biEigenspace F a 0 d) (hy : y ∈ biEigenspace F a l d) :
    x * y ∈ biEigenspace F a l 0 := by
  rw [ha.biEigenspace_zero_right_eq_inf] at hx; rw [ha.biEigenspace_left_zero_eq_inf]
  exact ⟨ha.left_grading.2.2.1 hx.1 hy.1, ha.right_grading.2.1 hx.2 hy.2⟩
theorem mul_mem_L0_of_L0_pp (ha : IsPrimitiveAxis F l d a) {x y : A}
    (hx : x ∈ biEigenspace F a l 0) (hy : y ∈ ppSubspace F a) : x * y ∈ biEigenspace F a l 0 := by
  rw [ha.ppSubspace_eq_inf] at hy; rw [ha.biEigenspace_left_zero_eq_inf] at hx ⊢
  exact ⟨ha.left_grading.2.2.2 hx.1 hy.1, ha.right_grading.1 hx.2 hy.2⟩
theorem mul_mem_LD_of_L0_0D (ha : IsPrimitiveAxis F l d a) {x y : A}
    (hx : x ∈ biEigenspace F a l 0) (hy : y ∈ biEigenspace F a 0 d) :
    x * y ∈ biEigenspace F a l d := by
  rw [ha.biEigenspace_left_zero_eq_inf] at hx; rw [ha.biEigenspace_zero_right_eq_inf] at hy
  exact ⟨ha.left_grading.2.2.2 hx.1 hy.1, ha.right_grading.2.2.1 hx.2 hy.2⟩
theorem mul_mem_pp_of_L0_L0 (ha : IsPrimitiveAxis F l d a) {x y : A}
    (hx : x ∈ biEigenspace F a l 0) (hy : y ∈ biEigenspace F a l 0) : x * y ∈ ppSubspace F a := by
  rw [ha.biEigenspace_left_zero_eq_inf] at hx hy; rw [ha.ppSubspace_eq_inf]
  exact ⟨ha.left_grading.2.1 hx.1 hy.1, ha.right_grading.1 hx.2 hy.2⟩
theorem mul_mem_0D_of_L0_LD (ha : IsPrimitiveAxis F l d a) {x y : A}
    (hx : x ∈ biEigenspace F a l 0) (hy : y ∈ biEigenspace F a l d) :
    x * y ∈ biEigenspace F a 0 d := by
  rw [ha.biEigenspace_left_zero_eq_inf] at hx; rw [ha.biEigenspace_zero_right_eq_inf]
  exact ⟨ha.left_grading.2.1 hx.1 hy.1, ha.right_grading.2.2.1 hx.2 hy.2⟩
theorem mul_mem_LD_of_LD_pp (ha : IsPrimitiveAxis F l d a) {x y : A}
    (hx : x ∈ biEigenspace F a l d) (hy : y ∈ ppSubspace F a) : x * y ∈ biEigenspace F a l d := by
  rw [ha.ppSubspace_eq_inf] at hy
  exact ⟨ha.left_grading.2.2.2 hx.1 hy.1, ha.right_grading.2.2.2 hx.2 hy.2⟩
theorem mul_mem_L0_of_LD_0D (ha : IsPrimitiveAxis F l d a) {x y : A}
    (hx : x ∈ biEigenspace F a l d) (hy : y ∈ biEigenspace F a 0 d) :
    x * y ∈ biEigenspace F a l 0 := by
  rw [ha.biEigenspace_zero_right_eq_inf] at hy; rw [ha.biEigenspace_left_zero_eq_inf]
  exact ⟨ha.left_grading.2.2.2 hx.1 hy.1, ha.right_grading.2.1 hx.2 hy.2⟩
theorem mul_mem_0D_of_LD_L0 (ha : IsPrimitiveAxis F l d a) {x y : A}
    (hx : x ∈ biEigenspace F a l d) (hy : y ∈ biEigenspace F a l 0) :
    x * y ∈ biEigenspace F a 0 d := by
  rw [ha.biEigenspace_left_zero_eq_inf] at hy; rw [ha.biEigenspace_zero_right_eq_inf]
  exact ⟨ha.left_grading.2.1 hx.1 hy.1, ha.right_grading.2.2.2 hx.2 hy.2⟩
theorem mul_mem_pp_of_LD_LD (ha : IsPrimitiveAxis F l d a) {x y : A}
    (hx : x ∈ biEigenspace F a l d) (hy : y ∈ biEigenspace F a l d) : x * y ∈ ppSubspace F a := by
  rw [ha.ppSubspace_eq_inf]; exact ⟨ha.left_grading.2.1 hx.1 hy.1, ha.right_grading.2.1 hx.2 hy.2⟩
end IsPrimitiveAxis
end PrimitiveAxisAPI

/-! ### 6. Miyamoto involutions -/

section Miyamoto
variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

private noncomputable def miyamotoLeftMap {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a) :
    Module.End F A := LinearMap.id - (2 : F) • (compL0 ha + compLD ha)
private noncomputable def miyamotoRightMap {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a) :
    Module.End F A := LinearMap.id - (2 : F) • (comp0D ha + compLD ha)
private noncomputable def miyamotoDiagMap {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a) :
    Module.End F A := LinearMap.id - (2 : F) • (comp0D ha + compL0 ha)

private lemma miyamotoLeftMap_apply {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a) (v : A) :
    miyamotoLeftMap ha v =
      coeff ha v • a + comp00 ha v + comp0D ha v - compL0 ha v - compLD ha v := by
  simp only [miyamotoLeftMap, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply,
    two_smul]; nth_rw 1 [ha.eq_decomp v]; abel
private lemma miyamotoRightMap_apply {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a) (v : A) :
    miyamotoRightMap ha v =
      coeff ha v • a + comp00 ha v - comp0D ha v + compL0 ha v - compLD ha v := by
  simp only [miyamotoRightMap, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply,
    two_smul]; nth_rw 1 [ha.eq_decomp v]; abel
private lemma miyamotoDiagMap_apply {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a) (v : A) :
    miyamotoDiagMap ha v =
      coeff ha v • a + comp00 ha v - comp0D ha v - compL0 ha v + compLD ha v := by
  simp only [miyamotoDiagMap, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply,
    two_smul]; nth_rw 1 [ha.eq_decomp v]; abel

private lemma leftPos_split {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a) (v : A) :
    coeff ha v • a + comp00 ha v + comp0D ha v ∈ leftPosSubspace F a ∧
      compL0 ha v + compLD ha v ∈ leftEigenspace F a l :=
  ⟨Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.mem_sup_left (ha.leftEigenspace_one ▸
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)))
      (Submodule.mem_sup_right (ha.comp00_mem v).1))
      (Submodule.mem_sup_right (ha.comp0D_mem v).1),
    Submodule.add_mem _ (ha.compL0_mem v).1 (ha.compLD_mem v).1⟩

private lemma rightPos_split {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a) (v : A) :
    coeff ha v • a + comp00 ha v + compL0 ha v ∈ rightPosSubspace F a ∧
      comp0D ha v + compLD ha v ∈ rightEigenspace F a d :=
  ⟨Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.mem_sup_left (ha.rightEigenspace_one ▸
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)))
      (Submodule.mem_sup_right (ha.comp00_mem v).2))
      (Submodule.mem_sup_right (ha.compL0_mem v).2),
    Submodule.add_mem _ (ha.comp0D_mem v).2 (ha.compLD_mem v).2⟩

private lemma miyamotoLeftMap_of_mem_pos {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a)
    {v : A} (hv : v ∈ leftPosSubspace F a) : miyamotoLeftMap ha v = v := by
  rcases Submodule.mem_sup.mp hv with ⟨u, hu, w, hw, rfl⟩
  have hsum : compL0 ha (u + w) + compLD ha (u + w) = 0 := by
    rw [compL0_add_compLD_eq ha, map_add, lagrangeProjL_apply_eig hu,
      lagrangeProjL_apply_eig hw]; simp
  simp only [miyamotoLeftMap, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    LinearMap.add_apply, hsum, smul_zero, sub_zero]

private lemma miyamotoLeftMap_of_mem_neg {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a)
    {v : A} (hv : v ∈ leftEigenspace F a l) : miyamotoLeftMap ha v = -v := by
  have hll1 : l * (l - 1) ≠ 0 := mul_ne_zero ha.left_ne_zero (sub_ne_zero.mpr ha.left_ne_one)
  have hsum : compL0 ha v + compLD ha v = v := by
    rw [compL0_add_compLD_eq ha, lagrangeProjL_apply_eig hv, inv_mul_cancel₀ hll1, one_smul]
  simp only [miyamotoLeftMap, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply,
    hsum, two_smul]; abel

private lemma miyamotoRightMap_of_mem_pos {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a)
    {v : A} (hv : v ∈ rightPosSubspace F a) : miyamotoRightMap ha v = v := by
  rcases Submodule.mem_sup.mp hv with ⟨u, hu, w, hw, rfl⟩
  have hR : lagrangeProjL (LinearMap.mulRight F a) d (u + w) = 0 := by
    rw [map_add, lagrangeProjL_apply_eig hu, lagrangeProjL_apply_eig hw]; simp
  simp [miyamotoRightMap, comp0D, compLD, hR]

private lemma miyamotoRightMap_of_mem_neg {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a)
    {v : A} (hv : v ∈ rightEigenspace F a d) : miyamotoRightMap ha v = -v := by
  have hdd1 : d * (d - 1) ≠ 0 := mul_ne_zero ha.right_ne_zero (sub_ne_zero.mpr ha.right_ne_one)
  have hR : lagrangeProjL (LinearMap.mulRight F a) d v = v := by
    rw [lagrangeProjL_apply_eig hv, inv_mul_cancel₀ hdd1, one_smul]
  have hL : lagrangeProj1 (LinearMap.mulLeft F a) l v +
      lagrangeProj0 (LinearMap.mulLeft F a) l v +
      lagrangeProjL (LinearMap.mulLeft F a) l v = v := by
    simpa only [LinearMap.add_apply, one_apply_eq_self] using
      LinearMap.congr_fun
        (lagrangeProj_sum (LinearMap.mulLeft F a) ha.left_ne_zero ha.left_ne_one) v
  have hP1 : lagrangeProj1 (LinearMap.mulLeft F a) l v = 0 := by
    have hm : lagrangeProj1 (LinearMap.mulLeft F a) l v ∈ biEigenspace F a 1 d :=
      ⟨lagrangeProj1_mem ha.left_aeval_axisPoly v,
        map_mem_rightEigenspace_of_commute (commute_aeval ha.commute_mul.symm _) hv⟩
    rw [ha.biEigenspace_one_ne ha.right_ne_one, Submodule.mem_bot] at hm; exact hm
  have hsum : comp0D ha v + compLD ha v = v := by
    simp only [comp0D, compLD, LinearMap.comp_apply, hR]; rw [hP1, zero_add] at hL; exact hL
  simp only [miyamotoRightMap, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply,
    hsum, two_smul]; abel

private lemma miyamotoLeftMap_involutive {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a) :
    Function.Involutive (miyamotoLeftMap ha) := fun v ↦ by
  obtain ⟨hp, hn⟩ := leftPos_split ha v
  have hv : v = (coeff ha v • a + comp00 ha v + comp0D ha v) + (compL0 ha v + compLD ha v) := by
    nth_rw 1 [ha.eq_decomp v]; abel
  nth_rw 1 [hv]
  rw [map_add, miyamotoLeftMap_of_mem_pos ha hp, miyamotoLeftMap_of_mem_neg ha hn,
    map_add, map_neg, miyamotoLeftMap_of_mem_pos ha hp, miyamotoLeftMap_of_mem_neg ha hn,
    neg_neg, ← hv]

private lemma miyamotoRightMap_involutive {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a) :
    Function.Involutive (miyamotoRightMap ha) := fun v ↦ by
  obtain ⟨hp, hn⟩ := rightPos_split ha v
  have hv : v = (coeff ha v • a + comp00 ha v + compL0 ha v) + (comp0D ha v + compLD ha v) := by
    nth_rw 1 [ha.eq_decomp v]; abel
  nth_rw 1 [hv]
  rw [map_add, miyamotoRightMap_of_mem_pos ha hp, miyamotoRightMap_of_mem_neg ha hn,
    map_add, map_neg, miyamotoRightMap_of_mem_pos ha hp, miyamotoRightMap_of_mem_neg ha hn,
    neg_neg, ← hv]

private lemma miyamotoDiagMap_eq_comp {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a) (v : A) :
    miyamotoDiagMap ha v = miyamotoLeftMap ha (miyamotoRightMap ha v) := by
  have hpL : coeff ha v • a + comp00 ha v - comp0D ha v ∈ leftPosSubspace F a :=
    Submodule.sub_mem _ (Submodule.add_mem _
      (Submodule.mem_sup_left (ha.leftEigenspace_one ▸
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)))
      (Submodule.mem_sup_right (ha.comp00_mem v).1))
      (Submodule.mem_sup_right (ha.comp0D_mem v).1)
  have hnL : compL0 ha v - compLD ha v ∈ leftEigenspace F a l :=
    Submodule.sub_mem _ (ha.compL0_mem v).1 (ha.compLD_mem v).1
  have h1 : miyamotoRightMap ha v =
      (coeff ha v • a + comp00 ha v - comp0D ha v) + (compL0 ha v - compLD ha v) := by
    rw [miyamotoRightMap_apply]; abel
  rw [h1, map_add, miyamotoLeftMap_of_mem_pos ha hpL, miyamotoLeftMap_of_mem_neg ha hnL,
    miyamotoDiagMap_apply]; abel

private lemma miyamotoDiagMap_involutive {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a) :
    Function.Involutive (miyamotoDiagMap ha) := fun v ↦ by
  have hcomm : ∀ w, miyamotoLeftMap ha (miyamotoRightMap ha w) =
      miyamotoRightMap ha (miyamotoLeftMap ha w) := fun w ↦ by
    have hL : miyamotoLeftMap ha w =
        (coeff ha w • a + comp00 ha w - compL0 ha w) + (comp0D ha w - compLD ha w) := by
      rw [miyamotoLeftMap_apply]; abel
    have hpR : coeff ha w • a + comp00 ha w - compL0 ha w ∈ rightPosSubspace F a :=
      Submodule.sub_mem _ (Submodule.add_mem _
        (Submodule.mem_sup_left (ha.rightEigenspace_one ▸
          Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)))
        (Submodule.mem_sup_right (ha.comp00_mem w).2))
        (Submodule.mem_sup_right (ha.compL0_mem w).2)
    have hnR : comp0D ha w - compLD ha w ∈ rightEigenspace F a d :=
      Submodule.sub_mem _ (ha.comp0D_mem w).2 (ha.compLD_mem w).2
    rw [← miyamotoDiagMap_eq_comp, miyamotoDiagMap_apply, hL, map_add,
      miyamotoRightMap_of_mem_pos ha hpR, miyamotoRightMap_of_mem_neg ha hnR]; abel
  rw [miyamotoDiagMap_eq_comp, miyamotoDiagMap_eq_comp, hcomm v,
    miyamotoRightMap_involutive ha, miyamotoLeftMap_involutive ha]

/-- The left Miyamoto involution $\tau_{l, a} : A \simeq_F A$, acting as $+1$ on
$A_{++} \oplus A_{0,d}$ and $-1$ on $A_{l,0} \oplus A_{l,d}$. -/
noncomputable def miyamotoLeft {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a) : A ≃ₗ[F] A :=
  LinearEquiv.ofInvolutive (miyamotoLeftMap ha) (miyamotoLeftMap_involutive ha)
/-- The right Miyamoto involution $\tau_{d, a} : A \simeq_F A$, acting as $+1$ on
$A_{++} \oplus A_{l,0}$ and $-1$ on $A_{0,d} \oplus A_{l,d}$. -/
noncomputable def miyamotoRight {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a) : A ≃ₗ[F] A :=
  LinearEquiv.ofInvolutive (miyamotoRightMap ha) (miyamotoRightMap_involutive ha)
/-- The diagonal Miyamoto involution $\tau_{\mathrm{diag}, a} : A \simeq_F A$, acting as $+1$ on
$A_{++} \oplus A_{l,d}$ and $-1$ on $A_{0,d} \oplus A_{l,0}$. -/
noncomputable def miyamotoDiag {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a) : A ≃ₗ[F] A :=
  LinearEquiv.ofInvolutive (miyamotoDiagMap ha) (miyamotoDiagMap_involutive ha)

/-- Predicate stating that `τ : A ≃ₗ[F] A` is one of the three Miyamoto involutions associated
with a primitive axis `a`. -/
def IsMiyamotoInvolution {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a) (τ : A ≃ₗ[F] A) :
    Prop := τ = miyamotoLeft ha ∨ τ = miyamotoRight ha ∨ τ = miyamotoDiag ha
@[simp, grind =] theorem isMiyamotoInvolution_iff {l d : F} {a : A}
    {ha : IsPrimitiveAxis F l d a} {τ : A ≃ₗ[F] A} :
    IsMiyamotoInvolution ha τ ↔
      τ = miyamotoLeft ha ∨ τ = miyamotoRight ha ∨ τ = miyamotoDiag ha := Iff.rfl

omit [IsScalarTower F A A] [SMulCommClass F A A] in
private lemma graded_map_mul {P N : Submodule F A} (hg : IsZ2Grading P N)
    (f : Module.End F A) (hpos : ∀ ⦃x⦄, x ∈ P → f x = x) (hneg : ∀ ⦃x⦄, x ∈ N → f x = -x)
    {uP uN vP vN : A} (huP : uP ∈ P) (huN : uN ∈ N) (hvP : vP ∈ P) (hvN : vN ∈ N) :
    f ((uP + uN) * (vP + vN)) = f (uP + uN) * f (vP + vN) := by
  simp only [add_mul, mul_add, map_add, hpos huP, hneg huN, hpos hvP, hneg hvN,
    hpos (hg.1 huP hvP), hpos (hg.2.1 huN hvN), hneg (hg.2.2.1 huP hvN),
    hneg (hg.2.2.2 huN hvP), neg_mul, mul_neg]; abel

section MiyamotoAPI
variable {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a)

theorem miyamotoLeft_apply (v : A) :
    miyamotoLeft ha v =
      coeff ha v • a + comp00 ha v + comp0D ha v - compL0 ha v - compLD ha v :=
  miyamotoLeftMap_apply ha v
theorem miyamotoLeft_eq_sub (v : A) :
    miyamotoLeft ha v = v - (2 : F) • (compL0 ha v + compLD ha v) := by rfl
theorem miyamotoRight_apply (v : A) :
    miyamotoRight ha v =
      coeff ha v • a + comp00 ha v - comp0D ha v + compL0 ha v - compLD ha v :=
  miyamotoRightMap_apply ha v
theorem miyamotoRight_eq_sub (v : A) :
    miyamotoRight ha v = v - (2 : F) • (comp0D ha v + compLD ha v) := by rfl
theorem miyamotoDiag_apply (v : A) :
    miyamotoDiag ha v =
      coeff ha v • a + comp00 ha v - comp0D ha v - compL0 ha v + compLD ha v :=
  miyamotoDiagMap_apply ha v
theorem miyamotoDiag_eq_comp (v : A) :
    miyamotoDiag ha v = miyamotoLeft ha (miyamotoRight ha v) := miyamotoDiagMap_eq_comp ha v
@[simp, grind =] theorem miyamotoLeft_involutive (v : A) :
    miyamotoLeft ha (miyamotoLeft ha v) = v := miyamotoLeftMap_involutive ha v
@[simp, grind =] theorem miyamotoRight_involutive (v : A) :
    miyamotoRight ha (miyamotoRight ha v) = v := miyamotoRightMap_involutive ha v
@[simp, grind =] theorem miyamotoDiag_involutive (v : A) :
    miyamotoDiag ha (miyamotoDiag ha v) = v := miyamotoDiagMap_involutive ha v
@[simp] theorem miyamotoLeft_symm : (miyamotoLeft ha).symm = miyamotoLeft ha :=
  LinearEquiv.ext fun _ ↦ rfl
@[simp] theorem miyamotoRight_symm : (miyamotoRight ha).symm = miyamotoRight ha :=
  LinearEquiv.ext fun _ ↦ rfl
@[simp] theorem miyamotoDiag_symm : (miyamotoDiag ha).symm = miyamotoDiag ha :=
  LinearEquiv.ext fun _ ↦ rfl
@[simp, grind =] theorem miyamotoLeft_self : miyamotoLeft ha a = a := by
  rw [miyamotoLeft_eq_sub, ha.compL0_self, ha.compLD_self, add_zero, smul_zero, sub_zero]
@[simp, grind =] theorem miyamotoRight_self : miyamotoRight ha a = a := by
  rw [miyamotoRight_eq_sub, ha.comp0D_self, ha.compLD_self, add_zero, smul_zero, sub_zero]
@[simp, grind =] theorem miyamotoDiag_self : miyamotoDiag ha a = a := by
  rw [miyamotoDiag_eq_comp, miyamotoRight_self, miyamotoLeft_self]

/-- `miyamotoLeft ha` is an algebra automorphism. -/
@[simp, grind =] theorem miyamotoLeft_mul (u v : A) :
    miyamotoLeft ha (u * v) = miyamotoLeft ha u * miyamotoLeft ha v := by
  obtain ⟨huP, huN⟩ := leftPos_split ha u; obtain ⟨hvP, hvN⟩ := leftPos_split ha v
  have hu : u = (coeff ha u • a + comp00 ha u + comp0D ha u) + (compL0 ha u + compLD ha u) := by
    nth_rw 1 [ha.eq_decomp u]; abel
  have hv : v = (coeff ha v • a + comp00 ha v + comp0D ha v) + (compL0 ha v + compLD ha v) := by
    nth_rw 1 [ha.eq_decomp v]; abel
  rw [hu, hv]
  exact graded_map_mul ha.left_grading (miyamotoLeftMap ha)
    (fun _ ↦ miyamotoLeftMap_of_mem_pos ha) (fun _ ↦ miyamotoLeftMap_of_mem_neg ha)
    huP huN hvP hvN

/-- `miyamotoRight ha` is an algebra automorphism. -/
@[simp, grind =] theorem miyamotoRight_mul (u v : A) :
    miyamotoRight ha (u * v) = miyamotoRight ha u * miyamotoRight ha v := by
  obtain ⟨huP, huN⟩ := rightPos_split ha u; obtain ⟨hvP, hvN⟩ := rightPos_split ha v
  have hu : u = (coeff ha u • a + comp00 ha u + compL0 ha u) + (comp0D ha u + compLD ha u) := by
    nth_rw 1 [ha.eq_decomp u]; abel
  have hv : v = (coeff ha v • a + comp00 ha v + compL0 ha v) + (comp0D ha v + compLD ha v) := by
    nth_rw 1 [ha.eq_decomp v]; abel
  rw [hu, hv]
  exact graded_map_mul ha.right_grading (miyamotoRightMap ha)
    (fun _ ↦ miyamotoRightMap_of_mem_pos ha) (fun _ ↦ miyamotoRightMap_of_mem_neg ha)
    huP huN hvP hvN

/-- `miyamotoDiag ha` is an algebra automorphism. -/
@[simp, grind =] theorem miyamotoDiag_mul (u v : A) :
    miyamotoDiag ha (u * v) = miyamotoDiag ha u * miyamotoDiag ha v := by
  rw [miyamotoDiag_eq_comp, miyamotoRight_mul, miyamotoLeft_mul, ← miyamotoDiag_eq_comp,
    ← miyamotoDiag_eq_comp]

/-- Any Miyamoto involution associated with `a` is an algebra automorphism. -/
theorem IsMiyamotoInvolution.mul {τ : A ≃ₗ[F] A} (hτ : IsMiyamotoInvolution ha τ) (u v : A) :
    τ (u * v) = τ u * τ v := by
  rcases hτ with rfl | rfl | rfl
  · exact miyamotoLeft_mul ha u v
  · exact miyamotoRight_mul ha u v
  · exact miyamotoDiag_mul ha u v
end MiyamotoAPI
end Miyamoto

/-! ### 7. Equivalence transport, subalgebra restriction, and spanning by primitive axes -/

section TransportAndRestriction
variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

omit [IsScalarTower F A A] in
private lemma map_leftEigenspace_equiv (e : A ≃ₗ[F] A) (hmul : ∀ u v, e (u * v) = e u * e v)
    (a : A) (μ : F) :
    leftEigenspace F (e a) μ = (leftEigenspace F a μ).map (e : A →ₗ[F] A) := by
  ext y; refine ⟨fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩, ?_⟩
  · change e.symm y ∈ leftEigenspace F a μ; rw [mem_leftEigenspace_iff]; apply e.injective
    rw [hmul, e.apply_symm_apply, map_smul, e.apply_symm_apply, (mem_leftEigenspace_iff F).mp hy]
  · rintro ⟨x, hx, rfl⟩; change x ∈ leftEigenspace F a μ at hx
    rw [mem_leftEigenspace_iff] at hx ⊢; change e a * e x = μ • e x; rw [← hmul, hx, map_smul]

omit [SMulCommClass F A A] in
private lemma map_rightEigenspace_equiv (e : A ≃ₗ[F] A) (hmul : ∀ u v, e (u * v) = e u * e v)
    (a : A) (ν : F) :
    rightEigenspace F (e a) ν = (rightEigenspace F a ν).map (e : A →ₗ[F] A) := by
  ext y; refine ⟨fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩, ?_⟩
  · change e.symm y ∈ rightEigenspace F a ν; rw [mem_rightEigenspace_iff]; apply e.injective
    rw [hmul, e.apply_symm_apply, map_smul, e.apply_symm_apply, (mem_rightEigenspace_iff F).mp hy]
  · rintro ⟨x, hx, rfl⟩; change x ∈ rightEigenspace F a ν at hx
    rw [mem_rightEigenspace_iff] at hx ⊢; change e x * e a = ν • e x; rw [← hmul, hx, map_smul]

private lemma map_biEigenspace_equiv (e : A ≃ₗ[F] A) (hmul : ∀ u v, e (u * v) = e u * e v)
    (a : A) (μ ν : F) :
    biEigenspace F (e a) μ ν = (biEigenspace F a μ ν).map (e : A →ₗ[F] A) := by
  rw [biEigenspace, map_leftEigenspace_equiv e hmul, map_rightEigenspace_equiv e hmul,
    ← Submodule.map_inf _ e.injective, ← biEigenspace]

omit [IsScalarTower F A A] [SMulCommClass F A A] in
private lemma isZ2Grading_map_equiv {P N : Submodule F A} (h : IsZ2Grading P N)
    (e : A ≃ₗ[F] A) (hmul : ∀ u v, e (u * v) = e u * e v) :
    IsZ2Grading (P.map (e : A →ₗ[F] A)) (N.map (e : A →ₗ[F] A)) :=
  ⟨by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x * y, h.1 hx hy, hmul x y⟩,
   by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x * y, h.2.1 hx hy, hmul x y⟩,
   by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x * y, h.2.2.1 hx hy, hmul x y⟩,
   by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x * y, h.2.2.2 hx hy, hmul x y⟩⟩

/-- Every $F$-algebra automorphism `e : A ≃ₗ[F] A` preserves two-sided primitive axes of
type `(l, d)`. -/
theorem IsPrimitiveAxis.map_equiv {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a)
    (e : A ≃ₗ[F] A) (hmul : ∀ u v, e (u * v) = e u * e v) :
    IsPrimitiveAxis F l d (e a) := by
  have hL := map_leftEigenspace_equiv e hmul a
  have hR := map_rightEigenspace_equiv e hmul a
  have hne : e a ≠ 0 := fun h0 ↦ ha.ne_zero (e.injective (by rw [h0, map_zero]))
  have hmul_self : e a * e a = e a := by rw [← hmul, ha.mul_self]
  have hLpoly : Polynomial.aeval (LinearMap.mulLeft F (e a)) (axisPoly l) = 0 := by
    rw [aeval_axisPoly_eq_zero_iff_sup_eigenspace_eq_top _ ha.left_ne_zero ha.left_ne_one]
    have htop : leftEigenspace F a 1 ⊔ leftEigenspace F a 0 ⊔ leftEigenspace F a l = ⊤ :=
      (aeval_axisPoly_eq_zero_iff_sup_eigenspace_eq_top _
        ha.left_ne_zero ha.left_ne_one).mp ha.left_aeval_axisPoly
    change leftEigenspace F (e a) 1 ⊔ leftEigenspace F (e a) 0 ⊔ leftEigenspace F (e a) l = ⊤
    rw [hL 1, hL 0, hL l, ← Submodule.map_sup, ← Submodule.map_sup, htop,
      Submodule.map_top, LinearEquiv.range]
  have hRpoly : Polynomial.aeval (LinearMap.mulRight F (e a)) (axisPoly d) = 0 := by
    rw [aeval_axisPoly_eq_zero_iff_sup_eigenspace_eq_top _ ha.right_ne_zero ha.right_ne_one]
    have htop : rightEigenspace F a 1 ⊔ rightEigenspace F a 0 ⊔ rightEigenspace F a d = ⊤ :=
      (aeval_axisPoly_eq_zero_iff_sup_eigenspace_eq_top _
        ha.right_ne_zero ha.right_ne_one).mp ha.right_aeval_axisPoly
    change rightEigenspace F (e a) 1 ⊔ rightEigenspace F (e a) 0 ⊔ rightEigenspace F (e a) d = ⊤
    rw [hR 1, hR 0, hR d, ← Submodule.map_sup, ← Submodule.map_sup, htop,
      Submodule.map_top, LinearEquiv.range]
  have hLpos : leftPosSubspace F (e a) = (leftPosSubspace F a).map (e : A →ₗ[F] A) := by
    rw [leftPosSubspace, hL 1, hL 0, ← Submodule.map_sup, ← leftPosSubspace]
  have hRpos : rightPosSubspace F (e a) = (rightPosSubspace F a).map (e : A →ₗ[F] A) := by
    rw [rightPosSubspace, hR 1, hR 0, ← Submodule.map_sup, ← rightPosSubspace]
  refine ⟨⟨⟨ha.left_ne_zero, ha.left_ne_one, hne, hmul_self, hLpoly, ?_⟩, ?_⟩,
    ⟨⟨ha.right_ne_zero, ha.right_ne_one, hne, hmul_self, hRpoly, ?_⟩, ?_⟩, ?_⟩
  · rw [hLpos, hL l]; exact isZ2Grading_map_equiv ha.left_grading e hmul
  · rw [hL 1, ha.leftEigenspace_one, Submodule.map_span, Set.image_singleton]; rfl
  · rw [hRpos, hR d]; exact isZ2Grading_map_equiv ha.right_grading e hmul
  · rw [hR 1, ha.rightEigenspace_one, Submodule.map_span, Set.image_singleton]; rfl
  · ext y; change e a * (y * e a) = (e a * y) * e a
    rw [← e.apply_symm_apply y, ← hmul, ← hmul, ← hmul, ← hmul, ha.mul_commute]

/-- Every $F$-algebra automorphism `e : A ≃ₗ[F] A` preserves the Jordan type property. -/
theorem IsJordanType.map_equiv {l d : F} {a : A} (hj : IsJordanType F l d a)
    (e : A ≃ₗ[F] A) (hmul : ∀ u v, e (u * v) = e u * e v) : IsJordanType F l d (e a) := by
  rw [isJordanType_iff, map_biEigenspace_equiv e hmul, map_biEigenspace_equiv e hmul,
    hj.1, hj.2, Submodule.map_bot]
  exact ⟨rfl, rfl⟩

/-- `miyamotoLeft ha` maps any primitive axis `b` to a primitive axis of the same type. -/
theorem IsPrimitiveAxis.miyamotoLeft {l d l' d' : F} {a b : A}
    (ha : IsPrimitiveAxis F l d a) (hb : IsPrimitiveAxis F l' d' b) :
    IsPrimitiveAxis F l' d' (arxiv_2111_14164.miyamotoLeft ha b) :=
  hb.map_equiv (arxiv_2111_14164.miyamotoLeft ha) (miyamotoLeft_mul ha)
/-- `miyamotoRight ha` maps any primitive axis `b` to a primitive axis of the same type. -/
theorem IsPrimitiveAxis.miyamotoRight {l d l' d' : F} {a b : A}
    (ha : IsPrimitiveAxis F l d a) (hb : IsPrimitiveAxis F l' d' b) :
    IsPrimitiveAxis F l' d' (arxiv_2111_14164.miyamotoRight ha b) :=
  hb.map_equiv (arxiv_2111_14164.miyamotoRight ha) (miyamotoRight_mul ha)
/-- `miyamotoDiag ha` maps any primitive axis `b` to a primitive axis of the same type. -/
theorem IsPrimitiveAxis.miyamotoDiag {l d l' d' : F} {a b : A}
    (ha : IsPrimitiveAxis F l d a) (hb : IsPrimitiveAxis F l' d' b) :
    IsPrimitiveAxis F l' d' (arxiv_2111_14164.miyamotoDiag ha b) :=
  hb.map_equiv (arxiv_2111_14164.miyamotoDiag ha) (miyamotoDiag_mul ha)
/-- Any Miyamoto involution associated with `a` maps any primitive axis `b` to a primitive
axis of the same type. -/
theorem IsPrimitiveAxis.map_of_isMiyamotoInvolution {l d l' d' : F} {a b : A}
    (ha : IsPrimitiveAxis F l d a) (hb : IsPrimitiveAxis F l' d' b)
    {τ : A ≃ₗ[F] A} (hτ : IsMiyamotoInvolution ha τ) :
    IsPrimitiveAxis F l' d' (τ b) := hb.map_equiv τ hτ.mul
end TransportAndRestriction

/-! #### Restriction to non-unital subalgebras -/

section SubalgebraRestriction
variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A] {B : NonUnitalSubalgebra F A}

omit [IsScalarTower F A A] [SMulCommClass F A A] in
private lemma val_aeval_end {T' : Module.End F B} {T : Module.End F A}
    (hT : ∀ v : B, (T' v : A) = T v.1) (p : Polynomial F) (v : B) :
    (Polynomial.aeval T' p v : A) = Polynomial.aeval T p v.1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c =>
    have hpow : ∀ k : ℕ, ((T' ^ k) v : A) = (T ^ k) v.1 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_apply_eq_comp, hT, ih, pow_succ', mul_apply_eq_comp]
    simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, hpow]

/-- Restriction of a primitive axis `a ∈ B` to any non-unital subalgebra `B` remains a
primitive axis of the same type `(l, d)` inside `B`. -/
theorem IsPrimitiveAxis.restrict {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a)
    (haB : a ∈ B) : IsPrimitiveAxis F l d (⟨a, haB⟩ : B) := by
  let a' : B := ⟨a, haB⟩
  have hLval : ∀ p (v : B),
      (Polynomial.aeval (LinearMap.mulLeft F a') p v : A) =
        Polynomial.aeval (LinearMap.mulLeft F a) p v.1 :=
    val_aeval_end fun _ ↦ rfl
  have hRval : ∀ p (v : B),
      (Polynomial.aeval (LinearMap.mulRight F a') p v : A) =
        Polynomial.aeval (LinearMap.mulRight F a) p v.1 :=
    val_aeval_end fun _ ↦ rfl
  have hLeig : ∀ {μ} {v : B}, v ∈ leftEigenspace F a' μ ↔ v.1 ∈ leftEigenspace F a μ := by
    simp [mem_leftEigenspace_iff, Subtype.ext_iff, a']
  have hReig : ∀ {ν} {v : B}, v ∈ rightEigenspace F a' ν ↔ v.1 ∈ rightEigenspace F a ν := by
    simp [mem_rightEigenspace_iff, Subtype.ext_iff, a']
  have hLpoly : Polynomial.aeval (LinearMap.mulLeft F a') (axisPoly l) = 0 := by
    ext v; rw [LinearMap.zero_apply, ZeroMemClass.coe_zero, hLval, ha.left_aeval_axisPoly]; rfl
  have hRpoly : Polynomial.aeval (LinearMap.mulRight F a') (axisPoly d) = 0 := by
    ext v; rw [LinearMap.zero_apply, ZeroMemClass.coe_zero, hRval, ha.right_aeval_axisPoly]; rfl
  have hLpos : ∀ v : B, v ∈ leftPosSubspace F a' ↔ v.1 ∈ leftPosSubspace F a := fun v ↦ by
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · rcases Submodule.mem_sup.mp hv with ⟨u, hu, w, hw, rfl⟩
      exact Submodule.add_mem _ (Submodule.mem_sup_left (hLeig.mp hu))
        (Submodule.mem_sup_right (hLeig.mp hw))
    · have hL : lagrangeProj1 (LinearMap.mulLeft F a') l v +
          lagrangeProj0 (LinearMap.mulLeft F a') l v +
          lagrangeProjL (LinearMap.mulLeft F a') l v = v := by
        simpa only [LinearMap.add_apply, one_apply_eq_self] using LinearMap.congr_fun
          (lagrangeProj_sum (LinearMap.mulLeft F a') ha.left_ne_zero ha.left_ne_one) v
      have hPL0 : lagrangeProjL (LinearMap.mulLeft F a') l v = 0 := by
        apply Subtype.ext; rw [lagrangeProjL, hLval, ← lagrangeProjL, ZeroMemClass.coe_zero]
        rcases Submodule.mem_sup.mp hv with ⟨u, hu, w, hw, hv'⟩
        rw [← hv', map_add, lagrangeProjL_apply_eig hu, lagrangeProjL_apply_eig hw]; simp
      rw [← hL, hPL0, add_zero]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (lagrangeProj1_mem hLpoly v))
        (Submodule.mem_sup_right (lagrangeProj0_mem hLpoly v))
  have hRpos : ∀ v : B, v ∈ rightPosSubspace F a' ↔ v.1 ∈ rightPosSubspace F a := fun v ↦ by
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · rcases Submodule.mem_sup.mp hv with ⟨u, hu, w, hw, rfl⟩
      exact Submodule.add_mem _ (Submodule.mem_sup_left (hReig.mp hu))
        (Submodule.mem_sup_right (hReig.mp hw))
    · have hR : lagrangeProj1 (LinearMap.mulRight F a') d v +
          lagrangeProj0 (LinearMap.mulRight F a') d v +
          lagrangeProjL (LinearMap.mulRight F a') d v = v := by
        simpa only [LinearMap.add_apply, one_apply_eq_self] using LinearMap.congr_fun
          (lagrangeProj_sum (LinearMap.mulRight F a') ha.right_ne_zero ha.right_ne_one) v
      have hPR0 : lagrangeProjL (LinearMap.mulRight F a') d v = 0 := by
        apply Subtype.ext; rw [lagrangeProjL, hRval, ← lagrangeProjL, ZeroMemClass.coe_zero]
        rcases Submodule.mem_sup.mp hv with ⟨u, hu, w, hw, hv'⟩
        rw [← hv', map_add, lagrangeProjL_apply_eig hu, lagrangeProjL_apply_eig hw]; simp
      rw [← hR, hPR0, add_zero]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (lagrangeProj1_mem hRpoly v))
        (Submodule.mem_sup_right (lagrangeProj0_mem hRpoly v))
  refine ⟨⟨⟨ha.left_ne_zero, ha.left_ne_one, fun h ↦ ha.ne_zero (congrArg Subtype.val h),
      Subtype.ext ha.mul_self, hLpoly,
      ⟨fun x y hx hy ↦ (hLpos _).mpr (ha.left_grading.1 ((hLpos x).mp hx) ((hLpos y).mp hy)),
       fun x y hx hy ↦ (hLpos _).mpr (ha.left_grading.2.1 (hLeig.mp hx) (hLeig.mp hy)),
       fun x y hx hy ↦ hLeig.mpr (ha.left_grading.2.2.1 ((hLpos x).mp hx) (hLeig.mp hy)),
       fun x y hx hy ↦ hLeig.mpr (ha.left_grading.2.2.2 (hLeig.mp hx) ((hLpos y).mp hy))⟩⟩,
      ?_⟩,
    ⟨⟨ha.right_ne_zero, ha.right_ne_one, fun h ↦ ha.ne_zero (congrArg Subtype.val h),
      Subtype.ext ha.mul_self, hRpoly,
      ⟨fun x y hx hy ↦ (hRpos _).mpr (ha.right_grading.1 ((hRpos x).mp hx) ((hRpos y).mp hy)),
       fun x y hx hy ↦ (hRpos _).mpr (ha.right_grading.2.1 (hReig.mp hx) (hReig.mp hy)),
       fun x y hx hy ↦ hReig.mpr (ha.right_grading.2.2.1 ((hRpos x).mp hx) (hReig.mp hy)),
       fun x y hx hy ↦ hReig.mpr (ha.right_grading.2.2.2 (hReig.mp hx) ((hRpos y).mp hy))⟩⟩,
      ?_⟩,
    by ext v; exact ha.mul_commute v.1⟩
  · ext v; rw [hLeig, ha.leftEigenspace_one, Submodule.mem_span_singleton,
      Submodule.mem_span_singleton]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, Subtype.ext hr⟩, fun ⟨r, hr⟩ ↦ ⟨r, congrArg Subtype.val hr⟩⟩
  · ext v; rw [hReig, ha.rightEigenspace_one, Submodule.mem_span_singleton,
      Submodule.mem_span_singleton]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, Subtype.ext hr⟩, fun ⟨r, hr⟩ ↦ ⟨r, congrArg Subtype.val hr⟩⟩

omit [IsScalarTower F A A] in
private lemma val_aeval_mulLeft {a : A} (haB : a ∈ B) (p : Polynomial F) (v : B) :
    (Polynomial.aeval (LinearMap.mulLeft F (⟨a, haB⟩ : B)) p v : A) =
      Polynomial.aeval (LinearMap.mulLeft F a) p v.1 := val_aeval_end (fun _ ↦ rfl) p v
omit [SMulCommClass F A A] in
private lemma val_aeval_mulRight {a : A} (haB : a ∈ B) (p : Polynomial F) (v : B) :
    (Polynomial.aeval (LinearMap.mulRight F (⟨a, haB⟩ : B)) p v : A) =
      Polynomial.aeval (LinearMap.mulRight F a) p v.1 := val_aeval_end (fun _ ↦ rfl) p v

/-- Restriction of `coeff ha` to a subalgebra `B` agrees with `coeff ha`. -/
@[grind =] theorem coeff_restrict {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a)
    (haB : a ∈ B) (v : B) : coeff (ha.restrict haB) v = coeff ha v.1 := by
  have h1 : coeff (ha.restrict haB) v • a = coeff ha v.1 • a := by
    have hcoe := congrArg Subtype.val (coeff_smul_eq_lagrangeProj1 (ha.restrict haB) v)
    rw [SetLike.val_smul, lagrangeProj1, val_aeval_mulLeft haB, ← lagrangeProj1,
      ← coeff_smul_eq_lagrangeProj1 ha v.1] at hcoe
    exact hcoe
  exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h1, sub_self])).resolve_right ha.ne_zero)
/-- Restriction of `comp00 ha` to a subalgebra `B` agrees with `comp00 ha`. -/
@[grind =] theorem coe_comp00_restrict {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a)
    (haB : a ∈ B) (v : B) : (comp00 (ha.restrict haB) v : A) = comp00 ha v.1 := by
  simp only [comp00, LinearMap.comp_apply, lagrangeProj0, val_aeval_mulLeft haB,
    val_aeval_mulRight haB]
/-- Restriction of `compL0 ha` to a subalgebra `B` agrees with `compL0 ha`. -/
@[grind =] theorem coe_compL0_restrict {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a)
    (haB : a ∈ B) (v : B) : (compL0 (ha.restrict haB) v : A) = compL0 ha v.1 := by
  simp only [compL0, LinearMap.comp_apply, lagrangeProjL, lagrangeProj0, val_aeval_mulLeft haB,
    val_aeval_mulRight haB]
/-- Restriction of `comp0D ha` to a subalgebra `B` agrees with `comp0D ha`. -/
@[grind =] theorem coe_comp0D_restrict {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a)
    (haB : a ∈ B) (v : B) : (comp0D (ha.restrict haB) v : A) = comp0D ha v.1 := by
  simp only [comp0D, LinearMap.comp_apply, lagrangeProj0, lagrangeProjL, val_aeval_mulLeft haB,
    val_aeval_mulRight haB]
/-- Restriction of `compLD ha` to a subalgebra `B` agrees with `compLD ha`. -/
@[grind =] theorem coe_compLD_restrict {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a)
    (haB : a ∈ B) (v : B) : (compLD (ha.restrict haB) v : A) = compLD ha v.1 := by
  simp only [compLD, LinearMap.comp_apply, lagrangeProjL, val_aeval_mulLeft haB,
    val_aeval_mulRight haB]
end SubalgebraRestriction

/-! ### 8. Spanning by primitive axes (`[RoSe2, Theorem 3.3]`) -/

section Spanning
variable {F A : Type*} [Field F] [NeZero (2 : F)] [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

/-- If `A` is generated as a non-unital `F`-algebra by a set `S` of two-sided primitive axes
over a field `F` of characteristic $\ne 2$, then `A` is linearly spanned by the set of all
two-sided primitive axes in `A`. -/
theorem span_primitiveAxes_eq_top {S : Set A}
    (hS : ∀ s ∈ S, ∃ l d : F, IsPrimitiveAxis F l d s)
    (hgen : NonUnitalAlgebra.adjoin F S = ⊤) :
    Submodule.span F {x : A | ∃ l d : F, IsPrimitiveAxis F l d x} = ⊤ := by
  let X : Set A := {x : A | ∃ l d : F, IsPrimitiveAxis F l d x}
  let V : Submodule F A := Submodule.span F X
  have h2 : (2 : F) ≠ 0 := NeZero.ne (2 : F)
  have hinv_left : ∀ {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a) {v : A},
      v ∈ V → miyamotoLeft ha v ∈ V := by
    intro l d a ha v hv
    exact Submodule.span_induction (p := fun x _ ↦ miyamotoLeft ha x ∈ V)
      (fun x (hx : ∃ l' d' : F, IsPrimitiveAxis F l' d' x) ↦
        let ⟨l', d', hx'⟩ := hx; Submodule.subset_span ⟨l', d', ha.miyamotoLeft hx'⟩)
      (by rw [map_zero]; exact V.zero_mem)
      (fun _ _ _ _ hu hw ↦ by rw [map_add]; exact V.add_mem hu hw)
      (fun r _ _ hu ↦ by rw [map_smul]; exact V.smul_mem r hu) hv
  have hmul_left : ∀ {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a) {v : A},
      v ∈ V → a * v ∈ V := by
    intro l d a ha v hv
    have hcompL : compL0 ha v + compLD ha v ∈ V := by
      have hsub : v - miyamotoLeft ha v = (2 : F) • (compL0 ha v + compLD ha v) := by
        rw [miyamotoLeft_eq_sub]; abel
      have hmem : (2 : F)⁻¹ • (v - miyamotoLeft ha v) ∈ V :=
        V.smul_mem _ (V.sub_mem hv (hinv_left ha hv))
      rwa [hsub, smul_smul, inv_mul_cancel₀ h2, one_smul] at hmem
    rw [ha.mul_left_eq v, add_assoc, ← smul_add]
    exact V.add_mem (V.smul_mem _ (Submodule.subset_span ⟨l, d, ha⟩)) (V.smul_mem l hcompL)
  have hmul_V : ∀ {u v : A}, u ∈ V → v ∈ V → u * v ∈ V := by
    intro u v hu hv
    exact Submodule.span_induction (p := fun x _ ↦ x * v ∈ V)
      (fun a (ha : ∃ l d : F, IsPrimitiveAxis F l d a) ↦
        let ⟨_, _, ha'⟩ := ha; hmul_left ha' hv)
      (by rw [zero_mul]; exact V.zero_mem)
      (fun _ _ _ _ h1 h2' ↦ by rw [add_mul]; exact V.add_mem h1 h2')
      (fun r _ _ h1 ↦ by rw [smul_mul_assoc]; exact V.smul_mem r h1) hu
  let B : NonUnitalSubalgebra F A := { toSubmodule := V, mul_mem' := fun hx hy ↦ hmul_V hx hy }
  have hle : NonUnitalAlgebra.adjoin F S ≤ B :=
    NonUnitalAlgebra.adjoin_le fun s hs ↦ Submodule.subset_span (hS s hs)
  rw [eq_top_iff]; intro v _
  exact hle (by rw [hgen]; trivial)
end Spanning

end Papers.arxiv_2111_14164
