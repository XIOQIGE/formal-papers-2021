module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Derevianko, Petr Vašík, "Solver-free
   optimal control for Linear Dynamical Switched System by means of Geometric Algebra",
   arXiv:2103.13803, https://arxiv.org/abs/2103.13803. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
public import Papers.arxiv_2103_13803.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# GAC Outer Product, Pseudoscalar Duality, OPNS/IPNS Equivalence, and Point-Pair Splitting

This module formalizes the Geometric Algebra for Conics (GAC, $\mathbb{G}_{5,3}$) multivector
outer product, Section 2 duality (`\eqref{duality}`, lines 280–291), OPNS/IPNS incidence
(line 288), and Remark 1's OPNS line (``, line 373), as well as the Section 3.1
line-pair duality contraction bridge (line 497) and Example 3's CRA point-pair splitting identity
(``, lines 769–771) of Anna Derevianko and Petr Vašík, *"Solver-free optimal
control for Linear Dynamical Switched System by means of Geometric Algebra"*
(`arXiv:2103.13803v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_13803

/-! ## General Multivector Wedge Product (`gacOuter`) -/

/-- The outer (wedge) product on `GAC` ($\mathbb{G}_{5,3}$), transported along
`CliffordAlgebra.equivExterior gacQuadraticForm : GAC ≃ₗ[ℝ] ExteriorAlgebra ℝ ConicSpace`. -/
def gacOuter (a b : GAC) : GAC :=
  (CliffordAlgebra.equivExterior gacQuadraticForm).symm
    (CliffordAlgebra.equivExterior gacQuadraticForm a *
      CliffordAlgebra.equivExterior gacQuadraticForm b)

theorem gacOuter_def (a b : GAC) :
    gacOuter a b =
      (CliffordAlgebra.equivExterior gacQuadraticForm).symm
        (CliffordAlgebra.equivExterior gacQuadraticForm a *
          CliffordAlgebra.equivExterior gacQuadraticForm b) := by rfl

private theorem equivExterior_one :
    CliffordAlgebra.equivExterior gacQuadraticForm (1 : GAC) = 1 := by
  simp [CliffordAlgebra.equivExterior]

private theorem equivExterior_ιGAC (u : ConicSpace) :
    CliffordAlgebra.equivExterior gacQuadraticForm (ιGAC u) = ExteriorAlgebra.ι ℝ u := by
  simp [CliffordAlgebra.equivExterior]

theorem gacOuter_assoc (a b c : GAC) : gacOuter (gacOuter a b) c = gacOuter a (gacOuter b c) := by
  simp only [gacOuter_def, LinearEquiv.apply_symm_apply, mul_assoc]
@[simp] theorem gacOuter_one_left (a : GAC) : gacOuter 1 a = a := by
  simp only [gacOuter_def, equivExterior_one, one_mul, LinearEquiv.symm_apply_apply]
@[simp] theorem gacOuter_one_right (a : GAC) : gacOuter a 1 = a := by
  simp only [gacOuter_def, equivExterior_one, mul_one, LinearEquiv.symm_apply_apply]
@[simp] theorem gacOuter_zero_left (a : GAC) : gacOuter 0 a = 0 := by simp [gacOuter_def]
@[simp] theorem gacOuter_zero_right (a : GAC) : gacOuter a 0 = 0 := by simp [gacOuter_def]
theorem gacOuter_add_left (a b c : GAC) : gacOuter (a + b) c = gacOuter a c + gacOuter b c := by
  simp only [gacOuter_def, map_add, add_mul]
theorem gacOuter_add_right (a b c : GAC) : gacOuter a (b + c) = gacOuter a b + gacOuter a c := by
  simp only [gacOuter_def, map_add, mul_add]
theorem gacOuter_neg_left (a b : GAC) : gacOuter (-a) b = -gacOuter a b := by simp [gacOuter_def]
theorem gacOuter_neg_right (a b : GAC) : gacOuter a (-b) = -gacOuter a b := by
  simp only [gacOuter_def, map_neg, mul_neg]
theorem gacOuter_sub_left (a b c : GAC) : gacOuter (a - b) c = gacOuter a c - gacOuter b c := by
  simp only [gacOuter_def, map_sub, sub_mul]
theorem gacOuter_sub_right (a b c : GAC) : gacOuter a (b - c) = gacOuter a b - gacOuter a c := by
  simp only [gacOuter_def, map_sub, mul_sub]
theorem gacOuter_smul_left (r : ℝ) (a b : GAC) : gacOuter (r • a) b = r • gacOuter a b := by
  simp only [gacOuter_def, map_smul, smul_mul_assoc]
theorem gacOuter_smul_right (r : ℝ) (a b : GAC) : gacOuter a (r • b) = r • gacOuter a b := by
  simp only [gacOuter_def, map_smul, mul_smul_comm]
theorem gacOuter_algebraMap_left (r : ℝ) (a : GAC) : gacOuter (algebraMap ℝ GAC r) a = r • a := by
  rw [Algebra.algebraMap_eq_smul_one, gacOuter_smul_left, gacOuter_one_left]
theorem gacOuter_algebraMap_right (r : ℝ) (a : GAC) :
    gacOuter a (algebraMap ℝ GAC r) = r • a := by
  rw [Algebra.algebraMap_eq_smul_one, gacOuter_smul_right, gacOuter_one_right]

theorem gacOuter_mem_evenOdd {i j : ZMod 2} {a b : GAC}
    (ha : a ∈ CliffordAlgebra.evenOdd gacQuadraticForm i)
    (hb : b ∈ CliffordAlgebra.evenOdd gacQuadraticForm j) :
    gacOuter a b ∈ CliffordAlgebra.evenOdd gacQuadraticForm (i + j) := by
  rw [gacOuter_def, ← CliffordAlgebra.equivExterior_mem_evenOdd_iff gacQuadraticForm,
    LinearEquiv.apply_symm_apply]
  exact CliffordAlgebra.evenOdd_mul_le _ i j <| Submodule.mul_mem_mul
    ((CliffordAlgebra.equivExterior_mem_evenOdd_iff gacQuadraticForm).mpr ha)
    ((CliffordAlgebra.equivExterior_mem_evenOdd_iff gacQuadraticForm).mpr hb)

/-- Fundamental Clifford anticommutator relation in `GAC`:
$\iota(u)\iota(v) + \iota(v)\iota(u) = 2(u \cdot v) \cdot 1$. -/
theorem ιGAC_mul_ιGAC_add_swap (u v : ConicSpace) :
    ιGAC u * ιGAC v + ιGAC v * ιGAC u = algebraMap ℝ GAC (2 * gacInner u v) := by
  rw [CliffordAlgebra.ι_mul_ι_add_swap, gacQuadraticForm_polar]

private theorem ιGAC_mul_ιGAC_eq_swap (u v : ConicSpace) :
    ιGAC u * ιGAC v = algebraMap ℝ GAC (2 * gacInner u v) - ιGAC v * ιGAC u :=
  eq_sub_of_add_eq (ιGAC_mul_ιGAC_add_swap u v)

private theorem exterior_ι_mul_ι_add_swap (u v : ConicSpace) :
    ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v +
      ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ u = 0 := by
  rw [CliffordAlgebra.ι_mul_ι_add_swap]; simp [QuadraticMap.polar]

private theorem associated_neg_gacQuadraticForm_apply (u v : ConicSpace) :
    QuadraticMap.associated (-gacQuadraticForm) u v = -gacInner u v := by
  simp only [QuadraticMap.associated_apply, neg_apply, gacQuadraticForm_apply,
    gacInner_add_left, gacInner_add_right, gacInner_comm v u]
  rw [invOf_smul_eq_iff, two_smul]; ring

private theorem half_two_smul {M : Type*} [AddCommGroup M] [Module ℝ M] (x : M) :
    (1 / 2 : ℝ) • ((2 : ℝ) • x) = x := by rw [smul_smul]; norm_num

/-- For two 1-vectors $u, v \in \mathbb{R}^{5,3}$, their GAC wedge product equals
$\frac{1}{2}(\iota(u)\iota(v) - \iota(v)\iota(u))$. -/
theorem gacOuter_ιGAC_ιGAC (u v : ConicSpace) :
    gacOuter (ιGAC u) (ιGAC v) = (1 / 2 : ℝ) • (ιGAC u * ιGAC v - ιGAC v * ιGAC u) := by
  apply (CliffordAlgebra.equivExterior gacQuadraticForm).injective
  rw [gacOuter_def, LinearEquiv.apply_symm_apply, map_smul, map_sub,
    CliffordAlgebra.equivExterior_ι_mul, CliffordAlgebra.equivExterior_ι_mul,
    equivExterior_ιGAC, equivExterior_ιGAC, CliffordAlgebra.contractLeft_ι,
    CliffordAlgebra.contractLeft_ι, associated_neg_gacQuadraticForm_apply,
    associated_neg_gacQuadraticForm_apply, gacInner_comm v u,
    eq_neg_of_add_eq_zero_right (exterior_ι_mul_ι_add_swap u v),
    show ∀ x y : ExteriorAlgebra ℝ ConicSpace, x - y - (-x - y) = (2 : ℝ) • x from
      fun x y => by rw [two_smul]; abel, half_two_smul]

@[simp] theorem gacOuter_ιGAC_self (u : ConicSpace) : gacOuter (ιGAC u) (ιGAC u) = 0 := by
  rw [gacOuter_ιGAC_ιGAC, sub_self, smul_zero]

theorem gacOuter_ιGAC_swap (u v : ConicSpace) :
    gacOuter (ιGAC u) (ιGAC v) = -gacOuter (ιGAC v) (ιGAC u) := by
  rw [gacOuter_ιGAC_ιGAC, gacOuter_ιGAC_ιGAC, ← smul_neg, neg_sub]

private theorem gacOuter_ιGAC_eq_mul_sub (u v : ConicSpace) :
    gacOuter (ιGAC u) (ιGAC v) = ιGAC u * ιGAC v - algebraMap ℝ GAC (gacInner u v) := by
  rw [gacOuter_ιGAC_ιGAC, ιGAC_mul_ιGAC_eq_swap v u, gacInner_comm v u,
    Algebra.algebraMap_eq_smul_one]
  have h2 : (2 : ℝ) • (ιGAC u * ιGAC v - gacInner u v • (1 : GAC)) =
      ιGAC u * ιGAC v - ((2 * gacInner u v) • (1 : GAC) - ιGAC u * ιGAC v) := by
    rw [smul_sub, two_smul, smul_smul]; abel
  rw [← h2, half_two_smul, ← Algebra.algebraMap_eq_smul_one]

private theorem contractRight_eq_neg_contractLeft_of_mem_even (d : Module.Dual ℝ ConicSpace)
    {y : ExteriorAlgebra ℝ ConicSpace}
    (hy : y ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ ConicSpace) 0) :
    CliffordAlgebra.contractRight y d = -CliffordAlgebra.contractLeft d y := by
  refine CliffordAlgebra.even_induction (Q := (0 : QuadraticForm ℝ ConicSpace))
    (motive := fun y _ => CliffordAlgebra.contractRight y d = -CliffordAlgebra.contractLeft d y)
    (fun r => by
      simp [CliffordAlgebra.contractRight_algebraMap, CliffordAlgebra.contractLeft_algebraMap])
    (fun x z _ _ ihx ihz => by simp [map_add, ihx, ihz, add_comm]) ?_ y hy
  intro m₁ m₂ x hx ih
  have hmem1 := (show (1 + 0 : ZMod 2) = 1 from rfl) ▸
    CliffordAlgebra.evenOdd_mul_le (0 : QuadraticForm ℝ ConicSpace) 1 0
      (Submodule.mul_mem_mul (CliffordAlgebra.ι_mem_evenOdd_one _ m₂) hx)
  rw [mul_assoc, CliffordAlgebra.contractRight_ι_mul, CliffordAlgebra.contractRight_ι_mul, ih,
    CliffordAlgebra.involute_eq_of_mem_even hx, CliffordAlgebra.involute_eq_of_mem_odd hmem1,
    CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι_mul]
  simp only [mul_add, mul_sub, mul_neg, Algebra.mul_smul_comm, smul_neg]; abel

private theorem contractRight_eq_contractLeft_of_mem_odd (d : Module.Dual ℝ ConicSpace)
    {y : ExteriorAlgebra ℝ ConicSpace}
    (hy : y ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ ConicSpace) 1) :
    CliffordAlgebra.contractRight y d = CliffordAlgebra.contractLeft d y := by
  refine CliffordAlgebra.odd_induction (Q := (0 : QuadraticForm ℝ ConicSpace))
    (P := fun y _ => CliffordAlgebra.contractRight y d = CliffordAlgebra.contractLeft d y)
    (fun v => by simp [CliffordAlgebra.contractRight_ι, CliffordAlgebra.contractLeft_ι])
    (fun x z _ _ ihx ihz => by simp [map_add, ihx, ihz]) ?_ y hy
  intro m₁ m₂ x hx ih
  have hmem0 := (show (1 + 1 : ZMod 2) = 0 from rfl) ▸
    CliffordAlgebra.evenOdd_mul_le (0 : QuadraticForm ℝ ConicSpace) 1 1
      (Submodule.mul_mem_mul (CliffordAlgebra.ι_mem_evenOdd_one _ m₂) hx)
  rw [mul_assoc, CliffordAlgebra.contractRight_ι_mul, CliffordAlgebra.contractRight_ι_mul, ih,
    CliffordAlgebra.involute_eq_of_mem_odd hx, CliffordAlgebra.involute_eq_of_mem_even hmem0,
    CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι_mul]
  simp only [mul_add, mul_sub, mul_neg, Algebra.mul_smul_comm, smul_neg]; abel

/-- **Even-grade wedge formula**: for any even multivector
$X \in \mathrm{Cl}_0(\mathbb{R}^{5,3})$ and 1-vector $w \in \mathbb{R}^{5,3}$,
$X \wedge \iota(w) = \frac{1}{2}(X \iota(w) + \iota(w) X)$. -/
theorem gacOuter_even_ιGAC {X : GAC}
    (hX : X ∈ CliffordAlgebra.evenOdd gacQuadraticForm 0) (w : ConicSpace) :
    gacOuter X (ιGAC w) = (1 / 2 : ℝ) • (X * ιGAC w + ιGAC w * X) := by
  apply (CliffordAlgebra.equivExterior gacQuadraticForm).injective
  set y := CliffordAlgebra.equivExterior gacQuadraticForm X
  have hy := (CliffordAlgebra.equivExterior_mem_evenOdd_iff gacQuadraticForm).mpr hX
  rw [gacOuter_def, LinearEquiv.apply_symm_apply, map_smul, map_add,
    CliffordAlgebra.equivExterior_mul_ι, CliffordAlgebra.equivExterior_ι_mul, equivExterior_ιGAC,
    ExteriorAlgebra.ι_mul_eq_involute_mul, CliffordAlgebra.involute_eq_of_mem_even hy,
    contractRight_eq_neg_contractLeft_of_mem_even _ hy,
    show ∀ a b : ExteriorAlgebra ℝ ConicSpace, a - -b + (a - b) = (2 : ℝ) • a from
      fun a b => by rw [two_smul]; abel, half_two_smul]

theorem gacOuter_ιGAC_even {X : GAC}
    (hX : X ∈ CliffordAlgebra.evenOdd gacQuadraticForm 0) (w : ConicSpace) :
    gacOuter (ιGAC w) X = gacOuter X (ιGAC w) := by
  apply (CliffordAlgebra.equivExterior gacQuadraticForm).injective
  rw [gacOuter_def, gacOuter_def, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    equivExterior_ιGAC, ExteriorAlgebra.ι_mul_eq_involute_mul,
    CliffordAlgebra.involute_eq_of_mem_even
      ((CliffordAlgebra.equivExterior_mem_evenOdd_iff gacQuadraticForm).mpr hX)]

/-- **Odd-grade wedge formula**: for any odd multivector
$Y \in \mathrm{Cl}_1(\mathbb{R}^{5,3})$ and 1-vector $w \in \mathbb{R}^{5,3}$,
$\iota(w) \wedge Y = \frac{1}{2}(\iota(w) Y - Y \iota(w))$. -/
theorem gacOuter_ιGAC_odd {Y : GAC}
    (hY : Y ∈ CliffordAlgebra.evenOdd gacQuadraticForm 1) (w : ConicSpace) :
    gacOuter (ιGAC w) Y = (1 / 2 : ℝ) • (ιGAC w * Y - Y * ιGAC w) := by
  apply (CliffordAlgebra.equivExterior gacQuadraticForm).injective
  set y := CliffordAlgebra.equivExterior gacQuadraticForm Y
  have hy := (CliffordAlgebra.equivExterior_mem_evenOdd_iff gacQuadraticForm).mpr hY
  have hanti : y * ExteriorAlgebra.ι ℝ w = -(ExteriorAlgebra.ι ℝ w * y) := by
    rw [ExteriorAlgebra.ι_mul_eq_involute_mul, CliffordAlgebra.involute_eq_of_mem_odd hy,
      neg_mul, neg_neg]
  rw [gacOuter_def, LinearEquiv.apply_symm_apply, map_smul, map_sub,
    CliffordAlgebra.equivExterior_ι_mul, CliffordAlgebra.equivExterior_mul_ι, equivExterior_ιGAC,
    hanti, contractRight_eq_contractLeft_of_mem_odd _ hy,
    show ∀ a b : ExteriorAlgebra ℝ ConicSpace, a - b - (-a - b) = (2 : ℝ) • a from
      fun a b => by rw [two_smul]; abel, half_two_smul]

/-! ## Pseudoscalar $I$, Duality `\eqref{duality}`, and OPNS/IPNS Incidence -/

/-- The GAC pseudoscalar $I = e_{12345678}$, written as the product of the four mutually
orthogonal 2-plane blades:
$e_1 e_2 (\bar{n}_+ \wedge n_+)(\bar{n}_- \wedge n_-)(\bar{n}_\times \wedge n_\times)$. -/
def gacPseudoscalar : GAC :=
  ιGAC e1 * ιGAC e2 *
    gacOuter (ιGAC nBarPlus) (ιGAC nPlus) *
    gacOuter (ιGAC nBarMinus) (ιGAC nMinus) *
    gacOuter (ιGAC nBarCross) (ιGAC nCross)

theorem gacPseudoscalar_def :
    gacPseudoscalar =
      ιGAC e1 * ιGAC e2 *
        gacOuter (ιGAC nBarPlus) (ιGAC nPlus) *
        gacOuter (ιGAC nBarMinus) (ιGAC nMinus) *
        gacOuter (ιGAC nBarCross) (ιGAC nCross) := by rfl

private theorem ιGAC_sq_zero {u : ConicSpace} (hu : gacInner u u = 0) : ιGAC u * ιGAC u = 0 := by
  rw [CliffordAlgebra.ι_sq_scalar, gacQuadraticForm_apply, hu, map_zero]

private theorem ιGAC_swap_neg_two {u v : ConicSpace} (huv : gacInner u v = -1) :
    ιGAC v * ιGAC u = -2 - ιGAC u * ιGAC v := by
  rw [ιGAC_mul_ιGAC_eq_swap v u, gacInner_comm v u, huv,
    show (2 : ℝ) * (-1) = -((2 : ℕ) : ℝ) by norm_num, map_neg, map_natCast, Nat.cast_ofNat]

private theorem wittBivector_eq (u v : ConicSpace) (huv : gacInner u v = -1) :
    gacOuter (ιGAC u) (ιGAC v) = ιGAC u * ιGAC v + 1 := by
  rw [gacOuter_ιGAC_eq_mul_sub, huv, map_neg, map_one, sub_neg_eq_add]

private theorem wittBivector_mem_even (u v : ConicSpace) :
    gacOuter (ιGAC u) (ιGAC v) ∈ CliffordAlgebra.evenOdd gacQuadraticForm 0 :=
  (show (1 + 1 : ZMod 2) = 0 from rfl) ▸
    gacOuter_mem_evenOdd (CliffordAlgebra.ι_mem_evenOdd_one _ u)
      (CliffordAlgebra.ι_mem_evenOdd_one _ v)

private theorem wittBivector_sq (u v : ConicSpace)
    (hu : gacInner u u = 0) (hv : gacInner v v = 0) (huv : gacInner u v = -1) :
    gacOuter (ιGAC u) (ιGAC v) * gacOuter (ιGAC u) (ιGAC v) = 1 := by
  rw [wittBivector_eq u v huv]
  calc (ιGAC u * ιGAC v + 1) * (ιGAC u * ιGAC v + 1)
      = ιGAC u * (ιGAC v * ιGAC u) * ιGAC v + 2 * (ιGAC u * ιGAC v) + 1 := by noncomm_ring
    _ = -((ιGAC u * ιGAC u) * (ιGAC v * ιGAC v)) + 1 := by
          rw [ιGAC_swap_neg_two huv]; noncomm_ring
    _ = 1 := by rw [ιGAC_sq_zero hu, ιGAC_sq_zero hv, zero_mul, neg_zero, zero_add]

private theorem reverse_wittBivector (u v : ConicSpace) (huv : gacInner u v = -1) :
    CliffordAlgebra.reverse (gacOuter (ιGAC u) (ιGAC v)) = -gacOuter (ιGAC u) (ιGAC v) := by
  rw [wittBivector_eq u v huv, map_add, CliffordAlgebra.reverse.map_mul,
    CliffordAlgebra.reverse_ι, CliffordAlgebra.reverse_ι, CliffordAlgebra.reverse.map_one,
    ιGAC_swap_neg_two huv, ← one_add_one_eq_two]
  abel

private theorem wittBivector_mul_ι_left (u v : ConicSpace)
    (hu : gacInner u u = 0) (huv : gacInner u v = -1) :
    gacOuter (ιGAC u) (ιGAC v) * ιGAC u = -(ιGAC u * gacOuter (ιGAC u) (ιGAC v)) := by
  rw [wittBivector_eq u v huv, add_mul, mul_assoc, ιGAC_swap_neg_two huv, mul_add, ← mul_assoc,
    ιGAC_sq_zero hu, zero_mul, zero_add, mul_one, mul_sub, ← mul_assoc (ιGAC u) (ιGAC u),
    ιGAC_sq_zero hu, zero_mul, sub_zero]
  noncomm_ring

private theorem wittBivector_mul_ι_right (u v : ConicSpace)
    (hv : gacInner v v = 0) (huv : gacInner u v = -1) :
    gacOuter (ιGAC u) (ιGAC v) * ιGAC v = -(ιGAC v * gacOuter (ιGAC u) (ιGAC v)) := by
  rw [gacOuter_ιGAC_swap, neg_mul, wittBivector_mul_ι_left v u hv (by rw [gacInner_comm, huv]),
    mul_neg, neg_neg]

private theorem ιGAC_anticomm {u w : ConicSpace} (h : gacInner u w = 0) :
    ιGAC u * ιGAC w = -(ιGAC w * ιGAC u) := by
  rw [ιGAC_mul_ιGAC_eq_swap u w, h]; simp

private theorem wittBivector_commute_ι (u v w : ConicSpace) (huv : gacInner u v = -1)
    (huw : gacInner u w = 0 := by rw [gacInner_def]; simp)
    (hvw : gacInner v w = 0 := by rw [gacInner_def]; simp) :
    Commute (gacOuter (ιGAC u) (ιGAC v)) (ιGAC w) := by
  rw [Commute, SemiconjBy, wittBivector_eq u v huv, add_mul, mul_add, one_mul, mul_one,
    mul_assoc, ιGAC_anticomm hvw, mul_neg, ← mul_assoc, ιGAC_anticomm huw, neg_mul, neg_neg,
    mul_assoc]

private theorem e12_commute_ι (w : ConicSpace)
    (h1w : gacInner e1 w = 0 := by rw [gacInner_def]; simp)
    (h2w : gacInner e2 w = 0 := by rw [gacInner_def]; simp) :
    Commute (ιGAC e1 * ιGAC e2) (ιGAC w) := by
  rw [Commute, SemiconjBy, mul_assoc, ιGAC_anticomm h2w, mul_neg, ← mul_assoc,
    ιGAC_anticomm h1w, neg_mul, neg_neg, mul_assoc]

private theorem commute_of_commute_ι {A : GAC} {u v : ConicSpace}
    (hu : Commute A (ιGAC u)) (hv : Commute A (ιGAC v)) (huv : gacInner u v = -1) :
    Commute A (gacOuter (ιGAC u) (ιGAC v)) := by
  rw [wittBivector_eq u v huv]; exact (hu.mul_right hv).add_right (Commute.one_right A)

private theorem e1_mul_e1 : ιGAC e1 * ιGAC e1 = 1 := by
  rw [CliffordAlgebra.ι_sq_scalar, gacQuadraticForm_apply, gacInner_e1_e1, map_one]
private theorem e2_mul_e2 : ιGAC e2 * ιGAC e2 = 1 := by
  rw [CliffordAlgebra.ι_sq_scalar, gacQuadraticForm_apply, gacInner_e2_e2, map_one]
private theorem e2_mul_e1 : ιGAC e2 * ιGAC e1 = -(ιGAC e1 * ιGAC e2) :=
  ιGAC_anticomm (by rw [gacInner_comm, gacInner_e1_e2])
private theorem e12_sq : (ιGAC e1 * ιGAC e2) * (ιGAC e1 * ιGAC e2) = -1 := by
  rw [mul_assoc, ← mul_assoc (ιGAC e2), e2_mul_e1, neg_mul, mul_neg, ← mul_assoc,
    ← mul_assoc (ιGAC e1), e1_mul_e1, one_mul, e2_mul_e2]

private theorem comm_Bp {w : ConicSpace}
    (h1 : gacInner nBarPlus w = 0 := by rw [gacInner_def]; simp)
    (h2 : gacInner nPlus w = 0 := by rw [gacInner_def]; simp) :
    Commute (gacOuter (ιGAC nBarPlus) (ιGAC nPlus)) (ιGAC w) :=
  wittBivector_commute_ι _ _ _ gacInner_nBarPlus_nPlus h1 h2
private theorem comm_Bm {w : ConicSpace}
    (h1 : gacInner nBarMinus w = 0 := by rw [gacInner_def]; simp)
    (h2 : gacInner nMinus w = 0 := by rw [gacInner_def]; simp) :
    Commute (gacOuter (ιGAC nBarMinus) (ιGAC nMinus)) (ιGAC w) :=
  wittBivector_commute_ι _ _ _ gacInner_nBarMinus_nMinus h1 h2
private theorem comm_Bx {w : ConicSpace}
    (h1 : gacInner nBarCross w = 0 := by rw [gacInner_def]; simp)
    (h2 : gacInner nCross w = 0 := by rw [gacInner_def]; simp) :
    Commute (gacOuter (ιGAC nBarCross) (ιGAC nCross)) (ιGAC w) :=
  wittBivector_commute_ι _ _ _ gacInner_nBarCross_nCross h1 h2

private theorem gacPseudoscalar_blocks_comm :
    let Be : GAC := ιGAC e1 * ιGAC e2
    let Bp : GAC := gacOuter (ιGAC nBarPlus) (ιGAC nPlus)
    let Bm : GAC := gacOuter (ιGAC nBarMinus) (ιGAC nMinus)
    let Bx : GAC := gacOuter (ιGAC nBarCross) (ιGAC nCross)
    Commute Be Bp ∧ Commute Be Bm ∧ Commute Be Bx ∧
      Commute Bp Bm ∧ Commute Bp Bx ∧ Commute Bm Bx :=
  ⟨commute_of_commute_ι (e12_commute_ι _) (e12_commute_ι _) gacInner_nBarPlus_nPlus,
   commute_of_commute_ι (e12_commute_ι _) (e12_commute_ι _) gacInner_nBarMinus_nMinus,
   commute_of_commute_ι (e12_commute_ι _) (e12_commute_ι _) gacInner_nBarCross_nCross,
   commute_of_commute_ι comm_Bp comm_Bp gacInner_nBarMinus_nMinus,
   commute_of_commute_ι comm_Bp comm_Bp gacInner_nBarCross_nCross,
   commute_of_commute_ι comm_Bm comm_Bm gacInner_nBarCross_nCross⟩

theorem gacPseudoscalar_mem_even :
    gacPseudoscalar ∈ CliffordAlgebra.evenOdd gacQuadraticForm 0 := by
  have mul0 : ∀ {a b : GAC}, a ∈ CliffordAlgebra.evenOdd gacQuadraticForm 0 →
      b ∈ CliffordAlgebra.evenOdd gacQuadraticForm 0 →
      a * b ∈ CliffordAlgebra.evenOdd gacQuadraticForm 0 := fun ha hb => by
    simpa using CliffordAlgebra.evenOdd_mul_le _ 0 0 (Submodule.mul_mem_mul ha hb)
  rw [gacPseudoscalar_def]
  exact mul0 (mul0 (mul0 (CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero _ e1 e2)
    (wittBivector_mem_even _ _)) (wittBivector_mem_even _ _)) (wittBivector_mem_even _ _)

theorem gacPseudoscalar_sq : gacPseudoscalar * gacPseudoscalar = -1 := by
  obtain ⟨hBeBp, hBeBm, hBeBx, hBpBm, hBpBx, hBmBx⟩ := gacPseudoscalar_blocks_comm
  change (_ * _ * _ * _) * (_ * _ * _ * _) = -1
  rw [(hBeBx.mul_left hBpBx |>.mul_left hBmBx).symm.mul_mul_mul_comm,
    (hBeBm.mul_left hBpBm).symm.mul_mul_mul_comm, hBeBp.symm.mul_mul_mul_comm, e12_sq,
    wittBivector_sq _ _ gacInner_nBarPlus_self gacInner_nPlus_self gacInner_nBarPlus_nPlus,
    wittBivector_sq _ _ gacInner_nBarMinus_self gacInner_nMinus_self gacInner_nBarMinus_nMinus,
    wittBivector_sq _ _ gacInner_nBarCross_self gacInner_nCross_self gacInner_nBarCross_nCross,
    mul_one, mul_one, mul_one]

theorem reverse_gacPseudoscalar : CliffordAlgebra.reverse gacPseudoscalar = gacPseudoscalar := by
  obtain ⟨hBeBp, hBeBm, hBeBx, hBpBm, hBpBx, hBmBx⟩ := gacPseudoscalar_blocks_comm
  have hrBe : CliffordAlgebra.reverse (ιGAC e1 * ιGAC e2) = -(ιGAC e1 * ιGAC e2) := by
    simp [CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι, e2_mul_e1]
  rw [gacPseudoscalar_def, CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse.map_mul,
    CliffordAlgebra.reverse.map_mul, reverse_wittBivector _ _ gacInner_nBarCross_nCross,
    reverse_wittBivector _ _ gacInner_nBarMinus_nMinus,
    reverse_wittBivector _ _ gacInner_nBarPlus_nPlus, hrBe]
  simp only [neg_mul, mul_neg, neg_neg]
  rw [hBeBp.symm.eq, (hBeBm.mul_left hBpBm).symm.eq,
    (hBeBx.mul_left hBpBx |>.mul_left hBmBx).symm.eq]

private theorem mul_anticomm_left {A B x : GAC}
    (hA : A * x = -(x * A)) (hB : Commute B x) : (A * B) * x = -(x * (A * B)) := by
  rw [mul_assoc, hB.eq, ← mul_assoc, hA, neg_mul, mul_assoc]

private theorem mul_anticomm_right {A B x : GAC}
    (hA : Commute A x) (hB : B * x = -(x * B)) : (A * B) * x = -(x * (A * B)) := by
  rw [mul_assoc, hB, mul_neg, ← mul_assoc, hA.eq, mul_assoc]

/-- The pseudoscalar $I \in \mathbb{G}_{5,3}$ anticommutes with every 1-vector $v \in
\mathbb{R}^{5,3}$ (because $\dim \mathbb{R}^{5,3} = 8$ is even). -/
theorem gacPseudoscalar_mul_ιGAC (v : ConicSpace) :
    gacPseudoscalar * ιGAC v = -(ιGAC v * gacPseudoscalar) := by
  have ha1 : (ιGAC e1 * ιGAC e2) * ιGAC e1 = -(ιGAC e1 * (ιGAC e1 * ιGAC e2)) := by
    rw [mul_assoc, e2_mul_e1, mul_neg, ← mul_assoc]
  have ha2 : (ιGAC e1 * ιGAC e2) * ιGAC e2 = -(ιGAC e2 * (ιGAC e1 * ιGAC e2)) := by
    rw [mul_assoc, e2_mul_e2, mul_one,
      show ιGAC e1 * ιGAC e2 = -(ιGAC e2 * ιGAC e1) from neg_eq_iff_eq_neg.mp e2_mul_e1.symm,
      mul_neg, ← mul_assoc, e2_mul_e2, one_mul, neg_neg]
  have hbp : gacPseudoscalar * ιGAC nBarPlus = -(ιGAC nBarPlus * gacPseudoscalar) :=
    mul_anticomm_left (mul_anticomm_left (mul_anticomm_right (e12_commute_ι _)
      (wittBivector_mul_ι_left _ _ gacInner_nBarPlus_self gacInner_nBarPlus_nPlus))
      comm_Bm) comm_Bx
  have hbm : gacPseudoscalar * ιGAC nBarMinus = -(ιGAC nBarMinus * gacPseudoscalar) :=
    mul_anticomm_left (mul_anticomm_right ((e12_commute_ι _).mul_left comm_Bp)
      (wittBivector_mul_ι_left _ _ gacInner_nBarMinus_self gacInner_nBarMinus_nMinus)) comm_Bx
  have hbx : gacPseudoscalar * ιGAC nBarCross = -(ιGAC nBarCross * gacPseudoscalar) :=
    mul_anticomm_right (((e12_commute_ι _).mul_left comm_Bp).mul_left comm_Bm)
      (wittBivector_mul_ι_left _ _ gacInner_nBarCross_self gacInner_nBarCross_nCross)
  have he1 : gacPseudoscalar * ιGAC e1 = -(ιGAC e1 * gacPseudoscalar) :=
    mul_anticomm_left (mul_anticomm_left (mul_anticomm_left ha1 comm_Bp) comm_Bm) comm_Bx
  have he2 : gacPseudoscalar * ιGAC e2 = -(ιGAC e2 * gacPseudoscalar) :=
    mul_anticomm_left (mul_anticomm_left (mul_anticomm_left ha2 comm_Bp) comm_Bm) comm_Bx
  have hp : gacPseudoscalar * ιGAC nPlus = -(ιGAC nPlus * gacPseudoscalar) :=
    mul_anticomm_left (mul_anticomm_left (mul_anticomm_right (e12_commute_ι _)
      (wittBivector_mul_ι_right _ _ gacInner_nPlus_self gacInner_nBarPlus_nPlus))
      comm_Bm) comm_Bx
  have hm : gacPseudoscalar * ιGAC nMinus = -(ιGAC nMinus * gacPseudoscalar) :=
    mul_anticomm_left (mul_anticomm_right ((e12_commute_ι _).mul_left comm_Bp)
      (wittBivector_mul_ι_right _ _ gacInner_nMinus_self gacInner_nBarMinus_nMinus)) comm_Bx
  have hx : gacPseudoscalar * ιGAC nCross = -(ιGAC nCross * gacPseudoscalar) :=
    mul_anticomm_right (((e12_commute_ι _).mul_left comm_Bp).mul_left comm_Bm)
      (wittBivector_mul_ι_right _ _ gacInner_nCross_self gacInner_nBarCross_nCross)
  conv_lhs => rw [conicSpace_eq_basis_sum v]
  conv_rhs => rw [conicSpace_eq_basis_sum v]
  simp only [map_add, map_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, neg_add,
    ← smul_neg, hbp, hbm, hbx, he1, he2, hp, hm, hx]

/-- The multiplicative inverse $I^{-1} = -I$ of the GAC pseudoscalar $I$. -/
def gacPseudoscalarInv : GAC := -gacPseudoscalar

theorem gacPseudoscalarInv_def : gacPseudoscalarInv = -gacPseudoscalar := by rfl
theorem gacPseudoscalar_mul_inv : gacPseudoscalar * gacPseudoscalarInv = 1 := by
  rw [gacPseudoscalarInv_def, mul_neg, gacPseudoscalar_sq, neg_neg]
theorem gacPseudoscalarInv_mul : gacPseudoscalarInv * gacPseudoscalar = 1 := by
  rw [gacPseudoscalarInv_def, neg_mul, gacPseudoscalar_sq, neg_neg]
theorem gacPseudoscalar_ne_zero : gacPseudoscalar ≠ 0 := by
  intro h; have hsq := gacPseudoscalar_sq; rw [h, zero_mul] at hsq
  exact one_ne_zero (by rw [← neg_neg (1 : GAC), ← hsq, neg_zero])

/-- The GAC dual $A^* = A I^{-1}$ of a multivector $A \in \mathbb{G}_{5,3}$. -/
def gacDual (A : GAC) : GAC := A * gacPseudoscalarInv

theorem gacDual_def (A : GAC) : gacDual A = A * gacPseudoscalarInv := by rfl
@[simp] theorem gacDual_zero : gacDual 0 = 0 := by simp [gacDual_def]
theorem gacDual_add (A B : GAC) : gacDual (A + B) = gacDual A + gacDual B := by
  simp [gacDual_def, add_mul]
theorem gacDual_neg (A : GAC) : gacDual (-A) = -gacDual A := by simp [gacDual_def]
theorem gacDual_sub (A B : GAC) : gacDual (A - B) = gacDual A - gacDual B := by
  simp [gacDual_def, sub_mul]
theorem gacDual_smul (c : ℝ) (A : GAC) : gacDual (c • A) = c • gacDual A := by
  simp only [gacDual_def, smul_mul_assoc]
@[simp] theorem gacDual_gacDual (A : GAC) : gacDual (gacDual A) = -A := by
  rw [gacDual_def, gacDual_def, gacPseudoscalarInv_def, mul_assoc, neg_mul_neg,
    gacPseudoscalar_sq, mul_neg, mul_one]

private theorem gacDual_mem_evenOdd {i : ZMod 2} {A : GAC}
    (hA : A ∈ CliffordAlgebra.evenOdd gacQuadraticForm i) :
    gacDual A ∈ CliffordAlgebra.evenOdd gacQuadraticForm i := by
  rw [gacDual_def, gacPseudoscalarInv_def, mul_neg]
  exact Submodule.neg_mem _ <| (add_zero i) ▸ CliffordAlgebra.evenOdd_mul_le _ i 0
    (Submodule.mul_mem_mul hA gacPseudoscalar_mem_even)

theorem gacDual_mem_even {A : GAC} (hA : A ∈ CliffordAlgebra.evenOdd gacQuadraticForm 0) :
    gacDual A ∈ CliffordAlgebra.evenOdd gacQuadraticForm 0 := gacDual_mem_evenOdd hA

theorem gacDual_mem_odd {A : GAC} (hA : A ∈ CliffordAlgebra.evenOdd gacQuadraticForm 1) :
    gacDual A ∈ CliffordAlgebra.evenOdd gacQuadraticForm 1 := gacDual_mem_evenOdd hA

/-- Fundamental duality contraction for two 1-vectors $u, v \in \mathbb{R}^{5,3}$:
$\iota(u) \wedge (\iota(v))^* = -(u \cdot v) I$. -/
theorem gacOuter_ιGAC_gacDual_ιGAC (u v : ConicSpace) :
    gacOuter (ιGAC u) (gacDual (ιGAC v)) = -(gacInner u v) • gacPseudoscalar := by
  rw [gacOuter_ιGAC_odd (gacDual_mem_odd (CliffordAlgebra.ι_mem_evenOdd_one _ v)) u,
    gacDual_def, gacPseudoscalarInv_def, mul_neg,
    show ιGAC u * -(ιGAC v * gacPseudoscalar) - -(ιGAC v * gacPseudoscalar) * ιGAC u =
        -((ιGAC u * ιGAC v + ιGAC v * ιGAC u) * gacPseudoscalar) by
      rw [neg_mul, sub_neg_eq_add, mul_assoc (ιGAC v), gacPseudoscalar_mul_ιGAC u]; noncomm_ring,
    ιGAC_mul_ιGAC_add_swap u v, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    smul_neg, ← neg_smul, smul_smul]; congr 1; ring

/-- **OPNS/IPNS incidence equivalence**:
$\mathcal{C}(p) \wedge (\iota(v))^* = 0 \iff p \in \mathrm{ipnsSet}(v)$. -/
theorem gacOuter_gacEmbed_gacDual_eq_zero_iff (p : ℝ × ℝ) (v : ConicSpace) :
    gacOuter (gacEmbed p) (gacDual (ιGAC v)) = 0 ↔ p ∈ ipnsSet v := by
  rw [gacEmbed_apply, gacOuter_ιGAC_gacDual_ιGAC, smul_eq_zero, neg_eq_zero,
    or_iff_left gacPseudoscalar_ne_zero, mem_ipnsSet_iff]

/-- **Line-pair and contraction duality bridge**:
for any 1-vectors $E_1, E_2, w \in \mathbb{R}^{5,3}$,
$((E_1 \wedge E_2)^* \wedge w)^* = -\iota((w \cdot E_1) E_2 - (w \cdot E_2) E_1)$. -/
theorem gacDual_gacOuter_gacDual_gacOuter_ιGAC (E₁ E₂ w : ConicSpace) :
    gacDual (gacOuter (gacDual (gacOuter (ιGAC E₁) (ιGAC E₂))) (ιGAC w)) =
      -(ιGAC ((gacInner w E₁) • E₂ - (gacInner w E₂) • E₁)) := by
  set B : GAC := gacOuter (ιGAC E₁) (ιGAC E₂)
  rw [gacOuter_even_ιGAC (gacDual_mem_even (wittBivector_mem_even E₁ E₂)) w, gacDual_smul,
    show gacDual (gacDual B * ιGAC w + ιGAC w * gacDual B) = B * ιGAC w - ιGAC w * B by
      simp only [gacDual_def, gacPseudoscalarInv_def]
      calc _ = (B * ιGAC w - ιGAC w * B) * (-gacPseudoscalar * gacPseudoscalar) := by
              rw [mul_assoc B (-gacPseudoscalar), neg_mul, gacPseudoscalar_mul_ιGAC w]
              noncomm_ring
        _ = B * ιGAC w - ιGAC w * B := by rw [neg_mul, gacPseudoscalar_sq, neg_neg, mul_one],
    show B * ιGAC w - ιGAC w * B =
        ιGAC E₁ * ιGAC E₂ * ιGAC w - ιGAC w * ιGAC E₁ * ιGAC E₂ by
      rw [show B = ιGAC E₁ * ιGAC E₂ - algebraMap ℝ GAC (gacInner E₁ E₂) from
          gacOuter_ιGAC_eq_mul_sub E₁ E₂, sub_mul, mul_sub,
        ← Algebra.commutes (gacInner E₁ E₂) (ιGAC w), mul_assoc (ιGAC w)]; abel,
    mul_assoc (ιGAC E₁) (ιGAC E₂) (ιGAC w), ιGAC_mul_ιGAC_eq_swap E₂ w, mul_sub,
    ← mul_assoc (ιGAC E₁) (ιGAC w) (ιGAC E₂), ιGAC_mul_ιGAC_eq_swap E₁ w, sub_mul]
  simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  rw [show ∀ a b c : GAC, a - (b - c) - c = a - b from fun a b c => by abel,
    smul_sub, smul_smul, smul_smul, ← mul_assoc, ← mul_assoc,
    one_div_mul_cancel (by norm_num), one_mul, one_mul, gacInner_comm E₂ w, gacInner_comm E₁ w,
    map_sub, map_smul, map_smul, neg_sub]

/-- Specialization of `gacDual_gacOuter_gacDual_gacOuter_ιGAC` to $w = \bar{n}_+$:
$((E_1 \wedge E_2)^* \wedge \bar{n}_+)^* = \iota(E_1^+\,E_2 - E_2^+\,E_1)$. -/
theorem gacDual_gacOuter_gacDual_gacOuter_nBarPlus (E₁ E₂ : ConicSpace) :
    gacDual (gacOuter (gacDual (gacOuter (ιGAC E₁) (ιGAC E₂))) (ιGAC nBarPlus)) =
      ιGAC ((E₁ 5) • E₂ - (E₂ 5) • E₁) := by
  rw [gacDual_gacOuter_gacDual_gacOuter_ιGAC,
    show gacInner nBarPlus E₁ = -(E₁ 5) by rw [gacInner_def]; simp,
    show gacInner nBarPlus E₂ = -(E₂ 5) by rw [gacInner_def]; simp,
    neg_smul, neg_smul, neg_sub_neg, map_sub, map_sub, map_smul, map_smul, neg_sub]

/-- Specialization of `gacDual_gacOuter_gacDual_gacOuter_ιGAC` to $w = n_-$:
$((E_1 \wedge E_2)^* \wedge n_-)^* = \iota(\bar{E}_1^-\,E_2 - \bar{E}_2^-\,E_1)$. -/
theorem gacDual_gacOuter_gacDual_gacOuter_nMinus (E₁ E₂ : ConicSpace) :
    gacDual (gacOuter (gacDual (gacOuter (ιGAC E₁) (ιGAC E₂))) (ιGAC nMinus)) =
      ιGAC ((E₁ 1) • E₂ - (E₂ 1) • E₁) := by
  rw [gacDual_gacOuter_gacDual_gacOuter_ιGAC,
    show gacInner nMinus E₁ = -(E₁ 1) by rw [gacInner_def]; simp,
    show gacInner nMinus E₂ = -(E₂ 1) by rw [gacInner_def]; simp,
    neg_smul, neg_smul, neg_sub_neg, map_sub, map_sub, map_smul, map_smul, neg_sub]

/-! ## Remark 1: OPNS Line (``, `sws_plain.tex`, line 373) -/

/-- The OPNS representation of a planar line passing through two points $p_1, p_2 \in
\mathbb{R}^2$, given by $P_1 \wedge P_2 \wedge n_+ \wedge n_- \wedge n_\times$. -/
def craLineOPNS (p₁ p₂ : ℝ × ℝ) : GAC :=
  gacOuter (gacEmbed p₁)
    (gacOuter (gacEmbed p₂)
      (gacOuter (ιGAC nPlus) (gacOuter (ιGAC nMinus) (ιGAC nCross))))

theorem craLineOPNS_def (p₁ p₂ : ℝ × ℝ) :
    craLineOPNS p₁ p₂ =
      gacOuter (gacEmbed p₁)
        (gacOuter (gacEmbed p₂)
          (gacOuter (ιGAC nPlus) (gacOuter (ιGAC nMinus) (ιGAC nCross)))) := by rfl

private theorem ext_swap (u v : ConicSpace) :
    ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v =
      -(ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ u) :=
  eq_neg_of_add_eq_zero_right (exterior_ι_mul_ι_add_swap v u)

private theorem ext_ι_mul_tail_eq_zero (a b c : ℝ) :
    ExteriorAlgebra.ι ℝ (a • nPlus + b • nMinus + c • nCross) *
      (ExteriorAlgebra.ι ℝ nPlus * ExteriorAlgebra.ι ℝ nMinus *
        ExteriorAlgebra.ι ℝ nCross) = 0 := by
  have hp : ExteriorAlgebra.ι ℝ nPlus * (ExteriorAlgebra.ι ℝ nPlus *
      ExteriorAlgebra.ι ℝ nMinus * ExteriorAlgebra.ι ℝ nCross) = 0 := by
    rw [← mul_assoc, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, zero_mul]
  have hm : ExteriorAlgebra.ι ℝ nMinus * (ExteriorAlgebra.ι ℝ nPlus *
      ExteriorAlgebra.ι ℝ nMinus * ExteriorAlgebra.ι ℝ nCross) = 0 := by
    rw [← mul_assoc, ← mul_assoc, ext_swap nMinus nPlus]; simp [mul_assoc]
  have hx : ExteriorAlgebra.ι ℝ nCross * (ExteriorAlgebra.ι ℝ nPlus *
      ExteriorAlgebra.ι ℝ nMinus * ExteriorAlgebra.ι ℝ nCross) = 0 := by
    have h1 : ExteriorAlgebra.ι ℝ nCross * (ExteriorAlgebra.ι ℝ nPlus *
        ExteriorAlgebra.ι ℝ nMinus * ExteriorAlgebra.ι ℝ nCross) =
        -(ExteriorAlgebra.ι ℝ nPlus * (ExteriorAlgebra.ι ℝ nCross *
          ExteriorAlgebra.ι ℝ nMinus) * ExteriorAlgebra.ι ℝ nCross) := by
      rw [← mul_assoc, ← mul_assoc, ext_swap nCross nPlus]; noncomm_ring
    rw [h1, ext_swap nCross nMinus]; simp [mul_assoc]
  simp only [map_add, map_smul, add_mul, smul_mul_assoc, hp, hm, hx, smul_zero, add_zero]

private theorem isOrtho_of_gacInner_eq_zero {u v : ConicSpace} (h : gacInner u v = 0) :
    gacQuadraticForm.IsOrtho u v := by
  rw [QuadraticMap.IsOrtho, gacQuadraticForm_apply, gacQuadraticForm_apply,
    gacQuadraticForm_apply, gacInner_add_left, gacInner_add_right, gacInner_add_right,
    gacInner_comm v u, h]
  ring

private theorem witt_orth_pair {u v : ConicSpace} (hu : gacInner u u = 0)
    (hv : gacInner v v = 0) :
    gacOuter (ιGAC u) (ιGAC v) = ιGAC (u - v) * ιGAC ((1 / 2 : ℝ) • (u + v)) := by
  rw [gacOuter_ιGAC_ιGAC, map_sub, map_smul, map_add, mul_smul_comm]; congr 1
  rw [sub_mul, mul_add, mul_add, ιGAC_sq_zero hu, ιGAC_sq_zero hv]; abel

private theorem ext_witt_pair (u v : ConicSpace) :
    ExteriorAlgebra.ι ℝ (u - v) * ExteriorAlgebra.ι ℝ ((1 / 2 : ℝ) • (u + v)) =
      ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v := by
  simp only [map_sub, map_smul, map_add, mul_smul_comm]
  rw [sub_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero, zero_add,
    add_zero, ext_swap v u, sub_neg_eq_add, ← two_smul ℝ, half_two_smul]

private theorem ext_sixBlade_ne_zero :
    ExteriorAlgebra.ι ℝ nBarPlus * ExteriorAlgebra.ι ℝ e1 * ExteriorAlgebra.ι ℝ e2 *
      ExteriorAlgebra.ι ℝ nPlus * ExteriorAlgebra.ι ℝ nMinus *
      ExteriorAlgebra.ι ℝ nCross ≠ 0 := by
  let ι : ConicSpace →ₗ[ℝ] ExteriorAlgebra ℝ ConicSpace := ExteriorAlgebra.ι ℝ
  have sw : ∀ u v : ConicSpace, ι u * ι v = -(ι v * ι u) := ext_swap
  let l : List ConicSpace := [e1, e2, nBarPlus - nPlus, (1 / 2 : ℝ) • (nBarPlus + nPlus),
    nBarMinus - nMinus, (1 / 2 : ℝ) • (nBarMinus + nMinus),
    nBarCross - nCross, (1 / 2 : ℝ) • (nBarCross + nCross)]
  have hl : l.Pairwise gacQuadraticForm.IsOrtho := by
    simp only [l, List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.Pairwise.nil,
      and_true]; repeat' constructor
    all_goals first | (simp; done) | (apply isOrtho_of_gacInner_eq_zero; rw [gacInner_def]; simp)
  have hgac : gacPseudoscalar = (l.map ιGAC).prod := by
    rw [gacPseudoscalar_def, witt_orth_pair gacInner_nBarPlus_self gacInner_nPlus_self,
      witt_orth_pair gacInner_nBarMinus_self gacInner_nMinus_self,
      witt_orth_pair gacInner_nBarCross_self gacInner_nCross_self]; simp [l, mul_assoc]
  have hps : CliffordAlgebra.equivExterior gacQuadraticForm gacPseudoscalar =
      ι e1 * ι e2 * ι nBarPlus * ι nPlus * ι nBarMinus * ι nMinus *
        ι nBarCross * ι nCross := by
    rw [hgac, CliffordAlgebra.equivExterior_prod_map_ι_of_pairwise_isOrtho gacQuadraticForm hl]
    simp only [l, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← mul_assoc (ι (nBarMinus - nMinus)), ← mul_assoc (ι (nBarPlus - nPlus)),
      ext_witt_pair, ext_witt_pair, ext_witt_pair]; simp only [← mul_assoc]; rfl
  have hs1 : ι nBarPlus * ι e1 * ι e2 = ι e1 * ι e2 * ι nBarPlus := by
    rw [sw nBarPlus e1, neg_mul, mul_assoc, sw nBarPlus e2, mul_neg, neg_neg, ← mul_assoc]
  have hs2 : ι nMinus * ι nCross * ι nBarMinus = ι nBarMinus * ι nMinus * ι nCross := by
    rw [mul_assoc, sw nCross nBarMinus, mul_neg, ← mul_assoc, sw nMinus nBarMinus,
      neg_mul, neg_neg]
  have hprod : (ι nBarPlus * ι e1 * ι e2 * ι nPlus * ι nMinus * ι nCross) *
        (ι nBarMinus * ι nBarCross) =
      -CliffordAlgebra.equivExterior gacQuadraticForm gacPseudoscalar := by
    calc (ι nBarPlus * ι e1 * ι e2 * ι nPlus * ι nMinus * ι nCross) *
            (ι nBarMinus * ι nBarCross)
        = (ι nBarPlus * ι e1 * ι e2) * ι nPlus *
            (ι nMinus * ι nCross * ι nBarMinus) * ι nBarCross := by noncomm_ring
      _ = (ι e1 * ι e2 * ι nBarPlus) * ι nPlus *
            (ι nBarMinus * ι nMinus * ι nCross) * ι nBarCross := by rw [hs1, hs2]
      _ = ι e1 * ι e2 * ι nBarPlus * ι nPlus * ι nBarMinus * ι nMinus *
            (ι nCross * ι nBarCross) := by noncomm_ring
      _ = _ := by rw [sw nCross nBarCross, hps]; noncomm_ring
  intro h0; rw [h0, zero_mul, eq_comm, neg_eq_zero] at hprod
  exact gacPseudoscalar_ne_zero
    ((CliffordAlgebra.equivExterior gacQuadraticForm).map_eq_zero_iff.mp hprod)

private theorem ext_e12_wedge2 (a b c d : ℝ) :
    ExteriorAlgebra.ι ℝ (a • e1 + b • e2) * ExteriorAlgebra.ι ℝ (c • e1 + d • e2) =
      (a * d - b * c) • (ExteriorAlgebra.ι ℝ e1 * ExteriorAlgebra.ι ℝ e2) := by
  simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    ExteriorAlgebra.ι_sq_zero, ext_swap e2 e1, smul_zero, zero_add, add_zero, smul_neg, smul_smul]
  rw [← neg_smul, ← add_smul]; congr 1; ring

private theorem ext_e12_wedge3 (a b c d e f : ℝ) :
    ExteriorAlgebra.ι ℝ (a • e1 + b • e2) * ExteriorAlgebra.ι ℝ (c • e1 + d • e2) *
      ExteriorAlgebra.ι ℝ (e • e1 + f • e2) = 0 := by
  have h1 : (ExteriorAlgebra.ι ℝ e1 * ExteriorAlgebra.ι ℝ e2) * ExteriorAlgebra.ι ℝ e1 = 0 := by
    rw [mul_assoc, ext_swap e2 e1]; simp [← mul_assoc]
  rw [ext_e12_wedge2, smul_mul_assoc]; simp [map_add, map_smul, mul_add, h1, mul_assoc]

/-- **OPNS line characterization**: a planar point $p = (x, y) \in \mathbb{R}^2$ lies on
`craLineOPNS p₁ p₂` if and only if $p, p_1, p_2$ are collinear. -/
theorem gacOuter_gacEmbed_craLineOPNS_eq_zero_iff (p p₁ p₂ : ℝ × ℝ) :
    gacOuter (gacEmbed p) (craLineOPNS p₁ p₂) = 0 ↔
      (p.1 - p₁.1) * (p₂.2 - p₁.2) = (p.2 - p₁.2) * (p₂.1 - p₁.1) := by
  let ι : ConicSpace →ₗ[ℝ] ExteriorAlgebra ℝ ConicSpace := ExteriorAlgebra.ι ℝ
  have sw : ∀ u v : ConicSpace, ι u * ι v = -(ι v * ι u) := ext_swap
  have sq0 : ∀ u : ConicSpace, ι u * ι u = 0 := ExteriorAlgebra.ι_sq_zero
  set N : ExteriorAlgebra ℝ ConicSpace := ι nPlus * ι nMinus * ι nCross
  let proj : ℝ × ℝ → ConicSpace := fun q => nBarPlus + q.1 • e1 + q.2 • e2
  let tail : ℝ × ℝ → ConicSpace := fun q => ((1 / 2 : ℝ) * (q.1 ^ 2 + q.2 ^ 2)) • nPlus +
    ((1 / 2 : ℝ) * (q.1 ^ 2 - q.2 ^ 2)) • nMinus + (q.1 * q.2) • nCross
  have hsplit : ∀ q, conicEmbed q = proj q + tail q := fun _ => by
    rw [conicEmbed_def]; dsimp [proj, tail]; abel
  have htail0 : ∀ q, ι (tail q) * N = 0 := fun _ => ext_ι_mul_tail_eq_zero _ _ _
  have htail1 : ∀ q u, ι (tail q) * (ι u * N) = 0 := fun q u => by
    rw [← mul_assoc, sw (tail q) u, neg_mul, mul_assoc, htail0, mul_zero, neg_zero]
  have htail2 : ∀ q u v, ι (tail q) * (ι u * ι v * N) = 0 := fun q u v => by
    rw [← mul_assoc, ← mul_assoc (ι (tail q)), sw (tail q) u]
    simp only [neg_mul, mul_assoc, htail1, mul_zero, neg_zero]
  have hext : CliffordAlgebra.equivExterior gacQuadraticForm
      (gacOuter (gacEmbed p) (craLineOPNS p₁ p₂)) =
      ι (proj p) * ι (proj p₁) * ι (proj p₂) * N := by
    rw [craLineOPNS_def, gacEmbed_apply, gacEmbed_apply, gacEmbed_apply]
    simp only [gacOuter_def, LinearEquiv.apply_symm_apply, equivExterior_ιGAC]
    rw [show ι nPlus * (ι nMinus * ι nCross) = N by dsimp [N]; rw [mul_assoc],
      hsplit p, hsplit p₁, hsplit p₂, map_add ι, map_add ι (proj p₁), map_add ι (proj p₂),
      add_mul (ι (proj p₂)), htail0, add_zero, add_mul (ι (proj p₁)), htail1, add_zero,
      mul_assoc, add_mul (ι (proj p)), ← mul_assoc (ι (proj p₁)), htail2, add_zero]; noncomm_ring
  set d₁ : ConicSpace := (p.1 - p₁.1) • e1 + (p.2 - p₁.2) • e2
  set d₂ : ConicSpace := (p₂.1 - p₁.1) • e1 + (p₂.2 - p₁.2) • e2
  have hproj3 : ι (proj p) * ι (proj p₁) * ι (proj p₂) =
      -((p.1 - p₁.1) * (p₂.2 - p₁.2) - (p.2 - p₁.2) * (p₂.1 - p₁.1)) •
        (ι nBarPlus * ι e1 * ι e2) := by
    rw [show proj p = proj p₁ + d₁ by dsimp [proj, d₁]; rw [sub_smul, sub_smul]; abel,
      show proj p₂ = proj p₁ + d₂ by dsimp [proj, d₂]; rw [sub_smul, sub_smul]; abel,
      map_add ι (proj p₁) d₁, map_add ι (proj p₁) d₂, add_mul, mul_add, add_mul,
      sq0, zero_mul, zero_add,
      show ι d₁ * ι (proj p₁) * ι (proj p₁) = 0 by rw [mul_assoc, sq0, mul_zero], zero_add,
      show proj p₁ = nBarPlus + (p₁.1 • e1 + p₁.2 • e2) by dsimp [proj]; abel,
      map_add ι nBarPlus, mul_add, add_mul, add_mul, mul_assoc (ι d₁),
      ← mul_assoc (ι d₁) _ (ι d₂),
      ext_e12_wedge3 (p.1 - p₁.1) (p.2 - p₁.2) p₁.1 p₁.2 (p₂.1 - p₁.1) (p₂.2 - p₁.2), add_zero,
      sw d₁ nBarPlus, neg_mul, mul_assoc, ext_e12_wedge2, mul_smul_comm, zero_mul, zero_add,
      ← neg_smul, ← mul_assoc]
  rw [← (CliffordAlgebra.equivExterior gacQuadraticForm).map_eq_zero_iff, hext, hproj3,
    smul_mul_assoc, smul_eq_zero, show (ι nBarPlus * ι e1 * ι e2) * N =
      ι nBarPlus * ι e1 * ι e2 * ι nPlus * ι nMinus * ι nCross by dsimp [N]; noncomm_ring]
  dsimp [ι]; simp only [or_iff_left ext_sixBlade_ne_zero, neg_eq_zero, sub_eq_zero]

/-! ## Point-Pair Bivector and CRA Splitting Formula (`sws_plain.tex`, lines 769–771) -/

/-- The GAC point-pair bivector $P = \mathcal{C}(p_1) \wedge \mathcal{C}(p_2)$ associated to two
planar points $p_1, p_2 \in \mathbb{R}^2$. -/
def gacPointPair (p₁ p₂ : ℝ × ℝ) : GAC := gacOuter (gacEmbed p₁) (gacEmbed p₂)

theorem gacPointPair_def (p₁ p₂ : ℝ × ℝ) :
    gacPointPair p₁ p₂ = gacOuter (gacEmbed p₁) (gacEmbed p₂) := by rfl

private theorem gacEmbed_mul_swap (p₁ p₂ : ℝ × ℝ) :
    gacEmbed p₂ * gacEmbed p₁ =
      algebraMap ℝ GAC (2 * gacInner (conicEmbed p₁) (conicEmbed p₂)) -
        gacEmbed p₁ * gacEmbed p₂ := by
  rw [gacEmbed_apply, gacEmbed_apply, ιGAC_mul_ιGAC_eq_swap (conicEmbed p₂) (conicEmbed p₁),
    gacInner_comm (conicEmbed p₂)]

private theorem gacPointPair_eq_mul_sub (p₁ p₂ : ℝ × ℝ) :
    gacPointPair p₁ p₂ =
      gacEmbed p₁ * gacEmbed p₂ -
        algebraMap ℝ GAC (gacInner (conicEmbed p₁) (conicEmbed p₂)) := by
  rw [gacPointPair_def, gacEmbed_apply, gacEmbed_apply, gacOuter_ιGAC_eq_mul_sub]

theorem gacPointPair_mul_self (p₁ p₂ : ℝ × ℝ) :
    gacPointPair p₁ p₂ * gacPointPair p₁ p₂ =
      algebraMap ℝ GAC ((gacInner (conicEmbed p₁) (conicEmbed p₂)) ^ 2) := by
  set c : ℝ := gacInner (conicEmbed p₁) (conicEmbed p₂)
  have hsq12 : (gacEmbed p₁ * gacEmbed p₂) * (gacEmbed p₁ * gacEmbed p₂) =
      algebraMap ℝ GAC (2 * c) * (gacEmbed p₁ * gacEmbed p₂) := by
    calc _ = gacEmbed p₁ * (algebraMap ℝ GAC (2 * c) - gacEmbed p₁ * gacEmbed p₂) *
            gacEmbed p₂ := by rw [← gacEmbed_mul_swap p₁ p₂]; noncomm_ring
      _ = algebraMap ℝ GAC (2 * c) * (gacEmbed p₁ * gacEmbed p₂) -
            (gacEmbed p₁ * gacEmbed p₁) * (gacEmbed p₂ * gacEmbed p₂) := by
              rw [mul_sub, sub_mul, ← Algebra.commutes (2 * c) (gacEmbed p₁)]; noncomm_ring
      _ = _ := by rw [gacEmbed_mul_self p₁, gacEmbed_mul_self p₂, zero_mul, sub_zero]
  rw [gacPointPair_eq_mul_sub, sub_mul, mul_sub, mul_sub, hsq12,
    ← Algebra.commutes c (gacEmbed p₁ * gacEmbed p₂), ← map_mul, ← sq,
    show (2 * c : ℝ) = c + c by ring, map_add, add_mul]; abel

theorem gacPointPair_mul_self_norm (p₁ p₂ : ℝ × ℝ) :
    gacPointPair p₁ p₂ * gacPointPair p₁ p₂ =
      algebraMap ℝ GAC ((1 / 4 : ℝ) * ((p₁.1 - p₂.1) ^ 2 + (p₁.2 - p₂.2) ^ 2) ^ 2) := by
  rw [gacPointPair_mul_self, gacInner_conicEmbed]; ring_nf

/-- Left contraction of the point-pair bivector $P = \mathcal{C}(p_1) \wedge \mathcal{C}(p_2)$
by $n_+$ satisfies $n_+ \cdot P = \mathcal{C}(p_1) - \mathcal{C}(p_2)$. -/
theorem gacPointPair_contractLeft_nPlus (p₁ p₂ : ℝ × ℝ) :
    CliffordAlgebra.contractLeft (gacBilin nPlus) (gacPointPair p₁ p₂) =
      ιGAC (conicEmbed p₁ - conicEmbed p₂) := by
  have hd : ∀ q : ℝ × ℝ, gacBilin nPlus (conicEmbed q) = -1 := fun _ => by
    rw [gacBilin_apply, gacInner_def]; simp
  rw [gacPointPair_eq_mul_sub, map_sub, CliffordAlgebra.contractLeft_algebraMap, sub_zero,
    gacEmbed_apply, gacEmbed_apply, CliffordAlgebra.contractLeft_ι_mul,
    CliffordAlgebra.contractLeft_ι, hd p₁, hd p₂, map_neg, map_one, mul_neg, mul_one,
    neg_one_smul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, map_sub]

theorem gacPointPair_contractLeft_nPlus_mul_self (p₁ p₂ : ℝ × ℝ) :
    CliffordAlgebra.contractLeft (gacBilin nPlus) (gacPointPair p₁ p₂) *
        CliffordAlgebra.contractLeft (gacBilin nPlus) (gacPointPair p₁ p₂) =
      algebraMap ℝ GAC ((p₁.1 - p₂.1) ^ 2 + (p₁.2 - p₂.2) ^ 2) := by
  rw [gacPointPair_contractLeft_nPlus, CliffordAlgebra.ι_sq_scalar, gacQuadraticForm_apply,
    gacInner_sub_left, gacInner_sub_right, gacInner_sub_right, gacInner_conicEmbed_self,
    gacInner_conicEmbed_self, gacInner_comm (conicEmbed p₂), gacInner_conicEmbed]; ring_nf

private theorem gacInner_conicEmbed_sqrt (p₁ p₂ : ℝ × ℝ) :
    Real.sqrt (gacInner (conicEmbed p₁) (conicEmbed p₂) ^ 2) =
      -gacInner (conicEmbed p₁) (conicEmbed p₂) := by
  have hc : gacInner (conicEmbed p₁) (conicEmbed p₂) ≤ 0 := by
    rw [gacInner_conicEmbed]; nlinarith [sq_nonneg (p₁.1 - p₂.1), sq_nonneg (p₁.2 - p₂.2)]
  rw [← neg_sq, Real.sqrt_sq (neg_nonneg.mpr hc)]

/-- Denominator-free CRA point-pair splitting identities: with $P = \mathcal{C}(p_1) \wedge
\mathcal{C}(p_2)$, $B = n_+ \cdot P$, and $s = \sqrt{(P \cdot P)_{\text{scalar}}} =
-\mathcal{C}(p_1) \cdot \mathcal{C}(p_2)$, left multiplication by $B$ satisfies
$B (-s + P) = 2s\,\mathcal{C}(p_2)$ and $B (s + P) = 2s\,\mathcal{C}(p_1)$. -/
theorem gacPointPair_split_mul (p₁ p₂ : ℝ × ℝ) :
    let P := gacPointPair p₁ p₂
    let B := CliffordAlgebra.contractLeft (gacBilin nPlus) P
    let s := Real.sqrt (gacInner (conicEmbed p₁) (conicEmbed p₂) ^ 2)
    B * (-algebraMap ℝ GAC s + P) = (2 * s) • gacEmbed p₂ ∧
      B * (algebraMap ℝ GAC s + P) = (2 * s) • gacEmbed p₁ := by
  intro P B s
  set c : ℝ := gacInner (conicEmbed p₁) (conicEmbed p₂)
  have hs : s = -c := gacInner_conicEmbed_sqrt p₁ p₂
  have hB : B = gacEmbed p₁ - gacEmbed p₂ := by
    dsimp [B, P]; rw [gacPointPair_contractLeft_nPlus, map_sub, gacEmbed_apply, gacEmbed_apply]
  have hP : P = gacEmbed p₁ * gacEmbed p₂ - algebraMap ℝ GAC c := gacPointPair_eq_mul_sub p₁ p₂
  have hswap' : gacEmbed p₁ * gacEmbed p₂ =
      algebraMap ℝ GAC (2 * c) - gacEmbed p₂ * gacEmbed p₁ := by
    rw [gacEmbed_apply, gacEmbed_apply, ιGAC_mul_ιGAC_eq_swap (conicEmbed p₁) (conicEmbed p₂)]
  refine ⟨?_, ?_⟩
  · rw [hB, show -algebraMap ℝ GAC s + P = gacEmbed p₁ * gacEmbed p₂ by
        rw [hs, hP, map_neg, neg_neg]; abel,
      sub_mul, ← mul_assoc, gacEmbed_mul_self p₁, zero_mul, zero_sub, ← mul_assoc,
      gacEmbed_mul_swap p₁ p₂, sub_mul, mul_assoc, gacEmbed_mul_self p₂, mul_zero, sub_zero, hs,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ← neg_smul]; congr 1; ring
  · rw [hB, show algebraMap ℝ GAC s + P = -(gacEmbed p₂ * gacEmbed p₁) by
        rw [hs, hP, hswap', map_neg, show (2 * c : ℝ) = c + c by ring, map_add]; abel,
      mul_neg, sub_mul, ← mul_assoc (gacEmbed p₁), hswap', sub_mul, mul_assoc (gacEmbed p₂),
      gacEmbed_mul_self p₁, mul_zero, sub_zero, ← mul_assoc (gacEmbed p₂),
      gacEmbed_mul_self p₂, zero_mul, sub_zero, hs, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, ← neg_smul]; congr 1; ring

/-- **CRA point-pair splitting identity**: whenever $p_1 \neq p_2$,
$B = n_+ \cdot (\mathcal{C}(p_1) \wedge \mathcal{C}(p_2))$ is invertible in `GAC` and
recovers the embedded points via $B^{-1}(-s + P) = \mathcal{C}(p_2)$ and
$B^{-1}(s + P) = \mathcal{C}(p_1)$, where $s = \sqrt{(P \cdot P)_{\mathrm{scalar}}}$. -/
theorem gacPointPair_split {p₁ p₂ : ℝ × ℝ} (hp : p₁ ≠ p₂) :
    let P := gacPointPair p₁ p₂
    let B := CliffordAlgebra.contractLeft (gacBilin nPlus) P
    let s := Real.sqrt (gacInner (conicEmbed p₁) (conicEmbed p₂) ^ 2)
    IsUnit B ∧
      Ring.inverse B * (-algebraMap ℝ GAC s + P) = gacEmbed p₂ ∧
      Ring.inverse B * (algebraMap ℝ GAC s + P) = gacEmbed p₁ := by
  intro P B s
  have hd_ne : (p₁.1 - p₂.1) ^ 2 + (p₁.2 - p₂.2) ^ 2 ≠ 0 := fun h0 => hp <| Prod.ext
    (sub_eq_zero.mp (by nlinarith [sq_nonneg (p₁.2 - p₂.2)]))
    (sub_eq_zero.mp (by nlinarith [sq_nonneg (p₁.1 - p₂.1)]))
  have h2s : 2 * s = (p₁.1 - p₂.1) ^ 2 + (p₁.2 - p₂.2) ^ 2 := by
    dsimp [s]; rw [gacInner_conicEmbed_sqrt, gacInner_conicEmbed]; ring
  have h2s_ne : 2 * s ≠ 0 := h2s ▸ hd_ne
  have hBB : B * B = (2 * s) • (1 : GAC) := by
    dsimp [B, P]
    rw [gacPointPair_contractLeft_nPlus_mul_self, ← h2s, Algebra.algebraMap_eq_smul_one]
  let u : GACˣ := ⟨B, (2 * s)⁻¹ • B,
    by rw [mul_smul_comm, hBB, smul_smul, inv_mul_cancel₀ h2s_ne, one_smul],
    by rw [smul_mul_assoc, hBB, smul_smul, inv_mul_cancel₀ h2s_ne, one_smul]⟩
  have hinv : Ring.inverse B = (2 * s)⁻¹ • B := by
    change Ring.inverse (u : GAC) = _; rw [Ring.inverse_unit u]; rfl
  obtain ⟨hm1, hm2⟩ := gacPointPair_split_mul p₁ p₂
  refine ⟨⟨u, rfl⟩,
    by rw [hinv, smul_mul_assoc, hm1, smul_smul, inv_mul_cancel₀ h2s_ne, one_smul],
    by rw [hinv, smul_mul_assoc, hm2, smul_smul, inv_mul_cancel₀ h2s_ne, one_smul]⟩

end Papers.arxiv_2103_13803

end
