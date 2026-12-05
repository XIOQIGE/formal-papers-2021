module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravin Bhandari, Miguel Córdoba, Jamie
   Henderson, Scott Warrander, "On the extraordinary construction of cycle sets by Wolfgang
   Rump", arXiv:2106.05149 (v1), https://arxiv.org/abs/2106.05149. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LeftBrace.CycleSetBridge
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Papers.arxiv_2106_05149.RingTheory

/-!
# Braces and the Yang-Baxter Equation

Formalization of Section 2 ("Braces and the Yang-Baxter Equation") of Bhandari, Córdoba Esteve,
Henderson, and Warrander, *On the extraordinary construction of cycle sets by Wolfgang Rump*
(`arXiv:2106.05149v1`, `main.tex`, lines 238–456) on canonical
`Mathlib` and `PaperLib` carriers (`TensorProduct`, `Finsupp`, `LeftBrace`,
`YangBaxter.RightBrace`, `YangBaxter.TwoSidedBrace`, `YangBaxter.AdjointBrace`, and
`YangBaxter.RingOfTwoSidedBrace`). All declarations are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_05149.linearYBE12`, `Papers.arxiv_2106_05149.linearYBE23`,
  `Papers.arxiv_2106_05149.IsLinearYBESolution`,
  `Papers.arxiv_2106_05149.isLinearYBESolution_id`,
  `Papers.arxiv_2106_05149.isLinearYBESolution_comm`.
- `Papers.arxiv_2106_05149.linearExtendSetYBE`,
  `Papers.arxiv_2106_05149.isLinearYBESolution_linearExtendSetYBE`,
  `Papers.arxiv_2106_05149.isLinearYBESolution_linearExtendSetYBE_iff`.
- `Papers.arxiv_2106_05149.involutive_iff_ybeRight_eq_ybeLeft_symm`,
  `Papers.arxiv_2106_05149.isInvolutiveYBESolution_iff_ybeRight_eq_ybeLeft_symm`.
- `Papers.arxiv_2106_05149.radicalRingYBE`,
  `Papers.arxiv_2106_05149.radicalRingYBE_eq_adjointMul_sub`,
  `Papers.arxiv_2106_05149.isNondegenerateYBESolution_radicalRingYBE`,
  `Papers.arxiv_2106_05149.isInvolutiveYBESolution_radicalRingYBE`.
- `Papers.arxiv_2106_05149.leftBraceEquivRightBraceMulOpposite`,
  `Papers.arxiv_2106_05149.leftBraceEquivRightBraceOp`,
  `Papers.arxiv_2106_05149.braceRingMul`,
  `Papers.arxiv_2106_05149.braceRingMul_left_distrib_iff`,
  `Papers.arxiv_2106_05149.braceRingMul_right_distrib_iff`.
- `Papers.arxiv_2106_05149.leftBrace_mul_neg`,
  `Papers.arxiv_2106_05149.leftBrace_mul_sub_sub`,
  `Papers.arxiv_2106_05149.rightBrace_neg_mul`,
  `Papers.arxiv_2106_05149.rightBrace_sub_mul_sub`,
  `Papers.arxiv_2106_05149.not_forall_rightBrace_sub_mul_add_typo`.
- `Papers.arxiv_2106_05149.lambda_eq_mul_sub`, `Papers.arxiv_2106_05149.lambdaPermHom`,
  `Papers.arxiv_2106_05149.leftBraceYBE`,
  `Papers.arxiv_2106_05149.isNondegenerateYBESolution_leftBraceYBE`,
  `Papers.arxiv_2106_05149.isInvolutiveYBESolution_leftBraceYBE`.

## Source correspondence (`main.tex`, lines 238–456)

- Def 2.1.1 & lines 247–259: `linearYBE12`, `linearYBE23`, `IsLinearYBESolution`,
  `isLinearYBESolution_id`, `isLinearYBESolution_comm`.
- Def 2.1.2 & line 269 (lines 261–270): `YangBaxter.IsYBESolution`, `linearExtendSetYBE`,
  `isLinearYBESolution_linearExtendSetYBE`, `isLinearYBESolution_linearExtendSetYBE_iff`.
- Def 2.1.3 & Lem 2.1.4 (lines 271–300): `YangBaxter.IsNondegenerateYBESolution`,
  `YangBaxter.IsInvolutiveYBESolution`, `involutive_iff_ybeRight_eq_ybeLeft_symm`,
  `isInvolutiveYBESolution_iff_ybeRight_eq_ybeLeft_symm`.
- Thm 2.1.5 (lines 304–314) & line 455: `radicalRingYBE`, `radicalRingYBE_eq_adjointMul_sub`,
  `existsUnique_radicalRingYBE_adjointInv`, `isNondegenerateYBESolution_radicalRingYBE`,
  `isInvolutiveYBESolution_radicalRingYBE`.
- Def 2.2.1 & Ex 2.2.2 (lines 320–338): `LeftBrace`, `YangBaxter.RightBrace`,
  `YangBaxter.TwoSidedBrace`, `add_add_add_self_eq`, `trivialLeftBrace_twoSidedBrace`,
  `twoSidedBrace_of_leftBrace_commGroup`, `twoSidedBrace_of_rightBrace_commGroup`,
  `twoSidedBrace_of_leftBrace_comm`, `twoSidedBrace_of_rightBrace_comm`.
- Lem 2.2.3 (lines 342–351): `leftBraceEquivRightBraceMulOpposite`,
  `leftBrace_law_iff_mulOpposite`, `leftBraceEquivRightBraceOp`.
- Def 2.2.4 & Prop 2.2.5 (lines 355–386): `LeftBrace.ringMul`, `braceRingMul`,
  `braceRingMul_left_distrib_iff`, `braceRingMul_right_distrib_iff`, `adjointTwoSidedBrace`,
  `isJacobsonRadicalRing_ringOfTwoSidedBrace`, `ringOfAdjointTwoSidedBraceEquiv`,
  `adjointOfRingTwoSidedLeftBraceEquiv`, `adjointOfRingTwoSidedRightBraceEquiv`.
- Lem 2.2.6 (lines 390–409): `leftBrace_identities_zero`, `rightBrace_identities_zero`,
  `leftBrace_mul_neg`, `rightBrace_neg_mul`, `leftBrace_mul_sub_sub`, `rightBrace_sub_mul_sub`,
  `not_forall_rightBrace_sub_mul_add_typo`.
- Def 2.2.7, Lem 2.2.8, Thm 2.2.9 [2.2.8 in text] & line 455 (lines 415–455): `lambda_eq_mul_sub`,
  `lambdaPermHom`, `lambdaAddEquiv_symm_eq_lambda_inv`, `leftBraceYBE`,
  `isNondegenerateYBESolution_leftBraceYBE`, `isInvolutiveYBESolution_leftBraceYBE`.

## Formalization notes

- Lem 2.2.6, eq. (2.11) (line 395) writes the bracketed right-brace subtraction identity as
  $(a - b) \circ c - c = a \circ c + b \circ c$ with $+$ on the right-hand side instead of $-$.
  This fails on `TrivialRightBrace ℤ` at $(a, b, c) = (0, 1, 0)$, where the left-hand side is $-1$
  and the right-hand side is $+1$ (`trivialRightBrace_int_sub_mul_add_ne`,
  `not_forall_rightBrace_sub_mul_add_typo`). The sharp identity with $-$ is proved in
  `rightBrace_sub_mul_sub`.
-/

public section

namespace Papers.arxiv_2106_05149

open NonUnitalRing PaperLib.NonUnitalRing YangBaxter PaperLib.YangBaxter
open scoped TensorProduct PaperLib.YangBaxter.RingOfTwoSidedBrace

section LinearAndSetYBE

/-- The $k$-linear operator $R \otimes \mathrm{id}_V$ on $(V \otimes_k V) \otimes_k V$. -/
noncomputable def linearYBE12 {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
    (R : (V ⊗[k] V) →ₗ[k] (V ⊗[k] V)) : ((V ⊗[k] V) ⊗[k] V) →ₗ[k] ((V ⊗[k] V) ⊗[k] V) :=
  TensorProduct.map R LinearMap.id

theorem linearYBE12_def {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
    (R : (V ⊗[k] V) →ₗ[k] (V ⊗[k] V)) : linearYBE12 R = TensorProduct.map R LinearMap.id := by rfl

@[simp, grind =] theorem linearYBE12_tmul {k V : Type*} [CommSemiring k] [AddCommMonoid V]
    [Module k V] (R : (V ⊗[k] V) →ₗ[k] (V ⊗[k] V)) (u v w : V) :
    linearYBE12 R ((u ⊗ₜ[k] v) ⊗ₜ[k] w) = R (u ⊗ₜ[k] v) ⊗ₜ[k] w := by rfl

/-- The $k$-linear operator $\mathrm{id}_V \otimes R$ on $(V \otimes_k V) \otimes_k V$, conjugated
via `TensorProduct.assoc k V V V`. -/
noncomputable def linearYBE23 {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
    (R : (V ⊗[k] V) →ₗ[k] (V ⊗[k] V)) : ((V ⊗[k] V) ⊗[k] V) →ₗ[k] ((V ⊗[k] V) ⊗[k] V) :=
  (TensorProduct.assoc k V V V).symm.toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id R ∘ₗ (TensorProduct.assoc k V V V).toLinearMap

theorem linearYBE23_def {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
    (R : (V ⊗[k] V) →ₗ[k] (V ⊗[k] V)) :
    linearYBE23 R = (TensorProduct.assoc k V V V).symm.toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id R ∘ₗ (TensorProduct.assoc k V V V).toLinearMap := by rfl

@[simp, grind =] theorem linearYBE23_tmul {k V : Type*} [CommSemiring k] [AddCommMonoid V]
    [Module k V] (R : (V ⊗[k] V) →ₗ[k] (V ⊗[k] V)) (u v w : V) :
    linearYBE23 R ((u ⊗ₜ[k] v) ⊗ₜ[k] w) =
      (TensorProduct.assoc k V V V).symm (u ⊗ₜ[k] R (v ⊗ₜ[k] w)) := by rfl

/-- A $k$-linear map $R : V \otimes_k V \to V \otimes_k V$ is a solution to the **linear
Yang-Baxter equation** if $(R \otimes \mathrm{id})(\mathrm{id} \otimes R)(R \otimes \mathrm{id}) =
(\mathrm{id} \otimes R)(R \otimes \mathrm{id})(\mathrm{id} \otimes R)$. -/
def IsLinearYBESolution {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
    (R : (V ⊗[k] V) →ₗ[k] (V ⊗[k] V)) : Prop :=
  linearYBE12 R ∘ₗ linearYBE23 R ∘ₗ linearYBE12 R =
    linearYBE23 R ∘ₗ linearYBE12 R ∘ₗ linearYBE23 R

theorem isLinearYBESolution_def {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
    (R : (V ⊗[k] V) →ₗ[k] (V ⊗[k] V)) :
    IsLinearYBESolution R = (linearYBE12 R ∘ₗ linearYBE23 R ∘ₗ linearYBE12 R =
      linearYBE23 R ∘ₗ linearYBE12 R ∘ₗ linearYBE23 R) := by rfl

@[simp, grind =] theorem isLinearYBESolution_iff {k V : Type*} [CommSemiring k] [AddCommMonoid V]
    [Module k V] (R : (V ⊗[k] V) →ₗ[k] (V ⊗[k] V)) :
    IsLinearYBESolution R ↔ linearYBE12 R ∘ₗ linearYBE23 R ∘ₗ linearYBE12 R =
      linearYBE23 R ∘ₗ linearYBE12 R ∘ₗ linearYBE23 R := Iff.rfl

/-- The identity map on $V \otimes_k V$ satisfies `IsLinearYBESolution`. -/
theorem isLinearYBESolution_id (k V : Type*) [CommSemiring k] [AddCommMonoid V] [Module k V] :
    IsLinearYBESolution (LinearMap.id : (V ⊗[k] V) →ₗ[k] (V ⊗[k] V)) := by
  rw [isLinearYBESolution_iff]; apply TensorProduct.ext_threefold; intro u v w; simp

/-- The tensor-factor swap `TensorProduct.comm k V V` satisfies `IsLinearYBESolution`. -/
theorem isLinearYBESolution_comm (k V : Type*) [CommSemiring k] [AddCommMonoid V] [Module k V] :
    IsLinearYBESolution (TensorProduct.comm k V V).toLinearMap := by
  rw [isLinearYBESolution_iff]; apply TensorProduct.ext_threefold; intro u v w; simp

/-- Drinfeld's $k$-linear extension of a map $r : X \times X \to X \times X$ to the tensor square
$(X \to_0 k) \otimes_k (X \to_0 k)$ of the free $k$-module $k^{(X)}$. -/
noncomputable def linearExtendSetYBE (k : Type*) [CommSemiring k] {X : Type*}
    (r : X × X → X × X) : ((X →₀ k) ⊗[k] (X →₀ k)) →ₗ[k] ((X →₀ k) ⊗[k] (X →₀ k)) :=
  TensorProduct.lift <| Finsupp.lsum k fun x : X ↦ LinearMap.toSpanSingleton k _ <|
    Finsupp.lsum k fun y : X ↦ LinearMap.toSpanSingleton k _
      (Finsupp.single (r (x, y)).1 (1 : k) ⊗ₜ[k] Finsupp.single (r (x, y)).2 (1 : k))

theorem linearExtendSetYBE_def (k : Type*) [CommSemiring k] {X : Type*} (r : X × X → X × X) :
    linearExtendSetYBE k r =
      TensorProduct.lift (Finsupp.lsum k fun x : X ↦ LinearMap.toSpanSingleton k _
        (Finsupp.lsum k fun y : X ↦ LinearMap.toSpanSingleton k _
          (Finsupp.single (r (x, y)).1 (1 : k) ⊗ₜ[k] Finsupp.single (r (x, y)).2 (1 : k)))) := by
  rfl

@[simp, grind =] theorem linearExtendSetYBE_single_tmul_single (k : Type*) [CommSemiring k]
    {X : Type*} (r : X × X → X × X) (x y : X) :
    linearExtendSetYBE k r (Finsupp.single x 1 ⊗ₜ[k] Finsupp.single y 1) =
      Finsupp.single (r (x, y)).1 1 ⊗ₜ[k] Finsupp.single (r (x, y)).2 1 := by
  rw [linearExtendSetYBE_def, TensorProduct.lift.tmul]
  simp [Finsupp.lsum_apply, Finsupp.sum_single_index]

private noncomputable def basisTriple (k : Type*) [CommSemiring k] {X : Type*}
    (t : X × X × X) : ((X →₀ k) ⊗[k] (X →₀ k)) ⊗[k] (X →₀ k) :=
  (Finsupp.single t.1 1 ⊗ₜ[k] Finsupp.single t.2.1 1) ⊗ₜ[k] Finsupp.single t.2.2 1

private theorem linearYBE12_basisTriple (k : Type*) [CommSemiring k] {X : Type*}
    (r : X × X → X × X) (t : X × X × X) :
    linearYBE12 (linearExtendSetYBE k r) (basisTriple k t) =
      basisTriple k (YangBaxter.map12 r t) := by
  rcases t with ⟨x, y, z⟩; simp [basisTriple, YangBaxter.map12_apply]

private theorem linearYBE23_basisTriple (k : Type*) [CommSemiring k] {X : Type*}
    (r : X × X → X × X) (t : X × X × X) :
    linearYBE23 (linearExtendSetYBE k r) (basisTriple k t) =
      basisTriple k (YangBaxter.map23 r t) := by
  rcases t with ⟨x, y, z⟩; simp [basisTriple, YangBaxter.map23_apply]

private theorem finsupp_tensor3_lhom_ext {k X M : Type*} [CommSemiring k] [AddCommMonoid M]
    [Module k M] {F G : (((X →₀ k) ⊗[k] (X →₀ k)) ⊗[k] (X →₀ k)) →ₗ[k] M}
    (h : ∀ x y z : X, F (basisTriple k (x, y, z)) = G (basisTriple k (x, y, z))) : F = G := by
  apply TensorProduct.ext_threefold; intro f g w
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ hf₁ hf₂ => simp [TensorProduct.add_tmul, hf₁, hf₂]
  | single x a =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ hg₁ hg₂ => simp [TensorProduct.tmul_add, TensorProduct.add_tmul, hg₁, hg₂]
    | single y b =>
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add w₁ w₂ hw₁ hw₂ => simp [TensorProduct.tmul_add, hw₁, hw₂]
      | single z c =>
        rw [← Finsupp.smul_single_one x a, ← Finsupp.smul_single_one y b,
          ← Finsupp.smul_single_one z c]
        simp only [TensorProduct.smul_tmul', TensorProduct.tmul_smul]
        simp_rw [← TensorProduct.smul_tmul', map_smul]
        change c • b • a • F (basisTriple k (x, y, z)) = c • b • a • G (basisTriple k (x, y, z))
        rw [h x y z]

private theorem basisTriple_injective (k : Type*) [CommSemiring k] [Nontrivial k] {X : Type*} :
    Function.Injective (basisTriple k (X := X)) := by
  rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ heq
  let aug : (X →₀ k) →ₗ[k] k := Finsupp.lsum k fun _ : X ↦ LinearMap.id
  have haug : ∀ u : X, aug (Finsupp.single u 1) = 1 := fun u ↦ by
    simp [aug, Finsupp.lsum_apply, Finsupp.sum_single_index]
  let cR1 := (TensorProduct.rid k (X →₀ k)).toLinearMap ∘ₗ TensorProduct.map LinearMap.id aug
  let cR2 := (TensorProduct.rid k ((X →₀ k) ⊗[k] (X →₀ k))).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id aug
  let cL := (TensorProduct.lid k (X →₀ k)).toLinearMap ∘ₗ TensorProduct.map aug LinearMap.id
  have h1 := congrArg (cR1 ∘ₗ cR2) heq
  have h2 := congrArg (cL ∘ₗ cR2) heq
  have h3 := congrArg (cL ∘ₗ TensorProduct.map cR1 LinearMap.id) heq
  simp only [basisTriple, cR1, cR2, cL, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul,
    TensorProduct.lid_tmul, haug, one_smul] at h1 h2 h3
  exact Prod.ext (Finsupp.single_left_injective one_ne_zero h1)
    (Prod.ext (Finsupp.single_left_injective one_ne_zero h2)
      (Finsupp.single_left_injective one_ne_zero h3))

/-- Every set-theoretic solution $r : X \times X \to X \times X$ to the Yang-Baxter equation
extends linearly to a solution `linearExtendSetYBE k r` on $k^{(X)} \otimes_k k^{(X)}$. -/
theorem isLinearYBESolution_linearExtendSetYBE (k : Type*) [CommSemiring k] {X : Type*}
    {r : X × X → X × X} (hr : IsYBESolution r) :
    IsLinearYBESolution (linearExtendSetYBE k r) := by
  rw [isLinearYBESolution_iff]; apply finsupp_tensor3_lhom_ext; intro x y z
  simp only [LinearMap.comp_apply, linearYBE12_basisTriple, linearYBE23_basisTriple]
  rw [(isYBESolution_iff_forall r).mp hr x y z]

/-- Over any nontrivial commutative semiring $k$, `linearExtendSetYBE k r` solves the linear
Yang-Baxter equation if and only if $r$ solves the set-theoretic Yang-Baxter equation. -/
theorem isLinearYBESolution_linearExtendSetYBE_iff (k : Type*) [CommSemiring k] [Nontrivial k]
    {X : Type*} (r : X × X → X × X) :
    IsLinearYBESolution (linearExtendSetYBE k r) ↔ IsYBESolution r := by
  refine ⟨fun hlin ↦ ?_, isLinearYBESolution_linearExtendSetYBE k⟩
  rw [isYBESolution_iff_forall]; intro x y z; apply basisTriple_injective k
  have h := LinearMap.congr_fun (isLinearYBESolution_iff _ |>.mp hlin) (basisTriple k (x, y, z))
  simpa only [LinearMap.comp_apply, linearYBE12_basisTriple, linearYBE23_basisTriple] using h

/-- For $r : X \times X \to X \times X$ with $r(x, y) = (\lambda_x(y), \tau_y(x))$ and bijective
left maps $\lambda_x$, $r$ is involutive ($r^2 = \mathrm{id}$) if and only if
$\tau_y(x) = \lambda_{\lambda_x(y)}^{-1}(x)$ for all $x, y \in X$. -/
theorem involutive_iff_ybeRight_eq_ybeLeft_symm {X : Type*} {r : X × X → X × X}
    (hx : ∀ x : X, Function.Bijective (ybeLeft r x)) :
    Function.Involutive r ↔
      ∀ x y : X,
        ybeRight r y x = (Equiv.ofBijective (ybeLeft r (ybeLeft r x y)) (hx _)).symm x := by
  constructor
  · intro hinv x y
    have hrr : r (r (x, y)) = (x, y) := hinv (x, y)
    have hfst : ybeLeft r (ybeLeft r x y) (ybeRight r y x) = x := by
      rw [ybe_pair_eq r x y, ybe_pair_eq r (ybeLeft r x y) (ybeRight r y x)] at hrr
      exact (Prod.mk.inj hrr).1
    let e := Equiv.ofBijective (ybeLeft r (ybeLeft r x y)) (hx _)
    exact (e.symm_apply_apply _).symm.trans (congrArg e.symm hfst)
  · intro htau ⟨x, y⟩
    let e₁ := Equiv.ofBijective (ybeLeft r (ybeLeft r x y)) (hx _)
    let e₂ := Equiv.ofBijective (ybeLeft r x) (hx x)
    have hfst : ybeLeft r (ybeLeft r x y) (ybeRight r y x) = x := by
      rw [htau x y]; exact e₁.apply_symm_apply x
    have hsnd : ybeRight r (ybeRight r y x) (ybeLeft r x y) = y := by
      rw [htau (ybeLeft r x y) (ybeRight r y x)]
      have hxeq : Equiv.ofBijective (ybeLeft r (ybeLeft r (ybeLeft r x y) (ybeRight r y x)))
          (hx _) = e₂ := by congr 1; rw [hfst]
      rw [hxeq]; exact e₂.symm_apply_apply y
    rw [ybe_pair_eq r x y, ybe_pair_eq r (ybeLeft r x y) (ybeRight r y x), hfst, hsnd]

/-- Specialized involutivity criterion for a non-degenerate set-theoretic YBE solution $r$. -/
theorem isInvolutiveYBESolution_iff_ybeRight_eq_ybeLeft_symm {X : Type*} {r : X × X → X × X}
    (hr : IsNondegenerateYBESolution r) :
    IsInvolutiveYBESolution r ↔
      ∀ x y : X,
        ybeRight r y x = (Equiv.ofBijective (ybeLeft r (ybeLeft r x y)) (hr.2.1 _)).symm x := by
  rw [isInvolutiveYBESolution_iff, and_iff_right hr.1]
  exact involutive_iff_ybeRight_eq_ybeLeft_symm hr.2.1

/-- Set-theoretic Yang-Baxter map $r(a, b) = (a b + b, c a + a)$ on a Jacobson radical ring $R$,
where $c$ is the unique adjoint inverse of $a \circ b - a = a + b + a b - a$. -/
noncomputable def radicalRingYBE {R : Type*} [NonUnitalRing R] (hR : IsJacobsonRadicalRing R)
    (p : R × R) : R × R :=
  (p.1 * p.2 + p.2, adjointInv hR (p.1 + p.2 + p.1 * p.2 - p.1) * p.1 + p.1)

theorem radicalRingYBE_def {R : Type*} [NonUnitalRing R] (hR : IsJacobsonRadicalRing R) :
    radicalRingYBE hR =
      fun p ↦ (p.1 * p.2 + p.2, adjointInv hR (p.1 + p.2 + p.1 * p.2 - p.1) * p.1 + p.1) := by rfl

@[simp, grind =] theorem radicalRingYBE_apply {R : Type*} [NonUnitalRing R]
    (hR : IsJacobsonRadicalRing R) (a b : R) :
    radicalRingYBE hR (a, b) =
      (a * b + b, adjointInv hR (a + b + a * b - a) * a + a) := by rfl

/-- Uniqueness of the auxiliary element $c = \mathrm{adjointInv}(a \circ b - a)$ satisfying
$(a \circ b - a) \circ c = 0$ in `radicalRingYBE`. -/
theorem existsUnique_radicalRingYBE_adjointInv {R : Type*} [NonUnitalRing R]
    (hR : IsJacobsonRadicalRing R) (a b : R) :
    ∃! c : R, adjointMul (adjointMul a b - a) c = 0 :=
  existsUnique_right_adjointMul_inv hR (adjointMul a b - a)

/-- Equivalence of the ring-product formula $(a b + b, c a + a)$ and the circle-difference formula
$(a \circ b - a, c \circ a - c)$ for `radicalRingYBE`, where
$c = \mathrm{adjointInv}(a \circ b - a)$ satisfies $(a \circ b - a) \circ c = 0$. -/
theorem radicalRingYBE_eq_adjointMul_sub {R : Type*} [NonUnitalRing R]
    (hR : IsJacobsonRadicalRing R) (a b : R) :
    let c := adjointInv hR (adjointMul a b - a)
    adjointMul (adjointMul a b - a) c = 0 ∧
      radicalRingYBE hR (a, b) = (adjointMul a b - a, adjointMul c a - c) := by
  dsimp only
  refine ⟨adjointMul_adjointInv hR (adjointMul a b - a), ?_⟩
  rw [radicalRingYBE_apply, adjointMul_apply a b, adjointMul_apply]
  ext <;> abel

end LinearAndSetYBE

section BracesAndTwoSidedCorrespondence

/-- In any additive commutative group $G$, $a + (b + c) + a = (a + b) + (a + c)$ and
$(a + b) + (a + c) = (b + c) + a + a$, witnessing both brace laws on $(G, +, +)$. -/
theorem add_add_add_self_eq {G : Type*} [AddCommGroup G] (a b c : G) :
    a + (b + c) + a = (a + b) + (a + c) ∧ (a + b) + (a + c) = (b + c) + a + a :=
  ⟨by abel, by abel⟩

/-- Every abelian group $G$ equipped with `TrivialLeftBrace G` $(G, +, +)$ is a two-sided brace. -/
@[instance_reducible]
def trivialLeftBrace_twoSidedBrace (G : Type*) [AddCommGroup G] :
    TwoSidedBrace (TrivialLeftBrace G) := inferInstance

/-- Any left brace $B$ with `[IsMulCommutative B]` is a two-sided brace. -/
@[instance_reducible]
def twoSidedBrace_of_leftBrace_commGroup {B : Type*} [LeftBrace B] [IsMulCommutative B] :
    TwoSidedBrace B := TwoSidedBrace.ofLeftBraceOfCommGroup

/-- Any right brace $B$ with `[IsMulCommutative B]` is a two-sided brace. -/
@[instance_reducible]
def twoSidedBrace_of_rightBrace_commGroup {B : Type*} [RightBrace B] [IsMulCommutative B] :
    TwoSidedBrace B := TwoSidedBrace.ofRightBraceOfCommGroup

/-- Any left brace $B$ with commutative circle multiplication is a two-sided brace. -/
@[instance_reducible]
def twoSidedBrace_of_leftBrace_comm {B : Type*} [LeftBrace B]
    (hcomm : ∀ a b : B, a * b = b * a) : TwoSidedBrace B :=
  TwoSidedBrace.ofLeftBraceOfMulComm hcomm

/-- Any right brace $B$ with commutative circle multiplication is a two-sided brace. -/
@[instance_reducible]
def twoSidedBrace_of_rightBrace_comm {B : Type*} [RightBrace B]
    (hcomm : ∀ a b : B, a * b = b * a) : TwoSidedBrace B :=
  TwoSidedBrace.ofRightBraceOfMulComm hcomm

/-- Canonical bijection between left brace structures on $B$ and right brace structures on the
multiplicative opposite $B^{\mathrm{op}}$. -/
def leftBraceEquivRightBraceMulOpposite (B : Type*) : LeftBrace B ≃ RightBrace Bᵐᵒᵖ :=
  LeftBrace.equivRightBraceMulOpposite B

theorem leftBraceEquivRightBraceMulOpposite_def (B : Type*) :
    leftBraceEquivRightBraceMulOpposite B = LeftBrace.equivRightBraceMulOpposite B := by rfl

@[simp, grind =] theorem leftBraceEquivRightBraceMulOpposite_apply {B : Type*} (L : LeftBrace B) :
    leftBraceEquivRightBraceMulOpposite B L = LeftBrace.toRightBraceMulOpposite L := by rfl

/-- For fixed $(B, +)$ and $(B, \circ)$, the left brace law holds on $B$ if and only if the right
brace law holds on $B^{\mathrm{op}}$. -/
theorem leftBrace_law_iff_mulOpposite (B : Type*) [AddCommGroup B] [Group B] :
    (∀ a b c : B, a * (b + c) + a = a * b + a * c) ↔
      (∀ a b c : Bᵐᵒᵖ, (a + b) * c + c = a * c + b * c) :=
  LeftBrace.mul_add_add_self_iff_mulOpposite B

@[instance_reducible]
private def oppositeGroup {B : Type*} (G : Unit → Group B) : Group B where
  one := @One.one B (G ()).toOne
  mul a b := @HMul.hMul B B B (@instHMul B (G ()).toMul) b a
  inv := @Inv.inv B (G ()).toInv
  mul_assoc a b c := (@mul_assoc B (G ()).toSemigroup c b a).symm
  one_mul := @mul_one B (G ()).toMulOneClass
  mul_one := @one_mul B (G ()).toMulOneClass
  inv_mul_cancel := @mul_inv_cancel B (G ())

/-- Direct bijection $\mathrm{op} : \mathrm{LeftBrace}\,B \simeq \mathrm{RightBrace}\,B$ on the
same carrier $B$ reversing the circle multiplication $a \circ^{\mathrm{op}} b = b \circ a$. -/
def leftBraceEquivRightBraceOp (B : Type*) : LeftBrace B ≃ RightBrace B where
  toFun L :=
    { toAddCommGroup := L.toAddCommGroup
      toGroup := oppositeGroup fun _ ↦ L.toGroup
      add_mul_add_self := fun a b c ↦ L.mul_add_add_self c a b }
  invFun R :=
    { toAddCommGroup := R.toAddCommGroup
      toGroup := oppositeGroup fun _ ↦ R.toGroup
      mul_add_add_self := fun a b c ↦ R.add_mul_add_self b c a }
  left_inv _ := LeftBrace.ext rfl rfl
  right_inv _ := RightBrace.ext rfl rfl

@[simp, grind =] theorem leftBraceEquivRightBraceOp_mul {B : Type*} (L : LeftBrace B) (a b : B) :
    @HMul.hMul B B B (@instHMul B (leftBraceEquivRightBraceOp B L).toMul) a b =
      @HMul.hMul B B B (@instHMul B L.toMul) b a := by rfl

/-- The **ring multiplication** $a * b := a \circ b - a - b$ defined on any additive commutative
group $(B, +)$ equipped with a binary operation $\circ$. -/
def braceRingMul {B : Type*} [AddCommGroup B] [Mul B] (a b : B) : B := a * b - a - b
theorem braceRingMul_def {B : Type*} [AddCommGroup B] [Mul B] :
    braceRingMul (B := B) = fun a b ↦ a * b - a - b := by rfl
@[simp, grind =] theorem braceRingMul_apply {B : Type*} [AddCommGroup B] [Mul B] (a b : B) :
    braceRingMul a b = a * b - a - b := by rfl

/-- On any left brace $B$, `braceRingMul` agrees with `LeftBrace.ringMul`. -/
theorem braceRingMul_eq_leftBrace_ringMul {B : Type*} [LeftBrace B] (a b : B) :
    braceRingMul a b = LeftBrace.ringMul a b := by rw [braceRingMul_apply, LeftBrace.ringMul_apply]

/-- On any right brace $B$, `braceRingMul` agrees with `RightBrace.ringMul`. -/
theorem braceRingMul_eq_rightBrace_ringMul {B : Type*} [RightBrace B] (a b : B) :
    braceRingMul a b = RightBrace.ringMul a b := by
  rw [braceRingMul_apply, RightBrace.ringMul_apply]

/-- Left distributivity of $a * b = a \circ b - a - b$ over $+$ is equivalent to the left brace law
$a \circ (b + c) + a = a \circ b + a \circ c$. -/
theorem braceRingMul_left_distrib_iff {B : Type*} [AddCommGroup B] [Mul B] (a b c : B) :
    braceRingMul a (b + c) = braceRingMul a b + braceRingMul a c ↔
      a * (b + c) + a = a * b + a * c := by
  simp only [braceRingMul_apply]; constructor <;> intro h
  · calc a * (b + c) + a = (a * (b + c) - a - (b + c)) + (2 • a + b + c) := by rw [two_smul]; abel
      _ = (a * b - a - b + (a * c - a - c)) + (2 • a + b + c) := by rw [h]
      _ = a * b + a * c := by rw [two_smul]; abel
  · calc a * (b + c) - a - (b + c) = (a * (b + c) + a) - (2 • a + b + c) := by rw [two_smul]; abel
      _ = (a * b + a * c) - (2 • a + b + c) := by rw [h]
      _ = a * b - a - b + (a * c - a - c) := by rw [two_smul]; abel

/-- Right distributivity of $a * b = a \circ b - a - b$ over $+$ is equivalent to the right brace
law $(a + b) \circ c + c = a \circ c + b \circ c$. -/
theorem braceRingMul_right_distrib_iff {B : Type*} [AddCommGroup B] [Mul B] (a b c : B) :
    braceRingMul (a + b) c = braceRingMul a c + braceRingMul b c ↔
      (a + b) * c + c = a * c + b * c := by
  simp only [braceRingMul_apply]; constructor <;> intro h
  · calc (a + b) * c + c = ((a + b) * c - (a + b) - c) + (a + b + 2 • c) := by rw [two_smul]; abel
      _ = (a * c - a - c + (b * c - b - c)) + (a + b + 2 • c) := by rw [h]
      _ = a * c + b * c := by rw [two_smul]; abel
  · calc (a + b) * c - (a + b) - c = ((a + b) * c + c) - (a + b + 2 • c) := by rw [two_smul]; abel
      _ = (a * c + b * c) - (a + b + 2 • c) := by rw [h]
      _ = a * c - a - c + (b * c - b - c) := by rw [two_smul]; abel

/-- Every Jacobson radical ring $R$ yields a two-sided brace `AdjointBrace R` under the adjoint
circle multiplication. -/
@[instance_reducible]
noncomputable def adjointTwoSidedBrace {R : Type*} [NonUnitalRing R]
    (hR : IsJacobsonRadicalRing R) : TwoSidedBrace (AdjointBrace R) :=
  AdjointBrace.toTwoSidedBrace hR

/-- Every two-sided brace $B$ yields a Jacobson radical ring `RingOfTwoSidedBrace B` under the ring
multiplication `LeftBrace.ringMul`. -/
theorem isJacobsonRadicalRing_ringOfTwoSidedBrace (B : Type*) [TwoSidedBrace B] :
    IsJacobsonRadicalRing (RingOfTwoSidedBrace B) := RingOfTwoSidedBrace.isJacobsonRadicalRing

/-- Recovering the original Jacobson radical ring $R$ from `AdjointBrace R` via
`RingOfTwoSidedBrace`. -/
def ringOfAdjointTwoSidedBraceEquiv (R : Type*) [NonUnitalRing R]
    [Fact (IsJacobsonRadicalRing R)] : RingOfTwoSidedBrace (AdjointBrace R) ≃+* R :=
  PaperLib.NonUnitalRing.ringOfAdjointEquiv R

/-- Recovering the original two-sided brace $B$ (as a left brace) from `RingOfTwoSidedBrace B` via
`AdjointBrace`. -/
def adjointOfRingTwoSidedLeftBraceEquiv (B : Type*) [TwoSidedBrace B] :
    LeftBraceEquiv (AdjointBrace (RingOfTwoSidedBrace B)) B :=
  TwoSidedBrace.adjointOfRingLeftBraceEquiv B

/-- Recovering the original two-sided brace $B$ (as a right brace) from `RingOfTwoSidedBrace B` via
`AdjointBrace`. -/
def adjointOfRingTwoSidedRightBraceEquiv (B : Type*) [TwoSidedBrace B] :
    RightBraceEquiv (AdjointBrace (RingOfTwoSidedBrace B)) B :=
  TwoSidedBrace.adjointOfRingRightBraceEquiv B

end BracesAndTwoSidedCorrespondence

section BraceIdentitiesAndLambdaYBE

/-- In any left brace $B$, $0 \circ a = a$, $a \circ 0 = a$, and $1 = 0$. -/
theorem leftBrace_identities_zero {B : Type*} [LeftBrace B] (a : B) :
    0 * a = a ∧ a * 0 = a ∧ (1 : B) = 0 :=
  ⟨LeftBrace.zero_mul a, LeftBrace.mul_zero a, LeftBrace.one_eq_zero⟩

/-- In any right brace $B$, $0 \circ a = a$, $a \circ 0 = a$, and $1 = 0$. -/
theorem rightBrace_identities_zero {B : Type*} [RightBrace B] (a : B) :
    0 * a = a ∧ a * 0 = a ∧ (1 : B) = 0 :=
  ⟨RightBrace.zero_mul a, RightBrace.mul_zero a, RightBrace.one_eq_zero⟩

/-- In any left brace $B$, $a \circ (-b) = 2 \cdot a - a \circ b$, proved via ring
multiplication. -/
theorem leftBrace_mul_neg {B : Type*} [LeftBrace B] (a b : B) :
    a * (-b) = 2 • a - a * b := by
  have hneg : LeftBrace.ringMul a (-b) = -LeftBrace.ringMul a b := by
    apply eq_neg_of_add_eq_zero_right
    rw [← LeftBrace.ringMul_add_right, add_neg_cancel, LeftBrace.ringMul_apply, LeftBrace.mul_zero,
      sub_self, zero_sub, neg_zero]
  calc
    a * (-b) = a + (-b) + LeftBrace.ringMul a (-b) := LeftBrace.mul_eq_add_add_ringMul a (-b)
    _ = a + (-b) + (-LeftBrace.ringMul a b) := by rw [hneg]
    _ = 2 • a - (a + b + LeftBrace.ringMul a b) := by rw [two_smul]; abel
    _ = 2 • a - a * b := by rw [← LeftBrace.mul_eq_add_add_ringMul a b]

/-- In any right brace $B$, $(-a) \circ b = 2 \cdot b - a \circ b$. -/
theorem rightBrace_neg_mul {B : Type*} [RightBrace B] (a b : B) : (-a) * b = 2 • b - a * b :=
  RightBrace.neg_mul a b

/-- In any left brace $B$, $a \circ (b - c) - a = a \circ b - a \circ c$. -/
theorem leftBrace_mul_sub_sub {B : Type*} [LeftBrace B] (a b c : B) :
    a * (b - c) - a = a * b - a * c := by
  calc
    a * (b - c) - a = (a * (b + (-c)) + a) - 2 • a := by rw [sub_eq_add_neg, two_smul]; abel
    _ = a * b + a * (-c) - 2 • a := by rw [LeftBrace.mul_add_add_self]
    _ = a * b + (2 • a - a * c) - 2 • a := by rw [leftBrace_mul_neg]
    _ = a * b - a * c := by abel

/-- In any right brace $B$, $(a - b) \circ c - c = a \circ c - b \circ c$. -/
theorem rightBrace_sub_mul_sub {B : Type*} [RightBrace B] (a b c : B) :
    (a - b) * c - c = a * c - b * c := RightBrace.sub_mul_sub a b c

/-- Concrete counterexample on `TrivialRightBrace ℤ` showing that $(a - b) \circ c - c \neq
a \circ c + b \circ c$ at $(a, b, c) = (0, 1, 0)$. -/
theorem trivialRightBrace_int_sub_mul_add_ne :
    ((0 : TrivialRightBrace ℤ) - TrivialRightBrace.ofAdd 1) * 0 - 0 ≠
      (0 : TrivialRightBrace ℤ) * 0 + TrivialRightBrace.ofAdd 1 * 0 := by
  intro h; have hval := congrArg TrivialRightBrace.toAdd h; simp at hval

/-- Disproof of the literal sign typo $(a - b) \circ c - c = a \circ c + b \circ c$ across right
braces. -/
theorem not_forall_rightBrace_sub_mul_add_typo :
    ¬ ∀ (B : Type) [RightBrace B] (a b c : B), (a - b) * c - c = a * c + b * c := fun h ↦
  trivialRightBrace_int_sub_mul_add_ne (h (TrivialRightBrace ℤ) 0 (TrivialRightBrace.ofAdd 1) 0)

/-- In any left brace $B$, the lambda map satisfies $\lambda_a(b) = a \circ b - a$. -/
theorem lambda_eq_mul_sub {B : Type*} [LeftBrace B] (a b : B) :
    LeftBrace.lambda a b = a * b - a := by rw [LeftBrace.lambda_apply]; abel

/-- Unbundled form $\lambda_a(b) = a \circ b - a$ for `LeftBrace.lambdaFun`. -/
private lemma lambdaFun_eq_mul_sub {B : Type*} [LeftBrace B] (a b : B) :
    LeftBrace.lambdaFun a b = a * b - a := by rw [LeftBrace.lambdaFun_apply]; abel

/-- The group homomorphism $\lambda : B \to \mathrm{Sym}(B)$ sending $a \in B$ to the permutation
`(LeftBrace.lambdaAddEquiv a).toEquiv` of $B$. -/
def lambdaPermHom (B : Type*) [LeftBrace B] : B →* Equiv.Perm B where
  toFun a := (LeftBrace.lambdaAddEquiv a).toEquiv
  map_one' := by ext b; exact LeftBrace.lambdaFun_one b
  map_mul' a b := by ext c; exact LeftBrace.lambdaFun_mul a b c

theorem lambdaPermHom_def (B : Type*) [LeftBrace B] (a : B) :
    lambdaPermHom B a = (LeftBrace.lambdaAddEquiv a).toEquiv := by rfl

@[simp, grind =] theorem lambdaPermHom_apply {B : Type*} [LeftBrace B] (a b : B) :
    lambdaPermHom B a b = LeftBrace.lambda a b := by rfl

/-- The inverse of the additive automorphism $\lambda_a$ is $\lambda_{a^{-1}}$:
$\lambda_a^{-1}(b) = \lambda_{a^{-1}}(b)$. -/
theorem lambdaAddEquiv_symm_eq_lambda_inv {B : Type*} [LeftBrace B] (a b : B) :
    (LeftBrace.lambdaAddEquiv a).symm b = LeftBrace.lambda a⁻¹ b := by
  rw [LeftBrace.lambdaAddEquiv_symm_apply, LeftBrace.lambda_apply, LeftBrace.lambdaFun_apply]

/-- Set-theoretic Yang-Baxter map $r(a, b) = (\lambda_a(b), \lambda_{\lambda_a(b)}^{-1}(a))$
associated to a left brace $B$. -/
def leftBraceYBE (B : Type*) [LeftBrace B] (p : B × B) : B × B :=
  (LeftBrace.lambda p.1 p.2, (LeftBrace.lambdaAddEquiv (LeftBrace.lambda p.1 p.2)).symm p.1)

theorem leftBraceYBE_def (B : Type*) [LeftBrace B] :
    leftBraceYBE B = fun p ↦ (LeftBrace.lambda p.1 p.2,
      (LeftBrace.lambdaAddEquiv (LeftBrace.lambda p.1 p.2)).symm p.1) := by rfl

@[simp, grind =] theorem leftBraceYBE_apply {B : Type*} [LeftBrace B] (a b : B) :
    leftBraceYBE B (a, b) =
      (LeftBrace.lambda a b, (LeftBrace.lambdaAddEquiv (LeftBrace.lambda a b)).symm a) := by rfl

/-- `leftBraceYBE B` coincides with `LeftBrace.toInvolutiveNondegenerateYBESolution B`. -/
theorem leftBraceYBE_eq_toInvolutiveNondegenerateYBESolution (B : Type*) [LeftBrace B] :
    leftBraceYBE B = LeftBrace.toInvolutiveNondegenerateYBESolution B := by
  funext ⟨a, b⟩
  rw [leftBraceYBE_apply, LeftBrace.toInvolutiveNondegenerateYBESolution_apply,
    lambdaAddEquiv_symm_eq_lambda_inv]

/-- For every left brace $B$, $(B, r)$ with $r = \mathrm{leftBraceYBE}\,B$ is a non-degenerate
set-theoretic solution to the Yang-Baxter equation. -/
theorem isNondegenerateYBESolution_leftBraceYBE (B : Type*) [LeftBrace B] :
    IsNondegenerateYBESolution (leftBraceYBE B) := by
  rw [leftBraceYBE_eq_toInvolutiveNondegenerateYBESolution]
  exact (LeftBrace.toInvolutiveNondegenerateYBESolution B).isNondegenerateYBESolution

/-- For every left brace $B$, $(B, r)$ with $r = \mathrm{leftBraceYBE}\,B$ is an involutive
set-theoretic solution to the Yang-Baxter equation. -/
theorem isInvolutiveYBESolution_leftBraceYBE (B : Type*) [LeftBrace B] :
    IsInvolutiveYBESolution (leftBraceYBE B) := by
  rw [leftBraceYBE_eq_toInvolutiveNondegenerateYBESolution]
  exact (LeftBrace.toInvolutiveNondegenerateYBESolution B).isInvolutiveYBESolution

private theorem solEquiv_radicalRingYBE {R : Type*} [NonUnitalRing R]
    [hR : Fact (IsJacobsonRadicalRing R)] (x y : AdjointBrace R) :
    radicalRingYBE hR.out (AdjointBrace.equiv R x, AdjointBrace.equiv R y) =
      Prod.map (AdjointBrace.equiv R) (AdjointBrace.equiv R)
        (leftBraceYBE (AdjointBrace R) (x, y)) := by
  simp only [AdjointBrace.equiv_apply, leftBraceYBE_apply, lambdaAddEquiv_symm_eq_lambda_inv,
    Prod.map_apply, lambda_eq_mul_sub, AdjointBrace.toRing_sub, AdjointBrace.toRing_mul,
    AdjointBrace.toRing_inv, radicalRingYBE_apply]
  have h1 : x.toRing + y.toRing + x.toRing * y.toRing - x.toRing = x.toRing * y.toRing + y.toRing :=
    by abel
  have h2 : ∀ c : R, c + x.toRing + c * x.toRing - c = c * x.toRing + x.toRing := fun c ↦ by abel
  rw [h2, h1]

private theorem isNondegenerateYBESolution_of_equiv {X Y : Type*} {r : X × X → X × X}
    {s : Y × Y → Y × Y} (e : X ≃ Y) (he : ∀ x₁ x₂ : X, s (e x₁, e x₂) = Prod.map e e (r (x₁, x₂)))
    (hr : IsNondegenerateYBESolution r) : IsNondegenerateYBESolution s := by
  have hm12 : ∀ a b c : X, map12 s (e a, e b, e c) =
      Prod.map e (Prod.map e e) (map12 r (a, b, c)) := fun a b c ↦ by
    simp [map12_apply, he a b]
  have hm23 : ∀ a b c : X, map23 s (e a, e b, e c) =
      Prod.map e (Prod.map e e) (map23 r (a, b, c)) := fun a b c ↦ by
    simp [map23_apply, he b c]; rcases r (b, c) with ⟨_, _⟩; rfl
  have hm12' : ∀ t : X × X × X, map12 s (Prod.map e (Prod.map e e) t) =
      Prod.map e (Prod.map e e) (map12 r t) := fun ⟨a, b, c⟩ ↦ hm12 a b c
  have hm23' : ∀ t : X × X × X, map23 s (Prod.map e (Prod.map e e) t) =
      Prod.map e (Prod.map e e) (map23 r t) := fun ⟨a, b, c⟩ ↦ hm23 a b c
  rw [isNondegenerateYBESolution_iff] at hr ⊢
  refine ⟨(isYBESolution_iff_forall s).mpr fun a b c ↦ ?_, fun a ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective b
    obtain ⟨z, rfl⟩ := e.surjective c
    rw [hm12, hm23', hm12', hm23, hm12', hm23', (isYBESolution_iff_forall r).mp hr.1 x y z]
  · have hf : ybeLeft s a = e ∘ ybeLeft r (e.symm a) ∘ e.symm := by
      ext b
      simpa [ybeLeft_apply] using congrArg Prod.fst (he (e.symm a) (e.symm b))
    rw [hf]; exact e.bijective.comp ((hr.2.1 (e.symm a)).comp e.symm.bijective)
  · have hf : ybeRight s b = e ∘ ybeRight r (e.symm b) ∘ e.symm := by
      ext a
      simpa [ybeRight_apply] using congrArg Prod.snd (he (e.symm a) (e.symm b))
    rw [hf]; exact e.bijective.comp ((hr.2.2 (e.symm b)).comp e.symm.bijective)

private theorem involutive_of_equiv {X Y : Type*} {r : X × X → X × X} {s : Y × Y → Y × Y}
    (e : X ≃ Y) (he : ∀ x₁ x₂ : X, s (e x₁, e x₂) = Prod.map e e (r (x₁, x₂)))
    (hr : ∀ p : X × X, r (r p) = p) : ∀ q : Y × Y, s (s q) = q := by
  rintro ⟨a, b⟩
  obtain ⟨x, rfl⟩ := e.surjective a
  obtain ⟨y, rfl⟩ := e.surjective b
  have he' : ∀ p : X × X, s (Prod.map e e p) = Prod.map e e (r p) := fun ⟨u, v⟩ ↦ he u v
  change s (s (Prod.map e e (x, y))) = Prod.map e e (x, y)
  rw [he', he', hr]

/-- Every Jacobson radical ring $(R, +, \cdot)$ yields a non-degenerate set-theoretic solution
`radicalRingYBE hR` to the Yang-Baxter equation, deduced as a special case of `leftBraceYBE` on
`AdjointBrace R`. -/
theorem isNondegenerateYBESolution_radicalRingYBE {R : Type*} [NonUnitalRing R]
    (hR : IsJacobsonRadicalRing R) : IsNondegenerateYBESolution (radicalRingYBE hR) := by
  let _ : Fact (IsJacobsonRadicalRing R) := ⟨hR⟩
  exact isNondegenerateYBESolution_of_equiv (AdjointBrace.equiv R) solEquiv_radicalRingYBE
    (isNondegenerateYBESolution_leftBraceYBE (AdjointBrace R))

/-- Every Jacobson radical ring $(R, +, \cdot)$ yields an involutive set-theoretic solution
`radicalRingYBE hR` to the Yang-Baxter equation, deduced from `leftBraceYBE` on `AdjointBrace R`. -/
theorem isInvolutiveYBESolution_radicalRingYBE {R : Type*} [NonUnitalRing R]
    (hR : IsJacobsonRadicalRing R) : IsInvolutiveYBESolution (radicalRingYBE hR) := by
  let _ : Fact (IsJacobsonRadicalRing R) := ⟨hR⟩
  have hinv := (isInvolutiveYBESolution_iff _).mp
    (isInvolutiveYBESolution_leftBraceYBE (AdjointBrace R))
  exact (isInvolutiveYBESolution_iff _).mpr ⟨(isNondegenerateYBESolution_radicalRingYBE hR).1,
    involutive_of_equiv (AdjointBrace.equiv R) solEquiv_radicalRingYBE hinv.2⟩

end BraceIdentitiesAndLambdaYBE

end Papers.arxiv_2106_05149
