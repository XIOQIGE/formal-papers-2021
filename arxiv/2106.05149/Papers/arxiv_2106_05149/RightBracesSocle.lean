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

public import PaperLib.Algebra.YangBaxter.LinearCycleSet
public import PaperLib.Algebra.YangBaxter.SocleSeries

/-!
# Linear Cycle Sets, Right Braces, and the Socle Series

Formalization of Sections 3.4 ("Linear Cycle Sets are Right Braces") and 3.5 ("Socle Series of a
Brace") of Bhandari, Córdoba Esteve, Henderson, and Warrander, *On the extraordinary construction
of cycle sets by Wolfgang Rump* (`arXiv:2106.05149v1`, `main.tex`,
lines 997–1263) on canonical `PaperLib` carriers (`YangBaxter.LinearCycleSet`,
`YangBaxter.RightBrace`, `YangBaxter.RightBrace.IsRightIdeal`, `YangBaxter.RightBrace.IsIdeal`,
`YangBaxter.RightBrace.Module`, `YangBaxter.RightBrace.socle`, `YangBaxter.RightBrace.socleSeries`,
and `YangBaxter.CycleSet.Ret`). All declarations sit inside `namespace Papers.arxiv_2106_05149`
and are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_05149.lcsAdjointMul`,
  `Papers.arxiv_2106_05149.isLinearCycleSet_iff_invDot`: adjoint multiplication and inverse-action
  characterization of linear cycle sets.
- `Papers.arxiv_2106_05149.toRightBrace_mul_eq_lcsAdjointMul`,
  `Papers.arxiv_2106_05149.toRightBrace_inv_eq_neg_sq`,
  `Papers.arxiv_2106_05149.linearCycleSetEquivRightBrace`,
  `Papers.arxiv_2106_05149.linearCycleSetHomEquivRightBraceHom`,
  `Papers.arxiv_2106_05149.linearCycleSetEquivEquivRightBraceEquiv`: bijection between linear
  cycle sets and right braces.
- `Papers.arxiv_2106_05149.isRightBrace_circle_iff_paper`,
  `Papers.arxiv_2106_05149.isLeftBrace_circle_iff_paper`,
  `Papers.arxiv_2106_05149.not_forall_leftBrace_ringMul_prop_3_5_1_literal`,
  `Papers.arxiv_2106_05149.not_forall_rightBrace_ringMul_prop_3_5_1_bracketed`: repaired ring-mul
  characterizations and disproofs of the literal Proposition 3.5.1 left/right swap.
- `Papers.arxiv_2106_05149.SubRightBrace`, `Papers.arxiv_2106_05149.IsSubRightBrace`,
  `Papers.arxiv_2106_05149.IsRingMulIdeal`,
  `Papers.arxiv_2106_05149.isRingMulIdeal_coe_iff_isIdeal`,
  `Papers.arxiv_2106_05149.isRingMulIdeal_iff_exists_isIdeal`: sub-right-braces and ring-mul
  ideals vs `YangBaxter.RightBrace.IsIdeal`.
- `Papers.arxiv_2106_05149.existsUnique_rightIdeal_ringMul_add`,
  `Papers.arxiv_2106_05149.ringMul_add_sub_mem_of_isIdeal`,
  `Papers.arxiv_2106_05149.ringMul_sub_ringMul_mem_of_isIdeal`: factor brace well-definedness.
- `Papers.arxiv_2106_05149.mem_socle_iff_ringMul_add_paper`,
  `Papers.arxiv_2106_05149.ringMul_mem_socle_of_mem_socle`,
  `Papers.arxiv_2106_05149.retCycleSetEquivQuotientSocle_paper`,
  `Papers.arxiv_2106_05149.linearCycleSetRet`,
  `Papers.arxiv_2106_05149.retMkLinearCycleSetHom`: socle characterization, retraction
  isomorphism, and linear cycle set structure on the retraction.

## Source correspondence (`main.tex`, lines 997–1263)

- Def 3.4.1 (lines 1001–1006): `lcsAdjointMul`, `lcsAdjointMul_def`, `lcsAdjointMul_apply`.
- Prop 3.4.2 (lines 1010–1032): `isLinearCycleSet_iff_sigma_symm_paper`,
  `isLinearCycleSet_iff_invDot`.
- Thm 3.4.3 (lines 1036–1072): `lcsAdjointMul_zero_left`, `lcsAdjointMul_zero_right`,
  `lcsAdjointMul_neg_sq_mul`, `lcsAdjointMul_mul_neg_sq`, `lcsAdjointMul_assoc`,
  `lcsToRightBrace`, `toRightBrace_mul_eq_lcsAdjointMul`, `toRightBrace_inv_eq_neg_sq`.
- Thm 3.4.4 (lines 1076–1093): `rightBraceToLinearCycleSet_sigma_apply`,
  `rightBraceToLinearCycleSet_sigma_symm_eq_lambdaOp`, `linearCycleSetEquivRightBrace`,
  `linearCycleSetHomEquivRightBraceHom`, `linearCycleSetEquivEquivRightBraceEquiv`.
- Prop 3.5.1 (lines 1099–1124): `isRightBrace_circle_iff_paper`, `isLeftBrace_circle_iff_paper`,
  `not_forall_leftBrace_ringMul_prop_3_5_1_literal`,
  `not_forall_rightBrace_ringMul_prop_3_5_1_bracketed`.
- Def 3.5.2 & eq. (3.27) (lines 1128–1139): `SubRightBrace`, `IsSubRightBrace`,
  `IsRingMulIdeal`, `isRingMulIdeal_coe_iff_isIdeal`, `isRingMulIdeal_iff_exists_isIdeal`,
  `sigma_symm_eq_ringMul_add`.
- Def 3.5.3 & lines 1150–1182: `rightBraceModuleEquivAddAutHom`,
  `existsUnique_rightIdeal_ringMul_add`, `ringMul_add_sub_mem_of_isIdeal`,
  `ringMul_sub_ringMul_mem_of_isIdeal`.
- Defs 3.5.4–3.5.5 (lines 1156–1168): `socleSeries_zero_eq_bot`, `mem_socleSeries_succ_iff_paper`,
  `mem_socle_iff_ringMul_paper`, `quotientRightBrace`, `quotientMkRightBraceHom`.
- Prop 3.5.6 & line 1222 (lines 1184–1222): `mem_socle_iff_ringMul_add_paper`,
  `ringMul_mem_socle_of_mem_socle`.
- Prop 3.5.7 & line 1262 (lines 1223–1262): `isRingMulIdeal_socleSeries`,
  `retractSetoid_iff_quotientMk_eq`, `retEquivQuotientSocle_paper`,
  `retCycleSetEquivQuotientSocle_paper`, `linearCycleSetRet`, `retMkLinearCycleSetHom`,
  `retMkLinearCycleSetHom_surjective`.

## Formalization notes

- Prop 3.5.1 (lines 1100–1104) states eqs. (3.25) and (3.26) with right-brace conditions as the
  unbracketed text and places only the single bracketed equation $[a(b+c) = ab + ac]$ beside
  $(a+b)c = ac + bc$, omitting both the swapped bijection condition $[x \mapsto ax + x]$ (which
  it flips inside the square brackets) and the left-brace associativity equation
  $(a + b + ab)c = ac + bc + a(bc)$. On `YangBaxter.Dihedral6LeftBrace`, `LeftBrace.ringMul`
  fails both unbracketed right-brace equations `(a + b) * c = a * c + b * c` and
  `a * (b + c + b * c) = a * b + a * c + (a * b) * c` at `((0, 1), (0, 1), (1, 0))`
  (`not_forall_leftBrace_ringMul_prop_3_5_1_literal`), while on
  `YangBaxter.Dihedral6LeftBraceᵐᵒᵖ`, `RightBrace.ringMul` fails the bracketed left-distributivity
  equation `a * (b + c) = a * b + a * c` at `((1, 0), (0, 1), (0, 1))`
  (`not_forall_rightBrace_ringMul_prop_3_5_1_bracketed`). The sharp separate characterizations for
  right and left braces are given in `isRightBrace_circle_iff_paper` and
  `isLeftBrace_circle_iff_paper`.
-/

public section

namespace Papers.arxiv_2106_05149

open YangBaxter

section LinearCycleSetsAreRightBraces

/-- Adjoint multiplication $a \circ b := \sigma_b^{-1}(a) + b$ on a linear cycle set $A$. -/
def lcsAdjointMul {A : Type*} [LinearCycleSet A] (a b : A) : A :=
  (LinearCycleSet.sigma b).symm a + b

/-- Definitional equality for `lcsAdjointMul`. -/
theorem lcsAdjointMul_def {A : Type*} [LinearCycleSet A] :
    (lcsAdjointMul : A → A → A) = fun a b ↦ (LinearCycleSet.sigma b).symm a + b := by rfl

@[simp, grind =] theorem lcsAdjointMul_apply {A : Type*} [LinearCycleSet A] (a b : A) :
    lcsAdjointMul a b = (LinearCycleSet.sigma b).symm a + b := by rfl

/-- Equivalent inverse-action formulation of `LinearCycleSet` axioms on `σ : A → Equiv.Perm A`.
-/
theorem isLinearCycleSet_iff_sigma_symm_paper {A : Type*} [AddCommGroup A]
    (σ : A → Equiv.Perm A) :
    ((∀ a b c : A, σ a (b + c) = σ a b + σ a c) ∧
      (∀ a b c : A, σ (a + b) c = σ (σ a b) (σ a c))) ↔
      ((∀ a b c : A, (σ c).symm (a + b) = (σ c).symm a + (σ c).symm b) ∧
        (∀ a b c : A, (σ c).symm ((σ b).symm a) = (σ ((σ c).symm b + c)).symm a)) :=
  LinearCycleSet.isLinearCycleSet_iff_sigma_symm σ

/-- Inverse-action formulation for a raw binary operation `dot : A → A → A` whose left
translations `dot a` are bijective, writing $a^b := \sigma_b^{-1}(a)$ and $a \circ b := a^b + b$.
-/
theorem isLinearCycleSet_iff_invDot {A : Type*} [AddCommGroup A] (dot : A → A → A)
    (hbij : ∀ a : A, Function.Bijective (dot a)) :
    let invDot : A → A → A := fun a b ↦ (Equiv.ofBijective (dot b) (hbij b)).symm a
    let circ : A → A → A := fun a b ↦ invDot a b + b
    ((∀ a b c : A, dot a (b + c) = dot a b + dot a c) ∧
      (∀ a b c : A, dot (a + b) c = dot (dot a b) (dot a c))) ↔
      ((∀ a b c : A, invDot (a + b) c = invDot a c + invDot b c) ∧
        (∀ a b c : A, invDot (invDot a b) c = invDot a (circ b c))) := by
  let σ : A → Equiv.Perm A := fun a ↦ Equiv.ofBijective (dot a) (hbij a)
  exact LinearCycleSet.isLinearCycleSet_iff_sigma_symm σ

/-- Left neutral identity $0 \circ a = a$ for `lcsAdjointMul`. -/
theorem lcsAdjointMul_zero_left {A : Type*} [LinearCycleSet A] (a : A) :
    lcsAdjointMul 0 a = a := by
  rw [lcsAdjointMul_apply, LinearCycleSet.sigma_symm_zero_right, zero_add]

/-- Right neutral identity $a \circ 0 = a$ for `lcsAdjointMul`. -/
theorem lcsAdjointMul_zero_right {A : Type*} [LinearCycleSet A] (a : A) :
    lcsAdjointMul a 0 = a := by
  rw [lcsAdjointMul_apply, LinearCycleSet.sigma_symm_zero_left, add_zero]

/-- Left inverse formula $(-\sigma_a(a)) \circ a = 0$ (where $-\sigma_a(a) = \sigma_a(-a)$). -/
theorem lcsAdjointMul_neg_sq_mul {A : Type*} [LinearCycleSet A] (a : A) :
    lcsAdjointMul (-LinearCycleSet.sigma a a) a = 0 := by
  rw [lcsAdjointMul_apply, ← LinearCycleSet.sigma_neg_right, Equiv.symm_apply_apply,
    neg_add_cancel]

/-- Right inverse formula $a \circ (-\sigma_a(a)) = 0$. -/
theorem lcsAdjointMul_mul_neg_sq {A : Type*} [LinearCycleSet A] (a : A) :
    lcsAdjointMul a (-LinearCycleSet.sigma a a) = 0 := by
  have h1 : (LinearCycleSet.sigma (-LinearCycleSet.sigma a a)).symm a =
      LinearCycleSet.sigma a a := by
    have ha := (LinearCycleSet.sigma_symm_sigma_symm a (-LinearCycleSet.sigma a a) a).symm
    have hzero : (LinearCycleSet.sigma a).symm (-LinearCycleSet.sigma a a) + a = 0 := by
      rw [← LinearCycleSet.sigma_neg_right, Equiv.symm_apply_apply, neg_add_cancel]
    rw [hzero, LinearCycleSet.sigma_symm_zero_left] at ha
    have h2 := congrArg (LinearCycleSet.sigma a) ha.symm
    rwa [Equiv.apply_symm_apply] at h2
  rw [lcsAdjointMul_apply, h1, add_neg_cancel]

/-- Associativity $(a \circ b) \circ c = a \circ (b \circ c)$ for `lcsAdjointMul`. -/
theorem lcsAdjointMul_assoc {A : Type*} [LinearCycleSet A] (a b c : A) :
    lcsAdjointMul (lcsAdjointMul a b) c = lcsAdjointMul a (lcsAdjointMul b c) := by
  simp only [lcsAdjointMul_apply, LinearCycleSet.sigma_symm_add,
    LinearCycleSet.sigma_symm_sigma_symm, add_assoc]

/-- The right brace structure `LinearCycleSet.toRightBrace` on a linear cycle set $A$. -/
@[instance_reducible]
def lcsToRightBrace {A : Type*} (L : LinearCycleSet A) : RightBrace A := L.toRightBrace

/-- Circle multiplication in `L.toRightBrace` coincides with `lcsAdjointMul`. -/
@[simp, grind =] theorem toRightBrace_mul_eq_lcsAdjointMul {A : Type*} (L : LinearCycleSet A)
    (a b : A) :
    @HMul.hMul A A A (@instHMul A L.toRightBrace.toMul) a b =
      @lcsAdjointMul A L a b := by
  rw [LinearCycleSet.toRightBrace_mul, lcsAdjointMul_apply]

/-- Multiplicative inverse in `L.toRightBrace` equals $\sigma_a(-a) = -\sigma_a(a)$. -/
@[grind =] theorem toRightBrace_inv_eq_neg_sq {A : Type*} (L : LinearCycleSet A) (a : A) :
    @Inv.inv A L.toRightBrace.toInv a = -(L.sigma a a) := by
  let _ : LinearCycleSet A := L
  rw [LinearCycleSet.toRightBrace_inv, LinearCycleSet.sigma_neg_right]

/-- In `RightBrace.toLinearCycleSet`, left translation is $(\lambda^{\mathrm{op}}_a)^{-1}$. -/
@[simp, grind =] theorem rightBraceToLinearCycleSet_sigma_apply {A : Type*} (R : RightBrace A)
    (a b : A) :
    @LinearCycleSet.sigma A R.toLinearCycleSet a b = (R.lambdaOpAddEquiv a).symm b := by rfl

/-- In `RightBrace.toLinearCycleSet`, inverse left translation is
$\lambda^{\mathrm{op}}_a(b) = b \circ a - a$. -/
theorem rightBraceToLinearCycleSet_sigma_symm_eq_lambdaOp {A : Type*}
    (R : RightBrace A) (a b : A) :
    (@LinearCycleSet.sigma A R.toLinearCycleSet b).symm a =
      @RightBrace.lambdaOp A R (MulOpposite.op b) a := by
  rw [RightBrace.toLinearCycleSet_sigma_symm_apply]; rfl

/-- Bijection between linear cycle set structures and right brace structures on a fixed abelian
group $(A, +)$. -/
def linearCycleSetEquivRightBrace (A : Type*) [AddCommGroup A] :
    {L : LinearCycleSet A // L.toAddCommGroup = ‹AddCommGroup A›} ≃
      {R : RightBrace A // R.toAddCommGroup = ‹AddCommGroup A›} :=
  (RightBrace.equivLinearCycleSet A).symm

theorem linearCycleSetEquivRightBrace_def (A : Type*) [AddCommGroup A] :
    linearCycleSetEquivRightBrace A = (RightBrace.equivLinearCycleSet A).symm := by rfl

@[simp, grind =] theorem linearCycleSetEquivRightBrace_apply {A : Type*} [AddCommGroup A]
    (L : {L : LinearCycleSet A // L.toAddCommGroup = ‹AddCommGroup A›}) :
    linearCycleSetEquivRightBrace A L = ⟨L.1.toRightBrace, L.2⟩ := by rfl

@[simp, grind =] theorem linearCycleSetEquivRightBrace_symm_apply {A : Type*} [AddCommGroup A]
    (R : {R : RightBrace A // R.toAddCommGroup = ‹AddCommGroup A›}) :
    (linearCycleSetEquivRightBrace A).symm R = ⟨R.1.toLinearCycleSet, R.2⟩ := by rfl

/-- Equivalence between `LinearCycleSetHom` and `RightBraceHom` across `toRightBrace`. -/
def linearCycleSetHomEquivRightBraceHom {A B : Type*} [L₁ : LinearCycleSet A]
    [L₂ : LinearCycleSet B] :
    LinearCycleSetHom A B ≃ @RightBraceHom A B L₁.toRightBrace L₂.toRightBrace :=
  LinearCycleSetHom.equivRightBraceHom

@[simp, grind =] theorem linearCycleSetHomEquivRightBraceHom_apply {A B : Type*}
    [L₁ : LinearCycleSet A] [L₂ : LinearCycleSet B] (f : LinearCycleSetHom A B) :
    linearCycleSetHomEquivRightBraceHom f = f.toRightBraceHom := by rfl

/-- Equivalence between `LinearCycleSetEquiv` and `RightBraceEquiv` across `toRightBrace`. -/
def linearCycleSetEquivEquivRightBraceEquiv {A B : Type*} [L₁ : LinearCycleSet A]
    [L₂ : LinearCycleSet B] :
    LinearCycleSetEquiv A B ≃ @RightBraceEquiv A B L₁.toRightBrace L₂.toRightBrace :=
  LinearCycleSetEquiv.equivRightBraceEquiv

@[simp, grind =] theorem linearCycleSetEquivEquivRightBraceEquiv_apply {A B : Type*}
    [L₁ : LinearCycleSet A] [L₂ : LinearCycleSet B] (e : LinearCycleSetEquiv A B) :
    linearCycleSetEquivEquivRightBraceEquiv e = e.toRightBraceEquiv := by rfl

end LinearCycleSetsAreRightBraces

section SocleSeriesOfABrace

/-- Ring-multiplication characterization of right braces: $a \circ b = a + b + ab$ gives a right
brace iff $x \mapsto xa + x$ is bijective, $(a + b)c = ac + bc$, and
$a(b + c + bc) = ab + ac + (ab)c$. -/
theorem isRightBrace_circle_iff_paper {B : Type*} [AddCommGroup B] (ring : B → B → B) :
    RightBrace.IsRightBraceCircle ring ↔
      (∀ a : B, Function.Bijective (fun x : B ↦ ring x a + x)) ∧
      (∀ a b c : B, ring (a + b) c = ring a c + ring b c) ∧
      (∀ a b c : B, ring a (b + c + ring b c) = ring a b + ring a c + ring (ring a b) c) :=
  RightBrace.isRightBrace_circle_iff ring

/-- Ring-multiplication characterization of left braces: $a \circ b = a + b + ab$ gives a left
brace iff $x \mapsto ax + x$ is bijective, $a(b + c) = ab + ac$, and
$(a + b + ab)c = ac + bc + a(bc)$. -/
theorem isLeftBrace_circle_iff_paper {B : Type*} [AddCommGroup B] (ring : B → B → B) :
    LeftBrace.IsLeftBraceCircle ring ↔
      (∀ a : B, Function.Bijective (fun x : B ↦ ring a x + x)) ∧
      (∀ a b c : B, ring a (b + c) = ring a b + ring a c) ∧
      (∀ a b c : B, ring (a + b + ring a b) c = ring a c + ring b c + ring a (ring b c)) :=
  LeftBrace.isLeftBrace_circle_iff ring

/-- Disproof of the literal right-brace equations on the left brace `Dihedral6LeftBrace`: both
$(a + b) * c = a * c + b * c$ and $a * (b + c + b * c) = a * b + a * c + (a * b) * c$ fail for
`LeftBrace.ringMul` at $((0, 1), (0, 1), (1, 0))$. -/
theorem not_forall_leftBrace_ringMul_prop_3_5_1_literal :
    (¬ ∀ a b c : Dihedral6LeftBrace,
        LeftBrace.ringMul (a + b) c = LeftBrace.ringMul a c + LeftBrace.ringMul b c) ∧
      (¬ ∀ a b c : Dihedral6LeftBrace,
        LeftBrace.ringMul a (b + c + LeftBrace.ringMul b c) =
          LeftBrace.ringMul a b + LeftBrace.ringMul a c +
            LeftBrace.ringMul (LeftBrace.ringMul a b) c) :=
  ⟨Dihedral6LeftBrace.not_ringMul_add_left, Dihedral6LeftBrace.not_ringMul_circle_right⟩

/-- Disproof of the left-brace distributivity equation on the right brace
`Dihedral6LeftBraceᵐᵒᵖ`: `RightBrace.ringMul` fails $a * (b + c) = a * b + a * c$ at
$((1, 0), (0, 1), (0, 1))$. -/
theorem not_forall_rightBrace_ringMul_prop_3_5_1_bracketed :
    ¬ ∀ a b c : Dihedral6LeftBraceᵐᵒᵖ,
      RightBrace.ringMul a (b + c) = RightBrace.ringMul a b + RightBrace.ringMul a c := by
  intro h
  have h0 := congrArg (fun x : Dihedral6LeftBraceᵐᵒᵖ ↦ x.unop.fst)
    (h (MulOpposite.op (Dihedral6LeftBrace.mk 1 0))
      (MulOpposite.op (Dihedral6LeftBrace.mk 0 1))
      (MulOpposite.op (Dihedral6LeftBrace.mk 0 1)))
  revert h0; decide

/-- A **sub-right-brace** of a right brace $A$ is a subset forming both an additive subgroup of
$(A, +)$ and a multiplicative subgroup of $(A, \circ)$. -/
structure SubRightBrace (A : Type*) [RightBrace A] where
  /-- Underlying subset of $A$. -/
  carrier : Set A
  /-- Membership of $0 \in A$. -/
  zero_mem' : (0 : A) ∈ carrier
  /-- Closure under addition. -/
  add_mem' : ∀ {a b : A}, a ∈ carrier → b ∈ carrier → a + b ∈ carrier
  /-- Closure under additive negation. -/
  neg_mem' : ∀ {a : A}, a ∈ carrier → -a ∈ carrier
  /-- Closure under circle multiplication. -/
  mul_mem' : ∀ {a b : A}, a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  /-- Closure under circle inversion. -/
  inv_mem' : ∀ {a : A}, a ∈ carrier → a⁻¹ ∈ carrier

namespace SubRightBrace

variable {A : Type*} [RightBrace A]

instance instSetLike : SetLike (SubRightBrace A) A where
  coe S := S.carrier
  coe_injective S T h := by cases S; cases T; congr

@[ext] theorem ext {S T : SubRightBrace A} (h : ∀ x : A, x ∈ S ↔ x ∈ T) : S = T :=
  SetLike.ext h

/-- Underlying additive subgroup of a `SubRightBrace`. -/
@[expose]
def toAddSubgroup (S : SubRightBrace A) : AddSubgroup A where
  carrier := S.carrier
  zero_mem' := S.zero_mem'
  add_mem' := S.add_mem'
  neg_mem' := S.neg_mem'

/-- Underlying multiplicative subgroup of a `SubRightBrace`. -/
@[expose]
def toSubgroup (S : SubRightBrace A) : Subgroup A where
  carrier := S.carrier
  one_mem' := by rw [RightBrace.one_eq_zero]; exact S.zero_mem'
  mul_mem' := S.mul_mem'
  inv_mem' := S.inv_mem'

instance instAddCommGroup (S : SubRightBrace A) : AddCommGroup S :=
  S.toAddSubgroup.toAddCommGroup

instance instGroup (S : SubRightBrace A) : Group S :=
  S.toSubgroup.toGroup

/-- Every `SubRightBrace A` inherits a `RightBrace` structure on its subtype. -/
instance instRightBrace (S : SubRightBrace A) : RightBrace S where
  add_mul_add_self a b c := Subtype.ext (RightBrace.add_mul_add_self a.1 b.1 c.1)

@[simp, grind =] theorem coe_add (S : SubRightBrace A) (x y : S) :
    ((x + y : S) : A) = x.1 + y.1 := by rfl

@[simp, grind =] theorem coe_mul (S : SubRightBrace A) (x y : S) :
    ((x * y : S) : A) = x.1 * y.1 := by rfl

end SubRightBrace

/-- Predicate that a subset $B \subseteq A$ of a right brace $A$ is simultaneously the carrier of
an additive subgroup of $(A, +)$ and a multiplicative subgroup of $(A, \circ)$. -/
def IsSubRightBrace {A : Type*} [RightBrace A] (B : Set A) : Prop :=
  (∃ Hplus : AddSubgroup A, (Hplus : Set A) = B) ∧
    (∃ Hcirc : Subgroup A, (Hcirc : Set A) = B)

theorem isSubRightBrace_def {A : Type*} [RightBrace A] (B : Set A) :
    IsSubRightBrace B =
      ((∃ Hplus : AddSubgroup A, (Hplus : Set A) = B) ∧
        (∃ Hcirc : Subgroup A, (Hcirc : Set A) = B)) := by rfl

@[simp, grind =] theorem isSubRightBrace_iff {A : Type*} [RightBrace A] (B : Set A) :
    IsSubRightBrace B ↔
      (∃ Hplus : AddSubgroup A, (Hplus : Set A) = B) ∧
        (∃ Hcirc : Subgroup A, (Hcirc : Set A) = B) := Iff.rfl

/-- Every `SubRightBrace` satisfies `IsSubRightBrace` on its carrier set. -/
theorem SubRightBrace.isSubRightBrace {A : Type*} [RightBrace A] (S : SubRightBrace A) :
    IsSubRightBrace (S : Set A) :=
  ⟨⟨S.toAddSubgroup, rfl⟩, ⟨S.toSubgroup, rfl⟩⟩

/-- Predicate that a subset $I \subseteq A$ is an ideal of a right brace $A$: a sub-right-brace
closed under two-sided ring multiplication $a * x$ and $x * a$. -/
def IsRingMulIdeal {A : Type*} [RightBrace A] (I : Set A) : Prop :=
  IsSubRightBrace I ∧ ∀ a : A, ∀ x ∈ I, RightBrace.ringMul a x ∈ I ∧ RightBrace.ringMul x a ∈ I

theorem isRingMulIdeal_def {A : Type*} [RightBrace A] (I : Set A) :
    IsRingMulIdeal I =
      (IsSubRightBrace I ∧
        ∀ a : A, ∀ x ∈ I, RightBrace.ringMul a x ∈ I ∧ RightBrace.ringMul x a ∈ I) := by rfl

@[simp, grind =] theorem isRingMulIdeal_iff {A : Type*} [RightBrace A] (I : Set A) :
    IsRingMulIdeal I ↔
      IsSubRightBrace I ∧
        ∀ a : A, ∀ x ∈ I, RightBrace.ringMul a x ∈ I ∧ RightBrace.ringMul x a ∈ I := Iff.rfl

/-- For a subgroup $I \le (A, \circ)$, `IsRingMulIdeal (I : Set A)` holds if and only if
`RightBrace.IsIdeal I`. -/
theorem isRingMulIdeal_coe_iff_isIdeal {A : Type*} [RightBrace A] (I : Subgroup A) :
    IsRingMulIdeal (I : Set A) ↔ RightBrace.IsIdeal I := by
  constructor
  · rintro ⟨⟨⟨Hplus, hHplus⟩, _⟩, hmul⟩
    have hlam : ∀ a : A, ∀ x ∈ I, RightBrace.lambdaOp (MulOpposite.op a) x ∈ I := by
      intro a x hx
      have hx' : x ∈ Hplus := SetLike.mem_coe.mp (hHplus.symm ▸ hx)
      have hsub : RightBrace.ringMul x a ∈ Hplus := SetLike.mem_coe.mp (hHplus ▸ (hmul a x hx).2)
      have heq : RightBrace.lambdaOp (MulOpposite.op a) x = RightBrace.ringMul x a + x := by
        rw [← RightBrace.lambdaOp_sub_self_eq_ringMul, sub_add_cancel]
      rw [heq]; exact SetLike.mem_coe.mp (hHplus ▸ Hplus.add_mem hsub hx')
    have hR : RightBrace.IsRightIdeal I := ⟨fun a {_} hx ↦ hlam a _ hx⟩
    have hN : I.Normal := (RightBrace.IsRightIdeal.normal_iff_ringMul_mem I).mpr
      fun a u hu ↦ (hmul a u hu).1
    exact @RightBrace.IsIdeal.of_normal A _ I hR hN
  · intro hI
    refine ⟨⟨⟨RightBrace.IsRightIdeal.toAddSubgroup I, rfl⟩, ⟨I, rfl⟩⟩, fun a x hx ↦ ?_⟩
    exact ⟨RightBrace.IsIdeal.ringMul_mem_left a hx, RightBrace.IsRightIdeal.ringMul_mem hx a⟩

/-- A subset $s \subseteq A$ satisfies `IsRingMulIdeal s` if and only if it is the underlying set
of an ideal `I : Subgroup A` satisfying `RightBrace.IsIdeal I`. -/
theorem isRingMulIdeal_iff_exists_isIdeal {A : Type*} [RightBrace A] (s : Set A) :
    IsRingMulIdeal s ↔ ∃ I : Subgroup A, RightBrace.IsIdeal I ∧ (I : Set A) = s := by
  constructor
  · intro hs
    obtain ⟨_, ⟨I, hI⟩⟩ := hs.1
    refine ⟨I, (isRingMulIdeal_coe_iff_isIdeal I).mp ?_, hI⟩
    rwa [hI]
  · rintro ⟨I, hI, rfl⟩
    exact (isRingMulIdeal_coe_iff_isIdeal I).mpr hI

/-- In the linear cycle set associated to a right brace $A$, $a^b = a * b + a$. -/
theorem sigma_symm_eq_ringMul_add {A : Type*} (R : RightBrace A) (a b : A) :
    (@LinearCycleSet.sigma A R.toLinearCycleSet b).symm a =
      @RightBrace.ringMul A R a b + a := by
  let _ : RightBrace A := R
  rw [rightBraceToLinearCycleSet_sigma_symm_eq_lambdaOp, RightBrace.lambdaOp_op_apply,
    RightBrace.ringMul_apply]
  abel

/-- Canonical bijection between right brace module structures on $M$ and group homomorphisms
$A^{\mathrm{op}} \to^* \mathrm{Multiplicative}(\mathrm{AddAut}\,M)$ via
$(x, a) \mapsto \mathrm{ringMul\text{-}act}(x, a) + x$. -/
def rightBraceModuleEquivAddAutHom (A M : Type*) [RightBrace A] [AddCommGroup M] :
    RightBrace.Module A M ≃ (Aᵐᵒᵖ →* Multiplicative (AddAut M)) :=
  RightBrace.Module.equivAddAutHom A M

@[simp, grind =] theorem rightBraceModuleEquivAddAutHom_apply {A M : Type*} [RightBrace A]
    [AddCommGroup M] (m : RightBrace.Module A M) (a : A) (x : M) :
    (rightBraceModuleEquivAddAutHom A M m (MulOpposite.op a)).toAdd x =
      @RightBrace.Module.act A M _ _ m x a + x :=
  RightBrace.Module.equivAddAutHom_apply A M m a x

/-- For any right ideal $I$ of $A$, $x \in I$, and $c \in A$, there exists a unique $y \in I$ such
that $y * c + y = x$ (namely $y = \sigma_c(x) = (\lambda^{\mathrm{op}}_c)^{-1}(x)$). -/
theorem existsUnique_rightIdeal_ringMul_add {A : Type*} [RightBrace A] (I : Subgroup A)
    [RightBrace.IsRightIdeal I] {x : A} (hx : x ∈ I) (c : A) :
    ∃! y : A, y ∈ I ∧ RightBrace.ringMul y c + y = x := by
  let e := RightBrace.Module.actAddEquiv (A := A) (M := A) c
  refine ⟨e.symm x, ⟨?_, ?_⟩, ?_⟩
  · rw [RightBrace.Module.actAddEquiv_symm_apply, RightBrace.act_self_apply]
    have hlam : RightBrace.lambdaOp (MulOpposite.op c⁻¹) x ∈ I :=
      RightBrace.IsRightIdeal.lambdaOp_mem c⁻¹ hx
    rwa [← RightBrace.lambdaOp_sub_self_eq_ringMul, sub_add_cancel]
  · have happ := e.apply_symm_apply x
    rwa [RightBrace.Module.actAddEquiv_apply, RightBrace.act_self_apply] at happ
  · rintro y ⟨_, hyx⟩
    have heq : e y = x := by rwa [RightBrace.Module.actAddEquiv_apply, RightBrace.act_self_apply]
    exact (Equiv.eq_symm_apply e.toEquiv).mpr heq

/-- Well-definedness step for factor ring multiplication: for an ideal $I$ of $A$, $x \in I$, and
$a, c \in A$, one has $a * (x + c) - a * c \in I$. -/
theorem ringMul_add_sub_mem_of_isIdeal {A : Type*} [RightBrace A] (I : Subgroup A)
    [RightBrace.IsIdeal I] (a c : A) {x : A} (hx : x ∈ I) :
    RightBrace.ringMul a (x + c) - RightBrace.ringMul a c ∈ I := by
  obtain ⟨y, ⟨hy, hyx⟩, _⟩ := existsUnique_rightIdeal_ringMul_add I hx c
  have hsum : x + c = c + y + RightBrace.ringMul y c := by rw [← hyx]; abel
  have hid : RightBrace.ringMul a (x + c) - RightBrace.ringMul a c =
      RightBrace.ringMul (RightBrace.ringMul a y) c + RightBrace.ringMul a y := by
    calc RightBrace.ringMul a (x + c) - RightBrace.ringMul a c
        = RightBrace.ringMul a (y + c + RightBrace.ringMul y c) - RightBrace.ringMul a c := by
          rw [hsum, add_comm c y]
      _ = (RightBrace.ringMul a y + RightBrace.ringMul a c +
            RightBrace.ringMul (RightBrace.ringMul a y) c) - RightBrace.ringMul a c := by
          rw [RightBrace.ringMul_circle_right]
      _ = RightBrace.ringMul (RightBrace.ringMul a y) c + RightBrace.ringMul a y := by abel
  rw [hid]
  have hay : RightBrace.ringMul a y ∈ I := RightBrace.IsIdeal.ringMul_mem_left a hy
  exact RightBrace.IsRightIdeal.add_mem (RightBrace.IsRightIdeal.ringMul_mem hay c) hay

/-- Congruence of ring multiplication modulo an ideal $I$: if $a_1 - a_2 \in I$ and
$b_1 - b_2 \in I$, then $a_1 * b_1 - a_2 * b_2 \in I$. -/
theorem ringMul_sub_ringMul_mem_of_isIdeal {A : Type*} [RightBrace A] (I : Subgroup A)
    [RightBrace.IsIdeal I] {a₁ a₂ b₁ b₂ : A} (ha : a₁ - a₂ ∈ I) (hb : b₁ - b₂ ∈ I) :
    RightBrace.ringMul a₁ b₁ - RightBrace.ringMul a₂ b₂ ∈ I := by
  have h1 : RightBrace.ringMul a₁ b₁ - RightBrace.ringMul a₁ b₂ ∈ I := by
    have hb' : b₁ = (b₁ - b₂) + b₂ := by abel
    rw [hb']
    exact ringMul_add_sub_mem_of_isIdeal I a₁ b₂ hb
  have h2 : RightBrace.ringMul a₁ b₂ - RightBrace.ringMul a₂ b₂ ∈ I := by
    have ha' : a₁ = (a₁ - a₂) + a₂ := by abel
    have hsub : RightBrace.ringMul a₁ b₂ - RightBrace.ringMul a₂ b₂ =
        RightBrace.ringMul (a₁ - a₂) b₂ := by
      conv_lhs => rw [ha', RightBrace.ringMul_add_left]
      abel
    rw [hsub]; exact RightBrace.IsRightIdeal.ringMul_mem ha b₂
  have hsum : RightBrace.ringMul a₁ b₁ - RightBrace.ringMul a₂ b₂ =
      (RightBrace.ringMul a₁ b₁ - RightBrace.ringMul a₁ b₂) +
        (RightBrace.ringMul a₁ b₂ - RightBrace.ringMul a₂ b₂) := by abel
  rw [hsum]; exact RightBrace.IsRightIdeal.add_mem h1 h2

/-- Base step $\mathrm{Soc}_0(A) = \bot$ of the ascending socle series. -/
theorem socleSeries_zero_eq_bot (A : Type*) [RightBrace A] :
    RightBrace.socleSeries A 0 = ⊥ :=
  RightBrace.socleSeries_zero

/-- Recursive step $x \in \mathrm{Soc}_{n+1}(A) \iff \forall a \in A,\; a * x \in
\mathrm{Soc}_n(A)$. -/
theorem mem_socleSeries_succ_iff_paper {A : Type*} [RightBrace A] {n : ℕ} {x : A} :
    x ∈ RightBrace.socleSeries A (n + 1) ↔
      ∀ a : A, RightBrace.ringMul a x ∈ RightBrace.socleSeries A n :=
  RightBrace.mem_socleSeries_succ_iff

/-- Characterization of the socle $\mathrm{Soc}(A) = \{x \in A \mid \forall a \in A,\; a * x =
0\}$. -/
theorem mem_socle_iff_ringMul_paper {A : Type*} [RightBrace A] {x : A} :
    x ∈ RightBrace.socle A ↔ ∀ a : A, RightBrace.ringMul a x = 0 :=
  RightBrace.mem_socle_iff_ringMul

/-- Canonical factor right brace $A / I$ for any ideal $I$ of a right brace $A$. -/
@[instance_reducible]
def quotientRightBrace {A : Type*} [RightBrace A] (I : Subgroup A) [RightBrace.IsIdeal I] :
    RightBrace (A ⧸ RightBrace.IsRightIdeal.toAddSubgroup I) :=
  RightBrace.instRightBraceQuotient I

/-- Canonical quotient right brace homomorphism $A \to A / I$. -/
@[expose]
def quotientMkRightBraceHom {A : Type*} [RightBrace A] (I : Subgroup A) [RightBrace.IsIdeal I] :
    RightBraceHom A (A ⧸ RightBrace.IsRightIdeal.toAddSubgroup I) :=
  RightBrace.Quotient.mk I

/-- Characterization of the socle: $c \in \mathrm{Soc}(A) \iff \forall a, b \in A,\;
a * (b + c) = a * b$. -/
theorem mem_socle_iff_ringMul_add_paper {A : Type*} [RightBrace A] {c : A} :
    c ∈ RightBrace.socle A ↔ ∀ a b : A, RightBrace.ringMul a (b + c) = RightBrace.ringMul a b :=
  RightBrace.mem_socle_iff_ringMul_add

/-- If $c \in \mathrm{Soc}(A)$, then $c * b \in \mathrm{Soc}(A)$ for every $b \in A$. -/
theorem ringMul_mem_socle_of_mem_socle {A : Type*} [RightBrace A] {c : A}
    (hc : c ∈ RightBrace.socle A) (b : A) :
    RightBrace.ringMul c b ∈ RightBrace.socle A :=
  RightBrace.IsRightIdeal.ringMul_mem hc b

/-- Every term `RightBrace.socleSeries A n` is an ideal in the sense of both `RightBrace.IsIdeal`
and `IsRingMulIdeal`. -/
theorem isRingMulIdeal_socleSeries {A : Type*} [RightBrace A] (n : ℕ) :
    RightBrace.IsIdeal (RightBrace.socleSeries A n) ∧
      IsRingMulIdeal (RightBrace.socleSeries A n : Set A) :=
  ⟨inferInstance, (isRingMulIdeal_coe_iff_isIdeal _).mpr inferInstance⟩

/-- Characterization of the retraction congruence via coset equality in $A / \mathrm{Soc}(A)$:
$a \sim_\sigma b \iff a + \mathrm{Soc}(A) = b + \mathrm{Soc}(A)$. -/
theorem retractSetoid_iff_quotientMk_eq {A : Type*} [RightBrace A] (a b : A) :
    @CycleSet.retractSetoid A (RightBrace.toCycleSet A) a b ↔
      (QuotientAddGroup.mk (s := RightBrace.IsRightIdeal.toAddSubgroup (RightBrace.socle A)) a =
        QuotientAddGroup.mk b) := by
  rw [RightBrace.retractSetoid_eq_addLeftRel_socle A]
  exact (Quotient.eq (r := QuotientAddGroup.leftRel _)).symm

/-- Canonical bijection between the factor right brace $A / \mathrm{Soc}(A)$ and the cycle-set
retraction $\mathrm{Ret}(A)$. -/
def retEquivQuotientSocle_paper (A : Type*) [RightBrace A] :
    (A ⧸ RightBrace.IsRightIdeal.toAddSubgroup (RightBrace.socle A)) ≃
      @CycleSet.Ret A (RightBrace.toCycleSet A) :=
  (RightBrace.retEquivQuotientSocle A).symm

@[simp, grind =] theorem retEquivQuotientSocle_paper_apply {A : Type*} [RightBrace A] (a : A) :
    retEquivQuotientSocle_paper A (RightBrace.Quotient.mk (RightBrace.socle A) a) =
      @CycleSet.retMk A (RightBrace.toCycleSet A) a :=
  RightBrace.retEquivQuotientSocle_symm_apply a

/-- Canonical cycle-set isomorphism between the factor right brace $A / \mathrm{Soc}(A)$ and the
retraction $\mathrm{Ret}(A)$. -/
def retCycleSetEquivQuotientSocle_paper (A : Type*) [RightBrace A] :
    @CycleSetEquiv (A ⧸ RightBrace.IsRightIdeal.toAddSubgroup (RightBrace.socle A))
      (@CycleSet.Ret A (RightBrace.toCycleSet A))
      (RightBrace.toCycleSet (A ⧸ RightBrace.IsRightIdeal.toAddSubgroup (RightBrace.socle A)))
      (@CycleSet.instCycleSetRet A (RightBrace.toCycleSet A)
        (@CycleSet.instIsCongruenceRetractOfNondegenerate A (RightBrace.toCycleSet A)
          (RightBrace.isNondegenerate_toCycleSet A))) :=
  @CycleSetEquiv.symm (@CycleSet.Ret A (RightBrace.toCycleSet A))
    (A ⧸ RightBrace.IsRightIdeal.toAddSubgroup (RightBrace.socle A))
    (@CycleSet.instCycleSetRet A (RightBrace.toCycleSet A)
      (@CycleSet.instIsCongruenceRetractOfNondegenerate A (RightBrace.toCycleSet A)
        (RightBrace.isNondegenerate_toCycleSet A)))
    (RightBrace.toCycleSet (A ⧸ RightBrace.IsRightIdeal.toAddSubgroup (RightBrace.socle A)))
    (RightBrace.retCycleSetEquivQuotientSocle A)

@[simp, grind =] theorem retCycleSetEquivQuotientSocle_paper_apply {A : Type*} [RightBrace A]
    (a : A) :
    retCycleSetEquivQuotientSocle_paper A (RightBrace.Quotient.mk (RightBrace.socle A) a) =
      @CycleSet.retMk A (RightBrace.toCycleSet A) a :=
  RightBrace.retCycleSetEquivQuotientSocle_symm_apply a

@[simp, grind =] theorem retCycleSetEquivQuotientSocle_paper_symm_apply {A : Type*} [RightBrace A]
    (a : A) :
    (@CycleSetEquiv.symm (A ⧸ RightBrace.IsRightIdeal.toAddSubgroup (RightBrace.socle A))
      (@CycleSet.Ret A (RightBrace.toCycleSet A))
      (RightBrace.toCycleSet (A ⧸ RightBrace.IsRightIdeal.toAddSubgroup (RightBrace.socle A)))
      (@CycleSet.instCycleSetRet A (RightBrace.toCycleSet A)
        (@CycleSet.instIsCongruenceRetractOfNondegenerate A (RightBrace.toCycleSet A)
          (RightBrace.isNondegenerate_toCycleSet A)))
      (retCycleSetEquivQuotientSocle_paper A))
      (@CycleSet.retMk A (RightBrace.toCycleSet A) a) =
      RightBrace.Quotient.mk (RightBrace.socle A) a :=
  RightBrace.retCycleSetEquivQuotientSocle_apply a

private theorem rightBrace_sigma_eq_lcs_sigma {A : Type*} (L : LinearCycleSet A) (x y : A) :
    @CycleSet.sigma A (@RightBrace.toCycleSet A L.toRightBrace) x y = L.sigma x y := by
  let _ : RightBrace A := L.toRightBrace
  rw [RightBrace.sigma_apply, RightBrace.lambdaOp_op_apply, ← RightBrace.lambdaOpFun_apply,
    ← RightBrace.lambdaOpAddEquiv_symm_apply, ← RightBrace.toLinearCycleSet_sigma_apply]
  exact congrArg (fun M : LinearCycleSet A ↦ @LinearCycleSet.sigma A M x y)
    L.toRightBrace_toLinearCycleSet

private theorem retractSetoid_toRightBrace_eq {A : Type*} (L : LinearCycleSet A) (a b : A) :
    @CycleSet.retractSetoid A L.instCycleSet a b ↔
      @CycleSet.retractSetoid A (@RightBrace.toCycleSet A L.toRightBrace) a b := by
  rw [@CycleSet.retractSetoid_rel A L.instCycleSet,
    @CycleSet.retractSetoid_rel A (@RightBrace.toCycleSet A L.toRightBrace)]
  change L.sigma a = L.sigma b ↔
    @CycleSet.sigma A (@RightBrace.toCycleSet A L.toRightBrace) a =
      @CycleSet.sigma A (@RightBrace.toCycleSet A L.toRightBrace) b
  constructor <;> intro h <;> ext y
  · rw [rightBrace_sigma_eq_lcs_sigma, rightBrace_sigma_eq_lcs_sigma]; exact congrArg (· y) h
  · rw [← rightBrace_sigma_eq_lcs_sigma L a y, ← rightBrace_sigma_eq_lcs_sigma L b y]
    exact congrArg (· y) h

private def retRightBraceEquivQuotientSocle {A : Type*} (L : LinearCycleSet A) :
    (A ⧸ @RightBrace.IsRightIdeal.toAddSubgroup A L.toRightBrace
      (@RightBrace.socle A L.toRightBrace)
      (@RightBrace.instIsRightIdealSocle A L.toRightBrace)) ≃
      @CycleSet.Ret A L.instCycleSet :=
  let _ : RightBrace A := L.toRightBrace
  { toFun := Quotient.lift (@CycleSet.retMk A L.instCycleSet) fun a b hab ↦
      Quotient.sound ((retractSetoid_toRightBrace_eq L a b).mpr
        ((RightBrace.retractSetoid_eq_addLeftRel_socle A).symm ▸ hab))
    invFun := Quotient.lift (RightBrace.Quotient.mk (RightBrace.socle A)) fun a b hab ↦
      (RightBrace.Quotient.mk_apply (RightBrace.socle A) a).trans
        ((Quotient.sound ((RightBrace.retractSetoid_eq_addLeftRel_socle A).symm ▸
          (retractSetoid_toRightBrace_eq L a b).mp hab)).trans
          (RightBrace.Quotient.mk_apply (RightBrace.socle A) b).symm)
    left_inv q := Quotient.inductionOn q fun _ ↦ rfl
    right_inv q := Quotient.inductionOn q fun _ ↦ rfl }

private theorem retRightBraceEquivQuotientSocle_mk {A : Type*} (L : LinearCycleSet A) (a : A) :
    retRightBraceEquivQuotientSocle L
      (@RightBrace.Quotient.mk A L.toRightBrace (@RightBrace.socle A L.toRightBrace)
        (@RightBrace.instIsRightIdealSocle A L.toRightBrace)
        (@RightBrace.instNormalSocle A L.toRightBrace) a) =
      @CycleSet.retMk A L.instCycleSet a := by rfl

/-- For any linear cycle set $A$, the retraction `CycleSet.Ret A` carries a canonical
`LinearCycleSet` structure induced from the quotient right brace $A / \mathrm{Soc}(A)$. -/
@[instance_reducible]
def linearCycleSetRet {A : Type*} (L : LinearCycleSet A) :
    LinearCycleSet (@CycleSet.Ret A L.instCycleSet) :=
  let _ : LinearCycleSet A := L
  let _ : RightBrace A := L.toRightBrace
  let Q := A ⧸ RightBrace.IsRightIdeal.toAddSubgroup (RightBrace.socle A)
  let LQ : LinearCycleSet Q := RightBrace.toLinearCycleSet (RightBrace.instRightBraceQuotient _)
  let e : Q ≃ @CycleSet.Ret A L.instCycleSet := retRightBraceEquivQuotientSocle L
  let _ : AddCommGroup (@CycleSet.Ret A L.instCycleSet) := e.symm.addCommGroup
  { toAddCommGroup := inferInstance
    sigma := fun q ↦ e.symm.trans ((LQ.sigma (e.symm q)).trans e)
    sigma_add := fun x y z ↦ by
      simp only [Equiv.trans_apply, Equiv.add_def e.symm, Equiv.symm_symm, Equiv.symm_apply_apply,
        LQ.sigma_add]
    add_sigma := fun x y z ↦ by
      simp only [Equiv.trans_apply, Equiv.add_def e.symm, Equiv.symm_symm, Equiv.symm_apply_apply,
        LQ.add_sigma] }

/-- The canonical projection `CycleSet.retMk : A → CycleSet.Ret A` is a `LinearCycleSetHom`
with respect to `linearCycleSetRet`. -/
def retMkLinearCycleSetHom {A : Type*} (L : LinearCycleSet A) :
    @LinearCycleSetHom A (@CycleSet.Ret A L.instCycleSet) L (linearCycleSetRet L) :=
  let _ : LinearCycleSet A := L
  let _ : RightBrace A := L.toRightBrace
  let _ : LinearCycleSet (@CycleSet.Ret A L.instCycleSet) := linearCycleSetRet L
  let f : RightBraceHom A (A ⧸ RightBrace.IsRightIdeal.toAddSubgroup (RightBrace.socle A)) :=
    RightBrace.Quotient.mk (RightBrace.socle A)
  let e := retRightBraceEquivQuotientSocle L
  { toFun := @CycleSet.retMk A L.instCycleSet
    map_zero' := by
      rw [← retRightBraceEquivQuotientSocle_mk L 0, map_zero, Equiv.zero_def e.symm,
        Equiv.symm_symm]
    map_add' := fun x y ↦ by
      rw [← retRightBraceEquivQuotientSocle_mk L (x + y), ← retRightBraceEquivQuotientSocle_mk L x,
        ← retRightBraceEquivQuotientSocle_mk L y]
      change e (f (x + y)) = e (f x) + e (f y)
      rw [map_add, Equiv.add_def e.symm, Equiv.symm_symm, e.symm_apply_apply, e.symm_apply_apply]
    map_sigma' := fun x y ↦ by
      have hsig : L.sigma x y = @LinearCycleSet.sigma A L.toRightBrace.toLinearCycleSet x y :=
        congrArg (fun M : LinearCycleSet A ↦ @LinearCycleSet.sigma A M x y)
          L.toRightBrace_toLinearCycleSet.symm
      rw [← retRightBraceEquivQuotientSocle_mk L (L.sigma x y),
        ← retRightBraceEquivQuotientSocle_mk L x, ← retRightBraceEquivQuotientSocle_mk L y, hsig]
      change e (f (@LinearCycleSet.sigma A L.toRightBrace.toLinearCycleSet x y)) =
        e ((RightBrace.toLinearCycleSet (RightBrace.instRightBraceQuotient _)).sigma
          (e.symm (e (f x))) (e.symm (e (f y))))
      rw [e.symm_apply_apply, e.symm_apply_apply]
      exact congrArg e (@LinearCycleSetHom.map_sigma' A _ L.toRightBrace.toLinearCycleSet
        (RightBrace.toLinearCycleSet (RightBrace.instRightBraceQuotient _))
        f.toLinearCycleSetHom x y) }

@[simp, grind =] theorem retMkLinearCycleSetHom_apply {A : Type*} (L : LinearCycleSet A)
    (x : A) : retMkLinearCycleSetHom L x = @CycleSet.retMk A L.instCycleSet x := by rfl

/-- The linear cycle set retraction homomorphism `retMkLinearCycleSetHom` is surjective. -/
theorem retMkLinearCycleSetHom_surjective {A : Type*} (L : LinearCycleSet A) :
    Function.Surjective (retMkLinearCycleSetHom L) :=
  fun q ↦ Quotient.inductionOn q fun a ↦ ⟨a, rfl⟩

end SocleSeriesOfABrace

end Papers.arxiv_2106_05149
