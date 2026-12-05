module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravin Bhandari, Miguel Córdoba, Jamie
   Henderson, Scott Warrander, "On the extraordinary construction of cycle sets by Wolfgang
   Rump", arXiv:2106.05149, https://arxiv.org/abs/2106.05149. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LeftBrace.StructureGroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2106_05149.BracesYBE

import Papers.arxiv_2106_05149.QuantumYBECycleSets
import Papers.arxiv_2106_05149.RightBracesSocle

/-!
# Left Braces and the Structure Group

Formalization of Section 4.1 and the first part of Section 4.2 (Definition 4.2.1 through
Proposition 4.2.5) of Bhandari, Córdoba Esteve, Henderson, and Warrander, *On the extraordinary
construction of cycle sets by Wolfgang Rump* (`main.tex`, lines
1264–1351), covering the cycle-set proof of Theorem 2.2.9 (mis-cited as 'theorem 2.2.8' in
`main.tex`) (Section 4.1), the structure group $G_X$, its left/right actions on $X$, the semidirect
product examples, and the embedding $\phi : G_X \to M_X$ (Section 4.2; continued in
`StructureGroupBrace.lean` for Lemma 4.2.6–Prop 4.2.10). All declarations sit inside
`namespace Papers.arxiv_2106_05149` and are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_05149.leftBraceYBE_isNondegenerateInvolutiveYBE_via_cycleSet`: cycle-set
  proof that `leftBraceYBE B` is a non-degenerate involutive YBE solution.
- `Papers.arxiv_2106_05149.structureGroupRel`, `Papers.arxiv_2106_05149.StructureGroup`,
  `Papers.arxiv_2106_05149.structureGroupGen`, `Papers.arxiv_2106_05149.structureGroupLift`:
  structure group presentation and universal property.
- `Papers.arxiv_2106_05149.ybeLeftPerm`, `Papers.arxiv_2106_05149.ybeRightPerm`,
  `Papers.arxiv_2106_05149.structureGroupLeftHom`,
  `Papers.arxiv_2106_05149.structureGroupRightHom`: left action and right anti-action on $X$.
- `Papers.arxiv_2106_05149.semidirectTrivialMulEquiv`, `Papers.arxiv_2106_05149.dihedralTheta`,
  `Papers.arxiv_2106_05149.dihedralMulEquivSemidirect`: semidirect product examples.
- `Papers.arxiv_2106_05149.mxAction`, `Papers.arxiv_2106_05149.MXGroup`,
  `Papers.arxiv_2106_05149.mxProj₁`, `Papers.arxiv_2106_05149.phiMap`,
  `Papers.arxiv_2106_05149.structureGroupPi`: group $M_X$ and homomorphism $\phi : G_X \to M_X$.

## Source correspondence (`main.tex`, lines 1264–1351)

- Section 4.1 (lines 1268–1288): `leftBraceYBE_isNondegenerateInvolutiveYBE_via_cycleSet`.
- Def 4.2.1 (lines 1294–1299): `structureGroupRel`, `StructureGroup`, `structureGroupGen`,
  `structureGroupGen_mul_eq`, `closure_range_structureGroupGen`, `structureGroupLift`,
  `structureGroupHom_ext`.
- Prop 4.2.2 (lines 1303–1313): `ybeLeftPerm`, `ybeRightPerm`, `ybeLeftPerm_mul_eq`,
  `ybeRightPerm_mul_eq`, `structureGroupLeftHom`, `structureGroupRightHom`.
- Ex 4.2.3 (lines 1315–1324): `semidirectTrivialMulEquiv`, `dihedralTheta`,
  `dihedralMulEquivSemidirect`.
- Def 4.2.4 (lines 1326–1329): `mxAction`, `MXGroup`, `mxProj₁`.
- Prop 4.2.5 (lines 1331–1351): `phiMap`, `phiMap_gen`, `structureGroupPi`,
  `structureGroupGen_mul_ybeLeftPerm_symm`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_05149

open YangBaxter hiding StructureGroup

/-! ### Section 4.1: Left Braces Give Solutions via Cycle Sets -/

section LeftBracesGiveSolutions

/-- Cycle-set proof that passing from a left brace `B` to its opposite right brace, its linear
cycle set, the associated non-degenerate unitary QYBE solution `R`, and `r = R ∘ Prod.swap`
recovers `leftBraceYBE B` as an involutive non-degenerate solution of the braid YBE. -/
theorem leftBraceYBE_isNondegenerateInvolutiveYBE_via_cycleSet (B : Type*) [L : LeftBrace B] :
    IsNondegenerateYBESolution (leftBraceYBE B) ∧ IsInvolutiveYBESolution (leftBraceYBE B) := by
  let Rop : RightBrace Bᵐᵒᵖ := LeftBrace.toRightBraceMulOpposite L
  let lcsOp : LinearCycleSet Bᵐᵒᵖ := Rop.toLinearCycleSet
  let σ : B → Equiv.Perm B := fun a ↦
    MulOpposite.opEquiv.trans ((@LinearCycleSet.sigma Bᵐᵒᵖ lcsOp (MulOpposite.op a)).trans
      MulOpposite.opEquiv.symm)
  let lcs : LinearCycleSet B :=
    { toAddCommGroup := L.toAddCommGroup
      sigma := σ
      sigma_add := fun a b c ↦ congr_arg MulOpposite.unop
        (@LinearCycleSet.sigma_add Bᵐᵒᵖ lcsOp (MulOpposite.op a) (MulOpposite.op b)
          (MulOpposite.op c))
      add_sigma := fun a b c ↦ congr_arg MulOpposite.unop
        (@LinearCycleSet.add_sigma Bᵐᵒᵖ lcsOp (MulOpposite.op a) (MulOpposite.op b)
          (MulOpposite.op c)) }
  have hsymm : ∀ a b : B, (@LinearCycleSet.sigma B lcs a).symm b =
      @LeftBrace.lambda B L a b := by
    intro a b
    change ((@LinearCycleSet.sigma Bᵐᵒᵖ lcsOp (MulOpposite.op a)).symm (MulOpposite.op b)).unop = _
    rw [@RightBrace.toLinearCycleSet_sigma_symm_apply Bᵐᵒᵖ Rop,
      @RightBrace.lambdaOpFun_apply Bᵐᵒᵖ Rop]
    have hmul : ∀ x y : Bᵐᵒᵖ, @HMul.hMul Bᵐᵒᵖ Bᵐᵒᵖ Bᵐᵒᵖ (@instHMul Bᵐᵒᵖ Rop.toMul) x y =
        @HMul.hMul Bᵐᵒᵖ Bᵐᵒᵖ Bᵐᵒᵖ (@instHMul Bᵐᵒᵖ (@MulOpposite.instGroup B L.toGroup).toMul)
          x y := fun _ _ ↦ rfl
    have hsub : ∀ x y : Bᵐᵒᵖ, @HSub.hSub Bᵐᵒᵖ Bᵐᵒᵖ Bᵐᵒᵖ (@instHSub Bᵐᵒᵖ Rop.toSub) x y =
        (x.unop - y.unop |> MulOpposite.op) := fun _ _ ↦ rfl
    rw [hsub, hmul, ← MulOpposite.op_mul, MulOpposite.unop_op, MulOpposite.unop_op,
      MulOpposite.unop_op]
    exact (@lambda_eq_mul_sub B L a b).symm
  have hsigma : ∀ a b : B, @LinearCycleSet.sigma B lcs a b =
      (@LeftBrace.lambdaAddEquiv B L a).symm b := by
    intro a b
    apply (@LeftBrace.lambdaAddEquiv B L a).injective
    have h1 : @LeftBrace.lambdaAddEquiv B L a ((@LinearCycleSet.sigma B lcs a) b) =
        @LeftBrace.lambda B L a ((@LinearCycleSet.sigma B lcs a) b) := rfl
    rw [h1, ← hsymm a ((@LinearCycleSet.sigma B lcs a) b), Equiv.symm_apply_apply,
      AddEquiv.apply_symm_apply]
  let R : B × B → B × B := @CycleSet.toQYBE B lcs.instCycleSet
  have hQ : IsQYBESolution R := @CycleSet.isQYBESolution_toQYBE B lcs.instCycleSet
  have hRL : IsRightLeftNondegenerate R :=
    ((@CycleSet.isNondegenerate_tfae B lcs.instCycleSet).out 1 2).mp
      (@LinearCycleSet.instIsNondegenerate B lcs)
  have hU : IsUnitary R := @CycleSet.isUnitary_toQYBE B lcs.instCycleSet
  have hr_eq : R ∘ Prod.swap = leftBraceYBE B := by
    funext ⟨a, b⟩
    change R (b, a) = leftBraceYBE B (a, b)
    dsimp only [R]
    rw [@CycleSet.toQYBE_apply B lcs.instCycleSet, leftBraceYBE_apply]
    change ((@LinearCycleSet.sigma B lcs a).symm b,
      @LinearCycleSet.sigma B lcs ((@LinearCycleSet.sigma B lcs a).symm b) a) = _
    rw [hsymm, hsigma]
  rw [← hr_eq]
  exact isNondegInvolutiveYBE_comp_swap hQ hRL hU

end LeftBracesGiveSolutions

/-! ### Section 4.2: The Structure Group -/

section StructureGroupDefs

/-- The set of defining relators $(x y)(w z)^{-1}$ for $r(x, y) = (w, z)$ in `FreeGroup X`. -/
abbrev structureGroupRel {X : Type*} (r : X × X → X × X) : Set (FreeGroup X) :=
  YangBaxter.ybeGroupRel r

/-- The **structure group** $G_X$ of a map $r : X \times X \to X \times X$. -/
abbrev StructureGroup {X : Type*} (r : X × X → X × X) : Type _ :=
  YangBaxter.StructureGroup r

/-- Canonical generator $x \mapsto [x] \in G_X$. -/
abbrev structureGroupGen {X : Type*} (r : X × X → X × X) (x : X) : StructureGroup r :=
  YangBaxter.StructureGroup.of r x

/-- Defining relation $x y = w z$ in `StructureGroup r` whenever $r(x, y) = (w, z)$. -/
theorem structureGroupGen_mul_eq {X : Type*} (r : X × X → X × X) (x y : X) :
    structureGroupGen r x * structureGroupGen r y =
      structureGroupGen r (r (x, y)).1 * structureGroupGen r (r (x, y)).2 :=
  YangBaxter.StructureGroup.of_mul_of_eq r x y

/-- The generators `structureGroupGen r` generate `StructureGroup r`. -/
theorem closure_range_structureGroupGen {X : Type*} (r : X × X → X × X) :
    Subgroup.closure (Set.range (structureGroupGen r)) = ⊤ :=
  YangBaxter.StructureGroup.closure_range_of r

/-- Universal property of `StructureGroup r`: any map $f : X \to G$ satisfying
$f(x) f(y) = f(w) f(z)$ whenever $r(x, y) = (w, z)$ lifts uniquely to `StructureGroup r →* G`. -/
abbrev structureGroupLift {X G : Type*} [Group G] (r : X × X → X × X) (f : X → G)
    (hf : ∀ x y : X, f x * f y = f (r (x, y)).1 * f (r (x, y)).2) :
    StructureGroup r →* G :=
  YangBaxter.StructureGroup.toGroup (r := r) f hf

theorem structureGroupLift_gen {X G : Type*} [Group G] (r : X × X → X × X)
    (f : X → G) (hf : ∀ x y : X, f x * f y = f (r (x, y)).1 * f (r (x, y)).2) (x : X) :
    structureGroupLift r f hf (structureGroupGen r x) = f x :=
  YangBaxter.StructureGroup.toGroup_of f hf x

theorem structureGroupHom_ext {X G : Type*} [Group G] {r : X × X → X × X}
    {φ ψ : StructureGroup r →* G}
    (h : ∀ x : X, φ (structureGroupGen r x) = ψ (structureGroupGen r x)) : φ = ψ :=
  YangBaxter.StructureGroup.ext h

end StructureGroupDefs

section StructureGroupActions

/-- Left permutation $\lambda_x \in \mathrm{Sym}(X)$ of a non-degenerate YBE solution $r$. -/
noncomputable def ybeLeftPerm {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (x : X) : Equiv.Perm X :=
  Equiv.ofBijective (ybeLeft r x) (hnd.2.1 x)

theorem ybeLeftPerm_def {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (x : X) :
    ybeLeftPerm r hnd x = Equiv.ofBijective (ybeLeft r x) (hnd.2.1 x) := by rfl

@[simp, grind =] theorem ybeLeftPerm_apply {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (x y : X) :
    ybeLeftPerm r hnd x y = (r (x, y)).1 := by rfl

/-- Right permutation $\tau_y \in \mathrm{Sym}(X)$ of a non-degenerate YBE solution $r$. -/
noncomputable def ybeRightPerm {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (y : X) : Equiv.Perm X :=
  Equiv.ofBijective (ybeRight r y) (hnd.2.2 y)

theorem ybeRightPerm_def {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (y : X) :
    ybeRightPerm r hnd y = Equiv.ofBijective (ybeRight r y) (hnd.2.2 y) := by rfl

@[simp, grind =] theorem ybeRightPerm_apply {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (y x : X) :
    ybeRightPerm r hnd y x = (r (x, y)).2 := by rfl

/-- Braid identity $\lambda_x \lambda_y = \lambda_w \lambda_z$ when $r(x, y) = (w, z)$. -/
theorem ybeLeftPerm_mul_eq {X : Type*} {r : X × X → X × X}
    (hnd : IsNondegenerateYBESolution r) (x y : X) :
    ybeLeftPerm r hnd x * ybeLeftPerm r hnd y =
      ybeLeftPerm r hnd (r (x, y)).1 * ybeLeftPerm r hnd (r (x, y)).2 := by
  ext z
  have hybe := (isYBESolution_iff_forall r).mp hnd.1 x y z
  have h1 := congr_arg Prod.fst hybe
  simpa only [Equiv.Perm.mul_apply, ybeLeftPerm_apply, map12_apply, map23_apply] using h1.symm

/-- Anti-braid identity $\tau_y \tau_x = \tau_z \tau_w$ when $r(x, y) = (w, z)$. -/
theorem ybeRightPerm_mul_eq {X : Type*} {r : X × X → X × X}
    (hnd : IsNondegenerateYBESolution r) (x y : X) :
    ybeRightPerm r hnd y * ybeRightPerm r hnd x =
      ybeRightPerm r hnd (r (x, y)).2 * ybeRightPerm r hnd (r (x, y)).1 := by
  ext u
  have hybe := (isYBESolution_iff_forall r).mp hnd.1 u x y
  have h3 := congr_arg (fun t ↦ t.2.2) hybe
  simpa only [Equiv.Perm.mul_apply, ybeRightPerm_apply, map12_apply, map23_apply] using h3

/-- Extension of $x \mapsto \lambda_x$ to a group homomorphism `StructureGroup r →* Equiv.Perm X`,
giving a left action of `StructureGroup r` on $X$. -/
noncomputable def structureGroupLeftHom {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) : StructureGroup r →* Equiv.Perm X :=
  structureGroupLift r (ybeLeftPerm r hnd) (ybeLeftPerm_mul_eq hnd)

@[simp, grind =] theorem structureGroupLeftHom_gen {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (x : X) :
    structureGroupLeftHom r hnd (structureGroupGen r x) = ybeLeftPerm r hnd x :=
  structureGroupLift_gen _ _ _ _

/-- Extension of $x \mapsto \tau_x$ to a group anti-homomorphism
`StructureGroup r →* (Equiv.Perm X)ᵐᵒᵖ`, giving a right action of `StructureGroup r` on $X$. -/
noncomputable def structureGroupRightHom {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) : StructureGroup r →* (Equiv.Perm X)ᵐᵒᵖ :=
  structureGroupLift r (fun x ↦ MulOpposite.op (ybeRightPerm r hnd x)) fun x y ↦ by
    rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ybeRightPerm_mul_eq hnd x y]

@[simp, grind =] theorem structureGroupRightHom_gen {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (x : X) :
    structureGroupRightHom r hnd (structureGroupGen r x) =
      MulOpposite.op (ybeRightPerm r hnd x) :=
  structureGroupLift_gen _ _ _ _

end StructureGroupActions

section SemidirectExamples

/-- Identification $G \rtimes_1 H \simeq^* G \times H$ for the trivial action $1$. -/
def semidirectTrivialMulEquiv (G H : Type*) [Group G] [Group H] :
    (G ⋊[1] H) ≃* G × H :=
  SemidirectProduct.mulEquivProd

@[simp, grind =] theorem semidirectTrivialMulEquiv_apply {G H : Type*} [Group G] [Group H]
    (x : G ⋊[1] H) : semidirectTrivialMulEquiv G H x = (x.left, x.right) := by rfl

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Action homomorphism $\theta : \mathrm{Multiplicative}\,(\mathbb{Z}/2\mathbb{Z}) \to^*
\mathrm{Aut}(\mathrm{Multiplicative}\,(\mathbb{Z}/n\mathbb{Z}))$ sending $0 \mapsto \mathrm{id}$
and $1 \mapsto (k \mapsto -k)$. -/
def dihedralTheta (n : ℕ) :
    Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod n)) where
  toFun l := if l = Multiplicative.ofAdd (0 : ZMod 2) then 1 else
    AddEquiv.toMultiplicative (AddEquiv.neg (ZMod n))
  map_one' := ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)
  map_mul' a b := by
    have hcases : ∀ z : Multiplicative (ZMod 2),
        z = Multiplicative.ofAdd 0 ∨ z = Multiplicative.ofAdd 1 := fun z ↦
      (zmod2_cases z.toAdd).elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr h)
    have h01 : Multiplicative.ofAdd (1 : ZMod 2) ≠ Multiplicative.ofAdd 0 := by decide
    have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 =
        Multiplicative.ofAdd 0 := by decide
    have hth0 : (if Multiplicative.ofAdd (0 : ZMod 2) = Multiplicative.ofAdd 0 then (1 :
        MulAut (Multiplicative (ZMod n))) else
          AddEquiv.toMultiplicative (AddEquiv.neg (ZMod n))) = 1 :=
      ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)
    have hth1 : (if Multiplicative.ofAdd (1 : ZMod 2) = Multiplicative.ofAdd 0 then (1 :
        MulAut (Multiplicative (ZMod n))) else
          AddEquiv.toMultiplicative (AddEquiv.neg (ZMod n))) =
        AddEquiv.toMultiplicative (AddEquiv.neg (ZMod n)) :=
      ite_eq_right_iff.mpr fun h ↦ False.elim (h01 h)
    rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl
    · change (if Multiplicative.ofAdd (0 : ZMod 2) * Multiplicative.ofAdd 0 =
          Multiplicative.ofAdd 0 then (1 : MulAut (Multiplicative (ZMod n))) else
            AddEquiv.toMultiplicative (AddEquiv.neg (ZMod n))) = _
      simp
    · rw [hth0, hth1, one_mul]
      have h01' : Multiplicative.ofAdd (0 : ZMod 2) * Multiplicative.ofAdd 1 =
          Multiplicative.ofAdd 1 := by decide
      rw [h01', hth1]
    · rw [hth1, hth0, mul_one]
      have h10' : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 0 =
          Multiplicative.ofAdd 1 := by decide
      rw [h10', hth1]
    · rw [h11, hth0, hth1]; ext k; simp

/-- Semidirect product realization $D_n \simeq^* (\mathbb{Z}/n\mathbb{Z}) \rtimes_{\theta}
(\mathbb{Z}/2\mathbb{Z})$, sending $g^k h^l \mapsto (k, l)$ for $g = r(1)$ and $h = sr(0)$. -/
def dihedralMulEquivSemidirect (n : ℕ) :
    DihedralGroup n ≃* Multiplicative (ZMod n) ⋊[dihedralTheta n] Multiplicative (ZMod 2) where
  toFun
    | .r k => ⟨Multiplicative.ofAdd k, Multiplicative.ofAdd 0⟩
    | .sr k => ⟨Multiplicative.ofAdd (-k), Multiplicative.ofAdd 1⟩
  invFun p := DihedralGroup.r p.left.toAdd * (DihedralGroup.sr 0) ^ p.right.toAdd.val
  left_inv x := by
    cases x with
    | r k => simp
    | sr k =>
      have hval : ((1 : ZMod 2).val : ℕ) = 1 := by decide
      change DihedralGroup.r (-k) * (DihedralGroup.sr 0) ^ ((1 : ZMod 2).val) =
        DihedralGroup.sr k
      rw [hval, pow_one, DihedralGroup.r_mul_sr, zero_sub, neg_neg]
  right_inv p := by
    rcases p with ⟨k, l⟩
    rcases zmod2_cases l.toAdd with hl0 | hl1
    · have hval : l.toAdd.val = 0 := by rw [hl0]; decide
      have hl' : l = Multiplicative.ofAdd 0 := hl0
      change (match DihedralGroup.r k.toAdd * (DihedralGroup.sr 0) ^ l.toAdd.val with
        | .r i => ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 0⟩
        | .sr i => ⟨Multiplicative.ofAdd (-i), Multiplicative.ofAdd 1⟩) =
        (⟨k, l⟩ : Multiplicative (ZMod n) ⋊[dihedralTheta n] Multiplicative (ZMod 2))
      rw [hval, pow_zero, mul_one]; simp [hl']
    · have hval : l.toAdd.val = 1 := by rw [hl1]; decide
      have hl' : l = Multiplicative.ofAdd 1 := hl1
      change (match DihedralGroup.r k.toAdd * (DihedralGroup.sr 0) ^ l.toAdd.val with
        | .r i => ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 0⟩
        | .sr i => ⟨Multiplicative.ofAdd (-i), Multiplicative.ofAdd 1⟩) =
        (⟨k, l⟩ : Multiplicative (ZMod n) ⋊[dihedralTheta n] Multiplicative (ZMod 2))
      rw [hval, pow_one, DihedralGroup.r_mul_sr, zero_sub]
      simp [hl']
  map_mul' x y := by
    have h01 : Multiplicative.ofAdd (1 : ZMod 2) ≠ Multiplicative.ofAdd 0 := by decide
    have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 =
        Multiplicative.ofAdd 0 := by decide
    have hth0 : dihedralTheta n (Multiplicative.ofAdd 0) = 1 := rfl
    have hth1 : dihedralTheta n (Multiplicative.ofAdd 1) =
        AddEquiv.toMultiplicative (AddEquiv.neg (ZMod n)) := by
      change (if Multiplicative.ofAdd (1 : ZMod 2) = Multiplicative.ofAdd 0 then (1 :
        MulAut (Multiplicative (ZMod n))) else _) = _
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (h01 h)
    cases x with
    | r a =>
      cases y with
      | r b =>
        change (⟨Multiplicative.ofAdd (a + b), Multiplicative.ofAdd 0⟩ :
          Multiplicative (ZMod n) ⋊[dihedralTheta n] Multiplicative (ZMod 2)) =
          ⟨Multiplicative.ofAdd a * dihedralTheta n (Multiplicative.ofAdd 0)
              (Multiplicative.ofAdd b),
            Multiplicative.ofAdd 0 * Multiplicative.ofAdd 0⟩
        rw [hth0, MulAut.one_apply, ofAdd_add]; rfl
      | sr b =>
        change (⟨Multiplicative.ofAdd (-(b - a)), Multiplicative.ofAdd 1⟩ :
          Multiplicative (ZMod n) ⋊[dihedralTheta n] Multiplicative (ZMod 2)) =
          ⟨Multiplicative.ofAdd a * dihedralTheta n (Multiplicative.ofAdd 0)
              (Multiplicative.ofAdd (-b)),
            Multiplicative.ofAdd 0 * Multiplicative.ofAdd 1⟩
        rw [hth0, MulAut.one_apply]
        change (⟨Multiplicative.ofAdd (-(b - a)), Multiplicative.ofAdd 1⟩ :
          Multiplicative (ZMod n) ⋊[dihedralTheta n] Multiplicative (ZMod 2)) =
          ⟨Multiplicative.ofAdd (a + -b), Multiplicative.ofAdd 1⟩
        rw [neg_sub, sub_eq_add_neg]
    | sr a =>
      cases y with
      | r b =>
        change (⟨Multiplicative.ofAdd (-(a + b)), Multiplicative.ofAdd 1⟩ :
          Multiplicative (ZMod n) ⋊[dihedralTheta n] Multiplicative (ZMod 2)) =
          ⟨Multiplicative.ofAdd (-a) * dihedralTheta n (Multiplicative.ofAdd 1)
              (Multiplicative.ofAdd b),
            Multiplicative.ofAdd 1 * Multiplicative.ofAdd 0⟩
        rw [hth1]
        ext <;> simp [ofAdd_add, neg_add_rev, add_comm]
      | sr b =>
        change (⟨Multiplicative.ofAdd (b - a), Multiplicative.ofAdd 0⟩ :
          Multiplicative (ZMod n) ⋊[dihedralTheta n] Multiplicative (ZMod 2)) =
          ⟨Multiplicative.ofAdd (-a) * dihedralTheta n (Multiplicative.ofAdd 1)
              (Multiplicative.ofAdd (-b)),
            Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1⟩
        rw [hth1, h11]
        ext
        · simp [sub_eq_add_neg, add_comm]
        · rfl

end SemidirectExamples

section MXAndPhi

/-- Action $\theta \mapsto (\sum n_x x \mapsto \sum n_x \theta(x))$ of `Equiv.Perm X` on
`Multiplicative (X →₀ ℤ)`. -/
noncomputable def mxAction (X : Type*) : Equiv.Perm X →* MulAut (Multiplicative (X →₀ ℤ)) where
  toFun σ := AddEquiv.toMultiplicative (Finsupp.domCongr σ)
  map_one' := by
    ext a x
    change Finsupp.domCongr (1 : Equiv.Perm X) a.toAdd x = a.toAdd x
    rw [Equiv.Perm.one_def, Finsupp.domCongr_refl, AddEquiv.refl_apply]
  map_mul' σ₁ σ₂ := by
    ext a x
    change Finsupp.domCongr (σ₁ * σ₂) a.toAdd x =
      Finsupp.domCongr σ₁ (Finsupp.domCongr σ₂ a.toAdd) x
    simp [Finsupp.domCongr_apply, Equiv.Perm.mul_def]

@[simp, grind =] theorem mxAction_apply {X : Type*} (σ : Equiv.Perm X)
    (a : Multiplicative (X →₀ ℤ)) :
    (mxAction X σ a).toAdd = Finsupp.domCongr σ a.toAdd := by
  change (AddEquiv.toMultiplicative (Finsupp.domCongr σ) a).toAdd = _
  rfl

/-- The group $M_X := \mathbb{Z}^{(X)} \rtimes \mathrm{Sym}(X)$. -/
abbrev MXGroup (X : Type*) : Type _ :=
  Multiplicative (X →₀ ℤ) ⋊[mxAction X] Equiv.Perm X

/-- First-coordinate projection $p_1 : M_X \to \mathbb{Z}^{(X)}$. -/
def mxProj₁ {X : Type*} (m : MXGroup X) : X →₀ ℤ := m.left.toAdd

theorem mxProj₁_def {X : Type*} :
    (mxProj₁ : MXGroup X → (X →₀ ℤ)) = fun m ↦ m.left.toAdd := by rfl

@[simp, grind =] theorem mxProj₁_apply {X : Type*} (m : MXGroup X) :
    mxProj₁ m = m.left.toAdd := by rfl

/-- For an involutive non-degenerate YBE solution $r$, $x \mapsto (x, \lambda_x)$ extends to a
group homomorphism $\phi : G_X \to M_X$. -/
noncomputable def phiMap {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) :
    StructureGroup r →* MXGroup X :=
  structureGroupLift r
    (fun x ↦ ⟨Multiplicative.ofAdd (Finsupp.single x 1), ybeLeftPerm r hnd x⟩)
    fun x y ↦ by
      have hw : (r (x, y)).1 = ybeLeftPerm r hnd x y := rfl
      have hz : ybeLeftPerm r hnd (r (x, y)).1 (r (x, y)).2 = x :=
        congr_arg Prod.fst (hinv.2 (x, y))
      have hlam : ybeLeftPerm r hnd x * ybeLeftPerm r hnd y =
          ybeLeftPerm r hnd (r (x, y)).1 * ybeLeftPerm r hnd (r (x, y)).2 :=
        ybeLeftPerm_mul_eq hnd x y
      ext1
      · change Multiplicative.ofAdd (Finsupp.single x 1) *
            mxAction X (ybeLeftPerm r hnd x) (Multiplicative.ofAdd (Finsupp.single y 1)) =
          Multiplicative.ofAdd (Finsupp.single (r (x, y)).1 1) *
            mxAction X (ybeLeftPerm r hnd (r (x, y)).1)
              (Multiplicative.ofAdd (Finsupp.single (r (x, y)).2 1))
        apply Multiplicative.toAdd.injective
        simp only [toAdd_mul, mxAction_apply, toAdd_ofAdd, Finsupp.domCongr_apply,
          Finsupp.equivMapDomain_single]
        rw [← hw, hz, add_comm]
      · exact hlam

@[simp, grind =] theorem phiMap_gen {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) (x : X) :
    phiMap r hnd hinv (structureGroupGen r x) =
      ⟨Multiplicative.ofAdd (Finsupp.single x 1), ybeLeftPerm r hnd x⟩ :=
  structureGroupLift_gen _ _ _ _

/-- The map $\pi = p_1 \circ \phi : G_X \to \mathbb{Z}^{(X)}$. -/
noncomputable def structureGroupPi {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) :
    StructureGroup r → (X →₀ ℤ) :=
  mxProj₁ ∘ phiMap r hnd hinv

theorem structureGroupPi_def {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) :
    structureGroupPi r hnd hinv = mxProj₁ ∘ phiMap r hnd hinv := by rfl

@[grind =] theorem structureGroupPi_apply {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r)
    (g : StructureGroup r) :
    structureGroupPi r hnd hinv g = (phiMap r hnd hinv g).left.toAdd := by rfl

@[simp, grind =] theorem structureGroupPi_gen {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) (x : X) :
    structureGroupPi r hnd hinv (structureGroupGen r x) = Finsupp.single x 1 := by
  rw [structureGroupPi_apply, phiMap_gen]; rfl

/-- Symmetrized structure-group relation $x \lambda_x^{-1}(y) = y \lambda_y^{-1}(x)$ for an
involutive non-degenerate YBE solution $r$. -/
theorem structureGroupGen_mul_ybeLeftPerm_symm {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) (x y : X) :
    structureGroupGen r x * structureGroupGen r ((ybeLeftPerm r hnd x).symm y) =
      structureGroupGen r y * structureGroupGen r ((ybeLeftPerm r hnd y).symm x) := by
  let b := (ybeLeftPerm r hnd x).symm y
  have h1 : (r (x, b)).1 = y := (ybeLeftPerm r hnd x).apply_symm_apply y
  have h2 : (r (x, b)).2 = (ybeLeftPerm r hnd y).symm x := by
    apply (ybeLeftPerm r hnd y).injective
    rw [(ybeLeftPerm r hnd y).apply_symm_apply, ← h1]
    exact congr_arg Prod.fst (hinv.2 (x, b))
  have hrel := structureGroupGen_mul_eq r x b
  rw [h1, h2] at hrel
  exact hrel

end MXAndPhi

end Papers.arxiv_2106_05149
