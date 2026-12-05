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

public import PaperLib.Algebra.YangBaxter.Dual

/-!
# The Quantum Yang-Baxter Equation and Cycle Sets

Formalization of Sections 3.1 ("The Quantum Yang-Baxter Equation") and 3.2 ("Cycle Sets") of
Bhandari, Córdoba Esteve, Henderson, and Warrander, *On the extraordinary construction of cycle
sets by Wolfgang Rump*, `arXiv:2106.05149v1` (`main.tex`,
lines 457–735) on canonical `PaperLib` carriers (`YangBaxter.IsQYBESolution`,
`YangBaxter.IsRightLeftNondegenerate`, `YangBaxter.CycleSet`, `YangBaxter.NondegenerateCycleSet`,
`YangBaxter.LeftNondegenerateUnitaryQYBE`, and `YangBaxter.NondegUnitaryQYBE`). All declarations
are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_05149.map21`, `Papers.arxiv_2106_05149.IsLiteralR21SqId`,
  `Papers.arxiv_2106_05149.isLiteralR21SqId_iff_involutive`,
  `Papers.arxiv_2106_05149.zmod3_toQYBE_unitary_not_literalR21SqId`,
  `Papers.arxiv_2106_05149.zmod2_shift_literalR21SqId_not_involutive_swap_comp`: standard vs.
  literal $(R_{21})^2 = \mathrm{id}$ unitarity and counterexamples in both directions.
- `Papers.arxiv_2106_05149.qybeEquivYBE`, `Papers.arxiv_2106_05149.nondegQYBEEquivNondegYBE`,
  `Papers.arxiv_2106_05149.unitaryQYBEEquivInvolutiveYBE`,
  `Papers.arxiv_2106_05149.nondegUnitaryQYBEEquivInvolutiveNondegYBE`,
  `Papers.arxiv_2106_05149.isNondegUnitaryQYBE_iff_six_eqs`: twist bijections between QYBE and
  braid YBE solutions, and the explicit six-condition characterization.
- `Papers.arxiv_2106_05149.cycleSetEquivLeftNondegUnitaryQYBE`,
  `Papers.arxiv_2106_05149.exists_unitary_leftNondeg_eq3_not_qybe`,
  `Papers.arxiv_2106_05149.qybe_of_unitary_leftNondeg_eq1`,
  `Papers.arxiv_2106_05149.qybe_of_unitary_leftNondeg_finite_eq2`,
  `Papers.arxiv_2106_05149.qybe_of_unitary_nondeg_of_one_eq`: Rump's bijection for cycle sets
  and single-equation QYBE criteria (with finite counterexample to the unguarded statement).
- `Papers.arxiv_2106_05149.isYBESolution_iff_lambda_tau_eqs`,
  `Papers.arxiv_2106_05149.exists_involutive_middleEq_not_ybe`,
  `Papers.arxiv_2106_05149.ybe_of_involutive_nondeg_of_one_eq`: three-equation braid YBE
  characterization and single-equation sufficiency under non-degeneracy.
- `Papers.arxiv_2106_05149.cycleSet_isNondegenerate_tfae`,
  `Papers.arxiv_2106_05149.eq_dualOp_of_isDualOp`,
  `Papers.arxiv_2106_05149.nondegCycleSetEquivNondegUnitaryQYBE`,
  `Papers.arxiv_2106_05149.isNondegenerateCycleSetMul_of_isDualOp`,
  `Papers.arxiv_2106_05149.dualYBE`, `Papers.arxiv_2106_05149.dualQYBE`,
  `Papers.arxiv_2106_05149.dual_and_swap_ybe_qybe`: non-degenerate cycle sets, uniqueness and
  cycle-set structure of the dual operation, and dual/swap YBE–QYBE solutions.

## Source correspondence (`main.tex`, lines 457–735)

- Def 3.1.1–3.1.2 (lines 467–482): `YangBaxter.IsQYBESolution`, `map21`, `isUnitary_iff_map21_comp`,
  `IsLiteralR21SqId`, `isLiteralR21SqId_iff_involutive`,
  `zmod3_toQYBE_unitary_not_literalR21SqId`,
  `zmod2_shift_literalR21SqId_not_involutive_swap_comp`.
- Prop 3.1.3 (lines 486–488): `isQYBESolution_iff_isYBESolution_swap_comp`,
  `isRightLeftNondegenerate_iff_isLeftRightNondegenerate_swap_comp`,
  `isUnitary_iff_involutive_swap_comp`, `qybeEquivYBE`, `nondegQYBEEquivNondegYBE`,
  `unitaryQYBEEquivInvolutiveYBE`, `nondegUnitaryQYBEEquivInvolutiveNondegYBE`.
- Lem 3.1.4 (lines 492–524): `isNondegUnitaryQYBE_iff_six_eqs`.
- Def 3.2.1 & Thm 3.2.2 (lines 528–637): `YangBaxter.CycleSet`, `cycleSet_sigma_inv_identities`,
  `cycleSet_toQYBE_formulas`, `cycleSetEquivLeftNondegUnitaryQYBE`,
  `exists_leftNondegUnitaryQYBE_not_nondeg`.
- Cor 3.2.3 (lines 641–643): `exists_unitary_leftNondeg_eq3_not_qybe`,
  `qybe_of_unitary_leftNondeg_eq1`, `qybe_of_unitary_leftNondeg_finite_eq2`,
  `qybe_of_unitary_nondeg_of_one_eq`.
- Lem 3.2.4 (lines 647–665): `isYBESolution_iff_lambda_tau_eqs`,
  `exists_involutive_middleEq_not_ybe`, `ybe_of_involutive_nondeg_of_one_eq`,
  `ybe_of_involutive_bijective_right_eq1`, `ybe_of_involutive_bijective_left_eq3`.
- Def 3.2.5, Prop 3.2.6, Cor 3.2.7, Prop 3.2.8 (lines 669–724): `YangBaxter.CycleSet.IsDualOp`,
  `cycleSet_isNondegenerate_tfae`, `eq_dualOp_of_isDualOp`,
  `nondegCycleSetEquivNondegUnitaryQYBE`, `isNondegenerateCycleSetMul_of_isDualOp`,
  `dualCycleSet_toQYBE_apply`.
- Lem 3.2.9 & line 734 (lines 726–735): `dualYBE`, `dualQYBE`,
  `isNondegUnitaryQYBE_dualQYBE`, `isNondegInvolutiveYBE_comp_swap`,
  `isNondegUnitaryQYBE_comp_swap`, `isNondegInvolutiveYBE_dualYBE`, `dual_and_swap_ybe_qybe`.

## Formalization notes

- Def 3.1.2 (line 480) writes the unitarity condition as $(R_{21})^2 = \mathrm{id}$ rather than
  $R_{21} R = \mathrm{id}$. Since $R_{21} = p R p$, $(R_{21})^2 = p R^2 p = \mathrm{id}$ is
  equivalent to $R^2 = \mathrm{id}$ (`isLiteralR21SqId_iff_involutive`), whereas Proposition 3.1.3
  and Lemma 3.1.4 require $(p R)^2 = R_{21} R = \mathrm{id}$ (`YangBaxter.IsUnitary`). Both
  directions between $(R_{21})^2 = \mathrm{id}$ and $(p R)^2 = \mathrm{id}$ fail on finite
  non-degenerate QYBE solutions (`zmod3_toQYBE_unitary_not_literalR21SqId`,
  `zmod2_shift_literalR21SqId_not_involutive_swap_comp`).
- Cor 3.2.3 (lines 641–643) asserts that for a unitary map $R$ with $x \mapsto x^y$ bijective, any
  one of (3.3), (3.4), or (3.5) suffices for $R$ to solve the QYBE. The proof of (3.5) $\iff$ (3.6)
  cancels left multiplication by $z \mapsto {}^x z$, which requires right non-degeneracy: on
  `Bool`, a unitary left-non-degenerate map satisfies (3.5) without solving the QYBE
  (`exists_unitary_leftNondeg_eq3_not_qybe`). Under left non-degeneracy, (3.3) suffices
  unconditionally (`qybe_of_unitary_leftNondeg_eq1`) and (3.4) suffices on finite sets
  (`qybe_of_unitary_leftNondeg_finite_eq2`); under full non-degeneracy, any one of (3.3)–(3.5)
  suffices (`qybe_of_unitary_nondeg_of_one_eq`).
- Lem 3.2.4 (line 654) omits non-degeneracy in its second sentence ("If additionally $r$ is an
  involution ... then only one of the 3 conditions above needs to hold"). On `Bool`, an involution
  satisfies the middle condition without solving the YBE (`exists_involutive_middleEq_not_ybe`);
  restoring non-degeneracy repairs all three cases (`ybe_of_involutive_nondeg_of_one_eq`).
-/

public section

namespace Papers.arxiv_2106_05149

open YangBaxter

section QuantumYBEAndUnitarity

/-- The conjugated map $R_{21} = p \circ R \circ p$ acting on $X \times X$ with swapped components,
where $p = \mathrm{Prod.swap}$. -/
def map21 {X : Type*} (R : X × X → X × X) : X × X → X × X :=
  Prod.swap ∘ R ∘ Prod.swap

theorem map21_def {X : Type*} (R : X × X → X × X) :
    map21 R = Prod.swap ∘ R ∘ Prod.swap := by rfl

@[simp, grind =] theorem map21_apply {X : Type*} (R : X × X → X × X) (x y : X) :
    map21 R (x, y) = Prod.swap (R (y, x)) := by rfl

/-- Standard QYBE unitarity `YangBaxter.IsUnitary R` is equivalent to
$R_{21} \circ R = \mathrm{id}$. -/
theorem isUnitary_iff_map21_comp {X : Type*} (R : X × X → X × X) :
    IsUnitary R ↔ map21 R ∘ R = id := by
  rw [isUnitary_iff, map21_def]

/-- Literal predicate $(R_{21})^2 = \mathrm{id}$ written in the source text's unitarity bullet. -/
def IsLiteralR21SqId {X : Type*} (R : X × X → X × X) : Prop := map21 R ∘ map21 R = id
theorem isLiteralR21SqId_def {X : Type*} (R : X × X → X × X) :
    IsLiteralR21SqId R = (map21 R ∘ map21 R = id) := by rfl
@[simp, grind =] theorem isLiteralR21SqId_iff {X : Type*} (R : X × X → X × X) :
    IsLiteralR21SqId R ↔ map21 R ∘ map21 R = id := Iff.rfl

/-- Since $R_{21} = p \circ R \circ p$ and $p^2 = \mathrm{id}$, $(R_{21})^2 = \mathrm{id}$ is
equivalent to $R$ itself being an involution ($R^2 = \mathrm{id}$). -/
theorem isLiteralR21SqId_iff_involutive {X : Type*} (R : X × X → X × X) :
    IsLiteralR21SqId R ↔ Function.Involutive R := by
  rw [isLiteralR21SqId_iff, map21_def, funext_iff]
  constructor
  · intro h p
    simpa only [Function.comp_apply, Prod.swap_swap, id_eq] using
      congrArg Prod.swap (h (Prod.swap p))
  · intro h p
    simp only [Function.comp_apply, Prod.swap_swap, id_eq, h (Prod.swap p)]

/-- Genuine counterexample on `ZMod 3`: Rump's QYBE solution `R = CycleSet.toQYBE` on
`CycleSet.zmod 3` is a non-degenerate unitary QYBE solution with involutive `Prod.swap ∘ R`, yet
violates $(R_{21})^2 = \mathrm{id}$. -/
theorem zmod3_toQYBE_unitary_not_literalR21SqId :
    let R : ZMod 3 × ZMod 3 → ZMod 3 × ZMod 3 := @CycleSet.toQYBE (ZMod 3) (CycleSet.zmod 3)
    IsQYBESolution R ∧ IsRightLeftNondegenerate R ∧ IsUnitary R ∧
      Function.Involutive (Prod.swap ∘ R) ∧ ¬ IsLiteralR21SqId R := by
  dsimp only
  let _ : CycleSet (ZMod 3) := CycleSet.zmod 3
  let cs : NondegenerateCycleSet (ZMod 3) :=
    ⟨CycleSet.zmod 3, (CycleSet.isNondegenerate_zmod 3).bijective_sqMap⟩
  have hnd : IsRightLeftNondegenerate (CycleSet.toQYBE (ZMod 3)) :=
    cs.toNondegUnitaryQYBE.isRightLeftNondegenerate'
  refine ⟨CycleSet.isQYBESolution_toQYBE, hnd, CycleSet.isUnitary_toQYBE,
    (involutive_swap_comp_iff_isUnitary _).mpr CycleSet.isUnitary_toQYBE, ?_⟩
  rw [isLiteralR21SqId_iff_involutive]; intro hinv
  have h00 := hinv (0, 0)
  simp only [CycleSet.toQYBE_apply, CycleSet.zmod_sigma_symm_apply,
    CycleSet.zmod_sigma_apply] at h00
  have hfst : ((0 : ZMod 3) - 1 - 1) = 0 := congrArg Prod.fst h00
  revert hfst; decide

/-- Genuine counterexample on `ZMod 2`: the shift map $R(x, y) = (x + 1, y)$ is a non-degenerate
QYBE solution satisfying $(R_{21})^2 = \mathrm{id}$, yet `Prod.swap ∘ R` is not involutive and $R$
is not unitary. -/
theorem zmod2_shift_literalR21SqId_not_involutive_swap_comp :
    let R : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 := fun p ↦ (p.1 + 1, p.2)
    IsQYBESolution R ∧ IsRightLeftNondegenerate R ∧ IsLiteralR21SqId R ∧
      ¬ Function.Involutive (Prod.swap ∘ R) ∧ ¬ IsUnitary R := by
  dsimp only
  let R : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 := fun p ↦ (p.1 + 1, p.2)
  have hqybe : IsQYBESolution R := (isQYBESolution_iff_forall R).mpr (by decide)
  have hnd : IsRightLeftNondegenerate R := by
    rw [isRightLeftNondegenerate_iff]
    exact ⟨fun _ ↦ (Equiv.addRight (1 : ZMod 2)).bijective, fun _ ↦ Function.bijective_id⟩
  have hlit : IsLiteralR21SqId R := by
    rw [isLiteralR21SqId_iff_involutive]
    intro p; revert p; decide
  have hninv : ¬ Function.Involutive (Prod.swap ∘ R) := by
    intro h
    have h0 := h (0, 0)
    revert h0; decide
  exact ⟨hqybe, hnd, hlit, hninv, mt (involutive_swap_comp_iff_isUnitary R).mpr hninv⟩

/-- Twisting by $p = \mathrm{Prod.swap}$ sends QYBE solutions to braid YBE solutions and
conversely. -/
theorem isQYBESolution_iff_isYBESolution_swap_comp {X : Type*} (R : X × X → X × X) :
    IsQYBESolution R ↔ IsYBESolution (Prod.swap ∘ R) :=
  YangBaxter.isQYBESolution_iff_isYBESolution_swap_comp R

/-- Twisting by $p = \mathrm{Prod.swap}$ identifies QYBE non-degeneracy
(`IsRightLeftNondegenerate R`) with braid YBE non-degeneracy
(`IsLeftRightNondegenerate (Prod.swap ∘ R)`). -/
theorem isRightLeftNondegenerate_iff_isLeftRightNondegenerate_swap_comp {X : Type*}
    (R : X × X → X × X) :
    IsRightLeftNondegenerate R ↔ IsLeftRightNondegenerate (Prod.swap ∘ R) := by
  have hswap : Prod.swap ∘ (Prod.swap ∘ R) = R := funext fun p ↦ Prod.swap_swap (R p)
  simpa only [hswap] using (isLeftRightNondegenerate_iff_swap_comp_rightLeft (Prod.swap ∘ R)).symm

/-- Twisting by $p = \mathrm{Prod.swap}$ identifies unitary maps with involutive maps. -/
theorem isUnitary_iff_involutive_swap_comp {X : Type*} (R : X × X → X × X) :
    IsUnitary R ↔ Function.Involutive (Prod.swap ∘ R) :=
  (involutive_swap_comp_iff_isUnitary R).symm

private theorem swap_comp_swap_comp {X : Type*} (f : X × X → X × X) :
    Prod.swap ∘ (Prod.swap ∘ f) = f :=
  funext fun p ↦ Prod.swap_swap (f p)

/-- Bijection $R \mapsto p \circ R$ between set-theoretic QYBE solutions and braid YBE solutions on
$X$. -/
def qybeEquivYBE (X : Type*) :
    {R : X × X → X × X // IsQYBESolution R} ≃ {r : X × X → X × X // IsYBESolution r} where
  toFun R := ⟨Prod.swap ∘ R.1, (isQYBESolution_iff_isYBESolution_swap_comp R.1).mp R.2⟩
  invFun r := ⟨Prod.swap ∘ r.1, (isYBESolution_iff_isQYBESolution_swap_comp r.1).mp r.2⟩
  left_inv R := Subtype.ext (swap_comp_swap_comp R.1)
  right_inv r := Subtype.ext (swap_comp_swap_comp r.1)

@[simp, grind =] theorem qybeEquivYBE_coe {X : Type*}
    (R : {R : X × X → X × X // IsQYBESolution R}) :
    (qybeEquivYBE X R).1 = Prod.swap ∘ R.1 := by rfl

/-- Bijection $R \mapsto p \circ R$ between non-degenerate QYBE solutions and non-degenerate braid
YBE solutions on $X$. -/
def nondegQYBEEquivNondegYBE (X : Type*) :
    {R : X × X → X × X // IsQYBESolution R ∧ IsRightLeftNondegenerate R} ≃
      {r : X × X → X × X // IsNondegenerateYBESolution r} where
  toFun R := ⟨Prod.swap ∘ R.1, (isNondegenerateYBESolution_iff_and _).mpr
    ⟨(isQYBESolution_iff_isYBESolution_swap_comp R.1).mp R.2.1,
      (isRightLeftNondegenerate_iff_isLeftRightNondegenerate_swap_comp R.1).mp R.2.2⟩⟩
  invFun r :=
    have hr := (isNondegenerateYBESolution_iff_and r.1).mp r.2
    ⟨Prod.swap ∘ r.1, (isYBESolution_iff_isQYBESolution_swap_comp r.1).mp hr.1,
      (isLeftRightNondegenerate_iff_swap_comp_rightLeft r.1).mp hr.2⟩
  left_inv R := Subtype.ext (swap_comp_swap_comp R.1)
  right_inv r := Subtype.ext (swap_comp_swap_comp r.1)

@[simp, grind =] theorem nondegQYBEEquivNondegYBE_coe {X : Type*}
    (R : {R : X × X → X × X // IsQYBESolution R ∧ IsRightLeftNondegenerate R}) :
    (nondegQYBEEquivNondegYBE X R).1 = Prod.swap ∘ R.1 := by rfl

/-- Bijection $R \mapsto p \circ R$ between unitary QYBE solutions and involutive braid YBE
solutions on $X$. -/
def unitaryQYBEEquivInvolutiveYBE (X : Type*) :
    {R : X × X → X × X // IsQYBESolution R ∧ IsUnitary R} ≃
      {r : X × X → X × X // IsInvolutiveYBESolution r} where
  toFun R := ⟨Prod.swap ∘ R.1, (isInvolutiveYBESolution_iff _).mpr
    ⟨(isQYBESolution_iff_isYBESolution_swap_comp R.1).mp R.2.1,
      (isUnitary_iff_involutive_swap_comp R.1).mp R.2.2⟩⟩
  invFun r :=
    have hr := (isInvolutiveYBESolution_iff r.1).mp r.2
    ⟨Prod.swap ∘ r.1, (isYBESolution_iff_isQYBESolution_swap_comp r.1).mp hr.1,
      (isUnitary_swap_comp_iff_involutive r.1).mpr hr.2⟩
  left_inv R := Subtype.ext (swap_comp_swap_comp R.1)
  right_inv r := Subtype.ext (swap_comp_swap_comp r.1)

@[simp, grind =] theorem unitaryQYBEEquivInvolutiveYBE_coe {X : Type*}
    (R : {R : X × X → X × X // IsQYBESolution R ∧ IsUnitary R}) :
    (unitaryQYBEEquivInvolutiveYBE X R).1 = Prod.swap ∘ R.1 := by rfl

/-- Bundled bijection $R \mapsto p \circ R$ between `NondegUnitaryQYBE X` and
`InvolutiveNondegenerateYBESolution X`. -/
def nondegUnitaryQYBEEquivInvolutiveNondegYBE (X : Type*) :
    NondegUnitaryQYBE X ≃ InvolutiveNondegenerateYBESolution X where
  toFun R :=
    have hnd := (isRightLeftNondegenerate_iff_isLeftRightNondegenerate_swap_comp R).mp
      R.isRightLeftNondegenerate'
    ⟨Prod.swap ∘ R, (isQYBESolution_iff_isYBESolution_swap_comp R).mp R.isQYBESolution',
      (isUnitary_iff_involutive_swap_comp R).mp R.isUnitary', hnd.1, hnd.2⟩
  invFun r :=
    have hnd : IsLeftRightNondegenerate r := ⟨r.bijective_left', r.bijective_right'⟩
    ⟨Prod.swap ∘ r, (isYBESolution_iff_isQYBESolution_swap_comp r).mp r.isYBESolution,
      (isUnitary_swap_comp_iff_involutive r).mpr r.involutive',
      (isLeftRightNondegenerate_iff_swap_comp_rightLeft r).mp hnd⟩
  left_inv R := NondegUnitaryQYBE.ext fun p ↦ Prod.swap_swap (R p)
  right_inv r := InvolutiveNondegenerateYBESolution.ext fun p ↦ Prod.swap_swap (r p)

@[simp, grind =] theorem nondegUnitaryQYBEEquivInvolutiveNondegYBE_apply {X : Type*}
    (R : NondegUnitaryQYBE X) (p : X × X) :
    nondegUnitaryQYBEEquivInvolutiveNondegYBE X R p = Prod.swap (R p) := by rfl

@[simp, grind =] theorem nondegUnitaryQYBEEquivInvolutiveNondegYBE_symm_apply {X : Type*}
    (r : InvolutiveNondegenerateYBESolution X) (p : X × X) :
    (nondegUnitaryQYBEEquivInvolutiveNondegYBE X).symm r p = Prod.swap (r p) := by rfl

/-- Explicit coordinatewise characterization of non-degenerate unitary QYBE solutions
$R(x, y) = (x^y, {}^x y)$ in terms of `qybeExp R` ($x^y$) and `qybeAct R` (${}^x y$). -/
theorem isNondegUnitaryQYBE_iff_six_eqs {X : Type*} (R : X × X → X × X) :
    (IsQYBESolution R ∧ IsRightLeftNondegenerate R ∧ IsUnitary R) ↔
      ((∀ y : X, Function.Bijective (fun x ↦ qybeExp R x y)) ∧
        (∀ x : X, Function.Bijective (fun y ↦ qybeAct R x y))) ∧
      ((∀ x y : X, qybeAct R (qybeAct R x y) (qybeExp R x y) = x) ∧
        (∀ x y : X, qybeExp R (qybeAct R x y) (qybeExp R x y) = y)) ∧
      ((∀ x y z : X, qybeExp R (qybeExp R x y) z =
          qybeExp R (qybeExp R x (qybeAct R y z)) (qybeExp R y z)) ∧
        (∀ x y z : X, qybeAct R (qybeExp R x (qybeAct R y z)) (qybeExp R y z) =
          qybeExp R (qybeAct R x y) (qybeAct R (qybeExp R x y) z)) ∧
        (∀ x y z : X, qybeAct R x (qybeAct R y z) =
          qybeAct R (qybeAct R x y) (qybeAct R (qybeExp R x y) z))) := by
  rw [isQYBESolution_iff_three_eqs, isRightLeftNondegenerate_iff, isUnitary_iff_two_eqs]
  simp only [qybeExp_apply, qybeAct_apply]
  tauto

end QuantumYBEAndUnitarity

section CycleSetsAndSingleEquationCriteria

/-- Inverse left-multiplication identities $x \cdot y^x = y$ and $(x \cdot y)^x = y$ in any cycle
set $X$, where $y^x = \sigma_x^{-1}(y)$. -/
theorem cycleSet_sigma_inv_identities {X : Type*} [CycleSet X] (x y : X) :
    CycleSet.sigma x ((CycleSet.sigma x).symm y) = y ∧
      (CycleSet.sigma x).symm (CycleSet.sigma x y) = y :=
  ⟨(CycleSet.sigma x).apply_symm_apply y, (CycleSet.sigma x).symm_apply_apply y⟩

/-- Explicit component formulas $x^y = \sigma_y^{-1}(x)$, ${}^x y = x^y \cdot y$, and
$R(x, y) = (x^y, {}^x y)$ for Rump's QYBE map `CycleSet.toQYBE X` on a cycle set $X$. -/
theorem cycleSet_toQYBE_formulas {X : Type*} [CycleSet X] (x y : X) :
    qybeExp (CycleSet.toQYBE X) x y = (CycleSet.sigma y).symm x ∧
      qybeAct (CycleSet.toQYBE X) x y =
        CycleSet.sigma (qybeExp (CycleSet.toQYBE X) x y) y ∧
      CycleSet.toQYBE X (x, y) =
        ((CycleSet.sigma y).symm x, CycleSet.sigma ((CycleSet.sigma y).symm x) y) :=
  ⟨CycleSet.qybeExp_toQYBE x y, CycleSet.qybeAct_toQYBE x y, CycleSet.toQYBE_apply x y⟩

/-- Rump's bijective correspondence between cycle sets on $X$ and left non-degenerate unitary
set-theoretic solutions to the QYBE on $X$. -/
noncomputable def cycleSetEquivLeftNondegUnitaryQYBE (X : Type*) :
    CycleSet X ≃ LeftNondegenerateUnitaryQYBE X :=
  CycleSet.equivLeftNondegenerateUnitaryQYBE X

theorem cycleSetEquivLeftNondegUnitaryQYBE_def (X : Type*) :
    cycleSetEquivLeftNondegUnitaryQYBE X = CycleSet.equivLeftNondegenerateUnitaryQYBE X := by rfl

@[simp, grind =] theorem cycleSetEquivLeftNondegUnitaryQYBE_apply {X : Type*} (cs : CycleSet X) :
    cycleSetEquivLeftNondegUnitaryQYBE X cs = @CycleSet.toLeftNondegenerateUnitaryQYBE X cs := by
  rfl

@[simp, grind =] theorem cycleSetEquivLeftNondegUnitaryQYBE_symm_apply {X : Type*}
    (R : LeftNondegenerateUnitaryQYBE X) :
    (cycleSetEquivLeftNondegUnitaryQYBE X).symm R = R.toCycleSet := by rfl

/-- A left non-degenerate unitary QYBE solution need not be right-left non-degenerate. -/
theorem exists_leftNondegUnitaryQYBE_not_nondeg :
    ∃ R : LeftNondegenerateUnitaryQYBE ℤ, ¬ IsRightLeftNondegenerate R :=
  exists_leftNondegenerateUnitaryQYBE_not_isRightLeftNondegenerate

/-- Finite counterexample on `Bool`: a unitary left non-degenerate map $R$ can satisfy the third
QYBE coordinate identity without solving the QYBE. -/
theorem exists_unitary_leftNondeg_eq3_not_qybe :
    ∃ R : Bool × Bool → Bool × Bool,
      IsUnitary R ∧ IsLeftNondegenerateQYBE R ∧
        (∀ x y z : Bool, qybeAct R x (qybeAct R y z) =
          qybeAct R (qybeAct R x y) (qybeAct R (qybeExp R x y) z)) ∧
        ¬ IsQYBESolution R := by
  simpa only [qybeExp_apply, qybeAct_apply] using
    exists_isUnitary_bijective_exp_eq3_not_isQYBESolution

/-- Repaired single-equation QYBE criterion under left non-degeneracy: for any unitary left
non-degenerate map $R$, the first QYBE identity $(x^y)^z = (x^{({}^y z)})^{(y^z)}$ suffices for
`IsQYBESolution R`. -/
theorem qybe_of_unitary_leftNondeg_eq1 {X : Type*} {R : X × X → X × X}
    (hU : IsUnitary R) (hexp : IsLeftNondegenerateQYBE R)
    (heq1 : ∀ x y z : X, qybeExp R (qybeExp R x y) z =
      qybeExp R (qybeExp R x (qybeAct R y z)) (qybeExp R y z)) :
    IsQYBESolution R :=
  isQYBESolution_of_isUnitary_of_bijective_exp_eq1 hU hexp heq1

/-- Repaired single-equation QYBE criterion on finite carriers: for any unitary left non-degenerate
map $R$ on `[Finite X]`, the middle QYBE identity suffices for `IsQYBESolution R`. -/
theorem qybe_of_unitary_leftNondeg_finite_eq2 {X : Type*} [Finite X] {R : X × X → X × X}
    (hU : IsUnitary R) (hexp : IsLeftNondegenerateQYBE R)
    (heq2 : ∀ x y z : X, qybeAct R (qybeExp R x (qybeAct R y z)) (qybeExp R y z) =
      qybeExp R (qybeAct R x y) (qybeAct R (qybeExp R x y) z)) :
    IsQYBESolution R :=
  isQYBESolution_of_isUnitary_of_bijective_exp_of_finite_eq2 hU hexp heq2

/-- Repaired single-equation QYBE criterion under full non-degeneracy: if $R$ is unitary and
`IsRightLeftNondegenerate R`, then any single one of the three QYBE coordinate identities implies
`IsQYBESolution R`. -/
theorem qybe_of_unitary_nondeg_of_one_eq {X : Type*} {R : X × X → X × X}
    (hU : IsUnitary R) (hnd : IsRightLeftNondegenerate R)
    (hone :
      (∀ x y z : X, qybeExp R (qybeExp R x y) z =
        qybeExp R (qybeExp R x (qybeAct R y z)) (qybeExp R y z)) ∨
      (∀ x y z : X, qybeAct R (qybeExp R x (qybeAct R y z)) (qybeExp R y z) =
        qybeExp R (qybeAct R x y) (qybeAct R (qybeExp R x y) z)) ∨
      (∀ x y z : X, qybeAct R x (qybeAct R y z) =
        qybeAct R (qybeAct R x y) (qybeAct R (qybeExp R x y) z))) :
    IsQYBESolution R := by
  have hnd' := (isRightLeftNondegenerate_iff R).mp hnd
  rcases hone with h1 | h2 | h3
  · exact isQYBESolution_of_isUnitary_of_bijective_exp_eq1 hU hnd'.1 h1
  · exact isQYBESolution_of_isUnitary_of_bijective_exp_of_injective_act_eq2 hU hnd'.1
      (fun x ↦ (hnd'.2 x).1) h2
  · exact isQYBESolution_of_isUnitary_of_bijective_act_eq3 hU hnd'.2 h3

/-- Three-equation characterization of braid YBE solutions $r(x, y) = (\lambda_x(y), \tau_y(x))$ in
terms of `ybeLeft r` ($\lambda$) and `ybeRight r` ($\tau$). -/
theorem isYBESolution_iff_lambda_tau_eqs {X : Type*} (r : X × X → X × X) :
    IsYBESolution r ↔
      (∀ x y z : X, ybeRight r x (ybeRight r y z) =
        ybeRight r (ybeRight r x y) (ybeRight r (ybeLeft r y x) z)) ∧
      (∀ x y z : X, ybeLeft r (ybeRight r (ybeLeft r y z) x) (ybeRight r z y) =
        ybeRight r (ybeLeft r (ybeRight r y x) z) (ybeLeft r x y)) ∧
      (∀ x y z : X, ybeLeft r x (ybeLeft r y z) =
        ybeLeft r (ybeLeft r x y) (ybeLeft r (ybeRight r y x) z)) :=
  isYBESolution_iff_three_eqs r

/-- Finite counterexample on `Bool`: an involutive map $r$ without non-degeneracy can satisfy the
middle braid identity while failing `IsYBESolution r`. -/
theorem exists_involutive_middleEq_not_ybe :
    ∃ r : Bool × Bool → Bool × Bool,
      Function.Involutive r ∧
        (∀ x y z : Bool, ybeLeft r (ybeRight r (ybeLeft r y z) x) (ybeRight r z y) =
          ybeRight r (ybeLeft r (ybeRight r y x) z) (ybeLeft r x y)) ∧
        ¬ IsYBESolution r :=
  exists_involutive_eq2_not_isYBESolution

/-- Repaired single-equation braid YBE criterion: if $r$ is involutive and non-degenerate
(`IsLeftRightNondegenerate r`), then any single one of the three $\lambda$/$\tau$ identities
implies `IsYBESolution r`. -/
theorem ybe_of_involutive_nondeg_of_one_eq {X : Type*} {r : X × X → X × X}
    (hr : Function.Involutive r) (hnd : IsLeftRightNondegenerate r)
    (hone :
      (∀ x y z : X, ybeRight r x (ybeRight r y z) =
        ybeRight r (ybeRight r x y) (ybeRight r (ybeLeft r y x) z)) ∨
      (∀ x y z : X, ybeLeft r (ybeRight r (ybeLeft r y z) x) (ybeRight r z y) =
        ybeRight r (ybeLeft r (ybeRight r y x) z) (ybeLeft r x y)) ∨
      (∀ x y z : X, ybeLeft r x (ybeLeft r y z) =
        ybeLeft r (ybeLeft r x y) (ybeLeft r (ybeRight r y x) z))) :
    IsYBESolution r :=
  isYBESolution_of_involutive_of_isLeftRightNondegenerate_of_one_eq hr hnd hone

/-- One-sided sufficiency of the first braid identity for an involutive map with bijective right
maps $\tau_y$. -/
theorem ybe_of_involutive_bijective_right_eq1 {X : Type*} {r : X × X → X × X}
    (hr : Function.Involutive r) (hrho : ∀ y : X, Function.Bijective (ybeRight r y))
    (heq1 : ∀ x y z : X, ybeRight r x (ybeRight r y z) =
      ybeRight r (ybeRight r x y) (ybeRight r (ybeLeft r y x) z)) :
    IsYBESolution r :=
  isYBESolution_of_involutive_of_bijective_right_eq1 hr hrho heq1

/-- One-sided sufficiency of the third braid identity for an involutive map with bijective left
maps $\lambda_x$. -/
theorem ybe_of_involutive_bijective_left_eq3 {X : Type*} {r : X × X → X × X}
    (hr : Function.Involutive r) (hlam : ∀ x : X, Function.Bijective (ybeLeft r x))
    (heq3 : ∀ x y z : X, ybeLeft r x (ybeLeft r y z) =
      ybeLeft r (ybeLeft r x y) (ybeLeft r (ybeRight r y x) z)) :
    IsYBESolution r :=
  isYBESolution_of_involutive_of_bijective_left_eq3 hr hlam heq3

end CycleSetsAndSingleEquationCriteria

section NondegenerateCycleSetsAndDualSolutions

/-- For any cycle set $X$, the following are equivalent: (1) $X$ is non-degenerate, (2) Rump's QYBE
solution `CycleSet.toQYBE X` is right-left non-degenerate, and (3) there exists a dual operation
$\odot$ on $X$. -/
theorem cycleSet_isNondegenerate_tfae (X : Type*) [CycleSet X] :
    List.TFAE [CycleSet.IsNondegenerate X, IsRightLeftNondegenerate (CycleSet.toQYBE X),
      ∃ dual : X → X → X, CycleSet.IsDualOp X dual] :=
  CycleSet.isNondegenerate_tfae X

/-- Uniqueness of the dual operation on a non-degenerate cycle set: any operation `dual` satisfying
`CycleSet.IsDualOp X dual` equals `CycleSet.dualOp X`. -/
theorem eq_dualOp_of_isDualOp {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    {dual : X → X → X} (hd : CycleSet.IsDualOp X dual) :
    dual = CycleSet.dualOp X := by
  have hd1 := ((CycleSet.isDualOp_iff X dual).mp hd).1
  funext x y
  let z := CycleSet.dualOp X x y
  let w := (CycleSet.sigma z).symm x
  have hzw : CycleSet.sigma z w = x := (CycleSet.sigma z).apply_symm_apply x
  have hwz : CycleSet.sigma w z = y := by
    have hact : (CycleSet.toQYBE X (x, z)).2 = y := CycleSet.act_dualOp X x y
    simpa only [CycleSet.toQYBE_apply] using hact
  have h := hd1 z w
  rwa [hzw, hwz] at h

/-- Bijective correspondence between non-degenerate cycle sets on $X$ and non-degenerate unitary
solutions to the QYBE on $X$. -/
noncomputable def nondegCycleSetEquivNondegUnitaryQYBE (X : Type*) :
    NondegenerateCycleSet X ≃ NondegUnitaryQYBE X :=
  NondegenerateCycleSet.equivNondegUnitaryQYBE X

theorem nondegCycleSetEquivNondegUnitaryQYBE_def (X : Type*) :
    nondegCycleSetEquivNondegUnitaryQYBE X = NondegenerateCycleSet.equivNondegUnitaryQYBE X := by
  rfl

@[simp, grind =] theorem nondegCycleSetEquivNondegUnitaryQYBE_apply {X : Type*}
    (cs : NondegenerateCycleSet X) :
    nondegCycleSetEquivNondegUnitaryQYBE X cs = cs.toNondegUnitaryQYBE := by rfl

@[simp, grind =] theorem nondegCycleSetEquivNondegUnitaryQYBE_symm_apply {X : Type*}
    (R : NondegUnitaryQYBE X) :
    (nondegCycleSetEquivNondegUnitaryQYBE X).symm R =
      NondegenerateCycleSet.ofNondegUnitaryQYBE R := by rfl

/-- For any non-degenerate cycle set $(X, \cdot)$ and any dual operation `dual` satisfying
`CycleSet.IsDualOp X dual`, `dual` defines a non-degenerate cycle set multiplication on $X$. -/
theorem isNondegenerateCycleSetMul_of_isDualOp {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    {dual : X → X → X} (hd : CycleSet.IsDualOp X dual) :
    IsNondegenerateCycleSetMul dual := by
  rw [eq_dualOp_of_isDualOp hd]
  exact CycleSet.isNondegenerateCycleSetMul_dualOp X

/-- Pointwise formula $R^\odot(x, y) = ({}^y x, y^x) = (p \circ R \circ p)(x, y)$ for the QYBE
solution of the dual cycle set `CycleSet.dualCycleSet X`. -/
theorem dualCycleSet_toQYBE_apply {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    (x y : X) :
    @CycleSet.toQYBE X (CycleSet.dualCycleSet X).toCycleSet (x, y) =
      (qybeAct (CycleSet.toQYBE X) y x, qybeExp (CycleSet.toQYBE X) y x) := by
  have h := congrFun (CycleSet.toQYBE_dualCycleSet X) (x, y)
  rw [qybeAct_apply, qybeExp_apply]
  exact h.trans (by
    dsimp only [Function.comp_apply, Prod.swap_prod_mk]
    rcases CycleSet.toQYBE X (y, x) with ⟨_, _⟩; rfl)

/-- Dual set-theoretic braid YBE map $r^\odot = p \circ r \circ p$. -/
def dualYBE {X : Type*} (r : X × X → X × X) : X × X → X × X := Prod.swap ∘ r ∘ Prod.swap
theorem dualYBE_def {X : Type*} (r : X × X → X × X) :
    dualYBE r = Prod.swap ∘ r ∘ Prod.swap := by rfl
@[simp, grind =] theorem dualYBE_apply {X : Type*} (r : X × X → X × X) (x y : X) :
    dualYBE r (x, y) = Prod.swap (r (y, x)) := by rfl

/-- Dual set-theoretic QYBE map $R^\odot = p \circ R \circ p$. -/
def dualQYBE {Y : Type*} (R : Y × Y → Y × Y) : Y × Y → Y × Y := Prod.swap ∘ R ∘ Prod.swap
theorem dualQYBE_def {Y : Type*} (R : Y × Y → Y × Y) :
    dualQYBE R = Prod.swap ∘ R ∘ Prod.swap := by rfl
@[simp, grind =] theorem dualQYBE_apply {Y : Type*} (R : Y × Y → Y × Y) (x y : Y) :
    dualQYBE R (x, y) = Prod.swap (R (y, x)) := by rfl

/-- If $(Y, R)$ is a non-degenerate unitary QYBE solution, then $(Y, p \circ R \circ p)$
(`dualQYBE R`) is also a non-degenerate unitary QYBE solution. -/
theorem isNondegUnitaryQYBE_dualQYBE {Y : Type*} {R : Y × Y → Y × Y}
    (hQ : IsQYBESolution R) (hnd : IsRightLeftNondegenerate R) (hU : IsUnitary R) :
    IsQYBESolution (dualQYBE R) ∧ IsRightLeftNondegenerate (dualQYBE R) ∧
      IsUnitary (dualQYBE R) := by
  let R₀ : NondegUnitaryQYBE Y := ⟨R, hQ, hU, hnd⟩
  let cs : NondegenerateCycleSet Y := (NondegenerateCycleSet.equivNondegUnitaryQYBE Y).symm R₀
  have hcs_eq : @CycleSet.toQYBE Y cs.toCycleSet = R := by
    have h := (NondegenerateCycleSet.equivNondegUnitaryQYBE Y).apply_symm_apply R₀
    funext p
    have hp := DFunLike.congr_fun h p
    simpa only [NondegenerateCycleSet.equivNondegUnitaryQYBE_apply,
      NondegenerateCycleSet.toNondegUnitaryQYBE_def, R₀, NondegUnitaryQYBE.mk_coe] using hp
  let csDual : NondegenerateCycleSet Y :=
    @CycleSet.dualCycleSet Y cs.toCycleSet cs.instIsNondegenerate
  have hdual_eq : (csDual.toNondegUnitaryQYBE : Y × Y → Y × Y) = dualQYBE R := by
    rw [NondegenerateCycleSet.toNondegUnitaryQYBE_def]
    exact (@CycleSet.toQYBE_dualCycleSet Y cs.toCycleSet cs.instIsNondegenerate).trans
      (by rw [hcs_eq, dualQYBE_def])
  rw [← hdual_eq]
  exact ⟨csDual.toNondegUnitaryQYBE.isQYBESolution',
    csDual.toNondegUnitaryQYBE.isRightLeftNondegenerate',
    csDual.toNondegUnitaryQYBE.isUnitary'⟩

/-- If $(Y, R)$ is a non-degenerate unitary QYBE solution, then $(Y, R \circ p)$ is a
non-degenerate involutive solution to the braid YBE. -/
theorem isNondegInvolutiveYBE_comp_swap {Y : Type*} {R : Y × Y → Y × Y}
    (hQ : IsQYBESolution R) (hnd : IsRightLeftNondegenerate R) (hU : IsUnitary R) :
    IsNondegenerateYBESolution (R ∘ Prod.swap) ∧ IsInvolutiveYBESolution (R ∘ Prod.swap) := by
  obtain ⟨hQ', hnd', hU'⟩ := isNondegUnitaryQYBE_dualQYBE hQ hnd hU
  have heq : Prod.swap ∘ dualQYBE R = R ∘ Prod.swap := by
    funext p; simp [dualQYBE_def]
  have hybe : IsYBESolution (R ∘ Prod.swap) :=
    heq ▸ (isQYBESolution_iff_isYBESolution_swap_comp (dualQYBE R)).mp hQ'
  have hlr : IsLeftRightNondegenerate (R ∘ Prod.swap) :=
    heq ▸ (isRightLeftNondegenerate_iff_isLeftRightNondegenerate_swap_comp (dualQYBE R)).mp hnd'
  have hinv : Function.Involutive (R ∘ Prod.swap) :=
    heq ▸ (isUnitary_iff_involutive_swap_comp (dualQYBE R)).mp hU'
  exact ⟨(isNondegenerateYBESolution_iff_and _).mpr ⟨hybe, hlr⟩,
    (isInvolutiveYBESolution_iff _).mpr ⟨hybe, hinv⟩⟩

/-- If $(X, r)$ is a non-degenerate involutive braid YBE solution, then $(X, r \circ p)$ is a
non-degenerate unitary solution to the QYBE. -/
theorem isNondegUnitaryQYBE_comp_swap {X : Type*} {r : X × X → X × X}
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) :
    IsQYBESolution (r ∘ Prod.swap) ∧ IsRightLeftNondegenerate (r ∘ Prod.swap) ∧
      IsUnitary (r ∘ Prod.swap) := by
  have hnd' := (isNondegenerateYBESolution_iff_and r).mp hnd
  have hinv' := (isInvolutiveYBESolution_iff r).mp hinv
  have hprQ : IsQYBESolution (Prod.swap ∘ r) :=
    (isYBESolution_iff_isQYBESolution_swap_comp r).mp hnd'.1
  have hprND : IsRightLeftNondegenerate (Prod.swap ∘ r) :=
    (isLeftRightNondegenerate_iff_swap_comp_rightLeft r).mp hnd'.2
  have hprU : IsUnitary (Prod.swap ∘ r) :=
    (isUnitary_swap_comp_iff_involutive r).mpr hinv'.2
  have heq : dualQYBE (Prod.swap ∘ r) = r ∘ Prod.swap := by
    funext p; simp [dualQYBE_def]
  simpa only [heq] using isNondegUnitaryQYBE_dualQYBE hprQ hprND hprU

/-- If $(X, r)$ is a non-degenerate involutive braid YBE solution, then $(X, p \circ r \circ p)$
(`dualYBE r`) is also a non-degenerate involutive braid YBE solution. -/
theorem isNondegInvolutiveYBE_dualYBE {X : Type*} {r : X × X → X × X}
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) :
    IsNondegenerateYBESolution (dualYBE r) ∧ IsInvolutiveYBESolution (dualYBE r) := by
  obtain ⟨hQ, hRL, hU⟩ := isNondegUnitaryQYBE_comp_swap hnd hinv
  have heq : Prod.swap ∘ (r ∘ Prod.swap) = dualYBE r := rfl
  have hybe : IsYBESolution (dualYBE r) :=
    heq ▸ (isQYBESolution_iff_isYBESolution_swap_comp (r ∘ Prod.swap)).mp hQ
  have hlr : IsLeftRightNondegenerate (dualYBE r) :=
    heq ▸ (isRightLeftNondegenerate_iff_isLeftRightNondegenerate_swap_comp (r ∘ Prod.swap)).mp hRL
  have hi : Function.Involutive (dualYBE r) :=
    heq ▸ (isUnitary_iff_involutive_swap_comp (r ∘ Prod.swap)).mp hU
  exact ⟨(isNondegenerateYBESolution_iff_and _).mpr ⟨hybe, hlr⟩,
    (isInvolutiveYBESolution_iff _).mpr ⟨hybe, hi⟩⟩

/-- Combined statement of the dual and swap transfers between non-degenerate involutive braid YBE
solutions $(X, r)$ and non-degenerate unitary QYBE solutions $(Y, R)$. -/
theorem dual_and_swap_ybe_qybe {X Y : Type*} {r : X × X → X × X} {R : Y × Y → Y × Y}
    (hr_nd : IsNondegenerateYBESolution r) (hr_inv : IsInvolutiveYBESolution r)
    (hR_q : IsQYBESolution R) (hR_nd : IsRightLeftNondegenerate R) (hR_u : IsUnitary R) :
    (IsNondegenerateYBESolution (Prod.swap ∘ r ∘ Prod.swap) ∧
      IsInvolutiveYBESolution (Prod.swap ∘ r ∘ Prod.swap)) ∧
    (IsNondegenerateYBESolution (R ∘ Prod.swap) ∧
      IsInvolutiveYBESolution (R ∘ Prod.swap)) ∧
    (IsQYBESolution (r ∘ Prod.swap) ∧ IsRightLeftNondegenerate (r ∘ Prod.swap) ∧
      IsUnitary (r ∘ Prod.swap)) ∧
    (IsQYBESolution (Prod.swap ∘ R ∘ Prod.swap) ∧
      IsRightLeftNondegenerate (Prod.swap ∘ R ∘ Prod.swap) ∧
      IsUnitary (Prod.swap ∘ R ∘ Prod.swap)) :=
  ⟨by simpa only [← dualYBE_def] using isNondegInvolutiveYBE_dualYBE hr_nd hr_inv,
    isNondegInvolutiveYBE_comp_swap hR_q hR_nd hR_u,
    isNondegUnitaryQYBE_comp_swap hr_nd hr_inv,
    by simpa only [← dualQYBE_def] using isNondegUnitaryQYBE_dualQYBE hR_q hR_nd hR_u⟩

end NondegenerateCycleSetsAndDualSolutions

end Papers.arxiv_2106_05149
