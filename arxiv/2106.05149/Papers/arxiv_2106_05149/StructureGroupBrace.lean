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

public import Papers.arxiv_2106_05149.CycleGroupsLinear
public import Papers.arxiv_2106_05149.QuantumYBECycleSets
public import Papers.arxiv_2106_05149.StructureGroup

/-!
# The Structure Group as a Left Brace and Adjoint Equivalence

Formalization of the second part of Section 4.2 (Lemma 4.2.6 through Proposition 4.2.10) of
Bhandari, Córdoba Esteve, Henderson, and Warrander, *On the extraordinary construction of cycle
sets by Wolfgang Rump* (`main.tex`, lines 1353–1428), proving
Proposition 2.5(b) of Etingof--Schedler--Soloviev (`structureGroupPi_bijective`), Theorems 2.4–2.5
of Etingof--Schedler--Soloviev (`phiMap_injective`, `phiMap_range_eq_closure`, `lambdaExt`,
`phiMap_range_eq_graph`), Theorem 4.4 of Cedó--Jespers--Okniński (`StructureGroupBrace`,
`structureGroupLeftBrace`, `structureGroupLeftBrace_ybe_restrict`), and the isomorphism with the
adjoint group of the linear extension $\mathbb{Z}^{(X)}$ (`structureGroupRightBraceAdjointEquiv`).
All declarations sit inside `namespace Papers.arxiv_2106_05149` and are proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2106_05149.structureGroupPi_bijective`,
  `Papers.arxiv_2106_05149.structureGroupPiEquiv`: bijectivity of $\pi : G_X \to
  \mathbb{Z}^{(X)}$.
- `Papers.arxiv_2106_05149.phiMap_injective`,
  `Papers.arxiv_2106_05149.phiMap_rangeMulEquiv`,
  `Papers.arxiv_2106_05149.phiMap_range_eq_closure`, `Papers.arxiv_2106_05149.lambdaExt`,
  `Papers.arxiv_2106_05149.phiMap_range_eq_graph`: embedding $G_X \hookrightarrow M_X$ and graph
  characterization $\phi(G_X) = \{(t, \lambda_t)\}$.
- `Papers.arxiv_2106_05149.StructureGroupBrace`,
  `Papers.arxiv_2106_05149.structureGroupLeftBrace`,
  `Papers.arxiv_2106_05149.structureGroupLeftBrace_ybe_restrict`: left brace structure on $G_X$
  recovering $(X, r)$ on generators.
- `Papers.arxiv_2106_05149.structureGroupPi_mul_rightBrace`,
  `Papers.arxiv_2106_05149.structureGroupRightBraceOpLeftBraceEquiv`,
  `Papers.arxiv_2106_05149.structureGroupRightBraceAdjointEquiv`: isomorphism with the opposite
  left brace and adjoint group of the linear extension $\mathbb{Z}^{(X)}$.

## Source correspondence (`main.tex`, lines 1353–1428)

- Lem 4.2.6 (lines 1353–1361): `structureGroupPi_bijective`, `structureGroupPiEquiv`.
- Thm 4.2.7 (lines 1365–1378): `phiMap_injective`, `phiMap_rangeMulEquiv`,
  `phiMap_range_eq_closure`, `lambdaExt`, `phiMap_range_eq_graph`.
- Thm 4.2.8 (lines 1382–1397): `StructureGroupBrace`, `structureGroupLeftBrace`.
- Cor 4.2.9 (lines 1401–1409): `structureGroupLeftBrace_ybe_restrict`.
- Prop 4.2.10 (lines 1413–1427): `structureGroupPi_mul_rightBrace`,
  `structureGroupRightBraceOpLeftBraceEquiv`, `structureGroupRightBraceAdjointEquiv`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_05149

open YangBaxter hiding StructureGroup

/-! ### Lemma 4.2.6: Bijectivity of `π : G_X → ℤ^{(X)}` -/

section PiBijective

private noncomputable def toInvolutiveNondeg {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) :
    InvolutiveNondegenerateYBESolution X :=
  ⟨r, hnd.1, hinv.2, hnd.2.1, hnd.2.2⟩

private noncomputable def rCycleSet {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) :
    NondegenerateCycleSet X :=
  (toInvolutiveNondeg r hnd hinv).toNondegenerateCycleSet

private noncomputable def pPerm {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r)
    (a : X →₀ ℤ) : Equiv.Perm X :=
  let cs := rCycleSet r hnd hinv
  let _ : CycleSet X := cs.toCycleSet
  let _ : CycleSet.IsNondegenerate X := cs.instIsNondegenerate
  ((linearExtPerm X a : CycleSet.permGroup X) : Equiv.Perm X)⁻¹

private lemma pPerm_zero {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) :
    pPerm r hnd hinv 0 = 1 := by
  let cs := rCycleSet r hnd hinv
  let _ : CycleSet X := cs.toCycleSet
  let _ : CycleSet.IsNondegenerate X := cs.instIsNondegenerate
  change ((linearExtPerm X 0 : CycleSet.permGroup X) : Equiv.Perm X)⁻¹ = 1
  rw [linearExtPerm_zero]; simp

private lemma pPerm_single_one {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) (x : X) :
    pPerm r hnd hinv (Finsupp.single x 1) = ybeLeftPerm r hnd x := by
  let cs := rCycleSet r hnd hinv
  let _ : CycleSet X := cs.toCycleSet
  let _ : CycleSet.IsNondegenerate X := cs.instIsNondegenerate
  change ((linearExtPerm X (Finsupp.single x 1) : CycleSet.permGroup X) : Equiv.Perm X)⁻¹ = _
  rw [linearExtPerm_single_one]
  ext y
  change (@CycleSet.sigma X (toInvolutiveNondeg r hnd hinv).toNondegenerateCycleSet.toCycleSet
    x)⁻¹ y = (ybeLeftPerm r hnd x) y
  rw [@InvolutiveNondegenerateYBESolution.toNondegenerateCycleSet_sigma X
    (toInvolutiveNondeg r hnd hinv) x, InvolutiveNondegenerateYBESolution.sigmaPerm_def]
  change Equiv.symm (Equiv.symm ((toInvolutiveNondeg r hnd hinv).leftPerm x)) y =
    (ybeLeftPerm r hnd x) y
  rw [Equiv.symm_symm, InvolutiveNondegenerateYBESolution.leftPerm_apply, ybeLeftPerm_apply]
  rfl

private noncomputable def lCircle {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r)
    (a b : X →₀ ℤ) : X →₀ ℤ :=
  a + Finsupp.domCongr (pPerm r hnd hinv a) b

private noncomputable def lCircleInv {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r)
    (a : X →₀ ℤ) : X →₀ ℤ :=
  -Finsupp.domCongr (pPerm r hnd hinv a).symm a

private lemma pPerm_lCircle {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r)
    (a b : X →₀ ℤ) :
    pPerm r hnd hinv (lCircle r hnd hinv a b) =
      pPerm r hnd hinv a * pPerm r hnd hinv b := by
  let cs := rCycleSet r hnd hinv
  let _ : CycleSet X := cs.toCycleSet
  let _ : CycleSet.IsNondegenerate X := cs.instIsNondegenerate
  let g : CycleSet.permGroup X := linearExtPerm X a
  have hact : finsuppAct g (Finsupp.domCongr (pPerm r hnd hinv a) b) = b := by
    rw [finsuppAct_def]
    have hm : (MulAction.toPerm g : Equiv.Perm X) = (g : Equiv.Perm X) := Equiv.ext fun _ ↦ rfl
    change Finsupp.domCongr (MulAction.toPerm g) (Finsupp.domCongr (g : Equiv.Perm X)⁻¹ b) = b
    rw [hm, ← AddEquiv.trans_apply, Finsupp.domCongr_trans]
    have htr : (g : Equiv.Perm X)⁻¹.trans (g : Equiv.Perm X) = Equiv.refl X := by
      ext z; simp [Equiv.Perm.inv_def]
    rw [htr, Finsupp.domCongr_refl, AddEquiv.refl_apply]
  change ((linearExtPerm X (a + Finsupp.domCongr (pPerm r hnd hinv a) b) :
      CycleSet.permGroup X) : Equiv.Perm X)⁻¹ = _
  rw [linearExtPerm_add, hact, Subgroup.coe_mul, mul_inv_rev]; rfl

private lemma lCircle_zero_left {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r)
    (b : X →₀ ℤ) : lCircle r hnd hinv 0 b = b := by
  simp [lCircle, pPerm_zero, Equiv.Perm.one_def]

private lemma lCircle_zero_right {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r)
    (a : X →₀ ℤ) : lCircle r hnd hinv a 0 = a := by
  simp [lCircle]

private lemma lCircle_assoc {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r)
    (a b c : X →₀ ℤ) :
    lCircle r hnd hinv (lCircle r hnd hinv a b) c =
      lCircle r hnd hinv a (lCircle r hnd hinv b c) := by
  simp only [lCircle, map_add, add_assoc]
  congr 2
  rw [← AddEquiv.trans_apply, Finsupp.domCongr_trans, ← Equiv.Perm.mul_def]
  congr 2
  exact pPerm_lCircle r hnd hinv a b

private lemma lCircle_inv_right {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r)
    (a : X →₀ ℤ) : lCircle r hnd hinv a (lCircleInv r hnd hinv a) = 0 := by
  simp only [lCircle, lCircleInv, map_neg, ← Equiv.Perm.inv_def]
  rw [← AddEquiv.trans_apply, Finsupp.domCongr_trans]
  have htr : (pPerm r hnd hinv a)⁻¹.trans (pPerm r hnd hinv a) = Equiv.refl X := by
    ext z; simp [Equiv.Perm.inv_def]
  rw [htr, Finsupp.domCongr_refl, AddEquiv.refl_apply, add_neg_cancel]

private lemma lCircle_right_cancel {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r)
    {u v d : X →₀ ℤ} (h : lCircle r hnd hinv u d = lCircle r hnd hinv v d) : u = v := by
  have h' := congr_arg (fun z ↦ lCircle r hnd hinv z (lCircleInv r hnd hinv d)) h
  simpa only [lCircle_assoc, lCircle_inv_right, lCircle_zero_right] using h'

private noncomputable def stepList {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) :
    (X →₀ ℤ) → List X → StructureGroup r
  | _, [] => 1
  | a, x :: xs =>
    structureGroupGen r ((pPerm r hnd hinv a).symm x) *
      stepList r hnd hinv (a + Finsupp.single x 1) xs

private lemma stepList_perm {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r)
    {l₁ l₂ : List X} (hl : l₁.Perm l₂) (a : X →₀ ℤ) :
    stepList r hnd hinv a l₁ = stepList r hnd hinv a l₂ := by
  revert a
  refine List.Perm.recOn hl (fun _ ↦ rfl)
    (fun x {_ _} _ ih a ↦ by simp only [stepList]; rw [ih])
    (fun x y l a ↦ ?_)
    (fun _ _ ih₁ ih₂ a ↦ (ih₁ a).trans (ih₂ a))
  simp only [stepList]
  have hsum : a + Finsupp.single y 1 + Finsupp.single x 1 =
      a + Finsupp.single x 1 + Finsupp.single y 1 := add_right_comm a _ _
  have h1 : (pPerm r hnd hinv (a + Finsupp.single y 1)).symm x =
      (ybeLeftPerm r hnd ((pPerm r hnd hinv a).symm y)).symm ((pPerm r hnd hinv a).symm x) := by
    have hxy : a + Finsupp.single y 1 =
        lCircle r hnd hinv a (Finsupp.single ((pPerm r hnd hinv a).symm y) 1) := by
      simp [lCircle]
    rw [hxy, pPerm_lCircle, pPerm_single_one, ← Equiv.Perm.inv_def, mul_inv_rev,
      Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.Perm.inv_def]
  have h2 : (pPerm r hnd hinv (a + Finsupp.single x 1)).symm y =
      (ybeLeftPerm r hnd ((pPerm r hnd hinv a).symm x)).symm ((pPerm r hnd hinv a).symm y) := by
    have hyx : a + Finsupp.single x 1 =
        lCircle r hnd hinv a (Finsupp.single ((pPerm r hnd hinv a).symm x) 1) := by
      simp [lCircle]
    rw [hyx, pPerm_lCircle, pPerm_single_one, ← Equiv.Perm.inv_def, mul_inv_rev,
      Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.Perm.inv_def]
  rw [← mul_assoc, ← mul_assoc, h1, h2, hsum,
    structureGroupGen_mul_ybeLeftPerm_symm r hnd hinv
      ((pPerm r hnd hinv a).symm y) ((pPerm r hnd hinv a).symm x)]

private noncomputable def stepMultiset {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r)
    (a : X →₀ ℤ) (m : Multiset X) : StructureGroup r :=
  Quot.liftOn m (stepList r hnd hinv a)
    fun _ _ h ↦ stepList_perm r hnd hinv h a

private lemma stepMultiset_zero {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) (a : X →₀ ℤ) :
    stepMultiset r hnd hinv a 0 = 1 :=
  rfl

private lemma stepMultiset_cons {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r)
    (a : X →₀ ℤ) (x : X) (m : Multiset X) :
    stepMultiset r hnd hinv a (x ::ₘ m) =
      structureGroupGen r ((pPerm r hnd hinv a).symm x) *
        stepMultiset r hnd hinv (a + Finsupp.single x 1) m := by
  induction m using Quotient.inductionOn with
  | _ l => rfl

private noncomputable def multisetToInt {X : Type*} (m : Multiset X) : X →₀ ℤ :=
  (m.map fun x ↦ Finsupp.single x (1 : ℤ)).sum

private lemma multisetToInt_zero {X : Type*} : multisetToInt (0 : Multiset X) = 0 := rfl

private lemma multisetToInt_cons {X : Type*} (x : X) (m : Multiset X) :
    multisetToInt (x ::ₘ m) = Finsupp.single x 1 + multisetToInt m := by
  simp [multisetToInt]

private lemma multisetToInt_add {X : Type*} (m₁ m₂ : Multiset X) :
    multisetToInt (m₁ + m₂) = multisetToInt m₁ + multisetToInt m₂ := by
  simp [multisetToInt, Multiset.map_add, Multiset.sum_add]

private lemma stepMultiset_add {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r)
    (a : X →₀ ℤ) (m₁ m₂ : Multiset X) :
    stepMultiset r hnd hinv a (m₁ + m₂) =
      stepMultiset r hnd hinv a m₁ * stepMultiset r hnd hinv (a + multisetToInt m₁) m₂ := by
  revert a
  induction m₁ using Multiset.induction_on with
  | empty => intro a; simp [stepMultiset_zero, multisetToInt_zero]
  | cons x m₁ ih =>
    intro a
    rw [Multiset.cons_add, stepMultiset_cons, stepMultiset_cons, ih, multisetToInt_cons,
      ← add_assoc, mul_assoc]

private noncomputable def natToInt {X : Type*} : (X →₀ ℕ) →+ (X →₀ ℤ) :=
  Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

private lemma natToInt_single {X : Type*} (x : X) (n : ℕ) :
    natToInt (Finsupp.single x n) = Finsupp.single x (n : ℤ) :=
  Finsupp.mapRange_single (hf := rfl)

private lemma multisetToInt_toMultiset {X : Type*} (b : X →₀ ℕ) :
    multisetToInt b.toMultiset = natToInt b := by
  refine Finsupp.induction_linear b (by simp [multisetToInt_zero])
    (fun b₁ b₂ h₁ h₂ ↦ by rw [Finsupp.toMultiset_add, multisetToInt_add, h₁, h₂, map_add])
    fun x n ↦ ?_
  rw [Finsupp.toMultiset_single, natToInt_single]
  induction n with
  | zero => simp [multisetToInt_zero]
  | succ k ih =>
    rw [succ_nsmul, multisetToInt_add, ih, multisetToInt, Multiset.map_singleton,
      Multiset.sum_singleton, Nat.cast_add, Nat.cast_one, Finsupp.single_add, add_comm]

private noncomputable def stepNat {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r)
    (a : X →₀ ℤ) (b : X →₀ ℕ) : StructureGroup r :=
  stepMultiset r hnd hinv a b.toMultiset

private lemma stepNat_add {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r)
    (a : X →₀ ℤ) (b c : X →₀ ℕ) :
    stepNat r hnd hinv a (b + c) =
      stepNat r hnd hinv a b * stepNat r hnd hinv (a + natToInt b) c := by
  simp only [stepNat, Finsupp.toMultiset_add, stepMultiset_add, multisetToInt_toMultiset]

private noncomputable def finsuppPosPart {X : Type*} (a : X →₀ ℤ) : X →₀ ℕ :=
  Finsupp.mapRange Int.toNat rfl a

private noncomputable def finsuppNegPart {X : Type*} (a : X →₀ ℤ) : X →₀ ℕ :=
  Finsupp.mapRange (fun z : ℤ ↦ (-z).toNat) rfl a

private lemma natToInt_posPart_sub_negPart {X : Type*} (a : X →₀ ℤ) :
    natToInt (finsuppPosPart a) - natToInt (finsuppNegPart a) = a := by
  ext x
  change ((a x).toNat : ℤ) - ((-a x).toNat : ℤ) = a x
  omega

private noncomputable def piSection {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r)
    (a : X →₀ ℤ) : StructureGroup r :=
  stepNat r hnd hinv 0 (finsuppPosPart a) * (stepNat r hnd hinv a (finsuppNegPart a))⁻¹

private lemma piSection_eq_of_sub_eq {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r)
    {a : X →₀ ℤ} {u v : X →₀ ℕ} (huv : natToInt u - natToInt v = a) :
    piSection r hnd hinv a = stepNat r hnd hinv 0 u * (stepNat r hnd hinv a v)⁻¹ := by
  have hinj : Function.Injective (natToInt (X := X)) := fun b₁ b₂ h ↦ Finsupp.ext fun x ↦ by
    have hx := DFunLike.congr_fun h x
    simpa [natToInt] using hx
  have hsum : u + finsuppNegPart a = finsuppPosPart a + v := by
    apply hinj
    have hpn := natToInt_posPart_sub_negPart a
    rw [map_add, map_add]
    have heq : natToInt u - natToInt v =
        natToInt (finsuppPosPart a) - natToInt (finsuppNegPart a) :=
      huv.trans hpn.symm
    exact sub_eq_sub_iff_add_eq_add.mp heq
  have ha : a + natToInt v = natToInt u := by rw [← huv]; abel
  have hapn : a + natToInt (finsuppNegPart a) = natToInt (finsuppPosPart a) :=
    (eq_add_of_sub_eq (natToInt_posPart_sub_negPart a)).symm
  have h1 : stepNat r hnd hinv 0 u * stepNat r hnd hinv (natToInt u) (finsuppNegPart a) =
      stepNat r hnd hinv 0 (finsuppPosPart a) *
        stepNat r hnd hinv (natToInt (finsuppPosPart a)) v := by
    have ha1 := stepNat_add r hnd hinv 0 u (finsuppNegPart a)
    have ha2 := stepNat_add r hnd hinv 0 (finsuppPosPart a) v
    rw [zero_add] at ha1 ha2
    rw [← ha1, ← ha2, hsum]
  have h2 := stepNat_add r hnd hinv a v (finsuppNegPart a)
  rw [add_comm v (finsuppNegPart a), stepNat_add, ha, hapn] at h2
  have hmul : stepNat r hnd hinv 0 (finsuppPosPart a) *
      (stepNat r hnd hinv a (finsuppNegPart a))⁻¹ * stepNat r hnd hinv a v =
      stepNat r hnd hinv 0 u := by
    apply mul_right_cancel (b := stepNat r hnd hinv (natToInt u) (finsuppNegPart a))
    calc stepNat r hnd hinv 0 (finsuppPosPart a) *
          (stepNat r hnd hinv a (finsuppNegPart a))⁻¹ * stepNat r hnd hinv a v *
          stepNat r hnd hinv (natToInt u) (finsuppNegPart a)
        = stepNat r hnd hinv 0 (finsuppPosPart a) *
            ((stepNat r hnd hinv a (finsuppNegPart a))⁻¹ *
              (stepNat r hnd hinv a v * stepNat r hnd hinv (natToInt u) (finsuppNegPart a))) := by
          simp only [mul_assoc]
      _ = stepNat r hnd hinv 0 (finsuppPosPart a) *
            ((stepNat r hnd hinv a (finsuppNegPart a))⁻¹ *
              (stepNat r hnd hinv a (finsuppNegPart a) *
                stepNat r hnd hinv (natToInt (finsuppPosPart a)) v)) := by
          rw [h2]
      _ = stepNat r hnd hinv 0 (finsuppPosPart a) *
            stepNat r hnd hinv (natToInt (finsuppPosPart a)) v := by
          rw [inv_mul_cancel_left]
      _ = stepNat r hnd hinv 0 u * stepNat r hnd hinv (natToInt u) (finsuppNegPart a) := h1.symm
  exact eq_mul_inv_of_mul_eq hmul

private lemma piSection_zero {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) :
    piSection r hnd hinv 0 = 1 := by
  rw [piSection_eq_of_sub_eq r hnd hinv (u := 0) (v := 0) (by simp)]
  simp [stepNat, stepMultiset_zero]

private lemma stepMultiset_map_ybeLeftPerm {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r)
    (x : X) (a : X →₀ ℤ) (m : Multiset X) :
    stepMultiset r hnd hinv (lCircle r hnd hinv (Finsupp.single x 1) a)
      (m.map (ybeLeftPerm r hnd x)) = stepMultiset r hnd hinv a m := by
  revert a
  induction m using Multiset.induction_on with
  | empty => intro a; simp [stepMultiset_zero]
  | cons y m ih =>
    intro a
    rw [Multiset.map_cons, stepMultiset_cons, stepMultiset_cons]
    have hp : (pPerm r hnd hinv (lCircle r hnd hinv (Finsupp.single x 1) a)).symm
        (ybeLeftPerm r hnd x y) = (pPerm r hnd hinv a).symm y := by
      rw [pPerm_lCircle, pPerm_single_one, ← Equiv.Perm.inv_def, mul_inv_rev,
        Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    have hst : lCircle r hnd hinv (Finsupp.single x 1) a +
        Finsupp.single (ybeLeftPerm r hnd x y) 1 =
        lCircle r hnd hinv (Finsupp.single x 1) (a + Finsupp.single y 1) := by
      simp only [lCircle, pPerm_single_one, map_add, Finsupp.domCongr_apply,
        Finsupp.equivMapDomain_single, add_assoc]
    rw [hp, hst, ih]

private lemma structureGroupGen_mul_piSection {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r)
    (x : X) (a : X →₀ ℤ) :
    structureGroupGen r x * piSection r hnd hinv a =
      piSection r hnd hinv (lCircle r hnd hinv (Finsupp.single x 1) a) := by
  let σ := ybeLeftPerm r hnd x
  let u' := Finsupp.single x 1 + Finsupp.domCongr σ (finsuppPosPart a)
  let v' := Finsupp.domCongr σ (finsuppNegPart a)
  have huv : natToInt u' - natToInt v' = lCircle r hnd hinv (Finsupp.single x 1) a := by
    have hmap : ∀ c : X →₀ ℕ, natToInt (Finsupp.domCongr σ c) =
        Finsupp.domCongr σ (natToInt c) := fun c ↦ by
      ext z
      simp [natToInt, Finsupp.domCongr_apply, Finsupp.equivMapDomain]
    rw [map_add, hmap, hmap, lCircle, pPerm_single_one, natToInt_single, Nat.cast_one]
    have hpn := natToInt_posPart_sub_negPart a
    rw [← sub_add_cancel (natToInt (finsuppPosPart a)) (natToInt (finsuppNegPart a)), hpn]
    simp only [map_add]; abel
  rw [piSection_eq_of_sub_eq r hnd hinv huv, piSection]
  have hu' : stepNat r hnd hinv 0 u' =
      structureGroupGen r x * stepNat r hnd hinv 0 (finsuppPosPart a) := by
    change stepMultiset r hnd hinv 0 (u'.toMultiset) = _
    have hto : u'.toMultiset = x ::ₘ (finsuppPosPart a).toMultiset.map σ := by
      rw [Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_smul,
        Multiset.singleton_add, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
        Finsupp.toMultiset_map]
    rw [hto, stepMultiset_cons, pPerm_zero, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply,
      zero_add]
    have h0 : Finsupp.single x (1 : ℤ) = lCircle r hnd hinv (Finsupp.single x 1) 0 := by
      rw [lCircle_zero_right]
    rw [h0, stepMultiset_map_ybeLeftPerm]; rfl
  have hv' : stepNat r hnd hinv (lCircle r hnd hinv (Finsupp.single x 1) a) v' =
      stepNat r hnd hinv a (finsuppNegPart a) := by
    change stepMultiset r hnd hinv _ (v'.toMultiset) = _
    have hto : v'.toMultiset = (finsuppNegPart a).toMultiset.map σ := by
      dsimp only [v']
      rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain, Finsupp.toMultiset_map]
    rw [hto, stepMultiset_map_ybeLeftPerm]; rfl
  rw [hu', hv', mul_assoc]

private lemma phiMap_right_eq_pPerm {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r)
    (g : StructureGroup r) :
    (phiMap r hnd hinv g).right = pPerm r hnd hinv (structureGroupPi r hnd hinv g) := by
  have hg : g ∈ Subgroup.closure (Set.range (structureGroupGen r)) := by
    rw [closure_range_structureGroupGen]; trivial
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨x, rfl⟩
    rw [phiMap_gen, structureGroupPi_gen, pPerm_single_one]
  · rw [map_one, SemidirectProduct.one_right, structureGroupPi_apply, map_one,
      SemidirectProduct.one_left, toAdd_one, pPerm_zero]
  · intro g₁ g₂ _ _ ih₁ ih₂
    have hpi : structureGroupPi r hnd hinv (g₁ * g₂) =
        lCircle r hnd hinv (structureGroupPi r hnd hinv g₁) (structureGroupPi r hnd hinv g₂) := by
      simp only [structureGroupPi_apply, map_mul, SemidirectProduct.mul_left, toAdd_mul,
        mxAction_apply, lCircle, ih₁]
    rw [map_mul, SemidirectProduct.mul_right, ih₁, ih₂, hpi, pPerm_lCircle]
  · intro g₁ _ ih
    have hpi : lCircle r hnd hinv (structureGroupPi r hnd hinv g₁)
        (structureGroupPi r hnd hinv g₁⁻¹) = 0 := by
      have hmul : structureGroupPi r hnd hinv (g₁ * g₁⁻¹) = 0 := by
        rw [mul_inv_cancel, structureGroupPi_apply, map_one, SemidirectProduct.one_left, toAdd_one]
      simpa only [structureGroupPi_apply, map_mul, SemidirectProduct.mul_left, toAdd_mul,
        mxAction_apply, lCircle, ih] using hmul
    have hp1 : pPerm r hnd hinv (structureGroupPi r hnd hinv g₁) *
        pPerm r hnd hinv (structureGroupPi r hnd hinv g₁⁻¹) = 1 := by
      rw [← pPerm_lCircle, hpi, pPerm_zero]
    rw [map_inv, SemidirectProduct.inv_right, ih]
    exact (eq_inv_of_mul_eq_one_right hp1).symm

private lemma structureGroupPi_mul {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r)
    (g₁ g₂ : StructureGroup r) :
    structureGroupPi r hnd hinv (g₁ * g₂) =
      lCircle r hnd hinv (structureGroupPi r hnd hinv g₁) (structureGroupPi r hnd hinv g₂) := by
  simp only [structureGroupPi_apply, map_mul, SemidirectProduct.mul_left, toAdd_mul,
    mxAction_apply, lCircle, phiMap_right_eq_pPerm]

private lemma mul_piSection_eq {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r)
    (g : StructureGroup r) (a : X →₀ ℤ) :
    g * piSection r hnd hinv a =
      piSection r hnd hinv (lCircle r hnd hinv (structureGroupPi r hnd hinv g) a) := by
  have hg : g ∈ Subgroup.closure (Set.range (structureGroupGen r)) := by
    rw [closure_range_structureGroupGen]; trivial
  revert a
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨x, rfl⟩ a
    rw [structureGroupPi_gen, structureGroupGen_mul_piSection]
  · intro a
    rw [one_mul, structureGroupPi_apply, map_one, SemidirectProduct.one_left, toAdd_one,
      lCircle_zero_left]
  · intro g₁ g₂ _ _ ih₁ ih₂ a
    rw [mul_assoc, ih₂, ih₁, ← lCircle_assoc, structureGroupPi_mul]
  · intro g₁ _ ih a
    have hmul : g₁ * piSection r hnd hinv
        (lCircle r hnd hinv (structureGroupPi r hnd hinv g₁⁻¹) a) = piSection r hnd hinv a := by
      rw [ih, ← lCircle_assoc, ← structureGroupPi_mul, mul_inv_cancel, structureGroupPi_apply,
        map_one, SemidirectProduct.one_left, toAdd_one, lCircle_zero_left]
    exact (eq_inv_mul_of_mul_eq hmul).symm

private lemma lCircle_structureGroupPi_stepMultiset {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r)
    (a : X →₀ ℤ) (m : Multiset X) :
    lCircle r hnd hinv a (structureGroupPi r hnd hinv (stepMultiset r hnd hinv a m)) =
      a + multisetToInt m := by
  revert a
  induction m using Multiset.induction_on with
  | empty => intro a; simp [stepMultiset_zero, multisetToInt_zero, structureGroupPi_apply,
      lCircle_zero_right]
  | cons x m ih =>
    intro a
    rw [stepMultiset_cons, structureGroupPi_mul, structureGroupPi_gen, ← lCircle_assoc,
      multisetToInt_cons]
    have hax : lCircle r hnd hinv a (Finsupp.single ((pPerm r hnd hinv a).symm x) 1) =
        a + Finsupp.single x 1 := by simp [lCircle]
    rw [hax, ih, add_assoc]

private lemma structureGroupPi_piSection {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) (a : X →₀ ℤ) :
    structureGroupPi r hnd hinv (piSection r hnd hinv a) = a := by
  have h1 : ∀ u : X →₀ ℕ,
      structureGroupPi r hnd hinv (stepNat r hnd hinv 0 u) = natToInt u := fun u ↦ by
    have h := lCircle_structureGroupPi_stepMultiset r hnd hinv 0 u.toMultiset
    rwa [lCircle_zero_left, zero_add, multisetToInt_toMultiset] at h
  have h2 := lCircle_structureGroupPi_stepMultiset r hnd hinv a (finsuppNegPart a).toMultiset
  rw [multisetToInt_toMultiset] at h2
  have hsec : lCircle r hnd hinv a
      (structureGroupPi r hnd hinv (stepNat r hnd hinv a (finsuppNegPart a))) =
      natToInt (finsuppPosPart a) := by
    have hpn := natToInt_posPart_sub_negPart a
    change lCircle r hnd hinv a (structureGroupPi r hnd hinv
      (stepMultiset r hnd hinv a (finsuppNegPart a).toMultiset)) = natToInt (finsuppPosPart a)
    rw [h2]; exact (sub_eq_iff_eq_add.mp hpn).symm
  have hmul : structureGroupPi r hnd hinv (piSection r hnd hinv a *
      stepNat r hnd hinv a (finsuppNegPart a)) =
      structureGroupPi r hnd hinv (stepNat r hnd hinv 0 (finsuppPosPart a)) := by
    rw [piSection, inv_mul_cancel_right]
  rw [structureGroupPi_mul, h1, ← hsec] at hmul
  exact lCircle_right_cancel r hnd hinv hmul

/-- For any involutive non-degenerate YBE solution $(X, r)$, the coordinate projection
$\pi = p_1 \circ \phi : G_X \to \mathbb{Z}^{(X)}$ is a bijection. -/
theorem structureGroupPi_bijective {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) :
    Function.Bijective (structureGroupPi r hnd hinv) := by
  refine ⟨fun g₁ g₂ h ↦ ?_, fun a ↦
    ⟨piSection r hnd hinv a, structureGroupPi_piSection r hnd hinv a⟩⟩
  have hleft : ∀ g : StructureGroup r, piSection r hnd hinv (structureGroupPi r hnd hinv g) = g :=
    fun g ↦ by
      have hm := mul_piSection_eq r hnd hinv g 0
      rw [piSection_zero, mul_one, lCircle_zero_right] at hm
      exact hm.symm
  rw [← hleft g₁, ← hleft g₂, h]

/-- Canonical equivalence $G_X \simeq \mathbb{Z}^{(X)}$ given by `structureGroupPi`. -/
noncomputable def structureGroupPiEquiv {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) :
    StructureGroup r ≃ (X →₀ ℤ) :=
  Equiv.ofBijective (structureGroupPi r hnd hinv) (structureGroupPi_bijective r hnd hinv)

@[simp, grind =] theorem structureGroupPiEquiv_apply {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r)
    (g : StructureGroup r) :
    structureGroupPiEquiv r hnd hinv g = structureGroupPi r hnd hinv g := by rfl

@[simp, grind =] theorem structureGroupPiEquiv_symm_single_one {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) (x : X) :
    (structureGroupPiEquiv r hnd hinv).symm (Finsupp.single x 1) = structureGroupGen r x := by
  apply (structureGroupPiEquiv r hnd hinv).injective
  rw [Equiv.apply_symm_apply, structureGroupPiEquiv_apply, structureGroupPi_gen]

end PiBijective

/-! ### Embedding into $M_X$ and Extension $\lambda$ -/

section EmbeddingAndLambdaExt

/-- Injectivity of the canonical homomorphism $\phi : G_X \to M_X$. -/
theorem phiMap_injective {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) :
    Function.Injective (phiMap r hnd hinv) := by
  intro g₁ g₂ h
  apply (structureGroupPi_bijective r hnd hinv).1
  rw [structureGroupPi_apply, structureGroupPi_apply, h]

/-- Multiplicative isomorphism $G_X \simeq^* \phi(G_X) \le M_X$. -/
noncomputable def phiMap_rangeMulEquiv {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) :
    StructureGroup r ≃* (phiMap r hnd hinv).range :=
  MulEquiv.ofBijective (phiMap r hnd hinv).rangeRestrict
    ⟨fun _ _ h ↦ phiMap_injective r hnd hinv (congrArg Subtype.val h),
      fun ⟨_, g, hg⟩ ↦ ⟨g, Subtype.ext hg⟩⟩

/-- The image $\phi(G_X)$ is generated as a subgroup of $M_X$ by
$\{(x, \lambda_x) : x \in X\}$. -/
theorem phiMap_range_eq_closure {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) :
    (phiMap r hnd hinv).range = Subgroup.closure
      (Set.range fun x : X ↦
        (⟨Multiplicative.ofAdd (Finsupp.single x 1), ybeLeftPerm r hnd x⟩ : MXGroup X)) := by
  rw [← Subgroup.map_top, ← closure_range_structureGroupGen r, MonoidHom.map_closure]
  congr 1; ext m; simp

/-- Extension of $x \mapsto \lambda_x$ to $\mathbb{Z}^{(X)} \to \mathrm{Sym}(X)$ via
$\phi(\pi^{-1}(t)) = (t, \lambda_t)$. -/
noncomputable def lambdaExt {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r)
    (t : X →₀ ℤ) : Equiv.Perm X :=
  (phiMap r hnd hinv ((structureGroupPiEquiv r hnd hinv).symm t)).right

@[simp, grind =] theorem lambdaExt_single_one {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) (x : X) :
    lambdaExt r hnd hinv (Finsupp.single x 1) = ybeLeftPerm r hnd x := by
  rw [lambdaExt, structureGroupPiEquiv_symm_single_one, phiMap_gen]

theorem phiMap_symm_piEquiv {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) (t : X →₀ ℤ) :
    phiMap r hnd hinv ((structureGroupPiEquiv r hnd hinv).symm t) =
      ⟨Multiplicative.ofAdd t, lambdaExt r hnd hinv t⟩ := by
  have hpi : (phiMap r hnd hinv ((structureGroupPiEquiv r hnd hinv).symm t)).left =
      Multiplicative.ofAdd t := by
    apply Multiplicative.toAdd.injective
    have h := (structureGroupPiEquiv r hnd hinv).apply_symm_apply t
    rw [structureGroupPiEquiv_apply, structureGroupPi_apply] at h
    simpa only [toAdd_ofAdd] using h
  ext1
  · exact hpi
  · rfl

/-- Graph characterization $\phi(G_X) = \{(t, \lambda_t) : t \in \mathbb{Z}^{(X)}\} \subset M_X$. -/
theorem phiMap_range_eq_graph {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) :
    ((phiMap r hnd hinv).range : Set (MXGroup X)) =
      Set.range fun t : X →₀ ℤ ↦
        (⟨Multiplicative.ofAdd t, lambdaExt r hnd hinv t⟩ : MXGroup X) := by
  ext m; constructor
  · rintro ⟨g, rfl⟩
    refine ⟨structureGroupPiEquiv r hnd hinv g, ?_⟩
    have h := phiMap_symm_piEquiv r hnd hinv (structureGroupPiEquiv r hnd hinv g)
    rw [Equiv.symm_apply_apply] at h
    exact h.symm
  · rintro ⟨t, rfl⟩
    exact ⟨(structureGroupPiEquiv r hnd hinv).symm t, phiMap_symm_piEquiv r hnd hinv t⟩

end EmbeddingAndLambdaExt

/-! ### Left Brace Structure on $G_X$ -/

section BraceStructure

/-- Wrapper equipping `StructureGroup r` with its canonical `AddCommGroup` and `LeftBrace`
instances. -/
structure StructureGroupBrace {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) where
  /-- Underlying element of `StructureGroup r`. -/
  val : StructureGroup r

namespace StructureGroupBrace

variable {X : Type*} {r : X × X → X × X}
  {hnd : IsNondegenerateYBESolution r} {hinv : IsInvolutiveYBESolution r}

@[ext] theorem ext {a b : StructureGroupBrace r hnd hinv} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

noncomputable instance instGroup : Group (StructureGroupBrace r hnd hinv) where
  mul a b := ⟨a.val * b.val⟩
  one := ⟨1⟩
  inv a := ⟨a.val⁻¹⟩
  mul_assoc a b c := ext (mul_assoc a.val b.val c.val)
  one_mul a := ext (one_mul a.val)
  mul_one a := ext (mul_one a.val)
  inv_mul_cancel a := ext (inv_mul_cancel a.val)

@[grind =] theorem val_one : (1 : StructureGroupBrace r hnd hinv).val = 1 := by rfl
@[simp, grind =] theorem val_mul (a b : StructureGroupBrace r hnd hinv) :
    (a * b).val = a.val * b.val := by rfl
@[simp, grind =] theorem val_inv (a : StructureGroupBrace r hnd hinv) :
    a⁻¹.val = a.val⁻¹ := by rfl

noncomputable instance instAddCommGroup : AddCommGroup (StructureGroupBrace r hnd hinv) :=
  let e := (Equiv.mk (fun a : StructureGroupBrace r hnd hinv ↦ a.val) mk
    (fun ⟨_⟩ ↦ rfl) (fun _ ↦ rfl)).trans (structureGroupPiEquiv r hnd hinv)
  e.addCommGroup

/-- Canonical additive equivalence `StructureGroupBrace r hnd hinv ≃+ (X →₀ ℤ)`. -/
noncomputable def addEquiv : StructureGroupBrace r hnd hinv ≃+ (X →₀ ℤ) where
  toEquiv := (Equiv.mk (fun a : StructureGroupBrace r hnd hinv ↦ a.val) mk
    (fun ⟨_⟩ ↦ rfl) (fun _ ↦ rfl)).trans (structureGroupPiEquiv r hnd hinv)
  map_add' a b := by
    let e := (Equiv.mk (fun a : StructureGroupBrace r hnd hinv ↦ a.val) mk
      (fun ⟨_⟩ ↦ rfl) (fun _ ↦ rfl)).trans (structureGroupPiEquiv r hnd hinv)
    change e (e.symm (e a + e b)) = e a + e b
    exact e.apply_symm_apply _

@[simp, grind =] theorem addEquiv_apply (a : StructureGroupBrace r hnd hinv) :
    addEquiv a = structureGroupPi r hnd hinv a.val := by rfl

/-- Canonical multiplicative equivalence `StructureGroupBrace r hnd hinv ≃* StructureGroup r`. -/
def mulEquiv : StructureGroupBrace r hnd hinv ≃* StructureGroup r where
  toFun := val
  invFun := mk
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem mulEquiv_apply (a : StructureGroupBrace r hnd hinv) :
    mulEquiv a = a.val := by rfl

/-- `StructureGroupBrace r hnd hinv` is a `LeftBrace` whose multiplicative group is
`StructureGroup r` and whose additive group is isomorphic to $\mathbb{Z}^{(X)}$. -/
noncomputable instance instLeftBrace : LeftBrace (StructureGroupBrace r hnd hinv) where
  mul_add_add_self a b c := by
    apply addEquiv.injective
    simp only [map_add, addEquiv_apply, val_mul]
    have hphi : ∀ u v : StructureGroup r,
        structureGroupPi r hnd hinv (u * v) =
          structureGroupPi r hnd hinv u +
            Finsupp.domCongr (phiMap r hnd hinv u).right (structureGroupPi r hnd hinv v) := by
      intro u v
      simp only [structureGroupPi_apply, map_mul, SemidirectProduct.mul_left, toAdd_mul,
        mxAction_apply]
    have hbc : structureGroupPi r hnd hinv (b + c).val =
        structureGroupPi r hnd hinv b.val + structureGroupPi r hnd hinv c.val := by
      simpa [addEquiv_apply] using addEquiv.map_add b c
    rw [hphi, hphi, hphi, hbc, map_add]
    abel

end StructureGroupBrace

/-- Explicit `@[instance_reducible]` `LeftBrace` structure directly on `StructureGroup r`. -/
@[instance_reducible]
noncomputable def structureGroupLeftBrace {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) :
    LeftBrace (StructureGroup r) :=
  let _ : AddCommGroup (StructureGroup r) := (structureGroupPiEquiv r hnd hinv).addCommGroup
  let e : StructureGroup r ≃+ StructureGroupBrace r hnd hinv :=
    { toEquiv := ⟨StructureGroupBrace.mk, StructureGroupBrace.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩
      map_add' := fun a b ↦ by
        apply StructureGroupBrace.addEquiv.injective
        simp only [StructureGroupBrace.addEquiv_apply, map_add]
        have h : (structureGroupPiEquiv r hnd hinv) ((structureGroupPiEquiv r hnd hinv).symm
            (structureGroupPiEquiv r hnd hinv a + structureGroupPiEquiv r hnd hinv b)) =
            structureGroupPiEquiv r hnd hinv a + structureGroupPi r hnd hinv b :=
          (structureGroupPiEquiv r hnd hinv).apply_symm_apply _
        exact h }
  { toAddCommGroup := inferInstance
    toGroup := inferInstance
    mul_add_add_self := fun a b c ↦ by
      apply e.injective
      change StructureGroupBrace.mk a * (e b + e c) + e a = e (a * b) + e (a * c)
      rw [← map_add, ← map_add]
      exact LeftBrace.mul_add_add_self (e a) (e b) (e c) }

/-- The YBE solution `leftBraceYBE` associated to `StructureGroupBrace r hnd hinv`, restricted to
the generators of $X$, recovers $(X, r)$ identically. -/
theorem structureGroupLeftBrace_ybe_restrict {X : Type*} (r : X × X → X × X)
    (hnd : IsNondegenerateYBESolution r) (hinv : IsInvolutiveYBESolution r) (x y : X) :
    leftBraceYBE (StructureGroupBrace r hnd hinv)
        (StructureGroupBrace.mk (structureGroupGen r x),
          StructureGroupBrace.mk (structureGroupGen r y)) =
      (StructureGroupBrace.mk (structureGroupGen r (r (x, y)).1),
        StructureGroupBrace.mk (structureGroupGen r (r (x, y)).2)) := by
  let genB : X → StructureGroupBrace r hnd hinv := fun z ↦ ⟨structureGroupGen r z⟩
  have hpi : ∀ z : X, StructureGroupBrace.addEquiv (genB z) = Finsupp.single z 1 := fun z ↦ by
    rw [StructureGroupBrace.addEquiv_apply, structureGroupPi_gen]
  have hlam : ∀ a b : X, LeftBrace.lambda (genB a) (genB b) = genB (r (a, b)).1 := by
    intro a b
    apply StructureGroupBrace.addEquiv.injective
    have hlam_eq : LeftBrace.lambda (genB a) (genB b) = -genB a + genB a * genB b := by
      rw [← LeftBrace.lambdaFun_apply, ← LeftBrace.lambdaAddEquiv_apply]
      exact LeftBrace.lambda_apply (genB a) (genB b)
    rw [hlam_eq, map_add, map_neg, hpi a, StructureGroupBrace.addEquiv_apply,
      StructureGroupBrace.val_mul, StructureGroupBrace.addEquiv_apply]
    dsimp only [genB]
    simp only [structureGroupPi_apply, map_mul, SemidirectProduct.mul_left, toAdd_mul,
      mxAction_apply, Finsupp.domCongr_apply]
    rw [← structureGroupPi_apply, ← structureGroupPi_apply, ← structureGroupPi_apply,
      structureGroupPi_gen, structureGroupPi_gen, structureGroupPi_gen, phiMap_gen,
      Finsupp.equivMapDomain_single, ybeLeftPerm_apply, neg_add_cancel_left]
  have h1 : LeftBrace.lambda (genB x) (genB y) = genB (r (x, y)).1 := hlam x y
  have h2 : (LeftBrace.lambdaAddEquiv (LeftBrace.lambda (genB x) (genB y))).symm (genB x) =
      genB (r (x, y)).2 := by
    apply (LeftBrace.lambdaAddEquiv (LeftBrace.lambda (genB x) (genB y))).injective
    rw [AddEquiv.apply_symm_apply, h1]
    have hlam2 : LeftBrace.lambdaAddEquiv (genB (r (x, y)).1) (genB (r (x, y)).2) =
        LeftBrace.lambda (genB (r (x, y)).1) (genB (r (x, y)).2) := rfl
    rw [hlam2, hlam]
    have hr2 : (r (r (x, y))).1 = x := congr_arg Prod.fst (hinv.2 (x, y))
    rw [hr2]
  rw [leftBraceYBE_apply]
  exact Prod.ext h1 h2

end BraceStructure

/-! ### Comparison with the Linear Extension $\mathbb{Z}^{(X)}$ -/

section LinearExtensionAdjointGroup

/-- For any non-degenerate cycle set $X$ with YBE solution $r = \mathrm{CycleSet.toQYBE}\,X \circ
\mathrm{Prod.swap}$, `structureGroupPi` satisfies $\pi(g_1 g_2) = \pi(g_2) \circ_R \pi(g_1)$
into the right brace `(linearExtLinearCycleSet X).toRightBrace`. -/
theorem structureGroupPi_mul_rightBrace (X : Type*) [cs : CycleSet X]
    [hnd : CycleSet.IsNondegenerate X]
    (g₁ g₂ : StructureGroup (CycleSet.toQYBE X ∘ Prod.swap)) :
    let r := CycleSet.toQYBE X ∘ Prod.swap
    let h := isNondegInvolutiveYBE_comp_swap (CycleSet.isQYBESolution_toQYBE (X := X))
      (((CycleSet.isNondegenerate_tfae X).out 1 2).mp hnd)
      (CycleSet.isUnitary_toQYBE (X := X))
    let R := (linearExtLinearCycleSet X).toRightBrace
    structureGroupPi r h.1 h.2 (g₁ * g₂) =
      @HMul.hMul _ _ _ (@instHMul _ R.toMul)
        (structureGroupPi r h.1 h.2 g₂) (structureGroupPi r h.1 h.2 g₁) := by
  intro r h R
  have hsig : ∀ x y : X, @CycleSet.sigma X (rCycleSet r h.1 h.2).toCycleSet x y =
      cs.sigma x y := fun x y ↦ by
    change (@CycleSet.sigma X (toInvolutiveNondeg r h.1 h.2).toNondegenerateCycleSet.toCycleSet
      x) y = cs.sigma x y
    rw [@InvolutiveNondegenerateYBESolution.toNondegenerateCycleSet_sigma X
      (toInvolutiveNondeg r h.1 h.2) x, InvolutiveNondegenerateYBESolution.sigmaPerm_def]
    apply (cs.sigma x).injective
    have hy : ((toInvolutiveNondeg r h.1 h.2).leftPerm x).symm y = cs.sigma x y := by
      apply ((toInvolutiveNondeg r h.1 h.2).leftPerm x).injective
      rw [Equiv.apply_symm_apply, InvolutiveNondegenerateYBESolution.leftPerm_apply]
      symm
      change (CycleSet.toQYBE X (cs.sigma x y, x)).1 = y
      rw [CycleSet.toQYBE_apply]
      exact Equiv.symm_apply_apply (cs.sigma x) y
    exact congrArg (cs.sigma x) hy
  have hcs : (rCycleSet r h.1 h.2).toCycleSet = cs := by
    have hsig' : (rCycleSet r h.1 h.2).toCycleSet.sigma = cs.sigma :=
      funext fun x ↦ Equiv.ext (hsig x)
    cases h1 : (rCycleSet r h.1 h.2).toCycleSet with
    | mk s₁ c₁ =>
      cases h2 : cs with
      | mk s₂ c₂ =>
        have hs : s₁ = s₂ := by
          have := hsig'
          rw [h1, h2] at this
          exact this
        subst hs; rfl
  have hp : ∀ a : X →₀ ℤ, pPerm r h.1 h.2 a =
      ((linearExtPerm X a : CycleSet.permGroup X) : Equiv.Perm X)⁻¹ := fun a ↦ by
    let csR := rCycleSet r h.1 h.2
    have heq : ∀ cs₁ cs₂ : CycleSet X, ∀ h1 : @CycleSet.IsNondegenerate X cs₁,
        ∀ h2 : @CycleSet.IsNondegenerate X cs₂, cs₁ = cs₂ →
        ((@linearExtPerm X cs₁ h1 a : @CycleSet.permGroup X cs₁) : Equiv.Perm X)⁻¹ =
        ((@linearExtPerm X cs₂ h2 a : @CycleSet.permGroup X cs₂) : Equiv.Perm X)⁻¹ := by
      rintro cs₁ _ h1 h2 rfl
      have : h1 = h2 := Subsingleton.elim _ _
      subst this; rfl
    exact heq csR.toCycleSet cs csR.instIsNondegenerate hnd hcs
  have hadd_eq : @HAdd.hAdd (X →₀ ℤ) (X →₀ ℤ) (X →₀ ℤ)
      (@instHAdd _ (linearExtLinearCycleSet X).toAdd) =
      @HAdd.hAdd (X →₀ ℤ) (X →₀ ℤ) (X →₀ ℤ) (@instHAdd _ Finsupp.instAdd) :=
    congrArg (fun g : AddCommGroup (X →₀ ℤ) ↦
      @HAdd.hAdd (X →₀ ℤ) (X →₀ ℤ) (X →₀ ℤ) (@instHAdd _ g.toAdd))
      (linearExtLinearCycleSet_toAddCommGroup X)
  rw [structureGroupPi_mul, LinearCycleSet.toRightBrace_mul (linearExtLinearCycleSet X),
    congrFun (congrFun hadd_eq _) _, linearExt_sigma_symm_apply]
  have hact : finsuppAct (linearExtPerm X (structureGroupPi r h.1 h.2 g₁))⁻¹
      (structureGroupPi r h.1 h.2 g₂) =
      Finsupp.domCongr (pPerm r h.1 h.2 (structureGroupPi r h.1 h.2 g₁))
        (structureGroupPi r h.1 h.2 g₂) := by
    rw [hp, finsuppAct_def]
    have hm : (MulAction.toPerm (linearExtPerm X (structureGroupPi r h.1 h.2 g₁))⁻¹ :
        Equiv.Perm X) =
        ((linearExtPerm X (structureGroupPi r h.1 h.2 g₁) : CycleSet.permGroup X) :
          Equiv.Perm X)⁻¹ := Equiv.ext fun _ ↦ rfl
    rw [hm]
  rw [hact, lCircle, add_comm]

/-- `StructureGroupBrace (CycleSet.toQYBE X ∘ Prod.swap)` is isomorphic as a left brace to
`RightBrace.toLeftBraceMulOpposite (linearExtLinearCycleSet X).toRightBrace`. -/
noncomputable def structureGroupRightBraceOpLeftBraceEquiv (X : Type*)
    [cs : CycleSet X] [hnd : CycleSet.IsNondegenerate X] :
    let r := CycleSet.toQYBE X ∘ Prod.swap
    let h := isNondegInvolutiveYBE_comp_swap (CycleSet.isQYBESolution_toQYBE (X := X))
      (((CycleSet.isNondegenerate_tfae X).out 1 2).mp hnd)
      (CycleSet.isUnitary_toQYBE (X := X))
    let _ : LeftBrace (X →₀ ℤ)ᵐᵒᵖ :=
      RightBrace.toLeftBraceMulOpposite (linearExtLinearCycleSet X).toRightBrace
    @LeftBraceEquiv (StructureGroupBrace r h.1 h.2) (X →₀ ℤ)ᵐᵒᵖ _
      (RightBrace.toLeftBraceMulOpposite (linearExtLinearCycleSet X).toRightBrace) :=
  let r := CycleSet.toQYBE X ∘ Prod.swap
  let h := isNondegInvolutiveYBE_comp_swap (CycleSet.isQYBESolution_toQYBE (X := X))
    (((CycleSet.isNondegenerate_tfae X).out 1 2).mp hnd)
    (CycleSet.isUnitary_toQYBE (X := X))
  let R := (linearExtLinearCycleSet X).toRightBrace
  let L : LeftBrace (X →₀ ℤ)ᵐᵒᵖ := RightBrace.toLeftBraceMulOpposite R
  let e0 : StructureGroupBrace r h.1 h.2 ≃+ (X →₀ ℤ)ᵐᵒᵖ :=
    StructureGroupBrace.addEquiv.trans
      { toEquiv := MulOpposite.opEquiv
        map_add' := fun _ _ ↦ rfl }
  let e : @AddEquiv (StructureGroupBrace r h.1 h.2) (X →₀ ℤ)ᵐᵒᵖ
      StructureGroupBrace.instLeftBrace.toAddCommMonoid.toAddCommSemigroup.toAddCommMagma.toAdd
      L.toAddCommMonoid.toAddCommSemigroup.toAddCommMagma.toAdd :=
    @AddEquiv.mk (StructureGroupBrace r h.1 h.2) (X →₀ ℤ)ᵐᵒᵖ
      StructureGroupBrace.instLeftBrace.toAddCommMonoid.toAddCommSemigroup.toAddCommMagma.toAdd
      L.toAddCommMonoid.toAddCommSemigroup.toAddCommMagma.toAdd e0.toEquiv fun x y ↦ by
        have hLadd : L.toAddCommGroup = (inferInstance : AddCommGroup (X →₀ ℤ)ᵐᵒᵖ) := by
          change @MulOpposite.instAddCommGroup (X →₀ ℤ) R.toAddCommGroup =
            @MulOpposite.instAddCommGroup (X →₀ ℤ) Finsupp.instAddCommGroup
          rw [LinearCycleSet.toRightBrace_toAddCommGroup, linearExtLinearCycleSet_toAddCommGroup]
        have hadd_op : @HAdd.hAdd (X →₀ ℤ)ᵐᵒᵖ (X →₀ ℤ)ᵐᵒᵖ (X →₀ ℤ)ᵐᵒᵖ (@instHAdd _ L.toAdd) =
            (· + ·) :=
          congrArg (fun g : AddCommGroup (X →₀ ℤ)ᵐᵒᵖ ↦
            @HAdd.hAdd (X →₀ ℤ)ᵐᵒᵖ (X →₀ ℤ)ᵐᵒᵖ (X →₀ ℤ)ᵐᵒᵖ (@instHAdd _ g.toAdd)) hLadd
        have hadd := e0.map_add x y
        change @Eq (X →₀ ℤ)ᵐᵒᵖ (e0 (x + y))
          (@HAdd.hAdd (X →₀ ℤ)ᵐᵒᵖ (X →₀ ℤ)ᵐᵒᵖ (X →₀ ℤ)ᵐᵒᵖ (@instHAdd _ L.toAdd) (e0 x) (e0 y))
        rw [congrFun (congrFun hadd_op (e0 x)) (e0 y)]
        exact hadd
  @LeftBraceEquiv.mk (StructureGroupBrace r h.1 h.2) (X →₀ ℤ)ᵐᵒᵖ _ L e
    (fun a b ↦ by
      have hmul := structureGroupPi_mul_rightBrace X a.val b.val
      have he : ∀ z : StructureGroupBrace r h.1 h.2,
          e.toFun z = MulOpposite.op (structureGroupPi r h.1 h.2 z.val) := fun _ ↦ rfl
      rw [he (a * b), he a, he b, StructureGroupBrace.val_mul, hmul]
      rfl)

/-- The structure group `StructureGroup (CycleSet.toQYBE X ∘ Prod.swap)` is multiplicatively
isomorphic to the adjoint group of the linear extension `(linearExtLinearCycleSet X).toRightBrace`
on $\mathbb{Z}^{(X)}$. -/
noncomputable def structureGroupRightBraceAdjointEquiv (X : Type*)
    [cs : CycleSet X] [hnd : CycleSet.IsNondegenerate X] :
    let r := CycleSet.toQYBE X ∘ Prod.swap
    let R := (linearExtLinearCycleSet X).toRightBrace
    let _ : Group (X →₀ ℤ) := R.toGroup
    @MulEquiv (StructureGroup r) (X →₀ ℤ) _ R.toMul :=
  let r := CycleSet.toQYBE X ∘ Prod.swap
  let h := isNondegInvolutiveYBE_comp_swap (CycleSet.isQYBESolution_toQYBE (X := X))
    (((CycleSet.isNondegenerate_tfae X).out 1 2).mp hnd)
    (CycleSet.isUnitary_toQYBE (X := X))
  let R := (linearExtLinearCycleSet X).toRightBrace
  @MulEquiv.mk (StructureGroup r) (X →₀ ℤ) _ R.toMul
    { toFun := fun g ↦ structureGroupPi r h.1 h.2 g⁻¹
      invFun := fun t ↦ ((structureGroupPiEquiv r h.1 h.2).symm t)⁻¹
      left_inv := fun g ↦ by
        change ((structureGroupPiEquiv r h.1 h.2).symm
          (structureGroupPiEquiv r h.1 h.2 g⁻¹))⁻¹ = g
        rw [Equiv.symm_apply_apply, inv_inv]
      right_inv := fun t ↦ by
        change structureGroupPiEquiv r h.1 h.2 (((structureGroupPiEquiv r h.1 h.2).symm t)⁻¹)⁻¹ =
          t
        rw [inv_inv, Equiv.apply_symm_apply] }
    (fun g₁ g₂ ↦ by
      have hm := structureGroupPi_mul_rightBrace X g₂⁻¹ g₁⁻¹
      change structureGroupPi r h.1 h.2 (g₁ * g₂)⁻¹ =
        @HMul.hMul _ _ _ (@instHMul _ R.toMul)
          (structureGroupPi r h.1 h.2 g₁⁻¹) (structureGroupPi r h.1 h.2 g₂⁻¹)
      rw [mul_inv_rev]
      exact hm)

end LinearExtensionAdjointGroup

end Papers.arxiv_2106_05149
