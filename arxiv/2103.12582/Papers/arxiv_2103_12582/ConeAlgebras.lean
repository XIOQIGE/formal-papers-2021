module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "Algebras
   describing pseudocomplemented, relatively pseudocomplemented and sectionally
   pseudocomplemented posets", arXiv:2103.12582, https://arxiv.org/abs/2103.12582. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Heyting.SectionalPseudocomplement
public import PaperLib.Order.Lattice.LambdaLattice

/-!
# Cone Descriptions and Assigned Algebras for Pseudocomplemented & Stone Posets

Formalization of Sections 2, 3, and 4 of `arXiv:2103.12582v1`: cone preliminaries, induced-poset
isomorphisms, binary cone polynomials (`lem1`), assigned algebras for pseudocomplemented and Stone
posets (`th1` and the Stone poset theorem), cone-equality characterization (`th6`), and assigned
algebras and identities for relatively pseudocomplemented posets (`th3`, `th4`).

## Main declarations

- Section 2: `subset_lowerBounds_singleton_iff`, `subset_upperBounds_singleton_iff`,
  `singleton_subset_upperBounds_iff`, `isDirectedOrder_of_forall_le`,
  `isCodirectedOrder_of_forall_ge`, `inducedPosetOrderIso_meet`, `inducedPosetOrderIso_join`,
  `inducedPosetOrderIso_lambda`, `lem1_lowerBounds_eq`, `lem1_mem_lowerBounds_iff`,
  `lem1_upperBounds_eq`, `lem1_mem_upperBounds_iff`.
- Section 3: `IsAssignedPseudocomplAlgebra`, `isPseudocomplementedQuadruple_iff_assignedAlgebra`,
  `isPseudocomplementedPoset_iff_assignedAlgebra`, `IsAssignedStoneAlgebra`,
  `isStoneQuadruple_iff_assignedAlgebra`, `isStonePoset_iff_assignedAlgebra`,
  `isPseudocomplementedPoset_iff_cone_equalities`.
- Section 4: `IsAssignedRelPseudocomplAlgebra`,
  `isRelPseudocomplementedQuadruple_iff_assignedAlgebra`,
  `isRelPseudocomplementedPoset_iff_assignedAlgebra`,
  `IsAssignedRelPseudocomplAlgebra.imp_self_eq_one`, `IsAssignedRelPseudocomplAlgebra.one_imp_eq`,
  `IsAssignedRelPseudocomplAlgebra.inf_imp_imp_eq`, `assignedRelPseudocomplAlgebra_identities`.
-/

public section

namespace Papers.arxiv_2103_12582

open Order

/-! ### 1. Section 2: Cone Remarks, Induced Poset Recovery, and Lemma 2.1 (`lem1`) -/

/-- A subset $A$ lies in `lowerBounds {b}` iff every element of $A$ is bounded above by $b$. -/
@[grind =] theorem subset_lowerBounds_singleton_iff {P : Type*} [Preorder P] {A : Set P} {b : P} :
    A ⊆ lowerBounds {b} ↔ ∀ a ∈ A, a ≤ b := by
  simp only [lowerBounds_singleton, Set.subset_def, Set.mem_Iic]

/-- A subset $B$ lies in `upperBounds {a}` iff $a$ is bounded above by every element of $B$. -/
@[grind =] theorem subset_upperBounds_singleton_iff {P : Type*} [Preorder P] {a : P} {B : Set P} :
    B ⊆ upperBounds {a} ↔ ∀ b ∈ B, a ≤ b := by
  simp only [upperBounds_singleton, Set.subset_def, Set.mem_Ici]

/-- A singleton `{a}` lies in `upperBounds B` iff $a$ upper-bounds every element of $B$. -/
@[grind =] theorem singleton_subset_upperBounds_iff {P : Type*} [Preorder P] {a : P} {B : Set P} :
    {a} ⊆ upperBounds B ↔ ∀ b ∈ B, b ≤ a := by
  simp only [Set.singleton_subset_iff, mem_upperBounds]

/-- Any preordered set admitting a greatest element `one` (`∀ x, x ≤ one`) is upward-directed. -/
theorem isDirectedOrder_of_forall_le {P : Type*} [Preorder P] {one : P}
    (hone : ∀ x : P, x ≤ one) : IsDirectedOrder P :=
  ⟨fun x y ↦ ⟨one, hone x, hone y⟩⟩

/-- Any preordered set admitting a least element `zero` (`∀ x, zero ≤ x`) is downward-directed. -/
theorem isCodirectedOrder_of_forall_ge {P : Type*} [Preorder P] {zero : P}
    (hzero : ∀ x : P, zero ≤ x) : IsCodirectedOrder P :=
  ⟨fun x y ↦ ⟨zero, hzero x, hzero y⟩⟩

/-- Canonical order isomorphism $\mathbb{P}(\mathbf{D}) \simeq_o \mathbf{P}$ recovering a poset
$(P, \le)$ from the poset induced by an assigned commutative meet-directoid `(P, ⊓)`. -/
@[expose] def inducedPosetOrderIso_meet {P : Type*} [PartialOrder P] [CommMeetDirectoid P]
    (hinf : IsAssignedMeetDirectoid ((· ⊓ ·) : P → P → P)) :
    CommMeetDirectoid.InducedPoset P ≃o P :=
  { toEquiv := CommMeetDirectoid.InducedPoset.equiv P
    map_rel_iff' := fun {_ _} ↦ hinf.le_iff.trans CommMeetDirectoid.InducedPoset.le_iff.symm }

/-- Forward evaluation of `inducedPosetOrderIso_meet`. -/
@[simp, grind =] theorem inducedPosetOrderIso_meet_apply {P : Type*}
    [PartialOrder P] [CommMeetDirectoid P] (hinf : IsAssignedMeetDirectoid ((· ⊓ ·) : P → P → P))
    (x : CommMeetDirectoid.InducedPoset P) :
    inducedPosetOrderIso_meet hinf x = x.toDirectoid := rfl

/-- Inverse evaluation of `inducedPosetOrderIso_meet`. -/
@[simp, grind =] theorem inducedPosetOrderIso_meet_symm_apply {P : Type*}
    [PartialOrder P] [CommMeetDirectoid P] (hinf : IsAssignedMeetDirectoid ((· ⊓ ·) : P → P → P))
    (x : P) :
    (inducedPosetOrderIso_meet hinf).symm x = CommMeetDirectoid.InducedPoset.ofDirectoid x := rfl

/-- Canonical order isomorphism $\mathbb{Q}(\mathbf{D}) \simeq_o \mathbf{P}$ recovering a poset
$(P, \le)$ from the poset induced by an assigned commutative join-directoid `(P, ⊔)`. -/
@[expose] def inducedPosetOrderIso_join {P : Type*} [PartialOrder P] [CommJoinDirectoid P]
    (hsup : IsAssignedJoinDirectoid ((· ⊔ ·) : P → P → P)) :
    CommJoinDirectoid.InducedPoset P ≃o P :=
  { toEquiv := CommJoinDirectoid.InducedPoset.equiv P
    map_rel_iff' := fun {_ _} ↦ hsup.le_iff.trans CommJoinDirectoid.InducedPoset.le_iff.symm }

/-- Forward evaluation of `inducedPosetOrderIso_join`. -/
@[simp, grind =] theorem inducedPosetOrderIso_join_apply {P : Type*}
    [PartialOrder P] [CommJoinDirectoid P] (hsup : IsAssignedJoinDirectoid ((· ⊔ ·) : P → P → P))
    (x : CommJoinDirectoid.InducedPoset P) :
    inducedPosetOrderIso_join hsup x = x.toDirectoid := rfl

/-- Inverse evaluation of `inducedPosetOrderIso_join`. -/
@[simp, grind =] theorem inducedPosetOrderIso_join_symm_apply {P : Type*}
    [PartialOrder P] [CommJoinDirectoid P] (hsup : IsAssignedJoinDirectoid ((· ⊔ ·) : P → P → P))
    (x : P) :
    (inducedPosetOrderIso_join hsup).symm x = CommJoinDirectoid.InducedPoset.ofDirectoid x := rfl

/-- Canonical order isomorphism $\mathbb{R}(\mathbf{L}) \simeq_o \mathbf{P}$ recovering a poset
$(P, \le)$ from the poset induced by an assigned $\lambda$-lattice `(P, ⊔, ⊓)`. -/
@[expose] def inducedPosetOrderIso_lambda {P : Type*} [PartialOrder P] [LambdaLattice P]
    (hL : IsAssignedLambdaLattice ((· ⊔ ·) : P → P → P) (· ⊓ ·)) :
    LambdaLattice.InducedPoset P ≃o P :=
  { toEquiv := LambdaLattice.InducedPoset.equiv P
    map_rel_iff' := fun {_ _} ↦
      (isAssignedLambdaLattice_iff.mp hL).2.le_iff.trans LambdaLattice.InducedPoset.le_iff.symm }

/-- Forward evaluation of `inducedPosetOrderIso_lambda`. -/
@[simp, grind =] theorem inducedPosetOrderIso_lambda_apply {P : Type*}
    [PartialOrder P] [LambdaLattice P]
    (hL : IsAssignedLambdaLattice ((· ⊔ ·) : P → P → P) (· ⊓ ·))
    (x : LambdaLattice.InducedPoset P) :
    inducedPosetOrderIso_lambda hL x = x.toDirectoid := rfl

/-- Inverse evaluation of `inducedPosetOrderIso_lambda`. -/
@[simp, grind =] theorem inducedPosetOrderIso_lambda_symm_apply {P : Type*}
    [PartialOrder P] [LambdaLattice P]
    (hL : IsAssignedLambdaLattice ((· ⊔ ·) : P → P → P) (· ⊓ ·)) (x : P) :
    (inducedPosetOrderIso_lambda hL).symm x = LambdaLattice.InducedPoset.ofDirectoid x := rfl

/-- Lemma 2.1(a): `lowerBounds {a, b}` coincides with the range of `x ↦ inf (inf a x) (inf b x)`.
-/
theorem lem1_lowerBounds_eq {P : Type*} [PartialOrder P] {inf : P → P → P}
    (hinf : IsAssignedMeetDirectoid inf) (a b : P) :
    lowerBounds ({a, b} : Set P) = Set.range (fun x : P ↦ inf (inf a x) (inf b x)) :=
  hinf.lowerBounds_pair_eq_range a b

/-- Lemma 2.1(b): `c ∈ lowerBounds {a, b}` iff `inf (inf a c) (inf b c) = c`. -/
theorem lem1_mem_lowerBounds_iff {P : Type*} [PartialOrder P] {inf : P → P → P}
    (hinf : IsAssignedMeetDirectoid inf) {a b c : P} :
    c ∈ lowerBounds ({a, b} : Set P) ↔ inf (inf a c) (inf b c) = c :=
  hinf.mem_lowerBounds_pair_iff

/-- Lemma 2.1(c): `upperBounds {a, b}` coincides with the range of `x ↦ sup (sup a x) (sup b x)`.
-/
theorem lem1_upperBounds_eq {P : Type*} [PartialOrder P] {sup : P → P → P}
    (hsup : IsAssignedJoinDirectoid sup) (a b : P) :
    upperBounds ({a, b} : Set P) = Set.range (fun x : P ↦ sup (sup a x) (sup b x)) :=
  hsup.upperBounds_pair_eq_range a b

/-- Lemma 2.1(d): `c ∈ upperBounds {a, b}` iff `sup (sup a c) (sup b c) = c`. -/
theorem lem1_mem_upperBounds_iff {P : Type*} [PartialOrder P] {sup : P → P → P}
    (hsup : IsAssignedJoinDirectoid sup) {a b c : P} :
    c ∈ upperBounds ({a, b} : Set P) ↔ sup (sup a c) (sup b c) = c :=
  hsup.mem_upperBounds_pair_iff

/-! ### 2. Section 3: Pseudocomplemented Posets and Stone Posets -/

/-- In a pseudocomplemented quadruple `(star, zero)` on `P`, `lowerBounds {x, y} = {zero}` holds
iff `zero` is the greatest lower bound of `{x, y}`. -/
theorem lowerBounds_pair_eq_singleton_iff_isGLB {P : Type*} [PartialOrder P]
    {star : P → P} {zero : P} (hP : IsPseudocomplementedQuadruple star zero) {x y : P} :
    lowerBounds ({x, y} : Set P) = {zero} ↔ IsGLB {x, y} zero := by
  have hzero : ∀ z : P, zero ≤ z := (isPseudocomplementedQuadruple_iff.mp hP).1
  have hmem : zero ∈ lowerBounds ({x, y} : Set P) := by
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    exact ⟨hzero x, hzero y⟩
  refine ⟨fun h ↦ ⟨hmem, fun z hz ↦ (Set.mem_singleton_iff.mp (h ▸ hz)).le⟩, fun h ↦ ?_⟩
  ext z
  simp only [Set.mem_singleton_iff]
  exact ⟨fun hz ↦ le_antisymm (h.2 hz) (hzero z), fun hz ↦ hz ▸ hmem⟩

/-- In a pseudocomplemented quadruple `(star, zero)`, `zero` is the greatest lower bound of
`{x, star x}` for every `x : P`. -/
theorem isGLB_star_of_isPseudocomplementedQuadruple {P : Type*} [PartialOrder P]
    {star : P → P} {zero : P} (hP : IsPseudocomplementedQuadruple star zero) (x : P) :
    IsGLB {x, star x} zero :=
  (lowerBounds_pair_eq_singleton_iff_isGLB hP).mp
    ((isPseudocomplementedQuadruple_iff_three.mp hP).2.1 x)

/-- Algebraic conditions characterizing `(P, inf, star, zero)` assigned to a pseudocomplemented
poset (Theorem 3.4 `th1`). -/
def IsAssignedPseudocomplAlgebra {P : Type*} (inf : P → P → P) (star : P → P) (zero : P) : Prop :=
  (∀ x : P, inf zero x = zero) ∧
  (∀ x y : P, inf (inf x y) (inf (star x) y) = zero) ∧
  (∀ x y : P, (∀ z : P, inf (inf x z) (inf y z) = zero) → inf y (star x) = y)

/-- Logical characterization of `IsAssignedPseudocomplAlgebra`. -/
@[grind =] theorem isAssignedPseudocomplAlgebra_iff {P : Type*} {inf : P → P → P} {star : P → P}
    {zero : P} :
    IsAssignedPseudocomplAlgebra inf star zero ↔
      (∀ x : P, inf zero x = zero) ∧
      (∀ x y : P, inf (inf x y) (inf (star x) y) = zero) ∧
      (∀ x y : P, (∀ z : P, inf (inf x z) (inf y z) = zero) → inf y (star x) = y) := Iff.rfl

/-- Definitional formula for `IsAssignedPseudocomplAlgebra`. -/
theorem isAssignedPseudocomplAlgebra_def {P : Type*} (inf : P → P → P) (star : P → P) (zero : P) :
    IsAssignedPseudocomplAlgebra inf star zero =
      ((∀ x : P, inf zero x = zero) ∧
      (∀ x y : P, inf (inf x y) (inf (star x) y) = zero) ∧
      (∀ x y : P, (∀ z : P, inf (inf x z) (inf y z) = zero) → inf y (star x) = y)) :=
  propext isAssignedPseudocomplAlgebra_iff

private lemma lowerBounds_pair_eq_singleton_iff_forall_inf {P : Type*} [PartialOrder P]
    {inf : P → P → P} (hinf : IsAssignedMeetDirectoid inf) (a b zero : P) :
    lowerBounds ({a, b} : Set P) = {zero} ↔ ∀ z : P, inf (inf a z) (inf b z) = zero := by
  refine ⟨fun hL z ↦ ?_, fun hz ↦ ?_⟩
  · have hmem : inf (inf a z) (inf b z) ∈ lowerBounds ({a, b} : Set P) := by
      rw [lem1_lowerBounds_eq hinf a b]; exact ⟨z, rfl⟩
    rwa [hL, Set.mem_singleton_iff] at hmem
  · ext w
    simp only [Set.mem_singleton_iff]
    exact ⟨fun hw ↦ ((lem1_mem_lowerBounds_iff hinf).mp hw).symm.trans (hz w),
      fun hw ↦ hw ▸ (lem1_mem_lowerBounds_iff hinf).mpr (hz zero)⟩

/-- Theorem 3.4 (`th1`, quadruple form): `(star, zero)` is a pseudocomplemented quadruple iff
`(inf, star, zero)` satisfies `IsAssignedPseudocomplAlgebra`. -/
theorem isPseudocomplementedQuadruple_iff_assignedAlgebra {P : Type*} [PartialOrder P]
    (star : P → P) (zero : P) {inf : P → P → P} (hinf : IsAssignedMeetDirectoid inf) :
    IsPseudocomplementedQuadruple star zero ↔ IsAssignedPseudocomplAlgebra inf star zero := by
  rw [isPseudocomplementedQuadruple_iff_three, isAssignedPseudocomplAlgebra_iff]
  refine and_congr (forall_congr' fun _ ↦ hinf.le_iff) (and_congr ?_ ?_)
  · exact forall_congr' fun x ↦ lowerBounds_pair_eq_singleton_iff_forall_inf hinf x (star x) zero
  · exact forall_congr' fun x ↦ forall_congr' fun y ↦
      imp_congr (lowerBounds_pair_eq_singleton_iff_forall_inf hinf x y zero) hinf.le_iff

/-- Theorem 3.4 (`th1`): on `[OrderBot P]`, `star` makes `P` pseudocomplemented iff
`(inf, star, ⊥)` satisfies `IsAssignedPseudocomplAlgebra`. -/
theorem isPseudocomplementedPoset_iff_assignedAlgebra {P : Type*} [PartialOrder P] [OrderBot P]
    (star : P → P) {inf : P → P → P} (hinf : IsAssignedMeetDirectoid inf) :
    IsPseudocomplementedPoset P star ↔ IsAssignedPseudocomplAlgebra inf star ⊥ := by
  rw [← isPseudocomplementedQuadruple_bot_iff,
    isPseudocomplementedQuadruple_iff_assignedAlgebra star ⊥ hinf]

/-- Canonical assigned meet-directoid version of Theorem 3.4 (`th1`). -/
theorem isPseudocomplementedQuadruple_iff_assignedMeetDirectoidOp {P : Type*} [PartialOrder P]
    [IsCodirectedOrder P] (star : P → P) (zero : P) :
    IsPseudocomplementedQuadruple star zero ↔
      IsAssignedPseudocomplAlgebra assignedMeetDirectoidOp star zero :=
  isPseudocomplementedQuadruple_iff_assignedAlgebra star zero
    isAssignedMeetDirectoid_assignedMeetDirectoidOp

/-- In any Heyting algebra `P`, `(· ⊓ ·)`, `(·ᶜ)`, and `⊥` satisfy `IsAssignedPseudocomplAlgebra`.
-/
theorem isAssignedPseudocomplAlgebra_compl {P : Type*} [HeytingAlgebra P] :
    IsAssignedPseudocomplAlgebra (· ⊓ ·) (·ᶜ) (⊥ : P) :=
  (isPseudocomplementedPoset_iff_assignedAlgebra (·ᶜ) isAssignedMeetDirectoid_inf).mp
    isPseudocomplementedPoset_compl

/-- Algebraic conditions characterizing `(P, sup, inf, star, zero)` assigned to a Stone poset. -/
def IsAssignedStoneAlgebra {P : Type*} (sup inf : P → P → P) (star : P → P) (zero : P) : Prop :=
  IsAssignedPseudocomplAlgebra inf star zero ∧
    ∀ x y : P, sup (sup (star x) y) (sup (star (star x)) y) = star zero

/-- Logical characterization of `IsAssignedStoneAlgebra`. -/
@[grind =] theorem isAssignedStoneAlgebra_iff {P : Type*} {sup inf : P → P → P} {star : P → P}
    {zero : P} :
    IsAssignedStoneAlgebra sup inf star zero ↔
      IsAssignedPseudocomplAlgebra inf star zero ∧
        ∀ x y : P, sup (sup (star x) y) (sup (star (star x)) y) = star zero := Iff.rfl

/-- Definitional formula for `IsAssignedStoneAlgebra`. -/
theorem isAssignedStoneAlgebra_def {P : Type*} (sup inf : P → P → P) (star : P → P) (zero : P) :
    IsAssignedStoneAlgebra sup inf star zero =
      (IsAssignedPseudocomplAlgebra inf star zero ∧
        ∀ x y : P, sup (sup (star x) y) (sup (star (star x)) y) = star zero) :=
  propext isAssignedStoneAlgebra_iff

private lemma upperBounds_pair_eq_singleton_iff_forall_sup {P : Type*} [PartialOrder P]
    {sup : P → P → P} (hsup : IsAssignedJoinDirectoid sup) (a b one : P) :
    upperBounds ({a, b} : Set P) = {one} ↔ ∀ y : P, sup (sup a y) (sup b y) = one := by
  refine ⟨fun hU y ↦ ?_, fun hy ↦ ?_⟩
  · have hmem : sup (sup a y) (sup b y) ∈ upperBounds ({a, b} : Set P) := by
      rw [lem1_upperBounds_eq hsup a b]; exact ⟨y, rfl⟩
    rwa [hU, Set.mem_singleton_iff] at hmem
  · ext w
    simp only [Set.mem_singleton_iff]
    exact ⟨fun hw ↦ ((lem1_mem_upperBounds_iff hsup).mp hw).symm.trans (hy w),
      fun hw ↦ hw ▸ (lem1_mem_upperBounds_iff hsup).mpr (hy one)⟩

/-- Unlabelled Stone poset theorem (Section 3, quadruple form): `(star, zero)` is a Stone
quadruple iff `(sup, inf, star, zero)` satisfies `IsAssignedStoneAlgebra`. -/
theorem isStoneQuadruple_iff_assignedAlgebra {P : Type*} [PartialOrder P] (star : P → P)
    (zero : P) {sup inf : P → P → P} (hL : IsAssignedLambdaLattice sup inf) :
    IsStoneQuadruple star zero ↔ IsAssignedStoneAlgebra sup inf star zero := by
  obtain ⟨hsup, hinf⟩ := isAssignedLambdaLattice_iff.mp hL
  rw [isStoneQuadruple_iff, isAssignedStoneAlgebra_iff,
    isPseudocomplementedQuadruple_iff_assignedAlgebra star zero hinf]
  exact and_congr_right' (forall_congr' fun x ↦
    upperBounds_pair_eq_singleton_iff_forall_sup hsup (star x) (star (star x)) (star zero))

/-- Unlabelled Stone poset theorem (Section 3): on `[OrderBot P]`, `star` makes `P` a Stone poset
iff `(sup, inf, star, ⊥)` satisfies `IsAssignedStoneAlgebra`. -/
theorem isStonePoset_iff_assignedAlgebra {P : Type*} [PartialOrder P] [OrderBot P] (star : P → P)
    {sup inf : P → P → P} (hL : IsAssignedLambdaLattice sup inf) :
    IsStonePoset P star ↔ IsAssignedStoneAlgebra sup inf star ⊥ := by
  rw [← isStoneQuadruple_bot_iff, isStoneQuadruple_iff_assignedAlgebra star ⊥ hL]

/-- Canonical assigned directoid version of the Stone poset characterization theorem. -/
theorem isStoneQuadruple_iff_assignedDirectoidOps {P : Type*} [PartialOrder P] [IsDirectedOrder P]
    [IsCodirectedOrder P] (star : P → P) (zero : P) :
    IsStoneQuadruple star zero ↔
      IsAssignedStoneAlgebra assignedJoinDirectoidOp assignedMeetDirectoidOp star zero :=
  isStoneQuadruple_iff_assignedAlgebra star zero
    (isAssignedLambdaLattice_iff.mpr
      ⟨isAssignedJoinDirectoid_assignedJoinDirectoidOp,
        isAssignedMeetDirectoid_assignedMeetDirectoidOp⟩)

/-- In any Boolean algebra `P`, `(· ⊔ ·)`, `(· ⊓ ·)`, `(·ᶜ)`, and `⊥` satisfy
`IsAssignedStoneAlgebra`. -/
theorem isAssignedStoneAlgebra_compl {P : Type*} [BooleanAlgebra P] :
    IsAssignedStoneAlgebra (· ⊔ ·) (· ⊓ ·) (·ᶜ) (⊥ : P) :=
  (isStonePoset_iff_assignedAlgebra (·ᶜ) isAssignedLambdaLattice_sup_inf).mp isStonePoset_compl

/-- Theorem 3.6 (`th6`): cone-equality characterization of pseudocomplementation on a bounded
Larmerová–Rachůnek distributive poset satisfying `upperBounds {x, star x} = {⊤}`. -/
theorem isPseudocomplementedPoset_iff_cone_equalities {P : Type*} [PartialOrder P] [BoundedOrder P]
    (hdist : IsDistribPoset P) (star : P → P) (hU : ∀ x : P, upperBounds {x, star x} = {⊤}) :
    IsPseudocomplementedPoset P star ↔
      (∀ x : P, lowerBounds {x, star x} = {⊥}) ∧
        (∀ x y : P,
          upperBounds (insert (star x) (lowerBounds {x, y})) = upperBounds {star x, y}) :=
  isPseudocomplementedPoset_iff_of_isDistribPoset hdist star hU

/-! ### 3. Section 4: Relatively Pseudocomplemented Posets and Identities -/

/-- Pointwise unsharp residuation in a relatively pseudocomplemented quadruple `(imp, one)`. -/
theorem forall_mem_lowerBounds_le_iff_of_isRelPseudocomplementedQuadruple {P : Type*}
    [PartialOrder P] {imp : P → P → P} {one : P}
    (hP : IsRelPseudocomplementedQuadruple imp one) {a b c : P} :
    (∀ w ∈ lowerBounds ({a, c} : Set P), w ≤ b) ↔ c ≤ imp a b := by
  rw [← subset_lowerBounds_singleton_iff, hP.lowerBounds_pair_subset_iff_le_imp]

/-- Pointwise unsharp Modus Ponens in a relatively pseudocomplemented quadruple `(imp, one)`. -/
theorem forall_mem_lowerBounds_imp_le_of_isRelPseudocomplementedQuadruple {P : Type*}
    [PartialOrder P] {imp : P → P → P} {one : P}
    (hP : IsRelPseudocomplementedQuadruple imp one) (a b : P) :
    ∀ w ∈ lowerBounds ({a, imp a b} : Set P), w ≤ b :=
  subset_lowerBounds_singleton_iff.mp (hP.lowerBounds_pair_imp_subset a b)

/-- Algebraic conditions characterizing `(P, inf, imp, one)` assigned to a relatively
pseudocomplemented poset (Theorem 4.3 `th3`). -/
def IsAssignedRelPseudocomplAlgebra {P : Type*} (inf imp : P → P → P) (one : P) : Prop :=
  (∀ x : P, inf x one = x) ∧
  (∀ x y z : P, inf (inf (inf x z) (inf (imp x y) z)) y = inf (inf x z) (inf (imp x y) z)) ∧
  (∀ x y z : P,
    (∀ t : P, inf (inf (inf x t) (inf z t)) y = inf (inf x t) (inf z t)) → inf z (imp x y) = z)

/-- Logical characterization of `IsAssignedRelPseudocomplAlgebra`. -/
@[grind =] theorem isAssignedRelPseudocomplAlgebra_iff {P : Type*} {inf imp : P → P → P}
    {one : P} :
    IsAssignedRelPseudocomplAlgebra inf imp one ↔
      (∀ x : P, inf x one = x) ∧
      (∀ x y z : P, inf (inf (inf x z) (inf (imp x y) z)) y = inf (inf x z) (inf (imp x y) z)) ∧
      (∀ x y z : P,
        (∀ t : P, inf (inf (inf x t) (inf z t)) y = inf (inf x t) (inf z t)) →
          inf z (imp x y) = z) := Iff.rfl

/-- Definitional formula for `IsAssignedRelPseudocomplAlgebra`. -/
theorem isAssignedRelPseudocomplAlgebra_def {P : Type*} (inf imp : P → P → P) (one : P) :
    IsAssignedRelPseudocomplAlgebra inf imp one =
      ((∀ x : P, inf x one = x) ∧
      (∀ x y z : P, inf (inf (inf x z) (inf (imp x y) z)) y = inf (inf x z) (inf (imp x y) z)) ∧
      (∀ x y z : P,
        (∀ t : P, inf (inf (inf x t) (inf z t)) y = inf (inf x t) (inf z t)) →
          inf z (imp x y) = z)) :=
  propext isAssignedRelPseudocomplAlgebra_iff

private lemma lowerBounds_pair_subset_singleton_iff_forall_inf {P : Type*} [PartialOrder P]
    {inf : P → P → P} (hinf : IsAssignedMeetDirectoid inf) (a c b : P) :
    lowerBounds ({a, c} : Set P) ⊆ lowerBounds {b} ↔
      ∀ t : P, inf (inf (inf a t) (inf c t)) b = inf (inf a t) (inf c t) := by
  rw [subset_lowerBounds_singleton_iff, lem1_lowerBounds_eq hinf a c, Set.forall_mem_range]
  exact forall_congr' fun _ ↦ hinf.le_iff

/-- Theorem 4.3 (`th3`, quadruple form): `(imp, one)` is a relatively pseudocomplemented
quadruple iff `(inf, imp, one)` satisfies `IsAssignedRelPseudocomplAlgebra`. -/
theorem isRelPseudocomplementedQuadruple_iff_assignedAlgebra {P : Type*} [PartialOrder P]
    (imp : P → P → P) (one : P) {inf : P → P → P} (hinf : IsAssignedMeetDirectoid inf) :
    IsRelPseudocomplementedQuadruple imp one ↔ IsAssignedRelPseudocomplAlgebra inf imp one := by
  rw [isRelPseudocomplementedQuadruple_iff_three, isAssignedRelPseudocomplAlgebra_iff]
  refine and_congr (forall_congr' fun _ ↦ hinf.le_iff) (and_congr ?_ ?_)
  · exact forall_congr' fun x ↦ forall_congr' fun y ↦
      lowerBounds_pair_subset_singleton_iff_forall_inf hinf x (imp x y) y
  · exact forall_congr' fun x ↦ forall_congr' fun y ↦ forall_congr' fun z ↦
      imp_congr (lowerBounds_pair_subset_singleton_iff_forall_inf hinf x z y) hinf.le_iff

/-- Theorem 4.3 (`th3`): on `[OrderTop P]`, `imp` makes `P` relatively pseudocomplemented iff
`(inf, imp, ⊤)` satisfies `IsAssignedRelPseudocomplAlgebra`. -/
theorem isRelPseudocomplementedPoset_iff_assignedAlgebra {P : Type*} [PartialOrder P] [OrderTop P]
    (imp : P → P → P) {inf : P → P → P} (hinf : IsAssignedMeetDirectoid inf) :
    IsRelPseudocomplementedPoset P imp ↔ IsAssignedRelPseudocomplAlgebra inf imp ⊤ := by
  rw [← isRelPseudocomplementedQuadruple_top_iff,
    isRelPseudocomplementedQuadruple_iff_assignedAlgebra imp ⊤ hinf]

/-- Canonical assigned meet-directoid version of Theorem 4.3 (`th3`). -/
theorem isRelPseudocomplementedQuadruple_iff_assignedMeetDirectoidOp {P : Type*} [PartialOrder P]
    [IsCodirectedOrder P] (imp : P → P → P) (one : P) :
    IsRelPseudocomplementedQuadruple imp one ↔
      IsAssignedRelPseudocomplAlgebra assignedMeetDirectoidOp imp one :=
  isRelPseudocomplementedQuadruple_iff_assignedAlgebra imp one
    isAssignedMeetDirectoid_assignedMeetDirectoidOp

/-- In any Heyting algebra `P`, `(· ⊓ ·)`, `(· ⇨ ·)`, and `⊤` satisfy
`IsAssignedRelPseudocomplAlgebra`. -/
theorem isAssignedRelPseudocomplAlgebra_himp {P : Type*} [HeytingAlgebra P] :
    IsAssignedRelPseudocomplAlgebra (· ⊓ ·) (· ⇨ ·) (⊤ : P) :=
  (isRelPseudocomplementedPoset_iff_assignedAlgebra (· ⇨ ·) isAssignedMeetDirectoid_inf).mp
    isRelPseudocomplementedPoset_himp

namespace IsAssignedRelPseudocomplAlgebra

section DirectoidIdentities
variable {P : Type*} [CommMeetDirectoid P] {imp : P → P → P} {one : P}

/-- Theorem 4.4(a) (`th4`): purely algebraic derivation of `imp x x = one`. -/
theorem imp_self_eq_one (hA : IsAssignedRelPseudocomplAlgebra (· ⊓ ·) imp one) (x : P) :
    imp x x = one := by
  obtain ⟨h1, _, h3⟩ := isAssignedRelPseudocomplAlgebra_iff.mp hA
  have hone : one ⊓ imp x x = one := h3 x x one fun t ↦ by
    rw [CommMeetDirectoid.inf_comm _ x, CommMeetDirectoid.inf_absorb_right]
  rw [← h1 (imp x x), CommMeetDirectoid.inf_comm, hone]

/-- Theorem 4.4(b) (`th4`): purely algebraic derivation of `imp one x = x`. -/
theorem one_imp_eq (hA : IsAssignedRelPseudocomplAlgebra (· ⊓ ·) imp one) (x : P) :
    imp one x = x := by
  obtain ⟨h1, h2, h3⟩ := isAssignedRelPseudocomplAlgebra_iff.mp hA
  have h1' : ∀ u : P, one ⊓ u = u := fun u ↦ (CommMeetDirectoid.inf_comm one u).trans (h1 u)
  have hle : imp one x ⊓ x = imp one x := by
    have h := h2 one x one
    rwa [CommMeetDirectoid.inf_idem, h1 (imp one x), h1' (imp one x)] at h
  have hge : x ⊓ imp one x = x := h3 one x x fun t ↦ by
    rw [h1' t, CommMeetDirectoid.inf_right_self', CommMeetDirectoid.inf_left_self]
  exact hle.symm.trans ((CommMeetDirectoid.inf_comm (imp one x) x).trans hge)

/-- Theorem 4.4(c) (`th4`): purely algebraic derivation of `x ⊓ imp (imp x y) y = x`. -/
theorem inf_imp_imp_eq (hA : IsAssignedRelPseudocomplAlgebra (· ⊓ ·) imp one) (x y : P) :
    x ⊓ imp (imp x y) y = x := by
  obtain ⟨_, h2, h3⟩ := isAssignedRelPseudocomplAlgebra_iff.mp hA
  exact h3 (imp x y) y x fun t ↦ by
    rw [CommMeetDirectoid.inf_comm (imp x y ⊓ t) (x ⊓ t)]
    exact h2 x y t

/-- Bundled equational laws `imp x x = one`, `imp one x = x`, and `x ⊓ imp (imp x y) y = x`. -/
theorem identities (hA : IsAssignedRelPseudocomplAlgebra (· ⊓ ·) imp one) :
    (∀ x : P, imp x x = one) ∧ (∀ x : P, imp one x = x) ∧
      (∀ x y : P, x ⊓ imp (imp x y) y = x) :=
  ⟨hA.imp_self_eq_one, hA.one_imp_eq, hA.inf_imp_imp_eq⟩

end DirectoidIdentities
end IsAssignedRelPseudocomplAlgebra

/-- Theorem 4.4 (`th4`) for any algebra `(P, inf, imp, one)` assigned to `(P, ≤, imp, one)`. -/
theorem assignedRelPseudocomplAlgebra_identities {P : Type*} [PartialOrder P]
    {inf imp : P → P → P} {one : P} (hP : IsRelPseudocomplementedQuadruple imp one)
    (hinf : IsAssignedMeetDirectoid inf) :
    (∀ x : P, imp x x = one) ∧ (∀ x : P, imp one x = x) ∧
      (∀ x y : P, inf x (imp (imp x y) y) = x) := by
  let _ : CommMeetDirectoid P := hinf.toCommMeetDirectoid
  exact ((isRelPseudocomplementedQuadruple_iff_assignedAlgebra imp one hinf).mp hP).identities

end Papers.arxiv_2103_12582
