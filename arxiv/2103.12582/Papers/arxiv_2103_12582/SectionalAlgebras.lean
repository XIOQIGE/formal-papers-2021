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

import Papers.arxiv_2103_12582.ConeAlgebras

/-!
# Assigned Algebras for Sectionally and Strongly Sectionally Pseudocomplemented Posets

Formalization of Section 5 of `arXiv:2103.12582v1`: closed-interval sectional adjointness and the
counterexample on `Bool` refuting the unrestricted converse (`erratum2`), characterization theorems
for sectionally pseudocomplemented posets with and without top (`th2`), algebraic derivations of
`sectImp x x = one` and `sectImp one x = x` (`th5`, `equ1`, `equ2`), upper-bound absorption
`x ⊓ sectImp (sectImp (x ⊔ y) y) y = x`, and the strongly sectionally pseudocomplemented poset
characterization.

## Main declarations

- `erratum2_sectImp_glb_counterexample_bool`, `sectImp_isGLB_iff_mem_Icc_of_le`,
  `sectImp_isGLB_self_of_le`.
- `IsAssignedSectPseudocomplAlgebra`, `IsAssignedSectPseudocomplTopAlgebra`,
  `IsAssignedStronglySectPseudocomplAlgebra`.
- `isSectPseudocomplementedPoset_iff_assignedAlgebra`,
  `isSectPseudocomplementedWithTop_iff_assignedAlgebra`,
  `isSectPseudocomplementedPoset_iff_assignedTopAlgebra`.
- `lambdaLattice_inf_eq_left_iff_sup_eq_right_one`,
  `IsAssignedSectPseudocomplAlgebra.inf_sup_sectImp_eq`,
  `assignedSectPseudocomplAlgebra_inf_sup_sectImp_eq`,
  `IsAssignedSectPseudocomplTopAlgebra.sectImp_self_eq_one`,
  `IsAssignedSectPseudocomplTopAlgebra.one_sectImp_eq`,
  `assignedSectPseudocomplTopAlgebra_identities`.
- `isStronglySectPseudocomplementedQuadruple_iff_assignedAlgebra`,
  `isStronglySectPseudocomplementedPoset_iff_assignedAlgebra`,
  `IsAssignedStronglySectPseudocomplAlgebra.identities`.
-/

public section

namespace Papers.arxiv_2103_12582

open Order

/-! ### 1. Section 5 Adjointness Remark, Counterexample, and Closed-Interval Repair -/

/-- Counterexample on `Bool` showing that for `b ≤ a` in a sectionally pseudocomplemented poset,
`c ≤ sectImp a b` alone (without `b ≤ c`) does not imply `IsGLB {a, c} b`: at `a = b = true` and
`c = false`, `Bool` is sectionally pseudocomplemented by `(· ⇨ ·)`, `true ≤ true`, and
`false ≤ (true ⇨ true)`, yet `¬ IsGLB {true, false} true`. -/
theorem erratum2_sectImp_glb_counterexample_bool :
    IsSectPseudocomplementedPoset Bool (· ⇨ ·) ∧
      (true ≤ true) ∧
      (false ≤ (true ⇨ true)) ∧
      ¬ IsGLB ({true, false} : Set Bool) true := by
  refine ⟨(isStronglySectPseudocomplementedPoset_iff.mp
      (isStronglySectPseudocomplementedPoset_of_heytingAlgebra (P := Bool))).1,
    le_rfl, Bool.false_le _, fun h ↦ ?_⟩
  have htf : true ≤ false := h.1 (Set.mem_insert_of_mem true (Set.mem_singleton false))
  exact (by decide : ¬ (true ≤ false)) htf

/-- Closed-interval sectional adjointness: when `b ≤ a` in a sectionally pseudocomplemented poset,
`b` is the greatest lower bound of `{a, c}` iff `b ≤ c` and `c ≤ sectImp a b`. -/
theorem sectImp_isGLB_iff_mem_Icc_of_le {P : Type*} [PartialOrder P] {sectImp : P → P → P}
    (hP : IsSectPseudocomplementedPoset P sectImp) {a b c : P} (hba : b ≤ a) :
    IsGLB {a, c} b ↔ b ≤ c ∧ c ≤ sectImp a b :=
  hP.isGLB_iff_le_and_le_sectImp_of_le hba

/-- Restricted sectional Modus Ponens: when `b ≤ a` in a sectionally pseudocomplemented poset,
`b` is the greatest lower bound of `{a, sectImp a b}`. -/
theorem sectImp_isGLB_self_of_le {P : Type*} [PartialOrder P] {sectImp : P → P → P}
    (hP : IsSectPseudocomplementedPoset P sectImp) {a b : P} (hba : b ≤ a) :
    IsGLB {a, sectImp a b} b :=
  hP.isGLB_sectImp_of_le hba

/-! ### 2. Assigned Algebras for Sectionally Pseudocomplemented Posets (Theorem 5.4 `th2`) -/

/-- Algebraic conditions characterizing `(P, sup, inf, sectImp)` assigned to a sectionally
pseudocomplemented poset `(P, ≤, sectImp)`. -/
def IsAssignedSectPseudocomplAlgebra {P : Type*} (sup inf sectImp : P → P → P) : Prop :=
  (∀ x y : P, inf y (sectImp x y) = y) ∧
  (∀ x y z : P,
    (∀ t : P, inf (inf (sup (sup x t) (sup y t)) z) (inf (sectImp x y) z) = z) → inf z y = z) ∧
  (∀ x y z : P,
    (∀ s : P,
      ((∀ t : P, inf (inf (sup (sup x t) (sup y t)) s) (inf z s) = s) ↔ inf s y = s)) →
    inf z (sectImp x y) = z)

/-- Logical characterization of `IsAssignedSectPseudocomplAlgebra`. -/
@[grind =] theorem isAssignedSectPseudocomplAlgebra_iff {P : Type*}
    {sup inf sectImp : P → P → P} :
    IsAssignedSectPseudocomplAlgebra sup inf sectImp ↔
      (∀ x y : P, inf y (sectImp x y) = y) ∧
      (∀ x y z : P,
        (∀ t : P, inf (inf (sup (sup x t) (sup y t)) z) (inf (sectImp x y) z) = z) →
          inf z y = z) ∧
      (∀ x y z : P,
        (∀ s : P,
          ((∀ t : P, inf (inf (sup (sup x t) (sup y t)) s) (inf z s) = s) ↔ inf s y = s)) →
        inf z (sectImp x y) = z) := Iff.rfl

/-- Definitional formula for `IsAssignedSectPseudocomplAlgebra`. -/
theorem isAssignedSectPseudocomplAlgebra_def {P : Type*} (sup inf sectImp : P → P → P) :
    IsAssignedSectPseudocomplAlgebra sup inf sectImp =
      ((∀ x y : P, inf y (sectImp x y) = y) ∧
      (∀ x y z : P,
        (∀ t : P, inf (inf (sup (sup x t) (sup y t)) z) (inf (sectImp x y) z) = z) →
          inf z y = z) ∧
      (∀ x y z : P,
        (∀ s : P,
          ((∀ t : P, inf (inf (sup (sup x t) (sup y t)) s) (inf z s) = s) ↔ inf s y = s)) →
        inf z (sectImp x y) = z)) :=
  propext isAssignedSectPseudocomplAlgebra_iff

/-- Algebraic conditions characterizing `(P, sup, inf, sectImp, one)` assigned to a sectionally
pseudocomplemented poset with top `one`. -/
def IsAssignedSectPseudocomplTopAlgebra {P : Type*} (sup inf sectImp : P → P → P) (one : P) :
    Prop :=
  IsAssignedSectPseudocomplAlgebra sup inf sectImp ∧ ∀ x : P, inf x one = x

/-- Logical characterization of `IsAssignedSectPseudocomplTopAlgebra`. -/
@[grind =] theorem isAssignedSectPseudocomplTopAlgebra_iff {P : Type*}
    {sup inf sectImp : P → P → P} {one : P} :
    IsAssignedSectPseudocomplTopAlgebra sup inf sectImp one ↔
      IsAssignedSectPseudocomplAlgebra sup inf sectImp ∧ ∀ x : P, inf x one = x := Iff.rfl

/-- Definitional formula for `IsAssignedSectPseudocomplTopAlgebra`. -/
theorem isAssignedSectPseudocomplTopAlgebra_def {P : Type*} (sup inf sectImp : P → P → P)
    (one : P) :
    IsAssignedSectPseudocomplTopAlgebra sup inf sectImp one =
      (IsAssignedSectPseudocomplAlgebra sup inf sectImp ∧ ∀ x : P, inf x one = x) :=
  propext isAssignedSectPseudocomplTopAlgebra_iff

/-- Algebraic conditions characterizing `(P, sup, inf, sectImp, one)` assigned to a strongly
sectionally pseudocomplemented poset. -/
def IsAssignedStronglySectPseudocomplAlgebra {P : Type*} (sup inf sectImp : P → P → P) (one : P) :
    Prop :=
  IsAssignedSectPseudocomplTopAlgebra sup inf sectImp one ∧
    ∀ x y : P, inf x (sectImp (sectImp x y) y) = x

/-- Logical characterization of `IsAssignedStronglySectPseudocomplAlgebra`. -/
@[grind =] theorem isAssignedStronglySectPseudocomplAlgebra_iff {P : Type*}
    {sup inf sectImp : P → P → P} {one : P} :
    IsAssignedStronglySectPseudocomplAlgebra sup inf sectImp one ↔
      IsAssignedSectPseudocomplTopAlgebra sup inf sectImp one ∧
        ∀ x y : P, inf x (sectImp (sectImp x y) y) = x := Iff.rfl

/-- Definitional formula for `IsAssignedStronglySectPseudocomplAlgebra`. -/
theorem isAssignedStronglySectPseudocomplAlgebra_def {P : Type*} (sup inf sectImp : P → P → P)
    (one : P) :
    IsAssignedStronglySectPseudocomplAlgebra sup inf sectImp one =
      (IsAssignedSectPseudocomplTopAlgebra sup inf sectImp one ∧
        ∀ x y : P, inf x (sectImp (sectImp x y) y) = x) :=
  propext isAssignedStronglySectPseudocomplAlgebra_iff

private lemma mem_lowerBounds_insert_upperBounds_iff_forall {P : Type*} [PartialOrder P]
    {sup inf : P → P → P} (hsup : IsAssignedJoinDirectoid sup) (hinf : IsAssignedMeetDirectoid inf)
    (x y w s : P) :
    s ∈ lowerBounds (insert w (upperBounds ({x, y} : Set P))) ↔
      ∀ t : P, inf (inf (sup (sup x t) (sup y t)) s) (inf w s) = s := by
  have hpair : ∀ u : P, s ≤ u ∧ s ≤ w ↔ s ∈ lowerBounds ({u, w} : Set P) := fun u ↦ by
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
  rw [lowerBounds_insert, lem1_upperBounds_eq hsup x y, Set.mem_inter_iff, Set.mem_Iic,
    mem_lowerBounds, Set.forall_mem_range]
  refine ⟨fun ⟨hsw, ht⟩ t ↦ (lem1_mem_lowerBounds_iff hinf).mp ((hpair _).mp ⟨ht t, hsw⟩),
    fun ht ↦ ?_⟩
  have htx : ∀ t : P, s ≤ sup (sup x t) (sup y t) ∧ s ≤ w :=
    fun t ↦ (hpair _).mpr ((lem1_mem_lowerBounds_iff hinf).mpr (ht t))
  exact ⟨(htx x).2, fun t ↦ (htx t).1⟩

/-- Theorem 5.4(a) (`th2`): given an assigned $\lambda$-lattice `(sup, inf)` on `P`, `sectImp`
makes `P` sectionally pseudocomplemented iff `(sup, inf, sectImp)` satisfies
`IsAssignedSectPseudocomplAlgebra`. -/
theorem isSectPseudocomplementedPoset_iff_assignedAlgebra {P : Type*} [PartialOrder P]
    (sectImp : P → P → P) {sup inf : P → P → P} (hL : IsAssignedLambdaLattice sup inf) :
    IsSectPseudocomplementedPoset P sectImp ↔
      IsAssignedSectPseudocomplAlgebra sup inf sectImp := by
  obtain ⟨hsup, hinf⟩ := isAssignedLambdaLattice_iff.mp hL
  rw [isSectPseudocomplementedPoset_iff_three, isAssignedSectPseudocomplAlgebra_iff]
  refine and_congr (forall_congr' fun _ ↦ forall_congr' fun _ ↦ hinf.le_iff) (and_congr ?_ ?_)
  · refine forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
    rw [subset_lowerBounds_singleton_iff]
    exact forall_congr' fun z ↦
      imp_congr (mem_lowerBounds_insert_upperBounds_iff_forall hsup hinf x y (sectImp x y) z)
        hinf.le_iff
  · refine forall_congr' fun x ↦ forall_congr' fun y ↦ forall_congr' fun z ↦
      imp_congr ?_ hinf.le_iff
    rw [Set.ext_iff]
    refine forall_congr' fun s ↦ iff_congr
      (mem_lowerBounds_insert_upperBounds_iff_forall hsup hinf x y z s) ?_
    simp only [lowerBounds_singleton, Set.mem_Iic, hinf.le_iff]

/-- Theorem 5.4(b) (`th2`): `(sectImp, one)` forms a sectionally pseudocomplemented poset with
top `one` iff `(sup, inf, sectImp, one)` satisfies `IsAssignedSectPseudocomplTopAlgebra`. -/
theorem isSectPseudocomplementedWithTop_iff_assignedAlgebra {P : Type*} [PartialOrder P]
    (sectImp : P → P → P) (one : P) {sup inf : P → P → P} (hL : IsAssignedLambdaLattice sup inf) :
    IsSectPseudocomplementedWithTop sectImp one ↔
      IsAssignedSectPseudocomplTopAlgebra sup inf sectImp one := by
  obtain ⟨_, hinf⟩ := isAssignedLambdaLattice_iff.mp hL
  rw [isSectPseudocomplementedWithTop_iff, isAssignedSectPseudocomplTopAlgebra_iff,
    isSectPseudocomplementedPoset_iff_assignedAlgebra sectImp hL]
  exact and_congr_right' (forall_congr' fun _ ↦ hinf.le_iff)

/-- On `[OrderTop P]`, `sectImp` makes `P` sectionally pseudocomplemented iff
`(sup, inf, sectImp, ⊤)` satisfies `IsAssignedSectPseudocomplTopAlgebra`. -/
theorem isSectPseudocomplementedPoset_iff_assignedTopAlgebra {P : Type*} [PartialOrder P]
    [OrderTop P] (sectImp : P → P → P) {sup inf : P → P → P}
    (hL : IsAssignedLambdaLattice sup inf) :
    IsSectPseudocomplementedPoset P sectImp ↔
      IsAssignedSectPseudocomplTopAlgebra sup inf sectImp ⊤ := by
  rw [← isSectPseudocomplementedWithTop_top_iff,
    isSectPseudocomplementedWithTop_iff_assignedAlgebra sectImp ⊤ hL]

/-- Canonical assigned directoid ops version of Theorem 5.4(a). -/
theorem isSectPseudocomplementedPoset_iff_assignedDirectoidOps {P : Type*} [PartialOrder P]
    [IsDirectedOrder P] [IsCodirectedOrder P] (sectImp : P → P → P) :
    IsSectPseudocomplementedPoset P sectImp ↔
      IsAssignedSectPseudocomplAlgebra assignedJoinDirectoidOp assignedMeetDirectoidOp sectImp :=
  isSectPseudocomplementedPoset_iff_assignedAlgebra sectImp (isAssignedLambdaLattice_iff.mpr
    ⟨isAssignedJoinDirectoid_assignedJoinDirectoidOp,
      isAssignedMeetDirectoid_assignedMeetDirectoidOp⟩)

/-- Canonical assigned directoid ops version of Theorem 5.4(b). -/
theorem isSectPseudocomplementedWithTop_iff_assignedDirectoidOps {P : Type*} [PartialOrder P]
    [IsDirectedOrder P] [IsCodirectedOrder P] (sectImp : P → P → P) (one : P) :
    IsSectPseudocomplementedWithTop sectImp one ↔
      IsAssignedSectPseudocomplTopAlgebra
        assignedJoinDirectoidOp assignedMeetDirectoidOp sectImp one :=
  isSectPseudocomplementedWithTop_iff_assignedAlgebra sectImp one (isAssignedLambdaLattice_iff.mpr
    ⟨isAssignedJoinDirectoid_assignedJoinDirectoidOp,
      isAssignedMeetDirectoid_assignedMeetDirectoidOp⟩)

/-! ### 3. Algebraic Identities on $\lambda$-Lattices (Theorem 5.5 `th5` & Strongly SPC) -/

/-- In any Snášel $\lambda$-lattice, an element `one` is a right identity for $\sqcap$ iff it is a
right absorbing top element for $\sqcup$. -/
theorem lambdaLattice_inf_eq_left_iff_sup_eq_right_one {L : Type*} [LambdaLattice L] (one : L) :
    (∀ x : L, x ⊓ one = x) ↔ (∀ x : L, x ⊔ one = one) :=
  forall_congr' fun x ↦ LambdaLattice.inf_eq_left_iff_sup_eq_right x one

namespace IsAssignedSectPseudocomplAlgebra

/-- Purely algebraic derivation of `x ⊓ sectImp (sectImp (x ⊔ y) y) y = x` in any $\lambda$-lattice
`(P, ⊔, ⊓)` satisfying `IsAssignedSectPseudocomplAlgebra (· ⊔ ·) (· ⊓ ·) sectImp`. -/
theorem inf_sup_sectImp_eq {P : Type*} [LambdaLattice P] {sectImp : P → P → P}
    (hA : IsAssignedSectPseudocomplAlgebra (· ⊔ ·) (· ⊓ ·) sectImp) (x y : P) :
    x ⊓ sectImp (sectImp (x ⊔ y) y) y = x := by
  let supI (a b : LambdaLattice.InducedPoset P) : LambdaLattice.InducedPoset P :=
    ⟨a.toDirectoid ⊔ b.toDirectoid⟩
  let infI (a b : LambdaLattice.InducedPoset P) : LambdaLattice.InducedPoset P :=
    ⟨a.toDirectoid ⊓ b.toDirectoid⟩
  let sectI (a b : LambdaLattice.InducedPoset P) : LambdaLattice.InducedPoset P :=
    ⟨sectImp a.toDirectoid b.toDirectoid⟩
  have hLI : IsAssignedLambdaLattice supI infI :=
    isAssignedLambdaLattice_iff_axioms.mpr
      ⟨fun a b ↦ LambdaLattice.InducedPoset.ext (LambdaLattice.sup_comm _ _),
       fun a b ↦ LambdaLattice.InducedPoset.ext (LambdaLattice.inf_comm _ _),
       fun a b c ↦ LambdaLattice.InducedPoset.ext (LambdaLattice.sup_absorb_right _ _ _),
       fun a b c ↦ LambdaLattice.InducedPoset.ext (LambdaLattice.inf_absorb_right _ _ _),
       fun a b ↦ LambdaLattice.InducedPoset.ext (LambdaLattice.inf_sup_self _ _),
       fun a b ↦ LambdaLattice.InducedPoset.ext (LambdaLattice.sup_inf_self _ _),
       fun a b ↦ LambdaLattice.InducedPoset.le_iff.trans
         (LambdaLattice.InducedPoset.ext_iff.symm)⟩
  obtain ⟨h1, h2, h3⟩ := isAssignedSectPseudocomplAlgebra_iff.mp hA
  have hAI : IsAssignedSectPseudocomplAlgebra supI infI sectI :=
    isAssignedSectPseudocomplAlgebra_iff.mpr
      ⟨fun a b ↦ LambdaLattice.InducedPoset.ext (h1 _ _),
       fun a b c ht ↦ LambdaLattice.InducedPoset.ext
         (h2 _ _ _ fun t ↦ congrArg LambdaLattice.InducedPoset.toDirectoid (ht ⟨t⟩)),
       fun a b c hs ↦ LambdaLattice.InducedPoset.ext
         (h3 _ _ _ fun s ↦ ⟨fun ht ↦ congrArg LambdaLattice.InducedPoset.toDirectoid
             ((hs ⟨s⟩).mp fun t ↦ LambdaLattice.InducedPoset.ext (ht t.toDirectoid)),
           fun hsy t ↦
             congrArg LambdaLattice.InducedPoset.toDirectoid
               ((hs ⟨s⟩).mpr (LambdaLattice.InducedPoset.ext hsy) ⟨t⟩)⟩)⟩
  have hPI : IsSectPseudocomplementedPoset (LambdaLattice.InducedPoset P) sectI :=
    (isSectPseudocomplementedPoset_iff_assignedAlgebra sectI hLI).mpr hAI
  have hyu : (⟨y⟩ : LambdaLattice.InducedPoset P) ≤ ⟨x ⊔ y⟩ :=
    LambdaLattice.InducedPoset.le_iff.mpr (LambdaLattice.self_inf_sup' y x)
  have hxle : (⟨x⟩ : LambdaLattice.InducedPoset P) ≤ ⟨x ⊔ y⟩ :=
    LambdaLattice.InducedPoset.le_iff.mpr (LambdaLattice.self_inf_sup x y)
  exact LambdaLattice.InducedPoset.le_iff.mp (hxle.trans (hPI.le_sectImp_sectImp_of_le hyu))

end IsAssignedSectPseudocomplAlgebra

namespace IsAssignedSectPseudocomplTopAlgebra

section LambdaIdentities
variable {P : Type*} [LambdaLattice P] {sectImp : P → P → P} {one : P}

/-- Theorem 5.5(a) (`th5`): purely algebraic derivation of `sectImp x x = one`. -/
theorem sectImp_self_eq_one
    (hA : IsAssignedSectPseudocomplTopAlgebra (· ⊔ ·) (· ⊓ ·) sectImp one) (x : P) :
    sectImp x x = one := by
  obtain ⟨hS, h4⟩ := isAssignedSectPseudocomplTopAlgebra_iff.mp hA
  obtain ⟨_, _, h3⟩ := isAssignedSectPseudocomplAlgebra_iff.mp hS
  have h1' : ∀ u : P, one ⊓ u = u := fun u ↦ (LambdaLattice.inf_comm one u).trans (h4 u)
  have hone : one ⊓ sectImp x x = one := h3 x x one fun s ↦ by
    have hsimp : ∀ t : P, (((x ⊔ t) ⊔ (x ⊔ t)) ⊓ s) ⊓ (one ⊓ s) = (x ⊔ t) ⊓ s := fun t ↦ by
      rw [CommJoinDirectoid.sup_idem, h1' s, CommMeetDirectoid.inf_left_self']
    simp only [hsimp]
    refine ⟨fun ht ↦ ?_, fun hsx t ↦ ?_⟩
    · have hxx := ht x
      rwa [CommJoinDirectoid.sup_idem, LambdaLattice.inf_comm] at hxx
    · have habs := LambdaLattice.inf_absorb_right (x ⊔ t) x s
      rwa [LambdaLattice.inf_sup_self, LambdaLattice.inf_comm x s, hsx] at habs
  exact (h1' (sectImp x x)).symm.trans hone

/-- Theorem 5.5(b) (`th5`): purely algebraic derivation of `sectImp one x = x`. -/
theorem one_sectImp_eq
    (hA : IsAssignedSectPseudocomplTopAlgebra (· ⊔ ·) (· ⊓ ·) sectImp one) (x : P) :
    sectImp one x = x := by
  obtain ⟨hS, h4⟩ := isAssignedSectPseudocomplTopAlgebra_iff.mp hA
  obtain ⟨h1, h2, _⟩ := isAssignedSectPseudocomplAlgebra_iff.mp hS
  have hsup1 : ∀ u : P, one ⊔ u = one := fun u ↦
    (LambdaLattice.sup_comm one u).trans
      ((lambdaLattice_inf_eq_left_iff_sup_eq_right_one one).mp h4 u)
  have h1' : ∀ u : P, one ⊓ u = u := fun u ↦ (LambdaLattice.inf_comm one u).trans (h4 u)
  have hle : sectImp one x ⊓ x = sectImp one x := h2 one x (sectImp one x) fun t ↦ by
    rw [hsup1 t, hsup1 (x ⊔ t), h1' (sectImp one x), CommMeetDirectoid.inf_idem,
      CommMeetDirectoid.inf_idem]
  have hge : x ⊓ sectImp one x = x := h1 one x
  exact hle.symm.trans ((LambdaLattice.inf_comm (sectImp one x) x).trans hge)

/-- Bundled equational laws `sectImp x x = one` and `sectImp one x = x` (Theorem 5.5 `th5`). -/
theorem identities (hA : IsAssignedSectPseudocomplTopAlgebra (· ⊔ ·) (· ⊓ ·) sectImp one) :
    (∀ x : P, sectImp x x = one) ∧ (∀ x : P, sectImp one x = x) :=
  ⟨hA.sectImp_self_eq_one, hA.one_sectImp_eq⟩

end LambdaIdentities
end IsAssignedSectPseudocomplTopAlgebra

/-- Theorem 5.5 (`th5`) for any algebra `(P, sup, inf, sectImp, one)` assigned to a sectionally
pseudocomplemented poset `(P, ≤, sectImp, one)` with top `one`. -/
theorem assignedSectPseudocomplTopAlgebra_identities {P : Type*} [PartialOrder P]
    {sup inf sectImp : P → P → P} {one : P} (hP : IsSectPseudocomplementedWithTop sectImp one)
    (hL : IsAssignedLambdaLattice sup inf) :
    (∀ x : P, sectImp x x = one) ∧ (∀ x : P, sectImp one x = x) := by
  let _ : LambdaLattice P := hL.toLambdaLattice
  exact ((isSectPseudocomplementedWithTop_iff_assignedAlgebra sectImp one hL).mp hP).identities

/-- Upper-bound double-implication absorption `inf x (sectImp (sectImp (sup x y) y) y) = x`
for any algebra `(P, sup, inf, sectImp)` assigned to `(P, ≤, sectImp)`. -/
theorem assignedSectPseudocomplAlgebra_inf_sup_sectImp_eq {P : Type*} [PartialOrder P]
    {sup inf sectImp : P → P → P} (hP : IsSectPseudocomplementedPoset P sectImp)
    (hL : IsAssignedLambdaLattice sup inf) (x y : P) :
    inf x (sectImp (sectImp (sup x y) y) y) = x := by
  obtain ⟨hsup, hinf⟩ := isAssignedLambdaLattice_iff.mp hL
  exact hinf.eq_left_of_le
    ((hsup.le_sup_left x y).trans (hP.le_sectImp_sectImp_of_le (hsup.le_sup_right x y)))

/-- Unlabelled strongly sectionally pseudocomplemented theorem (Section 5, quadruple form). -/
theorem isStronglySectPseudocomplementedQuadruple_iff_assignedAlgebra {P : Type*} [PartialOrder P]
    (sectImp : P → P → P) (one : P) {sup inf : P → P → P} (hL : IsAssignedLambdaLattice sup inf) :
    IsStronglySectPseudocomplementedQuadruple sectImp one ↔
      IsAssignedStronglySectPseudocomplAlgebra sup inf sectImp one := by
  obtain ⟨_, hinf⟩ := isAssignedLambdaLattice_iff.mp hL
  rw [isStronglySectPseudocomplementedQuadruple_iff, isAssignedStronglySectPseudocomplAlgebra_iff,
    isSectPseudocomplementedWithTop_iff_assignedAlgebra sectImp one hL]
  exact and_congr_right' (forall_congr' fun _ ↦ forall_congr' fun _ ↦ hinf.le_iff)

/-- Unlabelled strongly sectionally pseudocomplemented theorem (Section 5): on `[OrderTop P]`,
`sectImp` makes `P` strongly sectionally pseudocomplemented iff `(sup, inf, sectImp, ⊤)` satisfies
`IsAssignedStronglySectPseudocomplAlgebra`. -/
theorem isStronglySectPseudocomplementedPoset_iff_assignedAlgebra {P : Type*} [PartialOrder P]
    [OrderTop P] (sectImp : P → P → P) {sup inf : P → P → P}
    (hL : IsAssignedLambdaLattice sup inf) :
    IsStronglySectPseudocomplementedPoset P sectImp ↔
      IsAssignedStronglySectPseudocomplAlgebra sup inf sectImp ⊤ := by
  rw [← isStronglySectPseudocomplementedQuadruple_top_iff,
    isStronglySectPseudocomplementedQuadruple_iff_assignedAlgebra sectImp ⊤ hL]

/-- Canonical assigned directoid ops version of the strongly SPC characterization theorem. -/
theorem isStronglySectPseudocomplementedQuadruple_iff_assignedDirectoidOps {P : Type*}
    [PartialOrder P] [IsDirectedOrder P] [IsCodirectedOrder P] (sectImp : P → P → P) (one : P) :
    IsStronglySectPseudocomplementedQuadruple sectImp one ↔
      IsAssignedStronglySectPseudocomplAlgebra
        assignedJoinDirectoidOp assignedMeetDirectoidOp sectImp one :=
  isStronglySectPseudocomplementedQuadruple_iff_assignedAlgebra sectImp one
    (isAssignedLambdaLattice_iff.mpr ⟨isAssignedJoinDirectoid_assignedJoinDirectoidOp,
      isAssignedMeetDirectoid_assignedMeetDirectoidOp⟩)

/-- In any Heyting algebra `P`, `(· ⊔ ·)`, `(· ⊓ ·)`, `(· ⇨ ·)`, and `⊤` satisfy
`IsAssignedStronglySectPseudocomplAlgebra`. -/
theorem isAssignedStronglySectPseudocomplAlgebra_himp {P : Type*} [HeytingAlgebra P] :
    IsAssignedStronglySectPseudocomplAlgebra (· ⊔ ·) (· ⊓ ·) (· ⇨ ·) (⊤ : P) :=
  (isStronglySectPseudocomplementedPoset_iff_assignedAlgebra (· ⇨ ·)
      isAssignedLambdaLattice_sup_inf).mp isStronglySectPseudocomplementedPoset_of_heytingAlgebra

/-- Bundled equational laws `sectImp x x = one`, `sectImp one x = x`, and
`x ⊓ sectImp (sectImp x y) y = x` for any $\lambda$-lattice satisfying
`IsAssignedStronglySectPseudocomplAlgebra`. -/
theorem IsAssignedStronglySectPseudocomplAlgebra.identities {P : Type*} [LambdaLattice P]
    {sectImp : P → P → P} {one : P}
    (hA : IsAssignedStronglySectPseudocomplAlgebra (· ⊔ ·) (· ⊓ ·) sectImp one) :
    (∀ x : P, sectImp x x = one) ∧ (∀ x : P, sectImp one x = x) ∧
      (∀ x y : P, x ⊓ sectImp (sectImp x y) y = x) := by
  obtain ⟨hTop, hStrong⟩ := isAssignedStronglySectPseudocomplAlgebra_iff.mp hA
  exact ⟨hTop.sectImp_self_eq_one, hTop.one_sectImp_eq, hStrong⟩

end Papers.arxiv_2103_12582
