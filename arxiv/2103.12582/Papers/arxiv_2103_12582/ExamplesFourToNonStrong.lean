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
public import Mathlib.Data.Fintype.Defs

/-!
# Finite Poset Examples 4–6 and Non-Strong Witness (`arXiv:2103.12582v1`, Sections 5–6)

Formalization of Figures 4–5 and the nine-element non-strong sectionally pseudocomplemented poset:

1. `Fig4Poset` (Figure 4, Section 5): four-element crown refuting sectional pseudocomplementation
   (`erratum1_not_isSectPseudocomplementedPoset_fig4_snd`,
   `erratum1_not_exists_isSectPseudocomplementedPoset_fig4`), alongside repaired non-unital
   sectionally pseudocomplemented posets `AntichainTwo` and `ParallelChainsFour`.
2. `Fig5Poset` (Figure 5, Section 5): seven-element bounded strongly sectionally pseudocomplemented
   poset (`isStronglySectPseudocomplementedPoset_fig5`) that is neither a lattice, nor relatively
   pseudocomplemented (`not_exists_relPseudocomplement_fig5_b_a`), nor distributive
   (`not_isDistribPoset_fig5`), with explicit assigned $\lambda$-lattice `(fig5Sup, fig5Inf)`.
3. `NonStrongSpcPoset` (Section 5 reference [CLP21] and Section 6 part (iv)): nine-element bounded
   sectionally pseudocomplemented poset failing strong sectional pseudocomplementation
   (`not_isStronglySectPseudocomplementedPoset_nonStrongSpcPoset`) and separating the unadjusted
   Csákány term `x ∘ y` from the join-adjusted term `(x ⊔ y) ∘ y`
   (`erratum3_nonStrong_paper_cs_term_ne`, `erratum3_nonStrong_repaired_cs_term_eq`).
-/

public section

namespace Papers.arxiv_2103_12582

open Order

private lemma not_exists_isLUB_pair {P : Type*} [Preorder P] {x₁ x₂ : P}
    (h : ∀ u : P, x₁ ≤ u → x₂ ≤ u → ∃ v : P, x₁ ≤ v ∧ x₂ ≤ v ∧ ¬ u ≤ v) :
    ¬ ∃ u : P, IsLUB {x₁, x₂} u := by
  rintro ⟨u, hub, hleast⟩
  obtain ⟨v, h1v, h2v, hnuv⟩ := h u (hub (Set.mem_insert x₁ {x₂}))
    (hub (Set.mem_insert_of_mem x₁ (Set.mem_singleton x₂)))
  refine hnuv (hleast fun x hx ↦ ?_)
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact h1v
  · exact (Set.mem_singleton_iff.mp hx) ▸ h2v

private lemma isAssignedMeetDirectoid_of_forall {P : Type*} [PartialOrder P] {inf : P → P → P}
    (hcomm : ∀ x y : P, inf x y = inf y x) (hle : ∀ x y : P, x ≤ y → inf x y = x)
    (hlb : ∀ x y : P, inf x y ≤ x ∧ inf x y ≤ y) : IsAssignedMeetDirectoid inf := by
  rw [isAssignedMeetDirectoid_iff_prescription]
  refine ⟨hcomm, hle, fun x y ↦ ?_⟩
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  exact hlb x y

private lemma isAssignedJoinDirectoid_of_forall {P : Type*} [PartialOrder P] {sup : P → P → P}
    (hcomm : ∀ x y : P, sup x y = sup y x) (hle : ∀ x y : P, x ≤ y → sup x y = y)
    (hub : ∀ x y : P, x ≤ sup x y ∧ y ≤ sup x y) : IsAssignedJoinDirectoid sup := by
  rw [isAssignedJoinDirectoid_iff_prescription]
  refine ⟨hcomm, hle, fun x y ↦ ?_⟩
  simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  exact hub x y

private lemma isAssignedLambdaLattice_of_forall {P : Type*} [PartialOrder P] {sup inf : P → P → P}
    (hsup_comm : ∀ x y : P, sup x y = sup y x) (hsup_le : ∀ x y : P, x ≤ y → sup x y = y)
    (hub : ∀ x y : P, x ≤ sup x y ∧ y ≤ sup x y) (hinf_comm : ∀ x y : P, inf x y = inf y x)
    (hinf_le : ∀ x y : P, x ≤ y → inf x y = x) (hlb : ∀ x y : P, inf x y ≤ x ∧ inf x y ≤ y) :
    IsAssignedLambdaLattice sup inf := by
  rw [isAssignedLambdaLattice_iff]
  exact ⟨isAssignedJoinDirectoid_of_forall hsup_comm hsup_le hub,
    isAssignedMeetDirectoid_of_forall hinf_comm hinf_le hlb⟩

private lemma mem_lowerBounds_insert_upperBounds_iff {P : Type*} [PartialOrder P] {x y z w : P} :
    w ∈ lowerBounds (insert z (upperBounds ({x, y} : Set P))) ↔
      w ≤ z ∧ ∀ u : P, x ≤ u → y ≤ u → w ≤ u := by
  simp only [mem_lowerBounds, mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, and_imp]

private lemma isSectPseudocomplementedPoset_of_forall {P : Type*} [PartialOrder P]
    {sectImp : P → P → P} (hle : ∀ x y : P, y ≤ sectImp x y)
    (hlb : ∀ x y w : P, (w ≤ sectImp x y ∧ ∀ u : P, x ≤ u → y ≤ u → w ≤ u) → w ≤ y)
    (hmax : ∀ x y z : P,
      (∀ w : P, (w ≤ z ∧ ∀ u : P, x ≤ u → y ≤ u → w ≤ u) ↔ w ≤ y) → z ≤ sectImp x y) :
    IsSectPseudocomplementedPoset P sectImp := by
  rw [isSectPseudocomplementedPoset_iff_three]
  refine ⟨hle, fun x y w hw ↦ ?_, fun x y z hz ↦ hmax x y z fun w ↦ ?_⟩
  · simp only [mem_lowerBounds, Set.mem_singleton_iff, forall_eq]
    exact hlb x y w (mem_lowerBounds_insert_upperBounds_iff.mp hw)
  · rw [← mem_lowerBounds_insert_upperBounds_iff, hz]
    simp only [mem_lowerBounds, Set.mem_singleton_iff, forall_eq]

private lemma isSectPseudocomplementedPoset_of_two_upper {P : Type*} [PartialOrder P]
    {sectImp u₁ u₂ : P → P → P} (hu₁ : ∀ x y : P, x ≤ u₁ x y ∧ y ≤ u₁ x y)
    (hu₂ : ∀ x y : P, x ≤ u₂ x y ∧ y ≤ u₂ x y)
    (hcov : ∀ x y u : P, x ≤ u → y ≤ u → u₁ x y ≤ u ∨ u₂ x y ≤ u)
    (hle : ∀ x y : P, y ≤ sectImp x y)
    (hlb : ∀ x y w : P, w ≤ sectImp x y → w ≤ u₁ x y → w ≤ u₂ x y → w ≤ y)
    (hmax : ∀ x y z : P,
      (∀ w : P, (w ≤ z ∧ w ≤ u₁ x y ∧ w ≤ u₂ x y) ↔ w ≤ y) → z ≤ sectImp x y) :
    IsSectPseudocomplementedPoset P sectImp := by
  have hcone : ∀ x y z w : P,
      (w ≤ z ∧ ∀ u : P, x ≤ u → y ≤ u → w ≤ u) ↔ (w ≤ z ∧ w ≤ u₁ x y ∧ w ≤ u₂ x y) := by
    intro x y z w
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨h _ (hu₁ x y).1 (hu₁ x y).2,
      h _ (hu₂ x y).1 (hu₂ x y).2⟩, fun ⟨h1, h2⟩ u hxu hyu ↦ ?_⟩
    rcases hcov x y u hxu hyu with h1u | h2u
    · exact h1.trans h1u
    · exact h2.trans h2u
  refine isSectPseudocomplementedPoset_of_forall hle
    (fun x y w hw ↦ ?_) (fun x y z hz ↦ hmax x y z fun w ↦ ?_)
  · obtain ⟨hwz, hw1, hw2⟩ := (hcone x y (sectImp x y) w).mp hw
    exact hlb x y w hwz hw1 hw2
  · rw [← hcone x y z w]
    exact hz w

private lemma not_exists_relPseudocomplemented_of_no_top {P : Type*} [PartialOrder P]
    (hno : ¬ ∃ t : P, IsTop t) :
    ¬ ∃ (imp : P → P → P) (one : P), IsRelPseudocomplementedQuadruple imp one :=
  fun ⟨_, one, h⟩ ↦ hno ⟨one, (isRelPseudocomplementedQuadruple_iff.mp h).1⟩

private lemma not_exists_stronglySectPseudocomplemented_of_no_top {P : Type*} [PartialOrder P]
    (hno : ¬ ∃ t : P, IsTop t) :
    ¬ ∃ (sectImp : P → P → P) (one : P),
      IsStronglySectPseudocomplementedQuadruple sectImp one :=
  fun ⟨_, one, h⟩ ↦ hno ⟨one,
    (isSectPseudocomplementedWithTop_iff.mp
      (isStronglySectPseudocomplementedQuadruple_iff.mp h).1).2⟩

/-! ### 1. Four-Element Crown (`Fig4Poset`) and Non-Unital Repaired Posets -/

/-- Four-element crown poset $\{a, b, c, d\}$ with $a, b < c, d$ (Figure 4). -/
inductive Fig4Poset : Type
  /-- Minimal element $a$. -/ | a
  /-- Minimal element $b$. -/ | b
  /-- Maximal element $c$. -/ | c
  /-- Maximal element $d$. -/ | d
  deriving DecidableEq

namespace Fig4Poset

/-- Finite enumeration of `Fig4Poset`. -/
instance instFintype : Fintype Fig4Poset where
  elems := ⟨↑([.a, .b, .c, .d] : List Fig4Poset), by decide⟩
  complete x := by cases x <;> decide

/-- Boolean order relation on `Fig4Poset` with $a, b < c, d$. -/
@[expose] def leBool : Fig4Poset → Fig4Poset → Bool
  | .a, .a | .a, .c | .a, .d => true
  | .b, .b | .b, .c | .b, .d => true
  | .c, .c | .d, .d => true
  | _, _ => false

/-- Partial order on `Fig4Poset`. -/
instance instPartialOrder : PartialOrder Fig4Poset where
  le x y := leBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by revert y z; cases x <;> decide
  le_antisymm x y := by revert y; cases x <;> decide

/-- Decidable `≤` relation on `Fig4Poset`. -/
instance instDecidableLE : DecidableLE Fig4Poset :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- `Fig4Poset` is nontrivial. -/
instance instNontrivial : Nontrivial Fig4Poset := ⟨⟨.a, .c, by decide⟩⟩

end Fig4Poset

/-- In `Fig4Poset`, inserting `c` into `upperBounds {a, a}` leaves `lowerBounds {a}` unchanged
even though `¬ (c ≤ a)`. -/
theorem lowerBounds_insert_fig4_c_upperBounds_a :
    lowerBounds (insert Fig4Poset.c (upperBounds {.a, .a})) = lowerBounds {.a} := by
  ext w
  rw [mem_lowerBounds_insert_upperBounds_iff]
  simp only [mem_lowerBounds, Set.mem_singleton_iff, forall_eq]
  cases w <;> decide

/-- Right-projection `fun _ y ↦ y` does not make `Fig4Poset` sectionally pseudocomplemented. -/
theorem erratum1_not_isSectPseudocomplementedPoset_fig4_snd :
    ¬ IsSectPseudocomplementedPoset Fig4Poset (fun _ y ↦ y) := by
  intro h
  have hc : Fig4Poset.c ≤ .a :=
    ((isSectPseudocomplementedPoset_iff.mp h) .a .a).2 lowerBounds_insert_fig4_c_upperBounds_a
  exact absurd hc (by decide)

/-- `Fig4Poset` admits no sectional pseudocomplementation operation at all. -/
theorem erratum1_not_exists_isSectPseudocomplementedPoset_fig4 :
    ¬ ∃ sectImp : Fig4Poset → Fig4Poset → Fig4Poset,
      IsSectPseudocomplementedPoset Fig4Poset sectImp := by
  rintro ⟨sectImp, h⟩
  have hmax := h.isGreatest_upperBounds_self Fig4Poset.a
  have hc : Fig4Poset.c ≤ sectImp .a .a :=
    hmax.2 (by simp only [mem_upperBounds, Set.mem_singleton_iff, forall_eq]; decide)
  have hd : Fig4Poset.d ≤ sectImp .a .a :=
    hmax.2 (by simp only [mem_upperBounds, Set.mem_singleton_iff, forall_eq]; decide)
  revert hc hd
  cases sectImp .a .a <;> decide

/-- Two-element antichain $\{a, b\}$ with the discrete partial order $x \le y \iff x = y$. -/
inductive AntichainTwo : Type
  /-- Element $a$. -/ | a
  /-- Element $b$. -/ | b
  deriving DecidableEq

namespace AntichainTwo

/-- Finite enumeration of `AntichainTwo`. -/
instance instFintype : Fintype AntichainTwo where
  elems := ⟨↑([.a, .b] : List AntichainTwo), by decide⟩
  complete x := by cases x <;> decide

/-- Discrete partial order $x \le y \iff x = y$ on `AntichainTwo`. -/
instance instPartialOrder : PartialOrder AntichainTwo where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

/-- Decidable `≤` relation on `AntichainTwo`. -/
instance instDecidableLE : DecidableLE AntichainTwo :=
  fun x y ↦ inferInstanceAs (Decidable (x = y))

/-- `AntichainTwo` is nontrivial. -/
instance instNontrivial : Nontrivial AntichainTwo := ⟨⟨.a, .b, by decide⟩⟩

end AntichainTwo

/-- Right-projection `fun _ y ↦ y` equips `AntichainTwo` with a sectionally pseudocomplemented
poset structure having no top element, no joins, no relative PC, and no strong SPC. -/
theorem isSectPseudocomplementedPoset_antichainTwo :
    IsSectPseudocomplementedPoset AntichainTwo (fun _ y ↦ y) :=
  isSectPseudocomplementedPoset_of_forall (by decide) (by decide) (by decide)

/-- `AntichainTwo` has no top element. -/
theorem not_exists_isTop_antichainTwo : ¬ ∃ t : AntichainTwo, IsTop t := by
  rintro ⟨t, ht⟩
  have ha : AntichainTwo.a ≤ t := ht .a
  have hb : AntichainTwo.b ≤ t := ht .b
  revert ha hb; cases t <;> decide

/-- `AntichainTwo` has no least upper bound for `{a, b}` and is not a lattice. -/
theorem not_exists_isLUB_antichainTwo : ¬ ∃ u : AntichainTwo, IsLUB {.a, .b} u :=
  not_exists_isLUB_pair (by decide)

/-- `AntichainTwo` admits no relatively pseudocomplemented quadruple. -/
theorem not_exists_relPseudocomplemented_antichainTwo :
    ¬ ∃ (imp : AntichainTwo → AntichainTwo → AntichainTwo) (one : AntichainTwo),
      IsRelPseudocomplementedQuadruple imp one :=
  not_exists_relPseudocomplemented_of_no_top not_exists_isTop_antichainTwo

/-- `AntichainTwo` admits no strongly sectionally pseudocomplemented quadruple. -/
theorem not_exists_stronglySectPseudocomplemented_antichainTwo :
    ¬ ∃ (sectImp : AntichainTwo → AntichainTwo → AntichainTwo) (one : AntichainTwo),
      IsStronglySectPseudocomplementedQuadruple sectImp one :=
  not_exists_stronglySectPseudocomplemented_of_no_top not_exists_isTop_antichainTwo

/-- Four-element poset $\{a, b, c, d\}$ consisting of two parallel chains $a < c$ and $b < d$. -/
inductive ParallelChainsFour : Type
  /-- Minimal element $a$ of chain 1. -/ | a
  /-- Minimal element $b$ of chain 2. -/ | b
  /-- Maximal element $c$ of chain 1. -/ | c
  /-- Maximal element $d$ of chain 2. -/ | d
  deriving DecidableEq

namespace ParallelChainsFour

/-- Finite enumeration of `ParallelChainsFour`. -/
instance instFintype : Fintype ParallelChainsFour where
  elems := ⟨↑([.a, .b, .c, .d] : List ParallelChainsFour), by decide⟩
  complete x := by cases x <;> decide

/-- Boolean order relation on `ParallelChainsFour` with $a < c$ and $b < d$. -/
@[expose] def leBool : ParallelChainsFour → ParallelChainsFour → Bool
  | .a, .a | .a, .c => true
  | .b, .b | .b, .d => true
  | .c, .c | .d, .d => true
  | _, _ => false

/-- Partial order on `ParallelChainsFour`. -/
instance instPartialOrder : PartialOrder ParallelChainsFour where
  le x y := leBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by revert y z; cases x <;> decide
  le_antisymm x y := by revert y; cases x <;> decide

/-- Decidable `≤` relation on `ParallelChainsFour`. -/
instance instDecidableLE : DecidableLE ParallelChainsFour :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- `ParallelChainsFour` is nontrivial. -/
instance instNontrivial : Nontrivial ParallelChainsFour := ⟨⟨.a, .c, by decide⟩⟩

end ParallelChainsFour

/-- Sectional pseudocomplementation on `ParallelChainsFour`. -/
@[expose] def parallelChainsSectImp :
    ParallelChainsFour → ParallelChainsFour → ParallelChainsFour
  | .a, .a => .c | .b, .b => .d | _, y => y

/-- `parallelChainsSectImp` equips `ParallelChainsFour` with a non-discrete, non-unital
sectionally pseudocomplemented poset structure. -/
theorem isSectPseudocomplementedPoset_parallelChainsFour :
    IsSectPseudocomplementedPoset ParallelChainsFour parallelChainsSectImp :=
  isSectPseudocomplementedPoset_of_forall (by decide)
    (by intro x y; cases x <;> cases y <;> decide)
    (by intro x y; cases x <;> cases y <;> decide)

/-- `ParallelChainsFour` has no top element. -/
theorem not_exists_isTop_parallelChainsFour : ¬ ∃ t : ParallelChainsFour, IsTop t := by
  rintro ⟨t, ht⟩
  have hc : ParallelChainsFour.c ≤ t := ht .c
  have hd : ParallelChainsFour.d ≤ t := ht .d
  revert hc hd; cases t <;> decide

/-- In `ParallelChainsFour`, `{a, b}` has no least upper bound. -/
theorem not_exists_isLUB_parallelChainsFour_a_b :
    ¬ ∃ u : ParallelChainsFour, IsLUB {.a, .b} u :=
  not_exists_isLUB_pair (by decide)

/-- `ParallelChainsFour` admits no relatively pseudocomplemented quadruple. -/
theorem not_exists_relPseudocomplemented_parallelChainsFour :
    ¬ ∃ (imp : ParallelChainsFour → ParallelChainsFour → ParallelChainsFour)
        (one : ParallelChainsFour),
      IsRelPseudocomplementedQuadruple imp one :=
  not_exists_relPseudocomplemented_of_no_top not_exists_isTop_parallelChainsFour

/-- `ParallelChainsFour` admits no strongly sectionally pseudocomplemented quadruple. -/
theorem not_exists_stronglySectPseudocomplemented_parallelChainsFour :
    ¬ ∃ (sectImp : ParallelChainsFour → ParallelChainsFour → ParallelChainsFour)
        (one : ParallelChainsFour),
      IsStronglySectPseudocomplementedQuadruple sectImp one :=
  not_exists_stronglySectPseudocomplemented_of_no_top not_exists_isTop_parallelChainsFour

/-! ### 2. Seven-Element Non-Distributive Strongly SPC Poset (`Fig5Poset`, Figure 5) -/

/-- Seven-element bounded poset $\{0, a, b, c, d, e, 1\}$ with $0 < a < b < \{d, e\} < 1$ and
$0 < c < \{d, e\} < 1$ (Figure 5). -/
inductive Fig5Poset : Type
  /-- Bottom element $0$. -/ | zero
  /-- Lower chain element $a$. -/ | a
  /-- Upper chain element $b$. -/ | b
  /-- Independent atom $c$. -/ | c
  /-- Lower coatom $d$. -/ | d
  /-- Lower coatom $e$. -/ | e
  /-- Top element $1$. -/ | one
  deriving DecidableEq

namespace Fig5Poset

/-- Finite enumeration of `Fig5Poset`. -/
instance instFintype : Fintype Fig5Poset where
  elems := ⟨↑([.zero, .a, .b, .c, .d, .e, .one] : List Fig5Poset), by decide⟩
  complete x := by cases x <;> decide

/-- Boolean order relation on `Fig5Poset`. -/
@[expose] def leBool : Fig5Poset → Fig5Poset → Bool
  | .zero, _ | _, .one => true
  | .a, .a | .a, .b | .a, .d | .a, .e => true
  | .b, .b | .b, .d | .b, .e => true
  | .c, .c | .c, .d | .c, .e => true
  | .d, .d | .e, .e => true
  | _, _ => false

/-- Partial order on `Fig5Poset`. -/
instance instPartialOrder : PartialOrder Fig5Poset where
  le x y := leBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by revert y z; cases x <;> decide
  le_antisymm x y := by revert y; cases x <;> decide

/-- Decidable `≤` relation on `Fig5Poset`. -/
instance instDecidableLE : DecidableLE Fig5Poset :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Bounded order structure on `Fig5Poset` with bottom `zero` and top `one`. -/
instance instBoundedOrder : BoundedOrder Fig5Poset where
  bot := .zero
  bot_le x := by cases x <;> rfl
  top := .one
  le_top x := by cases x <;> rfl

/-- `Fig5Poset` is nontrivial. -/
instance instNontrivial : Nontrivial Fig5Poset := ⟨⟨.zero, .one, by decide⟩⟩

end Fig5Poset

/-- Sectional pseudocomplementation operation on `Fig5Poset` (Section 5, Example 2). -/
@[expose] def fig5SectImp : Fig5Poset → Fig5Poset → Fig5Poset
  | .zero, _ => .one
  | .a, .zero | .a, .c => .c | .a, _ => .one
  | .b, .zero | .b, .c => .c | .b, .a => .a | .b, _ => .one
  | .c, .zero | .c, .b => .b | .c, .a => .a | .c, _ => .one
  | .d, .zero => .zero | .d, .a => .a | .d, .b => .b | .d, .c => .c
  | .d, .e => .e | .d, _ => .one
  | .e, .zero => .zero | .e, .a => .a | .e, .b => .b | .e, .c => .c
  | .e, .d => .d | .e, _ => .one
  | .one, y => y

/-- Assigned join-directoid operation on `Fig5Poset`. -/
def fig5Sup (x y : Fig5Poset) : Fig5Poset :=
  if Fig5Poset.leBool x y then y else if Fig5Poset.leBool y x then x else match x, y with
    | .d, .e | .e, .d => .one | _, _ => .d

/-- Assigned meet-directoid operation on `Fig5Poset`. -/
def fig5Inf (x y : Fig5Poset) : Fig5Poset :=
  if Fig5Poset.leBool x y then x else if Fig5Poset.leBool y x then y else match x, y with
    | .d, .e | .e, .d => .b | _, _ => .zero

private def fig5SupAlt (x y : Fig5Poset) : Fig5Poset :=
  if Fig5Poset.leBool x y then y else if Fig5Poset.leBool y x then x else match x, y with
    | .d, .e | .e, .d => .one | _, _ => .e

/-- `fig5SectImp` equips `Fig5Poset` with a sectionally pseudocomplemented poset structure. -/
theorem isSectPseudocomplementedPoset_fig5 :
    IsSectPseudocomplementedPoset Fig5Poset fig5SectImp :=
  isSectPseudocomplementedPoset_of_two_upper (u₁ := fig5Sup) (u₂ := fig5SupAlt)
    (by intro x; cases x <;> decide) (by intro x; cases x <;> decide)
    (by intro x; cases x <;> decide) (by intro x; cases x <;> decide)
    (by intro x; cases x <;> decide) (by intro x y; cases x <;> cases y <;> decide)

/-- `(Fig5Poset, fig5SectImp)` is a strongly sectionally pseudocomplemented poset. -/
theorem isStronglySectPseudocomplementedPoset_fig5 :
    IsStronglySectPseudocomplementedPoset Fig5Poset fig5SectImp := by
  rw [isStronglySectPseudocomplementedPoset_iff]
  exact ⟨isSectPseudocomplementedPoset_fig5, by intro x; cases x <;> decide⟩

/-- In `Fig5Poset`, `{b, c}` has no least upper bound, so `Fig5Poset` is not a lattice. -/
theorem not_exists_isLUB_fig5_b_c : ¬ ∃ u : Fig5Poset, IsLUB {.b, .c} u :=
  not_exists_isLUB_pair (by decide)

/-- In `Fig5Poset`, the relative pseudocomplement of `b` with respect to `a` does not exist. -/
theorem not_exists_relPseudocomplement_fig5_b_a :
    ¬ ∃ z : Fig5Poset, IsGreatest {w : Fig5Poset | lowerBounds {.b, w} ⊆ lowerBounds {.a}} z := by
  rintro ⟨z, hz_mem, hz_max⟩
  have ha : Fig5Poset.a ≤ z := hz_max fun w hw ↦ by
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq] at hw ⊢
    exact hw.2
  have hc : Fig5Poset.c ≤ z := hz_max fun w hw ↦ by
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq] at hw ⊢
    revert hw; cases w <;> decide
  have hb_in : Fig5Poset.b ∈ lowerBounds ({.b, z} : Set Fig5Poset) := by
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    refine ⟨le_rfl, ?_⟩
    revert ha hc; cases z <;> decide
  have hba : Fig5Poset.b ≤ .a := by
    simpa only [mem_lowerBounds, Set.mem_singleton_iff, forall_eq] using hz_mem hb_in
  exact absurd hba (by decide)

/-- `Fig5Poset` admits no relative pseudocomplementation operation. -/
theorem not_exists_isRelPseudocomplementedPoset_fig5 :
    ¬ ∃ imp : Fig5Poset → Fig5Poset → Fig5Poset, IsRelPseudocomplementedPoset Fig5Poset imp :=
  fun ⟨imp, h⟩ ↦ not_exists_relPseudocomplement_fig5_b_a
    ⟨imp .b .a, (isRelPseudocomplementedPoset_iff.mp h) .b .a⟩

/-- `Fig5Poset` is not Larmerová–Rachůnek distributive, witnessed at `(a, c, b)`. -/
theorem not_isDistribPoset_fig5 : ¬ IsDistribPoset Fig5Poset := by
  intro h
  have h1 : lowerBounds (insert Fig5Poset.b (upperBounds {.a, .c})) = lowerBounds {.b} := by
    ext w
    rw [mem_lowerBounds_insert_upperBounds_iff]
    simp only [mem_lowerBounds, Set.mem_singleton_iff, forall_eq]
    cases w <;> decide
  have hunion : lowerBounds ({Fig5Poset.a, .b} : Set Fig5Poset) ∪ lowerBounds {.c, .b} =
      lowerBounds {.a} := by
    ext t
    simp only [Set.mem_union, mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq]
    cases t <;> decide
  have h2 : lowerBounds (upperBounds (lowerBounds {Fig5Poset.a, .b} ∪ lowerBounds {.c, .b})) =
      lowerBounds {.a} := by
    rw [hunion]
    refine Set.Subset.antisymm (fun w hw ↦ ?_) (subset_lowerBounds_upperBounds _)
    have ha_ub : Fig5Poset.a ∈ upperBounds (lowerBounds ({Fig5Poset.a} : Set Fig5Poset)) :=
      fun t ht ↦ ht (Set.mem_singleton _)
    rw [lowerBounds_singleton]
    exact hw ha_ub
  have heq := (isDistribPoset_iff_lowerBounds.mp h) .a .c .b
  rw [h1, h2] at heq
  have hb : Fig5Poset.b ∈ lowerBounds ({Fig5Poset.b} : Set Fig5Poset) := by
    simp only [mem_lowerBounds, Set.mem_singleton_iff, forall_eq, le_rfl]
  rw [heq] at hb
  have hba : Fig5Poset.b ≤ .a := by
    simpa only [mem_lowerBounds, Set.mem_singleton_iff, forall_eq] using hb
  exact absurd hba (by decide)

/-- `(fig5Sup, fig5Inf)` is an assigned $\lambda$-lattice on `Fig5Poset`. -/
theorem isAssignedLambdaLattice_fig5 : IsAssignedLambdaLattice fig5Sup fig5Inf :=
  isAssignedLambdaLattice_of_forall (by intro x; cases x <;> decide)
    (by intro x; cases x <;> decide) (by intro x; cases x <;> decide)
    (by intro x; cases x <;> decide) (by intro x; cases x <;> decide)
    (by intro x; cases x <;> decide)

/-! ### 3. Nine-Element Bounded Non-Strong Sectionally Pseudocomplemented Poset -/

/-- Nine-element bounded poset $\{p_0, \ldots, p_8\}$ (Section 5 reference `[CLP21]`). -/
inductive NonStrongSpcPoset : Type
  /-- Bottom $p_0$. -/ | p0
  /-- $p_1$. -/ | p1
  /-- $p_2$. -/ | p2
  /-- $p_3$. -/ | p3
  /-- $p_4$. -/ | p4
  /-- $p_5$. -/ | p5
  /-- $p_6$. -/ | p6
  /-- $p_7$. -/ | p7
  /-- Top $p_8$. -/ | p8
  deriving DecidableEq

namespace NonStrongSpcPoset

/-- Finite enumeration of `NonStrongSpcPoset`. -/
instance instFintype : Fintype NonStrongSpcPoset where
  elems := ⟨↑([.p0, .p1, .p2, .p3, .p4, .p5, .p6, .p7, .p8] : List NonStrongSpcPoset), by decide⟩
  complete x := by cases x <;> decide

/-- Boolean order relation on `NonStrongSpcPoset`. -/
@[expose] def leBool : NonStrongSpcPoset → NonStrongSpcPoset → Bool
  | .p0, _ | _, .p8 => true
  | .p1, .p1 | .p1, .p2 | .p1, .p3 | .p1, .p5 | .p1, .p6 | .p1, .p7 => true
  | .p2, .p2 | .p2, .p6 | .p2, .p7 => true
  | .p3, .p3 | .p3, .p5 | .p3, .p7 => true
  | .p4, .p4 | .p4, .p5 | .p4, .p6 => true
  | .p5, .p5 | .p6, .p6 | .p7, .p7 => true
  | _, _ => false

/-- Partial order on `NonStrongSpcPoset`. -/
instance instPartialOrder : PartialOrder NonStrongSpcPoset where
  le x y := leBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by revert y z; cases x <;> decide
  le_antisymm x y := by revert y; cases x <;> decide

/-- Decidable `≤` relation on `NonStrongSpcPoset`. -/
instance instDecidableLE : DecidableLE NonStrongSpcPoset :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Bounded order structure on `NonStrongSpcPoset` with bottom `p0` and top `p8`. -/
instance instBoundedOrder : BoundedOrder NonStrongSpcPoset where
  bot := .p0
  bot_le x := by cases x <;> rfl
  top := .p8
  le_top x := by cases x <;> rfl

/-- `NonStrongSpcPoset` is nontrivial. -/
instance instNontrivial : Nontrivial NonStrongSpcPoset := ⟨⟨.p0, .p8, by decide⟩⟩

end NonStrongSpcPoset

/-- Sectional pseudocomplementation operation on `NonStrongSpcPoset`. -/
@[expose] def nonStrongSectImp : NonStrongSpcPoset → NonStrongSpcPoset → NonStrongSpcPoset
  | .p0, _ => .p8
  | .p1, .p0 | .p1, .p4 => .p4 | .p1, _ => .p8
  | .p2, .p0 | .p2, .p4 => .p4 | .p2, .p1 | .p2, .p3 | .p2, .p5 => .p5 | .p2, _ => .p8
  | .p3, .p0 | .p3, .p4 => .p4 | .p3, .p1 | .p3, .p2 | .p3, .p6 => .p6 | .p3, _ => .p8
  | .p4, .p4 | .p4, .p5 | .p4, .p6 | .p4, .p8 => .p8 | .p4, _ => .p7
  | .p5, .p0 => .p0 | .p5, .p1 | .p5, .p2 => .p2 | .p5, .p3 | .p5, .p7 => .p7
  | .p5, .p4 => .p4 | .p5, .p6 => .p6 | .p5, _ => .p8
  | .p6, .p0 => .p0 | .p6, .p1 | .p6, .p3 => .p3 | .p6, .p2 | .p6, .p7 => .p7
  | .p6, .p4 => .p4 | .p6, .p5 => .p5 | .p6, _ => .p8
  | .p7, .p0 | .p7, .p4 => .p4 | .p7, .p1 => .p1 | .p7, .p2 | .p7, .p6 => .p6
  | .p7, .p3 | .p7, .p5 => .p5 | .p7, _ => .p8
  | .p8, y => y

/-- Assigned join-directoid operation on `NonStrongSpcPoset`. -/
@[expose] def nonStrongSup (x y : NonStrongSpcPoset) : NonStrongSpcPoset :=
  if NonStrongSpcPoset.leBool x y then y else if NonStrongSpcPoset.leBool y x then x else
    match x, y with
    | .p1, .p4 | .p4, .p1 | .p3, .p4 | .p4, .p3 => .p5
    | .p2, .p4 | .p4, .p2 => .p6 | .p2, .p3 | .p3, .p2 => .p7 | _, _ => .p8

/-- Assigned meet-directoid operation on `NonStrongSpcPoset`. -/
@[expose] def nonStrongInf (x y : NonStrongSpcPoset) : NonStrongSpcPoset :=
  if NonStrongSpcPoset.leBool x y then x else if NonStrongSpcPoset.leBool y x then y else
    match x, y with
    | .p2, .p3 | .p3, .p2 | .p2, .p5 | .p5, .p2 | .p3, .p6 | .p6, .p3 => .p1
    | .p5, .p6 | .p6, .p5 => .p4 | .p5, .p7 | .p7, .p5 => .p3 | .p6, .p7 | .p7, .p6 => .p2
    | _, _ => .p0

private def nonStrongSupAlt (x y : NonStrongSpcPoset) : NonStrongSpcPoset :=
  match x, y with
  | .p1, .p4 | .p4, .p1 => .p6
  | _, _ => nonStrongSup x y

/-- In `NonStrongSpcPoset`, `{p1, p4}` has no least upper bound. -/
theorem not_exists_isLUB_nonStrong_p1_p4 : ¬ ∃ u : NonStrongSpcPoset, IsLUB {.p1, .p4} u :=
  not_exists_isLUB_pair (by decide)

/-- `(NonStrongSpcPoset, nonStrongSectImp)` is a bounded sectionally pseudocomplemented poset. -/
theorem isSectPseudocomplementedPoset_nonStrongSpcPoset :
    IsSectPseudocomplementedPoset NonStrongSpcPoset nonStrongSectImp :=
  isSectPseudocomplementedPoset_of_two_upper (u₁ := nonStrongSup) (u₂ := nonStrongSupAlt)
    (by intro x; cases x <;> decide) (by intro x; cases x <;> decide)
    (by intro x; cases x <;> decide) (by intro x; cases x <;> decide)
    (by intro x; cases x <;> decide) (by intro x y; cases x <;> cases y <;> decide)

/-- `(NonStrongSpcPoset, nonStrongSectImp)` is not strongly sectionally pseudocomplemented. -/
theorem not_isStronglySectPseudocomplementedPoset_nonStrongSpcPoset :
    ¬ IsStronglySectPseudocomplementedPoset NonStrongSpcPoset nonStrongSectImp := by
  intro h
  have hp := (isStronglySectPseudocomplementedPoset_iff.mp h).2 .p4 .p1
  exact absurd hp (by decide)

/-- `(nonStrongSup, nonStrongInf)` is an assigned $\lambda$-lattice on `NonStrongSpcPoset`. -/
theorem isAssignedLambdaLattice_nonStrongSpcPoset :
    IsAssignedLambdaLattice nonStrongSup nonStrongInf :=
  isAssignedLambdaLattice_of_forall (by intro x; cases x <;> decide)
    (by intro x; cases x <;> decide) (by intro x; cases x <;> decide)
    (by intro x; cases x <;> decide) (by intro x; cases x <;> decide)
    (by intro x; cases x <;> decide)

/-- On `NonStrongSpcPoset`, the unadjusted Csákány substitution `t₁(x, y) := x ∘ y` fails
`((x ∘ y) ∘ y) ⊓ x = x` at `(p4, p1)`. -/
theorem erratum3_nonStrong_paper_cs_term_ne :
    nonStrongInf (nonStrongSectImp (nonStrongSectImp .p4 .p1) .p1) .p4 ≠ .p4 := by
  decide

/-- On `NonStrongSpcPoset`, the join-adjusted substitution `t₁(x, y) := (x ⊔ y) ∘ y` satisfies
`(((x ⊔ y) ∘ y) ∘ y) ⊓ x = x` at `(p4, p1)`. -/
theorem erratum3_nonStrong_repaired_cs_term_eq :
    nonStrongInf (nonStrongSectImp (nonStrongSectImp (nonStrongSup .p4 .p1) .p1) .p1) .p4 = .p4 :=
  rfl

end Papers.arxiv_2103_12582
