module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Sarode, Vinayak Joshi,
   "$\mathfrak{X}$-elements in multiplicative lattices -- A generalization of $J$-ideals,
   $n$-ideals and $r$-ideals in rings", arXiv:2101.06667, https://arxiv.org/abs/2101.06667.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.Ring
public import Papers.arxiv_2101_06667.XElements

/-!
# Applications of $\mathfrak{X}$-Elements: $r$-, $n$-, and $J$-Elements and Ring Ideals

This module formalizes Section 3 of Sachin Sarode and Vinayak Joshi,
*$\mathfrak{X}$-elements in multiplicative lattices — A generalization of $J$-ideals, $n$-ideals
and $r$-ideals in rings* (`arXiv:2101.06667`):

* `Definition 3.1` (``, `main.tex:L533-541`): `IsRIdeal`, `IsNIdeal`, `IsJIdeal`.
* `Definition 3.2` (``, `main.tex:L545-553`): `IsRElement`, `IsNElement`, `IsJElement`.
* `Theorem 3.3` (``, Mohamadian Lemma 2.5): `isRIdeal_iff_forall_ideal_mul_le`.
* `Theorem 3.4` (``, Tekir et al. Theorem 2.7): `isNIdeal_tfae`.
* `Theorem 3.5` (``, Khashan–Bani-Ata Proposition 2.10): `isJIdeal_tfae`.
* `Theorem 3.6` (``): `isRIdeal_iff_isRElement` (over any Noetherian commutative ring),
  together with unconditional `IsRElement.isRIdeal`.
* `Remark 3.7` & `Question 3.8` (``): `IsStrongAnnihilatorRing`, `IsPropertyARing`,
  `isRIdeal_iff_isRElement_of_isStrongAnnihilatorRing`, and the exact characterization
  `forall_isRIdeal_imp_isRElement_iff_isPropertyARing`.
* `Theorem 3.9` (``): `isNIdeal_iff_isNElement`.
* `Theorem 3.10` (``): `isJIdeal_iff_isJElement`.
* `Proposition 3.11` (``): `IsNElement.isRElement_and_isJElement`.
* `Proposition 3.12` (`main.tex:L648-650`): `IsNIdeal.isRIdeal_and_isJIdeal`.
* `Proposition 3.13` (`main.tex:L657-666`, repaired with `[Nontrivial R]`):
  `isLocalRing_iff_forall_proper_isJIdeal` and
  `isLocalRing_iff_nontrivial_and_forall_proper_isJIdeal`.
-/

@[expose] public section

namespace Papers.arxiv_2101_06667

/-!
## Definition 3.1 (``, `main.tex:L533-541`): $r$-Ideals, $n$-Ideals, and $J$-Ideals
-/

section RingIdeals

variable {R : Type*} [CommRing R]

/-- Principal element annihilator `ann_R(a) = (0 : a)` in a commutative ring `R`. -/
def ringElemAnnihilator (a : R) : Ideal R :=
  (⊥ : Ideal R).colon {a}

@[simp]
theorem mem_ringElemAnnihilator_iff {a x : R} :
    x ∈ ringElemAnnihilator a ↔ a * x = 0 := by
  rw [ringElemAnnihilator, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm, Ideal.mem_bot]

theorem ringElemAnnihilator_eq_bot_iff {a : R} :
    ringElemAnnihilator a = ⊥ ↔ a ∈ nonZeroDivisors R := by
  rw [eq_bot_iff, mem_nonZeroDivisors_iff_right]
  refine ⟨fun h x hxa => ?_, ?_⟩
  · exact Ideal.mem_bot.mp (h (mem_ringElemAnnihilator_iff.mpr (mul_comm x a ▸ hxa)))
  · intro h x hx
    rw [Ideal.mem_bot]
    exact h x (mul_comm a x ▸ mem_ringElemAnnihilator_iff.mp hx)

/-- Set `Z(R) = {x ∈ R | ∃ y ≠ 0, x * y = 0}` of zero-divisors of a commutative ring `R`. -/
def zeroDivisorsSet (S : Type*) [CommSemiring S] : Set S :=
  { x : S | ∃ y : S, y ≠ 0 ∧ x * y = 0 }

@[simp]
theorem mem_zeroDivisorsSet_iff {a : R} :
    a ∈ zeroDivisorsSet R ↔ ∃ y : R, y ≠ 0 ∧ a * y = 0 :=
  Iff.rfl

theorem notMem_zeroDivisorsSet_iff_ringElemAnnihilator_eq_bot {a : R} :
    a ∉ zeroDivisorsSet R ↔ ringElemAnnihilator a = ⊥ := by
  rw [mem_zeroDivisorsSet_iff, not_exists, eq_bot_iff]
  constructor
  · intro h x hx
    rw [Ideal.mem_bot]
    by_contra hx0
    exact h x ⟨hx0, mem_ringElemAnnihilator_iff.mp hx⟩
  · rintro h y ⟨hy0, hay⟩
    exact hy0 (Ideal.mem_bot.mp (h (mem_ringElemAnnihilator_iff.mpr hay)))

theorem mem_zeroDivisorsSet_iff_notMem_nonZeroDivisors {a : R} :
    a ∈ zeroDivisorsSet R ↔ a ∉ nonZeroDivisors R := by
  rw [← not_iff_not, not_not, notMem_zeroDivisorsSet_iff_ringElemAnnihilator_eq_bot,
    ringElemAnnihilator_eq_bot_iff]

/-- `Definition 3.1` (``, `main.tex:L533-541`): A proper ideal `I` of a commutative
ring `R` with unity is an *$r$-ideal* if `a * b ∈ I` with `ann_R(a) = (0)` implies `b ∈ I`. -/
def IsRIdeal (I : Ideal R) : Prop :=
  I ≠ ⊤ ∧ ∀ ⦃a b : R⦄, a * b ∈ I → ringElemAnnihilator a = ⊥ → b ∈ I

/-- `Definition 3.1` (``, `main.tex:L533-541`): A proper ideal `I` of a commutative
ring `R` with unity is an *$n$-ideal* if `a * b ∈ I` with `a ∉ √0` implies `b ∈ I`. -/
def IsNIdeal (I : Ideal R) : Prop :=
  I ≠ ⊤ ∧ ∀ ⦃a b : R⦄, a * b ∈ I → a ∉ (⊥ : Ideal R).radical → b ∈ I

/-- `Definition 3.1` (``, `main.tex:L533-541`): A proper ideal `I` of a commutative
ring `R` with unity is a *$J$-ideal* if `a * b ∈ I` with `a ∉ J(R)` implies `b ∈ I`. -/
def IsJIdeal (I : Ideal R) : Prop :=
  I ≠ ⊤ ∧ ∀ ⦃a b : R⦄, a * b ∈ I → a ∉ Ring.jacobson R → b ∈ I

end RingIdeals

/-!
## Definition 3.2 (``, `main.tex:L545-553`): $r$-, $n$-, and $J$-Elements in Lattices
-/

section LatticeSpecialElements

variable {L : Type*} [CompleteLattice L] [CommMonoid L] [IsMultiplicativeLattice L]

omit [IsMultiplicativeLattice L] in
/-- `Definition 3.2` (``, `main.tex:L545-553`): A proper element `i` of a multiplicative
lattice `L` is an *$r$-element* if `a * b ≤ i` with `a ∉ Z(L)` implies `b ≤ i` for all
`a, b ∈ L_*`. -/
def IsRElement (i : L) : Prop :=
  i ≠ ⊤ ∧ ∀ ⦃a b : L⦄, IsCompactElement a → IsCompactElement b →
    a * b ≤ i → a ∉ zeroDivisors L → b ≤ i

omit [IsMultiplicativeLattice L] in
/-- `Definition 3.2` (``, `main.tex:L545-553`): A proper element `i` of a multiplicative
lattice `L` is an *$n$-element* if `a * b ≤ i` with `a ∉ (√⊥]` implies `b ≤ i` for all
`a, b ∈ L_*`. -/
def IsNElement (i : L) : Prop :=
  i ≠ ⊤ ∧ ∀ ⦃a b : L⦄, IsCompactElement a → IsCompactElement b →
    a * b ≤ i → a ∉ Set.Iic (latticeRadical ⊥) → b ≤ i

omit [CommMonoid L] [IsMultiplicativeLattice L] in
/-- `Definition 3.2` (``, `main.tex:L545-553`): A proper element `i` of a multiplicative
lattice `L` is a *$J$-element* if `a * b ≤ i` with `a ∉ (J(L)]` implies `b ≤ i` for all
`a, b ∈ L_*`. -/
def IsJElement (i : L) : Prop :=
  i ≠ ⊤ ∧ ∀ ⦃a b : L⦄, IsCompactElement a → IsCompactElement b →
    a * b ≤ i → a ∉ Set.Iic (jacobsonRadical L) → b ≤ i

/-- In a $c$-lattice `L`, `i` is an $n$-element (`Definition 3.2`) iff `i` is an `(√⊥]`-element
(`Definition 2.1`, by `Lemma 2.14`). -/
theorem isNElement_iff_isXElement_Iic_latticeRadical_bot {K : Type*} [CompleteLattice K]
    [CommMonoid K] [IsCLattice K] {i : K} :
    IsNElement i ↔ IsXElement (Set.Iic (latticeRadical (⊥ : K))) i := by
  by_cases hi : i = ⊤
  · subst hi
    simp [IsNElement]
  · rw [isXElement_Iic_iff_forall_compact hi]
    exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩

/-- In a $c$-lattice `L`, `i` is a $J$-element (`Definition 3.2`) iff `i` is a `(J(L)]`-element
(`Definition 2.1`, by `Lemma 2.14`). -/
theorem isJElement_iff_isXElement_Iic_jacobsonRadical {K : Type*} [CompleteLattice K]
    [CommMonoid K] [IsCLattice K] {i : K} :
    IsJElement i ↔ IsXElement (Set.Iic (jacobsonRadical K)) i := by
  by_cases hi : i = ⊤
  · subst hi
    simp [IsJElement]
  · rw [isXElement_Iic_iff_forall_compact hi]
    exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩

/-- Section 3 (`main.tex:635`): In any nontrivial $c$-lattice `L`,
`(L_* \ Z(L)) ⊆ (L_* \ (√⊥])`. -/
theorem compactElements_sdiff_zeroDivisors_subset {K : Type*} [CompleteLattice K] [CommMonoid K]
    [IsCLattice K] [Nontrivial K] :
    compactElements K \ zeroDivisors K ⊆ compactElements K \ Set.Iic (latticeRadical (⊥ : K)) := by
  rintro x ⟨hx_comp, hx_nzd⟩
  refine ⟨hx_comp, fun hx_rad => hx_nzd ?_⟩
  obtain ⟨n, hn, hxn⟩ := (isCompactElement_le_latticeRadical_iff hx_comp).mp hx_rad
  exact nilpotentElements_subset_zeroDivisors ⟨n, hn, le_bot_iff.mp hxn⟩

/-- Section 3 (`main.tex:636`): In any $c$-lattice `L`, `√⊥ ≤ J(L)` (equivalently
`(√⊥] ⊆ (J(L)]`). -/
theorem latticeRadical_bot_le_jacobsonRadical {K : Type*} [CompleteLattice K] [CommMonoid K]
    [IsCLattice K] : latticeRadical (⊥ : K) ≤ jacobsonRadical K := by
  rw [latticeRadical_bot_eq_sInf_primeElements, jacobsonRadical_def]
  exact le_sInf fun m hm => sInf_le hm.isPrimeElement

/-- `Proposition 3.11` (``), first part: Every $n$-element of a $c$-lattice `L` is
an $r$-element of `L`. -/
theorem IsNElement.isRElement {K : Type*} [CompleteLattice K] [CommMonoid K] [IsCLattice K]
    {i : K} (hi : IsNElement i) : IsRElement i := by
  have _ : Nontrivial K := ⟨⟨i, ⊤, hi.1⟩⟩
  refine ⟨hi.1, fun a b ha hb hab ha_nzd => ?_⟩
  have ha_not_rad : a ∉ Set.Iic (latticeRadical (⊥ : K)) :=
    (compactElements_sdiff_zeroDivisors_subset ⟨ha, ha_nzd⟩).2
  exact hi.2 ha hb hab ha_not_rad

/-- `Proposition 3.11` (``), second part: Every $n$-element of a $c$-lattice `L` is
a $J$-element of `L`. -/
theorem IsNElement.isJElement {K : Type*} [CompleteLattice K] [CommMonoid K] [IsCLattice K]
    {i : K} (hi : IsNElement i) : IsJElement i := by
  rw [isNElement_iff_isXElement_Iic_latticeRadical_bot] at hi
  rw [isJElement_iff_isXElement_Iic_jacobsonRadical]
  exact hi.mono (Set.Iic_subset_Iic.mpr latticeRadical_bot_le_jacobsonRadical)

/-- `Proposition 3.11` (``): Let `L` be a $c$-lattice. Then every $n$-element of
`L` is an $r$-element as well as a $J$-element of `L`. -/
theorem IsNElement.isRElement_and_isJElement {K : Type*} [CompleteLattice K] [CommMonoid K]
    [IsCLattice K] {i : K} (hi : IsNElement i) : IsRElement i ∧ IsJElement i :=
  ⟨hi.isRElement, hi.isJElement⟩

end LatticeSpecialElements

/-!
## Theorems 3.3–3.6, Remark 3.7, Question 3.8, Theorems 3.9–3.10, and Propositions 3.12–3.13
-/

section RingLatticeCorrespondence

variable {R : Type*} [CommRing R]

/-- `Theorem 3.3` (``, Mohamadian Lemma 2.5): Let `R` be a commutative ring with unity
and `I` be a proper ideal of `R`. Then `I` is an $r$-ideal if and only if whenever `J` and `K` are
ideals of `R` with `J ⊈ Z(R)` and `J * K ≤ I`, we have `K ≤ I`. -/
theorem isRIdeal_iff_forall_ideal_mul_le {I : Ideal R} (hI : I ≠ ⊤) :
    IsRIdeal I ↔
      ∀ J K : Ideal R, ¬ (J : Set R) ⊆ zeroDivisorsSet R → J * K ≤ I → K ≤ I := by
  constructor
  · intro hr J K hJZ hJK x hxK
    obtain ⟨a, haJ, haZ⟩ := Set.not_subset.mp hJZ
    have hann : ringElemAnnihilator a = ⊥ :=
      notMem_zeroDivisorsSet_iff_ringElemAnnihilator_eq_bot.mp haZ
    exact hr.2 (hJK (Submodule.mul_mem_mul haJ hxK)) hann
  · intro hideal
    refine ⟨hI, fun a b hab hann => ?_⟩
    have haZ : a ∉ zeroDivisorsSet R :=
      notMem_zeroDivisorsSet_iff_ringElemAnnihilator_eq_bot.mpr hann
    have hnot : ¬ (Ideal.span ({a} : Set R) : Set R) ⊆ zeroDivisorsSet R := fun hsub =>
      haZ (hsub (Ideal.mem_span_singleton_self a))
    have hmul : Ideal.span {a} * Ideal.span {b} ≤ I := by
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
      exact hab
    exact hideal _ _ hnot hmul (Ideal.mem_span_singleton_self b)

/-- `Theorem 3.4` (``, Tekir et al. Theorem 2.7): For a proper ideal `I` of a
commutative ring `R`, the following are equivalent:
1. `I` is an $n$-ideal of `R`;
2. `I = (I : a)` for every `a ∉ √0`;
3. For ideals `J, K` of `R`, `J * K ≤ I` with `(J ∩ (R \ √0)).Nonempty` implies `K ≤ I`. -/
theorem isNIdeal_tfae {I : Ideal R} (hI : I ≠ ⊤) :
    List.TFAE
      [ IsNIdeal I,
        ∀ a : R, a ∉ (⊥ : Ideal R).radical → I = I.colon {a},
        ∀ J K : Ideal R, J * K ≤ I →
          ((J : Set R) ∩ (Set.univ \ ((⊥ : Ideal R).radical : Set R))).Nonempty → K ≤ I ] := by
  tfae_have 1 → 2 := by
    intro hn a ha
    refine le_antisymm Ideal.le_colon fun b hb => ?_
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hb
    exact hn.2 hb ha
  tfae_have 2 → 3 := by
    rintro h2 J K hJK ⟨a, haJ, -, ha_rad⟩ b hbK
    have hab : b ∈ I.colon {a} := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
      exact hJK (Submodule.mul_mem_mul haJ hbK)
    rwa [← h2 a ha_rad] at hab
  tfae_have 3 → 1 := by
    intro h3
    refine ⟨hI, fun a b hab ha => ?_⟩
    have hmul : Ideal.span {a} * Ideal.span {b} ≤ I := by
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
      exact hab
    have hne : ((Ideal.span ({a} : Set R) : Set R) ∩
        (Set.univ \ ((⊥ : Ideal R).radical : Set R))).Nonempty :=
      ⟨a, Ideal.mem_span_singleton_self a, trivial, ha⟩
    exact h3 _ _ hmul hne (Ideal.mem_span_singleton_self b)
  tfae_finish

/-- `Theorem 3.5` (``, Khashan–Bani-Ata Proposition 2.10): For a proper ideal `I` of a
commutative ring `R`, the following are equivalent:
1. `I` is a $J$-ideal of `R`;
2. `I = (I : a)` for every `a ∉ J(R)`;
3. For ideals `A, B` of `R`, `A * B ≤ I` with `A ≰ J(R)` implies `B ≤ I`. -/
theorem isJIdeal_tfae {I : Ideal R} (hI : I ≠ ⊤) :
    List.TFAE
      [ IsJIdeal I,
        ∀ a : R, a ∉ Ring.jacobson R → I = I.colon {a},
        ∀ A B : Ideal R, A * B ≤ I → ¬ A ≤ Ring.jacobson R → B ≤ I ] := by
  tfae_have 1 → 2 := by
    intro hJ a ha
    refine le_antisymm Ideal.le_colon fun b hb => ?_
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hb
    exact hJ.2 hb ha
  tfae_have 2 → 3 := by
    intro h2 A B hAB hAJ b hbB
    obtain ⟨a, haA, haJ⟩ := IsConcreteLE.not_le_iff_exists.mp hAJ
    have hab : b ∈ I.colon {a} := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
      exact hAB (Submodule.mul_mem_mul haA hbB)
    rwa [← h2 a haJ] at hab
  tfae_have 3 → 1 := by
    intro h3
    refine ⟨hI, fun a b hab ha => ?_⟩
    have hmul : Ideal.span {a} * Ideal.span {b} ≤ I := by
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
      exact hab
    have hnot : ¬ Ideal.span {a} ≤ Ring.jacobson R := fun hle =>
      ha (hle (Ideal.mem_span_singleton_self a))
    exact h3 _ _ hmul hnot (Ideal.mem_span_singleton_self b)
  tfae_finish

private lemma span_singleton_compact_and_mul_le {a b : R} {I : Ideal R} (hab : a * b ∈ I) :
    IsCompactElement (Ideal.span ({a} : Set R)) ∧
      IsCompactElement (Ideal.span ({b} : Set R)) ∧
      Ideal.span {a} * Ideal.span {b} ≤ I := by
  refine ⟨(Submodule.fg_iff_compact _).mp (Submodule.fg_span_singleton a),
    (Submodule.fg_iff_compact _).mp (Submodule.fg_span_singleton b), ?_⟩
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
  exact hab

/-- `Remark 3.7` (`main.tex:596-597`) and reverse direction of `Theorem 3.6` (``):
Over ANY commutative ring `R` (without Noetherianity), every $r$-element of `Ideal R` is an
$r$-ideal of `R`. -/
theorem IsRElement.isRIdeal {I : Ideal R} (hI : IsRElement I) : IsRIdeal I := by
  refine ⟨hI.1, fun a b hab hann => ?_⟩
  obtain ⟨ha_comp, hb_comp, hmul⟩ := span_singleton_compact_and_mul_le hab
  have ha_nzd : Ideal.span ({a} : Set R) ∉ zeroDivisors (Ideal R) := by
    rintro ⟨M, hM_ne, haM⟩
    have hex : ∃ y ∈ M, y ≠ 0 := by
      by_contra! hzero
      exact hM_ne (le_antisymm (fun y hy => Ideal.mem_bot.mpr (hzero y hy)) bot_le)
    obtain ⟨y, hyM, hy0⟩ := hex
    have hay : a * y = 0 := by
      have hmem : a * y ∈ Ideal.span {a} * M :=
        Submodule.mul_mem_mul (Ideal.mem_span_singleton_self a) hyM
      rwa [haM, Ideal.mem_bot] at hmem
    exact hy0 (Ideal.mem_bot.mp (hann ▸ mem_ringElemAnnihilator_iff.mpr hay))
  exact hI.2 ha_comp hb_comp hmul ha_nzd (Ideal.mem_span_singleton_self b)

/-- `Theorem 3.6` (``): Let `R` be a Noetherian commutative ring with unity. Then an
ideal `I` is an $r$-ideal of `R` if and only if `I` is an $r$-element of the ideal lattice
`Ideal R`. -/
theorem isRIdeal_iff_isRElement [IsNoetherianRing R] {I : Ideal R} :
    IsRIdeal I ↔ IsRElement I := by
  refine ⟨fun hr => ⟨hr.1, fun J K _ _ hJK hJZ => ?_⟩, IsRElement.isRIdeal⟩
  have hnot_sub : ¬ (J : Set R) ⊆ zeroDivisorsSet R := by
    intro hsub
    have hdisj : Disjoint (J : Set R) (nonZeroDivisors R : Set R) := by
      rw [Set.disjoint_left]
      intro x hxJ hxnzd
      exact (mem_zeroDivisorsSet_iff_notMem_nonZeroDivisors.mp (hsub hxJ)) hxnzd
    have hlt : ⊥ < Module.annihilator R J :=
      Ideal.bot_lt_annihilator_of_disjoint_nonZeroDivisors hdisj
    have hne : latticeAnnihilator J ≠ ⊥ := by
      rw [latticeAnnihilator_ideal_eq]
      exact hlt.ne'
    exact hJZ (mem_zeroDivisors_iff_latticeAnnihilator_ne_bot.mpr hne)
  exact (isRIdeal_iff_forall_ideal_mul_le hr.1).mp hr J K hnot_sub hJK

/-- `Remark 3.7` (`main.tex:597-598`): A commutative ring `R` satisfies the *strong annihilator
condition* if for every ideal `J` of `R` there exists `a ∈ J` with `ann_R(J) = ann_R(a)`. -/
class IsStrongAnnihilatorRing (S : Type*) [CommRing S] : Prop where
  /-- Every ideal has the same annihilator as one of its elements. -/
  exists_annihilator_eq : ∀ J : Ideal S, ∃ a ∈ J, Module.annihilator S J = ringElemAnnihilator a

/-- Every principal ideal ring (e.g. `ℤ`, `ℚ`, `ZMod n`) satisfies `IsStrongAnnihilatorRing`. -/
scoped instance instIsStrongAnnihilatorRingOfPIR [IsPrincipalIdealRing R] :
    IsStrongAnnihilatorRing R where
  exists_annihilator_eq J := by
    obtain ⟨a, rfl⟩ := IsPrincipalIdealRing.principal J
    refine ⟨a, Ideal.mem_span_singleton_self a, ?_⟩
    rw [← latticeAnnihilator_ideal_eq, latticeAnnihilator_eq_latticeColon_bot,
      latticeColon_ideal_span_singleton_eq, ringElemAnnihilator]

/-- Huckaba–Keller *Property (A)* (`Question 3.8`, ``): Every finitely generated ideal
`J ⊆ Z(R)` has nonzero annihilator `ann_R(J) ≠ ⊥`. -/
class IsPropertyARing (S : Type*) [CommRing S] : Prop where
  /-- Every finitely generated ideal contained in `Z(R)` has nonzero annihilator. -/
  annihilator_ne_bot_of_fg_subset :
    ∀ J : Ideal S, J.FG → (J : Set S) ⊆ zeroDivisorsSet S → Module.annihilator S J ≠ ⊥

/-- Every Noetherian commutative ring satisfies Property (A). -/
scoped instance instIsPropertyARingOfNoetherian [IsNoetherianRing R] : IsPropertyARing R where
  annihilator_ne_bot_of_fg_subset J _ hsub := by
    rcases subsingleton_or_nontrivial R with hsubR | _
    · exfalso
      obtain ⟨y, hy0, -⟩ := hsub J.zero_mem
      exact hy0 (Subsingleton.elim y 0)
    · have hdisj : Disjoint (J : Set R) (nonZeroDivisors R : Set R) := by
        rw [Set.disjoint_left]
        intro x hxJ hxnzd
        exact (mem_zeroDivisorsSet_iff_notMem_nonZeroDivisors.mp (hsub hxJ)) hxnzd
      exact (Ideal.bot_lt_annihilator_of_disjoint_nonZeroDivisors hdisj).ne'

/-- Every ring satisfying `Remark 3.7`'s strong annihilator condition satisfies Property (A). -/
theorem IsStrongAnnihilatorRing.isPropertyARing [IsStrongAnnihilatorRing R] :
    IsPropertyARing R where
  annihilator_ne_bot_of_fg_subset J _ hsub := by
    obtain ⟨a, haJ, hann⟩ := IsStrongAnnihilatorRing.exists_annihilator_eq J
    rw [hann]
    intro hbot
    exact notMem_zeroDivisorsSet_iff_ringElemAnnihilator_eq_bot.mpr hbot (hsub haJ)

/-- Under Property (A), `I` is an $r$-ideal of `R` iff `I` is an $r$-element of `Ideal R`. -/
theorem isRIdeal_iff_isRElement_of_isPropertyARing [IsPropertyARing R] {I : Ideal R} :
    IsRIdeal I ↔ IsRElement I := by
  refine ⟨fun hr => ⟨hr.1, fun J K hJ _ hJK hJZ => ?_⟩, IsRElement.isRIdeal⟩
  have hnot_sub : ¬ (J : Set R) ⊆ zeroDivisorsSet R := by
    intro hsub
    have hne : Module.annihilator R J ≠ ⊥ :=
      IsPropertyARing.annihilator_ne_bot_of_fg_subset J
        ((Submodule.fg_iff_compact J).mpr hJ) hsub
    rw [← latticeAnnihilator_ideal_eq] at hne
    exact hJZ (mem_zeroDivisors_iff_latticeAnnihilator_ne_bot.mpr hne)
  exact (isRIdeal_iff_forall_ideal_mul_le hr.1).mp hr J K hnot_sub hJK

/-- `Remark 3.7` (`main.tex:597-598`): Under the strong annihilator condition, `I` is an $r$-ideal
of `R` iff `I` is an $r$-element of `Ideal R`. -/
theorem isRIdeal_iff_isRElement_of_isStrongAnnihilatorRing [IsStrongAnnihilatorRing R]
    {I : Ideal R} : IsRIdeal I ↔ IsRElement I := by
  let _ : IsPropertyARing R := IsStrongAnnihilatorRing.isPropertyARing
  exact isRIdeal_iff_isRElement_of_isPropertyARing

/-- Complete characterization of `Question 3.8` (``): Every $r$-ideal of `R` is an
$r$-element of `Ideal R` if and only if `R` satisfies Huckaba–Keller Property (A). -/
theorem forall_isRIdeal_imp_isRElement_iff_isPropertyARing :
    (∀ I : Ideal R, IsRIdeal I → IsRElement I) ↔ IsPropertyARing R := by
  constructor
  · intro hall
    refine ⟨fun J hJfg hJsub hJann => ?_⟩
    obtain ⟨y₀, hy₀, -⟩ := hJsub J.zero_mem
    have _ : Nontrivial R := ⟨⟨y₀, 0, hy₀⟩⟩
    -- Contracted ideal `(J * S⁻¹R) ∩ R = {x : R | ∃ s ∈ nonZeroDivisors R, s * x ∈ J}`.
    let I : Ideal R :=
      { carrier := { x : R | ∃ s ∈ nonZeroDivisors R, s * x ∈ J }
        add_mem' := by
          rintro x y ⟨s₁, hs₁, hx₁⟩ ⟨s₂, hs₂, hy₂⟩
          refine ⟨s₁ * s₂, Submonoid.mul_mem _ hs₁ hs₂, ?_⟩
          have h1 : s₁ * s₂ * x = s₂ * (s₁ * x) := by ring
          have h2 : s₁ * s₂ * y = s₁ * (s₂ * y) := by ring
          rw [mul_add, h1, h2]
          exact J.add_mem (J.mul_mem_left s₂ hx₁) (J.mul_mem_left s₁ hy₂)
        zero_mem' := ⟨1, Submonoid.one_mem _, by simp⟩
        smul_mem' := by
          rintro c x ⟨s, hs, hsx⟩
          refine ⟨s, hs, ?_⟩
          rw [smul_eq_mul, mul_left_comm]
          exact J.mul_mem_left c hsx }
    have hI_ne_top : I ≠ ⊤ := by
      intro htop
      have h1 : (1 : R) ∈ I := htop.symm ▸ Submodule.mem_top
      obtain ⟨s, hs, hsJ⟩ := h1
      rw [mul_one] at hsJ
      exact (mem_zeroDivisorsSet_iff_notMem_nonZeroDivisors.mp (hJsub hsJ)) hs
    have hI_r : IsRIdeal I := by
      refine ⟨hI_ne_top, fun a b hab hann => ?_⟩
      have ha_nzd : a ∈ nonZeroDivisors R := ringElemAnnihilator_eq_bot_iff.mp hann
      obtain ⟨s, hs, hsab⟩ := hab
      refine ⟨s * a, Submonoid.mul_mem _ hs ha_nzd, ?_⟩
      rwa [mul_assoc]
    have hI_relem : IsRElement I := hall I hI_r
    have hJ_comp : IsCompactElement J := (Submodule.fg_iff_compact J).mp hJfg
    have htop_comp : IsCompactElement (⊤ : Ideal R) := IsCLattice.isCompactElement_top
    have hJtop_le : J * ⊤ ≤ I := by
      rw [mul_top]
      intro x hxJ
      exact ⟨1, Submonoid.one_mem _, by simpa using hxJ⟩
    have hJ_nzd : J ∉ zeroDivisors (Ideal R) := by
      rw [mem_zeroDivisors_iff_latticeAnnihilator_ne_bot, latticeAnnihilator_ideal_eq]
      exact not_not.mpr hJann
    exact hI_ne_top (top_le_iff.mp (hI_relem.2 hJ_comp htop_comp hJtop_le hJ_nzd))
  · intro _ I hI
    exact isRIdeal_iff_isRElement_of_isPropertyARing.mp hI

/-- `Theorem 3.9` (``): Let `R` be a commutative ring with unity. Then an ideal `I` is
an $n$-ideal of `R` if and only if `I` is an $n$-element of `Ideal R`. -/
theorem isNIdeal_iff_isNElement {I : Ideal R} :
    IsNIdeal I ↔ IsNElement I := by
  by_cases hI : I = ⊤
  · subst hI
    simp [IsNIdeal, IsNElement]
  · constructor
    · intro hn
      refine ⟨hI, fun J K _ _ hJK hJrad x hxK => ?_⟩
      rw [Set.mem_Iic, latticeRadical_ideal_eq] at hJrad
      obtain ⟨a, haJ, ha_rad⟩ := IsConcreteLE.not_le_iff_exists.mp hJrad
      exact hn.2 (hJK (Submodule.mul_mem_mul haJ hxK)) ha_rad
    · intro hnelem
      refine ⟨hI, fun a b hab ha_rad => ?_⟩
      obtain ⟨ha_comp, hb_comp, hmul⟩ := span_singleton_compact_and_mul_le hab
      have ha_not : Ideal.span ({a} : Set R) ∉ Set.Iic (latticeRadical (⊥ : Ideal R)) := by
        rw [Set.mem_Iic, latticeRadical_ideal_eq, Ideal.span_singleton_le_iff_mem]
        exact ha_rad
      exact hnelem.2 ha_comp hb_comp hmul ha_not (Ideal.mem_span_singleton_self b)

/-- `Theorem 3.10` (``): Let `R` be a commutative ring with unity. Then an ideal `I` is
a $J$-ideal of `R` if and only if `I` is a $J$-element of `Ideal R`. -/
theorem isJIdeal_iff_isJElement {I : Ideal R} :
    IsJIdeal I ↔ IsJElement I := by
  by_cases hI : I = ⊤
  · subst hI
    simp [IsJIdeal, IsJElement]
  · constructor
    · intro hJ
      refine ⟨hI, fun A B _ _ hAB hAJ x hxB => ?_⟩
      rw [Set.mem_Iic, jacobsonRadical_ideal_eq] at hAJ
      obtain ⟨a, haA, ha_jac⟩ := IsConcreteLE.not_le_iff_exists.mp hAJ
      exact hJ.2 (hAB (Submodule.mul_mem_mul haA hxB)) ha_jac
    · intro hJelem
      refine ⟨hI, fun a b hab haJ => ?_⟩
      obtain ⟨ha_comp, hb_comp, hmul⟩ := span_singleton_compact_and_mul_le hab
      have ha_not : Ideal.span ({a} : Set R) ∉ Set.Iic (jacobsonRadical (Ideal R)) := by
        rw [Set.mem_Iic, jacobsonRadical_ideal_eq, Ideal.span_singleton_le_iff_mem]
        exact haJ
      exact hJelem.2 ha_comp hb_comp hmul ha_not (Ideal.mem_span_singleton_self b)

/-- `Proposition 3.12` (`main.tex:L648-650`), first part: Every $n$-ideal of a commutative ring `R`
with unity is an $r$-ideal of `R`. -/
theorem IsNIdeal.isRIdeal {I : Ideal R} (hI : IsNIdeal I) : IsRIdeal I :=
  ((isNIdeal_iff_isNElement.mp hI).isRElement).isRIdeal

/-- `Proposition 3.12` (`main.tex:L648-650`), second part: Every $n$-ideal of a commutative ring
`R` with unity is a $J$-ideal of `R`. -/
theorem IsNIdeal.isJIdeal {I : Ideal R} (hI : IsNIdeal I) : IsJIdeal I :=
  isJIdeal_iff_isJElement.mpr (isNIdeal_iff_isNElement.mp hI).isJElement

/-- `Proposition 3.12` (`main.tex:L648-650`): Let `R` be a commutative ring with unity. Then every
$n$-ideal of `R` is an $r$-ideal as well as a $J$-ideal. -/
theorem IsNIdeal.isRIdeal_and_isJIdeal {I : Ideal R} (hI : IsNIdeal I) :
    IsRIdeal I ∧ IsJIdeal I :=
  ⟨hI.isRIdeal, hI.isJIdeal⟩

/-- `Proposition 3.13` (`main.tex:L657-666`, repaired with `[Nontrivial R]`): For a nontrivial
commutative ring `R` with unity, `R` is a local ring if and only if every proper ideal of `R` is a
$J$-ideal.
(See `Counterexamples.lean` for the failure on the trivial ring `Subsingleton R` when
`[Nontrivial R]` is omitted.) -/
theorem isLocalRing_iff_forall_proper_isJIdeal [Nontrivial R] :
    IsLocalRing R ↔ ∀ I : Ideal R, I ≠ ⊤ → IsJIdeal I := by
  constructor
  · intro hloc I hI
    obtain ⟨m, hm_loc⟩ := isLocalRing_iff_exists_isLocalLattice.mp hloc
    rw [isJIdeal_iff_isJElement, isJElement_iff_isXElement_Iic_jacobsonRadical,
      hm_loc.jacobsonRadical_eq]
    exact hm_loc.isXElement_Iic_of_ne_top hI
  · intro hall
    have hjac_ne_top : jacobsonRadical (Ideal R) ≠ ⊤ := by
      rw [jacobsonRadical_ideal_eq, ← Ideal.jacobson_bot, Ne, Ideal.jacobson_eq_top_iff]
      exact bot_ne_top
    have hall_X : ∀ I : Ideal R, I ≠ ⊤ → IsXElement (Set.Iic (jacobsonRadical (Ideal R))) I :=
      fun I hI => isJElement_iff_isXElement_Iic_jacobsonRadical.mp
        (isJIdeal_iff_isJElement.mp (hall I hI))
    exact isLocalRing_iff_exists_isLocalLattice.mpr
      ⟨jacobsonRadical (Ideal R),
        isLocalLattice_of_forall_proper_isXElement_Iic hjac_ne_top hall_X⟩

/-- `Proposition 3.13` (`main.tex:L657-666`), unconditional characterization valid across all
commutative rings `R` (including `Subsingleton R`): `R` is a local ring iff `Nontrivial R` and
every proper ideal of `R` is a $J$-ideal. -/
theorem isLocalRing_iff_nontrivial_and_forall_proper_isJIdeal :
    IsLocalRing R ↔ Nontrivial R ∧ ∀ I : Ideal R, I ≠ ⊤ → IsJIdeal I := by
  constructor
  · intro hloc
    have hnt : Nontrivial R := hloc.toNontrivial
    exact ⟨hnt, isLocalRing_iff_forall_proper_isJIdeal.mp hloc⟩
  · rintro ⟨hnt, hall⟩
    exact @isLocalRing_iff_forall_proper_isJIdeal R _ hnt |>.mpr hall

end RingLatticeCorrespondence

/-!
## Concrete `[Nontrivial]` Witnesses for Section 3 Definitions & Predicates
-/

/-- Positive and negative witnesses on `ℤ`: `(0)` is an $n$-ideal, $r$-ideal, and $J$-ideal of `ℤ`
(and `ℤ` satisfies both `IsStrongAnnihilatorRing` and `IsPropertyARing`), whereas `(2)` is neither
an $r$-ideal, an $n$-ideal, nor a $J$-ideal of `ℤ`. -/
theorem int_ideal_witnesses :
    IsNIdeal (⊥ : Ideal ℤ) ∧
      IsRIdeal (⊥ : Ideal ℤ) ∧
      IsJIdeal (⊥ : Ideal ℤ) ∧
      IsStrongAnnihilatorRing ℤ ∧
      IsPropertyARing ℤ ∧
      ¬ IsRIdeal (Ideal.span {(2 : ℤ)}) ∧
      ¬ IsNIdeal (Ideal.span {(2 : ℤ)}) ∧
      ¬ IsJIdeal (Ideal.span {(2 : ℤ)}) := by
  have hbot_n : IsNIdeal (⊥ : Ideal ℤ) := by
    refine ⟨bot_ne_top, fun a b hab ha => ?_⟩
    rw [Ideal.mem_bot] at hab ⊢
    rcases mul_eq_zero.mp hab with rfl | rfl
    · exact (ha (Ideal.zero_mem _)).elim
    · rfl
  have h2_not_r : ¬ IsRIdeal (Ideal.span {(2 : ℤ)}) := by
    intro hr
    have hmem : (2 : ℤ) * 1 ∈ Ideal.span {(2 : ℤ)} := by
      rw [mul_one]
      exact Ideal.mem_span_singleton_self 2
    have hann : ringElemAnnihilator (2 : ℤ) = ⊥ :=
      ringElemAnnihilator_eq_bot_iff.mpr (mem_nonZeroDivisors_of_ne_zero (by omega))
    have h1 := hr.2 hmem hann
    rw [Ideal.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    omega
  have h2_not_n : ¬ IsNIdeal (Ideal.span {(2 : ℤ)}) := fun hn => h2_not_r hn.isRIdeal
  have h2_not_J : ¬ IsJIdeal (Ideal.span {(2 : ℤ)}) := by
    intro hJ
    have h2_not_jac : (2 : ℤ) ∉ Ring.jacobson ℤ := by
      intro hmem
      rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff] at hmem
      obtain ⟨z, hz⟩ := hmem 1
      rw [Ideal.mem_bot] at hz
      have hz' : 3 * z - 1 = 0 := by
        calc
          3 * z - 1 = z * 1 * 2 + z - 1 := by ring
          _ = 0 := hz
      omega
    have h1 := hJ.2 (by rw [mul_one]; exact Ideal.mem_span_singleton_self 2) h2_not_jac
    rw [Ideal.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    omega
  have hstrong_int : IsStrongAnnihilatorRing ℤ := instIsStrongAnnihilatorRingOfPIR
  exact ⟨hbot_n, hbot_n.isRIdeal, hbot_n.isJIdeal, hstrong_int, hstrong_int.isPropertyARing,
    h2_not_r, h2_not_n, h2_not_J⟩

/-- Nonzero proper $n$-ideal (hence $r$-ideal and $J$-ideal) witness `(2)` in the local ring
`ZMod 4`. -/
theorem zmod4_span_two_isNIdeal_witness :
    IsNIdeal (Ideal.span {(2 : ZMod 4)}) ∧
      IsRIdeal (Ideal.span {(2 : ZMod 4)}) ∧
      IsJIdeal (Ideal.span {(2 : ZMod 4)}) := by
  have hne : Ideal.span {(2 : ZMod 4)} ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZMod 4) ∈ Ideal.span {(2 : ZMod 4)} := htop.symm ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    revert c
    decide
  have hsq : ∀ x : ZMod 4, ¬ (x = 1 ∨ x = 3) → x ^ 2 = 0 := by decide
  have hn : IsNIdeal (Ideal.span {(2 : ZMod 4)}) := by
    refine ⟨hne, fun a b hab ha => ?_⟩
    have ha_unit : a = 1 ∨ a = 3 := by
      by_contra hnot
      exact ha ⟨2, Ideal.mem_bot.mpr (hsq a hnot)⟩
    rcases ha_unit with rfl | rfl
    · simpa using hab
    · have hb : (3 : ZMod 4) * (3 * b) = b := by
        calc
          (3 : ZMod 4) * (3 * b) = (3 * 3) * b := (mul_assoc 3 3 b).symm
          _ = 1 * b := by rw [show (3 : ZMod 4) * 3 = 1 by decide]
          _ = b := one_mul b
      rw [← hb]
      exact Ideal.mul_mem_left _ 3 hab
  exact ⟨hn, hn.isRIdeal, hn.isJIdeal⟩

end Papers.arxiv_2101_06667
