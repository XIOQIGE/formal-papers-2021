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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2101_06667.MultiplicativeLattice

/-!
# $\mathfrak{X}$-Elements in Multiplicative Lattices

This module formalizes Section 2 of Sachin Sarode and Vinayak Joshi,
*$\mathfrak{X}$-elements in multiplicative lattices — A generalization of $J$-ideals, $n$-ideals
and $r$-ideals in rings* (`arXiv:2101.06667`):

* `Definition 2.1` (``): `IsXElement`.
* `Remark 2.3`: `not_isXElement_singleton_top`.
* `Lemma 2.4` (``): `IsXElement.Iic_subset` and
  `isXElement_iff_isPrimeElement_of_Iic_eq`.
* `Lemma 2.6` (``): `IsXElement.mono`.
* `Lemma 2.7` (``): `IsLocalLattice.isXElement_Iic_of_ne_top`.
* `Lemma 2.8` (``): `isLocalLattice_of_forall_proper_isXElement_Iic`,
  `existsUnique_isMaximalElement_of_forall_proper_isXElement_Iic`, and
  `isMeetIrreducible_of_forall_proper_isXElement_Iic`.
* `Lemma 2.9` (``): `isXElement_iInf` and `isXElement_sInf`.
* `Lemma 2.11` (``): `isXElement_iff_forall_notMem_eq_latticeColon` and
  `IsXElement.isXElement_latticeColon_of_notMem`.
* `Lemma 2.12` (``): `isXElement_tfae`.
* `Lemma 2.13` (``): `isPrimeElement_of_maximal_isXElement`.
* `Lemma 2.14` (``): `isXElement_Iic_iff_forall_compact`.
* `Lemma 2.15` (``): `isXElement_Iic_iff_eq_of_isPrimeElement`.
* `Corollary 2.16` (``, repaired with `hj : j ≠ ⊤`):
  `isXElement_Iic_iff_eq_of_isMaximalElement`.
* `Theorem 2.17` (``): `exists_isXElement_Iic_sInf_primes_iff_isPrimeElement` and
  `exists_isXElement_Iic_sInf_primes_iff_ncard_minimalPrimeElements_eq_one`.
* `Lemma 2.18` (``, Fuchs–Reis Lemma 2.5):
  `latticeRadical_eq_sInf_isMinimalPrimeOver`.
* `Lemma 2.19` (``): `isXElement_Iic_sInf_primes_iff_isPrimaryElement_and_radical_eq`.
* `Lemma 2.20` (``): `isXElement_Iic_jacobsonRadical_iff`.
* `Lemma 2.21` (``): `IsXElement.eq_of_mul_eq_mul_of_notMem` and
  `IsXElement.mul_eq_left_of_notMem`.
* `Definition 2.22` (``): `IsXMultiplicativelyClosed`.
* `Lemma 2.24` (``): `IsXElement.isXMultiplicativelyClosed_compactElements_diff_Iic`,
  `isXElement_Iic_iff_isXMultiplicativelyClosed_compactElements_diff_Iic`, and
  `isXElement_iff_isXMultiplicativelyClosed_of_isCompactLattice`.
* `Theorem 2.25` (``): `exists_isXElement_Iic_maximal_disjoint`.
* `Theorem 2.26` (``): `exists_isXElement_maximal_disjoint_of_isCompactLattice`.
-/

@[expose] public section

namespace Papers.arxiv_2101_06667

section GeneralMultiplicativeLattice

variable {L : Type*} [CompleteLattice L] [CommMonoid L] [IsMultiplicativeLattice L]

/-- `Definition 2.1` (``): Let `L` be a multiplicative lattice and `X` be a subset of
`L` (in the paper, an $M$-closed subset). A proper element `i ≠ ⊤` of `L` is an *`X`-element* if
`a * b ≤ i` with `a ∉ X` implies `b ≤ i` for all `a, b ∈ L`. -/
def IsXElement (X : Set L) (i : L) : Prop :=
  i ≠ ⊤ ∧ ∀ ⦃a b : L⦄, a * b ≤ i → a ∉ X → b ≤ i

omit [IsMultiplicativeLattice L] in
theorem IsXElement.ne_top {X : Set L} {i : L} (hi : IsXElement X i) : i ≠ ⊤ :=
  hi.1

omit [IsMultiplicativeLattice L] in
@[simp]
theorem not_isXElement_top {X : Set L} : ¬ IsXElement X (⊤ : L) :=
  fun h => h.ne_top rfl

omit [IsMultiplicativeLattice L] in
theorem IsXElement.le_of_mul_le {X : Set L} {i a b : L} (hi : IsXElement X i)
    (hab : a * b ≤ i) (ha : a ∉ X) : b ≤ i :=
  hi.2 hab ha

/-- `Lemma 2.4` (``), first part: If `i` is an `X`-element of a multiplicative lattice
`L`, then `(i] ⊆ X`. -/
theorem IsXElement.Iic_subset {X : Set L} {i : L} (hi : IsXElement X i) :
    Set.Iic i ⊆ X := by
  intro x hxi
  by_contra hxX
  have htop : (⊤ : L) ≤ i := hi.le_of_mul_le (by simpa [mul_top] using hxi) hxX
  exact hi.ne_top (top_le_iff.mp htop)

theorem IsXElement.mem_self {X : Set L} {i : L} (hi : IsXElement X i) : i ∈ X :=
  hi.Iic_subset le_rfl

omit [IsMultiplicativeLattice L] in
/-- `Lemma 2.4` (``), "in particular" part: If `(i] = X`, then `i` is an `X`-element
of `L` if and only if `i` is a prime element of `L`. -/
theorem isXElement_iff_isPrimeElement_of_Iic_eq {X : Set L} {i : L} (hX : Set.Iic i = X) :
    IsXElement X i ↔ IsPrimeElement i := by
  subst hX
  refine ⟨fun ⟨hne, h⟩ => ⟨hne, fun a b hab => ?_⟩, fun ⟨hne, h⟩ => ⟨hne, fun a b hab ha => ?_⟩⟩
  · by_contra! hnot
    exact hnot.2 (h hab hnot.1)
  · exact (h hab).resolve_left ha

/-- `Remark 2.3` (`main.tex:291`): For `X = {⊤}`, `L` does not contain any `X`-element. -/
theorem not_isXElement_singleton_top (i : L) : ¬ IsXElement ({(⊤ : L)} : Set L) i := by
  intro hi
  exact hi.ne_top (Set.mem_singleton_iff.mp hi.mem_self)

omit [IsMultiplicativeLattice L] in
/-- `Lemma 2.6` (``): If `X ⊆ X'` and `i` is an `X`-element of `L`, then `i` is an
`X'`-element of `L`. -/
theorem IsXElement.mono {X X' : Set L} {i : L} (hXX' : X ⊆ X') (hi : IsXElement X i) :
    IsXElement X' i :=
  ⟨hi.ne_top, fun _ _ hab ha => hi.le_of_mul_le hab fun h => ha (hXX' h)⟩

omit [IsMultiplicativeLattice L] in
/-- `Lemma 2.9` (``), indexed version: The infimum `⨅ j, f j` of a non-empty indexed
family of `X`-elements of `L` is an `X`-element of `L`. -/
theorem isXElement_iInf {ι : Sort*} [Nonempty ι] {X : Set L} {f : ι → L}
    (hf : ∀ j, IsXElement X (f j)) : IsXElement X (⨅ j, f j) := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  refine ⟨fun htop => (hf j₀).ne_top (top_le_iff.mp (htop ▸ iInf_le f j₀)), ?_⟩
  intro a b hab ha
  exact le_iInf fun j => (hf j).le_of_mul_le (hab.trans (iInf_le f j)) ha

omit [IsMultiplicativeLattice L] in
/-- `Lemma 2.9` (``), set version: The infimum `sInf S` of a non-empty set `S` of
`X`-elements of `L` is an `X`-element of `L`. -/
theorem isXElement_sInf {X : Set L} {S : Set L} (hne : S.Nonempty)
    (hS : ∀ i ∈ S, IsXElement X i) : IsXElement X (sInf S) := by
  obtain ⟨i₀, hi₀⟩ := hne
  refine ⟨fun htop => (hS i₀ hi₀).ne_top (top_le_iff.mp (htop ▸ sInf_le hi₀)), ?_⟩
  intro a b hab ha
  exact le_sInf fun i hi => (hS i hi).le_of_mul_le (hab.trans (sInf_le hi)) ha

/-- `Lemma 2.11` (``), general multiplicative lattice form: A proper element `i` of
`L` is an `X`-element if and only if `i = (i : a)` for all `a ∉ X`. -/
theorem isXElement_iff_forall_notMem_eq_latticeColon_general {X : Set L} {i : L} (hi : i ≠ ⊤) :
    IsXElement X i ↔ ∀ ⦃a : L⦄, a ∉ X → i = latticeColon i a := by
  constructor
  · intro hX a ha
    refine le_antisymm (self_le_latticeColon i a) ?_
    have hmul : a * latticeColon i a ≤ i := by
      rw [mul_comm]
      exact latticeColon_mul_le i a
    exact hX.le_of_mul_le hmul ha
  · intro hcolon
    refine ⟨hi, fun c d hcd hc => ?_⟩
    have hd : d ≤ latticeColon i c := mul_le_iff_right_le_latticeColon.mp hcd
    rwa [← hcolon hc] at hd

/-- `Lemma 2.11` (``), "in particular" part: If `i` is an `X`-element of `L`, then
`(i : a)` is an `X`-element of `L` for all `a ∉ X`. -/
theorem IsXElement.isXElement_latticeColon_of_notMem {X : Set L} {i a : L}
    (hi : IsXElement X i) (ha : a ∉ X) : IsXElement X (latticeColon i a) := by
  have heq : i = latticeColon i a :=
    (isXElement_iff_forall_notMem_eq_latticeColon_general hi.ne_top).mp hi ha
  rwa [← heq]

/-- `Lemma 2.12` (``), `(1) → (2)`: If `i` is an `X`-element and `a ≰ i`, then
`(i : a)` is an `X`-element. -/
theorem IsXElement.isXElement_latticeColon_of_not_le {X : Set L} {i a : L}
    (hi : IsXElement X i) (ha : ¬ a ≤ i) : IsXElement X (latticeColon i a) := by
  have hne : latticeColon i a ≠ ⊤ := by
    rwa [Ne, latticeColon_eq_top_iff]
  refine ⟨hne, fun x y hxy hx => ?_⟩
  rw [le_latticeColon_iff] at hxy ⊢
  rw [mul_assoc] at hxy
  exact hi.le_of_mul_le hxy hx

/-- `Lemma 2.12` (``): For a proper element `i` of a multiplicative lattice `L` and an
$M$-closed subset `X` of `L`, the following are equivalent:
1. `i` is an `X`-element of `L`;
2. `(i : a)` is an `X`-element of `L` for every `a ≰ i`;
3. `((i : a)] ⊆ X` for all `a ≰ i`. -/
theorem isXElement_tfae {X : Set L} {i : L} (hi : i ≠ ⊤) :
    List.TFAE
      [ IsXElement X i,
        ∀ a : L, ¬ a ≤ i → IsXElement X (latticeColon i a),
        ∀ a : L, ¬ a ≤ i → Set.Iic (latticeColon i a) ⊆ X ] := by
  tfae_have 1 → 2 := fun hX a ha => hX.isXElement_latticeColon_of_not_le ha
  tfae_have 2 → 3 := fun h2 a ha => (h2 a ha).Iic_subset
  tfae_have 3 → 1 := by
    intro h3
    refine ⟨hi, fun c d hcd hc => ?_⟩
    by_contra hd
    have hcd' : c ≤ latticeColon i d := le_latticeColon_iff.mpr hcd
    exact hc (h3 d hd hcd')
  tfae_finish

/-- `Lemma 2.13` (``): If `i` is a maximal `X`-element of `L`, then `i` is a prime
element of `L`. -/
theorem isPrimeElement_of_maximal_isXElement {X : Set L} {i : L}
    (hmax : Maximal (IsXElement X) i) : IsPrimeElement i := by
  refine ⟨hmax.prop.ne_top, fun a b hab => ?_⟩
  by_contra! hnot
  have hcol : IsXElement X (latticeColon i a) :=
    hmax.prop.isXElement_latticeColon_of_not_le hnot.1
  have heq : latticeColon i a = i :=
    le_antisymm (hmax.2 hcol (self_le_latticeColon i a)) (self_le_latticeColon i a)
  have hb : b ≤ latticeColon i a := mul_le_iff_right_le_latticeColon.mp hab
  rw [heq] at hb
  exact hnot.2 hb

/-- `Lemma 2.21` (``), first part: Let `k ∉ X`. If `i₁` and `i₂` are
`X`-elements with `i₁ * k = i₂ * k`, then `i₁ = i₂`. -/
theorem IsXElement.eq_of_mul_eq_mul_of_notMem {X : Set L} {i₁ i₂ k : L}
    (hi₁ : IsXElement X i₁) (hi₂ : IsXElement X i₂) (hk : k ∉ X)
    (hmul : i₁ * k = i₂ * k) : i₁ = i₂ := by
  refine le_antisymm ?_ ?_
  · have hle : k * i₁ ≤ i₂ := by
      rw [mul_comm, hmul]
      exact mul_le_left i₂ k
    exact hi₂.le_of_mul_le hle hk
  · have hle : k * i₂ ≤ i₁ := by
      rw [mul_comm, ← hmul]
      exact mul_le_left i₁ k
    exact hi₁.le_of_mul_le hle hk

/-- `Lemma 2.21` (``), second ("further") part: Let `k ∉ X`. If `i * k` is an
`X`-element, then `i * k = i`. -/
theorem IsXElement.mul_eq_left_of_notMem {X : Set L} {i k : L}
    (hik : IsXElement X (i * k)) (hk : k ∉ X) : i * k = i := by
  refine le_antisymm (mul_le_left i k) ?_
  have hle : k * i ≤ i * k := by rw [mul_comm]
  exact hik.le_of_mul_le hle hk

end GeneralMultiplicativeLattice

section CLatticeTheory

variable {L : Type*} [CompleteLattice L] [CommMonoid L] [IsCLattice L]

omit [IsCLattice L] in
/-- `Lemma 2.7` (``): Let `(L; m)` be a local $c$-lattice. Then every proper element
of `L` is an `X`-element for `X = (m]`. -/
theorem IsLocalLattice.isXElement_Iic_of_ne_top [IsMultiplicativeLattice L] {m i : L}
    (hloc : IsLocalLattice L m) (hi : i ≠ ⊤) : IsXElement (Set.Iic m) i := by
  refine ⟨hi, fun a b hab ha => ?_⟩
  have hatop : a = ⊤ := hloc.eq_top_of_not_le ha
  simpa [hatop, top_mul] using hab

/-- `Lemma 2.8` (``): Assume that every proper element of a $c$-lattice `L` is an
`X`-element for `X = (m]` with `m ∈ L \ {⊤}`. Then `(L; m)` is a local $c$-lattice (`m` is the
unique maximal element of `L`). -/
theorem isLocalLattice_of_forall_proper_isXElement_Iic {m : L} (hm : m ≠ ⊤)
    (hall : ∀ i : L, i ≠ ⊤ → IsXElement (Set.Iic m) i) : IsLocalLattice L m := by
  have hle : ∀ i : L, i ≠ ⊤ → i ≤ m := fun i hi => (hall i hi).Iic_subset le_rfl
  refine ⟨‹IsCLattice L›, ⟨hm, fun n hmn hntop => le_antisymm hmn (hle n hntop.ne)⟩, ?_⟩
  intro m' hm'
  exact hm'.2 (hle m' hm'.1) (lt_top_iff_ne_top.mpr hm)

/-- `Lemma 2.8` (``), `ExistsUnique` formulation: Under the hypotheses of Lemma
2.8, `m` is the unique maximal element of `L`. -/
theorem existsUnique_isMaximalElement_of_forall_proper_isXElement_Iic {m : L} (hm : m ≠ ⊤)
    (hall : ∀ i : L, i ≠ ⊤ → IsXElement (Set.Iic m) i) :
    IsMaximalElement m ∧ ∀ m' : L, IsMaximalElement m' → m' = m :=
  (isLocalLattice_of_forall_proper_isXElement_Iic hm hall).2

/-- Meet-irreducibility of a proper element `m ≠ ⊤` (`a ⊓ b = m → a = m ∨ b = m`). -/
def IsMeetIrreducible {α : Type*} [SemilatticeInf α] [OrderTop α] (m : α) : Prop :=
  m ≠ ⊤ ∧ ∀ ⦃a b : α⦄, a ⊓ b = m → a = m ∨ b = m

/-- `Lemma 2.8` (``), meet-irreducibility conclusion noted at the end of the proof
(`main.tex:334`): `m` is a meet-irreducible element of `L`. -/
theorem isMeetIrreducible_of_forall_proper_isXElement_Iic {m : L} (hm : m ≠ ⊤)
    (hall : ∀ i : L, i ≠ ⊤ → IsXElement (Set.Iic m) i) : IsMeetIrreducible m := by
  have hloc := isLocalLattice_of_forall_proper_isXElement_Iic hm hall
  refine ⟨hm, fun a b hab => ?_⟩
  by_cases ha : a = ⊤
  · right
    simpa [ha, top_inf_eq] using hab
  · left
    exact le_antisymm (hloc.le_of_ne_top ha) (hab ▸ inf_le_left)

/-- `Lemma 2.11` (``): For a proper element `i` of a $c$-lattice `L` and an $M$-closed
subset `X` of `L`, `i` is an `X`-element iff `i = (i : a)` for all `a ∉ X`. -/
theorem isXElement_iff_forall_notMem_eq_latticeColon {X : Set L} {i : L}
    (_hX : IsMClosed X) (hi : i ≠ ⊤) :
    IsXElement X i ↔ ∀ ⦃a : L⦄, a ∉ X → i = latticeColon i a :=
  isXElement_iff_forall_notMem_eq_latticeColon_general hi

/-- `Lemma 2.14` (``): Compact-element characterization of `(j]`-elements in a
$c$-lattice `L`. (Holds for every `j : L`, and in particular for every proper `j ≠ ⊤`.) -/
theorem isXElement_Iic_iff_forall_compact {j i : L} (hi : i ≠ ⊤) :
    IsXElement (Set.Iic j) i ↔
      ∀ ⦃a b : L⦄, IsCompactElement a → IsCompactElement b →
        a * b ≤ i → a ∉ Set.Iic j → b ≤ i := by
  refine ⟨fun hX a b _ _ hab ha => hX.le_of_mul_le hab ha, fun hcomp => ⟨hi, ?_⟩⟩
  intro a b hab ha
  obtain ⟨x, hx, -, hxa, hxj⟩ := exists_nonzero_compact_le_not_le ha
  rw [le_iff_forall_isCompactElement]
  intro y hy hyb
  exact hcomp hx hy ((mul_mono hxa hyb).trans hab) hxj

/-- `Lemma 2.15` (``): For a prime element `i` of a $c$-lattice `L` with `j ≤ i`, `i` is
an `(j]`-element if and only if `i = j`. -/
theorem isXElement_Iic_iff_eq_of_isPrimeElement {j i : L} (hi : IsPrimeElement i) (hji : j ≤ i) :
    IsXElement (Set.Iic j) i ↔ i = j := by
  refine ⟨fun hX => le_antisymm (hX.Iic_subset le_rfl) hji, ?_⟩
  rintro rfl
  exact (isXElement_iff_isPrimeElement_of_Iic_eq rfl).mpr hi

/-- `Corollary 2.16` (``, repaired with the properness hypothesis `hj : j ≠ ⊤`):
Let `L` be a $c$-lattice and `X = (j]` for a proper element `j ≠ ⊤`. Then for a maximal element `i`
of `L`, `i` is an `X`-element if and only if `i = j`.
(See `Counterexamples.lean` for the failure at `j = ⊤` when properness of `j` is omitted.) -/
theorem isXElement_Iic_iff_eq_of_isMaximalElement {j i : L} (hj : j ≠ ⊤)
    (hi : IsMaximalElement i) :
    IsXElement (Set.Iic j) i ↔ i = j := by
  refine ⟨fun hX => hi.2 (hX.Iic_subset le_rfl) (lt_top_iff_ne_top.mpr hj), ?_⟩
  rintro rfl
  exact (isXElement_Iic_iff_eq_of_isPrimeElement hi.isPrimeElement le_rfl).mpr rfl

/-- `Lemma 2.18` (``, Fuchs–Reis Lemma 2.5): In a $c$-lattice `L`, for every `a ∈ L`,
`√a` equals the meet of all prime elements `p ≥ a`, and hence the meet of all minimal prime
elements over `a`. -/
theorem latticeRadical_eq_sInf_isPrimeElement_ge (a : L) :
    latticeRadical a = sInf { p : L | IsPrimeElement p ∧ a ≤ p } := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro p ⟨hp, hap⟩
    refine sSup_le ?_
    rintro x ⟨-, n, hxn⟩
    obtain ⟨m, hm, hxm⟩ := exists_pow_le_iff_exists_pos_pow_le.mp ⟨n, hxn⟩
    exact (hp.pow_le_iff hm).mp (hxm.trans hap)
  · rw [le_iff_forall_isCompactElement]
    intro c hc hcle
    by_contra hcnot
    have hpow_not : ∀ n : ℕ, ¬ c ^ n ≤ a := by
      intro n hcn
      exact hcnot (le_sSup ⟨hc, n, hcn⟩)
    let S : Set L := { x : L | a ≤ x ∧ ∀ n : ℕ, ¬ c ^ n ≤ x }
    have haS : a ∈ S := ⟨le_rfl, hpow_not⟩
    have hz :=
      zorn_le_nonempty₀ S
        (fun C hCS hC y hy => by
          refine ⟨sSup C, ⟨(hCS hy).1.trans (le_sSup hy), ?_⟩, fun z hz => le_sSup hz⟩
          intro n hcn
          have hpowc : IsCompactElement (c ^ n) := IsCLattice.isCompactElement_pow hc n
          rw [isCompactElement_iff_le_of_directed_sSup_le] at hpowc
          obtain ⟨z, hzC, hcz⟩ := hpowc C ⟨y, hy⟩ hC.directedOn hcn
          exact (hCS hzC).2 n hcz)
        a haS
    obtain ⟨p, hap, hmax⟩ := hz
    have hp_ne_top : p ≠ ⊤ := by
      intro htop
      apply hmax.prop.2 0
      rw [htop]
      exact le_top
    have hp_prime : IsPrimeElement p := by
      rw [isPrimeElement_iff_compact]
      refine ⟨hp_ne_top, fun x y hx hy hxy => ?_⟩
      by_contra! hnot
      have hpx_not : p ⊔ x ∉ S := fun hmem =>
        hnot.1 (le_sup_right.trans (hmax.2 hmem le_sup_left))
      have hpy_not : p ⊔ y ∉ S := fun hmem =>
        hnot.2 (le_sup_right.trans (hmax.2 hmem le_sup_left))
      have hpx_pow : ∃ n : ℕ, c ^ n ≤ p ⊔ x := by
        by_contra! h
        exact hpx_not ⟨hap.trans le_sup_left, h⟩
      have hpy_pow : ∃ m : ℕ, c ^ m ≤ p ⊔ y := by
        by_contra! h
        exact hpy_not ⟨hap.trans le_sup_left, h⟩
      obtain ⟨n, hn⟩ := hpx_pow
      obtain ⟨m, hm⟩ := hpy_pow
      have hnm : c ^ (n + m) ≤ p := by
        calc
          c ^ (n + m) = c ^ n * c ^ m := pow_add c n m
          _ ≤ (p ⊔ x) * (p ⊔ y) := mul_mono hn hm
          _ = (p * p ⊔ p * y) ⊔ (x * p ⊔ x * y) := by
            rw [sup_mul_distrib, mul_sup_distrib, mul_sup_distrib]
          _ ≤ p :=
            sup_le (sup_le (mul_le_left p p) (mul_le_left p y))
              (sup_le (mul_le_right x p) hxy)
      exact hmax.prop.2 (n + m) hnm
    have hcp : c ≤ p := hcle.trans (sInf_le ⟨hp_prime, hap⟩)
    exact hmax.prop.2 1 (by simpa using hcp)

/-- `Lemma 2.18` (``, Fuchs–Reis Lemma 2.5): Radical as the meet of minimal prime
elements over `a`. -/
theorem latticeRadical_eq_sInf_isMinimalPrimeOver (a : L) :
    latticeRadical a = sInf { p : L | IsMinimalPrimeOver a p } := by
  rw [latticeRadical_eq_sInf_isPrimeElement_ge]
  refine le_antisymm ?_ ?_
  · exact le_sInf fun p hp => sInf_le hp.1
  · refine le_sInf ?_
    rintro p ⟨hp, hap⟩
    obtain ⟨q, hq, hqp⟩ := exists_isMinimalPrimeOver_le hp hap
    exact (sInf_le hq).trans hqp

/-- In any $c$-lattice `L`, `√⊥ = sInf (primeElements L) = sInf (minimalPrimeElements L)`. -/
theorem latticeRadical_bot_eq_sInf_primeElements :
    latticeRadical (⊥ : L) = sInf (primeElements L) := by
  rw [latticeRadical_eq_sInf_isPrimeElement_ge]
  congr 1
  ext p
  simp

omit [IsCLattice L] in
theorem sInf_primeElements_eq_sInf_minimalPrimeElements :
    sInf (primeElements L) = sInf (minimalPrimeElements L) := by
  refine le_antisymm ?_ ?_
  · exact le_sInf fun p hp => sInf_le hp.prop
  · refine le_sInf fun p hp => ?_
    obtain ⟨q, hq, hqp⟩ := exists_isMinimalPrimeElement_le hp
    exact (sInf_le hq).trans hqp

/-- `Theorem 2.17` (``), `(1) ↔ (2)`: Let `L` be a $c$-lattice and `j = sInf P` where
`P` is the set of all prime elements of `L`. Then there exists an `(j]`-element in `L` if and only
if `j` is a prime element of `L`. -/
theorem exists_isXElement_Iic_sInf_primes_iff_isPrimeElement :
    (∃ i : L, IsXElement (Set.Iic (sInf (primeElements L))) i) ↔
      IsPrimeElement (sInf (primeElements L)) := by
  set j := sInf (primeElements L)
  constructor
  · rintro ⟨i₀, hi₀⟩
    obtain ⟨m₀, hm₀, -⟩ := exists_isMaximalElement_ge hi₀.ne_top
    have hj_ne_top : j ≠ ⊤ := by
      intro htop
      exact hm₀.1 (top_le_iff.mp (htop ▸ sInf_le hm₀.isPrimeElement))
    let β : Set L := { x : L | IsXElement (Set.Iic j) x }
    have hz :=
      zorn_le_nonempty₀ β
        (fun C hCβ hC y hy => by
          refine ⟨sSup C, ?_, fun z hz => le_sSup hz⟩
          have hsup_le_j : sSup C ≤ j :=
            sSup_le fun z hz => (hCβ hz).Iic_subset le_rfl
          have hsup_ne_top : sSup C ≠ ⊤ := fun htop =>
            hj_ne_top (top_le_iff.mp (htop ▸ hsup_le_j))
          change IsXElement (Set.Iic j) (sSup C)
          rw [isXElement_Iic_iff_forall_compact hsup_ne_top]
          intro a b ha hb hab haj
          have habc : IsCompactElement (a * b) := IsCLattice.isCompactElement_mul ha hb
          rw [isCompactElement_iff_le_of_directed_sSup_le] at habc
          obtain ⟨z, hzC, habz⟩ := habc C ⟨y, hy⟩ hC.directedOn hab
          exact ((hCβ hzC).le_of_mul_le habz haj).trans (le_sSup hzC))
        i₀ hi₀
    obtain ⟨w, -, hmax⟩ := hz
    have hw_prime : IsPrimeElement w := isPrimeElement_of_maximal_isXElement hmax
    have hjw : j ≤ w := sInf_le hw_prime
    have hwj : w ≤ j := hmax.prop.Iic_subset le_rfl
    rwa [le_antisymm hjw hwj]
  · intro hj
    exact ⟨j, (isXElement_Iic_iff_eq_of_isPrimeElement hj le_rfl).mpr rfl⟩

omit [IsCLattice L] in
/-- `Theorem 2.17` (``), "Moreover" part: When `Min(L)` is finite (and in fact even
without finiteness via `ExistsUnique`), `(2)` is equivalent to `|Min(L)| = 1`
(`(minimalPrimeElements L).ncard = 1`). -/
theorem isPrimeElement_sInf_primes_iff_ncard_minimalPrimeElements_eq_one
    (hfin : (minimalPrimeElements L).Finite) :
    IsPrimeElement (sInf (primeElements L)) ↔ (minimalPrimeElements L).ncard = 1 := by
  set j := sInf (primeElements L)
  rw [Set.ncard_eq_one]
  constructor
  · intro hj
    obtain ⟨q₀, hq₀, hq₀j⟩ := exists_isMinimalPrimeElement_le hj
    have hjq₀ : j = q₀ := le_antisymm (sInf_le hq₀.1) hq₀j
    refine ⟨j, ?_⟩
    ext q
    simp only [mem_minimalPrimeElements_iff, Set.mem_singleton_iff]
    constructor
    · intro hq
      exact (hq.2 hj (sInf_le hq.1)).antisymm (sInf_le hq.1)
    · rintro rfl
      rwa [hjq₀]
  · rintro ⟨q₀, hmin_eq⟩
    have hq₀_min : IsMinimalPrimeElement q₀ := by
      have hmem : q₀ ∈ minimalPrimeElements L := by simp [hmin_eq]
      exact hmem
    have hjeq : j = q₀ := by
      have hmin_inf : j = sInf (minimalPrimeElements L) :=
        sInf_primeElements_eq_sInf_minimalPrimeElements
      rw [hmin_inf, hmin_eq, sInf_singleton]
    have _ := hfin
    rw [hjeq]
    exact hq₀_min.1

/-- `Theorem 2.17` (``), combined equivalence under
`(minimalPrimeElements L).Finite`. -/
theorem exists_isXElement_Iic_sInf_primes_iff_ncard_minimalPrimeElements_eq_one
    (hfin : (minimalPrimeElements L).Finite) :
    (∃ i : L, IsXElement (Set.Iic (sInf (primeElements L))) i) ↔
      (minimalPrimeElements L).ncard = 1 :=
  exists_isXElement_Iic_sInf_primes_iff_isPrimeElement.trans
    (isPrimeElement_sInf_primes_iff_ncard_minimalPrimeElements_eq_one hfin)

/-- `Lemma 2.19` (``): Let `L` be a $c$-lattice and `j = sInf (primeElements L)`. Then
a proper element `i` is an `(j]`-element of `L` if and only if `i` is a primary element of `L` and
`√i = j`. -/
theorem isXElement_Iic_sInf_primes_iff_isPrimaryElement_and_radical_eq {i : L} (hi : i ≠ ⊤) :
    IsXElement (Set.Iic (sInf (primeElements L))) i ↔
      IsPrimaryElement i ∧ latticeRadical i = sInf (primeElements L) := by
  set j := sInf (primeElements L)
  constructor
  · intro hX
    have hj_prime : IsPrimeElement j :=
      exists_isXElement_Iic_sInf_primes_iff_isPrimeElement.mp ⟨i, hX⟩
    have hij : i ≤ j := hX.Iic_subset le_rfl
    have hrad_le : latticeRadical i ≤ j := by
      calc
        latticeRadical i ≤ latticeRadical j := latticeRadical_mono hij
        _ = j := hj_prime.latticeRadical_eq
    have hj_le_rad : j ≤ latticeRadical i := by
      change sInf (primeElements L) ≤ latticeRadical i
      rw [← latticeRadical_bot_eq_sInf_primeElements]
      exact latticeRadical_mono bot_le
    have hrad : latticeRadical i = j := le_antisymm hrad_le hj_le_rad
    refine ⟨⟨hi, fun a b hab => ?_⟩, hrad⟩
    by_cases hbj : b ≤ j
    · exact Or.inr (hrad ▸ hbj)
    · exact Or.inl (hX.le_of_mul_le (mul_comm a b ▸ hab) hbj)
  · rintro ⟨hprim, hrad⟩
    refine ⟨hi, fun a b hab ha => ?_⟩
    have hba : b * a ≤ i := mul_comm a b ▸ hab
    rcases hprim.2 hba with hbi | harad
    · exact hbi
    · exact (ha (hrad ▸ harad)).elim

/-- `Lemma 2.20` (``): Let `L` be a $c$-lattice and `j = jacobsonRadical L`
(`sInf (maximalElements L)`). Then a proper element `i` is an `(j]`-element of `L` if and only if:
`(∀ a b, a * b ≤ i → a ≤ i ∨ b ≤ m)` and `m = j`, where
`m = sInf { μ ∈ maximalElements L | i ≤ μ }`. -/
theorem isXElement_Iic_jacobsonRadical_iff {i : L} (hi : i ≠ ⊤) :
    IsXElement (Set.Iic (jacobsonRadical L)) i ↔
      let m := sInf { μ : L | IsMaximalElement μ ∧ i ≤ μ }
      (∀ ⦃a b : L⦄, a * b ≤ i → a ≤ i ∨ b ≤ m) ∧ m = jacobsonRadical L := by
  dsimp only
  set j := jacobsonRadical L
  set m := sInf { μ : L | IsMaximalElement μ ∧ i ≤ μ }
  constructor
  · intro hX
    have hij : i ≤ j := hX.Iic_subset le_rfl
    have hmj : m = j := by
      refine le_antisymm ?_ ?_
      · refine le_sInf fun μ hμ => sInf_le ⟨hμ, hij.trans (sInf_le hμ)⟩
      · exact le_sInf fun μ hμ => sInf_le hμ.1
    refine ⟨fun a b hab => ?_, hmj⟩
    by_cases hbm : b ≤ m
    · exact Or.inr hbm
    · have hbj : b ∉ Set.Iic j := by rwa [Set.mem_Iic, ← hmj]
      exact Or.inl (hX.le_of_mul_le (mul_comm a b ▸ hab) hbj)
  · rintro ⟨hmul, hmj⟩
    refine ⟨hi, fun a b hab ha => ?_⟩
    have hba : b * a ≤ i := mul_comm a b ▸ hab
    rcases hmul hba with hbi | ham
    · exact hbi
    · exact (ha (hmj ▸ ham)).elim

/-- `Definition 2.22` (``): Let `X` be an $M$-closed subset of a $c$-lattice `L`. A
non-empty subset `A ⊆ L_*` with `(L_* \ X) ⊆ A` is an *`X`-multiplicatively closed subset* of `L`
if `a₁ ∈ L_* \ X` and `a₂ ∈ A` imply `a₁ * a₂ ∈ A`. -/
def IsXMultiplicativelyClosed (X A : Set L) : Prop :=
  A.Nonempty ∧
    A ⊆ compactElements L ∧
    compactElements L \ X ⊆ A ∧
    ∀ ⦃a₁ a₂ : L⦄, a₁ ∈ compactElements L \ X → a₂ ∈ A → a₁ * a₂ ∈ A

/-- `Lemma 2.24` (``), forward direction: If `i` is an `X`-element of a $c$-lattice
`L`, then `L_* \ (i]` is an `X`-multiplicatively closed subset of `L`. -/
theorem IsXElement.isXMultiplicativelyClosed_compactElements_diff_Iic {X : Set L} {i : L}
    (hi : IsXElement X i) :
    IsXMultiplicativelyClosed X (compactElements L \ Set.Iic i) := by
  refine ⟨⟨⊤, IsCLattice.isCompactElement_top, fun h => hi.ne_top (top_le_iff.mp h)⟩,
    Set.sdiff_subset, Set.sdiff_subset_sdiff_right hi.Iic_subset, ?_⟩
  rintro a b ⟨ha_comp, haX⟩ ⟨hb_comp, hbi⟩
  refine ⟨IsCLattice.isCompactElement_mul ha_comp hb_comp, fun hab => ?_⟩
  exact hbi (hi.le_of_mul_le hab haX)

/-- `Lemma 2.24` (``), converse for `X = (j]` in a $c$-lattice `L`: A proper element
`i` is an `(j]`-element if and only if `L_* \ (i]` is an `(j]`-multiplicatively closed subset of
`L`. -/
theorem isXElement_Iic_iff_isXMultiplicativelyClosed_compactElements_diff_Iic {j i : L}
    (hi : i ≠ ⊤) :
    IsXElement (Set.Iic j) i ↔
      IsXMultiplicativelyClosed (Set.Iic j) (compactElements L \ Set.Iic i) := by
  refine ⟨IsXElement.isXMultiplicativelyClosed_compactElements_diff_Iic, fun hA => ?_⟩
  rw [isXElement_Iic_iff_forall_compact hi]
  intro a b ha hb hab haj
  by_contra hbi
  have hmem : a * b ∈ compactElements L \ Set.Iic i := hA.2.2.2 ⟨ha, haj⟩ ⟨hb, hbi⟩
  exact hmem.2 hab

/-- `Lemma 2.24` (``), converse on a compact multiplicative lattice `K`: For any
subset `X` and proper element `i`, `i` is an `X`-element iff `K_* \ (i]` is `X`-multiplicatively
closed. -/
theorem isXElement_iff_isXMultiplicativelyClosed_of_isCompactLattice {K : Type*}
    [CompleteLattice K] [CommMonoid K] [IsCompactLattice K] {X : Set K} {i : K} (hi : i ≠ ⊤) :
    IsXElement X i ↔ IsXMultiplicativelyClosed X (compactElements K \ Set.Iic i) := by
  let _ : IsCLattice K := IsCompactLattice.toIsCLattice
  refine ⟨IsXElement.isXMultiplicativelyClosed_compactElements_diff_Iic, fun hA => ⟨hi, ?_⟩⟩
  intro a b hab haX
  by_contra hbi
  have ha_comp : a ∈ compactElements K := IsCompactLattice.isCompactElement_all a
  have hb_comp : b ∈ compactElements K := IsCompactLattice.isCompactElement_all b
  exact (hA.2.2.2 ⟨ha_comp, haX⟩ ⟨hb_comp, hbi⟩).2 hab

/-- `Theorem 2.25` (``): Let `j` be a proper element of a $c$-lattice `L` and
`X = (j]`. Suppose `a ∈ L` and `t ≰ a` for all `t ∈ A`, where `A` is an `X`-multiplicatively closed
subset of `L`. Then there exists an `X`-element `i` of `L` with `a ≤ i` that is maximal with
respect to `∀ t ∈ A, t ≰ i`. -/
theorem exists_isXElement_Iic_maximal_disjoint {j a : L} (_hj : j ≠ ⊤) {A : Set L}
    (hA : IsXMultiplicativelyClosed (Set.Iic j) A) (ha : ∀ t ∈ A, ¬ t ≤ a) :
    ∃ i : L, IsXElement (Set.Iic j) i ∧ Maximal (fun c : L => a ≤ c ∧ ∀ t ∈ A, ¬ t ≤ c) i := by
  let R : Set L := { c : L | a ≤ c ∧ ∀ t ∈ A, ¬ t ≤ c }
  have hz :=
    zorn_le_nonempty₀ R
      (fun C hCR hC y hy => by
        refine ⟨sSup C, ⟨(hCR hy).1.trans (le_sSup hy), ?_⟩, fun z hz => le_sSup hz⟩
        intro t htA htle
        have htc : IsCompactElement t := hA.2.1 htA
        rw [isCompactElement_iff_le_of_directed_sSup_le] at htc
        obtain ⟨d, hdC, htd⟩ := htc C ⟨y, hy⟩ hC.directedOn htle
        exact (hCR hdC).2 t htA htd)
      a ⟨le_rfl, ha⟩
  obtain ⟨i, -, hmax⟩ := hz
  obtain ⟨t₀, ht₀A⟩ := hA.1
  have hi_ne_top : i ≠ ⊤ := fun htop => hmax.prop.2 t₀ ht₀A (htop ▸ le_top)
  refine ⟨i, ?_, hmax⟩
  rw [isXElement_Iic_iff_forall_compact hi_ne_top]
  intro x y hx hy hxy hxj
  by_contra hyi
  have hy_col : y ≤ latticeColon i x := mul_le_iff_right_le_latticeColon.mp hxy
  have hcol_not_le : ¬ latticeColon i x ≤ i := fun hle => hyi (hy_col.trans hle)
  have hcol_not_R : latticeColon i x ∉ R := fun hmem =>
    hcol_not_le (hmax.2 hmem (self_le_latticeColon i x))
  have hex_t : ∃ t₁ ∈ A, t₁ ≤ latticeColon i x := by
    by_contra! hno
    exact hcol_not_R ⟨hmax.prop.1.trans (self_le_latticeColon i x), hno⟩
  obtain ⟨t₁, ht₁A, ht₁_col⟩ := hex_t
  have hxt₁_A : x * t₁ ∈ A := hA.2.2.2 ⟨hx, hxj⟩ ht₁A
  have hxt₁_le : x * t₁ ≤ i := mul_le_iff_right_le_latticeColon.mpr ht₁_col
  exact hmax.prop.2 (x * t₁) hxt₁_A hxt₁_le

/-- `Theorem 2.26` (``): Let `K` be a compact multiplicative lattice and `X` be an
$M$-closed subset of `K`. Suppose `a ∈ K` and `t ≰ a` for all `t ∈ A`, where `A` is an
`X`-multiplicatively closed subset of `K`. Then there exists an `X`-element `i` of `K` with `a ≤ i`
that is maximal with respect to `∀ t ∈ A, t ≰ i`. -/
theorem exists_isXElement_maximal_disjoint_of_isCompactLattice {K : Type*}
    [CompleteLattice K] [CommMonoid K] [IsCompactLattice K] {X A : Set K} (_hX : IsMClosed X)
    {a : K} (hA : IsXMultiplicativelyClosed X A) (ha : ∀ t ∈ A, ¬ t ≤ a) :
    ∃ i : K, IsXElement X i ∧ Maximal (fun c : K => a ≤ c ∧ ∀ t ∈ A, ¬ t ≤ c) i := by
  let R : Set K := { c : K | a ≤ c ∧ ∀ t ∈ A, ¬ t ≤ c }
  have hz :=
    zorn_le_nonempty₀ R
      (fun C hCR hC y hy => by
        refine ⟨sSup C, ⟨(hCR hy).1.trans (le_sSup hy), ?_⟩, fun z hz => le_sSup hz⟩
        intro t htA htle
        have htc : IsCompactElement t := hA.2.1 htA
        rw [isCompactElement_iff_le_of_directed_sSup_le] at htc
        obtain ⟨d, hdC, htd⟩ := htc C ⟨y, hy⟩ hC.directedOn htle
        exact (hCR hdC).2 t htA htd)
      a ⟨le_rfl, ha⟩
  obtain ⟨i, -, hmax⟩ := hz
  obtain ⟨t₀, ht₀A⟩ := hA.1
  have hi_ne_top : i ≠ ⊤ := fun htop => hmax.prop.2 t₀ ht₀A (htop ▸ le_top)
  refine ⟨i, ⟨hi_ne_top, ?_⟩, hmax⟩
  intro x y hxy hxX
  by_contra hyi
  have hy_col : y ≤ latticeColon i x := mul_le_iff_right_le_latticeColon.mp hxy
  have hcol_not_le : ¬ latticeColon i x ≤ i := fun hle => hyi (hy_col.trans hle)
  have hcol_not_R : latticeColon i x ∉ R := fun hmem =>
    hcol_not_le (hmax.2 hmem (self_le_latticeColon i x))
  have hex_t : ∃ t₁ ∈ A, t₁ ≤ latticeColon i x := by
    by_contra! hno
    exact hcol_not_R ⟨hmax.prop.1.trans (self_le_latticeColon i x), hno⟩
  obtain ⟨t₁, ht₁A, ht₁_col⟩ := hex_t
  have hxt₁_A : x * t₁ ∈ A :=
    hA.2.2.2 ⟨IsCompactLattice.isCompactElement_all x, hxX⟩ ht₁A
  have hxt₁_le : x * t₁ ≤ i := mul_le_iff_right_le_latticeColon.mpr ht₁_col
  exact hmax.prop.2 (x * t₁) hxt₁_A hxt₁_le

end CLatticeTheory

end Papers.arxiv_2101_06667
