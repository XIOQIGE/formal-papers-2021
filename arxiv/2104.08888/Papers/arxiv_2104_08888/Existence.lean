module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surdive Atamewoue Tsafack, Ogadoa
   Amassayoga, Babatunde Onasanya, Yuming Feng, "Existence theorem of finite Krasner
   hyperfields", arXiv:2104.08888 (v1), https://arxiv.org/abs/2104.08888. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Hyperstructure.Product
public import Papers.arxiv_2104_08888.Preliminaries
public import Papers.arxiv_2104_08888.Examples
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Group.TypeTags.Finite

import Mathlib.FieldTheory.Finite.Basic

/-!
# Existence and Non-Uniqueness of Finite Krasner Hyperfields (`arXiv:2104.08888`, Section 3)

This module formalizes Section 3 of Surdive Atamewoue Tsafack, Ogadoa Amassayoga, Babatunde O.
Onasanya, and Yuming Feng, *"Existence theorem of finite Krasner hyperfields"*
(`arXiv:2104.08888v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Theorem 3.1 (`lines 187–189`): Existence of finite Krasner hyperfields of order `n ≥ 2`**:
   Proved constructively under standard Lean axioms in two complementary ways:
   - via `WeakHyperfield (Multiplicative (ZMod (n - 1)))` (`exists_finite_krasnerHyperfield` and
     the raw-predicate form `exists_finite_isKrasnerHyperfield`), giving a concrete finite Krasner
     hyperfield of cardinality `n` for every `n ≥ 2`;
   - via Krasner multiplicative quotients `ZMod p / N` of prime fields
     (`exists_finite_krasnerQuotient`), using Dirichlet's theorem on primes `p ≡ 1 [MOD (n - 1)]`.
2. **Product construction in the proof of Theorem 3.1 (`lines 191–270`)**:
   - **Valid commutative Krasner hyperring structure (`lines 201–268`)**: for any two commutative
     unital Krasner hyperrings (in particular discrete or Massouros finite fields `F` and `K`),
     `KrasnerProd F K` carries a genuine `CommKrasnerHyperring` structure whose operations match
     the coordinatewise indexed union `(a, b) ⊕ (c, d) = ⋃ i ∈ a ⊕ c, ⋃ j ∈ b ⊕ d, {(i, j)}` and
     coordinatewise multiplication `(a, b) * (c, d) = (a * c, b * d)` (`prodCommKrasnerHyperring`,
     `prod_hadd_formula`, `prod_isCommKrasnerHyperring`, `prod_fields_isCommKrasnerHyperring`).
   - **Product-group non-hyperfield obstruction (`line 269`)**: whenever `F` and `K` are nontrivial
     (such as any two fields), `(1, 0) * (0, 1) = (0, 0)`, so `(F × K) \ {(0, 0)}` is neither
     closed under multiplication (`prod_not_mul_closed_ne_zero`) nor a multiplicative group, and
     `KrasnerProd F K` fails `IsKrasnerHyperfield` and admits no `KrasnerHyperfield` structure
     extending its product multiplication (`prod_not_krasnerHyperfield`), witnessed concretely by
     `ZMod 2 × ZMod 3` of order `6` (`prod_zmod2_zmod3_counterexample`).
3. **Remark 3.2 (`lines 272–286`): Non-uniqueness up to isomorphism**:
   Proves `exists_nonIso_same_card` for every integer `n ≥ 2`, together with explicit order-2,
   order-3, and order-5 non-isomorphism witnesses (`discrete_zmod2_not_iso_weakHyperfield`,
   `discrete_zmod3_not_iso_weakHyperfield`, `fiveElt_not_iso_zmod5`,
   `fiveElt_not_iso_weakHyperfield`, `fiveElt_not_iso_fullNonzeroHyperfield`).

## Main declarations

- `Papers.arxiv_2104_08888.exists_finite_krasnerHyperfield`,
  `Papers.arxiv_2104_08888.exists_finite_isKrasnerHyperfield`,
  `Papers.arxiv_2104_08888.exists_finite_krasnerQuotient`: Theorem 3.1 (finite Krasner
  hyperfields of every order `n ≥ 2`).
- `Papers.arxiv_2104_08888.prodCommKrasnerHyperring`,
  `Papers.arxiv_2104_08888.prod_hadd_formula`,
  `Papers.arxiv_2104_08888.prod_isCommKrasnerHyperring`,
  `Papers.arxiv_2104_08888.prod_fields_isCommKrasnerHyperring`,
  `Papers.arxiv_2104_08888.prod_not_mul_closed_ne_zero`,
  `Papers.arxiv_2104_08888.prod_not_krasnerHyperfield`,
  `Papers.arxiv_2104_08888.prod_zmod2_zmod3_counterexample`: validity of parts (i)–(vii) and
  distributivity on `F × K`, alongside the `line 269` obstruction.
- `Papers.arxiv_2104_08888.exists_nonIso_same_card`,
  `Papers.arxiv_2104_08888.discrete_zmod2_not_iso_weakHyperfield`,
  `Papers.arxiv_2104_08888.discrete_zmod3_not_iso_weakHyperfield`,
  `Papers.arxiv_2104_08888.fiveElt_not_iso_zmod5`,
  `Papers.arxiv_2104_08888.fiveElt_not_iso_weakHyperfield`,
  `Papers.arxiv_2104_08888.fiveElt_not_iso_fullNonzeroHyperfield`: Remark 3.2 non-uniqueness
  theorems and explicit order-2, order-3, and order-5 witnesses.

## Source correspondence

- Source file:
  `The_Existence_theorem_of_finite_Krasner_hyperfields2.tex`
  - Theorem 3.1 (`lines 187–189`): `exists_finite_krasnerHyperfield`,
    `exists_finite_isKrasnerHyperfield`, `exists_finite_krasnerQuotient`.
  - Proof steps (i)–(vii) and distributivity (`lines 191–268`): `prodCommKrasnerHyperring`,
    `prod_hadd_formula`, `prod_isCommKrasnerHyperring`, `prod_fields_isCommKrasnerHyperring`.
  - Proof step `line 269` (cartesian product of nonzero elements):
    `prod_not_mul_closed_ne_zero`, `prod_not_krasnerHyperfield`,
    `prod_zmod2_zmod3_counterexample`.
  - Remark 3.2 (`lines 272–286`): `exists_nonIso_same_card`,
    `discrete_zmod2_not_iso_weakHyperfield`, `discrete_zmod3_not_iso_weakHyperfield`,
    `fiveElt_not_iso_zmod5`, `fiveElt_not_iso_weakHyperfield`,
    `fiveElt_not_iso_fullNonzeroHyperfield`.

## Formalization notes

- The proof of Theorem 3.1 (`line 269`) asserts that `((F × K) \ {(0_F, 0_K)}, ·, (1_F, 1_K))` is
  a group because `F \ {0_F}` and `K \ {0_K}` are groups. For any two nontrivial Krasner hyperrings
  (in particular any two finite fields `F, K`), `(1_F, 0_K)` and `(0_F, 1_K)` are nonzero yet
  multiply to `(0_F, 0_K)` (`prod_not_mul_closed_ne_zero`, `prod_not_krasnerHyperfield`,
  `prod_zmod2_zmod3_counterexample`). Theorem 3.1 itself remains true and is proved directly via
  `WeakHyperfield` and `KrasnerQuotient`; see `Papers/arxiv_2104_08888/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2104_08888

/-! ### Section 3.1: Theorem 3.1 — Finite Krasner Hyperfields of Every Order `n ≥ 2` -/

/-- **Theorem 3.1** (`lines 187–189`): for every natural number `n ≥ 2`, there exists a finite
Krasner hyperfield of cardinality `n` (constructed via `WeakHyperfield`). -/
theorem exists_finite_krasnerHyperfield (n : ℕ) (hn : 2 ≤ n) :
    ∃ (K : Type) (_ : Fintype K) (_ : KrasnerHyperfield K), Fintype.card K = n :=
  KrasnerHyperfield.exists_finite_card_eq n hn

/-- **Theorem 3.1** (raw-predicate form): for every natural number `n ≥ 2`, there exists a finite
carrier `K` of cardinality `n` satisfying `Papers.arxiv_2104_08888.IsKrasnerHyperfield K`. -/
theorem exists_finite_isKrasnerHyperfield (n : ℕ) (hn : 2 ≤ n) :
    ∃ (K : Type) (_ : Fintype K) (_ : HyperAdd K) (_ : Mul K),
      Fintype.card K = n ∧ IsKrasnerHyperfield K := by
  obtain ⟨K, hfin, hK, hcard⟩ := exists_finite_krasnerHyperfield n hn
  let _ := hfin
  let _ := hK
  exact ⟨K, hfin, inferInstance, inferInstance, hcard,
    krasnerHyperfield_to_isKrasnerHyperfield K⟩

/-- **Theorem 3.1** (Krasner quotient realization): for every natural number `n ≥ 2`, there exists
a prime finite field `ZMod p` and a subgroup `N ≤ (ZMod p)ˣ` such that `KrasnerQuotient N` is a
finite Krasner hyperfield of cardinality `n`. -/
theorem exists_finite_krasnerQuotient (n : ℕ) (hn : 2 ≤ n) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (N : Subgroup (ZMod p)ˣ)
      (_ : Fintype (KrasnerQuotient N)) (_ : KrasnerHyperfield (KrasnerQuotient N)),
      Fintype.card (KrasnerQuotient N) = n := by
  obtain ⟨p, hp, N, hfin, hcard⟩ := KrasnerQuotient.exists_finite_card_eq n hn
  let _ := hp
  exact ⟨p, hp, N, hfin, inferInstance, hcard⟩

/-! ### Section 3.2: Cartesian Product `F × K` — Valid Hyperring Structure vs. Non-Hyperfield -/

/-- Commutative unital Krasner hyperring structure on `KrasnerProd F K` for any two finite fields
`F` and `K` viewed as discrete (or Massouros) Krasner hyperfields (`lines 193–268`). -/
@[instance_reducible] def prodCommKrasnerHyperring (F K : Type*) [Field F] [Field K] :
    CommKrasnerHyperring (KrasnerProd (DiscreteHyper F) (DiscreteHyper K)) :=
  KrasnerProd.instCommKrasnerHyperring

/-- Indexed-union formula (`line 194`) for binary hyperaddition on `KrasnerProd R S`:
`(a, b) ⊕ (c, d) = ⋃ i ∈ a ⊕ c, ⋃ j ∈ b ⊕ d, {(i, j)}`. -/
theorem prod_hadd_formula {R S : Type*} [HyperAdd R] [HyperAdd S] (a c : R) (b d : S) :
    HyperAdd.hadd (⟨a, b⟩ : KrasnerProd R S) ⟨c, d⟩ =
      ⋃ i ∈ HyperAdd.hadd a c, ⋃ j ∈ HyperAdd.hadd b d, {⟨i, j⟩} :=
  KrasnerProd.hadd_mk_eq_biUnion a c b d

/-- Parts (i)–(vii) and distributivity (`lines 201–268`) hold in `IsCommKrasnerHyperring` form for
the Cartesian product of any two `CommKrasnerHyperring`s (including discrete or Massouros
hyperfields of finite fields). -/
theorem prod_isCommKrasnerHyperring {R S : Type*} [CommKrasnerHyperring R]
    [CommKrasnerHyperring S] : IsCommKrasnerHyperring (KrasnerProd R S) :=
  commKrasnerHyperring_to_isCommKrasnerHyperring (KrasnerProd R S)

/-- Specialization of `prod_isCommKrasnerHyperring` to the two-field setup of `lines 192–268`,
for both `DiscreteHyper` and `MassourosHyperfield` encodings of fields `F` and `K`. -/
theorem prod_fields_isCommKrasnerHyperring (F K : Type*) [Field F] [Field K] :
    IsCommKrasnerHyperring (KrasnerProd (DiscreteHyper F) (DiscreteHyper K)) ∧
      IsCommKrasnerHyperring (KrasnerProd (MassourosHyperfield F) (MassourosHyperfield K)) :=
  ⟨prod_isCommKrasnerHyperring, prod_isCommKrasnerHyperring⟩

/-- Obstruction at `line 269`: for any two fields `F` and `K` (or any two nontrivial Krasner
hyperrings), `(F × K) \ {(0, 0)}` is not closed under componentwise multiplication because
`(1, 0) * (0, 1) = (0, 0)`. -/
theorem prod_not_mul_closed_ne_zero (R S : Type*) [MulZeroOneClass R] [MulZeroOneClass S]
    [Nontrivial R] [Nontrivial S] :
    ¬ ∀ x ∈ ({p : KrasnerProd R S | p ≠ 0} : Set (KrasnerProd R S)),
      ∀ y ∈ ({p : KrasnerProd R S | p ≠ 0} : Set (KrasnerProd R S)),
        x * y ∈ ({p : KrasnerProd R S | p ≠ 0} : Set (KrasnerProd R S)) :=
  KrasnerProd.not_mul_closed_ne_zero

/-- Obstruction at `line 269`: for any two fields `F` and `K` (viewed via `DiscreteHyper` or
`MassourosHyperfield`), `KrasnerProd` fails `Papers.arxiv_2104_08888.IsKrasnerHyperfield` and
admits no `KrasnerHyperfield` structure extending its canonical `CommKrasnerHyperring`
multiplication. -/
theorem prod_not_krasnerHyperfield (R S : Type*) [CommKrasnerHyperring R]
    [CommKrasnerHyperring S] [Nontrivial R] [Nontrivial S] :
    ¬ IsKrasnerHyperfield (KrasnerProd R S) ∧
      IsEmpty {h : KrasnerHyperfield (KrasnerProd R S) //
        h.toCommKrasnerHyperring = KrasnerProd.instCommKrasnerHyperring} := by
  refine ⟨fun hK ↦ ?_, KrasnerProd.isEmpty_krasnerHyperfield⟩
  rcases hK with ⟨_, _, _, z₀, u₁, hz₀_l, _, _, _, _, _, _, _, _, hclosed, _⟩
  have hz₀_eq : (0 : KrasnerProd R S) = z₀ := by
    have hmem : (0 : KrasnerProd R S) ∈ ({z₀} : Set (KrasnerProd R S)) := by
      rw [← Polygroup.zero_hadd z₀, AddCanonicalHypergroup.hadd_comm, hz₀_l]
      exact Set.mem_singleton 0
    exact Set.mem_singleton_iff.mp hmem
  subst hz₀_eq
  have h10 : (⟨1, 0⟩ : KrasnerProd R S) ≠ 0 := KrasnerProd.one_zero_ne_zero
  have h01 : (⟨0, 1⟩ : KrasnerProd R S) ≠ 0 := KrasnerProd.zero_one_ne_zero
  exact hclosed ⟨1, 0⟩ ⟨0, 1⟩ h10 h01 KrasnerProd.mul_one_zero_zero_one

/-- Concrete `6`-element counterexample to `line 269` using the two smallest finite fields `ZMod 2`
and `ZMod 3`: `KrasnerProd (DiscreteHyper (ZMod 2)) (DiscreteHyper (ZMod 3))` is a 6-element
commutative Krasner hyperring with nonzero zero divisors `(1, 0) * (0, 1) = 0`, admitting no
`KrasnerHyperfield` extension. (The same holds for `MassourosHyperfield (ZMod 2)` and
`MassourosHyperfield (ZMod 3)`.) -/
theorem prod_zmod2_zmod3_counterexample :
    Fintype.card (KrasnerProd (DiscreteHyper (ZMod 2)) (DiscreteHyper (ZMod 3))) = 6 ∧
      Fintype.card (KrasnerProd (MassourosHyperfield (ZMod 2)) (MassourosHyperfield (ZMod 3))) =
        6 ∧
      (⟨1, 0⟩ : KrasnerProd (DiscreteHyper (ZMod 2)) (DiscreteHyper (ZMod 3))) ≠ 0 ∧
      (⟨0, 1⟩ : KrasnerProd (DiscreteHyper (ZMod 2)) (DiscreteHyper (ZMod 3))) ≠ 0 ∧
      (⟨1, 0⟩ : KrasnerProd (DiscreteHyper (ZMod 2)) (DiscreteHyper (ZMod 3))) * ⟨0, 1⟩ = 0 ∧
      IsEmpty {h : KrasnerHyperfield
          (KrasnerProd (DiscreteHyper (ZMod 2)) (DiscreteHyper (ZMod 3))) //
        h.toCommKrasnerHyperring = KrasnerProd.instCommKrasnerHyperring} := by
  refine ⟨krasnerProd_discreteHyper_zmod_two_three_card, ?_, KrasnerProd.one_zero_ne_zero,
    KrasnerProd.zero_one_ne_zero, krasnerProd_discreteHyper_zmod_two_three_mul_eq_zero,
    KrasnerProd.isEmpty_krasnerHyperfield⟩
  rw [KrasnerProd.card_eq_mul, MassourosHyperfield.Fintype.card_eq,
    MassourosHyperfield.Fintype.card_eq, ZMod.card, ZMod.card]

/-! ### Section 3.3: Remark 3.2 — Non-Uniqueness of Finite Krasner Hyperfields -/

/-- **Remark 3.2** (`lines 272–286`): for every integer `n ≥ 2`, finite Krasner hyperfields of
order `n` are not unique up to isomorphism (`KrasnerEquiv`). -/
theorem exists_nonIso_same_card (n : ℕ) (hn : 2 ≤ n) :
    ∃ (K₁ K₂ : Type) (_ : Fintype K₁) (_ : Fintype K₂)
      (_ : KrasnerHyperfield K₁) (_ : KrasnerHyperfield K₂),
      Fintype.card K₁ = n ∧ Fintype.card K₂ = n ∧ IsEmpty (KrasnerEquiv K₁ K₂) :=
  KrasnerHyperfield.exists_nonIso_same_card n hn

private theorem discreteHyper_not_iso_weakHyperfield (F G : Type*) [Field F] [CommGroup G] :
    IsEmpty (KrasnerEquiv (DiscreteHyper F) (WeakHyperfield G)) := by
  refine ⟨fun e ↦ ?_⟩
  have himg : e '' HyperAdd.hadd (1 : DiscreteHyper F) 1 = HyperAdd.hadd (e 1) (e 1) :=
    e.image_hadd 1 1
  rw [e.map_one, ← DiscreteHyper.mk_one, DiscreteHyper.hadd_mk, Set.image_singleton,
    WeakHyperfield.hadd_self_of_ne_zero one_ne_zero] at himg
  have h0 : (0 : WeakHyperfield G) = e ⟨1 + 1⟩ :=
    Set.mem_singleton_iff.mp (himg.symm ▸ Set.mem_univ (0 : WeakHyperfield G))
  have h1 : (1 : WeakHyperfield G) = e ⟨1 + 1⟩ :=
    Set.mem_singleton_iff.mp (himg.symm ▸ Set.mem_univ (1 : WeakHyperfield G))
  exact zero_ne_one (h0.trans h1.symm)

/-- Explicit order-2 non-uniqueness witness for `Remark 3.2`: `DiscreteHyper (ZMod 2)` and
`WeakHyperfield Unit` both have cardinality `2` but are not isomorphic (`KrasnerEquiv`). -/
theorem discrete_zmod2_not_iso_weakHyperfield :
    Fintype.card (DiscreteHyper (ZMod 2)) = 2 ∧ Fintype.card (WeakHyperfield Unit) = 2 ∧
      IsEmpty (KrasnerEquiv (DiscreteHyper (ZMod 2)) (WeakHyperfield Unit)) :=
  ⟨by rw [DiscreteHyper.card_eq, ZMod.card],
    by rw [WeakHyperfield.Fintype.card_eq_succ, Fintype.card_unique],
    discreteHyper_not_iso_weakHyperfield (ZMod 2) Unit⟩

/-- Explicit order-3 non-uniqueness witness for `Remark 3.2`: `DiscreteHyper (ZMod 3)` and
`WeakHyperfield (Multiplicative (ZMod 2))` both have cardinality `3` but are not isomorphic. -/
theorem discrete_zmod3_not_iso_weakHyperfield :
    Fintype.card (DiscreteHyper (ZMod 3)) = 3 ∧
      Fintype.card (WeakHyperfield (Multiplicative (ZMod 2))) = 3 ∧
      IsEmpty (KrasnerEquiv (DiscreteHyper (ZMod 3)) (WeakHyperfield (Multiplicative (ZMod 2)))) :=
  ⟨by rw [DiscreteHyper.card_eq, ZMod.card],
    by rw [WeakHyperfield.Fintype.card_eq_succ, Fintype.card_multiplicative, ZMod.card],
    discreteHyper_not_iso_weakHyperfield (ZMod 3) (Multiplicative (ZMod 2))⟩

/-- `Example 2.10` (`FiveElt`) is not isomorphic to the finite field `DiscreteHyper (ZMod 5)` of
the same order `5` (since `1 ⊕ 1 = {1}` vs `1 + 1 = 2 ≠ 1` in `ZMod 5`). -/
theorem fiveElt_not_iso_zmod5 :
    Fintype.card FiveElt = 5 ∧ Fintype.card (DiscreteHyper (ZMod 5)) = 5 ∧
      IsEmpty (KrasnerEquiv FiveElt (DiscreteHyper (ZMod 5))) := by
  refine ⟨FiveElt.card_eq, by rw [DiscreteHyper.card_eq, ZMod.card], ⟨fun e ↦ ?_⟩⟩
  have himg : e '' HyperAdd.hadd (1 : FiveElt) 1 = HyperAdd.hadd (e 1) (e 1) :=
    e.image_hadd 1 1
  have h11 : HyperAdd.hadd (1 : FiveElt) 1 = {1} := FiveElt.hadd_self_of_ne_zero one_ne_zero
  rw [h11, Set.image_singleton, e.map_one, ← DiscreteHyper.mk_one, DiscreteHyper.hadd_mk,
    Set.singleton_eq_singleton_iff] at himg
  have hval : (1 : ZMod 5) = 1 + 1 := congrArg DiscreteHyper.val himg
  exact absurd hval (by decide)

/-- `Example 2.10` (`FiveElt`) is not isomorphic to `WeakHyperfield (Multiplicative (ZMod 4))` of
the same order `5` (since `1 ⊕ 1 = {1}` in `FiveElt` while `1 ⊕ 1 = Set.univ` in `WeakHyperfield`).
-/
theorem fiveElt_not_iso_weakHyperfield :
    ∃ hfin : Fintype (WeakHyperfield (Multiplicative (ZMod 4))),
      Fintype.card FiveElt = 5 ∧
        @Fintype.card _ hfin = 5 ∧
        IsEmpty (KrasnerEquiv FiveElt (WeakHyperfield (Multiplicative (ZMod 4)))) := by
  let _ : NeZero (4 : ℕ) := ⟨by decide⟩
  refine ⟨inferInstance, FiveElt.card_eq, ?_, ⟨fun e ↦ ?_⟩⟩
  · rw [WeakHyperfield.Fintype.card_eq_succ, Fintype.card_multiplicative, ZMod.card]
  · have himg : e '' HyperAdd.hadd (1 : FiveElt) 1 = HyperAdd.hadd (e 1) (e 1) :=
      e.image_hadd 1 1
    have h11 : HyperAdd.hadd (1 : FiveElt) 1 = {1} := FiveElt.hadd_self_of_ne_zero one_ne_zero
    rw [h11, Set.image_singleton, e.map_one, WeakHyperfield.hadd_self_of_ne_zero one_ne_zero]
      at himg
    have h0mem : (0 : WeakHyperfield (Multiplicative (ZMod 4))) ∈
        ({1} : Set (WeakHyperfield (Multiplicative (ZMod 4)))) := by
      rw [himg]; trivial
    exact one_ne_zero (Set.mem_singleton_iff.mp h0mem).symm

/-- `Example 2.10` (`FiveElt`) is not isomorphic to
`FullNonzeroHyperfield (Multiplicative (ZMod 4))` of the same order `5`. -/
theorem fiveElt_not_iso_fullNonzeroHyperfield :
    ∃ hfin : Fintype (FullNonzeroHyperfield (Multiplicative (ZMod 4))),
      Fintype.card FiveElt = 5 ∧
        @Fintype.card _ hfin = 5 ∧
        IsEmpty (KrasnerEquiv FiveElt (FullNonzeroHyperfield (Multiplicative (ZMod 4)))) := by
  let _ : NeZero (4 : ℕ) := ⟨by decide⟩
  refine ⟨inferInstance, FiveElt.card_eq, ?_, ⟨fun e ↦ ?_⟩⟩
  · rw [FullNonzeroHyperfield.Fintype.card_eq_succ, Fintype.card_multiplicative, ZMod.card]
  · have himg : e '' HyperAdd.hadd (1 : FiveElt) 1 = HyperAdd.hadd (e 1) (e 1) :=
      e.image_hadd 1 1
    have h11 : HyperAdd.hadd (1 : FiveElt) 1 = {1} := FiveElt.hadd_self_of_ne_zero one_ne_zero
    rw [h11, Set.image_singleton, e.map_one,
      FullNonzeroHyperfield.hadd_self_of_ne_zero one_ne_zero] at himg
    have h0mem : (0 : FullNonzeroHyperfield (Multiplicative (ZMod 4))) ∈
        ({1} : Set (FullNonzeroHyperfield (Multiplicative (ZMod 4)))) := by
      rw [himg]; trivial
    exact one_ne_zero (Set.mem_singleton_iff.mp h0mem).symm

end Papers.arxiv_2104_08888
