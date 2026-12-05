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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2101_06667.Applications
public import Papers.arxiv_2101_06667.Examples

/-!
# Boundary Counterexamples for Omitted Non-Degeneracy Preconditions

This module records compiling shared-carrier counterexamples for the two boundary non-degeneracy
omissions in `arXiv:2101.06667` (paired with their sharp repaired theorems in `XElements.lean` and
`Applications.lean`, and documented under `## Formalization Notes` in `README.md`):

1. **`Corollary 2.16` (``, `main.tex:L404-406`) at `j = ⊤`**:
   Unlike `Lemma 2.14` (``), Corollary 2.16 omits the properness condition `j ≠ ⊤` on
   `X = (j]`. When `j = ⊤`, `X = (⊤] = Set.univ` is an $M$-closed subset of any $c$-lattice `L`,
   and every maximal element `i` of `L` is vacuously an `X`-element (`a ∉ Set.univ` is impossible),
   yet `i ≠ ⊤ = j`. We prove both the general refutation (`corollary_2_16_counterexample_at_top`)
   and the concrete instantiation on `Ideal ℤ` with `i = Ideal.span {(2 : ℤ)}` and `j = ⊤`
   (`corollary_2_16_counterexample_ideal_int`).
2. **`Proposition 3.13` (`main.tex:L657-666`) on the zero ring (`Subsingleton R`, `1 = 0`)**:
   In the trivial commutative ring `ZMod 1` (`1 = 0`), there are no proper ideals (`I ≠ ⊤`), so
   condition (2) (*"every proper ideal of `R` is a $J$-ideal"*) holds vacuously, whereas condition
   (1) (`IsLocalRing (ZMod 1)`) fails because the zero ring has zero maximal ideals rather than a
   unique maximal ideal (in the proof of `(2) ⇒ (1)`, `jacobsonRadical (Ideal R) = ⊤` violates the
   explicit hypothesis `m ∈ L \ {1}` of `Lemma 2.8`, ``). We prove both the general
   `Subsingleton` refutation (`proposition_3_13_counterexample_of_subsingleton`) and the concrete
   `ZMod 1` counterexample (`proposition_3_13_counterexample_zmod_one`).
-/

@[expose] public section

namespace Papers.arxiv_2101_06667

/-- General boundary counterexample to literal `Corollary 2.16` (``) when `j = ⊤`:
for any $c$-lattice `L` and any maximal element `i` of `L`, `X = (⊤]` is $M$-closed and `i` is an
`X`-element, yet `i ≠ ⊤`, refuting `IsXElement (Set.Iic ⊤) i ↔ i = ⊤`. -/
theorem corollary_2_16_counterexample_at_top {L : Type*} [CompleteLattice L] [CommMonoid L]
    [IsCLattice L] {i : L} (hi : IsMaximalElement i) :
    IsMClosed (Set.Iic (⊤ : L)) ∧
      IsXElement (Set.Iic (⊤ : L)) i ∧
      i ≠ (⊤ : L) ∧
      ¬ (IsXElement (Set.Iic (⊤ : L)) i ↔ i = (⊤ : L)) := by
  have hX : IsMClosed (Set.Iic (⊤ : L)) := isMClosed_Iic ⊤
  have hiX : IsXElement (Set.Iic (⊤ : L)) i :=
    ⟨hi.1, fun _ _ _ ha => (ha le_top).elim⟩
  refine ⟨hX, hiX, hi.1, ?_⟩
  intro hiff
  exact hi.1 (hiff.mp hiX)

private lemma isMaximalElement_span_two_int : IsMaximalElement (Ideal.span {(2 : ℤ)}) := by
  rw [← isMaximal_ideal_iff_isMaximalElement, Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    rw [Ideal.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    omega
  · intro J x _ hx2 hxJ
    have hrem : x % 2 = 1 := by
      have hne0 : x % 2 ≠ 0 := by
        intro h0
        apply hx2
        rw [Ideal.mem_span_singleton]
        exact ⟨x / 2, by omega⟩
      omega
    have h1_eq : x - 2 * (x / 2) = 1 := by omega
    rw [← h1_eq]
    have h2_mem : (2 : ℤ) * (x / 2) ∈ J := by
      have h2J : (2 : ℤ) ∈ J := ‹Ideal.span {(2 : ℤ)} ≤ J› (Ideal.mem_span_singleton_self 2)
      exact J.mul_mem_right (x / 2) h2J
    exact J.sub_mem hxJ h2_mem

/-- Concrete ring-ideal counterexample to literal `Corollary 2.16` (``) without
`j ≠ ⊤`: in the $c$-lattice `Ideal ℤ`, `X = (⊤]` is $M$-closed and `i = (2)` is a maximal element
that is an `X`-element, yet `(2) ≠ ⊤`. -/
theorem corollary_2_16_counterexample_ideal_int :
    IsMClosed (Set.Iic (⊤ : Ideal ℤ)) ∧
      IsMaximalElement (Ideal.span {(2 : ℤ)}) ∧
      IsXElement (Set.Iic (⊤ : Ideal ℤ)) (Ideal.span {(2 : ℤ)}) ∧
      Ideal.span {(2 : ℤ)} ≠ (⊤ : Ideal ℤ) ∧
      ¬ (IsXElement (Set.Iic (⊤ : Ideal ℤ)) (Ideal.span {(2 : ℤ)}) ↔
          Ideal.span {(2 : ℤ)} = (⊤ : Ideal ℤ)) := by
  have hmax := isMaximalElement_span_two_int
  obtain ⟨hX, hiX, hne, hnot⟩ := corollary_2_16_counterexample_at_top hmax
  exact ⟨hX, hmax, hiX, hne, hnot⟩

/-- General boundary counterexample to literal `Proposition 3.13` (`main.tex:L657-666`) on any
trivial commutative ring (`Subsingleton R`, `1 = 0`): every proper ideal of `R` is vacuously a
$J$-ideal, yet `R` is not a local ring. -/
theorem proposition_3_13_counterexample_of_subsingleton (R : Type*) [CommRing R] [Subsingleton R] :
    (∀ I : Ideal R, I ≠ ⊤ → IsJIdeal I) ∧
      ¬ IsLocalRing R ∧
      ¬ (IsLocalRing R ↔ ∀ I : Ideal R, I ≠ ⊤ → IsJIdeal I) := by
  have hall : ∀ I : Ideal R, I ≠ ⊤ → IsJIdeal I := fun I hI =>
    (hI (Subsingleton.elim I ⊤)).elim
  have hnot_loc : ¬ IsLocalRing R := by
    intro hloc
    obtain ⟨x, y, hxy⟩ := hloc.toNontrivial
    exact hxy (Subsingleton.elim x y)
  refine ⟨hall, hnot_loc, ?_⟩
  intro hiff
  exact hnot_loc (hiff.mpr hall)

/-- Concrete counterexample to literal `Proposition 3.13` (`main.tex:L657-666`) without
`[Nontrivial R]` on `ZMod 1`: every proper ideal of `ZMod 1` is vacuously a $J$-ideal while
`¬ IsLocalRing (ZMod 1)`. -/
theorem proposition_3_13_counterexample_zmod_one :
    (∀ I : Ideal (ZMod 1), I ≠ ⊤ → IsJIdeal I) ∧
      ¬ IsLocalRing (ZMod 1) ∧
      ¬ (IsLocalRing (ZMod 1) ↔ ∀ I : Ideal (ZMod 1), I ≠ ⊤ → IsJIdeal I) :=
  proposition_3_13_counterexample_of_subsingleton (ZMod 1)

end Papers.arxiv_2101_06667
