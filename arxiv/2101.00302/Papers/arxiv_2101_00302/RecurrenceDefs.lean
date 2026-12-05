module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cooper, Grant Fickes, "Recurrence
   Ranks and Moment Sequences", arXiv:2101.00302, https://arxiv.org/abs/2101.00302. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Minimal
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Recurrence Ranks, Moment Ranks, Recurrence Ideals, and Discriminant Varieties

This module defines the recurrence-theoretic and algebraic concepts from Section 2 of
Joshua Cooper and Grant Fickes, *Recurrence Ranks and Moment Sequences* (`arXiv:2101.00302v1`),
isolated inside `Papers.arxiv_2101_00302` and bridged to the canonical
`LinearRecurrence` and `LinearRecurrence.annihilatorIdeal` carriers from
`PaperLib.Algebra.LinearRecurrence.Minimal`.

## Main declarations

* `Papers.arxiv_2101_00302.SatisfiesRecurrenceOn`, `SatisfiesRecurrence`,
  `HasRecurrenceRankOn`, `HasRecurrenceRank`, `rrank`: finite-horizon and infinite linear
  recurrences and recurrence rank $\mathrm{rrank}(\mathcal{C})$.
* `Papers.arxiv_2101_00302.IsMomentRepresentationOn`, `IsMomentRepresentation`,
  `HasMomentRankOn`, `HasMomentRank`, `mrank`: exponential-power moment representations and
  moment rank $\mathrm{mrank}(\mathcal{C})$.
* `Papers.arxiv_2101_00302.recurrenceCharPoly`, `reciprocalCharPoly`, `recurrenceIdeal`,
  `SatisfiesSimpleRecurrence`, `toLinearRecurrence`, `monicRecurrence`: characteristic and
  reciprocal polynomials, the recurrence ideal $R_{\mathcal{C}}$ identified with
  `LinearRecurrence.annihilatorIdeal c`, and bridges to `LinearRecurrence K`.
* `Papers.arxiv_2101_00302.repeatedRootLocus`, `discriminantVariety`: the repeated-root locus
  and affine discriminant variety $\nabla_r \subseteq \mathbb{C}^{r+1}$.

## Source correspondence

* `arXiv:2101.00302v1`, Section 2 (, , simple recurrences,
  $R_{\mathcal{C}}$, and $\nabla_r$).

## Formalization Notes

None in this definitions module.
-/

public section

open Polynomial

namespace Papers.arxiv_2101_00302

private lemma sInf_natCast_set_eq_coe_iff {P : ℕ → Prop} {r : ℕ} :
    sInf { x : ℕ∞ | ∃ r₀ : ℕ, x = r₀ ∧ 0 < r₀ ∧ P r₀ } = (r : ℕ∞) ↔
      0 < r ∧ P r ∧ ∀ r' : ℕ, 0 < r' → r' < r → ¬ P r' := by
  let S : Set ℕ∞ := { x : ℕ∞ | ∃ r₀ : ℕ, x = r₀ ∧ 0 < r₀ ∧ P r₀ }
  change sInf S = (r : ℕ∞) ↔ _
  rw [sInf_eq_iInf', ENat.iInf_eq_natCast_iff]
  constructor
  · rintro ⟨⟨⟨x, r₀, rfl, hr₀, hPr₀⟩, hx⟩, hle⟩
    have hrr₀ : r₀ = r := ENat.natCast_inj.mp hx
    subst hrr₀
    refine ⟨hr₀, hPr₀, fun r' hr'0 hlt hPr' ↦ ?_⟩
    have hle' : (r₀ : ℕ∞) ≤ (r' : ℕ∞) := hle ⟨(r' : ℕ∞), r', rfl, hr'0, hPr'⟩
    exact not_le_of_gt hlt (Nat.cast_le.mp hle')
  · rintro ⟨hr, hPr, hmin⟩
    refine ⟨⟨⟨(r : ℕ∞), r, rfl, hr, hPr⟩, rfl⟩, ?_⟩
    rintro ⟨_, r', rfl, hr'0, hPr'⟩
    exact Nat.cast_le.mpr (not_lt.mp fun hlt ↦ hmin r' hr'0 hlt hPr')

private lemma sInf_natCast_set_eq_top_iff {P : ℕ → Prop} :
    sInf { x : ℕ∞ | ∃ r₀ : ℕ, x = r₀ ∧ 0 < r₀ ∧ P r₀ } = ⊤ ↔ ∀ r : ℕ, 0 < r → ¬ P r := by
  rw [sInf_eq_top]
  refine ⟨fun h r hr hPr ↦ (ENat.natCast_lt_top r).ne (h (r : ℕ∞) ⟨r, rfl, hr, hPr⟩), ?_⟩
  rintro h _ ⟨r, rfl, hr, hPr⟩
  exact (h r hr hPr).elim

private lemma sInf_natCast_set_ne_zero (P : ℕ → Prop) :
    sInf { x : ℕ∞ | ∃ r₀ : ℕ, x = r₀ ∧ 0 < r₀ ∧ P r₀ } ≠ 0 := by
  rw [ne_eq, ENat.sInf_eq_zero]
  rintro ⟨r₀, h0, hr₀, _⟩
  exact absurd (ENat.natCast_inj.mp h0.symm) hr₀.ne'

/-! ### 1. Finite-horizon and infinite linear recurrences and recurrence rank -/

section RecurrenceRank

variable {R : Type*} [CommRing R]

/-- A sequence `c : ℕ → R` satisfies the nontrivial order-`r` homogeneous linear recurrence `a` on
horizon `N : ℕ∞` if some `a j ≠ 0` and `∑ j, a j * c (j + t) = 0` whenever `t + r ≤ N`. -/
def SatisfiesRecurrenceOn (N : ℕ∞) (r : ℕ) (a : Fin (r + 1) → R) (c : ℕ → R) : Prop :=
  (∃ j, a j ≠ 0) ∧ ∀ t : ℕ, ((t + r : ℕ) : ℕ∞) ≤ N → ∑ j : Fin (r + 1), a j * c (j + t) = 0

@[grind =]
theorem satisfiesRecurrenceOn_iff {N : ℕ∞} {r : ℕ} {a : Fin (r + 1) → R} {c : ℕ → R} :
    SatisfiesRecurrenceOn N r a c ↔
      (∃ j, a j ≠ 0) ∧
        ∀ t : ℕ, ((t + r : ℕ) : ℕ∞) ≤ N → ∑ j : Fin (r + 1), a j * c (j + t) = 0 :=
  Iff.rfl

/-- A sequence `c : ℕ → R` satisfies the nontrivial order-`r` homogeneous linear recurrence `a` if
some `a j ≠ 0` and `∑ j : Fin (r + 1), a j * c (j + t) = 0` for all `t : ℕ`. -/
def SatisfiesRecurrence (r : ℕ) (a : Fin (r + 1) → R) (c : ℕ → R) : Prop :=
  (∃ j, a j ≠ 0) ∧ ∀ t : ℕ, ∑ j : Fin (r + 1), a j * c (j + t) = 0

@[grind =]
theorem satisfiesRecurrence_iff {r : ℕ} {a : Fin (r + 1) → R} {c : ℕ → R} :
    SatisfiesRecurrence r a c ↔ (∃ j, a j ≠ 0) ∧ ∀ t : ℕ, ∑ j : Fin (r + 1), a j * c (j + t) = 0 :=
  Iff.rfl

@[simp, grind =]
theorem satisfiesRecurrenceOn_top_iff {r : ℕ} {a : Fin (r + 1) → R} {c : ℕ → R} :
    SatisfiesRecurrenceOn ⊤ r a c ↔ SatisfiesRecurrence r a c := by
  simp [satisfiesRecurrenceOn_iff, satisfiesRecurrence_iff]

/-- Satisfaction of a finite-horizon linear recurrence is antitone in the horizon `N`. -/
theorem SatisfiesRecurrenceOn.mono {N₁ N₂ : ℕ∞} {r : ℕ} {a : Fin (r + 1) → R} {c : ℕ → R}
    (hN : N₁ ≤ N₂) (h : SatisfiesRecurrenceOn N₂ r a c) : SatisfiesRecurrenceOn N₁ r a c := by
  rw [satisfiesRecurrenceOn_iff] at h ⊢
  exact ⟨h.1, fun t ht ↦ h.2 t (ht.trans hN)⟩

/-- A sequence `c : ℕ → R` has recurrence rank `r` on horizon `N : ℕ∞` if `r` is the smallest
positive integer for which `c` satisfies a nontrivial order-`r` linear recurrence on `N`. -/
def HasRecurrenceRankOn (N : ℕ∞) (c : ℕ → R) (r : ℕ) : Prop :=
  0 < r ∧ (∃ a : Fin (r + 1) → R, SatisfiesRecurrenceOn N r a c) ∧
    ∀ r' : ℕ, 0 < r' → r' < r → ¬ ∃ a' : Fin (r' + 1) → R, SatisfiesRecurrenceOn N r' a' c

@[grind =]
theorem hasRecurrenceRankOn_iff {N : ℕ∞} {c : ℕ → R} {r : ℕ} :
    HasRecurrenceRankOn N c r ↔
      0 < r ∧ (∃ a : Fin (r + 1) → R, SatisfiesRecurrenceOn N r a c) ∧
        ∀ r' : ℕ, 0 < r' → r' < r → ¬ ∃ a' : Fin (r' + 1) → R, SatisfiesRecurrenceOn N r' a' c :=
  Iff.rfl

/-- Uniqueness of finite-horizon recurrence rank. -/
theorem HasRecurrenceRankOn.unique {N : ℕ∞} {c : ℕ → R} {r₁ r₂ : ℕ}
    (h₁ : HasRecurrenceRankOn N c r₁) (h₂ : HasRecurrenceRankOn N c r₂) : r₁ = r₂ := by
  rw [hasRecurrenceRankOn_iff] at h₁ h₂
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact (h₂.2.2 r₁ h₁.1 hlt h₁.2.1).elim
  · rfl
  · exact (h₁.2.2 r₂ h₂.1 hgt h₂.2.1).elim

/-- A sequence `c : ℕ → R` has recurrence rank `r` if `r` is the smallest positive integer for
which `c` satisfies a nontrivial order-`r` homogeneous linear recurrence on all of `ℕ`. -/
def HasRecurrenceRank (c : ℕ → R) (r : ℕ) : Prop := HasRecurrenceRankOn ⊤ c r

@[simp, grind =]
theorem hasRecurrenceRankOn_top_iff {c : ℕ → R} {r : ℕ} :
    HasRecurrenceRankOn ⊤ c r ↔ HasRecurrenceRank c r := Iff.rfl

@[grind =]
theorem hasRecurrenceRank_iff {c : ℕ → R} {r : ℕ} :
    HasRecurrenceRank c r ↔
      0 < r ∧ (∃ a : Fin (r + 1) → R, SatisfiesRecurrence r a c) ∧
        ∀ r' : ℕ, 0 < r' → r' < r → ¬ ∃ a' : Fin (r' + 1) → R, SatisfiesRecurrence r' a' c := by
  simp [← hasRecurrenceRankOn_top_iff, hasRecurrenceRankOn_iff]

/-- Uniqueness of recurrence rank for infinite sequences. -/
theorem HasRecurrenceRank.unique {c : ℕ → R} {r₁ r₂ : ℕ}
    (h₁ : HasRecurrenceRank c r₁) (h₂ : HasRecurrenceRank c r₂) : r₁ = r₂ :=
  HasRecurrenceRankOn.unique h₁ h₂

/-- The recurrence rank `rrank c ∈ ℕ∞` of `c : ℕ → R`, equal to the least positive order of a
nontrivial homogeneous linear recurrence satisfied by `c`, or `⊤` if none exists. -/
noncomputable def rrank (c : ℕ → R) : ℕ∞ :=
  sInf { r : ℕ∞ | ∃ r₀ : ℕ, r = r₀ ∧ 0 < r₀ ∧ ∃ a : Fin (r₀ + 1) → R, SatisfiesRecurrence r₀ a c }

theorem rrank_def (c : ℕ → R) :
    rrank c = sInf { r : ℕ∞ |
      ∃ r₀ : ℕ, r = r₀ ∧ 0 < r₀ ∧ ∃ a : Fin (r₀ + 1) → R, SatisfiesRecurrence r₀ a c } := by rfl

@[simp, grind =]
theorem rrank_eq_coe_iff {c : ℕ → R} {r : ℕ} : rrank c = (r : ℕ∞) ↔ HasRecurrenceRank c r := by
  rw [rrank_def, sInf_natCast_set_eq_coe_iff, hasRecurrenceRank_iff]

@[simp, grind =]
theorem rrank_eq_top_iff {c : ℕ → R} :
    rrank c = ⊤ ↔ ∀ r : ℕ, 0 < r → ¬ ∃ a : Fin (r + 1) → R, SatisfiesRecurrence r a c := by
  rw [rrank_def, sInf_natCast_set_eq_top_iff]

/-- The recurrence rank `rrank c` is never `0`. -/
theorem rrank_ne_zero (c : ℕ → R) : rrank c ≠ 0 := sInf_natCast_set_ne_zero _

end RecurrenceRank

/-! ### 2. Moment representations and moment rank -/

section MomentRank

/-- A sequence `c : ℕ → ℂ` admits an `r`-term moment representation `(α, β)` on horizon `N : ℕ∞` if
all `α i` are nonzero, all `β i` are nonzero and distinct, and `c n = ∑ i, α i * β i ^ (n + 1)`
whenever `n ≤ N`. -/
def IsMomentRepresentationOn (N : ℕ∞) (c : ℕ → ℂ) (r : ℕ) (α β : Fin r → ℂ) : Prop :=
  (∀ i, α i ≠ 0) ∧ (∀ i, β i ≠ 0) ∧ Function.Injective β ∧
    ∀ n : ℕ, (n : ℕ∞) ≤ N → c n = ∑ i : Fin r, α i * β i ^ (n + 1)

@[grind =]
theorem isMomentRepresentationOn_iff {N : ℕ∞} {c : ℕ → ℂ} {r : ℕ} {α β : Fin r → ℂ} :
    IsMomentRepresentationOn N c r α β ↔
      (∀ i, α i ≠ 0) ∧ (∀ i, β i ≠ 0) ∧ Function.Injective β ∧
        ∀ n : ℕ, (n : ℕ∞) ≤ N → c n = ∑ i : Fin r, α i * β i ^ (n + 1) := Iff.rfl

/-- A sequence `c : ℕ → ℂ` admits an `r`-term moment representation `(α, β)` if all `α i` are
nonzero, all `β i` are nonzero and distinct, and `c n = ∑ i, α i * β i ^ (n + 1)` for all `n`. -/
def IsMomentRepresentation (c : ℕ → ℂ) (r : ℕ) (α β : Fin r → ℂ) : Prop :=
  (∀ i, α i ≠ 0) ∧ (∀ i, β i ≠ 0) ∧ Function.Injective β ∧
    ∀ n : ℕ, c n = ∑ i : Fin r, α i * β i ^ (n + 1)

@[grind =]
theorem isMomentRepresentation_iff {c : ℕ → ℂ} {r : ℕ} {α β : Fin r → ℂ} :
    IsMomentRepresentation c r α β ↔
      (∀ i, α i ≠ 0) ∧ (∀ i, β i ≠ 0) ∧ Function.Injective β ∧
        ∀ n : ℕ, c n = ∑ i : Fin r, α i * β i ^ (n + 1) := Iff.rfl

@[simp, grind =]
theorem isMomentRepresentationOn_top_iff {c : ℕ → ℂ} {r : ℕ} {α β : Fin r → ℂ} :
    IsMomentRepresentationOn ⊤ c r α β ↔ IsMomentRepresentation c r α β := by
  simp [isMomentRepresentationOn_iff, isMomentRepresentation_iff]

/-- A sequence `c : ℕ → ℂ` has moment rank `r` on horizon `N : ℕ∞` if `r` is the smallest positive
integer for which `c` admits an `r`-term moment representation on `N`. -/
def HasMomentRankOn (N : ℕ∞) (c : ℕ → ℂ) (r : ℕ) : Prop :=
  0 < r ∧ (∃ α β : Fin r → ℂ, IsMomentRepresentationOn N c r α β) ∧
    ∀ r' : ℕ, 0 < r' → r' < r → ¬ ∃ α' β' : Fin r' → ℂ, IsMomentRepresentationOn N c r' α' β'

@[grind =]
theorem hasMomentRankOn_iff {N : ℕ∞} {c : ℕ → ℂ} {r : ℕ} :
    HasMomentRankOn N c r ↔
      0 < r ∧ (∃ α β : Fin r → ℂ, IsMomentRepresentationOn N c r α β) ∧
        ∀ r' : ℕ, 0 < r' → r' < r →
          ¬ ∃ α' β' : Fin r' → ℂ, IsMomentRepresentationOn N c r' α' β' := Iff.rfl

/-- Uniqueness of finite-horizon moment rank. -/
theorem HasMomentRankOn.unique {N : ℕ∞} {c : ℕ → ℂ} {r₁ r₂ : ℕ}
    (h₁ : HasMomentRankOn N c r₁) (h₂ : HasMomentRankOn N c r₂) : r₁ = r₂ := by
  rw [hasMomentRankOn_iff] at h₁ h₂
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact (h₂.2.2 r₁ h₁.1 hlt h₁.2.1).elim
  · rfl
  · exact (h₁.2.2 r₂ h₂.1 hgt h₂.2.1).elim

/-- A sequence `c : ℕ → ℂ` has moment rank `r` if `r` is the smallest positive integer admitting an
`r`-term moment representation on all of `ℕ`. -/
def HasMomentRank (c : ℕ → ℂ) (r : ℕ) : Prop := HasMomentRankOn ⊤ c r

@[simp, grind =]
theorem hasMomentRankOn_top_iff {c : ℕ → ℂ} {r : ℕ} :
    HasMomentRankOn ⊤ c r ↔ HasMomentRank c r := Iff.rfl

@[grind =]
theorem hasMomentRank_iff {c : ℕ → ℂ} {r : ℕ} :
    HasMomentRank c r ↔
      0 < r ∧ (∃ α β : Fin r → ℂ, IsMomentRepresentation c r α β) ∧
        ∀ r' : ℕ, 0 < r' → r' < r → ¬ ∃ α' β' : Fin r' → ℂ, IsMomentRepresentation c r' α' β' := by
  simp [← hasMomentRankOn_top_iff, hasMomentRankOn_iff]

/-- Uniqueness of moment rank for infinite sequences. -/
theorem HasMomentRank.unique {c : ℕ → ℂ} {r₁ r₂ : ℕ}
    (h₁ : HasMomentRank c r₁) (h₂ : HasMomentRank c r₂) : r₁ = r₂ :=
  HasMomentRankOn.unique h₁ h₂

/-- The moment rank `mrank c ∈ ℕ∞` of `c : ℕ → ℂ`, equal to the least positive integer `r`
admitting an `r`-term moment representation, or `⊤` if none exists. -/
noncomputable def mrank (c : ℕ → ℂ) : ℕ∞ :=
  sInf { r : ℕ∞ | ∃ r₀ : ℕ, r = r₀ ∧ 0 < r₀ ∧ ∃ α β : Fin r₀ → ℂ, IsMomentRepresentation c r₀ α β }

theorem mrank_def (c : ℕ → ℂ) :
    mrank c = sInf { r : ℕ∞ |
      ∃ r₀ : ℕ, r = r₀ ∧ 0 < r₀ ∧ ∃ α β : Fin r₀ → ℂ, IsMomentRepresentation c r₀ α β } := by rfl

@[simp, grind =]
theorem mrank_eq_coe_iff {c : ℕ → ℂ} {r : ℕ} : mrank c = (r : ℕ∞) ↔ HasMomentRank c r := by
  rw [mrank_def, sInf_natCast_set_eq_coe_iff, hasMomentRank_iff]

@[simp, grind =]
theorem mrank_eq_top_iff {c : ℕ → ℂ} :
    mrank c = ⊤ ↔ ∀ r : ℕ, 0 < r → ¬ ∃ α β : Fin r → ℂ, IsMomentRepresentation c r α β := by
  rw [mrank_def, sInf_natCast_set_eq_top_iff]

/-- The moment rank `mrank c` is never `0`. -/
theorem mrank_ne_zero (c : ℕ → ℂ) : mrank c ≠ 0 := sInf_natCast_set_ne_zero _

end MomentRank

/-! ### 3. Characteristic polynomials, simple linear recurrences, and recurrence ideals -/

section CharPolyAndIdeal

variable {R : Type*} [CommRing R]

/-- The characteristic polynomial `∑ j : Fin (r + 1), a j * X ^ j` of `a : Fin (r + 1) → R`. -/
noncomputable def recurrenceCharPoly {r : ℕ} (a : Fin (r + 1) → R) : R[X] :=
  ∑ j : Fin (r + 1), C (a j) * X ^ (j : ℕ)

theorem recurrenceCharPoly_def {r : ℕ} (a : Fin (r + 1) → R) :
    recurrenceCharPoly a = ∑ j : Fin (r + 1), C (a j) * X ^ (j : ℕ) := by rfl

@[simp, grind =]
theorem coeff_recurrenceCharPoly_of_le {r : ℕ} (a : Fin (r + 1) → R) {k : ℕ} (hk : k ≤ r) :
    (recurrenceCharPoly a).coeff k = a ⟨k, Nat.lt_succ_of_le hk⟩ := by
  rw [recurrenceCharPoly_def, finsetSum_coeff, Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le hk⟩]
  · simp
  · intro j _ hj
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right, mul_zero]
    exact fun hval ↦ hj (Fin.ext hval.symm)
  · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim

@[simp, grind =]
theorem coeff_recurrenceCharPoly_of_gt {r : ℕ} (a : Fin (r + 1) → R) {k : ℕ} (hk : r < k) :
    (recurrenceCharPoly a).coeff k = 0 := by
  rw [recurrenceCharPoly_def, finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [coeff_C_mul, coeff_X_pow, ite_eq_right, mul_zero]
  exact (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hk).ne'

/-- The natural degree of `recurrenceCharPoly a` is at most `r`. -/
theorem natDegree_recurrenceCharPoly_le {r : ℕ} (a : Fin (r + 1) → R) :
    (recurrenceCharPoly a).natDegree ≤ r :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ coeff_recurrenceCharPoly_of_gt a hk

/-- When `a (Fin.last r) ≠ 0`, `recurrenceCharPoly a` has exact natural degree `r`. -/
theorem natDegree_recurrenceCharPoly_eq_of_ne_zero {r : ℕ} {a : Fin (r + 1) → R}
    (ha : a (Fin.last r) ≠ 0) : (recurrenceCharPoly a).natDegree = r := by
  refine le_antisymm (natDegree_recurrenceCharPoly_le a) (le_natDegree_of_ne_zero ?_)
  simpa [Fin.last] using ha

@[simp, grind =]
theorem recurrenceCharPoly_eq_zero_iff {r : ℕ} {a : Fin (r + 1) → R} :
    recurrenceCharPoly a = 0 ↔ ∀ j, a j = 0 := by
  refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · simpa [coeff_recurrenceCharPoly_of_le a (Nat.le_of_lt_succ j.isLt)] using
      congrArg (fun p : R[X] ↦ p.coeff (j : ℕ)) h
  · ext k
    by_cases hk : k ≤ r
    · simp [coeff_recurrenceCharPoly_of_le a hk, h]
    · simp [coeff_recurrenceCharPoly_of_gt a (not_le.mp hk)]

/-- `recurrenceCharPoly a` is nonzero if and only if at least one `a j` is nonzero. -/
@[grind =]
theorem recurrenceCharPoly_ne_zero_iff {r : ℕ} {a : Fin (r + 1) → R} :
    recurrenceCharPoly a ≠ 0 ↔ ∃ j, a j ≠ 0 := by
  rw [ne_eq, recurrenceCharPoly_eq_zero_iff, not_forall]

/-- Scaling coefficient tuples scales `recurrenceCharPoly`. -/
theorem recurrenceCharPoly_smul {r : ℕ} (s : R) (a : Fin (r + 1) → R) :
    recurrenceCharPoly (s • a) = C s * recurrenceCharPoly a := by
  simp only [recurrenceCharPoly_def, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum,
    mul_assoc]

/-- The reciprocal characteristic polynomial `∑ j : Fin (r + 1), a j * X ^ (r - j)`. -/
noncomputable def reciprocalCharPoly {r : ℕ} (a : Fin (r + 1) → R) : R[X] :=
  ∑ j : Fin (r + 1), C (a j) * X ^ (r - (j : ℕ))

theorem reciprocalCharPoly_def {r : ℕ} (a : Fin (r + 1) → R) :
    reciprocalCharPoly a = ∑ j : Fin (r + 1), C (a j) * X ^ (r - (j : ℕ)) := by rfl

@[simp, grind =]
theorem coeff_reciprocalCharPoly_of_le {r : ℕ} (a : Fin (r + 1) → R) {k : ℕ} (hk : k ≤ r) :
    (reciprocalCharPoly a).coeff k = a ⟨r - k, by omega⟩ := by
  rw [reciprocalCharPoly_def, finsetSum_coeff, Finset.sum_eq_single ⟨r - k, by omega⟩]
  · simp [Nat.sub_sub_self hk]
  · intro j _ hj
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right, mul_zero]
    intro hsub
    have hj_lt := j.isLt
    exact hj (Fin.ext (by dsimp only; omega))
  · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim

@[simp, grind =]
theorem coeff_reciprocalCharPoly_of_gt {r : ℕ} (a : Fin (r + 1) → R) {k : ℕ} (hk : r < k) :
    (reciprocalCharPoly a).coeff k = 0 := by
  rw [reciprocalCharPoly_def, finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [coeff_C_mul, coeff_X_pow, ite_eq_right, mul_zero]
  omega

/-- `reciprocalCharPoly a` equals `Polynomial.reflect r (recurrenceCharPoly a)`. -/
theorem reciprocalCharPoly_eq_reflect {r : ℕ} (a : Fin (r + 1) → R) :
    reciprocalCharPoly a = Polynomial.reflect r (recurrenceCharPoly a) := by
  ext k
  rw [coeff_reflect]
  by_cases hk : k ≤ r
  · rw [revAt_le hk, coeff_reciprocalCharPoly_of_le a hk,
      coeff_recurrenceCharPoly_of_le a (Nat.sub_le r k)]
  · have hgt : r < k := not_le.mp hk
    rw [revAt_eq_self_of_lt hgt, coeff_reciprocalCharPoly_of_gt a hgt,
      coeff_recurrenceCharPoly_of_gt a hgt]

private lemma aeval_shift_eq_zero_iff (c : ℕ → R) (p : R[X]) :
    aeval (LinearMap.funLeft R R Nat.succ) p c = 0 ↔
      ∀ t : ℕ, ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * c (j + t) = 0 := by
  let S := LinearMap.funLeft R R Nat.succ
  have happly (t : ℕ) :
      aeval S p c t = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * c (j + t) := by
    conv_lhs => rw [p.as_sum_range]
    rw [map_sum, LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, LinearRecurrence.funLeft_succ_pow_apply]
    dsimp only
    rw [add_comm t j]
  exact ⟨fun h t ↦ by rw [← happly t, h, Pi.zero_apply],
    fun h ↦ funext fun t ↦ by rw [Pi.zero_apply, happly t, h t]⟩

/-- The recurrence ideal $R_{\mathcal{C}} \trianglelefteq R[X]$ of `c : ℕ → R`, consisting of all
polynomials whose coefficients annihilate every shift of `c`. -/
def recurrenceIdeal (c : ℕ → R) : Ideal R[X] where
  carrier := { p : R[X] |
    ∀ t : ℕ, ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * c (j + t) = 0 }
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    change ∀ t : ℕ, ∑ j ∈ Finset.range ((p + q).natDegree + 1), (p + q).coeff j * c (j + t) = 0
    rw [← aeval_shift_eq_zero_iff, ← LinearRecurrence.mem_annihilatorIdeal_iff]
    exact (LinearRecurrence.annihilatorIdeal c).add_mem
      (LinearRecurrence.mem_annihilatorIdeal_iff.mpr ((aeval_shift_eq_zero_iff c p).mpr hp))
      (LinearRecurrence.mem_annihilatorIdeal_iff.mpr ((aeval_shift_eq_zero_iff c q).mpr hq))
  smul_mem' p {q} hq := by
    change ∀ t : ℕ, ∑ j ∈ Finset.range ((p • q).natDegree + 1), (p • q).coeff j * c (j + t) = 0
    rw [← aeval_shift_eq_zero_iff, ← LinearRecurrence.mem_annihilatorIdeal_iff]
    exact (LinearRecurrence.annihilatorIdeal c).smul_mem p
      (LinearRecurrence.mem_annihilatorIdeal_iff.mpr ((aeval_shift_eq_zero_iff c q).mpr hq))

theorem recurrenceIdeal_def (c : ℕ → R) :
    (recurrenceIdeal c : Set R[X]) =
      { p : R[X] | ∀ t : ℕ, ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * c (j + t) = 0 } := by
  rfl

/-- Membership characterization for `recurrenceIdeal c` in terms of polynomial coefficients. -/
@[grind =]
theorem mem_recurrenceIdeal_iff {c : ℕ → R} {p : R[X]} :
    p ∈ recurrenceIdeal c ↔
      ∀ t : ℕ, ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * c (j + t) = 0 := Iff.rfl

/-- `recurrenceIdeal c` coincides with `LinearRecurrence.annihilatorIdeal c`. -/
theorem recurrenceIdeal_eq_annihilatorIdeal (c : ℕ → R) :
    recurrenceIdeal c = LinearRecurrence.annihilatorIdeal c := by
  ext p
  rw [mem_recurrenceIdeal_iff, LinearRecurrence.mem_annihilatorIdeal_iff, aeval_shift_eq_zero_iff]

/-- `recurrenceCharPoly a ∈ recurrenceIdeal c` iff `∑ j, a j * c (j + t) = 0` for all `t : ℕ`. -/
@[simp, grind =]
theorem recurrenceCharPoly_mem_recurrenceIdeal_iff {r : ℕ} {a : Fin (r + 1) → R} {c : ℕ → R} :
    recurrenceCharPoly a ∈ recurrenceIdeal c ↔
      ∀ t : ℕ, ∑ j : Fin (r + 1), a j * c (j + t) = 0 := by
  rw [mem_recurrenceIdeal_iff]
  have hsum (t : ℕ) :
      ∑ j ∈ Finset.range ((recurrenceCharPoly a).natDegree + 1),
        (recurrenceCharPoly a).coeff j * c (j + t) = ∑ j : Fin (r + 1), a j * c (j + t) := by
    have hle : (recurrenceCharPoly a).natDegree + 1 ≤ r + 1 :=
      Nat.add_le_add_right (natDegree_recurrenceCharPoly_le a) 1
    calc
      ∑ j ∈ Finset.range ((recurrenceCharPoly a).natDegree + 1),
          (recurrenceCharPoly a).coeff j * c (j + t)
        = ∑ j ∈ Finset.range (r + 1), (recurrenceCharPoly a).coeff j * c (j + t) := by
            refine Finset.sum_subset (Finset.range_mono hle) fun j _ hj ↦ ?_
            rw [Finset.mem_range, not_lt] at hj
            rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      _ = ∑ j : Fin (r + 1), (recurrenceCharPoly a).coeff j * c (j + t) :=
            (Fin.sum_univ_eq_sum_range _ (r + 1)).symm
      _ = ∑ j : Fin (r + 1), a j * c (j + t) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [coeff_recurrenceCharPoly_of_le a (Nat.le_of_lt_succ j.isLt)]
  simp_rw [hsum]

/-- Canonical `LinearRecurrence K` associated to a coefficient tuple `a : Fin (r + 1) → K`
over a field `K` (normalized by `(a (Fin.last r))⁻¹` so the leading coefficient becomes `1`). -/
@[expose] noncomputable def toLinearRecurrence {K : Type*} [Field K] {r : ℕ}
    (a : Fin (r + 1) → K) : LinearRecurrence K where
  order := r
  coeffs j := -(a j.castSucc / a (Fin.last r))

theorem toLinearRecurrence_order {K : Type*} [Field K] {r : ℕ} (a : Fin (r + 1) → K) :
    (toLinearRecurrence a).order = r := by rfl

@[simp, grind =]
theorem toLinearRecurrence_coeffs {K : Type*} [Field K] {r : ℕ} (a : Fin (r + 1) → K)
    (j : Fin r) : (toLinearRecurrence a).coeffs j = -(a j.castSucc / a (Fin.last r)) := by rfl

/-- When `a (Fin.last r) ≠ 0`, `toLinearRecurrence a` has characteristic polynomial
`C (a (Fin.last r))⁻¹ * recurrenceCharPoly a`. -/
theorem charPoly_toLinearRecurrence {K : Type*} [Field K] {r : ℕ} {a : Fin (r + 1) → K}
    (ha : a (Fin.last r) ≠ 0) :
    (toLinearRecurrence a).charPoly = C (a (Fin.last r))⁻¹ * recurrenceCharPoly a := by
  ext k
  rcases lt_trichotomy k r with hk | hkr | hk
  · rw [LinearRecurrence.charPoly_coeff_of_lt (show k < (toLinearRecurrence a).order from hk),
      coeff_C_mul, coeff_recurrenceCharPoly_of_le a hk.le]
    change -(-(a ⟨k, by omega⟩ / a (Fin.last r))) = _
    rw [neg_neg, div_eq_inv_mul]
  · rw [hkr]
    have hmon : (toLinearRecurrence a).charPoly.Monic := LinearRecurrence.charPoly_monic _
    have hdeg : (toLinearRecurrence a).charPoly.natDegree = r :=
      natDegree_eq_of_degree_eq_some (LinearRecurrence.charPoly_degree_eq_order _)
    have hc : (toLinearRecurrence a).charPoly.coeff r = 1 := by
      simpa only [hdeg] using hmon.coeff_natDegree
    rw [hc, coeff_C_mul, coeff_recurrenceCharPoly_of_le a le_rfl]
    change 1 = (a (Fin.last r))⁻¹ * a (Fin.last r)
    rw [inv_mul_cancel₀ ha]
  · have hdeg : (toLinearRecurrence a).charPoly.natDegree = r :=
      natDegree_eq_of_degree_eq_some (LinearRecurrence.charPoly_degree_eq_order _)
    rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hk), coeff_C_mul,
      coeff_recurrenceCharPoly_of_gt a hk, mul_zero]

/-- When `a (Fin.last r) ≠ 0`, `c : ℕ → K` solves `toLinearRecurrence a` iff
`∀ t, ∑ j, a j * c (j + t) = 0`. -/
theorem isSolution_toLinearRecurrence_iff {K : Type*} [Field K] {r : ℕ} {a : Fin (r + 1) → K}
    (ha : a (Fin.last r) ≠ 0) {c : ℕ → K} :
    (toLinearRecurrence a).IsSolution c ↔ ∀ t : ℕ, ∑ j : Fin (r + 1), a j * c (j + t) = 0 := by
  rw [← LinearRecurrence.charPoly_mem_annihilatorIdeal_iff, charPoly_toLinearRecurrence ha,
    ← recurrenceIdeal_eq_annihilatorIdeal, ← recurrenceCharPoly_mem_recurrenceIdeal_iff]
  constructor
  · intro hmem
    have hmul := (recurrenceIdeal c).mul_mem_left (C (a (Fin.last r))) hmem
    rwa [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, map_one, one_mul] at hmul
  · exact fun hmem ↦ (recurrenceIdeal c).mul_mem_left _ hmem

end CharPolyAndIdeal

section SimpleRecurrence

/-- A sequence `c : ℕ → ℂ` satisfies a simple order-`r` linear recurrence `a` if `c` satisfies `a`
and `recurrenceCharPoly a` is separable. -/
def SatisfiesSimpleRecurrence (r : ℕ) (a : Fin (r + 1) → ℂ) (c : ℕ → ℂ) : Prop :=
  SatisfiesRecurrence r a c ∧ (recurrenceCharPoly a).Separable

@[grind =]
theorem satisfiesSimpleRecurrence_iff {r : ℕ} {a : Fin (r + 1) → ℂ} {c : ℕ → ℂ} :
    SatisfiesSimpleRecurrence r a c ↔
      SatisfiesRecurrence r a c ∧ (recurrenceCharPoly a).Separable := Iff.rfl

/-- Over `ℂ`, a nonzero polynomial `p` is separable iff every `z : ℂ` has root multiplicity at
most `1`. -/
theorem separable_iff_forall_rootMultiplicity_le_one {p : ℂ[X]} (hp : p ≠ 0) :
    p.Separable ↔ ∀ z : ℂ, p.rootMultiplicity z ≤ 1 := by
  rw [← Polynomial.nodup_roots_iff_of_splits hp (IsAlgClosed.splits p),
    Multiset.nodup_iff_count_le_one]
  simp_rw [Polynomial.count_roots]

end SimpleRecurrence

/-! ### 4. Discriminant variety $\nabla_r$ -/

section DiscriminantVariety

/-- Coefficient tuples `b : Fin (r + 1) → ℂ` for which `recurrenceCharPoly b` has a root in `ℂ` of
multiplicity at least `2`. -/
def repeatedRootLocus (r : ℕ) : Set (Fin (r + 1) → ℂ) :=
  { b | ∃ z : ℂ, 2 ≤ (recurrenceCharPoly b).rootMultiplicity z }

theorem repeatedRootLocus_def (r : ℕ) :
    repeatedRootLocus r = { b | ∃ z : ℂ, 2 ≤ (recurrenceCharPoly b).rootMultiplicity z } := by rfl

@[simp, grind =]
theorem mem_repeatedRootLocus_iff {r : ℕ} {b : Fin (r + 1) → ℂ} :
    b ∈ repeatedRootLocus r ↔ ∃ z : ℂ, 2 ≤ (recurrenceCharPoly b).rootMultiplicity z := Iff.rfl

/-- The affine `r`-discriminant variety $\nabla_r \subseteq \mathbb{C}^{r + 1}$, defined as the
topological closure of `repeatedRootLocus r` in `Fin (r + 1) → ℂ`. -/
noncomputable def discriminantVariety (r : ℕ) : Set (Fin (r + 1) → ℂ) :=
  closure (repeatedRootLocus r)

theorem discriminantVariety_def (r : ℕ) :
    discriminantVariety r = closure (repeatedRootLocus r) := by rfl

/-- `discriminantVariety r` is closed in `Fin (r + 1) → ℂ`. -/
theorem isClosed_discriminantVariety (r : ℕ) : IsClosed (discriminantVariety r) := isClosed_closure

/-- Every tuple with a repeated complex root belongs to `discriminantVariety r`. -/
theorem repeatedRootLocus_subset_discriminantVariety (r : ℕ) :
    repeatedRootLocus r ⊆ discriminantVariety r := subset_closure

end DiscriminantVariety

end Papers.arxiv_2101_00302
