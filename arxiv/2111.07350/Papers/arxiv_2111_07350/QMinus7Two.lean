module

/- Source paper attribution (adapted work):
   Adapted from: Alexander L. Gavrilyuk, Klaus Metsch, and Francesco Pavese,
   "A modular equality for m-ovoids of elliptic quadrics",
   arXiv:2111.07350 (v1), https://arxiv.org/abs/2111.07350.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2111_07350.OneSystem

/-!
# Classification of $m$-Ovoids on $Q^-(7, 2)$

This module formalizes the complete classification of $m$-ovoids on the elliptic quadric
$Q^-(7, 2)$ from Section 4 of Gavrilyuk–Metsch–Pavese (2021) on top of
`Papers.arxiv_2111_07350.OneSystem`:

1. `Papers.arxiv_2111_07350.m_eq_three_or_four_of_nontrivial_isMOvoid_qminus7_two`: any
   nontrivial $m$-ovoid of $Q^-(7, 2)$ has $m = 3$ or $m = 4$.
2. `Papers.arxiv_2111_07350.exists_isOneSystem_of_three_ovoid_qminus7_two`: every $3$-ovoid of
   $Q^-(7, 2)$ is the union of the lines of a $1$-system of $Q^-(7, 2)$.
3. `Papers.arxiv_2111_07350.sdiff_isMOvoid_three_of_four_ovoid_qminus7_two`: the complement of
   any $4$-ovoid of $Q^-(7, 2)$ is a $3$-ovoid.
4. `Papers.arxiv_2111_07350.qminus7_two_classification`: combined classification theorem on
   $Q^-(7, 2)$.

## Main declarations

- `Papers.arxiv_2111_07350.m_eq_three_or_four_of_nontrivial_isMOvoid_qminus7_two`,
  `Papers.arxiv_2111_07350.exists_isOneSystem_of_three_ovoid_qminus7_two`,
  `Papers.arxiv_2111_07350.sdiff_isMOvoid_three_of_four_ovoid_qminus7_two`,
  `Papers.arxiv_2111_07350.qminus7_two_classification`.

## Source correspondence

- `text12.tex` (`\label{sect:ineq}`, lines 987–992):
  classification of $m$-ovoids on $Q^-(7, 2)$.

## Formalization Notes

None.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2111_07350

open Projectivization

private lemma finite_subspace_of_elliptic {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) :
    Finite (Projectivization.Subspace F V) := by
  have : FiniteDimensional F V := hQ.finiteDimensional
  have : Finite V := Module.finite_of_finite F
  have : Finite (Submodule F V) :=
    Finite.of_injective (fun W : Submodule F V ↦ (W : Set V)) SetLike.coe_injective
  exact Finite.of_injective Subspace.submodule Subspace.submodule.injective

/-- On $Q^-(7, 2)$ (any finite field `F` with `Nat.card F = 2`), any nontrivial `m`-ovoid has
`m = 3` or `m = 4`. -/
theorem m_eq_three_or_four_of_nontrivial_isMOvoid_qminus7_two
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    (hF : Nat.card F = 2) {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm 3 Q)
    {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m)
    (hnontriv : O.Nonempty ∧ O ≠ projectiveQuadric Q) :
    m = 3 ∨ m = 4 := by
  have hnt := (hO.nontrivial_iff hQ).mp hnontriv
  have hgen : generatorPointCard (Nat.card F) 3 = 7 := by
    rw [hF, generatorPointCard_def]
    decide
  rw [hgen] at hnt
  have hge3 : 3 ≤ m := by
    have h := add_one_le_of_isMOvoid_rank_three hQ hO hnt.1
    omega
  have hmod := ellipticQuadric_mOvoid_modular hQ hO
  rw [hF, ellipticModularPoly_of_odd (by decide : Odd 3)] at hmod
  have hdvd : (3 : ℤ) ∣ (m : ℤ) ^ 2 - (m : ℤ) := by
    simpa using Int.modEq_zero_iff_dvd.mp hmod
  rcases (by omega : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6) with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hdvd (by decide)
  · exfalso
    have hcomp := hO.sdiff hQ
    rw [hgen] at hcomp
    have h1 := add_one_le_of_isMOvoid_rank_three hQ hcomp (by omega)
    omega

/-- Every `3`-ovoid of $Q^-(7, 2)$ is the union of the lines of a `1`-system of $Q^-(7, 2)$. -/
theorem exists_isOneSystem_of_three_ovoid_qminus7_two
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    (hF : Nat.card F = 2) {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm 3 Q)
    {O : Set (ℙ F V)} (hO : IsMOvoid Q O 3) :
    ∃ L : Set (Projectivization.Subspace F V),
      IsOneSystem Q L ∧ O = ⋃ ℓ ∈ L, (ℓ : Set (ℙ F V)) := by
  classical
  have := finite_subspace_of_elliptic hQ
  have hO' : IsMOvoid Q O (Nat.card F + 1) := by simpa [hF] using hO
  refine exists_isOneSystem_of_isMOvoid_rank_three hQ hO' fun P₀ hP₀O ↦ ?_
  cases nonempty_fintype (quadricLinesThrough Q P₀)
  have hsum := sum_quadricLinesThrough_mul_pred_rank_three_eq hQ hO' hP₀O
  rw [hF, finsum_eq_sum_of_fintype] at hsum
  have hex : ∃ ℓ : quadricLinesThrough Q P₀,
      (((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1) *
        ((((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1) - 1) ≠ 0 := by
    by_contra hno
    push Not at hno
    rw [Finset.sum_eq_zero fun ℓ _ ↦ hno ℓ] at hsum
    omega
  obtain ⟨ℓ, hℓ_nz⟩ := hex
  have hℓ_le : ((ℓ.1 : Set (ℙ F V)) ∩ O).ncard ≤ 3 := by
    simpa [hF] using ncard_line_inter_le_add_one hQ ℓ.2
  have hℓ_ge : 1 ≤ ((ℓ.1 : Set (ℙ F V)) ∩ O).ncard :=
    one_le_ncard_line_inter hQ hP₀O ℓ.2
  have hℓ_eq3 : ((ℓ.1 : Set (ℙ F V)) ∩ O).ncard = 3 := by
    rcases (by omega : ((ℓ.1 : Set (ℙ F V)) ∩ O).ncard = 1 ∨
        ((ℓ.1 : Set (ℙ F V)) ∩ O).ncard = 2 ∨
        ((ℓ.1 : Set (ℙ F V)) ∩ O).ncard = 3) with h | h | h
    · simp [h] at hℓ_nz
    · simp [h] at hℓ_nz
    · exact h
  have hℓ_info := mem_quadricLinesThrough_iff.mp ℓ.2
  have hℓ_line : IsQuadricLine Q ℓ.1 := isQuadricLine_iff.mpr ⟨hℓ_info.1, hℓ_info.2.2⟩
  exact ⟨ℓ.1, hℓ_line, hℓ_info.2.1, quadricLine_subset_of_ncard_inter_eq hQ hℓ_line
    (by rw [hF]; exact hℓ_eq3)⟩

/-- Complementing a `4`-ovoid of $Q^-(7, 2)$ produces a `3`-ovoid (hence a `1`-system union). -/
theorem sdiff_isMOvoid_three_of_four_ovoid_qminus7_two
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    (hF : Nat.card F = 2) {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm 3 Q)
    {O : Set (ℙ F V)} (hO : IsMOvoid Q O 4) :
    IsMOvoid Q (projectiveQuadric Q \ O) 3 := by
  have h := hO.sdiff hQ
  have hgen : generatorPointCard (Nat.card F) 3 = 7 := by
    rw [hF, generatorPointCard_def]
    decide
  simpa [hgen] using h

/-- **Complete classification on $Q^-(7, 2)$**: any nontrivial `m`-ovoid has `m = 3` or `m = 4`,
and every `3`-ovoid is the union of the lines of a `1`-system. -/
theorem qminus7_two_classification
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    (hF : Nat.card F = 2) {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm 3 Q) :
    (∀ {O : Set (ℙ F V)} {m : ℕ}, IsMOvoid Q O m →
      (O.Nonempty ∧ O ≠ projectiveQuadric Q) → m = 3 ∨ m = 4) ∧
    (∀ {O : Set (ℙ F V)}, IsMOvoid Q O 3 →
      ∃ L : Set (Projectivization.Subspace F V),
        IsOneSystem Q L ∧ O = ⋃ ℓ ∈ L, (ℓ : Set (ℙ F V))) :=
  ⟨fun hO hn ↦ m_eq_three_or_four_of_nontrivial_isMOvoid_qminus7_two hF hQ hO hn,
    fun hO ↦ exists_isOneSystem_of_three_ovoid_qminus7_two hF hQ hO⟩

end Papers.arxiv_2111_07350
