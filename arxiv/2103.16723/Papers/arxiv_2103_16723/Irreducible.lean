module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José C. Rosales, M. B. Branco, Márcio A.
   Traesel, "Numerical semigroups with concentration two", arXiv:2103.16723,
   https://arxiv.org/abs/2103.16723. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_16723.Concentration

/-!
# Numerical Semigroups with Concentration Two: Irreducibility and the α-Gap

Formalization of irreducibility, symmetry, and pseudo-symmetry from Section 1 together with the
`α`-gap and Proposition 26 from Section 5 of José C. Rosales, M. B. Branco, and Márcio A. Traesel,
"Numerical semigroups with concentration two" (`arXiv:2103.16723`), under standard Lean axioms.

## Main declarations

- **Irreducibility and pseudo-symmetry**:
  `Papers.arxiv_2103_16723.IsIrreducibleNumerical`,
  `Papers.arxiv_2103_16723.isIrreducibleNumerical_def`,
  `Papers.arxiv_2103_16723.isIrreducibleNumerical_iff`,
  `Papers.arxiv_2103_16723.isIrreducibleNumerical_top`,
  `Papers.arxiv_2103_16723.isIrreducibleNumerical_iff_le`,
  `Papers.arxiv_2103_16723.IsPseudoSymmetricNumerical`,
  `Papers.arxiv_2103_16723.isPseudoSymmetricNumerical_def`,
  `Papers.arxiv_2103_16723.isPseudoSymmetricNumerical_iff`,
  `Papers.arxiv_2103_16723.isPseudoSymmetricNumerical_iff_toNat`.
- **Frobenius-complementary gaps and `α(S)`**:
  `Papers.arxiv_2103_16723.frobCompGaps`,
  `Papers.arxiv_2103_16723.frobCompGaps_def`,
  `Papers.arxiv_2103_16723.mem_frobCompGaps_iff`,
  `Papers.arxiv_2103_16723.mem_frobCompGaps_iff_nat`,
  `Papers.arxiv_2103_16723.frobCompGaps_subset_numericalGaps`,
  `Papers.arxiv_2103_16723.finite_frobCompGaps`,
  `Papers.arxiv_2103_16723.alphaGap`,
  `Papers.arxiv_2103_16723.alphaGap_def`,
  `Papers.arxiv_2103_16723.alphaGap_mem`,
  `Papers.arxiv_2103_16723.le_alphaGap`,
  `Papers.arxiv_2103_16723.two_mul_alphaGap_gt`,
  `Papers.arxiv_2103_16723.alphaGap_lt_frobenius`,
  `Papers.arxiv_2103_16723.alphaGap_mem_specialGaps`,
  `Papers.arxiv_2103_16723.insertSpecialGap_alphaGap_numericalFrobenius`.
- **Irreducibility and symmetry characterizations**:
  `Papers.arxiv_2103_16723.isNumericalSemigroup_insertSpecialGap_alphaGap`,
  `Papers.arxiv_2103_16723.coe_insertSpecialGap_alphaGap`,
  `Papers.arxiv_2103_16723.insertSpecialGap_alphaGap_spec`,
  `Papers.arxiv_2103_16723.isIrreducibleNumerical_iff_frobCompGaps_eq_empty`,
  `Papers.arxiv_2103_16723.isIrreducibleNumerical_iff_isMaximal_fixedFrobenius`,
  `Papers.arxiv_2103_16723.isSymmetricNumerical_iff_isIrreducibleNumerical_and_odd_frobenius`.

## Source correspondence

- `\label{S1}` (lines 135–136): `IsIrreducibleNumerical`, `IsPseudoSymmetricNumerical`,
  `isSymmetricNumerical_iff_isIrreducibleNumerical_and_odd_frobenius`.
- `\label{S5}`, `\label{26}` (also `\label{30}` on line 485) and line 503: `frobCompGaps`,
  `alphaGap`, `isIrreducibleNumerical_iff_isMaximal_fixedFrobenius`,
  `isNumericalSemigroup_insertSpecialGap_alphaGap`, `coe_insertSpecialGap_alphaGap`,
  `insertSpecialGap_alphaGap_spec`, `isIrreducibleNumerical_iff_frobCompGaps_eq_empty`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_16723

open AddSubmonoid

section IrreducibilityAndAlphaGap

/-- A numerical semigroup `S` is *irreducible* if it cannot be written as `T₁ ⊓ T₂` for any
numerical semigroups `T₁, T₂` strictly containing `S`. -/
def IsIrreducibleNumerical (S : AddSubmonoid ℕ) : Prop :=
  S.IsNumericalSemigroup ∧
    ∀ T₁ T₂ : AddSubmonoid ℕ,
      T₁.IsNumericalSemigroup → T₂.IsNumericalSemigroup → S < T₁ → S < T₂ → T₁ ⊓ T₂ ≠ S

/-- Definitional unfolding of `IsIrreducibleNumerical`. -/
lemma isIrreducibleNumerical_def (S : AddSubmonoid ℕ) :
    IsIrreducibleNumerical S =
      (S.IsNumericalSemigroup ∧
        ∀ T₁ T₂ : AddSubmonoid ℕ,
          T₁.IsNumericalSemigroup → T₂.IsNumericalSemigroup → S < T₁ → S < T₂ → T₁ ⊓ T₂ ≠ S) :=
  rfl

/-- Characterization of `IsIrreducibleNumerical`. -/
@[simp, grind =]
theorem isIrreducibleNumerical_iff {S : AddSubmonoid ℕ} :
    IsIrreducibleNumerical S ↔
      S.IsNumericalSemigroup ∧
        ∀ T₁ T₂ : AddSubmonoid ℕ,
          T₁.IsNumericalSemigroup → T₂.IsNumericalSemigroup → S < T₁ → S < T₂ → T₁ ⊓ T₂ ≠ S :=
  .rfl

/-- The full numerical semigroup `⊤` is irreducible. -/
theorem isIrreducibleNumerical_top : IsIrreducibleNumerical ⊤ :=
  ⟨isNumericalSemigroup_top, fun _ _ _ _ hT₁ _ _ ↦ absurd hT₁ (not_lt_of_ge le_top)⟩

/-- Order-theoretic formulation of irreducibility using `≤` in place of `<`. -/
theorem isIrreducibleNumerical_iff_le {S : AddSubmonoid ℕ} :
    IsIrreducibleNumerical S ↔
      S.IsNumericalSemigroup ∧
        ∀ T₁ T₂ : AddSubmonoid ℕ,
          T₁.IsNumericalSemigroup → T₂.IsNumericalSemigroup →
          S ≤ T₁ → S ≤ T₂ → T₁ ⊓ T₂ = S → T₁ = S ∨ T₂ = S := by
  rw [isIrreducibleNumerical_iff]
  refine and_congr_right fun _ ↦ ⟨fun h T₁ T₂ hT₁ hT₂ h1 h2 hinf ↦ ?_, ?_⟩
  · by_contra hnot; rw [not_or] at hnot
    exact h T₁ T₂ hT₁ hT₂ (lt_of_le_of_ne h1 (Ne.symm hnot.1))
      (lt_of_le_of_ne h2 (Ne.symm hnot.2)) hinf
  · intro h T₁ T₂ hT₁ hT₂ h1 h2 hinf
    rcases h T₁ T₂ hT₁ hT₂ h1.le h2.le hinf with rfl | rfl
    · exact absurd h1 (lt_irrefl _)
    · exact absurd h2 (lt_irrefl _)

/-- A numerical semigroup `S` is *pseudo-symmetric* if it is irreducible and has even Frobenius
number. -/
def IsPseudoSymmetricNumerical (S : AddSubmonoid ℕ) : Prop :=
  IsIrreducibleNumerical S ∧ Even S.numericalFrobenius

/-- Definitional unfolding of `IsPseudoSymmetricNumerical`. -/
lemma isPseudoSymmetricNumerical_def (S : AddSubmonoid ℕ) :
    IsPseudoSymmetricNumerical S = (IsIrreducibleNumerical S ∧ Even S.numericalFrobenius) := rfl

/-- Characterization of `IsPseudoSymmetricNumerical`. -/
@[simp, grind =]
theorem isPseudoSymmetricNumerical_iff {S : AddSubmonoid ℕ} :
    IsPseudoSymmetricNumerical S ↔ IsIrreducibleNumerical S ∧ Even S.numericalFrobenius := .rfl

/-- Natural-number Frobenius formulation of pseudo-symmetry (`S ≠ ⊤` and `Even F(S).toNat`). -/
theorem isPseudoSymmetricNumerical_iff_toNat {S : AddSubmonoid ℕ} :
    IsPseudoSymmetricNumerical S ↔
      IsIrreducibleNumerical S ∧ S ≠ ⊤ ∧ Even S.numericalFrobenius.toNat := by
  rw [isPseudoSymmetricNumerical_iff]
  refine ⟨fun ⟨hIrr, hEv⟩ ↦ ?_, fun ⟨hIrr, hne, hEv⟩ ↦ ⟨hIrr, ?_⟩⟩
  · have hne : S ≠ ⊤ := by
      rintro rfl; rw [numericalFrobenius_top] at hEv
      exact (Int.not_even_iff_odd.mpr (by decide : Odd (-1 : ℤ))) hEv
    have hf : (S.numericalFrobenius.toNat : ℤ) = S.numericalFrobenius :=
      Int.toNat_of_nonneg (numericalFrobenius_nonneg hIrr.1 hne)
    obtain ⟨k, hk⟩ := hEv
    exact ⟨hIrr, hne, k.toNat, by omega⟩
  · have hf : (S.numericalFrobenius.toNat : ℤ) = S.numericalFrobenius :=
      Int.toNat_of_nonneg (numericalFrobenius_nonneg hIrr.1 hne)
    obtain ⟨k, hk⟩ := hEv
    exact ⟨k, by omega⟩

/-- The set of gaps `x ∉ S` such that `F(S) - x ∉ S` and `2 * x ≠ F(S)`. -/
def frobCompGaps (S : AddSubmonoid ℕ) : Set ℕ :=
  {x : ℕ | x ∉ S ∧ (∀ y ∈ S, (y : ℤ) ≠ S.numericalFrobenius - (x : ℤ)) ∧
    2 * (x : ℤ) ≠ S.numericalFrobenius}

/-- Definitional unfolding of `frobCompGaps`. -/
lemma frobCompGaps_def (S : AddSubmonoid ℕ) :
    frobCompGaps S =
      {x : ℕ | x ∉ S ∧ (∀ y ∈ S, (y : ℤ) ≠ S.numericalFrobenius - (x : ℤ)) ∧
        2 * (x : ℤ) ≠ S.numericalFrobenius} := rfl

/-- Membership characterization of `frobCompGaps`. -/
@[simp, grind =]
theorem mem_frobCompGaps_iff {S : AddSubmonoid ℕ} {x : ℕ} :
    x ∈ frobCompGaps S ↔
      x ∉ S ∧ (∀ y ∈ S, (y : ℤ) ≠ S.numericalFrobenius - (x : ℤ)) ∧
        2 * (x : ℤ) ≠ S.numericalFrobenius := .rfl

/-- Natural-number characterization of `frobCompGaps S` for a proper numerical semigroup `S ≠ ⊤`. -/
theorem mem_frobCompGaps_iff_nat {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) {x : ℕ} :
    x ∈ frobCompGaps S ↔
      x ∉ S ∧ S.numericalFrobenius.toNat - x ∉ S ∧ 2 * x ≠ S.numericalFrobenius.toNat := by
  have hf : (S.numericalFrobenius.toNat : ℤ) = S.numericalFrobenius :=
    Int.toNat_of_nonneg (numericalFrobenius_nonneg hS hne)
  rw [mem_frobCompGaps_iff]; constructor
  · rintro ⟨hx, hy, h2x⟩
    have hle : (x : ℤ) ≤ S.numericalFrobenius := by
      by_contra! hgt; exact hx (mem_of_numericalFrobenius_lt hS hgt)
    refine ⟨hx, fun hsub ↦ hy (S.numericalFrobenius.toNat - x) hsub (by omega), fun h2 ↦ h2x ?_⟩
    omega
  · rintro ⟨hx, hsub, h2x⟩
    have hlt : x < S.numericalFrobenius.toNat := by
      by_contra! hle
      have h0 : S.numericalFrobenius.toNat - x = 0 := by omega
      exact hsub (h0.symm ▸ S.zero_mem)
    refine ⟨hx, fun y hy heq ↦ hsub ?_, fun h2 ↦ h2x ?_⟩
    · have hy_eq : S.numericalFrobenius.toNat - x = y := by omega
      rwa [hy_eq]
    · omega

/-- Every element of `frobCompGaps S` is a gap of `S`. -/
theorem frobCompGaps_subset_numericalGaps (S : AddSubmonoid ℕ) :
    frobCompGaps S ⊆ S.numericalGaps := fun _ hx ↦ (mem_numericalGaps S).mpr hx.1

/-- For any numerical semigroup `S`, `frobCompGaps S` is finite. -/
theorem finite_frobCompGaps {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    (frobCompGaps S).Finite :=
  hS.finite_numericalGaps.subset (frobCompGaps_subset_numericalGaps S)

/-- The largest gap `α(S) = max {x ∈ ℕ \ S | F(S) - x ∉ S ∧ 2 * x ≠ F(S)}` (defaulting to `0`
when `frobCompGaps S = ∅`). -/
noncomputable def alphaGap (S : AddSubmonoid ℕ) : ℕ := sSup (frobCompGaps S)

/-- Definitional unfolding of `alphaGap`. -/
lemma alphaGap_def (S : AddSubmonoid ℕ) : alphaGap S = sSup (frobCompGaps S) := rfl

private lemma ne_top_of_nonempty_frobCompGaps {S : AddSubmonoid ℕ}
    (hne : (frobCompGaps S).Nonempty) : S ≠ ⊤ := by
  rintro rfl; obtain ⟨x, hx⟩ := hne; exact hx.1 trivial

/-- When `frobCompGaps S` is nonempty for a numerical semigroup `S`, `alphaGap S` belongs to
`frobCompGaps S`. -/
theorem alphaGap_mem {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : (frobCompGaps S).Nonempty) : alphaGap S ∈ frobCompGaps S :=
  Nat.sSup_mem hne (finite_frobCompGaps hS).bddAbove

/-- Every element of `frobCompGaps S` is at most `alphaGap S`. -/
theorem le_alphaGap {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {x : ℕ}
    (hx : x ∈ frobCompGaps S) : x ≤ alphaGap S :=
  le_csSup (finite_frobCompGaps hS).bddAbove hx

/-- When `frobCompGaps S` is nonempty, `F(S) < 2 * alphaGap S`. -/
theorem two_mul_alphaGap_gt {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : (frobCompGaps S).Nonempty) : S.numericalFrobenius < 2 * (alphaGap S : ℤ) := by
  have hSne : S ≠ ⊤ := ne_top_of_nonempty_frobCompGaps hne
  have hf : (S.numericalFrobenius.toNat : ℤ) = S.numericalFrobenius :=
    Int.toNat_of_nonneg (numericalFrobenius_nonneg hS hSne)
  have ha := (mem_frobCompGaps_iff_nat hS hSne).mp (alphaGap_mem hS hne)
  by_contra! hle
  have hcomp_mem : S.numericalFrobenius.toNat - alphaGap S ∈ frobCompGaps S := by
    rw [mem_frobCompGaps_iff_nat hS hSne]
    refine ⟨ha.2.1, ?_, by omega⟩
    rw [show S.numericalFrobenius.toNat - (S.numericalFrobenius.toNat - alphaGap S) =
      alphaGap S by omega]
    exact ha.1
  have hle_a := le_alphaGap hS hcomp_mem; omega

/-- When `frobCompGaps S` is nonempty, `alphaGap S < F(S)`. -/
theorem alphaGap_lt_frobenius {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : (frobCompGaps S).Nonempty) : (alphaGap S : ℤ) < S.numericalFrobenius := by
  have hSne : S ≠ ⊤ := ne_top_of_nonempty_frobCompGaps hne
  have ha := (mem_frobCompGaps_iff_nat hS hSne).mp (alphaGap_mem hS hne)
  have hf : (S.numericalFrobenius.toNat : ℤ) = S.numericalFrobenius :=
    Int.toNat_of_nonneg (numericalFrobenius_nonneg hS hSne)
  by_contra! hle
  have h0 : S.numericalFrobenius.toNat - alphaGap S = 0 := by omega
  exact ha.2.1 (h0.symm ▸ S.zero_mem)

/-- When `frobCompGaps S` is nonempty, `alphaGap S` is a special gap of `S`. -/
theorem alphaGap_mem_specialGaps {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : (frobCompGaps S).Nonempty) : alphaGap S ∈ S.specialGaps := by
  have ha := alphaGap_mem hS hne
  have h2a := two_mul_alphaGap_gt hS hne
  rw [mem_specialGaps_iff_add hS]
  refine ⟨ha.1, mem_of_numericalFrobenius_lt hS (by push_cast; exact h2a), fun s hs hspos ↦ ?_⟩
  by_contra hnot
  have hmem : alphaGap S + s ∈ frobCompGaps S := by
    rw [mem_frobCompGaps_iff]
    exact ⟨hnot, fun y hy heq ↦ ha.2.1 (y + s) (S.add_mem hy hs) (by omega), by omega⟩
  have hle := le_alphaGap hS hmem; omega

/-- Adjoining `alphaGap S` preserves the Frobenius number whenever `frobCompGaps S` is nonempty. -/
theorem insertSpecialGap_alphaGap_numericalFrobenius {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : (frobCompGaps S).Nonempty) :
    (S.insertSpecialGap (alphaGap S)).numericalFrobenius = S.numericalFrobenius :=
  numericalFrobenius_insertSpecialGap_of_lt hS (alphaGap_mem_specialGaps hS hne)
    (alphaGap_lt_frobenius hS hne)

end IrreducibilityAndAlphaGap

section IrreducibilityCharacterizations

/-- Adjoining `alphaGap S` produces a numerical semigroup. -/
theorem isNumericalSemigroup_insertSpecialGap_alphaGap {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) : (S.insertSpecialGap (alphaGap S)).IsNumericalSemigroup :=
  isNumericalSemigroup_insertSpecialGap hS (alphaGap S)

/-- Underlying carrier of `S.insertSpecialGap (alphaGap S)` when `frobCompGaps S` is nonempty. -/
theorem coe_insertSpecialGap_alphaGap {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : (frobCompGaps S).Nonempty) :
    ((S.insertSpecialGap (alphaGap S) : AddSubmonoid ℕ) : Set ℕ) =
      insert (alphaGap S) (S : Set ℕ) :=
  coe_insertSpecialGap (alphaGap_mem_specialGaps hS hne)

/-- Summary of the properties of `S.insertSpecialGap (alphaGap S)` when `frobCompGaps S` is
nonempty. -/
theorem insertSpecialGap_alphaGap_spec {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : (frobCompGaps S).Nonempty) :
    (S.insertSpecialGap (alphaGap S)).IsNumericalSemigroup ∧
      ((S.insertSpecialGap (alphaGap S) : AddSubmonoid ℕ) : Set ℕ) =
        insert (alphaGap S) (S : Set ℕ) ∧
      (S.insertSpecialGap (alphaGap S)).numericalFrobenius = S.numericalFrobenius :=
  ⟨isNumericalSemigroup_insertSpecialGap_alphaGap hS, coe_insertSpecialGap_alphaGap hS hne,
    insertSpecialGap_alphaGap_numericalFrobenius hS hne⟩

private lemma frobenius_mem_of_frobCompGaps_empty {S T : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) (hemp : frobCompGaps S = ∅)
    (hsub : S < T) : S.numericalFrobenius.toNat ∈ T := by
  obtain ⟨x, hxT, hxS⟩ : ∃ x ∈ T, x ∉ S := by
    by_contra! hle; exact hsub.ne' (le_antisymm hle hsub.le)
  have hf : (S.numericalFrobenius.toNat : ℤ) = S.numericalFrobenius :=
    Int.toNat_of_nonneg (numericalFrobenius_nonneg hS hne)
  have hx_not : x ∉ frobCompGaps S := by rw [hemp]; exact Set.notMem_empty x
  rw [mem_frobCompGaps_iff_nat hS hne] at hx_not; push Not at hx_not
  by_cases hsubS : S.numericalFrobenius.toNat - x ∈ S
  · have hx_le : x ≤ S.numericalFrobenius.toNat := by
      by_contra! hgt; exact hxS (mem_of_numericalFrobenius_lt hS (by omega))
    have hsum : x + (S.numericalFrobenius.toNat - x) ∈ T := T.add_mem hxT (hsub.le hsubS)
    rwa [show x + (S.numericalFrobenius.toNat - x) = S.numericalFrobenius.toNat by omega] at hsum
  · have h2x : 2 * x = S.numericalFrobenius.toNat := hx_not hxS hsubS
    have hsum : x + x ∈ T := T.add_mem hxT hxT
    rwa [show x + x = S.numericalFrobenius.toNat by omega] at hsum

/-- A numerical semigroup `S` is irreducible if and only if `frobCompGaps S = ∅`. -/
theorem isIrreducibleNumerical_iff_frobCompGaps_eq_empty {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) : IsIrreducibleNumerical S ↔ frobCompGaps S = ∅ := by
  rw [isIrreducibleNumerical_iff]; constructor
  · rintro ⟨_, hIrr⟩; by_contra hemp
    have hne : (frobCompGaps S).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hSne : S ≠ ⊤ := ne_top_of_nonempty_frobCompGaps hne
    have hsg := alphaGap_mem_specialGaps hS hne
    let T₁ := S.insertFrobenius; let T₂ := S.insertSpecialGap (alphaGap S)
    have hlt₁ : S < T₁ := lt_of_le_of_ne
      (fun _ hn ↦ (mem_insertFrobenius_iff hS hSne).mpr (Or.inr hn)) fun hEq ↦ by
        have hmem : S.numericalFrobenius.toNat ∈ T₁ :=
          (mem_insertFrobenius_iff hS hSne).mpr (Or.inl rfl)
        rw [← hEq] at hmem
        exact numericalFrobenius_toNat_notMem hS hSne hmem
    have hlt₂ : S < T₂ := lt_of_le_of_ne
      (fun _ hn ↦ (mem_insertSpecialGap_iff hsg).mpr (Or.inr hn)) fun hEq ↦ by
        have hmem : alphaGap S ∈ T₂ := (mem_insertSpecialGap_iff hsg).mpr (Or.inl rfl)
        rw [← hEq] at hmem
        exact (alphaGap_mem hS hne).1 hmem
    have hinf : T₁ ⊓ T₂ = S := by
      have hlt_af := alphaGap_lt_frobenius hS hne
      refine le_antisymm ?_ (le_inf hlt₁.le hlt₂.le)
      rintro n ⟨hn₁, hn₂⟩
      change n ∈ S.insertFrobenius at hn₁
      change n ∈ S.insertSpecialGap (alphaGap S) at hn₂
      rw [mem_insertFrobenius_iff hS hSne] at hn₁; rw [mem_insertSpecialGap_iff hsg] at hn₂
      rcases hn₁ with rfl | hnS <;> [rcases hn₂ with heq | hnS; exact hnS]
      · omega
      · exact hnS
    exact hIrr T₁ T₂ (isNumericalSemigroup_insertFrobenius hS)
      (isNumericalSemigroup_insertSpecialGap_alphaGap hS) hlt₁ hlt₂ hinf
  · intro hemp; refine ⟨hS, fun T₁ T₂ _ _ h1 h2 hinf ↦ ?_⟩
    have hSne : S ≠ ⊤ := by rintro rfl; exact not_lt_of_ge le_top h1
    have hmem : S.numericalFrobenius.toNat ∈ T₁ ⊓ T₂ :=
      ⟨frobenius_mem_of_frobCompGaps_empty hS hSne hemp h1,
        frobenius_mem_of_frobCompGaps_empty hS hSne hemp h2⟩
    rw [hinf] at hmem
    exact numericalFrobenius_toNat_notMem hS hSne hmem

/-- A numerical semigroup `S` is irreducible if and only if it is maximal among numerical
semigroups sharing the same Frobenius number `S.numericalFrobenius`. -/
theorem isIrreducibleNumerical_iff_isMaximal_fixedFrobenius {S : AddSubmonoid ℕ} :
    IsIrreducibleNumerical S ↔
      S.IsNumericalSemigroup ∧
        ∀ T : AddSubmonoid ℕ,
          T.IsNumericalSemigroup → T.numericalFrobenius = S.numericalFrobenius → S ≤ T → T = S := by
  constructor
  · intro hIrr; have hS := hIrr.1
    have hemp := (isIrreducibleNumerical_iff_frobCompGaps_eq_empty hS).mp hIrr
    refine ⟨hS, fun T hT hTF hle ↦ ?_⟩; by_contra hne
    rcases eq_or_ne S ⊤ with rfl | hSne
    · exact hne (top_unique hle)
    · have hf :=
        frobenius_mem_of_frobCompGaps_empty hS hSne hemp (lt_of_le_of_ne hle (Ne.symm hne))
      rcases eq_or_ne T ⊤ with rfl | hTne
      · have htop := numericalFrobenius_top
        have hpos := numericalFrobenius_nonneg hS hSne; omega
      · rw [← hTF] at hf
        exact numericalFrobenius_toNat_notMem hT hTne hf
  · rintro ⟨hS, hmax⟩; rw [isIrreducibleNumerical_iff_frobCompGaps_eq_empty hS]; by_contra hemp
    have hne : (frobCompGaps S).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hspec := insertSpecialGap_alphaGap_spec hS hne
    have hsg := alphaGap_mem_specialGaps hS hne
    have heq := hmax _ hspec.1 hspec.2.2 fun _ hn ↦ (mem_insertSpecialGap_iff hsg).mpr (Or.inr hn)
    have hmem : alphaGap S ∈ S.insertSpecialGap (alphaGap S) :=
      (mem_insertSpecialGap_iff hsg).mpr (Or.inl rfl)
    rw [heq] at hmem
    exact (alphaGap_mem hS hne).1 hmem

/-- A numerical semigroup is symmetric if and only if it is irreducible and its Frobenius number is
odd. -/
theorem isSymmetricNumerical_iff_isIrreducibleNumerical_and_odd_frobenius {S : AddSubmonoid ℕ} :
    S.IsSymmetricNumerical ↔ IsIrreducibleNumerical S ∧ Odd S.numericalFrobenius := by
  constructor
  · intro hSym; have hS := (isSymmetricNumerical_iff S).mp hSym |>.1
    have hodd : Odd S.numericalFrobenius := by
      have hc := ((isSymmetricNumerical_iff S).mp hSym).2
      have h1 := numericalFrobenius_add_one S; refine ⟨(S.numericalGenus : ℤ) - 1, ?_⟩; omega
    refine ⟨(isIrreducibleNumerical_iff_frobCompGaps_eq_empty hS).mpr ?_, hodd⟩
    rcases eq_or_ne S ⊤ with rfl | hSne
    · exact (isIrreducibleNumerical_iff_frobCompGaps_eq_empty isNumericalSemigroup_top).mp
        isIrreducibleNumerical_top
    · ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx
      have hx' := (mem_frobCompGaps_iff_nat hS hSne).mp hx
      have h1 := numericalFrobenius_add_one S
      have hf : (S.numericalFrobenius.toNat : ℤ) = S.numericalFrobenius :=
        Int.toNat_of_nonneg (numericalFrobenius_nonneg hS hSne)
      have hxlt : x < S.numericalConductor := by
        by_contra! hge; exact hx'.1 (mem_of_numericalConductor_le hS hge)
      have hdual := (isSymmetricNumerical_iff_forall_mem_iff_notMem hS).mp hSym x hxlt
      rw [show S.numericalConductor - 1 - x = S.numericalFrobenius.toNat - x by omega] at hdual
      exact hx'.1 (hdual.mpr hx'.2.1)
  · rintro ⟨hIrr, hOdd⟩
    rcases eq_or_ne S ⊤ with rfl | hSne
    · exact isSymmetricNumerical_top
    · have hS := hIrr.1; have hemp := (isIrreducibleNumerical_iff_frobCompGaps_eq_empty hS).mp hIrr
      rw [isSymmetricNumerical_iff_forall_mem_iff_notMem hS]; intro n hn
      have h1 := numericalFrobenius_add_one S
      have hf : (S.numericalFrobenius.toNat : ℤ) = S.numericalFrobenius :=
        Int.toNat_of_nonneg (numericalFrobenius_nonneg hS hSne)
      rw [show S.numericalConductor - 1 - n = S.numericalFrobenius.toNat - n by omega]
      refine ⟨fun hnS hmem ↦ ?_, fun hnot ↦ by_contra fun hnS ↦ ?_⟩
      · have hsum : n + (S.numericalFrobenius.toNat - n) ∈ S := S.add_mem hnS hmem
        rw [show n + (S.numericalFrobenius.toNat - n) = S.numericalFrobenius.toNat by omega]
          at hsum
        exact numericalFrobenius_toNat_notMem hS hSne hsum
      · have h2n : 2 * n ≠ S.numericalFrobenius.toNat := fun heq ↦ by
          obtain ⟨k, hk⟩ := hOdd; omega
        have hmem : n ∈ frobCompGaps S := (mem_frobCompGaps_iff_nat hS hSne).mpr ⟨hnS, hnot, h2n⟩
        rw [hemp] at hmem; exact hmem

end IrreducibilityCharacterizations

end Papers.arxiv_2103_16723
