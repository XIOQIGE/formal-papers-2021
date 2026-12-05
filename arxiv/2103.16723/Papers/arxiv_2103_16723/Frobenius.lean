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

public import Papers.arxiv_2103_16723.Irreducible

/-!
# Numerical Semigroups with Concentration Two: Fixed Frobenius Number

Formalization of the fixed-Frobenius families `C₂(F)` and `I(C₂(F))`, special-gap insertion,
iterated `α`-insertion, associated irreducible numerical semigroups, and the equivalence-class
partition of `C₂(F)` from Sections 1 and 5 of José C. Rosales, M. B. Branco, and Márcio A. Traesel,
"Numerical semigroups with concentration two" (`arXiv:2103.16723`), under standard Lean axioms.

## Main declarations

- **Fixed-Frobenius sets, finiteness, and special-gap insertion**:
  `Papers.arxiv_2103_16723.not_isHalfLineNumerical_of_concentration_two`,
  `Papers.arxiv_2103_16723.deltaSemigroup_eq_halfLineSemigroup`,
  `Papers.arxiv_2103_16723.eq_deltaSemigroup_of_isHalfLineNumerical`,
  `Papers.arxiv_2103_16723.mem_minimalGenerators_insertSpecialGap_self`,
  `Papers.arxiv_2103_16723.eraseMinGen_insertSpecialGap_self`,
  `Papers.arxiv_2103_16723.insertSpecialGap_eraseMinGen_self`,
  `Papers.arxiv_2103_16723.frobCompGaps_insertSpecialGap_subset`,
  `Papers.arxiv_2103_16723.concTwoFixedFrob`,
  `Papers.arxiv_2103_16723.concTwoFixedFrob_def`,
  `Papers.arxiv_2103_16723.mem_concTwoFixedFrob_iff`,
  `Papers.arxiv_2103_16723.irredConcTwoFixedFrob`,
  `Papers.arxiv_2103_16723.irredConcTwoFixedFrob_def`,
  `Papers.arxiv_2103_16723.mem_irredConcTwoFixedFrob_iff`,
  `Papers.arxiv_2103_16723.finite_concTwoFixedFrob`,
  `Papers.arxiv_2103_16723.finite_irredConcTwoFixedFrob`,
  `Papers.arxiv_2103_16723.mem_closure_finset_iff`,
  `Papers.arxiv_2103_16723.mem_concTwoFixedFrob_of_finset`,
  `Papers.arxiv_2103_16723.frobCompGaps_eq_filter_range`,
  `Papers.arxiv_2103_16723.lemma_twentyseven_counterexample`,
  `Papers.arxiv_2103_16723.insertSpecialGap_mem_concTwoFixedFrob_iff`.
- **Iterated `α`-insertion and associated irreducible semigroups**:
  `Papers.arxiv_2103_16723.sub_one_le_alphaGap_of_mem_concTwoFixedFrob`,
  `Papers.arxiv_2103_16723.insertSpecialGap_alphaGap_mem_concTwoFixedFrob`,
  `Papers.arxiv_2103_16723.alphaIter`,
  `Papers.arxiv_2103_16723.alphaIter_def`,
  `Papers.arxiv_2103_16723.alphaIter_zero`,
  `Papers.arxiv_2103_16723.alphaIter_succ`,
  `Papers.arxiv_2103_16723.alphaIter_succ_of_isIrreducible`,
  `Papers.arxiv_2103_16723.alphaIter_succ_of_not_isIrreducible`,
  `Papers.arxiv_2103_16723.alphaIter_mem_concTwoFixedFrob`,
  `Papers.arxiv_2103_16723.associatedIrreducible`,
  `Papers.arxiv_2103_16723.associatedIrreducible_def`,
  `Papers.arxiv_2103_16723.isIrreducibleNumerical_associatedIrreducible`,
  `Papers.arxiv_2103_16723.exists_pos_isIrreducibleNumerical_alphaIter`,
  `Papers.arxiv_2103_16723.associatedIrreducible_mem_irredConcTwoFixedFrob`,
  `Papers.arxiv_2103_16723.associatedIrreducible_eq_self_of_isIrreducible`,
  `Papers.arxiv_2103_16723.associatedIrreducible_insertSpecialGap_alphaGap`,
  `Papers.arxiv_2103_16723.le_associatedIrreducible`.
- **Equivalence relation and partition of `C₂(F)`**:
  `Papers.arxiv_2103_16723.concTwoEquiv`,
  `Papers.arxiv_2103_16723.concTwoEquiv_def`,
  `Papers.arxiv_2103_16723.concTwoEquiv_iff`,
  `Papers.arxiv_2103_16723.concTwoClass`,
  `Papers.arxiv_2103_16723.concTwoClass_def`,
  `Papers.arxiv_2103_16723.mem_concTwoClass_iff`,
  `Papers.arxiv_2103_16723.self_mem_concTwoClass`,
  `Papers.arxiv_2103_16723.delta_mem_concTwoClass`,
  `Papers.arxiv_2103_16723.numericalGenus_le_of_mem_concTwoClass`,
  `Papers.arxiv_2103_16723.setOf_concTwoClass_eq_irred`,
  `Papers.arxiv_2103_16723.disjoint_concTwoClass_of_ne`,
  `Papers.arxiv_2103_16723.biUnion_concTwoClass_eq_concTwoFixedFrob`,
  `Papers.arxiv_2103_16723.finite_concTwoClass`.

## Source correspondence

- `\label{S1}` (lines 138–145): `concTwoFixedFrob`, `irredConcTwoFixedFrob`,
  `finite_concTwoFixedFrob`, `finite_irredConcTwoFixedFrob`.
- `\label{S5}` (Section 5):
  - `\label{27}`: `lemma_twentyseven_counterexample`, `insertSpecialGap_mem_concTwoFixedFrob_iff`.
  - `\label{28}`: `sub_one_le_alphaGap_of_mem_concTwoFixedFrob`,
    `insertSpecialGap_alphaGap_mem_concTwoFixedFrob`, `alphaIter`, `alphaIter_mem_concTwoFixedFrob`,
    `exists_pos_isIrreducibleNumerical_alphaIter`, `associatedIrreducible`.
  - `\label{29}`: `concTwoEquiv`, `concTwoClass`, `setOf_concTwoClass_eq_irred`,
    `disjoint_concTwoClass_of_ne`, `biUnion_concTwoClass_eq_concTwoFixedFrob`,
    `finite_concTwoClass`.

## Formalization Notes

- **Lemma 27 (`\label{27}`, line 495)**: The compiled statement claims that adjoining any special
  gap `x ≠ F(S)` to a concentration-`2` semigroup `S` preserves concentration `2`. This fails when
  `x + 2 < m(S)`, witnessed by `lemma_twentyseven_counterexample` (`S = ⟨6, 8, 9, 10, 11, 13⟩`,
  `x = 3`). Adding `m(S) ≤ x + 2` gives the sharp equivalence
  `insertSpecialGap_mem_concTwoFixedFrob_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2103_16723

open AddSubmonoid

section Helpers

private lemma numericalGenus_le_of_le {S T : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hle : S ≤ T) : T.numericalGenus ≤ S.numericalGenus := by
  rw [numericalGenus_def, numericalGenus_def]
  exact Set.ncard_le_ncard (fun n hn ↦ by
    rw [mem_numericalGaps] at hn ⊢; exact fun hnS ↦ hn (hle hnS)) hS.finite_numericalGaps

/-- A numerical semigroup of concentration `2` is not a half-line numerical semigroup. -/
theorem not_isHalfLineNumerical_of_concentration_two {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hc : numericalConcentration S = 2) :
    ¬ IsHalfLineNumerical S := fun hhalf ↦ by
  have h1 := (numericalConcentration_eq_one_iff_isHalfLineNumerical hS).mpr hhalf; omega

/-- For every `F : ℕ`, `deltaSemigroup F` coincides with `halfLineSemigroup (F + 1)`. -/
theorem deltaSemigroup_eq_halfLineSemigroup (F : ℕ) :
    deltaSemigroup F = halfLineSemigroup (F + 1) := by
  ext n; simp [mem_halfLineSemigroup_iff, mem_deltaSemigroup_iff]

/-- Any half-line numerical semigroup `S` with Frobenius number `F ≥ 2` equals `deltaSemigroup F`.
-/
theorem eq_deltaSemigroup_of_isHalfLineNumerical {S : AddSubmonoid ℕ} {F : ℕ}
    (hF : 2 ≤ F) (hSF : S.numericalFrobenius = F) (hhalf : IsHalfLineNumerical S) :
    S = deltaSemigroup F := by
  obtain ⟨_, m', _, hm'eq⟩ := isHalfLineNumerical_iff.mp hhalf
  have hm'_ge : 2 ≤ m' := by
    by_contra! hm'1
    have hT_top : S = ⊤ := by rw [hm'eq, (by omega : m' = 1), halfLineSemigroup_one]
    rw [hT_top, numericalFrobenius_top] at hSF; omega
  have hF' := numericalFrobenius_halfLineSemigroup hm'_ge
  rw [← hm'eq, hSF] at hF'
  rw [hm'eq, (by omega : m' = F + 1), deltaSemigroup_eq_halfLineSemigroup]

/-- A special gap `x ∈ S.specialGaps` is a minimal generator of `S.insertSpecialGap x`. -/
theorem mem_minimalGenerators_insertSpecialGap_self {S : AddSubmonoid ℕ} {x : ℕ}
    (hx : x ∈ S.specialGaps) : x ∈ (S.insertSpecialGap x).minimalGenerators := by
  rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
  refine ⟨(mem_insertSpecialGap_iff hx).mpr (Or.inl rfl),
    Nat.pos_of_ne_zero fun h0 ↦ hx.1 (h0 ▸ S.zero_mem), fun a ha b hb _ _ hab ↦ ?_⟩
  rw [mem_insertSpecialGap_iff hx] at ha hb
  have hsum : a + b ∈ S := S.add_mem (ha.resolve_left (by omega)) (hb.resolve_left (by omega))
  rw [← hab] at hsum; exact hx.1 hsum

/-- Erasing `x` from `S.insertSpecialGap x` for `x ∈ S.specialGaps` recovers `S`. -/
theorem eraseMinGen_insertSpecialGap_self {S : AddSubmonoid ℕ} {x : ℕ}
    (hx : x ∈ S.specialGaps) : (S.insertSpecialGap x).eraseMinGen x = S := by
  apply SetLike.coe_injective
  rw [coe_eraseMinGen (mem_minimalGenerators_insertSpecialGap_self hx), coe_insertSpecialGap hx,
    Set.insert_sdiff_self_of_notMem hx.1]

/-- Adjoining `x` back to `S.eraseMinGen x` when `x ∈ S.minimalGenerators` and
`x ∈ (S.eraseMinGen x).specialGaps` recovers `S`. -/
theorem insertSpecialGap_eraseMinGen_self {S : AddSubmonoid ℕ} {x : ℕ}
    (hx : x ∈ S.minimalGenerators) (hsg : x ∈ (S.eraseMinGen x).specialGaps) :
    (S.eraseMinGen x).insertSpecialGap x = S := by
  apply SetLike.coe_injective
  rw [coe_insertSpecialGap hsg, coe_eraseMinGen hx, Set.insert_sdiff_singleton,
    Set.insert_eq_of_mem (minimalGenerators_subset S hx)]

/-- Frobenius-preserving special-gap insertion shrinks `frobCompGaps`. -/
theorem frobCompGaps_insertSpecialGap_subset {S : AddSubmonoid ℕ} {x : ℕ}
    (hx : x ∈ S.specialGaps)
    (hF_eq : (S.insertSpecialGap x).numericalFrobenius = S.numericalFrobenius) :
    frobCompGaps (S.insertSpecialGap x) ⊆ frobCompGaps S := fun _ hy ↦ by
  rw [mem_frobCompGaps_iff] at hy ⊢; rw [hF_eq] at hy
  exact ⟨fun hyS ↦ hy.1 ((mem_insertSpecialGap_iff hx).mpr (Or.inr hyS)),
    fun z hzS heq ↦ hy.2.1 z ((mem_insertSpecialGap_iff hx).mpr (Or.inr hzS)) heq, hy.2.2⟩

private lemma two_le_multiplicity_of_ne_top {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) : 2 ≤ S.numericalMultiplicity := by
  have hpos := numericalMultiplicity_pos hS; by_contra! hlt
  have h1 : (1 : ℕ) ∈ S := by
    have hm1 : S.numericalMultiplicity = 1 := by omega
    rw [← hm1]; exact numericalMultiplicity_mem hS
  exact hne (eq_top_iff.mpr fun n _ ↦ by simpa using S.nsmul_mem h1 n)

private lemma multiplicity_lt_frobenius_of_not_isHalfLine {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne_half : ¬ IsHalfLineNumerical S) :
    (S.numericalMultiplicity : ℤ) < S.numericalFrobenius := by
  have hne : S ≠ ⊤ := fun htop ↦ hne_half (htop ▸ isHalfLineNumerical_top)
  by_contra! hle
  have hne_f : S.numericalFrobenius ≠ (S.numericalMultiplicity : ℤ) := fun hEq ↦ by
    have hmem : S.numericalFrobenius.toNat ∈ S := by
      rw [show S.numericalFrobenius.toNat = S.numericalMultiplicity by omega]
      exact numericalMultiplicity_mem hS
    exact numericalFrobenius_toNat_notMem hS hne hmem
  have hS_eq : S = halfLineSemigroup S.numericalMultiplicity := by
    ext n; rw [mem_halfLineSemigroup_iff]
    refine ⟨fun hn ↦ ?_, fun h ↦ ?_⟩
    · rcases eq_or_ne n 0 with rfl | hn0
      · exact Or.inl rfl
      · exact Or.inr (numericalMultiplicity_le hn (Nat.pos_of_ne_zero hn0))
    · rcases h with rfl | hmn
      · exact S.zero_mem
      · exact mem_of_numericalFrobenius_lt hS (by omega)
  exact hne_half ((isHalfLineNumerical_iff_eq_halfLine_multiplicity hS).mpr hS_eq)

end Helpers

section FixedFrobeniusSetsAndSpecialGaps

/-- The set `C₂(F)` of numerical semigroups with concentration `2` and Frobenius number `F`. -/
def concTwoFixedFrob (F : ℕ) : Set (AddSubmonoid ℕ) :=
  {S | S.IsNumericalSemigroup ∧ numericalConcentration S = 2 ∧ S.numericalFrobenius = F}

/-- Definitional unfolding of `concTwoFixedFrob`. -/
lemma concTwoFixedFrob_def (F : ℕ) :
    concTwoFixedFrob F =
      {S | S.IsNumericalSemigroup ∧ numericalConcentration S = 2 ∧ S.numericalFrobenius = F} :=
  rfl

/-- Membership characterization of `concTwoFixedFrob`. -/
@[simp, grind =]
theorem mem_concTwoFixedFrob_iff {F : ℕ} {S : AddSubmonoid ℕ} :
    S ∈ concTwoFixedFrob F ↔
      S.IsNumericalSemigroup ∧ numericalConcentration S = 2 ∧ S.numericalFrobenius = F := .rfl

/-- The set `I(C₂(F))` of irreducible numerical semigroups in `concTwoFixedFrob F`. -/
def irredConcTwoFixedFrob (F : ℕ) : Set (AddSubmonoid ℕ) :=
  {S ∈ concTwoFixedFrob F | IsIrreducibleNumerical S}

/-- Definitional unfolding of `irredConcTwoFixedFrob`. -/
lemma irredConcTwoFixedFrob_def (F : ℕ) :
    irredConcTwoFixedFrob F = {S ∈ concTwoFixedFrob F | IsIrreducibleNumerical S} := rfl

/-- Membership characterization of `irredConcTwoFixedFrob`. -/
@[simp, grind =]
theorem mem_irredConcTwoFixedFrob_iff {F : ℕ} {S : AddSubmonoid ℕ} :
    S ∈ irredConcTwoFixedFrob F ↔ S ∈ concTwoFixedFrob F ∧ IsIrreducibleNumerical S := .rfl

/-- For every `F : ℕ`, `concTwoFixedFrob F` is finite. -/
theorem finite_concTwoFixedFrob (F : ℕ) : (concTwoFixedFrob F).Finite := by
  refine (isNumericalSemigroup_deltaSemigroup F).finite_oversemigroupSet.subset ?_
  rintro S ⟨hS, _, hSF⟩
  refine ⟨hS, fun n hn ↦ ?_⟩
  rcases mem_deltaSemigroup_iff.mp hn with rfl | hFn
  · exact S.zero_mem
  · exact mem_of_numericalFrobenius_lt hS (by omega)

/-- For every `F : ℕ`, `irredConcTwoFixedFrob F` is finite. -/
theorem finite_irredConcTwoFixedFrob (F : ℕ) : (irredConcTwoFixedFrob F).Finite :=
  (finite_concTwoFixedFrob F).subset fun _ h ↦ h.1

/-- Finset membership characterization for `AddSubmonoid.closure (A : Set ℕ)` from generator
containment, finite additivity below `c`, a positive generator `a ∈ A`, and two-sum coverage of `B`
and `[c, c + a)`. -/
theorem mem_closure_finset_iff (A B : Finset ℕ) (a c : ℕ) (h0 : 0 ∈ B)
    (hA_sub : ∀ x ∈ A, x ∈ B ∨ c ≤ x) (hB_add : ∀ x ∈ B, ∀ y ∈ B, x + y ∈ B ∨ c ≤ x + y)
    (ha : a ∈ A) (hapos : 0 < a) (hB_cov : ∀ k ∈ B, k = 0 ∨ k ∈ A ∨ ∃ x ∈ A, ∃ y ∈ A, k = x + y)
    (hIco_cov : ∀ k ∈ Finset.Ico c (c + a), k = 0 ∨ k ∈ A ∨ ∃ x ∈ A, ∃ y ∈ A, k = x + y)
    (n : ℕ) : n ∈ AddSubmonoid.closure (A : Set ℕ) ↔ n ∈ B ∨ c ≤ n := by
  have hcov : ∀ k, (k = 0 ∨ k ∈ A ∨ ∃ x ∈ A, ∃ y ∈ A, k = x + y) →
      k ∈ AddSubmonoid.closure (A : Set ℕ) := by
    rintro k (rfl | hkA | ⟨x, hx, y, hy, rfl⟩)
    · exact zero_mem _
    · exact AddSubmonoid.subset_closure (Finset.mem_coe.mpr hkA)
    · exact add_mem (AddSubmonoid.subset_closure (Finset.mem_coe.mpr hx))
        (AddSubmonoid.subset_closure (Finset.mem_coe.mpr hy))
  refine mem_closure_iff_of_add_of_ge (P := fun k ↦ k ∈ B ∨ c ≤ k) (a := a) (c := c)
    (Or.inl h0) (fun x hx ↦ hA_sub x (Finset.mem_coe.mp hx)) ?_ (Finset.mem_coe.mpr ha) hapos
    ?_ ?_ n
  · rintro x y (hx | hx) (hy | hy) <;> [exact hB_add x hx y hy; exact Or.inr (by omega);
      exact Or.inr (by omega); exact Or.inr (by omega)]
  · rintro k hkc (hkB | hck) <;>
      [exact hcov k (hB_cov k hkB); exact absurd hck (not_le_of_gt hkc)]
  · intro k hck hkca; exact hcov k (hIco_cov k (Finset.mem_Ico.mpr ⟨hck, hkca⟩))

/-- Criterion for `S ∈ concTwoFixedFrob F` and `S.numericalMultiplicity = m` from a finite-below-`c`
membership description `∀ n, n ∈ S ↔ n ∈ B ∨ c ≤ n`. -/
theorem mem_concTwoFixedFrob_of_finset {S : AddSubmonoid ℕ} (B : Finset ℕ) (c F m : ℕ)
    (hS_mem : ∀ n, n ∈ S ↔ n ∈ B ∨ c ≤ n) (hFc : F < c) (hF_not : F ∉ B)
    (hF_above : ∀ k ∈ Finset.Ico (F + 1) c, k ∈ B) (hm_pos : 0 < m) (hm_mem : m ∈ B ∨ c ≤ m)
    (hm_min : ∀ x ∈ B, 0 < x → m ≤ x) (hnot_half : ∃ k ∈ Finset.Ico m c, k ∉ B)
    (hconc_above : ∀ k ∈ Finset.Ico (m + 1) c, k ∉ B → k + 1 ∈ B ∨ c ≤ k + 1) :
    S ∈ concTwoFixedFrob F ∧ S.numericalMultiplicity = m := by
  have hS : S.IsNumericalSemigroup :=
    isNumericalSemigroup_of_forall_ge c fun n hn ↦ (hS_mem n).mpr (Or.inr hn)
  have hSF : S.numericalFrobenius = F := numericalFrobenius_eq_of_notMem_of_forall_gt
    (fun hmem ↦ by rcases (hS_mem F).mp hmem with hB | hge <;> [exact hF_not hB; omega])
    fun k hk ↦ (hS_mem k).mpr (if hkc : k < c then Or.inl (hF_above k (Finset.mem_Ico.mpr
      ⟨by omega, hkc⟩)) else Or.inr (by omega))
  have hSm : S.numericalMultiplicity = m :=
    numericalMultiplicity_eq_of_forall_mem_imp hS ((hS_mem m).mpr hm_mem) hm_pos fun n hn hn0 ↦ by
      rcases (hS_mem n).mp hn with hnB | hnc
      · exact hm_min n hnB hn0
      · obtain ⟨k, hk, _⟩ := hnot_half; rw [Finset.mem_Ico] at hk; omega
  have hne_half : ¬ IsHalfLineNumerical S := fun hhalf ↦ by
    rw [isHalfLineNumerical_iff_eq_halfLine_multiplicity hS, hSm] at hhalf
    obtain ⟨k, hk, hkB⟩ := hnot_half; rw [Finset.mem_Ico] at hk
    have hkS : k ∈ S := by rw [hhalf, mem_halfLineSemigroup_iff]; omega
    rcases (hS_mem k).mp hkS with hB | hge <;> [exact hkB hB; omega]
  have hconc : numericalConcentration S = 2 := by
    rw [numericalConcentration_eq_two_iff_forall_notMem hS hne_half, hSm]; intro h hh hmh
    by_cases hhc : h < c
    · exact (hS_mem (h + 1)).mpr (hconc_above h (Finset.mem_Ico.mpr ⟨by omega, hhc⟩)
        fun hB ↦ hh ((hS_mem h).mpr (Or.inl hB)))
    · exact (hS_mem (h + 1)).mpr (Or.inr (by omega))
  exact ⟨⟨hS, hconc, hSF⟩, hSm⟩

/-- Finite-range filter expression for `frobCompGaps S` from a finite-below-`c` membership
description `∀ n, n ∈ S ↔ n ∈ B ∨ c ≤ n` when `S.numericalFrobenius = F` and `0 < F`. -/
theorem frobCompGaps_eq_filter_range {S : AddSubmonoid ℕ} (B : Finset ℕ) (c F : ℕ)
    (hS_mem : ∀ n, n ∈ S ↔ n ∈ B ∨ c ≤ n) (hS : S.IsNumericalSemigroup)
    (hSF : S.numericalFrobenius = F) (hFpos : 0 < F) :
    frobCompGaps S =
      (((Finset.range F).filter fun x ↦
        (x ∉ B ∧ x < c) ∧ (F - x ∉ B ∧ F - x < c) ∧ 2 * x ≠ F) : Finset ℕ) := by
  have hSne : S ≠ ⊤ := fun htop ↦ by rw [htop, numericalFrobenius_top] at hSF; omega
  have hnat : S.numericalFrobenius.toNat = F := by rw [hSF]; exact Int.toNat_natCast F
  ext x; rw [mem_frobCompGaps_iff_nat hS hSne, hnat, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_range, hS_mem, hS_mem]; constructor
  · rintro ⟨hx, hsub, h2x⟩
    have hlt : x < F := by
      by_contra! hle
      exact absurd ((hS_mem 0).mp S.zero_mem) (by rw [← (by omega : F - x = 0)]; exact hsub)
    exact ⟨hlt, ⟨fun hB ↦ hx (Or.inl hB), by omega⟩,
      ⟨fun hB ↦ hsub (Or.inl hB), by omega⟩, h2x⟩
  · rintro ⟨_, ⟨hxB, hxc⟩, ⟨hsubB, hsubc⟩, h2x⟩
    exact ⟨fun h ↦ h.elim hxB (by omega), fun h ↦ h.elim hsubB (by omega), h2x⟩

/-- Counterexample (`S = ⟨6, 8, 9, 10, 11, 13⟩`, `x = 3`) showing that adjoining a special gap
`x ≠ F(S)` to a concentration-`2` numerical semigroup need not preserve concentration `2` when
`x + 2 < m(S)`: here `numericalConcentration S = 2`, `3 ∈ S.specialGaps`, and
`(3 : ℤ) ≠ S.numericalFrobenius`, whereas `numericalConcentration (S.insertSpecialGap 3) = 3`. -/
theorem lemma_twentyseven_counterexample :
    let S := AddSubmonoid.closure ({6, 8, 9, 10, 11, 13} : Set ℕ)
    S.IsNumericalSemigroup ∧ numericalConcentration S = 2 ∧ 3 ∈ S.specialGaps ∧
      (3 : ℤ) ≠ S.numericalFrobenius ∧ (S.insertSpecialGap 3).IsNumericalSemigroup ∧
      numericalConcentration (S.insertSpecialGap 3) = 3 ∧
      numericalConcentration (S.insertSpecialGap 3) ≠ 2 := by
  intro S
  have hS_mem : ∀ n, n ∈ S ↔ n ∈ ({0, 6} : Finset ℕ) ∨ 8 ≤ n := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      mem_closure_finset_iff {6, 8, 9, 10, 11, 13} {0, 6} 6 8
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨⟨hS, hconc, hF⟩, _⟩ := mem_concTwoFixedFrob_of_finset {0, 6} 8 7 6 hS_mem
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_sg : 3 ∈ S.specialGaps := by
    rw [mem_specialGaps_iff_add hS]
    refine ⟨fun h3 ↦ by rw [hS_mem] at h3; simp at h3, (hS_mem 6).mpr (by decide),
      fun s hs hspos ↦ ?_⟩
    rw [hS_mem] at hs ⊢; simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢; omega
  let T := S.insertSpecialGap 3
  have hT_ns : T.IsNumericalSemigroup := isNumericalSemigroup_insertSpecialGap hS 3
  have hT_mem : ∀ n, n ∈ T ↔ n = 0 ∨ n = 3 ∨ n = 6 ∨ 8 ≤ n := fun n ↦ by
    rw [mem_insertSpecialGap_iff h3_sg, hS_mem]; simp; omega
  have hconcT_le : numericalConcentration T ≤ 3 :=
    (numericalConcentration_le_iff hT_ns).mpr fun s hs hs0 ↦ by
      rcases (hT_mem s).mp hs with rfl | rfl | rfl | hs8
      · exact absurd rfl hs0
      · have hle := nextIn_le ((hT_mem 6).mpr (by omega)) (by decide : 3 < 6); omega
      · have hle := nextIn_le ((hT_mem 8).mpr (by omega)) (by decide : 6 < 8); omega
      · have hle := nextIn_le ((hT_mem (s + 1)).mpr (by omega)) (by omega : s < s + 1); omega
  have hconcT_ge : 3 ≤ numericalConcentration T := by
    have hnext3 : 6 ≤ nextIn T 3 := by
      by_contra! hlt
      have hmem := nextIn_mem hT_ns 3; have hgt := lt_nextIn hT_ns 3; rw [hT_mem] at hmem; omega
    exact le_trans (by omega) (sub_le_numericalConcentration hT_ns ((hT_mem 3).mpr (by omega))
      (by decide))
  have hconcT : numericalConcentration (S.insertSpecialGap 3) = 3 := le_antisymm hconcT_le hconcT_ge
  exact ⟨hS, hconc, h3_sg, by rw [hF]; decide, hT_ns, hconcT, by rw [hconcT]; decide⟩

/-- Sharp characterization of when adjoining a special gap `x ≠ F(S)` preserves membership in
`concTwoFixedFrob F`: for `2 ≤ F`, `S ∈ concTwoFixedFrob F`, `x ∈ S.specialGaps`, and
`(x : ℤ) ≠ S.numericalFrobenius`, we have `S.insertSpecialGap x ∈ concTwoFixedFrob F` if and only
if `S.numericalMultiplicity ≤ x + 2`. -/
theorem insertSpecialGap_mem_concTwoFixedFrob_iff {F : ℕ} (hF : 2 ≤ F) {S : AddSubmonoid ℕ}
    (hS : S ∈ concTwoFixedFrob F) {x : ℕ} (hx : x ∈ S.specialGaps)
    (hne : (x : ℤ) ≠ S.numericalFrobenius) :
    S.insertSpecialGap x ∈ concTwoFixedFrob F ↔ S.numericalMultiplicity ≤ x + 2 := by
  obtain ⟨hS_ns, hS_conc, hS_F⟩ := mem_concTwoFixedFrob_iff.mp hS
  have hx_lt : (x : ℤ) < S.numericalFrobenius := by
    by_contra! hge; rcases eq_or_lt_of_le hge with heq | hgt
    · exact hne heq.symm
    · exact hx.1 (mem_of_numericalFrobenius_lt hS_ns hgt)
  let T := S.insertSpecialGap x
  have hT_ns : T.IsNumericalSemigroup := isNumericalSemigroup_insertSpecialGap hS_ns x
  have hT_F : T.numericalFrobenius = F :=
    (numericalFrobenius_insertSpecialGap_of_lt hS_ns hx hx_lt).trans hS_F
  have hT_not_half : ¬ IsHalfLineNumerical T := fun hhalf ↦ by
    have hEq := eq_deltaSemigroup_of_isHalfLineNumerical hF hT_F hhalf
    have hxT : x ∈ T := (mem_insertSpecialGap_iff hx).mpr (Or.inl rfl)
    rw [hEq, mem_deltaSemigroup_iff] at hxT
    rcases hxT with rfl | hFx
    · exact hx.1 S.zero_mem
    · omega
  have hconc_eq : numericalConcentration T = 2 ↔
      ∀ h, h ∉ T → T.numericalMultiplicity < h → h + 1 ∈ T :=
    numericalConcentration_eq_two_iff_forall_notMem hT_ns hT_not_half
  have hne_halfS := not_isHalfLineNumerical_of_concentration_two hS_ns hS_conc
  have hne_m : x ≠ S.numericalMultiplicity := fun heq ↦ by
    rw [heq] at hx; exact hx.1 (numericalMultiplicity_mem hS_ns)
  rcases lt_or_gt_of_ne hne_m with hgt | hlt
  · have hT_m := numericalMultiplicity_insertSpecialGap_of_lt hS_ns hx hgt
    constructor
    · rintro ⟨_, hT_conc, _⟩; by_contra! hlt_m
      have hnotT : x + 1 ∉ T := by
        rw [mem_insertSpecialGap_iff hx, not_or]
        exact ⟨by omega, fun hmem ↦ by have := numericalMultiplicity_le hmem (by omega); omega⟩
      have hmemT := hconc_eq.mp hT_conc (x + 1) hnotT (by rw [hT_m]; omega)
      rw [mem_insertSpecialGap_iff hx] at hmemT
      rcases hmemT with heq | hmemS <;> [omega;
        exact absurd (numericalMultiplicity_le hmemS (by omega)) (by omega)]
    · intro hm_le; refine ⟨hT_ns, hconc_eq.mpr fun h hh hmh ↦ ?_, hT_F⟩; rw [hT_m] at hmh
      have hhS : h ∉ S := fun hhS ↦ hh ((mem_insertSpecialGap_iff hx).mpr (Or.inr hhS))
      rcases lt_trichotomy h S.numericalMultiplicity with hltm | heqm | hgtm
      · have hh_eq : h + 1 = S.numericalMultiplicity := by omega
        refine (mem_insertSpecialGap_iff hx).mpr (Or.inr ?_)
        rw [hh_eq]; exact numericalMultiplicity_mem hS_ns
      · rw [heqm] at hhS; exact absurd (numericalMultiplicity_mem hS_ns) hhS
      · exact (mem_insertSpecialGap_iff hx).mpr (Or.inr
          ((numericalConcentration_eq_two_iff_forall_notMem hS_ns hne_halfS).mp
            hS_conc h hhS hgtm))
  · have hT_m := numericalMultiplicity_insertSpecialGap_of_gt hS_ns hx hlt
    refine ⟨fun _ ↦ by omega, fun _ ↦ ⟨hT_ns, hconc_eq.mpr fun h hh hmh ↦ ?_, hT_F⟩⟩
    rw [hT_m] at hmh
    exact (mem_insertSpecialGap_iff hx).mpr (Or.inr
      ((numericalConcentration_eq_two_iff_forall_notMem hS_ns hne_halfS).mp hS_conc h
        (fun hhS ↦ hh ((mem_insertSpecialGap_iff hx).mpr (Or.inr hhS))) hmh))

end FixedFrobeniusSetsAndSpecialGaps

section IteratedAlphaAndPartition

private lemma two_le_of_mem_concTwoFixedFrob {F : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ concTwoFixedFrob F) : 2 ≤ F := by
  obtain ⟨hS_ns, hS_conc, hS_F⟩ := mem_concTwoFixedFrob_iff.mp hS
  have hSne : S ≠ ⊤ := fun htop ↦ by rw [htop, numericalConcentration_top] at hS_conc; omega
  have hfn := numericalFrobenius_nonneg hS_ns hSne; by_contra! hlt
  rcases (by omega : F = 0 ∨ F = 1) with rfl | rfl
  · have h0 : S.numericalFrobenius.toNat ∈ S := by
      rw [show S.numericalFrobenius.toNat = 0 by omega]; exact S.zero_mem
    exact numericalFrobenius_toNat_notMem hS_ns hSne h0
  · have hS_eq : S = halfLineSemigroup 2 := by
      ext n; rw [mem_halfLineSemigroup_iff]; refine ⟨fun hn ↦ ?_, fun h ↦ ?_⟩
      · rcases eq_or_ne n 0 with rfl | hn0
        · exact Or.inl rfl
        · by_contra! hlt2
          have h1 : S.numericalFrobenius.toNat ∈ S := by
            rw [show S.numericalFrobenius.toNat = n by omega]; exact hn
          exact numericalFrobenius_toNat_notMem hS_ns hSne h1
      · rcases h with rfl | h2
        · exact S.zero_mem
        · exact mem_of_numericalFrobenius_lt hS_ns (by omega)
    rw [hS_eq, numericalConcentration_halfLineSemigroup] at hS_conc; omega

/-- For every non-irreducible `S ∈ concTwoFixedFrob F`, `S.numericalMultiplicity - 1 ≤ alphaGap S`.
-/
theorem sub_one_le_alphaGap_of_mem_concTwoFixedFrob {F : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ concTwoFixedFrob F) (hnot : ¬ IsIrreducibleNumerical S) :
    S.numericalMultiplicity - 1 ≤ alphaGap S := by
  obtain ⟨hS_ns, hS_conc, _⟩ := mem_concTwoFixedFrob_iff.mp hS
  have hne_half := not_isHalfLineNumerical_of_concentration_two hS_ns hS_conc
  have hSne : S ≠ ⊤ := fun htop ↦ hne_half (htop ▸ isHalfLineNumerical_top)
  have hm2 := two_le_multiplicity_of_ne_top hS_ns hSne
  have hmf := multiplicity_lt_frobenius_of_not_isHalfLine hS_ns hne_half
  have hf : (S.numericalFrobenius.toNat : ℤ) = S.numericalFrobenius :=
    Int.toNat_of_nonneg (numericalFrobenius_nonneg hS_ns hSne)
  have hne_gaps : (frobCompGaps S).Nonempty := Set.nonempty_iff_ne_empty.mpr
    ((isIrreducibleNumerical_iff_frobCompGaps_eq_empty hS_ns).not.mp hnot)
  by_contra! hlt
  have h2a := two_mul_alphaGap_gt hS_ns hne_gaps
  let m1 := S.numericalMultiplicity - 1
  have hm1_mem : m1 ∈ frobCompGaps S := by
    rw [mem_frobCompGaps_iff_nat hS_ns hSne]
    refine ⟨fun hmem ↦ by have := numericalMultiplicity_le hmem (by omega); omega,
      fun hsub ↦ by
        have := numericalMultiplicity_le hsub (by omega : 0 < S.numericalFrobenius.toNat - m1)
        omega,
      by omega⟩
  have := le_alphaGap hS_ns hm1_mem; omega

/-- For every non-irreducible `S ∈ concTwoFixedFrob F`, `S.insertSpecialGap (alphaGap S)` belongs
to `concTwoFixedFrob F` unconditionally. -/
theorem insertSpecialGap_alphaGap_mem_concTwoFixedFrob {F : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ concTwoFixedFrob F) (hnot : ¬ IsIrreducibleNumerical S) :
    S.insertSpecialGap (alphaGap S) ∈ concTwoFixedFrob F := by
  have hF2 := two_le_of_mem_concTwoFixedFrob hS
  have hne_gaps : (frobCompGaps S).Nonempty := Set.nonempty_iff_ne_empty.mpr
    ((isIrreducibleNumerical_iff_frobCompGaps_eq_empty hS.1).not.mp hnot)
  have hle := sub_one_le_alphaGap_of_mem_concTwoFixedFrob hS hnot
  exact (insertSpecialGap_mem_concTwoFixedFrob_iff hF2 hS
    (alphaGap_mem_specialGaps hS.1 hne_gaps) (alphaGap_lt_frobenius hS.1 hne_gaps).ne).mpr
    (by omega)

/-- Iterated `α`-insertion stabilizing at irreducible numerical semigroups. -/
noncomputable def alphaIter (S : AddSubmonoid ℕ) : ℕ → AddSubmonoid ℕ :=
  Nat.rec S (fun _ T ↦
    @ite (AddSubmonoid ℕ) (IsIrreducibleNumerical T) (Classical.propDecidable _)
      T (T.insertSpecialGap (alphaGap T)))

/-- Definitional unfolding of `alphaIter`. -/
lemma alphaIter_def (S : AddSubmonoid ℕ) (n : ℕ) :
    alphaIter S n = Nat.rec S (fun _ T ↦
      @ite (AddSubmonoid ℕ) (IsIrreducibleNumerical T) (Classical.propDecidable _)
        T (T.insertSpecialGap (alphaGap T))) n := rfl

/-- Base case `n = 0` of `alphaIter`. -/
@[simp, grind =]
theorem alphaIter_zero (S : AddSubmonoid ℕ) : alphaIter S 0 = S := rfl

/-- Step equation `n + 1` of `alphaIter`. -/
@[simp, grind =]
theorem alphaIter_succ (S : AddSubmonoid ℕ) (n : ℕ) :
    alphaIter S (n + 1) =
      @ite (AddSubmonoid ℕ) (IsIrreducibleNumerical (alphaIter S n)) (Classical.propDecidable _)
        (alphaIter S n) ((alphaIter S n).insertSpecialGap (alphaGap (alphaIter S n))) := rfl

/-- Step simplification of `alphaIter` when the current term is irreducible. -/
theorem alphaIter_succ_of_isIrreducible {S : AddSubmonoid ℕ} {n : ℕ}
    (h : IsIrreducibleNumerical (alphaIter S n)) : alphaIter S (n + 1) = alphaIter S n := by
  classical
  rw [alphaIter_succ, ite_eq_left_iff]; exact fun hn ↦ absurd h hn

/-- Step simplification of `alphaIter` when the current term is not irreducible. -/
theorem alphaIter_succ_of_not_isIrreducible {S : AddSubmonoid ℕ} {n : ℕ}
    (h : ¬ IsIrreducibleNumerical (alphaIter S n)) :
    alphaIter S (n + 1) = (alphaIter S n).insertSpecialGap (alphaGap (alphaIter S n)) := by
  classical
  rw [alphaIter_succ, ite_eq_right_iff]; exact fun hp ↦ absurd hp h

/-- Every iterate `alphaIter S n` stays inside `concTwoFixedFrob F`. -/
theorem alphaIter_mem_concTwoFixedFrob {F : ℕ} {S : AddSubmonoid ℕ} (hS : S ∈ concTwoFixedFrob F)
    (n : ℕ) : alphaIter S n ∈ concTwoFixedFrob F := by
  classical
  induction n with
  | zero => exact hS
  | succ n ih =>
    by_cases hIrr : IsIrreducibleNumerical (alphaIter S n)
    · rwa [alphaIter_succ_of_isIrreducible hIrr]
    · rw [alphaIter_succ_of_not_isIrreducible hIrr]
      exact insertSpecialGap_alphaGap_mem_concTwoFixedFrob ih hIrr

private lemma isNumericalSemigroup_alphaIter {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (n : ℕ) : (alphaIter S n).IsNumericalSemigroup := by
  classical
  induction n with
  | zero => exact hS
  | succ n ih =>
    by_cases hIrr : IsIrreducibleNumerical (alphaIter S n)
    · rwa [alphaIter_succ_of_isIrreducible hIrr]
    · rw [alphaIter_succ_of_not_isIrreducible hIrr]
      exact isNumericalSemigroup_insertSpecialGap ih _

private lemma le_alphaIter {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (n : ℕ) :
    S ≤ alphaIter S n := by
  classical
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    by_cases hIrr : IsIrreducibleNumerical (alphaIter S n)
    · rwa [alphaIter_succ_of_isIrreducible hIrr]
    · rw [alphaIter_succ_of_not_isIrreducible hIrr]
      have hT := isNumericalSemigroup_alphaIter hS n
      have hne := Set.nonempty_iff_ne_empty.mpr
        ((isIrreducibleNumerical_iff_frobCompGaps_eq_empty hT).not.mp hIrr)
      exact fun x hx ↦ (mem_insertSpecialGap_iff (alphaGap_mem_specialGaps hT hne)).mpr
        (Or.inr (ih hx))

private lemma alphaIter_add (S : AddSubmonoid ℕ) (m n : ℕ) :
    alphaIter S (m + n) = alphaIter (alphaIter S m) n := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc]
    by_cases hIrr : IsIrreducibleNumerical (alphaIter S (m + n))
    · have hIrr' : IsIrreducibleNumerical (alphaIter (alphaIter S m) n) := by rwa [← ih]
      rw [alphaIter_succ_of_isIrreducible hIrr, ih, alphaIter_succ_of_isIrreducible hIrr']
    · have hIrr' : ¬ IsIrreducibleNumerical (alphaIter (alphaIter S m) n) := by rwa [← ih]
      rw [alphaIter_succ_of_not_isIrreducible hIrr, ih, alphaIter_succ_of_not_isIrreducible hIrr']

private lemma alphaIter_eq_self_of_isIrreducible {S : AddSubmonoid ℕ}
    (hS : IsIrreducibleNumerical S) (n : ℕ) : alphaIter S n = S := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hSn : IsIrreducibleNumerical (alphaIter S n) := by rwa [ih]
    rw [alphaIter_succ_of_isIrreducible hSn, ih]

private lemma alphaIter_dichotomy {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    ∀ n : ℕ, IsIrreducibleNumerical (alphaIter S n) ∨
      ((alphaIter S n).numericalGenus + n = S.numericalGenus ∧ 0 < (alphaIter S n).numericalGenus)
  | 0 => by
    by_cases hIrr : IsIrreducibleNumerical S
    · exact Or.inl hIrr
    · have hne : S ≠ ⊤ := fun htop ↦ hIrr (htop ▸ isIrreducibleNumerical_top)
      exact Or.inr
        ⟨Nat.add_zero _, Nat.pos_of_ne_zero ((numericalGenus_eq_zero_iff hS).not.mpr hne)⟩
  | n + 1 => by
    rcases alphaIter_dichotomy hS n with hIrr | ⟨hgen, _⟩
    · exact Or.inl (by rwa [alphaIter_succ_of_isIrreducible hIrr])
    · have hT := isNumericalSemigroup_alphaIter hS n
      by_cases hIrr : IsIrreducibleNumerical (alphaIter S n)
      · exact Or.inl (by rwa [alphaIter_succ_of_isIrreducible hIrr])
      · rw [alphaIter_succ_of_not_isIrreducible hIrr]
        have hne_gaps := Set.nonempty_iff_ne_empty.mpr
          ((isIrreducibleNumerical_iff_frobCompGaps_eq_empty hT).not.mp hIrr)
        have hgen' := numericalGenus_insertSpecialGap hT (alphaGap_mem_specialGaps hT hne_gaps)
        by_cases hIrr' :
            IsIrreducibleNumerical ((alphaIter S n).insertSpecialGap (alphaGap (alphaIter S n)))
        · exact Or.inl hIrr'
        · have hT' := isNumericalSemigroup_insertSpecialGap hT (alphaGap (alphaIter S n))
          have hne' : (alphaIter S n).insertSpecialGap (alphaGap (alphaIter S n)) ≠ ⊤ :=
            fun htop ↦ hIrr' (htop ▸ isIrreducibleNumerical_top)
          exact Or.inr ⟨by omega,
            Nat.pos_of_ne_zero ((numericalGenus_eq_zero_iff hT').not.mpr hne')⟩

/-- The irreducible numerical semigroup `𝒱(S)` associated to `S` via iterated `α`-insertion. -/
noncomputable def associatedIrreducible (S : AddSubmonoid ℕ) : AddSubmonoid ℕ :=
  alphaIter S S.numericalGenus

/-- Definitional unfolding of `associatedIrreducible`. -/
lemma associatedIrreducible_def (S : AddSubmonoid ℕ) :
    associatedIrreducible S = alphaIter S S.numericalGenus := rfl

/-- For every numerical semigroup `S`, `associatedIrreducible S` is irreducible. -/
theorem isIrreducibleNumerical_associatedIrreducible {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) : IsIrreducibleNumerical (associatedIrreducible S) := by
  rcases alphaIter_dichotomy hS S.numericalGenus with hIrr | ⟨hgen, hpos⟩
  · exact hIrr
  · omega

/-- Iterated `α`-insertion from any `S ∈ concTwoFixedFrob F` eventually reaches an irreducible
numerical semigroup in finitely many positive steps. -/
theorem exists_pos_isIrreducibleNumerical_alphaIter {F : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ concTwoFixedFrob F) :
    ∃ k : ℕ, 0 < k ∧ IsIrreducibleNumerical (alphaIter S k) := by
  refine ⟨S.numericalGenus + 1, Nat.succ_pos _, ?_⟩
  rw [alphaIter_add, ← associatedIrreducible_def,
    alphaIter_eq_self_of_isIrreducible (isIrreducibleNumerical_associatedIrreducible hS.1)]
  exact isIrreducibleNumerical_associatedIrreducible hS.1

/-- For `S ∈ concTwoFixedFrob F`, `associatedIrreducible S` belongs to `irredConcTwoFixedFrob F`. -/
theorem associatedIrreducible_mem_irredConcTwoFixedFrob {F : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ concTwoFixedFrob F) : associatedIrreducible S ∈ irredConcTwoFixedFrob F :=
  ⟨alphaIter_mem_concTwoFixedFrob hS S.numericalGenus,
    isIrreducibleNumerical_associatedIrreducible hS.1⟩

/-- If `S` is already irreducible, `associatedIrreducible S = S`. -/
theorem associatedIrreducible_eq_self_of_isIrreducible {S : AddSubmonoid ℕ}
    (hS : IsIrreducibleNumerical S) : associatedIrreducible S = S :=
  alphaIter_eq_self_of_isIrreducible hS S.numericalGenus

/-- Adjoining `alphaGap S` preserves `associatedIrreducible` for any numerical semigroup `S`. -/
theorem associatedIrreducible_insertSpecialGap_alphaGap {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    associatedIrreducible (S.insertSpecialGap (alphaGap S)) = associatedIrreducible S := by
  by_cases hIrr : IsIrreducibleNumerical S
  · have hemp := (isIrreducibleNumerical_iff_frobCompGaps_eq_empty hS).mp hIrr
    have ha0 : alphaGap S = 0 := by rw [alphaGap_def, hemp]; simp
    exact congrArg associatedIrreducible
      (insertSpecialGap_of_notMem fun hsg ↦ hsg.1 (ha0 ▸ S.zero_mem))
  · have hne := Set.nonempty_iff_ne_empty.mpr
      ((isIrreducibleNumerical_iff_frobCompGaps_eq_empty hS).not.mp hIrr)
    have hgen := numericalGenus_insertSpecialGap hS (alphaGap_mem_specialGaps hS hne)
    have hstep : alphaIter S 1 = S.insertSpecialGap (alphaGap S) := by
      rw [alphaIter_succ_of_not_isIrreducible (by simpa using hIrr), alphaIter_zero]
    rw [associatedIrreducible_def, ← hstep, ← alphaIter_add]
    rw [hstep, show 1 + (S.insertSpecialGap (alphaGap S)).numericalGenus = S.numericalGenus
      by omega, ← associatedIrreducible_def]

/-- Every numerical semigroup `S` is contained in `associatedIrreducible S`. -/
theorem le_associatedIrreducible {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    S ≤ associatedIrreducible S :=
  le_alphaIter hS S.numericalGenus

/-- Equivalence relation `S ~ T` on `concTwoFixedFrob F` defined by
`associatedIrreducible S = associatedIrreducible T`. -/
def concTwoEquiv (S T : AddSubmonoid ℕ) : Prop :=
  associatedIrreducible S = associatedIrreducible T

/-- Definitional unfolding of `concTwoEquiv`. -/
lemma concTwoEquiv_def (S T : AddSubmonoid ℕ) :
    concTwoEquiv S T = (associatedIrreducible S = associatedIrreducible T) := rfl

/-- Characterization of `concTwoEquiv`. -/
@[simp, grind =]
theorem concTwoEquiv_iff {S T : AddSubmonoid ℕ} :
    concTwoEquiv S T ↔ associatedIrreducible S = associatedIrreducible T := .rfl

/-- The equivalence class `[S]` of `S` inside `concTwoFixedFrob F` modulo `concTwoEquiv`. -/
def concTwoClass (F : ℕ) (S : AddSubmonoid ℕ) : Set (AddSubmonoid ℕ) :=
  {T ∈ concTwoFixedFrob F | concTwoEquiv S T}

/-- Definitional unfolding of `concTwoClass`. -/
lemma concTwoClass_def (F : ℕ) (S : AddSubmonoid ℕ) :
    concTwoClass F S = {T ∈ concTwoFixedFrob F | concTwoEquiv S T} := rfl

/-- Membership characterization of `concTwoClass`. -/
@[simp, grind =]
theorem mem_concTwoClass_iff {F : ℕ} {S T : AddSubmonoid ℕ} :
    T ∈ concTwoClass F S ↔ T ∈ concTwoFixedFrob F ∧ concTwoEquiv S T := .rfl

/-- Any `S ∈ concTwoFixedFrob F` belongs to its own equivalence class `concTwoClass F S`. -/
theorem self_mem_concTwoClass {F : ℕ} {S : AddSubmonoid ℕ} (hS : S ∈ concTwoFixedFrob F) :
    S ∈ concTwoClass F S := ⟨hS, rfl⟩

/-- Any `Δ ∈ irredConcTwoFixedFrob F` belongs to `concTwoClass F Δ`. -/
theorem delta_mem_concTwoClass {F : ℕ} {Δ : AddSubmonoid ℕ} (hΔ : Δ ∈ irredConcTwoFixedFrob F) :
    Δ ∈ concTwoClass F Δ := self_mem_concTwoClass hΔ.1

/-- For `Δ ∈ irredConcTwoFixedFrob F` and `S ∈ concTwoClass F Δ`,
`Δ.numericalGenus ≤ S.numericalGenus`. -/
theorem numericalGenus_le_of_mem_concTwoClass {F : ℕ} {Δ S : AddSubmonoid ℕ}
    (hΔ : Δ ∈ irredConcTwoFixedFrob F) (hS : S ∈ concTwoClass F Δ) :
    Δ.numericalGenus ≤ S.numericalGenus := by
  have hle := le_associatedIrreducible hS.1.1
  have hconc : associatedIrreducible Δ = associatedIrreducible S := hS.2
  rw [associatedIrreducible_eq_self_of_isIrreducible hΔ.2] at hconc
  rw [hconc]; exact numericalGenus_le_of_le hS.1.1 hle

/-- The quotient set `concTwoFixedFrob F / ~` equals the collection of classes `[Δ]` indexed by
`Δ ∈ irredConcTwoFixedFrob F`. -/
theorem setOf_concTwoClass_eq_irred (F : ℕ) :
    {concTwoClass F S | S ∈ concTwoFixedFrob F} =
      {concTwoClass F Δ | Δ ∈ irredConcTwoFixedFrob F} := by
  ext C; constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨associatedIrreducible S, associatedIrreducible_mem_irredConcTwoFixedFrob hS, ?_⟩
    ext T
    have hself := associatedIrreducible_eq_self_of_isIrreducible
      (isIrreducibleNumerical_associatedIrreducible hS.1)
    simp only [mem_concTwoClass_iff, concTwoEquiv_iff, hself]
  · rintro ⟨Δ, hΔ, rfl⟩; exact ⟨Δ, hΔ.1, rfl⟩

/-- Distinct elements of `irredConcTwoFixedFrob F` have disjoint equivalence classes. -/
theorem disjoint_concTwoClass_of_ne {F : ℕ} {S T : AddSubmonoid ℕ}
    (hS : S ∈ irredConcTwoFixedFrob F) (hT : T ∈ irredConcTwoFixedFrob F) (hne : S ≠ T) :
    Disjoint (concTwoClass F S) (concTwoClass F T) := by
  rw [Set.disjoint_left]; intro U hUS hUT
  rw [mem_concTwoClass_iff, concTwoEquiv_iff,
    associatedIrreducible_eq_self_of_isIrreducible hS.2] at hUS
  rw [mem_concTwoClass_iff, concTwoEquiv_iff,
    associatedIrreducible_eq_self_of_isIrreducible hT.2] at hUT
  exact hne (hUS.2.trans hUT.2.symm)

/-- `concTwoFixedFrob F` is the union of the equivalence classes `concTwoClass F Δ` over all
`Δ ∈ irredConcTwoFixedFrob F`. -/
theorem biUnion_concTwoClass_eq_concTwoFixedFrob (F : ℕ) :
    (⋃ Δ ∈ irredConcTwoFixedFrob F, concTwoClass F Δ) = concTwoFixedFrob F := by
  ext S; simp only [Set.mem_iUnion, exists_prop]; constructor
  · rintro ⟨_, _, hS⟩; exact hS.1
  · intro hS
    refine ⟨associatedIrreducible S, associatedIrreducible_mem_irredConcTwoFixedFrob hS, hS, ?_⟩
    rw [concTwoEquiv_iff, associatedIrreducible_eq_self_of_isIrreducible
      (isIrreducibleNumerical_associatedIrreducible hS.1)]

/-- For every `F : ℕ` and `S : AddSubmonoid ℕ`, `concTwoClass F S` is finite. -/
theorem finite_concTwoClass (F : ℕ) (S : AddSubmonoid ℕ) : (concTwoClass F S).Finite :=
  (finite_concTwoFixedFrob F).subset fun _ h ↦ h.1

end IteratedAlphaAndPartition

end Papers.arxiv_2103_16723
