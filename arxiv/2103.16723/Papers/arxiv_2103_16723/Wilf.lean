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

public import PaperLib.NumberTheory.NumericalSemigroup.Wilf.TypeBound
public import Papers.arxiv_2103_16723.Concentration

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Wilf's Conjecture for Numerical Semigroups with Concentration Two

Formalization of the first part of Section 4 of José C. Rosales, M. B. Branco, and
Márcio A. Traesel, "Numerical semigroups with concentration two" (`arXiv:2103.16723`), in Lean with
standard axioms.

## Main declarations

- **Elementary numerical semigroups**: `Papers.arxiv_2103_16723.IsElementaryNumerical`,
  `Papers.arxiv_2103_16723.isElementaryNumerical_def`,
  `Papers.arxiv_2103_16723.isElementaryNumerical_iff`,
  `Papers.arxiv_2103_16723.isElementaryNumerical_top`,
  `Papers.arxiv_2103_16723.IsHalfLineNumerical.isElementaryNumerical`,
  `Papers.arxiv_2103_16723.isElementaryNumerical_halfLineSemigroup`,
  `Papers.arxiv_2103_16723.wilfConjectureFor_of_isElementaryNumerical`.
- **Small embedding dimension and concentration-two Wilf bounds**:
  `Papers.arxiv_2103_16723.wilfConjectureFor_of_numericalEmbeddingDim_mem`,
  `Papers.arxiv_2103_16723.add_four_le_two_mul_numericalLeftCard_of_mem_concTwoFixedMult`,
  `Papers.arxiv_2103_16723.div_two_add_two_le_numericalLeftCard_of_mem_concTwoFixedMult`,
  `Papers.arxiv_2103_16723.wilfConjectureFor_of_numericalConcentration_eq_two`,
  `Papers.arxiv_2103_16723.wilfConjectureFor_of_numericalConcentration_le_two`.

## Source correspondence

- `\label{S4}` (Section 4, part 1):
  - Elementary semigroups (`line 363`): `IsElementaryNumerical`, `isElementaryNumerical_def`,
    `isElementaryNumerical_iff`, `isElementaryNumerical_top`,
    `IsHalfLineNumerical.isElementaryNumerical`, `isElementaryNumerical_halfLineSemigroup`.
  - `\label{17}`: `wilfConjectureFor_of_isElementaryNumerical`.
  - `\label{18}`: `wilfConjectureFor_of_numericalEmbeddingDim_mem`.
  - `\label{19}`: `add_four_le_two_mul_numericalLeftCard_of_mem_concTwoFixedMult`,
    `div_two_add_two_le_numericalLeftCard_of_mem_concTwoFixedMult`.
  - `\label{20}`: `wilfConjectureFor_of_numericalConcentration_eq_two`,
    `wilfConjectureFor_of_numericalConcentration_le_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_16723

open AddSubmonoid

section SectionFourWilf

/-- A numerical semigroup `S : AddSubmonoid ℕ` is *elementary* if its Frobenius number satisfies
`F(S) < 2 * m(S)`. -/
def IsElementaryNumerical (S : AddSubmonoid ℕ) : Prop :=
  S.IsNumericalSemigroup ∧ S.numericalFrobenius < 2 * (S.numericalMultiplicity : ℤ)

/-- Definitional unfolding of `IsElementaryNumerical`. -/
lemma isElementaryNumerical_def (S : AddSubmonoid ℕ) :
    IsElementaryNumerical S =
      (S.IsNumericalSemigroup ∧ S.numericalFrobenius < 2 * (S.numericalMultiplicity : ℤ)) :=
  rfl

/-- Characterization of `IsElementaryNumerical`. -/
@[simp, grind =]
theorem isElementaryNumerical_iff {S : AddSubmonoid ℕ} :
    IsElementaryNumerical S ↔
      S.IsNumericalSemigroup ∧ S.numericalFrobenius < 2 * (S.numericalMultiplicity : ℤ) :=
  .rfl

/-- The full numerical semigroup `⊤` is elementary (`-1 < 2 * 1`). -/
theorem isElementaryNumerical_top : IsElementaryNumerical ⊤ := by
  rw [isElementaryNumerical_iff]
  refine ⟨isNumericalSemigroup_top, ?_⟩
  rw [numericalFrobenius_top, numericalMultiplicity_top]
  omega

/-- Every half-line numerical semigroup is elementary. -/
theorem IsHalfLineNumerical.isElementaryNumerical {S : AddSubmonoid ℕ}
    (hS : IsHalfLineNumerical S) : IsElementaryNumerical S := by
  obtain ⟨hnum, m, hm, rfl⟩ := isHalfLineNumerical_iff.mp hS
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm2
  · rw [halfLineSemigroup_one]
    exact isElementaryNumerical_top
  · rw [isElementaryNumerical_iff, numericalFrobenius_halfLineSemigroup hm2,
      numericalMultiplicity_halfLineSemigroup hm]
    exact ⟨hnum, by omega⟩

/-- Every `halfLineSemigroup m` is an elementary numerical semigroup. -/
theorem isElementaryNumerical_halfLineSemigroup (m : ℕ) :
    IsElementaryNumerical (halfLineSemigroup m) :=
  (isHalfLineNumerical_halfLineSemigroup m).isElementaryNumerical

private lemma card_filter_le_product (s : Finset ℕ) :
    2 * ((s ×ˢ s).filter (fun p : ℕ × ℕ ↦ p.1 ≤ p.2)).card = s.card * (s.card + 1) := by
  let Q := (s ×ˢ s).filter (fun p : ℕ × ℕ ↦ p.1 ≤ p.2)
  let off := (s ×ˢ s).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)
  let diag := s.image (fun x ↦ (x, x))
  have hQ_eq : Q = diag ∪ off := by
    ext ⟨a, b⟩
    simp only [Q, diag, off, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab⟩
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact Or.inl ⟨a, ha, rfl, rfl⟩
      · exact Or.inr ⟨⟨ha, hb⟩, hlt⟩
    · rintro (⟨x, hx, rfl, rfl⟩ | ⟨⟨ha, hb⟩, hlt⟩)
      · exact ⟨⟨hx, hx⟩, le_rfl⟩
      · exact ⟨⟨ha, hb⟩, hlt.le⟩
  have hdisj1 : Disjoint diag off := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [diag, Finset.mem_image, Prod.mk.injEq] at h1
    simp only [off, Finset.mem_filter] at h2
    rcases h1 with ⟨x, _, rfl, rfl⟩
    exact lt_irrefl x h2.2
  have hprod_eq : s ×ˢ s = Q ∪ off.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [Q, off, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
      Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨ha, hb⟩
      rcases le_or_gt a b with hab | hba
      · exact Or.inl ⟨⟨ha, hb⟩, hab⟩
      · exact Or.inr ⟨b, a, ⟨⟨hb, ha⟩, hba⟩, rfl, rfl⟩
    · rintro (⟨⟨ha, hb⟩, _⟩ | ⟨x, y, ⟨⟨hx, hy⟩, _⟩, rfl, rfl⟩)
      · exact ⟨ha, hb⟩
      · exact ⟨hy, hx⟩
  have hdisj2 : Disjoint Q (off.image Prod.swap) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Q, Finset.mem_filter] at h1
    simp only [off, Finset.mem_image, Finset.mem_filter, Prod.exists, Prod.swap_prod_mk,
      Prod.mk.injEq] at h2
    rcases h2 with ⟨x, y, ⟨_, hlt⟩, rfl, rfl⟩
    omega
  have hcard1 : Q.card = s.card + off.card := by
    rw [hQ_eq, Finset.card_union_of_disjoint hdisj1,
      Finset.card_image_of_injective s (fun _ _ h ↦ (Prod.mk.inj h).1)]
  have hcard2 : s.card * s.card = Q.card + off.card := by
    rw [← Finset.card_product, hprod_eq, Finset.card_union_of_disjoint hdisj2,
      Finset.card_image_of_injective off Prod.swap_injective]
  have hmul : 2 * Q.card = s.card * s.card + s.card := by omega
  have hfac : s.card * s.card + s.card = s.card * (s.card + 1) := by ring
  exact hmul.trans hfac

private lemma mem_minimalGenerators_of_lt_two_mul_multiplicity {S : AddSubmonoid ℕ} {x : ℕ}
    (hx : x ∈ S) (hxpos : 0 < x) (hxlt : x < 2 * S.numericalMultiplicity) :
    x ∈ S.minimalGenerators := by
  rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
  refine ⟨hx, hxpos, fun a ha b hb hap hbpos hab ↦ ?_⟩
  have hma := numericalMultiplicity_le ha hap
  have hmb := numericalMultiplicity_le hb hbpos
  omega

/-- Every elementary numerical semigroup satisfies Wilf's conjecture. -/
theorem wilfConjectureFor_of_isElementaryNumerical {S : AddSubmonoid ℕ}
    (hS : IsElementaryNumerical S) : S.WilfConjectureFor := by
  classical
  rcases isElementaryNumerical_iff.mp hS with ⟨hnum, hF_lt⟩
  by_cases htop : S = ⊤
  · subst htop
    exact wilfConjectureFor_top
  · set m := S.numericalMultiplicity
    set F := S.numericalFrobenius.toNat
    set c := S.numericalConductor
    set g := S.numericalGenus
    set n := S.numericalLeftCard
    set e := S.numericalEmbeddingDim
    have hm_mem : m ∈ S := numericalMultiplicity_mem hnum
    have hm_pos : 0 < m := numericalMultiplicity_pos hnum
    have h1_not : (1 : ℕ) ∉ S := fun h1 ↦
      htop (eq_top_iff.mpr fun k _ ↦ by simpa using S.nsmul_mem h1 k)
    have hm_ge2 : 2 ≤ m := by
      have hm1 : m ≠ 1 := fun heq ↦ h1_not (heq ▸ hm_mem)
      omega
    have hF_nonneg : 0 ≤ S.numericalFrobenius := numericalFrobenius_nonneg hnum htop
    have hF_cast : (F : ℤ) = S.numericalFrobenius := Int.toNat_of_nonneg hF_nonneg
    have hc_eq : c = F + 1 := by
      have h1 := numericalFrobenius_add_one S
      omega
    have hF_lt_2m : F < 2 * m := by omega
    have hc_le_2m : c ≤ 2 * m := by omega
    have hc_mem : ∀ k, c ≤ k → k ∈ S := fun k hk ↦ mem_of_numericalConductor_le hnum hk
    by_cases hFm : F < m
    · have hS_eq : S = halfLineSemigroup m := by
        ext k
        rw [mem_halfLineSemigroup_iff]
        refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
        · rcases eq_or_ne k 0 with rfl | hk0
          · exact Or.inl rfl
          · exact Or.inr (numericalMultiplicity_le hk (Nat.pos_of_ne_zero hk0))
        · rcases hk with rfl | hmk
          · exact S.zero_mem
          · exact hc_mem k (by omega)
      have he_eq : e = m := by
        have hgen : S.minimalGenerators = ((Finset.Icc m (2 * m - 1) : Finset ℕ) : Set ℕ) := by
          rw [hS_eq, minimalGenerators_halfLineSemigroup hm_pos, Finset.coe_Icc]
        rw [show e = S.minimalGenerators.ncard from numericalEmbeddingDim_def S, hgen,
          Set.ncard_coe_finset, Nat.card_Icc]
        omega
      exact hnum.wilfConjectureFor_of_numericalEmbeddingDim_eq_multiplicity he_eq
    · have hm_le_F : m ≤ F := Nat.not_lt.mp hFm
      let Nfin : Finset ℕ := hnum.finite_numericalLeftElements.toFinset
      have hN_mem : ∀ x, x ∈ Nfin ↔ x ∈ S ∧ x < c := fun x ↦ by
        rw [Set.Finite.mem_toFinset, numericalLeftElements_eq_inter_Iio]
        rfl
      have hn_card : n = Nfin.card := by
        rw [show n = S.numericalLeftCard from rfl, numericalLeftCard_def,
          ← hnum.finite_numericalLeftElements.coe_toFinset, Set.ncard_coe_finset]
      let U : Finset ℕ := Nfin.erase 0
      have h0N : 0 ∈ Nfin := (hN_mem 0).mpr ⟨S.zero_mem, by omega⟩
      have hU_card : U.card + 1 = n := by
        rw [hn_card]
        exact Finset.card_erase_add_one h0N
      set r := U.card
      have hn_eq : n = r + 1 := by omega
      have hmU : m ∈ U :=
        Finset.mem_erase.mpr ⟨by omega, (hN_mem m).mpr ⟨hm_mem, by omega⟩⟩
      have hr_pos : 1 ≤ r := Finset.card_pos.mpr ⟨m, hmU⟩
      let I : Finset ℕ := Finset.Ico c (2 * m)
      have hI_card : I.card = 2 * m - c := Nat.card_Ico c (2 * m)
      let G_hi : Finset ℕ := (Finset.Ioc m F).filter (fun x ↦ x ∉ S)
      have hgaps_eq : S.numericalGaps = ((Finset.Ico 1 m ∪ G_hi : Finset ℕ) : Set ℕ) := by
        ext x
        simp only [mem_numericalGaps, Finset.coe_union, Set.mem_union, Finset.mem_coe,
          Finset.mem_Ico, Finset.mem_filter, Finset.mem_Ioc, G_hi]
        constructor
        · intro hx
          have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ S.zero_mem)
          have hxc : x < c := by
            by_contra! hge
            exact hx (hc_mem x hge)
          rcases lt_or_ge x m with hxm | hmx
          · exact Or.inl ⟨by omega, hxm⟩
          · have hxne : x ≠ m := fun heq ↦ hx (heq ▸ hm_mem)
            exact Or.inr ⟨⟨by omega, by omega⟩, hx⟩
        · rintro (⟨hx1, hxm⟩ | ⟨_, hx⟩)
          · intro hxS
            have hle := numericalMultiplicity_le hxS (by omega)
            omega
          · exact hx
      have hdisj_gaps : Disjoint (Finset.Ico 1 m) G_hi := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_Ico] at hx1
        rw [Finset.mem_filter, Finset.mem_Ioc] at hx2
        omega
      have hg_eq : g = (m - 1) + G_hi.card := by
        rw [show g = S.numericalGenus from rfl, numericalGenus_def, hgaps_eq,
          Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj_gaps, Nat.card_Ico]
      let ShiftG : Finset ℕ := G_hi.image (· + m)
      have hShiftG_card : ShiftG.card = G_hi.card :=
        Finset.card_image_of_injective G_hi (add_left_injective m)
      let U' : Finset ℕ := U.erase m
      have hU'_card : U'.card = r - 1 := by
        have h1 := Finset.card_erase_add_one hmU
        change U'.card + 1 = r at h1
        omega
      let P : Finset (ℕ × ℕ) := (U' ×ˢ U').filter (fun p ↦ p.1 ≤ p.2)
      have hP_card : 2 * P.card = (r - 1) * r := by
        have h1 := card_filter_le_product U'
        rw [hU'_card, show r - 1 + 1 = r by omega] at h1
        exact h1
      let SumSet : Finset ℕ := P.image (fun p ↦ p.1 + p.2)
      have hSum_le : SumSet.card ≤ P.card := Finset.card_image_le
      let ShiftG_red : Finset ℕ := ShiftG \ SumSet
      have hShift_split : ShiftG.card ≤ ShiftG_red.card + SumSet.card := by
        have hsub : ShiftG ⊆ ShiftG_red ∪ SumSet := by
          intro y hy
          by_cases hySum : y ∈ SumSet
          · exact Finset.mem_union_right _ hySum
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy, hySum⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hU_sub : (U : Set ℕ) ⊆ S.minimalGenerators := by
        intro y hy
        rw [Finset.mem_coe, Finset.mem_erase, hN_mem] at hy
        exact mem_minimalGenerators_of_lt_two_mul_multiplicity hy.2.1
          (Nat.pos_of_ne_zero hy.1) (by omega)
      have hI_sub : (I : Set ℕ) ⊆ S.minimalGenerators := by
        intro y hy
        rw [Finset.mem_coe, Finset.mem_Ico] at hy
        exact mem_minimalGenerators_of_lt_two_mul_multiplicity (hc_mem y hy.1) (by omega) hy.2
      have hShift_sub : (ShiftG_red : Set ℕ) ⊆ S.minimalGenerators := by
        intro y hy
        rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_image] at hy
        rcases hy with ⟨⟨x, hxG, rfl⟩, hyNotSum⟩
        rw [Finset.mem_filter, Finset.mem_Ioc] at hxG
        have hyS : x + m ∈ S := hc_mem (x + m) (by omega)
        rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
        refine ⟨hyS, by omega, fun a ha b hb hap hbpos hab ↦ ?_⟩
        wlog hle : a ≤ b generalizing a b
        · exact this b hb a ha hbpos hap (hab.trans (add_comm a b)) (by omega)
        have hma : m ≤ a := numericalMultiplicity_le ha hap
        have hmb : m ≤ b := numericalMultiplicity_le hb hbpos
        have ha_ne_m : a ≠ m := fun heq ↦ by
          have hbx : b = x := by omega
          exact hxG.2 (hbx ▸ hb)
        have hb_ne_m : b ≠ m := fun heq ↦ by
          have hax : a = x := by omega
          exact hxG.2 (hax ▸ ha)
        have hb_lt_c : b < c := by
          by_contra! hbc
          omega
        have ha_lt_c : a < c := lt_of_le_of_lt hle hb_lt_c
        have haU' : a ∈ U' := Finset.mem_erase.mpr
          ⟨ha_ne_m, Finset.mem_erase.mpr ⟨by omega, (hN_mem a).mpr ⟨ha, ha_lt_c⟩⟩⟩
        have hbU' : b ∈ U' := Finset.mem_erase.mpr
          ⟨hb_ne_m, Finset.mem_erase.mpr ⟨by omega, (hN_mem b).mpr ⟨hb, hb_lt_c⟩⟩⟩
        have hpP : (a, b) ∈ P :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haU', hbU'⟩, hle⟩
        exact hyNotSum (Finset.mem_image.mpr ⟨(a, b), hpP, hab.symm⟩)
      have hdisj_UI : Disjoint U I := Finset.disjoint_left.mpr fun y hyU hyI ↦ by
        rw [Finset.mem_erase, hN_mem] at hyU; rw [Finset.mem_Ico] at hyI; omega
      have hdisj_US : Disjoint U ShiftG_red := Finset.disjoint_left.mpr fun y hyU hyS ↦ by
        rw [Finset.mem_erase, hN_mem] at hyU
        rw [Finset.mem_sdiff, Finset.mem_image] at hyS
        rcases hyS.1 with ⟨x, hxG, rfl⟩
        rw [Finset.mem_filter, Finset.mem_Ioc] at hxG; omega
      have hdisj_IS : Disjoint I ShiftG_red := Finset.disjoint_left.mpr fun y hyI hyS ↦ by
        rw [Finset.mem_Ico] at hyI; rw [Finset.mem_sdiff, Finset.mem_image] at hyS
        rcases hyS.1 with ⟨x, hxG, rfl⟩
        rw [Finset.mem_filter, Finset.mem_Ioc] at hxG; omega
      have hdisj_UI_S : Disjoint (U ∪ I) ShiftG_red :=
        Finset.disjoint_union_left.mpr ⟨hdisj_US, hdisj_IS⟩
      have he_lower : U.card + I.card + ShiftG_red.card ≤ e := by
        have hsub : ((U ∪ I ∪ ShiftG_red : Finset ℕ) : Set ℕ) ⊆ S.minimalGenerators := by
          simp only [Finset.coe_union, Set.union_subset_iff]
          exact ⟨⟨hU_sub, hI_sub⟩, hShift_sub⟩
        have hle := Set.ncard_le_ncard hsub S.finite_minimalGenerators
        rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj_UI_S,
          Finset.card_union_of_disjoint hdisj_UI, ← numericalEmbeddingDim_def] at hle
        exact hle
      have hr_le_e : r ≤ e := by
        have hle := Set.ncard_le_ncard hU_sub S.finite_minimalGenerators
        rwa [Set.ncard_coe_finset, ← numericalEmbeddingDim_def] at hle
      have hc_part : c = g + (r + 1) := by
        have h1 := hnum.numericalConductor_eq_numericalGenus_add_numericalLeftCard
        change c = g + n at h1
        omega
      have hm_eq_sum : m = U.card + I.card + ShiftG.card := by
        rw [hI_card, hShiftG_card]
        omega
      have hm_le_ek : m ≤ e + SumSet.card := by omega
      have hg_le_2m : g + r + 1 ≤ 2 * m := by omega
      have hgoal_n : g ≤ (e - 1) * n := by
        rw [hn_eq]
        by_cases hr_big : 2 * m ≤ r * (r + 1)
        · have hr2 : 2 ≤ r := by
            by_contra! hlt
            interval_cases r
            omega
          have h1 : (g : ℤ) ≤ ((r - 1 : ℕ) : ℤ) * ((r : ℤ) + 1) := by
            have hz1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
            have hz_g : (g : ℤ) + (r : ℤ) + 1 ≤ 2 * (m : ℤ) := by exact_mod_cast hg_le_2m
            have hz_big : 2 * (m : ℤ) ≤ (r : ℤ) * ((r : ℤ) + 1) := by exact_mod_cast hr_big
            have hring : (r : ℤ) * ((r : ℤ) + 1) = ((r : ℤ) - 1) * ((r : ℤ) + 1) + r + 1 := by
              ring
            rw [hz1]
            linarith
          have h2 : (r - 1) * (r + 1) ≤ (e - 1) * (r + 1) :=
            Nat.mul_le_mul_right (r + 1) (by omega)
          have h1_nat : g ≤ (r - 1) * (r + 1) := by exact_mod_cast h1
          exact h1_nat.trans h2
        · have hlt : r * (r + 1) < 2 * m := Nat.not_le.mp hr_big
          set k := SumSet.card
          have hk2 : 2 * k ≤ (r - 1) * r := by omega
          have hkm : k + 1 ≤ m := by
            have hdiff : (r - 1) * r + 2 * r = r * (r + 1) := by
              zify [hr_pos]
              ring
            omega
          have hke : m - k - 1 ≤ e - 1 := by omega
          have h1 : (g : ℤ) ≤ ((m - k - 1 : ℕ) : ℤ) * ((r : ℤ) + 1) := by
            have hz_mk : ((m - k - 1 : ℕ) : ℤ) = (m : ℤ) - k - 1 := by omega
            have hz_r1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
            have hz_hk2 : 2 * (k : ℤ) ≤ ((r : ℤ) - 1) * (r : ℤ) := by
              rw [← hz_r1]
              exact_mod_cast hk2
            have hz_hlt : (r : ℤ) * ((r : ℤ) + 1) < 2 * (m : ℤ) := by exact_mod_cast hlt
            have hz_g : (g : ℤ) + (r : ℤ) + 1 ≤ 2 * (m : ℤ) := by exact_mod_cast hg_le_2m
            have hr1_z : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr_pos
            have hpoly : 2 * (((m : ℤ) - k - 1) * ((r : ℤ) + 1) - (2 * (m : ℤ) - r - 1)) =
                ((r : ℤ) - 1) * (2 * (m : ℤ) - r * (r + 1)) +
                ((r : ℤ) * (r - 1) - 2 * k) * ((r : ℤ) + 1) := by ring
            have hnonneg :
                0 ≤ ((r : ℤ) - 1) * (2 * (m : ℤ) - r * (r + 1)) +
                  ((r : ℤ) * (r - 1) - 2 * k) * ((r : ℤ) + 1) :=
              add_nonneg (mul_nonneg (by omega) (by linarith))
                (mul_nonneg (by linarith) (by omega))
            rw [hz_mk]
            linarith
          have h1_nat : g ≤ (m - k - 1) * (r + 1) := by exact_mod_cast h1
          exact h1_nat.trans (Nat.mul_le_mul_right (r + 1) hke)
      exact hnum.wilfConjectureFor_iff_numericalLeftCard.mpr hgoal_n

/-- Every numerical semigroup `S` with embedding dimension `e(S) ∈ {2, 3}` satisfies Wilf's
conjecture. -/
theorem wilfConjectureFor_of_numericalEmbeddingDim_mem {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup)
    (he : S.numericalEmbeddingDim = 2 ∨ S.numericalEmbeddingDim = 3) :
    S.WilfConjectureFor :=
  hS.wilfConjectureFor_of_numericalEmbeddingDim_le_three (by omega)

/-- If `S ∈ concTwoFixedMult m` has `F(S) > 2 * m`, then `m + 4 ≤ 2 * n(S)`. -/
theorem add_four_le_two_mul_numericalLeftCard_of_mem_concTwoFixedMult {m : ℕ}
    {S : AddSubmonoid ℕ} (hS : S ∈ concTwoFixedMult m)
    (hF : 2 * (m : ℤ) < S.numericalFrobenius) :
    m + 4 ≤ 2 * S.numericalLeftCard := by
  classical
  obtain ⟨hnum, hconc, hmS⟩ := mem_concTwoFixedMult_iff.mp hS
  have hm_mem : m ∈ S := hmS ▸ numericalMultiplicity_mem hnum
  have hm_pos : 0 < m := hmS ▸ numericalMultiplicity_pos hnum
  let f : ℕ → ℕ := fun j ↦ if m + 2 * j + 1 ∈ S then m + 2 * j + 1 else m + 2 * j + 2
  have hf_mem : ∀ j, f j ∈ S := fun j ↦ by
    dsimp [f]
    split_ifs with h1
    · exact h1
    · have hlt : S.numericalMultiplicity < m + 2 * j + 1 := by omega
      exact (numericalConcentration_le_two_iff_forall_notMem hnum).mp hconc.le
        (m + 2 * j + 1) h1 hlt
  have hf_bounds : ∀ j, m + 2 * j + 1 ≤ f j ∧ f j ≤ m + 2 * j + 2 := fun j ↦ by
    dsimp [f]
    split_ifs <;> omega
  have hf_inj : Function.Injective f := fun j₁ j₂ heq ↦ by
    have hb1 := hf_bounds j₁
    have hb2 := hf_bounds j₂
    omega
  let k := (m - 1) / 2
  let P_mid : Finset ℕ := (Finset.range k).image f
  let B : Finset ℕ := {0, m, 2 * m}
  have hdisj : Disjoint B P_mid := by
    rw [Finset.disjoint_left]
    intro x hxB hxP
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hxB
    simp only [P_mid, Finset.mem_image, Finset.mem_range] at hxP
    rcases hxP with ⟨j, hj, rfl⟩
    have hb := hf_bounds j
    have h2j : m + 2 * j + 2 < 2 * m := by omega
    rcases hxB with h0 | hmeq | h2meq <;> omega
  have hsub : ((B ∪ P_mid : Finset ℕ) : Set ℕ) ⊆ S.numericalLeftElements := by
    intro x hx
    rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe] at hx
    rw [mem_numericalLeftElements_iff]
    rcases hx with hxB | hxP
    · simp only [B, Finset.mem_insert, Finset.mem_singleton] at hxB
      rcases hxB with rfl | rfl | rfl
      · exact ⟨S.zero_mem, by omega⟩
      · exact ⟨hm_mem, by omega⟩
      · exact ⟨by simpa [two_mul] using S.add_mem hm_mem hm_mem, hF⟩
    · simp only [P_mid, Finset.mem_image, Finset.mem_range] at hxP
      rcases hxP with ⟨j, hj, rfl⟩
      have hb := hf_bounds j
      exact ⟨hf_mem j, by omega⟩
  have hcard_B : B.card = 3 := by
    simp only [B]
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  have hcard_P : P_mid.card = k := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
  have hle_left : 3 + k ≤ S.numericalLeftCard := by
    have hle := Set.ncard_le_ncard hsub hnum.finite_numericalLeftElements
    rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj, hcard_B, hcard_P,
      ← numericalLeftCard_def] at hle
    exact hle
  rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hk_eq : k = q - 1 := by omega
    omega
  · have hk_eq : k = q := by omega
    omega

/-- Rational-division form of `add_four_le_two_mul_numericalLeftCard_of_mem_concTwoFixedMult`:
if `S ∈ concTwoFixedMult m` and `F(S) > 2 * m`, then `m / 2 + 2 ≤ n(S)` in `ℚ`. -/
theorem div_two_add_two_le_numericalLeftCard_of_mem_concTwoFixedMult {m : ℕ}
    {S : AddSubmonoid ℕ} (hS : S ∈ concTwoFixedMult m)
    (hF : 2 * (m : ℤ) < S.numericalFrobenius) :
    (m : ℚ) / 2 + 2 ≤ (S.numericalLeftCard : ℚ) := by
  have hnat : (m : ℚ) + 4 ≤ 2 * (S.numericalLeftCard : ℚ) := by
    exact_mod_cast add_four_le_two_mul_numericalLeftCard_of_mem_concTwoFixedMult hS hF
  linarith

/-- Every numerical semigroup with concentration `2` satisfies Wilf's conjecture. -/
theorem wilfConjectureFor_of_numericalConcentration_eq_two {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hconc : numericalConcentration S = 2) :
    S.WilfConjectureFor := by
  by_cases helem : IsElementaryNumerical S
  · exact wilfConjectureFor_of_isElementaryNumerical helem
  · by_cases hed : S.numericalEmbeddingDim ≤ 3
    · exact hS.wilfConjectureFor_of_numericalEmbeddingDim_le_three hed
    · have hed4 : 4 ≤ S.numericalEmbeddingDim := Nat.not_le.mp hed
      have hne_top : S ≠ ⊤ := fun htop ↦ by
        rw [htop, numericalConcentration_top] at hconc
        omega
      set m := S.numericalMultiplicity
      have hm_mem : m ∈ S := numericalMultiplicity_mem hS
      have hm_pos : 0 < m := numericalMultiplicity_pos hS
      have hF_nonneg : 0 ≤ S.numericalFrobenius := numericalFrobenius_nonneg hS hne_top
      set F := S.numericalFrobenius.toNat
      have hF_cast : (F : ℤ) = S.numericalFrobenius := Int.toNat_of_nonneg hF_nonneg
      have hF_not : F ∉ S := numericalFrobenius_toNat_notMem hS hne_top
      have h2m_mem : 2 * m ∈ S := by
        simpa [two_mul] using S.add_mem hm_mem hm_mem
      have hF_ne_2m : F ≠ 2 * m := fun heq ↦ hF_not (heq ▸ h2m_mem)
      have hF_gt : 2 * (m : ℤ) < S.numericalFrobenius := by
        rw [isElementaryNumerical_iff] at helem
        push Not at helem
        have hle := helem hS
        omega
      have hn_lower : m + 4 ≤ 2 * S.numericalLeftCard :=
        add_four_le_two_mul_numericalLeftCard_of_mem_concTwoFixedMult ⟨hS, hconc, rfl⟩ hF_gt
      let G_ge : Set ℕ := {h ∈ S.numericalGaps | m ≤ h}
      let f : ℕ → ℕ := fun h ↦ if h = F then m else h + 1
      have hmaps : Set.MapsTo f G_ge (S.numericalLeftElements \ {0}) := by
        intro h hh
        rcases hh with ⟨hh_gap, hmh⟩
        rw [mem_numericalGaps] at hh_gap
        have hm_lt_h : m < h := lt_of_le_of_ne hmh fun heq ↦ hh_gap (heq.symm ▸ hm_mem)
        have hh_le_F : h ≤ F := by
          by_contra! hgt
          exact hh_gap (mem_of_numericalFrobenius_lt hS (by omega))
        rw [Set.mem_sdiff, mem_numericalLeftElements_iff, Set.mem_singleton_iff]
        dsimp [f]
        split_ifs with hF_eq
        · exact ⟨⟨hm_mem, by omega⟩, hm_pos.ne'⟩
        · have hh1_mem : h + 1 ∈ S :=
            (numericalConcentration_le_two_iff_forall_notMem hS).mp hconc.le h hh_gap hm_lt_h
          have hh1_ne_F : h + 1 ≠ F := fun heq ↦ hF_not (heq ▸ hh1_mem)
          have hlt_F : ((h + 1 : ℕ) : ℤ) < S.numericalFrobenius := by
            rw [← hF_cast]
            exact_mod_cast (by omega : h + 1 < F)
          exact ⟨⟨hh1_mem, hlt_F⟩, id⟩
      have hinj : Set.InjOn f G_ge := by
        intro h₁ hh₁ h₂ hh₂ heq
        have hm1 : m < h₁ :=
          lt_of_le_of_ne hh₁.2 fun h ↦ (mem_numericalGaps S).mp hh₁.1 (h.symm ▸ hm_mem)
        have hm2 : m < h₂ :=
          lt_of_le_of_ne hh₂.2 fun h ↦ (mem_numericalGaps S).mp hh₂.1 (h.symm ▸ hm_mem)
        dsimp [f] at heq
        split_ifs at heq with h1F h2F
        · exact h1F.trans h2F.symm
        · omega
        · omega
        · omega
      have h0_left : 0 ∈ S.numericalLeftElements :=
        mem_numericalLeftElements_iff.mpr ⟨S.zero_mem, by omega⟩
      have hfin_left_sdiff : (S.numericalLeftElements \ {0}).Finite :=
        hS.finite_numericalLeftElements.sdiff
      have hG_ge_card : G_ge.ncard ≤ S.numericalLeftCard - 1 := by
        have hle := Set.ncard_le_ncard_of_injOn f hmaps hinj hfin_left_sdiff
        rwa [Set.ncard_sdiff_singleton_of_mem h0_left, ← numericalLeftCard_def] at hle
      have hgaps_split : S.numericalGaps = Set.Ico 1 m ∪ G_ge := by
        ext h
        simp only [Set.mem_union, Set.mem_Ico, Set.mem_ofPred_eq, G_ge, mem_numericalGaps]
        refine ⟨fun hnot ↦ ?_, ?_⟩
        · have h0 : h ≠ 0 := fun h0 ↦ hnot (h0 ▸ S.zero_mem)
          rcases lt_or_ge h m with hlt | hge
          · exact Or.inl ⟨by omega, hlt⟩
          · exact Or.inr ⟨hnot, hge⟩
        · rintro (⟨h1, hhm⟩ | ⟨hnot, _⟩)
          · intro hmem
            have hle_m := numericalMultiplicity_le hmem (by omega)
            omega
          · exact hnot
      have hdisj_gaps : Disjoint (Set.Ico 1 m) G_ge := by
        rw [Set.disjoint_left]
        intro h h1 h2
        rw [Set.mem_Ico] at h1
        exact absurd h2.2 (not_le_of_gt h1.2)
      have hfin_G_ge : G_ge.Finite := hS.finite_numericalGaps.subset fun _ h ↦ h.1
      have hIco_card : (Set.Ico 1 m).ncard = m - 1 := by
        rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico]
      have hg_bound : S.numericalGenus ≤ m + S.numericalLeftCard - 2 := by
        have h0_le : 1 ≤ S.numericalLeftCard :=
          (Set.ncard_pos hS.finite_numericalLeftElements).mpr ⟨0, h0_left⟩
        have hg_eq : S.numericalGenus = (m - 1) + G_ge.ncard := by
          rw [numericalGenus_def, hgaps_split,
            Set.ncard_union_eq hdisj_gaps (Set.finite_lt_nat m |>.subset fun _ h ↦ h.2) hfin_G_ge,
            hIco_card]
        omega
      have hwilf_n : S.numericalGenus ≤ (S.numericalEmbeddingDim - 1) * S.numericalLeftCard := by
        have h3 : S.numericalGenus ≤ 3 * S.numericalLeftCard := by omega
        exact h3.trans (Nat.mul_le_mul_right S.numericalLeftCard (by omega))
      exact hS.wilfConjectureFor_iff_numericalLeftCard.mpr hwilf_n

/-- Every numerical semigroup with concentration at most `2` satisfies Wilf's conjecture. -/
theorem wilfConjectureFor_of_numericalConcentration_le_two {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hconc : numericalConcentration S ≤ 2) :
    S.WilfConjectureFor := by
  have h1 := one_le_numericalConcentration hS
  rcases eq_or_lt_of_le hconc with h2 | hlt
  · exact wilfConjectureFor_of_numericalConcentration_eq_two hS h2
  · have hhalf := (numericalConcentration_eq_one_iff_isHalfLineNumerical hS).mp (by omega)
    exact wilfConjectureFor_of_isElementaryNumerical hhalf.isElementaryNumerical

end SectionFourWilf

end Papers.arxiv_2103_16723
