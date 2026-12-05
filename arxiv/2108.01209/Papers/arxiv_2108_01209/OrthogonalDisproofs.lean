module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Vázquez-Ávila, "On ($1,C_4$)
   one-factorization and two orthogonal ($2,C_4$) one-factorization of complete graphs",
   arXiv:2108.01209, https://arxiv.org/abs/2108.01209. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01209.OrthogonalTwoC4

import Mathlib.Tactic.LinearCombination

/-!
# Section 3 Disproofs, `K₁₂` Impossibility, and Unconditional Corollary 3.4

This module formalizes, under standard Lean axioms, the formal disproofs and non-vacuity witnesses
for Section 3 of `arXiv:2108.01209v1` (*On $(1,C_4)$ one-factorization and two orthogonal
$(2,C_4)$ one-factorization of complete graphs* by Adrián Vázquez-Ávila), together with an
unconditional proof of Corollary 3.4:

1. Disproof of the literal `∞ ∉ V(C₄)` typo in Lemma 3.1 (`not_lemma_beta_betamedios_orto_literal`).
2. Non-vacuity and refutation of Lemma 3.2 (`lemma_final_2_hypotheses_nonvacuous`,
   `not_lemma_final_2_literal`).
3. Impossibility of orthogonal `(2, C₄)` `1`-factorizations on `K₁₂`
   (`not_exists_areOrthogonalLCkOneFactorizations_two_four_twelve`,
   `not_exists_areOrthogonalLCkOneFactorizations_two_four_eleven`) and refutation of Theorem 1.5 /
   Theorem 3.3 (`theorem_main_2_hypotheses_nonvacuous`, `not_theorem_main_2_literal`).
4. Unconditional proof of Corollary 3.4 (`exists_orthogonal_atMost_two_c4`) for all finite fields
   `F` with `|F| ≡ 3 (mod 8)` and `|F| ≡ 11 (mod 12)`, plus attainment of `2` for `59 ≤ |F|`
   (`exists_orthogonal_atMost_two_c4_attained`).

## Main declarations

* `Papers.arxiv_2108_01209.not_lemma_beta_betamedios_orto_literal`
* `Papers.arxiv_2108_01209.lemma_final_2_hypotheses_nonvacuous`,
  `Papers.arxiv_2108_01209.not_lemma_final_2_literal`
* `Papers.arxiv_2108_01209.not_exists_areOrthogonalLCkOneFactorizations_two_four_twelve`,
  `Papers.arxiv_2108_01209.not_exists_areOrthogonalLCkOneFactorizations_two_four_eleven`,
  `Papers.arxiv_2108_01209.theorem_main_2_hypotheses_nonvacuous`,
  `Papers.arxiv_2108_01209.not_theorem_main_2_literal`
* `Papers.arxiv_2108_01209.copyCount_self_cycleGraph_four_eq_zero`,
  `Papers.arxiv_2108_01209.negStarter_factor_union_iso`,
  `Papers.arxiv_2108_01209.exists_orthogonal_atMost_two_c4_attained`,
  `Papers.arxiv_2108_01209.exists_orthogonal_atMost_two_c4`

## Source correspondence

* Section 3, Lemma 3.1 (`\label{lemma:beta,betamedios,orto}`, `main.tex:302–304`) —
  `not_lemma_beta_betamedios_orto_literal`.
* Section 3, Lemma 3.2 (`\label{lemma:final_2}`, `main.tex:312–314`) —
  `lemma_final_2_hypotheses_nonvacuous`, `not_lemma_final_2_literal`.
* Section 1, Theorem 1.5 (`main.tex:129–131`) & Section 3, Theorem 3.3 (`\label{theorem:main_2}`,
  `main.tex:358–360`) — `not_exists_areOrthogonalLCkOneFactorizations_two_four_twelve`,
  `theorem_main_2_hypotheses_nonvacuous`, `not_theorem_main_2_literal`.
* Section 3, Corollary 3.4 (`main.tex:368–370`) — `exists_orthogonal_atMost_two_c4`,
  `exists_orthogonal_atMost_two_c4_attained`.
-/

public section

namespace Papers.arxiv_2108_01209

open SimpleGraph

/-! ### Private Helpers -/

section PrivateHelpers

/-- Publicly provable identification of `hS.factor g` with the `1`-factor graph of
`hS.factorPartner g`. -/
private lemma factor_eq_toSimpleGraph {Γ : Type*} [AddCommGroup Γ] {S : Set (Sym2 Γ)}
    (hS : IsGroupStarter S) (g : Γ) :
    hS.factor g = (hS.isOneFactor_factorPartner g).toSimpleGraph := by
  ext u v
  simp [IsGroupStarter.factor_adj, IsOneFactor.toSimpleGraph_adj]

/-- Partner formula for `hS.factorPartner i` on `some x` when `x - i ∈ QR(F)`. -/
private lemma horton_fpi_qr {F : Type*} [Field F] [Fintype F]
    (hq4 : Fintype.card F % 4 = 3) (hq3 : Fintype.card F ≠ 3)
    {β : F} (hβ : β ∈ nqrSet F) (hβ1 : β ≠ -1) {i x : F} (hx : x - i ∈ qrSet F) :
    (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.factorPartner i (some x) =
      some ((x - i) * β + i) := by
  rw [IsGroupStarter.factorPartner_some_of_ne _ (sub_ne_zero.mp hx.1),
    hortonStarter_partner_of_mem_qrSet hq4 hq3 hβ hβ1 hx]

/-- Partner formula for `hS.factorPartner i` on `some x` when `x - i ∈ NQR(F)`. -/
private lemma horton_fpi_nqr {F : Type*} [Field F] [Fintype F]
    (hq4 : Fintype.card F % 4 = 3) (hq3 : Fintype.card F ≠ 3)
    {β : F} (hβ : β ∈ nqrSet F) (hβ1 : β ≠ -1) {i x : F} (hx : x - i ∈ nqrSet F) :
    (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.factorPartner i (some x) =
      some ((x - i) * β⁻¹ + i) := by
  rw [IsGroupStarter.factorPartner_some_of_ne _ (sub_ne_zero.mp (nqrSet_ne_zero hx)),
    hortonStarter_partner_of_mem_nqrSet hq4 hq3 hβ hβ1 hx]

/-- Partner formula for `hS.negStarter.factorPartner i` on `some x` when `x - i ∈ NQR(F)`. -/
private lemma negHorton_fpi_nqr {F : Type*} [Field F] [Fintype F]
    (hq4 : Fintype.card F % 4 = 3) (hq3 : Fintype.card F ≠ 3)
    {β : F} (hβ : β ∈ nqrSet F) (hβ1 : β ≠ -1) {i x : F} (hx : x - i ∈ nqrSet F) :
    (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.negStarter.factorPartner i (some x) =
      some ((x - i) * β + i) := by
  rw [IsGroupStarter.factorPartner_some_of_ne _ (sub_ne_zero.mp (nqrSet_ne_zero hx)),
    negHortonStarter_partner_of_mem_nqrSet hq4 hq3 hβ hβ1 hx]

/-- Partner formula for `hS.negStarter.factorPartner i` on `some x` when `x - i ∈ QR(F)`. -/
private lemma negHorton_fpi_qr {F : Type*} [Field F] [Fintype F]
    (hq4 : Fintype.card F % 4 = 3) (hq3 : Fintype.card F ≠ 3)
    {β : F} (hβ : β ∈ nqrSet F) (hβ1 : β ≠ -1) {i x : F} (hx : x - i ∈ qrSet F) :
    (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.negStarter.factorPartner i (some x) =
      some ((x - i) * β⁻¹ + i) := by
  rw [IsGroupStarter.factorPartner_some_of_ne _ (sub_ne_zero.mp hx.1),
    negHortonStarter_partner_of_mem_qrSet hq4 hq3 hβ hβ1 hx]

end PrivateHelpers

/-! ### 4. Formal Disproofs and Non-Vacuity Witnesses (Section 3) -/

section Disproofs

private local instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩
private local instance instFactPrime59 : Fact (Nat.Prime 59) := ⟨by decide⟩

/-- **Disproof of literal Lemma 3.1** (`\label{lemma:beta,betamedios,orto}`, `main.tex:303`):
the compiled statement contains a sign typo (`∞ ∉ V(C₄)` instead of `∞ ∈ V(C₄)`). Witnessed on
`ZMod 59` with `β = 54 ∈ hortonM3Set (ZMod 59)`, where `F₀ ⊔ G₁` contains `2` copies of `C₄`, all
avoiding `∞` (`none`). -/
theorem not_lemma_beta_betamedios_orto_literal :
    ¬ ∀ (F : Type) [Field F] [Fintype F] (hq8 : Fintype.card F % 8 = 3)
        (β : F) (hβ : β ∈ nqrSet F) (hβ1 : β ≠ -1),
        β ≠ 2 → β ≠ 2⁻¹ →
        let hS := (hortonStarter_isStrongStarter (by omega)
          (card_ne_three_of_mem_nqrSet_ne_neg_one (by omega) hβ hβ1) hβ hβ1).1
        ∀ (g h : F) (C : Copy (cycleGraph 4) (hS.factor g ⊔ hS.negStarter.factor h)),
          (none : Option F) ∈ Set.range C := by
  classical
  intro hall
  have h54 := fifty_four_mem_hortonM3Set_zmod_fifty_nine
  have hq8 : Fintype.card (ZMod 59) % 8 = 3 := by decide
  have hq4 : Fintype.card (ZMod 59) % 4 = 3 := by omega
  have hβ : (54 : ZMod 59) ∈ nqrSet (ZMod 59) := h54.1
  have hβ1 : (54 : ZMod 59) ≠ -1 := h54.2.1
  have hβ2 : (54 : ZMod 59) ≠ 2 := h54.2.2.1
  have hβ2i : (54 : ZMod 59) ≠ 2⁻¹ := h54.2.2.2.1
  have hq3 : Fintype.card (ZMod 59) ≠ 3 := card_ne_three_of_mem_nqrSet_ne_neg_one hq4 hβ hβ1
  let hS := (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1
  have hcnt := hortonOrth_copyCount_of_mem_hortonM3Set hq8 h54 (0 : ZMod 59) (1 : ZMod 59)
  have h10 : (1 : ZMod 59) - 0 ∈ qrSet (ZMod 59) := by rw [sub_zero]; exact one_mem_qrSet
  dsimp only at hcnt
  simp only [h10, ↓reduceIte] at hcnt
  have hne0 : (hS.factor 0 ⊔ hS.negStarter.factor 1).copyCount (cycleGraph 4) ≠ 0 := by omega
  have hnotfree : ¬ (cycleGraph 4).Free (hS.factor 0 ⊔ hS.negStarter.factor 1) := by
    rwa [← copyCount_eq_zero]
  have hnonempty : Nonempty (Copy (cycleGraph 4) (hS.factor 0 ⊔ hS.negStarter.factor 1)) := by
    rw [SimpleGraph.Free, SimpleGraph.IsContained] at hnotfree
    exact not_not.mp hnotfree
  obtain ⟨C⟩ := hnonempty
  have hin : (none : Option (ZMod 59)) ∈ Set.range C :=
    hall (ZMod 59) hq8 54 hβ hβ1 hβ2 hβ2i 0 1 C
  exact hortonOrth_no_c4_at_infty hq4 hq3 hβ hβ1 hβ2 hβ2i 0 1 C hin

/-- **Non-vacuity of Lemma 3.2 hypotheses**: witnessed by `ZMod 59` and
`β = 32 ∈ hortonM2Set (ZMod 59)`. -/
theorem lemma_final_2_hypotheses_nonvacuous :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (β : F),
      Fintype.card F % 8 = 3 ∧ Fintype.card F % 12 = 11 ∧
      β ∈ nqrSet F ∧ β ≠ -1 ∧ β ≠ 2 ∧ β ≠ 2⁻¹ ∧
      β + 1 ∈ nqrSet F ∧ β - 1 ∈ nqrSet F ∧ β ^ 2 + 1 ∈ qrSet F := by
  have h32 := thirty_two_mem_hortonM2Set_zmod_fifty_nine
  refine ⟨ZMod 59, inferInstance, inferInstance, 32, by decide, by decide,
    h32.1, h32.2.1, h32.2.2.1, h32.2.2.2.1, h32.2.2.2.2.2.1, h32.2.2.2.2.1,
    ⟨sq_add_one_ne_zero_of_card_mod_four_eq_three (by decide) 32, h32.2.2.2.2.2.2⟩⟩

/-- **Disproof of Lemma 3.2** (`\label{lemma:final_2}`, `main.tex:312`): under all standing and
local hypotheses of Lemma 3.2, the orthogonal Horton `1`-factorizations generated by `S_β` and
`-S_β` do **not** form a pair of orthogonal `(2, C_4)` `1`-factorizations (in fact, every mixed
union `F_g ⊔ G_h` is `C₄`-free). -/
theorem not_lemma_final_2_literal :
    ¬ ∀ (F : Type) [Field F] [Fintype F] (hq8 : Fintype.card F % 8 = 3)
        (hq12 : Fintype.card F % 12 = 11) (β : F) (hβ : β ∈ nqrSet F) (hβ1 : β ≠ -1),
        β ≠ 2 → β ≠ 2⁻¹ → β + 1 ∈ nqrSet F → β - 1 ∈ nqrSet F → β ^ 2 + 1 ∈ qrSet F →
        let hS := (hortonStarter_isStrongStarter (by omega)
          (card_ne_three_of_mem_nqrSet_ne_neg_one (by omega) hβ hβ1) hβ hβ1).1
        AreOrthogonalLCkOneFactorizations (⊤ : SimpleGraph (Option F)) 2 4
          hS.factor hS.negStarter.factor := by
  intro hall
  obtain ⟨F, _, _, β, hq8, hq12, hβ, hβ1, hβ2, hβ2i, hbp1, hbm1, hβsq⟩ :=
    lemma_final_2_hypotheses_nonvacuous
  have horth := hall F hq8 hq12 β hβ hβ1 hβ2 hβ2i hbp1 hbm1 hβsq
  exact not_areOrthogonalLCkOneFactorizations_two_four_horton (by omega)
    (card_ne_three_of_mem_nqrSet_ne_neg_one (by omega) hβ hβ1) hβ hβ1 2 (by decide) horth

/-- **Impossibility on `K₁₂` (`Fin 12`)**: no pair of orthogonal `(2, C_4)` `1`-factorizations
of `K₁₂` exists at all (not merely Horton pairs). -/
theorem not_exists_areOrthogonalLCkOneFactorizations_two_four_twelve :
    ¬ ∃ (I J : Type _) (_ : Fintype I) (_ : Fintype J)
        (Ffac : I → SimpleGraph (Fin 12)) (Gfac : J → SimpleGraph (Fin 12)),
      AreOrthogonalLCkOneFactorizations (⊤ : SimpleGraph (Fin 12)) 2 4 Ffac Gfac := by
  classical
  rintro ⟨I, J, _, _, Ffac, Gfac, _, _, ⟨hF, hG, horth⟩, hcnt⟩
  -- Step 1: Pick any factor `Ffac i` (via edge `{0, 1}` of `K₁₂`).
  have he01 : s((0 : Fin 12), (1 : Fin 12)) ∈ (⊤ : SimpleGraph (Fin 12)).edgeSet := by
    simp
  obtain ⟨i, _⟩ := hF.exists_mem_edgeSet ⟨s(0, 1), he01⟩
  obtain ⟨σ₁, h₁, hF_eq⟩ := isKFactor_one_iff_exists_isOneFactor.mp (hF.isKFactor i)
  -- Step 2: Let `v = σ₁ 0` and pick `j : J` whose factor `Gfac j` contains edge `{0, v}`.
  let v : Fin 12 := σ₁ 0
  have hv0 : v ≠ 0 := h₁.ne 0
  have he0v : s((0 : Fin 12), v) ∈ (⊤ : SimpleGraph (Fin 12)).edgeSet := by
    simp [hv0.symm]
  obtain ⟨j, hj_mem⟩ := hG.exists_mem_edgeSet ⟨s(0, v), he0v⟩
  obtain ⟨σ₂, h₂, hG_eq⟩ := isKFactor_one_iff_exists_isOneFactor.mp (hG.isKFactor j)
  have hσ2_0 : σ₂ 0 = v := by
    change s(0, v) ∈ (Gfac j).edgeSet at hj_mem
    rw [mem_edgeSet, ← hG_eq, IsOneFactor.toSimpleGraph_adj] at hj_mem
    exact hj_mem
  have hσ1_v : σ₁ v = 0 := h₁.1 0
  have hσ2_v : σ₂ v = 0 := by rw [← hσ2_0, h₂.1]
  -- Step 3: `{s(0, v)}` is the unique shared edge, so `σ₁ u = σ₂ u ↔ u = 0 ∨ u = v`.
  have hshared_0v : s((0 : Fin 12), v) ∈ (Ffac i ⊓ Gfac j).edgeSet := by
    rw [mem_edgeSet, inf_adj, ← hF_eq, ← hG_eq, IsOneFactor.toSimpleGraph_adj,
      IsOneFactor.toSimpleGraph_adj]
    exact ⟨rfl, hσ2_0⟩
  have hagree : ∀ u : Fin 12, σ₁ u = σ₂ u ↔ u = 0 ∨ u = v := by
    intro u
    constructor
    · intro hu
      have hsu : s(u, σ₁ u) ∈ (Ffac i ⊓ Gfac j).edgeSet := by
        rw [mem_edgeSet, inf_adj, ← hF_eq, ← hG_eq, IsOneFactor.toSimpleGraph_adj,
          IsOneFactor.toSimpleGraph_adj]
        exact ⟨rfl, hu.symm⟩
      have heq := horth i j hsu hshared_0v
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact hσ2_0.symm
      · rw [hσ1_v, hσ2_v]
  -- Step 4: Count vertices in `E = {0, v}`, `A = {w | IsAltFourCycle σ₁ σ₂ w}`, and remainder `R`.
  let E : Set (Fin 12) := {0, v}
  let A : Set (Fin 12) := {w : Fin 12 | IsAltFourCycle σ₁ σ₂ w}
  let R : Set (Fin 12) := Set.univ \ (E ∪ A)
  have hE_card : E.ncard = 2 := by
    rw [Set.ncard_pair hv0.symm]
  have hA_card : A.ncard = 8 := by
    have h4 := four_mul_copyCount_sup_cycleGraph_four h₁ h₂
    rw [hF_eq, hG_eq, hcnt i j] at h4
    change 4 * 2 = A.ncard at h4
    omega
  have hEA_disj : Disjoint E A := Set.disjoint_left.mpr fun w hwE hwA ↦ by
    have heq : σ₁ w = σ₂ w := (hagree w).mpr (by simpa [E] using hwE)
    exact (isAltFourCycle_iff.mp hwA).1 heq
  have hEA_card : (E ∪ A).ncard = 10 := by
    rw [Set.ncard_union_eq hEA_disj (Set.toFinite _) (Set.toFinite _), hE_card, hA_card]
  have hR_card : R.ncard = 2 := by
    rw [Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin, hEA_card]
  -- Step 5: Both `σ₁` and `σ₂` preserve `E ∪ A`, hence preserve `R`.
  have hEA_σ1 : ∀ w ∈ E ∪ A, σ₁ w ∈ E ∪ A := by
    rintro w (hwE | hwA)
    · left
      rcases hwE with rfl | rfl
      · exact Or.inr rfl
      · rw [hσ1_v]; exact Or.inl rfl
    · right; exact (isAltFourCycle_orbit_mem h₁ h₂ hwA).1
  have hEA_σ2 : ∀ w ∈ E ∪ A, σ₂ w ∈ E ∪ A := by
    rintro w (hwE | hwA)
    · left
      rcases hwE with rfl | rfl
      · rw [hσ2_0]; exact Or.inr rfl
      · rw [hσ2_v]; exact Or.inl rfl
    · right
      exact ((isAltFourCycle_orbit_mem h₂ h₁ (hwA.symm h₁ h₂)).1).symm h₂ h₁
  have hR_σ1 : ∀ x ∈ R, σ₁ x ∈ R := fun x hx ↦
    ⟨Set.mem_univ _, fun hmem ↦ hx.2 (h₁.1 x ▸ hEA_σ1 (σ₁ x) hmem)⟩
  have hR_σ2 : ∀ x ∈ R, σ₂ x ∈ R := fun x hx ↦
    ⟨Set.mem_univ _, fun hmem ↦ hx.2 (h₂.1 x ▸ hEA_σ2 (σ₂ x) hmem)⟩
  -- Step 6: Any `x ∈ R` forces `R = {x, σ₁ x}`, so `σ₂ x = σ₁ x`, contradicting `x ∉ E`!
  obtain ⟨x, hxR⟩ : R.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hx1R : σ₁ x ∈ R := hR_σ1 x hxR
  have hx2R : σ₂ x ∈ R := hR_σ2 x hxR
  have hpair_sub : ({x, σ₁ x} : Set (Fin 12)) ⊆ R := by
    rintro y (rfl | rfl)
    · exact hxR
    · exact hx1R
  have hpair_card : ({x, σ₁ x} : Set (Fin 12)).ncard = 2 :=
    Set.ncard_pair (h₁.ne x).symm
  have hR_eq : ({x, σ₁ x} : Set (Fin 12)) = R :=
    Set.eq_of_subset_of_ncard_le hpair_sub (by rw [hpair_card, hR_card]) (Set.toFinite _)
  have hx2_mem : σ₂ x ∈ ({x, σ₁ x} : Set (Fin 12)) := hR_eq.symm ▸ hx2R
  rcases hx2_mem with h2eq | h2eq
  · exact h₂.ne x h2eq
  · have hxE : x ∈ E := by
      have h := (hagree x).mp h2eq.symm
      simpa [E] using h
    exact hxR.2 (Or.inl hxE)

/-- Impossibility of orthogonal `(2, C_4)` `1`-factorizations on `Option (ZMod 11)`. -/
theorem not_exists_areOrthogonalLCkOneFactorizations_two_four_eleven :
    ¬ ∃ (I J : Type _) (_ : Fintype I) (_ : Fintype J)
        (Ffac : I → SimpleGraph (Option (ZMod 11)))
        (Gfac : J → SimpleGraph (Option (ZMod 11))),
      AreOrthogonalLCkOneFactorizations (⊤ : SimpleGraph (Option (ZMod 11))) 2 4 Ffac Gfac := by
  rintro ⟨I, J, _, _, Ffac, Gfac, horth⟩
  have hcard : Fintype.card (Option (ZMod 11)) = 12 := by decide
  let e : Option (ZMod 11) ≃ Fin 12 := Fintype.equivFinOfCardEq hcard
  let eG : (⊤ : SimpleGraph (Option (ZMod 11))) ≃g (⊤ : SimpleGraph (Fin 12)) :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp [e.injective.eq_iff] }
  exact not_exists_areOrthogonalLCkOneFactorizations_two_four_twelve
    ⟨I, J, inferInstance, inferInstance, _, _, horth.congr eG⟩

/-- **Non-vacuity of Theorem 1.5 / Theorem 3.3 hypotheses**:
`ZMod 11` is a finite field with `|ZMod 11| ≡ 3 (mod 8)` and `|ZMod 11| ≡ 11 (mod 12)`. -/
theorem theorem_main_2_hypotheses_nonvacuous :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F),
      Fintype.card F % 8 = 3 ∧ Fintype.card F % 12 = 11 :=
  ⟨ZMod 11, inferInstance, inferInstance, by decide, by decide⟩

/-- **Disproof of Theorem 1.5 / Theorem 3.3** (`\label{theorem:main_2}`, `main.tex:129, 358`):
for `q = 11` (`11 ≡ 3 (mod 8)` and `11 ≡ -1 (mod 12)`), there exists no pair of orthogonal
`(2, C_4)` `1`-factorizations of `K₁₂` (`⊤ : SimpleGraph (Option (ZMod 11))`). -/
theorem not_theorem_main_2_literal :
    ¬ ∀ (F : Type) [Field F] [Fintype F],
        Fintype.card F % 8 = 3 → Fintype.card F % 12 = 11 →
        ∃ (I J : Type _) (_ : Fintype I) (_ : Fintype J)
          (Ffac : I → SimpleGraph (Option F)) (Gfac : J → SimpleGraph (Option F)),
          AreOrthogonalLCkOneFactorizations (⊤ : SimpleGraph (Option F)) 2 4 Ffac Gfac := by
  intro hall
  exact not_exists_areOrthogonalLCkOneFactorizations_two_four_eleven
    (hall (ZMod 11) (by decide) (by decide))

end Disproofs

/-! ### 5. Unconditional Proof of Corollary 3.4 -/

section Corollary34

/-- For any `1`-factor `h : (⊤ : SimpleGraph V).IsOneFactor σ`, the self-union
`h.toSimpleGraph ⊔ h.toSimpleGraph` is `C₄`-free. -/
theorem copyCount_self_cycleGraph_four_eq_zero {V : Type*} [Fintype V] {σ : V → V}
    (h : (⊤ : SimpleGraph V).IsOneFactor σ) :
    (h.toSimpleGraph ⊔ h.toSimpleGraph).copyCount (cycleGraph 4) = 0 := by
  rw [copyCount_sup_cycleGraph_four_eq_zero_iff]
  intro v hv
  exact (isAltFourCycle_iff.mp hv).1 rfl

/-- Negation equivalence `none ↦ none`, `some x ↦ some (-x)` on `Option Γ`. -/
private def optionNegEquiv {Γ : Type*} [AddCommGroup Γ] : Option Γ ≃ Option Γ where
  toFun := Option.map Neg.neg
  invFun := Option.map Neg.neg
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp

/-- For any group starter `S` on an additive abelian group `Γ`, negation `optionNegEquiv` yields a
graph isomorphism between unions of `-S`-factors and unions of `S`-factors:
`(-S).factor g ⊔ (-S).factor h ≃g S.factor (-g) ⊔ S.factor (-h)`. -/
def negStarter_factor_union_iso {Γ : Type*} [AddCommGroup Γ] {S : Set (Sym2 Γ)}
    (hS : IsGroupStarter S) (g h : Γ) :
    (hS.negStarter.factor g ⊔ hS.negStarter.factor h) ≃g
      (hS.factor (-g) ⊔ hS.factor (-h)) := by
  have hfp : ∀ (a : Γ) (u v : Option Γ),
      hS.factorPartner (-a) (optionNegEquiv u) = optionNegEquiv v ↔
        hS.negStarter.factorPartner a u = v := by
    intro a u v
    rcases u with _ | x
    · rcases v with _ | y <;> simp [optionNegEquiv, neg_eq_iff_eq_neg, eq_comm]
    · by_cases hx : x = a
      · subst hx
        rcases v with _ | y <;> simp [optionNegEquiv]
      · have hnx : -x ≠ -a := fun heq ↦ hx (neg_injective heq)
        simp only [optionNegEquiv, Equiv.coe_fn_mk, Option.map_some,
          IsGroupStarter.factorPartner_some_of_ne _ hx,
          IsGroupStarter.factorPartner_some_of_ne _ hnx]
        rcases v with _ | y
        · simp
        · simp only [Option.map_some, Option.some.injEq]
          have hsub : -x - -a = -(x - a) := by abel
          rw [hsub, IsGroupStarter.partner_negStarter hS]
          constructor
          · intro heq
            apply neg_injective
            calc -(-hS.partner (-(x - a)) + a) = hS.partner (-(x - a)) + -a := by abel
              _ = -y := heq
          · intro heq
            rw [← heq]
            abel
  exact
    { toEquiv := optionNegEquiv
      map_rel_iff' := by
        intro u v
        simp only [sup_adj, IsGroupStarter.factor_adj, hfp] }

section ZModElevenWitness

private local instance instFactPrime11' : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Explicit computable partner function for `F_g` on `Option (ZMod 11)` with `β = 7`
(`7⁻¹ = 8` in `ZMod 11`). -/
private def zmod11F (g : ZMod 11) : Option (ZMod 11) → Option (ZMod 11)
  | none => some g
  | some x =>
    if x = g then none
    else if (x - g) ^ 5 = 1 then some ((x - g) * 7 + g)
    else some ((x - g) * 8 + g)

/-- Explicit computable partner function for `G_h` on `Option (ZMod 11)` with `β = 7`
(`7⁻¹ = 8` in `ZMod 11`). -/
private def zmod11G (h : ZMod 11) : Option (ZMod 11) → Option (ZMod 11)
  | none => some h
  | some x =>
    if x = h then none
    else if (x - h) ^ 5 = 1 then some ((x - h) * 8 + h)
    else some ((x - h) * 7 + h)

private lemma seven_inv_zmod11 : (7 : ZMod 11)⁻¹ = 8 :=
  inv_eq_of_mul_eq_one_right (by decide)

private lemma zmod11_qr_iff (x : ZMod 11) : x ∈ qrSet (ZMod 11) ↔ x ^ 5 = 1 := by
  have hall : ∀ y : ZMod 11, y ^ 5 = 1 ↔ ∃ z : ZMod 11, y = z * z ∧ y ≠ 0 := by decide
  rw [hall x]
  constructor
  · rintro ⟨hx0, z, hz⟩; exact ⟨z, hz, hx0⟩
  · rintro ⟨z, hz, hx0⟩; exact ⟨hx0, z, hz⟩

private lemma seven_mem_nqrSet_zmod11 : (7 : ZMod 11) ∈ nqrSet (ZMod 11) := by
  intro ⟨z, hz⟩
  have hno : ∀ z : ZMod 11, (7 : ZMod 11) ≠ z * z := by decide
  exact hno z hz

private lemma zmod11_fp_eq (g : ZMod 11) :
    let hS := (hortonStarter_isStrongStarter (F := ZMod 11) (by decide) (by decide)
      seven_mem_nqrSet_zmod11 (by decide)).1
    hS.factorPartner g = zmod11F g := by
  funext v
  rcases v with _ | x
  · rfl
  · simp only [zmod11F]
    by_cases hxg : x = g
    · subst hxg; simp
    · simp only [hxg, ↓reduceIte]
      by_cases hqr : x - g ∈ qrSet (ZMod 11)
      · simp only [(zmod11_qr_iff _).mp hqr, ↓reduceIte]
        exact horton_fpi_qr (by decide) (by decide) seven_mem_nqrSet_zmod11 (by decide) hqr
      · have hnqr : x - g ∈ nqrSet (ZMod 11) := by
          have hmem : x - g ∈ qrSet (ZMod 11) ∪ nqrSet (ZMod 11) := by
            rw [qrSet_union_nqrSet]; exact sub_ne_zero.mpr hxg
          exact hmem.resolve_left hqr
        simp only [mt (zmod11_qr_iff _).mpr hqr, ↓reduceIte, ← seven_inv_zmod11]
        exact horton_fpi_nqr (by decide) (by decide) seven_mem_nqrSet_zmod11 (by decide) hnqr

private lemma zmod11_gp_eq (h : ZMod 11) :
    let hS := (hortonStarter_isStrongStarter (F := ZMod 11) (by decide) (by decide)
      seven_mem_nqrSet_zmod11 (by decide)).1
    hS.negStarter.factorPartner h = zmod11G h := by
  funext v
  rcases v with _ | x
  · rfl
  · simp only [zmod11G]
    by_cases hxh : x = h
    · subst hxh; simp
    · simp only [hxh, ↓reduceIte]
      by_cases hqr : x - h ∈ qrSet (ZMod 11)
      · simp only [(zmod11_qr_iff _).mp hqr, ↓reduceIte, ← seven_inv_zmod11]
        exact negHorton_fpi_qr (by decide) (by decide) seven_mem_nqrSet_zmod11 (by decide) hqr
      · have hnqr : x - h ∈ nqrSet (ZMod 11) := by
          have hmem : x - h ∈ qrSet (ZMod 11) ∪ nqrSet (ZMod 11) := by
            rw [qrSet_union_nqrSet]; exact sub_ne_zero.mpr hxh
          exact hmem.resolve_left hqr
        simp only [mt (zmod11_qr_iff _).mpr hqr, ↓reduceIte]
        exact negHorton_fpi_nqr (by decide) (by decide) seven_mem_nqrSet_zmod11 (by decide) hnqr

private lemma zmod11_no_c4_FF :
    ∀ v : Option (ZMod 11), ¬ (zmod11F 0 v ≠ zmod11F 1 v ∧
      zmod11F 1 (zmod11F 0 (zmod11F 1 (zmod11F 0 v))) = v) := by
  decide

private lemma zmod11_no_c4_FG :
    ∀ (i : ZMod 11) (v : Option (ZMod 11)), ¬ (zmod11F 0 v ≠ zmod11G i v ∧
      zmod11G i (zmod11F 0 (zmod11G i (zmod11F 0 v))) = v) := by
  decide

/-- Explicit orthogonal `C₄`-free Horton pair on `Option (ZMod 11)` (`β = 7`). -/
private lemma exists_orthogonal_atMost_two_c4_zmod11 :
    ∃ (Ffac Gfac : ZMod 11 → SimpleGraph (Option (ZMod 11))),
      AreOrthogonalOneFactorizations (⊤ : SimpleGraph (Option (ZMod 11))) Ffac Gfac ∧
      ∀ A ∈ Set.range Ffac ∪ Set.range Gfac, ∀ B ∈ Set.range Ffac ∪ Set.range Gfac,
        (A ⊔ B).copyCount (cycleGraph 4) ≤ 2 := by
  classical
  have hStrong := hortonStarter_isStrongStarter (F := ZMod 11) (by decide) (by decide)
    seven_mem_nqrSet_zmod11 (by decide)
  let hS := hStrong.1
  let hG := hS.negStarter
  have hFF_zero : ∀ g h : ZMod 11, (hS.factor g ⊔ hS.factor h).copyCount (cycleGraph 4) = 0 := by
    intro g h
    by_cases hgh : g = h
    · subst hgh
      rw [factor_eq_toSimpleGraph]
      exact copyCount_self_cycleGraph_four_eq_zero (hS.isOneFactor_factorPartner g)
    · have hunif := hortonFactor_isUniform (F := ZMod 11) (by decide) (by decide)
        seven_mem_nqrSet_zmod11 (by decide)
      have h01 : (hS.factor 0 ⊔ hS.factor 1).copyCount (cycleGraph 4) = 0 := by
        rw [factor_eq_toSimpleGraph, factor_eq_toSimpleGraph,
          copyCount_sup_cycleGraph_four_eq_zero_iff]
        intro v hv
        rw [isAltFourCycle_iff, zmod11_fp_eq 0, zmod11_fp_eq 1] at hv
        exact zmod11_no_c4_FF v hv
      have hfree := hunif.isLCkOneFactorization_of_pair (l := 0) (k := 4) (by decide) (by simp)
        (i₀ := (0 : ZMod 11)) (j₀ := (1 : ZMod 11)) (by decide) h01
      exact hfree.2.2.2 hgh
  have hFG_zero : ∀ g h : ZMod 11, (hS.factor g ⊔ hG.factor h).copyCount (cycleGraph 4) = 0 := by
    intro g h
    rw [factor_eq_toSimpleGraph, factor_eq_toSimpleGraph, copyCount_sup_cycleGraph_four_eq_zero_iff]
    intro v hv
    have hv0 : IsAltFourCycle (hS.factorPartner 0) (hG.factorPartner (h - g))
        (optionAddEquiv (-g) v) := by
      have heq := isAltFourCycle_optionAddEquiv_iff hS hG 0 (h - g) g (optionAddEquiv (-g) v)
      have hinv : optionAddEquiv g (optionAddEquiv (-g) v) = v := by cases v <;> simp
      rw [zero_add, sub_add_cancel, hinv] at heq
      exact heq.mp hv
    rw [isAltFourCycle_iff, zmod11_fp_eq 0, zmod11_gp_eq (h - g)] at hv0
    exact zmod11_no_c4_FG (h - g) (optionAddEquiv (-g) v) hv0
  refine ⟨hS.factor, hG.factor,
    hStrong.areOrthogonalStarters_negStarter.areOrthogonalOneFactorizations, ?_⟩
  rintro A (⟨g, rfl⟩ | ⟨g, rfl⟩) B (⟨h, rfl⟩ | ⟨h, rfl⟩)
  · rw [hFF_zero g h]; exact Nat.zero_le 2
  · rw [hFG_zero g h]; exact Nat.zero_le 2
  · rw [sup_comm, hFG_zero h g]; exact Nat.zero_le 2
  · rw [copyCount_iso_congr (negStarter_factor_union_iso hS g h) .refl, hFF_zero (-g) (-h)]
    exact Nat.zero_le 2

end ZModElevenWitness

/-- **Corollary 3.4 with attainment of `2` for `59 ≤ |F|`**: when `|F| ≡ 3 (mod 8)`,
`|F| ≡ 11 (mod 12)`, and `59 ≤ |F|`, choosing `β ∈ hortonM3Set F` gives orthogonal
`1`-factorizations `(F, G)` of `K_{q+1}` such that every union `A ⊔ B` (`A, B ∈ F ∪ G`) has at
most `2` copies of `C₄`, and `2` is attained by `F_0 ⊔ G_1`. -/
theorem exists_orthogonal_atMost_two_c4_attained {F : Type*} [Field F] [Fintype F]
    (hq8 : Fintype.card F % 8 = 3) (hq12 : Fintype.card F % 12 = 11)
    (h59 : 59 ≤ Fintype.card F) :
    ∃ (Ffac Gfac : F → SimpleGraph (Option F)),
      AreOrthogonalOneFactorizations (⊤ : SimpleGraph (Option F)) Ffac Gfac ∧
      (∀ A ∈ Set.range Ffac ∪ Set.range Gfac, ∀ B ∈ Set.range Ffac ∪ Set.range Gfac,
        (A ⊔ B).copyCount (cycleGraph 4) ≤ 2) ∧
      ∃ g h : F, (Ffac g ⊔ Gfac h).copyCount (cycleGraph 4) = 2 := by
  classical
  obtain ⟨β, hβM3⟩ := hortonM3Set_nonempty hq8 hq12 h59
  have hq4 : Fintype.card F % 4 = 3 := by omega
  have hβ : β ∈ nqrSet F := hβM3.1
  have hβ1 : β ≠ -1 := hβM3.2.1
  have hq3 : Fintype.card F ≠ 3 := card_ne_three_of_mem_nqrSet_ne_neg_one hq4 hβ hβ1
  have hStrong := hortonStarter_isStrongStarter hq4 hq3 hβ hβ1
  let hS := hStrong.1
  let hG := hS.negStarter
  have hFF_free := hortonFactor_isCkFree_of_mem_hortonM3Set hq8 hq12 hβM3
  have hFF_zero : ∀ g h : F, (hS.factor g ⊔ hS.factor h).copyCount (cycleGraph 4) = 0 := by
    intro g h
    by_cases hgh : g = h
    · subst hgh
      rw [factor_eq_toSimpleGraph]
      exact copyCount_self_cycleGraph_four_eq_zero (hS.isOneFactor_factorPartner g)
    · exact hFF_free.2.2.2 hgh
  have hFG_le : ∀ g h : F, (hS.factor g ⊔ hG.factor h).copyCount (cycleGraph 4) ≤ 2 := by
    intro g h
    have hcnt := hortonOrth_copyCount_of_mem_hortonM3Set hq8 hβM3 g h
    dsimp only at hcnt
    rw [hcnt]
    split_ifs <;> omega
  refine ⟨hS.factor, hG.factor,
    hStrong.areOrthogonalStarters_negStarter.areOrthogonalOneFactorizations, ?_, 0, 1, ?_⟩
  · rintro A (⟨g, rfl⟩ | ⟨g, rfl⟩) B (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · rw [hFF_zero g h]; exact Nat.zero_le 2
    · exact hFG_le g h
    · rw [sup_comm]; exact hFG_le h g
    · rw [copyCount_iso_congr (negStarter_factor_union_iso hS g h) .refl, hFF_zero (-g) (-h)]
      exact Nat.zero_le 2
  · have hcnt := hortonOrth_copyCount_of_mem_hortonM3Set hq8 hβM3 0 1
    dsimp only at hcnt
    rw [hcnt, sub_zero]
    simp only [one_mem_qrSet, ↓reduceIte]

/-- **Corollary 3.4** (`main.tex:368–370`): For every finite field `F` with `|F| ≡ 3 (mod 8)` and
`|F| ≡ 11 (mod 12)`, there exist orthogonal `1`-factorizations `Ffac` and `Gfac` of `K_{q+1}`
(`⊤ : SimpleGraph (Option F)`) such that `(A ⊔ B).copyCount (cycleGraph 4) ≤ 2` for all
`A, B ∈ Set.range Ffac ∪ Set.range Gfac`. -/
theorem exists_orthogonal_atMost_two_c4 {F : Type*} [Field F] [Fintype F]
    (hq8 : Fintype.card F % 8 = 3) (hq12 : Fintype.card F % 12 = 11) :
    ∃ (Ffac Gfac : F → SimpleGraph (Option F)),
      AreOrthogonalOneFactorizations (⊤ : SimpleGraph (Option F)) Ffac Gfac ∧
      ∀ A ∈ Set.range Ffac ∪ Set.range Gfac, ∀ B ∈ Set.range Ffac ∪ Set.range Gfac,
        (A ⊔ B).copyCount (cycleGraph 4) ≤ 2 := by
  by_cases h11 : Fintype.card F = 11
  · -- Case `|F| = 11`: transport the explicit `ZMod 11` witness along bijections.
    obtain ⟨F11, G11, horth11, hbd11⟩ := exists_orthogonal_atMost_two_c4_zmod11
    have hcardF : Fintype.card F = Fintype.card (ZMod 11) := by rw [h11]; decide
    have hcardOpt : Fintype.card (Option (ZMod 11)) = Fintype.card (Option F) := by
      simp [hcardF]
    let eI : F ≃ ZMod 11 := Fintype.equivOfCardEq hcardF
    let eV : Option (ZMod 11) ≃ Option F := Fintype.equivOfCardEq hcardOpt
    let eG : (⊤ : SimpleGraph (Option (ZMod 11))) ≃g (⊤ : SimpleGraph (Option F)) :=
      { toEquiv := eV
        map_rel_iff' := by intro a b; simp [eV.injective.eq_iff] }
    let Ffac : F → SimpleGraph (Option F) :=
      fun i ↦ (F11 (eI i)).map eG.toEquiv.toEmbedding
    let Gfac : F → SimpleGraph (Option F) :=
      fun j ↦ (G11 (eI j)).map eG.toEquiv.toEmbedding
    refine ⟨Ffac, Gfac, (horth11.congr eG).comp_equiv eI eI, ?_⟩
    have hmap_le : ∀ A₀ B₀ : SimpleGraph (Option (ZMod 11)),
        A₀ ∈ Set.range F11 ∪ Set.range G11 → B₀ ∈ Set.range F11 ∪ Set.range G11 →
        (A₀.map eG.toEquiv.toEmbedding ⊔ B₀.map eG.toEquiv.toEmbedding).copyCount
          (cycleGraph 4) ≤ 2 := by
      intro A₀ B₀ hA₀ hB₀
      let φ : (A₀ ⊔ B₀) ≃g (A₀.map eG.toEquiv.toEmbedding ⊔ B₀.map eG.toEquiv.toEmbedding) :=
        { toEquiv := eV
          map_rel_iff' := by
            intro a b; simp only [sup_adj, map_adj]; constructor
            · rintro (⟨u, v, huv, hua, hvb⟩ | ⟨u, v, huv, hua, hvb⟩)
              · exact Or.inl ((eV.injective hua) ▸ (eV.injective hvb) ▸ huv)
              · exact Or.inr ((eV.injective hua) ▸ (eV.injective hvb) ▸ huv)
            · rintro (hab | hab)
              · exact Or.inl ⟨a, b, hab, rfl, rfl⟩
              · exact Or.inr ⟨a, b, hab, rfl, rfl⟩ }
      rw [← copyCount_iso_congr φ .refl]
      exact hbd11 A₀ hA₀ B₀ hB₀
    rintro A (⟨g, rfl⟩ | ⟨g, rfl⟩) B (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact hmap_le (F11 (eI g)) (F11 (eI h)) (Or.inl ⟨eI g, rfl⟩) (Or.inl ⟨eI h, rfl⟩)
    · exact hmap_le (F11 (eI g)) (G11 (eI h)) (Or.inl ⟨eI g, rfl⟩) (Or.inr ⟨eI h, rfl⟩)
    · exact hmap_le (G11 (eI g)) (F11 (eI h)) (Or.inr ⟨eI g, rfl⟩) (Or.inl ⟨eI h, rfl⟩)
    · exact hmap_le (G11 (eI g)) (G11 (eI h)) (Or.inr ⟨eI g, rfl⟩) (Or.inr ⟨eI h, rfl⟩)
  · -- Case `|F| ≠ 11`, hence `59 ≤ |F|`.
    have h59 : 59 ≤ Fintype.card F :=
      (fifty_nine_le_card_iff_card_ne_eleven (by omega)).mpr h11
    obtain ⟨Ffac, Gfac, horth, hbd, _⟩ := exists_orthogonal_atMost_two_c4_attained hq8 hq12 h59
    exact ⟨Ffac, Gfac, horth, hbd⟩

end Corollary34

end Papers.arxiv_2108_01209
