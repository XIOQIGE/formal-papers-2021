module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Christandl, Omar Fawzi, Hoang Ta,
   Jeroen Zuiddam, "Larger Corner-Free Sets from Combinatorial Degenerations", arXiv:2111.08262,
   https://arxiv.org/abs/2111.08262, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.48. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08262.TableCornerThree

/-!
# Table 1, Part IIc: Corner Hypergraph Power `n = 3` Induced Matching Upper Bound

This module completes the `n = 3` row of Table 1 (`\label{tab:max_induced_matching}`, L573) of
Christandl, Fawzi, Ta, and Zuiddam (`arXiv:2111.08262v1`) by proving the upper bound
`Q_{\mathrm{IM}}(H_{\cor,\mathbb{F}_2}^{\boxtimes 3}) \le 32` via degree/matching-size
constraints and residual edge counting, yielding the exact value
`Q_{\mathrm{IM}}(H_{\cor,\mathbb{F}_2}^{\boxtimes 3}) = 32`.

## Main declarations

* `Papers.«arxiv-2111.08262».inducedMatchingNum_cornerHypergraph_ZMod2_strongPow_three_le`:
  `Q_{\mathrm{IM}}(H_{\cor,\mathbb{F}_2}^{\boxtimes 3}) \le 32`.
* `Papers.«arxiv-2111.08262».inducedMatchingNum_cornerHypergraph_ZMod2_strongPow_three`:
  exact Table 1 value `Q_{\mathrm{IM}}(H_{\cor,\mathbb{F}_2}^{\boxtimes 3}) = 32`.

## Source correspondence

* `larger-corner-free-sets-itcs-arxiv.tex`, Section 1.3 Table 1
  (`\label{tab:max_induced_matching}`, L573).

-/

public section

namespace Papers.arxiv_2111_08262

private def f3EquivFin8IM : (Fin 3 → ZMod 2) ≃ Fin 8 where
  toFun x := ⟨4 * (x 0).val + 2 * (x 1).val + (x 2).val, by
    have := ZMod.val_lt (x 0); have := ZMod.val_lt (x 1); have := ZMod.val_lt (x 2); omega⟩
  invFun i := ![((i.val / 4 : ℕ) : ZMod 2), ((i.val / 2 % 2 : ℕ) : ZMod 2),
    ((i.val % 2 : ℕ) : ZMod 2)]
  left_inv x := by
    have h : ∀ u : Fin 3 → ZMod 2,
        ![(((4 * (u 0).val + 2 * (u 1).val + (u 2).val) / 4 : ℕ) : ZMod 2),
          (((4 * (u 0).val + 2 * (u 1).val + (u 2).val) / 2 % 2 : ℕ) : ZMod 2),
          (((4 * (u 0).val + 2 * (u 1).val + (u 2).val) % 2 : ℕ) : ZMod 2)] = u := by decide
    exact h x
  right_inv i := by fin_cases i <;> decide

/-- Table 1: `Q_{\mathrm{IM}}(H_{\cor, \mathbb{F}_2}^{\boxtimes 3}) \le 32` (L573). -/
theorem inducedMatchingNum_cornerHypergraph_ZMod2_strongPow_three_le :
    inducedMatchingNum ((cornerHypergraph (ZMod 2)).strongPow 3).adjSupport ≤ 32 := by
  rw [inducedMatchingNum_cornerHypergraph_ZMod2_strongPow_eq]
  by_contra hlt; push Not at hlt
  have h33 : 33 ≤ inducedMatchingNum (cornerHypergraph (Fin 3 → ZMod 2)).adjSupport := by omega
  rw [le_inducedMatchingNum_cornerHypergraph_iff] at h33
  obtain ⟨x', y', q', hxy', hyq', hxq', hcond'⟩ := h33
  let x := fun α ↦ f3EquivFin8IM (x' α)
  let y := fun α ↦ f3EquivFin8IM (y' α)
  let q := fun α ↦ f3EquivFin8IM (q' α)
  obtain ⟨hxy, hyq, hxq, hcond⟩ := cornerMatching_lift f3EquivFin8IM x' y' q' hxy' hyq' hxq' hcond'
  let E : Finset (Fin 8 × Fin 8) := Finset.univ.image fun α ↦ (x α, q α)
  have hEcard : E.card = 33 := by
    rw [Finset.card_image_of_injective _ hxq, Finset.card_univ, Fintype.card_fin]
  have hEcomp : (Finset.univ \ E).card = 31 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, hEcard]
  let M (r : Fin 8) : Finset (Fin 33) := Finset.univ.filter fun α ↦ y α = r
  let offDiagIn (A : Finset (Fin 33)) : Finset (Fin 8 × Fin 8) :=
    A.offDiag.image fun p ↦ (x p.1, q p.2)
  have hoff_sub : ∀ r (A : Finset (Fin 33)), A ⊆ M r → offDiagIn A ⊆ Finset.univ \ E := by
    intro r A hA p hp
    obtain ⟨⟨α, β⟩, hmem, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_offDiag] at hmem
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hE ↦ ?_⟩
    obtain ⟨γ, _, hγ⟩ := Finset.mem_image.mp hE
    exact hmem.2.2 (hcond α β γ ⟨(congr_arg Prod.fst hγ).symm,
      (Finset.mem_filter.mp (hA hmem.1)).2.trans (Finset.mem_filter.mp (hA hmem.2.1)).2.symm,
      (congr_arg Prod.snd hγ).symm⟩).1
  have hoff_card : ∀ r (A : Finset (Fin 33)), A ⊆ M r →
      (offDiagIn A).card = A.card * (A.card - 1) := by
    intro r A hA
    have hinj : Set.InjOn (fun p : Fin 33 × Fin 33 ↦ (x p.1, q p.2)) (A.offDiag : Set _) := by
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      rw [Finset.mem_coe, Finset.mem_offDiag] at h1 h2
      have hf := congr_arg Prod.fst heq; have hs := congr_arg Prod.snd heq; dsimp only at hf hs
      exact Prod.ext
        (hxy (Prod.ext hf
          ((Finset.mem_filter.mp (hA h1.1)).2.trans (Finset.mem_filter.mp (hA h2.1)).2.symm)))
        (hyq (Prod.ext
          ((Finset.mem_filter.mp (hA h1.2.1)).2.trans
            (Finset.mem_filter.mp (hA h2.2.1)).2.symm) hs))
    rw [Finset.card_image_of_injOn hinj, Finset.offDiag_card]
    cases hc : A.card with | zero => simp | succ k => simp [Nat.mul_succ]
  have hM_le6 : ∀ r : Fin 8, (M r).card ≤ 6 := fun r ↦ by
    have hle31 : (M r).card * ((M r).card - 1) ≤ 31 :=
      (hoff_card r (M r) Finset.Subset.rfl) ▸
        (Finset.card_le_card (hoff_sub r (M r) Finset.Subset.rfl)).trans_eq hEcomp
    by_contra hgt; push Not at hgt
    have := Nat.mul_le_mul hgt (Nat.sub_le_sub_right hgt 1); omega
  have hsumM : ∑ r : Fin 8, (M r).card = 33 := by
    have hbi : (Finset.univ.biUnion M) = Finset.univ := by ext α; simp [M]
    have hc : (Finset.univ : Finset (Fin 33)).card = ∑ r, (M r).card := by
      rw [← hbi, Finset.card_biUnion]
      intro r₁ _ r₂ _ hne; exact Finset.disjoint_left.mpr fun α h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    simpa using hc.symm
  let FX (x₀ : Fin 8) : Finset (Fin 33) := Finset.univ.filter fun α ↦ x α = x₀
  have hdeg_match : ∀ x₀ r : Fin 8, (∃ α, x α = x₀ ∧ y α = r) →
      (FX x₀).card + (M r).card ≤ 9 := by
    rintro x₀ r ⟨α₀, hx₀, hr₀⟩
    let Qx := (FX x₀).image q
    let Qr := (M r).image q
    have hQx : Qx.card = (FX x₀).card := Finset.card_image_of_injOn fun a ha b hb hq ↦
      hxq (Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hq)
    have hQr : Qr.card = (M r).card := Finset.card_image_of_injOn fun a ha b hb hq ↦
      hyq (Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hq)
    have hinter : (Qx ∩ Qr).card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦ by
      obtain ⟨au, hau, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu).1
      obtain ⟨bu, hbu, hqbu⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu).2
      obtain ⟨av, hav, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).1
      obtain ⟨bv, hbv, hqbv⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).2
      have hc1 := hcond α₀ bu au ⟨hx₀.trans (Finset.mem_filter.mp hau).2.symm,
        hr₀.trans (Finset.mem_filter.mp hbu).2.symm, hqbu⟩
      have hc2 := hcond α₀ bv av ⟨hx₀.trans (Finset.mem_filter.mp hav).2.symm,
        hr₀.trans (Finset.mem_filter.mp hbv).2.symm, hqbv⟩
      exact (congr_arg q (hc1.1.trans hc1.2).symm).trans (congr_arg q (hc2.1.trans hc2.2))
    have hunion : (Qx ∪ Qr).card ≤ 8 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 8)
    have hsum := Finset.card_union_add_card_inter Qx Qr
    rw [hQx, hQr] at hsum; omega
  have hdX_le5 : ∀ x₀ : Fin 8, (FX x₀).card ≤ 5 := fun x₀ ↦ by
    let Rx := (FX x₀).image y
    have hRx : Rx.card = (FX x₀).card := Finset.card_image_of_injOn fun a ha b hb hy ↦
      hxy (Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hy)
    have hle8 : (FX x₀).card ≤ 8 := hRx ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin 8)
    have hsplit : 33 = ∑ r ∈ Rx, (M r).card + ∑ r ∈ Finset.univ \ Rx, (M r).card :=
      calc 33 = ∑ r : Fin 8, (M r).card := hsumM.symm
        _ = ∑ r ∈ Finset.univ \ Rx, (M r).card + ∑ r ∈ Rx, (M r).card :=
          (Finset.sum_sdiff (Finset.subset_univ Rx)).symm
        _ = ∑ r ∈ Rx, (M r).card + ∑ r ∈ Finset.univ \ Rx, (M r).card := add_comm _ _
    have hs1 : ∑ r ∈ Rx, (M r).card ≤ (FX x₀).card * (9 - (FX x₀).card) := by
      have hle : ∀ r ∈ Rx, (M r).card ≤ 9 - (FX x₀).card := fun r hr ↦ by
        obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hr
        have := hdeg_match x₀ (y α) ⟨α, (Finset.mem_filter.mp hα).2, rfl⟩; omega
      exact (Finset.sum_le_sum hle).trans_eq (by rw [Finset.sum_const, smul_eq_mul, hRx])
    have hs2 : ∑ r ∈ Finset.univ \ Rx, (M r).card ≤ (8 - (FX x₀).card) * 6 := by
      have hc : (Finset.univ \ Rx).card = 8 - (FX x₀).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hRx]
      exact (Finset.sum_le_sum fun r _ ↦ hM_le6 r).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul, hc])
    have hbound : 33 ≤ (FX x₀).card * (9 - (FX x₀).card) + (8 - (FX x₀).card) * 6 := by omega
    by_contra hgt; push Not at hgt
    rcases (by omega : (FX x₀).card = 6 ∨ (FX x₀).card = 7 ∨ (FX x₀).card = 8) with h | h | h <;>
      simp [h] at hbound
  have hex_r0 : ∃ r₀ : Fin 8, (M r₀).card = 5 := by
    have hex5 : ∃ r₀ : Fin 8, 5 ≤ (M r₀).card := by
      by_contra hall; push Not at hall
      have h32 : ∑ r : Fin 8, (M r).card ≤ 32 :=
        (Finset.sum_le_sum fun r _ ↦ show (M r).card ≤ 4 by have := hall r; omega).trans_eq
          (by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin])
      omega
    obtain ⟨r₀, hr₀⟩ := hex5
    have hne6 : (M r₀).card ≠ 6 := fun h6 ↦ by
      let X₀ := (M r₀).image x
      have hX₀ : X₀.card = 6 := (Finset.card_image_of_injOn fun a ha b hb hx ↦
        hxy (Prod.ext hx ((Finset.mem_filter.mp ha).2.trans
          (Finset.mem_filter.mp hb).2.symm))).trans h6
      have hsumX : ∑ x₀ : Fin 8, (FX x₀).card = 33 := by
        have hbi : (Finset.univ.biUnion FX) = Finset.univ := by ext α; simp [FX]
        have hc : (Finset.univ : Finset (Fin 33)).card = ∑ x₀, (FX x₀).card := by
          rw [← hbi, Finset.card_biUnion]
          intro a _ b _ hne; exact Finset.disjoint_left.mpr fun α h1 h2 ↦
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        simpa using hc.symm
      have hsplitX : 33 = ∑ x₀ ∈ X₀, (FX x₀).card + ∑ x₀ ∈ Finset.univ \ X₀, (FX x₀).card :=
        calc 33 = ∑ x₀ : Fin 8, (FX x₀).card := hsumX.symm
          _ = ∑ x₀ ∈ Finset.univ \ X₀, (FX x₀).card + ∑ x₀ ∈ X₀, (FX x₀).card :=
            (Finset.sum_sdiff (Finset.subset_univ X₀)).symm
          _ = ∑ x₀ ∈ X₀, (FX x₀).card + ∑ x₀ ∈ Finset.univ \ X₀, (FX x₀).card := add_comm _ _
      have h1 : ∑ x₀ ∈ X₀, (FX x₀).card ≤ 6 * 3 := by
        have hle3 : ∀ x₀ ∈ X₀, (FX x₀).card ≤ 3 := fun x₀ hx₀ ↦ by
          obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hx₀
          have := hdeg_match (x α) r₀ ⟨α, rfl, (Finset.mem_filter.mp hα).2⟩; omega
        exact (Finset.sum_le_sum hle3).trans_eq (by rw [Finset.sum_const, smul_eq_mul, hX₀])
      have h2 : ∑ x₀ ∈ Finset.univ \ X₀, (FX x₀).card ≤ 2 * 5 := by
        have hc : (Finset.univ \ X₀).card = 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, hX₀]
        exact (Finset.sum_le_sum fun x₀ _ ↦ hdX_le5 x₀).trans_eq
          (by rw [Finset.sum_const, smul_eq_mul, hc])
      omega
    have := hM_le6 r₀; exact ⟨r₀, by omega⟩
  obtain ⟨r₀, hr₀⟩ := hex_r0
  let X₀ := (M r₀).image x
  let Q₀ := (M r₀).image q
  have hX₀ : X₀.card = 5 := (Finset.card_image_of_injOn fun a ha b hb hx ↦
    hxy (Prod.ext hx ((Finset.mem_filter.mp ha).2.trans
      (Finset.mem_filter.mp hb).2.symm))).trans hr₀
  have hQ₀ : Q₀.card = 5 := (Finset.card_image_of_injOn fun a ha b hb hq ↦
    hyq (Prod.ext ((Finset.mem_filter.mp ha).2.trans
      (Finset.mem_filter.mp hb).2.symm) hq)).trans hr₀
  let X₀' := Finset.univ \ X₀
  let Q₀' := Finset.univ \ Q₀
  have hX₀' : X₀'.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hX₀]
  have hQ₀' : Q₀'.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hQ₀]
  let rem : Finset (Fin 33) := Finset.univ.filter fun α ↦ y α ≠ r₀
  have hrem_card : rem.card = 28 := by
    have hdisj : Disjoint rem (M r₀) := Finset.disjoint_left.mpr fun α h1 h2 ↦
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : rem ∪ M r₀ = Finset.univ := by
      ext α; simp only [rem, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; exact ne_or_eq (y α) r₀
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hr₀] at hc; omega
  let A : Finset (Fin 33) := rem.filter fun α ↦ x α ∈ X₀
  let BC : Finset (Fin 33) := rem.filter fun α ↦ x α ∉ X₀
  have hA_plus_BC : A.card + BC.card = 28 := by
    have hdisjA : Disjoint A BC := Finset.disjoint_left.mpr fun α h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunionA : A ∪ BC = rem := by
      ext α; simp only [A, BC, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ by by_cases hx : x α ∈ X₀ <;> simp [h, hx]⟩
    rw [← Finset.card_union_of_disjoint hdisjA, hunionA, hrem_card]
  have hBC_le : BC.card ≤ 15 := by
    have hbi : BC ⊆ X₀'.biUnion FX := fun α hα ↦ Finset.mem_biUnion.mpr
      ⟨x α, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hα).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    exact (Finset.card_le_card hbi).trans (Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun x₀ _ ↦ hdX_le5 x₀).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul, hX₀'])))
  have hA_ge : 13 ≤ A.card := by omega
  have hA_Q : ∀ α ∈ A, q α ∈ Q₀' := fun α hα ↦ by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hqQ ↦ ?_⟩
    obtain ⟨β, hβ, hxβ⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hα).2
    obtain ⟨γ, hγ, hqγ⟩ := Finset.mem_image.mp hqQ
    have hyeq := (hcond β γ α ⟨hxβ,
      (Finset.mem_filter.mp hβ).2.trans (Finset.mem_filter.mp hγ).2.symm, hqγ⟩).2
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).2
      (hyeq ▸ (Finset.mem_filter.mp hγ).2)
  let E₁ : Finset (Fin 8 × Fin 8) := A.image fun α ↦ (x α, q α)
  have hE₁_card : E₁.card = A.card := Finset.card_image_of_injective _ hxq
  have hE₁_sub : E₁ ⊆ X₀ ×ˢ Q₀' := fun p hp ↦ by
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hα).2, hA_Q α hα⟩
  have hcomp_le : ((X₀ ×ˢ Q₀') \ E₁).card ≤ 2 := by
    rw [Finset.card_sdiff_of_subset hE₁_sub, Finset.card_product, hX₀, hQ₀', hE₁_card]; omega
  let A_r (r : Fin 8) : Finset (Fin 33) := (M r).filter fun α ↦ x α ∈ X₀
  have hAr_sub : ∀ r ≠ r₀, A_r r ⊆ M r := fun r _ ↦ Finset.filter_subset _ _
  have hoff_sub₁ : ∀ r ≠ r₀, offDiagIn (A_r r) ⊆ (X₀ ×ˢ Q₀') \ E₁ := by
    intro r hr p hp
    obtain ⟨⟨α, β⟩, hmem, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_offDiag] at hmem
    have hαA : α ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hr ((Finset.mem_filter.mp
        (Finset.mem_filter.mp hmem.1).1).2.symm.trans h)⟩, (Finset.mem_filter.mp hmem.1).2⟩
    have hβA : β ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hr ((Finset.mem_filter.mp
        (Finset.mem_filter.mp hmem.2.1).1).2.symm.trans h)⟩, (Finset.mem_filter.mp hmem.2.1).2⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_filter.mp hαA).2, hA_Q β hβA⟩, fun hE1 ↦ ?_⟩
    exact (Finset.mem_sdiff.mp (hoff_sub r (A_r r) (hAr_sub r hr)
      (Finset.mem_image.mpr ⟨(α, β), Finset.mem_offDiag.mpr hmem, rfl⟩))).2 (by
        obtain ⟨γ, _, hγ⟩ := Finset.mem_image.mp hE1
        exact Finset.mem_image.mpr ⟨γ, Finset.mem_univ _, hγ⟩)
  have hAr_le2 : ∀ r ≠ r₀, (A_r r).card ≤ 2 := fun r hr ↦ by
    have hle2 : (A_r r).card * ((A_r r).card - 1) ≤ 2 :=
      (hoff_card r (A_r r) (hAr_sub r hr)) ▸
        (Finset.card_le_card (hoff_sub₁ r hr)).trans hcomp_le
    by_contra hgt; push Not at hgt
    have := Nat.mul_le_mul hgt (Nat.sub_le_sub_right hgt 1); omega
  let T2 : Finset (Fin 8) := (Finset.univ.erase r₀).filter fun r ↦ (A_r r).card = 2
  have hT2_le1 : T2.card ≤ 1 := by
    by_contra hgt; push Not at hgt
    obtain ⟨r₁, hr₁, r₂, hr₂, hrne⟩ := Finset.one_lt_card.mp hgt
    have hr1_ne : r₁ ≠ r₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hr₁).1).1
    have hr2_ne : r₂ ≠ r₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hr₂).1).1
    have hc1 : (A_r r₁).card = 2 := (Finset.mem_filter.mp hr₁).2
    have hc2 : (A_r r₂).card = 2 := (Finset.mem_filter.mp hr₂).2
    have hcard_off1 : (offDiagIn (A_r r₁)).card = 2 := by
      rw [hoff_card r₁ (A_r r₁) (hAr_sub r₁ hr1_ne), hc1]
    have hcard_off2 : (offDiagIn (A_r r₂)).card = 2 := by
      rw [hoff_card r₂ (A_r r₂) (hAr_sub r₂ hr2_ne), hc2]
    have heq_off : offDiagIn (A_r r₁) = offDiagIn (A_r r₂) :=
      (Finset.eq_of_subset_of_card_le (hoff_sub₁ r₁ hr1_ne) (by omega)).trans
      (Finset.eq_of_subset_of_card_le (hoff_sub₁ r₂ hr2_ne) (by omega)).symm
    obtain ⟨α₁, hα₁, γ₁, hγ₁, hαγ₁⟩ := Finset.one_lt_card.mp (by omega : 1 < (A_r r₁).card)
    have hp1 : (x α₁, q γ₁) ∈ offDiagIn (A_r r₁) := Finset.mem_image.mpr
      ⟨(α₁, γ₁), Finset.mem_offDiag.mpr ⟨hα₁, hγ₁, hαγ₁⟩, rfl⟩
    obtain ⟨⟨α₂, _⟩, hm1, heq_x⟩ := Finset.mem_image.mp (heq_off ▸ hp1)
    have hα₂ : α₂ ∈ A_r r₂ := (Finset.mem_offDiag.mp hm1).1
    have hp2 : (x γ₁, q α₁) ∈ offDiagIn (A_r r₁) := Finset.mem_image.mpr
      ⟨(γ₁, α₁), Finset.mem_offDiag.mpr ⟨hγ₁, hα₁, hαγ₁.symm⟩, rfl⟩
    obtain ⟨⟨_, β₂⟩, hm2, heq_q⟩ := Finset.mem_image.mp (heq_off ▸ hp2)
    have hβ₂ : β₂ ∈ A_r r₂ := (Finset.mem_offDiag.mp hm2).2.1
    have hfst : x α₂ = x α₁ := congr_arg Prod.fst heq_x
    have hsnd : q β₂ = q α₁ := congr_arg Prod.snd heq_q
    by_cases hαβ₂ : α₂ = β₂
    · have h12 : α₁ = α₂ := hxq (Prod.ext hfst.symm (hαβ₂ ▸ hsnd.symm))
      exact hrne ((Finset.mem_filter.mp (Finset.mem_filter.mp hα₁).1).2.symm.trans
        (h12 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hα₂).1).2))
    · have hbad : (x α₁, q α₁) ∈ offDiagIn (A_r r₂) := Finset.mem_image.mpr ⟨(α₂, β₂),
        Finset.mem_offDiag.mpr ⟨hα₂, hβ₂, hαβ₂⟩, Prod.ext hfst hsnd⟩
      have hα₁A : α₁ ∈ A := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hr1_ne
          ((Finset.mem_filter.mp (Finset.mem_filter.mp hα₁).1).2.symm.trans h)⟩,
          (Finset.mem_filter.mp hα₁).2⟩
      exact (Finset.mem_sdiff.mp (hoff_sub₁ r₂ hr2_ne hbad)).2
        (Finset.mem_image.mpr ⟨α₁, hα₁A, rfl⟩)
  have hA_sum : A.card = ∑ r ∈ Finset.univ.erase r₀, (A_r r).card := by
    have hbi : (Finset.univ.erase r₀).biUnion A_r = A := by
      ext α; simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true, A_r, A,
        rem, M, Finset.mem_filter, true_and]
      exact ⟨fun ⟨r, hr, hy, hx⟩ ↦ ⟨fun h ↦ hr (hy.symm.trans h), hx⟩,
        fun ⟨hy, hx⟩ ↦ ⟨y α, hy, rfl, hx⟩⟩
    rw [← hbi, Finset.card_biUnion]
    intro r₁ _ r₂ _ hne; exact Finset.disjoint_left.mpr fun α h1 h2 ↦
      hne ((Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2)
  have hA_le8 : A.card ≤ 8 := by
    rw [hA_sum]
    have hbound : ∑ r ∈ Finset.univ.erase r₀, (A_r r).card ≤
        ∑ r ∈ Finset.univ.erase r₀, (1 + if r ∈ T2 then 1 else 0) := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hne := (Finset.mem_erase.mp hr).1
      have h2 := hAr_le2 r hne
      by_cases hmem : r ∈ T2
      · simp [hmem, h2]
      · have hne2 : (A_r r).card ≠ 2 := fun h ↦ hmem (Finset.mem_filter.mpr ⟨hr, h⟩)
        simp only [hmem, ↓reduceIte, add_zero]; omega
    have hT2_sub : T2 ⊆ Finset.univ.erase r₀ := Finset.filter_subset _ _
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hT2_sub] at hbound
    omega
  omega

/-- Table 1: `Q_{\mathrm{IM}}(H_{\cor, \mathbb{F}_2}^{\boxtimes 3}) = 32` (L573). -/
theorem inducedMatchingNum_cornerHypergraph_ZMod2_strongPow_three :
    inducedMatchingNum ((cornerHypergraph (ZMod 2)).strongPow 3).adjSupport = 32 :=
  le_antisymm inducedMatchingNum_cornerHypergraph_ZMod2_strongPow_three_le
    thirty_two_le_inducedMatchingNum_cornerHypergraph_ZMod2_strongPow_three

end Papers.arxiv_2111_08262
