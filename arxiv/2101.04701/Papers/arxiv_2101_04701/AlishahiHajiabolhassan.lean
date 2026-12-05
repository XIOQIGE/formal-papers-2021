module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani, Meysam Alishahi,
   "Frequency-Constrained Edge Coloring of Hypergraphs", arXiv:2101.04701v2,
   https://arxiv.org/abs/2101.04701. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04701.KneserChromaticBridge

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Prime.Basic

/-!
# The Alishahi–Hajiabolhassan Alternation-Number Chromatic Lower Bound

This module proves **Theorem 1 (``)** of Shaebani and Alishahi,
*Frequency-Constrained Edge Coloring of Hypergraphs* (`arXiv:2101.04701v2`): for every integer
`r ≥ 2`, every hypergraph `H` with finite vertex set (`V(H).Finite`) and nonempty hyperedges
(`H.HasNonemptyEdges`) satisfies `⌈(H.order - altNum r H) / (r - 1)⌉ ≤ χ(KG^r(H))`.

The proof proceeds by strong induction on `r`: prime `r = p` uses
`chromaticNum_kneserHypergraph_ge_of_prime`, while composite `r = p * q` reduces to the prime case
at `p` on `monoUnionHypergraph H q t c` and the inductive hypothesis at `q` on the `ℤ_p`-blocks
of an optimal alternating subsequence, lifted back to `ZpVec (p * q) n` via `combineZpZqVec`.

## Main declarations

- `chromaticNum_kneserHypergraph_ge`: **Theorem 1 (``)** for all integers `r ≥ 2`,
  `V(H).Finite`, and `H.HasNonemptyEdges`.

## Source correspondence

- Section 2 (`Frequency.tex`, lines 158–161):
  - Theorem 1 (``): `chromaticNum_kneserHypergraph_ge`.

## Formalization notes

- Theorem 1 (``, `Frequency.tex`, lines 105, 158–161) follows the paper's standing
  conventions that `H` has a finite vertex set (`V(H).Finite`) and nonempty hyperedges
  (`H.HasNonemptyEdges`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2101_04701

open Hypergraph

section AlishahiHajiabolhassanTheorem

private lemma two_dvd_cases_or_prime_mul {r : ℕ} (hr : 2 ≤ r) :
    Nat.Prime r ∨ ∃ p q : ℕ, Nat.Prime p ∧ 2 ≤ q ∧ q < r ∧ r = p * q := by
  by_cases hp : Nat.Prime r
  · exact Or.inl hp
  · right
    let p := r.minFac
    have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
    obtain ⟨q, hq_eq⟩ := Nat.minFac_dvd r
    have hq_ne1 : q ≠ 1 := fun h1 ↦ hp (by rw [hq_eq, h1, mul_one]; exact hp_prime)
    have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq_eq; omega
    have hq_two : 2 ≤ q := by omega
    have hq_lt : q < r := by
      calc
        q = 1 * q := (one_mul q).symm
        _ < p * q := Nat.mul_lt_mul_of_pos_right hp_prime.one_lt hq_pos
        _ = r := hq_eq.symm
    exact ⟨p, q, hp_prime, hq_two, hq_lt, hq_eq⟩

private lemma sub_mul_le_altNum_of_induce_chromaticNum {V : Type*} {q t : ℕ} (hq : 2 ≤ q)
    {H : Hypergraph V} (hV : V(H).Finite) (hne : H.HasNonemptyEdges)
    (hIH : ∀ H' : Hypergraph V, V(H').Finite → H'.HasNonemptyEdges →
      (((H'.order - altNum q H') + (q - 1) - 1) / (q - 1) : ℕ∞) ≤
        (H'.kneserHypergraph q).chromaticNumber)
    {W : Set V} (hWV : W ⊆ V(H))
    (hchr : ((H.induce W).kneserHypergraph q).chromaticNumber ≤ (t : ℕ∞)) :
    W.ncard ≤ altNum q (H.induce W) + (q - 1) * t := by
  have hV' : V(H.induce W).Finite := hV.subset Set.inter_subset_left
  have hne' : (H.induce W).HasNonemptyEdges := fun e he ↦
    (hasNonemptyEdges_def H).mp hne e (mem_induce_edgeSet_iff.mp he).1
  have hbound := (hIH (H.induce W) hV' hne').trans hchr
  have hVeq : V(H.induce W) = W := by
    rw [induce_vertexSet]
    exact Set.inter_eq_right.mpr hWV
  have hord : (H.induce W).order = W.ncard := by rw [order_def, hVeq]
  rw [hord] at hbound
  have hdiv_le : ((W.ncard - altNum q (H.induce W)) + (q - 1) - 1) / (q - 1) ≤ t := by
    exact_mod_cast hbound
  have hq1 : 1 ≤ q - 1 := by omega
  have hlt : W.ncard - altNum q (H.induce W) + (q - 1) - 1 < (q - 1) * (t + 1) := by
    have hdiv_lt : (W.ncard - altNum q (H.induce W) + (q - 1) - 1) / (q - 1) < t + 1 := by omega
    calc
      W.ncard - altNum q (H.induce W) + (q - 1) - 1 <
          (q - 1) * ((W.ncard - altNum q (H.induce W) + (q - 1) - 1) / (q - 1) + 1) :=
        Nat.lt_mul_div_succ _ hq1
      _ ≤ (q - 1) * (t + 1) := Nat.mul_le_mul_left (q - 1) hdiv_lt
  rw [Nat.mul_succ] at hlt
  omega

private lemma exists_supported_zpVec_of_altNum {V : Type*} {q n : ℕ}
    {H : Hypergraph V} (hne : H.HasNonemptyEdges) {σ : Fin n → V}
    (hinj : Function.Injective σ) (hrange : Set.range σ ⊆ V(H))
    {I : Finset (Fin n)} (hV_fin : V(H).Finite) :
    ∃ Y : ZpVec q n,
      (∀ j : Fin n, Y j ≠ 0 → j ∈ I) ∧
      (∀ δ : Multiplicative (ZMod q), E(H.induce (σ '' ZpVec.levelSet Y δ)) = ∅) ∧
      altNum q (H.induce (σ '' (I : Set (Fin n)))) ≤ ZpVec.alt Y := by
  classical
  let W : Set V := σ '' (I : Set (Fin n))
  let H_W : Hypergraph V := H.induce W
  have hV_W : V(H_W).Finite := hV_fin.subset Set.inter_subset_left
  have hne_W : H_W.HasNonemptyEdges := fun e he ↦
    (hasNonemptyEdges_def H).mp hne e (mem_induce_edgeSet_iff.mp he).1
  have hV_W_eq : V(H_W) = W := by
    rw [induce_vertexSet]
    exact Set.inter_eq_right.mpr (fun _ ⟨j, _, hj⟩ ↦ hj ▸ hrange ⟨j, rfl⟩)
  have hord_W : H_W.order = I.card := by
    rw [order_def, hV_W_eq, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  let eI : Fin H_W.order ≃o I := I.orderIsoOfFin hord_W.symm
  let τ : Fin H_W.order → V := fun k ↦ σ (eI k).1
  have hτ_inj : Function.Injective τ := fun k₁ k₂ heq ↦
    eI.injective (Subtype.ext (hinj heq))
  have hτ_range : Set.range τ ⊆ V(H_W) := by
    rintro _ ⟨k, rfl⟩
    rw [hV_W_eq]
    exact ⟨(eI k).1, (eI k).2, rfl⟩
  obtain ⟨Y₀, hY₀_empty, hY₀_alt⟩ := exists_alt_eq_altNumAt q hne_W τ
  have hle_alt : altNum q H_W ≤ ZpVec.alt Y₀ :=
    (altNum_le_altNumAt q hτ_inj hτ_range).trans hY₀_alt.symm.le
  let Y : ZpVec q n := fun j ↦
    if hj : j ∈ I then Y₀ (eI.symm ⟨j, hj⟩) else 0
  have hY_supp : ∀ j : Fin n, Y j ≠ 0 → j ∈ I := by
    intro j hj
    dsimp only [Y] at hj
    split_ifs at hj with hjI
    · exact hjI
    · exact (hj rfl).elim
  have hY_level : ∀ δ : Multiplicative (ZMod q),
      σ '' ZpVec.levelSet Y δ = τ '' ZpVec.levelSet Y₀ δ := by
    intro δ
    ext v
    simp only [Set.mem_image, ZpVec.mem_levelSet]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hjI : j ∈ I := hY_supp j (hj ▸ WithZero.coe_ne_zero)
      dsimp only [Y] at hj
      rw [dite_eq_left_of_eq_true (eq_true hjI)] at hj
      refine ⟨eI.symm ⟨j, hjI⟩, hj, ?_⟩
      dsimp only [τ]
      rw [eI.apply_symm_apply]
    · rintro ⟨k, hk, rfl⟩
      refine ⟨(eI k).1, ?_, rfl⟩
      dsimp only [Y]
      rw [dite_eq_left_of_eq_true (eq_true (eI k).2), eI.symm_apply_apply]
      exact hk
  have hY_empty : ∀ δ : Multiplicative (ZMod q), E(H.induce (σ '' ZpVec.levelSet Y δ)) = ∅ := by
    intro δ
    rw [hY_level δ, Set.eq_empty_iff_forall_notMem]
    intro e he
    rw [mem_induce_edgeSet_iff] at he
    have he_W : e ∈ E(H_W) := by
      refine mem_induce_edgeSet_iff.mpr ⟨he.1, fun x hx ↦ ?_⟩
      obtain ⟨k, _, rfl⟩ := he.2 hx
      exact ⟨(eI k).1, (eI k).2, rfl⟩
    have he_ind : e ∈ E(H_W.induce (τ '' ZpVec.levelSet Y₀ δ)) :=
      mem_induce_edgeSet_iff.mpr ⟨he_W, he.2⟩
    rw [hY₀_empty δ] at he_ind
    exact he_ind
  have hY_alt : ZpVec.alt Y₀ ≤ ZpVec.alt Y := by
    obtain ⟨idx₀, hidx₀⟩ := ZpVec.exists_isAlternatingSubseq_alt Y₀
    let idx : Fin (ZpVec.alt Y₀) → Fin n := fun k ↦ (eI (idx₀ k)).1
    refine ZpVec.le_alt_of_isAlternatingSubseq (idx := idx) ⟨?_, ?_, ?_⟩
    · intro a b hab
      exact eI.strictMono (hidx₀.1 hab)
    · intro k
      dsimp only [idx, Y]
      rw [dite_eq_left_of_eq_true (eq_true (eI (idx₀ k)).2), eI.symm_apply_apply]
      exact hidx₀.2.1 k
    · intro k hk
      dsimp only [idx, Y]
      rw [dite_eq_left_of_eq_true (eq_true (eI (idx₀ k)).2),
        dite_eq_left_of_eq_true (eq_true (eI (idx₀ ⟨k.1 + 1, hk⟩)).2),
        eI.symm_apply_apply, eI.symm_apply_apply]
      exact hidx₀.2.2 k hk
  exact ⟨Y, hY_supp, hY_empty, hle_alt.trans hY_alt⟩

/-- **Alishahi–Hajiabolhassan alternation-number lower bound.**
For every integer `r ≥ 2` and every hypergraph `H` with finite vertex set (`V(H).Finite`) and
nonempty hyperedges (`H.HasNonemptyEdges`),
`⌈(H.order - altNum r H) / (r - 1)⌉ ≤ χ(KG^r(H))`. -/
theorem chromaticNum_kneserHypergraph_ge {V : Type*} :
    ∀ (r : ℕ), 2 ≤ r → ∀ (H : Hypergraph V), V(H).Finite → H.HasNonemptyEdges →
      (((H.order - altNum r H) + (r - 1) - 1) / (r - 1) : ℕ∞) ≤
        (H.kneserHypergraph r).chromaticNumber
  | r, hr, H, hV, hne => by
    classical
    rcases two_dvd_cases_or_prime_mul hr with hp | ⟨p, q, hp, hq, hq_lt, hr_eq⟩
    · exact chromaticNum_kneserHypergraph_ge_of_prime hp hV hne
    · have hIH : ∀ H' : Hypergraph V, V(H').Finite → H'.HasNonemptyEdges →
          (((H'.order - altNum q H') + (q - 1) - 1) / (q - 1) : ℕ∞) ≤
            (H'.kneserHypergraph q).chromaticNumber :=
        fun H' hV' hne' ↦ chromaticNum_kneserHypergraph_ge q hq H' hV' hne'
      subst hr_eq
      rcases eq_or_ne (H.kneserHypergraph (p * q)).chromaticNumber ⊤ with htop | hntop
      · rw [htop]
        exact le_top
      · obtain ⟨t, ht_eq⟩ := ENat.ne_top_iff_exists.mp hntop
        have hcol : (H.kneserHypergraph (p * q)).Colorable t :=
          Hypergraph.chromaticNumber_le_iff_colorable.mp ht_eq.ge
        obtain ⟨c, hc⟩ := Hypergraph.colorable_iff.mp hcol
        let F := monoUnionHypergraph H q t c
        have hFV : V(F).Finite := hV
        have hFne : F.HasNonemptyEdges :=
          monoUnionHypergraph_hasNonemptyEdges H (by omega) hne c
        have hF_chr_le : (F.kneserHypergraph p).chromaticNumber ≤ (t : ℕ∞) :=
          chromaticNum_monoUnion_le hne hp.two_le fun M hM ↦
            let ⟨u, hu, v, hv, huv⟩ := hc M hM; ⟨u, v, hu, hv, huv⟩
        have hF_ge := chromaticNum_kneserHypergraph_ge_of_prime hp hFV hFne
        have hF_ord : F.order = H.order := by
          rw [order_def, order_def]
          exact congrArg Set.ncard (monoUnionHypergraph_vertexSet H q t c)
        have hF_le_t : (((H.order - altNum p F) + (p - 1) - 1) / (p - 1) : ℕ∞) ≤ (t : ℕ∞) := by
          rw [← hF_ord]
          exact hF_ge.trans hF_chr_le
        have hF_diff : H.order - altNum p F ≤ (p - 1) * t := by
          have hdiv_le : ((H.order - altNum p F) + (p - 1) - 1) / (p - 1) ≤ t := by
            exact_mod_cast hF_le_t
          have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
          have hlt : H.order - altNum p F + (p - 1) - 1 < (p - 1) * (t + 1) := by
            have hdiv_lt : (H.order - altNum p F + (p - 1) - 1) / (p - 1) < t + 1 := by omega
            calc
              H.order - altNum p F + (p - 1) - 1 <
                  (p - 1) * ((H.order - altNum p F + (p - 1) - 1) / (p - 1) + 1) :=
                Nat.lt_mul_div_succ _ hp1
              _ ≤ (p - 1) * (t + 1) := Nat.mul_le_mul_left (p - 1) hdiv_lt
          rw [Nat.mul_succ] at hlt
          omega
        obtain ⟨σ, hσ⟩ := exists_bijection_altNumAt_eq_altNum (p * q) hV
        have hσ_inj : Function.Injective (Subtype.val ∘ σ) :=
          Subtype.val_injective.comp σ.injective
        have hσ_range : Set.range (Subtype.val ∘ σ) ⊆ V(H) := fun _ ⟨i, hi⟩ ↦ hi ▸ (σ i).2
        have hσ_range_F : Set.range (Subtype.val ∘ σ) ⊆ V(F) := by
          have hVeq : V(F) = V(H) := monoUnionHypergraph_vertexSet H q t c
          rw [hVeq]
          exact hσ_range
        let σF : Fin F.order → V := Subtype.val ∘ σ
        obtain ⟨X, hX_empty, hX_alt⟩ := exists_alt_eq_altNumAt p hFne σF
        have haltF_le_X : altNum p F ≤ ZpVec.alt X := by
          have h1 : altNum p F ≤ altNumAt p F σF := altNum_le_altNumAt p hσ_inj hσ_range_F
          exact h1.trans hX_alt.symm.le
        obtain ⟨idx, hidx⟩ := ZpVec.exists_isAlternatingSubseq_alt X
        let _ : NeZero p := ⟨hp.ne_zero⟩
        let _ : NeZero q := ⟨by omega⟩
        let _ : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero (by omega)⟩
        let Iε : Multiplicative (ZMod p) → Finset (Fin H.order) := fun ε ↦
          (Finset.univ.image idx).filter fun j ↦
            X j = (ε : WithZero (Multiplicative (ZMod p)))
        have hI_card_sum : ∑ ε : Multiplicative (ZMod p), (Iε ε).card = ZpVec.alt X := by
          have hdisj :
              Set.PairwiseDisjoint (Finset.univ : Finset (Multiplicative (ZMod p))) Iε := by
            intro ε₁ _ ε₂ _ hne_ε
            change Disjoint (Iε ε₁) (Iε ε₂)
            rw [Finset.disjoint_left]
            intro j hj₁ hj₂
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            exact hne_ε (WithZero.coe_inj.mp (h1.symm.trans h2))
          have hunion : Finset.univ.biUnion Iε = Finset.univ.image idx := by
            ext j
            constructor
            · intro hj
              rw [Finset.mem_biUnion] at hj
              obtain ⟨ε, -, hjε⟩ := hj
              exact (Finset.mem_filter.mp hjε).1
            · intro hj
              obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hj
              have hnz := hidx.2.1 k
              exact Finset.mem_biUnion.mpr ⟨WithZero.unzero hnz, Finset.mem_univ _,
                Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩,
                  (WithZero.coe_unzero hnz).symm⟩⟩
          calc
            ∑ ε : Multiplicative (ZMod p), (Iε ε).card = (Finset.univ.biUnion Iε).card :=
              (Finset.card_biUnion hdisj).symm
            _ = (Finset.univ.image idx).card := congrArg Finset.card hunion
            _ = ZpVec.alt X := by
              rw [Finset.card_image_of_injective _ hidx.1.injective, Finset.card_fin]
        have hI_empty_F : ∀ ε : Multiplicative (ZMod p),
            E(F.induce (σF '' (Iε ε : Set (Fin H.order)))) = ∅ := by
          intro ε
          rw [Set.eq_empty_iff_forall_notMem]
          intro S hS
          rw [mem_induce_edgeSet_iff] at hS
          have hsub : (Iε ε : Set (Fin H.order)) ⊆ ZpVec.levelSet X ε := fun j hj ↦
            (Finset.mem_filter.mp hj).2
          have hS' : S ∈ E(F.induce (σF '' ZpVec.levelSet X ε)) :=
            mem_induce_edgeSet_iff.mpr ⟨hS.1, hS.2.trans (Set.image_mono hsub)⟩
          rw [hX_empty ε] at hS'
          exact hS'
        have hI_bound : ∀ ε : Multiplicative (ZMod p),
            (Iε ε).card ≤ altNum q (H.induce (σF '' (Iε ε : Set (Fin H.order)))) + (q - 1) * t := by
          intro ε
          have hW_sub : σF '' (Iε ε : Set (Fin H.order)) ⊆ V(H) := by
            rintro _ ⟨j, _, rfl⟩
            exact (σ j).2
          have hchr_le := chromaticNum_induce_kneser_le_of_empty_monoUnion hq (hI_empty_F ε)
          have hnc := sub_mul_le_altNum_of_induce_chromaticNum hq hV hne hIH hW_sub hchr_le
          have hnc_eq : (σF '' (Iε ε : Set (Fin H.order))).ncard = (Iε ε).card := by
            change ((Subtype.val ∘ σ) '' (Iε ε : Set (Fin H.order))).ncard = (Iε ε).card
            rw [Set.ncard_image_of_injective _ hσ_inj, Set.ncard_coe_finset]
          exact hnc_eq ▸ hnc
        have hY_all : ∀ ε : Multiplicative (ZMod p), ∃ Yε : ZpVec q H.order,
            (∀ j : Fin H.order, Yε j ≠ 0 → j ∈ Iε ε) ∧
            (∀ δ : Multiplicative (ZMod q), E(H.induce (σF '' ZpVec.levelSet Yε δ)) = ∅) ∧
            altNum q (H.induce (σF '' (Iε ε : Set (Fin H.order)))) ≤ ZpVec.alt Yε :=
          fun ε ↦ exists_supported_zpVec_of_altNum hne hσ_inj hσ_range hV
        let Y : Multiplicative (ZMod p) → ZpVec q H.order := fun ε ↦ (hY_all ε).choose
        have hY_supp : ∀ ε j, Y ε j ≠ 0 → X j = (ε : WithZero (Multiplicative (ZMod p))) :=
          fun ε j hj ↦ (Finset.mem_filter.mp ((hY_all ε).choose_spec.1 j hj)).2
        have hY_empty : ∀ ε δ, E(H.induce (σF '' ZpVec.levelSet (Y ε) δ)) = ∅ :=
          fun ε δ ↦ (hY_all ε).choose_spec.2.1 δ
        have hY_alt : ∀ ε, altNum q (H.induce (σF '' (Iε ε : Set (Fin H.order)))) ≤
            ZpVec.alt (Y ε) := fun ε ↦ (hY_all ε).choose_spec.2.2
        let Z := combineZpZqVec hp.pos (by omega : 1 ≤ q) X Y
        have hZ_empty : ∀ η : Multiplicative (ZMod (p * q)),
            E(H.induce (σF '' ZpVec.levelSet Z η)) = ∅ := by
          intro η
          rw [combineZpZqVec_levelSet hp.pos (by omega : 1 ≤ q) X Y η]
          rw [Set.eq_empty_iff_forall_notMem]
          intro e he
          rw [mem_induce_edgeSet_iff] at he
          let ε : Multiplicative (ZMod p) := Multiplicative.ofAdd ((η.toAdd.val / q : ℕ) : ZMod p)
          let δ : Multiplicative (ZMod q) := Multiplicative.ofAdd ((η.toAdd.val % q : ℕ) : ZMod q)
          have hsub : σF '' (ZpVec.levelSet X ε ∩ ZpVec.levelSet (Y ε) δ) ⊆
              σF '' ZpVec.levelSet (Y ε) δ := Set.image_mono Set.inter_subset_right
          have he' : e ∈ E(H.induce (σF '' ZpVec.levelSet (Y ε) δ)) :=
            mem_induce_edgeSet_iff.mpr ⟨he.1, he.2.trans hsub⟩
          rw [hY_empty ε δ] at he'
          exact he'
        have hZ_alt_le : ZpVec.alt Z ≤ altNum (p * q) H := by
          have h1 := alt_le_altNumAt_of_induce_empty hZ_empty
          exact h1.trans_eq hσ
        have hsum_alt_Z : ∑ ε : Multiplicative (ZMod p), ZpVec.alt (Y ε) ≤ ZpVec.alt Z :=
          alt_combineZpZqVec_ge hp.pos (by omega : 1 ≤ q) X Y hY_supp
        have hX_le_sum : ZpVec.alt X ≤
            (∑ ε : Multiplicative (ZMod p), ZpVec.alt (Y ε)) + p * ((q - 1) * t) := by
          calc
            ZpVec.alt X = ∑ ε : Multiplicative (ZMod p), (Iε ε).card := hI_card_sum.symm
            _ ≤ ∑ ε : Multiplicative (ZMod p),
                (altNum q (H.induce (σF '' (Iε ε : Set (Fin H.order)))) + (q - 1) * t) :=
              Finset.sum_le_sum fun ε _ ↦ hI_bound ε
            _ ≤ ∑ ε : Multiplicative (ZMod p), (ZpVec.alt (Y ε) + (q - 1) * t) :=
              Finset.sum_le_sum fun ε _ ↦ Nat.add_le_add_right (hY_alt ε) _
            _ = (∑ ε : Multiplicative (ZMod p), ZpVec.alt (Y ε)) +
                ∑ _ : Multiplicative (ZMod p), ((q - 1) * t) := Finset.sum_add_distrib
            _ = (∑ ε : Multiplicative (ZMod p), ZpVec.alt (Y ε)) + p * ((q - 1) * t) := by
              have hcard_p : (Finset.univ : Finset (Multiplicative (ZMod p))).card = p := by
                rw [Finset.card_univ, Fintype.card_multiplicative, ZMod.card]
              rw [Finset.sum_const, hcard_p, smul_eq_mul]
        have hfinal : H.order - altNum (p * q) H ≤ (p * q - 1) * t := by
          have hpq_id : (p - 1) + p * (q - 1) = p * q - 1 := by
            have h1 : p * (q - 1) + p = p * q := by
              calc
                p * (q - 1) + p = p * (q - 1 + 1) := (Nat.mul_succ p (q - 1)).symm
                _ = p * q := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
            have h2 := hp.two_le
            omega
          have hmul_id : (p - 1) * t + p * ((q - 1) * t) = (p * q - 1) * t := by
            calc
              (p - 1) * t + p * ((q - 1) * t) = (p - 1) * t + (p * (q - 1)) * t := by
                rw [mul_assoc]
              _ = ((p - 1) + p * (q - 1)) * t := (Nat.add_mul _ _ _).symm
              _ = (p * q - 1) * t := by rw [hpq_id]
          omega
        rw [← ht_eq]
        have hd : 1 ≤ p * q - 1 := by
          have h2 : 2 ≤ p * q := by
            calc
              2 = 2 * 1 := (mul_one 2).symm
              _ ≤ p * q := Nat.mul_le_mul hp.two_le (by omega)
          omega
        have hdiv : ((H.order - altNum (p * q) H) + (p * q - 1) - 1) / (p * q - 1) ≤ t := by
          have hlt : (H.order - altNum (p * q) H) + (p * q - 1) - 1 < (p * q - 1) * (t + 1) := by
            rw [Nat.mul_succ]
            omega
          exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)
        exact_mod_cast hdiv
termination_by r => r
decreasing_by exact hq_lt

end AlishahiHajiabolhassanTheorem

end Papers.arxiv_2101_04701

end
