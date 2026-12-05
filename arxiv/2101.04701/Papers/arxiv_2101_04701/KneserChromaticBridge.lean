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

public import PaperLib.Combinatorics.Hypergraph.SimplicialTucker
public import Papers.arxiv_2101_04701.MatchingDefs

import Mathlib.Data.Finset.Sort

/-!
# General Kneser–Matching Chromatic Bridge and Composite `ℤ_p * ℤ_q` Vector Lifting

Bridges `χ_M(τ, H)` at constant color frequency `τ _ := r - 1` to `χ(KG^r(H))`, proves the
prime case of Theorem 1 (``) directly from
`ZMod.exists_chain_of_equivariant_labeling`, and develops the monochromatic `q`-matching union
hypergraph and `ℤ_p × ℤ_q → ℤ_{pq}` lifting for Shaebani and Alishahi, *Frequency-Constrained Edge
Coloring of Hypergraphs* (`arXiv:2101.04701v2`).

## Main declarations

- `nat_ceil_div_eq_sInf_finset_card`: ceiling-division equivalence for constant-frequency sums.
- `matchingChromaticNum_const_eq_chromaticNum_kneser`,
  `matchingChromaticNum_const_nat_eq_chromaticNum_kneser`: `χ_M(fun _ : C ↦ r - 1, H) = χ(KG^r(H))`
  for `2 ≤ r` and `[Infinite C]`.
- `chromaticNum_kneserHypergraph_ge_of_prime`: prime case of Theorem 1 (``).
- `monoUnionHypergraph`, `combineZpZqVec`: monochromatic `q`-matching union hypergraph and
  `ℤ_p × ℤ_q → ℤ_{pq}` lifting for the composite induction step of Theorem 1.

## Source correspondence

- Section 2 (`Frequency.tex`, lines 158–185):
  Theorem 1 (``, prime case) and Section 2 Remark
  (`nat_ceil_div_eq_sInf_finset_card`, `matchingChromaticNum_const_eq_chromaticNum_kneser`).

## Formalization notes

- Theorem 1 (``, `Frequency.tex`, lines 105, 114, 158–161) follows the standing
  conventions `V(H).Finite` and `H.HasNonemptyEdges`.
- `matchingChromaticNum_const_eq_chromaticNum_kneser` assumes `[Infinite C]`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2101_04701

open Hypergraph

section KneserBridgeAndPrimeBound

/-- Ceiling-division characterization: `⌈D / d⌉ = min {|A| : A ⊆ ℕ finite, ∑_{a ∈ A} d ≥ D}`. -/
lemma nat_ceil_div_eq_sInf_finset_card {D d : ℕ} (hd : 1 ≤ d) :
    ((D + d - 1) / d : ℕ∞) =
      sInf ((fun A : Finset ℕ ↦ (A.card : ℕ∞)) '' {A : Finset ℕ | D ≤ ∑ _ ∈ A, d}) := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_; rintro _ ⟨A, hA, rfl⟩
    simp only [Set.mem_ofPred_eq, Finset.sum_const, smul_eq_mul] at hA
    exact Nat.cast_le.mpr (by
      have h1 : D ≤ d * A.card := by simpa [mul_comm] using hA
      have h2 : D + d - 1 < d * (A.card + 1) := by rw [Nat.mul_succ]; omega
      exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul h2))
  · let q : ℕ := (D + d - 1) / d
    have hD_le : D ≤ ∑ _ ∈ Finset.range q, d := by
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, q]
      have hlt : D + d - 1 < d * ((D + d - 1) / d + 1) := Nat.lt_mul_div_succ _ hd
      rw [Nat.mul_succ, mul_comm d ((D + d - 1) / d)] at hlt; omega
    exact sInf_le ⟨Finset.range q, hD_le, by simp [q]⟩

/-- For `r ≥ 2`, an infinite color type `C`, and constant color-frequency `τ _ := r - 1`,
`matchingChromaticNum (fun _ : C ↦ r - 1) H = (H.kneserHypergraph r).chromaticNumber`. -/
theorem matchingChromaticNum_const_eq_chromaticNum_kneser {V C : Type*} [Infinite C] {r : ℕ}
    (hr : 2 ≤ r) (H : Hypergraph V) :
    matchingChromaticNum (fun _ : C ↦ r - 1) H = (H.kneserHypergraph r).chromaticNumber := by
  classical
  refine le_antisymm ?_ ?_
  · rw [Hypergraph.le_chromaticNumber_iff_colorable]; intro k hk
    obtain ⟨c, hc⟩ := Hypergraph.colorable_iff.mp hk
    let ι := Infinite.natEmbedding C; let A : Finset C := (Finset.range k).map ι
    let c' : E(H) → C := fun e ↦ ι (c ⟨e.1, e.2⟩).1
    have hc' : IsMatchingColoring H (A : Set C) (fun _ : C ↦ r - 1) c' := by
      rw [isMatchingColoring_iff]
      refine ⟨fun e ↦ Finset.mem_coe.mpr (Finset.mem_map.mpr
        ⟨(c ⟨e.1, e.2⟩).1, Finset.mem_range.mpr (c ⟨e.1, e.2⟩).2, rfl⟩), ?_⟩
      rintro a _ ⟨M, hM, hmono⟩
      have hM_edge : M ∈ E(H.kneserHypergraph r) := Hypergraph.mem_kneserHypergraph_edgeSet_iff.mpr
        ⟨hM.1.1, hM.2.1, by have := hM.2.2; omega, hM.1.2⟩
      obtain ⟨u, hu, v, hv, huv⟩ := hc M hM_edge
      exact huv (Fin.ext (ι.injective ((hmono u.1 u.2 hu).trans (hmono v.1 v.2 hv).symm)))
    exact (matchingChromaticNum_le_card hc').trans_eq (by simp [A])
  · rw [matchingChromaticNum_def]; refine le_sInf ?_; rintro _ ⟨A, ⟨c, hc⟩, rfl⟩
    let k := A.card; let eA : A ≃ Fin k := Fintype.equivFinOfCardEq (by simp [k])
    let c' : V(H.kneserHypergraph r) → Fin k := fun e ↦
      eA ⟨c ⟨e.1, e.2⟩, (isMatchingColoring_iff.mp hc).1 ⟨e.1, e.2⟩⟩
    have hc' : (H.kneserHypergraph r).Colorable k := by
      refine Hypergraph.colorable_iff.mpr ⟨c', fun M hM ↦ ?_⟩
      obtain ⟨hM_sub, hM_fin, hM_card, hM_disj⟩ := Hypergraph.mem_kneserHypergraph_edgeSet_iff.mp hM
      obtain ⟨e₀, he₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : M.ncard ≠ 0)
      let a₀ := c ⟨e₀, hM_sub he₀⟩
      have ha₀ : a₀ ∈ A := (isMatchingColoring_iff.mp hc).1 ⟨e₀, hM_sub he₀⟩
      by_contra hall; push Not at hall
      have hmono : ∀ (e : Set V) (he : e ∈ E(H)), e ∈ M → c ⟨e, he⟩ = a₀ := fun e he heM ↦
        congrArg Subtype.val
          (eA.injective (hall ⟨e, he⟩ heM ⟨e₀, hM_sub he₀⟩ he₀) : (⟨c ⟨e, he⟩, _⟩ : A) = ⟨a₀, ha₀⟩)
      have hM_match : IsSizeMatching H ((r - 1) + 1) M := by
        rw [isSizeMatching_iff, isMatching_iff, Nat.sub_add_cancel (by omega : 1 ≤ r)]
        exact ⟨⟨hM_sub, hM_disj⟩, hM_fin, hM_card⟩
      exact (isMatchingColoring_iff.mp hc).2 a₀ ha₀ ⟨M, hM_match, hmono⟩
    exact hc'.chromaticNumber_le

/-- Specialization of `matchingChromaticNum_const_eq_chromaticNum_kneser` to `C := ℕ`. -/
theorem matchingChromaticNum_const_nat_eq_chromaticNum_kneser {V : Type*} {r : ℕ}
    (hr : 2 ≤ r) (H : Hypergraph V) :
    matchingChromaticNum (fun _ : ℕ ↦ r - 1) H = (H.kneserHypergraph r).chromaticNumber :=
  matchingChromaticNum_const_eq_chromaticNum_kneser hr H

private def signedVecToZpVec {p n : ℕ} (x : Fin n → Option (ZMod p)) : ZpVec p n :=
  fun j ↦ match x j with
    | none => 0
    | some a => WithZero.coe (Multiplicative.ofAdd a : Multiplicative (ZMod p))

private def toZpVec {p n : ℕ} (x : ZMod.SignedPoset p n) : {X : ZpVec p n // X ≠ 0} :=
  ⟨signedVecToZpVec x.1, fun hz ↦ by
    obtain ⟨i, hi⟩ := x.2; obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hi
    have hzi := congrFun hz i; simp [signedVecToZpVec, ha] at hzi⟩

private lemma toZpVec_signedPosetShift {p n : ℕ} (g : ZMod p) (x : ZMod.SignedPoset p n) :
    toZpVec (ZMod.signedPosetShift g x) =
      ZpVec.smulNonzero (Multiplicative.ofAdd g) (toZpVec x) := by
  ext j; rw [ZpVec.val_smulNonzero, ZpVec.smul_apply]
  dsimp only [toZpVec, signedVecToZpVec]
  rw [ZMod.coe_signedPosetShift, ZMod.signedShift_apply]
  cases hxj : x.1 j with
  | none => rfl
  | some a => rfl

private lemma subvec_toZpVec_of_signedLe {p n : ℕ} {x₁ x₂ : ZMod.SignedPoset p n}
    (hle : ZMod.SignedLe x₁.1 x₂.1) : ZpVec.Subvec (toZpVec x₁).1 (toZpVec x₂).1 := by
  rw [ZpVec.subvec_iff_forall_ne_zero]; intro j hj
  dsimp only [toZpVec, signedVecToZpVec] at hj ⊢
  cases h1 : x₁.1 j with
  | none => simp [h1] at hj
  | some a => simp [hle j a h1]

/-- **Alishahi–Hajiabolhassan alternation-number lower bound (prime case).**
For every prime `p` and hypergraph `H` with `V(H).Finite` and `H.HasNonemptyEdges`,
`⌈(H.order - altNum p H) / (p - 1)⌉ ≤ χ(KG^p(H))`. -/
theorem chromaticNum_kneserHypergraph_ge_of_prime {V : Type*} {p : ℕ} (hp : Nat.Prime p)
    {H : Hypergraph V} (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    (((H.order - altNum p H) + (p - 1) - 1) / (p - 1) : ℕ∞) ≤
      (H.kneserHypergraph p).chromaticNumber := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let t : ℕ := (H.kneserHypergraph p).chromaticNum
  have hEH : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  rw [← Hypergraph.cast_chromaticNum_kneserHypergraph hp.two_le hEH, Nat.cast_le]
  by_contra hlt_div
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hle_div : t + 1 ≤ (H.order - altNum p H + (p - 1) - 1) / (p - 1) := by omega
  have hle_mul : (p - 1) * (t + 1) ≤ H.order - altNum p H + (p - 1) - 1 :=
    (Nat.mul_le_mul_left (p - 1) hle_div).trans (Nat.mul_div_le _ (p - 1))
  have hk_lt : altNum p H + (p - 1) * t < H.order := by rw [Nat.mul_succ] at hle_mul; omega
  obtain ⟨c, hc⟩ := Hypergraph.colorable_iff.mp
    (Hypergraph.colorable_kneserHypergraph_chromaticNum hp.two_le hEH)
  obtain ⟨σ, hσ⟩ := exists_bijection_altNumAt_eq_altNum p hV
  let n := H.order; let k := altNum p H; let M := k + t
  let σV : Fin n → V := Subtype.val ∘ σ
  have hσ_inj : Function.Injective σV := Subtype.val_injective.comp σ.injective
  let α : Fin M → ℕ := fun i ↦ if i.1 < k then 1 else p - 1
  have hα_le : ∀ j : Fin M, α j ≤ p - 1 := fun j ↦ by dsimp [α]; split_ifs <;> omega
  have hsum : ∑ j : Fin M, α j < n := by
    have hsum_eq : ∑ j : Fin M, α j = k + (p - 1) * t := by
      change ∑ j : Fin (k + t), α j = k + (p - 1) * t
      rw [Fin.sum_univ_add]
      simp [α, Fin.castAdd, Fin.natAdd, Nat.not_lt.mpr le_self_add, mul_comm]
    exact hsum_eq ▸ hk_lt
  let goodIdx (X : {X : ZpVec p n // X ≠ 0}) : Finset (Fin n) :=
    Finset.univ.filter fun idx ↦ ∃ (ε : Multiplicative (ZMod p)) (e : Set V),
      e ∈ E(H) ∧ X.1 idx = (ε : WithZero (Multiplicative (ZMod p))) ∧
        e ⊆ σV '' ZpVec.levelSet X.1 ε
  have hgoodIdx_smul : ∀ (g : Multiplicative (ZMod p)) (X : {X : ZpVec p n // X ≠ 0}),
      goodIdx (ZpVec.smulNonzero g X) = goodIdx X := fun g X ↦ by
    ext idx; dsimp only [goodIdx]; rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, ZpVec.val_smulNonzero]
    refine ⟨fun ⟨ε, e, he, hidx, hs⟩ ↦ ⟨g⁻¹ * ε, e, he, ?_, by rwa [ZpVec.levelSet_smul] at hs⟩,
      fun ⟨ε, e, he, hidx, hs⟩ ↦ ⟨g * ε, e, he, ?_, by rw [ZpVec.levelSet_smul_mul]; exact hs⟩⟩
    · rw [ZpVec.smul_apply] at hidx
      rw [WithZero.coe_mul, ← hidx, ← mul_assoc, ← WithZero.coe_mul, inv_mul_cancel,
        WithZero.coe_one, one_mul]
    · rw [ZpVec.smul_apply, hidx, WithZero.coe_mul]
  have hgoodIdx_ne : ∀ (X : {X : ZpVec p n // X ≠ 0}), k < ZpVec.alt X.1 →
      (goodIdx X).Nonempty := fun X hX ↦ by
    by_contra hno
    have hX_empty : ∀ ε, E(H.induce (σV '' ZpVec.levelSet X.1 ε)) = ∅ := fun ε ↦
      Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
        rw [mem_induce_edgeSet_iff] at he
        obtain ⟨v, hv⟩ := (hasNonemptyEdges_def H).mp hne e he.1
        obtain ⟨idx, hidx, -⟩ := he.2 hv
        exact hno ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ε, e, he.1, hidx, he.2⟩⟩
    have halt_le := alt_le_altNumAt_of_induce_empty hX_empty; rw [hσ] at halt_le; omega
  let idx₀ (X : {X : ZpVec p n // X ≠ 0}) (hX : k < ZpVec.alt X.1) : Fin n :=
    (goodIdx X).min' (hgoodIdx_ne X hX)
  have hidx₀_nz : ∀ (X : {X : ZpVec p n // X ≠ 0}) (hX : k < ZpVec.alt X.1),
      X.1 (idx₀ X hX) ≠ 0 := fun X hX ↦ by
    obtain ⟨ε, _, _, hidx, _⟩ := (Finset.mem_filter.mp (Finset.min'_mem _ (hgoodIdx_ne X hX))).2
    exact hidx ▸ WithZero.coe_ne_zero
  let lam1High (X : {X : ZpVec p n // X ≠ 0}) (hX : k < ZpVec.alt X.1) :=
    WithZero.unzero (hidx₀_nz X hX)
  have hlam1High_smul : ∀ (g : Multiplicative (ZMod p)) (X : {X : ZpVec p n // X ≠ 0})
      (hX : k < ZpVec.alt X.1) (hXg : k < ZpVec.alt (ZpVec.smulNonzero g X).1),
      lam1High (ZpVec.smulNonzero g X) hXg = g * lam1High X hX := fun g X hX hXg ↦ by
    apply WithZero.coe_inj.mp
    rw [WithZero.coe_mul, WithZero.coe_unzero, ZpVec.val_smulNonzero, ZpVec.smul_apply,
      WithZero.coe_unzero]
    simp only [idx₀, hgoodIdx_smul]
  let edgeCols (S : Set V) : Finset (Fin t) :=
    Finset.univ.filter fun j ↦ ∃ (e : Set V) (he : e ∈ E(H)), e ⊆ S ∧ c ⟨e, he⟩ = j
  have hedgeCols_ne : ∀ (X : {X : ZpVec p n // X ≠ 0}) (hX : k < ZpVec.alt X.1),
      (edgeCols (σV '' ZpVec.levelSet X.1 (lam1High X hX))).Nonempty := fun X hX ↦ by
    obtain ⟨ε, e, he, hidx, hs⟩ :=
      (Finset.mem_filter.mp (Finset.min'_mem _ (hgoodIdx_ne X hX))).2
    have hε : lam1High X hX = ε :=
      WithZero.coe_inj.mp ((WithZero.coe_unzero (hidx₀_nz X hX)).trans hidx)
    exact ⟨c ⟨e, he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hε ▸ hs, rfl⟩⟩
  let ζ (X : {X : ZpVec p n // X ≠ 0}) (hX : k < ZpVec.alt X.1) : Fin t :=
    (edgeCols (σV '' ZpVec.levelSet X.1 (lam1High X hX))).min' (hedgeCols_ne X hX)
  let lam : ZMod.SignedPoset p n → ZMod p × Fin M := fun x ↦
    let X := toZpVec x
    if hX : ZpVec.alt X.1 ≤ k then
      (Multiplicative.toAdd (ZpVec.firstNonzeroVal X),
        ⟨ZpVec.alt X.1 - 1, by have := ZpVec.one_le_alt_of_ne_zero X.2; omega⟩)
    else
      have hgt : k < ZpVec.alt X.1 := lt_of_not_ge hX
      (Multiplicative.toAdd (lam1High X hgt), ⟨k + (ζ X hgt).1, by have := (ζ X hgt).2; omega⟩)
  have hlam_eq : ∀ (g : ZMod p) (x : ZMod.SignedPoset p n),
      lam (ZMod.signedPosetShift g x) = (g + (lam x).1, (lam x).2) := fun g x ↦ by
    dsimp only [lam]; simp only [toZpVec_signedPosetShift]
    have halt : ZpVec.alt (ZpVec.smulNonzero (Multiplicative.ofAdd g) (toZpVec x)).1 =
        ZpVec.alt (toZpVec x).1 := by rw [ZpVec.val_smulNonzero, ZpVec.alt_smul]
    by_cases hX : ZpVec.alt (toZpVec x).1 ≤ k
    · have hXg : ZpVec.alt (ZpVec.smulNonzero (Multiplicative.ofAdd g) (toZpVec x)).1 ≤ k :=
        halt ▸ hX
      rw [dite_eq_left hXg, dite_eq_left hX]
      exact Prod.ext (by simp [ZpVec.firstNonzeroVal_smulNonzero]) (Fin.ext (by simp))
    · have hXg : ¬ ZpVec.alt (ZpVec.smulNonzero (Multiplicative.ofAdd g) (toZpVec x)).1 ≤ k :=
        halt ▸ hX
      rw [dite_eq_right hXg, dite_eq_right hX]
      have hlam_eq' := hlam1High_smul (Multiplicative.ofAdd g) (toZpVec x)
        (lt_of_not_ge hX) (lt_of_not_ge hXg)
      have hζ_eq : ζ (ZpVec.smulNonzero (Multiplicative.ofAdd g) (toZpVec x))
          (lt_of_not_ge hXg) = ζ (toZpVec x) (lt_of_not_ge hX) := by
        dsimp only [ζ]; simp only [ZpVec.val_smulNonzero, hlam_eq', ZpVec.levelSet_smul_mul]
      exact Prod.ext (by rw [hlam_eq', toAdd_mul, toAdd_ofAdd])
        (Fin.ext (congrArg (k + ·) (congrArg Fin.val hζ_eq)))
  obtain ⟨j₀, x, hle, hcoord, hinj⟩ :=
    ZMod.exists_chain_of_equivariant_labeling α hα_le hsum lam hlam_eq
  let X : Fin (α j₀ + 1) → {X : ZpVec p n // X ≠ 0} := fun r ↦ toZpVec (x r)
  have hsub : ∀ r s : Fin (α j₀ + 1), r ≤ s → ZpVec.Subvec (X r).1 (X s).1 :=
    fun r s hrs ↦ subvec_toZpVec_of_signedLe (hle r s hrs)
  by_cases hj₀ : j₀.1 < k
  · have hα_eq : α j₀ = 1 := by dsimp [α]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj₀ h]
    let r₀ : Fin (α j₀ + 1) := ⟨0, Nat.zero_lt_succ _⟩
    let r₁ : Fin (α j₀ + 1) := ⟨1, by rw [hα_eq]; decide⟩
    have hle_k : ∀ r : Fin (α j₀ + 1), ZpVec.alt (X r).1 ≤ k := fun r ↦ by
      by_contra hgt; have hr := hcoord r; dsimp only [lam] at hr
      split_ifs at hr with hle_r
      · exact absurd hle_r hgt
      · have hv : k + (ζ (X r) (lt_of_not_ge hle_r)).1 = j₀.1 := congrArg Fin.val hr; omega
    have halt_eq : ∀ r : Fin (α j₀ + 1), ZpVec.alt (X r).1 = j₀.1 + 1 := fun r ↦ by
      have hr := hcoord r; dsimp only [lam] at hr; split_ifs at hr with hle_r
      · have := ZpVec.one_le_alt_of_ne_zero (X r).2
        have hv : ZpVec.alt (X r).1 - 1 = j₀.1 := congrArg Fin.val hr; omega
      · exact absurd (hle_k r) hle_r
    have hfirst_eq := ZpVec.firstNonzeroVal_eq_of_subvec_of_alt_eq
      (hsub r₀ r₁ (Fin.le_def.mpr (by dsimp [r₀, r₁]; omega)))
      ((halt_eq r₀).trans (halt_eq r₁).symm)
    have hlam01 : (lam (x r₀)).1 = (lam (x r₁)).1 := by
      dsimp only [lam]; split_ifs with h0 h1
      · exact congrArg Multiplicative.toAdd hfirst_eq
      all_goals first | exact absurd (hle_k r₁) h1 | exact absurd (hle_k r₀) h0
    have h01 : (0 : ℕ) = 1 := congrArg Fin.val (hinj hlam01); omega
  · have hα_eq : α j₀ = p - 1 := by dsimp [α]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj₀]
    have hgt_k : ∀ r : Fin (α j₀ + 1), k < ZpVec.alt (X r).1 := fun r ↦ by
      by_contra hle'; have hr := hcoord r; dsimp only [lam] at hr
      split_ifs at hr with hle_r
      · have := ZpVec.one_le_alt_of_ne_zero (X r).2
        have hv : ZpVec.alt (X r).1 - 1 = j₀.1 := congrArg Fin.val hr; omega
      · exact absurd (lt_of_not_ge hle_r) hle'
    let i₀ : Fin t := ⟨j₀.1 - k, by omega⟩
    have hζ_eq : ∀ r : Fin (α j₀ + 1), ζ (X r) (hgt_k r) = i₀ := fun r ↦ by
      have hr := hcoord r; dsimp only [lam] at hr; split_ifs at hr with hle_r
      · exact absurd (hgt_k r) (not_lt.mpr hle_r)
      · have hv : k + (ζ (X r) (lt_of_not_ge hle_r)).1 = j₀.1 := congrArg Fin.val hr
        exact Fin.ext (by dsimp [i₀]; omega)
    let ε : Fin (α j₀ + 1) → Multiplicative (ZMod p) := fun r ↦ lam1High (X r) (hgt_k r)
    have hε_inj : Function.Injective ε := fun r₁ r₂ heq ↦ by
      have hlam_r : ∀ r, (lam (x r)).1 = Multiplicative.toAdd (ε r) := fun r ↦ by
        dsimp only [lam, ε]; split_ifs with hle_r
        · exact absurd (hgt_k r) (not_lt.mpr hle_r)
        · rfl
      exact hinj ((hlam_r r₁).trans ((congrArg Multiplicative.toAdd heq).trans (hlam_r r₂).symm))
    have hedge : ∀ r : Fin (α j₀ + 1), ∃ (e : Set V) (he : e ∈ E(H)),
        e ⊆ σV '' ZpVec.levelSet (X r).1 (ε r) ∧ c ⟨e, he⟩ = i₀ := fun r ↦ by
      obtain ⟨e, he, hs, hce⟩ :=
        (Finset.mem_filter.mp (Finset.min'_mem _ (hedgeCols_ne (X r) (hgt_k r)))).2
      exact ⟨e, he, hs, hce.trans (hζ_eq r)⟩
    let eOf : Fin (α j₀ + 1) → Set V := fun r ↦ (hedge r).choose
    have heOf_mem : ∀ r, eOf r ∈ E(H) := fun r ↦ (hedge r).choose_spec.1
    have heOf_sub : ∀ r, eOf r ⊆ σV '' ZpVec.levelSet (X r).1 (ε r) :=
      fun r ↦ (hedge r).choose_spec.2.1
    have heOf_col : ∀ r, c ⟨eOf r, heOf_mem r⟩ = i₀ := fun r ↦ (hedge r).choose_spec.2.2
    have hdisj : Pairwise fun r₁ r₂ ↦ Disjoint (eOf r₁) (eOf r₂) := by
      intro r₁ r₂ hne_r; rw [Set.disjoint_left]; intro v hv₁ hv₂
      obtain ⟨u₁, hu₁, rfl⟩ := heOf_sub r₁ hv₁; obtain ⟨u₂, hu₂, heq_u⟩ := heOf_sub r₂ hv₂
      have hu_eq : u₁ = u₂ := hσ_inj heq_u.symm; subst hu_eq
      rcases le_total r₁ r₂ with h12 | h21
      · exact hne_r (hε_inj (WithZero.coe_inj.mp
          ((ZpVec.mem_levelSet.mp (hsub r₁ r₂ h12 (ε r₁) hu₁)).symm.trans
            (ZpVec.mem_levelSet.mp hu₂))))
      · exact hne_r (hε_inj (WithZero.coe_inj.mp
          ((ZpVec.mem_levelSet.mp hu₁).symm.trans
            (ZpVec.mem_levelSet.mp (hsub r₂ r₁ h21 (ε r₂) hu₂)))))
    have heOf_inj : Function.Injective eOf := fun r₁ r₂ heq ↦ by
      by_contra hne_r; obtain ⟨v, hv⟩ := (hasNonemptyEdges_def H).mp hne (eOf r₁) (heOf_mem r₁)
      exact Set.disjoint_left.mp (hdisj hne_r) hv (heq ▸ hv)
    let M_edge : Set (Set V) := Set.range eOf
    have hM_edge : M_edge ∈ E(H.kneserHypergraph p) := by
      rw [Hypergraph.mem_kneserHypergraph_edgeSet_iff]
      refine ⟨fun _ ⟨r, hr⟩ ↦ hr ▸ heOf_mem r, Set.finite_range eOf, ?_, ?_⟩
      · rw [Set.ncard_range_of_injective heOf_inj, Nat.card_fin, hα_eq]
        exact Nat.sub_add_cancel hp.pos
      · rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩ hne'; exact hdisj fun h ↦ hne' (congrArg eOf h)
    obtain ⟨u, ⟨r₁, hr₁⟩, v, ⟨r₂, hr₂⟩, huv⟩ := hc M_edge hM_edge
    exact huv (by
      rw [show u = ⟨eOf r₁, heOf_mem r₁⟩ from Subtype.ext hr₁.symm,
        show v = ⟨eOf r₂, heOf_mem r₂⟩ from Subtype.ext hr₂.symm, heOf_col r₁, heOf_col r₂])

end KneserBridgeAndPrimeBound

section MonoUnionAndCompositeLifting

/-- Auxiliary hypergraph on `V(H)` whose hyperedges are unions of monochromatic `q`-matchings of
`H` under a hyperedge coloring `c : E(H) → Fin t`. -/
@[expose] def monoUnionHypergraph {V : Type*} (H : Hypergraph V) (q t : ℕ)
    (c : E(H) → Fin t) : Hypergraph V where
  vertexSet := V(H)
  edgeSet := {S : Set V | ∃ (j : Fin t) (M : Set (Set V)),
    IsSizeMatching H q M ∧ (∀ (e : Set V) (he : e ∈ E(H)), e ∈ M → c ⟨e, he⟩ = j) ∧ S = ⋃₀ M}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro S ⟨j, M, hM, -, rfl⟩ x hx
    obtain ⟨e, heM, hxe⟩ := Set.mem_sUnion.mp hx
    exact H.mem_vertexSet_of_mem_edgeSet (hM.1.1 heM) hxe

/-- Explicit constructor characterization of `monoUnionHypergraph`. -/
lemma monoUnionHypergraph_def {V : Type*} (H : Hypergraph V) (q t : ℕ) (c : E(H) → Fin t) :
    monoUnionHypergraph H q t c =
      { vertexSet := V(H)
        edgeSet := {S : Set V | ∃ (j : Fin t) (M : Set (Set V)),
          IsSizeMatching H q M ∧
            (∀ (e : Set V) (he : e ∈ E(H)), e ∈ M → c ⟨e, he⟩ = j) ∧ S = ⋃₀ M}
        subset_vertexSet_of_mem_edgeSet' := by
          rintro S ⟨j, M, hM, -, rfl⟩ x hx
          obtain ⟨e, heM, hxe⟩ := Set.mem_sUnion.mp hx
          exact H.mem_vertexSet_of_mem_edgeSet (hM.1.1 heM) hxe } := rfl

/-- The vertex set of `monoUnionHypergraph H q t c` equals `V(H)`. -/
@[simp]
theorem monoUnionHypergraph_vertexSet {V : Type*} (H : Hypergraph V) (q t : ℕ)
    (c : E(H) → Fin t) :
    V(monoUnionHypergraph H q t c) = V(H) := rfl

/-- Membership characterization for hyperedges of `monoUnionHypergraph H q t c`. -/
@[simp]
theorem mem_monoUnionHypergraph_edgeSet_iff {V : Type*} {H : Hypergraph V} {q t : ℕ}
    {c : E(H) → Fin t} {S : Set V} :
    S ∈ E(monoUnionHypergraph H q t c) ↔
      ∃ (j : Fin t) (M : Set (Set V)),
        IsSizeMatching H q M ∧
          (∀ (e : Set V) (he : e ∈ E(H)), e ∈ M → c ⟨e, he⟩ = j) ∧ S = ⋃₀ M :=
  Iff.rfl

/-- When `1 ≤ q` and `H` has nonempty hyperedges, `monoUnionHypergraph H q t c` also has
nonempty hyperedges. -/
theorem monoUnionHypergraph_hasNonemptyEdges {V : Type*} (H : Hypergraph V) {q t : ℕ}
    (hq : 1 ≤ q) (hne : H.HasNonemptyEdges) (c : E(H) → Fin t) :
    (monoUnionHypergraph H q t c).HasNonemptyEdges := by
  rintro S ⟨j, M, hM, -, rfl⟩
  obtain ⟨e, heM⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hM.2.2]; omega : M.ncard ≠ 0)
  obtain ⟨x, hx⟩ := (hasNonemptyEdges_def H).mp hne e (hM.1.1 heM)
  exact ⟨x, Set.mem_sUnion.mpr ⟨e, heM, hx⟩⟩

private noncomputable def monoUnionColor {V : Type*} {H : Hypergraph V} {q t : ℕ}
    {c : E(H) → Fin t} (S : E(monoUnionHypergraph H q t c)) : Fin t :=
  S.2.choose

private lemma monoUnionColor_spec {V : Type*} {H : Hypergraph V} {q t : ℕ}
    {c : E(H) → Fin t} (S : E(monoUnionHypergraph H q t c)) :
    ∃ M : Set (Set V), IsSizeMatching H q M ∧
      (∀ (e : Set V) (he : e ∈ E(H)), e ∈ M → c ⟨e, he⟩ = monoUnionColor S) ∧
        S.1 = ⋃₀ M :=
  S.2.choose_spec

/-- A proper vertex coloring `c` of `H.kneserHypergraph (p * q)` induces a proper `t`-coloring of
`(monoUnionHypergraph H q t c).kneserHypergraph p`. -/
theorem chromaticNum_monoUnion_le {V : Type*} {H : Hypergraph V} (hne : H.HasNonemptyEdges)
    {p q t : ℕ} (hp : 2 ≤ p) {c : V(H.kneserHypergraph (p * q)) → Fin t}
    (hc : ∀ F ∈ E(H.kneserHypergraph (p * q)),
      ∃ u v : V(H.kneserHypergraph (p * q)), (u : Set V) ∈ F ∧ (v : Set V) ∈ F ∧ c u ≠ c v) :
    ((monoUnionHypergraph H q t c).kneserHypergraph p).chromaticNumber ≤ (t : ℕ∞) := by
  have hc_mono : ((monoUnionHypergraph H q t c).kneserHypergraph p).Colorable t := by
    refine Hypergraph.colorable_iff.mpr
      ⟨monoUnionColor (H := H) (q := q) (t := t) (c := c), fun P hP ↦ ?_⟩
    obtain ⟨hP_sub, hP_fin, hP_card, hP_disj⟩ := Hypergraph.mem_kneserHypergraph_edgeSet_iff.mp hP
    obtain ⟨S₀, hS₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : P.ncard ≠ 0)
    let j₀ := monoUnionColor ⟨S₀, hP_sub hS₀⟩
    by_contra hno; push Not at hno
    have hj_eq : ∀ (S : Set V) (hS : S ∈ E(monoUnionHypergraph H q t c)), S ∈ P →
        monoUnionColor ⟨S, hS⟩ = j₀ := fun S hS hSP ↦ hno ⟨S, hS⟩ hSP ⟨S₀, hP_sub hS₀⟩ hS₀
    let mOf : P → Set (Set V) := fun S ↦ (monoUnionColor_spec ⟨S.1, hP_sub S.2⟩).choose
    have hmOf_spec : ∀ S : P, IsSizeMatching H q (mOf S) ∧
        (∀ (e : Set V) (he : e ∈ E(H)), e ∈ mOf S → c ⟨e, he⟩ = j₀) ∧ S.1 = ⋃₀ (mOf S) := by
      intro S; have hsp := (monoUnionColor_spec ⟨S.1, hP_sub S.2⟩).choose_spec
      exact ⟨hsp.1, fun e he hem ↦ (hsp.2.1 e he hem).trans (hj_eq S.1 (hP_sub S.2) S.2), hsp.2.2⟩
    have hdisj_fibers : Pairwise fun S₁ S₂ : P ↦ Disjoint (mOf S₁) (mOf S₂) := by
      intro S₁ S₂ hne_S; rw [Set.disjoint_left]; intro e he₁ he₂
      obtain ⟨v, hv⟩ := (hasNonemptyEdges_def H).mp hne e ((hmOf_spec S₁).1.1.1 he₁)
      exact Set.disjoint_left.mp (hP_disj S₁.2 S₂.2 fun heq ↦ hne_S (Subtype.ext heq))
        (by rw [(hmOf_spec S₁).2.2]; exact Set.subset_sUnion_of_mem he₁ hv)
        (by rw [(hmOf_spec S₂).2.2]; exact Set.subset_sUnion_of_mem he₂ hv)
    let Mtot : Set (Set V) := ⋃ S : P, mOf S
    have hMtot_sub : Mtot ⊆ E(H) := by
      rintro e he; obtain ⟨S, heS⟩ := Set.mem_iUnion.mp he; exact (hmOf_spec S).1.1.1 heS
    have hMtot_disj : Mtot.Pairwise Disjoint := by
      intro e₁ he₁ e₂ he₂ hne_e
      obtain ⟨S₁, heS₁⟩ := Set.mem_iUnion.mp he₁; obtain ⟨S₂, heS₂⟩ := Set.mem_iUnion.mp he₂
      by_cases hS : S₁ = S₂
      · subst hS; exact (hmOf_spec S₁).1.1.2 heS₁ heS₂ hne_e
      · exact (hP_disj S₁.2 S₂.2 fun heq ↦ hS (Subtype.ext heq)).mono
          (by rw [(hmOf_spec S₁).2.2]; exact Set.subset_sUnion_of_mem heS₁)
          (by rw [(hmOf_spec S₂).2.2]; exact Set.subset_sUnion_of_mem heS₂)
    let _ : Fintype P := hP_fin.fintype
    have hMtot_fin : Mtot.Finite := Set.finite_iUnion fun S ↦ (hmOf_spec S).1.2.1
    have hMtot_card : Mtot.ncard = p * q := by
      let Pfin : Finset P := Finset.univ
      let g : P → Finset (Set V) := fun S ↦ (hmOf_spec S).1.2.1.toFinset
      have hpdisj : (Pfin : Set P).PairwiseDisjoint g := fun S₁ _ S₂ _ hne_S ↦
        Finset.disjoint_coe.mp (by simpa [g] using hdisj_fibers hne_S)
      have hbi_eq : (Pfin.biUnion g : Set (Set V)) = Mtot := by
        ext e; simp [Set.mem_iUnion, Pfin, g, Mtot]
      rw [← hbi_eq, Set.ncard_coe_finset, Finset.card_biUnion hpdisj]
      have heach : ∀ S ∈ Pfin, (g S).card = q := fun S _ ↦ by
        rw [← Set.ncard_eq_toFinset_card (mOf S) (hmOf_spec S).1.2.1]; exact (hmOf_spec S).1.2.2
      have hPcard_fin : Pfin.card = p := by
        simpa [Pfin] using (Set.ncard_eq_toFinset_card P hP_fin).symm.trans hP_card
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, hPcard_fin]
    obtain ⟨u, v, hu, hv, huv⟩ := hc Mtot
      (Hypergraph.mem_kneserHypergraph_edgeSet_iff.mpr ⟨hMtot_sub, hMtot_fin, hMtot_card,
        hMtot_disj⟩)
    obtain ⟨S₁, huS₁⟩ := Set.mem_iUnion.mp hu; obtain ⟨S₂, hvS₂⟩ := Set.mem_iUnion.mp hv
    exact huv (((hmOf_spec S₁).2.1 u.1 u.2 huS₁).trans ((hmOf_spec S₂).2.1 v.1 v.2 hvS₂).symm)
  exact hc_mono.chromaticNumber_le

/-- On any induced vertex set `W` containing no hyperedge of `monoUnionHypergraph H q t c`, the
restriction of `c` properly `t`-colors `(H.induce W).kneserHypergraph q`. -/
theorem chromaticNum_induce_kneser_le_of_empty_monoUnion {V : Type*} {H : Hypergraph V}
    {q t : ℕ} (hq : 2 ≤ q) {c : E(H) → Fin t} {W : Set V}
    (hEmpty : E((monoUnionHypergraph H q t c).induce W) = ∅) :
    ((H.induce W).kneserHypergraph q).chromaticNumber ≤ (t : ℕ∞) := by
  let cW : V((H.induce W).kneserHypergraph q) → Fin t := fun e ↦
    c ⟨e.1, (mem_induce_edgeSet_iff.mp e.2).1⟩
  have hcW : ((H.induce W).kneserHypergraph q).Colorable t := by
    refine Hypergraph.colorable_iff.mpr ⟨cW, fun M hM ↦ ?_⟩
    obtain ⟨hM_sub, hM_fin, hM_card, hM_disj⟩ := Hypergraph.mem_kneserHypergraph_edgeSet_iff.mp hM
    obtain ⟨e₀, he₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : M.ncard ≠ 0)
    let j₀ := cW ⟨e₀, hM_sub he₀⟩
    by_contra hno; push Not at hno
    have hM_match : IsSizeMatching H q M := isSizeMatching_iff.mpr
      ⟨⟨fun e heM ↦ (mem_induce_edgeSet_iff.mp (hM_sub heM)).1, hM_disj⟩, hM_fin, hM_card⟩
    have hM_mono : ∀ (e : Set V) (he : e ∈ E(H)), e ∈ M → c ⟨e, he⟩ = j₀ := fun e he heM ↦
      hno ⟨e, mem_induce_edgeSet_iff.mpr ⟨he, (mem_induce_edgeSet_iff.mp (hM_sub heM)).2⟩⟩
        heM ⟨e₀, hM_sub he₀⟩ he₀
    have hS_mem : ⋃₀ M ∈ E((monoUnionHypergraph H q t c).induce W) :=
      mem_induce_edgeSet_iff.mpr ⟨⟨j₀, M, hM_match, hM_mono, rfl⟩, fun x hx ↦ by
        obtain ⟨e, heM, hxe⟩ := Set.mem_sUnion.mp hx
        exact (mem_induce_edgeSet_iff.mp (hM_sub heM)).2 hxe⟩
    rw [hEmpty] at hS_mem; exact hS_mem
  exact hcW.chromaticNumber_le

private lemma combineZpZqVec_inj_pair {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (ε₁ ε₂ : Multiplicative (ZMod p)) (δ₁ δ₂ : Multiplicative (ZMod q)) :
    let _ : NeZero p := ⟨by omega⟩
    let _ : NeZero q := ⟨by omega⟩
    let _ : NeZero (p * q) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
    (((q * ε₁.toAdd.val + δ₁.toAdd.val : ℕ) : ZMod (p * q)) =
      ((q * ε₂.toAdd.val + δ₂.toAdd.val : ℕ) : ZMod (p * q))) ↔
      ε₁ = ε₂ ∧ δ₁ = δ₂ := by
  let _ : NeZero p := ⟨by omega⟩; let _ : NeZero q := ⟨by omega⟩
  let _ : NeZero (p * q) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have hlt : ∀ (ε : Multiplicative (ZMod p)) (δ : Multiplicative (ZMod q)),
      q * ε.toAdd.val + δ.toAdd.val < p * q := fun ε δ ↦ by
    have hε : ε.toAdd.val < p := ZMod.val_lt _
    have hδ : δ.toAdd.val < q := ZMod.val_lt _
    have h2 : q * ε.toAdd.val + q = (ε.toAdd.val + 1) * q := by rw [Nat.add_one_mul, Nat.mul_comm]
    have h3 : (ε.toAdd.val + 1) * q ≤ p * q := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hε)
    omega
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt ε₁ δ₁),
    Nat.mod_eq_of_lt (hlt ε₂ δ₂)] at hv
  have hdiv := congrArg (· / q) hv
  rw [Nat.mul_add_div hq, Nat.mul_add_div hq, Nat.div_eq_of_lt (ZMod.val_lt _),
    Nat.div_eq_of_lt (ZMod.val_lt _), add_zero, add_zero] at hdiv
  have hmod := congrArg (· % q) hv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (ZMod.val_lt _),
    Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod
  exact ⟨Multiplicative.toAdd.injective (by
      rw [← ZMod.natCast_zmod_val ε₁.toAdd, ← ZMod.natCast_zmod_val ε₂.toAdd, hdiv]),
    Multiplicative.toAdd.injective (by
      rw [← ZMod.natCast_zmod_val δ₁.toAdd, ← ZMod.natCast_zmod_val δ₂.toAdd, hmod])⟩

/-- Combine an outer vector `X : ZpVec p n` and block vectors `Y ε : ZpVec q n` into a composite
vector in `ZpVec (p * q) n` using mixed-radix coding `q * ε + δ`. -/
@[expose] noncomputable def combineZpZqVec {p q n : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (X : ZpVec p n) (Y : Multiplicative (ZMod p) → ZpVec q n) : ZpVec (p * q) n :=
  let _ : NeZero p := ⟨by omega⟩; let _ : NeZero q := ⟨by omega⟩
  let _ : NeZero (p * q) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  fun j ↦ match X j with
    | 0 => 0
    | (ε : Multiplicative (ZMod p)) =>
      match Y ε j with
      | 0 => 0
      | (δ : Multiplicative (ZMod q)) =>
        ((Multiplicative.ofAdd ((q * ε.toAdd.val + δ.toAdd.val : ℕ) : ZMod (p * q)) :
            Multiplicative (ZMod (p * q))) : WithZero (Multiplicative (ZMod (p * q))))

/-- Definitional unfolding of `combineZpZqVec`. -/
lemma combineZpZqVec_def {p q n : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (X : ZpVec p n) (Y : Multiplicative (ZMod p) → ZpVec q n) :
    combineZpZqVec hp hq X Y =
      let _ : NeZero p := ⟨by omega⟩; let _ : NeZero q := ⟨by omega⟩
      let _ : NeZero (p * q) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
      fun j ↦ match X j with
        | 0 => 0
        | (ε : Multiplicative (ZMod p)) =>
          match Y ε j with
          | 0 => 0
          | (δ : Multiplicative (ZMod q)) =>
            ((Multiplicative.ofAdd
              ((q * ε.toAdd.val + δ.toAdd.val : ℕ) : ZMod (p * q)) :
                Multiplicative (ZMod (p * q))) :
              WithZero (Multiplicative (ZMod (p * q)))) :=
  rfl

/-- Every nonzero level set of `combineZpZqVec hp hq X Y` splits as the intersection of the
corresponding `X`-level set and `Y ε`-level set. -/
theorem combineZpZqVec_levelSet {p q n : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (X : ZpVec p n) (Y : Multiplicative (ZMod p) → ZpVec q n)
    (η : Multiplicative (ZMod (p * q))) :
    let _ : NeZero p := ⟨by omega⟩; let _ : NeZero q := ⟨by omega⟩
    let _ : NeZero (p * q) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
    let ε : Multiplicative (ZMod p) := Multiplicative.ofAdd ((η.toAdd.val / q : ℕ) : ZMod p)
    let δ : Multiplicative (ZMod q) := Multiplicative.ofAdd ((η.toAdd.val % q : ℕ) : ZMod q)
    ZpVec.levelSet (combineZpZqVec hp hq X Y) η = ZpVec.levelSet X ε ∩ ZpVec.levelSet (Y ε) δ := by
  let _ : NeZero p := ⟨by omega⟩; let _ : NeZero q := ⟨by omega⟩
  let _ : NeZero (p * q) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  let ε : Multiplicative (ZMod p) := Multiplicative.ofAdd ((η.toAdd.val / q : ℕ) : ZMod p)
  let δ : Multiplicative (ZMod q) := Multiplicative.ofAdd ((η.toAdd.val % q : ℕ) : ZMod q)
  have hdiv_lt : η.toAdd.val / q < p :=
    Nat.div_lt_of_lt_mul ((ZMod.val_lt _).trans_eq (mul_comm p q))
  have hε_val : ε.toAdd.val = η.toAdd.val / q := by
    dsimp only [ε]; erw [toAdd_ofAdd]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
  have hδ_val : δ.toAdd.val = η.toAdd.val % q := by
    dsimp only [δ]; erw [toAdd_ofAdd]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hq)]
  ext j; simp only [ZpVec.mem_levelSet, Set.mem_inter_iff]; constructor
  · intro hj; dsimp only [combineZpZqVec] at hj
    cases hXj : X j with
    | zero => rw [hXj] at hj; exact (WithZero.coe_ne_zero hj.symm).elim
    | coe ε' =>
      rw [hXj] at hj; dsimp only at hj
      cases hYj : Y ε' j with
      | zero => rw [hYj] at hj; exact (WithZero.coe_ne_zero hj.symm).elim
      | coe δ' =>
        rw [hYj] at hj; dsimp only at hj
        have hcoe := Multiplicative.ofAdd.injective (WithZero.coe_inj.mp hj)
        have hη_cast : ((q * ε.toAdd.val + δ.toAdd.val : ℕ) : ZMod (p * q)) = η.toAdd := by
          rw [hε_val, hδ_val, Nat.div_add_mod, ZMod.natCast_zmod_val]
        obtain ⟨hε_eq, hδ_eq⟩ := (combineZpZqVec_inj_pair hp hq ε' ε δ' δ).mp (hη_cast ▸ hcoe)
        refine ⟨congrArg WithZero.coe hε_eq, ?_⟩
        change Y ε j = (δ : WithZero (Multiplicative (ZMod q)))
        rw [← hε_eq, hYj]; exact congrArg WithZero.coe hδ_eq
  · rintro ⟨hX, hY⟩; dsimp only [combineZpZqVec]
    have hX' : X j = (ε : WithZero (Multiplicative (ZMod p))) := hX
    have hY' : Y ε j = (δ : WithZero (Multiplicative (ZMod q))) := hY
    rw [hX']; dsimp only; rw [hY']; dsimp only; congr 1
    apply Multiplicative.toAdd.injective; erw [toAdd_ofAdd]
    rw [hε_val, hδ_val, Nat.div_add_mod, ZMod.natCast_zmod_val]

/-- If each `Y ε` is supported inside `X.levelSet ε`, then
`∑ ε, alt (Y ε) ≤ alt (combineZpZqVec hp hq X Y)`. -/
theorem alt_combineZpZqVec_ge {p q n : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (X : ZpVec p n) (Y : Multiplicative (ZMod p) → ZpVec q n)
    (hY_supp : ∀ ε j, Y ε j ≠ 0 → X j = (ε : WithZero (Multiplicative (ZMod p)))) :
    let _ : NeZero p := ⟨by omega⟩
    ∑ ε : Multiplicative (ZMod p), ZpVec.alt (Y ε) ≤ ZpVec.alt (combineZpZqVec hp hq X Y) := by
  intro _; classical
  let _ : NeZero q := ⟨by omega⟩; let _ : NeZero (p * q) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  let Z := combineZpZqVec hp hq X Y
  have hZ_eq : ∀ {ε : Multiplicative (ZMod p)} {j : Fin n} (δ : Multiplicative (ZMod q)),
      Y ε j = (δ : WithZero (Multiplicative (ZMod q))) →
      Z j = ((Multiplicative.ofAdd ((q * ε.toAdd.val + δ.toAdd.val : ℕ) : ZMod (p * q)) :
        Multiplicative (ZMod (p * q))) : WithZero (Multiplicative (ZMod (p * q)))) := by
    intro ε j δ hYδ; have hXj := hY_supp ε j (hYδ ▸ WithZero.coe_ne_zero)
    dsimp only [Z, combineZpZqVec]; rw [hXj]; dsimp only; rw [hYδ]
  let idxOf : ∀ ε : Multiplicative (ZMod p), Fin (ZpVec.alt (Y ε)) → Fin n :=
    fun ε ↦ (ZpVec.exists_isAlternatingSubseq_alt (Y ε)).choose
  have hidxOf_spec : ∀ ε, ZpVec.IsAlternatingSubseq (Y ε) (idxOf ε) :=
    fun ε ↦ (ZpVec.exists_isAlternatingSubseq_alt (Y ε)).choose_spec
  let S : Multiplicative (ZMod p) → Finset (Fin n) := fun ε ↦ Finset.univ.image (idxOf ε)
  have hS_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Multiplicative (ZMod p))) S := by
    intro ε₁ _ ε₂ _ hne; refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ ?_
    obtain ⟨a₁, -, rfl⟩ := Finset.mem_image.mp hj₁; obtain ⟨a₂, -, ha₂⟩ := Finset.mem_image.mp hj₂
    exact hne (WithZero.coe_inj.mp ((hY_supp ε₁ (idxOf ε₁ a₁) ((hidxOf_spec ε₁).2.1 a₁)).symm.trans
      (hY_supp ε₂ (idxOf ε₁ a₁) (ha₂ ▸ (hidxOf_spec ε₂).2.1 a₂))))
  let U : Finset (Fin n) := Finset.univ.biUnion S
  have hU_card : U.card = ∑ ε : Multiplicative (ZMod p), ZpVec.alt (Y ε) := by
    change (Finset.univ.biUnion S).card = _
    rw [Finset.card_biUnion hS_disj]
    exact Finset.sum_congr rfl fun ε _ ↦ by
      dsimp only [S]; rw [Finset.card_image_of_injective _ (hidxOf_spec ε).1.injective,
        Finset.card_fin]
  let eU : Fin U.card ≃o U := U.orderIsoOfFin rfl
  let idxZ : Fin U.card → Fin n := fun k ↦ (eU k).1
  rw [← hU_card]; refine ZpVec.le_alt_of_isAlternatingSubseq (idx := idxZ) ⟨eU.strictMono, ?_, ?_⟩
  · intro k
    obtain ⟨ε, -, hkS⟩ := Finset.mem_biUnion.mp (eU k).2
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hkS
    have hnz : Y ε (idxZ k) ≠ 0 := by
      dsimp only [idxZ]; rw [← ha]; exact (hidxOf_spec ε).2.1 a
    change Z (idxZ k) ≠ 0
    rw [hZ_eq (WithZero.unzero hnz) (WithZero.coe_unzero hnz).symm]; exact WithZero.coe_ne_zero
  · intro k hk
    let k' : Fin U.card := ⟨k.1 + 1, hk⟩
    have hk_lt_val : idxZ k < idxZ k' := eU.strictMono (Fin.lt_def.mpr (by dsimp [k']; omega))
    obtain ⟨ε₁, -, hkS₁⟩ := Finset.mem_biUnion.mp (eU k).2
    obtain ⟨ε₂, -, hkS₂⟩ := Finset.mem_biUnion.mp (eU k').2
    obtain ⟨a₁, -, ha₁⟩ := Finset.mem_image.mp hkS₁
    obtain ⟨a₂, -, ha₂⟩ := Finset.mem_image.mp hkS₂
    have hnz₁ : Y ε₁ (idxZ k) ≠ 0 := by
      dsimp only [idxZ]; rw [← ha₁]; exact (hidxOf_spec ε₁).2.1 a₁
    have hnz₂ : Y ε₂ (idxZ k') ≠ 0 := by
      dsimp only [idxZ]; rw [← ha₂]; exact (hidxOf_spec ε₂).2.1 a₂
    change Z (idxZ k) ≠ Z (idxZ k')
    rw [hZ_eq (WithZero.unzero hnz₁) (WithZero.coe_unzero hnz₁).symm,
      hZ_eq (WithZero.unzero hnz₂) (WithZero.coe_unzero hnz₂).symm]
    intro heq
    obtain ⟨hε_eq, hδ_eq⟩ := (combineZpZqVec_inj_pair hp hq ε₁ ε₂ _ _).mp
      (Multiplicative.ofAdd.injective (WithZero.coe_inj.mp heq))
    subst hε_eq
    have ha₁₂ : a₁ < a₂ := (hidxOf_spec ε₁).1.lt_iff_lt.mp (by rw [ha₁, ha₂]; exact hk_lt_val)
    have hno_between : ¬ a₁.1 + 1 < a₂.1 := by
      intro hgap
      let a_mid : Fin (ZpVec.alt (Y ε₁)) := ⟨a₁.1 + 1, by omega⟩
      have hmid_mem : idxOf ε₁ a_mid ∈ U :=
        Finset.mem_biUnion.mpr ⟨ε₁, Finset.mem_univ _, Finset.mem_image.mpr ⟨a_mid,
          Finset.mem_univ _, rfl⟩⟩
      let m := eU.symm ⟨idxOf ε₁ a_mid, hmid_mem⟩
      have hm1 : k < m := eU.strictMono.lt_iff_lt.mp (show eU k < eU m from by
        change idxZ k < idxZ m; dsimp only [idxZ, m]; rw [eU.apply_symm_apply, ← ha₁]
        exact (hidxOf_spec ε₁).1 (Fin.lt_def.mpr (by dsimp [a_mid]; omega)))
      have hm2 : m < k' := eU.strictMono.lt_iff_lt.mp (show eU m < eU k' from by
        change idxZ m < idxZ k'; dsimp only [idxZ, m]; rw [eU.apply_symm_apply, ← ha₂]
        exact (hidxOf_spec ε₁).1 (Fin.lt_def.mpr (by dsimp [a_mid]; exact hgap)))
      have : k.1 < m.1 := hm1; have : m.1 < k.1 + 1 := hm2; omega
    have ha₂_val : a₂.1 = a₁.1 + 1 := by have : a₁.1 < a₂.1 := ha₁₂; omega
    have ha₂_lt : a₁.1 + 1 < ZpVec.alt (Y ε₁) := ha₂_val ▸ a₂.2
    have hY_eq' : Y ε₁ (idxOf ε₁ a₁) = Y ε₁ (idxOf ε₁ ⟨a₁.1 + 1, ha₂_lt⟩) := by
      have ha₂_eq : a₂ = ⟨a₁.1 + 1, ha₂_lt⟩ := Fin.ext ha₂_val
      have h1 : idxOf ε₁ ⟨a₁.1 + 1, ha₂_lt⟩ = idxZ k' := by
        change _ = (eU k').1; rw [← ha₂, ha₂_eq]
      rw [ha₁, h1, ← WithZero.coe_unzero hnz₁, ← WithZero.coe_unzero hnz₂, hδ_eq]
    exact (hidxOf_spec ε₁).2.2 a₁ ha₂_lt hY_eq'

end MonoUnionAndCompositeLifting

end Papers.arxiv_2101_04701

end
