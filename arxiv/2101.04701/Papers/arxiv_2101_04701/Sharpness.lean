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

public import Papers.arxiv_2101_04701.EquitableColorability
public import Papers.arxiv_2101_04701.MatchingUpperBounds

/-!
# Sharpness of Matching-Chromatic Lower Bounds and Joint Non-Vacuity Witnesses

This module formalizes Section 4 (Proposition 1, `Frequency.tex`, lines 353–403) of Shaebani and
Alishahi, *Frequency-Constrained Edge Coloring of Hypergraphs* (`arXiv:2101.04701v2`),
establishing sharpness of both the alternation-number lower bound (Theorem 2,
``) and the equitable colorability-defect lower bound (Theorem 3,
``) on complete uniform hypergraphs `K_n^k`, together with concrete joint
non-vacuity witnesses for both infinite (`ℕ`) and finite (`Fin 3`) color palettes under standard
Lean axioms.

## Main declarations

- `completeUniform_order_sub_altNum_eq_equitableDefect`: exact evaluation
  `(K_n^k).order - alt_r(K_n^k) = ecd^r(K_n^k) = n - r * (k - 1)` for `1 ≤ k`, `2 ≤ r`, and
  `r * (k - 1) ≤ n`.
- `matchingChromaticNum_completeUniform_eq_altNum`,
  `matchingChromaticNum_completeUniform_eq_equitableDefect`: exact equality of `χ_M(τ, K_n^k)` with
  both `sInf` lower bounds over arbitrary color types `C` when `r * k ≤ n` and
  `r - 1 ∈ Set.range τ`.
- `matchingChromaticNum_completeUniform_eq_altNum_nonempty`,
  `matchingChromaticNum_completeUniform_eq_equitableDefect_nonempty`: nonempty-palette exact
  equalities holding down to `k ≤ n` and `r * (k - 1) ≤ n`.
- `matchingChromaticNum_completeUniform_sharpness_general`,
  `matchingChromaticNum_completeUniform_sharpness`: Proposition 1 (`Frequency.tex`, lines 357–403),
  packaging nonemptiness of both admissible palette families and exact equality with both lower
  bounds for `τ`-admissible `K_n^k`.
- `witnessTau`, `joint_witness_infinite_colors`: joint non-vacuity witness on `K_6^2` (`r = 3`,
  `C = ℕ`, `τ : 0 ↦ 2, 1 ↦ 1, _ ↦ 0`), exhibiting `alt_3(K_6^2) = ecd^3(K_6^2) = 3` and
  `χ_M(τ, K_6^2) = χ(KG^3(K_6^2)) = 2`.
- `witnessFinTau`, `joint_witness_finite_colors`: joint non-vacuity witness on `K_7^2` (`r = 3`,
  `C = Fin 3`, `τ = ![1, 2, 2]`), exhibiting `alt_3(K_7^2) = 3`, `ecd^3(K_7^2) = 4`, and
  `χ_M(τ, K_7^2) = 2`.

## Source correspondence

- Section 4 (`Frequency.tex`, lines 353–403):
  - Proposition 1 (lines 357–403): `matchingChromaticNum_completeUniform_eq_altNum`,
    `matchingChromaticNum_completeUniform_eq_equitableDefect`,
    `matchingChromaticNum_completeUniform_sharpness_general`,
    `matchingChromaticNum_completeUniform_sharpness`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2101_04701

open Hypergraph

section SharpnessOfLowerBounds

/-- Exact coincidence of `(K_n^k).order - alt_r(K_n^k)`, `ecd^r(K_n^k)`, and `n - r * (k - 1)`
whenever `1 ≤ k`, `2 ≤ r`, and `r * (k - 1) ≤ n`. -/
theorem completeUniform_order_sub_altNum_eq_equitableDefect {n k r : ℕ}
    (hk : 1 ≤ k) (hr : 2 ≤ r) (hn : r * (k - 1) ≤ n) :
    (Hypergraph.completeUniform (Fin n) k).order -
        altNum r (Hypergraph.completeUniform (Fin n) k) =
      (Hypergraph.completeUniform (Fin n) k).equitableColorabilityDefect r ∧
      (Hypergraph.completeUniform (Fin n) k).equitableColorabilityDefect r = n - r * (k - 1) := by
  have halt : altNum r (Hypergraph.completeUniform (Fin n) k) = r * (k - 1) :=
    altNum_completeUniform_eq hk hr hn
  have hecd : (Hypergraph.completeUniform (Fin n) k).equitableColorabilityDefect r =
      n - r * (k - 1) := by
    rw [Hypergraph.equitableColorabilityDefect_completeUniform hk (by omega : 1 ≤ r),
      Fintype.card_fin]
  rw [completeUniform_fin_order, halt, hecd]
  exact ⟨rfl, rfl⟩

/-- Exact equality between `matchingChromaticNum τ (completeUniform (Fin n) k)` and the
alternation-number lower bound over an arbitrary color type `C` when `1 ≤ k`, `2 ≤ r`,
`r * k ≤ n`, `IsColorFreq r τ`, and `r - 1 ∈ Set.range τ`. -/
theorem matchingChromaticNum_completeUniform_eq_altNum {n k r : ℕ} {C : Type*}
    (hk : 1 ≤ k) (hr : 2 ≤ r) (hn : r * k ≤ n)
    {τ : C → ℕ} (hτ : IsColorFreq r τ) (hτ_max : r - 1 ∈ Set.range τ) :
    matchingChromaticNum τ (Hypergraph.completeUniform (Fin n) k) =
      sInf ((fun A : Finset C ↦ (A.card : ℕ∞)) ''
        {A : Finset C |
          (Hypergraph.completeUniform (Fin n) k).order -
            altNum r (Hypergraph.completeUniform (Fin n) k) ≤ ∑ a ∈ A, τ a}) := by
  have hrk : r * (k - 1) ≤ n := (Nat.mul_le_mul_left r (Nat.sub_le k 1)).trans hn
  have hdiff : (Hypergraph.completeUniform (Fin n) k).order -
      altNum r (Hypergraph.completeUniform (Fin n) k) = n - r * (k - 1) := by
    rw [completeUniform_fin_order, altNum_completeUniform_eq hk hr hrk]
  refine le_antisymm ?_ ?_
  · rw [hdiff]
    exact matchingChromaticNum_completeUniform_le hk hr hn hτ hτ_max
  · exact matchingChromaticNum_ge hr hτ (finite_completeUniform_fin_vertexSet n k)
      (Hypergraph.hasNonemptyEdges_completeUniform (Fin n) hk)

/-- Exact equality between `matchingChromaticNum τ (completeUniform (Fin n) k)` and the
equitable colorability-defect lower bound over an arbitrary color type `C` when `1 ≤ k`, `2 ≤ r`,
`r * k ≤ n`, `IsColorFreq r τ`, and `r - 1 ∈ Set.range τ`. -/
theorem matchingChromaticNum_completeUniform_eq_equitableDefect {n k r : ℕ} {C : Type*}
    (hk : 1 ≤ k) (hr : 2 ≤ r) (hn : r * k ≤ n)
    {τ : C → ℕ} (hτ : IsColorFreq r τ) (hτ_max : r - 1 ∈ Set.range τ) :
    matchingChromaticNum τ (Hypergraph.completeUniform (Fin n) k) =
      sInf ((fun A : Finset C ↦ (A.card : ℕ∞)) ''
        {A : Finset C |
          (Hypergraph.completeUniform (Fin n) k).equitableColorabilityDefect r ≤
            ∑ a ∈ A, τ a}) := by
  have hecd : (Hypergraph.completeUniform (Fin n) k).equitableColorabilityDefect r =
      n - r * (k - 1) := by
    rw [Hypergraph.equitableColorabilityDefect_completeUniform hk (by omega : 1 ≤ r),
      Fintype.card_fin]
  refine le_antisymm ?_ ?_
  · rw [hecd]
    exact matchingChromaticNum_completeUniform_le hk hr hn hτ hτ_max
  · exact matchingChromaticNum_ge_ecd hr hτ (finite_completeUniform_fin_vertexSet n k)
      (Hypergraph.hasNonemptyEdges_completeUniform (Fin n) hk)

/-- Nonempty-palette exact equality between `matchingChromaticNum τ (completeUniform (Fin n) k)`
and the alternation-number lower bound under `1 ≤ k`, `2 ≤ r`, `k ≤ n`, `r * (k - 1) ≤ n`,
`IsColorFreq r τ`, and `r - 1 ∈ Set.range τ`. -/
theorem matchingChromaticNum_completeUniform_eq_altNum_nonempty {n k r : ℕ} {C : Type*}
    (hk : 1 ≤ k) (hr : 2 ≤ r) (hkn : k ≤ n) (hrk : r * (k - 1) ≤ n)
    {τ : C → ℕ} (hτ : IsColorFreq r τ) (hτ_max : r - 1 ∈ Set.range τ) :
    matchingChromaticNum τ (Hypergraph.completeUniform (Fin n) k) =
      sInf ((fun A : Finset C ↦ (A.card : ℕ∞)) ''
        {A : Finset C | A.Nonempty ∧
          (Hypergraph.completeUniform (Fin n) k).order -
            altNum r (Hypergraph.completeUniform (Fin n) k) ≤ ∑ a ∈ A, τ a}) := by
  have hdiff : (Hypergraph.completeUniform (Fin n) k).order -
      altNum r (Hypergraph.completeUniform (Fin n) k) = n - r * (k - 1) := by
    rw [completeUniform_fin_order, altNum_completeUniform_eq hk hr hrk]
  refine le_antisymm ?_ ?_
  · rw [hdiff]
    exact matchingChromaticNum_completeUniform_le_nonempty hk hr hkn hrk hτ hτ_max
  · exact matchingChromaticNum_ge_nonempty hr hτ (finite_completeUniform_fin_vertexSet n k)
      (Hypergraph.hasNonemptyEdges_completeUniform (Fin n) hk)
      (completeUniform_fin_edgeSet_nonempty_iff.mpr hkn)

/-- Nonempty-palette exact equality between `matchingChromaticNum τ (completeUniform (Fin n) k)`
and the equitable colorability-defect lower bound under `1 ≤ k`, `2 ≤ r`, `k ≤ n`,
`r * (k - 1) ≤ n`, `IsColorFreq r τ`, and `r - 1 ∈ Set.range τ`. -/
theorem matchingChromaticNum_completeUniform_eq_equitableDefect_nonempty {n k r : ℕ} {C : Type*}
    (hk : 1 ≤ k) (hr : 2 ≤ r) (hkn : k ≤ n) (hrk : r * (k - 1) ≤ n)
    {τ : C → ℕ} (hτ : IsColorFreq r τ) (hτ_max : r - 1 ∈ Set.range τ) :
    matchingChromaticNum τ (Hypergraph.completeUniform (Fin n) k) =
      sInf ((fun A : Finset C ↦ (A.card : ℕ∞)) ''
        {A : Finset C | A.Nonempty ∧
          (Hypergraph.completeUniform (Fin n) k).equitableColorabilityDefect r ≤
            ∑ a ∈ A, τ a}) := by
  have hecd : (Hypergraph.completeUniform (Fin n) k).equitableColorabilityDefect r =
      n - r * (k - 1) := by
    rw [Hypergraph.equitableColorabilityDefect_completeUniform hk (by omega : 1 ≤ r),
      Fintype.card_fin]
  refine le_antisymm ?_ ?_
  · rw [hecd]
    exact matchingChromaticNum_completeUniform_le_nonempty hk hr hkn hrk hτ hτ_max
  · exact matchingChromaticNum_ge_ecd_nonempty hr hτ (finite_completeUniform_fin_vertexSet n k)
      (Hypergraph.hasNonemptyEdges_completeUniform (Fin n) hk)
      (completeUniform_fin_edgeSet_nonempty_iff.mpr hkn)

/-- Generalized sharpness of both matching-chromatic lower bounds over an arbitrary color type `C`:
for `1 ≤ k`, `2 ≤ r`, `r * k ≤ n`, `r`-color-frequency `τ : C → ℕ` attaining `r - 1`, and
`τ`-admissible `completeUniform (Fin n) k`, both admissible palette families are nonempty and
`matchingChromaticNum τ (completeUniform (Fin n) k)` equals both infima. -/
theorem matchingChromaticNum_completeUniform_sharpness_general {n k r : ℕ} {C : Type*}
    (hk : 1 ≤ k) (hr : 2 ≤ r) (hn : r * k ≤ n)
    {τ : C → ℕ} (hτ : IsColorFreq r τ)
    (hadm : IsTauAdmissible τ (Hypergraph.completeUniform (Fin n) k))
    (hτ_max : r - 1 ∈ Set.range τ) :
    ((fun A : Finset C ↦ (A.card : ℕ∞)) ''
      {A : Finset C |
        (Hypergraph.completeUniform (Fin n) k).order -
          altNum r (Hypergraph.completeUniform (Fin n) k) ≤ ∑ a ∈ A, τ a}).Nonempty ∧
    ((fun A : Finset C ↦ (A.card : ℕ∞)) ''
      {A : Finset C |
        (Hypergraph.completeUniform (Fin n) k).equitableColorabilityDefect r ≤
          ∑ a ∈ A, τ a}).Nonempty ∧
    matchingChromaticNum τ (Hypergraph.completeUniform (Fin n) k) =
      sInf ((fun A : Finset C ↦ (A.card : ℕ∞)) ''
        {A : Finset C |
          (Hypergraph.completeUniform (Fin n) k).order -
            altNum r (Hypergraph.completeUniform (Fin n) k) ≤ ∑ a ∈ A, τ a}) ∧
    matchingChromaticNum τ (Hypergraph.completeUniform (Fin n) k) =
      sInf ((fun A : Finset C ↦ (A.card : ℕ∞)) ''
        {A : Finset C |
          (Hypergraph.completeUniform (Fin n) k).equitableColorabilityDefect r ≤
            ∑ a ∈ A, τ a}) := by
  have hV := finite_completeUniform_fin_vertexSet n k
  have hne := Hypergraph.hasNonemptyEdges_completeUniform (Fin n) hk
  obtain ⟨⟨B₁, hB₁⟩, -⟩ := matchingChromaticNum_ge_of_isTauAdmissible hr hτ hV hne hadm
  obtain ⟨⟨B₂, hB₂⟩, -⟩ := matchingChromaticNum_ge_ecd_of_isTauAdmissible hr hτ hV hne hadm
  exact ⟨⟨(B₁.card : ℕ∞), B₁, hB₁, rfl⟩, ⟨(B₂.card : ℕ∞), B₂, hB₂, rfl⟩,
    matchingChromaticNum_completeUniform_eq_altNum hk hr hn hτ hτ_max,
    matchingChromaticNum_completeUniform_eq_equitableDefect hk hr hn hτ hτ_max⟩

/-- Sharpness of both matching-chromatic lower bounds on `completeUniform (Fin n) k` for
`τ : ℕ → ℕ`: under `1 ≤ k`, `2 ≤ r`, `r * k ≤ n`, `IsColorFreq r τ`, `τ`-admissibility of
`completeUniform (Fin n) k`, and `r - 1 ∈ Set.range τ`, both admissible palette families are
nonempty and `matchingChromaticNum τ (completeUniform (Fin n) k)` equals both infima. -/
theorem matchingChromaticNum_completeUniform_sharpness {n k r : ℕ}
    (hk : 1 ≤ k) (hr : 2 ≤ r) (hn : r * k ≤ n)
    {τ : ℕ → ℕ} (hτ : IsColorFreq r τ)
    (hadm : IsTauAdmissible τ (Hypergraph.completeUniform (Fin n) k))
    (hτ_max : r - 1 ∈ Set.range τ) :
    ((fun A : Finset ℕ ↦ (A.card : ℕ∞)) ''
      {A : Finset ℕ |
        (Hypergraph.completeUniform (Fin n) k).order -
          altNum r (Hypergraph.completeUniform (Fin n) k) ≤ ∑ a ∈ A, τ a}).Nonempty ∧
    ((fun A : Finset ℕ ↦ (A.card : ℕ∞)) ''
      {A : Finset ℕ |
        (Hypergraph.completeUniform (Fin n) k).equitableColorabilityDefect r ≤
          ∑ a ∈ A, τ a}).Nonempty ∧
    matchingChromaticNum τ (Hypergraph.completeUniform (Fin n) k) =
      sInf ((fun A : Finset ℕ ↦ (A.card : ℕ∞)) ''
        {A : Finset ℕ |
          (Hypergraph.completeUniform (Fin n) k).order -
            altNum r (Hypergraph.completeUniform (Fin n) k) ≤ ∑ a ∈ A, τ a}) ∧
    matchingChromaticNum τ (Hypergraph.completeUniform (Fin n) k) =
      sInf ((fun A : Finset ℕ ↦ (A.card : ℕ∞)) ''
        {A : Finset ℕ |
          (Hypergraph.completeUniform (Fin n) k).equitableColorabilityDefect r ≤
            ∑ a ∈ A, τ a}) :=
  matchingChromaticNum_completeUniform_sharpness_general hk hr hn hτ hadm hτ_max

end SharpnessOfLowerBounds

section ConcreteJointWitnesses

/-- Concrete non-constant `3`-color-frequency mapping `ℕ → ℕ` sending `0 ↦ 2`, `1 ↦ 1`, and
`a ↦ 0` for `a ≥ 2`. -/
@[expose] def witnessTau : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | _ => 0

lemma witnessTau_def :
    witnessTau = fun a ↦ match a with
      | 0 => 2
      | 1 => 1
      | _ => 0 := rfl

@[simp]
theorem witnessTau_zero : witnessTau 0 = 2 := rfl

@[simp]
theorem witnessTau_one : witnessTau 1 = 1 := rfl

@[simp]
theorem witnessTau_add_two (a : ℕ) : witnessTau (a + 2) = 0 := rfl

/-- For `a ≥ 2`, `witnessTau a = 0`. -/
theorem witnessTau_of_two_le {a : ℕ} (ha : 2 ≤ a) : witnessTau a = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha
  exact witnessTau_add_two m

/-- Joint non-vacuity witness on `Hypergraph.completeUniform (Fin 6) 2` (`n = 6`, `k = 2`, `r = 3`)
with infinite color type `ℕ` and `witnessTau`, simultaneously satisfying and attaining the
alternation-number, equitable-defect, Kneser-remark, and sharpness identities. -/
theorem joint_witness_infinite_colors :
    IsColorFreq 3 witnessTau ∧
    (2 : ℕ) ∈ Set.range witnessTau ∧
    IsTauAdmissible witnessTau (Hypergraph.completeUniform (Fin 6) 2) ∧
    V(Hypergraph.completeUniform (Fin 6) 2).Finite ∧
    (Hypergraph.completeUniform (Fin 6) 2).HasNonemptyEdges ∧
    E(Hypergraph.completeUniform (Fin 6) 2).Nonempty ∧
    altNum 3 (Hypergraph.completeUniform (Fin 6) 2) = 3 ∧
    (Hypergraph.completeUniform (Fin 6) 2).equitableColorabilityDefect 3 = 3 ∧
    matchingChromaticNum witnessTau (Hypergraph.completeUniform (Fin 6) 2) = 2 ∧
    sInf ((fun A : Finset ℕ ↦ (A.card : ℕ∞)) ''
      {A : Finset ℕ |
        (Hypergraph.completeUniform (Fin 6) 2).order -
          altNum 3 (Hypergraph.completeUniform (Fin 6) 2) ≤ ∑ a ∈ A, witnessTau a}) = 2 ∧
    sInf ((fun A : Finset ℕ ↦ (A.card : ℕ∞)) ''
      {A : Finset ℕ |
        (Hypergraph.completeUniform (Fin 6) 2).equitableColorabilityDefect 3 ≤
          ∑ a ∈ A, witnessTau a}) = 2 ∧
    matchingChromaticNum (fun _ : ℕ ↦ 3 - 1) (Hypergraph.completeUniform (Fin 6) 2) =
      ((Hypergraph.completeUniform (Fin 6) 2).kneserHypergraph 3).chromaticNumber ∧
    sInf ((fun A : Finset ℕ ↦ (A.card : ℕ∞)) ''
      {A : Finset ℕ |
        (Hypergraph.completeUniform (Fin 6) 2).order -
          altNum 3 (Hypergraph.completeUniform (Fin 6) 2) ≤ ∑ _ ∈ A, (3 - 1)}) = 2 ∧
    (2 : ℕ∞) ≤ ((Hypergraph.completeUniform (Fin 6) 2).kneserHypergraph 3).chromaticNumber := by
  let K := Hypergraph.completeUniform (Fin 6) 2
  have hfreq : IsColorFreq 3 witnessTau := by
    rw [isColorFreq_iff]
    intro a
    rcases a with _ | _ | m
    · rw [witnessTau_zero]; omega
    · rw [witnessTau_one]; omega
    · rw [witnessTau_add_two]; omega
  have hrange : (2 : ℕ) ∈ Set.range witnessTau := ⟨0, rfl⟩
  have hV : V(K).Finite := finite_completeUniform_fin_vertexSet 6 2
  have hne : K.HasNonemptyEdges := Hypergraph.hasNonemptyEdges_completeUniform (Fin 6) (by omega)
  have hE : E(K).Nonempty := completeUniform_fin_edgeSet_nonempty_iff.mpr (by omega)
  have halt : altNum 3 K = 3 := altNum_completeUniform_eq (by omega) (by omega) (by omega)
  have hecd : K.equitableColorabilityDefect 3 = 3 := by
    rw [Hypergraph.equitableColorabilityDefect_completeUniform (by omega) (by omega),
      Fintype.card_fin]
  have hord : K.order - altNum 3 K = 3 := by rw [completeUniform_fin_order, halt]
  have hsInf_alt :
      sInf ((fun A : Finset ℕ ↦ (A.card : ℕ∞)) ''
        {A : Finset ℕ | K.order - altNum 3 K ≤ ∑ a ∈ A, witnessTau a}) = 2 := by
    refine le_antisymm ?_ ?_
    · have hsum0 : 3 ≤ ∑ a ∈ ({0, 1} : Finset ℕ), witnessTau a := by
        rw [Finset.sum_pair Nat.zero_ne_one, witnessTau_zero, witnessTau_one]
      have hcard0 : (({0, 1} : Finset ℕ).card : ℕ∞) = 2 := by
        rw [Finset.card_pair Nat.zero_ne_one, Nat.cast_ofNat]
      exact hcard0 ▸ sInf_le ⟨{0, 1}, by rw [hord]; exact hsum0, rfl⟩
    · refine le_sInf ?_
      rintro _ ⟨A, hA, rfl⟩
      rw [hord] at hA
      change 3 ≤ ∑ a ∈ A, witnessTau a at hA
      have hle_two : ∀ a : ℕ, witnessTau a ≤ 2 := fun a ↦ by
        rcases a with _ | _ | m
        · rw [witnessTau_zero]
        · rw [witnessTau_one]; omega
        · rw [witnessTau_add_two]; omega
      have hsum_le : ∑ a ∈ A, witnessTau a ≤ 2 * A.card := by
        calc
          ∑ a ∈ A, witnessTau a ≤ ∑ _ ∈ A, 2 := Finset.sum_le_sum fun a _ ↦ hle_two a
          _ = 2 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have h2 : (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) := Nat.cast_ofNat.symm
      dsimp only
      exact h2 ▸ Nat.cast_le.mpr (by omega : 2 ≤ A.card)
  have hsInf_ecd :
      sInf ((fun A : Finset ℕ ↦ (A.card : ℕ∞)) ''
        {A : Finset ℕ | K.equitableColorabilityDefect 3 ≤ ∑ a ∈ A, witnessTau a}) = 2 := by
    rw [hecd, ← hord]
    exact hsInf_alt
  have hchiM : matchingChromaticNum witnessTau K = 2 := by
    rw [matchingChromaticNum_completeUniform_eq_altNum (by omega) (by omega) (by omega)
      hfreq hrange]
    exact hsInf_alt
  have hadm : IsTauAdmissible witnessTau K :=
    matchingChromaticNum_ne_top_iff_isTauAdmissible.mp (hchiM ▸ ENat.natCast_ne_top 2)
  have hrem1 := (remark_kneser_special_case (r := 3) (by omega) K).1
  have hnum2 : (((3 + (3 - 1) - 1) / (3 - 1) : ℕ) : ℕ∞) = 2 := by
    rw [show (3 + (3 - 1) - 1) / (3 - 1) = 2 from rfl, Nat.cast_ofNat]
  have hrem2 :
      sInf ((fun A : Finset ℕ ↦ (A.card : ℕ∞)) ''
        {A : Finset ℕ | K.order - altNum 3 K ≤ ∑ _ ∈ A, (3 - 1)}) = 2 := by
    rw [(remark_kneser_special_case (r := 3) (by omega) K).2, hord]
    exact hnum2
  have hkneser : (2 : ℕ∞) ≤ (K.kneserHypergraph 3).chromaticNumber := by
    have hge := chromaticNum_kneserHypergraph_ge 3 (by omega) K hV hne
    rw [hord] at hge
    exact hnum2.symm ▸ hge
  exact ⟨hfreq, hrange, hadm, hV, hne, hE, halt, hecd, hchiM, hsInf_alt, hsInf_ecd, hrem1, hrem2,
    hkneser⟩

/-- Concrete `3`-color-frequency mapping on the nontrivial finite color type `Fin 3`, given by
`![1, 2, 2]`. -/
@[expose] def witnessFinTau : Fin 3 → ℕ := ![1, 2, 2]

lemma witnessFinTau_def : witnessFinTau = ![1, 2, 2] := rfl

@[simp]
theorem witnessFinTau_zero : witnessFinTau 0 = 1 := rfl

@[simp]
theorem witnessFinTau_one : witnessFinTau 1 = 2 := rfl

@[simp]
theorem witnessFinTau_two : witnessFinTau 2 = 2 := rfl

/-- Joint non-vacuity witness on `Hypergraph.completeUniform (Fin 7) 2` (`n = 7`, `k = 2`, `r = 3`)
with nontrivial finite color type `Fin 3` and `witnessFinTau = ![1, 2, 2]`, exhibiting
`alt_3(K_7^2) = 3`, `ecd^3(K_7^2) = 4`, and `matchingChromaticNum witnessFinTau K_7^2 = 2`. -/
theorem joint_witness_finite_colors :
    IsColorFreq 3 witnessFinTau ∧
    (2 : ℕ) ∈ Set.range witnessFinTau ∧
    IsTauAdmissible witnessFinTau (Hypergraph.completeUniform (Fin 7) 2) ∧
    V(Hypergraph.completeUniform (Fin 7) 2).Finite ∧
    (Hypergraph.completeUniform (Fin 7) 2).HasNonemptyEdges ∧
    E(Hypergraph.completeUniform (Fin 7) 2).Nonempty ∧
    altNum 3 (Hypergraph.completeUniform (Fin 7) 2) = 3 ∧
    (Hypergraph.completeUniform (Fin 7) 2).equitableColorabilityDefect 3 = 4 ∧
    matchingChromaticNum witnessFinTau (Hypergraph.completeUniform (Fin 7) 2) = 2 ∧
    sInf ((fun A : Finset (Fin 3) ↦ (A.card : ℕ∞)) ''
      {A : Finset (Fin 3) |
        (Hypergraph.completeUniform (Fin 7) 2).order -
          altNum 3 (Hypergraph.completeUniform (Fin 7) 2) ≤ ∑ a ∈ A, witnessFinTau a}) = 2 ∧
    sInf ((fun A : Finset (Fin 3) ↦ (A.card : ℕ∞)) ''
      {A : Finset (Fin 3) |
        (Hypergraph.completeUniform (Fin 7) 2).equitableColorabilityDefect 3 ≤
          ∑ a ∈ A, witnessFinTau a}) = 2 := by
  let K := Hypergraph.completeUniform (Fin 7) 2
  have hfreq : IsColorFreq 3 witnessFinTau := by
    rw [isColorFreq_iff]
    intro a
    rcases a with ⟨_ | _ | _ | m, hm⟩
    · rw [show (⟨0, hm⟩ : Fin 3) = 0 from rfl, witnessFinTau_zero]; omega
    · rw [show (⟨1, hm⟩ : Fin 3) = 1 from rfl, witnessFinTau_one]; omega
    · rw [show (⟨2, hm⟩ : Fin 3) = 2 from rfl, witnessFinTau_two]; omega
    · omega
  have hrange : (2 : ℕ) ∈ Set.range witnessFinTau := ⟨1, rfl⟩
  have hV : V(K).Finite := finite_completeUniform_fin_vertexSet 7 2
  have hne : K.HasNonemptyEdges := Hypergraph.hasNonemptyEdges_completeUniform (Fin 7) (by omega)
  have hE : E(K).Nonempty := completeUniform_fin_edgeSet_nonempty_iff.mpr (by omega)
  have halt : altNum 3 K = 3 := altNum_completeUniform_eq (by omega) (by omega) (by omega)
  have hecd : K.equitableColorabilityDefect 3 = 4 := by
    rw [Hypergraph.equitableColorabilityDefect_completeUniform (by omega) (by omega),
      Fintype.card_fin]
  have hord : K.order - altNum 3 K = 4 := by rw [completeUniform_fin_order, halt]
  have hne12 : (1 : Fin 3) ≠ 2 := fun h ↦ by cases congrArg Fin.val h
  have hsInf_alt :
      sInf ((fun A : Finset (Fin 3) ↦ (A.card : ℕ∞)) ''
        {A : Finset (Fin 3) | K.order - altNum 3 K ≤ ∑ a ∈ A, witnessFinTau a}) = 2 := by
    refine le_antisymm ?_ ?_
    · have hsum0 : 4 ≤ ∑ a ∈ ({1, 2} : Finset (Fin 3)), witnessFinTau a := by
        rw [Finset.sum_pair hne12, witnessFinTau_one, witnessFinTau_two]
      have hcard0 : (({1, 2} : Finset (Fin 3)).card : ℕ∞) = 2 := by
        rw [Finset.card_pair hne12, Nat.cast_ofNat]
      exact hcard0 ▸ sInf_le ⟨{1, 2}, by rw [hord]; exact hsum0, rfl⟩
    · refine le_sInf ?_
      rintro _ ⟨A, hA, rfl⟩
      rw [hord] at hA
      change 4 ≤ ∑ a ∈ A, witnessFinTau a at hA
      have hle_two : ∀ a : Fin 3, witnessFinTau a ≤ 2 := fun a ↦ by
        rcases a with ⟨_ | _ | _ | m, hm⟩
        · rw [show (⟨0, hm⟩ : Fin 3) = 0 from rfl, witnessFinTau_zero]; omega
        · rw [show (⟨1, hm⟩ : Fin 3) = 1 from rfl, witnessFinTau_one]
        · rw [show (⟨2, hm⟩ : Fin 3) = 2 from rfl, witnessFinTau_two]
        · omega
      have hsum_le : ∑ a ∈ A, witnessFinTau a ≤ 2 * A.card := by
        calc
          ∑ a ∈ A, witnessFinTau a ≤ ∑ _ ∈ A, 2 := Finset.sum_le_sum fun a _ ↦ hle_two a
          _ = 2 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have h2 : (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) := Nat.cast_ofNat.symm
      dsimp only
      exact h2 ▸ Nat.cast_le.mpr (by omega : 2 ≤ A.card)
  have hsInf_ecd :
      sInf ((fun A : Finset (Fin 3) ↦ (A.card : ℕ∞)) ''
        {A : Finset (Fin 3) | K.equitableColorabilityDefect 3 ≤ ∑ a ∈ A, witnessFinTau a}) = 2 := by
    rw [hecd, ← hord]
    exact hsInf_alt
  have hchiM : matchingChromaticNum witnessFinTau K = 2 := by
    rw [matchingChromaticNum_completeUniform_eq_altNum (by omega) (by omega) (by omega)
      hfreq hrange]
    exact hsInf_alt
  have hadm : IsTauAdmissible witnessFinTau K :=
    matchingChromaticNum_ne_top_iff_isTauAdmissible.mp (hchiM ▸ ENat.natCast_ne_top 2)
  exact ⟨hfreq, hrange, hadm, hV, hne, hE, halt, hecd, hchiM, hsInf_alt, hsInf_ecd⟩

end ConcreteJointWitnesses

end Papers.arxiv_2101_04701

end
