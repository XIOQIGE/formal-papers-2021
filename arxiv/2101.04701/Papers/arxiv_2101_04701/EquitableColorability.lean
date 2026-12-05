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

public import PaperLib.Combinatorics.Hypergraph.EquitableDefect
public import Papers.arxiv_2101_04701.MatchingChromatic

/-!
# Equitable Colorability Defect Bounds for Matching Chromatic Numbers

This module formalizes Section 3 (``) of Shaebani and Alishahi,
*Frequency-Constrained Edge Coloring of Hypergraphs* (`arXiv:2101.04701v2`), establishing
equitable colorability defect lower bounds for the `τ`-matching chromatic number `χ_M(τ, H)`:

- **Classical and equitable defect comparisons** (`Frequency.tex`, lines 252–298): recalls of the
  Lovász–Kneser formula (`kneser_lovasz_chromaticNumber`), the Alon–Frankl–Lovász formula
  (`erdos_alonFranklLovasz_chromaticNumber`), Dol'nikov–Kříž's bound
  (`dolnikov_kriz_chromaticNumber_ge`), and Abyazi Sani–Alishahi's bound
  (`abyaziSani_alishahi_chromaticNumber_ge`), together with
  `ceil_colorabilityDefect_le_ceil_equitableColorabilityDefect`,
  `colorabilityDefect_le_order_sub_altNum`, and `ceil_colorabilityDefect_le_ceil_order_sub_altNum`.
- **Hatch-hypergraph equitable defect bound** (`hatchHypergraph_equitableColorabilityDefect_ge`,
  `Frequency.tex`, lines 331–334): eliminating every singleton hyperedge `{Sum.inr x}` from
  `hatchHypergraph H r A τ` forces all added vertices to be deleted, yielding
  `(hatchHypergraph H r A τ).order - H.order + H.equitableColorabilityDefect r ≤
    (hatchHypergraph H r A τ).equitableColorabilityDefect r`.
- **Theorem 3 (``, `Frequency.tex`, lines 300–348)**:
  `matchingChromaticNum_ge_ecd`, `matchingChromaticNum_ge_ecd_of_isTauAdmissible`, and the
  nonempty-palette refinement `matchingChromaticNum_ge_ecd_nonempty`, together with the derivation
  `ceil_equitableColorabilityDefect_div_le_chromaticNumber_of_matching` of Abyazi Sani–Alishahi's
  inequality (`Frequency.tex`, lines 295–298) at `C := ℕ`, `τ _ := r - 1`.

## Main declarations

- `erdos_alonFranklLovasz_chromaticNumber`, `kneser_lovasz_chromaticNumber`,
  `dolnikov_kriz_chromaticNumber_ge`, `abyaziSani_alishahi_chromaticNumber_ge`,
  `kneser_completeUniform_eq_ceil_colorabilityDefect`,
  `kneser_completeUniform_eq_ceil_equitableColorabilityDefect`: Kneser chromatic recalls.
- `ceil_colorabilityDefect_le_ceil_equitableColorabilityDefect`,
  `colorabilityDefect_le_order_sub_altNum`, `ceil_colorabilityDefect_le_ceil_order_sub_altNum`:
  comparisons among `cd^r(H)`, `ecd^r(H)`, and `H.order - alt_r(H)`.
- `hatchHypergraph_equitableColorabilityDefect_ge`: equitable defect bound on `hatchHypergraph`.
- `matchingChromaticNum_ge_ecd`, `matchingChromaticNum_ge_ecd_of_isTauAdmissible`,
  `matchingChromaticNum_ge_ecd_nonempty`,
  `ceil_equitableColorabilityDefect_div_le_chromaticNumber_of_matching`: **Theorem 3
  (``)** and its consequences.

## Source correspondence

- Section 3 (`Frequency.tex`, lines 244–349):
  - Lines 252–286: `kneser_lovasz_chromaticNumber`, `erdos_alonFranklLovasz_chromaticNumber`,
    `dolnikov_kriz_chromaticNumber_ge`, `abyaziSani_alishahi_chromaticNumber_ge`,
    `kneser_completeUniform_eq_ceil_colorabilityDefect`,
    `kneser_completeUniform_eq_ceil_equitableColorabilityDefect`,
    `ceil_colorabilityDefect_le_ceil_equitableColorabilityDefect`,
    `colorabilityDefect_le_order_sub_altNum`, `ceil_colorabilityDefect_le_ceil_order_sub_altNum`.
  - Lines 295–298: `ceil_equitableColorabilityDefect_div_le_chromaticNumber_of_matching`.
  - Lines 300–344 (``): `hatchHypergraph_equitableColorabilityDefect_ge`,
    `matchingChromaticNum_ge_ecd`, `matchingChromaticNum_ge_ecd_of_isTauAdmissible`.
  - Lines 346–348: `matchingChromaticNum_ge_ecd_nonempty`.

## Formalization notes

- All results follow the paper's standing finite-hypergraph conventions (`V(H).Finite` and
  `H.HasNonemptyEdges`).
- The cited literature remark on lines 287–291 noting that `⌈(|V(H)| - alt_r(H)) / (r - 1)⌉` and
  `⌈ecd^r(H) / (r - 1)⌉` are incomparable across hypergraphs is a background reference to
  Abyazi Sani–Alishahi (2018).
-/

public section

open scoped Finset

namespace Papers.arxiv_2101_04701

open Hypergraph

section LiteratureRecallsAndComparisons

private lemma ceil_div_sub_one_le_iff {d r k : ℕ} (hr : 2 ≤ r) :
    ⌈(d : ℚ) / ((r : ℚ) - 1)⌉₊ ≤ k ↔ d ≤ (r - 1) * k := by
  have hrpos : (0 : ℚ) < (r : ℚ) - 1 := by
    exact_mod_cast (show (0 : ℤ) < (r : ℤ) - 1 by omega)
  rw [Nat.ceil_le, div_le_iff₀ hrpos]
  have hcast : (((r - 1) * k : ℕ) : ℚ) = (k : ℚ) * ((r : ℚ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, mul_comm]
  rw [← hcast, Nat.cast_le]

private lemma ceil_div_sub_one_eq_nat_ceil_div {d r : ℕ} (hr : 2 ≤ r) :
    ⌈(d : ℚ) / ((r : ℚ) - 1)⌉₊ = (d + (r - 1) - 1) / (r - 1) := by
  apply le_antisymm
  · rw [ceil_div_sub_one_le_iff hr]
    have hlt : d + (r - 1) - 1 < (r - 1) * ((d + (r - 1) - 1) / (r - 1) + 1) :=
      Nat.lt_mul_div_succ _ (by omega)
    rw [Nat.mul_succ] at hlt
    omega
  · have hmul : d ≤ (r - 1) * ⌈(d : ℚ) / ((r : ℚ) - 1)⌉₊ :=
      (ceil_div_sub_one_le_iff hr).mp le_rfl
    have hlt : d + (r - 1) - 1 < (r - 1) * (⌈(d : ℚ) / ((r : ℚ) - 1)⌉₊ + 1) := by
      rw [Nat.mul_succ]
      omega
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)

/-- **Alon–Frankl–Lovász theorem** for complete uniform hypergraphs `K_n^k`:
for `2 ≤ r`, `1 ≤ k`, and `r * (k - 1) + 1 ≤ n`,
`χ(KG^r(K_n^k)) = ⌈(n - r * (k - 1)) / (r - 1)⌉`. -/
theorem erdos_alonFranklLovasz_chromaticNumber {n k r : ℕ}
    (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r * (k - 1) + 1 ≤ n) :
    ((Hypergraph.completeUniform (Fin n) k).kneserHypergraph r).chromaticNumber =
      (⌈((n - r * (k - 1) : ℕ) : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) := by
  have h := Hypergraph.chromaticNumber_kneserHypergraph_completeUniform
    (V := Fin n) hr hk ((Fintype.card_fin n).symm ▸ hn)
  rwa [Fintype.card_fin] at h

/-- **Kneser–Lovász theorem** for `r = 2`: for `1 ≤ k` and `2 * k - 1 ≤ n`,
`χ(KG^2(K_n^k)) = n - 2 * (k - 1)`. -/
theorem kneser_lovasz_chromaticNumber {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k - 1 ≤ n) :
    ((Hypergraph.completeUniform (Fin n) k).kneserHypergraph 2).chromaticNumber =
      ((n - 2 * (k - 1) : ℕ) : ℕ∞) := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · have hsub : 2 * k - 1 - 2 * (k - 1) = 1 := by omega
    rw [hsub, Nat.cast_one, Hypergraph.chromaticNumber_kneserHypergraph_eq_one_iff]
    refine ⟨completeUniform_fin_edgeSet_nonempty_iff.mpr (by omega), ?_⟩
    intro F hFE hFfin hFcard hFdisj
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := (Set.one_lt_ncard hFfin).mp (by omega : 1 < F.ncard)
    have hdisj := hFdisj he₁ he₂ hne
    have he₁_card : e₁.ncard = k := mem_completeUniform_fin_edgeSet_iff.mp (hFE he₁)
    have he₂_card : e₂.ncard = k := mem_completeUniform_fin_edgeSet_iff.mp (hFE he₂)
    have hunion_le : (e₁ ∪ e₂).ncard ≤ 2 * k - 1 := by
      calc
        (e₁ ∪ e₂).ncard ≤ (Set.univ : Set (Fin (2 * k - 1))).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        _ = 2 * k - 1 := by rw [Set.ncard_univ, Nat.card_fin]
    have hsum_card : e₁.ncard + e₂.ncard ≤ 2 * k - 1 := by
      rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
      exact hunion_le
    rw [he₁_card, he₂_card] at hsum_card
    omega
  · have h := Hypergraph.chromaticNumber_kneserHypergraph_completeUniform
      (V := Fin n) (r := 2) (k := k) le_rfl hk
      ((Fintype.card_fin n).symm ▸ (by omega : 2 * (k - 1) + 1 ≤ n))
    simp only [Fintype.card_fin] at h
    rw [h, Nat.cast_ofNat, show ((2 : ℚ) - 1) = 1 by norm_num, div_one, Nat.ceil_natCast]

/-- **Dol'nikov–Kříž colorability-defect lower bound**: for `2 ≤ r`, finite `V(H)`, and nonempty
hyperedges, `(⌈cd^r(H) / (r - 1)⌉₊ : ℕ∞) ≤ χ(KG^r(H))`. -/
theorem dolnikov_kriz_chromaticNumber_ge {V : Type*} {H : Hypergraph V} {r : ℕ}
    (hr : 2 ≤ r) (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    (⌈(H.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
      (H.kneserHypergraph r).chromaticNumber :=
  Hypergraph.ceil_colorabilityDefect_div_le_chromaticNumber hr hV hne

/-- **Abyazi Sani–Alishahi equitable colorability-defect lower bound**: for `2 ≤ r`, finite
`V(H)`, and nonempty hyperedges, `(⌈ecd^r(H) / (r - 1)⌉₊ : ℕ∞) ≤ χ(KG^r(H))`. -/
theorem abyaziSani_alishahi_chromaticNumber_ge {V : Type*} {H : Hypergraph V} {r : ℕ}
    (hr : 2 ≤ r) (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    (⌈(H.equitableColorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
      (H.kneserHypergraph r).chromaticNumber :=
  Hypergraph.ceil_equitableColorabilityDefect_div_le_chromaticNumber hr hV hne

/-- Sharpness of the Dol'nikov–Kříž bound on complete uniform hypergraphs `K_n^k` for `2 ≤ r`,
`1 ≤ k`, and `r * (k - 1) + 1 ≤ n`. -/
theorem kneser_completeUniform_eq_ceil_colorabilityDefect {n k r : ℕ}
    (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r * (k - 1) + 1 ≤ n) :
    ((Hypergraph.completeUniform (Fin n) k).kneserHypergraph r).chromaticNumber =
      (⌈((Hypergraph.completeUniform (Fin n) k).colorabilityDefect r : ℚ) /
        ((r : ℚ) - 1)⌉₊ : ℕ∞) := by
  rw [erdos_alonFranklLovasz_chromaticNumber hr hk hn,
    Hypergraph.colorabilityDefect_completeUniform hk (by omega : 1 ≤ r), Fintype.card_fin]

/-- Sharpness of the Abyazi Sani–Alishahi equitable bound on complete uniform hypergraphs `K_n^k`
for `2 ≤ r`, `1 ≤ k`, and `r * (k - 1) + 1 ≤ n`. -/
theorem kneser_completeUniform_eq_ceil_equitableColorabilityDefect {n k r : ℕ}
    (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r * (k - 1) + 1 ≤ n) :
    ((Hypergraph.completeUniform (Fin n) k).kneserHypergraph r).chromaticNumber =
      (⌈((Hypergraph.completeUniform (Fin n) k).equitableColorabilityDefect r : ℚ) /
        ((r : ℚ) - 1)⌉₊ : ℕ∞) := by
  rw [erdos_alonFranklLovasz_chromaticNumber hr hk hn,
    Hypergraph.equitableColorabilityDefect_completeUniform hk (by omega : 1 ≤ r), Fintype.card_fin]

/-- Comparison between the classical and equitable colorability-defect lower bounds:
`⌈cd^r(H) / (r - 1)⌉ ≤ ⌈ecd^r(H) / (r - 1)⌉` for `2 ≤ r` and `H.HasNonemptyEdges`. -/
theorem ceil_colorabilityDefect_le_ceil_equitableColorabilityDefect {V : Type*}
    {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r) (hne : H.HasNonemptyEdges) :
    ⌈(H.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ ≤
      ⌈(H.equitableColorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ := by
  rw [ceil_div_sub_one_le_iff hr]
  exact (Hypergraph.colorabilityDefect_le_equitableColorabilityDefect hne r).trans
    ((ceil_div_sub_one_le_iff hr).mp le_rfl)

/-- Comparison between the classical colorability defect and alternation number: for `1 ≤ r`,
finite `V(H)`, and nonempty hyperedges, `cd^r(H) ≤ H.order - alt_r(H)`. -/
theorem colorabilityDefect_le_order_sub_altNum {V : Type*} {r : ℕ} (hr : 1 ≤ r)
    {H : Hypergraph V} (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    H.colorabilityDefect r ≤ H.order - altNum r H := by
  classical
  have hne_r : NeZero r := ⟨by omega⟩
  obtain ⟨σ, hσ⟩ := exists_bijection_altNumAt_eq_altNum r hV
  let σV : Fin H.order → V := Subtype.val ∘ σ
  have hσV_inj : Function.Injective σV := Subtype.val_injective.comp σ.injective
  obtain ⟨X, hX_empty, hX_alt⟩ := exists_alt_eq_altNumAt r hne σV
  have halt_eq : altNum r H = ZpVec.alt X := hσ.symm.trans hX_alt.symm
  let U_idx : Set (Fin H.order) := {j : Fin H.order | X j ≠ 0}
  let U : Set V := σV '' U_idx
  have hUV : U ⊆ V(H) := by
    rintro _ ⟨j, -, rfl⟩
    exact (σ j).2
  have hhex : ∀ v : V(H.induce U), ∃ j : Fin H.order, X j ≠ 0 ∧ σV j = v.1 := by
    intro v
    exact v.2.2
  let idx : V(H.induce U) → Fin H.order := fun v ↦ (hhex v).choose
  have hidx_nz : ∀ v : V(H.induce U), X (idx v) ≠ 0 := fun v ↦ (hhex v).choose_spec.1
  have hidx_eq : ∀ v : V(H.induce U), σV (idx v) = v.1 := fun v ↦ (hhex v).choose_spec.2
  let c : V(H.induce U) → Fin r := fun v ↦
    ⟨(Multiplicative.toAdd (WithZero.unzero (hidx_nz v))).val,
      @ZMod.val_lt r hne_r _⟩
  have hcol : (H.induce U).Colorable r := by
    refine Hypergraph.colorable_iff.mpr ⟨c, fun e he ↦ ?_⟩
    obtain ⟨heH, heU⟩ := mem_induce_edgeSet_iff.mp he
    obtain ⟨u₀, hu₀e⟩ := (hasNonemptyEdges_def H).mp hne e heH
    let u : V(H.induce U) := ⟨u₀, H.mem_vertexSet_of_mem_edgeSet heH hu₀e, heU hu₀e⟩
    let ε : Multiplicative (ZMod r) := WithZero.unzero (hidx_nz u)
    by_contra hno
    push Not at hno
    have he_sub : e ⊆ σV '' ZpVec.levelSet X ε := by
      intro x hxe
      let v : V(H.induce U) := ⟨x, H.mem_vertexSet_of_mem_edgeSet heH hxe, heU hxe⟩
      have hcv : c v = c u := hno v hxe u hu₀e
      have hval : (Multiplicative.toAdd (WithZero.unzero (hidx_nz v))).val =
          (Multiplicative.toAdd ε).val := congrArg Fin.val hcv
      have hz : Multiplicative.toAdd (WithZero.unzero (hidx_nz v)) = Multiplicative.toAdd ε := by
        rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd (WithZero.unzero (hidx_nz v))),
          ← ZMod.natCast_zmod_val (Multiplicative.toAdd ε), hval]
      have hε : WithZero.unzero (hidx_nz v) = ε := Multiplicative.toAdd.injective hz
      have hX_mem : idx v ∈ ZpVec.levelSet X ε := by
        rw [ZpVec.mem_levelSet, ← hε]
        exact (WithZero.coe_unzero (hidx_nz v)).symm
      exact ⟨idx v, hX_mem, hidx_eq v⟩
    have he_ind : e ∈ E(H.induce (σV '' ZpVec.levelSet X ε)) :=
      mem_induce_edgeSet_iff.mpr ⟨heH, he_sub⟩
    rw [hX_empty ε] at he_ind
    exact he_ind
  have hdel : (H.deleteVertices (V(H) \ U)).Colorable r := by
    rwa [Hypergraph.deleteVertices_sdiff_eq_induce]
  have hcd_le : H.colorabilityDefect r ≤ (V(H) \ U).ncard :=
    Hypergraph.colorabilityDefect_le_ncard_of_colorable Set.sdiff_subset hdel
  have hU_card : U.ncard = U_idx.ncard := Set.ncard_image_of_injective _ hσV_inj
  have halt_le_U : altNum r H ≤ U.ncard := by
    rw [halt_eq, hU_card]
    exact ZpVec.alt_le_ncard_support X
  rw [Set.ncard_sdiff' hUV hV, ← order_def] at hcd_le
  omega

/-- Ceiling comparison between the classical colorability-defect bound and the alternation-number
bound: `⌈cd^r(H) / (r - 1)⌉ ≤ ⌈(H.order - alt_r(H)) / (r - 1)⌉` for `2 ≤ r`, finite `V(H)`,
and nonempty hyperedges. -/
theorem ceil_colorabilityDefect_le_ceil_order_sub_altNum {V : Type*} {r : ℕ} (hr : 2 ≤ r)
    {H : Hypergraph V} (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    ⌈(H.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ ≤
      ⌈((H.order - altNum r H : ℕ) : ℚ) / ((r : ℚ) - 1)⌉₊ := by
  rw [ceil_div_sub_one_le_iff hr]
  exact (colorabilityDefect_le_order_sub_altNum (by omega) hV hne).trans
    ((ceil_div_sub_one_le_iff hr).mp le_rfl)

end LiteratureRecallsAndComparisons

section EquitableMatchingChromaticBounds

/-- Any vertex subset witnessing `ecd^r(hatchHypergraph H r A τ)` must delete all added vertices
`Sum.inr x` (which carry singleton hyperedges) and at least `ecd^r(H)` vertices from `H`, so
`(hatchHypergraph H r A τ).order - H.order + H.equitableColorabilityDefect r ≤
  (hatchHypergraph H r A τ).equitableColorabilityDefect r`. -/
lemma hatchHypergraph_equitableColorabilityDefect_ge {V C : Type*} {H : Hypergraph V}
    (hV : V(H).Finite) (hne : H.HasNonemptyEdges) (r : ℕ) (A : Finset C) (τ : C → ℕ) :
    (hatchHypergraph H r A τ).order - H.order + H.equitableColorabilityDefect r ≤
      (hatchHypergraph H r A τ).equitableColorabilityDefect r := by
  let H' := hatchHypergraph H r A τ
  let S₀ := (Σ a : A, Fin (r - 1 - τ a))
  have hne' : H'.HasNonemptyEdges := hatchHypergraph_hasNonemptyEdges hne r A τ
  obtain ⟨S, hSV', hScard, heq⟩ :=
    Hypergraph.exists_subset_ncard_eq_equitableColorabilityDefect hne' r
  have hinr_mem : ∀ x : S₀, Sum.inr x ∈ S := by
    intro x
    by_contra hxS
    have hsing : ({Sum.inr x} : Set (V ⊕ S₀)) ∈ E(H'.deleteVertices S) := by
      refine mem_deleteVertices_edgeSet_iff.mpr
        ⟨mem_hatchHypergraph_edgeSet_iff.mpr (Or.inr ⟨x, rfl⟩), ?_⟩
      exact Set.disjoint_singleton_left.mpr hxS
    obtain ⟨c', hprop', _⟩ := Hypergraph.equitablyColorable_iff.mp heq
    obtain ⟨u, hu, v, hv, huv⟩ := hprop' {Sum.inr x} hsing
    have hu_eq : u = v := Subtype.ext
      ((Set.mem_singleton_iff.mp hu).trans (Set.mem_singleton_iff.mp hv).symm)
    exact huv (congrArg c' hu_eq)
  let T : Set V := Sum.inl ⁻¹' S
  have hTV : T ⊆ V(H) := by
    intro v hv
    have hv' : Sum.inl v ∈ V(H') := hSV' hv
    rw [hatchHypergraph_vertexSet] at hv'
    rcases hv' with ⟨w, hw, heq_w⟩ | ⟨x, -, heq_x⟩
    · exact (Sum.inl.inj heq_w) ▸ hw
    · exact (Sum.inr_ne_inl heq_x).elim
  have hS_eq : S = (Sum.inl '' T) ∪ (Sum.inr '' Set.univ) := by
    ext z
    constructor
    · intro hzS
      have hz' : z ∈ V(H') := hSV' hzS
      rw [hatchHypergraph_vertexSet] at hz'
      rcases hz' with ⟨v, -, rfl⟩ | ⟨x, -, rfl⟩
      · exact Or.inl ⟨v, hzS, rfl⟩
      · exact Or.inr ⟨x, Set.mem_univ _, rfl⟩
    · rintro (⟨v, hvT, rfl⟩ | ⟨x, -, rfl⟩)
      · exact hvT
      · exact hinr_mem x
  have hdisj_parts : Disjoint (Sum.inl '' T : Set (V ⊕ S₀)) (Sum.inr '' Set.univ) := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, -, rfl⟩ ⟨x, -, h⟩
    exact Sum.inl_ne_inr h.symm
  have hdisj_V : Disjoint (Sum.inl '' V(H) : Set (V ⊕ S₀)) (Sum.inr '' Set.univ) := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, -, rfl⟩ ⟨x, -, h⟩
    exact Sum.inl_ne_inr h.symm
  have hord_diff : (Sum.inr '' Set.univ : Set (V ⊕ S₀)).ncard = H'.order - H.order := by
    have h1 : H'.order = H.order + (Sum.inr '' Set.univ : Set (V ⊕ S₀)).ncard := by
      rw [order_def, hatchHypergraph_vertexSet,
        Set.ncard_union_eq hdisj_V (hV.image Sum.inl) (Set.finite_univ.image Sum.inr),
        Set.ncard_image_of_injective _ Sum.inl_injective, ← order_def]
    omega
  have hS_ncard : S.ncard = T.ncard + (H'.order - H.order) := by
    rw [hS_eq, Set.ncard_union_eq hdisj_parts ((hV.subset hTV).image Sum.inl)
      (Set.finite_univ.image Sum.inr), Set.ncard_image_of_injective _ Sum.inl_injective,
      hord_diff]
  have heqT : (H.deleteVertices T).EquitablyColorable r := by
    obtain ⟨c', hprop', hbal'⟩ := Hypergraph.equitablyColorable_iff.mp heq
    let φ_fun : V(H.deleteVertices T) → V(H'.deleteVertices S) := fun v ↦
      ⟨Sum.inl v.1, ⟨Or.inl ⟨v.1, v.2.1, rfl⟩, v.2.2⟩⟩
    have hφ_inj : Function.Injective φ_fun := fun v₁ v₂ h ↦
      Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
    have hφ_surj : Function.Surjective φ_fun := by
      intro w
      have hw' : w.1 ∈ V(H') := w.2.1
      rw [hatchHypergraph_vertexSet] at hw'
      rcases hw' with ⟨v, hvH, hvw⟩ | ⟨x, -, hxw⟩
      · have hvT : v ∉ T := fun hvT ↦ w.2.2 (hvw ▸ hvT)
        exact ⟨⟨v, hvH, hvT⟩, Subtype.ext hvw⟩
      · exact (w.2.2 (hxw ▸ hinr_mem x)).elim
    let φ : V(H.deleteVertices T) ≃ V(H'.deleteVertices S) :=
      Equiv.ofBijective φ_fun ⟨hφ_inj, hφ_surj⟩
    let c : V(H.deleteVertices T) → Fin r := fun v ↦ c' (φ v)
    refine Hypergraph.equitablyColorable_iff.mpr ⟨c, fun e he ↦ ?_, fun i j ↦ ?_⟩
    · obtain ⟨heH, heT⟩ := mem_deleteVertices_edgeSet_iff.mp he
      have heS : Disjoint (Sum.inl '' e : Set (V ⊕ S₀)) S := by
        rw [Set.disjoint_left]
        rintro _ ⟨v, hve, rfl⟩ hvS
        exact Set.disjoint_left.mp heT hve hvS
      have he' : Sum.inl '' e ∈ E(H'.deleteVertices S) :=
        mem_deleteVertices_edgeSet_iff.mpr
          ⟨mem_hatchHypergraph_edgeSet_iff.mpr (Or.inl ⟨e, heH, rfl⟩), heS⟩
      obtain ⟨u', hu', v', hv', huv'⟩ := hprop' (Sum.inl '' e) he'
      obtain ⟨u₀, hu₀e, hu₀eq⟩ := hu'
      obtain ⟨v₀, hv₀e, hv₀eq⟩ := hv'
      let u := φ.symm u'
      let v := φ.symm v'
      have hu_val : u.1 = u₀ := by
        have h1 : Sum.inl u.1 = (φ u).1 := rfl
        rw [φ.apply_symm_apply] at h1
        exact Sum.inl.inj (h1.trans hu₀eq.symm)
      have hv_val : v.1 = v₀ := by
        have h1 : Sum.inl v.1 = (φ v).1 := rfl
        rw [φ.apply_symm_apply] at h1
        exact Sum.inl.inj (h1.trans hv₀eq.symm)
      refine ⟨u, hu_val ▸ hu₀e, v, hv_val ▸ hv₀e, fun hEq ↦ huv' ?_⟩
      change c' (φ (φ.symm u')) = c' (φ (φ.symm v')) at hEq
      rw [φ.apply_symm_apply, φ.apply_symm_apply] at hEq
      exact hEq
    · have hfib : ∀ k : Fin r,
          {v : V(H.deleteVertices T) | c v = k}.encard =
            {w : V(H'.deleteVertices S) | c' w = k}.encard := by
        intro k
        rw [← φ.injective.encard_image]
        congr 1
        ext w
        simp only [Set.mem_image, Set.mem_ofPred_eq, c]
        exact ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ hv,
          fun hw ↦ ⟨φ.symm w, by rw [φ.apply_symm_apply]; exact hw, φ.apply_symm_apply w⟩⟩
      rw [hfib i, hfib j]
      exact hbal' i j
  have hecd_le := Hypergraph.equitableColorabilityDefect_le_ncard_of_equitablyColorable hTV heqT
  dsimp only [H'] at hScard hS_ncard
  omega

private lemma sum_ge_ecd_of_isMatchingColoring {V C : Type*} {r : ℕ} (hr : 2 ≤ r)
    {τ : C → ℕ} (hτ : IsColorFreq r τ) {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) {A : Finset C} {c : E(H) → C}
    (hc : IsMatchingColoring H (A : Set C) τ c) :
    H.equitableColorabilityDefect r ≤ ∑ a ∈ A, τ a := by
  have hchr_le :
      ((hatchHypergraph H r A τ).kneserHypergraph r).chromaticNumber ≤ (A.card : ℕ∞) :=
    chromaticNum_kneser_hatchHypergraph_le hr hτ hc
  have hchr_ge := Hypergraph.ceil_equitableColorabilityDefect_div_le_chromaticNumber
    hr (finite_hatchHypergraph_vertexSet hV r A τ) (hatchHypergraph_hasNonemptyEdges hne r A τ)
  have hceil_le :
      ⌈((hatchHypergraph H r A τ).equitableColorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ ≤
        A.card := by
    exact_mod_cast hchr_ge.trans hchr_le
  have hecd_le := (ceil_div_sub_one_le_iff hr).mp hceil_le
  have hhatch_ge := hatchHypergraph_equitableColorabilityDefect_ge hV hne r A τ
  have hord := hatchHypergraph_order hV r A τ
  have hsum_id : (∑ a ∈ A, τ a) + (∑ a ∈ A, (r - 1 - τ a)) = (r - 1) * A.card := by
    rw [← Finset.sum_add_distrib]
    have heach : ∀ a ∈ A, τ a + (r - 1 - τ a) = r - 1 := fun a _ ↦ by
      have := isColorFreq_iff.mp hτ a
      omega
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- Unconditional equitable colorability-defect lower bound for `matchingChromaticNum`: for `2 ≤ r`,
`r`-color-frequency `τ : C → ℕ`, finite `V(H)`, and nonempty hyperedges,
`sInf {|A| : A finite, ecd^r(H) ≤ ∑ a ∈ A, τ a} ≤ χ_M(τ, H)`. -/
theorem matchingChromaticNum_ge_ecd {V C : Type*} {r : ℕ} (hr : 2 ≤ r) {τ : C → ℕ}
    (hτ : IsColorFreq r τ) {H : Hypergraph V} (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    sInf ((fun A : Finset C ↦ (A.card : ℕ∞)) ''
      {A : Finset C | H.equitableColorabilityDefect r ≤ ∑ a ∈ A, τ a}) ≤
        matchingChromaticNum τ H := by
  refine le_sInf ?_
  rintro _ ⟨A, ⟨c, hc⟩, rfl⟩
  exact sInf_le ⟨A, sum_ge_ecd_of_isMatchingColoring hr hτ hV hne hc, rfl⟩

/-- **Shaebani–Alishahi equitable matching-chromatic theorem**: when `H` is `τ`-admissible
(`V(H).Finite`, `H.HasNonemptyEdges`, `2 ≤ r`), there exists `B : Finset C` with
`ecd^r(H) ≤ ∑ b ∈ B, τ b`, and `χ_M(τ, H)` is at least the minimum cardinality of such a finite
subset `A : Finset C`. -/
theorem matchingChromaticNum_ge_ecd_of_isTauAdmissible {V C : Type*} {r : ℕ} (hr : 2 ≤ r)
    {τ : C → ℕ} (hτ : IsColorFreq r τ) {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (hadm : IsTauAdmissible τ H) :
    (∃ B : Finset C, H.equitableColorabilityDefect r ≤ ∑ b ∈ B, τ b) ∧
      sInf ((fun A : Finset C ↦ (A.card : ℕ∞)) ''
        {A : Finset C | H.equitableColorabilityDefect r ≤ ∑ a ∈ A, τ a}) ≤
          matchingChromaticNum τ H := by
  refine ⟨?_, matchingChromaticNum_ge_ecd hr hτ hV hne⟩
  obtain ⟨B, _, -, hc, -⟩ := exists_min_isMatchingColoring_of_isTauAdmissible hadm
  exact ⟨B, sum_ge_ecd_of_isMatchingColoring hr hτ hV hne hc⟩

/-- Nonempty-palette refinement of the equitable matching-chromatic lower bound when
`E(H).Nonempty`, `V(H).Finite`, and `H.HasNonemptyEdges`. -/
theorem matchingChromaticNum_ge_ecd_nonempty {V C : Type*} {r : ℕ} (hr : 2 ≤ r) {τ : C → ℕ}
    (hτ : IsColorFreq r τ) {H : Hypergraph V} (hV : V(H).Finite) (hne : H.HasNonemptyEdges)
    (hE : E(H).Nonempty) :
    sInf ((fun A : Finset C ↦ (A.card : ℕ∞)) ''
      {A : Finset C | A.Nonempty ∧ H.equitableColorabilityDefect r ≤ ∑ a ∈ A, τ a}) ≤
        matchingChromaticNum τ H := by
  refine le_sInf ?_
  rintro _ ⟨A, ⟨c, hc⟩, rfl⟩
  obtain ⟨e₀, he₀⟩ := hE
  have hA_ne : A.Nonempty := ⟨c ⟨e₀, he₀⟩, (isMatchingColoring_iff.mp hc).1 ⟨e₀, he₀⟩⟩
  exact sInf_le ⟨A, ⟨hA_ne, sum_ge_ecd_of_isMatchingColoring hr hτ hV hne hc⟩, rfl⟩

/-- Derivation of the Abyazi Sani–Alishahi inequality `(⌈ecd^r(H) / (r - 1)⌉₊ : ℕ∞) ≤ χ(KG^r(H))`
from the equitable matching-chromatic lower bound at `C := ℕ` and `τ _ := r - 1`. -/
theorem ceil_equitableColorabilityDefect_div_le_chromaticNumber_of_matching
    {V : Type*} {r : ℕ} (hr : 2 ≤ r) {H : Hypergraph V}
    (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    (⌈(H.equitableColorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
      (H.kneserHypergraph r).chromaticNumber := by
  have hτ : IsColorFreq r (fun _ : ℕ ↦ r - 1) := fun _ ↦ Nat.sub_lt (by omega) zero_lt_one
  have hge := matchingChromaticNum_ge_ecd hr hτ hV hne
  rw [matchingChromaticNum_const_nat_eq_chromaticNum_kneser hr H,
    ← nat_ceil_div_eq_sInf_finset_card (by omega : 1 ≤ r - 1),
    ← ceil_div_sub_one_eq_nat_ceil_div hr] at hge
  exact hge

end EquitableMatchingChromaticBounds

end Papers.arxiv_2101_04701

end
