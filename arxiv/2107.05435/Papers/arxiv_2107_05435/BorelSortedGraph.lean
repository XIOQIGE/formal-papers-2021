module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangjun Zhu, Yakun Zhao, Yijun Cui,
   "Freiman $t$-spread principal Borel ideals", arXiv:2107.05435,
   https://arxiv.org/abs/2107.05435. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Authors: Guangjun Zhu, Yakun Zhao, and Yijun Cui
- Title: "Freiman t-spread principal Borel ideals"
- Source: arXiv:2107.05435 (v1), https://arxiv.org/abs/2107.05435
- Copyright (c) 2021 Guangjun Zhu, Yakun Zhao, and Yijun Cui. Retained under CC BY 4.0.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "as-is" without warranties of any kind (CC BY 4.0, Section 5).
- Adaptation notice: AI-generated Lean 4 formalization adapted/modified from the source preprint.
- Non-endorsement notice: Adaptation does not imply endorsement by the original authors/licensor.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.RingTheory.SortableIdeal.PrincipalBorel
public import PaperLib.RingTheory.SortableIdeal.Sorting
public import PaperLib.RingTheory.SortableIdeal.TSpread
public import Papers.arxiv_2107_05435.CycleObstruction

/-!
# Sorted Graphs of `t`-Spread Principal Borel Ideals

For a `t`-spread variable tuple `idx : Fin d → Fin n` (`1 ≤ t`) and its associated monic monomial
`u = tupleMonomial R idx` in `MvPolynomial (Fin n) R` over a nontrivial commutative semiring `R`,
this module analyzes the combinatorial structure and chordality of the sorted graph
`sortedGraph (tSpreadBorel t u)` of the `t`-spread principal Borel ideal `B_t(u)`, formalizing the
complete-graph, chordal-partition, and induced-`4`-cycle characterizations for degree `1`,
minimal-prefix tuples, degree `2`, and degree `d ≥ 3` with initial index `(idx 0).val = 1` or
`(idx 0).val ≥ 2` from Guangjun Zhu, Yakun Zhao, and Yijun Cui, *"Freiman `t`-spread principal
Borel ideals"* (`arXiv:2107.05435v1`).

## Main declarations

- `Papers.arxiv_2107_05435.sortedGraph_tSpreadBorel_tupleMonomial_fin_one_eq_top`,
  `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_fin_one`,
  `Papers.arxiv_2107_05435.sortedGraph_tSpreadBorel_eq_top_of_init_eq_mul`,
  `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_of_init_eq_mul`: completeness and
  chordality for degree `1` and for tuples matching the minimal `t`-spread prefix `j * t` on
  `{0, …, d - 2}`.
- `Papers.arxiv_2107_05435.cycleFourEmbeddingTSpreadBorelDegTwoOne`,
  `Papers.arxiv_2107_05435.cycleFourEmbeddingTSpreadBorelDegTwoOfLt`,
  `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_degTwo_iff`,
  `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_degTwo_one_iff`,
  `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_degTwo_of_two_le_iff`: induced
  `4`-cycles and exact chordality characterizations in degree `2`.
- `Papers.arxiv_2107_05435.sortedGraph_tSpreadBorel_eq_top_of_eq_mul_add_one`,
  `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_of_eq_mul_add_one`,
  `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_of_init_add_one_last_add_two`,
  `Papers.arxiv_2107_05435.cycleFourEmbeddingTSpreadBorelOfZeroEqOne`,
  `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_of_zero_eq_one_iff`,
  `Papers.arxiv_2107_05435.cycleFourEmbeddingTSpreadBorelOfTwoLeZero`,
  `Papers.arxiv_2107_05435.not_isChordal_sortedGraph_tSpreadBorel_of_two_le_zero`: degree `d ≥ 3`
  analysis for initial variable index `(idx 0).val = 1` and `(idx 0).val ≥ 2`.

## Source correspondence

Cites `main.tex` (`arXiv:2107.05435v1`, Section 2; 1-based paper
indices $i_{k+1} \in \{1, \dots, n\}$ correspond to 0-based `(idx k).val + 1` in `Fin n`):

- Degree-`1` discussion (`main.tex`, lines 348, 426):
  `Papers.arxiv_2107_05435.sortedGraph_tSpreadBorel_tupleMonomial_fin_one_eq_top`,
  `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_fin_one`.
- `` (Lemma 2.1):
  `Papers.arxiv_2107_05435.sortedGraph_tSpreadBorel_eq_top_of_init_eq_mul`,
  `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_of_init_eq_mul`.
- `` (Section 2, Theorem 2.2):
  `Papers.arxiv_2107_05435.cycleFourEmbeddingTSpreadBorelDegTwoOne`,
  `Papers.arxiv_2107_05435.cycleFourEmbeddingTSpreadBorelDegTwoOfLt`,
  `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_degTwo_iff`,
  `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_degTwo_one_iff`,
  `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_degTwo_of_two_le_iff`.
- `` (Theorem 2.3):
  `Papers.arxiv_2107_05435.sortedGraph_tSpreadBorel_eq_top_of_eq_mul_add_one`,
  `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_of_eq_mul_add_one`.
- `` (Theorem 2.4):
  `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_of_init_add_one_last_add_two`.
- `` (Theorem 2.5):
  `Papers.arxiv_2107_05435.cycleFourEmbeddingTSpreadBorelOfZeroEqOne`,
  `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_of_zero_eq_one_iff`,
  `Papers.arxiv_2107_05435.cycleFourEmbeddingTSpreadBorelOfTwoLeZero`,
  `Papers.arxiv_2107_05435.not_isChordal_sortedGraph_tSpreadBorel_of_two_le_zero`.

## Formalization Notes

- In `main.tex`, the summary classification theorem in the Introduction (also carrying the
  duplicate label ``) states in item `(2)` that for $d = 2$, $B_t(u)$ is Freiman iff
  $i_1 \le 2$, or $i_1 = 3$ and $i_2 = t + 3$, omitting $t \ge 2$ on the second disjunct; for
  $t = 1$, $u = x_3 x_4$ is not Freiman (its sorted graph contains the induced $4$-cycle
  $x_1 x_2 - x_2 x_3 - x_3 x_4 - x_1 x_4$), as accurately stated and proved in Section 2's
  Theorem 2.2 `(a)` and `(b)`.
-/

@[expose] public section

namespace Papers.arxiv_2107_05435

open Finsupp MvPolynomial SimpleGraph

/-! ### 1. Borel tuple and offset-cycle helpers -/

section BorelTupleHelpers
variable {d n t : ℕ}

private noncomputable def borelTuple {idx : Fin d → Fin n}
    (x : ↥(Fin.tSpreadBorelFinset t idx)) : Fin d → Fin n :=
  sortedTuple x.1 ∘ Fin.cast (Fin.degree_eq_of_mem_tSpreadBorelFinset x.2).symm

private lemma monotone_borelTuple {idx : Fin d → Fin n} (x : ↥(Fin.tSpreadBorelFinset t idx)) :
    Monotone (borelTuple x) :=
  fun _ _ hle ↦ monotone_sortedTuple x.1 (Fin.le_def.mpr hle)

private lemma tupleToExp_borelTuple {idx : Fin d → Fin n} (x : ↥(Fin.tSpreadBorelFinset t idx)) :
    tupleToExp (borelTuple x) = x.1 := by
  simp [borelTuple, tupleToExp_comp_cast]

private lemma borelTuple_spec {idx : Fin d → Fin n} (x : ↥(Fin.tSpreadBorelFinset t idx)) :
    Fin.IsTSpreadTuple t (borelTuple x) ∧ ∀ k : Fin d, borelTuple x k ≤ idx k := by
  obtain ⟨w, hw, hle, heq⟩ := Fin.mem_tSpreadBorelFinset_iff.mp x.2
  have hbw : borelTuple x = w := (tupleToExp_eq_iff_of_monotone
    (monotone_borelTuple x) hw.monotone).mp ((tupleToExp_borelTuple x).trans heq.symm)
  exact hbw ▸ ⟨hw, hle⟩

private lemma borelTuple_injective {idx : Fin d → Fin n} :
    Function.Injective (borelTuple (t := t) (idx := idx)) := fun x y h ↦
  Subtype.ext ((tupleToExp_borelTuple x).symm.trans (h ▸ tupleToExp_borelTuple y))

private noncomputable def borelVertex {idx : Fin d → Fin n} (w : Fin d → Fin n)
    (hw : Fin.IsTSpreadTuple t w) (hle : ∀ k : Fin d, w k ≤ idx k) :
    ↥(Fin.tSpreadBorelFinset t idx) :=
  ⟨tupleToExp w, Fin.mem_tSpreadBorelFinset_iff.mpr ⟨w, hw, hle, rfl⟩⟩

private noncomputable def borelCycleFourEmbedding {idx : Fin d → Fin n}
    {w₀ w₁ w₂ w₃ : Fin d → Fin n}
    (hw₀ : Fin.IsTSpreadTuple t w₀) (hle₀ : ∀ k, w₀ k ≤ idx k)
    (hw₁ : Fin.IsTSpreadTuple t w₁) (hle₁ : ∀ k, w₁ k ≤ idx k)
    (hw₂ : Fin.IsTSpreadTuple t w₂) (hle₂ : ∀ k, w₂ k ≤ idx k)
    (hw₃ : Fin.IsTSpreadTuple t w₃) (hle₃ : ∀ k, w₃ k ≤ idx k)
    (hne01 : w₀ ≠ w₁)
    (hs01 : IsSortedExpPair (tupleToExp w₀) (tupleToExp w₁))
    (hne12 : w₁ ≠ w₂)
    (hs12 : IsSortedExpPair (tupleToExp w₁) (tupleToExp w₂))
    (hne23 : w₂ ≠ w₃)
    (hs23 : IsSortedExpPair (tupleToExp w₂) (tupleToExp w₃))
    (hne30 : w₃ ≠ w₀)
    (hs30 : IsSortedExpPair (tupleToExp w₃) (tupleToExp w₀))
    (hns02 : ¬ IsSortedExpPair (tupleToExp w₀) (tupleToExp w₂))
    (hns13 : ¬ IsSortedExpPair (tupleToExp w₁) (tupleToExp w₃)) :
    cycleGraph 4 ↪g sortedExpGraph (Fin.tSpreadBorelFinset t idx) := by
  have mkNe : ∀ {a b : Fin d → Fin n}, Monotone a → Monotone b → a ≠ b →
      tupleToExp a ≠ tupleToExp b := fun ha hb hne heq ↦
    hne ((tupleToExp_eq_iff_of_monotone ha hb).mp heq)
  exact cycleGraphFourEmbedding
    (v₀ := borelVertex w₀ hw₀ hle₀) (v₁ := borelVertex w₁ hw₁ hle₁)
    (v₂ := borelVertex w₂ hw₂ hle₂) (v₃ := borelVertex w₃ hw₃ hle₃)
    ⟨Subtype.coe_ne_coe.mp (mkNe hw₀.monotone hw₁.monotone hne01), hs01⟩
    ⟨Subtype.coe_ne_coe.mp (mkNe hw₁.monotone hw₂.monotone hne12), hs12⟩
    ⟨Subtype.coe_ne_coe.mp (mkNe hw₂.monotone hw₃.monotone hne23), hs23⟩
    ⟨Subtype.coe_ne_coe.mp (mkNe hw₃.monotone hw₀.monotone hne30), hs30⟩
    (fun h ↦ hns02 (by
      have heq : tupleToExp w₀ = tupleToExp w₂ := congrArg Subtype.val h
      rw [heq]; exact isSortedExpPair_self _))
    (fun hadj ↦ hns02 hadj.2)
    (fun h ↦ hns13 (by
      have heq : tupleToExp w₁ = tupleToExp w₃ := congrArg Subtype.val h
      rw [heq]; exact isSortedExpPair_self _))
    (fun hadj ↦ hns13 hadj.2)

private lemma isSortedExpPair_iff_le_or_ge_of_init_le_add_one (ht : 1 ≤ t)
    {idx u v : Fin d → Fin n} (hu : Fin.IsTSpreadTuple t u) (hv : Fin.IsTSpreadTuple t v)
    (hu_le : ∀ k : Fin d, u k ≤ idx k) (hv_le : ∀ k : Fin d, v k ≤ idx k)
    (hinit : ∀ j : Fin d, j.val < d - 1 → (idx j).val ≤ j.val * t + 1) :
    IsSortedExpPair (tupleToExp u) (tupleToExp v) ↔
      (∀ j : Fin d, u j ≤ v j) ∨ (∀ j : Fin d, v j ≤ u j) := by
  rw [isSortedExpPair_tupleToExp_iff hu.monotone hv.monotone]
  have hinter : ∀ {a b : Fin d → Fin n}, Fin.IsTSpreadTuple t a → (∀ k, b k ≤ idx k) →
      ∀ j₁ j₂ : Fin d, j₁.val + 1 = j₂.val → b j₁ ≤ a j₂ := fun {a b} ha hb j₁ j₂ hj ↦ by
    have hb₁ := le_trans (Fin.le_def.mp (hb j₁)) (hinit j₁ (by omega))
    have ha₂ := ha.mul_le_val j₂
    have hmul : j₂.val * t = j₁.val * t + t := by rw [← hj, Nat.succ_mul]
    exact Fin.le_def.mpr (by omega)
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1),
    fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨h1, hinter hu hv_le⟩)
      (fun h2 ↦ Or.inr ⟨h2, hinter hv hu_le⟩)⟩

private lemma sub_mul_le_sub_mul_of_le {w : Fin d → Fin n} (hw : Fin.IsTSpreadTuple t w)
    {j₁ j₂ : Fin d} (hj : j₁ ≤ j₂) : (w j₁).val - j₁.val * t ≤ (w j₂).val - j₂.val * t := by
  have h1 := hw.mul_le_val j₁; have h2 := hw.add_mul_le hj
  have hmul : j₁.val * t + (j₂.val - j₁.val) * t = j₂.val * t := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (Fin.le_def.mp hj)]
  omega

private def zeroOffsetFinset (m t : ℕ) (w : Fin d → Fin n) : Finset (Fin d) :=
  Finset.univ.filter fun k : Fin d ↦ k.val < m ∧ (w k).val = k.val * t

private lemma mem_zeroOffsetFinset_of_le {m : ℕ} {w : Fin d → Fin n} (hw : Fin.IsTSpreadTuple t w)
    {j k : Fin d} (hjk : j ≤ k) (hk : k ∈ zeroOffsetFinset m t w) :
    j ∈ zeroOffsetFinset m t w := by
  obtain ⟨hk_lt, hk_eq⟩ := (Finset.mem_filter.mp hk).2
  have := hw.mul_le_val j; have := sub_mul_le_sub_mul_of_le hw hjk; have := Fin.le_def.mp hjk
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega, by omega⟩

private lemma forall_lt_le_iff_card_zeroOffsetFinset {m : ℕ} {u v : Fin d → Fin n}
    (hu : Fin.IsTSpreadTuple t u) (hv : Fin.IsTSpreadTuple t v)
    (hu_bnd : ∀ k : Fin d, k.val < m → (u k).val ≤ k.val * t + 1)
    (hv_bnd : ∀ k : Fin d, k.val < m → (v k).val ≤ k.val * t + 1) :
    (∀ k : Fin d, k.val < m → u k ≤ v k) ↔
      (zeroOffsetFinset m t v).card ≤ (zeroOffsetFinset m t u).card := by
  have hsub : (∀ k : Fin d, k.val < m → u k ≤ v k) ↔
      zeroOffsetFinset m t v ⊆ zeroOffsetFinset m t u := by
    refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ Fin.le_def.mpr ?_⟩
    · obtain ⟨hk_lt, hk_eq⟩ := (Finset.mem_filter.mp hk).2
      have := Fin.le_def.mp (h k hk_lt); have := hu.mul_le_val k
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_lt, by omega⟩
    · have := hu.mul_le_val k; have := hu_bnd k hk; have := hv.mul_le_val k; have := hv_bnd k hk
      by_cases hvk : (v k).val = k.val * t
      · have := (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk, hvk⟩))).2.2
        omega
      · omega
  rw [hsub]; refine ⟨Finset.card_le_card, fun hcard ↦ ?_⟩
  by_contra hnot; obtain ⟨b, hb_v, hb_nu⟩ := Finset.not_subset.mp hnot
  have huv : zeroOffsetFinset m t u ⊆ zeroOffsetFinset m t v := fun a ha_u ↦
    (le_total a b).elim (fun hab ↦ mem_zeroOffsetFinset_of_le hv hab hb_v)
      (fun hba ↦ False.elim (hb_nu (mem_zeroOffsetFinset_of_le hu hba ha_u)))
  exact hnot (Finset.eq_of_subset_of_card_le huv hcard).symm.subset

private def mkOffsetTuple (t : ℕ) {idx : Fin d → Fin n} (off : Fin d → ℕ)
    (hle : ∀ k : Fin d, k.val * t + off k ≤ (idx k).val) (k : Fin d) : Fin n :=
  ⟨k.val * t + off k, lt_of_le_of_lt (hle k) (idx k).isLt⟩

private lemma isTSpreadTuple_mkOffsetTuple {idx : Fin d → Fin n} {off : Fin d → ℕ}
    (hoff : Monotone off) (hle : ∀ k : Fin d, k.val * t + off k ≤ (idx k).val) :
    Fin.IsTSpreadTuple t (mkOffsetTuple t off hle) :=
  Fin.isTSpreadTuple_iff_forall_succ.mpr fun j₁ j₂ hj ↦ by
    have := hoff (Fin.le_def.mpr (by omega : j₁.val ≤ j₂.val))
    dsimp [mkOffsetTuple]; rw [← hj, Nat.succ_mul]; omega

private lemma isSortedExpPair_mkOffsetTuple {idx : Fin d → Fin n} {off₁ off₂ : Fin d → ℕ}
    (hm₁ : Monotone off₁) (hb₁ : ∀ k, k.val * t + off₁ k ≤ (idx k).val)
    (hm₂ : Monotone off₂) (hb₂ : ∀ k, k.val * t + off₂ k ≤ (idx k).val) (h12 : ∀ k, off₁ k ≤ off₂ k)
    (hi12 : ∀ j₁ j₂ : Fin d, j₁.val + 1 = j₂.val → off₂ j₁ ≤ t + off₁ j₂) :
    IsSortedExpPair (tupleToExp (mkOffsetTuple t off₁ hb₁))
      (tupleToExp (mkOffsetTuple t off₂ hb₂)) :=
  (isSortedExpPair_tupleToExp_iff (isTSpreadTuple_mkOffsetTuple hm₁ hb₁).monotone
    (isTSpreadTuple_mkOffsetTuple hm₂ hb₂).monotone).mpr <| Or.inl
    ⟨fun j ↦ Fin.le_def.mpr (by dsimp [mkOffsetTuple]; have := h12 j; omega),
     fun j₁ j₂ hj ↦ Fin.le_def.mpr (by
       dsimp [mkOffsetTuple]; have := hi12 j₁ j₂ hj; rw [← hj, Nat.succ_mul]; omega)⟩

private lemma not_isSortedExpPair_mkOffsetTuple {idx : Fin d → Fin n} {off₁ off₂ : Fin d → ℕ}
    (hm₁ : Monotone off₁) (hb₁ : ∀ k, k.val * t + off₁ k ≤ (idx k).val)
    (hm₂ : Monotone off₂) (hb₂ : ∀ k, k.val * t + off₂ k ≤ (idx k).val)
    (hinc : ∃ j₁ j₂ : Fin d, off₁ j₁ < off₂ j₁ ∧ off₂ j₂ < off₁ j₂) :
    ¬ IsSortedExpPair (tupleToExp (mkOffsetTuple t off₁ hb₁))
      (tupleToExp (mkOffsetTuple t off₂ hb₂)) := by
  rw [isSortedExpPair_tupleToExp_iff (isTSpreadTuple_mkOffsetTuple hm₁ hb₁).monotone
    (isTSpreadTuple_mkOffsetTuple hm₂ hb₂).monotone]
  obtain ⟨j₁, j₂, hj₁, hj₂⟩ := hinc; rintro (⟨h1, _⟩ | ⟨h2, _⟩)
  · have := Fin.le_def.mp (h1 j₂); dsimp [mkOffsetTuple] at this; omega
  · have := Fin.le_def.mp (h2 j₁); dsimp [mkOffsetTuple] at this; omega

private noncomputable def offsetBorelCycleFour {idx : Fin d → Fin n}
    (off₀ off₁ off₂ off₃ : Fin d → ℕ)
    (hm : ∀ i j : Fin d, i ≤ j →
      off₀ i ≤ off₀ j ∧ off₁ i ≤ off₁ j ∧ off₂ i ≤ off₂ j ∧ off₃ i ≤ off₃ j)
    (hb : ∀ k, k.val * t + off₀ k ≤ (idx k).val ∧ k.val * t + off₁ k ≤ (idx k).val ∧
      k.val * t + off₂ k ≤ (idx k).val ∧ k.val * t + off₃ k ≤ (idx k).val)
    (hedges : ∀ k, off₀ k ≤ off₁ k ∧ off₂ k ≤ off₁ k ∧ off₂ k ≤ off₃ k ∧ off₀ k ≤ off₃ k)
    (hinter : ∀ j₁ j₂ : Fin d, j₁.val + 1 = j₂.val → off₁ j₁ ≤ t + off₀ j₂ ∧
      off₁ j₁ ≤ t + off₂ j₂ ∧ off₃ j₁ ≤ t + off₂ j₂ ∧ off₃ j₁ ≤ t + off₀ j₂)
    (hinc02 : ∃ j₁ j₂ : Fin d, off₀ j₁ < off₂ j₁ ∧ off₂ j₂ < off₀ j₂)
    (hinc13 : ∃ j₁ j₂ : Fin d, off₁ j₁ < off₃ j₁ ∧ off₃ j₂ < off₁ j₂) :
    cycleGraph 4 ↪g sortedExpGraph (Fin.tSpreadBorelFinset t idx) :=
  let hm₀ : Monotone off₀ := fun i j h ↦ (hm i j h).1
  let hm₁ : Monotone off₁ := fun i j h ↦ (hm i j h).2.1
  let hm₂ : Monotone off₂ := fun i j h ↦ (hm i j h).2.2.1
  let hm₃ : Monotone off₃ := fun i j h ↦ (hm i j h).2.2.2
  let hb₀ := fun k ↦ (hb k).1; let hb₁ := fun k ↦ (hb k).2.1
  let hb₂ := fun k ↦ (hb k).2.2.1; let hb₃ := fun k ↦ (hb k).2.2.2
  have mkNe : ∀ {a b : Fin d → ℕ} {ha hb'}, (∃ k, a k ≠ b k) →
      mkOffsetTuple t a ha ≠ mkOffsetTuple t b hb' := fun ⟨k, hk⟩ h ↦
    hk (by have := congrArg Fin.val (congrFun h k); dsimp [mkOffsetTuple] at this; omega)
  borelCycleFourEmbedding
    (isTSpreadTuple_mkOffsetTuple hm₀ hb₀) (fun k ↦ Fin.le_def.mpr (hb₀ k))
    (isTSpreadTuple_mkOffsetTuple hm₁ hb₁) (fun k ↦ Fin.le_def.mpr (hb₁ k))
    (isTSpreadTuple_mkOffsetTuple hm₂ hb₂) (fun k ↦ Fin.le_def.mpr (hb₂ k))
    (isTSpreadTuple_mkOffsetTuple hm₃ hb₃) (fun k ↦ Fin.le_def.mpr (hb₃ k))
    (mkNe (let ⟨j₁, _, h, _⟩ := hinc02; ⟨j₁, by have := (hedges j₁).2.1; omega⟩))
    (isSortedExpPair_mkOffsetTuple hm₀ hb₀ hm₁ hb₁ (fun k ↦ (hedges k).1)
      (fun j₁ j₂ hj ↦ (hinter j₁ j₂ hj).1))
    (mkNe (let ⟨_, j₂, _, h⟩ := hinc02; ⟨j₂, by have := (hedges j₂).1; omega⟩))
    (isSortedExpPair_mkOffsetTuple hm₂ hb₂ hm₁ hb₁ (fun k ↦ (hedges k).2.1)
      (fun j₁ j₂ hj ↦ (hinter j₁ j₂ hj).2.1)).symm
    (mkNe (let ⟨j₁, _, h, _⟩ := hinc13; ⟨j₁, by have := (hedges j₁).2.1; omega⟩))
    (isSortedExpPair_mkOffsetTuple hm₂ hb₂ hm₃ hb₃ (fun k ↦ (hedges k).2.2.1)
      (fun j₁ j₂ hj ↦ (hinter j₁ j₂ hj).2.2.1))
    (mkNe (let ⟨j₁, _, h, _⟩ := hinc13; ⟨j₁, by have := (hedges j₁).1; omega⟩))
    (isSortedExpPair_mkOffsetTuple hm₀ hb₀ hm₃ hb₃ (fun k ↦ (hedges k).2.2.2)
      (fun j₁ j₂ hj ↦ (hinter j₁ j₂ hj).2.2.2)).symm
    (not_isSortedExpPair_mkOffsetTuple hm₀ hb₀ hm₂ hb₂ hinc02)
    (not_isSortedExpPair_mkOffsetTuple hm₁ hb₁ hm₃ hb₃ hinc13)

end BorelTupleHelpers

/-! ### 2. Degree `1` and minimal-prefix complete sorted graphs -/

section DegreeOne
variable {n : ℕ} {R : Type*} [CommSemiring R] [Nontrivial R]

/-- Over a nontrivial commutative semiring `R`, for any `t : ℕ` and any degree-`1` variable tuple
`idx : Fin 1 → Fin n`, the sorted graph of `tSpreadBorel t (tupleMonomial R idx)` is the complete
graph `⊤`. -/
theorem sortedGraph_tSpreadBorel_tupleMonomial_fin_one_eq_top (t : ℕ) (idx : Fin 1 → Fin n) :
    sortedGraph (tSpreadBorel t (tupleMonomial R idx)) = ⊤ := by
  refine eq_top_of_graphIso_top
    (tSpreadBorelSortedGraphIso R (Fin.isTSpreadTuple_fin_one t idx)) ?_
  ext x y; simp only [sortedExpGraph_adj, top_adj, ne_eq, and_iff_left_iff_imp]
  intro _; rw [← tupleToExp_borelTuple x, ← tupleToExp_borelTuple y,
    isSortedExpPair_tupleToExp_iff (monotone_borelTuple x) (monotone_borelTuple y)]
  exact (le_total (borelTuple x 0) (borelTuple y 0)).elim
    (fun hxy ↦ Or.inl ⟨Fin.forall_fin_one.mpr hxy, fun _ _ _ ↦ by omega⟩)
    (fun hyx ↦ Or.inr ⟨Fin.forall_fin_one.mpr hyx, fun _ _ _ ↦ by omega⟩)

/-- Over a nontrivial commutative semiring `R`, for any `t : ℕ` and any degree-`1` variable tuple
`idx : Fin 1 → Fin n`, the sorted graph of `tSpreadBorel t (tupleMonomial R idx)` is chordal. -/
theorem isChordal_sortedGraph_tSpreadBorel_fin_one (t : ℕ) (idx : Fin 1 → Fin n) :
    (sortedGraph (tSpreadBorel t (tupleMonomial R idx))).IsChordal := by
  rw [sortedGraph_tSpreadBorel_tupleMonomial_fin_one_eq_top]; exact isChordal_top

end DegreeOne

section InitEqMul
variable {d n t : ℕ} {R : Type*} [CommSemiring R] [Nontrivial R]

/-- Over a nontrivial commutative semiring `R`, if `1 ≤ d`, `1 ≤ t`, and a `t`-spread tuple
`idx : Fin d → Fin n` satisfies `(idx k).val = k.val * t` for all `k.val < d - 1`, then the sorted
graph of `tSpreadBorel t (tupleMonomial R idx)` is the complete graph `⊤`. -/
theorem sortedGraph_tSpreadBorel_eq_top_of_init_eq_mul (hd : 1 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx)
    (hinit : ∀ k : Fin d, k.val < d - 1 → (idx k).val = k.val * t) :
    sortedGraph (tSpreadBorel t (tupleMonomial R idx)) = ⊤ := by
  refine eq_top_of_graphIso_top (tSpreadBorelSortedGraphIso R hidx) ?_
  ext x y; simp only [sortedExpGraph_adj, top_adj, ne_eq, and_iff_left_iff_imp]
  intro _; obtain ⟨hx_sp, hx_le⟩ := borelTuple_spec x
  obtain ⟨hy_sp, hy_le⟩ := borelTuple_spec y
  rw [← tupleToExp_borelTuple x, ← tupleToExp_borelTuple y,
    isSortedExpPair_iff_le_or_ge_of_init_le_add_one ht hx_sp hy_sp hx_le hy_le
      (fun j hj ↦ by rw [hinit j hj]; omega)]
  have hinit_eq : ∀ k : Fin d, k.val < d - 1 → borelTuple x k = borelTuple y k :=
    fun k hk ↦ Fin.ext (by
      have := hx_sp.mul_le_val k; have := Fin.le_def.mp (hx_le k)
      have := hy_sp.mul_le_val k; have := Fin.le_def.mp (hy_le k); have := hinit k hk; omega)
  let last : Fin d := ⟨d - 1, by omega⟩
  rcases le_total (borelTuple x last) (borelTuple y last) with hxy | hyx
  · exact Or.inl fun k ↦ (lt_or_eq_of_le (by omega : k.val ≤ d - 1)).elim
      (fun hk ↦ (hinit_eq k hk).le) (fun hk ↦ (Fin.ext hk : k = last) ▸ hxy)
  · exact Or.inr fun k ↦ (lt_or_eq_of_le (by omega : k.val ≤ d - 1)).elim
      (fun hk ↦ (hinit_eq k hk).symm.le) (fun hk ↦ (Fin.ext hk : k = last) ▸ hyx)

/-- Over a nontrivial commutative semiring `R`, if `1 ≤ d`, `1 ≤ t`, and a `t`-spread tuple
`idx : Fin d → Fin n` satisfies `(idx k).val = k.val * t` for all `k.val < d - 1`, then the sorted
graph of `tSpreadBorel t (tupleMonomial R idx)` is chordal. -/
theorem isChordal_sortedGraph_tSpreadBorel_of_init_eq_mul (hd : 1 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx)
    (hinit : ∀ k : Fin d, k.val < d - 1 → (idx k).val = k.val * t) :
    (sortedGraph (tSpreadBorel t (tupleMonomial R idx))).IsChordal := by
  rw [sortedGraph_tSpreadBorel_eq_top_of_init_eq_mul hd ht hidx hinit]
  exact isChordal_top

end InitEqMul

/-! ### 3. Degree-`2` induced `4`-cycles and chordality classification -/

section DegreeTwo
variable {n : ℕ} {R : Type*} [CommSemiring R] [Nontrivial R]

/-- Induced `4`-cycle embedding `cycleGraph 4 ↪g sortedGraph (tSpreadBorel 1 (tupleMonomial R idx))`
for a `1`-spread degree-`2` tuple `idx : Fin 2 → Fin n` with `(idx 0).val = 2` and
`(idx 1).val = 3`, realized on the exponent pairs `(0, 1) — (1, 2) — (2, 3) — (0, 3)`. -/
@[no_expose] noncomputable def cycleFourEmbeddingTSpreadBorelDegTwoOne {idx : Fin 2 → Fin n}
    (hidx : Fin.IsTSpreadTuple 1 idx) (h0 : (idx 0).val = 2) (h1 : (idx 1).val = 3) :
    cycleGraph 4 ↪g sortedGraph (tSpreadBorel 1 (tupleMonomial R idx)) := by
  have mono2 (a b : ℕ) (hab : a ≤ b) : Monotone (![a, b] : Fin 2 → ℕ) :=
    fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp [hab] at h ⊢
  have bnd2 (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) (k : Fin 2) :
      k.val * 1 + (![a, b] k) ≤ (idx k).val := by fin_cases k <;> dsimp <;> omega
  have hm0 := mono2 0 0 le_rfl; have hb0 := bnd2 0 0 (by omega) (by omega)
  have hm1 := mono2 1 1 le_rfl; have hb1 := bnd2 1 1 (by omega) (by omega)
  have hm2 := mono2 2 2 le_rfl; have hb2 := bnd2 2 2 (by omega) (by omega)
  have hm3 := mono2 0 2 (by omega); have hb3 := bnd2 0 2 (by omega) (by omega)
  have mkS {o₁ o₂} (m₁ : Monotone o₁) b₁ (m₂ : Monotone o₂) b₂
      (h12 : o₁ 0 ≤ o₂ 0 ∧ o₁ 1 ≤ o₂ 1) (hi : o₂ 0 ≤ 1 + o₁ 1) :=
    isSortedExpPair_mkOffsetTuple (idx := idx) m₁ b₁ m₂ b₂ (Fin.forall_fin_two.mpr h12)
      fun j₁ j₂ hj ↦ by
        have := j₂.isLt; obtain rfl : j₁ = 0 := Fin.ext (by dsimp; omega)
        obtain rfl : j₂ = 1 := Fin.ext (by dsimp; omega); exact hi
  have mkV {o} (hm : Monotone o) (hb : ∀ k : Fin 2, k.val * 1 + o k ≤ (idx k).val) :=
    isTSpreadTuple_mkOffsetTuple hm hb
  exact liftBorelCycleFour hidx (borelCycleFourEmbedding
    (mkV hm0 hb0) (fun k ↦ Fin.le_def.mpr (hb0 k)) (mkV hm1 hb1) (fun k ↦ Fin.le_def.mpr (hb1 k))
    (mkV hm2 hb2) (fun k ↦ Fin.le_def.mpr (hb2 k)) (mkV hm3 hb3) (fun k ↦ Fin.le_def.mpr (hb3 k))
    (fun h ↦ by simpa [mkOffsetTuple] using congrArg Fin.val (congrFun h 0))
    (mkS hm0 hb0 hm1 hb1 (by simp) (by simp))
    (fun h ↦ by simpa [mkOffsetTuple] using congrArg Fin.val (congrFun h 0))
    (mkS hm1 hb1 hm2 hb2 (by simp) (by simp))
    (fun h ↦ by simpa [mkOffsetTuple] using congrArg Fin.val (congrFun h 0))
    (mkS hm3 hb3 hm2 hb2 (by simp) (by simp)).symm
    (fun h ↦ by simpa [mkOffsetTuple] using congrArg Fin.val (congrFun h 1))
    (mkS hm0 hb0 hm3 hb3 (by simp) (by simp)).symm
    (by
      rw [isSortedExpPair_tupleToExp_iff
        (isTSpreadTuple_mkOffsetTuple hm0 hb0).monotone
        (isTSpreadTuple_mkOffsetTuple hm2 hb2).monotone]
      rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact absurd (Fin.le_def.mp (h 0 1 rfl)) (by simp [mkOffsetTuple])
      · exact absurd (Fin.le_def.mp (h 0)) (by simp [mkOffsetTuple]))
    (not_isSortedExpPair_mkOffsetTuple hm1 hb1 hm3 hb3 ⟨1, 0, by simp⟩))

/-- Induced `4`-cycle embedding `cycleGraph 4 ↪g sortedGraph (tSpreadBorel t (tupleMonomial R idx))`
for a `t`-spread degree-`2` tuple `idx : Fin 2 → Fin n` (`1 ≤ t`) with `2 ≤ (idx 0).val` and
`t + 3 ≤ (idx 1).val`, realized on `(0, t + 2) — (2, t + 2) — (1, t + 1) — (1, t + 3)`. -/
@[no_expose] noncomputable def cycleFourEmbeddingTSpreadBorelDegTwoOfLt {t : ℕ} (ht : 1 ≤ t)
    {idx : Fin 2 → Fin n} (hidx : Fin.IsTSpreadTuple t idx)
    (h0 : 2 ≤ (idx 0).val) (h1 : t + 3 ≤ (idx 1).val) :
    cycleGraph 4 ↪g sortedGraph (tSpreadBorel t (tupleMonomial R idx)) :=
  liftBorelCycleFour hidx (offsetBorelCycleFour ![0, 2] ![2, 2] ![1, 1] ![1, 3]
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢)
    (Fin.forall_fin_two.mpr ⟨by simp; omega, by simp; omega⟩)
    (fun k ↦ by fin_cases k <;> simp)
    (fun j₁ j₂ hj ↦ by fin_cases j₁ <;> fin_cases j₂ <;> simp at hj ⊢; omega)
    ⟨0, 1, by simp⟩ ⟨1, 0, by simp⟩)

private lemma isSortedExpPair_borelTuple_fin_two_of_le {t : ℕ} {idx : Fin 2 → Fin n}
    (h0t : (idx 0).val ≤ t) (x y : ↥(Fin.tSpreadBorelFinset t idx)) :
    IsSortedExpPair x.1 y.1 ↔
      (borelTuple x 0 ≤ borelTuple y 0 ∧ borelTuple x 1 ≤ borelTuple y 1) ∨
      (borelTuple y 0 ≤ borelTuple x 0 ∧ borelTuple y 1 ≤ borelTuple x 1) := by
  obtain ⟨hx_sp, hx_le⟩ := borelTuple_spec x; obtain ⟨hy_sp, hy_le⟩ := borelTuple_spec y
  have := Fin.le_def.mp (hx_le 0); have := Fin.le_def.mp (hy_le 0)
  have := hx_sp.add_le_of_succ (j₁ := 0) (j₂ := 1) rfl
  have := hy_sp.add_le_of_succ (j₁ := 0) (j₂ := 1) rfl
  rw [← tupleToExp_borelTuple x, ← tupleToExp_borelTuple y,
    isSortedExpPair_tupleToExp_iff hx_sp.monotone hy_sp.monotone]
  refine ⟨fun h ↦ h.elim (fun h' ↦ Or.inl ⟨h'.1 0, h'.1 1⟩) (fun h' ↦ Or.inr ⟨h'.1 0, h'.1 1⟩),
    fun h ↦ h.elim (fun h' ↦ Or.inl ⟨Fin.forall_fin_two.mpr h', fun j₁ j₂ hj ↦ ?_⟩)
      (fun h' ↦ Or.inr ⟨Fin.forall_fin_two.mpr h', fun j₁ j₂ hj ↦ ?_⟩)⟩ <;>
    · obtain rfl : j₁ = 0 := Fin.ext (by omega); obtain rfl : j₂ = 1 := Fin.ext (by omega)
      exact Fin.le_def.mpr (by omega)

private lemma isChordal_degTwo_of_zero_eq_one {t : ℕ} (ht : 1 ≤ t) {idx : Fin 2 → Fin n}
    (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx 0).val = 1) :
    (sortedGraph (tSpreadBorel t (tupleMonomial R idx))).IsChordal := by
  rw [isChordal_sortedGraph_tSpreadBorel_iff R hidx]
  have hpair := isSortedExpPair_borelTuple_fin_two_of_le (t := t) (idx := idx) (by omega)
  refine isChordal_of_universal_clique_chain
    (U := ∅) (A := {x | (borelTuple x 0).val = 1}) (B := {x | (borelTuple x 0).val = 0})
    (fA := fun x ↦ (borelTuple x 1).val) (gB := fun x ↦ (borelTuple x 1).val)
    (fun x ↦ ?_) (fun _ hu ↦ False.elim hu) (fun x hx y hy hne ↦ ⟨hne, ?_⟩)
    (fun x hx y hy hne ↦ ⟨hne, ?_⟩) (fun a ha b hb hne ↦ ?_)
  · have := Fin.le_def.mp ((borelTuple_spec x).2 0); simp only [Set.mem_ofPred_eq]; omega
  · rw [hpair]; simp only [Set.mem_ofPred_eq, Fin.le_def] at hx hy ⊢
    rcases le_total (borelTuple x 1).val (borelTuple y 1).val with h | h <;> omega
  · rw [hpair]; simp only [Set.mem_ofPred_eq, Fin.le_def] at hx hy ⊢
    rcases le_total (borelTuple x 1).val (borelTuple y 1).val with h | h <;> omega
  · rw [sortedExpGraph_adj, hpair]; simp only [Set.mem_ofPred_eq, Fin.le_def] at ha hb ⊢
    exact ⟨fun ⟨_, h⟩ ↦ by omega, fun h ↦ ⟨hne, Or.inr ⟨by omega, h⟩⟩⟩

private lemma isChordal_degTwo_of_two_eq_add_two {t : ℕ} (ht : 2 ≤ t) {idx : Fin 2 → Fin n}
    (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx 0).val = 2) (h1 : (idx 1).val = t + 2) :
    (sortedGraph (tSpreadBorel t (tupleMonomial R idx))).IsChordal := by
  rw [isChordal_sortedGraph_tSpreadBorel_iff R hidx]
  have hpair := isSortedExpPair_borelTuple_fin_two_of_le (t := t) (idx := idx) (by omega)
  let A : Set ↥(Fin.tSpreadBorelFinset t idx) :=
    {x | (borelTuple x 0).val = 0 ∧ (borelTuple x 1).val = t + 2}
  let B : Set ↥(Fin.tSpreadBorelFinset t idx) :=
    {x | (borelTuple x 0).val = 1 ∧ (borelTuple x 1).val = t + 1}
  refine isChordal_of_universal_clique_chain
    (U := {x | x ∉ A ∧ x ∉ B}) (A := A) (B := B) (fA := fun _ ↦ 0) (gB := fun _ ↦ 1)
    (fun v ↦ by by_cases hvA : v ∈ A; · exact Or.inr (Or.inl hvA)
                · by_cases hvB : v ∈ B; · exact Or.inr (Or.inr hvB)
                  · exact Or.inl ⟨hvA, hvB⟩)
    (fun u ⟨huA, huB⟩ w hne ↦ ⟨hne, ?_⟩)
    (fun x hx y hy hne ↦ False.elim (hne (borelTuple_injective (funext (Fin.forall_fin_two.mpr
      ⟨Fin.ext (hx.1.trans hy.1.symm), Fin.ext (hx.2.trans hy.2.symm)⟩)))))
    (fun x hx y hy hne ↦ False.elim (hne (borelTuple_injective (funext (Fin.forall_fin_two.mpr
      ⟨Fin.ext (hx.1.trans hy.1.symm), Fin.ext (hx.2.trans hy.2.symm)⟩)))))
    (fun a ha b hb _ ↦ ?_)
  · obtain ⟨hu_sp, hu_le⟩ := borelTuple_spec u; obtain ⟨hw_sp, hw_le⟩ := borelTuple_spec w
    have := hu_sp.add_le_of_succ (j₁ := 0) (j₂ := 1) rfl
    have := hw_sp.add_le_of_succ (j₁ := 0) (j₂ := 1) rfl
    have := Fin.le_def.mp (hu_le 0); have := Fin.le_def.mp (hu_le 1)
    have := Fin.le_def.mp (hw_le 0); have := Fin.le_def.mp (hw_le 1)
    simp only [A, B, Set.mem_ofPred_eq] at huA huB; rw [hpair]; simp only [Fin.le_def]; omega
  · rw [sortedExpGraph_adj, hpair]
    simp only [A, B, Set.mem_ofPred_eq, Fin.le_def] at ha hb ⊢; omega

/-- **Degree-`2` sorted-graph chordality classification.** Over a nontrivial commutative semiring
`R`, for `1 ≤ t` and a `t`-spread tuple `idx : Fin 2 → Fin n`, the sorted graph of
`tSpreadBorel t (tupleMonomial R idx)` is chordal if and only if `(idx 0).val ≤ 1`, or `2 ≤ t`,
`(idx 0).val = 2`, and `(idx 1).val = t + 2`. -/
theorem isChordal_sortedGraph_tSpreadBorel_degTwo_iff {t : ℕ} (ht : 1 ≤ t)
    {idx : Fin 2 → Fin n} (hidx : Fin.IsTSpreadTuple t idx) :
    (sortedGraph (tSpreadBorel t (tupleMonomial R idx))).IsChordal ↔
      (idx 0).val ≤ 1 ∨ (2 ≤ t ∧ (idx 0).val = 2 ∧ (idx 1).val = t + 2) := by
  refine ⟨fun hch ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot; have := hidx.add_le_of_succ (j₁ := 0) (j₂ := 1) rfl
    rcases lt_or_eq_of_le (by omega : t + 2 ≤ (idx 1).val) with h1_gt | h1_eq
    · exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hch 4 le_rfl).false
        (cycleFourEmbeddingTSpreadBorelDegTwoOfLt ht hidx (by omega) (by omega))
    · have h0_eq : (idx 0).val = 2 := by omega
      obtain rfl : t = 1 := by omega
      exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hch 4 le_rfl).false
        (cycleFourEmbeddingTSpreadBorelDegTwoOne hidx h0_eq (by omega))
  · rcases h with hle1 | ⟨ht2, h0, h1⟩
    · rcases Nat.eq_zero_or_pos (idx 0).val with h0 | h0_pos
      · exact isChordal_sortedGraph_tSpreadBorel_of_init_eq_mul (by omega) ht hidx fun k hk ↦ by
          obtain rfl : k = 0 := Fin.ext (by omega); simp [h0]
      · exact isChordal_degTwo_of_zero_eq_one ht hidx (by omega)
    · exact isChordal_degTwo_of_two_eq_add_two ht2 hidx h0 h1

/-- Degree-`2` chordality characterization for `t = 1`: over a nontrivial commutative semiring `R`,
for a `t`-spread tuple `idx : Fin 2 → Fin n` with `t = 1`, the sorted graph of
`tSpreadBorel t (tupleMonomial R idx)` is chordal if and only if `(idx 0).val ≤ 1`. -/
theorem isChordal_sortedGraph_tSpreadBorel_degTwo_one_iff {t : ℕ} (ht : t = 1)
    {idx : Fin 2 → Fin n} (hidx : Fin.IsTSpreadTuple t idx) :
    (sortedGraph (tSpreadBorel t (tupleMonomial R idx))).IsChordal ↔ (idx 0).val ≤ 1 := by
  subst ht; rw [isChordal_sortedGraph_tSpreadBorel_degTwo_iff le_rfl hidx]; omega

/-- Degree-`2` chordality characterization for `2 ≤ t`: over a nontrivial commutative semiring `R`,
for a `t`-spread tuple `idx : Fin 2 → Fin n` with `2 ≤ t`, the sorted graph of
`tSpreadBorel t (tupleMonomial R idx)` is chordal if and only if `(idx 0).val ≤ 1` or
`(idx 0).val = 2 ∧ (idx 1).val = t + 2`. -/
theorem isChordal_sortedGraph_tSpreadBorel_degTwo_of_two_le_iff {t : ℕ} (ht : 2 ≤ t)
    {idx : Fin 2 → Fin n} (hidx : Fin.IsTSpreadTuple t idx) :
    (sortedGraph (tSpreadBorel t (tupleMonomial R idx))).IsChordal ↔
      (idx 0).val ≤ 1 ∨ ((idx 0).val = 2 ∧ (idx 1).val = t + 2) := by
  rw [isChordal_sortedGraph_tSpreadBorel_degTwo_iff (by omega) hidx]; simp [ht]

end DegreeTwo

/-! ### 4. Degree `d ≥ 3` chordality and non-chordality for `(idx 0).val ≥ 1` -/

section HigherDegree
variable {d n t : ℕ} {R : Type*} [CommSemiring R] [Nontrivial R]

/-- Over a nontrivial commutative semiring `R`, if `3 ≤ d`, `1 ≤ t`, and a `t`-spread tuple
`idx : Fin d → Fin n` satisfies `(idx k).val = k.val * t + 1` for every `k : Fin d`, then the
sorted graph of `tSpreadBorel t (tupleMonomial R idx)` is the complete graph `⊤`. -/
theorem sortedGraph_tSpreadBorel_eq_top_of_eq_mul_add_one (hd : 3 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx)
    (hu : ∀ k : Fin d, (idx k).val = k.val * t + 1) :
    sortedGraph (tSpreadBorel t (tupleMonomial R idx)) = ⊤ := by
  refine eq_top_of_graphIso_top (tSpreadBorelSortedGraphIso R hidx) ?_
  ext x y; simp only [sortedExpGraph_adj, top_adj, ne_eq, and_iff_left_iff_imp]
  intro _; obtain ⟨hx_sp, hx_le⟩ := borelTuple_spec x
  obtain ⟨hy_sp, hy_le⟩ := borelTuple_spec y
  rw [← tupleToExp_borelTuple x, ← tupleToExp_borelTuple y,
    isSortedExpPair_iff_le_or_ge_of_init_le_add_one ht hx_sp hy_sp hx_le hy_le
      (fun j _ ↦ (hu j).le)]
  by_cases hx0 : (borelTuple x ⟨0, by omega⟩).val = 1
  · refine Or.inr fun k ↦ Fin.le_def.mpr ?_
    have hsub := sub_mul_le_sub_mul_of_le hx_sp
      (Fin.le_def.mpr (Nat.zero_le k.val) : (⟨0, by omega⟩ : Fin d) ≤ k)
    have := Fin.le_def.mp (hy_le k); have := hu k
    simp only [Nat.zero_mul, Nat.sub_zero, hx0] at hsub; omega
  · have hbnd : ∀ z : ↥(Fin.tSpreadBorelFinset t idx), ∀ k : Fin d,
        k.val < d → (borelTuple z k).val ≤ k.val * t + 1 := fun z k _ ↦
      (Fin.le_def.mp ((borelTuple_spec z).2 k)).trans (hu k).le
    rcases le_total (zeroOffsetFinset d t (borelTuple y)).card
        (zeroOffsetFinset d t (borelTuple x)).card with hle | hge
    · exact Or.inl fun k ↦ (forall_lt_le_iff_card_zeroOffsetFinset hx_sp hy_sp
        (hbnd x) (hbnd y)).mpr hle k k.isLt
    · exact Or.inr fun k ↦ (forall_lt_le_iff_card_zeroOffsetFinset hy_sp hx_sp
        (hbnd y) (hbnd x)).mpr hge k k.isLt

/-- Over a nontrivial commutative semiring `R`, if `3 ≤ d`, `1 ≤ t`, and a `t`-spread tuple
`idx : Fin d → Fin n` satisfies `(idx k).val = k.val * t + 1` for every `k : Fin d`, then the
sorted graph of `tSpreadBorel t (tupleMonomial R idx)` is chordal. -/
theorem isChordal_sortedGraph_tSpreadBorel_of_eq_mul_add_one (hd : 3 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx)
    (hu : ∀ k : Fin d, (idx k).val = k.val * t + 1) :
    (sortedGraph (tSpreadBorel t (tupleMonomial R idx))).IsChordal := by
  rw [sortedGraph_tSpreadBorel_eq_top_of_eq_mul_add_one hd ht hidx hu]
  exact isChordal_top

/-- Over a nontrivial commutative semiring `R`, if `3 ≤ d`, `1 ≤ t`, and a `t`-spread tuple
`idx : Fin d → Fin n` satisfies `(idx k).val = k.val * t + 1` for `k.val < d - 1` and
`(idx ⟨d - 1, _⟩).val = (d - 1) * t + 2`, then the sorted graph of
`tSpreadBorel t (tupleMonomial R idx)` is chordal. -/
theorem isChordal_sortedGraph_tSpreadBorel_of_init_add_one_last_add_two (hd : 3 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx)
    (hinit : ∀ k : Fin d, k.val < d - 1 → (idx k).val = k.val * t + 1)
    (hlast : (idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 2) :
    (sortedGraph (tSpreadBorel t (tupleMonomial R idx))).IsChordal := by
  rw [isChordal_sortedGraph_tSpreadBorel_iff R hidx]
  let last : Fin d := ⟨d - 1, by omega⟩
  have hbnd : ∀ z : ↥(Fin.tSpreadBorelFinset t idx), ∀ k : Fin d,
      k.val < d - 1 → (borelTuple z k).val ≤ k.val * t + 1 := fun z k hk ↦
    (Fin.le_def.mp ((borelTuple_spec z).2 k)).trans (hinit k hk).le
  let cnt : ↥(Fin.tSpreadBorelFinset t idx) → ℕ :=
    fun z ↦ (zeroOffsetFinset (d - 1) t (borelTuple z)).card
  have hpair : ∀ x y : ↥(Fin.tSpreadBorelFinset t idx), IsSortedExpPair x.1 y.1 ↔
      (cnt y ≤ cnt x ∧ borelTuple x last ≤ borelTuple y last) ∨
      (cnt x ≤ cnt y ∧ borelTuple y last ≤ borelTuple x last) := by
    intro x y; obtain ⟨hx_sp, hx_le⟩ := borelTuple_spec x
    obtain ⟨hy_sp, hy_le⟩ := borelTuple_spec y
    rw [← tupleToExp_borelTuple x, ← tupleToExp_borelTuple y,
      isSortedExpPair_iff_le_or_ge_of_init_le_add_one ht hx_sp hy_sp hx_le hy_le
        (fun j hj ↦ (hinit j hj).le)]
    have hsplit : ∀ {u v : Fin d → Fin n}, (∀ j : Fin d, u j ≤ v j) ↔
        (∀ j : Fin d, j.val < d - 1 → u j ≤ v j) ∧ u last ≤ v last :=
      ⟨fun h ↦ ⟨fun j _ ↦ h j, h last⟩, fun ⟨h1, h2⟩ j ↦
        (lt_or_eq_of_le (by omega : j.val ≤ d - 1)).elim (h1 j) fun hj ↦
          (Fin.ext hj : j = last) ▸ h2⟩
    rw [hsplit, hsplit,
      forall_lt_le_iff_card_zeroOffsetFinset hx_sp hy_sp (hbnd x) (hbnd y),
      forall_lt_le_iff_card_zeroOffsetFinset hy_sp hx_sp (hbnd y) (hbnd x)]
  refine isChordal_of_universal_clique_chain
    (U := {x | (borelTuple x last).val = (d - 1) * t})
    (A := {x | (borelTuple x last).val = (d - 1) * t + 1})
    (B := {x | (borelTuple x last).val = (d - 1) * t + 2}) (fA := cnt) (gB := cnt)
    (fun v ↦ ?_) (fun u hu w hne ↦ ⟨hne, ?_⟩) (fun x hx y hy hne ↦ ⟨hne, ?_⟩)
    (fun x hx y hy hne ↦ ⟨hne, ?_⟩) (fun a ha b hb hne ↦ ?_)
  · obtain ⟨hv_sp, hv_le⟩ := borelTuple_spec v
    have hv1 := hv_sp.mul_le_val last; have hv2 := Fin.le_def.mp (hv_le last)
    simp only [Set.mem_ofPred_eq, last] at hv1 hv2 hlast ⊢; omega
  · obtain ⟨hu_sp, hu_le⟩ := borelTuple_spec u; obtain ⟨hw_sp, hw_le⟩ := borelTuple_spec w
    rw [← tupleToExp_borelTuple u, ← tupleToExp_borelTuple w,
      isSortedExpPair_iff_le_or_ge_of_init_le_add_one ht hu_sp hw_sp hu_le hw_le
        (fun j hj ↦ (hinit j hj).le)]
    refine Or.inl fun k ↦ Fin.le_def.mpr ?_
    have hu_sub := sub_mul_le_sub_mul_of_le hu_sp
      (Fin.le_def.mpr (by dsimp [last]; omega) : k ≤ last)
    have := hu_sp.mul_le_val k; have := hw_sp.mul_le_val k
    simp only [Set.mem_ofPred_eq, last] at hu hu_sub; omega
  · rw [hpair]; simp only [Set.mem_ofPred_eq, Fin.le_def] at hx hy ⊢
    exact (le_total (cnt y) (cnt x)).elim (fun h ↦ Or.inl ⟨h, by omega⟩)
      fun h ↦ Or.inr ⟨h, by omega⟩
  · rw [hpair]; simp only [Set.mem_ofPred_eq, Fin.le_def] at hx hy ⊢
    exact (le_total (cnt y) (cnt x)).elim (fun h ↦ Or.inl ⟨h, by omega⟩)
      fun h ↦ Or.inr ⟨h, by omega⟩
  · rw [sortedExpGraph_adj, hpair]; simp only [Set.mem_ofPred_eq, Fin.le_def] at ha hb ⊢
    exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h1 ↦ h1.1) (fun _ ↦ by omega),
      fun h ↦ ⟨hne, Or.inl ⟨h, by omega⟩⟩⟩

private def suffixOff (d a b c : ℕ) (k : Fin d) : ℕ :=
  if k.val < d - 3 then 0 else if k.val < d - 2 then a else if k.val < d - 1 then b else c

private lemma suffixOff_le_idx (hd : 3 ≤ d) {idx : Fin d → Fin n} {a b c : ℕ} (ha : a ≤ 1)
    (hb_all : ∀ k : Fin d, k.val * t + 1 ≤ (idx k).val)
    (hb2 : (d - 2) * t + b ≤ (idx ⟨d - 2, by omega⟩).val)
    (hb1 : (d - 1) * t + c ≤ (idx ⟨d - 1, by omega⟩).val) (k : Fin d) :
    k.val * t + suffixOff d a b c k ≤ (idx k).val := by
  have := k.isLt; have := hb_all k; dsimp [suffixOff]; split_ifs
  · omega
  · omega
  · have hk_eq : k = ⟨d - 2, by omega⟩ := Fin.ext (by dsimp; omega); rw [hk_eq]; exact hb2
  · have hk_eq : k = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; omega); rw [hk_eq]; exact hb1

private noncomputable def borelCycleFourSuffixC (hd : 3 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin n} (hb_all : ∀ k : Fin d, k.val * t + 1 ≤ (idx k).val)
    (hb2 : (d - 2) * t + 2 ≤ (idx ⟨d - 2, by omega⟩).val)
    (hb1 : (d - 1) * t + 2 ≤ (idx ⟨d - 1, by omega⟩).val) :
    cycleGraph 4 ↪g sortedExpGraph (Fin.tSpreadBorelFinset t idx) :=
  offsetBorelCycleFour (suffixOff d 0 0 2) (suffixOff d 0 2 2)
    (suffixOff d 0 1 1) (suffixOff d 1 1 2)
    (fun _ _ h ↦ by have := Fin.le_def.mp h; dsimp [suffixOff]; split_ifs <;> omega)
    (fun k ↦ ⟨suffixOff_le_idx hd (by omega) hb_all (by omega) hb1 k,
      suffixOff_le_idx hd (by omega) hb_all hb2 hb1 k,
      suffixOff_le_idx hd (by omega) hb_all (by omega) (by omega) k,
      suffixOff_le_idx hd (by omega) hb_all (by omega) hb1 k⟩)
    (fun k ↦ by dsimp [suffixOff]; split_ifs <;> omega)
    (fun _ _ hj ↦ by dsimp [suffixOff]; split_ifs <;> omega)
    ⟨⟨d - 2, by omega⟩, ⟨d - 1, by omega⟩, by dsimp [suffixOff]; split_ifs <;> omega⟩
    ⟨⟨d - 3, by omega⟩, ⟨d - 2, by omega⟩, by dsimp [suffixOff]; split_ifs <;> omega⟩

private noncomputable def borelCycleFourSuffixD (hd : 3 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin n} (hb_all : ∀ k : Fin d, k.val * t + 1 ≤ (idx k).val)
    (hb1 : (d - 1) * t + 3 ≤ (idx ⟨d - 1, by omega⟩).val) :
    cycleGraph 4 ↪g sortedExpGraph (Fin.tSpreadBorelFinset t idx) :=
  have hb2 := hb_all ⟨d - 2, by omega⟩
  offsetBorelCycleFour (suffixOff d 0 1 1) (suffixOff d 0 1 3)
    (suffixOff d 0 0 2) (suffixOff d 1 1 2)
    (fun _ _ h ↦ by have := Fin.le_def.mp h; dsimp [suffixOff]; split_ifs <;> omega)
    (fun k ↦ ⟨suffixOff_le_idx hd (by omega) hb_all hb2 (by omega) k,
      suffixOff_le_idx hd (by omega) hb_all hb2 hb1 k,
      suffixOff_le_idx hd (by omega) hb_all (by dsimp at hb2; omega) (by omega) k,
      suffixOff_le_idx hd (by omega) hb_all hb2 (by omega) k⟩)
    (fun k ↦ by dsimp [suffixOff]; split_ifs <;> omega)
    (fun _ _ hj ↦ by dsimp [suffixOff]; split_ifs <;> omega)
    ⟨⟨d - 1, by omega⟩, ⟨d - 2, by omega⟩, by dsimp [suffixOff]; split_ifs <;> omega⟩
    ⟨⟨d - 3, by omega⟩, ⟨d - 1, by omega⟩, by dsimp [suffixOff]; split_ifs <;> omega⟩

/-- Induced `4`-cycle embedding `cycleGraph 4 ↪g sortedGraph (tSpreadBorel t (tupleMonomial R idx))`
for a `t`-spread tuple `idx : Fin d → Fin n` (`3 ≤ d`, `1 ≤ t`) with `(idx ⟨0, _⟩).val = 1` that
is neither `k ↦ k * t + 1` everywhere nor `k ↦ k * t + 1` on `{0, …, d - 2}` with last entry
`(d - 1) * t + 2`. -/
@[no_expose] noncomputable def cycleFourEmbeddingTSpreadBorelOfZeroEqOne (hd : 3 ≤ d)
    (ht : 1 ≤ t) {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx)
    (h0 : (idx ⟨0, by omega⟩).val = 1)
    (hnot : ¬ ((∀ k : Fin d, (idx k).val = k.val * t + 1) ∨
      ((∀ k : Fin d, k.val < d - 1 → (idx k).val = k.val * t + 1) ∧
        (idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 2))) :
    cycleGraph 4 ↪g sortedGraph (tSpreadBorel t (tupleMonomial R idx)) := by
  classical
  have hb_all : ∀ k : Fin d, k.val * t + 1 ≤ (idx k).val := fun k ↦ by
    have hgap := hidx.add_mul_le (Fin.le_def.mpr (Nat.zero_le k.val) : (⟨0, by omega⟩ : Fin d) ≤ k)
    simpa [h0, Nat.add_comm] using hgap
  by_cases hex : ∃ k : Fin d, k.val < d - 1 ∧ k.val * t + 2 ≤ (idx k).val
  · let k₀ : Fin d := hex.choose
    have hk₀_lt : k₀.val < d - 1 := hex.choose_spec.1
    have hk₀_ge : k₀.val * t + 2 ≤ (idx k₀).val := hex.choose_spec.2
    let j₂ : Fin d := ⟨d - 2, by omega⟩; let j₃ : Fin d := ⟨d - 1, by omega⟩
    have hj₂ : (d - 2) * t + 2 ≤ (idx j₂).val := by
      have hgap := hidx.add_mul_le (Fin.le_def.mpr (by dsimp [j₂]; omega) : k₀ ≤ j₂)
      have hmul : k₀.val * t + (d - 2 - k₀.val) * t = (d - 2) * t := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
      dsimp [j₂] at hgap ⊢; omega
    have hj₃ : (d - 1) * t + 2 ≤ (idx j₃).val := by
      have hsucc := hidx.add_le_of_succ (j₁ := j₂) (j₂ := j₃) (by dsimp [j₂, j₃]; omega)
      have hmul : (d - 2) * t + t = (d - 1) * t := by
        simpa [show d - 2 + 1 = d - 1 by omega] using (Nat.succ_mul (d - 2) t).symm
      dsimp [j₂, j₃] at hsucc hj₂ ⊢; omega
    exact liftBorelCycleFour hidx (borelCycleFourSuffixC hd ht hb_all hj₂ hj₃)
  · push Not at hex
    have hinit : ∀ k : Fin d, k.val < d - 1 → (idx k).val = k.val * t + 1 := fun k hk ↦ by
      have := hb_all k; have := hex k hk; omega
    have hne1 : (idx ⟨d - 1, by omega⟩).val ≠ (d - 1) * t + 1 := fun heq ↦
      hnot (Or.inl fun k ↦ (lt_or_eq_of_le (by omega : k.val ≤ d - 1)).elim (hinit k) fun hk ↦
        (Fin.ext hk : k = ⟨d - 1, by omega⟩) ▸ heq)
    have hne2 : (idx ⟨d - 1, by omega⟩).val ≠ (d - 1) * t + 2 := fun heq ↦
      hnot (Or.inr ⟨hinit, heq⟩)
    have hb1 : (d - 1) * t + 3 ≤ (idx ⟨d - 1, by omega⟩).val := by
      have := hb_all ⟨d - 1, by omega⟩; dsimp at this; omega
    exact liftBorelCycleFour hidx (borelCycleFourSuffixD hd ht hb_all hb1)

/-- **Chordality classification for `3 ≤ d` and `(idx 0).val = 1`.** Over a nontrivial commutative
semiring `R`, for `3 ≤ d`, `1 ≤ t`, and a `t`-spread tuple `idx : Fin d → Fin n` with
`(idx ⟨0, _⟩).val = 1`, the sorted graph of `tSpreadBorel t (tupleMonomial R idx)` is chordal if
and only if `(idx k).val = k.val * t + 1` for all `k`, or `(idx k).val = k.val * t + 1` for all
`k.val < d - 1` and `(idx ⟨d - 1, _⟩).val = (d - 1) * t + 2`. -/
theorem isChordal_sortedGraph_tSpreadBorel_of_zero_eq_one_iff (hd : 3 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx)
    (h0 : (idx ⟨0, by omega⟩).val = 1) :
    (sortedGraph (tSpreadBorel t (tupleMonomial R idx))).IsChordal ↔
      (∀ k : Fin d, (idx k).val = k.val * t + 1) ∨
      ((∀ k : Fin d, k.val < d - 1 → (idx k).val = k.val * t + 1) ∧
        (idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 2) :=
  ⟨fun hch ↦ by
    by_contra hnot
    exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hch 4 le_rfl).false
      (cycleFourEmbeddingTSpreadBorelOfZeroEqOne hd ht hidx h0 hnot),
   fun h ↦ h.elim (isChordal_sortedGraph_tSpreadBorel_of_eq_mul_add_one hd ht hidx)
    fun ⟨hinit, hlast⟩ ↦
      isChordal_sortedGraph_tSpreadBorel_of_init_add_one_last_add_two hd ht hidx hinit hlast⟩

/-- Induced `4`-cycle embedding `cycleGraph 4 ↪g sortedGraph (tSpreadBorel t (tupleMonomial R idx))`
for any `t`-spread tuple `idx : Fin d → Fin n` (`3 ≤ d`, `1 ≤ t`) with `2 ≤ (idx ⟨0, _⟩).val`. -/
@[no_expose] noncomputable def cycleFourEmbeddingTSpreadBorelOfTwoLeZero (hd : 3 ≤ d)
    (ht : 1 ≤ t) {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx)
    (h0 : 2 ≤ (idx ⟨0, by omega⟩).val) :
    cycleGraph 4 ↪g sortedGraph (tSpreadBorel t (tupleMonomial R idx)) := by
  have hb_all : ∀ k : Fin d, k.val * t + 2 ≤ (idx k).val := fun k ↦ by
    have hgap := hidx.add_mul_le (Fin.le_def.mpr (Nat.zero_le k.val) : (⟨0, by omega⟩ : Fin d) ≤ k)
    dsimp at hgap; omega
  exact liftBorelCycleFour hidx (borelCycleFourSuffixC hd ht
    (fun k ↦ by have := hb_all k; omega) (hb_all ⟨d - 2, by omega⟩) (hb_all ⟨d - 1, by omega⟩))

/-- Over a nontrivial commutative semiring `R`, for `3 ≤ d`, `1 ≤ t`, and any `t`-spread tuple
`idx : Fin d → Fin n` with `2 ≤ (idx ⟨0, _⟩).val`, the sorted graph of
`tSpreadBorel t (tupleMonomial R idx)` is not chordal. -/
theorem not_isChordal_sortedGraph_tSpreadBorel_of_two_le_zero (hd : 3 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx)
    (h0 : 2 ≤ (idx ⟨0, by omega⟩).val) :
    ¬ (sortedGraph (tSpreadBorel t (tupleMonomial R idx))).IsChordal :=
  fun hch ↦ (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hch 4 le_rfl).false
    (cycleFourEmbeddingTSpreadBorelOfTwoLeZero hd ht hidx h0)

end HigherDegree

end Papers.arxiv_2107_05435
