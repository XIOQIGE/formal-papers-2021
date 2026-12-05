module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Martínez-Pérez, José M. Rodríguez,
   "Upper and lower bounds for topological indices on unicyclic graphs", arXiv:2103.07705,
   https://arxiv.org/abs/2103.07705. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07705.ConvexHelpers
public import Papers.arxiv_2103_07705.MaxDegreeGraphs

/-!
# Extremal Topological Index Bounds for Unicyclic Graphs with Fixed Maximum Degree

Formalization (in Lean 4 with standard Lean axioms) of the topological index inequalities and
extremal graph characterizations in Section 4 of Martínez-Pérez and Rodríguez,
*Upper and lower bounds for topological indices on unicyclic graphs* (`arXiv:2103.07705v1`,
lines 796–1071):

1. **General additive and multiplicative vertex-degree index bounds (`I_f`, `II_f`)**:
   - Convex/concave `f` on `[1, ∞)` (Theorems 4.3–4.6: `t:Ifuni_minD`, `t:Ifuni_maxD`,
     `t:If2uni_maxD`, `t:If2uni_minD`), with attainment on `\mathcal{H}_n^\Delta` and
     `\mathcal{K}_n^\Delta` and `iff` characterizations under strict convexity/concavity.
   - Log-convex/log-concave `f > 0` on `[1, ∞)` (Theorems 4.7–4.10: `t:IIfuni_D_min`,
     `t:IIfuni_D_max`, `t:IIf2uni_D_max`, `t:IIf2uni_D_min`), with attainment and strict `iff`
     characterizations.
2. **Variable first Zagreb index `M_1^\alpha` and classical specializations (`M_1`, `F`, `ID`)**:
   - Theorems 4.11–4.14 (`t:m1uni_D_min`, `t:m1uni_D_max`, `t:m1bisuni_D_max`, `t:m1bisuni_D_min`)
     and Corollaries 4.15–4.16 (`c:m1uni_D_min`, `c:m1uni_D_max`).
3. **Variable sum exdeg, modified Narumi–Katayama, and Narumi–Katayama indices**:
   - Theorems 4.17–4.22 (`t:SEI2`, `t:SEI3`, `t:p2uni_D_min`, `t:p2uni_D_max`, `t:p1uni_D_max`,
     `t:p1uni_D_min`).

## Main declarations

* `Papers.arxiv_2103_07705.IsUnicyclic.addVertexIndex_ge_of_convexOn_maxDegree`,
  `Papers.arxiv_2103_07705.IsUnicyclic.strict_addVertexIndex_min_eq_iff_inClassH`
* `Papers.arxiv_2103_07705.IsUnicyclic.addVertexIndex_le_of_convexOn_maxDegree`,
  `Papers.arxiv_2103_07705.IsUnicyclic.strict_addVertexIndex_max_eq_iff_inClassK`
* `Papers.arxiv_2103_07705.IsUnicyclic.addVertexIndex_le_of_concaveOn_maxDegree`,
  `Papers.arxiv_2103_07705.IsUnicyclic.strict_addVertexIndex_max_eq_iff_inClassH`
* `Papers.arxiv_2103_07705.IsUnicyclic.addVertexIndex_ge_of_concaveOn_maxDegree`,
  `Papers.arxiv_2103_07705.IsUnicyclic.strict_addVertexIndex_min_eq_iff_inClassK`
* `Papers.arxiv_2103_07705.IsUnicyclic.mulVertexIndex_ge_of_log_convexOn_maxDegree`,
  `Papers.arxiv_2103_07705.IsUnicyclic.strict_mulVertexIndex_min_eq_iff_inClassH`
* `Papers.arxiv_2103_07705.IsUnicyclic.mulVertexIndex_le_of_log_convexOn_maxDegree`,
  `Papers.arxiv_2103_07705.IsUnicyclic.strict_mulVertexIndex_max_eq_iff_inClassK`
* `Papers.arxiv_2103_07705.IsUnicyclic.mulVertexIndex_le_of_log_concaveOn_maxDegree`,
  `Papers.arxiv_2103_07705.IsUnicyclic.strict_mulVertexIndex_max_eq_iff_inClassH`
* `Papers.arxiv_2103_07705.IsUnicyclic.mulVertexIndex_ge_of_log_concaveOn_maxDegree`,
  `Papers.arxiv_2103_07705.IsUnicyclic.strict_mulVertexIndex_min_eq_iff_inClassK`
* `Papers.arxiv_2103_07705.IsUnicyclic.genZerothOrderRandicIndex_min_of_maxDegree`,
  `Papers.arxiv_2103_07705.IsUnicyclic.genZerothOrderRandicIndex_max_of_maxDegree`,
  `Papers.arxiv_2103_07705.IsUnicyclic.genZerothOrderRandicIndex_max_of_mem_Ioo_maxDegree`,
  `Papers.arxiv_2103_07705.IsUnicyclic.genZerothOrderRandicIndex_min_of_mem_Ioo_maxDegree`,
  `Papers.arxiv_2103_07705.IsUnicyclic.zagreb_forgotten_inverseDegree_min_of_maxDegree`,
  `Papers.arxiv_2103_07705.IsUnicyclic.zagreb_forgotten_inverseDegree_max_of_maxDegree`
* `Papers.arxiv_2103_07705.IsUnicyclic.variableSumExdegIndex_min_of_maxDegree`,
  `Papers.arxiv_2103_07705.IsUnicyclic.variableSumExdegIndex_max_of_maxDegree`,
  `Papers.arxiv_2103_07705.IsUnicyclic.mulSecondZagrebIndex_min_of_maxDegree`,
  `Papers.arxiv_2103_07705.IsUnicyclic.mulSecondZagrebIndex_max_of_maxDegree`,
  `Papers.arxiv_2103_07705.IsUnicyclic.narumiKatayama_max_of_maxDegree`,
  `Papers.arxiv_2103_07705.IsUnicyclic.narumiKatayama_min_of_maxDegree`

## Source correspondence

Read against Section 4 (``, lines 796–1071) of `arXiv:2103.07705v1`.

## Formalization Notes

In Theorems 4.3–4.10 (`t:Ifuni_minD`, `t:Ifuni_maxD`, `t:If2uni_maxD`, `t:If2uni_minD`,
`t:IIfuni_D_min`, `t:IIfuni_D_max`, `t:IIf2uni_D_max`, and `t:IIf2uni_D_min`, lines 796–916), the
`only if` characterizations of equality require `f` (respectively `log ∘ f`) to be strictly convex
or strictly concave rather than merely convex or concave; for affine `f` or constant `f = 1`,
every unicyclic graph of maximum degree `\Delta` attains the bound (see `Errata.lean` and
`README.md#formalization-notes`). Both the convex/concave attainment results and the
strict-convexity/concavity `iff`
characterizations are formalized below.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2103_07705

/-! ### 1. Private Helpers for `ySeq`, `zSeq`, `\mathcal{H}_n^\Delta`, and `\mathcal{K}_n^\Delta` -/

section Helpers

private lemma ySeq_mem_Ici_one {n Δ : ℕ} (hn : 4 ≤ n) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ n - 1)
    (i : Fin n) : ySeq n Δ i ∈ Set.Ici (1 : ℝ) := by
  have hy : 1 ≤ ySeqNat n Δ i := (ySeqNat_mem_S2nDelta hn hΔ1 hΔ2).1.2.2.1 i
  rw [Set.mem_Ici, ySeq_def]
  exact_mod_cast hy

private lemma zSeq_mem_Ici_one {n Δ : ℕ} (hn : 4 ≤ n) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ n - 1)
    (i : Fin n) : zSeq n Δ i ∈ Set.Ici (1 : ℝ) := by
  have hz : 1 ≤ zSeqNat n Δ i := (zSeqNat_mem_S2nDelta hn hΔ1 hΔ2).1.2.2.1 i
  rw [Set.mem_Ici, zSeq_def]
  exact_mod_cast hz

private lemma exists_inClassH {n Δ : ℕ} (hn : 4 ≤ n) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ n - 1) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = n ∧ G.maxDegree = Δ ∧ InClassH G Δ := by
  let k : ℕ := n - Δ + 2
  let m : Fin (Δ - 2) → ℕ := fun _ ↦ 1
  have hcard : Fintype.card (CycleAttachedPathVertex k (Δ - 2) m) = n := by
    rw [card_cycleAttachedPathVertex]
    simp only [k, m, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  have hH : InClassH (cycleWithAttachedPaths k m) Δ :=
    ⟨k, m, by omega, by omega, fun _ ↦ le_rfl, (card_cycleAttachedPathVertex k m).symm,
      ⟨SimpleGraph.Iso.refl⟩⟩
  refine ⟨CycleAttachedPathVertex k (Δ - 2) m, inferInstance, cycleWithAttachedPaths k m,
    inferInstance, hcard, ?_, hH⟩
  exact hH.maxDegree_eq (by omega) hΔ1

/-- Every graph in `\mathcal{H}_n^\Delta` attains the additive lower/upper bound value. -/
theorem InClassH.addVertexIndex_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hn : 4 ≤ Fintype.card V) (hΔ1 : 3 ≤ Δ)
    (hΔ2 : Δ ≤ Fintype.card V - 1) (hH : InClassH G Δ) (f : ℝ → ℝ) :
    addVertexIndex G f =
      f (Δ : ℝ) + ((Fintype.card V : ℝ) - (Δ : ℝ) + 1) * f 2 + ((Δ : ℝ) - 2) * f 1 := by
  rw [addVertexIndex_eq_sum_sortedDegSeq, hH.sortedDegSeq_eq hn hΔ1,
    sum_ySeq_comp hn hΔ1 hΔ2]

/-- Every graph in `\mathcal{H}_n^\Delta` attains the multiplicative lower/upper bound value. -/
theorem InClassH.mulVertexIndex_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hn : 4 ≤ Fintype.card V) (hΔ1 : 3 ≤ Δ)
    (hΔ2 : Δ ≤ Fintype.card V - 1) (hH : InClassH G Δ) (f : ℝ → ℝ) :
    mulVertexIndex G f = f (Δ : ℝ) * f 2 ^ (Fintype.card V - Δ + 1) * f 1 ^ (Δ - 2) := by
  rw [mulVertexIndex_eq_prod_sortedDegSeq, hH.sortedDegSeq_eq hn hΔ1,
    prod_ySeq_comp hn hΔ1 hΔ2]

private lemma InClassK.addVertexIndex_eq_case1 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hn : 4 ≤ Fintype.card V) (hΔ1 : 3 ≤ Δ)
    (hΔ2 : Δ ≤ Fintype.card V - 1)
    (hc : Fintype.card V / (Δ - 1) = 1 ∨ Fintype.card V = 2 * Δ - 2)
    (hK : InClassK G Δ) (f : ℝ → ℝ) :
    addVertexIndex G f =
      f (Δ : ℝ) + f ((Fintype.card V : ℝ) - (Δ : ℝ) + 1) + f 2 +
        ((Fintype.card V : ℝ) - 3) * f 1 := by
  rw [addVertexIndex_eq_sum_sortedDegSeq, hK.2, sum_zSeq_comp_case1 hn hΔ1 hΔ2 hc]

private lemma InClassK.addVertexIndex_eq_case2 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hn : 4 ≤ Fintype.card V) (hΔ1 : 3 ≤ Δ)
    (hΔ2 : Δ ≤ Fintype.card V - 1)
    (hc : ¬(Fintype.card V / (Δ - 1) = 1 ∨ Fintype.card V = 2 * Δ - 2))
    (hK : InClassK G Δ) (f : ℝ → ℝ) :
    let q := Fintype.card V / (Δ - 1)
    addVertexIndex G f =
      (q : ℝ) * f (Δ : ℝ) + f ((Fintype.card V : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) +
        ((Fintype.card V : ℝ) - (q : ℝ) - 1) * f 1 := by
  rw [addVertexIndex_eq_sum_sortedDegSeq, hK.2]
  exact sum_zSeq_comp_case2 hn hΔ1 hΔ2 hc f

private lemma InClassK.mulVertexIndex_eq_case1 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hn : 4 ≤ Fintype.card V) (hΔ1 : 3 ≤ Δ)
    (hΔ2 : Δ ≤ Fintype.card V - 1)
    (hc : Fintype.card V / (Δ - 1) = 1 ∨ Fintype.card V = 2 * Δ - 2)
    (hK : InClassK G Δ) (f : ℝ → ℝ) :
    mulVertexIndex G f =
      f (Δ : ℝ) * f ((Fintype.card V : ℝ) - (Δ : ℝ) + 1) * f 2 * f 1 ^ (Fintype.card V - 3) := by
  rw [mulVertexIndex_eq_prod_sortedDegSeq, hK.2, prod_zSeq_comp_case1 hn hΔ1 hΔ2 hc]

private lemma InClassK.mulVertexIndex_eq_case2 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hn : 4 ≤ Fintype.card V) (hΔ1 : 3 ≤ Δ)
    (hΔ2 : Δ ≤ Fintype.card V - 1)
    (hc : ¬(Fintype.card V / (Δ - 1) = 1 ∨ Fintype.card V = 2 * Δ - 2))
    (hK : InClassK G Δ) (f : ℝ → ℝ) :
    let q := Fintype.card V / (Δ - 1)
    mulVertexIndex G f =
      f (Δ : ℝ) ^ q * f ((Fintype.card V : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) *
        f 1 ^ (Fintype.card V - q - 1) := by
  rw [mulVertexIndex_eq_prod_sortedDegSeq, hK.2]
  exact prod_zSeq_comp_case2 hn hΔ1 hΔ2 hc f

private lemma sum_comp_eq_iff_eq_of_antitone_strictConcaveOn' {n : ℕ} {x y : Fin n → ℝ}
    {I : Set ℝ} {f : ℝ → ℝ} (hxy : TauCeti.MajorizedBy x y) (hx : Antitone x)
    (hy_anti : Antitone y) (hf : StrictConcaveOn ℝ I f) (hy : ∀ i, y i ∈ I) :
    ∑ i, f (x i) = ∑ i, f (y i) ↔ x = y := by
  have hneg := hxy.sum_comp_eq_iff_eq_of_antitone_strictConvexOn hx hy_anti hf.neg hy
  simpa only [Pi.neg_apply, Finset.sum_neg_distrib, neg_inj] using hneg

private lemma prod_comp_eq_iff_eq_of_antitone_log_strictConvexOn' {n : ℕ} {x y : Fin n → ℝ}
    {I : Set ℝ} {f : ℝ → ℝ} (hxy : TauCeti.MajorizedBy x y) (hx : Antitone x)
    (hy_anti : Antitone y) (hf : StrictConvexOn ℝ I (Real.log ∘ f))
    (hf_pos : ∀ t ∈ I, 0 < f t) (hy : ∀ i, y i ∈ I) :
    ∏ i, f (x i) = ∏ i, f (y i) ↔ x = y := by
  rw [prod_comp_eq_iff_decSort_eq_of_log_strictConvexOn hxy hf hf_pos hy,
    TauCeti.decSort_eq_self_of_antitone hx, TauCeti.decSort_eq_self_of_antitone hy_anti]

private lemma prod_comp_eq_iff_eq_of_antitone_log_strictConcaveOn' {n : ℕ} {x y : Fin n → ℝ}
    {I : Set ℝ} {f : ℝ → ℝ} (hxy : TauCeti.MajorizedBy x y) (hx : Antitone x)
    (hy_anti : Antitone y) (hf : StrictConcaveOn ℝ I (Real.log ∘ f))
    (hf_pos : ∀ t ∈ I, 0 < f t) (hy : ∀ i, y i ∈ I) :
    ∏ i, f (x i) = ∏ i, f (y i) ↔ x = y := by
  rw [prod_comp_eq_iff_decSort_eq_of_log_strictConcaveOn hxy hf hf_pos hy,
    TauCeti.decSort_eq_self_of_antitone hx, TauCeti.decSort_eq_self_of_antitone hy_anti]

private lemma rpow_two_d (x : ℝ) : x ^ (2 : ℝ) = x ^ 2 := by exact_mod_cast Real.rpow_natCast x 2

private lemma rpow_three_d (x : ℝ) : x ^ (3 : ℝ) = x ^ 3 := by exact_mod_cast Real.rpow_natCast x 3

private lemma rpow_ySeq_eq (n Δ : ℕ) (α : ℝ) :
    (Δ : ℝ) ^ α + ((n : ℝ) - (Δ : ℝ) + 1) * (2 : ℝ) ^ α + ((Δ : ℝ) - 2) * (1 : ℝ) ^ α =
      (Δ : ℝ) ^ α + ((n : ℝ) - (Δ : ℝ) + 1) * (2 : ℝ) ^ α + (Δ : ℝ) - 2 := by
  rw [Real.one_rpow]; ring

private lemma rpow_zSeq_case1_eq (n Δ : ℕ) (α : ℝ) :
    (Δ : ℝ) ^ α + ((n : ℝ) - (Δ : ℝ) + 1) ^ α + (2 : ℝ) ^ α + ((n : ℝ) - 3) * (1 : ℝ) ^ α =
      (Δ : ℝ) ^ α + ((n : ℝ) - (Δ : ℝ) + 1) ^ α + (2 : ℝ) ^ α + (n : ℝ) - 3 := by
  rw [Real.one_rpow]; ring

private lemma rpow_zSeq_case2_eq (n Δ q : ℕ) (α : ℝ) :
    (q : ℝ) * (Δ : ℝ) ^ α + ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) ^ α +
        ((n : ℝ) - (q : ℝ) - 1) * (1 : ℝ) ^ α =
      (q : ℝ) * (Δ : ℝ) ^ α + ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) ^ α +
        (n : ℝ) - (q : ℝ) - 1 := by
  rw [Real.one_rpow]; ring

private lemma not_case1_iff_two_le_quot {n Δ : ℕ} (hn : 4 ≤ n) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ n - 1) :
    ¬(n / (Δ - 1) = 1 ∨ n = 2 * Δ - 2) ↔ 1 < n / (Δ - 1) ∧ n ≠ 2 * Δ - 2 := by
  have hd : 0 < Δ - 1 := by omega
  have hq1 : 1 ≤ n / (Δ - 1) := Nat.div_pos (by omega) hd
  constructor
  · intro h; push Not at h; exact ⟨by omega, h.2⟩
  · rintro ⟨hq2, hne⟩ (h1 | h2) <;> omega

end Helpers

/-! ### 2. General Additive and Multiplicative Bounds (`I_f`, `II_f`) -/

section GeneralMaxDegreeBounds

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Convex lower bound and attainment for `I_f(G)` on unicyclic graphs with `n ≥ 4` vertices and
maximum degree `Δ ≥ 3`: `I_f(G) ≥ f(Δ) + (n - Δ + 1) f(2) + (Δ - 2) f(1)`, attained by every
`H ∈ \mathcal{H}_n^\Delta`. -/
theorem IsUnicyclic.addVertexIndex_ge_of_convexOn_maxDegree (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici (1 : ℝ)) f) :
    let n := Fintype.card V
    let Δ := G.maxDegree
    (f (Δ : ℝ) + ((n : ℝ) - (Δ : ℝ) + 1) * f 2 + ((Δ : ℝ) - 2) * f 1 ≤ addVertexIndex G f) ∧
    (∀ (H : SimpleGraph V) [DecidableRel H.Adj], InClassH H Δ →
      addVertexIndex H f =
        f (Δ : ℝ) + ((n : ℝ) - (Δ : ℝ) + 1) * f 2 + ((Δ : ℝ) - 2) * f 1) ∧
    (∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      Fintype.card W = n ∧ H.maxDegree = Δ ∧ InClassH H Δ ∧
      addVertexIndex H f =
        f (Δ : ℝ) + ((n : ℝ) - (Δ : ℝ) + 1) * f 2 + ((Δ : ℝ) - 2) * f 1) := by
  have hΔ2 : G.maxDegree ≤ Fintype.card V - 1 := maxDegree_le_card_sub_one G
  refine ⟨?_, fun H _ hH ↦ hH.addVertexIndex_eq hn hΔ hΔ2 f, ?_⟩
  · rw [← sum_ySeq_comp hn hΔ hΔ2 f, addVertexIndex_eq_sum_sortedDegSeq]
    exact (IsUnicyclic.ySeq_majorizedBy_sortedDegSeq hG hn hΔ).sum_comp_le_of_convexOn hf
      (IsUnicyclic.one_le_sortedDegSeq hG)
  · obtain ⟨W, instW, H, instH, hW, hmax, hH⟩ := exists_inClassH hn hΔ hΔ2
    refine ⟨W, instW, H, instH, hW, hmax, hH, ?_⟩
    rw [← hW]; exact hH.addVertexIndex_eq (by omega) hΔ (by omega) f

/-- When `f` is strictly convex on `[1, ∞)`, equality in the lower bound for `I_f(G)` holds iff
`G ∈ \mathcal{H}_n^\Delta`. -/
theorem IsUnicyclic.strict_addVertexIndex_min_eq_iff_inClassH (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Ici (1 : ℝ)) f) :
    addVertexIndex G f =
      f (G.maxDegree : ℝ) + ((Fintype.card V : ℝ) - (G.maxDegree : ℝ) + 1) * f 2 +
        ((G.maxDegree : ℝ) - 2) * f 1 ↔
      InClassH G G.maxDegree := by
  have hΔ2 : G.maxDegree ≤ Fintype.card V - 1 := maxDegree_le_card_sub_one G
  have heq := (IsUnicyclic.ySeq_majorizedBy_sortedDegSeq hG hn hΔ
    ).sum_comp_eq_iff_eq_of_antitone_strictConvexOn
    (ySeq_antitone (by omega)) (sortedDegSeq_antitone G) hf (IsUnicyclic.one_le_sortedDegSeq hG)
  rw [addVertexIndex_eq_sum_sortedDegSeq, ← sum_ySeq_comp hn hΔ hΔ2 f, eq_comm, heq,
    eq_comm, inClassH_iff_isUnicyclic_and_sortedDegSeq_eq hn hΔ]
  exact ⟨fun h ↦ ⟨hG, h⟩, fun h ↦ h.2⟩

/-- Convex two-case upper bound and attainment for `I_f(G)` on unicyclic graphs with `n ≥ 4`
vertices and maximum degree `Δ ≥ 3` (`q = ⌊n / (Δ - 1)⌋`), attained by `graphK n Δ` in
`\mathcal{K}_n^\Delta`. -/
theorem IsUnicyclic.addVertexIndex_le_of_convexOn_maxDegree (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici (1 : ℝ)) f) :
    let n := Fintype.card V
    let Δ := G.maxDegree
    let q := n / (Δ - 1)
    ((q = 1 ∨ n = 2 * Δ - 2) →
      addVertexIndex G f ≤ f (Δ : ℝ) + f ((n : ℝ) - (Δ : ℝ) + 1) + f 2 + ((n : ℝ) - 3) * f 1) ∧
    ((1 < q ∧ n ≠ 2 * Δ - 2) →
      addVertexIndex G f ≤
        (q : ℝ) * f (Δ : ℝ) + f ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) +
          ((n : ℝ) - (q : ℝ) - 1) * f 1) ∧
    (Fintype.card (GraphKVertex n Δ) = n ∧ (graphK n Δ).maxDegree = Δ ∧
      InClassK (graphK n Δ) Δ ∧
      ((q = 1 ∨ n = 2 * Δ - 2) →
        addVertexIndex (graphK n Δ) f =
          f (Δ : ℝ) + f ((n : ℝ) - (Δ : ℝ) + 1) + f 2 + ((n : ℝ) - 3) * f 1) ∧
      ((1 < q ∧ n ≠ 2 * Δ - 2) →
        addVertexIndex (graphK n Δ) f =
          (q : ℝ) * f (Δ : ℝ) + f ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) +
            ((n : ℝ) - (q : ℝ) - 1) * f 1)) := by
  have hΔ2 : G.maxDegree ≤ Fintype.card V - 1 := maxDegree_le_card_sub_one G
  have hmaj : addVertexIndex G f ≤ ∑ i, f (zSeq (Fintype.card V) G.maxDegree i) := by
    rw [addVertexIndex_eq_sum_sortedDegSeq]
    exact (IsUnicyclic.sortedDegSeq_majorizedBy_zSeq hG hn hΔ).sum_comp_le_of_convexOn hf
      (zSeq_mem_Ici_one hn hΔ hΔ2)
  have hcardK := card_graphK hn hΔ hΔ2
  have hK := graphK_inClassK hn hΔ hΔ2
  refine ⟨fun hc ↦ hmaj.trans_eq (sum_zSeq_comp_case1 hn hΔ hΔ2 hc f), fun hc ↦ ?_,
    hcardK, graphK_maxDegree hn hΔ hΔ2, hK, fun hc ↦ ?_, fun hc ↦ ?_⟩
  · have hc' : ¬(Fintype.card V / (G.maxDegree - 1) = 1 ∨ Fintype.card V = 2 * G.maxDegree - 2) :=
      (not_case1_iff_two_le_quot hn hΔ hΔ2).mpr hc
    exact hmaj.trans_eq (sum_zSeq_comp_case2 hn hΔ hΔ2 hc' f)
  · have hcK : Fintype.card (GraphKVertex (Fintype.card V) G.maxDegree) / (G.maxDegree - 1) = 1 ∨
        Fintype.card (GraphKVertex (Fintype.card V) G.maxDegree) = 2 * G.maxDegree - 2 := by
      rwa [hcardK]
    have heq := hK.addVertexIndex_eq_case1 (by omega) hΔ (by omega) hcK f
    simpa only [hcardK] using heq
  · have hcK : ¬(Fintype.card (GraphKVertex (Fintype.card V) G.maxDegree) / (G.maxDegree - 1) = 1 ∨
        Fintype.card (GraphKVertex (Fintype.card V) G.maxDegree) = 2 * G.maxDegree - 2) := by
      rw [hcardK]; exact (not_case1_iff_two_le_quot hn hΔ hΔ2).mpr hc
    have heq := hK.addVertexIndex_eq_case2 (by omega) hΔ (by omega) hcK f
    simpa only [hcardK] using heq

/-- When `f` is strictly convex on `[1, ∞)`, equality in the two-case upper bound for `I_f(G)`
holds iff `G ∈ \mathcal{K}_n^\Delta`. -/
theorem IsUnicyclic.strict_addVertexIndex_max_eq_iff_inClassK (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Ici (1 : ℝ)) f) :
    let n := Fintype.card V
    let Δ := G.maxDegree
    let q := n / (Δ - 1)
    ((q = 1 ∨ n = 2 * Δ - 2) →
      (addVertexIndex G f =
        f (Δ : ℝ) + f ((n : ℝ) - (Δ : ℝ) + 1) + f 2 + ((n : ℝ) - 3) * f 1 ↔ InClassK G Δ)) ∧
    ((1 < q ∧ n ≠ 2 * Δ - 2) →
      (addVertexIndex G f =
        (q : ℝ) * f (Δ : ℝ) + f ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) +
          ((n : ℝ) - (q : ℝ) - 1) * f 1 ↔ InClassK G Δ)) := by
  have hΔ2 : G.maxDegree ≤ Fintype.card V - 1 := maxDegree_le_card_sub_one G
  have heq := (IsUnicyclic.sortedDegSeq_majorizedBy_zSeq hG hn hΔ
    ).sum_comp_eq_iff_eq_of_antitone_strictConvexOn
    (sortedDegSeq_antitone G) (zSeq_antitone hn hΔ hΔ2) hf (zSeq_mem_Ici_one hn hΔ hΔ2)
  have hiff : addVertexIndex G f = ∑ i, f (zSeq (Fintype.card V) G.maxDegree i) ↔
      InClassK G G.maxDegree := by
    rw [addVertexIndex_eq_sum_sortedDegSeq, heq, inClassK_iff]
    exact ⟨fun h ↦ ⟨hG, h⟩, fun h ↦ h.2⟩
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · rwa [← sum_zSeq_comp_case1 hn hΔ hΔ2 hc f]
  · have hc' := (not_case1_iff_two_le_quot hn hΔ hΔ2).mpr hc
    rwa [← sum_zSeq_comp_case2 hn hΔ hΔ2 hc' f]

/-- Concave upper bound and attainment for `I_f(G)` on unicyclic graphs with `n ≥ 4` vertices and
maximum degree `Δ ≥ 3`: `I_f(G) ≤ f(Δ) + (n - Δ + 1) f(2) + (Δ - 2) f(1)`, attained by every
`H ∈ \mathcal{H}_n^\Delta`. -/
theorem IsUnicyclic.addVertexIndex_le_of_concaveOn_maxDegree (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Ici (1 : ℝ)) f) :
    let n := Fintype.card V
    let Δ := G.maxDegree
    (addVertexIndex G f ≤ f (Δ : ℝ) + ((n : ℝ) - (Δ : ℝ) + 1) * f 2 + ((Δ : ℝ) - 2) * f 1) ∧
    (∀ (H : SimpleGraph V) [DecidableRel H.Adj], InClassH H Δ →
      addVertexIndex H f =
        f (Δ : ℝ) + ((n : ℝ) - (Δ : ℝ) + 1) * f 2 + ((Δ : ℝ) - 2) * f 1) ∧
    (∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      Fintype.card W = n ∧ H.maxDegree = Δ ∧ InClassH H Δ ∧
      addVertexIndex H f =
        f (Δ : ℝ) + ((n : ℝ) - (Δ : ℝ) + 1) * f 2 + ((Δ : ℝ) - 2) * f 1) := by
  have hΔ2 : G.maxDegree ≤ Fintype.card V - 1 := maxDegree_le_card_sub_one G
  refine ⟨?_, fun H _ hH ↦ hH.addVertexIndex_eq hn hΔ hΔ2 f, ?_⟩
  · rw [← sum_ySeq_comp hn hΔ hΔ2 f, addVertexIndex_eq_sum_sortedDegSeq]
    exact (IsUnicyclic.ySeq_majorizedBy_sortedDegSeq hG hn hΔ).sum_comp_ge_of_concaveOn hf
      (IsUnicyclic.one_le_sortedDegSeq hG)
  · obtain ⟨W, instW, H, instH, hW, hmax, hH⟩ := exists_inClassH hn hΔ hΔ2
    refine ⟨W, instW, H, instH, hW, hmax, hH, ?_⟩
    rw [← hW]; exact hH.addVertexIndex_eq (by omega) hΔ (by omega) f

/-- When `f` is strictly concave on `[1, ∞)`, equality in the upper bound for `I_f(G)` holds iff
`G ∈ \mathcal{H}_n^\Delta`. -/
theorem IsUnicyclic.strict_addVertexIndex_max_eq_iff_inClassH (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ (Set.Ici (1 : ℝ)) f) :
    addVertexIndex G f =
      f (G.maxDegree : ℝ) + ((Fintype.card V : ℝ) - (G.maxDegree : ℝ) + 1) * f 2 +
        ((G.maxDegree : ℝ) - 2) * f 1 ↔
      InClassH G G.maxDegree := by
  have hΔ2 : G.maxDegree ≤ Fintype.card V - 1 := maxDegree_le_card_sub_one G
  rw [addVertexIndex_eq_sum_sortedDegSeq, ← sum_ySeq_comp hn hΔ hΔ2 f, eq_comm,
    sum_comp_eq_iff_eq_of_antitone_strictConcaveOn'
      (IsUnicyclic.ySeq_majorizedBy_sortedDegSeq hG hn hΔ) (ySeq_antitone (by omega))
      (sortedDegSeq_antitone G) hf (IsUnicyclic.one_le_sortedDegSeq hG),
    eq_comm, inClassH_iff_isUnicyclic_and_sortedDegSeq_eq hn hΔ]
  exact ⟨fun h ↦ ⟨hG, h⟩, fun h ↦ h.2⟩

/-- Concave two-case lower bound and attainment for `I_f(G)` on unicyclic graphs with `n ≥ 4`
vertices and maximum degree `Δ ≥ 3`, attained by `graphK n Δ ∈ \mathcal{K}_n^\Delta`. -/
theorem IsUnicyclic.addVertexIndex_ge_of_concaveOn_maxDegree (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Ici (1 : ℝ)) f) :
    let n := Fintype.card V
    let Δ := G.maxDegree
    let q := n / (Δ - 1)
    ((q = 1 ∨ n = 2 * Δ - 2) →
      f (Δ : ℝ) + f ((n : ℝ) - (Δ : ℝ) + 1) + f 2 + ((n : ℝ) - 3) * f 1 ≤ addVertexIndex G f) ∧
    ((1 < q ∧ n ≠ 2 * Δ - 2) →
      (q : ℝ) * f (Δ : ℝ) + f ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) +
        ((n : ℝ) - (q : ℝ) - 1) * f 1 ≤ addVertexIndex G f) ∧
    (Fintype.card (GraphKVertex n Δ) = n ∧ (graphK n Δ).maxDegree = Δ ∧
      InClassK (graphK n Δ) Δ ∧
      ((q = 1 ∨ n = 2 * Δ - 2) →
        addVertexIndex (graphK n Δ) f =
          f (Δ : ℝ) + f ((n : ℝ) - (Δ : ℝ) + 1) + f 2 + ((n : ℝ) - 3) * f 1) ∧
      ((1 < q ∧ n ≠ 2 * Δ - 2) →
        addVertexIndex (graphK n Δ) f =
          (q : ℝ) * f (Δ : ℝ) + f ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) +
            ((n : ℝ) - (q : ℝ) - 1) * f 1)) := by
  have hΔ2 : G.maxDegree ≤ Fintype.card V - 1 := maxDegree_le_card_sub_one G
  have hmaj : ∑ i, f (zSeq (Fintype.card V) G.maxDegree i) ≤ addVertexIndex G f := by
    rw [addVertexIndex_eq_sum_sortedDegSeq]
    exact (IsUnicyclic.sortedDegSeq_majorizedBy_zSeq hG hn hΔ).sum_comp_ge_of_concaveOn hf
      (zSeq_mem_Ici_one hn hΔ hΔ2)
  have hcardK := card_graphK hn hΔ hΔ2
  have hK := graphK_inClassK hn hΔ hΔ2
  refine ⟨fun hc ↦ (sum_zSeq_comp_case1 hn hΔ hΔ2 hc f).symm.trans_le hmaj, fun hc ↦ ?_,
    hcardK, graphK_maxDegree hn hΔ hΔ2, hK, fun hc ↦ ?_, fun hc ↦ ?_⟩
  · have hc' := (not_case1_iff_two_le_quot hn hΔ hΔ2).mpr hc
    exact (sum_zSeq_comp_case2 hn hΔ hΔ2 hc' f).symm.trans_le hmaj
  · have hcK : Fintype.card (GraphKVertex (Fintype.card V) G.maxDegree) / (G.maxDegree - 1) = 1 ∨
        Fintype.card (GraphKVertex (Fintype.card V) G.maxDegree) = 2 * G.maxDegree - 2 := by
      rwa [hcardK]
    have heq := hK.addVertexIndex_eq_case1 (by omega) hΔ (by omega) hcK f
    simpa only [hcardK] using heq
  · have hcK : ¬(Fintype.card (GraphKVertex (Fintype.card V) G.maxDegree) / (G.maxDegree - 1) = 1 ∨
        Fintype.card (GraphKVertex (Fintype.card V) G.maxDegree) = 2 * G.maxDegree - 2) := by
      rw [hcardK]; exact (not_case1_iff_two_le_quot hn hΔ hΔ2).mpr hc
    have heq := hK.addVertexIndex_eq_case2 (by omega) hΔ (by omega) hcK f
    simpa only [hcardK] using heq

/-- When `f` is strictly concave on `[1, ∞)`, equality in the two-case lower bound for `I_f(G)`
holds iff `G ∈ \mathcal{K}_n^\Delta`. -/
theorem IsUnicyclic.strict_addVertexIndex_min_eq_iff_inClassK (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ (Set.Ici (1 : ℝ)) f) :
    let n := Fintype.card V
    let Δ := G.maxDegree
    let q := n / (Δ - 1)
    ((q = 1 ∨ n = 2 * Δ - 2) →
      (addVertexIndex G f =
        f (Δ : ℝ) + f ((n : ℝ) - (Δ : ℝ) + 1) + f 2 + ((n : ℝ) - 3) * f 1 ↔ InClassK G Δ)) ∧
    ((1 < q ∧ n ≠ 2 * Δ - 2) →
      (addVertexIndex G f =
        (q : ℝ) * f (Δ : ℝ) + f ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) +
          ((n : ℝ) - (q : ℝ) - 1) * f 1 ↔ InClassK G Δ)) := by
  have hΔ2 : G.maxDegree ≤ Fintype.card V - 1 := maxDegree_le_card_sub_one G
  have hiff : addVertexIndex G f = ∑ i, f (zSeq (Fintype.card V) G.maxDegree i) ↔
      InClassK G G.maxDegree := by
    rw [addVertexIndex_eq_sum_sortedDegSeq,
      sum_comp_eq_iff_eq_of_antitone_strictConcaveOn'
        (IsUnicyclic.sortedDegSeq_majorizedBy_zSeq hG hn hΔ) (sortedDegSeq_antitone G)
        (zSeq_antitone hn hΔ hΔ2) hf (zSeq_mem_Ici_one hn hΔ hΔ2), inClassK_iff]
    exact ⟨fun h ↦ ⟨hG, h⟩, fun h ↦ h.2⟩
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · rwa [← sum_zSeq_comp_case1 hn hΔ hΔ2 hc f]
  · have hc' := (not_case1_iff_two_le_quot hn hΔ hΔ2).mpr hc
    rwa [← sum_zSeq_comp_case2 hn hΔ hΔ2 hc' f]

/-- Log-convex lower bound and attainment for `II_f(G)` on unicyclic graphs with `n ≥ 4` vertices
and maximum degree `Δ ≥ 3`: for `f > 0` on `[1, ∞)` with `log ∘ f` convex,
`II_f(G) ≥ f(Δ) f(2)^{n - Δ + 1} f(1)^{Δ - 2}`, attained by every `H ∈ \mathcal{H}_n^\Delta`. -/
theorem IsUnicyclic.mulVertexIndex_ge_of_log_convexOn_maxDegree (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ici (1 : ℝ), 0 < f t)
    (hf : ConvexOn ℝ (Set.Ici (1 : ℝ)) (Real.log ∘ f)) :
    let n := Fintype.card V
    let Δ := G.maxDegree
    (f (Δ : ℝ) * f 2 ^ (n - Δ + 1) * f 1 ^ (Δ - 2) ≤ mulVertexIndex G f) ∧
    (∀ (H : SimpleGraph V) [DecidableRel H.Adj], InClassH H Δ →
      mulVertexIndex H f = f (Δ : ℝ) * f 2 ^ (n - Δ + 1) * f 1 ^ (Δ - 2)) ∧
    (∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      Fintype.card W = n ∧ H.maxDegree = Δ ∧ InClassH H Δ ∧
      mulVertexIndex H f = f (Δ : ℝ) * f 2 ^ (n - Δ + 1) * f 1 ^ (Δ - 2)) := by
  have hΔ2 : G.maxDegree ≤ Fintype.card V - 1 := maxDegree_le_card_sub_one G
  refine ⟨?_, fun H _ hH ↦ hH.mulVertexIndex_eq hn hΔ hΔ2 f, ?_⟩
  · rw [← prod_ySeq_comp hn hΔ hΔ2 f, mulVertexIndex_eq_prod_sortedDegSeq]
    exact prod_comp_le_of_log_convexOn (IsUnicyclic.ySeq_majorizedBy_sortedDegSeq hG hn hΔ)
      hf hf_pos (IsUnicyclic.one_le_sortedDegSeq hG)
  · obtain ⟨W, instW, H, instH, hW, hmax, hH⟩ := exists_inClassH hn hΔ hΔ2
    refine ⟨W, instW, H, instH, hW, hmax, hH, ?_⟩
    rw [← hW]; exact hH.mulVertexIndex_eq (by omega) hΔ (by omega) f

/-- When `log ∘ f` is strictly convex on `[1, ∞)`, equality in the lower bound for `II_f(G)` holds
iff `G ∈ \mathcal{H}_n^\Delta`. -/
theorem IsUnicyclic.strict_mulVertexIndex_min_eq_iff_inClassH (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ici (1 : ℝ), 0 < f t)
    (hf : StrictConvexOn ℝ (Set.Ici (1 : ℝ)) (Real.log ∘ f)) :
    mulVertexIndex G f =
      f (G.maxDegree : ℝ) * f 2 ^ (Fintype.card V - G.maxDegree + 1) * f 1 ^ (G.maxDegree - 2) ↔
      InClassH G G.maxDegree := by
  have hΔ2 : G.maxDegree ≤ Fintype.card V - 1 := maxDegree_le_card_sub_one G
  rw [mulVertexIndex_eq_prod_sortedDegSeq, ← prod_ySeq_comp hn hΔ hΔ2 f, eq_comm,
    prod_comp_eq_iff_eq_of_antitone_log_strictConvexOn'
      (IsUnicyclic.ySeq_majorizedBy_sortedDegSeq hG hn hΔ) (ySeq_antitone (by omega))
      (sortedDegSeq_antitone G) hf hf_pos (IsUnicyclic.one_le_sortedDegSeq hG),
    eq_comm, inClassH_iff_isUnicyclic_and_sortedDegSeq_eq hn hΔ]
  exact ⟨fun h ↦ ⟨hG, h⟩, fun h ↦ h.2⟩

/-- Log-convex two-case upper bound and attainment for `II_f(G)` on unicyclic graphs with `n ≥ 4`
vertices and maximum degree `Δ ≥ 3`, attained by `graphK n Δ ∈ \mathcal{K}_n^\Delta`. -/
theorem IsUnicyclic.mulVertexIndex_le_of_log_convexOn_maxDegree (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ici (1 : ℝ), 0 < f t)
    (hf : ConvexOn ℝ (Set.Ici (1 : ℝ)) (Real.log ∘ f)) :
    let n := Fintype.card V
    let Δ := G.maxDegree
    let q := n / (Δ - 1)
    ((q = 1 ∨ n = 2 * Δ - 2) →
      mulVertexIndex G f ≤ f (Δ : ℝ) * f ((n : ℝ) - (Δ : ℝ) + 1) * f 2 * f 1 ^ (n - 3)) ∧
    ((1 < q ∧ n ≠ 2 * Δ - 2) →
      mulVertexIndex G f ≤
        f (Δ : ℝ) ^ q * f ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) * f 1 ^ (n - q - 1)) ∧
    (Fintype.card (GraphKVertex n Δ) = n ∧ (graphK n Δ).maxDegree = Δ ∧
      InClassK (graphK n Δ) Δ ∧
      ((q = 1 ∨ n = 2 * Δ - 2) →
        mulVertexIndex (graphK n Δ) f =
          f (Δ : ℝ) * f ((n : ℝ) - (Δ : ℝ) + 1) * f 2 * f 1 ^ (n - 3)) ∧
      ((1 < q ∧ n ≠ 2 * Δ - 2) →
        mulVertexIndex (graphK n Δ) f =
          f (Δ : ℝ) ^ q * f ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) * f 1 ^ (n - q - 1))) := by
  have hΔ2 : G.maxDegree ≤ Fintype.card V - 1 := maxDegree_le_card_sub_one G
  have hmaj : mulVertexIndex G f ≤ ∏ i, f (zSeq (Fintype.card V) G.maxDegree i) := by
    rw [mulVertexIndex_eq_prod_sortedDegSeq]
    exact prod_comp_le_of_log_convexOn (IsUnicyclic.sortedDegSeq_majorizedBy_zSeq hG hn hΔ)
      hf hf_pos (zSeq_mem_Ici_one hn hΔ hΔ2)
  have hcardK := card_graphK hn hΔ hΔ2
  have hK := graphK_inClassK hn hΔ hΔ2
  refine ⟨fun hc ↦ hmaj.trans_eq (prod_zSeq_comp_case1 hn hΔ hΔ2 hc f), fun hc ↦ ?_,
    hcardK, graphK_maxDegree hn hΔ hΔ2, hK, fun hc ↦ ?_, fun hc ↦ ?_⟩
  · have hc' := (not_case1_iff_two_le_quot hn hΔ hΔ2).mpr hc
    exact hmaj.trans_eq (prod_zSeq_comp_case2 hn hΔ hΔ2 hc' f)
  · have hcK : Fintype.card (GraphKVertex (Fintype.card V) G.maxDegree) / (G.maxDegree - 1) = 1 ∨
        Fintype.card (GraphKVertex (Fintype.card V) G.maxDegree) = 2 * G.maxDegree - 2 := by
      rwa [hcardK]
    have heq := hK.mulVertexIndex_eq_case1 (by omega) hΔ (by omega) hcK f
    simpa only [hcardK] using heq
  · have hcK : ¬(Fintype.card (GraphKVertex (Fintype.card V) G.maxDegree) / (G.maxDegree - 1) = 1 ∨
        Fintype.card (GraphKVertex (Fintype.card V) G.maxDegree) = 2 * G.maxDegree - 2) := by
      rw [hcardK]; exact (not_case1_iff_two_le_quot hn hΔ hΔ2).mpr hc
    have heq := hK.mulVertexIndex_eq_case2 (by omega) hΔ (by omega) hcK f
    simpa only [hcardK] using heq

/-- When `log ∘ f` is strictly convex on `[1, ∞)`, equality in the two-case upper bound for
`II_f(G)` holds iff `G ∈ \mathcal{K}_n^\Delta`. -/
theorem IsUnicyclic.strict_mulVertexIndex_max_eq_iff_inClassK (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ici (1 : ℝ), 0 < f t)
    (hf : StrictConvexOn ℝ (Set.Ici (1 : ℝ)) (Real.log ∘ f)) :
    let n := Fintype.card V
    let Δ := G.maxDegree
    let q := n / (Δ - 1)
    ((q = 1 ∨ n = 2 * Δ - 2) →
      (mulVertexIndex G f =
        f (Δ : ℝ) * f ((n : ℝ) - (Δ : ℝ) + 1) * f 2 * f 1 ^ (n - 3) ↔ InClassK G Δ)) ∧
    ((1 < q ∧ n ≠ 2 * Δ - 2) →
      (mulVertexIndex G f =
        f (Δ : ℝ) ^ q * f ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) * f 1 ^ (n - q - 1) ↔
        InClassK G Δ)) := by
  have hΔ2 : G.maxDegree ≤ Fintype.card V - 1 := maxDegree_le_card_sub_one G
  have hiff : mulVertexIndex G f = ∏ i, f (zSeq (Fintype.card V) G.maxDegree i) ↔
      InClassK G G.maxDegree := by
    rw [mulVertexIndex_eq_prod_sortedDegSeq,
      prod_comp_eq_iff_eq_of_antitone_log_strictConvexOn'
        (IsUnicyclic.sortedDegSeq_majorizedBy_zSeq hG hn hΔ) (sortedDegSeq_antitone G)
        (zSeq_antitone hn hΔ hΔ2) hf hf_pos (zSeq_mem_Ici_one hn hΔ hΔ2), inClassK_iff]
    exact ⟨fun h ↦ ⟨hG, h⟩, fun h ↦ h.2⟩
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · rwa [← prod_zSeq_comp_case1 hn hΔ hΔ2 hc f]
  · have hc' := (not_case1_iff_two_le_quot hn hΔ hΔ2).mpr hc
    rwa [← prod_zSeq_comp_case2 hn hΔ hΔ2 hc' f]

/-- Log-concave upper bound and attainment for `II_f(G)` on unicyclic graphs with `n ≥ 4` vertices
and maximum degree `Δ ≥ 3`: for `f > 0` on `[1, ∞)` with `log ∘ f` concave,
`II_f(G) ≤ f(Δ) f(2)^{n - Δ + 1} f(1)^{Δ - 2}`, attained by every `H ∈ \mathcal{H}_n^\Delta`. -/
theorem IsUnicyclic.mulVertexIndex_le_of_log_concaveOn_maxDegree (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ici (1 : ℝ), 0 < f t)
    (hf : ConcaveOn ℝ (Set.Ici (1 : ℝ)) (Real.log ∘ f)) :
    let n := Fintype.card V
    let Δ := G.maxDegree
    (mulVertexIndex G f ≤ f (Δ : ℝ) * f 2 ^ (n - Δ + 1) * f 1 ^ (Δ - 2)) ∧
    (∀ (H : SimpleGraph V) [DecidableRel H.Adj], InClassH H Δ →
      mulVertexIndex H f = f (Δ : ℝ) * f 2 ^ (n - Δ + 1) * f 1 ^ (Δ - 2)) ∧
    (∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      Fintype.card W = n ∧ H.maxDegree = Δ ∧ InClassH H Δ ∧
      mulVertexIndex H f = f (Δ : ℝ) * f 2 ^ (n - Δ + 1) * f 1 ^ (Δ - 2)) := by
  have hΔ2 : G.maxDegree ≤ Fintype.card V - 1 := maxDegree_le_card_sub_one G
  refine ⟨?_, fun H _ hH ↦ hH.mulVertexIndex_eq hn hΔ hΔ2 f, ?_⟩
  · rw [← prod_ySeq_comp hn hΔ hΔ2 f, mulVertexIndex_eq_prod_sortedDegSeq]
    exact prod_comp_ge_of_log_concaveOn (IsUnicyclic.ySeq_majorizedBy_sortedDegSeq hG hn hΔ)
      hf hf_pos (IsUnicyclic.one_le_sortedDegSeq hG)
  · obtain ⟨W, instW, H, instH, hW, hmax, hH⟩ := exists_inClassH hn hΔ hΔ2
    refine ⟨W, instW, H, instH, hW, hmax, hH, ?_⟩
    rw [← hW]; exact hH.mulVertexIndex_eq (by omega) hΔ (by omega) f

/-- When `log ∘ f` is strictly concave on `[1, ∞)`, equality in the upper bound for `II_f(G)` holds
iff `G ∈ \mathcal{H}_n^\Delta`. -/
theorem IsUnicyclic.strict_mulVertexIndex_max_eq_iff_inClassH (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ici (1 : ℝ), 0 < f t)
    (hf : StrictConcaveOn ℝ (Set.Ici (1 : ℝ)) (Real.log ∘ f)) :
    mulVertexIndex G f =
      f (G.maxDegree : ℝ) * f 2 ^ (Fintype.card V - G.maxDegree + 1) * f 1 ^ (G.maxDegree - 2) ↔
      InClassH G G.maxDegree := by
  have hΔ2 : G.maxDegree ≤ Fintype.card V - 1 := maxDegree_le_card_sub_one G
  rw [mulVertexIndex_eq_prod_sortedDegSeq, ← prod_ySeq_comp hn hΔ hΔ2 f, eq_comm,
    prod_comp_eq_iff_eq_of_antitone_log_strictConcaveOn'
      (IsUnicyclic.ySeq_majorizedBy_sortedDegSeq hG hn hΔ) (ySeq_antitone (by omega))
      (sortedDegSeq_antitone G) hf hf_pos (IsUnicyclic.one_le_sortedDegSeq hG),
    eq_comm, inClassH_iff_isUnicyclic_and_sortedDegSeq_eq hn hΔ]
  exact ⟨fun h ↦ ⟨hG, h⟩, fun h ↦ h.2⟩

/-- Log-concave two-case lower bound and attainment for `II_f(G)` on unicyclic graphs with `n ≥ 4`
vertices and maximum degree `Δ ≥ 3`, attained by `graphK n Δ ∈ \mathcal{K}_n^\Delta`. -/
theorem IsUnicyclic.mulVertexIndex_ge_of_log_concaveOn_maxDegree (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ici (1 : ℝ), 0 < f t)
    (hf : ConcaveOn ℝ (Set.Ici (1 : ℝ)) (Real.log ∘ f)) :
    let n := Fintype.card V
    let Δ := G.maxDegree
    let q := n / (Δ - 1)
    ((q = 1 ∨ n = 2 * Δ - 2) →
      f (Δ : ℝ) * f ((n : ℝ) - (Δ : ℝ) + 1) * f 2 * f 1 ^ (n - 3) ≤ mulVertexIndex G f) ∧
    ((1 < q ∧ n ≠ 2 * Δ - 2) →
      f (Δ : ℝ) ^ q * f ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) * f 1 ^ (n - q - 1) ≤
        mulVertexIndex G f) ∧
    (Fintype.card (GraphKVertex n Δ) = n ∧ (graphK n Δ).maxDegree = Δ ∧
      InClassK (graphK n Δ) Δ ∧
      ((q = 1 ∨ n = 2 * Δ - 2) →
        mulVertexIndex (graphK n Δ) f =
          f (Δ : ℝ) * f ((n : ℝ) - (Δ : ℝ) + 1) * f 2 * f 1 ^ (n - 3)) ∧
      ((1 < q ∧ n ≠ 2 * Δ - 2) →
        mulVertexIndex (graphK n Δ) f =
          f (Δ : ℝ) ^ q * f ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) * f 1 ^ (n - q - 1))) := by
  have hΔ2 : G.maxDegree ≤ Fintype.card V - 1 := maxDegree_le_card_sub_one G
  have hmaj : ∏ i, f (zSeq (Fintype.card V) G.maxDegree i) ≤ mulVertexIndex G f := by
    rw [mulVertexIndex_eq_prod_sortedDegSeq]
    exact prod_comp_ge_of_log_concaveOn (IsUnicyclic.sortedDegSeq_majorizedBy_zSeq hG hn hΔ)
      hf hf_pos (zSeq_mem_Ici_one hn hΔ hΔ2)
  have hcardK := card_graphK hn hΔ hΔ2
  have hK := graphK_inClassK hn hΔ hΔ2
  refine ⟨fun hc ↦ (prod_zSeq_comp_case1 hn hΔ hΔ2 hc f).symm.trans_le hmaj, fun hc ↦ ?_,
    hcardK, graphK_maxDegree hn hΔ hΔ2, hK, fun hc ↦ ?_, fun hc ↦ ?_⟩
  · have hc' := (not_case1_iff_two_le_quot hn hΔ hΔ2).mpr hc
    exact (prod_zSeq_comp_case2 hn hΔ hΔ2 hc' f).symm.trans_le hmaj
  · have hcK : Fintype.card (GraphKVertex (Fintype.card V) G.maxDegree) / (G.maxDegree - 1) = 1 ∨
        Fintype.card (GraphKVertex (Fintype.card V) G.maxDegree) = 2 * G.maxDegree - 2 := by
      rwa [hcardK]
    have heq := hK.mulVertexIndex_eq_case1 (by omega) hΔ (by omega) hcK f
    simpa only [hcardK] using heq
  · have hcK : ¬(Fintype.card (GraphKVertex (Fintype.card V) G.maxDegree) / (G.maxDegree - 1) = 1 ∨
        Fintype.card (GraphKVertex (Fintype.card V) G.maxDegree) = 2 * G.maxDegree - 2) := by
      rw [hcardK]; exact (not_case1_iff_two_le_quot hn hΔ hΔ2).mpr hc
    have heq := hK.mulVertexIndex_eq_case2 (by omega) hΔ (by omega) hcK f
    simpa only [hcardK] using heq

/-- When `log ∘ f` is strictly concave on `[1, ∞)`, equality in the two-case lower bound for
`II_f(G)` holds iff `G ∈ \mathcal{K}_n^\Delta`. -/
theorem IsUnicyclic.strict_mulVertexIndex_min_eq_iff_inClassK (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ici (1 : ℝ), 0 < f t)
    (hf : StrictConcaveOn ℝ (Set.Ici (1 : ℝ)) (Real.log ∘ f)) :
    let n := Fintype.card V
    let Δ := G.maxDegree
    let q := n / (Δ - 1)
    ((q = 1 ∨ n = 2 * Δ - 2) →
      (mulVertexIndex G f =
        f (Δ : ℝ) * f ((n : ℝ) - (Δ : ℝ) + 1) * f 2 * f 1 ^ (n - 3) ↔ InClassK G Δ)) ∧
    ((1 < q ∧ n ≠ 2 * Δ - 2) →
      (mulVertexIndex G f =
        f (Δ : ℝ) ^ q * f ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) * f 1 ^ (n - q - 1) ↔
        InClassK G Δ)) := by
  have hΔ2 : G.maxDegree ≤ Fintype.card V - 1 := maxDegree_le_card_sub_one G
  have hiff : mulVertexIndex G f = ∏ i, f (zSeq (Fintype.card V) G.maxDegree i) ↔
      InClassK G G.maxDegree := by
    rw [mulVertexIndex_eq_prod_sortedDegSeq,
      prod_comp_eq_iff_eq_of_antitone_log_strictConcaveOn'
        (IsUnicyclic.sortedDegSeq_majorizedBy_zSeq hG hn hΔ) (sortedDegSeq_antitone G)
        (zSeq_antitone hn hΔ hΔ2) hf hf_pos (zSeq_mem_Ici_one hn hΔ hΔ2), inClassK_iff]
    exact ⟨fun h ↦ ⟨hG, h⟩, fun h ↦ h.2⟩
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · rwa [← prod_zSeq_comp_case1 hn hΔ hΔ2 hc f]
  · have hc' := (not_case1_iff_two_le_quot hn hΔ hΔ2).mpr hc
    rwa [← prod_zSeq_comp_case2 hn hΔ hΔ2 hc' f]

end GeneralMaxDegreeBounds

/-! ### 3. Variable First Zagreb Index and Classical Indices (`M_1^\alpha`, `M_1`, `F`, `ID`) -/

section ZagrebMaxDegreeBounds

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Sharp lower bound for `M_1^\alpha(G)` when `\alpha \in (-\infty, 0) \cup (1, \infty)` on
unicyclic graphs with `n ≥ 4` and `Δ ≥ 3`, with equality iff `G \in \mathcal{H}_n^\Delta`. -/
theorem IsUnicyclic.genZerothOrderRandicIndex_min_of_maxDegree (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    let n := Fintype.card V
    let Δ := G.maxDegree
    ((Δ : ℝ) ^ α + ((n : ℝ) - (Δ : ℝ) + 1) * (2 : ℝ) ^ α + (Δ : ℝ) - 2 ≤
      G.genZerothOrderRandicIndex α) ∧
    (G.genZerothOrderRandicIndex α =
      (Δ : ℝ) ^ α + ((n : ℝ) - (Δ : ℝ) + 1) * (2 : ℝ) ^ α + (Δ : ℝ) - 2 ↔ InClassH G Δ) := by
  have hsc := strictConvexOn_rpow_Ici_one hα
  have h1 := (IsUnicyclic.addVertexIndex_ge_of_convexOn_maxDegree hG hn hΔ hsc.convexOn).1
  have h2 := IsUnicyclic.strict_addVertexIndex_min_eq_iff_inClassH hG hn hΔ hsc
  rw [← genZerothOrderRandicIndex_eq_addVertexIndex, rpow_ySeq_eq] at h1 h2
  exact ⟨h1, h2⟩

/-- Two-case sharp upper bounds for `M_1^\alpha(G)` when `\alpha \in (-\infty, 0) \cup (1, \infty)`
on unicyclic graphs with `n ≥ 4` and `Δ ≥ 3`, with equality iff `G \in \mathcal{K}_n^\Delta`. -/
theorem IsUnicyclic.genZerothOrderRandicIndex_max_of_maxDegree (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    let n := Fintype.card V
    let Δ := G.maxDegree
    let q := n / (Δ - 1)
    ((q = 1 ∨ n = 2 * Δ - 2) →
      G.genZerothOrderRandicIndex α ≤
        (Δ : ℝ) ^ α + ((n : ℝ) - (Δ : ℝ) + 1) ^ α + (2 : ℝ) ^ α + (n : ℝ) - 3 ∧
      (G.genZerothOrderRandicIndex α =
        (Δ : ℝ) ^ α + ((n : ℝ) - (Δ : ℝ) + 1) ^ α + (2 : ℝ) ^ α + (n : ℝ) - 3 ↔ InClassK G Δ)) ∧
    ((1 < q ∧ n ≠ 2 * Δ - 2) →
      G.genZerothOrderRandicIndex α ≤
        (q : ℝ) * (Δ : ℝ) ^ α + ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) ^ α +
          (n : ℝ) - (q : ℝ) - 1 ∧
      (G.genZerothOrderRandicIndex α =
        (q : ℝ) * (Δ : ℝ) ^ α + ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) ^ α +
          (n : ℝ) - (q : ℝ) - 1 ↔ InClassK G Δ)) := by
  have hsc := strictConvexOn_rpow_Ici_one hα
  have hle := IsUnicyclic.addVertexIndex_le_of_convexOn_maxDegree hG hn hΔ hsc.convexOn
  have heq := IsUnicyclic.strict_addVertexIndex_max_eq_iff_inClassK hG hn hΔ hsc
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · have h1 := hle.1 hc; have h2 := heq.1 hc
    rw [← genZerothOrderRandicIndex_eq_addVertexIndex, rpow_zSeq_case1_eq] at h1 h2
    exact ⟨h1, h2⟩
  · have h1 := hle.2.1 hc; have h2 := heq.2 hc
    rw [← genZerothOrderRandicIndex_eq_addVertexIndex, rpow_zSeq_case2_eq] at h1 h2
    exact ⟨h1, h2⟩

/-- Sharp upper bound for `M_1^\alpha(G)` when `\alpha \in (0, 1)` on unicyclic graphs with `n ≥ 4`
and `Δ ≥ 3`, with equality iff `G \in \mathcal{H}_n^\Delta`. -/
theorem IsUnicyclic.genZerothOrderRandicIndex_max_of_mem_Ioo_maxDegree (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let n := Fintype.card V
    let Δ := G.maxDegree
    (G.genZerothOrderRandicIndex α ≤
      (Δ : ℝ) ^ α + ((n : ℝ) - (Δ : ℝ) + 1) * (2 : ℝ) ^ α + (Δ : ℝ) - 2) ∧
    (G.genZerothOrderRandicIndex α =
      (Δ : ℝ) ^ α + ((n : ℝ) - (Δ : ℝ) + 1) * (2 : ℝ) ^ α + (Δ : ℝ) - 2 ↔ InClassH G Δ) := by
  have hsc := strictConcaveOn_rpow_Ici_one hα0 hα1
  have h1 := (IsUnicyclic.addVertexIndex_le_of_concaveOn_maxDegree hG hn hΔ hsc.concaveOn).1
  have h2 := IsUnicyclic.strict_addVertexIndex_max_eq_iff_inClassH hG hn hΔ hsc
  rw [← genZerothOrderRandicIndex_eq_addVertexIndex, rpow_ySeq_eq] at h1 h2
  exact ⟨h1, h2⟩

/-- Two-case sharp lower bounds for `M_1^\alpha(G)` when `\alpha \in (0, 1)` on unicyclic graphs
with `n ≥ 4` and `Δ ≥ 3`, with equality iff `G \in \mathcal{K}_n^\Delta`. -/
theorem IsUnicyclic.genZerothOrderRandicIndex_min_of_mem_Ioo_maxDegree (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let n := Fintype.card V
    let Δ := G.maxDegree
    let q := n / (Δ - 1)
    ((q = 1 ∨ n = 2 * Δ - 2) →
      (Δ : ℝ) ^ α + ((n : ℝ) - (Δ : ℝ) + 1) ^ α + (2 : ℝ) ^ α + (n : ℝ) - 3 ≤
        G.genZerothOrderRandicIndex α ∧
      (G.genZerothOrderRandicIndex α =
        (Δ : ℝ) ^ α + ((n : ℝ) - (Δ : ℝ) + 1) ^ α + (2 : ℝ) ^ α + (n : ℝ) - 3 ↔ InClassK G Δ)) ∧
    ((1 < q ∧ n ≠ 2 * Δ - 2) →
      (q : ℝ) * (Δ : ℝ) ^ α + ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) ^ α +
        (n : ℝ) - (q : ℝ) - 1 ≤ G.genZerothOrderRandicIndex α ∧
      (G.genZerothOrderRandicIndex α =
        (q : ℝ) * (Δ : ℝ) ^ α + ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) ^ α +
          (n : ℝ) - (q : ℝ) - 1 ↔ InClassK G Δ)) := by
  have hsc := strictConcaveOn_rpow_Ici_one hα0 hα1
  have hge := IsUnicyclic.addVertexIndex_ge_of_concaveOn_maxDegree hG hn hΔ hsc.concaveOn
  have heq := IsUnicyclic.strict_addVertexIndex_min_eq_iff_inClassK hG hn hΔ hsc
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · have h1 := hge.1 hc; have h2 := heq.1 hc
    rw [← genZerothOrderRandicIndex_eq_addVertexIndex, rpow_zSeq_case1_eq] at h1 h2
    exact ⟨h1, h2⟩
  · have h1 := hge.2.1 hc; have h2 := heq.2 hc
    rw [← genZerothOrderRandicIndex_eq_addVertexIndex, rpow_zSeq_case2_eq] at h1 h2
    exact ⟨h1, h2⟩

/-- Sharp lower bounds and `\mathcal{H}_n^\Delta` equality characterizations for `M_1(G)`, `F(G)`,
and `ID(G)` on unicyclic graphs with `n ≥ 4` and `Δ ≥ 3`. -/
theorem IsUnicyclic.zagreb_forgotten_inverseDegree_min_of_maxDegree (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) :
    let n := Fintype.card V
    let Δ := G.maxDegree
    ((Δ : ℝ) ^ 2 + 4 * (n : ℝ) - 3 * (Δ : ℝ) + 2 ≤ G.firstZagrebIndex ∧
      (G.firstZagrebIndex = (Δ : ℝ) ^ 2 + 4 * (n : ℝ) - 3 * (Δ : ℝ) + 2 ↔ InClassH G Δ)) ∧
    ((Δ : ℝ) ^ 3 + 8 * (n : ℝ) - 7 * (Δ : ℝ) + 6 ≤ G.forgottenIndex ∧
      (G.forgottenIndex = (Δ : ℝ) ^ 3 + 8 * (n : ℝ) - 7 * (Δ : ℝ) + 6 ↔ InClassH G Δ)) ∧
    (1 / (Δ : ℝ) + ((n : ℝ) + (Δ : ℝ) - 3) / 2 ≤ inverseDegree G ∧
      (inverseDegree G = 1 / (Δ : ℝ) + ((n : ℝ) + (Δ : ℝ) - 3) / 2 ↔ InClassH G Δ)) := by
  have hm1 := IsUnicyclic.genZerothOrderRandicIndex_min_of_maxDegree hG hn hΔ
    (Or.inr (by norm_num : (1 : ℝ) < 2))
  have hf := IsUnicyclic.genZerothOrderRandicIndex_min_of_maxDegree hG hn hΔ
    (Or.inr (by norm_num : (1 : ℝ) < 3))
  have hid := IsUnicyclic.genZerothOrderRandicIndex_min_of_maxDegree hG hn hΔ
    (Or.inl (by norm_num : (-1 : ℝ) < 0))
  dsimp only at hm1 hf hid
  rw [← firstZagrebIndex_eq_genZerothOrderRandicIndex,
    show (G.maxDegree : ℝ) ^ (2 : ℝ) + ((Fintype.card V : ℝ) - (G.maxDegree : ℝ) + 1) *
      (2 : ℝ) ^ (2 : ℝ) + (G.maxDegree : ℝ) - 2 =
      (G.maxDegree : ℝ) ^ 2 + 4 * (Fintype.card V : ℝ) - 3 * (G.maxDegree : ℝ) + 2 by
        rw [rpow_two_d]; ring] at hm1
  rw [← forgottenIndex_eq_genZerothOrderRandicIndex,
    show (G.maxDegree : ℝ) ^ (3 : ℝ) + ((Fintype.card V : ℝ) - (G.maxDegree : ℝ) + 1) *
      (2 : ℝ) ^ (3 : ℝ) + (G.maxDegree : ℝ) - 2 =
      (G.maxDegree : ℝ) ^ 3 + 8 * (Fintype.card V : ℝ) - 7 * (G.maxDegree : ℝ) + 6 by
        rw [rpow_three_d]; ring] at hf
  rw [← inverseDegree_def,
    show (G.maxDegree : ℝ) ^ (-1 : ℝ) + ((Fintype.card V : ℝ) - (G.maxDegree : ℝ) + 1) *
      (2 : ℝ) ^ (-1 : ℝ) + (G.maxDegree : ℝ) - 2 =
      1 / (G.maxDegree : ℝ) + ((Fintype.card V : ℝ) + (G.maxDegree : ℝ) - 3) / 2 by
        rw [Real.rpow_neg_one, Real.rpow_neg_one, one_div]; ring] at hid
  exact ⟨hm1, hf, hid⟩

/-- Two-case sharp upper bounds and `\mathcal{K}_n^\Delta` equality characterizations for
`M_1(G)`, `F(G)`, and `ID(G)` on unicyclic graphs with `n ≥ 4` and `Δ ≥ 3`. -/
theorem IsUnicyclic.zagreb_forgotten_inverseDegree_max_of_maxDegree (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) :
    let n := Fintype.card V
    let Δ := G.maxDegree
    let q := n / (Δ - 1)
    ((q = 1 ∨ n = 2 * Δ - 2) →
      (G.firstZagrebIndex ≤ (Δ : ℝ) ^ 2 + ((n : ℝ) - (Δ : ℝ) + 1) ^ 2 + (n : ℝ) + 1 ∧
        (G.firstZagrebIndex = (Δ : ℝ) ^ 2 + ((n : ℝ) - (Δ : ℝ) + 1) ^ 2 + (n : ℝ) + 1 ↔
          InClassK G Δ)) ∧
      (G.forgottenIndex ≤ (Δ : ℝ) ^ 3 + ((n : ℝ) - (Δ : ℝ) + 1) ^ 3 + (n : ℝ) + 5 ∧
        (G.forgottenIndex = (Δ : ℝ) ^ 3 + ((n : ℝ) - (Δ : ℝ) + 1) ^ 3 + (n : ℝ) + 5 ↔
          InClassK G Δ)) ∧
      (inverseDegree G ≤ 1 / (Δ : ℝ) + 1 / ((n : ℝ) - (Δ : ℝ) + 1) + (n : ℝ) - 5 / 2 ∧
        (inverseDegree G = 1 / (Δ : ℝ) + 1 / ((n : ℝ) - (Δ : ℝ) + 1) + (n : ℝ) - 5 / 2 ↔
          InClassK G Δ))) ∧
    ((1 < q ∧ n ≠ 2 * Δ - 2) →
      (G.firstZagrebIndex ≤
        (q : ℝ) * (Δ : ℝ) ^ 2 + ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) ^ 2 +
          (n : ℝ) - (q : ℝ) - 1 ∧
        (G.firstZagrebIndex =
          (q : ℝ) * (Δ : ℝ) ^ 2 + ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) ^ 2 +
            (n : ℝ) - (q : ℝ) - 1 ↔ InClassK G Δ)) ∧
      (G.forgottenIndex ≤
        (q : ℝ) * (Δ : ℝ) ^ 3 + ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) ^ 3 +
          (n : ℝ) - (q : ℝ) - 1 ∧
        (G.forgottenIndex =
          (q : ℝ) * (Δ : ℝ) ^ 3 + ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) ^ 3 +
            (n : ℝ) - (q : ℝ) - 1 ↔ InClassK G Δ)) ∧
      (inverseDegree G ≤
        (q : ℝ) / (Δ : ℝ) + 1 / ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) +
          (n : ℝ) - (q : ℝ) - 1 ∧
        (inverseDegree G =
          (q : ℝ) / (Δ : ℝ) + 1 / ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) +
            (n : ℝ) - (q : ℝ) - 1 ↔ InClassK G Δ))) := by
  have hm1 := IsUnicyclic.genZerothOrderRandicIndex_max_of_maxDegree hG hn hΔ
    (Or.inr (by norm_num : (1 : ℝ) < 2))
  have hf := IsUnicyclic.genZerothOrderRandicIndex_max_of_maxDegree hG hn hΔ
    (Or.inr (by norm_num : (1 : ℝ) < 3))
  have hid := IsUnicyclic.genZerothOrderRandicIndex_max_of_maxDegree hG hn hΔ
    (Or.inl (by norm_num : (-1 : ℝ) < 0))
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · have hm1' := hm1.1 hc; have hf' := hf.1 hc; have hid' := hid.1 hc
    rw [← firstZagrebIndex_eq_genZerothOrderRandicIndex,
      show (G.maxDegree : ℝ) ^ (2 : ℝ) +
          ((Fintype.card V : ℝ) - (G.maxDegree : ℝ) + 1) ^ (2 : ℝ) +
          (2 : ℝ) ^ (2 : ℝ) + (Fintype.card V : ℝ) - 3 =
        (G.maxDegree : ℝ) ^ 2 + ((Fintype.card V : ℝ) - (G.maxDegree : ℝ) + 1) ^ 2 +
          (Fintype.card V : ℝ) + 1 by rw [rpow_two_d, rpow_two_d, rpow_two_d]; ring] at hm1'
    rw [← forgottenIndex_eq_genZerothOrderRandicIndex,
      show (G.maxDegree : ℝ) ^ (3 : ℝ) +
          ((Fintype.card V : ℝ) - (G.maxDegree : ℝ) + 1) ^ (3 : ℝ) +
          (2 : ℝ) ^ (3 : ℝ) + (Fintype.card V : ℝ) - 3 =
        (G.maxDegree : ℝ) ^ 3 + ((Fintype.card V : ℝ) - (G.maxDegree : ℝ) + 1) ^ 3 +
          (Fintype.card V : ℝ) + 5 by rw [rpow_three_d, rpow_three_d, rpow_three_d]; ring] at hf'
    rw [← inverseDegree_def,
      show (G.maxDegree : ℝ) ^ (-1 : ℝ) +
          ((Fintype.card V : ℝ) - (G.maxDegree : ℝ) + 1) ^ (-1 : ℝ) +
          (2 : ℝ) ^ (-1 : ℝ) + (Fintype.card V : ℝ) - 3 =
        1 / (G.maxDegree : ℝ) + 1 / ((Fintype.card V : ℝ) - (G.maxDegree : ℝ) + 1) +
          (Fintype.card V : ℝ) - 5 / 2 by
            rw [Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_neg_one, one_div, one_div]; ring]
      at hid'
    exact ⟨hm1', hf', hid'⟩
  · have hm1' := hm1.2 hc; have hf' := hf.2 hc; have hid' := hid.2 hc
    set q := Fintype.card V / (G.maxDegree - 1)
    rw [← firstZagrebIndex_eq_genZerothOrderRandicIndex,
      show (q : ℝ) * (G.maxDegree : ℝ) ^ (2 : ℝ) +
        ((Fintype.card V : ℝ) - (q : ℝ) * ((G.maxDegree : ℝ) - 1) + 1) ^ (2 : ℝ) +
        (Fintype.card V : ℝ) - (q : ℝ) - 1 =
        (q : ℝ) * (G.maxDegree : ℝ) ^ 2 +
          ((Fintype.card V : ℝ) - (q : ℝ) * ((G.maxDegree : ℝ) - 1) + 1) ^ 2 +
          (Fintype.card V : ℝ) - (q : ℝ) - 1 by rw [rpow_two_d, rpow_two_d]] at hm1'
    rw [← forgottenIndex_eq_genZerothOrderRandicIndex,
      show (q : ℝ) * (G.maxDegree : ℝ) ^ (3 : ℝ) +
        ((Fintype.card V : ℝ) - (q : ℝ) * ((G.maxDegree : ℝ) - 1) + 1) ^ (3 : ℝ) +
        (Fintype.card V : ℝ) - (q : ℝ) - 1 =
        (q : ℝ) * (G.maxDegree : ℝ) ^ 3 +
          ((Fintype.card V : ℝ) - (q : ℝ) * ((G.maxDegree : ℝ) - 1) + 1) ^ 3 +
          (Fintype.card V : ℝ) - (q : ℝ) - 1 by rw [rpow_three_d, rpow_three_d]] at hf'
    rw [← inverseDegree_def,
      show (q : ℝ) * (G.maxDegree : ℝ) ^ (-1 : ℝ) +
        ((Fintype.card V : ℝ) - (q : ℝ) * ((G.maxDegree : ℝ) - 1) + 1) ^ (-1 : ℝ) +
        (Fintype.card V : ℝ) - (q : ℝ) - 1 =
        (q : ℝ) / (G.maxDegree : ℝ) +
          1 / ((Fintype.card V : ℝ) - (q : ℝ) * ((G.maxDegree : ℝ) - 1) + 1) +
          (Fintype.card V : ℝ) - (q : ℝ) - 1 by
            rw [Real.rpow_neg_one, Real.rpow_neg_one, div_eq_mul_inv, one_div]] at hid'
    exact ⟨hm1', hf', hid'⟩

end ZagrebMaxDegreeBounds

/-! ### 4. Variable Sum Exdeg, Modified Narumi–Katayama, and Narumi–Katayama Bounds -/

section FurtherMaxDegreeBounds

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Sharp lower bound for `SEI_a(G)` when `a > 1` or `0 < a ≤ e^{-2}` on unicyclic graphs with
`n ≥ 4` and `Δ ≥ 3`, with equality iff `G ∈ \mathcal{H}_n^\Delta`. -/
theorem IsUnicyclic.variableSumExdegIndex_min_of_maxDegree (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) {a : ℝ}
    (ha : 1 < a ∨ (0 < a ∧ a ≤ Real.exp (-2))) :
    let n := Fintype.card V
    let Δ := G.maxDegree
    ((Δ : ℝ) * a ^ Δ + ((n : ℝ) - (Δ : ℝ) + 1) * (2 * a ^ 2) + ((Δ : ℝ) - 2) * a ≤
      G.variableSumExdegIndex a) ∧
    (G.variableSumExdegIndex a =
      (Δ : ℝ) * a ^ Δ + ((n : ℝ) - (Δ : ℝ) + 1) * (2 * a ^ 2) + ((Δ : ℝ) - 2) * a ↔
      InClassH G Δ) := by
  have hsc := strictConvexOn_mul_rpow_Ici_one ha
  have h1 := (IsUnicyclic.addVertexIndex_ge_of_convexOn_maxDegree hG hn hΔ hsc.convexOn).1
  have h2 := IsUnicyclic.strict_addVertexIndex_min_eq_iff_inClassH hG hn hΔ hsc
  rw [← variableSumExdegIndex_eq_addVertexIndex,
    show (G.maxDegree : ℝ) * a ^ (G.maxDegree : ℝ) +
      ((Fintype.card V : ℝ) - (G.maxDegree : ℝ) + 1) * ((2 : ℝ) * a ^ (2 : ℝ)) +
      ((G.maxDegree : ℝ) - 2) * (1 * a ^ (1 : ℝ)) =
      (G.maxDegree : ℝ) * a ^ G.maxDegree +
        ((Fintype.card V : ℝ) - (G.maxDegree : ℝ) + 1) * (2 * a ^ 2) +
        ((G.maxDegree : ℝ) - 2) * a by
          rw [Real.rpow_natCast, rpow_two_d, Real.rpow_one]; ring] at h1 h2
  exact ⟨h1, h2⟩

/-- Two-case sharp upper bounds for `SEI_a(G)` when `a > 1` or `0 < a ≤ e^{-2}` on unicyclic
graphs with `n ≥ 4` and `Δ ≥ 3`, with equality iff `G ∈ \mathcal{K}_n^\Delta`. -/
theorem IsUnicyclic.variableSumExdegIndex_max_of_maxDegree (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) {a : ℝ}
    (ha : 1 < a ∨ (0 < a ∧ a ≤ Real.exp (-2))) :
    let n := Fintype.card V
    let Δ := G.maxDegree
    let q := n / (Δ - 1)
    ((q = 1 ∨ n = 2 * Δ - 2) →
      G.variableSumExdegIndex a ≤
        (Δ : ℝ) * a ^ Δ + ((n : ℝ) - (Δ : ℝ) + 1) * a ^ (n - Δ + 1) +
          2 * a ^ 2 + ((n : ℝ) - 3) * a ∧
      (G.variableSumExdegIndex a =
        (Δ : ℝ) * a ^ Δ + ((n : ℝ) - (Δ : ℝ) + 1) * a ^ (n - Δ + 1) +
          2 * a ^ 2 + ((n : ℝ) - 3) * a ↔ InClassK G Δ)) ∧
    ((1 < q ∧ n ≠ 2 * Δ - 2) →
      G.variableSumExdegIndex a ≤
        (q : ℝ) * (Δ : ℝ) * a ^ Δ +
          ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) * a ^ (n - q * (Δ - 1) + 1) +
          ((n : ℝ) - (q : ℝ) - 1) * a ∧
      (G.variableSumExdegIndex a =
        (q : ℝ) * (Δ : ℝ) * a ^ Δ +
          ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) * a ^ (n - q * (Δ - 1) + 1) +
          ((n : ℝ) - (q : ℝ) - 1) * a ↔ InClassK G Δ)) := by
  have hΔ2 : G.maxDegree ≤ Fintype.card V - 1 := maxDegree_le_card_sub_one G
  have hsc := strictConvexOn_mul_rpow_Ici_one ha
  have hle := IsUnicyclic.addVertexIndex_le_of_convexOn_maxDegree hG hn hΔ hsc.convexOn
  have heq := IsUnicyclic.strict_addVertexIndex_max_eq_iff_inClassK hG hn hΔ hsc
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · have h1 := hle.1 hc; have h2 := heq.1 hc
    have hcast : ((Fintype.card V : ℝ) - (G.maxDegree : ℝ) + 1) =
        ((Fintype.card V - G.maxDegree + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
    rw [← variableSumExdegIndex_eq_addVertexIndex,
      show (G.maxDegree : ℝ) * a ^ (G.maxDegree : ℝ) +
        ((Fintype.card V : ℝ) - (G.maxDegree : ℝ) + 1) *
          a ^ ((Fintype.card V : ℝ) - (G.maxDegree : ℝ) + 1) +
        (2 : ℝ) * a ^ (2 : ℝ) + ((Fintype.card V : ℝ) - 3) * (1 * a ^ (1 : ℝ)) =
        (G.maxDegree : ℝ) * a ^ G.maxDegree +
          ((Fintype.card V : ℝ) - (G.maxDegree : ℝ) + 1) *
            a ^ (Fintype.card V - G.maxDegree + 1) +
          2 * a ^ 2 + ((Fintype.card V : ℝ) - 3) * a by
            rw [Real.rpow_natCast, hcast, Real.rpow_natCast, rpow_two_d, Real.rpow_one]; ring]
      at h1 h2
    exact ⟨h1, h2⟩
  · have h1 := hle.2.1 hc; have h2 := heq.2 hc
    set q := Fintype.card V / (G.maxDegree - 1)
    have hqle : q * (G.maxDegree - 1) ≤ Fintype.card V := Nat.div_mul_le_self _ _
    have hcast : ((Fintype.card V : ℝ) - (q : ℝ) * ((G.maxDegree : ℝ) - 1) + 1) =
        ((Fintype.card V - q * (G.maxDegree - 1) + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hqle, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    rw [← variableSumExdegIndex_eq_addVertexIndex,
      show (q : ℝ) * ((G.maxDegree : ℝ) * a ^ (G.maxDegree : ℝ)) +
        ((Fintype.card V : ℝ) - (q : ℝ) * ((G.maxDegree : ℝ) - 1) + 1) *
          a ^ ((Fintype.card V : ℝ) - (q : ℝ) * ((G.maxDegree : ℝ) - 1) + 1) +
        ((Fintype.card V : ℝ) - (q : ℝ) - 1) * (1 * a ^ (1 : ℝ)) =
        (q : ℝ) * (G.maxDegree : ℝ) * a ^ G.maxDegree +
          ((Fintype.card V : ℝ) - (q : ℝ) * ((G.maxDegree : ℝ) - 1) + 1) *
            a ^ (Fintype.card V - q * (G.maxDegree - 1) + 1) +
          ((Fintype.card V : ℝ) - (q : ℝ) - 1) * a by
            rw [Real.rpow_natCast, hcast, Real.rpow_natCast, Real.rpow_one]; ring] at h1 h2
    exact ⟨h1, h2⟩

/-- Sharp lower bound `NK^*(G) ≥ Δ^Δ 4^{n - Δ + 1}` on unicyclic graphs with `n ≥ 4` and `Δ ≥ 3`,
attained iff `G ∈ \mathcal{H}_n^\Delta`. -/
theorem IsUnicyclic.mulSecondZagrebIndex_min_of_maxDegree (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) :
    let n := Fintype.card V
    let Δ := G.maxDegree
    ((Δ : ℝ) ^ Δ * (4 : ℝ) ^ (n - Δ + 1) ≤ G.mulSecondZagrebIndex) ∧
    (G.mulSecondZagrebIndex = (Δ : ℝ) ^ Δ * (4 : ℝ) ^ (n - Δ + 1) ↔ InClassH G Δ) := by
  have hf_pos : ∀ t ∈ Set.Ici (1 : ℝ), 0 < t ^ t :=
    fun t ht ↦ Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) t
  have h1 := (IsUnicyclic.mulVertexIndex_ge_of_log_convexOn_maxDegree hG hn hΔ hf_pos
    strictConvexOn_log_rpow_self_Ici_one.convexOn).1
  have h2 := IsUnicyclic.strict_mulVertexIndex_min_eq_iff_inClassH hG hn hΔ hf_pos
    strictConvexOn_log_rpow_self_Ici_one
  rw [← mulSecondZagrebIndex_real_eq_mulVertexIndex,
    show (G.maxDegree : ℝ) ^ (G.maxDegree : ℝ) * ((2 : ℝ) ^ (2 : ℝ)) ^
      (Fintype.card V - G.maxDegree + 1) * ((1 : ℝ) ^ (1 : ℝ)) ^ (G.maxDegree - 2) =
      (G.maxDegree : ℝ) ^ G.maxDegree * (4 : ℝ) ^ (Fintype.card V - G.maxDegree + 1) by
        rw [Real.rpow_natCast, rpow_two_d, Real.one_rpow, one_pow, mul_one]; norm_num] at h1 h2
  exact ⟨h1, h2⟩

/-- Two-case sharp upper bounds for `NK^*(G)` on unicyclic graphs with `n ≥ 4` and `Δ ≥ 3`,
attained iff `G ∈ \mathcal{K}_n^\Delta`. -/
theorem IsUnicyclic.mulSecondZagrebIndex_max_of_maxDegree (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) :
    let n := Fintype.card V
    let Δ := G.maxDegree
    let q := n / (Δ - 1)
    ((q = 1 ∨ n = 2 * Δ - 2) →
      G.mulSecondZagrebIndex ≤
        4 * (Δ : ℝ) ^ Δ * ((n : ℝ) - (Δ : ℝ) + 1) ^ (n - Δ + 1) ∧
      (G.mulSecondZagrebIndex =
        4 * (Δ : ℝ) ^ Δ * ((n : ℝ) - (Δ : ℝ) + 1) ^ (n - Δ + 1) ↔ InClassK G Δ)) ∧
    ((1 < q ∧ n ≠ 2 * Δ - 2) →
      G.mulSecondZagrebIndex ≤
        (Δ : ℝ) ^ (q * Δ) * ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) ^ (n - q * (Δ - 1) + 1) ∧
      (G.mulSecondZagrebIndex =
        (Δ : ℝ) ^ (q * Δ) * ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) ^ (n - q * (Δ - 1) + 1) ↔
        InClassK G Δ)) := by
  have hΔ2 : G.maxDegree ≤ Fintype.card V - 1 := maxDegree_le_card_sub_one G
  have hf_pos : ∀ t ∈ Set.Ici (1 : ℝ), 0 < t ^ t :=
    fun t ht ↦ Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) t
  have hle := IsUnicyclic.mulVertexIndex_le_of_log_convexOn_maxDegree hG hn hΔ hf_pos
    strictConvexOn_log_rpow_self_Ici_one.convexOn
  have heq := IsUnicyclic.strict_mulVertexIndex_max_eq_iff_inClassK hG hn hΔ hf_pos
    strictConvexOn_log_rpow_self_Ici_one
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · have h1 := hle.1 hc; have h2 := heq.1 hc
    have hcast : ((Fintype.card V : ℝ) - (G.maxDegree : ℝ) + 1) =
        ((Fintype.card V - G.maxDegree + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
    rw [← mulSecondZagrebIndex_real_eq_mulVertexIndex,
      show (G.maxDegree : ℝ) ^ (G.maxDegree : ℝ) *
        ((Fintype.card V : ℝ) - (G.maxDegree : ℝ) + 1) ^
          ((Fintype.card V : ℝ) - (G.maxDegree : ℝ) + 1) *
        (2 : ℝ) ^ (2 : ℝ) * ((1 : ℝ) ^ (1 : ℝ)) ^ (Fintype.card V - 3) =
        4 * (G.maxDegree : ℝ) ^ G.maxDegree *
          ((Fintype.card V : ℝ) - (G.maxDegree : ℝ) + 1) ^ (Fintype.card V - G.maxDegree + 1) by
            rw [Real.rpow_natCast, hcast, Real.rpow_natCast, rpow_two_d, Real.one_rpow, one_pow]
            ring] at h1 h2
    exact ⟨h1, h2⟩
  · have h1 := hle.2.1 hc; have h2 := heq.2 hc
    set q := Fintype.card V / (G.maxDegree - 1)
    have hqle : q * (G.maxDegree - 1) ≤ Fintype.card V := Nat.div_mul_le_self _ _
    have hcast : ((Fintype.card V : ℝ) - (q : ℝ) * ((G.maxDegree : ℝ) - 1) + 1) =
        ((Fintype.card V - q * (G.maxDegree - 1) + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hqle, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    rw [← mulSecondZagrebIndex_real_eq_mulVertexIndex,
      show ((G.maxDegree : ℝ) ^ (G.maxDegree : ℝ)) ^ q *
        ((Fintype.card V : ℝ) - (q : ℝ) * ((G.maxDegree : ℝ) - 1) + 1) ^
          ((Fintype.card V : ℝ) - (q : ℝ) * ((G.maxDegree : ℝ) - 1) + 1) *
        ((1 : ℝ) ^ (1 : ℝ)) ^ (Fintype.card V - q - 1) =
        (G.maxDegree : ℝ) ^ (q * G.maxDegree) *
          ((Fintype.card V : ℝ) - (q : ℝ) * ((G.maxDegree : ℝ) - 1) + 1) ^
            (Fintype.card V - q * (G.maxDegree - 1) + 1) by
              rw [Real.rpow_natCast, ← pow_mul, mul_comm G.maxDegree q, hcast, Real.rpow_natCast,
                Real.one_rpow, one_pow, mul_one]] at h1 h2
    exact ⟨h1, h2⟩

/-- Sharp upper bound `NK(G) ≤ Δ 2^{n - Δ + 1}` on unicyclic graphs with `n ≥ 4` and `Δ ≥ 3`,
attained iff `G ∈ \mathcal{H}_n^\Delta`. -/
theorem IsUnicyclic.narumiKatayama_max_of_maxDegree (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) :
    let n := Fintype.card V
    let Δ := G.maxDegree
    (narumiKatayama G ≤ (Δ : ℝ) * (2 : ℝ) ^ (n - Δ + 1)) ∧
    (narumiKatayama G = (Δ : ℝ) * (2 : ℝ) ^ (n - Δ + 1) ↔ InClassH G Δ) := by
  have hf_pos : ∀ t ∈ Set.Ici (1 : ℝ), 0 < (id : ℝ → ℝ) t := fun _ ht ↦ zero_lt_one.trans_le ht
  have h1 := (IsUnicyclic.mulVertexIndex_le_of_log_concaveOn_maxDegree hG hn hΔ hf_pos
    strictConcaveOn_log_comp_id_Ici_one.concaveOn).1
  have h2 := IsUnicyclic.strict_mulVertexIndex_max_eq_iff_inClassH hG hn hΔ hf_pos
    strictConcaveOn_log_comp_id_Ici_one
  simp only [id_eq, one_pow, mul_one, ← narumiKatayama_eq_mulVertexIndex] at h1 h2
  exact ⟨h1, h2⟩

/-- Two-case sharp lower bounds for `NK(G)` on unicyclic graphs with `n ≥ 4` and `Δ ≥ 3`,
attained iff `G ∈ \mathcal{K}_n^\Delta`. -/
theorem IsUnicyclic.narumiKatayama_min_of_maxDegree (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) :
    let n := Fintype.card V
    let Δ := G.maxDegree
    let q := n / (Δ - 1)
    ((q = 1 ∨ n = 2 * Δ - 2) →
      2 * (Δ : ℝ) * ((n : ℝ) - (Δ : ℝ) + 1) ≤ narumiKatayama G ∧
      (narumiKatayama G = 2 * (Δ : ℝ) * ((n : ℝ) - (Δ : ℝ) + 1) ↔ InClassK G Δ)) ∧
    ((1 < q ∧ n ≠ 2 * Δ - 2) →
      (Δ : ℝ) ^ q * ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) ≤ narumiKatayama G ∧
      (narumiKatayama G = (Δ : ℝ) ^ q * ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) ↔
        InClassK G Δ)) := by
  have hf_pos : ∀ t ∈ Set.Ici (1 : ℝ), 0 < (id : ℝ → ℝ) t := fun _ ht ↦ zero_lt_one.trans_le ht
  have hge := IsUnicyclic.mulVertexIndex_ge_of_log_concaveOn_maxDegree hG hn hΔ hf_pos
    strictConcaveOn_log_comp_id_Ici_one.concaveOn
  have heq := IsUnicyclic.strict_mulVertexIndex_min_eq_iff_inClassK hG hn hΔ hf_pos
    strictConcaveOn_log_comp_id_Ici_one
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · have h1 := hge.1 hc; have h2 := heq.1 hc
    simp only [id_eq, one_pow, mul_one, ← narumiKatayama_eq_mulVertexIndex] at h1 h2
    rw [show (G.maxDegree : ℝ) * ((Fintype.card V : ℝ) - (G.maxDegree : ℝ) + 1) * 2 =
      2 * (G.maxDegree : ℝ) * ((Fintype.card V : ℝ) - (G.maxDegree : ℝ) + 1) by ring] at h1 h2
    exact ⟨h1, h2⟩
  · have h1 := hge.2.1 hc; have h2 := heq.2 hc
    simp only [id_eq, one_pow, mul_one, ← narumiKatayama_eq_mulVertexIndex] at h1 h2
    exact ⟨h1, h2⟩

end FurtherMaxDegreeBounds

end Papers.arxiv_2103_07705
