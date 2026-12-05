module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel W. Cranston, Jiaxi Nie, Jacques Verstraëte, and Alexandra Wesolek, "On Asymptotic Packing
of Geometric Graphs", arXiv:2111.03933, https://arxiv.org/abs/2111.03933. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2111_03933.PlanarCyclePackings

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# Discrete 2D 4-Equipartition and Geometric Packing of `P(Θ₁)`

Formalizes the discrete 4-equipartition and recursive `2 n log₂ n + 6 n` packing algorithm for
`P(Θ₁)` in Section 3 (`sec:geometric`) of Cranston, Nie, Verstraëte, and Wesolek
(*On Asymptotic Packing of Geometric Graphs*, `arXiv:2111.03933`) under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2111_03933.isGeometricPackable_planeDrawings_theta1`

## Source correspondence
- Section 3 (`sec:geometric`) of `arXiv:2111.03933`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2111_03933

open Set Filter Topology
open scoped Real InnerProductSpace
/-! ### Section 4: Discrete 2D 4-Equipartition and Geometric Packability of `P(Θ₁)` -/

section PackableTheta1
private lemma theta1_adj_iff (u v : Fin 4) :
    theta1.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
      (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
  rw [theta1_def, theta1Chords_def]
  simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Finset.coe_singleton,
    Set.mem_singleton_iff, Sym2.eq_iff, ne_eq]
  rw [convexCycle_four_adj_iff]; fin_cases u <;> fin_cases v <;> decide
private lemma edgeCount_eq_five_of_mem_planeDrawings_theta1 {G : GeometricGraph 4}
    (hG : G ∈ planeDrawings theta1) : G.edgeCount = 5 := by
  classical
  rw [edgeCount_eq_of_mem_planeDrawings hG]; exact cggEdgeCount_theta1

/-- Two distinct edges sharing an endpoint in a geometric graph cannot cross. -/
private lemma not_segmentsCross_of_share_endpoint {n : ℕ} (G : GeometricGraph n)
    {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) (hne : s(a, b) ≠ s(c, d))
    (hshare : a = c ∨ a = d ∨ b = c ∨ b = d) :
    ¬ SegmentsCross (G.pos a) (G.pos b) (G.pos c) (G.pos d) := by
  have haux : ∀ {u v w : Fin n}, u ≠ v → u ≠ w → v ≠ w →
      ¬ SegmentsCross (G.pos u) (G.pos v) (G.pos u) (G.pos w) := by
    intro u v w huv huw hvw hcr
    have haff : AffineIndependent ℝ ![G.pos u, G.pos v, G.pos w] :=
      (EuclideanGeometry.planarCross_ne_zero_iff_affineIndependent _ _ _).mp
        (planarCross_ne_zero_of_inGeneralPosition G.inGeneralPosition huv huw hvw)
    have hemp := openSegment_inter_openSegment_eq_empty_of_affineIndependent haff
    rcases hcr with ⟨p, hp1, hp2⟩
    have : p ∈ (∅ : Set (EuclideanSpace ℝ (Fin 2))) := hemp ▸ ⟨hp1, hp2⟩
    exact this
  rcases hshare with rfl | rfl | rfl | rfl
  · exact haux hab hcd fun h ↦ hne (by rw [h])
  · rw [segmentsCross_comm_right]
    exact haux hab hcd.symm fun h ↦ hne (by rw [h, Sym2.eq_swap])
  · rw [segmentsCross_comm_left]
    exact haux hab.symm hcd fun h ↦ hne (by rw [h, Sym2.eq_swap])
  · rw [segmentsCross_comm_left, segmentsCross_comm_right]
    exact haux hab.symm hcd.symm fun h ↦ hne (by rw [h])

/-- Any geometric graph isomorphic to `Θ₁` placed in the four open quadrants is plane. -/
private lemma mem_planeDrawings_theta1_of_quadrants {G : GeometricGraph 4}
    (hgraph : G.graph = theta1) {u₁ u₂ : EuclideanSpace ℝ (Fin 2)} {b₁ b₂ : ℝ}
    (hq0 : b₁ < inner ℝ u₁ (G.pos 0) ∧ b₂ < inner ℝ u₂ (G.pos 0))
    (hq1 : b₁ < inner ℝ u₁ (G.pos 1) ∧ inner ℝ u₂ (G.pos 1) < b₂)
    (hq2 : inner ℝ u₁ (G.pos 2) < b₁ ∧ inner ℝ u₂ (G.pos 2) < b₂)
    (hq3 : inner ℝ u₁ (G.pos 3) < b₁ ∧ b₂ < inner ℝ u₂ (G.pos 3)) :
    G ∈ planeDrawings theta1 := by
  refine ⟨?_, ⟨hgraph ▸ SimpleGraph.Iso.refl⟩⟩
  obtain ⟨hq0_1, hq0_2⟩ := hq0; obtain ⟨hq1_1, hq1_2⟩ := hq1
  obtain ⟨hq2_1, hq2_2⟩ := hq2; obtain ⟨hq3_1, hq3_2⟩ := hq3
  intro a b c d hab hcd hne
  by_cases hshare : a = c ∨ a = d ∨ b = c ∨ b = d
  · exact not_segmentsCross_of_share_endpoint G hab.ne hcd.ne hne hshare
  rw [hgraph, theta1_adj_iff] at hab hcd
  have hsep2 : ∀ {u : EuclideanSpace ℝ (Fin 2)} {b : ℝ} {x y z w : Fin 4},
      ((b < inner ℝ u (G.pos x) ∧ b < inner ℝ u (G.pos y) ∧
        inner ℝ u (G.pos z) < b ∧ inner ℝ u (G.pos w) < b) ∨
       (inner ℝ u (G.pos x) < b ∧ inner ℝ u (G.pos y) < b ∧
        b < inner ℝ u (G.pos z) ∧ b < inner ℝ u (G.pos w))) →
      ¬ SegmentsCross (G.pos x) (G.pos y) (G.pos z) (G.pos w) := by
    rintro u b x y z w (⟨hx, hy, hz, hw⟩ | ⟨hx, hy, hz, hw⟩) hcr
    · exact not_segmentsCross_of_separating_line hz.le hw.le hx.le hy.le
        (Or.inl hz) ((segmentsCross_symm _ _ _ _).mp hcr)
    · exact not_segmentsCross_of_separating_line hx.le hy.le hz.le hw.le (Or.inl hx) hcr
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | exact absurd (by decide) hshare
    | exact hsep2 (u := u₁) (b := b₁) (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩)
    | exact hsep2 (u := u₁) (b := b₁) (Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩)
    | exact hsep2 (u := u₂) (b := b₂) (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩)
    | exact hsep2 (u := u₂) (b := b₂) (Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩)
private noncomputable def finsetSup0 {n : ℕ} (T : Finset (Fin n)) (g : Fin n → ℝ) : ℝ :=
  if hT : T.Nonempty then T.sup' hT g else 0
@[simp] private lemma finsetSup0_of_nonempty {n : ℕ} {T : Finset (Fin n)} (hT : T.Nonempty)
    (g : Fin n → ℝ) : finsetSup0 T g = T.sup' hT g := by
  unfold finsetSup0; exact dite_eq_left hT
private noncomputable def kthVal {n : ℕ} (S : Finset (Fin n)) (k : ℕ) (g : Fin n → ℝ) : ℝ :=
  if h : k < S.card then
    (S.powersetCard (k + 1)).inf' (Finset.powersetCard_nonempty.mpr (by omega)) (finsetSup0 · g)
  else 0
private lemma continuous_kthVal {n : ℕ} (S : Finset (Fin n)) (k : ℕ) {g : ℝ → Fin n → ℝ}
    (hg : ∀ i ∈ S, Continuous (fun t ↦ g t i)) : Continuous (fun t ↦ kthVal S k (g t)) := by
  by_cases hk : k < S.card
  · simp only [kthVal, hk, ↓reduceDIte]
    have hcontT : ∀ T ∈ S.powersetCard (k + 1), Continuous (fun t ↦ finsetSup0 T (g t)) := by
      intro T hT
      have hTne : T.Nonempty :=
        Finset.card_pos.mp (by have := (Finset.mem_powersetCard.mp hT).2; omega)
      simp only [finsetSup0_of_nonempty hTne]
      have hfn : (fun t ↦ T.sup' hTne (g t)) = (T.sup' hTne fun i t ↦ g t i) :=
        funext fun t ↦ (Finset.sup'_apply (f := fun i u ↦ g u i) hTne t).symm
      rw [hfn]
      exact Continuous.finset_sup' hTne fun i hi ↦ hg i ((Finset.mem_powersetCard.mp hT).1 hi)
    suffices ∀ (U : Finset (Finset (Fin n))) (hU : U.Nonempty),
        (∀ T ∈ U, Continuous (fun t ↦ finsetSup0 T (g t))) →
        Continuous (fun t ↦ U.inf' hU (fun T ↦ finsetSup0 T (g t))) from
      this _ (Finset.powersetCard_nonempty.mpr (Nat.succ_le_of_lt hk)) hcontT
    intro U; induction U using Finset.induction_on with
    | empty => intro hU; exact absurd hU Finset.not_nonempty_empty
    | @insert a U' ha ih =>
      intro _ hU
      by_cases hU' : U'.Nonempty
      · simp_rw [Finset.inf'_insert hU']
        exact (hU a (Finset.mem_insert_self a U')).min
          (ih hU' fun T hT ↦ hU T (Finset.mem_insert_of_mem hT))
      · rw [Finset.not_nonempty_iff_eq_empty] at hU'; subst hU'
        simpa using hU a (Finset.mem_singleton_self a)
  · simp only [kthVal, hk, ↓reduceDIte]; exact continuous_const
private lemma card_filter_add_not {α : Type*} (S : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (S.filter p).card + (S.filter fun i ↦ ¬ p i).card = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    by_cases hp : p a <;> simp [Finset.filter_insert, ha, hp] <;> omega
private lemma card_filter_le_eq_add_lt {α : Type*} (S : Finset α)
    (f : α → ℝ) (b : ℝ) :
    (S.filter (fun i ↦ f i ≤ b)).card =
      (S.filter (fun i ↦ f i < b)).card + (S.filter (fun i ↦ f i = b)).card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [Finset.mem_filter] at h1 h2; linarith)]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_union]
  exact ⟨fun ⟨h, hle⟩ ↦ (lt_or_eq_of_le hle).imp (⟨h, ·⟩) (⟨h, ·⟩),
    fun h ↦ h.elim (fun ⟨a, c⟩ ↦ ⟨a, c.le⟩) (fun ⟨a, c⟩ ↦ ⟨a, c.le⟩)⟩
private lemma kthVal_lt_iff {n : ℕ} {S : Finset (Fin n)} {k : ℕ}
    (hk : k < S.card) (g : Fin n → ℝ) (c : ℝ) :
    kthVal S k g < c ↔ k + 1 ≤ (S.filter (fun i ↦ g i < c)).card := by
  simp only [kthVal, hk, ↓reduceDIte, Finset.inf'_lt_iff]
  refine ⟨fun ⟨T, hT, hTlt⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hT_sub, hT_card⟩ := Finset.mem_powersetCard.mp hT
    rw [finsetSup0_of_nonempty (Finset.card_pos.mp (by omega)), Finset.sup'_lt_iff] at hTlt
    exact hT_card ▸ Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨hT_sub hi, hTlt i hi⟩
  · obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq h
    refine ⟨T, Finset.mem_powersetCard.mpr ⟨hT_sub.trans (Finset.filter_subset _ S), hT_card⟩, ?_⟩
    rw [finsetSup0_of_nonempty (Finset.card_pos.mp (by omega)), Finset.sup'_lt_iff]
    exact fun i hi ↦ (Finset.mem_filter.mp (hT_sub hi)).2
private lemma kthVal_le_kthVal_succ {n : ℕ} (S : Finset (Fin n)) {k : ℕ}
    (hk : k + 1 < S.card) (g : Fin n → ℝ) : kthVal S k g ≤ kthVal S (k + 1) g :=
  not_lt.mp fun hlt ↦ by
    have := (kthVal_lt_iff hk g _).mp hlt
    have : ¬ k + 1 ≤ (S.filter (fun i ↦ g i < kthVal S k g)).card :=
      mt (kthVal_lt_iff (by omega) g _).mpr (lt_irrefl _); omega
private lemma card_filter_gt_of_lt_kthVal {n : ℕ} {S : Finset (Fin n)} {k : ℕ}
    (hk : k < S.card) {g : Fin n → ℝ} {c : ℝ} (hgt : c < kthVal S k g) :
    S.card - k ≤ (S.filter (fun i ↦ c < g i)).card := by
  have hpart := card_filter_add_not S (fun i ↦ c < g i)
  have hle : ¬ k + 1 ≤ (S.filter (fun i ↦ g i < (c + kthVal S k g) / 2)).card :=
    mt (kthVal_lt_iff hk g _).mpr (not_lt.mpr (by linarith))
  have hsub : (S.filter (fun i ↦ ¬ c < g i)).card ≤
      (S.filter (fun i ↦ g i < (c + kthVal S k g) / 2)).card := Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, not_lt] at hi ⊢; exact ⟨hi.1, by linarith⟩
  omega
private lemma card_filter_le_kthVal {n : ℕ} {S : Finset (Fin n)} {k : ℕ}
    (hk : k < S.card) (g : Fin n → ℝ) : k + 1 ≤ (S.filter (fun i ↦ g i ≤ kthVal S k g)).card := by
  by_contra hlt_m
  let above := S.filter (fun i ↦ kthVal S k g < g i)
  have hpart : (S.filter (fun i ↦ g i ≤ kthVal S k g)).card + above.card = S.card := by
    rw [show above = S.filter (fun i ↦ ¬ g i ≤ kthVal S k g) by ext i; simp [above, not_le]]
    exact card_filter_add_not S _
  have habove_ne : above.Nonempty := Finset.card_pos.mp (by omega)
  let ε := (above.inf' habove_ne g - kthVal S k g) / 2
  have hinf_gt : kthVal S k g < above.inf' habove_ne g :=
    (Finset.lt_inf'_iff habove_ne).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hc := (kthVal_lt_iff hk g _).mp (show kthVal S k g < kthVal S k g + ε by dsimp [ε]; linarith)
  have hsub : S.filter (fun i ↦ g i < kthVal S k g + ε) ⊆
      S.filter (fun i ↦ g i ≤ kthVal S k g) := fun i hi ↦ by
    simp only [Finset.mem_filter] at hi ⊢; refine ⟨hi.1, ?_⟩; by_contra hgt
    have := Finset.inf'_le g (Finset.mem_filter.mpr ⟨hi.1, not_le.mp hgt⟩ : i ∈ above)
    dsimp [ε] at hi; linarith
  have := hc.trans (Finset.card_le_card hsub); omega
private lemma card_filter_ge_kthVal {n : ℕ} {S : Finset (Fin n)} {k : ℕ}
    (hk : k < S.card) (g : Fin n → ℝ) :
    S.card - k ≤ (S.filter (fun i ↦ kthVal S k g ≤ g i)).card := by
  have hpart := card_filter_add_not S (fun i ↦ g i < kthVal S k g)
  rw [show S.filter (fun i ↦ ¬ g i < kthVal S k g) = S.filter (fun i ↦ kthVal S k g ≤ g i) by
    ext i; simp [not_lt]] at hpart
  have : ¬ k + 1 ≤ (S.filter (fun i ↦ g i < kthVal S k g)).card :=
    mt (kthVal_lt_iff hk g _).mpr (lt_irrefl _); omega
private lemma kthVal_neg_of_card_eq {n m : ℕ} {S : Finset (Fin n)}
    (hS : S.card = 2 * m) {k : ℕ} (hk : k < 2 * m) (g : Fin n → ℝ) :
    kthVal S k (fun i ↦ -g i) = -kthVal S (2 * m - 1 - k) g := by
  classical
  have hdisj : ∀ {p q : Fin n → Prop}, (∀ i, p i → q i → False) →
      (S.filter p).card + (S.filter q).card ≤ S.card := fun hpq ↦
    (Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i h1 h2 ↦
      hpq i (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)).symm.trans_le
      (Finset.card_le_card
        (Finset.union_subset (Finset.filter_subset _ S) (Finset.filter_subset _ S)))
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := (kthVal_lt_iff (S := S) (k := 2 * m - 1 - k) (by omega) g _).mp (lt_neg.mp hlt)
    have := card_filter_le_kthVal (S := S) (k := k) (by omega) (fun i ↦ -g i)
    have := hdisj (p := fun i ↦ g i < -kthVal S k (fun i ↦ -g i))
      (q := fun i ↦ -g i ≤ kthVal S k (fun i ↦ -g i))
      (fun i h1 h2 ↦ not_le.mpr (lt_neg.mp h1) h2)
    rw [hS] at *; omega
  · have h1 := card_filter_ge_kthVal (S := S) (k := 2 * m - 1 - k) (by omega) g
    have h2 : ¬ k + 1 ≤ (S.filter (fun i ↦ -g i < kthVal S k (fun i ↦ -g i))).card :=
      mt (kthVal_lt_iff (by omega) (fun i ↦ -g i) _).mpr (lt_irrefl _)
    have hsub : (S.filter (fun i ↦ kthVal S (2 * m - 1 - k) g ≤ g i)).card ≤
        (S.filter (fun i ↦ -g i < kthVal S k (fun i ↦ -g i))).card :=
      Finset.card_le_card fun i hi ↦ by
        simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by linarith⟩
    rw [hS] at *; omega
private lemma card_filter_le_ge_of_midVal_eq {n m : ℕ} {S : Finset (Fin n)}
    (hm : 1 ≤ m) (hcard : S.card = 2 * m) (g : Fin n → ℝ) :
    m ≤ (S.filter (fun i ↦ g i ≤ (kthVal S (m - 1) g + kthVal S m g) / 2)).card ∧
    m ≤ (S.filter (fun i ↦ (kthVal S (m - 1) g + kthVal S m g) / 2 ≤ g i)).card := by
  have hle_kth := kthVal_le_kthVal_succ S (k := m - 1) (by omega) g
  rw [show m - 1 + 1 = m by omega] at hle_kth
  refine ⟨(by omega : m ≤ m - 1 + 1).trans ((card_filter_le_kthVal (S := S) (k := m - 1)
    (by omega) g).trans (Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by linarith⟩)),
    (by omega : m ≤ S.card - m).trans ((card_filter_ge_kthVal (S := S) (k := m)
      (by omega) g).trans (Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by linarith⟩))⟩
private lemma card_filter_lt_gt_of_midVal_eq_of_two {n m : ℕ} {S : Finset (Fin n)}
    (hm : 1 ≤ m) (hcard : S.card = 2 * m) (g : Fin n → ℝ) {b₀ : ℝ}
    (hmid : (kthVal S (m - 1) g + kthVal S m g) / 2 = b₀)
    (heq2 : (S.filter (fun i ↦ g i = b₀)).card ≤ 2) :
    m - 1 ≤ (S.filter (fun i ↦ g i < b₀)).card ∧
    m - 1 ≤ (S.filter (fun i ↦ b₀ < g i)).card := by
  have hle_kth := kthVal_le_kthVal_succ S (k := m - 1) (by omega) g
  rw [show m - 1 + 1 = m by omega] at hle_kth
  rcases eq_or_lt_of_le hle_kth with heq | hlt
  · have hm1 : m + 1 ≤ (S.filter (fun i ↦ g i ≤ b₀)).card :=
      (by omega : m + 1 ≤ m + 1).trans ((card_filter_le_kthVal (S := S) (k := m)
        (by omega) g).trans (Finset.card_le_card fun i hi ↦ by
        simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by linarith⟩))
    have hm2 : m + 1 ≤ (S.filter (fun i ↦ b₀ ≤ g i)).card :=
      (by omega : m + 1 ≤ S.card - (m - 1)).trans ((card_filter_ge_kthVal (S := S) (k := m - 1)
        (by omega) g).trans (Finset.card_le_card fun i hi ↦ by
        simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by linarith⟩))
    have hlt_eq := card_filter_le_eq_add_lt S g b₀
    have hgt_eq : (S.filter (fun i ↦ b₀ ≤ g i)).card =
        (S.filter (fun i ↦ b₀ < g i)).card + (S.filter (fun i ↦ g i = b₀)).card := by
      have h := card_filter_le_eq_add_lt S (fun i ↦ -g i) (-b₀)
      simpa only [neg_le_neg_iff, neg_lt_neg_iff, neg_inj] using h
    omega
  · have hm1 : m ≤ (S.filter (fun i ↦ g i < b₀)).card :=
      (by omega : m ≤ m - 1 + 1).trans ((card_filter_le_kthVal (S := S) (k := m - 1)
        (by omega) g).trans (Finset.card_le_card fun i hi ↦ by
        simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by linarith⟩))
    have hm2 : m ≤ (S.filter (fun i ↦ b₀ < g i)).card :=
      (by omega : m ≤ S.card - m).trans ((card_filter_ge_kthVal (S := S) (k := m)
        (by omega) g).trans (Finset.card_le_card fun i hi ↦ by
        simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by linarith⟩))
    omega
private lemma exists_delta_off_filter {n : ℕ} (f : Fin n → ℝ) (b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i : Fin n, f i ≠ b → δ ≤ |f i - b| := by
  classical
  let off := Finset.univ.filter (fun i : Fin n ↦ f i ≠ b)
  by_cases hoff : off.Nonempty
  · exact ⟨off.inf' hoff (fun i ↦ |f i - b|), (Finset.lt_inf'_iff hoff).mpr fun i hi ↦
      abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hi).2), fun i hi ↦
      Finset.inf'_le (fun j ↦ |f j - b|) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩
  · exact ⟨1, zero_lt_one, fun i hi ↦
      False.elim (hoff ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)⟩
private lemma exists_quadrant_split_of_two_on_line {n m : ℕ} (hm : 1 ≤ m)
    {pos : Fin n → EuclideanSpace ℝ (Fin 2)} {x : Fin n → ℝ} (hx_inj : Function.Injective x)
    {g : ℝ → Fin n → ℝ}
    (hg_formula : ∀ (θ : ℝ) (i : Fin n), g θ i = Real.cos θ * pos i 1 - Real.sin θ * x i)
    (hg_cont : ∀ i : Fin n, Continuous (fun θ ↦ g θ i))
    {L R₀ : Finset (Fin n)} (hL_card : L.card = 2 * m) (hR₀_card : R₀.card = 2 * m)
    (hdisj_LR₀ : Disjoint L R₀) {θ₀ b₀ : ℝ}
    (hL_mid : (kthVal L (m - 1) (g θ₀) + kthVal L m (g θ₀)) / 2 = b₀)
    (hR₀_mid : (kthVal R₀ (m - 1) (g θ₀) + kthVal R₀ m (g θ₀)) / 2 = b₀)
    (hC2 : (Finset.univ.filter (fun i ↦ g θ₀ i = b₀)).card = 2) :
    ∃ (θ' b₂ : ℝ),
      m ≤ (R₀.filter (fun i ↦ b₂ < g θ' i)).card ∧ m ≤ (R₀.filter (fun i ↦ g θ' i < b₂)).card ∧
      m ≤ (L.filter (fun i ↦ g θ' i < b₂)).card ∧ m ≤ (L.filter (fun i ↦ b₂ < g θ' i)).card := by
  let Ok (S : Finset (Fin n)) (η' b₂ : ℝ) : Prop :=
    m ≤ (S.filter (fun i ↦ g (θ₀ + η') i < b₂)).card ∧
    m ≤ (S.filter (fun i ↦ b₂ < g (θ₀ + η') i)).card
  let C : Finset (Fin n) := Finset.univ.filter (fun i ↦ g θ₀ i = b₀)
  obtain ⟨p₀, p₁, hp₀₁, hC_pair⟩ := Finset.card_eq_two.mp hC2
  have hmemC : ∀ {i : Fin n}, g θ₀ i = b₀ → i = p₀ ∨ i = p₁ := fun {i} h ↦ by
    simpa [C, hC_pair] using (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩ : i ∈ C)
  have hp₀_val : g θ₀ p₀ = b₀ := by
    have hmem : p₀ ∈ C := by dsimp [C]; rw [hC_pair]; simp
    exact (Finset.mem_filter.mp hmem).2
  have hp₁_val : g θ₀ p₁ = b₀ := by
    have hmem : p₁ ∈ C := by dsimp [C]; rw [hC_pair]; simp
    exact (Finset.mem_filter.mp hmem).2
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := exists_delta_off_filter (g θ₀) b₀
  let A : ℝ := pos p₀ 1 - pos p₁ 1; let B : ℝ := -(x p₀ - x p₁)
  have h0_lin : A * Real.cos θ₀ + B * Real.sin θ₀ = 0 := by
    have := hg_formula θ₀ p₀; have := hg_formula θ₀ p₁; dsimp [A, B]; linarith
  have hdiff_trig : ∀ η : ℝ,
      g (θ₀ + η) p₀ - g (θ₀ + η) p₁ = (-A * Real.sin θ₀ + B * Real.cos θ₀) * Real.sin η :=
    fun η ↦ by
      rw [hg_formula, hg_formula, Real.cos_add, Real.sin_add]; dsimp [A, B] at h0_lin ⊢
      linear_combination (Real.cos η) * h0_lin
  have hD_ne : -A * Real.sin θ₀ + B * Real.cos θ₀ ≠ 0 := fun hD0 ↦ by
    have hsq : (A * Real.cos θ₀ + B * Real.sin θ₀) ^ 2 + (-A * Real.sin θ₀ + B * Real.cos θ₀) ^ 2 =
        (A ^ 2 + B ^ 2) * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) := by ring
    rw [h0_lin, hD0, Real.cos_sq_add_sin_sq] at hsq
    have : B = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    exact hp₀₁ (hx_inj (by dsimp [B] at this; linarith))
  have hev : ∀ᶠ η' : ℝ in nhds 0, ∀ i : Fin n, |g (θ₀ + η') i - g θ₀ i| < δ / 8 :=
    eventually_all.mpr fun i ↦ by
      simpa [Real.dist_eq, add_zero] using Metric.tendsto_nhds.mp
        (((hg_cont i).comp (continuous_const.add continuous_id)).tendsto 0) (δ / 8) (by linarith)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.mp hev
  let η : ℝ := min (r / 2) (Real.pi / 2)
  have hη_pos : 0 < η := lt_min (half_pos hr_pos) (half_pos Real.pi_pos)
  have hpert : ∀ {η' : ℝ}, |η'| < r → ∀ i : Fin n, |g (θ₀ + η') i - g θ₀ i| < δ / 8 :=
    fun hη' ↦ hr_ball (by simpa [Real.dist_eq] using hη')
  have hpert_pos :=
    hpert (by rw [abs_of_pos hη_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hr_pos))
  have hpert_neg := hpert (by
    rw [abs_neg, abs_of_pos hη_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hr_pos))
  have hp₀₁_ne : g (θ₀ + η) p₀ ≠ g (θ₀ + η) p₁ := by
    rw [← sub_ne_zero, hdiff_trig]; exact mul_ne_zero hD_ne (Real.sin_pos_of_pos_of_lt_pi hη_pos
      ((min_le_right _ _).trans_lt (half_lt_self Real.pi_pos))).ne'
  have hkeep_s : ∀ {s η' b₂ : ℝ} {i : Fin n}, (s = 1 ∨ s = -1) →
      |g (θ₀ + η') i - g θ₀ i| < δ / 8 → |b₂ - b₀| < δ / 2 →
      s * g θ₀ i < s * b₀ → s * g (θ₀ + η') i < s * b₂ := fun {s η' b₂ i} hs hp' hb₂ hlt ↦ by
    have hd := hδ_bound i (fun h ↦ lt_irrefl _ (h ▸ hlt)); rw [abs_sub_comm] at hd
    have := abs_lt.mp hp'; have := abs_lt.mp hb₂
    rcases hs with rfl | rfl <;>
      [rw [abs_of_pos (by linarith)] at hd; rw [abs_of_neg (by linarith)] at hd] <;> linarith
  have hkeep_side : ∀ {s η' b₂ : ℝ} {S : Finset (Fin n)}, (s = 1 ∨ s = -1) →
      (∀ i : Fin n, |g (θ₀ + η') i - g θ₀ i| < δ / 8) → |b₂ - b₀| < δ / 2 →
      (S.filter (fun i ↦ s * g θ₀ i < s * b₀)).card ≤
        (S.filter (fun i ↦ s * g (θ₀ + η') i < s * b₂)).card := fun {s η' b₂ S} hs hp' hb₂ ↦
    Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hkeep_s hs (hp' i) hb₂ hi.2⟩
  have hins_s : ∀ {s η' b₂ : ℝ} {S : Finset (Fin n)} {q : Fin n}, (s = 1 ∨ s = -1) →
      (∀ i : Fin n, |g (θ₀ + η') i - g θ₀ i| < δ / 8) → |b₂ - b₀| < δ / 2 →
      q ∈ S → g θ₀ q = b₀ → s * g (θ₀ + η') q < s * b₂ →
      (S.filter (fun i ↦ s * g θ₀ i < s * b₀)).card + 1 ≤
        (S.filter (fun i ↦ s * g (θ₀ + η') i < s * b₂)).card :=
    fun {s η' b₂ S q} hs hp' hb₂ hqS hqb hqlt ↦ by
      have hc := Finset.card_le_card (show insert q (S.filter (fun i ↦ s * g θ₀ i < s * b₀)) ⊆
          S.filter (fun i ↦ s * g (θ₀ + η') i < s * b₂) from fun i hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_filter] at hi ⊢
        exact hi.elim (· ▸ ⟨hqS, hqlt⟩) fun ⟨hiS, h⟩ ↦ ⟨hiS, hkeep_s hs (hp' i) hb₂ h⟩)
      rwa [Finset.card_insert_of_notMem fun h ↦
        lt_irrefl _ (hqb ▸ (Finset.mem_filter.mp h).2)] at hc
  have hnone : ∀ {η' b₂ : ℝ} {S : Finset (Fin n)},
      (∀ i : Fin n, |g (θ₀ + η') i - g θ₀ i| < δ / 8) → |b₂ - b₀| < δ / 2 →
      S.card = 2 * m → p₀ ∉ S → p₁ ∉ S →
      (kthVal S (m - 1) (g θ₀) + kthVal S m (g θ₀)) / 2 = b₀ → Ok S η' b₂ :=
    fun {η' b₂ S} hp' hb₂ hSc hp₀S hp₁S hmidS ↦ by
      have hmc := card_filter_le_ge_of_midVal_eq hm hSc (g θ₀); rw [hmidS] at hmc
      have heq0 : ∀ i ∈ S, g θ₀ i ≠ b₀ := fun i hiS hgb ↦
        (hmemC hgb).elim (fun h ↦ hp₀S (h ▸ hiS)) (fun h ↦ hp₁S (h ▸ hiS))
      have h1 : (S.filter (fun i ↦ g θ₀ i ≤ b₀)).card = (S.filter (fun i ↦ g θ₀ i < b₀)).card :=
        congrArg Finset.card
          (Finset.filter_congr fun i hi ↦ ⟨fun h ↦ lt_of_le_of_ne h (heq0 i hi), le_of_lt⟩)
      have h2 : (S.filter (fun i ↦ b₀ ≤ g θ₀ i)).card = (S.filter (fun i ↦ b₀ < g θ₀ i)).card :=
        congrArg Finset.card
          (Finset.filter_congr fun i hi ↦ ⟨fun h ↦ lt_of_le_of_ne h (heq0 i hi).symm, le_of_lt⟩)
      have hk1 := hkeep_side (S := S) (Or.inl rfl) hp' hb₂
      have hk2 := hkeep_side (S := S) (Or.inr rfl) hp' hb₂
      simp only [one_mul, neg_mul, neg_lt_neg_iff] at hk1 hk2; exact ⟨by omega, by omega⟩
  have hone : ∀ {S : Finset (Fin n)} {p q : Fin n}, S.card = 2 * m → p ∈ S → q ∉ S → C = {p, q} →
      (kthVal S (m - 1) (g θ₀) + kthVal S m (g θ₀)) / 2 = b₀ →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        ∀ {η' b₂ : ℝ}, (∀ i : Fin n, |g (θ₀ + η') i - g θ₀ i| < δ / 8) →
          |b₂ - b₀| < δ / 2 → s * g (θ₀ + η') p < s * b₂ → Ok S η' b₂ :=
    fun {S p q} hSc hpS hqS hCpq hmidS ↦ by
      have hpb : g θ₀ p = b₀ := (Finset.mem_filter.mp (show p ∈ C by rw [hCpq]; simp)).2
      have heq_p : S.filter (fun i ↦ g θ₀ i = b₀) = {p} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨hiS, hgb⟩ ↦ ?_, fun h ↦ h ▸ ⟨hpS, hpb⟩⟩
        have hiC : i ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgb⟩
        rw [hCpq, Finset.mem_insert, Finset.mem_singleton] at hiC
        exact hiC.elim id (fun e ↦ absurd (e ▸ hiS) hqS)
      have hbounds := card_filter_lt_gt_of_midVal_eq_of_two hm hSc (g θ₀) hmidS
        (by rw [heq_p, Finset.card_singleton]; omega)
      have hpart := card_filter_add_not S (fun i ↦ g θ₀ i ≤ b₀); rw [hSc] at hpart
      have hle_eq := card_filter_le_eq_add_lt S (g θ₀) b₀
      rw [heq_p, Finset.card_singleton] at hle_eq
      have hnot_eq : (S.filter (fun i ↦ ¬ g θ₀ i ≤ b₀)).card =
          (S.filter (fun i ↦ b₀ < g θ₀ i)).card :=
        congrArg Finset.card (Finset.filter_congr fun _ _ ↦ not_le)
      obtain ⟨s, hs, hopp⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          m ≤ (S.filter (fun i ↦ -s * g θ₀ i < -s * b₀)).card :=
        if hgt_m : m ≤ (S.filter (fun i ↦ b₀ < g θ₀ i)).card then
          ⟨1, Or.inl rfl, by simp only [neg_mul, one_mul, neg_lt_neg_iff]; exact hgt_m⟩
        else ⟨-1, Or.inr rfl, by simp only [neg_neg, one_mul]; omega⟩
      refine ⟨s, hs, fun hp' hb₂ hp_lt ↦ ?_⟩
      have c := hins_s hs hp' hb₂ hpS hpb hp_lt
      have hneg_s : -s = 1 ∨ -s = -1 :=
        hs.elim (fun h ↦ Or.inr (by rw [h])) (fun h ↦ Or.inl (by rw [h]; norm_num))
      have hk := hkeep_side (S := S) hneg_s hp' hb₂
      rcases hs with hs1 | hs1
      · rw [hs1] at c hk hopp
        simp only [one_mul, neg_one_mul, neg_lt_neg_iff] at c hk hopp
        exact ⟨by omega, by omega⟩
      · rw [hs1] at c hk hopp
        simp only [one_mul, neg_one_mul, neg_neg, neg_lt_neg_iff] at c hk hopp
        exact ⟨by omega, by omega⟩
  have hsplit_pair : ∀ (pL pR : Fin n), pL ∈ L → pR ∈ R₀ → C = {pL, pR} →
      ∃ (θ' b₂ : ℝ),
        m ≤ (R₀.filter (fun i ↦ b₂ < g θ' i)).card ∧ m ≤ (R₀.filter (fun i ↦ g θ' i < b₂)).card ∧
        m ≤ (L.filter (fun i ↦ g θ' i < b₂)).card ∧ m ≤ (L.filter (fun i ↦ b₂ < g θ' i)).card := by
    intro pL pR hpL hpR hCLR
    obtain ⟨sR, hsR, hR_step⟩ := hone (S := R₀) (p := pR) (q := pL) hR₀_card hpR
      (fun h ↦ Finset.disjoint_left.mp hdisj_LR₀ hpL h) (by rw [hCLR, Finset.pair_comm]) hR₀_mid
    obtain ⟨sL, hsL, hL_step⟩ := hone (S := L) (p := pL) (q := pR)
      hL_card hpL (fun h ↦ Finset.disjoint_right.mp hdisj_LR₀ hpR h) hCLR hL_mid
    have hpL_val : g θ₀ pL = b₀ :=
      (Finset.mem_filter.mp (show pL ∈ C by rw [hCLR]; simp)).2
    have hpR_val : g θ₀ pR = b₀ :=
      (Finset.mem_filter.mp (show pR ∈ C by rw [hCLR]; simp)).2
    by_cases hsame : sR = sL
    · subst hsame
      let b₂ := (g (θ₀ + η) pL + g (θ₀ + η) pR) / 2 +
        sR * (|g (θ₀ + η) pL - g (θ₀ + η) pR| / 2 + δ / 8)
      have hb₂ : |b₂ - b₀| < δ / 2 ∧ sR * g (θ₀ + η) pL < sR * b₂ ∧
          sR * g (θ₀ + η) pR < sR * b₂ := by
        have h1 := abs_lt.mp (hpert_pos pL); have h2 := abs_lt.mp (hpert_pos pR)
        have ha0 : 0 ≤ |g (θ₀ + η) pL - g (θ₀ + η) pR| := abs_nonneg _
        have ha1 : g (θ₀ + η) pL - g (θ₀ + η) pR ≤ |g (θ₀ + η) pL - g (θ₀ + η) pR| :=
          le_abs_self _
        have ha2 : g (θ₀ + η) pR - g (θ₀ + η) pL ≤ |g (θ₀ + η) pL - g (θ₀ + η) pR| := by
          rw [abs_sub_comm]; exact le_abs_self _
        have ha3 : |g (θ₀ + η) pL - g (θ₀ + η) pR| < δ / 4 :=
          abs_lt.mpr ⟨by linarith, by linarith⟩
        dsimp [b₂]
        rcases hsR with hs1 | hs1 <;> rw [hs1] <;> simp only [one_mul, neg_one_mul] <;>
          rw [abs_lt] <;> refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      have hR := hR_step hpert_pos hb₂.1 hb₂.2.2; have hL := hL_step hpert_pos hb₂.1 hb₂.2.1
      exact ⟨θ₀ + η, b₂, hR.2, hR.1, hL.1, hL.2⟩
    · have hsRL : sR = -sL := by
        rcases hsR with hs1 | hs1 <;> rcases hsL with hs2 | hs2
        · exact absurd (hs1.trans hs2.symm) hsame
        · rw [hs1, hs2]; norm_num
        · rw [hs1, hs2]
        · exact absurd (hs1.trans hs2.symm) hsame
      have hmem : (pL = p₀ ∨ pL = p₁) ∧ (pR = p₀ ∨ pR = p₁) := ⟨hmemC hpL_val, hmemC hpR_val⟩
      have hpLR_ne : pL ≠ pR := fun h ↦ Finset.disjoint_left.mp hdisj_LR₀ hpL (h ▸ hpR)
      have hpLR_val_ne : g (θ₀ + η) pL ≠ g (θ₀ + η) pR := by
        rcases hmem.1 with rfl | rfl <;> rcases hmem.2 with rfl | rfl
        · exact absurd rfl hpLR_ne
        · exact hp₀₁_ne
        · exact hp₀₁_ne.symm
        · exact absurd rfl hpLR_ne
      have hneg_diff : g (θ₀ + (-η)) pL - g (θ₀ + (-η)) pR =
          -(g (θ₀ + η) pL - g (θ₀ + η) pR) := by
        rcases hmem.1 with rfl | rfl <;> rcases hmem.2 with rfl | rfl
        · exact absurd rfl hpLR_ne
        · rw [hdiff_trig (-η), hdiff_trig η, Real.sin_neg]; ring
        · have h1 := hdiff_trig (-η); have h2 := hdiff_trig η; rw [Real.sin_neg] at h1; linarith
        · exact absurd rfl hpLR_ne
      obtain ⟨η', hp', hord⟩ : ∃ η' : ℝ, (∀ i : Fin n, |g (θ₀ + η') i - g θ₀ i| < δ / 8) ∧
          sL * g (θ₀ + η') pL < sL * g (θ₀ + η') pR :=
        if hlt : sL * g (θ₀ + η) pL < sL * g (θ₀ + η) pR then ⟨η, hpert_pos, hlt⟩
        else ⟨-η, hpert_neg, by
          rcases lt_or_gt_of_ne hpLR_val_ne with hgt_lr | hlt_lr <;>
            rcases hsL with hs1 | hs1 <;> rw [hs1] at hlt ⊢ <;>
            simp only [one_mul, neg_one_mul] at hlt ⊢ <;> linarith⟩
      let b₂ := (g (θ₀ + η') pL + g (θ₀ + η') pR) / 2
      have hb₂ : |b₂ - b₀| < δ / 2 := by
        have := abs_lt.mp (hp' pL); have := abs_lt.mp (hp' pR)
        dsimp [b₂]; rw [abs_lt]; constructor <;> linarith
      have hR := hR_step hp' hb₂ (by rw [hsRL]; dsimp [b₂]; linarith)
      have hL := hL_step hp' hb₂ (by dsimp [b₂]; linarith)
      exact ⟨θ₀ + η', b₂, hR.2, hR.1, hL.1, hL.2⟩
  have hC_swap : C = {p₁, p₀} := by dsimp [C]; rw [hC_pair, Finset.pair_comm]
  have hsolve : ∀ {S₁ S₂ : Finset (Fin n)}, S₁.card = 2 * m → S₂.card = 2 * m →
      (kthVal S₁ (m - 1) (g θ₀) + kthVal S₁ m (g θ₀)) / 2 = b₀ →
      (kthVal S₂ (m - 1) (g θ₀) + kthVal S₂ m (g θ₀)) / 2 = b₀ →
      p₀ ∉ S₂ → p₁ ∉ S₂ → ∃ b₂ : ℝ, Ok S₁ η b₂ ∧ Ok S₂ η b₂ :=
    fun {S₁ S₂} hSc1 hSc2 hm1 hm2 hp0_2 hp1_2 ↦ by
      by_cases h01 : p₀ ∈ S₁ ∧ p₁ ∈ S₁
      · let b₂ := (g (θ₀ + η) p₀ + g (θ₀ + η) p₁) / 2
        have hb₂ : |b₂ - b₀| < δ / 2 := by
          have := abs_lt.mp (hpert_pos p₀); have := abs_lt.mp (hpert_pos p₁)
          dsimp [b₂]; rw [abs_lt]; constructor <;> linarith
        obtain ⟨q₁, q₂, hq1, hq2, hq1v, hq2v, hqlt⟩ : ∃ q₁ q₂,
            q₁ ∈ S₁ ∧ q₂ ∈ S₁ ∧ g θ₀ q₁ = b₀ ∧ g θ₀ q₂ = b₀ ∧
            g (θ₀ + η) q₁ < b₂ ∧ b₂ < g (θ₀ + η) q₂ :=
          (lt_or_gt_of_ne hp₀₁_ne).elim
            (fun _ ↦ ⟨p₀, p₁, h01.1, h01.2, hp₀_val, hp₁_val,
              by dsimp [b₂]; linarith, by dsimp [b₂]; linarith⟩)
            (fun _ ↦ ⟨p₁, p₀, h01.2, h01.1, hp₁_val, hp₀_val,
              by dsimp [b₂]; linarith, by dsimp [b₂]; linarith⟩)
        have heq1 : (S₁.filter (fun i ↦ g θ₀ i = b₀)).card ≤ 2 :=
          (Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩).trans_eq hC2
        obtain ⟨hm1_lt, hm1_gt⟩ := card_filter_lt_gt_of_midVal_eq_of_two hm hSc1 (g θ₀) hm1 heq1
        have c1 := hins_s (Or.inl rfl) hpert_pos hb₂ hq1 hq1v (by simpa only [one_mul] using hqlt.1)
        have c2 := hins_s (Or.inr rfl) hpert_pos hb₂ hq2 hq2v (by linarith [hqlt.2])
        simp only [one_mul, neg_mul, neg_lt_neg_iff] at c1 c2
        exact ⟨b₂, ⟨by omega, by omega⟩, hnone hpert_pos hb₂ hSc2 hp0_2 hp1_2 hm2⟩
      · have h1case : ∀ {p q : Fin n}, p ∈ S₁ → q ∉ S₁ → C = {p, q} →
            ∃ b₂ : ℝ, Ok S₁ η b₂ ∧ Ok S₂ η b₂ := fun {p q} hp1 hq1 hCpq ↦ by
          obtain ⟨s, hs, h1_step⟩ := hone hSc1 hp1 hq1 hCpq hm1
          have hp_val : g θ₀ p = b₀ :=
            (Finset.mem_filter.mp (show p ∈ C by rw [hCpq]; simp)).2
          let b₂ := g (θ₀ + η) p + s * (δ / 8)
          have hb₂ : |b₂ - b₀| < δ / 2 := by
            have hdiff := abs_lt.mp (hpert_pos p); dsimp [b₂]
            rcases hs with hs1 | hs1 <;> rw [hs1] <;> rw [abs_lt] <;> constructor <;> linarith
          have hp_lt : s * g (θ₀ + η) p < s * b₂ := by
            dsimp [b₂]; rcases hs with hs1 | hs1 <;> rw [hs1] <;> linarith
          exact ⟨b₂, h1_step hpert_pos hb₂ hp_lt, hnone hpert_pos hb₂ hSc2 hp0_2 hp1_2 hm2⟩
        by_cases h0 : p₀ ∈ S₁; · exact h1case h0 (fun h ↦ h01 ⟨h0, h⟩) hC_pair
        by_cases h1 : p₁ ∈ S₁; · exact h1case h1 h0 hC_swap
        have hb₀_self : |b₀ - b₀| < δ / 2 := by rw [sub_self, abs_zero]; linarith
        exact ⟨b₀, hnone hpert_pos hb₀_self hSc1 h0 h1 hm1,
          hnone hpert_pos hb₀_self hSc2 hp0_2 hp1_2 hm2⟩
  by_cases hL_none : p₀ ∉ L ∧ p₁ ∉ L
  · obtain ⟨b₂, h1, h2⟩ := hsolve hR₀_card hL_card hR₀_mid hL_mid hL_none.1 hL_none.2
    exact ⟨θ₀ + η, b₂, h1.2, h1.1, h2.1, h2.2⟩
  by_cases hR_none : p₀ ∉ R₀ ∧ p₁ ∉ R₀
  · obtain ⟨b₂, h1, h2⟩ := hsolve hL_card hR₀_card hL_mid hR₀_mid hR_none.1 hR_none.2
    exact ⟨θ₀ + η, b₂, h2.2, h2.1, h1.1, h1.2⟩
  have hdisj_not : ∀ {x : Fin n}, x ∈ L → x ∉ R₀ :=
    fun h1 h2 ↦ Finset.disjoint_left.mp hdisj_LR₀ h1 h2
  by_cases hp0L : p₀ ∈ L
  · exact hsplit_pair p₀ p₁ hp0L
      (Classical.byContradiction fun h ↦ hR_none ⟨hdisj_not hp0L, h⟩) hC_pair
  · have hp1L : p₁ ∈ L := Classical.byContradiction fun h ↦ hL_none ⟨hp0L, h⟩
    exact hsplit_pair p₁ p₀ hp1L
      (Classical.byContradiction fun h ↦ hR_none ⟨h, hdisj_not hp1L⟩) hC_swap

/-- Discrete 2D 4-equipartition of `n` points in general position into four open quadrants. -/
private lemma exists_four_quadrant_equipartition {n : ℕ}
    {pos : Fin n → EuclideanSpace ℝ (Fin 2)} (hgp : EuclideanSpace.InGeneralPosition pos) :
    ∃ (u₁ u₂ : EuclideanSpace ℝ (Fin 2)) (b₁ b₂ : ℝ) (v₁ v₂ v₃ v₄ : Fin (n / 4) ↪ Fin n),
      (∀ j, b₁ < inner ℝ u₁ (pos (v₁ j)) ∧ b₂ < inner ℝ u₂ (pos (v₁ j))) ∧
      (∀ j, b₁ < inner ℝ u₁ (pos (v₂ j)) ∧ inner ℝ u₂ (pos (v₂ j)) < b₂) ∧
      (∀ j, inner ℝ u₁ (pos (v₃ j)) < b₁ ∧ inner ℝ u₂ (pos (v₃ j)) < b₂) ∧
      (∀ j, inner ℝ u₁ (pos (v₄ j)) < b₁ ∧ b₂ < inner ℝ u₂ (pos (v₄ j))) := by
  classical
  let m : ℕ := n / 4
  by_cases hm0 : m = 0
  · let e0 : Fin (n / 4) ↪ Fin n := ⟨fun j ↦ Fin.elim0 (hm0 ▸ j), fun j ↦ Fin.elim0 (hm0 ▸ j)⟩
    exact ⟨0, 0, 0, 0, e0, e0, e0, e0, fun j ↦ Fin.elim0 (hm0 ▸ j),
      fun j ↦ Fin.elim0 (hm0 ▸ j), fun j ↦ Fin.elim0 (hm0 ▸ j), fun j ↦ Fin.elim0 (hm0 ▸ j)⟩
  have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0; have hn : 4 * m ≤ n := Nat.mul_div_le n 4
  let badS : Finset ℝ := (Finset.univ ×ˢ Finset.univ).image fun p : Fin n × Fin n ↦
    -(pos p.1 0 - pos p.2 0) / (pos p.1 1 - pos p.2 1)
  let s : ℝ := 1 + ∑ r ∈ badS, |r|
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, s]
  let x : Fin n → ℝ := fun i ↦ inner ℝ u₁ (pos i)
  have hx_formula : ∀ i : Fin n, x i = pos i 0 + s * pos i 1 := fun i ↦ by
    dsimp [x, u₁]; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hx_inj : Function.Injective x := fun i j hij ↦ by_contra fun hne ↦ by
    have hpos_ne : pos i ≠ pos j := (hgp.injective (by decide)).ne hne
    have h1 := hx_formula i; have h2 := hx_formula j
    by_cases hy : pos i 1 = pos j 1
    · rw [hy] at h1; exact hpos_ne (by ext k; fin_cases k <;> simp [hy]; linarith)
    · have hs_eq : s = -(pos i 0 - pos j 0) / (pos i 1 - pos j 1) := by
        rw [eq_div_iff (sub_ne_zero.mpr hy)]; linarith
      have : s ≤ ∑ r ∈ badS, |r| := (le_abs_self s).trans <|
        Finset.single_le_sum (fun _ _ ↦ abs_nonneg _)
          (hs_eq ▸ Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
      dsimp [s] at this; linarith
  have hk_lt : kthVal Finset.univ (2 * m - 1) x < kthVal Finset.univ (2 * m) x := by
    have hle :=
      kthVal_le_kthVal_succ (Finset.univ : Finset (Fin n)) (k := 2 * m - 1) (by simp; omega) x
    rw [show 2 * m - 1 + 1 = 2 * m by omega] at hle; refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hc1 := card_filter_le_kthVal (S := Finset.univ) (k := 2 * m) (by simp; omega) x
    have hc2 := card_filter_ge_kthVal (S := Finset.univ) (k := 2 * m - 1) (by simp; omega) x
    set v := kthVal Finset.univ (2 * m) x; rw [heq] at hc2
    have hu := Finset.card_union_add_card_inter
      (Finset.univ.filter (fun i ↦ x i ≤ v)) (Finset.univ.filter (fun i ↦ v ≤ x i))
    have hinter : (Finset.univ.filter (fun i ↦ x i ≤ v) ∩
        Finset.univ.filter (fun i ↦ v ≤ x i)).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
      simp only [Finset.mem_inter, Finset.mem_filter] at ha hb; exact hx_inj (by linarith)
    have hunion : (Finset.univ.filter (fun i ↦ x i ≤ v) ∪
        Finset.univ.filter (fun i ↦ v ≤ x i)).card ≤ n :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    dsimp [m] at hc1 hc2; simp only [Fintype.card_fin] at hc1 hc2; omega
  let b₁ : ℝ := (kthVal Finset.univ (2 * m - 1) x + kthVal Finset.univ (2 * m) x) / 2
  obtain ⟨L, hL_sub, hL_card⟩ := Finset.exists_subset_card_eq
    (show 2 * m ≤ (Finset.univ.filter (fun i ↦ x i < b₁)).card by
      have := (kthVal_lt_iff (S := Finset.univ) (k := 2 * m - 1) (by simp; omega) x _).mp
        (show kthVal Finset.univ (2 * m - 1) x < b₁ by dsimp [b₁]; linarith); omega)
  obtain ⟨R₀, hR₀_sub, hR₀_card⟩ := Finset.exists_subset_card_eq
    (show 2 * m ≤ (Finset.univ.filter (fun i ↦ b₁ < x i)).card by
      have := card_filter_gt_of_lt_kthVal (S := Finset.univ) (k := 2 * m)
        (by simp; omega) (show b₁ < kthVal Finset.univ (2 * m) x by dsimp [b₁]; linarith)
      simp at this; omega)
  have hL_lt : ∀ p ∈ L, inner ℝ u₁ (pos p) < b₁ := fun p hp ↦ (Finset.mem_filter.mp (hL_sub hp)).2
  have hR_gt : ∀ p ∈ R₀, b₁ < inner ℝ u₁ (pos p) := fun p hp ↦ (Finset.mem_filter.mp (hR₀_sub hp)).2
  let u₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦
    WithLp.toLp 2 ![-Real.sin θ, Real.cos θ - s * Real.sin θ]
  let g : ℝ → Fin n → ℝ := fun θ i ↦ inner ℝ (u₂ θ) (pos i)
  have hg_formula : ∀ (θ : ℝ) (i : Fin n), g θ i = Real.cos θ * pos i 1 - Real.sin θ * x i :=
    fun θ i ↦ by
      dsimp [g, u₂]; rw [PiLp.inner_apply, Fin.sum_univ_two, hx_formula]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]; ring
  have hg_cont : ∀ i : Fin n, Continuous (fun θ ↦ g θ i) := fun i ↦ by
    rw [show (fun θ ↦ g θ i) = fun θ ↦ Real.cos θ * pos i 1 - Real.sin θ * x i from
      funext fun θ ↦ hg_formula θ i]
    exact (Real.continuous_cos.mul continuous_const).sub (Real.continuous_sin.mul continuous_const)
  let midVal : Finset (Fin n) → (Fin n → ℝ) → ℝ :=
    fun S f ↦ (kthVal S (m - 1) f + kthVal S m f) / 2
  let diff : ℝ → ℝ := fun θ ↦ midVal R₀ (g θ) - midVal L (g θ)
  have hdiff_cont : Continuous diff :=
    (((continuous_kthVal R₀ (m - 1) fun i _ ↦ hg_cont i).add
      (continuous_kthVal R₀ m fun i _ ↦ hg_cont i)).div_const 2).sub
      (((continuous_kthVal L (m - 1) fun i _ ↦ hg_cont i).add
        (continuous_kthVal L m fun i _ ↦ hg_cont i)).div_const 2)
  have hmid_neg : ∀ {S : Finset (Fin n)}, S.card = 2 * m →
      midVal S (g Real.pi) = -midVal S (g 0) := fun hSc ↦ by
    dsimp [midVal]; rw [show g Real.pi = fun i ↦ -g 0 i from
      funext fun i ↦ by rw [hg_formula, hg_formula]; simp,
      kthVal_neg_of_card_eq hSc (by omega), kthVal_neg_of_card_eq hSc (by omega),
      show 2 * m - 1 - (m - 1) = m by omega, show 2 * m - 1 - m = m - 1 by omega]; ring
  obtain ⟨θ₀, _, hdiff₀⟩ : ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, diff θ = 0 := by
    have hdiff_pi : diff Real.pi = -diff 0 := by
      dsimp [diff]; rw [hmid_neg hR₀_card, hmid_neg hL_card]; ring
    rcases le_total (diff 0) 0 with hle | hge
    · exact intermediate_value_Icc Real.pi_pos.le hdiff_cont.continuousOn ⟨hle, by linarith⟩
    · exact intermediate_value_Icc' Real.pi_pos.le hdiff_cont.continuousOn ⟨by linarith, hge⟩
  let b₀ : ℝ := midVal L (g θ₀)
  have hb₀_R₀ : midVal R₀ (g θ₀) = b₀ := by dsimp [diff, b₀] at hdiff₀ ⊢; linarith
  have hL_c := card_filter_le_ge_of_midVal_eq hm hL_card (g θ₀)
  have hR₀_c : m ≤ (R₀.filter (fun i ↦ g θ₀ i ≤ b₀)).card ∧
      m ≤ (R₀.filter (fun i ↦ b₀ ≤ g θ₀ i)).card :=
    hb₀_R₀ ▸ card_filter_le_ge_of_midVal_eq hm hR₀_card (g θ₀)
  let C : Finset (Fin n) := Finset.univ.filter (fun i ↦ g θ₀ i = b₀)
  have hu₂_ne : u₂ θ₀ ≠ 0 := fun h0 ↦ by
    have h0' := congrArg (· 0) h0; have h1' := congrArg (· 1) h0
    dsimp [u₂] at h0' h1'; simp only [neg_eq_zero] at h0' h1'
    have := Real.sin_sq_add_cos_sq θ₀; rw [h0'] at h1' this
    simp only [mul_zero, sub_zero] at h1'; rw [h1'] at this; norm_num at this
  have hC_card : C.card ≤ 2 := by
    by_contra hgt2; obtain ⟨p3, hp3C⟩ := exists_emb_of_card_ge (show 3 ≤ C.card by omega)
    have hi1 : inner ℝ (u₂ θ₀) (pos (p3 1) - pos (p3 0)) = 0 := by
      have hp1 : g θ₀ (p3 1) = b₀ := (Finset.mem_filter.mp (hp3C 1)).2
      have hp0 : g θ₀ (p3 0) = b₀ := (Finset.mem_filter.mp (hp3C 0)).2
      rw [inner_sub_right]; change g θ₀ (p3 1) - g θ₀ (p3 0) = 0; linarith
    have hi2 : inner ℝ (u₂ θ₀) (pos (p3 2) - pos (p3 0)) = 0 := by
      have hp2 : g θ₀ (p3 2) = b₀ := (Finset.mem_filter.mp (hp3C 2)).2
      have hp0 : g θ₀ (p3 0) = b₀ := (Finset.mem_filter.mp (hp3C 0)).2
      rw [inner_sub_right]; change g θ₀ (p3 2) - g θ₀ (p3 0) = 0; linarith
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hi1 hi2
    simp only [RCLike.inner_apply, conj_trivial] at hi1 hi2
    refine planarCross_ne_zero_of_inGeneralPosition hgp
      (i := p3 0) (j := p3 1) (k := p3 2)
      (p3.injective.ne (by decide)) (p3.injective.ne (by decide))
      (p3.injective.ne (by decide)) ?_
    rw [EuclideanGeometry.planarCross_def]
    by_cases hu0 : u₂ θ₀ 0 = 0
    · rw [hu0, mul_zero, zero_add] at hi1 hi2
      have hu1 : u₂ θ₀ 1 ≠ 0 := fun h1 ↦ hu₂_ne (by ext k; fin_cases k <;> simp [hu0, h1])
      rw [(mul_eq_zero.mp hi1).resolve_right hu1, (mul_eq_zero.mp hi2).resolve_right hu1]; ring
    · have hlin : (pos (p3 1) - pos (p3 0)) 0 * (pos (p3 2) - pos (p3 0)) 1 * u₂ θ₀ 0 =
          (pos (p3 1) - pos (p3 0)) 1 * (pos (p3 2) - pos (p3 0)) 0 * u₂ θ₀ 0 := by
        linear_combination (pos (p3 2) - pos (p3 0)) 1 * hi1 - (pos (p3 1) - pos (p3 0)) 1 * hi2
      linarith [mul_right_cancel₀ hu0 hlin]
  have hbuild : ∀ {θ' b₂ : ℝ},
      m ≤ (R₀.filter (fun i ↦ b₂ < g θ' i)).card →
      m ≤ (R₀.filter (fun i ↦ g θ' i < b₂)).card →
      m ≤ (L.filter (fun i ↦ g θ' i < b₂)).card →
      m ≤ (L.filter (fun i ↦ b₂ < g θ' i)).card →
      ∃ (u₁ u₂ : EuclideanSpace ℝ (Fin 2)) (b₁ b₂ : ℝ) (v₁ v₂ v₃ v₄ : Fin (n / 4) ↪ Fin n),
        (∀ j, b₁ < inner ℝ u₁ (pos (v₁ j)) ∧ b₂ < inner ℝ u₂ (pos (v₁ j))) ∧
        (∀ j, b₁ < inner ℝ u₁ (pos (v₂ j)) ∧ inner ℝ u₂ (pos (v₂ j)) < b₂) ∧
        (∀ j, inner ℝ u₁ (pos (v₃ j)) < b₁ ∧ inner ℝ u₂ (pos (v₃ j)) < b₂) ∧
        (∀ j, inner ℝ u₁ (pos (v₄ j)) < b₁ ∧ b₂ < inner ℝ u₂ (pos (v₄ j))) := by
    intro θ' b₂ hq1 hq2 hq3 hq4
    obtain ⟨v₁, hv₁⟩ := exists_emb_of_card_ge hq1
    obtain ⟨v₂, hv₂⟩ := exists_emb_of_card_ge hq2
    obtain ⟨v₃, hv₃⟩ := exists_emb_of_card_ge hq3
    obtain ⟨v₄, hv₄⟩ := exists_emb_of_card_ge hq4
    exact ⟨u₁, u₂ θ', b₁, b₂, v₁, v₂, v₃, v₄,
      fun j ↦ ⟨hR_gt _ (Finset.mem_filter.mp (hv₁ j)).1, (Finset.mem_filter.mp (hv₁ j)).2⟩,
      fun j ↦ ⟨hR_gt _ (Finset.mem_filter.mp (hv₂ j)).1, (Finset.mem_filter.mp (hv₂ j)).2⟩,
      fun j ↦ ⟨hL_lt _ (Finset.mem_filter.mp (hv₃ j)).1, (Finset.mem_filter.mp (hv₃ j)).2⟩,
      fun j ↦ ⟨hL_lt _ (Finset.mem_filter.mp (hv₄ j)).1, (Finset.mem_filter.mp (hv₄ j)).2⟩⟩
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := exists_delta_off_filter (g θ₀) b₀
  have hdisj_LR₀ : Disjoint L R₀ := Finset.disjoint_left.mpr fun p hpL hpR ↦ by
    have := hL_lt p hpL; have := hR_gt p hpR; linarith
  by_cases hC1 : C.card ≤ 1
  · obtain ⟨p₀, hp₀_sub⟩ : ∃ p₀ : Fin n, C ⊆ {p₀} :=
      if hC0 : C.card = 0 then ⟨⟨0, by omega⟩, by simp [Finset.card_eq_zero.mp hC0]⟩
      else let ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp (show C.card = 1 by omega); ⟨p₀, hp₀.subset⟩
    have hshift_s : ∀ {s : ℝ} {S : Finset (Fin n)}, (s = 1 ∨ s = -1) →
        m ≤ (S.filter (fun i ↦ s * g θ₀ i ≤ s * b₀)).card →
        m ≤ (S.filter (fun i ↦ s * g θ₀ i < s * (b₀ + s * (δ / 2)))).card := fun hs hc ↦
      hc.trans (Finset.card_le_card fun i hi ↦ by
        simp only [Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, by rcases hs with rfl | rfl <;> linarith⟩)
    have hkeep_s : ∀ {s : ℝ} {S : Finset (Fin n)}, (s = 1 ∨ s = -1) →
        m ≤ (S.filter (fun i ↦ s * b₀ < s * g θ₀ i)).card →
        m ≤ (S.filter (fun i ↦ s * (b₀ + s * (δ / 2)) < s * g θ₀ i)).card := fun hs hc ↦
      hc.trans (Finset.card_le_card fun i hi ↦ by
        simp only [Finset.mem_filter] at hi ⊢
        rcases hs with rfl | rfl <;>
          [have hd := hδ_bound i (by linarith); have hd := hδ_bound i (by linarith)] <;>
          [rw [abs_of_pos (by linarith)] at hd; rw [abs_of_neg (by linarith)] at hd] <;>
          exact ⟨hi.1, by linarith⟩)
    have hcase_not : ∀ {S₁ S₂ : Finset (Fin n)}, S₁.card = 2 * m → p₀ ∉ S₂ →
        m ≤ (S₁.filter (fun i ↦ g θ₀ i ≤ b₀)).card → m ≤ (S₁.filter (fun i ↦ b₀ ≤ g θ₀ i)).card →
        m ≤ (S₂.filter (fun i ↦ g θ₀ i ≤ b₀)).card → m ≤ (S₂.filter (fun i ↦ b₀ ≤ g θ₀ i)).card →
        ∃ b₂ : ℝ, m ≤ (S₁.filter (fun i ↦ b₂ < g θ₀ i)).card ∧
          m ≤ (S₁.filter (fun i ↦ g θ₀ i < b₂)).card ∧
          m ≤ (S₂.filter (fun i ↦ b₂ < g θ₀ i)).card ∧
          m ≤ (S₂.filter (fun i ↦ g θ₀ i < b₂)).card := by
      intro S₁ S₂ hSc1 hp2 h1le h1ge h2le h2ge
      have hne2 : ∀ i ∈ S₂, g θ₀ i ≠ b₀ := fun i hi2 hgb ↦ hp2 <|
        (Finset.mem_singleton.mp (hp₀_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgb⟩))) ▸ hi2
      have h2lt : (S₂.filter (fun i ↦ g θ₀ i < b₀)).card = (S₂.filter (fun i ↦ g θ₀ i ≤ b₀)).card :=
        congrArg Finset.card
          (Finset.filter_congr fun i hi ↦ ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h (hne2 i hi)⟩)
      have h2gt : (S₂.filter (fun i ↦ b₀ < g θ₀ i)).card = (S₂.filter (fun i ↦ b₀ ≤ g θ₀ i)).card :=
        congrArg Finset.card
          (Finset.filter_congr fun i hi ↦ ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h (hne2 i hi).symm⟩)
      have heq1 : (S₁.filter (fun i ↦ g θ₀ i = b₀)).card ≤ 1 :=
        (Finset.card_le_card fun i hi ↦ hp₀_sub (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)).trans_eq (Finset.card_singleton p₀)
      have hpart1 := card_filter_add_not S₁ (fun i ↦ g θ₀ i ≤ b₀); rw [hSc1] at hpart1
      have hle1 := card_filter_le_eq_add_lt S₁ (g θ₀) b₀
      have hnot_eq : (S₁.filter (fun i ↦ ¬g θ₀ i ≤ b₀)).card =
          (S₁.filter (fun i ↦ b₀ < g θ₀ i)).card :=
        congrArg Finset.card (Finset.filter_congr fun _ _ ↦ not_le)
      obtain ⟨s, hs, h1opp⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          m ≤ (S₁.filter (fun i ↦ s * b₀ < s * g θ₀ i)).card :=
        if hgt : m ≤ (S₁.filter (fun i ↦ b₀ < g θ₀ i)).card then
          ⟨1, Or.inl rfl, by simp only [one_mul]; exact hgt⟩
        else ⟨-1, Or.inr rfl, by simp only [neg_one_mul, neg_lt_neg_iff]; omega⟩
      rcases hs with hs1 | hs1
      · rw [hs1] at h1opp
        have a := hkeep_s (S := S₁) (Or.inl rfl) h1opp
        have b := hshift_s (S := S₁) (Or.inl rfl) (by simp only [one_mul]; exact h1le)
        have c := hkeep_s (S := S₂) (Or.inl rfl) (by simp only [one_mul]; rw [h2gt]; exact h2ge)
        have d := hshift_s (S := S₂) (Or.inl rfl) (by simp only [one_mul]; exact h2le)
        simp only [one_mul] at a b c d; exact ⟨_, a, b, c, d⟩
      · rw [hs1] at h1opp
        have a := hkeep_s (S := S₁) (Or.inr rfl) h1opp
        have b := hshift_s (S := S₁) (Or.inr rfl)
          (by simp only [neg_one_mul, neg_le_neg_iff]; exact h1ge)
        have c := hkeep_s (S := S₂) (Or.inr rfl)
          (by simp only [neg_one_mul, neg_lt_neg_iff]; rw [h2lt]; exact h2le)
        have d := hshift_s (S := S₂) (Or.inr rfl)
          (by simp only [neg_one_mul, neg_le_neg_iff]; exact h2ge)
        simp only [neg_one_mul, neg_lt_neg_iff] at a b c d; exact ⟨_, b, a, d, c⟩
    by_cases hpR : p₀ ∈ R₀
    · obtain ⟨b₂, a, b, c, d⟩ := hcase_not hR₀_card
        (fun h ↦ Finset.disjoint_left.mp hdisj_LR₀ h hpR) hR₀_c.1 hR₀_c.2 hL_c.1 hL_c.2
      exact hbuild a b d c
    · obtain ⟨b₂, a, b, c, d⟩ := hcase_not hL_card hpR hL_c.1 hL_c.2 hR₀_c.1 hR₀_c.2
      exact hbuild c d b a
  · obtain ⟨θ', b₂, hq1, hq2, hq3, hq4⟩ :=
      exists_quadrant_split_of_two_on_line hm hx_inj hg_formula hg_cont
        hL_card hR₀_card hdisj_LR₀ rfl hb₀_R₀ (by change C.card = 2; omega)
    exact hbuild hq1 hq2 hq3 hq4
private noncomputable def theta1RemBound (n : ℕ) : ℝ :=
  2 * (n : ℝ) * Real.logb 2 (n : ℝ) + 6 * (n : ℝ)
private lemma theta1_choose_bound {n k₁ k₃ kW : ℕ} (hn : 12 ≤ n)
    (hb₁ : ((n / 4).choose 2 : ℝ) ≤ (k₁ * 5 : ℝ) + theta1RemBound (n / 4))
    (hb₃ : ((n / 4).choose 2 : ℝ) ≤ (k₃ * 5 : ℝ) + theta1RemBound (n / 4))
    (hbW : ((n - 2 * (n / 4)).choose 2 : ℝ) ≤
      (kW * 5 : ℝ) + theta1RemBound (n - 2 * (n / 4))) :
    (n.choose 2 : ℝ) ≤
      (((n / 4) * (n / 4) + (k₁ + (k₃ + kW)) : ℕ) : ℝ) * 5 + theta1RemBound n := by
  set m := n / 4; set w := n - 2 * m
  have hm : 3 ≤ m := by omega
  have h4m : 4 * m ≤ n := Nat.mul_div_le n 4
  have hc : ∀ k : ℕ, 2 * k.choose 2 = k * (k - 1) := fun k ↦ by
    rw [Nat.choose_two_right]; exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self k)
  have hc_n := hc n; have hc_m := hc m; have hc_W := hc w
  have hcast_eq : (n.choose 2 : ℝ) = (m.choose 2 : ℝ) + (m.choose 2 : ℝ) + (w.choose 2 : ℝ) +
      5 * ((m : ℝ) * (m : ℝ)) + ((2 * m * (n - 4 * m) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by
      have hw_eq : (w : ℤ) = (n : ℤ) - 2 * (m : ℤ) := by omega
      zify [show 1 ≤ n by omega, show 1 ≤ m by omega, show 2 * m ≤ n by omega,
        show 1 ≤ w by omega, h4m] at hc_n hc_m hc_W ⊢; nlinarith only [hc_n, hc_m, hc_W, hw_eq]) :
      n.choose 2 = m.choose 2 + m.choose 2 + w.choose 2 + 5 * (m * m) + 2 * m * (n - 4 * m))
  have hrem_cross : ((2 * m * (n - 4 * m) : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) := by
    have hnm4 : n - 4 * m ≤ 3 := by dsimp [m]; omega
    have hr : 4 * (2 * m * (n - 4 * m)) ≤ 6 * n := by nlinarith
    have hr' : ((4 * (2 * m * (n - 4 * m)) : ℕ) : ℝ) ≤ ((6 * n : ℕ) : ℝ) := by exact_mod_cast hr
    push_cast at hr' ⊢; linarith only [hr']
  have hxn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlogW : Real.logb 2 (w : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    (Real.logb_le_logb (by norm_num) (by exact_mod_cast (show 0 < w by omega)) hxn_pos).mpr
      (by exact_mod_cast (show w ≤ n by omega))
  have hlogm : Real.logb 2 (m : ℝ) ≤ Real.logb 2 (n : ℝ) - 2 := by
    have hr : ((4 * m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4m
    push_cast at hr
    have h1 := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast (show 0 < m by omega)) (by positivity)).mpr
      (show (m : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) by linarith only [hr])
    rw [Real.logb_mul (by norm_num) hxn_pos.ne', show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)] at h1; linarith
  have hrec_ineq :
      theta1RemBound w + 2 * theta1RemBound m + (3 / 2 : ℝ) * (n : ℝ) ≤ theta1RemBound n := by
    dsimp [theta1RemBound]
    have hxW : (w : ℝ) + 2 * (m : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : w + 2 * m = n)
    have hr : ((3 * n : ℕ) : ℝ) ≤ ((16 * m : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 3 * n ≤ 16 * m)
    push_cast at hr
    have h1 := mul_le_mul_of_nonneg_left hlogW (by positivity : (0 : ℝ) ≤ 2 * (w : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hlogm (by positivity : (0 : ℝ) ≤ 4 * (m : ℝ))
    have h3 : 2 * (w : ℝ) * Real.logb 2 (n : ℝ) + 6 * (w : ℝ) +
        (4 * (m : ℝ) * (Real.logb 2 (n : ℝ) - 2) + 2 * (6 * (m : ℝ))) + 8 * (m : ℝ) =
        2 * (n : ℝ) * Real.logb 2 (n : ℝ) + 6 * (n : ℝ) := by
      linear_combination (2 * Real.logb 2 (n : ℝ) + 6) * hxW
    linarith only [h1, h2, h3, hr]
  push_cast; linarith only [hcast_eq, hb₁, hb₃, hbW, hrem_cross, hrec_ineq]
private lemma mod_add_cancel {M a b c : ℕ} (hM : 0 < M) (ha : a < M) (hb : b < M)
    (h : (a + c) % M = (b + c) % M) : a = b := by
  have h1 : (a + c % M) % M = (b + c % M) % M := by
    simpa [Nat.add_mod] using h
  have hc : c % M < M := Nat.mod_lt c hM
  rcases lt_or_ge (a + c % M) M with h1' | h1' <;> rcases lt_or_ge (b + c % M) M with h2' | h2'
  · rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2'] at h1; omega
  · have h2'' : b + c % M - M < M := by omega
    rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_sub_mod h2', Nat.mod_eq_of_lt h2''] at h1; omega
  · have h1'' : a + c % M - M < M := by omega
    rw [Nat.mod_eq_sub_mod h1', Nat.mod_eq_of_lt h1'', Nat.mod_eq_of_lt h2'] at h1; omega
  · have h1'' : a + c % M - M < M := by omega
    have h2'' : b + c % M - M < M := by omega
    rw [Nat.mod_eq_sub_mod h1', Nat.mod_eq_of_lt h1'',
      Nat.mod_eq_sub_mod h2', Nat.mod_eq_of_lt h2''] at h1; omega
private lemma exists_theta1_packing_uncovered_le :
    ∀ (n : ℕ) (H : GeometricGraph n), H.graph = ⊤ →
      ∃ k : ℕ, IsGeometricPackingSize H (planeDrawings theta1) k ∧
        (H.edgeCount : ℝ) ≤ (k * 5 : ℝ) + theta1RemBound n := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H htop
    by_cases hn12 : n < 12
    · refine ⟨0, isGeometricPackingSize_zero H _, ?_⟩
      rw [H.edgeCount_eq_choose_two_of_graph_eq_top htop, Nat.choose_two_right,
        Nat.cast_zero, zero_mul, zero_add]
      by_cases hn0 : n = 0; · subst hn0; simp [theta1RemBound]
      have hlog_nn := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
        (by exact_mod_cast (show 1 ≤ n by omega) : (1 : ℝ) ≤ (n : ℝ))
      have hreal : ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ 6 * (n : ℝ) := by
        exact_mod_cast Nat.div_le_of_le_mul (by
          have := Nat.mul_le_mul_left n (by omega : n - 1 ≤ 12); linarith)
      have hpos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; dsimp [theta1RemBound]; nlinarith
    have hn : 12 ≤ n := by omega
    let m : ℕ := n / 4; have hm : 3 ≤ m := by dsimp [m]; omega
    obtain ⟨u₁, u₂, b₁, b₂, v₁, v₂, v₃, v₄, hq1, hq2, hq3, hq4⟩ :=
      exists_four_quadrant_equipartition H.inGeneralPosition
    change Fin m ↪ Fin n at v₁ v₂ v₃ v₄
    change ∀ j : Fin m, _ at hq1 hq2 hq3 hq4
    let V₁ : Finset (Fin n) := Finset.univ.image v₁
    let V₃ : Finset (Fin n) := Finset.univ.image v₃
    let W : Finset (Fin n) := Finset.univ \ (V₁ ∪ V₃)
    have hdisj_13 : Disjoint V₁ V₃ := Finset.disjoint_left.mpr fun x hx1 hx3 ↦ by
      rcases Finset.mem_image.mp hx1 with ⟨j, _, rfl⟩
      rcases Finset.mem_image.mp hx3 with ⟨k, _, heq⟩
      have h1 := (hq1 j).1; have h3 := (hq3 k).1; rw [← heq] at h1; linarith
    obtain ⟨embW, hembW⟩ := exists_emb_of_card_ge (S := W) (m := n - 2 * m) (by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_union_of_disjoint hdisj_13, Finset.card_image_of_injective _ v₁.injective,
        Finset.card_image_of_injective _ v₃.injective]; simp; omega)
    let H₁ : GeometricGraph m := ⟨H.pos ∘ v₁, H.inGeneralPosition.comp_injective v₁.injective, ⊤⟩
    let H₃ : GeometricGraph m := ⟨H.pos ∘ v₃, H.inGeneralPosition.comp_injective v₃.injective, ⊤⟩
    let HW : GeometricGraph (n - 2 * m) :=
      ⟨H.pos ∘ embW, H.inGeneralPosition.comp_injective embW.injective, ⊤⟩
    obtain ⟨k₁, ⟨c₁, hcong₁, hdisj₁⟩, hb₁⟩ := ih m (by omega) H₁ rfl
    obtain ⟨k₃, ⟨c₃, hcong₃, hdisj₃⟩, hb₃⟩ := ih m (by omega) H₃ rfl
    obtain ⟨kW, ⟨cW, hcongW, hdisjW⟩, hbW⟩ := ih (n - 2 * m) (by omega) HW rfl
    let qIdx : Fin m × Fin m → Fin m :=
      fun p ↦ ⟨(p.1.val + p.2.val) % m, Nat.mod_lt _ (by omega)⟩
    let gridEmb : Fin (m * m) → (Fin 4 ↪ Fin n) := fun idx ↦
      let p := finProdFinEquiv.symm idx
      let w₀ := v₁ p.1; let w₁ := v₂ p.2; let w₂ := v₃ (qIdx p); let w₃ := v₄ p.2
      let f4 : Fin 4 → Fin n
        | 0 => w₀ | 1 => w₁ | 2 => w₂ | 3 => w₃
      ⟨f4, fun a b hab ↦ by
        obtain ⟨h1a, h1b⟩ := hq1 p.1; obtain ⟨h2a, h2b⟩ := hq2 p.2
        obtain ⟨h3a, h3b⟩ := hq3 (qIdx p); obtain ⟨h4a, h4b⟩ := hq4 p.2
        change b₁ < inner ℝ u₁ (H.pos w₀) at h1a
        change b₂ < inner ℝ u₂ (H.pos w₀) at h1b
        change b₁ < inner ℝ u₁ (H.pos w₁) at h2a
        change inner ℝ u₂ (H.pos w₁) < b₂ at h2b
        change inner ℝ u₁ (H.pos w₂) < b₁ at h3a
        change inner ℝ u₂ (H.pos w₂) < b₂ at h3b
        change inner ℝ u₁ (H.pos w₃) < b₁ at h4a
        change b₂ < inner ℝ u₂ (H.pos w₃) at h4b
        have hpos := congrArg H.pos hab
        fin_cases a <;> fin_cases b <;> dsimp [f4] at hpos
        all_goals first
          | rfl
          | (exfalso; simp only [hpos] at *; linarith)⟩
    let gridCopies : Fin (m * m) → GeometricSubgraph H 4 := fun idx ↦
      ⟨gridEmb idx, theta1, fun {u v} huv ↦ by rw [htop]; exact (gridEmb idx).injective.ne huv.ne⟩
    let allCopies : Fin ((m * m) + (k₁ + (k₃ + kW))) → GeometricSubgraph H 4 :=
      Fin.addCases gridCopies (Fin.addCases (fun i ↦ liftSubgraph H htop v₁ (c₁ i))
        (Fin.addCases (fun i ↦ liftSubgraph H htop v₃ (c₃ i))
          (fun i ↦ liftSubgraph H htop embW (cW i))))
    have hgrid_edge_quad : ∀ (idx : Fin (m * m)) (e : Sym2 (Fin n)),
        e ∈ (gridCopies idx).edgeFinset →
        let p := finProdFinEquiv.symm idx
        e = s(v₁ p.1, v₂ p.2) ∨ e = s(v₂ p.2, v₃ (qIdx p)) ∨ e = s(v₃ (qIdx p), v₄ p.2) ∨
        e = s(v₄ p.2, v₁ p.1) ∨ e = s(v₁ p.1, v₃ (qIdx p)) := by
      intro idx e he
      classical
      simp only [gridCopies, GeometricSubgraph.edgeFinset_def, Finset.mem_image] at he
      rcases he with ⟨e', he', rfl⟩; rw [SimpleGraph.mem_edgeFinset] at he'
      induction e' using Sym2.ind with
      | _ u v =>
        change theta1.Adj u v at he'; rw [theta1_adj_iff] at he'
        dsimp only [gridCopies, gridEmb, Sym2.map_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three]
        rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        all_goals first
          | exact Or.inl rfl
          | exact Or.inl (Sym2.eq_swap ..)
          | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inl (Sym2.eq_swap ..))
          | exact Or.inr (Or.inr (Or.inl rfl))
          | exact Or.inr (Or.inr (Or.inl (Sym2.eq_swap ..)))
          | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          | exact Or.inr (Or.inr (Or.inr (Or.inl (Sym2.eq_swap ..))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (Sym2.eq_swap ..))))
    let quadOf : Fin n → ℕ := fun x ↦
      if b₁ < inner ℝ u₁ (H.pos x) then (if b₂ < inner ℝ u₂ (H.pos x) then 1 else 2)
      else (if inner ℝ u₂ (H.pos x) < b₂ then 3 else 4)
    have hqo1 : ∀ j, quadOf (v₁ j) = 1 := fun j ↦ by simp [quadOf, (hq1 j).1, (hq1 j).2]
    have hqo2 : ∀ k, quadOf (v₂ k) = 2 := fun k ↦ by
      simp [quadOf, (hq2 k).1, not_lt.mpr (hq2 k).2.le]
    have hqo3 : ∀ j, quadOf (v₃ j) = 3 := fun j ↦ by
      simp [quadOf, not_lt.mpr (hq3 j).1.le, (hq3 j).2]
    have hqo4 : ∀ k, quadOf (v₄ k) = 4 := fun k ↦ by
      simp [quadOf, not_lt.mpr (hq4 k).1.le, not_lt.mpr (hq4 k).2.le]
    let setTag : Fin n → ℕ := fun x ↦ if x ∈ V₁ then 0 else if x ∈ V₃ then 1 else 2
    have htag_v1 : ∀ j, setTag (v₁ j) = 0 := fun j ↦ by simp [setTag, V₁]
    have htag_v3 : ∀ j, setTag (v₃ j) = 1 := fun j ↦ by
      have hnot : v₃ j ∉ V₁ :=
        Finset.disjoint_right.mp hdisj_13 (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      simp [setTag, V₃, hnot]
    have htag_W : ∀ x ∈ W, setTag x = 2 := fun x hx ↦ by
      have hnot := (Finset.mem_sdiff.mp hx).2; simp only [Finset.mem_union, not_or] at hnot
      simp [setTag, hnot.1, hnot.2]
    have hqo24_W : ∀ x : Fin n, quadOf x = 2 ∨ quadOf x = 4 → x ∈ W := fun x _ ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        simp only [V₁, V₃, Finset.mem_union, Finset.mem_image, not_or, not_exists]
        exact ⟨fun j h ↦ by have := h.2 ▸ hqo1 j; omega, fun j h ↦ by have := h.2 ▸ hqo3 j; omega⟩⟩
    let copyTag : Fin ((m * m) + (k₁ + (k₃ + kW))) → ℕ :=
      Fin.addCases (fun _ ↦ 0) (Fin.addCases (fun _ ↦ 1) (Fin.addCases (fun _ ↦ 2) (fun _ ↦ 3)))
    have hlift_tag : ∀ {m' t : ℕ} (f : Fin m' ↪ Fin n), (∀ j, setTag (f j) = t) →
        ∀ (c : GeometricSubgraph
          (⟨H.pos ∘ f, H.inGeneralPosition.comp_injective f.injective, ⊤⟩ : GeometricGraph m') 4)
          (a b : Fin n), s(a, b) ∈ (liftSubgraph H htop f c).edgeFinset →
            setTag a = t ∧ setTag b = t := by
      intro m' t f hf c a b he
      classical
      simp only [liftSubgraph_def, GeometricSubgraph.edgeFinset_def, Finset.mem_image] at he
      rcases he with ⟨e', _, heq⟩; induction e' using Sym2.ind with
      | _ u v =>
        rw [Sym2.map_mk, Sym2.eq_iff] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hf]
    have hcopy_setTag : ∀ idx (a b : Fin n), s(a, b) ∈ (allCopies idx).edgeFinset →
        (copyTag idx = 0 ∧ setTag a ≠ setTag b) ∨ (copyTag idx = 1 ∧ setTag a = 0 ∧ setTag b = 0) ∨
        (copyTag idx = 2 ∧ setTag a = 1 ∧ setTag b = 1) ∨
        (copyTag idx = 3 ∧ setTag a = 2 ∧ setTag b = 2) :=
      Fin.addCases (fun g₁ a b he ↦ by
          simp only [allCopies, copyTag, Fin.addCases_left] at he ⊢
          refine Or.inl ⟨trivial, fun hteq ↦ ?_⟩
          rcases hgrid_edge_quad g₁ s(a, b) he with h1 | h1 | h1 | h1 | h1 <;>
            rw [Sym2.eq_iff] at h1 <;> rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [htag_v1, htag_v3, htag_W _ (hqo24_W _ (Or.inl (hqo2 _))),
              htag_W _ (hqo24_W _ (Or.inr (hqo4 _)))] at hteq)
        (Fin.addCases
          (fun i₁ a b he ↦ by
            simp only [allCopies, copyTag, Fin.addCases_right, Fin.addCases_left] at he ⊢
            exact Or.inr (Or.inl ⟨trivial, hlift_tag v₁ htag_v1 (c₁ i₁) _ _ he⟩))
          (Fin.addCases
            (fun i₃ a b he ↦ by
              simp only [allCopies, copyTag, Fin.addCases_right, Fin.addCases_left] at he ⊢
              exact Or.inr (Or.inr (Or.inl ⟨trivial, hlift_tag v₃ htag_v3 (c₃ i₃) _ _ he⟩)))
            (fun iW a b he ↦ by
              simp only [allCopies, copyTag, Fin.addCases_right] at he ⊢
              exact Or.inr (Or.inr (Or.inr ⟨trivial,
                hlift_tag embW (fun i ↦ htag_W _ (hembW i)) (cW iW) _ _ he⟩)))))
    have hdiff_tag : ∀ idx₁ idx₂, copyTag idx₁ ≠ copyTag idx₂ →
        Disjoint (allCopies idx₁).edgeFinset (allCopies idx₂).edgeFinset := fun idx₁ idx₂ hnt ↦
      Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
        induction e using Sym2.ind with
        | _ a b => rcases hcopy_setTag idx₁ a b he₁ with h1 | h1 | h1 | h1 <;>
            rcases hcopy_setTag idx₂ a b he₂ with h2 | h2 | h2 | h2 <;> omega
    have hgrid_disj : ∀ (g₁ g₂ : Fin (m * m)), g₁ ≠ g₂ →
        Disjoint (gridCopies g₁).edgeFinset (gridCopies g₂).edgeFinset := by
      intro g₁ g₂ hgne; rw [Finset.disjoint_left]; intro e he₁ he₂
      set p₁ := finProdFinEquiv.symm g₁; set p₂ := finProdFinEquiv.symm g₂
      let in2 (x : Fin n) : Prop := x = v₁ p₂.1 ∨ x = v₂ p₂.2 ∨ x = v₃ (qIdx p₂) ∨ x = v₄ p₂.2
      have hq_pt : ∀ {x : Fin n}, in2 x →
          (quadOf x = 1 → x = v₁ p₂.1) ∧ (quadOf x = 2 → x = v₂ p₂.2) ∧
          (quadOf x = 3 → x = v₃ (qIdx p₂)) ∧ (quadOf x = 4 → x = v₄ p₂.2) := by
        rintro x (rfl | rfl | rfl | rfl) <;> simp [hqo1, hqo2, hqo3, hqo4]
      have hv_in : ∀ {x y : Fin n}, e = s(x, y) → in2 x ∧ in2 y := fun hxy ↦ by
        subst hxy; rcases hgrid_edge_quad g₂ _ he₂ with h | h | h | h | h <;>
          rw [Sym2.eq_iff] at h <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact ⟨by simp [in2, p₂], by simp [in2, p₂]⟩
      have hv1 {x} (h : x = v₁ p₁.1) (hx : in2 x) : p₁.1 = p₂.1 :=
        v₁.injective (h.symm.trans ((hq_pt hx).1 (h ▸ hqo1 p₁.1)))
      have hv2 {x} (h : x = v₂ p₁.2) (hx : in2 x) : p₁.2 = p₂.2 :=
        v₂.injective (h.symm.trans ((hq_pt hx).2.1 (h ▸ hqo2 p₁.2)))
      have hv3 {x} (h : x = v₃ (qIdx p₁)) (hx : in2 x) :
          (p₁.1.val + p₁.2.val) % m = (p₂.1.val + p₂.2.val) % m :=
        Fin.mk.inj (v₃.injective (h.symm.trans ((hq_pt hx).2.2.1 (h ▸ hqo3 (qIdx p₁)))))
      have hv4 {x} (h : x = v₄ p₁.2) (hx : in2 x) : p₁.2 = p₂.2 :=
        v₄.injective (h.symm.trans ((hq_pt hx).2.2.2 (h ▸ hqo4 p₁.2)))
      refine hgne (finProdFinEquiv.symm.injective ?_)
      rcases hgrid_edge_quad g₁ e he₁ with h | h | h | h | h <;> obtain ⟨hx, hy⟩ := hv_in h
      · exact Prod.ext (hv1 rfl hx) (hv2 rfl hy)
      · have h2 := hv2 rfl hx; have hm' := hv3 rfl hy; rw [h2] at hm'
        exact Prod.ext (Fin.ext (mod_add_cancel (by omega) p₁.1.isLt p₂.1.isLt hm')) h2
      · have hm' := hv3 rfl hx; have h2 := hv4 rfl hy; rw [h2] at hm'
        exact Prod.ext (Fin.ext (mod_add_cancel (by omega) p₁.1.isLt p₂.1.isLt hm')) h2
      · exact Prod.ext (hv1 rfl hy) (hv4 rfl hx)
      · have h1 := hv1 rfl hx; have hm' := hv3 rfl hy
        rw [h1, Nat.add_comm p₂.1.val p₁.2.val, Nat.add_comm p₂.1.val p₂.2.val] at hm'
        exact Prod.ext h1 (Fin.ext (mod_add_cancel (by omega) p₁.2.isLt p₂.2.isLt hm'))
    refine ⟨(m * m) + (k₁ + (k₃ + kW)), ⟨allCopies,
      Fin.addCases (fun gidx ↦ by
        simp only [allCopies, Fin.addCases_left]; let p := finProdFinEquiv.symm gidx
        exact ⟨(gridCopies gidx).toGeometricGraph,
          mem_planeDrawings_theta1_of_quadrants rfl (hq1 p.1) (hq2 p.2) (hq3 (qIdx p)) (hq4 p.2),
          GeometricGraph.Congruent.refl _⟩)
        (Fin.addCases (fun i₁ ↦ by
            simpa only [allCopies, Fin.addCases_right, Fin.addCases_left,
              liftSubgraph_toGeometricGraph] using hcong₁ i₁)
          (Fin.addCases (fun i₃ ↦ by
              simpa only [allCopies, Fin.addCases_right, Fin.addCases_left,
                liftSubgraph_toGeometricGraph] using hcong₃ i₃)
            (fun iW ↦ by
              simpa only [allCopies, Fin.addCases_right, liftSubgraph_toGeometricGraph] using
                hcongW iW))),
      fun idx₁ idx₂ hne ↦ by
        by_cases htag_ne : copyTag idx₁ ≠ copyTag idx₂; · exact hdiff_tag idx₁ idx₂ htag_ne
        push Not at htag_ne
        cases idx₁ using Fin.addCases with
        | left g₁ =>
          cases idx₂ using Fin.addCases with
          | left g₂ =>
            simpa only [allCopies, Fin.addCases_left] using
              hgrid_disj g₁ g₂ (fun h ↦ hne (congrArg (Fin.castAdd _) h))
          | right s₂ =>
            simp only [copyTag, Fin.addCases_left, Fin.addCases_right] at htag_ne
            cases s₂ using Fin.addCases with
            | left _ => simp at htag_ne
            | right y₂ => cases y₂ using Fin.addCases <;> simp at htag_ne
        | right s₁ =>
          cases idx₂ using Fin.addCases with
          | left g₂ =>
            simp only [copyTag, Fin.addCases_left, Fin.addCases_right] at htag_ne
            cases s₁ using Fin.addCases with
            | left _ => simp at htag_ne
            | right y₁ => cases y₁ using Fin.addCases <;> simp at htag_ne
          | right s₂ =>
            have hsne : s₁ ≠ s₂ := fun h ↦ hne (congrArg (Fin.natAdd _) h)
            cases s₁ using Fin.addCases with
            | left i₁ =>
              cases s₂ using Fin.addCases with
              | left j₁ =>
                simpa only [allCopies, Fin.addCases_right, Fin.addCases_left] using
                  liftSubgraph_disjoint_of_disjoint H htop v₁
                    (hdisj₁ (fun h ↦ hsne (congrArg (Fin.castAdd _) h)))
              | right y₂ =>
                simp only [copyTag, Fin.addCases_right, Fin.addCases_left] at htag_ne
                cases y₂ using Fin.addCases <;> simp at htag_ne
            | right y₁ =>
              cases s₂ using Fin.addCases with
              | left j₁ =>
                simp only [copyTag, Fin.addCases_right, Fin.addCases_left] at htag_ne
                cases y₁ using Fin.addCases <;> simp at htag_ne
              | right y₂ =>
                have hyne : y₁ ≠ y₂ := fun h ↦ hsne (congrArg (Fin.natAdd _) h)
                cases y₁ using Fin.addCases with
                | left i₃ =>
                  cases y₂ using Fin.addCases with
                  | left j₃ =>
                    simpa only [allCopies, Fin.addCases_right, Fin.addCases_left] using
                      liftSubgraph_disjoint_of_disjoint H htop v₃
                        (hdisj₃ (fun h ↦ hyne (congrArg (Fin.castAdd _) h)))
                  | right jW =>
                    simp [copyTag, Fin.addCases_right, Fin.addCases_left] at htag_ne
                | right iW =>
                  cases y₂ using Fin.addCases with
                  | left j₃ =>
                    simp [copyTag, Fin.addCases_right, Fin.addCases_left] at htag_ne
                  | right jW =>
                    simpa only [allCopies, Fin.addCases_right] using
                      liftSubgraph_disjoint_of_disjoint H htop embW
                        (hdisjW (fun h ↦ hyne (congrArg (Fin.natAdd _) h)))⟩, ?_⟩
    rw [congrArg Nat.cast (H.edgeCount_eq_choose_two_of_graph_eq_top htop)]
    rw [congrArg Nat.cast (H₁.edgeCount_eq_choose_two_of_graph_eq_top rfl)] at hb₁
    rw [congrArg Nat.cast (H₃.edgeCount_eq_choose_two_of_graph_eq_top rfl)] at hb₃
    rw [congrArg Nat.cast (HW.edgeCount_eq_choose_two_of_graph_eq_top rfl)] at hbW
    exact theta1_choose_bound hn hb₁ hb₃ hbW

/-- The family `P(Θ₁)` of plane `Θ₁`-graphs is geometric-packable. -/
theorem isGeometricPackable_planeDrawings_theta1 :
    IsGeometricPackable (planeDrawings theta1) 5 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnlog_tend :
      Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.logb 2 (n : ℝ) / ((n.choose 2 : ℕ) : ℝ))
        atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [Real.sqrt_zero] using
        (((Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_atTop_nhds_zero_nat).const_mul
          (8 / Real.log 2)))
      (eventually_atTop.mpr ⟨2, fun n hn ↦ div_nonneg
        (mul_nonneg (Nat.cast_nonneg n)
          (Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))))
        (Nat.cast_nonneg _)⟩)
      (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      conv_lhs => rw [← Real.sq_sqrt hn_pos.le]; rw [Real.log_pow]; norm_num
      linarith [Real.log_le_sub_one_of_pos hsq_pos]
    have hchoose_ge : (n : ℝ) ^ 2 / 4 ≤ ((n.choose 2 : ℕ) : ℝ) := by
      have hc : 2 * n.choose 2 = n * (n - 1) := by
        rw [Nat.choose_two_right]; exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
      have hreal : ((n * n : ℕ) : ℝ) ≤ ((4 * n.choose 2 : ℕ) : ℝ) := by
        exact_mod_cast (by zify [show 1 ≤ n by omega] at hc ⊢; nlinarith : n * n ≤ 4 * n.choose 2)
      push_cast at hreal; linarith
    have hdiv_le : (n : ℝ) * (2 * Real.sqrt (n : ℝ)) / ((n.choose 2 : ℕ) : ℝ) ≤
        8 * Real.sqrt ((1 : ℝ) / (n : ℝ)) := by
      refine ((div_le_div_of_nonneg_left (by positivity) (by positivity) hchoose_ge)).trans_eq ?_
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, ← Real.sq_sqrt hn_pos.le,
        Real.sqrt_sq hsq_pos.le]; field_simp [hsq_pos.ne']; ring
    rw [Real.logb, show (n : ℝ) * (Real.log (n : ℝ) / Real.log 2) / ((n.choose 2 : ℕ) : ℝ) =
      ((n : ℝ) * Real.log (n : ℝ) / ((n.choose 2 : ℕ) : ℝ)) / Real.log 2 by ring]
    exact ((div_le_div_of_nonneg_right (by gcongr) hlog2_pos.le).trans
      (div_le_div_of_nonneg_right hdiv_le hlog2_pos.le)).trans_eq
      (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]; exact mul_div_right_comm _ _ _)
  refine isGeometricPackable_of_uncovered_nat
    (fun _ hG' ↦ edgeCount_eq_five_of_mem_planeDrawings_theta1 hG') (by decide) ?_
    exists_theta1_packing_uncovered_le
  rw [show (0 : ℝ) = 2 * 0 + 0 by norm_num]
  exact ((hnlog_tend.const_mul 2).add ((tendsto_linear_div_choose_two 6).congr
    (fun n ↦ mul_div_assoc 6 (n : ℝ) ((n.choose 2 : ℕ) : ℝ)))).congr'
    (eventually_atTop.mpr ⟨0, fun n _ ↦ by dsimp [theta1RemBound]; ring⟩)

end PackableTheta1

end Papers.arxiv_2111_03933
