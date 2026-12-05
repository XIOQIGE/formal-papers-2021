module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Sanitt, John Talbot, "The density
   Tur\'an problem for hypergraphs", arXiv:2108.13709, https://arxiv.org/abs/2108.13709.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13709.AlgorithmA

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Critical Edge Density of Complete `k`-Uniform Hypergraphs (`arXiv:2108.13709`)

Exact partial `(k - 1)`-Dyck path enumeration and Theorem `complete:thm` bounding the critical
edge density `d_crit(K_{k+l}^{(k)})` for `1 ≤ l < k`, from Sections 1 and 4 of Adam Sanitt and
John Talbot, *"The density Turán problem for hypergraphs"* (`arXiv:2108.13709`).

## Main declarations

- `Papers.arxiv_2108_13709.complete_edges_nonempty`,
  `Papers.arxiv_2108_13709.complete_maxDegree`,
  `Papers.arxiv_2108_13709.complete_maxDegree_pos`: hyperedge nonemptiness and exact maximum
  degree `(k + l - 1).choose (k - 1)` of `K_{k+l}^{(k)}`.
- `Papers.arxiv_2108_13709.final_eq_of_complete_length`: uniqueness of final height `k - 1` and
  fall count `t` for partial `(k - 1)`-Dyck paths of length `t * k + (k - 1)` ending below
  `k + l`.
- `Papers.arxiv_2108_13709.card_genDyckFinset_complete_eq`: exact enumeration
  `|D_{k-1}(t * k + (k - 1), k - 1, k + l - 1, ·)| = (l + 1) ^ t` for `1 ≤ l < k`.
- `Papers.arxiv_2108_13709.complete_criticalEdgeDensity_bounds`: Theorem `complete:thm`,
  `1 - 1 / Δ(K_{k+l}^{(k)}) ≤ d_crit(K_{k+l}^{(k)}) ≤ 1 - 1 / ((l + 1) * Δ(K_{k+l}^{(k)}))`.

## Source correspondence

- `arxiv.tex`:
  - Section 1, Theorem `complete:thm` (lines 110–114): `complete_criticalEdgeDensity_bounds`.
  - Section 4, Proof of Theorem `complete:thm` (lines 401–403):
    `final_eq_of_complete_length`, `card_genDyckFinset_complete_eq`,
    `complete_criticalEdgeDensity_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_13709

open Finset Function Combinatorics TauCeti TauCeti.UniformHypergraph

/-! ### Edges and maximum degree of complete hypergraphs -/

section CompleteHypergraphStats

/-- The complete `k`-uniform hypergraph on `k + l` vertices has nonempty edge set. -/
theorem complete_edges_nonempty (k l : ℕ) :
    (TauCeti.UniformHypergraph.complete k (Fin (k + l))).edges.Nonempty := by
  have hk_le : k ≤ #(univ : Finset (Fin (k + l))) := by
    rw [card_univ, Fintype.card_fin]; omega
  obtain ⟨e, -, hcard⟩ := exists_subset_card_eq hk_le
  exact ⟨e, mem_edges_complete.mpr hcard⟩

private lemma complete_degree_eq {k l : ℕ} (hk : 1 ≤ k) (v : Fin (k + l)) :
    (TauCeti.UniformHypergraph.complete k (Fin (k + l))).degree v =
      (k + l - 1).choose (k - 1) := by
  rw [degree_def]
  have hbij : #((TauCeti.UniformHypergraph.complete k (Fin (k + l))).incEdges v) =
      #((univ.erase v).powersetCard (k - 1)) := by
    refine card_bij (fun e _ ↦ e.erase v) ?_ ?_ ?_
    · intro e he
      rcases mem_incEdges_iff.mp he with ⟨heE, hv⟩
      rw [mem_edges_complete] at heE
      exact mem_powersetCard.mpr ⟨fun x hx ↦ mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩,
        by rw [card_erase_of_mem hv, heE]⟩
    · intro e₁ he₁ e₂ he₂ hEq
      rw [← insert_erase (mem_incEdges_iff.mp he₁).2,
        ← insert_erase (mem_incEdges_iff.mp he₂).2, hEq]
    · intro B hB
      rcases mem_powersetCard.mp hB with ⟨hBsub, hBcard⟩
      have hvB : v ∉ B := fun hv ↦ (mem_erase.mp (hBsub hv)).1 rfl
      refine ⟨insert v B, mem_incEdges_iff.mpr ⟨mem_edges_complete.mpr ?_, mem_insert_self v B⟩,
        erase_insert hvB⟩
      rw [card_insert_of_notMem hvB, hBcard]; omega
  rw [hbij, card_powersetCard, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]

/-- For `1 ≤ k`, the maximum degree of `K_{k+l}^{(k)}` is `(k + l - 1).choose (k - 1)`. -/
theorem complete_maxDegree {k l : ℕ} (hk : 1 ≤ k) [Nonempty (Fin (k + l))] :
    (TauCeti.UniformHypergraph.complete k (Fin (k + l))).maxDegree =
      (k + l - 1).choose (k - 1) := by
  let H := TauCeti.UniformHypergraph.complete k (Fin (k + l))
  exact le_antisymm
    (H.maxDegree_le_of_forall_degree_le fun v ↦ (complete_degree_eq hk v).le)
    ((complete_degree_eq hk ⟨0, by omega⟩).symm.trans_le (H.degree_le_maxDegree ⟨0, by omega⟩))

/-- For `1 ≤ k`, the maximum degree of `K_{k+l}^{(k)}` is strictly positive. -/
theorem complete_maxDegree_pos {k l : ℕ} (hk : 1 ≤ k) [Nonempty (Fin (k + l))] :
    0 < (TauCeti.UniformHypergraph.complete k (Fin (k + l))).maxDegree := by
  rw [complete_maxDegree hk]; exact Nat.choose_pos (by omega)

end CompleteHypergraphStats

/-! ### Exact enumeration of partial `(k - 1)`-Dyck paths for `K_{k+l}^{(k)}` -/

section CompleteDyckEnumeration

/-- Any partial `(k - 1)`-Dyck path of length `t * k + (k - 1)` starting at `0` and ending at
`j < k + l` (with `1 ≤ l < k`) must end at `j = k - 1` and have exactly `t` fall steps. -/
theorem final_eq_of_complete_length {k l t j : ℕ} (hl : 1 ≤ l) (hlk : l < k) (hj : j < k + l)
    (p : GenDyckPath (k - 1) (t * k + (k - 1)) 0 j) : j = k - 1 ∧ p.fallCount = t := by
  have hk2 : 2 ≤ k := by omega
  have hbal := p.intCast_riseCount_sub_mul_fallCount
  have htot := p.riseCount_add_fallCount
  have hmul_eq : k * p.fallCount = (k - 1) * p.fallCount + p.fallCount := by
    calc k * p.fallCount = ((k - 1) + 1) * p.fallCount := by rw [Nat.sub_add_cancel (by omega)]
      _ = (k - 1) * p.fallCount + p.fallCount := by rw [add_mul, one_mul]
  have hmul : k * p.fallCount + j = t * k + (k - 1) := by
    rw [Nat.cast_zero, zero_add] at hbal; zify at htot hmul_eq ⊢; linarith
  have hfall : p.fallCount = t := by
    rcases lt_trichotomy p.fallCount t with hlt | heq | hgt
    · have : k * p.fallCount + k ≤ t * k :=
        (show k * p.fallCount + k = k * (p.fallCount + 1) by ring) ▸
          (Nat.mul_le_mul_left k hlt).trans_eq (Nat.mul_comm k t)
      omega
    · exact heq
    · have : t * k + k ≤ k * p.fallCount :=
        (show t * k + k = k * (t + 1) by ring) ▸ Nat.mul_le_mul_left k hgt
      omega
  rw [hfall, Nat.mul_comm k t] at hmul; exact ⟨by omega, hfall⟩

private lemma genDyckPath_height_add_le {m s j l : ℕ} (p : GenDyckPath m s j l) (u r : ℕ) :
    p.height (u + r) ≤ p.height u + r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show u + (r + 1) = (u + r) + 1 by omega]
    by_cases hur : u + r < s
    · cases hs : p.steps ⟨u + r, hur⟩
      · rw [p.height_succ_rise hur hs]; omega
      · rw [p.height_succ_fall hur hs]; omega
    · rw [p.height_eq_of_le (by omega)] at ih; rw [p.height_eq_of_le (by omega)]; omega

private lemma height_add_eq_of_forall_rise {m s j l : ℕ} (p : GenDyckPath m s j l)
    (u r : ℕ) (hur : u + r ≤ s)
    (hrise : ∀ i < r, (h : u + i < s) → p.steps ⟨u + i, h⟩ = .rise) :
    p.height (u + r) = p.height u + r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hur' : u + r < s := by omega
    rw [← Nat.add_assoc, p.height_succ_rise hur' (hrise r (Nat.lt_succ_self r) hur'),
      ih (by omega) fun i hi ↦ hrise i (Nat.lt_succ_of_lt hi), Nat.add_assoc]

private lemma steps_lt_eq_rise {m s l : ℕ} (p : GenDyckPath m s 0 l)
    {i : Fin s} (hi : i.1 < m) : p.steps i = .rise := by
  have hht : p.height i.1 ≤ i.1 := by simpa using genDyckPath_height_add_le p 0 i.1
  cases hs : p.steps i
  · rfl
  · exact absurd (p.le_height_of_step_fall i.isLt hs) (by omega)

private lemma height_prefix_eq_of_zero {m s l : ℕ} (p : GenDyckPath m s 0 l)
    (hms : m ≤ s) : p.height m = m := by
  simpa using height_add_eq_of_forall_rise p 0 m (by omega)
    fun i hi h ↦ steps_lt_eq_rise p (i := ⟨0 + i, h⟩) (by dsimp; omega)

private lemma isHeightBounded_cast {m s₁ s₂ j₁ j₂ l₁ l₂ h : ℕ}
    (hs : s₁ = s₂) (hj : j₁ = j₂) (hl : l₁ = l₂) {p : GenDyckPath m s₁ j₁ l₁}
    (hp : p.IsHeightBounded h) : (p.cast hs hj hl).IsHeightBounded h :=
  fun r hr ↦ (GenDyckPath.height_cast hs hj hl p r).symm ▸ hp r (hs ▸ hr)

private lemma isHeightBounded_singleFall {m j h : ℕ} (hm : m ≤ j) (hj : j ≤ h) :
    (GenDyckPath.singleFall m j hm).IsHeightBounded h := fun r _ ↦ by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simpa using hj
  · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
    rw [GenDyckPath.height_singleFall_succ]; omega

private lemma isHeightBounded_take {m s j l r h : ℕ} {p : GenDyckPath m s j l}
    (hp : p.IsHeightBounded h) (hr : r ≤ s) : (p.take r hr).IsHeightBounded h :=
  fun u hu ↦ (GenDyckPath.height_take p r hr hu).symm ▸ hp u (hu.trans hr)

private lemma isHeightBounded_drop {m s j l r h : ℕ} {p : GenDyckPath m s j l}
    (hp : p.IsHeightBounded h) (hr : r ≤ s) : (p.drop r hr).IsHeightBounded h :=
  fun u hu ↦ (GenDyckPath.height_drop p r hr u).symm ▸ hp (r + u) (by omega)

private lemma steps_append_of_lt {m s₁ s₂ j k l : ℕ} (p : GenDyckPath m s₁ j k)
    (q : GenDyckPath m s₂ k l) {i : Fin (s₁ + s₂)} (hi : i.1 < s₁) :
    (p.append q).steps i = p.steps ⟨i.1, hi⟩ :=
  calc (p.append q).steps i
      = (p.append q).steps (Fin.castAdd s₂ ⟨i.1, hi⟩) := congrArg _ (Fin.ext rfl)
    _ = p.steps ⟨i.1, hi⟩ := GenDyckPath.steps_append_castAdd p q _

private lemma steps_append_of_le {m s₁ s₂ j k l : ℕ} (p : GenDyckPath m s₁ j k)
    (q : GenDyckPath m s₂ k l) {i : Fin (s₁ + s₂)} (hi : s₁ ≤ i.1) :
    (p.append q).steps i = q.steps ⟨i.1 - s₁, by omega⟩ :=
  calc (p.append q).steps i
      = (p.append q).steps (Fin.natAdd s₁ ⟨i.1 - s₁, by omega⟩) :=
        congrArg _ (Fin.ext (by simp; omega))
    _ = q.steps ⟨i.1 - s₁, by omega⟩ := GenDyckPath.steps_append_natAdd p q _

private lemma complete_step_decomp {k l t : ℕ} (hl : 1 ≤ l) (hlk : l < k)
    (p : GenDyckPath (k - 1) ((t + 1) * k + (k - 1)) 0 (k - 1))
    (hp : p.IsHeightBounded (k + l - 1)) :
    ∃ a : Fin (l + 1),
      (∀ u : Fin (l + 1), u < a →
        (h : (k - 1) + u.1 < (t + 1) * k + (k - 1)) → p.steps ⟨(k - 1) + u.1, h⟩ = .rise) ∧
      (∃ h : (k - 1) + a.1 < (t + 1) * k + (k - 1), p.steps ⟨(k - 1) + a.1, h⟩ = .fall) ∧
      (∀ i : Fin ((t + 1) * k + (k - 1)),
        (k - 1) + a.1 + 1 ≤ i.1 → i.1 < 2 * k - 1 → p.steps i = .rise) ∧
      p.height (2 * k - 1) = k - 1 := by
  have hk2 : 2 ≤ k := by omega
  have htk : k ≤ (t + 1) * k := Nat.le_mul_of_pos_left k (Nat.succ_pos t)
  have hht_k : p.height (k - 1) = k - 1 := height_prefix_eq_of_zero p (by omega)
  let Sfall : Finset (Fin (l + 1)) := univ.filter fun u ↦
    p.steps ⟨(k - 1) + u.1, by have := u.isLt; omega⟩ = .fall
  have hSfall_ne : Sfall.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hempty
    have hbig := height_add_eq_of_forall_rise p (k - 1) (l + 1) (by omega) fun i hi h ↦ by
      have hnot := hempty ⟨i, hi⟩; rw [mem_filter] at hnot
      cases hs : p.steps ⟨(k - 1) + i, h⟩
      · rfl
      · exact absurd ⟨mem_univ _, hs⟩ hnot
    have hbd := hp ((k - 1) + (l + 1)) (by omega); rw [hbig, hht_k] at hbd; omega
  let a := Sfall.min' hSfall_ne
  have ha_mem := mem_filter.mp (min'_mem Sfall hSfall_ne)
  have hrise_lt : ∀ i < a.1, (h : (k - 1) + i < (t + 1) * k + (k - 1)) →
      p.steps ⟨(k - 1) + i, h⟩ = .rise := fun i hi h ↦ by
    have hnot : (⟨i, lt_trans hi a.isLt⟩ : Fin (l + 1)) ∉ Sfall := fun hm ↦
      absurd (min'_le Sfall _ hm) (not_le_of_gt (show (⟨i, _⟩ : Fin (l + 1)) < a from hi))
    rw [mem_filter] at hnot
    cases hs : p.steps ⟨(k - 1) + i, h⟩
    · rfl
    · exact absurd ⟨mem_univ _, hs⟩ hnot
  have hht_a : p.height ((k - 1) + a.1) = (k - 1) + a.1 := by
    rw [height_add_eq_of_forall_rise p (k - 1) a.1 (by have := a.isLt; omega) hrise_lt, hht_k]
  have ha_lt : (k - 1) + a.1 < (t + 1) * k + (k - 1) := by have := a.isLt; omega
  have hht_after : p.height ((k - 1) + a.1 + 1) = a.1 := by
    rw [p.height_succ_fall ha_lt ha_mem.2, hht_a]; omega
  have hrise_after : ∀ r < (k - 1) - a.1,
      (h : (k - 1) + a.1 + 1 + r < (t + 1) * k + (k - 1)) →
      p.steps ⟨(k - 1) + a.1 + 1 + r, h⟩ = .rise := fun r hr h ↦ by
    have hle := genDyckPath_height_add_le p ((k - 1) + a.1 + 1) r; rw [hht_after] at hle
    cases hs : p.steps ⟨(k - 1) + a.1 + 1 + r, h⟩
    · rfl
    · have hfall := p.le_height_of_step_fall h hs; have := a.isLt; omega
  have hht_2k : p.height (2 * k - 1) = k - 1 := by
    have ha_k : a.1 ≤ k - 1 := by have := a.isLt; omega
    rw [show 2 * k - 1 = ((k - 1) + a.1 + 1) + ((k - 1) - a.1) by omega,
      height_add_eq_of_forall_rise p ((k - 1) + a.1 + 1) ((k - 1) - a.1)
        (by omega) hrise_after, hht_after]
    omega
  refine ⟨a, fun u hu h ↦ hrise_lt u.1 hu h, ⟨ha_lt, ha_mem.2⟩, fun i hi1 hi2 ↦ ?_, hht_2k⟩
  have hEq : i = ⟨(k - 1) + a.1 + 1 + (i.1 - ((k - 1) + a.1 + 1)), by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hEq]; exact hrise_after _ (by omega) (by omega)

private abbrev CompleteUpper (k l t : ℕ) :=
  { p : GenDyckPath (k - 1) ((t + 1) * k + (k - 1)) 0 (k - 1) //
    p ∈ genDyckFinset (k - 1) ((t + 1) * k + (k - 1)) 0 (k - 1) (some (k + l - 1)) none }

private abbrev CompleteLower (k l t : ℕ) :=
  { q : GenDyckPath (k - 1) (t * k + (k - 1)) 0 (k - 1) //
    q ∈ genDyckFinset (k - 1) (t * k + (k - 1)) 0 (k - 1) (some (k + l - 1)) none }

private noncomputable def completeFirstFall {k l t : ℕ} (hl : 1 ≤ l) (hlk : l < k)
    (x : CompleteUpper k l t) : Fin (l + 1) :=
  (complete_step_decomp hl hlk x.1 ((mem_genDyckFinset_iff.mp x.2).1 _ rfl)).choose

private noncomputable def completeSplitToFun {k l t : ℕ} (hl : 1 ≤ l) (hlk : l < k)
    (x : CompleteUpper k l t) : Fin (l + 1) × CompleteLower k l t :=
  let hp_bd : x.1.IsHeightBounded (k + l - 1) := (mem_genDyckFinset_iff.mp x.2).1 _ rfl
  let hdec := (complete_step_decomp hl hlk x.1 hp_bd).choose_spec
  let hk2 : 2 ≤ k := by omega
  let htk : k ≤ (t + 1) * k := Nat.le_mul_of_pos_left k (Nat.succ_pos t)
  let hlen : 2 * k - 1 ≤ (t + 1) * k + (k - 1) := by omega
  let q_raw := (GenDyckPath.repeatRise (k - 1) 0 (k - 1)).append
    ((x.1.drop (2 * k - 1) hlen).cast rfl (by rw [hdec.2.2.2, zero_add]) rfl)
  let q := q_raw.cast (by have : (t + 1) * k = t * k + k := Nat.succ_mul t k; omega) rfl (by simp)
  let hq_bd : q.IsHeightBounded (k + l - 1) := isHeightBounded_cast _ _ _ <|
    (GenDyckPath.isHeightBounded_repeatRise.mpr (by omega)).append
      (isHeightBounded_cast _ _ _ (isHeightBounded_drop hp_bd hlen))
  (completeFirstFall hl hlk x, ⟨q, mem_genDyckFinset_iff.mpr
    ⟨fun _ hh ↦ Option.some.inj hh ▸ hq_bd, fun _ hd ↦ by cases hd⟩⟩)

private noncomputable def completeSplitInvFun {k l t : ℕ} (hl : 1 ≤ l) (hlk : l < k)
    (y : Fin (l + 1) × CompleteLower k l t) : CompleteUpper k l t :=
  let a := y.1; let q := y.2.1
  let hq_bd : q.IsHeightBounded (k + l - 1) := (mem_genDyckFinset_iff.mp y.2.2).1 _ rfl
  let hk2 : 2 ≤ k := by omega
  let ha_le : a.1 ≤ l := Nat.lt_succ_iff.mp a.isLt
  let hk_q : k - 1 ≤ t * k + (k - 1) := Nat.le_add_left _ _
  let hq_ht : q.height (k - 1) = k - 1 := height_prefix_eq_of_zero q hk_q
  let p₁ := (q.take (k - 1) hk_q).cast rfl rfl hq_ht
  let p₂ := GenDyckPath.repeatRise (k - 1) (k - 1) a.1
  let p₃ := (GenDyckPath.singleFall (k - 1) ((k - 1) + a.1) (Nat.le_add_right _ _)).cast
    rfl rfl (Nat.add_sub_cancel_left _ _)
  let p₄ := (GenDyckPath.repeatRise (k - 1) a.1 ((k - 1) - a.1)).cast rfl rfl (by omega)
  let p₅ := (q.drop (k - 1) hk_q).cast rfl hq_ht rfl
  let p := (((p₁.append p₂).append (p₃.append p₄)).append p₅).cast (by
    have hmul : (t + 1) * k = t * k + k := Nat.succ_mul t k
    have hsub : t * k + (k - 1) - (k - 1) = t * k := Nat.add_sub_cancel _ _
    omega) rfl rfl
  let hp_bd : p.IsHeightBounded (k + l - 1) := isHeightBounded_cast _ _ _ <|
    (((isHeightBounded_cast _ _ _ (isHeightBounded_take hq_bd hk_q)).append
      (GenDyckPath.isHeightBounded_repeatRise.mpr (by omega))).append
      ((isHeightBounded_cast _ _ _
        (isHeightBounded_singleFall (Nat.le_add_right _ _) (by omega))).append
      (isHeightBounded_cast _ _ _ (GenDyckPath.isHeightBounded_repeatRise.mpr (by omega))))).append
      (isHeightBounded_cast _ _ _ (isHeightBounded_drop hq_bd hk_q))
  ⟨p, mem_genDyckFinset_iff.mpr ⟨fun _ hh ↦ Option.some.inj hh ▸ hp_bd, fun _ hd ↦ by cases hd⟩⟩

private lemma steps_completeSplitInvFun {k l t : ℕ} (hl : 1 ≤ l) (hlk : l < k)
    (y : Fin (l + 1) × CompleteLower k l t) (i : Fin ((t + 1) * k + (k - 1))) :
    (completeSplitInvFun hl hlk y).1.steps i =
      if h1 : i.1 < k - 1 then y.2.1.steps ⟨i.1, by omega⟩
      else if i.1 < (k - 1) + y.1.1 then .rise
      else if i.1 = (k - 1) + y.1.1 then .fall
      else if i.1 < 2 * k - 1 then .rise
      else y.2.1.steps ⟨i.1 - k, by
        have hmul : (t + 1) * k = t * k + k := Nat.succ_mul t k; omega⟩ := by
  have hk2 : 2 ≤ k := by omega
  have ha_le : y.1.1 ≤ l := Nat.lt_succ_iff.mp y.1.isLt
  have h1s : (k - 1) + y.1.1 + (1 + ((k - 1) - y.1.1)) = 2 * k - 1 := by omega
  dsimp only [completeSplitInvFun]; rw [GenDyckPath.steps_cast]
  by_cases h5 : i.1 < (k - 1) + y.1.1 + (1 + ((k - 1) - y.1.1))
  · rw [steps_append_of_lt _ _ h5]
    by_cases h2 : i.1 < (k - 1) + y.1.1
    · rw [steps_append_of_lt _ _ h2]
      by_cases h1 : i.1 < k - 1
      · rw [steps_append_of_lt _ _ h1, GenDyckPath.steps_cast, GenDyckPath.steps_take]
        simp only [h1, ↓reduceDIte]; rfl
      · rw [steps_append_of_le _ _ (Nat.le_of_not_lt h1), GenDyckPath.steps_repeatRise]
        split_ifs; rfl
    · rw [steps_append_of_le _ _ (Nat.le_of_not_lt h2)]
      by_cases h3 : i.1 - ((k - 1) + y.1.1) < 1
      · rw [steps_append_of_lt _ _ h3, GenDyckPath.steps_cast, GenDyckPath.steps_singleFall]
        split_ifs <;> first | rfl | omega
      · rw [steps_append_of_le _ _ (Nat.le_of_not_lt h3), GenDyckPath.steps_cast,
          GenDyckPath.steps_repeatRise]
        split_ifs <;> first | rfl | omega
  · rw [steps_append_of_le _ _ (Nat.le_of_not_lt h5), GenDyckPath.steps_cast,
      GenDyckPath.steps_drop]
    split_ifs <;> first | (congr 1; ext; dsimp; omega) | omega

private lemma steps_completeSplitToFun_snd {k l t : ℕ} (hl : 1 ≤ l) (hlk : l < k)
    (x : CompleteUpper k l t) (j : Fin (t * k + (k - 1))) :
    (completeSplitToFun hl hlk x).2.1.steps j =
      if j.1 < k - 1 then .rise
      else x.1.steps ⟨j.1 + k, by
        have hmul : (t + 1) * k = t * k + k := Nat.succ_mul t k; omega⟩ := by
  have hk2 : 2 ≤ k := by omega
  dsimp only [completeSplitToFun]; rw [GenDyckPath.steps_cast]
  by_cases hj : j.1 < k - 1
  · rw [steps_append_of_lt _ _ hj, GenDyckPath.steps_repeatRise,
      ite_eq_left_iff.mpr fun h ↦ absurd hj h]
  · rw [steps_append_of_le _ _ (Nat.le_of_not_lt hj), GenDyckPath.steps_cast,
      GenDyckPath.steps_drop, ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    congr 1; ext; dsimp; omega

private noncomputable def completeSplitEquiv {k l t : ℕ} (hl : 1 ≤ l) (hlk : l < k) :
    CompleteUpper k l t ≃ Fin (l + 1) × CompleteLower k l t where
  toFun := completeSplitToFun hl hlk
  invFun := completeSplitInvFun hl hlk
  left_inv x := Subtype.ext <| GenDyckPath.ext <| funext fun i ↦ by
    have hp_bd : x.1.IsHeightBounded (k + l - 1) := (mem_genDyckFinset_iff.mp x.2).1 _ rfl
    set a := completeFirstFall hl hlk x
    have hfa : a = (complete_step_decomp hl hlk x.1 hp_bd).choose := rfl
    have hdec := (complete_step_decomp hl hlk x.1 hp_bd).choose_spec; rw [← hfa] at hdec
    have ha_eq : (completeSplitToFun hl hlk x).1 = a := rfl
    have hk2 : 2 ≤ k := by omega
    have ha_le : a.1 ≤ l := Nat.lt_succ_iff.mp a.isLt
    have htk : k ≤ (t + 1) * k := Nat.le_mul_of_pos_left k (Nat.succ_pos t)
    rw [steps_completeSplitInvFun hl hlk, ha_eq]
    split_ifs with h1 h2 h3 h4
    · rw [steps_completeSplitToFun_snd hl hlk, ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
      exact (steps_lt_eq_rise x.1 h1).symm
    · let u : Fin (l + 1) := ⟨i.1 - (k - 1), by omega⟩
      have hu_lt : (k - 1) + u.1 < (t + 1) * k + (k - 1) := by dsimp [u]; omega
      rw [← show (⟨(k - 1) + u.1, hu_lt⟩ : Fin _) = i from Fin.ext (by dsimp [u]; omega)]
      exact (hdec.1 u (by change i.1 - (k - 1) < a.1; omega) hu_lt).symm
    · obtain ⟨ha_lt, hfall⟩ := hdec.2.1
      rw [← show (⟨(k - 1) + a.1, ha_lt⟩ : Fin _) = i from Fin.ext (by dsimp; omega)]
      exact hfall.symm
    · exact (hdec.2.2.1 i (by omega) h4).symm
    · rw [steps_completeSplitToFun_snd hl hlk,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp; omega)]
      congr 1; ext; dsimp; omega
  right_inv y := by
    refine Prod.ext ?_ (Subtype.ext <| GenDyckPath.ext <| funext fun j ↦ ?_)
    · let p := completeSplitInvFun hl hlk y
      set a' := completeFirstFall hl hlk p
      have ha'_def : a' = (complete_step_decomp hl hlk p.1
        ((mem_genDyckFinset_iff.mp p.2).1 _ rfl)).choose := rfl
      have hdec := (complete_step_decomp hl hlk p.1
        ((mem_genDyckFinset_iff.mp p.2).1 _ rfl)).choose_spec
      rw [← ha'_def] at hdec
      have hk2 : 2 ≤ k := by omega
      have ha_le : y.1.1 ≤ l := Nat.lt_succ_iff.mp y.1.isLt
      have ha'_le : a'.1 ≤ l := Nat.lt_succ_iff.mp a'.isLt
      have htk : k ≤ (t + 1) * k := Nat.le_mul_of_pos_left k (Nat.succ_pos t)
      have hnot_lt : ¬ a' < y.1 := fun hlt ↦ by
        obtain ⟨ha'_lt, hfall⟩ := hdec.2.1
        change p.1.steps ⟨(k - 1) + a'.1, ha'_lt⟩ = .fall at hfall
        rw [steps_completeSplitInvFun hl hlk,
          dite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp; omega),
          ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp; exact Nat.add_lt_add_left hlt _) h]
          at hfall
        cases hfall
      have hnot_gt : ¬ y.1 < a' := fun hlt ↦ by
        have hy_lt : (k - 1) + y.1.1 < (t + 1) * k + (k - 1) := by omega
        have hrise := hdec.1 y.1 hlt hy_lt
        change p.1.steps ⟨(k - 1) + y.1.1, hy_lt⟩ = .rise at hrise
        rw [steps_completeSplitInvFun hl hlk,
          dite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp; omega),
          ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp; omega),
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hrise
        cases hrise
      exact Fin.ext (le_antisymm (Nat.le_of_not_lt hnot_gt) (Nat.le_of_not_lt hnot_lt))
    · rw [steps_completeSplitToFun_snd hl hlk]
      split_ifs with hj
      · exact (steps_lt_eq_rise y.2.1 hj).symm
      · rw [steps_completeSplitInvFun hl hlk]
        have hk2 : 2 ≤ k := by omega
        have ha_le : y.1.1 ≤ l := Nat.lt_succ_iff.mp y.1.isLt
        have hmul : (t + 1) * k = t * k + k := Nat.succ_mul t k
        rw [dite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp; omega),
          ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp; omega),
          ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp; omega),
          ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp; omega)]
        congr 1; ext; dsimp; omega

/-- Exact count of height-bounded partial `(k - 1)`-Dyck paths for `K_{k+l}^{(k)}` (`1 ≤ l < k`):
`|D_{k-1}(t * k + (k - 1), k - 1, k + l - 1, ·)| = (l + 1) ^ t`. -/
theorem card_genDyckFinset_complete_eq {k l : ℕ} (hl : 1 ≤ l) (hlk : l < k) :
    ∀ t : ℕ, (genDyckFinset (k - 1) (t * k + (k - 1)) 0 (k - 1) (some (k + l - 1)) none).card =
      (l + 1) ^ t
  | 0 => by
    let p₀ : GenDyckPath (k - 1) (0 * k + (k - 1)) 0 (k - 1) :=
      (GenDyckPath.repeatRise (k - 1) 0 (k - 1)).cast (by simp) rfl (by simp)
    have hp₀_mem : p₀ ∈ genDyckFinset (k - 1) (0 * k + (k - 1)) 0 (k - 1)
        (some (k + l - 1)) none :=
      mem_genDyckFinset_iff.mpr ⟨fun _ hh ↦ Option.some.inj hh ▸
        isHeightBounded_cast _ _ _ (GenDyckPath.isHeightBounded_repeatRise.mpr (by omega)),
        fun _ hd ↦ by cases hd⟩
    have heq : genDyckFinset (k - 1) (0 * k + (k - 1)) 0 (k - 1) (some (k + l - 1)) none =
        {p₀} := ext fun p ↦ ⟨fun _ ↦ mem_singleton.mpr <| GenDyckPath.ext <| funext fun i ↦ by
      have hfc := (final_eq_of_complete_length hl hlk (by omega) p).2
      rw [GenDyckPath.fallCount_def, card_eq_zero, eq_empty_iff_forall_notMem] at hfc
      cases hs : p.steps i
      · simp [p₀]
      · exact absurd (mem_filter.mpr ⟨mem_univ i, hs⟩) (hfc i),
      fun hp ↦ mem_singleton.mp hp ▸ hp₀_mem⟩
    rw [heq, card_singleton, pow_zero]
  | t + 1 => by
    have ih := card_genDyckFinset_complete_eq hl hlk t
    have hcard := Fintype.card_congr (completeSplitEquiv (t := t) hl hlk)
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at hcard
    rw [hcard, ih, mul_comm, pow_succ]

end CompleteDyckEnumeration

/-! ### Theorem `complete:thm`: critical edge density bounds for `K_{k+l}^{(k)}` -/

section CompleteTheorem

/-- **Theorem (`complete:thm`)**: for `1 ≤ l < k`, the complete `k`-uniform hypergraph of order
`k + l` satisfies `1 - 1 / Δ ≤ d_crit(K_{k+l}^{(k)}) ≤ 1 - 1 / ((l + 1) * Δ)`. -/
theorem complete_criticalEdgeDensity_bounds {k l : ℕ} (hl : 1 ≤ l) (hlk : l < k) :
    let _ : Nonempty (Fin (k + l)) := ⟨⟨0, by omega⟩⟩
    let H := TauCeti.UniformHypergraph.complete k (Fin (k + l))
    1 - 1 / (H.maxDegree : ℝ) ≤ criticalEdgeDensity H ∧
      criticalEdgeDensity H ≤ 1 - 1 / (((l : ℝ) + 1) * (H.maxDegree : ℝ)) := by
  let _ : Nonempty (Fin (k + l)) := ⟨⟨0, by omega⟩⟩
  let H := TauCeti.UniformHypergraph.complete k (Fin (k + l))
  have hk2 : 2 ≤ k := by omega
  have hΔ_ge : 1 ≤ H.maxDegree := complete_maxDegree_pos (by omega)
  refine ⟨criticalEdgeDensity_ge_one_sub_inv_maxDegree H (by omega)
    (complete_edges_nonempty k l), ?_⟩
  have hden_pos : (0 : ℝ) < ((l : ℝ) + 1) * (H.maxDegree : ℝ) := by positivity
  have hden_ge : (1 : ℝ) ≤ ((l : ℝ) + 1) * (H.maxDegree : ℝ) := by
    have h1 : (1 : ℝ) ≤ (l : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ l + 1)
    have h2 : (1 : ℝ) ≤ (H.maxDegree : ℝ) := by exact_mod_cast hΔ_ge
    nlinarith
  rw [criticalEdgeDensity_def]
  set S := { d : ℝ | ∃ (a : Fin (k + l) → ℕ), (∀ v, 0 < a v) ∧
    ∃ G : UniformHypergraph k (Σ v, Fin (a v)), IsBlowUp H (fun v ↦ Fin (a v)) G ∧
      ¬ HasTransversal H (fun v ↦ Fin (a v)) G ∧ d = blowUpDensity H (fun v ↦ Fin (a v)) G }
  by_cases hS : S.Nonempty; swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]
    exact sub_nonneg.mpr (div_le_one_of_le₀ hden_ge hden_pos.le)
  refine csSup_le hS ?_; rintro _ ⟨a, ha, G₀, hG₀, hfree₀, rfl⟩
  have : ∀ v, Nonempty (Fin (a v)) := fun v ↦ ⟨⟨0, ha v⟩⟩
  obtain ⟨hn, G, hG, hfree, -, hdens⟩ :=
    exists_equitable_blowup_same_density H (fun v ↦ Fin (a v)) G₀ hG₀ hfree₀
  let n := ∏ v : Fin (k + l), Fintype.card (Fin (a v))
  rw [← hdens]; set d := blowUpDensity H (fun _ ↦ Fin n) G
  have hd_nn : 0 ≤ 1 - d := sub_nonneg.mpr (blowUpDensity_le_one hG)
  by_contra hgt; rw [not_le] at hgt
  set q : ℝ := ((l : ℝ) + 1) * (H.maxDegree : ℝ) * (1 - d)
  have hq_nn : 0 ≤ q := mul_nonneg hden_pos.le hd_nn
  have hq_lt : q < 1 :=
    (mul_lt_mul_of_pos_left (by linarith : 1 - d < 1 / (((l : ℝ) + 1) * (H.maxDegree : ℝ)))
      hden_pos).trans_eq (mul_div_cancel₀ 1 hden_pos.ne')
  set C : ℝ := (n + 1 : ℝ) ^ (k + l)
  have hC_pos : 0 < C := by positivity
  have hbound : ∀ t : ℕ, 1 ≤ C * q ^ t := fun t ↦ by
    let s := t * k + (k - 1)
    have hcnt := algA_counting_ineq H hk2 hn G hG hfree s; rw [Fintype.card_fin] at hcnt
    let term : ℕ → ℝ := fun j ↦
      ((genDyckFinset (k - 1) s 0 j (some (k + l - 1)) (some (maxDisjointDegree H))).card : ℝ) *
        ((H.maxDegree : ℝ) * (1 - d) * (n : ℝ) ^ k) ^ ((s - j) / k)
    have hsum : ∑ j ∈ range (k + l), term j = term (k - 1) := by
      refine sum_eq_single (k - 1) (fun j hj hne ↦ ?_) fun hnot ↦
        absurd (mem_range.mpr (by omega)) hnot
      have hempty : genDyckFinset (k - 1) s 0 j (some (k + l - 1))
          (some (maxDisjointDegree H)) = ∅ := eq_empty_iff_forall_notMem.mpr fun p _ ↦
        hne (final_eq_of_complete_length hl hlk (mem_range.mp hj) p).1
      simp [term, hempty]
    have hdyck : ((genDyckFinset (k - 1) s 0 (k - 1) (some (k + l - 1))
        (some (maxDisjointDegree H))).card : ℝ) ≤ ((l : ℝ) + 1) ^ t := by
      have hsub : (genDyckFinset (k - 1) s 0 (k - 1) (some (k + l - 1))
            (some (maxDisjointDegree H))).card ≤
          (genDyckFinset (k - 1) s 0 (k - 1) (some (k + l - 1)) none).card :=
        card_le_card fun p hp ↦ mem_genDyckFinset_iff.mpr
          ⟨(mem_genDyckFinset_iff.mp hp).1, fun _ hd ↦ by cases hd⟩
      exact_mod_cast hsub.trans_eq (card_genDyckFinset_complete_eq hl hlk t)
    have hs_div : (s - (k - 1)) / k = t := by
      dsimp only [s]; rw [Nat.add_sub_cancel]; exact Nat.mul_div_left t (by omega)
    have hterm_le : term (k - 1) ≤ q ^ t * (n : ℝ) ^ (t * k) := by
      dsimp only [term]; rw [hs_div]
      refine (mul_le_mul_of_nonneg_right hdyck (by positivity)).trans_eq ?_
      rw [← mul_pow, show ((l : ℝ) + 1) * ((H.maxDegree : ℝ) * (1 - d) * (n : ℝ) ^ k) =
        q * (n : ℝ) ^ k by dsimp [q]; ring, mul_pow, ← pow_mul, mul_comm k t]
    have hpow_le : (n : ℝ) ^ (t * k) ≤ (n : ℝ) ^ s := by
      have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (k - 1) := one_le_pow₀ (by exact_mod_cast hn)
      calc (n : ℝ) ^ (t * k) = (n : ℝ) ^ (t * k) * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) ^ (t * k) * (n : ℝ) ^ (k - 1) := mul_le_mul_of_nonneg_left hpow1 (by positivity)
        _ = (n : ℝ) ^ s := by dsimp only [s]; rw [pow_add]
    have hfinal : (n : ℝ) ^ (t * k) ≤ C * q ^ t * (n : ℝ) ^ (t * k) := by
      calc (n : ℝ) ^ (t * k) ≤ (n : ℝ) ^ s := hpow_le
        _ ≤ C * ∑ j ∈ range (k + l), term j := hcnt
        _ = C * term (k - 1) := by rw [hsum]
        _ ≤ C * (q ^ t * (n : ℝ) ^ (t * k)) := mul_le_mul_of_nonneg_left hterm_le hC_pos.le
        _ = C * q ^ t * (n : ℝ) ^ (t * k) := by ring
    exact le_of_mul_le_mul_right (by simpa using hfinal) (by positivity)
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (div_pos one_pos hC_pos) hq_lt
  linarith [hbound t, (mul_lt_mul_of_pos_left ht hC_pos).trans_eq (mul_div_cancel₀ 1 hC_pos.ne')]

end CompleteTheorem

end Papers.arxiv_2108_13709
