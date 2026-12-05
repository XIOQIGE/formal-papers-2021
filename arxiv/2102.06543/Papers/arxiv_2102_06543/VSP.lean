module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Simard, Clémence Magnien, Matthieu
   Latapy, "Computing Betweenness Centrality in Link Streams", arXiv:2102.06543,
   https://arxiv.org/abs/2102.06543, DOI: https://doi.org/10.7155/jgaa.00620. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06543.PathMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Shortest-Path Sliding-Set Decomposition and Open-Interval Volumes

This module formalizes Proposition 1 (`main.tex:193-200`), Lemma 1 (`lem:tower`,
`main.tex:293-309`), and the distance step recurrence for Section 3 (`sec:volumes`) of Frédéric
Simard, Clémence Magnien, and Matthieu Latapy, *"Computing Betweenness Centrality in Link
Streams"* (`arXiv:2102.06543`).

## Main definitions

* `LinkStream.vspTimes`: the sorted list of times `{i, j} ∪ (𝒯 ∩ [i, j])`.
* `LinkStream.spVolume`: the canonical volume `|SP((i, u), (j, w))|`.
* `LinkStream.spOpenSet`: the set `SP⁺((t, x), (t', w))` of shortest paths from `x` to `w` whose
  steps all lie strictly in `]t, t'[`.
* `LinkStream.openSpVolume`: the closed-form volume
  `(σ⁺_t(x, w) · (t' - t)^(d⁺_t(x, w)) / d⁺_t(x, w)!, d⁺_t(x, w))`.

## Main results

* `LinkStream.sp_isFiniteDisjointUnion_slidingSet` (Proposition 1): `SP((i, u), (j, v))` is a
  finite disjoint union of sliding sets.
* `LinkStream.spVolume_self_eq`: at equal times `i = j`, `|SP((i, u), (i, w))| = (σ_i(u, w), 0)`.
* `LinkStream.iterIntegral_replicate`: simplex iterated integral `(t' - t)^k / k!`.
* `LinkStream.volume_spOpen_eq` (Lemma 1, `lem:tower`): volume of `SP⁺((t, x), (t', w))` equals
  `openSpVolume L t t' x w`.
* `LinkStream.edist_step_eq_iInf`: exact distance recurrence across an event-free interval
  `[t, t']`.
-/

public section

open scoped ENNReal
open MeasureTheory

namespace Papers.arxiv_2102_06543

namespace LinkStream

variable {V : Type*} [Fintype V]

/-! ### Sorted event-time grid `{i, j} ∪ (𝒯 ∩ [i, j])` and Proposition 1 -/

/-- Sorted list of times `{i, j} ∪ (𝒯 ∩ [i, j])` used by Proposition 1 and Algorithm 1
(`main.tex:369`). -/
public noncomputable def vspTimes (L : LinkStream V) (i j : ℝ) : List ℝ :=
  let _ : DecidableRel (· ≤ · : ℝ → ℝ → Prop) := Classical.decRel _
  let _ : DecidableEq ℝ := Classical.decEq _
  (({i, j} : Finset ℝ) ∪ L.eventTimes.filter fun t ↦ i ≤ t ∧ t ≤ j).sort (· ≤ ·)

/-- Membership in `L.vspTimes i j`. -/
public theorem mem_vspTimes_iff (L : LinkStream V) (i j t : ℝ) :
    t ∈ L.vspTimes i j ↔ t = i ∨ t = j ∨ (t ∈ L.eventTimes ∧ i ≤ t ∧ t ≤ j) := by
  classical
  simp [vspTimes, Finset.mem_sort, Finset.mem_filter]

/-- `L.vspTimes i j` is strictly increasing. -/
public theorem vspTimes_pairwise_lt (L : LinkStream V) (i j : ℝ) :
    (L.vspTimes i j).Pairwise (· < ·) := by
  classical
  have hle := Finset.pairwise_sort
    (({i, j} : Finset ℝ) ∪ L.eventTimes.filter fun t ↦ i ≤ t ∧ t ≤ j) (· ≤ ·)
  have hnd := Finset.sort_nodup
    (({i, j} : Finset ℝ) ∪ L.eventTimes.filter fun t ↦ i ≤ t ∧ t ≤ j) (· ≤ ·)
  exact (hle.and hnd).imp fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2

/-- `L.vspTimes i j` is nonempty. -/
public theorem vspTimes_ne_nil (L : LinkStream V) (i j : ℝ) :
    L.vspTimes i j ≠ [] := by
  intro h
  have hi : i ∈ L.vspTimes i j := (L.mem_vspTimes_iff i j i).mpr (Or.inl rfl)
  simp [h] at hi

/-- When `i ≤ j`, every time in `L.vspTimes i j` lies in `[i, j]`. -/
public theorem vspTimes_mem_Icc (L : LinkStream V) {i j : ℝ} (hij : i ≤ j)
    {t : ℝ} (ht : t ∈ L.vspTimes i j) : i ≤ t ∧ t ≤ j := by
  rcases (L.mem_vspTimes_iff i j t).mp ht with rfl | rfl | ⟨_, h1, h2⟩
  · exact ⟨le_rfl, hij⟩
  · exact ⟨hij, le_rfl⟩
  · exact ⟨h1, h2⟩

/-- When `i ≤ j`, the head of `L.vspTimes i j` is `i`. -/
public theorem vspTimes_head (L : LinkStream V) {i j : ℝ} (hij : i ≤ j) :
    (L.vspTimes i j).head (L.vspTimes_ne_nil i j) = i := by
  have hpw := L.vspTimes_pairwise_lt i j
  have hhd_mem : (L.vspTimes i j).head (L.vspTimes_ne_nil i j) ∈ L.vspTimes i j :=
    List.head_mem _
  have hi_mem : i ∈ L.vspTimes i j := (L.mem_vspTimes_iff i j i).mpr (Or.inl rfl)
  have h1 : i ≤ (L.vspTimes i j).head (L.vspTimes_ne_nil i j) :=
    (L.vspTimes_mem_Icc hij hhd_mem).1
  rw [List.head_eq_getElem_zero] at h1 ⊢
  rcases List.getElem_of_mem hi_mem with ⟨r, hr, hget⟩
  rcases Nat.eq_zero_or_pos r with rfl | hpos
  · exact hget
  · have := (List.pairwise_iff_getElem.mp hpw) 0 r
      (List.length_pos_of_ne_nil (L.vspTimes_ne_nil i j)) hr hpos
    linarith

/-- When `i ≤ j`, the last element of `L.vspTimes i j` is `j`. -/
public theorem vspTimes_getLast (L : LinkStream V) {i j : ℝ} (hij : i ≤ j) :
    (L.vspTimes i j).getLast (L.vspTimes_ne_nil i j) = j := by
  have hpw := L.vspTimes_pairwise_lt i j
  have hlst_mem : (L.vspTimes i j).getLast (L.vspTimes_ne_nil i j) ∈ L.vspTimes i j :=
    List.getLast_mem _
  have hj_mem : j ∈ L.vspTimes i j := (L.mem_vspTimes_iff i j j).mpr (Or.inr (Or.inl rfl))
  have h1 : (L.vspTimes i j).getLast (L.vspTimes_ne_nil i j) ≤ j :=
    (L.vspTimes_mem_Icc hij hlst_mem).2
  have hpos : 0 < (L.vspTimes i j).length := List.length_pos_of_ne_nil (L.vspTimes_ne_nil i j)
  rcases List.getElem_of_mem hj_mem with ⟨r, hr, hget⟩
  rw [List.getLast_eq_getElem] at h1 ⊢
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hr) with heq | hlt
  · simp only [← heq, hget]
  · have := (List.pairwise_iff_getElem.mp hpw) r ((L.vspTimes i j).length - 1) hr (by omega) hlt
    linarith

/-- No event time lies strictly between two consecutive entries of `L.vspTimes i j`. -/
public theorem vspTimes_no_event_between (L : LinkStream V) {i j : ℝ} (hij : i ≤ j)
    {r : ℕ} (hr : r + 1 < (L.vspTimes i j).length) :
    ∀ e ∈ L.eventTimes,
      ¬ ((L.vspTimes i j)[r]'(by omega) < e ∧ e < (L.vspTimes i j)[r + 1]'hr) := by
  intro e he ⟨h1, h2⟩
  have hpw := L.vspTimes_pairwise_lt i j
  have hi_le : i ≤ (L.vspTimes i j)[r]'(by omega) :=
    (L.vspTimes_mem_Icc hij (List.getElem_mem _)).1
  have hle_j : (L.vspTimes i j)[r + 1]'hr ≤ j :=
    (L.vspTimes_mem_Icc hij (List.getElem_mem _)).2
  have he_mem : e ∈ L.vspTimes i j :=
    (L.mem_vspTimes_iff i j e).mpr (Or.inr (Or.inr ⟨he, by linarith, by linarith⟩))
  rcases List.getElem_of_mem he_mem with ⟨m, hm, hget⟩
  rcases lt_trichotomy m r with hlt | rfl | hgt
  · have := (List.pairwise_iff_getElem.mp hpw) m r hm (by omega) hlt; linarith
  · linarith
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt'
    · linarith
    · have := (List.pairwise_iff_getElem.mp hpw) (r + 1) m hr hm hgt'; linarith

/-- Elementary interval at index `q < 2 * ts.length - 1` for a strictly increasing list `ts`:
even indices `2 * a` give `{ts[a]}`, odd indices `2 * a + 1` give `]ts[a], ts[a + 1][`. -/
private def elemInterval (ts : List ℝ) (hpw : ts.Pairwise (· < ·)) (q : Fin (2 * ts.length - 1)) :
    TimeInterval :=
  if he : q.val % 2 = 0 then
    TimeInterval.singleton (ts[q.val / 2]'(by omega))
  else
    TimeInterval.ioo (ts[q.val / 2]'(by omega)) (ts[q.val / 2 + 1]'(by omega))
      ((List.pairwise_iff_getElem.mp hpw) (q.val / 2) (q.val / 2 + 1) (by omega) (by omega)
        (Nat.lt_succ_self _))

/-- Strictly earlier elementary intervals lie strictly to the left of later ones. -/
private theorem elemInterval_lt_of_lt {ts : List ℝ} (hpw : ts.Pairwise (· < ·))
    {q₁ q₂ : Fin (2 * ts.length - 1)} (hlt : q₁ < q₂)
    {x y : ℝ} (hx : x ∈ (elemInterval ts hpw q₁).toSet)
    (hy : y ∈ (elemInterval ts hpw q₂).toSet) : x < y := by
  have hmono : ∀ a b (ha : a < ts.length) (hb : b < ts.length), a ≤ b → ts[a]'ha ≤ ts[b]'hb := by
    intro a b ha hb hle
    rcases eq_or_lt_of_le hle with rfl | hlt'
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_iff_getElem.mp hpw) a b ha hb hlt')
  unfold elemInterval at hx hy
  split_ifs at hx with h1 <;> split_ifs at hy with h2
  · simp only [TimeInterval.toSet_singleton, Set.mem_singleton_iff] at hx hy
    rw [hx, hy]
    exact (List.pairwise_iff_getElem.mp hpw) _ _ (by omega) (by omega) (by omega)
  · simp only [TimeInterval.toSet_singleton, Set.mem_singleton_iff] at hx
    simp only [TimeInterval.toSet_ioo, Set.mem_Ioo] at hy
    have := hmono (q₁.val / 2) (q₂.val / 2) (by omega) (by omega) (by omega)
    linarith
  · simp only [TimeInterval.toSet_ioo, Set.mem_Ioo] at hx
    simp only [TimeInterval.toSet_singleton, Set.mem_singleton_iff] at hy
    have := hmono (q₁.val / 2 + 1) (q₂.val / 2) (by omega) (by omega) (by omega)
    linarith
  · simp only [TimeInterval.toSet_ioo, Set.mem_Ioo] at hx hy
    have := hmono (q₁.val / 2 + 1) (q₂.val / 2) (by omega) (by omega) (by omega)
    linarith

/-- Non-decreasing elementary intervals form a `IsSlidingPair`. -/
private theorem elemInterval_isSlidingPair_of_le {ts : List ℝ} (hpw : ts.Pairwise (· < ·))
    {q₁ q₂ : Fin (2 * ts.length - 1)} (hle : q₁ ≤ q₂) :
    IsSlidingPair (elemInterval ts hpw q₁) (elemInterval ts hpw q₂) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact IsSlidingPair.refl _
  · refine isSlidingPair_of_hi_le_lo ?_
    have hmono : ∀ a b (ha : a < ts.length) (hb : b < ts.length), a ≤ b → ts[a]'ha ≤ ts[b]'hb := by
      intro a b ha hb hle'
      rcases eq_or_lt_of_le hle' with rfl | hlt'
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hpw) a b ha hb hlt')
    unfold elemInterval
    split_ifs with h1 h2 h2 <;> simp only [TimeInterval.singleton_hi, TimeInterval.singleton_lo,
      TimeInterval.ioo_hi, TimeInterval.ioo_lo]
    · exact hmono _ _ (by omega) (by omega) (by omega)
    · exact hmono _ _ (by omega) (by omega) (by omega)
    · exact hmono _ _ (by omega) (by omega) (by omega)
    · exact hmono _ _ (by omega) (by omega) (by omega)

/-- Every `τ ∈ [ts[0], ts[m - 1]]` belongs to some `elemInterval ts hpw q`. -/
private theorem exists_elemInterval_mem {ts : List ℝ} (hne : ts ≠ []) (hpw : ts.Pairwise (· < ·))
    {τ : ℝ} (hlo : ts[0]'(List.length_pos_of_ne_nil hne) ≤ τ)
    (hhi : τ ≤ ts[ts.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) one_pos)) :
    ∃ q : Fin (2 * ts.length - 1), τ ∈ (elemInterval ts hpw q).toSet := by
  classical
  have hpos : 0 < ts.length := List.length_pos_of_ne_nil hne
  let S : Finset (Fin ts.length) := Finset.univ.filter fun a ↦ ts[a] ≤ τ
  have hSne : S.Nonempty := ⟨⟨0, hpos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩⟩
  let a := S.max' hSne
  have ha_le : ts[a.val]'a.isLt ≤ τ := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  rcases eq_or_lt_of_le ha_le with heq | hlt
  · refine ⟨⟨2 * a.val, by omega⟩, ?_⟩
    unfold elemInterval
    have he : (2 * a.val) % 2 = 0 := by omega
    simp only [he, ↓reduceDIte, TimeInterval.toSet_singleton, Set.mem_singleton_iff]
    have hdiv : 2 * a.val / 2 = a.val := by omega
    simpa [hdiv] using heq.symm
  · have ha_lt : a.val + 1 < ts.length := by
      by_contra hge
      have heq' : a.val = ts.length - 1 := by omega
      have : ts[a.val]'a.isLt = ts[ts.length - 1]'(by omega) := by congr 1
      linarith
    have hτ_lt : τ < ts[a.val + 1]'ha_lt := by
      by_contra hle; push Not at hle
      have hmem : (⟨a.val + 1, ha_lt⟩ : Fin ts.length) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
      have := Finset.le_max' S ⟨a.val + 1, ha_lt⟩ hmem
      exact not_lt_of_ge this (show a < ⟨a.val + 1, ha_lt⟩ from Nat.lt_succ_self _)
    refine ⟨⟨2 * a.val + 1, by omega⟩, ?_⟩
    unfold elemInterval
    have ho : ¬ (2 * a.val + 1) % 2 = 0 := by omega
    simp only [ho, ↓reduceDIte, TimeInterval.toSet_ioo, Set.mem_Ioo]
    have hdiv : (2 * a.val + 1) / 2 = a.val := by omega
    simpa [hdiv] using And.intro hlt hτ_lt

/-- On every elementary interval of `L.vspTimes i j`, the snapshot graph `L.snapshot τ` is
constant. -/
private theorem snapshot_eq_on_elemInterval (L : LinkStream V) {i j : ℝ} (hij : i ≤ j)
    (q : Fin (2 * (L.vspTimes i j).length - 1)) {τ₁ τ₂ : ℝ}
    (h₁ : τ₁ ∈ (elemInterval (L.vspTimes i j) (L.vspTimes_pairwise_lt i j) q).toSet)
    (h₂ : τ₂ ∈ (elemInterval (L.vspTimes i j) (L.vspTimes_pairwise_lt i j) q).toSet) :
    L.snapshot τ₁ = L.snapshot τ₂ := by
  unfold elemInterval at h₁ h₂
  split_ifs at h₁ h₂ with he
  · simp only [TimeInterval.toSet_singleton, Set.mem_singleton_iff] at h₁ h₂
    rw [h₁, h₂]
  · simp only [TimeInterval.toSet_ioo, Set.mem_Ioo] at h₁ h₂
    have hno := L.vspTimes_no_event_between hij (r := q.val / 2) (by omega)
    rw [L.snapshot_eq_snapshotRight_of_mem_Ioo hno h₁.1 h₁.2,
      L.snapshot_eq_snapshotRight_of_mem_Ioo hno h₂.1 h₂.2]

/-- Proposition 1 (`main.tex:193-200`): the set `SP((i, u), (j, v))` of all shortest paths from
`(i, u)` to `(j, v)` is a finite disjoint union of sliding sets. -/
public theorem sp_isFiniteDisjointUnion_slidingSet (L : LinkStream V)
    (i : ℝ) (u : V) (j : ℝ) (v : V) :
    IsFiniteDisjointUnionSliding (L.spSet i u j v) := by
  classical
  by_cases hreach : L.Reachable i u j v
  · have hij : i ≤ j := hreach.le
    let ts := L.vspTimes i j
    have hne : ts ≠ [] := L.vspTimes_ne_nil i j
    have hpw : ts.Pairwise (· < ·) := L.vspTimes_pairwise_lt i j
    let m := 2 * ts.length - 1
    let k := (L.edist i u j v).toNat
    have hk_eq : (k : ℕ∞) = L.edist i u j v :=
      ENat.natCast_toNat ((L.edist_ne_top_iff_reachable i u j v).mpr hreach)
    let Good (c : Fin k → Fin m × V) : Prop :=
      Monotone (fun r ↦ (c r).1) ∧
      (∀ r : Fin k, ∀ τ ∈ (elemInterval ts hpw (c r).1).toSet,
        (L.snapshot τ).Adj (if h0 : r.val = 0 then u else (c ⟨r.val - 1, by omega⟩).2) (c r).2) ∧
      (if h0 : k = 0 then u else (c ⟨k - 1, by omega⟩).2) = v
    let mkSlide (c : Fin k → Fin m × V) (hc : Good c) : SlidingSet V :=
      { head := u
        items := List.ofFn fun r : Fin k ↦ (elemInterval ts hpw (c r).1, (c r).2)
        sliding := by
          rw [List.map_ofFn, List.isChain_iff_getElem]
          intro r hr
          simp only [List.length_ofFn] at hr
          simp only [List.getElem_ofFn, Function.comp_apply]
          exact elemInterval_isSlidingPair_of_le hpw (hc.1 (show (⟨r, by omega⟩ : Fin k) ≤
            ⟨r + 1, hr⟩ from Nat.le_succ r)) }
    let G : Finset {c : Fin k → Fin m × V // Good c} := Finset.univ
    let F : Finset (SlidingSet V) := G.image fun x ↦ mkSlide x.1 x.2
    have hdisj_code : ∀ (x y : {c : Fin k → Fin m × V // Good c}),
        x ≠ y → Disjoint (mkSlide x.1 x.2).toSet (mkSlide y.1 y.2).toSet := by
      intro x y hxy
      rw [Set.disjoint_left]
      intro p hpx hpy
      apply hxy; apply Subtype.ext; funext r
      have hpx' := ((mkSlide x.1 x.2).mem_toSet_iff p).mp hpx
      have hpy' := ((mkSlide y.1 y.2).mem_toSet_iff p).mp hpy
      have hplen : p.steps.length = k := by simpa [mkSlide] using hpx'.2.1
      have hrx := hpx'.2.2.1 r.val (hplen.symm ▸ r.isLt)
      have hry := hpy'.2.2.1 r.val (hplen.symm ▸ r.isLt)
      simp only [mkSlide, List.getElem_ofFn] at hrx hry
      apply Prod.ext
      · rcases lt_trichotomy (x.1 r).1 (y.1 r).1 with hlt | heq | hgt
        · exact absurd (elemInterval_lt_of_lt hpw hlt hrx.2 hry.2) (lt_irrefl _)
        · exact heq
        · exact absurd (elemInterval_lt_of_lt hpw hgt hry.2 hrx.2) (lt_irrefl _)
      · exact hrx.1.symm.trans hry.1
    refine ⟨F, ?_, ?_⟩
    · intro S₁ hS₁ S₂ hS₂ hneS
      rcases Finset.mem_image.mp hS₁ with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hS₂ with ⟨y, _, rfl⟩
      exact hdisj_code x y (fun h ↦ hneS (by rw [h]))
    · ext p
      simp only [Set.mem_iUnion, F, Finset.mem_image, G, Finset.mem_univ, true_and]
      constructor
      · intro hp
        have hplen : p.steps.length = k := by
          have : (p.steps.length : ℕ∞) = (k : ℕ∞) := hp.2.trans hk_eq.symm
          exact Nat.cast_injective this
        have hts0 : ts[0]'(List.length_pos_of_ne_nil hne) = i := by
          rw [← List.head_eq_getElem_zero]; exact L.vspTimes_head hij
        have htsl : ts[ts.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) one_pos) = j := by
          rw [← List.getLast_eq_getElem]; exact L.vspTimes_getLast hij
        have hex : ∀ r : Fin k,
            ∃ q : Fin m, (p.steps[r.val]'(hplen.symm ▸ r.isLt)).1 ∈
              (elemInterval ts hpw q).toSet := fun r ↦
          exists_elemInterval_mem hne hpw
            (hts0.symm ▸ (hp.1.2.2.2.2.1 r.val (hplen.symm ▸ r.isLt)).1)
            (htsl.symm ▸ (hp.1.2.2.2.2.1 r.val (hplen.symm ▸ r.isLt)).2)
        let c : Fin k → Fin m × V := fun r ↦
          ((hex r).choose, (p.steps[r.val]'(hplen.symm ▸ r.isLt)).2)
        have hc_mem : ∀ r : Fin k,
            (p.steps[r.val]'(hplen.symm ▸ r.isLt)).1 ∈ (elemInterval ts hpw (c r).1).toSet :=
          fun r ↦ (hex r).choose_spec
        have hc_good : Good c := by
          refine ⟨?_, ?_, ?_⟩
          · intro r₁ r₂ hle
            by_contra hgt; push Not at hgt
            have hlt := elemInterval_lt_of_lt hpw hgt (hc_mem r₂) (hc_mem r₁)
            have hm := hp.1.2.2.2.2.2 r₁.val r₂.val (hplen.symm ▸ r₁.isLt)
              (hplen.symm ▸ r₂.isLt) hle
            linarith
          · intro r τ hτ
            have heq_snap := L.snapshot_eq_on_elemInterval hij (c r).1 hτ (hc_mem r)
            rw [heq_snap]
            have hadj := hp.1.2.2.2.1 r.val (hplen.symm ▸ r.isLt)
            have hv1 : p.vertex r.val =
                if h0 : r.val = 0 then u else (c ⟨r.val - 1, by omega⟩).2 := by
              split_ifs with h0
              · rw [h0, TemporalSeq.vertex_zero, hp.1.2.1]
              · have hs : r.val - 1 < p.steps.length := by omega
                have hsucc : r.val = (r.val - 1) + 1 := by omega
                conv_lhs => rw [hsucc]
                rw [p.vertex_succ hs]
            have hv2 : p.vertex (r.val + 1) = (c r).2 := by
              rw [p.vertex_succ (hplen.symm ▸ r.isLt)]
            rwa [hv1, hv2] at hadj
          · have hlast := hp.1.2.2.1
            rw [← p.vertex_length] at hlast
            split_ifs with hk0
            · simpa [hplen, hk0, hp.1.2.1] using hlast
            · have hk'lt : k - 1 < p.steps.length := by omega
              have heq : p.steps.length = (k - 1) + 1 := by omega
              rw [heq, p.vertex_succ hk'lt] at hlast
              simpa [c] using hlast
        refine ⟨mkSlide c hc_good, ⟨⟨c, hc_good⟩, rfl⟩, ?_⟩
        rw [(mkSlide c hc_good).mem_toSet_iff]
        refine ⟨hp.1.2.1, by simp [mkSlide, hplen], fun r hr ↦ ?_, hp.1.2.2.2.2.2⟩
        have hrk : r < k := hplen ▸ hr
        simp only [mkSlide, List.getElem_ofFn]
        exact ⟨rfl, hc_mem ⟨r, hrk⟩⟩
      · rintro ⟨S, ⟨⟨c, hc⟩, rfl⟩, hp⟩
        have hp' := ((mkSlide c hc).mem_toSet_iff p).mp hp
        have hplen : p.steps.length = k := by simpa [mkSlide] using hp'.2.1
        have hhead : p.head = u := hp'.1
        have hv_eq : ∀ r (hr : r ≤ k),
            p.vertex r = if h0 : r = 0 then u else (c ⟨r - 1, by omega⟩).2 := by
          intro r hr
          cases r with
          | zero => simp [hhead]
          | succ s =>
            have hs : s < p.steps.length := by omega
            rw [p.vertex_succ hs]
            have hst := (hp'.2.2.1 s hs).1
            simp only [mkSlide, List.getElem_ofFn] at hst
            simpa using hst
        refine ⟨⟨hij, hhead, ?_, ?_, ?_, hp'.2.2.2⟩, ?_⟩
        · rw [← p.vertex_length, hplen, hv_eq k le_rfl]; exact hc.2.2
        · intro r hr
          have hrk : r < k := hplen ▸ hr
          have hst := hp'.2.2.1 r hr
          simp only [mkSlide, List.getElem_ofFn] at hst
          rw [hv_eq r (le_of_lt hrk), hv_eq (r + 1) (Nat.succ_le_of_lt hrk)]
          have hsucc : ¬ (r + 1 = 0) := Nat.succ_ne_zero r
          simp only [hsucc, ↓reduceDIte, Nat.add_sub_cancel]
          exact hc.2.1 ⟨r, hrk⟩ _ hst.2
        · intro r hr
          have hrk : r < k := hplen ▸ hr
          have hst := (hp'.2.2.1 r hr).2
          simp only [mkSlide, List.getElem_ofFn] at hst
          have hcc := TimeInterval.subset_Icc _ hst
          have hbd_lo : i ≤ (elemInterval ts hpw (c ⟨r, hrk⟩).1).lo := by
            unfold elemInterval
            split_ifs <;> simp only [TimeInterval.singleton_lo, TimeInterval.ioo_lo]
            · exact (L.vspTimes_mem_Icc hij (List.getElem_mem _)).1
            · exact (L.vspTimes_mem_Icc hij (List.getElem_mem _)).1
          have hbd_hi : (elemInterval ts hpw (c ⟨r, hrk⟩).1).hi ≤ j := by
            unfold elemInterval
            split_ifs <;> simp only [TimeInterval.singleton_hi, TimeInterval.ioo_hi]
            · exact (L.vspTimes_mem_Icc hij (List.getElem_mem _)).2
            · exact (L.vspTimes_mem_Icc hij (List.getElem_mem _)).2
          exact ⟨hbd_lo.trans hcc.1, hcc.2.trans hbd_hi⟩
        · change (p.steps.length : ℕ∞) = L.edist i u j v
          rw [hplen, hk_eq]
  · have hemp : L.spSet i u j v = ∅ := by
      ext p; rw [L.mem_spSet_iff]; simp only [Set.mem_empty_iff_false, iff_false]
      exact fun hp ↦ hreach ⟨p, hp.1⟩
    rw [hemp]
    exact isFiniteDisjointUnionSliding_empty

/-- Canonical volume `|SP((i, u), (j, w))|` of the set of shortest paths from `(i, u)` to
`(j, w)`. -/
@[expose]
public noncomputable def spVolume (L : LinkStream V) (i : ℝ) (u : V) (j : ℝ) (w : V) : Volume :=
  pathSetVolume (L.spSet i u j w)

/-- `L.spVolume` equals `pathSetVolume` of `L.spSet`. -/
public theorem spVolume_eq_pathSetVolume (L : LinkStream V) (i : ℝ) (u : V) (j : ℝ) (w : V) :
    L.spVolume i u j w = pathSetVolume (L.spSet i u j w) := rfl

/-- `L.spVolume i u j w` is always a valid volume. -/
public theorem spVolume_valid (L : LinkStream V) (i : ℝ) (u : V) (j : ℝ) (w : V) :
    (L.spVolume i u j w).Valid :=
  pathSetVolume_valid_of_sliding (L.sp_isFiniteDisjointUnion_slidingSet i u j w)

/-- Non-recursive sliding set representing a graph walk `q` with constant time interval `I`. -/
private def walkToSlidingSet {G : SimpleGraph V} (I : TimeInterval) {x w : V}
    (q : G.Walk x w) : SlidingSet V where
  head := x
  items := q.support.tail.map fun v ↦ (I, v)
  sliding := by
    rw [List.map_map, List.isChain_iff_getElem]
    intro r hr
    simp only [List.getElem_map, Function.comp_apply]
    exact IsSlidingPair.refl I

omit [Fintype V] in
private theorem walkToSlidingSet_items_length {G : SimpleGraph V} (I : TimeInterval) {x w : V}
    (q : G.Walk x w) : (walkToSlidingSet I q).items.length = q.length := by
  simp [walkToSlidingSet]

omit [Fintype V] in
private theorem walkToSlidingSet_items_fst {G : SimpleGraph V} (I : TimeInterval) {x w : V}
    (q : G.Walk x w) : (walkToSlidingSet I q).items.map Prod.fst = List.replicate q.length I := by
  refine List.ext_getElem (by simp [walkToSlidingSet]) fun r hr₁ hr₂ ↦ by
    simp [walkToSlidingSet]

omit [Fintype V] in
private theorem walkToSlidingSet_items_snd {G : SimpleGraph V} (I : TimeInterval) {x w : V}
    (q : G.Walk x w) : (walkToSlidingSet I q).items.map Prod.snd = q.support.tail := by
  simp [walkToSlidingSet]

omit [Fintype V] in
private theorem walk_support_tail_getElem {G : SimpleGraph V} {x w : V} (q : G.Walk x w)
    (s : ℕ) (hs : s < q.support.tail.length) :
    q.support.tail[s]'hs = q.getVert (s + 1) := by
  induction q generalizing s with
  | nil => simp at hs
  | cons _ q ih =>
    cases s with
    | zero => cases q <;> rfl
    | succ s' =>
      have hs' : s' < q.support.tail.length := by simp at hs ⊢; omega
      simpa [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.getVert_cons_succ] using ih s' hs'

omit [Fintype V] in
/-- Distinct walks of the same endpoints produce disjoint `walkToSlidingSet I` sets. -/
private theorem walkToSlidingSet_disjoint {G : SimpleGraph V} (I : TimeInterval) {x w : V}
    {q₁ q₂ : G.Walk x w} (hne : q₁ ≠ q₂) :
    Disjoint (walkToSlidingSet I q₁).toSet (walkToSlidingSet I q₂).toSet := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  apply hne
  have h1 := ((walkToSlidingSet I q₁).mem_toSet_iff p).mp hp₁
  have h2 := ((walkToSlidingSet I q₂).mem_toSet_iff p).mp hp₂
  have hsnd : (walkToSlidingSet I q₁).items.map Prod.snd =
      (walkToSlidingSet I q₂).items.map Prod.snd := by
    refine List.ext_getElem (by simp [← h1.2.1, ← h2.2.1]) fun r hr₁ hr₂ ↦ ?_
    have hrp : r < p.steps.length := by rw [List.length_map, ← h1.2.1] at hr₁; exact hr₁
    simp only [List.getElem_map]
    exact (h1.2.2.1 r hrp).1.symm.trans (h2.2.2.1 r hrp).1
  rw [walkToSlidingSet_items_snd, walkToSlidingSet_items_snd] at hsnd
  have h1s : q₁.support = x :: q₁.support.tail := by cases q₁ <;> rfl
  have h2s : q₂.support = x :: q₂.support.tail := by cases q₂ <;> rfl
  exact SimpleGraph.Walk.ext_support (by rw [h1s, h2s, hsnd])

/-- At equal times `i = j`, `L.spVolume i u i w` equals `(σ_i(u, w), 0)` (Algorithm 1
initialization, line 366). -/
public theorem spVolume_self_eq (L : LinkStream V) (i : ℝ) (u w : V) :
    L.spVolume i u i w = ⟨(L.spCountAt i u w : ℝ), 0⟩ := by
  classical
  let G := L.snapshot i
  by_cases hreach : G.Reachable u w
  · let k := G.dist u w
    let W : Finset (G.Walk u w) := G.finsetWalkLength k u w
    have hcard : W.card = L.spCountAt i u w := by
      rw [spCountAt_eq_shortestPathCount]
      exact (SimpleGraph.shortestPathCount_apply G u w).symm
    have hlen_of : ∀ {a b : V} (r : G.Walk a b),
        (ofSnapshotWalk r).steps =
          (walkToSlidingSet (TimeInterval.singleton i) r).items.map fun it ↦ (i, it.2) := by
      intro a b r
      induction r with
      | nil => rfl
      | cons _ r ih =>
        simp only [ofSnapshotWalk_steps_cons, walkToSlidingSet, SimpleGraph.Walk.support_cons,
          List.tail_cons, List.map_map] at ih ⊢
        cases r with
        | nil => rfl
        | cons _ r' =>
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.map_cons,
            Function.comp_apply] at ih ⊢
          exact congrArg _ ih
    have hwalk_set : ∀ q ∈ W, (walkToSlidingSet (TimeInterval.singleton i) q).toSet =
        {ofSnapshotWalk q} := by
      intro q _
      ext p
      rw [SlidingSet.mem_toSet_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hhead, hlen, hsteps, _⟩
        have hhead' : p.head = (ofSnapshotWalk q).head := by
          simpa [walkToSlidingSet, ofSnapshotWalk_head] using hhead
        refine TemporalSeq.ext hhead' ?_
        rw [hlen_of q]
        refine List.ext_getElem (by simp [hlen]) fun r hr₁ hr₂ ↦ ?_
        have hst := hsteps r hr₁
        have hfst : ((walkToSlidingSet (TimeInterval.singleton i) q).items[r]'(hlen ▸ hr₁)).1 =
            TimeInterval.singleton i := by simp [walkToSlidingSet]
        rw [hfst, TimeInterval.toSet_singleton, Set.mem_singleton_iff] at hst
        simp only [List.getElem_map]
        exact Prod.ext hst.2 hst.1
      · rintro rfl
        have hhead : (ofSnapshotWalk q).head =
            (walkToSlidingSet (TimeInterval.singleton i) q).head := by
          cases q <;> rfl
        refine ⟨hhead, by simp [hlen_of], fun r hr ↦ ?_, fun r₁ r₂ h₁ h₂ _ ↦ ?_⟩
        · simp only [hlen_of, List.getElem_map]
          have hfst : ((walkToSlidingSet (TimeInterval.singleton i) q).items[r]'(by
              simpa [hlen_of] using hr)).1 = TimeInterval.singleton i := by simp [walkToSlidingSet]
          rw [hfst, TimeInterval.toSet_singleton, Set.mem_singleton_iff]
          exact ⟨trivial, rfl⟩
        · simp [hlen_of]
    have hunion : L.spSet i u i w =
        ⋃ q ∈ W, (walkToSlidingSet (TimeInterval.singleton i) q).toSet := by
      ext p
      rw [L.mem_spSet_iff]
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨hp, hplen⟩
        let q := toSnapshotWalk hp
        have hqlen : q.length = k := by
          have he := hplen.trans (L.edist_self_eq_snapshot_edist i u w)
          rw [← hreach.coe_dist_eq_edist] at he
          have : p.length = k := Nat.cast_injective he
          simpa [q] using this
        have hqW : q ∈ W := SimpleGraph.mem_finsetWalkLength_iff.mpr hqlen
        refine ⟨q, hqW, ?_⟩
        rw [hwalk_set q hqW, Set.mem_singleton_iff]
        exact (ofSnapshotWalk_toSnapshotWalk hp).symm
      · rintro ⟨q, hqW, hpq⟩
        rw [hwalk_set q hqW, Set.mem_singleton_iff] at hpq
        subst hpq
        refine ⟨isPath_ofSnapshotWalk q, ?_⟩
        rw [length_ofSnapshotWalk, SimpleGraph.mem_finsetWalkLength_iff.mp hqW,
          L.edist_self_eq_snapshot_edist, hreach.coe_dist_eq_edist]
    have hdisj : (W : Set (G.Walk u w)).PairwiseDisjoint
        fun q ↦ (walkToSlidingSet (TimeInterval.singleton i) q).toSet :=
      fun _ _ _ _ hne ↦ walkToSlidingSet_disjoint _ hne
    have hvol := (pathSetVolume_finset_biUnion W
      (fun q ↦ (walkToSlidingSet (TimeInterval.singleton i) q).toSet)
      (fun q _ ↦ isFiniteDisjointUnionSliding_singleton _) hdisj).2
    have hvol_one : ∀ q ∈ W,
        pathSetVolume (walkToSlidingSet (TimeInterval.singleton i) q).toSet = Volume.one := by
      intro q _
      rw [pathSetVolume_slidingSet]
      have hns : (walkToSlidingSet (TimeInterval.singleton i) q).nonSingletonBounds = [] := by
        rw [SlidingSet.nonSingletonBounds_eq, walkToSlidingSet_items_fst]
        have : List.filter (fun I : TimeInterval ↦ decide (¬ I.IsSingleton))
            (List.replicate q.length (TimeInterval.singleton i)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro I hI
          rw [(List.mem_replicate.mp hI).2]
          simp [TimeInterval.isSingleton_singleton]
        rw [this]; rfl
      ext
      · rw [SlidingSet.volume_size, SlidingSet.size_eq_iterIntegral, hns,
          SlidingSet.iterIntegral_nil]; rfl
      · rw [SlidingSet.volume_dim, SlidingSet.dim_eq_length_nonSingletonBounds, hns]; rfl
    unfold spVolume
    rw [hunion, hvol, Volume.finsetSum_congr rfl hvol_one]
    have hsum_one : ∀ s : Finset (G.Walk u w),
        Volume.finsetSum s (fun _ ↦ Volume.one) = ⟨(s.card : ℝ), 0⟩ := by
      intro s
      induction s using Finset.induction_on with
      | empty => ext <;> simp
      | insert a s ha ih =>
        rw [Volume.finsetSum_insert ha, ih, Volume.add_of_eq_dim (by rfl)]
        ext
        · simp [Finset.card_insert_of_notMem ha, add_comm]
        · rfl
    rw [hsum_one W, hcard]
  · have h0 : L.spCountAt i u w = 0 := by
      rw [spCountAt_eq_shortestPathCount]
      by_contra hne
      exact hreach ((SimpleGraph.shortestPathCount_pos_iff (L.snapshot i) u w).mp
        (Nat.pos_of_ne_zero hne))
    have hemp : L.spSet i u i w = ∅ := by
      ext p; rw [L.mem_spSet_iff]; simp only [Set.mem_empty_iff_false, iff_false]
      intro hp; exact hreach (L.reachable_self_iff.mp ⟨p, hp.1⟩)
    unfold spVolume
    rw [hemp, pathSetVolume_empty, h0]
    ext <;> simp

/-! ### Simplex integral and Lemma 1 (`lem:tower`) -/

/-- Simplex iterated integral (`main.tex:305-307`):
`∫_{t₁ = lb}^{t'} ∫_{t₂ = t₁}^{t'} ... ∫_{tₖ = t_{k-1}}^{t'} 1 dtₖ ... dt₁ = (t' - lb)^k / k!`. -/
public theorem iterIntegral_replicate (k : ℕ) {t t' : ℝ} (hlt : t ≤ t') (prev : Option ℝ)
    (hp : ∀ x, prev = some x → t ≤ x ∧ x ≤ t') :
    SlidingSet.iterIntegral (List.replicate k (t, t')) prev =
      (t' - match prev with | none => t | some x => x) ^ k / (k.factorial : ℝ) := by
  induction k generalizing prev with
  | zero =>
    rw [List.replicate_zero, SlidingSet.iterIntegral_nil]; simp
  | succ k ih =>
    rw [List.replicate_succ]
    let lb : ℝ := match prev with | none => t | some x => x
    have hlb_le : lb ≤ t' := by
      cases prev with
      | none => exact hlt
      | some x => exact (hp x rfl).2
    have hstep : SlidingSet.iterIntegral ((t, t') :: List.replicate k (t, t')) prev =
        ∫ s in lb..t', SlidingSet.iterIntegral (List.replicate k (t, t')) (some s) := by
      cases prev with
      | none => exact SlidingSet.iterIntegral_cons_none t t' _
      | some x =>
        rw [SlidingSet.iterIntegral_cons_some, max_eq_left (hp x rfl).1]
    rw [hstep]
    have hcongr : ∫ s in lb..t', SlidingSet.iterIntegral (List.replicate k (t, t')) (some s) =
        ∫ s in lb..t', (t' - s) ^ k / (k.factorial : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hlb_le] at hs
      have hts : t ≤ s := by
        cases prev with
        | none => exact hs.1
        | some x => exact (hp x rfl).1.trans hs.1
      exact ih (some s) fun _ h ↦ by cases h; exact ⟨hts, hs.2⟩
    rw [hcongr, intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ k) t',
      sub_self, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- The set `SP⁺((t, x), (t', w))` of shortest paths from `x` to `w` whose steps all occur
strictly inside `]t, t'[` (Lemma 1, `lem:tower`, lines 294–308). -/
@[expose]
public def spOpenSet (L : LinkStream V) (t t' : ℝ) (x w : V) : Set (TemporalSeq V) :=
  {p | L.IsPath t x t' w p ∧
    (∀ (r : ℕ) (hr : r < p.steps.length), t < (p.steps[r]'hr).1 ∧ (p.steps[r]'hr).1 < t') ∧
    (p.length : ℕ∞) = (L.snapshotRight t).edist x w}

/-- Closed-form volume of `SP⁺((t, x), (t', w))` (Lemma 1, line 296). -/
public noncomputable def openSpVolume (L : LinkStream V) (t t' : ℝ) (x w : V) : Volume :=
  ⟨(L.spCountRight t x w : ℝ) *
      (t' - t) ^ ((L.snapshotRight t).dist x w) / (((L.snapshotRight t).dist x w).factorial : ℝ),
    (L.snapshotRight t).dist x w⟩

/-- `openSpVolume` is a valid volume whenever `t < t'`. -/
public theorem openSpVolume_valid (L : LinkStream V) {t t' : ℝ} (hlt : t < t')
    (x w : V) : (L.openSpVolume t t' x w).Valid := by
  unfold openSpVolume
  have hsub : 0 < t' - t := sub_pos.mpr hlt
  by_cases hr : (L.snapshotRight t).Reachable x w
  · have hcnt : 0 < L.spCountRight t x w :=
      (SimpleGraph.shortestPathCount_pos_iff (L.snapshotRight t) x w).mpr hr
    exact Volume.valid_of_pos (by positivity) _
  · have hcnt : L.spCountRight t x w = 0 := by
      by_contra hne
      exact hr ((SimpleGraph.shortestPathCount_pos_iff (L.snapshotRight t) x w).mp
        (Nat.pos_of_ne_zero hne))
    have hdist : (L.snapshotRight t).dist x w = 0 :=
      SimpleGraph.dist_eq_zero_of_not_reachable hr
    have hzero : (⟨(L.spCountRight t x w : ℝ) *
        (t' - t) ^ ((L.snapshotRight t).dist x w) /
          (((L.snapshotRight t).dist x w).factorial : ℝ),
        (L.snapshotRight t).dist x w⟩ : Volume) = Volume.zero := by
      ext <;> simp [hcnt, hdist]
    rw [hzero]
    exact Volume.valid_zero

/-- Lemma 1 (`lem:tower`, `main.tex:293-309`): for `t < t'` with no event time in `]t, t'[`,
`SP⁺((t, x), (t', w))` is a finite disjoint union of sliding sets and its volume equals
`(σ⁺_t(x, w) · (t' - t)^(d⁺_t(x, w)) / d⁺_t(x, w)!, d⁺_t(x, w))`. -/
public theorem volume_spOpen_eq (L : LinkStream V) {t t' : ℝ} (hlt : t < t')
    (hno : ∀ e ∈ L.eventTimes, ¬ (t < e ∧ e < t')) (x w : V) :
    IsFiniteDisjointUnionSliding (L.spOpenSet t t' x w) ∧
    pathSetVolume (L.spOpenSet t t' x w) = L.openSpVolume t t' x w := by
  classical
  let G := L.snapshotRight t
  by_cases hreach : G.Reachable x w
  · let k := G.dist x w
    let I := TimeInterval.ioo t t' hlt
    let W : Finset (G.Walk x w) := G.finsetWalkLength k x w
    have hcard : W.card = L.spCountRight t x w := by
      rw [spCountRight_eq_shortestPathCount]
      exact (SimpleGraph.shortestPathCount_apply G x w).symm
    have hwalk_sub : ∀ q ∈ W, (walkToSlidingSet I q).toSet ⊆ L.spOpenSet t t' x w := by
      intro q hqW p hp
      have hp' := ((walkToSlidingSet I q).mem_toSet_iff p).mp hp
      have hplen : p.steps.length = q.length :=
        hp'.2.1.trans (walkToSlidingSet_items_length I q)
      have hqlen : q.length = k := SimpleGraph.mem_finsetWalkLength_iff.mp hqW
      have hv_eq : ∀ r (hr : r ≤ q.length), p.vertex r = q.getVert r := by
        intro r hr
        cases r with
        | zero =>
          simp only [TemporalSeq.vertex_zero, SimpleGraph.Walk.getVert_zero]
          exact hp'.1
        | succ s =>
          have hs : s < p.steps.length := by omega
          rw [p.vertex_succ hs]
          have hst := (hp'.2.2.1 s hs).1
          have hsup_len : s < q.support.tail.length := by simp; omega
          simp only [walkToSlidingSet, List.getElem_map] at hst
          rw [hst, walk_support_tail_getElem q s hsup_len]
      have hioo : ∀ (r : ℕ) (hr : r < p.steps.length),
          t < (p.steps[r]'hr).1 ∧ (p.steps[r]'hr).1 < t' := by
        intro r hr
        have hst := (hp'.2.2.1 r hr).2
        have hfst : ((walkToSlidingSet I q).items[r]'(hp'.2.1 ▸ hr)).1 = I := by
          simp [walkToSlidingSet]
        rw [hfst, TimeInterval.toSet_ioo, Set.mem_Ioo] at hst
        exact hst
      refine ⟨⟨le_of_lt hlt, hp'.1, ?_, ?_, ?_, hp'.2.2.2⟩, hioo, ?_⟩
      · rw [← p.vertex_length, hplen, hv_eq q.length le_rfl, SimpleGraph.Walk.getVert_length]
      · intro r hr
        have hrq : r < q.length := hplen ▸ hr
        rw [hv_eq r (le_of_lt hrq), hv_eq (r + 1) (Nat.succ_le_of_lt hrq)]
        have ⟨h1, h2⟩ := hioo r hr
        rw [L.snapshot_eq_snapshotRight_of_mem_Ioo hno h1 h2]
        exact q.adj_getVert_succ hrq
      · intro r hr
        have ⟨h1, h2⟩ := hioo r hr
        exact ⟨le_of_lt h1, le_of_lt h2⟩
      · change (p.steps.length : ℕ∞) = G.edist x w
        rw [hplen, hqlen, hreach.coe_dist_eq_edist]
    have hunion : L.spOpenSet t t' x w = ⋃ q ∈ W, (walkToSlidingSet I q).toSet := by
      ext p
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨hp, hioo, hplen⟩
        have hwalk_aux : ∀ (steps : List (ℝ × V)) (a b : V),
            L.IsPath t a t' b ⟨a, steps⟩ →
            (∀ (r : ℕ) (hr : r < steps.length), t < (steps[r]'hr).1 ∧ (steps[r]'hr).1 < t') →
            ∃ q : G.Walk a b, q.length = steps.length ∧
              (⟨a, steps⟩ : TemporalSeq V) ∈ (walkToSlidingSet I q).toSet := by
          intro steps
          induction steps with
          | nil =>
            intro a b hpa _
            have hab : a = b := by
              have := hpa.2.2.1; rw [TemporalSeq.last_of_steps_nil rfl] at this; exact this
            subst hab
            refine ⟨.nil, rfl, ?_⟩
            rw [SlidingSet.mem_toSet_iff]
            exact ⟨rfl, rfl, fun _ hr ↦ by simp at hr, fun _ _ h₁ ↦ by simp at h₁⟩
          | cons s rest ih =>
            intro a b hpa hiooa
            have hs_ioo := hiooa 0 (by simp)
            have hadj0 : G.Adj a s.2 := by
              have h0 := hpa.2.2.2.1 0 (by simp)
              rw [TemporalSeq.vertex_zero, TemporalSeq.vertex_succ _ (by simp)] at h0
              rwa [L.snapshot_eq_snapshotRight_of_mem_Ioo hno hs_ioo.1 hs_ioo.2] at h0
            have hdrop : L.IsPath t s.2 t' b ⟨s.2, rest⟩ := by
              have hd := hpa.drop (r := 1) (by simp) (le_of_lt hlt)
                (fun m hm _ ↦ (hpa.2.2.2.2.1 m hm).1)
              have hv1 : (⟨a, s :: rest⟩ : TemporalSeq V).vertex 1 = s.2 := by
                rw [TemporalSeq.vertex_succ _ (by simp)]; rfl
              have hdeq : (⟨a, s :: rest⟩ : TemporalSeq V).drop 1 = ⟨s.2, rest⟩ :=
                TemporalSeq.ext (by rw [TemporalSeq.drop_head, hv1]) rfl
              rwa [hv1, hdeq] at hd
            obtain ⟨q, hqlen, hqmem⟩ := ih s.2 b hdrop fun r hr ↦
              hiooa (r + 1) (Nat.succ_lt_succ hr)
            refine ⟨.cons hadj0 q, by simp [hqlen], ?_⟩
            have hq' := ((walkToSlidingSet I q).mem_toSet_iff ⟨s.2, rest⟩).mp hqmem
            have hitems_cons : (walkToSlidingSet I (SimpleGraph.Walk.cons hadj0 q)).items =
                (I, s.2) :: (walkToSlidingSet I q).items := by
              cases q <;> rfl
            rw [SlidingSet.mem_toSet_iff]
            refine ⟨rfl, by rw [hitems_cons]; simpa using hq'.2.1, fun r hr ↦ ?_, hpa.2.2.2.2.2⟩
            cases r with
            | zero =>
              simp only [hitems_cons, List.getElem_cons_zero, I, TimeInterval.toSet_ioo,
                Set.mem_Ioo]
              exact ⟨trivial, hs_ioo⟩
            | succ r' =>
              have hr' : r' < rest.length := Nat.lt_of_succ_lt_succ hr
              simpa [hitems_cons] using hq'.2.2.1 r' hr'
        have hp_eq : p = ⟨x, p.steps⟩ := TemporalSeq.ext hp.2.1 rfl
        obtain ⟨q, hqlen, hqmem⟩ := hwalk_aux p.steps x w (hp_eq ▸ hp) hioo
        have hqW : q ∈ W := by
          rw [SimpleGraph.mem_finsetWalkLength_iff, hqlen]
          rw [← hreach.coe_dist_eq_edist] at hplen
          exact Nat.cast_injective hplen
        exact ⟨q, hqW, hp_eq.symm ▸ hqmem⟩
      · rintro ⟨q, hqW, hpq⟩
        exact hwalk_sub q hqW hpq
    have hdisj : (W : Set (G.Walk x w)).PairwiseDisjoint fun q ↦ (walkToSlidingSet I q).toSet :=
      fun _ _ _ _ hne ↦ walkToSlidingSet_disjoint I hne
    have ⟨hres_sl, hres_vol⟩ := pathSetVolume_finset_biUnion W
      (fun q ↦ (walkToSlidingSet I q).toSet)
      (fun q _ ↦ isFiniteDisjointUnionSliding_singleton _) hdisj
    refine ⟨hunion ▸ hres_sl, ?_⟩
    rw [hunion, hres_vol]
    let singleVol : Volume := ⟨(t' - t) ^ k / (k.factorial : ℝ), k⟩
    have hq_vol : ∀ q ∈ W, pathSetVolume (walkToSlidingSet I q).toSet = singleVol := by
      intro q hqW
      rw [pathSetVolume_slidingSet]
      have hqlen : q.length = k := SimpleGraph.mem_finsetWalkLength_iff.mp hqW
      have hns : (walkToSlidingSet I q).nonSingletonBounds = List.replicate k (t, t') := by
        rw [SlidingSet.nonSingletonBounds_eq, walkToSlidingSet_items_fst, hqlen]
        have hnot : ¬ I.IsSingleton := TimeInterval.not_isSingleton_ioo hlt
        have hfilt : List.filter (fun J : TimeInterval ↦ decide (¬ J.IsSingleton))
            (List.replicate k I) = List.replicate k I := by
          rw [List.filter_eq_self]
          intro J hJ
          rw [(List.mem_replicate.mp hJ).2]
          simp [hnot]
        rw [hfilt, List.map_replicate]
        rfl
      ext
      · rw [SlidingSet.volume_size, SlidingSet.size_eq_iterIntegral, hns,
          iterIntegral_replicate k (le_of_lt hlt) none (fun _ h ↦ by cases h)]
      · rw [SlidingSet.volume_dim, SlidingSet.dim_eq_length_nonSingletonBounds, hns,
          List.length_replicate]
    rw [Volume.finsetSum_congr rfl hq_vol]
    have hsum_const : ∀ s : Finset (G.Walk x w), s.Nonempty →
        Volume.finsetSum s (fun _ ↦ singleVol) =
          ⟨(s.card : ℝ) * ((t' - t) ^ k / (k.factorial : ℝ)), k⟩ := by
      intro s hsne
      induction s using Finset.induction_on with
      | empty => simp at hsne
      | insert a s ha ih =>
        by_cases hs : s = ∅
        · subst hs
          rw [show insert a (∅ : Finset (G.Walk x w)) = {a} from rfl, Volume.finsetSum_singleton]
          ext <;> simp [singleVol]
        · rw [Volume.finsetSum_insert ha, ih (Finset.nonempty_iff_ne_empty.mpr hs),
            Volume.add_of_eq_dim (by rfl)]
          ext
          · simp only [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, singleVol]
            ring
          · rfl
    have hWne : W.Nonempty := by
      obtain ⟨q, hq⟩ := hreach.exists_walk_length_eq_dist
      exact ⟨q, SimpleGraph.mem_finsetWalkLength_iff.mpr hq⟩
    rw [hsum_const W hWne, hcard]
    unfold openSpVolume
    ext
    · dsimp only [k, G]; simp only [mul_div_assoc]
    · rfl
  · have hemp : L.spOpenSet t t' x w = ∅ := by
      ext p; simp only [spOpenSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, _, hlen⟩
      rw [SimpleGraph.edist_eq_top_of_not_reachable hreach] at hlen
      exact ENat.natCast_ne_top _ hlen
    have hcnt0 : L.spCountRight t x w = 0 := by
      rw [spCountRight_eq_shortestPathCount]
      by_contra hne
      exact hreach ((SimpleGraph.shortestPathCount_pos_iff G x w).mp (Nat.pos_of_ne_zero hne))
    have hdist0 : (L.snapshotRight t).dist x w = 0 :=
      SimpleGraph.dist_eq_zero_of_not_reachable hreach
    rw [hemp]
    refine ⟨isFiniteDisjointUnionSliding_empty, ?_⟩
    rw [pathSetVolume_empty]
    unfold openSpVolume
    ext <;> simp [hcnt0, hdist0]

/-! ### Exact distance step recurrence across an event-free interval -/

/-- Exact temporal distance step across an event-free interval `[t, t']` (`i ≤ t < t'`):
`d((i, u), (t', w)) = ⨅ x, (d((i, u), (t, x)) + d_{t'}(x, w))`. -/
public theorem edist_step_eq_iInf (L : LinkStream V) {i t t' : ℝ} (hit : i ≤ t) (hlt : t < t')
    (hno : ∀ e ∈ L.eventTimes, ¬ (t < e ∧ e < t')) (u w : V) :
    L.edist i u t' w = ⨅ x : V, (L.edist i u t x + (L.snapshot t').edist x w) := by
  apply le_antisymm
  · refine le_iInf fun x ↦ ?_
    calc L.edist i u t' w
        ≤ L.edist i u t x + L.edist t x t' w := L.edist_triangle i t t' u x w
      _ ≤ L.edist i u t x + L.edist t' x t' w :=
          add_le_add_right (L.edist_anti (le_of_lt hlt) le_rfl x w) _
      _ = L.edist i u t x + (L.snapshot t').edist x w := by
          rw [L.edist_self_eq_snapshot_edist]
  · by_cases hreach : L.Reachable i u t' w
    · obtain ⟨p, hp, hplen⟩ := L.exists_path_length_eq_edist hreach
      classical
      let S : Finset (Fin p.steps.length) :=
        Finset.univ.filter fun r ↦ (p.steps[r]).1 ≤ t
      let l : ℕ := if hS : S.Nonempty then (S.max' hS).val + 1 else 0
      have hl_le : l ≤ p.steps.length := by
        dsimp [l]; split_ifs with hS
        · exact Nat.succ_le_of_lt (S.max' hS).isLt
        · exact Nat.zero_le _
      have hpre : ∀ (m : ℕ) (hm : m < p.steps.length), m < l → (p.steps[m]'hm).1 ≤ t := by
        intro m hm hml
        dsimp [l] at hml
        split_ifs at hml with hS
        · have hmax := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
          have hle_m : m ≤ (S.max' hS).val := Nat.le_of_lt_succ hml
          exact (hp.2.2.2.2.2 m (S.max' hS).val hm (S.max' hS).isLt hle_m).trans hmax
        · omega
      have hsuf : ∀ (m : ℕ) (hm : m < p.steps.length), l ≤ m → t < (p.steps[m]'hm).1 := by
        intro m hm hlm
        by_contra hle; push Not at hle
        have hmem : (⟨m, hm⟩ : Fin p.steps.length) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
        have hSne : S.Nonempty := ⟨⟨m, hm⟩, hmem⟩
        have hle_max := Finset.le_max' S ⟨m, hm⟩ hmem
        dsimp [l] at hlm
        simp only [hSne, ↓reduceDIte] at hlm
        exact not_lt_of_ge hle_max (Nat.lt_of_succ_le hlm)
      have htake : L.IsPath i u t (p.vertex l) (p.take l) :=
        hp.take hl_le hit hpre
      have hwalk_aux : ∀ (steps : List (ℝ × V)) (a b : V),
          L.IsPath t a t' b ⟨a, steps⟩ →
          (∀ (m : ℕ) (hm : m < steps.length), t < (steps[m]'hm).1) →
          ∃ q : (L.snapshot t').Walk a b, q.length = steps.length := by
        intro steps
        induction steps with
        | nil =>
          intro a b hpa _
          have hab : a = b := by
            have := hpa.2.2.1; rw [TemporalSeq.last_of_steps_nil rfl] at this; exact this
          subst hab
          exact ⟨.nil, rfl⟩
        | cons s rest ih =>
          intro a b hpa hgt
          have hs_gt : t < s.1 := hgt 0 (by simp)
          have hs_le : s.1 ≤ t' := (hpa.2.2.2.2.1 0 (by simp)).2
          have hadj0 : (L.snapshot t').Adj a s.2 := by
            have h0 := hpa.2.2.2.1 0 (by simp)
            rw [TemporalSeq.vertex_zero, TemporalSeq.vertex_succ _ (by simp)] at h0
            simp only [List.getElem_cons_zero] at h0
            rcases eq_or_lt_of_le hs_le with heq | hlt'
            · exact heq ▸ h0
            · rw [L.snapshot_eq_snapshotRight_of_mem_Ioo hno hs_gt hlt'] at h0
              exact L.snapshotRight_le_snapshot_of_no_event hlt hno h0
          have hdrop : L.IsPath t s.2 t' b ⟨s.2, rest⟩ := by
            have hd := hpa.drop (r := 1) (by simp) (le_of_lt hlt)
              (fun m hm _ ↦ (hpa.2.2.2.2.1 m hm).1)
            have hv1 : (⟨a, s :: rest⟩ : TemporalSeq V).vertex 1 = s.2 := by
              rw [TemporalSeq.vertex_succ _ (by simp)]; rfl
            have hdeq : (⟨a, s :: rest⟩ : TemporalSeq V).drop 1 = ⟨s.2, rest⟩ :=
              TemporalSeq.ext (by rw [TemporalSeq.drop_head, hv1]) rfl
            rwa [hv1, hdeq] at hd
          obtain ⟨q, hqlen⟩ := ih s.2 b hdrop fun m hm ↦ hgt (m + 1) (Nat.succ_lt_succ hm)
          exact ⟨.cons hadj0 q, by simp [hqlen]⟩
      have hdrop_path : L.IsPath t (p.vertex l) t' w (p.drop l) :=
        hp.drop hl_le (le_of_lt hlt) fun m hm hlm ↦ le_of_lt (hsuf m hm hlm)
      obtain ⟨q, hqlen⟩ := hwalk_aux (p.drop l).steps (p.vertex l) w
        (by
          have heq : p.drop l = ⟨p.vertex l, (p.drop l).steps⟩ :=
            TemporalSeq.ext (p.drop_head l) rfl
          exact heq ▸ hdrop_path)
        (fun m hm ↦ by
          have hm' : l + m < p.steps.length := by simp [TemporalSeq.drop_steps] at hm; omega
          simpa [TemporalSeq.drop_steps] using hsuf (l + m) hm' (Nat.le_add_right l m))
      have hd1 : L.edist i u t (p.vertex l) ≤ l := by
        have hlen_t : (p.take l).length = l := by
          simp [TemporalSeq.length_eq_steps_length, hl_le]
        have hle := L.edist_le_length htake
        rwa [hlen_t] at hle
      have hd2 : (L.snapshot t').edist (p.vertex l) w ≤ (p.steps.length - l : ℕ) := by
        have hlen_q : q.length = p.steps.length - l := by simpa [TemporalSeq.drop_steps] using hqlen
        exact hlen_q ▸ SimpleGraph.edist_le q
      calc ⨅ x : V, (L.edist i u t x + (L.snapshot t').edist x w)
          ≤ L.edist i u t (p.vertex l) + (L.snapshot t').edist (p.vertex l) w := iInf_le _ _
        _ ≤ (l : ℕ∞) + ((p.steps.length - l : ℕ) : ℕ∞) := add_le_add hd1 hd2
        _ = (p.length : ℕ∞) := by
            rw [← Nat.cast_add, Nat.add_sub_of_le hl_le]; rfl
        _ = L.edist i u t' w := hplen
    · rw [← L.edist_ne_top_iff_reachable, not_not] at hreach
      rw [hreach]; exact le_top

end LinkStream

end Papers.arxiv_2102_06543
