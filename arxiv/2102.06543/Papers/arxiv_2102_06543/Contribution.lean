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

public import Papers.arxiv_2102_06543.VSP
public import Papers.arxiv_2102_06543.Latency
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Node-Pair Contributions and Extremal Bounds (Section 5, Lemmas 3–4)

This module formalizes the first half of Section 5 (`sec:contribution`) of Frédéric Simard,
Clémence Magnien, and Matthieu Latapy, *"Computing Betweenness Centrality in Link Streams"*
(`arXiv:2102.06543`):

## Main definitions

* `LinkStream.sfpVolume`, `LinkStream.sfpThroughVolume`: volumes `σ((i, u), (j, w))` and
  `σ((i, u), (j, w), (t, v))` (`main.tex:486`).
* `LinkStream.pairContribution`: contribution `C^{ij}_{tv}(u, w)` (`main.tex:484-488`).
* `LinkStream.nodePairContribution`: integrated contribution `C_{tv}(u, w) = ∫_{T×T} C^{ij}_{tv}(u,
  w) di dj` (`main.tex:484`).
* `LinkStream.contribLeftBound`, `LinkStream.contribRightBound`: the extremal times `S` and `A`
  bounding non-zero contributions (`main.tex:507-509`).

## Main results

* `LinkStream.sfpThroughVolume_eq_mul_of_isLatencyPair`: exact product formula
  `|SFP((s, u), (a, w), (t, v))| = |SP((s, u), (t, v))| ⊠ |SP((t, v), (a, w))|`.
* `LinkStream.unique_latencyPair_through` and `LinkStream.unique_latencyPair_nonzero_contribution`
  (Lemma 3, `lem:uniquelatsfp`, `main.tex:496-503`): at most one latency pair from `u` to `w` has
  non-zero contribution.
* `LinkStream.no_better_in_contribBounds`: optimality characterization of `]S, A[`
  (`main.tex:508`).
* `LinkStream.mem_contribBounds_of_pairContribution_ne_zero` (Lemma 4, `lem:minsmina`,
  `main.tex:522-537`): every pair `(i, j) ∈ T × T` with non-zero contribution lies in
  `[S, s] × [a, A]`.
-/

public section

namespace Papers.arxiv_2102_06543

namespace LinkStream

variable {V : Type*} [Fintype V]

/-! ### Volumes of shortest fastest paths and contributions (`main.tex:484-488`) -/

/-- Set of instantaneous times `τ ∈ [i, j]` where `d_τ(u, w) = sfpEdist((i, u), (j, w))`. -/
@[expose]
public def sfpInstTimes (L : LinkStream V) (i : ℝ) (u : V) (j : ℝ) (w : V) : Set ℝ :=
  {τ ∈ Set.Icc i j | (L.snapshot τ).edist u w = L.sfpEdist i u j w}

/-- Volume `σ((i, u), (j, w))` of the set of shortest fastest paths from `(i, u)` to `(j, w)`
(`main.tex:486`). -/
@[expose]
public noncomputable def sfpVolume (L : LinkStream V) (i : ℝ) (u : V) (j : ℝ) (w : V) : Volume :=
  pathSetVolume (L.sfpSet i u j w)

/-- Volume `σ((i, u), (j, w), (t, v))` of shortest fastest paths from `(i, u)` to `(j, w)`
involving `(t, v)` (`main.tex:486`). -/
@[expose]
public noncomputable def sfpThroughVolume (L : LinkStream V) (i : ℝ) (u : V) (j : ℝ) (w : V)
    (t : ℝ) (v : V) : Volume :=
  pathSetVolume (L.sfpThroughSet i u j w t v)

/-- Contribution `C^{ij}_{tv}(u, w)` of a time pair `(i, j)` to `(t, v)` (`main.tex:484-488`).
Returns `0` when `(i, u) ⇸ (j, w)`, or when infinitely many instantaneous SFPs exist (since only
finitely many `≤ σ_t(u, w)` involve `(t, v)`, `main.tex:534`), and otherwise the volume ratio
`σ((i, u), (j, w), (t, v)) ⧸ σ((i, u), (j, w))`. -/
@[expose]
public noncomputable def pairContribution (L : LinkStream V) (u w : V) (t : ℝ) (v : V)
    (i j : ℝ) : ℝ :=
  let _ : Decidable (L.Reachable i u j w) := Classical.propDecidable _
  let _ : Decidable (L.latency i u j w = 0 ∧ (L.sfpInstTimes i u j w).Infinite) :=
    Classical.propDecidable _
  if L.Reachable i u j w then
    if L.latency i u j w = 0 ∧ (L.sfpInstTimes i u j w).Infinite then 0
    else (L.sfpThroughVolume i u j w t v).div (L.sfpVolume i u j w)
  else 0

/-- Contribution `C_{tv}(u, w) = ∫_{(i, j) ∈ T × T} C^{ij}_{tv}(u, w) di dj` of the node pair
`(u, w)` to the betweenness of `(t, v)` (`main.tex:484`). -/
@[expose]
public noncomputable def nodePairContribution (L : LinkStream V) (u w : V) (t : ℝ) (v : V) : ℝ :=
  ∫ z in L.timeDomain ×ˢ L.timeDomain,
    L.pairContribution u w t v z.1 z.2 ∂(MeasureTheory.volume.prod MeasureTheory.volume)

/-- Membership characterization of `sfpInstTimes`. -/
public theorem mem_sfpInstTimes_iff (L : LinkStream V) (i : ℝ) (u : V) (j : ℝ) (w : V) (τ : ℝ) :
    τ ∈ L.sfpInstTimes i u j w ↔ τ ∈ Set.Icc i j ∧ (L.snapshot τ).edist u w = L.sfpEdist i u j w :=
  Iff.rfl

/-- `L.sfpVolume` equals `pathSetVolume` of `L.sfpSet`. -/
public theorem sfpVolume_eq_pathSetVolume (L : LinkStream V) (i : ℝ) (u : V) (j : ℝ) (w : V) :
    L.sfpVolume i u j w = pathSetVolume (L.sfpSet i u j w) := rfl

/-- `L.sfpThroughVolume` equals `pathSetVolume` of `L.sfpThroughSet`. -/
public theorem sfpThroughVolume_eq_pathSetVolume (L : LinkStream V) (i : ℝ) (u : V) (j : ℝ) (w : V)
    (t : ℝ) (v : V) :
    L.sfpThroughVolume i u j w t v = pathSetVolume (L.sfpThroughSet i u j w t v) := rfl

/-- When `(i, u) ⇸ (j, w)`, `pairContribution` vanishes. -/
public theorem pairContribution_eq_zero_of_not_reachable {L : LinkStream V} {u w : V} {t : ℝ}
    {v : V} {i j : ℝ} (h : ¬ L.Reachable i u j w) :
    L.pairContribution u w t v i j = 0 := by
  classical
  simp [pairContribution, h]

/-- When `(i, u) ⟶ (j, w)` and not infinitely many instantaneous SFPs exist, `pairContribution`
equals the volume quotient `σ((i, u), (j, w), (t, v)) ⧸ σ((i, u), (j, w))`. -/
public theorem pairContribution_eq_div {L : LinkStream V} {u w : V} {t : ℝ} {v : V} {i j : ℝ}
    (hr : L.Reachable i u j w)
    (hfin : ¬ (L.latency i u j w = 0 ∧ (L.sfpInstTimes i u j w).Infinite)) :
    L.pairContribution u w t v i j =
      (L.sfpThroughVolume i u j w t v).div (L.sfpVolume i u j w) := by
  classical
  simp [pairContribution, hr, hfin]

/-- If `L.pairContribution u w t v i j ≠ 0`, then `(i, u) ⟶ (j, w)`, the instantaneous-infinity
degeneracy does not occur, and the value equals the volume quotient. -/
public theorem pairContribution_ne_zero_props {L : LinkStream V} {u w : V} {t : ℝ} {v : V}
    {i j : ℝ} (h : L.pairContribution u w t v i j ≠ 0) :
    L.Reachable i u j w ∧ ¬ (L.latency i u j w = 0 ∧ (L.sfpInstTimes i u j w).Infinite) ∧
      L.pairContribution u w t v i j =
        (L.sfpThroughVolume i u j w t v).div (L.sfpVolume i u j w) := by
  classical
  unfold pairContribution at h ⊢
  split_ifs at h ⊢ with hr hinf
  · exact absurd rfl h
  · exact ⟨hr, hinf, rfl⟩
  · exact absurd rfl h

/-- `L.nodePairContribution` equals the 2D Lebesgue integral of `L.pairContribution` over
`L.timeDomain ×ˢ L.timeDomain`. -/
public theorem nodePairContribution_eq_integral (L : LinkStream V) (u w : V) (t : ℝ) (v : V) :
    L.nodePairContribution u w t v =
      ∫ z in L.timeDomain ×ˢ L.timeDomain,
        L.pairContribution u w t v z.1 z.2 ∂(MeasureTheory.volume.prod MeasureTheory.volume) := rfl

/-! ### Structural properties of SFPs on latency pairs -/

/-- Every path from `(s, u)` to `(a, w)` on a latency pair `(s, a)` is automatically fastest. -/
public theorem isFastestPath_of_isLatencyPair {L : LinkStream V} {u w : V} {s a : ℝ}
    (hlp : L.IsLatencyPair u w s a) {p : TemporalSeq V} (hp : L.IsPath s u a w p) :
    L.IsFastestPath s u a w p := by
  refine ⟨hp, le_antisymm ?_ (hlp.2.2.2 ▸ L.latency_le_duration hp)⟩
  rw [hlp.2.2.2]
  by_cases hne : p.steps = []
  · rw [TemporalSeq.duration_of_steps_nil hne]; linarith [hp.1]
  · rw [p.duration_eq_sub hne]
    have hlen : 0 < p.steps.length := List.length_pos_of_ne_nil hne
    have h1 : s ≤ p.startTime hne := by
      simpa [TemporalSeq.startTime_eq_head, List.head_eq_getElem_zero] using (hp.2.2.2.2.1 0 hlen).1
    have h2 : p.arrivalTime hne ≤ a := by
      simpa [TemporalSeq.arrivalTime_eq_getLast, List.getLast_eq_getElem] using
        (hp.2.2.2.2.1 (p.steps.length - 1) (by omega)).2
    linarith

/-- On a latency pair `(s, a)`, `sfpEdist` coincides with `edist`. -/
public theorem sfpEdist_eq_edist_of_isLatencyPair {L : LinkStream V} {u w : V} {s a : ℝ}
    (hlp : L.IsLatencyPair u w s a) : L.sfpEdist s u a w = L.edist s u a w := by
  apply le_antisymm
  · obtain ⟨p, hp, hplen⟩ := L.exists_path_length_eq_edist hlp.2.2.1
    rw [← hplen]
    exact L.sfpEdist_le_length (L.isFastestPath_of_isLatencyPair hlp hp)
  · exact L.le_sfpEdist fun p hp ↦ L.edist_le_length hp.1

/-- On a latency pair `(s, a)`, `SFP((s, u), (a, w)) = SP((s, u), (a, w))`. -/
public theorem sfpSet_eq_spSet_of_isLatencyPair {L : LinkStream V} {u w : V} {s a : ℝ}
    (hlp : L.IsLatencyPair u w s a) : L.sfpSet s u a w = L.spSet s u a w := by
  ext p
  rw [L.mem_sfpSet_iff, L.mem_spSet_iff]
  have hed := L.sfpEdist_eq_edist_of_isLatencyPair hlp
  exact ⟨fun ⟨h, hl⟩ ↦ ⟨h.1, hed ▸ hl⟩,
    fun ⟨h, hl⟩ ↦ ⟨L.isFastestPath_of_isLatencyPair hlp h, hed.symm ▸ hl⟩⟩

/-- On a latency pair `(s, a)`, `σ((s, u), (a, w)) = |SP((s, u), (a, w))|`. -/
public theorem sfpVolume_eq_spVolume_of_isLatencyPair {L : LinkStream V} {u w : V} {s a : ℝ}
    (hlp : L.IsLatencyPair u w s a) : L.sfpVolume s u a w = L.spVolume s u a w := by
  rw [sfpVolume_eq_pathSetVolume, spVolume_eq_pathSetVolume, L.sfpSet_eq_spSet_of_isLatencyPair hlp]

/-- Every non-empty path on a latency pair `(s, a)` starts at `s` and arrives at `a`. -/
public theorem startTime_arrivalTime_of_isLatencyPair {L : LinkStream V} {u w : V} {s a : ℝ}
    (hlp : L.IsLatencyPair u w s a) {p : TemporalSeq V} (hp : L.IsPath s u a w p)
    (hne : p.steps ≠ []) : p.startTime hne = s ∧ p.arrivalTime hne = a := by
  have hlen : 0 < p.steps.length := List.length_pos_of_ne_nil hne
  have h1 : s ≤ p.startTime hne := by
    simpa [TemporalSeq.startTime_eq_head, List.head_eq_getElem_zero] using (hp.2.2.2.2.1 0 hlen).1
  have h2 : p.arrivalTime hne ≤ a := by
    simpa [TemporalSeq.arrivalTime_eq_getLast, List.getLast_eq_getElem] using
      (hp.2.2.2.2.1 (p.steps.length - 1) (by omega)).2
  have hdur : p.duration = a - s := by
    have := (L.isFastestPath_of_isLatencyPair hlp hp).2
    rwa [hlp.2.2.2] at this
  rw [p.duration_eq_sub hne] at hdur
  exact ⟨by linarith, by linarith⟩

/-- Any non-empty fastest path from `(i, u)` to `(j, w)` (`i, j ∈ T`) induces a latency pair
`(p.startTime, p.arrivalTime)` inside `[i, j]` on which `p` is a valid path. -/
public theorem isLatencyPair_of_isFastestPath {L : LinkStream V} {i j : ℝ}
    (hi : i ∈ L.timeDomain) (hj : j ∈ L.timeDomain) {u w : V} {p : TemporalSeq V}
    (hp : L.IsFastestPath i u j w p) (hne : p.steps ≠ []) :
    let s' := p.startTime hne
    let a' := p.arrivalTime hne
    i ≤ s' ∧ a' ≤ j ∧ L.IsLatencyPair u w s' a' ∧ L.IsPath s' u a' w p := by
  have hlen : 0 < p.steps.length := List.length_pos_of_ne_nil hne
  let s' := p.startTime hne
  let a' := p.arrivalTime hne
  have his : i ≤ s' := by
    simpa [s', TemporalSeq.startTime_eq_head, List.head_eq_getElem_zero] using
      (hp.1.2.2.2.2.1 0 hlen).1
  have haj : a' ≤ j := by
    simpa [a', TemporalSeq.arrivalTime_eq_getLast, List.getLast_eq_getElem] using
      (hp.1.2.2.2.2.1 (p.steps.length - 1) (by omega)).2
  have hsa : s' ≤ a' := by
    have h0 := hp.1.duration_nonneg; rw [p.duration_eq_sub hne] at h0; linarith
  have hp' : L.IsPath s' u a' w p := by
    refine ⟨hsa, hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2.1, fun r hr ↦ ⟨?_, ?_⟩, hp.1.2.2.2.2.2⟩
    · have h0 : (p.steps[0]'hlen).1 = s' := by
        simp [s', TemporalSeq.startTime_eq_head, List.head_eq_getElem_zero]
      rw [← h0]; exact hp.1.2.2.2.2.2 0 r hlen hr (Nat.zero_le _)
    · have hl : (p.steps[p.steps.length - 1]'(by omega)).1 = a' := by
        simp [a', TemporalSeq.arrivalTime_eq_getLast, List.getLast_eq_getElem]
      rw [← hl]; exact hp.1.2.2.2.2.2 r (p.steps.length - 1) hr (by omega) (by omega)
  have hs_dom : s' ∈ L.timeDomain := ⟨hi.1.trans his, (hsa.trans haj).trans hj.2⟩
  have ha_dom : a' ∈ L.timeDomain := ⟨(hi.1.trans his).trans hsa, haj.trans hj.2⟩
  have hlat : L.latency s' u a' w = a' - s' := by
    apply le_antisymm (L.latency_le_sub ⟨p, hp'⟩)
    have hle := L.latency_anti ⟨p, hp'⟩ his haj
    rw [← hp.2, p.duration_eq_sub hne] at hle
    exact hle
  exact ⟨his, haj, ⟨hs_dom, ha_dom, ⟨p, hp'⟩, hlat⟩, hp'⟩

/-- If `u = w`, no shortest fastest path involves any `(t, v)` (since the unique SFP is `nil u`). -/
public theorem sfpThroughSet_eq_empty_of_eq (L : LinkStream V) (i j : ℝ) (u : V) (t : ℝ) (v : V) :
    L.sfpThroughSet i u j u t v = ∅ := by
  ext p
  rw [L.mem_sfpThroughSet_iff]
  simp only [Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨⟨hp, hdur⟩, hlen⟩ ⟨hne, _⟩
  have hnil_path : L.IsPath i u j u (TemporalSeq.nil u) :=
    ⟨hp.1, rfl, TemporalSeq.last_of_steps_nil rfl, fun _ hr ↦ by simp at hr,
      fun _ hr ↦ by simp at hr, fun _ _ h₁ _ _ ↦ by simp at h₁⟩
  have hnil_fast : L.IsFastestPath i u j u (TemporalSeq.nil u) := by
    refine ⟨hnil_path, ?_⟩
    have h0 := L.latency_nonneg ⟨p, hp⟩
    have hle := L.latency_le_duration hnil_path
    rw [TemporalSeq.duration_of_steps_nil (TemporalSeq.nil_steps u)] at hle ⊢
    linarith
  have hsfp0 : L.sfpEdist i u j u = 0 :=
    le_antisymm (L.sfpEdist_le_length hnil_fast) bot_le
  rw [hsfp0] at hlen
  have h0 : p.steps.length = 0 := Nat.cast_eq_zero.mp hlen
  exact hne (List.eq_nil_of_length_eq_zero h0)

/-- When `u = w`, every time-pair contribution `C^{ij}_{tv}(u, u)` is `0`. -/
public theorem pairContribution_self_eq_zero (L : LinkStream V) (u : V) (t : ℝ) (v : V)
    (i j : ℝ) : L.pairContribution u u t v i j = 0 := by
  classical
  unfold pairContribution
  split_ifs
  · rfl
  · unfold sfpThroughVolume
    rw [L.sfpThroughSet_eq_empty_of_eq, pathSetVolume_empty]
    by_cases hdim : Volume.zero.dim = (L.sfpVolume i u j u).dim
    · rw [Volume.div_of_eq_dim hdim]; simp
    · exact Volume.div_of_ne_dim hdim
  · rfl

/-- When `u = w`, the integrated node-pair contribution `C_{tv}(u, u)` is `0`. -/
public theorem nodePairContribution_self_eq_zero (L : LinkStream V) (u : V) (t : ℝ) (v : V) :
    L.nodePairContribution u u t v = 0 := by
  unfold nodePairContribution
  simp [L.pairContribution_self_eq_zero]

/-- Product decomposition of `SFP((s, u), (a, w), (t, v))` on any latency pair `(s, a)` with
`u ≠ w` (justifies Algorithm 4 line 701, `main.tex:700-701`). -/
public theorem sfpThroughSet_eq_concat_of_isLatencyPair {L : LinkStream V} {u w : V} (huw : u ≠ w)
    {s a : ℝ} (hlp : L.IsLatencyPair u w s a) (t : ℝ) (v : V) :
    (s ≤ t ∧ t ≤ a ∧ L.Reachable s u t v ∧ L.Reachable t v a w ∧
      L.edist s u a w = L.edist s u t v + L.edist t v a w →
      L.sfpThroughSet s u a w t v = pathConcat (L.spSet s u t v) (L.spSet t v a w)) ∧
    (¬ (s ≤ t ∧ t ≤ a ∧ L.Reachable s u t v ∧ L.Reachable t v a w ∧
      L.edist s u a w = L.edist s u t v + L.edist t v a w) →
      L.sfpThroughSet s u a w t v = ∅) := by
  have hsfp_sp := L.sfpSet_eq_spSet_of_isLatencyPair hlp
  have hmem_sfp : ∀ p, L.IsShortestFastestPath s u a w p ↔ L.IsShortestPath s u a w p := fun p ↦ by
    change p ∈ L.sfpSet s u a w ↔ p ∈ L.spSet s u a w; rw [hsfp_sp]
  have hdir_fwd : ∀ p, p ∈ L.sfpThroughSet s u a w t v →
      (s ≤ t ∧ t ≤ a ∧ L.Reachable s u t v ∧ L.Reachable t v a w ∧
        L.edist s u a w = L.edist s u t v + L.edist t v a w) ∧
      p ∈ pathConcat (L.spSet s u t v) (L.spSet t v a w) := by
    intro p ⟨hsfp, hinv⟩
    have hsp : L.IsShortestPath s u a w p := (hmem_sfp p).mp hsfp
    rcases hinv with ⟨hne, hstart | harr | ⟨r, hr, hvr, htr1, htr2⟩⟩
    · rcases hstart with ⟨ht_eq, hv_eq⟩
      have hs_eq := (L.startTime_arrivalTime_of_isLatencyPair hlp hsp.1 hne).1
      have hts : t = s := ht_eq.trans hs_eq
      have hvu : v = u := hv_eq.trans hsp.1.2.1
      subst hts hvu
      have hnil : L.IsShortestPath t v t v (TemporalSeq.nil v) :=
        ⟨⟨le_rfl, rfl, TemporalSeq.last_of_steps_nil rfl, fun _ h ↦ by simp at h,
          fun _ h ↦ by simp at h, fun _ _ h₁ _ _ ↦ by simp at h₁⟩,
          by simp [TemporalSeq.length_eq_steps_length, L.edist_self_eq_snapshot_edist]⟩
      refine ⟨⟨le_rfl, hlp.le, ⟨_, hnil.1⟩, hlp.2.2.1, by simp [L.edist_self_eq_snapshot_edist]⟩,
        mem_pathConcat_iff.mpr ⟨TemporalSeq.nil v, hnil, p, hsp,
          (TemporalSeq.last_of_steps_nil rfl).trans hsp.1.2.1.symm,
          TemporalSeq.ext hsp.1.2.1 rfl⟩⟩
    · rcases harr with ⟨ht_eq, hv_eq⟩
      have ha_eq := (L.startTime_arrivalTime_of_isLatencyPair hlp hsp.1 hne).2
      have hta : t = a := ht_eq.trans ha_eq
      have hvw : v = w := hv_eq.trans hsp.1.2.2.1
      subst hta hvw
      have hnil : L.IsShortestPath t v t v (TemporalSeq.nil v) :=
        ⟨⟨le_rfl, rfl, TemporalSeq.last_of_steps_nil rfl, fun _ h ↦ by simp at h,
          fun _ h ↦ by simp at h, fun _ _ h₁ _ _ ↦ by simp at h₁⟩,
          by simp [TemporalSeq.length_eq_steps_length, L.edist_self_eq_snapshot_edist]⟩
      refine ⟨⟨hlp.le, le_rfl, hlp.2.2.1, ⟨_, hnil.1⟩, by simp [L.edist_self_eq_snapshot_edist]⟩,
        mem_pathConcat_iff.mpr ⟨p, hsp, TemporalSeq.nil v, hnil, hsp.1.2.2.1,
          TemporalSeq.ext rfl (List.append_nil _).symm⟩⟩
    · have hst : s ≤ t := ((hsp.1.2.2.2.2.1 r (by omega)).1).trans htr1
      have hta : t ≤ a := htr2.trans (hsp.1.2.2.2.2.1 (r + 1) hr).2
      have hr1_le : r + 1 ≤ p.steps.length := Nat.le_of_lt hr
      have hvr' : p.vertex (r + 1) = v := by rw [p.vertex_succ (by omega)]; exact hvr.symm
      have htake : L.IsPath s u t v (p.take (r + 1)) := by
        have h := hsp.1.take hr1_le hst fun m hm hml ↦
          (hsp.1.2.2.2.2.2 m r hm (by omega) (by omega)).trans htr1
        rwa [hvr'] at h
      have hdrop : L.IsPath t v a w (p.drop (r + 1)) := by
        have h := hsp.1.drop hr1_le hta fun m hm hml ↦
          htr2.trans (hsp.1.2.2.2.2.2 (r + 1) m hr hm hml)
        rwa [hvr'] at h
      have hd1 : L.edist s u t v ≤ (p.take (r + 1)).length := L.edist_le_length htake
      have hd2 : L.edist t v a w ≤ (p.drop (r + 1)).length := L.edist_le_length hdrop
      have hsum : ((p.take (r + 1)).length : ℕ∞) + ((p.drop (r + 1)).length : ℕ∞) =
          L.edist s u a w := by
        rw [← Nat.cast_add, ← TemporalSeq.length_append, p.append_take_drop (r + 1), hsp.2]
      have htri : L.edist s u a w ≤ L.edist s u t v + L.edist t v a w :=
        L.edist_triangle s t a u v w
      have h1_eq : ((p.take (r + 1)).length : ℕ∞) = L.edist s u t v := by
        apply le_antisymm _ hd1
        by_contra hlt; push Not at hlt
        have hlt_s := ENat.add_lt_add_of_lt_of_le
          (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hd2) hlt hd2
        rw [hsum] at hlt_s
        exact not_lt_of_ge htri hlt_s
      have h2_eq : ((p.drop (r + 1)).length : ℕ∞) = L.edist t v a w := by
        apply le_antisymm _ hd2
        by_contra hlt; push Not at hlt
        have hlt_s := ENat.add_lt_add_of_le_of_lt
          (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hd1) hd1 hlt
        rw [hsum] at hlt_s
        exact not_lt_of_ge htri hlt_s
      have hd_eq : L.edist s u a w = L.edist s u t v + L.edist t v a w := by
        rw [← h1_eq, ← h2_eq, hsum]
      refine ⟨⟨hst, hta, ⟨_, htake⟩, ⟨_, hdrop⟩, hd_eq⟩,
        mem_pathConcat_iff.mpr ⟨p.take (r + 1), ⟨htake, h1_eq⟩, p.drop (r + 1), ⟨hdrop, h2_eq⟩,
          by rw [p.last_take hr1_le, p.drop_head], (p.append_take_drop (r + 1)).symm⟩⟩
  constructor
  · intro hcond
    rcases hcond with ⟨hst, hta, hru, hrw, hd_eq⟩
    ext p
    constructor
    · exact fun hp ↦ (hdir_fwd p hp).2
    · intro hp
      rcases mem_pathConcat_iff.mp hp with ⟨p₁, hp₁, p₂, hp₂, _, rfl⟩
      have hpath : L.IsPath s u a w (p₁.append p₂) := hp₁.1.append hp₂.1
      have hsp : L.IsShortestPath s u a w (p₁.append p₂) :=
        ⟨hpath, by rw [TemporalSeq.length_append, Nat.cast_add, hp₁.2, hp₂.2, hd_eq]⟩
      have hne : (p₁.append p₂).steps ≠ [] := by
        intro hnil
        have : u = w := by
          have := hpath.2.2.1; rw [(p₁.append p₂).last_of_steps_nil hnil, hpath.2.1] at this
          exact this
        exact huw this
      have hinv : (p₁.append p₂).Involves t v := by
        refine ⟨hne, ?_⟩
        by_cases h1 : p₁.steps = []
        · left
          have hvu : v = u := by
            have := hp₁.1.2.2.1; rw [p₁.last_of_steps_nil h1, hp₁.1.2.1] at this; exact this.symm
          have hts : t = s := by
            have hmin := (L.isLatencyPair_iff_minimal_window u w s a).mp hlp
            exact (hmin.2.2.2 t a hst le_rfl (hvu ▸ hrw)).1
          have hst_eq := (L.startTime_arrivalTime_of_isLatencyPair hlp hpath hne).1
          exact ⟨hts.trans hst_eq.symm, hvu.trans hpath.2.1.symm⟩
        · by_cases h2 : p₂.steps = []
          · right; left
            have hvw : v = w := by
              have := hp₂.1.2.2.1; rw [p₂.last_of_steps_nil h2, hp₂.1.2.1] at this; exact this
            have hta_eq : t = a := by
              have hmin := (L.isLatencyPair_iff_minimal_window u w s a).mp hlp
              exact (hmin.2.2.2 s t le_rfl hta (hvw ▸ hru)).2
            have ha_eq := (L.startTime_arrivalTime_of_isLatencyPair hlp hpath hne).2
            exact ⟨hta_eq.trans ha_eq.symm, hvw.trans hpath.2.2.1.symm⟩
          · right; right
            have h1pos : 0 < p₁.steps.length := List.length_pos_of_ne_nil h1
            have h2pos : 0 < p₂.steps.length := List.length_pos_of_ne_nil h2
            refine ⟨p₁.steps.length - 1, by simp [TemporalSeq.append_steps]; omega, ?_, ?_, ?_⟩
            · simp only [TemporalSeq.append_steps,
                List.getElem_append_left (show p₁.steps.length - 1 < p₁.steps.length by omega)]
              have := hp₁.1.2.2.1
              rw [p₁.last_of_steps_ne_nil h1, List.getLast_eq_getElem] at this
              exact this.symm
            · simp only [TemporalSeq.append_steps,
                List.getElem_append_left (show p₁.steps.length - 1 < p₁.steps.length by omega)]
              exact (hp₁.1.2.2.2.2.1 (p₁.steps.length - 1) (by omega)).2
            · have hidx : p₁.steps.length - 1 + 1 = p₁.steps.length := by omega
              simp only [TemporalSeq.append_steps, hidx, List.getElem_append_right le_rfl,
                Nat.sub_self]
              exact (hp₂.1.2.2.2.2.1 0 h2pos).1
      exact ⟨(hmem_sfp _).mpr hsp, hinv⟩
  · intro hnot
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    exact fun hp ↦ hnot (hdir_fwd p hp).1

/-- Volume formula for `SFP((s, u), (a, w), (t, v))` on a latency pair `(s, a)` with `u ≠ w`:
equals `|SP((s, u), (t, v))| ⊠ |SP((t, v), (a, w))|` when the four Algorithm 4 conditions hold,
and `Volume.zero` otherwise (`main.tex:700-701`). -/
public theorem sfpThroughVolume_eq_mul_of_isLatencyPair {L : LinkStream V} {u w : V} (huw : u ≠ w)
    {s a : ℝ} (hlp : L.IsLatencyPair u w s a) (t : ℝ) (v : V) :
    (s ≤ t ∧ t ≤ a ∧ L.Reachable s u t v ∧ L.Reachable t v a w ∧
      L.edist s u a w = L.edist s u t v + L.edist t v a w →
      L.sfpThroughVolume s u a w t v = (L.spVolume s u t v).mul (L.spVolume t v a w)) ∧
    (¬ (s ≤ t ∧ t ≤ a ∧ L.Reachable s u t v ∧ L.Reachable t v a w ∧
      L.edist s u a w = L.edist s u t v + L.edist t v a w) →
      L.sfpThroughVolume s u a w t v = Volume.zero) := by
  have ⟨h1, h2⟩ := L.sfpThroughSet_eq_concat_of_isLatencyPair huw hlp t v
  constructor
  · intro hcond
    have hdu : L.edist s u t v ≠ ⊤ := (L.edist_ne_top_iff_reachable s u t v).mpr hcond.2.2.1
    have hres := pathSetVolume_concat
      (L.sp_isFiniteDisjointUnion_slidingSet s u t v)
      (L.sp_isFiniteDisjointUnion_slidingSet t v a w)
      (L.edist s u t v).toNat v t
      (fun p hp ↦ by
        have : (p.steps.length : ℕ∞) = ((L.edist s u t v).toNat : ℕ∞) := by
          rw [ENat.natCast_toNat hdu]; exact hp.2
        exact Nat.cast_injective this)
      (fun p hp ↦ hp.1.2.2.1)
      (fun q hq ↦ hq.1.2.1)
      (fun p hp r hr ↦ (hp.1.2.2.2.2.1 r hr).2)
      (fun q hq r hr ↦ (hq.1.2.2.2.2.1 r hr).1)
    unfold sfpThroughVolume
    rw [h1 hcond, hres.2]
    rfl
  · intro hnot
    unfold sfpThroughVolume
    rw [h2 hnot, pathSetVolume_empty]

/-- On a latency pair `(s, a)` with `u ≠ w`, `sfpThroughVolume s u a w t v` has strictly positive
size iff the four Algorithm 4 conditions hold. -/
public theorem sfpThroughVolume_ne_zero_iff {L : LinkStream V} {u w : V} (huw : u ≠ w)
    {s a : ℝ} (hlp : L.IsLatencyPair u w s a) (t : ℝ) (v : V) :
    L.sfpThroughVolume s u a w t v ≠ Volume.zero ↔
      s ≤ t ∧ t ≤ a ∧ L.Reachable s u t v ∧ L.Reachable t v a w ∧
      L.edist s u a w = L.edist s u t v + L.edist t v a w := by
  have ⟨h1, h2⟩ := L.sfpThroughVolume_eq_mul_of_isLatencyPair huw hlp t v
  constructor
  · intro hne
    by_contra hnot
    exact hne (h2 hnot)
  · intro hcond
    rw [h1 hcond]
    have hp1 : 0 < (L.spVolume s u t v).size := by
      refine pathSetVolume_size_pos_of_nonempty (L.sp_isFiniteDisjointUnion_slidingSet s u t v) ?_
      obtain ⟨p, hp, hl⟩ := L.exists_path_length_eq_edist hcond.2.2.1
      exact ⟨p, hp, hl⟩
    have hp2 : 0 < (L.spVolume t v a w).size := by
      refine pathSetVolume_size_pos_of_nonempty (L.sp_isFiniteDisjointUnion_slidingSet t v a w) ?_
      obtain ⟨q, hq, hl⟩ := L.exists_path_length_eq_edist hcond.2.2.2.1
      exact ⟨q, hq, hl⟩
    have hmul_pos : 0 < ((L.spVolume s u t v).mul (L.spVolume t v a w)).size := by
      rw [Volume.mul_of_ne_zero (ne_of_gt hp1) (ne_of_gt hp2)]
      exact mul_pos hp1 hp2
    intro h0
    rw [h0] at hmul_pos
    exact lt_irrefl _ hmul_pos

/-! ### Lemma 3 (`lem:uniquelatsfp`, `main.tex:496-503`) -/

/-- Strong form of Lemma 3 (`main.tex:496-503, 744`): there is at most one latency pair `(s, a)`
from `u` to `w` satisfying `(s, u) ⟶ (t, v)` and `(t, v) ⟶ (a, w)`. -/
public theorem unique_latencyPair_through {L : LinkStream V} {u w : V} {t : ℝ} {v : V}
    {s a s' a' : ℝ}
    (hlp : L.IsLatencyPair u w s a) (hlp' : L.IsLatencyPair u w s' a')
    (hru : L.Reachable s u t v) (hrw : L.Reachable t v a w)
    (hru' : L.Reachable s' u t v) (hrw' : L.Reachable t v a' w) :
    (s, a) = (s', a') := by
  by_contra hne
  rcases isLatencyPair_strict_order hlp hlp' hne with ⟨hs, ha⟩ | ⟨hs, ha⟩
  · have hr_short : L.Reachable s' u a w := hru'.trans hrw
    have hmin := (L.isLatencyPair_iff_minimal_window u w s a).mp hlp
    have := hmin.2.2.2 s' a (le_of_lt hs) le_rfl hr_short
    linarith
  · have hr_short : L.Reachable s u a' w := hru.trans hrw'
    have hmin := (L.isLatencyPair_iff_minimal_window u w s' a').mp hlp'
    have := hmin.2.2.2 s a' (le_of_lt hs) le_rfl hr_short
    linarith

/-- Lemma 3 (`lem:uniquelatsfp`, `main.tex:496-503`): there is at most one latency pair from `u` to
`w` with non-zero contribution to `(t, v)`. -/
public theorem unique_latencyPair_nonzero_contribution {L : LinkStream V} {u w : V} {t : ℝ} {v : V}
    {s a s' a' : ℝ}
    (hlp : L.IsLatencyPair u w s a) (hlp' : L.IsLatencyPair u w s' a')
    (h1 : L.pairContribution u w t v s a ≠ 0) (h2 : L.pairContribution u w t v s' a' ≠ 0) :
    (s, a) = (s', a') := by
  have huw : u ≠ w := by
    intro heq; subst heq; exact h1 (L.pairContribution_self_eq_zero u t v s a)
  have hvol_ne : ∀ {x y : ℝ}, L.IsLatencyPair u w x y →
      L.pairContribution u w t v x y ≠ 0 → L.sfpThroughVolume x u y w t v ≠ Volume.zero := by
    intro x y _ hc h0
    apply hc
    classical
    unfold pairContribution
    split_ifs
    · rfl
    · rw [h0]
      by_cases hd : Volume.zero.dim = (L.sfpVolume x u y w).dim
      · rw [Volume.div_of_eq_dim hd]; simp
      · exact Volume.div_of_ne_dim hd
    · rfl
  have c1 := (L.sfpThroughVolume_ne_zero_iff huw hlp t v).mp (hvol_ne hlp h1)
  have c2 := (L.sfpThroughVolume_ne_zero_iff huw hlp' t v).mp (hvol_ne hlp' h2)
  exact L.unique_latencyPair_through hlp hlp' c1.2.2.1 c1.2.2.2.1 c2.2.2.1 c2.2.2.2.1

/-! ### Extremal times `S` and `A` and Lemma 4 (`lem:minsmina`, `main.tex:507-537`) -/

/-- A latency pair `(s', a')` strictly dominates `(s, a)` if it has strictly smaller duration, or
equal duration and strictly smaller shortest-path distance (`main.tex:508, 532`). -/
@[expose]
public def StrictlyBetterPair (L : LinkStream V) (u w : V) (s a s' a' : ℝ) : Prop :=
  a' - s' < a - s ∨ (a' - s' = a - s ∧ L.edist s' u a' w < L.edist s u a w)

/-- Finite set of left barrier times `≤ s` defining `S` (`main.tex:508, 562-582`). -/
private noncomputable def leftBarriers (L : LinkStream V) (u w : V) (s a : ℝ) : Finset ℝ :=
  let _ : DecidablePred fun p : ℝ × ℝ ↦
      p.1 < s ∧ L.StrictlyBetterPair u w s a p.1 p.2 := Classical.decPred _
  let _ : DecidablePred fun p : ℝ × ℝ ↦
      p.1 < s ∧ p.1 = p.2 ∧ L.edist p.1 u p.2 w = L.edist s u a w ∧
      (L.snapshotLeft p.1).edist u w = L.edist s u a w := Classical.decPred _
  let _ : Decidable (s = a ∧ (L.snapshotLeft s).edist u w = L.edist s u a w) :=
    Classical.propDecidable _
  let better := ((L.latencyList u w).toFinset.filter fun p ↦
    p.1 < s ∧ L.StrictlyBetterPair u w s a p.1 p.2).image Prod.fst
  let instLeft := ((L.latencyList u w).toFinset.filter fun p ↦
    p.1 < s ∧ p.1 = p.2 ∧ L.edist p.1 u p.2 w = L.edist s u a w ∧
    (L.snapshotLeft p.1).edist u w = L.edist s u a w).image Prod.fst
  let selfSet : Finset ℝ :=
    if s = a ∧ (L.snapshotLeft s).edist u w = L.edist s u a w then {s} else ∅
  insert L.alpha (selfSet ∪ (better ∪ instLeft))

/-- Finite set of right barrier times `≥ a` defining `A` (`main.tex:508, 685-691`). -/
private noncomputable def rightBarriers (L : LinkStream V) (u w : V) (s a : ℝ) : Finset ℝ :=
  let _ : DecidablePred fun p : ℝ × ℝ ↦
      a < p.2 ∧ L.StrictlyBetterPair u w s a p.1 p.2 := Classical.decPred _
  let _ : DecidablePred fun p : ℝ × ℝ ↦
      a < p.2 ∧ p.1 = p.2 ∧ L.edist p.1 u p.2 w = L.edist s u a w ∧
      (L.snapshotRight p.2).edist u w = L.edist s u a w := Classical.decPred _
  let _ : Decidable (s = a ∧ (L.snapshotRight a).edist u w = L.edist s u a w) :=
    Classical.propDecidable _
  let better := ((L.latencyList u w).toFinset.filter fun p ↦
    a < p.2 ∧ L.StrictlyBetterPair u w s a p.1 p.2).image Prod.snd
  let instRight := ((L.latencyList u w).toFinset.filter fun p ↦
    a < p.2 ∧ p.1 = p.2 ∧ L.edist p.1 u p.2 w = L.edist s u a w ∧
    (L.snapshotRight p.2).edist u w = L.edist s u a w).image Prod.snd
  let selfSet : Finset ℝ :=
    if s = a ∧ (L.snapshotRight a).edist u w = L.edist s u a w then {a} else ∅
  insert L.omega (selfSet ∪ (better ∪ instRight))

/-- Left extremal time `S` for a latency pair `(s, a)` (`main.tex:507-509`). -/
public noncomputable def contribLeftBound (L : LinkStream V) (u w : V) (s a : ℝ) : ℝ :=
  (L.leftBarriers u w s a).max' (Finset.insert_nonempty _ _)

/-- Right extremal time `A` for a latency pair `(s, a)` (`main.tex:507-509`). -/
public noncomputable def contribRightBound (L : LinkStream V) (u w : V) (s a : ℝ) : ℝ :=
  (L.rightBarriers u w s a).min' (Finset.insert_nonempty _ _)

/-- `L.alpha ≤ S ≤ s` whenever `s ∈ L.timeDomain`. -/
public theorem contribLeftBound_bounds (L : LinkStream V) (u w : V) (s a : ℝ)
    (hs : s ∈ L.timeDomain) :
    L.alpha ≤ L.contribLeftBound u w s a ∧ L.contribLeftBound u w s a ≤ s := by
  classical
  constructor
  · exact Finset.le_max' _ L.alpha (Finset.mem_insert_self _ _)
  · refine Finset.max'_le _ _ _ fun x hx ↦ ?_
    simp only [leftBarriers, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, List.mem_toFinset] at hx
    rcases hx with rfl | hself | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact hs.1
    · split_ifs at hself
      · rw [Finset.mem_singleton.mp hself]
      · simp at hself
    · exact le_of_lt hp.2.1
    · exact le_of_lt hp.2.1

/-- `a ≤ A ≤ L.omega` whenever `a ∈ L.timeDomain`. -/
public theorem contribRightBound_bounds (L : LinkStream V) (u w : V) (s a : ℝ)
    (ha : a ∈ L.timeDomain) :
    a ≤ L.contribRightBound u w s a ∧ L.contribRightBound u w s a ≤ L.omega := by
  classical
  constructor
  · refine Finset.le_min' _ _ _ fun x hx ↦ ?_
    simp only [rightBarriers, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, List.mem_toFinset] at hx
    rcases hx with rfl | hself | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact ha.2
    · split_ifs at hself
      · rw [Finset.mem_singleton.mp hself]
      · simp at hself
    · exact le_of_lt hp.2.1
    · exact le_of_lt hp.2.1
  · exact Finset.min'_le _ L.omega (Finset.mem_insert_self _ _)

/-- Any strictly better pair in `L.latencyList u w` with `p.1 < s` has `p.1 ≤ S`. -/
public theorem le_contribLeftBound_of_strictlyBetter (L : LinkStream V) {u w : V} {s a : ℝ}
    {p : ℝ × ℝ} (hp : p ∈ L.latencyList u w) (hlt : p.1 < s)
    (hbet : L.StrictlyBetterPair u w s a p.1 p.2) :
    p.1 ≤ L.contribLeftBound u w s a := by
  classical
  refine Finset.le_max' _ p.1 ?_
  simp only [leftBarriers, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, List.mem_toFinset]
  right; right; left
  exact ⟨p, ⟨hp, hlt, hbet⟩, rfl⟩

/-- Any left-continuum instantaneous barrier `(p.1, p.1) ∈ L.latencyList u w` with `p.1 < s`
has `p.1 ≤ S`. -/
public theorem le_contribLeftBound_of_instLeft (L : LinkStream V) {u w : V} {s a : ℝ}
    {p : ℝ × ℝ} (hp : p ∈ L.latencyList u w) (hlt : p.1 < s) (heq : p.1 = p.2)
    (hed : L.edist p.1 u p.2 w = L.edist s u a w)
    (hleft : (L.snapshotLeft p.1).edist u w = L.edist s u a w) :
    p.1 ≤ L.contribLeftBound u w s a := by
  classical
  refine Finset.le_max' _ p.1 ?_
  simp only [leftBarriers, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, List.mem_toFinset]
  right; right; right
  exact ⟨p, ⟨hp, hlt, heq, hed, hleft⟩, rfl⟩

/-- If `s = a` and `d^-_s(u, w) = d((s, u), (a, w))`, then `S = s`. -/
public theorem contribLeftBound_eq_self_of_inst (L : LinkStream V) {u w : V} {s a : ℝ}
    (hs : s ∈ L.timeDomain) (hsa : s = a)
    (hleft : (L.snapshotLeft s).edist u w = L.edist s u a w) :
    L.contribLeftBound u w s a = s := by
  classical
  refine le_antisymm (L.contribLeftBound_bounds u w s a hs).2 (Finset.le_max' _ s ?_)
  simp only [leftBarriers, Finset.mem_insert, Finset.mem_union]
  right; left
  split_ifs with h
  · exact Finset.mem_singleton_self _
  · exact absurd ⟨hsa, hleft⟩ h

/-- Characterization of the attaining element `S = L.contribLeftBound u w s a`. -/
public theorem contribLeftBound_cases (L : LinkStream V) (u w : V) (s a : ℝ) :
    let S := L.contribLeftBound u w s a
    S = L.alpha ∨
    (s = a ∧ (L.snapshotLeft s).edist u w = L.edist s u a w ∧ S = s) ∨
    (∃ p ∈ L.latencyList u w, p.1 = S ∧ p.1 < s ∧ L.StrictlyBetterPair u w s a p.1 p.2) ∨
    (∃ p ∈ L.latencyList u w, p.1 = S ∧ p.1 < s ∧ p.1 = p.2 ∧
      L.edist p.1 u p.2 w = L.edist s u a w ∧
      (L.snapshotLeft p.1).edist u w = L.edist s u a w) := by
  classical
  have hmem : L.contribLeftBound u w s a ∈ L.leftBarriers u w s a := Finset.max'_mem _ _
  simp only [leftBarriers, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, List.mem_toFinset] at hmem
  rcases hmem with hα | hself | ⟨p, hp, hp1⟩ | ⟨p, hp, hp1⟩
  · exact Or.inl hα
  · split_ifs at hself with hsc
    · exact Or.inr (Or.inl ⟨hsc.1, hsc.2, Finset.mem_singleton.mp hself⟩)
    · simp at hself
  · exact Or.inr (Or.inr (Or.inl ⟨p, hp.1, hp1, hp.2.1, hp.2.2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨p, hp.1, hp1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩))

/-- Any strictly better pair in `L.latencyList u w` with `a < p.2` has `A ≤ p.2`. -/
public theorem contribRightBound_le_of_strictlyBetter (L : LinkStream V) {u w : V} {s a : ℝ}
    {p : ℝ × ℝ} (hp : p ∈ L.latencyList u w) (hlt : a < p.2)
    (hbet : L.StrictlyBetterPair u w s a p.1 p.2) :
    L.contribRightBound u w s a ≤ p.2 := by
  classical
  refine Finset.min'_le _ p.2 ?_
  simp only [rightBarriers, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, List.mem_toFinset]
  right; right; left
  exact ⟨p, ⟨hp, hlt, hbet⟩, rfl⟩

/-- Any right-continuum instantaneous barrier `(p.2, p.2) ∈ L.latencyList u w` with `a < p.2`
has `A ≤ p.2`. -/
public theorem contribRightBound_le_of_instRight (L : LinkStream V) {u w : V} {s a : ℝ}
    {p : ℝ × ℝ} (hp : p ∈ L.latencyList u w) (hlt : a < p.2) (heq : p.1 = p.2)
    (hed : L.edist p.1 u p.2 w = L.edist s u a w)
    (hright : (L.snapshotRight p.2).edist u w = L.edist s u a w) :
    L.contribRightBound u w s a ≤ p.2 := by
  classical
  refine Finset.min'_le _ p.2 ?_
  simp only [rightBarriers, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, List.mem_toFinset]
  right; right; right
  exact ⟨p, ⟨hp, hlt, heq, hed, hright⟩, rfl⟩

/-- If `s = a` and `d^+_a(u, w) = d((s, u), (a, w))`, then `A = a`. -/
public theorem contribRightBound_eq_self_of_inst (L : LinkStream V) {u w : V} {s a : ℝ}
    (ha : a ∈ L.timeDomain) (hsa : s = a)
    (hright : (L.snapshotRight a).edist u w = L.edist s u a w) :
    L.contribRightBound u w s a = a := by
  classical
  refine le_antisymm (Finset.min'_le _ a ?_) (L.contribRightBound_bounds u w s a ha).1
  simp only [rightBarriers, Finset.mem_insert, Finset.mem_union]
  right; left
  split_ifs with h
  · exact Finset.mem_singleton_self _
  · exact absurd ⟨hsa, hright⟩ h

/-- Characterization of the attaining element `A = L.contribRightBound u w s a`. -/
public theorem contribRightBound_cases (L : LinkStream V) (u w : V) (s a : ℝ) :
    let A := L.contribRightBound u w s a
    A = L.omega ∨
    (s = a ∧ (L.snapshotRight a).edist u w = L.edist s u a w ∧ A = a) ∨
    (∃ p ∈ L.latencyList u w, p.2 = A ∧ a < p.2 ∧ L.StrictlyBetterPair u w s a p.1 p.2) ∨
    (∃ p ∈ L.latencyList u w, p.2 = A ∧ a < p.2 ∧ p.1 = p.2 ∧
      L.edist p.1 u p.2 w = L.edist s u a w ∧
      (L.snapshotRight p.2).edist u w = L.edist s u a w) := by
  classical
  have hmem : L.contribRightBound u w s a ∈ L.rightBarriers u w s a := Finset.min'_mem _ _
  simp only [rightBarriers, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, List.mem_toFinset] at hmem
  rcases hmem with hω | hself | ⟨p, hp, hp2⟩ | ⟨p, hp, hp2⟩
  · exact Or.inl hω
  · split_ifs at hself with hsc
    · exact Or.inr (Or.inl ⟨hsc.1, hsc.2, Finset.mem_singleton.mp hself⟩)
    · simp at hself
  · exact Or.inr (Or.inr (Or.inl ⟨p, hp.1, hp2, hp.2.1, hp.2.2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨p, hp.1, hp2, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩))

/-- At a non-event time `t ∉ L.eventTimes`, `snapshotLeft t = snapshot t`. -/
public theorem snapshotLeft_eq_snapshot_of_not_mem (L : LinkStream V) {t : ℝ}
    (ht : t ∉ L.eventTimes) : L.snapshotLeft t = L.snapshot t := by
  apply le_antisymm (L.snapshotLeft_le_snapshot t)
  intro x y hadj
  rcases (L.snapshot_adj_iff t x y).mp hadj with ⟨I, hI, hlo, hhi⟩
  have hlo_ev : I.lo ∈ L.eventTimes := (L.mem_eventTimes_iff _).mpr ⟨_, I, hI, Or.inl rfl⟩
  have hlo_lt : I.lo < t := lt_of_le_of_ne hlo (fun h ↦ ht (h ▸ hlo_ev))
  obtain ⟨ε, hε, hεeq⟩ := L.exists_pos_snapshot_eq_snapshotLeft t
  let τ := (max I.lo (t - ε) + t) / 2
  have hm : max I.lo (t - ε) < t := max_lt hlo_lt (by linarith)
  have hτ1 : t - ε < τ := by dsimp only [τ]; linarith [le_max_right I.lo (t - ε)]
  have hτ2 : τ < t := by dsimp only [τ]; linarith
  have hτ_lo : I.lo ≤ τ := by dsimp only [τ]; linarith [le_max_left I.lo (t - ε)]
  rw [← hεeq τ hτ1 hτ2, L.snapshot_adj_iff]
  exact ⟨I, hI, hτ_lo, (le_of_lt hτ2).trans hhi⟩

/-- At a non-event time `t ∉ L.eventTimes`, `snapshotRight t = snapshot t`. -/
public theorem snapshotRight_eq_snapshot_of_not_mem (L : LinkStream V) {t : ℝ}
    (ht : t ∉ L.eventTimes) : L.snapshotRight t = L.snapshot t := by
  apply le_antisymm (L.snapshotRight_le_snapshot t)
  intro x y hadj
  rcases (L.snapshot_adj_iff t x y).mp hadj with ⟨I, hI, hlo, hhi⟩
  have hhi_ev : I.hi ∈ L.eventTimes := (L.mem_eventTimes_iff _).mpr ⟨_, I, hI, Or.inr rfl⟩
  have hhi_gt : t < I.hi := lt_of_le_of_ne hhi (fun h ↦ ht (h.symm ▸ hhi_ev))
  obtain ⟨ε, hε, hεeq⟩ := L.exists_pos_snapshot_eq_snapshotRight t
  let τ := (t + min I.hi (t + ε)) / 2
  have hm : t < min I.hi (t + ε) := lt_min hhi_gt (by linarith)
  have hτ1 : t < τ := by dsimp only [τ]; linarith
  have hτ2 : τ < t + ε := by dsimp only [τ]; linarith [min_le_right I.hi (t + ε)]
  have hτ_hi : τ ≤ I.hi := by dsimp only [τ]; linarith [min_le_left I.hi (t + ε)]
  rw [← hεeq τ hτ1 hτ2, L.snapshot_adj_iff]
  exact ⟨I, hI, hlo.trans (le_of_lt hτ1), hτ_hi⟩

/-- Helper: if `x ∈ T` is not an event time and `u ≠ w`, `G_x` coincides with `G^-_e` for the
minimal event time `e > x` (when `G_x.Reachable u w`). -/
private theorem exists_event_gt_snapshotLeft_eq {L : LinkStream V} {u w : V} (huw : u ≠ w)
    {x : ℝ} (hx_not : x ∉ L.eventTimes) (hreach : (L.snapshot x).Reachable u w) :
    ∃ e ∈ L.eventTimes, x < e ∧ (∀ y ∈ L.eventTimes, x < y → e ≤ y) ∧
      L.snapshot x = L.snapshotLeft e := by
  classical
  obtain ⟨q⟩ := hreach
  have hpos : 0 < q.length := by
    by_contra h0; push Not at h0
    exact huw (SimpleGraph.Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero h0))
  have hadj0 : (L.snapshot x).Adj u (q.getVert 1) := by
    simpa [SimpleGraph.Walk.getVert_zero] using q.adj_getVert_succ hpos
  rcases (L.snapshot_adj_iff x u (q.getVert 1)).mp hadj0 with ⟨I, hI, _, hxhi⟩
  have hhi_ev : I.hi ∈ L.eventTimes := (L.mem_eventTimes_iff _).mpr ⟨_, I, hI, Or.inr rfl⟩
  have hx_lt_hi : x < I.hi := lt_of_le_of_ne hxhi (fun h ↦ hx_not (h ▸ hhi_ev))
  let above := L.eventTimes.filter fun e ↦ x < e
  have hane : above.Nonempty := ⟨I.hi, Finset.mem_filter.mpr ⟨hhi_ev, hx_lt_hi⟩⟩
  let e := above.min' hane
  have he_ev : e ∈ L.eventTimes := (Finset.mem_filter.mp (Finset.min'_mem above hane)).1
  have hx_lt_e : x < e := (Finset.mem_filter.mp (Finset.min'_mem above hane)).2
  have hmin : ∀ y ∈ L.eventTimes, x < y → e ≤ y := fun y hy hxy ↦
    Finset.min'_le above y (Finset.mem_filter.mpr ⟨hy, hxy⟩)
  have hno : ∀ y ∈ L.eventTimes, ¬ (x < y ∧ y < e) := fun y hy ⟨h1, h2⟩ ↦
    not_le_of_gt h2 (hmin y hy h1)
  obtain ⟨ε, hε_pos, hε_eq⟩ := L.exists_pos_snapshot_eq_snapshotLeft e
  let τ := max x (e - ε / 2)
  have hτ_gt : e - ε < τ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hτ_lt : τ < e := max_lt hx_lt_e (by linarith)
  have hτ_snap : L.snapshot τ = L.snapshotLeft e := hε_eq τ hτ_gt hτ_lt
  have hxt : L.snapshot x = L.snapshot τ := by
    ext a b
    simp only [L.snapshot_adj_iff]
    constructor
    · rintro ⟨J, hJ, hlo, hhi⟩
      have hhi_e : J.hi ∈ L.eventTimes := (L.mem_eventTimes_iff _).mpr ⟨_, J, hJ, Or.inr rfl⟩
      have hne : x ≠ J.hi := fun h ↦ hx_not (h ▸ hhi_e)
      have hlt : x < J.hi := lt_of_le_of_ne hhi hne
      have he_le : e ≤ J.hi := hmin J.hi hhi_e hlt
      exact ⟨J, hJ, hlo.trans (le_max_left _ _), (le_of_lt hτ_lt).trans he_le⟩
    · rintro ⟨J, hJ, hlo, hhi⟩
      have hlo_e : J.lo ∈ L.eventTimes := (L.mem_eventTimes_iff _).mpr ⟨_, J, hJ, Or.inl rfl⟩
      have hlo_le : J.lo ≤ x := by
        by_contra hgt; push Not at hgt
        exact hno J.lo hlo_e ⟨hgt, lt_of_le_of_lt hlo hτ_lt⟩
      exact ⟨J, hJ, hlo_le, (le_max_left x _).trans hhi⟩
  exact ⟨e, he_ev, hx_lt_e, hmin, hxt.trans hτ_snap⟩

/-- Dual helper: if `x ∈ T` is not an event time and `u ≠ w`, `G_x` coincides with `G^+_e` for the
maximal event time `e < x` (when `G_x.Reachable u w`). -/
private theorem exists_event_lt_snapshotRight_eq {L : LinkStream V} {u w : V} (huw : u ≠ w)
    {x : ℝ} (hx_not : x ∉ L.eventTimes) (hreach : (L.snapshot x).Reachable u w) :
    ∃ e ∈ L.eventTimes, e < x ∧ (∀ y ∈ L.eventTimes, y < x → y ≤ e) ∧
      L.snapshot x = L.snapshotRight e := by
  classical
  obtain ⟨q⟩ := hreach
  have hpos : 0 < q.length := by
    by_contra h0; push Not at h0
    exact huw (SimpleGraph.Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero h0))
  have hadj0 : (L.snapshot x).Adj u (q.getVert 1) := by
    simpa [SimpleGraph.Walk.getVert_zero] using q.adj_getVert_succ hpos
  rcases (L.snapshot_adj_iff x u (q.getVert 1)).mp hadj0 with ⟨I, hI, hlo, _⟩
  have hlo_ev : I.lo ∈ L.eventTimes := (L.mem_eventTimes_iff _).mpr ⟨_, I, hI, Or.inl rfl⟩
  have hlo_lt_x : I.lo < x := lt_of_le_of_ne hlo (fun h ↦ hx_not (h.symm ▸ hlo_ev))
  let below := L.eventTimes.filter fun e ↦ e < x
  have hbne : below.Nonempty := ⟨I.lo, Finset.mem_filter.mpr ⟨hlo_ev, hlo_lt_x⟩⟩
  let e := below.max' hbne
  have he_ev : e ∈ L.eventTimes := (Finset.mem_filter.mp (Finset.max'_mem below hbne)).1
  have he_lt_x : e < x := (Finset.mem_filter.mp (Finset.max'_mem below hbne)).2
  have hmax : ∀ y ∈ L.eventTimes, y < x → y ≤ e := fun y hy hyx ↦
    Finset.le_max' below y (Finset.mem_filter.mpr ⟨hy, hyx⟩)
  have hno : ∀ y ∈ L.eventTimes, ¬ (e < y ∧ y < x) := fun y hy ⟨h1, h2⟩ ↦
    not_le_of_gt h1 (hmax y hy h2)
  obtain ⟨ε, hε_pos, hε_eq⟩ := L.exists_pos_snapshot_eq_snapshotRight e
  let τ := min x (e + ε / 2)
  have hτ_gt : e < τ := lt_min he_lt_x (by linarith)
  have hτ_lt : τ < e + ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hτ_snap : L.snapshot τ = L.snapshotRight e := hε_eq τ hτ_gt hτ_lt
  have hxt : L.snapshot x = L.snapshot τ := by
    ext a b
    simp only [L.snapshot_adj_iff]
    constructor
    · rintro ⟨J, hJ, hlo, hhi⟩
      have hlo_e : J.lo ∈ L.eventTimes := (L.mem_eventTimes_iff _).mpr ⟨_, J, hJ, Or.inl rfl⟩
      have hne : J.lo ≠ x := fun h ↦ hx_not (h ▸ hlo_e)
      have hlt : J.lo < x := lt_of_le_of_ne hlo hne
      have hle_e : J.lo ≤ e := hmax J.lo hlo_e hlt
      exact ⟨J, hJ, hle_e.trans (le_of_lt hτ_gt), (min_le_left _ _).trans hhi⟩
    · rintro ⟨J, hJ, hlo, hhi⟩
      have hhi_e : J.hi ∈ L.eventTimes := (L.mem_eventTimes_iff _).mpr ⟨_, J, hJ, Or.inr rfl⟩
      have hle_hi : x ≤ J.hi := by
        by_contra hlt; push Not at hlt
        exact hno J.hi hhi_e ⟨lt_of_lt_of_le hτ_gt hhi, hlt⟩
      exact ⟨J, hJ, hlo.trans (min_le_left _ _), hle_hi⟩
  exact ⟨e, he_ev, he_lt_x, hmax, hxt.trans hτ_snap⟩

/-- Key property of `S` and `A` (`main.tex:508`): inside `]S, A[`, no latency pair strictly
dominates `(s, a)`, and whenever `s = a`, no non-event time in `]S, A[` has an instantaneous path
of length `≤ d((s, u), (a, w))`. -/
public theorem no_better_in_contribBounds {L : LinkStream V} {u w : V} (huw : u ≠ w)
    {s a : ℝ} (hlp : L.IsLatencyPair u w s a) :
    let S := L.contribLeftBound u w s a
    let A := L.contribRightBound u w s a
    (∀ s' a', L.IsLatencyPair u w s' a' → S < s' → a' < A →
      ¬ L.StrictlyBetterPair u w s a s' a') ∧
    (∀ τ, S < τ → τ < A → τ ∉ L.eventTimes →
      a - s = 0 → L.edist s u a w < (L.snapshot τ).edist u w) := by
  classical
  intro S A
  have hpart2 : ∀ τ, S < τ → τ < A → τ ∉ L.eventTimes →
      a - s = 0 → L.edist s u a w < (L.snapshot τ).edist u w := by
    intro τ hSτ hτA hτ_not has0
    have hsa : s = a := by linarith
    have hs_ev : s ∈ L.eventTimes := by
      by_contra hs_not
      have hls : (L.snapshotLeft s).edist u w = L.edist s u a w := by
        rw [L.snapshotLeft_eq_snapshot_of_not_mem hs_not, hsa, L.edist_self_eq_snapshot_edist]
      have hrs : (L.snapshotRight a).edist u w = L.edist s u a w := by
        rw [← hsa, L.snapshotRight_eq_snapshot_of_not_mem hs_not, L.edist_self_eq_snapshot_edist]
      have hS_eq : S = s := L.contribLeftBound_eq_self_of_inst hlp.1 hsa hls
      have hA_eq : A = a := L.contribRightBound_eq_self_of_inst hlp.2.1 hsa hrs
      linarith
    by_contra hle; push Not at hle
    have hτ_ne_top : (L.snapshot τ).edist u w ≠ ⊤ :=
      ne_top_of_le_ne_top ((L.edist_ne_top_iff_reachable s u a w).mpr hlp.2.2.1) hle
    have hτ_reach : (L.snapshot τ).Reachable u w :=
      SimpleGraph.reachable_of_edist_ne_top hτ_ne_top
    have hτ_ne_s : τ ≠ s := fun h ↦ hτ_not (h ▸ hs_ev)
    rcases lt_or_gt_of_ne hτ_ne_s with hτs | hsτ
    · obtain ⟨e, he_ev, hτe, hmin, heq⟩ := L.exists_event_gt_snapshotLeft_eq huw hτ_not hτ_reach
      have he_le_s : e ≤ s := hmin s hs_ev hτs
      have hleft_le : (L.snapshotLeft e).edist u w ≤ L.edist s u a w := heq ▸ hle
      have hsnap_le : (L.snapshot e).edist u w ≤ (L.snapshotLeft e).edist u w :=
        SimpleGraph.edist_anti (L.snapshotLeft_le_snapshot e)
      rcases eq_or_lt_of_le he_le_s with he_eq | hes
      · have hge : L.edist s u a w ≤ (L.snapshotLeft s).edist u w := by
          rw [hsa, L.edist_self_eq_snapshot_edist]
          exact SimpleGraph.edist_anti (L.snapshotLeft_le_snapshot a)
        have hleq : (L.snapshotLeft s).edist u w = L.edist s u a w :=
          le_antisymm (he_eq ▸ hleft_le) hge
        have hS_eq : S = s := L.contribLeftBound_eq_self_of_inst hlp.1 hsa hleq
        linarith
      · have he_reach : (L.snapshot e).Reachable u w :=
          SimpleGraph.reachable_of_edist_ne_top
            (ne_top_of_le_ne_top ((L.edist_ne_top_iff_reachable s u a w).mpr hlp.2.2.1)
              (hsnap_le.trans hleft_le))
        have he_lp : (e, e) ∈ L.latencyList u w :=
          (L.mem_latencyList_iff u w (e, e)).mpr ⟨he_ev, he_ev,
            (L.isLatencyPair_self_iff u w e).mpr ⟨L.eventTimes_subset_timeDomain he_ev, he_reach⟩⟩
        have hed_le : L.edist e u e w ≤ L.edist s u a w := by
          rw [L.edist_self_eq_snapshot_edist]; exact hsnap_le.trans hleft_le
        rcases lt_or_eq_of_le hed_le with hlt | heq_d
        · have := L.le_contribLeftBound_of_strictlyBetter he_lp hes (Or.inr ⟨by linarith, hlt⟩)
          linarith
        · have hleq : (L.snapshotLeft e).edist u w = L.edist s u a w :=
            le_antisymm hleft_le (by rwa [← heq_d, L.edist_self_eq_snapshot_edist])
          have := L.le_contribLeftBound_of_instLeft he_lp hes rfl heq_d hleq
          linarith
    · obtain ⟨e, he_ev, heτ, hmax, heq⟩ := L.exists_event_lt_snapshotRight_eq huw hτ_not hτ_reach
      have hs_le_e : s ≤ e := hmax s hs_ev hsτ
      have hright_le : (L.snapshotRight e).edist u w ≤ L.edist s u a w := heq ▸ hle
      have hsnap_le : (L.snapshot e).edist u w ≤ (L.snapshotRight e).edist u w :=
        SimpleGraph.edist_anti (L.snapshotRight_le_snapshot e)
      rcases eq_or_lt_of_le hs_le_e with he_eq | hse
      · have hge : L.edist s u a w ≤ (L.snapshotRight a).edist u w := by
          rw [← hsa, L.edist_self_eq_snapshot_edist]
          exact SimpleGraph.edist_anti (L.snapshotRight_le_snapshot s)
        have hreq : (L.snapshotRight a).edist u w = L.edist s u a w :=
          le_antisymm ((hsa.symm.trans he_eq) ▸ hright_le) hge
        have hA_eq : A = a := L.contribRightBound_eq_self_of_inst hlp.2.1 hsa hreq
        linarith
      · have he_reach : (L.snapshot e).Reachable u w :=
          SimpleGraph.reachable_of_edist_ne_top
            (ne_top_of_le_ne_top ((L.edist_ne_top_iff_reachable s u a w).mpr hlp.2.2.1)
              (hsnap_le.trans hright_le))
        have he_lp : (e, e) ∈ L.latencyList u w :=
          (L.mem_latencyList_iff u w (e, e)).mpr ⟨he_ev, he_ev,
            (L.isLatencyPair_self_iff u w e).mpr ⟨L.eventTimes_subset_timeDomain he_ev, he_reach⟩⟩
        have hae : a < e := hsa ▸ hse
        have hed_le : L.edist e u e w ≤ L.edist s u a w := by
          rw [L.edist_self_eq_snapshot_edist]; exact hsnap_le.trans hright_le
        rcases lt_or_eq_of_le hed_le with hlt | heq_d
        · have := L.contribRightBound_le_of_strictlyBetter he_lp hae (Or.inr ⟨by linarith, hlt⟩)
          linarith
        · have hreq : (L.snapshotRight e).edist u w = L.edist s u a w :=
            le_antisymm hright_le (by rwa [← heq_d, L.edist_self_eq_snapshot_edist])
          have := L.contribRightBound_le_of_instRight he_lp hae rfl heq_d hreq
          linarith
  refine ⟨?_, hpart2⟩
  intro s' a' hlp' hS' hA' hbet
  have hne : (s', a') ≠ (s, a) := by
    intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    rcases hbet with h1 | ⟨_, h2⟩
    · exact lt_irrefl _ h1
    · exact lt_irrefl _ h2
  have hfrom_ll : (s', a') ∈ L.latencyList u w → False := by
    intro hll
    rcases isLatencyPair_strict_order hlp' hlp hne with ⟨hs', _⟩ | ⟨_, ha'⟩
    · linarith [L.le_contribLeftBound_of_strictlyBetter hll hs' hbet]
    · linarith [L.contribRightBound_le_of_strictlyBetter hll ha' hbet]
  by_cases hne' : s' ≠ a'
  · have ⟨hs_e, ha_e⟩ := isLatencyPair_eventTimes_of_ne hlp' hne'
    exact hfrom_ll ((L.mem_latencyList_iff u w (s', a')).mpr ⟨hs_e, ha_e, hlp'⟩)
  · push Not at hne'; subst hne'
    by_cases hs'_ev : s' ∈ L.eventTimes
    · exact hfrom_ll ((L.mem_latencyList_iff u w (s', s')).mpr ⟨hs'_ev, hs'_ev, hlp'⟩)
    · rcases eq_or_lt_of_le hlp.le with hsa | hsa_lt
      · have hgt := hpart2 s' hS' hA' hs'_ev (by linarith)
        rw [← L.edist_self_eq_snapshot_edist] at hgt
        rcases hbet with h1 | ⟨_, h2⟩
        · linarith
        · exact not_lt_of_ge (le_of_lt hgt) h2
      · have ⟨hs_e, ha_e⟩ := isLatencyPair_eventTimes_of_ne hlp (ne_of_lt hsa_lt)
        have hreach' : (L.snapshot s').Reachable u w :=
          ((L.isLatencyPair_self_iff u w s').mp hlp').2
        rcases isLatencyPair_strict_order hlp' hlp hne with ⟨hs', _⟩ | ⟨_, ha'⟩
        · obtain ⟨e, he_ev, hs'e, hmin, heq⟩ :=
            L.exists_event_gt_snapshotLeft_eq huw hs'_ev hreach'
          have he_le_s : e ≤ s := hmin s hs_e hs'
          have he_reach : (L.snapshot e).Reachable u w :=
            SimpleGraph.Reachable.mono (L.snapshotLeft_le_snapshot e) (heq ▸ hreach')
          rcases eq_or_lt_of_le he_le_s with he_eq | hes
          · have hs_reach : (L.snapshot s).Reachable u w := he_eq ▸ he_reach
            have hlat0 : L.latency s u a w ≤ 0 := by
              have h1 := L.latency_anti (L.reachable_self_iff.mpr hs_reach) le_rfl hlp.le
              have h2 := L.latency_le_sub (L.reachable_self_iff.mpr hs_reach)
              linarith
            linarith [hlp.2.2.2]
          · have he_lp : (e, e) ∈ L.latencyList u w :=
              (L.mem_latencyList_iff u w (e, e)).mpr ⟨he_ev, he_ev,
                (L.isLatencyPair_self_iff u w e).mpr
                  ⟨L.eventTimes_subset_timeDomain he_ev, he_reach⟩⟩
            have := L.le_contribLeftBound_of_strictlyBetter (a := a) he_lp hes
              (Or.inl (by linarith))
            linarith
        · obtain ⟨e, he_ev, hes', hmax, heq⟩ :=
            L.exists_event_lt_snapshotRight_eq huw hs'_ev hreach'
          have ha_le_e : a ≤ e := hmax a ha_e ha'
          have he_reach : (L.snapshot e).Reachable u w :=
            SimpleGraph.Reachable.mono (L.snapshotRight_le_snapshot e) (heq ▸ hreach')
          rcases eq_or_lt_of_le ha_le_e with ha_eq | hae
          · have ha_reach : (L.snapshot a).Reachable u w := ha_eq.symm ▸ he_reach
            have hlat0 : L.latency s u a w ≤ 0 := by
              have h1 := L.latency_anti (L.reachable_self_iff.mpr ha_reach) hlp.le le_rfl
              have h2 := L.latency_le_sub (L.reachable_self_iff.mpr ha_reach)
              linarith
            linarith [hlp.2.2.2]
          · have he_lp : (e, e) ∈ L.latencyList u w :=
              (L.mem_latencyList_iff u w (e, e)).mpr ⟨he_ev, he_ev,
                (L.isLatencyPair_self_iff u w e).mpr
                  ⟨L.eventTimes_subset_timeDomain he_ev, he_reach⟩⟩
            have := L.contribRightBound_le_of_strictlyBetter (s := s) he_lp hae
              (Or.inl (by linarith))
            linarith

/-- Lemma 4 (`lem:minsmina`, `main.tex:522-537`): if `(s, a)` is the unique latency pair from `u` to
`w` with `SFP((s, u), (a, w), (t, v)) ≠ ∅`, then every pair `(i, j) ∈ T × T` with non-zero
contribution `C^{ij}_{tv}(u, w) ≠ 0` lies in `[S, s] × [a, A]`. -/
public theorem mem_contribBounds_of_pairContribution_ne_zero {L : LinkStream V} {u w : V}
    {t : ℝ} {v : V} {s a : ℝ}
    (hlp : L.IsLatencyPair u w s a)
    (hthrough : L.sfpThroughVolume s u a w t v ≠ Volume.zero)
    {i j : ℝ} (hi : i ∈ L.timeDomain) (hj : j ∈ L.timeDomain)
    (hc : L.pairContribution u w t v i j ≠ 0) :
    i ∈ Set.Icc (L.contribLeftBound u w s a) s ∧
    j ∈ Set.Icc a (L.contribRightBound u w s a) := by
  classical
  have huw : u ≠ w := by
    intro h; subst h; exact hc (L.pairContribution_self_eq_zero u t v i j)
  have hcond_sa := (L.sfpThroughVolume_ne_zero_iff huw hlp t v).mp hthrough
  unfold pairContribution at hc
  split_ifs at hc with hreach hinf
  · exact absurd rfl hc
  · have hth_ne : L.sfpThroughSet i u j w t v ≠ ∅ := by
      intro hemp
      apply hc
      unfold sfpThroughVolume
      rw [hemp, pathSetVolume_empty]
      by_cases hd : Volume.zero.dim = (L.sfpVolume i u j w).dim
      · rw [Volume.div_of_eq_dim hd]; simp
      · exact Volume.div_of_ne_dim hd
    obtain ⟨p, hp_sfp, hp_inv⟩ := Set.nonempty_iff_ne_empty.mpr hth_ne
    have hp_ne : p.steps ≠ [] := hp_inv.1
    have hlp_p := L.isLatencyPair_of_isFastestPath hi hj hp_sfp.1 hp_ne
    set s' := p.startTime hp_ne
    set a' := p.arrivalTime hp_ne
    have hp_sfp' : p ∈ L.sfpThroughSet s' u a' w t v := by
      refine ⟨⟨L.isFastestPath_of_isLatencyPair hlp_p.2.2.1 hlp_p.2.2.2, ?_⟩, hp_inv⟩
      rw [L.sfpEdist_eq_edist_of_isLatencyPair hlp_p.2.2.1]
      apply le_antisymm _ (L.edist_le_length hlp_p.2.2.2)
      rw [hp_sfp.2]
      obtain ⟨q, hq, hqlen⟩ := L.exists_path_length_eq_edist hlp_p.2.2.1.2.2.1
      rw [← hqlen]
      have hq_fast : L.IsFastestPath i u j w q := by
        refine ⟨hq.mono hlp_p.1 hlp_p.2.1, ?_⟩
        have h1 := (L.isFastestPath_of_isLatencyPair hlp_p.2.2.1 hq).2
        rw [hlp_p.2.2.1.2.2.2, ← p.duration_eq_sub hp_ne, hp_sfp.1.2] at h1
        exact h1
      exact L.sfpEdist_le_length hq_fast
    have hth'_ne : L.sfpThroughVolume s' u a' w t v ≠ Volume.zero := by
      intro h0
      have hpos := pathSetVolume_size_pos_of_nonempty
        (by
          have hsub := L.sfpThroughSet_eq_concat_of_isLatencyPair huw hlp_p.2.2.1 t v
          by_cases hc' : s' ≤ t ∧ t ≤ a' ∧ L.Reachable s' u t v ∧ L.Reachable t v a' w ∧
              L.edist s' u a' w = L.edist s' u t v + L.edist t v a' w
          · rw [hsub.1 hc']
            have hdu := (L.edist_ne_top_iff_reachable s' u t v).mpr hc'.2.2.1
            exact (pathSetVolume_concat
              (L.sp_isFiniteDisjointUnion_slidingSet s' u t v)
              (L.sp_isFiniteDisjointUnion_slidingSet t v a' w)
              (L.edist s' u t v).toNat v t
              (fun q hq ↦ Nat.cast_injective (by rw [ENat.natCast_toNat hdu]; exact hq.2))
              (fun q hq ↦ hq.1.2.2.1) (fun q hq ↦ hq.1.2.1)
              (fun q hq r hr ↦ (hq.1.2.2.2.2.1 r hr).2)
              (fun q hq r hr ↦ (hq.1.2.2.2.2.1 r hr).1)).1
          · exact absurd hp_sfp' (by rw [hsub.2 hc']; exact Set.notMem_empty _))
        ⟨p, hp_sfp'⟩
      change 0 < (L.sfpThroughVolume s' u a' w t v).size at hpos
      rw [h0] at hpos; exact lt_irrefl _ hpos
    have hcond' := (L.sfpThroughVolume_ne_zero_iff huw hlp_p.2.2.1 t v).mp hth'_ne
    have hsame := L.unique_latencyPair_through hlp_p.2.2.1 hlp
      hcond'.2.2.1 hcond'.2.2.2.1 hcond_sa.2.2.1 hcond_sa.2.2.2.1
    rcases Prod.mk.inj hsame with ⟨hs_eq, ha_eq⟩
    have his : i ≤ s := hs_eq ▸ hlp_p.1
    have haj : a ≤ j := ha_eq ▸ hlp_p.2.1
    have hlat_ij : L.latency i u j w = a - s := by
      rw [← hp_sfp.1.2, p.duration_eq_sub hp_ne]
      change a' - s' = a - s
      rw [hs_eq, ha_eq]
    have hed_ij : L.sfpEdist i u j w = L.edist s u a w := by
      rw [← hp_sfp.2]
      have h1 := hp_sfp'.1.2
      rw [L.sfpEdist_eq_edist_of_isLatencyPair hlp_p.2.2.1, hs_eq, ha_eq] at h1
      exact h1
    have hno_bet : ∀ x y, L.IsLatencyPair u w x y → i ≤ x → y ≤ j →
        ¬ L.StrictlyBetterPair u w s a x y := by
      intro x y hxy hix hyj hbet
      rcases hbet with hlt_d | ⟨heq_d, hlt_e⟩
      · have hle := L.latency_anti hxy.2.2.1 hix hyj
        rw [hxy.2.2.2, hlat_ij] at hle
        linarith
      · obtain ⟨q, hq, hqlen⟩ := L.exists_path_length_eq_edist hxy.2.2.1
        have hq_fast : L.IsFastestPath i u j w q := by
          refine ⟨hq.mono hix hyj, ?_⟩
          have := (L.isFastestPath_of_isLatencyPair hxy hq).2
          rw [hxy.2.2.2, heq_d, ← hlat_ij] at this
          exact this
        have hle : L.sfpEdist i u j w ≤ (q.length : ℕ∞) := L.sfpEdist_le_length hq_fast
        rw [hqlen, hed_ij] at hle
        exact not_lt_of_ge hle hlt_e
    have hS_le_i : L.contribLeftBound u w s a ≤ i := by
      by_contra hlt; push Not at hlt
      rcases L.contribLeftBound_cases u w s a with hα | ⟨hsa, hleft, hSe⟩ |
          ⟨q, hq_ll, hq1, hq_lt, hq_bet⟩ | ⟨q, hq_ll, hq1, hq_lt, hq_eq, _, hq_left⟩
      · linarith [hi.1]
      · obtain ⟨ε, hε, hεeq⟩ := L.exists_pos_snapshot_eq_snapshotLeft s
        apply hinf
        refine ⟨by linarith, Set.Infinite.mono ?_
          (Set.Ioo_infinite (max_lt (hSe ▸ hlt) (by linarith : s - ε < s)))⟩
        intro τ ⟨hτ1, hτ2⟩
        have hτ_gt : s - ε < τ := lt_of_le_of_lt (le_max_right _ _) hτ1
        have hτ_i : i < τ := lt_of_le_of_lt (le_max_left _ _) hτ1
        refine ⟨⟨le_of_lt hτ_i, (le_of_lt hτ2).trans (hsa.symm ▸ haj)⟩, ?_⟩
        rw [hεeq τ hτ_gt hτ2, hleft, hed_ij]
      · have hqlp := ((L.mem_latencyList_iff u w q).mp hq_ll).2.2
        have hq_ne : q ≠ (s, a) := fun h ↦ by rw [h] at hq_lt; exact lt_irrefl _ hq_lt
        have hqa_lt : q.2 < a := by
          rcases isLatencyPair_strict_order hqlp hlp hq_ne with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · linarith
        exact hno_bet q.1 q.2 hqlp (le_of_lt (hq1 ▸ hlt)) ((le_of_lt hqa_lt).trans haj) hq_bet
      · obtain ⟨ε, hε, hεeq⟩ := L.exists_pos_snapshot_eq_snapshotLeft q.1
        have hqlp := ((L.mem_latencyList_iff u w q).mp hq_ll).2.2
        have hlat0 : L.latency i u j w = 0 := by
          have hle := L.latency_anti hqlp.2.2.1 (le_of_lt (hq1 ▸ hlt))
            ((le_of_lt (hq_eq ▸ hq_lt)).trans (hlp.le.trans haj))
          have hq0 := hqlp.2.2.2
          rw [hq_eq, sub_self] at hq0
          rw [hq_eq] at hle
          exact le_antisymm (hq0 ▸ hle) (L.latency_nonneg hreach)
        apply hinf
        refine ⟨hlat0, Set.Infinite.mono ?_
          (Set.Ioo_infinite (max_lt (hq1 ▸ hlt) (by linarith : q.1 - ε < q.1)))⟩
        intro τ ⟨hτ1, hτ2⟩
        have hτ_gt : q.1 - ε < τ := lt_of_le_of_lt (le_max_right _ _) hτ1
        have hτ_i : i < τ := lt_of_le_of_lt (le_max_left _ _) hτ1
        refine ⟨⟨le_of_lt hτ_i, (le_of_lt (hτ2.trans hq_lt)).trans (hlp.le.trans haj)⟩, ?_⟩
        rw [hεeq τ hτ_gt hτ2, hq_left, hed_ij]
    have hj_le_A : j ≤ L.contribRightBound u w s a := by
      by_contra hlt; push Not at hlt
      rcases L.contribRightBound_cases u w s a with hω | ⟨hsa, hright, hAe⟩ |
          ⟨q, hq_ll, hq2, hq_gt, hq_bet⟩ | ⟨q, hq_ll, hq2, hq_gt, hq_eq, _, hq_right⟩
      · linarith [hj.2]
      · obtain ⟨ε, hε, hεeq⟩ := L.exists_pos_snapshot_eq_snapshotRight a
        apply hinf
        refine ⟨by linarith, Set.Infinite.mono ?_
          (Set.Ioo_infinite (lt_min (hAe ▸ hlt) (by linarith : a < a + ε)))⟩
        intro τ ⟨hτ1, hτ2⟩
        have hτ_lt : τ < a + ε := lt_of_lt_of_le hτ2 (min_le_right _ _)
        have hτ_j : τ < j := lt_of_lt_of_le hτ2 (min_le_left _ _)
        refine ⟨⟨(his.trans hlp.le).trans (le_of_lt hτ1), le_of_lt hτ_j⟩, ?_⟩
        rw [hεeq τ hτ1 hτ_lt, hright, hed_ij]
      · have hqlp := ((L.mem_latencyList_iff u w q).mp hq_ll).2.2
        have hq_ne : q ≠ (s, a) := fun h ↦ by rw [h] at hq_gt; exact lt_irrefl _ hq_gt
        have hqs_gt : s < q.1 := by
          rcases isLatencyPair_strict_order hqlp hlp hq_ne with ⟨_, h2⟩ | ⟨h1, _⟩
          · linarith
          · exact h1
        exact hno_bet q.1 q.2 hqlp (his.trans (le_of_lt hqs_gt)) (le_of_lt (hq2 ▸ hlt)) hq_bet
      · obtain ⟨ε, hε, hεeq⟩ := L.exists_pos_snapshot_eq_snapshotRight q.2
        have hqlp := ((L.mem_latencyList_iff u w q).mp hq_ll).2.2
        have hlat0 : L.latency i u j w = 0 := by
          have hle := L.latency_anti hqlp.2.2.1
            (his.trans (hlp.le.trans (le_of_lt (hq_eq.symm ▸ hq_gt)))) (le_of_lt (hq2 ▸ hlt))
          have hq0 := hqlp.2.2.2
          rw [hq_eq, sub_self] at hq0
          rw [hq_eq] at hle
          exact le_antisymm (hq0 ▸ hle) (L.latency_nonneg hreach)
        apply hinf
        refine ⟨hlat0, Set.Infinite.mono ?_
          (Set.Ioo_infinite (lt_min (hq2 ▸ hlt) (by linarith : q.2 < q.2 + ε)))⟩
        intro τ ⟨hτ1, hτ2⟩
        have hτ_lt : τ < q.2 + ε := lt_of_lt_of_le hτ2 (min_le_right _ _)
        have hτ_j : τ < j := lt_of_lt_of_le hτ2 (min_le_left _ _)
        refine ⟨⟨(his.trans hlp.le).trans (le_of_lt (hq_gt.trans hτ1)), le_of_lt hτ_j⟩, ?_⟩
        rw [hεeq τ hτ1 hτ_lt, hq_right, hed_ij]
    exact ⟨⟨hS_le_i, his⟩, ⟨haj, hj_le_A⟩⟩
  · exact absurd rfl hc

end LinkStream

end Papers.arxiv_2102_06543
