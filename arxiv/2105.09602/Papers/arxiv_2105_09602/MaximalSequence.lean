module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyong Hu, Vijay K. Garg,
   "Characterization of Super-stable Matchings", arXiv:2105.09602,
   https://arxiv.org/abs/2105.09602. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Papers.arxiv_2105_09602.MaximalSequenceState

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Algorithm 2: Maximal Sequence of Super-Stable Matchings in $O(mn)$ (Section 4.1–4.2)

This module completes the formalization of Algorithm 2 (`alg:seq-super-stable`) of Hu and Garg
(`arXiv:2105.09602`, Section 4.1–4.2, `main.tex:199-297`), proving full correctness (Theorem 16)
and the amortized $O(mn)$ running-time bound (Theorem 17) via the incremental SCC engine in
`IncrementalSCC.lean` and the state/invariants/lemmas in `MaximalSequenceState.lean`.

## Main definitions

* `SMTIInstance.seqStep`: one step of Algorithm 2 (man expansion with `remove-edge-1`, multiple-
  engagement pruning `remove-edge-2`, or sink-SCC rotation with `line:update`).
* `SMTIInstance.computeMaximalSequence`: full Algorithm 2 returning `Option (List (A ≃. B))`.
* `SMTIInstance.seqAlgCost`: exact elementary-operation cost combining Irving–Manlove for `M₀`
  and `M_z` with the incremental SCC work and non-SCC work of Algorithm 2.

## Main results

* `SMTIInstance.computeMaximalSequence_spec` (**Theorem 16**, `main.tex:283-285`): when `I`
  admits a super-stable matching, `computeMaximalSequence I` returns a maximal sequence
  `M₀ ≻ M₁ ≻ ⋯ ≻ M_z` of super-stable matchings from the man-optimal matching `M₀` to the
  woman-optimal matching `M_z`, whose `P`-sets form an `IsMaximalChain` in `I.pSetRing hne`.
* `SMTIInstance.seqAlgCost_le` and `SMTIInstance.seqAlgCost_isBigO`
  (**Theorem 17**, `main.tex:291-297`): the running time of Algorithm 2 is bounded by
  `(17 * n + 28) * m` and is $O(mn)$ across all finite SMTI instances via `Cslib.CostIsBigO`.
-/

public section

namespace Papers.arxiv_2105_09602

namespace SMTIInstance

section Transitions

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Helper: the top-ranked remaining edges `E_m` of an active man `m` in `s.rem` (`main.tex:213`).
Guaranteed non-empty whenever `s.M m ≠ M_z m` and `m` has no edge in `s.cand`. -/
noncomputable def topRemEdges (I : SMTIInstance A B) (s : SeqState A B) (m : A) :
    Finset (A × B) := by
  classical
  let rem_m := s.rem.filter fun e => e.1 = m
  exact if hne : rem_m.Nonempty then
    let rmin := (rem_m.image fun e => I.manRank m e.2).min' (hne.image _)
    rem_m.filter fun e => I.manRank m e.2 = rmin
  else ∅

/-- Under `SeqInv`, an active man `m` with zero degree in `s.cand` has non-empty `topRemEdges`. -/
private theorem topRemEdges_spec {I : SMTIInstance A B} {M₀ M_z : A ≃. B}
    {s : SeqState A B} (hinv : SeqInv I M₀ M_z s) (hM_z : I.IsWomanOptimal M_z)
    {m : A} (hact : s.M m ≠ M_z m) (hdeg0 : ∀ w, (m, w) ∉ s.cand) :
    let E_m := I.topRemEdges s m
    E_m.Nonempty ∧ E_m ⊆ s.rem ∧
      (∀ e ∈ E_m, e.1 = m) ∧
      (∀ e₁ ∈ E_m, ∀ e₂ ∈ E_m, I.manRank m e₁.2 = I.manRank m e₂.2) ∧
      (∀ e₁ ∈ E_m, ∀ w₂, (m, w₂) ∈ s.rem → I.manRank m e₁.2 ≤ I.manRank m w₂) ∧
      (∀ e₁ ∈ E_m, ∀ w₂, (m, w₂) ∈ s.rem → (m, w₂) ∉ E_m → I.manRank m e₁.2 < I.manRank m w₂) := by
  classical
  set rem_m := s.rem.filter fun e => e.1 = m
  obtain ⟨wm, wz, hMm, hMz, hlt⟩ := (active_man_iff hinv.hM_st hM_z m).1 hact
  have hMne : s.M m ≠ some wz := fun h => by
    have : wm = wz := Option.some.inj (hMm.symm.trans h)
    subst this; exact Nat.lt_irrefl _ hlt
  have hmem_z : (m, wz) ∈ s.rem :=
    (hinv.hno_del_stable M_z hM_z.1 (dominates_womanOptimal hinv.hM_st hM_z) m wz hMz hMne)
      |>.resolve_right (hdeg0 wz)
  have hne : rem_m.Nonempty := ⟨(m, wz), Finset.mem_filter.2 ⟨hmem_z, rfl⟩⟩
  set rmin := (rem_m.image fun e => I.manRank m e.2).min' (hne.image _)
  have hEm_eq : I.topRemEdges s m = rem_m.filter fun e => I.manRank m e.2 = rmin := by
    simp [topRemEdges, rem_m, hne, rmin]
  have hrmin_mem : rmin ∈ rem_m.image fun e => I.manRank m e.2 := Finset.min'_mem _ _
  obtain ⟨e₀, he₀_rem, he₀_r⟩ := Finset.mem_image.1 hrmin_mem
  have hEm_ne : (I.topRemEdges s m).Nonempty := by
    rw [hEm_eq]; exact ⟨e₀, Finset.mem_filter.2 ⟨he₀_rem, he₀_r⟩⟩
  refine ⟨hEm_ne, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hEm_eq]; exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  · intro e he; rw [hEm_eq] at he; exact (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).2
  · intro e₁ he₁ e₂ he₂
    rw [hEm_eq] at he₁ he₂
    exact (Finset.mem_filter.1 he₁).2.trans (Finset.mem_filter.1 he₂).2.symm
  · intro e₁ he₁ w₂ hw₂
    rw [hEm_eq] at he₁
    rw [(Finset.mem_filter.1 he₁).2]
    exact Finset.min'_le (rem_m.image fun e => I.manRank m e.2) (I.manRank m w₂)
      (Finset.mem_image.2 ⟨(m, w₂), Finset.mem_filter.2 ⟨hw₂, rfl⟩, rfl⟩)
  · intro e₁ he₁ w₂ hw₂_rem hw₂_not
    rw [hEm_eq] at he₁ hw₂_not
    have hr1 : I.manRank m e₁.2 = rmin := (Finset.mem_filter.1 he₁).2
    have hle : rmin ≤ I.manRank m w₂ :=
      Finset.min'_le (rem_m.image fun e => I.manRank m e.2) (I.manRank m w₂)
        (Finset.mem_image.2 ⟨(m, w₂), Finset.mem_filter.2 ⟨hw₂_rem, rfl⟩, rfl⟩)
    have hne_r : I.manRank m w₂ ≠ rmin := fun h =>
      hw₂_not (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hw₂_rem, rfl⟩, h⟩)
    omega

/-- Transition 2 (`main.tex:212-220`): expand an active man `m` in a sink SCC with
`deg_{cand}(m) = 0`, inserting `E_m` into `G_d` and, if `S(m)` remains a sink SCC, promoting
eligible edges to `cand` and applying `remove-edge-1`. -/
noncomputable def stepExpand (I : SMTIInstance A B) (s : SeqState A B) (m : A) : SeqState A B := by
  classical
  let E_m := I.topRemEdges s m
  let E_m_dir : Finset ((A ⊕ B) × (A ⊕ B)) := E_m.image fun e => (Sum.inl e.1, Sum.inr e.2)
  let scc₁ := s.scc.addEdgeFinset E_m_dir
  exact if IsSinkSet scc₁.edges (scc₁.sccOf (Sum.inl m)) then
    let candAdd := E_m.filter fun e => I.womanRank e.2 e.1 < s.banRank e.2
    let candDrop := s.cand.filter fun e =>
      (m, e.2) ∈ candAdd ∧ I.womanRank e.2 m < I.womanRank e.2 e.1
    let banNew : B → ℕ := fun w =>
      if (m, w) ∈ candAdd then I.womanRank w m + 1 else s.banRank w
    { s with
      scc := scc₁
      rem := s.rem \ E_m
      cand := (s.cand \ candDrop) ∪ candAdd
      banRank := banNew
      extraWork := s.extraWork + E_m.card + candDrop.card }
  else
    { s with
      scc := scc₁
      extraWork := s.extraWork + E_m.card }

/-- `stepExpand` preserves `SeqInv`, strictly decreases `seqMeasure`, and never increases
`work + extraWork + seqCredit`. -/
theorem stepExpand_spec {I : SMTIInstance A B} {M₀ M_z : A ≃. B}
    {s : SeqState A B} (hinv : SeqInv I M₀ M_z s) (hM_z : I.IsWomanOptimal M_z)
    {m : A} (hact : s.M m ≠ M_z m)
    (hsink : IsSinkSet s.scc.edges (s.scc.sccOf (Sum.inl m)))
    (hdeg0 : ∀ w, (m, w) ∉ s.cand) :
    let s' := I.stepExpand s m
    SeqInv I M₀ M_z s' ∧
    I.seqMeasure M_z s' < I.seqMeasure M_z s ∧
    s'.scc.work + s'.extraWork + I.seqCredit M_z s' ≤
      s.scc.work + s.extraWork + I.seqCredit M_z s := by
  classical
  set E_m := I.topRemEdges s m
  set E_m_dir : Finset ((A ⊕ B) × (A ⊕ B)) := E_m.image fun e => (Sum.inl e.1, Sum.inr e.2)
  set scc₁ := s.scc.addEdgeFinset E_m_dir
  obtain ⟨hEm_ne, hEm_sub, hEm_fst, hEm_tied, hEm_min, hEm_strict⟩ :=
    topRemEdges_spec hinv hM_z hact hdeg0
  have hEm_card_eq : E_m_dir.card = E_m.card :=
    Finset.card_image_of_injOn fun e₁ _ e₂ _ h =>
      Prod.ext (Sum.inl.inj (Prod.mk.inj h).1) (Sum.inr.inj (Prod.mk.inj h).2)
  have hEm_dir_mem : ∀ x y, (x, y) ∈ E_m_dir ↔ ∃ m' w, x = Sum.inl m' ∧ y = Sum.inr w ∧
      (m', w) ∈ E_m := by
    intro x y; simp only [E_m_dir, Finset.mem_image, Prod.exists]
    constructor
    · rintro ⟨a, b, hmem, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact ⟨a, b, rfl, rfl, hmem⟩
    · rintro ⟨a, b, rfl, rfl, hmem⟩; exact ⟨a, b, hmem, rfl⟩
  have hscc₁_inv : scc₁.Inv := s.scc.inv_addEdgeFinset hinv.hscc_inv E_m_dir
  have hscc₁_mem : ∀ x, x ∈ scc₁.edges ↔ x ∈ s.scc.edges ∨ x ∈ E_m_dir := fun x =>
    IncSCCState.mem_edges_addEdgeFinset
  have hscc₁_sub : s.scc.edges ⊆ scc₁.edges := fun x hx => (hscc₁_mem x).2 (Or.inl hx)
  have hscc₁_back : ∀ w a, (Sum.inr w, Sum.inl a) ∈ scc₁.edges ↔
      s.M a = some w ∧ s.M a ≠ M_z a := by
    intro w a; rw [hscc₁_mem, hinv.hscc_back]
    constructor
    · rintro (h | h)
      · exact h
      · obtain ⟨_, _, hbad, _, _⟩ := (hEm_dir_mem _ _).1 h; exact False.elim (Sum.inr_ne_inl hbad)
    · exact Or.inl
  have hscc₁_no_mm : ∀ m₁ m₂, (Sum.inl m₁, Sum.inl m₂) ∉ scc₁.edges := by
    intro m₁ m₂ h; rw [hscc₁_mem] at h
    rcases h with h | h
    · exact hinv.hscc_no_mm m₁ m₂ h
    · obtain ⟨_, _, _, hbad, _⟩ := (hEm_dir_mem _ _).1 h; exact Sum.inl_ne_inr hbad
  have hscc₁_no_ww : ∀ w₁ w₂, (Sum.inr w₁, Sum.inr w₂) ∉ scc₁.edges := by
    intro w₁ w₂ h; rw [hscc₁_mem] at h
    rcases h with h | h
    · exact hinv.hscc_no_ww w₁ w₂ h
    · obtain ⟨_, _, hbad, _, _⟩ := (hEm_dir_mem _ _).1 h; exact Sum.inr_ne_inl hbad
  have hscc₁_fwd : ∀ a w, (Sum.inl a, Sum.inr w) ∈ scc₁.edges → I.ActiveEdge s.M M_z a w := by
    intro a w h; rw [hscc₁_mem] at h
    rcases h with h | h
    · exact hinv.hscc_fwd_valid a w h
    · obtain ⟨a', w', ha, hw, hmem⟩ := (hEm_dir_mem _ _).1 h
      rcases Sum.inl.inj ha with rfl; rcases Sum.inr.inj hw with rfl
      exact hinv.hrem_valid a w (hEm_sub hmem)
  have hscc₁_le_rem : ∀ a w₁ w₂, (Sum.inl a, Sum.inr w₁) ∈ scc₁.edges → (a, w₂) ∈ s.rem →
      I.manRank a w₁ ≤ I.manRank a w₂ := by
    intro a w₁ w₂ h1 h2; rw [hscc₁_mem] at h1
    rcases h1 with h1 | h1
    · exact hinv.hgd_le_rem a w₁ w₂ h1 h2
    · obtain ⟨a', w', ha, hw, hmem⟩ := (hEm_dir_mem _ _).1 h1
      rcases Sum.inl.inj ha with rfl; rcases Sum.inr.inj hw with rfl
      have hma : a = m := hEm_fst _ hmem
      subst hma; exact hEm_min (a, w₁) hmem w₂ h2
  have hscc₁_le_cand : ∀ a w₁ w₂, (Sum.inl a, Sum.inr w₁) ∈ scc₁.edges → (a, w₂) ∈ s.cand →
      I.manRank a w₁ ≤ I.manRank a w₂ := by
    intro a w₁ w₂ h1 h2; rw [hscc₁_mem] at h1
    rcases h1 with h1 | h1
    · exact hinv.hgd_le_cand a w₁ w₂ h1 h2
    · obtain ⟨a', w', ha, _, hmem⟩ := (hEm_dir_mem _ _).1 h1
      rcases Sum.inl.inj ha with rfl
      have hma : a = m := hEm_fst _ hmem
      subst hma; exact False.elim (hdeg0 w₂ h2)
  have htier_dich : E_m_dir ⊆ s.scc.edges ∨ ∀ e ∈ E_m_dir, e ∉ s.scc.edges := by
    by_cases hex : ∃ e ∈ E_m_dir, e ∈ s.scc.edges
    · left
      obtain ⟨⟨x₀, y₀⟩, he₀_dir, he₀_scc⟩ := hex
      obtain ⟨a₀, w₀, rfl, rfl, hmem₀⟩ := (hEm_dir_mem x₀ y₀).1 he₀_dir
      have ha₀ : a₀ = m := hEm_fst _ hmem₀
      rintro ⟨x, y⟩ he
      obtain ⟨a, w, rfl, rfl, hmem⟩ := (hEm_dir_mem x y).1 he
      have ha : a = m := hEm_fst _ hmem
      have ha_eq : a₀ = a := ha₀.trans ha.symm
      subst ha_eq
      exact hinv.hgd_rem_tier a₀ w₀ w (hEm_sub hmem₀) (hEm_sub hmem)
        (by simpa [ha₀] using hEm_tied (a₀, w₀) hmem₀ (a₀, w) hmem) he₀_scc
    · right; push Not at hex; exact hex
  have hscc₁_same : ∀ a w, (a, w) ∈ s.cand → scc₁.ord (Sum.inl a) = scc₁.ord (Sum.inr w) := by
    intro a w hc
    refine (IncSCCState.ord_eq_iff_diSCC hscc₁_inv _ _).2 ?_
    exact diSCC_mono hscc₁_sub
      ((IncSCCState.ord_eq_iff_diSCC hinv.hscc_inv _ _).1 (hinv.hcand_same_scc a w hc))
  -- Split on whether `S(m)` stays a sink SCC after inserting `E_m_dir`.
  by_cases hsink1 : IsSinkSet scc₁.edges (scc₁.sccOf (Sum.inl m))
  · -- Subcase 2a: sink SCC preserved; remove `E_m` from `rem`, promote eligible edges to `cand`.
    set candAdd := E_m.filter fun e => I.womanRank e.2 e.1 < s.banRank e.2
    set candDrop := s.cand.filter fun e =>
      (m, e.2) ∈ candAdd ∧ I.womanRank e.2 m < I.womanRank e.2 e.1
    set banNew : B → ℕ := fun w => if (m, w) ∈ candAdd then I.womanRank w m + 1 else s.banRank w
    set remNew := s.rem \ E_m
    set candNew := (s.cand \ candDrop) ∪ candAdd
    have hs'_eq : I.stepExpand s m =
        { s with
          scc := scc₁
          rem := remNew
          cand := candNew
          banRank := banNew
          extraWork := s.extraWork + E_m.card + candDrop.card } := by
      simp [stepExpand, E_m, E_m_dir, scc₁, hsink1, candAdd, candDrop, banNew, remNew, candNew]
    have hban_le_old : ∀ w, banNew w ≤ s.banRank w := by
      intro w; dsimp only [banNew]; split_ifs with h
      · have hlt := (Finset.mem_filter.1 h).2; dsimp only at hlt; omega
      · exact le_rfl
    have hcandAdd_scc : ∀ w, (m, w) ∈ candAdd → scc₁.ord (Sum.inl m) = scc₁.ord (Sum.inr w) := by
      intro w hw
      have hw_Em : (m, w) ∈ E_m := (Finset.mem_filter.1 hw).1
      have hedge : (Sum.inl m, Sum.inr w) ∈ scc₁.edges :=
        (hscc₁_mem _).2 (Or.inr ((hEm_dir_mem _ _).2 ⟨m, w, rfl, rfl, hw_Em⟩))
      exact (IncSCCState.mem_sccOf.1
        (hsink1 (Sum.inl m) (IncSCCState.mem_sccOf.2 rfl) (Sum.inr w) hedge)).symm
    have hdel_new : ∀ {N}, I.IsSuperStable N → I.Dominates s.M N →
        ∀ {w a}, (m, w) ∈ candAdd → m ≠ a → I.womanRank w m ≤ I.womanRank w a →
        s.M a ≠ some w → N a ≠ some w := by
      intro N hN hMN w a hw_add hne hw_le hMne
      have hw_Em : (m, w) ∈ E_m := (Finset.mem_filter.1 hw_add).1
      exact not_mem_stable_of_scc_dominates hinv.hM_st hN hscc₁_inv
        (fun w' a' h => (hscc₁_back w' a').1 h |>.1) hscc₁_no_mm hscc₁_no_ww hscc₁_fwd
        hscc₁_le_rem hscc₁_le_cand (hinv.hno_del_stable N hN hMN)
        (hinv.hrem_valid m w (hEm_sub hw_Em)).1 (hcandAdd_scc w hw_add)
        (fun w₂ hr => hEm_min (m, w) hw_Em w₂ hr)
        (fun w₂ hc => False.elim (hdeg0 w₂ hc)) hne hw_le hMne
    have hdisj_cand : Disjoint (s.cand \ candDrop) candAdd := by
      refine Finset.disjoint_left.2 fun e h1 h2 => ?_
      have he_cand : e ∈ s.cand := (Finset.mem_sdiff.1 h1).1
      have he_rem : e ∈ s.rem := hEm_sub (Finset.mem_filter.1 h2).1
      exact (hinv.hcand_sub_gd e.1 e.2 he_cand).2 he_rem
    have hinv' : SeqInv I M₀ M_z (I.stepExpand s m) := by
      rw [hs'_eq]
      refine
        { hM_st := hinv.hM_st
          hseq_ne := hinv.hseq_ne
          hseq_head := hinv.hseq_head
          hseq_last := hinv.hseq_last
          hseq_step := hinv.hseq_step
          hscc_inv := hscc₁_inv
          hscc_back := hscc₁_back
          hscc_no_mm := hscc₁_no_mm
          hscc_no_ww := hscc₁_no_ww
          hscc_fwd_valid := hscc₁_fwd
          hrem_valid := fun a w h => hinv.hrem_valid a w (Finset.mem_sdiff.1 h).1
          hrem_or_gd := fun a w ha => by
            rcases hinv.hrem_or_gd a w ha with hr | hgd
            · by_cases hEm : (a, w) ∈ E_m
              · exact Or.inr ((hscc₁_mem _).2 (Or.inr ((hEm_dir_mem _ _).2 ⟨a, w, rfl, rfl, hEm⟩)))
              · exact Or.inl (Finset.mem_sdiff.2 ⟨hr, hEm⟩)
            · exact Or.inr (hscc₁_sub hgd)
          hgd_rem_tier := fun a w₁ w₂ hr1 hr2 hrk hgd1 => by
            obtain ⟨hr1', hne1⟩ := Finset.mem_sdiff.1 hr1
            obtain ⟨hr2', _⟩ := Finset.mem_sdiff.1 hr2
            rw [hscc₁_mem] at hgd1 ⊢
            rcases hgd1 with h1 | h1
            · exact Or.inl (hinv.hgd_rem_tier a w₁ w₂ hr1' hr2' hrk h1)
            · obtain ⟨a', w', ha, hw, hmem⟩ := (hEm_dir_mem _ _).1 h1
              rcases Sum.inl.inj ha with rfl; rcases Sum.inr.inj hw with rfl
              exact False.elim (hne1 hmem)
          hgd_le_rem := fun a w₁ w₂ h1 h2 => hscc₁_le_rem a w₁ w₂ h1 (Finset.mem_sdiff.1 h2).1
          hcand_sub_gd := fun a w h => by
            rcases Finset.mem_union.1 h with h1 | h2
            · obtain ⟨hc, _⟩ := Finset.mem_sdiff.1 h1
              obtain ⟨hgd, hnr⟩ := hinv.hcand_sub_gd a w hc
              exact ⟨hscc₁_sub hgd, fun hr => hnr (Finset.mem_sdiff.1 hr).1⟩
            · have hEm : (a, w) ∈ E_m := (Finset.mem_filter.1 h2).1
              exact ⟨(hscc₁_mem _).2 (Or.inr ((hEm_dir_mem _ _).2 ⟨a, w, rfl, rfl, hEm⟩)),
                fun hr => (Finset.mem_sdiff.1 hr).2 hEm⟩
          hcand_same_scc := fun a w h => by
            rcases Finset.mem_union.1 h with h1 | h2
            · exact hscc₁_same a w (Finset.mem_sdiff.1 h1).1
            · have ha : a = m := hEm_fst _ (Finset.mem_filter.1 h2).1
              subst ha; exact hcandAdd_scc w h2
          hcand_lt_rem := fun a w₁ w₂ hc hr => by
            rcases Finset.mem_union.1 hc with h1 | h2
            · exact hinv.hcand_lt_rem a w₁ w₂ (Finset.mem_sdiff.1 h1).1 (Finset.mem_sdiff.1 hr).1
            · have hEm : (a, w₁) ∈ E_m := (Finset.mem_filter.1 h2).1
              have ha : a = m := hEm_fst _ hEm; subst ha
              obtain ⟨hr', hnr'⟩ := Finset.mem_sdiff.1 hr
              exact hEm_strict (a, w₁) hEm w₂ hr' hnr'
          hcand_tied_man := fun a w₁ w₂ h1 h2 => by
            rcases Finset.mem_union.1 h1 with h1' | h1' <;>
              rcases Finset.mem_union.1 h2 with h2' | h2'
            · exact hinv.hcand_tied_man a w₁ w₂
                (Finset.mem_sdiff.1 h1').1 (Finset.mem_sdiff.1 h2').1
            · have ha : a = m := hEm_fst _ (Finset.mem_filter.1 h2').1; subst ha
              exact False.elim (hdeg0 w₁ (Finset.mem_sdiff.1 h1').1)
            · have ha : a = m := hEm_fst _ (Finset.mem_filter.1 h1').1; subst ha
              exact False.elim (hdeg0 w₂ (Finset.mem_sdiff.1 h2').1)
            · have ha : a = m := hEm_fst _ (Finset.mem_filter.1 h1').1; subst ha
              exact hEm_tied _ (Finset.mem_filter.1 h1').1 _ (Finset.mem_filter.1 h2').1
          hgd_le_cand := fun a w₁ w₂ h1 h2 => by
            rcases Finset.mem_union.1 h2 with h2' | h2'
            · exact hscc₁_le_cand a w₁ w₂ h1 (Finset.mem_sdiff.1 h2').1
            · exact hscc₁_le_rem a w₁ w₂ h1 (hEm_sub (Finset.mem_filter.1 h2').1)
          hban_le_M := fun w a hMw => le_trans (hban_le_old w) (hinv.hban_le_M w a hMw)
          hban_le_cand := fun a w h => by
            rcases Finset.mem_union.1 h with h1 | h2
            · obtain ⟨hc, hnd⟩ := Finset.mem_sdiff.1 h1
              exact le_trans (hban_le_old w) (hinv.hban_le_cand a w hc)
            · have ha : a = m := hEm_fst _ (Finset.mem_filter.1 h2).1; subst ha
              dsimp only [banNew]; rw [ite_eq_left h2]
          hcand_lt_ban := fun a w h => by
            rcases Finset.mem_union.1 h with h1 | h2
            · obtain ⟨hc, hnd⟩ := Finset.mem_sdiff.1 h1
              dsimp only [banNew]; split_ifs with hadd
              · have hnot_lt : ¬ I.womanRank w m < I.womanRank w a := fun hlt =>
                  hnd (Finset.mem_filter.2 ⟨hc, hadd, hlt⟩)
                omega
              · exact hinv.hcand_lt_ban a w hc
            · have ha : a = m := hEm_fst _ (Finset.mem_filter.1 h2).1; subst ha
              dsimp only [banNew]; rw [ite_eq_left h2]; omega
          hgd_not_cand_ge_ban := fun a w hgd hnr hnc => by
            by_cases hEm : (a, w) ∈ E_m
            · have ha : a = m := hEm_fst _ hEm; subst ha
              have hnadd : (a, w) ∉ candAdd := fun ha' => hnc (Finset.mem_union_right _ ha')
              have hge : s.banRank w ≤ I.womanRank w a := by
                by_contra hlt; push Not at hlt
                exact hnadd (Finset.mem_filter.2 ⟨hEm, hlt⟩)
              exact le_trans (hban_le_old w) hge
            · have hgd_old : (Sum.inl a, Sum.inr w) ∈ s.scc.edges := by
                rw [hscc₁_mem] at hgd
                refine hgd.resolve_right fun h => ?_
                obtain ⟨a', w', ha, hw, hmem⟩ := (hEm_dir_mem _ _).1 h
                rcases Sum.inl.inj ha with rfl; rcases Sum.inr.inj hw with rfl
                exact hEm hmem
              have hnr_old : (a, w) ∉ s.rem := fun hr => hnr (Finset.mem_sdiff.2 ⟨hr, hEm⟩)
              by_cases hc_old : (a, w) ∈ s.cand
              · have hdrop : (a, w) ∈ candDrop := by
                  by_contra hnd
                  exact hnc (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hc_old, hnd⟩))
                obtain ⟨_, hadd, hlt⟩ := Finset.mem_filter.1 hdrop
                dsimp only at hlt; dsimp only [banNew]; rw [ite_eq_left hadd]; omega
              · exact le_trans (hban_le_old w)
                  (hinv.hgd_not_cand_ge_ban a w hgd_old hnr_old hc_old)
          hban_sound := fun N hN hMN a w hNa hMne => by
            have hold := hinv.hban_sound N hN hMN a w hNa hMne
            dsimp only [banNew]; split_ifs with hadd
            · by_cases ham : m = a
              · subst ham; omega
              · by_contra hge; push Not at hge
                exact hdel_new hN hMN hadd ham (by omega) hMne hNa
            · exact hold
          hno_del_stable := fun N hN hMN a w hNa hMne => by
            rcases hinv.hno_del_stable N hN hMN a w hNa hMne with hr | hc
            · by_cases hEm : (a, w) ∈ E_m
              · right; refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hEm, ?_⟩)
                exact hinv.hban_sound N hN hMN a w hNa hMne
              · exact Or.inl (Finset.mem_sdiff.2 ⟨hr, hEm⟩)
            · right; refine Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hc, fun hdrop => ?_⟩)
              obtain ⟨_, hadd, hlt⟩ := Finset.mem_filter.1 hdrop
              have hne : m ≠ a := fun h => by subst h; exact Nat.lt_irrefl _ hlt
              exact hdel_new hN hMN hadd hne (le_of_lt hlt) hMne hNa }
    -- Measure & amortized credit bounds for Subcase 2a.
    have hrem_card : remNew.card + E_m.card = s.rem.card :=
      Finset.card_sdiff_add_card_eq_card hEm_sub
    have hcand_card : candNew.card + candDrop.card = s.cand.card + candAdd.card := by
      have h1 : candNew.card = (s.cand \ candDrop).card + candAdd.card :=
        Finset.card_union_of_disjoint hdisj_cand
      have h2 : (s.cand \ candDrop).card + candDrop.card = s.cand.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
      omega
    have hcandAdd_le : candAdd.card ≤ E_m.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hunadd_sub : (remNew.filter fun e => (Sum.inl e.1, Sum.inr e.2) ∉ scc₁.edges) ⊆
        (s.rem.filter fun e => (Sum.inl e.1, Sum.inr e.2) ∉ s.scc.edges) := fun e he => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
      exact Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 h1).1, fun h => h2 (hscc₁_sub h)⟩
    have hunadd_le : (remNew.filter fun e => (Sum.inl e.1, Sum.inr e.2) ∉ scc₁.edges).card ≤
        (s.rem.filter fun e => (Sum.inl e.1, Sum.inr e.2) ∉ s.scc.edges).card :=
      Finset.card_le_card hunadd_sub
    have hEm_pos : 0 < E_m.card := Finset.card_pos.2 hEm_ne
    have hmeas : I.seqMeasure M_z (I.stepExpand s m) < I.seqMeasure M_z s := by
      rw [hs'_eq, seqMeasure_eq, seqMeasure_eq]; dsimp only; omega
    have hcredit : (I.stepExpand s m).scc.work + (I.stepExpand s m).extraWork +
        I.seqCredit M_z (I.stepExpand s m) ≤
        s.scc.work + s.extraWork + I.seqCredit M_z s := by
      rw [hs'_eq, seqCredit_eq, seqCredit_eq]; dsimp only
      rcases htier_dich with hsub_old | hdisj_old
      · obtain ⟨hw, he⟩ := s.scc.addEdgeFinset_potential_bound_sub hsub_old
        have hpot_eq : IncSCCState.potential scc₁.edges = IncSCCState.potential s.scc.edges := by
          rw [he]
        have hecard_eq : scc₁.edges.card = s.scc.edges.card := by rw [he]
        have hmul1 : (4 * Fintype.card (A ⊕ B) + 8) * remNew.card +
            (4 * Fintype.card (A ⊕ B) + 8) * E_m.card =
            (4 * Fintype.card (A ⊕ B) + 8) * s.rem.card := by rw [← Nat.mul_add, hrem_card]
        have hmul2 : (4 * Fintype.card (A ⊕ B) + 4) *
            (remNew.filter fun e => (Sum.inl e.1, Sum.inr e.2) ∉ scc₁.edges).card ≤
            (4 * Fintype.card (A ⊕ B) + 4) *
            (s.rem.filter fun e => (Sum.inl e.1, Sum.inr e.2) ∉ s.scc.edges).card :=
          Nat.mul_le_mul_left _ hunadd_le
        have h4 : 4 * E_m.card ≤ (4 * Fintype.card (A ⊕ B) + 8) * E_m.card :=
          Nat.mul_le_mul_right _ (by omega)
        change scc₁.work = s.scc.work + E_m_dir.card at hw
        rw [hEm_card_eq] at hw
        change scc₁.work + (s.extraWork + E_m.card + candDrop.card) + _ ≤ _
        omega
      · obtain ⟨hpot, hcard⟩ := s.scc.addEdgeFinset_potential_bound_disjoint hinv.hscc_inv hdisj_old
        have hunadd_drop : (remNew.filter fun e => (Sum.inl e.1, Sum.inr e.2) ∉ scc₁.edges).card +
            E_m.card ≤ (s.rem.filter fun e => (Sum.inl e.1, Sum.inr e.2) ∉ s.scc.edges).card := by
          have hEm_unadd : E_m ⊆ s.rem.filter fun e =>
              (Sum.inl e.1, Sum.inr e.2) ∉ s.scc.edges := fun e he =>
            Finset.mem_filter.2 ⟨hEm_sub he,
              hdisj_old _ ((hEm_dir_mem _ _).2 ⟨e.1, e.2, rfl, rfl, he⟩)⟩
          have hdisj_u : Disjoint (remNew.filter fun e => (Sum.inl e.1, Sum.inr e.2) ∉ scc₁.edges)
              E_m := Finset.disjoint_left.2 fun e h1 h2 =>
            (Finset.mem_sdiff.1 (Finset.mem_filter.1 h1).1).2 h2
          rw [← Finset.card_union_of_disjoint hdisj_u]
          exact Finset.card_le_card (Finset.union_subset hunadd_sub hEm_unadd)
        have hmul1 : (4 * Fintype.card (A ⊕ B) + 8) * remNew.card +
            (4 * Fintype.card (A ⊕ B) + 8) * E_m.card =
            (4 * Fintype.card (A ⊕ B) + 8) * s.rem.card := by rw [← Nat.mul_add, hrem_card]
        have hmul2 : (4 * Fintype.card (A ⊕ B) + 4) *
            (remNew.filter fun e => (Sum.inl e.1, Sum.inr e.2) ∉ scc₁.edges).card +
            (4 * Fintype.card (A ⊕ B) + 4) * E_m.card ≤
            (4 * Fintype.card (A ⊕ B) + 4) *
            (s.rem.filter fun e => (Sum.inl e.1, Sum.inr e.2) ∉ s.scc.edges).card := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hunadd_drop
        have hbound_E : (4 * Fintype.card (A ⊕ B) + 1) * E_m.card + 5 * E_m.card ≤
            (4 * Fintype.card (A ⊕ B) + 8) * E_m.card +
            (4 * Fintype.card (A ⊕ B) + 4) * E_m.card := by
          have : (4 * Fintype.card (A ⊕ B) + 1 + 5) * E_m.card ≤
              (4 * Fintype.card (A ⊕ B) + 8 + (4 * Fintype.card (A ⊕ B) + 4)) * E_m.card :=
            Nat.mul_le_mul_right _ (by omega)
          nlinarith
        change scc₁.work + (s.extraWork + E_m.card + candDrop.card) + _ ≤ _
        rw [hEm_card_eq] at hpot hcard
        change scc₁.work + 2 * IncSCCState.potential scc₁.edges ≤ _ at hpot
        change scc₁.edges.card = _ at hcard
        omega
    exact ⟨hinv', hmeas, hcredit⟩
  · -- Subcase 2b: `S(m)` is no longer a sink SCC; keep `rem`, `cand`, `banRank` unchanged.
    have hs'_eq : I.stepExpand s m =
        { s with scc := scc₁, extraWork := s.extraWork + E_m.card } := by
      simp [stepExpand, E_m, E_m_dir, scc₁, hsink1]
    have hdisj_old : ∀ e ∈ E_m_dir, e ∉ s.scc.edges := by
      refine htier_dich.resolve_left fun hsub => hsink1 ?_
      have heq_edges : scc₁.edges = s.scc.edges :=
        (s.scc.addEdgeFinset_potential_bound_sub hsub).2
      have hscc_eq : scc₁.sccOf (Sum.inl m) = s.scc.sccOf (Sum.inl m) := by
        ext x
        rw [IncSCCState.mem_sccOf_iff_diSCC hscc₁_inv,
          IncSCCState.mem_sccOf_iff_diSCC hinv.hscc_inv, heq_edges]
      rw [heq_edges, hscc_eq]; exact hsink
    have hinv' : SeqInv I M₀ M_z (I.stepExpand s m) := by
      rw [hs'_eq]
      refine
        { hM_st := hinv.hM_st
          hseq_ne := hinv.hseq_ne
          hseq_head := hinv.hseq_head
          hseq_last := hinv.hseq_last
          hseq_step := hinv.hseq_step
          hscc_inv := hscc₁_inv
          hscc_back := hscc₁_back
          hscc_no_mm := hscc₁_no_mm
          hscc_no_ww := hscc₁_no_ww
          hscc_fwd_valid := hscc₁_fwd
          hrem_valid := hinv.hrem_valid
          hrem_or_gd := fun a w ha => (hinv.hrem_or_gd a w ha).imp id fun h => hscc₁_sub h
          hgd_rem_tier := fun a w₁ w₂ hr1 hr2 hrk hgd1 => by
            rw [hscc₁_mem] at hgd1 ⊢
            rcases hgd1 with h1 | h1
            · exact Or.inl (hinv.hgd_rem_tier a w₁ w₂ hr1 hr2 hrk h1)
            · obtain ⟨a', w', ha, hw, hmem⟩ := (hEm_dir_mem _ _).1 h1
              rcases Sum.inl.inj ha with rfl; rcases Sum.inr.inj hw with rfl
              have hma : a = m := hEm_fst _ hmem; subst hma
              right; refine (hEm_dir_mem _ _).2 ⟨a, w₂, rfl, rfl, ?_⟩
              by_contra hnot
              have hlt := hEm_strict (a, w₁) hmem w₂ hr2 hnot
              dsimp only at hlt; omega
          hgd_le_rem := hscc₁_le_rem
          hcand_sub_gd := fun a w h =>
            ⟨hscc₁_sub (hinv.hcand_sub_gd a w h).1, (hinv.hcand_sub_gd a w h).2⟩
          hcand_same_scc := hscc₁_same
          hcand_lt_rem := hinv.hcand_lt_rem
          hcand_tied_man := hinv.hcand_tied_man
          hgd_le_cand := hscc₁_le_cand
          hban_le_M := hinv.hban_le_M
          hban_le_cand := hinv.hban_le_cand
          hcand_lt_ban := hinv.hcand_lt_ban
          hgd_not_cand_ge_ban := fun a w hgd hnr hnc => by
            rw [hscc₁_mem] at hgd
            rcases hgd with h1 | h1
            · exact hinv.hgd_not_cand_ge_ban a w h1 hnr hnc
            · obtain ⟨a', w', ha, hw, hmem⟩ := (hEm_dir_mem _ _).1 h1
              rcases Sum.inl.inj ha with rfl; rcases Sum.inr.inj hw with rfl
              exact False.elim (hnr (hEm_sub hmem))
          hban_sound := hinv.hban_sound
          hno_del_stable := hinv.hno_del_stable }
    have hunadd_eq :
        (s.rem.filter fun e => (Sum.inl e.1, Sum.inr e.2) ∉ scc₁.edges).card + E_m.card =
        (s.rem.filter fun e => (Sum.inl e.1, Sum.inr e.2) ∉ s.scc.edges).card := by
      have hdisj_u : Disjoint (s.rem.filter fun e => (Sum.inl e.1, Sum.inr e.2) ∉ scc₁.edges)
          E_m := Finset.disjoint_left.2 fun e h1 h2 =>
        (Finset.mem_filter.1 h1).2
          ((hscc₁_mem _).2 (Or.inr ((hEm_dir_mem _ _).2 ⟨e.1, e.2, rfl, rfl, h2⟩)))
      rw [← Finset.card_union_of_disjoint hdisj_u]
      congr 1; ext e
      simp only [Finset.mem_union, Finset.mem_filter, hscc₁_mem]
      constructor
      · rintro (⟨hr, hnot⟩ | hEm)
        · exact ⟨hr, fun h => hnot (Or.inl h)⟩
        · exact ⟨hEm_sub hEm, hdisj_old _ ((hEm_dir_mem _ _).2 ⟨e.1, e.2, rfl, rfl, hEm⟩)⟩
      · rintro ⟨hr, hnot⟩
        by_cases hEm : e ∈ E_m
        · exact Or.inr hEm
        · left; refine ⟨hr, fun h => ?_⟩
          rcases h with h1 | h2
          · exact hnot h1
          · obtain ⟨a', w', ha, hw, hmem⟩ := (hEm_dir_mem _ _).1 h2
            have h1 := Sum.inl.inj ha; have h2 := Sum.inr.inj hw
            exact hEm (by cases e; dsimp at h1 h2; subst h1; subst h2; exact hmem)
    have hEm_pos : 0 < E_m.card := Finset.card_pos.2 hEm_ne
    have hmeas : I.seqMeasure M_z (I.stepExpand s m) < I.seqMeasure M_z s := by
      rw [hs'_eq, seqMeasure_eq, seqMeasure_eq]; dsimp only; omega
    obtain ⟨hpot, hcard⟩ := s.scc.addEdgeFinset_potential_bound_disjoint hinv.hscc_inv hdisj_old
    rw [hEm_card_eq] at hpot hcard
    have hcredit : (I.stepExpand s m).scc.work + (I.stepExpand s m).extraWork +
        I.seqCredit M_z (I.stepExpand s m) ≤
        s.scc.work + s.extraWork + I.seqCredit M_z s := by
      rw [hs'_eq, seqCredit_eq, seqCredit_eq]; dsimp only
      have hmul : (4 * Fintype.card (A ⊕ B) + 4) *
          (s.rem.filter fun e => (Sum.inl e.1, Sum.inr e.2) ∉ scc₁.edges).card +
          (4 * Fintype.card (A ⊕ B) + 4) * E_m.card =
          (4 * Fintype.card (A ⊕ B) + 4) *
          (s.rem.filter fun e => (Sum.inl e.1, Sum.inr e.2) ∉ s.scc.edges).card := by
        rw [← Nat.mul_add, hunadd_eq]
      have hlin : (4 * Fintype.card (A ⊕ B) + 1) * E_m.card + E_m.card + 2 * E_m.card =
          (4 * Fintype.card (A ⊕ B) + 4) * E_m.card := by ring
      change scc₁.work + 2 * IncSCCState.potential scc₁.edges ≤ _ at hpot
      change scc₁.edges.card = _ at hcard
      change scc₁.work + (s.extraWork + E_m.card) + _ ≤ _
      omega
    exact ⟨hinv', hmeas, hcredit⟩

/-- Transition 3 (`remove-edge-2`, `main.tex:222-225`): prune all candidate edges incident to a
multiply-engaged woman `w` in a sink SCC and tighten `banRank w` strictly below their common rank
(without deleting unexamined edges from `rem` or `G_d`). -/
noncomputable def stepPrune (_I : SMTIInstance A B) (s : SeqState A B) (w : B) (r_w : ℕ) :
    SeqState A B := by
  classical
  let dropW := s.cand.filter fun e => e.2 = w
  exact { s with
          cand := s.cand \ dropW
          banRank := fun w' => if w' = w then min (s.banRank w) r_w else s.banRank w'
          extraWork := s.extraWork + dropW.card }

/-- `stepPrune` preserves `SeqInv`, strictly decreases `seqMeasure`, and never increases
`work + extraWork + seqCredit`. -/
theorem stepPrune_spec {I : SMTIInstance A B} {M₀ M_z : A ≃. B}
    {s : SeqState A B} (hinv : SeqInv I M₀ M_z s)
    {w : B} {m₁ m₂ : A} (hc1 : (m₁, w) ∈ s.cand) (hc2 : (m₂, w) ∈ s.cand) (hne12 : m₁ ≠ m₂) :
    let s' := I.stepPrune s w (I.womanRank w m₁)
    SeqInv I M₀ M_z s' ∧
    I.seqMeasure M_z s' < I.seqMeasure M_z s ∧
    s'.scc.work + s'.extraWork + I.seqCredit M_z s' ≤
      s.scc.work + s.extraWork + I.seqCredit M_z s := by
  classical
  set r_w := I.womanRank w m₁
  set dropW := s.cand.filter fun e => e.2 = w
  have hban_le_old : ∀ w', (I.stepPrune s w r_w).banRank w' ≤ s.banRank w' := by
    intro w'; simp only [stepPrune]; split_ifs with hw'
    · subst hw'; exact Nat.min_le_left _ _
    · exact le_rfl
  have hrank_eq : ∀ a, (a, w) ∈ s.cand → I.womanRank w a = r_w := by
    intro a ha
    have h1 := hinv.hcand_lt_ban a w ha
    have h2 := hinv.hban_le_cand m₁ w hc1
    have h3 := hinv.hcand_lt_ban m₁ w hc1
    have h4 := hinv.hban_le_cand a w ha
    omega
  have hinv' : SeqInv I M₀ M_z (I.stepPrune s w r_w) :=
    { hM_st := hinv.hM_st
      hseq_ne := hinv.hseq_ne
      hseq_head := hinv.hseq_head
      hseq_last := hinv.hseq_last
      hseq_step := hinv.hseq_step
      hscc_inv := hinv.hscc_inv
      hscc_back := hinv.hscc_back
      hscc_no_mm := hinv.hscc_no_mm
      hscc_no_ww := hinv.hscc_no_ww
      hscc_fwd_valid := hinv.hscc_fwd_valid
      hrem_valid := hinv.hrem_valid
      hrem_or_gd := hinv.hrem_or_gd
      hgd_rem_tier := hinv.hgd_rem_tier
      hgd_le_rem := hinv.hgd_le_rem
      hcand_sub_gd := fun a b h => hinv.hcand_sub_gd a b (Finset.mem_sdiff.1 h).1
      hcand_same_scc := fun a b h => hinv.hcand_same_scc a b (Finset.mem_sdiff.1 h).1
      hcand_lt_rem := fun a b₁ b₂ h => hinv.hcand_lt_rem a b₁ b₂ (Finset.mem_sdiff.1 h).1
      hcand_tied_man := fun a b₁ b₂ h1 h2 =>
        hinv.hcand_tied_man a b₁ b₂ (Finset.mem_sdiff.1 h1).1 (Finset.mem_sdiff.1 h2).1
      hgd_le_cand := fun a b₁ b₂ h1 h2 => hinv.hgd_le_cand a b₁ b₂ h1 (Finset.mem_sdiff.1 h2).1
      hban_le_M := fun b a hMb => le_trans (hban_le_old b) (hinv.hban_le_M b a hMb)
      hban_le_cand := fun a b h =>
        le_trans (hban_le_old b) (hinv.hban_le_cand a b (Finset.mem_sdiff.1 h).1)
      hcand_lt_ban := fun a b h => by
        obtain ⟨hc, hnd⟩ := Finset.mem_sdiff.1 h
        have hne_bw : b ≠ w := fun heq => hnd (Finset.mem_filter.2 ⟨hc, heq⟩)
        simpa [stepPrune, hne_bw] using hinv.hcand_lt_ban a b hc
      hgd_not_cand_ge_ban := fun a b hgd hnr hnc => by
        by_cases hc : (a, b) ∈ s.cand
        · have hdrop : (a, b) ∈ dropW := by
            by_contra hnd; exact hnc (Finset.mem_sdiff.2 ⟨hc, hnd⟩)
          have hbw : b = w := (Finset.mem_filter.1 hdrop).2
          subst hbw
          have hrk : I.womanRank b a = r_w := hrank_eq a hc
          simp only [stepPrune, ↓reduceIte, hrk]; exact Nat.min_le_right _ _
        · exact le_trans (hban_le_old b) (hinv.hgd_not_cand_ge_ban a b hgd hnr hc)
      hban_sound := fun N hN hMN a b hNa hMne => by
        have hold := hinv.hban_sound N hN hMN a b hNa hMne
        simp only [stepPrune]; split_ifs with hbw
        · subst hbw
          refine lt_min hold ?_
          by_contra hge; push Not at hge
          exact hinv.not_mem_stable_of_removeEdge2 hc1 hc2 hne12 hge hMne hN hMN hNa
        · exact hold
      hno_del_stable := fun N hN hMN a b hNa hMne => by
        rcases hinv.hno_del_stable N hN hMN a b hNa hMne with hr | hc
        · exact Or.inl hr
        · right; refine Finset.mem_sdiff.2 ⟨hc, fun hdrop => ?_⟩
          have hbw : b = w := (Finset.mem_filter.1 hdrop).2
          subst hbw
          have hrk : I.womanRank b a = r_w := hrank_eq a hc
          exact hinv.not_mem_stable_of_removeEdge2 hc1 hc2 hne12 (le_of_eq hrk.symm)
            hMne hN hMN hNa }
  have hdrop_pos : 0 < dropW.card := Finset.card_pos.2 ⟨(m₁, w), Finset.mem_filter.2 ⟨hc1, rfl⟩⟩
  have hcand_card : (s.cand \ dropW).card + dropW.card = s.cand.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hmeas : I.seqMeasure M_z (I.stepPrune s w r_w) < I.seqMeasure M_z s := by
    rw [seqMeasure_eq, seqMeasure_eq]; unfold stepPrune; dsimp only
    dsimp only [dropW] at hcand_card hdrop_pos; omega
  have hcredit : (I.stepPrune s w r_w).scc.work + (I.stepPrune s w r_w).extraWork +
      I.seqCredit M_z (I.stepPrune s w r_w) ≤
      s.scc.work + s.extraWork + I.seqCredit M_z s := by
    rw [seqCredit_eq, seqCredit_eq]; unfold stepPrune; dsimp only
    dsimp only [dropW] at hcand_card hdrop_pos; omega
  exact ⟨hinv', hmeas, hcredit⟩

/-- Transition 1 (`line:terminate`–`line:update`, `main.tex:227-235`): rotate a perfect-matching
sink SCC `S = s.scc.sccOf v`, append `M_new` to `s.seq`, reset `S` in `G_d` (dropping incoming
edges with `M_new(w) ≻_w m`), insert the new active backward matching edges of `S`, prune
dominated `rem` edges, clear `cand` on `S`, and reset `banRank` on `S`. -/
noncomputable def stepRotate (I : SMTIInstance A B) (M_z : A ≃. B)
    (s : SeqState A B) (v : A ⊕ B)
    (hperf : IsPerfectOnSCC s.cand (s.scc.sccOf v))
    (h1 : ∀ m, Sum.inl m ∈ s.scc.sccOf v → ∀ w, s.M m = some w → Sum.inr w ∈ s.scc.sccOf v)
    (h2 : ∀ w, Sum.inr w ∈ s.scc.sccOf v → ∀ m, s.M.symm w = some m → Sum.inl m ∈ s.scc.sccOf v) :
    SeqState A B := by
  classical
  let S := s.scc.sccOf v
  let M_new := rotateMatching s.M s.cand S hperf h1 h2
  let dropIncoming : Finset ((A ⊕ B) × (A ⊕ B)) :=
    s.scc.edges.filter fun e =>
      match e with
      | (Sum.inl m, Sum.inr w) =>
        Sum.inl m ∉ S ∧ Sum.inr w ∈ S ∧
          ∃ m_new, M_new.symm w = some m_new ∧ I.WomanPref w m_new m
      | _ => False
  let scc₁ := s.scc.resetSinkSCC S dropIncoming
  let newBack : Finset ((A ⊕ B) × (A ⊕ B)) :=
    (sccMen S).biUnion fun m =>
      match M_new m with
      | some w => if M_new m ≠ M_z m then {(Sum.inr w, Sum.inl m)} else ∅
      | none => ∅
  let scc₂ := scc₁.addEdgeFinset newBack
  let remDrop := s.rem.filter fun e =>
    Sum.inr e.2 ∈ S ∧ ∃ m_new, M_new.symm e.2 = some m_new ∧ I.WomanPref e.2 m_new e.1
  let candDrop := s.cand.filter fun e => Sum.inl e.1 ∈ S
  let banNew : B → ℕ := fun w =>
    if Sum.inr w ∈ S then
      match M_new.symm w with | some m => I.womanRank w m | none => 0
    else s.banRank w
  exact { M := M_new
          seq := s.seq ++ [M_new]
          scc := scc₂
          rem := s.rem \ remDrop
          cand := s.cand \ candDrop
          banRank := banNew
          extraWork := s.extraWork + (sccMen S).card + remDrop.card }

/-- `stepRotate` preserves `SeqInv`, strictly decreases `seqMeasure`, and never increases
`work + extraWork + seqCredit`. -/
theorem stepRotate_spec {I : SMTIInstance A B} {M₀ M_z : A ≃. B}
    {s : SeqState A B} (hinv : SeqInv I M₀ M_z s) (hM_z : I.IsWomanOptimal M_z)
    {v : A ⊕ B} (hsink : IsSinkSet s.scc.edges (s.scc.sccOf v))
    (hperf : IsPerfectOnSCC s.cand (s.scc.sccOf v)) :
    let hbi := hinv.matching_bijects_sinkSCC hM_z hsink hperf
    let s' := I.stepRotate M_z s v hperf hbi.1 hbi.2
    SeqInv I M₀ M_z s' ∧
    I.seqMeasure M_z s' < I.seqMeasure M_z s ∧
    s'.scc.work + s'.extraWork + I.seqCredit M_z s' ≤
      s.scc.work + s.extraWork + I.seqCredit M_z s := by
  classical
  intro hbi
  set S := s.scc.sccOf v
  set M_new := rotateMatching s.M s.cand S hperf hbi.1 hbi.2
  have hstrict : I.IsStrictSuccessor s.M M_new :=
    hinv.rotateMatching_isStrictSuccessor hM_z hsink hperf
  have hM_new_st : I.IsSuperStable M_new := hstrict.2.1
  have hM_dom_new : I.Dominates s.M M_new := hstrict.2.2.1.1
  have hw_imp : ∀ w : B, I.WomanOptWeakPref w (M_new.symm w) (s.M.symm w) :=
    womanOptWeakPref_of_dominates hinv.hM_st hM_new_st hM_dom_new
  set dropIncoming : Finset ((A ⊕ B) × (A ⊕ B)) :=
    s.scc.edges.filter fun e =>
      match e with
      | (Sum.inl m, Sum.inr w) =>
        Sum.inl m ∉ S ∧ Sum.inr w ∈ S ∧
          ∃ m_new, M_new.symm w = some m_new ∧ I.WomanPref w m_new m
      | _ => False
  set scc₁ := s.scc.resetSinkSCC S dropIncoming
  set newBack : Finset ((A ⊕ B) × (A ⊕ B)) :=
    (sccMen S).biUnion fun m =>
      match M_new m with
      | some w => if M_new m ≠ M_z m then {(Sum.inr w, Sum.inl m)} else ∅
      | none => ∅
  set scc₂ := scc₁.addEdgeFinset newBack
  set remDrop := s.rem.filter fun e =>
    Sum.inr e.2 ∈ S ∧ ∃ m_new, M_new.symm e.2 = some m_new ∧ I.WomanPref e.2 m_new e.1
  set candDrop := s.cand.filter fun e => Sum.inl e.1 ∈ S
  set banNew : B → ℕ := fun w =>
    if Sum.inr w ∈ S then
      match M_new.symm w with | some m => I.womanRank w m | none => 0
    else s.banRank w
  have hs'_eq : I.stepRotate M_z s v hperf hbi.1 hbi.2 =
      { M := M_new, seq := s.seq ++ [M_new], scc := scc₂, rem := s.rem \ remDrop,
        cand := s.cand \ candDrop, banRank := banNew,
        extraWork := s.extraWork + (sccMen S).card + remDrop.card } := rfl
  have hnewBack_mem : ∀ x y, (x, y) ∈ newBack ↔
      ∃ m w, x = Sum.inr w ∧ y = Sum.inl m ∧ Sum.inl m ∈ S ∧
        M_new m = some w ∧ M_new m ≠ M_z m := by
    intro x y
    simp only [newBack, Finset.mem_biUnion, mem_sccMen]
    constructor
    · rintro ⟨m, hmS, hmem⟩
      cases hMm : M_new m with
      | none => simp [hMm] at hmem
      | some w =>
        have hmem' : (x, y) ∈
            if M_new m ≠ M_z m then ({(Sum.inr w, Sum.inl m)} : Finset _) else ∅ := by
          simpa [hMm] using hmem
        split_ifs at hmem' with hact
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.1 hmem')
          exact ⟨m, w, rfl, rfl, hmS, hMm, hact⟩
        · simp at hmem'
    · rintro ⟨m, w, rfl, rfl, hmS, hMm, hact⟩
      refine ⟨m, hmS, ?_⟩
      have hact' : some w ≠ M_z m := hMm ▸ hact
      simp only [hMm, ite_eq_left hact']
      exact Finset.mem_singleton_self _
  have hnewBack_in_S : ∀ x y, (x, y) ∈ newBack → x ∈ S ∧ y ∈ S := by
    intro x y hmem
    obtain ⟨m, w, rfl, rfl, hmS, hMm, -⟩ := (hnewBack_mem x y).1 hmem
    obtain ⟨w', hw', -⟩ := hperf.2.1 m hmS
    have heq : w' = w := Option.some.inj ((rotateMatching_apply_mem hmS hw').symm.trans hMm)
    exact ⟨heq ▸ (hperf.2.2.2 m w' hw').1 hmS, hmS⟩
  have hnewBack_disj : ∀ e ∈ newBack, e ∉ scc₁.edges := by
    intro ⟨x, y⟩ hmem h1
    obtain ⟨hxS, hyS⟩ := hnewBack_in_S x y hmem
    exact (IncSCCState.mem_edges_resetSinkSCC.1 h1).2.1 ⟨hxS, hyS⟩
  have hscc₁_inv : scc₁.Inv := IncSCCState.inv_resetSinkSCC hinv.hscc_inv hsink dropIncoming
  have hscc₂_inv : scc₂.Inv := scc₁.inv_addEdgeFinset hscc₁_inv newBack
  have hscc₂_mem : ∀ x, x ∈ scc₂.edges ↔ x ∈ scc₁.edges ∨ x ∈ newBack := fun x =>
    IncSCCState.mem_edges_addEdgeFinset
  have hscc₂_sub : scc₁.edges ⊆ scc₂.edges := fun x hx => (hscc₂_mem x).2 (Or.inl hx)
  have hfwd_mem : ∀ m w, (Sum.inl m, Sum.inr w) ∈ scc₂.edges ↔
      (Sum.inl m, Sum.inr w) ∈ s.scc.edges ∧ Sum.inl m ∉ S ∧
        ¬ (Sum.inr w ∈ S ∧ ∃ m_new, M_new.symm w = some m_new ∧ I.WomanPref w m_new m) := by
    intro m w
    rw [hscc₂_mem]
    have hnot_nb : (Sum.inl m, Sum.inr w) ∉ newBack := fun h => by
      obtain ⟨_, _, hbad, _, _, _, _⟩ := (hnewBack_mem _ _).1 h; exact Sum.inl_ne_inr hbad
    rw [or_iff_left hnot_nb, IncSCCState.mem_edges_resetSinkSCC]
    simp only [dropIncoming, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hm_not : Sum.inl m ∉ S := fun hmS => h2 ⟨hmS, hsink _ hmS _ h1⟩
      refine ⟨h1, hm_not, fun ⟨hwS, hex⟩ => h3 ⟨hm_not, hwS, h1, hm_not, hwS, hex⟩⟩
    · rintro ⟨h1, hm_not, hno⟩
      exact ⟨h1, fun h => hm_not h.1, fun ⟨_, hwS, _, _, _, hex⟩ => hno ⟨hwS, hex⟩⟩
  have hscc₂_back : ∀ w m, (Sum.inr w, Sum.inl m) ∈ scc₂.edges ↔
      M_new m = some w ∧ M_new m ≠ M_z m := by
    intro w m
    rw [hscc₂_mem, IncSCCState.mem_edges_resetSinkSCC]
    by_cases hmS : Sum.inl m ∈ S
    · have hnot1 : ¬ ((Sum.inr w, Sum.inl m) ∈ s.scc.edges ∧
          ¬ (Sum.inr w ∈ S ∧ Sum.inl m ∈ S) ∧
          ¬ (Sum.inr w ∉ S ∧ Sum.inl m ∈ S ∧ (Sum.inr w, Sum.inl m) ∈ dropIncoming)) := by
        rintro ⟨h1, h2, _⟩
        have hMm := ((hinv.hscc_back w m).1 h1).1
        exact h2 ⟨hbi.1 m hmS w hMm, hmS⟩
      simp only [hnot1, false_or, hnewBack_mem]
      constructor
      · rintro ⟨m', w', hw, hm, -, hMm, hact⟩
        rcases Sum.inl.inj hm with rfl; rcases Sum.inr.inj hw with rfl; exact ⟨hMm, hact⟩
      · rintro ⟨hMm, hact⟩; exact ⟨m, w, rfl, rfl, hmS, hMm, hact⟩
    · have hnot2 : (Sum.inr w, Sum.inl m) ∉ newBack := fun h => by
        obtain ⟨m', _, _, hm, hm'S, _, _⟩ := (hnewBack_mem _ _).1 h
        exact hmS (Sum.inl.inj hm ▸ hm'S)
      have hM_eq : M_new m = s.M m := rotateMatching_apply_notMem hmS
      simp only [hnot2, or_false, hM_eq, hinv.hscc_back]
      exact ⟨fun h => h.1, fun h => ⟨h, fun h' => hmS h'.2, fun h' => hmS h'.2.1⟩⟩
  have hscc₂_no_mm : ∀ m₁ m₂, (Sum.inl m₁, Sum.inl m₂) ∉ scc₂.edges := by
    intro m₁ m₂ h; rw [hscc₂_mem] at h
    rcases h with h1 | h2
    · exact hinv.hscc_no_mm m₁ m₂ (IncSCCState.mem_edges_resetSinkSCC.1 h1).1
    · obtain ⟨_, _, hbad, _, _, _, _⟩ := (hnewBack_mem _ _).1 h2; exact Sum.inl_ne_inr hbad
  have hscc₂_no_ww : ∀ w₁ w₂, (Sum.inr w₁, Sum.inr w₂) ∉ scc₂.edges := by
    intro w₁ w₂ h; rw [hscc₂_mem] at h
    rcases h with h1 | h2
    · exact hinv.hscc_no_ww w₁ w₂ (IncSCCState.mem_edges_resetSinkSCC.1 h1).1
    · obtain ⟨_, _, _, hbad, _, _, _⟩ := (hnewBack_mem _ _).1 h2; exact Sum.inr_ne_inl hbad
  have hact_of_old : ∀ m w, I.ActiveEdge s.M M_z m w →
      ¬ (Sum.inr w ∈ S ∧ ∃ m_new, M_new.symm w = some m_new ∧ I.WomanPref w m_new m) →
      (Sum.inl m ∈ S → ∀ w_c, (m, w_c) ∈ s.cand → I.ManPref m w_c w) →
      I.ActiveEdge M_new M_z m w := by
    intro m w hact hnot_drop hlt_in
    obtain ⟨hadj, hm_act, ⟨wm, hMm, hwm_lt⟩, ⟨wz, hMz, hw_le⟩, hwM⟩ := hact
    have hw_new : I.WomanWeakPrefOpt w m (M_new.symm w) := by
      by_cases hwS : Sum.inr w ∈ S
      · obtain ⟨m_new, hm_new, -⟩ := hperf.2.2.1 w hwS
        have hM'w : M_new.symm w = some m_new := rotateMatching_symm_apply_mem hwS hm_new
        rw [hM'w]
        by_contra hlt
        exact hnot_drop ⟨hwS, m_new, hM'w, Nat.lt_of_not_ge hlt⟩
      · rw [rotateMatching_symm_apply_notMem hwS]; exact hwM
    by_cases hmS : Sum.inl m ∈ S
    · obtain ⟨w_c, hw_c, -⟩ := hperf.2.1 m hmS
      have hM'm : M_new m = some w_c := rotateMatching_apply_mem hmS hw_c
      have hwc_lt : I.ManPref m w_c w := hlt_in hmS w_c hw_c
      have hact' : M_new m ≠ M_z m := (active_man_iff hM_new_st hM_z m).2
        ⟨w_c, wz, hM'm, hMz, lt_of_lt_of_le hwc_lt hw_le⟩
      exact ⟨hadj, hact', ⟨w_c, hM'm, hwc_lt⟩, ⟨wz, hMz, hw_le⟩, hw_new⟩
    · have hM'm : M_new m = s.M m := rotateMatching_apply_notMem hmS
      exact ⟨hadj, hM'm.symm ▸ hm_act, ⟨wm, hM'm.trans hMm, hwm_lt⟩, ⟨wz, hMz, hw_le⟩, hw_new⟩
  have hkeep_out : ∀ a b, (a, b) ∈ s.scc.edges → a ∉ S → b ∉ S → (a, b) ∈ scc₁.edges :=
    fun a b hab ha hb => IncSCCState.mem_edges_resetSinkSCC.2
      ⟨hab, fun h => ha h.1, fun h => hb h.2.1⟩
  have hinv' : SeqInv I M₀ M_z (I.stepRotate M_z s v hperf hbi.1 hbi.2) := by
    rw [hs'_eq]
    refine
      { hM_st := hM_new_st
        hseq_ne := by simp [hinv.hseq_ne]
        hseq_head := by rw [List.head?_append_of_ne_nil _ hinv.hseq_ne]; exact hinv.hseq_head
        hseq_last := by simp
        hseq_step := fun i hi => by
          rw [List.length_append, List.length_singleton] at hi
          by_cases hi1 : i + 1 < s.seq.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]
            exact hinv.hseq_step i hi1
          · have hieq : i + 1 = s.seq.length := by omega
            have hi_last : i = s.seq.length - 1 := by omega
            have h1 : (s.seq ++ [M_new])[i]'(by rw [List.length_append]; omega) = s.M := by
              rw [List.getElem_append_left (by omega)]
              have hgl := hinv.hseq_last
              rw [List.getLast?_eq_getElem?] at hgl
              have hlt : s.seq.length - 1 < s.seq.length :=
                Nat.sub_lt (List.length_pos_iff.2 hinv.hseq_ne) Nat.one_pos
              simp only [List.getElem?_eq_getElem hlt, Option.some.injEq] at hgl
              simpa [hi_last] using hgl
            have h2 : (s.seq ++ [M_new])[i + 1]'(by rw [List.length_append]; omega) = M_new := by
              rw [List.getElem_append_right (by omega)]
              simp [hieq]
            rw [h1, h2]; exact hstrict
        hscc_inv := hscc₂_inv
        hscc_back := hscc₂_back
        hscc_no_mm := hscc₂_no_mm
        hscc_no_ww := hscc₂_no_ww
        hscc_fwd_valid := fun m w h => by
          obtain ⟨h1, hm_not, hno⟩ := (hfwd_mem m w).1 h
          exact hact_of_old m w (hinv.hscc_fwd_valid m w h1) hno
            (fun hmS => False.elim (hm_not hmS))
        hrem_valid := fun m w h => by
          obtain ⟨hr, hnd⟩ := Finset.mem_sdiff.1 h
          have hno : ¬ (Sum.inr w ∈ S ∧ ∃ m_new, M_new.symm w = some m_new ∧
              I.WomanPref w m_new m) := fun hbad => hnd (Finset.mem_filter.2 ⟨hr, hbad⟩)
          exact hact_of_old m w (hinv.hrem_valid m w hr) hno
            (fun _ w_c hwc => hinv.hcand_lt_rem m w_c w hwc hr)
        hrem_or_gd := fun m w hact_new => by
          obtain ⟨hadj, hm_act, ⟨wm_new, hM'm, hwm_lt⟩, ⟨wz, hMz, hw_le⟩, hw_new⟩ := hact_new
          have hnot_drop : ¬ (Sum.inr w ∈ S ∧ ∃ m_new, M_new.symm w = some m_new ∧
              I.WomanPref w m_new m) := by
            rintro ⟨_, m_new, hM'w, hlt⟩
            rw [hM'w] at hw_new
            have h1 : I.womanRank w m ≤ I.womanRank w m_new := hw_new
            have h2 : I.womanRank w m_new < I.womanRank w m := hlt
            omega
          have hact_old : I.ActiveEdge s.M M_z m w := by
            have hsameA := same_matchedMen_of_isSuperStable hinv.hM_st hM_new_st
            cases hMm : s.M m with
            | none =>
              have hmem : m ∈ matchedMen M_new := by simp [hM'm]
              rw [← hsameA] at hmem; simp [hMm] at hmem
            | some wm_old =>
              have hle_m : I.manRank m wm_old ≤ I.manRank m wm_new := by
                have := hM_dom_new m; rwa [hMm, hM'm] at this
              have hlt_old : I.ManPref m wm_old w := lt_of_le_of_lt hle_m hwm_lt
              have hact_m : s.M m ≠ M_z m := (active_man_iff hinv.hM_st hM_z m).2
                ⟨wm_old, wz, hMm, hMz, lt_of_lt_of_le hlt_old hw_le⟩
              have hw_old : I.WomanWeakPrefOpt w m (s.M.symm w) := by
                have hi := hw_imp w
                cases hMw : s.M.symm w with
                | none => trivial
                | some m₀ =>
                  rw [hMw] at hi
                  cases hM'w : M_new.symm w with
                  | none => rw [hM'w] at hi; exact False.elim hi
                  | some m₁ => rw [hM'w] at hi hw_new; exact le_trans hw_new hi
              exact ⟨hadj, hact_m, ⟨wm_old, hMm, hlt_old⟩, ⟨wz, hMz, hw_le⟩, hw_old⟩
          rcases hinv.hrem_or_gd m w hact_old with hr | hgd
          · exact Or.inl (Finset.mem_sdiff.2 ⟨hr, fun hd => hnot_drop (Finset.mem_filter.1 hd).2⟩)
          · by_cases hmS : Sum.inl m ∈ S
            · obtain ⟨w_c, hw_c, -⟩ := hperf.2.1 m hmS
              have hwc_eq : w_c = wm_new :=
                Option.some.inj ((rotateMatching_apply_mem hmS hw_c).symm.trans hM'm)
              have hle := hinv.hgd_le_cand m w w_c hgd hw_c
              rw [hwc_eq] at hle
              exact False.elim (Nat.not_le_of_gt hwm_lt hle)
            · exact Or.inr ((hfwd_mem m w).2 ⟨hgd, hmS, hnot_drop⟩)
        hgd_rem_tier := fun m w₁ w₂ hr1 hr2 hrk hgd1 => by
          obtain ⟨hr1', hnd1⟩ := Finset.mem_sdiff.1 hr1
          obtain ⟨hr2', hnd2⟩ := Finset.mem_sdiff.1 hr2
          obtain ⟨hgd1', hm_not, _⟩ := (hfwd_mem m w₁).1 hgd1
          have hno2 : ¬ (Sum.inr w₂ ∈ S ∧ ∃ m_new, M_new.symm w₂ = some m_new ∧
              I.WomanPref w₂ m_new m) := fun hbad => hnd2 (Finset.mem_filter.2 ⟨hr2', hbad⟩)
          exact (hfwd_mem m w₂).2 ⟨hinv.hgd_rem_tier m w₁ w₂ hr1' hr2' hrk hgd1', hm_not, hno2⟩
        hgd_le_rem := fun m w₁ w₂ h1 h2 =>
          hinv.hgd_le_rem m w₁ w₂ ((hfwd_mem m w₁).1 h1).1 (Finset.mem_sdiff.1 h2).1
        hcand_sub_gd := fun m w hc => by
          obtain ⟨hc', hnd⟩ := Finset.mem_sdiff.1 hc
          have hm_not : Sum.inl m ∉ S := fun hmS => hnd (Finset.mem_filter.2 ⟨hc', hmS⟩)
          have hw_not : Sum.inr w ∉ S := fun hwS => hm_not ((hperf.2.2.2 m w hc').2 hwS)
          obtain ⟨hgd', hnr'⟩ := hinv.hcand_sub_gd m w hc'
          exact ⟨(hfwd_mem m w).2 ⟨hgd', hm_not, fun h => hw_not h.1⟩,
            fun hr => hnr' (Finset.mem_sdiff.1 hr).1⟩
        hcand_same_scc := fun m w hc => by
          obtain ⟨hc', hnd⟩ := Finset.mem_sdiff.1 hc
          have hm_not : Sum.inl m ∉ S := fun hmS => hnd (Finset.mem_filter.2 ⟨hc', hmS⟩)
          have hw_not : Sum.inr w ∉ S := fun hwS => hm_not ((hperf.2.2.2 m w hc').2 hwS)
          have hdiscc := (IncSCCState.ord_eq_iff_diSCC hinv.hscc_inv _ _).1
            (hinv.hcand_same_scc m w hc')
          have hdiscc1 : DiSCC scc₁.edges (Sum.inl m) (Sum.inr w) :=
            ⟨diReach_of_keep_outside_sink hsink hkeep_out hw_not hdiscc.1,
             diReach_of_keep_outside_sink hsink hkeep_out hm_not hdiscc.2⟩
          exact (IncSCCState.ord_eq_iff_diSCC hscc₂_inv _ _).2 (diSCC_mono hscc₂_sub hdiscc1)
        hcand_lt_rem := fun m w₁ w₂ hc hr =>
          hinv.hcand_lt_rem m w₁ w₂ (Finset.mem_sdiff.1 hc).1 (Finset.mem_sdiff.1 hr).1
        hcand_tied_man := fun m w₁ w₂ h1 h2 =>
          hinv.hcand_tied_man m w₁ w₂ (Finset.mem_sdiff.1 h1).1 (Finset.mem_sdiff.1 h2).1
        hgd_le_cand := fun m w₁ w₂ h1 h2 =>
          hinv.hgd_le_cand m w₁ w₂ ((hfwd_mem m w₁).1 h1).1 (Finset.mem_sdiff.1 h2).1
        hban_le_M := fun w m hMw => by
          dsimp only [banNew]; split_ifs with hwS
          · rw [hMw]
          · rw [rotateMatching_symm_apply_notMem hwS] at hMw
            exact hinv.hban_le_M w m hMw
        hban_le_cand := fun m w hc => by
          obtain ⟨hc', hnd⟩ := Finset.mem_sdiff.1 hc
          have hm_not : Sum.inl m ∉ S := fun hmS => hnd (Finset.mem_filter.2 ⟨hc', hmS⟩)
          have hw_not : Sum.inr w ∉ S := fun hwS => hm_not ((hperf.2.2.2 m w hc').2 hwS)
          dsimp only [banNew]; rw [ite_eq_right hw_not]; exact hinv.hban_le_cand m w hc'
        hcand_lt_ban := fun m w hc => by
          obtain ⟨hc', hnd⟩ := Finset.mem_sdiff.1 hc
          have hm_not : Sum.inl m ∉ S := fun hmS => hnd (Finset.mem_filter.2 ⟨hc', hmS⟩)
          have hw_not : Sum.inr w ∉ S := fun hwS => hm_not ((hperf.2.2.2 m w hc').2 hwS)
          dsimp only [banNew]; rw [ite_eq_right hw_not]; exact hinv.hcand_lt_ban m w hc'
        hgd_not_cand_ge_ban := fun m w hgd hnr hnc => by
          obtain ⟨hgd', hm_not, hno⟩ := (hfwd_mem m w).1 hgd
          by_cases hwS : Sum.inr w ∈ S
          · obtain ⟨m_new, hm_new, -⟩ := hperf.2.2.1 w hwS
            have hM'w : M_new.symm w = some m_new := rotateMatching_symm_apply_mem hwS hm_new
            dsimp only [banNew]; rw [ite_eq_left hwS, hM'w]
            by_contra hlt; push Not at hlt
            have hnr' : (m, w) ∉ s.rem := fun hr =>
              hnr (Finset.mem_sdiff.2 ⟨hr, fun hd => hno (Finset.mem_filter.1 hd).2⟩)
            have hnc' : (m, w) ∉ s.cand := fun hc =>
              hnc (Finset.mem_sdiff.2 ⟨hc, fun hd => hm_not (Finset.mem_filter.1 hd).2⟩)
            have hban_le := hinv.hgd_not_cand_ge_ban m w hgd' hnr' hnc'
            have hlt_ban := hinv.hcand_lt_ban m_new w hm_new
            exact hno ⟨hwS, m_new, hM'w, lt_of_lt_of_le hlt_ban hban_le⟩
          · dsimp only [banNew]; rw [ite_eq_right hwS]
            have hnr' : (m, w) ∉ s.rem := fun hr =>
              hnr (Finset.mem_sdiff.2 ⟨hr, fun hd => hwS (Finset.mem_filter.1 hd).2.1⟩)
            have hnc' : (m, w) ∉ s.cand := fun hc =>
              hnc (Finset.mem_sdiff.2 ⟨hc, fun hd => hm_not (Finset.mem_filter.1 hd).2⟩)
            exact hinv.hgd_not_cand_ge_ban m w hgd' hnr' hnc'
        hban_sound := fun N hN hMN m w hNm hMne => by
          dsimp only [banNew]; split_ifs with hwS
          · have hw_impN := womanOptWeakPref_of_dominates hM_new_st hN hMN w
            have hNw : N.symm w = some m := N.eq_some_iff.2 hNm
            obtain ⟨m_new, hm_new, -⟩ := hperf.2.2.1 w hwS
            have hM'w : M_new.symm w = some m_new := rotateMatching_symm_apply_mem hwS hm_new
            rw [hM'w]
            have hle : I.womanRank w m ≤ I.womanRank w m_new := by rwa [hNw, hM'w] at hw_impN
            have hne_m : m ≠ m_new := fun h =>
              hMne (M_new.eq_some_iff.1 (hM'w.trans (congrArg some h.symm)))
            exact Nat.lt_of_le_of_ne hle fun h =>
              hne_m (eq_of_womanIndiff_isSuperStable hN hM_new_st hNw hM'w h)
          · have hMne_old : s.M m ≠ some w := fun h => by
              have hMw : s.M.symm w = some m := s.M.eq_some_iff.2 h
              have hM'w : M_new.symm w = some m := (rotateMatching_symm_apply_notMem hwS).trans hMw
              exact hMne (M_new.eq_some_iff.1 hM'w)
            exact hinv.hban_sound N hN (I.dominates_trans hM_dom_new hMN) m w hNm hMne_old
        hno_del_stable := fun N hN hMN m w hNm hMne => by
          have hMne_old : s.M m ≠ some w := fun hMm => by
            by_cases hmS : Sum.inl m ∈ S
            · obtain ⟨w_new, hw_new, -⟩ := hperf.2.1 m hmS
              have hM'm : M_new m = some w_new := rotateMatching_apply_mem hmS hw_new
              obtain ⟨-, -, ⟨wm, hMm', hlt⟩, -, -⟩ :=
                hinv.hscc_fwd_valid m w_new (hinv.hcand_sub_gd m w_new hw_new).1
              have hww : wm = w := Option.some.inj (hMm'.symm.trans hMm)
              have hle : I.manRank m w_new ≤ I.manRank m w := by
                have := hMN m; rwa [hM'm, hNm] at this
              have hlt' : I.manRank m w < I.manRank m w_new := hww ▸ hlt
              omega
            · exact hMne ((rotateMatching_apply_notMem hmS).trans hMm)
          rcases hinv.hno_del_stable N hN (I.dominates_trans hM_dom_new hMN) m w hNm hMne_old with
              hr | hc
          · left; refine Finset.mem_sdiff.2 ⟨hr, fun hd => ?_⟩
            obtain ⟨_, _, m_new, hM'w, hlt⟩ := Finset.mem_filter.1 hd
            have hw_impN := womanOptWeakPref_of_dominates hM_new_st hN hMN w
            have hNw : N.symm w = some m := N.eq_some_iff.2 hNm
            rw [hNw, hM'w] at hw_impN
            have h1 : I.womanRank w m ≤ I.womanRank w m_new := hw_impN
            have h2 : I.womanRank w m_new < I.womanRank w m := hlt
            omega
          · right; refine Finset.mem_sdiff.2 ⟨hc, fun hd => ?_⟩
            have hmS : Sum.inl m ∈ S := (Finset.mem_filter.1 hd).2
            exact hMne (rotateMatching_apply_mem hmS hc) }
  -- Cardinality, measure, and amortized credit bounds for `stepRotate`.
  set k := (sccMen S).card
  have hk_pos : 0 < k := Finset.card_pos.2 ⟨hperf.1.choose,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hperf.1.choose_spec⟩⟩
  have hpSet_drop : (I.pSet M_z \ I.pSet M_new).card + k ≤ (I.pSet M_z \ I.pSet s.M).card := by
    let f : A → A × B := fun m =>
      if hm : Sum.inl m ∈ S then (m, (hperf.2.1 m hm).choose)
      else (m, (hperf.2.1 hperf.1.choose hperf.1.choose_spec).choose)
    have hf_inj : Set.InjOn f (sccMen S) := fun m₁ hm₁ m₂ hm₂ heq => by
      have h1 : Sum.inl m₁ ∈ S := (Finset.mem_filter.1 (Finset.mem_coe.1 hm₁)).2
      have h2 : Sum.inl m₂ ∈ S := (Finset.mem_filter.1 (Finset.mem_coe.1 hm₂)).2
      dsimp only [f] at heq; rw [dite_eq_left h1, dite_eq_left h2] at heq
      exact (Prod.mk.inj heq).1
    have hf_sub : (sccMen S).image f ⊆ I.pSet M_z \ I.pSet s.M := by
      intro e he
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 he
      have hmS : Sum.inl m ∈ S := (Finset.mem_filter.1 hm).2
      dsimp only [f]; rw [dite_eq_left hmS]
      set w_new := (hperf.2.1 m hmS).choose
      have hw_new : (m, w_new) ∈ s.cand := (hperf.2.1 m hmS).choose_spec.1
      obtain ⟨hadj, -, ⟨wm, hMm, hlt⟩, ⟨wz, hMz, hle⟩, -⟩ :=
        hinv.hscc_fwd_valid m w_new (hinv.hcand_sub_gd m w_new hw_new).1
      refine Finset.mem_sdiff.2 ⟨mem_pSet.2 ⟨hadj, by rw [hMz]; exact hle⟩, fun hmem => ?_⟩
      have hle' := (mem_pSet.1 hmem).2
      rw [hMm] at hle'
      exact Nat.not_lt_of_ge hle' hlt
    have hf_disj : Disjoint (I.pSet M_z \ I.pSet M_new) ((sccMen S).image f) := by
      refine Finset.disjoint_right.2 fun e he hmem => ?_
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 he
      have hmS : Sum.inl m ∈ S := (Finset.mem_filter.1 hm).2
      dsimp only [f] at hmem; rw [dite_eq_left hmS] at hmem
      set w_new := (hperf.2.1 m hmS).choose
      have hw_new : (m, w_new) ∈ s.cand := (hperf.2.1 m hmS).choose_spec.1
      have hM'm : M_new m = some w_new := rotateMatching_apply_mem hmS hw_new
      have hadj := (hinv.hscc_fwd_valid m w_new (hinv.hcand_sub_gd m w_new hw_new).1).1
      exact (Finset.mem_sdiff.1 hmem).2 (mem_pSet.2 ⟨hadj, by rw [hM'm]; exact le_rfl⟩)
    have hsub_new : I.pSet M_z \ I.pSet M_new ⊆ I.pSet M_z \ I.pSet s.M := by
      intro e he
      obtain ⟨hz, hnm⟩ := Finset.mem_sdiff.1 he
      exact Finset.mem_sdiff.2 ⟨hz, fun hm =>
        hnm ((pSet_subset_iff_dominates hinv.hM_st hM_new_st).2 hM_dom_new hm)⟩
    have hcard_img : ((sccMen S).image f).card = k := Finset.card_image_of_injOn hf_inj
    rw [← hcard_img, ← Finset.card_union_of_disjoint hf_disj]
    exact Finset.card_le_card (Finset.union_subset hsub_new hf_sub)
  have hcandDrop_card : candDrop.card = k := by
    let g : A → A × B := fun m =>
      if hm : Sum.inl m ∈ S then (m, (hperf.2.1 m hm).choose)
      else (m, (hperf.2.1 hperf.1.choose hperf.1.choose_spec).choose)
    have hEq : candDrop = (sccMen S).image g := by
      ext ⟨m, w⟩
      simp only [candDrop, Finset.mem_filter, Finset.mem_image, mem_sccMen]
      constructor
      · rintro ⟨hc, hmS⟩
        refine ⟨m, hmS, ?_⟩
        dsimp only [g]; rw [dite_eq_left hmS]
        exact Prod.ext rfl ((hperf.2.1 m hmS).unique (hperf.2.1 m hmS).choose_spec.1 hc)
      · rintro ⟨m', hm'S, heq⟩
        dsimp only [g] at heq; rw [dite_eq_left hm'S] at heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨(hperf.2.1 m' hm'S).choose_spec.1, hm'S⟩
    rw [hEq, Finset.card_image_of_injOn]
    intro m₁ hm₁ m₂ hm₂ heq
    have h1 : Sum.inl m₁ ∈ S := (Finset.mem_filter.1 (Finset.mem_coe.1 hm₁)).2
    have h2 : Sum.inl m₂ ∈ S := (Finset.mem_filter.1 (Finset.mem_coe.1 hm₂)).2
    dsimp only [g] at heq; rw [dite_eq_left h1, dite_eq_left h2] at heq
    exact (Prod.mk.inj heq).1
  have hnewBack_card : newBack.card ≤ k := by
    let b : A → Finset ((A ⊕ B) × (A ⊕ B)) := fun m =>
      match M_new m with
      | some w => if M_new m ≠ M_z m then {(Sum.inr w, Sum.inl m)} else ∅
      | none => ∅
    calc newBack.card
        ≤ ∑ m ∈ sccMen S, (b m).card := Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ sccMen S, 1 := Finset.sum_le_sum fun m _ => by
            dsimp only [b]
            cases M_new m with
            | none => simp
            | some w => split_ifs <;> simp
      _ = k := by simp [k]
  have hunadd_le :
      ((s.rem \ remDrop).filter fun e => (Sum.inl e.1, Sum.inr e.2) ∉ scc₂.edges).card ≤
      (s.rem.filter fun e => (Sum.inl e.1, Sum.inr e.2) ∉ s.scc.edges).card := by
    refine Finset.card_le_card fun e he => ?_
    obtain ⟨hrem', hnot2⟩ := Finset.mem_filter.1 he
    obtain ⟨hrem, hnd⟩ := Finset.mem_sdiff.1 hrem'
    refine Finset.mem_filter.2 ⟨hrem, fun hgd => hnot2 ((hfwd_mem e.1 e.2).2 ⟨hgd, ?_, ?_⟩)⟩
    · intro hmS
      obtain ⟨w_c, hw_c, -⟩ := hperf.2.1 e.1 hmS
      have h1 := hinv.hgd_le_cand e.1 e.2 w_c hgd hw_c
      have h2 := hinv.hcand_lt_rem e.1 w_c e.2 hw_c hrem
      omega
    · intro hbad; exact hnd (Finset.mem_filter.2 ⟨hrem, hbad⟩)
  have hrem_card : (s.rem \ remDrop).card + remDrop.card = s.rem.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hcand_card : (s.cand \ candDrop).card + k = s.cand.card := by
    rw [← hcandDrop_card]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hmeas : I.seqMeasure M_z (I.stepRotate M_z s v hperf hbi.1 hbi.2) < I.seqMeasure M_z s := by
    rw [hs'_eq, seqMeasure_eq, seqMeasure_eq]; dsimp only; omega
  have hcredit : (I.stepRotate M_z s v hperf hbi.1 hbi.2).scc.work +
      (I.stepRotate M_z s v hperf hbi.1 hbi.2).extraWork +
      I.seqCredit M_z (I.stepRotate M_z s v hperf hbi.1 hbi.2) ≤
      s.scc.work + s.extraWork + I.seqCredit M_z s := by
    rw [hs'_eq, seqCredit_eq, seqCredit_eq]; dsimp only
    have hreset := s.scc.resetSinkSCC_potential_bound hsink dropIncoming
    obtain ⟨hadd_pot, hadd_card⟩ :=
      scc₁.addEdgeFinset_potential_bound_disjoint hscc₁_inv hnewBack_disj
    have hsub1 : scc₁.edges.card ≤ s.scc.edges.card :=
      Finset.card_le_card fun e he => (IncSCCState.mem_edges_resetSinkSCC.1 he).1
    have hmul_rem : (4 * Fintype.card (A ⊕ B) + 8) * (s.rem \ remDrop).card +
        (4 * Fintype.card (A ⊕ B) + 8) * remDrop.card =
        (4 * Fintype.card (A ⊕ B) + 8) * s.rem.card := by rw [← Nat.mul_add, hrem_card]
    have hmul_unadd : (4 * Fintype.card (A ⊕ B) + 4) *
        ((s.rem \ remDrop).filter fun e => (Sum.inl e.1, Sum.inr e.2) ∉ scc₂.edges).card ≤
        (4 * Fintype.card (A ⊕ B) + 4) *
        (s.rem.filter fun e => (Sum.inl e.1, Sum.inr e.2) ∉ s.scc.edges).card :=
      Nat.mul_le_mul_left _ hunadd_le
    have hmul_pSet : (5 * Fintype.card (A ⊕ B) + 6) * (I.pSet M_z \ I.pSet M_new).card +
        (5 * Fintype.card (A ⊕ B) + 6) * k ≤
        (5 * Fintype.card (A ⊕ B) + 6) * (I.pSet M_z \ I.pSet s.M).card := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hpSet_drop
    have hmul_nb : (4 * Fintype.card (A ⊕ B) + 1) * newBack.card ≤
        (4 * Fintype.card (A ⊕ B) + 1) * k := Nat.mul_le_mul_left _ hnewBack_card
    have hn_le_nk : Fintype.card (A ⊕ B) ≤ Fintype.card (A ⊕ B) * k :=
      Nat.le_mul_of_pos_right _ hk_pos
    have hlin_k : Fintype.card (A ⊕ B) + (4 * Fintype.card (A ⊕ B) + 1) * k + k + 2 * k ≤
        (5 * Fintype.card (A ⊕ B) + 6) * k + 2 * k := by
      have : (4 * Fintype.card (A ⊕ B) + 1) * k + Fintype.card (A ⊕ B) * k + 3 * k =
          (5 * Fintype.card (A ⊕ B) + 4) * k := by ring
      have : (5 * Fintype.card (A ⊕ B) + 4) * k ≤ (5 * Fintype.card (A ⊕ B) + 6) * k :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hlin_rem : remDrop.card ≤ (4 * Fintype.card (A ⊕ B) + 8) * remDrop.card :=
      Nat.le_mul_of_pos_left _ (by omega)
    change scc₁.work + 2 * IncSCCState.potential scc₁.edges ≤
      s.scc.work + 2 * IncSCCState.potential s.scc.edges + Fintype.card (A ⊕ B) +
      (s.scc.edges.card - scc₁.edges.card) at hreset
    change scc₂.work + 2 * IncSCCState.potential scc₂.edges ≤ _ at hadd_pot
    change scc₂.edges.card = _ at hadd_card
    change scc₂.work + (s.extraWork + k + remDrop.card) + _ ≤ _
    omega
  exact ⟨hinv', hmeas, hcredit⟩

/-- One step of Algorithm 2 (`alg:seq-super-stable`, `main.tex:211-236`):
1. If an active man in a sink SCC has zero candidate degree, run `stepExpand`.
2. Else if a woman in a sink SCC is multiply engaged in `s.cand`, run `stepPrune`.
3. Else pick an active sink SCC (guaranteed by Lemma 15), where `s.cand` is a perfect matching,
   and run `stepRotate`. -/
noncomputable def seqStep (I : SMTIInstance A B) {M₀ M_z : A ≃. B}
    (hM_z : I.IsWomanOptimal M_z) (s : SeqState A B) (hinv : SeqInv I M₀ M_z s)
    (hne : s.M ≠ M_z) : SeqState A B := by
  classical
  exact if h1 : ∃ m : A, s.M m ≠ M_z m ∧ IsSinkSet s.scc.edges (s.scc.sccOf (Sum.inl m)) ∧
      ∀ w, (m, w) ∉ s.cand then
    I.stepExpand s h1.choose
  else if h2 : ∃ w : B, IsSinkSet s.scc.edges (s.scc.sccOf (Sum.inr w)) ∧
      ∃ m₁ m₂ : A, m₁ ≠ m₂ ∧ (m₁, w) ∈ s.cand ∧ (m₂, w) ∈ s.cand then
    I.stepPrune s h2.choose (I.womanRank h2.choose h2.choose_spec.2.choose)
  else
    let hex := hinv.exists_active_sink_scc_of_ne_womanOpt hM_z hne
    let v := hex.choose
    let hv := hex.choose_spec
    have hdeg_m : ∀ m : A, Sum.inl m ∈ s.scc.sccOf v → ∃ w : B, (m, w) ∈ s.cand := by
      intro m hm
      by_contra hno; push Not at hno
      have hscc_eq : s.scc.sccOf (Sum.inl m) = s.scc.sccOf v := by
        ext x; simp only [IncSCCState.mem_sccOf]; rw [IncSCCState.mem_sccOf.1 hm]
      exact h1 ⟨m, hv.2.2.1 m hm, hscc_eq ▸ hv.1, hno⟩
    have hdeg_w : ∀ w : B, Sum.inr w ∈ s.scc.sccOf v →
        ∀ m₁ m₂ : A, (m₁, w) ∈ s.cand → (m₂, w) ∈ s.cand → m₁ = m₂ := by
      intro w hw m₁ m₂ hc1 hc2
      by_contra hne12
      have hscc_eq : s.scc.sccOf (Sum.inr w) = s.scc.sccOf v := by
        ext x; simp only [IncSCCState.mem_sccOf]; rw [IncSCCState.mem_sccOf.1 hw]
      exact h2 ⟨w, hscc_eq ▸ hv.1, m₁, m₂, hne12, hc1, hc2⟩
    have hperf : IsPerfectOnSCC s.cand (s.scc.sccOf v) :=
      hinv.isPerfectOnSCC_of_sink_ready hv.1 ⟨hv.2.1.choose, hv.2.1.choose_spec.1⟩
        hv.2.2.2 hdeg_m hdeg_w
    let hbi := hinv.matching_bijects_sinkSCC hM_z hv.1 hperf
    I.stepRotate M_z s v hperf hbi.1 hbi.2

/-- `seqStep` preserves `SeqInv`, strictly decreases `seqMeasure`, and never increases
`work + extraWork + seqCredit`. -/
theorem seqStep_spec {I : SMTIInstance A B} {M₀ M_z : A ≃. B}
    (hM_z : I.IsWomanOptimal M_z) (s : SeqState A B) (hinv : SeqInv I M₀ M_z s)
    (hne : s.M ≠ M_z) :
    let s' := I.seqStep hM_z s hinv hne
    SeqInv I M₀ M_z s' ∧
    I.seqMeasure M_z s' < I.seqMeasure M_z s ∧
    s'.scc.work + s'.extraWork + I.seqCredit M_z s' ≤
      s.scc.work + s.extraWork + I.seqCredit M_z s := by
  classical
  unfold seqStep
  split_ifs with h1 h2
  · exact stepExpand_spec hinv hM_z h1.choose_spec.1 h1.choose_spec.2.1 h1.choose_spec.2.2
  · obtain ⟨-, m₁, hm₁⟩ := h2.choose_spec
    exact stepPrune_spec hinv h2.choose_spec.2.choose_spec.choose_spec.2.1
      h2.choose_spec.2.choose_spec.choose_spec.2.2 h2.choose_spec.2.choose_spec.choose_spec.1
  · exact stepRotate_spec hinv hM_z
      (hinv.exists_active_sink_scc_of_ne_womanOpt hM_z hne).choose_spec.1 _

/-- Well-founded loop executing `seqStep` until `s.M = M_z`. -/
noncomputable def seqRun (I : SMTIInstance A B) {M₀ M_z : A ≃. B}
    (hM_z : I.IsWomanOptimal M_z) (s : SeqState A B) (hinv : SeqInv I M₀ M_z s) :
    SeqState A B :=
  let _ : Decidable (s.M ≠ M_z) := Classical.propDecidable _
  if hne : s.M ≠ M_z then
    let s' := I.seqStep hM_z s hinv hne
    have hsp := seqStep_spec hM_z s hinv hne
    I.seqRun hM_z s' hsp.1
  else s
termination_by I.seqMeasure M_z s
decreasing_by exact hsp.2.1

/-- `seqRun` terminates at `s_final.M = M_z` preserving `SeqInv` and `work + extraWork + credit`. -/
theorem seqRun_spec {I : SMTIInstance A B} {M₀ M_z : A ≃. B}
    (hM_z : I.IsWomanOptimal M_z) (s : SeqState A B) (hinv : SeqInv I M₀ M_z s) :
    let sf := I.seqRun hM_z s hinv
    SeqInv I M₀ M_z sf ∧ sf.M = M_z ∧
    sf.scc.work + sf.extraWork + I.seqCredit M_z sf ≤
      s.scc.work + s.extraWork + I.seqCredit M_z s := by
  classical
  unfold seqRun
  split_ifs with hne
  · have hsp := seqStep_spec hM_z s hinv hne
    have ih := seqRun_spec hM_z (I.seqStep hM_z s hinv hne) hsp.1
    exact ⟨ih.1, ih.2.1, le_trans ih.2.2 hsp.2.2⟩
  · push Not at hne
    exact ⟨hinv, hne, le_rfl⟩
termination_by I.seqMeasure M_z s
decreasing_by exact hsp.2.1

/-- Full Algorithm 2 (`alg:seq-super-stable`, `main.tex:199-237`): runs Irving–Manlove for `M₀`
and `M_z`, then executes `seqRun` from `seqInit`, returning `some [M₀, M₁, …, M_z]` iff a
super-stable matching exists. -/
noncomputable def computeMaximalSequence (I : SMTIInstance A B) : Option (List (A ≃. B)) :=
  match hM₀ : manOptimalAlg I, hM_z : womanOptimalAlg I with
  | some M₀, some M_z =>
    have hM₀opt := (manOptimalAlg_spec I).1 M₀ hM₀
    have hM_zopt := (womanOptimalAlg_spec I).1 M_z hM_z
    some (I.seqRun hM_zopt (I.seqInit M₀ M_z) (seqInit_inv hM₀opt hM_zopt)).seq
  | _, _ => none

/-- Exact elementary-operation cost of Algorithm 2 (`main.tex:291-297`):
Irving–Manlove for `M₀` (`manOptimalCost I`) + Irving–Manlove for `M_z`
(`manOptimalCost I.swap`) + final dynamic SCC work + non-SCC work. -/
noncomputable def seqAlgCost (I : SMTIInstance A B) : ℕ :=
  manOptimalCost I + manOptimalCost I.swap +
  match hM₀ : manOptimalAlg I, hM_z : womanOptimalAlg I with
  | some M₀, some M_z =>
    have hM₀opt := (manOptimalAlg_spec I).1 M₀ hM₀
    have hM_zopt := (womanOptimalAlg_spec I).1 M_z hM_z
    let sf := I.seqRun hM_zopt (I.seqInit M₀ M_z) (seqInit_inv hM₀opt hM_zopt)
    sf.scc.work + sf.extraWork
  | _, _ => 0

/-- **Theorem 16 (Correctness of Algorithm 2, `main.tex:283-288`)**:
1. Whenever `computeMaximalSequence I = some L`, `L` is a non-empty maximal sequence of
   super-stable matchings starting at the man-optimal matching `M₀`, ending at the woman-optimal
   matching `M_z`, with every consecutive pair a strict successor (`I.IsStrictSuccessor`), and
   `L.map I.pSet` is a maximal chain (`IsMaximalChain`) in `I.pSetRing`.
2. `computeMaximalSequence I = none` iff `I` admits no super-stable matching. -/
theorem computeMaximalSequence_spec (I : SMTIInstance A B) :
    (∀ L, I.computeMaximalSequence = some L →
      L ≠ [] ∧
      (∃ M₀, L.head? = some M₀ ∧ I.IsManOptimal M₀) ∧
      (∃ M_z, L.getLast? = some M_z ∧ I.IsWomanOptimal M_z) ∧
      (∀ M ∈ L, I.IsSuperStable M) ∧
      (∀ i (hi : i + 1 < L.length), I.IsStrictSuccessor L[i] L[i + 1])) ∧
    (I.computeMaximalSequence = none → ∀ M, ¬ I.IsSuperStable M) := by
  constructor
  · intro L hL
    unfold computeMaximalSequence at hL
    split at hL
    · rename_i M₀ M_z hM₀ hM_z
      have hM₀opt := (manOptimalAlg_spec I).1 M₀ hM₀
      have hM_zopt := (womanOptimalAlg_spec I).1 M_z hM_z
      have hsp := seqRun_spec hM_zopt (I.seqInit M₀ M_z) (seqInit_inv hM₀opt hM_zopt)
      have hLeq : L = (I.seqRun hM_zopt (I.seqInit M₀ M_z) (seqInit_inv hM₀opt hM_zopt)).seq :=
        (Option.some.inj hL).symm
      subst hLeq
      have hinv := hsp.1
      have hst : ∀ M ∈ (I.seqRun hM_zopt (I.seqInit M₀ M_z) (seqInit_inv hM₀opt hM_zopt)).seq,
          I.IsSuperStable M := by
        intro M hM
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hM
        by_cases hlast : i + 1 < (I.seqRun hM_zopt (I.seqInit M₀ M_z)
            (seqInit_inv hM₀opt hM_zopt)).seq.length
        · exact (hinv.hseq_step i hlast).1
        · have hieq : i = (I.seqRun hM_zopt (I.seqInit M₀ M_z)
              (seqInit_inv hM₀opt hM_zopt)).seq.length - 1 := by omega
          have hgl := hinv.hseq_last
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq]
            at hgl
          have heq : (I.seqRun hM_zopt (I.seqInit M₀ M_z)
              (seqInit_inv hM₀opt hM_zopt)).seq[i] =
              (I.seqRun hM_zopt (I.seqInit M₀ M_z) (seqInit_inv hM₀opt hM_zopt)).M := by
            simpa [hieq] using hgl
          rw [heq]; exact hinv.hM_st
      exact ⟨hinv.hseq_ne, ⟨M₀, hinv.hseq_head, hM₀opt⟩,
        ⟨M_z, by rw [hinv.hseq_last, hsp.2.1], hM_zopt⟩, hst, hinv.hseq_step⟩
    · cases hL
  · intro hnone M hM
    unfold computeMaximalSequence at hnone
    split at hnone
    · cases hnone
    · cases hM₀ : manOptimalAlg I with
      | none => exact (manOptimalAlg_spec I).2 hM₀ M hM
      | some M₀ =>
        cases hM_z : womanOptimalAlg I with
        | none => exact (womanOptimalAlg_spec I).2 hM_z M hM
        | some M_z =>
          rename_i hbad
          exact False.elim (hbad M₀ M_z hM₀ hM_z)

/-- Corollary of **Theorem 16**: when `I` admits a super-stable matching, `computeMaximalSequence I`
returns `some L` such that `L.map I.pSet` is an `IsMaximalChain` in `I.pSetRing hne`. -/
theorem computeMaximalSequence_isMaximalChain [DecidableEq A] [DecidableEq B]
    (I : SMTIInstance A B) (hne : ∃ M, I.IsSuperStable M) :
    ∃ L, I.computeMaximalSequence = some L ∧
      (I.pSetRing hne).IsMaximalChain (L.map I.pSet) := by
  cases hL : I.computeMaximalSequence with
  | none =>
    obtain ⟨M, hM⟩ := hne
    exact False.elim ((I.computeMaximalSequence_spec).2 hL M hM)
  | some L =>
    obtain ⟨hLne, ⟨M₀, hhead, hM₀⟩, ⟨M_z, hlast, hM_z⟩, hst, hstep⟩ :=
      (I.computeMaximalSequence_spec).1 L hL
    refine ⟨L, rfl, ⟨⟨by simp [hLne], fun x hx => ?_, fun i hi => ?_⟩, ?_, ?_⟩⟩
    · obtain ⟨M, hML, rfl⟩ := List.mem_map.1 hx
      exact mem_pSetRing_sets.2 ⟨M, hst M hML, rfl⟩
    · rw [List.length_map] at hi
      simp only [List.getElem_map]
      exact (isCover_pSetRing_iff_isStrictSuccessor (hst _ (List.getElem_mem ..))
        (hst _ (List.getElem_mem ..))).2 (hstep i hi)
    · rw [List.head?_map, hhead, Option.map_some, pSet_manOptimal_eq_botElem hM₀]
    · rw [List.getLast?_map, hlast, Option.map_some, pSet_womanOptimal_eq_topElem hM_z]

/-- **Theorem 17 (Concrete Bound, `main.tex:291-297`)**:
`I.seqAlgCost ≤ (17 * numVertices + 28) * I.numEdges`. -/
theorem seqAlgCost_le (I : SMTIInstance A B) :
    I.seqAlgCost ≤ (17 * numVertices (A := A) (B := B) + 28) * I.numEdges := by
  have hnum_swap : I.swap.numEdges = I.numEdges := by
    refine Finset.card_bij (fun e _ => e.swap) ?_ ?_ ?_
    · intro e he; exact I.mem_edgeFinset.2 (I.swap.mem_edgeFinset.1 he)
    · intro e₁ _ e₂ _ h; exact Prod.swap_injective h
    · intro e he; exact ⟨e.swap, I.swap.mem_edgeFinset.2 (I.mem_edgeFinset.1 he), Prod.swap_swap e⟩
  have h1 : manOptimalCost I ≤ 3 * I.numEdges := manOptimalAlg_cost_le I
  have h2 : manOptimalCost I.swap ≤ 3 * I.numEdges := by
    have := manOptimalAlg_cost_le I.swap
    rwa [hnum_swap] at this
  have hcard : Fintype.card (A ⊕ B) = numVertices (A := A) (B := B) := by
    rw [Fintype.card_sum]; rfl
  unfold seqAlgCost
  split
  · rename_i M₀ M_z hM₀ hM_z
    dsimp only
    have hM₀opt := (manOptimalAlg_spec I).1 M₀ hM₀
    have hM_zopt := (womanOptimalAlg_spec I).1 M_z hM_z
    have hsp := seqRun_spec hM_zopt (I.seqInit M₀ M_z) (seqInit_inv hM₀opt hM_zopt)
    have hinit := seqInit_work_credit_le I M₀ M_z
    rw [hcard] at hinit
    have hrun : (I.seqRun hM_zopt (I.seqInit M₀ M_z) (seqInit_inv hM₀opt hM_zopt)).scc.work +
        (I.seqRun hM_zopt (I.seqInit M₀ M_z) (seqInit_inv hM₀opt hM_zopt)).extraWork ≤
        (17 * numVertices (A := A) (B := B) + 22) * I.numEdges := by
      have := hsp.2.2; omega
    have hlin : (17 * numVertices (A := A) (B := B) + 28) * I.numEdges =
        3 * I.numEdges + 3 * I.numEdges +
        (17 * numVertices (A := A) (B := B) + 22) * I.numEdges := by ring
    change manOptimalCost I + manOptimalCost I.swap +
        ((I.seqRun hM_zopt (I.seqInit M₀ M_z) (seqInit_inv hM₀opt hM_zopt)).scc.work +
         (I.seqRun hM_zopt (I.seqInit M₀ M_z) (seqInit_inv hM₀opt hM_zopt)).extraWork) ≤ _
    omega
  · have hlin : 3 * I.numEdges + 3 * I.numEdges ≤
        (17 * numVertices (A := A) (B := B) + 28) * I.numEdges :=
      Nat.le_trans (by omega : 3 * I.numEdges + 3 * I.numEdges ≤ 28 * I.numEdges)
        (Nat.mul_le_mul_right _ (by omega))
    omega

/-- **Theorem 17 (Asymptotic $O(mn)$ Running Time, `main.tex:291-297`)**:
across all finite SMTI instances of arbitrary dimensions `(nA, nB)`, Algorithm 2 runs in
$O(mn)$ time where `n = |V|` and `m = |E|`. -/
theorem seqAlgCost_isBigO :
    Cslib.CostIsBigO Filter.atTop (fun p : ℕ × ℕ => (p.1 : ℝ) * (p.2 : ℝ))
      (fun x : Σ p : ℕ × ℕ, SMTIInstance (Fin p.1) (Fin p.2) =>
        (numVertices (A := Fin x.1.1) (B := Fin x.1.2), x.2.numEdges))
      (fun x => x.2.seqAlgCost) := by
  refine Cslib.CostIsBigO.of_le_nat
    (F := fun p : ℕ × ℕ => (17 * p.1 + 28) * p.2) ?_ ?_
    (fun x => x.2.seqAlgCost_le)
  · intro p q ⟨h1, h2⟩
    exact Nat.mul_le_mul (by omega) h2
  · refine Asymptotics.IsBigO.of_bound 45 ?_
    filter_upwards [Filter.eventually_ge_atTop ((1 : ℕ), (1 : ℕ))] with p hp
    have h1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp.1
    have h2 : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp.2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    nlinarith

end Transitions

end SMTIInstance

end Papers.arxiv_2105_09602
