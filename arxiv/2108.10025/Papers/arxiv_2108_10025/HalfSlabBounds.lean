module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pinaki Mandal and Souvik Roy,
"On percolation in a generalized backbend process", arXiv:2108.10025 (v1),
https://arxiv.org/abs/2108.10025. Original paper copyright (c) 2021 Pinaki Mandal
and Souvik Roy, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10025.ClusterProps

import PaperLib.Probability.Percolation.BernoulliProduct

/-!
# Half-Space and Half-Slab Critical Probability Bounds

This module formalizes all results in the half-space and half-slab sections of the paper that do
not depend on Proposition 3.1 (`prop percolation at smaller probability`), together with the
Appendix B proof of Proposition 3.2:
- **Oriented-prefix bridge**: for $d \ge 1$, $e \ge 1$, $l \ge 1$, if $\tilde{\beta}$ converges to
  a $k$-cyclic sequence $\beta$, then $\theta^\beta_{\mathbb{Q}_l^e}(p) > 0$ implies
  $\theta^{\tilde{\beta}}_{\mathbb{Q}_l^e}(p) > 0$.
- **Half-space theorems**: Theorem 3.1 ($\theta^{\tilde{\beta}}_{\mathbb{H}}(p) > 0 \iff
  \theta^\beta_{\mathbb{H}}(p) > 0$ when $\tilde{\beta}$ converges from below to $\beta$),
  Corollary 3.1 ($p^{\tilde{\beta}}_c(\mathbb{H}) = p^\beta_c(\mathbb{H})$), Note 3.1
  ($p^{\tilde{\beta}}_c(\mathbb{H}) \le p^\beta_c(\mathbb{H})$ under convergence without
  from-below), and Example 3.1 ($p^{\tilde{\beta}}_c(\mathbb{H}) \le p_c(\mathbb{S}_3)$
  unconditionally, and strict separation $p^{\tilde{\beta}}_c(\mathbb{H}) <
  p^0_c(\mathbb{H})$ under the cited numerical separation).
- **Half-slab theorems**: Theorem 3.4 and Corollary 3.2 for $d \ge 3$ and $2 \le e \le d - 1$.
- **Two-dimensional half-slabs & planar half-space**: Appendix B Claim B.1, Proposition 3.2
  ($p^\beta_c(\mathbb{Q}_{2l}^2) \le p^{\tilde{\beta}}_c(\mathbb{Q}_l^2) \le
  p^\beta_c(\mathbb{Q}_l^2)$ under the step-increment bound $\beta_{i+1} \le \beta_i + 1$),
  and Proposition 3.3 / Remark 3.1 ($p^{\tilde{\beta}}_c(\mathbb{H}) = p^\beta_c(\mathbb{H})$ in
  dimension $d = 2$).

## Main declarations

- `bccTheta_pos_of_convergesToKCyclic_bccHalfSlab`: general half-slab survival bridge.
- `bccTheta_pos_iff_of_convergesFromBelowToKCyclic_halfSpace`: Theorem 3.1.
- `bccCritProb_eq_of_convergesFromBelowToKCyclic_halfSpace`: Corollary 3.1.
- `bccCritProb_le_of_convergesToKCyclic_halfSpace`: Note 3.1.
- `ex31Seq`, `bccCritProb_ex31Seq_le_ordinaryCritProb_slab_three`,
  `bccCritProb_ex31Seq_lt_orientedCritProb_of_sep`: Example 3.1.
- `bccTheta_pos_iff_of_convergesFromBelowToKCyclic_halfSlab`,
  `bccCritProb_eq_of_convergesFromBelowToKCyclic_halfSlab`: Theorem 3.4 and Corollary 3.2.
- `bccHalfSlabBoundedHitEvent_subset_backbendCluster`: Claim B.1.
- `bccCritProb_halfSlab_two_bounds`, `bccCritProb_eq_of_convergesToKCyclic_two_dim`:
  Propositions 3.2 and 3.3.

## Source correspondence

Corresponds to Pinaki Mandal and Souvik Roy, *"On percolation in a generalized backbend process"*,
`arXiv:2108.10025v1`:
- `\label{theorem iff condition half space}`:
  `bccTheta_pos_iff_of_convergesFromBelowToKCyclic_halfSpace`.
- `\label{coro same critical percolation at half space}`:
  `bccCritProb_eq_of_convergesFromBelowToKCyclic_halfSpace`.
- `\label{note counter of same critical prob}`:
  `bccCritProb_le_of_convergesToKCyclic_halfSpace`.
- `\label{example counter for convergent}`: `ex31Seq`, `convergesToKCyclic_ex31Seq`,
  `bccCritProb_ex31Seq_le_ordinaryCritProb_slab_three`,
  `bccCritProb_ex31Seq_lt_orientedCritProb_of_sep`.
- `\label{theorem iff condition half slabs}`:
  `bccTheta_pos_iff_of_convergesFromBelowToKCyclic_halfSlab`.
- `\label{coro same critical percolation at half slabs}`:
  `bccCritProb_eq_of_convergesFromBelowToKCyclic_halfSlab`.
- `\label{claim subset of beta}`: `bccHalfSlabBoundedHitEvent_subset_backbendCluster`.
- `\label{prop bounds two dimensional half slab}`: `bccCritProb_halfSlab_two_bounds`.
- `\label{prop generalize for 2 dimension}` and `\label{remark generalization for 2 dimension}`:
  `bccCritProb_eq_of_convergesToKCyclic_two_dim`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_10025

open MeasureTheory ProbabilityTheory SimpleGraph Filter Topology unitInterval
open scoped ENNReal ProbabilityTheory

/-! ### 1. Oriented-Prefix Concatenation and Critical-Threshold Helpers -/

section BridgeAndSurvival

private lemma isOpenBackbendPathFromTo_append_tail_of_strictTop_oriented {d : ℕ}
    {ω : BCCBondConfig d} {βtilde β : BackbendSeq} {Vhat Vhi : Set (BCCVertex d)}
    (hVhi : Vhi ⊆ Vhat) {yStar w : BCCVertex d} {π₁ π₂ : List (BCCVertex d)}
    (h₁ : IsStrictTopOpenBackbendPath ω orientedBackbend Vhat 0 yStar π₁)
    (h₂ : IsOpenBackbendPathFromTo ω β Vhi yStar w π₂)
    (hVhi_ge : ∀ u ∈ Vhi, bccLastCoord d yStar ≤ bccLastCoord d u)
    (heq : ∀ r : ℕ, (bccLastCoord d yStar).toNat ≤ r → βtilde r = β r) :
    IsOpenBackbendPathFromTo ω βtilde Vhat 0 w (π₁ ++ π₂.tail) := by
  have h₁' := isStrictTopOpenBackbendPath_iff.mp h₁
  have h₁o := isOpenBackbendPathFromTo_iff.mp h₁'.1
  have h₁b := isBackbendPathFromTo_iff.mp h₁o.1
  have h₁p := isBCCPath_iff.mp h₁b.2.1
  have h₁c := isOpenBCCPath_iff.mp h₁o.2
  have h₂o := isOpenBackbendPathFromTo_iff.mp h₂
  have h₂b := isBackbendPathFromTo_iff.mp h₂o.1
  have h₂p := isBCCPath_iff.mp h₂b.2.1
  have h₂c := isOpenBCCPath_iff.mp h₂o.2
  rcases hπ₂ : π₂ with _ | ⟨a, ts⟩
  · exact False.elim (h₂p.1 hπ₂)
  · have ha : a = yStar := by simpa [hπ₂] using h₂b.2.2.1
    subst a
    have hnd₂ : (yStar :: ts).Nodup := hπ₂ ▸ h₂p.2.1
    have hchain₂ : (yStar :: ts).IsChain ((bccGraph d).bondOpenGraph ω).Adj := hπ₂ ▸ h₂c.2
    have hπ₁_last : π₁.getLast h₁p.1 = yStar := by
      have hlast := h₁b.2.2.2.1
      rwa [List.getLast?_eq_some_getLast h₁p.1, Option.some.injEq] at hlast
    have hdisj : ∀ u ∈ π₁, u ∉ ts := fun u hu₁ huts ↦ by
      have huy : u ≠ yStar := fun h ↦ (List.nodup_cons.mp hnd₂).1 (h ▸ huts)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu₁
      have hilt : i < π₁.length - 1 := by
        by_contra hge
        have hieq : i = π₁.length - 1 := by omega
        subst hieq
        exact huy (by rw [← List.getLast_eq_getElem h₁p.1, hπ₁_last])
      have hlt := h₁'.2 i hilt
      have hge := hVhi_ge _ (h₂p.2.2.1 _ (hπ₂ ▸ List.mem_cons_of_mem yStar huts))
      omega
    have hopen_chain : (π₁ ++ ts).IsChain ((bccGraph d).bondOpenGraph ω).Adj := by
      refine List.isChain_append.mpr ⟨h₁c.2, (List.isChain_cons.mp hchain₂).2,
        fun u hu v hv ↦ ?_⟩
      simp only [List.getLast?_eq_some_getLast h₁p.1, Option.mem_def, Option.some.injEq] at hu
      subst hu
      rw [hπ₁_last]
      cases ts with
      | nil => simp at hv
      | cons b bs =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
        subst hv
        exact (List.isChain_cons_cons.mp hchain₂).1
    have hpath : IsBCCPath Vhat (π₁ ++ ts) :=
      isBCCPath_iff.mpr
        ⟨List.append_ne_nil_of_left_ne_nil h₁p.1 ts,
          List.nodup_append.mpr ⟨h₁p.2.1, (List.nodup_cons.mp hnd₂).2,
            fun u hu v hv huv ↦ hdisj u hu (huv ▸ hv)⟩,
          fun u hu ↦ (List.mem_append.mp hu).elim (fun h ↦ h₁p.2.2.1 u h)
            (fun h ↦ hVhi (h₂p.2.2.1 u (hπ₂ ▸ List.mem_cons_of_mem yStar h))),
          hopen_chain.imp fun _ _ h ↦ ((bondOpenGraph_adj _ _ _ _).mp h).1⟩
    have hhead : (π₁ ++ ts).head? = some 0 := by
      rw [List.head?_append_of_ne_nil π₁ h₁p.1, h₁b.2.2.1]
    have hlast : (π₁ ++ ts).getLast? = some w := by
      rcases ts with _ | ⟨b, bs⟩
      · have hyw : yStar = w := by simpa [hπ₂] using h₂b.2.2.2.1
        rw [List.append_nil, h₁b.2.2.2.1, hyw]
      · rw [List.getLast?_append_of_ne_nil π₁ (List.cons_ne_nil b bs)]
        have h2 := h₂b.2.2.2.1
        rw [hπ₂, List.getLast?_cons_of_ne_nil (List.cons_ne_nil b bs)] at h2
        exact h2
    have hback : IsBackbendPathFromTo βtilde Vhat 0 w (π₁ ++ ts) := by
      refine isBackbendPathFromTo_iff.mpr ⟨h₁b.1, hpath, hhead, hlast, fun i hi ↦ ?_⟩
      by_cases hi₁ : i < π₁.length
      · rw [bccRecordLevel_append_of_lt ts hi₁, List.getElem_append_left hi₁]
        exact (h₁b.2.2.2.2 i hi₁).trans (orientedBackbend_le βtilde _)
      · let t : ℕ := i - π₁.length
        have ht : t < ts.length := by rw [List.length_append] at hi; omega
        have hrec : bccRecordLevel (π₁ ++ ts) i = bccRecordLevel (yStar :: ts) (t + 1) := by
          refine le_antisymm ((bccRecordLevel_le_iff (isBCCPath_iff.mp hpath).1).mpr
            fun r hr hri ↦ ?_) ((bccRecordLevel_le_iff (List.cons_ne_nil yStar ts)).mpr
            fun s hs hst ↦ ?_)
          · by_cases hr₁ : r < π₁.length
            · rw [List.getElem_append_left hr₁]
              exact (h₁.bccLastCoord_le (List.getElem_mem _)).trans
                ((le_bccRecordLevel_iff (List.cons_ne_nil yStar ts)).mpr
                  ⟨0, by simp, Nat.zero_le _, le_rfl⟩)
            · rw [List.getElem_append_right (by omega)]
              exact (le_bccRecordLevel_iff (List.cons_ne_nil yStar ts)).mpr
                ⟨r - π₁.length + 1, by simp; omega, by omega, by simp⟩
          · cases s with
            | zero =>
              refine (le_bccRecordLevel_iff (isBCCPath_iff.mp hpath).1).mpr
                ⟨π₁.length - 1, by rw [List.length_append]; omega, by omega, ?_⟩
              have hlt1 : π₁.length - 1 < π₁.length :=
                Nat.sub_lt (List.length_pos_iff.mpr h₁p.1) Nat.one_pos
              rw [List.getElem_append_left hlt1, ← List.getLast_eq_getElem h₁p.1, hπ₁_last]
              rfl
            | succ s =>
              refine (le_bccRecordLevel_iff (isBCCPath_iff.mp hpath).1).mpr
                ⟨π₁.length + s, by rw [List.length_append]; simp at hs; omega, by omega, ?_⟩
              rw [List.getElem_append_right (by omega)]
              simp
        have hget : (π₁ ++ ts)[i] = (yStar :: ts)[t + 1]'(by simp [ht]) := by
          rw [List.getElem_append_right (by omega)]; rfl
        have hrec_ge : bccLastCoord d yStar ≤ bccRecordLevel (yStar :: ts) (t + 1) :=
          (le_bccRecordLevel_iff (List.cons_ne_nil yStar ts)).mpr
            ⟨0, by simp, Nat.zero_le _, le_rfl⟩
        have htoNat : (bccLastCoord d yStar).toNat ≤
            (bccRecordLevel (yStar :: ts) (t + 1)).toNat := by omega
        rw [hrec, hget, heq _ htoNat]
        exact (isBackbendPathFromTo_iff.mp (hπ₂ ▸ h₂o.1)).2.2.2.2 (t + 1) (by simp [ht])
    exact isOpenBackbendPathFromTo_iff.mpr ⟨hback, isOpenBCCPath_iff.mpr ⟨hpath, hopen_chain⟩⟩

private lemma bccTranslateSet_bccHalfSlab_subset {d e l : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (m : ℕ) :
    bccTranslateSet (bccHalfSlab d e l) (bccVertTarget d m) ⊆
      bccHalfSlab d e l ∩ {u | 2 * (m : ℤ) ≤ bccLastCoord d u} := by
  intro u hu
  rw [mem_bccTranslateSet_iff, mem_bccHalfSlab_iff] at hu
  refine ⟨mem_bccHalfSlab_iff.mpr ⟨fun i hi ↦ ?_, ?_⟩, ?_⟩
  · have hlt : i.1 < d - 1 := by omega
    have hsub := hu.1 i hi
    simpa [BCCVertex.sub_val_apply, bccVertTarget_val_apply, show i.1 ≠ d - 1 by omega] using hsub
  · have h2 := hu.2
    rw [map_sub, bccLastCoord_bccVertTarget hd m] at h2
    omega
  · have h2 := hu.2
    rw [map_sub, bccLastCoord_bccVertTarget hd m] at h2
    change 2 * (m : ℤ) ≤ bccLastCoord d u
    omega

private lemma isStrictTopOpenBackbendPath_bccVertZigzagPath {d e l : ℕ} (hd : 1 ≤ d)
    (he : 1 ≤ e) (hl : 1 ≤ l) (m : ℕ) (ω : BCCBondConfig d)
    (hopen : IsOpenBCCPath ω (bccHalfSlab d e l) (bccVertZigzagPath d m)) :
    IsStrictTopOpenBackbendPath ω orientedBackbend (bccHalfSlab d e l)
      0 (bccVertTarget d m) (bccVertZigzagPath d m) := by
  have hzz := isBackbendPathFromTo_bccVertZigzagPath (e := e) (l := l) hd he hl m
  refine isStrictTopOpenBackbendPath_iff.mpr
    ⟨isOpenBackbendPathFromTo_iff.mpr ⟨hzz.1, hopen⟩, fun i hi ↦ ?_⟩
  rw [bccLastCoord_bccVertTarget hd m]
  exact (hzz.2 i hi).2

private lemma bccBackbendCluster_translate_subset_bccOriginCluster {d e l : ℕ} (hd : 1 ≤ d)
    (he : 1 ≤ e) (hl : 1 ≤ l) (m : ℕ) {βtilde β : BackbendSeq}
    (heq : ∀ r : ℕ, 2 * m ≤ r → βtilde r = β r) {ω : BCCBondConfig d}
    (hopen : IsOpenBCCPath ω (bccHalfSlab d e l) (bccVertZigzagPath d m)) :
    bccBackbendCluster ω β (bccTranslateSet (bccHalfSlab d e l) (bccVertTarget d m))
        {bccVertTarget d m} ⊆
      bccOriginCluster ω βtilde (bccHalfSlab d e l) := by
  intro w hw
  rw [mem_bccBackbendCluster_iff] at hw
  obtain ⟨y, hy, π₂, hπ₂⟩ := hw
  rw [Set.mem_singleton_iff] at hy
  subst hy
  have hsub := bccTranslateSet_bccHalfSlab_subset (l := l) hd he m
  have hVhi : bccTranslateSet (bccHalfSlab d e l) (bccVertTarget d m) ⊆ bccHalfSlab d e l :=
    hsub.trans Set.inter_subset_left
  have hVhi_ge : ∀ u ∈ bccTranslateSet (bccHalfSlab d e l) (bccVertTarget d m),
      bccLastCoord d (bccVertTarget d m) ≤ bccLastCoord d u := fun u hu ↦ by
    rw [bccLastCoord_bccVertTarget hd m]
    exact (hsub hu).2
  have heq' : ∀ r : ℕ, (bccLastCoord d (bccVertTarget d m)).toNat ≤ r → βtilde r = β r := by
    intro r hr
    rw [bccLastCoord_bccVertTarget hd m] at hr
    exact heq r (by omega)
  exact mem_bccOriginCluster_iff.mpr ⟨bccVertZigzagPath d m ++ π₂.tail,
    isOpenBackbendPathFromTo_append_tail_of_strictTop_oriented hVhi
      (isStrictTopOpenBackbendPath_bccVertZigzagPath hd he hl m ω hopen)
      hπ₂ hVhi_ge heq'⟩

private lemma disjoint_bccVertexEdges_le_ge {d : ℕ} (hd : 1 ≤ d) (h : ℤ) :
    Disjoint (bccVertexEdges {u : BCCVertex d | bccLastCoord d u ≤ h})
      (bccVertexEdges {u : BCCVertex d | h ≤ bccLastCoord d u}) := by
  rw [Set.disjoint_left]
  intro ⟨e, he⟩ he₁ he₂
  induction e using Sym2.ind with
  | _ x y =>
    have hadj : (bccGraph d).Adj x y := (bccGraph d).mem_edgeSet.mp he
    have h₁ := (mem_bccVertexEdges_iff hadj).mp he₁
    have h₂ := (mem_bccVertexEdges_iff hadj).mp he₂
    have hxd : bccLastCoord d x = h := le_antisymm h₁.1 h₂.1
    have hyd : bccLastCoord d y = h := le_antisymm h₁.2 h₂.2
    have habs := abs_bccLastCoord_sub_eq_one_of_adj hd hadj
    rw [hxd, hyd, sub_self, abs_zero] at habs
    omega

private lemma dependsOnEdges_infinite_bccBackbendCluster {d : ℕ} (β : BackbendSeq)
    (V D : Set (BCCVertex d)) :
    DependsOnEdges (bccVertexEdges V)
      {ω : BCCBondConfig d | (bccBackbendCluster ω β V D).Infinite} := by
  rw [dependsOnEdges_def]
  intro ω₁ ω₂ heq
  have hset : bccBackbendCluster ω₁ β V D = bccBackbendCluster ω₂ β V D :=
    Set.ext fun y ↦ (dependsOnEdges_def _ _).mp
      (dependsOnEdges_mem_bccBackbendCluster β V D y) ω₁ ω₂ heq
  simp only [Set.mem_ofPred_eq, hset]

private lemma measurableSet_isOpenBCCPath {d : ℕ} (V : Set (BCCVertex d))
    (π : List (BCCVertex d)) :
    MeasurableSet {ω : BCCBondConfig d | IsOpenBCCPath ω V π} := by
  classical
  have hdep : DependsOnEdges (bccInducedEdges π.toFinset : Set (bccGraph d).edgeSet)
      {ω : BCCBondConfig d | IsOpenBCCPath ω V π} := by
    rw [dependsOnEdges_def]
    intro ω₁ ω₂ heq
    simp only [Set.mem_ofPred_eq, isOpenBCCPath_iff, List.isChain_iff_getElem]
    refine and_congr_right fun hpath ↦ forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
    have hpath' := isBCCPath_iff.mp hpath
    have hadj : (bccGraph d).Adj π[i] π[i + 1] := List.IsChain.getElem hpath'.2.2.2 i hi
    have he : (⟨s(π[i], π[i + 1]), (bccGraph d).mem_edgeSet.mpr hadj⟩ : (bccGraph d).edgeSet) ∈
        bccInducedEdges π.toFinset := by
      rw [mem_bccInducedEdges_iff hadj]
      exact ⟨List.mem_toFinset.mpr (List.getElem_mem _),
        List.mem_toFinset.mpr (List.getElem_mem _)⟩
    rw [bondOpenGraph_adj, bondOpenGraph_adj]
    exact exists_congr fun _ ↦ by rw [heq _ he]
  exact (continuous_bondMeasure_real_of_dependsOnEdges_finset _ hdep).1

private lemma dependsOnEdges_isOpenBCCPath_le {d e l : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e)
    (hl : 1 ≤ l) (m : ℕ) :
    DependsOnEdges (bccVertexEdges {u : BCCVertex d | bccLastCoord d u ≤ 2 * (m : ℤ)})
      {ω | IsOpenBCCPath ω (bccHalfSlab d e l) (bccVertZigzagPath d m)} := by
  have hzz := isBackbendPathFromTo_bccVertZigzagPath (e := e) (l := l) hd he hl m
  have hsub : ∀ u ∈ bccVertZigzagPath d m, bccLastCoord d u ≤ 2 * (m : ℤ) := fun u hu ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    by_cases hilt : i < (bccVertZigzagPath d m).length - 1
    · exact (hzz.2 i hilt).2.le
    · have hlast := (isBackbendPathFromTo_iff.mp hzz.1).2.2.2.1
      have hne := (isBCCPath_iff.mp (isBackbendPathFromTo_iff.mp hzz.1).2.1).1
      rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem] at hlast
      have hieq : i = (bccVertZigzagPath d m).length - 1 := by omega
      subst hieq
      rw [hlast, bccLastCoord_bccVertTarget hd m]
  rw [dependsOnEdges_def]
  intro ω₁ ω₂ heq
  have h1 : ∀ ω, IsOpenBCCPath ω (bccHalfSlab d e l) (bccVertZigzagPath d m) ↔
      IsOpenBCCPath ω {u : BCCVertex d | bccLastCoord d u ≤ 2 * (m : ℤ)}
        (bccVertZigzagPath d m) := fun ω ↦ by
    have hpath1 : IsBCCPath (bccHalfSlab d e l) (bccVertZigzagPath d m) :=
      (isBackbendPathFromTo_iff.mp hzz.1).2.1
    have hpath2 : IsBCCPath {u : BCCVertex d | bccLastCoord d u ≤ 2 * (m : ℤ)}
        (bccVertZigzagPath d m) :=
      isBCCPath_iff.mpr ⟨(isBCCPath_iff.mp hpath1).1, (isBCCPath_iff.mp hpath1).2.1,
        hsub, (isBCCPath_iff.mp hpath1).2.2.2⟩
    rw [isOpenBCCPath_iff, isOpenBCCPath_iff]
    exact ⟨fun h ↦ ⟨hpath2, h.2⟩, fun h ↦ ⟨hpath1, h.2⟩⟩
  simp only [Set.mem_ofPred_eq, h1]
  exact (dependsOnEdges_def _ _).mp (dependsOnEdges_isOpenBCCPath _ _) ω₁ ω₂ heq

/-- At $p = 1$, percolation on any nonempty half-slab $\mathbb{Q}_l^e$ ($d \ge 1$, $e \ge 1$,
$l \ge 1$) has probability $1$. -/
theorem bccTheta_one_halfSlab {d e l : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (hl : 1 ≤ l)
    (β : BackbendSeq) : bccTheta d β (bccHalfSlab d e l) 1 = 1 := by
  rw [bccTheta_def, bondMeasure_def, bernoulliHomMeasure_one]
  have hinf : (bccOriginCluster (fun _ ↦ true) β (bccHalfSlab d e l)).Infinite := by
    have hinj : Function.Injective (bccVertTarget d) := by
      intro m n hmn
      have := congrArg (bccLastCoord d) hmn
      rw [bccLastCoord_bccVertTarget hd, bccLastCoord_bccVertTarget hd] at this
      omega
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨m, rfl⟩
    refine mem_bccOriginCluster_iff.mpr ⟨bccVertZigzagPath d m, ?_⟩
    have hzz := (isBackbendPathFromTo_bccVertZigzagPath (e := e) (l := l) hd he hl m).1
    have hpath := (isBackbendPathFromTo_iff.mp hzz).2.1
    refine isOpenBackbendPathFromTo_iff.mpr ⟨hzz.mono_seq (orientedBackbend_le β),
      isOpenBCCPath_iff.mpr ⟨hpath, (isBCCPath_iff.mp hpath).2.2.2.imp fun _ _ hadj ↦
        (bondOpenGraph_adj _ _ _ _).mpr ⟨hadj, rfl⟩⟩⟩
  have hm : MeasurableSet
      {ω : BCCBondConfig d | (bccOriginCluster ω β (bccHalfSlab d e l)).Infinite} := by
    simpa [bccOriginCluster_def] using
      measurableSet_infinite_bccBackbendCluster β (bccHalfSlab d e l) {0}
  rw [measureReal_def, Measure.dirac_apply' (fun _ ↦ true) hm,
    Set.indicator_of_mem hinf, Pi.one_apply, ENNReal.toReal_one]

/-- **Half-slab survival bridge**: for $d \ge 1$, $e \ge 1$, $l \ge 1$, if $\tilde{\beta}$
converges to a $k$-cyclic sequence $\beta$, then $\theta^\beta_{\mathbb{Q}_l^e}(p) > 0$ implies
$\theta^{\tilde{\beta}}_{\mathbb{Q}_l^e}(p) > 0$. -/
theorem bccTheta_pos_of_convergesToKCyclic_bccHalfSlab {d e l k : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e)
    (hl : 1 ≤ l) {βtilde β : BackbendSeq} (hconv : ConvergesToKCyclic k βtilde β)
    {p : unitInterval} (hpos : 0 < bccTheta d β (bccHalfSlab d e l) p) :
    0 < bccTheta d βtilde (bccHalfSlab d e l) p := by
  have hp0 : 0 < (p : ℝ) := by
    refine lt_of_le_of_ne p.2.1 (fun hpz ↦ ?_)
    have hp_eq : p = 0 := Subtype.ext hpz.symm
    rw [hp_eq, bccTheta_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨hcyc, nStar, _, heq⟩ := convergesToKCyclic_iff_eventually_eq.mp hconv
  let m : ℕ := k * nStar
  let yStar : BCCVertex d := bccVertTarget d m
  let E₁ : Set (BCCBondConfig d) :=
    {ω | IsOpenBCCPath ω (bccHalfSlab d e l) (bccVertZigzagPath d m)}
  let E₂ : Set (BCCBondConfig d) :=
    {ω | (bccBackbendCluster ω β (bccTranslateSet (bccHalfSlab d e l) yStar) {yStar}).Infinite}
  have heq' : ∀ r : ℕ, 2 * m ≤ r → βtilde r = β r := fun r hr ↦ heq r (by omega)
  have hsub : E₁ ∩ E₂ ⊆ {ω | (bccOriginCluster ω βtilde (bccHalfSlab d e l)).Infinite} := by
    rintro ω ⟨h₁, h₂⟩
    exact h₂.mono (bccBackbendCluster_translate_subset_bccOriginCluster hd he hl m heq' h₁)
  have hV₂_sub : bccTranslateSet (bccHalfSlab d e l) yStar ⊆
      {u : BCCVertex d | 2 * (m : ℤ) ≤ bccLastCoord d u} :=
    (bccTranslateSet_bccHalfSlab_subset hd he m).trans Set.inter_subset_right
  have hind : ((bccGraph d).bondMeasure p).real (E₁ ∩ E₂) =
      ((bccGraph d).bondMeasure p).real E₁ * ((bccGraph d).bondMeasure p).real E₂ :=
    bondMeasure_real_inter_eq_mul_of_dependsOnEdges_disjoint
      (disjoint_bccVertexEdges_le_ge hd (2 * (m : ℤ)))
      (measurableSet_isOpenBCCPath _ _)
      (measurableSet_infinite_bccBackbendCluster _ _ _)
      (dependsOnEdges_isOpenBCCPath_le hd he hl m)
      ((dependsOnEdges_infinite_bccBackbendCluster β _ _).mono (bccVertexEdges_mono hV₂_sub)) p
  have hE₁ : ((bccGraph d).bondMeasure p).real E₁ = (p : ℝ) ^ (2 * m) :=
    bondMeasure_real_isOpenBCCPath_bccVertZigzagPath hd he hl m p
  have hE₂ : ((bccGraph d).bondMeasure p).real E₂ = bccTheta d β (bccHalfSlab d e l) p := by
    have htr := bondMeasure_real_infinite_bccBackbendCluster_translate_of_isKCyclic hcyc
      (bccHalfSlab d e l) ({0} : Set (BCCVertex d)) (fun _ hx ↦ by simp at hx; simp [hx])
      (v := yStar) (by rw [bccLastCoord_bccVertTarget hd m]; omega)
      ⟨2 * (nStar : ℤ), by rw [bccLastCoord_bccVertTarget hd m]; simp [m]; ring⟩ p
    simpa [E₂, yStar, bccOriginCluster_def, bccTheta_def] using htr
  have hmul_pos : 0 < ((bccGraph d).bondMeasure p).real (E₁ ∩ E₂) := by
    rw [hind, hE₁, hE₂]
    exact mul_pos (pow_pos hp0 _) hpos
  rw [bccTheta_def]
  exact hmul_pos.trans_le (measureReal_mono hsub (measure_ne_top _ _))

private lemma bccCritProb_le_of_theta_pos_imp {d : ℕ} {β₁ β₂ : BackbendSeq}
    {V₁ V₂ : Set (BCCVertex d)}
    (h : ∀ p : unitInterval, 0 < bccTheta d β₁ V₁ p → 0 < bccTheta d β₂ V₂ p) :
    bccCritProb d β₂ V₂ ≤ bccCritProb d β₁ V₁ := by
  rw [bccCritProb_def, bccCritProb_def]
  refine csSup_le_csSup (bddAbove_Icc.mono (Subtype.coe_image_subset _ _))
    ⟨0, ⟨0, bccTheta_zero d β₂ V₂, rfl⟩⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  refine ⟨q, ?_, rfl⟩
  by_contra hne
  have hpos : 0 < bccTheta d β₁ V₁ q := lt_of_le_of_ne (bccTheta_nonneg _ _ _ _) (Ne.symm hne)
  exact (h q hpos).ne' hq

private lemma bccCritProb_eq_of_theta_pos_iff {d : ℕ} {β₁ β₂ : BackbendSeq}
    {V₁ V₂ : Set (BCCVertex d)}
    (h : ∀ p : unitInterval, 0 < bccTheta d β₁ V₁ p ↔ 0 < bccTheta d β₂ V₂ p) :
    bccCritProb d β₁ V₁ = bccCritProb d β₂ V₂ :=
  le_antisymm (bccCritProb_le_of_theta_pos_imp fun p hp ↦ (h p).mpr hp)
    (bccCritProb_le_of_theta_pos_imp fun p hp ↦ (h p).mp hp)

end BridgeAndSurvival

/-! ### 2. Half-Space Results (Theorem 3.1, Corollary 3.1, Note 3.1, Example 3.1) -/

section HalfSpaceResults

/-- **Half-space survival equivalence**: for $d \ge 2$, if $\tilde{\beta}$ converges from below
to a $k$-cyclic backbend sequence $\beta$, then for all $p \in [0, 1]$,
$\theta^{\tilde{\beta}}_{\mathbb{H}}(p) > 0 \iff \theta^\beta_{\mathbb{H}}(p) > 0$. -/
theorem bccTheta_pos_iff_of_convergesFromBelowToKCyclic_halfSpace {d k : ℕ} (hd : 2 ≤ d)
    {βtilde β : BackbendSeq} (hconv : ConvergesFromBelowToKCyclic k βtilde β) (p : unitInterval) :
    0 < bccTheta d βtilde (bccHalfSpace d) p ↔ 0 < bccTheta d β (bccHalfSpace d) p := by
  refine ⟨fun h ↦ h.trans_le (bccTheta_mono_seq d hconv.le (bccHalfSpace d) p), fun h ↦ ?_⟩
  rw [← bccHalfSlab_self d 1] at h ⊢
  exact bccTheta_pos_of_convergesToKCyclic_bccHalfSlab (by omega) (by omega) le_rfl
    (convergesFromBelowToKCyclic_iff.mp hconv).1 h

/-- **Equality of half-space critical probabilities**: for $d \ge 2$, if $\tilde{\beta}$
converges from below to a $k$-cyclic backbend sequence $\beta$, then
$p^{\tilde{\beta}}_c(\mathbb{H}) = p^\beta_c(\mathbb{H})$. -/
theorem bccCritProb_eq_of_convergesFromBelowToKCyclic_halfSpace {d k : ℕ} (hd : 2 ≤ d)
    {βtilde β : BackbendSeq} (hconv : ConvergesFromBelowToKCyclic k βtilde β) :
    bccCritProb d βtilde (bccHalfSpace d) = bccCritProb d β (bccHalfSpace d) :=
  bccCritProb_eq_of_theta_pos_iff
    (bccTheta_pos_iff_of_convergesFromBelowToKCyclic_halfSpace hd hconv)

/-- **One-sided critical probability bound on the half-space**: for $d \ge 2$, if
$\tilde{\beta}$ converges to a $k$-cyclic backbend sequence $\beta$ (not necessarily from below),
then $p^{\tilde{\beta}}_c(\mathbb{H}) \le p^\beta_c(\mathbb{H})$. -/
theorem bccCritProb_le_of_convergesToKCyclic_halfSpace {d k : ℕ} (hd : 2 ≤ d)
    {βtilde β : BackbendSeq} (hconv : ConvergesToKCyclic k βtilde β) :
    bccCritProb d βtilde (bccHalfSpace d) ≤ bccCritProb d β (bccHalfSpace d) := by
  refine bccCritProb_le_of_theta_pos_imp fun p hp ↦ ?_
  rw [← bccHalfSlab_self d 1] at hp ⊢
  exact bccTheta_pos_of_convergesToKCyclic_bccHalfSlab (by omega) (by omega) le_rfl hconv hp

/-- Counterexample backbend sequence $\tilde{\beta} = (0, 1, 2, 3, 0, 0, \dots)$ converging to the
oriented sequence $0$ (not from below). -/
def ex31Seq : BackbendSeq := fun i : ℕ ↦ if i ≤ 3 then (i : ℕ∞) else 0

theorem ex31Seq_def : ex31Seq = fun i : ℕ ↦ if i ≤ 3 then (i : ℕ∞) else 0 := (rfl)

@[simp, grind =]
theorem ex31Seq_apply (i : ℕ) : ex31Seq i = if i ≤ 3 then (i : ℕ∞) else 0 := (rfl)

theorem convergesToKCyclic_ex31Seq : ConvergesToKCyclic 1 ex31Seq orientedBackbend :=
  convergesToKCyclic_iff_eventually_eq.mpr
    ⟨isKCyclic_orientedBackbend Nat.one_pos, 4, by decide, fun m hm ↦ by
      simp [ex31Seq_apply, show ¬(m ≤ 3) by omega]⟩

theorem not_convergesFromBelowToKCyclic_ex31Seq :
    ¬ConvergesFromBelowToKCyclic 1 ex31Seq orientedBackbend := by
  intro h
  have hle := h.le 1
  simp [ex31Seq_apply] at hle

/-- In $d = 3$, every open unoriented path from $0$ inside the slab $\mathbb{S}_3$ is an
$\tilde{\beta}$-backbend path in $\mathbb{H}$ for `ex31Seq`. -/
theorem bccOriginCluster_slab_three_subset_ex31Seq (ω : BCCBondConfig 3) :
    bccOriginCluster ω unorientedBackbend (bccSlab 3 3) ⊆
      bccOriginCluster ω ex31Seq (bccHalfSpace 3) := by
  intro y hy
  obtain ⟨π, hπ⟩ := mem_bccOriginCluster_iff.mp hy
  obtain ⟨hback, hopen⟩ := isOpenBackbendPathFromTo_iff.mp hπ
  have hback' := isBackbendPathFromTo_iff.mp hback
  have hpath' := isBCCPath_iff.mp hback'.2.1
  refine mem_bccOriginCluster_iff.mpr ⟨π, isOpenBackbendPathFromTo_iff.mpr ⟨?_, ?_⟩⟩
  · refine isBackbendPathFromTo_iff.mpr
      ⟨hback'.1, hback'.2.1.mono (bccSlab_subset_bccHalfSpace 3 3),
        hback'.2.2.1, hback'.2.2.2.1, fun i hi ↦ ?_⟩
    obtain ⟨j, hj, _, heq⟩ := exists_eq_bccRecordLevel hpath'.1 i
    have hj_slab := mem_bccSlab_iff.mp (hpath'.2.2.1 _ (List.getElem_mem hj))
    have hi_slab := mem_bccSlab_iff.mp (hpath'.2.2.1 _ (List.getElem_mem hi))
    have hrec_bnd : 0 ≤ bccRecordLevel π i ∧ bccRecordLevel π i ≤ 3 := by
      rw [heq]; exact ⟨hj_slab.1, hj_slab.2⟩
    have htoNat_le : (bccRecordLevel π i).toNat ≤ 3 := by omega
    rw [ex31Seq_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h htoNat_le)), Nat.cast_le]
    omega
  · exact hopen.mono_set (bccSlab_subset_bccHalfSpace 3 3)

theorem bccTheta_slab_three_le_ex31Seq (p : unitInterval) :
    bccTheta 3 unorientedBackbend (bccSlab 3 3) p ≤ bccTheta 3 ex31Seq (bccHalfSpace 3) p := by
  rw [bccTheta_def, bccTheta_def]
  exact measureReal_mono (fun ω hω ↦ hω.mono (bccOriginCluster_slab_three_subset_ex31Seq ω))
    (measure_ne_top _ _)

/-- Unconditional slab upper bound $p^{\tilde{\beta}}_c(\mathbb{H}) \le p_c(\mathbb{S}_3)$ for
`ex31Seq` in dimension $3$. -/
theorem bccCritProb_ex31Seq_le_ordinaryCritProb_slab_three :
    bccCritProb 3 ex31Seq (bccHalfSpace 3) ≤ bccOrdinaryCritProb 3 (bccSlab 3 3) := by
  rw [bccOrdinaryCritProb_def]
  refine bccCritProb_le_of_theta_pos_imp fun p hp ↦ ?_
  exact hp.trans_le (bccTheta_slab_three_le_ex31Seq p)

/-- Strict separation $p^{\tilde{\beta}}_c(\mathbb{H}) < p^0_c(\mathbb{H})$ for `ex31Seq` in
dimension $3$, assuming the cited slab/oriented threshold separation
$p_c(\mathbb{S}_3) < p^0_c(\mathbb{H})$. -/
theorem bccCritProb_ex31Seq_lt_orientedCritProb_of_sep
    (hsep : bccOrdinaryCritProb 3 (bccSlab 3 3) < bccOrientedCritProb 3 (bccHalfSpace 3)) :
    bccCritProb 3 ex31Seq (bccHalfSpace 3) < bccOrientedCritProb 3 (bccHalfSpace 3) :=
  bccCritProb_ex31Seq_le_ordinaryCritProb_slab_three.trans_lt hsep

end HalfSpaceResults

/-! ### 3. General Half-Slab Results (Theorem 3.4, Corollary 3.2) -/

section HalfSlabResults

/-- **Half-slab survival equivalence**: for $d \ge 3$, $l \ge 1$, and $e \ge 2$ (in particular
$2 \le e \le d - 1$), if $\tilde{\beta}$ converges from below to a $k$-cyclic backbend sequence
$\beta$, then for all $p \in [0, 1]$, $\theta^{\tilde{\beta}}_{\mathbb{Q}_l^e}(p) > 0 \iff
\theta^\beta_{\mathbb{Q}_l^e}(p) > 0$. -/
theorem bccTheta_pos_iff_of_convergesFromBelowToKCyclic_halfSlab {d e l k : ℕ} (hd : 3 ≤ d)
    (hl : 1 ≤ l) (he₂ : 2 ≤ e) {βtilde β : BackbendSeq}
    (hconv : ConvergesFromBelowToKCyclic k βtilde β) (p : unitInterval) :
    0 < bccTheta d βtilde (bccHalfSlab d e l) p ↔ 0 < bccTheta d β (bccHalfSlab d e l) p :=
  ⟨fun h ↦ h.trans_le (bccTheta_mono_seq d hconv.le (bccHalfSlab d e l) p),
    fun h ↦ bccTheta_pos_of_convergesToKCyclic_bccHalfSlab (by omega) (by omega) hl
      (convergesFromBelowToKCyclic_iff.mp hconv).1 h⟩

/-- **Equality of half-slab critical probabilities**: for $d \ge 3$, $l \ge 1$, and $e \ge 2$
(in particular $2 \le e \le d - 1$), if $\tilde{\beta}$ converges from below to a $k$-cyclic
backbend sequence $\beta$, then $p^{\tilde{\beta}}_c(\mathbb{Q}_l^e) =
p^\beta_c(\mathbb{Q}_l^e)$. -/
theorem bccCritProb_eq_of_convergesFromBelowToKCyclic_halfSlab {d e l k : ℕ} (hd : 3 ≤ d)
    (hl : 1 ≤ l) (he₂ : 2 ≤ e) {βtilde β : BackbendSeq}
    (hconv : ConvergesFromBelowToKCyclic k βtilde β) :
    bccCritProb d βtilde (bccHalfSlab d e l) = bccCritProb d β (bccHalfSlab d e l) :=
  bccCritProb_eq_of_theta_pos_iff
    (bccTheta_pos_iff_of_convergesFromBelowToKCyclic_halfSlab hd hl he₂ hconv)

end HalfSlabResults

/-! ### 4. Two-Dimensional Half-Slab Bounds and Planar Half-Space Equality -/

section TwoDimHalfSlabBounds

/-- Event $A$: there exists an infinite open $\tilde{\beta}$-backbend ray in $\mathbb{Q}_l^2$ from
$0$ reaching height $H_0$. -/
def bccHalfSlabHitEvent (d l H0 : ℕ) (βtilde : BackbendSeq) : Set (BCCBondConfig d) :=
  {ω | ∃ x : ℕ → BCCVertex d,
    IsInfOpenBackbendRay ω βtilde (bccHalfSlab d 2 l) 0 x ∧
      ∃ j : ℕ, bccLastCoord d (x j) = (H0 : ℤ)}

theorem bccHalfSlabHitEvent_def (d l H0 : ℕ) (βtilde : BackbendSeq) :
    bccHalfSlabHitEvent d l H0 βtilde =
      {ω | ∃ x : ℕ → BCCVertex d,
        IsInfOpenBackbendRay ω βtilde (bccHalfSlab d 2 l) 0 x ∧
          ∃ j : ℕ, bccLastCoord d (x j) = (H0 : ℤ)} := (rfl)

@[simp, grind =]
theorem mem_bccHalfSlabHitEvent_iff {d l H0 : ℕ} {βtilde : BackbendSeq} {ω : BCCBondConfig d} :
    ω ∈ bccHalfSlabHitEvent d l H0 βtilde ↔
      ∃ x : ℕ → BCCVertex d,
        IsInfOpenBackbendRay ω βtilde (bccHalfSlab d 2 l) 0 x ∧
          ∃ j : ℕ, bccLastCoord d (x j) = (H0 : ℤ) := (Iff.rfl)

/-- Event $B$: there exists an infinite open $\tilde{\beta}$-backbend ray in $\mathbb{Q}_l^2$ from
$0$ remaining strictly below height $H_0$. -/
def bccHalfSlabBelowEvent (d l H0 : ℕ) (βtilde : BackbendSeq) : Set (BCCBondConfig d) :=
  {ω | ∃ x : ℕ → BCCVertex d,
    IsInfOpenBackbendRay ω βtilde (bccHalfSlab d 2 l) 0 x ∧
      ∀ j : ℕ, bccLastCoord d (x j) < (H0 : ℤ)}

theorem bccHalfSlabBelowEvent_def (d l H0 : ℕ) (βtilde : BackbendSeq) :
    bccHalfSlabBelowEvent d l H0 βtilde =
      {ω | ∃ x : ℕ → BCCVertex d,
        IsInfOpenBackbendRay ω βtilde (bccHalfSlab d 2 l) 0 x ∧
          ∀ j : ℕ, bccLastCoord d (x j) < (H0 : ℤ)} := (rfl)

@[simp, grind =]
theorem mem_bccHalfSlabBelowEvent_iff {d l H0 : ℕ} {βtilde : BackbendSeq} {ω : BCCBondConfig d} :
    ω ∈ bccHalfSlabBelowEvent d l H0 βtilde ↔
      ∃ x : ℕ → BCCVertex d,
        IsInfOpenBackbendRay ω βtilde (bccHalfSlab d 2 l) 0 x ∧
          ∀ j : ℕ, bccLastCoord d (x j) < (H0 : ℤ) := (Iff.rfl)

/-- Event $A_s$: there exists an infinite open $\tilde{\beta}$-backbend ray $\pi = (x^0, \dots)$
in $\mathbb{Q}_l^2$ from $0$ reaching height $H_0$ such that $|x^j_{d-1}| < s$ whenever
$h^j(\pi) < H_0$. -/
def bccHalfSlabBoundedHitEvent {d : ℕ} (hd : 2 ≤ d) (l H0 s : ℕ) (βtilde : BackbendSeq) :
    Set (BCCBondConfig d) :=
  {ω | ∃ x : ℕ → BCCVertex d,
    IsInfOpenBackbendRay ω βtilde (bccHalfSlab d 2 l) 0 x ∧
      (∃ j : ℕ, bccLastCoord d (x j) = (H0 : ℤ)) ∧
      ∀ j : ℕ, bccRecordLevel (List.ofFn fun i : Fin (j + 1) ↦ x i) j < (H0 : ℤ) →
        |(x j).1 ⟨d - 2, by omega⟩| < (s : ℤ)}

theorem bccHalfSlabBoundedHitEvent_def {d : ℕ} (hd : 2 ≤ d) (l H0 s : ℕ) (βtilde : BackbendSeq) :
    bccHalfSlabBoundedHitEvent hd l H0 s βtilde =
      {ω | ∃ x : ℕ → BCCVertex d,
        IsInfOpenBackbendRay ω βtilde (bccHalfSlab d 2 l) 0 x ∧
          (∃ j : ℕ, bccLastCoord d (x j) = (H0 : ℤ)) ∧
          ∀ j : ℕ, bccRecordLevel (List.ofFn fun i : Fin (j + 1) ↦ x i) j < (H0 : ℤ) →
            |(x j).1 ⟨d - 2, by omega⟩| < (s : ℤ)} := (rfl)

@[simp, grind =]
theorem mem_bccHalfSlabBoundedHitEvent_iff {d : ℕ} (hd : 2 ≤ d) {l H0 s : ℕ}
    {βtilde : BackbendSeq} {ω : BCCBondConfig d} :
    ω ∈ bccHalfSlabBoundedHitEvent hd l H0 s βtilde ↔
      ∃ x : ℕ → BCCVertex d,
        IsInfOpenBackbendRay ω βtilde (bccHalfSlab d 2 l) 0 x ∧
          (∃ j : ℕ, bccLastCoord d (x j) = (H0 : ℤ)) ∧
          ∀ j : ℕ, bccRecordLevel (List.ofFn fun i : Fin (j + 1) ↦ x i) j < (H0 : ℤ) →
            |(x j).1 ⟨d - 2, by omega⟩| < (s : ℤ) := (Iff.rfl)

/-- Tail half-slab region $B([-l, l]^{d-2} \times \mathbb{Z} \times [h_0, \infty))$. -/
def bccHalfSlabTailRegion (d l h₀ : ℕ) : Set (BCCVertex d) :=
  {u | (∀ i : Fin d, i.1 < d - 2 → |u.1 i| ≤ (l : ℤ)) ∧ (h₀ : ℤ) ≤ bccLastCoord d u}

theorem bccHalfSlabTailRegion_def (d l h₀ : ℕ) :
    bccHalfSlabTailRegion d l h₀ =
      {u | (∀ i : Fin d, i.1 < d - 2 → |u.1 i| ≤ (l : ℤ)) ∧ (h₀ : ℤ) ≤ bccLastCoord d u} :=
  (rfl)

@[simp, grind =]
theorem mem_bccHalfSlabTailRegion_iff {d l h₀ : ℕ} {u : BCCVertex d} :
    u ∈ bccHalfSlabTailRegion d l h₀ ↔
      (∀ i : Fin d, i.1 < d - 2 → |u.1 i| ≤ (l : ℤ)) ∧ (h₀ : ℤ) ≤ bccLastCoord d u := (Iff.rfl)

/-- Window seed set $B([-l, l]^{d-2} \times [-s, s] \times \{h_0\})$. -/
def bccHalfSlabWindowSeed {d : ℕ} (hd : 2 ≤ d) (l s h₀ : ℕ) : Set (BCCVertex d) :=
  {z | (∀ i : Fin d, i.1 < d - 2 → |z.1 i| ≤ (l : ℤ)) ∧
    |z.1 ⟨d - 2, by omega⟩| ≤ (s : ℤ) ∧ bccLastCoord d z = (h₀ : ℤ)}

theorem bccHalfSlabWindowSeed_def {d : ℕ} (hd : 2 ≤ d) (l s h₀ : ℕ) :
    bccHalfSlabWindowSeed hd l s h₀ =
      {z | (∀ i : Fin d, i.1 < d - 2 → |z.1 i| ≤ (l : ℤ)) ∧
        |z.1 ⟨d - 2, by omega⟩| ≤ (s : ℤ) ∧ bccLastCoord d z = (h₀ : ℤ)} := (rfl)

@[simp, grind =]
theorem mem_bccHalfSlabWindowSeed_iff {d : ℕ} (hd : 2 ≤ d) {l s h₀ : ℕ} {z : BCCVertex d} :
    z ∈ bccHalfSlabWindowSeed hd l s h₀ ↔
      (∀ i : Fin d, i.1 < d - 2 → |z.1 i| ≤ (l : ℤ)) ∧
        |z.1 ⟨d - 2, by omega⟩| ≤ (s : ℤ) ∧ bccLastCoord d z = (h₀ : ℤ) := (Iff.rfl)

private lemma finite_bccHalfSlabWindowSeed {d : ℕ} (hd : 2 ≤ d) (l s h₀ : ℕ) :
    (bccHalfSlabWindowSeed hd l s h₀).Finite := by
  let lo : Fin d → ℤ := fun i ↦
    if i.1 < d - 2 then -(l : ℤ) else if i.1 = d - 2 then -(s : ℤ) else (h₀ : ℤ)
  let hi : Fin d → ℤ := fun i ↦
    if i.1 < d - 2 then (l : ℤ) else if i.1 = d - 2 then (s : ℤ) else (h₀ : ℤ)
  have heq : bccHalfSlabWindowSeed hd l s h₀ = (bccFinBox lo hi : Set (BCCVertex d)) := by
    ext z
    rw [Finset.mem_coe, mem_bccFinBox_iff, mem_bccHalfSlabWindowSeed_iff]
    constructor
    · rintro ⟨hsp, hs, hz⟩ i
      by_cases hi1 : i.1 < d - 2
      · simpa [lo, hi, hi1] using abs_le.mp (hsp i hi1)
      · by_cases hi2 : i.1 = d - 2
        · have hieq : i = ⟨d - 2, by omega⟩ := Fin.ext hi2
          rw [hieq]
          simpa [lo, hi, show ¬(d - 2 < d - 2) by omega] using abs_le.mp hs
        · have hieq : i = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hieq]
          rw [bccLastCoord_of_pos (by omega)] at hz
          simp [lo, hi, show ¬(d - 1 < d - 2) by omega, show ¬(d - 1 = d - 2) by omega, hz]
    · intro h
      have hs := h ⟨d - 2, by omega⟩
      simp only [lo, hi, show ¬(d - 2 < d - 2) by omega, ↓reduceIte] at hs
      have hl_last := h ⟨d - 1, by omega⟩
      simp only [lo, hi, show ¬(d - 1 < d - 2) by omega,
        show ¬(d - 1 = d - 2) by omega, ↓reduceIte] at hl_last
      refine ⟨fun i hi' ↦ abs_le.mpr (by simpa [lo, hi, hi'] using h i), abs_le.mpr hs, ?_⟩
      rw [bccLastCoord_of_pos (by omega)]
      exact le_antisymm hl_last.2 hl_last.1
  rw [heq]
  exact Finset.finite_toSet _

private lemma isRay_adj {d : ℕ} {ω : BCCBondConfig d} {β : BackbendSeq}
    {Vhat : Set (BCCVertex d)} {v : BCCVertex d} {x : ℕ → BCCVertex d}
    (hray : IsInfOpenBackbendRay ω β Vhat v x) (j : ℕ) :
    (bccGraph d).Adj (x j) (x (j + 1)) := by
  have hpath := (isBackbendPathFromTo_iff.mp
    (isOpenBackbendPathFromTo_iff.mp ((isInfOpenBackbendRay_iff.mp hray).2 (j + 1))).1).2.1
  have hchain := (isBCCPath_iff.mp hpath).2.2.2
  have hadj := List.IsChain.getElem hchain j (by simp)
  simpa only [List.getElem_ofFn] using hadj

private lemma exists_bccLastCoord_eq_of_ray {d : ℕ} (hd : 0 < d) {ω : BCCBondConfig d}
    {β : BackbendSeq} {Vhat : Set (BCCVertex d)} {v : BCCVertex d} {x : ℕ → BCCVertex d}
    (hray : IsInfOpenBackbendRay ω β Vhat v x) {a b : ℕ} (hab : a ≤ b) {z : ℤ}
    (hza : bccLastCoord d (x a) ≤ z) (hzb : z ≤ bccLastCoord d (x b)) :
    ∃ j : ℕ, a ≤ j ∧ j ≤ b ∧ bccLastCoord d (x j) = z := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp hab
    exact ⟨0, le_rfl, le_rfl, le_antisymm hza hzb⟩
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨b + 1, le_rfl, le_rfl, le_antisymm hza hzb⟩
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      by_cases hzb' : z ≤ bccLastCoord d (x b)
      · obtain ⟨j, hja, hjb, hjz⟩ := ih hab' hzb'
        exact ⟨j, hja, hjb.trans (Nat.le_succ b), hjz⟩
      · have habs := abs_bccLastCoord_sub_eq_one_of_adj hd (isRay_adj hray b)
        have hstep := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp habs
        exact ⟨b + 1, hab'.trans (Nat.le_succ b), le_rfl, by omega⟩

private lemma bccHalfSlabBoundedHitEvent_mono_width {d : ℕ} (hd : 2 ≤ d) (l H0 : ℕ)
    (βtilde : BackbendSeq) :
    Monotone (fun s ↦ bccHalfSlabBoundedHitEvent hd l H0 s βtilde) := by
  intro s₁ s₂ hs ω hω
  obtain ⟨x, hray, hj, hbd⟩ := (mem_bccHalfSlabBoundedHitEvent_iff hd).mp hω
  exact (mem_bccHalfSlabBoundedHitEvent_iff hd).mpr ⟨x, hray, hj, fun j hrec ↦
    (hbd j hrec).trans_le (Int.ofNat_le.mpr hs)⟩

private lemma iUnion_bccHalfSlabBoundedHitEvent_eq {d : ℕ} (hd : 2 ≤ d) (l H0 : ℕ)
    (βtilde : BackbendSeq) :
    (⋃ s : ℕ, bccHalfSlabBoundedHitEvent hd l H0 s βtilde) =
      bccHalfSlabHitEvent d l H0 βtilde := by
  ext ω
  simp only [Set.mem_iUnion, mem_bccHalfSlabBoundedHitEvent_iff hd, mem_bccHalfSlabHitEvent_iff]
  constructor
  · rintro ⟨s, x, hray, hex, _⟩
    exact ⟨x, hray, hex⟩
  · rintro ⟨x, hray, ⟨j₀, hj₀⟩⟩
    let s : ℕ := 1 + (Finset.range j₀).sup fun j ↦ ((x j).1 ⟨d - 2, by omega⟩).natAbs
    refine ⟨s, x, hray, ⟨j₀, hj₀⟩, fun j hrec ↦ ?_⟩
    have hj_lt : j < j₀ := by
      by_contra hge
      have hj₀_le : j₀ ≤ j := Nat.le_of_not_lt hge
      have hge_rec : (H0 : ℤ) ≤ bccRecordLevel (List.ofFn fun i : Fin (j + 1) ↦ x i) j := by
        rw [← hj₀]
        refine (le_bccRecordLevel_iff (by simp)).mpr ⟨j₀, by simp; omega, hj₀_le, ?_⟩
        rw [List.getElem_ofFn]
      omega
    have hsup : ((x j).1 ⟨d - 2, by omega⟩).natAbs ≤
        (Finset.range j₀).sup fun i ↦ ((x i).1 ⟨d - 2, by omega⟩).natAbs :=
      Finset.le_sup (f := fun i ↦ ((x i).1 ⟨d - 2, by omega⟩).natAbs) (Finset.mem_range.mpr hj_lt)
    zify at hsup
    dsimp only [s]
    rw [Nat.cast_add, Nat.cast_one]
    omega

/-- **Appendix B, Claim B.1**: every configuration in $A_{s^*}$ has an infinite $\beta$-backbend
cluster in $B([-l, l]^{d-2} \times \mathbb{Z} \times [kn^*, \infty))$ starting from the finite
window seed set $B([-l, l]^{d-2} \times [-s^*, s^*] \times \{kn^*\})$. -/
theorem bccHalfSlabBoundedHitEvent_subset_backbendCluster {d k l nStar tStar sStar : ℕ}
    (hd : 2 ≤ d) {βtilde β : BackbendSeq} (hcyc : IsKCyclic k β) (hstep : HasStepBound k β)
    (heq : ∀ m ≥ k * nStar, βtilde m = β m) (ht_pos : 0 < tStar)
    (ht_max : kCyclicMax k β ≤ tStar) :
    bccHalfSlabBoundedHitEvent hd l (k * nStar + tStar) sStar βtilde ⊆
      {ω | (bccBackbendCluster ω β (bccHalfSlabTailRegion d l (k * nStar))
        (bccHalfSlabWindowSeed hd l sStar (k * nStar))).Infinite} := by
  classical
  intro ω hω
  obtain ⟨x, hray, ⟨j_hit, hj_hit⟩, hbd⟩ := (mem_bccHalfSlabBoundedHitEvent_iff hd).mp hω
  let H0 : ℕ := k * nStar + tStar
  have hH0_pos : 0 < H0 := Nat.add_pos_right _ ht_pos
  have hex : ∃ j : ℕ, bccLastCoord d (x j) = (H0 : ℤ) := ⟨j_hit, hj_hit⟩
  let mStar : ℕ := Nat.find hex
  have hmStar_eq : bccLastCoord d (x mStar) = (H0 : ℤ) := Nat.find_spec hex
  have hmStar_min : ∀ j < mStar, bccLastCoord d (x j) ≠ (H0 : ℤ) := fun j hj ↦ Nat.find_min hex hj
  have h0_eq : x 0 = 0 := (isInfOpenBackbendRay_iff.mp hray).1
  have hmStar_pos : 0 < mStar := by
    by_contra hz
    have hmStar0 : mStar = 0 := Nat.eq_zero_of_not_pos hz
    rw [hmStar0, h0_eq, map_zero] at hmStar_eq
    omega
  have hlt_mStar : ∀ j < mStar, bccLastCoord d (x j) < (H0 : ℤ) := by
    intro j hj
    by_contra! hge
    obtain ⟨j', _, hj'le, hj'eq⟩ := exists_bccLastCoord_eq_of_ray (by omega) hray (Nat.zero_le j)
      (by rw [h0_eq, map_zero]; exact Nat.cast_nonneg _) hge
    exact hmStar_min j' (hj'le.trans_lt hj) hj'eq
  have hrec_lt_mStar : ∀ j < mStar,
      bccRecordLevel (List.ofFn fun i : Fin (j + 1) ↦ x i) j < (H0 : ℤ) := by
    intro j hj
    let πj : List (BCCVertex d) := List.ofFn fun i : Fin (j + 1) ↦ x i
    have hπj_ne : πj ≠ [] :=
      List.ne_nil_of_length_pos (by simp only [πj, List.length_ofFn]; omega)
    obtain ⟨r, hr_len, hr_le, heq_r⟩ := exists_eq_bccRecordLevel hπj_ne j
    have hr_lt : r < j + 1 := by simpa only [πj, List.length_ofFn] using hr_len
    have hget : πj[r] = x r := by dsimp only [πj]; rw [List.getElem_ofFn]
    rw [heq_r, hget]
    exact hlt_mStar r (by omega)
  have hsp_mStar : ∀ j < mStar, |(x j).1 ⟨d - 2, by omega⟩| < (sStar : ℤ) :=
    fun j hj ↦ hbd j (hrec_lt_mStar j hj)
  have hsStar_bnd : |(x mStar).1 ⟨d - 2, by omega⟩| ≤ (sStar : ℤ) := by
    have hprev := hsp_mStar (mStar - 1) (Nat.sub_lt hmStar_pos Nat.one_pos)
    have hadj := isRay_adj hray (mStar - 1)
    rw [Nat.sub_add_cancel hmStar_pos] at hadj
    have hstep_coord := (bccGraph_adj.mp hadj).2 ⟨d - 2, by omega⟩
    have htri : |(x mStar).1 ⟨d - 2, by omega⟩| ≤
        |(x mStar).1 ⟨d - 2, by omega⟩ - (x (mStar - 1)).1 ⟨d - 2, by omega⟩| +
          |(x (mStar - 1)).1 ⟨d - 2, by omega⟩| := by
      have := abs_add_le ((x mStar).1 ⟨d - 2, by omega⟩ - (x (mStar - 1)).1 ⟨d - 2, by omega⟩)
        ((x (mStar - 1)).1 ⟨d - 2, by omega⟩)
      simpa [sub_add_cancel] using this
    rw [abs_sub_comm] at hstep_coord
    omega
  let S_hit : Finset ℕ :=
    (Finset.range (mStar + 1)).filter fun j ↦ bccLastCoord d (x j) = (k * nStar : ℤ)
  have hS_hit : S_hit.Nonempty := by
    obtain ⟨j₁, _, hj₁_le, hj₁_eq⟩ := exists_bccLastCoord_eq_of_ray (by omega) hray
      (z := (k * nStar : ℤ)) (Nat.zero_le mStar)
      (by rw [h0_eq, map_zero]; exact Nat.cast_nonneg _)
      (by rw [hmStar_eq]; exact_mod_cast Nat.le_add_right (k * nStar) tStar)
    exact ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj₁_le), hj₁_eq⟩⟩
  let j₀ : ℕ := S_hit.max' hS_hit
  have hj₀_mem := Finset.mem_filter.mp (Finset.max'_mem S_hit hS_hit)
  have hj₀_le : j₀ ≤ mStar := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₀_mem.1)
  have hj₀_eq : bccLastCoord d (x j₀) = (k * nStar : ℤ) := hj₀_mem.2
  have hj₀_max : ∀ j ≤ mStar, bccLastCoord d (x j) = (k * nStar : ℤ) → j ≤ j₀ :=
    fun j hj hjeq ↦ Finset.le_max' S_hit j
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hjeq⟩)
  have hx_mem_slab : ∀ n : ℕ, x n ∈ bccHalfSlab d 2 l := fun n ↦ by
    have hpath := (isBackbendPathFromTo_iff.mp
      (isOpenBackbendPathFromTo_iff.mp ((isInfOpenBackbendRay_iff.mp hray).2 n)).1).2.1
    have hmem : x n ∈ List.ofFn fun i : Fin (n + 1) ↦ x i :=
      List.mem_ofFn.mpr ⟨⟨n, Nat.lt_succ_self n⟩, rfl⟩
    exact (isBCCPath_iff.mp hpath).2.2.1 _ hmem
  have hj₀_seed : x j₀ ∈ bccHalfSlabWindowSeed hd l sStar (k * nStar) := by
    refine (mem_bccHalfSlabWindowSeed_iff hd).mpr
      ⟨(mem_bccHalfSlab_iff.mp (hx_mem_slab j₀)).1, ?_, hj₀_eq⟩
    rcases eq_or_lt_of_le hj₀_le with hj₀_eq_m | hj₀_lt
    · rw [hj₀_eq_m]
      exact hsStar_bnd
    · exact (hsp_mStar j₀ hj₀_lt).le
  have hj_ge_kn : ∀ j ≥ j₀, (k * nStar : ℤ) ≤ bccLastCoord d (x j) := by
    intro j hj
    by_cases hjm : j ≤ mStar
    · by_contra! hlt
      obtain ⟨j', hj'1, hj'2, hj'eq⟩ := exists_bccLastCoord_eq_of_ray (by omega) hray hjm hlt.le
        (by rw [hmStar_eq]; exact_mod_cast Nat.le_add_right (k * nStar) tStar)
      have hj'_le := hj₀_max j' hj'2 hj'eq
      have hne : bccLastCoord d (x j) ≠ (k * nStar : ℤ) := hlt.ne
      have : j < j' := lt_of_le_of_ne hj'1 fun heq_j ↦ hne (heq_j ▸ hj'eq)
      omega
    · have hm_le_j : mStar ≤ j := Nat.le_of_not_ge hjm
      let πj : List (BCCVertex d) := List.ofFn fun i : Fin (j + 1) ↦ x i
      have hπj := (isInfOpenBackbendRay_iff.mp hray).2 j
      have hback_j := isBackbendPathFromTo_iff.mp (isOpenBackbendPathFromTo_iff.mp hπj).1
      have hj_len : j < πj.length := by simp only [πj, List.length_ofFn]; omega
      have hget_j : πj[j]'hj_len = x j := by dsimp only [πj]; rw [List.getElem_ofFn]
      have hπj_ne : πj ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hj_len)
      have hrec_ge_H0 : (H0 : ℤ) ≤ bccRecordLevel πj j := by
        rw [← hmStar_eq]
        refine (le_bccRecordLevel_iff hπj_ne).mpr
          ⟨mStar, by simp only [πj, List.length_ofFn]; omega, hm_le_j, ?_⟩
        dsimp only [πj]
        rw [List.getElem_ofFn]
      have htoNat_ge : k * nStar ≤ (bccRecordLevel πj j).toNat := by omega
      have hret : ((bccRecordLevel πj j - bccLastCoord d (x j)).toNat : ℕ∞) ≤
          β (bccRecordLevel πj j).toNat := by
        have hret0 : ((bccRecordLevel πj j - bccLastCoord d (πj[j]'hj_len)).toNat : ℕ∞) ≤
            βtilde (bccRecordLevel πj j).toNat := hback_j.2.2.2.2 j hj_len
        rwa [hget_j, heq _ htoNat_ge] at hret0
      have hle_rec : bccLastCoord d (x j) ≤ bccRecordLevel πj j :=
        hget_j ▸ bccLastCoord_le_bccRecordLevel hj_len
      have hcast_rec : ((bccRecordLevel πj j - bccLastCoord d (x j)).toNat : ℤ) =
          bccRecordLevel πj j - bccLastCoord d (x j) :=
        Int.toNat_of_nonneg (sub_nonneg.mpr hle_rec)
      have htop := hcyc.ne_top (bccRecordLevel πj j).toNat
      rw [← ENat.natCast_toNat htop, Nat.cast_le] at hret
      have hmax := hcyc.toNat_le_kCyclicMax (bccRecordLevel πj j).toNat
      have hsub_le : bccRecordLevel πj j - bccLastCoord d (x j) ≤ (tStar : ℤ) := by
        rw [← hcast_rec]
        exact Int.ofNat_le.mpr (hret.trans (hmax.trans ht_max))
      have hH0_eq : (H0 : ℤ) = (k * nStar : ℤ) + (tStar : ℤ) := by simp [H0]
      omega
  let xStar : ℕ → BCCVertex d := fun n ↦ x (j₀ + n)
  have hray_star : IsInfOpenBackbendRay ω β (bccHalfSlabTailRegion d l (k * nStar))
      (x j₀) xStar := by
    refine isInfOpenBackbendRay_iff.mpr ⟨rfl, fun n ↦ ?_⟩
    let πStar : List (BCCVertex d) := List.ofFn fun i : Fin (n + 1) ↦ xStar i
    let π : List (BCCVertex d) := List.ofFn fun i : Fin (j₀ + n + 1) ↦ x i
    have hπ := (isInfOpenBackbendRay_iff.mp hray).2 (j₀ + n)
    have hπ_open := (isOpenBackbendPathFromTo_iff.mp hπ).2
    have hπ_suf : π = (List.ofFn fun i : Fin j₀ ↦ x i) ++ πStar := by
      refine List.ext_getElem
        (by simp only [π, πStar, List.length_append, List.length_ofFn]; omega)
        fun r hr1 hr2 ↦ ?_
      have hr1' : r < j₀ + n + 1 := by simpa only [π, List.length_ofFn] using hr1
      by_cases hrj : r < j₀
      · rw [List.getElem_append_left (by simpa only [List.length_ofFn] using hrj)]
        dsimp only [π]
        rw [List.getElem_ofFn, List.getElem_ofFn]
      · rw [List.getElem_append_right
          (by simpa only [List.length_ofFn] using Nat.le_of_not_lt hrj)]
        dsimp only [π, πStar, xStar]
        rw [List.getElem_ofFn, List.getElem_ofFn]
        congr 1
        simp only [List.length_ofFn]
        omega
    have hopen_suf : IsOpenBCCPath ω (bccHalfSlab d 2 l) πStar :=
      hπ_open.of_isSuffix
        (List.ne_nil_of_length_pos (by simp only [πStar, List.length_ofFn]; omega))
        ⟨_, hπ_suf.symm⟩
    have hopen_suf' := isOpenBCCPath_iff.mp hopen_suf
    have hpath_suf' := isBCCPath_iff.mp hopen_suf'.1
    have hpath_tail : IsBCCPath (bccHalfSlabTailRegion d l (k * nStar)) πStar := by
      refine isBCCPath_iff.mpr ⟨hpath_suf'.1, hpath_suf'.2.1, fun u hu ↦ ?_, hpath_suf'.2.2.2⟩
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hu
      have hr' : r < n + 1 := by simpa only [πStar, List.length_ofFn] using hr
      have hget : πStar[r]'hr = x (j₀ + r) := by
        dsimp only [πStar, xStar]
        rw [List.getElem_ofFn]
      rw [hget]
      exact mem_bccHalfSlabTailRegion_iff.mpr
        ⟨(mem_bccHalfSlab_iff.mp (hx_mem_slab (j₀ + r))).1,
          hj_ge_kn (j₀ + r) (Nat.le_add_right _ _)⟩
    have hhead_star : πStar.head? = some (x j₀) := by
      rw [List.head?_eq_some_head (isBCCPath_iff.mp hpath_tail).1, Option.some.injEq,
        List.head_eq_getElem_zero]
      dsimp only [πStar, xStar]
      rw [List.getElem_ofFn]
      rfl
    have hlast_star : πStar.getLast? = some (xStar n) := by
      rw [List.getLast?_eq_some_getLast (isBCCPath_iff.mp hpath_tail).1, Option.some.injEq,
        List.getLast_eq_getElem]
      have hlen : πStar.length = n + 1 := List.length_ofFn
      have hget_last : πStar[πStar.length - 1] = xStar (πStar.length - 1) := by
        dsimp only [πStar]
        rw [List.getElem_ofFn]
      rw [hget_last, hlen, Nat.add_sub_cancel]
    refine isOpenBackbendPathFromTo_iff.mpr
      ⟨isBackbendPathFromTo_iff.mpr ⟨by rw [hj₀_eq]; exact Nat.cast_nonneg _, hpath_tail,
        hhead_star, hlast_star, fun i hi ↦ ?_⟩, isOpenBCCPath_iff.mpr ⟨hpath_tail, hopen_suf'.2⟩⟩
    have hi' : i < n + 1 := by simpa only [πStar, List.length_ofFn] using hi
    let hStar : ℤ := bccRecordLevel πStar i
    let hHat : ℤ := bccRecordLevel π (j₀ + i)
    have hhStar_ge : (k * nStar : ℤ) ≤ hStar := by
      rw [← hj₀_eq]
      refine (le_bccRecordLevel_iff (isBCCPath_iff.mp hpath_tail).1).mpr
        ⟨0, by simp only [πStar, List.length_ofFn]; omega, Nat.zero_le _, ?_⟩
      dsimp only [πStar, xStar]
      rw [List.getElem_ofFn]
      rfl
    have hh_le : hStar ≤ hHat := by
      refine (bccRecordLevel_le_iff (isBCCPath_iff.mp hpath_tail).1).mpr fun r hr hri ↦ ?_
      have hr' : r < n + 1 := by simpa only [πStar, List.length_ofFn] using hr
      have hget : πStar[r]'hr = π[j₀ + r]'(by simp only [π, List.length_ofFn]; omega) := by
        dsimp only [πStar, π, xStar]
        rw [List.getElem_ofFn, List.getElem_ofFn]
      rw [hget]
      have hπ_ne : π ≠ [] := List.ne_nil_of_length_pos (by simp only [π, List.length_ofFn]; omega)
      refine (le_bccRecordLevel_iff hπ_ne).mpr
        ⟨j₀ + r, by simp only [π, List.length_ofFn]; omega, by omega, le_rfl⟩
    have h_a_le_b : hStar.toNat ≤ hHat.toNat := by omega
    have htoNat_b : k * nStar ≤ hHat.toNat := by omega
    have hback_ji := (isBackbendPathFromTo_iff.mp (isOpenBackbendPathFromTo_iff.mp hπ).1).2.2.2.2
      (j₀ + i) (by simp only [List.length_ofFn]; omega)
    have hget_eq : π[j₀ + i]'(by simp only [π, List.length_ofFn]; omega) = πStar[i]'hi := by
      dsimp only [π, πStar, xStar]
      rw [List.getElem_ofFn, List.getElem_ofFn]
    change ((hStar - bccLastCoord d πStar[i]).toNat : ℕ∞) ≤ β hStar.toNat
    have hret_b : ((hHat - bccLastCoord d πStar[i]).toNat : ℕ∞) ≤ β hHat.toNat := by
      change ((bccRecordLevel π (j₀ + i) - bccLastCoord d πStar[i]).toNat : ℕ∞) ≤
        β (bccRecordLevel π (j₀ + i)).toNat
      rw [← heq hHat.toNat htoNat_b, ← hget_eq]
      exact hback_ji
    rw [← ENat.natCast_toNat (hcyc.ne_top hHat.toNat), Nat.cast_le] at hret_b
    have hmono := hstep.sub_toNat_mono hcyc h_a_le_b
    have ha_cast : (hStar.toNat : ℤ) = hStar := Int.toNat_of_nonneg (by omega)
    have hb_cast : (hHat.toNat : ℤ) = hHat := Int.toNat_of_nonneg (by omega)
    have hle_z : hStar - ((β hStar.toNat).toNat : ℤ) ≤ bccLastCoord d πStar[i] := by omega
    rw [← ENat.natCast_toNat (hcyc.ne_top hStar.toNat), Nat.cast_le]
    omega
  exact (infinite_bccBackbendCluster_iff_exists_ray
    (finite_bccHalfSlabWindowSeed hd l sStar (k * nStar))).mpr ⟨x j₀, hj₀_seed, xStar, hray_star⟩

/-- Core survival transfer on 2-dimensional half-slabs for $d \ge 2$ and $l \ge 1$: if
$\tilde{\beta}$ converges to a $k$-cyclic sequence $\beta$ with $\beta_{i+1} \le \beta_i + 1$,
then $\theta^{\tilde{\beta}}_{\mathbb{Q}_l^2}(p) > 0$ implies
$\theta^\beta_{\mathbb{Q}_{2l}^2}(p) > 0$. -/
theorem bccTheta_pos_halfSlab_two_mul_of_convergesToKCyclic {d k l : ℕ} (hd : 2 ≤ d) (hl : 1 ≤ l)
    {βtilde β : BackbendSeq} (hconv : ConvergesToKCyclic k βtilde β) (hstep : HasStepBound k β)
    {p : unitInterval} (hpos : 0 < bccTheta d βtilde (bccHalfSlab d 2 l) p) :
    0 < bccTheta d β (bccHalfSlab d 2 (2 * l)) p := by
  by_cases hp1 : (p : ℝ) = 1
  · have hp_eq : p = 1 := Subtype.ext hp1
    rw [hp_eq, bccTheta_one_halfSlab (by omega) (by decide) (by omega)]
    exact one_pos
  have hp_lt1 : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 hp1
  obtain ⟨hcyc, nStar, _, heq⟩ := convergesToKCyclic_iff_eventually_eq.mp hconv
  let tStar : ℕ := k * (kCyclicMax k β + 1)
  have ht_pos : 0 < tStar := Nat.mul_pos hcyc.pos (Nat.succ_pos _)
  have ht_max : kCyclicMax k β ≤ tStar :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hcyc.pos)
  let H0 : ℕ := k * nStar + tStar
  let μ := (bccGraph d).bondMeasure p
  let A : Set (BCCBondConfig d) := bccHalfSlabHitEvent d l H0 βtilde
  let B : Set (BCCBondConfig d) := bccHalfSlabBelowEvent d l H0 βtilde
  let A_s : ℕ → Set (BCCBondConfig d) := fun s ↦ bccHalfSlabBoundedHitEvent hd l H0 s βtilde
  have hsub_AB : {ω | (bccOriginCluster ω βtilde (bccHalfSlab d 2 l)).Infinite} ⊆ A ∪ B := by
    intro ω hω
    obtain ⟨x, hray⟩ := infinite_bccOriginCluster_iff_exists_ray.mp hω
    by_cases hreach : ∃ j : ℕ, (H0 : ℤ) ≤ bccLastCoord d (x j)
    · obtain ⟨j, hj⟩ := hreach
      obtain ⟨j', _, _, hj'⟩ := exists_bccLastCoord_eq_of_ray (by omega) hray (Nat.zero_le j)
        (by rw [(isInfOpenBackbendRay_iff.mp hray).1, map_zero]; exact Nat.cast_nonneg _) hj
      exact Or.inl (mem_bccHalfSlabHitEvent_iff.mpr ⟨x, hray, j', hj'⟩)
    · push Not at hreach
      exact Or.inr (mem_bccHalfSlabBelowEvent_iff.mpr ⟨x, hray, hreach⟩)
  have hB_zero : μ.real B = 0 := by
    let Vcyl : Set (BCCVertex d) :=
      {u : BCCVertex d | (∀ i : Fin d, i.1 < d - 2 → |u.1 i| ≤ (l : ℤ)) ∧
        0 ≤ bccLastCoord d u ∧ bccLastCoord d u ≤ (H0 : ℤ)}
    have hB_sub : B ⊆ {ω | (bccBackbendCluster ω βtilde Vcyl {0}).Infinite} := by
      intro ω hω
      obtain ⟨x, hray, hlt⟩ := mem_bccHalfSlabBelowEvent_iff.mp hω
      refine (Set.infinite_range_of_injective hray.injective).mono ?_
      rintro _ ⟨n, rfl⟩
      refine mem_bccBackbendCluster_iff.mpr ⟨0, rfl, List.ofFn fun i : Fin (n + 1) ↦ x i, ?_⟩
      have hπ := (isInfOpenBackbendRay_iff.mp hray).2 n
      have hπ_o := isOpenBackbendPathFromTo_iff.mp hπ
      have hπ_b := isBackbendPathFromTo_iff.mp hπ_o.1
      have hπ_p := isBCCPath_iff.mp hπ_b.2.1
      have hπ_c := isOpenBCCPath_iff.mp hπ_o.2
      have hsub_mem : ∀ u ∈ List.ofFn fun i : Fin (n + 1) ↦ x i, u ∈ Vcyl := by
        intro u hu
        obtain ⟨i, hi, rfl⟩ := List.mem_ofFn.mp hu
        have hslab := mem_bccHalfSlab_iff.mp (hπ_p.2.2.1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
        exact ⟨hslab.1, hslab.2, (hlt i.1).le⟩
      have hpath : IsBCCPath Vcyl (List.ofFn fun i : Fin (n + 1) ↦ x i) :=
        isBCCPath_iff.mpr ⟨hπ_p.1, hπ_p.2.1, hsub_mem, hπ_p.2.2.2⟩
      exact isOpenBackbendPathFromTo_iff.mpr
        ⟨isBackbendPathFromTo_iff.mpr ⟨hπ_b.1, hpath, hπ_b.2.2.1, hπ_b.2.2.2.1, hπ_b.2.2.2.2⟩,
          isOpenBCCPath_iff.mpr ⟨hpath, hπ_c.2⟩⟩
    have hcyl_zero := bondMeasure_real_infinite_horizontalCyl_eq_zero hd l H0 βtilde {0}
      (Set.finite_singleton 0) hp_lt1
    exact le_antisymm ((measureReal_mono hB_sub (measure_ne_top _ _)).trans hcyl_zero.le)
      measureReal_nonneg
  have hA_pos : 0 < μ.real A := by
    have hle : μ.real {ω | (bccOriginCluster ω βtilde (bccHalfSlab d 2 l)).Infinite} ≤
        μ.real A + μ.real B :=
      (measureReal_mono hsub_AB (measure_ne_top _ _)).trans (measureReal_union_le A B)
    rw [← bccTheta_def, hB_zero, add_zero] at hle
    exact hpos.trans_le hle
  have htend_enn : Tendsto (fun s ↦ μ (A_s s)) atTop (𝓝 (μ A)) := by
    dsimp only [A, A_s]
    rw [← iUnion_bccHalfSlabBoundedHitEvent_eq hd l H0 βtilde]
    exact tendsto_measure_iUnion_atTop (bccHalfSlabBoundedHitEvent_mono_width hd l H0 βtilde)
  have htend_real : Tendsto (fun s ↦ μ.real (A_s s)) atTop (𝓝 (μ.real A)) :=
    (ENNReal.continuousAt_toReal (measure_ne_top μ A)).tendsto.comp htend_enn
  obtain ⟨sStar, hsStar⟩ :=
    (htend_real.eventually (Ioi_mem_nhds (by linarith : 0 < μ.real A))).exists
  let V_B : Set (BCCVertex d) := bccHalfSlabTailRegion d l (k * nStar)
  let D_B : Set (BCCVertex d) := bccHalfSlabWindowSeed hd l sStar (k * nStar)
  have hD_fin : D_B.Finite := finite_bccHalfSlabWindowSeed hd l sStar (k * nStar)
  have hclaim := bccHalfSlabBoundedHitEvent_subset_backbendCluster hd hcyc hstep heq ht_pos ht_max
    (l := l) (sStar := sStar)
  have hsub_union : A_s sStar ⊆
      ⋃ z ∈ hD_fin.toFinset,
        {ω | (bccBackbendCluster ω β
          (bccTranslateSet (bccHalfSlab d 2 (2 * l)) z) {z}).Infinite} := by
    intro ω hω
    have hinf := hclaim hω
    obtain ⟨z, hz, x, hray⟩ := (infinite_bccBackbendCluster_iff_exists_ray hD_fin).mp hinf
    refine Set.mem_biUnion ((Set.Finite.mem_toFinset hD_fin).mpr hz) ?_
    have hz' := (mem_bccHalfSlabWindowSeed_iff hd).mp hz
    have hV_sub : V_B ⊆ bccTranslateSet (bccHalfSlab d 2 (2 * l)) z := by
      intro u hu
      have hu' := mem_bccHalfSlabTailRegion_iff.mp hu
      rw [mem_bccTranslateSet_iff, mem_bccHalfSlab_iff]
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · have hui := abs_le.mp (hu'.1 i hi)
        have hzi := abs_le.mp (hz'.1 i hi)
        rw [BCCVertex.sub_val_apply, abs_le]
        push_cast
        exact ⟨by omega, by omega⟩
      · rw [map_sub, hz'.2.2]
        omega
    refine (infinite_bccBackbendCluster_iff_exists_ray (Set.finite_singleton z)).mpr
      ⟨z, rfl, x, ?_⟩
    refine isInfOpenBackbendRay_iff.mpr ⟨(isInfOpenBackbendRay_iff.mp hray).1, fun n ↦ ?_⟩
    exact ((isInfOpenBackbendRay_iff.mp hray).2 n).mono le_rfl le_rfl hV_sub
  have hsum_pos : 0 < ∑ z ∈ hD_fin.toFinset,
      μ.real {ω | (bccBackbendCluster ω β
        (bccTranslateSet (bccHalfSlab d 2 (2 * l)) z) {z}).Infinite} :=
    hsStar.trans_le ((measureReal_mono hsub_union (measure_ne_top _ _)).trans
      (measureReal_biUnion_finset_le _ _))
  obtain ⟨z, hz, hz_pos⟩ : ∃ z ∈ hD_fin.toFinset,
      0 < μ.real {ω | (bccBackbendCluster ω β
        (bccTranslateSet (bccHalfSlab d 2 (2 * l)) z) {z}).Infinite} := by
    by_contra! hle0
    have hsum_le : ∑ z ∈ hD_fin.toFinset,
        μ.real {ω | (bccBackbendCluster ω β
          (bccTranslateSet (bccHalfSlab d 2 (2 * l)) z) {z}).Infinite} ≤ 0 :=
      Finset.sum_nonpos fun z hz ↦ hle0 z hz
    linarith
  have hz_mem := ((mem_bccHalfSlabWindowSeed_iff hd).mp ((Set.Finite.mem_toFinset hD_fin).mp hz))
  have htr := bondMeasure_real_infinite_bccBackbendCluster_translate_of_isKCyclic hcyc
    (bccHalfSlab d 2 (2 * l)) ({0} : Set (BCCVertex d))
    (fun _ hx ↦ by simp at hx; simp [hx]) (v := z) (by rw [hz_mem.2.2]; exact Nat.cast_nonneg _)
    ⟨(nStar : ℤ), by rw [hz_mem.2.2]; simp⟩ p
  have hz_eq : μ.real {ω | (bccBackbendCluster ω β
      (bccTranslateSet (bccHalfSlab d 2 (2 * l)) z) {z}).Infinite} =
      bccTheta d β (bccHalfSlab d 2 (2 * l)) p := by
    simpa [μ, bccOriginCluster_def, bccTheta_def] using htr
  rwa [← hz_eq]

/-- General-dimension two-dimensional half-slab critical probability bounds for $d \ge 2$ and
$l \ge 1$. -/
theorem bccCritProb_halfSlab_two_bounds_of_le {d k l : ℕ} (hd : 2 ≤ d) (hl : 1 ≤ l)
    {βtilde β : BackbendSeq} (hconv : ConvergesToKCyclic k βtilde β) (hstep : HasStepBound k β) :
    bccCritProb d β (bccHalfSlab d 2 (2 * l)) ≤ bccCritProb d βtilde (bccHalfSlab d 2 l) ∧
      bccCritProb d βtilde (bccHalfSlab d 2 l) ≤ bccCritProb d β (bccHalfSlab d 2 l) :=
  ⟨bccCritProb_le_of_theta_pos_imp fun _ hp ↦
      bccTheta_pos_halfSlab_two_mul_of_convergesToKCyclic hd hl hconv hstep hp,
    bccCritProb_le_of_theta_pos_imp fun _ hp ↦
      bccTheta_pos_of_convergesToKCyclic_bccHalfSlab (by omega) (by decide) hl hconv hp⟩

/-- **Two-dimensional half-slab critical probability bounds**: for $d \ge 3$ and $l \ge 1$, if
$\tilde{\beta}$ converges to a $k$-cyclic backbend sequence $\beta$ satisfying
$\beta_{i+1} \le \beta_i + 1$ for all $0 \le i < k$, then
$p^\beta_c(\mathbb{Q}_{2l}^2) \le p^{\tilde{\beta}}_c(\mathbb{Q}_l^2) \le
p^\beta_c(\mathbb{Q}_l^2)$. -/
theorem bccCritProb_halfSlab_two_bounds {d k l : ℕ} (hd : 3 ≤ d) (hl : 1 ≤ l)
    {βtilde β : BackbendSeq} (hconv : ConvergesToKCyclic k βtilde β) (hstep : HasStepBound k β) :
    bccCritProb d β (bccHalfSlab d 2 (2 * l)) ≤ bccCritProb d βtilde (bccHalfSlab d 2 l) ∧
      bccCritProb d βtilde (bccHalfSlab d 2 l) ≤ bccCritProb d β (bccHalfSlab d 2 l) :=
  bccCritProb_halfSlab_two_bounds_of_le (by omega) hl hconv hstep

/-- **Planar half-space equality without from-below assumption**: in dimension $d = 2$, if
$\tilde{\beta}$ converges to a $k$-cyclic backbend sequence $\beta$ satisfying
$\beta_{i+1} \le \beta_i + 1$ for all $0 \le i < k$, then
$p^{\tilde{\beta}}_c(\mathbb{H}) = p^\beta_c(\mathbb{H})$. -/
theorem bccCritProb_eq_of_convergesToKCyclic_two_dim {k : ℕ} {βtilde β : BackbendSeq}
    (hconv : ConvergesToKCyclic k βtilde β) (hstep : HasStepBound k β) :
    bccCritProb 2 βtilde (bccHalfSpace 2) = bccCritProb 2 β (bccHalfSpace 2) := by
  have hb := bccCritProb_halfSlab_two_bounds_of_le le_rfl Nat.one_pos hconv hstep
  rw [bccHalfSlab_two_dim 1, bccHalfSlab_two_dim 2] at hb
  exact le_antisymm hb.2 hb.1

end TwoDimHalfSlabBounds

end Papers.arxiv_2108_10025
