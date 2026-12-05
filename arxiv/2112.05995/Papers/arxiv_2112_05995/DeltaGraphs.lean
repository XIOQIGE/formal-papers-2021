module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Collins, Jianfeng Yao, Wangjun Yuan,
   "On spectral distribution of sample covariance matrices from large dimensional and large
   k-fold tensor products", arXiv:2112.05995, https://arxiv.org/abs/2112.05995, DOI:
   https://doi.org/10.1214/22-ejp825. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_05995.Defs
public import Mathlib.Order.Partition.Finpartition
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.CardEmbedding
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.Order.Partition.Finpartition

/-!
# Combinatorics of Canonical Sequences and $\Delta$-Graphs

Combinatorics of canonical restricted-growth sequences, kernel partitions, canonical relabeling
bijections, bipartite $\Delta$-graphs, acyclic flow balance, the five-way $\Delta_1$--$\Delta_5$
classification, vertex-count bounds, and union-graph vertex bounds under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_05995.kerPartition`, `Papers.arxiv_2112_05995.seqOfPartition`,
  `Papers.arxiv_2112_05995.canonicalSeqsPartitionEquiv`,
  `Papers.arxiv_2112_05995.canonicalRelabelEquiv`, `Papers.arxiv_2112_05995.card_sSequences`.
* `Papers.arxiv_2112_05995.connected_gluedGraph`,
  `Papers.arxiv_2112_05995.downEdgeMult_eq_upEdgeMult_of_isAcyclic`,
  `Papers.arxiv_2112_05995.inDelta_trichotomy`,
  `Papers.arxiv_2112_05995.vertex_sum_of_inDelta5`,
  `Papers.arxiv_2112_05995.unionEdgeMult`, `Papers.arxiv_2112_05995.union_seqDistinctCount_le`.

## Source correspondence

* `LSD-1211.tex`, lines 219--236, 408--412, 603--605 (`arXiv:2112.05995`).
-/

public section
noncomputable section
namespace Papers.arxiv_2112_05995

open Finset BigOperators

/-! ### Sequence multiplicities, $s$-sequence partition, and kernel partitions -/

/-- The multiplicities of all elements in `β` along a length-`p` sequence sum to `p`. -/
theorem sum_seqDeg_eq {p : ℕ} {β : Type*} [Fintype β] [DecidableEq β] (α : Fin p → β) :
    ∑ t : β, seqDeg α t = p := by
  simp only [seqDeg_def]
  simpa using (Finset.card_eq_sum_card_fiberwise
    (f := α) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm

/-- Every label in `Fin s` appears at least once in any canonical `s`-sequence. -/
theorem one_le_seqDeg_of_mem_canonicalSeqs {s p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ canonicalSeqs s p) (t : Fin s) : 1 ≤ seqDeg α t := by
  obtain ⟨j, rfl⟩ := (mem_canonicalSeqs_iff.mp hα).1 t
  rw [seqDeg_def]; exact Finset.card_pos.mpr ⟨j, by simp⟩

/-- Any canonical `s`-sequence of positive length `p` satisfies `1 ≤ s` and `s ≤ p`. -/
theorem bounds_of_mem_canonicalSeqs {s p : ℕ} {α : Fin p → Fin s}
    (hp : 1 ≤ p) (hα : α ∈ canonicalSeqs s p) : 1 ≤ s ∧ s ≤ p :=
  ⟨Nat.zero_lt_of_lt (α ⟨0, hp⟩).isLt, (Finset.card_fin s ▸ Finset.card_eq_sum_ones _).trans_le
    ((Finset.sum_le_sum fun t _ ↦ one_le_seqDeg_of_mem_canonicalSeqs hα t).trans_eq
      (sum_seqDeg_eq α))⟩

/-- There are no canonical `0`-sequences of positive length `p`. -/
theorem canonicalSeqs_zero_left_of_pos {p : ℕ} (hp : 1 ≤ p) : canonicalSeqs 0 p = ∅ := by
  ext α; exact Fin.elim0 (α ⟨0, hp⟩)

/-- If `p < s`, there are no canonical `s`-sequences of length `p`. -/
theorem canonicalSeqs_eq_empty_of_lt {s p : ℕ} (h : p < s) : canonicalSeqs s p = ∅ := by
  ext α; simp only [Finset.notMem_empty, iff_false]; intro hα
  have := (Finset.card_fin s ▸ Finset.card_eq_sum_ones _).trans_le
    ((Finset.sum_le_sum fun t _ ↦ one_le_seqDeg_of_mem_canonicalSeqs hα t).trans_eq
      (sum_seqDeg_eq α))
  omega

/-- The families `sSequences s p m` are pairwise disjoint across distinct values of `s`. -/
theorem pairwiseDisjoint_sSequences (p m : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (fun s ↦ sSequences s p m) :=
  fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_sSequences_iff.mp h₁).symm.trans (mem_sSequences_iff.mp h₂))

/-- For `1 ≤ p`, all sequences `Fin p → Fin m` partition into `sSequences s p m` (`1 ≤ s ≤ p`). -/
theorem univ_eq_biUnion_sSequences {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    (Finset.univ : Finset (Fin p → Fin m)) =
      (Finset.Icc 1 p).biUnion (fun s ↦ sSequences s p m) := by
  ext α; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_Icc, mem_sSequences_iff,
    true_iff]
  exact ⟨(Finset.univ.image α).card, ⟨Finset.card_pos.mpr ⟨α ⟨0, hp⟩,
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, Finset.card_image_le.trans_eq (by simp)⟩, rfl⟩

/-- Kernel partition of `Fin p` induced by equality of values along `α : Fin p → β`. -/
def kerPartition {p : ℕ} {β : Type*} [DecidableEq β] (α : Fin p → β) :
    Finpartition (Finset.univ : Finset (Fin p)) := Finpartition.ofSetoid (Setoid.ker α)

/-- Two positions lie in the same block of `kerPartition α` iff `α` takes equal values there. -/
@[simp] theorem mem_part_kerPartition_iff {p : ℕ} {β : Type*} [DecidableEq β]
    (α : Fin p → β) (u v : Fin p) : v ∈ (kerPartition α).part u ↔ α u = α v :=
  Finpartition.mem_part_ofSetoid_iff_rel

/-- The number of blocks of `kerPartition α` equals `seqDistinctCount α`. -/
theorem card_parts_kerPartition {p : ℕ} {β : Type*} [DecidableEq β] (α : Fin p → β) :
    (kerPartition α).parts.card = seqDistinctCount α := by
  let P := kerPartition α; rw [seqDistinctCount_apply]
  refine Finset.card_bij (fun B hB ↦ α (B.min' (P.nonempty_of_mem_parts hB)))
    (fun _ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)) (fun B₁ hB₁ B₂ hB₂ heq ↦ ?_)
    (fun y hy ↦ ?_)
  · rw [← P.part_eq_of_mem hB₁ (Finset.min'_mem _ (P.nonempty_of_mem_parts hB₁)),
      ← P.part_eq_of_mem hB₂ (Finset.min'_mem _ (P.nonempty_of_mem_parts hB₂))]
    exact P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ _))
      ((mem_part_kerPartition_iff α _ _).mpr heq.symm)
  · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨P.part u, P.part_mem.2 (Finset.mem_univ u), ((mem_part_kerPartition_iff α u _).mp
      (Finset.min'_mem _ (P.part_nonempty.2 (Finset.mem_univ u)))).symm⟩

/-- Any canonical `s`-sequence `α` induces a kernel partition with `s` parts. -/
theorem card_parts_kerPartition_of_mem_canonicalSeqs {s p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ canonicalSeqs s p) : (kerPartition α).parts.card = s := by
  rw [card_parts_kerPartition, seqDistinctCount_apply,
    Finset.eq_univ_of_forall fun t ↦ Finset.mem_image.mpr
      ⟨((mem_canonicalSeqs_iff.mp hα).1 t).choose, Finset.mem_univ _,
        ((mem_canonicalSeqs_iff.mp hα).1 t).choose_spec⟩]; simp

private abbrev partMins {p : ℕ} (P : Finpartition (Finset.univ : Finset (Fin p))) :
    Finset (Fin p) := Finset.univ.filter fun x : Fin p ↦ ∀ y ∈ P.part x, x ≤ y

private lemma card_partMins {p : ℕ} (P : Finpartition (Finset.univ : Finset (Fin p))) :
    (partMins P).card = P.parts.card := by convert P.card_filter_forall_mem_part_ge

private lemma min_part_mem_partMins {p : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p))) (u : Fin p) :
    (P.part u).min' (P.part_nonempty.2 (Finset.mem_univ u)) ∈ partMins P := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy ↦ ?_⟩
  rw [P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ u))
    (Finset.min'_mem _ (P.part_nonempty.2 (Finset.mem_univ u)))] at hy
  exact Finset.min'_le _ y hy

private lemma part_eq_of_mem_partMins {p : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin p))} {m : Fin p} (hm : m ∈ partMins P) :
    (P.part m).min' (P.part_nonempty.2 (Finset.mem_univ m)) = m :=
  le_antisymm (Finset.min'_le _ _ (P.mem_part (Finset.mem_univ m)))
    ((Finset.mem_filter.mp hm).2 _ (Finset.min'_mem _ (P.part_nonempty.2 (Finset.mem_univ m))))

/-- Canonical `s`-sequence of an `s`-part `Finpartition` of `Fin p` ordered by part minima. -/
def seqOfPartition {s p : ℕ} (P : Finpartition (Finset.univ : Finset (Fin p)))
    (hP : P.parts.card = s) (u : Fin p) : Fin s :=
  ((partMins P).orderIsoOfFin ((card_partMins P).trans hP)).symm
    ⟨(P.part u).min' (P.part_nonempty.2 (Finset.mem_univ u)), min_part_mem_partMins P u⟩

/-- `seqOfPartition P hP` is always a canonical `s`-sequence. -/
theorem seqOfPartition_mem_canonicalSeqs {s p : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p))) (hP : P.parts.card = s) :
    seqOfPartition P hP ∈ canonicalSeqs s p := by
  let iso := (partMins P).orderIsoOfFin ((card_partMins P).trans hP)
  have hval_iso (t : Fin s) : seqOfPartition P hP (iso t).1 = t := by
    simp only [seqOfPartition]
    rw [show (⟨(P.part (iso t).1).min' _, min_part_mem_partMins P (iso t).1⟩ : partMins P) =
      iso t from Subtype.ext (part_eq_of_mem_partMins (iso t).2)]
    exact iso.symm_apply_apply t
  rw [mem_canonicalSeqs_iff]; refine ⟨fun t ↦ ⟨(iso t).1, hval_iso t⟩, fun hp ↦ ?_, fun u _ ↦ ?_⟩
  · have h0 : (P.part ⟨0, hp⟩).min' (P.part_nonempty.2 (Finset.mem_univ _)) = ⟨0, hp⟩ :=
      le_antisymm (Finset.min'_le _ _ (P.mem_part (Finset.mem_univ _)))
        (Fin.le_def.mpr (Nat.zero_le _))
    set t := seqOfPartition P hP ⟨0, hp⟩; by_contra ht
    have ht_pos : 0 < t.val := Nat.pos_of_ne_zero ht
    have hlt : (iso ⟨0, lt_of_lt_of_le ht_pos t.isLt.le⟩).1 < (iso t).1 :=
      iso.strictMono (Fin.mk_lt_mk.mpr ht_pos)
    have h1 : iso t = ⟨_, min_part_mem_partMins P ⟨0, hp⟩⟩ := by
      simp only [t, seqOfPartition]; exact iso.apply_symm_apply _
    rw [(congrArg Subtype.val h1).trans h0] at hlt; exact Nat.not_lt_zero _ hlt
  · set t := seqOfPartition P hP u
    by_cases ht0 : t.val = 0
    · omega
    · have ht_pos : 0 < t.val := Nat.pos_of_ne_zero ht0
      let t' : Fin s := ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
      have hlt : (iso t').1 < (iso t).1 :=
        iso.strictMono (Fin.mk_lt_mk.mpr (Nat.sub_lt ht_pos Nat.one_pos))
      have h1 : iso t = ⟨_, min_part_mem_partMins P u⟩ := by
        simp only [t, seqOfPartition]; exact iso.apply_symm_apply _
      have hju : (iso t').1 < u := lt_of_lt_of_le hlt
        ((congrArg Subtype.val h1).le.trans (Finset.min'_le _ _ (P.mem_part (Finset.mem_univ u))))
      have hsup : t'.val ≤ (Finset.univ.filter (· < u)).sup (fun j ↦ (seqOfPartition P hP j).val) :=
        hval_iso t' ▸ Finset.le_sup (f := fun j ↦ (seqOfPartition P hP j).val)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hju⟩)
      simp only [t'] at hsup; omega

/-- The kernel partition of `seqOfPartition P hP` recovers `P`. -/
theorem kerPartition_seqOfPartition {s p : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p))) (hP : P.parts.card = s) :
    kerPartition (seqOfPartition P hP) = P := by
  refine Finpartition.ext_of_part fun u _ ↦ ?_; ext v; rw [mem_part_kerPartition_iff]
  simp only [seqOfPartition, OrderIso.symm_apply_eq, OrderIso.apply_symm_apply, Subtype.mk.injEq]
  refine ⟨fun hmin ↦ ?_, fun hv ↦ ?_⟩
  · have hpu : P.part u = P.part v := by
      rw [← P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ u))
          (Finset.min'_mem _ (P.part_nonempty.2 (Finset.mem_univ u))),
        ← P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ v))
          (Finset.min'_mem _ (P.part_nonempty.2 (Finset.mem_univ v))), hmin]
    exact hpu ▸ P.mem_part (Finset.mem_univ v)
  · simp_rw [P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ u)) hv]

/-- Applying `seqOfPartition` to `kerPartition α` recovers any canonical `s`-sequence `α`. -/
theorem seqOfPartition_kerPartition {s p : ℕ} {α : Fin p → Fin s} (hα : α ∈ canonicalSeqs s p)
    (hP : (kerPartition α).parts.card = s := card_parts_kerPartition_of_mem_canonicalSeqs hα) :
    seqOfPartition (kerPartition α) hP = α := by
  obtain ⟨hsurj, h0, hstep⟩ := mem_canonicalSeqs_iff.mp hα; let P := kerPartition α
  have hne (t : Fin s) : (Finset.univ.filter fun j : Fin p ↦ α j = t).Nonempty := by
    obtain ⟨j, rfl⟩ := hsurj t; exact ⟨j, by simp⟩
  let firstOcc (t : Fin s) : Fin p := (Finset.univ.filter fun j : Fin p ↦ α j = t).min' (hne t)
  have hfirst_val (t : Fin s) : α (firstOcc t) = t :=
    (Finset.mem_filter.mp (Finset.min'_mem _ (hne t))).2
  have hprev (u : Fin p) (t : Fin s) (ht : t < α u) : ∃ j < u, t ≤ α j := by
    have hp_pos : 0 < p := Nat.zero_lt_of_lt u.isLt
    have hu_pos : 0 < u.val := by
      by_contra hu0; have hu_eq : u = ⟨0, hp_pos⟩ := Fin.ext (show u.val = 0 by omega)
      have hlt_val : t.val < (α u).val := ht
      rw [hu_eq, h0 hp_pos] at hlt_val; exact Nat.not_lt_zero _ hlt_val
    obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_sup (Finset.univ.filter (· < u))
      ⟨⟨0, hp_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        show (⟨0, hp_pos⟩ : Fin p) < u from hu_pos⟩⟩ (fun j : Fin p ↦ (α j).val)
    have := hstep u hu_pos; have : t.val < (α u).val := ht
    exact ⟨j, (Finset.mem_filter.mp hj_mem).2, Fin.le_def.mpr (by omega)⟩
  have hfirst_le : ∀ u : Fin p, ∀ t : Fin s, t ≤ α u → firstOcc t ≤ u := by
    intro u; induction u using WellFounded.induction (wellFounded_lt (α := Fin p)) with
    | h u ih =>
      intro t htu; rcases htu.eq_or_lt with rfl | hlt
      · exact Finset.min'_le _ _ (by simp)
      · obtain ⟨j, hju, htj⟩ := hprev u t hlt; exact (ih j hju t htj).trans hju.le
  have hmono : StrictMono firstOcc := fun t₁ t₂ ht ↦ by
    obtain ⟨j, hju, htj⟩ := hprev (firstOcc t₂) t₁ (by rwa [hfirst_val])
    exact (hfirst_le j t₁ htj).trans_lt hju
  let iso := (partMins P).orderIsoOfFin ((card_partMins P).trans hP)
  have hmin_u (u : Fin p) :
      (P.part u).min' (P.part_nonempty.2 (Finset.mem_univ u)) = firstOcc (α u) := by
    have hp_eq : P.part u = Finset.univ.filter (fun j : Fin p ↦ α j = α u) := by
      ext j; simp [P, eq_comm]
    dsimp only [firstOcc]; simp_rw [hp_eq]
  have hfirst_mem (t : Fin s) : firstOcc t ∈ partMins P := by
    have h := min_part_mem_partMins P (firstOcc t); rwa [hmin_u, hfirst_val] at h
  let g : Fin s → Fin s := fun t ↦ iso.symm ⟨firstOcc t, hfirst_mem t⟩
  have hg_mono : StrictMono g := fun _ _ hab ↦ iso.symm.strictMono (hmono hab)
  have hg_bij : Function.Bijective g := Finite.injective_iff_bijective.mp hg_mono.injective
  have hg_id (t : Fin s) : g t = t := by
    by_contra hne'
    have hlt : t.val < (g t).val := lt_of_le_of_ne (hg_mono.id_le t) (Fin.val_ne_of_ne hne').symm
    have hsum_lt := Finset.sum_lt_sum (s := Finset.univ) (f := Fin.val) (g := fun x ↦ (g x).val)
      (fun x _ ↦ hg_mono.id_le x) ⟨t, Finset.mem_univ t, hlt⟩
    have hsum_eq : ∑ x : Fin s, (g x).val = ∑ x : Fin s, x.val :=
      Equiv.sum_comp (Equiv.ofBijective g hg_bij) Fin.val
    omega
  funext u; simp only [seqOfPartition]
  rw [show (⟨(P.part u).min' _, min_part_mem_partMins P u⟩ : partMins P) =
    ⟨firstOcc (α u), hfirst_mem (α u)⟩ from Subtype.ext (hmin_u u)]
  exact hg_id (α u)

/-- Equivalence between canonical `s`-sequences of length `p` and `s`-block `Finpartition`s. -/
def canonicalSeqsPartitionEquiv (s p : ℕ) :
    canonicalSeqs s p ≃ {P : Finpartition (Finset.univ : Finset (Fin p)) // P.parts.card = s} where
  toFun α := ⟨kerPartition α.1, card_parts_kerPartition_of_mem_canonicalSeqs α.2⟩
  invFun P := ⟨seqOfPartition P.1 P.2, seqOfPartition_mem_canonicalSeqs P.1 P.2⟩
  left_inv α := Subtype.ext (seqOfPartition_kerPartition α.2)
  right_inv P := Subtype.ext (kerPartition_seqOfPartition P.1 P.2)

/-! ### Canonical relabeling equivalence and degree products -/

/-- Relabeling a canonical `s`-sequence along `Fin s ↪ Fin m` produces an `s`-sequence. -/
theorem relabelSeq_mem_sSequences {s p m : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ canonicalSeqs s p) (φ : Fin s ↪ Fin m) : relabelSeq φ α ∈ sSequences s p m := by
  rw [mem_sSequences_iff, relabelSeq_def, ← Finset.image_image,
    Finset.card_image_of_injective _ φ.injective]
  have h := card_parts_kerPartition_of_mem_canonicalSeqs hα
  rwa [card_parts_kerPartition, seqDistinctCount_apply] at h

/-- Bijection `(α, φ) ↦ relabelSeq φ α` onto `sSequences s p m`. -/
def canonicalRelabelEquiv (s p m : ℕ) :
    canonicalSeqs s p × (Fin s ↪ Fin m) ≃ sSequences s p m :=
  Equiv.ofBijective (fun x ↦ ⟨relabelSeq x.2 x.1.1, relabelSeq_mem_sSequences x.1.2 x.2⟩)
    ⟨fun ⟨⟨α₁, hα₁⟩, φ₁⟩ ⟨⟨α₂, hα₂⟩, φ₂⟩ heq ↦ by
      have hfn : relabelSeq φ₁ α₁ = relabelSeq φ₂ α₂ := Subtype.ext_iff.mp heq
      have hker : kerPartition α₁ = kerPartition α₂ := Finpartition.ext_of_part fun u _ ↦ by
        ext v; rw [mem_part_kerPartition_iff, mem_part_kerPartition_iff, ← φ₁.injective.eq_iff,
          ← φ₂.injective.eq_iff]
        have h1 := congrFun hfn u; have h2 := congrFun hfn v
        simp only [relabelSeq_apply] at h1 h2; rw [h1, h2]
      have hα_eq : α₁ = α₂ := by
        rw [← seqOfPartition_kerPartition hα₁, ← seqOfPartition_kerPartition hα₂]; congr 1
      subst hα_eq; refine Prod.ext rfl (by
        ext t; obtain ⟨u, rfl⟩ := (mem_canonicalSeqs_iff.mp hα₁).1 t
        have h1 := congrFun hfn u; simp only [relabelSeq_apply] at h1; exact congrArg Fin.val h1),
    fun ⟨β, hβ⟩ ↦ by
      have hP : (kerPartition β).parts.card = s := by
        rw [card_parts_kerPartition, seqDistinctCount_apply]; exact mem_sSequences_iff.mp hβ
      let α := seqOfPartition (kerPartition β) hP
      have hα : α ∈ canonicalSeqs s p := seqOfPartition_mem_canonicalSeqs _ hP
      have hker : kerPartition α = kerPartition β := kerPartition_seqOfPartition _ hP
      let r : Fin s → Fin p := fun t ↦ ((mem_canonicalSeqs_iff.mp hα).1 t).choose
      have hr : ∀ t, α (r t) = t := fun t ↦ ((mem_canonicalSeqs_iff.mp hα).1 t).choose_spec
      let φ : Fin s ↪ Fin m := ⟨fun t ↦ β (r t), fun t₁ t₂ h ↦ by
        have hmem := (mem_part_kerPartition_iff β (r t₁) (r t₂)).mpr h
        rwa [← hker, mem_part_kerPartition_iff, hr, hr] at hmem⟩
      refine ⟨⟨⟨α, hα⟩, φ⟩, Subtype.ext (funext fun u ↦ ?_)⟩
      simp only [relabelSeq_apply, φ]
      have hmem := (mem_part_kerPartition_iff α u (r (α u))).mpr (hr (α u)).symm
      rw [hker, mem_part_kerPartition_iff] at hmem; exact hmem.symm⟩

/-- Underlying sequence of `canonicalRelabelEquiv`. -/
@[simp] theorem canonicalRelabelEquiv_coe (s p m : ℕ) (α : canonicalSeqs s p) (φ : Fin s ↪ Fin m) :
    ((canonicalRelabelEquiv s p m (α, φ)) : Fin p → Fin m) = relabelSeq φ α.1 := by rfl

/-- Cardinality of `sSequences s p m` as `|C_{s,p}| * m.descFactorial s`. -/
theorem card_sSequences (s p m : ℕ) :
    (sSequences s p m).card = (canonicalSeqs s p).card * m.descFactorial s := by
  have h := Fintype.card_congr (canonicalRelabelEquiv s p m)
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_fin] at h; exact h.symm

/-- Rewriting a sum over `sSequences s p m` via `canonicalSeqs s p` and `Fin s ↪ Fin m`. -/
theorem sum_sSequences_eq {M : Type*} [AddCommMonoid M] (s p m : ℕ) (f : (Fin p → Fin m) → M) :
    ∑ β ∈ sSequences s p m, f β =
      ∑ α ∈ canonicalSeqs s p, ∑ φ : Fin s ↪ Fin m, f (relabelSeq φ α) := by
  rw [← Finset.sum_coe_sort (sSequences s p m),
    ← Equiv.sum_comp (canonicalRelabelEquiv s p m) (fun x : sSequences s p m ↦ f x.1),
    Fintype.sum_prod_type]
  simp_rw [canonicalRelabelEquiv_coe]
  exact Finset.sum_coe_sort (canonicalSeqs s p) (fun α ↦ ∑ φ : Fin s ↪ Fin m, f (relabelSeq φ α))

/-- Relabeling preserves vertex multiplicities along the injection `φ`. -/
@[simp] theorem seqDeg_relabelSeq {s p m : ℕ} (φ : Fin s ↪ Fin m) (α : Fin p → Fin s) (t : Fin s) :
    seqDeg (relabelSeq φ α) (φ t) = seqDeg α t := by simp [seqDeg_def, φ.injective.eq_iff]

/-- Grouping a product along `α : Fin p → β` by distinct labels via `seqDeg`. -/
theorem prod_eq_prod_pow_seqDeg {p : ℕ} {β M : Type*} [Fintype β] [DecidableEq β] [CommMonoid M]
    (α : Fin p → β) (g : β → M) : ∏ u : Fin p, g (α u) = ∏ t : β, g t ^ seqDeg α t := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := α) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [Finset.prod_congr rfl (fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]), Finset.prod_const,
    ← seqDeg_def]

/-- Product of `g` along a relabeled sequence `relabelSeq φ α` grouped by `seqDeg α`. -/
theorem prod_relabelSeq_eq_prod_pow_seqDeg {s p m : ℕ} {M : Type*} [CommMonoid M]
    (φ : Fin s ↪ Fin m) (α : Fin p → Fin s) (g : Fin m → M) :
    ∏ u : Fin p, g (relabelSeq φ α u) = ∏ t : Fin s, g (φ t) ^ seqDeg α t := by
  simp_rw [relabelSeq_apply]; exact prod_eq_prod_pow_seqDeg α (fun t ↦ g (φ t))

/-! ### Edge multiplicity sums, connectedness, and acyclic flow balance -/

private lemma card_filter_eq_sum_fiber {p : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (P : Fin p → Prop) [DecidablePred P] (g : Fin p → β) :
    (Finset.univ.filter P).card = ∑ b : β, (Finset.univ.filter fun u ↦ P u ∧ g u = b).card :=
  (Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ.filter P)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).trans
    (Finset.sum_congr rfl fun _ _ ↦ congrArg Finset.card (by ext u; simp))

/-- Out-degree of column vertex `a` in down edges equals `seqDeg α a`. -/
theorem sum_downEdgeMult_right {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r) (a : Fin s) :
    ∑ b : Fin r, downEdgeMult α w a b = seqDeg α a := by
  simp only [downEdgeMult_def, seqDeg_def]; exact (card_filter_eq_sum_fiber (α · = a) w).symm

/-- In-degree of column vertex `a` in up edges equals `seqDeg α a`. -/
theorem sum_upEdgeMult_right {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r) (a : Fin s) :
    ∑ b : Fin r, upEdgeMult α w a b = seqDeg α a := by
  simp only [upEdgeMult_def, seqDeg_def]
  have hrot : (Finset.univ.filter fun u : Fin p ↦ α (finRotate p u) = a).card =
      (Finset.univ.filter fun u : Fin p ↦ α u = a).card :=
    Finset.card_bij (fun u _ ↦ finRotate p u)
      (fun _ hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h ↦ (finRotate p).injective h)
      (fun v hv ↦ ⟨(finRotate p).symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [(finRotate p).apply_symm_apply]; exact (Finset.mem_filter.mp hv).2⟩,
        (finRotate p).apply_symm_apply v⟩)
  rw [← hrot, card_filter_eq_sum_fiber (fun u ↦ α (finRotate p u) = a) w]
  exact Finset.sum_congr rfl fun _ _ ↦ congrArg Finset.card (by ext u; simp [and_comm])

/-- In-degree of row vertex `b` in down edges equals `seqDeg w b`. -/
theorem sum_downEdgeMult_left {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r) (b : Fin r) :
    ∑ a : Fin s, downEdgeMult α w a b = seqDeg w b := by
  simp only [downEdgeMult_def, seqDeg_def, card_filter_eq_sum_fiber (w · = b) α]
  exact Finset.sum_congr rfl fun _ _ ↦ congrArg Finset.card (by ext u; simp [and_comm])

/-- Out-degree of row vertex `b` in up edges equals `seqDeg w b`. -/
theorem sum_upEdgeMult_left {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r) (b : Fin r) :
    ∑ a : Fin s, upEdgeMult α w a b = seqDeg w b := by
  simp only [upEdgeMult_def, seqDeg_def]
  exact (card_filter_eq_sum_fiber (w · = b) (fun u ↦ α (finRotate p u))).symm

/-- Total number of down edges in `g(w, α)` is `p`. -/
theorem sum_downEdgeMult {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r) :
    ∑ a : Fin s, ∑ b : Fin r, downEdgeMult α w a b = p := by
  simp_rw [sum_downEdgeMult_right, sum_seqDeg_eq]

/-- Total number of up edges in `g(w, α)` is `p`. -/
theorem sum_upEdgeMult {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r) :
    ∑ a : Fin s, ∑ b : Fin r, upEdgeMult α w a b = p := by
  simp_rw [sum_upEdgeMult_right, sum_seqDeg_eq]

/-- Total undirected edge multiplicity across all vertex pairs in `g(w, α)` is `2 * p`. -/
theorem sum_edgeMult {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r) :
    ∑ a : Fin s, ∑ b : Fin r, edgeMult α w a b = 2 * p := by
  simp_rw [edgeMult_apply, Finset.sum_add_distrib, sum_downEdgeMult, sum_upEdgeMult]; omega

private def bipGraph {α β : Type*} (R : α → β → Prop) : SimpleGraph (α ⊕ β) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inr b => R a b
    | Sum.inr b, Sum.inl a => R a b
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

private lemma reachable_of_closed_walk {p : ℕ} {α β : Type*} (G : SimpleGraph (α ⊕ β))
    (f : Fin p → α) (g : Fin p → β) (hd : ∀ u, G.Adj (Sum.inl (f u)) (Sum.inr (g u)))
    (hu : ∀ u, G.Adj (Sum.inr (g u)) (Sum.inl (f (finRotate p u)))) (u₀ u : Fin p) :
    G.Reachable (Sum.inl (f u₀)) (Sum.inl (f u)) ∧
      G.Reachable (Sum.inl (f u₀)) (Sum.inr (g u)) := by
  have hstep : ∀ k : ℕ, G.Reachable (Sum.inl (f u₀)) (Sum.inl (f ((finRotate p ^ k) u₀))) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]; exact ih.trans ((hd _).reachable.trans (hu _).reachable)
  have hsc : (finRotate p).SameCycle u₀ u := TauCeti.orbitCount_le_one_iff.mp
    (by rw [TauCeti.orbitCount_finRotate]; split_ifs <;> omega) u₀ u
  obtain ⟨k, _, _, rfl⟩ := hsc.exists_pow_eq; exact ⟨hstep k, (hstep k).trans (hd _).reachable⟩

private lemma pos_card_filter_pair {p : ℕ} {ξ₁ ξ₂ : Type*} [DecidableEq ξ₁] [DecidableEq ξ₂]
    (f : Fin p → ξ₁) (g : Fin p → ξ₂) (u : Fin p) :
    0 < (Finset.univ.filter fun v : Fin p ↦ f v = f u ∧ g v = g u).card :=
  Finset.card_pos.mpr ⟨u, by simp⟩

/-- If `1 ≤ p` and `α` and `w` are surjective, then `gluedGraph α w` is connected. -/
theorem connected_gluedGraph {p s r : ℕ} {α : Fin p → Fin s} {w : Fin p → Fin r}
    (hp : 1 ≤ p) (hα : Function.Surjective α) (hw : Function.Surjective w) :
    (gluedGraph α w).Connected := by
  have hd (u : Fin p) : (gluedGraph α w).Adj (Sum.inl (α u)) (Sum.inr (w u)) :=
    (gluedGraph_adj_inl_inr α w _ _).mpr
      (Nat.add_pos_left (downEdgeMult_def α w _ _ ▸ pos_card_filter_pair α w u) _)
  have hu (u : Fin p) : (gluedGraph α w).Adj (Sum.inr (w u)) (Sum.inl (α (finRotate p u))) :=
    (gluedGraph_adj_inr_inl α w _ _).mpr
      (Nat.add_pos_right _ (upEdgeMult_def α w _ _ ▸ pos_card_filter_pair w (α ∘ finRotate p) u))
  let u₀ : Fin p := ⟨0, hp⟩
  have hreach (v : Fin s ⊕ Fin r) : (gluedGraph α w).Reachable (Sum.inl (α u₀)) v := by
    rcases v with a | b
    · obtain ⟨u, rfl⟩ := hα a; exact (reachable_of_closed_walk _ α w hd hu u₀ u).1
    · obtain ⟨u, rfl⟩ := hw b; exact (reachable_of_closed_walk _ α w hd hu u₀ u).2
  exact (SimpleGraph.connected_iff _).mpr
    ⟨fun v₁ v₂ ↦ (hreach v₁).symm.trans (hreach v₂), ⟨Sum.inl (α u₀)⟩⟩

private lemma cancel_unique_diff {ι : Type*} [Fintype ι] {f g : ι → ℕ}
    (hsum : ∑ x, f x = ∑ x, g x) {x₀ : ι} (hrest : ∀ x ≠ x₀, f x = g x) : f x₀ = g x₀ := by
  classical
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ x₀),
    ← Finset.add_sum_erase _ g (Finset.mem_univ x₀)] at hsum
  have heq : ∑ x ∈ Finset.univ.erase x₀, f x = ∑ x ∈ Finset.univ.erase x₀, g x :=
    Finset.sum_congr rfl fun x hx ↦ hrest x (Finset.ne_of_mem_erase hx)
  omega

/-- **Tree flow balance**: whenever `gluedGraph α w` is acyclic, every vertex pair has equal down
and up edge multiplicities (`downEdgeMult α w a b = upEdgeMult α w a b`). -/
theorem downEdgeMult_eq_upEdgeMult_of_isAcyclic {p s r : ℕ} {α : Fin p → Fin s}
    {w : Fin p → Fin r} (hacyc : (gluedGraph α w).IsAcyclic) (a : Fin s) (b : Fin r) :
    downEdgeMult α w a b = upEdgeMult α w a b := by
  classical
  by_contra hne
  let H := bipGraph fun a' b' ↦ downEdgeMult α w a' b' ≠ upEdgeMult α w a' b'
  have hH_le : H ≤ gluedGraph α w := fun x y hxy ↦ by
    cases x <;> cases y
    · exact False.elim hxy
    · rw [gluedGraph_adj_inl_inr]; change downEdgeMult _ _ _ _ ≠ upEdgeMult _ _ _ _ at hxy; omega
    · rw [gluedGraph_adj_inr_inl]; change downEdgeMult _ _ _ _ ≠ upEdgeMult _ _ _ _ at hxy; omega
    · exact False.elim hxy
  let c : H.ConnectedComponent := H.connectedComponentMk (Sum.inl a)
  have hadj0 : H.Adj (Sum.inl a) (Sum.inr b) := hne
  have _ : Nontrivial c.supp :=
    ⟨⟨Sum.inl a, by simp [c]⟩, ⟨Sum.inr b, by
      simp [c, SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.eq, hadj0.symm.reachable]⟩,
      fun h ↦ Sum.inl_ne_inr (Subtype.ext_iff.mp h)⟩
  obtain ⟨v, hv⟩ :=
    ((hacyc.anti hH_le).isTree_connectedComponent c).exists_vert_degree_one_of_nontrivial
  obtain ⟨u, huv, hu_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
  have hv_adj : H.Adj v.1 u.1 := huv
  have hv_uniq (z : Fin s ⊕ Fin r) (hz : H.Adj v.1 z) : z = u.1 :=
    congrArg Subtype.val (hu_uniq ⟨z, (SimpleGraph.ConnectedComponent.mem_supp_iff c z).mpr
      ((SimpleGraph.ConnectedComponent.eq.mpr hz.symm.reachable).trans
        ((SimpleGraph.ConnectedComponent.mem_supp_iff c v.1).mp v.2))⟩ hz)
  rcases hv_eq : v.1 with a₁ | b₁ <;> rw [hv_eq] at hv_adj hv_uniq <;>
    rcases hu_eq : u.1 with a₂ | b₂ <;> rw [hu_eq] at hv_adj hv_uniq
  · exact False.elim hv_adj
  · exact hv_adj (cancel_unique_diff
      ((sum_downEdgeMult_right α w a₁).trans (sum_upEdgeMult_right α w a₁).symm)
      fun x hx ↦ by_contra fun h' ↦ hx (Sum.inr.inj (hv_uniq (Sum.inr x) h')))
  · exact hv_adj (cancel_unique_diff
      ((sum_downEdgeMult_left α w b₁).trans (sum_upEdgeMult_left α w b₁).symm)
      fun x hx ↦ by_contra fun h' ↦ hx (Sum.inl.inj (hv_uniq (Sum.inl x) h')))
  · exact False.elim hv_adj

/-- Corollary of `downEdgeMult_eq_upEdgeMult_of_isAcyclic` when `gluedGraph α w` is a tree. -/
theorem downEdgeMult_eq_upEdgeMult_of_isTree {p s r : ℕ} {α : Fin p → Fin s}
    {w : Fin p → Fin r} (htree : (gluedGraph α w).IsTree) (a : Fin s) (b : Fin r) :
    downEdgeMult α w a b = upEdgeMult α w a b :=
  downEdgeMult_eq_upEdgeMult_of_isAcyclic htree.isAcyclic a b

/-! ### Five-way $\Delta_1$--$\Delta_5$ classification and vertex bounds -/

private lemma card_edgeFinset_bipartite {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph (α ⊕ β)) [DecidableRel G.Adj]
    (hL : ∀ a₁ a₂, ¬ G.Adj (Sum.inl a₁) (Sum.inl a₂))
    (hR : ∀ b₁ b₂, ¬ G.Adj (Sum.inr b₁) (Sum.inr b₂)) :
    G.edgeFinset.card =
      (Finset.univ.filter fun ab : α × β ↦ G.Adj (Sum.inl ab.1) (Sum.inr ab.2)).card := by
  classical
  refine Eq.symm (Finset.card_bij (fun ab _ ↦ s(Sum.inl ab.1, Sum.inr ab.2))
    (fun ab hab ↦ SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hab).2)
    (fun ab₁ _ ab₂ _ heq ↦ ?_) (fun e he ↦ ?_))
  · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · exact False.elim (Sum.inl_ne_inr h1)
  · induction e using Sym2.ind with | _ x y =>
    have hadj : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
    rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂
    · exact False.elim (hL a₁ a₂ hadj)
    · exact ⟨(a₁, b₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
    · exact ⟨(a₂, b₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩, Sym2.eq_swap⟩
    · exact False.elim (hR b₁ b₂ hadj)

/-- Number of simple edges of `gluedGraph α w` as vertex pairs with positive `edgeMult`. -/
theorem card_edgeFinset_gluedGraph {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r)
    [DecidableRel (gluedGraph α w).Adj] :
    (gluedGraph α w).edgeFinset.card =
      (Finset.univ.filter fun ab : Fin s × Fin r ↦ 0 < edgeMult α w ab.1 ab.2).card := by
  rw [card_edgeFinset_bipartite (gluedGraph α w)
    (not_gluedGraph_adj_inl_inl α w) (not_gluedGraph_adj_inr_inr α w)]
  simp only [gluedGraph_adj_inl_inr, edgeMult_apply]

private lemma sum_activePairs {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r)
    (f : Fin s → Fin r → ℕ) (hf : ∀ a b, edgeMult α w a b = 0 → f a b = 0) :
    ∑ ab ∈ Finset.univ.filter (fun ab : Fin s × Fin r ↦ 0 < edgeMult α w ab.1 ab.2),
      f ab.1 ab.2 = ∑ a : Fin s, ∑ b : Fin r, f a b := by
  rw [Finset.sum_subset (Finset.subset_univ _) fun ab _ hnot ↦ hf ab.1 ab.2
    (by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot; omega),
    Fintype.sum_prod_type]

/-- Every graph in $\Delta_1$ has `r + s = p + 1`. -/
theorem vertex_sum_of_inDelta1 {p s r : ℕ} {α : Fin p → Fin s} {w : Fin p → Fin r}
    (h : InDelta1 α w) : r + s = p + 1 := by
  classical
  obtain ⟨hpair, htree⟩ := inDelta1_iff.mp h; have hcard := htree.card_edgeFinset
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, card_edgeFinset_gluedGraph] at hcard
  let S := Finset.univ.filter fun ab : Fin s × Fin r ↦ 0 < edgeMult α w ab.1 ab.2
  have hp : ∑ ab ∈ S, downEdgeMult α w ab.1 ab.2 = p :=
    (sum_activePairs α w _ fun a b h0 ↦ by rw [edgeMult_apply] at h0; omega).trans
      (sum_downEdgeMult α w)
  have hone : ∑ ab ∈ S, downEdgeMult α w ab.1 ab.2 = S.card :=
    (show ∑ ab ∈ S, downEdgeMult α w ab.1 ab.2 = ∑ _ab ∈ S, (1 : ℕ) from
      Finset.sum_congr rfl fun ab hab ↦ by
        have hpos := (Finset.mem_filter.mp hab).2; have := hpair ab.1 ab.2
        rw [edgeMult_apply] at hpos; omega).trans (by simp)
  change S.card + 1 = s + r at hcard; omega

/-- Every graph in $\Delta_3$ has `r + s = p`. -/
theorem vertex_sum_of_inDelta3 {p s r : ℕ} {α : Fin p → Fin s} {w : Fin p → Fin r}
    (h : InDelta3 α w) : r + s = p := (inDelta3_iff.mp h).2.2.2

/-- Every graph in $\Delta_4$ has `r + s = p`. -/
theorem vertex_sum_of_inDelta4 {p s r : ℕ} {α : Fin p → Fin s} {w : Fin p → Fin r}
    (h : InDelta4 α w) : r + s = p := by
  classical
  obtain ⟨⟨ab₀, hab₀, huniq⟩, hcases, htree⟩ := inDelta4_iff.mp h
  have hcard := htree.card_edgeFinset
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, card_edgeFinset_gluedGraph] at hcard
  let S := Finset.univ.filter fun ab : Fin s × Fin r ↦ 0 < edgeMult α w ab.1 ab.2
  have hab₀_mem : ab₀ ∈ S := by simp [S, edgeMult_apply, hab₀.1, hab₀.2]
  have hp : ∑ ab ∈ S, downEdgeMult α w ab.1 ab.2 = p :=
    (sum_activePairs α w _ fun a b h0 ↦ by rw [edgeMult_apply] at h0; omega).trans
      (sum_downEdgeMult α w)
  rw [← Finset.add_sum_erase _ _ hab₀_mem, hab₀.1] at hp
  have herase : ∑ x ∈ S.erase ab₀, downEdgeMult α w x.1 x.2 = (S.erase ab₀).card :=
    (show ∑ x ∈ S.erase ab₀, downEdgeMult α w x.1 x.2 = ∑ _x ∈ S.erase ab₀, (1 : ℕ) from
      Finset.sum_congr rfl fun ab hab ↦ by
        have hpos := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hab)).2
        rcases hcases ab.1 ab.2 with h2 | ⟨_, _⟩
        · exact False.elim (Finset.ne_of_mem_erase hab (huniq ab h2))
        · rw [edgeMult_apply] at hpos; omega).trans (by simp)
  rw [herase, Finset.card_erase_of_mem hab₀_mem] at hp
  have : 1 ≤ S.card := Finset.card_pos.mpr ⟨ab₀, hab₀_mem⟩
  change S.card + 1 = s + r at hcard; omega

/-- Five-way exhaustiveness and mutual exclusivity of $\Delta_1$--$\Delta_5$. -/
theorem inDelta_trichotomy {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r) :
    (InDelta1 α w ∨ InDelta2 α w ∨ InDelta3 α w ∨ InDelta4 α w ∨ InDelta5 α w) ∧
      ¬ (InDelta1 α w ∧ InDelta2 α w) ∧ ¬ (InDelta1 α w ∧ InDelta3 α w) ∧
      ¬ (InDelta1 α w ∧ InDelta4 α w) ∧ ¬ (InDelta2 α w ∧ InDelta3 α w) ∧
      ¬ (InDelta2 α w ∧ InDelta4 α w) ∧ ¬ (InDelta3 α w ∧ InDelta4 α w) ∧
      (InDelta5 α w ↔ ¬ InDelta1 α w ∧ ¬ InDelta2 α w ∧ ¬ InDelta3 α w ∧ ¬ InDelta4 α w) := by
  refine ⟨by simp only [inDelta5_def]; tauto, ?_, ?_, ?_, ?_, ?_, ?_, inDelta5_def⟩
  · rintro ⟨h1, h2⟩; obtain ⟨a, b, _⟩ := inDelta2_iff.mp h2; have := (inDelta1_iff.mp h1).1 a b
    omega
  · rintro ⟨h1, h3⟩; have := vertex_sum_of_inDelta1 h1; have := vertex_sum_of_inDelta3 h3; omega
  · rintro ⟨h1, h4⟩; have := vertex_sum_of_inDelta1 h1; have := vertex_sum_of_inDelta4 h4; omega
  · rintro ⟨h2, h3⟩; obtain ⟨a, b, _⟩ := inDelta2_iff.mp h2; have := (inDelta3_iff.mp h3).1 a b
    omega
  · rintro ⟨h2, h4⟩; obtain ⟨a, b, _⟩ := inDelta2_iff.mp h2
    rcases (inDelta4_iff.mp h4).2.1 a b with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rintro ⟨h3, h4⟩; exact (inDelta3_iff.mp h3).2.2.1 (inDelta4_iff.mp h4).2.2.isAcyclic

/-- If `r ≠ p + 1 - s`, then `(α, w)` cannot belong to $\Delta_1$. -/
theorem not_inDelta1_of_r_ne {p s r : ℕ} {α : Fin p → Fin s} {w : Fin p → Fin r}
    (hr : r ≠ p + 1 - s) : ¬ InDelta1 α w := fun h1 ↦ by have := vertex_sum_of_inDelta1 h1; omega

/-- If `r ≠ p - s`, then `(α, w)` cannot belong to $\Delta_3$. -/
theorem not_inDelta3_of_r_ne {p s r : ℕ} {α : Fin p → Fin s} {w : Fin p → Fin r}
    (hr : r ≠ p - s) : ¬ InDelta3 α w := fun h3 ↦ by have := vertex_sum_of_inDelta3 h3; omega

/-- If `r ≠ p - s`, then `(α, w)` cannot belong to $\Delta_4$. -/
theorem not_inDelta4_of_r_ne {p s r : ℕ} {α : Fin p → Fin s} {w : Fin p → Fin r}
    (hr : r ≠ p - s) : ¬ InDelta4 α w := fun h4 ↦ by have := vertex_sum_of_inDelta4 h4; omega

private lemma existsUnique_eq_one_of_sum_eq_one {ι : Type*} {S : Finset ι}
    {f : ι → ℕ} (hsum : ∑ x ∈ S, f x = 1) : (∃! x, x ∈ S ∧ f x = 1) ∧ ∀ x ∈ S, f x ≤ 1 := by
  classical
  obtain ⟨x₀, hx₀S, hx₀_ne⟩ : ∃ x₀ ∈ S, f x₀ ≠ 0 := by
    by_contra h; push Not at h; rw [Finset.sum_eq_zero h] at hsum; omega
  have hrest (y : ι) (hy : y ∈ S.erase x₀) : f y = 0 := by
    have := Finset.add_sum_erase S f hx₀S
    have := Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) hy; omega
  have hx₀_eq : f x₀ = 1 := by
    have hsplit := Finset.add_sum_erase S f hx₀S; rw [Finset.sum_eq_zero hrest] at hsplit; omega
  refine ⟨⟨x₀, ⟨hx₀S, hx₀_eq⟩, fun y ⟨hyS, _⟩ ↦ by_contra fun hne' ↦ ?_⟩, fun y hyS ↦ ?_⟩
  · have := hrest y (Finset.mem_erase.mpr ⟨hne', hyS⟩); omega
  · by_cases hy : y = x₀
    · subst hy; omega
    · have := hrest y (Finset.mem_erase.mpr ⟨hy, hyS⟩); omega

/-- Every surjective graph `(α, w)` with `1 ≤ p` in $\Delta_5$ satisfies `r + s ≤ p - 1`. -/
theorem vertex_sum_of_inDelta5 {p s r : ℕ} {α : Fin p → Fin s} {w : Fin p → Fin r}
    (hp : 1 ≤ p) (hα : Function.Surjective α) (hw : Function.Surjective w)
    (h5 : InDelta5 α w) : r + s ≤ p - 1 := by
  classical
  obtain ⟨hn1, hn2, hn3, hn4⟩ := inDelta5_def.mp h5
  have hconn := connected_gluedGraph hp hα hw
  let S := Finset.univ.filter fun ab : Fin s × Fin r ↦ 0 < edgeMult α w ab.1 ab.2
  have hncard_edge : Nat.card (gluedGraph α w).edgeSet = S.card := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, card_edgeFinset_gluedGraph]
  have hncard_vert : Nat.card (Fin s ⊕ Fin r) = s + r := by simp [Nat.card_eq_fintype_card]
  have htwo_le (ab : Fin s × Fin r) (hab : ab ∈ S) : 2 ≤ edgeMult α w ab.1 ab.2 := by
    have hpos := (Finset.mem_filter.mp hab).2
    have hne1 : edgeMult α w ab.1 ab.2 ≠ 1 := fun h1 ↦
      hn2 (inDelta2_iff.mpr ⟨ab.1, ab.2, by rwa [← edgeMult_apply]⟩)
    omega
  have hsum_S : ∑ ab ∈ S, edgeMult α w ab.1 ab.2 = 2 * p :=
    (sum_activePairs α w _ fun _ _ h0 ↦ h0).trans (sum_edgeMult α w)
  have hS_le_p : S.card ≤ p := by
    have := (show 2 * S.card = ∑ _ab ∈ S, 2 by simp [mul_comm]).trans_le (Finset.sum_le_sum htwo_le)
    omega
  have hall_two (hS_eq : S.card = p) (a : Fin s) (b : Fin r) :
      edgeMult α w a b = 0 ∨ edgeMult α w a b = 2 := by
    by_cases hab : (a, b) ∈ S
    · exact Or.inr (((Finset.sum_eq_sum_iff_of_le htwo_le).mp
        (by simp only [Finset.sum_const, smul_eq_mul]; omega) (a, b) hab).symm)
    · exact Or.inl (by
        have : ¬ 0 < edgeMult α w a b := fun h ↦ hab (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        omega)
  have htree_of (hc : S.card + 1 = s + r) : (gluedGraph α w).IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card, hncard_edge, hncard_vert]; exact ⟨hconn, hc⟩
  have hvert_le : s + r ≤ S.card + 1 := by
    have h := hconn.card_vert_le_card_edgeSet_add_one; rwa [hncard_vert, hncard_edge] at h
  have hne_p1 : r + s ≠ p + 1 := fun heq ↦ by
    have hS_eq : S.card = p := by omega
    have htree := htree_of (by omega)
    refine hn1 (inDelta1_iff.mpr ⟨fun a b ↦ ?_, htree⟩)
    have hbal := downEdgeMult_eq_upEdgeMult_of_isTree htree a b
    have h02 := hall_two hS_eq a b; rw [edgeMult_apply] at h02; exact ⟨hbal, by omega⟩
  have hne_p : r + s ≠ p := fun heq ↦ by
    rcases Nat.eq_or_lt_of_le hS_le_p with hS_eq | hS_lt
    · have hnacyc : ¬ (gluedGraph α w).IsAcyclic := fun hacyc ↦ by
        have _ : Nonempty (Fin s ⊕ Fin r) := hconn.nonempty
        have hle := hacyc.ncard_edgeSet_add_one_le_card
        rw [← Nat.card_coe_set_eq, hncard_edge, hncard_vert] at hle; omega
      exact hn3 (inDelta3_iff.mpr ⟨fun a b ↦ by simpa using hall_two hS_eq a b, hconn, hnacyc, heq⟩)
    · have htree := htree_of (by omega)
      have hbal := downEdgeMult_eq_upEdgeMult_of_isTree htree
      have hdown_pos (ab : Fin s × Fin r) (hab : ab ∈ S) : 1 ≤ downEdgeMult α w ab.1 ab.2 := by
        have hpos := (Finset.mem_filter.mp hab).2; have := hbal ab.1 ab.2
        rw [edgeMult_apply] at hpos; omega
      have hdown_sum : ∑ ab ∈ S, downEdgeMult α w ab.1 ab.2 = p :=
        (sum_activePairs α w _ fun a b h0 ↦ by rw [edgeMult_apply] at h0; omega).trans
          (sum_downEdgeMult α w)
      have hsub_sum : ∑ ab ∈ S, (downEdgeMult α w ab.1 ab.2 - 1) = 1 := by
        have hadd : ∑ ab ∈ S, (downEdgeMult α w ab.1 ab.2 - 1) + ∑ _ab ∈ S, 1 =
            ∑ ab ∈ S, downEdgeMult α w ab.1 ab.2 := (Finset.sum_add_distrib.symm).trans
          (Finset.sum_congr rfl fun ab hab ↦ by have := hdown_pos ab hab; omega)
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at hadd; omega
      obtain ⟨⟨ab₀, ⟨hab₀S, _⟩, hab₀_uniq⟩, hsub_le⟩ := existsUnique_eq_one_of_sum_eq_one hsub_sum
      have hab₀_d : downEdgeMult α w ab₀.1 ab₀.2 = 2 := by have := hdown_pos ab₀ hab₀S; omega
      refine hn4 (inDelta4_iff.mpr
        ⟨⟨ab₀, ⟨hab₀_d, (hbal ab₀.1 ab₀.2).symm.trans hab₀_d⟩, fun ab ⟨hd, _⟩ ↦
          hab₀_uniq ab ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [edgeMult_apply]; omega⟩,
            by omega⟩⟩, fun a b ↦ ?_, htree⟩)
      by_cases hab : (a, b) ∈ S
      · have hle := hsub_le (a, b) hab; have hge := hdown_pos (a, b) hab; dsimp only at hle hge
        rcases (by omega : downEdgeMult α w a b = 2 ∨ downEdgeMult α w a b = 1) with hd2 | _
        · exact Or.inl ⟨hd2, (hbal a b).symm.trans hd2⟩
        · exact Or.inr ⟨hbal a b, by omega⟩
      · have : ¬ 0 < edgeMult α w a b := fun h ↦ hab (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [edgeMult_apply] at this; exact Or.inr ⟨hbal a b, by omega⟩
  omega

/-- Surjective graphs `(α, w)` with `1 ≤ p` outside $\Delta_1 \cup \Delta_2$ satisfy `r + s ≤ p`. -/
theorem r_add_s_le_of_not_inDelta1_not_inDelta2 {p s r : ℕ} {α : Fin p → Fin s}
    {w : Fin p → Fin r} (hp : 1 ≤ p) (hα : Function.Surjective α) (hw : Function.Surjective w)
    (hn1 : ¬ InDelta1 α w) (hn2 : ¬ InDelta2 α w) : r + s ≤ p := by
  by_cases h3 : InDelta3 α w
  · exact (vertex_sum_of_inDelta3 h3).le
  · by_cases h4 : InDelta4 α w
    · exact (vertex_sum_of_inDelta4 h4).le
    · have := vertex_sum_of_inDelta5 hp hα hw (inDelta5_def.mpr ⟨hn1, hn2, h3, h4⟩); omega

/-! ### Concatenated sequences and union-graph vertex bounds -/

/-- Image of `concatSeq α₁ α₂` equals the union of the images of `α₁` and `α₂`. -/
@[simp] theorem image_concatSeq {p : ℕ} {β : Type*} [DecidableEq β] (α₁ α₂ : Fin p → β) :
    Finset.univ.image (concatSeq α₁ α₂) = Finset.univ.image α₁ ∪ Finset.univ.image α₂ := by
  ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
  refine ⟨fun ⟨u, hu_eq⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hu_eq; by_cases hu : u.val < p
    · exact Or.inl ⟨⟨u.val, hu⟩, by rw [concatSeq_def]; simp [hu]⟩
    · exact Or.inr ⟨⟨u.val - p, by omega⟩, by rw [concatSeq_def]; simp [hu]⟩
  · rcases h with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨⟨j.val, by omega⟩, concatSeq_left α₁ α₂ j⟩
    · exact ⟨⟨p + j.val, by omega⟩, concatSeq_right α₁ α₂ j⟩

/-- Total undirected edge multiplicity of `(a, b)` in the union graph `g(w₁, α₁) ∪ g(w₂, α₂)`. -/
def unionEdgeMult {p : ℕ} {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (α₁ α₂ : Fin p → β) (w₁ w₂ : Fin p → γ) (a : β) (b : γ) : ℕ :=
  (Finset.univ.filter fun u : Fin p ↦ α₁ u = a ∧ w₁ u = b).card +
    (Finset.univ.filter fun u : Fin p ↦ w₁ u = b ∧ α₁ (finRotate p u) = a).card +
    (Finset.univ.filter fun u : Fin p ↦ α₂ u = a ∧ w₂ u = b).card +
    (Finset.univ.filter fun u : Fin p ↦ w₂ u = b ∧ α₂ (finRotate p u) = a).card

/-- Unfolded definition of `unionEdgeMult`. -/
theorem unionEdgeMult_def {p : ℕ} {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (α₁ α₂ : Fin p → β) (w₁ w₂ : Fin p → γ) (a : β) (b : γ) :
    unionEdgeMult α₁ α₂ w₁ w₂ a b =
      (Finset.univ.filter fun u : Fin p ↦ α₁ u = a ∧ w₁ u = b).card +
        (Finset.univ.filter fun u : Fin p ↦ w₁ u = b ∧ α₁ (finRotate p u) = a).card +
        (Finset.univ.filter fun u : Fin p ↦ α₂ u = a ∧ w₂ u = b).card +
        (Finset.univ.filter fun u : Fin p ↦ w₂ u = b ∧ α₂ (finRotate p u) = a).card := by rfl

/-- On `Fin s` and `Fin r`, `unionEdgeMult` equals `edgeMult α₁ w₁ a b + edgeMult α₂ w₂ a b`. -/
@[simp] theorem unionEdgeMult_eq_add_edgeMult {p s r : ℕ} (α₁ α₂ : Fin p → Fin s)
    (w₁ w₂ : Fin p → Fin r) (a : Fin s) (b : Fin r) :
    unionEdgeMult α₁ α₂ w₁ w₂ a b = edgeMult α₁ w₁ a b + edgeMult α₂ w₂ a b := by
  simp only [unionEdgeMult_def, edgeMult_apply, downEdgeMult_def, upEdgeMult_def]; omega

private lemma sum_fiber_le_p {p : ℕ} {ι γ : Type*} [DecidableEq γ] (S : Finset ι)
    (e : ι → γ) (he : Function.Injective e) (h : Fin p → γ) :
    ∑ x ∈ S, (Finset.univ.filter fun u : Fin p ↦ h u = e x).card ≤ p := by
  classical
  rw [← Finset.card_biUnion (fun x _ y _ hxy ↦ Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦
    hxy (he ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)))]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin p)

/-- **Union-graph vertex bound**: if `1 ≤ p`, `α₁` and `α₂` share at least one vertex, and the
union graph `g(w₁, α₁) ∪ g(w₂, α₂)` has no single edge (`unionEdgeMult ≠ 1` everywhere), then
`|(w₁, w₂)| + |(α₁, α₂)| ≤ 2 * p + 1`. -/
theorem union_seqDistinctCount_le {p : ℕ} {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {α₁ α₂ : Fin p → β} {w₁ w₂ : Fin p → γ} (hp : 1 ≤ p) (hndisj : ¬ seqsDisjoint α₁ α₂)
    (hmult : ∀ a b, unionEdgeMult α₁ α₂ w₁ w₂ a b ≠ 1) :
    seqDistinctCount (concatSeq w₁ w₂) + seqDistinctCount (concatSeq α₁ α₂) ≤ 2 * p + 1 := by
  classical
  let A : Finset β := Finset.univ.image (concatSeq α₁ α₂)
  let B : Finset γ := Finset.univ.image (concatSeq w₁ w₂)
  have hA_eq : A = Finset.univ.image α₁ ∪ Finset.univ.image α₂ := image_concatSeq α₁ α₂
  have hB_eq : B = Finset.univ.image w₁ ∪ Finset.univ.image w₂ := image_concatSeq w₁ w₂
  have hα₁A (u : Fin p) : α₁ u ∈ A := hA_eq ▸ Finset.mem_union_left _ (mem_image_of_mem _ (by simp))
  have hα₂A (u : Fin p) : α₂ u ∈ A :=
    hA_eq ▸ Finset.mem_union_right _ (mem_image_of_mem _ (by simp))
  have hw₁B (u : Fin p) : w₁ u ∈ B := hB_eq ▸ Finset.mem_union_left _ (mem_image_of_mem _ (by simp))
  have hw₂B (u : Fin p) : w₂ u ∈ B :=
    hB_eq ▸ Finset.mem_union_right _ (mem_image_of_mem _ (by simp))
  let G := bipGraph fun (a : A) (b : B) ↦ 0 < unionEdgeMult α₁ α₂ w₁ w₂ a.1 b.1
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let u₀ : Fin p := ⟨0, hp⟩
  obtain ⟨_, ha₀₁, ha₀₂⟩ := Finset.not_disjoint_iff.mp (mt seqsDisjoint_iff.mpr hndisj)
  obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp ha₀₁
  obtain ⟨u₂, _, hu₂_eq⟩ := Finset.mem_image.mp ha₀₂
  have hwalk1 := reachable_of_closed_walk G (fun u ↦ ⟨α₁ u, hα₁A u⟩) (fun u ↦ ⟨w₁ u, hw₁B u⟩)
    (fun u ↦ by
      change 0 < unionEdgeMult α₁ α₂ w₁ w₂ (α₁ u) (w₁ u)
      have := pos_card_filter_pair α₁ w₁ u; rw [unionEdgeMult_def]; omega)
    (fun u ↦ by
      change 0 < unionEdgeMult α₁ α₂ w₁ w₂ (α₁ (finRotate p u)) (w₁ u)
      have : 0 < (Finset.univ.filter fun v ↦ w₁ v = w₁ u ∧
          α₁ (finRotate p v) = α₁ (finRotate p u)).card := Finset.card_pos.mpr ⟨u, by simp⟩
      rw [unionEdgeMult_def]; omega) u₀
  have hwalk2 := reachable_of_closed_walk G (fun u ↦ ⟨α₂ u, hα₂A u⟩) (fun u ↦ ⟨w₂ u, hw₂B u⟩)
    (fun u ↦ by
      change 0 < unionEdgeMult α₁ α₂ w₁ w₂ (α₂ u) (w₂ u)
      have := pos_card_filter_pair α₂ w₂ u; rw [unionEdgeMult_def]; omega)
    (fun u ↦ by
      change 0 < unionEdgeMult α₁ α₂ w₁ w₂ (α₂ (finRotate p u)) (w₂ u)
      have : 0 < (Finset.univ.filter fun v ↦ w₂ v = w₂ u ∧
          α₂ (finRotate p v) = α₂ (finRotate p u)).card := Finset.card_pos.mpr ⟨u, by simp⟩
      rw [unionEdgeMult_def]; omega) u₂
  have hbridge : G.Reachable (Sum.inl ⟨α₁ u₀, hα₁A u₀⟩) (Sum.inl ⟨α₂ u₂, hα₂A u₂⟩) :=
    (congrArg Sum.inl (Subtype.ext hu₂_eq.symm) :
      (Sum.inl ⟨α₁ u₁, hα₁A u₁⟩ : A ⊕ B) = Sum.inl ⟨α₂ u₂, hα₂A u₂⟩) ▸ (hwalk1 u₁).1
  have hreach (v : A ⊕ B) : G.Reachable (Sum.inl ⟨α₁ u₀, hα₁A u₀⟩) v := by
    rcases v with ⟨a, ha⟩ | ⟨b, hb⟩
    · rcases Finset.mem_union.mp (hA_eq ▸ ha) with ha₁ | ha₂
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha₁; exact (hwalk1 u).1
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha₂; exact hbridge.trans (hwalk2 u).1
    · rcases Finset.mem_union.mp (hB_eq ▸ hb) with hb₁ | hb₂
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hb₁; exact (hwalk1 u).2
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hb₂; exact hbridge.trans (hwalk2 u).2
  have hG_conn : G.Connected := (SimpleGraph.connected_iff _).mpr
    ⟨fun v₁ v₂ ↦ (hreach v₁).symm.trans (hreach v₂), ⟨Sum.inl ⟨α₁ u₀, hα₁A u₀⟩⟩⟩
  let E := Finset.univ.filter fun ab : A × B ↦ G.Adj (Sum.inl ab.1) (Sum.inr ab.2)
  have hedge : G.edgeFinset.card = E.card :=
    card_edgeFinset_bipartite G (fun _ _ h ↦ h) (fun _ _ h ↦ h)
  have hvert_le : A.card + B.card ≤ E.card + 1 := by
    have h := hG_conn.card_vert_le_card_edgeSet_add_one
    rwa [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
      Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hedge] at h
  have hinj : Function.Injective (fun ab : A × B ↦ (ab.1.1, ab.2.1)) :=
    fun _ _ h ↦ Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)
  have hle_d (f : Fin p → β) (g : Fin p → γ) :
      ∑ ab ∈ E, (Finset.univ.filter fun u ↦ f u = ab.1.1 ∧ g u = ab.2.1).card ≤ p :=
    (Finset.sum_congr rfl fun _ _ ↦ congrArg Finset.card (by ext u; simp [Prod.ext_iff])).trans_le
      (sum_fiber_le_p E _ hinj (fun u ↦ (f u, g u)))
  have hle_u (f : Fin p → β) (g : Fin p → γ) :
      ∑ ab ∈ E, (Finset.univ.filter fun u ↦ g u = ab.2.1 ∧ f (finRotate p u) = ab.1.1).card ≤ p :=
    (Finset.sum_congr rfl fun _ _ ↦ congrArg Finset.card
      (by ext u; simp [Prod.ext_iff, and_comm])).trans_le
      (sum_fiber_le_p E _ hinj (fun u ↦ (f (finRotate p u), g u)))
  have hsum_E : ∑ ab ∈ E, unionEdgeMult α₁ α₂ w₁ w₂ ab.1.1 ab.2.1 ≤ 4 * p := by
    simp only [unionEdgeMult_def, Finset.sum_add_distrib]
    have := hle_d α₁ w₁; have := hle_u α₁ w₁; have := hle_d α₂ w₂; have := hle_u α₂ w₂; omega
  have h2E : 2 * E.card ≤ ∑ ab ∈ E, unionEdgeMult α₁ α₂ w₁ w₂ ab.1.1 ab.2.1 :=
    (show 2 * E.card = ∑ _ab ∈ E, 2 by simp [mul_comm]).trans_le
      (Finset.sum_le_sum fun ab hab ↦ by
        have hpos : 0 < unionEdgeMult α₁ α₂ w₁ w₂ ab.1.1 ab.2.1 := (Finset.mem_filter.mp hab).2
        have := hmult ab.1.1 ab.2.1; omega)
  rw [seqDistinctCount_apply, seqDistinctCount_apply]; change B.card + A.card ≤ 2 * p + 1; omega

/-- **Factorized union vertex bound**: if `1 ≤ p`, `α₁` and `α₂` share at least one vertex,
`|w₁| + |α₁| ≤ p + 1`, and `|w₂| + |α₂| ≤ p + 1`, then `|(w₁, w₂)| + |(α₁, α₂)| ≤ 2 * p + 1`. -/
theorem union_seqDistinctCount_le_of_factor_bounds {p : ℕ} {β γ : Type*}
    [DecidableEq β] [DecidableEq γ] {α₁ α₂ : Fin p → β} {w₁ w₂ : Fin p → γ}
    (hp : 1 ≤ p) (hndisj : ¬ seqsDisjoint α₁ α₂)
    (h₁ : seqDistinctCount w₁ + seqDistinctCount α₁ ≤ p + 1)
    (h₂ : seqDistinctCount w₂ + seqDistinctCount α₂ ≤ p + 1) :
    seqDistinctCount (concatSeq w₁ w₂) + seqDistinctCount (concatSeq α₁ α₂) ≤ 2 * p + 1 := by
  rw [seqDistinctCount_apply, seqDistinctCount_apply, image_concatSeq, image_concatSeq]
  rw [seqDistinctCount_apply, seqDistinctCount_apply] at h₁ h₂
  obtain ⟨a₀, ha₀₁, ha₀₂⟩ := Finset.not_disjoint_iff.mp (mt seqsDisjoint_iff.mpr hndisj)
  have hinter : 1 ≤ (Finset.univ.image α₁ ∩ Finset.univ.image α₂).card :=
    Finset.card_pos.mpr ⟨a₀, Finset.mem_inter.mpr ⟨ha₀₁, ha₀₂⟩⟩
  have hunion_α := Finset.card_union_add_card_inter (Finset.univ.image α₁) (Finset.univ.image α₂)
  have hunion_w := Finset.card_union_le (Finset.univ.image w₁) (Finset.univ.image w₂)
  have hpos : 1 ≤ (Finset.univ.image α₁).card :=
    Finset.card_pos.mpr ⟨α₁ ⟨0, hp⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  omega

end Papers.arxiv_2112_05995
end
