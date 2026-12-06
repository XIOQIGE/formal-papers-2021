module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Michiel
   Smid, "Approximating bottleneck spanning trees on partitioned tuples of points",
   arXiv:2111.05780, https://arxiv.org/abs/2111.05780. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.ThreeExactCover
public import CslibFrontier.Computability.PCP.Approximation.KCenter
public import Papers.arxiv_2111_05780.DyerFrieze

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Data.List.GetD

/-!
# NP-Hardness and Inapproximability of $k$-PBST (Section 4, Theorem 7 & Corollary 2)

This module completes the Dyer–Frieze (1985) reduction from `ThreeExactCover` (`DyerFrieze`),
certifies its polynomial-time computability, and proves:

* `metricPBSTDecision_npHard`: decision `NP`-hardness of metric $k$-PBST for every `k ≥ 2`.
* `P_eq_NP_of_metric_kPBST_approx` (**Theorem 7**, and optimality of the
  factor `2` in **Theorem 8** for `k = 2, 3`).
* `P_eq_NP_of_nonmetric_kPBST_approx` (**Corollary 2**).
-/

public section

namespace Papers.arxiv_2111_05780

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- Extract the 3-sets selected by the part containing hub `a` (vertex `0`) in a $k$-PBST output. -/
@[expose] def dfExtractCover (k : ℕ) (C : List (List ℕ))
    (parts : List (List ℕ × List (ℕ × ℕ))) : List (List ℕ) :=
  let tags := dfTags k C
  let partA := (parts.find? fun p => decide (0 ∈ p.1)).getD ([], [])
  let setIdxs := partA.1.filterMap fun idx =>
    let t := tags.getD idx ((9, 0), 0)
    if t.1.1 = 4 then some t.1.2 else none
  (setIdxs.eraseDupsBy fun a b => decide (a = b)).map fun j => C.getD j []

/-- Exact-cover verifier on a candidate list of 3-sets (reusing `dfIsTriple`). -/
@[expose] def dfVerifyCover (C : List (List ℕ)) (sel : List (List ℕ)) : Bool :=
  (C.all dfIsTriple) &&
  (sel.all fun S => decide (S ∈ C)) &&
  (C.flatten.all fun u => decide ((sel.filter fun S => decide (u ∈ S)).length = 1))

private theorem dfTags_kind_props (k : ℕ) (C : List (List ℕ)) {t : (ℕ × ℕ) × ℕ}
    (ht : t ∈ dfTags k C) :
    (t.1.1 = 0 → t = ((0, 0), 0)) ∧
    (t.1.1 = 2 → t = ((2, 0), 0)) ∧
    (t.1.1 = 5 → t.2 = 0 ∧ t.1.2 < 3 * div3Unary (dfUniverse C).length) ∧
    (t.1.1 = 7 → t.2 = 0 ∧ t.1.2 < k - 2) ∧
    (t.1.1 = 4 → t.2 = 0 ∧ t.1.2 < C.length) := by
  rcases (mem_dfTags_iff k C t).mp ht with rfl | ⟨h1, _, _⟩ | rfl | ⟨h1, _, _⟩ |
      ⟨h1, hb, h2⟩ | ⟨h1, hb, h2⟩ | ⟨h1, _, _⟩ | ⟨h1, hb, h2⟩ | ⟨h1, _, _⟩
  · exact ⟨fun _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd (h1.symm.trans h) (by decide),
      fun h => absurd (h1.symm.trans h) (by decide),
      fun h => absurd (h1.symm.trans h) (by decide),
      fun h => absurd (h1.symm.trans h) (by decide),
      fun h => absurd (h1.symm.trans h) (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => rfl, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd (h1.symm.trans h) (by decide),
      fun h => absurd (h1.symm.trans h) (by decide),
      fun h => absurd (h1.symm.trans h) (by decide),
      fun h => absurd (h1.symm.trans h) (by decide),
      fun h => absurd (h1.symm.trans h) (by decide)⟩
  · exact ⟨fun h => absurd (h1.symm.trans h) (by decide),
      fun h => absurd (h1.symm.trans h) (by decide),
      fun h => absurd (h1.symm.trans h) (by decide),
      fun h => absurd (h1.symm.trans h) (by decide), fun _ => ⟨h2, hb⟩⟩
  · exact ⟨fun h => absurd (h1.symm.trans h) (by decide),
      fun h => absurd (h1.symm.trans h) (by decide), fun _ => ⟨h2, hb⟩,
      fun h => absurd (h1.symm.trans h) (by decide),
      fun h => absurd (h1.symm.trans h) (by decide)⟩
  · exact ⟨fun h => absurd (h1.symm.trans h) (by decide),
      fun h => absurd (h1.symm.trans h) (by decide),
      fun h => absurd (h1.symm.trans h) (by decide),
      fun h => absurd (h1.symm.trans h) (by decide),
      fun h => absurd (h1.symm.trans h) (by decide)⟩
  · exact ⟨fun h => absurd (h1.symm.trans h) (by decide),
      fun h => absurd (h1.symm.trans h) (by decide),
      fun h => absurd (h1.symm.trans h) (by decide), fun _ => ⟨h2, hb⟩,
      fun h => absurd (h1.symm.trans h) (by decide)⟩
  · exact ⟨fun h => absurd (h1.symm.trans h) (by decide),
      fun h => absurd (h1.symm.trans h) (by decide),
      fun h => absurd (h1.symm.trans h) (by decide),
      fun h => absurd (h1.symm.trans h) (by decide),
      fun h => absurd (h1.symm.trans h) (by decide)⟩

private theorem dfVerifyCover_of_exact_index_set {k : ℕ} {C : List (List ℕ)}
    (hwf : dfWellFormed C = true) {vertsA : List ℕ} {I : Finset (Fin C.length)}
    (hI_card_le : I.card ≤ div3Unary (dfUniverse C).length)
    (hI_covers : ∀ r < 3 * div3Unary (dfUniverse C).length,
      ∃ j ∈ I, (dfUniverse C).getD r 0 ∈ C.getD j.1 [])
    (hI_iff : ∀ j : Fin C.length,
      j ∈ I ↔ (dfTags k C).idxOf ((4, j.1), 0) ∈ vertsA) :
    let tags := dfTags k C
    let setIdxs := vertsA.filterMap fun idx =>
      let t := tags.getD idx ((9, 0), 0)
      if t.1.1 = 4 then some t.1.2 else none
    dfVerifyCover C ((setIdxs.eraseDupsBy fun a b => decide (a = b)).map fun j => C.getD j []) =
      true := by
  classical
  dsimp only
  let U := dfUniverse C
  let q := div3Unary U.length
  let tags := dfTags k C
  have hwf' := (dfWellFormed_iff C).mp hwf
  have htriples_b : C.all dfIsTriple = true := hwf'.1
  have hU_len : 3 * q = U.length := hwf'.2.1
  have hnd_tags : tags.Nodup := nodup_dfTags k C
  have hU_nd : U.Nodup := List.nodup_eraseDupsBy_eq _
  have hI_exact : ∀ u ∈ C.flatten, (I.filter fun j : Fin C.length => u ∈ C[j.1]).card = 1 := by
    have hge1 : ∀ u ∈ U.toFinset, 1 ≤ (I.filter fun j : Fin C.length => u ∈ C[j.1]).card := by
      intro u hu
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hu)
      obtain ⟨j, hjI, hmem_c⟩ := hI_covers r (by rw [hU_len]; exact hr)
      rw [List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ j.2] at hmem_c
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjI, hmem_c⟩⟩
    have hsum_le : ∑ u ∈ U.toFinset, (I.filter fun j : Fin C.length => u ∈ C[j.1]).card ≤
        U.toFinset.card := by
      have hswap : ∑ u ∈ U.toFinset, (I.filter fun j : Fin C.length => u ∈ C[j.1]).card =
          ∑ j ∈ I, (U.toFinset.filter fun u => u ∈ C[j.1]).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap]
      have h3 : ∀ j ∈ I, (U.toFinset.filter fun u => u ∈ C[j.1]).card ≤ 3 := fun j _ => by
        have ht := (dfIsTriple_iff C[j.1]).mp
          (List.all_eq_true.mp htriples_b _ (List.getElem_mem j.2))
        have hsub : (U.toFinset.filter fun u => u ∈ C[j.1]) ⊆ C[j.1].toFinset := fun u hu =>
          List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2
        exact (Finset.card_le_card hsub).trans (by rw [List.toFinset_card_of_nodup ht.2, ht.1])
      calc ∑ j ∈ I, (U.toFinset.filter fun u => u ∈ C[j.1]).card
          ≤ ∑ _ ∈ I, 3 := Finset.sum_le_sum h3
        _ = I.card * 3 := by simp
        _ ≤ q * 3 := Nat.mul_le_mul_right 3 hI_card_le
        _ = U.toFinset.card := by rw [List.toFinset_card_of_nodup hU_nd]; omega
    intro u hu
    have huU : u ∈ U.toFinset := List.mem_toFinset.mpr (List.mem_eraseDupsBy_eq.mpr hu)
    by_contra hne
    have hgt : 1 < (I.filter fun j : Fin C.length => u ∈ C[j.1]).card := by
      have := hge1 u huU; omega
    have hlt : U.toFinset.card <
        ∑ w ∈ U.toFinset, (I.filter fun j : Fin C.length => w ∈ C[j.1]).card := by
      calc U.toFinset.card = ∑ _ ∈ U.toFinset, 1 := by simp
        _ < ∑ w ∈ U.toFinset, (I.filter fun j : Fin C.length => w ∈ C[j.1]).card :=
          Finset.sum_lt_sum hge1 ⟨u, huU, hgt⟩
    omega
  set setIdxs :=
    (vertsA.filterMap fun idx =>
      let t := tags.getD idx ((9, 0), 0)
      if t.1.1 = 4 then some t.1.2 else none).eraseDupsBy fun a b => decide (a = b)
  have hsetIdxs_nd : setIdxs.Nodup := List.nodup_eraseDupsBy_eq _
  have htag4 : ∀ j < C.length, ((4, j), 0) ∈ tags := fun j hj =>
    (mem_dfTags_iff k C _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hj, rfl⟩)))))
  have hsetIdxs_mem : ∀ j : ℕ, j ∈ setIdxs ↔ ∃ h : j < C.length, (⟨j, h⟩ : Fin C.length) ∈ I := by
    intro j
    simp only [setIdxs, List.mem_eraseDupsBy_eq, List.mem_filterMap]
    constructor
    · rintro ⟨idx, hidx_p, hsome⟩
      split_ifs at hsome with h4
      injection hsome with hj_eq
      have hidx_lt : idx < tags.length := by
        by_contra hge; push Not at hge
        rw [List.getD_eq_default _ _ hge] at h4; simp at h4
      rw [List.getD_eq_getElem _ _ hidx_lt] at h4 hj_eq
      have hbt := (dfTags_kind_props k C (List.getElem_mem hidx_lt)).2.2.2.2 h4
      have hjm : j < C.length := hj_eq ▸ hbt.2
      refine ⟨hjm, (hI_iff ⟨j, hjm⟩).mpr ?_⟩
      have htag_eq : tags[idx] = ((4, j), 0) := Prod.ext (Prod.ext h4 hj_eq) hbt.1
      have hidx_eq : tags.idxOf ((4, j), 0) = idx := by
        rw [← htag_eq]; exact hnd_tags.idxOf_getElem idx hidx_lt
      simpa only [tags, hidx_eq] using hidx_p
    · rintro ⟨hj, hjI⟩
      have hmemA : tags.idxOf ((4, j), 0) ∈ vertsA := (hI_iff ⟨j, hj⟩).mp hjI
      have hlt : tags.idxOf ((4, j), 0) < tags.length :=
        List.idxOf_lt_length_of_mem (htag4 j hj)
      refine ⟨tags.idxOf ((4, j), 0), hmemA, ?_⟩
      rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]
      simp
  simp only [dfVerifyCover, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨List.all_eq_true.mp htriples_b, ?_⟩, ?_⟩
  · intro S hS
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hS
    obtain ⟨hjm, _⟩ := (hsetIdxs_mem j).mp hj
    rw [List.getD_eq_getElem _ _ hjm]
    exact List.getElem_mem hjm
  · intro u hu
    have hfilt_eq :
        ((setIdxs.map fun j => C.getD j []).filter fun S => decide (u ∈ S)).length =
          (setIdxs.filter fun j => decide (u ∈ C.getD j [])).length := by
      rw [List.filter_map, List.length_map]; rfl
    rw [hfilt_eq]
    have hcard_eq : (setIdxs.filter fun j => decide (u ∈ C.getD j [])).length =
        (I.filter fun j : Fin C.length => u ∈ C[j.1]).card := by
      rw [← List.toFinset_card_of_nodup (hsetIdxs_nd.filter _)]
      refine Finset.card_bij (fun j hj => ⟨j, ((hsetIdxs_mem j).mp
        (List.mem_filter.mp (List.mem_toFinset.mp hj)).1).1⟩) ?_ ?_ ?_
      · intro j hj
        have h1 := List.mem_filter.mp (List.mem_toFinset.mp hj)
        obtain ⟨hjm, hjI⟩ := (hsetIdxs_mem j).mp h1.1
        refine Finset.mem_filter.mpr ⟨hjI, ?_⟩
        have h2 := of_decide_eq_true h1.2
        rwa [List.getD_eq_getElem _ _ hjm] at h2
      · intro j₁ _ j₂ _ hEq; exact congrArg Fin.val hEq
      · intro j hj
        obtain ⟨hjI, huj⟩ := Finset.mem_filter.mp hj
        refine ⟨j.1, List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨(hsetIdxs_mem j.1).mpr ⟨j.2, hjI⟩,
            decide_eq_true (by rwa [List.getD_eq_getElem _ _ j.2])⟩),
          Fin.ext rfl⟩
    rw [hcard_eq]
    exact hI_exact u hu

private def dfIdxOfTag (k W : ℕ) (C : List (List ℕ)) (t : (ℕ × ℕ) × ℕ) (ht : t ∈ dfTags k C) :
    Fin (dfReduceRaw k W C).length :=
  ⟨(dfTags k C).idxOf t,
    Nat.lt_of_lt_of_eq (List.idxOf_lt_length_of_mem ht) (List.length_map _).symm⟩

private theorem dfIdxOfTag_getElem (k W : ℕ) (C : List (List ℕ)) (t : (ℕ × ℕ) × ℕ)
    (ht : t ∈ dfTags k C) :
    (dfTags k C)[(dfIdxOfTag k W C t ht).1]'(Nat.lt_of_lt_of_eq (dfIdxOfTag k W C t ht).2
      (List.length_map _)) = t :=
  List.getElem_idxOf _

private theorem dfIdxOfTag_inj {k W : ℕ} {C : List (List ℕ)} {t₁ t₂ : (ℕ × ℕ) × ℕ}
    {h₁ : t₁ ∈ dfTags k C} {h₂ : t₂ ∈ dfTags k C}
    (hEq : dfIdxOfTag k W C t₁ h₁ = dfIdxOfTag k W C t₂ h₂) : t₁ = t₂ := by
  have hval := congrArg Fin.val hEq
  rw [← dfIdxOfTag_getElem k W C t₁ h₁, ← dfIdxOfTag_getElem k W C t₂ h₂]
  congr 1

private theorem dfExtract_edge_adj {k W : ℕ} {C : List (List ℕ)}
    {parts : List (List ℕ × List (ℕ × ℕ))}
    (hbn : pbstOutputBottleneckNat (dfReduceRaw k W C) parts < W)
    (i : Fin parts.length) (x y : selectedVerts (dfReduceRaw k W C) parts[i].1)
    (hxy : (edgeListGraph (dfReduceRaw k W C) parts[i].1 parts[i].2).Adj x y) :
    dfAdjDir C ((dfTags k C)[x.1.1]'(Nat.lt_of_lt_of_eq x.1.2 (List.length_map _)))
      ((dfTags k C)[y.1.1]'(Nat.lt_of_lt_of_eq y.1.2 (List.length_map _))) = true ∨
    dfAdjDir C ((dfTags k C)[y.1.1]'(Nat.lt_of_lt_of_eq y.1.2 (List.length_map _)))
      ((dfTags k C)[x.1.1]'(Nat.lt_of_lt_of_eq x.1.2 (List.length_map _))) = true := by
  have hlt : TSP.finDist (dfReduceRaw k W C) x.1 y.1 < W :=
    lt_of_le_of_lt (graphBottleneckNat_le_iff.mp (pbstOutputBottleneckNat_le_iff.mp le_rfl i)
      x y hxy) hbn
  have hxlt : x.1.1 < (dfTags k C).length := Nat.lt_of_lt_of_eq x.1.2 (List.length_map _)
  have hylt : y.1.1 < (dfTags k C).length := Nat.lt_of_lt_of_eq y.1.2 (List.length_map _)
  have htne : (dfTags k C)[x.1.1] ≠ (dfTags k C)[y.1.1] := fun h =>
    hxy.ne (Subtype.ext (Fin.ext ((List.Nodup.getElem_inj_iff (nodup_dfTags k C)).mp h)))
  rw [TSP.finDist, dist_dfReduceRaw k W C hxlt hylt] at hlt
  exact dfEntry_lt_of_ne htne hlt

private theorem dfExtract_forced_parts {k W : ℕ} (hk : 2 ≤ k)
    {C : List (List ℕ)} (hwf : dfWellFormed C = true)
    {parts : List (List ℕ × List (ℕ × ℕ))}
    (hfeas : IsFeasibleEncodedPBST k (dfReduceRaw k W C) parts)
    (hbn : pbstOutputBottleneckNat (dfReduceRaw k W C) parts < W) :
    let m := C.length
    let q := div3Unary (dfUniverse C).length
    let D := dfReduceRaw k W C
    ∃ pa : Fin parts.length,
      dfIdxOfTag k W C ((0, 0), 0) ((mem_dfTags_iff k C _).mpr (Or.inl rfl)) ∈
        selectedVerts D parts[pa].1 ∧
      (∀ j (hj : j < m),
        dfIdxOfTag k W C ((1, j), 0)
          ((mem_dfTags_iff k C _).mpr (Or.inr (Or.inl ⟨rfl, hj, rfl⟩))) ∈
            selectedVerts D parts[pa].1) ∧
      (∀ r (hr : r < 3 * q),
        dfIdxOfTag k W C ((5, r), 0)
          ((mem_dfTags_iff k C _).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hr, rfl⟩))))))) ∈
            selectedVerts D parts[pa].1) ∧
      (∀ r (hr : r < 3 * q) d (hd : d < m),
        dfIdxOfTag k W C ((6, r), d)
          ((mem_dfTags_iff k C _).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hr, hd⟩)))))))) ∈
            selectedVerts D parts[pa].1) := by
  classical
  dsimp only
  let U := dfUniverse C
  let m := C.length
  let q := div3Unary U.length
  let B := 2 * q + 3 * q * (m + 1)
  let M := 1 + m + q + 3 * q * (m + 1)
  let tags := dfTags k C
  let D := dfReduceRaw k W C
  have hwf' := (dfWellFormed_iff C).mp hwf
  have hq_pos : 1 ≤ q := hwf'.2.2.1
  have hq_le_m : q ≤ m := hwf'.2.2.2
  have hM_ge3 : 3 ≤ M := by omega
  have hnd_tags : tags.Nodup := nodup_dfTags k C
  have hlen_tags : tags.length = k * M := length_dfTags hk C
  have hlen_D : D.length = tags.length := List.length_map _
  obtain ⟨hplen, htrees, hcards, hdisj⟩ := isFeasibleEncodedPBST_iff.mp hfeas
  have hpart_card : ∀ i : Fin parts.length,
      (selectedVerts (dfReduceRaw k W C) parts[i].1).card = M := fun i => by
    have hc := (hcards i).trans (hlen_D.trans hlen_tags)
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) (hc.trans (mul_comm k M))
  have hpart_cover : ∀ v : Fin D.length, ∃! i : Fin parts.length,
      v ∈ selectedVerts D parts[i].1 := by
    have hbi : Finset.univ.biUnion (fun i : Fin parts.length => selectedVerts D parts[i].1) =
        Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_biUnion (fun i _ j _ hij => hdisj hij)]
      simp only [hpart_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        hplen, hlen_D, hlen_tags]
    intro v
    have hv : v ∈ Finset.univ.biUnion (fun i : Fin parts.length => selectedVerts D parts[i].1) :=
      hbi ▸ Finset.mem_univ v
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
    refine ⟨i, hvi, fun j hvj => ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) hvj hvi
  have huniq_nbr_same_part : ∀ (i : Fin parts.length) (u v : Fin D.length),
      u ∈ selectedVerts D parts[i].1 →
      (∀ w : Fin D.length,
        (dfAdjDir C (tags[u.1]'(Nat.lt_of_lt_of_eq u.2 hlen_D))
          (tags[w.1]'(Nat.lt_of_lt_of_eq w.2 hlen_D)) = true ∨
         dfAdjDir C (tags[w.1]'(Nat.lt_of_lt_of_eq w.2 hlen_D))
          (tags[u.1]'(Nat.lt_of_lt_of_eq u.2 hlen_D)) = true) → w = v) →
      v ∈ selectedVerts D parts[i].1 := by
    intro i u v hu huniq
    have hc : (selectedVerts D parts[i].1).card = M := hpart_card i
    obtain ⟨w, hw, huw⟩ := Finset.exists_mem_ne (by omega : 1 <
      (selectedVerts D parts[i].1).card) u
    obtain ⟨p⟩ := (htrees i).connected ⟨u, hu⟩ ⟨w, hw⟩
    generalize hs : (⟨u, hu⟩ : selectedVerts D parts[i].1) = s at p
    generalize ht : (⟨w, hw⟩ : selectedVerts D parts[i].1) = t at p
    cases p with
    | nil => exact absurd (congrArg Subtype.val (hs.trans ht.symm)).symm huw
    | @cons _ b c hab _ =>
      have ha_eq : s.1 = u := congrArg Subtype.val hs.symm
      have hadj := dfExtract_edge_adj hbn i s b hab
      have hadj' :
          dfAdjDir C (tags[u.1]'(Nat.lt_of_lt_of_eq u.2 hlen_D))
            (tags[b.1.1]'(Nat.lt_of_lt_of_eq b.1.2 hlen_D)) = true ∨
          dfAdjDir C (tags[b.1.1]'(Nat.lt_of_lt_of_eq b.1.2 hlen_D))
            (tags[u.1]'(Nat.lt_of_lt_of_eq u.2 hlen_D)) = true := by
        simpa [ha_eq] using hadj
      exact (huniq b.1 hadj') ▸ b.2
  have htag0 : ((0, 0), 0) ∈ tags := (mem_dfTags_iff k C _).mpr (Or.inl rfl)
  have htag1 : ∀ j < m, ((1, j), 0) ∈ tags := fun j hj =>
    (mem_dfTags_iff k C _).mpr (Or.inr (Or.inl ⟨rfl, hj, rfl⟩))
  have htag2 : ((2, 0), 0) ∈ tags := (mem_dfTags_iff k C _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have htag3 : ∀ j < B, ((3, j), 0) ∈ tags := fun j hj =>
    (mem_dfTags_iff k C _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hj, rfl⟩))))
  have htag5 : ∀ r < 3 * q, ((5, r), 0) ∈ tags := fun r hr =>
    (mem_dfTags_iff k C _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hr, rfl⟩))))))
  have htag6 : ∀ r < 3 * q, ∀ d < m, ((6, r), d) ∈ tags := fun r hr d hd =>
    (mem_dfTags_iff k C _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hr, hd⟩)))))))
  have htag7 : ∀ t < k - 2, ((7, t), 0) ∈ tags := fun t ht =>
    (mem_dfTags_iff k C _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ht, rfl⟩))))))))
  have htag8 : ∀ t < k - 2, ∀ d < M - 1, ((8, t), d) ∈ tags := fun t ht d hd =>
    (mem_dfTags_iff k C _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ht, hd⟩))))))))
  have htag_eq_of_mem : ∀ x : Fin D.length,
      let t := tags[x.1]'(Nat.lt_of_lt_of_eq x.2 hlen_D)
      (t.1.1 = 0 → t = ((0, 0), 0)) ∧ (t.1.1 = 2 → t = ((2, 0), 0)) ∧
      (t.1.1 = 5 → t.2 = 0 ∧ t.1.2 < 3 * q) ∧ (t.1.1 = 7 → t.2 = 0 ∧ t.1.2 < k - 2) ∧
      (t.1.1 = 4 → t.2 = 0 ∧ t.1.2 < m) := fun x =>
    dfTags_kind_props k C (List.getElem_mem (Nat.lt_of_lt_of_eq x.2 hlen_D))
  let partOf : Fin D.length → Fin parts.length := fun v => (hpart_cover v).choose
  have hmem_partOf : ∀ v, v ∈ selectedVerts D parts[partOf v].1 := fun v =>
    (hpart_cover v).choose_spec.1
  have hmem_partOf_eq : ∀ {v : Fin D.length} {i : Fin parts.length},
      partOf v = i → v ∈ selectedVerts D parts[i].1 := by
    intro v i h; rw [← h]; exact hmem_partOf v
  have hpartOf_eq : ∀ {v : Fin D.length} {i : Fin parts.length},
      v ∈ selectedVerts D parts[i].1 → partOf v = i := fun h =>
    ((hpart_cover _).choose_spec.2 _ h).symm
  -- Step 1: every leaf lies in the same part as its hub.
  have hleaf1 : ∀ j (hj : j < m),
      partOf (dfIdxOfTag k W C ((1, j), 0) (htag1 j hj)) =
        partOf (dfIdxOfTag k W C ((0, 0), 0) htag0) := by
    intro j hj
    symm; apply hpartOf_eq
    refine huniq_nbr_same_part _ _ _ (hmem_partOf _) fun w hw => ?_
    rw [dfIdxOfTag_getElem k W C _ (htag1 j hj)] at hw
    rcases hw with h1 | h2
    · exact absurd h1 (by rw [dfAdjDir_kind_one_left]; decide)
    · have hw0 : (tags[w.1]'(Nat.lt_of_lt_of_eq w.2 hlen_D)).1.1 = 0 :=
        dfAdjDir_kind_one_right h2
      have hwt := (htag_eq_of_mem w).1 hw0
      apply Fin.ext; dsimp only [dfIdxOfTag]; rw [← hwt]
      exact (hnd_tags.idxOf_getElem w.1 (Nat.lt_of_lt_of_eq w.2 hlen_D)).symm
  have hleaf3 : ∀ j (hj : j < B),
      partOf (dfIdxOfTag k W C ((3, j), 0) (htag3 j hj)) =
        partOf (dfIdxOfTag k W C ((2, 0), 0) htag2) := by
    intro j hj
    symm; apply hpartOf_eq
    refine huniq_nbr_same_part _ _ _ (hmem_partOf _) fun w hw => ?_
    rw [dfIdxOfTag_getElem k W C _ (htag3 j hj)] at hw
    rcases hw with h1 | h2
    · exact absurd h1 (by rw [dfAdjDir_kind_three_left]; decide)
    · have hw2 : (tags[w.1]'(Nat.lt_of_lt_of_eq w.2 hlen_D)).1.1 = 2 :=
        dfAdjDir_kind_three_right h2
      have hwt := (htag_eq_of_mem w).2.1 hw2
      apply Fin.ext; dsimp only [dfIdxOfTag]; rw [← hwt]
      exact (hnd_tags.idxOf_getElem w.1 (Nat.lt_of_lt_of_eq w.2 hlen_D)).symm
  have hleaf6 : ∀ r (hr : r < 3 * q) d (hd : d < m),
      partOf (dfIdxOfTag k W C ((6, r), d) (htag6 r hr d hd)) =
        partOf (dfIdxOfTag k W C ((5, r), 0) (htag5 r hr)) := by
    intro r hr d hd
    symm; apply hpartOf_eq
    refine huniq_nbr_same_part _ _ _ (hmem_partOf _) fun w hw => ?_
    rw [dfIdxOfTag_getElem k W C _ (htag6 r hr d hd)] at hw
    rcases hw with h1 | h2
    · exact absurd h1 (by rw [dfAdjDir_of_fst_eq_six rfl]; decide)
    · have hw5 : (tags[w.1]'(Nat.lt_of_lt_of_eq w.2 hlen_D)).1.1 = 5 ∧
          (tags[w.1]'(Nat.lt_of_lt_of_eq w.2 hlen_D)).1.2 = r :=
        dfAdjDir_of_snd_eq_six rfl h2
      have hwt2 := ((htag_eq_of_mem w).2.2.1 hw5.1).1
      have hwt : tags[w.1]'(Nat.lt_of_lt_of_eq w.2 hlen_D) = ((5, r), 0) :=
        Prod.ext (Prod.ext hw5.1 hw5.2) hwt2
      apply Fin.ext; dsimp only [dfIdxOfTag]; rw [← hwt]
      exact (hnd_tags.idxOf_getElem w.1 (Nat.lt_of_lt_of_eq w.2 hlen_D)).symm
  have hleaf8 : ∀ t (ht : t < k - 2) d (hd : d < M - 1),
      partOf (dfIdxOfTag k W C ((8, t), d) (htag8 t ht d hd)) =
        partOf (dfIdxOfTag k W C ((7, t), 0) (htag7 t ht)) := by
    intro t ht d hd
    symm; apply hpartOf_eq
    refine huniq_nbr_same_part _ _ _ (hmem_partOf _) fun w hw => ?_
    rw [dfIdxOfTag_getElem k W C _ (htag8 t ht d hd)] at hw
    rcases hw with h1 | h2
    · exact absurd h1 (by rw [dfAdjDir_kind_eight_left]; decide)
    · have hw7 : (tags[w.1]'(Nat.lt_of_lt_of_eq w.2 hlen_D)).1.1 = 7 ∧
          (tags[w.1]'(Nat.lt_of_lt_of_eq w.2 hlen_D)).1.2 = t :=
        dfAdjDir_kind_eight_right h2
      have hwt2 := ((htag_eq_of_mem w).2.2.2.1 hw7.1).1
      have hwt : tags[w.1]'(Nat.lt_of_lt_of_eq w.2 hlen_D) = ((7, t), 0) :=
        Prod.ext (Prod.ext hw7.1 hw7.2) hwt2
      apply Fin.ext; dsimp only [dfIdxOfTag]; rw [← hwt]
      exact (hnd_tags.idxOf_getElem w.1 (Nat.lt_of_lt_of_eq w.2 hlen_D)).symm
  -- Step 2: every extra hub `c_t` (`t < k - 2`) fills its entire part of size `M`.
  have hextra_part : ∀ t (ht : t < k - 2),
      selectedVerts D parts[partOf (dfIdxOfTag k W C ((7, t), 0) (htag7 t ht))].1 =
        insert (dfIdxOfTag k W C ((7, t), 0) (htag7 t ht))
          ((Finset.range (M - 1)).attach.image fun d =>
            dfIdxOfTag k W C ((8, t), d.1) (htag8 t ht d.1 (Finset.mem_range.mp d.2))) := by
    intro t ht
    let i := partOf (dfIdxOfTag k W C ((7, t), 0) (htag7 t ht))
    let St : Finset (Fin D.length) :=
      insert (dfIdxOfTag k W C ((7, t), 0) (htag7 t ht))
        ((Finset.range (M - 1)).attach.image fun d =>
          dfIdxOfTag k W C ((8, t), d.1) (htag8 t ht d.1 (Finset.mem_range.mp d.2)))
    have hsub : St ⊆ selectedVerts D parts[i].1 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hmem_partOf _
      · obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx'
        exact hmem_partOf_eq (hleaf8 t ht d.1 (Finset.mem_range.mp d.2))
    have hcard_St : St.card = M := by
      have hnotmem : dfIdxOfTag k W C ((7, t), 0) (htag7 t ht) ∉
          ((Finset.range (M - 1)).attach.image fun d =>
            dfIdxOfTag k W C ((8, t), d.1) (htag8 t ht d.1 (Finset.mem_range.mp d.2))) := by
        intro hm
        obtain ⟨d, _, hEq⟩ := Finset.mem_image.mp hm
        have := dfIdxOfTag_inj hEq; simp at this
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective, Finset.card_attach,
        Finset.card_range]
      · omega
      · intro d₁ d₂ hEq
        have := dfIdxOfTag_inj hEq
        exact Subtype.ext (by injection this)
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_St, hpart_card i])).symm
  -- Step 3: `partOf a ≠ partOf b`, and neither equals any `partOf c_t`.
  let va := dfIdxOfTag k W C ((0, 0), 0) htag0
  let vb := dfIdxOfTag k W C ((2, 0), 0) htag2
  let pa := partOf va
  let pb := partOf vb
  let starA : Finset (Fin D.length) :=
    insert va ((Finset.range m).attach.image fun j =>
      dfIdxOfTag k W C ((1, j.1), 0) (htag1 j.1 (Finset.mem_range.mp j.2)))
  let starB : Finset (Fin D.length) :=
    insert vb ((Finset.range B).attach.image fun j =>
      dfIdxOfTag k W C ((3, j.1), 0) (htag3 j.1 (Finset.mem_range.mp j.2)))
  have hstarA_sub : starA ⊆ selectedVerts D parts[pa].1 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hmem_partOf va
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx'
      exact hmem_partOf_eq (hleaf1 j.1 (Finset.mem_range.mp j.2))
  have hstarB_sub : starB ⊆ selectedVerts D parts[pb].1 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hmem_partOf vb
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx'
      exact hmem_partOf_eq (hleaf3 j.1 (Finset.mem_range.mp j.2))
  have hstarA_card : starA.card = 1 + m := by
    have hn : va ∉ ((Finset.range m).attach.image fun j =>
        dfIdxOfTag k W C ((1, j.1), 0) (htag1 j.1 (Finset.mem_range.mp j.2))) := by
      intro hm; obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hm
      have := dfIdxOfTag_inj hEq; simp at this
    rw [Finset.card_insert_of_notMem hn, Finset.card_image_of_injective, Finset.card_attach,
      Finset.card_range]
    · omega
    · intro j₁ j₂ hEq; have := dfIdxOfTag_inj hEq
      exact Subtype.ext (by injection this with h1; injection h1)
  have hstarB_card : starB.card = 1 + B := by
    have hn : vb ∉ ((Finset.range B).attach.image fun j =>
        dfIdxOfTag k W C ((3, j.1), 0) (htag3 j.1 (Finset.mem_range.mp j.2))) := by
      intro hm; obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hm
      have := dfIdxOfTag_inj hEq; simp at this
    rw [Finset.card_insert_of_notMem hn, Finset.card_image_of_injective, Finset.card_attach,
      Finset.card_range]
    · omega
    · intro j₁ j₂ hEq; have := dfIdxOfTag_inj hEq
      exact Subtype.ext (by injection this with h1; injection h1)
  have hstarAB_disj : Disjoint starA starB := by
    rw [Finset.disjoint_left]; intro x h1 h2
    rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
    rcases Finset.mem_insert.mp h2 with hEq | h2'
    · have := dfIdxOfTag_inj hEq; simp at this
    · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2'
      have := dfIdxOfTag_inj hEq; simp at this
    · obtain ⟨_, _, hEq1⟩ := Finset.mem_image.mp h1'
      have := dfIdxOfTag_inj (hEq1.trans hEq); simp at this
    · obtain ⟨_, _, hEq1⟩ := Finset.mem_image.mp h1'
      obtain ⟨_, _, hEq2⟩ := Finset.mem_image.mp h2'
      have := dfIdxOfTag_inj (hEq1.trans hEq2.symm); simp at this
  have hpa_ne_pb : pa ≠ pb := by
    intro hEq
    have hstarB_sub' : starB ⊆ selectedVerts D parts[pa].1 := fun x hx =>
      hmem_partOf_eq ((hpartOf_eq (hstarB_sub hx)).trans hEq.symm)
    have hsub : starA ∪ starB ⊆ selectedVerts D parts[pa].1 :=
      Finset.union_subset hstarA_sub hstarB_sub'
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hstarAB_disj, hstarA_card, hstarB_card, hpart_card pa] at hle
    omega
  have hpa_ne_extra : ∀ t (ht : t < k - 2),
      pa ≠ partOf (dfIdxOfTag k W C ((7, t), 0) (htag7 t ht)) := by
    intro t ht hEq
    have hva : va ∈ selectedVerts D parts[partOf (dfIdxOfTag k W C ((7, t), 0) (htag7 t ht))].1 :=
      hmem_partOf_eq hEq
    rw [hextra_part t ht] at hva
    rcases Finset.mem_insert.mp hva with h1 | h2
    · have := dfIdxOfTag_inj h1; simp at this
    · obtain ⟨_, _, hEq'⟩ := Finset.mem_image.mp h2
      have := dfIdxOfTag_inj hEq'; simp at this
  have hpb_ne_extra : ∀ t (ht : t < k - 2),
      pb ≠ partOf (dfIdxOfTag k W C ((7, t), 0) (htag7 t ht)) := by
    intro t ht hEq
    have hvb : vb ∈ selectedVerts D parts[partOf (dfIdxOfTag k W C ((7, t), 0) (htag7 t ht))].1 :=
      hmem_partOf_eq hEq
    rw [hextra_part t ht] at hvb
    rcases Finset.mem_insert.mp hvb with h1 | h2
    · have := dfIdxOfTag_inj h1; simp at this
    · obtain ⟨_, _, hEq'⟩ := Finset.mem_image.mp h2
      have := dfIdxOfTag_inj hEq'; simp at this
  have hextra_inj : ∀ t₁ (h₁ : t₁ < k - 2) t₂ (h₂ : t₂ < k - 2),
      partOf (dfIdxOfTag k W C ((7, t₁), 0) (htag7 t₁ h₁)) =
        partOf (dfIdxOfTag k W C ((7, t₂), 0) (htag7 t₂ h₂)) → t₁ = t₂ := by
    intro t₁ h₁ t₂ h₂ hEq
    have hmem1 : dfIdxOfTag k W C ((7, t₁), 0) (htag7 t₁ h₁) ∈
        selectedVerts D parts[partOf (dfIdxOfTag k W C ((7, t₂), 0) (htag7 t₂ h₂))].1 :=
      hmem_partOf_eq hEq
    rw [hextra_part t₂ h₂] at hmem1
    rcases Finset.mem_insert.mp hmem1 with h | h
    · have := dfIdxOfTag_inj h; injection this with h'; injection h'
    · obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h
      have := dfIdxOfTag_inj h'; simp at this
  have hpart_cases : ∀ i : Fin parts.length,
      i = pa ∨ i = pb ∨
        ∃ t, ∃ ht : t < k - 2, i = partOf (dfIdxOfTag k W C ((7, t), 0) (htag7 t ht)) := by
    let extraParts : Finset (Fin parts.length) :=
      (Finset.range (k - 2)).attach.image fun t =>
        partOf (dfIdxOfTag k W C ((7, t.1), 0) (htag7 t.1 (Finset.mem_range.mp t.2)))
    have hcard_ex : extraParts.card = k - 2 := by
      rw [Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
      intro t₁ t₂ hEq
      exact Subtype.ext (hextra_inj t₁.1 (Finset.mem_range.mp t₁.2)
        t₂.1 (Finset.mem_range.mp t₂.2) hEq)
    have hpa_nex : pa ∉ extraParts := by
      intro hm; obtain ⟨t, _, hEq⟩ := Finset.mem_image.mp hm
      exact hpa_ne_extra t.1 (Finset.mem_range.mp t.2) hEq.symm
    have hpb_nex : pb ∉ extraParts := by
      intro hm; obtain ⟨t, _, hEq⟩ := Finset.mem_image.mp hm
      exact hpb_ne_extra t.1 (Finset.mem_range.mp t.2) hEq.symm
    have hall : insert pa (insert pb extraParts) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_insert_of_notMem (by simp [hpa_ne_pb, hpa_nex]),
        Finset.card_insert_of_notMem hpb_nex, hcard_ex, Fintype.card_fin, hplen]
      omega
    intro i
    have hi := hall ▸ Finset.mem_univ i
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact Or.inl rfl
    · rcases Finset.mem_insert.mp hi' with rfl | hi''
      · exact Or.inr (Or.inl rfl)
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hi''
        exact Or.inr (Or.inr ⟨t.1, Finset.mem_range.mp t.2, rfl⟩)
  -- Step 4: every element star `X_r` (`r < 3q`) lies in `pa`.
  have helem_in_pa : ∀ r (hr : r < 3 * q),
      partOf (dfIdxOfTag k W C ((5, r), 0) (htag5 r hr)) = pa := by
    intro r hr
    let vr := dfIdxOfTag k W C ((5, r), 0) (htag5 r hr)
    rcases hpart_cases (partOf vr) with hpa | hpb | ⟨t, ht, hpt⟩
    · exact hpa
    · exfalso
      let starR : Finset (Fin D.length) :=
        insert vr ((Finset.range m).attach.image fun d =>
          dfIdxOfTag k W C ((6, r), d.1) (htag6 r hr d.1 (Finset.mem_range.mp d.2)))
      have hsubR : starR ⊆ selectedVerts D parts[pb].1 := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hmem_partOf_eq hpb
        · obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx'
          exact hmem_partOf_eq ((hleaf6 r hr d.1 (Finset.mem_range.mp d.2)).trans hpb)
      have hcardR : starR.card = m + 1 := by
        have hn : vr ∉ ((Finset.range m).attach.image fun d =>
            dfIdxOfTag k W C ((6, r), d.1) (htag6 r hr d.1 (Finset.mem_range.mp d.2))) := by
          intro hm; obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hm
          have := dfIdxOfTag_inj hEq; simp at this
        rw [Finset.card_insert_of_notMem hn, Finset.card_image_of_injective, Finset.card_attach,
          Finset.card_range]
        intro d₁ d₂ hEq; have := dfIdxOfTag_inj hEq
        exact Subtype.ext (by injection this)
      have hdisj : Disjoint starB starR := by
        rw [Finset.disjoint_left]; intro x h1 h2
        rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
        rcases Finset.mem_insert.mp h2 with hEq | h2'
        · have := dfIdxOfTag_inj hEq; simp at this
        · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2'
          have := dfIdxOfTag_inj hEq; simp at this
        · obtain ⟨_, _, hEq1⟩ := Finset.mem_image.mp h1'
          have := dfIdxOfTag_inj (hEq1.trans hEq); simp at this
        · obtain ⟨_, _, hEq1⟩ := Finset.mem_image.mp h1'
          obtain ⟨_, _, hEq2⟩ := Finset.mem_image.mp h2'
          have := dfIdxOfTag_inj (hEq1.trans hEq2.symm); simp at this
      have hle := Finset.card_le_card (Finset.union_subset hstarB_sub hsubR)
      rw [Finset.card_union_of_disjoint hdisj, hstarB_card, hcardR, hpart_card pb] at hle
      omega
    · exfalso
      have hmem : vr ∈ selectedVerts D
          parts[partOf (dfIdxOfTag k W C ((7, t), 0) (htag7 t ht))].1 :=
        hmem_partOf_eq hpt
      rw [hextra_part t ht] at hmem
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · have := dfIdxOfTag_inj h1; simp at this
      · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2
        have := dfIdxOfTag_inj hEq; simp at this
  exact ⟨pa, hmem_partOf va,
    fun j hj => hmem_partOf_eq (hleaf1 j hj),
    fun r hr => hmem_partOf_eq (helem_in_pa r hr),
    fun r hr d hd => hmem_partOf_eq ((hleaf6 r hr d hd).trans (helem_in_pa r hr))⟩

/-- Reverse direction (Dyer & Frieze 1985 soundness): if `dfWellFormed C = true`, `k ≥ 2`,
`W ≥ 2`, and `parts` is a feasible $k$-PBST on `dfReduceRaw k W C` with bottleneck `< W`, then
`dfVerifyCover C (dfExtractCover k C parts) = true` (and hence `C ∈ ThreeExactCover`). -/
theorem dfVerifyCover_extract_of_bottleneck_lt {k W : ℕ} (hk : 2 ≤ k) (_hW : 2 ≤ W)
    {C : List (List ℕ)} (hwf : dfWellFormed C = true)
    {parts : List (List ℕ × List (ℕ × ℕ))}
    (hfeas : IsFeasibleEncodedPBST k (dfReduceRaw k W C) parts)
    (hbn : pbstOutputBottleneckNat (dfReduceRaw k W C) parts < W) :
    dfVerifyCover C (dfExtractCover k C parts) = true := by
  classical
  let U := dfUniverse C
  let m := C.length
  let q := div3Unary U.length
  let M := 1 + m + q + 3 * q * (m + 1)
  let tags := dfTags k C
  let D := dfReduceRaw k W C
  have hnd_tags : tags.Nodup := nodup_dfTags k C
  have hlen_tags : tags.length = k * M := length_dfTags hk C
  have hlen_D : D.length = tags.length := List.length_map _
  obtain ⟨_, htrees, hcards, hdisj⟩ := isFeasibleEncodedPBST_iff.mp hfeas
  have hpart_card : ∀ i : Fin parts.length,
      (selectedVerts (dfReduceRaw k W C) parts[i].1).card = M := fun i => by
    have hc := (hcards i).trans (hlen_D.trans hlen_tags)
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) (hc.trans (mul_comm k M))
  have htag0 : ((0, 0), 0) ∈ tags := (mem_dfTags_iff k C _).mpr (Or.inl rfl)
  have htag1 : ∀ j < m, ((1, j), 0) ∈ tags := fun j hj =>
    (mem_dfTags_iff k C _).mpr (Or.inr (Or.inl ⟨rfl, hj, rfl⟩))
  have htag4 : ∀ j < m, ((4, j), 0) ∈ tags := fun j hj =>
    (mem_dfTags_iff k C _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hj, rfl⟩)))))
  have htag5 : ∀ r < 3 * q, ((5, r), 0) ∈ tags := fun r hr =>
    (mem_dfTags_iff k C _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hr, rfl⟩))))))
  have htag6 : ∀ r < 3 * q, ∀ d < m, ((6, r), d) ∈ tags := fun r hr d hd =>
    (mem_dfTags_iff k C _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hr, hd⟩)))))))
  obtain ⟨pa, hva_pa, ha1_pa, h5_pa, h6_pa⟩ := dfExtract_forced_parts hk hwf hfeas hbn
  let va := dfIdxOfTag k W C ((0, 0), 0) htag0
  let starA : Finset (Fin D.length) :=
    insert va ((Finset.range m).attach.image fun j =>
      dfIdxOfTag k W C ((1, j.1), 0) (htag1 j.1 (Finset.mem_range.mp j.2)))
  have hstarA_sub : starA ⊆ selectedVerts D parts[pa].1 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hva_pa
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx'
      exact ha1_pa j.1 (Finset.mem_range.mp j.2)
  have hstarA_card : starA.card = 1 + m := by
    have hn : va ∉ ((Finset.range m).attach.image fun j =>
        dfIdxOfTag k W C ((1, j.1), 0) (htag1 j.1 (Finset.mem_range.mp j.2))) := by
      intro hm; obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hm
      have := dfIdxOfTag_inj hEq; simp at this
    rw [Finset.card_insert_of_notMem hn, Finset.card_image_of_injective, Finset.card_attach,
      Finset.card_range]
    · omega
    · intro j₁ j₂ hEq; have := dfIdxOfTag_inj hEq
      exact Subtype.ext (by injection this with h1; injection h1)
  -- Step 5: count the set vertices `I ⊆ Fin m` lying in `pa`: `|I| ≤ q`.
  let I : Finset (Fin m) := Finset.univ.filter fun j : Fin m =>
    dfIdxOfTag k W C ((4, j.1), 0) (htag4 j.1 j.2) ∈ selectedVerts D parts[pa].1
  have hI_card_le : I.card ≤ q := by
    let elems : Finset (Fin D.length) :=
      ((Finset.range (3 * q)).attach.image fun r =>
        dfIdxOfTag k W C ((5, r.1), 0) (htag5 r.1 (Finset.mem_range.mp r.2))) ∪
      (((Finset.range (3 * q) ×ˢ Finset.range m)).attach.image fun p =>
        dfIdxOfTag k W C ((6, p.1.1), p.1.2)
          (htag6 p.1.1 (Finset.mem_range.mp (Finset.mem_product.mp p.2).1)
            p.1.2 (Finset.mem_range.mp (Finset.mem_product.mp p.2).2)))
    let setsA : Finset (Fin D.length) :=
      I.image fun j => dfIdxOfTag k W C ((4, j.1), 0) (htag4 j.1 j.2)
    have hsub_all : starA ∪ elems ∪ setsA ⊆ selectedVerts D parts[pa].1 := by
      refine Finset.union_subset (Finset.union_subset hstarA_sub ?_) ?_
      · refine Finset.union_subset ?_ ?_
        · intro x hx; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
          exact h5_pa r.1 (Finset.mem_range.mp r.2)
        · intro x hx; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
          have hr := Finset.mem_range.mp (Finset.mem_product.mp p.2).1
          have hd := Finset.mem_range.mp (Finset.mem_product.mp p.2).2
          exact h6_pa p.1.1 hr p.1.2 hd
      · intro x hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hj).2
    have hcard_elems : elems.card = 3 * q * (m + 1) := by
      have hdisj_e : Disjoint
          ((Finset.range (3 * q)).attach.image fun r =>
            dfIdxOfTag k W C ((5, r.1), 0) (htag5 r.1 (Finset.mem_range.mp r.2)))
          (((Finset.range (3 * q) ×ˢ Finset.range m)).attach.image fun p =>
            dfIdxOfTag k W C ((6, p.1.1), p.1.2)
              (htag6 p.1.1 (Finset.mem_range.mp (Finset.mem_product.mp p.2).1)
                p.1.2 (Finset.mem_range.mp (Finset.mem_product.mp p.2).2))) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        obtain ⟨_, _, hEq1⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, hEq2⟩ := Finset.mem_image.mp h2
        have := dfIdxOfTag_inj (hEq1.trans hEq2.symm); simp at this
      rw [Finset.card_union_of_disjoint hdisj_e, Finset.card_image_of_injective,
        Finset.card_image_of_injective, Finset.card_attach, Finset.card_attach, Finset.card_product,
        Finset.card_range, Finset.card_range]
      · ring
      · intro p₁ p₂ hEq; have := dfIdxOfTag_inj hEq
        injection this with h1 h2; injection h1 with _ h3
        exact Subtype.ext (Prod.ext h3 h2)
      · intro r₁ r₂ hEq; have := dfIdxOfTag_inj hEq
        injection this with h1 _; injection h1 with _ h3
        exact Subtype.ext h3
    have hcard_sets : setsA.card = I.card := by
      rw [Finset.card_image_of_injective]
      intro j₁ j₂ hEq; have := dfIdxOfTag_inj hEq
      injection this with h1 _; injection h1 with _ h3
      exact Fin.ext h3
    have hd1 : Disjoint starA elems := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
      rcases Finset.mem_union.mp h2 with h2' | h2''
      · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2'
        have := dfIdxOfTag_inj hEq; simp at this
      · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2''
        have := dfIdxOfTag_inj hEq; simp at this
      · obtain ⟨_, _, hEq1⟩ := Finset.mem_image.mp h1'
        obtain ⟨_, _, hEq2⟩ := Finset.mem_image.mp h2'
        have := dfIdxOfTag_inj (hEq1.trans hEq2.symm); simp at this
      · obtain ⟨_, _, hEq1⟩ := Finset.mem_image.mp h1'
        obtain ⟨_, _, hEq2⟩ := Finset.mem_image.mp h2''
        have := dfIdxOfTag_inj (hEq1.trans hEq2.symm); simp at this
    have hd2 : Disjoint (starA ∪ elems) setsA := by
      rw [Finset.disjoint_left]; intro x h1 h2
      obtain ⟨_, _, hEq2⟩ := Finset.mem_image.mp h2
      rcases Finset.mem_union.mp h1 with h1a | h1e
      · rcases Finset.mem_insert.mp h1a with rfl | h1'
        · have := dfIdxOfTag_inj hEq2; simp at this
        · obtain ⟨_, _, hEq1⟩ := Finset.mem_image.mp h1'
          have := dfIdxOfTag_inj (hEq1.trans hEq2.symm); simp at this
      · rcases Finset.mem_union.mp h1e with h1' | h1''
        · obtain ⟨_, _, hEq1⟩ := Finset.mem_image.mp h1'
          have := dfIdxOfTag_inj (hEq1.trans hEq2.symm); simp at this
        · obtain ⟨_, _, hEq1⟩ := Finset.mem_image.mp h1''
          have := dfIdxOfTag_inj (hEq1.trans hEq2.symm); simp at this
    have hle := Finset.card_le_card hsub_all
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hstarA_card,
      hcard_elems, hcard_sets, hpart_card pa] at hle
    omega
  -- Step 6: every element `x_r` (`r < 3q`) connects to `va` in `pa`, hence meets some `j ∈ I`.
  have hI_covers : ∀ r (hr : r < 3 * q), ∃ j ∈ I, U.getD r 0 ∈ C.getD j.1 [] := by
    intro r hr
    let vr := dfIdxOfTag k W C ((5, r), 0) (htag5 r hr)
    have hvr_pa : vr ∈ selectedVerts D parts[pa].1 := h5_pa r hr
    obtain ⟨p, hp_path⟩ := (htrees pa).connected.exists_isPath ⟨vr, hvr_pa⟩ ⟨va, hva_pa⟩
    generalize hs : (⟨vr, hvr_pa⟩ : selectedVerts D parts[pa].1) = s at p hp_path
    generalize ht : (⟨va, hva_pa⟩ : selectedVerts D parts[pa].1) = t at p hp_path
    cases p with
    | nil =>
      have hEq : vr = va := congrArg Subtype.val (hs.trans ht.symm)
      exact absurd (dfIdxOfTag_inj hEq) (by simp)
    | @cons _ b c hab q' =>
      have ha_eq : s.1 = vr := congrArg Subtype.val hs.symm
      have hadj0 := dfExtract_edge_adj hbn pa s b hab
      have hblt : b.1.1 < tags.length := Nat.lt_of_lt_of_eq b.1.2 hlen_D
      have hs_tag :
          (dfTags k C)[s.1.1]'(Nat.lt_of_lt_of_eq s.1.2 (List.length_map _)) = ((5, r), 0) := by
        have h1 : s.1.1 = vr.1 := congrArg Fin.val ha_eq
        simpa only [h1] using dfIdxOfTag_getElem k W C ((5, r), 0) (htag5 r hr)
      have hadj :
          dfAdjDir C ((5, r), 0) (tags[b.1.1]'hblt) = true ∨
          dfAdjDir C (tags[b.1.1]'hblt) ((5, r), 0) = true := by
        simpa only [hs_tag] using hadj0
      have hb_not_leaf : (tags[b.1.1]'hblt).1.1 ≠ 6 := by
        intro hb6
        cases q' with
        | nil =>
          have h1 : t.1.1 = va.1 := congrArg (fun x => x.1.1) ht.symm
          have htb : tags[t.1.1]'(Nat.lt_of_lt_of_eq t.1.2 hlen_D) = ((0, 0), 0) := by
            simpa only [h1] using dfIdxOfTag_getElem k W C ((0, 0), 0) htag0
          rw [htb] at hb6; simp at hb6
        | @cons _ c' d hbc q'' =>
          have hadj2 := dfExtract_edge_adj hbn pa b c' hbc
          have hclt : c'.1.1 < tags.length := Nat.lt_of_lt_of_eq c'.1.2 hlen_D
          have hb_ne_c' : c' ≠ s := by
            have hnd := hp_path.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
            intro hEq; exact hnd.1 (Or.inr (hEq ▸ SimpleGraph.Walk.start_mem_support q''))
          have hb6' : ((dfTags k C)[b.1.1]'hblt).1.1 = 6 := hb6
          have hbr : (tags[b.1.1]'hblt).1.2 = r := by
            rcases hadj with h1 | h2
            · exact (dfAdjDir_of_snd_eq_six hb6' h1).2.symm
            · exact absurd h2 (by rw [dfAdjDir_of_fst_eq_six hb6']; decide)
          rcases hadj2 with h1 | h2
          · exact absurd h1 (by rw [dfAdjDir_of_fst_eq_six hb6']; decide)
          · have hc5 : (tags[c'.1.1]'hclt).1.1 = 5 ∧ (tags[c'.1.1]'hclt).1.2 = r := by
              have hpair := dfAdjDir_of_snd_eq_six hb6' h2
              exact ⟨hpair.1, hpair.2.trans hbr⟩
            have hc2 := ((dfTags_kind_props k C (List.getElem_mem hclt)).2.2.1 hc5.1).1
            have hct : tags[c'.1.1]'hclt = ((5, r), 0) := Prod.ext (Prod.ext hc5.1 hc5.2) hc2
            have hc_eq_vr : c'.1 = vr := by
              apply Fin.ext; dsimp only [vr, dfIdxOfTag]; rw [← hct]
              exact (hnd_tags.idxOf_getElem c'.1.1 hclt).symm
            exact hb_ne_c' (Subtype.ext (hc_eq_vr.trans ha_eq.symm))
      rcases hadj with h1 | h2
      · rcases dfAdjDir_kind_five_left h1 with ⟨hb6, _⟩ | ⟨hb4, hmem_u⟩
        · exact absurd hb6 hb_not_leaf
        · have hbt := (dfTags_kind_props k C (List.getElem_mem hblt)).2.2.2.2 hb4
          let j : Fin m := ⟨(tags[b.1.1]'hblt).1.2, hbt.2⟩
          have hb_eq : b.1 = dfIdxOfTag k W C ((4, j.1), 0) (htag4 j.1 j.2) := by
            have htag_b : tags[b.1.1]'hblt = ((4, j.1), 0) := Prod.ext (Prod.ext hb4 rfl) hbt.1
            apply Fin.ext; dsimp only [dfIdxOfTag]; rw [← htag_b]
            exact (hnd_tags.idxOf_getElem b.1.1 hblt).symm
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hb_eq ▸ b.2⟩, hmem_u⟩
      · exact absurd h2 (by rw [dfAdjDir_kind_five_right]; decide)
  -- Step 7: connect `dfExtractCover k C parts` directly to `I`.
  have hva_zero : va.1 = 0 := idxOf_zero_dfTags k C
  have hfind_pa : (parts.find? fun p => decide (0 ∈ p.1)).getD ([], []) = parts[pa] := by
    have h0_mem : 0 ∈ parts[pa].1 := hva_zero ▸ mem_selectedVerts.mp hva_pa
    have hsome : ∃ q0, parts.find? (fun p => decide (0 ∈ p.1)) = some q0 := by
      cases hf : parts.find? (fun p => decide (0 ∈ p.1)) with
      | none =>
        exfalso
        have hall := List.find?_eq_none.mp hf parts[pa] (List.getElem_mem pa.2)
        simp only [decide_eq_true_eq] at hall
        exact hall h0_mem
      | some q0 => exact ⟨q0, rfl⟩
    obtain ⟨q0, hq0⟩ := hsome
    rw [hq0, Option.getD_some]
    have hq_mem : q0 ∈ parts := List.mem_of_find?_eq_some hq0
    have hq_0 : 0 ∈ q0.1 :=
      of_decide_eq_true
        (List.find?_some (p := fun x : List ℕ × List (ℕ × ℕ) => decide (0 ∈ x.1)) hq0)
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hq_mem
    have hidx_eq : (⟨idx, hidx⟩ : Fin parts.length) = pa := by
      by_contra hne
      have hva_in : va ∈ selectedVerts D parts[idx].1 :=
        mem_selectedVerts.mpr (by rw [hva_zero]; exact hq_0)
      exact Finset.disjoint_left.mp (hdisj hne) hva_in hva_pa
    exact congrArg (fun i : Fin parts.length => parts[i]) hidx_eq
  have hI_iff : ∀ j : Fin m, j ∈ I ↔ (dfTags k C).idxOf ((4, j.1), 0) ∈ parts[pa].1 := by
    intro j
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, mem_selectedVerts]
    rfl
  dsimp only [dfExtractCover]
  rw [hfind_pa]
  exact dfVerifyCover_of_exact_index_set (k := k) hwf hI_card_le hI_covers hI_iff

/-- Soundness of `dfVerifyCover`: if `dfVerifyCover C sel = true`, then `C ∈ ThreeExactCover`. -/
theorem mem_ThreeExactCover_of_dfVerifyCover {C sel : List (List ℕ)}
    (h : dfVerifyCover C sel = true) : C ∈ ThreeExactCover := by
  simp only [dfVerifyCover, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨htriples, hsub⟩, hexact⟩ := h
  refine ⟨fun S hS => (dfIsTriple_iff S).mp (htriples S hS), sel.toFinset,
    fun S hS => hsub S (List.mem_toFinset.mp hS), fun u hu => ?_⟩
  have hlen1 := hexact u hu
  have hnd_filt : (sel.filter fun S => decide (u ∈ S)).Nodup := by
    cases hfl : sel.filter fun S => decide (u ∈ S) with
    | nil => simp [hfl] at hlen1
    | cons a t =>
      cases t with
      | nil => exact List.nodup_singleton a
      | cons _ _ => simp [hfl] at hlen1
  have hEq : sel.toFinset.filter (u ∈ ·) = (sel.filter fun S => decide (u ∈ S)).toFinset := by
    ext S; simp
  rw [hEq, List.toFinset_card_of_nodup hnd_filt, hlen1]

/-- Exact YES-instance equivalence for `dfReduce k W C` (`k ≥ 2`, `W ≥ 2`). -/
theorem mem_ThreeExactCover_iff_dfReduce {k W : ℕ} (hk : 2 ≤ k) (hW : 2 ≤ W)
    (C : List (List ℕ)) :
    C ∈ ThreeExactCover ↔
      ∃ parts, IsFeasibleEncodedPBST k (dfReduce k W C) parts ∧
        pbstOutputBottleneckNat (dfReduce k W C) parts ≤ 1 := by
  by_cases hemp : C.isEmpty = true
  · have hC : C = [] := List.isEmpty_iff.mp hemp
    subst hC
    rw [dfReduce_nil]
    refine ⟨fun _ => exists_feasible_dfYesInstance (by omega) W, fun _ => ?_⟩
    exact ⟨fun _ h => by simp at h, ∅, fun _ h => by simp at h, fun _ h => by simp at h⟩
  · have hne : C ≠ [] := fun h => hemp (by simp [h])
    by_cases hwf : dfWellFormed C = true
    · have hEq : dfReduce k W C = dfReduceRaw k W C :=
        dfReduce_of_wellFormed (Bool.eq_false_iff.mpr hemp) hwf
      rw [hEq]
      refine ⟨exists_feasible_dfReduceRaw_of_mem hk hwf, ?_⟩
      rintro ⟨parts, hfeas, hbn⟩
      exact mem_ThreeExactCover_of_dfVerifyCover
        (dfVerifyCover_extract_of_bottleneck_lt hk hW hwf hfeas (by omega))
    · have hEq : dfReduce k W C = dfNoInstance k W :=
        dfReduce_of_not_wellFormed (Bool.eq_false_iff.mpr hemp) (Bool.eq_false_iff.mpr hwf)
      rw [hEq]
      constructor
      · intro hmem
        exfalso
        obtain ⟨htriples, Dcov, hDsub, hDexact⟩ := hmem
        have ht_b : C.all dfIsTriple = true :=
          List.all_eq_true.mpr fun S hS => (dfIsTriple_iff S).mpr (htriples S hS)
        set U := dfUniverse C
        have hsum : ∑ S ∈ Dcov, S.toFinset.card = U.toFinset.card := by
          have hbi : Dcov.biUnion List.toFinset = U.toFinset := by
            ext u
            simp only [Finset.mem_biUnion, List.mem_toFinset, U, mem_dfUniverse]
            constructor
            · rintro ⟨S, hSD, huS⟩; exact List.mem_flatten.mpr ⟨S, hDsub S hSD, huS⟩
            · intro hu
              obtain ⟨S, hS⟩ := Finset.card_eq_one.mp (hDexact u hu)
              have hS' : S ∈ Dcov.filter (u ∈ ·) := hS ▸ Finset.mem_singleton_self S
              exact ⟨S, (Finset.mem_filter.mp hS').1, (Finset.mem_filter.mp hS').2⟩
          rw [← hbi, Finset.card_biUnion]
          intro S₁ h1 S₂ h2 hne'
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro u hu1 hu2
          rw [List.mem_toFinset] at hu1 hu2
          have hc := Finset.card_le_one.mp
            (hDexact u (List.mem_flatten.mpr ⟨S₁, hDsub S₁ h1, hu1⟩)).le S₁
            (Finset.mem_filter.mpr ⟨h1, hu1⟩) S₂ (Finset.mem_filter.mpr ⟨h2, hu2⟩)
          exact hne' hc
        have h3 : 3 * Dcov.card = U.length := by
          have h3' : ∑ S ∈ Dcov, S.toFinset.card = 3 * Dcov.card := by
            rw [Finset.sum_congr rfl (fun S hS => by
              have ht := htriples S (hDsub S hS)
              rw [List.toFinset_card_of_nodup ht.2, ht.1]), Finset.sum_const, smul_eq_mul, mul_comm]
          have hU_nd : U.Nodup := List.nodup_eraseDupsBy_eq _
          rw [h3', List.toFinset_card_of_nodup hU_nd] at hsum
          exact hsum
        have hq_eq : div3Unary U.length = Dcov.card := by rw [← h3, div3Unary_three_mul]
        have hU_pos : 0 < U.length := by
          obtain ⟨S, t, rfl⟩ := List.exists_cons_of_ne_nil hne
          have hS3 := (htriples S List.mem_cons_self).1
          have hSne : S ≠ [] := by intro h; rw [h] at hS3; simp at hS3
          obtain ⟨u, _, huS⟩ := List.exists_cons_of_ne_nil hSne
          have hu_in : u ∈ U := List.mem_eraseDupsBy_eq.mpr
            (List.mem_flatten.mpr ⟨S, List.mem_cons_self, by rw [huS]; simp⟩)
          exact List.length_pos_of_mem hu_in
        have hD_le : Dcov.card ≤ C.length := by
          have hsub : Dcov ⊆ C.toFinset := fun S hS => List.mem_toFinset.mpr (hDsub S hS)
          exact (Finset.card_le_card hsub).trans (List.toFinset_card_le C)
        have hwf_true : dfWellFormed C = true := by
          have hq_eq' : div3Unary (dfUniverse C).length = Dcov.card := hq_eq
          exact (dfWellFormed_iff C).mpr ⟨ht_b, by rw [hq_eq', h3], by omega, by omega⟩
        exact hwf hwf_true
      · rintro ⟨parts, hfeas, hbn⟩
        have hge := dfNoInstance_not_bottleneck_lt hk hW hfeas
        omega

/-! ### Polynomial-time computability of the Dyer–Frieze reduction and decider -/

private theorem computableInPolyTime_div3Unary :
    ComputableInPolyTime div3Unary encUnary encUnary := by
  have hfilt : ComputableInPolyTime
      (fun n : ℕ => (List.range (n + 1)).filter fun i => decide (3 * i = n))
      encUnary (encList encUnary) :=
    filterWithInput (range.comp (unary_add.comp ((id' (encIn := encUnary)).prod (const 1))))
      (decide_eq' (unary_mul.comp ((const 3).prod (snd _ _))) (fst _ _))
  exact (headD 0).comp hfilt

private theorem computableInPolyTime_dfUniverse :
    ComputableInPolyTime dfUniverse encNatSetList (encList encNat) := by
  have hC : ComputableInPolyTime (fun C : List (List ℕ) => C)
      encNatSetList (encList (encList encNat)) := id'
  have hflat : ComputableInPolyTime (fun C : List (List ℕ) => C.flatten)
      encNatSetList (encList encNat) :=
    (flatten encNat).comp hC
  exact eraseDupsByWithInput hflat (decide_eq' ((snd _ _).comp (fst _ _)) (snd _ _))

private theorem computableInPolyTime_dfIsTriple :
    ComputableInPolyTime dfIsTriple (encList encNat) encBool := by
  have hlen : ComputableInPolyTime (fun S : List ℕ => S.length) (encList encNat) encUnary :=
    length encNat
  have hg0 : ComputableInPolyTime (fun S : List ℕ => S.getD 0 0) (encList encNat) encNat :=
    listGetDWithInput (id' (encIn := encList encNat)) (const 0) 0
  have hg1 : ComputableInPolyTime (fun S : List ℕ => S.getD 1 0) (encList encNat) encNat :=
    listGetDWithInput (id' (encIn := encList encNat)) (const 1) 0
  have hg2 : ComputableInPolyTime (fun S : List ℕ => S.getD 2 0) (encList encNat) encNat :=
    listGetDWithInput (id' (encIn := encList encNat)) (const 2) 0
  exact bool_and' (bool_and' (bool_and' (decide_eq' hlen (const 3))
    (decide_not (decide_eq' hg0 hg1))) (decide_not (decide_eq' hg0 hg2)))
    (decide_not (decide_eq' hg1 hg2))

private theorem computableInPolyTime_dfWellFormed :
    ComputableInPolyTime dfWellFormed encNatSetList encBool := by
  have hC : ComputableInPolyTime (fun C : List (List ℕ) => C)
      encNatSetList (encList (encList encNat)) := id'
  have hall : ComputableInPolyTime (fun C : List (List ℕ) => C.all dfIsTriple)
      encNatSetList encBool :=
    allWithInput hC (computableInPolyTime_dfIsTriple.comp (snd _ _))
  have huLen : ComputableInPolyTime (fun C : List (List ℕ) => (dfUniverse C).length)
      encNatSetList encUnary :=
    (length encNat).comp computableInPolyTime_dfUniverse
  have hq : ComputableInPolyTime (fun C : List (List ℕ) => div3Unary (dfUniverse C).length)
      encNatSetList encUnary :=
    computableInPolyTime_div3Unary.comp huLen
  have hm : ComputableInPolyTime (fun C : List (List ℕ) => C.length) encNatSetList encUnary :=
    (length (encList encNat)).comp hC
  exact bool_and' (bool_and' (bool_and' hall
    (decide_eq' (unary_mul.comp ((const 3).prod hq)) huLen)) (unary_le' (const 1) hq))
    (unary_le' hq hm)

private abbrev encDFTag : ((ℕ × ℕ) × ℕ) ↪ List Bool :=
  encPair (encPair encUnary encUnary) encUnary

private theorem computableInPolyTime_dfTags (k : ℕ) :
    ComputableInPolyTime (dfTags k) encNatSetList (encList encDFTag) := by
  have hC : ComputableInPolyTime (fun C : List (List ℕ) => C)
      encNatSetList (encList (encList encNat)) := id'
  have hm : ComputableInPolyTime (fun C : List (List ℕ) => C.length) encNatSetList encUnary :=
    (length (encList encNat)).comp hC
  have hq : ComputableInPolyTime (fun C : List (List ℕ) => div3Unary (dfUniverse C).length)
      encNatSetList encUnary :=
    computableInPolyTime_div3Unary.comp ((length encNat).comp computableInPolyTime_dfUniverse)
  have h3q : ComputableInPolyTime (fun C : List (List ℕ) => 3 * div3Unary (dfUniverse C).length)
      encNatSetList encUnary :=
    unary_mul.comp ((const 3).prod hq)
  have h3qm1 : ComputableInPolyTime
      (fun C : List (List ℕ) => 3 * div3Unary (dfUniverse C).length * (C.length + 1))
      encNatSetList encUnary :=
    unary_mul.comp (h3q.prod (unary_add.comp (hm.prod (const 1))))
  have hB : ComputableInPolyTime
      (fun C : List (List ℕ) =>
        2 * div3Unary (dfUniverse C).length +
          3 * div3Unary (dfUniverse C).length * (C.length + 1))
      encNatSetList encUnary :=
    unary_add.comp ((unary_mul.comp ((const 2).prod hq)).prod h3qm1)
  have hM : ComputableInPolyTime
      (fun C : List (List ℕ) =>
        1 + C.length + div3Unary (dfUniverse C).length +
          3 * div3Unary (dfUniverse C).length * (C.length + 1))
      encNatSetList encUnary :=
    unary_add.comp ((unary_add.comp ((unary_add.comp ((const 1).prod hm)).prod hq)).prod h3qm1)
  have hM1 : ComputableInPolyTime
      (fun C : List (List ℕ) =>
        (1 + C.length + div3Unary (dfUniverse C).length +
          3 * div3Unary (dfUniverse C).length * (C.length + 1)) - 1)
      encNatSetList encUnary :=
    unary_sub.comp (hM.prod (const 1))
  have hb1 : ComputableInPolyTime
      (fun C : List (List ℕ) => (List.range C.length).map fun i => ((1, i), 0))
      encNatSetList (encList encDFTag) :=
    mapWithInput (range.comp hm) (((const 1).prod (snd _ _)).prod (const 0))
  have hb3 : ComputableInPolyTime
      (fun C : List (List ℕ) =>
        (List.range (2 * div3Unary (dfUniverse C).length +
          3 * div3Unary (dfUniverse C).length * (C.length + 1))).map fun i => ((3, i), 0))
      encNatSetList (encList encDFTag) :=
    mapWithInput (range.comp hB) (((const 3).prod (snd _ _)).prod (const 0))
  have hb4 : ComputableInPolyTime
      (fun C : List (List ℕ) => (List.range C.length).map fun j => ((4, j), 0))
      encNatSetList (encList encDFTag) :=
    mapWithInput (range.comp hm) (((const 4).prod (snd _ _)).prod (const 0))
  have hb5 : ComputableInPolyTime
      (fun C : List (List ℕ) =>
        (List.range (3 * div3Unary (dfUniverse C).length)).map fun r => ((5, r), 0))
      encNatSetList (encList encDFTag) :=
    mapWithInput (range.comp h3q) (((const 5).prod (snd _ _)).prod (const 0))
  have hb6 : ComputableInPolyTime
      (fun C : List (List ℕ) =>
        (List.range (3 * div3Unary (dfUniverse C).length)).flatMap fun r =>
          (List.range C.length).map fun d => ((6, r), d))
      encNatSetList (encList encDFTag) :=
    flatMapWithInput (range.comp h3q)
      (mapWithInput (range.comp (hm.comp (fst _ _)))
        (((const 6).prod ((snd _ _).comp (fst _ _))).prod (snd _ _)))
  have hb7 : ComputableInPolyTime
      (fun _ : List (List ℕ) => (List.range (k - 2)).map fun t => ((7, t), 0))
      encNatSetList (encList encDFTag) :=
    const _
  have hb8 : ComputableInPolyTime
      (fun C : List (List ℕ) =>
        (List.range (k - 2)).flatMap fun t =>
          (List.range ((1 + C.length + div3Unary (dfUniverse C).length +
            3 * div3Unary (dfUniverse C).length * (C.length + 1)) - 1)).map fun d => ((8, t), d))
      encNatSetList (encList encDFTag) :=
    flatMapWithInput (const (List.range (k - 2)))
      (mapWithInput (range.comp (hM1.comp (fst _ _)))
        (((const 8).prod ((snd _ _).comp (fst _ _))).prod (snd _ _)))
  exact listAppend' (listAppend' (listAppend' (listAppend' (listAppend' (listAppend'
    (listAppend' (listAppend' (const [((0, 0), 0)]) hb1) (const [((2, 0), 0)])) hb3) hb4) hb5)
    hb6) hb7) hb8

private theorem computableInPolyTime_dfAdjDir :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => dfAdjDir p.1.1 p.1.2 p.2)
      (encPair (encPair encNatSetList encDFTag) encDFTag) encBool := by
  let encIn := encPair (encPair encNatSetList encDFTag) encDFTag
  have hC : ComputableInPolyTime
      (fun p : (List (List ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => p.1.1) encIn encNatSetList :=
    (fst _ _).comp (fst _ _)
  have hCL : ComputableInPolyTime
      (fun p : (List (List ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => p.1.1)
      encIn (encList (encList encNat)) := hC
  have ht1 : ComputableInPolyTime
      (fun p : (List (List ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => p.1.2) encIn encDFTag :=
    (snd _ _).comp (fst _ _)
  have ht2 : ComputableInPolyTime
      (fun p : (List (List ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => p.2) encIn encDFTag :=
    snd _ _
  have ha1 : ComputableInPolyTime
      (fun p : (List (List ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => p.1.2.1.1) encIn encUnary :=
    (fst _ _).comp ((fst _ _).comp ht1)
  have hb1 : ComputableInPolyTime
      (fun p : (List (List ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => p.1.2.1.2) encIn encUnary :=
    (snd _ _).comp ((fst _ _).comp ht1)
  have ha2 : ComputableInPolyTime
      (fun p : (List (List ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => p.2.1.1) encIn encUnary :=
    (fst _ _).comp ((fst _ _).comp ht2)
  have hb2 : ComputableInPolyTime
      (fun p : (List (List ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => p.2.1.2) encIn encUnary :=
    (snd _ _).comp ((fst _ _).comp ht2)
  have hU : ComputableInPolyTime
      (fun p : (List (List ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => dfUniverse p.1.1)
      encIn (encList encNat) :=
    computableInPolyTime_dfUniverse.comp hC
  have hel : ComputableInPolyTime
      (fun p : (List (List ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) =>
        (dfUniverse p.1.1).getD p.1.2.1.2 0) encIn encNat :=
    listGetDWithInput hU hb1 0
  have hset : ComputableInPolyTime
      (fun p : (List (List ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => p.1.1.getD p.2.1.2 [])
      encIn (encList encNat) :=
    listGetDWithInput hCL hb2 []
  have hc1 := bool_and' (decide_eq' ha1 (const 0))
    (bool_or.comp ((decide_eq' ha2 (const 1)).prod (decide_eq' ha2 (const 4))))
  have hc2 := bool_and' (decide_eq' ha1 (const 2))
    (bool_or.comp ((bool_or.comp ((decide_eq' ha2 (const 3)).prod (decide_eq' ha2 (const 4)))).prod
      (decide_eq' ha2 (const 7))))
  have hc3 := bool_and' (bool_and' (decide_eq' ha1 (const 5)) (decide_eq' ha2 (const 6)))
    (decide_eq' hb1 hb2)
  have hc4 := bool_and' (bool_and' (decide_eq' ha1 (const 5)) (decide_eq' ha2 (const 4)))
    (decide_mem hset hel)
  have hc5 := bool_and' (bool_and' (decide_eq' ha1 (const 7)) (decide_eq' ha2 (const 8)))
    (decide_eq' hb1 hb2)
  exact bool_or.comp ((bool_or.comp ((bool_or.comp ((bool_or.comp (hc1.prod hc2)).prod hc3)).prod
    hc4)).prod hc5)

/-- `dfReduceRaw k W` is computable in polynomial time for any fixed `k, W`. -/
theorem computableInPolyTime_dfReduceRaw (k W : ℕ) :
    ComputableInPolyTime (dfReduceRaw k W) encNatSetList KCenter.encDistMatrix := by
  have htags := computableInPolyTime_dfTags k
  have hdir1 := computableInPolyTime_dfAdjDir
  have hswap : ComputableInPolyTime
      (fun p : (List (List ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => ((p.1.1, p.2), p.1.2))
      (encPair (encPair encNatSetList encDFTag) encDFTag)
      (encPair (encPair encNatSetList encDFTag) encDFTag) :=
    (((fst _ _).comp (fst _ _)).prod (snd _ _)).prod ((snd _ _).comp (fst _ _))
  have hdir2 := hdir1.comp hswap
  have hentry : ComputableInPolyTime
      (fun p : (List (List ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => dfEntry W p.1.1 p.1.2 p.2)
      (encPair (encPair encNatSetList encDFTag) encDFTag) encNat :=
    ite_decide (decide_eq' ((snd _ _).comp (fst _ _)) (snd _ _)) (const 0)
      ((bool_or.comp (hdir1.prod hdir2)).ite (const 1) (const W))
  have hrow : ComputableInPolyTime
      (fun p : List (List ℕ) × ((ℕ × ℕ) × ℕ) =>
        (dfTags k p.1).map fun t₂ => dfEntry W p.1 p.2 t₂)
      (encPair encNatSetList encDFTag) (encList encNat) :=
    mapWithInput (htags.comp (fst _ _)) hentry
  exact mapWithInput htags hrow

/-- `dfReduce k W` is computable in polynomial time for any fixed `k, W`. -/
theorem computableInPolyTime_dfReduce (k W : ℕ) :
    ComputableInPolyTime (dfReduce k W) encNatSetList KCenter.encDistMatrix := by
  have hC : ComputableInPolyTime (fun C : List (List ℕ) => C)
      encNatSetList (encList (encList encNat)) := id'
  have hemp : ComputableInPolyTime (fun C : List (List ℕ) => C.isEmpty) encNatSetList encBool :=
    (listIsEmpty' (encList encNat)).comp hC
  exact hemp.ite (const (dfYesInstance k W))
    (computableInPolyTime_dfWellFormed.ite (computableInPolyTime_dfReduceRaw k W)
      (const (dfNoInstance k W)))

/-- **Dyer & Frieze (1985) + decision NP-hardness of metric $k$-PBST**: for every `k ≥ 2`,
deciding whether a metric $k$-PBST instance (`n ≥ 3`) admits a feasible $k$-partition of bottleneck
at most `1` is `NP`-hard. -/
theorem metricPBSTDecision_npHard {k : ℕ} (hk : 2 ≤ k) :
    NPHard KCenter.encDistMatrix (MetricPBSTDecision k) := by
  refine ThreeExactCover_npHard.trans ⟨dfReduce k 2, computableInPolyTime_dfReduce k 2, fun C => ?_⟩
  rw [mem_metricPBSTDecision]
  have hvalid : IsEncodedMetricPBSTInstance k (dfReduce k 2 C) :=
    isEncodedMetricPBSTInstance_dfReduce hk C
  exact (mem_ThreeExactCover_iff_dfReduce hk (by omega : 2 ≤ 2) C).trans
    ⟨fun h => ⟨hvalid, h⟩, fun h => h.2⟩

/-- Decider for `ThreeExactCover` built from a $k$-PBST algorithm `A`: accept `[]`, reject
ill-formed instances, and otherwise verify the cover extracted from `A (dfReduceRaw k W C)`. -/
@[expose] def decideThreeExactCoverFromPBST (k W : ℕ)
    (A : List (List ℕ) → List (List ℕ × List (ℕ × ℕ))) (C : List (List ℕ)) : Bool :=
  C.isEmpty || (dfWellFormed C && dfVerifyCover C (dfExtractCover k C (A (dfReduceRaw k W C))))

private theorem computableInPolyTime_dfVerifyCover :
    ComputableInPolyTime (fun p : List (List ℕ) × List (List ℕ) => dfVerifyCover p.1 p.2)
      (encPair encNatSetList (encList (encList encNat))) encBool := by
  let encIn := encPair encNatSetList (encList (encList encNat))
  have hC : ComputableInPolyTime (fun p : List (List ℕ) × List (List ℕ) => p.1)
      encIn (encList (encList encNat)) := fst _ _
  have hsel : ComputableInPolyTime (fun p : List (List ℕ) × List (List ℕ) => p.2)
      encIn (encList (encList encNat)) := snd _ _
  have h1 : ComputableInPolyTime (fun p : List (List ℕ) × List (List ℕ) => p.1.all dfIsTriple)
      encIn encBool :=
    allWithInput hC (computableInPolyTime_dfIsTriple.comp (snd _ _))
  have h2 : ComputableInPolyTime
      (fun p : List (List ℕ) × List (List ℕ) => p.2.all fun S => decide (S ∈ p.1))
      encIn encBool :=
    allWithInput hsel (decide_mem (hC.comp (fst _ _)) (snd _ _))
  have hflat : ComputableInPolyTime (fun p : List (List ℕ) × List (List ℕ) => p.1.flatten)
      encIn (encList encNat) :=
    (flatten encNat).comp hC
  have hcount : ComputableInPolyTime
      (fun q : (List (List ℕ) × List (List ℕ)) × ℕ =>
        decide ((q.1.2.filter fun S => decide (q.2 ∈ S)).length = 1))
      (encPair encIn encNat) encBool :=
    decide_eq' ((length (encList encNat)).comp
      (filterWithInput (hsel.comp (fst _ _))
        (decide_mem (snd _ _) ((snd _ _).comp (fst _ _))))) (const 1)
  have h3 : ComputableInPolyTime
      (fun p : List (List ℕ) × List (List ℕ) =>
        p.1.flatten.all fun u => decide ((p.2.filter fun S => decide (u ∈ S)).length = 1))
      encIn encBool :=
    allWithInput hflat hcount
  unfold dfVerifyCover
  exact bool_and' (bool_and' h1 h2) h3

theorem computableInPolyTime_decideThreeExactCoverFromPBST (k W : ℕ)
    {A : List (List ℕ) → List (List ℕ × List (ℕ × ℕ))}
    (hA : ComputableInPolyTime A KCenter.encDistMatrix encPBSTOutput) :
    ComputableInPolyTime (decideThreeExactCoverFromPBST k W A) encNatSetList encBool := by
  have hC : ComputableInPolyTime (fun C : List (List ℕ) => C)
      encNatSetList (encList (encList encNat)) := id'
  have hemp : ComputableInPolyTime (fun C : List (List ℕ) => C.isEmpty) encNatSetList encBool :=
    (listIsEmpty' (encList encNat)).comp hC
  have hparts : ComputableInPolyTime (fun C : List (List ℕ) => A (dfReduceRaw k W C))
      encNatSetList encPBSTOutput :=
    hA.comp (computableInPolyTime_dfReduceRaw k W)
  have hpartA : ComputableInPolyTime
      (fun C : List (List ℕ) =>
        ((A (dfReduceRaw k W C)).find? fun p => decide (0 ∈ p.1)).getD ([], []))
      encNatSetList encGBSTOutput :=
    optionGetDWithInput (findWithInput hparts
      (decide_mem ((fst (encList encNat) (encList (encPair encNat encNat))).comp (snd _ _))
        (const 0))) (const ([], []))
  have hvertsA : ComputableInPolyTime
      (fun C : List (List ℕ) =>
        (((A (dfReduceRaw k W C)).find? fun p => decide (0 ∈ p.1)).getD ([], [])).1)
      encNatSetList (encList encNat) :=
    (fst (encList encNat) (encList (encPair encNat encNat))).comp hpartA
  have htags := computableInPolyTime_dfTags k
  -- Certify `dfExtractCover` by rewriting `filterMap` as `filter` followed by `map`.
  have hfilterMap_eq : ∀ C : List (List ℕ),
      dfExtractCover k C (A (dfReduceRaw k W C)) =
        (((((((A (dfReduceRaw k W C)).find? fun p => decide (0 ∈ p.1)).getD ([], [])).1.filter
          fun idx => decide (((dfTags k C).getD idx ((9, 0), 0)).1.1 = 4)).map
          fun idx => ((dfTags k C).getD idx ((9, 0), 0)).1.2).eraseDupsBy
          fun a b => decide (a = b)).map fun j => C.getD j []) := by
    intro C
    dsimp only [dfExtractCover]
    congr 2
    generalize (((A (dfReduceRaw k W C)).find? fun p => decide (0 ∈ p.1)).getD ([], [])).1 = L
    induction L with
    | nil => rfl
    | cons a t ih =>
      by_cases h : ((dfTags k C).getD a ((9, 0), 0)).1.1 = 4
      · simp only [List.filterMap_cons, List.filter_cons, h, ↓reduceIte, decide_true,
          List.map_cons, ih]
      · simp only [List.filterMap_cons, List.filter_cons, h, ↓reduceIte, decide_false,
          Bool.false_eq_true, ih]
  have htagOf : ComputableInPolyTime
      (fun p : List (List ℕ) × ℕ => (dfTags k p.1).getD p.2 ((9, 0), 0))
      (encPair encNatSetList encNat) encDFTag :=
    listGetD_binary ((9, 0), 0) (htags.comp (fst _ _)) (snd _ _)
  have hfilt : ComputableInPolyTime
      (fun C : List (List ℕ) =>
        ((((A (dfReduceRaw k W C)).find? fun p => decide (0 ∈ p.1)).getD ([], [])).1.filter
          fun idx => decide (((dfTags k C).getD idx ((9, 0), 0)).1.1 = 4)))
      encNatSetList (encList encNat) :=
    filterWithInput hvertsA (decide_eq' ((fst _ _).comp ((fst _ _).comp htagOf)) (const 4))
  have hidxs : ComputableInPolyTime
      (fun C : List (List ℕ) =>
        (((((A (dfReduceRaw k W C)).find? fun p => decide (0 ∈ p.1)).getD ([], [])).1.filter
          fun idx => decide (((dfTags k C).getD idx ((9, 0), 0)).1.1 = 4)).map
          fun idx => ((dfTags k C).getD idx ((9, 0), 0)).1.2))
      encNatSetList (encList encUnary) :=
    mapWithInput hfilt ((snd _ _).comp ((fst _ _).comp htagOf))
  have hdedup : ComputableInPolyTime
      (fun C : List (List ℕ) =>
        ((((((A (dfReduceRaw k W C)).find? fun p => decide (0 ∈ p.1)).getD ([], [])).1.filter
          fun idx => decide (((dfTags k C).getD idx ((9, 0), 0)).1.1 = 4)).map
          fun idx => ((dfTags k C).getD idx ((9, 0), 0)).1.2).eraseDupsBy
          fun a b => decide (a = b)))
      encNatSetList (encList encUnary) :=
    eraseDupsByWithInput hidxs (decide_eq' ((snd _ _).comp (fst _ _)) (snd _ _))
  have hextract : ComputableInPolyTime
      (fun C : List (List ℕ) => dfExtractCover k C (A (dfReduceRaw k W C)))
      encNatSetList (encList (encList encNat)) := by
    have hmap : ComputableInPolyTime
        (fun C : List (List ℕ) =>
          (((((((A (dfReduceRaw k W C)).find? fun p => decide (0 ∈ p.1)).getD ([], [])).1.filter
            fun idx => decide (((dfTags k C).getD idx ((9, 0), 0)).1.1 = 4)).map
            fun idx => ((dfTags k C).getD idx ((9, 0), 0)).1.2).eraseDupsBy
            fun a b => decide (a = b)).map fun j => C.getD j []))
        encNatSetList (encList (encList encNat)) :=
      mapWithInput hdedup (listGetDWithInput (hC.comp (fst _ _)) (snd _ _) [])
    exact (funext hfilterMap_eq).symm ▸ hmap
  have hver := computableInPolyTime_dfVerifyCover.comp
    ((id' (encIn := encNatSetList)).prod hextract)
  unfold decideThreeExactCoverFromPBST
  exact bool_or.comp (hemp.prod (bool_and' computableInPolyTime_dfWellFormed hver))

/-! ### Theorem 7 and Corollary 2 -/

private theorem P_eq_NP_of_kPBST_approx_aux {k W : ℕ} (hk : 2 ≤ k) (hW : 2 ≤ W)
    {Pinst : List (List ℕ) → Prop} (hinst : ∀ C, dfWellFormed C = true → Pinst (dfReduceRaw k W C))
    {A : List (List ℕ) → List (List ℕ × List (ℕ × ℕ))} {ρ : ℝ} (hρW : ρ < (W : ℝ))
    (hA : ComputableInPolyTime A KCenter.encDistMatrix encPBSTOutput)
    (hfeas : ∀ D, Pinst D → IsFeasibleEncodedPBST k D (A D))
    (happrox : ∀ D, Pinst D →
      ∀ parts, IsFeasibleEncodedPBST k D parts →
        (pbstOutputBottleneckNat D (A D) : ℝ) ≤ ρ * (pbstOutputBottleneckNat D parts : ℝ))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  refine ThreeExactCover_npComplete.P_eq_NP_of_mem_P
    ⟨decideThreeExactCoverFromPBST k W A,
      computableInPolyTime_decideThreeExactCoverFromPBST k W hA, fun C => ?_⟩ enc
  simp only [decideThreeExactCoverFromPBST, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · intro hmem
    by_cases hemp : C.isEmpty = true
    · exact Or.inl hemp
    · right
      have hwf : dfWellFormed C = true := by
        by_contra hnot
        have h1 := (mem_ThreeExactCover_iff_dfReduce hk hW C).mp hmem
        have hEq : dfReduce k W C = dfNoInstance k W :=
          dfReduce_of_not_wellFormed (Bool.eq_false_iff.mpr hemp) (Bool.eq_false_iff.mpr hnot)
        rw [hEq] at h1
        obtain ⟨parts, hf, hbn⟩ := h1
        have := dfNoInstance_not_bottleneck_lt hk hW hf
        omega
      refine ⟨hwf, ?_⟩
      obtain ⟨parts0, hf0, hbn0⟩ := exists_feasible_dfReduceRaw_of_mem hk hwf hmem
      have hi := hinst C hwf
      have hA_feas := hfeas _ hi
      have hA_bn := happrox _ hi parts0 hf0
      have hbn0_r : (pbstOutputBottleneckNat (dfReduceRaw k W C) parts0 : ℝ) ≤ 1 := by
        exact_mod_cast hbn0
      have hltW :
          (pbstOutputBottleneckNat (dfReduceRaw k W C) (A (dfReduceRaw k W C)) : ℝ) < (W : ℝ) := by
        by_cases hρ0 : ρ ≤ 0
        · have : ρ * (pbstOutputBottleneckNat (dfReduceRaw k W C) parts0 : ℝ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hρ0 (Nat.cast_nonneg _)
          have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
          linarith
        · push Not at hρ0
          have : ρ * (pbstOutputBottleneckNat (dfReduceRaw k W C) parts0 : ℝ) ≤ ρ * 1 :=
            mul_le_mul_of_nonneg_left hbn0_r hρ0.le
          linarith
      have hltW_nat : pbstOutputBottleneckNat (dfReduceRaw k W C) (A (dfReduceRaw k W C)) < W := by
        exact_mod_cast hltW
      exact dfVerifyCover_extract_of_bottleneck_lt hk hW hwf hA_feas hltW_nat
  · rintro (hemp | ⟨_, hver⟩)
    · have hC : C = [] := List.isEmpty_iff.mp hemp
      subst hC
      exact ⟨fun _ h => by simp at h, ∅, fun _ h => by simp at h, fun _ h => by simp at h⟩
    · exact mem_ThreeExactCover_of_dfVerifyCover hver

/-- **Theorem 7 (`\label{2PBST-hardness}`, `main.tex:407-414`)**: For every `k ≥ 2`, unless
`P = NP`, there is no polynomial-time algorithm that approximates the metric $k$-PBST problem
(`n ≥ 3`) by any factor `ρ < 2`. In particular, for `k = 2, 3`, the approximation factor `2` of
**Theorem 8** is the best achievable in polynomial time (`main.tex:440`). -/
theorem P_eq_NP_of_metric_kPBST_approx {k : ℕ} (hk : 2 ≤ k)
    {A : List (List ℕ) → List (List ℕ × List (ℕ × ℕ))} {ρ : ℝ} (hρ : ρ < 2)
    (hA : ComputableInPolyTime A KCenter.encDistMatrix encPBSTOutput)
    (hfeas : ∀ D, IsEncodedMetricPBSTInstance k D → IsFeasibleEncodedPBST k D (A D))
    (happrox : ∀ D, IsEncodedMetricPBSTInstance k D →
      ∀ parts, IsFeasibleEncodedPBST k D parts →
        (pbstOutputBottleneckNat D (A D) : ℝ) ≤ ρ * (pbstOutputBottleneckNat D parts : ℝ))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc :=
  P_eq_NP_of_kPBST_approx_aux hk (by omega : 2 ≤ 2)
    (fun C hwf => isEncodedMetricPBSTInstance_dfReduceRaw hk C hwf) (by simpa using hρ)
    hA hfeas happrox enc

/-- **Corollary 2 (`\label{2PBST-hardness-cor}`, `main.tex:418-421`)**: For every `k ≥ 2`, unless
`P = NP`, there is no polynomial-time algorithm that approximates the non-metric $k$-PBST problem
(`n ≥ 3`) within any constant factor `c : ℝ`. -/
theorem P_eq_NP_of_nonmetric_kPBST_approx {k : ℕ} (hk : 2 ≤ k)
    {A : List (List ℕ) → List (List ℕ × List (ℕ × ℕ))} {c : ℝ}
    (hA : ComputableInPolyTime A KCenter.encDistMatrix encPBSTOutput)
    (hfeas : ∀ D, IsEncodedPBSTInstance k D → IsFeasibleEncodedPBST k D (A D))
    (happrox : ∀ D, IsEncodedPBSTInstance k D →
      ∀ parts, IsFeasibleEncodedPBST k D parts →
        (pbstOutputBottleneckNat D (A D) : ℝ) ≤ c * (pbstOutputBottleneckNat D parts : ℝ))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  let W : ℕ := max 2 (Nat.ceil c + 1)
  have hc_lt_W : c < (W : ℝ) := by
    have h1 : c ≤ (Nat.ceil c : ℝ) := Nat.le_ceil c
    have h2 : ((Nat.ceil c : ℝ) + 1) ≤ (W : ℝ) := by exact_mod_cast le_max_right 2 (Nat.ceil c + 1)
    linarith
  exact P_eq_NP_of_kPBST_approx_aux hk (le_max_left 2 _)
    (fun C hwf => isEncodedPBSTInstance_dfReduceRaw hk W C hwf) hc_lt_W hA hfeas happrox enc

end Papers.arxiv_2111_05780
