module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Hothem, "Extending higher Bruhat
   orders to non-longest words in $S_n$", arXiv:2105.15181, https://arxiv.org/abs/2105.15181.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CoxeterPoset.HigherBruhat.Ziegler
public import Papers.arxiv_2105_15181.AffinePackets

import Mathlib.Data.Finset.Sort

/-!
# Affine Realizability, Admissible Orders, Quotients, and Packet Flips (`arXiv:2105.15181v1`)

Formalization of the concluding part of Section 6.2 of Daniel Hothem's *Extending Higher Bruhat
Orders to non-longest words in $S_n$* (`arXiv:2105.15181v1`):

- `AffIsLexPrefix`, `AffIsLexSuffix`, `AffIsRealizable`, `affPrefixPackets`, `affSuffixPackets`,
  `affFullPackets`, `affEmptyPackets`: realizable subsets of $\tilde{C}(N, k) \setminus Y_k$ and
  the four-way packet partition ($J_p$, $J_s$, $J_F$, $J_\emptyset$).
- `affPermInvSet_inter_packet_realizable`, `affPermInvFinset_isRealizable`,
  `compl_affineDegenerate_not_realizable_packet`: realizability of $\mathrm{Inv}(w)$ and
  non-realizability of $\tilde{C}(N, k) \setminus Y_k$ for $2 \le k < N$.
- `AffIsAdmissible`, `AffAdmOrder`, `affOrderInvSet`, `AffSharePacket`, `AffElemEquivOne`,
  `AffElemEquiv`, `affElemEquivSetoid`, `AffAdmOrderQ`, `affOrderInvSetQ`, `affOrderInvSetQ_mk`,
  `affElemEquiv_iff_affOrderInvSet_eq`, `affOrderInvSetQ_injective`: affine admissible orders,
  elementary equivalence quotient, and inversion-set classification.
- `affFlippablePackets`, `affPacketFlip`, `affOrderInvSet_affPacketFlip`,
  `affPacketFlip_respects`, `affFlippablePacketsQ`, `affPacketFlipQ`,
  `affOrderInvSetQ_affPacketFlipQ`: affine packet flips on representatives and quotient classes.
- `affAdmOrder_nonvacuity_witness`: $N = 4$ non-vacuity witness exhibiting a realizable
  inversion set, an admissible order, and a nontrivial packet flip.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2105_15181

/-! ### Section 5: Affine Realizability, Admissible Orders, Equivalence, and Flips -/

/-- `J` forms a lexicographic prefix of the affine $k$-packet `affinePacket N k X`. -/
@[expose] def AffIsLexPrefix (N k : ℕ) (X : AffineKSubset N (k + 1))
    (J : Set (AffineKSubset N k)) : Prop := ∀ ⦃u v⦄, u ∈ affinePacket N k X →
  v ∈ affinePacket N k X → affinePacketLexLt N k X u v → v ∈ J → u ∈ J
theorem affIsLexPrefix_def (N k : ℕ) (X : AffineKSubset N (k + 1))
    (J : Set (AffineKSubset N k)) : AffIsLexPrefix N k X J = (∀ ⦃u v⦄, u ∈ affinePacket N k X →
      v ∈ affinePacket N k X → affinePacketLexLt N k X u v → v ∈ J → u ∈ J) := rfl
/-- `J` forms a lexicographic suffix of the affine $k$-packet `affinePacket N k X`. -/
@[expose] def AffIsLexSuffix (N k : ℕ) (X : AffineKSubset N (k + 1))
    (J : Set (AffineKSubset N k)) : Prop := ∀ ⦃u v⦄, u ∈ affinePacket N k X →
  v ∈ affinePacket N k X → affinePacketLexLt N k X u v → u ∈ J → v ∈ J
theorem affIsLexSuffix_def (N k : ℕ) (X : AffineKSubset N (k + 1))
    (J : Set (AffineKSubset N k)) : AffIsLexSuffix N k X J = (∀ ⦃u v⦄, u ∈ affinePacket N k X →
      v ∈ affinePacket N k X → affinePacketLexLt N k X u v → u ∈ J → v ∈ J) := rfl

/-- A finite $J \subset \tilde{C}(N, k) \setminus Y_k$ is realizable if it meets every
$k$-packet in a lexicographic prefix or suffix. -/
@[expose] def AffIsRealizable (N k : ℕ) (J : Finset (AffineKSubset N k)) : Prop :=
  (J : Set (AffineKSubset N k)) ∩ affineDegenerate N k = ∅ ∧ ∀ X : AffineKSubset N (k + 1),
    AffIsLexPrefix N k X (J : Set _) ∨ AffIsLexSuffix N k X (J : Set _)
theorem affIsRealizable_def (N k : ℕ) (J : Finset (AffineKSubset N k)) : AffIsRealizable N k J =
    ((J : Set (AffineKSubset N k)) ∩ affineDegenerate N k = ∅ ∧ ∀ X : AffineKSubset N (k + 1),
      AffIsLexPrefix N k X (J : Set _) ∨ AffIsLexSuffix N k X (J : Set _)) := rfl
@[simp] theorem affIsRealizable_iff {N k : ℕ} {J : Finset (AffineKSubset N k)} :
    AffIsRealizable N k J ↔ (∀ u ∈ J, u ∉ affineDegenerate N k) ∧ ∀ X : AffineKSubset N (k + 1),
      AffIsLexPrefix N k X (J : Set _) ∨ AffIsLexSuffix N k X (J : Set _) := by
  simp only [AffIsRealizable, Set.ext_iff, Set.mem_inter_iff, Finset.mem_coe,
    Set.mem_empty_iff_false, iff_false, not_and]

/-- Proper-prefix packets $J_p \subseteq \tilde{C}(N, k + 1)$. -/
@[expose] def affPrefixPackets (N k : ℕ) (J : Set (AffineKSubset N k)) :
    Set (AffineKSubset N (k + 1)) := { X | ((affinePacket N k X : Set _) ∩ J).Nonempty ∧
  ((affinePacket N k X : Set _) \ J).Nonempty ∧ AffIsLexPrefix N k X J }
/-- Proper-suffix packets $J_s \subseteq \tilde{C}(N, k + 1)$. -/
@[expose] def affSuffixPackets (N k : ℕ) (J : Set (AffineKSubset N k)) :
    Set (AffineKSubset N (k + 1)) := { X | ((affinePacket N k X : Set _) ∩ J).Nonempty ∧
  ((affinePacket N k X : Set _) \ J).Nonempty ∧ AffIsLexSuffix N k X J }
/-- Full packets $J_F \subseteq \tilde{C}(N, k + 1)$. -/
@[expose] def affFullPackets (N k : ℕ) (J : Set (AffineKSubset N k)) :
    Set (AffineKSubset N (k + 1)) := { X | (affinePacket N k X : Set _) ⊆ J }
/-- Empty packets $J_\emptyset \subseteq \tilde{C}(N, k + 1)$. -/
@[expose] def affEmptyPackets (N k : ℕ) (J : Set (AffineKSubset N k)) :
    Set (AffineKSubset N (k + 1)) := { X | Disjoint (affinePacket N k X : Set _) J }
theorem affPrefixPackets_def (N k : ℕ) (J : Set (AffineKSubset N k)) : affPrefixPackets N k J =
    { X | ((affinePacket N k X : Set _) ∩ J).Nonempty ∧
      ((affinePacket N k X : Set _) \ J).Nonempty ∧ AffIsLexPrefix N k X J } := rfl
theorem affSuffixPackets_def (N k : ℕ) (J : Set (AffineKSubset N k)) : affSuffixPackets N k J =
    { X | ((affinePacket N k X : Set _) ∩ J).Nonempty ∧
      ((affinePacket N k X : Set _) \ J).Nonempty ∧ AffIsLexSuffix N k X J } := rfl
theorem affFullPackets_def (N k : ℕ) (J : Set (AffineKSubset N k)) :
    affFullPackets N k J = { X | (affinePacket N k X : Set _) ⊆ J } := rfl
theorem affEmptyPackets_def (N k : ℕ) (J : Set (AffineKSubset N k)) :
    affEmptyPackets N k J = { X | Disjoint (affinePacket N k X : Set _) J } := rfl
@[simp] theorem mem_affPrefixPackets {N k : ℕ} {J : Set (AffineKSubset N k)}
    {X : AffineKSubset N (k + 1)} : X ∈ affPrefixPackets N k J ↔
      ((affinePacket N k X : Set _) ∩ J).Nonempty ∧
      ((affinePacket N k X : Set _) \ J).Nonempty ∧ AffIsLexPrefix N k X J := Iff.rfl
@[simp] theorem mem_affSuffixPackets {N k : ℕ} {J : Set (AffineKSubset N k)}
    {X : AffineKSubset N (k + 1)} : X ∈ affSuffixPackets N k J ↔
      ((affinePacket N k X : Set _) ∩ J).Nonempty ∧
      ((affinePacket N k X : Set _) \ J).Nonempty ∧ AffIsLexSuffix N k X J := Iff.rfl
@[simp] theorem mem_affFullPackets {N k : ℕ} {J : Set (AffineKSubset N k)}
    {X : AffineKSubset N (k + 1)} :
    X ∈ affFullPackets N k J ↔ (affinePacket N k X : Set _) ⊆ J := Iff.rfl
@[simp] theorem mem_affEmptyPackets {N k : ℕ} {J : Set (AffineKSubset N k)}
    {X : AffineKSubset N (k + 1)} :
    X ∈ affEmptyPackets N k J ↔ Disjoint (affinePacket N k X : Set _) J := Iff.rfl

theorem affPacket_mem_cases {N k : ℕ} {J : Finset (AffineKSubset N k)}
    (hJ : AffIsRealizable N k J) (X : AffineKSubset N (k + 1)) :
    X ∈ affPrefixPackets N k (J : Set _) ∨ X ∈ affSuffixPackets N k (J : Set _) ∨
      X ∈ affFullPackets N k (J : Set _) ∨ X ∈ affEmptyPackets N k (J : Set _) := by
  by_cases hs : (affinePacket N k X : Set (AffineKSubset N k)) ⊆ J
  · exact Or.inr (Or.inr (Or.inl hs))
  by_cases hd : Disjoint (affinePacket N k X : Set (AffineKSubset N k)) J
  · exact Or.inr (Or.inr (Or.inr hd))
  · obtain ⟨u, huP, huJ⟩ := Set.not_disjoint_iff.mp hd
    obtain ⟨v, hvP, hvJ⟩ := Set.not_subset.mp hs
    exact (affIsRealizable_iff.mp hJ).2 X |>.elim
      (fun h ↦ Or.inl ⟨⟨u, huP, huJ⟩, ⟨v, hvP, hvJ⟩, h⟩)
      (fun h ↦ Or.inr (Or.inl ⟨⟨u, huP, huJ⟩, ⟨v, hvP, hvJ⟩, h⟩))

theorem disjoint_affPrefix_affSuffix {N k : ℕ} (hk : 2 ≤ k) {J : Set (AffineKSubset N k)}
    (hJ : Disjoint J (affineDegenerate N k)) :
    Disjoint (affPrefixPackets N k J) (affSuffixPackets N k J) := by
  rw [Set.disjoint_left]; intro X hp hs
  obtain ⟨u, huP, huJ⟩ := hp.1; obtain ⟨v, hvP, hvJ⟩ := hp.2.1
  obtain ⟨_, _, ht⟩ := affinePacketLexLt_isStrictTotalOn hk ⟨u, huP, Set.disjoint_left.mp hJ huJ⟩
  rcases ht u huP v hvP (fun h ↦ hvJ (h ▸ huJ)) with huv | hvu
  · exact hvJ (hs.2.2 huP hvP huv huJ)
  · exact hvJ (hp.2.2 hvP huP hvu huJ)

theorem disjoint_affFull_affSuffix {N k : ℕ} (J : Set (AffineKSubset N k)) :
    Disjoint (affFullPackets N k J) (affSuffixPackets N k J) := by
  rw [Set.disjoint_left]; intro X hF hs
  obtain ⟨_, hvP, hvJ⟩ := hs.2.1
  exact hvJ (hF hvP)

/-- For every $w \in \Sigma_N$, $\mathrm{Inv}(w)$ meets every $2$-packet in a
lexicographic prefix or suffix. -/
theorem affPermInvSet_inter_packet_realizable {N : ℕ} (w : PeriodicPerm N)
    (X : AffineKSubset N 3) :
    AffIsLexPrefix N 2 X (affPermInvSet w) ∨ AffIsLexSuffix N 2 X (affPermInvSet w) := by
  induction X using affineKSubset_ind with | h S =>
    by_cases hsubY : ∀ u ∈ affinePacket N 2 (mkAffineKSubset N S), u ∈ affineDegenerate N 2
    · exact Or.inl fun _ v _ hvP _ hv ↦ absurd (hsubY v hvP)
        (Set.disjoint_left.mp (affPermInvSet_disjoint_affineDegenerate w) hv)
    · let ord := S.1.orderIsoOfFin S.2; let a := (ord 0).1; let b := (ord 1).1; let c := (ord 2).1
      have ha := (ord 0).2; have hb := (ord 1).2; have hc := (ord 2).2
      have hab : a < b := ord.strictMono (by decide)
      have hbc : b < c := ord.strictMono (by decide)
      have hac : a < c := hab.trans hbc
      have hS_eq : S.1 = {a, b, c} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset ha (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc)))
        (by
          rw [S.2, Finset.card_insert_of_notMem
              (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
            Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega),
            Finset.card_singleton])).symm
      have her {x y z : ℤ} (hx : x ∈ S.1) (hyz : y ≠ z) (hxz : x ≠ y ∧ x ≠ z)
          (hxy : y ∈ S.1 ∧ z ∈ S.1) : mkAffineKSubset N (eraseSub S hx) = mkAffinePair N hyz :=
        mkAffineKSubset_eq_iff.mpr ⟨0, by
          rw [diagShift_zero, eraseSub_coe]
          ext t
          simp only [hS_eq, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hx hxy ⊢
          omega⟩
      have her_ab := her hc hab.ne ⟨hac.ne', hbc.ne'⟩ ⟨ha, hb⟩
      have her_ac := her hb hac.ne ⟨hab.ne', hbc.ne⟩ ⟨ha, hc⟩
      have her_bc := her ha hbc.ne ⟨hab.ne, hac.ne⟩ ⟨hb, hc⟩
      by_cases h1 : w.1 b < w.1 a <;> by_cases h3 : w.1 c < w.1 b
      · left; intro _ _ hp _ _ _; obtain ⟨_, hxp, rfl⟩ := mem_affinePacket_mk_iff.mp hp
        rw [hS_eq] at hxp; simp only [Finset.mem_insert, Finset.mem_singleton] at hxp
        rcases hxp with rfl | rfl | rfl
        · rwa [her_bc, mem_affPermInvSet_pair_iff hbc]
        · rw [her_ac, mem_affPermInvSet_pair_iff hac]; exact lt_trans h3 h1
        · rwa [her_ab, mem_affPermInvSet_pair_iff hab]
      · left; intro _ _ _ _ hpq hqI
        obtain ⟨x, hx, y, hy, _, rfl, rfl⟩ := (affinePacketLexLt_mk_iff S _ _).mp hpq
        rw [hS_eq] at hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first
          | omega
          | (rw [her_bc, mem_affPermInvSet_pair_iff hbc] at hqI; exact absurd hqI h3)
          | rwa [her_ab, mem_affPermInvSet_pair_iff hab]
      · right; intro _ _ _ _ hpq hpI
        obtain ⟨x, hx, y, hy, _, rfl, rfl⟩ := (affinePacketLexLt_mk_iff S _ _).mp hpq
        rw [hS_eq] at hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first
          | omega
          | rwa [her_bc, mem_affPermInvSet_pair_iff hbc]
          | (rw [her_ab, mem_affPermInvSet_pair_iff hab] at hpI; exact absurd hpI h1)
      · left; intro _ _ _ hq _ hqI; exfalso
        obtain ⟨_, hxq, rfl⟩ := mem_affinePacket_mk_iff.mp hq
        rw [hS_eq] at hxq; simp only [Finset.mem_insert, Finset.mem_singleton] at hxq
        rcases hxq with rfl | rfl | rfl
        · rw [her_bc, mem_affPermInvSet_pair_iff hbc] at hqI; exact h3 hqI
        · rw [her_ac, mem_affPermInvSet_pair_iff hac] at hqI; omega
        · rw [her_ab, mem_affPermInvSet_pair_iff hab] at hqI; exact h1 hqI

/-- For $N \ge 1$, `affPermInvFinset hN w` is a realizable affine $2$-set. -/
theorem affPermInvFinset_isRealizable {N : ℕ} (hN : 1 ≤ N) (w : PeriodicPerm N) :
    AffIsRealizable N 2 (affPermInvFinset hN w) := by
  rw [affIsRealizable_iff]
  refine ⟨fun u hu ↦ Set.disjoint_left.mp (affPermInvSet_disjoint_affineDegenerate w)
    ((mem_affPermInvFinset_iff hN w).mp hu), fun X ↦ ?_⟩
  rcases affPermInvSet_inter_packet_realizable w X with h | h
  · exact Or.inl fun _ _ hu hv huv hvJ ↦
      (mem_affPermInvFinset_iff hN w).mpr (h hu hv huv ((mem_affPermInvFinset_iff hN w).mp hvJ))
  · exact Or.inr fun _ _ hu hv huv huJ ↦
      (mem_affPermInvFinset_iff hN w).mpr (h hu hv huv ((mem_affPermInvFinset_iff hN w).mp huJ))

/-- When $2 \le k < N$, $\tilde{C}(N, k) \setminus Y_k$ fails the packet prefix/suffix
condition. -/
theorem compl_affineDegenerate_not_realizable_packet {N k : ℕ} (hk : 2 ≤ k) (hkN : k < N) :
    ∃ X : AffineKSubset N (k + 1), ¬ AffIsLexPrefix N k X (Set.univ \ affineDegenerate N k) ∧
      ¬ AffIsLexSuffix N k X (Set.univ \ affineDegenerate N k) := by
  let S : intKSubsets (k + 1) := ⟨insert (N : ℤ) (Finset.Ico (0 : ℤ) k), by
    rw [Finset.card_insert_of_notMem (by rw [Finset.mem_Ico]; omega), Int.card_Ico]; omega⟩
  have h0 : (0 : ℤ) ∈ S.1 := Finset.mem_insert_of_mem (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  have h1 : (1 : ℤ) ∈ S.1 := Finset.mem_insert_of_mem (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  have hN : (N : ℤ) ∈ S.1 := Finset.mem_insert_self _ _
  have hmem {x : ℤ} (hx : x ∈ S.1) (h0N : 0 ∉ S.1.erase x ∨ (N : ℤ) ∉ S.1.erase x) :
      mkAffineKSubset N (eraseSub S hx) ∈ (Set.univ \ affineDegenerate N k) :=
    ⟨Set.mem_univ _, fun h ↦ by
      obtain ⟨a, ha, b, hb, hne, hm⟩ := mem_affineDegenerate_mk_iff.mp h
      have hbd {z} (hz : z ∈ S.1.erase x) : 0 ≤ z ∧ z ≤ N := by
        have hz' := Finset.erase_subset _ _ hz
        simp only [S, Finset.mem_insert, Finset.mem_Ico] at hz'; rcases hz' with rfl | _ <;> omega
      have ha0 := hbd ha; have hb0 := hbd hb; change a % (N : ℤ) = b % (N : ℤ) at hm
      by_cases haN : a = N <;> by_cases hbN : b = N
      · exact hne (haN.trans hbN.symm)
      · rw [haN, Int.emod_self, Int.emod_eq_of_lt hb0.1 (by omega)] at hm
        exact h0N.elim (· (hm ▸ hb)) (· (haN ▸ ha))
      · rw [hbN, Int.emod_self, Int.emod_eq_of_lt ha0.1 (by omega)] at hm
        exact h0N.elim (· (hm.symm ▸ ha)) (· (hbN ▸ hb))
      · rw [Int.emod_eq_of_lt ha0.1 (by omega), Int.emod_eq_of_lt hb0.1 (by omega)] at hm
        exact hne hm⟩
  have hm_out : mkAffineKSubset N (eraseSub S h1) ∉ (Set.univ \ affineDegenerate N k) :=
    fun ⟨_, hm⟩ ↦ hm <| mem_affineDegenerate_mk_iff.mpr ⟨0, Finset.mem_erase.mpr ⟨by omega, h0⟩,
      N, Finset.mem_erase.mpr ⟨by omega, hN⟩, by omega, by change (0 : ℤ) % N = (N : ℤ) % N; simp⟩
  exact ⟨mkAffineKSubset N S,
    fun hp ↦ hm_out (hp (mem_affinePacket_mk_iff.mpr ⟨1, h1, rfl⟩)
      (mem_affinePacket_mk_iff.mpr ⟨0, h0, rfl⟩) ((affinePacketLexLt_mk_iff S _ _).mpr
        ⟨1, h1, 0, h0, by omega, rfl, rfl⟩) (hmem h0 (Or.inl (Finset.notMem_erase _ _)))),
    fun hs ↦ hm_out (hs (mem_affinePacket_mk_iff.mpr ⟨N, hN, rfl⟩)
      (mem_affinePacket_mk_iff.mpr ⟨1, h1, rfl⟩) ((affinePacketLexLt_mk_iff S _ _).mpr
        ⟨N, hN, 1, h1, by omega, rfl, rfl⟩) (hmem hN (Or.inr (Finset.notMem_erase _ _))))⟩

/-- Admissibility of a strict total order `ρ` on a finite set $J \subseteq \tilde{C}(N, k)$. -/
@[expose] def AffIsAdmissible (N k : ℕ) (J : Finset (AffineKSubset N k))
    (ρ : HigherBruhat.FinsetOrder J) : Prop :=
  (∀ X ∈ affSuffixPackets N k (J : Set _), ∀ ⦃u v⦄, u ∈ affinePacket N k X →
    v ∈ affinePacket N k X → u ∈ J → v ∈ J → affinePacketLexLt N k X u v → ρ.lt v u) ∧
  (∀ X ∈ affPrefixPackets N k (J : Set _), ∀ ⦃u v⦄, u ∈ affinePacket N k X →
    v ∈ affinePacket N k X → u ∈ J → v ∈ J → affinePacketLexLt N k X u v → ρ.lt u v) ∧
  (∀ X ∈ affFullPackets N k (J : Set _), (∀ ⦃u v⦄, u ∈ affinePacket N k X →
    v ∈ affinePacket N k X → affinePacketLexLt N k X u v → ρ.lt u v) ∨ (∀ ⦃u v⦄,
    u ∈ affinePacket N k X → v ∈ affinePacket N k X → affinePacketLexLt N k X u v → ρ.lt v u))
theorem affIsAdmissible_def (N k : ℕ) (J : Finset (AffineKSubset N k))
    (ρ : HigherBruhat.FinsetOrder J) : AffIsAdmissible N k J ρ =
      ((∀ X ∈ affSuffixPackets N k (J : Set _), ∀ ⦃u v⦄, u ∈ affinePacket N k X →
        v ∈ affinePacket N k X → u ∈ J → v ∈ J → affinePacketLexLt N k X u v → ρ.lt v u) ∧
      (∀ X ∈ affPrefixPackets N k (J : Set _), ∀ ⦃u v⦄, u ∈ affinePacket N k X →
        v ∈ affinePacket N k X → u ∈ J → v ∈ J → affinePacketLexLt N k X u v → ρ.lt u v) ∧
      (∀ X ∈ affFullPackets N k (J : Set _), (∀ ⦃u v⦄, u ∈ affinePacket N k X →
        v ∈ affinePacket N k X → affinePacketLexLt N k X u v → ρ.lt u v) ∨ (∀ ⦃u v⦄,
        u ∈ affinePacket N k X → v ∈ affinePacket N k X →
          affinePacketLexLt N k X u v → ρ.lt v u))) := rfl

/-- An admissible total order on a finite subset $J \subseteq \tilde{C}(N, k)$. -/
@[ext] structure AffAdmOrder (N k : ℕ) (J : Finset (AffineKSubset N k)) where
  /-- Underlying strict total order on `J`. -/
  toFinsetOrder : HigherBruhat.FinsetOrder J
  /-- Admissibility on $J_s$, $J_p$, and $J_F$. -/
  admissible : AffIsAdmissible N k J toFinsetOrder
/-- Strict comparison induced by an affine admissible order. -/
@[expose] def AffAdmOrder.lt {N k : ℕ} {J : Finset (AffineKSubset N k)}
    (ρ : AffAdmOrder N k J) (u v : AffineKSubset N k) : Prop := ρ.toFinsetOrder.lt u v
theorem AffAdmOrder.lt_def {N k : ℕ} {J : Finset (AffineKSubset N k)}
    (ρ : AffAdmOrder N k J) (u v : AffineKSubset N k) : ρ.lt u v = ρ.toFinsetOrder.lt u v := rfl
theorem AffAdmOrder.lt_iff {N k : ℕ} {J : Finset (AffineKSubset N k)}
    (ρ : AffAdmOrder N k J) {u v : AffineKSubset N k} :
    ρ.lt u v ↔ ρ.toFinsetOrder.lt u v := Iff.rfl
theorem AffAdmOrder.lt_irrefl {N k : ℕ} {J : Finset (AffineKSubset N k)}
    (ρ : AffAdmOrder N k J) (u : AffineKSubset N k) : ¬ ρ.lt u u :=
  ρ.toFinsetOrder.lt_irrefl u
theorem AffAdmOrder.lt_trans {N k : ℕ} {J : Finset (AffineKSubset N k)}
    {ρ : AffAdmOrder N k J} {u v w : AffineKSubset N k}
    (h1 : ρ.lt u v) (h2 : ρ.lt v w) : ρ.lt u w :=
  ρ.toFinsetOrder.lt_trans h1 h2
theorem AffAdmOrder.lt_asymm {N k : ℕ} {J : Finset (AffineKSubset N k)}
    {ρ : AffAdmOrder N k J} {u v : AffineKSubset N k} (h : ρ.lt u v) : ¬ ρ.lt v u :=
  ρ.toFinsetOrder.lt_asymm h
theorem AffAdmOrder.lt_trichotomous {N k : ℕ} {J : Finset (AffineKSubset N k)}
    (ρ : AffAdmOrder N k J) {u v : AffineKSubset N k} (hu : u ∈ J) (hv : v ∈ J) :
    ρ.lt u v ∨ u = v ∨ ρ.lt v u :=
  ρ.toFinsetOrder.lt_trichotomous hu hv

/-- The inversion set $\mathrm{Inv}(\rho)$ of an affine admissible order $\rho$. -/
@[expose] def affOrderInvSet {N k : ℕ} {J : Finset (AffineKSubset N k)}
    (ρ : AffAdmOrder N k J) : Set (AffineKSubset N (k + 1)) :=
  affSuffixPackets N k (J : Set _) ∪ { X ∈ affFullPackets N k (J : Set _) |
    ∀ ⦃u v⦄, u ∈ affinePacket N k X → v ∈ affinePacket N k X →
      affinePacketLexLt N k X u v → ρ.lt v u }
theorem affOrderInvSet_def {N k : ℕ} {J : Finset (AffineKSubset N k)} (ρ : AffAdmOrder N k J) :
    affOrderInvSet ρ = affSuffixPackets N k (J : Set _) ∪
      { X ∈ affFullPackets N k (J : Set _) | ∀ ⦃u v⦄, u ∈ affinePacket N k X →
        v ∈ affinePacket N k X → affinePacketLexLt N k X u v → ρ.lt v u } := rfl
theorem affSuffixPackets_subset_affOrderInvSet {N k : ℕ} {J : Finset (AffineKSubset N k)}
    (ρ : AffAdmOrder N k J) : affSuffixPackets N k (J : Set _) ⊆ affOrderInvSet ρ :=
  Set.subset_union_left
theorem affOrderInvSet_subset_union {N k : ℕ} {J : Finset (AffineKSubset N k)}
    (ρ : AffAdmOrder N k J) :
    affOrderInvSet ρ ⊆ affSuffixPackets N k (J : Set _) ∪ affFullPackets N k (J : Set _) :=
  Set.union_subset Set.subset_union_left (fun _ hX ↦ Or.inr hX.1)

/-- Two elements of $\tilde{C}(N, k)$ share an affine $k$-packet. -/
@[expose] def AffSharePacket (N k : ℕ) (u v : AffineKSubset N k) : Prop :=
  ∃ X : AffineKSubset N (k + 1), u ∈ affinePacket N k X ∧ v ∈ affinePacket N k X
theorem affSharePacket_def (N k : ℕ) (u v : AffineKSubset N k) : AffSharePacket N k u v =
    (∃ X : AffineKSubset N (k + 1), u ∈ affinePacket N k X ∧ v ∈ affinePacket N k X) := rfl
theorem affSharePacket_symm {N k : ℕ} {u v : AffineKSubset N k}
    (h : AffSharePacket N k u v) : AffSharePacket N k v u := let ⟨X, hu, hv⟩ := h; ⟨X, hv, hu⟩

/-- Adjacent transposition of two elements of `J` sharing no affine $k$-packet. -/
@[expose] def AffAdmOrder.swapAdj {N k : ℕ} {J : Finset (AffineKSubset N k)}
    (ρ : AffAdmOrder N k J) {pre suf : List (AffineKSubset N k)}
    {a b : AffineKSubset N k} (hsplit : ρ.toFinsetOrder.toList = pre ++ [a, b] ++ suf)
    (hns : ¬ AffSharePacket N k a b) : AffAdmOrder N k J :=
  have hinv : ∀ {X}, ∀ {u v}, u ∈ affinePacket N k X → v ∈ affinePacket N k X →
      ((ρ.toFinsetOrder.swapAdj hsplit).lt u v ↔ ρ.lt u v) := fun {X} {u v} hu hv ↦ by
    rw [ρ.toFinsetOrder.lt_swapAdj_iff hsplit]
    have h1 : ¬ (u = a ∧ v = b) := fun ⟨rfl, rfl⟩ ↦ hns ⟨X, hu, hv⟩
    have h2 : ¬ (u = b ∧ v = a) := fun ⟨rfl, rfl⟩ ↦ hns ⟨X, hv, hu⟩
    tauto
  { toFinsetOrder := ρ.toFinsetOrder.swapAdj hsplit
    admissible :=
      ⟨fun _ hXs _ _ hu hv _ _ huv ↦ (hinv hv hu).mpr (ρ.admissible.1 _ hXs hu hv ‹_› ‹_› huv),
       fun _ hXp _ _ hu hv _ _ huv ↦
         (hinv hu hv).mpr (ρ.admissible.2.1 _ hXp hu hv ‹_› ‹_› huv),
       fun _ hXF ↦ (ρ.admissible.2.2 _ hXF).elim
         (fun h ↦ Or.inl fun _ _ hu hv huv ↦ (hinv hu hv).mpr (h hu hv huv))
         (fun h ↦ Or.inr fun _ _ hu hv huv ↦ (hinv hv hu).mpr (h hu hv huv))⟩ }

@[simp] theorem AffAdmOrder.swapAdj_toList {N k : ℕ} {J : Finset (AffineKSubset N k)}
    (ρ : AffAdmOrder N k J) {pre suf : List (AffineKSubset N k)}
    {a b : AffineKSubset N k} (hsplit : ρ.toFinsetOrder.toList = pre ++ [a, b] ++ suf)
    (hns : ¬ AffSharePacket N k a b) :
    (ρ.swapAdj hsplit hns).toFinsetOrder.toList = pre ++ [b, a] ++ suf := rfl

/-- Single affine elementary equivalence: adjacent swap of elements sharing no $k$-packet. -/
@[expose] def AffElemEquivOne {N k : ℕ} {J : Finset (AffineKSubset N k)}
    (ρ₁ ρ₂ : AffAdmOrder N k J) : Prop :=
  ∃ pre suf a b, ρ₁.toFinsetOrder.toList = pre ++ [a, b] ++ suf ∧
    ρ₂.toFinsetOrder.toList = pre ++ [b, a] ++ suf ∧ ¬ AffSharePacket N k a b
theorem affElemEquivOne_def {N k : ℕ} {J : Finset (AffineKSubset N k)}
    (ρ₁ ρ₂ : AffAdmOrder N k J) : AffElemEquivOne ρ₁ ρ₂ =
      (∃ pre suf a b, ρ₁.toFinsetOrder.toList = pre ++ [a, b] ++ suf ∧
        ρ₂.toFinsetOrder.toList = pre ++ [b, a] ++ suf ∧ ¬ AffSharePacket N k a b) := rfl
theorem affElemEquivOne_symm {N k : ℕ} {J : Finset (AffineKSubset N k)}
    {ρ₁ ρ₂ : AffAdmOrder N k J} (h : AffElemEquivOne ρ₁ ρ₂) : AffElemEquivOne ρ₂ ρ₁ :=
  let ⟨p, s, a, b, h1, h2, hn⟩ := h; ⟨p, s, b, a, h2, h1, fun hs ↦ hn (affSharePacket_symm hs)⟩

/-- Affine elementary equivalence relation generated by `AffElemEquivOne`. -/
@[expose] def AffElemEquiv {N k : ℕ} {J : Finset (AffineKSubset N k)} :
    AffAdmOrder N k J → AffAdmOrder N k J → Prop := Relation.ReflTransGen AffElemEquivOne
theorem affElemEquiv_def {N k : ℕ} {J : Finset (AffineKSubset N k)} :
    (AffElemEquiv (N := N) (k := k) (J := J)) = Relation.ReflTransGen AffElemEquivOne := rfl
theorem affElemEquiv_refl {N k : ℕ} {J : Finset (AffineKSubset N k)}
    (ρ : AffAdmOrder N k J) : AffElemEquiv ρ ρ := Relation.ReflTransGen.refl
theorem affElemEquiv_symm {N k : ℕ} {J : Finset (AffineKSubset N k)}
    {ρ₁ ρ₂ : AffAdmOrder N k J} (h : AffElemEquiv ρ₁ ρ₂) : AffElemEquiv ρ₂ ρ₁ := by
  induction h with
  | refl => exact affElemEquiv_refl _
  | tail _ hstep ih => exact (Relation.ReflTransGen.single (affElemEquivOne_symm hstep)).trans ih
theorem affElemEquiv_trans {N k : ℕ} {J : Finset (AffineKSubset N k)}
    {ρ₁ ρ₂ ρ₃ : AffAdmOrder N k J} (h1 : AffElemEquiv ρ₁ ρ₂) (h2 : AffElemEquiv ρ₂ ρ₃) :
    AffElemEquiv ρ₁ ρ₃ := Relation.ReflTransGen.trans h1 h2

theorem affOrderInvSet_eq_of_affElemEquivOne {N k : ℕ} {J : Finset (AffineKSubset N k)}
    {ρ₁ ρ₂ : AffAdmOrder N k J} (h : AffElemEquivOne ρ₁ ρ₂) :
    affOrderInvSet ρ₁ = affOrderInvSet ρ₂ := by
  obtain ⟨pre, suf, a, b, h1, h2, hns⟩ := h
  have h2' : ρ₂.toFinsetOrder = ρ₁.toFinsetOrder.swapAdj h1 := HigherBruhat.FinsetOrder.ext h2
  have hlt {X u v} (hu : u ∈ affinePacket N k X) (hv : v ∈ affinePacket N k X) :
      ρ₂.lt u v ↔ ρ₁.lt u v := by
    change ρ₂.toFinsetOrder.lt u v ↔ ρ₁.toFinsetOrder.lt u v
    rw [h2', ρ₁.toFinsetOrder.lt_swapAdj_iff h1]
    have h1n : ¬ (u = a ∧ v = b) := fun ⟨rfl, rfl⟩ ↦ hns ⟨X, hu, hv⟩
    have h2n : ¬ (u = b ∧ v = a) := fun ⟨rfl, rfl⟩ ↦ hns ⟨X, hv, hu⟩; tauto
  ext X; simp only [affOrderInvSet_def, Set.mem_union, Set.mem_ofPred_eq]
  exact or_congr_right (and_congr_right fun _ ↦
    ⟨fun ha u v hu hv huv ↦ (hlt hv hu).mpr (ha hu hv huv),
     fun ha u v hu hv huv ↦ (hlt hv hu).mp (ha hu hv huv)⟩)
theorem affOrderInvSet_eq_of_affElemEquiv {N k : ℕ} {J : Finset (AffineKSubset N k)}
    {ρ₁ ρ₂ : AffAdmOrder N k J} (h : AffElemEquiv ρ₁ ρ₂) :
    affOrderInvSet ρ₁ = affOrderInvSet ρ₂ := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (affOrderInvSet_eq_of_affElemEquivOne h)

/-- Setoid of affine elementary equivalence on `AffAdmOrder N k J`. -/
@[expose] def affElemEquivSetoid (N k : ℕ) (J : Finset (AffineKSubset N k)) :
    Setoid (AffAdmOrder N k J) :=
  ⟨AffElemEquiv, ⟨affElemEquiv_refl, affElemEquiv_symm, affElemEquiv_trans⟩⟩

/-- Quotient of affine admissible $k$-orders on $J$ modulo elementary equivalence. -/
@[expose] def AffAdmOrderQ (N k : ℕ) (J : Finset (AffineKSubset N k)) : Type :=
  Quotient (affElemEquivSetoid N k J)

/-- Inversion set descended to `AffAdmOrderQ N k J`. -/
def affOrderInvSetQ {N k : ℕ} {J : Finset (AffineKSubset N k)} :
    AffAdmOrderQ N k J → Set (AffineKSubset N (k + 1)) :=
  Quotient.lift affOrderInvSet
    (fun _ _ (h : AffElemEquiv _ _) ↦ affOrderInvSet_eq_of_affElemEquiv h)

@[simp] theorem affOrderInvSetQ_mk {N k : ℕ} {J : Finset (AffineKSubset N k)}
    (ρ : AffAdmOrder N k J) :
    affOrderInvSetQ (Quotient.mk (affElemEquivSetoid N k J) ρ) = affOrderInvSet ρ := by
  dsimp only [affOrderInvSetQ]; exact Quotient.lift_mk _ _ ρ

theorem affSuffixPackets_subset_affOrderInvSetQ {N k : ℕ} {J : Finset (AffineKSubset N k)}
    (r : AffAdmOrderQ N k J) : affSuffixPackets N k (J : Set _) ⊆ affOrderInvSetQ r :=
  Quotient.inductionOn r affSuffixPackets_subset_affOrderInvSet

theorem affOrderInvSetQ_subset_union {N k : ℕ} {J : Finset (AffineKSubset N k)}
    (r : AffAdmOrderQ N k J) :
    affOrderInvSetQ r ⊆ affSuffixPackets N k (J : Set _) ∪ affFullPackets N k (J : Set _) :=
  Quotient.inductionOn r affOrderInvSet_subset_union

private noncomputable def affDiscordCount {N k : ℕ} {J : Finset (AffineKSubset N k)}
    (f₁ f₂ : HigherBruhat.FinsetOrder J) : ℕ := by
  classical exact ((J ×ˢ J).filter fun p ↦ f₁.lt p.1 p.2 ∧ f₂.lt p.2 p.1).card

private lemma affDiscordCount_swapAdj_lt {N k : ℕ} {J : Finset (AffineKSubset N k)}
    {f₁ f₂ : HigherBruhat.FinsetOrder J} {pre suf : List (AffineKSubset N k)}
    {a b : AffineKSubset N k} (hsplit : f₁.toList = pre ++ [a, b] ++ suf) (hba : f₂.lt b a) :
    affDiscordCount (f₁.swapAdj hsplit) f₂ < affDiscordCount f₁ f₂ := by
  classical
  refine Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨fun ⟨u, v⟩ hp ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    rcases (f₁.lt_swapAdj_iff hsplit (x := u) (y := v)).mp hp.2.1 with ⟨huv, _⟩ | ⟨rfl, rfl⟩
    · exact ⟨hp.1, huv, hp.2.2⟩
    · exact absurd hp.2.2 (f₂.lt_asymm hba)
  · have hab : f₁.lt a b := ⟨pre.length, pre.length + 1, by simp [hsplit], by simp [hsplit],
      by omega, by simp [hsplit], by simp [hsplit]⟩
    have hm : (a, b) ∈ (J ×ˢ J).filter fun p ↦ f₁.lt p.1 p.2 ∧ f₂.lt p.2 p.1 := by
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨(f₁.mem_toList_iff a).mp (by rw [hsplit]; simp),
        (f₁.mem_toList_iff b).mp (by rw [hsplit]; simp)⟩, hab, hba⟩
    rw [← heq, Finset.mem_filter] at hm
    rcases (f₁.lt_swapAdj_iff hsplit (x := a) (y := b)).mp hm.2.1 with ⟨_, hnot⟩ | ⟨rfl, _⟩
    · exact hnot ⟨rfl, rfl⟩
    · exact f₁.lt_irrefl a hab

private def AffSwapStep (N k : ℕ) {J : Finset (AffineKSubset N k)}
    (f₁ f₂ : HigherBruhat.FinsetOrder J) : Prop :=
  ∃ pre suf a b, f₁.toList = pre ++ [a, b] ++ suf ∧ f₂.toList = pre ++ [b, a] ++ suf ∧
    ¬ AffSharePacket N k a b

private def AffSwapEquiv (N k : ℕ) {J : Finset (AffineKSubset N k)} :
    HigherBruhat.FinsetOrder J → HigherBruhat.FinsetOrder J → Prop :=
  Relation.ReflTransGen (AffSwapStep N k)

private lemma affSwapEquiv_of_sharePacket {N k : ℕ} {J : Finset (AffineKSubset N k)}
    {f₁ f₂ : HigherBruhat.FinsetOrder J}
    (h : ∀ ⦃a b⦄, a ∈ J → b ∈ J → AffSharePacket N k a b → (f₁.lt a b ↔ f₂.lt a b)) :
    AffSwapEquiv N k f₁ f₂ := by
  suffices hs : ∀ n : ℕ, ∀ g : HigherBruhat.FinsetOrder J, affDiscordCount g f₂ = n →
      (∀ ⦃a b⦄, a ∈ J → b ∈ J → AffSharePacket N k a b → (g.lt a b ↔ f₂.lt a b)) →
      AffSwapEquiv N k g f₂ from hs (affDiscordCount f₁ f₂) f₁ rfl h
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro g hn hg; by_cases heq : g = f₂
    · subst heq; exact Relation.ReflTransGen.refl
    · obtain ⟨pre, suf, a, b, hsplit, hba⟩ := g.exists_adj_discord_of_ne heq
      have haJ := (g.mem_toList_iff a).mp (by rw [hsplit]; simp)
      have hbJ := (g.mem_toList_iff b).mp (by rw [hsplit]; simp)
      have hab : g.lt a b := ⟨pre.length, pre.length + 1, by simp [hsplit], by simp [hsplit],
        by omega, by simp [hsplit], by simp [hsplit]⟩
      have hns : ¬ AffSharePacket N k a b :=
        fun hsh ↦ f₂.lt_asymm ((hg haJ hbJ hsh).mp hab) hba
      let g' := g.swapAdj hsplit
      have hg' : ∀ ⦃u v⦄, u ∈ J → v ∈ J → AffSharePacket N k u v →
          (g'.lt u v ↔ f₂.lt u v) := fun {u v} hu hv huv ↦ by
        change (g.swapAdj hsplit).lt u v ↔ f₂.lt u v
        rw [g.lt_swapAdj_iff hsplit, ← hg hu hv huv]
        have h1 : ¬ (u = a ∧ v = b) := fun ⟨rfl, rfl⟩ ↦ hns huv
        have h2 : ¬ (u = b ∧ v = a) := fun ⟨rfl, rfl⟩ ↦ hns (affSharePacket_symm huv)
        tauto
      exact Relation.ReflTransGen.head ⟨pre, suf, a, b, hsplit, rfl, hns⟩
        (ih _ (hn ▸ affDiscordCount_swapAdj_lt hsplit hba) g' rfl hg')

private lemma exists_affAdmOrder_of_swapEquiv {N k : ℕ} {J : Finset (AffineKSubset N k)}
    {f₁ f₂ : HigherBruhat.FinsetOrder J} (h : AffSwapEquiv N k f₁ f₂) :
    ∀ ρ₁ : AffAdmOrder N k J, ρ₁.toFinsetOrder = f₁ →
      ∃ ρ₂ : AffAdmOrder N k J, AffElemEquiv ρ₁ ρ₂ ∧ ρ₂.toFinsetOrder = f₂ := by
  induction h with
  | refl => intro ρ₁ h1; exact ⟨ρ₁, affElemEquiv_refl _, h1⟩
  | @tail _ _ _ hbc ih =>
    intro ρ₁ h1; obtain ⟨ρb, heq, hgb⟩ := ih ρ₁ h1
    obtain ⟨pre, suf, x, y, hb, hc, hns⟩ := hbc
    have hsp : ρb.toFinsetOrder.toList = pre ++ [x, y] ++ suf :=
      (congrArg HigherBruhat.FinsetOrder.toList hgb).trans hb
    exact ⟨ρb.swapAdj hsp hns, affElemEquiv_trans heq
      (Relation.ReflTransGen.single ⟨pre, suf, x, y, hsp, rfl, hns⟩),
      HigherBruhat.FinsetOrder.ext hc.symm⟩

private lemma lt_iff_of_sharePacket_aff {N k : ℕ} (hk : 2 ≤ k) {J : Finset (AffineKSubset N k)}
    (hJ : AffIsRealizable N k J) (ρ₁ ρ₂ : AffAdmOrder N k J)
    (hinv : affOrderInvSet ρ₁ = affOrderInvSet ρ₂) :
    ∀ ⦃u v⦄, u ∈ J → v ∈ J → AffSharePacket N k u v → (ρ₁.lt u v ↔ ρ₂.lt u v) := by
  intro u v huJ hvJ ⟨X, huX, hvX⟩
  by_cases huv : u = v
  · subst huv; exact iff_of_false (ρ₁.lt_irrefl u) (ρ₂.lt_irrefl u)
  obtain ⟨_, _, htot⟩ := affinePacketLexLt_isStrictTotalOn hk
    ⟨u, huX, (affIsRealizable_iff.mp hJ).1 u huJ⟩
  rcases affPacket_mem_cases hJ X with hXp | hXs | hXF | hX0
  · rcases htot u huX v hvX huv with h | h
    · exact ⟨fun _ ↦ ρ₂.admissible.2.1 X hXp huX hvX huJ hvJ h,
        fun _ ↦ ρ₁.admissible.2.1 X hXp huX hvX huJ hvJ h⟩
    · exact iff_of_false (ρ₁.lt_asymm (ρ₁.admissible.2.1 X hXp hvX huX hvJ huJ h))
        (ρ₂.lt_asymm (ρ₂.admissible.2.1 X hXp hvX huX hvJ huJ h))
  · rcases htot v hvX u huX (Ne.symm huv) with h | h
    · exact ⟨fun _ ↦ ρ₂.admissible.1 X hXs hvX huX hvJ huJ h,
        fun _ ↦ ρ₁.admissible.1 X hXs hvX huX hvJ huJ h⟩
    · exact iff_of_false (ρ₁.lt_asymm (ρ₁.admissible.1 X hXs huX hvX huJ hvJ h))
        (ρ₂.lt_asymm (ρ₂.admissible.1 X hXs huX hvX huJ hvJ h))
  · have hXns : X ∉ affSuffixPackets N k (J : Set _) :=
      Set.disjoint_left.mp (disjoint_affFull_affSuffix (N := N) (k := k) (J : Set _)) hXF
    have hmem_iff (ρ : AffAdmOrder N k J) : X ∈ affOrderInvSet ρ ↔
        ∀ ⦃a b⦄, a ∈ affinePacket N k X → b ∈ affinePacket N k X →
          affinePacketLexLt N k X a b → ρ.lt b a := by
      simp only [affOrderInvSet_def, Set.mem_union, Set.mem_ofPred_eq, hXns, false_or, hXF,
        true_and]
    have hnot_iff (ρ : AffAdmOrder N k J) : X ∉ affOrderInvSet ρ ↔
        ∀ ⦃a b⦄, a ∈ affinePacket N k X → b ∈ affinePacket N k X →
          affinePacketLexLt N k X a b → ρ.lt a b := by
      rw [hmem_iff ρ]
      refine ⟨fun hnot ↦ (ρ.admissible.2.2 X hXF).resolve_right hnot, fun hlex hanti ↦ ?_⟩
      rcases htot u huX v hvX huv with h | h
      · exact ρ.lt_asymm (hlex huX hvX h) (hanti huX hvX h)
      · exact ρ.lt_asymm (hlex hvX huX h) (hanti hvX huX h)
    by_cases hmem : X ∈ affOrderInvSet ρ₁
    · have hmem₂ : X ∈ affOrderInvSet ρ₂ := hinv ▸ hmem
      have ha₁ := (hmem_iff ρ₁).mp hmem
      have ha₂ := (hmem_iff ρ₂).mp hmem₂
      rcases htot v hvX u huX (Ne.symm huv) with h | h
      · exact ⟨fun _ ↦ ha₂ hvX huX h, fun _ ↦ ha₁ hvX huX h⟩
      · exact iff_of_false (ρ₁.lt_asymm (ha₁ huX hvX h)) (ρ₂.lt_asymm (ha₂ huX hvX h))
    · have hmem₂ : X ∉ affOrderInvSet ρ₂ := fun hm ↦ hmem (hinv.symm ▸ hm)
      have hl₁ := (hnot_iff ρ₁).mp hmem
      have hl₂ := (hnot_iff ρ₂).mp hmem₂
      rcases htot u huX v hvX huv with h | h
      · exact ⟨fun _ ↦ hl₂ huX hvX h, fun _ ↦ hl₁ huX hvX h⟩
      · exact iff_of_false (ρ₁.lt_asymm (hl₁ hvX huX h)) (ρ₂.lt_asymm (hl₂ hvX huX h))
  · exact absurd huJ (Set.disjoint_left.mp hX0 huX)

/-- For $k \ge 2$ and realizable $J$, two affine admissible orders are elementary equivalent iff
their inversion sets coincide. -/
theorem affElemEquiv_iff_affOrderInvSet_eq {N k : ℕ} (hk : 2 ≤ k)
    {J : Finset (AffineKSubset N k)} (hJ : AffIsRealizable N k J)
    {ρ₁ ρ₂ : AffAdmOrder N k J} : AffElemEquiv ρ₁ ρ₂ ↔ affOrderInvSet ρ₁ = affOrderInvSet ρ₂ := by
  refine ⟨affOrderInvSet_eq_of_affElemEquiv, fun hinv ↦ ?_⟩
  obtain ⟨ρ₂', heq, hto⟩ := exists_affAdmOrder_of_swapEquiv
    (affSwapEquiv_of_sharePacket (lt_iff_of_sharePacket_aff hk hJ ρ₁ ρ₂ hinv)) ρ₁ rfl
  rwa [AffAdmOrder.ext hto] at heq

/-- For $k \ge 2$ and realizable $J$, `affOrderInvSetQ` is injective on `AffAdmOrderQ N k J`. -/
theorem affOrderInvSetQ_injective {N k : ℕ} (hk : 2 ≤ k)
    {J : Finset (AffineKSubset N k)} (hJ : AffIsRealizable N k J) :
    Function.Injective (affOrderInvSetQ (N := N) (k := k) (J := J)) :=
  fun r₁ r₂ heq ↦ Quotient.inductionOn₂ r₁ r₂
    (fun _ _ h ↦ Quotient.sound ((affElemEquiv_iff_affOrderInvSet_eq hk hJ).mpr h)) heq

/-- Full packets $X \in J_F$ whose elements form a contiguous interval in `ρ`. -/
@[expose] def affFlippablePackets {N k : ℕ} {J : Finset (AffineKSubset N k)}
    (ρ : AffAdmOrder N k J) : Set (AffineKSubset N (k + 1)) :=
  { X ∈ affFullPackets N k (J : Set _) | ρ.toFinsetOrder.IsInterval (affinePacket N k X) }
theorem affFlippablePackets_def {N k : ℕ} {J : Finset (AffineKSubset N k)}
    (ρ : AffAdmOrder N k J) : affFlippablePackets ρ = { X ∈ affFullPackets N k (J : Set _) |
      ρ.toFinsetOrder.IsInterval (affinePacket N k X) } := rfl
@[simp] theorem mem_affFlippablePackets {N k : ℕ} {J : Finset (AffineKSubset N k)}
    {ρ : AffAdmOrder N k J} {X : AffineKSubset N (k + 1)} : X ∈ affFlippablePackets ρ ↔
      X ∈ affFullPackets N k (J : Set _) ∧
        ρ.toFinsetOrder.IsInterval (affinePacket N k X) := Iff.rfl

private lemma not_both_mem_affinePacket_of_ne {N k : ℕ} (hk : 2 ≤ k)
    {X Y : AffineKSubset N (k + 1)} (hXY : Y ≠ X)
    (hXnd : (affinePacket N k X : Set (AffineKSubset N k)) ∩ affineDegenerate N k = ∅)
    {u v : AffineKSubset N k} (huv : u ≠ v) (huX : u ∈ affinePacket N k X)
    (hvX : v ∈ affinePacket N k X) : ¬ (u ∈ affinePacket N k Y ∧ v ∈ affinePacket N k Y) := by
  rintro ⟨huY, hvY⟩
  induction X using affineKSubset_ind with | h S =>
    induction Y using affineKSubset_ind with | h T =>
      obtain ⟨x₁, hx₁, hu_eq⟩ := mem_affinePacket_mk_iff.mp huX
      obtain ⟨x₂, hx₂, hv_eq⟩ := mem_affinePacket_mk_iff.mp hvX
      obtain ⟨y₁, hy₁, hu_eq'⟩ := mem_affinePacket_mk_iff.mp huY
      obtain ⟨y₂, hy₂, hv_eq'⟩ := mem_affinePacket_mk_iff.mp hvY
      have hxne : x₁ ≠ x₂ := fun h ↦ huv (by subst h; exact hu_eq.symm.trans hv_eq)
      obtain ⟨c₁, hc₁⟩ := mkAffineKSubset_eq_iff.mp (hu_eq'.trans hu_eq.symm)
      let T' : intKSubsets (k + 1) := ⟨diagShift N c₁ T.1, (card_diagShift N c₁ T.1).trans T.2⟩
      let A := (eraseSub S hx₁).1
      have hT'_eq : T'.1.erase (y₁ + c₁ * N) = A := by
        rw [eraseSub_coe] at hc₁; dsimp [T']; rwa [← diagShift_erase]
      have hy₁' : y₁ + c₁ * N ∈ T'.1 := mem_diagShift_iff.mpr ⟨y₁, hy₁, rfl⟩
      have hy₂' : y₂ + c₁ * N ∈ T'.1 := mem_diagShift_iff.mpr ⟨y₂, hy₂, rfl⟩
      have hyne' : y₁ + c₁ * N ≠ y₂ + c₁ * N := fun h ↦ by
        have h12 : y₁ = y₂ := add_right_cancel h; subst h12; exact huv (hu_eq'.symm.trans hv_eq')
      have hv_T' : mkAffineKSubset N (eraseSub T' hy₂') = v := by
        rw [← hv_eq']; refine mkAffineKSubset_eq_iff.mpr ⟨-c₁, by
          rw [eraseSub_coe, eraseSub_coe]; dsimp [T']
          rw [← diagShift_erase, diagShift_add, add_neg_cancel, diagShift_zero]⟩
      obtain ⟨c, hc⟩ := mkAffineKSubset_eq_iff.mp (hv_eq.trans hv_T'.symm)
      have hx₁_nA : x₁ ∉ A := Finset.notMem_erase x₁ S.1
      rw [show (eraseSub S hx₂).1 = insert x₁ (A.erase x₂) from by
          ext z; by_cases hzx : z = x₁ <;>
            simp [eraseSub_coe, A, Finset.mem_erase, Finset.mem_insert, hzx, hx₁, hxne],
        show (eraseSub T' hy₂').1 = insert (y₁ + c₁ * N) (A.erase (y₂ + c₁ * N)) from by
          ext z; by_cases hzy : z = y₁ + c₁ * N <;>
            simp [eraseSub_coe, ← hT'_eq, Finset.mem_erase, Finset.mem_insert,
              hzy, hy₁', hyne']] at hc
      have hcN0 : c * (N : ℤ) ≠ 0 := fun hd0 ↦ by
        rw [show diagShift N c (insert x₁ (A.erase x₂)) = insert x₁ (A.erase x₂) from by
          ext z; simp [mem_diagShift_iff, hd0]] at hc
        rcases Finset.mem_insert.mp (hc ▸ Finset.mem_insert_self _ _) with heq | hin
        · exact hXY ((mkAffineKSubset_diagShift N c₁ T).symm.trans
            (mkAffineKSubset_eq_iff.mpr ⟨0, by
              rw [diagShift_zero, ← Finset.insert_erase hy₁', hT'_eq, ← heq]
              dsimp [A]; exact Finset.insert_erase hx₁⟩))
        · exact hx₁_nA (Finset.erase_subset _ _ hin)
      by_cases hex : ∃ b ∈ A.erase x₂, b + c * N ∈ A
      · obtain ⟨b, hb, hbA⟩ := hex
        exact Set.eq_empty_iff_forall_notMem.mp hXnd u
          ⟨huX, hu_eq ▸ mem_affineDegenerate_mk_iff.mpr
            ⟨b, Finset.erase_subset _ _ hb, b + c * N, hbA, by omega,
              by simp [Int.ModEq, Int.add_mul_emod_self_right]⟩⟩
      · push Not at hex
        have hmap_y1 : ∀ b ∈ A.erase x₂, b + c * N = y₁ + c₁ * N := fun b hb ↦
          (Finset.mem_insert.mp (hc ▸ mem_diagShift_iff.mpr
            ⟨b, Finset.mem_insert_of_mem hb, rfl⟩)).elim id fun h ↦
              absurd (Finset.erase_subset _ _ h) (hex b hb)
        have hcard_le : (A.erase x₂).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
          add_right_cancel ((hmap_y1 a ha).trans (hmap_y1 b hb).symm)
        have hcard_er : (A.erase x₂).card = k - 1 := by
          have hx₂A : x₂ ∈ A := by
            dsimp [A]; exact Finset.mem_erase.mpr ⟨hxne.symm, hx₂⟩
          rw [Finset.card_erase_of_mem hx₂A, show A.card = k from (eraseSub S hx₁).2]
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (A.erase x₂).card)
        rcases Finset.mem_insert.mp (hc ▸ mem_diagShift_iff.mpr
            ⟨x₁, Finset.mem_insert_self _ _, rfl⟩) with heq | hx1_A
        · exact hx₁_nA (add_right_cancel (heq.trans (hmap_y1 b hb).symm) ▸
            Finset.erase_subset _ _ hb)
        · have hx1c : x₁ + c * N ∈ S.1 := (Finset.insert_erase hx₁).symm ▸
            Finset.mem_insert_of_mem (Finset.erase_subset _ _ hx1_A)
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by
            have h1 : (S.1.erase x₁).card = k := by rw [Finset.card_erase_of_mem hx₁, S.2]; omega
            have := Finset.pred_card_le_card_erase (s := S.1.erase x₁) (a := x₁ + c * N); omega
            : 0 < ((S.1.erase x₁).erase (x₁ + c * N)).card)
          have hzc := Finset.mem_erase.mp hz
          exact Set.eq_empty_iff_forall_notMem.mp hXnd _
            ⟨mem_affinePacket_mk_iff.mpr ⟨z, (Finset.mem_erase.mp hzc.2).2, rfl⟩,
              mem_affineDegenerate_mk_iff.mpr ⟨x₁, Finset.mem_erase.mpr
                ⟨(Finset.mem_erase.mp hzc.2).1.symm, hx₁⟩, x₁ + c * N, Finset.mem_erase.mpr
                ⟨hzc.1.symm, hx1c⟩, by omega, by simp [Int.ModEq, Int.add_mul_emod_self_right]⟩⟩

private noncomputable def affFlipIntervalOrder {β : Type*} {S : Finset β}
    (ρ : HigherBruhat.FinsetOrder S) {P : Finset β} (hint : ρ.IsInterval P) :
    HigherBruhat.FinsetOrder S :=
  let r : β → β → Prop := fun u v ↦ (u ∈ P ∧ v ∈ P ∧ ρ.lt v u) ∨ (¬ (u ∈ P ∧ v ∈ P) ∧ ρ.lt u v)
  have hrP {u v} (hn : ¬ (u ∈ P ∧ v ∈ P)) (h : r u v) : ρ.lt u v :=
    h.elim (fun x ↦ absurd ⟨x.1, x.2.1⟩ hn) And.right
  HigherBruhat.FinsetOrder.ofStrictTotalOn S r
    (fun a _ h ↦ h.elim (fun ⟨_, _, h⟩ ↦ ρ.lt_irrefl a h) (fun ⟨_, h⟩ ↦ ρ.lt_irrefl a h))
    (fun a ha b _ c hc hab hbc ↦ by
      by_cases hac : a ∈ P ∧ c ∈ P
      · by_cases hbP : b ∈ P
        · exact Or.inl ⟨hac.1, hac.2,
            ρ.lt_trans (hbc.elim (·.2.2) fun h ↦ absurd ⟨hbP, hac.2⟩ h.1)
              (hab.elim (·.2.2) fun h ↦ absurd ⟨hac.1, hbP⟩ h.1)⟩
        · exact absurd (hint hac.1 hac.2
            (hrP (fun h ↦ hbP h.2) hab) (hrP (fun h ↦ hbP h.1) hbc)) hbP
      · refine Or.inr ⟨hac, ?_⟩; by_cases hbP : b ∈ P
        · by_contra hnc; rcases ρ.lt_trichotomous ha hc with hlt | rfl | hgt
          · exact hnc hlt
          · exact by_cases (fun haP : a ∈ P ↦ hac ⟨haP, haP⟩) fun haP ↦ ρ.lt_irrefl a
              (ρ.lt_trans (hrP (fun h ↦ haP h.1) hab) (hrP (fun h ↦ haP h.2) hbc))
          · exact by_cases (fun haP : a ∈ P ↦ have hcP : c ∉ P := fun h ↦ hac ⟨haP, h⟩
              hcP (hint hbP haP (hrP (fun h ↦ hcP h.2) hbc) hgt)) fun haP ↦ by_cases
              (fun hcP : c ∈ P ↦ haP (hint hcP hbP hgt (hrP (fun h ↦ haP h.1) hab))) fun hcP ↦
              ρ.lt_asymm hgt (ρ.lt_trans (hrP (fun h ↦ haP h.1) hab) (hrP (fun h ↦ hcP h.2) hbc))
        · exact ρ.lt_trans (hrP (fun h ↦ hbP h.2) hab) (hrP (fun h ↦ hbP h.1) hbc))
    (fun a ha b hb hne ↦ by
      by_cases hab : a ∈ P ∧ b ∈ P
      · rcases ρ.lt_trichotomous hb ha with h | heq | h
        · exact Or.inl (Or.inl ⟨hab.1, hab.2, h⟩)
        · exact absurd heq.symm hne
        · exact Or.inr (Or.inl ⟨hab.2, hab.1, h⟩)
      · rcases ρ.lt_trichotomous ha hb with h | rfl | h
        · exact Or.inl (Or.inr ⟨hab, h⟩)
        · exact absurd rfl hne
        · exact Or.inr (Or.inr ⟨fun ⟨hbP, haP⟩ ↦ hab ⟨haP, hbP⟩, h⟩))

private lemma lt_affFlipIntervalOrder_iff {β : Type*} {S : Finset β}
    (ρ : HigherBruhat.FinsetOrder S) {P : Finset β} (hint : ρ.IsInterval P) {u v : β} :
    (affFlipIntervalOrder ρ hint).lt u v ↔
      (u ∈ P ∧ v ∈ P ∧ ρ.lt v u) ∨ (¬ (u ∈ P ∧ v ∈ P) ∧ ρ.lt u v) := by
  dsimp only [affFlipIntervalOrder]; rw [HigherBruhat.FinsetOrder.lt_ofStrictTotalOn_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ h.elim
    (fun ⟨hu, hv, hvu⟩ ↦ ⟨hvu.mem_right, hvu.mem_left, Or.inl ⟨hu, hv, hvu⟩⟩)
    (fun ⟨hn, huv⟩ ↦ ⟨huv.mem_left, huv.mem_right, Or.inr ⟨hn, huv⟩⟩)⟩

/-- Affine packet flip reversing `ρ` on a contiguous full packet `P_X` (for $k \ge 2$ and
realizable $J$). -/
noncomputable def affPacketFlip {N k : ℕ} (hk : 2 ≤ k) {J : Finset (AffineKSubset N k)}
    (hJ : AffIsRealizable N k J) (ρ : AffAdmOrder N k J) {X : AffineKSubset N (k + 1)}
    (hX : X ∈ affFlippablePackets ρ) : AffAdmOrder N k J := by
  classical
  let fo := affFlipIntervalOrder ρ.toFinsetOrder hX.2
  have hlt_iff {u v} := lt_affFlipIntervalOrder_iff ρ.toFinsetOrder hX.2 (u := u) (v := v)
  have hXnd : (affinePacket N k X : Set (AffineKSubset N k)) ∩ affineDegenerate N k = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ (affIsRealizable_iff.mp hJ).1 u (hX.1 hu.1) hu.2
  have hlt_ne {Y} (hYX : Y ≠ X) {u v} (huY : u ∈ affinePacket N k Y)
      (hvY : v ∈ affinePacket N k Y) (huv : u ≠ v) : fo.lt u v ↔ ρ.lt u v := by
    rw [hlt_iff]
    have : ¬ (u ∈ affinePacket N k X ∧ v ∈ affinePacket N k X) := fun ⟨huX, hvX⟩ ↦
      not_both_mem_affinePacket_of_ne hk hYX hXnd huv huX hvX ⟨huY, hvY⟩; tauto
  have hirr_lex {Y u v} (huJ : u ∈ J) (huv : affinePacketLexLt N k Y u v) : u ≠ v := by
    rintro rfl; induction Y using affineKSubset_ind with | h S =>
      obtain ⟨x, hx, _, _, _, heqx, _⟩ := (affinePacketLexLt_mk_iff S _ _).mp huv
      have hm := mem_affinePacket_mk_iff.mpr ⟨x, hx, heqx⟩
      exact (affinePacketLexLt_isStrictTotalOn hk
        ⟨_, hm, (affIsRealizable_iff.mp hJ).1 _ huJ⟩).1 _ hm huv
  refine ⟨fo,
    fun Y hYs u v huY hvY huJ _ huv ↦ (hlt_ne (by
      rintro rfl; obtain ⟨_, hwP, hwJ⟩ := hYs.2.1; exact hwJ (hX.1 hwP))
      hvY huY (hirr_lex huJ huv).symm).mpr (ρ.admissible.1 Y hYs huY hvY huJ ‹_› huv),
    fun Y hYp u v huY hvY huJ _ huv ↦ (hlt_ne (by
      rintro rfl; obtain ⟨_, hwP, hwJ⟩ := hYp.2.1; exact hwJ (hX.1 hwP))
      huY hvY (hirr_lex huJ huv)).mpr (ρ.admissible.2.1 Y hYp huY hvY huJ ‹_› huv),
    fun Y hYF ↦ by
      by_cases hYX : Y = X
      · subst hYX; exact (ρ.admissible.2.2 Y hYF).elim
          (fun h ↦ Or.inr fun u v hu hv huv ↦ hlt_iff.mpr (Or.inl ⟨hv, hu, h hu hv huv⟩))
          (fun h ↦ Or.inl fun u v hu hv huv ↦ hlt_iff.mpr (Or.inl ⟨hu, hv, h hu hv huv⟩))
      · exact (ρ.admissible.2.2 Y hYF).elim
          (fun h ↦ Or.inl fun u v hu hv huv ↦
            (hlt_ne hYX hu hv (hirr_lex (hYF hu) huv)).mpr (h hu hv huv))
          (fun h ↦ Or.inr fun u v hu hv huv ↦
            (hlt_ne hYX hv hu (hirr_lex (hYF hu) huv).symm).mpr (h hu hv huv))⟩

@[simp] theorem lt_affPacketFlip_iff {N k : ℕ} (hk : 2 ≤ k) {J : Finset (AffineKSubset N k)}
    (hJ : AffIsRealizable N k J) (ρ : AffAdmOrder N k J) {X : AffineKSubset N (k + 1)}
    (hX : X ∈ affFlippablePackets ρ) {u v : AffineKSubset N k} :
    (affPacketFlip hk hJ ρ hX).lt u v ↔
      (u ∈ affinePacket N k X ∧ v ∈ affinePacket N k X ∧ ρ.lt v u) ∨
        (¬ (u ∈ affinePacket N k X ∧ v ∈ affinePacket N k X) ∧ ρ.lt u v) :=
  lt_affFlipIntervalOrder_iff ρ.toFinsetOrder hX.2

theorem affOrderInvSet_affPacketFlip {N k : ℕ} (hk : 2 ≤ k) {J : Finset (AffineKSubset N k)}
    (hJ : AffIsRealizable N k J) (ρ : AffAdmOrder N k J) {X : AffineKSubset N (k + 1)}
    (hX : X ∈ affFlippablePackets ρ) :
    affOrderInvSet (affPacketFlip hk hJ ρ hX) = symmDiff (affOrderInvSet ρ) {X} := by
  have hXnd : (affinePacket N k X : Set (AffineKSubset N k)) ∩ affineDegenerate N k = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ (affIsRealizable_iff.mp hJ).1 u (hX.1 hu.1) hu.2
  have hX_not_suf : X ∉ affSuffixPackets N k (J : Set _) := fun hXs ↦
    let ⟨_, hwP, hwJ⟩ := hXs.2.1; hwJ (hX.1 hwP)
  have hX_pair :
      ∃ u ∈ affinePacket N k X, ∃ v ∈ affinePacket N k X, affinePacketLexLt N k X u v := by
    induction X using affineKSubset_ind with | h S =>
      let ord := S.1.orderIsoOfFin S.2
      exact ⟨_, mem_affinePacket_mk_iff.mpr ⟨_, (ord ⟨1, by omega⟩).2, rfl⟩,
        _, mem_affinePacket_mk_iff.mpr ⟨_, (ord ⟨0, by omega⟩).2, rfl⟩,
        (affinePacketLexLt_mk_iff S _ _).mpr ⟨_, (ord ⟨1, by omega⟩).2, _, (ord ⟨0, by omega⟩).2,
          ord.strictMono (Fin.mk_lt_mk.mpr (by omega)), rfl, rfl⟩⟩
  ext Y; simp only [Set.mem_symmDiff, Set.mem_singleton_iff]
  by_cases hYX : Y = X
  · subst hYX; simp only [hX_not_suf, false_or, affOrderInvSet_def, Set.mem_union,
      Set.mem_ofPred_eq, not_true_eq_false, and_false, true_and]
    refine ⟨fun ⟨_, hanti⟩ hmem ↦ ?_, fun hnot ↦ ⟨hX.1, fun u v hu hv huv ↦ ?_⟩⟩
    · obtain ⟨u, hu, v, hv, huv⟩ := hX_pair
      rcases (lt_affPacketFlip_iff hk hJ ρ hX).mp (hanti hu hv huv) with ⟨_, _, h12⟩ | ⟨hn, _⟩
      · exact ρ.toFinsetOrder.lt_asymm (hmem.2 hu hv huv) h12
      · exact hn ⟨hv, hu⟩
    · exact (lt_affPacketFlip_iff hk hJ ρ hX).mpr (Or.inl ⟨hv, hu,
        (ρ.admissible.2.2 Y hX.1).elim (fun h ↦ h hu hv huv) fun h ↦ absurd ⟨hX.1, h⟩ hnot⟩)
  · simp only [affOrderInvSet_def, Set.mem_union, Set.mem_ofPred_eq, hYX, not_false_eq_true,
      and_true, false_and, or_false]
    refine or_congr_right (and_congr_right fun hYF ↦ ?_)
    have hlt_eq {u v} (hu : u ∈ affinePacket N k Y) (hv : v ∈ affinePacket N k Y)
        (huv : affinePacketLexLt N k Y u v) : (affPacketFlip hk hJ ρ hX).lt v u ↔ ρ.lt v u := by
      rw [lt_affPacketFlip_iff hk hJ ρ hX]
      have hne : v ≠ u := fun heq ↦ by
        subst heq; exact (affinePacketLexLt_isStrictTotalOn hk
          ⟨v, hv, (affIsRealizable_iff.mp hJ).1 v (hYF hv)⟩).1 v hv huv
      have hnb : ¬ (v ∈ affinePacket N k X ∧ u ∈ affinePacket N k X) := fun ⟨hvX, huX⟩ ↦
        not_both_mem_affinePacket_of_ne hk hYX hXnd hne.symm huX hvX ⟨hu, hv⟩; tauto
    exact ⟨fun h u v hu hv huv ↦ (hlt_eq hu hv huv).mp (h hu hv huv),
      fun h u v hu hv huv ↦ (hlt_eq hu hv huv).mpr (h hu hv huv)⟩

/-- If two affine admissible orders are elementary equivalent and both admit a packet flip on `X`,
the flipped orders are elementary equivalent. -/
theorem affPacketFlip_respects {N k : ℕ} (hk : 2 ≤ k) {J : Finset (AffineKSubset N k)}
    (hJ : AffIsRealizable N k J) {ρ₁ ρ₂ : AffAdmOrder N k J} (h : AffElemEquiv ρ₁ ρ₂)
    {X : AffineKSubset N (k + 1)} (hX₁ : X ∈ affFlippablePackets ρ₁)
    (hX₂ : X ∈ affFlippablePackets ρ₂) :
    AffElemEquiv (affPacketFlip hk hJ ρ₁ hX₁) (affPacketFlip hk hJ ρ₂ hX₂) := by
  rw [affElemEquiv_iff_affOrderInvSet_eq hk hJ, affOrderInvSet_affPacketFlip hk hJ ρ₁ hX₁,
    affOrderInvSet_affPacketFlip hk hJ ρ₂ hX₂, affOrderInvSet_eq_of_affElemEquiv h]

/-- Full packets flippable in at least one representative of `r : AffAdmOrderQ N k J`. -/
@[expose] def affFlippablePacketsQ {N k : ℕ} {J : Finset (AffineKSubset N k)}
    (r : AffAdmOrderQ N k J) : Set (AffineKSubset N (k + 1)) :=
  { X | ∃ ρ : AffAdmOrder N k J,
    Quotient.mk (affElemEquivSetoid N k J) ρ = r ∧ X ∈ affFlippablePackets ρ }

theorem mem_affFlippablePacketsQ {N k : ℕ} {J : Finset (AffineKSubset N k)}
    {r : AffAdmOrderQ N k J} {X : AffineKSubset N (k + 1)} :
    X ∈ affFlippablePacketsQ r ↔ ∃ ρ : AffAdmOrder N k J,
      Quotient.mk (affElemEquivSetoid N k J) ρ = r ∧ X ∈ affFlippablePackets ρ := Iff.rfl

/-- Well-defined packet flip on `AffAdmOrderQ N k J`. -/
noncomputable def affPacketFlipQ {N k : ℕ} (hk : 2 ≤ k) {J : Finset (AffineKSubset N k)}
    (hJ : AffIsRealizable N k J) (r : AffAdmOrderQ N k J) {X : AffineKSubset N (k + 1)}
    (hX : X ∈ affFlippablePacketsQ r) : AffAdmOrderQ N k J :=
  let h := mem_affFlippablePacketsQ.mp hX
  Quotient.mk (affElemEquivSetoid N k J) (affPacketFlip hk hJ h.choose h.choose_spec.2)

@[simp] theorem affOrderInvSetQ_affPacketFlipQ {N k : ℕ} (hk : 2 ≤ k)
    {J : Finset (AffineKSubset N k)} (hJ : AffIsRealizable N k J) (r : AffAdmOrderQ N k J)
    {X : AffineKSubset N (k + 1)} (hX : X ∈ affFlippablePacketsQ r) :
    affOrderInvSetQ (affPacketFlipQ hk hJ r hX) = symmDiff (affOrderInvSetQ r) {X} := by
  induction r using Quotient.inductionOn with | h ρ =>
    dsimp only [affPacketFlipQ]; have h := mem_affFlippablePacketsQ.mp hX
    have hinv : affOrderInvSet h.choose = affOrderInvSet ρ := by
      simpa [affOrderInvSetQ_mk] using congrArg affOrderInvSetQ h.choose_spec.1
    rw [affOrderInvSetQ_mk, affOrderInvSet_affPacketFlip hk hJ _ h.choose_spec.2, hinv,
      affOrderInvSetQ_mk]

/-- Non-vacuity witness: the inversion set of `s_0 * s_1 * s_0` in $\Sigma_4$ equals
`P_{[0,1,2]}`, is realizable, admits a genuine admissible order, and supports a packet flip. -/
theorem affAdmOrder_nonvacuity_witness :
    let w : PeriodicPerm 4 := affSimplePerm 4 0 * affSimplePerm 4 1 * affSimplePerm 4 0
    let X₀ : AffineKSubset 4 3 := mkAffineKSubset 4 ⟨{0, 1, 2}, by decide⟩
    let J := affPermInvFinset (by decide : 1 ≤ 4) w
    J = affinePacket 4 2 X₀ ∧ AffIsRealizable 4 2 J ∧
      ∃ (ρ : AffAdmOrder 4 2 J) (hX : X₀ ∈ affFlippablePackets ρ),
        affOrderInvSet (affPacketFlip (by decide : 2 ≤ 2)
          (affPermInvFinset_isRealizable (by decide : 1 ≤ 4) w) ρ hX) ≠ affOrderInvSet ρ := by
  intro w X₀ J
  have hw_ev (k : ℤ) : w.1 k = affSimpleFun 4 0 (affSimpleFun 4 1 (affSimpleFun 4 0 k)) := by
    simp only [w, periodicPerm_mul_apply, affSimplePerm_apply]
  have hwv : w.1 0 = 2 ∧ w.1 1 = 1 ∧ w.1 2 = 0 ∧ w.1 3 = 3 := by simp only [hw_ev]; decide
  have hw_ge4 {z : ℤ} (hz : 4 ≤ z) : 4 ≤ w.1 z := by
    have hd : z = z % 4 + (z / 4) * 4 := by linarith [Int.mul_ediv_add_emod z 4]
    have hp := periodicPerm_add_mul w (z % 4) (z / 4); norm_num at hp; rw [← hd] at hp
    have hr := Int.emod_nonneg z (by decide : (4 : ℤ) ≠ 0)
    have hr4 := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 4)
    have hq : 1 ≤ z / 4 := by omega
    rcases (by omega : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3) with h | h | h | h <;>
      rw [h] at hp <;> omega
  let S₀ : intKSubsets 3 := ⟨{0, 1, 2}, by decide⟩
  have hJ_eq : J = affinePacket 4 2 X₀ := by
    ext u; rw [mem_affPermInvFinset_iff]; constructor
    · intro hu; obtain ⟨⟨x, y⟩, ⟨hxy, hwy⟩, _, rfl⟩ := mem_affPermInvSet_iff_affInvPairs.mp hu
      dsimp only at hxy hwy; let c : ℤ := -(x / 4); let x' := x + c * 4; let y' := y + c * 4
      have hx' : 0 ≤ x' ∧ x' < 4 := by
        rw [show x' = x % 4 by dsimp [x', c]; linarith [Int.mul_ediv_add_emod x 4]]
        exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
      have hwy' : w.1 y' < w.1 x' := by
        have hx := periodicPerm_add_mul w x c; have hy := periodicPerm_add_mul w y c
        dsimp [x', y']; norm_num at hx hy; omega
      have hwx : w.1 x' ≤ 3 := by
        rcases (by omega : x' = 0 ∨ x' = 1 ∨ x' = 2 ∨ x' = 3) with h | h | h | h <;>
          rw [h] <;> omega
      have hy'_lt : y' < 4 := by_contra fun h ↦ by have := hw_ge4 (not_lt.mp h); omega
      have hy'_le2 : y' ≤ 2 := by_contra fun h ↦ by
        rw [show y' = 3 by omega, hwv.2.2.2] at hwy'
        rcases (by omega : x' = 0 ∨ x' = 1 ∨ x' = 2) with h' | h' | h' <;>
          rw [h'] at hwy' <;> omega
      rw [show mkAffinePair 4 hxy.ne = mkAffinePair 4 (show x' ≠ y' by dsimp [x', y']; omega) from
        mkAffineKSubset_eq_iff.mpr ⟨c, by ext t; simp [mem_diagShift_iff, x', y', eq_comm]⟩]
      refine (mem_affinePacket_mk_iff (S := S₀)).mpr ⟨3 - x' - y',
        by simp only [S₀, Finset.mem_insert, Finset.mem_singleton]; omega,
        mkAffineKSubset_eq_iff.mpr ⟨0, by
          rw [diagShift_zero, eraseSub_coe]
          ext t
          simp only [S₀, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          omega⟩⟩
    · intro hu; obtain ⟨x, hx, rfl⟩ := (mem_affinePacket_mk_iff (S := S₀)).mp hu
      have hp (a b : ℤ) (hab : a < b) (hba : w.1 b < w.1 a) (heq : S₀.1.erase x = {a, b}) :=
        (show mkAffineKSubset 4 (eraseSub S₀ hx) = mkAffinePair 4 hab.ne from
          mkAffineKSubset_eq_iff.mpr ⟨0, by rw [diagShift_zero, eraseSub_coe]; exact heq⟩) ▸
          (mem_affPermInvSet_pair_iff hab).mpr hba
      rcases (by simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx; omega :
          x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl
      · exact hp 1 2 (by decide) (by omega) (by decide)
      · exact hp 0 2 (by decide) (by omega) (by decide)
      · exact hp 0 1 (by decide) (by omega) (by decide)
  have hreal : AffIsRealizable 4 2 J := affPermInvFinset_isRealizable (by decide : 1 ≤ 4) w
  have hX0_ndeg : (affinePacket 4 2 X₀ : Set (AffineKSubset 4 2)) ∩ affineDegenerate 4 2 = ∅ :=
    hJ_eq ▸ Set.eq_empty_iff_forall_notMem.mpr
      fun u hu ↦ (affIsRealizable_iff.mp hreal).1 u hu.1 hu.2
  have hu2 : mkAffineKSubset 4 (eraseSub S₀ (by decide : (2 : ℤ) ∈ _)) ∈ affinePacket 4 2 X₀ :=
    (mem_affinePacket_mk_iff (S := S₀)).mpr ⟨2, by decide, rfl⟩
  obtain ⟨hirr, htr, htot⟩ := affinePacketLexLt_isStrictTotalOn (by decide : 2 ≤ 2)
    ⟨_, hu2, fun hd ↦ Set.eq_empty_iff_forall_notMem.mp hX0_ndeg _ ⟨hu2, hd⟩⟩
  let fo := HigherBruhat.FinsetOrder.ofStrictTotalOn J (affinePacketLexLt 4 2 X₀)
    (fun a ha ↦ hirr a (hJ_eq ▸ ha)) (fun _ _ _ _ _ _ h1 h2 ↦ htr _ _ _ h1 h2)
    (fun a ha b hb hab ↦ htot a (hJ_eq ▸ ha) b (hJ_eq ▸ hb) hab)
  have huniq {Y} (hYX : Y ≠ X₀) {u v} (huY : u ∈ affinePacket 4 2 Y)
      (hvY : v ∈ affinePacket 4 2 Y) (huJ : u ∈ J) (hvJ : v ∈ J) :
      ¬ affinePacketLexLt 4 2 Y u v := fun huv ↦ by
    have hne : u ≠ v := fun h ↦ by
      subst h
      exact (affinePacketLexLt_isStrictTotalOn (by decide)
        ⟨u, huY, (affIsRealizable_iff.mp hreal).1 u huJ⟩).1 u huY huv
    exact not_both_mem_affinePacket_of_ne (by decide) hYX hX0_ndeg hne
      (hJ_eq ▸ huJ) (hJ_eq ▸ hvJ) ⟨huY, hvY⟩
  let ρ : AffAdmOrder 4 2 J := ⟨fo,
    fun Y hYs u v huY hvY huJ hvJ huv ↦ absurd huv (huniq (by
      rintro rfl; obtain ⟨_, hzP, hzJ⟩ := hYs.2.1; exact hzJ (hJ_eq ▸ hzP)) huY hvY huJ hvJ),
    fun Y hYp u v huY hvY huJ hvJ huv ↦ absurd huv (huniq (by
      rintro rfl; obtain ⟨_, hzP, hzJ⟩ := hYp.2.1; exact hzJ (hJ_eq ▸ hzP)) huY hvY huJ hvJ),
    fun Y hYF ↦ by
      by_cases hYX : Y = X₀
      · subst hYX; exact Or.inl fun u v hu hv huv ↦
          (HigherBruhat.FinsetOrder.lt_ofStrictTotalOn_iff _ _ _ _ _).mpr
            ⟨hJ_eq ▸ hu, hJ_eq ▸ hv, huv⟩
      · exfalso; induction Y using affineKSubset_ind with | h S =>
          let o := S.1.orderIsoOfFin S.2
          have huP : mkAffineKSubset 4 (eraseSub S (o ⟨1, by omega⟩).2) ∈
              affinePacket 4 2 (mkAffineKSubset 4 S) :=
            mem_affinePacket_mk_iff.mpr ⟨_, (o ⟨1, by omega⟩).2, rfl⟩
          have hvP : mkAffineKSubset 4 (eraseSub S (o ⟨0, by omega⟩).2) ∈
              affinePacket 4 2 (mkAffineKSubset 4 S) :=
            mem_affinePacket_mk_iff.mpr ⟨_, (o ⟨0, by omega⟩).2, rfl⟩
          exact huniq hYX huP hvP (hYF huP) (hYF hvP) ((affinePacketLexLt_mk_iff S _ _).mpr
            ⟨_, (o ⟨1, by omega⟩).2, _, (o ⟨0, by omega⟩).2,
              o.strictMono (Fin.mk_lt_mk.mpr (by omega)), rfl, rfl⟩)⟩
  have hX0 : X₀ ∈ affFlippablePackets ρ :=
    ⟨by rw [hJ_eq]; exact Set.Subset.rfl, fun _ _ _ _ _ _ hbc ↦ hJ_eq ▸ hbc.mem_left⟩
  refine ⟨hJ_eq, hreal, ρ, hX0, fun heq ↦ ?_⟩
  rw [affOrderInvSet_affPacketFlip (by decide : 2 ≤ 2) hreal ρ hX0] at heq
  have hiff := congrArg (fun S : Set (AffineKSubset 4 3) ↦ X₀ ∈ S) heq
  simp only [Set.mem_symmDiff, Set.mem_singleton_iff, not_true_eq_false,
    and_false, true_and] at hiff
  by_cases h : X₀ ∈ affOrderInvSet ρ <;> simp_all

end Papers.arxiv_2105_15181
