module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandra Caraceni, Michael Fuchs,
   Guan-Ru Yu, "Bijections for Ranked Tree-Child Networks", arXiv:2105.10137 (v2),
   https://arxiv.org/abs/2105.10137 (Discrete Mathematics 345(9), 112944, 2022,
   https://doi.org/10.1016/j.disc.2022.112944). Original paper copyright (c) 2021-2022 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by
   the original authors or licensors is implied.
-/

public import Papers.arxiv_2105_10137.BoatSequence
public import Papers.arxiv_2105_10137.CanonicalNetwork
public import Papers.arxiv_2105_10137.RankedNetwork

/-!
# Synchronized Bijection Between Ranked Tree-Child Networks and Boat Sequences

This module formalizes under standard Lean axioms the recursive bijection between ranked
tree-child networks on $\ell \ge 2$ leaves and river-crossing boat sequences for $\ell$ people,
together with the exact correspondence between branching events and most-skilled return trips, from
Alessandra Caraceni, Michael Fuchs, and Guan-Ru Yu, *Bijections for Ranked Tree-Child Networks*,
`arXiv:2105.10137v2` (Discrete Mathematics 345(9), 112944, 2022).

For $\ell \ge 2$, both bottom-up planar lineage coordinates (`RtcnCoords`, canonically equivalent to
`PhylogeneticTree.RankedTreeChildNetwork`) and river-crossing boat sequences (`BoatSequence`) admit
reversible step extensions from $\ell$ to $\ell + 1$. Synchronizing the network extension
operations `(O-i)` and `(O-ii)` (`RtcnExtOp ℓ`) with the relative-rank array extension parameters
(`BoatExtOp ℓ`) sends:
* a branching extension `(O-i)` with children $a < b$ to the front pair $\{a, b\}$ and maximal
  return rank $\ell$ at the end of the second row; and
* a reticulation extension `(O-ii)` with non-hybrid children $a < b$ and hybrid child $c$ to the
  front pair $\{a, b\}$ and the 1-based relative rank of $c$ inside $\{1, \ldots, \ell + 1\}
  \setminus \{a, b\}$ (lying in $\{1, \ldots, \ell - 1\}$) at the end of the second row.

Iterating from the unique 2-leaf network and unique 2-person boat sequence yields both the
coordinate bijection `RtcnCoords.boatSequenceEquiv` and the canonical DAG bijection
`canonicalBoatSequenceEquiv : RankedTreeChildNetwork ℓ ≃ BoatSequence ℓ`, mapping networks with
$b$ branching events onto boat sequences with $X_\ell = b - 1$ most-skilled return trips. In
particular, ranked binary trees (`CanonicalRankedBinaryTree ℓ` / `RtcnBinaryTreeCoords ℓ`)
correspond bijectively to boat sequences in which the most skilled person on the opposite shore
returns on every return trip (`mostSkilledReturns = ℓ - 2`).

## Main declarations

* `ltPairEquivSubFinsetTwo`, `opIIHybridOfRank`: equivalence between strictly ordered pairs
  $a < b$ in `Fin (ℓ + 1)` and 2-element subsets of `Finset.Icc 1 (ℓ + 1)`, and relative-rank
  hybrid decoding inside `Finset.Icc 1 (ℓ + 1) \ s`.
* `rtcnExtOpEquivBoatExtOp`, `rtcnExtOpIccEquivBoatExtOp`: synchronized equivalences
  `RtcnExtOp ℓ ≃ BoatExtOp ℓ` (`0`-based) and `RtcnExtOpIcc ℓ ≃ BoatExtOp ℓ` (`1`-based) for
  `2 ≤ ℓ`, together with `coe_snd_rtcnExtOpEquivBoatExtOp_eq_iff`,
  `coe_snd_rtcnExtOpEquivBoatExtOp_lt_iff`, and `coe_snd_rtcnExtOpIccEquivBoatExtOp_eq_iff`.
* `RtcnCoords.boatSequenceEquiv`: computable coordinate bijection `RtcnCoords ℓ ≃ BoatSequence ℓ`
  for `2 ≤ ℓ`, with unfolding, statistic, and fiberwise bridges
  `RtcnCoords.boatSequenceEquiv_two`, `RtcnCoords.boatSequenceEquiv_succ`,
  `RtcnCoords.boatSequenceEquiv_extStepEquiv`, `RtcnCoords.boatSequenceEquiv_extStepIccEquiv`,
  `RtcnCoords.numBranchingEvents_eq_mostSkilledReturns_add_one`,
  `RtcnCoords.numReticulations_eq_sub_mostSkilledReturns`,
  `RtcnCoords.branchingFiberEquivBoatFiber`, `RtcnCoords.reticulationFiberEquivBoatFiber`,
  `RtcnBinaryTreeCoords.boatSequenceFiberEquiv`,
  `RtcnBinaryTreeCoords.boatSequenceAllMostSkilledEquiv`, and
  `BoatSequence.card_mostSkilledReturns_eq_sub_two`.
* `canonicalBoatSequenceEquiv`: canonical bijection `RankedTreeChildNetwork ℓ ≃ BoatSequence ℓ`
  for `2 ≤ ℓ`, with transport, step, statistic, and fiberwise theorems
  `canonicalBoatSequenceEquiv_coordsEquivRtcn`, `canonicalBoatSequenceEquiv_extStepEquiv`,
  `canonicalBoatSequenceEquiv_extStepIccEquiv`,
  `canonicalNumBranchingEvents_eq_mostSkilledReturns_add_one`,
  `canonicalNumReticulations_eq_sub_mostSkilledReturns`,
  `canonicalBranchingFiberEquivBoatFiber`, `canonicalReticulationFiberEquivBoatFiber`,
  `canonicalBinaryTreeBoatSequenceFiberEquiv`, and
  `canonicalBinaryTreeBoatSequenceAllMostSkilledEquiv`.
* `fig2Tree12`, `fig2Tree13`, `fig2Tree23`, `fig2Retic12Hybrid3`, `fig2Retic13Hybrid2`,
  `fig2Retic23Hybrid1`, `fig7IntermediateNetwork`, `fig7Network`, `fig7BoatSequence`,
  `boatSequenceEquiv_fig7Network_eq`, `boatSequenceEquiv_fig7Network`,
  `canonicalBoatSequenceEquiv_fig7Network`: worked benchmarks for Figure 2 ($\ell = 3$) and
  Figure 7 ($\ell = 4$, `wholestep1.pdf`).

## Source correspondence

* `bijection-RTCN-rev.tex` (`arXiv:2105.10137v2`):
  * Section 1 (``, ``, lines 77–86): Figure 2 correspondence at
    $\ell = 3$ (`fig2Tree12` through `fig2Retic23Hybrid1`) and the relation $b = X_\ell + 1$
    (`RtcnCoords.numBranchingEvents_eq_mostSkilledReturns_add_one`,
    `canonicalNumBranchingEvents_eq_mostSkilledReturns_add_one`).
  * Section 2 (``, lines 192–212): synchronization of `(O-i)` and `(O-ii)`
    with rank-array extension (`rtcnExtOpEquivBoatExtOp`, `rtcnExtOpIccEquivBoatExtOp`), recursive
    bijection (`RtcnCoords.boatSequenceEquiv`, `canonicalBoatSequenceEquiv`), Figure 7 worked
    example at $\ell = 4$ (`fig7IntermediateNetwork`, `fig7Network`, `fig7BoatSequence`,
    `canonicalBoatSequenceEquiv_fig7Network`), and branching-to-maximal-rank equivalence
    (`coe_snd_rtcnExtOpEquivBoatExtOp_eq_iff`, `canonicalBranchingFiberEquivBoatFiber`).

## Formalization Notes

None. All definitions and theorems in this module are proved unconditionally in Lean with standard
axioms.
-/

@[expose] public section

namespace Papers.arxiv_2105_10137

open PhylogeneticTree
open scoped Finset

/-! ### 1. Synchronization of Extension Operations (`RtcnExtOp ℓ ≃ BoatExtOp ℓ`) -/

section ExtOpSync

private lemma min'_lt_max'_of_card_two {s : Finset ℕ} (hs : #s = 2)
    (hne : s.Nonempty := Finset.card_pos.mp (by omega)) :
    s.min' hne < s.max' hne := by
  by_contra hnot
  have hle : s.max' hne ≤ s.min' hne := not_lt.mp hnot
  have hsub : s ⊆ {s.min' hne} := fun x hx ↦
    Finset.mem_singleton.mpr
      (le_antisymm ((Finset.le_max' s x hx).trans hle) (Finset.min'_le s x hx))
  have hcard := Finset.card_le_card hsub
  rw [hs, Finset.card_singleton] at hcard
  omega

/-- Equivalence between strictly ordered pairs `a < b` in `Fin (ℓ + 1)` and `2`-element subsets of
`Finset.Icc 1 (ℓ + 1)`, sending `(a, b)` to `{a.val + 1, b.val + 1}` and recovering `(a, b)` from
the minimum and maximum elements shifted down by `1`. -/
def ltPairEquivSubFinsetTwo (ℓ : ℕ) :
    {p : Fin (ℓ + 1) × Fin (ℓ + 1) // p.1 < p.2} ≃
      {s : Finset ℕ // s ⊆ Finset.Icc 1 (ℓ + 1) ∧ #s = 2} where
  toFun p :=
    ⟨{p.1.1.val + 1, p.1.2.val + 1},
      by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.card_pair (by have hlt : p.1.1.val < p.1.2.val := p.2; omega)⟩
  invFun s :=
    let hne : s.val.Nonempty := Finset.card_pos.mp (by rw [s.2.2]; decide)
    let u := s.val.min' hne
    let v := s.val.max' hne
    have hu : 1 ≤ u ∧ u ≤ ℓ + 1 := Finset.mem_Icc.mp (s.2.1 (Finset.min'_mem s.val hne))
    have hv : 1 ≤ v ∧ v ≤ ℓ + 1 := Finset.mem_Icc.mp (s.2.1 (Finset.max'_mem s.val hne))
    ⟨(⟨u - 1, by omega⟩, ⟨v - 1, by omega⟩), by
      have huv : u < v := by
        by_contra hnot
        have hle : v ≤ u := not_lt.mp hnot
        have hsub : s.val ⊆ {u} := fun x hx ↦
          Finset.mem_singleton.mpr
            (le_antisymm ((Finset.le_max' s.val x hx).trans hle) (Finset.min'_le s.val x hx))
        have hcard := Finset.card_le_card hsub
        rw [s.2.2, Finset.card_singleton] at hcard
        omega
      change u - 1 < v - 1
      omega⟩
  left_inv := fun ⟨(a, b), hab⟩ ↦ by
    have hab' : a.val < b.val := hab
    set s : Finset ℕ := {a.val + 1, b.val + 1}
    have hne : s.Nonempty := ⟨a.val + 1, by simp [s]⟩
    have hmin : s.min' hne = a.val + 1 :=
      le_antisymm (Finset.min'_le s (a.val + 1) (by simp [s]))
        (Finset.le_min' s hne _ fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact le_rfl
          · rw [Finset.mem_singleton.mp hx']; omega)
    have hmax : s.max' hne = b.val + 1 :=
      le_antisymm
        (Finset.max'_le s hne _ fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · omega
          · rw [Finset.mem_singleton.mp hx'])
        (Finset.le_max' s (b.val + 1) (by simp [s]))
    apply Subtype.ext
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · dsimp only; rw [hmin]; omega
    · dsimp only; rw [hmax]; omega
  right_inv s := by
    set hne : s.val.Nonempty := Finset.card_pos.mp (by rw [s.2.2]; decide)
    set u := s.val.min' hne
    set v := s.val.max' hne
    have hu_mem : u ∈ s.val := Finset.min'_mem s.val hne
    have hv_mem : v ∈ s.val := Finset.max'_mem s.val hne
    have hu : 1 ≤ u ∧ u ≤ ℓ + 1 := Finset.mem_Icc.mp (s.2.1 hu_mem)
    have hv : 1 ≤ v ∧ v ≤ ℓ + 1 := Finset.mem_Icc.mp (s.2.1 hv_mem)
    have huv : u < v := min'_lt_max'_of_card_two s.2.2 hne
    apply Subtype.ext
    dsimp only
    have hu1 : u - 1 + 1 = u := by omega
    have hv1 : v - 1 + 1 = v := by omega
    rw [hu1, hv1]
    have hsub : ({u, v} : Finset ℕ) ⊆ s.val :=
      Finset.insert_subset_iff.mpr ⟨hu_mem, Finset.singleton_subset_iff.mpr hv_mem⟩
    have hcard : #({u, v} : Finset ℕ) = #s.val := (Finset.card_pair huv.ne).trans s.2.2.symm
    exact Finset.eq_of_subset_of_card_le hsub hcard.symm.le

@[simp, grind =]
theorem val_ltPairEquivSubFinsetTwo_apply {ℓ : ℕ}
    (p : {p : Fin (ℓ + 1) × Fin (ℓ + 1) // p.1 < p.2}) :
    (ltPairEquivSubFinsetTwo ℓ p).val = {p.1.1.val + 1, p.1.2.val + 1} :=
  rfl

@[simp, grind =]
theorem pair_val_ltPairEquivSubFinsetTwo_symm {ℓ : ℕ}
    (s : {s : Finset ℕ // s ⊆ Finset.Icc 1 (ℓ + 1) ∧ #s = 2}) :
    ({((ltPairEquivSubFinsetTwo ℓ).symm s).1.1.val + 1,
        ((ltPairEquivSubFinsetTwo ℓ).symm s).1.2.val + 1} : Finset ℕ) = s.val :=
  congrArg Subtype.val ((ltPairEquivSubFinsetTwo ℓ).apply_symm_apply s)

private lemma card_icc_sdiff_two {ℓ : ℕ} {s : Finset ℕ}
    (hsub : s ⊆ Finset.Icc 1 (ℓ + 1)) (hcard : #s = 2) :
    #(Finset.Icc 1 (ℓ + 1) \ s) = ℓ - 1 := by
  rw [Finset.card_sdiff_of_subset hsub, Nat.card_Icc, hcard]
  omega

private lemma mem_icc_sdiff_pair {ℓ : ℕ} {a b c : Fin (ℓ + 1)} (hca : c ≠ a) (hcb : c ≠ b) :
    c.val + 1 ∈ Finset.Icc 1 (ℓ + 1) \ {a.val + 1, b.val + 1} := by
  rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rintro (h | h)
  · exact hca (Fin.ext (by omega))
  · exact hcb (Fin.ext (by omega))

/-- For `a < b` and `c ∉ {a, b}` in `Fin (ℓ + 1)`, the `1`-based relative rank of `c.val + 1` in
`Finset.Icc 1 (ℓ + 1) \ {a.val + 1, b.val + 1}` belongs to `Finset.Icc 1 (ℓ - 1)`. -/
theorem relRank_icc_sdiff_pair_mem_icc_sub_one {ℓ : ℕ} {a b c : Fin (ℓ + 1)}
    (hab : a < b) (hca : c ≠ a) (hcb : c ≠ b) :
    relRank (Finset.Icc 1 (ℓ + 1) \ {a.val + 1, b.val + 1}) (c.val + 1) ∈
      Finset.Icc 1 (ℓ - 1) := by
  let s := ltPairEquivSubFinsetTwo ℓ ⟨(a, b), hab⟩
  set A := Finset.Icc 1 (ℓ + 1) \ {a.val + 1, b.val + 1}
  have hcard : #A = ℓ - 1 := card_icc_sdiff_two s.2.1 s.2.2
  have hc : c.val + 1 ∈ A := mem_icc_sdiff_pair hca hcb
  have heq : ((relRankOrderIso A hcard ⟨c.val + 1, hc⟩ : Finset.Icc 1 (ℓ - 1)) : ℕ) =
      relRank A (c.val + 1) := coe_relRankOrderIso_apply A hcard ⟨c.val + 1, hc⟩
  rw [← heq]
  exact (relRankOrderIso A hcard ⟨c.val + 1, hc⟩).2

/-- For `2 ≤ ℓ`, `a < b`, and `c ∉ {a, b}` in `Fin (ℓ + 1)`, the `1`-based relative rank of
`c.val + 1` in `Finset.Icc 1 (ℓ + 1) \ {a.val + 1, b.val + 1}` belongs to `Finset.Icc 1 ℓ`. -/
theorem relRank_icc_sdiff_pair_mem_icc {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {a b c : Fin (ℓ + 1)}
    (hab : a < b) (hca : c ≠ a) (hcb : c ≠ b) :
    relRank (Finset.Icc 1 (ℓ + 1) \ {a.val + 1, b.val + 1}) (c.val + 1) ∈ Finset.Icc 1 ℓ := by
  have hmem := Finset.mem_Icc.mp (relRank_icc_sdiff_pair_mem_icc_sub_one hab hca hcb)
  exact Finset.mem_Icc.mpr ⟨hmem.1, by omega⟩

private lemma relRank_icc_sdiff_pair_lt {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {a b c : Fin (ℓ + 1)}
    (hab : a < b) (hca : c ≠ a) (hcb : c ≠ b) :
    relRank (Finset.Icc 1 (ℓ + 1) \ {a.val + 1, b.val + 1}) (c.val + 1) < ℓ := by
  have hmem := Finset.mem_Icc.mp (relRank_icc_sdiff_pair_mem_icc_sub_one hab hca hcb)
  omega

/-- Decode a relative rank `r ∈ Finset.Icc 1 (ℓ - 1)` inside `Finset.Icc 1 (ℓ + 1) \ s` back to a
`0`-based leaf index in `Fin (ℓ + 1)`. -/
def opIIHybridOfRank {ℓ : ℕ} (s : {s : Finset ℕ // s ⊆ Finset.Icc 1 (ℓ + 1) ∧ #s = 2})
    (r : Finset.Icc 1 (ℓ - 1)) : Fin (ℓ + 1) :=
  let A := Finset.Icc 1 (ℓ + 1) \ s.val
  have hcard : #A = ℓ - 1 := by
    rw [Finset.card_sdiff_of_subset s.2.1, Nat.card_Icc, s.2.2]
    omega
  let x := (relRankOrderIso A hcard).symm r
  have hx : 1 ≤ x.val ∧ x.val ≤ ℓ + 1 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp x.2).1
  ⟨x.val - 1, by omega⟩

/-- Shifted value `(opIIHybridOfRank s r).val + 1` recovered via `relRankOrderIso`. -/
theorem val_opIIHybridOfRank_add_one {ℓ : ℕ}
    (s : {s : Finset ℕ // s ⊆ Finset.Icc 1 (ℓ + 1) ∧ #s = 2}) (r : Finset.Icc 1 (ℓ - 1))
    (hcard : #(Finset.Icc 1 (ℓ + 1) \ s.val) = ℓ - 1) :
    (opIIHybridOfRank s r).val + 1 =
      (((relRankOrderIso (Finset.Icc 1 (ℓ + 1) \ s.val) hcard).symm r) : ℕ) := by
  set A := Finset.Icc 1 (ℓ + 1) \ s.val
  set x := (relRankOrderIso A hcard).symm r
  have hx : 1 ≤ x.val ∧ x.val ≤ ℓ + 1 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp x.2).1
  change x.val - 1 + 1 = x.val
  omega

/-- The `1`-based label `(opIIHybridOfRank s r).val + 1` lies outside `s`. -/
theorem opIIHybridOfRank_add_one_notMem {ℓ : ℕ}
    (s : {s : Finset ℕ // s ⊆ Finset.Icc 1 (ℓ + 1) ∧ #s = 2}) (r : Finset.Icc 1 (ℓ - 1)) :
    (opIIHybridOfRank s r).val + 1 ∉ s.val := by
  have hcard : #(Finset.Icc 1 (ℓ + 1) \ s.val) = ℓ - 1 :=
    card_icc_sdiff_two s.2.1 s.2.2
  rw [val_opIIHybridOfRank_add_one s r hcard]
  exact (Finset.mem_sdiff.mp
    ((relRankOrderIso (Finset.Icc 1 (ℓ + 1) \ s.val) hcard).symm r).2).2

private lemma opII_eq_of_eq {ℓ : ℕ} {a₁ b₁ c₁ a₂ b₂ c₂ : Fin (ℓ + 1)}
    {hab₁ : a₁ < b₁} {hca₁ : c₁ ≠ a₁} {hcb₁ : c₁ ≠ b₁}
    {hab₂ : a₂ < b₂} {hca₂ : c₂ ≠ a₂} {hcb₂ : c₂ ≠ b₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    RtcnExtOp.opII a₁ b₁ c₁ hab₁ hca₁ hcb₁ = RtcnExtOp.opII a₂ b₂ c₂ hab₂ hca₂ hcb₂ := by
  subst ha hb hc
  rfl

/-- Explicit bijection synchronizing `0`-based network extension operations `RtcnExtOp ℓ` with
boat rank-array extension operations `BoatExtOp ℓ` for `2 ≤ ℓ`:
* `.opI a b hab` maps to `({a.val + 1, b.val + 1}, ℓ)`;
* `.opII a b c hab hca hcb` maps to `({a.val + 1, b.val + 1}, relRank (Icc 1 (ℓ + 1) \
  {a.val + 1, b.val + 1}) (c.val + 1))`. -/
def rtcnExtOpEquivBoatExtOp {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : RtcnExtOp ℓ ≃ BoatExtOp ℓ where
  toFun
    | .opI a b hab =>
      (ltPairEquivSubFinsetTwo ℓ ⟨(a, b), hab⟩,
        ⟨ℓ, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩)
    | .opII a b c hab hca hcb =>
      (ltPairEquivSubFinsetTwo ℓ ⟨(a, b), hab⟩,
        ⟨relRank (Finset.Icc 1 (ℓ + 1) \ {a.val + 1, b.val + 1}) (c.val + 1),
          relRank_icc_sdiff_pair_mem_icc hℓ hab hca hcb⟩)
  invFun op :=
    let p := (ltPairEquivSubFinsetTwo ℓ).symm op.1
    if hr : (op.2 : ℕ) = ℓ then
      .opI p.1.1 p.1.2 p.2
    else
      have hr_icc : (op.2 : ℕ) ∈ Finset.Icc 1 (ℓ - 1) := by
        have hmem := Finset.mem_Icc.mp op.2.2
        exact Finset.mem_Icc.mpr ⟨hmem.1, by omega⟩
      let c := opIIHybridOfRank op.1 ⟨(op.2 : ℕ), hr_icc⟩
      have hnot : c.val + 1 ∉ ({p.1.1.val + 1, p.1.2.val + 1} : Finset ℕ) := by
        rw [pair_val_ltPairEquivSubFinsetTwo_symm]
        exact opIIHybridOfRank_add_one_notMem op.1 ⟨(op.2 : ℕ), hr_icc⟩
      .opII p.1.1 p.1.2 c p.2
        (fun h ↦ hnot (by rw [h]; simp))
        (fun h ↦ hnot (by rw [h]; simp))
  left_inv
    | .opI a b hab => by
      simp
    | .opII a b c hab hca hcb => by
      have hlt : relRank (Finset.Icc 1 (ℓ + 1) \ {a.val + 1, b.val + 1}) (c.val + 1) < ℓ :=
        relRank_icc_sdiff_pair_lt hℓ hab hca hcb
      have hne : relRank (Finset.Icc 1 (ℓ + 1) \ {a.val + 1, b.val + 1}) (c.val + 1) ≠ ℓ :=
        hlt.ne
      dsimp only
      simp only [hne, ↓reduceDIte]
      set s := ltPairEquivSubFinsetTwo ℓ ⟨(a, b), hab⟩
      have hp : (ltPairEquivSubFinsetTwo ℓ).symm s = ⟨(a, b), hab⟩ :=
        (ltPairEquivSubFinsetTwo ℓ).symm_apply_apply ⟨(a, b), hab⟩
      have hp1 : ((ltPairEquivSubFinsetTwo ℓ).symm s).1.1 = a := congrArg (·.1.1) hp
      have hp2 : ((ltPairEquivSubFinsetTwo ℓ).symm s).1.2 = b := congrArg (·.1.2) hp
      set A := Finset.Icc 1 (ℓ + 1) \ s.val
      have hcard : #A = ℓ - 1 := card_icc_sdiff_two s.2.1 s.2.2
      have hcA : c.val + 1 ∈ A := mem_icc_sdiff_pair hca hcb
      set r' : Finset.Icc 1 (ℓ - 1) :=
        ⟨relRank A (c.val + 1), relRank_icc_sdiff_pair_mem_icc_sub_one hab hca hcb⟩
      have hr_eq : r' = relRankOrderIso A hcard ⟨c.val + 1, hcA⟩ :=
        Subtype.ext (coe_relRankOrderIso_apply A hcard ⟨c.val + 1, hcA⟩).symm
      have hc_eq : opIIHybridOfRank s r' = c := by
        apply Fin.ext
        have hval : (opIIHybridOfRank s r').val + 1 =
            (((relRankOrderIso A hcard).symm r' : A) : ℕ) :=
          val_opIIHybridOfRank_add_one s r' hcard
        have hsymm : (relRankOrderIso A hcard).symm r' = ⟨c.val + 1, hcA⟩ := by
          rw [hr_eq, OrderIso.symm_apply_apply]
        rw [hsymm] at hval
        dsimp only at hval
        omega
      exact opII_eq_of_eq hp1 hp2 hc_eq
  right_inv := fun ⟨s, r⟩ ↦ by
    by_cases hr : (r : ℕ) = ℓ
    · dsimp only
      simp only [hr, ↓reduceDIte]
      apply Prod.ext
      · exact (ltPairEquivSubFinsetTwo ℓ).apply_symm_apply s
      · exact Subtype.ext hr.symm
    · dsimp only
      simp only [hr, ↓reduceDIte]
      apply Prod.ext
      · exact (ltPairEquivSubFinsetTwo ℓ).apply_symm_apply s
      · apply Subtype.ext
        dsimp only
        rw [pair_val_ltPairEquivSubFinsetTwo_symm]
        have hr_icc : (r : ℕ) ∈ Finset.Icc 1 (ℓ - 1) := by
          have hmem := Finset.mem_Icc.mp r.2
          exact Finset.mem_Icc.mpr ⟨hmem.1, by omega⟩
        set r' : Finset.Icc 1 (ℓ - 1) := ⟨(r : ℕ), hr_icc⟩
        set A := Finset.Icc 1 (ℓ + 1) \ s.val
        have hcard : #A = ℓ - 1 := card_icc_sdiff_two s.2.1 s.2.2
        set x : A := (relRankOrderIso A hcard).symm r'
        have hxval : (opIIHybridOfRank s r').val + 1 = x.val :=
          val_opIIHybridOfRank_add_one s r' hcard
        rw [hxval, ← coe_relRankOrderIso_apply A hcard x]
        exact congrArg Subtype.val ((relRankOrderIso A hcard).apply_symm_apply r')

@[simp, grind =]
theorem rtcnExtOpEquivBoatExtOp_opI {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a b : Fin (ℓ + 1)) (hab : a < b) :
    rtcnExtOpEquivBoatExtOp hℓ (.opI a b hab) =
      (ltPairEquivSubFinsetTwo ℓ ⟨(a, b), hab⟩,
        ⟨ℓ, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩) :=
  rfl

@[simp, grind =]
theorem rtcnExtOpEquivBoatExtOp_opII {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a b c : Fin (ℓ + 1)) (hab : a < b)
    (hca : c ≠ a) (hcb : c ≠ b) :
    rtcnExtOpEquivBoatExtOp hℓ (.opII a b c hab hca hcb) =
      (ltPairEquivSubFinsetTwo ℓ ⟨(a, b), hab⟩,
        ⟨relRank (Finset.Icc 1 (ℓ + 1) \ {a.val + 1, b.val + 1}) (c.val + 1),
          relRank_icc_sdiff_pair_mem_icc hℓ hab hca hcb⟩) :=
  rfl

/-- First-component subset of `rtcnExtOpEquivBoatExtOp` on Operation `(O-i)`. -/
theorem val_fst_rtcnExtOpEquivBoatExtOp_opI {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a b : Fin (ℓ + 1))
    (hab : a < b) :
    ((rtcnExtOpEquivBoatExtOp hℓ (.opI a b hab)).1 : Finset ℕ) = {a.val + 1, b.val + 1} :=
  rfl

/-- Second-component return rank of `rtcnExtOpEquivBoatExtOp` on Operation `(O-i)`. -/
theorem coe_snd_rtcnExtOpEquivBoatExtOp_opI {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a b : Fin (ℓ + 1))
    (hab : a < b) :
    ((rtcnExtOpEquivBoatExtOp hℓ (.opI a b hab)).2 : ℕ) = ℓ :=
  rfl

/-- First-component subset of `rtcnExtOpEquivBoatExtOp` on Operation `(O-ii)`. -/
theorem val_fst_rtcnExtOpEquivBoatExtOp_opII {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a b c : Fin (ℓ + 1))
    (hab : a < b) (hca : c ≠ a) (hcb : c ≠ b) :
    ((rtcnExtOpEquivBoatExtOp hℓ (.opII a b c hab hca hcb)).1 : Finset ℕ) =
      {a.val + 1, b.val + 1} :=
  rfl

/-- Second-component return rank of `rtcnExtOpEquivBoatExtOp` on Operation `(O-ii)`. -/
theorem coe_snd_rtcnExtOpEquivBoatExtOp_opII {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a b c : Fin (ℓ + 1))
    (hab : a < b) (hca : c ≠ a) (hcb : c ≠ b) :
    ((rtcnExtOpEquivBoatExtOp hℓ (.opII a b c hab hca hcb)).2 : ℕ) =
      relRank (Finset.Icc 1 (ℓ + 1) \ {a.val + 1, b.val + 1}) (c.val + 1) :=
  rfl

@[simp, grind =]
theorem rtcnExtOpEquivBoatExtOp_symm_of_last {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (s : {s : Finset ℕ // s ⊆ Finset.Icc 1 (ℓ + 1) ∧ #s = 2}) :
    (rtcnExtOpEquivBoatExtOp hℓ).symm
        (s, ⟨ℓ, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩) =
      .opI ((ltPairEquivSubFinsetTwo ℓ).symm s).1.1
        ((ltPairEquivSubFinsetTwo ℓ).symm s).1.2
        ((ltPairEquivSubFinsetTwo ℓ).symm s).2 := by
  change (if hr : ℓ = ℓ then _ else _) = _
  simp only [↓reduceDIte]

/-- Inverse evaluation of `rtcnExtOpEquivBoatExtOp` when the return rank is strictly less than
`ℓ`. -/
theorem rtcnExtOpEquivBoatExtOp_symm_of_lt {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (s : {s : Finset ℕ // s ⊆ Finset.Icc 1 (ℓ + 1) ∧ #s = 2}) (r : Finset.Icc 1 ℓ)
    (hr : (r : ℕ) < ℓ) :
    (rtcnExtOpEquivBoatExtOp hℓ).symm (s, r) =
      let p := (ltPairEquivSubFinsetTwo ℓ).symm s
      let r' : Finset.Icc 1 (ℓ - 1) :=
        ⟨(r : ℕ), Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp r.2).1, by omega⟩⟩
      let c := opIIHybridOfRank s r'
      have hnot : c.val + 1 ∉ ({p.1.1.val + 1, p.1.2.val + 1} : Finset ℕ) := by
        rw [pair_val_ltPairEquivSubFinsetTwo_symm]
        exact opIIHybridOfRank_add_one_notMem s r'
      .opII p.1.1 p.1.2 c p.2
        (fun h ↦ hnot (by rw [h]; simp))
        (fun h ↦ hnot (by rw [h]; simp)) := by
  have hne : (r : ℕ) ≠ ℓ := hr.ne
  change (if h : (r : ℕ) = ℓ then _ else _) = _
  simp only [hne, ↓reduceDIte]

/-- An extension operation `op : RtcnExtOp ℓ` (`2 ≤ ℓ`) maps to maximal return rank `ℓ` if and
only if `op` is a branching operation `.opI`. -/
theorem coe_snd_rtcnExtOpEquivBoatExtOp_eq_iff {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (op : RtcnExtOp ℓ) :
    ((rtcnExtOpEquivBoatExtOp hℓ op).2 : ℕ) = ℓ ↔ ∃ a b hab, op = .opI a b hab := by
  cases op with
  | opI a b hab =>
    exact ⟨fun _ ↦ ⟨a, b, hab, rfl⟩, fun _ ↦ rfl⟩
  | opII a b c hab hca hcb =>
    refine ⟨fun h ↦ absurd h (relRank_icc_sdiff_pair_lt hℓ hab hca hcb).ne, ?_⟩
    rintro ⟨_, _, _, h⟩
    cases h

/-- An extension operation `op : RtcnExtOp ℓ` (`2 ≤ ℓ`) maps to a return rank strictly less than
`ℓ` if and only if `op` is a reticulation operation `.opII`. -/
theorem coe_snd_rtcnExtOpEquivBoatExtOp_lt_iff {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (op : RtcnExtOp ℓ) :
    ((rtcnExtOpEquivBoatExtOp hℓ op).2 : ℕ) < ℓ ↔
      ∃ a b c hab hca hcb, op = .opII a b c hab hca hcb := by
  cases op with
  | opI a b hab =>
    simp
  | opII a b c hab hca hcb =>
    exact ⟨fun _ ↦ ⟨a, b, c, hab, hca, hcb, rfl⟩,
      fun _ ↦ relRank_icc_sdiff_pair_lt hℓ hab hca hcb⟩

/-- `1`-indexed synchronization bijection between `RtcnExtOpIcc ℓ` and `BoatExtOp ℓ` for `2 ≤ ℓ`,
transported from `rtcnExtOpEquivBoatExtOp` along `RtcnExtOp.equivIcc`. -/
def rtcnExtOpIccEquivBoatExtOp {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : RtcnExtOpIcc ℓ ≃ BoatExtOp ℓ :=
  (RtcnExtOp.equivIcc ℓ).symm.trans (rtcnExtOpEquivBoatExtOp hℓ)

private lemma equivIcc_symm_opI {ℓ : ℕ} (a b : Finset.Icc 1 (ℓ + 1)) (hab : a < b) :
    (RtcnExtOp.equivIcc ℓ).symm (.opI a b hab) =
      .opI ((finEquivIccOne (ℓ + 1)).symm a) ((finEquivIccOne (ℓ + 1)).symm b)
        ((finEquivIccOne (ℓ + 1)).symm.strictMono hab) :=
  rfl

private lemma equivIcc_symm_opII {ℓ : ℕ} (a b c : Finset.Icc 1 (ℓ + 1)) (hab : a < b)
    (hca : c ≠ a) (hcb : c ≠ b) :
    (RtcnExtOp.equivIcc ℓ).symm (.opII a b c hab hca hcb) =
      .opII ((finEquivIccOne (ℓ + 1)).symm a) ((finEquivIccOne (ℓ + 1)).symm b)
        ((finEquivIccOne (ℓ + 1)).symm c)
        ((finEquivIccOne (ℓ + 1)).symm.strictMono hab)
        ((finEquivIccOne (ℓ + 1)).symm.injective.ne hca)
        ((finEquivIccOne (ℓ + 1)).symm.injective.ne hcb) :=
  rfl

@[simp, grind =]
theorem val_fst_rtcnExtOpIccEquivBoatExtOp_opI {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (a b : Finset.Icc 1 (ℓ + 1)) (hab : a < b) :
    ((rtcnExtOpIccEquivBoatExtOp hℓ (.opI a b hab)).1 : Finset ℕ) = {(a : ℕ), (b : ℕ)} := by
  change ((rtcnExtOpEquivBoatExtOp hℓ ((RtcnExtOp.equivIcc ℓ).symm (.opI a b hab))).1 :
      Finset ℕ) = {(a : ℕ), (b : ℕ)}
  rw [equivIcc_symm_opI, val_fst_rtcnExtOpEquivBoatExtOp_opI, val_finEquivIccOne_symm_apply,
    val_finEquivIccOne_symm_apply]
  have ha : (a : ℕ) - 1 + 1 = (a : ℕ) := by have := Finset.mem_Icc.mp a.2; omega
  have hb : (b : ℕ) - 1 + 1 = (b : ℕ) := by have := Finset.mem_Icc.mp b.2; omega
  rw [ha, hb]

@[simp, grind =]
theorem coe_snd_rtcnExtOpIccEquivBoatExtOp_opI {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (a b : Finset.Icc 1 (ℓ + 1)) (hab : a < b) :
    ((rtcnExtOpIccEquivBoatExtOp hℓ (.opI a b hab)).2 : ℕ) = ℓ := by
  change ((rtcnExtOpEquivBoatExtOp hℓ ((RtcnExtOp.equivIcc ℓ).symm (.opI a b hab))).2 : ℕ) = ℓ
  rw [equivIcc_symm_opI, coe_snd_rtcnExtOpEquivBoatExtOp_opI]

@[simp, grind =]
theorem val_fst_rtcnExtOpIccEquivBoatExtOp_opII {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (a b c : Finset.Icc 1 (ℓ + 1)) (hab : a < b) (hca : c ≠ a) (hcb : c ≠ b) :
    ((rtcnExtOpIccEquivBoatExtOp hℓ (.opII a b c hab hca hcb)).1 : Finset ℕ) =
      {(a : ℕ), (b : ℕ)} := by
  change ((rtcnExtOpEquivBoatExtOp hℓ
      ((RtcnExtOp.equivIcc ℓ).symm (.opII a b c hab hca hcb))).1 : Finset ℕ) = {(a : ℕ), (b : ℕ)}
  rw [equivIcc_symm_opII, val_fst_rtcnExtOpEquivBoatExtOp_opII, val_finEquivIccOne_symm_apply,
    val_finEquivIccOne_symm_apply]
  have ha : (a : ℕ) - 1 + 1 = (a : ℕ) := by have := Finset.mem_Icc.mp a.2; omega
  have hb : (b : ℕ) - 1 + 1 = (b : ℕ) := by have := Finset.mem_Icc.mp b.2; omega
  rw [ha, hb]

@[simp, grind =]
theorem coe_snd_rtcnExtOpIccEquivBoatExtOp_opII {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (a b c : Finset.Icc 1 (ℓ + 1)) (hab : a < b) (hca : c ≠ a) (hcb : c ≠ b) :
    ((rtcnExtOpIccEquivBoatExtOp hℓ (.opII a b c hab hca hcb)).2 : ℕ) =
      relRank (Finset.Icc 1 (ℓ + 1) \ {(a : ℕ), (b : ℕ)}) (c : ℕ) := by
  change ((rtcnExtOpEquivBoatExtOp hℓ
      ((RtcnExtOp.equivIcc ℓ).symm (.opII a b c hab hca hcb))).2 : ℕ) = _
  rw [equivIcc_symm_opII, coe_snd_rtcnExtOpEquivBoatExtOp_opII, val_finEquivIccOne_symm_apply,
    val_finEquivIccOne_symm_apply, val_finEquivIccOne_symm_apply]
  have ha : (a : ℕ) - 1 + 1 = (a : ℕ) := by have := Finset.mem_Icc.mp a.2; omega
  have hb : (b : ℕ) - 1 + 1 = (b : ℕ) := by have := Finset.mem_Icc.mp b.2; omega
  have hc : (c : ℕ) - 1 + 1 = (c : ℕ) := by have := Finset.mem_Icc.mp c.2; omega
  rw [ha, hb, hc]

/-- A `1`-indexed extension operation `op : RtcnExtOpIcc ℓ` (`2 ≤ ℓ`) maps to maximal return rank
`ℓ` if and only if `op` is a branching operation `.opI`. -/
theorem coe_snd_rtcnExtOpIccEquivBoatExtOp_eq_iff {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (op : RtcnExtOpIcc ℓ) :
    ((rtcnExtOpIccEquivBoatExtOp hℓ op).2 : ℕ) = ℓ ↔ ∃ a b hab, op = .opI a b hab := by
  cases op with
  | opI a b hab =>
    rw [coe_snd_rtcnExtOpIccEquivBoatExtOp_opI]
    exact ⟨fun _ ↦ ⟨a, b, hab, rfl⟩, fun _ ↦ rfl⟩
  | opII a b c hab hca hcb =>
    change ((rtcnExtOpEquivBoatExtOp hℓ
        ((RtcnExtOp.equivIcc ℓ).symm (.opII a b c hab hca hcb))).2 : ℕ) = ℓ ↔ _
    rw [equivIcc_symm_opII, coe_snd_rtcnExtOpEquivBoatExtOp_opII]
    have hlt := relRank_icc_sdiff_pair_lt hℓ
      ((finEquivIccOne (ℓ + 1)).symm.strictMono hab)
      ((finEquivIccOne (ℓ + 1)).symm.injective.ne hca)
      ((finEquivIccOne (ℓ + 1)).symm.injective.ne hcb)
    refine ⟨fun h ↦ absurd h hlt.ne, ?_⟩
    rintro ⟨_, _, _, h⟩
    cases h

end ExtOpSync

/-! ### 2. Recursive Synchronized Bijection (`RtcnCoords ℓ ≃ BoatSequence ℓ`) -/

namespace RtcnCoords

/-- Recursive synchronized bijection between bottom-up planar lineage coordinates `RtcnCoords ℓ`
(`2 ≤ ℓ`) and river-crossing boat sequences `BoatSequence ℓ`, built from the unique `ℓ = 2` base
case by synchronizing `RtcnCoords.extStepEquiv` with `BoatSequence.extStepEquiv` via
`rtcnExtOpEquivBoatExtOp`. -/
def boatSequenceEquiv : {ℓ : ℕ} → (hℓ : 2 ≤ ℓ) → RtcnCoords ℓ ≃ BoatSequence ℓ
  | 0, hℓ => absurd hℓ (by decide)
  | 1, hℓ => absurd hℓ (by decide)
  | 2, _ => Equiv.ofUnique (RtcnCoords 2) (BoatSequence 2)
  | m + 3, _ =>
    have hm : 2 ≤ m + 2 := Nat.le_add_left 2 m
    ((extStepEquiv (Nat.le_add_left 1 (m + 1))).symm.trans
      (Equiv.prodCongr (boatSequenceEquiv hm) (rtcnExtOpEquivBoatExtOp hm))).trans
      (BoatSequence.extStepEquiv hm)

/-- Base-case unfolding of `RtcnCoords.boatSequenceEquiv` at `ℓ = 2`. -/
theorem boatSequenceEquiv_two (hℓ : 2 ≤ 2 := le_rfl) :
    boatSequenceEquiv hℓ = Equiv.ofUnique (RtcnCoords 2) (BoatSequence 2) :=
  rfl

/-- Recursive step unfolding of `RtcnCoords.boatSequenceEquiv` from `ℓ` to `ℓ + 1` (`2 ≤ ℓ`). -/
theorem boatSequenceEquiv_succ {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓ' : 2 ≤ ℓ + 1 := by omega) :
    boatSequenceEquiv hℓ' =
      ((extStepEquiv (by omega : 1 ≤ ℓ)).symm.trans
        (Equiv.prodCongr (boatSequenceEquiv hℓ) (rtcnExtOpEquivBoatExtOp hℓ))).trans
        (BoatSequence.extStepEquiv hℓ) := by
  obtain _ | _ | m := ℓ
  · omega
  · omega
  · rfl

/-- Pointwise evaluation of `RtcnCoords.boatSequenceEquiv` on `N : RtcnCoords (ℓ + 1)` (`2 ≤ ℓ`)
via one-step coordinate reduction and `BoatSequence.extend`. -/
theorem boatSequenceEquiv_succ_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓ' : 2 ≤ ℓ + 1)
    (N : RtcnCoords (ℓ + 1)) :
    boatSequenceEquiv hℓ' N =
      (boatSequenceEquiv hℓ ((extStepEquiv (by omega : 1 ≤ ℓ)).symm N).1).extend
        (rtcnExtOpEquivBoatExtOp hℓ ((extStepEquiv (by omega : 1 ≤ ℓ)).symm N).2) := by
  rw [boatSequenceEquiv_succ hℓ hℓ']
  rfl

/-- Compatibility of `RtcnCoords.boatSequenceEquiv` with `RtcnCoords.extStepEquiv`: extending `N₀`
by `op` corresponds to extending `boatSequenceEquiv hℓ N₀` by `rtcnExtOpEquivBoatExtOp hℓ op`. -/
@[simp, grind =]
theorem boatSequenceEquiv_extStepEquiv {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓ' : 2 ≤ ℓ + 1)
    (N₀ : RtcnCoords ℓ) (op : RtcnExtOp ℓ) :
    boatSequenceEquiv hℓ' (extStepEquiv (by omega : 1 ≤ ℓ) (N₀, op)) =
      (boatSequenceEquiv hℓ N₀).extend (rtcnExtOpEquivBoatExtOp hℓ op) := by
  rw [boatSequenceEquiv_succ_apply hℓ hℓ', Equiv.symm_apply_apply]

/-- Compatibility of `RtcnCoords.boatSequenceEquiv` with `1`-indexed
`RtcnCoords.extStepIccEquiv`. -/
@[simp, grind =]
theorem boatSequenceEquiv_extStepIccEquiv {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓ' : 2 ≤ ℓ + 1)
    (N₀ : RtcnCoords ℓ) (op : RtcnExtOpIcc ℓ) :
    boatSequenceEquiv hℓ' (extStepIccEquiv (by omega : 1 ≤ ℓ) (N₀, op)) =
      (boatSequenceEquiv hℓ N₀).extend (rtcnExtOpIccEquivBoatExtOp hℓ op) := by
  have hdef : extStepIccEquiv (by omega : 1 ≤ ℓ) (N₀, op) =
      extStepEquiv (by omega : 1 ≤ ℓ) (N₀, (RtcnExtOp.equivIcc ℓ).symm op) := rfl
  rw [hdef, boatSequenceEquiv_extStepEquiv hℓ hℓ']
  rfl

/-- Explicit step formula of `RtcnCoords.boatSequenceEquiv` on Operation `(O-i)`
(`opI a b hab`). -/
theorem boatSequenceEquiv_extStepEquiv_opI {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓ' : 2 ≤ ℓ + 1)
    (N₀ : RtcnCoords ℓ) (a b : Fin (ℓ + 1)) (hab : a < b) :
    boatSequenceEquiv hℓ' (extStepEquiv (by omega : 1 ≤ ℓ) (N₀, .opI a b hab)) =
      (boatSequenceEquiv hℓ N₀).extend
        (ltPairEquivSubFinsetTwo ℓ ⟨(a, b), hab⟩,
          ⟨ℓ, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩) := by
  rw [boatSequenceEquiv_extStepEquiv hℓ hℓ', rtcnExtOpEquivBoatExtOp_opI]

/-- Explicit step formula of `RtcnCoords.boatSequenceEquiv` on Operation `(O-ii)`
(`opII a b c hab hca hcb`). -/
theorem boatSequenceEquiv_extStepEquiv_opII {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓ' : 2 ≤ ℓ + 1)
    (N₀ : RtcnCoords ℓ) (a b c : Fin (ℓ + 1)) (hab : a < b) (hca : c ≠ a)
    (hcb : c ≠ b) :
    boatSequenceEquiv hℓ' (extStepEquiv (by omega : 1 ≤ ℓ) (N₀, .opII a b c hab hca hcb)) =
      (boatSequenceEquiv hℓ N₀).extend
        (ltPairEquivSubFinsetTwo ℓ ⟨(a, b), hab⟩,
          ⟨relRank (Finset.Icc 1 (ℓ + 1) \ {a.val + 1, b.val + 1}) (c.val + 1),
            relRank_icc_sdiff_pair_mem_icc hℓ hab hca hcb⟩) := by
  rw [boatSequenceEquiv_extStepEquiv hℓ hℓ', rtcnExtOpEquivBoatExtOp_opII]

/-- Inverse compatibility of `(RtcnCoords.boatSequenceEquiv hℓ').symm` with
`BoatSequence.extend`. -/
@[simp, grind =]
theorem boatSequenceEquiv_symm_extend {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓ' : 2 ≤ ℓ + 1)
    (S : BoatSequence ℓ) (op : BoatExtOp ℓ) :
    (boatSequenceEquiv hℓ').symm (S.extend op) =
      extStepEquiv (by omega : 1 ≤ ℓ)
        ((boatSequenceEquiv hℓ).symm S, (rtcnExtOpEquivBoatExtOp hℓ).symm op) := by
  apply (boatSequenceEquiv hℓ').injective
  rw [Equiv.apply_symm_apply, boatSequenceEquiv_extStepEquiv hℓ hℓ',
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-! ### 3. Coordinate Statistic Correspondence and Fiberwise Equivalences -/

/-- Under `RtcnCoords.boatSequenceEquiv`, the number of branching events of `N : RtcnCoords ℓ`
(`2 ≤ ℓ`) equals `(boatSequenceEquiv hℓ N).mostSkilledReturns + 1`. -/
theorem numBranchingEvents_eq_mostSkilledReturns_add_one {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (N : RtcnCoords ℓ) :
    N.numBranchingEvents = (boatSequenceEquiv hℓ N).mostSkilledReturns + 1 := by
  revert N
  refine Nat.le_induction ?_ ?_ ℓ hℓ
  · intro N
    have hsum := N.numBranchingEvents_add_numReticulations (by decide)
    have hge := N.one_le_numBranchingEvents le_rfl
    rw [BoatSequence.mostSkilledReturns_two]
    omega
  · intro m hm ih N
    obtain ⟨⟨N₀, op⟩, rfl⟩ := (extStepEquiv (by omega : 1 ≤ m)).surjective N
    rw [boatSequenceEquiv_extStepEquiv hm (by omega), BoatSequence.mostSkilledReturns_extend]
    cases op with
    | opI a b hab =>
      rw [numBranchingEvents_extStepEquiv_opI, coe_snd_rtcnExtOpEquivBoatExtOp_opI]
      simp only [↓reduceIte]
      have hih := ih N₀
      omega
    | opII a b c hab hca hcb =>
      have hne : ((rtcnExtOpEquivBoatExtOp hm (.opII a b c hab hca hcb)).2 : ℕ) ≠ m :=
        (relRank_icc_sdiff_pair_lt hm hab hca hcb).ne
      rw [numBranchingEvents_extStepEquiv_opII]
      simp only [hne, ↓reduceIte, Nat.add_zero]
      exact ih N₀

/-- Subtraction-free complementarity between reticulation events of `N : RtcnCoords ℓ` and
most-skilled return trips of `boatSequenceEquiv hℓ N`: their sum equals `ℓ - 2`. -/
theorem numReticulations_add_mostSkilledReturns {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (N : RtcnCoords ℓ) :
    N.numReticulations + (boatSequenceEquiv hℓ N).mostSkilledReturns = ℓ - 2 := by
  have hsum := N.numBranchingEvents_add_numReticulations (by omega)
  have hb := N.numBranchingEvents_eq_mostSkilledReturns_add_one hℓ
  omega

/-- Under `RtcnCoords.boatSequenceEquiv`, the number of reticulation events of `N : RtcnCoords ℓ`
(`2 ≤ ℓ`) equals `ℓ - 2 - (boatSequenceEquiv hℓ N).mostSkilledReturns`. -/
theorem numReticulations_eq_sub_mostSkilledReturns {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (N : RtcnCoords ℓ) :
    N.numReticulations = ℓ - 2 - (boatSequenceEquiv hℓ N).mostSkilledReturns := by
  have hadd := N.numReticulations_add_mostSkilledReturns hℓ
  omega

/-- Fiberwise equivalence restricting `RtcnCoords.boatSequenceEquiv` to coordinates on `ℓ` leaves
(`2 ≤ ℓ`) with `m + 1` branching events and boat sequences with `m` most-skilled return trips. -/
def branchingFiberEquivBoatFiber {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    {N : RtcnCoords ℓ // N.numBranchingEvents = m + 1} ≃
      {S : BoatSequence ℓ // S.mostSkilledReturns = m} :=
  (boatSequenceEquiv hℓ).subtypeEquiv fun N ↦ by
    rw [numBranchingEvents_eq_mostSkilledReturns_add_one hℓ N]
    omega

@[simp, grind =]
theorem val_branchingFiberEquivBoatFiber_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
    (N : {N : RtcnCoords ℓ // N.numBranchingEvents = m + 1}) :
    (branchingFiberEquivBoatFiber hℓ m N).val = boatSequenceEquiv hℓ N.val :=
  rfl

@[simp, grind =]
theorem val_branchingFiberEquivBoatFiber_symm_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
    (S : {S : BoatSequence ℓ // S.mostSkilledReturns = m}) :
    ((branchingFiberEquivBoatFiber hℓ m).symm S).val = (boatSequenceEquiv hℓ).symm S.val :=
  rfl

/-- Fiberwise equivalence restricting `RtcnCoords.boatSequenceEquiv` to coordinates on `ℓ` leaves
(`2 ≤ ℓ`) with `k ≤ ℓ - 2` reticulation events and boat sequences with `ℓ - 2 - k` most-skilled
return trips. -/
def reticulationFiberEquivBoatFiber {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (k : ℕ) (hk : k ≤ ℓ - 2) :
    {N : RtcnCoords ℓ // N.numReticulations = k} ≃
      {S : BoatSequence ℓ // S.mostSkilledReturns = ℓ - 2 - k} :=
  (boatSequenceEquiv hℓ).subtypeEquiv fun N ↦ by
    have hadd := N.numReticulations_add_mostSkilledReturns hℓ
    omega

@[simp, grind =]
theorem val_reticulationFiberEquivBoatFiber_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (k : ℕ) (hk : k ≤ ℓ - 2)
    (N : {N : RtcnCoords ℓ // N.numReticulations = k}) :
    (reticulationFiberEquivBoatFiber hℓ k hk N).val = boatSequenceEquiv hℓ N.val :=
  rfl

@[simp, grind =]
theorem val_reticulationFiberEquivBoatFiber_symm_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (k : ℕ)
    (hk : k ≤ ℓ - 2) (S : {S : BoatSequence ℓ // S.mostSkilledReturns = ℓ - 2 - k}) :
    ((reticulationFiberEquivBoatFiber hℓ k hk).symm S).val =
      (boatSequenceEquiv hℓ).symm S.val :=
  rfl

end RtcnCoords

namespace BoatSequence

/-- For every `S : BoatSequence ℓ` (`2 ≤ ℓ`), its inverse image under
`RtcnCoords.boatSequenceEquiv` has `S.mostSkilledReturns + 1` branching events. -/
theorem numBranchingEvents_boatSequenceEquiv_symm {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (S : BoatSequence ℓ) :
    ((RtcnCoords.boatSequenceEquiv hℓ).symm S).numBranchingEvents =
      S.mostSkilledReturns + 1 := by
  simpa using RtcnCoords.numBranchingEvents_eq_mostSkilledReturns_add_one hℓ
    ((RtcnCoords.boatSequenceEquiv hℓ).symm S)

/-- For every `S : BoatSequence ℓ` (`2 ≤ ℓ`), its inverse image under
`RtcnCoords.boatSequenceEquiv` has `ℓ - 2 - S.mostSkilledReturns` reticulation events. -/
theorem numReticulations_boatSequenceEquiv_symm {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (S : BoatSequence ℓ) :
    ((RtcnCoords.boatSequenceEquiv hℓ).symm S).numReticulations =
      ℓ - 2 - S.mostSkilledReturns := by
  simpa using RtcnCoords.numReticulations_eq_sub_mostSkilledReturns hℓ
    ((RtcnCoords.boatSequenceEquiv hℓ).symm S)

/-- A boat sequence `S : BoatSequence ℓ` attains the maximum possible count
`S.mostSkilledReturns = ℓ - 2` if and only if the most skilled person on the opposite shore returns
on every return trip `i : Fin (ℓ - 2)`. -/
theorem mostSkilledReturns_eq_sub_two_iff {ℓ : ℕ} (S : BoatSequence ℓ) :
    S.mostSkilledReturns = ℓ - 2 ↔ ∀ i : Fin (ℓ - 2), S.isMostSkilledReturn i := by
  calc S.mostSkilledReturns = ℓ - 2
    _ ↔ #{i ∈ (Finset.univ : Finset (Fin (ℓ - 2))) | S.isMostSkilledReturn i} =
          #(Finset.univ : Finset (Fin (ℓ - 2))) := by
        rw [S.mostSkilledReturns_def, Finset.card_univ, Fintype.card_fin]
    _ ↔ ∀ i : Fin (ℓ - 2), S.isMostSkilledReturn i := by
        rw [Finset.card_filter_eq_iff]
        simp

end BoatSequence

namespace RtcnBinaryTreeCoords

/-- Ranked binary tree coordinates on `ℓ` leaves (`2 ≤ ℓ`) correspond bijectively via
`RtcnCoords.boatSequenceEquiv` to boat sequences with `mostSkilledReturns = ℓ - 2`. -/
def boatSequenceFiberEquiv {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    RtcnBinaryTreeCoords ℓ ≃ {S : BoatSequence ℓ // S.mostSkilledReturns = ℓ - 2} :=
  RtcnCoords.reticulationFiberEquivBoatFiber hℓ 0 (Nat.zero_le _)

@[simp, grind =]
theorem val_boatSequenceFiberEquiv_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (T : RtcnBinaryTreeCoords ℓ) :
    (boatSequenceFiberEquiv hℓ T).val = RtcnCoords.boatSequenceEquiv hℓ T.val :=
  rfl

@[simp, grind =]
theorem val_boatSequenceFiberEquiv_symm_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (S : {S : BoatSequence ℓ // S.mostSkilledReturns = ℓ - 2}) :
    ((boatSequenceFiberEquiv hℓ).symm S).val =
      (RtcnCoords.boatSequenceEquiv hℓ).symm S.val :=
  rfl

/-- Ranked binary tree coordinates on `ℓ` leaves (`2 ≤ ℓ`) correspond bijectively to boat
sequences in which the most skilled person on the opposite shore returns on every return trip. -/
def boatSequenceAllMostSkilledEquiv {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    RtcnBinaryTreeCoords ℓ ≃ {S : BoatSequence ℓ // ∀ i : Fin (ℓ - 2), S.isMostSkilledReturn i} :=
  (boatSequenceFiberEquiv hℓ).trans
    (Equiv.subtypeEquivRight fun S ↦ S.mostSkilledReturns_eq_sub_two_iff)

@[simp, grind =]
theorem val_boatSequenceAllMostSkilledEquiv_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (T : RtcnBinaryTreeCoords ℓ) :
    (boatSequenceAllMostSkilledEquiv hℓ T).val =
      RtcnCoords.boatSequenceEquiv hℓ T.val :=
  rfl

@[simp, grind =]
theorem val_boatSequenceAllMostSkilledEquiv_symm_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (S : {S : BoatSequence ℓ // ∀ i : Fin (ℓ - 2), S.isMostSkilledReturn i}) :
    ((boatSequenceAllMostSkilledEquiv hℓ).symm S).val =
      (RtcnCoords.boatSequenceEquiv hℓ).symm S.val :=
  rfl

end RtcnBinaryTreeCoords

namespace BoatSequence

/-- The number of boat sequences for `ℓ` people (`2 ≤ ℓ`) in which the most skilled person on the
opposite shore returns on every return trip equals `ℓ! * (ℓ - 1)! / 2 ^ (ℓ - 1)`. -/
theorem card_mostSkilledReturns_eq_sub_two {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    #{S : BoatSequence ℓ | S.mostSkilledReturns = ℓ - 2} =
      ℓ.factorial * (ℓ - 1).factorial / 2 ^ (ℓ - 1) := by
  rw [← Fintype.card_subtype, ← Fintype.card_congr (RtcnBinaryTreeCoords.boatSequenceFiberEquiv hℓ),
    RtcnBinaryTreeCoords.card_eq (by omega)]

end BoatSequence

/-! ### 4. Canonical Bijection and Statistic Bridges on `PhylogeneticTree.RankedTreeChildNetwork` -/

section CanonicalBijection

@[simp, grind =]
theorem canonicalExtStepEquiv_coordsEquivRtcn {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (N₀ : RtcnCoords ℓ)
    (op : RtcnExtOp ℓ) :
    canonicalExtStepEquiv hℓ (coordsEquivRtcn hℓ N₀, op) =
      coordsEquivRtcn (by omega) (RtcnCoords.extStepEquiv (by omega) (N₀, op)) := by
  change coordsEquivRtcn (by omega)
      (RtcnCoords.extStepEquiv (by omega) (rtcnEquivCoords hℓ (coordsEquivRtcn hℓ N₀), op)) =
    coordsEquivRtcn (by omega) (RtcnCoords.extStepEquiv (by omega) (N₀, op))
  rw [rtcnEquivCoords_coordsEquivRtcn]

@[simp, grind =]
theorem canonicalExtStepIccEquiv_coordsEquivRtcn {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (N₀ : RtcnCoords ℓ)
    (op : RtcnExtOpIcc ℓ) :
    canonicalExtStepIccEquiv hℓ (coordsEquivRtcn hℓ N₀, op) =
      coordsEquivRtcn (by omega) (RtcnCoords.extStepIccEquiv (by omega) (N₀, op)) :=
  canonicalExtStepEquiv_coordsEquivRtcn hℓ N₀ ((RtcnExtOp.equivIcc ℓ).symm op)

/-- Canonical bijection between ranked tree-child phylogenetic networks
`PhylogeneticTree.RankedTreeChildNetwork ℓ` (`2 ≤ ℓ`) and river-crossing boat sequences
`BoatSequence ℓ`, conjugated along `rtcnEquivCoords`. -/
noncomputable def canonicalBoatSequenceEquiv {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    RankedTreeChildNetwork ℓ ≃ BoatSequence ℓ :=
  (rtcnEquivCoords hℓ).trans (RtcnCoords.boatSequenceEquiv hℓ)

theorem canonicalBoatSequenceEquiv_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (R : RankedTreeChildNetwork ℓ) :
    canonicalBoatSequenceEquiv hℓ R = RtcnCoords.boatSequenceEquiv hℓ (rtcnEquivCoords hℓ R) :=
  rfl

@[simp, grind =]
theorem canonicalBoatSequenceEquiv_symm_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (S : BoatSequence ℓ) :
    (canonicalBoatSequenceEquiv hℓ).symm S =
      coordsEquivRtcn hℓ ((RtcnCoords.boatSequenceEquiv hℓ).symm S) :=
  rfl

/-- Applying `canonicalBoatSequenceEquiv` after `coordsEquivRtcn` agrees with the coordinate
bijection `RtcnCoords.boatSequenceEquiv`. -/
@[simp, grind =]
theorem canonicalBoatSequenceEquiv_coordsEquivRtcn {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (N : RtcnCoords ℓ) :
    canonicalBoatSequenceEquiv hℓ (coordsEquivRtcn hℓ N) = RtcnCoords.boatSequenceEquiv hℓ N := by
  simp [canonicalBoatSequenceEquiv]

/-- Compatibility of `rtcnEquivCoords` with `(canonicalBoatSequenceEquiv hℓ).symm`. -/
@[grind =]
theorem rtcnEquivCoords_canonicalBoatSequenceEquiv_symm {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (S : BoatSequence ℓ) :
    rtcnEquivCoords hℓ ((canonicalBoatSequenceEquiv hℓ).symm S) =
      (RtcnCoords.boatSequenceEquiv hℓ).symm S := by
  simp [canonicalBoatSequenceEquiv]

/-- Compatibility of `canonicalBoatSequenceEquiv` with `canonicalExtStepEquiv`. -/
@[simp, grind =]
theorem canonicalBoatSequenceEquiv_extStepEquiv {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hℓ' : 2 ≤ ℓ + 1 := by omega) (R₀ : RankedTreeChildNetwork ℓ) (op : RtcnExtOp ℓ) :
    canonicalBoatSequenceEquiv hℓ' (canonicalExtStepEquiv hℓ (R₀, op)) =
      (canonicalBoatSequenceEquiv hℓ R₀).extend (rtcnExtOpEquivBoatExtOp hℓ op) := by
  obtain ⟨N₀, rfl⟩ := (coordsEquivRtcn hℓ).surjective R₀
  rw [canonicalExtStepEquiv_coordsEquivRtcn, canonicalBoatSequenceEquiv_coordsEquivRtcn,
    canonicalBoatSequenceEquiv_coordsEquivRtcn, RtcnCoords.boatSequenceEquiv_extStepEquiv]

/-- Compatibility of `canonicalBoatSequenceEquiv` with `1`-indexed
`canonicalExtStepIccEquiv`. -/
@[simp, grind =]
theorem canonicalBoatSequenceEquiv_extStepIccEquiv {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hℓ' : 2 ≤ ℓ + 1 := by omega) (R₀ : RankedTreeChildNetwork ℓ) (op : RtcnExtOpIcc ℓ) :
    canonicalBoatSequenceEquiv hℓ' (canonicalExtStepIccEquiv hℓ (R₀, op)) =
      (canonicalBoatSequenceEquiv hℓ R₀).extend (rtcnExtOpIccEquivBoatExtOp hℓ op) := by
  obtain ⟨N₀, rfl⟩ := (coordsEquivRtcn hℓ).surjective R₀
  rw [canonicalExtStepIccEquiv_coordsEquivRtcn, canonicalBoatSequenceEquiv_coordsEquivRtcn,
    canonicalBoatSequenceEquiv_coordsEquivRtcn, RtcnCoords.boatSequenceEquiv_extStepIccEquiv]

/-- Inverse compatibility of `(canonicalBoatSequenceEquiv hℓ').symm` with `BoatSequence.extend`. -/
@[grind =]
theorem canonicalBoatSequenceEquiv_symm_extend {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hℓ' : 2 ≤ ℓ + 1 := by omega) (S : BoatSequence ℓ) (op : BoatExtOp ℓ) :
    (canonicalBoatSequenceEquiv hℓ').symm (S.extend op) =
      canonicalExtStepEquiv hℓ
        ((canonicalBoatSequenceEquiv hℓ).symm S, (rtcnExtOpEquivBoatExtOp hℓ).symm op) := by
  apply (canonicalBoatSequenceEquiv hℓ').injective
  rw [Equiv.apply_symm_apply, canonicalBoatSequenceEquiv_extStepEquiv hℓ hℓ',
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Under `canonicalBoatSequenceEquiv`, the number of branching events of
`R : RankedTreeChildNetwork ℓ` (`2 ≤ ℓ`) equals
`(canonicalBoatSequenceEquiv hℓ R).mostSkilledReturns + 1`. -/
theorem canonicalNumBranchingEvents_eq_mostSkilledReturns_add_one {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (R : RankedTreeChildNetwork ℓ) :
    canonicalNumBranchingEvents R = (canonicalBoatSequenceEquiv hℓ R).mostSkilledReturns + 1 := by
  obtain ⟨N, rfl⟩ := (coordsEquivRtcn hℓ).surjective R
  rw [canonicalNumBranchingEvents_coordsEquivRtcn, canonicalBoatSequenceEquiv_coordsEquivRtcn]
  exact RtcnCoords.numBranchingEvents_eq_mostSkilledReturns_add_one hℓ N

/-- Subtraction-free complementarity between `canonicalNumReticulations R` and
`(canonicalBoatSequenceEquiv hℓ R).mostSkilledReturns`: their sum equals `ℓ - 2`. -/
theorem canonicalNumReticulations_add_mostSkilledReturns {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (R : RankedTreeChildNetwork ℓ) :
    canonicalNumReticulations R + (canonicalBoatSequenceEquiv hℓ R).mostSkilledReturns = ℓ - 2 := by
  have hsum := canonicalNumBranchingEvents_add_canonicalNumReticulations hℓ R
  have hb := canonicalNumBranchingEvents_eq_mostSkilledReturns_add_one hℓ R
  omega

/-- Under `canonicalBoatSequenceEquiv`, the number of reticulation events of
`R : RankedTreeChildNetwork ℓ` (`2 ≤ ℓ`) equals
`ℓ - 2 - (canonicalBoatSequenceEquiv hℓ R).mostSkilledReturns`. -/
theorem canonicalNumReticulations_eq_sub_mostSkilledReturns {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (R : RankedTreeChildNetwork ℓ) :
    canonicalNumReticulations R =
      ℓ - 2 - (canonicalBoatSequenceEquiv hℓ R).mostSkilledReturns := by
  have hadd := canonicalNumReticulations_add_mostSkilledReturns hℓ R
  omega

/-- For every `S : BoatSequence ℓ` (`2 ≤ ℓ`), its inverse image under
`canonicalBoatSequenceEquiv` has `S.mostSkilledReturns + 1` branching events. -/
theorem canonicalNumBranchingEvents_boatSequenceEquiv_symm {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (S : BoatSequence ℓ) :
    canonicalNumBranchingEvents ((canonicalBoatSequenceEquiv hℓ).symm S) =
      S.mostSkilledReturns + 1 := by
  simpa using canonicalNumBranchingEvents_eq_mostSkilledReturns_add_one hℓ
    ((canonicalBoatSequenceEquiv hℓ).symm S)

/-- For every `S : BoatSequence ℓ` (`2 ≤ ℓ`), its inverse image under
`canonicalBoatSequenceEquiv` has `ℓ - 2 - S.mostSkilledReturns` reticulation events. -/
theorem canonicalNumReticulations_boatSequenceEquiv_symm {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (S : BoatSequence ℓ) :
    canonicalNumReticulations ((canonicalBoatSequenceEquiv hℓ).symm S) =
      ℓ - 2 - S.mostSkilledReturns := by
  simpa using canonicalNumReticulations_eq_sub_mostSkilledReturns hℓ
    ((canonicalBoatSequenceEquiv hℓ).symm S)

/-- Fiberwise equivalence restricting `canonicalBoatSequenceEquiv` to canonical ranked tree-child
networks on `ℓ` leaves (`2 ≤ ℓ`) with `m + 1` branching events and boat sequences with `m`
most-skilled return trips. -/
noncomputable def canonicalBranchingFiberEquivBoatFiber {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    {R : RankedTreeChildNetwork ℓ // canonicalNumBranchingEvents R = m + 1} ≃
      {S : BoatSequence ℓ // S.mostSkilledReturns = m} :=
  (canonicalBoatSequenceEquiv hℓ).subtypeEquiv fun R ↦ by
    rw [canonicalNumBranchingEvents_eq_mostSkilledReturns_add_one hℓ R]
    omega

@[simp, grind =]
theorem val_canonicalBranchingFiberEquivBoatFiber_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
    (R : {R : RankedTreeChildNetwork ℓ // canonicalNumBranchingEvents R = m + 1}) :
    (canonicalBranchingFiberEquivBoatFiber hℓ m R).val = canonicalBoatSequenceEquiv hℓ R.val :=
  rfl

@[simp, grind =]
theorem val_canonicalBranchingFiberEquivBoatFiber_symm_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
    (S : {S : BoatSequence ℓ // S.mostSkilledReturns = m}) :
    ((canonicalBranchingFiberEquivBoatFiber hℓ m).symm S).val =
      (canonicalBoatSequenceEquiv hℓ).symm S.val :=
  rfl

/-- Fiberwise equivalence restricting `canonicalBoatSequenceEquiv` to canonical ranked tree-child
networks on `ℓ` leaves (`2 ≤ ℓ`) with `k ≤ ℓ - 2` reticulation events and boat sequences with
`ℓ - 2 - k` most-skilled return trips. -/
noncomputable def canonicalReticulationFiberEquivBoatFiber {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (k : ℕ)
    (hk : k ≤ ℓ - 2) :
    {R : RankedTreeChildNetwork ℓ // canonicalNumReticulations R = k} ≃
      {S : BoatSequence ℓ // S.mostSkilledReturns = ℓ - 2 - k} :=
  (canonicalBoatSequenceEquiv hℓ).subtypeEquiv fun R ↦ by
    have hadd := canonicalNumReticulations_add_mostSkilledReturns hℓ R
    omega

@[simp, grind =]
theorem val_canonicalReticulationFiberEquivBoatFiber_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (k : ℕ)
    (hk : k ≤ ℓ - 2) (R : {R : RankedTreeChildNetwork ℓ // canonicalNumReticulations R = k}) :
    (canonicalReticulationFiberEquivBoatFiber hℓ k hk R).val =
      canonicalBoatSequenceEquiv hℓ R.val :=
  rfl

@[simp, grind =]
theorem val_canonicalReticulationFiberEquivBoatFiber_symm_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (k : ℕ)
    (hk : k ≤ ℓ - 2) (S : {S : BoatSequence ℓ // S.mostSkilledReturns = ℓ - 2 - k}) :
    ((canonicalReticulationFiberEquivBoatFiber hℓ k hk).symm S).val =
      (canonicalBoatSequenceEquiv hℓ).symm S.val :=
  rfl

/-- Canonical ranked binary trees `CanonicalRankedBinaryTree ℓ` (`2 ≤ ℓ`) correspond bijectively
via `canonicalBoatSequenceEquiv` to boat sequences with `mostSkilledReturns = ℓ - 2`. -/
noncomputable def canonicalBinaryTreeBoatSequenceFiberEquiv {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    CanonicalRankedBinaryTree ℓ ≃ {S : BoatSequence ℓ // S.mostSkilledReturns = ℓ - 2} :=
  (canonicalBinaryTreeEquivCoords hℓ).trans (RtcnBinaryTreeCoords.boatSequenceFiberEquiv hℓ)

@[simp, grind =]
theorem val_canonicalBinaryTreeBoatSequenceFiberEquiv_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (T : CanonicalRankedBinaryTree ℓ) :
    (canonicalBinaryTreeBoatSequenceFiberEquiv hℓ T).val =
      canonicalBoatSequenceEquiv hℓ T.val :=
  rfl

@[simp, grind =]
theorem val_canonicalBinaryTreeBoatSequenceFiberEquiv_symm_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (S : {S : BoatSequence ℓ // S.mostSkilledReturns = ℓ - 2}) :
    ((canonicalBinaryTreeBoatSequenceFiberEquiv hℓ).symm S).val =
      (canonicalBoatSequenceEquiv hℓ).symm S.val :=
  rfl

/-- Canonical ranked binary trees `CanonicalRankedBinaryTree ℓ` (`2 ≤ ℓ`) correspond bijectively
to boat sequences in which the most skilled person on the opposite shore returns on every return
trip. -/
noncomputable def canonicalBinaryTreeBoatSequenceAllMostSkilledEquiv {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    CanonicalRankedBinaryTree ℓ ≃
      {S : BoatSequence ℓ // ∀ i : Fin (ℓ - 2), S.isMostSkilledReturn i} :=
  (canonicalBinaryTreeEquivCoords hℓ).trans
    (RtcnBinaryTreeCoords.boatSequenceAllMostSkilledEquiv hℓ)

@[simp, grind =]
theorem val_canonicalBinaryTreeBoatSequenceAllMostSkilledEquiv_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (T : CanonicalRankedBinaryTree ℓ) :
    (canonicalBinaryTreeBoatSequenceAllMostSkilledEquiv hℓ T).val =
      canonicalBoatSequenceEquiv hℓ T.val :=
  rfl

@[simp, grind =]
theorem val_canonicalBinaryTreeBoatSequenceAllMostSkilledEquiv_symm_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (S : {S : BoatSequence ℓ // ∀ i : Fin (ℓ - 2), S.isMostSkilledReturn i}) :
    ((canonicalBinaryTreeBoatSequenceAllMostSkilledEquiv hℓ).symm S).val =
      (canonicalBoatSequenceEquiv hℓ).symm S.val :=
  rfl

end CanonicalBijection

/-! ### 5. Concrete Benchmark Verifications ($\ell = 3$ and $\ell = 4$, Figures 2 & 7) -/

section Benchmarks

private lemma eq_of_rankArrayEquiv_rows {ℓ : ℕ} {S₁ S₂ : BoatSequence ℓ}
    (h1 : ∀ i : Fin (ℓ - 1),
      ((BoatSequence.rankArrayEquiv ℓ S₁).row1 i).val =
        (S₂.sent i).image (relRank (S₂.leftShore i)))
    (h2 : ∀ i : Fin (ℓ - 2),
      ((BoatSequence.rankArrayEquiv ℓ S₁).row2 i).val =
        relRank (S₂.rightShoreAfterSend ⟨i.val, by omega⟩) (S₂.returned i)) :
    S₁ = S₂ := by
  apply (BoatSequence.rankArrayEquiv ℓ).injective
  apply BoatRankArray.ext
  · funext i
    apply Subtype.ext
    rw [h1 i, BoatSequence.rankArrayEquiv_apply, BoatSequence.toRankArray_row1_val]
  · funext i
    apply Subtype.ext
    rw [h2 i, BoatSequence.rankArrayEquiv_apply, BoatSequence.toRankArray_row2_val]

private lemma rankArrayEquiv_two_eq_default (S : BoatSequence 2) :
    BoatSequence.rankArrayEquiv 2 S = default :=
  Subsingleton.elim _ _

private lemma boatSequenceEquiv_three_eq_of_rows {op : RtcnExtOp 2} {S : BoatSequence 3}
    (h1 : ∀ i : Fin 2,
      (((default : BoatRankArray 2).extend
          (rtcnExtOpEquivBoatExtOp (by decide) op)).row1 i).val =
        (S.sent i).image (relRank (S.leftShore i)))
    (h2 : ∀ i : Fin 1,
      (((default : BoatRankArray 2).extend
          (rtcnExtOpEquivBoatExtOp (by decide) op)).row2 i).val =
        relRank (S.rightShoreAfterSend ⟨i.val, by omega⟩) (S.returned i)) :
    RtcnCoords.boatSequenceEquiv (by decide)
        (RtcnCoords.extStepEquiv (by decide) (default, op)) = S := by
  have hR : BoatSequence.rankArrayEquiv 3
      (RtcnCoords.boatSequenceEquiv (by decide)
        (RtcnCoords.extStepEquiv (by decide) (default, op))) =
      (default : BoatRankArray 2).extend (rtcnExtOpEquivBoatExtOp (by decide) op) := by
    rw [RtcnCoords.boatSequenceEquiv_extStepEquiv (by decide) (by decide),
      BoatSequence.rankArrayEquiv_extend, rankArrayEquiv_two_eq_default]
  refine eq_of_rankArrayEquiv_rows (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [hR]; exact h1 i
  · rw [hR]; exact h2 i

private lemma boatSequenceEquiv_three_eq_of_decide {op : RtcnExtOp 2} {S : BoatSequence 3}
    (h10 : (((default : BoatRankArray 2).extend
        (rtcnExtOpEquivBoatExtOp (by decide) op)).row1 0).val =
      (S.sent 0).image (relRank (S.leftShore 0)))
    (h11 : (((default : BoatRankArray 2).extend
        (rtcnExtOpEquivBoatExtOp (by decide) op)).row1 1).val =
      (S.sent 1).image (relRank (S.leftShore 1)))
    (h20 : (((default : BoatRankArray 2).extend
        (rtcnExtOpEquivBoatExtOp (by decide) op)).row2 0).val =
      relRank (S.rightShoreAfterSend 0) (S.returned 0)) :
    RtcnCoords.boatSequenceEquiv (by decide)
        (RtcnCoords.extStepEquiv (by decide) (default, op)) = S :=
  boatSequenceEquiv_three_eq_of_rows
    (fun i ↦ match i with | 0 => h10 | 1 => h11)
    (fun i ↦ match i with | 0 => h20)

/-- Concrete `ℓ = 3` ranked binary tree with bottom cherry `{1, 2}` (`0, 1` in `Fin 3`). -/
def fig2Tree12 : RtcnCoords 3 :=
  RtcnCoords.extStepEquiv (by decide) (default, .opI 0 1 (by decide))

/-- Concrete `ℓ = 3` river-crossing boat sequence `{1, 2} → 2 → {2, 3}`. -/
def fig2Tree12BoatSequence : BoatSequence 3 where
  two_le := by decide
  sent := fun | 0 => {1, 2} | 1 => {2, 3}
  returned := fun | 0 => 2
  sent_subset := by decide
  card_sent := by decide
  returned_mem := by decide

/-- Verification of `fig2Tree12` (Figure 2, top-left): `{1, 2} → 2 → {2, 3}` with
`mostSkilledReturns = 1`. -/
theorem boatSequenceEquiv_fig2Tree12 :
    let S := RtcnCoords.boatSequenceEquiv (by decide) fig2Tree12
    fig2Tree12.numBranchingEvents = 2 ∧ fig2Tree12.numReticulations = 0 ∧
      S = fig2Tree12BoatSequence ∧
      S.sent 0 = {1, 2} ∧ S.returned 0 = 2 ∧ S.sent 1 = {2, 3} ∧ S.mostSkilledReturns = 1 := by
  have heq : RtcnCoords.boatSequenceEquiv (by decide) fig2Tree12 = fig2Tree12BoatSequence :=
    boatSequenceEquiv_three_eq_of_decide (by decide) (by decide) (by decide)
  exact ⟨rfl, rfl, heq, by rw [heq]; decide⟩

/-- Concrete `ℓ = 3` ranked binary tree with bottom cherry `{1, 3}` (`0, 2` in `Fin 3`). -/
def fig2Tree13 : RtcnCoords 3 :=
  RtcnCoords.extStepEquiv (by decide) (default, .opI 0 2 (by decide))

/-- Concrete `ℓ = 3` river-crossing boat sequence `{1, 3} → 3 → {2, 3}`. -/
def fig2Tree13BoatSequence : BoatSequence 3 where
  two_le := by decide
  sent := fun | 0 => {1, 3} | 1 => {2, 3}
  returned := fun | 0 => 3
  sent_subset := by decide
  card_sent := by decide
  returned_mem := by decide

/-- Under `RtcnCoords.boatSequenceEquiv`, `fig2Tree13` maps to `fig2Tree13BoatSequence`. -/
theorem boatSequenceEquiv_fig2Tree13_eq :
    RtcnCoords.boatSequenceEquiv (by decide) fig2Tree13 = fig2Tree13BoatSequence :=
  boatSequenceEquiv_three_eq_of_decide (by decide) (by decide) (by decide)

/-- The cherry-`{1, 3}` ranked binary tree on `3` leaves maps under
`RtcnCoords.boatSequenceEquiv` to the boat sequence `{1, 3} → 3 → {2, 3}` with
`mostSkilledReturns = 1`. -/
theorem boatSequenceEquiv_fig2Tree13 :
    let S := RtcnCoords.boatSequenceEquiv (by decide) fig2Tree13
    fig2Tree13.numBranchingEvents = 2 ∧ fig2Tree13.numReticulations = 0 ∧
      S.sent 0 = {1, 3} ∧ S.returned 0 = 3 ∧ S.sent 1 = {2, 3} ∧ S.mostSkilledReturns = 1 := by
  dsimp only; rw [boatSequenceEquiv_fig2Tree13_eq]; decide

/-- Concrete `ℓ = 3` ranked binary tree with bottom cherry `{2, 3}` (`1, 2` in `Fin 3`). -/
def fig2Tree23 : RtcnCoords 3 :=
  RtcnCoords.extStepEquiv (by decide) (default, .opI 1 2 (by decide))

/-- Concrete `ℓ = 3` river-crossing boat sequence `{2, 3} → 3 → {1, 3}` corresponding to
`fig2Tree23` (note `bij.pdf` top-right writes `{1, 2}` on the last trip, whereas `{1, 3}` are
the two people remaining on the starting shore after `3` returns). -/
def fig2Tree23BoatSequence : BoatSequence 3 where
  two_le := by decide
  sent := fun | 0 => {2, 3} | 1 => {1, 3}
  returned := fun | 0 => 3
  sent_subset := by decide
  card_sent := by decide
  returned_mem := by decide

/-- Verification of `fig2Tree23`: `{2, 3} → 3 → {1, 3}` with `mostSkilledReturns = 1`. -/
theorem boatSequenceEquiv_fig2Tree23 :
    let S := RtcnCoords.boatSequenceEquiv (by decide) fig2Tree23
    fig2Tree23.numBranchingEvents = 2 ∧ fig2Tree23.numReticulations = 0 ∧
      S = fig2Tree23BoatSequence ∧
      S.sent 0 = {2, 3} ∧ S.returned 0 = 3 ∧ S.sent 1 = {1, 3} ∧ S.mostSkilledReturns = 1 := by
  have heq : RtcnCoords.boatSequenceEquiv (by decide) fig2Tree23 = fig2Tree23BoatSequence :=
    boatSequenceEquiv_three_eq_of_decide (by decide) (by decide) (by decide)
  exact ⟨rfl, rfl, heq, by rw [heq]; decide⟩

/-- Concrete `ℓ = 3` one-reticulation network with non-hybrid children `{1, 2}` and hybrid leaf `3`
(`0, 1, 2` in `Fin 3`). -/
def fig2Retic12Hybrid3 : RtcnCoords 3 :=
  RtcnCoords.extStepEquiv (by decide)
    (default, .opII 0 1 2 (by decide) (by decide) (by decide))

/-- Concrete `ℓ = 3` river-crossing boat sequence `{1, 2} → 1 → {1, 3}`. -/
def fig2Retic12Hybrid3BoatSequence : BoatSequence 3 where
  two_le := by decide
  sent := fun | 0 => {1, 2} | 1 => {1, 3}
  returned := fun | 0 => 1
  sent_subset := by decide
  card_sent := by decide
  returned_mem := by decide

/-- Under `RtcnCoords.boatSequenceEquiv`, `fig2Retic12Hybrid3` maps to
`fig2Retic12Hybrid3BoatSequence`. -/
theorem boatSequenceEquiv_fig2Retic12Hybrid3_eq :
    RtcnCoords.boatSequenceEquiv (by decide) fig2Retic12Hybrid3 =
      fig2Retic12Hybrid3BoatSequence :=
  boatSequenceEquiv_three_eq_of_decide (by decide) (by decide) (by decide)

/-- The `3`-leaf reticulation network with non-hybrid children `{1, 2}` and hybrid `3` maps under
`RtcnCoords.boatSequenceEquiv` to the boat sequence `{1, 2} → 1 → {1, 3}` with
`mostSkilledReturns = 0`. -/
theorem boatSequenceEquiv_fig2Retic12Hybrid3 :
    let S := RtcnCoords.boatSequenceEquiv (by decide) fig2Retic12Hybrid3
    fig2Retic12Hybrid3.numBranchingEvents = 1 ∧ fig2Retic12Hybrid3.numReticulations = 1 ∧
      S.sent 0 = {1, 2} ∧ S.returned 0 = 1 ∧ S.sent 1 = {1, 3} ∧ S.mostSkilledReturns = 0 := by
  dsimp only; rw [boatSequenceEquiv_fig2Retic12Hybrid3_eq]; decide

/-- Concrete `ℓ = 3` one-reticulation network with non-hybrid children `{1, 3}` and hybrid leaf `2`
(`0, 2, 1` in `Fin 3`). -/
def fig2Retic13Hybrid2 : RtcnCoords 3 :=
  RtcnCoords.extStepEquiv (by decide)
    (default, .opII 0 2 1 (by decide) (by decide) (by decide))

/-- Concrete `ℓ = 3` river-crossing boat sequence `{1, 3} → 1 → {1, 2}`. -/
def fig2Retic13Hybrid2BoatSequence : BoatSequence 3 where
  two_le := by decide
  sent := fun | 0 => {1, 3} | 1 => {1, 2}
  returned := fun | 0 => 1
  sent_subset := by decide
  card_sent := by decide
  returned_mem := by decide

/-- Verification of `fig2Retic13Hybrid2` (Figure 2, bottom-middle): `{1, 3} → 1 → {1, 2}` with
`mostSkilledReturns = 0`. -/
theorem boatSequenceEquiv_fig2Retic13Hybrid2 :
    let S := RtcnCoords.boatSequenceEquiv (by decide) fig2Retic13Hybrid2
    fig2Retic13Hybrid2.numBranchingEvents = 1 ∧ fig2Retic13Hybrid2.numReticulations = 1 ∧
      S = fig2Retic13Hybrid2BoatSequence ∧
      S.sent 0 = {1, 3} ∧ S.returned 0 = 1 ∧ S.sent 1 = {1, 2} ∧ S.mostSkilledReturns = 0 := by
  have heq : RtcnCoords.boatSequenceEquiv (by decide) fig2Retic13Hybrid2 =
      fig2Retic13Hybrid2BoatSequence :=
    boatSequenceEquiv_three_eq_of_decide (by decide) (by decide) (by decide)
  exact ⟨rfl, rfl, heq, by rw [heq]; decide⟩

/-- Concrete `ℓ = 3` one-reticulation network with non-hybrid children `{2, 3}` and hybrid leaf `1`
(`1, 2, 0` in `Fin 3`). -/
def fig2Retic23Hybrid1 : RtcnCoords 3 :=
  RtcnCoords.extStepEquiv (by decide)
    (default, .opII 1 2 0 (by decide) (by decide) (by decide))

/-- Concrete `ℓ = 3` river-crossing boat sequence `{2, 3} → 2 → {1, 2}` corresponding to
`fig2Retic23Hybrid1` (note `bij.pdf` bottom-right writes `{1, 3}` on the last trip, whereas
`{1, 2}` are the two people remaining on the starting shore after `2` returns). -/
def fig2Retic23Hybrid1BoatSequence : BoatSequence 3 where
  two_le := by decide
  sent := fun | 0 => {2, 3} | 1 => {1, 2}
  returned := fun | 0 => 2
  sent_subset := by decide
  card_sent := by decide
  returned_mem := by decide

/-- Verification of `fig2Retic23Hybrid1`: `{2, 3} → 2 → {1, 2}` with `mostSkilledReturns = 0`. -/
theorem boatSequenceEquiv_fig2Retic23Hybrid1 :
    let S := RtcnCoords.boatSequenceEquiv (by decide) fig2Retic23Hybrid1
    fig2Retic23Hybrid1.numBranchingEvents = 1 ∧ fig2Retic23Hybrid1.numReticulations = 1 ∧
      S = fig2Retic23Hybrid1BoatSequence ∧
      S.sent 0 = {2, 3} ∧ S.returned 0 = 2 ∧ S.sent 1 = {1, 2} ∧ S.mostSkilledReturns = 0 := by
  have heq : RtcnCoords.boatSequenceEquiv (by decide) fig2Retic23Hybrid1 =
      fig2Retic23Hybrid1BoatSequence :=
    boatSequenceEquiv_three_eq_of_decide (by decide) (by decide) (by decide)
  exact ⟨rfl, rfl, heq, by rw [heq]; decide⟩

/-- Intermediate `ℓ = 3` ranked binary tree in Figure 7 (`wholestep1.pdf`), built from `ℓ = 2` via
`1`-based Operation `(O-i)` with `(a, b) = (1, 3)`. -/
def fig7IntermediateNetwork : RtcnCoords 3 :=
  RtcnCoords.extStepIccEquiv (by decide)
    (default, .opI ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide))

/-- Concrete `ℓ = 4` ranked tree-child network in Figure 7 (`wholestep1.pdf`), built from
`fig7IntermediateNetwork` via `1`-based Operation `(O-ii)` with `(a, b, c) = (2, 4, 3)`. -/
def fig7Network : RtcnCoords 4 :=
  RtcnCoords.extStepIccEquiv (by decide)
    (fig7IntermediateNetwork,
      .opII ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide))

/-- Concrete `ℓ = 4` river-crossing boat sequence `{2, 4} → 4 → {1, 4} → 2 → {2, 3}` from
Figure 7 (`wholestep1.pdf`). -/
def fig7BoatSequence : BoatSequence 4 where
  two_le := by decide
  sent := fun | 0 => {2, 4} | 1 => {1, 4} | 2 => {2, 3}
  returned := fun | 0 => 4 | 1 => 2
  sent_subset := by decide
  card_sent := by decide
  returned_mem := by decide

private lemma rankArrayEquiv_fig7Network :
    BoatSequence.rankArrayEquiv 4
        (RtcnCoords.boatSequenceEquiv (by decide) fig7Network) =
      ((default : BoatRankArray 2).extend
          (rtcnExtOpIccEquivBoatExtOp (by decide)
            (.opI ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)))).extend
        (rtcnExtOpIccEquivBoatExtOp (by decide)
          (.opII ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨3, by decide⟩
            (by decide) (by decide) (by decide))) := by
  rw [fig7Network,
    RtcnCoords.boatSequenceEquiv_extStepIccEquiv (by decide) (by decide),
    BoatSequence.rankArrayEquiv_extend, fig7IntermediateNetwork,
    RtcnCoords.boatSequenceEquiv_extStepIccEquiv (by decide) (by decide),
    BoatSequence.rankArrayEquiv_extend, rankArrayEquiv_two_eq_default]

/-- Under `RtcnCoords.boatSequenceEquiv`, `fig7Network` maps to `fig7BoatSequence`. -/
theorem boatSequenceEquiv_fig7Network_eq :
    RtcnCoords.boatSequenceEquiv (by decide) fig7Network = fig7BoatSequence := by
  refine eq_of_rankArrayEquiv_rows (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [rankArrayEquiv_fig7Network]; match i with | 0 => decide | 1 => decide | 2 => decide
  · rw [rankArrayEquiv_fig7Network]; match i with | 0 => decide | 1 => decide

/-- Complete Figure 7 (`wholestep1.pdf`) verification: `fig7Network` maps under
`RtcnCoords.boatSequenceEquiv` to `fig7BoatSequence` with relative-rank array
`row1 = [{2, 4}, {1, 3}, {1, 2}]`, `row2 = [2, 2]`, boat sequence
`{2, 4} → 4 → {1, 4} → 2 → {2, 3}`, `isMostSkilledReturn 0`, `¬ isMostSkilledReturn 1`, and
`mostSkilledReturns = 1`. -/
theorem boatSequenceEquiv_fig7Network :
    let S := RtcnCoords.boatSequenceEquiv (by decide) fig7Network
    let R := BoatSequence.rankArrayEquiv 4 S
    fig7Network.numBranchingEvents = 2 ∧ fig7Network.numReticulations = 1 ∧
      (R.row1 0).val = {2, 4} ∧ (R.row1 1).val = {1, 3} ∧ (R.row1 2).val = {1, 2} ∧
      (R.row2 0).val = 2 ∧ (R.row2 1).val = 2 ∧
      S.sent 0 = {2, 4} ∧ S.returned 0 = 4 ∧ S.sent 1 = {1, 4} ∧ S.returned 1 = 2 ∧
      S.sent 2 = {2, 3} ∧ S.isMostSkilledReturn 0 ∧ ¬ S.isMostSkilledReturn 1 ∧
      S.mostSkilledReturns = 1 := by
  dsimp only; rw [rankArrayEquiv_fig7Network, boatSequenceEquiv_fig7Network_eq]; decide

/-- Canonical Figure 7 (`wholestep1.pdf`) verification on `PhylogeneticTree.RankedTreeChildNetwork`:
transporting `fig7Network` via `coordsEquivRtcn` agrees with `canonicalExtStepIccEquiv`,
preserves event counts `2` and `1`, and maps under `canonicalBoatSequenceEquiv` to
`fig7BoatSequence` with rank array `row1 = [{2, 4}, {1, 3}, {1, 2}]`, `row2 = [2, 2]`, and
`mostSkilledReturns = 1`. -/
theorem canonicalBoatSequenceEquiv_fig7Network :
    let R₀ : RankedTreeChildNetwork 3 := coordsEquivRtcn (by decide) fig7IntermediateNetwork
    let R : RankedTreeChildNetwork 4 := coordsEquivRtcn (by decide) fig7Network
    let S := canonicalBoatSequenceEquiv (by decide) R
    let A := BoatSequence.rankArrayEquiv 4 S
    R = canonicalExtStepIccEquiv (by decide)
          (R₀, .opII ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨3, by decide⟩
            (by decide) (by decide) (by decide)) ∧
      canonicalNumBranchingEvents R = 2 ∧ canonicalNumReticulations R = 1 ∧
      (A.row1 0).val = {2, 4} ∧ (A.row1 1).val = {1, 3} ∧ (A.row1 2).val = {1, 2} ∧
      (A.row2 0).val = 2 ∧ (A.row2 1).val = 2 ∧
      S.sent 0 = {2, 4} ∧ S.returned 0 = 4 ∧ S.sent 1 = {1, 4} ∧ S.returned 1 = 2 ∧
      S.sent 2 = {2, 3} ∧ S.isMostSkilledReturn 0 ∧ ¬ S.isMostSkilledReturn 1 ∧
      S.mostSkilledReturns = 1 := by
  dsimp only
  have hstep :
      coordsEquivRtcn (by decide : 2 ≤ 4) fig7Network =
        canonicalExtStepIccEquiv (by decide)
          (coordsEquivRtcn (by decide) fig7IntermediateNetwork,
            .opII ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨3, by decide⟩
              (by decide) (by decide) (by decide)) :=
    (canonicalExtStepIccEquiv_coordsEquivRtcn (by decide) fig7IntermediateNetwork
      (.opII ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨3, by decide⟩
        (by decide) (by decide) (by decide))).symm
  have hspec := boatSequenceEquiv_fig7Network
  dsimp only at hspec
  rcases hspec with
    ⟨hbr, hret, hr0, hr1, hr2, h20, h21, hs0, hret0, hs1, hret1, hs2, hm0, hm1, hms⟩
  rw [canonicalBoatSequenceEquiv_coordsEquivRtcn, canonicalNumBranchingEvents_coordsEquivRtcn,
    canonicalNumReticulations_coordsEquivRtcn]
  exact ⟨hstep, hbr, hret, hr0, hr1, hr2, h20, h21, hs0, hret0, hs1, hret1, hs2, hm0, hm1, hms⟩

end Benchmarks

end Papers.arxiv_2105_10137
