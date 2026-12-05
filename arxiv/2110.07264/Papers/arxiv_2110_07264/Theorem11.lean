module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Pollicott, Benedict Sewell, "An upper
   bound on the dimension of the Rauzy gasket", arXiv:2110.07264,
   https://arxiv.org/abs/2110.07264. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07264.Basic
public import Papers.arxiv_2110_07264.CoverAndWords
public import Papers.arxiv_2110_07264.InfiniteMatrix
public import Papers.arxiv_2110_07264.TailCert
public import Papers.arxiv_2110_07264.CertDefs
public import Papers.arxiv_2110_07264.MergeVerify
public import Papers.arxiv_2110_07264.NumericalCert
public import Papers.arxiv_2110_07264.MainBound
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Proof of Theorem 1.1 and Remark 2.2 orbit cardinality

This module completes the kernel-verified certification for $m = 9$ and
$\delta = 1483 / 2000 = 0.7415$, combining the sub-invariant eigenvector certificate
(`NumericalCert`) and tail series certificate (`TailCert`) with `dimH_rauzyGasket_le_of_matrixB`
(`InfiniteMatrix.lean`) to establish **Theorem 1.1**:
$$\dim_H(\mathcal{G}) \le 1.7415.$$

It also proves the $S_3$-orbit prefix fiber count $2 \cdot 3^{n - m}$ from **Remark 2.2**
(`card_wordEquiv_prefix_eq`).

## Source correspondence

* Section 1 (`Rauzypaper-rev-6-rerev.tex`, lines 150–152): Theorem 1.1.
* Section 2 (`Rauzypaper-rev-6-rerev.tex`, line 205): Remark 2.2 fiber count $2 \cdot 3^{n-m}$.
* Section 7 (`Rauzypaper-rev-6-rerev.tex`, lines 1280–1394): numerical verification for $m = 9$
  and $\delta = 0.7415$ in Table 1.
-/

public section

namespace Papers.arxiv_2110_07264

open Set Finset Filter Topology
open scoped Matrix NNReal ENNReal

/-! ## Part 4: Sparse `NatTree` algebra and sub-invariance of `matrixB 9 (1483/2000)` -/

private inductive IsDepthTree : ℕ → NatTree → Prop
  | empty (d : ℕ) : IsDepthTree d NatTree.empty
  | leaf (v : ℕ) : IsDepthTree 0 (NatTree.leaf v)
  | node {d : ℕ} {l r : NatTree} (hl : IsDepthTree d l) (hr : IsDepthTree d r) :
      IsDepthTree (d + 1) (NatTree.node l r)

private lemma isDepthTree_addAt : ∀ (d idx delta : ℕ) {t : NatTree},
    IsDepthTree d t → IsDepthTree d (NatTree.addAt d idx delta t)
  | 0, _, delta, NatTree.empty, _ => IsDepthTree.leaf delta
  | 0, _, delta, NatTree.leaf v, _ => IsDepthTree.leaf (v + delta)
  | 0, _, _, NatTree.node _ _, h => by cases h
  | d + 1, idx, delta, NatTree.empty, _ => by
    rw [NatTree.addAt_def.2.2.1]
    split_ifs
    · exact IsDepthTree.node (isDepthTree_addAt d (idx / 2) delta (IsDepthTree.empty d))
        (IsDepthTree.empty d)
    · exact IsDepthTree.node (IsDepthTree.empty d)
        (isDepthTree_addAt d (idx / 2) delta (IsDepthTree.empty d))
  | _ + 1, _, _, NatTree.leaf _, h => by cases h
  | d + 1, idx, delta, NatTree.node l r, IsDepthTree.node hl hr => by
    rw [NatTree.addAt_def.2.2.2]
    split_ifs
    · exact IsDepthTree.node (isDepthTree_addAt d (idx / 2) delta hl) hr
    · exact IsDepthTree.node hl (isDepthTree_addAt d (idx / 2) delta hr)

private lemma isDepthTree_merge : ∀ (d : ℕ) {t1 t2 : NatTree},
    IsDepthTree d t1 → IsDepthTree d t2 → IsDepthTree d (NatTree.merge d t1 t2)
  | _, NatTree.empty, _, _, h2 => by simp only [NatTree.merge_def.1]; exact h2
  | _, t1, NatTree.empty, h1, _ => by cases t1 <;> simp only [NatTree.merge_def.2.1] <;> exact h1
  | 0, NatTree.leaf a, NatTree.leaf b, _, _ => IsDepthTree.leaf (a + b)
  | 0, NatTree.node _ _, _, h1, _ => by cases h1
  | 0, _, NatTree.node _ _, _, h2 => by cases h2
  | d + 1, NatTree.node l1 r1, NatTree.node l2 r2,
      IsDepthTree.node hl1 hr1, IsDepthTree.node hl2 hr2 =>
    IsDepthTree.node (isDepthTree_merge d hl1 hl2) (isDepthTree_merge d hr1 hr2)
  | _ + 1, NatTree.leaf _, _, h1, _ => by cases h1
  | _ + 1, _, NatTree.leaf _, _, h2 => by cases h2

private lemma natTree_get_merge : ∀ (d idx : ℕ) {t1 t2 : NatTree},
    IsDepthTree d t1 → IsDepthTree d t2 →
    NatTree.get d idx (NatTree.merge d t1 t2) = NatTree.get d idx t1 + NatTree.get d idx t2
  | _, _, NatTree.empty, _, _, _ => by simp only [NatTree.merge_def.1, NatTree.get_def.1]; ring
  | _, _, t1, NatTree.empty, _, _ => by
    cases t1 <;> simp only [NatTree.merge_def.2.1, NatTree.get_def.1] <;> ring
  | 0, _, NatTree.leaf a, NatTree.leaf b, _, _ => rfl
  | 0, _, NatTree.node _ _, _, h1, _ => by cases h1
  | 0, _, _, NatTree.node _ _, _, h2 => by cases h2
  | d + 1, idx, NatTree.node l1 r1, NatTree.node l2 r2,
      IsDepthTree.node hl1 hr1, IsDepthTree.node hl2 hr2 => by
    simp only [NatTree.merge_def.2.2.2, NatTree.get_def.2.2]
    split_ifs
    · exact natTree_get_merge d (idx / 2) hl1 hl2
    · exact natTree_get_merge d (idx / 2) hr1 hr2
  | _ + 1, _, NatTree.leaf _, _, h1, _ => by cases h1
  | _ + 1, _, _, NatTree.leaf _, _, h2 => by cases h2

private lemma natTree_get_addAt : ∀ (d idx target delta : ℕ) {t : NatTree},
    IsDepthTree d t → idx < 2 ^ d → target < 2 ^ d →
    NatTree.get d idx (NatTree.addAt d target delta t) =
      NatTree.get d idx t + if idx = target then delta else 0
  | 0, idx, target, delta, NatTree.empty, _, hidx, htarget => by
    have : idx = 0 := by omega
    have : target = 0 := by omega
    subst_vars; simp [NatTree.addAt_def.1, NatTree.get_def.1, NatTree.get_def.2.1]
  | 0, idx, target, delta, NatTree.leaf v, _, hidx, htarget => by
    have : idx = 0 := by omega
    have : target = 0 := by omega
    subst_vars; simp [NatTree.addAt_def.2.1, NatTree.get_def.2.1]
  | 0, _, _, _, NatTree.node _ _, h, _, _ => by cases h
  | d + 1, idx, target, delta, NatTree.empty, _, hidx, htarget => by
    have hidx' : idx / 2 < 2 ^ d := by rw [pow_succ'] at hidx; omega
    have htarget' : target / 2 < 2 ^ d := by rw [pow_succ'] at htarget; omega
    rw [NatTree.addAt_def.2.2.1]
    by_cases ht2 : target % 2 = 0
    · have ht2b : (target % 2 == 0) = true := beq_iff_eq.2 ht2
      rw [ht2b]
      simp only [↓reduceIte, NatTree.get_def.2.2]
      by_cases hi2 : idx % 2 = 0
      · have hi2b : (idx % 2 == 0) = true := beq_iff_eq.2 hi2
        rw [hi2b]
        simp only [↓reduceIte]
        rw [natTree_get_addAt d (idx / 2) (target / 2) delta (IsDepthTree.empty d) hidx' htarget']
        have hiff : idx / 2 = target / 2 ↔ idx = target := by omega
        simp [NatTree.get_def.1, hiff]
      · have hi2b : (idx % 2 == 0) = false := beq_eq_false_iff_ne.2 hi2
        rw [hi2b]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hne : idx ≠ target := by omega
        simp [NatTree.get_def.1, hne]
    · have ht2b : (target % 2 == 0) = false := beq_eq_false_iff_ne.2 ht2
      rw [ht2b]
      simp only [Bool.false_eq_true, ↓reduceIte, NatTree.get_def.2.2]
      by_cases hi2 : idx % 2 = 0
      · have hi2b : (idx % 2 == 0) = true := beq_iff_eq.2 hi2
        rw [hi2b]
        simp only [↓reduceIte]
        have hne : idx ≠ target := by omega
        simp [NatTree.get_def.1, hne]
      · have hi2b : (idx % 2 == 0) = false := beq_eq_false_iff_ne.2 hi2
        rw [hi2b]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [natTree_get_addAt d (idx / 2) (target / 2) delta (IsDepthTree.empty d) hidx' htarget']
        have hiff : idx / 2 = target / 2 ↔ idx = target := by omega
        simp [NatTree.get_def.1, hiff]
  | _ + 1, _, _, _, NatTree.leaf _, h, _, _ => by cases h
  | d + 1, idx, target, delta, NatTree.node l r, IsDepthTree.node hl hr, hidx, htarget => by
    have hidx' : idx / 2 < 2 ^ d := by rw [pow_succ'] at hidx; omega
    have htarget' : target / 2 < 2 ^ d := by rw [pow_succ'] at htarget; omega
    rw [NatTree.addAt_def.2.2.2]
    by_cases ht2 : target % 2 = 0
    · have ht2b : (target % 2 == 0) = true := beq_iff_eq.2 ht2
      rw [ht2b]
      simp only [↓reduceIte, NatTree.get_def.2.2]
      by_cases hi2 : idx % 2 = 0
      · have hi2b : (idx % 2 == 0) = true := beq_iff_eq.2 hi2
        rw [hi2b]
        simp only [↓reduceIte]
        rw [natTree_get_addAt d (idx / 2) (target / 2) delta hl hidx' htarget']
        have hiff : idx / 2 = target / 2 ↔ idx = target := by omega
        simp [hiff]
      · have hi2b : (idx % 2 == 0) = false := beq_eq_false_iff_ne.2 hi2
        rw [hi2b]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hne : idx ≠ target := by omega
        simp [hne]
    · have ht2b : (target % 2 == 0) = false := beq_eq_false_iff_ne.2 ht2
      rw [ht2b]
      simp only [Bool.false_eq_true, ↓reduceIte, NatTree.get_def.2.2]
      by_cases hi2 : idx % 2 = 0
      · have hi2b : (idx % 2 == 0) = true := beq_iff_eq.2 hi2
        rw [hi2b]
        simp only [↓reduceIte]
        have hne : idx ≠ target := by omega
        simp [hne]
      · have hi2b : (idx % 2 == 0) = false := beq_eq_false_iff_ne.2 hi2
        rw [hi2b]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [natTree_get_addAt d (idx / 2) (target / 2) delta hr hidx' htarget']
        have hiff : idx / 2 = target / 2 ↔ idx = target := by omega
        simp [hiff]

private lemma stepState9_lt_9841 (s : ℕ) (j : Fin 3) : stepState9 s j < 9841 := by
  let u : Fin 10 → Fin 3 :=
    fun i ↦ if i.val = 0 then j else decodeWord9 s ⟨i.val - 1, by omega⟩
  obtain ⟨_, _, hfd_ne⟩ := firstDiff9_spec u
  by_cases hk : firstDiff9 u < 9
  · have hstep : stepState9 s j =
        encodeNormWord9
          (fun i ↦
            if u i = u 0 then 0 else if u i = u ⟨firstDiff9 u, by omega⟩ then 1 else 2)
          (firstDiff9 u) :=
      dite_eq_left_of_eq_true (eq_true hk)
    have hfd_pos : 1 ≤ firstDiff9 u := by
      by_contra h0
      have heq0 : firstDiff9 u = 0 := by omega
      have hne0 := hfd_ne hk
      have hidx0 : (⟨firstDiff9 u, by omega⟩ : Fin 10) = 0 := Fin.ext heq0
      rw [hidx0] at hne0
      exact hne0 rfl
    obtain ⟨_, hhi⟩ := encodeNormWord9_lt
      (u := fun i ↦
        if u i = u 0 then 0 else if u i = u ⟨firstDiff9 u, by omega⟩ then 1 else 2)
      hfd_pos hk
    have hbo := blockOffset9_values
    rw [hstep]
    have hk_cases :
        firstDiff9 u = 1 ∨ firstDiff9 u = 2 ∨ firstDiff9 u = 3 ∨ firstDiff9 u = 4 ∨
        firstDiff9 u = 5 ∨ firstDiff9 u = 6 ∨ firstDiff9 u = 7 ∨ firstDiff9 u = 8 := by omega
    rcases hk_cases with h | h | h | h | h | h | h | h <;>
      simp only [h, hbo] at hhi ⊢ <;> omega
  · have hstep : stepState9 s j = 9840 :=
      dite_eq_right_of_eq_false (eq_false hk)
    omega

private lemma stateContribTree_isDepthTree (s : ℕ) : IsDepthTree 14 (stateContribTree s) := by
  rw [stateContribTree_def, NatTree.zeros_def]
  dsimp only
  exact isDepthTree_addAt 14 _ _
    (isDepthTree_addAt 14 _ _
      (isDepthTree_addAt 14 _ _ (IsDepthTree.empty 14)))

private lemma natTree_get_stateContribTree (s u : ℕ) (hu : u < 9841) :
    NatTree.get 14 u (stateContribTree s) =
      ∑ j : Fin 3, if stepState9 s j = u then wordWeightNat s j * vCertFn s else 0 := by
  rw [stateContribTree_def, NatTree.zeros_def]
  dsimp only
  have hu14 : u < 2 ^ 14 := Nat.lt_trans hu (by norm_num)
  rw [natTree_get_addAt 14 u _ _
        (isDepthTree_addAt 14 _ _ (isDepthTree_addAt 14 _ _ (IsDepthTree.empty 14)))
        hu14 (by have := stepState9_lt_9841 s 2; omega),
      natTree_get_addAt 14 u _ _
        (isDepthTree_addAt 14 _ _ (IsDepthTree.empty 14))
        hu14 (by have := stepState9_lt_9841 s 1; omega),
      natTree_get_addAt 14 u _ _
        (IsDepthTree.empty 14)
        hu14 (by have := stepState9_lt_9841 s 0; omega)]
  simp only [NatTree.get_def.1, zero_add, Fin.sum_univ_three]
  simp only [eq_comm (a := u)]

private lemma accumRangeAux_spec : ∀ (fuel lo len : ℕ), len ≤ 2 ^ fuel →
    IsDepthTree 14 (accumRangeAux fuel lo len) ∧
      ∀ u : ℕ, u < 9841 →
        NatTree.get 14 u (accumRangeAux fuel lo len) =
          ∑ s ∈ Finset.Ico lo (lo + len),
            ∑ j : Fin 3, if stepState9 s j = u then wordWeightNat s j * vCertFn s else 0
  | 0, lo, len, hlen => by
    rw [accumRangeAux_def.1, NatTree.zeros_def]
    by_cases h0 : len = 0
    · subst h0
      refine ⟨IsDepthTree.empty 14, fun u _ ↦ by simp [NatTree.get_def.1]⟩
    · have h1 : len = 1 := by simp at hlen; omega
      subst h1
      refine ⟨stateContribTree_isDepthTree lo, fun u hu ↦ ?_⟩
      simp [Nat.Ico_succ_singleton, natTree_get_stateContribTree lo u hu]
  | fuel + 1, lo, len, hlen => by
    rw [accumRangeAux_def.2, NatTree.zeros_def]
    dsimp only
    by_cases h0 : len = 0
    · subst h0
      refine ⟨IsDepthTree.empty 14, fun u _ ↦ by simp [NatTree.get_def.1]⟩
    · have h0b : (len == 0) = false := beq_eq_false_iff_ne.2 h0
      rw [h0b]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : len = 1
      · subst h1
        refine ⟨stateContribTree_isDepthTree lo, fun u hu ↦ ?_⟩
        simp [Nat.Ico_succ_singleton, natTree_get_stateContribTree lo u hu]
      · have h1b : (len == 1) = false := beq_eq_false_iff_ne.2 h1
        rw [h1b]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hmid1 : len / 2 ≤ 2 ^ fuel := by rw [pow_succ'] at hlen; omega
        have hmid2 : len - len / 2 ≤ 2 ^ fuel := by rw [pow_succ'] at hlen; omega
        obtain ⟨hdL, hgL⟩ := accumRangeAux_spec fuel lo (len / 2) hmid1
        obtain ⟨hdR, hgR⟩ := accumRangeAux_spec fuel (lo + len / 2) (len - len / 2) hmid2
        refine ⟨isDepthTree_merge 14 hdL hdR, fun u hu ↦ ?_⟩
        have hsum_eq : lo + len / 2 + (len - len / 2) = lo + len := by omega
        have hcon := Finset.sum_Ico_consecutive
          (fun s ↦ ∑ j : Fin 3, if stepState9 s j = u then wordWeightNat s j * vCertFn s else 0)
          (show lo ≤ lo + len / 2 by omega)
          (show lo + len / 2 ≤ lo + len by omega)
        rw [natTree_get_merge 14 u hdL hdR, hgL u hu, hgR u hu, hsum_eq, ← hcon]

private def sliceSum (a b u : ℕ) : ℕ :=
  ∑ s ∈ Finset.Ico a b,
    ∑ j : Fin 3, if stepState9 s j = u then wordWeightNat s j * vCertFn s else 0

private def GoodTree (a b : ℕ) (t : NatTree) : Prop :=
  IsDepthTree 14 t ∧ ∀ u : ℕ, u < 9841 → NatTree.get 14 u t = sliceSum a b u

private lemma goodTree_of_sub {a b : ℕ} {t : NatTree} (hb : b = a + 164)
    (heq : accumRangeAux 16 a 164 = t) : GoodTree a b t := by
  subst hb heq
  exact accumRangeAux_spec 16 a 164 (by norm_num)

private lemma goodTree_merge {a m b : ℕ} {t1 t2 : NatTree}
    (h1 : GoodTree a m t1) (h2 : GoodTree m b t2)
    (ham : a ≤ m := by omega) (hmb : m ≤ b := by omega) :
    GoodTree a b (NatTree.merge 14 t1 t2) := by
  refine ⟨isDepthTree_merge 14 h1.1 h2.1, fun u hu ↦ ?_⟩
  rw [natTree_get_merge 14 u h1.1 h2.1, h1.2 u hu, h2.2 u hu]
  dsimp only [sliceSum]
  exact Finset.sum_Ico_consecutive
    (fun s ↦ ∑ j : Fin 3, if stepState9 s j = u then wordWeightNat s j * vCertFn s else 0)
    ham hmb

private lemma good_quadTree0 : GoodTree 0 2460 quadTree0Val := by
  have s0 : GoodTree 0 164 subTree0Val := goodTree_of_sub rfl subTree0_eq
  have s1 : GoodTree 164 328 subTree1Val := goodTree_of_sub rfl subTree1_eq
  have s2 : GoodTree 328 492 subTree2Val := goodTree_of_sub rfl subTree2_eq
  have s3 : GoodTree 492 656 subTree3Val := goodTree_of_sub rfl subTree3_eq
  have s4 : GoodTree 656 820 subTree4Val := goodTree_of_sub rfl subTree4_eq
  have s5 : GoodTree 820 984 subTree5Val := goodTree_of_sub rfl subTree5_eq
  have s6 : GoodTree 984 1148 subTree6Val := goodTree_of_sub rfl subTree6_eq
  have s7 : GoodTree 1148 1312 subTree7Val := goodTree_of_sub rfl subTree7_eq
  have s8 : GoodTree 1312 1476 subTree8Val := goodTree_of_sub rfl subTree8_eq
  have s9 : GoodTree 1476 1640 subTree9Val := goodTree_of_sub rfl subTree9_eq
  have s10 : GoodTree 1640 1804 subTree10Val := goodTree_of_sub rfl subTree10_eq
  have s11 : GoodTree 1804 1968 subTree11Val := goodTree_of_sub rfl subTree11_eq
  have s12 : GoodTree 1968 2132 subTree12Val := goodTree_of_sub rfl subTree12_eq
  have s13 : GoodTree 2132 2296 subTree13Val := goodTree_of_sub rfl subTree13_eq
  have s14 : GoodTree 2296 2460 subTree14Val := goodTree_of_sub rfl subTree14_eq
  have h := goodTree_merge
    (goodTree_merge
      (goodTree_merge s0 (goodTree_merge s1 s2))
      (goodTree_merge (goodTree_merge s3 s4) (goodTree_merge s5 s6)))
    (goodTree_merge
      (goodTree_merge (goodTree_merge s7 s8) (goodTree_merge s9 s10))
      (goodTree_merge (goodTree_merge s11 s12) (goodTree_merge s13 s14)))
  exact (quadTree0Expr_def.symm.trans quadTree0_eq) ▸ h

private lemma good_quadTree1 : GoodTree 2460 4920 quadTree1Val := by
  have s15 : GoodTree 2460 2624 subTree15Val := goodTree_of_sub rfl subTree15_eq
  have s16 : GoodTree 2624 2788 subTree16Val := goodTree_of_sub rfl subTree16_eq
  have s17 : GoodTree 2788 2952 subTree17Val := goodTree_of_sub rfl subTree17_eq
  have s18 : GoodTree 2952 3116 subTree18Val := goodTree_of_sub rfl subTree18_eq
  have s19 : GoodTree 3116 3280 subTree19Val := goodTree_of_sub rfl subTree19_eq
  have s20 : GoodTree 3280 3444 subTree20Val := goodTree_of_sub rfl subTree20_eq
  have s21 : GoodTree 3444 3608 subTree21Val := goodTree_of_sub rfl subTree21_eq
  have s22 : GoodTree 3608 3772 subTree22Val := goodTree_of_sub rfl subTree22_eq
  have s23 : GoodTree 3772 3936 subTree23Val := goodTree_of_sub rfl subTree23_eq
  have s24 : GoodTree 3936 4100 subTree24Val := goodTree_of_sub rfl subTree24_eq
  have s25 : GoodTree 4100 4264 subTree25Val := goodTree_of_sub rfl subTree25_eq
  have s26 : GoodTree 4264 4428 subTree26Val := goodTree_of_sub rfl subTree26_eq
  have s27 : GoodTree 4428 4592 subTree27Val := goodTree_of_sub rfl subTree27_eq
  have s28 : GoodTree 4592 4756 subTree28Val := goodTree_of_sub rfl subTree28_eq
  have s29 : GoodTree 4756 4920 subTree29Val := goodTree_of_sub rfl subTree29_eq
  have h := goodTree_merge
    (goodTree_merge
      (goodTree_merge s15 (goodTree_merge s16 s17))
      (goodTree_merge (goodTree_merge s18 s19) (goodTree_merge s20 s21)))
    (goodTree_merge
      (goodTree_merge (goodTree_merge s22 s23) (goodTree_merge s24 s25))
      (goodTree_merge (goodTree_merge s26 s27) (goodTree_merge s28 s29)))
  exact (quadTree1Expr_def.symm.trans quadTree1_eq) ▸ h

private lemma good_quadTree2 : GoodTree 4920 7380 quadTree2Val := by
  have s30 : GoodTree 4920 5084 subTree30Val := goodTree_of_sub rfl subTree30_eq
  have s31 : GoodTree 5084 5248 subTree31Val := goodTree_of_sub rfl subTree31_eq
  have s32 : GoodTree 5248 5412 subTree32Val := goodTree_of_sub rfl subTree32_eq
  have s33 : GoodTree 5412 5576 subTree33Val := goodTree_of_sub rfl subTree33_eq
  have s34 : GoodTree 5576 5740 subTree34Val := goodTree_of_sub rfl subTree34_eq
  have s35 : GoodTree 5740 5904 subTree35Val := goodTree_of_sub rfl subTree35_eq
  have s36 : GoodTree 5904 6068 subTree36Val := goodTree_of_sub rfl subTree36_eq
  have s37 : GoodTree 6068 6232 subTree37Val := goodTree_of_sub rfl subTree37_eq
  have s38 : GoodTree 6232 6396 subTree38Val := goodTree_of_sub rfl subTree38_eq
  have s39 : GoodTree 6396 6560 subTree39Val := goodTree_of_sub rfl subTree39_eq
  have s40 : GoodTree 6560 6724 subTree40Val := goodTree_of_sub rfl subTree40_eq
  have s41 : GoodTree 6724 6888 subTree41Val := goodTree_of_sub rfl subTree41_eq
  have s42 : GoodTree 6888 7052 subTree42Val := goodTree_of_sub rfl subTree42_eq
  have s43 : GoodTree 7052 7216 subTree43Val := goodTree_of_sub rfl subTree43_eq
  have s44 : GoodTree 7216 7380 subTree44Val := goodTree_of_sub rfl subTree44_eq
  have h := goodTree_merge
    (goodTree_merge
      (goodTree_merge s30 (goodTree_merge s31 s32))
      (goodTree_merge (goodTree_merge s33 s34) (goodTree_merge s35 s36)))
    (goodTree_merge
      (goodTree_merge (goodTree_merge s37 s38) (goodTree_merge s39 s40))
      (goodTree_merge (goodTree_merge s41 s42) (goodTree_merge s43 s44)))
  exact (quadTree2Expr_def.symm.trans quadTree2_eq) ▸ h

private lemma good_quadTree3 : GoodTree 7380 9840 quadTree3Val := by
  have s45 : GoodTree 7380 7544 subTree45Val := goodTree_of_sub rfl subTree45_eq
  have s46 : GoodTree 7544 7708 subTree46Val := goodTree_of_sub rfl subTree46_eq
  have s47 : GoodTree 7708 7872 subTree47Val := goodTree_of_sub rfl subTree47_eq
  have s48 : GoodTree 7872 8036 subTree48Val := goodTree_of_sub rfl subTree48_eq
  have s49 : GoodTree 8036 8200 subTree49Val := goodTree_of_sub rfl subTree49_eq
  have s50 : GoodTree 8200 8364 subTree50Val := goodTree_of_sub rfl subTree50_eq
  have s51 : GoodTree 8364 8528 subTree51Val := goodTree_of_sub rfl subTree51_eq
  have s52 : GoodTree 8528 8692 subTree52Val := goodTree_of_sub rfl subTree52_eq
  have s53 : GoodTree 8692 8856 subTree53Val := goodTree_of_sub rfl subTree53_eq
  have s54 : GoodTree 8856 9020 subTree54Val := goodTree_of_sub rfl subTree54_eq
  have s55 : GoodTree 9020 9184 subTree55Val := goodTree_of_sub rfl subTree55_eq
  have s56 : GoodTree 9184 9348 subTree56Val := goodTree_of_sub rfl subTree56_eq
  have s57 : GoodTree 9348 9512 subTree57Val := goodTree_of_sub rfl subTree57_eq
  have s58 : GoodTree 9512 9676 subTree58Val := goodTree_of_sub rfl subTree58_eq
  have s59 : GoodTree 9676 9840 subTree59Val := goodTree_of_sub rfl subTree59_eq
  have h := goodTree_merge
    (goodTree_merge
      (goodTree_merge s45 (goodTree_merge s46 s47))
      (goodTree_merge (goodTree_merge s48 s49) (goodTree_merge s50 s51)))
    (goodTree_merge
      (goodTree_merge (goodTree_merge s52 s53) (goodTree_merge s54 s55))
      (goodTree_merge (goodTree_merge s56 s57) (goodTree_merge s58 s59)))
  exact (quadTree3Expr_def.symm.trans quadTree3_eq) ▸ h

private lemma good_mergedIncomingVal : GoodTree 0 9840 mergedIncomingVal := by
  have h := goodTree_merge
    (goodTree_merge good_quadTree0 good_quadTree1)
    (goodTree_merge good_quadTree2 good_quadTree3)
  exact (mergedQuadExpr_def.symm.trans mergedQuad_eq) ▸ h

private lemma incomingWeight9Val_eq {u : ℕ} (hu : u < 9841) :
    incomingWeight9Val u =
      ∑ s ∈ Finset.range 9840,
        ∑ j : Fin 3, if stepState9 s j = u then wordWeightNat s j * vCertFn s else 0 := by
  rw [incomingWeight9Val_def]
  rw [good_mergedIncomingVal.2 u hu]
  dsimp only [sliceSum]
  rw [Finset.range_eq_Ico]

private lemma vCertFn_3280 : vCertFn 3280 = 268435456 := by decide

private lemma vCertFn_9840 : vCertFn 9840 = 88203188 := by decide

private lemma incomingWeight9Val_le {u : ℕ} (hu : u < 9841) (hne : u ≠ 3280) :
    incomingWeight9Val u ≤ 268435456 * vCertFn u := by
  have hslice : ∀ lo len : ℕ, len ≤ 2 ^ 16 → subinvariantSliceOk lo len = true →
      lo ≤ u → u < lo + len → incomingWeight9Val u ≤ 268435456 * vCertFn u := by
    intro lo len hlen hok hlo hhi
    rw [subinvariantSliceOk_def] at hok
    have hitem := (allRangeAux_iff 16 lo len _ hlen).1 hok u hlo hhi
    have hne_b : (u == 3280) = false := beq_eq_false_iff_ne.2 hne
    rw [hne_b] at hitem
    simpa using hitem
  by_cases h0 : u < 2461
  · exact hslice 0 2461 (by norm_num) subinvariant0_decide (by omega) (by omega)
  · by_cases h1 : u < 4922
    · exact hslice 2461 2461 (by norm_num) subinvariant1_decide (by omega) (by omega)
    · by_cases h2 : u < 7383
      · exact hslice 4922 2461 (by norm_num) subinvariant2_decide (by omega) (by omega)
      · exact hslice 7383 2458 (by norm_num) subinvariant3_decide (by omega) (by omega)

private noncomputable def encodeState9 : VSet 9 ⊕ Unit → Fin 9841
  | Sum.inl v => ⟨(equivVSet9.symm v).val, by have := (equivVSet9.symm v).isLt; omega⟩
  | Sum.inr () => ⟨9840, by decide⟩

private lemma encodeState9_injective : Function.Injective encodeState9 := by
  intro x y hxy
  cases x with
  | inl v₁ =>
    cases y with
    | inl v₂ =>
      dsimp only [encodeState9] at hxy
      have hv := congrArg Fin.val hxy
      exact congrArg Sum.inl (equivVSet9.symm.injective (Fin.ext hv))
    | inr _ =>
      dsimp only [encodeState9] at hxy
      have hv := congrArg Fin.val hxy
      dsimp at hv
      have := (equivVSet9.symm v₁).isLt
      omega
  | inr _ =>
    cases y with
    | inl v₂ =>
      dsimp only [encodeState9] at hxy
      have hv := congrArg Fin.val hxy
      dsimp at hv
      have := (equivVSet9.symm v₂).isLt
      omega
    | inr _ => rfl

private lemma encodeState9_ostar :
    encodeState9 (Sum.inl (ostarV (by decide : 2 ≤ 9))) = ⟨3280, by decide⟩ := by
  apply Fin.ext
  dsimp only [encodeState9]
  have h3280 : equivVSet9 ⟨3280, by decide⟩ = ostarV (by decide : 2 ≤ 9) := by
    rw [equivVSet9_apply]
    exact decodeVSet9_3280
  rw [← h3280, Equiv.symm_apply_apply]

private lemma encodeState9_stepWord (s : Fin 9840) (j : Fin 3) :
    (encodeState9 (stepWord 9 (equivVSet9 s) j)).val = stepState9 s.val j := by
  rw [equivVSet9_apply, stepWord_decodeVSet9]
  split_ifs with hlt
  · dsimp only [encodeState9]
    rw [← equivVSet9_apply, Equiv.symm_apply_apply]
  · have hlt9841 := stepState9_lt_9841 s.val j
    dsimp only [encodeState9]
    omega

private noncomputable def vCertVec (x : VSet 9 ⊕ Unit) : ℝ :=
  (vCertFn (encodeState9 x).val : ℝ) / (268435456 : ℝ)

private lemma vCertVec_nonneg (x : VSet 9 ⊕ Unit) : 0 ≤ vCertVec x := by
  dsimp only [vCertVec]; positivity

private lemma vCertVec_ostar : vCertVec (Sum.inl (ostarV (by decide : 2 ≤ 9))) = 1 := by
  dsimp only [vCertVec]
  rw [encodeState9_ostar, vCertFn_3280]
  norm_num

private lemma vCertVec_inr : vCertVec (Sum.inr ()) = (88203188 : ℝ) / (268435456 : ℝ) := by
  dsimp only [vCertVec, encodeState9]
  rw [vCertFn_9840]
  norm_num

private noncomputable def deltaCert : ℝ := 1483 / 2000

private lemma subinvariant_vCertVec {x : VSet 9 ⊕ Unit}
    (hne : x ≠ Sum.inl (ostarV (by decide : 2 ≤ 9))) :
    ∑ y : VSet 9 ⊕ Unit, matrixB 9 deltaCert x y * vCertVec y ≤ vCertVec x := by
  rw [Fintype.sum_sum_type]
  simp only [matrixB_inr_eq_zero 9 deltaCert, zero_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_unique, one_smul, add_zero]
  rw [← Equiv.sum_comp equivVSet9]
  have hterm_le : ∀ s : Fin 9840,
      matrixB 9 deltaCert x (Sum.inl (equivVSet9 s)) * vCertVec (Sum.inl (equivVSet9 s)) ≤
        ((∑ j : Fin 3, if stepState9 s.val j = (encodeState9 x).val then
            wordWeightNat s.val j * vCertFn s.val else 0 : ℕ) : ℝ) /
          ((268435456 : ℝ) * (268435456 : ℝ)) := by
    intro s
    simp only [matrixB_def, Matrix.of_apply, Nat.cast_sum, Nat.cast_ite, Nat.cast_mul,
      Nat.cast_zero, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hiff : stepWord 9 (equivVSet9 s) j = x ↔ stepState9 s.val j = (encodeState9 x).val := by
      rw [← encodeState9_stepWord s j]
      exact ⟨fun h ↦ congrArg (fun z ↦ (encodeState9 z).val) h,
        fun h ↦ encodeState9_injective (Fin.ext h)⟩
    by_cases hcond : stepState9 s.val j = (encodeState9 x).val
    · have hcond' : stepWord 9 (equivVSet9 s) j = x := hiff.2 hcond
      simp only [hcond', hcond, ↓reduceIte]
      have hw_le : maxInvRpow (equivVSet9 s).1 j
          (3 * deltaCert + lambdaConst * (1 - deltaCert)) ≤
          (wordWeightNat s.val j : ℝ) / (268435456 : ℝ) := by
        rw [equivVSet9_apply, decodeVSet9_val]
        simpa [deltaCert] using maxInvRpow_le_wordWeightNat s.val j
      have hv_eq : vCertVec (Sum.inl (equivVSet9 s)) = (vCertFn s.val : ℝ) / (268435456 : ℝ) := by
        dsimp only [vCertVec, encodeState9]
        rw [Equiv.symm_apply_apply]
      rw [hv_eq, ← div_mul_div_comm]
      exact mul_le_mul_of_nonneg_right hw_le (by positivity)
    · have hcond' : stepWord 9 (equivVSet9 s) j ≠ x := fun h ↦ hcond (hiff.1 h)
      simp [hcond', hcond]
  have hsum_le :
      (∑ s : Fin 9840, matrixB 9 deltaCert x (Sum.inl (equivVSet9 s)) *
        vCertVec (Sum.inl (equivVSet9 s))) ≤
      ((incomingWeight9Val (encodeState9 x).val : ℕ) : ℝ) /
        ((268435456 : ℝ) * (268435456 : ℝ)) := by
    calc (∑ s : Fin 9840, matrixB 9 deltaCert x (Sum.inl (equivVSet9 s)) *
          vCertVec (Sum.inl (equivVSet9 s)))
        ≤ ∑ s : Fin 9840, ((∑ j : Fin 3, if stepState9 s.val j = (encodeState9 x).val then
              wordWeightNat s.val j * vCertFn s.val else 0 : ℕ) : ℝ) /
            ((268435456 : ℝ) * (268435456 : ℝ)) :=
          Finset.sum_le_sum fun s _ ↦ hterm_le s
      _ = ((∑ s ∈ Finset.range 9840,
            ∑ j : Fin 3, if stepState9 s j = (encodeState9 x).val then
              wordWeightNat s j * vCertFn s else 0 : ℕ) : ℝ) /
            ((268435456 : ℝ) * (268435456 : ℝ)) := by
          rw [← Finset.sum_div, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun s ↦
            ∑ j : Fin 3, if stepState9 s j = (encodeState9 x).val then
              wordWeightNat s j * vCertFn s else 0)]
      _ = ((incomingWeight9Val (encodeState9 x).val : ℕ) : ℝ) /
            ((268435456 : ℝ) * (268435456 : ℝ)) := by
          rw [incomingWeight9Val_eq (encodeState9 x).isLt]
  have hne_idx : (encodeState9 x).val ≠ 3280 := by
    intro heq
    apply hne
    apply encodeState9_injective
    rw [encodeState9_ostar]
    exact Fin.ext heq
  have hcert : ((incomingWeight9Val (encodeState9 x).val : ℕ) : ℝ) ≤
      (268435456 : ℝ) * (vCertFn (encodeState9 x).val : ℝ) := by
    exact_mod_cast incomingWeight9Val_le (encodeState9 x).isLt hne_idx
  refine hsum_le.trans ?_
  rw [div_le_iff₀ (by positivity)]
  dsimp only [vCertVec]
  calc ((incomingWeight9Val (encodeState9 x).val : ℕ) : ℝ)
      ≤ (268435456 : ℝ) * (vCertFn (encodeState9 x).val : ℝ) := hcert
    _ = (vCertFn (encodeState9 x).val : ℝ) / 268435456 * (268435456 * 268435456) := by ring

private lemma matrixB_9_ostar_pow_eq_zero (k : ℕ) (z : VSet 9 ⊕ Unit) :
    (matrixB 9 deltaCert ^ (k + 1)) (Sum.inl (ostarV (by decide : 2 ≤ 9))) z = 0 := by
  rw [pow_succ', Matrix.mul_apply]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  rw [matrixB_ostar_eq_zero, zero_mul]

private lemma sum_matrixB_9_pow_le_vCertVec (N : ℕ) (x : VSet 9 ⊕ Unit) :
    ∑ j ∈ Finset.range N,
      (matrixB 9 deltaCert ^ (j + 1)) x (Sum.inl (ostarV (by decide : 2 ≤ 9))) ≤
      vCertVec x := by
  induction N generalizing x with
  | zero =>
    simp [vCertVec_nonneg]
  | succ N ih =>
    by_cases hx : x = Sum.inl (ostarV (by decide : 2 ≤ 9))
    · subst hx
      simp [matrixB_9_ostar_pow_eq_zero, vCertVec_nonneg]
    · rw [Finset.sum_range_succ']
      have hswap :
          (∑ j ∈ Finset.range N,
            (matrixB 9 deltaCert ^ (j + 1 + 1)) x (Sum.inl (ostarV (by decide : 2 ≤ 9)))) =
          ∑ y : VSet 9 ⊕ Unit, matrixB 9 deltaCert x y *
            (∑ j ∈ Finset.range N,
              (matrixB 9 deltaCert ^ (j + 1)) y (Sum.inl (ostarV (by decide : 2 ≤ 9)))) := by
        simp only [pow_succ', Matrix.mul_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
      rw [hswap, pow_one]
      have hsplit :
          (∑ y : VSet 9 ⊕ Unit, matrixB 9 deltaCert x y *
            (∑ j ∈ Finset.range N,
              (matrixB 9 deltaCert ^ (j + 1)) y (Sum.inl (ostarV (by decide : 2 ≤ 9))))) ≤
          ∑ y : VSet 9 ⊕ Unit,
            if y = Sum.inl (ostarV (by decide : 2 ≤ 9)) then 0
            else matrixB 9 deltaCert x y * vCertVec y := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        by_cases hy : y = Sum.inl (ostarV (by decide : 2 ≤ 9))
        · subst hy
          simp [matrixB_9_ostar_pow_eq_zero]
        · simp only [hy, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left (ih y) (matrixB_nonneg 9 deltaCert x y)
      have hcomb :
          (∑ y : VSet 9 ⊕ Unit,
            if y = Sum.inl (ostarV (by decide : 2 ≤ 9)) then 0
            else matrixB 9 deltaCert x y * vCertVec y) +
            matrixB 9 deltaCert x (Sum.inl (ostarV (by decide : 2 ≤ 9))) =
          ∑ y : VSet 9 ⊕ Unit, matrixB 9 deltaCert x y * vCertVec y := by
        have hite :
            (∑ y : VSet 9 ⊕ Unit,
              if y = Sum.inl (ostarV (by decide : 2 ≤ 9)) then
                matrixB 9 deltaCert x y * vCertVec y
              else 0) +
            (∑ y : VSet 9 ⊕ Unit,
              if y = Sum.inl (ostarV (by decide : 2 ≤ 9)) then 0
              else matrixB 9 deltaCert x y * vCertVec y) =
            ∑ y : VSet 9 ⊕ Unit, matrixB 9 deltaCert x y * vCertVec y := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          split_ifs <;> ring
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, vCertVec_ostar, mul_one] at hite
        linarith
      linarith [subinvariant_vCertVec hx]

private lemma matrixB_9_ostar_summable :
    Summable fun j : ℕ ↦
      (matrixB 9 deltaCert ^ (j + 1)) (Sum.inr ()) (Sum.inl (ostarV (by decide : 2 ≤ 9))) :=
  summable_of_sum_range_le (fun j ↦ matrixB_pow_nonneg 9 deltaCert (j + 1) _ _)
    (fun N ↦ sum_matrixB_9_pow_le_vCertVec N (Sum.inr ()))

private lemma tsum_matrixB_9_ostar_le :
    (∑' j : ℕ,
      (matrixB 9 deltaCert ^ (j + 1)) (Sum.inr ()) (Sum.inl (ostarV (by decide : 2 ≤ 9)))) ≤
      (88203188 : ℝ) / (268435456 : ℝ) := by
  rw [← vCertVec_inr]
  exact Real.tsum_le_of_sum_range_le (fun j ↦ matrixB_pow_nonneg 9 deltaCert (j + 1) _ _)
    (fun N ↦ sum_matrixB_9_pow_le_vCertVec N (Sum.inr ()))

/-! ## Part 5: Tail series bound at $m = 9, \delta = 1483/2000$ and Theorem 1.1 -/

private lemma deltaCert_gt_threshold :
    (1 - lambdaConst) / (3 - lambdaConst) < deltaCert := by
  have hlt := lambdaConst_lt_one
  have hpos := lambdaConst_pos
  have hden : 0 < 3 - lambdaConst := by linarith
  rw [div_lt_iff₀ hden]
  dsimp only [deltaCert]
  linarith

private lemma expCert_ge_2463 :
    (2463 : ℝ) / 1000 ≤ 3 * deltaCert + lambdaConst * (1 - deltaCert) := by
  have h1 : (2463 : ℝ) / 1000 ≤ 1165 / 473 := by norm_num
  exact h1.trans (by simpa [deltaCert] using exponent_ge_1165_div_473)

private lemma subExpCert_ge_2385 :
    (2385 : ℝ) / 10000 ≤ lambdaConst * (1 - deltaCert) := by
  have hlam : lambdaConst = 3 / 2 - (Real.sqrt 3)⁻¹ := by
    rw [lambdaConst_def]; ring
  rw [hlam]
  have hsq : (489082 : ℝ) ≤ 282377 * Real.sqrt 3 := by
    have h1 : (489082 : ℝ) ^ 2 ≤ (282377 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hinv : (Real.sqrt 3)⁻¹ ≤ (282377 : ℝ) / 489082 := by
    rw [inv_le_comm₀ (Real.sqrt_pos.2 (by norm_num)) (by positivity)]
    linarith
  dsimp only [deltaCert]
  linarith

private lemma eight_inv_rpow_deltaCert_le :
    1 / (8 : ℝ) ^ deltaCert ≤ (21398 : ℝ) / 100000 := by
  have hnat : natPow 100000 2000 * natPow 1 1483 ≤ natPow 8 1483 * natPow 21398 2000 := by decide
  have hge : ((100000 : ℕ) : ℝ) / ((21398 : ℕ) : ℝ) ≤
      (((8 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ (((1483 : ℕ) : ℝ) / ((2000 : ℕ) : ℝ)) :=
    rpow_rat_ge_of_nat_pow (a := 8) (b := 1) (u := 100000) (S := 21398) (p := 1483) (q := 2000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hnat
  push_cast at hge
  simp only [div_one] at hge
  dsimp only [deltaCert]
  rw [one_div, inv_le_comm₀ (Real.rpow_pos_of_pos (by norm_num) _) (by positivity)]
  linarith

private lemma tail_head_term_le {idx : ℕ} (hidx : idx < 191) :
    seqA deltaCert (9 + idx) * (∏ i ∈ Finset.Ico 9 (9 + idx), seqB deltaCert i) ≤
      ((tailProdFn idx * (100000 * tailBaseFn idx + 21398 * tailSubFn idx) : ℕ) : ℝ) /
        ((100000 : ℝ) * (2 ^ 60 : ℝ)) := by
  have hall := (allRange_iff (by norm_num) _).1 tailBounds_decide idx hidx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  set k : ℕ := 9 + idx
  have hu_pos : (0 : ℝ) < ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) := by positivity
  have hu_le1 : ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    linarith
  have hb_rat : (((k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) ^ ((2463 : ℝ) / 1000) ≤
      (tailBaseFn idx : ℝ) / ((1073741824 : ℕ) : ℝ) :=
    rpow_rat_le_of_nat_pow (a := k + 1) (b := 2 * k + 1) (u := tailBaseFn idx)
      (S := 1073741824) (p := 2463) (q := 1000)
      (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hall.1.1
  have hs_rat : (((k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) ^ ((2385 : ℝ) / 10000) ≤
      (tailSubFn idx : ℝ) / ((1073741824 : ℕ) : ℝ) :=
    rpow_rat_le_of_nat_pow (a := k + 1) (b := 2 * k + 1) (u := tailSubFn idx)
      (S := 1073741824) (p := 2385) (q := 10000)
      (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hall.1.2
  have hp_rat : ((11 : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ ((2463 : ℝ) / 1000) ≤
      (tailProdFn idx : ℝ) / ((1073741824 : ℕ) : ℝ) :=
    rpow_rat_le_of_nat_pow (a := 11) (b := k + 2) (u := tailProdFn idx)
      (S := 1073741824) (p := 2463) (q := 1000)
      (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hall.2
  have hb_le : (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) ^
      (3 * deltaCert + lambdaConst * (1 - deltaCert)) ≤
      (tailBaseFn idx : ℝ) / (2 ^ 30 : ℝ) := by
    refine (Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le1 expCert_ge_2463).trans ?_
    push_cast at hb_rat
    simpa [show (1073741824 : ℝ) = 2 ^ 30 by norm_num] using hb_rat
  have hs_le : (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) ^ (lambdaConst * (1 - deltaCert)) ≤
      (tailSubFn idx : ℝ) / (2 ^ 30 : ℝ) := by
    refine (Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le1 subExpCert_ge_2385).trans ?_
    push_cast at hs_rat
    simpa [show (1073741824 : ℝ) = 2 ^ 30 by norm_num] using hs_rat
  have hA_le : seqA deltaCert k ≤
      ((100000 : ℝ) * (tailBaseFn idx : ℝ) + 21398 * (tailSubFn idx : ℝ)) /
        ((100000 : ℝ) * (2 ^ 30 : ℝ)) := by
    rw [seqA_def]
    have hmul : (1 / (8 : ℝ) ^ deltaCert) *
        (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) ^ (lambdaConst * (1 - deltaCert)) ≤
        ((21398 : ℝ) / 100000) * ((tailSubFn idx : ℝ) / (2 ^ 30 : ℝ)) :=
      mul_le_mul eight_inv_rpow_deltaCert_le hs_le (by positivity) (by positivity)
    linarith [show (tailBaseFn idx : ℝ) / (2 ^ 30 : ℝ) +
        ((21398 : ℝ) / 100000) * ((tailSubFn idx : ℝ) / (2 ^ 30 : ℝ)) =
      ((100000 : ℝ) * (tailBaseFn idx : ℝ) + 21398 * (tailSubFn idx : ℝ)) /
        ((100000 : ℝ) * (2 ^ 30 : ℝ)) by ring]
  have hprod_le : (∏ i ∈ Finset.Ico 9 (9 + idx), seqB deltaCert i) ≤
      (tailProdFn idx : ℝ) / (2 ^ 30 : ℝ) := by
    rw [prod_seqB_eq]
    have hbase_pos : (0 : ℝ) < ((9 : ℕ) + 2 : ℝ) / ((9 : ℕ) + idx + 2 : ℝ) := by positivity
    have hbase_le1 : ((9 : ℕ) + 2 : ℝ) / ((9 : ℕ) + idx + 2 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ (idx : ℝ) := Nat.cast_nonneg _
      linarith
    refine (Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le1 expCert_ge_2463).trans ?_
    push_cast at hp_rat
    have h92 : ((9 : ℕ) : ℝ) + 2 = 11 := by norm_num
    rw [h92]
    simpa [k, show (1073741824 : ℝ) = 2 ^ 30 by norm_num] using hp_rat
  calc seqA deltaCert (9 + idx) * (∏ i ∈ Finset.Ico 9 (9 + idx), seqB deltaCert i)
      ≤ (((100000 : ℝ) * (tailBaseFn idx : ℝ) + 21398 * (tailSubFn idx : ℝ)) /
          ((100000 : ℝ) * (2 ^ 30 : ℝ))) * ((tailProdFn idx : ℝ) / (2 ^ 30 : ℝ)) :=
        mul_le_mul hA_le hprod_le
          (Finset.prod_nonneg fun _ _ ↦ (seqB_pos deltaCert _).le) (by positivity)
    _ = ((tailProdFn idx * (100000 * tailBaseFn idx + 21398 * tailSubFn idx) : ℕ) : ℝ) /
          ((100000 : ℝ) * (2 ^ 60 : ℝ)) := by
        push_cast
        ring

private lemma tailHeadSum_tight_le : tailHeadSum ≤ 346300000000000000000000 := by decide

private lemma tail_head_sum_le :
    (∑ r ∈ Finset.range 191,
      seqA deltaCert (9 + r) * (∏ i ∈ Finset.Ico 9 (9 + r), seqB deltaCert i)) ≤
      (346300000000000000000000 : ℝ) / ((100000 : ℝ) * (2 ^ 60 : ℝ)) := by
  calc (∑ r ∈ Finset.range 191,
        seqA deltaCert (9 + r) * (∏ i ∈ Finset.Ico 9 (9 + r), seqB deltaCert i))
      ≤ ∑ r ∈ Finset.range 191,
          ((tailProdFn r * (100000 * tailBaseFn r + 21398 * tailSubFn r) : ℕ) : ℝ) /
            ((100000 : ℝ) * (2 ^ 60 : ℝ)) :=
        Finset.sum_le_sum fun r hr ↦ tail_head_term_le (Finset.mem_range.1 hr)
    _ = ((tailHeadSum : ℕ) : ℝ) / ((100000 : ℝ) * (2 ^ 60 : ℝ)) := by
        have hsum :
            (∑ r ∈ Finset.range 191,
              tailProdFn r * (100000 * tailBaseFn r + 21398 * tailSubFn r)) = tailHeadSum := by
          rw [tailHeadSum_def]
          exact (sumRange_eq (n := 191) (by norm_num) _).symm
        rw [← Finset.sum_div, ← Nat.cast_sum, hsum]
    _ ≤ (346300000000000000000000 : ℝ) / ((100000 : ℝ) * (2 ^ 60 : ℝ)) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast tailHeadSum_tight_le

private lemma seqA_ge_200_le {k : ℕ} (hk : 200 ≤ k) : seqA deltaCert k ≤ (364 : ℝ) / 1000 := by
  have hu_pos : (0 : ℝ) < ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) := by positivity
  have hu_le : ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) ≤ (201 : ℝ) / 401 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (200 : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk
    linarith
  have hb_nat : natPow 201 2463 * natPow 10000 1000 ≤ natPow 1825 1000 * natPow 401 2463 := by
    decide
  have hs_nat : natPow 201 2385 * natPow 10000 10000 ≤ natPow 8482 10000 * natPow 401 2385 := by
    decide
  have hb_rat : ((201 : ℝ) / 401) ^ ((2463 : ℝ) / 1000) ≤ (1825 : ℝ) / 10000 :=
    rpow_rat_le_of_nat_pow (a := 201) (b := 401) (u := 1825) (S := 10000) (p := 2463) (q := 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb_nat
  have hs_rat : ((201 : ℝ) / 401) ^ ((2385 : ℝ) / 10000) ≤ (8482 : ℝ) / 10000 :=
    rpow_rat_le_of_nat_pow (a := 201) (b := 401) (u := 8482) (S := 10000) (p := 2385) (q := 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs_nat
  have hb_le : (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) ^
      (3 * deltaCert + lambdaConst * (1 - deltaCert)) ≤ (1825 : ℝ) / 10000 :=
    (Real.rpow_le_rpow_of_exponent_ge hu_pos (hu_le.trans (by norm_num)) expCert_ge_2463).trans
      ((Real.rpow_le_rpow hu_pos.le hu_le (by norm_num)).trans hb_rat)
  have hs_le : (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) ^ (lambdaConst * (1 - deltaCert)) ≤
      (8482 : ℝ) / 10000 :=
    (Real.rpow_le_rpow_of_exponent_ge hu_pos (hu_le.trans (by norm_num)) subExpCert_ge_2385).trans
      ((Real.rpow_le_rpow hu_pos.le hu_le (by norm_num)).trans hs_rat)
  rw [seqA_def]
  have hmul : (1 / (8 : ℝ) ^ deltaCert) *
      (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) ^ (lambdaConst * (1 - deltaCert)) ≤
      ((21398 : ℝ) / 100000) * ((8482 : ℝ) / 10000) :=
    mul_le_mul eight_inv_rpow_deltaCert_le hs_le (by positivity) (by positivity)
  linarith

private lemma rpow_neg_2463_le_diff {x : ℝ} (hx : 1 ≤ x) :
    (x + 1) ^ (-(2463 : ℝ) / 1000) ≤
      ((1000 : ℝ) / 1463) * (x ^ (-(1463 : ℝ) / 1000) - (x + 1) ^ (-(1463 : ℝ) / 1000)) := by
  set q : ℝ := 1463 / 1000
  let g : ℝ → ℝ := fun t ↦ -(t ^ (-q)) / q
  have hx_pos : 0 < x := by linarith
  have hcont : ContinuousOn g (Set.Icc x (x + 1)) := by
    refine ContinuousOn.div_const (ContinuousOn.neg ?_) q
    exact ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (by linarith [ht.1])
  have hdiff : ∀ t ∈ Set.Ioo x (x + 1), HasDerivAt g (t ^ (-(q + 1))) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ (-q)) ((-q) * t ^ (-q - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
    have hd2 : HasDerivAt g (-((-q) * t ^ (-q - 1)) / q) t := (hd1.neg).div_const q
    have hq_ne : q ≠ 0 := by dsimp [q]; norm_num
    have hsimp : -((-q) * t ^ (-q - 1)) / q = t ^ (-(q + 1)) := by
      have hexp : -q - 1 = -(q + 1) := by ring
      rw [hexp]
      field_simp [hq_ne]
    rwa [hsimp] at hd2
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope (f := g) (f' := fun t : ℝ ↦ t ^ (-(q + 1)))
      (by linarith : x < x + 1) hcont hdiff
  have hc_pos : 0 < c := by linarith [hc.1]
  have hmono : (x + 1) ^ (-(q + 1)) ≤ c ^ (-(q + 1)) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by dsimp [q]; norm_num)
  have hval : c ^ (-(q + 1)) =
      ((1000 : ℝ) / 1463) * (x ^ (-q) - (x + 1) ^ (-q)) := by
    rw [hslope]
    dsimp only [g, q]
    field_simp
    ring
  have hq1 : -(2463 : ℝ) / 1000 = -(q + 1) := by dsimp [q]; norm_num
  have hq0 : -(1463 : ℝ) / 1000 = -q := by dsimp [q]; norm_num
  rw [hq1, hq0]
  exact hmono.trans_eq hval

private lemma tail_rem_sum_le (N : ℕ) :
    (∑ s ∈ Finset.range N,
      seqA deltaCert (200 + s) * (∏ i ∈ Finset.Ico 9 (200 + s), seqB deltaCert i)) ≤
      ((364 : ℝ) / 1000) * ((1000 : ℝ) / 1463) * (368 : ℝ) * ((428 : ℝ) / 1000000) := by
  have h11_nat : natPow 11 2463 * natPow 1 1000 ≤ natPow 368 1000 * natPow 1 2463 := by decide
  have h201_nat : natPow 1 1463 * natPow 1000000 1000 ≤ natPow 428 1000 * natPow 201 1463 := by
    decide
  have h11_rat : (((11 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ (((2463 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ)) ≤
      ((368 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) :=
    rpow_rat_le_of_nat_pow (a := 11) (b := 1) (u := 368) (S := 1) (p := 2463) (q := 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h11_nat
  push_cast at h11_rat
  have h201_rat : (((1 : ℕ) : ℝ) / ((201 : ℕ) : ℝ)) ^ (((1463 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ)) ≤
      ((428 : ℕ) : ℝ) / ((1000000 : ℕ) : ℝ) :=
    rpow_rat_le_of_nat_pow (a := 1) (b := 201) (u := 428) (S := 1000000) (p := 1463) (q := 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h201_nat
  push_cast at h201_rat
  have h201_neg : (201 : ℝ) ^ (-(1463 : ℝ) / 1000) ≤ (428 : ℝ) / 1000000 := by
    have heq : (201 : ℝ) ^ (-(1463 : ℝ) / 1000) = ((1 : ℝ) / 201) ^ ((1463 : ℝ) / 1000) := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      congr 1; norm_num
    rwa [heq]
  have htele :
      (∑ s ∈ Finset.range N, ((200 + s + 2 : ℝ)) ^ (-(2463 : ℝ) / 1000)) ≤
        ((1000 : ℝ) / 1463) * (201 : ℝ) ^ (-(1463 : ℝ) / 1000) := by
    calc (∑ s ∈ Finset.range N, ((200 + s + 2 : ℝ)) ^ (-(2463 : ℝ) / 1000))
        ≤ ∑ s ∈ Finset.range N, ((1000 : ℝ) / 1463) *
            (((201 + s : ℝ)) ^ (-(1463 : ℝ) / 1000) -
              ((201 + (s + 1 : ℕ) : ℝ)) ^ (-(1463 : ℝ) / 1000)) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          have h1 : (200 + s + 2 : ℝ) = ((201 + s : ℝ)) + 1 := by ring
          have h2 : (201 + (s + 1 : ℕ) : ℝ) = ((201 + s : ℝ)) + 1 := by push_cast; ring
          rw [h1, h2]
          refine rpow_neg_2463_le_diff ?_
          have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
          linarith
      _ = ((1000 : ℝ) / 1463) *
            (((201 + (0 : ℕ) : ℝ)) ^ (-(1463 : ℝ) / 1000) -
              ((201 + N : ℝ)) ^ (-(1463 : ℝ) / 1000)) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub' (fun s : ℕ ↦
            ((201 + s : ℝ)) ^ (-(1463 : ℝ) / 1000)) N]
      _ ≤ ((1000 : ℝ) / 1463) * (201 : ℝ) ^ (-(1463 : ℝ) / 1000) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simp only [Nat.cast_zero, add_zero]
          have : 0 ≤ ((201 + N : ℝ)) ^ (-(1463 : ℝ) / 1000) := by positivity
          linarith
  have hprod_bound : ∀ s : ℕ,
      (∏ i ∈ Finset.Ico 9 (200 + s), seqB deltaCert i) ≤
        (368 : ℝ) * ((200 + s + 2 : ℝ)) ^ (-(2463 : ℝ) / 1000) := by
    intro s
    have heq : 200 + s = 9 + (191 + s) := by omega
    rw [heq, prod_seqB_eq]
    have hbase_pos : (0 : ℝ) < ((9 : ℕ) + 2 : ℝ) / ((9 : ℕ) + (191 + s) + 2 : ℝ) := by positivity
    have hbase_le1 : ((9 : ℕ) + 2 : ℝ) / ((9 : ℕ) + (191 + s) + 2 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
      linarith
    push_cast at hbase_pos hbase_le1 ⊢
    have h1 := Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le1 expCert_ge_2463
    refine h1.trans ?_
    have hcast : ((9 : ℝ) + 2) / ((9 : ℝ) + (191 + (s : ℝ)) + 2) =
        (11 : ℝ) / (200 + s + 2 : ℝ) := by ring
    rw [hcast, Real.div_rpow (by norm_num) (by positivity), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity)]
    have hneg_eq : -((2463 : ℝ) / 1000) = -(2463 : ℝ) / 1000 := by ring
    rw [hneg_eq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa using h11_rat
  have hterm_eq : ∀ s : ℕ, (200 + (s : ℝ) + 2) = 202 + (s : ℝ) := fun s ↦ by ring
  calc (∑ s ∈ Finset.range N,
        seqA deltaCert (200 + s) * (∏ i ∈ Finset.Ico 9 (200 + s), seqB deltaCert i))
      ≤ ∑ s ∈ Finset.range N,
          ((364 : ℝ) / 1000) * ((368 : ℝ) * ((200 + s + 2 : ℝ)) ^ (-(2463 : ℝ) / 1000)) := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        exact mul_le_mul (seqA_ge_200_le (by omega)) (hprod_bound s)
          (Finset.prod_nonneg fun _ _ ↦ (seqB_pos deltaCert _).le) (by positivity)
    _ = ((364 : ℝ) / 1000) * (368 : ℝ) *
          (∑ s ∈ Finset.range N, ((200 + s + 2 : ℝ)) ^ (-(2463 : ℝ) / 1000)) := by
        simp only [hterm_eq, ← Finset.mul_sum]
        ring
    _ ≤ ((364 : ℝ) / 1000) * (368 : ℝ) *
          (((1000 : ℝ) / 1463) * (201 : ℝ) ^ (-(1463 : ℝ) / 1000)) :=
        mul_le_mul_of_nonneg_left htele (by positivity)
    _ ≤ ((364 : ℝ) / 1000) * (368 : ℝ) *
          (((1000 : ℝ) / 1463) * ((428 : ℝ) / 1000000)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h201_neg (by positivity)) (by positivity)
    _ = ((364 : ℝ) / 1000) * ((1000 : ℝ) / 1463) * (368 : ℝ) * ((428 : ℝ) / 1000000) := by ring

private lemma tail_series_le :
    (∑' r : ℕ, seqA deltaCert (9 + r) * (∏ i ∈ Finset.Ico 9 (9 + r), seqB deltaCert i)) ≤
      (268435456 : ℝ) / (88203188 : ℝ) := by
  refine Real.tsum_le_of_sum_range_le (fun r ↦ mul_nonneg (seqA_pos deltaCert _).le
    (Finset.prod_nonneg fun _ _ ↦ (seqB_pos deltaCert _).le)) fun M ↦ ?_
  by_cases hM : M ≤ 191
  · calc (∑ r ∈ Finset.range M,
          seqA deltaCert (9 + r) * (∏ i ∈ Finset.Ico 9 (9 + r), seqB deltaCert i))
        ≤ ∑ r ∈ Finset.range 191,
            seqA deltaCert (9 + r) * (∏ i ∈ Finset.Ico 9 (9 + r), seqB deltaCert i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM)
            (fun r _ _ ↦ mul_nonneg (seqA_pos deltaCert _).le
              (Finset.prod_nonneg fun _ _ ↦ (seqB_pos deltaCert _).le))
      _ ≤ (346300000000000000000000 : ℝ) / ((100000 : ℝ) * (2 ^ 60 : ℝ)) := tail_head_sum_le
      _ ≤ (268435456 : ℝ) / (88203188 : ℝ) := by norm_num
  · have hM' : 191 ≤ M := by omega
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hM'
    rw [Finset.sum_range_add]
    have hshift :
        (∑ x ∈ Finset.range N,
          seqA deltaCert (9 + (191 + x)) * (∏ i ∈ Finset.Ico 9 (9 + (191 + x)), seqB deltaCert i)) =
        ∑ s ∈ Finset.range N,
          seqA deltaCert (200 + s) * (∏ i ∈ Finset.Ico 9 (200 + s), seqB deltaCert i) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have heq : 9 + (191 + s) = 200 + s := by omega
      rw [heq]
    rw [hshift]
    have h1 := tail_head_sum_le
    have h2 := tail_rem_sum_le N
    have hnum :
        (346300000000000000000000 : ℝ) / ((100000 : ℝ) * (2 ^ 60 : ℝ)) +
          ((364 : ℝ) / 1000) * ((1000 : ℝ) / 1463) * (368 : ℝ) * ((428 : ℝ) / 1000000) ≤
        (268435456 : ℝ) / (88203188 : ℝ) := by norm_num
    linarith

private lemma prod_le_one_at_9 :
    (∑' j : ℕ,
      (matrixB 9 deltaCert ^ (j + 1)) (Sum.inr ()) (Sum.inl (ostarV (by decide : 2 ≤ 9)))) *
      (∑' r : ℕ, seqA deltaCert (9 + r) * (∏ i ∈ Finset.Ico 9 (9 + r), seqB deltaCert i)) ≤ 1 := by
  have h1 := tsum_matrixB_9_ostar_le
  have h2 := tail_series_le
  have h1_nn : 0 ≤ ∑' j : ℕ,
      (matrixB 9 deltaCert ^ (j + 1)) (Sum.inr ()) (Sum.inl (ostarV (by decide : 2 ≤ 9))) :=
    tsum_nonneg fun j ↦ matrixB_pow_nonneg 9 deltaCert (j + 1) _ _
  have h2_nn : 0 ≤ ∑' r : ℕ,
      seqA deltaCert (9 + r) * (∏ i ∈ Finset.Ico 9 (9 + r), seqB deltaCert i) :=
    tsum_nonneg fun r ↦ mul_nonneg (seqA_pos deltaCert _).le
      (Finset.prod_nonneg fun _ _ ↦ (seqB_pos deltaCert _).le)
  calc (∑' j : ℕ,
        (matrixB 9 deltaCert ^ (j + 1)) (Sum.inr ()) (Sum.inl (ostarV (by decide : 2 ≤ 9)))) *
        (∑' r : ℕ, seqA deltaCert (9 + r) * (∏ i ∈ Finset.Ico 9 (9 + r), seqB deltaCert i))
      ≤ ((88203188 : ℝ) / (268435456 : ℝ)) * ((268435456 : ℝ) / (88203188 : ℝ)) :=
        mul_le_mul h1 h2 h2_nn (by positivity)
    _ = 1 := by norm_num

/-- **Theorem 1.1**: the Hausdorff dimension of the Rauzy gasket satisfies
$$\dim_H(\mathcal{G}) \le 1.7415.$$ -/
theorem dimH_rauzyGasket_le : dimH rauzyGasket ≤ ENNReal.ofReal 1.7415 := by
  have heq : (1.7415 : ℝ) = 1 + deltaCert := by
    dsimp only [deltaCert]
    norm_num
  rw [heq]
  exact dimH_rauzyGasket_le_of_matrixB (by decide : 2 ≤ 9)
    deltaCert_gt_threshold matrixB_9_ostar_summable prod_le_one_at_9

/-! ## Remark 2.2: $S_3$-orbit prefix fiber cardinality $2 \cdot 3^{n - m}$ -/

/-- **Remark 2.2 (base fiber)**: for any $m \ge 2$ and canonical word
$\underline{v} \in \mathcal{V}_m$, the $S_3$-equivalence class
$\{\underline{u} \in \{0, 1, 2\}^{m+1} : \underline{u} \sim \underline{v}\}$ has cardinality $6$. -/
theorem card_wordEquiv_eq_six {m : ℕ} (v : VSet m) :
    Fintype.card {u : Fin (m + 1) → Fin 3 // WordEquiv u v.1} = 6 := by
  let φ : Equiv.Perm (Fin 3) → {u : Fin (m + 1) → Fin 3 // WordEquiv u v.1} :=
    fun σ ↦ ⟨fun i ↦ σ (v.1 i), ⟨σ.symm, fun i ↦ by simp⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun σ₁ σ₂ h ↦ ?_, fun ⟨u, σ, hσ⟩ ↦ ?_⟩
    · have hu : ∀ i, σ₁ (v.1 i) = σ₂ (v.1 i) := congrFun (congrArg Subtype.val h)
      obtain ⟨k, hk1, hkm, hpref, hk_val⟩ := v.2
      have h0 : σ₁ 0 = σ₂ 0 := by
        simpa [hpref 0 hk1] using hu 0
      have h1 : σ₁ 1 = σ₂ 1 := by
        simpa [hk_val] using hu ⟨k, by omega⟩
      have h2 : σ₁ 2 = σ₂ 2 := by
        by_contra hne
        have h01 : σ₁ 0 ≠ σ₁ 1 := fun h ↦ absurd (σ₁.injective h) (by decide)
        have h02 : σ₁ 2 ≠ σ₁ 0 := fun h ↦ absurd (σ₁.injective h) (by decide)
        have h12 : σ₁ 2 ≠ σ₁ 1 := fun h ↦ absurd (σ₁.injective h) (by decide)
        have h02' : σ₂ 2 ≠ σ₂ 0 := fun h ↦ absurd (σ₂.injective h) (by decide)
        have h12' : σ₂ 2 ≠ σ₂ 1 := fun h ↦ absurd (σ₂.injective h) (by decide)
        rw [← h0] at h02'
        rw [← h1] at h12'
        revert h01 h02 h12 h02' h12' hne
        generalize σ₁ 0 = a0
        generalize σ₁ 1 = a1
        generalize σ₁ 2 = a2
        generalize σ₂ 2 = b2
        decide +revert
      ext x
      fin_cases x <;> simp [h0, h1, h2]
    · refine ⟨σ.symm, Subtype.ext (funext fun i ↦ ?_)⟩
      dsimp only [φ]
      rw [← hσ i, Equiv.symm_apply_apply]
  rw [← Fintype.card_of_bijective hbij, Fintype.card_perm, Fintype.card_fin]
  decide

/-- **Remark 2.2 (general prefix fiber)**: for any $m \ge 2$, $n \ge m + 1$, and
$\underline{v} \in \mathcal{V}_m$, the set of length-$n$ words whose length-$(m+1)$ prefix is
$S_3$-equivalent to $\underline{v}$ has cardinality $2 \cdot 3^{n - m}$. -/
theorem card_wordEquiv_prefix_eq {m n : ℕ} (hmn : m + 1 ≤ n) (v : VSet m) :
    Fintype.card {w : Fin n → Fin 3 //
      WordEquiv (fun i : Fin (m + 1) ↦ w ⟨i.val, by omega⟩) v.1} = 2 * 3 ^ (n - m) := by
  let splitEquiv :
      {w : Fin n → Fin 3 // WordEquiv (fun i : Fin (m + 1) ↦ w ⟨i.val, by omega⟩) v.1} ≃
      {u : Fin (m + 1) → Fin 3 // WordEquiv u v.1} × (Fin (n - (m + 1)) → Fin 3) :=
    { toFun := fun ⟨w, hw⟩ ↦
        ⟨⟨fun i ↦ w ⟨i.val, by omega⟩, hw⟩, fun j ↦ w ⟨m + 1 + j.val, by omega⟩⟩
      invFun := fun ⟨⟨u, hu⟩, tail⟩ ↦
        ⟨fun idx ↦ if h : idx.val < m + 1 then u ⟨idx.val, h⟩
          else tail ⟨idx.val - (m + 1), by omega⟩,
         by obtain ⟨σ, hσ⟩ := hu; exact ⟨σ, fun i ↦ by simp [i.isLt, hσ i]⟩⟩
      left_inv := fun ⟨w, _⟩ ↦ by
        apply Subtype.ext
        funext idx
        by_cases h : idx.val < m + 1
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1; ext; dsimp; omega
      right_inv := fun ⟨⟨u, hu⟩, tail⟩ ↦ by
        ext i
        · simp [i.isLt]
        · have hnot : ¬(m + 1 + i.val < m + 1) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 2; ext; simp }
  simp only [Fintype.card_congr splitEquiv, Fintype.card_prod, card_wordEquiv_eq_six v,
    Fintype.card_fun, Fintype.card_fin]
  have hexp : n - m = (n - (m + 1)) + 1 := by omega
  rw [hexp, pow_succ']
  ring

end Papers.arxiv_2110_07264
