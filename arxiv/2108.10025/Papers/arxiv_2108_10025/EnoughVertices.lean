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
public import Papers.arxiv_2108_10025.EnoughVerticesBase

import PaperLib.Probability.Percolation.BernoulliProduct
import PaperLib.Probability.Percolation.CorrelationInequality

/-!
# Boundary Vertex Estimates on Finite Boxes (Lemmas A.1 and A.6)

This module proves the boundary-vertex lower probability estimates for Cases 1 and 2 of the
renormalization proof:
- **Section 1**: Monotone cylinder-box exhaustion (`exists_index_bccCylBox_slice_ncard_ge`)
  and **Claim A.2** (`claim_enough_vertices_box_seq`), showing that along strictly expanding
  boxes $B([-l_k, l_k]^{d-1} \times [0, s_k])$ the combined boundary intersection
  $C^\beta_{B(l_k, s_k)}(D^*) \cap (T(l_k, s_k) \cup F(l_k, s_k))$ eventually exceeds
  $2^{d-1} k^* n^* + 2(d-1) 2^{d-2} n^*$ with high probability.
- **Section 2**: Deterministic edge-disjoint vertical zigzag lifts (`bccTopLiftVertex`,
  `bccTopLiftPath`, `bccTopLiftEdges`) and **Claim A.3** (`claim_topOrthant_lift`), boosting
  top-orthant counts at height $s - 2\hat{k}$ to top-orthant counts at height $s$.
- **Section 3**: Width and stopping-height selection plus the proof of **Lemma A.1**
  (`lemma_enough_vertices_case1`).
- **Section 4**: **Lemma A.6** (`lemma_enough_vertices_case2`) for Case 2
  ($\theta^\beta_{\mathbb{S}_{t^*}}(p) > 0$).

## Main declarations

- `exists_index_bccCylBox_slice_ncard_ge`: unified box-slice exhaustion from cut extinction.
- `claim_enough_vertices_box_seq`: Claim A.2.
- `bccTopLiftVertex`, `bccTopLiftPath`, `bccTopLiftEdges`, `claim_topOrthant_lift`:
  edge-disjoint vertical lifts and Claim A.3.
- `lemma_enough_vertices_case1`: Lemma A.1.
- `lemma_enough_vertices_case2`: Lemma A.6.

## Source correspondence

Corresponds to Pinaki Mandal and Souvik Roy, *"On percolation in a generalized backbend process"*,
`arXiv:2108.10025v1`:
- `\label{claim for part ii}`: `claim_enough_vertices_box_seq`.
- `\label{claim for part ii 2nd}`: `claim_topOrthant_lift`.
- `\label{lemma enough vertices case 1}` and
  `\label{appendix Proof of lemma enough vertices case 1}`: `lemma_enough_vertices_case1`.
- `\label{lemma enough vertices case 2}` and
  `\label{appendix Proof of lemma enough vertices case 2}`: `lemma_enough_vertices_case2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_10025

open MeasureTheory ProbabilityTheory SimpleGraph Filter Topology unitInterval
open scoped ENNReal ProbabilityTheory

/-! ### 1. Monotone Box Exhaustion and Claim A.2 -/

section BoxExhaustionAndClaimA2

/-- Unified box-slice exhaustion: if infinite survival in $V_{\mathrm{amb}}$ forces nonempty
intersections with finite slices $L_k \subseteq B(l_k, s_k)$ and one-step boundary exit gives
cut extinction, then some index $k_0$ satisfies $\mathbb{P}_p(|C_{B(l_{k_0}, s_{k_0})}(D^*)
\cap L_{k_0}| \ge M) > \eta$. -/
theorem exists_index_bccCylBox_slice_ncard_ge {d : ℕ} (hd : 1 ≤ d) (β : BackbendSeq)
    {p : unitInterval} (hp : (p : ℝ) < 1) (rStar M : ℕ) (V_amb : Set (BCCVertex d))
    (l s : ℕ → ℕ) (hl_mono : Monotone l) (hs_mono : Monotone s) (L : ℕ → Set (BCCVertex d))
    (hL_fin : ∀ k : ℕ, (L k).Finite)
    (hExitAmb : ∀ k ω,
      (bccBackbendCluster ω β V_amb (bccSeedBox d rStar)).Infinite →
      (bccBackbendCluster ω β (bccCylBox d (l k) (s k)) (bccSeedBox d rStar) ∩ L k).Nonempty)
    (hExitStep : ∀ k ω,
      (bccBackbendCluster ω β (bccCylBox d (l (k + 1)) (s (k + 1)))
        (bccSeedBox d rStar) ∩ L (k + 1)).Nonempty →
      ∃ x ∈ bccBackbendCluster ω β (bccCylBox d (l k) (s k)) (bccSeedBox d rStar) ∩ L k,
        ∃ y ∉ bccCylBox d (l k) (s k), ∃ hadj : (bccGraph d).Adj x y,
          ω ⟨s(x, y), (bccGraph d).mem_edgeSet.mpr hadj⟩ = true)
    {η : ℝ}
    (hsurv : η < ((bccGraph d).bondMeasure p).real
      {ω | (bccBackbendCluster ω β V_amb (bccSeedBox d rStar)).Infinite}) :
    ∃ k₀ : ℕ, η < ((bccGraph d).bondMeasure p).real
      {ω | M ≤ (bccBackbendCluster ω β (bccCylBox d (l k₀) (s k₀))
        (bccSeedBox d rStar) ∩ L k₀).ncard} := by
  let μ := (bccGraph d).bondMeasure p
  let V : ℕ → Set (BCCVertex d) := fun k ↦ bccCylBox d (l k) (s k)
  have hV_mono : Monotone V := fun _ _ h ↦ bccCylBox_mono (hl_mono h) (hs_mono h)
  have hzero_ext := bondMeasure_real_survive_and_inf_bad_eq_zero hd β (bccSeedBox d rStar)
    V L hV_mono M hp hExitStep
  let A : Set (BCCBondConfig d) :=
    {ω | (bccBackbendCluster ω β V_amb (bccSeedBox d rStar)).Infinite}
  let P : ℕ → BCCBondConfig d → Prop := fun k ω ↦
    M ≤ (bccBackbendCluster ω β (V k) (bccSeedBox d rStar) ∩ L k).ncard
  have hP_meas : ∀ k : ℕ, MeasurableSet {ω | P k ω} := fun k ↦
    measurableSet_ncard_ge_bccBackbendCluster β (V k) (bccSeedBox d rStar) (hL_fin k) M
  have hsub_zero : {ω | ω ∈ A ∧ {k : ℕ | ¬ P k ω}.Infinite} ⊆
      {ω | (∀ k : ℕ, (bccBackbendCluster ω β (V k) (bccSeedBox d rStar) ∩ L k).Nonempty) ∧
        {k : ℕ | (bccBackbendCluster ω β (V k) (bccSeedBox d rStar) ∩ L k).encard <
          (M : ℕ∞)}.Infinite} := by
    intro ω ⟨hωA, hωInf⟩
    refine ⟨fun k ↦ hExitAmb k ω hωA, hωInf.mono fun k hk ↦ ?_⟩
    dsimp only [Set.mem_ofPred_eq, P] at hk ⊢
    rw [le_ncard_inter_iff (hL_fin k) M] at hk
    exact lt_of_not_ge hk
  have hzero : μ.real {ω | ω ∈ A ∧ {k : ℕ | ¬ P k ω}.Infinite} = 0 :=
    le_antisymm ((measureReal_mono hsub_zero (measure_ne_top μ _)).trans_eq hzero_ext)
      measureReal_nonneg
  obtain ⟨k₀, hk₀⟩ := exists_index_measureReal_gt_of_inf_bad_eq_zero hP_meas hsurv hzero
  refine ⟨k₀, hk₀.trans_le (measureReal_mono (fun ω hω ↦ hω k₀ le_rfl) (measure_ne_top μ _))⟩

/-- **Claim A.2**: along strictly expanding boxes
$B([-l_k, l_k]^{d-1} \times [0, s_k])$ containing $D^*$, if
$\mathbb{P}_p(|C^\beta_{\mathbb{H}}(D^*)| = \infty) >
1 - 2^{-2^{d-1}} (\varepsilon^*/5)^{d 2^{d-1}}$, then some $k_0$ satisfies
$\mathbb{P}_p(N_{k_0} \ge 2^{d-1} k^* n^* + 2(d-1)2^{d-2} n^*) >
1 - 2^{-2^{d-1}}(\varepsilon^*/5)^{d 2^{d-1}}$. -/
theorem claim_enough_vertices_box_seq {d : ℕ} (hd : 2 ≤ d) (β : BackbendSeq)
    {p : unitInterval} (hp : (p : ℝ) < 1) (rStar : ℕ) (l s : ℕ → ℕ)
    (hrl : ∀ k : ℕ, rStar ≤ l k) (hl_inc : ∀ k : ℕ, l k < l (k + 1))
    (hs_inc : ∀ k : ℕ, s k < s (k + 1)) (kStar nStar : ℕ) {epsStar : ℝ}
    (hsurv : 1 - (1 / (2 : ℝ) ^ (2 ^ (d - 1))) * (epsStar / 5) ^ (d * 2 ^ (d - 1)) <
      ((bccGraph d).bondMeasure p).real
        {ω | (bccBackbendCluster ω β (bccHalfSpace d) (bccSeedBox d rStar)).Infinite}) :
    ∃ k₀ : ℕ,
      1 - (1 / (2 : ℝ) ^ (2 ^ (d - 1))) * (epsStar / 5) ^ (d * 2 ^ (d - 1)) <
        ((bccGraph d).bondMeasure p).real
          {ω | 2 ^ (d - 1) * kStar * nStar + 2 * (d - 1) * 2 ^ (d - 2) * nStar ≤
            (bccBackbendCluster ω β (bccCylBox d (l k₀) (s k₀)) (bccSeedBox d rStar) ∩
              (bccTopFace d (l k₀) (s k₀) ∪ bccSideFace d (l k₀) (s k₀))).ncard} := by
  let L : ℕ → Set (BCCVertex d) := fun k ↦
    bccTopFace d (l k) (s k) ∪ bccSideFace d (l k) (s k)
  refine exists_index_bccCylBox_slice_ncard_ge (by omega : 1 ≤ d) β hp rStar
    (2 ^ (d - 1) * kStar * nStar + 2 * (d - 1) * 2 ^ (d - 2) * nStar)
    (bccHalfSpace d) l s
    (monotone_nat_of_le_succ fun k ↦ (hl_inc k).le)
    (monotone_nat_of_le_succ fun k ↦ (hs_inc k).le)
    L (fun k ↦ finite_bccTopFace_union_bccSideFace d (l k) (s k))
    (fun k ω hinf ↦ ?_) (fun k ω hnon ↦ ?_) hsurv
  · have hnot_sub : ¬(bccBackbendCluster ω β (bccHalfSpace d) (bccSeedBox d rStar) ⊆
        bccCylBox d (l k) (s k)) :=
      fun hsub ↦ hinf ((finite_bccCylBox d (l k) (s k)).subset hsub)
    obtain ⟨z, hzC, hz_not⟩ := Set.not_subset.mp hnot_sub
    obtain ⟨x₀, hx₀, π, hπ⟩ := mem_bccBackbendCluster_iff.mp hzC
    obtain ⟨x, _, _, _, π₀, hπ₀, hface, _, _, _⟩ :=
      exists_exit_bccCylBox (by omega : 1 ≤ d) Set.Subset.rfl (hrl k) hx₀ hz_not hπ
    exact ⟨x, mem_bccBackbendCluster_iff.mpr ⟨x₀, hx₀, π₀, hπ₀⟩, hface⟩
  · obtain ⟨z, hzC, hzL⟩ := hnon
    have hz_not : z ∉ bccCylBox d (l k) (s k) := by
      intro hzcyl
      rcases hzL with hztop | hzside
      · have h1 := (mem_bccTopFace_iff.mp hztop).2
        have h2 := (mem_bccCylBox_iff.mp hzcyl).2.2
        have hlt := hs_inc k
        omega
      · obtain ⟨i, hi, heq⟩ := (mem_bccSideFace_iff.mp hzside).2
        have h2 := (mem_bccCylBox_iff.mp hzcyl).1 i hi
        have hlt := hl_inc k
        omega
    obtain ⟨x₀, hx₀, π, hπ⟩ := mem_bccBackbendCluster_iff.mp hzC
    obtain ⟨x, _, y, hy, π₀, hπ₀, hface, _, hadj, hω⟩ :=
      exists_exit_bccCylBox (by omega : 1 ≤ d)
        (fun _ hx ↦ bccCylBox_subset_bccHalfSpace d _ _ hx) (hrl k) hx₀ hz_not hπ
    exact ⟨x, ⟨mem_bccBackbendCluster_iff.mpr ⟨x₀, hx₀, π₀, hπ₀⟩, hface⟩,
      y, hy.2, hadj, hω⟩

end BoxExhaustionAndClaimA2

/-! ### 2. Edge-Disjoint Vertical Zigzag Lifts and Claim A.3 -/

section VerticalLiftsAndClaimA3

/-- Step vertex at step $j$ along the deterministic edge-disjoint vertical zigzag path from $x$,
alternating in spatial coordinates by $\pm 1$ inward from $\pm l$ and stepping $+1$ vertically. -/
def bccTopLiftVertex {d : ℕ} (l : ℕ) (x : BCCVertex d) (j : ℕ) : BCCVertex d :=
  ⟨fun i ↦ if i.1 < d - 1 then
      if j % 2 = 0 then x.1 i else x.1 i + (if x.1 i = (l : ℤ) then -1 else 1)
    else x.1 i + (j : ℤ),
    mem_bccSubgroup.mpr fun i k ↦ by
      have hxk := mem_bccSubgroup.mp x.2 i k
      split_ifs <;> omega⟩

theorem bccTopLiftVertex_def {d : ℕ} (l : ℕ) (x : BCCVertex d) (j : ℕ) :
    bccTopLiftVertex l x j =
      ⟨fun i ↦ if i.1 < d - 1 then
          if j % 2 = 0 then x.1 i else x.1 i + (if x.1 i = (l : ℤ) then -1 else 1)
        else x.1 i + (j : ℤ),
        mem_bccSubgroup.mpr fun i k ↦ by
          have hxk := mem_bccSubgroup.mp x.2 i k
          split_ifs <;> omega⟩ := (rfl)

@[simp, grind =]
theorem bccTopLiftVertex_val_apply {d : ℕ} (l : ℕ) (x : BCCVertex d) (j : ℕ) (i : Fin d) :
    (bccTopLiftVertex l x j).1 i =
      if i.1 < d - 1 then
        if j % 2 = 0 then x.1 i else x.1 i + (if x.1 i = (l : ℤ) then -1 else 1)
      else x.1 i + (j : ℤ) := (rfl)

@[simp]
theorem bccTopLiftVertex_zero {d : ℕ} (l : ℕ) (x : BCCVertex d) :
    bccTopLiftVertex l x 0 = x := by
  ext i
  rw [bccTopLiftVertex_val_apply]
  simp

theorem bccTopLiftVertex_two_mul {d : ℕ} (hd : 1 ≤ d) (l kHat : ℕ) (x : BCCVertex d) :
    bccTopLiftVertex l x (2 * kHat) = x + bccVertTarget d kHat := by
  ext i
  rw [bccTopLiftVertex_val_apply, BCCVertex.add_val_apply, bccVertTarget_val_apply]
  by_cases hi : i.1 < d - 1
  · have hne : i.1 ≠ d - 1 := by omega
    simp [hi, hne]
  · have heq : i.1 = d - 1 := by omega
    simp [heq]

theorem bccLastCoord_bccTopLiftVertex {d : ℕ} (hd : 1 ≤ d) (l : ℕ) (x : BCCVertex d) (j : ℕ) :
    bccLastCoord d (bccTopLiftVertex l x j) = bccLastCoord d x + (j : ℤ) := by
  rw [bccLastCoord_of_pos hd, bccLastCoord_of_pos hd, bccTopLiftVertex_val_apply]
  simp

theorem bccTopLiftVertex_adj {d : ℕ} (hd : 1 ≤ d) (l : ℕ) (x : BCCVertex d) (j : ℕ) :
    (bccGraph d).Adj (bccTopLiftVertex l x j) (bccTopLiftVertex l x (j + 1)) := by
  rw [bccGraph_adj_of_pos hd]
  intro i
  simp only [bccTopLiftVertex_val_apply]
  by_cases hi : i.1 < d - 1
  · simp only [hi, ↓reduceIte]
    by_cases hj : j % 2 = 0
    · have hj1 : (j + 1) % 2 ≠ 0 := by omega
      simp only [hj, ↓reduceIte, hj1]
      split_ifs <;> · ring_nf; simp
    · have hj1 : (j + 1) % 2 = 0 := by omega
      simp only [hj, ↓reduceIte, hj1]
      split_ifs <;> · ring_nf; simp
  · simp only [hi, ↓reduceIte]
    rw [show x.1 i + (j : ℤ) - (x.1 i + ((j + 1 : ℕ) : ℤ)) = -1 by push_cast; ring,
      abs_neg, abs_one]

theorem bccTopLiftVertex_mem_bccCylBox {d : ℕ} (hd : 1 ≤ d) {l s kHat : ℕ} (hl : 1 ≤ l)
    (hs : 2 * kHat ≤ s) {x : BCCVertex d} (hx : x ∈ bccCylBox d l (s - 2 * kHat))
    {j : ℕ} (hj : j ≤ 2 * kHat) :
    bccTopLiftVertex l x j ∈ bccCylBox d l s := by
  refine mem_bccCylBox_iff.mpr ⟨fun i hi ↦ ?_, ?_, ?_⟩
  · rw [bccTopLiftVertex_val_apply]
    simp only [hi, ↓reduceIte]
    have hxi := abs_le.mp ((mem_bccCylBox_iff.mp hx).1 i hi)
    split_ifs <;> rw [abs_le] <;> omega
  · rw [bccLastCoord_bccTopLiftVertex hd]
    have hx0 := (mem_bccCylBox_iff.mp hx).2.1
    omega
  · rw [bccLastCoord_bccTopLiftVertex hd]
    have hxt := (mem_bccCylBox_iff.mp hx).2.2
    omega

/-- Deterministic edge-disjoint vertical lift path of length $2 \hat{k} + 1$ starting at $x$. -/
def bccTopLiftPath {d : ℕ} (l kHat : ℕ) (x : BCCVertex d) : List (BCCVertex d) :=
  List.ofFn fun j : Fin (2 * kHat + 1) ↦ bccTopLiftVertex l x j.1

theorem bccTopLiftPath_def {d : ℕ} (l kHat : ℕ) (x : BCCVertex d) :
    bccTopLiftPath l kHat x =
      List.ofFn fun j : Fin (2 * kHat + 1) ↦ bccTopLiftVertex l x j.1 := (rfl)

theorem bccTopLiftPath_length {d : ℕ} (l kHat : ℕ) (x : BCCVertex d) :
    (bccTopLiftPath l kHat x).length = 2 * kHat + 1 := by
  simp [bccTopLiftPath_def]

theorem isBackbendPathFromTo_bccTopLiftPath {d : ℕ} (hd : 1 ≤ d) {l s kHat : ℕ} (hl : 1 ≤ l)
    (hs : 2 * kHat ≤ s) {x : BCCVertex d} (hx : x ∈ bccCylBox d l (s - 2 * kHat)) :
    IsBackbendPathFromTo orientedBackbend (bccCylBox d l s) x (x + bccVertTarget d kHat)
      (bccTopLiftPath l kHat x) := by
  let v : Fin (2 * kHat + 1) → BCCVertex d := fun j ↦ bccTopLiftVertex l x j.1
  let π : List (BCCVertex d) := bccTopLiftPath l kHat x
  have hne : π ≠ [] := by simp [π, bccTopLiftPath_def]
  have hpath : IsBCCPath (bccCylBox d l s) π := by
    refine isBCCPath_iff.mpr ⟨hne, ?_, ?_, ?_⟩
    · dsimp only [π]
      rw [bccTopLiftPath_def, List.nodup_ofFn]
      intro a b hab
      have := congrArg (bccLastCoord d) hab
      rw [bccLastCoord_bccTopLiftVertex hd, bccLastCoord_bccTopLiftVertex hd] at this
      exact Fin.ext (by omega)
    · intro u hu
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
      exact bccTopLiftVertex_mem_bccCylBox hd hl hs hx (Nat.lt_succ_iff.mp j.2)
    · rw [List.isChain_iff_getElem]
      intro t ht
      rw [bccTopLiftPath_length] at ht
      simp only [π, bccTopLiftPath_def, List.getElem_ofFn]
      exact bccTopLiftVertex_adj hd l x t
  have hhead : π.head? = some x := by
    rw [List.head?_eq_some_head hne, Option.some.injEq, List.head_eq_getElem_zero]
    simp [π, bccTopLiftPath_def]
  have hlast : π.getLast? = some (x + bccVertTarget d kHat) := by
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem]
    change (List.ofFn v)[(List.ofFn v).length - 1] = x + bccVertTarget d kHat
    rw [List.getElem_ofFn]
    dsimp only [v]
    simp only [List.length_ofFn, Nat.add_sub_cancel]
    exact bccTopLiftVertex_two_mul hd l kHat x
  refine isBackbendPathFromTo_iff.mpr
    ⟨(mem_bccCylBox_iff.mp hx).2.1, hpath, hhead, hlast, fun i hi ↦ ?_⟩
  have hrec : bccRecordLevel π i = bccLastCoord d x + (i : ℤ) := by
    refine le_antisymm ((bccRecordLevel_le_iff hne).mpr fun j hj hji ↦ ?_)
      ((le_bccRecordLevel_iff hne).mpr ⟨i, hi, le_rfl, ?_⟩)
    · simp only [π, bccTopLiftPath_def, List.getElem_ofFn, bccLastCoord_bccTopLiftVertex hd]
      exact_mod_cast (by omega : bccLastCoord d x + (j : ℤ) ≤ bccLastCoord d x + (i : ℤ))
    · simp only [π, bccTopLiftPath_def, List.getElem_ofFn, bccLastCoord_bccTopLiftVertex hd]
      exact le_rfl
  have hget : bccLastCoord d π[i] = bccLastCoord d x + (i : ℤ) := by
    simp only [π, bccTopLiftPath_def, List.getElem_ofFn, bccLastCoord_bccTopLiftVertex hd]
  rw [hrec, hget, sub_self]
  exact bot_le

/-- Finite edge set of the deterministic lift path `bccTopLiftPath l kHat x`. -/
def bccTopLiftEdges {d : ℕ} (hd : 1 ≤ d) (l kHat : ℕ) (x : BCCVertex d) :
    Finset (bccGraph d).edgeSet :=
  Finset.univ.image fun j : Fin (2 * kHat) ↦
    ⟨s(bccTopLiftVertex l x j.1, bccTopLiftVertex l x (j.1 + 1)),
      (bccGraph d).mem_edgeSet.mpr (bccTopLiftVertex_adj hd l x j.1)⟩

theorem bccTopLiftEdges_def {d : ℕ} (hd : 1 ≤ d) (l kHat : ℕ) (x : BCCVertex d) :
    bccTopLiftEdges hd l kHat x =
      Finset.univ.image fun j : Fin (2 * kHat) ↦
        ⟨s(bccTopLiftVertex l x j.1, bccTopLiftVertex l x (j.1 + 1)),
          (bccGraph d).mem_edgeSet.mpr (bccTopLiftVertex_adj hd l x j.1)⟩ := (rfl)

theorem card_bccTopLiftEdges {d : ℕ} (hd : 1 ≤ d) (l kHat : ℕ) (x : BCCVertex d) :
    (bccTopLiftEdges hd l kHat x).card = 2 * kHat := by
  rw [bccTopLiftEdges_def, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ ?_),
    Finset.card_univ, Fintype.card_fin]
  have hval := congrArg Subtype.val h
  dsimp only at hval
  rcases Sym2.eq_iff.mp hval with ⟨ha, _⟩ | ⟨ha, hb⟩
  · have hc := congrArg (bccLastCoord d) ha
    rw [bccLastCoord_bccTopLiftVertex hd, bccLastCoord_bccTopLiftVertex hd] at hc
    exact Fin.ext (by omega)
  · have hca := congrArg (bccLastCoord d) ha
    have hcb := congrArg (bccLastCoord d) hb
    rw [bccLastCoord_bccTopLiftVertex hd, bccLastCoord_bccTopLiftVertex hd] at hca hcb
    omega

theorem isOpenBackbendPathFromTo_bccTopLiftPath_of_forall_open {d : ℕ} (hd : 1 ≤ d)
    {ω : BCCBondConfig d} {l s kHat : ℕ} (hl : 1 ≤ l) (hs : 2 * kHat ≤ s) {x : BCCVertex d}
    (hx : x ∈ bccCylBox d l (s - 2 * kHat))
    (hopen : ∀ e ∈ bccTopLiftEdges hd l kHat x, ω e = true) :
    IsOpenBackbendPathFromTo ω orientedBackbend (bccCylBox d l s) x (x + bccVertTarget d kHat)
      (bccTopLiftPath l kHat x) := by
  have hback := isBackbendPathFromTo_bccTopLiftPath hd hl hs hx
  have hpath := (isBackbendPathFromTo_iff.mp hback).2.1
  refine isOpenBackbendPathFromTo_iff.mpr ⟨hback, isOpenBCCPath_iff.mpr ⟨hpath, ?_⟩⟩
  rw [List.isChain_iff_getElem]
  intro j hj
  rw [bccTopLiftPath_length] at hj
  simp only [bccTopLiftPath_def, List.getElem_ofFn]
  have hadj := bccTopLiftVertex_adj hd l x j
  refine (bondOpenGraph_adj _ _ _ _).mpr ⟨hadj, hopen _ ?_⟩
  rw [bccTopLiftEdges_def]
  exact Finset.mem_image.mpr ⟨⟨j, by omega⟩, Finset.mem_univ _, rfl⟩

theorem disjoint_bccTopLiftEdges_bccVertexEdges {d : ℕ} (hd : 1 ≤ d) (l s kHat : ℕ)
    {x : BCCVertex d} (hx : bccLastCoord d x = ((s - 2 * kHat : ℕ) : ℤ)) :
    Disjoint (bccTopLiftEdges hd l kHat x : Set (bccGraph d).edgeSet)
      (bccVertexEdges (bccCylBox d l (s - 2 * kHat))) := by
  rw [Set.disjoint_left]
  intro e he1 he2
  rw [Finset.mem_coe, bccTopLiftEdges_def, Finset.mem_image] at he1
  obtain ⟨j, _, rfl⟩ := he1
  have hadj := bccTopLiftVertex_adj hd l x j.1
  have hy := ((mem_bccVertexEdges_iff hadj).mp he2).2
  have hle := (mem_bccCylBox_iff.mp hy).2.2
  rw [bccLastCoord_bccTopLiftVertex hd, hx] at hle
  omega

theorem pairwiseDisjoint_bccTopLiftEdges {d : ℕ} (hd : 1 ≤ d) (l kHat : ℕ) (t : ℤ) :
    ({x : BCCVertex d | bccLastCoord d x = t}).PairwiseDisjoint
      (fun x ↦ (bccTopLiftEdges hd l kHat x : Set (bccGraph d).edgeSet)) := by
  intro x hx y hy hxy
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro e hex hey
  rw [Finset.mem_coe, bccTopLiftEdges_def, Finset.mem_image] at hex hey
  obtain ⟨j₁, _, rfl⟩ := hex
  obtain ⟨j₂, _, heq⟩ := hey
  have hval := congrArg Subtype.val heq
  dsimp only at hval
  rcases Sym2.eq_iff.mp hval with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hj : j₁.1 = j₂.1 := by
      have hc := congrArg (bccLastCoord d) ha
      rw [bccLastCoord_bccTopLiftVertex hd, bccLastCoord_bccTopLiftVertex hd] at hc
      dsimp at hx hy
      omega
    apply hxy
    ext i
    by_cases hi : i.1 < d - 1
    · by_cases heven : j₁.1 % 2 = 0
      · have hci := congrArg (fun z : BCCVertex d ↦ z.1 i) ha
        simp only [bccTopLiftVertex_val_apply, hi, ↓reduceIte, heven, ← hj] at hci
        exact hci.symm
      · have heven' : (j₁.1 + 1) % 2 = 0 := by omega
        have hci := congrArg (fun z : BCCVertex d ↦ z.1 i) hb
        simp only [bccTopLiftVertex_val_apply, hi, ↓reduceIte, heven', ← hj] at hci
        exact hci.symm
    · have hieq : i = ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
      subst hieq
      rw [← bccLastCoord_of_pos hd, ← bccLastCoord_of_pos hd]
      exact hx.trans hy.symm
  · have hca := congrArg (bccLastCoord d) ha
    have hcb := congrArg (bccLastCoord d) hb
    rw [bccLastCoord_bccTopLiftVertex hd, bccLastCoord_bccTopLiftVertex hd] at hca hcb
    dsimp at hx hy
    omega

private lemma exists_pairwiseDisjoint_subsets_card {α : Type*} :
    ∀ (n k : ℕ) (S : Finset α), n * k ≤ S.card →
      ∃ P : Fin n → Finset α, (∀ i, P i ⊆ S) ∧ (∀ i, (P i).card = k) ∧
        Pairwise fun i j ↦ Disjoint (P i) (P j) := by
  classical
  intro n
  induction n with
  | zero =>
    intro k S _
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    intro k S hcard
    have hk_le : k ≤ S.card :=
      (Nat.le_add_left k (n * k)).trans (by simpa [Nat.succ_mul] using hcard)
    obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hk_le
    have hrem : n * k ≤ (S \ Q).card := by
      rw [Finset.card_sdiff_of_subset hQsub, hQcard]
      have hmul : (n + 1) * k = n * k + k := by ring
      omega
    obtain ⟨P', hP'sub, hP'card, hP'disj⟩ := ih k (S \ Q) hrem
    refine ⟨Fin.cons Q P', fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · exact Fin.cases hQsub (fun j ↦ (hP'sub j).trans Finset.sdiff_subset) i
    · exact Fin.cases hQcard (fun j ↦ hP'card j) i
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact False.elim (hij rfl)
        · simpa using Finset.disjoint_of_subset_right (hP'sub j') disjoint_sdiff_self_right
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · simpa using Finset.disjoint_of_subset_left (hP'sub i') disjoint_sdiff_self_left
        · simpa using hP'disj (fun h' ↦ hij (congrArg Fin.succ h'))

/-- **Claim A.3**: under the threshold on $k^*$ and the
top-orthant bound at height $s - 2 \hat{k}$, lifting along edge-disjoint vertical zigzag paths
gives the top-orthant bound at height $s$ with failure probability $< \varepsilon^* / 5$. -/
theorem claim_topOrthant_lift {d : ℕ} (hd : 1 ≤ d) (β : BackbendSeq)
    {p : unitInterval} (r l s kHat kStar nStar : ℕ) (hl : 1 ≤ l) (hs : 2 * kHat ≤ s)
    {epsStar : ℝ} (heps0 : 0 < epsStar) (heps10 : epsStar < 10)
    (hkStar_bnd : 1 - epsStar / 10 < (1 - (1 - (p : ℝ) ^ (2 * kHat)) ^ kStar) ^ nStar)
    (hprev : ∀ u : Fin (d - 1) → Bool,
      1 - epsStar / 10 < ((bccGraph d).bondMeasure p).real
        {ω | kStar * nStar ≤ (bccBackbendCluster ω β (bccCylBox d l (s - 2 * kHat))
          (bccSeedBox d r) ∩ bccTopOrthant u l (s - 2 * kHat)).ncard}) :
    ∀ u : Fin (d - 1) → Bool,
      1 - epsStar / 5 < ((bccGraph d).bondMeasure p).real
        {ω | nStar ≤ (bccBackbendCluster ω β (bccCylBox d l s) (bccSeedBox d r) ∩
          bccTopOrthant u l s).ncard} := by
  classical
  intro u
  let μ := (bccGraph d).bondMeasure p
  let V₀ : Set (BCCVertex d) := bccCylBox d l (s - 2 * kHat)
  let V₁ : Set (BCCVertex d) := bccCylBox d l s
  let T₀ : Set (BCCVertex d) := bccTopOrthant u l (s - 2 * kHat)
  let T₁ : Set (BCCVertex d) := bccTopOrthant u l s
  have hV_sub : V₀ ⊆ V₁ := bccCylBox_mono le_rfl (Nat.sub_le s (2 * kHat))
  have hT₀_fin : T₀.Finite := finite_bccTopOrthant u l (s - 2 * kHat)
  have hT₁_fin : T₁.Finite := finite_bccTopOrthant u l s
  let F₀ : Finset (BCCVertex d) := hT₀_fin.toFinset
  let GoodFin : Finset (Finset (BCCVertex d)) := F₀.powerset.filter fun S ↦ kStar * nStar ≤ S.card
  let Piece : Finset (BCCVertex d) → Set (BCCBondConfig d) := fun S ↦
    {ω | bccBackbendCluster ω β V₀ (bccSeedBox d r) ∩ T₀ = (S : Set (BCCVertex d))}
  let Target : Set (BCCBondConfig d) :=
    {ω | nStar ≤ (bccBackbendCluster ω β V₁ (bccSeedBox d r) ∩ T₁).ncard}
  have hTarget_meas : MeasurableSet Target :=
    measurableSet_ncard_ge_bccBackbendCluster β V₁ (bccSeedBox d r) hT₁_fin nStar
  have hPiece_eq : ∀ S : Finset (BCCVertex d), (S : Set (BCCVertex d)) ⊆ T₀ →
      Piece S = (⋂ x ∈ S, {ω | x ∈ bccBackbendCluster ω β V₀ (bccSeedBox d r)}) ∩
        (⋂ y ∈ F₀ \ S, {ω | y ∉ bccBackbendCluster ω β V₀ (bccSeedBox d r)}) := by
    intro S hST₀
    ext ω
    simp only [Piece, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff]
    constructor
    · intro h
      refine ⟨fun x hx ↦ ?_, fun y ⟨hyF, hynot⟩ hyC ↦ hynot ?_⟩
      · have hx' : x ∈ (S : Set (BCCVertex d)) := Finset.mem_coe.mpr hx
        rw [← h] at hx'
        exact hx'.1
      · have hy' : y ∈ (S : Set (BCCVertex d)) := by
          rw [← h]
          exact ⟨hyC, hT₀_fin.mem_toFinset.mp hyF⟩
        exact Finset.mem_coe.mp hy'
    · rintro ⟨hin, hout⟩
      ext y
      refine ⟨fun ⟨hyC, hyT⟩ ↦ ?_, fun hyS ↦ ⟨hin y hyS, hST₀ hyS⟩⟩
      by_contra hynot
      exact hout y ⟨hT₀_fin.mem_toFinset.mpr hyT, hynot⟩ hyC
  have hPiece_meas : ∀ S ∈ GoodFin, MeasurableSet (Piece S) := fun S hS ↦ by
    have hST₀ : (S : Set (BCCVertex d)) ⊆ T₀ := fun x hx ↦
      hT₀_fin.mem_toFinset.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hx)
    rw [hPiece_eq S hST₀]
    exact (Finset.measurableSet_biInter S fun x _ ↦
      measurableSet_mem_bccBackbendCluster β V₀ (bccSeedBox d r) x).inter
      (Finset.measurableSet_biInter (F₀ \ S) fun y _ ↦
        (measurableSet_mem_bccBackbendCluster β V₀ (bccSeedBox d r) y).compl)
  have hPiece_dep : ∀ S ∈ GoodFin, DependsOnEdges (bccVertexEdges V₀) (Piece S) := fun S hS ↦ by
    have hST₀ : (S : Set (BCCVertex d)) ⊆ T₀ := fun x hx ↦
      hT₀_fin.mem_toFinset.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hx)
    rw [hPiece_eq S hST₀]
    exact (DependsOnEdges.iInter fun x ↦ DependsOnEdges.iInter fun _ ↦
      dependsOnEdges_mem_bccBackbendCluster β V₀ (bccSeedBox d r) x).inter
      (DependsOnEdges.iInter fun y ↦ DependsOnEdges.iInter fun _ ↦
        (dependsOnEdges_mem_bccBackbendCluster β V₀ (bccSeedBox d r) y).compl)
  have hPiece_disj : (GoodFin : Set (Finset (BCCVertex d))).PairwiseDisjoint Piece := by
    intro S₁ _ S₂ _ hne
    change Disjoint (Piece S₁) (Piece S₂)
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne (Finset.coe_injective (h1.symm.trans h2))
  let α : ℝ := (1 - (1 - (p : ℝ) ^ (2 * kHat)) ^ kStar) ^ nStar
  have hPiece_bound : ∀ S ∈ GoodFin, α * μ.real (Piece S) ≤ μ.real (Target ∩ Piece S) := by
    intro S hS
    have hS_sub : S ⊆ F₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hS_card : nStar * kStar ≤ S.card := by
      rw [Nat.mul_comm]; exact (Finset.mem_filter.mp hS).2
    obtain ⟨P, hPsub, hPcard, hPdisj⟩ :=
      exists_pairwiseDisjoint_subsets_card nStar kStar S hS_card
    let A : BCCVertex d → Set (BCCBondConfig d) := fun x ↦
      {ω | ∀ e ∈ bccTopLiftEdges hd l kHat x, ω e = true}
    have hA_meas : ∀ x : BCCVertex d, MeasurableSet (A x) := fun x ↦
      (continuous_bondMeasure_real_of_dependsOnEdges_finset (bccTopLiftEdges hd l kHat x)
        ((dependsOnEdges_def _ _).mpr fun ω₁ ω₂ heq ↦ by
          simp only [A, Set.mem_ofPred_eq]
          exact forall₂_congr fun e he ↦ by rw [heq e he])).1
    have hA_dep : ∀ x : BCCVertex d,
        DependsOnEdges (bccTopLiftEdges hd l kHat x : Set (bccGraph d).edgeSet) (A x) :=
      fun x ↦ (dependsOnEdges_def _ _).mpr fun ω₁ ω₂ heq ↦ by
        simp only [A, Set.mem_ofPred_eq]
        exact forall₂_congr fun e he ↦ by rw [heq e he]
    have hA_prob : ∀ x : BCCVertex d, μ.real (A x) = (p : ℝ) ^ (2 * kHat) := fun x ↦ by
      rw [show μ.real (A x) = (p : ℝ) ^ (bccTopLiftEdges hd l kHat x).card from
        bondMeasure_real_forall_open _ p, card_bccTopLiftEdges]
    let B : Fin nStar → Set (BCCBondConfig d) := fun i ↦ ⋃ x ∈ P i, A x
    let E_B : Fin nStar → Set (bccGraph d).edgeSet := fun i ↦
      ⋃ x ∈ P i, (bccTopLiftEdges hd l kHat x : Set (bccGraph d).edgeSet)
    have hB_meas : ∀ i : Fin nStar, MeasurableSet (B i) := fun i ↦
      Finset.measurableSet_biUnion (P i) fun x _ ↦ hA_meas x
    have hB_dep : ∀ i : Fin nStar, DependsOnEdges (E_B i) (B i) := fun i ↦
      DependsOnEdges.iUnion fun x ↦ DependsOnEdges.iUnion fun hx ↦
        (hA_dep x).mono (Set.subset_biUnion_of_mem hx)
    have hT₀_ht : ∀ x ∈ S, bccLastCoord d x = ((s - 2 * kHat : ℕ) : ℤ) := fun x hx ↦
      (mem_bccTopFace_iff.mp (mem_bccTopOrthant_iff.mp (hT₀_fin.mem_toFinset.mp (hS_sub hx))).1).2
    have hE_disj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        Disjoint (bccTopLiftEdges hd l kHat x : Set (bccGraph d).edgeSet)
          (bccTopLiftEdges hd l kHat y : Set (bccGraph d).edgeSet) := fun x hx y hy hxy ↦
      pairwiseDisjoint_bccTopLiftEdges hd l kHat ((s - 2 * kHat : ℕ) : ℤ)
        (hT₀_ht x hx) (hT₀_ht y hy) hxy
    have hB_prob : ∀ i : Fin nStar, μ.real (B i) = 1 - (1 - (p : ℝ) ^ (2 * kHat)) ^ kStar :=
      fun i ↦ by
        have hBc : (B i)ᶜ = ⋂ x ∈ P i, (A x)ᶜ := by ext ω; simp [B]
        have hcomp := probReal_compl_eq_one_sub (μ := μ) (hB_meas i)
        rw [hBc, bondMeasure_real_biInter_eq_prod_of_dependsOnEdges_disjoint (P i)
          (fun x hx y hy hxy ↦ hE_disj x (hPsub i hx) y (hPsub i hy) hxy)
          (fun x _ ↦ (hA_meas x).compl) (fun x _ ↦ (hA_dep x).compl) p] at hcomp
        have hterm : ∀ x ∈ P i, μ.real (A x)ᶜ = 1 - (p : ℝ) ^ (2 * kHat) := fun x _ ↦ by
          rw [probReal_compl_eq_one_sub (hA_meas x), hA_prob x]
        rw [Finset.prod_congr rfl hterm, Finset.prod_const, hPcard i] at hcomp
        linarith
    have hEB_disj : ((Finset.univ : Finset (Fin nStar)) : Set (Fin nStar)).PairwiseDisjoint E_B :=
      by
        intro i _ j _ hij
        change Disjoint (E_B i) (E_B j)
        rw [Set.disjoint_left]
        intro e hei hej
        simp only [E_B, Set.mem_iUnion] at hei hej
        rcases hei with ⟨x, hx, hex⟩
        rcases hej with ⟨y, hy, hey⟩
        have hxy : x ≠ y := fun h ↦ by
          subst h
          exact Finset.disjoint_left.mp (hPdisj hij) hx hy
        exact Set.disjoint_left.mp (hE_disj x (hPsub i hx) y (hPsub j hy) hxy) hex hey
    let Good : Set (BCCBondConfig d) := ⋂ i ∈ (Finset.univ : Finset (Fin nStar)), B i
    have hGood_meas : MeasurableSet Good :=
      Finset.measurableSet_biInter Finset.univ fun i _ ↦ hB_meas i
    have hGood_dep : DependsOnEdges (⋃ x ∈ S, (bccTopLiftEdges hd l kHat x : Set _)) Good :=
      DependsOnEdges.iInter fun i ↦ DependsOnEdges.iInter fun _ ↦
        (hB_dep i).mono (Set.iUnion₂_mono' fun x hx ↦ ⟨x, hPsub i hx, Set.Subset.rfl⟩)
    have hGood_prob : μ.real Good = α := by
      rw [bondMeasure_real_biInter_eq_prod_of_dependsOnEdges_disjoint Finset.univ hEB_disj
        (fun i _ ↦ hB_meas i) (fun i _ ↦ hB_dep i) p]
      rw [Finset.prod_congr rfl fun i _ ↦ hB_prob i]
      simp [α]
    have hGood_disj : Disjoint (⋃ x ∈ S, (bccTopLiftEdges hd l kHat x : Set _))
        (bccVertexEdges V₀) := by
      simp only [Set.disjoint_iUnion_left]
      intro x hx
      exact disjoint_bccTopLiftEdges_bccVertexEdges hd l s kHat (hT₀_ht x hx)
    have hsub_target : Good ∩ Piece S ⊆ Target ∩ Piece S := by
      rintro ω ⟨hωG, hωP⟩
      refine ⟨?_, hωP⟩
      simp only [Good, Set.mem_iInter, Finset.mem_univ, true_implies, B, Set.mem_iUnion] at hωG
      choose x hxP hxA using hωG
      let f : Fin nStar → BCCVertex d := fun i ↦ x i + bccVertTarget d kHat
      have hfinj : Function.Injective f := fun i j hij ↦ by
        have hxeq : x i = x j := add_right_cancel hij
        by_contra hne
        exact (Finset.disjoint_left.mp (hPdisj hne)) (hxP i) (hxeq ▸ hxP j)
      have hfmem : ∀ i : Fin nStar, f i ∈ bccBackbendCluster ω β V₁ (bccSeedBox d r) ∩ T₁ := by
        intro i
        have hxi_T₀ : x i ∈ T₀ := hT₀_fin.mem_toFinset.mp (hS_sub (hPsub i (hxP i)))
        have hxi_C₀ : x i ∈ bccBackbendCluster ω β V₀ (bccSeedBox d r) := by
          have : x i ∈ bccBackbendCluster ω β V₀ (bccSeedBox d r) ∩ T₀ := by
            rw [hωP]; exact hPsub i (hxP i)
          exact this.1
        obtain ⟨x₀, hx₀, π₁, hπ₁⟩ := mem_bccBackbendCluster_iff.mp hxi_C₀
        have hxi_cyl : x i ∈ V₀ := (mem_bccTopFace_iff.mp (mem_bccTopOrthant_iff.mp hxi_T₀).1).1
        have hπ₂ :=
          isOpenBackbendPathFromTo_bccTopLiftPath_of_forall_open hd hl hs hxi_cyl (hxA i)
        obtain ⟨π, hπ, _⟩ :=
          exists_openBackbendPath_concat_oriented hV_sub Set.Subset.rfl hπ₁ hπ₂
        refine ⟨mem_bccBackbendCluster_iff.mpr ⟨x₀, hx₀, π, hπ⟩, ?_⟩
        obtain ⟨hxi_top, hxi_orth⟩ := mem_bccTopOrthant_iff.mp hxi_T₀
        have hxi_ht : bccLastCoord d (x i) = ((s - 2 * kHat : ℕ) : ℤ) :=
          (mem_bccTopFace_iff.mp hxi_top).2
        refine mem_bccTopOrthant_iff.mpr
          ⟨mem_bccTopFace_iff.mpr ⟨mem_bccCylBox_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩, fun j ↦ ?_⟩
        · intro k hk
          have hne : k.1 ≠ d - 1 := by omega
          dsimp only [f]
          rw [BCCVertex.add_val_apply, bccVertTarget_val_apply]
          simp only [hne, ↓reduceIte, add_zero]
          exact (mem_bccCylBox_iff.mp hxi_cyl).1 k hk
        · rw [map_add, bccLastCoord_bccVertTarget hd, hxi_ht]
          omega
        · rw [map_add, bccLastCoord_bccVertTarget hd, hxi_ht]
          omega
        · rw [map_add, bccLastCoord_bccVertTarget hd, hxi_ht]
          omega
        · have hne : j.1 ≠ d - 1 := by omega
          dsimp only [f]
          rw [BCCVertex.add_val_apply, bccVertTarget_val_apply]
          simp only [hne, ↓reduceIte, add_zero]
          exact hxi_orth j
      have himg_sub : (Finset.univ.image f : Set (BCCVertex d)) ⊆
          bccBackbendCluster ω β V₁ (bccSeedBox d r) ∩ T₁ := by
        intro z hz
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
        exact hfmem i
      have hcard_le := Set.ncard_le_ncard himg_sub (hT₁_fin.inter_of_right _)
      rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hfinj,
        Finset.card_univ, Fintype.card_fin] at hcard_le
      exact hcard_le
    calc α * μ.real (Piece S)
        = μ.real Good * μ.real (Piece S) := by rw [hGood_prob]
      _ = μ.real (Good ∩ Piece S) :=
          (bondMeasure_real_inter_eq_mul_of_dependsOnEdges_disjoint hGood_disj hGood_meas
            (hPiece_meas S hS) hGood_dep (hPiece_dep S hS) p).symm
      _ ≤ μ.real (Target ∩ Piece S) := measureReal_mono hsub_target (measure_ne_top μ _)
  have hUnion_eq : (⋃ S ∈ GoodFin, Piece S) =
      {ω | kStar * nStar ≤ (bccBackbendCluster ω β V₀ (bccSeedBox d r) ∩ T₀).ncard} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, GoodFin, Finset.mem_filter,
      Finset.mem_powerset, Piece]
    constructor
    · rintro ⟨S, ⟨hSF₀, hScard⟩, hEq⟩
      have hfin : (bccBackbendCluster ω β V₀ (bccSeedBox d r) ∩ T₀).Finite :=
        hT₀_fin.inter_of_right _
      rw [hEq, Set.ncard_coe_finset]
      exact hScard
    · intro hcard
      have hfin : (bccBackbendCluster ω β V₀ (bccSeedBox d r) ∩ T₀).Finite :=
        hT₀_fin.inter_of_right _
      refine ⟨hfin.toFinset, ⟨fun x hx ↦ hT₀_fin.mem_toFinset.mpr
        ((hfin.mem_toFinset.mp hx).2), ?_⟩, hfin.coe_toFinset.symm⟩
      simpa [Set.ncard_eq_toFinset_card _ hfin] using hcard
  have hge := measureReal_inter_biUnion_ge_of_forall GoodFin hTarget_meas hPiece_meas
    hPiece_disj hPiece_bound
  rw [hUnion_eq] at hge
  have hmono_target : μ.real (Target ∩ {ω | kStar * nStar ≤
      (bccBackbendCluster ω β V₀ (bccSeedBox d r) ∩ T₀).ncard}) ≤ μ.real Target :=
    measureReal_mono Set.inter_subset_left (measure_ne_top μ _)
  have hprev_u := hprev u
  have h0_le : 0 ≤ 1 - epsStar / 10 := by linarith
  have hmul : (1 - epsStar / 10) * (1 - epsStar / 10) <
      α * μ.real {ω | kStar * nStar ≤
        (bccBackbendCluster ω β V₀ (bccSeedBox d r) ∩ T₀).ncard} := by
    have h1 : 0 < α - (1 - epsStar / 10) := sub_pos.mpr hkStar_bnd
    have h2 : 0 < μ.real {ω | kStar * nStar ≤
        (bccBackbendCluster ω β V₀ (bccSeedBox d r) ∩ T₀).ncard} - (1 - epsStar / 10) :=
      sub_pos.mpr hprev_u
    nlinarith [h0_le, h1, h2]
  have hsq : 1 - epsStar / 5 < (1 - epsStar / 10) * (1 - epsStar / 10) := by nlinarith
  exact hsq.trans (hmul.trans_le (hge.trans hmono_target))

end VerticalLiftsAndClaimA3

/-! ### 3. Width/Stopping Selection and Lemma A.1 (Case 1) -/

section LemmaEnoughVerticesCase1

private lemma exists_width_cylBox_topFace_ge {d : ℕ} (β : BackbendSeq) (p : unitInterval)
    (rStar t M kHat : ℕ) (hk : 0 < kHat) {c : ℝ}
    (hc : c < ((bccGraph d).bondMeasure p).real
      {ω | (M : ℕ∞) ≤ (bccBackbendCluster ω β (bccSlab d t) (bccSeedBox d rStar) ∩
        bccSlabLevel d t).encard})
    (Lmin : ℕ) :
    ∃ l : ℕ, Lmin ≤ l ∧ 0 < l ∧ (2 * kHat) ∣ l ∧
      c < ((bccGraph d).bondMeasure p).real
        {ω | M ≤ (bccBackbendCluster ω β (bccCylBox d l t) (bccSeedBox d rStar) ∩
          bccTopFace d l t).ncard} := by
  classical
  let μ := (bccGraph d).bondMeasure p
  let E : ℕ → Set (BCCBondConfig d) := fun l ↦
    {ω | M ≤ (bccBackbendCluster ω β (bccCylBox d l t) (bccSeedBox d rStar) ∩
      bccTopFace d l t).ncard}
  have hE_mono : Monotone E := by
    intro l₁ l₂ hl ω hω
    refine hω.trans (Set.ncard_le_ncard (Set.inter_subset_inter
      (bccBackbendCluster_mono le_rfl le_rfl (bccCylBox_mono hl le_rfl) Set.Subset.rfl)
      fun x hx ↦ mem_bccTopFace_iff.mpr
        ⟨bccCylBox_mono hl le_rfl (mem_bccTopFace_iff.mp hx).1, (mem_bccTopFace_iff.mp hx).2⟩)
      ((finite_bccTopFace d l₂ t).inter_of_right _))
  have hUnion_eq : (⋃ l : ℕ, E l) =
      {ω | (M : ℕ∞) ≤ (bccBackbendCluster ω β (bccSlab d t) (bccSeedBox d rStar) ∩
        bccSlabLevel d t).encard} := by
    ext ω
    simp only [E, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨l, hl⟩
      rw [le_ncard_inter_iff (finite_bccTopFace d l t) M] at hl
      refine hl.trans (Set.encard_mono (Set.inter_subset_inter
        (bccBackbendCluster_mono le_rfl le_rfl (bccCylBox_subset_bccSlab d l t) Set.Subset.rfl)
        fun x hx ↦ mem_bccSlabLevel_iff.mpr (mem_bccTopFace_iff.mp hx).2))
    · intro hM
      obtain ⟨F, hFT, hFcard, hFC⟩ := (le_encard_inter_iff M).mp hM
      have hpath : ∀ z : F, ∃ x₀ ∈ bccSeedBox d rStar, ∃ π : List (BCCVertex d),
          IsOpenBackbendPathFromTo ω β (bccSlab d t) x₀ z.1 π :=
        fun z ↦ mem_bccBackbendCluster_iff.mp (hFC z.1 z.2)
      choose x₀ hx₀ π hπ using hpath
      let U : Finset (BCCVertex d) := F.attach.biUnion fun z ↦ (π z).toFinset
      let l : ℕ := U.sup fun u ↦ Finset.univ.sup fun i : Fin d ↦ (u.1 i).natAbs
      refine ⟨l, ?_⟩
      have hF_sub : (F : Set (BCCVertex d)) ⊆
          bccBackbendCluster ω β (bccCylBox d l t) (bccSeedBox d rStar) ∩ bccTopFace d l t := by
        intro z hz
        have hπ_back := (isOpenBackbendPathFromTo_iff.mp (hπ ⟨z, hz⟩)).1
        have hπ_back' := isBackbendPathFromTo_iff.mp hπ_back
        have hmem_cyl : ∀ u ∈ π ⟨z, hz⟩, u ∈ bccCylBox d l t := fun u hu ↦ by
          have huU : u ∈ U := Finset.mem_biUnion.mpr
            ⟨⟨z, hz⟩, Finset.mem_attach _ _, List.mem_toFinset.mpr hu⟩
          have hu_slab := mem_bccSlab_iff.mp ((isBCCPath_iff.mp hπ_back'.2.1).2.2.1 u hu)
          refine mem_bccCylBox_iff.mpr ⟨fun i _ ↦ ?_, hu_slab.1, hu_slab.2⟩
          have hi1 : (u.1 i).natAbs ≤ Finset.univ.sup fun j : Fin d ↦ (u.1 j).natAbs :=
            Finset.le_sup (f := fun j : Fin d ↦ (u.1 j).natAbs) (Finset.mem_univ i)
          have hi2 : (u.1 i).natAbs ≤ l := hi1.trans
            (Finset.le_sup (f := fun v : BCCVertex d ↦
              Finset.univ.sup fun j : Fin d ↦ (v.1 j).natAbs) huU)
          rcases Int.natAbs_eq (u.1 i) with h | h <;> rw [abs_le] <;> omega
        have hz_in_path : z ∈ π ⟨z, hz⟩ := List.mem_of_getLast? hπ_back'.2.2.2.1
        refine ⟨mem_bccBackbendCluster_iff.mpr
            ⟨x₀ ⟨z, hz⟩, hx₀ ⟨z, hz⟩, π ⟨z, hz⟩, (hπ ⟨z, hz⟩).mono_set_mem hmem_cyl⟩,
          mem_bccTopFace_iff.mpr ⟨hmem_cyl z hz_in_path, mem_bccSlabLevel_iff.mp (hFT hz)⟩⟩
      have hcard_le := Set.ncard_le_ncard hF_sub ((finite_bccTopFace d l t).inter_of_right _)
      simpa [hFcard] using hcard_le
  have htend_enn : Tendsto (fun l ↦ μ (E l)) atTop (𝓝 (μ (⋃ l, E l))) :=
    tendsto_measure_iUnion_atTop hE_mono
  have htend_real : Tendsto (fun l ↦ μ.real (E l)) atTop (𝓝 (μ.real (⋃ l, E l))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp htend_enn
  rw [hUnion_eq] at htend_real
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp (htend_real.eventually (Ioi_mem_nhds hc))
  let m : ℕ := max 1 (max Lmin L₀)
  let l : ℕ := 2 * kHat * m
  have hm_pos : 0 < m := by omega
  have hl_pos : 0 < l := Nat.mul_pos (Nat.mul_pos (by decide) hk) hm_pos
  have hLmin_le : Lmin ≤ l := (le_trans (le_trans (le_max_left _ _) (le_max_right 1 _))
    (Nat.le_mul_of_pos_left m (Nat.mul_pos (by decide) hk)))
  have hL₀_le : L₀ ≤ l := (le_trans (le_trans (le_max_right _ _) (le_max_right 1 _))
    (Nat.le_mul_of_pos_left m (Nat.mul_pos (by decide) hk)))
  exact ⟨l, hLmin_le, hl_pos, ⟨m, rfl⟩, hL₀ l hL₀_le⟩

private lemma tendsto_bondMeasure_real_topFace_ncard_zero {d : ℕ} (hd : 1 ≤ d) (β : BackbendSeq)
    (rStar l M : ℕ) (hM : 0 < M) {p : unitInterval} (hp : (p : ℝ) < 1) :
    Tendsto (fun s : ℕ ↦ ((bccGraph d).bondMeasure p).real
      {ω | M ≤ (bccBackbendCluster ω β (bccCylBox d l s) (bccSeedBox d rStar) ∩
        bccTopFace d l s).ncard}) atTop (𝓝 0) := by
  classical
  let μ := (bccGraph d).bondMeasure p
  let V_cyl : Set (BCCVertex d) :=
    {x | (∀ i : Fin d, i.1 < d - 1 → |x.1 i| ≤ (l : ℤ)) ∧ 0 ≤ bccLastCoord d x}
  let U : ℕ → Set (BCCBondConfig d) := fun m ↦
    {ω | ∃ z ∈ bccBackbendCluster ω β V_cyl (bccSeedBox d rStar), (m : ℤ) ≤ bccLastCoord d z}
  have hU_meas : ∀ m : ℕ, MeasurableSet (U m) := fun m ↦ by
    rw [show U m = ⋃ z : {z : BCCVertex d // (m : ℤ) ≤ bccLastCoord d z},
        {ω | z.1 ∈ bccBackbendCluster ω β V_cyl (bccSeedBox d rStar)} by
      ext ω
      simp only [U, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun ⟨z, hzC, hzm⟩ ↦ ⟨⟨z, hzm⟩, hzC⟩, fun ⟨z, hzC⟩ ↦ ⟨z.1, hzC, z.2⟩⟩]
    exact MeasurableSet.iUnion fun z ↦
      measurableSet_mem_bccBackbendCluster β V_cyl (bccSeedBox d rStar) z.1
  have hU_anti : Antitone U := fun m₁ m₂ hm ω ⟨z, hzC, hzm⟩ ↦
    ⟨z, hzC, (Nat.cast_le.mpr hm).trans hzm⟩
  have hInter_sub : (⋂ m : ℕ, U m) ⊆
      {ω | (bccBackbendCluster ω β V_cyl (bccSeedBox d rStar)).Infinite} := by
    intro ω hω
    by_contra hnot
    have hfin : (bccBackbendCluster ω β V_cyl (bccSeedBox d rStar)).Finite :=
      Set.not_infinite.mp hnot
    let B : ℕ := hfin.toFinset.sup (fun z ↦ (bccLastCoord d z).natAbs) + 1
    obtain ⟨z, hzC, hzB⟩ := Set.mem_iInter.mp hω B
    have hle := Finset.le_sup (f := fun z : BCCVertex d ↦ (bccLastCoord d z).natAbs)
      (hfin.mem_toFinset.mpr hzC)
    omega
  have hCyl0 : μ.real {ω | (bccBackbendCluster ω β V_cyl (bccSeedBox d rStar)).Infinite} = 0 :=
    bondMeasure_real_infinite_verticalCyl_eq_zero hd l β (bccSeedBox d rStar)
      (finite_bccSeedBox d rStar) hp
  have hInter_zero : μ.real (⋂ m : ℕ, U m) = 0 :=
    le_antisymm ((measureReal_mono hInter_sub (measure_ne_top μ _)).trans_eq hCyl0)
      measureReal_nonneg
  have htend_enn : Tendsto (fun m ↦ μ (U m)) atTop (𝓝 (μ (⋂ m, U m))) :=
    MeasureTheory.tendsto_measure_iInter_atTop (fun m ↦ (hU_meas m).nullMeasurableSet) hU_anti
      ⟨0, measure_ne_top μ _⟩
  have htend_real : Tendsto (fun m ↦ μ.real (U m)) atTop (𝓝 0) := by
    rw [← hInter_zero]
    exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp htend_enn
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun s ↦ ?_) htend_real
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _)
  have hnon : (bccBackbendCluster ω β (bccCylBox d l s) (bccSeedBox d rStar) ∩
      bccTopFace d l s).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    dsimp only [Set.mem_ofPred_eq] at hω
    rw [hempty, Set.ncard_empty] at hω
    omega
  obtain ⟨z, hzC, hzT⟩ := hnon
  refine ⟨z, bccBackbendCluster_mono le_rfl le_rfl (fun x hx ↦ ?_) Set.Subset.rfl hzC, ?_⟩
  · exact ⟨(mem_bccCylBox_iff.mp hx).1, (mem_bccCylBox_iff.mp hx).2.1⟩
  · rw [(mem_bccTopFace_iff.mp hzT).2]

private lemma exists_stopHeight_cylBox_topFace_le {d kHat : ℕ} (hd : 1 ≤ d) (hk : 0 < kHat)
    (β : BackbendSeq) (rStar l t M : ℕ) (hM : 0 < M) (ht_dvd : (2 * kHat) ∣ t)
    {p : unitInterval} (hp : (p : ℝ) < 1) {b : ℝ} (hb : 0 < b)
    (ht_gt : b < ((bccGraph d).bondMeasure p).real
      {ω | M ≤ (bccBackbendCluster ω β (bccCylBox d l t) (bccSeedBox d rStar) ∩
        bccTopFace d l t).ncard}) :
    ∃ s : ℕ, t + 2 * kHat ≤ s ∧ (2 * kHat) ∣ s ∧ 2 * kHat ≤ s ∧
      ((bccGraph d).bondMeasure p).real
        {ω | M ≤ (bccBackbendCluster ω β (bccCylBox d l s) (bccSeedBox d rStar) ∩
          bccTopFace d l s).ncard} ≤ b ∧
      b < ((bccGraph d).bondMeasure p).real
        {ω | M ≤ (bccBackbendCluster ω β (bccCylBox d l (s - 2 * kHat)) (bccSeedBox d rStar) ∩
          bccTopFace d l (s - 2 * kHat)).ncard} := by
  classical
  let μ := (bccGraph d).bondMeasure p
  let P : ℕ → ℝ := fun s ↦ μ.real
    {ω | M ≤ (bccBackbendCluster ω β (bccCylBox d l s) (bccSeedBox d rStar) ∩
      bccTopFace d l s).ncard}
  obtain ⟨q, hq⟩ := ht_dvd
  have htend := tendsto_bondMeasure_real_topFace_ncard_zero hd β rStar l M hM hp
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds hb))
  have hex : ∃ m : ℕ, q ≤ m ∧ P (2 * kHat * m) ≤ b := by
    refine ⟨q + N, Nat.le_add_right q N, ?_⟩
    have hge : N ≤ 2 * kHat * (q + N) :=
      (Nat.le_add_left N q).trans (Nat.le_mul_of_pos_left (q + N) (by omega))
    exact (hN _ hge).le
  let m₀ : ℕ := Nat.find hex
  have hm₀_spec : q ≤ m₀ ∧ P (2 * kHat * m₀) ≤ b := Nat.find_spec hex
  have hm₀_ne : m₀ ≠ q := fun heq ↦ by
    have hP := hm₀_spec.2
    rw [heq, ← hq] at hP
    exact absurd ht_gt (not_lt.mpr hP)
  have hqm₀ : q < m₀ := lt_of_le_of_ne hm₀_spec.1 hm₀_ne.symm
  have hm₀_pos : 0 < m₀ := lt_of_le_of_lt (Nat.zero_le q) hqm₀
  have hprev_not : ¬(q ≤ m₀ - 1 ∧ P (2 * kHat * (m₀ - 1)) ≤ b) :=
    Nat.find_min hex (Nat.sub_lt hm₀_pos Nat.one_pos)
  have hprev_gt : b < P (2 * kHat * (m₀ - 1)) := by
    have hq_le : q ≤ m₀ - 1 := by omega
    exact lt_of_not_ge fun hle ↦ hprev_not ⟨hq_le, hle⟩
  refine ⟨2 * kHat * m₀, ?_, ⟨m₀, rfl⟩, Nat.le_mul_of_pos_right _ hm₀_pos, hm₀_spec.2, ?_⟩
  · have : t + 2 * kHat = 2 * kHat * (q + 1) := by rw [hq]; ring
    rw [this]
    exact Nat.mul_le_mul_left _ hqm₀
  · have hsub : 2 * kHat * m₀ - 2 * kHat = 2 * kHat * (m₀ - 1) := by
      cases m₀ with
      | zero => omega
      | succ m => simp [Nat.mul_succ]
    rwa [hsub]

/-- **Lemma A.1**: in Case 1
($\theta^\beta_{\mathbb{S}_t}(p) = 0$ for all $t > 0$) with $d \ge 2$, $0 < p < 1$, $\hat{k} > 0$,
$n^* > 0$, $0 < \varepsilon^* < 1$, and half-space seed survival above
$1 - 2^{-2^{d-1}} (\varepsilon^*/5)^{d 2^{d-1}}$, there exist $l^*, t^* \in 2\hat{k}\mathbb{N}$
with $l^* \ge r^*$ such that both top-face orthants $T^u(l^*, t^*)$ and positive side-face
orthants $F^v_{(d-1)^+}(l^*, t^*)$ contain at least $n^*$ cluster vertices with probability
$> 1 - \varepsilon^* / 5$. -/
theorem lemma_enough_vertices_case1 {d kHat : ℕ} (hd : 2 ≤ d) (hk : 0 < kHat) (β : BackbendSeq)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hslab0 : ∀ t : ℕ, 0 < t → bccTheta d β (bccSlab d t) p = 0)
    (rStar nStar : ℕ) (hnStar : 0 < nStar) {epsStar : ℝ}
    (heps0 : 0 < epsStar) (heps1 : epsStar < 1)
    (hsurv : 1 - (1 / (2 : ℝ) ^ (2 ^ (d - 1))) * (epsStar / 5) ^ (d * 2 ^ (d - 1)) <
      ((bccGraph d).bondMeasure p).real
        {ω | (bccBackbendCluster ω β (bccHalfSpace d) (bccSeedBox d rStar)).Infinite}) :
    ∃ lStar tStar : ℕ, 0 < lStar ∧ 0 < tStar ∧ (2 * kHat) ∣ lStar ∧ (2 * kHat) ∣ tStar ∧
      rStar ≤ lStar ∧
      (∀ u : Fin (d - 1) → Bool, 1 - epsStar / 5 < ((bccGraph d).bondMeasure p).real
        {ω | nStar ≤ (bccBackbendCluster ω β (bccCylBox d lStar tStar)
          (bccSeedBox d rStar) ∩ bccTopOrthant u lStar tStar).ncard}) ∧
      (∀ v : Fin (d - 2) → Bool, 1 - epsStar / 5 < ((bccGraph d).bondMeasure p).real
        {ω | nStar ≤ (bccBackbendCluster ω β (bccCylBox d lStar tStar)
          (bccSeedBox d rStar) ∩ bccPosSideOrthant v lStar tStar).ncard}) := by
  let μ := (bccGraph d).bondMeasure p
  let q : ℝ := 1 - (p : ℝ) ^ (2 * kHat)
  have hq0 : 0 ≤ q := sub_nonneg.mpr (pow_le_one₀ p.2.1 p.2.2)
  have hq1 : q < 1 := by
    have : 0 < (p : ℝ) ^ (2 * kHat) := pow_pos hp0 (2 * kHat)
    linarith
  have htend_q : Tendsto (fun k : ℕ ↦ (1 - q ^ k) ^ nStar) atTop (𝓝 1) := by
    have ht1 : Tendsto (fun k : ℕ ↦ 1 - q ^ k) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
    simpa using ht1.pow nStar
  obtain ⟨K_k, hK_k⟩ := Filter.eventually_atTop.mp
    (htend_q.eventually (Ioi_mem_nhds (by linarith : 1 - epsStar / 10 < 1)))
  let kStar : ℕ := max 1 K_k
  have hkStar_pos : 0 < kStar := by omega
  have hkStar_bnd : 1 - epsStar / 10 < (1 - (1 - (p : ℝ) ^ (2 * kHat)) ^ kStar) ^ nStar :=
    hK_k kStar (le_max_right 1 K_k)
  let M : ℕ := 2 ^ (d - 1) * kStar * nStar
  have hM_pos : 0 < M := Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) hkStar_pos) hnStar
  let eta : ℝ := 1 - (1 / (2 : ℝ) ^ (2 ^ (d - 1))) * (epsStar / 5) ^ (d * 2 ^ (d - 1))
  let bound : ℝ := 1 - (epsStar / 10) ^ (2 ^ (d - 1))
  have hbound_pos : 0 < bound := by
    dsimp [bound]
    have hlt1 : (epsStar / 10) ^ (2 ^ (d - 1)) < 1 :=
      pow_lt_one₀ (by linarith) (by linarith) (pow_ne_zero _ (by decide))
    linarith
  have hpow_cmp : (1 / (2 : ℝ) ^ (2 ^ (d - 1))) * (epsStar / 5) ^ (d * 2 ^ (d - 1)) <
      (epsStar / 10) ^ (2 ^ (d - 1)) := by
    let m : ℕ := 2 ^ (d - 1)
    have hm_pos : 0 < m := pow_pos (by decide) _
    have hdm : d * m = m + (d - 1) * m := by
      have : d = 1 + (d - 1) := by omega
      conv_lhs => rw [this, add_mul, one_mul]
    have hsplit_eps : (epsStar / 10) ^ m = (1 / (2 : ℝ) ^ m) * (epsStar / 5) ^ m := by
      rw [show epsStar / 10 = (1 / 2 : ℝ) * (epsStar / 5) by ring, mul_pow, one_div_pow]
    have hpow_lt1 : (epsStar / 5) ^ ((d - 1) * m) < 1 :=
      pow_lt_one₀ (by linarith) (by linarith) (Nat.mul_ne_zero (by omega) hm_pos.ne')
    have hc_pos : 0 < (1 / (2 : ℝ) ^ m) * (epsStar / 5) ^ m :=
      mul_pos (one_div_pos.mpr (pow_pos (by norm_num) _)) (pow_pos (by linarith) _)
    rw [hsplit_eps, hdm, pow_add, ← mul_assoc]
    exact mul_lt_of_lt_one_right hc_pos hpow_lt1
  have heta_gt_bound : bound < eta := by dsimp [bound, eta]; linarith
  have hclaim1 := claim_survives_prob_zero_case1 (by omega : 1 ≤ d) β hp1 hslab0 rStar M
  let P_inf : ℕ → BCCBondConfig d → Prop := fun t ω ↦
    (M : ℕ∞) ≤ (bccBackbendCluster ω β (bccSlab d t) (bccSeedBox d rStar) ∩
      bccSlabLevel d t).encard
  have hP_inf_meas : ∀ t : ℕ, MeasurableSet {ω | P_inf t ω} := fun t ↦
    measurableSet_encard_ge_bccBackbendCluster β (bccSlab d t) (bccSeedBox d rStar)
      (bccSlabLevel d t) M
  have hzero_inf : μ.real {ω | ω ∈ {ω | (bccBackbendCluster ω β (bccHalfSpace d)
      (bccSeedBox d rStar)).Infinite} ∧ {t : ℕ | ¬ P_inf t ω}.Infinite} = 0 := by
    simpa [P_inf] using hclaim1
  obtain ⟨K₀, hK₀⟩ := exists_index_measureReal_gt_of_inf_bad_eq_zero hP_inf_meas hsurv hzero_inf
  have hGoodTop : ∀ t : ℕ, K₀ ≤ t → bound < μ.real {ω | P_inf t ω} := fun t ht ↦ by
    have hsub : {ω | ∀ j ≥ K₀, P_inf j ω} ⊆ {ω | P_inf t ω} := fun ω hω ↦ hω t ht
    exact heta_gt_bound.trans (hK₀.trans_le (measureReal_mono hsub (measure_ne_top μ _)))
  let Valid : ℕ × ℕ × ℕ → Prop := fun ⟨l, t, s⟩ ↦
    K₀ ≤ t ∧ (2 * kHat) ∣ t ∧ 0 < t ∧ rStar ≤ l ∧ 0 < l ∧ (2 * kHat) ∣ l ∧
      t + 2 * kHat ≤ s ∧ (2 * kHat) ∣ s ∧ 2 * kHat ≤ s ∧
      μ.real {ω | M ≤ (bccBackbendCluster ω β (bccCylBox d l s) (bccSeedBox d rStar) ∩
        bccTopFace d l s).ncard} ≤ bound ∧
      bound < μ.real {ω | M ≤ (bccBackbendCluster ω β (bccCylBox d l (s - 2 * kHat))
        (bccSeedBox d rStar) ∩ bccTopFace d l (s - 2 * kHat)).ncard}
  have hmake : ∀ (t Lmin : ℕ), K₀ ≤ t → (2 * kHat) ∣ t → 0 < t →
      ∃ x : ℕ × ℕ × ℕ, Valid x ∧ x.2.1 = t ∧ Lmin ≤ x.1 := by
    intro t Lmin htK htdvd htpos
    obtain ⟨l, hlL, hlpos, hldvd, hlgt⟩ :=
      exists_width_cylBox_topFace_ge β p rStar t M kHat hk (hGoodTop t htK) (max rStar Lmin)
    obtain ⟨s, hts, hsdvd, hs2k, hsle, hsgt⟩ :=
      exists_stopHeight_cylBox_topFace_le (by omega : 1 ≤ d) hk β rStar l t M hM_pos htdvd
        hp1 hbound_pos hlgt
    exact ⟨⟨l, t, s⟩, ⟨htK, htdvd, htpos, (le_max_left rStar Lmin).trans hlL, hlpos, hldvd,
      hts, hsdvd, hs2k, hsle, hsgt⟩, rfl, (le_max_right rStar Lmin).trans hlL⟩
  let seq : ℕ → {x : ℕ × ℕ × ℕ // Valid x} := Nat.rec
    (let t₀ := 2 * kHat * (K₀ + 1)
     have ht₀K : K₀ ≤ t₀ := (Nat.le_add_right K₀ 1).trans
       (Nat.le_mul_of_pos_left (K₀ + 1) (Nat.mul_pos (by decide) hk))
     have ht₀dvd : (2 * kHat) ∣ t₀ := ⟨K₀ + 1, rfl⟩
     have ht₀pos : 0 < t₀ := Nat.mul_pos (by omega) (Nat.succ_pos K₀)
     let h := hmake t₀ rStar ht₀K ht₀dvd ht₀pos
     ⟨Classical.choose h, (Classical.choose_spec h).1⟩)
    (fun _ prev ↦
      let l_p := prev.1.1
      let s_p := prev.1.2.2
      have hpv := prev.2
      let t_n := s_p + 2 * kHat
      have htnK : K₀ ≤ t_n :=
        ((hpv.1.trans (Nat.le_add_right _ _)).trans hpv.2.2.2.2.2.2.1).trans
          (Nat.le_add_right _ _)
      have htn_dvd : (2 * kHat) ∣ t_n := dvd_add hpv.2.2.2.2.2.2.2.1 (dvd_refl _)
      have htn_pos : 0 < t_n := by omega
      let h := hmake t_n (l_p + 1) htnK htn_dvd htn_pos
      ⟨Classical.choose h, (Classical.choose_spec h).1⟩)
  have hseq_l_inc : ∀ k : ℕ, (seq k).1.1 < (seq (k + 1)).1.1 := fun k ↦ by
    let prev := seq k
    let hpv := prev.2
    let t_n := prev.1.2.2 + 2 * kHat
    have htnK : K₀ ≤ t_n :=
      ((hpv.1.trans (Nat.le_add_right _ _)).trans hpv.2.2.2.2.2.2.1).trans
        (Nat.le_add_right _ _)
    have htn_dvd : (2 * kHat) ∣ t_n := dvd_add hpv.2.2.2.2.2.2.2.1 (dvd_refl _)
    have htn_pos : 0 < t_n := by omega
    have hle := (Classical.choose_spec (hmake t_n (prev.1.1 + 1) htnK htn_dvd htn_pos)).2.2
    exact Nat.lt_of_succ_le hle
  have hseq_s_inc : ∀ k : ℕ, (seq k).1.2.2 < (seq (k + 1)).1.2.2 := fun k ↦ by
    let prev := seq k
    let hpv := prev.2
    let t_n := prev.1.2.2 + 2 * kHat
    have htnK : K₀ ≤ t_n :=
      ((hpv.1.trans (Nat.le_add_right _ _)).trans hpv.2.2.2.2.2.2.1).trans
        (Nat.le_add_right _ _)
    have htn_dvd : (2 * kHat) ∣ t_n := dvd_add hpv.2.2.2.2.2.2.2.1 (dvd_refl _)
    have htn_pos : 0 < t_n := by omega
    have heq := (Classical.choose_spec (hmake t_n (prev.1.1 + 1) htnK htn_dvd htn_pos)).2.1
    have hvalid := (seq (k + 1)).2
    change prev.1.2.2 < (seq (k + 1)).1.2.2
    have ht_eq : t_n = (seq (k + 1)).1.2.1 := heq.symm
    have hs_ge : (seq (k + 1)).1.2.1 + 2 * kHat ≤ (seq (k + 1)).1.2.2 := hvalid.2.2.2.2.2.2.1
    have hlt : prev.1.2.2 < t_n := Nat.lt_add_of_pos_right (by omega)
    exact hlt.trans_le (ht_eq.le.trans (Nat.le_trans (Nat.le_add_right _ _) hs_ge))
  let lSeq : ℕ → ℕ := fun k ↦ (seq k).1.1
  let sSeq : ℕ → ℕ := fun k ↦ (seq k).1.2.2
  obtain ⟨k₀, hk₀_box⟩ := claim_enough_vertices_box_seq hd β hp1 rStar lSeq sSeq
    (fun k ↦ (seq k).2.2.2.2.1) hseq_l_inc hseq_s_inc kStar nStar hsurv
  let lStar := lSeq k₀
  let tStar := sSeq k₀
  have hvk₀ := (seq k₀).2
  have hl_pos : 0 < lStar := hvk₀.2.2.2.2.1
  have hl_dvd : (2 * kHat) ∣ lStar := hvk₀.2.2.2.2.2.1
  have hr_le : rStar ≤ lStar := hvk₀.2.2.2.1
  have hs_2k : 2 * kHat ≤ tStar := hvk₀.2.2.2.2.2.2.2.2.1
  have ht_pos : 0 < tStar := lt_of_lt_of_le (by omega) hs_2k
  have ht_dvd : (2 * kHat) ∣ tStar := hvk₀.2.2.2.2.2.2.2.1
  have hs_le : μ.real {ω | M ≤ (bccBackbendCluster ω β (bccCylBox d lStar tStar)
      (bccSeedBox d rStar) ∩ bccTopFace d lStar tStar).ncard} ≤ bound :=
    hvk₀.2.2.2.2.2.2.2.2.2.1
  have hs_prev_gt : bound < μ.real {ω | M ≤ (bccBackbendCluster ω β
      (bccCylBox d lStar (tStar - 2 * kHat)) (bccSeedBox d rStar) ∩
      bccTopFace d lStar (tStar - 2 * kHat)).ncard} :=
    hvk₀.2.2.2.2.2.2.2.2.2.2
  refine ⟨lStar, tStar, hl_pos, ht_pos, hl_dvd, ht_dvd, hr_le, ?_, ?_⟩
  · have htop_lt : μ.real {ω | (bccBackbendCluster ω β (bccCylBox d lStar (tStar - 2 * kHat))
        (bccSeedBox d rStar) ∩ bccTopFace d lStar (tStar - 2 * kHat)).ncard <
        2 ^ (d - 1) * (kStar * nStar)} < (epsStar / 10) ^ (2 ^ (d - 1)) := by
      have hcompl := probReal_compl_eq_one_sub (μ := μ)
        (measurableSet_ncard_ge_bccBackbendCluster β (bccCylBox d lStar (tStar - 2 * kHat))
          (bccSeedBox d rStar) (finite_bccTopFace d lStar (tStar - 2 * kHat)) M)
      have hceq : ({ω | M ≤ (bccBackbendCluster ω β (bccCylBox d lStar (tStar - 2 * kHat))
          (bccSeedBox d rStar) ∩ bccTopFace d lStar (tStar - 2 * kHat)).ncard} :
          Set (BCCBondConfig d))ᶜ =
          {ω | (bccBackbendCluster ω β (bccCylBox d lStar (tStar - 2 * kHat))
            (bccSeedBox d rStar) ∩ bccTopFace d lStar (tStar - 2 * kHat)).ncard <
            2 ^ (d - 1) * (kStar * nStar)} := by
        ext ω
        simp [M, mul_assoc]
      rw [hceq] at hcompl
      dsimp [bound] at hs_prev_gt
      linarith
    have horth := bondMeasure_real_bccTopOrthant_ge_of_bccTopFace_lt β rStar lStar
      (tStar - 2 * kHat) (kStar * nStar) p (by linarith) htop_lt
    exact claim_topOrthant_lift (by omega : 1 ≤ d) β rStar lStar tStar kHat kStar nStar
      hl_pos hs_2k heps0 (by linarith) hkStar_bnd horth
  · let M₂ : ℕ := 2 * (d - 1) * 2 ^ (d - 2) * nStar
    let C : BCCBondConfig d → Set (BCCVertex d) := fun ω ↦
      bccBackbendCluster ω β (bccCylBox d lStar tStar) (bccSeedBox d rStar)
    let ET : Set (BCCBondConfig d) := {ω | (C ω ∩ bccTopFace d lStar tStar).ncard < M}
    let EF : Set (BCCBondConfig d) := {ω | (C ω ∩ bccSideFace d lStar tStar).ncard < M₂}
    have hET_meas : MeasurableSet ET := measurableSet_ncard_lt_bccBackbendCluster β
      (bccCylBox d lStar tStar) (bccSeedBox d rStar) (finite_bccTopFace d lStar tStar) M
    have hEF_meas : MeasurableSet EF := measurableSet_ncard_lt_bccBackbendCluster β
      (bccCylBox d lStar tStar) (bccSeedBox d rStar) (finite_bccSideFace d lStar tStar) M₂
    have hET_low : IsLowerSet ET := isLowerSet_ncard_lt_bccBackbendCluster β
      (bccCylBox d lStar tStar) (bccSeedBox d rStar) (finite_bccTopFace d lStar tStar) M
    have hEF_low : IsLowerSet EF := isLowerSet_ncard_lt_bccBackbendCluster β
      (bccCylBox d lStar tStar) (bccSeedBox d rStar) (finite_bccSideFace d lStar tStar) M₂
    have hfkg := bernoulliProdMeasure_real_mul_le_inter_of_isLowerSet
      (fun _ : (bccGraph d).edgeSet ↦ p) hET_low hEF_low hET_meas hEF_meas
    rw [← bernoulliHomMeasure_def, ← bondMeasure_def] at hfkg
    have hsub_inter : ET ∩ EF ⊆
        {ω | (C ω ∩ (bccTopFace d lStar tStar ∪ bccSideFace d lStar tStar)).ncard < M + M₂} := by
      intro ω ⟨h1, h2⟩
      have hcard_le : (C ω ∩ (bccTopFace d lStar tStar ∪ bccSideFace d lStar tStar)).ncard ≤
          (C ω ∩ bccTopFace d lStar tStar).ncard + (C ω ∩ bccSideFace d lStar tStar).ncard := by
        rw [Set.inter_union_distrib_left]
        exact Set.ncard_union_le _ _
      dsimp only [ET, EF, Set.mem_ofPred_eq] at h1 h2 ⊢
      omega
    have hbox_lt : μ.real {ω | (C ω ∩ (bccTopFace d lStar tStar ∪
        bccSideFace d lStar tStar)).ncard < M + M₂} <
        (1 / (2 : ℝ) ^ (2 ^ (d - 1))) * (epsStar / 5) ^ (d * 2 ^ (d - 1)) := by
      have hcompl := probReal_compl_eq_one_sub (μ := μ)
        (measurableSet_ncard_ge_bccBackbendCluster β (bccCylBox d lStar tStar)
          (bccSeedBox d rStar) (finite_bccTopFace_union_bccSideFace d lStar tStar) (M + M₂))
      have hceq : ({ω | M + M₂ ≤ (C ω ∩ (bccTopFace d lStar tStar ∪
          bccSideFace d lStar tStar)).ncard} : Set (BCCBondConfig d))ᶜ =
          {ω | (C ω ∩ (bccTopFace d lStar tStar ∪
            bccSideFace d lStar tStar)).ncard < M + M₂} := by
        ext ω; simp
      rw [hceq] at hcompl
      dsimp [C, M, M₂] at hcompl ⊢
      linarith [hk₀_box]
    have hprod_lt : μ.real ET * μ.real EF <
        (1 / (2 : ℝ) ^ (2 ^ (d - 1))) * (epsStar / 5) ^ (d * 2 ^ (d - 1)) :=
      hfkg.trans_lt ((measureReal_mono hsub_inter (measure_ne_top μ _)).trans_lt hbox_lt)
    have hET_ge : (1 / (2 : ℝ) ^ (2 ^ (d - 1))) * (epsStar / 5) ^ (2 ^ (d - 1)) ≤ μ.real ET := by
      have hcompl := probReal_compl_eq_one_sub (μ := μ)
        (measurableSet_ncard_ge_bccBackbendCluster β (bccCylBox d lStar tStar)
          (bccSeedBox d rStar) (finite_bccTopFace d lStar tStar) M)
      have hceq : ({ω | M ≤ (C ω ∩ bccTopFace d lStar tStar).ncard} :
          Set (BCCBondConfig d))ᶜ = ET := by ext ω; simp [ET]
      rw [hceq] at hcompl
      have hsplit : (epsStar / 10) ^ (2 ^ (d - 1)) =
          (1 / (2 : ℝ) ^ (2 ^ (d - 1))) * (epsStar / 5) ^ (2 ^ (d - 1)) := by
        rw [show epsStar / 10 = (1 / 2 : ℝ) * (epsStar / 5) by ring, mul_pow, one_div_pow]
      dsimp [bound] at hs_le
      linarith
    have hc_pos : 0 < (1 / (2 : ℝ) ^ (2 ^ (d - 1))) * (epsStar / 5) ^ (2 ^ (d - 1)) :=
      mul_pos (one_div_pos.mpr (pow_pos (by norm_num) _)) (pow_pos (by linarith) _)
    have hmul_lt : ((1 / (2 : ℝ) ^ (2 ^ (d - 1))) * (epsStar / 5) ^ (2 ^ (d - 1))) * μ.real EF <
        ((1 / (2 : ℝ) ^ (2 ^ (d - 1))) * (epsStar / 5) ^ (2 ^ (d - 1))) *
          (epsStar / 5) ^ ((d - 1) * 2 ^ (d - 1)) := by
      have hdm : d * 2 ^ (d - 1) = 2 ^ (d - 1) + (d - 1) * 2 ^ (d - 1) := by
        conv_lhs => arg 1; rw [show d = 1 + (d - 1) by omega]
        rw [add_mul, one_mul]
      have hmul_eq : (1 / (2 : ℝ) ^ (2 ^ (d - 1))) * (epsStar / 5) ^ (d * 2 ^ (d - 1)) =
          ((1 / (2 : ℝ) ^ (2 ^ (d - 1))) * (epsStar / 5) ^ (2 ^ (d - 1))) *
            (epsStar / 5) ^ ((d - 1) * 2 ^ (d - 1)) := by
        rw [hdm, pow_add, mul_assoc]
      calc ((1 / (2 : ℝ) ^ (2 ^ (d - 1))) * (epsStar / 5) ^ (2 ^ (d - 1))) * μ.real EF
          ≤ μ.real ET * μ.real EF := mul_le_mul_of_nonneg_right hET_ge measureReal_nonneg
        _ < (1 / (2 : ℝ) ^ (2 ^ (d - 1))) * (epsStar / 5) ^ (d * 2 ^ (d - 1)) := hprod_lt
        _ = _ := hmul_eq
    have hEF_lt : μ.real EF < (epsStar / 5) ^ ((d - 1) * 2 ^ (d - 1)) :=
      lt_of_mul_lt_mul_left hmul_lt hc_pos.le
    have hM2_eq : M₂ = (d - 1) * 2 ^ (d - 1) * nStar := by
      dsimp [M₂]
      rw [two_mul_pred_mul_pow_sub_two hd]
    dsimp only [EF, C] at hEF_lt
    rw [hM2_eq] at hEF_lt
    exact bondMeasure_real_bccPosSideOrthant_ge_of_bccSideFace_lt hd β rStar lStar tStar nStar p
      (by linarith) hEF_lt

end LemmaEnoughVerticesCase1

/-! ### 4. Lemma A.6 (Case 2) -/

section LemmaEnoughVerticesCase2

/-- **Lemma A.6**: in Case 2, if $d \ge 2$,
$\hat{k} > 0$, $p < 1$, $\varepsilon^* > 0$, and slab survival satisfies
$\mathbb{P}_p(|C^\beta_{\mathbb{S}_{t^*}}(D^*)| = \infty) > 1 - (\varepsilon^*/2)^{(d-1)2^{d-1}}$,
then there exists $l^* \in 2\hat{k}\mathbb{N}$ with $l^* \ge r^*$ such that every positive
side-face orthant $F^v_{(d-1)^+}(l^*, t^*)$ contains at least $n^*$ cluster vertices with
probability $> 1 - \varepsilon^* / 2$. -/
theorem lemma_enough_vertices_case2 {d kHat : ℕ} (hd : 2 ≤ d) (hk : 0 < kHat) (β : BackbendSeq)
    {p : unitInterval} (hp1 : (p : ℝ) < 1) (rStar tStar nStar : ℕ) {epsStar : ℝ}
    (heps0 : 0 < epsStar)
    (hsurv : 1 - (epsStar / 2) ^ ((d - 1) * 2 ^ (d - 1)) < ((bccGraph d).bondMeasure p).real
      {ω | (bccBackbendCluster ω β (bccSlab d tStar) (bccSeedBox d rStar)).Infinite}) :
    ∃ lStar : ℕ, 0 < lStar ∧ (2 * kHat) ∣ lStar ∧ rStar ≤ lStar ∧
      ∀ v : Fin (d - 2) → Bool, 1 - epsStar / 2 < ((bccGraph d).bondMeasure p).real
        {ω | nStar ≤ (bccBackbendCluster ω β (bccCylBox d lStar tStar)
          (bccSeedBox d rStar) ∩ bccPosSideOrthant v lStar tStar).ncard} := by
  let μ := (bccGraph d).bondMeasure p
  let lSeq : ℕ → ℕ := fun k ↦ 2 * kHat * (k + rStar + 1)
  let sSeq : ℕ → ℕ := fun _ ↦ tStar
  let L : ℕ → Set (BCCVertex d) := fun k ↦ bccSideFace d (lSeq k) tStar
  have hrl : ∀ k : ℕ, rStar ≤ lSeq k := fun k ↦ by
    have : k + rStar + 1 ≤ 2 * kHat * (k + rStar + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    dsimp [lSeq]; omega
  have hl_inc : ∀ k : ℕ, lSeq k < lSeq (k + 1) := fun k ↦ by
    dsimp [lSeq]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  let M : ℕ := (d - 1) * 2 ^ (d - 1) * nStar
  obtain ⟨k₀, hk₀⟩ := exists_index_bccCylBox_slice_ncard_ge (by omega : 1 ≤ d) β hp1 rStar M
    (bccSlab d tStar) lSeq sSeq
    (monotone_nat_of_le_succ fun k ↦ (hl_inc k).le) monotone_const L
    (fun k ↦ finite_bccSideFace d (lSeq k) tStar)
    (fun k ω hinf ↦ by
      have hnot_sub : ¬(bccBackbendCluster ω β (bccSlab d tStar) (bccSeedBox d rStar) ⊆
          bccCylBox d (lSeq k) tStar) :=
        fun hsub ↦ hinf ((finite_bccCylBox d (lSeq k) tStar).subset hsub)
      obtain ⟨z, hzC, hz_not⟩ := Set.not_subset.mp hnot_sub
      obtain ⟨x₀, hx₀, π, hπ⟩ := mem_bccBackbendCluster_iff.mp hzC
      obtain ⟨x, _, _, _, π₀, hπ₀, _, hside, _, _⟩ :=
        exists_exit_bccCylBox (by omega : 1 ≤ d) (bccSlab_subset_bccHalfSpace d tStar)
          (hrl k) hx₀ hz_not hπ
      exact ⟨x, mem_bccBackbendCluster_iff.mpr ⟨x₀, hx₀, π₀, hπ₀⟩, hside Set.Subset.rfl⟩)
    (fun k ω hnon ↦ by
      obtain ⟨z, hzC, hzL⟩ := hnon
      have hz_not : z ∉ bccCylBox d (lSeq k) tStar := by
        intro hzcyl
        obtain ⟨i, hi, heq⟩ := (mem_bccSideFace_iff.mp hzL).2
        have h2 := (mem_bccCylBox_iff.mp hzcyl).1 i hi
        have hlt := hl_inc k
        omega
      obtain ⟨x₀, hx₀, π, hπ⟩ := mem_bccBackbendCluster_iff.mp hzC
      obtain ⟨x, _, y, hy, π₀, hπ₀, _, hside, hadj, hω⟩ :=
        exists_exit_bccCylBox (by omega : 1 ≤ d)
          (fun _ hx ↦ bccCylBox_subset_bccHalfSpace d _ _ hx) (hrl k) hx₀ hz_not hπ
      exact ⟨x, ⟨mem_bccBackbendCluster_iff.mpr ⟨x₀, hx₀, π₀, hπ₀⟩,
        hside (fun _ hx ↦ bccCylBox_subset_bccSlab d _ _ hx)⟩, y, hy.2, hadj, hω⟩)
    hsurv
  let lStar := lSeq k₀
  have hcompl := probReal_compl_eq_one_sub (μ := μ)
    (measurableSet_ncard_ge_bccBackbendCluster β (bccCylBox d lStar tStar) (bccSeedBox d rStar)
      (finite_bccSideFace d lStar tStar) M)
  have hceq : ({ω | M ≤ (bccBackbendCluster ω β (bccCylBox d lStar tStar)
      (bccSeedBox d rStar) ∩ bccSideFace d lStar tStar).ncard} : Set (BCCBondConfig d))ᶜ =
      {ω | (bccBackbendCluster ω β (bccCylBox d lStar tStar) (bccSeedBox d rStar) ∩
        bccSideFace d lStar tStar).ncard < M} := by
    ext ω; simp
  rw [hceq] at hcompl
  have hside_lt : μ.real {ω | (bccBackbendCluster ω β (bccCylBox d lStar tStar)
      (bccSeedBox d rStar) ∩ bccSideFace d lStar tStar).ncard <
      (d - 1) * 2 ^ (d - 1) * nStar} < (epsStar / 2) ^ ((d - 1) * 2 ^ (d - 1)) := by
    dsimp [M, μ] at hk₀ hcompl ⊢
    linarith
  refine ⟨lStar, Nat.mul_pos (by omega) (by omega), ⟨k₀ + rStar + 1, rfl⟩, hrl k₀, ?_⟩
  exact bondMeasure_real_bccPosSideOrthant_ge_of_bccSideFace_lt hd β rStar lStar tStar nStar p
    (by linarith [heps0]) hside_lt

end LemmaEnoughVerticesCase2

end Papers.arxiv_2108_10025
