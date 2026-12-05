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

public import Papers.arxiv_2108_10025.CouplingTransition

/-!
# Wedge Regions, Target Boxes, and Iterated Slab Transitions (Lemma A.4)

This module formalizes the geometric boxes $B_i^\pm$, wedge regions $\mathcal{R}^\pm(z)$,
iterated strip sets $\mathcal{S}^+(z)$, and the events $G_i^\pm(x)$ together with their
strict-top counterparts, and proves **Lemma A.4** in
parametrized form (covering both Case 1 and Case 2) as well as its Case 1 specialization:
$$\mathbb{P}_{p - \delta^*}(G_i^+(x)) > (1 - \epsilon^*)^{2 i}, \qquad
\mathbb{P}_{p - \delta^*}(G_i^-(x)) > (1 - \epsilon^*)^{2 i}.$$

## Main declarations

- `bccBPlus`, `bccBMinus`: target boxes $B_i^+$ and $B_i^-$ for $i \ge 0$.
- `bccRPlus`, `bccRMinus`, `bccSPlus`: wedge regions $\mathcal{R}^\pm(z)$ and iterated strip
  regions $\mathcal{S}^+(z)$.
- `bccGPlus`, `bccGMinus`, `bccGPlusStrictAbove`, `bccGMinusStrictAbove`: iterated reachability
  events $G_i^\pm(x)$ and strict-top counterparts above $x_d$.
- `prob_bccGPlusStrictAbove_gt_of_coupling`, `prob_bccGMinusStrictAbove_gt_of_coupling`,
  `prob_bccGPlus_gt_of_coupling`, `prob_bccGMinus_gt_of_coupling`, `lemma_iteration_case1`:
  Lemma A.4 and its parametrized strict-top forms.

## Source correspondence

Corresponds to Pinaki Mandal and Souvik Roy, *"On percolation in a generalized backbend process"*,
`arXiv:2108.10025v1`:
- Section A.1 / Lemma A.4 (`\label{lemma iteration case 1}`, Appendix A.4):
  `bccBPlus`, `bccBMinus`, `bccRPlus`, `bccRMinus`, `bccSPlus`, `bccGPlus`, `bccGMinus`,
  `lemma_iteration_case1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_10025

open MeasureTheory ProbabilityTheory SimpleGraph Filter Topology unitInterval
open scoped ENNReal ProbabilityTheory

/-! ### 1. Boxes $B_i^\pm$, Wedge Regions $\mathcal{R}^\pm(z)$, and Events $G_i^\pm(x)$ -/

section WedgeRegionsAndEvents

/-- Target box
$B_i^+ = B([-l^*, l^*]^{d-2} \times [(i - 2) l^*, (i + 2) l^*] \times [2 i s^*, 2(i + 1) s^*])$.
-/
def bccBPlus (d lStar sStar i : ℕ) : Set (BCCVertex d) :=
  bccAxisBox d lStar (((i : ℤ) - 2) * (lStar : ℤ)) (((i : ℤ) + 2) * (lStar : ℤ))
    (2 * (i : ℤ) * (sStar : ℤ)) (2 * ((i : ℤ) + 1) * (sStar : ℤ))

theorem bccBPlus_def (d lStar sStar i : ℕ) :
    bccBPlus d lStar sStar i =
      bccAxisBox d lStar (((i : ℤ) - 2) * (lStar : ℤ)) (((i : ℤ) + 2) * (lStar : ℤ))
        (2 * (i : ℤ) * (sStar : ℤ)) (2 * ((i : ℤ) + 1) * (sStar : ℤ)) := (rfl)

@[simp, grind =]
theorem mem_bccBPlus_iff {d lStar sStar i : ℕ} {x : BCCVertex d} :
    x ∈ bccBPlus d lStar sStar i ↔
      x ∈ bccAxisBox d lStar (((i : ℤ) - 2) * (lStar : ℤ)) (((i : ℤ) + 2) * (lStar : ℤ))
        (2 * (i : ℤ) * (sStar : ℤ)) (2 * ((i : ℤ) + 1) * (sStar : ℤ)) := (Iff.rfl)

theorem finite_bccBPlus {d : ℕ} (hd : 2 ≤ d) (lStar sStar i : ℕ) :
    (bccBPlus d lStar sStar i).Finite :=
  finite_bccAxisBox hd _ _ _ _ _

/-- Symmetric target box
$B_i^- = B([-l^*, l^*]^{d-2} \times [(-i - 2) l^*, (-i + 2) l^*] \times
[2 i s^*, 2(i + 1) s^*])$. -/
def bccBMinus (d lStar sStar i : ℕ) : Set (BCCVertex d) :=
  bccAxisBox d lStar ((-(i : ℤ) - 2) * (lStar : ℤ)) ((-(i : ℤ) + 2) * (lStar : ℤ))
    (2 * (i : ℤ) * (sStar : ℤ)) (2 * ((i : ℤ) + 1) * (sStar : ℤ))

theorem bccBMinus_def (d lStar sStar i : ℕ) :
    bccBMinus d lStar sStar i =
      bccAxisBox d lStar ((-(i : ℤ) - 2) * (lStar : ℤ)) ((-(i : ℤ) + 2) * (lStar : ℤ))
        (2 * (i : ℤ) * (sStar : ℤ)) (2 * ((i : ℤ) + 1) * (sStar : ℤ)) := (rfl)

@[simp, grind =]
theorem mem_bccBMinus_iff {d lStar sStar i : ℕ} {x : BCCVertex d} :
    x ∈ bccBMinus d lStar sStar i ↔
      x ∈ bccAxisBox d lStar ((-(i : ℤ) - 2) * (lStar : ℤ)) ((-(i : ℤ) + 2) * (lStar : ℤ))
        (2 * (i : ℤ) * (sStar : ℤ)) (2 * ((i : ℤ) + 1) * (sStar : ℤ)) := (Iff.rfl)

theorem bccSpatialFlipPenult_image_bccBPlus {d : ℕ} (hd : 2 ≤ d) (lStar sStar i : ℕ) :
    bccSpatialFlipPenult d '' bccBPlus d lStar sStar i = bccBMinus d lStar sStar i := by
  rw [bccBPlus_def, bccBMinus_def, bccSpatialFlipPenult_image_bccAxisBox hd]
  congr 1 <;> ring

theorem bccSpatialFlipPenult_image_bccBPlus_zero {d : ℕ} (hd : 2 ≤ d) (lStar sStar : ℕ) :
    bccSpatialFlipPenult d '' bccBPlus d lStar sStar 0 = bccBPlus d lStar sStar 0 := by
  rw [bccSpatialFlipPenult_image_bccBPlus hd, bccBMinus_def, bccBPlus_def]
  simp

/-- Wedge region $\mathcal{R}^+(z) \subseteq \mathbb{H}$ characterized by cleared-denominator
linear inequalities for $y_{d-1}$:
$-5 l^* (2 s^*) + l^* y_d \le 2 s^* y_{d-1} \le 5 l^* (2 s^*) + l^* y_d$. -/
def bccRPlus (d lStar sStar : ℕ) (z : BCCVertex d) : Set (BCCVertex d) :=
  {y | (∀ i : Fin d, i.1 < d - 2 → |y.1 i| ≤ (2 * lStar : ℤ)) ∧
    (∀ _ : 2 ≤ d,
      -5 * (lStar : ℤ) * (2 * (sStar : ℤ)) + (lStar : ℤ) * bccLastCoord d y ≤
        2 * (sStar : ℤ) * y.1 ⟨d - 2, by omega⟩ ∧
      2 * (sStar : ℤ) * y.1 ⟨d - 2, by omega⟩ ≤
        5 * (lStar : ℤ) * (2 * (sStar : ℤ)) + (lStar : ℤ) * bccLastCoord d y) ∧
    0 ≤ bccLastCoord d y ∧ bccLastCoord d y ≤ bccLastCoord d z}

theorem bccRPlus_def (d lStar sStar : ℕ) (z : BCCVertex d) :
    bccRPlus d lStar sStar z =
      {y | (∀ i : Fin d, i.1 < d - 2 → |y.1 i| ≤ (2 * lStar : ℤ)) ∧
        (∀ _ : 2 ≤ d,
          -5 * (lStar : ℤ) * (2 * (sStar : ℤ)) + (lStar : ℤ) * bccLastCoord d y ≤
            2 * (sStar : ℤ) * y.1 ⟨d - 2, by omega⟩ ∧
          2 * (sStar : ℤ) * y.1 ⟨d - 2, by omega⟩ ≤
            5 * (lStar : ℤ) * (2 * (sStar : ℤ)) + (lStar : ℤ) * bccLastCoord d y) ∧
        0 ≤ bccLastCoord d y ∧ bccLastCoord d y ≤ bccLastCoord d z} := (rfl)

@[simp, grind =]
theorem mem_bccRPlus_iff {d lStar sStar : ℕ} {z y : BCCVertex d} :
    y ∈ bccRPlus d lStar sStar z ↔
      (∀ i : Fin d, i.1 < d - 2 → |y.1 i| ≤ (2 * lStar : ℤ)) ∧
        (∀ _ : 2 ≤ d,
          -5 * (lStar : ℤ) * (2 * (sStar : ℤ)) + (lStar : ℤ) * bccLastCoord d y ≤
            2 * (sStar : ℤ) * y.1 ⟨d - 2, by omega⟩ ∧
          2 * (sStar : ℤ) * y.1 ⟨d - 2, by omega⟩ ≤
            5 * (lStar : ℤ) * (2 * (sStar : ℤ)) + (lStar : ℤ) * bccLastCoord d y) ∧
        0 ≤ bccLastCoord d y ∧ bccLastCoord d y ≤ bccLastCoord d z := (Iff.rfl)

/-- Symmetric wedge region $\mathcal{R}^-(z) \subseteq \mathbb{H}$ with reversed tilt
$-5 l^* (2 s^*) - l^* y_d \le 2 s^* y_{d-1} \le 5 l^* (2 s^*) - l^* y_d$. -/
def bccRMinus (d lStar sStar : ℕ) (z : BCCVertex d) : Set (BCCVertex d) :=
  {y | (∀ i : Fin d, i.1 < d - 2 → |y.1 i| ≤ (2 * lStar : ℤ)) ∧
    (∀ _ : 2 ≤ d,
      -5 * (lStar : ℤ) * (2 * (sStar : ℤ)) - (lStar : ℤ) * bccLastCoord d y ≤
        2 * (sStar : ℤ) * y.1 ⟨d - 2, by omega⟩ ∧
      2 * (sStar : ℤ) * y.1 ⟨d - 2, by omega⟩ ≤
        5 * (lStar : ℤ) * (2 * (sStar : ℤ)) - (lStar : ℤ) * bccLastCoord d y) ∧
    0 ≤ bccLastCoord d y ∧ bccLastCoord d y ≤ bccLastCoord d z}

theorem bccRMinus_def (d lStar sStar : ℕ) (z : BCCVertex d) :
    bccRMinus d lStar sStar z =
      {y | (∀ i : Fin d, i.1 < d - 2 → |y.1 i| ≤ (2 * lStar : ℤ)) ∧
        (∀ _ : 2 ≤ d,
          -5 * (lStar : ℤ) * (2 * (sStar : ℤ)) - (lStar : ℤ) * bccLastCoord d y ≤
            2 * (sStar : ℤ) * y.1 ⟨d - 2, by omega⟩ ∧
          2 * (sStar : ℤ) * y.1 ⟨d - 2, by omega⟩ ≤
            5 * (lStar : ℤ) * (2 * (sStar : ℤ)) - (lStar : ℤ) * bccLastCoord d y) ∧
        0 ≤ bccLastCoord d y ∧ bccLastCoord d y ≤ bccLastCoord d z} := (rfl)

@[simp, grind =]
theorem mem_bccRMinus_iff {d lStar sStar : ℕ} {z y : BCCVertex d} :
    y ∈ bccRMinus d lStar sStar z ↔
      (∀ i : Fin d, i.1 < d - 2 → |y.1 i| ≤ (2 * lStar : ℤ)) ∧
        (∀ _ : 2 ≤ d,
          -5 * (lStar : ℤ) * (2 * (sStar : ℤ)) - (lStar : ℤ) * bccLastCoord d y ≤
            2 * (sStar : ℤ) * y.1 ⟨d - 2, by omega⟩ ∧
          2 * (sStar : ℤ) * y.1 ⟨d - 2, by omega⟩ ≤
            5 * (lStar : ℤ) * (2 * (sStar : ℤ)) - (lStar : ℤ) * bccLastCoord d y) ∧
        0 ≤ bccLastCoord d y ∧ bccLastCoord d y ≤ bccLastCoord d z := (Iff.rfl)

theorem bccRPlus_subset_bccHalfSlab (d lStar sStar : ℕ) (z : BCCVertex d) :
    bccRPlus d lStar sStar z ⊆ bccHalfSlab d 2 (2 * lStar) := fun _ hy ↦
  mem_bccHalfSlab_iff.mpr ⟨fun i hi ↦ by push_cast; exact hy.1 i hi, hy.2.2.1⟩

theorem bccRMinus_subset_bccHalfSlab (d lStar sStar : ℕ) (z : BCCVertex d) :
    bccRMinus d lStar sStar z ⊆ bccHalfSlab d 2 (2 * lStar) := fun _ hy ↦
  mem_bccHalfSlab_iff.mpr ⟨fun i hi ↦ by push_cast; exact hy.1 i hi, hy.2.2.1⟩

theorem bccRPlus_mono_height {d lStar sStar : ℕ} {w z : BCCVertex d}
    (hwz : bccLastCoord d w ≤ bccLastCoord d z) :
    bccRPlus d lStar sStar w ⊆ bccRPlus d lStar sStar z := fun _ hy ↦
  ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.trans hwz⟩

theorem bccRMinus_mono_height {d lStar sStar : ℕ} {w z : BCCVertex d}
    (hwz : bccLastCoord d w ≤ bccLastCoord d z) :
    bccRMinus d lStar sStar w ⊆ bccRMinus d lStar sStar z := fun _ hy ↦
  ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.trans hwz⟩

theorem bccSpatialFlipPenult_image_bccRPlus {d : ℕ} (hd : 2 ≤ d) (lStar sStar : ℕ)
    (z : BCCVertex d) :
    bccSpatialFlipPenult d '' bccRPlus d lStar sStar z =
      bccRMinus d lStar sStar (bccSpatialFlipPenult d z) := by
  let φ := bccSpatialFlipPenult d
  ext u
  rw [Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun i hi ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩
    · have hne : i.1 ≠ d - 2 := by omega
      simpa [φ, bccSpatialFlipPenult_val_of_ne y hne] using hy.1 i hi
    · rw [bccLastCoord_bccSpatialFlipPenult, bccSpatialFlipPenult_val_penult hd y]
      have hpen := hy.2.1 hd
      constructor <;> linarith
    · rw [bccLastCoord_bccSpatialFlipPenult]; exact hy.2.2.1
    · rw [bccLastCoord_bccSpatialFlipPenult, bccLastCoord_bccSpatialFlipPenult]; exact hy.2.2.2
  · intro hu
    refine ⟨φ u, ⟨fun i hi ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩, bccSpatialFlipPenult_involutive d u⟩
    · have hne : i.1 ≠ d - 2 := by omega
      simpa [φ, bccSpatialFlipPenult_val_of_ne u hne] using hu.1 i hi
    · rw [bccLastCoord_bccSpatialFlipPenult, bccSpatialFlipPenult_val_penult hd u]
      have hpen := hu.2.1 hd
      constructor <;> linarith
    · rw [bccLastCoord_bccSpatialFlipPenult]; exact hu.2.2.1
    · rw [bccLastCoord_bccSpatialFlipPenult, ← bccLastCoord_bccSpatialFlipPenult d z]
      exact hu.2.2.2

theorem bccRPlus_penult_abs_le {d lStar sStar : ℕ} (hd : 2 ≤ d) (hs : 0 < sStar)
    {k : ℕ} {z y : BCCVertex d} (hz : bccLastCoord d z ≤ 2 * (k : ℤ) * (sStar : ℤ))
    (hy : y ∈ bccRPlus d lStar sStar z) :
    |y.1 ⟨d - 2, by omega⟩| ≤ (max 5 (5 + k) : ℤ) * (lStar : ℤ) := by
  have hy_pen := hy.2.1 hd
  have hy_ht : 0 ≤ bccLastCoord d y ∧ bccLastCoord d y ≤ 2 * (k : ℤ) * (sStar : ℤ) :=
    ⟨hy.2.2.1, hy.2.2.2.trans hz⟩
  have hlo : -(5 * (lStar : ℤ)) * (2 * (sStar : ℤ)) ≤
      2 * (sStar : ℤ) * y.1 ⟨d - 2, by omega⟩ := by nlinarith
  have hhi : 2 * (sStar : ℤ) * y.1 ⟨d - 2, by omega⟩ ≤
      (5 + (k : ℤ)) * (lStar : ℤ) * (2 * (sStar : ℤ)) := by nlinarith
  have hs2 : (0 : ℤ) < 2 * (sStar : ℤ) := by omega
  have hlo' : -(5 * (lStar : ℤ)) ≤ y.1 ⟨d - 2, by omega⟩ := by nlinarith
  have hhi' : y.1 ⟨d - 2, by omega⟩ ≤ (5 + (k : ℤ)) * (lStar : ℤ) := by nlinarith
  rw [abs_le]
  constructor
  · have : (5 : ℤ) ≤ max 5 (5 + (k : ℤ)) := le_max_left _ _
    nlinarith
  · have : 5 + (k : ℤ) ≤ max 5 (5 + (k : ℤ)) := le_max_right _ _
    nlinarith

theorem bccRMinus_penult_abs_le {d lStar sStar : ℕ} (hd : 2 ≤ d) (hs : 0 < sStar)
    {k : ℕ} {z y : BCCVertex d} (hz : bccLastCoord d z ≤ 2 * (k : ℤ) * (sStar : ℤ))
    (hy : y ∈ bccRMinus d lStar sStar z) :
    |y.1 ⟨d - 2, by omega⟩| ≤ (max 5 (5 + k) : ℤ) * (lStar : ℤ) := by
  have him : bccSpatialFlipPenult d '' bccRPlus d lStar sStar (bccSpatialFlipPenult d z) =
      bccRMinus d lStar sStar z := by
    simpa [bccSpatialFlipPenult_involutive] using
      bccSpatialFlipPenult_image_bccRPlus hd lStar sStar (bccSpatialFlipPenult d z)
  have hmem : bccSpatialFlipPenult d y ∈
      bccRPlus d lStar sStar (bccSpatialFlipPenult d z) := by
    rw [← him] at hy
    obtain ⟨u, hu, hu_eq⟩ := hy
    have hu_val : u = bccSpatialFlipPenult d y := by
      have := congrArg (bccSpatialFlipPenult d) hu_eq
      simpa [bccSpatialFlipPenult_involutive] using this
    rwa [← hu_val]
  have hbd := bccRPlus_penult_abs_le hd hs (by simpa using hz) hmem
  simpa [bccSpatialFlipPenult_val_penult hd y] using hbd

/-- Appendix A.4 strip region
$\mathcal{S}^+(z) = \left(\bigcup_{j=0}^{i-1} B([-2l^*, 2l^*]^{d-2} \times
[jl^* - 3l^*, jl^* + 4l^*] \times [2js^*, 2js^* + 4s^*])\right) \cap \mathcal{R}^+(z)$. -/
def bccSPlus (d lStar sStar i : ℕ) (z : BCCVertex d) : Set (BCCVertex d) :=
  (⋃ j ∈ Finset.range i, bccAxisBox d (2 * lStar) ((j : ℤ) * lStar - 3 * lStar)
      ((j : ℤ) * lStar + 4 * lStar) (2 * (j : ℤ) * sStar) (2 * (j : ℤ) * sStar + 4 * sStar)) ∩
    bccRPlus d lStar sStar z

theorem bccSPlus_subset_bccRPlus (d lStar sStar i : ℕ) (z : BCCVertex d) :
    bccSPlus d lStar sStar i z ⊆ bccRPlus d lStar sStar z := Set.inter_subset_right

theorem bccSPlus_mono {d lStar sStar i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) {w z : BCCVertex d}
    (hwz : bccLastCoord d w ≤ bccLastCoord d z) :
    bccSPlus d lStar sStar i₁ w ⊆ bccSPlus d lStar sStar i₂ z :=
  Set.inter_subset_inter
    (Set.biUnion_subset_biUnion_left (Finset.range_mono hi))
    (bccRPlus_mono_height hwz)

/-- Iterated wedge-reachability event $G_i^+(x)$ (Lemma A.4). -/
def bccGPlus (d kHat rStar lStar sStar : ℕ) (β : BackbendSeq) (i : ℕ) (x : BCCVertex d) :
    Set (BCCBondConfig d) :=
  {ω | ∃ z ∈ bccBPlus d lStar sStar i, (2 * kHat : ℤ) ∣ bccLastCoord d z ∧
    bccTranslateSet (bccSeedBox d rStar) z ⊆
      bccBackbendCluster ω β (bccRPlus d lStar sStar z)
        (bccTranslateSet (bccSeedBox d rStar) x)}

theorem bccGPlus_def (d kHat rStar lStar sStar : ℕ) (β : BackbendSeq) (i : ℕ)
    (x : BCCVertex d) :
    bccGPlus d kHat rStar lStar sStar β i x =
      {ω | ∃ z ∈ bccBPlus d lStar sStar i, (2 * kHat : ℤ) ∣ bccLastCoord d z ∧
        bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccBackbendCluster ω β (bccRPlus d lStar sStar z)
            (bccTranslateSet (bccSeedBox d rStar) x)} := (rfl)

@[simp, grind =]
theorem mem_bccGPlus_iff {d kHat rStar lStar sStar : ℕ} {β : BackbendSeq} {i : ℕ}
    {x : BCCVertex d} {ω : BCCBondConfig d} :
    ω ∈ bccGPlus d kHat rStar lStar sStar β i x ↔
      ∃ z ∈ bccBPlus d lStar sStar i, (2 * kHat : ℤ) ∣ bccLastCoord d z ∧
        bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccBackbendCluster ω β (bccRPlus d lStar sStar z)
            (bccTranslateSet (bccSeedBox d rStar) x) := (Iff.rfl)

/-- Symmetric iterated wedge-reachability event $G_i^-(x)$. -/
def bccGMinus (d kHat rStar lStar sStar : ℕ) (β : BackbendSeq) (i : ℕ) (x : BCCVertex d) :
    Set (BCCBondConfig d) :=
  {ω | ∃ z ∈ bccBMinus d lStar sStar i, (2 * kHat : ℤ) ∣ bccLastCoord d z ∧
    bccTranslateSet (bccSeedBox d rStar) z ⊆
      bccBackbendCluster ω β (bccRMinus d lStar sStar z)
        (bccTranslateSet (bccSeedBox d rStar) x)}

theorem bccGMinus_def (d kHat rStar lStar sStar : ℕ) (β : BackbendSeq) (i : ℕ)
    (x : BCCVertex d) :
    bccGMinus d kHat rStar lStar sStar β i x =
      {ω | ∃ z ∈ bccBMinus d lStar sStar i, (2 * kHat : ℤ) ∣ bccLastCoord d z ∧
        bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccBackbendCluster ω β (bccRMinus d lStar sStar z)
            (bccTranslateSet (bccSeedBox d rStar) x)} := (rfl)

@[simp, grind =]
theorem mem_bccGMinus_iff {d kHat rStar lStar sStar : ℕ} {β : BackbendSeq} {i : ℕ}
    {x : BCCVertex d} {ω : BCCBondConfig d} :
    ω ∈ bccGMinus d kHat rStar lStar sStar β i x ↔
      ∃ z ∈ bccBMinus d lStar sStar i, (2 * kHat : ℤ) ∣ bccLastCoord d z ∧
        bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccBackbendCluster ω β (bccRMinus d lStar sStar z)
            (bccTranslateSet (bccSeedBox d rStar) x) := (Iff.rfl)

/-- Strict-top iterated wedge-reachability event above height $x_d$: paths stay in
$\mathcal{R}^+(z) \cap \{u \mid u_d \ge x_d\}$ and remain strictly below $z_d$ until reaching
$D^* + z$. -/
def bccGPlusStrictAbove (d kHat rStar lStar sStar : ℕ) (β : BackbendSeq) (i : ℕ)
    (x : BCCVertex d) : Set (BCCBondConfig d) :=
  {ω | ∃ z ∈ bccBPlus d lStar sStar i, (2 * kHat : ℤ) ∣ bccLastCoord d z ∧
    bccTranslateSet (bccSeedBox d rStar) z ⊆
      bccStrictTopCluster ω β
        (bccRPlus d lStar sStar z ∩ {u | bccLastCoord d x ≤ bccLastCoord d u})
        (bccTranslateSet (bccSeedBox d rStar) x)}

theorem bccGPlusStrictAbove_def (d kHat rStar lStar sStar : ℕ) (β : BackbendSeq) (i : ℕ)
    (x : BCCVertex d) :
    bccGPlusStrictAbove d kHat rStar lStar sStar β i x =
      {ω | ∃ z ∈ bccBPlus d lStar sStar i, (2 * kHat : ℤ) ∣ bccLastCoord d z ∧
        bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β
            (bccRPlus d lStar sStar z ∩ {u | bccLastCoord d x ≤ bccLastCoord d u})
            (bccTranslateSet (bccSeedBox d rStar) x)} := (rfl)

@[simp, grind =]
theorem mem_bccGPlusStrictAbove_iff {d kHat rStar lStar sStar : ℕ} {β : BackbendSeq} {i : ℕ}
    {x : BCCVertex d} {ω : BCCBondConfig d} :
    ω ∈ bccGPlusStrictAbove d kHat rStar lStar sStar β i x ↔
      ∃ z ∈ bccBPlus d lStar sStar i, (2 * kHat : ℤ) ∣ bccLastCoord d z ∧
        bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β
            (bccRPlus d lStar sStar z ∩ {u | bccLastCoord d x ≤ bccLastCoord d u})
            (bccTranslateSet (bccSeedBox d rStar) x) := (Iff.rfl)

/-- Symmetric strict-top iterated wedge-reachability event above height $x_d$. -/
def bccGMinusStrictAbove (d kHat rStar lStar sStar : ℕ) (β : BackbendSeq) (i : ℕ)
    (x : BCCVertex d) : Set (BCCBondConfig d) :=
  {ω | ∃ z ∈ bccBMinus d lStar sStar i, (2 * kHat : ℤ) ∣ bccLastCoord d z ∧
    bccTranslateSet (bccSeedBox d rStar) z ⊆
      bccStrictTopCluster ω β
        (bccRMinus d lStar sStar z ∩ {u | bccLastCoord d x ≤ bccLastCoord d u})
        (bccTranslateSet (bccSeedBox d rStar) x)}

theorem bccGMinusStrictAbove_def (d kHat rStar lStar sStar : ℕ) (β : BackbendSeq) (i : ℕ)
    (x : BCCVertex d) :
    bccGMinusStrictAbove d kHat rStar lStar sStar β i x =
      {ω | ∃ z ∈ bccBMinus d lStar sStar i, (2 * kHat : ℤ) ∣ bccLastCoord d z ∧
        bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β
            (bccRMinus d lStar sStar z ∩ {u | bccLastCoord d x ≤ bccLastCoord d u})
            (bccTranslateSet (bccSeedBox d rStar) x)} := (rfl)

@[simp, grind =]
theorem mem_bccGMinusStrictAbove_iff {d kHat rStar lStar sStar : ℕ} {β : BackbendSeq} {i : ℕ}
    {x : BCCVertex d} {ω : BCCBondConfig d} :
    ω ∈ bccGMinusStrictAbove d kHat rStar lStar sStar β i x ↔
      ∃ z ∈ bccBMinus d lStar sStar i, (2 * kHat : ℤ) ∣ bccLastCoord d z ∧
        bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β
            (bccRMinus d lStar sStar z ∩ {u | bccLastCoord d x ≤ bccLastCoord d u})
            (bccTranslateSet (bccSeedBox d rStar) x) := (Iff.rfl)

theorem bccGPlusStrictAbove_subset_bccGPlus (d kHat rStar lStar sStar : ℕ) (β : BackbendSeq)
    (i : ℕ) (x : BCCVertex d) :
    bccGPlusStrictAbove d kHat rStar lStar sStar β i x ⊆
      bccGPlus d kHat rStar lStar sStar β i x := by
  rintro ω ⟨z, hz, hdvd, hsub⟩
  exact ⟨z, hz, hdvd, hsub.trans ((bccStrictTopCluster_subset_bccBackbendCluster _ _ _ _).trans
    (bccBackbendCluster_mono le_rfl le_rfl Set.inter_subset_left Set.Subset.rfl))⟩

theorem bccGMinusStrictAbove_subset_bccGMinus (d kHat rStar lStar sStar : ℕ) (β : BackbendSeq)
    (i : ℕ) (x : BCCVertex d) :
    bccGMinusStrictAbove d kHat rStar lStar sStar β i x ⊆
      bccGMinus d kHat rStar lStar sStar β i x := by
  rintro ω ⟨z, hz, hdvd, hsub⟩
  exact ⟨z, hz, hdvd, hsub.trans ((bccStrictTopCluster_subset_bccBackbendCluster _ _ _ _).trans
    (bccBackbendCluster_mono le_rfl le_rfl Set.inter_subset_left Set.Subset.rfl))⟩

/-- Rectangular box enclosing both $\mathcal{R}^+(z)$ (for $z \in B_i^+$) and
$\mathcal{R}^-(z)$ (for $z \in B_i^-$) above height `xLo`. -/
def bccWedgeBoundBox (d lStar sStar i : ℕ) (xLo : ℤ) : Set (BCCVertex d) :=
  bccAxisBox d (2 * lStar) (-((6 + i : ℕ) : ℤ) * lStar) (((6 + i : ℕ) : ℤ) * lStar)
    xLo (2 * ((i + 1 : ℕ) : ℤ) * sStar)

theorem bccWedgeBoundBox_def (d lStar sStar i : ℕ) (xLo : ℤ) :
    bccWedgeBoundBox d lStar sStar i xLo =
      bccAxisBox d (2 * lStar) (-((6 + i : ℕ) : ℤ) * lStar) (((6 + i : ℕ) : ℤ) * lStar)
        xLo (2 * ((i + 1 : ℕ) : ℤ) * sStar) := (rfl)

theorem bccRPlus_inter_ge_subset_bccWedgeBoundBox {d lStar sStar i : ℕ} (hd : 2 ≤ d)
    (hs : 0 < sStar) {z : BCCVertex d} (hz : z ∈ bccBPlus d lStar sStar i) (xLo : ℤ) :
    bccRPlus d lStar sStar z ∩ {u | xLo ≤ bccLastCoord d u} ⊆
      bccWedgeBoundBox d lStar sStar i xLo := by
  intro y ⟨hy, hy_lo⟩
  have hz_ht : bccLastCoord d z ≤ 2 * ((i + 1 : ℕ) : ℤ) * sStar := by
    simpa [Nat.cast_add, Nat.cast_one] using (mem_bccAxisBox_iff.mp (mem_bccBPlus_iff.mp hz)).2.2.2
  have hpen := bccRPlus_penult_abs_le hd hs hz_ht hy
  have hmax : max 5 (5 + ((i + 1 : ℕ) : ℤ)) = (6 + i : ℤ) := by omega
  rw [hmax] at hpen
  have hpen_le := abs_le.mp hpen
  exact mem_bccAxisBox_iff.mpr ⟨hy.1, fun _ ↦ ⟨by push_cast; linarith, by push_cast; linarith⟩,
    hy_lo, hy.2.2.2.trans hz_ht⟩

theorem bccRMinus_inter_ge_subset_bccWedgeBoundBox {d lStar sStar i : ℕ} (hd : 2 ≤ d)
    (hs : 0 < sStar) {z : BCCVertex d} (hz : z ∈ bccBMinus d lStar sStar i) (xLo : ℤ) :
    bccRMinus d lStar sStar z ∩ {u | xLo ≤ bccLastCoord d u} ⊆
      bccWedgeBoundBox d lStar sStar i xLo := by
  intro y ⟨hy, hy_lo⟩
  have hz_ht : bccLastCoord d z ≤ 2 * ((i + 1 : ℕ) : ℤ) * sStar := by
    simpa [Nat.cast_add, Nat.cast_one] using (mem_bccAxisBox_iff.mp (mem_bccBMinus_iff.mp hz)).2.2.2
  have hpen := bccRMinus_penult_abs_le hd hs hz_ht hy
  have hmax : max 5 (5 + ((i + 1 : ℕ) : ℤ)) = (6 + i : ℤ) := by omega
  rw [hmax] at hpen
  have hpen_le := abs_le.mp hpen
  exact mem_bccAxisBox_iff.mpr ⟨hy.1, fun _ ↦ ⟨by push_cast; linarith, by push_cast; linarith⟩,
    hy_lo, hy.2.2.2.trans hz_ht⟩

theorem bccWedgeBoundBox_subset_bccHalfSlab (d lStar sStar i : ℕ) {xLo : ℤ} (hx : 0 ≤ xLo) :
    bccWedgeBoundBox d lStar sStar i xLo ⊆ bccHalfSlab d 2 (2 * lStar) := fun _ hy ↦
  have hy_ax := mem_bccAxisBox_iff.mp hy
  mem_bccHalfSlab_iff.mpr ⟨fun j hj ↦ by push_cast; exact hy_ax.1 j hj, hx.trans hy_ax.2.2.1⟩

theorem measurableSet_bccGPlusStrictAbove {d kHat rStar lStar sStar : ℕ} (hd : 2 ≤ d)
    (β : BackbendSeq) (i : ℕ) (x : BCCVertex d) :
    MeasurableSet (bccGPlusStrictAbove d kHat rStar lStar sStar β i x) := by
  let S : Set (BCCVertex d) := {z ∈ bccBPlus d lStar sStar i | (2 * kHat : ℤ) ∣ bccLastCoord d z}
  have hS : S.Finite := (finite_bccBPlus hd lStar sStar i).subset fun _ hz ↦ hz.1
  have heq : bccGPlusStrictAbove d kHat rStar lStar sStar β i x =
      ⋃ z ∈ S, {ω | bccTranslateSet (bccSeedBox d rStar) z ⊆ bccStrictTopCluster ω β
        (bccRPlus d lStar sStar z ∩ {u | bccLastCoord d x ≤ bccLastCoord d u})
        (bccTranslateSet (bccSeedBox d rStar) x)} := by
    ext ω; simp only [S, mem_bccGPlusStrictAbove_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      exists_prop]
    exact ⟨fun ⟨z, hz, hdvd, hsub⟩ ↦ ⟨z, ⟨hz, hdvd⟩, hsub⟩,
      fun ⟨z, ⟨hz, hdvd⟩, hsub⟩ ↦ ⟨z, hz, hdvd, hsub⟩⟩
  rw [heq]
  exact MeasurableSet.biUnion hS.countable fun z _ ↦ measurableSet_seed_subset_strictTop β _ _ z

theorem measurableSet_bccGMinusStrictAbove {d kHat rStar lStar sStar : ℕ} (hd : 2 ≤ d)
    (β : BackbendSeq) (i : ℕ) (x : BCCVertex d) :
    MeasurableSet (bccGMinusStrictAbove d kHat rStar lStar sStar β i x) := by
  let S : Set (BCCVertex d) := {z ∈ bccBMinus d lStar sStar i | (2 * kHat : ℤ) ∣ bccLastCoord d z}
  have hS : S.Finite := (finite_bccAxisBox hd _ _ _ _ _).subset fun _ hz ↦ hz.1
  have heq : bccGMinusStrictAbove d kHat rStar lStar sStar β i x =
      ⋃ z ∈ S, {ω | bccTranslateSet (bccSeedBox d rStar) z ⊆ bccStrictTopCluster ω β
        (bccRMinus d lStar sStar z ∩ {u | bccLastCoord d x ≤ bccLastCoord d u})
        (bccTranslateSet (bccSeedBox d rStar) x)} := by
    ext ω; simp only [S, mem_bccGMinusStrictAbove_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      exists_prop]
    exact ⟨fun ⟨z, hz, hdvd, hsub⟩ ↦ ⟨z, ⟨hz, hdvd⟩, hsub⟩,
      fun ⟨z, ⟨hz, hdvd⟩, hsub⟩ ↦ ⟨z, hz, hdvd, hsub⟩⟩
  rw [heq]
  exact MeasurableSet.biUnion hS.countable fun z _ ↦ measurableSet_seed_subset_strictTop β _ _ z

theorem isUpperSet_bccGPlusStrictAbove (d kHat rStar lStar sStar : ℕ) (β : BackbendSeq) (i : ℕ)
    (x : BCCVertex d) : IsUpperSet (bccGPlusStrictAbove d kHat rStar lStar sStar β i x) := by
  rintro ω₁ ω₂ hω ⟨z, hz, hdvd, hsub⟩
  exact ⟨z, hz, hdvd, hsub.trans (bccStrictTopCluster_mono hω le_rfl Set.Subset.rfl Set.Subset.rfl)⟩

theorem isUpperSet_bccGMinusStrictAbove (d kHat rStar lStar sStar : ℕ) (β : BackbendSeq) (i : ℕ)
    (x : BCCVertex d) : IsUpperSet (bccGMinusStrictAbove d kHat rStar lStar sStar β i x) := by
  rintro ω₁ ω₂ hω ⟨z, hz, hdvd, hsub⟩
  exact ⟨z, hz, hdvd, hsub.trans (bccStrictTopCluster_mono hω le_rfl Set.Subset.rfl Set.Subset.rfl)⟩

theorem dependsOnEdges_bccGPlusStrictAbove {d kHat rStar lStar sStar : ℕ} (hd : 2 ≤ d)
    (hs : 0 < sStar) (β : BackbendSeq) (i : ℕ) (x : BCCVertex d) :
    DependsOnEdges (bccVertexEdges (bccWedgeBoundBox d lStar sStar i (bccLastCoord d x)))
      (bccGPlusStrictAbove d kHat rStar lStar sStar β i x) := by
  let S : Set (BCCVertex d) := {z ∈ bccBPlus d lStar sStar i | (2 * kHat : ℤ) ∣ bccLastCoord d z}
  have heq : bccGPlusStrictAbove d kHat rStar lStar sStar β i x =
      ⋃ z ∈ S, {ω | bccTranslateSet (bccSeedBox d rStar) z ⊆ bccStrictTopCluster ω β
        (bccRPlus d lStar sStar z ∩ {u | bccLastCoord d x ≤ bccLastCoord d u})
        (bccTranslateSet (bccSeedBox d rStar) x)} := by
    ext ω; simp only [S, mem_bccGPlusStrictAbove_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      exists_prop]
    exact ⟨fun ⟨z, hz, hdvd, hsub⟩ ↦ ⟨z, ⟨hz, hdvd⟩, hsub⟩,
      fun ⟨z, ⟨hz, hdvd⟩, hsub⟩ ↦ ⟨z, hz, hdvd, hsub⟩⟩
  rw [heq]
  refine DependsOnEdges.iUnion fun z ↦ DependsOnEdges.iUnion fun hz ↦ ?_
  exact (dependsOnEdges_seed_subset_strictTop β _ _ z).mono
    (bccVertexEdges_mono (bccRPlus_inter_ge_subset_bccWedgeBoundBox hd hs hz.1 _))

theorem dependsOnEdges_bccGMinusStrictAbove {d kHat rStar lStar sStar : ℕ} (hd : 2 ≤ d)
    (hs : 0 < sStar) (β : BackbendSeq) (i : ℕ) (x : BCCVertex d) :
    DependsOnEdges (bccVertexEdges (bccWedgeBoundBox d lStar sStar i (bccLastCoord d x)))
      (bccGMinusStrictAbove d kHat rStar lStar sStar β i x) := by
  let S : Set (BCCVertex d) := {z ∈ bccBMinus d lStar sStar i | (2 * kHat : ℤ) ∣ bccLastCoord d z}
  have heq : bccGMinusStrictAbove d kHat rStar lStar sStar β i x =
      ⋃ z ∈ S, {ω | bccTranslateSet (bccSeedBox d rStar) z ⊆ bccStrictTopCluster ω β
        (bccRMinus d lStar sStar z ∩ {u | bccLastCoord d x ≤ bccLastCoord d u})
        (bccTranslateSet (bccSeedBox d rStar) x)} := by
    ext ω; simp only [S, mem_bccGMinusStrictAbove_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      exists_prop]
    exact ⟨fun ⟨z, hz, hdvd, hsub⟩ ↦ ⟨z, ⟨hz, hdvd⟩, hsub⟩,
      fun ⟨z, ⟨hz, hdvd⟩, hsub⟩ ↦ ⟨z, hz, hdvd, hsub⟩⟩
  rw [heq]
  refine DependsOnEdges.iUnion fun z ↦ DependsOnEdges.iUnion fun hz ↦ ?_
  exact (dependsOnEdges_seed_subset_strictTop β _ _ z).mono
    (bccVertexEdges_mono (bccRMinus_inter_ge_subset_bccWedgeBoundBox hd hs hz.1 _))

theorem preimage_flipPenult_bccGPlusStrictAbove {d kHat rStar lStar sStar : ℕ} (hd : 2 ≤ d)
    (β : BackbendSeq) (i : ℕ) (x : BCCVertex d) :
    bccBondIsoMap (bccSpatialFlipPenult d) ⁻¹'
        bccGPlusStrictAbove d kHat rStar lStar sStar β i (bccSpatialFlipPenult d x) =
      bccGMinusStrictAbove d kHat rStar lStar sStar β i x := by
  let φ := bccSpatialFlipPenult d
  ext ω
  simp only [Set.mem_preimage, mem_bccGPlusStrictAbove_iff, mem_bccGMinusStrictAbove_iff]
  constructor
  · rintro ⟨z', hz', hz'_dvd, hsub'⟩
    let z := φ z'
    have hz_mem : z ∈ bccBMinus d lStar sStar i :=
      bccSpatialFlipPenult_image_bccBPlus hd lStar sStar i ▸ ⟨z', hz', rfl⟩
    refine ⟨z, hz_mem, by simpa [z, φ] using hz'_dvd, fun w hw ↦ ?_⟩
    have hφw : φ w ∈ bccTranslateSet (bccSeedBox d rStar) z' := by
      have him := bccSpatialFlipPenult_image_bccTranslateSet_bccSeedBox d rStar z
      dsimp only [z, φ] at him
      rw [bccSpatialFlipPenult_involutive d z'] at him
      exact him ▸ ⟨w, hw, rfl⟩
    have hmem := hsub' hφw
    rw [bccStrictTopCluster_bccBondIsoMap φ (bccLastCoord_bccSpatialFlipPenult d),
      Set.mem_image] at hmem
    obtain ⟨u, hu, hu_eq⟩ := hmem
    have him_amb : φ '' (bccRPlus d lStar sStar z' ∩
          {v | bccLastCoord d (φ x) ≤ bccLastCoord d v}) =
        bccRMinus d lStar sStar z ∩ {v | bccLastCoord d x ≤ bccLastCoord d v} := by
      ext v
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, ⟨haR, hax⟩, rfl⟩
        exact ⟨(bccSpatialFlipPenult_image_bccRPlus hd lStar sStar z') ▸ ⟨a, haR, rfl⟩,
          by simpa [φ] using hax⟩
      · rintro ⟨hvR, hvx⟩
        have hv_im : v ∈ φ '' bccRPlus d lStar sStar z' :=
          (bccSpatialFlipPenult_image_bccRPlus hd lStar sStar z').symm ▸ hvR
        obtain ⟨a, haR, rfl⟩ := hv_im
        exact ⟨a, ⟨haR, by simpa [φ] using hvx⟩, rfl⟩
    have him_seed : φ '' bccTranslateSet (bccSeedBox d rStar) (φ x) =
        bccTranslateSet (bccSeedBox d rStar) x := by
      rw [bccSpatialFlipPenult_image_bccTranslateSet_bccSeedBox, bccSpatialFlipPenult_involutive]
    rwa [show u = w by simpa [φ] using congrArg φ hu_eq, him_amb, him_seed] at hu
  · rintro ⟨z, hz, hz_dvd, hsub⟩
    let z' := φ z
    have hz'_im : z ∈ φ '' bccBPlus d lStar sStar i :=
      (bccSpatialFlipPenult_image_bccBPlus hd lStar sStar i).symm ▸ hz
    obtain ⟨z₀, hz₀, hz₀_eq⟩ := hz'_im
    have hz'_mem : z' ∈ bccBPlus d lStar sStar i := by
      have : z' = z₀ := by dsimp [z']; rw [← hz₀_eq, bccSpatialFlipPenult_involutive]
      rwa [this]
    refine ⟨z', hz'_mem, by simpa [z', φ] using hz_dvd, fun w hw ↦ ?_⟩
    have hφw : φ w ∈ bccTranslateSet (bccSeedBox d rStar) z := by
      have him := bccSpatialFlipPenult_image_bccTranslateSet_bccSeedBox d rStar z'
      dsimp only [z', φ] at him
      rw [bccSpatialFlipPenult_involutive d z] at him
      exact him ▸ ⟨w, hw, rfl⟩
    have hmem := hsub hφw
    rw [bccStrictTopCluster_bccBondIsoMap φ (bccLastCoord_bccSpatialFlipPenult d),
      Set.mem_image]
    refine ⟨φ w, ?_, φ.symm_apply_apply w⟩
    have him_amb : φ '' (bccRPlus d lStar sStar z' ∩
          {v | bccLastCoord d (φ x) ≤ bccLastCoord d v}) =
        bccRMinus d lStar sStar z ∩ {v | bccLastCoord d x ≤ bccLastCoord d v} := by
      ext v
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, ⟨haR, hax⟩, rfl⟩
        have hR : φ a ∈ bccRMinus d lStar sStar z := by
          have := bccSpatialFlipPenult_image_bccRPlus hd lStar sStar z'
          dsimp only [z'] at this
          rw [bccSpatialFlipPenult_involutive] at this
          exact this ▸ ⟨a, haR, rfl⟩
        exact ⟨hR, by simpa [φ] using hax⟩
      · rintro ⟨hvR, hvx⟩
        have himR := bccSpatialFlipPenult_image_bccRPlus hd lStar sStar z'
        dsimp only [z'] at himR
        rw [bccSpatialFlipPenult_involutive] at himR
        obtain ⟨a, haR, rfl⟩ := himR.symm ▸ hvR
        exact ⟨a, ⟨haR, by simpa [φ] using hvx⟩, rfl⟩
    have him_seed : φ '' bccTranslateSet (bccSeedBox d rStar) (φ x) =
        bccTranslateSet (bccSeedBox d rStar) x := by
      rw [bccSpatialFlipPenult_image_bccTranslateSet_bccSeedBox, bccSpatialFlipPenult_involutive]
    rwa [him_amb, him_seed]

end WedgeRegionsAndEvents

/-! ### 2. Iterated Wedge Transitions (Lemma A.4 and Case 2 Variant) -/

section LemmaIteration

private lemma two_dvd_of_two_mul_dvd {k n : ℕ} (h : 2 * k ∣ n) : (2 : ℤ) ∣ (n : ℤ) := by
  rcases h with ⟨m, rfl⟩; exact ⟨(k * m : ℕ), by push_cast; ring⟩

private lemma bccAxisBox_strip_subset_bccRPlus {d lStar sStar j : ℕ} (hd : 2 ≤ d)
    {w z y : BCCVertex d} (hw_ht : 2 * (j : ℤ) * sStar ≤ bccLastCoord d w)
    (hz_ht : bccLastCoord d z ≤ 2 * ((j : ℤ) + 2) * sStar)
    (hy : y ∈ bccAxisBox d (2 * lStar) ((j : ℤ) * lStar - 3 * lStar)
      ((j : ℤ) * lStar + 4 * lStar) (bccLastCoord d w) (bccLastCoord d z)) :
    y ∈ bccRPlus d lStar sStar z := by
  have hy_ax := mem_bccAxisBox_iff.mp hy
  have h0 : (0 : ℤ) ≤ 2 * (j : ℤ) * sStar := by positivity
  refine mem_bccRPlus_iff.mpr ⟨hy_ax.1, fun _ ↦ ?_,
    by linarith [hw_ht, hy_ax.2.2.1, h0], hy_ax.2.2.2⟩
  have hpen := hy_ax.2.1 hd
  have hy_lo : 2 * (j : ℤ) * sStar ≤ bccLastCoord d y := hw_ht.trans hy_ax.2.2.1
  have hy_hi : bccLastCoord d y ≤ 2 * (j : ℤ) * sStar + 4 * sStar := by
    have := hy_ax.2.2.2.trans hz_ht; linarith
  have h1 : -5 * (lStar : ℤ) * (2 * (sStar : ℤ)) + (lStar : ℤ) * bccLastCoord d y ≤
      2 * (sStar : ℤ) * y.1 ⟨d - 2, by omega⟩ := by
    have ha : (lStar : ℤ) * bccLastCoord d y ≤ (lStar : ℤ) * (2 * (j : ℤ) * sStar + 4 * sStar) :=
      mul_le_mul_of_nonneg_left hy_hi (Nat.cast_nonneg lStar)
    have hb : 2 * (sStar : ℤ) * ((j : ℤ) * lStar - 3 * lStar) ≤
        2 * (sStar : ℤ) * y.1 ⟨d - 2, by omega⟩ :=
      mul_le_mul_of_nonneg_left hpen.1 (by positivity)
    linarith
  have h2 : 2 * (sStar : ℤ) * y.1 ⟨d - 2, by omega⟩ ≤
      5 * (lStar : ℤ) * (2 * (sStar : ℤ)) + (lStar : ℤ) * bccLastCoord d y := by
    have ha : 2 * (sStar : ℤ) * y.1 ⟨d - 2, by omega⟩ ≤
        2 * (sStar : ℤ) * ((j : ℤ) * lStar + 4 * lStar) :=
      mul_le_mul_of_nonneg_left hpen.2 (by positivity)
    have hb : (lStar : ℤ) * (2 * (j : ℤ) * sStar) ≤ (lStar : ℤ) * bccLastCoord d y :=
      mul_le_mul_of_nonneg_left hy_lo (Nat.cast_nonneg lStar)
    have hc : (0 : ℤ) ≤ 2 * (lStar : ℤ) * (sStar : ℤ) := by positivity
    linarith
  exact ⟨h1, h2⟩

private lemma bccAxisBox_strip_mem_biUnion_range {d lStar sStar j i : ℕ} (hji : j < i)
    {w z y : BCCVertex d} (hw_ht : 2 * (j : ℤ) * sStar ≤ bccLastCoord d w)
    (hz_ht : bccLastCoord d z ≤ 2 * ((j : ℤ) + 2) * sStar)
    (hy : y ∈ bccAxisBox d (2 * lStar) ((j : ℤ) * lStar - 3 * lStar)
      ((j : ℤ) * lStar + 4 * lStar) (bccLastCoord d w) (bccLastCoord d z)) :
    y ∈ ⋃ k ∈ Finset.range i, bccAxisBox d (2 * lStar) ((k : ℤ) * lStar - 3 * lStar)
      ((k : ℤ) * lStar + 4 * lStar) (2 * (k : ℤ) * sStar) (2 * (k : ℤ) * sStar + 4 * sStar) := by
  refine Set.mem_biUnion (Finset.mem_range.mpr hji) ?_
  exact bccAxisBox_mono le_rfl le_rfl le_rfl hw_ht (by linarith) hy

private lemma shift_transition_step_strictTop_lt {d kHat rStar lStar sStar : ℕ}
    (hd : 2 ≤ d) (hk : 0 < kHat) (hs : 0 < sStar) {β : BackbendSeq} (hcyc : IsKCyclic kHat β)
    (hl_dvd : (2 * kHat) ∣ lStar) (hs_dvd : (2 * kHat) ∣ sStar)
    {q : unitInterval} {epsStar : ℝ} (heps0 : 0 < epsStar) (heps1 : epsStar < 1)
    (hcoupling : ∀ x ∈ bccAxisBox d lStar 0 0 0 0, 1 - epsStar < ((bccGraph d).bondMeasure q).real
      {ω | ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar) sStar (2 * sStar),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β
            (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar) 0 (bccLastCoord d z))
            (bccTranslateSet (bccSeedBox d rStar) x)})
    (j : ℕ) {w : BCCVertex d} (hw : w ∈ bccBPlus d lStar sStar j)
    (hw_dvd : (2 * kHat : ℤ) ∣ bccLastCoord d w) :
    (1 - epsStar) ^ 2 < ((bccGraph d).bondMeasure q).real
      {ω | ∃ z ∈ bccBPlus d lStar sStar (j + 1), (2 * kHat : ℤ) ∣ bccLastCoord d z ∧
        bccLastCoord d w < bccLastCoord d z ∧
        bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β
            (bccAxisBox d (2 * lStar) ((j : ℤ) * lStar - 3 * lStar)
              ((j : ℤ) * lStar + 4 * lStar) (bccLastCoord d w) (bccLastCoord d z))
            (bccTranslateSet (bccSeedBox d rStar) w)} := by
  have hl2 : (2 : ℤ) ∣ (lStar : ℤ) := two_dvd_of_two_mul_dvd hl_dvd
  have hs_dvd_int : (2 * kHat : ℤ) ∣ (sStar : ℤ) := by exact_mod_cast hs_dvd
  let vj : BCCVertex d :=
    ⟨fun i ↦ if i.1 < d - 2 then 0 else if i.1 < d - 1 then (j : ℤ) * lStar
      else 2 * (j : ℤ) * sStar,
      mem_bccSubgroup.mpr fun a b ↦ by
        have hev (c : Fin d) :
            (2 : ℤ) ∣ if c.1 < d - 2 then 0 else if c.1 < d - 1 then (j : ℤ) * lStar
              else 2 * (j : ℤ) * sStar := by
          split_ifs
          · exact dvd_zero 2
          · exact dvd_mul_of_dvd_right hl2 _
          · exact ⟨(j : ℤ) * sStar, by ring⟩
        have h1 := hev a; have h2 := hev b; omega⟩
  have hvj_sp : ∀ i : Fin d, i.1 < d - 2 → vj.1 i = 0 := fun i hi ↦ by simp [vj, hi]
  have hvj_pen : vj.1 ⟨d - 2, by omega⟩ = (j : ℤ) * lStar := by
    simp [vj, show d - 2 < d - 1 by omega]
  have hvj_ht : bccLastCoord d vj = 2 * (j : ℤ) * sStar := by
    rw [bccLastCoord_of_pos (by omega)]
    simp [vj, show ¬(d - 1 < d - 2) by omega]
  have hw_ax := mem_bccAxisBox_iff.mp (mem_bccBPlus_iff.mp hw)
  have hw_pen := hw_ax.2.1 hd
  let w0 : BCCVertex d := w - vj
  have hw0 : w0 ∈ bccAxisBox d lStar (-2 * lStar) (2 * lStar) 0 (2 * sStar) := by
    refine mem_bccAxisBox_iff.mpr ⟨fun i hi ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩
    · simpa [w0, hvj_sp i hi] using hw_ax.1 i hi
    · rw [BCCVertex.sub_val_apply, hvj_pen]; constructor <;> linarith
    · rw [map_sub, hvj_ht]; linarith [hw_ax.2.2.1]
    · rw [map_sub, hvj_ht]; linarith [hw_ax.2.2.2]
  have hw0_dvd : (2 * kHat : ℤ) ∣ bccLastCoord d w0 := by
    rw [map_sub, hvj_ht]
    exact dvd_sub hw_dvd (dvd_mul_of_dvd_right hs_dvd_int _)
  have hstep := transition_of_coupling_strictTop_lt hd hk hs hcyc heps0 heps1 hcoupling hw0 hw0_dvd
  let A0 : Set (BCCBondConfig d) :=
    {ω | ∃ z0 ∈ bccAxisBox d lStar (-lStar) (3 * lStar)
        (max (2 * sStar) (bccLastCoord d w0 + 1)) (4 * sStar),
      (2 * kHat : ℤ) ∣ bccLastCoord d z0 ∧ bccTranslateSet (bccSeedBox d rStar) z0 ⊆
        bccStrictTopCluster ω β (bccAxisBox d (2 * lStar) (-3 * lStar) (4 * lStar)
          (bccLastCoord d w0) (bccLastCoord d z0)) (bccTranslateSet (bccSeedBox d rStar) w0)}
  have hA0_meas : MeasurableSet A0 := measurableSet_exists_strictTop hd β _ _ _ _ _ _ _ _ _ _
  have hpre : bccBondShift vj ⁻¹' A0 ⊆
      {ω | ∃ z ∈ bccBPlus d lStar sStar (j + 1), (2 * kHat : ℤ) ∣ bccLastCoord d z ∧
        bccLastCoord d w < bccLastCoord d z ∧
        bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β
            (bccAxisBox d (2 * lStar) ((j : ℤ) * lStar - 3 * lStar)
              ((j : ℤ) * lStar + 4 * lStar) (bccLastCoord d w) (bccLastCoord d z))
            (bccTranslateSet (bccSeedBox d rStar) w)} := by
    rintro ω ⟨z0, hz0, hz0_dvd, hsub0⟩
    have hz0_ax := mem_bccAxisBox_iff.mp hz0
    have hz0_pen := hz0_ax.2.1 hd
    let z := z0 + vj
    have hz_mem : z ∈ bccBPlus d lStar sStar (j + 1) := by
      refine mem_bccBPlus_iff.mpr (mem_bccAxisBox_iff.mpr ⟨fun i hi ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩)
      · simpa [z, hvj_sp i hi] using hz0_ax.1 i hi
      · rw [BCCVertex.add_val_apply, hvj_pen]; push_cast; constructor <;> linarith
      · have hlo : 2 * (sStar : ℤ) ≤ bccLastCoord d z0 := (le_max_left _ _).trans hz0_ax.2.2.1
        rw [map_add, hvj_ht]; push_cast; linarith
      · rw [map_add, hvj_ht]; push_cast; linarith [hz0_ax.2.2.2]
    have hwz : bccLastCoord d w < bccLastCoord d z := by
      have h1 : bccLastCoord d w0 + 1 ≤ bccLastCoord d z0 := (le_max_right _ _).trans hz0_ax.2.2.1
      rw [map_sub] at h1
      rw [map_add]
      linarith
    have hz_dvd : (2 * kHat : ℤ) ∣ bccLastCoord d z := by
      rw [map_add, hvj_ht]
      exact dvd_add hz0_dvd (dvd_mul_of_dvd_right hs_dvd_int _)
    refine ⟨z, hz_mem, hz_dvd, hwz, fun u hu ↦ ?_⟩
    have hu0 : u - vj ∈ bccTranslateSet (bccSeedBox d rStar) z0 := by
      rw [mem_bccTranslateSet_iff] at hu ⊢
      rwa [show u - vj - z0 = u - (z0 + vj) by abel]
    have hD0 : ∀ y ∈ bccTranslateSet (bccSeedBox d rStar) w0, 0 ≤ bccLastCoord d y :=
      fun y hy ↦ by
        rw [mem_bccTranslateSet_iff, mem_bccSeedBox_iff, map_sub] at hy
        have := (mem_bccAxisBox_iff.mp hw0).2.2.1
        omega
    have hvj_ge0 : 0 ≤ bccLastCoord d vj := by rw [hvj_ht]; positivity
    have hvj_kHat : (kHat : ℤ) ∣ bccLastCoord d vj := by
      rw [hvj_ht]
      exact dvd_trans ⟨2, by ring⟩ (dvd_mul_of_dvd_right hs_dvd_int _)
    have hmem := hsub0 hu0
    rw [bccStrictTopCluster_bccBondShift_of_isKCyclic hcyc ω _ _ hD0 hvj_ge0 hvj_kHat,
      Set.mem_image] at hmem
    obtain ⟨u', hu', hu'_eq⟩ := hmem
    have him_seed : bccTranslateSet (bccTranslateSet (bccSeedBox d rStar) w0) vj =
        bccTranslateSet (bccSeedBox d rStar) w := by
      ext t; simp only [mem_bccTranslateSet_iff, w0]; rw [show t - vj - (w - vj) = t - w by abel]
    have him_box : bccTranslateSet (bccAxisBox d (2 * lStar) (-3 * lStar) (4 * lStar)
        (bccLastCoord d w0) (bccLastCoord d z0)) vj =
        bccAxisBox d (2 * lStar) ((j : ℤ) * lStar - 3 * lStar) ((j : ℤ) * lStar + 4 * lStar)
          (bccLastCoord d w) (bccLastCoord d z) := by
      rw [bccTranslateSet_bccAxisBox_eq hd _ _ _ _ _ vj hvj_sp, hvj_pen]
      congr 1
      · ring
      · ring
      · simp [w0, map_sub]
      · simp [z, map_add]
    rwa [sub_left_injective hu'_eq, him_seed, him_box] at hu'
  have heq_meas : ((bccGraph d).bondMeasure q).real (bccBondShift vj ⁻¹' A0) =
      ((bccGraph d).bondMeasure q).real A0 := by
    rw [← map_measureReal_apply (measurable_bccBondShift vj) hA0_meas,
      map_bccBondShift_bondMeasure]
  exact hstep.trans_le (heq_meas ▸ measureReal_mono hpre (measure_ne_top _ _))

/-- Strip-based Appendix A.4 strict-top reachability:
for $i \ge 1$ and $x \in B_0^+$ with $2 \hat{k} \mid x_d$, reaching some $D^* + z$ ($z \in B_i^+$,
$2 \hat{k} \mid z_d$) inside $\mathcal{S}^+(z) \cap \{u \mid u_d \ge x_d\}$ holds with probability
$> (1 - \epsilon^*)^{2 i}$. -/
theorem prob_bccSPlus_strictAbove_gt_of_coupling {d kHat rStar lStar sStar : ℕ}
    (hd : 2 ≤ d) (hk : 0 < kHat) (hs : 0 < sStar) {β : BackbendSeq} (hcyc : IsKCyclic kHat β)
    (hl_dvd : (2 * kHat) ∣ lStar) (hs_dvd : (2 * kHat) ∣ sStar)
    {q : unitInterval} {epsStar : ℝ} (heps0 : 0 < epsStar) (heps1 : epsStar < 1)
    (hcoupling : ∀ x ∈ bccAxisBox d lStar 0 0 0 0, 1 - epsStar < ((bccGraph d).bondMeasure q).real
      {ω | ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar) sStar (2 * sStar),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β
            (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar) 0 (bccLastCoord d z))
            (bccTranslateSet (bccSeedBox d rStar) x)})
    (i : ℕ) (hi : 1 ≤ i) {x : BCCVertex d} (hx : x ∈ bccBPlus d lStar sStar 0)
    (hx_dvd : (2 * kHat : ℤ) ∣ bccLastCoord d x) :
    (1 - epsStar) ^ (2 * i) < ((bccGraph d).bondMeasure q).real
      {ω | ∃ z ∈ bccBPlus d lStar sStar i, (2 * kHat : ℤ) ∣ bccLastCoord d z ∧
        bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β
            (bccSPlus d lStar sStar i z ∩ {u | bccLastCoord d x ≤ bccLastCoord d u})
            (bccTranslateSet (bccSeedBox d rStar) x)} := by
  classical
  let μ := (bccGraph d).bondMeasure q
  induction i with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst hj0
      have h0 := shift_transition_step_strictTop_lt hd hk hs hcyc hl_dvd hs_dvd heps0 heps1
        hcoupling 0 hx hx_dvd
      refine h0.trans_le (measureReal_mono (fun ω ⟨z, hz, hz_dvd, _, hsub⟩ ↦ ?_)
        (measure_ne_top _ _))
      have hz_ax := mem_bccAxisBox_iff.mp (mem_bccBPlus_iff.mp hz)
      have hsub_amb : bccAxisBox d (2 * lStar) ((0 : ℕ) * (lStar : ℤ) - 3 * lStar)
          ((0 : ℕ) * (lStar : ℤ) + 4 * lStar) (bccLastCoord d x) (bccLastCoord d z) ⊆
          bccSPlus d lStar sStar 1 z ∩ {u | bccLastCoord d x ≤ bccLastCoord d u} := by
        intro u hu
        have hx0 : 2 * ((0 : ℕ) : ℤ) * sStar ≤ bccLastCoord d x := by
          simpa using (mem_bccAxisBox_iff.mp (mem_bccBPlus_iff.mp hx)).2.2.1
        have hz_le : bccLastCoord d z ≤ 2 * ((0 : ℤ) + 2) * sStar := by
          simpa using hz_ax.2.2.2
        refine ⟨⟨bccAxisBox_strip_mem_biUnion_range Nat.zero_lt_one hx0 hz_le hu,
          bccAxisBox_strip_subset_bccRPlus hd hx0 hz_le hu⟩, (mem_bccAxisBox_iff.mp hu).2.2.1⟩
      exact ⟨z, hz, hz_dvd, hsub.trans (bccStrictTopCluster_mono le_rfl le_rfl hsub_amb
        Set.Subset.rfl)⟩
    · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      have ih_j := ih hj1
      let C : Finset (BCCVertex d) := (bccAxisFinBox d lStar (((j : ℤ) - 2) * lStar)
        (((j : ℤ) + 2) * lStar) (2 * (j : ℤ) * sStar) (2 * ((j : ℤ) + 1) * sStar)).filter
        fun w ↦ (2 * kHat : ℤ) ∣ bccLastCoord d w
      have hmemC (w : BCCVertex d) :
          w ∈ C ↔ w ∈ bccBPlus d lStar sStar j ∧ (2 * kHat : ℤ) ∣ bccLastCoord d w := by
        rw [Finset.mem_filter, ← Finset.mem_coe, coe_bccAxisFinBox hd]; rfl
      let P : BCCVertex d → Set (BCCBondConfig d) := fun w ↦
        {ω | bccTranslateSet (bccSeedBox d rStar) w ⊆
          bccStrictTopCluster ω β
            (bccSPlus d lStar sStar j w ∩ {u | bccLastCoord d x ≤ bccLastCoord d u})
            (bccTranslateSet (bccSeedBox d rStar) x)}
      let Q : BCCVertex d → Set (BCCBondConfig d) := fun w ↦
        {ω | ∃ z ∈ bccBPlus d lStar sStar (j + 1), (2 * kHat : ℤ) ∣ bccLastCoord d z ∧
          bccLastCoord d w < bccLastCoord d z ∧
          bccTranslateSet (bccSeedBox d rStar) z ⊆
            bccStrictTopCluster ω β
              (bccAxisBox d (2 * lStar) ((j : ℤ) * lStar - 3 * lStar)
                ((j : ℤ) * lStar + 4 * lStar) (bccLastCoord d w) (bccLastCoord d z))
              (bccTranslateSet (bccSeedBox d rStar) w)}
      let Target : Set (BCCBondConfig d) :=
        {ω | ∃ z ∈ bccBPlus d lStar sStar (j + 1), (2 * kHat : ℤ) ∣ bccLastCoord d z ∧
          bccTranslateSet (bccSeedBox d rStar) z ⊆
            bccStrictTopCluster ω β
              (bccSPlus d lStar sStar (j + 1) z ∩ {u | bccLastCoord d x ≤ bccLastCoord d u})
              (bccTranslateSet (bccSeedBox d rStar) x)}
      have hTarget_meas : MeasurableSet Target := by
        let S : Set (BCCVertex d) :=
          {z ∈ bccBPlus d lStar sStar (j + 1) | (2 * kHat : ℤ) ∣ bccLastCoord d z}
        have hS : S.Finite := (finite_bccBPlus hd lStar sStar (j + 1)).subset fun _ hz ↦ hz.1
        rw [show Target = ⋃ z ∈ S, {ω | bccTranslateSet (bccSeedBox d rStar) z ⊆
            bccStrictTopCluster ω β
              (bccSPlus d lStar sStar (j + 1) z ∩ {u | bccLastCoord d x ≤ bccLastCoord d u})
              (bccTranslateSet (bccSeedBox d rStar) x)} from by
          ext ω; simp only [Target, S, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
          exact ⟨fun ⟨z, hz, hdvd, hsub⟩ ↦ ⟨z, ⟨hz, hdvd⟩, hsub⟩,
            fun ⟨z, ⟨hz, hdvd⟩, hsub⟩ ↦ ⟨z, hz, hdvd, hsub⟩⟩]
        exact MeasurableSet.biUnion hS.countable fun z _ ↦
          measurableSet_seed_subset_strictTop β _ _ z
      have hQ_meas : ∀ w ∈ C, MeasurableSet (Q w) := fun w _ ↦ by
        let S : Set (BCCVertex d) := {z ∈ bccBPlus d lStar sStar (j + 1) |
          (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccLastCoord d w < bccLastCoord d z}
        have hS : S.Finite := (finite_bccBPlus hd lStar sStar (j + 1)).subset fun _ hz ↦ hz.1
        rw [show Q w = ⋃ z ∈ S, {ω | bccTranslateSet (bccSeedBox d rStar) z ⊆
            bccStrictTopCluster ω β
              (bccAxisBox d (2 * lStar) ((j : ℤ) * lStar - 3 * lStar)
                ((j : ℤ) * lStar + 4 * lStar) (bccLastCoord d w) (bccLastCoord d z))
              (bccTranslateSet (bccSeedBox d rStar) w)} from by
          ext ω; simp only [Q, S, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
          exact ⟨fun ⟨z, hz, hdvd, hwz, hsub⟩ ↦ ⟨z, ⟨hz, hdvd, hwz⟩, hsub⟩,
            fun ⟨z, ⟨hz, hdvd, hwz⟩, hsub⟩ ↦ ⟨z, hz, hdvd, hwz, hsub⟩⟩]
        exact MeasurableSet.biUnion hS.countable fun z _ ↦
          measurableSet_seed_subset_strictTop β _ _ z
      have hQ_dep : ∀ w ∈ C,
          DependsOnEdges (bccVertexEdges {u | bccLastCoord d w ≤ bccLastCoord d u}) (Q w) :=
        fun w _ ↦ by
          let S : Set (BCCVertex d) := {z ∈ bccBPlus d lStar sStar (j + 1) |
            (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccLastCoord d w < bccLastCoord d z}
          rw [show Q w = ⋃ z ∈ S, {ω | bccTranslateSet (bccSeedBox d rStar) z ⊆
              bccStrictTopCluster ω β
                (bccAxisBox d (2 * lStar) ((j : ℤ) * lStar - 3 * lStar)
                  ((j : ℤ) * lStar + 4 * lStar) (bccLastCoord d w) (bccLastCoord d z))
                (bccTranslateSet (bccSeedBox d rStar) w)} from by
            ext ω; simp only [Q, S, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
            exact ⟨fun ⟨z, hz, hdvd, hwz, hsub⟩ ↦ ⟨z, ⟨hz, hdvd, hwz⟩, hsub⟩,
              fun ⟨z, ⟨hz, hdvd, hwz⟩, hsub⟩ ↦ ⟨z, hz, hdvd, hwz, hsub⟩⟩]
          refine DependsOnEdges.iUnion fun z ↦ DependsOnEdges.iUnion fun _ ↦ ?_
          exact (dependsOnEdges_seed_subset_strictTop β _ _ z).mono
            (bccVertexEdges_mono fun u hu ↦ (mem_bccAxisBox_iff.mp hu).2.2.1)
      have hP_dep : ∀ w ∈ C,
          DependsOnEdges (bccVertexEdges {u | bccLastCoord d u ≤ bccLastCoord d w}) (P w) :=
        fun w _ ↦ (dependsOnEdges_seed_subset_strictTop β _ _ w).mono
          (bccVertexEdges_mono (show bccSPlus d lStar sStar j w ∩
              {u | bccLastCoord d x ≤ bccLastCoord d u} ⊆ {u | bccLastCoord d u ≤ bccLastCoord d w}
            from fun _ hu ↦ hu.1.2.2.2.2))
      have hU_eq : (⋃ w ∈ C, P w) =
          {ω | ∃ z ∈ bccBPlus d lStar sStar j, (2 * kHat : ℤ) ∣ bccLastCoord d z ∧
            bccTranslateSet (bccSeedBox d rStar) z ⊆
              bccStrictTopCluster ω β
                (bccSPlus d lStar sStar j z ∩ {u | bccLastCoord d x ≤ bccLastCoord d u})
                (bccTranslateSet (bccSeedBox d rStar) x)} := by
        ext ω; simp only [P, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, hmemC]
        exact ⟨fun ⟨w, hw, hP⟩ ↦ ⟨w, hw.1, hw.2, hP⟩, fun ⟨w, hw, hdvd, hP⟩ ↦ ⟨w, ⟨hw, hdvd⟩, hP⟩⟩
      have hpos : 0 < μ.real (⋃ w ∈ C, P w) := by
        rw [hU_eq]
        exact lt_of_le_of_lt (pow_nonneg (by linarith) _) ih_j
      have hpart := measureReal_gt_of_firstHeightPartition (P := P) (Q := Q) (Target := Target)
        (by omega : 1 ≤ d) C hTarget_meas
        (fun w _ ↦ measurableSet_seed_subset_strictTop β _ _ w)
        hP_dep hQ_meas hQ_dep
        (fun w hw ↦ by
          rw [hmemC] at hw
          exact shift_transition_step_strictTop_lt hd hk hs hcyc hl_dvd hs_dvd heps0 heps1
            hcoupling j hw.1 hw.2)
        (fun w hw ω ⟨hP, z, hz, hz_dvd, hwz, hQ⟩ ↦ by
          rw [hmemC] at hw
          have hw_ax := mem_bccAxisBox_iff.mp (mem_bccBPlus_iff.mp hw.1)
          have hz_ax := mem_bccAxisBox_iff.mp (mem_bccBPlus_iff.mp hz)
          have hx_hi : bccLastCoord d x ≤ 2 * (sStar : ℤ) :=
            (mem_bccAxisBox_iff.mp (mem_bccBPlus_iff.mp hx)).2.2.2
          have hx_le_w : bccLastCoord d x ≤ bccLastCoord d w := by
            have : 2 * (sStar : ℤ) ≤ 2 * (j : ℤ) * sStar := by
              nlinarith [show (1 : ℤ) ≤ j from by omega]
            linarith [hw_ax.2.2.1]
          have hD₁ : ∀ y ∈ bccTranslateSet (bccSeedBox d rStar) w,
              bccLastCoord d y = bccLastCoord d w := fun y hy ↦ by
            rw [mem_bccTranslateSet_iff, mem_bccSeedBox_iff, map_sub] at hy; omega
          have hV₂ : ∀ u ∈ bccAxisBox d (2 * lStar) ((j : ℤ) * lStar - 3 * lStar)
              ((j : ℤ) * lStar + 4 * lStar) (bccLastCoord d w) (bccLastCoord d z),
              bccLastCoord d w ≤ bccLastCoord d u := fun u hu ↦ (mem_bccAxisBox_iff.mp hu).2.2.1
          have hD₂ : ∀ u ∈ bccTranslateSet (bccSeedBox d rStar) z,
              bccLastCoord d w < bccLastCoord d u := fun u hu ↦ by
            rw [mem_bccTranslateSet_iff, mem_bccSeedBox_iff, map_sub] at hu; omega
          have htrans := bccStrictTopCluster_trans hP hD₁ hQ hV₂ hD₂
          have hz_ht : bccLastCoord d z ≤ 2 * ((j : ℤ) + 2) * sStar := by
            push_cast at hz_ax; linarith [hz_ax.2.2.2]
          have hV_sub : (bccSPlus d lStar sStar j w ∩ {u | bccLastCoord d x ≤ bccLastCoord d u}) ∪
              bccAxisBox d (2 * lStar) ((j : ℤ) * lStar - 3 * lStar)
                ((j : ℤ) * lStar + 4 * lStar) (bccLastCoord d w) (bccLastCoord d z) ⊆
              bccSPlus d lStar sStar (j + 1) z ∩ {u | bccLastCoord d x ≤ bccLastCoord d u} := by
            refine Set.union_subset
              (Set.inter_subset_inter_left _ (bccSPlus_mono (Nat.le_succ j) hwz.le)) ?_
            intro u hu
            exact ⟨⟨bccAxisBox_strip_mem_biUnion_range (Nat.lt_succ_self j) hw_ax.2.2.1
                hz_ht hu, bccAxisBox_strip_subset_bccRPlus hd hw_ax.2.2.1 hz_ht hu⟩,
              hx_le_w.trans (mem_bccAxisBox_iff.mp hu).2.2.1⟩
          exact ⟨z, hz, hz_dvd, htrans.trans (bccStrictTopCluster_mono le_rfl le_rfl hV_sub
            Set.Subset.rfl)⟩)
        hpos
      rw [hU_eq] at hpart
      have hpow_eq :
          (1 - epsStar) ^ (2 * (j + 1)) = (1 - epsStar) ^ 2 * (1 - epsStar) ^ (2 * j) := by
        rw [mul_add, mul_one, pow_add]; ring
      have hsq_pos : 0 < (1 - epsStar) ^ 2 := sq_pos_of_pos (by linarith)
      rw [hpow_eq]
      exact (mul_lt_mul_of_pos_left ih_j hsq_pos).trans hpart

/-- Parametrized positive strict-top wedge iteration (`G_i^+(x)` strict-above form). -/
theorem prob_bccGPlusStrictAbove_gt_of_coupling {d kHat rStar lStar sStar : ℕ}
    (hd : 2 ≤ d) (hk : 0 < kHat) (hs : 0 < sStar) {β : BackbendSeq} (hcyc : IsKCyclic kHat β)
    (hl_dvd : (2 * kHat) ∣ lStar) (hs_dvd : (2 * kHat) ∣ sStar)
    {q : unitInterval} {epsStar : ℝ} (heps0 : 0 < epsStar) (heps1 : epsStar < 1)
    (hcoupling : ∀ x ∈ bccAxisBox d lStar 0 0 0 0, 1 - epsStar < ((bccGraph d).bondMeasure q).real
      {ω | ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar) sStar (2 * sStar),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β
            (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar) 0 (bccLastCoord d z))
            (bccTranslateSet (bccSeedBox d rStar) x)})
    (i : ℕ) (hi : 1 ≤ i) {x : BCCVertex d} (hx : x ∈ bccBPlus d lStar sStar 0)
    (hx_dvd : (2 * kHat : ℤ) ∣ bccLastCoord d x) :
    (1 - epsStar) ^ (2 * i) < ((bccGraph d).bondMeasure q).real
      (bccGPlusStrictAbove d kHat rStar lStar sStar β i x) :=
  (prob_bccSPlus_strictAbove_gt_of_coupling hd hk hs hcyc hl_dvd hs_dvd heps0 heps1 hcoupling
    i hi hx hx_dvd).trans_le (measureReal_mono (fun _ ⟨z, hz, hdvd, hsub⟩ ↦
      ⟨z, hz, hdvd, hsub.trans (bccStrictTopCluster_mono le_rfl le_rfl
        (Set.inter_subset_inter_left _ (bccSPlus_subset_bccRPlus d lStar sStar i z))
        Set.Subset.rfl)⟩)
      (measure_ne_top _ _))

/-- Parametrized negative strict-top wedge iteration (`G_i^-(x)` strict-above form), obtained via
the penultimate coordinate flip `bccSpatialFlipPenult`. -/
theorem prob_bccGMinusStrictAbove_gt_of_coupling {d kHat rStar lStar sStar : ℕ}
    (hd : 2 ≤ d) (hk : 0 < kHat) (hs : 0 < sStar) {β : BackbendSeq} (hcyc : IsKCyclic kHat β)
    (hl_dvd : (2 * kHat) ∣ lStar) (hs_dvd : (2 * kHat) ∣ sStar)
    {q : unitInterval} {epsStar : ℝ} (heps0 : 0 < epsStar) (heps1 : epsStar < 1)
    (hcoupling : ∀ x ∈ bccAxisBox d lStar 0 0 0 0, 1 - epsStar < ((bccGraph d).bondMeasure q).real
      {ω | ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar) sStar (2 * sStar),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β
            (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar) 0 (bccLastCoord d z))
            (bccTranslateSet (bccSeedBox d rStar) x)})
    (i : ℕ) (hi : 1 ≤ i) {x : BCCVertex d} (hx : x ∈ bccBPlus d lStar sStar 0)
    (hx_dvd : (2 * kHat : ℤ) ∣ bccLastCoord d x) :
    (1 - epsStar) ^ (2 * i) < ((bccGraph d).bondMeasure q).real
      (bccGMinusStrictAbove d kHat rStar lStar sStar β i x) := by
  let φ := bccSpatialFlipPenult d
  have hφx : φ x ∈ bccBPlus d lStar sStar 0 :=
    bccSpatialFlipPenult_image_bccBPlus_zero hd lStar sStar ▸ ⟨x, hx, rfl⟩
  have hplus := prob_bccGPlusStrictAbove_gt_of_coupling hd hk hs hcyc hl_dvd hs_dvd heps0 heps1
    hcoupling i hi hφx (by simpa [φ] using hx_dvd)
  have hmeas := measurableSet_bccGPlusStrictAbove (kHat := kHat) (rStar := rStar)
    (lStar := lStar) (sStar := sStar) hd β i (φ x)
  rwa [← preimage_flipPenult_bccGPlusStrictAbove hd β i x,
    ← map_measureReal_apply (measurable_bccBondIsoMap φ) hmeas, map_bccBondIsoMap_bondMeasure]

/-- Parametrized positive wedge iteration (`G_i^+(x)` cluster form). -/
theorem prob_bccGPlus_gt_of_coupling {d kHat rStar lStar sStar : ℕ}
    (hd : 2 ≤ d) (hk : 0 < kHat) (hs : 0 < sStar) {β : BackbendSeq} (hcyc : IsKCyclic kHat β)
    (hl_dvd : (2 * kHat) ∣ lStar) (hs_dvd : (2 * kHat) ∣ sStar)
    {q : unitInterval} {epsStar : ℝ} (heps0 : 0 < epsStar) (heps1 : epsStar < 1)
    (hcoupling : ∀ x ∈ bccAxisBox d lStar 0 0 0 0, 1 - epsStar < ((bccGraph d).bondMeasure q).real
      {ω | ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar) sStar (2 * sStar),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β
            (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar) 0 (bccLastCoord d z))
            (bccTranslateSet (bccSeedBox d rStar) x)})
    (i : ℕ) (hi : 1 ≤ i) {x : BCCVertex d} (hx : x ∈ bccBPlus d lStar sStar 0)
    (hx_dvd : (2 * kHat : ℤ) ∣ bccLastCoord d x) :
    (1 - epsStar) ^ (2 * i) < ((bccGraph d).bondMeasure q).real
      (bccGPlus d kHat rStar lStar sStar β i x) :=
  (prob_bccGPlusStrictAbove_gt_of_coupling hd hk hs hcyc hl_dvd hs_dvd heps0 heps1 hcoupling
    i hi hx hx_dvd).trans_le (measureReal_mono
      (bccGPlusStrictAbove_subset_bccGPlus d kHat rStar lStar sStar β i x) (measure_ne_top _ _))

/-- Parametrized negative wedge iteration (`G_i^-(x)` cluster form). -/
theorem prob_bccGMinus_gt_of_coupling {d kHat rStar lStar sStar : ℕ}
    (hd : 2 ≤ d) (hk : 0 < kHat) (hs : 0 < sStar) {β : BackbendSeq} (hcyc : IsKCyclic kHat β)
    (hl_dvd : (2 * kHat) ∣ lStar) (hs_dvd : (2 * kHat) ∣ sStar)
    {q : unitInterval} {epsStar : ℝ} (heps0 : 0 < epsStar) (heps1 : epsStar < 1)
    (hcoupling : ∀ x ∈ bccAxisBox d lStar 0 0 0 0, 1 - epsStar < ((bccGraph d).bondMeasure q).real
      {ω | ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar) sStar (2 * sStar),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β
            (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar) 0 (bccLastCoord d z))
            (bccTranslateSet (bccSeedBox d rStar) x)})
    (i : ℕ) (hi : 1 ≤ i) {x : BCCVertex d} (hx : x ∈ bccBPlus d lStar sStar 0)
    (hx_dvd : (2 * kHat : ℤ) ∣ bccLastCoord d x) :
    (1 - epsStar) ^ (2 * i) < ((bccGraph d).bondMeasure q).real
      (bccGMinus d kHat rStar lStar sStar β i x) :=
  (prob_bccGMinusStrictAbove_gt_of_coupling hd hk hs hcyc hl_dvd hs_dvd heps0 heps1 hcoupling
    i hi hx hx_dvd).trans_le (measureReal_mono
      (bccGMinusStrictAbove_subset_bccGMinus d kHat rStar lStar sStar β i x) (measure_ne_top _ _))

/-- **Lemma A.4**: in Case 1, there exists $0 < \delta < p$
(coming from `exists_delta_coupling_case1_strictTop`) such that for all $i \ge 1$ and all
$x \in B([-l^*, l^*]^{d-2} \times [-2l^*, 2l^*] \times [0, 2s^*])$ with $2\hat{k} \mid x_d$,
$\mathbb{P}_{p - \delta}(G_i^+(x)) > (1 - \epsilon^*)^{2i}$ and
$\mathbb{P}_{p - \delta}(G_i^-(x)) > (1 - \epsilon^*)^{2i}$ (together with the strict-above forms).
-/
theorem lemma_iteration_case1 {d kHat rStar mStar nStar lStar tStar sStar : ℕ}
    (hd : 2 ≤ d) (hk : 0 < kHat) {β : BackbendSeq} (hcyc : IsKCyclic kHat β) (hr : 0 < rStar)
    (hr_dvd : (2 * kHat) ∣ rStar) (hr_max : kCyclicMax kHat β ≤ 2 * rStar) {p : unitInterval}
    (hp : 0 < (p : ℝ)) {epsStar : ℝ} (heps0 : 0 < epsStar) (heps1 : epsStar < 1)
    (hm_alpha : (1 - case1Alpha d kHat rStar p) ^ mStar < epsStar / 5)
    (hn : mStar * (8 * rStar + 8 * kHat + 1) ^ d ≤ nStar) (hl : rStar ≤ lStar)
    (hl_dvd : (2 * kHat) ∣ lStar) (ht : 0 < tStar) (hs_eq : sStar = tStar + 2 * rStar + 2 * kHat)
    (ht_dvd : (2 * kHat) ∣ tStar)
    (h_top : ∀ u : Fin (d - 1) → Bool, 1 - epsStar / 5 < ((bccGraph d).bondMeasure p).real
      {ω | nStar ≤ (bccBackbendCluster ω β (bccCylBox d lStar tStar)
        (bccSeedBox d rStar) ∩ bccTopOrthant u lStar tStar).ncard})
    (h_side : ∀ v : Fin (d - 2) → Bool, 1 - epsStar / 5 < ((bccGraph d).bondMeasure p).real
      {ω | nStar ≤ (bccBackbendCluster ω β (bccCylBox d lStar tStar)
        (bccSeedBox d rStar) ∩ bccPosSideOrthant v lStar tStar).ncard}) :
    ∃ δ : ℝ, 0 < δ ∧ δ < (p : ℝ) ∧ ∀ q : unitInterval, (q : ℝ) = (p : ℝ) - δ →
      ∀ (i : ℕ), 1 ≤ i → ∀ x ∈ bccBPlus d lStar sStar 0, (2 * kHat : ℤ) ∣ bccLastCoord d x →
        (1 - epsStar) ^ (2 * i) < ((bccGraph d).bondMeasure q).real
            (bccGPlus d kHat rStar lStar sStar β i x) ∧
          (1 - epsStar) ^ (2 * i) < ((bccGraph d).bondMeasure q).real
            (bccGMinus d kHat rStar lStar sStar β i x) ∧
          (1 - epsStar) ^ (2 * i) < ((bccGraph d).bondMeasure q).real
            (bccGPlusStrictAbove d kHat rStar lStar sStar β i x) ∧
          (1 - epsStar) ^ (2 * i) < ((bccGraph d).bondMeasure q).real
            (bccGMinusStrictAbove d kHat rStar lStar sStar β i x) := by
  have hs_pos : 0 < sStar := by omega
  have hs_dvd : (2 * kHat) ∣ sStar := by
    rw [hs_eq]; exact dvd_add (dvd_add ht_dvd (dvd_mul_of_dvd_right hr_dvd 2)) dvd_rfl
  obtain ⟨δ, hδ0, hδp, hq⟩ := exists_delta_coupling_case1_strictTop hd hk hcyc hr hr_dvd hr_max hp
    heps0 heps1 hm_alpha hn hl hl_dvd hs_eq ht_dvd h_top h_side
  refine ⟨δ, hδ0, hδp, fun q hq_eq i hi x hx hx_dvd ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · exact prob_bccGPlus_gt_of_coupling hd hk hs_pos hcyc hl_dvd hs_dvd heps0 heps1 (hq q hq_eq)
      i hi hx hx_dvd
  · exact prob_bccGMinus_gt_of_coupling hd hk hs_pos hcyc hl_dvd hs_dvd heps0 heps1 (hq q hq_eq)
      i hi hx hx_dvd
  · exact prob_bccGPlusStrictAbove_gt_of_coupling hd hk hs_pos hcyc hl_dvd hs_dvd heps0 heps1
      (hq q hq_eq) i hi hx hx_dvd
  · exact prob_bccGMinusStrictAbove_gt_of_coupling hd hk hs_pos hcyc hl_dvd hs_dvd heps0 heps1
      (hq q hq_eq) i hi hx hx_dvd

/-- **Case 2 iterated wedge transition**: the Case 2 counterpart to `lemma_iteration_case1`
obtained via `exists_delta_coupling_case2_strictTop`. -/
theorem lemma_iteration_case2 {d kHat rStar mStar nStar lStar tStar sStar : ℕ}
    (hd : 2 ≤ d) (hk : 0 < kHat) {β : BackbendSeq} (hcyc : IsKCyclic kHat β) (hr : 0 < rStar)
    (hr_dvd : (2 * kHat) ∣ rStar) (hr_max : kCyclicMax kHat β ≤ 2 * rStar) {p : unitInterval}
    (hp : 0 < (p : ℝ)) {epsStar : ℝ} (heps0 : 0 < epsStar) (heps1 : epsStar < 1)
    (hm_alpha : (1 - case2Alpha d kHat rStar p) ^ mStar < epsStar / 2)
    (hn : mStar * (8 * rStar + 16 * kHat + 1) ^ d ≤ nStar) (hl : rStar ≤ lStar)
    (hl_dvd : (2 * kHat) ∣ lStar) (ht_eq : tStar = 2 * rStar) (hs_eq : sStar = tStar + 2 * kHat)
    (h_side : ∀ v : Fin (d - 2) → Bool, 1 - epsStar / 2 < ((bccGraph d).bondMeasure p).real
      {ω | nStar ≤ (bccBackbendCluster ω β (bccCylBox d lStar tStar)
        (bccSeedBox d rStar) ∩ bccPosSideOrthant v lStar tStar).ncard}) :
    ∃ δ : ℝ, 0 < δ ∧ δ < (p : ℝ) ∧ ∀ q : unitInterval, (q : ℝ) = (p : ℝ) - δ →
      ∀ (i : ℕ), 1 ≤ i → ∀ x ∈ bccBPlus d lStar sStar 0, (2 * kHat : ℤ) ∣ bccLastCoord d x →
        (1 - epsStar) ^ (2 * i) < ((bccGraph d).bondMeasure q).real
            (bccGPlus d kHat rStar lStar sStar β i x) ∧
          (1 - epsStar) ^ (2 * i) < ((bccGraph d).bondMeasure q).real
            (bccGMinus d kHat rStar lStar sStar β i x) ∧
          (1 - epsStar) ^ (2 * i) < ((bccGraph d).bondMeasure q).real
            (bccGPlusStrictAbove d kHat rStar lStar sStar β i x) ∧
          (1 - epsStar) ^ (2 * i) < ((bccGraph d).bondMeasure q).real
            (bccGMinusStrictAbove d kHat rStar lStar sStar β i x) := by
  have hs_pos : 0 < sStar := by omega
  have hs_dvd : (2 * kHat) ∣ sStar := by
    rw [hs_eq, ht_eq]
    exact dvd_add (dvd_mul_of_dvd_right hr_dvd 2) dvd_rfl
  obtain ⟨δ, hδ0, hδp, hq⟩ := exists_delta_coupling_case2_strictTop hd hk hcyc hr hr_dvd hr_max hp
    heps0 heps1 hm_alpha hn hl hl_dvd ht_eq hs_eq h_side
  refine ⟨δ, hδ0, hδp, fun q hq_eq i hi x hx hx_dvd ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · exact prob_bccGPlus_gt_of_coupling hd hk hs_pos hcyc hl_dvd hs_dvd heps0 heps1 (hq q hq_eq)
      i hi hx hx_dvd
  · exact prob_bccGMinus_gt_of_coupling hd hk hs_pos hcyc hl_dvd hs_dvd heps0 heps1 (hq q hq_eq)
      i hi hx hx_dvd
  · exact prob_bccGPlusStrictAbove_gt_of_coupling hd hk hs_pos hcyc hl_dvd hs_dvd heps0 heps1
      (hq q hq_eq) i hi hx hx_dvd
  · exact prob_bccGMinusStrictAbove_gt_of_coupling hd hk hs_pos hcyc hl_dvd hs_dvd heps0 heps1
      (hq q hq_eq) i hi hx hx_dvd

end LemmaIteration

end Papers.arxiv_2108_10025
