module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megan Johnson and Jae-Hun Jung,
   "Instability of the Betti Sequence for Persistent Homology and a Stabilized Version of the
   Betti Sequence", arXiv:2109.09218 (v1), https://arxiv.org/abs/2109.09218. Original paper
   copyright (c) 2021 Megan Johnson and Jae-Hun Jung, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.DiagramSpace
public import Mathlib.Analysis.Normed.Field.Basic

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Betti Sequences for Persistence Barcodes and Persistence Diagrams

Formalization of Sections 2.1 and 2.2 of Megan Johnson and Jae-Hun Jung, *Instability of the Betti
Sequence for Persistent Homology and a Stabilized Version of the Betti Sequence*
(`arXiv:2109.09218v1`): uniform filtration grids, pointwise vs. subinterval barcode Betti
sequences, persistence-diagram regions $K_i, C_i, D_i$, four-subregion decomposition, boundary
statement discrepancies, and quotient-invariant diagram Betti sequences on `PlanarDiagramSpace`.

## Main declarations

- `Papers.«arxiv-2109.09218».filtrationStep`, `Papers.«arxiv-2109.09218».filtrationNode`,
  `Papers.«arxiv-2109.09218».subintervalOpen`, `Papers.«arxiv-2109.09218».seqLInfDist`,
  `Papers.«arxiv-2109.09218».dist_eq_seqSupDist`,
  `Papers.«arxiv-2109.09218».norm_sub_eq_seqSupDist`.
- `Papers.«arxiv-2109.09218».barInterval`, `Papers.«arxiv-2109.09218».pointwiseBettiAtNodes`,
  `Papers.«arxiv-2109.09218».pointwiseBettiSequence`,
  `Papers.«arxiv-2109.09218».pointwiseBettiSequenceInterior`,
  `Papers.«arxiv-2109.09218».barcodeBettiSequence`,
  `Papers.«arxiv-2109.09218».pointwiseBettiSequence_le_barcodeBettiSequence`,
  `Papers.«arxiv-2109.09218».exists_bar_missed_by_pointwiseBettiSequence`,
  `Papers.«arxiv-2109.09218».exists_filtrationNode_mem_barInterval_of_step_lt`,
  `Papers.«arxiv-2109.09218».abs_sum_pointwiseBettiSequence_sub_barcodeBettiSequence_le`.
- `Papers.«arxiv-2109.09218».diagramBoxRegion`, `Papers.«arxiv-2109.09218».diagramCornerCutout`,
  `Papers.«arxiv-2109.09218».diagramRegion`,
  `Papers.«arxiv-2109.09218».diagramRegionClosedZeroOffDiag`,
  `Papers.«arxiv-2109.09218».diagramTriangleRegion`,
  `Papers.«arxiv-2109.09218».diagramBettiSequence`,
  `Papers.«arxiv-2109.09218».diagramBettiMultiset`,
  `Papers.«arxiv-2109.09218».planarDiagramBettiSequence`.

## Source correspondence

- Source: `Betti_Sequence_arXiv.tex` (`arXiv:2109.09218v1`).
- Section 2.1 (Definitions 2.1–2.2): `filtrationStep`, `filtrationNode`, `subintervalOpen`,
  `barInterval`, `pointwiseBettiAtNodes`, `pointwiseBettiSequence`,
  `pointwiseBettiSequenceInterior`, `barcodeBettiSequence`,
  `pointwiseBettiSequence_le_barcodeBettiSequence`,
  `exists_bar_missed_by_pointwiseBettiSequence`,
  `exists_filtrationNode_mem_barInterval_of_step_lt`,
  `abs_sum_pointwiseBettiSequence_sub_barcodeBettiSequence_le`,
  `tendsto_mean_barcodeBettiSequence_sub_pointwiseBettiSequence`.
- Section 2.2 (Definition 2.3, Figures 1–3):
  `diagramBoxRegion`, `diagramCornerCutout`, `diagramRegion`, `diagramRedSubregion`,
  `diagramOrangeSubregion`, `diagramGreenSubregion`, `diagramBlueSubregion`,
  `diagramRegionClosedZeroOffDiag`, `barInterval_inter_subintervalOpen_nonempty_iff`,
  `mem_diagramRegion_iff_inter_nonempty_of_pos_of_lt`,
  `zero_birth_notMem_diagramRegion_yet_inter_nonempty`,
  `diagonal_mem_diagramRegion_yet_inter_empty`, `diagramTriangleRegion`,
  `diagramTriangleRegion_subset_diagramRegion`,
  `notMem_diagramRegion_of_mem_diagramTriangleRegion_ne`, `diagramBettiSequence`,
  `diagramBettiMultiset`, `planarDiagramBettiSequence`,
  `diagramBettiSequence_eq_barcodeBettiSequence`,
  `diagramBettiSequence_eq_one_of_mem_diagramTriangleRegion`.

## Formalization notes

In Section 2.2 of `arXiv:2109.09218v1`, $D_i = K_i \setminus C_i$ matches $(b, d) \cap
(\tau_{i-1}, \tau_i) \neq \emptyset$ when $0 < b < d$
(`mem_diagramRegion_iff_inter_nonempty_of_pos_of_lt`), with two boundary statement discrepancies:
(1) zero-birth bars $(0, d)$ with $d > \tau_{i-1}$ meet $(\tau_{i-1}, \tau_i)$ yet fail $0 < b$ in
$K_i$ (`zero_birth_notMem_diagramRegion_yet_inter_nonempty`); (2) diagonal points $(t, t)$ with
$\tau_{i-1} < t < \tau_i$ lie in $K_i \setminus C_i$ since $C_i$ uses strict $d < b$
(`diagonal_mem_diagramRegion_yet_inter_empty`). Counting off-diagonal points in
`diagramBettiSequence` and `planarDiagramBettiSequence` ensures diagonal invariance, and
`diagramRegionClosedZeroOffDiag` gives the repaired off-diagonal region $0 \le b < d$.
-/

@[expose] public section

namespace Papers.arxiv_2109_09218

open AlgebraicTopology

/-! ### Filtration discretization and sequence $L^\infty$ norm bridge -/

section Discretization
/-- Uniform filtration mesh step $\Delta\tau = \tau_{\max} / M$ on $[0, \tau_{\max}]$. -/
noncomputable def filtrationStep (τMax : ℝ) (M : ℕ) : ℝ := τMax / (M : ℝ)
lemma filtrationStep_def (τMax : ℝ) (M : ℕ) : filtrationStep τMax M = τMax / (M : ℝ) := rfl
lemma filtrationStep_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (M : ℕ) : 0 ≤ filtrationStep τ M :=
  div_nonneg hτ (Nat.cast_nonneg M)
/-- Strict positivity of `filtrationStep` when $0 < \tau_{\max}$ and $0 < M$. -/
theorem filtrationStep_pos {τMax : ℝ} {M : ℕ} (hτ : 0 < τMax) (hM : 0 < M) :
    0 < filtrationStep τMax M := div_pos hτ (Nat.cast_pos.mpr hM)

/-- Uniform filtration grid node $\tau_k = k \cdot \Delta\tau = k \, \tau_{\max} / M$. -/
noncomputable def filtrationNode (τMax : ℝ) (M k : ℕ) : ℝ := (k : ℝ) * filtrationStep τMax M
lemma filtrationNode_def (τMax : ℝ) (M k : ℕ) :
    filtrationNode τMax M k = (k : ℝ) * filtrationStep τMax M := rfl
@[simp, grind =] lemma filtrationNode_zero (τMax : ℝ) (M : ℕ) : filtrationNode τMax M 0 = 0 := by
  simp [filtrationNode_def]
lemma filtrationNode_succ (τMax : ℝ) (M k : ℕ) :
    filtrationNode τMax M (k + 1) = filtrationNode τMax M k + filtrationStep τMax M := by
  rw [filtrationNode_def, filtrationNode_def, Nat.cast_add, Nat.cast_one, add_one_mul]
lemma filtrationNode_mono {τ : ℝ} (hτ : 0 ≤ τ) (M : ℕ) : Monotone (filtrationNode τ M) :=
  fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (filtrationStep_nonneg hτ M)
/-- At $k = M > 0$, the terminal grid node equals $\tau_{\max}$. -/
theorem filtrationNode_self (τMax : ℝ) {M : ℕ} (hM : 0 < M) : filtrationNode τMax M M = τMax := by
  rw [filtrationNode_def, filtrationStep_def]
  exact mul_div_cancel₀ τMax (Nat.cast_ne_zero.mpr hM.ne')
/-- Strict monotonicity of `filtrationNode τMax M` when $0 < \tau_{\max}$ and $0 < M$. -/
theorem filtrationNode_strictMono {τMax : ℝ} {M : ℕ} (hτ : 0 < τMax) (hM : 0 < M) :
    StrictMono (filtrationNode τMax M) := fun _ _ hab ↦
  mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) (filtrationStep_pos hτ hM)
/-- Nonnegativity of `filtrationNode τMax M k` when $0 \le \tau_{\max}$. -/
theorem filtrationNode_nonneg {τMax : ℝ} (hτ : 0 ≤ τMax) (M k : ℕ) :
    0 ≤ filtrationNode τMax M k := mul_nonneg (Nat.cast_nonneg k) (filtrationStep_nonneg hτ M)
lemma filtrationNode_pos {τ : ℝ} {M k : ℕ} (hτ : 0 < τ) (hM : 0 < M) (hk : 0 < k) :
    0 < filtrationNode τ M k := mul_pos (Nat.cast_pos.mpr hk) (filtrationStep_pos hτ hM)

/-- The $i$-th open filtration subinterval $(\tau_i, \tau_{i+1})$ for $i \in \mathrm{Fin}\,M$. -/
noncomputable def subintervalOpen (τMax : ℝ) (M : ℕ) (i : Fin M) : Set ℝ :=
  Set.Ioo (filtrationNode τMax M i.val) (filtrationNode τMax M (i.val + 1))
lemma subintervalOpen_def (τMax : ℝ) (M : ℕ) (i : Fin M) :
    subintervalOpen τMax M i =
      Set.Ioo (filtrationNode τMax M i.val) (filtrationNode τMax M (i.val + 1)) := rfl
@[simp, grind =] lemma mem_subintervalOpen_iff {τ : ℝ} {M : ℕ} {i : Fin M} {t : ℝ} :
    t ∈ subintervalOpen τ M i ↔ filtrationNode τ M i.val < t ∧ t < filtrationNode τ M (i.val + 1) :=
  Iff.rfl
/-- Every open filtration subinterval $(\tau_i, \tau_{i+1})$ is nonempty when $0 < \tau_{\max}$. -/
theorem subintervalOpen_nonempty {τMax : ℝ} (hτ : 0 < τMax) {M : ℕ} (i : Fin M) :
    (subintervalOpen τMax M i).Nonempty :=
  Set.nonempty_Ioo.mpr (filtrationNode_strictMono hτ i.pos (Nat.lt_succ_self i.val))
end Discretization

section SeqNormBridge
variable {ι : Type*} {N : ℕ}
/-- On any finite index type $\iota$, the `Pi` metric `dist u v` equals `seqSupDist u v`. -/
theorem dist_eq_seqSupDist [Fintype ι] (u v : ι → ℝ) : dist u v = seqSupDist u v := by
  apply le_antisymm
  · rw [dist_pi_le_iff (seqSupDist_nonneg u v)]
    intro i; rw [Real.dist_eq]; exact abs_sub_le_seqSupDist u v i
  · rw [seqSupDist_le_iff]
    refine ⟨dist_nonneg, fun i ↦ ?_⟩; rw [← Real.dist_eq]; exact dist_le_pi_dist u v i
/-- On any finite index type $\iota$, the `Pi` $L^\infty$ norm `‖u - v‖` equals `seqSupDist u v`. -/
theorem norm_sub_eq_seqSupDist [Fintype ι] (u v : ι → ℝ) : ‖u - v‖ = seqSupDist u v := by
  rw [← dist_eq_norm, dist_eq_seqSupDist]
/-- Sequence $L^\infty$ distance $\|u - v\|_\infty$ on $\mathbb{R}^N$ (`Fin N → ℝ`). -/
noncomputable def seqLInfDist (u v : Fin N → ℝ) : ℝ := seqSupDist u v
lemma seqLInfDist_def (u v : Fin N → ℝ) : seqLInfDist u v = seqSupDist u v := rfl
@[simp, grind =] lemma seqLInfDist_self (u : Fin N → ℝ) : seqLInfDist u u = 0 := by
  rw [seqLInfDist_def, ← dist_eq_seqSupDist, dist_self]
lemma seqLInfDist_nonneg (u v : Fin N → ℝ) : 0 ≤ seqLInfDist u v := seqSupDist_nonneg u v
lemma abs_sub_le_seqLInfDist (u v : Fin N → ℝ) (i : Fin N) : |u i - v i| ≤ seqLInfDist u v :=
  abs_sub_le_seqSupDist u v i
/-- Identification of `seqLInfDist` with the `Pi` metric `dist` on `Fin N → ℝ`. -/
theorem seqLInfDist_eq_dist (u v : Fin N → ℝ) : seqLInfDist u v = dist u v :=
  (dist_eq_seqSupDist u v).symm
/-- Identification of `seqLInfDist u v` with the $L^\infty$ norm `‖u - v‖` on `Fin N → ℝ`. -/
theorem seqLInfDist_eq_norm_sub (u v : Fin N → ℝ) : seqLInfDist u v = ‖u - v‖ :=
  (norm_sub_eq_seqSupDist u v).symm
end SeqNormBridge

/-! ### Section 2.1: Pointwise and subinterval barcode Betti sequences -/

section BarcodeBetti

variable {ι κ : Type*}

private lemma cast_card_subtype_eq_sum [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    (Nat.card {j : ι // P j} : ℝ) = ∑ j : ι, if P j then (1 : ℝ) else 0 := by
  rw [Nat.subtype_card (Finset.univ.filter P) (fun j ↦ by simp), Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp

/-- Open persistence interval $(b, d) \subseteq \mathbb{R}$ associated with $p = (b, d)$. -/
def barInterval (p : ℝ × ℝ) : Set ℝ := Set.Ioo p.1 p.2
lemma barInterval_def (p : ℝ × ℝ) : barInterval p = Set.Ioo p.1 p.2 := rfl
@[simp, grind =] lemma mem_barInterval_iff {p : ℝ × ℝ} {t : ℝ} :
    t ∈ barInterval p ↔ p.1 < t ∧ t < p.2 := Iff.rfl
@[simp, grind =] lemma barInterval_same (t : ℝ) : barInterval (t, t) = ∅ := Set.Ioo_self t
lemma barInterval_eq_empty_of_mem_diagonal {p : ℝ × ℝ} (hp : p ∈ Set.diagonal ℝ) :
    barInterval p = ∅ := by have heq : p.1 = p.2 := hp; rw [barInterval_def, heq, Set.Ioo_self]

/-- Pointwise Betti sequence evaluated at a node family $\tau : \mathrm{Fin}\,M \to \mathbb{R}$. -/
noncomputable def pointwiseBettiAtNodes (B : ι → ℝ × ℝ) {M : ℕ} (τ : Fin M → ℝ)
    (i : Fin M) : ℝ := (Nat.card {j : ι // τ i ∈ barInterval (B j)} : ℝ)
lemma pointwiseBettiAtNodes_def (B : ι → ℝ × ℝ) {M : ℕ} (τ : Fin M → ℝ) (i : Fin M) :
    pointwiseBettiAtNodes B τ i = (Nat.card {j : ι // τ i ∈ barInterval (B j)} : ℝ) := rfl
lemma pointwiseBettiAtNodes_nonneg (B : ι → ℝ × ℝ) {M : ℕ} (τ : Fin M → ℝ)
    (i : Fin M) : 0 ≤ pointwiseBettiAtNodes B τ i := Nat.cast_nonneg _
@[simp, grind =] lemma pointwiseBettiAtNodes_of_isEmpty [IsEmpty ι] (B : ι → ℝ × ℝ)
    {M : ℕ} (τ : Fin M → ℝ) (i : Fin M) : pointwiseBettiAtNodes B τ i = 0 := by
  simp [pointwiseBettiAtNodes_def]

/-- Pointwise Betti sequence on the grid $\tau_k = (k + 1)\,\tau_{\max}/M$ ($1 \le k + 1 \le M$). -/
noncomputable def pointwiseBettiSequence (B : ι → ℝ × ℝ) (τMax : ℝ) (M : ℕ)
    (i : Fin M) : ℝ :=
  (Nat.card {j : ι // filtrationNode τMax M (i.val + 1) ∈ barInterval (B j)} : ℝ)
lemma pointwiseBettiSequence_def (B : ι → ℝ × ℝ) (τ : ℝ) (M : ℕ) (i : Fin M) :
    pointwiseBettiSequence B τ M i =
      (Nat.card {j : ι // filtrationNode τ M (i.val + 1) ∈ barInterval (B j)} : ℝ) := rfl
lemma pointwiseBettiSequence_eq_pointwiseBettiAtNodes (B : ι → ℝ × ℝ) (τ : ℝ) (M : ℕ) :
    pointwiseBettiSequence B τ M =
      pointwiseBettiAtNodes B (fun k : Fin M ↦ filtrationNode τ M (k.val + 1)) := rfl
lemma pointwiseBettiSequence_nonneg (B : ι → ℝ × ℝ) (τ : ℝ) (M : ℕ) (i : Fin M) :
    0 ≤ pointwiseBettiSequence B τ M i := Nat.cast_nonneg _
@[simp, grind =] lemma pointwiseBettiSequence_of_isEmpty [IsEmpty ι] (B : ι → ℝ × ℝ)
    (τ : ℝ) (M : ℕ) (i : Fin M) : pointwiseBettiSequence B τ M i = 0 := by
  simp [pointwiseBettiSequence_def]

/-- Pointwise Betti sequence at interior nodes $(k + 1)\,\tau_{\max}/(M + 1)$. -/
noncomputable def pointwiseBettiSequenceInterior (B : ι → ℝ × ℝ) (τMax : ℝ) (M : ℕ)
    (i : Fin M) : ℝ :=
  pointwiseBettiAtNodes B (fun k : Fin M ↦ filtrationNode τMax (M + 1) (k.val + 1)) i
lemma pointwiseBettiSequenceInterior_def (B : ι → ℝ × ℝ) (τ : ℝ) (M : ℕ) (i : Fin M) :
    pointwiseBettiSequenceInterior B τ M i =
      pointwiseBettiAtNodes B (fun k : Fin M ↦ filtrationNode τ (M + 1) (k.val + 1)) i := rfl
lemma pointwiseBettiSequenceInterior_nonneg (B : ι → ℝ × ℝ) (τ : ℝ) (M : ℕ)
    (i : Fin M) : 0 ≤ pointwiseBettiSequenceInterior B τ M i := pointwiseBettiAtNodes_nonneg _ _ i

/-- Subinterval barcode Betti sequence counting bars meeting $(\tau_i, \tau_{i+1})$. -/
noncomputable def barcodeBettiSequence (B : ι → ℝ × ℝ) (τMax : ℝ) (M : ℕ)
    (i : Fin M) : ℝ :=
  (Nat.card {j : ι // (barInterval (B j) ∩ subintervalOpen τMax M i).Nonempty} : ℝ)
lemma barcodeBettiSequence_def (B : ι → ℝ × ℝ) (τ : ℝ) (M : ℕ) (i : Fin M) :
    barcodeBettiSequence B τ M i =
      (Nat.card {j : ι // (barInterval (B j) ∩ subintervalOpen τ M i).Nonempty} : ℝ) := rfl
lemma barcodeBettiSequence_nonneg (B : ι → ℝ × ℝ) (τ : ℝ) (M : ℕ) (i : Fin M) :
    0 ≤ barcodeBettiSequence B τ M i := Nat.cast_nonneg _
@[simp, grind =] lemma barcodeBettiSequence_of_isEmpty [IsEmpty ι] (B : ι → ℝ × ℝ)
    (τ : ℝ) (M : ℕ) (i : Fin M) : barcodeBettiSequence B τ M i = 0 := by
  simp [barcodeBettiSequence_def]

private lemma nonempty_inter_of_filtrationNode_mem {p : ℝ × ℝ} {τ : ℝ} (hτ : 0 < τ) {M : ℕ}
    {i : Fin M} (hmem : filtrationNode τ M (i.val + 1) ∈ barInterval p) :
    (barInterval p ∩ subintervalOpen τ M i).Nonempty := by
  have hm := max_lt hmem.1 (filtrationNode_strictMono hτ i.pos (Nat.lt_succ_self i.val))
  have hle₁ := le_max_left p.1 (filtrationNode τ M i.val)
  have hle₂ := le_max_right p.1 (filtrationNode τ M i.val)
  exact ⟨(max p.1 (filtrationNode τ M i.val) + filtrationNode τ M (i.val + 1)) / 2,
    ⟨by linarith, by linarith [hmem.2]⟩, ⟨by linarith, by linarith⟩⟩

/-- Every bar containing $\tau_{i+1}$ also meets $(\tau_i, \tau_{i+1})$ when $0 < \tau_{\max}$, so
`pointwiseBettiSequence` is dominated entrywise by `barcodeBettiSequence`. -/
theorem pointwiseBettiSequence_le_barcodeBettiSequence [Finite ι] (B : ι → ℝ × ℝ) {τMax : ℝ}
    (hτ : 0 < τMax) (M : ℕ) (i : Fin M) :
    pointwiseBettiSequence B τMax M i ≤ barcodeBettiSequence B τMax M i := by
  classical
  cases nonempty_fintype ι
  rw [pointwiseBettiSequence_def, barcodeBettiSequence_def, cast_card_subtype_eq_sum,
    cast_card_subtype_eq_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd (nonempty_inter_of_filtrationNode_mem hτ h₁) h₂
  · exact zero_le_one
  · exact le_rfl

/-- For any finite barcode $B : \iota \to \mathbb{R} \times \mathbb{R}$ and $0 < \tau_{\max}$, the
total discrepancy between `pointwiseBettiSequence` and `barcodeBettiSequence` across all $M$
subintervals is bounded by $|\iota|$. -/
theorem abs_sum_pointwiseBettiSequence_sub_barcodeBettiSequence_card_le [Fintype ι]
    (B : ι → ℝ × ℝ) {τMax : ℝ} (hτ : 0 < τMax) (M : ℕ) :
    |(∑ i : Fin M, pointwiseBettiSequence B τMax M i) -
      (∑ i : Fin M, barcodeBettiSequence B τMax M i)| ≤ (Fintype.card ι : ℝ) := by
  classical
  have hdiff : 0 ≤ (∑ i : Fin M, barcodeBettiSequence B τMax M i) -
      (∑ i : Fin M, pointwiseBettiSequence B τMax M i) :=
    sub_nonneg.mpr (Finset.sum_le_sum fun i _ ↦
      pointwiseBettiSequence_le_barcodeBettiSequence B hτ M i)
  rw [abs_sub_comm, abs_of_nonneg hdiff, ← Finset.sum_sub_distrib]
  have hrew : (∑ i : Fin M, (barcodeBettiSequence B τMax M i - pointwiseBettiSequence B τMax M i)) =
      ∑ j : ι, ∑ i : Fin M,
        ((if (barInterval (B j) ∩ subintervalOpen τMax M i).Nonempty then (1 : ℝ) else 0) -
          (if filtrationNode τMax M (i.val + 1) ∈ barInterval (B j) then (1 : ℝ) else 0)) := by
    simp_rw [barcodeBettiSequence_def, pointwiseBettiSequence_def, cast_card_subtype_eq_sum,
      ← Finset.sum_sub_distrib]; exact Finset.sum_comm
  rw [hrew]
  refine (Finset.sum_le_card_nsmul Finset.univ _ 1 fun j _ ↦ ?_).trans_eq (by simp)
  let S := Finset.univ.filter fun i : Fin M ↦
    (barInterval (B j) ∩ subintervalOpen τMax M i).Nonempty ∧
      filtrationNode τMax M (i.val + 1) ∉ barInterval (B j)
  have hsum : (∑ i : Fin M,
      ((if (barInterval (B j) ∩ subintervalOpen τMax M i).Nonempty then (1 : ℝ) else 0) -
        (if filtrationNode τMax M (i.val + 1) ∈ barInterval (B j) then (1 : ℝ) else 0))) =
      (S.card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      by_cases h₂ : filtrationNode τMax M (i.val + 1) ∈ barInterval (B j) <;>
        [simp [h₂, nonempty_inter_of_filtrationNode_mem hτ h₂];
         by_cases h₁ : (barInterval (B j) ∩ subintervalOpen τMax M i).Nonempty <;> simp [h₁, h₂]]
  rw [hsum]
  exact_mod_cast Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    obtain ⟨⟨t₁, ht₁b, ht₁s⟩, hnot₁⟩ := hi₁; obtain ⟨⟨t₂, ht₂b, ht₂s⟩, hnot₂⟩ := hi₂
    have hd₁ : (B j).2 ≤ filtrationNode τMax M (i₁.val + 1) :=
      not_lt.mp fun hlt ↦ hnot₁ ⟨ht₁b.1.trans ht₁s.2, hlt⟩
    have hd₂ : (B j).2 ≤ filtrationNode τMax M (i₂.val + 1) :=
      not_lt.mp fun hlt ↦ hnot₂ ⟨ht₂b.1.trans ht₂s.2, hlt⟩
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · linarith [ht₂s.1, ht₂b.2, filtrationNode_mono hτ.le M (Nat.succ_le_of_lt hlt)]
    · linarith [ht₁s.1, ht₁b.2, filtrationNode_mono hτ.le M (Nat.succ_le_of_lt hgt)]

/-- As $M \to \infty$ (mesh step $\Delta\tau \to 0$), the mean discrepancy between
`barcodeBettiSequence` and `pointwiseBettiSequence` converges to $0$. -/
theorem tendsto_mean_barcodeBettiSequence_sub_pointwiseBettiSequence [Finite ι] (B : ι → ℝ × ℝ)
    {τMax : ℝ} (hτ : 0 < τMax) :
    Filter.Tendsto (fun M : ℕ ↦ ((∑ i : Fin M, barcodeBettiSequence B τMax M i) -
      (∑ i : Fin M, pointwiseBettiSequence B τMax M i)) / (M : ℝ)) Filter.atTop (nhds 0) := by
  cases nonempty_fintype ι
  refine squeeze_zero (fun M ↦ div_nonneg (sub_nonneg.mpr (Finset.sum_le_sum fun i _ ↦
      pointwiseBettiSequence_le_barcodeBettiSequence B hτ M i)) (Nat.cast_nonneg M))
    (fun M ↦ div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg M))
    ((tendsto_const_nhds (x := (Fintype.card ι : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have habs := abs_sum_pointwiseBettiSequence_sub_barcodeBettiSequence_card_le B hτ M
  rw [abs_sub_comm] at habs; exact (le_abs_self _).trans habs

/-- Discretization omission flaw of `pointwiseBettiSequence`: for $0 < \tau_{\max}$, a nonempty bar
inside $(\tau_i, \tau_{i+1})$ is missed at every grid node yet counted as $1$ on the subinterval. -/
theorem exists_bar_missed_by_pointwiseBettiSequence {τMax : ℝ} (hτ : 0 < τMax) {M : ℕ}
    (i : Fin M) :
    ∃ p : ℝ × ℝ, p.1 < p.2 ∧ p.1 ∈ subintervalOpen τMax M i ∧ p.2 ∈ subintervalOpen τMax M i ∧
      pointwiseBettiSequence (fun _ : Unit ↦ p) τMax M = 0 ∧
      barcodeBettiSequence (fun _ : Unit ↦ p) τMax M i = 1 := by
  let a := filtrationNode τMax M i.val; let b := filtrationNode τMax M (i.val + 1)
  have hab : a < b := filtrationNode_strictMono hτ i.pos (Nat.lt_succ_self i.val)
  refine ⟨((3 * a + b) / 4, (a + 3 * b) / 4), by linarith, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · ext k; rw [pointwiseBettiSequence_def, Pi.zero_apply]
    have hempty : IsEmpty {j : Unit //
        filtrationNode τMax M (k.val + 1) ∈ barInterval ((3 * a + b) / 4, (a + 3 * b) / 4)} :=
      ⟨fun ⟨_, hk⟩ ↦ by rcases le_or_gt (k.val + 1) i.val with hle | hgt <;>
        [linarith [hk.1, filtrationNode_mono hτ.le M hle];
         linarith [hk.2, filtrationNode_mono hτ.le M (Nat.succ_le_of_lt hgt)]]⟩
    exact_mod_cast @Nat.card_of_isEmpty _ hempty
  · rw [barcodeBettiSequence_def]
    have hne : (barInterval ((3 * a + b) / 4, (a + 3 * b) / 4) ∩
        subintervalOpen τMax M i).Nonempty :=
      ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hcard : Nat.card {j : Unit //
        (barInterval ((3 * a + b) / 4, (a + 3 * b) / 4) ∩ subintervalOpen τMax M i).Nonempty} =
        1 := Nat.card_eq_one_iff_exists.mpr ⟨⟨(), hne⟩, fun ⟨(), _⟩ ↦ rfl⟩
    simp [hcard]

/-- Once $\Delta\tau < d - b$ for $(b, d) \subseteq [0, \tau_{\max}]$ with $0 < M$, some grid node
$\tau_{i+1}$ lies in $(b, d)$. -/
theorem exists_filtrationNode_mem_barInterval_of_step_lt {p : ℝ × ℝ} {τMax : ℝ} {M : ℕ}
    (hM : 0 < M) (hb : 0 ≤ p.1) (hbd : p.1 < p.2) (hd : p.2 ≤ τMax)
    (hstep : filtrationStep τMax M < p.2 - p.1) :
    ∃ i : Fin M, filtrationNode τMax M (i.val + 1) ∈ barInterval p := by
  have hτ : 0 < τMax := by linarith
  have hΔ : 0 < filtrationStep τMax M := filtrationStep_pos hτ hM
  let q : ℕ := ⌊p.1 / filtrationStep τMax M⌋₊
  have hgt : p.1 < filtrationNode τMax M (q + 1) := by
    rw [filtrationNode_def, Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ hΔ).mp (Nat.lt_floor_add_one _)
  have hlt : filtrationNode τMax M (q + 1) < p.2 := by
    have hmul := (le_div_iff₀ hΔ).mp (Nat.floor_le (div_nonneg hb hΔ.le))
    rw [filtrationNode_def, Nat.cast_add, Nat.cast_one, add_one_mul]; linarith
  have hqM : q < M := by
    have hlt_max := (hlt.trans_le hd).trans_eq (filtrationNode_self τMax hM).symm
    have hq1M : q + 1 < M := by
      by_contra hge; linarith [filtrationNode_mono hτ.le M (not_lt.mp hge)]
    omega
  exact ⟨⟨q, hqM⟩, hgt, hlt⟩

/-- Single-bar sum difference bound ($\le 1$, hence $\le 2$) across all $M$ subintervals. -/
theorem abs_sum_pointwiseBettiSequence_sub_barcodeBettiSequence_le (p : ℝ × ℝ) {τMax : ℝ}
    (hτ : 0 < τMax) (M : ℕ) :
    |(∑ i : Fin M, pointwiseBettiSequence (fun _ : Unit ↦ p) τMax M i) -
      (∑ i : Fin M, barcodeBettiSequence (fun _ : Unit ↦ p) τMax M i)| ≤ 1 := by
  simpa using abs_sum_pointwiseBettiSequence_sub_barcodeBettiSequence_card_le
    (fun _ : Unit ↦ p) hτ M

end BarcodeBetti

/-! ### Section 2.2: Persistence-diagram regions $K_i, C_i, D_i$, subregions, and $\vec{v}(B)$ -/

section DiagramRegions

section RegionDefs
variable (τ : ℝ) (N : ℕ) (i : Fin N)

/-- Ambient open box region $K_i = \{(b, d) \mid 0 < b < \tau_{i+1},\; \tau_i < d\}$. -/
def diagramBoxRegion : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < filtrationNode τ N (i.val + 1) ∧ filtrationNode τ N i.val < p.2}
lemma diagramBoxRegion_def : diagramBoxRegion τ N i =
    {p | 0 < p.1 ∧ p.1 < filtrationNode τ N (i.val + 1) ∧ filtrationNode τ N i.val < p.2} := rfl

/-- Sub-diagonal cutout $C_i = \{(b, d) \mid \tau_i \le b \le \tau_{i+1},\; \tau_i < d < b\}$. -/
def diagramCornerCutout : Set (ℝ × ℝ) :=
  {p | filtrationNode τ N i.val ≤ p.1 ∧ p.1 ≤ filtrationNode τ N (i.val + 1) ∧
    filtrationNode τ N i.val < p.2 ∧ p.2 < p.1}
lemma diagramCornerCutout_def : diagramCornerCutout τ N i =
    {p | filtrationNode τ N i.val ≤ p.1 ∧ p.1 ≤ filtrationNode τ N (i.val + 1) ∧
      filtrationNode τ N i.val < p.2 ∧ p.2 < p.1} := rfl

/-- Persistence-diagram shaded region $D_i = K_i \setminus C_i$ for the $i$-th subinterval. -/
def diagramRegion : Set (ℝ × ℝ) := diagramBoxRegion τ N i \ diagramCornerCutout τ N i
lemma diagramRegion_def :
    diagramRegion τ N i = diagramBoxRegion τ N i \ diagramCornerCutout τ N i := rfl

/-- Red subregion of $D_i$: bars with $\tau_i < b < \tau_{i+1}$ and $\tau_{i+1} \le d$. -/
def diagramRedSubregion : Set (ℝ × ℝ) :=
  {p | filtrationNode τ N i.val < p.1 ∧ p.1 < filtrationNode τ N (i.val + 1) ∧
    filtrationNode τ N (i.val + 1) ≤ p.2}
lemma diagramRedSubregion_def : diagramRedSubregion τ N i =
    {p | filtrationNode τ N i.val < p.1 ∧ p.1 < filtrationNode τ N (i.val + 1) ∧
      filtrationNode τ N (i.val + 1) ≤ p.2} := rfl

/-- Orange subregion: bars with $0 \le b \le \tau_i$ and $\tau_{i+1} \le d$. -/
def diagramOrangeSubregion : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ filtrationNode τ N i.val ∧ filtrationNode τ N (i.val + 1) ≤ p.2}
lemma diagramOrangeSubregion_def : diagramOrangeSubregion τ N i =
    {p | 0 ≤ p.1 ∧ p.1 ≤ filtrationNode τ N i.val ∧ filtrationNode τ N (i.val + 1) ≤ p.2} := rfl

/-- Green triangular subregion of $D_i$: bars with $\tau_i < b < d < \tau_{i+1}$. -/
def diagramGreenSubregion : Set (ℝ × ℝ) :=
  {p | filtrationNode τ N i.val < p.1 ∧ p.1 < p.2 ∧ p.2 < filtrationNode τ N (i.val + 1)}
lemma diagramGreenSubregion_def : diagramGreenSubregion τ N i =
    {p | filtrationNode τ N i.val < p.1 ∧ p.1 < p.2 ∧ p.2 < filtrationNode τ N (i.val + 1)} := rfl

/-- Blue subregion: bars with $0 \le b \le \tau_i$ and $\tau_i < d < \tau_{i+1}$. -/
def diagramBlueSubregion : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ filtrationNode τ N i.val ∧ filtrationNode τ N i.val < p.2 ∧
    p.2 < filtrationNode τ N (i.val + 1)}
lemma diagramBlueSubregion_def : diagramBlueSubregion τ N i =
    {p | 0 ≤ p.1 ∧ p.1 ≤ filtrationNode τ N i.val ∧ filtrationNode τ N i.val < p.2 ∧
      p.2 < filtrationNode τ N (i.val + 1)} := rfl

/-- Repaired off-diagonal region $\{(b, d) \mid 0 \le b < d,\; b < \tau_{i+1},\; \tau_i < d\}$. -/
def diagramRegionClosedZeroOffDiag : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.1 < filtrationNode τ N (i.val + 1) ∧ filtrationNode τ N i.val < p.2}
lemma diagramRegionClosedZeroOffDiag_def : diagramRegionClosedZeroOffDiag τ N i =
    {p | 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.1 < filtrationNode τ N (i.val + 1) ∧
      filtrationNode τ N i.val < p.2} := rfl

/-- Exclusive triangle $T_i = \{(b, d) \mid \tau_i < b < d < \tau_{i+1}\} \subseteq D_i$. -/
def diagramTriangleRegion : Set (ℝ × ℝ) :=
  {p | filtrationNode τ N i.val < p.1 ∧ p.1 < p.2 ∧ p.2 < filtrationNode τ N (i.val + 1)}
lemma diagramTriangleRegion_def : diagramTriangleRegion τ N i =
    {p | filtrationNode τ N i.val < p.1 ∧ p.1 < p.2 ∧ p.2 < filtrationNode τ N (i.val + 1)} := rfl
lemma diagramTriangleRegion_eq_diagramGreenSubregion :
    diagramTriangleRegion τ N i = diagramGreenSubregion τ N i := rfl
end RegionDefs

section RegionMem
variable {τ : ℝ} {N : ℕ} {i : Fin N} {p : ℝ × ℝ}
@[simp, grind =] lemma mem_diagramBoxRegion_iff : p ∈ diagramBoxRegion τ N i ↔
    0 < p.1 ∧ p.1 < filtrationNode τ N (i.val + 1) ∧ filtrationNode τ N i.val < p.2 := Iff.rfl
@[simp, grind =] lemma mem_diagramCornerCutout_iff : p ∈ diagramCornerCutout τ N i ↔
    filtrationNode τ N i.val ≤ p.1 ∧ p.1 ≤ filtrationNode τ N (i.val + 1) ∧
      filtrationNode τ N i.val < p.2 ∧ p.2 < p.1 := Iff.rfl
@[simp, grind =] lemma mem_diagramRegion_iff : p ∈ diagramRegion τ N i ↔
    p ∈ diagramBoxRegion τ N i ∧ p ∉ diagramCornerCutout τ N i := Iff.rfl
@[simp, grind =] lemma mem_diagramRedSubregion_iff : p ∈ diagramRedSubregion τ N i ↔
    filtrationNode τ N i.val < p.1 ∧ p.1 < filtrationNode τ N (i.val + 1) ∧
      filtrationNode τ N (i.val + 1) ≤ p.2 := Iff.rfl
@[simp, grind =] lemma mem_diagramOrangeSubregion_iff : p ∈ diagramOrangeSubregion τ N i ↔
    0 ≤ p.1 ∧ p.1 ≤ filtrationNode τ N i.val ∧ filtrationNode τ N (i.val + 1) ≤ p.2 := Iff.rfl
@[simp, grind =] lemma mem_diagramGreenSubregion_iff : p ∈ diagramGreenSubregion τ N i ↔
    filtrationNode τ N i.val < p.1 ∧ p.1 < p.2 ∧ p.2 < filtrationNode τ N (i.val + 1) := Iff.rfl
@[simp, grind =] lemma mem_diagramBlueSubregion_iff : p ∈ diagramBlueSubregion τ N i ↔
    0 ≤ p.1 ∧ p.1 ≤ filtrationNode τ N i.val ∧ filtrationNode τ N i.val < p.2 ∧
      p.2 < filtrationNode τ N (i.val + 1) := Iff.rfl
@[simp, grind =] lemma mem_diagramRegionClosedZeroOffDiag_iff :
    p ∈ diagramRegionClosedZeroOffDiag τ N i ↔
      0 ≤ p.1 ∧ p.1 < p.2 ∧ p.1 < filtrationNode τ N (i.val + 1) ∧ filtrationNode τ N i.val < p.2 :=
  Iff.rfl
@[simp, grind =] lemma mem_diagramTriangleRegion_iff : p ∈ diagramTriangleRegion τ N i ↔
    filtrationNode τ N i.val < p.1 ∧ p.1 < p.2 ∧ p.2 < filtrationNode τ N (i.val + 1) := Iff.rfl
end RegionMem

/-- Algebraic criterion for $(b, d) \cap (\tau_i, \tau_{i+1}) \neq \emptyset$ for $0 < \tau$. -/
theorem barInterval_inter_subintervalOpen_nonempty_iff {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (i : Fin N)
    (p : ℝ × ℝ) : (barInterval p ∩ subintervalOpen τ N i).Nonempty ↔
      p.1 < p.2 ∧ p.1 < filtrationNode τ N (i.val + 1) ∧ filtrationNode τ N i.val < p.2 := by
  rw [barInterval_def, subintervalOpen_def, Set.Ioo_inter_Ioo, Set.nonempty_Ioo, max_lt_iff,
    lt_min_iff, lt_min_iff]
  have hlt := filtrationNode_strictMono hτ i.pos (Nat.lt_succ_self i.val)
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, _⟩⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, ⟨h3, hlt⟩⟩⟩

/-- On positive-birth off-diagonal points ($0 < b < d$) with $0 < \tau$, $p \in D_i$ holds iff
$(b, d) \cap (\tau_i, \tau_{i+1}) \neq \emptyset$. -/
theorem mem_diagramRegion_iff_inter_nonempty_of_pos_of_lt {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (i : Fin N)
    {p : ℝ × ℝ} (hb : 0 < p.1) (hbd : p.1 < p.2) :
    p ∈ diagramRegion τ N i ↔ (barInterval p ∩ subintervalOpen τ N i).Nonempty := by
  rw [mem_diagramRegion_iff, mem_diagramBoxRegion_iff, mem_diagramCornerCutout_iff,
    barInterval_inter_subintervalOpen_nonempty_iff hτ i p]
  refine ⟨fun ⟨⟨_, h1, h2⟩, _⟩ ↦ ⟨hbd, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨⟨hb, h1, h2⟩, ?_⟩⟩
  rintro ⟨_, _, _, hlt⟩; exact hbd.not_gt hlt

/-- First boundary discrepancy of $D_i = K_i \setminus C_i$: any zero-birth bar $(0, d)$ with
$\tau_i < d$ and $0 < \tau$ meets $(\tau_i, \tau_{i+1})$, yet $(0, d) \notin D_i$. -/
theorem zero_birth_notMem_diagramRegion_yet_inter_nonempty {τ : ℝ} (hτ : 0 < τ) {N : ℕ}
    (i : Fin N) {d : ℝ} (hd : filtrationNode τ N i.val < d) :
    (barInterval (0, d) ∩ subintervalOpen τ N i).Nonempty ∧ (0, d) ∉ diagramRegion τ N i := by
  have hd_pos : 0 < d := (filtrationNode_nonneg hτ.le N i.val).trans_lt hd
  have hsucc_pos := filtrationNode_pos hτ i.pos (Nat.succ_pos i.val)
  refine ⟨(barInterval_inter_subintervalOpen_nonempty_iff hτ i (0, d)).mpr ⟨hd_pos, hsucc_pos, hd⟩,
    ?_⟩
  rw [mem_diagramRegion_iff, mem_diagramBoxRegion_iff]; rintro ⟨⟨h0, _, _⟩, _⟩; exact lt_irrefl 0 h0

/-- Second boundary discrepancy of $D_i = K_i \setminus C_i$: any diagonal point $(t, t)$ with
$\tau_i < t < \tau_{i+1}$ and $0 \le \tau$ lies in $D_i$ despite empty bar interval. -/
theorem diagonal_mem_diagramRegion_yet_inter_empty {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ} (i : Fin N)
    {t : ℝ} (ht₁ : filtrationNode τ N i.val < t) (ht₂ : t < filtrationNode τ N (i.val + 1)) :
    (t, t) ∈ Set.diagonal ℝ ∧ (t, t) ∈ diagramRegion τ N i ∧
      barInterval (t, t) ∩ subintervalOpen τ N i = ∅ := by
  refine ⟨rfl, ?_, by simp⟩
  rw [mem_diagramRegion_iff, mem_diagramBoxRegion_iff, mem_diagramCornerCutout_iff]
  exact ⟨⟨(filtrationNode_nonneg hτ N i.val).trans_lt ht₁, ht₂, ht₁⟩,
    fun ⟨_, _, _, hlt⟩ ↦ lt_irrefl t hlt⟩

/-- For $0 \le b$ and $0 < \tau$, $p \in \mathrm{diagramRegionClosedZeroOffDiag}$ iff
$(b, d) \cap (\tau_i, \tau_{i+1}) \neq \emptyset$. -/
theorem mem_diagramRegionClosedZeroOffDiag_iff_inter_nonempty {τ : ℝ} (hτ : 0 < τ) {N : ℕ}
    (i : Fin N) {p : ℝ × ℝ} (hb : 0 ≤ p.1) :
    p ∈ diagramRegionClosedZeroOffDiag τ N i ↔
      (barInterval p ∩ subintervalOpen τ N i).Nonempty := by
  rw [mem_diagramRegionClosedZeroOffDiag_iff, barInterval_inter_subintervalOpen_nonempty_iff hτ i p]
  exact ⟨fun ⟨_, h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨hb, h1, h2, h3⟩⟩

/-- Both `diagramRegion` and `diagramRegionClosedZeroOffDiag` coincide on $\{0 < p_1 < p_2\}$. -/
theorem diagramRegion_inter_offDiag_pos_eq (τ : ℝ) (N : ℕ) (i : Fin N) :
    diagramRegion τ N i ∩ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} =
      diagramRegionClosedZeroOffDiag τ N i ∩ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} := by
  ext p; simp only [Set.mem_inter_iff, mem_diagramRegion_iff, mem_diagramBoxRegion_iff,
    mem_diagramCornerCutout_iff, mem_diagramRegionClosedZeroOffDiag_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨⟨hb, h1, h2⟩, _⟩, _, hbd⟩ ↦ ⟨⟨hb.le, hbd, h1, h2⟩, hb, hbd⟩,
    fun ⟨⟨_, hbd, h1, h2⟩, hb, _⟩ ↦
      ⟨⟨⟨hb, h1, h2⟩, fun ⟨_, _, _, hlt⟩ ↦ hbd.not_gt hlt⟩, hb, hbd⟩⟩

/-- The red, orange, green, and blue subregions are pairwise disjoint. -/
theorem diagramSubregions_pairwiseDisjoint (τ : ℝ) (N : ℕ) (i : Fin N) :
    Disjoint (diagramRedSubregion τ N i) (diagramOrangeSubregion τ N i) ∧
      Disjoint (diagramRedSubregion τ N i) (diagramGreenSubregion τ N i) ∧
      Disjoint (diagramRedSubregion τ N i) (diagramBlueSubregion τ N i) ∧
      Disjoint (diagramOrangeSubregion τ N i) (diagramGreenSubregion τ N i) ∧
      Disjoint (diagramOrangeSubregion τ N i) (diagramBlueSubregion τ N i) ∧
      Disjoint (diagramGreenSubregion τ N i) (diagramBlueSubregion τ N i) :=
  ⟨Set.disjoint_left.mpr fun _ hr ho ↦ by linarith [hr.1, ho.2.1],
    Set.disjoint_left.mpr fun _ hr hg ↦ by linarith [hr.2.2, hg.2.2],
    Set.disjoint_left.mpr fun _ hr hbl ↦ by linarith [hr.1, hbl.2.1],
    Set.disjoint_left.mpr fun _ ho hg ↦ by linarith [ho.2.1, hg.1],
    Set.disjoint_left.mpr fun _ ho hbl ↦ by linarith [ho.2.2, hbl.2.2],
    Set.disjoint_left.mpr fun _ hg hbl ↦ by linarith [hg.1, hbl.2.1]⟩

/-- Four-case partition of nonnegative-birth bars meeting $(\tau_i, \tau_{i+1})$ ($0 < \tau$). -/
theorem diagramRegionClosedZeroOffDiag_eq_union_subregions {τ : ℝ} (hτ : 0 < τ) {N : ℕ}
    (i : Fin N) : diagramRegionClosedZeroOffDiag τ N i =
      diagramRedSubregion τ N i ∪ diagramOrangeSubregion τ N i ∪
        diagramGreenSubregion τ N i ∪ diagramBlueSubregion τ N i := by
  have hlt := filtrationNode_strictMono hτ i.pos (Nat.lt_succ_self i.val)
  have h0 := filtrationNode_nonneg hτ.le N i.val
  ext p; simp only [mem_diagramRegionClosedZeroOffDiag_iff, Set.mem_union,
    mem_diagramRedSubregion_iff, mem_diagramOrangeSubregion_iff, mem_diagramGreenSubregion_iff,
    mem_diagramBlueSubregion_iff]
  constructor
  · rintro ⟨hb, hbd, hbR, hdL⟩
    rcases le_or_gt p.1 (filtrationNode τ N i.val) with hbL | hbL <;>
      rcases lt_or_ge p.2 (filtrationNode τ N (i.val + 1)) with hdR | hdR
    · exact Or.inr ⟨hb, hbL, hdL, hdR⟩
    · exact Or.inl (Or.inl (Or.inr ⟨hb, hbL, hdR⟩))
    · exact Or.inl (Or.inr ⟨hbL, hbd, hdR⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨hbL, hbR, hdR⟩))
  · rintro (((⟨hbL, hbR, hdR⟩ | ⟨hb, hbL, hdR⟩) | ⟨hbL, hbd, hdR⟩) | ⟨hb, hbL, hdL, hdR⟩)
    · exact ⟨by linarith, by linarith, hbR, by linarith⟩
    · exact ⟨hb, by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, hbd, by linarith, by linarith⟩
    · exact ⟨hb, by linarith, by linarith, hdL⟩

/-- Four-case decomposition of positive-birth off-diagonal points in $D_i$ when $0 < \tau$. -/
theorem diagramRegion_inter_offDiag_eq_union_subregions {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (i : Fin N) :
    diagramRegion τ N i ∩ {p : ℝ × ℝ | p.1 < p.2} =
      (diagramRedSubregion τ N i ∪ diagramOrangeSubregion τ N i ∪
        diagramGreenSubregion τ N i ∪ diagramBlueSubregion τ N i) ∩ {p : ℝ × ℝ | 0 < p.1} := by
  rw [← diagramRegionClosedZeroOffDiag_eq_union_subregions hτ i]; ext p
  simp only [Set.mem_inter_iff, mem_diagramRegion_iff, mem_diagramBoxRegion_iff,
    mem_diagramCornerCutout_iff, mem_diagramRegionClosedZeroOffDiag_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨⟨hb, h1, h2⟩, _⟩, hbd⟩ ↦ ⟨⟨hb.le, hbd, h1, h2⟩, hb⟩,
    fun ⟨⟨_, hbd, h1, h2⟩, hb⟩ ↦ ⟨⟨⟨hb, h1, h2⟩, fun ⟨_, _, _, hlt⟩ ↦ hbd.not_gt hlt⟩, hbd⟩⟩

lemma pos_of_mem_diagramTriangleRegion {τ : ℝ} {N : ℕ} {i : Fin N} {p : ℝ × ℝ}
    (hp : p ∈ diagramTriangleRegion τ N i) : 0 < τ := by
  have hstep_pos : 0 < filtrationStep τ N := by
    linarith [hp.1, hp.2.1, hp.2.2, filtrationNode_succ τ N i.val]
  rwa [filtrationStep_def, div_pos_iff_of_pos_right (Nat.cast_pos.mpr i.pos)] at hstep_pos

/-- Every exclusive triangle $T_i$ is nonempty when $0 < \tau$. -/
theorem diagramTriangleRegion_nonempty {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (i : Fin N) :
    (diagramTriangleRegion τ N i).Nonempty := by
  have hab := filtrationNode_strictMono hτ i.pos (Nat.lt_succ_self i.val)
  exact ⟨((2 * filtrationNode τ N i.val + filtrationNode τ N (i.val + 1)) / 3,
    (filtrationNode τ N i.val + 2 * filtrationNode τ N (i.val + 1)) / 3),
    by linarith, by linarith, by linarith⟩

/-- Every exclusive triangular subregion $T_i$ is contained in $D_i$. -/
theorem diagramTriangleRegion_subset_diagramRegion (τ : ℝ) (N : ℕ) (i : Fin N) :
    diagramTriangleRegion τ N i ⊆ diagramRegion τ N i := fun _ hp ↦
  ⟨⟨(filtrationNode_nonneg (pos_of_mem_diagramTriangleRegion hp).le N i.val).trans_lt hp.1,
    hp.2.1.trans hp.2.2, hp.1.trans hp.2.1⟩, fun ⟨_, _, _, hlt⟩ ↦ hp.2.1.not_gt hlt⟩

/-- Exclusivity of the triangular subregions: if $j \neq i$, no point of $T_j$ belongs to $D_i$. -/
theorem notMem_diagramRegion_of_mem_diagramTriangleRegion_ne {τ : ℝ} {N : ℕ} {i j : Fin N}
    (hij : j ≠ i) {p : ℝ × ℝ} (hp : p ∈ diagramTriangleRegion τ N j) :
    p ∉ diagramRegion τ N i := by
  have hτ := pos_of_mem_diagramTriangleRegion hp
  rintro ⟨⟨_, hbR, hdL⟩, _⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · linarith [hp.2.2, hdL, filtrationNode_mono hτ.le N (Nat.succ_le_of_lt hlt)]
  · linarith [hp.1, hbR, filtrationNode_mono hτ.le N (Nat.succ_le_of_lt hgt)]

end DiagramRegions

/-! ### Diagram Betti sequence $\vec{v}(B)$ on families, multisets, and `PlanarDiagramSpace` -/

section DiagramBetti
variable {ι κ : Type*}

/-- Diagram Betti sequence $\vec{v}(B) \in \mathbb{R}^N$ counting off-diagonal points in $D_i$. -/
noncomputable def diagramBettiSequence (B : ι → ℝ × ℝ) (τMax : ℝ) (N : ℕ) :
    Fin N → ℝ := fun i ↦ (Nat.card {j : ι // (B j).1 ≠ (B j).2 ∧ B j ∈ diagramRegion τMax N i} : ℝ)
lemma diagramBettiSequence_def (B : ι → ℝ × ℝ) (τ : ℝ) (N : ℕ) :
    diagramBettiSequence B τ N =
      fun i ↦ (Nat.card {j : ι // (B j).1 ≠ (B j).2 ∧ B j ∈ diagramRegion τ N i} : ℝ) := rfl
lemma diagramBettiSequence_apply (B : ι → ℝ × ℝ) (τ : ℝ) (N : ℕ) (i : Fin N) :
    diagramBettiSequence B τ N i =
      (Nat.card {j : ι // (B j).1 ≠ (B j).2 ∧ B j ∈ diagramRegion τ N i} : ℝ) := rfl
lemma diagramBettiSequence_nonneg (B : ι → ℝ × ℝ) (τ : ℝ) (N : ℕ) (i : Fin N) :
    0 ≤ diagramBettiSequence B τ N i := Nat.cast_nonneg _
@[simp, grind =] lemma diagramBettiSequence_of_isEmpty [IsEmpty ι] (B : ι → ℝ × ℝ)
    (τ : ℝ) (N : ℕ) : diagramBettiSequence B τ N = 0 := by ext i; simp [diagramBettiSequence_apply]

/-- Diagram Betti sequence $\vec{v}(M) \in \mathbb{R}^N$ on a planar multiset $M$. -/
noncomputable def diagramBettiMultiset (M : Multiset (ℝ × ℝ)) (τMax : ℝ) (N : ℕ) (i : Fin N) :
    ℝ := ((@Multiset.filter (ℝ × ℝ) (fun p ↦ p.1 ≠ p.2 ∧ p ∈ diagramRegion τMax N i)
      (Classical.decPred _) M).card : ℝ)
lemma diagramBettiMultiset_apply (M : Multiset (ℝ × ℝ)) (τ : ℝ) (N : ℕ) (i : Fin N)
    [DecidablePred fun p : ℝ × ℝ ↦ p.1 ≠ p.2 ∧ p ∈ diagramRegion τ N i] :
    diagramBettiMultiset M τ N i =
      ((M.filter fun p ↦ p.1 ≠ p.2 ∧ p ∈ diagramRegion τ N i).card : ℝ) :=
  congrArg (fun inst ↦
    ((@Multiset.filter (ℝ × ℝ) (fun p ↦ p.1 ≠ p.2 ∧ p ∈ diagramRegion τ N i) inst M).card : ℝ))
    (Subsingleton.elim _ _)
@[simp, grind =] lemma diagramBettiMultiset_zero (τ : ℝ) (N : ℕ) :
    diagramBettiMultiset 0 τ N = 0 := by classical ext i; simp [diagramBettiMultiset_apply]
@[simp, grind =] lemma diagramBettiMultiset_add (M₁ M₂ : Multiset (ℝ × ℝ)) (τ : ℝ) (N : ℕ) :
    diagramBettiMultiset (M₁ + M₂) τ N =
      diagramBettiMultiset M₁ τ N + diagramBettiMultiset M₂ τ N := by
  classical ext i; simp [diagramBettiMultiset_apply, Multiset.filter_add, Nat.cast_add]
lemma diagramBettiMultiset_nonneg (M : Multiset (ℝ × ℝ)) (τ : ℝ) (N : ℕ) (i : Fin N) :
    0 ≤ diagramBettiMultiset M τ N i := by
  classical rw [diagramBettiMultiset_apply]; exact Nat.cast_nonneg _

/-- Evaluating `diagramBettiMultiset` on `offDiagMultiset B` recovers `diagramBettiSequence B`. -/
@[simp, grind =] theorem diagramBettiMultiset_offDiagMultiset [Fintype ι] (B : ι → ℝ × ℝ) (τ : ℝ)
    (N : ℕ) : diagramBettiMultiset (offDiagMultiset B) τ N = diagramBettiSequence B τ N := by
  classical
  ext i; rw [diagramBettiMultiset_apply, offDiagMultiset_def, Multiset.filter_filter,
    diagramBettiSequence_apply]
  have hcongr : Multiset.filter
      (fun p : ℝ × ℝ ↦ (p.1 ≠ p.2 ∧ p ∈ diagramRegion τ N i) ∧ p.1 ≠ p.2)
      (Finset.univ.val.map B) =
      Multiset.filter (fun p : ℝ × ℝ ↦ p.1 ≠ p.2 ∧ p ∈ diagramRegion τ N i)
        (Finset.univ.val.map B) :=
    Multiset.filter_congr fun _ _ ↦ and_iff_left_of_imp And.left
  let S := Finset.univ.filter fun j : ι ↦ (B j).1 ≠ (B j).2 ∧ B j ∈ diagramRegion τ N i
  rw [hcongr, Multiset.filter_map, Multiset.card_map, Nat.subtype_card S (fun j ↦ by simp [S])]
  rfl

/-- Quotient-invariant Betti sequence $\vec{v}(X) \in \mathbb{R}^N$ on `PlanarDiagramSpace`. -/
noncomputable def planarDiagramBettiSequence (X : PlanarDiagramSpace) (τMax : ℝ) (N : ℕ) :
    Fin N → ℝ :=
  diagramBettiMultiset X.offDiagMultiset τMax N
lemma planarDiagramBettiSequence_def (X : PlanarDiagramSpace) (τ : ℝ) (N : ℕ) :
    planarDiagramBettiSequence X τ N = diagramBettiMultiset X.offDiagMultiset τ N := rfl
lemma planarDiagramBettiSequence_nonneg (X : PlanarDiagramSpace) (τ : ℝ) (N : ℕ) (i : Fin N) :
    0 ≤ planarDiagramBettiSequence X τ N i := diagramBettiMultiset_nonneg X.offDiagMultiset τ N i

/-- On `PlanarDiagramSpace.ofFamily B`, `planarDiagramBettiSequence` agrees with
`diagramBettiSequence B`. -/
@[simp, grind =] theorem planarDiagramBettiSequence_ofFamily [Fintype ι] (B : ι → ℝ × ℝ) (τ : ℝ)
    (N : ℕ) :
    planarDiagramBettiSequence (PlanarDiagramSpace.ofFamily B) τ N =
      diagramBettiSequence B τ N := by
  rw [planarDiagramBettiSequence_def, PlanarDiagramSpace.offDiagMultiset_ofFamily,
    diagramBettiMultiset_offDiagMultiset]

/-- Bijective reindexing preserves `diagramBettiSequence`. -/
@[simp, grind =] theorem diagramBettiSequence_comp_equiv (B : ι → ℝ × ℝ)
    (e : κ ≃ ι) (τ : ℝ) (N : ℕ) :
    diagramBettiSequence (B ∘ e) τ N = diagramBettiSequence B τ N := by
  ext i
  rw [diagramBettiSequence_apply, diagramBettiSequence_apply]
  refine congrArg Nat.cast (Nat.card_congr
    { toFun := fun x ↦ ⟨e x.1, x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by simpa using y.2⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) })

/-- Disjoint-union additivity of `diagramBettiSequence` on finite index types. -/
theorem diagramBettiSequence_sumElim [Finite ι] [Finite κ] (B₁ : ι → ℝ × ℝ) (B₂ : κ → ℝ × ℝ)
    (τ : ℝ) (N : ℕ) : diagramBettiSequence (Sum.elim B₁ B₂) τ N =
      diagramBettiSequence B₁ τ N + diagramBettiSequence B₂ τ N := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  ext i; simp only [Pi.add_apply, diagramBettiSequence_apply, cast_card_subtype_eq_sum,
    Fintype.sum_sum_type]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun _ _ ↦ ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl))
    (Finset.sum_congr rfl fun _ _ ↦ ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl))

/-- Right diagonal padding leaves `diagramBettiSequence` unchanged. -/
theorem diagramBettiSequence_sumElim_diagonal_right (B : ι → ℝ × ℝ)
    {ΔK : κ → ℝ × ℝ} (hΔ : ∀ k : κ, ΔK k ∈ Set.diagonal ℝ) (τ : ℝ) (N : ℕ) :
    diagramBettiSequence (Sum.elim B ΔK) τ N = diagramBettiSequence B τ N := by
  ext i
  rw [diagramBettiSequence_apply, diagramBettiSequence_apply]
  refine congrArg Nat.cast (Nat.card_congr
    { toFun := fun x ↦ match hx : x.1 with
        | Sum.inl j => ⟨j, by simpa [hx] using x.2⟩
        | Sum.inr k => absurd (hΔ k) (by simpa [hx, Set.mem_diagonal_iff] using x.2.1)
      invFun := fun y ↦ ⟨Sum.inl y.1, y.2⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with j | k
        · rfl
        · exact absurd (hΔ k) hx.1
      right_inv := fun _ ↦ rfl })

/-- Two finite planar diagrams with equal off-diagonal multisets have identical Betti sequences. -/
theorem diagramBettiSequence_eq_of_offDiagMultiset_eq [Fintype ι] [Fintype κ] (B₁ : ι → ℝ × ℝ)
    (B₂ : κ → ℝ × ℝ) (h : offDiagMultiset B₁ = offDiagMultiset B₂) (τ : ℝ) (N : ℕ) :
    diagramBettiSequence B₁ τ N = diagramBettiSequence B₂ τ N := by
  rw [← diagramBettiMultiset_offDiagMultiset B₁, ← diagramBettiMultiset_offDiagMultiset B₂, h]

/-- When all off-diagonal points of $B$ satisfy $0 < b < d$ ($0 < \tau$), `diagramBettiSequence`
agrees with `barcodeBettiSequence`. -/
theorem diagramBettiSequence_eq_barcodeBettiSequence (B : ι → ℝ × ℝ) {τ : ℝ}
    (hτ : 0 < τ) (N : ℕ) (hB : ∀ j : ι, (B j).1 ≠ (B j).2 → 0 < (B j).1 ∧ (B j).1 < (B j).2) :
    diagramBettiSequence B τ N = barcodeBettiSequence B τ N := by
  ext i; rw [diagramBettiSequence_apply, barcodeBettiSequence_def]
  refine congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun j ↦ ?_))
  refine ⟨fun ⟨hne, hmem⟩ ↦ (mem_diagramRegion_iff_inter_nonempty_of_pos_of_lt hτ i (hB j hne).1
    (hB j hne).2).mp hmem, fun hinter ↦ ?_⟩
  have hbd := ((barInterval_inter_subintervalOpen_nonempty_iff hτ i (B j)).mp hinter).1
  exact ⟨hbd.ne, (mem_diagramRegion_iff_inter_nonempty_of_pos_of_lt hτ i (hB j hbd.ne).1 hbd).mpr
    hinter⟩

/-- When $B : \mathrm{Fin}\,N \to \mathbb{R} \times \mathbb{R}$ places $B(j) \in T_j$ for each $j$,
its Betti sequence equals $\langle 1, \dots, 1 \rangle$. -/
theorem diagramBettiSequence_eq_one_of_mem_diagramTriangleRegion {τ : ℝ} {N : ℕ}
    {B : Fin N → ℝ × ℝ} (hB : ∀ j : Fin N, B j ∈ diagramTriangleRegion τ N j) (i : Fin N) :
    diagramBettiSequence B τ N i = 1 := by
  classical
  rw [diagramBettiSequence_apply, cast_card_subtype_eq_sum, Finset.sum_eq_single i]
  · simp [((mem_diagramTriangleRegion_iff.mp (hB i)).2.1).ne,
      diagramTriangleRegion_subset_diagramRegion τ N i (hB i)]
  · intro j _ hji; simp [notMem_diagramRegion_of_mem_diagramTriangleRegion_ne hji (hB j)]
  · intro hi; exact absurd (Finset.mem_univ i) hi
end DiagramBetti

end Papers.arxiv_2109_09218
