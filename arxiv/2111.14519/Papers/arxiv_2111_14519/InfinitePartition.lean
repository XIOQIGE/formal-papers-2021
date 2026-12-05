module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Marta Kossaczká and Luděk Zajíček, "On the set of points
at which an increasing continuous singular function has a nonzero finite
derivative", arXiv:2111.14519v2 (2021-12-07), https://arxiv.org/abs/2111.14519v2.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Infinite Partitions of Open Intervals and Quadratic Step Bounds

Formalization of the infinite-partition definitions, ordering equivalence, and existence of an
infinite partition satisfying the quadratic step bound `(p_{z+1} - p_z) < min((p_z - a)^2,
(b - p_{z+1})^2)` from Section 2 of Marta Kossaczká and Luděk Zajíček, *On the set of points
at which an increasing continuous singular function has a nonzero finite derivative*
(`arXiv:2111.14519v2`, updated 2021-12-07; `main.tex`). All
results are proved in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsInfinitePartition`, `isInfinitePartition_def`, `isInfinitePartition_iff`,
  `IsInfinitePartition.subset_Ioo`, `IsInfinitePartition.accPt_eq`,
  `IsInfinitePartition.accPt_left`, `IsInfinitePartition.accPt_right`,
  `IsInfinitePartition.accPt_iff`, `IsInfinitePartition.lt`,
  `IsInfinitePartition.nonempty`, `IsInfinitePartition.bddBelow`,
  `IsInfinitePartition.bddAbove`, `IsInfinitePartition.isGLB`,
  `IsInfinitePartition.isLUB`, `IsInfinitePartition.sInf_eq`,
  `IsInfinitePartition.sSup_eq`.
- `IsPartitionOrdering`, `isPartitionOrdering_def`, `isPartitionOrdering_iff`,
  `isPartitionOrdering_iff_isGLB_isLUB`, `isPartitionOrdering_iff_tendsto`,
  `IsPartitionOrdering.strictMono`, `IsPartitionOrdering.range_eq`,
  `IsPartitionOrdering.bddBelow`, `IsPartitionOrdering.bddAbove`,
  `IsPartitionOrdering.sInf_eq`, `IsPartitionOrdering.sSup_eq`,
  `IsPartitionOrdering.nonempty`, `IsPartitionOrdering.isGLB`,
  `IsPartitionOrdering.isLUB`, `IsPartitionOrdering.lt`,
  `IsPartitionOrdering.mem_Ioo`, `IsPartitionOrdering.subset_Ioo`,
  `IsPartitionOrdering.tendsto_atBot`, `IsPartitionOrdering.tendsto_atTop`,
  `IsPartitionOrdering.exists_Ico_mem`, `IsPartitionOrdering.exists_Icc_mem`,
  `IsPartitionOrdering.eq_shift`.
- `isInfinitePartition_iff_exists_isPartitionOrdering`: equivalence between infinite
  partitions of `(a, b)` and existence of a strictly increasing bi-infinite ordering.
- `exists_partitionOrdering_sub_sq`, `exists_isInfinitePartition_sub_sq`: existence of
  an infinite partition of `(a, b)` satisfying the quadratic step inequality (Equation (1))
  for every ordering of `P`.

## Source correspondence

- `main.tex`, Section 2:
  `IsInfinitePartition`, `IsPartitionOrdering`, and
  `isInfinitePartition_iff_exists_isPartitionOrdering`.
- `main.tex`, Section 2, Equation (1):
  `exists_partitionOrdering_sub_sq` and `exists_isInfinitePartition_sub_sq`.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2111_14519

/-! ### 1. Infinite Partitions and Partition Orderings -/

/-- A subset `P ⊆ (a, b)` is an *infinite partition* of `(a, b)` if `a` and `b` are the only
accumulation points of `P` in `ℝ`. -/
def IsInfinitePartition (P : Set ℝ) (a b : ℝ) : Prop :=
  P ⊆ Set.Ioo a b ∧ {x : ℝ | AccPt x (𝓟 P)} = {a, b}

/-- Definitional equality for `IsInfinitePartition`. -/
theorem isInfinitePartition_def (P : Set ℝ) (a b : ℝ) :
    IsInfinitePartition P a b =
      (P ⊆ Set.Ioo a b ∧ {x : ℝ | AccPt x (𝓟 P)} = {a, b}) :=
  rfl

/-- Logical characterization of `IsInfinitePartition`. -/
@[simp, grind =]
theorem isInfinitePartition_iff {P : Set ℝ} {a b : ℝ} :
    IsInfinitePartition P a b ↔
      P ⊆ Set.Ioo a b ∧ {x : ℝ | AccPt x (𝓟 P)} = {a, b} :=
  Iff.rfl

/-- Every point of an infinite partition of `(a, b)` lies in `Set.Ioo a b`. -/
theorem IsInfinitePartition.subset_Ioo {P : Set ℝ} {a b : ℝ}
    (hP : IsInfinitePartition P a b) : P ⊆ Set.Ioo a b :=
  hP.1

/-- The set of accumulation points of an infinite partition of `(a, b)` is `{a, b}`. -/
theorem IsInfinitePartition.accPt_eq {P : Set ℝ} {a b : ℝ}
    (hP : IsInfinitePartition P a b) : {x : ℝ | AccPt x (𝓟 P)} = {a, b} :=
  hP.2

/-- A point `x : ℝ` is an accumulation point of an infinite partition `P` of `(a, b)` iff
`x = a ∨ x = b`. -/
theorem IsInfinitePartition.accPt_iff {P : Set ℝ} {a b x : ℝ}
    (hP : IsInfinitePartition P a b) : AccPt x (𝓟 P) ↔ x = a ∨ x = b := by
  have hx : x ∈ {y : ℝ | AccPt y (𝓟 P)} ↔ x ∈ ({a, b} : Set ℝ) := by rw [hP.accPt_eq]
  simpa using hx

/-- The left endpoint `a` is an accumulation point of any infinite partition of `(a, b)`. -/
theorem IsInfinitePartition.accPt_left {P : Set ℝ} {a b : ℝ}
    (hP : IsInfinitePartition P a b) : AccPt a (𝓟 P) :=
  hP.accPt_iff.mpr (Or.inl rfl)

/-- The right endpoint `b` is an accumulation point of any infinite partition of `(a, b)`. -/
theorem IsInfinitePartition.accPt_right {P : Set ℝ} {a b : ℝ}
    (hP : IsInfinitePartition P a b) : AccPt b (𝓟 P) :=
  hP.accPt_iff.mpr (Or.inr rfl)

/-- Any infinite partition of `(a, b)` is nonempty. -/
theorem IsInfinitePartition.nonempty {P : Set ℝ} {a b : ℝ}
    (hP : IsInfinitePartition P a b) : P.Nonempty := by
  obtain ⟨y, ⟨_, hyP⟩, _⟩ := accPt_iff_nhds.mp hP.accPt_left Set.univ univ_mem
  exact ⟨y, hyP⟩

/-- An infinite partition of `(a, b)` forces `a < b`. -/
theorem IsInfinitePartition.lt {P : Set ℝ} {a b : ℝ}
    (hP : IsInfinitePartition P a b) : a < b := by
  obtain ⟨y, hyP⟩ := hP.nonempty
  have hy := hP.subset_Ioo hyP
  exact hy.1.trans hy.2

/-- Any infinite partition of `(a, b)` is bounded below by `a`. -/
theorem IsInfinitePartition.bddBelow {P : Set ℝ} {a b : ℝ}
    (hP : IsInfinitePartition P a b) : BddBelow P :=
  ⟨a, fun _ hx ↦ (hP.subset_Ioo hx).1.le⟩

/-- Any infinite partition of `(a, b)` is bounded above by `b`. -/
theorem IsInfinitePartition.bddAbove {P : Set ℝ} {a b : ℝ}
    (hP : IsInfinitePartition P a b) : BddAbove P :=
  ⟨b, fun _ hx ↦ (hP.subset_Ioo hx).2.le⟩

/-- The left endpoint `a` is the greatest lower bound of any infinite partition of `(a, b)`. -/
theorem IsInfinitePartition.isGLB {P : Set ℝ} {a b : ℝ}
    (hP : IsInfinitePartition P a b) : IsGLB P a := by
  refine ⟨fun _ hx ↦ (hP.subset_Ioo hx).1.le, fun c hc ↦ ?_⟩
  by_contra! hac
  obtain ⟨y, ⟨hy_lt, hyP⟩, _⟩ :=
    accPt_iff_nhds.mp hP.accPt_left (Set.Iio c) (Iio_mem_nhds hac)
  exact absurd (hc hyP) (not_le_of_gt hy_lt)

/-- The right endpoint `b` is the least upper bound of any infinite partition of `(a, b)`. -/
theorem IsInfinitePartition.isLUB {P : Set ℝ} {a b : ℝ}
    (hP : IsInfinitePartition P a b) : IsLUB P b := by
  refine ⟨fun _ hx ↦ (hP.subset_Ioo hx).2.le, fun c hc ↦ ?_⟩
  by_contra! hcb
  obtain ⟨y, ⟨hy_gt, hyP⟩, _⟩ :=
    accPt_iff_nhds.mp hP.accPt_right (Set.Ioi c) (Ioi_mem_nhds hcb)
  exact absurd (hc hyP) (not_le_of_gt hy_gt)

/-- The infimum `sInf P` of an infinite partition of `(a, b)` equals `a`. -/
theorem IsInfinitePartition.sInf_eq {P : Set ℝ} {a b : ℝ}
    (hP : IsInfinitePartition P a b) : sInf P = a :=
  hP.isGLB.csInf_eq hP.nonempty

/-- The supremum `sSup P` of an infinite partition of `(a, b)` equals `b`. -/
theorem IsInfinitePartition.sSup_eq {P : Set ℝ} {a b : ℝ}
    (hP : IsInfinitePartition P a b) : sSup P = b :=
  hP.isLUB.csSup_eq hP.nonempty

/-- A strictly increasing sequence `p : ℤ → ℝ` is an *ordering* of an infinite partition `P` of
`(a, b)` if `Set.range p = P` and `P` is bounded below and above with `sInf P = a` and
`sSup P = b`. -/
def IsPartitionOrdering (p : ℤ → ℝ) (P : Set ℝ) (a b : ℝ) : Prop :=
  StrictMono p ∧ Set.range p = P ∧ BddBelow P ∧ BddAbove P ∧ sInf P = a ∧ sSup P = b

/-- Definitional equality for `IsPartitionOrdering`. -/
theorem isPartitionOrdering_def (p : ℤ → ℝ) (P : Set ℝ) (a b : ℝ) :
    IsPartitionOrdering p P a b =
      (StrictMono p ∧ Set.range p = P ∧ BddBelow P ∧ BddAbove P ∧ sInf P = a ∧ sSup P = b) :=
  rfl

/-- Logical characterization of `IsPartitionOrdering`. -/
@[simp, grind =]
theorem isPartitionOrdering_iff {p : ℤ → ℝ} {P : Set ℝ} {a b : ℝ} :
    IsPartitionOrdering p P a b ↔
      StrictMono p ∧ Set.range p = P ∧ BddBelow P ∧ BddAbove P ∧ sInf P = a ∧ sSup P = b :=
  Iff.rfl

/-- Any partition ordering is strictly increasing. -/
theorem IsPartitionOrdering.strictMono {p : ℤ → ℝ} {P : Set ℝ} {a b : ℝ}
    (hp : IsPartitionOrdering p P a b) : StrictMono p :=
  hp.1

/-- The range of a partition ordering of `P` equals `P`. -/
theorem IsPartitionOrdering.range_eq {p : ℤ → ℝ} {P : Set ℝ} {a b : ℝ}
    (hp : IsPartitionOrdering p P a b) : Set.range p = P :=
  hp.2.1

/-- The underlying set `P` of a partition ordering is bounded below. -/
theorem IsPartitionOrdering.bddBelow {p : ℤ → ℝ} {P : Set ℝ} {a b : ℝ}
    (hp : IsPartitionOrdering p P a b) : BddBelow P :=
  hp.2.2.1

/-- The underlying set `P` of a partition ordering is bounded above. -/
theorem IsPartitionOrdering.bddAbove {p : ℤ → ℝ} {P : Set ℝ} {a b : ℝ}
    (hp : IsPartitionOrdering p P a b) : BddAbove P :=
  hp.2.2.2.1

/-- The infimum of `P` for a partition ordering on `(a, b)` equals `a`. -/
theorem IsPartitionOrdering.sInf_eq {p : ℤ → ℝ} {P : Set ℝ} {a b : ℝ}
    (hp : IsPartitionOrdering p P a b) : sInf P = a :=
  hp.2.2.2.2.1

/-- The supremum of `P` for a partition ordering on `(a, b)` equals `b`. -/
theorem IsPartitionOrdering.sSup_eq {p : ℤ → ℝ} {P : Set ℝ} {a b : ℝ}
    (hp : IsPartitionOrdering p P a b) : sSup P = b :=
  hp.2.2.2.2.2

/-- The underlying set `P` of any partition ordering is nonempty. -/
theorem IsPartitionOrdering.nonempty {p : ℤ → ℝ} {P : Set ℝ} {a b : ℝ}
    (hp : IsPartitionOrdering p P a b) : P.Nonempty :=
  ⟨p 0, hp.range_eq ▸ ⟨0, rfl⟩⟩

/-- The left endpoint `a` is the greatest lower bound of `P`. -/
theorem IsPartitionOrdering.isGLB {p : ℤ → ℝ} {P : Set ℝ} {a b : ℝ}
    (hp : IsPartitionOrdering p P a b) : IsGLB P a :=
  hp.sInf_eq ▸ isGLB_csInf hp.nonempty hp.bddBelow

/-- The right endpoint `b` is the least upper bound of `P`. -/
theorem IsPartitionOrdering.isLUB {p : ℤ → ℝ} {P : Set ℝ} {a b : ℝ}
    (hp : IsPartitionOrdering p P a b) : IsLUB P b :=
  hp.sSup_eq ▸ isLUB_csSup hp.nonempty hp.bddAbove

/-- Characterization of `IsPartitionOrdering` via `IsGLB` and `IsLUB`. -/
theorem isPartitionOrdering_iff_isGLB_isLUB {p : ℤ → ℝ} {P : Set ℝ} {a b : ℝ} :
    IsPartitionOrdering p P a b ↔ StrictMono p ∧ Set.range p = P ∧ IsGLB P a ∧ IsLUB P b := by
  refine ⟨fun hp ↦ ⟨hp.strictMono, hp.range_eq, hp.isGLB, hp.isLUB⟩, ?_⟩
  rintro ⟨hm, hr, hglb, hlub⟩
  have hne : P.Nonempty := ⟨p 0, hr ▸ ⟨0, rfl⟩⟩
  exact ⟨hm, hr, ⟨a, hglb.1⟩, ⟨b, hlub.1⟩, hglb.csInf_eq hne, hlub.csSup_eq hne⟩

/-- Every term `p z` of a partition ordering on `(a, b)` belongs to the open interval `(a, b)`. -/
theorem IsPartitionOrdering.mem_Ioo {p : ℤ → ℝ} {P : Set ℝ} {a b : ℝ}
    (hp : IsPartitionOrdering p P a b) (z : ℤ) : p z ∈ Set.Ioo a b := by
  have h1 : p (z - 1) ∈ P := hp.range_eq ▸ ⟨z - 1, rfl⟩
  have h2 : p (z + 1) ∈ P := hp.range_eq ▸ ⟨z + 1, rfl⟩
  exact ⟨(hp.isGLB.1 h1).trans_lt (hp.strictMono (sub_one_lt z)),
    (hp.strictMono (lt_add_one z)).trans_le (hp.isLUB.1 h2)⟩

/-- Every element of `P` lies in `Set.Ioo a b` when `P` admits a partition ordering on `(a, b)`. -/
theorem IsPartitionOrdering.subset_Ioo {p : ℤ → ℝ} {P : Set ℝ} {a b : ℝ}
    (hp : IsPartitionOrdering p P a b) : P ⊆ Set.Ioo a b := by
  intro x hx
  rw [← hp.range_eq] at hx
  obtain ⟨z, rfl⟩ := hx
  exact hp.mem_Ioo z

/-- Any partition ordering on `(a, b)` forces `a < b`. -/
theorem IsPartitionOrdering.lt {p : ℤ → ℝ} {P : Set ℝ} {a b : ℝ}
    (hp : IsPartitionOrdering p P a b) : a < b :=
  (hp.mem_Ioo 0).1.trans (hp.mem_Ioo 0).2

/-- A partition ordering on `(a, b)` converges to `a` as `z → -∞`. -/
theorem IsPartitionOrdering.tendsto_atBot {p : ℤ → ℝ} {P : Set ℝ} {a b : ℝ}
    (hp : IsPartitionOrdering p P a b) : Tendsto p atBot (𝓝 a) :=
  tendsto_atBot_isGLB hp.strictMono.monotone (hp.range_eq.symm ▸ hp.isGLB)

/-- A partition ordering on `(a, b)` converges to `b` as `z → +∞`. -/
theorem IsPartitionOrdering.tendsto_atTop {p : ℤ → ℝ} {P : Set ℝ} {a b : ℝ}
    (hp : IsPartitionOrdering p P a b) : Tendsto p atTop (𝓝 b) :=
  tendsto_atTop_isLUB hp.strictMono.monotone (hp.range_eq.symm ▸ hp.isLUB)

/-- Characterization of `IsPartitionOrdering` via bilateral endpoint limits `atBot` and `atTop`. -/
theorem isPartitionOrdering_iff_tendsto {p : ℤ → ℝ} {P : Set ℝ} {a b : ℝ} :
    IsPartitionOrdering p P a b ↔
      StrictMono p ∧ Set.range p = P ∧ Tendsto p atBot (𝓝 a) ∧ Tendsto p atTop (𝓝 b) := by
  rw [isPartitionOrdering_iff_isGLB_isLUB]
  refine ⟨fun ⟨hm, hr, hglb, hlub⟩ ↦ ⟨hm, hr,
      tendsto_atBot_isGLB hm.monotone (hr.symm ▸ hglb),
      tendsto_atTop_isLUB hm.monotone (hr.symm ▸ hlub)⟩, ?_⟩
  rintro ⟨hm, hr, hbot, htop⟩
  refine ⟨hm, hr, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro y hy
      rw [← hr] at hy
      obtain ⟨z, rfl⟩ := hy
      exact le_of_tendsto hbot ((eventually_le_atBot z).mono fun _ hw ↦ hm.monotone hw)
    · intro c hc
      exact ge_of_tendsto hbot (Eventually.of_forall fun z ↦ hc (hr ▸ ⟨z, rfl⟩))
  · refine ⟨?_, ?_⟩
    · intro y hy
      rw [← hr] at hy
      obtain ⟨z, rfl⟩ := hy
      exact ge_of_tendsto htop ((eventually_ge_atTop z).mono fun _ hw ↦ hm.monotone hw)
    · intro c hc
      exact le_of_tendsto htop (Eventually.of_forall fun z ↦ hc (hr ▸ ⟨z, rfl⟩))

/-- Every point `x ∈ (a, b)` lies in a unique half-open mesh interval `[p z, p (z + 1))`. -/
theorem IsPartitionOrdering.exists_Ico_mem {p : ℤ → ℝ} {P : Set ℝ} {a b : ℝ}
    (hp : IsPartitionOrdering p P a b) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    ∃ z : ℤ, p z ≤ x ∧ x < p (z + 1) := by
  obtain ⟨z₁, hz₁⟩ := eventually_atBot.mp (hp.tendsto_atBot (Iio_mem_nhds hx.1))
  obtain ⟨z₂, hz₂⟩ := eventually_atTop.mp (hp.tendsto_atTop (Ioi_mem_nhds hx.2))
  have hz₁_lt : p z₁ < x := hz₁ z₁ le_rfl
  have hz₂_gt : x < p z₂ := hz₂ z₂ le_rfl
  have hz₁₂ : z₁ < z₂ := hp.strictMono.lt_iff_lt.mp (hz₁_lt.trans hz₂_gt)
  let S : Finset ℤ := (Finset.Icc z₁ z₂).filter (fun z ↦ p z ≤ x)
  have hSne : S.Nonempty :=
    ⟨z₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz₁₂.le⟩, hz₁_lt.le⟩⟩
  let z₀ : ℤ := S.max' hSne
  have hz₀_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
  obtain ⟨hz₀_lo, hz₀_hi⟩ := Finset.mem_Icc.mp hz₀_mem.1
  have hz₀_lt_z₂ : z₀ < z₂ :=
    lt_of_le_of_ne hz₀_hi fun heq ↦ absurd (heq ▸ hz₀_mem.2) (not_le_of_gt hz₂_gt)
  refine ⟨z₀, hz₀_mem.2, ?_⟩
  by_contra! hle
  have hmem_succ : z₀ + 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩
  have := Finset.le_max' S (z₀ + 1) hmem_succ
  omega

/-- Every point `x ∈ (a, b)` lies in some closed mesh interval `[p z, p (z + 1)]`. -/
theorem IsPartitionOrdering.exists_Icc_mem {p : ℤ → ℝ} {P : Set ℝ} {a b : ℝ}
    (hp : IsPartitionOrdering p P a b) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    ∃ z : ℤ, x ∈ Set.Icc (p z) (p (z + 1)) := by
  obtain ⟨z, hz₁, hz₂⟩ := hp.exists_Ico_mem hx
  exact ⟨z, hz₁, hz₂.le⟩

/-- Any two partition orderings `p`, `q` of the same infinite partition `P` differ by an integer
index shift. -/
theorem IsPartitionOrdering.eq_shift {p q : ℤ → ℝ} {P : Set ℝ} {a b : ℝ}
    (hp : IsPartitionOrdering p P a b) (hq : IsPartitionOrdering q P a b) :
    ∃ k : ℤ, ∀ z : ℤ, p z = q (z + k) := by
  have h0 : p 0 ∈ Set.range q := by rw [hq.range_eq, ← hp.range_eq]; exact ⟨0, rfl⟩
  obtain ⟨k, hk⟩ := h0
  have hstep_fwd : ∀ z : ℤ, p z = q (z + k) → p (z + 1) = q (z + 1 + k) := by
    intro z hz
    obtain ⟨m, hm⟩ : p (z + 1) ∈ Set.range q := by
      rw [hq.range_eq, ← hp.range_eq]; exact ⟨z + 1, rfl⟩
    have hqm : z + k < m := hq.strictMono.lt_iff_lt.mp <| by
      rw [← hz, hm]; exact hp.strictMono (lt_add_one z)
    have hle1 : q (z + 1 + k) ≤ p (z + 1) := by
      rw [← hm]; exact hq.strictMono.monotone (by omega)
    obtain ⟨n, hn⟩ : q (z + 1 + k) ∈ Set.range p := by
      rw [hp.range_eq, ← hq.range_eq]; exact ⟨z + 1 + k, rfl⟩
    have hpn : z < n := hp.strictMono.lt_iff_lt.mp <| by
      rw [hz, hn]; exact hq.strictMono (by omega)
    have hle2 : p (z + 1) ≤ q (z + 1 + k) := by
      rw [← hn]; exact hp.strictMono.monotone (by omega)
    exact le_antisymm hle2 hle1
  have hstep_bwd : ∀ z : ℤ, p z = q (z + k) → p (z - 1) = q (z - 1 + k) := by
    intro z hz
    obtain ⟨m, hm⟩ : p (z - 1) ∈ Set.range q := by
      rw [hq.range_eq, ← hp.range_eq]; exact ⟨z - 1, rfl⟩
    have hqm : m < z + k := hq.strictMono.lt_iff_lt.mp <| by
      rw [← hz, hm]; exact hp.strictMono (sub_one_lt z)
    have hle1 : p (z - 1) ≤ q (z - 1 + k) := by
      rw [← hm]; exact hq.strictMono.monotone (by omega)
    obtain ⟨n, hn⟩ : q (z - 1 + k) ∈ Set.range p := by
      rw [hp.range_eq, ← hq.range_eq]; exact ⟨z - 1 + k, rfl⟩
    have hpn : n < z := hp.strictMono.lt_iff_lt.mp <| by
      rw [hz, hn]; exact hq.strictMono (by omega)
    have hle2 : q (z - 1 + k) ≤ p (z - 1) := by
      rw [← hn]; exact hp.strictMono.monotone (by omega)
    exact le_antisymm hle1 hle2
  refine ⟨k, fun z ↦ ?_⟩
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · induction n with
    | zero => simpa using hk.symm
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one]
      exact hstep_fwd (n : ℤ) ih
  · induction n with
    | zero => simpa using hk.symm
    | succ n ih =>
      rw [show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by omega]
      exact hstep_bwd (-(n : ℤ)) ih

/-! ### 2. Equivalence Between Infinite Partitions and Orderings -/

private lemma accPt_range_of_tendsto_atBot {p : ℤ → ℝ} {a : ℝ}
    (hbot : Tendsto p atBot (𝓝 a)) (hgt : ∀ z : ℤ, a < p z) :
    AccPt a (𝓟 (Set.range p)) := by
  refine accPt_iff_nhds.mpr fun U hU ↦ ?_
  obtain ⟨z, hz⟩ := eventually_atBot.mp (hbot hU)
  exact ⟨p z, ⟨hz z le_rfl, z, rfl⟩, (hgt z).ne'⟩

private lemma accPt_range_of_tendsto_atTop {p : ℤ → ℝ} {b : ℝ}
    (htop : Tendsto p atTop (𝓝 b)) (hlt : ∀ z : ℤ, p z < b) :
    AccPt b (𝓟 (Set.range p)) := by
  refine accPt_iff_nhds.mpr fun U hU ↦ ?_
  obtain ⟨z, hz⟩ := eventually_atTop.mp (htop hU)
  exact ⟨p z, ⟨hz z le_rfl, z, rfl⟩, (hlt z).ne⟩

private lemma isInfinitePartition_of_isPartitionOrdering {p : ℤ → ℝ} {P : Set ℝ} {a b : ℝ}
    (hp : IsPartitionOrdering p P a b) : IsInfinitePartition P a b := by
  refine ⟨hp.subset_Ioo, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    by_contra! hne
    rcases lt_trichotomy x a with hxa | rfl | hax
    · obtain ⟨y, ⟨hy_lt, hyP⟩, _⟩ := accPt_iff_nhds.mp hx (Set.Iio a) (Iio_mem_nhds hxa)
      exact absurd (hp.subset_Ioo hyP).1 (not_lt_of_gt hy_lt)
    · exact absurd rfl hne.1
    · rcases lt_trichotomy x b with hxb | rfl | hbx
      · obtain ⟨z₁, hz₁⟩ := eventually_atBot.mp (hp.tendsto_atBot (Iio_mem_nhds hax))
        obtain ⟨z₂, hz₂⟩ := eventually_atTop.mp (hp.tendsto_atTop (Ioi_mem_nhds hxb))
        let T : Finset ℝ := ((Finset.Icc z₁ z₂).image p).erase x
        let U : Set ℝ := Set.Ioo (p z₁) (p z₂) \ (T : Set ℝ)
        have hU_open : IsOpen U := isOpen_Ioo.sdiff T.finite_toSet.isClosed
        have hxU : x ∈ U := ⟨⟨hz₁ z₁ le_rfl, hz₂ z₂ le_rfl⟩, Finset.notMem_erase x _⟩
        obtain ⟨y, ⟨hyU, hyP⟩, hyx⟩ := accPt_iff_nhds.mp hx U (hU_open.mem_nhds hxU)
        rw [← hp.range_eq] at hyP
        obtain ⟨z, rfl⟩ := hyP
        have hz_lo : z₁ < z := hp.strictMono.lt_iff_lt.mp hyU.1.1
        have hz_hi : z < z₂ := hp.strictMono.lt_iff_lt.mp hyU.1.2
        have hz_mem : p z ∈ T := Finset.mem_erase.mpr
          ⟨hyx, Finset.mem_image.mpr ⟨z, Finset.mem_Icc.mpr ⟨hz_lo.le, hz_hi.le⟩, rfl⟩⟩
        exact hyU.2 hz_mem
      · exact absurd rfl hne.2
      · obtain ⟨y, ⟨hy_gt, hyP⟩, _⟩ := accPt_iff_nhds.mp hx (Set.Ioi b) (Ioi_mem_nhds hbx)
        exact absurd (hp.subset_Ioo hyP).2 (not_lt_of_gt hy_gt)
  · rintro (rfl | rfl)
    · rw [← hp.range_eq]
      exact accPt_range_of_tendsto_atBot hp.tendsto_atBot fun z ↦ (hp.mem_Ioo z).1
    · rw [← hp.range_eq]
      exact accPt_range_of_tendsto_atTop hp.tendsto_atTop fun z ↦ (hp.mem_Ioo z).2

private lemma finite_inter_Icc_of_isInfinitePartition {P : Set ℝ} {a b c d : ℝ}
    (hP : IsInfinitePartition P a b) (hac : a < c) (hdb : d < b) :
    (P ∩ Set.Icc c d).Finite := by
  by_contra hinf
  obtain ⟨x, hx_Icc, hx_acc⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc Set.inter_subset_right
  have hxP_acc : AccPt x (𝓟 P) := hx_acc.mono (principal_mono.2 Set.inter_subset_left)
  rcases hP.accPt_iff.mp hxP_acc with rfl | rfl
  · exact absurd hx_Icc.1 (not_le_of_gt hac)
  · exact absurd hx_Icc.2 (not_le_of_gt hdb)

/-- A subset `P ⊆ (a, b)` is an infinite partition of `(a, b)` if and only if there exists a
partition ordering `p : ℤ → ℝ` of `P` on `(a, b)`. -/
theorem isInfinitePartition_iff_exists_isPartitionOrdering {P : Set ℝ} {a b : ℝ} (hab : a < b) :
    IsInfinitePartition P a b ↔ ∃ p : ℤ → ℝ, IsPartitionOrdering p P a b := by
  refine ⟨fun hP ↦ ?_, fun ⟨_, hp⟩ ↦ isInfinitePartition_of_isPartitionOrdering hp⟩
  obtain ⟨x₀, ⟨_, hx₀P⟩, _⟩ := accPt_iff_nhds.mp hP.accPt_left (Set.Iio b) (Iio_mem_nhds hab)
  have hnext : ∀ x ∈ P, ∃ y ∈ P, x < y ∧ ∀ w ∈ P, x < w → y ≤ w := by
    intro x hxP
    have hx_Ioo := hP.subset_Ioo hxP
    obtain ⟨y₀, ⟨hy₀_gt, hy₀P⟩, _⟩ :=
      accPt_iff_nhds.mp hP.accPt_right (Set.Ioi x) (Ioi_mem_nhds hx_Ioo.2)
    have hS_fin : (P ∩ Set.Ioc x y₀).Finite :=
      (finite_inter_Icc_of_isInfinitePartition hP hx_Ioo.1 (hP.subset_Ioo hy₀P).2).subset
        fun _ ⟨hwP, hwx, hwy⟩ ↦ ⟨hwP, hwx.le, hwy⟩
    have hS_ne : hS_fin.toFinset.Nonempty :=
      ⟨y₀, hS_fin.mem_toFinset.mpr ⟨hy₀P, hy₀_gt, le_rfl⟩⟩
    let y : ℝ := hS_fin.toFinset.min' hS_ne
    obtain ⟨hyP, hxy, hy_le⟩ := hS_fin.mem_toFinset.mp (Finset.min'_mem _ hS_ne)
    refine ⟨y, hyP, hxy, fun w hwP hxw ↦ ?_⟩
    by_cases hwy₀ : w ≤ y₀
    · exact Finset.min'_le _ _ (hS_fin.mem_toFinset.mpr ⟨hwP, hxw, hwy₀⟩)
    · exact hy_le.trans (le_of_not_ge hwy₀)
  have hprev : ∀ x ∈ P, ∃ y ∈ P, y < x ∧ ∀ w ∈ P, w < x → w ≤ y := by
    intro x hxP
    have hx_Ioo := hP.subset_Ioo hxP
    obtain ⟨y₀, ⟨hy₀_lt, hy₀P⟩, _⟩ :=
      accPt_iff_nhds.mp hP.accPt_left (Set.Iio x) (Iio_mem_nhds hx_Ioo.1)
    have hS_fin : (P ∩ Set.Ico y₀ x).Finite :=
      (finite_inter_Icc_of_isInfinitePartition hP (hP.subset_Ioo hy₀P).1 hx_Ioo.2).subset
        fun _ ⟨hwP, hwy, hwx⟩ ↦ ⟨hwP, hwy, hwx.le⟩
    have hS_ne : hS_fin.toFinset.Nonempty :=
      ⟨y₀, hS_fin.mem_toFinset.mpr ⟨hy₀P, le_rfl, hy₀_lt⟩⟩
    let y : ℝ := hS_fin.toFinset.max' hS_ne
    obtain ⟨hyP, hy_le, hyx⟩ := hS_fin.mem_toFinset.mp (Finset.max'_mem _ hS_ne)
    refine ⟨y, hyP, hyx, fun w hwP hwx ↦ ?_⟩
    by_cases hwy₀ : y₀ ≤ w
    · exact Finset.le_max' _ _ (hS_fin.mem_toFinset.mpr ⟨hwP, hwy₀, hwx⟩)
    · exact (le_of_not_ge hwy₀).trans hy_le
  classical
  let nextP (x : P) : P :=
    ⟨Classical.choose (hnext x.1 x.2), (Classical.choose_spec (hnext x.1 x.2)).1⟩
  have hnext_gt (x : P) : x.1 < (nextP x).1 :=
    (Classical.choose_spec (hnext x.1 x.2)).2.1
  have hnext_min (x : P) : ∀ w ∈ P, x.1 < w → (nextP x).1 ≤ w :=
    (Classical.choose_spec (hnext x.1 x.2)).2.2
  let prevP (x : P) : P :=
    ⟨Classical.choose (hprev x.1 x.2), (Classical.choose_spec (hprev x.1 x.2)).1⟩
  have hprev_lt (x : P) : (prevP x).1 < x.1 :=
    (Classical.choose_spec (hprev x.1 x.2)).2.1
  have hprev_max (x : P) : ∀ w ∈ P, w < x.1 → w ≤ (prevP x).1 :=
    (Classical.choose_spec (hprev x.1 x.2)).2.2
  let base : P := ⟨x₀, hx₀P⟩
  let pSub : ℤ → P
    | Int.ofNat n => Nat.iterate nextP n base
    | Int.negSucc n => Nat.iterate prevP (n + 1) base
  let p (z : ℤ) : ℝ := (pSub z).1
  have hp_succ (z : ℤ) : p z < p (z + 1) := by
    cases z with
    | ofNat n =>
      change (nextP^[n] base).1 < (nextP^[n + 1] base).1
      rw [Function.iterate_succ_apply']
      exact hnext_gt _
    | negSucc n =>
      cases n with
      | zero =>
        change (prevP^[1] base).1 < base.1
        rw [Function.iterate_one]
        exact hprev_lt base
      | succ n =>
        change (prevP^[n + 2] base).1 < (prevP^[n + 1] base).1
        rw [Function.iterate_succ_apply']
        exact hprev_lt _
  have hp_mono : StrictMono p := strictMono_int_of_lt_succ hp_succ
  have hp_range : Set.range p = P := by
    ext y
    refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ (pSub z).2, fun hyP ↦ ?_⟩
    rcases lt_trichotomy y x₀ with hyx₀ | rfl | hx₀y
    · have hF_fin : (P ∩ Set.Icc y x₀).Finite :=
        finite_inter_Icc_of_isInfinitePartition hP (hP.subset_Ioo hyP).1 (hP.subset_Ioo hx₀P).2
      let N : ℕ := hF_fin.toFinset.card
      have hlt_ex : ∃ n : ℕ, p (-(n : ℤ)) < y := by
        by_contra! hge
        let img : Finset ℝ := (Finset.range (N + 1)).image fun k : ℕ ↦ p (-(k : ℤ))
        have himg_sub : img ⊆ hF_fin.toFinset := by
          intro r hr
          obtain ⟨k, hk_lt, rfl⟩ := Finset.mem_image.mp hr
          refine hF_fin.mem_toFinset.mpr ⟨(pSub (-(k : ℤ))).2, hge k, ?_⟩
          exact hp_mono.monotone (by omega : -(k : ℤ) ≤ 0)
        have hinj : Set.InjOn (fun k : ℕ ↦ p (-(k : ℤ))) (Finset.range (N + 1)) :=
          fun k₁ _ k₂ _ heq ↦ by have := hp_mono.injective heq; omega
        have hcard : img.card = N + 1 :=
          (Finset.card_image_of_injOn hinj).trans (Finset.card_range (N + 1))
        have hle_card := Finset.card_le_card himg_sub
        omega
      let n : ℕ := Nat.find hlt_ex
      have hn_lt : p (-(n : ℤ)) < y := Nat.find_spec hlt_ex
      have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0] at hn_lt
        exact absurd hn_lt (not_lt_of_gt hyx₀)
      obtain ⟨m, hm_succ⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      have hm_le : y ≤ p (-(m : ℤ)) :=
        not_lt.mp (Nat.find_min hlt_ex (by change m < n; rw [hm_succ]; exact Nat.lt_succ_self m))
      rcases eq_or_lt_of_le hm_le with rfl | hy_lt_pm
      · exact ⟨-(m : ℤ), rfl⟩
      · have hm_eq : p (-((m + 1 : ℕ) : ℤ)) = (prevP (pSub (-(m : ℤ)))).1 := by
          cases m with
          | zero =>
            change (prevP^[1] base).1 = (prevP base).1
            rw [Function.iterate_one]
          | succ m =>
            change (prevP^[m + 2] base).1 = (prevP (prevP^[m + 1] base)).1
            rw [Function.iterate_succ_apply']
        have hmax := hprev_max (pSub (-(m : ℤ))) y hyP hy_lt_pm
        rw [← hm_eq] at hmax
        rw [hm_succ] at hn_lt
        exact absurd (hn_lt.trans_le hmax) (lt_irrefl _)
    · exact ⟨0, rfl⟩
    · have hF_fin : (P ∩ Set.Icc x₀ y).Finite :=
        finite_inter_Icc_of_isInfinitePartition hP (hP.subset_Ioo hx₀P).1 (hP.subset_Ioo hyP).2
      let N : ℕ := hF_fin.toFinset.card
      have hgt_ex : ∃ n : ℕ, y < p (n : ℤ) := by
        by_contra! hle
        let img : Finset ℝ := (Finset.range (N + 1)).image fun k : ℕ ↦ p (k : ℤ)
        have himg_sub : img ⊆ hF_fin.toFinset := by
          intro r hr
          obtain ⟨k, hk_lt, rfl⟩ := Finset.mem_image.mp hr
          refine hF_fin.mem_toFinset.mpr ⟨(pSub (k : ℤ)).2, ?_, hle k⟩
          exact hp_mono.monotone (by omega : (0 : ℤ) ≤ k)
        have hinj : Set.InjOn (fun k : ℕ ↦ p (k : ℤ)) (Finset.range (N + 1)) :=
          fun k₁ _ k₂ _ heq ↦ by
            dsimp only at heq
            exact Int.ofNat.inj (hp_mono.injective heq)
        have hcard : img.card = N + 1 :=
          (Finset.card_image_of_injOn hinj).trans (Finset.card_range (N + 1))
        have hle_card := Finset.card_le_card himg_sub
        omega
      let n : ℕ := Nat.find hgt_ex
      have hn_gt : y < p (n : ℤ) := Nat.find_spec hgt_ex
      have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0] at hn_gt
        exact absurd hn_gt (not_lt_of_gt hx₀y)
      obtain ⟨m, hm_succ⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      have hm_le : p (m : ℤ) ≤ y :=
        not_lt.mp (Nat.find_min hgt_ex (by change m < n; rw [hm_succ]; exact Nat.lt_succ_self m))
      rcases eq_or_lt_of_le hm_le with rfl | hpm_lt_y
      · exact ⟨(m : ℤ), rfl⟩
      · have hm_eq : p ((m + 1 : ℕ) : ℤ) = (nextP (pSub (m : ℤ))).1 := by
          change (nextP^[m + 1] base).1 = (nextP (nextP^[m] base)).1
          rw [Function.iterate_succ_apply']
        have hmin := hnext_min (pSub (m : ℤ)) y hyP hpm_lt_y
        rw [← hm_eq] at hmin
        rw [hm_succ] at hn_gt
        exact absurd (hmin.trans_lt hn_gt) (lt_irrefl _)
  exact ⟨p, isPartitionOrdering_iff_isGLB_isLUB.mpr ⟨hp_mono, hp_range, hP.isGLB, hP.isLUB⟩⟩

/-! ### 3. Existence of Infinite Partitions with the Quadratic Step Bound -/

private noncomputable def unitPartitionSeq (z : ℤ) : ℝ :=
  if 0 ≤ z then 1 - 1 / ((z : ℝ) + 2) else 1 / (2 - (z : ℝ))

private lemma unitPartitionSeq_lt_succ (z : ℤ) :
    unitPartitionSeq z < unitPartitionSeq (z + 1) := by
  by_cases hz : 0 ≤ z
  · have hz1 : 0 ≤ z + 1 := by omega
    simp only [unitPartitionSeq, hz, ↓reduceIte, hz1]
    have hpos : (0 : ℝ) < (z : ℝ) + 2 := by positivity
    have hlt : (z : ℝ) + 2 < ((z + 1 : ℤ) : ℝ) + 2 := by push_cast; linarith
    have hinv : 1 / (((z + 1 : ℤ) : ℝ) + 2) < 1 / ((z : ℝ) + 2) :=
      one_div_lt_one_div_of_lt hpos hlt
    linarith
  · by_cases hz1 : z = -1
    · subst hz1
      norm_num [unitPartitionSeq]
    · have hz_lt : ¬ 0 ≤ z := hz
      have hz1_lt : ¬ 0 ≤ z + 1 := by omega
      simp only [unitPartitionSeq, hz_lt, ↓reduceIte, hz1_lt]
      have hpos : (0 : ℝ) < 2 - ((z + 1 : ℤ) : ℝ) := by
        have : (z : ℝ) + 1 ≤ -1 := by exact_mod_cast (by omega : z + 1 ≤ -1)
        push_cast; linarith
      have hlt : 2 - ((z + 1 : ℤ) : ℝ) < 2 - (z : ℝ) := by push_cast; linarith
      exact one_div_lt_one_div_of_lt hpos hlt

private lemma strictMono_unitPartitionSeq : StrictMono unitPartitionSeq :=
  strictMono_int_of_lt_succ unitPartitionSeq_lt_succ

private lemma unitPartitionSeq_mem_Ioo (z : ℤ) : unitPartitionSeq z ∈ Set.Ioo (0 : ℝ) 1 := by
  by_cases hz : 0 ≤ z
  · simp only [unitPartitionSeq, hz, ↓reduceIte, Set.mem_Ioo]
    have hge : (2 : ℝ) ≤ (z : ℝ) + 2 := by
      have : (0 : ℝ) ≤ (z : ℝ) := Int.cast_nonneg hz
      linarith
    have hpos : (0 : ℝ) < (z : ℝ) + 2 := by linarith
    have hle : 1 / ((z : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hge
    have hdiv_pos : 0 < 1 / ((z : ℝ) + 2) := one_div_pos.mpr hpos
    exact ⟨by linarith, by linarith⟩
  · simp only [unitPartitionSeq, hz, ↓reduceIte, Set.mem_Ioo]
    have hle_neg : (z : ℝ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
    have hge : (3 : ℝ) ≤ 2 - (z : ℝ) := by linarith
    have hpos : (0 : ℝ) < 2 - (z : ℝ) := by linarith
    have hle : 1 / (2 - (z : ℝ)) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hge
    exact ⟨one_div_pos.mpr hpos, by linarith⟩

private lemma tendsto_unitPartitionSeq_atBot :
    Tendsto unitPartitionSeq atBot (𝓝 (0 : ℝ)) := by
  have hcast : Tendsto (fun z : ℤ ↦ 2 - (z : ℝ)) atBot atTop := by
    have hneg : Tendsto (fun z : ℤ ↦ -(z : ℝ)) atBot atTop :=
      tendsto_neg_atTop_iff.mpr (tendsto_intCast_atBot_iff.mpr tendsto_id)
    exact (tendsto_atTop_add_const_left _ 2 hneg).congr fun z ↦ (sub_eq_add_neg _ _).symm
  have hdiv : Tendsto (fun z : ℤ ↦ 1 / (2 - (z : ℝ))) atBot (𝓝 (0 : ℝ)) := by
    refine (tendsto_inv_atTop_zero.comp hcast).congr fun z ↦ ?_
    exact (one_div _).symm
  refine hdiv.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℤ)] with z hz
  have hnz : ¬ 0 ≤ z := not_le.mpr hz
  simp [unitPartitionSeq, hnz]

private lemma tendsto_unitPartitionSeq_atTop :
    Tendsto unitPartitionSeq atTop (𝓝 (1 : ℝ)) := by
  have hcast : Tendsto (fun z : ℤ ↦ (z : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_intCast_atTop_atTop
  have hdiv : Tendsto (fun z : ℤ ↦ 1 - 1 / ((z : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
    have h0 : Tendsto (fun z : ℤ ↦ 1 / ((z : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_inv_atTop_zero.comp hcast).congr fun z ↦ (one_div _).symm
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℤ)] with z hz
  simp [unitPartitionSeq, hz]

/-- Existence of a partition ordering `p : ℤ → ℝ` of `(a, b)` satisfying the quadratic step bound
`p (z + 1) - p z < min ((p z - a) ^ 2) ((b - p (z + 1)) ^ 2)` for every `z : ℤ`. -/
theorem exists_partitionOrdering_sub_sq {a b : ℝ} (hab : a < b) :
    ∃ p : ℤ → ℝ, IsPartitionOrdering p (Set.range p) a b ∧
      ∀ z : ℤ, p (z + 1) - p z < min ((p z - a) ^ 2) ((b - p (z + 1)) ^ 2) := by
  classical
  let p₀ (z : ℤ) : ℝ := a + (b - a) * unitPartitionSeq z
  have hba : 0 < b - a := sub_pos.mpr hab
  have hp₀_mono : StrictMono p₀ := fun _ _ h ↦ by
    dsimp [p₀]
    linarith [mul_lt_mul_of_pos_left (strictMono_unitPartitionSeq h) hba]
  have hp₀_mem (z : ℤ) : p₀ z ∈ Set.Ioo a b := by
    have hu := unitPartitionSeq_mem_Ioo z
    refine ⟨?_, ?_⟩
    · dsimp [p₀]; nlinarith [hu.1, hu.2]
    · dsimp [p₀]; nlinarith [hu.1, hu.2]
  have hp₀_bot : Tendsto p₀ atBot (𝓝 a) := by
    have := tendsto_const_nhds (x := a) |>.add
      (tendsto_const_nhds (x := b - a) |>.mul tendsto_unitPartitionSeq_atBot)
    simpa [p₀] using this
  have hp₀_top : Tendsto p₀ atTop (𝓝 b) := by
    have := tendsto_const_nhds (x := a) |>.add
      (tendsto_const_nhds (x := b - a) |>.mul tendsto_unitPartitionSeq_atTop)
    simpa [p₀, add_sub_cancel] using this
  let δ (z : ℤ) : ℝ := min ((p₀ z - a) ^ 2) ((b - p₀ (z + 1)) ^ 2)
  have hδ_pos (z : ℤ) : 0 < δ z :=
    lt_min (sq_pos_of_pos (sub_pos.mpr (hp₀_mem z).1))
      (sq_pos_of_pos (sub_pos.mpr (hp₀_mem (z + 1)).2))
  let k (z : ℤ) : ℕ := ⌊(p₀ (z + 1) - p₀ z) / δ z⌋₊ + 1
  have hk_ge (z : ℤ) : (1 : ℤ) ≤ (k z : ℤ) := by dsimp [k]; omega
  have hk_pos (z : ℤ) : (0 : ℝ) < (k z : ℝ) := by positivity
  have hstep_lt (z : ℤ) : (p₀ (z + 1) - p₀ z) / (k z : ℝ) < δ z := by
    have hfl : (p₀ (z + 1) - p₀ z) / δ z < (k z : ℝ) := by
      dsimp [k]; push_cast; exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ (hk_pos z)]
    exact (div_lt_iff₀ (hδ_pos z)).mp hfl |>.trans_eq (mul_comm _ _)
  let off : ℤ → ℤ
    | Int.ofNat n => ∑ j ∈ Finset.range n, (k (j : ℤ) : ℤ)
    | Int.negSucc n => -∑ j ∈ Finset.range (n + 1), (k (Int.negSucc j) : ℤ)
  have hoff_add_one (z : ℤ) : off (z + 1) = off z + (k z : ℤ) := by
    cases z with
    | ofNat n =>
      change (∑ j ∈ Finset.range (n + 1), (k (j : ℤ) : ℤ)) =
        (∑ j ∈ Finset.range n, (k (j : ℤ) : ℤ)) + (k (n : ℤ) : ℤ)
      exact Finset.sum_range_succ _ n
    | negSucc n =>
      cases n with
      | zero =>
        change (∑ j ∈ Finset.range 0, (k (j : ℤ) : ℤ)) =
          -(∑ j ∈ Finset.range 1, (k (Int.negSucc j) : ℤ)) + (k (Int.negSucc 0) : ℤ)
        simp
      | succ n =>
        have hstep := Finset.sum_range_succ (fun j ↦ (k (Int.negSucc j) : ℤ)) (n + 1)
        change -(∑ j ∈ Finset.range (n + 1), (k (Int.negSucc j) : ℤ)) =
          -(∑ j ∈ Finset.range (n + 2), (k (Int.negSucc j) : ℤ)) +
            (k (Int.negSucc (n + 1)) : ℤ)
        linarith
  have hoff_mono : StrictMono off := by
    refine strictMono_int_of_lt_succ fun z ↦ ?_
    rw [hoff_add_one]
    linarith [hk_ge z]
  have hnat_le_off (n : ℕ) : (n : ℤ) ≤ off (n : ℤ) := by
    induction n with
    | zero => simp [off]
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega, hoff_add_one]
      linarith [hk_ge (n : ℤ)]
  have hoff_neg_le (n : ℕ) : off (-(n : ℤ)) ≤ -(n : ℤ) := by
    induction n with
    | zero => simp [off]
    | succ n ih =>
      have hcast : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 := by omega
      have hstep := hoff_add_one (-(n : ℤ) - 1)
      rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega] at hstep
      rw [hcast]
      linarith [hk_ge (-(n : ℤ) - 1)]
  have hex_off (m : ℤ) : ∃! z : ℤ, off z ≤ m ∧ m < off (z + 1) := by
    let M : ℤ := (m.natAbs : ℤ) + 1
    have hlo_M : off (-M) ≤ m := by
      have h1 := hoff_neg_le (m.natAbs + 1)
      have h2 : (-((m.natAbs + 1 : ℕ) : ℤ)) = -M := by dsimp [M]
      rw [h2] at h1
      omega
    have hhi_M : m < off M := by
      have h1 := hnat_le_off (m.natAbs + 1)
      have h2 : ((m.natAbs + 1 : ℕ) : ℤ) = M := by dsimp [M]
      rw [h2] at h1
      omega
    let S : Finset ℤ := (Finset.Icc (-M) M).filter fun z ↦ off z ≤ m
    have hSne : S.Nonempty :=
      ⟨-M, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hlo_M⟩⟩
    let z₀ : ℤ := S.max' hSne
    have hz₀_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    obtain ⟨hz₀_lo, hz₀_hi⟩ := Finset.mem_Icc.mp hz₀_mem.1
    have hz₀_lt_M : z₀ < M :=
      lt_of_le_of_ne hz₀_hi fun heq ↦ absurd (heq ▸ hz₀_mem.2) (not_le_of_gt hhi_M)
    have hz₀_lt : m < off (z₀ + 1) := by
      by_contra! hle
      have hmem : z₀ + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩
      have := Finset.le_max' S (z₀ + 1) hmem
      omega
    refine ⟨z₀, ⟨hz₀_mem.2, hz₀_lt⟩, fun z ⟨hz1, hz2⟩ ↦ ?_⟩
    have h1 : z < z₀ + 1 := hoff_mono.lt_iff_lt.mp (hz1.trans_lt hz₀_lt)
    have h2 : z₀ < z + 1 := hoff_mono.lt_iff_lt.mp (hz₀_mem.2.trans_lt hz2)
    omega
  let blockOf (m : ℤ) : ℤ := Classical.choose (hex_off m).exists
  have hblock_spec (m : ℤ) : off (blockOf m) ≤ m ∧ m < off (blockOf m + 1) :=
    Classical.choose_spec (hex_off m).exists
  have hblock_eq {m z : ℤ} (h1 : off z ≤ m) (h2 : m < off (z + 1)) : blockOf m = z :=
    (hex_off m).unique (hblock_spec m) ⟨h1, h2⟩
  let q (m : ℤ) : ℝ :=
    let z := blockOf m
    p₀ z + ((m - off z : ℤ) : ℝ) / (k z : ℝ) * (p₀ (z + 1) - p₀ z)
  have hq_off (z : ℤ) : q (off z) = p₀ z := by
    have hb : blockOf (off z) = z := hblock_eq le_rfl (by rw [hoff_add_one]; linarith [hk_ge z])
    simp [q, hb]
  have hq_step (m : ℤ) :
      q (m + 1) - q m = (p₀ (blockOf m + 1) - p₀ (blockOf m)) / (k (blockOf m) : ℝ) := by
    let z := blockOf m
    change q (m + 1) - q m = (p₀ (z + 1) - p₀ z) / (k z : ℝ)
    have hm_lo : off z ≤ m := (hblock_spec m).1
    have hm_hi : m < off (z + 1) := (hblock_spec m).2
    by_cases hlt : m + 1 < off (z + 1)
    · have hb1 : blockOf (m + 1) = z := hblock_eq (by omega) hlt
      dsimp [q]
      rw [hb1]
      have hcast : ((m + 1 - off z : ℤ) : ℝ) = ((m - off z : ℤ) : ℝ) + 1 := by
        push_cast; ring
      rw [hcast]
      ring
    · have heq : m + 1 = off (z + 1) := by omega
      have hqm1 : q (m + 1) = p₀ (z + 1) := by rw [heq, hq_off]
      have hqm : q m = p₀ z + ((m - off z : ℤ) : ℝ) / (k z : ℝ) * (p₀ (z + 1) - p₀ z) := rfl
      rw [hqm1, hqm]
      have hdiff : ((m - off z : ℤ) : ℝ) = (k z : ℝ) - 1 := by
        have h1 : m - off z = (k z : ℤ) - 1 := by
          have := hoff_add_one z
          omega
        rw [h1]
        push_cast
        ring
      rw [hdiff]
      have hk0 : (k z : ℝ) ≠ 0 := (hk_pos z).ne'
      field_simp [hk0]
      ring
  have hq_bounds (m : ℤ) : p₀ (blockOf m) ≤ q m ∧ q (m + 1) ≤ p₀ (blockOf m + 1) := by
    let z := blockOf m
    change p₀ z ≤ q m ∧ q (m + 1) ≤ p₀ (z + 1)
    have hm_lo : off z ≤ m := (hblock_spec m).1
    have hm_hi : m < off (z + 1) := (hblock_spec m).2
    have hdiff_nn : 0 ≤ ((m - off z : ℤ) : ℝ) := Int.cast_nonneg (by omega)
    have hp₀_diff : 0 ≤ p₀ (z + 1) - p₀ z := sub_nonneg.mpr (hp₀_mono (lt_add_one z)).le
    have hlo : p₀ z ≤ q m := by
      dsimp [q]
      have hmul : 0 ≤ ((m - off z : ℤ) : ℝ) / (k z : ℝ) * (p₀ (z + 1) - p₀ z) :=
        mul_nonneg (div_nonneg hdiff_nn (hk_pos z).le) hp₀_diff
      linarith
    have hhi : q (m + 1) ≤ p₀ (z + 1) := by
      by_cases hlt : m + 1 < off (z + 1)
      · have hb1 : blockOf (m + 1) = z := hblock_eq (by omega) hlt
        dsimp [q]
        rw [hb1]
        have hm1_le : ((m + 1 - off z : ℤ) : ℝ) ≤ (k z : ℝ) := by
          have h1 : m + 1 - off z ≤ (k z : ℤ) := by
            have := hoff_add_one z
            omega
          exact_mod_cast h1
        have hfrac : ((m + 1 - off z : ℤ) : ℝ) / (k z : ℝ) ≤ 1 :=
          (div_le_one (hk_pos z)).mpr hm1_le
        nlinarith
      · have heq : m + 1 = off (z + 1) := by omega
        rw [heq, hq_off]
    exact ⟨hlo, hhi⟩
  have hq_mono : StrictMono q := by
    refine strictMono_int_of_lt_succ fun m ↦ ?_
    rw [← sub_pos, hq_step]
    exact div_pos (sub_pos.mpr (hp₀_mono (lt_add_one _))) (hk_pos _)
  have hq_glb : IsGLB (Set.range q) a := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨m, rfl⟩
      exact ((hp₀_mem (blockOf m)).1.trans_le (hq_bounds m).1).le
    · intro c hc
      exact ge_of_tendsto hp₀_bot (Eventually.of_forall fun z ↦ by
        rw [← hq_off z]; exact hc ⟨off z, rfl⟩)
  have hq_lub : IsLUB (Set.range q) b := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨m, rfl⟩
      have hlt : q m < q (m + 1) := hq_mono (lt_add_one m)
      exact (hlt.trans_le (hq_bounds m).2 |>.trans (hp₀_mem (blockOf m + 1)).2).le
    · intro c hc
      exact le_of_tendsto hp₀_top (Eventually.of_forall fun z ↦ by
        rw [← hq_off z]; exact hc ⟨off z, rfl⟩)
  refine ⟨q, isPartitionOrdering_iff_isGLB_isLUB.mpr ⟨hq_mono, rfl, hq_glb, hq_lub⟩, fun m ↦ ?_⟩
  rw [hq_step]
  have hb := hq_bounds m
  have h1 : (p₀ (blockOf m) - a) ^ 2 ≤ (q m - a) ^ 2 := by
    have hpos : 0 ≤ p₀ (blockOf m) - a := sub_nonneg.mpr (hp₀_mem (blockOf m)).1.le
    have hle : p₀ (blockOf m) - a ≤ q m - a := sub_le_sub_right hb.1 a
    exact pow_le_pow_left₀ hpos hle 2
  have h2 : (b - p₀ (blockOf m + 1)) ^ 2 ≤ (b - q (m + 1)) ^ 2 := by
    have hpos : 0 ≤ b - p₀ (blockOf m + 1) := sub_nonneg.mpr (hp₀_mem (blockOf m + 1)).2.le
    have hle : b - p₀ (blockOf m + 1) ≤ b - q (m + 1) := sub_le_sub_left hb.2 b
    exact pow_le_pow_left₀ hpos hle 2
  exact (hstep_lt (blockOf m)).trans_le (le_min ((min_le_left _ _).trans h1)
    ((min_le_right _ _).trans h2))

/-- For every nonempty open interval `(a, b)`, there exists an infinite partition `P` of `(a, b)`
such that every ordering `(p z)_{z ∈ ℤ}` of `P` satisfies the quadratic step bound
`p (z + 1) - p z < min ((p z - a) ^ 2) ((b - p (z + 1)) ^ 2)` for all `z : ℤ`. -/
theorem exists_isInfinitePartition_sub_sq {a b : ℝ} (hab : a < b) :
    ∃ P : Set ℝ, IsInfinitePartition P a b ∧
      ∀ p : ℤ → ℝ, IsPartitionOrdering p P a b →
        ∀ z : ℤ, p (z + 1) - p z < min ((p z - a) ^ 2) ((b - p (z + 1)) ^ 2) := by
  obtain ⟨q, hq, hq_sq⟩ := exists_partitionOrdering_sub_sq hab
  refine ⟨Set.range q, (isInfinitePartition_iff_exists_isPartitionOrdering hab).mpr ⟨q, hq⟩,
    fun p hp z ↦ ?_⟩
  obtain ⟨k, hk⟩ := hp.eq_shift hq
  have hk1 : p (z + 1) = q ((z + k) + 1) := by
    simpa [add_assoc, add_comm, add_left_comm] using hk (z + 1)
  rw [hk z, hk1]
  exact hq_sq (z + k)

end Papers.arxiv_2111_14519
