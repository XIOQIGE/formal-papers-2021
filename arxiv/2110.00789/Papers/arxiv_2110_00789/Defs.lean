module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan van Hulst, "Kernels and Small
   Quasi-Kernels in Digraphs", arXiv:2110.00789, https://arxiv.org/abs/2110.00789. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.QuasiKernelConjecture

/-!
# Core Definitions for Kernels, External Private Out-Neighbors, and Inward Domination

This module defines the out-reachability kernel and quasi-kernel predicates, external private
out-neighbors (\textsc{epon}), inward-dominated quasi-kernels, and the Erdős–Székely Small
Quasi-Kernel Conjecture from Allan van Hulst, *"Kernels and Small Quasi-Kernels in Digraphs"*
(`arXiv:2110.00789`, `small_qkernel.tex`), together with equivalences connecting them to
`Digraph.IsKernelSet`, `Digraph.IsQuasiKernel`, and `Digraph.SmallQuasiKernelConjecture`.

## Main declarations

- `Papers.arxiv_2110_00789.IsOutKernel`,
  `Papers.arxiv_2110_00789.isOutKernel_iff_reverse_isKernelSet`:
  kernels via 1-step outgoing reachability and equivalence with `D.reverse.IsKernelSet`.
- `Papers.arxiv_2110_00789.IsOutQuasiKernel`,
  `Papers.arxiv_2110_00789.isOutQuasiKernel_iff_reverse_isQuasiKernel`,
  `Papers.arxiv_2110_00789.IsOutKernel.isOutQuasiKernel`:
  quasi-kernels via 2-step outgoing reachability and inclusion of kernels into quasi-kernels.
- `Papers.arxiv_2110_00789.IsEpon`, `Papers.arxiv_2110_00789.HasEpon`,
  `Papers.arxiv_2110_00789.nonEponSet`:
  external private out-neighbors (``) and the subset of vertices in `S` lacking an
  external private out-neighbor with regard to `S`.
- `Papers.arxiv_2110_00789.IsInwardDominated`:
  inward-dominated quasi-kernels (``).
- `Papers.arxiv_2110_00789.ErdosSzekelyConjecture`,
  `Papers.arxiv_2110_00789.erdosSzekelyConjecture_iff_smallQuasiKernelConjecture`:
  the Erdős–Székely Small Quasi-Kernel Conjecture (``) and its equivalence with
  `Digraph.SmallQuasiKernelConjecture`.

## Source correspondence

- `small_qkernel.tex` (`arXiv:2110.00789`):
  - Standing definitions (lines 38–50): `IsOutKernel`, `IsOutQuasiKernel`,
    `IsOutKernel.isOutQuasiKernel`.
  - Conjecture 1 (``, lines 60–63): `ErdosSzekelyConjecture`,
    `ErdosSzekelyConjectureReal`, `erdosSzekelyConjecture_iff_smallQuasiKernelConjecture`.
  - Definition 1 (``, lines 97–103): `IsEpon`, `HasEpon`, `nonEponSet`.
  - Definition 2 (``, lines 109–114): `IsInwardDominated`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for the proof-step discrepancy in the
inductive step of Theorem 1 (`small_qkernel.tex`, lines 216–217).
-/

@[expose] public section

namespace Papers.arxiv_2110_00789

section KernelsAndQuasiKernels
variable {V : Type*}

/-- A subset `K : Set V` is a kernel of `D` (in the out-reachability convention) if `K` is
independent in `D` and every vertex `v : V` either lies in `K` or has an ingoing arc `D.Adj u v`
from some `u ∈ K`. -/
def IsOutKernel (D : Digraph V) (K : Set V) : Prop :=
  D.IsIndepSet K ∧ ∀ v : V, v ∈ K ∨ ∃ u ∈ K, D.Adj u v

/-- Definitional unfolding of `IsOutKernel`. -/
lemma isOutKernel_def (D : Digraph V) (K : Set V) :
    IsOutKernel D K = (D.IsIndepSet K ∧ ∀ v : V, v ∈ K ∨ ∃ u ∈ K, D.Adj u v) := rfl

/-- Characterization of `IsOutKernel`. -/
@[grind =] theorem isOutKernel_iff {D : Digraph V} {K : Set V} :
    IsOutKernel D K ↔ D.IsIndepSet K ∧ ∀ v : V, v ∈ K ∨ ∃ u ∈ K, D.Adj u v := .rfl

/-- Complement characterization of `IsOutKernel`: `K` is independent and every vertex outside `K`
has an ingoing arc from `K`. -/
theorem isOutKernel_iff_sdiff {D : Digraph V} {K : Set V} :
    IsOutKernel D K ↔ D.IsIndepSet K ∧ ∀ v : V, v ∉ K → ∃ u ∈ K, D.Adj u v := by
  rw [isOutKernel_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  rw [or_iff_not_imp_left]

/-- Every out-kernel is an independent set. -/
theorem IsOutKernel.isIndepSet {D : Digraph V} {K : Set V} (h : IsOutKernel D K) :
    D.IsIndepSet K := h.1

/-- `K` is an out-kernel of `D` if and only if `K` is a kernel of `D.reverse`. -/
theorem isOutKernel_iff_reverse_isKernelSet {D : Digraph V} {K : Set V} :
    IsOutKernel D K ↔ D.reverse.IsKernelSet K := by
  rw [isOutKernel_iff, Digraph.isKernelSet_iff_forall, Digraph.isIndepSet_reverse_iff]
  rfl

/-- A subset `Q : Set V` is a quasi-kernel of `D` (in the out-reachability convention) if `Q` is
independent in `D` and every vertex `v : V` is reachable in at most two directed steps from some
vertex in `Q`. -/
def IsOutQuasiKernel (D : Digraph V) (Q : Set V) : Prop :=
  D.IsIndepSet Q ∧
    ∀ v : V, v ∈ Q ∨ (∃ u ∈ Q, D.Adj u v) ∨ ∃ u ∈ Q, ∃ w : V, D.Adj u w ∧ D.Adj w v

/-- Definitional unfolding of `IsOutQuasiKernel`. -/
lemma isOutQuasiKernel_def (D : Digraph V) (Q : Set V) :
    IsOutQuasiKernel D Q =
      (D.IsIndepSet Q ∧
        ∀ v : V, v ∈ Q ∨ (∃ u ∈ Q, D.Adj u v) ∨ ∃ u ∈ Q, ∃ w : V, D.Adj u w ∧ D.Adj w v) :=
  rfl

/-- Characterization of `IsOutQuasiKernel`. -/
@[grind =] theorem isOutQuasiKernel_iff {D : Digraph V} {Q : Set V} :
    IsOutQuasiKernel D Q ↔
      D.IsIndepSet Q ∧
        ∀ v : V, v ∈ Q ∨ (∃ u ∈ Q, D.Adj u v) ∨ ∃ u ∈ Q, ∃ w : V, D.Adj u w ∧ D.Adj w v :=
  .rfl

/-- Every out-quasi-kernel is an independent set. -/
theorem IsOutQuasiKernel.isIndepSet {D : Digraph V} {Q : Set V} (h : IsOutQuasiKernel D Q) :
    D.IsIndepSet Q := h.1

/-- `Q` is an out-quasi-kernel of `D` if and only if `Q` is a quasi-kernel of `D.reverse`. -/
theorem isOutQuasiKernel_iff_reverse_isQuasiKernel {D : Digraph V} {Q : Set V} :
    IsOutQuasiKernel D Q ↔ D.reverse.IsQuasiKernel Q := by
  rw [isOutQuasiKernel_iff, Digraph.isQuasiKernel_iff_forall, Digraph.isIndepSet_reverse_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  refine or_congr_right (or_congr_right ?_)
  exact ⟨fun ⟨u, hu, w, huw, hwv⟩ ↦ ⟨w, hwv, u, hu, huw⟩,
    fun ⟨w, hwv, u, hu, huw⟩ ↦ ⟨u, hu, w, huw, hwv⟩⟩

/-- Every kernel of `D` is also a quasi-kernel of `D`. -/
theorem IsOutKernel.isOutQuasiKernel {D : Digraph V} {K : Set V} (h : IsOutKernel D K) :
    IsOutQuasiKernel D K :=
  isOutQuasiKernel_iff_reverse_isQuasiKernel.mpr
    (isOutKernel_iff_reverse_isKernelSet.mp h).isQuasiKernel

end KernelsAndQuasiKernels

section EponAndInwardDomination
variable {V : Type*}

/-- For `S : Set V` and `u ∈ S`, `v ∈ V \ S` is an external private out-neighbor (`EPON`) of `u`
with regard to `S` if `D.Adj u v` and `u` is the unique vertex in `S` with an arc to `v`. -/
def IsEpon (D : Digraph V) (S : Set V) (u v : V) : Prop :=
  u ∈ S ∧ v ∉ S ∧ D.Adj u v ∧ ∀ w ∈ S, D.Adj w v → u = w

/-- Definitional unfolding of `IsEpon`. -/
lemma isEpon_def (D : Digraph V) (S : Set V) (u v : V) :
    IsEpon D S u v = (u ∈ S ∧ v ∉ S ∧ D.Adj u v ∧ ∀ w ∈ S, D.Adj w v → u = w) := rfl

/-- Characterization of `IsEpon`. -/
@[simp, grind =] theorem isEpon_iff {D : Digraph V} {S : Set V} {u v : V} :
    IsEpon D S u v ↔ u ∈ S ∧ v ∉ S ∧ D.Adj u v ∧ ∀ w ∈ S, D.Adj w v → u = w := .rfl

/-- If `v` is an external private out-neighbor of `u` with regard to `S`, then `u ∈ S`. -/
theorem IsEpon.mem_left {D : Digraph V} {S : Set V} {u v : V} (h : IsEpon D S u v) : u ∈ S :=
  h.1

/-- If `v` is an external private out-neighbor of `u` with regard to `S`, then `v ∉ S`. -/
theorem IsEpon.notMem_right {D : Digraph V} {S : Set V} {u v : V} (h : IsEpon D S u v) : v ∉ S :=
  h.2.1

/-- If `v` is an external private out-neighbor of `u` with regard to `S`, then `D.Adj u v`. -/
theorem IsEpon.adj {D : Digraph V} {S : Set V} {u v : V} (h : IsEpon D S u v) : D.Adj u v :=
  h.2.2.1

/-- If `v` is an external private out-neighbor of `u` with regard to `S`, no other vertex in `S`
has an arc to `v`. -/
theorem IsEpon.unique_in_neighbor {D : Digraph V} {S : Set V} {u v : V} (h : IsEpon D S u v)
    {w : V} (hw : w ∈ S) (hwv : D.Adj w v) : u = w :=
  h.2.2.2 w hw hwv

/-- A vertex `u` has an external private out-neighbor (`EPON`) with regard to `S` if there exists
`v : V` satisfying `IsEpon D S u v`. -/
def HasEpon (D : Digraph V) (S : Set V) (u : V) : Prop :=
  ∃ v : V, IsEpon D S u v

/-- Definitional unfolding of `HasEpon`. -/
lemma hasEpon_def (D : Digraph V) (S : Set V) (u : V) :
    HasEpon D S u = ∃ v : V, IsEpon D S u v := rfl

/-- Characterization of `HasEpon`. -/
@[grind =] theorem hasEpon_iff {D : Digraph V} {S : Set V} {u : V} :
    HasEpon D S u ↔ ∃ v : V, IsEpon D S u v := .rfl

/-- If `u` has an external private out-neighbor with regard to `S`, then `u ∈ S`. -/
theorem HasEpon.mem {D : Digraph V} {S : Set V} {u : V} (h : HasEpon D S u) : u ∈ S :=
  let ⟨_, hv⟩ := h
  hv.mem_left

/-- The subset of vertices `u ∈ S` that do not have an external private out-neighbor with regard
to `S`. -/
def nonEponSet (D : Digraph V) (S : Set V) : Set V :=
  {u : V | u ∈ S ∧ ¬ HasEpon D S u}

/-- Definitional unfolding of `nonEponSet`. -/
lemma nonEponSet_def (D : Digraph V) (S : Set V) :
    nonEponSet D S = {u : V | u ∈ S ∧ ¬ HasEpon D S u} := rfl

/-- Membership characterization for `nonEponSet`. -/
@[simp, grind =] theorem mem_nonEponSet_iff {D : Digraph V} {S : Set V} {u : V} :
    u ∈ nonEponSet D S ↔ u ∈ S ∧ ¬ HasEpon D S u := .rfl

/-- `nonEponSet D S` is a subset of `S`. -/
theorem nonEponSet_subset (D : Digraph V) (S : Set V) : nonEponSet D S ⊆ S :=
  fun _ hu ↦ hu.1

/-- A quasi-kernel `Q : Set V` is inward dominated in `D` if for every `w ∈ Q` and `v ∉ Q` with
`D.Adj v w`, there exists `u ∈ Q` with `D.Adj u v`. -/
def IsInwardDominated (D : Digraph V) (Q : Set V) : Prop :=
  IsOutQuasiKernel D Q ∧ ∀ w ∈ Q, ∀ v ∉ Q, D.Adj v w → ∃ u ∈ Q, D.Adj u v

/-- Definitional unfolding of `IsInwardDominated`. -/
lemma isInwardDominated_def (D : Digraph V) (Q : Set V) :
    IsInwardDominated D Q =
      (IsOutQuasiKernel D Q ∧ ∀ w ∈ Q, ∀ v ∉ Q, D.Adj v w → ∃ u ∈ Q, D.Adj u v) :=
  rfl

/-- Characterization of `IsInwardDominated`. -/
@[grind =] theorem isInwardDominated_iff {D : Digraph V} {Q : Set V} :
    IsInwardDominated D Q ↔
      IsOutQuasiKernel D Q ∧ ∀ w ∈ Q, ∀ v ∉ Q, D.Adj v w → ∃ u ∈ Q, D.Adj u v :=
  .rfl

/-- Every inward-dominated quasi-kernel is an out-quasi-kernel. -/
theorem IsInwardDominated.isOutQuasiKernel {D : Digraph V} {Q : Set V}
    (h : IsInwardDominated D Q) : IsOutQuasiKernel D Q := h.1

/-- Inward domination property: every incoming arc from outside `Q` to a vertex of `Q` is itself
entered by an arc from `Q`. -/
theorem IsInwardDominated.exists_adj_of_adj {D : Digraph V} {Q : Set V}
    (h : IsInwardDominated D Q) {w v : V} (hw : w ∈ Q) (hv : v ∉ Q) (hvw : D.Adj v w) :
    ∃ u ∈ Q, D.Adj u v :=
  h.2 w hw v hv hvw

end EponAndInwardDomination

section ConjectureBridge

/-- **Erdős–Székely Small Quasi-Kernel Conjecture** (1976): every finite loopless source-free
digraph `D` has a quasi-kernel `Q` of size at most `|V(D)| / 2` (in natural-number floor
division, equivalently `2 * Q.ncard ≤ Nat.card V`). -/
def ErdosSzekelyConjecture : Prop :=
  ∀ (V : Type) [Finite V] (D : Digraph V),
    D.IsLoopless → D.IsSourceFree → ∃ Q : Set V, IsOutQuasiKernel D Q ∧ Q.ncard ≤ Nat.card V / 2

/-- Definitional unfolding of `ErdosSzekelyConjecture`. -/
lemma erdosSzekelyConjecture_def :
    ErdosSzekelyConjecture =
      (∀ (V : Type) [Finite V] (D : Digraph V),
        D.IsLoopless → D.IsSourceFree →
          ∃ Q : Set V, IsOutQuasiKernel D Q ∧ Q.ncard ≤ Nat.card V / 2) :=
  rfl

/-- Real-valued cardinality form of `ErdosSzekelyConjecture`. -/
def ErdosSzekelyConjectureReal : Prop :=
  ∀ (V : Type) [Finite V] (D : Digraph V),
    D.IsLoopless → D.IsSourceFree →
      ∃ Q : Set V, IsOutQuasiKernel D Q ∧ (Q.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2

/-- Definitional unfolding of `ErdosSzekelyConjectureReal`. -/
lemma erdosSzekelyConjectureReal_def :
    ErdosSzekelyConjectureReal =
      (∀ (V : Type) [Finite V] (D : Digraph V),
        D.IsLoopless → D.IsSourceFree →
          ∃ Q : Set V, IsOutQuasiKernel D Q ∧ (Q.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2) :=
  rfl

/-- Natural-number floor division `k ≤ n / 2` and real division `(k : ℝ) ≤ (n : ℝ) / 2` are
equivalent for all `k n : ℕ`. -/
theorem nat_le_div_two_iff_real_le_div_two (k n : ℕ) :
    k ≤ n / 2 ↔ (k : ℝ) ≤ (n : ℝ) / 2 := by
  rw [Nat.le_div_iff_mul_le (by decide)]
  constructor
  · intro h
    have hr : (k * 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    linarith
  · intro h
    have hr : (k * 2 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast hr

/-- Equivalence between `ErdosSzekelyConjecture` and `ErdosSzekelyConjectureReal`. -/
theorem erdosSzekelyConjecture_iff_real :
    ErdosSzekelyConjecture ↔ ErdosSzekelyConjectureReal := by
  simp only [erdosSzekelyConjecture_def, erdosSzekelyConjectureReal_def,
    nat_le_div_two_iff_real_le_div_two]

/-- `ErdosSzekelyConjecture` is equivalent (via digraph arc reversal) to the canonical predicate
`Digraph.SmallQuasiKernelConjecture` in `PaperLib.Combinatorics.Digraph.QuasiKernelConjecture`.
-/
theorem erdosSzekelyConjecture_iff_smallQuasiKernelConjecture :
    ErdosSzekelyConjecture ↔ Digraph.SmallQuasiKernelConjecture := by
  rw [erdosSzekelyConjecture_iff_real, erdosSzekelyConjectureReal_def,
    Digraph.smallQuasiKernelConjecture_iff, Digraph.smallQuasiKernelConjectureAt_iff_finite.{0}]
  constructor
  · intro h V _ D hloop hsink
    obtain ⟨Q, hQ, hcard⟩ := h V D.reverse (Digraph.isLoopless_reverse_iff.mpr hloop)
      (Digraph.isSourceFree_reverse_iff.mpr hsink)
    refine ⟨Q, ?_, ?_⟩
    · have hrev : D.reverse.reverse.IsQuasiKernel Q :=
        isOutQuasiKernel_iff_reverse_isQuasiKernel.mp hQ
      exact hrev
    · have hhalf : (Nat.card V : ℝ) / 2 = (1 - 1 / 2 : ℝ) * (Nat.card V : ℝ) := by ring
      linarith
  · intro h V _ D hloop hsrc
    obtain ⟨Q, hQ, hcard⟩ := h V D.reverse (Digraph.isLoopless_reverse_iff.mpr hloop)
      (Digraph.isSinkFree_reverse_iff.mpr hsrc)
    refine ⟨Q, isOutQuasiKernel_iff_reverse_isQuasiKernel.mpr hQ, ?_⟩
    have hhalf : (1 - 1 / 2 : ℝ) * (Nat.card V : ℝ) = (Nat.card V : ℝ) / 2 := by ring
    linarith

end ConjectureBridge

end Papers.arxiv_2110_00789
