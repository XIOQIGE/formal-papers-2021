module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan M. Keith, Greg Markowsky, "Binary
   sequences with a Ces\`aro limit", arXiv:2107.01020, https://arxiv.org/abs/2107.01020.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
public import Mathlib.Data.ENat.Lattice

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Shared Carriers and Basic API for Binary Sequences with a Cesàro Limit

This module defines the shared paper-level notions for `arXiv:2107.01020` on canonical upstream
carriers (`Set ℕ`, `Dynamics.prefixCardIcc`, `Dynamics.upperNaturalDensity`,
`ProbabilityTheory.lowerAsymptoticDensity`, `ProbabilityTheory.HasAsymptoticDensity`,
`ProbabilityTheory.setAsymptoticDensity`, `IsChain`, `Order.Ideal.BooleanQuotient`, and
`BooleanAlgebra.IsMonotoneClass`):

- Partial averages `partialAvg` ($\nu_N$), upper/lower Cesàro limits `upperCesaro` ($\nu^+$) and
  `lowerCesaro` ($\nu^-$), Cesàro-limitable sets `cesaroFamily` ($\mathcal{F}$), limit functional
  `cesaroLimit` ($\nu$), and null sets `nullSets` ($\mathcal{N}$).
- Unit-interval extrema `unitSup` and `unitInf` matching $[0, 1]$ supremum/infimum conventions.
- Run-length gap functions `nextOneGap` ($P_A$) and `nextZeroGap` ($Q_A$).
- Chain closures `chainUnionClosure` ($\mathcal{T}_\cup$), `chainInterClosure` ($\mathcal{T}_\cap$),
  and `chainClosure` ($\mathcal{T}_*$), together with Lemma `basicfacts`.
- Symmetric-difference pseudo-metric `cesaroDist` ($d_\nu$).

## Source correspondence

- `main.tex` (`arXiv:2107.01020`):
  - `def:calFdefn`: `partialAvg`
  - `def:upperandlower`: `upperCesaro`, `lowerCesaro`
  - Section 2 unlabeled definitions: `cesaroFamily`, `cesaroLimit`, `nullSets`, `nextOneGap`,
    `nextZeroGap`
  - `lem:basicfacts`: `basicfacts_isChain`, `basicfacts_closed`
  - Section 5 unlabeled definition: `cesaroDist`

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2107_01020

open Filter Set
open scoped Topology symmDiff

/-! ### Partial averages, upper/lower Cesàro limits, $\mathcal{F}$, and $\mathcal{N}$ -/

/-- Partial average $\nu_N(A) := \frac{1}{N} |A \cap \{1, \dots, N\}|$ for $A \subseteq \mathbb{N}$
and $N \in \mathbb{N}$ (evaluating to $0$ at $N = 0$). -/
@[expose] noncomputable def partialAvg (A : Set ℕ) (N : ℕ) : ℝ :=
  (Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ)

/-- Unfolding formula for `partialAvg`. -/
lemma partialAvg_def (A : Set ℕ) (N : ℕ) :
    partialAvg A N = (Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ) := rfl

@[simp] lemma partialAvg_zero (A : Set ℕ) : partialAvg A 0 = 0 := by
  simp [partialAvg_def]

@[simp] lemma partialAvg_empty (N : ℕ) : partialAvg ∅ N = 0 := by
  simp [partialAvg_def]

/-- For $N \ge 1$, `partialAvg Set.univ N = 1`. -/
lemma partialAvg_univ {N : ℕ} (hN : 1 ≤ N) : partialAvg Set.univ N = 1 := by
  have hpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [partialAvg_def, Dynamics.prefixCardIcc_univ, div_self hpos]

/-- Every partial average satisfies $0 \le \nu_N(A)$. -/
lemma partialAvg_nonneg (A : Set ℕ) (N : ℕ) : 0 ≤ partialAvg A N :=
  Dynamics.prefixCardIcc_div_nonneg A N

/-- Every partial average satisfies $\nu_N(A) \le 1$. -/
lemma partialAvg_le_one (A : Set ℕ) (N : ℕ) : partialAvg A N ≤ 1 :=
  Dynamics.prefixCardIcc_div_le_one A N

/-- Monotonicity of `partialAvg` under set inclusion. -/
lemma partialAvg_mono {A B : Set ℕ} (h : A ⊆ B) (N : ℕ) : partialAvg A N ≤ partialAvg B N :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Dynamics.prefixCardIcc_mono h N))
    (Nat.cast_nonneg N)

/-- If $A$ and $B$ have identical intersections with $\{1, \dots, N\}$, then
$\nu_N(A) = \nu_N(B)$. -/
lemma partialAvg_eq_of_inter_Icc_eq {A B : Set ℕ} {N : ℕ}
    (h : A ∩ Set.Icc 1 N = B ∩ Set.Icc 1 N) : partialAvg A N = partialAvg B N := by
  rw [partialAvg_def, partialAvg_def, Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def, h]

/-- Disjoint additivity of `partialAvg`. -/
lemma partialAvg_union_disjoint {A B : Set ℕ} (h : Disjoint A B) (N : ℕ) :
    partialAvg (A ∪ B) N = partialAvg A N + partialAvg B N := by
  rw [partialAvg_def, partialAvg_def, partialAvg_def, ← add_div]
  congr 1
  have hdisj : Disjoint (A ∩ Set.Icc 1 N) (B ∩ Set.Icc 1 N) :=
    h.mono Set.inter_subset_left Set.inter_subset_left
  have hunion : (A ∪ B) ∩ Set.Icc 1 N = (A ∩ Set.Icc 1 N) ∪ (B ∩ Set.Icc 1 N) := by
    ext x; simp [or_and_right]
  have hfinA : (A ∩ Set.Icc 1 N).Finite := (Set.finite_Icc 1 N).subset Set.inter_subset_right
  have hfinB : (B ∩ Set.Icc 1 N).Finite := (Set.finite_Icc 1 N).subset Set.inter_subset_right
  rw [Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def,
    hunion, Set.ncard_union_eq hdisj hfinA hfinB, Nat.cast_add]

/-- Complement rule for `partialAvg` at $N \ge 1$. -/
lemma partialAvg_compl {A : Set ℕ} {N : ℕ} (hN : 1 ≤ N) :
    partialAvg Aᶜ N = 1 - partialAvg A N := by
  have hsum := partialAvg_union_disjoint (A := A) (B := Aᶜ) disjoint_compl_right N
  rw [Set.union_compl_self, partialAvg_univ hN] at hsum
  linarith

/-- Set-difference rule for `partialAvg` when $A \subseteq B$. -/
lemma partialAvg_sdiff {A B : Set ℕ} (h : A ⊆ B) (N : ℕ) :
    partialAvg (B \ A) N = partialAvg B N - partialAvg A N := by
  have hsum := partialAvg_union_disjoint (A := A) (B := B \ A) disjoint_sdiff_self_right N
  rw [Set.union_sdiff_cancel h] at hsum
  linarith

/-- Subadditivity of `partialAvg`. -/
lemma partialAvg_union_le (A B : Set ℕ) (N : ℕ) :
    partialAvg (A ∪ B) N ≤ partialAvg A N + partialAvg B N := by
  have hunion : A ∪ B = A ∪ (B \ A) := by
    ext x; simp only [Set.mem_union, Set.mem_sdiff]; tauto
  rw [hunion, partialAvg_union_disjoint disjoint_sdiff_self_right]
  exact add_le_add le_rfl (partialAvg_mono (Set.sdiff_subset : B \ A ⊆ B) N)

/-- Inclusion-exclusion identity for `partialAvg`. -/
lemma partialAvg_union_add_inter (A B : Set ℕ) (N : ℕ) :
    partialAvg (A ∪ B) N + partialAvg (A ∩ B) N = partialAvg A N + partialAvg B N := by
  have h1 := partialAvg_sdiff (A := A ∩ B) (B := B) Set.inter_subset_right N
  have hunion : A ∪ B = A ∪ (B \ (A ∩ B)) := by
    ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]; tauto
  have hdisj : Disjoint A (B \ (A ∩ B)) :=
    Set.disjoint_left.mpr fun x hxA hxB ↦ hxB.2 ⟨hxA, hxB.1⟩
  rw [hunion, partialAvg_union_disjoint hdisj, h1]
  ring

/-- Upper Cesàro limit $\nu^+(A) := \limsup_{N \to \infty} \nu_N(A)$, identified with
`Dynamics.upperNaturalDensity A`. -/
@[expose] noncomputable def upperCesaro (A : Set ℕ) : ℝ := Dynamics.upperNaturalDensity A

/-- Unfolding formula for `upperCesaro`. -/
lemma upperCesaro_def (A : Set ℕ) : upperCesaro A = Dynamics.upperNaturalDensity A := rfl

/-- Characterization of `upperCesaro A` as `Filter.limsup (partialAvg A) Filter.atTop`. -/
lemma upperCesaro_eq_limsup_partialAvg (A : Set ℕ) :
    upperCesaro A = Filter.limsup (partialAvg A) Filter.atTop := rfl

/-- Nonnegativity of `upperCesaro`. -/
lemma upperCesaro_nonneg (A : Set ℕ) : 0 ≤ upperCesaro A :=
  Dynamics.upperNaturalDensity_nonneg A

/-- Upper bound `upperCesaro A ≤ 1`. -/
lemma upperCesaro_le_one (A : Set ℕ) : upperCesaro A ≤ 1 :=
  Dynamics.upperNaturalDensity_le_one A

/-- Monotonicity of `upperCesaro` under set inclusion. -/
lemma upperCesaro_mono {A B : Set ℕ} (h : A ⊆ B) : upperCesaro A ≤ upperCesaro B :=
  Dynamics.upperNaturalDensity_mono h

@[simp] lemma upperCesaro_empty : upperCesaro ∅ = 0 :=
  Dynamics.upperNaturalDensity_empty

@[simp] lemma upperCesaro_univ : upperCesaro Set.univ = 1 :=
  Dynamics.upperNaturalDensity_univ

/-- Boundedness and coboundedness guards for `partialAvg A`. -/
lemma isBoundedUnder_le_partialAvg (A : Set ℕ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (partialAvg A) :=
  Dynamics.isBoundedUnder_prefixCardIcc_div A

lemma isCoboundedUnder_le_partialAvg (A : Set ℕ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (partialAvg A) :=
  Dynamics.isCoboundedUnder_prefixCardIcc_div A

lemma isBoundedUnder_ge_partialAvg (A : Set ℕ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (partialAvg A) :=
  Filter.isBoundedUnder_of ⟨0, partialAvg_nonneg A⟩

lemma isCoboundedUnder_ge_partialAvg (A : Set ℕ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (partialAvg A) :=
  Filter.isCoboundedUnder_ge_of_le Filter.atTop (partialAvg_le_one A)

/-- Finite sets have `upperCesaro A = 0`. -/
lemma upperCesaro_eq_zero_of_finite {A : Set ℕ} (hA : A.Finite) : upperCesaro A = 0 :=
  Dynamics.upperNaturalDensity_eq_zero_of_finite hA

/-- Subadditivity of `upperCesaro`. -/
lemma upperCesaro_union_le (A B : Set ℕ) :
    upperCesaro (A ∪ B) ≤ upperCesaro A + upperCesaro B := by
  rw [upperCesaro_eq_limsup_partialAvg, upperCesaro_eq_limsup_partialAvg,
    upperCesaro_eq_limsup_partialAvg]
  calc Filter.limsup (partialAvg (A ∪ B)) Filter.atTop
      ≤ Filter.limsup (fun N ↦ partialAvg A N + partialAvg B N) Filter.atTop :=
        Filter.limsup_le_limsup (Eventually.of_forall (partialAvg_union_le A B))
          (isCoboundedUnder_le_partialAvg _)
          (Filter.isBoundedUnder_le_add (isBoundedUnder_le_partialAvg A)
            (isBoundedUnder_le_partialAvg B))
    _ ≤ Filter.limsup (partialAvg A) Filter.atTop +
          Filter.limsup (partialAvg B) Filter.atTop :=
        _root_.limsup_add_le (isBoundedUnder_ge_partialAvg A) (isBoundedUnder_le_partialAvg A)
          (isCoboundedUnder_le_partialAvg B) (isBoundedUnder_le_partialAvg B)

/-- Lower Cesàro limit $\nu^-(A) := \liminf_{N \to \infty} \nu_N(A)$, identified with
`ProbabilityTheory.lowerAsymptoticDensity A`. -/
@[expose] noncomputable def lowerCesaro (A : Set ℕ) : ℝ :=
  ProbabilityTheory.lowerAsymptoticDensity A

/-- Unfolding formula for `lowerCesaro`. -/
lemma lowerCesaro_def (A : Set ℕ) :
    lowerCesaro A = ProbabilityTheory.lowerAsymptoticDensity A := rfl

private lemma tendsto_partialAvg_sub_Iic_div (A : Set ℕ) :
    Tendsto (fun N : ℕ ↦ ((Set.Iic N ∩ A).ncard : ℝ) / (N : ℝ) - partialAvg A N)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun N ↦ sub_nonneg.mpr ?_) (fun N ↦ ?_)
    tendsto_one_div_atTop_nhds_zero_nat
  · rw [partialAvg_def]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg N)
    rw [Dynamics.prefixCardIcc_def]
    exact Set.ncard_le_ncard (fun k ⟨hkA, _, hkN⟩ ↦ ⟨hkN, hkA⟩)
      ((Set.finite_Iic N).subset Set.inter_subset_left)
  · rw [partialAvg_def, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    have hsub : Set.Iic N ∩ A ⊆ (A ∩ Set.Icc 1 N) ∪ {0} := fun k ⟨hkN, hkA⟩ ↦ by
      rcases eq_or_ne k 0 with rfl | hk0
      · exact Or.inr rfl
      · exact Or.inl ⟨hkA, Nat.pos_of_ne_zero hk0, hkN⟩
    have hfin : (A ∩ Set.Icc 1 N).Finite := (Set.finite_Icc 1 N).subset Set.inter_subset_right
    have hcard : (Set.Iic N ∩ A).ncard ≤ Dynamics.prefixCardIcc A N + 1 := by
      calc (Set.Iic N ∩ A).ncard
          ≤ ((A ∩ Set.Icc 1 N) ∪ {0}).ncard :=
            Set.ncard_le_ncard hsub (hfin.union (Set.finite_singleton 0))
        _ ≤ (A ∩ Set.Icc 1 N).ncard + ({0} : Set ℕ).ncard := Set.ncard_union_le _ _
        _ = Dynamics.prefixCardIcc A N + 1 := by
            rw [Dynamics.prefixCardIcc_def, Set.ncard_singleton]
    have hcast : ((Set.Iic N ∩ A).ncard : ℝ) ≤ (Dynamics.prefixCardIcc A N : ℝ) + 1 := by
      exact_mod_cast hcard
    linarith

/-- Characterization of `lowerCesaro A` as `Filter.liminf (partialAvg A) Filter.atTop`. -/
lemma lowerCesaro_eq_liminf_partialAvg (A : Set ℕ) :
    lowerCesaro A = Filter.liminf (partialAvg A) Filter.atTop := by
  rw [lowerCesaro_def, ProbabilityTheory.lowerAsymptoticDensity_eq_liminf_Iic_div]
  let g : ℕ → ℝ := fun N ↦ ((Set.Iic N ∩ A).ncard : ℝ) / (N : ℝ)
  have hdiff := tendsto_partialAvg_sub_Iic_div A
  have hg_le : ∀ N : ℕ, g N ≤ 2 := fun N ↦ by
    rcases eq_or_ne N 0 with rfl | hN
    · simp [g]
    · have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      dsimp only [g]
      rw [div_le_iff₀ hpos]
      have hnc : (Set.Iic N ∩ A).ncard ≤ N + 1 := by
        calc (Set.Iic N ∩ A).ncard ≤ (Set.Iic N).ncard :=
              Set.ncard_le_ncard Set.inter_subset_left (Set.finite_Iic N)
          _ = N + 1 := by rw [← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
      have hcast : ((Set.Iic N ∩ A).ncard : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hnc
      have h1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN
      linarith
  have hle₁ : Filter.liminf (partialAvg A) Filter.atTop ≤ Filter.liminf g Filter.atTop := by
    refine Filter.liminf_le_liminf (Eventually.of_forall fun N ↦ ?_)
      (isBoundedUnder_ge_partialAvg A)
      (Filter.isCoboundedUnder_ge_of_le atTop hg_le)
    rw [partialAvg_def]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg N)
    rw [Dynamics.prefixCardIcc_def]
    exact Set.ncard_le_ncard (fun k ⟨hkA, _, hkN⟩ ↦ ⟨hkN, hkA⟩)
      ((Set.finite_Iic N).subset Set.inter_subset_left)
  have hle₂ : Filter.liminf g Filter.atTop ≤ Filter.liminf (partialAvg A) Filter.atTop := by
    have hadd := _root_.liminf_add_le hdiff.isBoundedUnder_ge hdiff.isBoundedUnder_le
      (isBoundedUnder_ge_partialAvg A) (isCoboundedUnder_ge_partialAvg A)
    rw [hdiff.limsup_eq, zero_add] at hadd
    rwa [show (fun N ↦ g N - partialAvg A N) + partialAvg A = g by funext N; simp [g]] at hadd
  exact le_antisymm hle₂ hle₁

/-- Nonnegativity of `lowerCesaro`. -/
lemma lowerCesaro_nonneg (A : Set ℕ) : 0 ≤ lowerCesaro A :=
  ProbabilityTheory.lowerAsymptoticDensity_nonneg A

/-- Upper bound `lowerCesaro A ≤ 1`. -/
lemma lowerCesaro_le_one (A : Set ℕ) : lowerCesaro A ≤ 1 :=
  ProbabilityTheory.lowerAsymptoticDensity_le_one A

/-- Monotonicity of `lowerCesaro` under set inclusion. -/
lemma lowerCesaro_mono {A B : Set ℕ} (h : A ⊆ B) : lowerCesaro A ≤ lowerCesaro B :=
  ProbabilityTheory.lowerAsymptoticDensity_mono h

/-- Lower Cesàro limit is bounded above by upper Cesàro limit: $\nu^-(A) \le \nu^+(A)$. -/
lemma lowerCesaro_le_upperCesaro (A : Set ℕ) : lowerCesaro A ≤ upperCesaro A :=
  ProbabilityTheory.lowerAsymptoticDensity_le_upperNaturalDensity A

@[simp] lemma lowerCesaro_empty : lowerCesaro ∅ = 0 :=
  ProbabilityTheory.lowerAsymptoticDensity_empty

@[simp] lemma lowerCesaro_univ : lowerCesaro Set.univ = 1 :=
  ProbabilityTheory.lowerAsymptoticDensity_univ

/-- Complement identity $\nu^+(A^c) = 1 - \nu^-(A)$. -/
lemma upperCesaro_compl (A : Set ℕ) : upperCesaro Aᶜ = 1 - lowerCesaro A :=
  ProbabilityTheory.upperNaturalDensity_compl_eq_one_sub_lowerAsymptoticDensity A

/-- Complement identity $\nu^-(A^c) = 1 - \nu^+(A)$. -/
lemma lowerCesaro_compl (A : Set ℕ) : lowerCesaro Aᶜ = 1 - upperCesaro A :=
  ProbabilityTheory.lowerAsymptoticDensity_compl_eq_one_sub_upperNaturalDensity A

/-- For $A \subseteq B$, $\nu^+(B \setminus A) \ge \nu^+(B) - \nu^+(A)$. -/
lemma upperCesaro_sdiff_ge {A B : Set ℕ} (h : A ⊆ B) :
    upperCesaro B - upperCesaro A ≤ upperCesaro (B \ A) := by
  have hunion : A ∪ (B \ A) = B := Set.union_sdiff_cancel h
  have hle := upperCesaro_union_le A (B \ A)
  rw [hunion] at hle
  linarith

/-- For $A \subseteq B$, $\nu^-(B \setminus A) \le \nu^-(B) - \nu^-(A)$. -/
lemma lowerCesaro_sdiff_le {A B : Set ℕ} (h : A ⊆ B) :
    lowerCesaro (B \ A) ≤ lowerCesaro B - lowerCesaro A := by
  rw [lowerCesaro_eq_liminf_partialAvg, lowerCesaro_eq_liminf_partialAvg,
    lowerCesaro_eq_liminf_partialAvg]
  have hsum : partialAvg B = partialAvg A + partialAvg (B \ A) := by
    funext N
    have := partialAvg_union_disjoint (A := A) (B := B \ A) disjoint_sdiff_self_right N
    rw [Set.union_sdiff_cancel h] at this
    exact this
  have hle := _root_.le_liminf_add (isBoundedUnder_ge_partialAvg A)
    (isBoundedUnder_le_partialAvg A) (isBoundedUnder_ge_partialAvg (B \ A))
    (isCoboundedUnder_ge_partialAvg (B \ A))
  rw [← hsum] at hle
  linarith

/-- The family $\mathcal{F}$ of subsets $A \subseteq \mathbb{N}$ whose Cesàro limit exists. -/
@[expose] def cesaroFamily : Set (Set ℕ) :=
  {A : Set ℕ | ∃ d : ℝ, ProbabilityTheory.HasAsymptoticDensity A d}

/-- The Cesàro limit functional $\nu(A)$ (`ProbabilityTheory.setAsymptoticDensity A`), returning
the Cesàro limit of $A$ when $A \in \mathcal{F}$ and $0$ otherwise. -/
@[expose] noncomputable def cesaroLimit (A : Set ℕ) : ℝ :=
  ProbabilityTheory.setAsymptoticDensity A

lemma cesaroFamily_def :
    cesaroFamily = {A : Set ℕ | ∃ d : ℝ, ProbabilityTheory.HasAsymptoticDensity A d} := rfl

lemma cesaroLimit_def (A : Set ℕ) :
    cesaroLimit A = ProbabilityTheory.setAsymptoticDensity A := rfl

@[simp] lemma mem_cesaroFamily_iff {A : Set ℕ} :
    A ∈ cesaroFamily ↔ ∃ d : ℝ, ProbabilityTheory.HasAsymptoticDensity A d := Iff.rfl

/-- Characterization $A \in \mathcal{F} \iff \nu^-(A) = \nu^+(A)$. -/
lemma mem_cesaroFamily_iff_lower_eq_upper {A : Set ℕ} :
    A ∈ cesaroFamily ↔ lowerCesaro A = upperCesaro A :=
  ProbabilityTheory.exists_hasAsymptoticDensity_iff_lower_eq_upper A

/-- Characterization of `A ∈ cesaroFamily` via convergence of `partialAvg A`. -/
lemma mem_cesaroFamily_iff_tendsto_partialAvg {A : Set ℕ} :
    A ∈ cesaroFamily ↔ ∃ d : ℝ, Tendsto (partialAvg A) atTop (𝓝 d) := by
  rw [mem_cesaroFamily_iff_lower_eq_upper, lowerCesaro_eq_liminf_partialAvg,
    upperCesaro_eq_limsup_partialAvg]
  refine ⟨fun heq ↦ ⟨Filter.liminf (partialAvg A) atTop,
      tendsto_of_le_liminf_of_limsup_le le_rfl heq.symm.le
        (isBoundedUnder_le_partialAvg A) (isBoundedUnder_ge_partialAvg A)⟩,
    fun ⟨d, hd⟩ ↦ by rw [hd.liminf_eq, hd.limsup_eq]⟩

/-- For $A \in \mathcal{F}$, $\nu_N(A) \to \nu(A)$ as $N \to \infty$. -/
lemma tendsto_partialAvg_cesaroLimit {A : Set ℕ} (hA : A ∈ cesaroFamily) :
    Tendsto (partialAvg A) atTop (𝓝 (cesaroLimit A)) := by
  obtain ⟨d, hd⟩ := mem_cesaroFamily_iff.mp hA
  have hlim : cesaroLimit A = d := hd.setAsymptoticDensity_eq
  have heq : lowerCesaro A = d ∧ upperCesaro A = d :=
    ⟨hd.lowerAsymptoticDensity_eq, hd.upperNaturalDensity_eq⟩
  rw [hlim]
  rw [lowerCesaro_eq_liminf_partialAvg] at heq
  rw [upperCesaro_eq_limsup_partialAvg] at heq
  exact tendsto_of_le_liminf_of_limsup_le heq.1.symm.le heq.2.le
    (isBoundedUnder_le_partialAvg A) (isBoundedUnder_ge_partialAvg A)

/-- For $A \in \mathcal{F}$, $\nu(A) = \nu^+(A)$. -/
lemma cesaroLimit_eq_upperCesaro {A : Set ℕ} (hA : A ∈ cesaroFamily) :
    cesaroLimit A = upperCesaro A :=
  (tendsto_partialAvg_cesaroLimit hA).limsup_eq.symm

/-- For $A \in \mathcal{F}$, $\nu(A) = \nu^-(A)$. -/
lemma cesaroLimit_eq_lowerCesaro {A : Set ℕ} (hA : A ∈ cesaroFamily) :
    cesaroLimit A = lowerCesaro A := by
  rw [lowerCesaro_eq_liminf_partialAvg]
  exact (tendsto_partialAvg_cesaroLimit hA).liminf_eq.symm

/-- If `partialAvg A` converges to `d`, then `A ∈ cesaroFamily` and `cesaroLimit A = d`. -/
lemma mem_cesaroFamily_and_cesaroLimit_eq_of_tendsto {A : Set ℕ} {d : ℝ}
    (h : Tendsto (partialAvg A) atTop (𝓝 d)) :
    A ∈ cesaroFamily ∧ cesaroLimit A = d := by
  have hmem : A ∈ cesaroFamily := mem_cesaroFamily_iff_tendsto_partialAvg.mpr ⟨d, h⟩
  exact ⟨hmem, tendsto_nhds_unique (tendsto_partialAvg_cesaroLimit hmem) h⟩

lemma cesaroLimit_nonneg (A : Set ℕ) : 0 ≤ cesaroLimit A :=
  ProbabilityTheory.setAsymptoticDensity_nonneg A

lemma cesaroLimit_le_one (A : Set ℕ) : cesaroLimit A ≤ 1 :=
  ProbabilityTheory.setAsymptoticDensity_le_one A

lemma cesaroLimit_mono {A B : Set ℕ} (hA : A ∈ cesaroFamily) (hB : B ∈ cesaroFamily)
    (hsub : A ⊆ B) : cesaroLimit A ≤ cesaroLimit B := by
  rw [cesaroLimit_eq_upperCesaro hA, cesaroLimit_eq_upperCesaro hB]
  exact upperCesaro_mono hsub

@[simp] lemma cesaroLimit_empty : cesaroLimit ∅ = 0 :=
  ProbabilityTheory.setAsymptoticDensity_empty

@[simp] lemma cesaroLimit_univ : cesaroLimit Set.univ = 1 :=
  ProbabilityTheory.setAsymptoticDensity_univ

lemma empty_mem_cesaroFamily : (∅ : Set ℕ) ∈ cesaroFamily :=
  ⟨0, ProbabilityTheory.hasAsymptoticDensity_empty⟩

lemma univ_mem_cesaroFamily : (Set.univ : Set ℕ) ∈ cesaroFamily :=
  ⟨1, ProbabilityTheory.hasAsymptoticDensity_univ⟩

/-- The null sets $\mathcal{N} := \{ A \in \mathcal{F} \mid \nu(A) = 0 \}$. -/
@[expose] def nullSets : Set (Set ℕ) :=
  {A : Set ℕ | ProbabilityTheory.HasAsymptoticDensity A 0}

lemma nullSets_def : nullSets = {A : Set ℕ | ProbabilityTheory.HasAsymptoticDensity A 0} := rfl

@[simp] lemma mem_nullSets_iff {A : Set ℕ} :
    A ∈ nullSets ↔ ProbabilityTheory.HasAsymptoticDensity A 0 := Iff.rfl

/-- Characterization $A \in \mathcal{N} \iff A \in \mathcal{F} \land \nu(A) = 0$. -/
lemma mem_nullSets_iff_mem_and_limit_zero {A : Set ℕ} :
    A ∈ nullSets ↔ A ∈ cesaroFamily ∧ cesaroLimit A = 0 := by
  refine ⟨fun h ↦ ⟨⟨0, h⟩, h.setAsymptoticDensity_eq⟩, fun ⟨hA, h0⟩ ↦ ?_⟩
  obtain ⟨d, hd⟩ := hA
  have hdeq : d = 0 := hd.setAsymptoticDensity_eq.symm.trans h0
  rwa [hdeq] at hd

/-- Characterization $A \in \mathcal{N} \iff \nu^+(A) = 0$. -/
lemma mem_nullSets_iff_upperCesaro_eq_zero {A : Set ℕ} :
    A ∈ nullSets ↔ upperCesaro A = 0 :=
  ProbabilityTheory.hasAsymptoticDensity_zero_iff_upper_eq_zero A

lemma empty_mem_nullSets : (∅ : Set ℕ) ∈ nullSets :=
  ProbabilityTheory.hasAsymptoticDensity_empty

lemma finite_mem_nullSets {A : Set ℕ} (hA : A.Finite) : A ∈ nullSets :=
  hA.hasAsymptoticDensity_zero

lemma mem_nullSets_subset {A B : Set ℕ} (hA : A ∈ nullSets) (hBA : B ⊆ A) : B ∈ nullSets := by
  rw [mem_nullSets_iff_upperCesaro_eq_zero] at hA ⊢
  exact le_antisymm ((upperCesaro_mono hBA).trans_eq hA) (upperCesaro_nonneg B)

lemma union_mem_nullSets {A B : Set ℕ} (hA : A ∈ nullSets) (hB : B ∈ nullSets) :
    A ∪ B ∈ nullSets := by
  rw [mem_nullSets_iff_upperCesaro_eq_zero] at hA hB ⊢
  exact le_antisymm ((upperCesaro_union_le A B).trans (by linarith)) (upperCesaro_nonneg _)

lemma inter_mem_nullSets_left {A : Set ℕ} (hA : A ∈ nullSets) (C : Set ℕ) :
    A ∩ C ∈ nullSets := mem_nullSets_subset hA Set.inter_subset_left

lemma sdiff_mem_nullSets_left {A : Set ℕ} (hA : A ∈ nullSets) (C : Set ℕ) :
    A \ C ∈ nullSets := mem_nullSets_subset hA Set.sdiff_subset

lemma upperCesaro_union_null {A : Set ℕ} (hA : A ∈ nullSets) (C : Set ℕ) :
    upperCesaro (A ∪ C) = upperCesaro C := by
  have hA0 : upperCesaro A = 0 := mem_nullSets_iff_upperCesaro_eq_zero.mp hA
  refine le_antisymm ?_ (upperCesaro_mono Set.subset_union_right)
  exact (upperCesaro_union_le A C).trans (by linarith)

lemma upperCesaro_sdiff_null {A : Set ℕ} (hA : A ∈ nullSets) (C : Set ℕ) :
    upperCesaro (C \ A) = upperCesaro C := by
  have hA0 : upperCesaro A = 0 := mem_nullSets_iff_upperCesaro_eq_zero.mp hA
  refine le_antisymm (upperCesaro_mono Set.sdiff_subset) ?_
  have hsub : C ⊆ A ∪ (C \ A) := fun x hx ↦ by by_cases h : x ∈ A <;> simp [hx, h]
  have hle := (upperCesaro_mono hsub).trans (upperCesaro_union_le A (C \ A))
  linarith

lemma lowerCesaro_union_null {A : Set ℕ} (hA : A ∈ nullSets) (C : Set ℕ) :
    lowerCesaro (A ∪ C) = lowerCesaro C := by
  have h := upperCesaro_sdiff_null hA Cᶜ
  have heq : Cᶜ \ A = (A ∪ C)ᶜ := by ext x; simp; tauto
  rw [heq, upperCesaro_compl, upperCesaro_compl] at h
  linarith

lemma lowerCesaro_sdiff_null {A : Set ℕ} (hA : A ∈ nullSets) (C : Set ℕ) :
    lowerCesaro (C \ A) = lowerCesaro C := by
  have h := upperCesaro_union_null hA Cᶜ
  have heq : A ∪ Cᶜ = (C \ A)ᶜ := by ext x; simp; tauto
  rw [heq, upperCesaro_compl, upperCesaro_compl] at h
  linarith

lemma compl_mem_cesaroFamily {A : Set ℕ} (hA : A ∈ cesaroFamily) : Aᶜ ∈ cesaroFamily := by
  obtain ⟨d, hd⟩ := hA; exact ⟨1 - d, hd.compl⟩

lemma cesaroLimit_compl {A : Set ℕ} (hA : A ∈ cesaroFamily) :
    cesaroLimit Aᶜ = 1 - cesaroLimit A := by
  rw [cesaroLimit_eq_upperCesaro (compl_mem_cesaroFamily hA), upperCesaro_compl,
    ← cesaroLimit_eq_lowerCesaro hA]

lemma union_mem_cesaroFamily_of_null {A C : Set ℕ} (hA : A ∈ nullSets) (hC : C ∈ cesaroFamily) :
    A ∪ C ∈ cesaroFamily := by
  rw [mem_cesaroFamily_iff_lower_eq_upper, lowerCesaro_union_null hA, upperCesaro_union_null hA]
  exact mem_cesaroFamily_iff_lower_eq_upper.mp hC

lemma sdiff_mem_cesaroFamily_of_null {A C : Set ℕ} (hA : A ∈ nullSets) (hC : C ∈ cesaroFamily) :
    C \ A ∈ cesaroFamily := by
  rw [mem_cesaroFamily_iff_lower_eq_upper, lowerCesaro_sdiff_null hA, upperCesaro_sdiff_null hA]
  exact mem_cesaroFamily_iff_lower_eq_upper.mp hC

lemma mem_cesaroFamily_of_symmDiff_null {A B : Set ℕ} (hAB : A ∆ B ∈ nullSets)
    (hA : A ∈ cesaroFamily) : B ∈ cesaroFamily ∧ cesaroLimit B = cesaroLimit A := by
  have hsub₁ : A \ B ∈ nullSets :=
    mem_nullSets_subset hAB (fun x hx ↦ Or.inl hx)
  have hsub₂ : B \ A ∈ nullSets :=
    mem_nullSets_subset hAB (fun x hx ↦ Or.inr hx)
  have heqB : B = (B \ A) ∪ (A \ (A \ B)) := by ext x; simp; tauto
  have hBmem : B ∈ cesaroFamily := by
    rw [heqB]
    exact union_mem_cesaroFamily_of_null hsub₂ (sdiff_mem_cesaroFamily_of_null hsub₁ hA)
  refine ⟨hBmem, ?_⟩
  rw [cesaroLimit_eq_upperCesaro hBmem, cesaroLimit_eq_upperCesaro hA, heqB,
    upperCesaro_union_null hsub₂, upperCesaro_sdiff_null hsub₁]

lemma sdiff_mem_cesaroFamily {A B : Set ℕ} (hAB : A ⊆ B) (hA : A ∈ cesaroFamily)
    (hB : B ∈ cesaroFamily) : B \ A ∈ cesaroFamily :=
  mem_cesaroFamily_iff_tendsto_partialAvg.mpr
    ⟨cesaroLimit B - cesaroLimit A,
      ((tendsto_partialAvg_cesaroLimit hB).sub (tendsto_partialAvg_cesaroLimit hA)).congr
        (fun N ↦ (partialAvg_sdiff hAB N).symm)⟩

lemma cesaroLimit_sdiff {A B : Set ℕ} (hAB : A ⊆ B) (hA : A ∈ cesaroFamily)
    (hB : B ∈ cesaroFamily) : cesaroLimit (B \ A) = cesaroLimit B - cesaroLimit A :=
  (mem_cesaroFamily_and_cesaroLimit_eq_of_tendsto
    (((tendsto_partialAvg_cesaroLimit hB).sub (tendsto_partialAvg_cesaroLimit hA)).congr
      (fun N ↦ (partialAvg_sdiff hAB N).symm))).2

lemma union_mem_cesaroFamily_of_disjoint {A B : Set ℕ} (hd : Disjoint A B)
    (hA : A ∈ cesaroFamily) (hB : B ∈ cesaroFamily) : A ∪ B ∈ cesaroFamily :=
  mem_cesaroFamily_iff_tendsto_partialAvg.mpr
    ⟨cesaroLimit A + cesaroLimit B,
      ((tendsto_partialAvg_cesaroLimit hA).add (tendsto_partialAvg_cesaroLimit hB)).congr
        (fun N ↦ (partialAvg_union_disjoint hd N).symm)⟩

lemma cesaroLimit_union_of_disjoint {A B : Set ℕ} (hd : Disjoint A B)
    (hA : A ∈ cesaroFamily) (hB : B ∈ cesaroFamily) :
    cesaroLimit (A ∪ B) = cesaroLimit A + cesaroLimit B :=
  (mem_cesaroFamily_and_cesaroLimit_eq_of_tendsto
    (((tendsto_partialAvg_cesaroLimit hA).add (tendsto_partialAvg_cesaroLimit hB)).congr
      (fun N ↦ (partialAvg_union_disjoint hd N).symm))).2

/-! ### Unit-interval extrema `[0, 1]` -/

/-- Supremum in $[0, 1]$, returning $0$ on the empty set and `sSup S` on nonempty sets. -/
@[expose] noncomputable def unitSup (S : Set ℝ) : ℝ := by
  classical exact if S.Nonempty then sSup S else 0

/-- Infimum in $[0, 1]$, returning $1$ on the empty set and `sInf S` on nonempty sets. -/
@[expose] noncomputable def unitInf (S : Set ℝ) : ℝ := by
  classical exact if S.Nonempty then sInf S else 1

lemma unitSup_def (S : Set ℝ) :
    unitSup S = by classical exact if S.Nonempty then sSup S else 0 := rfl

lemma unitInf_def (S : Set ℝ) :
    unitInf S = by classical exact if S.Nonempty then sInf S else 1 := rfl

@[simp] lemma unitSup_empty : unitSup ∅ = 0 := by
  classical simp [unitSup_def]

@[simp] lemma unitInf_empty : unitInf ∅ = 1 := by
  classical simp [unitInf_def]

lemma unitSup_of_nonempty {S : Set ℝ} (hS : S.Nonempty) : unitSup S = sSup S := by
  classical simp [unitSup_def, hS]

lemma unitInf_of_nonempty {S : Set ℝ} (hS : S.Nonempty) : unitInf S = sInf S := by
  classical simp [unitInf_def, hS]

lemma le_unitSup {S : Set ℝ} (hB : BddAbove S) {x : ℝ} (hx : x ∈ S) : x ≤ unitSup S := by
  rw [unitSup_of_nonempty ⟨x, hx⟩]
  exact le_csSup hB hx

lemma unitSup_le {S : Set ℝ} {b : ℝ} (h0 : 0 ≤ b) (hb : ∀ x ∈ S, x ≤ b) : unitSup S ≤ b := by
  by_cases hS : S.Nonempty
  · rw [unitSup_of_nonempty hS]; exact csSup_le hS hb
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, unitSup_empty]; exact h0

lemma unitInf_le {S : Set ℝ} (hB : BddBelow S) {x : ℝ} (hx : x ∈ S) : unitInf S ≤ x := by
  rw [unitInf_of_nonempty ⟨x, hx⟩]
  exact csInf_le hB hx

lemma le_unitInf {S : Set ℝ} {b : ℝ} (h1 : b ≤ 1) (hb : ∀ x ∈ S, b ≤ x) : b ≤ unitInf S := by
  by_cases hS : S.Nonempty
  · rw [unitInf_of_nonempty hS]; exact le_csInf hS hb
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, unitInf_empty]; exact h1

lemma unitSup_nonneg {S : Set ℝ} (hB : BddAbove S) (hS : ∀ x ∈ S, 0 ≤ x) : 0 ≤ unitSup S := by
  by_cases hne : S.Nonempty
  · obtain ⟨x, hx⟩ := hne
    exact (hS x hx).trans (le_unitSup hB hx)
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

lemma unitSup_le_one {S : Set ℝ} (hS : ∀ x ∈ S, x ≤ 1) : unitSup S ≤ 1 :=
  unitSup_le zero_le_one hS

lemma unitInf_nonneg {S : Set ℝ} (hS : ∀ x ∈ S, 0 ≤ x) : 0 ≤ unitInf S :=
  le_unitInf zero_le_one hS

lemma unitInf_le_one {S : Set ℝ} (hB : BddBelow S) (hS : ∀ x ∈ S, x ≤ 1) : unitInf S ≤ 1 := by
  by_cases hne : S.Nonempty
  · obtain ⟨x, hx⟩ := hne
    exact (unitInf_le hB hx).trans (hS x hx)
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

lemma unitInf_image_one_sub {S : Set ℝ} (hS : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1) :
    unitInf ((fun x ↦ 1 - x) '' S) = 1 - unitSup S := by
  by_cases hne : S.Nonempty
  · have himg : ((fun x ↦ 1 - x) '' S).Nonempty := hne.image _
    rw [unitInf_of_nonempty himg, unitSup_of_nonempty hne]
    have hba : BddAbove S := ⟨1, fun x hx ↦ (hS x hx).2⟩
    have hbb : BddBelow ((fun x ↦ 1 - x) '' S) :=
      ⟨0, by rintro _ ⟨x, hx, rfl⟩; linarith [(hS x hx).2]⟩
    refine le_antisymm ?_ ?_
    · rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
      exact csSup_le hne fun x hx ↦ by
        have := csInf_le hbb (Set.mem_image_of_mem _ hx)
        linarith
    · refine le_csInf himg ?_
      rintro _ ⟨x, hx, rfl⟩
      linarith [le_csSup hba hx]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, unitInf_empty, unitSup_empty]
    ring

lemma unitSup_image_one_sub {S : Set ℝ} (hS : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1) :
    unitSup ((fun x ↦ 1 - x) '' S) = 1 - unitInf S := by
  by_cases hne : S.Nonempty
  · have himg : ((fun x ↦ 1 - x) '' S).Nonempty := hne.image _
    rw [unitSup_of_nonempty himg, unitInf_of_nonempty hne]
    have hbb : BddBelow S := ⟨0, fun x hx ↦ (hS x hx).1⟩
    have hba : BddAbove ((fun x ↦ 1 - x) '' S) :=
      ⟨1, by rintro _ ⟨x, hx, rfl⟩; linarith [(hS x hx).1]⟩
    refine le_antisymm (csSup_le himg ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      linarith [csInf_le hbb hx]
    · rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
      exact le_csInf hne fun x hx ↦ by
        have := le_csSup hba (Set.mem_image_of_mem _ hx)
        linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, unitInf_empty, unitSup_empty]
    ring

/-! ### Run-length gap functions $P_A$ and $Q_A$ -/

/-- The smallest positive integer $k > 0$ such that $N + k \in A$, or $\top$ in `ℕ∞` if no such
integer exists ($P_A(N)$ in Section 2). -/
@[expose] noncomputable def nextOneGap (A : Set ℕ) (N : ℕ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | 0 < k ∧ N + k ∈ A})

/-- The smallest positive integer $k > 0$ such that $N + k \notin A$, or $\top$ in `ℕ∞` if no
such integer exists ($Q_A(N)$ in Section 2). -/
@[expose] noncomputable def nextZeroGap (A : Set ℕ) (N : ℕ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | 0 < k ∧ N + k ∉ A})

lemma nextOneGap_def (A : Set ℕ) (N : ℕ) :
    nextOneGap A N = sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | 0 < k ∧ N + k ∈ A}) := rfl

lemma nextZeroGap_def (A : Set ℕ) (N : ℕ) :
    nextZeroGap A N = sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | 0 < k ∧ N + k ∉ A}) := rfl

lemma nextZeroGap_eq_nextOneGap_compl (A : Set ℕ) (N : ℕ) :
    nextZeroGap A N = nextOneGap Aᶜ N := rfl

lemma nextOneGap_le_of_mem {A : Set ℕ} {N k : ℕ} (hk : 0 < k) (hmem : N + k ∈ A) :
    nextOneGap A N ≤ k :=
  sInf_le ⟨k, ⟨hk, hmem⟩, rfl⟩

lemma nextOneGap_pos (A : Set ℕ) (N : ℕ) : 0 < nextOneGap A N := by
  refine lt_of_lt_of_le zero_lt_one ?_
  rw [nextOneGap_def, le_sInf_iff]
  rintro _ ⟨k, ⟨hk, _⟩, rfl⟩
  exact_mod_cast hk

lemma nextOneGap_antitone_set {A B : Set ℕ} (h : A ⊆ B) (N : ℕ) :
    nextOneGap B N ≤ nextOneGap A N :=
  sInf_le_sInf fun _ ⟨k, ⟨hk, hkA⟩, hk_eq⟩ ↦ ⟨k, ⟨hk, h hkA⟩, hk_eq⟩

lemma nextOneGap_eq_top_iff {A : Set ℕ} {N : ℕ} :
    nextOneGap A N = ⊤ ↔ ∀ k : ℕ, 0 < k → N + k ∉ A := by
  rw [nextOneGap_def, sInf_eq_top]
  refine ⟨fun h k hk hkA ↦ ?_, fun h _ ⟨k, ⟨hk, hkA⟩, _⟩ ↦ absurd hkA (h k hk)⟩
  exact ENat.natCast_ne_top k (h k ⟨k, ⟨hk, hkA⟩, rfl⟩)

lemma nextOneGap_lt_top_iff {A : Set ℕ} {N : ℕ} :
    nextOneGap A N < ⊤ ↔ ∃ k : ℕ, 0 < k ∧ N + k ∈ A := by
  rw [lt_top_iff_ne_top, ne_eq, nextOneGap_eq_top_iff]
  push Not; rfl

/-- If $A$ is infinite, then $P_A(N) < \top$ for every $N$. -/
lemma nextOneGap_lt_top_of_infinite {A : Set ℕ} (hA : A.Infinite) (N : ℕ) :
    nextOneGap A N < ⊤ := by
  rw [nextOneGap_lt_top_iff]
  obtain ⟨m, hmA, hmgt⟩ := hA.exists_gt N
  exact ⟨m - N, Nat.sub_pos_of_lt hmgt, by rwa [Nat.add_sub_of_le hmgt.le]⟩

/-- When `nextOneGap A N = (k : ℕ∞)`, we have `0 < k`, `N + k ∈ A`, and no $j \in (0, k)$ has
$N + j \in A$. -/
lemma nextOneGap_spec {A : Set ℕ} {N k : ℕ} (h : nextOneGap A N = k) :
    0 < k ∧ N + k ∈ A ∧ ∀ j : ℕ, 0 < j → j < k → N + j ∉ A := by
  classical
  have hkpos : 0 < k := Nat.cast_pos.mp (h ▸ nextOneGap_pos A N)
  have hne : {j : ℕ | 0 < j ∧ N + j ∈ A}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have htop : nextOneGap A N = ⊤ := nextOneGap_eq_top_iff.mpr fun j hj hjA ↦ by
      have : j ∈ (∅ : Set ℕ) := hempty ▸ ⟨hj, hjA⟩; exact this
    exact ENat.natCast_ne_top k (h.symm.trans htop)
  let m := Nat.find hne
  have hm : 0 < m ∧ N + m ∈ A := Nat.find_spec hne
  have hm_eq : (m : ℕ∞) = nextOneGap A N := by
    refine le_antisymm ?_ (nextOneGap_le_of_mem hm.1 hm.2)
    rw [nextOneGap_def, le_sInf_iff]
    rintro _ ⟨j, hj, rfl⟩
    exact Nat.cast_le.mpr (Nat.find_min' hne hj)
  have hmk : m = k := Nat.cast_injective (hm_eq.trans h)
  refine ⟨hkpos, hmk ▸ hm.2, fun j hj hjlt hjA ↦ ?_⟩
  have hjlt' : j < m := by omega
  exact Nat.find_min hne hjlt' ⟨hj, hjA⟩

/-! ### Chain closures $\mathcal{T}_\cup$, $\mathcal{T}_\cap$, $\mathcal{T}_*$ and `basicfacts` -/

/-- Closure of a family $\mathcal{T}$ under arbitrary unions:
$\mathcal{T}_\cup := \{\bigcup \mathcal{C} \mid \mathcal{C} \subseteq \mathcal{T}\}$. -/
@[expose] def chainUnionClosure (T : Set (Set ℕ)) : Set (Set ℕ) :=
  {B : Set ℕ | ∃ C ⊆ T, B = ⋃₀ C}

/-- Closure of a family $\mathcal{T}$ under arbitrary intersections:
$\mathcal{T}_\cap := \{\bigcap \mathcal{C} \mid \mathcal{C} \subseteq \mathcal{T}\}$. -/
@[expose] def chainInterClosure (T : Set (Set ℕ)) : Set (Set ℕ) :=
  {B : Set ℕ | ∃ C ⊆ T, B = ⋂₀ C}

/-- Combined union-and-intersection closure
$\mathcal{T}_* := \mathcal{T}_\cup \cup \mathcal{T}_\cap$. -/
@[expose] def chainClosure (T : Set (Set ℕ)) : Set (Set ℕ) :=
  chainUnionClosure T ∪ chainInterClosure T

lemma chainUnionClosure_def (T : Set (Set ℕ)) :
    chainUnionClosure T = {B : Set ℕ | ∃ C ⊆ T, B = ⋃₀ C} := rfl

lemma chainInterClosure_def (T : Set (Set ℕ)) :
    chainInterClosure T = {B : Set ℕ | ∃ C ⊆ T, B = ⋂₀ C} := rfl

lemma chainClosure_def (T : Set (Set ℕ)) :
    chainClosure T = chainUnionClosure T ∪ chainInterClosure T := rfl

@[simp] lemma mem_chainUnionClosure {T : Set (Set ℕ)} {B : Set ℕ} :
    B ∈ chainUnionClosure T ↔ ∃ C ⊆ T, B = ⋃₀ C := Iff.rfl

@[simp] lemma mem_chainInterClosure {T : Set (Set ℕ)} {B : Set ℕ} :
    B ∈ chainInterClosure T ↔ ∃ C ⊆ T, B = ⋂₀ C := Iff.rfl

@[simp] lemma mem_chainClosure {T : Set (Set ℕ)} {B : Set ℕ} :
    B ∈ chainClosure T ↔ B ∈ chainUnionClosure T ∨ B ∈ chainInterClosure T := Iff.rfl

lemma subset_chainUnionClosure (T : Set (Set ℕ)) : T ⊆ chainUnionClosure T :=
  fun A hA ↦ ⟨{A}, Set.singleton_subset_iff.mpr hA, (Set.sUnion_singleton A).symm⟩

lemma subset_chainInterClosure (T : Set (Set ℕ)) : T ⊆ chainInterClosure T :=
  fun A hA ↦ ⟨{A}, Set.singleton_subset_iff.mpr hA, (Set.sInter_singleton A).symm⟩

lemma subset_chainClosure (T : Set (Set ℕ)) : T ⊆ chainClosure T :=
  (subset_chainUnionClosure T).trans Set.subset_union_left

lemma empty_mem_chainUnionClosure (T : Set (Set ℕ)) : ∅ ∈ chainUnionClosure T :=
  ⟨∅, Set.empty_subset T, Set.sUnion_empty.symm⟩

lemma univ_mem_chainInterClosure (T : Set (Set ℕ)) : Set.univ ∈ chainInterClosure T :=
  ⟨∅, Set.empty_subset T, Set.sInter_empty.symm⟩

lemma empty_mem_chainClosure (T : Set (Set ℕ)) : ∅ ∈ chainClosure T :=
  Or.inl (empty_mem_chainUnionClosure T)

lemma univ_mem_chainClosure (T : Set (Set ℕ)) : Set.univ ∈ chainClosure T :=
  Or.inr (univ_mem_chainInterClosure T)

private lemma chain_compare {T : Set (Set ℕ)} (hT : IsChain (· ⊆ ·) T)
    {A B : Set ℕ} (hA : A ∈ T) (hB : B ∈ T) : A ⊆ B ∨ B ⊆ A :=
  hT.total hA hB

private lemma mem_sUnion_compare_chain {T : Set (Set ℕ)} (hT : IsChain (· ⊆ ·) T)
    {A : Set ℕ} (hA : A ∈ T) {C : Set (Set ℕ)} (hCT : C ⊆ T) :
    A ⊆ ⋃₀ C ∨ ⋃₀ C ⊆ A := by
  by_cases h : ∃ D ∈ C, A ⊆ D
  · obtain ⟨D, hDC, hAD⟩ := h; exact Or.inl (hAD.trans (Set.subset_sUnion_of_mem hDC))
  · push Not at h; right; refine Set.sUnion_subset fun D hDC ↦ ?_
    rcases chain_compare hT hA (hCT hDC) with hAD | hDA
    · exact (h D hDC hAD).elim
    · exact hDA

private lemma mem_sInter_compare_chain {T : Set (Set ℕ)} (hT : IsChain (· ⊆ ·) T)
    {A : Set ℕ} (hA : A ∈ T) {C : Set (Set ℕ)} (hCT : C ⊆ T) :
    ⋂₀ C ⊆ A ∨ A ⊆ ⋂₀ C := by
  by_cases h : ∃ D ∈ C, D ⊆ A
  · obtain ⟨D, hDC, hDA⟩ := h; exact Or.inl ((Set.sInter_subset_of_mem hDC).trans hDA)
  · push Not at h; right; refine Set.subset_sInter fun D hDC ↦ ?_
    rcases chain_compare hT hA (hCT hDC) with hAD | hDA
    · exact hAD
    · exact (h D hDC hDA).elim

/-- **Lemma `basicfacts` (Part 1)**: If $\mathcal{T}$ is a chain, then $\mathcal{T}_\cup$,
$\mathcal{T}_\cap$, and $\mathcal{T}_*$ are chains. -/
theorem basicfacts_isChain {T : Set (Set ℕ)} (hT : IsChain (· ⊆ ·) T) :
    IsChain (· ⊆ ·) (chainUnionClosure T) ∧ IsChain (· ⊆ ·) (chainInterClosure T) ∧
      IsChain (· ⊆ ·) (chainClosure T) := by
  have hU : IsChain (· ⊆ ·) (chainUnionClosure T) := by
    rintro A ⟨C₁, hC₁, rfl⟩ B ⟨C₂, hC₂, rfl⟩ _
    by_cases h : ∀ D ∈ C₁, D ⊆ ⋃₀ C₂
    · exact Or.inl (Set.sUnion_subset h)
    · push Not at h; obtain ⟨D, hDC₁, hnot⟩ := h; right
      rcases mem_sUnion_compare_chain hT (hC₁ hDC₁) hC₂ with hsub | hsup
      · exact (hnot hsub).elim
      · exact hsup.trans (Set.subset_sUnion_of_mem hDC₁)
  have hI : IsChain (· ⊆ ·) (chainInterClosure T) := by
    rintro A ⟨C₁, hC₁, rfl⟩ B ⟨C₂, hC₂, rfl⟩ _
    by_cases h : ∀ D ∈ C₂, ⋂₀ C₁ ⊆ D
    · exact Or.inl (Set.subset_sInter h)
    · push Not at h; obtain ⟨D, hDC₂, hnot⟩ := h; right
      rcases mem_sInter_compare_chain hT (hC₂ hDC₂) hC₁ with hsub | hsup
      · exact (hnot hsub).elim
      · exact (Set.sInter_subset_of_mem hDC₂).trans hsup
  have hUI : ∀ {A B : Set ℕ}, A ∈ chainInterClosure T → B ∈ chainUnionClosure T →
      A ⊆ B ∨ B ⊆ A := by
    rintro _ _ ⟨C₁, hC₁, rfl⟩ ⟨C₂, hC₂, rfl⟩
    by_cases h : ∃ D₁ ∈ C₁, ∃ D₂ ∈ C₂, D₁ ⊆ D₂
    · obtain ⟨D₁, h₁, D₂, h₂, hD⟩ := h
      exact Or.inl ((Set.sInter_subset_of_mem h₁).trans (hD.trans (Set.subset_sUnion_of_mem h₂)))
    · push Not at h; right
      refine Set.sUnion_subset fun D₂ h₂ ↦ Set.subset_sInter fun D₁ h₁ ↦ ?_
      rcases chain_compare hT (hC₁ h₁) (hC₂ h₂) with h12 | h21
      · exact (h D₁ h₁ D₂ h₂ h12).elim
      · exact h21
  refine ⟨hU, hI, fun A hA B hB hne ↦ ?_⟩
  rcases hA with hAu | hAi <;> rcases hB with hBu | hBi
  · exact hU hAu hBu hne
  · exact (hUI hBi hAu).symm
  · exact hUI hAi hBu
  · exact hI hAi hBi hne

/-- **Lemma `basicfacts` (Part 2)**: If $\mathcal{T}$ is a chain, then $\mathcal{T}_*$ is closed
under arbitrary unions and arbitrary intersections. -/
theorem basicfacts_closed {T : Set (Set ℕ)} (hT : IsChain (· ⊆ ·) T) {C : Set (Set ℕ)}
    (hC : C ⊆ chainClosure T) : ⋃₀ C ∈ chainClosure T ∧ ⋂₀ C ∈ chainClosure T := by
  have hchain_I := (basicfacts_isChain hT).2.1
  have hIU : ∀ {D : Set (Set ℕ)}, D ⊆ chainInterClosure T → ⋃₀ D ∈ chainClosure T := by
    intro D hDT
    by_cases hmem : ⋃₀ D ∈ chainInterClosure T
    · exact Or.inr hmem
    · refine Or.inl ⟨{A' ∈ T | A' ⊆ ⋃₀ D}, fun _ h ↦ h.1, Set.Subset.antisymm ?_ ?_⟩
      · refine Set.sUnion_subset fun A hAD ↦ ?_
        obtain ⟨E, hET, rfl⟩ := hDT hAD
        have hex : ∃ A' ∈ E, ¬ (⋃₀ D ⊆ A') := by
          by_contra hall; push Not at hall
          have hle : ⋃₀ D ⊆ ⋂₀ E := Set.subset_sInter hall
          have hge : ⋂₀ E ⊆ ⋃₀ D := Set.subset_sUnion_of_mem hAD
          exact hmem (le_antisymm hge hle ▸ hDT hAD)
        obtain ⟨A', hA'E, hnot⟩ := hex
        have hA'D : A' ⊆ ⋃₀ D := by
          have hsub : ∀ X ∈ D, X ⊆ A' ∨ A' ⊆ X := fun X hXD ↦ by
            by_cases hEq : X = A'
            · exact Or.inl hEq.le
            · exact hchain_I (hDT hXD) (subset_chainInterClosure T (hET hA'E)) hEq
          by_cases hall : ∀ X ∈ D, X ⊆ A'
          · exact (hnot (Set.sUnion_subset hall)).elim
          · push Not at hall; obtain ⟨X, hXD, hnotX⟩ := hall
            rcases hsub X hXD with h1 | h2
            · exact (hnotX h1).elim
            · exact h2.trans (Set.subset_sUnion_of_mem hXD)
        exact (Set.sInter_subset_of_mem hA'E).trans
          (Set.subset_sUnion_of_mem ⟨hET hA'E, hA'D⟩)
      · exact Set.sUnion_subset fun _ h ↦ h.2
  have hUI : ∀ {D : Set (Set ℕ)}, D ⊆ chainUnionClosure T → ⋂₀ D ∈ chainClosure T := by
    intro D hDT
    by_cases hmem : ⋂₀ D ∈ chainUnionClosure T
    · exact Or.inl hmem
    · refine Or.inr ⟨{A' ∈ T | ⋂₀ D ⊆ A'}, fun _ h ↦ h.1, Set.Subset.antisymm ?_ ?_⟩
      · exact Set.subset_sInter fun _ h ↦ h.2
      · refine Set.subset_sInter fun A hAD ↦ ?_
        obtain ⟨E, hET, rfl⟩ := hDT hAD
        have hex : ∃ A' ∈ E, ¬ (A' ⊆ ⋂₀ D) := by
          by_contra hall; push Not at hall
          have hge : ⋃₀ E ⊆ ⋂₀ D := Set.sUnion_subset hall
          have hle : ⋂₀ D ⊆ ⋃₀ E := Set.sInter_subset_of_mem hAD
          exact hmem (le_antisymm hle hge ▸ hDT hAD)
        obtain ⟨A', hA'E, hnot⟩ := hex
        have hDA' : ⋂₀ D ⊆ A' := by
          have hU := (basicfacts_isChain hT).1
          by_cases hall : ∀ X ∈ D, A' ⊆ X
          · exact (hnot (Set.subset_sInter hall)).elim
          · push Not at hall; obtain ⟨X, hXD, hnotX⟩ := hall
            by_cases hEq : A' = X
            · exact (hnotX hEq.le).elim
            · rcases hU (subset_chainUnionClosure T (hET hA'E)) (hDT hXD) hEq with h1 | h2
              · exact (hnotX h1).elim
              · exact (Set.sInter_subset_of_mem hXD).trans h2
        exact (Set.sInter_subset_of_mem
          (show A' ∈ {A' ∈ T | ⋂₀ D ⊆ A'} from ⟨hET hA'E, hDA'⟩)).trans
            (Set.subset_sUnion_of_mem hA'E)
  have hstar := (basicfacts_isChain hT).2.2
  refine ⟨?_, ?_⟩
  · let C₁ := C ∩ chainInterClosure T
    let C₂ := C ∩ chainUnionClosure T
    have hUnion : ⋃₀ C = ⋃₀ C₁ ∪ ⋃₀ C₂ := by
      ext x; simp only [Set.mem_sUnion, Set.mem_union, Set.mem_inter_iff, C₁, C₂]
      constructor
      · rintro ⟨A, hAC, hxA⟩
        rcases hC hAC with hAu | hAi
        · exact Or.inr ⟨A, ⟨hAC, hAu⟩, hxA⟩
        · exact Or.inl ⟨A, ⟨hAC, hAi⟩, hxA⟩
      · rintro (⟨A, ⟨hAC, _⟩, hxA⟩ | ⟨A, ⟨hAC, _⟩, hxA⟩) <;> exact ⟨A, hAC, hxA⟩
    have hb₁ : ⋃₀ C₁ ∈ chainClosure T := hIU Set.inter_subset_right
    have hb₂ : ⋃₀ C₂ ∈ chainClosure T := by
      refine Or.inl ⟨⋃₀ {E : Set (Set ℕ) | ∃ B ∈ C₂, E ⊆ T ∧ B = ⋃₀ E}, ?_, ?_⟩
      · rintro A ⟨E, ⟨B, _, hET, _⟩, hAE⟩; exact hET hAE
      · ext x; simp only [Set.mem_sUnion]
        constructor
        · rintro ⟨B, hBC₂, hxB⟩
          obtain ⟨E, hET, hBeq⟩ := hBC₂.2
          obtain ⟨A, hAE, hxA⟩ := Set.mem_sUnion.mp (hBeq ▸ hxB)
          exact ⟨A, ⟨E, ⟨B, hBC₂, hET, hBeq⟩, hAE⟩, hxA⟩
        · rintro ⟨A, ⟨E, ⟨B, hBC₂, _, hBeq⟩, hAE⟩, hxA⟩
          exact ⟨B, hBC₂, hBeq ▸ Set.mem_sUnion.mpr ⟨A, hAE, hxA⟩⟩
    rw [hUnion]
    by_cases hEq : ⋃₀ C₁ = ⋃₀ C₂
    · rwa [hEq, Set.union_self]
    · rcases hstar hb₁ hb₂ hEq with h12 | h21
      · rwa [Set.union_eq_right.mpr h12]
      · rwa [Set.union_eq_left.mpr h21]
  · let C₁ := C ∩ chainUnionClosure T
    let C₂ := C ∩ chainInterClosure T
    have hInter : ⋂₀ C = ⋂₀ C₁ ∩ ⋂₀ C₂ := by
      ext x; simp only [Set.mem_sInter, Set.mem_inter_iff, C₁, C₂]
      constructor
      · intro hx
        exact ⟨fun A hA ↦ hx A hA.1, fun A hA ↦ hx A hA.1⟩
      · intro hx A hAC
        rcases hC hAC with hAu | hAi
        · exact hx.1 A ⟨hAC, hAu⟩
        · exact hx.2 A ⟨hAC, hAi⟩
    have hb₁ : ⋂₀ C₁ ∈ chainClosure T := hUI Set.inter_subset_right
    have hb₂ : ⋂₀ C₂ ∈ chainClosure T := by
      refine Or.inr ⟨⋃₀ {E : Set (Set ℕ) | ∃ B ∈ C₂, E ⊆ T ∧ B = ⋂₀ E}, ?_, ?_⟩
      · rintro A ⟨E, ⟨B, _, hET, _⟩, hAE⟩; exact hET hAE
      · ext x; simp only [Set.mem_sInter]
        constructor
        · intro hx A hAE
          obtain ⟨E, ⟨B, hBC₂, _, hBeq⟩, hAE'⟩ := hAE
          exact (hBeq ▸ hx B hBC₂) A hAE'
        · intro hx B hBC₂
          obtain ⟨E, hET, hBeq⟩ := hBC₂.2
          rw [hBeq]; exact fun A hAE ↦ hx A ⟨E, ⟨B, hBC₂, hET, hBeq⟩, hAE⟩
    rw [hInter]
    by_cases hEq : ⋂₀ C₁ = ⋂₀ C₂
    · rwa [hEq, Set.inter_self]
    · rcases hstar hb₁ hb₂ hEq with h12 | h21
      · rwa [Set.inter_eq_left.mpr h12]
      · rwa [Set.inter_eq_right.mpr h21]

/-! ### Pseudo-metric $d_\nu$ -/

/-- Pseudo-metric $d_\nu(B, C) := \nu^+(B \triangle C)$ on $\mathcal{P}(\mathbb{N})$. -/
@[expose] noncomputable def cesaroDist (B C : Set ℕ) : ℝ := upperCesaro (B ∆ C)

lemma cesaroDist_def (B C : Set ℕ) : cesaroDist B C = upperCesaro (B ∆ C) := rfl

@[simp] lemma cesaroDist_self (B : Set ℕ) : cesaroDist B B = 0 := by
  simp [cesaroDist_def]

lemma cesaroDist_comm (B C : Set ℕ) : cesaroDist B C = cesaroDist C B := by
  rw [cesaroDist_def, cesaroDist_def, symmDiff_comm]

lemma cesaroDist_nonneg (B C : Set ℕ) : 0 ≤ cesaroDist B C := upperCesaro_nonneg _

lemma cesaroDist_le_one (B C : Set ℕ) : cesaroDist B C ≤ 1 := upperCesaro_le_one _

lemma cesaroDist_triangle (A B C : Set ℕ) :
    cesaroDist A C ≤ cesaroDist A B + cesaroDist B C := by
  have hsub : A ∆ C ⊆ (A ∆ B) ∪ (B ∆ C) := by
    intro x hx
    simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢
    tauto
  calc cesaroDist A C = upperCesaro (A ∆ C) := rfl
    _ ≤ upperCesaro ((A ∆ B) ∪ (B ∆ C)) := upperCesaro_mono hsub
    _ ≤ upperCesaro (A ∆ B) + upperCesaro (B ∆ C) := upperCesaro_union_le _ _

lemma cesaroDist_compl (B C : Set ℕ) : cesaroDist Bᶜ Cᶜ = cesaroDist B C := by
  rw [cesaroDist_def, cesaroDist_def]
  have heq : Bᶜ ∆ Cᶜ = B ∆ C := by
    ext x; simp only [Set.mem_symmDiff, Set.mem_compl_iff]; tauto
  rw [heq]

lemma cesaroDist_eq_zero_iff {B C : Set ℕ} :
    cesaroDist B C = 0 ↔ B ∆ C ∈ nullSets := mem_nullSets_iff_upperCesaro_eq_zero.symm

lemma cesaroDist_eq_of_subset {B C : Set ℕ} (h : B ⊆ C) :
    cesaroDist C B = upperCesaro (C \ B) := by
  have heq : C ∆ B = C \ B := by
    ext x; simp only [Set.mem_symmDiff, Set.mem_sdiff]; tauto
  rw [cesaroDist_def, heq]

lemma cesaroDist_eq_sub_of_mem_cesaroFamily {B C : Set ℕ} (h : B ⊆ C)
    (hB : B ∈ cesaroFamily) (hC : C ∈ cesaroFamily) :
    cesaroDist C B = cesaroLimit C - cesaroLimit B := by
  rw [cesaroDist_eq_of_subset h]
  have h1 : Tendsto (partialAvg (C \ B)) atTop (𝓝 (cesaroLimit C - cesaroLimit B)) := by
    have hsub := (tendsto_partialAvg_cesaroLimit hC).sub (tendsto_partialAvg_cesaroLimit hB)
    exact hsub.congr (fun N ↦ (partialAvg_sdiff h N).symm)
  have hmem := mem_cesaroFamily_and_cesaroLimit_eq_of_tendsto h1
  rw [← cesaroLimit_eq_upperCesaro hmem.1, hmem.2]

end Papers.arxiv_2107_01020
