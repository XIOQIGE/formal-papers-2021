module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-yu Cheng, "Variation of Stratifications
   From Toric GIT", arXiv:2102.02686, https://arxiv.org/abs/2102.02686. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Papers.arxiv_2102_02686.InstabilityStrata

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.Basic

/-!
# Structure of an Instability Stratum

This module formalizes in Lean under standard Lean axioms Section 3.5 of Chi-yu Cheng, *Variation
of Stratifications From Toric GIT* (`arXiv:2102.02686v1`), together with a reusable
real-functional cone-minimizer stratum layer that applies uniformly both to Hesselink strata of
characters and to stratifications induced by $\mathbb{R}$-ample divisors on toric varieties.

## Main declarations

- **Coordinate and state locally closed subvarieties**:
  `Papers.«arxiv-2102.02686».coordZeroLocus`, `Papers.«arxiv-2102.02686».coordZeroSubmodule`,
  `Papers.«arxiv-2102.02686».coordNonzeroLocus`, `Papers.«arxiv-2102.02686».stateStratum`,
  `Papers.«arxiv-2102.02686».stateIndicator`, `Papers.«arxiv-2102.02686».stateIntervalStratum`,
  `Papers.«arxiv-2102.02686».stateTransversals`.
- **Real-functional cone-minimizer stratum structure**:
  `Papers.«arxiv-2102.02686».realFunctionalStratum`,
  `Papers.«arxiv-2102.02686».realLimitSubspace`,
  `Papers.«arxiv-2102.02686».realLimitSubmodule`,
  `Papers.«arxiv-2102.02686».realMaxState`,
  `Papers.«arxiv-2102.02686».realStratumStates`,
  `Papers.«arxiv-2102.02686».realMinStates`,
  `Papers.«arxiv-2102.02686».realFunctionalStratumOpens`,
  `Papers.«arxiv-2102.02686».realFunctionalStratum_prelim_tfae`,
  `Papers.«arxiv-2102.02686».realMaxState_isGreatest`,
  `Papers.«arxiv-2102.02686».realFunctionalStratum_absorb`,
  `Papers.«arxiv-2102.02686».realFunctionalStratum_structure`.
- **Hesselink stratum structure for diagonalizable group actions**:
  `Papers.«arxiv-2102.02686».cocharMinimizerVec`,
  `Papers.«arxiv-2102.02686».diagStratum_eq_realFunctionalStratum`,
  `Papers.«arxiv-2102.02686».maxStateOfCochar`,
  `Papers.«arxiv-2102.02686».diagStratumStates`,
  `Papers.«arxiv-2102.02686».diagStratumMinStates`,
  `Papers.«arxiv-2102.02686».diagStratumOpens`,
  `Papers.«arxiv-2102.02686».stratum_structure_prelim`,
  `Papers.«arxiv-2102.02686».stratum_structure_prelim_cor`,
  `Papers.«arxiv-2102.02686».stratum_comb`,
  `Papers.«arxiv-2102.02686».stratum_absorb`,
  `Papers.«arxiv-2102.02686».strata_struct`.

## Source correspondence

Source: `main.tex` (`arXiv:2102.02686v1`), lines 550–632.
- Section 3.5 notations (`main.tex` lines 554–566): `coordZeroLocus`, `coordZeroSubmodule`,
  `coordNonzeroLocus`, `stateStratum`, `stateIntervalStratum`.
- Section 3.5, Proposition 3.13 (`\label{stratum_structure_prelim}`): `stratum_structure_prelim`.
- Section 3.5, Corollary 3.14 (`\label{stratum_structure_prelim_cor}`):
  `stratum_structure_prelim_cor`.
- Section 3.5, Lemma 3.15 (`\label{stratum_comb}`): `maxStateOfCochar`, `stratum_comb`.
- Section 3.5, Lemma 3.16 (`\label{stratum_absorb}`): `stratum_absorb`.
- Section 3.5, Theorem 3.17 (`\label{strata_struct}`): `diagStratumMinStates`, `strata_struct`,
  `isManifold_diagStratumOpens`.
- Reusable $\mathbb{R}$-functional stratum infrastructure for Section 5.5.2, Theorem 5.31
  (`\label{toric_quotient_strata}`): `realFunctionalStratum`, `realLimitSubspace`,
  `realLimitSubmodule`, `realMaxState`, `realMinStates`, `realFunctionalStratum_structure`.

## Formalization notes

None.
-/

public section

open Function Set Topology ContDiff
open scoped RealInnerProductSpace Manifold

namespace Papers.arxiv_2102_02686

/-! ### 1. Coordinate and State Locally Closed Subvarieties -/

section CoordinateAndStateSubvarieties

private lemma isIrreducible_inter_isOpen {X : Type*} [TopologicalSpace X] {Z U : Set X}
    (hZ : IsIrreducible Z) (hU : IsOpen U) (hne : (Z ∩ U).Nonempty) :
    IsIrreducible (Z ∩ U) := by
  refine ⟨hne, fun u v hu hv hZu hZv ↦ ?_⟩
  have h1 : (Z ∩ (U ∩ u)).Nonempty := by simpa [Set.inter_assoc] using hZu
  have h2 : (Z ∩ (U ∩ v)).Nonempty := by simpa [Set.inter_assoc] using hZv
  obtain ⟨x, hxZ, ⟨hxU, hxu⟩, ⟨-, hxv⟩⟩ := hZ.isPreirreducible (U ∩ u) (U ∩ v)
    (hU.inter hu) (hU.inter hv) h1 h2
  exact ⟨x, ⟨hxZ, hxU⟩, hxu, hxv⟩

private lemma closure_inter_isOpen_eq_of_isIrreducible {X : Type*} [TopologicalSpace X]
    {Z U : Set X} (hZc : IsClosed Z) (hZi : IsIrreducible Z) (hU : IsOpen U)
    (hne : (Z ∩ U).Nonempty) : closure (Z ∩ U) = Z :=
  Subset.antisymm (closure_minimal Set.inter_subset_left hZc)
    ((isPreirreducible_iff_subset_closure_inter_open Z).mp hZi.isPreirreducible U hU hne)

private lemma isConnected_compl_zero_complex : IsConnected ({0}ᶜ : Set ℂ) := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Module.finrank_eq_card_basis Complex.basisOneI]
    simp
  exact isConnected_compl_singleton_of_one_lt_rank hrank 0

variable {A ι : Type*} [AddCommGroup A]

/-- Coordinate linear subspace $V(S) = \{x \in \mathbb{C}^\iota \mid \forall j \in S,\;
x_j = 0\}$. -/
def coordZeroLocus (S : Finset ι) : Set (ι → ℂ) := {x : ι → ℂ | ∀ j ∈ S, x j = 0}

theorem coordZeroLocus_def (S : Finset ι) :
    coordZeroLocus S = {x : ι → ℂ | ∀ j ∈ S, x j = 0} := by rfl

@[simp, grind =]
theorem mem_coordZeroLocus_iff {S : Finset ι} {x : ι → ℂ} :
    x ∈ coordZeroLocus S ↔ ∀ j ∈ S, x j = 0 := by rfl

@[simp]
theorem coordZeroLocus_empty : coordZeroLocus (∅ : Finset ι) = Set.univ := by ext x; simp

/-- `coordZeroLocus S` bundled as a $\mathbb{C}$-linear subspace of $\mathbb{C}^\iota$. -/
def coordZeroSubmodule (S : Finset ι) : Submodule ℂ (ι → ℂ) where
  carrier := coordZeroLocus S
  zero_mem' := by simp
  add_mem' {x y} hx hy j hj := by simp [hx j hj, hy j hj]
  smul_mem' c {x} hx j hj := by simp [hx j hj]

@[simp]
theorem coe_coordZeroSubmodule (S : Finset ι) :
    (coordZeroSubmodule S : Set (ι → ℂ)) = coordZeroLocus S := by rfl

@[simp, grind =]
theorem mem_coordZeroSubmodule_iff {S : Finset ι} {x : ι → ℂ} :
    x ∈ coordZeroSubmodule S ↔ x ∈ coordZeroLocus S := by rfl

theorem coordZeroLocus_eq_zeroLocus (S : Finset ι) :
    coordZeroLocus S = MvPolynomial.zeroLocus ℂ
      (Ideal.span (MvPolynomial.X '' (S : Set ι) : Set (MvPolynomial ι ℂ))) := by
  ext x; rw [mem_coordZeroLocus_iff, MvPolynomial.mem_zeroLocus_iff]
  exact ⟨fun hx p hp ↦ Submodule.span_induction (p := fun q _ ↦ MvPolynomial.aeval x q = 0)
    (by rintro _ ⟨j, hj, rfl⟩; simp [hx j hj]) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun c _ _ ha ↦ by rw [smul_eq_mul, map_mul, ha, mul_zero]) hp,
    fun h j hj ↦ by simpa using h (MvPolynomial.X j) (Ideal.subset_span ⟨j, hj, rfl⟩)⟩

theorem coordZeroLocus_smul_invariant (w : ι → A) (S : Finset ι) (g : DiagGroupPoints A)
    {x : ι → ℂ} : diagSmul w g x ∈ coordZeroLocus S ↔ x ∈ coordZeroLocus S := by
  simp only [mem_coordZeroLocus_iff, diagSmul_apply]
  exact forall₂_congr fun j _ ↦ mul_eq_zero_iff_left (g (Multiplicative.ofAdd (w j))).ne_zero

theorem isClosed_affineZariski_coordZeroLocus (S : Finset ι) :
    @IsClosed (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι) (coordZeroLocus S) := by
  rw [coordZeroLocus_eq_zeroLocus]; exact AlgebraicGeometry.isClosed_affineZariski_zeroLocus _

theorem isIrreducible_affineZariski_coordZeroLocus (S : Finset ι) :
    @IsIrreducible (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι) (coordZeroLocus S) := by
  rw [← coe_coordZeroSubmodule]
  exact AlgebraicGeometry.isIrreducible_affineZariski_submodule (coordZeroSubmodule S)

/-- Principal Zariski-open coordinate locus $D(S) = D(\prod_{j \in S} x_j)$. -/
def coordNonzeroLocus (S : Finset ι) : Set (ι → ℂ) := {x : ι → ℂ | ∀ j ∈ S, x j ≠ 0}

theorem coordNonzeroLocus_def (S : Finset ι) :
    coordNonzeroLocus S = {x : ι → ℂ | ∀ j ∈ S, x j ≠ 0} := by rfl

@[simp, grind =]
theorem mem_coordNonzeroLocus_iff {S : Finset ι} {x : ι → ℂ} :
    x ∈ coordNonzeroLocus S ↔ ∀ j ∈ S, x j ≠ 0 := by rfl

theorem coordNonzeroLocus_smul_invariant (w : ι → A) (S : Finset ι) (g : DiagGroupPoints A)
    {x : ι → ℂ} : diagSmul w g x ∈ coordNonzeroLocus S ↔ x ∈ coordNonzeroLocus S := by
  simp only [mem_coordNonzeroLocus_iff, diagSmul_apply]
  exact forall₂_congr fun j _ ↦ mul_ne_zero_iff_left (g (Multiplicative.ofAdd (w j))).ne_zero

theorem coordNonzeroLocus_eq_compl_zeroLocus_prod (S : Finset ι) :
    coordNonzeroLocus S = (MvPolynomial.zeroLocus ℂ
      (Ideal.span ({∏ j ∈ S, (MvPolynomial.X j : MvPolynomial ι ℂ)} :
        Set (MvPolynomial ι ℂ))))ᶜ := by
  ext x; simp only [mem_coordNonzeroLocus_iff, mem_compl_iff, MvPolynomial.mem_zeroLocus_iff]
  refine ⟨fun hx hzero ↦ ?_, fun hnot j hj hxj ↦ hnot fun p hp ↦ ?_⟩
  · have hprod : MvPolynomial.aeval x (∏ j ∈ S, (MvPolynomial.X j : MvPolynomial ι ℂ)) = 0 :=
      hzero _ (Ideal.subset_span rfl)
    rw [map_prod, Finset.prod_eq_zero_iff] at hprod
    obtain ⟨j, hj, hxj⟩ := hprod; exact hx j hj (by simpa using hxj)
  · refine Submodule.span_induction (p := fun q _ ↦ MvPolynomial.aeval x q = 0)
      (fun q hq ↦ ?_) (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun c _ _ ha ↦ by rw [smul_eq_mul, map_mul, ha, mul_zero]) hp
    rw [Set.mem_singleton_iff.mp hq, map_prod]; exact Finset.prod_eq_zero hj (by simp [hxj])

theorem isOpen_affineZariski_coordNonzeroLocus (S : Finset ι) :
    @IsOpen (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι) (coordNonzeroLocus S) := by
  rw [coordNonzeroLocus_eq_compl_zeroLocus_prod]
  exact @IsClosed.isOpen_compl _ (AlgebraicGeometry.affineZariskiTopology ℂ ι) _
    (AlgebraicGeometry.isClosed_affineZariski_zeroLocus _)

theorem isIrreducible_affineZariski_coordNonzeroLocus (S : Finset ι) :
    @IsIrreducible (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
      (coordNonzeroLocus S) := by
  have huniv : @IsIrreducible (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι) Set.univ :=
    coordZeroLocus_empty ▸ isIrreducible_affineZariski_coordZeroLocus ∅
  simpa only [Set.univ_inter] using
    @isIrreducible_inter_isOpen _ (AlgebraicGeometry.affineZariskiTopology ℂ ι) _ _ huniv
      (isOpen_affineZariski_coordNonzeroLocus S)
      ⟨fun _ ↦ 1, Set.mem_univ _, mem_coordNonzeroLocus_iff.mpr fun _ _ ↦ one_ne_zero⟩

/-- Coordinate torus orbit stratum $L(S) = D(S) \cap V(\iota \setminus S)$. -/
noncomputable def stateStratum [Fintype ι] (S : Finset ι) : Set (ι → ℂ) :=
  let _ := Classical.decEq ι
  coordNonzeroLocus S ∩ coordZeroLocus (Finset.univ \ S)

theorem stateStratum_def [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    stateStratum S = coordNonzeroLocus S ∩ coordZeroLocus (Finset.univ \ S) := by
  dsimp only [stateStratum]; congr!

@[simp, grind =]
theorem mem_stateStratum_iff [Fintype ι] {S : Finset ι} {x : ι → ℂ} :
    x ∈ stateStratum S ↔ pointState x = S := by
  classical
  rw [stateStratum_def, Set.mem_inter_iff, mem_coordNonzeroLocus_iff, mem_coordZeroLocus_iff,
    Finset.ext_iff]
  refine ⟨fun ⟨hnz, hz⟩ j ↦ ?_, fun h ↦ ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩⟩
  · rw [mem_pointState_iff]
    exact ⟨fun hxj ↦ by_contra fun hjS ↦ hxj (hz j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j,
      hjS⟩)), fun hjS ↦ hnz j hjS⟩
  · exact mem_pointState_iff.mp ((h j).mpr hj)
  · exact not_ne_iff.mp fun hxj ↦
      (Finset.mem_sdiff.mp hj).2 ((h j).mp (mem_pointState_iff.mpr hxj))

theorem mem_stateStratum_self [Fintype ι] (x : ι → ℂ) : x ∈ stateStratum (pointState x) :=
  mem_stateStratum_iff.mpr rfl

/-- Indicator coordinate vector for $S \subseteq \iota$, equal to $1$ on $S$ and $0$ outside
$S$. -/
noncomputable def stateIndicator (S : Finset ι) : ι → ℂ :=
  let _ := Classical.decEq ι
  fun j ↦ if j ∈ S then 1 else 0

theorem stateIndicator_def [DecidableEq ι] (S : Finset ι) :
    stateIndicator S = fun j ↦ if j ∈ S then 1 else 0 := by
  dsimp only [stateIndicator]; congr!

@[simp, grind =]
theorem stateIndicator_apply_of_mem {S : Finset ι} {j : ι} (hj : j ∈ S) :
    stateIndicator S j = 1 := by classical simp [stateIndicator_def, hj]

@[simp, grind =]
theorem stateIndicator_apply_of_notMem {S : Finset ι} {j : ι} (hj : j ∉ S) :
    stateIndicator S j = 0 := by classical simp [stateIndicator_def, hj]

@[simp]
theorem pointState_stateIndicator [Fintype ι] (S : Finset ι) :
    pointState (stateIndicator S) = S := by
  ext j; by_cases hj : j ∈ S <;> simp [hj]

theorem stateIndicator_mem_stateStratum [Fintype ι] (S : Finset ι) :
    stateIndicator S ∈ stateStratum S := by simp

theorem stateStratum_nonempty [Fintype ι] (S : Finset ι) : (stateStratum S).Nonempty :=
  ⟨stateIndicator S, stateIndicator_mem_stateStratum S⟩

theorem pairwise_disjoint_stateStratum [Fintype ι] :
    Pairwise (Disjoint on (stateStratum : Finset ι → Set (ι → ℂ))) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    hne ((mem_stateStratum_iff.mp hx₁).symm.trans (mem_stateStratum_iff.mp hx₂))

theorem iUnion_stateStratum [Fintype ι] : (⋃ S : Finset ι, stateStratum S) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ⟨pointState x, mem_stateStratum_self x⟩

theorem stateStratum_smul_invariant [Fintype ι] (w : ι → A) (S : Finset ι) (g : DiagGroupPoints A)
    {x : ι → ℂ} : diagSmul w g x ∈ stateStratum S ↔ x ∈ stateStratum S := by
  simp only [mem_stateStratum_iff, pointState_diagSmul]

theorem isLocallyClosed_affineZariski_stateStratum [Fintype ι] (S : Finset ι) :
    @IsLocallyClosed (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι) (stateStratum S) := by
  classical
  exact ⟨coordNonzeroLocus S, coordZeroLocus (Finset.univ \ S),
    isOpen_affineZariski_coordNonzeroLocus S,
    isClosed_affineZariski_coordZeroLocus (Finset.univ \ S), stateStratum_def S⟩

theorem isIrreducible_affineZariski_stateStratum [Fintype ι] (S : Finset ι) :
    @IsIrreducible (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι) (stateStratum S) := by
  classical
  have hne := stateStratum_nonempty S
  rw [stateStratum_def, Set.inter_comm] at hne ⊢
  exact @isIrreducible_inter_isOpen _ (AlgebraicGeometry.affineZariskiTopology ℂ ι) _ _
    (isIrreducible_affineZariski_coordZeroLocus (Finset.univ \ S))
    (isOpen_affineZariski_coordNonzeroLocus S) hne

theorem closure_affineZariski_stateStratum [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    @closure (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι) (stateStratum S) =
      coordZeroLocus (Finset.univ \ S) := by
  have hne := stateStratum_nonempty S
  rw [stateStratum_def, Set.inter_comm] at hne ⊢
  exact @closure_inter_isOpen_eq_of_isIrreducible _ (AlgebraicGeometry.affineZariskiTopology ℂ ι)
    _ _ (isClosed_affineZariski_coordZeroLocus (Finset.univ \ S))
    (isIrreducible_affineZariski_coordZeroLocus (Finset.univ \ S))
    (isOpen_affineZariski_coordNonzeroLocus S) hne

theorem isConnected_affineZariski_stateStratum [Fintype ι] (S : Finset ι) :
    @IsConnected (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι) (stateStratum S) :=
  @IsIrreducible.isConnected _ (AlgebraicGeometry.affineZariskiTopology ℂ ι) _
    (isIrreducible_affineZariski_stateStratum S)

/-- Interval state subvariety $L(A; C) = \bigcup_{A \subseteq B \subseteq C} L(B)$. -/
noncomputable def stateIntervalStratum [Fintype ι] (A C : Finset ι) : Set (ι → ℂ) :=
  let _ := Classical.decEq ι
  ⋃ B ∈ Finset.univ.filter (fun B : Finset ι ↦ A ⊆ B ∧ B ⊆ C), stateStratum B

theorem stateIntervalStratum_def [Fintype ι] [DecidableEq ι] (A C : Finset ι) :
    stateIntervalStratum A C =
      ⋃ B ∈ Finset.univ.filter (fun B : Finset ι ↦ A ⊆ B ∧ B ⊆ C), stateStratum B := by
  dsimp only [stateIntervalStratum]; congr!

@[simp, grind =]
theorem mem_stateIntervalStratum_iff [Fintype ι] {A C : Finset ι} {x : ι → ℂ} :
    x ∈ stateIntervalStratum A C ↔ A ⊆ pointState x ∧ pointState x ⊆ C := by
  classical simp [stateIntervalStratum_def]

theorem stateStratum_subset_stateIntervalStratum [Fintype ι] {A B C : Finset ι}
    (hAB : A ⊆ B) (hBC : B ⊆ C) : stateStratum B ⊆ stateIntervalStratum A C := fun _ hx ↦ by
  rw [mem_stateIntervalStratum_iff, mem_stateStratum_iff.mp hx]; exact ⟨hAB, hBC⟩

theorem stateIntervalStratum_eq_inter [Fintype ι] [DecidableEq ι] (A C : Finset ι) :
    stateIntervalStratum A C = coordZeroLocus (Finset.univ \ C) ∩ coordNonzeroLocus A := by
  ext x
  simp only [mem_stateIntervalStratum_iff, Set.mem_inter_iff, mem_coordZeroLocus_iff,
    mem_coordNonzeroLocus_iff, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.subset_iff,
    mem_pointState_iff]
  exact ⟨fun ⟨hA, hC⟩ ↦ ⟨fun j hjC ↦ not_ne_iff.mp fun hxj ↦ hjC (hC hxj), hA⟩,
    fun ⟨hC, hA⟩ ↦ ⟨hA, fun j hxj ↦ by_contra fun hjC ↦ hxj (hC j hjC)⟩⟩

theorem stateIntervalStratum_nonempty [Fintype ι] {A C : Finset ι} (hAC : A ⊆ C) :
    (stateIntervalStratum A C).Nonempty :=
  (stateStratum_nonempty C).mono (stateStratum_subset_stateIntervalStratum hAC Subset.rfl)

theorem stateIntervalStratum_smul_invariant [Fintype ι] (w : ι → A) (B C : Finset ι)
    (g : DiagGroupPoints A) {x : ι → ℂ} :
    diagSmul w g x ∈ stateIntervalStratum B C ↔ x ∈ stateIntervalStratum B C := by
  simp only [mem_stateIntervalStratum_iff, pointState_diagSmul]

theorem isLocallyClosed_affineZariski_stateIntervalStratum [Fintype ι] (A C : Finset ι) :
    @IsLocallyClosed (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
      (stateIntervalStratum A C) := by
  classical
  rw [stateIntervalStratum_eq_inter, Set.inter_comm]
  exact ⟨coordNonzeroLocus A, coordZeroLocus (Finset.univ \ C),
    isOpen_affineZariski_coordNonzeroLocus A,
    isClosed_affineZariski_coordZeroLocus (Finset.univ \ C), rfl⟩

theorem isIrreducible_affineZariski_stateIntervalStratum [Fintype ι] {A C : Finset ι}
    (hAC : A ⊆ C) :
    @IsIrreducible (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
      (stateIntervalStratum A C) := by
  classical
  have hne := stateIntervalStratum_nonempty hAC
  rw [stateIntervalStratum_eq_inter] at hne ⊢
  exact @isIrreducible_inter_isOpen _ (AlgebraicGeometry.affineZariskiTopology ℂ ι) _ _
    (isIrreducible_affineZariski_coordZeroLocus (Finset.univ \ C))
    (isOpen_affineZariski_coordNonzeroLocus A) hne

theorem closure_affineZariski_stateIntervalStratum [Fintype ι] [DecidableEq ι] {A C : Finset ι}
    (hAC : A ⊆ C) :
    @closure (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
      (stateIntervalStratum A C) = coordZeroLocus (Finset.univ \ C) := by
  have hne := stateIntervalStratum_nonempty hAC
  rw [stateIntervalStratum_eq_inter] at hne ⊢
  exact @closure_inter_isOpen_eq_of_isIrreducible _ (AlgebraicGeometry.affineZariskiTopology ℂ ι)
    _ _ (isClosed_affineZariski_coordZeroLocus (Finset.univ \ C))
    (isIrreducible_affineZariski_coordZeroLocus (Finset.univ \ C))
    (isOpen_affineZariski_coordNonzeroLocus A) hne

theorem isConnected_affineZariski_stateIntervalStratum [Fintype ι] {A C : Finset ι}
    (hAC : A ⊆ C) :
    @IsConnected (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
      (stateIntervalStratum A C) :=
  @IsIrreducible.isConnected _ (AlgebraicGeometry.affineZariskiTopology ℂ ι) _
    (isIrreducible_affineZariski_stateIntervalStratum hAC)

theorem isConnected_stateIntervalStratum [Fintype ι] {A C : Finset ι} (hAC : A ⊆ C) :
    IsConnected (stateIntervalStratum A C) := by
  classical
  have heq : stateIntervalStratum A C = Set.pi Set.univ (fun j : ι ↦
      if j ∈ C then (if j ∈ A then ({0}ᶜ : Set ℂ) else Set.univ) else {0}) := by
    ext x; rw [stateIntervalStratum_eq_inter]
    simp only [Set.mem_inter_iff, mem_coordZeroLocus_iff, mem_coordNonzeroLocus_iff,
      Finset.mem_sdiff, Finset.mem_univ, true_and, Set.mem_univ_pi]
    refine ⟨fun ⟨hC, hA⟩ j ↦ ?_, fun hx ↦ ⟨fun j hjC ↦ ?_, fun j hjA ↦ ?_⟩⟩
    · split_ifs with hjC hjA; exacts [hA j hjA, trivial, hC j hjC]
    · simpa [hjC] using hx j
    · simpa [hAC hjA, hjA] using hx j
  rw [heq]
  refine isConnected_univ_pi.mpr fun j ↦ ?_
  split_ifs; exacts [isConnected_compl_zero_complex, isConnected_univ, isConnected_singleton]

theorem isConnected_stateStratum [Fintype ι] (S : Finset ι) : IsConnected (stateStratum S) := by
  have heq : stateStratum S = stateIntervalStratum S S := by
    ext x; simp [Finset.Subset.antisymm_iff, and_comm]
  rw [heq]; exact isConnected_stateIntervalStratum Subset.rfl

/-- Finite collection of coordinate subsets $R \subseteq M$ meeting every $A \in \mathcal{F}$. -/
noncomputable def stateTransversals (M : Finset ι) (ℱ : Finset (Finset ι)) : Finset (Finset ι) :=
  let _ := Classical.decEq ι
  M.powerset.filter fun R ↦ ∀ A ∈ ℱ, (R ∩ A).Nonempty

theorem stateTransversals_def [DecidableEq ι] (M : Finset ι) (ℱ : Finset (Finset ι)) :
    stateTransversals M ℱ = M.powerset.filter fun R ↦ ∀ A ∈ ℱ, (R ∩ A).Nonempty := by
  dsimp only [stateTransversals]; congr!

@[simp, grind =]
theorem mem_stateTransversals_iff [DecidableEq ι] {M : Finset ι} {ℱ : Finset (Finset ι)}
    {R : Finset ι} :
    R ∈ stateTransversals M ℱ ↔ R ⊆ M ∧ ∀ A ∈ ℱ, (R ∩ A).Nonempty := by
  simp [stateTransversals_def]

theorem coordZeroLocus_inter_biUnion_coordNonzeroLocus [Fintype ι] [DecidableEq ι] {M : Finset ι}
    {ℱ : Finset (Finset ι)} (hℱ : ∀ A ∈ ℱ, A ⊆ M) :
    coordZeroLocus (Finset.univ \ M) ∩ (⋃ A ∈ ℱ, coordNonzeroLocus A) =
      coordZeroLocus (Finset.univ \ M) \
        ⋃ R ∈ stateTransversals M ℱ, coordZeroLocus R := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_iUnion, mem_coordZeroLocus_iff,
    mem_coordNonzeroLocus_iff, mem_stateTransversals_iff]
  refine ⟨fun ⟨hxM, A, hA, hxA⟩ ↦ ⟨hxM, ?_⟩, fun ⟨hxM, hnot⟩ ↦ ⟨hxM, ?_⟩⟩
  · rintro ⟨R, ⟨-, hR⟩, hxR⟩
    obtain ⟨j, hjRA⟩ := hR A hA
    obtain ⟨hjR, hjA⟩ := Finset.mem_inter.mp hjRA
    exact hxA j hjA (hxR j hjR)
  · by_contra! hall
    refine hnot ⟨M.filter fun j ↦ x j = 0, ⟨Finset.filter_subset _ M, fun A hA ↦ ?_⟩,
      fun j hj ↦ (Finset.mem_filter.mp hj).2⟩
    obtain ⟨j, hjA, hxj⟩ := hall A hA
    exact ⟨j, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hℱ A hA hjA, hxj⟩, hjA⟩⟩

end CoordinateAndStateSubvarieties

/-! ### 2. Real-Functional Cone-Minimizer Stratum Structure -/

section RealFunctionalStratum

variable {A ι V : Type*} [AddCommGroup A] [Fintype ι] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {iΓ : DiagCochar A →+ V}

/-- Real cone-minimizer stratum associated to a linear functional $f \in V^\vee$ and $v \in V$. -/
def realFunctionalStratum (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (w : ι → A)
    (f : Module.Dual ℝ V) (v : V) : Set (ι → ℂ) :=
  {x : ι → ℂ | ∃ hf : ∃ u ∈ pointCone hΓ w x, f u < 0,
    coneMinimizer f (pointCone hΓ w x) (isRationalPolyhedralCone_pointCone hΓ w x).fg hf = v}

theorem realFunctionalStratum_def (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (w : ι → A)
    (f : Module.Dual ℝ V) (v : V) :
    realFunctionalStratum hΓ w f v =
      {x : ι → ℂ | ∃ hf : ∃ u ∈ pointCone hΓ w x, f u < 0,
        coneMinimizer f (pointCone hΓ w x) (isRationalPolyhedralCone_pointCone hΓ w x).fg hf =
          v} := by rfl

@[simp, grind =]
theorem mem_realFunctionalStratum_iff {hΓ : TauCeti.Toric.IsIntegralLattice iΓ} {w : ι → A}
    {f : Module.Dual ℝ V} {v : V} {x : ι → ℂ} :
    x ∈ realFunctionalStratum hΓ w f v ↔
      ∃ hf : ∃ u ∈ pointCone hΓ w x, f u < 0,
        coneMinimizer f (pointCone hΓ w x) (isRationalPolyhedralCone_pointCone hΓ w x).fg hf =
          v := by rfl

theorem mem_realFunctionalStratum_congr_pointState {hΓ : TauCeti.Toric.IsIntegralLattice iΓ}
    {w : ι → A} {f : Module.Dual ℝ V} {v : V} {x y : ι → ℂ} (hxy : pointState x = pointState y) :
    x ∈ realFunctionalStratum hΓ w f v ↔ y ∈ realFunctionalStratum hΓ w f v := by
  have hcone : pointCone hΓ w x = pointCone hΓ w y := by rw [pointCone_def, pointCone_def, hxy]
  simp only [mem_realFunctionalStratum_iff, hcone]

theorem realFunctionalStratum_smul_invariant (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (w : ι → A) (f : Module.Dual ℝ V) (v : V) (g : DiagGroupPoints A) {x : ι → ℂ} :
    diagSmul w g x ∈ realFunctionalStratum hΓ w f v ↔ x ∈ realFunctionalStratum hΓ w f v :=
  mem_realFunctionalStratum_congr_pointState (pointState_diagSmul w g x)

omit [FiniteDimensional ℝ V] in
/-- Real limit subspace $X_v = \{x \in \mathbb{C}^\iota \mid v \in \sigma_x\}$. -/
def realLimitSubspace (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (w : ι → A) (v : V) :
    Set (ι → ℂ) := {x : ι → ℂ | v ∈ pointCone hΓ w x}

omit [FiniteDimensional ℝ V] in
theorem realLimitSubspace_def (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (w : ι → A) (v : V) :
    realLimitSubspace hΓ w v = {x : ι → ℂ | v ∈ pointCone hΓ w x} := by rfl

omit [FiniteDimensional ℝ V] in
@[simp, grind =]
theorem mem_realLimitSubspace_iff {hΓ : TauCeti.Toric.IsIntegralLattice iΓ} {w : ι → A} {v : V}
    {x : ι → ℂ} : x ∈ realLimitSubspace hΓ w v ↔ v ∈ pointCone hΓ w x := by rfl

omit [FiniteDimensional ℝ V] in
/-- Maximal coordinate state $\mathcal{M}_v = \{j \in \iota \mid \langle w_j, v \rangle
\ge 0\}$. -/
noncomputable def realMaxState (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (w : ι → A) (v : V) :
    Finset ι :=
  let _ := Classical.decPred fun j : ι ↦ 0 ≤ hΓ.realCharacter (evalWeightHom (w j)) v
  Finset.univ.filter fun j ↦ 0 ≤ hΓ.realCharacter (evalWeightHom (w j)) v

omit [FiniteDimensional ℝ V] in
theorem realMaxState_def (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (w : ι → A) (v : V) :
    realMaxState hΓ w v =
      (let _ := Classical.decPred fun j : ι ↦ 0 ≤ hΓ.realCharacter (evalWeightHom (w j)) v
       Finset.univ.filter fun j ↦ 0 ≤ hΓ.realCharacter (evalWeightHom (w j)) v) := by rfl

omit [FiniteDimensional ℝ V] in
@[simp, grind =]
theorem mem_realMaxState_iff {hΓ : TauCeti.Toric.IsIntegralLattice iΓ} {w : ι → A} {v : V}
    {j : ι} : j ∈ realMaxState hΓ w v ↔ 0 ≤ hΓ.realCharacter (evalWeightHom (w j)) v := by
  classical simp [realMaxState_def]

omit [FiniteDimensional ℝ V] in
theorem mem_stateCone_realMaxState (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (w : ι → A) (v : V) :
    v ∈ stateCone hΓ w (realMaxState hΓ w v) := fun _ hj ↦ mem_realMaxState_iff.mp hj

omit [FiniteDimensional ℝ V] in
theorem coordZeroLocus_compl_realMaxState [DecidableEq ι]
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (w : ι → A) (v : V) :
    coordZeroLocus (Finset.univ \ realMaxState hΓ w v) = realLimitSubspace hΓ w v := by
  ext x
  simp only [mem_coordZeroLocus_iff, Finset.mem_sdiff, Finset.mem_univ, true_and,
    mem_realMaxState_iff, mem_realLimitSubspace_iff, mem_pointCone_iff]
  exact ⟨fun hx j hxj ↦ by_contra fun hlt ↦ hxj (hx j hlt),
    fun hx j hlt ↦ not_ne_iff.mp fun hxj ↦ hlt (hx j hxj)⟩

omit [FiniteDimensional ℝ V] in
/-- `realLimitSubspace hΓ w v` bundled as a $\mathbb{C}$-linear subspace of $\mathbb{C}^\iota$. -/
def realLimitSubmodule (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (w : ι → A) (v : V) :
    Submodule ℂ (ι → ℂ) where
  carrier := realLimitSubspace hΓ w v
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    classical
    change x + y ∈ realLimitSubspace hΓ w v
    rw [← coordZeroLocus_compl_realMaxState] at hx hy ⊢
    exact (coordZeroSubmodule _).add_mem hx hy
  smul_mem' c {x} hx := by
    classical
    change c • x ∈ realLimitSubspace hΓ w v
    rw [← coordZeroLocus_compl_realMaxState] at hx ⊢
    exact (coordZeroSubmodule _).smul_mem c hx

omit [FiniteDimensional ℝ V] in
@[simp]
theorem coe_realLimitSubmodule (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (w : ι → A) (v : V) :
    (realLimitSubmodule hΓ w v : Set (ι → ℂ)) = realLimitSubspace hΓ w v := by rfl

omit [FiniteDimensional ℝ V] in
@[simp, grind =]
theorem mem_realLimitSubmodule_iff {hΓ : TauCeti.Toric.IsIntegralLattice iΓ} {w : ι → A} {v : V}
    {x : ι → ℂ} : x ∈ realLimitSubmodule hΓ w v ↔ x ∈ realLimitSubspace hΓ w v := by rfl

theorem realFunctionalStratum_subset_realLimitSubspace (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (w : ι → A) (f : Module.Dual ℝ V) (v : V) :
    realFunctionalStratum hΓ w f v ⊆ realLimitSubspace hΓ w v := by
  rintro x ⟨hf, rfl⟩
  exact coneMinimizer_mem_cone f (pointCone hΓ w x)
    (isRationalPolyhedralCone_pointCone hΓ w x).fg hf

omit [Fintype ι] in
private lemma exists_coneMinimizer_eq_iff_of_apply_eq_neg_norm_sq {f : Module.Dual ℝ V}
    {σ : PointedCone ℝ V} (hσ : σ.FG) {v : V} (hv_ne : v ≠ 0) (hfv : f v = -‖v‖ ^ 2) :
    (∃ hf : ∃ u ∈ σ, f u < 0, coneMinimizer f σ hσ hf = v) ↔
      (∃ u ∈ σ, f u < 0) ∧ v ∈ (σ : Set V) \ {0} ∧
        ∀ u ∈ (σ : Set V) \ {0}, f v / ‖v‖ ≤ f u / ‖u‖ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hfv_div : f v / ‖v‖ = -‖v‖ := by rw [hfv, sq]; field_simp [hv_pos.ne']
  refine ⟨?_, ?_⟩
  · rintro ⟨hf, rfl⟩
    refine ⟨hf, ⟨coneMinimizer_mem_cone f σ hσ hf, hv_ne⟩, fun u hu ↦ ?_⟩
    rw [hfv_div]; exact (neg_norm_coneMinimizer_le_div_norm hσ hf hu.1 hu.2).1
  · rintro ⟨hf, ⟨hvσ, -⟩, hmin⟩
    refine ⟨hf, ?_⟩
    let sv : V := ‖v‖⁻¹ • v
    have hsv_mem : sv ∈ Metric.sphere (0 : V) 1 ∩ (σ : Set V) := by
      refine ⟨?_, σ.smul_mem (inv_nonneg.mpr hv_pos.le) hvσ⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
    have hfsv : f sv = -‖v‖ := by
      rw [show f sv = f v / ‖v‖ by simp [sv, div_eq_inv_mul], hfv_div]
    have hsv_min : IsMinOn f (Metric.sphere (0 : V) 1 ∩ (σ : Set V)) sv := fun y hy ↦ by
      change f sv ≤ f y
      have hy_norm : ‖y‖ = 1 := by simpa using hy.1
      have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy_norm
      calc
        f sv = f v / ‖v‖ := by rw [hfsv, hfv_div]
        _ ≤ f y / ‖y‖ := hmin y ⟨hy.2, hy_ne⟩
        _ = f y := by rw [hy_norm, div_one]
    have hsv_eq : sv = coneSphereMinimizer f σ hσ hf :=
      eq_coneSphereMinimizer_of_isMinOn hσ hf hsv_mem hsv_min
    have hm_spec := coneMinimizer_spec f σ hσ hf
    have hnorm_eq : ‖coneMinimizer f σ hσ hf‖ = ‖v‖ := by
      have h1 := hm_spec.2.2.2.2.2; rw [← hsv_eq, hfsv] at h1; linarith
    calc
      coneMinimizer f σ hσ hf = ‖coneMinimizer f σ hσ hf‖ •
          (‖coneMinimizer f σ hσ hf‖⁻¹ • coneMinimizer f σ hσ hf) := by
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hm_spec.2.1), one_smul]
      _ = ‖coneMinimizer f σ hσ hf‖ • coneSphereMinimizer f σ hσ hf := by rw [hm_spec.2.2.1]
      _ = ‖v‖ • sv := by rw [hnorm_eq, hsv_eq]
      _ = v := by dsimp [sv]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]

private lemma realFunctionalStratum_nonempty_spec {hΓ : TauCeti.Toric.IsIntegralLattice iΓ}
    {w : ι → A} {f : Module.Dual ℝ V} {v : V}
    (hv : (realFunctionalStratum hΓ w f v).Nonempty) :
    v ≠ 0 ∧ f v = -‖v‖ ^ 2 ∧ f v < 0 := by
  obtain ⟨x, hf, rfl⟩ := hv
  let hfg := (isRationalPolyhedralCone_pointCone hΓ w x).fg
  have hne := coneMinimizer_ne_zero f (pointCone hΓ w x) hfg hf
  have hsq := (mem_cone_and_apply_eq_neg_norm_sq_of_mem_coneMinCandidates
    (coneMinimizer_mem_candidates f (pointCone hΓ w x) hfg hf)).2
  exact ⟨hne, hsq, by rw [hsq]; nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hne)]⟩

theorem mem_realFunctionalStratum_iff_stateStratum_subset
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (w : ι → A) (f : Module.Dual ℝ V) (v : V)
    (x : ι → ℂ) :
    x ∈ realFunctionalStratum hΓ w f v ↔
      stateStratum (pointState x) ⊆ realFunctionalStratum hΓ w f v :=
  ⟨fun hx _ hy ↦ (mem_realFunctionalStratum_congr_pointState
    (mem_stateStratum_iff.mp hy).symm).mp hx, fun h ↦ h (mem_stateStratum_self x)⟩

theorem mem_realFunctionalStratum_iff_isMin {hΓ : TauCeti.Toric.IsIntegralLattice iΓ} {w : ι → A}
    {f : Module.Dual ℝ V} {v : V} (hv : (realFunctionalStratum hΓ w f v).Nonempty) (x : ι → ℂ) :
    x ∈ realFunctionalStratum hΓ w f v ↔
      (∃ u ∈ pointCone hΓ w x, f u < 0) ∧ v ∈ (pointCone hΓ w x : Set V) \ {0} ∧
        ∀ u ∈ (pointCone hΓ w x : Set V) \ {0}, f v / ‖v‖ ≤ f u / ‖u‖ :=
  exists_coneMinimizer_eq_iff_of_apply_eq_neg_norm_sq
    (isRationalPolyhedralCone_pointCone hΓ w x).fg
    (realFunctionalStratum_nonempty_spec hv).1
    (realFunctionalStratum_nonempty_spec hv).2.1

/-- Three-way characterization of membership in a nonempty real-functional cone-minimizer
stratum. -/
theorem realFunctionalStratum_prelim_tfae {hΓ : TauCeti.Toric.IsIntegralLattice iΓ} {w : ι → A}
    {f : Module.Dual ℝ V} {v : V} (hv : (realFunctionalStratum hΓ w f v).Nonempty) (x : ι → ℂ) :
    List.TFAE
      [x ∈ realFunctionalStratum hΓ w f v,
       (∃ u ∈ pointCone hΓ w x, f u < 0) ∧ v ∈ (pointCone hΓ w x : Set V) \ {0} ∧
         ∀ u ∈ (pointCone hΓ w x : Set V) \ {0}, f v / ‖v‖ ≤ f u / ‖u‖,
       stateStratum (pointState x) ⊆ realFunctionalStratum hΓ w f v] := by
  tfae_have 1 ↔ 2 := mem_realFunctionalStratum_iff_isMin hv x
  tfae_have 1 ↔ 3 := mem_realFunctionalStratum_iff_stateStratum_subset hΓ w f v x
  tfae_finish

private lemma mem_realFunctionalStratum_of_cone_le {hΓ : TauCeti.Toric.IsIntegralLattice iΓ}
    {w : ι → A} {f : Module.Dual ℝ V} {v : V} {x y : ι → ℂ}
    (hx : x ∈ realFunctionalStratum hΓ w f v) (hvy : v ∈ pointCone hΓ w y)
    (hle : pointCone hΓ w y ≤ pointCone hΓ w x) :
    y ∈ realFunctionalStratum hΓ w f v := by
  have hv : (realFunctionalStratum hΓ w f v).Nonempty := ⟨x, hx⟩
  have hx2 := (mem_realFunctionalStratum_iff_isMin hv x).mp hx
  exact (mem_realFunctionalStratum_iff_isMin hv y).mpr
    ⟨⟨v, hvy, (realFunctionalStratum_nonempty_spec hv).2.2⟩, ⟨hvy, hx2.2.1.2⟩,
      fun u hu ↦ hx2.2.2 u ⟨hle hu.1, hu.2⟩⟩

/-- Finite set of coordinate states $S \subseteq \iota$ with $L(S) \subseteq
\mathrm{realFunctionalStratum}$. -/
noncomputable def realStratumStates (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (w : ι → A)
    (f : Module.Dual ℝ V) (v : V) : Finset (Finset ι) :=
  let _ := Classical.decPred fun S : Finset ι ↦ stateStratum S ⊆ realFunctionalStratum hΓ w f v
  Finset.univ.filter fun S ↦ stateStratum S ⊆ realFunctionalStratum hΓ w f v

theorem realStratumStates_def (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (w : ι → A)
    (f : Module.Dual ℝ V) (v : V) :
    realStratumStates hΓ w f v =
      (let _ := Classical.decPred fun S : Finset ι ↦
         stateStratum S ⊆ realFunctionalStratum hΓ w f v
       Finset.univ.filter fun S ↦ stateStratum S ⊆ realFunctionalStratum hΓ w f v) := by rfl

@[simp, grind =]
theorem mem_realStratumStates_iff {hΓ : TauCeti.Toric.IsIntegralLattice iΓ} {w : ι → A}
    {f : Module.Dual ℝ V} {v : V} {S : Finset ι} :
    S ∈ realStratumStates hΓ w f v ↔ stateStratum S ⊆ realFunctionalStratum hΓ w f v := by
  classical simp [realStratumStates_def]

theorem realFunctionalStratum_eq_biUnion_stateStratum (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (w : ι → A) (f : Module.Dual ℝ V) (v : V) :
    realFunctionalStratum hΓ w f v = ⋃ S ∈ realStratumStates hΓ w f v, stateStratum S := by
  ext x; simp only [Set.mem_iUnion, mem_realStratumStates_iff]
  exact ⟨fun hx ↦ ⟨pointState x,
    (mem_realFunctionalStratum_iff_stateStratum_subset hΓ w f v x).mp hx,
    mem_stateStratum_self x⟩, fun ⟨_, hS, hxS⟩ ↦ hS hxS⟩

/-- Maximal state lemma for a nonempty real-functional cone-minimizer stratum. -/
theorem realMaxState_isGreatest {hΓ : TauCeti.Toric.IsIntegralLattice iΓ} {w : ι → A}
    {f : Module.Dual ℝ V} {v : V} (hv : (realFunctionalStratum hΓ w f v).Nonempty) :
    IsGreatest {S : Finset ι | stateStratum S ⊆ realFunctionalStratum hΓ w f v}
      (realMaxState hΓ w v) := by
  classical
  have hsub : ∀ S : Finset ι,
      stateStratum S ⊆ realFunctionalStratum hΓ w f v → S ⊆ realMaxState hΓ w v := by
    intro S hS j hjS
    have hxS := realFunctionalStratum_subset_realLimitSubspace hΓ w f v
      (hS (stateIndicator_mem_stateStratum S))
    rw [← coordZeroLocus_compl_realMaxState, mem_coordZeroLocus_iff] at hxS
    by_contra hjM
    have h1 := hxS j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjM⟩)
    simp [hjS] at h1
  refine ⟨?_, fun S hS ↦ hsub S hS⟩
  obtain ⟨x₀, hx₀⟩ := hv
  have hx₀_sub := hsub (pointState x₀)
    ((mem_realFunctionalStratum_iff_stateStratum_subset hΓ w f v x₀).mp hx₀)
  intro y hy
  have hy_state : pointState y = realMaxState hΓ w v := mem_stateStratum_iff.mp hy
  refine mem_realFunctionalStratum_of_cone_le hx₀ ?_ ?_
  · rw [pointCone_def, hy_state]; exact mem_stateCone_realMaxState hΓ w v
  · rw [pointCone_def, pointCone_def, hy_state]; exact stateCone_anti hΓ w hx₀_sub

theorem maximal_stateStratum_subset_realFunctionalStratum_iff
    {hΓ : TauCeti.Toric.IsIntegralLattice iΓ} {w : ι → A} {f : Module.Dual ℝ V} {v : V}
    (hv : (realFunctionalStratum hΓ w f v).Nonempty) {M : Finset ι} :
    Maximal (fun S : Finset ι ↦ stateStratum S ⊆ realFunctionalStratum hΓ w f v) M ↔
      M = realMaxState hΓ w v := by
  have hgreat := realMaxState_isGreatest hv
  exact ⟨fun hM ↦ Finset.Subset.antisymm (hgreat.2 hM.1) (hM.2 hgreat.1 (hgreat.2 hM.1)),
    fun h ↦ h ▸ ⟨hgreat.1, fun _ hS _ ↦ hgreat.2 hS⟩⟩

/-- Absorption property for `realFunctionalStratum`. -/
theorem realFunctionalStratum_absorb (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (w : ι → A)
    (f : Module.Dual ℝ V) (v : V) {C B D : Finset ι} (hCB : C ⊆ B) (hBD : B ⊆ D)
    (hC : stateStratum C ⊆ realFunctionalStratum hΓ w f v)
    (hD : stateStratum D ⊆ realFunctionalStratum hΓ w f v) :
    stateStratum B ⊆ realFunctionalStratum hΓ w f v := by
  have hxC := hC (stateIndicator_mem_stateStratum C)
  have hvD : v ∈ stateCone hΓ w D := by
    have hxD := realFunctionalStratum_subset_realLimitSubspace hΓ w f v
      (hD (stateIndicator_mem_stateStratum D))
    rwa [mem_realLimitSubspace_iff, pointCone_def, pointState_stateIndicator] at hxD
  intro y hy
  have hy_state : pointState y = B := mem_stateStratum_iff.mp hy
  refine mem_realFunctionalStratum_of_cone_le hxC ?_ ?_
  · rw [pointCone_def, hy_state]; exact stateCone_anti hΓ w hBD hvD
  · rw [pointCone_def, pointCone_def, hy_state, pointState_stateIndicator]
    exact stateCone_anti hΓ w hCB

/-- Finite set of inclusion-minimal coordinate states $A \subseteq \iota$ with
$L(A) \subseteq \mathrm{realFunctionalStratum}$. -/
noncomputable def realMinStates (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (w : ι → A)
    (f : Module.Dual ℝ V) (v : V) : Finset (Finset ι) :=
  let _ := Classical.decPred fun A : Finset ι ↦
    Minimal (fun S : Finset ι ↦ stateStratum S ⊆ realFunctionalStratum hΓ w f v) A
  Finset.univ.filter fun A ↦
    Minimal (fun S : Finset ι ↦ stateStratum S ⊆ realFunctionalStratum hΓ w f v) A

theorem realMinStates_def (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (w : ι → A)
    (f : Module.Dual ℝ V) (v : V) :
    realMinStates hΓ w f v =
      (let _ := Classical.decPred fun A : Finset ι ↦
         Minimal (fun S : Finset ι ↦ stateStratum S ⊆ realFunctionalStratum hΓ w f v) A
       Finset.univ.filter fun A ↦
         Minimal (fun S : Finset ι ↦ stateStratum S ⊆ realFunctionalStratum hΓ w f v) A) := by rfl

@[simp, grind =]
theorem mem_realMinStates_iff {hΓ : TauCeti.Toric.IsIntegralLattice iΓ} {w : ι → A}
    {f : Module.Dual ℝ V} {v : V} {A : Finset ι} :
    A ∈ realMinStates hΓ w f v ↔
      Minimal (fun S : Finset ι ↦ stateStratum S ⊆ realFunctionalStratum hΓ w f v) A := by
  classical simp [realMinStates_def]

/-- Complete algebraic-geometric and topological structure of a nonempty real-functional
cone-minimizer stratum. -/
theorem realFunctionalStratum_structure [DecidableEq ι]
    {hΓ : TauCeti.Toric.IsIntegralLattice iΓ} {w : ι → A} {f : Module.Dual ℝ V} {v : V}
    (hv : (realFunctionalStratum hΓ w f v).Nonempty) :
    (realMinStates hΓ w f v).Nonempty ∧
    (∀ A ∈ realMinStates hΓ w f v, A ⊆ realMaxState hΓ w v) ∧
    realFunctionalStratum hΓ w f v =
      (⋃ A ∈ realMinStates hΓ w f v, stateIntervalStratum A (realMaxState hΓ w v)) ∧
    realFunctionalStratum hΓ w f v =
      coordZeroLocus (Finset.univ \ realMaxState hΓ w v) ∩
        (⋃ A ∈ realMinStates hΓ w f v, coordNonzeroLocus A) ∧
    realFunctionalStratum hΓ w f v =
      realLimitSubspace hΓ w v ∩ (⋃ A ∈ realMinStates hΓ w f v, coordNonzeroLocus A) ∧
    realFunctionalStratum hΓ w f v =
      realLimitSubspace hΓ w v \
        (⋃ R ∈ stateTransversals (realMaxState hΓ w v) (realMinStates hΓ w f v),
          coordZeroLocus R) ∧
    (∀ R ∈ stateTransversals (realMaxState hΓ w v) (realMinStates hΓ w f v),
      R ⊆ realMaxState hΓ w v ∧ R.Nonempty) ∧
    @IsOpen (realLimitSubspace hΓ w v)
      (@instTopologicalSpaceSubtype _ _ (AlgebraicGeometry.affineZariskiTopology ℂ ι))
      ((Subtype.val : realLimitSubspace hΓ w v → (ι → ℂ)) ⁻¹' realFunctionalStratum hΓ w f v) ∧
    @IsLocallyClosed (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
      (realFunctionalStratum hΓ w f v) ∧
    @closure (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
      (realFunctionalStratum hΓ w f v) = realLimitSubspace hΓ w v ∧
    @IsIrreducible (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
      (realFunctionalStratum hΓ w f v) ∧
    @IsConnected (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
      (realFunctionalStratum hΓ w f v) ∧
    IsConnected (realFunctionalStratum hΓ w f v) ∧
    IsOpen ((Subtype.val : realLimitSubmodule hΓ w v → (ι → ℂ)) ⁻¹'
      realFunctionalStratum hΓ w f v) := by
  let M := realMaxState hΓ w v
  let mins := realMinStates hΓ w f v
  have hgreat := realMaxState_isGreatest hv
  have hex_min : ∀ S : Finset ι,
      stateStratum S ⊆ realFunctionalStratum hΓ w f v → ∃ A ∈ mins, A ⊆ S := fun S hS ↦ by
    let F := (realStratumStates hΓ w f v).filter (· ⊆ S)
    have hSF : S ∈ F := Finset.mem_filter.mpr ⟨mem_realStratumStates_iff.mpr hS, Subset.rfl⟩
    obtain ⟨A, hAmin⟩ := Finset.exists_minimal (s := F) ⟨S, hSF⟩
    obtain ⟨hA_str, hAS⟩ := Finset.mem_filter.mp hAmin.1
    refine ⟨A, mem_realMinStates_iff.mpr ⟨mem_realStratumStates_iff.mp hA_str, fun T hT hTA ↦ ?_⟩,
      hAS⟩
    exact hAmin.2 (Finset.mem_filter.mpr ⟨mem_realStratumStates_iff.mpr hT, hTA.trans hAS⟩) hTA
  obtain ⟨A₀, hA₀_mem, -⟩ := hex_min M hgreat.1
  have hmins_ne : mins.Nonempty := ⟨A₀, hA₀_mem⟩
  have hmins_sub : ∀ A ∈ mins, A ⊆ M := fun A hA ↦ hgreat.2 (mem_realMinStates_iff.mp hA).1
  have heq_int : realFunctionalStratum hΓ w f v = ⋃ A ∈ mins, stateIntervalStratum A M := by
    ext x; simp only [Set.mem_iUnion, mem_stateIntervalStratum_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨A, hA, hAx, hxM⟩ ↦ realFunctionalStratum_absorb hΓ w f v hAx hxM
      (mem_realMinStates_iff.mp hA).1 hgreat.1 (mem_stateStratum_self x)⟩
    have hSx := (mem_realFunctionalStratum_iff_stateStratum_subset hΓ w f v x).mp hx
    obtain ⟨A, hA, hASx⟩ := hex_min (pointState x) hSx
    exact ⟨A, hA, hASx, hgreat.2 hSx⟩
  have heq_coord : realFunctionalStratum hΓ w f v =
      coordZeroLocus (Finset.univ \ M) ∩ ⋃ A ∈ mins, coordNonzeroLocus A := by
    rw [heq_int]; ext x; simp [stateIntervalStratum_eq_inter]
  have heq_lim : realFunctionalStratum hΓ w f v =
      realLimitSubspace hΓ w v ∩ ⋃ A ∈ mins, coordNonzeroLocus A := by
    rwa [coordZeroLocus_compl_realMaxState] at heq_coord
  have heq_diff : realFunctionalStratum hΓ w f v =
      realLimitSubspace hΓ w v \ ⋃ R ∈ stateTransversals M mins, coordZeroLocus R := by
    rw [heq_coord, coordZeroLocus_inter_biUnion_coordNonzeroLocus hmins_sub,
      coordZeroLocus_compl_realMaxState]
  have htrans_prop : ∀ R ∈ stateTransversals M mins, R ⊆ M ∧ R.Nonempty := fun R hR ↦ by
    obtain ⟨hRM, hhit⟩ := mem_stateTransversals_iff.mp hR
    obtain ⟨j, hj⟩ := hhit A₀ hA₀_mem
    exact ⟨hRM, j, (Finset.mem_inter.mp hj).1⟩
  let U : Set (ι → ℂ) := ⋃ A ∈ mins, coordNonzeroLocus A
  have hU_zar : @IsOpen (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι) U :=
    @isOpen_biUnion _ _ (AlgebraicGeometry.affineZariskiTopology ℂ ι) _ _
      fun A _ ↦ isOpen_affineZariski_coordNonzeroLocus A
  have hZ_closed : @IsClosed (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
      (realLimitSubspace hΓ w v) :=
    coordZeroLocus_compl_realMaxState hΓ w v ▸ isClosed_affineZariski_coordZeroLocus _
  have hZ_irr : @IsIrreducible (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
      (realLimitSubspace hΓ w v) :=
    coordZeroLocus_compl_realMaxState hΓ w v ▸ isIrreducible_affineZariski_coordZeroLocus _
  have hZar_sub : @IsOpen (realLimitSubspace hΓ w v)
      (@instTopologicalSpaceSubtype _ _ (AlgebraicGeometry.affineZariskiTopology ℂ ι))
      ((Subtype.val : realLimitSubspace hΓ w v → (ι → ℂ)) ⁻¹'
        realFunctionalStratum hΓ w f v) := by
    have hpre : (Subtype.val : realLimitSubspace hΓ w v → (ι → ℂ)) ⁻¹'
        realFunctionalStratum hΓ w f v = Subtype.val ⁻¹' U := by
      ext z; rw [Set.mem_preimage, heq_lim, Set.mem_inter_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨z.2, h⟩⟩
    rw [hpre]
    exact @isOpen_induced _ _ (AlgebraicGeometry.affineZariskiTopology ℂ ι) Subtype.val U hU_zar
  have hZar_lc : @IsLocallyClosed (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
      (realFunctionalStratum hΓ w f v) :=
    ⟨U, realLimitSubspace hΓ w v, hU_zar, hZ_closed, by rw [heq_lim, Set.inter_comm]⟩
  have hne' : (realLimitSubspace hΓ w v ∩ U).Nonempty := heq_lim ▸ hv
  have hZar_cl : @closure (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
      (realFunctionalStratum hΓ w f v) = realLimitSubspace hΓ w v := by
    rw [heq_lim]
    exact @closure_inter_isOpen_eq_of_isIrreducible _
      (AlgebraicGeometry.affineZariskiTopology ℂ ι) _ _ hZ_closed hZ_irr hU_zar hne'
  have hZar_irr : @IsIrreducible (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
      (realFunctionalStratum hΓ w f v) := by
    rw [heq_lim]
    exact @isIrreducible_inter_isOpen _ (AlgebraicGeometry.affineZariskiTopology ℂ ι) _ _
      hZ_irr hU_zar hne'
  have hZar_conn : @IsConnected (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
      (realFunctionalStratum hΓ w f v) :=
    @IsIrreducible.isConnected _ (AlgebraicGeometry.affineZariskiTopology ℂ ι) _ hZar_irr
  have hEuc_conn : IsConnected (realFunctionalStratum hΓ w f v) := by
    refine ⟨hv, ?_⟩
    rw [heq_int, ← Finset.set_biUnion_coe, ← Set.sUnion_image]
    refine isPreconnected_sUnion (stateIndicator M) _ ?_ ?_
    · rintro _ ⟨A, hA, rfl⟩
      exact stateStratum_subset_stateIntervalStratum (hmins_sub A hA) Subset.rfl
        (stateIndicator_mem_stateStratum M)
    · rintro _ ⟨A, hA, rfl⟩
      exact (isConnected_stateIntervalStratum (hmins_sub A hA)).isPreconnected
  have hEuc_open : IsOpen ((Subtype.val : realLimitSubmodule hΓ w v → (ι → ℂ)) ⁻¹'
      realFunctionalStratum hΓ w f v) := by
    have hpre : (Subtype.val : realLimitSubmodule hΓ w v → (ι → ℂ)) ⁻¹'
        realFunctionalStratum hΓ w f v = Subtype.val ⁻¹' U := by
      ext z; rw [Set.mem_preimage, heq_lim, Set.mem_inter_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨z.2, h⟩⟩
    rw [hpre]; exact (isOpen_of_isOpen_affineZariski hU_zar).preimage continuous_subtype_val
  exact ⟨hmins_ne, hmins_sub, heq_int, heq_coord, heq_lim, heq_diff, htrans_prop,
    hZar_sub, hZar_lc, hZar_cl, hZar_irr, hZar_conn, hEuc_conn, hEuc_open⟩

/-- `realFunctionalStratum hΓ w f v` bundled as an open subset of `realLimitSubmodule hΓ w v`,
equipping every real-functional cone-minimizer stratum with its smooth manifold structure. -/
def realFunctionalStratumOpens (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (w : ι → A)
    (f : Module.Dual ℝ V) (v : V) : TopologicalSpace.Opens (realLimitSubmodule hΓ w v) :=
  ⟨(Subtype.val : realLimitSubmodule hΓ w v → (ι → ℂ)) ⁻¹' realFunctionalStratum hΓ w f v, by
    classical
    rcases (realFunctionalStratum hΓ w f v).eq_empty_or_nonempty with hemp | hv
    · simp [hemp]
    · exact (realFunctionalStratum_structure hv).2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem isManifold_realFunctionalStratumOpens (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (w : ι → A) (f : Module.Dual ℝ V) (v : V) :
    IsManifold 𝓘(ℂ, realLimitSubmodule hΓ w v) ∞ (realFunctionalStratumOpens hΓ w f v) ∧
      IsManifold 𝓘(ℝ, realLimitSubmodule hΓ w v) ∞ (realFunctionalStratumOpens hΓ w f v) :=
  ⟨inferInstance, inferInstance⟩

end RealFunctionalStratum

/-! ### 3. Structure of a Hesselink Stratum for Diagonalizable Actions (§3.5) -/

section DiagStratumStructure

variable {A ι V : Type*} [AddCommGroup A] [Fintype ι] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {iΓ : DiagCochar A →+ V}

omit [Fintype ι] [FiniteDimensional ℝ V] in
/-- Positive-ray cone-minimizer vector $(-\langle \chi, \lambda \rangle / \|i_\Gamma(\lambda)\|^2)
\cdot i_\Gamma(\lambda) \in V$ associated to $\lambda \in \boldsymbol{\Gamma}(G)$. -/
noncomputable def cocharMinimizerVec (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (χ : A)
    (lam : DiagCochar A) : V :=
  (-diagCharDual hΓ χ (iΓ lam) / ‖iΓ lam‖ ^ 2) • iΓ lam

omit [Fintype ι] [FiniteDimensional ℝ V] in
theorem cocharMinimizerVec_def (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (χ : A)
    (lam : DiagCochar A) :
    cocharMinimizerVec hΓ χ lam =
      (-diagCharDual hΓ χ (iΓ lam) / ‖iΓ lam‖ ^ 2) • iΓ lam := by rfl

omit [Fintype ι] in
private lemma cocharMinimizerVec_properties [Finite ι] [Module.Finite ℤ A]
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    {w : ι → A} {χ : A} {lam : DiagCochar A}
    (hlam : lam ∈ diagStrataFinset hΓ h_inner w χ) :
    IsIndivisible lam ∧ iΓ lam ≠ 0 ∧ diagCharDual hΓ χ (iΓ lam) < 0 ∧
      0 < -diagCharDual hΓ χ (iΓ lam) / ‖iΓ lam‖ ^ 2 ∧ cocharMinimizerVec hΓ χ lam ≠ 0 ∧
      ‖cocharMinimizerVec hΓ χ lam‖ = -diagSlope iΓ χ lam ∧
      diagCharDual hΓ χ (cocharMinimizerVec hΓ χ lam) = -‖cocharMinimizerVec hΓ χ lam‖ ^ 2 ∧
      diagCharDual hΓ χ (cocharMinimizerVec hΓ χ lam) / ‖cocharMinimizerVec hΓ χ lam‖ =
        diagSlope iΓ χ lam := by
  obtain ⟨x₀, hx₀, hlam_eq⟩ := (mem_diagStrataFinset_iff hΓ h_inner).mp hlam
  have hindiv : IsIndivisible lam := hlam_eq ▸ diagWorstCochar_indivisible hΓ h_inner w χ hx₀
  have hiΓ_ne : iΓ lam ≠ 0 := by simpa using hΓ.injective.ne hindiv.1
  have hiΓ_pos : 0 < ‖iΓ lam‖ := norm_pos_iff.mpr hiΓ_ne
  have hslope_lt : diagSlope iΓ χ lam < 0 := by
    rw [← hlam_eq, diagSlope_diagWorstCochar hΓ h_inner w χ hx₀]
    exact diagMinSlope_lt_zero hΓ w χ hx₀
  have hf_lt : diagCharDual hΓ χ (iΓ lam) < 0 := by
    have hdiv : diagCharDual hΓ χ (iΓ lam) / ‖iΓ lam‖ < 0 := by
      rwa [diagCharDual_div_norm_eq_diagSlope]
    exact (div_lt_iff₀ hiΓ_pos).mp hdiv |>.trans_eq (zero_mul _)
  let c : ℝ := -diagCharDual hΓ χ (iΓ lam) / ‖iΓ lam‖ ^ 2
  have hc_pos : 0 < c := div_pos (neg_pos.mpr hf_lt) (sq_pos_of_pos hiΓ_pos)
  have hv_ne : cocharMinimizerVec hΓ χ lam ≠ 0 := smul_ne_zero hc_pos.ne' hiΓ_ne
  have hv_norm : ‖cocharMinimizerVec hΓ χ lam‖ = -diagSlope iΓ χ lam := by
    rw [cocharMinimizerVec_def, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos,
      ← diagCharDual_div_norm_eq_diagSlope hΓ χ lam]
    dsimp only [c]; field_simp [hiΓ_pos.ne']
  have hfv : diagCharDual hΓ χ (cocharMinimizerVec hΓ χ lam) =
      -‖cocharMinimizerVec hΓ χ lam‖ ^ 2 := by
    rw [hv_norm, ← diagCharDual_div_norm_eq_diagSlope hΓ χ lam, cocharMinimizerVec_def,
      map_smul, smul_eq_mul]
    field_simp [hiΓ_pos.ne']
  have hfv_div : diagCharDual hΓ χ (cocharMinimizerVec hΓ χ lam) /
      ‖cocharMinimizerVec hΓ χ lam‖ = diagSlope iΓ χ lam := by
    have hv_pos : 0 < ‖cocharMinimizerVec hΓ χ lam‖ := norm_pos_iff.mpr hv_ne
    rw [hfv, neg_div, sq, mul_div_cancel_right₀ _ hv_pos.ne', hv_norm, neg_neg]
  exact ⟨hindiv, hiΓ_ne, hf_lt, hc_pos, hv_ne, hv_norm, hfv, hfv_div⟩

/-- Identification of each Hesselink stratum $S^\chi_\lambda$ ($\lambda \in \Lambda^\chi$) with
the real-functional cone-minimizer stratum of `diagCharDual hΓ χ` at
`cocharMinimizerVec hΓ χ lam`. -/
theorem diagStratum_eq_realFunctionalStratum [Module.Finite ℤ A]
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    {w : ι → A} {χ : A} {lam : DiagCochar A}
    (hlam : lam ∈ diagStrataFinset hΓ h_inner w χ) :
    diagStratum hΓ h_inner w χ lam =
      realFunctionalStratum hΓ w (diagCharDual hΓ χ) (cocharMinimizerVec hΓ χ lam) := by
  obtain ⟨hindiv, hiΓ_ne, hf_lt, hc_pos, hv_ne, -, hfv, hfv_div⟩ :=
    cocharMinimizerVec_properties hΓ h_inner hlam
  let f := diagCharDual hΓ χ
  let v := cocharMinimizerVec hΓ χ lam
  let c : ℝ := -f (iΓ lam) / ‖iΓ lam‖ ^ 2
  have hv_eq : v = c • iΓ lam := cocharMinimizerVec_def hΓ χ lam
  have hiΓ_eq : iΓ lam = c⁻¹ • v := by rw [hv_eq, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
  ext x
  let σ := pointCone hΓ w x
  let hσ_rat := isRationalPolyhedralCone_pointCone hΓ w x
  let hσ_fg := hσ_rat.fg
  rw [mem_diagStratum_iff, mem_realFunctionalStratum_iff,
    exists_coneMinimizer_eq_iff_of_apply_eq_neg_norm_sq hσ_fg hv_ne hfv]
  constructor
  · rintro ⟨hx, hlam_eq⟩
    have hadapt : IsAdaptedCochar iΓ w χ x lam :=
      hlam_eq ▸ diagWorstCochar_adapted hΓ h_inner w χ hx
    have hiΓ_mem : iΓ lam ∈ σ := (mem_pointCone_iΓ_iff hΓ).mpr hadapt.1.1
    have hv_mem : v ∈ σ := hv_eq ▸ σ.smul_mem hc_pos.le hiΓ_mem
    have hf_ex : ∃ u ∈ σ, f u < 0 := ⟨iΓ lam, hiΓ_mem, hf_lt⟩
    refine ⟨hf_ex, ⟨hv_mem, hv_ne⟩, fun u hu ↦ ?_⟩
    have hf_int : ∀ m : DiagCochar A, ∃ k : ℤ, f (iΓ m) = k := fun m ↦
      ⟨diagPairing χ m, diagCharDual_apply hΓ χ m⟩
    have hs_spec := coneSphereMinimizer_spec f σ hσ_fg hf_ex
    obtain ⟨lam', ⟨hlam'_indiv, r', hr'_pos, hlam'_ray⟩, -⟩ :=
      unique_cone_min_rational hΓ hσ_rat h_inner hf_int hf_ex hs_spec.1 hs_spec.2
    have hlam'_Cx : lam' ∈ limitCocharSet w x :=
      (mem_pointCone_iΓ_iff hΓ).mp (hlam'_ray ▸ σ.smul_mem hr'_pos.le hs_spec.1.2)
    have hlam'_norm : ‖iΓ lam'‖ = r' := by
      rw [hlam'_ray, norm_smul, Real.norm_eq_abs, abs_of_pos hr'_pos,
        norm_coneSphereMinimizer, mul_one]
    have hslope_lam' : diagSlope iΓ χ lam' = -‖coneMinimizer f σ hσ_fg hf_ex‖ := by
      rw [← diagCharDual_div_norm_eq_diagSlope hΓ χ lam', hlam'_ray, map_smul, smul_eq_mul,
        ← hlam'_ray, hlam'_norm, mul_div_cancel_left₀ _ hr'_pos.ne',
        (coneMinimizer_spec f σ hσ_fg hf_ex).2.2.2.2.2]
    have hle_min : diagMinSlope iΓ w χ x ≤ diagSlope iΓ χ lam' := by
      rw [diagMinSlope_def]
      refine csInf_le ⟨-‖coneMinimizer f σ hσ_fg hf_ex‖, by
        rintro _ ⟨l, hl, rfl⟩; rw [← diagCharDual_div_norm_eq_diagSlope hΓ χ l]
        exact (neg_norm_coneMinimizer_le_div_norm hσ_fg hf_ex
          ((mem_pointCone_iΓ_iff hΓ).mpr hl.1) (by simpa using hΓ.injective.ne hl.2)).1⟩
        ⟨lam', ⟨hlam'_Cx, hlam'_indiv.1⟩, rfl⟩
    calc
      f v / ‖v‖ = diagMinSlope iΓ w χ x := hfv_div.trans hadapt.2
      _ ≤ -‖coneMinimizer f σ hσ_fg hf_ex‖ := hle_min.trans_eq hslope_lam'
      _ ≤ f u / ‖u‖ := (neg_norm_coneMinimizer_le_div_norm hσ_fg hf_ex hu.1 hu.2).1
  · rintro ⟨-, ⟨hv_mem, -⟩, hmin⟩
    have hiΓ_mem : iΓ lam ∈ σ := hiΓ_eq ▸ σ.smul_mem (inv_pos.mpr hc_pos).le hv_mem
    have hlam_Cx : lam ∈ limitCocharSet w x := (mem_pointCone_iΓ_iff hΓ).mp hiΓ_mem
    have hχ_neg : diagPairing χ lam < 0 := by
      exact_mod_cast (show (diagPairing χ lam : ℝ) < 0 by simpa using hf_lt)
    have hx_us : x ∈ diagUnstableLocus w χ :=
      (mem_diagUnstableLocus_iff_exists_neg w χ x).mpr ⟨lam, hlam_Cx, hχ_neg⟩
    refine ⟨hx_us, (eq_diagWorstCochar_of_isAdaptedCochar hΓ h_inner w χ hx_us hindiv ?_).symm⟩
    refine ⟨⟨hlam_Cx, hindiv.1⟩, ?_⟩
    have hbound : ∀ l ∈ limitCocharSet w x \ {0}, diagSlope iΓ χ lam ≤ diagSlope iΓ χ l := by
      intro l hl; rw [← hfv_div, ← diagCharDual_div_norm_eq_diagSlope hΓ χ l]
      exact hmin (iΓ l) ⟨(mem_pointCone_iΓ_iff hΓ).mpr hl.1,
        by simpa using hΓ.injective.ne hl.2⟩
    rw [diagMinSlope_def]
    exact le_antisymm
      (le_csInf ⟨diagSlope iΓ χ lam, ⟨lam, ⟨hlam_Cx, hindiv.1⟩, rfl⟩⟩
        (by rintro _ ⟨l, hl, rfl⟩; exact hbound l hl))
      (csInf_le ⟨diagSlope iΓ χ lam, by rintro _ ⟨l, hl, rfl⟩; exact hbound l hl⟩
        ⟨lam, ⟨hlam_Cx, hindiv.1⟩, rfl⟩)

/-- Equivalent characterizations of membership in a Hesselink stratum $S^\chi_\lambda$ for
$\lambda \in \Lambda^\chi$: (1) $x \in S^\chi_\lambda$, (2) $\langle \chi, - \rangle / \|-\|$
attains a negative relative minimum on $\sigma_x \setminus \{0\}$ at $i_\Gamma(\lambda)$, and
(3) $L(S_x) \subseteq S^\chi_\lambda$. -/
theorem stratum_structure_prelim [Module.Finite ℤ A] (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    {w : ι → A} {χ : A} {lam : DiagCochar A}
    (hlam : lam ∈ diagStrataFinset hΓ h_inner w χ) (x : ι → ℂ) :
    List.TFAE
      [x ∈ diagStratum hΓ h_inner w χ lam,
       (∃ u ∈ pointCone hΓ w x, diagCharDual hΓ χ u < 0) ∧
         iΓ lam ∈ (pointCone hΓ w x : Set V) \ {0} ∧
         ∀ u ∈ (pointCone hΓ w x : Set V) \ {0},
           diagCharDual hΓ χ (iΓ lam) / ‖iΓ lam‖ ≤ diagCharDual hΓ χ u / ‖u‖,
       stateStratum (pointState x) ⊆ diagStratum hΓ h_inner w χ lam] := by
  have heq := diagStratum_eq_realFunctionalStratum hΓ h_inner hlam
  have hne : (realFunctionalStratum hΓ w (diagCharDual hΓ χ)
      (cocharMinimizerVec hΓ χ lam)).Nonempty :=
    heq ▸ (diagStratum_nonempty_iff_mem_diagStrataFinset hΓ h_inner).mpr hlam
  obtain ⟨-, hiΓ_ne, -, hc_pos, hv_ne, -, -, hfv_div⟩ :=
    cocharMinimizerVec_properties hΓ h_inner hlam
  have hv_cone : cocharMinimizerVec hΓ χ lam ∈ (pointCone hΓ w x : Set V) \ {0} ↔
      iΓ lam ∈ (pointCone hΓ w x : Set V) \ {0} := by
    refine ⟨fun ⟨hv_mem, _⟩ ↦ ⟨?_, hiΓ_ne⟩, fun ⟨hiΓ_mem, _⟩ ↦ ⟨?_, hv_ne⟩⟩
    · have h1 : iΓ lam = (-diagCharDual hΓ χ (iΓ lam) / ‖iΓ lam‖ ^ 2)⁻¹ •
          cocharMinimizerVec hΓ χ lam := by
        rw [cocharMinimizerVec_def, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
      rw [h1]; exact (pointCone hΓ w x).smul_mem (inv_pos.mpr hc_pos).le hv_mem
    · rw [cocharMinimizerVec_def]; exact (pointCone hΓ w x).smul_mem hc_pos.le hiΓ_mem
  have hv_slope : diagCharDual hΓ χ (cocharMinimizerVec hΓ χ lam) /
      ‖cocharMinimizerVec hΓ χ lam‖ = diagCharDual hΓ χ (iΓ lam) / ‖iΓ lam‖ :=
    hfv_div.trans (diagCharDual_div_norm_eq_diagSlope hΓ χ lam).symm
  tfae_have 1 ↔ 2 := by
    rw [heq, mem_realFunctionalStratum_iff_isMin hne x, hv_cone]
    simp_rw [hv_slope]
  tfae_have 1 ↔ 3 := by
    rw [heq]; exact mem_realFunctionalStratum_iff_stateStratum_subset hΓ w _ _ x
  tfae_finish

/-- Finite set of coordinate states $S \subseteq \iota$ with $L(S) \subseteq S^\chi_\lambda$. -/
noncomputable def diagStratumStates [Module.Finite ℤ A] (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) (lam : DiagCochar A) : Finset (Finset ι) :=
  let _ := Classical.decPred fun S : Finset ι ↦ stateStratum S ⊆ diagStratum hΓ h_inner w χ lam
  Finset.univ.filter fun S ↦ stateStratum S ⊆ diagStratum hΓ h_inner w χ lam

theorem diagStratumStates_def [Module.Finite ℤ A] (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) (lam : DiagCochar A) :
    diagStratumStates hΓ h_inner w χ lam =
      (let _ := Classical.decPred fun S : Finset ι ↦
         stateStratum S ⊆ diagStratum hΓ h_inner w χ lam
       Finset.univ.filter fun S ↦ stateStratum S ⊆ diagStratum hΓ h_inner w χ lam) := by rfl

@[simp, grind =]
theorem mem_diagStratumStates_iff [Module.Finite ℤ A] {hΓ : TauCeti.Toric.IsIntegralLattice iΓ}
    {h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k}
    {w : ι → A} {χ : A} {lam : DiagCochar A} {S : Finset ι} :
    S ∈ diagStratumStates hΓ h_inner w χ lam ↔
      stateStratum S ⊆ diagStratum hΓ h_inner w χ lam := by
  classical simp [diagStratumStates_def]

/-- Every Hesselink stratum $S^\chi_\lambda$ ($\lambda \in \Lambda^\chi$) is a nonempty finite
pairwise-disjoint union of $G$-invariant Zariski-locally-closed coordinate strata $L(S)$. -/
theorem stratum_structure_prelim_cor [Module.Finite ℤ A] (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) {lam : DiagCochar A}
    (hlam : lam ∈ diagStrataFinset hΓ h_inner w χ) :
    (diagStratumStates hΓ h_inner w χ lam).Nonempty ∧
    diagStratum hΓ h_inner w χ lam =
      (⋃ S ∈ diagStratumStates hΓ h_inner w χ lam, stateStratum S) ∧
    (diagStratumStates hΓ h_inner w χ lam : Set (Finset ι)).PairwiseDisjoint stateStratum ∧
    (∀ S ∈ diagStratumStates hΓ h_inner w χ lam,
      (∀ (g : DiagGroupPoints A) (x : ι → ℂ),
        diagSmul w g x ∈ stateStratum S ↔ x ∈ stateStratum S) ∧
      @IsLocallyClosed (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
        (stateStratum S)) := by
  have heq := diagStratum_eq_realFunctionalStratum hΓ h_inner hlam
  have hstates : diagStratumStates hΓ h_inner w χ lam =
      realStratumStates hΓ w (diagCharDual hΓ χ) (cocharMinimizerVec hΓ χ lam) := by
    ext S; simp [heq]
  obtain ⟨x₀, hx₀⟩ := (diagStratum_nonempty_iff_mem_diagStrataFinset hΓ h_inner).mpr hlam
  refine ⟨⟨pointState x₀, mem_diagStratumStates_iff.mpr ?_⟩, ?_,
    fun _ _ _ _ hne ↦ pairwise_disjoint_stateStratum hne,
    fun S _ ↦ ⟨fun g x ↦ stateStratum_smul_invariant w S g,
      isLocallyClosed_affineZariski_stateStratum S⟩⟩
  · rw [heq] at hx₀ ⊢
    exact (mem_realFunctionalStratum_iff_stateStratum_subset hΓ w _ _ x₀).mp hx₀
  · rw [heq, hstates, realFunctionalStratum_eq_biUnion_stateStratum]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Maximal coordinate state $\mathcal{M}_\lambda = \{j \in \iota \mid
\langle w_j, \lambda \rangle \ge 0\}$ of $\lambda \in \boldsymbol{\Gamma}(G)$. -/
def maxStateOfCochar (w : ι → A) (lam : DiagCochar A) : Finset ι :=
  Finset.univ.filter fun j ↦ 0 ≤ diagPairing (w j) lam

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem maxStateOfCochar_def (w : ι → A) (lam : DiagCochar A) :
    maxStateOfCochar w lam = Finset.univ.filter fun j ↦ 0 ≤ diagPairing (w j) lam := by rfl

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
@[simp, grind =]
theorem mem_maxStateOfCochar_iff {w : ι → A} {lam : DiagCochar A} {j : ι} :
    j ∈ maxStateOfCochar w lam ↔ 0 ≤ diagPairing (w j) lam := by
  simp only [maxStateOfCochar_def, Finset.mem_filter, Finset.mem_univ, true_and]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem coordZeroLocus_compl_maxStateOfCochar [DecidableEq ι] (w : ι → A) (lam : DiagCochar A) :
    coordZeroLocus (Finset.univ \ maxStateOfCochar w lam) = limitSubspace w lam := by
  ext x
  simp only [mem_coordZeroLocus_iff, Finset.mem_sdiff, Finset.mem_univ, true_and,
    mem_maxStateOfCochar_iff, not_le, mem_limitSubspace_iff_eq_zero_of_neg]

theorem realMaxState_cocharMinimizerVec [Module.Finite ℤ A]
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) {χ : A} {lam : DiagCochar A}
    (hlam : lam ∈ diagStrataFinset hΓ h_inner w χ) :
    realMaxState hΓ w (cocharMinimizerVec hΓ χ lam) = maxStateOfCochar w lam := by
  obtain ⟨-, -, -, hc_pos, -⟩ := cocharMinimizerVec_properties hΓ h_inner hlam
  ext j
  simp only [mem_realMaxState_iff, cocharMinimizerVec_def, map_smul, smul_eq_mul,
    TauCeti.Toric.IsIntegralLattice.realCharacter_apply, evalWeightHom_apply,
    mem_maxStateOfCochar_iff]
  rw [mul_nonneg_iff_of_pos_left hc_pos]; exact Int.cast_nonneg_iff

theorem realLimitSubspace_cocharMinimizerVec [Module.Finite ℤ A]
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) {χ : A} {lam : DiagCochar A}
    (hlam : lam ∈ diagStrataFinset hΓ h_inner w χ) :
    realLimitSubspace hΓ w (cocharMinimizerVec hΓ χ lam) = limitSubspace w lam := by
  classical
  rw [← coordZeroLocus_compl_realMaxState, realMaxState_cocharMinimizerVec hΓ h_inner w hlam,
    coordZeroLocus_compl_maxStateOfCochar]

/-- Unique maximal state for $S^\chi_\lambda$ ($\lambda \in \Lambda^\chi$):
$\mathcal{M}_\lambda = \{j \in \iota \mid \langle w_j, \lambda \rangle \ge 0\}$ is the unique
inclusion-maximal coordinate subset $S \subseteq \iota$ with $L(S) \subseteq S^\chi_\lambda$,
and $V(\iota \setminus \mathcal{M}_\lambda) = X_\lambda$. -/
theorem stratum_comb [DecidableEq ι] [Module.Finite ℤ A]
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) {lam : DiagCochar A}
    (hlam : lam ∈ diagStrataFinset hΓ h_inner w χ) :
    IsGreatest {S : Finset ι | stateStratum S ⊆ diagStratum hΓ h_inner w χ lam}
      (maxStateOfCochar w lam) ∧
    (∃! M : Finset ι,
      Maximal (fun S : Finset ι ↦ stateStratum S ⊆ diagStratum hΓ h_inner w χ lam) M) ∧
    coordZeroLocus (Finset.univ \ maxStateOfCochar w lam) = limitSubspace w lam := by
  have heq := diagStratum_eq_realFunctionalStratum hΓ h_inner hlam
  have hne : (realFunctionalStratum hΓ w (diagCharDual hΓ χ)
      (cocharMinimizerVec hΓ χ lam)).Nonempty :=
    heq ▸ (diagStratum_nonempty_iff_mem_diagStrataFinset hΓ h_inner).mpr hlam
  have hM := realMaxState_cocharMinimizerVec hΓ h_inner w hlam
  have hgreat : IsGreatest {S : Finset ι | stateStratum S ⊆ diagStratum hΓ h_inner w χ lam}
      (maxStateOfCochar w lam) := by rw [heq, ← hM]; exact realMaxState_isGreatest hne
  refine ⟨hgreat, ⟨maxStateOfCochar w lam, ?_, fun M' hM' ↦ ?_⟩,
    coordZeroLocus_compl_maxStateOfCochar w lam⟩
  · rw [heq, ← hM]; exact (maximal_stateStratum_subset_realFunctionalStratum_iff hne).mpr rfl
  · rw [heq] at hM'
    exact ((maximal_stateStratum_subset_realFunctionalStratum_iff hne).mp hM').trans hM

/-- Absorption property for $S^\chi_\lambda$ ($\lambda \in \Lambda^\chi$): if
$C \subseteq B \subseteq D \subseteq \iota$ and both $L(C)$ and $L(D)$ are contained in
$S^\chi_\lambda$, then $L(B) \subseteq S^\chi_\lambda$. -/
theorem stratum_absorb [Module.Finite ℤ A] (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) {lam : DiagCochar A}
    (hlam : lam ∈ diagStrataFinset hΓ h_inner w χ) {C B D : Finset ι}
    (hCB : C ⊆ B) (hBD : B ⊆ D)
    (hC : stateStratum C ⊆ diagStratum hΓ h_inner w χ lam)
    (hD : stateStratum D ⊆ diagStratum hΓ h_inner w χ lam) :
    stateStratum B ⊆ diagStratum hΓ h_inner w χ lam := by
  have heq := diagStratum_eq_realFunctionalStratum hΓ h_inner hlam
  rw [heq] at hC hD ⊢
  exact realFunctionalStratum_absorb hΓ w (diagCharDual hΓ χ) (cocharMinimizerVec hΓ χ lam)
    hCB hBD hC hD

/-- Finite set of inclusion-minimal coordinate states $A \subseteq \iota$ satisfying
$L(A) \subseteq S^\chi_\lambda$. -/
noncomputable def diagStratumMinStates [Module.Finite ℤ A]
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) (lam : DiagCochar A) : Finset (Finset ι) :=
  let _ := Classical.decPred fun A : Finset ι ↦
    Minimal (fun S : Finset ι ↦ stateStratum S ⊆ diagStratum hΓ h_inner w χ lam) A
  Finset.univ.filter fun A ↦
    Minimal (fun S : Finset ι ↦ stateStratum S ⊆ diagStratum hΓ h_inner w χ lam) A

theorem diagStratumMinStates_def [Module.Finite ℤ A] (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) (lam : DiagCochar A) :
    diagStratumMinStates hΓ h_inner w χ lam =
      (let _ := Classical.decPred fun A : Finset ι ↦
         Minimal (fun S : Finset ι ↦ stateStratum S ⊆ diagStratum hΓ h_inner w χ lam) A
       Finset.univ.filter fun A ↦
         Minimal (fun S : Finset ι ↦ stateStratum S ⊆ diagStratum hΓ h_inner w χ lam) A) := by rfl

@[simp, grind =]
theorem mem_diagStratumMinStates_iff [Module.Finite ℤ A]
    {hΓ : TauCeti.Toric.IsIntegralLattice iΓ}
    {h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k}
    {w : ι → A} {χ : A} {lam : DiagCochar A} {A : Finset ι} :
    A ∈ diagStratumMinStates hΓ h_inner w χ lam ↔
      Minimal (fun S : Finset ι ↦ stateStratum S ⊆ diagStratum hΓ h_inner w χ lam) A := by
  classical simp [diagStratumMinStates_def]

/-- Full geometric and topological description of each Hesselink stratum $S^\chi_\lambda$
($\lambda \in \Lambda^\chi$): interval-state and principal-open decomposition inside $X_\lambda$,
complement of a finite union of coordinate linear subspaces, Zariski openness in $X_\lambda$,
Zariski local closedness, Zariski closure $\overline{S^\chi_\lambda} = X_\lambda$, Zariski
irreducibility, Zariski and Euclidean connectedness, and Euclidean openness in `limitSubmodule`.
-/
theorem strata_struct [DecidableEq ι] [Module.Finite ℤ A]
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) {lam : DiagCochar A}
    (hlam : lam ∈ diagStrataFinset hΓ h_inner w χ) :
    (diagStratumMinStates hΓ h_inner w χ lam).Nonempty ∧
    (∀ A ∈ diagStratumMinStates hΓ h_inner w χ lam, A ⊆ maxStateOfCochar w lam) ∧
    diagStratum hΓ h_inner w χ lam =
      (⋃ A ∈ diagStratumMinStates hΓ h_inner w χ lam,
        stateIntervalStratum A (maxStateOfCochar w lam)) ∧
    diagStratum hΓ h_inner w χ lam =
      coordZeroLocus (Finset.univ \ maxStateOfCochar w lam) ∩
        (⋃ A ∈ diagStratumMinStates hΓ h_inner w χ lam, coordNonzeroLocus A) ∧
    diagStratum hΓ h_inner w χ lam =
      limitSubspace w lam ∩
        (⋃ A ∈ diagStratumMinStates hΓ h_inner w χ lam, coordNonzeroLocus A) ∧
    diagStratum hΓ h_inner w χ lam =
      limitSubspace w lam \
        (⋃ R ∈ stateTransversals (maxStateOfCochar w lam)
          (diagStratumMinStates hΓ h_inner w χ lam), coordZeroLocus R) ∧
    (∀ R ∈ stateTransversals (maxStateOfCochar w lam)
        (diagStratumMinStates hΓ h_inner w χ lam),
      R ⊆ maxStateOfCochar w lam ∧ R.Nonempty) ∧
    @IsOpen (limitSubspace w lam)
      (@instTopologicalSpaceSubtype _ _ (AlgebraicGeometry.affineZariskiTopology ℂ ι))
      ((Subtype.val : limitSubspace w lam → (ι → ℂ)) ⁻¹' diagStratum hΓ h_inner w χ lam) ∧
    @IsLocallyClosed (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
      (diagStratum hΓ h_inner w χ lam) ∧
    @closure (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
      (diagStratum hΓ h_inner w χ lam) = limitSubspace w lam ∧
    @IsIrreducible (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
      (diagStratum hΓ h_inner w χ lam) ∧
    @IsConnected (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
      (diagStratum hΓ h_inner w χ lam) ∧
    IsConnected (diagStratum hΓ h_inner w χ lam) ∧
    IsOpen ((Subtype.val : limitSubmodule w lam → (ι → ℂ)) ⁻¹'
      diagStratum hΓ h_inner w χ lam) := by
  have heq := diagStratum_eq_realFunctionalStratum hΓ h_inner hlam
  have hne : (realFunctionalStratum hΓ w (diagCharDual hΓ χ)
      (cocharMinimizerVec hΓ χ lam)).Nonempty :=
    heq ▸ (diagStratum_nonempty_iff_mem_diagStrataFinset hΓ h_inner).mpr hlam
  have hM := realMaxState_cocharMinimizerVec hΓ h_inner w hlam
  have hlim := realLimitSubspace_cocharMinimizerVec hΓ h_inner w hlam
  have hsubmod : realLimitSubmodule hΓ w (cocharMinimizerVec hΓ χ lam) = limitSubmodule w lam :=
    SetLike.ext' (by rw [coe_realLimitSubmodule, coe_limitSubmodule, hlim])
  have hmins : diagStratumMinStates hΓ h_inner w χ lam =
      realMinStates hΓ w (diagCharDual hΓ χ) (cocharMinimizerVec hΓ χ lam) := by
    ext A; simp [heq]
  rcases realFunctionalStratum_structure hne with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  rw [← hmins] at h1 h2 h3 h4 h5 h6 h7
  rw [hM] at h2 h3 h4 h6 h7
  rw [← heq] at h3 h4 h5 h6 h8 h9 h10 h11 h12 h13 h14
  rw [hlim] at h5 h6 h8 h10
  rw [hsubmod] at h14
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- `diagStratum hΓ h_inner w χ lam` bundled as an open subset of `limitSubmodule w lam`,
carrying its canonical smooth manifold structure. -/
def diagStratumOpens [Module.Finite ℤ A] (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) (lam : DiagCochar A) :
    TopologicalSpace.Opens (limitSubmodule w lam) :=
  ⟨(Subtype.val : limitSubmodule w lam → (ι → ℂ)) ⁻¹' diagStratum hΓ h_inner w χ lam, by
    classical
    by_cases hlam : lam ∈ diagStrataFinset hΓ h_inner w χ
    · exact (strata_struct hΓ h_inner w χ hlam).2.2.2.2.2.2.2.2.2.2.2.2.2
    · have hemp : diagStratum hΓ h_inner w χ lam = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp fun hne ↦
          hlam ((diagStratum_nonempty_iff_mem_diagStrataFinset hΓ h_inner).mp hne)
      simp [hemp]⟩

theorem isManifold_diagStratumOpens [Module.Finite ℤ A]
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) (lam : DiagCochar A) :
    IsManifold 𝓘(ℂ, limitSubmodule w lam) ∞ (diagStratumOpens hΓ h_inner w χ lam) ∧
      IsManifold 𝓘(ℝ, limitSubmodule w lam) ∞ (diagStratumOpens hΓ h_inner w χ lam) :=
  ⟨inferInstance, inferInstance⟩

end DiagStratumStructure

end Papers.arxiv_2102_02686
