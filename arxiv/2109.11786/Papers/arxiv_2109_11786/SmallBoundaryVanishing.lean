module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunping Wang, "Weighted mean topological
   dimension", arXiv:2109.11786 (v1), https://arxiv.org/abs/2109.11786, DOI:
   https://doi.org/10.1016/j.jmaa.2020.124524. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Topological.AlmostWeakSpecification
public import PaperLib.Dynamics.Topological.SmallBoundary
public import Papers.arxiv_2109_11786.IterateScaling

import PaperLib.Topology.Dimension.EuclideanDimension
import PaperLib.Topology.Dimension.ZeroDimensional

/-!
# Vanishing of Weighted Mean Dimension under the Small Boundary Property

This module proves that any weighted topological dynamical tower whose base system `(X 0, T 0)`
satisfies the small boundary property has zero weighted topological mean dimension, and deduces the
classical Lindenstrauss--Weiss vanishing theorem for topological mean dimension:

1. **Affine coordinate grid subspaces**: `affineGridPiece` and `affineGridUnion` form finite unions
   of closed coordinate affine subspaces of `Fin M × Fin c → ℝ` with at most `d₀` free time-blocks
   in `Fin M` and `(0, 1)` values elsewhere, satisfying
   `HasCoveringDimLE (affineGridUnion M c d₀) (d₀ * c)` (`hasCoveringDimLE_affineGridUnion`).
2. **Orbit-wise partition-of-unity realization**: for a continuous self-map `T : X → X` of a
   compact Hausdorff space with the small boundary property and a nonempty finite open cover `β`,
   `Dynamics.HasSmallBoundaryProperty.exists_partitionOfUnity_iterate_bound` yields a continuous
   orbit realization into `affineGridUnion M (β.card) d₀` compatible with `dynCoverJoin T β M`,
   giving `(Topology.coverMinOrder (dynCoverJoin T β M) : ℝ) < ε * (β.card : ℝ) * (M : ℝ)` for
   large `M` (`sbp_level_coverMinOrder_lt`).
3. **Zero weighted mean dimension and classical specialization**:
   `weightedMeanDim_eq_zero_of_hasSmallBoundaryProperty` and
   `topMeanDim_eq_zero_of_hasSmallBoundaryProperty`.

## Main declarations

- `Papers.arxiv_2109_11786.affineGridPiece`,
  `Papers.arxiv_2109_11786.hasCoveringDimLE_affineGridPiece`,
  `Papers.arxiv_2109_11786.affineGridUnion`,
  `Papers.arxiv_2109_11786.hasCoveringDimLE_affineGridUnion`.
- `Papers.arxiv_2109_11786.sbp_level_coverMinOrder_lt`.
- `Papers.arxiv_2109_11786.weightedMeanDim_eq_zero_of_hasSmallBoundaryProperty`.
- `Papers.arxiv_2109_11786.topMeanDim_eq_zero_of_hasSmallBoundaryProperty`,
  `Papers.arxiv_2109_11786.exists_thm3_intended_domain_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2109.11786v1`, lines 122–124 and
442–485):

- Definitions of orbit capacity, small sets, small boundary property, and Proposition
  `` (lines 444–458): `Dynamics.orbitCap`, `Dynamics.IsSmallSet`,
  `Dynamics.HasSmallBoundaryProperty`,
  `Dynamics.HasSmallBoundaryProperty.exists_partitionOfUnity`.
- Affine grid subspaces `C(I, \xi, i)` and covering-dimension bound (lines 469–475):
  `Papers.arxiv_2109_11786.affineGridPiece`, `Papers.arxiv_2109_11786.affineGridUnion`,
  `Papers.arxiv_2109_11786.hasCoveringDimLE_affineGridUnion`.
- Level-wise realization `f_N^i` and reduced cover order bound (lines 461–478):
  `Papers.arxiv_2109_11786.sbp_level_coverMinOrder_lt`.
- Theorem `` (lines 122–124 and 460–485):
  `Papers.arxiv_2109_11786.weightedMeanDim_eq_zero_of_hasSmallBoundaryProperty`.
- Classical Lindenstrauss--Weiss specialization (lines 109 and 182–183):
  `Papers.arxiv_2109_11786.topMeanDim_eq_zero_of_hasSmallBoundaryProperty`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_11786

open Dynamics Filter Function Set Topology
open scoped BigOperators ENNReal NNReal

section AffineGrid

/-- The affine coordinate subspace of `Fin M × Fin c → ℝ` whose coordinates outside `I` are
fixed to `0` or `1` according to `ξ : Fin M × Fin c → Bool`. -/
def affineGridPiece {M c : ℕ} (I : Finset (Fin M)) (ξ : Fin M × Fin c → Bool) :
    Set (Fin M × Fin c → ℝ) :=
  {y | ∀ j ∉ I, ∀ l : Fin c, y (j, l) = if ξ (j, l) then 1 else 0}

/-- Definitional formula for `affineGridPiece`. -/
theorem affineGridPiece_def {M c : ℕ} (I : Finset (Fin M)) (ξ : Fin M × Fin c → Bool) :
    affineGridPiece I ξ =
      {y : Fin M × Fin c → ℝ | ∀ j ∉ I, ∀ l : Fin c, y (j, l) = if ξ (j, l) then 1 else 0} :=
  rfl

/-- Membership characterization for `affineGridPiece`. -/
@[simp, grind =]
theorem mem_affineGridPiece_iff {M c : ℕ} {I : Finset (Fin M)} {ξ : Fin M × Fin c → Bool}
    {y : Fin M × Fin c → ℝ} :
    y ∈ affineGridPiece I ξ ↔ ∀ j ∉ I, ∀ l : Fin c, y (j, l) = if ξ (j, l) then 1 else 0 :=
  Iff.rfl

/-- Each affine coordinate subspace `affineGridPiece I ξ` is closed in
`Fin M × Fin c → ℝ`. -/
theorem isClosed_affineGridPiece {M c : ℕ} (I : Finset (Fin M)) (ξ : Fin M × Fin c → Bool) :
    IsClosed (affineGridPiece I ξ) := by
  have heq : affineGridPiece I ξ =
      ⋂ (j : Fin M) (_ : j ∉ I) (l : Fin c),
        {y : Fin M × Fin c → ℝ | y (j, l) = if ξ (j, l) then 1 else 0} := by
    ext y
    simp
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun l ↦
    isClosed_eq (continuous_apply (j, l)) continuous_const

private def piEquivHomeomorph {α β : Type*} (e : α ≃ β) : (α → ℝ) ≃ₜ (β → ℝ) where
  toFun f b := f (e.symm b)
  invFun g a := g (e a)
  left_inv _ := funext fun _ ↦ by simp
  right_inv _ := funext fun _ ↦ by simp
  continuous_toFun := continuous_pi fun b ↦ continuous_apply (e.symm b)
  continuous_invFun := continuous_pi fun a ↦ continuous_apply (e a)

private def affineGridPieceHomeomorph {M c : ℕ} (I : Finset (Fin M))
    (ξ : Fin M × Fin c → Bool) :
    affineGridPiece I ξ ≃ₜ (I × Fin c → ℝ) where
  toFun y p := y.1 (p.1.1, p.2)
  invFun z := ⟨fun p ↦ if h : p.1 ∈ I then z (⟨p.1, h⟩, p.2) else if ξ p then 1 else 0,
    fun j hj l ↦ by simp [hj]⟩
  left_inv y := Subtype.ext <| funext fun ⟨j, l⟩ ↦ by
    by_cases hj : j ∈ I
    · simp [hj]
    · simp [hj, mem_affineGridPiece_iff.mp y.2 j hj l]
  right_inv z := funext fun ⟨⟨j, hj⟩, l⟩ ↦ by simp [hj]
  continuous_toFun :=
    continuous_pi fun p ↦ (continuous_apply (p.1.1, p.2)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun p ↦ ?_) _
    by_cases hp : p.1 ∈ I
    · simpa [hp] using continuous_apply ((⟨p.1, hp⟩ : I), p.2)
    · simpa [hp] using continuous_const

/-- Each affine coordinate piece `affineGridPiece I ξ` with `I.card ≤ d₀` has Lebesgue
covering dimension at most `d₀ * c`. -/
theorem hasCoveringDimLE_affineGridPiece {M c d₀ : ℕ} {I : Finset (Fin M)}
    (hI : I.card ≤ d₀) (ξ : Fin M × Fin c → Bool) :
    HasCoveringDimLE (affineGridPiece I ξ) (d₀ * c) := by
  let e : I × Fin c ≃ Fin (I.card * c) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, Fintype.card_coe])
  let homeo : affineGridPiece I ξ ≃ₜ (Fin (I.card * c) → ℝ) :=
    (affineGridPieceHomeomorph I ξ).trans (piEquivHomeomorph e)
  exact ((homeo.hasCoveringDimLE (I.card * c)).mpr (hasCoveringDimLE_pi_real _)).mono
    (Nat.mul_le_mul_right c hI)

/-- Finite union of affine coordinate subspaces `affineGridPiece I ξ` with `I.card ≤ d₀`
and `ξ : Fin M × Fin c → Bool`. -/
def affineGridUnion (M c d₀ : ℕ) : Set (Fin M × Fin c → ℝ) :=
  ⋃ (I : Finset (Fin M)) (_ : I.card ≤ d₀) (ξ : Fin M × Fin c → Bool), affineGridPiece I ξ

/-- Definitional formula for `affineGridUnion`. -/
theorem affineGridUnion_def (M c d₀ : ℕ) :
    affineGridUnion M c d₀ =
      ⋃ (I : Finset (Fin M)) (_ : I.card ≤ d₀) (ξ : Fin M × Fin c → Bool),
        affineGridPiece I ξ := rfl

/-- Membership characterization for `affineGridUnion`. -/
@[simp, grind =]
theorem mem_affineGridUnion_iff {M c d₀ : ℕ} {y : Fin M × Fin c → ℝ} :
    y ∈ affineGridUnion M c d₀ ↔
      ∃ I : Finset (Fin M), I.card ≤ d₀ ∧
        ∃ ξ : Fin M × Fin c → Bool, y ∈ affineGridPiece I ξ := by
  simp [affineGridUnion_def]

/-- The finite union `affineGridUnion M c d₀` is closed in `Fin M × Fin c → ℝ`. -/
theorem isClosed_affineGridUnion (M c d₀ : ℕ) : IsClosed (affineGridUnion M c d₀) := by
  let idx := {p : Finset (Fin M) × (Fin M × Fin c → Bool) // p.1.card ≤ d₀}
  have heq : affineGridUnion M c d₀ = ⋃ p : idx, affineGridPiece p.1.1 p.1.2 := by
    ext y
    simp only [mem_affineGridUnion_iff, Set.mem_iUnion]
    exact ⟨fun ⟨I, hI, ξ, hy⟩ ↦ ⟨⟨(I, ξ), hI⟩, hy⟩,
      fun ⟨⟨⟨I, ξ⟩, hI⟩, hy⟩ ↦ ⟨I, hI, ξ, hy⟩⟩
  rw [heq]
  exact isClosed_iUnion_of_finite fun p ↦ isClosed_affineGridPiece p.1.1 p.1.2

/-- The finite union `affineGridUnion M c d₀` has Lebesgue covering dimension at most
`d₀ * c`. -/
theorem hasCoveringDimLE_affineGridUnion (M c d₀ : ℕ) :
    HasCoveringDimLE (affineGridUnion M c d₀) (d₀ * c) := by
  let idx := {p : Finset (Fin M) × (Fin M × Fin c → Bool) // p.1.card ≤ d₀}
  let U := affineGridUnion M c d₀
  let F : idx → Set U :=
    fun p ↦ (Subtype.val : U → Fin M × Fin c → ℝ) ⁻¹' affineGridPiece p.1.1 p.1.2
  have hF_closed : ∀ p, IsClosed (F p) := fun p ↦
    (isClosed_affineGridPiece p.1.1 p.1.2).preimage continuous_subtype_val
  have hF_cov : (⋃ p, F p) = Set.univ := Set.eq_univ_of_forall fun ⟨y, hy⟩ ↦ by
    obtain ⟨I, hI, ξ, hyI⟩ := mem_affineGridUnion_iff.mp hy
    exact Set.mem_iUnion.mpr ⟨⟨(I, ξ), hI⟩, hyI⟩
  refine hasCoveringDimLE_of_finite_closed_cover hF_closed hF_cov fun p ↦ ?_
  have hsub : affineGridPiece p.1.1 p.1.2 ⊆ U := fun y hy ↦
    mem_affineGridUnion_iff.mpr ⟨p.1.1, p.2, p.1.2, hy⟩
  exact ((Set.subtypePreimageHomeomorph hsub).hasCoveringDimLE (d₀ * c)).mpr
    (hasCoveringDimLE_affineGridPiece p.2 p.1.2)

end AffineGrid

section SmallBoundaryRealization

/-- Orbit-wise partition-of-unity realization bound: for a continuous self-map `T : X → X` of a
compact Hausdorff space with the small boundary property, a nonempty finite open cover `β` of `X`,
and `0 < ε`, every sufficiently large horizon `M` satisfies
`(Topology.coverMinOrder (dynCoverJoin T β M) : ℝ) < ε * (β.card : ℝ) * (M : ℝ)`. -/
theorem sbp_level_coverMinOrder_lt {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {T : X → X} (hT : Continuous T) (hSBP : HasSmallBoundaryProperty T)
    {β : Finset (Set X)} (hβ_open : ∀ U ∈ β, IsOpen U) (hβ_cov : (⋃ U ∈ β, U) = Set.univ)
    (hβ_ne : β.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ M ≥ N₀,
      (Topology.coverMinOrder (dynCoverJoin T β M) : ℝ) < ε * (β.card : ℝ) * (M : ℝ) := by
  classical
  let c : ℕ := β.card
  let e := β.equivFin
  let U : Fin c → Set X := fun l ↦ (e.symm l).1
  have hc_pos : 0 < c := Finset.card_pos.mpr hβ_ne
  have hU_open : ∀ l, IsOpen (U l) := fun l ↦ hβ_open _ (e.symm l).2
  have hU_cov : (⋃ l, U l) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hβ_cov ▸ Set.mem_univ x)
    exact Set.mem_iUnion.mpr ⟨e ⟨A, hA⟩, by simpa [U] using hxA⟩
  obtain ⟨φ, N₀, hN₀_pos, hφ_cont, hφ_icc, hφ_sum, hφ_supp, hφ_bound⟩ :=
    hSBP.exists_partitionOfUnity_iterate_bound hT hU_open hU_cov hε
  refine ⟨N₀, hN₀_pos, fun M hM ↦ ?_⟩
  have hM_pos : 0 < M := hN₀_pos.trans_le hM
  have hM_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hεM_pos : 0 < ε * (M : ℝ) := mul_pos hε hM_r
  let d₀ : ℕ := Nat.ceil (ε * (M : ℝ)) - 1
  have hceil_pos : 0 < Nat.ceil (ε * (M : ℝ)) := Nat.ceil_pos.mpr hεM_pos
  have hd₀_lt : (d₀ : ℝ) < ε * (M : ℝ) := by
    have hsub : (d₀ : ℝ) = (Nat.ceil (ε * (M : ℝ)) : ℝ) - 1 := by
      dsimp [d₀]
      rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one hεM_pos.le]
  let E : Set X := ⋃ l : Fin c, (φ l) ⁻¹' Set.Ioo (0 : ℝ) 1
  let f₀ : X → (Fin M × Fin c → ℝ) := fun x p ↦ φ p.2 (T^[p.1.1] x)
  have hf₀_cont : Continuous f₀ :=
    continuous_pi fun p ↦ (hφ_cont p.2).comp (hT.iterate p.1.1)
  have hf₀_mem : ∀ x : X, f₀ x ∈ affineGridUnion M c d₀ := by
    intro x
    let I : Finset (Fin M) := Finset.univ.filter fun j : Fin M ↦ T^[j.1] x ∈ E
    have hcard_eq : (I.card : ℝ) = orbitCapSum T E M x := by
      rw [orbitCapSum_eq_sum_ite, ← Fin.sum_univ_eq_sum_range (fun i ↦
        if T^[i] x ∈ E then (1 : ℝ) else 0) M]
      simp [I, Finset.sum_boole]
    have hcard_lt : (I.card : ℝ) < ε * (M : ℝ) := by
      rw [hcard_eq]
      exact (div_lt_iff₀ hM_r).mp (hφ_bound M hM x)
    have hI_le : I.card ≤ d₀ := Nat.le_pred_of_lt (Nat.lt_ceil.mpr hcard_lt)
    let ξ : Fin M × Fin c → Bool := fun p ↦ decide (f₀ x p = 1)
    refine mem_affineGridUnion_iff.mpr ⟨I, hI_le, ξ, mem_affineGridPiece_iff.mpr fun j hj l ↦ ?_⟩
    have hjE : T^[j.1] x ∉ E := by
      simpa [I] using hj
    have hnot_ioo : φ l (T^[j.1] x) ∉ Set.Ioo (0 : ℝ) 1 :=
      fun hmem ↦ hjE (Set.mem_iUnion.mpr ⟨l, hmem⟩)
    have hicc := hφ_icc l (T^[j.1] x)
    rcases eq_or_lt_of_le hicc.1 with h0 | hpos
    · have h0' : f₀ x (j, l) = 0 := h0.symm
      simp [ξ, h0']
    · have h1 : f₀ x (j, l) = 1 := by
        by_contra hne
        exact hnot_ioo ⟨hpos, lt_of_le_of_ne hicc.2 hne⟩
      simp [ξ, h1]
  let f : X → affineGridUnion M c d₀ := Set.codRestrict f₀ (affineGridUnion M c d₀) hf₀_mem
  have hf_cont : Continuous f := hf₀_cont.subtype_mk _
  have hf_compat : Topology.IsCoverCompatible f (dynCoverJoin T β M) := by
    refine Topology.IsCoverCompatible.of_fiber_preimage hf_cont
      (fun _ hW ↦ isOpen_mem_dynCoverJoin hT hβ_open hW) ?_
    rintro y ⟨x₀, rfl⟩
    have hsum_pos : ∀ j : Fin M, ∃ l : Fin c, 0 < (f x₀).1 (j, l) := fun j ↦ by
      by_contra hnot
      push Not at hnot
      have hle : ∑ l : Fin c, φ l (T^[j.1] x₀) ≤ 0 :=
        Finset.sum_nonpos fun l _ ↦ hnot l
      linarith [hφ_sum (T^[j.1] x₀)]
    choose l_choice hl_pos using hsum_pos
    refine ⟨⋂ j : Fin M, (T^[j.1]) ⁻¹' U (l_choice j),
      mem_dynCoverJoin_iff.mpr ⟨fun j ↦ U (l_choice j), fun j ↦ (e.symm (l_choice j)).2, rfl⟩,
      fun x hx ↦ ?_⟩
    have hx_eq : f x = f x₀ := hx
    simp only [Set.mem_iInter, Set.mem_preimage]
    intro j
    have hpos : 0 < φ (l_choice j) (T^[j.1] x) := by
      have hval : (f x).1 (j, l_choice j) = (f x₀).1 (j, l_choice j) :=
        congr_fun (congr_arg Subtype.val hx_eq) (j, l_choice j)
      change 0 < (f x).1 (j, l_choice j)
      rw [hval]
      exact hl_pos j
    exact hφ_supp (l_choice j) (subset_tsupport _ hpos.ne')
  have hord_le : Topology.coverMinOrder (dynCoverJoin T β M) ≤ d₀ * c :=
    Topology.coverMinOrder_le_of_isCoverCompatible (hasCoveringDimLE_affineGridUnion M c d₀)
      hf_compat
  have hc_r : (0 : ℝ) < c := Nat.cast_pos.mpr hc_pos
  calc (Topology.coverMinOrder (dynCoverJoin T β M) : ℝ)
      ≤ ((d₀ * c : ℕ) : ℝ) := Nat.cast_le.mpr hord_le
    _ = (d₀ : ℝ) * (c : ℝ) := by push_cast; rfl
    _ < (ε * (M : ℝ)) * (c : ℝ) := mul_lt_mul_of_pos_right hd₀_lt hc_r
    _ = ε * (β.card : ℝ) * (M : ℝ) := by dsimp [c]; ring

end SmallBoundaryRealization

section ZeroWeightedMeanDimension

/-- If the base dynamical system `(X 0, T 0)` of a compact factor tower has the small boundary
property, and the weights satisfy `0 < a 0` and `0 ≤ a i.succ`, then the weighted topological mean
dimension vanishes: `weightedMeanDim T π a = 0`. -/
theorem weightedMeanDim_eq_zero_of_hasSmallBoundaryProperty
    {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [T2Space (X 0)]
    {T : ∀ i : Fin (m + 1), X i → X i} (hT₀ : Continuous (T 0))
    {π : ∀ i : Fin m, X i.castSucc → X i.succ} (hπ : ∀ i, Continuous (π i))
    {a : Fin (m + 1) → ℝ} (ha₀ : 0 < a 0) (ha : ∀ i : Fin m, 0 ≤ a i.succ)
    (hSBP : HasSmallBoundaryProperty (T 0)) :
    weightedMeanDim T π a = 0 := by
  classical
  rcases isEmpty_or_nonempty (X 0) with _ | hNe
  · exact weightedMeanDim_eq_zero_of_hasFiniteCoveringDim T π a
      (hasCoveringDimLE_zero_of_subsingleton (X 0)).hasFiniteCoveringDim
  · rw [weightedMeanDim_def]
    refine le_antisymm (iSup₂_le fun α hαo ↦ iSup_le fun hαc ↦ ?_) bot_le
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    rw [zero_add]
    have hδ_pos : (0 : ℝ) < (δ : ℝ) := hδ
    let β : Fin (m + 1) → Finset (Set (X 0)) := fun i ↦
      Topology.finsetCoverPreimage (towerProj π i) (α i)
    have hβo : ∀ i, ∀ V ∈ β i, IsOpen V := fun i _ hV ↦
      Topology.isOpen_mem_finsetCoverPreimage (continuous_towerProj hπ i) (hαo i) hV
    have hβc : ∀ i, (⋃ V ∈ β i, V) = Set.univ := fun i ↦
      Topology.iUnion_finsetCoverPreimage_eq_univ (hαc i)
    have hβne : ∀ i, (β i).Nonempty := fun i ↦ by
      obtain ⟨x₀⟩ := hNe
      obtain ⟨V, hV, _⟩ := Set.mem_iUnion₂.mp (hβc i ▸ Set.mem_univ x₀)
      exact ⟨V, hV⟩
    let C : ℝ := ∑ i : Fin (m + 1), ((β i).card : ℝ) * weightPrefixSum a i
    have hC_pos : 0 < C := Finset.sum_pos
      (fun i _ ↦ mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr (hβne i)))
        (weightPrefixSum_pos ha₀ ha i))
      Finset.univ_nonempty
    let ε : ℝ := (δ : ℝ) / (2 * C)
    have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
    have hex_N : ∀ i : Fin (m + 1), ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ M ≥ N₀,
        (Topology.coverMinOrder (dynCoverJoin (T 0) (β i) M) : ℝ) <
          ε * ((β i).card : ℝ) * (M : ℝ) := fun i ↦
      sbp_level_coverMinOrder_lt hT₀ hSBP (hβo i) (hβc i) (hβne i) hε_pos
    choose N₀ _ hN₀_bound using hex_N
    have hex_M : ∀ i : Fin (m + 1), ∃ M₀ : ℕ, (N₀ i : ℝ) / weightPrefixSum a i ≤ (M₀ : ℝ) :=
      fun i ↦ exists_nat_ge _
    choose M₀ hM₀ using hex_M
    let N_hor : ℕ := Finset.univ.sup M₀
    let B : ℝ := ε * ∑ i : Fin (m + 1), ((β i).card : ℝ)
    obtain ⟨N_tail, hN_tail⟩ := exists_nat_ge (B / ((δ : ℝ) / 2))
    let N_start : ℕ := max (max N_hor N_tail) 1
    have h_ev : ∀ᶠ N : ℕ in Filter.atTop,
        ENNReal.ofReal ((Topology.coverMinOrder (weightedDynCover T π a α N) : ℝ) / N) ≤
          (δ : ℝ≥0∞) := by
      refine Filter.eventually_atTop.mpr ⟨N_start, fun N hN ↦ ?_⟩
      have hN_pos : 0 < N := lt_of_lt_of_le Nat.one_pos ((le_max_right _ _).trans hN)
      have hN_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      have hN_hor : ∀ i : Fin (m + 1), N₀ i ≤ weightedHorizon a i N := fun i ↦ by
        have hMi : M₀ i ≤ N := (Finset.le_sup (Finset.mem_univ i)).trans
          ((le_max_left _ _).trans ((le_max_left _ _).trans hN))
        have hw_pos : 0 < weightPrefixSum a i := weightPrefixSum_pos ha₀ ha i
        have hle_r : (N₀ i : ℝ) ≤ weightPrefixSum a i * (N : ℝ) :=
          ((div_le_iff₀ hw_pos).mp ((hM₀ i).trans (Nat.cast_le.mpr hMi))).trans_eq (mul_comm _ _)
        have hle_ceil : (N₀ i : ℝ) ≤ (weightedHorizon a i N : ℝ) := by
          rw [weightedHorizon_def]
          exact hle_r.trans (Nat.le_ceil _)
        exact Nat.cast_le.mp hle_ceil
      have hsum_order :
          Topology.coverMinOrder (weightedDynCover T π a α N) ≤
            ∑ i : Fin (m + 1),
              Topology.coverMinOrder (dynCoverJoin (T 0) (β i) (weightedHorizon a i N)) := by
        rw [weightedDynCover_def]
        exact Topology.coverMinOrder_finsetCoverInterFin_le
          (fun i _ hW ↦ isOpen_mem_dynCoverJoin hT₀ (hβo i) hW)
          (fun i ↦ iUnion_dynCoverJoin_eq_univ (T 0) (hβc i) _)
      have hhor_le : ∀ i : Fin (m + 1),
          (weightedHorizon a i N : ℝ) ≤ weightPrefixSum a i * (N : ℝ) + 1 := fun i ↦ by
        rw [weightedHorizon_def]
        have hnn : 0 ≤ weightPrefixSum a i * (N : ℝ) :=
          mul_nonneg (weightPrefixSum_pos ha₀ ha i).le hN_r.le
        exact (Nat.ceil_lt_add_one hnn).le
      have h_real : (Topology.coverMinOrder (weightedDynCover T π a α N) : ℝ) ≤
          ((δ : ℝ) / 2) * (N : ℝ) + B := by
        calc (Topology.coverMinOrder (weightedDynCover T π a α N) : ℝ)
            ≤ ∑ i : Fin (m + 1),
                (Topology.coverMinOrder
                  (dynCoverJoin (T 0) (β i) (weightedHorizon a i N)) : ℝ) := by
              exact_mod_cast hsum_order
          _ ≤ ∑ i : Fin (m + 1),
                ε * ((β i).card : ℝ) * (weightedHorizon a i N : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ (hN₀_bound i (weightedHorizon a i N) (hN_hor i)).le
          _ ≤ ∑ i : Fin (m + 1),
                ε * ((β i).card : ℝ) * (weightPrefixSum a i * (N : ℝ) + 1) :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left (hhor_le i) (mul_nonneg hε_pos.le (Nat.cast_nonneg _))
          _ = ε * C * (N : ℝ) + B := by
              dsimp [C, B]
              rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
          _ = ((δ : ℝ) / 2) * (N : ℝ) + B := by
              dsimp [ε]
              have hC_ne : C ≠ 0 := hC_pos.ne'
              field_simp [hC_ne]
      have h_tail : B / (N : ℝ) ≤ (δ : ℝ) / 2 := by
        have hNt : N_tail ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
        have h1 : B / ((δ : ℝ) / 2) ≤ (N : ℝ) := hN_tail.trans (Nat.cast_le.mpr hNt)
        exact (div_le_comm₀ hN_r (half_pos hδ_pos)).mpr h1
      have h_div :
          (Topology.coverMinOrder (weightedDynCover T π a α N) : ℝ) / (N : ℝ) ≤ (δ : ℝ) := by
        calc (Topology.coverMinOrder (weightedDynCover T π a α N) : ℝ) / (N : ℝ)
            ≤ (((δ : ℝ) / 2) * (N : ℝ) + B) / (N : ℝ) :=
              div_le_div_of_nonneg_right h_real hN_r.le
          _ = (δ : ℝ) / 2 + B / (N : ℝ) := by
              rw [add_div, mul_div_cancel_right₀ _ hN_r.ne']
          _ ≤ (δ : ℝ) / 2 + (δ : ℝ) / 2 := add_le_add_right h_tail _
          _ = (δ : ℝ) := add_halves _
      simpa [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal h_div
    rw [weightedCoverMeanDim_def]
    exact Filter.limsup_le_of_le (by isBoundedDefault) h_ev

/-- Classical Lindenstrauss--Weiss theorem: if a continuous self-map `T : X → X` of a compact
Hausdorff space has the small boundary property, then its topological mean dimension is `0`. -/
theorem topMeanDim_eq_zero_of_hasSmallBoundaryProperty {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {T : X → X} (hT : Continuous T)
    (hSBP : HasSmallBoundaryProperty T) :
    topMeanDim T = 0 := by
  let X' : Fin 1 → Type _ := fun _ ↦ X
  let T' : ∀ i : Fin 1, X' i → X' i := fun _ ↦ T
  let π' : ∀ i : Fin 0, X' i.castSucc → X' i.succ := fun i ↦ i.elim0
  let a : Fin 1 → ℝ := ![1]
  have hπ' : ∀ i : Fin 0, Continuous (π' i) := fun i ↦ i.elim0
  have ha₀_eq : a 0 = 1 := rfl
  have ha₀_pos : 0 < a 0 := zero_lt_one
  have ha_nonneg : ∀ i : Fin 0, 0 ≤ a i.succ := fun i ↦ i.elim0
  have ha_zero : ∀ i : Fin 0, a i.succ = 0 := fun i ↦ i.elim0
  rw [← weightedMeanDim_eq_topMeanDim_of_weight_first T' hπ' ha₀_eq ha_zero]
  exact weightedMeanDim_eq_zero_of_hasSmallBoundaryProperty hT hπ' ha₀_pos ha_nonneg hSBP

end ZeroWeightedMeanDimension

section IntendedDomainWitness

private lemma uncountable_int_to_bool : Uncountable (ℤ → Bool) := by
  rw [uncountable_iff_not_countable]
  intro hcnt
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℤ → Bool)
  let x : ℤ → Bool := fun m ↦ match m with
    | Int.ofNat k => !(f k (k : ℤ))
    | Int.negSucc _ => false
  obtain ⟨k, hk⟩ := hf x
  have hval := congrFun hk (k : ℤ)
  change f k (k : ℤ) = !(f k (k : ℤ)) at hval
  cases h : f k (k : ℤ) <;> simp [h] at hval

private lemma zeroDimensionalSpace_pi_discrete (A : Type*) [TopologicalSpace A]
    [DiscreteTopology A] : ZeroDimensionalSpace (ℤ → A) := by
  rw [zeroDimensionalSpace_iff_forall_isOpen]; intro x U hUo hxU
  rw [isOpen_pi_iff] at hUo; obtain ⟨I, u, hu, hsub⟩ := hUo x hxU
  let V : Set (ℤ → A) := ⋂ i ∈ I, (fun y : ℤ → A ↦ y i) ⁻¹' {x i}
  have hV_clopen : IsClopen V := I.finite_toSet.isClopen_biInter fun i _ ↦
    (isClopen_discrete ({x i} : Set A)).preimage (continuous_apply i)
  refine ⟨V, hV_clopen, by simp [V], fun y hy ↦ hsub fun i hi ↦ ?_⟩
  exact (by simpa [V] using Set.mem_iInter₂.mp hy i hi : y i = x i) ▸ (hu i hi).2

/-- Joint intended-domain witness for the small-boundary-property vanishing theorem: constructs an
uncountable, zero-dimensional compact Hausdorff metric Cantor shift tower `ℤ → Bool × Bool` over
`ℤ → Bool` with a surjective non-injective factor projection, verifying compactness, Hausdorffness,
metric compatibility, continuity, semiconjugacy, positive weights, `HasCoveringDimLE (X 0) 0`,
`HasSmallBoundaryProperty (T 0)`, and `weightedMeanDim T π a = 0` directly via
`weightedMeanDim_eq_zero_of_hasSmallBoundaryProperty`. -/
theorem exists_thm3_intended_domain_witness :
    ∃ (m : ℕ) (X : Fin (m + 1) → Type) (instTop : ∀ i, TopologicalSpace (X i))
      (d : ∀ i, MetricSpace (X i)) (T : ∀ i, X i → X i)
      (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ),
      1 ≤ m ∧ (∀ i, @CompactSpace (X i) (instTop i)) ∧ @T2Space (X 0) (instTop 0) ∧
      (∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace) ∧
      (∀ i, @Continuous _ _ (instTop i) (instTop i) (T i)) ∧
      (∀ i, @Continuous _ _ (instTop i.castSucc) (instTop i.succ) (π i)) ∧
      (∀ i, Function.Semiconj (π i) (T i.castSucc) (T i.succ)) ∧
      0 < a 0 ∧ (∀ i : Fin m, 0 ≤ a i.succ) ∧
      Uncountable (X 0) ∧ Uncountable (X (1 : Fin (m + 1))) ∧
      (∃ j : Fin m, Function.Surjective (π j) ∧ ¬ Function.Injective (π j)) ∧
      @HasCoveringDimLE (X 0) (instTop 0) 0 ∧
      @HasSmallBoundaryProperty (X 0) (instTop 0) (T 0) ∧
      @weightedMeanDim m X instTop T π a = 0 := by
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  let X : Fin 2 → Type | ⟨0, _⟩ => ℤ → Bool × Bool | ⟨1, _⟩ => ℤ → Bool
  let instTop : ∀ i : Fin 2, TopologicalSpace (X i)
    | ⟨0, _⟩ => Pi.topologicalSpace | ⟨1, _⟩ => Pi.topologicalSpace
  let d : ∀ i : Fin 2, MetricSpace (X i)
    | ⟨0, _⟩ => shiftWeightedMetricSpace (Bool × Bool) | ⟨1, _⟩ => shiftWeightedMetricSpace Bool
  let T : ∀ i : Fin 2, X i → X i
    | ⟨0, _⟩ => twoSidedShift (Bool × Bool) | ⟨1, _⟩ => twoSidedShift Bool
  let π : ∀ i : Fin 1, X i.castSucc → X i.succ | ⟨0, _⟩ => fun x m ↦ (x m).1
  let a : Fin 2 → ℝ := ![1, 1]
  have hcomp : ∀ i : Fin 2, @CompactSpace (X i) (instTop i) := fun i ↦ by
    rcases i with ⟨_ | _ | _, hi⟩
    · exact @Pi.compactSpace _ _ (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    · exact @Pi.compactSpace _ _ (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    · omega
  have ht2 : @T2Space (X 0) (instTop 0) :=
    @Pi.t2Space _ _ (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
  have hd : ∀ i : Fin 2,
      instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := fun i ↦ by
    rcases i with ⟨_ | _ | _, hi⟩ <;> first | rfl | omega
  have hT : ∀ i : Fin 2, @Continuous _ _ (instTop i) (instTop i) (T i) := fun i ↦ by
    rcases i with ⟨_ | _ | _, hi⟩
    · exact (twoSidedShift (Bool × Bool)).continuous
    · exact (twoSidedShift Bool).continuous
    · omega
  have hπ : ∀ i : Fin 1, @Continuous _ _ (instTop i.castSucc) (instTop i.succ) (π i) :=
    fun i ↦ by
      obtain rfl := Fin.eq_zero i
      exact continuous_pi fun m ↦ continuous_fst.comp (continuous_apply m)
  have hsem : ∀ i : Fin 1, Function.Semiconj (π i) (T i.castSucc) (T i.succ) := fun i x ↦ by
    obtain rfl := Fin.eq_zero i; funext m; rfl
  have hunc1 : Uncountable (X 1) := uncountable_int_to_bool
  have hsurj : Function.Surjective (π 0) := fun y ↦ ⟨fun m ↦ (y m, false), rfl⟩
  have hunc0 : Uncountable (X 0) := by
    rw [uncountable_iff_not_countable]
    intro hcnt; have : Countable (X (Fin.castSucc 0)) := hcnt
    exact hunc1.not_countable hsurj.countable
  have hninj : ¬ Function.Injective (π 0) := fun hinj ↦ by
    have heq := hinj (show π 0 (fun _ ↦ (true, false)) = π 0 (fun _ ↦ (true, true)) from rfl)
    have h0 := congrArg (fun x : X 0 ↦ (x 0).2) heq; simp at h0
  have hzdim : @ZeroDimensionalSpace (X 0) (instTop 0) :=
    zeroDimensionalSpace_pi_discrete (Bool × Bool)
  have hdim0 : @HasCoveringDimLE (X 0) (instTop 0) 0 := by
    let _ : TopologicalSpace (X 0) := instTop 0; have : CompactSpace (X 0) := hcomp 0
    exact hasCoveringDimLE_zero_of_lindelofSpace_zeroDimensionalSpace (X 0)
  have hsbp : @HasSmallBoundaryProperty (X 0) (instTop 0) (T 0) := by
    let _ : TopologicalSpace (X 0) := instTop 0
    exact HasSmallBoundaryProperty.of_zeroDimensionalSpace (T 0)
  have ha₀ : 0 < a 0 := by norm_num [a]
  have ha_succ : ∀ i : Fin 1, 0 ≤ a i.succ := fun i ↦ by obtain rfl := Fin.eq_zero i; norm_num [a]
  have hwmd0 : @weightedMeanDim 1 X instTop T π a = 0 :=
    @weightedMeanDim_eq_zero_of_hasSmallBoundaryProperty 1 X instTop hcomp ht2 T (hT 0) π hπ a
      ha₀ ha_succ hsbp
  exact ⟨1, X, instTop, d, T, π, a, le_rfl, hcomp, ht2, hd, hT, hπ, hsem, ha₀, ha_succ,
    hunc0, hunc1, ⟨0, hsurj, hninj⟩, hdim0, hsbp, hwmd0⟩

end IntendedDomainWitness

end Papers.arxiv_2109_11786
