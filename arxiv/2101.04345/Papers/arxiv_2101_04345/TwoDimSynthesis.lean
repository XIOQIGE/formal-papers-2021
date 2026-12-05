module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deyuan Meng, Yuxin Wu, "From Control to
   Mathematics-Part I: Controllability-Based Design for Iterative Methods in Solving Linear
   Equations", arXiv:2101.04345 (v1), https://arxiv.org/abs/2101.04345, DOI:
   https://doi.org/10.1109/TAC.2021.3115455. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04345.Synthesis
public import Papers.arxiv_2101_04345.TwoDimLifting

import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.LinearAlgebra.Matrix.MulVec
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Trackability-Based 2-D ILC Analysis and Synthesis (`arXiv:2101.04345v1`)

This module formalizes Section VIII-B of Deyuan Meng and Yuxin Wu, *"From Control to
Mathematics--Part I: Controllability-Based Design for Iterative Methods in Solving Linear
Equations"* (`arXiv:2101.04345v1`, `tilc_s.tex`), under standard
Lean axioms (Example 2 is formalized in `Papers/arxiv_2101_04345/TwoDimExample.lean`):

1. **Full-rank equivalences, trackability subspaces, and realizability subspaces for 2-D systems**:
   `rank_liftedToeplitz_eq_mul_n_o_iff`, `rank_liftedToeplitz_eq_mul_n_i_iff`,
   `trackabilitySubspace2D`, `realizabilitySubspace2D`, dimension bounds, full-space criterion,
   and realizability dichotomy.
2. **Error-system controllability and decomposition for lifted 2-D ILC**:
   `controllabilitySubspace_liftedToeplitz_eq_trackabilitySubspace`,
   `isCompletelyControllable_liftedToeplitz_iff`, `isKStabilizable_liftedToeplitz_iff`,
   `isIncompletelyControllable_liftedToeplitz`, and
   `controllability_decomposition_liftedToeplitz`.
3. **Block P-type 2-D ILC updating law and convergence synthesis**:
   `twoDimTrackingError`, `twoDimILCInput`, `assembleBlockGain`, `disassembleBlockGain`,
   `liftInputSeq_twoDimILCInput`, `tracksOverHorizon_iff_tendsto_ilcOutput`,
   `tracksOverHorizon_twoDimILCInput_of_hasReducedGainCondition`,
   `exists_blockGain_tracksOverHorizon_iff_isTrackable2D`, and
   `not_tracksOverHorizon_of_not_isTrackable2D`.

## Main declarations

- `rank_liftedToeplitz_eq_mul_n_o_iff`, `rank_liftedToeplitz_eq_mul_n_i_iff`,
  `markovParam_zero_ne_zero`, `liftedToeplitz_ne_zero`.
- `trackabilitySubspace2D`, `realizabilitySubspace2D`,
  `trackabilitySubspace_liftedToeplitz_eq_range`,
  `mul_rank_markovParam_zero_le_finrank_trackabilitySubspace`,
  `finrank_trackabilitySubspace_le_mul_min`,
  `trackabilitySubspace_liftedToeplitz_eq_top_iff`,
  `isTrackable2D_iff_mem_trackabilitySubspace` (``).
- `realizabilitySubspace_liftedToeplitz_eq_range_or_bot`,
  `realizabilitySubspace_liftedToeplitz_eq_range_iff`,
  `realizabilitySubspace_liftedToeplitz_eq_bot_iff`,
  `isRealizable2D_iff_isTrackable2D_and_rank_eq` (``).
- `controllabilitySubspace_liftedToeplitz_eq_trackabilitySubspace`,
  `isCompletelyControllable_liftedToeplitz_iff`,
  `isKStabilizable_liftedToeplitz_iff`,
  `isIncompletelyControllable_liftedToeplitz`,
  `controllability_decomposition_liftedToeplitz` (``).
- `twoDimTrackingError`, `twoDimILCInput`, `assembleBlockGain`, `disassembleBlockGain`,
  `liftInputSeq_twoDimILCInput`, `tracksOverHorizon_iff_tendsto_ilcOutput`,
  `tracksOverHorizon_twoDimILCInput_of_hasReducedGainCondition`,
  `exists_blockGain_tracksOverHorizon_iff_isTrackable2D`,
  `not_tracksOverHorizon_of_not_isTrackable2D` (`\eqref{eq51}`, ``).

## Source correspondence

- `tilc_s.tex` (`arXiv:2101.04345v1`):
  - Section VIII-A/B (``, lines 1404–1518, ``, ``,
    ``): block-Toeplitz full-rank equivalences, 2-D trackability/realizability
    subspaces, and error-system controllability/decomposition.
  - Section VIII-B (``, lines 1519–1536, `\eqref{eq51}`, ``):
    block 2-D ILC updating law and necessary/sufficient horizon tracking theorem.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_04345

open Filter Matrix
open scoped Topology

/-! ### Block-Toeplitz full-rank equivalences, trackability, and realizability subspaces -/

section SubspacesAndRank

variable {n_s n_i n_o : ℕ}

/-- Full row rank equivalence for `liftedToeplitz`: for `N > 0`, `liftedToeplitz sys r N` has
rank `N * n_o` if and only if the leading Markov parameter `markovParam sys r 0` has rank `n_o`. -/
theorem rank_liftedToeplitz_eq_mul_n_o_iff {sys : TwoDimSystem n_s n_i n_o} {r N : ℕ}
    (hN : 0 < N) :
    (liftedToeplitz sys r N).rank = N * n_o ↔ (markovParam sys r 0).rank = n_o := by
  rcases le_total n_o n_i with hle | hle
  · have hmin : min n_o n_i = n_o := min_eq_left hle
    simpa only [hmin] using rank_liftedToeplitz_eq_iff sys hN
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · simpa using rank_liftedToeplitz_eq_iff sys hN
    · have hL : (liftedToeplitz sys r N).rank ≠ N * n_o := by
        have h1 := rank_liftedToeplitz_le_mul_min sys r N
        rw [min_eq_right hlt.le] at h1
        have hltN : N * n_i < N * n_o := Nat.mul_lt_mul_of_pos_left hlt hN
        omega
      have hR : (markovParam sys r 0).rank ≠ n_o := by
        have h2 : (markovParam sys r 0).rank ≤ n_i := by
          simpa using rank_le_card_width (markovParam sys r 0)
        omega
      exact iff_of_false hL hR

/-- Full column rank equivalence for `liftedToeplitz`: for `N > 0`, `liftedToeplitz sys r N` has
rank `N * n_i` if and only if the leading Markov parameter `markovParam sys r 0` has rank `n_i`. -/
theorem rank_liftedToeplitz_eq_mul_n_i_iff {sys : TwoDimSystem n_s n_i n_o} {r N : ℕ}
    (hN : 0 < N) :
    (liftedToeplitz sys r N).rank = N * n_i ↔ (markovParam sys r 0).rank = n_i := by
  rcases le_total n_i n_o with hle | hle
  · have hmin : min n_o n_i = n_i := min_eq_right hle
    simpa only [hmin] using rank_liftedToeplitz_eq_iff sys hN
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · simpa using rank_liftedToeplitz_eq_iff sys hN
    · have hL : (liftedToeplitz sys r N).rank ≠ N * n_i := by
        have h1 := rank_liftedToeplitz_le_mul_min sys r N
        rw [min_eq_left hlt.le] at h1
        have hltN : N * n_o < N * n_i := Nat.mul_lt_mul_of_pos_left hlt hN
        omega
      have hR : (markovParam sys r 0).rank ≠ n_i := by
        have h2 : (markovParam sys r 0).rank ≤ n_o := by
          simpa using rank_le_card_height (markovParam sys r 0)
        omega
      exact iff_of_false hL hR

/-- Under uniform relative degree `r` and `0 < n_o`, the leading Markov parameter `G_0` is
nonzero. -/
theorem markovParam_zero_ne_zero {sys : TwoDimSystem n_s n_i n_o} {r : ℕ}
    (hr : HasUniformRelativeDegree sys r) (hno : 0 < n_o) :
    markovParam sys r 0 ≠ 0 := by
  rw [hasUniformRelativeDegree_iff] at hr
  intro h0
  have hi := hr.2.2 ⟨0, hno⟩
  rw [← markovParam_zero, h0] at hi
  exact hi rfl

/-- Under uniform relative degree `r`, `0 < N`, and `0 < n_o`, `liftedToeplitz sys r N` is
nonzero. -/
theorem liftedToeplitz_ne_zero {sys : TwoDimSystem n_s n_i n_o} {r N : ℕ}
    (hr : HasUniformRelativeDegree sys r) (hN : 0 < N) (hno : 0 < n_o) :
    liftedToeplitz sys r N ≠ 0 := by
  intro h0
  apply markovParam_zero_ne_zero hr hno
  ext a b
  have h1 := congr_fun (congr_fun h0 (finProdFinEquiv (⟨0, hN⟩, a)))
    (finProdFinEquiv (⟨0, hN⟩, b))
  simpa only [liftedToeplitz_apply, Equiv.symm_apply_apply, le_refl, ↓reduceIte,
    Nat.sub_self, Matrix.zero_apply] using h1

private lemma rank_pos_of_ne_zero {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℝ} (hM : M ≠ 0) :
    0 < M.rank := by
  refine Nat.pos_of_ne_zero fun hr ↦ hM ?_
  have hbot : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr
  ext i j
  have hj : M *ᵥ Pi.single j 1 ∈ LinearMap.range M.mulVecLin := ⟨Pi.single j 1, rfl⟩
  rw [hbot, Submodule.mem_bot] at hj
  simpa [mulVec, dotProduct, Pi.single_apply] using congr_fun hj i

/-- Under uniform relative degree `r` and `0 < n_o`, `markovParam sys r 0` has positive rank. -/
theorem rank_markovParam_zero_pos {sys : TwoDimSystem n_s n_i n_o} {r : ℕ}
    (hr : HasUniformRelativeDegree sys r) (hno : 0 < n_o) :
    0 < (markovParam sys r 0).rank :=
  rank_pos_of_ne_zero (markovParam_zero_ne_zero hr hno)

/-- Under uniform relative degree `r`, `0 < N`, and `0 < n_o`, `liftedToeplitz sys r N` has
positive rank. -/
theorem rank_liftedToeplitz_pos {sys : TwoDimSystem n_s n_i n_o} {r N : ℕ}
    (hr : HasUniformRelativeDegree sys r) (hN : 0 < N) (hno : 0 < n_o) :
    0 < (liftedToeplitz sys r N).rank :=
  rank_pos_of_ne_zero (liftedToeplitz_ne_zero hr hN hno)

/-- The trackability subspace of `liftedToeplitz sys r N` equals its column space. -/
theorem trackabilitySubspace_liftedToeplitz_eq_range (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ) :
    trackabilitySubspace (liftedToeplitz sys r N) =
      LinearMap.range (liftedToeplitz sys r N).mulVecLin :=
  trackabilitySubspace_eq_range (liftedToeplitz sys r N)

/-- Lower dimension bound `N * rank(G_0) ≤ finrank(trackabilitySubspace G)` for the lifted 2-D
system. -/
theorem mul_rank_markovParam_zero_le_finrank_trackabilitySubspace
    (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ) :
    N * (markovParam sys r 0).rank ≤
      Module.finrank ℝ (trackabilitySubspace (liftedToeplitz sys r N)) := by
  rw [trackabilitySubspace_eq_range, ← Matrix.rank]
  exact mul_rank_markovParam_zero_le_rank_liftedToeplitz sys r N

/-- Upper dimension bound `finrank(trackabilitySubspace G) ≤ N * min n_o n_i` for the lifted 2-D
system. -/
theorem finrank_trackabilitySubspace_le_mul_min (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ) :
    Module.finrank ℝ (trackabilitySubspace (liftedToeplitz sys r N)) ≤ N * min n_o n_i := by
  rw [trackabilitySubspace_eq_range, ← Matrix.rank]
  exact rank_liftedToeplitz_le_mul_min sys r N

/-- For `0 < N`, `trackabilitySubspace (liftedToeplitz sys r N) = ⊤` if and only if
`markovParam sys r 0` has full row rank `n_o`. -/
theorem trackabilitySubspace_liftedToeplitz_eq_top_iff {sys : TwoDimSystem n_s n_i n_o} {r N : ℕ}
    (hN : 0 < N) :
    trackabilitySubspace (liftedToeplitz sys r N) = ⊤ ↔ (markovParam sys r 0).rank = n_o := by
  rw [trackabilitySubspace_eq_top_iff, rank_liftedToeplitz_eq_mul_n_o_iff hN]

/-- Under uniform relative degree `r`, `IsTrackable2D sys r N y_d` holds if and only if
`liftOutputRef r N y_d ∈ trackabilitySubspace (liftedToeplitz sys r N)`. -/
theorem isTrackable2D_iff_mem_trackabilitySubspace {sys : TwoDimSystem n_s n_i n_o} {r : ℕ}
    (hr : HasUniformRelativeDegree sys r) (N : ℕ) (y_d : ℕ → Fin n_o → ℝ) :
    IsTrackable2D sys r N y_d ↔
      liftOutputRef r N y_d ∈ trackabilitySubspace (liftedToeplitz sys r N) := by
  rw [mem_trackabilitySubspace_iff, isTrackable_iff,
    isTrackable2D_iff_exists_mulVec_liftedToeplitz hr]

/-- Under uniform relative degree `r`, `IsTrackable2D sys r N y_d` holds if and only if
`liftOutputRef r N y_d ∈ LinearMap.range (liftedToeplitz sys r N).mulVecLin`. -/
theorem isTrackable2D_iff_mem_range_liftedToeplitz {sys : TwoDimSystem n_s n_i n_o} {r : ℕ}
    (hr : HasUniformRelativeDegree sys r) (N : ℕ) (y_d : ℕ → Fin n_o → ℝ) :
    IsTrackable2D sys r N y_d ↔
      liftOutputRef r N y_d ∈ LinearMap.range (liftedToeplitz sys r N).mulVecLin := by
  rw [← trackabilitySubspace_eq_range, isTrackable2D_iff_mem_trackabilitySubspace hr]

/-- Unlifted finite-horizon trackability subspace in `Fin N → Fin n_o → ℝ`, pulled back from
`trackabilitySubspace (liftedToeplitz sys r N)` along `liftVecLinearEquiv N n_o`. -/
def trackabilitySubspace2D (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ) :
    Submodule ℝ (Fin N → Fin n_o → ℝ) :=
  (trackabilitySubspace (liftedToeplitz sys r N)).comap (liftVecLinearEquiv N n_o).toLinearMap

/-- Definitional unfolding of `trackabilitySubspace2D`. -/
theorem trackabilitySubspace2D_def (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ) :
    trackabilitySubspace2D sys r N =
      (trackabilitySubspace (liftedToeplitz sys r N)).comap
        (liftVecLinearEquiv N n_o).toLinearMap := by rfl

/-- Membership characterization for `trackabilitySubspace2D`. -/
@[simp, grind =]
theorem mem_trackabilitySubspace2D_iff {sys : TwoDimSystem n_s n_i n_o} {r N : ℕ}
    {v : Fin N → Fin n_o → ℝ} :
    v ∈ trackabilitySubspace2D sys r N ↔
      liftVec v ∈ trackabilitySubspace (liftedToeplitz sys r N) := by
  rw [trackabilitySubspace2D_def, Submodule.mem_comap, LinearEquiv.coe_coe,
    liftVecLinearEquiv_apply]

/-- Linear equivalence between `trackabilitySubspace2D sys r N` and
`trackabilitySubspace (liftedToeplitz sys r N)` induced by `liftVecLinearEquiv N n_o`. -/
def trackabilitySubspace2DLinearEquiv (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ) :
    trackabilitySubspace2D sys r N ≃ₗ[ℝ] trackabilitySubspace (liftedToeplitz sys r N) where
  toFun x := ⟨liftVec x.1, mem_trackabilitySubspace2D_iff.mp x.2⟩
  invFun y := ⟨unliftVec y.1, mem_trackabilitySubspace2D_iff.mpr (by simp [y.2])⟩
  left_inv x := Subtype.ext (unliftVec_liftVec x.1)
  right_inv y := Subtype.ext (liftVec_unliftVec y.1)
  map_add' x y := Subtype.ext <| by ext idx; simp
  map_smul' c x := Subtype.ext <| by ext idx; simp

/-- Forward evaluation of `trackabilitySubspace2DLinearEquiv` on underlying vectors. -/
@[simp]
theorem trackabilitySubspace2DLinearEquiv_apply (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ)
    (x : trackabilitySubspace2D sys r N) :
    (trackabilitySubspace2DLinearEquiv sys r N x : Fin (N * n_o) → ℝ) = liftVec x.1 := by rfl

/-- Inverse evaluation of `trackabilitySubspace2DLinearEquiv` on underlying vectors. -/
@[simp]
theorem trackabilitySubspace2DLinearEquiv_symm_apply (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ)
    (y : trackabilitySubspace (liftedToeplitz sys r N)) :
    ((trackabilitySubspace2DLinearEquiv sys r N).symm y : Fin N → Fin n_o → ℝ) =
      unliftVec y.1 := by rfl

/-- Dimension equality between unlifted and lifted 2-D trackability subspaces. -/
theorem finrank_trackabilitySubspace2D (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ) :
    Module.finrank ℝ (trackabilitySubspace2D sys r N) =
      Module.finrank ℝ (trackabilitySubspace (liftedToeplitz sys r N)) :=
  (trackabilitySubspace2DLinearEquiv sys r N).finrank_eq

/-- For `0 < N`, `trackabilitySubspace2D sys r N = ⊤` if and only if
`(markovParam sys r 0).rank = n_o`. -/
theorem trackabilitySubspace2D_eq_top_iff {sys : TwoDimSystem n_s n_i n_o} {r N : ℕ}
    (hN : 0 < N) :
    trackabilitySubspace2D sys r N = ⊤ ↔ (markovParam sys r 0).rank = n_o := by
  rw [← trackabilitySubspace_liftedToeplitz_eq_top_iff hN, Submodule.eq_top_iff',
    Submodule.eq_top_iff']
  refine ⟨fun h Y ↦ ?_, fun h v ↦ mem_trackabilitySubspace2D_iff.mpr (h (liftVec v))⟩
  simpa using mem_trackabilitySubspace2D_iff.mp (h (unliftVec Y))

/-- Under uniform relative degree `r`, `IsTrackable2D sys r N y_d` holds if and only if the
shifted horizon reference `fun t : Fin N ↦ y_d (t.1 + r)` lies in `trackabilitySubspace2D`. -/
theorem isTrackable2D_iff_mem_trackabilitySubspace2D {sys : TwoDimSystem n_s n_i n_o} {r : ℕ}
    (hr : HasUniformRelativeDegree sys r) (N : ℕ) (y_d : ℕ → Fin n_o → ℝ) :
    IsTrackable2D sys r N y_d ↔
      (fun t : Fin N ↦ y_d (t.1 + r)) ∈ trackabilitySubspace2D sys r N := by
  rw [mem_trackabilitySubspace2D_iff, ← liftOutputRef_def,
    isTrackable2D_iff_mem_trackabilitySubspace hr]

/-- Unlifted finite-horizon realizability subspace in `Fin N → Fin n_o → ℝ`, pulled back from
`realizabilitySubspace (liftedToeplitz sys r N)` along `liftVecLinearEquiv N n_o`. -/
def realizabilitySubspace2D (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ) :
    Submodule ℝ (Fin N → Fin n_o → ℝ) :=
  (realizabilitySubspace (liftedToeplitz sys r N)).comap (liftVecLinearEquiv N n_o).toLinearMap

/-- Definitional unfolding of `realizabilitySubspace2D`. -/
theorem realizabilitySubspace2D_def (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ) :
    realizabilitySubspace2D sys r N =
      (realizabilitySubspace (liftedToeplitz sys r N)).comap
        (liftVecLinearEquiv N n_o).toLinearMap := by rfl

/-- Membership characterization for `realizabilitySubspace2D`. -/
@[simp, grind =]
theorem mem_realizabilitySubspace2D_iff {sys : TwoDimSystem n_s n_i n_o} {r N : ℕ}
    {v : Fin N → Fin n_o → ℝ} :
    v ∈ realizabilitySubspace2D sys r N ↔
      liftVec v ∈ realizabilitySubspace (liftedToeplitz sys r N) := by
  rw [realizabilitySubspace2D_def, Submodule.mem_comap, LinearEquiv.coe_coe,
    liftVecLinearEquiv_apply]

/-- Linear equivalence between `realizabilitySubspace2D sys r N` and
`realizabilitySubspace (liftedToeplitz sys r N)` induced by `liftVecLinearEquiv N n_o`. -/
def realizabilitySubspace2DLinearEquiv (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ) :
    realizabilitySubspace2D sys r N ≃ₗ[ℝ] realizabilitySubspace (liftedToeplitz sys r N) where
  toFun x := ⟨liftVec x.1, mem_realizabilitySubspace2D_iff.mp x.2⟩
  invFun y := ⟨unliftVec y.1, mem_realizabilitySubspace2D_iff.mpr (by simp [y.2])⟩
  left_inv x := Subtype.ext (unliftVec_liftVec x.1)
  right_inv y := Subtype.ext (liftVec_unliftVec y.1)
  map_add' x y := Subtype.ext <| by ext idx; simp
  map_smul' c x := Subtype.ext <| by ext idx; simp

/-- Forward evaluation of `realizabilitySubspace2DLinearEquiv` on underlying vectors. -/
@[simp]
theorem realizabilitySubspace2DLinearEquiv_apply (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ)
    (x : realizabilitySubspace2D sys r N) :
    (realizabilitySubspace2DLinearEquiv sys r N x : Fin (N * n_o) → ℝ) = liftVec x.1 := by rfl

/-- Inverse evaluation of `realizabilitySubspace2DLinearEquiv` on underlying vectors. -/
@[simp]
theorem realizabilitySubspace2DLinearEquiv_symm_apply (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ)
    (y : realizabilitySubspace (liftedToeplitz sys r N)) :
    ((realizabilitySubspace2DLinearEquiv sys r N).symm y : Fin N → Fin n_o → ℝ) =
      unliftVec y.1 := by rfl

/-- Dimension equality between unlifted and lifted 2-D realizability subspaces. -/
theorem finrank_realizabilitySubspace2D (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ) :
    Module.finrank ℝ (realizabilitySubspace2D sys r N) =
      Module.finrank ℝ (realizabilitySubspace (liftedToeplitz sys r N)) :=
  (realizabilitySubspace2DLinearEquiv sys r N).finrank_eq

/-- Dichotomy for the lifted 2-D realizability subspace: it equals either the column space of
`liftedToeplitz sys r N` or `⊥`. -/
theorem realizabilitySubspace_liftedToeplitz_eq_range_or_bot
    (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ) :
    realizabilitySubspace (liftedToeplitz sys r N) =
        LinearMap.range (liftedToeplitz sys r N).mulVecLin ∨
      realizabilitySubspace (liftedToeplitz sys r N) = ⊥ := by
  rw [← trackabilitySubspace_eq_range]
  exact realizabilitySubspace_eq_trackabilitySubspace_or_bot (liftedToeplitz sys r N)

/-- Under uniform relative degree `r`, `0 < N`, and `0 < n_o`, the lifted realizability subspace
equals the column space of `liftedToeplitz sys r N` if and only if `(markovParam sys r 0).rank =
n_i`. -/
theorem realizabilitySubspace_liftedToeplitz_eq_range_iff
    {sys : TwoDimSystem n_s n_i n_o} {r N : ℕ}
    (hr : HasUniformRelativeDegree sys r) (hN : 0 < N) (hno : 0 < n_o) :
    realizabilitySubspace (liftedToeplitz sys r N) =
        LinearMap.range (liftedToeplitz sys r N).mulVecLin ↔
      (markovParam sys r 0).rank = n_i := by
  rw [← trackabilitySubspace_eq_range,
    realizabilitySubspace_eq_trackabilitySubspace_iff_of_ne_zero
      (liftedToeplitz_ne_zero hr hN hno),
    rank_liftedToeplitz_eq_mul_n_i_iff hN]

/-- Under uniform relative degree `r`, `0 < N`, and `0 < n_o`, the lifted realizability subspace
is trivial (`⊥`) if and only if `(markovParam sys r 0).rank ≠ n_i`. -/
theorem realizabilitySubspace_liftedToeplitz_eq_bot_iff
    {sys : TwoDimSystem n_s n_i n_o} {r N : ℕ}
    (hr : HasUniformRelativeDegree sys r) (hN : 0 < N) (hno : 0 < n_o) :
    realizabilitySubspace (liftedToeplitz sys r N) = ⊥ ↔
      (markovParam sys r 0).rank ≠ n_i := by
  have hpos := rank_liftedToeplitz_pos hr hN hno
  have hrange_ne : LinearMap.range (liftedToeplitz sys r N).mulVecLin ≠ ⊥ := by
    intro hbot
    have h0 : (liftedToeplitz sys r N).rank = 0 := Submodule.finrank_eq_zero.mpr hbot
    omega
  refine ⟨fun hbot hrank ↦ ?_, fun hne ↦ ?_⟩
  · have hrange := (realizabilitySubspace_liftedToeplitz_eq_range_iff hr hN hno).mpr hrank
    exact hrange_ne (hrange.symm.trans hbot)
  · rcases realizabilitySubspace_liftedToeplitz_eq_range_or_bot sys r N with hrange | hbot
    · exact absurd ((realizabilitySubspace_liftedToeplitz_eq_range_iff hr hN hno).mp hrange) hne
    · exact hbot

/-- Dichotomy for `realizabilitySubspace2D`: it equals either `trackabilitySubspace2D` or `⊥`. -/
theorem realizabilitySubspace2D_eq_trackabilitySubspace2D_or_bot
    (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ) :
    realizabilitySubspace2D sys r N = trackabilitySubspace2D sys r N ∨
      realizabilitySubspace2D sys r N = ⊥ := by
  rcases realizabilitySubspace_eq_trackabilitySubspace_or_bot (liftedToeplitz sys r N) with h | h
  · exact Or.inl (Submodule.ext fun v ↦ by simp [h])
  · exact Or.inr (Submodule.ext fun v ↦ by
      rw [mem_realizabilitySubspace2D_iff, h, Submodule.mem_bot, Submodule.mem_bot]
      exact ⟨fun h0 ↦ by simpa using congrArg unliftVec h0, fun h0 ↦ by simp [h0]⟩)

/-- Under uniform relative degree `r`, `0 < N`, and `0 < n_o`, `realizabilitySubspace2D` coincides
with `trackabilitySubspace2D` if and only if `(markovParam sys r 0).rank = n_i`. -/
theorem realizabilitySubspace2D_eq_trackabilitySubspace2D_iff
    {sys : TwoDimSystem n_s n_i n_o} {r N : ℕ}
    (hr : HasUniformRelativeDegree sys r) (hN : 0 < N) (hno : 0 < n_o) :
    realizabilitySubspace2D sys r N = trackabilitySubspace2D sys r N ↔
      (markovParam sys r 0).rank = n_i := by
  rw [← realizabilitySubspace_liftedToeplitz_eq_range_iff hr hN hno,
    ← trackabilitySubspace_eq_range]
  refine ⟨fun h ↦ Submodule.ext fun Y ↦ ?_, fun h ↦ Submodule.ext fun v ↦ ?_⟩
  · have hv := SetLike.ext_iff.mp h (unliftVec Y)
    simpa using hv
  · simp [h]

/-- Under uniform relative degree `r`, `0 < N`, and `0 < n_o`, `realizabilitySubspace2D` is
trivial (`⊥`) if and only if `(markovParam sys r 0).rank ≠ n_i`. -/
theorem realizabilitySubspace2D_eq_bot_iff
    {sys : TwoDimSystem n_s n_i n_o} {r N : ℕ}
    (hr : HasUniformRelativeDegree sys r) (hN : 0 < N) (hno : 0 < n_o) :
    realizabilitySubspace2D sys r N = ⊥ ↔ (markovParam sys r 0).rank ≠ n_i := by
  rw [← realizabilitySubspace_liftedToeplitz_eq_bot_iff hr hN hno, Submodule.eq_bot_iff,
    Submodule.eq_bot_iff]
  refine ⟨fun h Y hY ↦ ?_, fun h v hv ↦ ?_⟩
  · have hv := h (unliftVec Y) (mem_realizabilitySubspace2D_iff.mpr (by simpa using hY))
    simpa using congrArg liftVec hv
  · have hY := h (liftVec v) (mem_realizabilitySubspace2D_iff.mp hv)
    simpa using congrArg unliftVec hY

/-- Under uniform relative degree `r` and `0 < N`, a desired reference `y_d` is realizable if and
only if `y_d` is trackable and `(markovParam sys r 0).rank = n_i`. -/
theorem isRealizable2D_iff_isTrackable2D_and_rank_eq
    {sys : TwoDimSystem n_s n_i n_o} {r N : ℕ}
    (hr : HasUniformRelativeDegree sys r) (hN : 0 < N) (y_d : ℕ → Fin n_o → ℝ) :
    IsRealizable2D sys r N y_d ↔
      IsTrackable2D sys r N y_d ∧ (markovParam sys r 0).rank = n_i := by
  rw [isRealizable2D_iff_existsUnique_mulVec_liftedToeplitz hr, ← isRealizable_iff,
    isRealizable_iff_isTrackable_and_rank_eq, isTrackable_iff,
    ← isTrackable2D_iff_exists_mulVec_liftedToeplitz hr, rank_liftedToeplitz_eq_mul_n_i_iff hN]

end SubspacesAndRank

/-! ### Error-system controllability and decomposition for lifted 2-D ILC -/

section Controllability2D

variable {n_s n_i n_o : ℕ}

/-- The controllability subspace of the lifted 2-D error system coincides with its trackability
subspace. -/
theorem controllabilitySubspace_liftedToeplitz_eq_trackabilitySubspace
    (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ) :
    controllabilitySubspace (liftedToeplitz sys r N) =
      trackabilitySubspace (liftedToeplitz sys r N) :=
  (trackabilitySubspace_eq_controllabilitySubspace (liftedToeplitz sys r N)).symm

/-- The controllability subspace of the lifted 2-D error system equals the column space of
`liftedToeplitz sys r N`. -/
theorem controllabilitySubspace_liftedToeplitz_eq_range
    (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ) :
    controllabilitySubspace (liftedToeplitz sys r N) =
      LinearMap.range (liftedToeplitz sys r N).mulVecLin :=
  controllabilitySubspace_eq_range (liftedToeplitz sys r N)

/-- For `0 < N`, the lifted 2-D error system is completely controllable if and only if
`(markovParam sys r 0).rank = n_o`. -/
theorem isCompletelyControllable_liftedToeplitz_iff {sys : TwoDimSystem n_s n_i n_o} {r N : ℕ}
    (hN : 0 < N) :
    IsCompletelyControllable (liftedToeplitz sys r N) ↔ (markovParam sys r 0).rank = n_o := by
  rw [isCompletelyControllable_iff_rank_eq, rank_liftedToeplitz_eq_mul_n_o_iff hN]

/-- For `0 < N`, the lifted 2-D error system is $k$-stabilizable if and only if
`(markovParam sys r 0).rank = n_o`. -/
theorem isKStabilizable_liftedToeplitz_iff {sys : TwoDimSystem n_s n_i n_o} {r N : ℕ}
    (hN : 0 < N) :
    IsKStabilizable (liftedToeplitz sys r N) ↔ (markovParam sys r 0).rank = n_o := by
  rw [isKStabilizable_iff_rank_eq, rank_liftedToeplitz_eq_mul_n_o_iff hN]

/-- Under uniform relative degree `r`, `0 < N`, `0 < n_o`, and `(markovParam sys r 0).rank ≠ n_o`,
the lifted 2-D error system is incompletely controllable. -/
theorem isIncompletelyControllable_liftedToeplitz {sys : TwoDimSystem n_s n_i n_o} {r N : ℕ}
    (hr : HasUniformRelativeDegree sys r) (hN : 0 < N) (hno : 0 < n_o)
    (hrank : (markovParam sys r 0).rank ≠ n_o) :
    IsIncompletelyControllable (liftedToeplitz sys r N) := by
  rw [isIncompletelyControllable_iff_rank]
  have hpos := rank_liftedToeplitz_pos hr hN hno
  have hle : (liftedToeplitz sys r N).rank ≤ N * n_o := by
    simpa using rank_le_card_height (liftedToeplitz sys r N)
  have hne : (liftedToeplitz sys r N).rank ≠ N * n_o :=
    mt (rank_liftedToeplitz_eq_mul_n_o_iff hN).mp hrank
  exact ⟨hpos, lt_of_le_of_ne hle hne⟩

/-- Standard controllability decomposition of the lifted 2-D error system whenever `G_0` lacks
full row rank under uniform relative degree `r`, `0 < N`, and `0 < n_o`. -/
theorem controllability_decomposition_liftedToeplitz {sys : TwoDimSystem n_s n_i n_o} {r N : ℕ}
    (hr : HasUniformRelativeDegree sys r) (hN : 0 < N) (hno : 0 < n_o)
    (hrank : (markovParam sys r 0).rank ≠ n_o) :
    ∃ d : ColumnSpaceDecomp (liftedToeplitz sys r N) (liftedToeplitz sys r N).rank,
      (0 < (liftedToeplitz sys r N).rank ∧ (liftedToeplitz sys r N).rank < N * n_o) ∧
      (∀ (E₀ : Fin (N * n_o) → ℝ) (Ψ : ℕ → Fin (N * n_i) → ℝ) (k : ℕ),
        d.F₁ᵀ *ᵥ errorState (liftedToeplitz sys r N) E₀ Ψ (k + 1) =
          d.F₁ᵀ *ᵥ errorState (liftedToeplitz sys r N) E₀ Ψ k +
            (d.F₁ᵀ * liftedToeplitz sys r N) *ᵥ Ψ k) ∧
      (∀ (E₀ : Fin (N * n_o) → ℝ) (Ψ : ℕ → Fin (N * n_i) → ℝ) (k : ℕ),
        d.F₂ᵀ *ᵥ errorState (liftedToeplitz sys r N) E₀ Ψ k = d.F₂ᵀ *ᵥ E₀) ∧
      IsCompletelyControllable (d.F₁ᵀ * liftedToeplitz sys r N) :=
  controllability_decomposition_of_incompletelyControllable
    (isIncompletelyControllable_liftedToeplitz hr hN hno hrank)

end Controllability2D

/-! ### Block P-type 2-D ILC updating law and convergence synthesis -/

section TwoDimSynthesisLaw

variable {n_s n_i n_o : ℕ}

/-- Pointwise output tracking error `e(t) = y_d(t) - y(t)` of a 2-D system from initial state
`x₀`. -/
def twoDimTrackingError (sys : TwoDimSystem n_s n_i n_o) (x₀ : Fin n_s → ℝ)
    (u : ℕ → Fin n_i → ℝ) (y_d : ℕ → Fin n_o → ℝ) (t : ℕ) : Fin n_o → ℝ :=
  y_d t - twoDimOutput sys x₀ u t

/-- Unapplied definitional unfolding of `twoDimTrackingError`. -/
theorem twoDimTrackingError_def (sys : TwoDimSystem n_s n_i n_o) (x₀ : Fin n_s → ℝ)
    (u : ℕ → Fin n_i → ℝ) (y_d : ℕ → Fin n_o → ℝ) :
    twoDimTrackingError sys x₀ u y_d = fun t ↦ y_d t - twoDimOutput sys x₀ u t := by rfl

/-- Evaluation formula for `twoDimTrackingError`. -/
@[simp, grind =]
theorem twoDimTrackingError_apply (sys : TwoDimSystem n_s n_i n_o) (x₀ : Fin n_s → ℝ)
    (u : ℕ → Fin n_i → ℝ) (y_d : ℕ → Fin n_o → ℝ) (t : ℕ) :
    twoDimTrackingError sys x₀ u y_d t = y_d t - twoDimOutput sys x₀ u t := by rfl

/-- 2-D block P-type ILC updating law
`u_{k+1}(t) = u_k(t) + ∑ i : Fin N, Kblk t i *ᵥ e_k(i + r)` for `t < N` (and `u_k(t)` outside the
control horizon `t ≥ N`). -/
def twoDimILCInput (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ)
    (Kblk : Fin N → Fin N → Matrix (Fin n_i) (Fin n_o) ℝ)
    (y_d : ℕ → Fin n_o → ℝ) (u₀ : ℕ → Fin n_i → ℝ) : ℕ → ℕ → Fin n_i → ℝ
  | 0 => u₀
  | k + 1 =>
    let u_k := twoDimILCInput sys r N Kblk y_d u₀ k
    fun t ↦
      if ht : t < N then
        u_k t + ∑ i : Fin N, Kblk ⟨t, ht⟩ i *ᵥ twoDimTrackingError sys 0 u_k y_d (i.1 + r)
      else u_k t

/-- Structural recursion characterization of `twoDimILCInput`. -/
theorem twoDimILCInput_def (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ)
    (Kblk : Fin N → Fin N → Matrix (Fin n_i) (Fin n_o) ℝ)
    (y_d : ℕ → Fin n_o → ℝ) (u₀ : ℕ → Fin n_i → ℝ) :
    twoDimILCInput sys r N Kblk y_d u₀ =
      Nat.rec u₀ (fun _ u_k t ↦
        if ht : t < N then
          u_k t + ∑ i : Fin N, Kblk ⟨t, ht⟩ i *ᵥ twoDimTrackingError sys 0 u_k y_d (i.1 + r)
        else u_k t) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [twoDimILCInput, ih]

/-- Initial iterate `twoDimILCInput sys r N Kblk y_d u₀ 0 = u₀`. -/
@[simp, grind =]
theorem twoDimILCInput_zero (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ)
    (Kblk : Fin N → Fin N → Matrix (Fin n_i) (Fin n_o) ℝ)
    (y_d : ℕ → Fin n_o → ℝ) (u₀ : ℕ → Fin n_i → ℝ) :
    twoDimILCInput sys r N Kblk y_d u₀ 0 = u₀ := by rfl

/-- One-step update of `twoDimILCInput` for time steps `t < N` within the finite horizon. -/
@[simp]
theorem twoDimILCInput_succ_lt (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ)
    (Kblk : Fin N → Fin N → Matrix (Fin n_i) (Fin n_o) ℝ)
    (y_d : ℕ → Fin n_o → ℝ) (u₀ : ℕ → Fin n_i → ℝ) (k : ℕ) {t : ℕ} (ht : t < N) :
    twoDimILCInput sys r N Kblk y_d u₀ (k + 1) t =
      twoDimILCInput sys r N Kblk y_d u₀ k t +
        ∑ i : Fin N,
          Kblk ⟨t, ht⟩ i *ᵥ
            twoDimTrackingError sys 0 (twoDimILCInput sys r N Kblk y_d u₀ k) y_d (i.1 + r) := by
  simp [twoDimILCInput, ht]

/-- Outside the control horizon (`¬ t < N`), `twoDimILCInput` leaves `u_k(t)` unchanged. -/
@[simp]
theorem twoDimILCInput_succ_not_lt (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ)
    (Kblk : Fin N → Fin N → Matrix (Fin n_i) (Fin n_o) ℝ)
    (y_d : ℕ → Fin n_o → ℝ) (u₀ : ℕ → Fin n_i → ℝ) (k : ℕ) {t : ℕ} (ht : ¬ t < N) :
    twoDimILCInput sys r N Kblk y_d u₀ (k + 1) t =
      twoDimILCInput sys r N Kblk y_d u₀ k t := by
  simp [twoDimILCInput, ht]

/-- Assemble an `N × N` grid of `n_i × n_o` gain blocks into a lifted gain matrix
`Matrix (Fin (N * n_i)) (Fin (N * n_o)) ℝ`. -/
def assembleBlockGain {N n_i n_o : ℕ}
    (Kblk : Fin N → Fin N → Matrix (Fin n_i) (Fin n_o) ℝ) :
    Matrix (Fin (N * n_i)) (Fin (N * n_o)) ℝ :=
  Matrix.of fun row col ↦
    Kblk (finProdFinEquiv.symm row).1 (finProdFinEquiv.symm col).1
      (finProdFinEquiv.symm row).2 (finProdFinEquiv.symm col).2

/-- Definitional unfolding of `assembleBlockGain`. -/
theorem assembleBlockGain_def {N n_i n_o : ℕ}
    (Kblk : Fin N → Fin N → Matrix (Fin n_i) (Fin n_o) ℝ) :
    assembleBlockGain Kblk = Matrix.of fun row col ↦
      Kblk (finProdFinEquiv.symm row).1 (finProdFinEquiv.symm col).1
        (finProdFinEquiv.symm row).2 (finProdFinEquiv.symm col).2 := by rfl

/-- Entrywise evaluation of `assembleBlockGain`. -/
@[simp, grind =]
theorem assembleBlockGain_apply {N n_i n_o : ℕ}
    (Kblk : Fin N → Fin N → Matrix (Fin n_i) (Fin n_o) ℝ)
    (row : Fin (N * n_i)) (col : Fin (N * n_o)) :
    assembleBlockGain Kblk row col =
      Kblk (finProdFinEquiv.symm row).1 (finProdFinEquiv.symm col).1
        (finProdFinEquiv.symm row).2 (finProdFinEquiv.symm col).2 := by rfl

/-- Disassemble a lifted gain matrix `Matrix (Fin (N * n_i)) (Fin (N * n_o)) ℝ` into its `N × N`
grid of `n_i × n_o` blocks. -/
def disassembleBlockGain {N n_i n_o : ℕ}
    (K : Matrix (Fin (N * n_i)) (Fin (N * n_o)) ℝ) :
    Fin N → Fin N → Matrix (Fin n_i) (Fin n_o) ℝ :=
  fun t i ↦ Matrix.of fun b a ↦ K (finProdFinEquiv (t, b)) (finProdFinEquiv (i, a))

/-- Definitional unfolding of `disassembleBlockGain`. -/
theorem disassembleBlockGain_def {N n_i n_o : ℕ}
    (K : Matrix (Fin (N * n_i)) (Fin (N * n_o)) ℝ) :
    disassembleBlockGain K =
      fun t i ↦ Matrix.of fun b a ↦ K (finProdFinEquiv (t, b)) (finProdFinEquiv (i, a)) := by rfl

/-- Entrywise evaluation of `disassembleBlockGain`. -/
@[simp, grind =]
theorem disassembleBlockGain_apply {N n_i n_o : ℕ}
    (K : Matrix (Fin (N * n_i)) (Fin (N * n_o)) ℝ)
    (t i : Fin N) (b : Fin n_i) (a : Fin n_o) :
    disassembleBlockGain K t i b a = K (finProdFinEquiv (t, b)) (finProdFinEquiv (i, a)) := by rfl

/-- Left inverse `disassembleBlockGain (assembleBlockGain Kblk) = Kblk`. -/
@[simp]
theorem disassembleBlockGain_assembleBlockGain {N n_i n_o : ℕ}
    (Kblk : Fin N → Fin N → Matrix (Fin n_i) (Fin n_o) ℝ) :
    disassembleBlockGain (assembleBlockGain Kblk) = Kblk := by
  ext t i b a
  simp only [disassembleBlockGain_apply, assembleBlockGain_apply, Equiv.symm_apply_apply]

/-- Right inverse `assembleBlockGain (disassembleBlockGain K) = K`. -/
@[simp]
theorem assembleBlockGain_disassembleBlockGain {N n_i n_o : ℕ}
    (K : Matrix (Fin (N * n_i)) (Fin (N * n_o)) ℝ) :
    assembleBlockGain (disassembleBlockGain K) = K := by
  ext row col
  simp only [assembleBlockGain_apply, disassembleBlockGain_apply,
    finProdFinEquiv.apply_symm_apply]

/-- Block-by-block action of `assembleBlockGain Kblk` on a lifted super-vector `liftVec v`. -/
theorem unliftVec_assembleBlockGain_mulVec {N n_i n_o : ℕ}
    (Kblk : Fin N → Fin N → Matrix (Fin n_i) (Fin n_o) ℝ)
    (v : Fin N → Fin n_o → ℝ) (t : Fin N) :
    unliftVec (assembleBlockGain Kblk *ᵥ liftVec v) t =
      ∑ i : Fin N, Kblk t i *ᵥ v i := by
  ext b
  rw [unliftVec_apply, mulVec, dotProduct, Finset.sum_apply, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [assembleBlockGain_apply, liftVec_apply, Equiv.symm_apply_apply, mulVec, dotProduct]

/-- Under uniform relative degree `r`, lifting the 2-D tracking error over `{r, ..., r + N - 1}`
yields the lifted `trackingError`. -/
theorem liftVec_twoDimTrackingError_eq_trackingError {sys : TwoDimSystem n_s n_i n_o} {r : ℕ}
    (hr : HasUniformRelativeDegree sys r) (N : ℕ)
    (u : ℕ → Fin n_i → ℝ) (y_d : ℕ → Fin n_o → ℝ) :
    liftVec (fun t : Fin N ↦ twoDimTrackingError sys 0 u y_d (t.1 + r)) =
      trackingError (liftedToeplitz sys r N) (liftOutputRef r N y_d) (liftInputSeq N u) := by
  have hsub : liftVec (fun t : Fin N ↦ twoDimTrackingError sys 0 u y_d (t.1 + r)) =
      liftOutputRef r N y_d - liftVec (fun t : Fin N ↦ twoDimOutput sys 0 u (t.1 + r)) := by
    ext idx
    simp [liftOutputRef_def]
  rw [hsub, liftVec_twoDimOutput_eq_liftedToeplitz_mulVec hr, trackingError_apply]

/-- Exact trajectory lifting identity: under uniform relative degree `r`, lifting the 2-D block
updating law `twoDimILCInput` matches `ilcInput` with `assembleBlockGain Kblk`. -/
theorem liftInputSeq_twoDimILCInput {sys : TwoDimSystem n_s n_i n_o} {r : ℕ}
    (hr : HasUniformRelativeDegree sys r) (N : ℕ)
    (Kblk : Fin N → Fin N → Matrix (Fin n_i) (Fin n_o) ℝ)
    (y_d : ℕ → Fin n_o → ℝ) (u₀ : ℕ → Fin n_i → ℝ) (k : ℕ) :
    liftInputSeq N (twoDimILCInput sys r N Kblk y_d u₀ k) =
      ilcInput (liftedToeplitz sys r N) (assembleBlockGain Kblk)
        (liftOutputRef r N y_d) (liftInputSeq N u₀) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    suffices h : unliftVec (liftInputSeq N (twoDimILCInput sys r N Kblk y_d u₀ (k + 1))) =
        unliftVec (ilcInput (liftedToeplitz sys r N) (assembleBlockGain Kblk)
          (liftOutputRef r N y_d) (liftInputSeq N u₀) (k + 1)) by
      simpa only [liftVec_unliftVec] using congrArg liftVec h
    rw [ilcInput_succ, ← ih, ← liftVec_twoDimTrackingError_eq_trackingError hr]
    ext t b
    have hadd : unliftVec (liftInputSeq N (twoDimILCInput sys r N Kblk y_d u₀ k) +
          assembleBlockGain Kblk *ᵥ
            liftVec (fun i : Fin N ↦
              twoDimTrackingError sys 0 (twoDimILCInput sys r N Kblk y_d u₀ k) y_d (i.1 + r)))
          t b =
        unliftVec (liftInputSeq N (twoDimILCInput sys r N Kblk y_d u₀ k)) t b +
          unliftVec (assembleBlockGain Kblk *ᵥ
            liftVec (fun i : Fin N ↦
              twoDimTrackingError sys 0 (twoDimILCInput sys r N Kblk y_d u₀ k) y_d (i.1 + r)))
            t b := by
      simp only [unliftVec_apply, Pi.add_apply]
    rw [hadd, unliftVec_assembleBlockGain_mulVec]
    simp only [liftInputSeq_def, unliftVec_liftVec, twoDimILCInput_succ_lt _ _ _ _ _ _ _ t.isLt,
      Pi.add_apply]

/-- Topological equivalence between 2-D horizon output tracking `TracksOverHorizon` and
super-vector convergence of `ilcOutput (liftedToeplitz sys r N)`. -/
theorem tracksOverHorizon_iff_tendsto_ilcOutput {sys : TwoDimSystem n_s n_i n_o} {r : ℕ}
    (hr : HasUniformRelativeDegree sys r) (N : ℕ)
    (uSeq : ℕ → ℕ → Fin n_i → ℝ) (y_d : ℕ → Fin n_o → ℝ) :
    TracksOverHorizon sys r N uSeq y_d ↔
      Tendsto (fun k ↦ ilcOutput (liftedToeplitz sys r N) (liftInputSeq N (uSeq k))) atTop
        (𝓝 (liftOutputRef r N y_d)) := by
  rw [tracksOverHorizon_iff, ← tendsto_pi_nhds]
  have hout : ∀ k : ℕ, ilcOutput (liftedToeplitz sys r N) (liftInputSeq N (uSeq k)) =
      liftVec (fun t : Fin N ↦ twoDimOutput sys 0 (uSeq k) (t.1 + r)) := fun k ↦ by
    rw [ilcOutput_apply, ← liftVec_twoDimOutput_eq_liftedToeplitz_mulVec hr]
  simp_rw [hout, liftOutputRef_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hfn : liftVec (N := N) (d := n_o) =
        fun v idx ↦ v (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 :=
      funext liftVec_def
    have hcont : Continuous (liftVec (N := N) (d := n_o)) := by rw [hfn]; fun_prop
    exact (hcont.tendsto _).comp h
  · have hfn : unliftVec (N := N) (d := n_o) =
        fun V t c ↦ V (finProdFinEquiv (t, c)) :=
      funext unliftVec_def
    have hcont : Continuous (unliftVec (N := N) (d := n_o)) := by rw [hfn]; fun_prop
    simpa only [Function.comp_def, unliftVec_liftVec] using (hcont.tendsto _).comp h

/-- Sufficient synthesis condition for 2-D ILC: if `y_d` is trackable and `assembleBlockGain Kblk`
satisfies `HasReducedGainCondition d`, then `twoDimILCInput` achieves `TracksOverHorizon` from
every initial input trajectory `u₀`. -/
theorem tracksOverHorizon_twoDimILCInput_of_hasReducedGainCondition
    {sys : TwoDimSystem n_s n_i n_o} {r N m : ℕ}
    (hr : HasUniformRelativeDegree sys r)
    {d : ColumnSpaceDecomp (liftedToeplitz sys r N) m}
    {Kblk : Fin N → Fin N → Matrix (Fin n_i) (Fin n_o) ℝ}
    {y_d : ℕ → Fin n_o → ℝ}
    (hY : IsTrackable2D sys r N y_d)
    (hK : HasReducedGainCondition d (assembleBlockGain Kblk))
    (u₀ : ℕ → Fin n_i → ℝ) :
    TracksOverHorizon sys r N (twoDimILCInput sys r N Kblk y_d u₀) y_d := by
  rw [tracksOverHorizon_iff_tendsto_ilcOutput hr]
  simp_rw [liftInputSeq_twoDimILCInput hr]
  have hY' : IsTrackable (liftedToeplitz sys r N) (liftOutputRef r N y_d) :=
    isTrackable_iff.mpr ((isTrackable2D_iff_exists_mulVec_liftedToeplitz hr N y_d).mp hY)
  exact tendsto_ilcOutput_of_hasReducedGainCondition hY' hK (liftInputSeq N u₀)

/-- Necessary and sufficient condition for 2-D block P-type ILC tracking: there exists a block
gain `Kblk` driving the output to `y_d` over `{r, ..., r + N - 1}` from every initial input `u₀`
if and only if `IsTrackable2D sys r N y_d`. -/
theorem exists_blockGain_tracksOverHorizon_iff_isTrackable2D
    {sys : TwoDimSystem n_s n_i n_o} {r : ℕ}
    (hr : HasUniformRelativeDegree sys r) (N : ℕ) (y_d : ℕ → Fin n_o → ℝ) :
    (∃ Kblk : Fin N → Fin N → Matrix (Fin n_i) (Fin n_o) ℝ,
      ∀ u₀ : ℕ → Fin n_i → ℝ,
        TracksOverHorizon sys r N (twoDimILCInput sys r N Kblk y_d u₀) y_d) ↔
      IsTrackable2D sys r N y_d := by
  refine ⟨fun ⟨Kblk, hK⟩ ↦ ?_, fun hY ↦ ?_⟩
  · by_contra hnot
    have hnot' : ¬ IsTrackable (liftedToeplitz sys r N) (liftOutputRef r N y_d) := by
      rw [isTrackable_iff, ← isTrackable2D_iff_exists_mulVec_liftedToeplitz hr]
      exact hnot
    have hlim := (tracksOverHorizon_iff_tendsto_ilcOutput hr N _ y_d).mp (hK 0)
    exact not_tendsto_ilcOutput_of_not_isTrackable hnot' _ hlim
  · obtain ⟨d⟩ := exists_columnSpaceDecomp (liftedToeplitz sys r N)
    obtain ⟨K, hK⟩ := exists_hasReducedGainCondition d
    have hK' : HasReducedGainCondition d (assembleBlockGain (disassembleBlockGain K)) := by
      simpa only [assembleBlockGain_disassembleBlockGain] using hK
    exact ⟨disassembleBlockGain K, fun u₀ ↦
      tracksOverHorizon_twoDimILCInput_of_hasReducedGainCondition hr hY hK' u₀⟩

/-- Impossibility of tracking an untrackable 2-D reference: when `¬ IsTrackable2D sys r N y_d`, no
input sequence `uSeq` can achieve `TracksOverHorizon sys r N uSeq y_d`. -/
theorem not_tracksOverHorizon_of_not_isTrackable2D
    {sys : TwoDimSystem n_s n_i n_o} {r : ℕ}
    (hr : HasUniformRelativeDegree sys r) {N : ℕ} {y_d : ℕ → Fin n_o → ℝ}
    (hY : ¬ IsTrackable2D sys r N y_d) (uSeq : ℕ → ℕ → Fin n_i → ℝ) :
    ¬ TracksOverHorizon sys r N uSeq y_d := by
  rw [tracksOverHorizon_iff_tendsto_ilcOutput hr]
  have hnot : ¬ IsTrackable (liftedToeplitz sys r N) (liftOutputRef r N y_d) := by
    rw [isTrackable_iff, ← isTrackable2D_iff_exists_mulVec_liftedToeplitz hr]
    exact hY
  exact not_tendsto_ilcOutput_of_not_isTrackable hnot (fun k ↦ liftInputSeq N (uSeq k))

/-- Arbitrary-input 2-D tracking equivalence: some input sequence `uSeq` achieves
`TracksOverHorizon sys r N uSeq y_d` if and only if `IsTrackable2D sys r N y_d`. -/
theorem exists_uSeq_tracksOverHorizon_iff_isTrackable2D
    {sys : TwoDimSystem n_s n_i n_o} {r : ℕ}
    (hr : HasUniformRelativeDegree sys r) (N : ℕ) (y_d : ℕ → Fin n_o → ℝ) :
    (∃ uSeq : ℕ → ℕ → Fin n_i → ℝ, TracksOverHorizon sys r N uSeq y_d) ↔
      IsTrackable2D sys r N y_d := by
  refine ⟨fun ⟨uSeq, h⟩ ↦ by_contra fun hnot ↦
    not_tracksOverHorizon_of_not_isTrackable2D hr hnot uSeq h, fun hY ↦ ?_⟩
  obtain ⟨Kblk, hK⟩ := (exists_blockGain_tracksOverHorizon_iff_isTrackable2D hr N y_d).mpr hY
  exact ⟨twoDimILCInput sys r N Kblk y_d 0, hK 0⟩

end TwoDimSynthesisLaw

end Papers.arxiv_2101_04345
