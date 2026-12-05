module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Oster, Leon Sallandt, Reinhold
   Schneider, "Approximating Optimal feedback Controllers of Finite Horizon Control Problems
   Using Hierarchical Tensor Formats", arXiv:2104.06108, https://arxiv.org/abs/2104.06108, DOI:
   https://doi.org/10.1137/21m1412190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.FastGradient
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.MinimalRank
public import Papers.arxiv_2104_06108.RegressionErrorPropagation

import PaperLib.LinearAlgebra.TensorProduct.OuterProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Tensor-Train Rank Compression, Functional Tensor-Train Ansatz, and $L^2 \to L^\infty$ Bridge

Formalizes Section 6 and Figures 1–2 of Oster, Sallandt, and Schneider (`arXiv:2104.06108`)
under standard Lean axioms:
* Definition 7: the `(d - 1)`-tuple internal TT-rank bridge
  `internalRankToTTRank` / `ttRankToInternalRank`, pointwise partial-order minimality
  `hasTTRank_iff_isLeast_internalRanks` (clarifying `main.tex:761` $\mathbb{N}^d$ as
  $\mathbb{N}^{d-1}$), and parameter storage counts `ttParameterCount` vs. $m^d$.
* Functional Tensor Train ansatz (`\label{eq:V c}`, Figs. 1–2): `fttValueAnsatz`,
  `tensorProductBasisSubmodule`, the $L^2([a, b]^d) \to L^\infty([a, b]^d)$ backward-regression
  error bridge `ftt_l2_to_linfty_error_propagation`, and an explicit order-4 TT contraction
  witness `orderFourTTContraction_witness`.

## Source correspondence (`main.tex`)

* `\label{def:tensor_train}` (lines 751–763): `internalRankToTTRank`, `ttRankToInternalRank`,
  `hasTTRank_iff_isLeast_internalRanks`, `ttParameterCount`, `ttParameterCount_const_lt_pow`.
* `\label{eq:V c}`, `\label{fig:valuefun1}` (lines 696–814):
  `fttValueAnsatz`, `fttValueAnsatz_eq_sum_eval`, `contDiff_fttValueAnsatz`,
  `tensorProductBasisSubmodule`, `ftt_l2_to_linfty_error_propagation`,
  `orderFourTTContraction_witness`.
-/

public section

namespace Papers.arxiv_2104_06108

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Definition 7 (`def:tensor_train`) & Internal `(d - 1)`-Rank Bridge -/

section InternalRankBridge

/-- Converts an internal TT bond-rank tuple `rInt : Fin (d - 1) → ℕ` to the padded
`Fin (d + 1) → ℕ` profile `[1, rInt 0, ..., rInt (d - 2), 1]`. -/
def internalRankToTTRank (d : ℕ) (rInt : Fin (d - 1) → ℕ) (k : Fin (d + 1)) : ℕ :=
  if h0 : k.1 = 0 then 1
  else if hd : k.1 = d then 1
  else rInt ⟨k.1 - 1, by omega⟩

/-- Function-level unfolding of `internalRankToTTRank`. -/
theorem internalRankToTTRank_def (d : ℕ) (rInt : Fin (d - 1) → ℕ) :
    internalRankToTTRank d rInt = fun k ↦
      if h0 : k.1 = 0 then 1 else if hd : k.1 = d then 1 else rInt ⟨k.1 - 1, by omega⟩ := by rfl

@[simp, grind =]
theorem internalRankToTTRank_zero (d : ℕ) (rInt : Fin (d - 1) → ℕ) :
    internalRankToTTRank d rInt 0 = 1 := by simp [internalRankToTTRank]

@[simp, grind =]
theorem internalRankToTTRank_last (d : ℕ) (rInt : Fin (d - 1) → ℕ) :
    internalRankToTTRank d rInt (Fin.last d) = 1 := by
  by_cases hd : d = 0 <;> simp [internalRankToTTRank, hd]

@[simp, grind =]
theorem internalRankToTTRank_interior {d : ℕ} (rInt : Fin (d - 1) → ℕ) {k : Fin (d + 1)}
    (hk0 : k.1 ≠ 0) (hkd : k.1 ≠ d) :
    internalRankToTTRank d rInt k = rInt ⟨k.1 - 1, by omega⟩ := by
  simp [internalRankToTTRank, hk0, hkd]

/-- Left boundary `NeZero` instance for `internalRankToTTRank d rInt 0`. -/
instance instNeZeroInternalRankToTTRankZero (d : ℕ) (rInt : Fin (d - 1) → ℕ) :
    NeZero (internalRankToTTRank d rInt 0) := ⟨by simp⟩

/-- Right boundary `NeZero` instance for `internalRankToTTRank d rInt (Fin.last d)`. -/
instance instNeZeroInternalRankToTTRankLast (d : ℕ) (rInt : Fin (d - 1) → ℕ) :
    NeZero (internalRankToTTRank d rInt (Fin.last d)) := ⟨by simp⟩

/-- Extracts the `(d - 1)` interior bond ranks from a `Fin (d + 1) → ℕ` TT bond-rank profile. -/
def ttRankToInternalRank {d : ℕ} (r : Fin (d + 1) → ℕ) (k : Fin (d - 1)) : ℕ :=
  r ⟨k.1 + 1, by omega⟩

/-- Function-level unfolding of `ttRankToInternalRank`. -/
theorem ttRankToInternalRank_def {d : ℕ} (r : Fin (d + 1) → ℕ) :
    ttRankToInternalRank r = fun k : Fin (d - 1) ↦ r ⟨k.1 + 1, by omega⟩ := by rfl

@[simp, grind =]
theorem ttRankToInternalRank_apply {d : ℕ} (r : Fin (d + 1) → ℕ) (k : Fin (d - 1)) :
    ttRankToInternalRank r k = r ⟨k.1 + 1, by omega⟩ := by rfl

/-- Left-inverse round-trip: extracting interior ranks recovers `rInt`. -/
@[simp]
theorem ttRankToInternalRank_internalRankToTTRank (d : ℕ) (rInt : Fin (d - 1) → ℕ) :
    ttRankToInternalRank (internalRankToTTRank d rInt) = rInt := by
  ext k
  rw [ttRankToInternalRank_apply,
    internalRankToTTRank_interior _ (by dsimp; omega) (by have := k.2; dsimp; omega)]
  rfl

/-- Right-inverse round-trip for padded boundary ranks `r 0 = 1` and `r (Fin.last d) = 1`. -/
theorem internalRankToTTRank_ttRankToInternalRank {d : ℕ} {r : Fin (d + 1) → ℕ}
    (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) :
    internalRankToTTRank d (ttRankToInternalRank r) = r := by
  ext k
  by_cases h0 : k.1 = 0
  · have hk : k = 0 := Fin.ext h0; subst hk; simp [hr0]
  · by_cases hkd : k.1 = d
    · have hk : k = Fin.last d := Fin.ext hkd; subst hk; simp [hrd]
    · rw [internalRankToTTRank_interior _ h0 hkd, ttRankToInternalRank_apply]
      congr 1; exact Fin.ext (by dsimp; omega)

/-- Pointwise monotonicity of `internalRankToTTRank`. -/
theorem internalRankToTTRank_mono {d : ℕ} {r₁ r₂ : Fin (d - 1) → ℕ} (h : r₁ ≤ r₂) :
    internalRankToTTRank d r₁ ≤ internalRankToTTRank d r₂ := by
  intro k
  by_cases h0 : k.1 = 0
  · have hk : k = 0 := Fin.ext h0; subst hk; simp
  · by_cases hkd : k.1 = d
    · have hk : k = Fin.last d := Fin.ext hkd; subst hk; simp
    · simp only [internalRankToTTRank_interior _ h0 hkd]; exact h _

/-- Order embedding equivalence for `internalRankToTTRank` under pointwise order. -/
theorem internalRankToTTRank_le_iff {d : ℕ} {r₁ r₂ : Fin (d - 1) → ℕ} :
    internalRankToTTRank d r₁ ≤ internalRankToTTRank d r₂ ↔ r₁ ≤ r₂ := by
  refine ⟨fun h k ↦ ?_, internalRankToTTRank_mono⟩
  have hk := h ⟨k.1 + 1, by omega⟩
  have h1 : (⟨k.1 + 1, by omega⟩ : Fin (d + 1)).1 ≠ 0 := by dsimp; omega
  have h2 : (⟨k.1 + 1, by omega⟩ : Fin (d + 1)).1 ≠ d := by have := k.2; dsimp; omega
  simpa [internalRankToTTRank_interior _ h1 h2] using hk

/-- **Definition 7 internal minimal-rank characterization**: over a
field `K` (`0 < d`), a nonzero tensor `X` has exact TT-rank `internalRankToTTRank d rInt` iff
`rInt` is the pointwise `IsLeast` minimal tuple among internal rank tuples admitting a TT
decomposition of `X` (clarifying `main.tex:761` $\mathbb{N}^d$ as $\mathbb{N}^{d-1}$). -/
theorem hasTTRank_iff_isLeast_internalRanks {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K]
    (hd : 0 < d) (rInt : Fin (d - 1) → ℕ) {X : ((p : Fin d) → Fin (n p)) → K} (hX : X ≠ 0) :
    TensorTrain.HasTTRank (internalRankToTTRank d rInt) X ↔
      IsLeast {sInt : Fin (d - 1) → ℕ |
        TensorTrain.AdmitsTTWithRanks (internalRankToTTRank d sInt) X} rInt := by
  rw [TensorTrain.hasTTRank_iff_isLeast_admitsTTWithRanks hd hX]
  refine ⟨fun ⟨hadm, hmin⟩ ↦ ⟨hadm, fun sInt hsInt ↦
      internalRankToTTRank_le_iff.mp (hmin hsInt)⟩, fun ⟨hadm, hmin⟩ ↦ ⟨hadm, fun r' hr' ↦ ?_⟩⟩
  have hcan := TensorTrain.hasTTRank_canonicalTTRank_of_ne_zero hX
  have hadm_can : TensorTrain.AdmitsTTWithRanks (TensorTrain.canonicalTTRank X) X :=
    TensorTrain.admitsTTWithRanks_canonicalTTRank_of_ne_zero hd hX
  have hcan_eq : internalRankToTTRank d (ttRankToInternalRank (TensorTrain.canonicalTTRank X)) =
      TensorTrain.canonicalTTRank X :=
    internalRankToTTRank_ttRankToInternalRank
      (TensorTrain.canonicalTTRank_zero_of_ne_zero hX)
      (TensorTrain.canonicalTTRank_last_of_ne_zero hX)
  have hle_can : rInt ≤ ttRankToInternalRank (TensorTrain.canonicalTTRank X) :=
    hmin (by rwa [Set.mem_ofPred_eq, hcan_eq])
  have hcan_le : TensorTrain.canonicalTTRank X ≤ internalRankToTTRank d rInt :=
    TensorTrain.le_of_hasTTRank_of_admitsTTWithRanks hcan hadm
  have hcan_eq_rInt : TensorTrain.canonicalTTRank X = internalRankToTTRank d rInt :=
    le_antisymm hcan_le (by rw [← hcan_eq]; exact internalRankToTTRank_mono hle_can)
  exact hcan_eq_rInt ▸ TensorTrain.le_of_hasTTRank_of_admitsTTWithRanks hcan hr'

/-- Total scalar parameter count of a TT decomposition with uniform physical dimension `m` and
internal bond-rank tuple `rInt : Fin (d - 1) → ℕ`. -/
def ttParameterCount (d m : ℕ) (rInt : Fin (d - 1) → ℕ) : ℕ :=
  ∑ k : Fin d, internalRankToTTRank d rInt k.castSucc * m * internalRankToTTRank d rInt k.succ

/-- Function-level unfolding of `ttParameterCount`. -/
theorem ttParameterCount_def (d m : ℕ) (rInt : Fin (d - 1) → ℕ) :
    ttParameterCount d m rInt =
      ∑ k : Fin d, internalRankToTTRank d rInt k.castSucc * m *
        internalRankToTTRank d rInt k.succ := by rfl

@[simp, grind =]
theorem ttParameterCount_apply (d m : ℕ) (rInt : Fin (d - 1) → ℕ) :
    ttParameterCount d m rInt =
      ∑ k : Fin d, internalRankToTTRank d rInt k.castSucc * m *
        internalRankToTTRank d rInt k.succ := by rfl

/-- Bridge equating `ttParameterCount` with `TensorTrain.storageCount`. -/
theorem ttParameterCount_eq_storageCount (d m : ℕ) (rInt : Fin (d - 1) → ℕ) :
    ttParameterCount d m rInt =
      TensorTrain.storageCount d (fun _ ↦ m) (internalRankToTTRank d rInt) := by
  rw [ttParameterCount_apply, TensorTrain.storageCount_def]

theorem ttParameterCount_zero (m : ℕ) (rInt : Fin 0 → ℕ) : ttParameterCount 0 m rInt = 0 := by
  simp [ttParameterCount]

/-- Exact uniform-rank parameter count `2 * m * r + (d - 2) * m * r ^ 2` for `2 ≤ d`. -/
theorem ttParameterCount_const {d : ℕ} (hd : 2 ≤ d) (m r : ℕ) :
    ttParameterCount d m (fun _ ↦ r) = 2 * m * r + (d - 2) * m * r ^ 2 := by
  classical
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  let f : Fin (d' + 2) → ℕ := fun k ↦
    internalRankToTTRank (d' + 2) (fun _ ↦ r) k.castSucc * m *
      internalRankToTTRank (d' + 2) (fun _ ↦ r) k.succ
  have h0_ne : (0 : Fin (d' + 2)) ≠ Fin.last (d' + 1) := by
    intro h; have := congr_arg Fin.val h; simp at this
  have hf0 : f 0 = m * r := by
    dsimp [f]
    rw [internalRankToTTRank_zero,
      internalRankToTTRank_interior _ (by simp) (by simp)]
    ring
  have hfl : f (Fin.last (d' + 1)) = m * r := by
    dsimp [f]
    rw [internalRankToTTRank_last,
      internalRankToTTRank_interior _ (by simp [Fin.val_castSucc, Fin.val_last])
        (by simp [Fin.val_castSucc, Fin.val_last])]
    ring
  have hfint : ∀ k ∈ (Finset.univ.erase (0 : Fin (d' + 2))).erase (Fin.last (d' + 1)),
      f k = m * r ^ 2 := fun k hk ↦ by
    have hk_ne_l : k ≠ Fin.last (d' + 1) := Finset.ne_of_mem_erase hk
    have hk_ne_0 : k ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    have hkv0 : k.1 ≠ 0 := fun h ↦ hk_ne_0 (Fin.ext h)
    have hkvl : k.1 ≠ d' + 1 := fun h ↦ hk_ne_l (Fin.ext (by simpa [Fin.val_last] using h))
    dsimp [f]
    rw [internalRankToTTRank_interior _ (by simp [Fin.val_castSucc]; omega)
        (by simp [Fin.val_castSucc]; omega),
      internalRankToTTRank_interior _ (by simp [Fin.val_succ])
        (by simp [Fin.val_succ]; omega)]
    ring
  have hcard :
      ((Finset.univ.erase (0 : Fin (d' + 2))).erase (Fin.last (d' + 1))).card = d' := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h0_ne.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  calc ttParameterCount (d' + 2) m (fun _ ↦ r) = ∑ k : Fin (d' + 2), f k := rfl
    _ = f 0 + ∑ k ∈ Finset.univ.erase (0 : Fin (d' + 2)), f k :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
    _ = f 0 + (f (Fin.last (d' + 1)) +
          ∑ k ∈ (Finset.univ.erase (0 : Fin (d' + 2))).erase (Fin.last (d' + 1)), f k) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0_ne.symm, Finset.mem_univ _⟩)]
    _ = m * r + (m * r + d' * (m * r ^ 2)) := by
        rw [hf0, hfl, Finset.sum_congr rfl hfint, Finset.sum_const, hcard, smul_eq_mul]
    _ = 2 * m * r + (d' + 2 - 2) * m * r ^ 2 := by simp; ring

/-- Quadratic-in-rank upper bound `ttParameterCount d m (fun _ ↦ r) ≤ d * m * r ^ 2` (`1 ≤ r`). -/
theorem ttParameterCount_const_le (d m r : ℕ) (hr : 1 ≤ r) :
    ttParameterCount d m (fun _ ↦ r) ≤ d * m * r ^ 2 := by
  rw [ttParameterCount_eq_storageCount]
  refine TensorTrain.storageCount_le_mul_sq (fun _ ↦ le_rfl) fun k ↦ ?_
  by_cases h0 : k.1 = 0
  · have hk : k = 0 := Fin.ext h0; subst hk; simpa using hr
  · by_cases hkd : k.1 = d
    · have hk : k = Fin.last d := Fin.ext hkd; subst hk; simpa using hr
    · simp [internalRankToTTRank_interior _ h0 hkd]

/-- TT parameter compression beats the full `m ^ d` tensor whenever `2 * r + (d - 2) * r ^ 2 <
m ^ (d - 1)` (`2 ≤ d`, `0 < m`). -/
theorem ttParameterCount_const_lt_pow {d m r : ℕ} (hd : 2 ≤ d) (hm : 0 < m)
    (hlt : 2 * r + (d - 2) * r ^ 2 < m ^ (d - 1)) :
    ttParameterCount d m (fun _ ↦ r) < m ^ d := by
  rw [ttParameterCount_const hd m r]
  have h1 : 2 * m * r + (d - 2) * m * r ^ 2 = m * (2 * r + (d - 2) * r ^ 2) := by ring
  have h2 : m ^ d = m * m ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  rw [h1, h2]
  exact Nat.mul_lt_mul_of_pos_left hlt hm

end InternalRankBridge

/-! ### 2. Functional Tensor Train Ansatz, Finite-Dimensional Regression Bridge, and Order-4
Witness -/

section FunctionalTensorTrainAnsatz

/-- Functional tensor-train (FTT) value-function ansatz evaluated on `EuclideanSpace ℝ (Fin d)`.
-/
noncomputable def fttValueAnsatz {d m : ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (Φ : Fin m → ℝ → ℝ)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TensorTrain.fttEval (fun _ ↦ Φ) H x.ofLp

/-- Function-level unfolding of `fttValueAnsatz`. -/
theorem fttValueAnsatz_def {d m : ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (Φ : Fin m → ℝ → ℝ)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) :
    fttValueAnsatz Φ H = fun x ↦ TensorTrain.fttEval (fun _ ↦ Φ) H x.ofLp := by rfl

@[simp, grind =]
theorem fttValueAnsatz_apply {d m : ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (Φ : Fin m → ℝ → ℝ)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fttValueAnsatz Φ H x = TensorTrain.fttEval (fun _ ↦ Φ) H x.ofLp := by rfl

/-- Tensor-product basis expansion of `fttValueAnsatz`. -/
theorem fttValueAnsatz_eq_sum_eval {d m : ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (Φ : Fin m → ℝ → ℝ)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fttValueAnsatz Φ H x =
      ∑ i : Fin d → Fin m, H.eval i * ∏ p : Fin d, Φ (i p) (x.ofLp p) := by
  rw [fttValueAnsatz_apply, TensorTrain.fttEval_eq_sum_eval_mul_prod]

/-- `C^k` smoothness of `fttValueAnsatz Φ H` when each univariate basis function `Φ s` is `C^k`.
-/
theorem contDiff_fttValueAnsatz {d m : ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] {k : WithTop ℕ∞} (Φ : Fin m → ℝ → ℝ)
    (hΦ : ∀ s : Fin m, ContDiff ℝ k (Φ s)) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) :
    ContDiff ℝ k (fttValueAnsatz Φ H) := by
  rw [fttValueAnsatz_def]
  exact TensorTrain.contDiff_fttEval_euclidean (fun _ ↦ Φ) H fun _ s ↦ hΦ s

/-- Linear span of the multivariate tensor-product basis functions
`x ↦ ∏ p : Fin d, Φ (i p) (x p)`. -/
def tensorProductBasisSubmodule (d m : ℕ) (Φ : Fin m → ℝ → ℝ) :
    Submodule ℝ ((Fin d → ℝ) → ℝ) :=
  Submodule.span ℝ
    (Set.range fun (i : Fin d → Fin m) (x : Fin d → ℝ) ↦ ∏ p : Fin d, Φ (i p) (x p))

/-- Definitional unfolding of `tensorProductBasisSubmodule`. -/
theorem tensorProductBasisSubmodule_def (d m : ℕ) (Φ : Fin m → ℝ → ℝ) :
    tensorProductBasisSubmodule d m Φ = Submodule.span ℝ
      (Set.range fun (i : Fin d → Fin m) (x : Fin d → ℝ) ↦ ∏ p : Fin d, Φ (i p) (x p)) := by rfl

/-- Every tensor-product ansatz space `tensorProductBasisSubmodule d m Φ` is finite-dimensional.
-/
instance instFiniteDimensionalTensorProductBasisSubmodule (d m : ℕ) (Φ : Fin m → ℝ → ℝ) :
    FiniteDimensional ℝ (tensorProductBasisSubmodule d m Φ) := by
  rw [tensorProductBasisSubmodule_def]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Every functional tensor-train evaluation `TensorTrain.fttEval (fun _ ↦ Φ) H` lies in
`tensorProductBasisSubmodule d m Φ`. -/
theorem fttEval_mem_tensorProductBasisSubmodule {d m : ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (Φ : Fin m → ℝ → ℝ)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) :
    TensorTrain.fttEval (fun _ ↦ Φ) H ∈ tensorProductBasisSubmodule d m Φ := by
  have hfn : TensorTrain.fttEval (fun _ ↦ Φ) H =
      ∑ i : Fin d → Fin m, H.eval i • fun x : Fin d → ℝ ↦ ∏ p : Fin d, Φ (i p) (x p) := by
    ext x
    rw [TensorTrain.fttEval_eq_sum_eval_mul_prod, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [smul_eq_mul]
  rw [hfn, tensorProductBasisSubmodule_def]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ (H.eval i) (Submodule.subset_span ⟨i, rfl⟩)

/-- Functions in `tensorProductBasisSubmodule d m Φ` are `ContinuousOn` `MixedBox.closedBox d a b`
whenever each univariate basis function `Φ s` is `ContinuousOn` `[a, b]`. -/
theorem continuousOn_of_mem_tensorProductBasisSubmodule {d m : ℕ} {a b : ℝ} {Φ : Fin m → ℝ → ℝ}
    (hΦ : ∀ s : Fin m, ContinuousOn (Φ s) (Icc a b)) {v : (Fin d → ℝ) → ℝ}
    (hv : v ∈ tensorProductBasisSubmodule d m Φ) :
    ContinuousOn v (MixedBox.closedBox d a b) := by
  rw [tensorProductBasisSubmodule_def] at hv
  refine Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ hi ▸ ?_) continuousOn_const
    (fun _ _ _ _ hf hg ↦ hf.add hg) (fun c _ _ hf ↦ continuousOn_const.mul hf) hv
  have hprod : ∀ s : Finset (Fin d),
      ContinuousOn (fun x : Fin d → ℝ ↦ ∏ p ∈ s, Φ (i p) (x p)) (MixedBox.closedBox d a b) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | @insert q s hq ih =>
      have heq : (fun x : Fin d → ℝ ↦ ∏ p ∈ insert q s, Φ (i p) (x p)) =
          fun x ↦ Φ (i q) (x q) * ∏ p ∈ s, Φ (i p) (x p) := by
        ext x; rw [Finset.prod_insert hq]
      rw [heq]
      exact ((hΦ (i q)).comp (continuous_apply q).continuousOn
        fun _ hx ↦ MixedBox.mem_closedBox_iff.mp hx q).mul ih
  exact hprod Finset.univ

/-- **FTT $L^2([a, b]^d) \to L^\infty([a, b]^d)$ backward-regression error bridge**: when value
iterates `vHat k.castSucc` and local regression targets `w k` are represented in a fixed FTT
basis `Φ` (`ContinuousOn` on `[a, b]`), empirical $L^2([a, b]^d)$ regression error
$\varepsilon_{L^2}$ and model approximation error $\varepsilon_{\mathrm{approx}}$ propagate
linearly in $l$ to full $L^\infty([a, b]^d)$ error. -/
theorem ftt_l2_to_linfty_error_propagation {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {d m : ℕ} {a b : ℝ} (hab : a < b) {Φ : Fin m → ℝ → ℝ}
    (hΦ : ∀ s : Fin m, ContinuousOn (Φ s) (Icc a b)) :
    ∃ C_norm : ℝ, 0 < C_norm ∧
      ∀ {L : ℕ} {r_v r_w : Fin L → Fin (d + 1) → ℕ}
        [∀ k, NeZero (r_v k 0)] [∀ k, NeZero (r_v k (Fin.last d))]
        [∀ k, NeZero (r_w k 0)] [∀ k, NeZero (r_w k (Fin.last d))]
        {f : ℝ → (Fin d → ℝ) → (Fin d → ℝ)}
        {g : ℝ → (Fin d → ℝ) → (U →L[ℝ] (Fin d → ℝ))} {c : ℝ → (Fin d → ℝ) → ℝ}
        {R : ℝ → (U →L[ℝ] U)} {c_T : (Fin d → ℝ) → ℝ} {τ T ε_L2 ε_approx : ℝ}
        {vHat : Fin (L + 1) → (Fin d → ℝ) → ℝ}
        (H_v : ∀ k : Fin L, TensorTrain.TTDecomposition d (fun _ ↦ m) (r_v k) ℝ)
        (H_w : ∀ k : Fin L, TensorTrain.TTDecomposition d (fun _ ↦ m) (r_w k) ℝ),
        0 ≤ τ → (L : ℝ) * τ = T →
        ContinuousOn (Function.uncurry c) (Icc 0 T ×ˢ MixedBox.closedBox d a b) →
        ContinuousOn R (Icc 0 T) →
        (∀ s ∈ Icc 0 T, ∀ z ∈ MixedBox.closedBox d a b, 0 ≤ c s z) →
        (∀ s ∈ Icc 0 T, ∀ v : U, 0 ≤ ⟪v, R s v⟫_ℝ) →
        BddBelow (c_T '' MixedBox.closedBox d a b) →
        (∀ ⦃t₀ t₁ : ℝ⦄, 0 ≤ t₀ → t₀ ≤ t₁ → t₁ ≤ T → ∀ z ∈ MixedBox.closedBox d a b,
          ∃ u y, IsAdmissibleControlTrajOn f g (MixedBox.closedBox d a b) t₀ t₁ z u y) →
        (∀ s ∈ Icc 0 T,
          AEStronglyMeasurable (optimalValueFun f g (MixedBox.closedBox d a b) c R c_T T s)
            (volume.restrict (MixedBox.closedBox d a b))) →
        (∀ x ∈ MixedBox.closedBox d a b, vHat (Fin.last L) x = c_T x) →
        (∀ k : Fin L, vHat k.castSucc = TensorTrain.fttEval (fun _ ↦ Φ) (H_v k)) →
        (∀ k : Fin L, Real.sqrt (∫ x in MixedBox.closedBox d a b,
          (vHat k.castSucc x - TensorTrain.fttEval (fun _ ↦ Φ) (H_w k) x) ^ 2) ≤ ε_L2) →
        (∀ k : Fin L, ∀ x ∈ MixedBox.closedBox d a b,
          |TensorTrain.fttEval (fun _ ↦ Φ) (H_w k) x -
            localBellmanValue f g (MixedBox.closedBox d a b) c R (vHat k.succ)
              ((k.castSucc : ℝ) * τ) ((k.succ : ℝ) * τ) x| ≤ ε_approx) →
        ∀ (l : ℕ) (hl : l ≤ L),
          (∀ x ∈ MixedBox.closedBox d a b,
            |vHat ⟨L - l, by omega⟩ x -
              optimalValueFun f g (MixedBox.closedBox d a b)
                c R c_T T (T - (l : ℝ) * τ) x| ≤
              (l : ℝ) * (C_norm * ε_L2 + ε_approx)) ∧
          eLpNorm (fun x ↦ vHat ⟨L - l, by omega⟩ x -
            optimalValueFun f g (MixedBox.closedBox d a b) c R c_T
              T (T - (l : ℝ) * τ) x) ⊤ (volume.restrict (MixedBox.closedBox d a b)) ≤
            ENNReal.ofReal ((l : ℝ) * (C_norm * ε_L2 + ε_approx)) := by
  obtain ⟨C_norm, hC_pos, hprop⟩ :=
    exists_eLpNorm_top_sub_optimalValueFun_closedBox_le_of_l2 (U := U) hab
      (tensorProductBasisSubmodule d m Φ)
      (fun _ hv ↦ continuousOn_of_mem_tensorProductBasisSubmodule hΦ hv)
  refine ⟨C_norm, hC_pos,
    fun H_v H_w hτ hLτ hc hR hcnn hRpsd hcT hreach hm hvL hv_eq hL2 ha ↦ ?_⟩
  exact hprop (w := fun k ↦ TensorTrain.fttEval (fun _ ↦ Φ) (H_w k)) hτ hLτ hc hR hcnn
    hRpsd hcT hreach hm hvL
    (fun k ↦ hv_eq k ▸ fttEval_mem_tensorProductBasisSubmodule Φ (H_v k))
    (fun k ↦ fttEval_mem_tensorProductBasisSubmodule Φ (H_w k)) hL2 ha

private lemma eval_eqRec_ranks {d : ℕ} {n : Fin d → ℕ} {r r' : Fin (d + 1) → ℕ} {R : Type*}
    [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    [NeZero (r' 0)] [NeZero (r' (Fin.last d))]
    (h : r = r') (T : TensorTrain.TTDecomposition d n r R) (i : (q : Fin d) → Fin (n q)) :
    (h ▸ T).eval i = T.eval i := by
  subst h; rfl

/-- Concrete order-4 (`d = 4`, `m = 3`, uniform bond rank `r = 2`) tensor-train contraction
witness matching Figures 1 and 2: achieves
strict storage compression (`36 < 81`) while representing `1 + x₀ x₁ x₂ x₃`. -/
theorem orderFourTTContraction_witness :
    ∃ (Φ : Fin 3 → ℝ → ℝ)
      (H : TensorTrain.TTDecomposition 4 (fun _ ↦ 3) (internalRankToTTRank 4 (fun _ ↦ 2)) ℝ),
      ttParameterCount 4 3 (fun _ ↦ 2) = 36 ∧
      ttParameterCount 4 3 (fun _ ↦ 2) < 3 ^ 4 ∧
      (∀ s : Fin 3, ContDiff ℝ 2 (Φ s)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 4),
        fttValueAnsatz Φ H x = 1 + x.ofLp 0 * x.ofLp 1 * x.ofLp 2 * x.ofLp 3) := by
  let Φ : Fin 3 → ℝ → ℝ := fun s t ↦ if s = 0 then 1 else if s = 1 then t else t ^ 2
  let rSum : Fin 5 → ℕ := TensorTrain.sumRank (fun _ ↦ 1) (fun _ ↦ 1)
  have hr_eq : rSum = internalRankToTTRank 4 (fun _ ↦ 2) := by
    ext k; fin_cases k <;> simp [rSum, TensorTrain.sumRank_def, internalRankToTTRank]
  let H0 : TensorTrain.TTDecomposition 4 (fun _ ↦ 3) rSum ℝ :=
    (TensorTrain.TTDecomposition.ofOuterProd fun _ (s : Fin 3) ↦ if s = 0 then (1 : ℝ) else 0).add
      (TensorTrain.TTDecomposition.ofOuterProd fun _ (s : Fin 3) ↦
        if s = 1 then (1 : ℝ) else 0) rfl rfl rfl rfl
  let H : TensorTrain.TTDecomposition 4 (fun _ ↦ 3) (internalRankToTTRank 4 (fun _ ↦ 2)) ℝ :=
    hr_eq ▸ H0
  have hcount : ttParameterCount 4 3 (fun _ ↦ 2) = 36 := by
    rw [ttParameterCount_const (by decide) 3 2]; norm_num
  have hΦ : ∀ s : Fin 3, ContDiff ℝ 2 (Φ s) := fun s ↦ by
    fin_cases s
    · change ContDiff ℝ 2 (Φ 0)
      have : Φ 0 = fun _ : ℝ ↦ (1 : ℝ) := by ext t; simp [Φ]
      rw [this]; exact contDiff_const
    · change ContDiff ℝ 2 (Φ 1)
      have : Φ 1 = id := by ext t; simp [Φ]
      rw [this]; exact contDiff_id
    · change ContDiff ℝ 2 (Φ 2)
      have : Φ 2 = fun t : ℝ ↦ t ^ 2 := by ext t; simp [Φ]
      rw [this]; exact ContDiff.pow contDiff_id 2
  refine ⟨Φ, H, hcount, by omega, hΦ, fun x ↦ ?_⟩
  rw [fttValueAnsatz_eq_sum_eval]
  have heval_H : ∀ i : Fin 4 → Fin 3, H.eval i =
      (∏ p : Fin 4, if i p = 0 then (1 : ℝ) else 0) +
        ∏ p : Fin 4, if i p = 1 then (1 : ℝ) else 0 := fun i ↦ by
    have hcongr : H.eval i = H0.eval i := eval_eqRec_ranks hr_eq H0 i
    rw [hcongr, TensorTrain.TTDecomposition.eval_add _ _ rfl rfl rfl rfl (by decide),
      TensorTrain.TTDecomposition.eval_ofOuterProd, TensorTrain.TTDecomposition.eval_ofOuterProd]
    simp [Matrix.outerProd_apply]
  simp_rw [heval_H, add_mul, Finset.sum_add_distrib, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun p s ↦ (if s = 0 then (1 : ℝ) else 0) * Φ s (x.ofLp p),
    ← Fintype.prod_sum fun p s ↦ (if s = 1 then (1 : ℝ) else 0) * Φ s (x.ofLp p)]
  simp only [Fin.sum_univ_three, Fin.prod_univ_four, Fin.isValue, ite_mul, one_mul, zero_mul,
    Fin.reduceEq, ↓reduceIte, add_zero, zero_add, Φ]

end FunctionalTensorTrainAnsatz

end Papers.arxiv_2104_06108
