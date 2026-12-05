module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Olaf Steinbach, Carolina Urzúa-Torres, and Marco Zank, "Towards coercive boundary element methods
for the wave equation", arXiv:2106.01646 (v1), https://arxiv.org/abs/2106.01646. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2106_01646.NeumannDirichletBasis
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Spectral Sobolev Scale `H^s(0, T)`, `H^1(0, T)` Bridge, and Frequency-Split Lemma

Constructs the spectral Sobolev spaces `H^s(0, T)` and `H^s(\Sigma)` (`s ≥ 0`) via the Neumann
cosine basis of `L^2(0, T)`, identifies `H^1(0, T)` isometrically with
`TauCeti.W1p volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2` with embeddings of `H^1_{0,}` and `H^1_{,0}`,
and proves the frequency-split lemma and `O(k^{-1})` Fourier-decay criterion under standard
axioms.

## Main declarations

* `neumannSobolevWeight`, `neumannInvWeightCLM`, `HsInterval`, `HsSigma`.
* `H1Interval`, `h1IntervalOfConstAddVolterraL2`, `h1LeftZeroToH1Interval`,
  `h1RightZeroToH1Interval`, `h1IntervalEquivHsOne`.
* `exists_split_hsInterval`, `mem_hsInterval_of_fourier_bound`.

## Source correspondence & errata

* `paper.tex`, Section 5. Errata: none.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Real InnerProductSpace Interval Topology

namespace Papers.arxiv_2106_01646

/-! ### 1. Spectral Sobolev Weights and Diagonal Multipliers -/

/-- Spectral Sobolev weight `(1 + (k \pi / T)^2)^{s/2}` for the `k`-th Neumann cosine mode. -/
def neumannSobolevWeight (T s : ℝ) (k : ℕ) : ℝ := (1 + (neumannFreq T k) ^ 2) ^ (s / 2)

/-- Definitional expansion of `neumannSobolevWeight`. -/
theorem neumannSobolevWeight_def (T s : ℝ) (k : ℕ) :
    neumannSobolevWeight T s k = (1 + (neumannFreq T k) ^ 2) ^ (s / 2) := by rfl

/-- Positivity of `neumannSobolevWeight T s k`. -/
theorem neumannSobolevWeight_pos (T s : ℝ) (k : ℕ) : 0 < neumannSobolevWeight T s k :=
  Real.rpow_pos_of_pos (by positivity) _

/-- Lower bound `1 ≤ neumannSobolevWeight T s k` for `s ≥ 0`. -/
theorem one_le_neumannSobolevWeight (T : ℝ) {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    1 ≤ neumannSobolevWeight T s k :=
  Real.one_le_rpow (by linarith [sq_nonneg (neumannFreq T k)]) (by linarith)

/-- At frequency index `k = 0`, `neumannSobolevWeight T s 0 = 1`. -/
@[simp] theorem neumannSobolevWeight_zero_freq (T s : ℝ) : neumannSobolevWeight T s 0 = 1 := by
  simp [neumannSobolevWeight_def]

/-- At Sobolev order `s = 0`, `neumannSobolevWeight T 0 k = 1`. -/
@[simp] theorem neumannSobolevWeight_zero_exp (T : ℝ) (k : ℕ) :
    neumannSobolevWeight T 0 k = 1 := by
  simp [neumannSobolevWeight_def]

private lemma neumannSobolevWeight_sq (T s : ℝ) (k : ℕ) :
    (neumannSobolevWeight T s k) ^ 2 = (1 + (neumannFreq T k) ^ 2) ^ s := by
  rw [neumannSobolevWeight_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

private lemma neumannSobolevWeight_mono (T : ℝ) {s₁ s₂ : ℝ} (h12 : s₁ ≤ s₂) (k : ℕ) :
    neumannSobolevWeight T s₁ k ≤ neumannSobolevWeight T s₂ k :=
  Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg (neumannFreq T k)]) (by linarith)

private lemma neumannSobolevWeight_add (T s₁ s₂ : ℝ) (k : ℕ) :
    neumannSobolevWeight T (s₁ + s₂) k =
      neumannSobolevWeight T s₁ k * neumannSobolevWeight T s₂ k := by
  simp only [neumannSobolevWeight_def, add_div,
    Real.rpow_add (by positivity : (0 : ℝ) < 1 + (neumannFreq T k) ^ 2)]

private lemma lp_sq_summable (x : lp (fun _ : ℕ ↦ ℝ) 2) : Summable (fun k : ℕ ↦ (x k) ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    Memℓp.summable (by norm_num) (lp.memℓp x)

private lemma lp_norm_sq_eq_tsum (y : lp (fun _ : ℕ ↦ ℝ) 2) : ‖y‖ ^ 2 = ∑' k : ℕ, (y k) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  exact tsum_congr fun k ↦ by simp only [RCLike.inner_apply, conj_trivial, sq]

private lemma hasSum_sq_hilbertBasis_repr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : HilbertBasis ℕ ℝ E) (u : E) :
    HasSum (fun k : ℕ ↦ (b.repr u k) ^ 2) (‖u‖ ^ 2) := by
  rw [(lp_sq_summable (b.repr u)).hasSum_iff, ← lp_norm_sq_eq_tsum (b.repr u), b.repr.norm_map]

private lemma mul_sq_le_sq {w C x : ℝ} (hw : |w| ≤ C) : (w * x) ^ 2 ≤ C ^ 2 * x ^ 2 := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith [hw, abs_nonneg w, sq_abs w]) (sq_nonneg x)

private def lpDiagCLM (w : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ k, |w k| ≤ C) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  have hsum (x : lp (fun _ : ℕ ↦ ℝ) 2) : Summable (fun k : ℕ ↦ (w k * x k) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ mul_sq_le_sq (hw k))
      ((lp_sq_summable x).mul_left (C ^ 2))
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k ↦ w k * x k, by
        change Memℓp (fun k ↦ w k * x k) 2; rw [memℓp_gen_iff (by norm_num)]
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hsum x⟩
      map_add' := fun x y ↦ by ext k; exact mul_add (w k) (x k) (y k)
      map_smul' := fun c x ↦ by ext k; exact mul_left_comm (w k) c (x k) }
    C fun x ↦ (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg x))
      two_ne_zero).mp <| by
      rw [mul_pow, lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum, ← tsum_mul_left]
      exact Summable.tsum_le_tsum (fun k ↦ mul_sq_le_sq (hw k)) (hsum x)
        ((lp_sq_summable x).mul_left (C ^ 2))

private def neumannDiagCLM {T : ℝ} (hT : 0 < T) (w : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ k, |w k| ≤ C) : L2Interval T →L[ℝ] L2Interval T :=
  (neumannCosBasis hT).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    lpDiagCLM w C hC hw ∘L
    (neumannCosBasis hT).repr.toContinuousLinearEquiv.toContinuousLinearMap

private lemma neumannCosBasis_repr_neumannDiagCLM {T : ℝ} (hT : 0 < T) (w : ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ k, |w k| ≤ C) (u : L2Interval T) (k : ℕ) :
    (neumannCosBasis hT).repr (neumannDiagCLM hT w C hC hw u) k =
      w k * (neumannCosBasis hT).repr u k := by simp [neumannDiagCLM, lpDiagCLM]

private lemma norm_neumannDiagCLM_le {T : ℝ} (hT : 0 < T) (w : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ k, |w k| ≤ C) (u : L2Interval T) : ‖neumannDiagCLM hT w C hC hw u‖ ≤ C * ‖u‖ := by
  have hnorm : ‖lpDiagCLM w C hC hw ((neumannCosBasis hT).repr u)‖ ≤
      C * ‖(neumannCosBasis hT).repr u‖ :=
    (ContinuousLinearMap.le_opNorm (lpDiagCLM w C hC hw) _).trans (mul_le_mul_of_nonneg_right
      (by rw [lpDiagCLM]; exact LinearMap.mkContinuous_norm_le _ hC _) (norm_nonneg _))
  simpa only [neumannDiagCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map] using hnorm

/-- Inverse spectral Sobolev multiplier `(1 - \partial_t^2)^{-s/2}` in the Neumann cosine basis
on `L^2(0, T)`. -/
def neumannInvWeightCLM {T : ℝ} (hT : 0 < T) {s : ℝ} (hs : 0 ≤ s) :
    L2Interval T →L[ℝ] L2Interval T :=
  neumannDiagCLM hT (fun k ↦ (neumannSobolevWeight T s k)⁻¹) 1 zero_le_one fun k ↦ by
    rw [abs_of_pos (inv_pos.mpr (neumannSobolevWeight_pos T s k))]
    exact inv_le_one_of_one_le₀ (one_le_neumannSobolevWeight T hs k)

@[simp] theorem neumannCosBasis_repr_neumannInvWeightCLM {T : ℝ} (hT : 0 < T) {s : ℝ}
    (hs : 0 ≤ s) (u : L2Interval T) (k : ℕ) :
    (neumannCosBasis hT).repr (neumannInvWeightCLM hT hs u) k =
      (neumannSobolevWeight T s k)⁻¹ * (neumannCosBasis hT).repr u k :=
  neumannCosBasis_repr_neumannDiagCLM hT _ _ _ _ u k

/-- Injectivity of `neumannInvWeightCLM hT hs`. -/
theorem neumannInvWeightCLM_injective {T : ℝ} (hT : 0 < T) {s : ℝ} (hs : 0 ≤ s) :
    Function.Injective (neumannInvWeightCLM hT hs) := by
  intro u v huv; apply (neumannCosBasis hT).repr.injective; ext k
  have hk := congr_arg (fun x ↦ (neumannCosBasis hT).repr x k) huv
  rw [neumannCosBasis_repr_neumannInvWeightCLM, neumannCosBasis_repr_neumannInvWeightCLM] at hk
  exact mul_left_cancel₀ (inv_ne_zero (neumannSobolevWeight_pos T s k).ne') hk

/-- Self-adjointness of `neumannInvWeightCLM hT hs` in `L^2(0, T)`. -/
theorem inner_neumannInvWeightCLM {T : ℝ} (hT : 0 < T) {s : ℝ} (hs : 0 ≤ s) (u v : L2Interval T) :
    ⟪neumannInvWeightCLM hT hs u, v⟫_ℝ = ⟪u, neumannInvWeightCLM hT hs v⟫_ℝ := by
  rw [← (neumannCosBasis hT).repr.inner_map_map, ← (neumannCosBasis hT).repr.inner_map_map,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr fun k ↦ by
    simp only [RCLike.inner_apply, conj_trivial, neumannCosBasis_repr_neumannInvWeightCLM]; ring

/-- Density of the range of `neumannInvWeightCLM hT hs` in `L^2(0, T)`. -/
theorem denseRange_neumannInvWeightCLM {T : ℝ} (hT : 0 < T) {s : ℝ} (hs : 0 ≤ s) :
    DenseRange (neumannInvWeightCLM hT hs) := by
  change Dense ((LinearMap.range (neumannInvWeightCLM hT hs).toLinearMap :
    Submodule ℝ (L2Interval T)) : Set (L2Interval T))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro v hv
  have hv0 : neumannInvWeightCLM hT hs v = 0 := ext_inner_left ℝ fun u ↦ by
    have h0 : ⟪neumannInvWeightCLM hT hs u, v⟫_ℝ = 0 := hv (neumannInvWeightCLM hT hs u) ⟨u, rfl⟩
    rw [inner_neumannInvWeightCLM hT hs u v] at h0; rwa [inner_zero_right]
  exact neumannInvWeightCLM_injective hT hs (by rw [hv0, map_zero])

private lemma norm_neumannInvWeightCLM_le {T : ℝ} (hT : 0 < T) {s : ℝ} (hs : 0 ≤ s)
    (u : L2Interval T) : ‖neumannInvWeightCLM hT hs u‖ ≤ ‖u‖ :=
  (norm_neumannDiagCLM_le hT _ 1 zero_le_one _ u).trans_eq (one_mul _)

private lemma neumannInvWeightCLM_zero_apply {T : ℝ} (hT : 0 < T) (u : L2Interval T) :
    neumannInvWeightCLM hT le_rfl u = u := by
  apply (neumannCosBasis hT).repr.injective; ext k; simp

/-! ### 2. Spectral Sobolev Spaces `H^s(0, T)` and `H^s(\Sigma)` -/

/-- Spectral Sobolev space `H^s(0, T)` (`s ≥ 0`) defined by `u ∈ L^2(0, T)` with finite weighted
Neumann cosine norm `∑' k, (1 + (k \pi / T)^2)^s \langle c_k^N, u \rangle^2`. -/
@[ext]
structure HsInterval {T : ℝ} (hT : 0 < T) (s : ℝ) (hs : 0 ≤ s) : Type where
  /-- Underlying `L^2(0, T)` function. -/
  val : L2Interval T
  /-- Spectral representative in `L^2(0, T)`. -/
  sobolevVal : L2Interval T
  /-- Spectral characterization `u = (1 - \partial_t^2)^{-s/2} (\mathrm{sobolevVal})`. -/
  val_eq : val = neumannInvWeightCLM hT hs sobolevVal

section HsIntervalInstances

variable {T : ℝ} {hT : 0 < T} {s : ℝ} {hs : 0 ≤ s}

theorem HsInterval.sobolevVal_injective :
    Function.Injective (fun u : HsInterval hT s hs ↦ u.sobolevVal) := fun u v h ↦
  HsInterval.ext
    (u.val_eq.trans (congr_arg (neumannInvWeightCLM hT hs) h) |>.trans v.val_eq.symm) h

theorem HsInterval.ext_val {u v : HsInterval hT s hs} (h : u.val = v.val) : u = v :=
  HsInterval.ext h (neumannInvWeightCLM_injective hT hs (u.val_eq.symm.trans (h.trans v.val_eq)))

instance : Add (HsInterval hT s hs) :=
  ⟨fun u v ↦ ⟨u.val + v.val, u.sobolevVal + v.sobolevVal, by rw [map_add, u.val_eq, v.val_eq]⟩⟩
instance : Zero (HsInterval hT s hs) := ⟨⟨0, 0, by simp⟩⟩
instance : Neg (HsInterval hT s hs) :=
  ⟨fun u ↦ ⟨-u.val, -u.sobolevVal, by rw [map_neg, u.val_eq]⟩⟩
instance : Sub (HsInterval hT s hs) :=
  ⟨fun u v ↦ ⟨u.val - v.val, u.sobolevVal - v.sobolevVal, by rw [map_sub, u.val_eq, v.val_eq]⟩⟩
instance : SMul ℕ (HsInterval hT s hs) :=
  ⟨fun n u ↦ ⟨n • u.val, n • u.sobolevVal, by rw [map_nsmul, u.val_eq]⟩⟩
instance : SMul ℤ (HsInterval hT s hs) :=
  ⟨fun n u ↦ ⟨n • u.val, n • u.sobolevVal, by rw [map_zsmul, u.val_eq]⟩⟩
instance : SMul ℝ (HsInterval hT s hs) :=
  ⟨fun c u ↦ ⟨c • u.val, c • u.sobolevVal, by rw [map_smul, u.val_eq]⟩⟩

@[simp] theorem HsInterval.val_add (u v : HsInterval hT s hs) : (u + v).val = u.val + v.val := rfl
@[simp] theorem HsInterval.val_smul (c : ℝ) (u : HsInterval hT s hs) :
    (c • u).val = c • u.val := rfl

instance : AddCommGroup (HsInterval hT s hs) :=
  (HsInterval.sobolevVal_injective (hT := hT) (s := s) (hs := hs)).addCommGroup _
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ (HsInterval hT s hs) :=
  (HsInterval.sobolevVal_injective (hT := hT) (s := s) (hs := hs)).module ℝ
    { toFun := fun u ↦ u.sobolevVal, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

instance : NormedAddCommGroup (HsInterval hT s hs) :=
  NormedAddCommGroup.induced (HsInterval hT s hs) (L2Interval T)
    ({ toFun := fun u ↦ u.sobolevVal, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      HsInterval hT s hs →ₗ[ℝ] L2Interval T)
    (HsInterval.sobolevVal_injective (hT := hT) (s := s) (hs := hs))

instance : InnerProductSpace ℝ (HsInterval hT s hs) where
  norm_smul_le c u := norm_smul_le c u.sobolevVal
  inner u v := ⟪u.sobolevVal, v.sobolevVal⟫_ℝ
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner u.sobolevVal
  conj_inner_symm _ _ := inner_conj_symm _ _
  add_left u v w := inner_add_left u.sobolevVal v.sobolevVal w.sobolevVal
  smul_left u v c := inner_smul_left u.sobolevVal v.sobolevVal c

@[simp] theorem HsInterval.inner_eq (u v : HsInterval hT s hs) :
    ⟪u, v⟫_ℝ = ⟪u.sobolevVal, v.sobolevVal⟫_ℝ := rfl

/-- Isometric isomorphism `H^s(0, T) \simeq_{li} L^2(0, T)` mapping `u` to `u.sobolevVal`. -/
def HsInterval.sobolevIso : HsInterval hT s hs ≃ₗᵢ[ℝ] L2Interval T where
  toFun u := u.sobolevVal
  invFun f := ⟨neumannInvWeightCLM hT hs f, f, rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := HsInterval.ext u.val_eq.symm rfl
  right_inv _ := rfl
  norm_map' _ := rfl

instance : CompleteSpace (HsInterval hT s hs) :=
  (HsInterval.sobolevIso (hT := hT) (s := s) (hs := hs)).toIsometryEquiv.completeSpace

@[simp] theorem HsInterval.norm_eq (u : HsInterval hT s hs) : ‖u‖ = ‖u.sobolevVal‖ := rfl

@[simp] theorem HsInterval.sobolevIso_apply (u : HsInterval hT s hs) :
    HsInterval.sobolevIso (hT := hT) (s := s) (hs := hs) u = u.sobolevVal := by
  rw [HsInterval.sobolevIso]; rfl

/-- Continuous inclusion `H^s(0, T) \hookrightarrow L^2(0, T)`. -/
def HsInterval.coeL2 : HsInterval hT s hs →L[ℝ] L2Interval T :=
  (neumannInvWeightCLM hT hs).comp (HsInterval.sobolevIso
    (hT := hT) (s := s) (hs := hs)).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem HsInterval.coeL2_apply (u : HsInterval hT s hs) : HsInterval.coeL2 u = u.val := by
  rw [HsInterval.coeL2]; simp [u.val_eq]

/-- Contractive `L^2(0, T)` bound `‖u.val‖ ≤ ‖u‖` for `u ∈ H^s(0, T)`. -/
theorem HsInterval.norm_coeL2_le (u : HsInterval hT s hs) : ‖u.val‖ ≤ ‖u‖ := by
  rw [u.val_eq, HsInterval.norm_eq]; exact norm_neumannInvWeightCLM_le hT hs u.sobolevVal

/-- Spectral formula for the `H^s(0, T)` norm squared. -/
theorem HsInterval.norm_sq_eq_tsum (u : HsInterval hT s hs) :
    ‖u‖ ^ 2 = ∑' k : ℕ,
      (1 + neumannFreq T k ^ 2) ^ s * ((neumannCosBasis hT).repr u.val k) ^ 2 := by
  rw [HsInterval.norm_eq,
    (hasSum_sq_hilbertBasis_repr (neumannCosBasis hT) u.sobolevVal).tsum_eq.symm]
  refine tsum_congr fun k ↦ ?_
  rw [u.val_eq, neumannCosBasis_repr_neumannInvWeightCLM, mul_pow, inv_pow,
    neumannSobolevWeight_sq]
  field_simp [(Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 1 + neumannFreq T k ^ 2) s).ne']

/-- Isometric identification `H^0(0, T) \simeq_{li} L^2(0, T)`. -/
def HsInterval.toL2Iso {T : ℝ} (hT : 0 < T) : HsInterval hT 0 le_rfl ≃ₗᵢ[ℝ] L2Interval T where
  toFun u := u.val
  invFun f := ⟨f, f, (neumannInvWeightCLM_zero_apply hT f).symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := HsInterval.ext_val rfl
  right_inv _ := rfl
  norm_map' u := by
    change ‖u.val‖ = ‖u‖; rw [HsInterval.norm_eq, u.val_eq, neumannInvWeightCLM_zero_apply]

@[simp] theorem HsInterval.toL2Iso_apply {T : ℝ} (hT : 0 < T) (u : HsInterval hT 0 le_rfl) :
    HsInterval.toL2Iso hT u = u.val := by rw [HsInterval.toL2Iso]; rfl

/-- Continuous monotone embedding `H^{s_2}(0, T) \hookrightarrow H^{s_1}(0, T)` for
`s_1 ≤ s_2`. -/
def HsInterval.mono {T : ℝ} (hT : 0 < T) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (h12 : s₁ ≤ s₂) : HsInterval hT s₂ hs₂ →L[ℝ] HsInterval hT s₁ hs₁ :=
  let ratio : ℕ → ℝ := fun k ↦ neumannSobolevWeight T s₁ k / neumannSobolevWeight T s₂ k
  have hratio : ∀ k, |ratio k| ≤ 1 := fun k ↦ by
    have hpos := neumannSobolevWeight_pos T s₂ k
    rw [abs_of_pos (div_pos (neumannSobolevWeight_pos T s₁ k) hpos)]
    exact (div_le_one hpos).mpr (neumannSobolevWeight_mono T h12 k)
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u.val, neumannDiagCLM hT ratio 1 zero_le_one hratio u.sobolevVal, by
        apply (neumannCosBasis hT).repr.injective; ext k
        simp only [u.val_eq, neumannCosBasis_repr_neumannInvWeightCLM,
          neumannCosBasis_repr_neumannDiagCLM, ratio]
        field_simp [(neumannSobolevWeight_pos T s₁ k).ne',
          (neumannSobolevWeight_pos T s₂ k).ne']⟩
      map_add' := fun _ _ ↦ HsInterval.ext_val rfl
      map_smul' := fun _ _ ↦ HsInterval.ext_val rfl }
    1 fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact norm_neumannDiagCLM_le hT ratio 1 zero_le_one hratio u.sobolevVal

@[simp] theorem HsInterval.mono_val {T : ℝ} (hT : 0 < T) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁)
    (hs₂ : 0 ≤ s₂) (h12 : s₁ ≤ s₂) (u : HsInterval hT s₂ hs₂) :
    (HsInterval.mono hT hs₁ hs₂ h12 u).val = u.val := by
  rw [HsInterval.mono, LinearMap.mkContinuous_apply]; rfl

/-- Contractive norm bound `‖HsInterval.mono hT hs₁ hs₂ h12 u‖ ≤ ‖u‖`. -/
theorem HsInterval.norm_mono_le {T : ℝ} (hT : 0 < T) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (h12 : s₁ ≤ s₂) (u : HsInterval hT s₂ hs₂) : ‖HsInterval.mono hT hs₁ hs₂ h12 u‖ ≤ ‖u‖ := by
  change ‖neumannDiagCLM hT _ 1 zero_le_one _ u.sobolevVal‖ ≤ ‖u.sobolevVal‖
  simpa only [one_mul] using norm_neumannDiagCLM_le hT _ 1 zero_le_one _ u.sobolevVal

end HsIntervalInstances

/-- Lateral boundary Sobolev space `H^s(\Sigma) = H^s(0, T) \times H^s(0, T)` (`s ≥ 0`)
endowed with the Hilbertian product norm. -/
abbrev HsSigma {T : ℝ} (hT : 0 < T) (s : ℝ) (hs : 0 ≤ s) : Type :=
  WithLp 2 (HsInterval hT s hs × HsInterval hT s hs)

private def lp2ProdMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →L[ℝ] F) :
    WithLp 2 (E × E) →L[ℝ] WithLp 2 (F × F) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ F F).symm.toContinuousLinearMap ∘L (f.prodMap f) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ E E).toContinuousLinearMap

private lemma norm_lp2ProdMap_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →L[ℝ] F) (hf : ∀ u, ‖f u‖ ≤ ‖u‖)
    (x : WithLp 2 (E × E)) : ‖lp2ProdMap f x‖ ≤ ‖x‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp <| by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hf _) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hf _) 2)

/-- Continuous inclusion `H^s(\Sigma) \hookrightarrow L^2(\Sigma)`. -/
def HsSigma.coeL2 {T : ℝ} {hT : 0 < T} {s : ℝ} {hs : 0 ≤ s} : HsSigma hT s hs →L[ℝ] L2Sigma T :=
  lp2ProdMap HsInterval.coeL2

@[simp] theorem HsSigma.coeL2_fst {T : ℝ} {hT : 0 < T} {s : ℝ} {hs : 0 ≤ s}
    (u : HsSigma hT s hs) : WithLp.fst (HsSigma.coeL2 u) = (WithLp.fst u).val := by
  rw [HsSigma.coeL2, lp2ProdMap]; exact HsInterval.coeL2_apply (WithLp.fst u)

@[simp] theorem HsSigma.coeL2_snd {T : ℝ} {hT : 0 < T} {s : ℝ} {hs : 0 ≤ s}
    (u : HsSigma hT s hs) : WithLp.snd (HsSigma.coeL2 u) = (WithLp.snd u).val := by
  rw [HsSigma.coeL2, lp2ProdMap]; exact HsInterval.coeL2_apply (WithLp.snd u)

/-- Contractive `L^2(\Sigma)` bound `‖HsSigma.coeL2 u‖ ≤ ‖u‖`. -/
theorem HsSigma.norm_coeL2_le {T : ℝ} {hT : 0 < T} {s : ℝ} {hs : 0 ≤ s} (u : HsSigma hT s hs) :
    ‖HsSigma.coeL2 u‖ ≤ ‖u‖ :=
  norm_lp2ProdMap_le HsInterval.coeL2
    (fun x ↦ (HsInterval.coeL2_apply x).symm ▸ x.norm_coeL2_le) u

/-- Isometric identification `H^0(\Sigma) \simeq_{li} L^2(\Sigma)`. -/
def HsSigma.toL2Iso {T : ℝ} (hT : 0 < T) : HsSigma hT 0 le_rfl ≃ₗᵢ[ℝ] L2Sigma T :=
  LinearIsometryEquiv.withLpProdCongr 2 (HsInterval.toL2Iso hT) (HsInterval.toL2Iso hT)

@[simp] theorem HsSigma.toL2Iso_fst {T : ℝ} (hT : 0 < T) (u : HsSigma hT 0 le_rfl) :
    WithLp.fst (HsSigma.toL2Iso hT u) = (WithLp.fst u).val := by
  rw [HsSigma.toL2Iso]; exact HsInterval.toL2Iso_apply hT (WithLp.fst u)

@[simp] theorem HsSigma.toL2Iso_snd {T : ℝ} (hT : 0 < T) (u : HsSigma hT 0 le_rfl) :
    WithLp.snd (HsSigma.toL2Iso hT u) = (WithLp.snd u).val := by
  rw [HsSigma.toL2Iso]; exact HsInterval.toL2Iso_apply hT (WithLp.snd u)

/-- Continuous monotone embedding `H^{s_2}(\Sigma) \hookrightarrow H^{s_1}(\Sigma)` for
`s_1 ≤ s_2`. -/
def HsSigma.mono {T : ℝ} (hT : 0 < T) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (h12 : s₁ ≤ s₂) : HsSigma hT s₂ hs₂ →L[ℝ] HsSigma hT s₁ hs₁ :=
  lp2ProdMap (HsInterval.mono hT hs₁ hs₂ h12)

@[simp] theorem HsSigma.mono_fst_val {T : ℝ} (hT : 0 < T) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁)
    (hs₂ : 0 ≤ s₂) (h12 : s₁ ≤ s₂) (u : HsSigma hT s₂ hs₂) :
    (WithLp.fst (HsSigma.mono hT hs₁ hs₂ h12 u)).val = (WithLp.fst u).val := by
  rw [HsSigma.mono, lp2ProdMap]; exact HsInterval.mono_val hT hs₁ hs₂ h12 (WithLp.fst u)

@[simp] theorem HsSigma.mono_snd_val {T : ℝ} (hT : 0 < T) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁)
    (hs₂ : 0 ≤ s₂) (h12 : s₁ ≤ s₂) (u : HsSigma hT s₂ hs₂) :
    (WithLp.snd (HsSigma.mono hT hs₁ hs₂ h12 u)).val = (WithLp.snd u).val := by
  rw [HsSigma.mono, lp2ProdMap]; exact HsInterval.mono_val hT hs₁ hs₂ h12 (WithLp.snd u)

/-- Contractive norm bound `‖HsSigma.mono hT hs₁ hs₂ h12 u‖ ≤ ‖u‖`. -/
theorem HsSigma.norm_mono_le {T : ℝ} (hT : 0 < T) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (h12 : s₁ ≤ s₂) (u : HsSigma hT s₂ hs₂) : ‖HsSigma.mono hT hs₁ hs₂ h12 u‖ ≤ ‖u‖ :=
  norm_lp2ProdMap_le (HsInterval.mono hT hs₁ hs₂ h12) (HsInterval.norm_mono_le hT hs₁ hs₂ h12) u

/-! ### 3. Canonical `H^1(0, T)` Bridge and Isometry to `HsInterval hT 1` -/

/-- Canonical first-order Sobolev space `H^1(0, T) = W^{1,2}((0, T))` via `TauCeti.W1p`. -/
abbrev H1Interval {T : ℝ} (_hT : 0 < T) : Type :=
  TauCeti.W1p volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2

/-- Hilbert norm decomposition `‖u‖_{H^1}^2 = ‖u‖_{L^2}^2 + ‖\partial_t u‖_{L^2}^2`. -/
theorem H1Interval.norm_sq_eq {T : ℝ} (hT : 0 < T) (u : H1Interval hT) :
    ‖u‖ ^ 2 = ‖TauCeti.W1p.value u‖ ^ 2 + ‖TauCeti.W1p.gradient u‖ ^ 2 :=
  TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u

private lemma integrableOn_l2_Ioo {T : ℝ} (g : L2Interval T) :
    IntegrableOn (g : ℝ → ℝ) (Set.Ioo 0 T) volume :=
  have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) := isFiniteMeasure_restrict.2 (by simp)
  (Lp.memLp g).integrable one_le_two

/-- Every `u ∈ H^1(0, T)` equals a constant plus the forward Volterra integral of its weak
derivative. -/
theorem h1Interval_exists_const_add_volterraL2 {T : ℝ} (hT : 0 < T) (u : H1Interval hT) :
    ∃ c : ℝ,
      TauCeti.W1p.value u = constInterval hT c + volterraL2 hT (TauCeti.W1p.gradient u) := by
  obtain ⟨c, hc⟩ := (show TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (TauCeti.W1p.value u : ℝ → ℝ) (TauCeti.W1p.gradient u : ℝ → ℝ) 1 by
    convert (TauCeti.W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (1 : ℝ) using 1
    ext x; simp).exists_ae_eq_add_intervalIntegral_left
    (integrableOn_l2_Ioo (TauCeti.W1p.gradient u))
  refine ⟨c, Lp.ext ?_⟩
  filter_upwards [hc, Lp.coeFn_add (constInterval hT c) (volterraL2 hT (TauCeti.W1p.gradient u)),
    coeFn_constInterval hT c, coeFn_volterraL2 hT (TauCeti.W1p.gradient u)] with t ht ha hc' hv
  rw [ht, ha, Pi.add_apply, hc', hv]

/-- Construct an element of `H^1(0, T)` from `c + \partial_t^{-1} g`. -/
def h1IntervalOfConstAddVolterraL2 {T : ℝ} (hT : 0 < T) (c : ℝ) (g : L2Interval T) :
    H1Interval hT :=
  TauCeti.W1p.mk (constInterval hT c + volterraL2 hT g) g <| by
    have hae : (fun t ↦ c + ∫ s in (0 : ℝ)..t, g s) =ᵐ[volume.restrict (Set.Ioo 0 T)]
        ((constInterval hT c + volterraL2 hT g : L2Interval T) : ℝ → ℝ) := by
      filter_upwards [Lp.coeFn_add (constInterval hT c) (volterraL2 hT g),
        coeFn_constInterval hT c, coeFn_volterraL2 hT g] with t ha hc' hv
      rw [ha, Pi.add_apply, hc', hv]
    have hsum := (((TauCeti.hasWeakLineDerivOn_const c).add
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left (integrableOn_l2_Ioo g))).congr_ae
      hae).congr_ae_deriv (EventuallyEq.of_eq (funext fun _ ↦ zero_add _))
    rw [TauCeti.hasWeakFDerivOn_iff]; intro v
    exact (show TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
        ((constInterval hT c + volterraL2 hT g : L2Interval T) : ℝ → ℝ) (v • (g : ℝ → ℝ)) v by
      simpa only [smul_eq_mul, mul_one] using hsum.smul_direction v).congr_ae_deriv
      (EventuallyEq.of_eq (funext fun x ↦ by
        rw [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]))

@[simp] theorem value_h1IntervalOfConstAddVolterraL2 {T : ℝ} (hT : 0 < T) (c : ℝ)
    (g : L2Interval T) : TauCeti.W1p.value (h1IntervalOfConstAddVolterraL2 hT c g) =
      constInterval hT c + volterraL2 hT g := TauCeti.W1p.value_mk _ _ _

@[simp] theorem gradient_h1IntervalOfConstAddVolterraL2 {T : ℝ} (hT : 0 < T) (c : ℝ)
    (g : L2Interval T) : TauCeti.W1p.gradient (h1IntervalOfConstAddVolterraL2 hT c g) = g :=
  TauCeti.W1p.gradient_mk _ _ _

private lemma constInterval_zero {T : ℝ} (hT : 0 < T) : constInterval hT 0 = 0 :=
  Lp.ext ((coeFn_constInterval hT 0).trans (Lp.coeFn_zero _ _ _).symm)

private lemma w1p_value_add {T : ℝ} {hT : 0 < T} (u v : H1Interval hT) :
    TauCeti.W1p.value (u + v) = TauCeti.W1p.value u + TauCeti.W1p.value v := by
  simpa only [TauCeti.W1p.valueL_apply] using map_add TauCeti.W1p.valueL u v

private lemma w1p_value_smul {T : ℝ} {hT : 0 < T} (c : ℝ) (u : H1Interval hT) :
    TauCeti.W1p.value (c • u) = c • TauCeti.W1p.value u := by
  simpa only [TauCeti.W1p.valueL_apply] using map_smul TauCeti.W1p.valueL c u

private def h1ZeroToH1Interval {T : ℝ} {hT : 0 < T} {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (coe : X →L[ℝ] L2Interval T) (deriv : X ≃ₗᵢ[ℝ] L2Interval T)
    (c : X → ℝ) (hval : ∀ u, coe u = constInterval hT (c u) + volterraL2 hT (deriv u)) :
    X →L[ℝ] H1Interval hT :=
  let f (u : X) : H1Interval hT := h1IntervalOfConstAddVolterraL2 hT (c u) (deriv u)
  LinearMap.mkContinuous
    { toFun := f
      map_add' := fun u v ↦ TauCeti.W1p.ext
        (by simp only [f, w1p_value_add, value_h1IntervalOfConstAddVolterraL2]
            rw [← hval, ← hval, ← hval, map_add])
        (by simpa only [f, TauCeti.W1p.gradientL_apply, gradient_h1IntervalOfConstAddVolterraL2,
              ← map_add] using (map_add TauCeti.W1p.gradientL (f u) (f v)).symm)
      map_smul' := fun r u ↦ TauCeti.W1p.ext
        (by simp only [f, w1p_value_smul, value_h1IntervalOfConstAddVolterraL2]
            rw [← hval, ← hval, map_smul, RingHom.id_apply])
        (by simpa only [f, TauCeti.W1p.gradientL_apply, gradient_h1IntervalOfConstAddVolterraL2,
              ← map_smul, RingHom.id_apply] using
            (map_smul TauCeti.W1p.gradientL r (f u)).symm) }
    (‖coe‖ + 1) fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hle := TauCeti.W1p.norm_le_norm_value_add_norm_gradient (f u)
      rw [value_h1IntervalOfConstAddVolterraL2, ← hval,
        gradient_h1IntervalOfConstAddVolterraL2] at hle
      nlinarith [coe.le_opNorm u, deriv.norm_map u]

/-- Continuous embedding `H^1_{0,}(0, T) \hookrightarrow H^1(0, T)`. -/
def h1LeftZeroToH1Interval {T : ℝ} (hT : 0 < T) : H1LeftZero hT →L[ℝ] H1Interval hT :=
  h1ZeroToH1Interval H1LeftZero.coeL2 H1LeftZero.timeDeriv (fun _ ↦ 0) fun u ↦ by
    simp [constInterval_zero, u.val_eq]

@[simp] theorem value_h1LeftZeroToH1Interval {T : ℝ} (hT : 0 < T) (u : H1LeftZero hT) :
    TauCeti.W1p.value (h1LeftZeroToH1Interval hT u) = u.val :=
  by rw [h1LeftZeroToH1Interval, h1ZeroToH1Interval, LinearMap.mkContinuous_apply]
     simp [constInterval_zero, u.val_eq]

@[simp] theorem gradient_h1LeftZeroToH1Interval {T : ℝ} (hT : 0 < T) (u : H1LeftZero hT) :
    TauCeti.W1p.gradient (h1LeftZeroToH1Interval hT u) = u.derivVal :=
  by rw [h1LeftZeroToH1Interval, h1ZeroToH1Interval, LinearMap.mkContinuous_apply]
     simp [← H1LeftZero.timeDeriv_apply]

private lemma backwardVolterraL2_eq_const_add_volterraL2 {T : ℝ} (hT : 0 < T) (g : L2Interval T) :
    backwardVolterraL2 hT g = constInterval hT (-∫ s in (0 : ℝ)..T, g s) + volterraL2 hT g := by
  have hg_int : IntegrableOn (g : ℝ → ℝ) (Set.Icc 0 T) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]; exact integrableOn_l2_Ioo g
  apply Lp.ext
  filter_upwards [coeFn_backwardVolterraL2 hT g,
    Lp.coeFn_add (constInterval hT (-∫ s in (0 : ℝ)..T, g s)) (volterraL2 hT g),
    coeFn_constInterval hT (-∫ s in (0 : ℝ)..T, g s), coeFn_volterraL2 hT g,
    ae_restrict_mem measurableSet_Ioo] with t hbv ha hc hv ht
  rw [hbv, ha, Pi.add_apply, hc, hv]
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (hg_int.mono_set (Set.uIcc_of_le ht.1.le ▸
      Set.Icc_subset_Icc_right ht.2.le)).intervalIntegrable
    (hg_int.mono_set (Set.uIcc_of_le ht.2.le ▸
      Set.Icc_subset_Icc_left ht.1.le)).intervalIntegrable]

/-- Continuous embedding `H^1_{,0}(0, T) \hookrightarrow H^1(0, T)`. -/
def h1RightZeroToH1Interval {T : ℝ} (hT : 0 < T) : H1RightZero hT →L[ℝ] H1Interval hT :=
  h1ZeroToH1Interval H1RightZero.coeL2 H1RightZero.timeDeriv
    (fun u ↦ -∫ s in (0 : ℝ)..T, u.derivVal s) fun u ↦ by
      simp only [H1RightZero.coeL2_apply, H1RightZero.timeDeriv_apply, u.val_eq,
        backwardVolterraL2_eq_const_add_volterraL2]

@[simp] theorem value_h1RightZeroToH1Interval {T : ℝ} (hT : 0 < T) (u : H1RightZero hT) :
    TauCeti.W1p.value (h1RightZeroToH1Interval hT u) = u.val :=
  by rw [h1RightZeroToH1Interval, h1ZeroToH1Interval, LinearMap.mkContinuous_apply]
     simp [← backwardVolterraL2_eq_const_add_volterraL2, u.val_eq, ← H1RightZero.timeDeriv_apply]

@[simp] theorem gradient_h1RightZeroToH1Interval {T : ℝ} (hT : 0 < T) (u : H1RightZero hT) :
    TauCeti.W1p.gradient (h1RightZeroToH1Interval hT u) = u.derivVal :=
  by rw [h1RightZeroToH1Interval, h1ZeroToH1Interval, LinearMap.mkContinuous_apply]
     simp [← H1RightZero.timeDeriv_apply]

private lemma exists_hsInterval_of_summable {T : ℝ} (hT : 0 < T) {s : ℝ} (hs : 0 ≤ s)
    (f : L2Interval T) (hsum : Summable (fun k : ℕ ↦
      (1 + neumannFreq T k ^ 2) ^ s * ((neumannCosBasis hT).repr f k) ^ 2)) :
    ∃ u : HsInterval hT s hs, u.val = f := by
  let c : ℕ → ℝ := fun k ↦ neumannSobolevWeight T s k * (neumannCosBasis hT).repr f k
  have hc_mem : Memℓp c 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      hsum.congr fun k ↦ by dsimp only [c]; rw [mul_pow, neumannSobolevWeight_sq]
  refine ⟨⟨f, (neumannCosBasis hT).repr.symm ⟨c, hc_mem⟩, ?_⟩, rfl⟩
  apply (neumannCosBasis hT).repr.injective; ext k
  rw [neumannCosBasis_repr_neumannInvWeightCLM, LinearIsometryEquiv.apply_symm_apply]
  dsimp only [c]; rw [← mul_assoc, inv_mul_cancel₀ (neumannSobolevWeight_pos T s k).ne', one_mul]

private lemma h1Interval_hasSum_spec {T : ℝ} (hT : 0 < T) (u : H1Interval hT) :
    HasSum (fun k : ℕ ↦ (1 + neumannFreq T k ^ 2) ^ (1 : ℝ) *
      ((neumannCosBasis hT).repr (TauCeti.W1p.value u) k) ^ 2) (‖u‖ ^ 2) := by
  obtain ⟨c, hc⟩ := h1Interval_exists_const_add_volterraL2 hT u
  let b : ℕ → ℝ :=
    Nat.rec 0 fun m _ ↦ ((dirichletSinBasis hT).repr (TauCeti.W1p.gradient u) m) ^ 2
  have hb : HasSum b (‖TauCeti.W1p.gradient u‖ ^ 2) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [b] using hasSum_sq_hilbertBasis_repr (dirichletSinBasis hT) (TauCeti.W1p.gradient u)
  have hsum := (hasSum_sq_hilbertBasis_repr (neumannCosBasis hT) (TauCeti.W1p.value u)).add hb
  rw [← H1Interval.norm_sq_eq hT u] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  cases k with
  | zero => simp [b]
  | succ m =>
    rw [Real.rpow_one, one_add_mul]; dsimp only [b]; congr 1
    rw [hc, neumannCosBasis_repr_add_volterraL2_succ, neumannFreq_succ_eq_dirichletFreq,
      mul_pow, neg_sq, inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 (dirichletFreq_pos hT m).ne'), one_mul]

private def toHsOne {T : ℝ} (hT : 0 < T) (u : H1Interval hT) : HsInterval hT 1 zero_le_one :=
  Classical.choose (exists_hsInterval_of_summable hT zero_le_one
    (TauCeti.W1p.value u) (h1Interval_hasSum_spec hT u).summable)

private lemma toHsOne_val {T : ℝ} (hT : 0 < T) (u : H1Interval hT) :
    (toHsOne hT u).val = TauCeti.W1p.value u :=
  Classical.choose_spec (exists_hsInterval_of_summable hT zero_le_one
    (TauCeti.W1p.value u) (h1Interval_hasSum_spec hT u).summable)

private def h1IntervalToHsOneLI {T : ℝ} (hT : 0 < T) :
    H1Interval hT →ₗᵢ[ℝ] HsInterval hT 1 zero_le_one where
  toFun := toHsOne hT
  map_add' u v := HsInterval.ext_val <| by simp [toHsOne_val]
  map_smul' c u := HsInterval.ext_val <| by simp [toHsOne_val]
  norm_map' u := (sq_eq_sq₀ (norm_nonneg (toHsOne hT u)) (norm_nonneg u)).mp <| by
    rw [HsInterval.norm_sq_eq_tsum (toHsOne hT u), toHsOne_val,
      (h1Interval_hasSum_spec hT u).tsum_eq]

private lemma surjective_h1IntervalToHsOneLI {T : ℝ} (hT : 0 < T) :
    Function.Surjective (h1IntervalToHsOneLI hT) := by
  intro v
  let d : ℕ → ℝ := fun k ↦ -(dirichletFreq T k) * (neumannCosBasis hT).repr v.val (k + 1)
  have hd_mem : Memℓp d 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      ((summable_nat_add_iff 1).mpr
        (hasSum_sq_hilbertBasis_repr (neumannCosBasis hT) v.sobolevVal).summable)
    dsimp only [d]
    rw [v.val_eq, neumannCosBasis_repr_neumannInvWeightCLM, mul_pow, neg_sq, mul_pow, inv_pow,
      neumannSobolevWeight_sq, Real.rpow_one, neumannFreq_succ_eq_dirichletFreq, ← mul_assoc]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (by rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith)
  let g : L2Interval T := (dirichletSinBasis hT).repr.symm ⟨d, hd_mem⟩
  let c : ℝ := (Real.sqrt T)⁻¹ * (neumannCosBasis hT).repr (v.val - volterraL2 hT g) 0
  have hw_eq : v.val - volterraL2 hT g = constInterval hT c := by
    apply (neumannCosBasis hT).repr.injective; ext k
    conv_rhs => rw [HilbertBasis.repr_apply_apply, neumannCosBasis_apply, real_inner_comm]
    cases k with
    | zero =>
      rw [inner_constInterval_neumannCosLp_zero]; dsimp only [c]
      field_simp [(Real.sqrt_pos.mpr hT).ne']
    | succ m =>
      rw [inner_constInterval_neumannCosLp_succ, map_sub, lp.coeFn_sub, Pi.sub_apply,
        neumannCosBasis_repr_volterraL2_succ]
      dsimp only [g]; rw [LinearIsometryEquiv.apply_symm_apply]; dsimp only [d]
      field_simp [(dirichletFreq_pos hT m).ne']; ring
  refine ⟨h1IntervalOfConstAddVolterraL2 hT c g, HsInterval.ext_val ?_⟩
  rw [show (h1IntervalToHsOneLI hT (h1IntervalOfConstAddVolterraL2 hT c g)).val =
    TauCeti.W1p.value (h1IntervalOfConstAddVolterraL2 hT c g) from toHsOne_val hT _,
    value_h1IntervalOfConstAddVolterraL2, ← hw_eq]; simp

/-- Isometric isomorphism `H^1(0, T) \simeq_{li} H^1_{\mathrm{spec}}(0, T)`. -/
def h1IntervalEquivHsOne {T : ℝ} (hT : 0 < T) :
    H1Interval hT ≃ₗᵢ[ℝ] HsInterval hT 1 zero_le_one :=
  LinearIsometryEquiv.ofSurjective (h1IntervalToHsOneLI hT) (surjective_h1IntervalToHsOneLI hT)

@[simp] theorem h1IntervalEquivHsOne_val {T : ℝ} (hT : 0 < T) (u : H1Interval hT) :
    (h1IntervalEquivHsOne hT u).val = TauCeti.W1p.value u := by
  rw [h1IntervalEquivHsOne, LinearIsometryEquiv.coe_ofSurjective]; exact toHsOne_val hT u

/-! ### 4. Frequency-Split Lemma and Fourier-Decay `H^s` Membership Criterion -/

/-- Frequency-split decomposition in `H^s(0, T)` (`0 ≤ s ≤ 1`): for any `R ≥ 1`, every
`u ∈ H^s(0, T)` splits as `u = u_{\mathrm{lo}} + u_{\mathrm{hi}}` with `u_{\mathrm{lo}} ∈
H^1(0, T)`, `‖u_{\mathrm{lo}}‖_{H^1} ≤ R^{1 - s} ‖u‖_{H^s}`, and `‖u_{\mathrm{hi}}‖_{L^2} ≤
R^{-s} ‖u‖_{H^s}`. -/
theorem exists_split_hsInterval {T : ℝ} (hT : 0 < T) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (u : HsInterval hT s hs) {R : ℝ} (hR : 1 ≤ R) :
    ∃ (u_lo : HsInterval hT 1 zero_le_one) (u_hi : L2Interval T),
      u.val = u_lo.val + u_hi ∧ ‖u_lo‖ ≤ R ^ (1 - s) * ‖u‖ ∧ ‖u_hi‖ ≤ R ^ (-s) * ‖u‖ := by
  have hR_pos : 0 < R := by linarith
  have hRn (a : ℝ) : 0 ≤ R ^ a := Real.rpow_nonneg hR_pos.le a
  have hpow (a : ℝ) : (R ^ 2) ^ (a / 2) = R ^ a := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR_pos.le]; congr 1; ring
  let w_lo : ℕ → ℝ := fun k ↦
    if 1 + neumannFreq T k ^ 2 ≤ R ^ 2 then neumannSobolevWeight T (1 - s) k else 0
  let w_hi : ℕ → ℝ := fun k ↦
    if 1 + neumannFreq T k ^ 2 ≤ R ^ 2 then 0 else (neumannSobolevWeight T s k)⁻¹
  have hw_lo : ∀ k, |w_lo k| ≤ R ^ (1 - s) := fun k ↦ by
    dsimp only [w_lo]; split_ifs with hk
    · rw [abs_of_pos (neumannSobolevWeight_pos ..), neumannSobolevWeight_def, ← hpow]
      exact Real.rpow_le_rpow (by positivity) hk (by linarith)
    · simpa only [abs_zero] using hRn _
  have hw_hi : ∀ k, |w_hi k| ≤ R ^ (-s) := fun k ↦ by
    dsimp only [w_hi]; split_ifs with hk
    · simpa only [abs_zero] using hRn _
    · rw [abs_of_pos (inv_pos.mpr (neumannSobolevWeight_pos ..)), Real.rpow_neg hR_pos.le,
        inv_le_inv₀ (neumannSobolevWeight_pos ..) (Real.rpow_pos_of_pos hR_pos s),
        neumannSobolevWeight_def, ← hpow]
      exact Real.rpow_le_rpow (by positivity) (le_of_lt (not_le.mp hk)) (by linarith)
  let sv_lo := neumannDiagCLM hT w_lo (R ^ (1 - s)) (hRn _) hw_lo u.sobolevVal
  let u_hi := neumannDiagCLM hT w_hi (R ^ (-s)) (hRn _) hw_hi u.sobolevVal
  refine ⟨⟨neumannInvWeightCLM hT zero_le_one sv_lo, sv_lo, rfl⟩, u_hi, ?_,
    norm_neumannDiagCLM_le hT w_lo _ (hRn _) hw_lo u.sobolevVal,
    norm_neumannDiagCLM_le hT w_hi _ (hRn _) hw_hi u.sobolevVal⟩
  apply (neumannCosBasis hT).repr.injective; ext k
  simp only [u.val_eq, map_add, lp.coeFn_add, Pi.add_apply, sv_lo, u_hi,
    neumannCosBasis_repr_neumannInvWeightCLM, neumannCosBasis_repr_neumannDiagCLM]
  dsimp only [w_lo, w_hi]; split_ifs with hk
  · have hadd := neumannSobolevWeight_add T s (1 - s) k
    rw [show s + (1 - s) = 1 by ring] at hadd; rw [zero_mul, add_zero, ← mul_assoc, hadd]
    field_simp [(neumannSobolevWeight_pos T s k).ne',
      (neumannSobolevWeight_pos T (1 - s) k).ne']
  · simp

/-- Fourier-decay membership criterion: if the Neumann cosine coefficients of `f ∈ L^2(0, T)`
decay as `O(k^{-1})`, then `f ∈ H^s(0, T)` for every `0 ≤ s < 1 / 2`. -/
theorem mem_hsInterval_of_fourier_bound {T : ℝ} (hT : 0 < T) {s : ℝ} (hs : 0 ≤ s)
    (hs_lt : s < 1 / 2) {f : L2Interval T} {C : ℝ}
    (hC : ∀ k : ℕ, |(neumannCosBasis hT).repr f (k + 1)| ≤ C / ((k : ℝ) + 1)) :
    ∃ u : HsInterval hT s hs, u.val = f := by
  refine exists_hsInterval_of_summable hT hs f ?_
  rw [← summable_nat_add_iff 1]
  have hp : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (2 * s - 2)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr ((Real.summable_nat_rpow (p := 2 * s - 2)).mpr (by linarith))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (hp.mul_left ((1 + (Real.pi / T) ^ 2) ^ s * C ^ 2))
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hfreq : 1 + neumannFreq T (k + 1) ^ 2 ≤ (1 + (Real.pi / T) ^ 2) * ((k : ℝ) + 1) ^ 2 := by
    rw [neumannFreq_succ,
      show (((k : ℝ) + 1) * Real.pi / T) ^ 2 = (Real.pi / T) ^ 2 * ((k : ℝ) + 1) ^ 2 by ring]
    nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1) (n := 2)]
  have hw : (1 + neumannFreq T (k + 1) ^ 2) ^ s ≤
      (1 + (Real.pi / T) ^ 2) ^ s * ((k : ℝ) + 1) ^ (2 * s) := by
    simpa only [← Real.rpow_natCast ((k : ℝ) + 1) 2, ← Real.rpow_mul hk1.le, Nat.cast_ofNat,
      mul_comm 2 s] using (Real.rpow_le_rpow (by positivity) hfreq hs).trans_eq
        (Real.mul_rpow (by positivity) (by positivity))
  refine (mul_le_mul hw ((sq_abs _).symm.trans_le
    ((pow_le_pow_left₀ (abs_nonneg _) (hC k) 2).trans_eq (div_pow ..)))
    (sq_nonneg _) (by positivity)).trans_eq ?_
  rw [← (show ((k : ℝ) + 1) ^ (2 * s) / ((k : ℝ) + 1) ^ 2 = ((k : ℝ) + 1) ^ (2 * s - 2) by
    rw [← Real.rpow_natCast ((k : ℝ) + 1) 2, ← Real.rpow_sub hk1]; norm_num)]; ring

end Papers.arxiv_2106_01646
