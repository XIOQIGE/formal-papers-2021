module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Lopez and Sabrina Francesca
   Pellegrino, "A space-time discretization of a nonlinear peridynamic model on a 2D lamina",
   arXiv:2102.06485 (v1), https://arxiv.org/abs/2102.06485. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Compactness
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Embeddings
public import PaperLib.Analysis.Fourier.PeriodicSobolev.NegativeOrder
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators

import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial

/-!
# Real-Order Periodic Sobolev Spaces and Evolution Space Norm

This module develops the real-order periodic Sobolev Hilbert spaces $H^s_p(V)$, their isometric
identification with integer-order `PeriodicSobolev d L m`, supercritical Agmon $C^0$ embeddings for
$s > d / 2$, the evolution space $X_s = C^1([0, T]; E)$ with its supremum norm, and the
trigonometric polynomial space $S_N$ over `freqBox d N` together with the 2D discrete
Brézis--Gallouët logarithmic $L^\infty$-by-$H^1$ bound, supporting Section 2.1 of Luciano Lopez
and Sabrina Francesca Pellegrino, *"A space-time discretization of a nonlinear peridynamic model on
a 2D lamina"* (`arXiv:2102.06485v1`).

## Main declarations

* `Papers.«arxiv-2102.06485».MemPeriodicSobolevReal`,
  `Papers.«arxiv-2102.06485».PeriodicSobolevReal`,
  `Papers.«arxiv-2102.06485».PeriodicSobolevReal.equivNat`,
  `Papers.«arxiv-2102.06485».PeriodicSobolevReal.exists_continuous_rep_of_gt_half_dim`,
  `Papers.«arxiv-2102.06485».PeriodicSobolevReal.exists_continuous_rep_of_one_lt_two`:
  real-order periodic Sobolev Hilbert spaces $H^s_p(V)$, isometric identification with
  integer-order `PeriodicSobolev d L m`, and supercritical Agmon $C^0$ embedding for $s > d / 2$.
* `Papers.«arxiv-2102.06485».MemEvolutionC1`, `Papers.«arxiv-2102.06485».evolutionNorm`,
  `Papers.«arxiv-2102.06485».evolutionNorm_sq_eq_sSup`:
  the Banach evolution space predicate $X_s = C^1([0, T]; H^s_p(V))$ and its supremum norm.
* `Papers.«arxiv-2102.06485».freqBox`, `Papers.«arxiv-2102.06485».MemTrigPoly`,
  `Papers.«arxiv-2102.06485».exists_continuous_rep_memTrigPoly_le_sqrt_log`:
  symmetric wavevector box `[-N, N]^d`, trigonometric polynomial space $S_N$, and the 2D discrete
  Brézis--Gallouët logarithmic $L^\infty$-by-$H^1$ bound on $S_N$.

## Source correspondence

* `arXiv:2102.06485v1`, Section 2.1 (`\label{sec:spectral}`):
  * Real-order periodic Sobolev spaces $H^s_p(V)$ and integer specialization:
    `PeriodicSobolevReal`, `PeriodicSobolevReal.equivNat`
  * Supercritical continuous embedding for $s > 1$ in 2D:
    `PeriodicSobolevReal.exists_continuous_rep_of_gt_half_dim`,
    `PeriodicSobolevReal.exists_continuous_rep_of_one_lt_two`
  * Evolution space $X_s = C^1([0, T]; H^s_p(V))$ and norm:
    `MemEvolutionC1`, `evolutionNorm`, `evolutionNorm_sq_eq_sSup`
  * Trigonometric polynomial space $S_N$ and 2D logarithmic $L^\infty$-by-$H^1$ bound:
    `freqBox`, `MemTrigPoly`, `exists_continuous_rep_memTrigPoly_le_sqrt_log`

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ContDiff ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2102_06485

/-! ### Part 1. Real-Order Periodic Sobolev Spaces -/

/-- Scoped `Fact (0 ≤ (m : ℝ))` instance for natural Sobolev orders `m : ℕ`. -/
scoped instance instFactNonnegNatCast (m : ℕ) : Fact (0 ≤ (m : ℝ)) := ⟨Nat.cast_nonneg m⟩
/-- Scoped `Fact (0 ≤ (0 : ℝ))` instance for order `0`. -/
scoped instance instFactNonnegZeroReal : Fact (0 ≤ (0 : ℝ)) := ⟨le_rfl⟩
/-- Scoped `Fact (0 ≤ (1 : ℝ))` instance for order `1`. -/
scoped instance instFactNonnegOneReal : Fact (0 ≤ (1 : ℝ)) := ⟨zero_le_one⟩

section RealOrderSobolev

/-- Membership predicate for the real-order periodic Sobolev space $H^s_p([0, L]^d)$. -/
def MemPeriodicSobolevReal {d : ℕ} (L s : ℝ) (u : Lp ℝ 2 (periodicBoxMeasure d L)) : Prop :=
  Summable fun k : Fin d → ℤ ↦
    (1 + periodicFreqSq L k) ^ s * (torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2)

/-- Definitional unfolding of `MemPeriodicSobolevReal`. -/
theorem memPeriodicSobolevReal_def {d : ℕ} (L s : ℝ) (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    MemPeriodicSobolevReal L s u ↔
      Summable fun k : Fin d → ℤ ↦
        (1 + periodicFreqSq L k) ^ s * (torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2) := Iff.rfl

@[simp, grind =]
theorem memPeriodicSobolevReal_iff {d : ℕ} (L s : ℝ) (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    MemPeriodicSobolevReal L s u ↔
      Summable fun k : Fin d → ℤ ↦
        (1 + periodicFreqSq L k) ^ s * (torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2) := Iff.rfl

private theorem rpow_wt_pos {d : ℕ} (L s : ℝ) (k : Fin d → ℤ) :
    0 < (1 + periodicFreqSq L k) ^ s :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)) s

/-- `0` belongs to `MemPeriodicSobolevReal L s` for `0 < L`. -/
theorem memPeriodicSobolevReal_zero {d : ℕ} {L : ℝ} (hL : 0 < L) (s : ℝ) :
    MemPeriodicSobolevReal L s (0 : Lp ℝ 2 (periodicBoxMeasure d L)) := by
  rw [memPeriodicSobolevReal_iff]
  convert summable_zero (α := ℝ) (β := Fin d → ℤ) with k
  rw [torusCosCoeff_zero_periodic hL, torusSinCoeff_zero_periodic hL]; ring

/-- `MemPeriodicSobolevReal` is closed under addition for `0 < L`. -/
theorem MemPeriodicSobolevReal.add {d : ℕ} {L : ℝ} (hL : 0 < L) {s : ℝ}
    {u v : Lp ℝ 2 (periodicBoxMeasure d L)}
    (hu : MemPeriodicSobolevReal L s u) (hv : MemPeriodicSobolevReal L s v) :
    MemPeriodicSobolevReal L s (u + v) := by
  rw [memPeriodicSobolevReal_iff] at hu hv ⊢
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (rpow_wt_pos L s k).le (by positivity))
    (fun k ↦ ?_) ((hu.add hv).mul_left 2)
  rw [torusCosCoeff_add_periodic hL, torusSinCoeff_add_periodic hL]
  have hw := (rpow_wt_pos L s k).le
  nlinarith [sq_nonneg (torusCosCoeff u k - torusCosCoeff v k),
    sq_nonneg (torusSinCoeff u k - torusSinCoeff v k)]

/-- `MemPeriodicSobolevReal` is closed under scalar multiplication for `0 < L`. -/
theorem MemPeriodicSobolevReal.smul {d : ℕ} {L : ℝ} (hL : 0 < L) {s : ℝ} (c : ℝ)
    {u : Lp ℝ 2 (periodicBoxMeasure d L)} (hu : MemPeriodicSobolevReal L s u) :
    MemPeriodicSobolevReal L s (c • u) := by
  rw [memPeriodicSobolevReal_iff] at hu ⊢
  refine (hu.mul_left (c ^ 2)).congr fun k ↦ ?_
  rw [torusCosCoeff_smul_periodic hL, torusSinCoeff_smul_periodic hL]; ring

/-- `MemPeriodicSobolevReal` is closed under negation for `0 < L`. -/
theorem MemPeriodicSobolevReal.neg {d : ℕ} {L : ℝ} (hL : 0 < L) {s : ℝ}
    {u : Lp ℝ 2 (periodicBoxMeasure d L)} (hu : MemPeriodicSobolevReal L s u) :
    MemPeriodicSobolevReal L s (-u) := by simpa only [neg_one_smul] using hu.smul hL (-1)

/-- `MemPeriodicSobolevReal` is closed under subtraction for `0 < L`. -/
theorem MemPeriodicSobolevReal.sub {d : ℕ} {L : ℝ} (hL : 0 < L) {s : ℝ}
    {u v : Lp ℝ 2 (periodicBoxMeasure d L)}
    (hu : MemPeriodicSobolevReal L s u) (hv : MemPeriodicSobolevReal L s v) :
    MemPeriodicSobolevReal L s (u - v) := by rw [sub_eq_add_neg]; exact hu.add hL (hv.neg hL)

/-- Regularity monotonicity: `s₁ ≤ s₂` implies `MemPeriodicSobolevReal L s₂ u → ... L s₁ u`. -/
theorem MemPeriodicSobolevReal.of_le {d : ℕ} {L s₁ s₂ : ℝ} (h : s₁ ≤ s₂)
    {u : Lp ℝ 2 (periodicBoxMeasure d L)} (hu : MemPeriodicSobolevReal L s₂ u) :
    MemPeriodicSobolevReal L s₁ u :=
  Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (rpow_wt_pos L s₁ k).le (by positivity))
    (fun k ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_periodicFreqSq L k) h) (by positivity)) hu

/-- Equivalence between `MemPeriodicSobolevReal L (m : ℝ)` and `MemPeriodicSobolev L m`. -/
@[grind =]
theorem memPeriodicSobolevReal_natCast_iff {d : ℕ} (L : ℝ) (m : ℕ)
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    MemPeriodicSobolevReal L (m : ℝ) u ↔ MemPeriodicSobolev L m u := by
  rw [memPeriodicSobolevReal_iff, memPeriodicSobolev_iff]
  exact summable_congr fun k ↦ by rw [Real.rpow_natCast]

/-- **Real-order periodic Sobolev Hilbert space** $H^s_p([0, L]^d)$ on $[0, L]^d$. -/
@[ext]
structure PeriodicSobolevReal (d : ℕ) (L s : ℝ) where
  /-- The underlying `L²([0, L]^d)` function. -/
  val : Lp ℝ 2 (periodicBoxMeasure d L)
  /-- Weighted Fourier summability of real order `s`. -/
  mem : MemPeriodicSobolevReal L s val

namespace PeriodicSobolevReal

/-- Injectivity of `PeriodicSobolevReal.val`. -/
theorem val_injective {d : ℕ} {L s : ℝ} :
    Function.Injective (val : PeriodicSobolevReal d L s → Lp ℝ 2 (periodicBoxMeasure d L)) :=
  fun _ _ h ↦ PeriodicSobolevReal.ext h

/-- Fourier weight scalar `(L ^ d * (1 + periodicFreqSq L k) ^ s) ^ (1/2)`. -/
def modeScale (d : ℕ) (L s : ℝ) (k : Fin d → ℤ) : ℝ :=
  Real.sqrt (L ^ d * (1 + periodicFreqSq L k) ^ s)

/-- Definitional unfolding of `PeriodicSobolevReal.modeScale`. -/
theorem modeScale_def (d : ℕ) (L s : ℝ) (k : Fin d → ℤ) :
    modeScale d L s k = Real.sqrt (L ^ d * (1 + periodicFreqSq L k) ^ s) := by rfl

/-- `modeScale` is strictly positive when `0 < L`. -/
theorem modeScale_pos {d : ℕ} {L : ℝ} (hL : 0 < L) (s : ℝ) (k : Fin d → ℤ) :
    0 < modeScale d L s k := Real.sqrt_pos.2 (mul_pos (pow_pos hL d) (rpow_wt_pos L s k))

/-- Squared `modeScale` equals `L ^ d * (1 + periodicFreqSq L k) ^ s` when `0 ≤ L`. -/
theorem modeScale_sq {d : ℕ} {L : ℝ} (hL : 0 ≤ L) (s : ℝ) (k : Fin d → ℤ) :
    modeScale d L s k ^ 2 = L ^ d * (1 + periodicFreqSq L k) ^ s :=
  Real.sq_sqrt (mul_nonneg (pow_nonneg hL d) (rpow_wt_pos L s k).le)

section UnconditionalOrder

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ}

/-- Zero element of `PeriodicSobolevReal d L s`. -/
instance instZero : Zero (PeriodicSobolevReal d L s) := ⟨⟨0, memPeriodicSobolevReal_zero hL.out s⟩⟩
/-- Addition on `PeriodicSobolevReal d L s`. -/
instance instAdd : Add (PeriodicSobolevReal d L s) :=
  ⟨fun u v ↦ ⟨u.val + v.val, u.mem.add hL.out v.mem⟩⟩
/-- Negation on `PeriodicSobolevReal d L s`. -/
instance instNeg : Neg (PeriodicSobolevReal d L s) := ⟨fun u ↦ ⟨-u.val, u.mem.neg hL.out⟩⟩
/-- Subtraction on `PeriodicSobolevReal d L s`. -/
instance instSub : Sub (PeriodicSobolevReal d L s) :=
  ⟨fun u v ↦ ⟨u.val - v.val, u.mem.sub hL.out v.mem⟩⟩
/-- Real scalar multiplication on `PeriodicSobolevReal d L s`. -/
instance instSMulReal : SMul ℝ (PeriodicSobolevReal d L s) :=
  ⟨fun c u ↦ ⟨c • u.val, u.mem.smul hL.out c⟩⟩
/-- Natural scalar multiplication on `PeriodicSobolevReal d L s`. -/
instance instSMulNat : SMul ℕ (PeriodicSobolevReal d L s) := ⟨fun n u ↦ (n : ℝ) • u⟩
/-- Integer scalar multiplication on `PeriodicSobolevReal d L s`. -/
instance instSMulInt : SMul ℤ (PeriodicSobolevReal d L s) := ⟨fun n u ↦ (n : ℝ) • u⟩

@[simp, grind =] theorem val_zero : (0 : PeriodicSobolevReal d L s).val = 0 := by rfl
@[simp, grind =] theorem val_add (u v : PeriodicSobolevReal d L s) :
    (u + v).val = u.val + v.val := by rfl
@[simp, grind =] theorem val_neg (u : PeriodicSobolevReal d L s) : (-u).val = -u.val := by rfl
@[simp, grind =] theorem val_sub (u v : PeriodicSobolevReal d L s) :
    (u - v).val = u.val - v.val := by rfl
@[simp, grind =] theorem val_smul (c : ℝ) (u : PeriodicSobolevReal d L s) :
    (c • u).val = c • u.val := by rfl

/-- Additive commutative group structure on `PeriodicSobolevReal d L s`. -/
instance instAddCommGroup : AddCommGroup (PeriodicSobolevReal d L s) :=
  val_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u n ↦ Nat.cast_smul_eq_nsmul ℝ n u.val) (fun u n ↦ Int.cast_smul_eq_zsmul ℝ n u.val)

/-- Real module structure on `PeriodicSobolevReal d L s`. -/
instance instModuleReal : Module ℝ (PeriodicSobolevReal d L s) :=
  val_injective.module ℝ ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

private theorem memℓp_weightedCoeffs (u : PeriodicSobolevReal d L s) :
    Memℓp (fun k : Fin d → ℤ ↦
      (WithLp.toLp 2 (modeScale d L s k * torusCosCoeff u.val k,
        modeScale d L s k * torusSinCoeff u.val k) : WithLp 2 (ℝ × ℝ))) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine (u.mem.mul_left (L ^ d)).congr fun k ↦ ?_
  have hsq : ‖(WithLp.toLp 2 (modeScale d L s k * torusCosCoeff u.val k,
      modeScale d L s k * torusSinCoeff u.val k) : WithLp 2 (ℝ × ℝ))‖ ^ 2 =
      L ^ d * ((1 + periodicFreqSq L k) ^ s *
        (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, mul_pow,
      modeScale_sq hL.out.le]; ring
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsq.symm

/-- Linear embedding of `PeriodicSobolevReal d L s` into weighted `ℓ²(ℤ^d; ℝ²)`. -/
def toSeq : PeriodicSobolevReal d L s →ₗ[ℝ] lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2 where
  toFun u := ⟨fun k ↦ WithLp.toLp 2
      (modeScale d L s k * torusCosCoeff u.val k, modeScale d L s k * torusSinCoeff u.val k),
    memℓp_weightedCoeffs u⟩
  map_add' u v := by
    ext k; refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change modeScale d L s k * torusCosCoeff (u + v).val k =
        modeScale d L s k * torusCosCoeff u.val k + modeScale d L s k * torusCosCoeff v.val k
      rw [val_add, torusCosCoeff_add_periodic hL.out, mul_add]
    · change modeScale d L s k * torusSinCoeff (u + v).val k =
        modeScale d L s k * torusSinCoeff u.val k + modeScale d L s k * torusSinCoeff v.val k
      rw [val_add, torusSinCoeff_add_periodic hL.out, mul_add]
  map_smul' c u := by
    ext k; refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change modeScale d L s k * torusCosCoeff (c • u).val k =
        c * (modeScale d L s k * torusCosCoeff u.val k)
      rw [val_smul, torusCosCoeff_smul_periodic hL.out]; ring
    · change modeScale d L s k * torusSinCoeff (c • u).val k =
        c * (modeScale d L s k * torusSinCoeff u.val k)
      rw [val_smul, torusSinCoeff_smul_periodic hL.out]; ring

/-- Injectivity of `PeriodicSobolevReal.toSeq`. -/
theorem toSeq_injective : Function.Injective (toSeq (d := d) (L := L) (s := s)) := fun _ _ huv ↦
  PeriodicSobolevReal.ext <| eq_of_torusCoeff_eq_periodic hL.out
    (fun k ↦ mul_left_cancel₀ (modeScale_pos hL.out s k).ne'
      (congrArg (fun x : lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2 ↦ (WithLp.ofLp (x k)).1) huv))
    (fun k ↦ mul_left_cancel₀ (modeScale_pos hL.out s k).ne'
      (congrArg (fun x : lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2 ↦ (WithLp.ofLp (x k)).2) huv))

/-- Normed additive group structure on `PeriodicSobolevReal d L s`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (PeriodicSobolevReal d L s) :=
  fast_instance% NormedAddCommGroup.induced _ _ toSeq toSeq_injective

/-- Real normed space structure on `PeriodicSobolevReal d L s`. -/
instance instNormedSpace : NormedSpace ℝ (PeriodicSobolevReal d L s) :=
  fast_instance% NormedSpace.induced ℝ _ _ toSeq

/-- Real inner product space structure on `PeriodicSobolevReal d L s`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (PeriodicSobolevReal d L s) :=
  fast_instance% InnerProductSpace.induced (toSeq (d := d) (L := L) (s := s))

/-- Real Fourier Parseval formula for the inner product on `PeriodicSobolevReal d L s`. -/
theorem hasSum_inner (u v : PeriodicSobolevReal d L s) :
    HasSum (fun k : Fin d → ℤ ↦
        L ^ d * (1 + periodicFreqSq L k) ^ s *
          (torusCosCoeff u.val k * torusCosCoeff v.val k +
            torusSinCoeff u.val k * torusSinCoeff v.val k)) ⟪u, v⟫_ℝ := by
  refine (lp.hasSum_inner (𝕜 := ℝ) (toSeq u) (toSeq v)).congr_fun fun k ↦ ?_
  symm
  change ⟪(WithLp.toLp 2 (modeScale d L s k * torusCosCoeff u.val k,
      modeScale d L s k * torusSinCoeff u.val k) : WithLp 2 (ℝ × ℝ)),
    (WithLp.toLp 2 (modeScale d L s k * torusCosCoeff v.val k,
      modeScale d L s k * torusSinCoeff v.val k) : WithLp 2 (ℝ × ℝ))⟫_ℝ = _
  rw [WithLp.prod_inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  rw [← modeScale_sq hL.out.le s k]; ring

/-- Real Fourier Plancherel formula for `‖u‖²` on `PeriodicSobolevReal d L s`. -/
theorem hasSum_norm_sq (u : PeriodicSobolevReal d L s) :
    HasSum (fun k : Fin d → ℤ ↦
        L ^ d * (1 + periodicFreqSq L k) ^ s *
          (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) (‖u‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq, sq] using hasSum_inner u u

/-- Squared-norm series formula on `PeriodicSobolevReal d L s`. -/
theorem norm_sq_eq_tsum (u : PeriodicSobolevReal d L s) :
    ‖u‖ ^ 2 = L ^ d * ∑' k : Fin d → ℤ,
      (1 + periodicFreqSq L k) ^ s * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
  rw [← tsum_mul_left, ← (hasSum_norm_sq u).tsum_eq]; exact tsum_congr fun _ ↦ by ring

private theorem abs_coeff_le_norm (u : PeriodicSobolevReal d L s) (k : Fin d → ℤ) :
    |torusCosCoeff u.val k| ≤ (modeScale d L s k)⁻¹ * ‖u‖ ∧
      |torusSinCoeff u.val k| ≤ (modeScale d L s k)⁻¹ * ‖u‖ := by
  have hpos := modeScale_pos hL.out s k
  have hts := hasSum_norm_sq u
  have hle : modeScale d L s k ^ 2 * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) ≤
      ‖u‖ ^ 2 := by
    rw [modeScale_sq hL.out.le, ← hts.tsum_eq]
    exact hts.summable.le_tsum k fun j _ ↦
      mul_nonneg (mul_nonneg (pow_nonneg hL.out.le d) (rpow_wt_pos L s j).le) (by positivity)
  have hstep (x : ℝ) (hx : x ^ 2 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) :
      |x| ≤ (modeScale d L s k)⁻¹ * ‖u‖ := by
    have hsq' : (modeScale d L s k * |x|) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [mul_pow, sq_abs]; exact (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans hle
    exact (le_inv_mul_iff₀ hpos).2 (by nlinarith [norm_nonneg u, mul_nonneg hpos.le (abs_nonneg x)])
  exact ⟨hstep _ (le_add_of_nonneg_right (sq_nonneg _)),
    hstep _ (le_add_of_nonneg_left (sq_nonneg _))⟩

/-- The `k`-th cosine Fourier coefficient as a continuous linear functional. -/
def cosCoeffCLM (k : Fin d → ℤ) : PeriodicSobolevReal d L s →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ torusCosCoeff u.val k
      map_add' := fun _ _ ↦ torusCosCoeff_add_periodic hL.out _ _ k
      map_smul' := fun c u ↦ by
        change torusCosCoeff (c • u.val) k = c * torusCosCoeff u.val k
        exact torusCosCoeff_smul_periodic hL.out c u.val k }
    (modeScale d L s k)⁻¹ fun u ↦ by rw [Real.norm_eq_abs]; exact (abs_coeff_le_norm u k).1

/-- The `k`-th sine Fourier coefficient as a continuous linear functional. -/
def sinCoeffCLM (k : Fin d → ℤ) : PeriodicSobolevReal d L s →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ torusSinCoeff u.val k
      map_add' := fun _ _ ↦ torusSinCoeff_add_periodic hL.out _ _ k
      map_smul' := fun c u ↦ by
        change torusSinCoeff (c • u.val) k = c * torusSinCoeff u.val k
        exact torusSinCoeff_smul_periodic hL.out c u.val k }
    (modeScale d L s k)⁻¹ fun u ↦ by rw [Real.norm_eq_abs]; exact (abs_coeff_le_norm u k).2

@[simp, grind =] theorem cosCoeffCLM_apply (k : Fin d → ℤ) (u : PeriodicSobolevReal d L s) :
    cosCoeffCLM k u = torusCosCoeff u.val k := by rfl

@[simp, grind =] theorem sinCoeffCLM_apply (k : Fin d → ℤ) (u : PeriodicSobolevReal d L s) :
    sinCoeffCLM k u = torusSinCoeff u.val k := by rfl

private theorem tendsto_torusCoeff_of_tendsto_L2_real {u : ℕ → Lp ℝ 2 (periodicBoxMeasure d L)}
    {v : Lp ℝ 2 (periodicBoxMeasure d L)} (hv : Tendsto u atTop (𝓝 v)) (k : Fin d → ℤ) :
    Tendsto (fun n ↦ torusCosCoeff (u n) k) atTop (𝓝 (torusCosCoeff v k)) ∧
      Tendsto (fun n ↦ torusSinCoeff (u n) k) atTop (𝓝 (torusSinCoeff v k)) := by
  have hbound (w : Lp ℝ 2 (periodicBoxMeasure d L)) :
      L ^ d * (torusCosCoeff w k ^ 2 + torusSinCoeff w k ^ 2) ≤ ‖w‖ ^ 2 := by
    have hts := hasSum_norm_sq_periodicBoxMeasure hL.out w
    rw [← hts.tsum_eq]
    exact hts.summable.le_tsum k fun _ _ ↦ mul_nonneg (pow_nonneg hL.out.le d) (by positivity)
  have hstep {c : Lp ℝ 2 (periodicBoxMeasure d L) → ℝ}
      (hc : ∀ w, L ^ d * c w ^ 2 ≤ ‖w‖ ^ 2) (hsub : ∀ w₁ w₂, c (w₁ - w₂) = c w₁ - c w₂) :
      Tendsto (fun n ↦ c (u n)) atTop (𝓝 (c v)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hLd : 0 < Real.sqrt (L ^ d) := Real.sqrt_pos.2 (pow_pos hL.out d)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hv (ε * Real.sqrt (L ^ d)) (mul_pos hε hLd)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, ← hsub]
    have hdist : ‖u n - v‖ < ε * Real.sqrt (L ^ d) := by simpa [dist_eq_norm] using hN n hn
    have hsq : L ^ d * |c (u n - v)| ^ 2 < L ^ d * ε ^ 2 := by
      rw [sq_abs]
      have h2 : ‖u n - v‖ ^ 2 < L ^ d * ε ^ 2 := by
        calc ‖u n - v‖ ^ 2 < (ε * Real.sqrt (L ^ d)) ^ 2 := by
              nlinarith [norm_nonneg (u n - v), mul_pos hε hLd]
          _ = L ^ d * ε ^ 2 := by rw [mul_pow, Real.sq_sqrt (pow_nonneg hL.out.le d), mul_comm]
      linarith [hc (u n - v)]
    have hsq' : |c (u n - v)| ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left hsq (pow_nonneg hL.out.le d)
    nlinarith [abs_nonneg (c (u n - v))]
  exact ⟨hstep (c := fun w ↦ torusCosCoeff w k)
      (fun w ↦ by nlinarith [hbound w, pow_pos hL.out d, sq_nonneg (torusSinCoeff w k)])
      (fun w₁ w₂ ↦ torusCosCoeff_sub_periodic hL.out w₁ w₂ k),
    hstep (c := fun w ↦ torusSinCoeff w k)
      (fun w ↦ by nlinarith [hbound w, pow_pos hL.out d, sq_nonneg (torusCosCoeff w k)])
      (fun w₁ w₂ ↦ torusSinCoeff_sub_periodic hL.out w₁ w₂ k)⟩

end UnconditionalOrder

section NonnegHilbert

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ} [hs : Fact (0 ≤ s)]

/-- The `L²` norm is bounded by the `H^s` norm when `0 ≤ s`: `‖u.val‖ ≤ ‖u‖`. -/
theorem norm_val_le (u : PeriodicSobolevReal d L s) : ‖u.val‖ ≤ ‖u‖ := by
  have hsq : ‖u.val‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    hasSum_le (fun k ↦ by
      have h1 : 1 ≤ (1 + periodicFreqSq L k) ^ s :=
        Real.one_le_rpow (one_le_one_add_periodicFreqSq L k) hs.out
      calc L ^ d * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)
          = L ^ d * 1 * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by ring
        _ ≤ L ^ d * (1 + periodicFreqSq L k) ^ s *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (pow_nonneg hL.out.le d))
              (by positivity))
      (hasSum_norm_sq_periodicBoxMeasure hL.out u.val) (hasSum_norm_sq u)
  nlinarith [norm_nonneg u.val, norm_nonneg u]

/-- Continuous linear inclusion into `Lp ℝ 2 (periodicBoxMeasure d L)` for `0 ≤ s`. -/
def toL2 : PeriodicSobolevReal d L s →L[ℝ] Lp ℝ 2 (periodicBoxMeasure d L) :=
  LinearMap.mkContinuous ⟨⟨val, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ 1 fun u ↦ by
    rw [one_mul]; exact norm_val_le u

/-- Definitional unfolding of `PeriodicSobolevReal.toL2`. -/
theorem toL2_def :
    (toL2 (d := d) (L := L) (s := s) :
      PeriodicSobolevReal d L s → Lp ℝ 2 (periodicBoxMeasure d L)) = val := by rfl

@[simp, grind =]
theorem toL2_apply (u : PeriodicSobolevReal d L s) : toL2 u = u.val := by rfl

/-- Norm contractivity `‖toL2 u‖ ≤ ‖u‖` on `PeriodicSobolevReal d L s`. -/
theorem norm_toL2_le (u : PeriodicSobolevReal d L s) : ‖toL2 u‖ ≤ ‖u‖ := norm_val_le u

/-- `PeriodicSobolevReal d L s` is a complete real Hilbert space for `0 < L` and `0 ≤ s`. -/
instance instCompleteSpace : CompleteSpace (PeriodicSobolevReal d L s) := by
  have hiso : Isometry (toSeq (d := d) (L := L) (s := s)) :=
    AddMonoidHomClass.isometry_of_norm _ fun _ ↦ rfl
  refine (completeSpace_iff_isComplete_range hiso.isUniformInducing).2
    (IsSeqClosed.isClosed fun f y hf hfy ↦ ?_).isComplete
  choose u hu using hf
  have hucauchy : CauchySeq u := by
    have hf_c := hfy.cauchySeq; rw [Metric.cauchySeq_iff] at hf_c ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hf_c ε hε
    exact ⟨N, fun a ha b hb ↦ by rw [← hiso.dist_eq, hu a, hu b]; exact hN a ha b hb⟩
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    ((toL2 (d := d) (L := L) (s := s)).uniformContinuous.comp_cauchySeq hucauchy)
  have hcoeff (k : Fin d → ℤ) : Tendsto (fun n ↦ toSeq (u n) k) atTop
      (𝓝 (WithLp.toLp 2 (modeScale d L s k * torusCosCoeff v k,
        modeScale d L s k * torusSinCoeff v k) : WithLp 2 (ℝ × ℝ))) := by
    obtain ⟨hcos, hsin⟩ := tendsto_torusCoeff_of_tendsto_L2_real hv k
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.tendsto _).comp
      ((hcos.const_mul (modeScale d L s k)).prodMk_nhds (hsin.const_mul (modeScale d L s k)))
  have hy_eq (k : Fin d → ℤ) : y k = WithLp.toLp 2
      (modeScale d L s k * torusCosCoeff v k, modeScale d L s k * torusSinCoeff v k) := by
    have heval : Continuous (fun z : lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2 ↦ z k) :=
      Metric.continuous_iff.2 fun z ε hε ↦ ⟨ε, hε, fun w hw ↦ by
        rw [dist_eq_norm] at hw ⊢
        exact (lp.norm_apply_le_norm (by norm_num) (w - z) k).trans_lt hw⟩
    have h1 : Tendsto (fun n ↦ toSeq (u n) k) atTop (𝓝 (y k)) := by
      simpa only [Function.comp_def, hu] using (heval.tendsto y).comp hfy
    exact tendsto_nhds_unique h1 (hcoeff k)
  have hv_mem : MemPeriodicSobolevReal L s v := by
    rw [memPeriodicSobolevReal_iff]
    have hy_sum := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 y.2
    have hpos : L ^ d ≠ 0 := (pow_pos hL.out d).ne'
    refine (hy_sum.mul_left (L ^ d)⁻¹).congr fun k ↦ ?_
    rw [hy_eq k, ENNReal.toReal_ofNat, Real.rpow_two, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, mul_pow,
      modeScale_sq hL.out.le]
    field_simp [hpos]
  exact ⟨⟨v, hv_mem⟩, by ext k; exact (hy_eq k).symm⟩

/-- Synthesize `PeriodicSobolevReal d L s` (`0 ≤ s`) from even cosine and odd sine coefficients. -/
def ofRealFourierCoeffs (c sCoeff : (Fin d → ℤ) → ℝ)
    (hc : ∀ k, c (-k) = c k) (hsOdd : ∀ k, sCoeff (-k) = -sCoeff k)
    (hsum : Summable fun k : Fin d → ℤ ↦
      (1 + periodicFreqSq L k) ^ s * (c k ^ 2 + sCoeff k ^ 2)) :
    PeriodicSobolevReal d L s :=
  have hsum0 : Summable fun k : Fin d → ℤ ↦ c k ^ 2 + sCoeff k ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ le_mul_of_one_le_left (by positivity)
        (Real.one_le_rpow (one_le_one_add_periodicFreqSq L k) hs.out)) hsum
  ⟨UnitAddTorus.ofRealFourierCoeffs hL.out c sCoeff hsum0, hsum.congr fun k ↦ by
    rw [UnitAddTorus.torusCosCoeff_ofRealFourierCoeffs hL.out c sCoeff hc hsOdd hsum0 k,
      UnitAddTorus.torusSinCoeff_ofRealFourierCoeffs hL.out c sCoeff hc hsOdd hsum0 k]⟩

@[simp, grind =]
theorem torusCosCoeff_ofRealFourierCoeffs (c sCoeff : (Fin d → ℤ) → ℝ)
    (hc : ∀ k, c (-k) = c k) (hsOdd : ∀ k, sCoeff (-k) = -sCoeff k)
    (hsum : Summable fun k : Fin d → ℤ ↦
      (1 + periodicFreqSq L k) ^ s * (c k ^ 2 + sCoeff k ^ 2)) (k : Fin d → ℤ) :
    torusCosCoeff (ofRealFourierCoeffs (d := d) (L := L) (s := s) c sCoeff hc hsOdd hsum).val k =
      c k := UnitAddTorus.torusCosCoeff_ofRealFourierCoeffs hL.out c sCoeff hc hsOdd _ k

@[simp, grind =]
theorem torusSinCoeff_ofRealFourierCoeffs (c sCoeff : (Fin d → ℤ) → ℝ)
    (hc : ∀ k, c (-k) = c k) (hsOdd : ∀ k, sCoeff (-k) = -sCoeff k)
    (hsum : Summable fun k : Fin d → ℤ ↦
      (1 + periodicFreqSq L k) ^ s * (c k ^ 2 + sCoeff k ^ 2)) (k : Fin d → ℤ) :
    torusSinCoeff (ofRealFourierCoeffs (d := d) (L := L) (s := s) c sCoeff hc hsOdd hsum).val k =
      sCoeff k := UnitAddTorus.torusSinCoeff_ofRealFourierCoeffs hL.out c sCoeff hc hsOdd _ k

end NonnegHilbert

section ToLower

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

/-- Continuous linear inclusion `PeriodicSobolevReal d L s₂ →L[ℝ] PeriodicSobolevReal d L s₁`. -/
def toLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    PeriodicSobolevReal d L s₂ →L[ℝ] PeriodicSobolevReal d L s₁ :=
  LinearMap.mkContinuous ⟨⟨fun u ↦ ⟨u.val, u.mem.of_le h⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ 1
    fun u ↦ by
      rw [one_mul]
      let u' : PeriodicSobolevReal d L s₁ := ⟨u.val, u.mem.of_le h⟩
      have hsq : ‖u'‖ ^ 2 ≤ ‖u‖ ^ 2 := hasSum_le (fun k ↦ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_periodicFreqSq L k) h)
          (pow_nonneg hL.out.le d)) (by positivity)) (hasSum_norm_sq u') (hasSum_norm_sq u)
      change ‖u'‖ ≤ ‖u‖; nlinarith [norm_nonneg u', norm_nonneg u]

@[simp, grind =]
theorem val_toLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : PeriodicSobolevReal d L s₂) :
    (toLower h u).val = u.val := by rfl

/-- `PeriodicSobolevReal.toLower` commutes with `toL2`. -/
theorem toL2_toLower {s₁ s₂ : ℝ} [Fact (0 ≤ s₁)] [Fact (0 ≤ s₂)] (h : s₁ ≤ s₂)
    (u : PeriodicSobolevReal d L s₂) : toL2 (toLower h u) = toL2 u := by rfl

/-- `PeriodicSobolevReal.toLower` is norm-contractive: `‖toLower h u‖ ≤ ‖u‖`. -/
theorem norm_toLower_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : PeriodicSobolevReal d L s₂) :
    ‖toLower h u‖ ≤ ‖u‖ := by
  have hsq : ‖toLower h u‖ ^ 2 ≤ ‖u‖ ^ 2 := hasSum_le (fun k ↦ mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_periodicFreqSq L k) h)
      (pow_nonneg hL.out.le d)) (by positivity))
    (hasSum_norm_sq (toLower h u)) (hasSum_norm_sq u)
  nlinarith [norm_nonneg (toLower h u), norm_nonneg u]

@[simp, grind =] theorem toLower_refl {s : ℝ} (u : PeriodicSobolevReal d L s) :
    toLower le_rfl u = u := by rfl

@[simp, grind =]
theorem toLower_toLower {s₁ s₂ s₃ : ℝ} (h₁ : s₁ ≤ s₂) (h₂ : s₂ ≤ s₃)
    (u : PeriodicSobolevReal d L s₃) :
    toLower h₁ (toLower h₂ u) = toLower (h₁.trans h₂) u := by rfl

end ToLower

section EquivNat

/-- Isometric equivalence between `PeriodicSobolevReal d L (m : ℝ)` and `PeriodicSobolev d L m`. -/
def equivNat (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    PeriodicSobolevReal d L (m : ℝ) ≃ₗᵢ[ℝ] PeriodicSobolev d L m where
  toFun u := ⟨u.val, (memPeriodicSobolevReal_natCast_iff L m u.val).1 u.mem⟩
  invFun v := ⟨v.val, (memPeriodicSobolevReal_natCast_iff L m v.val).2 v.mem⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    let v : PeriodicSobolev d L m := ⟨u.val, (memPeriodicSobolevReal_natCast_iff L m u.val).1 u.mem⟩
    have hsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 :=
      ((PeriodicSobolev.hasSum_norm_sq v).congr_fun fun k ↦ by
        simp only [v, Real.rpow_natCast]).unique (hasSum_norm_sq u)
    change ‖v‖ = ‖u‖; nlinarith [norm_nonneg v, norm_nonneg u]

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]

@[simp, grind =] theorem val_equivNat (m : ℕ) (u : PeriodicSobolevReal d L (m : ℝ)) :
    (equivNat d L m u).val = u.val := by rfl

@[simp, grind =] theorem val_equivNat_symm (m : ℕ) (v : PeriodicSobolev d L m) :
    ((equivNat d L m).symm v).val = v.val := by rfl

/-- Compatibility of `equivNat` with `toLower` inclusions (`m₁ ≤ m₂`). -/
theorem equivNat_toLower {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (u : PeriodicSobolevReal d L (m₂ : ℝ)) :
    equivNat d L m₁ (toLower (Nat.cast_le.2 h) u) =
      PeriodicSobolev.toLower h (equivNat d L m₂ u) := by apply PeriodicSobolev.ext; simp

/-- Compatibility of `(equivNat).symm` with `toLower` inclusions (`m₁ ≤ m₂`). -/
theorem equivNat_symm_toLower {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (v : PeriodicSobolev d L m₂) :
    (equivNat d L m₁).symm (PeriodicSobolev.toLower h v) =
      toLower (Nat.cast_le.2 h) ((equivNat d L m₂).symm v) := by
  apply PeriodicSobolevReal.ext; simp

end EquivNat

end PeriodicSobolevReal

end RealOrderSobolev

/-! ### Supercritical Agmon $C^0$ Embedding for `PeriodicSobolevReal` -/

section AgmonReal

private theorem ne_neg_of_ne_zero {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) : k ≠ -k := fun h ↦
  hk (funext fun i ↦ eq_zero_of_neg_eq (by simpa only [Pi.neg_apply] using (congrFun h i).symm))

private theorem torusCoeff_realMode {d : ℕ} (c s : ℝ) (k n : Fin d → ℤ) :
    let f : UnitAddTorus (Fin d) → ℝ := fun x ↦ c * (mFourier k x).re - s * (mFourier k x).im
    torusCosCoeff f n =
      (if n = k then c / 2 + (if k = 0 then c / 2 else 0) else if n = -k then c / 2 else 0) ∧
    torusSinCoeff f n =
      (if n = k then (if k = 0 then 0 else s / 2) else if n = -k then -s / 2 else 0) := by
  intro f
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hsplit (x : UnitAddTorus (Fin d)) :
      ((f x : ℝ) : ℂ) = (((c : ℂ) + (s : ℂ) * I) * mFourier k x +
        ((c : ℂ) - (s : ℂ) * I) * mFourier (-k) x) / 2 := by
    have hre : (mFourier (-k) x).re = (mFourier k x).re := by rw [mFourier_neg]; simp
    have him : (mFourier (-k) x).im = -(mFourier k x).im := by rw [mFourier_neg]; simp
    apply Complex.ext
    · change c * (mFourier k x).re - s * (mFourier k x).im = _; simp [hre, him]
    · simp [hre, him]; ring
  have hint : Integrable (fun x : UnitAddTorus (Fin d) ↦ mFourier (-n) x * ((f x : ℝ) : ℂ)) :=
    ((mFourier (-n)).continuous.mul
      (Complex.continuous_ofReal.comp hf_cont)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hpair : ∫ x : UnitAddTorus (Fin d), mFourier (-n) x * ((f x : ℝ) : ℂ) =
      (((c : ℂ) + (s : ℂ) * I) * (if n = k then (1 : ℂ) else 0) +
        ((c : ℂ) - (s : ℂ) * I) * (if n = -k then (1 : ℂ) else 0)) / 2 := by
    have hfun : (fun x : UnitAddTorus (Fin d) ↦ mFourier (-n) x * ((f x : ℝ) : ℂ)) =
        fun x ↦ ((((c : ℂ) + (s : ℂ) * I) * mFourier (-n + k) x) +
          (((c : ℂ) - (s : ℂ) * I) * mFourier (-n + -k) x)) / 2 := by
      funext x; rw [hsplit x, mFourier_add, mFourier_add]; ring
    have hint1 : Integrable (fun x : UnitAddTorus (Fin d) ↦
        ((c : ℂ) + (s : ℂ) * I) * mFourier (-n + k) x) :=
      (continuous_const.mul (mFourier (-n + k)).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hint2 : Integrable (fun x : UnitAddTorus (Fin d) ↦
        ((c : ℂ) - (s : ℂ) * I) * mFourier (-n + -k) x) :=
      (continuous_const.mul (mFourier (-n + -k)).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [hfun, integral_div, integral_add hint1 hint2, integral_const_mul, integral_const_mul,
      TauCeti.UnitAddTorus.integral_mFourier, TauCeti.UnitAddTorus.integral_mFourier,
      if_congr ⟨neg_add_eq_zero.1, fun h ↦ by simp [h]⟩ rfl rfl,
      if_congr ⟨neg_add_eq_zero.1, fun h ↦ by simp [h]⟩ rfl rfl]
  have hcos_re : torusCosCoeff f n =
      (∫ x : UnitAddTorus (Fin d), mFourier (-n) x * ((f x : ℝ) : ℂ)).re := by
    rw [torusCosCoeff_def, show (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)).re =
        Complex.reCLM (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)) from rfl,
      ← Complex.reCLM.integral_comp_comm hint]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Complex.mul_re])
  have hsin_im : torusSinCoeff f n =
      (∫ x : UnitAddTorus (Fin d), mFourier (-n) x * ((f x : ℝ) : ℂ)).im := by
    rw [torusSinCoeff_def, show (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)).im =
        Complex.imCLM (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)) from rfl,
      ← Complex.imCLM.integral_comp_comm hint]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Complex.mul_im])
  refine ⟨?_, ?_⟩ <;> [rw [hcos_re, hpair]; rw [hsin_im, hpair]] <;>
    (by_cases hnk : n = k
     · subst hnk; by_cases hk0 : n = 0 <;> [subst hk0; skip] <;> simp [*, ne_neg_of_ne_zero]
     · by_cases hnnk : n = -k <;> [subst hnnk; skip] <;> simp [*])

private theorem exists_continuous_rep_of_summable_abs {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℝ 2 (periodicBoxMeasure d L))
    (hsum : Summable fun k : Fin d → ℤ ↦ |torusCosCoeff u k| + |torusSinCoeff u k|) :
    ∃ uCont : C(UnitAddTorus (Fin d), ℝ),
      (u : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L] uCont ∧
      ∀ x : UnitAddTorus (Fin d),
        |uCont x| ≤ ∑' k : Fin d → ℤ, (|torusCosCoeff u k| + |torusSinCoeff u k|) := by
  let term : (Fin d → ℤ) → C(UnitAddTorus (Fin d), ℝ) := fun k ↦
    ⟨fun x ↦ torusCosCoeff u k * (mFourier k x).re - torusSinCoeff u k * (mFourier k x).im,
      by fun_prop⟩
  have hterm_norm (k : Fin d → ℤ) : ‖term k‖ ≤ |torusCosCoeff u k| + |torusSinCoeff u k| := by
    rw [ContinuousMap.norm_le _ (by positivity)]; intro x
    change |torusCosCoeff u k * (mFourier k x).re - torusSinCoeff u k * (mFourier k x).im| ≤ _
    have hre := (Complex.abs_re_le_norm _).trans_eq (norm_mFourier_apply k x)
    have him := (Complex.abs_im_le_norm _).trans_eq (norm_mFourier_apply k x)
    calc |torusCosCoeff u k * (mFourier k x).re - torusSinCoeff u k * (mFourier k x).im|
        ≤ |torusCosCoeff u k| * |(mFourier k x).re| +
            |torusSinCoeff u k| * |(mFourier k x).im| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ |torusCosCoeff u k| * 1 + |torusSinCoeff u k| * 1 := by gcongr
      _ = _ := by ring
  have hterm_sum : Summable term := Summable.of_norm_bounded hsum hterm_norm
  let uCont : C(UnitAddTorus (Fin d), ℝ) := ∑' k : Fin d → ℤ, term k
  have huCont_norm : ‖uCont‖ ≤ ∑' k : Fin d → ℤ, (|torusCosCoeff u k| + |torusSinCoeff u k|) :=
    tsum_of_norm_bounded hsum.hasSum hterm_norm
  have huCont_memLp : MemLp (uCont : UnitAddTorus (Fin d) → ℝ) 2 (periodicBoxMeasure d L) :=
    uCont.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hcoeff_cont (w : UnitAddTorus (Fin d) → ℝ) (hw : Continuous w) (hwb : ∀ x, |w x| ≤ 1) :
      Continuous fun f : C(UnitAddTorus (Fin d), ℝ) ↦ ∫ x : UnitAddTorus (Fin d), w x • f x := by
    let φ : C(UnitAddTorus (Fin d), ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦ ∫ x, w x • f x
        map_add' := fun f g ↦ by
          simp only [ContinuousMap.coe_add, Pi.add_apply, smul_add]
          exact integral_add
            ((hw.smul f.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
            ((hw.smul g.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
        map_smul' := fun c f ↦ by
          simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_comm _ c, integral_smul,
            RingHom.id_apply] }
    exact (φ.mkContinuous 1 fun f ↦ by
      rw [one_mul]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const ‖f‖)
        (Eventually.of_forall fun x ↦ ?_)).trans_eq (by simp))
      change ‖w x • f x‖ ≤ ‖f‖; rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hwb x) (ContinuousMap.norm_coe_le_norm f x)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)).continuous
  have hu_eq_lp : u = huCont_memLp.toLp (uCont : UnitAddTorus (Fin d) → ℝ) := by
    refine eq_of_torusCoeff_eq_periodic hL (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL).1 huCont_memLp.coeFn_toLp)]
      let φ : C(UnitAddTorus (Fin d), ℝ) →+ ℝ :=
        ⟨⟨fun f ↦ torusCosCoeff (f : UnitAddTorus (Fin d) → ℝ) n, by simp [torusCosCoeff_def]⟩,
          fun f g ↦ torusCosCoeff_add
            (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
            (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) n⟩
      have hφ_cont : Continuous φ := by
        convert hcoeff_cont (fun x ↦ (mFourier (-n) x).re) (by fun_prop) fun x ↦
          (Complex.abs_re_le_norm _).trans_eq (norm_mFourier_apply _ x) using 1
        funext f; exact torusCosCoeff_def (f : UnitAddTorus (Fin d) → ℝ) n
      have hhs : HasSum (fun k ↦ φ (term k)) (torusCosCoeff (uCont : UnitAddTorus (Fin d) → ℝ) n) :=
        hterm_sum.hasSum.map φ hφ_cont
      symm; rw [← hhs.tsum_eq,
        tsum_eq_sum (s := {n, -n}) fun k hk ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          change torusCosCoeff (fun x ↦ torusCosCoeff u k * (mFourier k x).re -
            torusSinCoeff u k * (mFourier k x).im) n = 0
          rw [(torusCoeff_realMode (torusCosCoeff u k) (torusSinCoeff u k) k n).1]
          simp [Ne.symm hk.1, show n ≠ -k from fun h ↦ hk.2 (by rw [h, neg_neg])]]
      by_cases hn0 : n = 0
      · subst hn0
        rw [show ({(0 : Fin d → ℤ), -0} : Finset (Fin d → ℤ)) = {0} by simp, Finset.sum_singleton]
        change torusCosCoeff (fun x ↦ torusCosCoeff u 0 * (mFourier 0 x).re -
          torusSinCoeff u 0 * (mFourier 0 x).im) 0 = _
        rw [(torusCoeff_realMode _ _ 0 0).1]; simp
      · have hne := ne_neg_of_ne_zero hn0; rw [Finset.sum_pair hne]
        change torusCosCoeff (fun x ↦ torusCosCoeff u n * (mFourier n x).re -
            torusSinCoeff u n * (mFourier n x).im) n +
          torusCosCoeff (fun x ↦ torusCosCoeff u (-n) * (mFourier (-n) x).re -
            torusSinCoeff u (-n) * (mFourier (-n) x).im) n = _
        rw [(torusCoeff_realMode _ _ n n).1, (torusCoeff_realMode _ _ (-n) n).1]
        simp [hn0, hne, torusCosCoeff_neg]
    · rw [torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL).1 huCont_memLp.coeFn_toLp)]
      let φ : C(UnitAddTorus (Fin d), ℝ) →+ ℝ :=
        ⟨⟨fun f ↦ torusSinCoeff (f : UnitAddTorus (Fin d) → ℝ) n, by simp [torusSinCoeff_def]⟩,
          fun f g ↦ torusSinCoeff_add
            (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
            (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) n⟩
      have hφ_cont : Continuous φ := by
        convert hcoeff_cont (fun x ↦ (mFourier (-n) x).im) (by fun_prop) fun x ↦
          (Complex.abs_im_le_norm _).trans_eq (norm_mFourier_apply _ x) using 1
        funext f; exact torusSinCoeff_def (f : UnitAddTorus (Fin d) → ℝ) n
      have hhs : HasSum (fun k ↦ φ (term k)) (torusSinCoeff (uCont : UnitAddTorus (Fin d) → ℝ) n) :=
        hterm_sum.hasSum.map φ hφ_cont
      symm; rw [← hhs.tsum_eq,
        tsum_eq_sum (s := {n, -n}) fun k hk ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          change torusSinCoeff (fun x ↦ torusCosCoeff u k * (mFourier k x).re -
            torusSinCoeff u k * (mFourier k x).im) n = 0
          rw [(torusCoeff_realMode (torusCosCoeff u k) (torusSinCoeff u k) k n).2]
          simp [Ne.symm hk.1, show n ≠ -k from fun h ↦ hk.2 (by rw [h, neg_neg])]]
      by_cases hn0 : n = 0
      · subst hn0
        rw [show ({(0 : Fin d → ℤ), -0} : Finset (Fin d → ℤ)) = {0} by simp, Finset.sum_singleton]
        change torusSinCoeff (fun x ↦ torusCosCoeff u 0 * (mFourier 0 x).re -
          torusSinCoeff u 0 * (mFourier 0 x).im) 0 = _
        rw [(torusCoeff_realMode _ _ 0 0).2]; simp [torusSinCoeff_zero]
      · have hne := ne_neg_of_ne_zero hn0; rw [Finset.sum_pair hne]
        change torusSinCoeff (fun x ↦ torusCosCoeff u n * (mFourier n x).re -
            torusSinCoeff u n * (mFourier n x).im) n +
          torusSinCoeff (fun x ↦ torusCosCoeff u (-n) * (mFourier (-n) x).re -
            torusSinCoeff u (-n) * (mFourier (-n) x).im) n = _
        rw [(torusCoeff_realMode _ _ n n).2, (torusCoeff_realMode _ _ (-n) n).2]
        simp [hn0, hne, torusSinCoeff_neg]
  exact ⟨uCont, hu_eq_lp ▸ huCont_memLp.coeFn_toLp, fun x ↦
    ((Real.norm_eq_abs _).symm.trans_le (ContinuousMap.norm_coe_le_norm uCont x)).trans huCont_norm⟩

private theorem amgm_abs_cos_sin {c s w t : ℝ} (hw : 0 < w) (ht : 0 < t) :
    |c| + |s| ≤ t * w⁻¹ + (2 * t)⁻¹ * (w * (c ^ 2 + s ^ 2)) := by
  let a : ℝ := Real.sqrt (t * w⁻¹)
  let b : ℝ := Real.sqrt ((2 * t)⁻¹ * (w * (c ^ 2 + s ^ 2)))
  have ha2 : a ^ 2 = t * w⁻¹ := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = (2 * t)⁻¹ * (w * (c ^ 2 + s ^ 2)) := Real.sq_sqrt (by positivity)
  have h4ab : (2 * a * b) ^ 2 = 2 * (c ^ 2 + s ^ 2) := by
    calc (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
      _ = (4 * t * (2 * t)⁻¹) * (w⁻¹ * w) * (c ^ 2 + s ^ 2) := by rw [ha2, hb2]; ring
      _ = 2 * 1 * (c ^ 2 + s ^ 2) := by
            rw [inv_mul_cancel₀ hw.ne']; congr 1; field_simp [ht.ne']; ring
      _ = 2 * (c ^ 2 + s ^ 2) := by ring
  have h1 : (|c| + |s|) ^ 2 ≤ (2 * a * b) ^ 2 := by
    rw [h4ab]; nlinarith [sq_nonneg (|c| - |s|), sq_abs c, sq_abs s]
  have hlin : |c| + |s| ≤ 2 * a * b := by
    nlinarith [abs_nonneg c, abs_nonneg s, mul_nonneg (Real.sqrt_nonneg (t * w⁻¹))
      (Real.sqrt_nonneg ((2 * t)⁻¹ * (w * (c ^ 2 + s ^ 2))))]
  nlinarith [sq_nonneg (a - b), ha2, hb2]

private theorem opt_amgm_balance {E S Ld : ℝ} (hE : 0 < E) (hS : 0 < S) (hLd : 0 < Ld) :
    let t := Real.sqrt (E ^ 2 / (2 * Ld * S))
    t * S + (2 * t)⁻¹ * (E ^ 2 / Ld) = Real.sqrt (2 * S / Ld) * E := by
  intro t
  have ht_pos : 0 < t := Real.sqrt_pos.2 (by positivity)
  have hsq_eq : (t * S + (2 * t)⁻¹ * (E ^ 2 / Ld)) ^ 2 = (Real.sqrt (2 * S / Ld) * E) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have ht2 : t ^ 2 = E ^ 2 / (2 * Ld * S) := Real.sq_sqrt (by positivity)
    have hstep : (t * S + (2 * t)⁻¹ * (E ^ 2 / Ld)) ^ 2 =
        t ^ 2 * S ^ 2 + S * (E ^ 2 / Ld) + (4 * t ^ 2)⁻¹ * (E ^ 2 / Ld) ^ 2 := by
      field_simp [ht_pos.ne']; ring
    rw [hstep, ht2]; field_simp [hLd.ne', hS.ne', hE.ne']; ring
  nlinarith [show 0 ≤ t * S + (2 * t)⁻¹ * (E ^ 2 / Ld) by positivity,
    show 0 ≤ Real.sqrt (2 * S / Ld) * E by positivity]

namespace PeriodicSobolevReal

/-- **Supercritical Agmon $C^0$ / $L^\infty$ embedding for real-order periodic Sobolev spaces**:
when `(d : ℝ) / 2 < s` and `0 < L`, there exists `C > 0` such that every
`u : PeriodicSobolevReal d L s` admits `uCont : C(UnitAddTorus (Fin d), ℝ)` agreeing a.e. with
`u.val` and satisfying `∀ x, |uCont x| ≤ C * ‖u‖`. -/
theorem exists_continuous_rep_of_gt_half_dim {d : ℕ} {L s : ℝ} [hL : Fact (0 < L)]
    (hs : (d : ℝ) / 2 < s) :
    ∃ C > 0, ∀ u : PeriodicSobolevReal d L s,
      ∃ uCont : C(UnitAddTorus (Fin d), ℝ),
        (u.val : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L] uCont ∧
        ∀ x : UnitAddTorus (Fin d), |uCont x| ≤ C * ‖u‖ := by
  have hS_sum := summable_inv_one_add_periodicFreqSq_rpow hL.out hs
  let S : ℝ := ∑' k : Fin d → ℤ, (1 + periodicFreqSq L k) ^ (-s)
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (by simp : (0 : ℝ) < (1 + periodicFreqSq (d := d) L 0) ^ (-s))
      (hS_sum.le_tsum 0 fun k _ ↦ (Real.rpow_pos_of_pos
        (lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)) _).le)
  have hLd_pos : 0 < L ^ d := pow_pos hL.out d
  refine ⟨Real.sqrt (2 * S / L ^ d), Real.sqrt_pos.2 (by positivity), fun u ↦ ?_⟩
  have hnorm_sum := (memPeriodicSobolevReal_iff L s u.val).1 u.mem
  have hpt_amgm (t : ℝ) (ht : 0 < t) (k : Fin d → ℤ) :
      |torusCosCoeff u.val k| + |torusSinCoeff u.val k| ≤
        t * (1 + periodicFreqSq L k) ^ (-s) +
          (2 * t)⁻¹ * ((1 + periodicFreqSq L k) ^ s *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := by
    have hbase := lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
    rw [Real.rpow_neg hbase.le]
    exact amgm_abs_cos_sin (Real.rpow_pos_of_pos hbase s) ht
  have hsum_abs : Summable fun k : Fin d → ℤ ↦ |torusCosCoeff u.val k| + |torusSinCoeff u.val k| :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (hpt_amgm 1 zero_lt_one)
      ((hS_sum.mul_left 1).add (hnorm_sum.mul_left (2 * 1)⁻¹))
  obtain ⟨uCont, hae, hpt⟩ := exists_continuous_rep_of_summable_abs hL.out u.val hsum_abs
  refine ⟨uCont, hae, fun x ↦ (hpt x).trans ?_⟩
  by_cases hu0 : ‖u‖ = 0
  · obtain rfl : u = 0 := norm_eq_zero.1 hu0
    have hzero : (fun k : Fin d → ℤ ↦ |torusCosCoeff (0 : PeriodicSobolevReal d L s).val k| +
        |torusSinCoeff (0 : PeriodicSobolevReal d L s).val k|) = fun _ ↦ 0 := funext fun k ↦ by
      rw [val_zero, torusCosCoeff_zero_periodic hL.out, torusSinCoeff_zero_periodic hL.out]; simp
    rw [hzero, tsum_zero, hu0, mul_zero]
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    let t : ℝ := Real.sqrt (‖u‖ ^ 2 / (2 * L ^ d * S))
    have ht_pos : 0 < t := Real.sqrt_pos.2 (by positivity)
    have hE : ∑' k : Fin d → ℤ, (1 + periodicFreqSq L k) ^ s *
        (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) = ‖u‖ ^ 2 / L ^ d := by
      rw [eq_div_iff hLd_pos.ne', mul_comm, ← norm_sq_eq_tsum u]
    calc ∑' k : Fin d → ℤ, (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|)
        ≤ t * S + (2 * t)⁻¹ * (‖u‖ ^ 2 / L ^ d) := by
          refine (hsum_abs.tsum_le_tsum (hpt_amgm t ht_pos)
            ((hS_sum.mul_left t).add (hnorm_sum.mul_left (2 * t)⁻¹))).trans_eq ?_
          rw [(hS_sum.mul_left t).tsum_add (hnorm_sum.mul_left (2 * t)⁻¹),
            tsum_mul_left, tsum_mul_left, hE]
      _ = Real.sqrt (2 * S / L ^ d) * ‖u‖ := opt_amgm_balance hu_pos hS_pos hLd_pos

/-- Two-dimensional specialization of the supercritical Agmon $C^0$ embedding for any `1 < s`. -/
theorem exists_continuous_rep_of_one_lt_two {L s : ℝ} [Fact (0 < L)] (hs : 1 < s) :
    ∃ C > 0, ∀ u : PeriodicSobolevReal 2 L s,
      ∃ uCont : C(UnitAddTorus (Fin 2), ℝ),
        (u.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 L] uCont ∧
        ∀ x : UnitAddTorus (Fin 2), |uCont x| ≤ C * ‖u‖ :=
  exists_continuous_rep_of_gt_half_dim (d := 2) (by norm_num; exact hs)

end PeriodicSobolevReal

/-! ### Part 2. Evolution Space $X_s = C^1([0, T]; E)$ and Evolution Norm -/

section EvolutionSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Membership predicate for the $C^1([0, T]; E)$ evolution space $X_s$. -/
def MemEvolutionC1 (T : ℝ) (u : ℝ → E) : Prop :=
  ContDiffOn ℝ 1 u (Set.Icc 0 T)

/-- Definitional unfolding of `MemEvolutionC1`. -/
theorem memEvolutionC1_def (T : ℝ) (u : ℝ → E) :
    MemEvolutionC1 T u ↔ ContDiffOn ℝ 1 u (Set.Icc 0 T) := Iff.rfl

@[simp, grind =]
theorem memEvolutionC1_iff (T : ℝ) (u : ℝ → E) :
    MemEvolutionC1 T u ↔ ContDiffOn ℝ 1 u (Set.Icc 0 T) := Iff.rfl

/-- Evolution space norm `‖u‖_{X_s} = sup_{t ∈ [0, T]} √(‖u(t)‖² + ‖∂_t u(t)‖²)`. -/
def evolutionNorm (T : ℝ) (u : ℝ → E) : ℝ :=
  sSup ((fun t ↦ Real.sqrt (‖u t‖ ^ 2 + ‖derivWithin u (Set.Icc 0 T) t‖ ^ 2)) '' Set.Icc 0 T)

/-- Definitional unfolding of `evolutionNorm`. -/
theorem evolutionNorm_def (T : ℝ) (u : ℝ → E) :
    evolutionNorm T u =
      sSup ((fun t ↦ Real.sqrt (‖u t‖ ^ 2 + ‖derivWithin u (Set.Icc 0 T) t‖ ^ 2)) ''
        Set.Icc 0 T) := by rfl

private theorem continuousOn_evolutionEnergySq {T : ℝ} (hT : 0 < T) {u : ℝ → E}
    (hu : MemEvolutionC1 T u) :
    ContinuousOn (fun t ↦ ‖u t‖ ^ 2 + ‖derivWithin u (Set.Icc 0 T) t‖ ^ 2) (Set.Icc 0 T) :=
  (hu.continuousOn.norm.pow 2).add
    ((hu.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl).norm.pow 2)

/-- For `0 < T` and `MemEvolutionC1 T u`, the pointwise energy-root image is bounded above. -/
theorem evolutionNorm_image_bddAbove {T : ℝ} (hT : 0 < T) {u : ℝ → E} (hu : MemEvolutionC1 T u) :
    BddAbove ((fun t ↦ Real.sqrt (‖u t‖ ^ 2 + ‖derivWithin u (Set.Icc 0 T) t‖ ^ 2)) ''
      Set.Icc 0 T) :=
  isCompact_Icc.bddAbove_image
    (Real.continuous_sqrt.comp_continuousOn (continuousOn_evolutionEnergySq hT hu))

/-- Nonnegativity of `evolutionNorm T u` when `0 < T` and `MemEvolutionC1 T u`. -/
theorem evolutionNorm_nonneg {T : ℝ} (hT : 0 < T) {u : ℝ → E} (hu : MemEvolutionC1 T u) :
    0 ≤ evolutionNorm T u :=
  le_csSup_of_le (evolutionNorm_image_bddAbove hT hu)
    (Set.mem_image_of_mem _ (Set.left_mem_Icc.2 hT.le)) (Real.sqrt_nonneg _)

/-- Pointwise bound `√(‖u(t)‖² + ‖∂_t u(t)‖²) ≤ evolutionNorm T u` for `t ∈ [0, T]`. -/
theorem sqrt_norm_sq_add_derivWithin_sq_le_evolutionNorm {T : ℝ} (hT : 0 < T) {u : ℝ → E}
    (hu : MemEvolutionC1 T u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Real.sqrt (‖u t‖ ^ 2 + ‖derivWithin u (Set.Icc 0 T) t‖ ^ 2) ≤ evolutionNorm T u :=
  le_csSup (evolutionNorm_image_bddAbove hT hu) (Set.mem_image_of_mem _ ht)

/-- Upper-bound introduction rule for `evolutionNorm T u` from a uniform squared bound `B²`. -/
theorem evolutionNorm_le_of_sq_le {T : ℝ} (hT : 0 ≤ T) {u : ℝ → E} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ t ∈ Set.Icc 0 T, ‖u t‖ ^ 2 + ‖derivWithin u (Set.Icc 0 T) t‖ ^ 2 ≤ B ^ 2) :
    evolutionNorm T u ≤ B := by
  refine csSup_le ((Set.nonempty_Icc.2 hT).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (Real.sqrt_le_sqrt (hbound t ht)).trans_eq (Real.sqrt_sq hB)

/-- Squared evolution norm identity:
`evolutionNorm T u ^ 2 = sup_{t ∈ [0, T]} (‖u(t)‖² + ‖∂_t u(t)‖²)` for `0 < T`. -/
theorem evolutionNorm_sq_eq_sSup {T : ℝ} (hT : 0 < T) {u : ℝ → E} (hu : MemEvolutionC1 T u) :
    evolutionNorm T u ^ 2 =
      sSup ((fun t ↦ ‖u t‖ ^ 2 + ‖derivWithin u (Set.Icc 0 T) t‖ ^ 2) '' Set.Icc 0 T) := by
  let g : ℝ → ℝ := fun t ↦ ‖u t‖ ^ 2 + ‖derivWithin u (Set.Icc 0 T) t‖ ^ 2
  have hg_cont := continuousOn_evolutionEnergySq hT hu
  obtain ⟨t₀, ht₀, hsup_eq, -⟩ :=
    isCompact_Icc.exists_sSup_image_eq_and_ge (Set.nonempty_Icc.2 hT.le) hg_cont
  have hS_nonneg : 0 ≤ sSup (g '' Set.Icc 0 T) := hsup_eq.symm ▸ by positivity
  have heq : evolutionNorm T u = Real.sqrt (sSup (g '' Set.Icc 0 T)) := le_antisymm
    (evolutionNorm_le_of_sq_le hT.le (Real.sqrt_nonneg _) fun t ht ↦ by
      rw [Real.sq_sqrt hS_nonneg]
      exact le_csSup (isCompact_Icc.bddAbove_image hg_cont) (Set.mem_image_of_mem g ht))
    (hsup_eq ▸ sqrt_norm_sq_add_derivWithin_sq_le_evolutionNorm hT hu ht₀)
  rw [heq, Real.sq_sqrt hS_nonneg]

end EvolutionSpace

/-! ### Part 3. Trigonometric Polynomial Space $S_N$ and 2D Discrete Brézis--Gallouët Bound -/

/-- Symmetric $d$-dimensional discrete wavevector box `[-N, N]^d ⊆ ℤ^d`. -/
def freqBox (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Definitional unfolding of `freqBox`. -/
theorem freqBox_def (d N : ℕ) :
    freqBox d N = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ) := by rfl

@[simp, grind =]
theorem mem_freqBox_iff {d N : ℕ} {k : Fin d → ℤ} :
    k ∈ freqBox d N ↔ ∀ i : Fin d, -(N : ℤ) ≤ k i ∧ k i ≤ (N : ℤ) := by
  simp only [freqBox_def, Fintype.mem_piFinset, Finset.mem_Icc]

/-- The zero wavevector belongs to every rectangular frequency box `freqBox d N`. -/
theorem zero_mem_freqBox (d N : ℕ) : (0 : Fin d → ℤ) ∈ freqBox d N := by
  rw [mem_freqBox_iff]; intro _; simp

/-- Negation invariance of membership in the symmetric frequency box `freqBox d N`. -/
theorem neg_mem_freqBox_iff {d N : ℕ} {k : Fin d → ℤ} :
    -k ∈ freqBox d N ↔ k ∈ freqBox d N := by
  simp only [mem_freqBox_iff, Pi.neg_apply]
  exact ⟨fun h i ↦ ⟨by linarith [(h i).2], by linarith [(h i).1]⟩,
    fun h i ↦ ⟨by linarith [(h i).2], by linarith [(h i).1]⟩⟩

/-- Membership predicate for the trigonometric polynomial space $S_N$. -/
def MemTrigPoly {d : ℕ} {L : ℝ} (N : ℕ) (u : Lp ℝ 2 (periodicBoxMeasure d L)) : Prop :=
  ∀ k ∉ freqBox d N, torusCosCoeff u k = 0 ∧ torusSinCoeff u k = 0

/-- Definitional unfolding of `MemTrigPoly`. -/
theorem memTrigPoly_def {d : ℕ} {L : ℝ} (N : ℕ) (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    MemTrigPoly N u ↔ ∀ k ∉ freqBox d N, torusCosCoeff u k = 0 ∧ torusSinCoeff u k = 0 := Iff.rfl

@[simp, grind =]
theorem memTrigPoly_iff {d : ℕ} {L : ℝ} (N : ℕ) (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    MemTrigPoly N u ↔ ∀ k ∉ freqBox d N, torusCosCoeff u k = 0 ∧ torusSinCoeff u k = 0 := Iff.rfl

/-- Every trigonometric polynomial in $S_N$ belongs to `MemPeriodicSobolevReal L s`. -/
theorem MemTrigPoly.memPeriodicSobolevReal {d : ℕ} {L : ℝ} {N : ℕ}
    {u : Lp ℝ 2 (periodicBoxMeasure d L)} (hu : MemTrigPoly N u) (s : ℝ) :
    MemPeriodicSobolevReal L s u :=
  summable_of_ne_finset_zero (s := freqBox d N) fun k hk ↦ by
    obtain ⟨hc, hs⟩ := hu k hk; simp [hc, hs]

private theorem sum_inv_one_add_periodicFreqSq_freqBox_two_le {L : ℝ} (hL : 0 < L) (N : ℕ) :
    ∑ k ∈ freqBox 2 N, (1 + periodicFreqSq L k)⁻¹ ≤
      max (9 : ℝ) (25 / (2 * Real.pi / L) ^ 2) * ((Nat.log 2 N + 2 : ℕ) : ℝ) := by
  let box : ℕ → Finset (Fin 2 → ℤ) := fun j ↦
    Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(2 ^ (j + 1) : ℤ)) (2 ^ (j + 1) : ℤ)
  let shell : ℕ → Finset (Fin 2 → ℤ) := fun j ↦
    if j = 0 then freqBox 2 1 else (box j).filter fun k ↦ ∃ i : Fin 2, (2 ^ j : ℤ) ≤ |k i|
  let c : ℝ := (2 * Real.pi / L) ^ 2
  have hc_pos : 0 < c := sq_pos_of_pos (div_pos (by positivity) hL)
  let K : ℝ := max (9 : ℝ) (25 / c)
  have hshell_le (j : ℕ) : ∑ k ∈ shell j, (1 + periodicFreqSq L k)⁻¹ ≤ K := by
    by_cases hj : j = 0
    · subst hj; simp only [shell, ↓reduceIte]
      have hcard1 : (freqBox 2 1).card = 9 := by
        simp only [freqBox_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        rw [Int.card_Icc]; rfl
      calc ∑ k ∈ freqBox 2 1, (1 + periodicFreqSq L k)⁻¹
          ≤ ∑ _k ∈ freqBox 2 1, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦
            inv_le_one_of_one_le₀ (one_le_one_add_periodicFreqSq L k)
        _ = 9 := by rw [Finset.sum_const, hcard1]; norm_num
        _ ≤ K := le_max_left _ _
    · simp only [shell, hj, ↓reduceIte]
      have hcard_box : ((box j).card : ℝ) ≤ 25 * (4 : ℝ) ^ j := by
        have hIcc : (Finset.Icc (-(2 ^ (j + 1) : ℤ)) (2 ^ (j + 1) : ℤ)).card =
            2 * 2 ^ (j + 1) + 1 := by
          rw [Int.card_Icc, show (2 ^ (j + 1) : ℤ) + 1 - -(2 ^ (j + 1) : ℤ) =
              ((2 * 2 ^ (j + 1) + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
        have hbox_card : (box j).card = (2 * 2 ^ (j + 1) + 1) ^ 2 := by
          simp only [box, Fintype.card_piFinset, hIcc, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
        rw [hbox_card, Nat.cast_pow]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        have hstep : ((2 * 2 ^ (j + 1) + 1 : ℕ) : ℝ) ≤ 5 * (2 : ℝ) ^ j := by
          push_cast; rw [pow_succ]; linarith
        calc ((2 * 2 ^ (j + 1) + 1 : ℕ) : ℝ) ^ 2
            ≤ (5 * (2 : ℝ) ^ j) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hstep 2
          _ = 25 * (4 : ℝ) ^ j := by rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]; norm_num
      have hterm : ∀ k ∈ (box j).filter (fun k ↦ ∃ i : Fin 2, (2 ^ j : ℤ) ≤ |k i|),
          (1 + periodicFreqSq L k)⁻¹ ≤ (c * (4 : ℝ) ^ j)⁻¹ := fun k hk ↦ by
        obtain ⟨-, ⟨i, hi⟩⟩ := Finset.mem_filter.1 hk
        have hki : (2 : ℝ) ^ j ≤ |(k i : ℝ)| := by exact_mod_cast hi
        have hsq : (4 : ℝ) ^ j ≤ (k i : ℝ) ^ 2 := by
          rw [← sq_abs, show (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 by
            rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num]
          exact pow_le_pow_left₀ (by positivity) hki 2
        have hfreq : c * (4 : ℝ) ^ j ≤ periodicFreqSq L k := by
          rw [periodicFreqSq_def]
          exact (show c * (4 : ℝ) ^ j ≤ (2 * Real.pi * (k i : ℝ) / L) ^ 2 by
            rw [show (2 * Real.pi * (k i : ℝ) / L) ^ 2 = c * (k i : ℝ) ^ 2 by dsimp [c]; ring]
            exact mul_le_mul_of_nonneg_left hsq hc_pos.le).trans
            (Finset.single_le_sum (f := fun r : Fin 2 ↦ (2 * Real.pi * (k r : ℝ) / L) ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
        exact inv_anti₀ (by positivity) (by linarith)
      calc ∑ k ∈ (box j).filter (fun k ↦ ∃ i : Fin 2, (2 ^ j : ℤ) ≤ |k i|),
            (1 + periodicFreqSq L k)⁻¹
          ≤ (((box j).filter (fun k ↦ ∃ i : Fin 2, (2 ^ j : ℤ) ≤ |k i|)).card : ℝ) *
              (c * (4 : ℝ) ^ j)⁻¹ := by simpa using Finset.sum_le_sum hterm
        _ ≤ (25 * (4 : ℝ) ^ j) * (c * (4 : ℝ) ^ j)⁻¹ :=
          mul_le_mul_of_nonneg_right
            ((Nat.cast_le.2 (Finset.card_filter_le _ _)).trans hcard_box) (by positivity)
        _ = 25 / c := by
          have h4ne : (4 : ℝ) ^ j ≠ 0 := by positivity
          field_simp [hc_pos.ne', h4ne]
        _ ≤ K := le_max_right _ _
  have hsub : freqBox 2 N ⊆ (Finset.range (Nat.log 2 N + 2)).biUnion shell := fun k hk ↦ by
    by_cases hk1 : k ∈ freqBox 2 1
    · exact Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 (by omega), by simp [shell, hk1]⟩
    · let M : ℕ := Finset.univ.sup fun i : Fin 2 ↦ (k i).natAbs
      have hM_gt1 : 1 < M := by
        by_contra hle; push Not at hle; apply hk1; rw [mem_freqBox_iff]; intro i
        have hi := (Finset.le_sup (f := fun r : Fin 2 ↦ (k r).natAbs) (Finset.mem_univ i)).trans hle
        exact abs_le.1 (by rw [← Int.natCast_natAbs]; exact_mod_cast hi)
      have hM_le_N : M ≤ N := Finset.sup_le fun i _ ↦ by
        have habs : |k i| ≤ (N : ℤ) := abs_le.2 ((mem_freqBox_iff.1 hk) i)
        rw [Int.abs_eq_natAbs] at habs
        exact Int.ofNat_le.1 habs
      let j : ℕ := Nat.log 2 M
      have hj_pos : 0 < j := Nat.log_pos (by norm_num) hM_gt1
      have hj_le : j ≤ Nat.log 2 N := Nat.log_mono_right hM_le_N
      refine Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 (by omega), ?_⟩
      simp only [shell, hj_pos.ne', ↓reduceIte, Finset.mem_filter, box, Fintype.mem_piFinset,
        Finset.mem_Icc]
      refine ⟨fun i ↦ abs_le.1 (by
        rw [← Int.natCast_natAbs]
        exact_mod_cast (Finset.le_sup (f := fun r : Fin 2 ↦ (k r).natAbs)
          (Finset.mem_univ i)).trans (Nat.lt_pow_succ_log_self (by norm_num) M).le), ?_⟩
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        fun i : Fin 2 ↦ (k i).natAbs
      refine ⟨i, ?_⟩; rw [← Int.natCast_natAbs]
      exact_mod_cast (hi ▸ Nat.pow_log_le_self 2 (by omega : M ≠ 0) : 2 ^ j ≤ (k i).natAbs)
  have hbiUnion_le (n : ℕ) :
      ∑ k ∈ (Finset.range n).biUnion shell, (1 + periodicFreqSq L k)⁻¹ ≤
        ∑ j ∈ Finset.range n, ∑ k ∈ shell j, (1 + periodicFreqSq L k)⁻¹ := by
    induction n with
    | zero => simp
    | succ m ihm =>
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.sum_insert Finset.notMem_range_self]
      have hident := Finset.sum_union_inter (s₁ := shell m)
        (s₂ := (Finset.range m).biUnion shell) (f := fun k ↦ (1 + periodicFreqSq L k)⁻¹)
      have hge : 0 ≤ ∑ k ∈ shell m ∩ (Finset.range m).biUnion shell,
          (1 + periodicFreqSq L k)⁻¹ := Finset.sum_nonneg fun k _ ↦
        inv_nonneg.2 (lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)).le
      linarith
  calc ∑ k ∈ freqBox 2 N, (1 + periodicFreqSq L k)⁻¹
      ≤ ∑ k ∈ (Finset.range (Nat.log 2 N + 2)).biUnion shell, (1 + periodicFreqSq L k)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
          inv_nonneg.2 (lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)).le
    _ ≤ ∑ j ∈ Finset.range (Nat.log 2 N + 2), ∑ k ∈ shell j, (1 + periodicFreqSq L k)⁻¹ :=
        hbiUnion_le _
    _ ≤ ∑ _j ∈ Finset.range (Nat.log 2 N + 2), K := Finset.sum_le_sum fun j _ ↦ hshell_le j
    _ = K * ((Nat.log 2 N + 2 : ℕ) : ℝ) := by simp [mul_comm]

/-- **2D discrete Brézis--Gallouët / Bernstein $L^\infty$-by-$H^1$ bound on $S_N$**:
for every period `L > 0`, there exists `C_bg > 0` depending only on `L` such that for every
`1 ≤ N` and every `u : PeriodicSobolev 2 L 1` with `MemTrigPoly N u.val`, `u` admits a continuous
representative `uCont : C(UnitAddTorus (Fin 2), ℝ)` agreeing `periodicBoxMeasure 2 L`-a.e. with
`u.val` and satisfying `∀ x, |uCont x| ≤ C_bg * √(Nat.log 2 N + 2) * ‖u‖`. -/
theorem exists_continuous_rep_memTrigPoly_le_sqrt_log (L : ℝ) [hL : Fact (0 < L)] :
    ∃ C_bg > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ u : PeriodicSobolev 2 L 1, MemTrigPoly N u.val →
      ∃ uCont : C(UnitAddTorus (Fin 2), ℝ),
        (u.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 L] uCont ∧
        ∀ x : UnitAddTorus (Fin 2),
          |uCont x| ≤ C_bg * Real.sqrt ((Nat.log 2 N + 2 : ℕ) : ℝ) * ‖u‖ := by
  let K : ℝ := max (9 : ℝ) (25 / (2 * Real.pi / L) ^ 2)
  have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hL2_pos : 0 < L ^ 2 := pow_pos hL.out 2
  let C_bg : ℝ := Real.sqrt (2 * K / L ^ 2)
  refine ⟨C_bg, Real.sqrt_pos.2 (by positivity), fun {N} _hN u hu ↦ ?_⟩
  have hsum_abs : Summable fun k : Fin 2 → ℤ ↦ |torusCosCoeff u.val k| + |torusSinCoeff u.val k| :=
    summable_of_ne_finset_zero (s := freqBox 2 N) fun k hk ↦ by
      obtain ⟨hc, hs⟩ := hu k hk; simp [hc, hs]
  obtain ⟨uCont, hae, hpt⟩ := exists_continuous_rep_of_summable_abs hL.out u.val hsum_abs
  refine ⟨uCont, hae, fun x ↦ (hpt x).trans ?_⟩
  rw [tsum_eq_sum (s := freqBox 2 N) fun k hk ↦ by obtain ⟨hc, hs⟩ := hu k hk; simp [hc, hs]]
  let SN : ℝ := ∑ k ∈ freqBox 2 N, (1 + periodicFreqSq L k)⁻¹
  have hSN_pos : 0 < SN := lt_of_lt_of_le (by simp : (0 : ℝ) < (1 + periodicFreqSq (d := 2) L 0)⁻¹)
    (Finset.single_le_sum (fun k _ ↦ inv_nonneg.2
      (lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)).le) (zero_mem_freqBox 2 N))
  have hSN_le := sum_inv_one_add_periodicFreqSq_freqBox_two_le hL.out N
  have hE_le : ∑ k ∈ freqBox 2 N, (1 + periodicFreqSq L k) *
      (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) ≤ ‖u‖ ^ 2 / L ^ 2 := by
    rw [le_div_iff₀ hL2_pos, mul_comm, PeriodicSobolev.norm_sq_eq_tsum u]
    refine mul_le_mul_of_nonneg_left ?_ hL2_pos.le
    exact (Finset.sum_congr rfl fun k _ ↦ by rw [pow_one]).trans_le
      (((memPeriodicSobolev_iff L 1 u.val).1 u.mem).sum_le_tsum (freqBox 2 N) fun k _ ↦
        mul_nonneg (one_add_periodicFreqSq_pow_pos L 1 k).le (by positivity))
  by_cases hu0 : ‖u‖ = 0
  · obtain rfl : u = 0 := norm_eq_zero.1 hu0
    have h0 : ∑ k ∈ freqBox 2 N, (|torusCosCoeff (0 : PeriodicSobolev 2 L 1).val k| +
        |torusSinCoeff (0 : PeriodicSobolev 2 L 1).val k|) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic hL.out,
          torusSinCoeff_zero_periodic hL.out]; simp
    rw [h0, hu0, mul_zero]
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    let t : ℝ := Real.sqrt (‖u‖ ^ 2 / (2 * L ^ 2 * SN))
    have ht_pos : 0 < t := Real.sqrt_pos.2 (by positivity)
    have hsum_bd : ∑ k ∈ freqBox 2 N, (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|) ≤
        Real.sqrt (2 * SN / L ^ 2) * ‖u‖ := by
      refine ((Finset.sum_le_sum fun k _ ↦ amgm_abs_cos_sin
        (lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)) ht_pos).trans ?_).trans_eq
        (opt_amgm_balance hu_pos hSN_pos hL2_pos)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      gcongr
    have hfin : Real.sqrt (2 * SN / L ^ 2) ≤ C_bg * Real.sqrt ((Nat.log 2 N + 2 : ℕ) : ℝ) := by
      dsimp only [C_bg]; rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by
        calc 2 * SN / L ^ 2 ≤ 2 * (K * ((Nat.log 2 N + 2 : ℕ) : ℝ)) / L ^ 2 := by gcongr
          _ = 2 * K / L ^ 2 * ((Nat.log 2 N + 2 : ℕ) : ℝ) := by ring)
    exact hsum_bd.trans (mul_le_mul_of_nonneg_right hfin hu_pos.le)

end AgmonReal

end Papers.arxiv_2102_06485
