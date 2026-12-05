module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Karanasos, A. Paraskevopoulos,
   T. Magdalinos, and A. Canepa, "A unified theory for ARMA models with varying coefficients:
   One solution fits all", arXiv:2110.06168 (v1), https://arxiv.org/abs/2110.06168. Original
   paper copyright (c) 2021 M. Karanasos, A. Paraskevopoulos, T. Magdalinos, and A. Canepa,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2110_06168.Hessenberg

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Core Analytic and Probabilistic Machinery for RC-AR($p$)

Supporting core for `Papers/arxiv_2110_06168/RandomCoeffAR.lean` (Section 7.2 of
`arXiv:2110.06168v1`, lines 1028–1053): Euclidean and induced spectral matrix norms
(`euclideanVecNorm`, `spectralNorm`), right-multiplied companion products (`revCompanionProd`,
`revCompanionProd_one`), the unconditional deterministic implication chain
(`rcar_implications_unconditional`, `rcar_implications_ae`), left/right random matrix products
and perpetuity sums (`leftProd`, `rightProd`, `perpSum`, `fwdSum`), i.i.d. distributional
symmetries, and the complete standard-axiom proof of Erhardsson's (2014) annulus–stopping-time–
Tonelli lemma (`ae_summable_of_ae_bdd_left`, `ae_summable_of_ae_bdd_right`).

## Main declarations (in `Papers.arxiv_2110_06168`)

- `euclideanVecNorm`, `spectralNorm`, `euclideanVecNorm_mulVec_le`, `spectralNorm_mul_le`,
  `spectralNorm_le_sum_abs`, `abs_apply_le_spectralNorm`, `tendsto_spectralNorm_zero_of_entrywise`.
- `revCompanionProd`, `revCompanionProd_one`, `rcar_implications_unconditional`,
  `rcar_implications_ae`.
- `leftProd`, `rightProd`, `perpSum`, `fwdSum`, `identDistrib_fwdSum_perpSum`,
  `ae_summable_of_ae_bdd_left`, `ae_summable_of_ae_bdd_right`.
-/

@[expose] public section

namespace Papers.arxiv_2110_06168

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Matrix ProbabilityTheory ENNReal Topology

/-! ### 1. Euclidean Vector Norm and Induced Matrix Spectral Norm -/

section Norms

/-- The Euclidean norm $|v| = \sqrt{\sum_i v_i^2}$ on `Fin p → ℝ`, realized via the canonical
`EuclideanSpace ℝ (Fin p)` norm. -/
noncomputable def euclideanVecNorm {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  ‖WithLp.toLp 2 v‖

/-- Definitional formula for `euclideanVecNorm`. -/
theorem euclideanVecNorm_def {p : ℕ} (v : Fin p → ℝ) :
    euclideanVecNorm v = ‖WithLp.toLp 2 v‖ := rfl

/-- The spectral norm $\|A\|$ on `Matrix (Fin p) (Fin p) ℝ`, defined as the operator norm induced
by the Euclidean norm on `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def spectralNorm {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖

/-- Definitional formula for `spectralNorm`. -/
theorem spectralNorm_def {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    spectralNorm A = ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ := rfl

/-- Nonnegativity of `euclideanVecNorm`. -/
theorem euclideanVecNorm_nonneg {p : ℕ} (v : Fin p → ℝ) : 0 ≤ euclideanVecNorm v :=
  norm_nonneg _

/-- Nonnegativity of `spectralNorm`. -/
theorem spectralNorm_nonneg {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) : 0 ≤ spectralNorm A :=
  norm_nonneg _

@[simp, grind =]
theorem euclideanVecNorm_zero {p : ℕ} : euclideanVecNorm (0 : Fin p → ℝ) = 0 := by
  simp [euclideanVecNorm_def]

@[simp, grind =]
theorem euclideanVecNorm_neg {p : ℕ} (v : Fin p → ℝ) :
    euclideanVecNorm (-v) = euclideanVecNorm v := by
  simp [euclideanVecNorm_def]

/-- Triangle inequality for `euclideanVecNorm`. -/
theorem euclideanVecNorm_add_le {p : ℕ} (u v : Fin p → ℝ) :
    euclideanVecNorm (u + v) ≤ euclideanVecNorm u + euclideanVecNorm v := by
  simpa [euclideanVecNorm_def] using norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

/-- Subtractive triangle inequality for `euclideanVecNorm`. -/
theorem euclideanVecNorm_sub_le {p : ℕ} (u v : Fin p → ℝ) :
    euclideanVecNorm (u - v) ≤ euclideanVecNorm u + euclideanVecNorm v := by
  simpa [euclideanVecNorm_def] using norm_sub_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

/-- Coordinate bound $|v_i| \le |v|$. -/
theorem abs_apply_le_euclideanVecNorm {p : ℕ} (v : Fin p → ℝ) (i : Fin p) :
    |v i| ≤ euclideanVecNorm v := by
  simpa [euclideanVecNorm_def, Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 v) i

/-- Upper bound $|v| \le \sum_i |v_i|$ by the $\ell^1$ norm. -/
theorem euclideanVecNorm_le_sum_abs {p : ℕ} (v : Fin p → ℝ) :
    euclideanVecNorm v ≤ ∑ i : Fin p, |v i| := by
  have hdecomp : WithLp.toLp 2 v = ∑ i : Fin p, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext i
    simp [EuclideanSpace.single, Pi.single_apply]
  rw [euclideanVecNorm_def, hdecomp]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin p)).1 i,
    mul_one]

/-- Euclidean norm of the first-coordinate vector `e0Vec p a` equals `|a|` for `1 ≤ p`. -/
theorem euclideanVecNorm_e0Vec {p : ℕ} (hp : 1 ≤ p) (a : ℝ) :
    euclideanVecNorm (e0Vec p a) = |a| := by
  have h : WithLp.toLp 2 (e0Vec p a) = a • EuclideanSpace.single (⟨0, hp⟩ : Fin p) (1 : ℝ) := by
    ext i
    simp only [e0Vec_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single,
      Pi.single_apply]
    by_cases hi : (i : ℕ) = 0
    · have hi' : i = ⟨0, hp⟩ := Fin.ext hi
      simp [hi']
    · have hi' : i ≠ ⟨0, hp⟩ := fun heq ↦ hi (congrArg Fin.val heq)
      simp [hi, hi']
  rw [euclideanVecNorm_def, h, norm_smul, Real.norm_eq_abs,
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin p)).1 ⟨0, hp⟩, mul_one]

/-- Matrix-vector norm bound $|A v| \le \|A\| |v|$. -/
theorem euclideanVecNorm_mulVec_le {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ) :
    euclideanVecNorm (A *ᵥ v) ≤ spectralNorm A * euclideanVecNorm v := by
  simpa [euclideanVecNorm_def, spectralNorm_def] using
    (Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm (WithLp.toLp 2 v)

/-- Submultiplicativity of the spectral norm: $\|A B\| \le \|A\| \|B\|$. -/
theorem spectralNorm_mul_le {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) :
    spectralNorm (A * B) ≤ spectralNorm A * spectralNorm B := by
  have hcomp : (Matrix.toEuclideanLin (A * B)).toContinuousLinearMap =
      (Matrix.toEuclideanLin A).toContinuousLinearMap.comp
        (Matrix.toEuclideanLin B).toContinuousLinearMap := by
    ext x i
    simp [Matrix.mulVec_mulVec]
  rw [spectralNorm_def, hcomp]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Spectral norm of the identity matrix is at most `1`. -/
theorem spectralNorm_one_le {p : ℕ} :
    spectralNorm (1 : Matrix (Fin p) (Fin p) ℝ) ≤ 1 := by
  rw [spectralNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  simp

/-- Entry-sum upper bound $\|A\| \le \sum_{i, j} |A_{ij}|$. -/
theorem spectralNorm_le_sum_abs {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    spectralNorm A ≤ ∑ i : Fin p, ∑ j : Fin p, |A i j| := by
  rw [spectralNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun x ↦ ?_
  have h1 : ‖(Matrix.toEuclideanLin A).toContinuousLinearMap x‖ =
      euclideanVecNorm (A *ᵥ x.ofLp) := rfl
  rw [h1]
  refine (euclideanVecNorm_le_sum_abs (A *ᵥ x.ofLp)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs (fun j ↦ A i j * x.ofLp j) Finset.univ).trans
    (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j) (abs_nonneg _)

/-- Entrywise lower bound $|A_{ij}| \le \|A\|$. -/
theorem abs_apply_le_spectralNorm {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    |A i j| ≤ spectralNorm A := by
  have hv : euclideanVecNorm (fun k : Fin p ↦ if k = j then (1 : ℝ) else 0) = 1 := by
    have h : WithLp.toLp 2 (fun k : Fin p ↦ if k = j then (1 : ℝ) else 0) =
        EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [EuclideanSpace.single]
    rw [euclideanVecNorm_def, h,
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin p)).1 j]
  have hmul : (A *ᵥ fun k : Fin p ↦ if k = j then (1 : ℝ) else 0) i = A i j := by
    simp [Matrix.mulVec, dotProduct]
  calc |A i j|
    _ = |(A *ᵥ fun k : Fin p ↦ if k = j then (1 : ℝ) else 0) i| := by rw [hmul]
    _ ≤ euclideanVecNorm (A *ᵥ fun k : Fin p ↦ if k = j then (1 : ℝ) else 0) :=
        abs_apply_le_euclideanVecNorm _ i
    _ ≤ spectralNorm A * euclideanVecNorm (fun k : Fin p ↦ if k = j then (1 : ℝ) else 0) :=
        euclideanVecNorm_mulVec_le A _
    _ = spectralNorm A := by rw [hv, mul_one]

/-- Entrywise convergence to `0` implies convergence of the spectral norm to `0`. -/
theorem tendsto_spectralNorm_zero_of_entrywise {α : Type*} {l : Filter α} {p : ℕ}
    {A : α → Matrix (Fin p) (Fin p) ℝ}
    (h : ∀ i j : Fin p, Tendsto (fun a ↦ A a i j) l (𝓝 0)) :
    Tendsto (fun a ↦ spectralNorm (A a)) l (𝓝 0) := by
  refine squeeze_zero (fun a ↦ spectralNorm_nonneg (A a))
    (fun a ↦ spectralNorm_le_sum_abs (A a)) ?_
  have hsum : Tendsto (fun a ↦ ∑ i : Fin p, ∑ j : Fin p, |A a i j|) l
      (𝓝 (∑ _i : Fin p, ∑ _j : Fin p, |(0 : ℝ)|)) :=
    tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ (h i j).abs
  simpa using hsum

/-- Continuity of `euclideanVecNorm`. -/
theorem continuous_euclideanVecNorm {p : ℕ} :
    Continuous (euclideanVecNorm (p := p)) :=
  continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ))

/-- Measurability of `euclideanVecNorm`. -/
theorem measurable_euclideanVecNorm {p : ℕ} :
    Measurable (euclideanVecNorm (p := p)) :=
  continuous_euclideanVecNorm.measurable

/-- Continuity of `spectralNorm`. -/
theorem continuous_spectralNorm {p : ℕ} :
    Continuous (spectralNorm (p := p)) := by
  let L : Matrix (Fin p) (Fin p) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toEuclideanLin.toLinearMap
  exact continuous_norm.comp L.continuous_of_finiteDimensional

/-- Measurability of `spectralNorm`. -/
theorem measurable_spectralNorm {p : ℕ} :
    Measurable (spectralNorm (p := p)) :=
  continuous_spectralNorm.measurable

end Norms

/-! ### 2. Right Companion Product, Unconditional Chain, and Matrix Product Primitives -/

section CompanionAndProducts

/-- Equivalence between `atTop` limits over `ℤ` and shifted `ℕ` sequences `s + n`. -/
theorem tendsto_int_atTop_iff_nat_shift {α : Type*} {l : Filter α} (f : ℤ → α) (s : ℤ) :
    Tendsto f atTop l ↔ Tendsto (fun n : ℕ ↦ f (s + n)) atTop l := by
  constructor
  · intro hf
    refine hf.comp ?_
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨(b - s).toNat, fun n hn ↦ by omega⟩
  · intro hf
    rw [tendsto_atTop'] at hf ⊢
    intro U hU
    obtain ⟨N, hN⟩ := hf U hU
    refine ⟨s + N, fun t ht ↦ ?_⟩
    have ht' : t = s + ((t - s).toNat : ℤ) := by omega
    rw [ht']
    exact hN (t - s).toNat (by omega)

/-- Right-multiplied companion matrix product
$\tilde{\mathbf{C}}_{t, s} = \mathbf{\Phi}_{s+1} \mathbf{\Phi}_{s+2} \cdots \mathbf{\Phi}_t$
(with $\tilde{\mathbf{C}}_{t, s} = I_p$ for $t \le s$). -/
def revCompanionProd {R : Type*} [CommRing R] (p : ℕ) (φ : ℕ → ℤ → R) (t s : ℤ) :
    Matrix (Fin p) (Fin p) R :=
  Nat.rec (1 : Matrix (Fin p) (Fin p) R)
    (fun k acc ↦ acc * companionMatrix p φ (s + (k + 1 : ℕ))) (t - s).toNat

/-- Definitional formula for `revCompanionProd`. -/
theorem revCompanionProd_def {R : Type*} [CommRing R] (p : ℕ) (φ : ℕ → ℤ → R) (t s : ℤ) :
    revCompanionProd p φ t s = Nat.rec (1 : Matrix (Fin p) (Fin p) R)
      (fun k acc ↦ acc * companionMatrix p φ (s + (k + 1 : ℕ))) (t - s).toNat := rfl

@[simp, grind =]
theorem revCompanionProd_of_le {R : Type*} [CommRing R] (p : ℕ) (φ : ℕ → ℤ → R) {t s : ℤ}
    (h : t ≤ s) : revCompanionProd p φ t s = 1 := by
  simp [revCompanionProd_def, Int.toNat_of_nonpos (sub_nonpos.mpr h)]

/-- Step relation for `revCompanionProd` when `s < t`:
$\tilde{\mathbf{C}}_{t, s} = \tilde{\mathbf{C}}_{t - 1, s} \mathbf{\Phi}_t$. -/
theorem revCompanionProd_succ {R : Type*} [CommRing R] (p : ℕ) (φ : ℕ → ℤ → R) {t s : ℤ}
    (hst : s < t) :
    revCompanionProd p φ t s = revCompanionProd p φ (t - 1) s * companionMatrix p φ t := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (t - s).toNat = k + 1 := ⟨(t - s).toNat - 1, by omega⟩
  rw [revCompanionProd_def, revCompanionProd_def, hk, show (t - 1 - s).toNat = k by omega]
  dsimp only; rw [show s + ((k + 1 : ℕ) : ℤ) = t by omega]

/-- Multiplicative splitting of `revCompanionProd`: for `s ≤ r ≤ t`,
$\tilde{\mathbf{C}}_{r, s} \tilde{\mathbf{C}}_{t, r} = \tilde{\mathbf{C}}_{t, s}$. -/
theorem revCompanionProd_mul_revCompanionProd {R : Type*} [CommRing R] (p : ℕ) (φ : ℕ → ℤ → R)
    {t r s : ℤ} (hsr : s ≤ r) (hrt : r ≤ t) :
    revCompanionProd p φ r s * revCompanionProd p φ t r = revCompanionProd p φ t s := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, t = r + k := ⟨(t - r).toNat, by omega⟩; subst hk
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : r < r + ((k + 1 : ℕ) : ℤ) := by omega
    have h2 : s < r + ((k + 1 : ℕ) : ℤ) := by omega
    have hsub : r + ((k + 1 : ℕ) : ℤ) - 1 = r + (k : ℤ) := by push_cast; ring
    rw [revCompanionProd_succ p φ h1, ← Matrix.mul_assoc, hsub, ih (by omega),
      ← hsub, ← revCompanionProd_succ p φ h2]

/-- For $p = 1$, $1 \times 1$ companion matrices commute, so `revCompanionProd` coincides with
`companionProd`. -/
theorem revCompanionProd_one {R : Type*} [CommRing R] (φ : ℕ → ℤ → R) (t s : ℤ) :
    revCompanionProd 1 φ t s = companionProd 1 φ t s := by
  by_cases hle : t ≤ s
  · simp [hle]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, t = s + k := ⟨(t - s).toNat, by omega⟩; subst hk
    clear hle
    induction k with
    | zero => simp
    | succ k ih =>
      have hlt : s < s + ((k + 1 : ℕ) : ℤ) := by omega
      have hsub : s + ((k + 1 : ℕ) : ℤ) - 1 = s + (k : ℤ) := by push_cast; ring
      rw [revCompanionProd_succ 1 φ hlt, companionProd_succ 1 φ hlt, hsub, ih]
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, mul_comm]

/-- **Unconditional deterministic chain (Remark after Theorem 6, line 1053)**: for any sequence
`v : ℕ → Fin p → ℝ`, absolute summability `(ii)` implies series convergence `(iii)`, which implies
convergence to `0` `(iv)`, which implies boundedness `(v)`. -/
theorem rcar_implications_unconditional {p : ℕ} (v : ℕ → Fin p → ℝ) :
    ((Summable fun n ↦ euclideanVecNorm (v n)) →
      ∃ L : Fin p → ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, v n) atTop (𝓝 L)) ∧
    ((∃ L : Fin p → ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, v n) atTop (𝓝 L)) →
      Tendsto v atTop (𝓝 0)) ∧
    (Tendsto v atTop (𝓝 0) →
      BddAbove (Set.range fun n ↦ euclideanVecNorm (v n))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hsum
    have hlp : Summable (fun n ↦ WithLp.toLp 2 (v n)) := Summable.of_norm hsum
    have hL : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, WithLp.toLp 2 (v n))
        atTop (𝓝 (∑' n, WithLp.toLp 2 (v n))) := hlp.hasSum.tendsto_sum_nat
    refine ⟨(∑' n, WithLp.toLp 2 (v n)).ofLp, ?_⟩
    have hcont : Continuous (WithLp.ofLp (p := 2) (V := Fin p → ℝ)) :=
      PiLp.continuous_ofLp 2 (fun _ : Fin p ↦ ℝ)
    have hcomp := (hcont.tendsto _).comp hL
    simpa [Function.comp_def] using hcomp
  · rintro ⟨L, hL⟩
    have hdiff : Tendsto (fun n ↦ (∑ k ∈ Finset.range (n + 1), v k) - ∑ k ∈ Finset.range n, v k)
        atTop (𝓝 (L - L)) :=
      (hL.comp (tendsto_add_atTop_nat 1)).sub hL
    simpa [Finset.sum_range_succ] using hdiff
  · intro hv
    have hnorm : Tendsto (fun n ↦ euclideanVecNorm (v n)) atTop (𝓝 0) := by
      have hcomp := (continuous_euclideanVecNorm.tendsto 0).comp hv
      simpa [Function.comp_def] using hcomp
    exact hnorm.bddAbove_range

/-- Almost-sure lift of the unconditional chain `(ii) → (iii) → (iv) → (v)`. -/
theorem rcar_implications_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ}
    (v : ℕ → Ω → Fin p → ℝ) :
    ((∀ᵐ ω ∂μ, Summable fun n ↦ euclideanVecNorm (v n ω)) →
      ∀ᵐ ω ∂μ, ∃ L : Fin p → ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, v n ω) atTop (𝓝 L)) ∧
    ((∀ᵐ ω ∂μ, ∃ L : Fin p → ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, v n ω) atTop (𝓝 L)) →
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ v n ω) atTop (𝓝 0)) ∧
    ((∀ᵐ ω ∂μ, Tendsto (fun n ↦ v n ω) atTop (𝓝 0)) →
      ∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ euclideanVecNorm (v n ω))) :=
  ⟨fun h ↦ h.mono fun ω hω ↦ (rcar_implications_unconditional (fun n ↦ v n ω)).1 hω,
   fun h ↦ h.mono fun ω hω ↦ (rcar_implications_unconditional (fun n ↦ v n ω)).2.1 hω,
   fun h ↦ h.mono fun ω hω ↦ (rcar_implications_unconditional (fun n ↦ v n ω)).2.2 hω⟩

/-- Left-multiplied matrix product `M (n - 1) * ⋯ * M 0` (identity for `n = 0`). -/
def leftProd {p : ℕ} (M : ℕ → Matrix (Fin p) (Fin p) ℝ) : ℕ → Matrix (Fin p) (Fin p) ℝ
  | 0 => 1
  | n + 1 => M n * leftProd M n

/-- Right-multiplied matrix product `M 0 * ⋯ * M (n - 1)` (identity for `n = 0`). -/
def rightProd {p : ℕ} (M : ℕ → Matrix (Fin p) (Fin p) ℝ) : ℕ → Matrix (Fin p) (Fin p) ℝ
  | 0 => 1
  | n + 1 => rightProd M n * M n

/-- Perpetuity partial sum $\sum_{k=0}^{n-1} (M_0 \cdots M_{k-1}) Q_k$. -/
def perpSum {p : ℕ} (M : ℕ → Matrix (Fin p) (Fin p) ℝ) (Q : ℕ → Fin p → ℝ) (n : ℕ) : Fin p → ℝ :=
  ∑ k ∈ Finset.range n, rightProd M k *ᵥ Q k

/-- Forward affine recursion sum `S_{n+1} = M_n S_n + Q_n` with `S_0 = 0`. -/
def fwdSum {p : ℕ} (M : ℕ → Matrix (Fin p) (Fin p) ℝ) (Q : ℕ → Fin p → ℝ) : ℕ → Fin p → ℝ
  | 0 => 0
  | n + 1 => M n *ᵥ fwdSum M Q n + Q n

@[simp]
theorem leftProd_zero {p : ℕ} (M : ℕ → Matrix (Fin p) (Fin p) ℝ) :
    leftProd M 0 = 1 := rfl

@[simp]
theorem leftProd_succ {p : ℕ} (M : ℕ → Matrix (Fin p) (Fin p) ℝ) (n : ℕ) :
    leftProd M (n + 1) = M n * leftProd M n := rfl

@[simp]
theorem rightProd_zero {p : ℕ} (M : ℕ → Matrix (Fin p) (Fin p) ℝ) :
    rightProd M 0 = 1 := rfl

@[simp]
theorem rightProd_succ {p : ℕ} (M : ℕ → Matrix (Fin p) (Fin p) ℝ) (n : ℕ) :
    rightProd M (n + 1) = rightProd M n * M n := rfl

/-- Definitional formula for `perpSum`. -/
theorem perpSum_def {p : ℕ} (M : ℕ → Matrix (Fin p) (Fin p) ℝ) (Q : ℕ → Fin p → ℝ)
    (n : ℕ) :
    perpSum M Q n = ∑ k ∈ Finset.range n, rightProd M k *ᵥ Q k := rfl

@[simp]
theorem perpSum_zero {p : ℕ} (M : ℕ → Matrix (Fin p) (Fin p) ℝ) (Q : ℕ → Fin p → ℝ) :
    perpSum M Q 0 = 0 := by
  simp [perpSum_def]

theorem perpSum_succ {p : ℕ} (M : ℕ → Matrix (Fin p) (Fin p) ℝ) (Q : ℕ → Fin p → ℝ)
    (n : ℕ) :
    perpSum M Q (n + 1) = perpSum M Q n + rightProd M n *ᵥ Q n := by
  simp [perpSum_def, Finset.sum_range_succ]

@[simp]
theorem fwdSum_zero {p : ℕ} (M : ℕ → Matrix (Fin p) (Fin p) ℝ) (Q : ℕ → Fin p → ℝ) :
    fwdSum M Q 0 = 0 := rfl

@[simp]
theorem fwdSum_succ {p : ℕ} (M : ℕ → Matrix (Fin p) (Fin p) ℝ) (Q : ℕ → Fin p → ℝ) (n : ℕ) :
    fwdSum M Q (n + 1) = M n *ᵥ fwdSum M Q n + Q n := rfl

/-- Splitting of `leftProd` under index addition. -/
theorem leftProd_add {p : ℕ} (M : ℕ → Matrix (Fin p) (Fin p) ℝ) (n m : ℕ) :
    leftProd M (n + m) = leftProd (fun j ↦ M (n + j)) m * leftProd M n := by
  induction m with
  | zero => simp [leftProd]
  | succ m ih => rw [Nat.add_succ, leftProd, leftProd, ih, Matrix.mul_assoc]

/-- Splitting of `rightProd` under index addition. -/
theorem rightProd_add {p : ℕ} (M : ℕ → Matrix (Fin p) (Fin p) ℝ) (n m : ℕ) :
    rightProd M (n + m) = rightProd M n * rightProd (fun j ↦ M (n + j)) m := by
  induction m with
  | zero => simp [rightProd]
  | succ m ih => rw [Nat.add_succ, rightProd, rightProd, ih, Matrix.mul_assoc]

/-- Increment identity for perpetuity partial sums:
`perpSum M Q (n + m) - perpSum M Q n = rightProd M n *ᵥ perpSum (M (n + ·)) (Q (n + ·)) m`. -/
theorem perpSum_add_sub {p : ℕ} (M : ℕ → Matrix (Fin p) (Fin p) ℝ) (Q : ℕ → Fin p → ℝ)
    (n m : ℕ) :
    perpSum M Q (n + m) - perpSum M Q n =
      rightProd M n *ᵥ perpSum (fun j ↦ M (n + j)) (fun j ↦ Q (n + j)) m := by
  simp only [perpSum, Finset.sum_range_add, add_sub_cancel_left, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rightProd_add, Matrix.mulVec_mulVec]

/-- Measurability of matrix multiplication on `Matrix (Fin p) (Fin p) ℝ`. -/
theorem measurable_matrix_mul {p : ℕ} :
    Measurable (fun ab : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ ↦ ab.1 * ab.2) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  exact (Matrix.measurable_apply.comp measurable_fst).mul
    (Matrix.measurable_apply.comp measurable_snd)

/-- Measurability of matrix-vector multiplication on `Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ)`. -/
theorem measurable_matrix_mulVec {p : ℕ} :
    Measurable (fun av : Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ) ↦ av.1 *ᵥ av.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  exact (Matrix.measurable_apply.comp measurable_fst).mul
    ((measurable_pi_apply j).comp measurable_snd)

/-- Measurability of `leftProd` of measurable random matrices. -/
theorem measurable_leftProd {α : Type*} [MeasurableSpace α] {p : ℕ}
    {M : ℕ → α → Matrix (Fin p) (Fin p) ℝ} (hM : ∀ n, Measurable (M n)) (n : ℕ) :
    Measurable (fun x ↦ leftProd (fun k ↦ M k x) n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_matrix_mul.comp ((hM n).prodMk ih)

/-- Measurability of `rightProd` of measurable random matrices. -/
theorem measurable_rightProd {α : Type*} [MeasurableSpace α] {p : ℕ}
    {M : ℕ → α → Matrix (Fin p) (Fin p) ℝ} (hM : ∀ n, Measurable (M n)) (n : ℕ) :
    Measurable (fun x ↦ rightProd (fun k ↦ M k x) n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_matrix_mul.comp (ih.prodMk (hM n))

/-- Measurability of `perpSum` of measurable random matrices and vectors. -/
theorem measurable_perpSum {α : Type*} [MeasurableSpace α] {p : ℕ}
    {M : ℕ → α → Matrix (Fin p) (Fin p) ℝ} {Q : ℕ → α → Fin p → ℝ}
    (hM : ∀ n, Measurable (M n)) (hQ : ∀ n, Measurable (Q n)) (n : ℕ) :
    Measurable (fun x ↦ perpSum (fun k ↦ M k x) (fun k ↦ Q k x) n) := by
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  exact measurable_matrix_mulVec.comp ((measurable_rightProd hM k).prodMk (hQ k))

/-- Measurability of `fwdSum` of measurable random matrices and vectors. -/
theorem measurable_fwdSum {α : Type*} [MeasurableSpace α] {p : ℕ}
    {M : ℕ → α → Matrix (Fin p) (Fin p) ℝ} {Q : ℕ → α → Fin p → ℝ}
    (hM : ∀ n, Measurable (M n)) (hQ : ∀ n, Measurable (Q n)) (n : ℕ) :
    Measurable (fun x ↦ fwdSum (fun k ↦ M k x) (fun k ↦ Q k x) n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (measurable_matrix_mulVec.comp ((hM n).prodMk ih)).add (hQ n)

private def leftProdFin {p : ℕ} :
    ∀ n, (Fin n → Matrix (Fin p) (Fin p) ℝ) → Matrix (Fin p) (Fin p) ℝ
  | 0, _ => 1
  | n + 1, A => A (Fin.last n) * leftProdFin n (fun i ↦ A i.castSucc)

private def rightProdFin {p : ℕ} :
    ∀ n, (Fin n → Matrix (Fin p) (Fin p) ℝ) → Matrix (Fin p) (Fin p) ℝ
  | 0, _ => 1
  | n + 1, A => rightProdFin n (fun i ↦ A i.castSucc) * A (Fin.last n)

private lemma rightProdFin_succ_head {p : ℕ} :
    ∀ (n : ℕ) (A : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ),
      rightProdFin (n + 1) A = A 0 * rightProdFin n (fun i ↦ A i.succ)
  | 0, A => by simp [rightProdFin]
  | n + 1, A => by
    rw [rightProdFin, rightProdFin_succ_head n (fun i ↦ A i.castSucc), Matrix.mul_assoc]
    rfl

private lemma leftProdFin_rev {p : ℕ} : ∀ (n : ℕ) (A : Fin n → Matrix (Fin p) (Fin p) ℝ),
    leftProdFin n (fun i ↦ A i.rev) = rightProdFin n A
  | 0, _ => rfl
  | n + 1, A => by
    rw [leftProdFin, Fin.rev_last, rightProdFin_succ_head]
    congr 1
    simpa [Fin.rev_castSucc] using leftProdFin_rev n (fun i ↦ A i.succ)

private lemma leftProdFin_eq_leftProd {p : ℕ} (M : ℕ → Matrix (Fin p) (Fin p) ℝ) :
    ∀ n, leftProdFin n (fun i ↦ M i) = leftProd M n
  | 0 => rfl
  | n + 1 => by
    rw [leftProdFin, leftProd, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [leftProdFin_eq_leftProd M n]

private lemma rightProdFin_eq_rightProd {p : ℕ} (M : ℕ → Matrix (Fin p) (Fin p) ℝ) :
    ∀ n, rightProdFin n (fun i ↦ M i) = rightProd M n
  | 0 => rfl
  | n + 1 => by
    rw [rightProdFin, rightProd, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [rightProdFin_eq_rightProd M n]

private lemma measurable_leftProdFin {p : ℕ} : ∀ n, Measurable (leftProdFin (p := p) n)
  | 0 => measurable_const
  | n + 1 => by
    have hstep : Measurable (fun (A : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ) (i : Fin n) ↦
        A i.castSucc) := Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc
    have h1 : Measurable (fun A : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ ↦ A (Fin.last n)) :=
      measurable_pi_apply (Fin.last n)
    exact measurable_matrix_mul.comp (h1.prodMk ((measurable_leftProdFin n).comp hstep))

private def fwdSumFin {p : ℕ} :
    ∀ n, (Fin n → Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ)) → Fin p → ℝ
  | 0, _ => 0
  | n + 1, x => (x (Fin.last n)).1 *ᵥ fwdSumFin n (fun i ↦ x i.castSucc) + (x (Fin.last n)).2

private def perpSumFin {p : ℕ} :
    ∀ n, (Fin n → Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ)) → Fin p → ℝ
  | 0, _ => 0
  | n + 1, x => (x 0).2 + (x 0).1 *ᵥ perpSumFin n (fun i ↦ x i.succ)

private lemma fwdSumFin_rev {p : ℕ} :
    ∀ (n : ℕ) (x : Fin n → Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ)),
      fwdSumFin n (fun i ↦ x i.rev) = perpSumFin n x
  | 0, _ => rfl
  | n + 1, x => by
    rw [fwdSumFin, Fin.rev_last, perpSumFin, add_comm]
    congr 1; congr 1
    simpa [Fin.rev_castSucc] using fwdSumFin_rev n (fun i ↦ x i.succ)

private lemma fwdSumFin_eq_fwdSum {p : ℕ} (M : ℕ → Matrix (Fin p) (Fin p) ℝ) (Q : ℕ → Fin p → ℝ) :
    ∀ n, fwdSumFin n (fun i ↦ (M i, Q i)) = fwdSum M Q n
  | 0 => rfl
  | n + 1 => by
    rw [fwdSumFin, fwdSum, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [fwdSumFin_eq_fwdSum M Q n]

private lemma perpSumFin_eq_perpSum {p : ℕ} (M : ℕ → Matrix (Fin p) (Fin p) ℝ) (Q : ℕ → Fin p → ℝ) :
    ∀ n, perpSumFin n (fun i ↦ (M i, Q i)) = perpSum M Q n
  | 0 => by simp [perpSumFin, perpSum]
  | n + 1 => by
    rw [perpSumFin, perpSum, Finset.sum_range_succ', rightProd, Matrix.one_mulVec, add_comm]
    congr 1
    have ih := perpSumFin_eq_perpSum (fun j ↦ M (j + 1)) (fun j ↦ Q (j + 1)) n
    dsimp only [Fin.val_zero, Fin.val_succ]
    rw [ih, perpSum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mulVec_mulVec, show rightProd M (k + 1) =
      M 0 * rightProd (fun j ↦ M (j + 1)) k from by
        have := rightProd_add M 1 k; simp only [rightProd, Matrix.one_mul] at this
        simpa [Nat.add_comm] using this]

private lemma measurable_fwdSumFin {p : ℕ} : ∀ n, Measurable (fwdSumFin (p := p) n)
  | 0 => measurable_const
  | n + 1 => by
    change Measurable (fun x : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ) ↦
      (x (Fin.last n)).1 *ᵥ fwdSumFin n (fun i ↦ x i.castSucc) + (x (Fin.last n)).2)
    exact (measurable_matrix_mulVec.comp
      ((measurable_fst.comp (measurable_pi_apply (Fin.last n))).prodMk
        ((measurable_fwdSumFin n).comp
          (Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc)))).add
      (measurable_snd.comp (measurable_pi_apply (Fin.last n)))

private lemma measurable_perpSumFin {p : ℕ} : ∀ n, Measurable (perpSumFin (p := p) n)
  | 0 => measurable_const
  | n + 1 => by
    change Measurable (fun x : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ) ↦
      (x 0).2 + (x 0).1 *ᵥ perpSumFin n (fun i ↦ x i.succ))
    exact (measurable_snd.comp (measurable_pi_apply 0)).add
      (measurable_matrix_mulVec.comp
        ((measurable_fst.comp (measurable_pi_apply 0)).prodMk
          ((measurable_perpSumFin n).comp
            (Measurable.of_eval fun i ↦ measurable_pi_apply i.succ))))

/-- Reindexing an i.i.d. sequence by any injective map preserves the infinite product law. -/
theorem identDistrib_of_iid_inj {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hmeas : ∀ n, Measurable (X n)) (hindep : iIndepFun X μ)
    (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    {f g : ι → ℕ} (hf : Function.Injective f) (hg : Function.Injective g) :
    IdentDistrib (fun ω (i : ι) ↦ X (f i) ω) (fun ω (i : ι) ↦ X (g i) ω) μ μ := by
  have hpi : μ.map (fun ω n ↦ X n ω) = Measure.infinitePi (fun _ : ℕ ↦ μ.map (X 0)) := by
    rw [hindep.map_fun_eq_infinitePi_map hmeas]
    congr 1; funext n; exact (hident n).map_eq
  have hlaw : ∀ {h : ι → ℕ}, Function.Injective h →
      μ.map (fun ω (i : ι) ↦ X (h i) ω) = Measure.infinitePi (fun _ : ι ↦ μ.map (X 0)) := by
    intro h hh
    have hcomp : (fun ω (i : ι) ↦ X (h i) ω) =
        (fun (u : ℕ → α) (i : ι) ↦ u (h i)) ∘ (fun ω n ↦ X n ω) := rfl
    rw [hcomp, ← Measure.map_map (Measurable.of_eval fun i ↦ measurable_pi_apply (h i))
        (Measurable.of_eval hmeas), hpi, Measure.map_infinitePi_infinitePi_of_inj hh]
  exact ⟨(Measurable.of_eval fun i ↦ hmeas (f i)).aemeasurable,
    (Measurable.of_eval fun i ↦ hmeas (g i)).aemeasurable, by rw [hlaw hf, hlaw hg]⟩

/-- For i.i.d. `(M_k, Q_k)`, the forward affine sum `fwdSum M Q n` has the same distribution as
the right-multiplied perpetuity partial sum `perpSum M Q n`. -/
theorem identDistrib_fwdSum_perpSum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} {M : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ}
    {Q : ℕ → Ω → Fin p → ℝ}
    (hM : ∀ n, Measurable (M n)) (hQ : ∀ n, Measurable (Q n))
    (hindep : iIndepFun (fun n ω ↦ (M n ω, Q n ω)) μ)
    (hident : ∀ n, IdentDistrib (fun ω ↦ (M n ω, Q n ω)) (fun ω ↦ (M 0 ω, Q 0 ω)) μ μ)
    (n : ℕ) :
    IdentDistrib (fun ω ↦ fwdSum (fun k ↦ M k ω) (fun k ↦ Q k ω) n)
      (fun ω ↦ perpSum (fun k ↦ M k ω) (fun k ↦ Q k ω) n) μ μ := by
  have hrev := (identDistrib_of_iid_inj (fun k ↦ (hM k).prodMk (hQ k)) hindep hident
    (f := fun i : Fin n ↦ (i : ℕ)) (g := fun i : Fin n ↦ (i.rev : ℕ))
    Fin.val_injective (Fin.val_injective.comp Fin.rev_injective)).comp (measurable_fwdSumFin n)
  have h1 : (fun ω ↦ fwdSumFin n fun i ↦ (M (i : ℕ) ω, Q (i : ℕ) ω)) =
      fun ω ↦ fwdSum (fun k ↦ M k ω) (fun k ↦ Q k ω) n := by
    funext ω; exact fwdSumFin_eq_fwdSum (fun k ↦ M k ω) (fun k ↦ Q k ω) n
  have h2 : (fun ω ↦ fwdSumFin n fun i ↦ (M (i.rev : ℕ) ω, Q (i.rev : ℕ) ω)) =
      fun ω ↦ perpSum (fun k ↦ M k ω) (fun k ↦ Q k ω) n := by
    funext ω
    rw [fwdSumFin_rev n (fun i : Fin n ↦ (M (i : ℕ) ω, Q (i : ℕ) ω)),
      perpSumFin_eq_perpSum (fun k ↦ M k ω) (fun k ↦ Q k ω) n]
  simpa only [Function.comp_def, h1, h2] using hrev

/-- Shift invariance of the law of `perpSum` for i.i.d. `(M_k, Q_k)`. -/
theorem identDistrib_perpSum_shift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} {M : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ}
    {Q : ℕ → Ω → Fin p → ℝ}
    (hM : ∀ n, Measurable (M n)) (hQ : ∀ n, Measurable (Q n))
    (hindep : iIndepFun (fun n ω ↦ (M n ω, Q n ω)) μ)
    (hident : ∀ n, IdentDistrib (fun ω ↦ (M n ω, Q n ω)) (fun ω ↦ (M 0 ω, Q 0 ω)) μ μ)
    (n m : ℕ) :
    IdentDistrib (fun ω ↦ perpSum (fun j ↦ M (n + j) ω) (fun j ↦ Q (n + j) ω) m)
      (fun ω ↦ perpSum (fun j ↦ M j ω) (fun j ↦ Q j ω) m) μ μ := by
  have hsh := (identDistrib_of_iid_inj (fun k ↦ (hM k).prodMk (hQ k)) hindep hident
    (f := fun i : Fin m ↦ n + (i : ℕ)) (g := fun i : Fin m ↦ (i : ℕ))
    (fun a b hab ↦ Fin.ext (Nat.add_left_cancel hab)) Fin.val_injective).comp
    (measurable_perpSumFin m)
  have h1 : (fun ω ↦ perpSumFin m fun i : Fin m ↦ (M (n + (i : ℕ)) ω, Q (n + (i : ℕ)) ω)) =
      fun ω ↦ perpSum (fun j ↦ M (n + j) ω) (fun j ↦ Q (n + j) ω) m := by
    funext ω; exact perpSumFin_eq_perpSum (fun j ↦ M (n + j) ω) (fun j ↦ Q (n + j) ω) m
  have h2 : (fun ω ↦ perpSumFin m fun i : Fin m ↦ (M (i : ℕ) ω, Q (i : ℕ) ω)) =
      fun ω ↦ perpSum (fun j ↦ M j ω) (fun j ↦ Q j ω) m := by
    funext ω; exact perpSumFin_eq_perpSum (fun j ↦ M j ω) (fun j ↦ Q j ω) m
  simpa only [Function.comp_def, h1, h2] using hsh

/-- Path prefix truncation on `Set.Iio n → α`, used for past-vs-future independence. -/
def truncPath {α : Type*} [Inhabited α] (n : ℕ) (f : Set.Iio n → α) (i : ℕ) : α :=
  if h : i < n then f ⟨i, h⟩ else default

/-- Measurability of `truncPath`. -/
theorem measurable_truncPath {α : Type*} [MeasurableSpace α] [Inhabited α] (n : ℕ) :
    Measurable (truncPath (α := α) n) :=
  Measurable.of_eval fun i ↦ by
    by_cases h : i < n
    · simpa [truncPath, h] using measurable_pi_apply (⟨i, h⟩ : Set.Iio n)
    · simp [truncPath, h]

/-- Path tail shift on `Set.Ici n → α`, used for past-vs-future independence. -/
def shiftPath {α : Type*} (n : ℕ) (g : Set.Ici n → α) (j : ℕ) : α :=
  g ⟨n + j, Nat.le_add_right n j⟩

/-- Measurability of `shiftPath`. -/
theorem measurable_shiftPath {α : Type*} [MeasurableSpace α] (n : ℕ) :
    Measurable (shiftPath (α := α) n) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply (⟨n + j, Nat.le_add_right n j⟩ : Set.Ici n)

/-- Agreement of `leftProd` under `truncPath` up to step `n`. -/
theorem leftProd_truncPath_eq {p : ℕ} {X : ℕ → Matrix (Fin p) (Fin p) ℝ} {n j : ℕ}
    (hj : j ≤ n) :
    leftProd (truncPath n fun i : Set.Iio n ↦ X i.1) j = leftProd X j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [leftProd, leftProd, ih (Nat.le_of_succ_le hj)]
    simp [truncPath, show j < n by omega]

/-- Agreement of `rightProd` under `truncPath` up to step `n`. -/
theorem rightProd_truncPath_eq {p : ℕ} {X : ℕ → Matrix (Fin p) (Fin p) ℝ} {n j : ℕ}
    (hj : j ≤ n) :
    rightProd (truncPath n fun i : Set.Iio n ↦ X i.1) j = rightProd X j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [rightProd, rightProd, ih (Nat.le_of_succ_le hj)]
    simp [truncPath, show j < n by omega]

/-- Agreement of `perpSum` under `truncPath` up to step `n`. -/
theorem perpSum_truncPath_eq {p : ℕ} {M : ℕ → Matrix (Fin p) (Fin p) ℝ} {Q : ℕ → Fin p → ℝ}
    {n j : ℕ} (hj : j ≤ n) :
    perpSum (fun i ↦ (truncPath n (fun r : Set.Iio n ↦ (M r.1, Q r.1)) i).1)
      (fun i ↦ (truncPath n (fun r : Set.Iio n ↦ (M r.1, Q r.1)) i).2) j = perpSum M Q j := by
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k < n := lt_of_lt_of_le (Finset.mem_range.mp hk) hj
  have h1 : rightProd (fun i ↦ (truncPath n (fun r : Set.Iio n ↦ (M r.1, Q r.1)) i).1) k =
      rightProd M k := by
    have hk' : k ≤ n := le_of_lt hkn
    clear hkn hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [rightProd, rightProd, ih (Nat.le_of_succ_le hk')]
      simp [truncPath, show k < n by omega]
  rw [h1]
  simp [truncPath, hkn]

end CompanionAndProducts

/-! ### 3. Erhardsson (2014) Annulus–Stopping-Time–Tonelli Lemma -/

section ErhardssonAnnulus

private def annulusHit {p : ℕ} (q : Fin p → ℝ) (a : ℝ) (B : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (n : ℕ) : Prop :=
  a / 2 < euclideanVecNorm (leftProd B n *ᵥ q) ∧ euclideanVecNorm (leftProd B n *ᵥ q) ≤ a

private def spacedVisit {p : ℕ} (q : Fin p → ℝ) (a : ℝ) (L : ℕ)
    (B : ℕ → Matrix (Fin p) (Fin p) ℝ) : ℕ → ℕ → Prop
  | 0, n => annulusHit q a B n ∧ ∀ j < n, ¬ annulusHit q a B j
  | k + 1, n => ∃ m, spacedVisit q a L B k m ∧ m + L ≤ n ∧ annulusHit q a B n ∧
      ∀ j, m + L ≤ j → j < n → ¬ annulusHit q a B j

private lemma spacedVisit_unique {p : ℕ} (q : Fin p → ℝ) (a : ℝ) (L : ℕ)
    (B : ℕ → Matrix (Fin p) (Fin p) ℝ) :
    ∀ k n₁ n₂, spacedVisit q a L B k n₁ → spacedVisit q a L B k n₂ → n₁ = n₂
  | 0, n₁, n₂, h₁, h₂ => by
    rcases lt_trichotomy n₁ n₂ with hlt | heq | hgt
    · exact absurd h₁.1 (h₂.2 n₁ hlt)
    · exact heq
    · exact absurd h₂.1 (h₁.2 n₂ hgt)
  | k + 1, n₁, n₂, ⟨m₁, hm₁, hle₁, hhit₁, hmin₁⟩, ⟨m₂, hm₂, hle₂, hhit₂, hmin₂⟩ => by
    have hm : m₁ = m₂ := spacedVisit_unique q a L B k m₁ m₂ hm₁ hm₂
    subst hm
    rcases lt_trichotomy n₁ n₂ with hlt | heq | hgt
    · exact absurd hhit₁ (hmin₂ n₁ hle₁ hlt)
    · exact heq
    · exact absurd hhit₂ (hmin₁ n₂ hle₂ hgt)

private lemma spacedVisit_ge_mul {p : ℕ} (q : Fin p → ℝ) (a : ℝ) (L : ℕ)
    (B : ℕ → Matrix (Fin p) (Fin p) ℝ) :
    ∀ k n, spacedVisit q a L B k n → k * L ≤ n
  | 0, _, _ => by simp
  | k + 1, n, ⟨m, hm, hle, _, _⟩ => by
    have := spacedVisit_ge_mul q a L B k m hm
    rw [Nat.succ_mul]; omega

private lemma spacedVisit_trunc_iff {p : ℕ} (q : Fin p → ℝ) (a : ℝ) (L : ℕ)
    (B : ℕ → Matrix (Fin p) (Fin p) ℝ) (N : ℕ) :
    ∀ k n, n ≤ N →
      (spacedVisit q a L (truncPath N fun i : Set.Iio N ↦ B i.1) k n ↔ spacedVisit q a L B k n)
  | 0, n, hn => by
    have hhit : ∀ j ≤ N, annulusHit q a (truncPath N fun i : Set.Iio N ↦ B i.1) j ↔
        annulusHit q a B j := fun j hj ↦ by
      simp only [annulusHit, leftProd_truncPath_eq hj]
    exact and_congr (hhit n hn) (forall_congr' fun j ↦
      imp_congr_right fun hj ↦ not_congr (hhit j (le_trans (le_of_lt hj) hn)))
  | k + 1, n, hn => by
    have hhit : ∀ j ≤ N, annulusHit q a (truncPath N fun i : Set.Iio N ↦ B i.1) j ↔
        annulusHit q a B j := fun j hj ↦ by
      simp only [annulusHit, leftProd_truncPath_eq hj]
    refine exists_congr fun m ↦ ?_
    by_cases hmn : m + L ≤ n
    · have hmN : m ≤ N := by omega
      exact and_congr (spacedVisit_trunc_iff q a L B N k m hmN)
        (and_congr Iff.rfl (and_congr (hhit n hn)
          (forall_congr' fun j ↦ imp_congr_right fun _ ↦ imp_congr_right fun hj ↦
            not_congr (hhit j (le_trans (le_of_lt hj) hn)))))
    · simp [hmn]

private lemma measurableSet_annulusHit {p : ℕ} (q : Fin p → ℝ) (a : ℝ) (n : ℕ) :
    MeasurableSet {B : ℕ → Matrix (Fin p) (Fin p) ℝ | annulusHit q a B n} := by
  have hm : Measurable (fun B : ℕ → Matrix (Fin p) (Fin p) ℝ ↦
      euclideanVecNorm (leftProd B n *ᵥ q)) :=
    measurable_euclideanVecNorm.comp (measurable_matrix_mulVec.comp
      ((measurable_leftProd (fun k ↦ measurable_pi_apply k) n).prodMk measurable_const))
  exact (measurableSet_lt measurable_const hm).inter (measurableSet_le hm measurable_const)

private lemma measurableSet_spacedVisit {p : ℕ} (q : Fin p → ℝ) (a : ℝ) (L : ℕ) :
    ∀ k n, MeasurableSet {B : ℕ → Matrix (Fin p) (Fin p) ℝ | spacedVisit q a L B k n}
  | 0, n => by
    have heq : {B : ℕ → Matrix (Fin p) (Fin p) ℝ | spacedVisit q a L B 0 n} =
        {B | annulusHit q a B n} ∩ ⋂ j : Fin n, {B | ¬ annulusHit q a B j} := by
      ext B; simp [spacedVisit, Fin.forall_iff]
    rw [heq]
    exact (measurableSet_annulusHit q a n).inter
      (MeasurableSet.iInter fun j ↦ (measurableSet_annulusHit q a j).compl)
  | k + 1, n => by
    have heq : {B : ℕ → Matrix (Fin p) (Fin p) ℝ | spacedVisit q a L B (k + 1) n} =
        ⋃ m : Fin (n + 1), ({B | spacedVisit q a L B k m} ∩ {B | (m : ℕ) + L ≤ n} ∩
          {B | annulusHit q a B n} ∩
          ⋂ j : ℕ, ⋂ (_ : (m : ℕ) + L ≤ j), ⋂ (_ : j < n), {B | ¬ annulusHit q a B j}) := by
      ext B
      simp only [Set.mem_ofPred_eq, spacedVisit, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨m, hm, hle, hhit, hmin⟩
        exact ⟨⟨m, by omega⟩, ⟨⟨⟨hm, hle⟩, hhit⟩, fun j h1 h2 ↦ hmin j h1 h2⟩⟩
      · rintro ⟨m, ⟨⟨⟨hm, hle⟩, hhit⟩, hmin⟩⟩
        exact ⟨m, hm, hle, hhit, fun j h1 h2 ↦ hmin j h1 h2⟩
    rw [heq]
    exact MeasurableSet.iUnion fun m ↦
      (((measurableSet_spacedVisit q a L k m).inter (MeasurableSet.const _)).inter
        (measurableSet_annulusHit q a n)).inter
        (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
          MeasurableSet.iInter fun _ ↦ (measurableSet_annulusHit q a j).compl)

private lemma lintegral_tsum_annulus_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} {M : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ}
    (hM : ∀ n, Measurable (M n)) (hindep : iIndepFun M μ)
    (hident : ∀ n, IdentDistrib (M n) (M 0) μ μ)
    {L : ℕ} (hL : 1 ≤ L) (q : Fin p → ℝ) {a : ℝ} :
    ∫⁻ ω, (∑' n : ℕ, ({ω' | annulusHit q a (fun i ↦ M i ω') n}).indicator (1 : Ω → ℝ≥0∞) ω) ∂μ ≤
      (L : ℝ≥0∞) / μ {ω | ∀ m ≥ L, spectralNorm (leftProd (fun i ↦ M i ω) m) ≤ 1 / 2} := by
  let E : Set (ℕ → Matrix (Fin p) (Fin p) ℝ) :=
    {B | ∀ m ≥ L, spectralNorm (leftProd B m) ≤ 1 / 2}
  have hE_meas : MeasurableSet E := by
    have hE_eq : E = ⋂ m : ℕ, ⋂ (_ : L ≤ m),
        {B : ℕ → Matrix (Fin p) (Fin p) ℝ | spectralNorm (leftProd B m) ≤ 1 / 2} := by
      ext B; simp [E]
    rw [hE_eq]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (measurable_spectralNorm.comp
        (measurable_leftProd (fun k ↦ measurable_pi_apply k) m)) measurable_const
  let r : ℝ≥0∞ := μ {ω | (fun i ↦ M i ω) ∈ E}
  by_cases hr0 : r = 0
  · change _ ≤ (L : ℝ≥0∞) / r
    rw [hr0, ENNReal.div_zero (Nat.cast_ne_zero.mpr (by omega))]
    exact le_top
  let V : ℕ → ℕ → Set Ω := fun k n ↦ {ω | spacedVisit q a L (fun i ↦ M i ω) k n}
  let A : ℕ → Set Ω := fun k ↦ ⋃ n : ℕ, V k n
  let G : ℕ → Set Ω := fun n ↦ {ω | (fun j ↦ M (n + j) ω) ∈ E}
  have hV_meas : ∀ k n, MeasurableSet (V k n) := fun k n ↦
    (measurableSet_spacedVisit q a L k n).preimage (Measurable.of_eval hM)
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ MeasurableSet.iUnion (hV_meas k)
  have hG_meas : ∀ n, MeasurableSet (G n) := fun n ↦
    hE_meas.preimage (Measurable.of_eval fun j ↦ hM (n + j))
  have hG_eq : ∀ n, μ (G n) = r := fun n ↦
    (identDistrib_of_iid_inj hM hindep hident (fun a b h ↦ Nat.add_left_cancel h)
      Function.injective_id).measure_mem_eq hE_meas
  have hVG_indep : ∀ k n, μ (V k n ∩ G n) = μ (V k n) * r := by
    intro k n
    have hdisj : Disjoint (Set.Iio n) (Set.Ici n) := by
      rw [Set.disjoint_left]; intro x hx1 hx2
      simp only [Set.mem_Iio, Set.mem_Ici] at hx1 hx2; omega
    have hi := hindep.indepFun_set (Set.Iio n) (Set.Ici n) hdisj hM
    have hV_pre : V k n = (fun ω (i : Set.Iio n) ↦ M i.1 ω) ⁻¹'
        (truncPath n ⁻¹' {B | spacedVisit q a L B k n}) := by
      ext ω; exact (spacedVisit_trunc_iff q a L (fun i ↦ M i ω) n k n le_rfl).symm
    have hG_pre : G n = (fun ω (i : Set.Ici n) ↦ M i.1 ω) ⁻¹' (shiftPath n ⁻¹' E) := rfl
    rw [hV_pre, hG_pre, hi.measure_inter_preimage_eq_mul _ _
      ((measurableSet_spacedVisit q a L k n).preimage (measurable_truncPath n))
      (hE_meas.preimage (measurable_shiftPath n)), ← hV_pre, ← hG_pre, hG_eq n]
  have hV_disj : ∀ k, Pairwise (Function.onFun Disjoint (V k)) := fun k n₁ n₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2; exact hne (spacedVisit_unique q a L _ k n₁ n₂ h1 h2)
  have hstep : ∀ k, μ (A (k + 1)) + μ (A k) * r ≤ μ (A k) := by
    intro k
    have hA_eq : μ (A k) = ∑' n, μ (V k n) := measure_iUnion (hV_disj k) (hV_meas k)
    have hdisj_VG : Pairwise (Function.onFun Disjoint fun n ↦ V k n ∩ G n) := fun n₁ n₂ hne ↦
      (hV_disj k hne).mono Set.inter_subset_left Set.inter_subset_left
    have hU_meas : μ (⋃ n, (V k n ∩ G n)) = μ (A k) * r := by
      rw [measure_iUnion hdisj_VG fun n ↦ (hV_meas k n).inter (hG_meas n)]
      simp_rw [hVG_indep, ENNReal.tsum_mul_right, ← hA_eq]
    have hdisj_AG : Disjoint (A (k + 1)) (⋃ n, (V k n ∩ G n)) := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      obtain ⟨n', hn'⟩ := Set.mem_iUnion.mp h1
      obtain ⟨m, hm, hle, hhit', _⟩ := hn'
      obtain ⟨n, hVn, hGn⟩ := Set.mem_iUnion.mp h2
      have hmn : m = n := spacedVisit_unique q a L _ k m n hm hVn
      subst m
      have hhit_n : annulusHit q a (fun i ↦ M i ω) n := by
        cases k with
        | zero => exact hVn.1
        | succ k' => exact hVn.choose_spec.2.2.1
      have hnorm := hGn (n' - n) (by omega)
      have hmul : leftProd (fun i ↦ M i ω) n' *ᵥ q =
          leftProd (fun j ↦ M (n + j) ω) (n' - n) *ᵥ (leftProd (fun i ↦ M i ω) n *ᵥ q) := by
        rw [Matrix.mulVec_mulVec, ← leftProd_add (fun i ↦ M i ω) n (n' - n),
          Nat.add_sub_cancel' (by omega)]
      have hle_half : euclideanVecNorm (leftProd (fun i ↦ M i ω) n' *ᵥ q) ≤ a / 2 := by
        rw [hmul]
        calc euclideanVecNorm (leftProd (fun j ↦ M (n + j) ω) (n' - n) *ᵥ
                (leftProd (fun i ↦ M i ω) n *ᵥ q))
          _ ≤ spectralNorm (leftProd (fun j ↦ M (n + j) ω) (n' - n)) *
                euclideanVecNorm (leftProd (fun i ↦ M i ω) n *ᵥ q) :=
              euclideanVecNorm_mulVec_le _ _
          _ ≤ (1 / 2) * a := mul_le_mul hnorm hhit_n.2 (euclideanVecNorm_nonneg _) (by positivity)
          _ = a / 2 := by ring
      exact not_lt_of_ge hle_half hhit'.1
    have hsub : A (k + 1) ∪ (⋃ n, (V k n ∩ G n)) ⊆ A k := by
      refine Set.union_subset ?_ (Set.iUnion_subset fun n ↦ Set.inter_subset_left.trans
        (Set.subset_iUnion (V k) n))
      intro ω hω
      obtain ⟨n', m, hm, _, _, _⟩ := Set.mem_iUnion.mp hω
      exact Set.mem_iUnion.mpr ⟨m, hm⟩
    calc μ (A (k + 1)) + μ (A k) * r
      _ = μ (A (k + 1)) + μ (⋃ n, (V k n ∩ G n)) := by rw [hU_meas]
      _ = μ (A (k + 1) ∪ (⋃ n, (V k n ∩ G n))) :=
          (measure_union hdisj_AG
            (MeasurableSet.iUnion fun n ↦ (hV_meas k n).inter (hG_meas n))).symm
      _ ≤ μ (A k) := measure_mono hsub
  have htel : ∀ K : ℕ, (∑ k ∈ Finset.range K, μ (A k)) * r ≤ 1 := by
    suffices ∀ K : ℕ, μ (A K) + (∑ k ∈ Finset.range K, μ (A k)) * r ≤ μ (A 0) from
      fun K ↦ le_trans (le_add_self.trans (this K)) prob_le_one
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      calc μ (A (K + 1)) + (∑ k ∈ Finset.range (K + 1), μ (A k)) * r
        _ = (μ (A (K + 1)) + μ (A K) * r) + (∑ k ∈ Finset.range K, μ (A k)) * r := by
            rw [Finset.sum_range_succ, add_mul, add_comm ((∑ k ∈ Finset.range K, μ (A k)) * r),
              ← add_assoc]
        _ ≤ μ (A K) + (∑ k ∈ Finset.range K, μ (A k)) * r := by gcongr; exact hstep K
        _ ≤ μ (A 0) := ih
  have hsum_A : ∑' k : ℕ, μ (A k) ≤ 1 / r := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hr0) (Or.inl (measure_ne_top μ _)),
      ← ENNReal.tsum_mul_right, tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    obtain ⟨K, hK⟩ := Finset.exists_nat_subset_range s
    calc ∑ k ∈ s, μ (A k) * r
      _ ≤ ∑ k ∈ Finset.range K, μ (A k) * r := Finset.sum_le_sum_of_subset hK
      _ = (∑ k ∈ Finset.range K, μ (A k)) * r := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 := htel K
  have hpt : ∀ ω, (∑' n : ℕ, ({ω' | annulusHit q a (fun i ↦ M i ω') n}).indicator
      (1 : Ω → ℝ≥0∞) ω) ≤ (L : ℝ≥0∞) * ∑' k : ℕ, (A k).indicator (1 : Ω → ℝ≥0∞) ω := by
    intro ω
    let B : ℕ → Matrix (Fin p) (Fin p) ℝ := fun i ↦ M i ω
    have hcov : ∀ n, annulusHit q a B n → ∃ k m, k ≤ n ∧ spacedVisit q a L B k m ∧
        m ≤ n ∧ n < m + L := by
      intro n hn
      classical
      let Kfin : Finset ℕ := (Finset.range (n + 1)).filter fun k ↦ ∃ m ≤ n, spacedVisit q a L B k m
      have h0 : 0 ∈ Kfin := by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.zero_lt_succ n, Nat.find ⟨n, hn⟩, Nat.find_min' ⟨n, hn⟩ hn,
          Nat.find_spec ⟨n, hn⟩, fun j hj ↦ Nat.find_min ⟨n, hn⟩ hj⟩
      let kmax := Kfin.max' ⟨0, h0⟩
      have hkmax_mem := Finset.max'_mem Kfin ⟨0, h0⟩
      rw [Finset.mem_filter, Finset.mem_range] at hkmax_mem
      obtain ⟨hkmax_le, m, hmn, hvm⟩ := hkmax_mem
      refine ⟨kmax, m, by omega, hvm, hmn, ?_⟩
      by_contra hnot
      push Not at hnot
      have hex : ∃ j, m + L ≤ j ∧ annulusHit q a B j := ⟨n, hnot, hn⟩
      let m' := Nat.find hex
      have hm'_spec := Nat.find_spec hex
      have hm'_le : m' ≤ n := Nat.find_min' hex ⟨hnot, hn⟩
      have hvm' : spacedVisit q a L B (kmax + 1) m' :=
        ⟨m, hvm, hm'_spec.1, hm'_spec.2, fun j hj1 hj2 hhit ↦ Nat.find_min hex hj2 ⟨hj1, hhit⟩⟩
      have hk1_le : kmax + 1 ≤ n := by
        have := spacedVisit_ge_mul q a L B (kmax + 1) m' hvm'
        have : (kmax + 1) * 1 ≤ (kmax + 1) * L := Nat.mul_le_mul_left _ hL
        omega
      have hk1_mem : kmax + 1 ∈ Kfin := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, m', hm'_le, hvm'⟩
      have := Finset.le_max' Kfin (kmax + 1) hk1_mem
      omega
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun F ↦ ?_
    classical
    let N := F.sup id
    let Fhit := F.filter fun n ↦ annulusHit q a B n
    let Kact := (Finset.range (N + 1)).filter fun k ↦ ω ∈ A k
    have hcard : Fhit.card ≤ L * Kact.card := by
      have hinj : ∀ n ∈ Fhit, ∃ p : ℕ × ℕ, p ∈ Kact ×ˢ Finset.range L ∧
          spacedVisit q a L B p.1 (n - p.2) ∧ p.2 ≤ n := by
        intro n hn
        have hnF : n ∈ F := (Finset.mem_filter.mp hn).1
        have hnhit : annulusHit q a B n := (Finset.mem_filter.mp hn).2
        obtain ⟨k, m, hkn, hvm, hmn, hlt⟩ := hcov n hnhit
        have hkN : k ≤ N := le_trans hkn (Finset.le_sup (f := id) hnF)
        refine ⟨(k, n - m), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), Set.mem_iUnion.mpr ⟨m, hvm⟩⟩,
          Finset.mem_range.mpr (by omega)⟩, ?_, by omega⟩
        simpa [Nat.sub_sub_self hmn] using hvm
      choose f hf using hinj
      have hf_inj : Set.InjOn (fun n ↦ if h : n ∈ Fhit then f n h else (0, 0)) (Fhit : Set ℕ) := by
        intro n₁ hn₁ n₂ hn₂ heq
        have h1 : n₁ ∈ Fhit := Finset.mem_coe.mp hn₁
        have h2 : n₂ ∈ Fhit := Finset.mem_coe.mp hn₂
        simp only [h1, h2, ↓reduceDIte] at heq
        obtain ⟨_, hv₁, hle₁⟩ := hf n₁ h1
        obtain ⟨_, hv₂, hle₂⟩ := hf n₂ h2
        rw [heq] at hv₁ hle₁
        have hsub : n₁ - (f n₂ h2).2 = n₂ - (f n₂ h2).2 :=
          spacedVisit_unique q a L B (f n₂ h2).1 _ _ hv₁ hv₂
        omega
      have hf_maps : Set.MapsTo (fun n ↦ if h : n ∈ Fhit then f n h else (0, 0))
          (Fhit : Set ℕ) ((Kact ×ˢ Finset.range L : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro n hn
        have h1 : n ∈ Fhit := Finset.mem_coe.mp hn
        simp only [h1, ↓reduceDIte, Finset.mem_coe]
        exact (hf n h1).1
      calc Fhit.card
        _ ≤ (Kact ×ˢ Finset.range L).card := Finset.card_le_card_of_injOn _ hf_maps hf_inj
        _ = Kact.card * L := by rw [Finset.card_product, Finset.card_range]
        _ = L * Kact.card := Nat.mul_comm _ _
    have hlhs : (∑ n ∈ F, ({ω' | annulusHit q a (fun i ↦ M i ω') n}).indicator
        (1 : Ω → ℝ≥0∞) ω) = (Fhit.card : ℝ≥0∞) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases h : annulusHit q a B n <;> simp [Set.indicator, B, h]
    have hrhs : (Kact.card : ℝ≥0∞) ≤ ∑' k : ℕ, (A k).indicator (1 : Ω → ℝ≥0∞) ω := by
      have hK : (Kact.card : ℝ≥0∞) =
          ∑ k ∈ Finset.range (N + 1), (A k).indicator (1 : Ω → ℝ≥0∞) ω := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases h : ω ∈ A k <;> simp [Set.indicator, h]
      rw [hK]
      exact sum_le_tsum (Finset.range (N + 1))
    calc (∑ n ∈ F, ({ω' | annulusHit q a (fun i ↦ M i ω') n}).indicator (1 : Ω → ℝ≥0∞) ω)
      _ = (Fhit.card : ℝ≥0∞) := hlhs
      _ ≤ ((L * Kact.card : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr hcard
      _ = (L : ℝ≥0∞) * (Kact.card : ℝ≥0∞) := Nat.cast_mul L Kact.card
      _ ≤ (L : ℝ≥0∞) * ∑' k : ℕ, (A k).indicator (1 : Ω → ℝ≥0∞) ω := by gcongr
  calc ∫⁻ ω, (∑' n : ℕ, ({ω' | annulusHit q a (fun i ↦ M i ω') n}).indicator
          (1 : Ω → ℝ≥0∞) ω) ∂μ
    _ ≤ ∫⁻ ω, (L : ℝ≥0∞) * ∑' k : ℕ, (A k).indicator (1 : Ω → ℝ≥0∞) ω ∂μ :=
        lintegral_mono hpt
    _ = (L : ℝ≥0∞) * ∫⁻ ω, ∑' k : ℕ, (A k).indicator (1 : Ω → ℝ≥0∞) ω ∂μ :=
        lintegral_const_mul' _ _ (ENNReal.natCast_ne_top L)
    _ = (L : ℝ≥0∞) * ∑' k : ℕ, μ (A k) := by
        rw [lintegral_tsum (f := fun k ω ↦ (A k).indicator (1 : Ω → ℝ≥0∞) ω)
          (fun k ↦ (measurable_one.indicator (hA_meas k)).aemeasurable)]
        congr 1; congr 1; funext k; simp [lintegral_indicator (hA_meas k)]
    _ ≤ (L : ℝ≥0∞) * (1 / r) := by gcongr
    _ = (L : ℝ≥0∞) / r := by rw [mul_one_div]

private noncomputable def truncNorm {p : ℕ} (C : ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (q : Fin p → ℝ) : ℝ≥0∞ :=
  if euclideanVecNorm (A *ᵥ q) ≤ C then ENNReal.ofReal (euclideanVecNorm (A *ᵥ q)) else 0

private lemma measurable_truncNorm {p : ℕ} (C : ℝ) :
    Measurable (fun aq : Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ) ↦ truncNorm C aq.1 aq.2) := by
  have hm : Measurable (fun aq : Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ) ↦
      euclideanVecNorm (aq.1 *ᵥ aq.2)) :=
    measurable_euclideanVecNorm.comp measurable_matrix_mulVec
  exact Measurable.ite (measurableSet_le hm measurable_const)
    (ENNReal.measurable_ofReal.comp hm) measurable_const

private lemma measurable_truncNorm_comp {α : Type*} [MeasurableSpace α] {p : ℕ} (C : ℝ)
    {A : α → Matrix (Fin p) (Fin p) ℝ} {q : α → Fin p → ℝ}
    (hA : Measurable A) (hq : Measurable q) :
    Measurable (fun x ↦ truncNorm C (A x) (q x)) :=
  Measurable.comp (f := fun x ↦ (A x, q x)) (measurable_truncNorm C) (hA.prodMk hq)

private lemma measurable_tsum_ennreal {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) : Measurable (fun x ↦ ∑' n : ℕ, f n x) := by
  have heq : (fun x ↦ ∑' n : ℕ, f n x) = fun x ↦ ⨆ N : ℕ, ∑ n ∈ Finset.range N, f n x := by
    funext x; exact ENNReal.tsum_eq_iSup_nat
  rw [heq]
  exact Measurable.iSup fun N ↦ Finset.measurable_sum (Finset.range N) fun n _ ↦ hf n

private lemma lintegral_tsum_truncNorm_det_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} {M : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ}
    (hM : ∀ n, Measurable (M n)) (hindep : iIndepFun M μ)
    (hident : ∀ n, IdentDistrib (M n) (M 0) μ μ)
    {L : ℕ} (hL : 1 ≤ L) (q : Fin p → ℝ) {C : ℝ} (hC : 0 < C) :
    ∫⁻ ω, (∑' n : ℕ, truncNorm C (leftProd (fun i ↦ M i ω) n) q) ∂μ ≤
      ENNReal.ofReal (2 * C) *
        ((L : ℝ≥0∞) / μ {ω | ∀ m ≥ L, spectralNorm (leftProd (fun i ↦ M i ω) m) ≤ 1 / 2}) := by
  have hpt : ∀ (ω : Ω) (n : ℕ), truncNorm C (leftProd (fun i ↦ M i ω) n) q ≤
      ∑' k : ℕ, ENNReal.ofReal (C / (2 : ℝ) ^ k) *
        ({ω' | annulusHit q (C / (2 : ℝ) ^ k) (fun i ↦ M i ω') n}).indicator
          (1 : Ω → ℝ≥0∞) ω := by
    intro ω n
    set x := euclideanVecNorm (leftProd (fun i ↦ M i ω) n *ᵥ q)
    simp only [truncNorm]
    split_ifs with hle
    · rcases eq_or_lt_of_le (euclideanVecNorm_nonneg (leftProd (fun i ↦ M i ω) n *ᵥ q)) with
          hx0 | hxpos
      · rw [← hx0, ENNReal.ofReal_zero]; exact bot_le
      · have hex : ∃ k : ℕ, C / (2 : ℝ) ^ (k + 1) < x := by
          have ht : Tendsto (fun k : ℕ ↦ C / (2 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
            have h0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
              tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
            have h1 := (h0.comp (tendsto_add_atTop_nat 1)).const_mul C
            simpa [div_eq_mul_inv, inv_pow, one_div] using h1
          exact (ht.eventually (gt_mem_nhds hxpos)).exists
        classical
        let k := Nat.find hex
        have hk_gt : C / (2 : ℝ) ^ (k + 1) < x := Nat.find_spec hex
        have hk_le : x ≤ C / (2 : ℝ) ^ k := by
          rcases hk : k with _ | k'
          · simpa using hle
          · exact le_of_not_gt (Nat.find_min hex (show k' < Nat.find hex by omega))
        have hhit : annulusHit q (C / (2 : ℝ) ^ k) (fun i ↦ M i ω) n := by
          refine ⟨?_, hk_le⟩
          rwa [div_div, ← pow_succ]
        refine le_trans ?_ (le_tsum (fun j ↦ ENNReal.ofReal (C / (2 : ℝ) ^ j) *
          ({ω' | annulusHit q (C / (2 : ℝ) ^ j) (fun i ↦ M i ω') n}).indicator
            (1 : Ω → ℝ≥0∞) ω) k)
        simp only [Set.indicator, Set.mem_ofPred_eq, hhit, ↓reduceIte, Pi.one_apply, mul_one]
        exact ENNReal.ofReal_le_ofReal hk_le
    · exact bot_le
  have hsum_pt : ∀ ω, (∑' n : ℕ, truncNorm C (leftProd (fun i ↦ M i ω) n) q) ≤
      ∑' k : ℕ, ENNReal.ofReal (C / (2 : ℝ) ^ k) *
        ∑' n : ℕ, ({ω' | annulusHit q (C / (2 : ℝ) ^ k) (fun i ↦ M i ω') n}).indicator
          (1 : Ω → ℝ≥0∞) ω := by
    intro ω
    calc (∑' n : ℕ, truncNorm C (leftProd (fun i ↦ M i ω) n) q)
      _ ≤ ∑' n : ℕ, ∑' k : ℕ, ENNReal.ofReal (C / (2 : ℝ) ^ k) *
            ({ω' | annulusHit q (C / (2 : ℝ) ^ k) (fun i ↦ M i ω') n}).indicator
              (1 : Ω → ℝ≥0∞) ω := tsum_le_tsum (hpt ω)
      _ = ∑' k : ℕ, ∑' n : ℕ, ENNReal.ofReal (C / (2 : ℝ) ^ k) *
            ({ω' | annulusHit q (C / (2 : ℝ) ^ k) (fun i ↦ M i ω') n}).indicator
              (1 : Ω → ℝ≥0∞) ω := tsum_comm
      _ = ∑' k : ℕ, ENNReal.ofReal (C / (2 : ℝ) ^ k) *
            ∑' n : ℕ, ({ω' | annulusHit q (C / (2 : ℝ) ^ k) (fun i ↦ M i ω') n}).indicator
              (1 : Ω → ℝ≥0∞) ω := by
          congr 1; funext k; rw [ENNReal.tsum_mul_left]
  have hgeom : (∑' k : ℕ, ENNReal.ofReal (C / (2 : ℝ) ^ k)) = ENNReal.ofReal (2 * C) := by
    have hterm : ∀ k : ℕ, ENNReal.ofReal (C / (2 : ℝ) ^ k) =
        ENNReal.ofReal C * (ENNReal.ofReal (1 / 2)) ^ k := fun k ↦ by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_pow (by positivity),
        one_div, inv_pow]
    simp_rw [hterm, ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_geometric,
      show (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 2) from by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]; norm_num,
      show (ENNReal.ofReal (1 / 2))⁻¹ = ENNReal.ofReal 2 from by
        rw [← ENNReal.ofReal_inv_of_pos (by positivity)]; norm_num,
      ← ENNReal.ofReal_mul hC.le, mul_comm]
  calc ∫⁻ ω, (∑' n : ℕ, truncNorm C (leftProd (fun i ↦ M i ω) n) q) ∂μ
    _ ≤ ∫⁻ ω, (∑' k : ℕ, ENNReal.ofReal (C / (2 : ℝ) ^ k) *
          ∑' n : ℕ, ({ω' | annulusHit q (C / (2 : ℝ) ^ k) (fun i ↦ M i ω') n}).indicator
            (1 : Ω → ℝ≥0∞) ω) ∂μ := lintegral_mono hsum_pt
    _ = ∑' k : ℕ, ENNReal.ofReal (C / (2 : ℝ) ^ k) *
          ∫⁻ ω, (∑' n : ℕ, ({ω' | annulusHit q (C / (2 : ℝ) ^ k) (fun i ↦ M i ω') n}).indicator
            (1 : Ω → ℝ≥0∞) ω) ∂μ := by
        rw [lintegral_tsum]
        · congr 1; funext k
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        · intro k
          exact (measurable_const.mul (measurable_tsum_ennreal fun n ↦
            measurable_one.indicator ((measurableSet_annulusHit q _ n).preimage
              (Measurable.of_eval hM)))).aemeasurable
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (C / (2 : ℝ) ^ k) *
          ((L : ℝ≥0∞) / μ {ω | ∀ m ≥ L, spectralNorm (leftProd (fun i ↦ M i ω) m) ≤ 1 / 2}) := by
        refine tsum_le_tsum fun k ↦ ?_
        have hle := lintegral_tsum_annulus_le hM hindep hident hL q (a := C / (2 : ℝ) ^ k)
        gcongr
    _ = (∑' k : ℕ, ENNReal.ofReal (C / (2 : ℝ) ^ k)) *
          ((L : ℝ≥0∞) / μ {ω | ∀ m ≥ L, spectralNorm (leftProd (fun i ↦ M i ω) m) ≤ 1 / 2}) :=
        ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (2 * C) *
          ((L : ℝ≥0∞) / μ {ω | ∀ m ≥ L, spectralNorm (leftProd (fun i ↦ M i ω) m) ≤ 1 / 2}) := by
        rw [hgeom]

private lemma ae_summable_of_ae_bdd_aux {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} {M : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ}
    {Q : ℕ → Ω → Fin p → ℝ}
    (hM : ∀ n, Measurable (M n)) (hQ : ∀ n, Measurable (Q n))
    (hindep : iIndepFun (fun n ω ↦ (M n ω, Q n ω)) μ)
    (hident : ∀ n, IdentDistrib (fun ω ↦ (M n ω, Q n ω)) (fun ω ↦ (M 0 ω, Q 0 ω)) μ μ)
    (hstab : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ spectralNorm (leftProd (fun i ↦ M i ω) n)) atTop (𝓝 0))
    (P : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ)
    (hP_meas : ∀ n, Measurable (P n))
    (hP_indep : ∀ n, IndepFun (P n) (Q n) μ)
    (hP_ident : ∀ n, IdentDistrib (P n) (fun ω ↦ leftProd (fun i ↦ M i ω) n) μ μ)
    (hbdd : ∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ euclideanVecNorm (P n ω *ᵥ Q n ω))) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ euclideanVecNorm (P n ω *ᵥ Q n ω)) := by
  have hM_indep : iIndepFun M μ := hindep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hM_ident : ∀ n, IdentDistrib (M n) (M 0) μ μ := fun n ↦ (hident n).comp measurable_fst
  have hQ_ident : ∀ n, IdentDistrib (Q n) (Q 0) μ μ := fun n ↦ (hident n).comp measurable_snd
  obtain ⟨L, hL1, hr_pos⟩ : ∃ L : ℕ, 1 ≤ L ∧
      0 < μ {ω | ∀ m ≥ L, spectralNorm (leftProd (fun i ↦ M i ω) m) ≤ 1 / 2} := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ k : ℕ, μ {ω | ∀ m ≥ k + 1,
        spectralNorm (leftProd (fun i ↦ M i ω) m) ≤ 1 / 2} = 0 :=
      fun k ↦ nonpos_iff_eq_zero.mp (hnone (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))
    have hU : μ (⋃ k : ℕ, {ω | ∀ m ≥ k + 1,
        spectralNorm (leftProd (fun i ↦ M i ω) m) ≤ 1 / 2}) = 0 :=
      measure_iUnion_null hzero
    let S := {ω | Tendsto (fun n ↦ spectralNorm (leftProd (fun i ↦ M i ω) n)) atTop (𝓝 0)}
    have hsub : S ⊆ ⋃ k : ℕ, {ω | ∀ m ≥ k + 1,
        spectralNorm (leftProd (fun i ↦ M i ω) m) ≤ 1 / 2} := by
      intro ω hω
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hω) (1 / 2) (by norm_num)
      refine Set.mem_iUnion.mpr ⟨N, fun m hm ↦ ?_⟩
      have := hN m (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (spectralNorm_nonneg _)] at this
      exact le_of_lt this
    have hS0 : μ S = 0 := measure_mono_null hsub hU
    have hSc0 : μ Sᶜ = 0 := ae_iff.mp hstab
    have h1 : (1 : ℝ≥0∞) ≤ μ S + μ Sᶜ := by
      rw [← measure_univ (μ := μ), ← Set.union_compl_self S]
      exact measure_union_le S Sᶜ
    rw [hS0, hSc0, zero_add] at h1
    exact not_lt_of_ge h1 zero_lt_one
  have htrunc_ae : ∀ C : ℕ, ∀ᵐ ω ∂μ,
      ∑' n : ℕ, truncNorm ((C : ℝ) + 1) (P n ω) (Q n ω) < ⊤ := by
    intro C
    set R : ℝ := (C : ℝ) + 1
    have hCpos : (0 : ℝ) < R := by positivity
    let g : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ truncNorm R (P n ω) (Q n ω)
    have htm : Measurable (fun aq : Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ) ↦
        truncNorm R aq.1 aq.2) := measurable_truncNorm R
    have hg_meas : ∀ n, Measurable (g n) := fun n ↦
      measurable_truncNorm_comp R (hP_meas n) (hQ n)
    have hg_sum_meas : Measurable (fun ω ↦ ∑' n : ℕ, g n ω) := measurable_tsum_ennreal hg_meas
    refine ae_lt_top hg_sum_meas ?_
    have hterm : ∀ n : ℕ, ∫⁻ ω, g n ω ∂μ =
        ∫⁻ q, (∫⁻ A, truncNorm R A q ∂(μ.map (fun ω ↦ leftProd (fun i ↦ M i ω) n)))
          ∂(μ.map (Q 0)) := by
      intro n
      have hmap : μ.map (fun ω ↦ (P n ω, Q n ω)) =
          (μ.map (fun ω ↦ leftProd (fun i ↦ M i ω) n)).prod (μ.map (Q 0)) := by
        rw [(hP_indep n).map_prod_eq_prod_map_map (hP_meas n).aemeasurable (hQ n).aemeasurable,
          (hP_ident n).map_eq, (hQ_ident n).map_eq]
      have hlm : ∫⁻ aq, truncNorm R aq.1 aq.2 ∂(μ.map (fun ω ↦ (P n ω, Q n ω))) =
          ∫⁻ ω, g n ω ∂μ :=
        lintegral_map htm ((hP_meas n).prodMk (hQ n))
      rw [← hlm, hmap, lintegral_prod_symm _ htm.aemeasurable]
    let Bnd : ℝ≥0∞ := ENNReal.ofReal (2 * R) *
      ((L : ℝ≥0∞) / μ {ω | ∀ m ≥ L, spectralNorm (leftProd (fun i ↦ M i ω) m) ≤ 1 / 2})
    have hfin : ∫⁻ ω, (∑' n : ℕ, g n ω) ∂μ ≤ Bnd := by
      rw [lintegral_tsum fun n ↦ (hg_meas n).aemeasurable]
      simp_rw [hterm]
      rw [← lintegral_tsum fun n ↦ (htm.lintegral_prod_left').aemeasurable]
      have hinner : ∀ q : Fin p → ℝ,
          (∑' n : ℕ, ∫⁻ A, truncNorm R A q
              ∂(μ.map (fun ω ↦ leftProd (fun i ↦ M i ω) n))) ≤ Bnd := by
        intro q
        have hrew : ∀ n : ℕ,
            (∫⁻ A, truncNorm R A q
                ∂(μ.map (fun ω ↦ leftProd (fun i ↦ M i ω) n))) =
            ∫⁻ ω, truncNorm R (leftProd (fun i ↦ M i ω) n) q ∂μ := fun n ↦
          lintegral_map (measurable_truncNorm_comp R measurable_id measurable_const)
            (measurable_leftProd hM n)
        simp_rw [hrew]
        rw [← lintegral_tsum fun n ↦
            (measurable_truncNorm_comp R (measurable_leftProd hM n) measurable_const).aemeasurable]
        exact lintegral_tsum_truncNorm_det_le hM hM_indep hM_ident hL1 q hCpos
      calc ∫⁻ q, (∑' n : ℕ, ∫⁻ A, truncNorm R A q
              ∂(μ.map (fun ω ↦ leftProd (fun i ↦ M i ω) n))) ∂(μ.map (Q 0))
        _ ≤ ∫⁻ _q, Bnd ∂(μ.map (Q 0)) := lintegral_mono hinner
        _ = Bnd := by simp [lintegral_const]
    have hrhs_lt : Bnd < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.div_lt_top (ENNReal.natCast_ne_top L) (ne_of_gt hr_pos))
    exact ne_of_lt (lt_of_le_of_lt hfin hrhs_lt)
  filter_upwards [ae_all_iff.mpr htrunc_ae, hbdd] with ω hC_lt hB
  obtain ⟨B, hB⟩ := hB
  obtain ⟨C, hCB⟩ := exists_nat_ge B
  have hle_all : ∀ n, euclideanVecNorm (P n ω *ᵥ Q n ω) ≤ (C : ℝ) + 1 := fun n ↦
    le_trans (hB ⟨n, rfl⟩) (le_trans hCB (by linarith))
  have htsum_lt : ∑' n : ℕ, ENNReal.ofReal (euclideanVecNorm (P n ω *ᵥ Q n ω)) < ⊤ := by
    convert hC_lt C using 1
    congr 1; funext n; simp [truncNorm, hle_all n]
  exact ENNReal.summable_toReal (ne_of_lt htsum_lt) |> fun hs ↦ by
    simpa [ENNReal.toReal_ofReal (euclideanVecNorm_nonneg _)] using hs

/-- **Erhardsson (2014) Annulus–Tonelli Lemma (left product)**: for i.i.d. `(M_n, Q_n)` with
$\|M_{n-1} \cdots M_0\| \to 0$ a.s., almost-sure boundedness `(v)` implies almost-sure absolute
summability `(ii)` for the left-multiplied sequence `(M_{n-1} ⋯ M_0) Q_n`. -/
theorem ae_summable_of_ae_bdd_left {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} {M : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ}
    {Q : ℕ → Ω → Fin p → ℝ}
    (hM : ∀ n, Measurable (M n)) (hQ : ∀ n, Measurable (Q n))
    (hindep : iIndepFun (fun n ω ↦ (M n ω, Q n ω)) μ)
    (hident : ∀ n, IdentDistrib (fun ω ↦ (M n ω, Q n ω)) (fun ω ↦ (M 0 ω, Q 0 ω)) μ μ)
    (hstab : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ spectralNorm (leftProd (fun i ↦ M i ω) n)) atTop (𝓝 0))
    (hbdd : ∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦
      euclideanVecNorm (leftProd (fun i ↦ M i ω) n *ᵥ Q n ω))) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ euclideanVecNorm (leftProd (fun i ↦ M i ω) n *ᵥ Q n ω)) := by
  refine ae_summable_of_ae_bdd_aux hM hQ hindep hident hstab
    (fun n ω ↦ leftProd (fun i ↦ M i ω) n) (fun n ↦ measurable_leftProd hM n)
    (fun n ↦ ?_) (fun n ↦ IdentDistrib.refl (measurable_leftProd hM n).aemeasurable) hbdd
  have hdisj : Disjoint (Set.Iio n) ({n} : Set ℕ) := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    simp only [Set.mem_Iio, Set.mem_singleton_iff] at hx1 hx2; omega
  have hi := hindep.indepFun_set (Set.Iio n) {n} hdisj (fun k ↦ (hM k).prodMk (hQ k))
  have hl_trunc : ∀ (ω : Ω) {j}, j ≤ n →
      leftProd (fun i ↦ (truncPath n (fun r : Set.Iio n ↦ (M r.1 ω, Q r.1 ω)) i).1) j =
        leftProd (fun i ↦ M i ω) j := by
    intro ω j hj; induction j with
    | zero => rfl
    | succ j ih =>
      rw [leftProd, leftProd, ih (Nat.le_of_succ_le hj)]
      simp [truncPath, show j < n by omega]
  have h1 : (fun ω ↦ leftProd (fun i ↦ M i ω) n) =
      (fun f : Set.Iio n → Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ) ↦
        leftProd (fun i ↦ (truncPath n f i).1) n) ∘
        (fun ω (i : Set.Iio n) ↦ (M i.1 ω, Q i.1 ω)) := by
    funext ω; exact (hl_trunc ω le_rfl).symm
  have h2 : Q n = (fun g : ({n} : Set ℕ) → Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ) ↦
      (g ⟨n, Set.mem_singleton n⟩).2) ∘ (fun ω (i : ({n} : Set ℕ)) ↦ (M i.1 ω, Q i.1 ω)) := rfl
  rw [h1, h2]
  exact hi.comp
    (measurable_leftProd (fun k ↦ measurable_fst.comp ((measurable_pi_apply k).comp
      (measurable_truncPath n))) n)
    (measurable_snd.comp (measurable_pi_apply (⟨n, Set.mem_singleton n⟩ : ({n} : Set ℕ))))

/-- **Erhardsson (2014) Annulus–Tonelli Lemma (right product)**: for i.i.d. `(M_n, Q_n)` with
$\|M_{n-1} \cdots M_0\| \to 0$ a.s., almost-sure boundedness `(v)` implies almost-sure absolute
summability `(ii)` for the right-multiplied perpetuity terms `(M_0 ⋯ M_{n-1}) Q_n`. -/
theorem ae_summable_of_ae_bdd_right {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} {M : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ}
    {Q : ℕ → Ω → Fin p → ℝ}
    (hM : ∀ n, Measurable (M n)) (hQ : ∀ n, Measurable (Q n))
    (hindep : iIndepFun (fun n ω ↦ (M n ω, Q n ω)) μ)
    (hident : ∀ n, IdentDistrib (fun ω ↦ (M n ω, Q n ω)) (fun ω ↦ (M 0 ω, Q 0 ω)) μ μ)
    (hstab : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ spectralNorm (leftProd (fun i ↦ M i ω) n)) atTop (𝓝 0))
    (hbdd : ∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦
      euclideanVecNorm (rightProd (fun i ↦ M i ω) n *ᵥ Q n ω))) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ euclideanVecNorm (rightProd (fun i ↦ M i ω) n *ᵥ Q n ω)) := by
  have hM_indep : iIndepFun M μ := hindep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hM_ident : ∀ n, IdentDistrib (M n) (M 0) μ μ := fun n ↦ (hident n).comp measurable_fst
  refine ae_summable_of_ae_bdd_aux hM hQ hindep hident hstab
    (fun n ω ↦ rightProd (fun i ↦ M i ω) n) (fun n ↦ measurable_rightProd hM n)
    (fun n ↦ ?_) (fun n ↦ ?_) hbdd
  · have hdisj : Disjoint (Set.Iio n) ({n} : Set ℕ) := by
      rw [Set.disjoint_left]; intro x hx1 hx2
      simp only [Set.mem_Iio, Set.mem_singleton_iff] at hx1 hx2; omega
    have hi := hindep.indepFun_set (Set.Iio n) {n} hdisj (fun k ↦ (hM k).prodMk (hQ k))
    have hr_trunc : ∀ (ω : Ω) {j}, j ≤ n →
        rightProd (fun i ↦ (truncPath n (fun r : Set.Iio n ↦ (M r.1 ω, Q r.1 ω)) i).1) j =
          rightProd (fun i ↦ M i ω) j := by
      intro ω j hj; induction j with
      | zero => rfl
      | succ j ih =>
        rw [rightProd, rightProd, ih (Nat.le_of_succ_le hj)]
        simp [truncPath, show j < n by omega]
    have h1 : (fun ω ↦ rightProd (fun i ↦ M i ω) n) =
        (fun f : Set.Iio n → Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ) ↦
          rightProd (fun i ↦ (truncPath n f i).1) n) ∘
          (fun ω (i : Set.Iio n) ↦ (M i.1 ω, Q i.1 ω)) := by
      funext ω; exact (hr_trunc ω le_rfl).symm
    have h2 : Q n = (fun g : ({n} : Set ℕ) → Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ) ↦
        (g ⟨n, Set.mem_singleton n⟩).2) ∘ (fun ω (i : ({n} : Set ℕ)) ↦ (M i.1 ω, Q i.1 ω)) := rfl
    rw [h1, h2]
    exact hi.comp
      (measurable_rightProd (fun k ↦ measurable_fst.comp ((measurable_pi_apply k).comp
        (measurable_truncPath n))) n)
      (measurable_snd.comp (measurable_pi_apply (⟨n, Set.mem_singleton n⟩ : ({n} : Set ℕ))))
  · have hrev := (identDistrib_of_iid_inj hM hM_indep hM_ident
      (f := fun i : Fin n ↦ (i.rev : ℕ)) (g := fun i : Fin n ↦ (i : ℕ))
      (Fin.val_injective.comp Fin.rev_injective) Fin.val_injective).comp (measurable_leftProdFin n)
    have h1 : (fun ω ↦ leftProdFin n fun i ↦ M (i.rev : ℕ) ω) =
        fun ω ↦ rightProd (fun i ↦ M i ω) n := by
      funext ω
      rw [leftProdFin_rev n (fun i : Fin n ↦ M (i : ℕ) ω),
        rightProdFin_eq_rightProd (fun i ↦ M i ω) n]
    have h2 : (fun ω ↦ leftProdFin n fun i ↦ M (i : ℕ) ω) =
        fun ω ↦ leftProd (fun i ↦ M i ω) n := by
      funext ω; exact leftProdFin_eq_leftProd (fun i ↦ M i ω) n
    simpa only [Function.comp_def, h1, h2] using hrev

end ErhardssonAnnulus

end Papers.arxiv_2110_06168
