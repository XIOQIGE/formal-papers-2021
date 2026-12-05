module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Ignacio Huerta, Gonzalo
   Robledo, "An application of a nonuniform global stability problem to the study of
   parametrized polynomial automorphisms", arXiv:2108.06416 (v8),
   https://arxiv.org/abs/2108.06416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Shared Definitions and Linear Propagator API for `arXiv:2108.06416v8`

Shared canonical carriers, stability predicates, half-line Carathéodory linear evolution operators,
nonuniform exponential dichotomy and spectral definitions, nonautonomous Markus–Yamabe conjecture
predicates, parametrized family injectivity notions, and complex cubic polynomial family hypotheses
for `arXiv:2108.06416v8`.

## Main declarations

* `Papers.arxiv_2108_06416.complexToRealEuclidean`,
  `Papers.arxiv_2108_06416.realifyFamily`, `Papers.arxiv_2108_06416.realifyCLM`:
  interleaved realification isometry `ℂⁿ ≃ₗᵢ[ℝ] ℝ²ⁿ` and realified Fréchet derivatives.
* `Papers.arxiv_2108_06416.IsForwardSol`, `Papers.arxiv_2108_06416.forwardSol`,
  `Papers.arxiv_2108_06416.IsClassN`, `Papers.arxiv_2108_06416.IsPaperClassK`,
  `Papers.arxiv_2108_06416.IsPaperClassKL`, `Papers.arxiv_2108_06416.IsGNUAS`,
  `Papers.arxiv_2108_06416.IsGUAS`, `Papers.arxiv_2108_06416.IsKarafyllisGNUAS`:
  forward ODE solutions on `[t₀, +∞)`, comparison classes, and global nonuniform stability.
* `Papers.arxiv_2108_06416.matrixToEuclideanCLM`, `Papers.arxiv_2108_06416.linEvol`,
  `Papers.arxiv_2108_06416.HasNUEDOnWith`, `Papers.arxiv_2108_06416.IsNUESOnWith`,
  `Papers.arxiv_2108_06416.nonuniformSpectrum`, `Papers.arxiv_2108_06416.fixedEpsSpectrum`:
  half-line Carathéodory linear propagator, Duhamel formula, nonuniform exponential dichotomy and
  stability, and nonuniform dichotomy spectra.
* `Papers.arxiv_2108_06416.IsPiecewiseContinuousOnIci`,
  `Papers.arxiv_2108_06416.SatisfiesG1`, `Papers.arxiv_2108_06416.SatisfiesG2`,
  `Papers.arxiv_2108_06416.SatisfiesG3`, `Papers.arxiv_2108_06416.SatisfiesG3Star`,
  `Papers.arxiv_2108_06416.NNMYConjectureFor`,
  `Papers.arxiv_2108_06416.BoundedNNMYConjectureFor`,
  `Papers.arxiv_2108_06416.NonautonomousWeakMYConjectureFor`,
  `Papers.arxiv_2108_06416.IsPartiallyInjective`,
  `Papers.arxiv_2108_06416.evalPolyFamily`, `Papers.arxiv_2108_06416.SatisfiesPolyPropI`,
  `Papers.arxiv_2108_06416.SatisfiesPolyPropII`,
  `Papers.arxiv_2108_06416.SatisfiesPolyPropIII`,
  `Papers.arxiv_2108_06416.SatisfiesPolyPropIV`:
  Markus–Yamabe hypotheses and conjecture predicates, parametrized injectivities, and
  polynomial-family hypotheses.

## Source correspondence

* `main.tex` (`arXiv:2108.06416v8`):
  `\label{referencial}`, `\label{DNU}`, `\label{karaf}`, `\label{lin}`, `\label{dichotomy}`,
  `\label{NUES}`, `\label{sistemaperturbado}`, `\label{MY}`, `\label{injectivity}`, `\label{M_t}`.

## Formalization Notes

* Comparison-function definitions preceding `\label{DNU}` omit continuity and strict monotonicity
  for class $\mathcal{K}$, and `\label{DNU}` omits uniform boundedness and attractivity on compact
  sets required for the converse of `\label{karaf}`; both literal and strengthened predicates
  (`IsPaperClassK`, `IsPaperClassKL`, `ODE.IsClassKL`, `IsGNUAS`, `IsKarafyllisGNUAS`) are exposed.
* Both the existential nonuniform spectrum `nonuniformSpectrum` (`\label{sistemaperturbado}`) and
  the fixed-nonuniformity-exponent spectrum `fixedEpsSpectrum` are provided.
* `NonautonomousWeakMYConjectureFor` (`main.tex:815–818`) literally states `IsPartiallyInjective`,
  which is refuted for every `n > 0` by `bnnmycRunawayFieldN` (see `Injectivity.lean` and
  `DimensionRunawayCounterexample.lean`).
-/

public section

namespace Papers.arxiv_2108_06416

open Filter Function MeasureTheory Set
open scoped NNReal Topology

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "CEuc " n:arg => EuclideanSpace ℂ (Fin n)
local notation "Op " n:arg => EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)

/-! ### 1. Canonical Euclidean & Complex-Realification Carriers -/

section Realification

private def finTwoMulEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun := Sum.elim (fun i ↦ ⟨2 * i.1, by omega⟩) (fun i ↦ ⟨2 * i.1 + 1, by omega⟩)
  invFun k := if k.1 % 2 = 0 then Sum.inl ⟨k.1 / 2, by omega⟩ else Sum.inr ⟨k.1 / 2, by omega⟩
  left_inv x := by
    rcases x with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · have h0 : (2 * i.1) % 2 = 0 := by omega
      simp only [h0, ↓reduceIte, Sum.inl.injEq]; exact Fin.ext (by dsimp; omega)
    · have h1 : ¬ (2 * i.1 + 1) % 2 = 0 := by omega
      simp only [h1, ↓reduceIte, Sum.inr.injEq]; exact Fin.ext (by dsimp; omega)
  right_inv k := by
    by_cases hk : k.1 % 2 = 0 <;> simp only [hk, ↓reduceIte, Sum.elim_inl, Sum.elim_inr] <;>
      exact Fin.ext (by dsimp; omega)

private def complexToRealLinearEquiv (n : ℕ) : CEuc n ≃ₗ[ℝ] Euc (2 * n) where
  toFun z := WithLp.toLp 2 fun k : Fin (2 * n) ↦
    if k.1 % 2 = 0 then (z ⟨k.1 / 2, by omega⟩).re else (z ⟨k.1 / 2, by omega⟩).im
  map_add' z w := by ext k; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' r z := by
    ext k; simp only [PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> simp [Complex.real_smul]
  invFun x := WithLp.toLp 2 fun i : Fin n ↦ (⟨x ⟨2 * i.1, by omega⟩, x ⟨2 * i.1 + 1, by omega⟩⟩ : ℂ)
  left_inv z := by
    ext i : 1; apply Complex.ext
    · have h0 : (2 * i.1) % 2 = 0 := by omega
      have hdiv : (⟨(2 * i.1) / 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      change (if (2 * i.1) % 2 = 0 then (z ⟨(2 * i.1) / 2, _⟩).re else _) = (z i).re
      simp only [h0, ↓reduceIte, hdiv]
    · have h1 : ¬ (2 * i.1 + 1) % 2 = 0 := by omega
      have hdiv : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      change (if (2 * i.1 + 1) % 2 = 0 then _ else (z ⟨(2 * i.1 + 1) / 2, _⟩).im) = (z i).im
      simp only [h1, ↓reduceIte, hdiv]
  right_inv x := by
    ext k
    by_cases hk : k.1 % 2 = 0
    · have heq : (⟨2 * (k.1 / 2), by omega⟩ : Fin (2 * n)) = k := Fin.ext (by dsimp; omega)
      change (if k.1 % 2 = 0 then x ⟨2 * (k.1 / 2), _⟩ else _) = x k
      simp only [hk, ↓reduceIte, heq]
    · have heq : (⟨2 * (k.1 / 2) + 1, by omega⟩ : Fin (2 * n)) = k := Fin.ext (by dsimp; omega)
      change (if k.1 % 2 = 0 then _ else x ⟨2 * (k.1 / 2) + 1, _⟩) = x k
      simp only [hk, ↓reduceIte, heq]

/-- Interleaved ℝ-linear isometric equivalence `ℂⁿ ≃ₗᵢ[ℝ] ℝ²ⁿ` sending `z` to
`(Re z₀, Im z₀, …, Re z_{n-1}, Im z_{n-1})`. -/
noncomputable def complexToRealEuclidean (n : ℕ) : CEuc n ≃ₗᵢ[ℝ] Euc (2 * n) :=
  { complexToRealLinearEquiv n with
    norm_map' z := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.norm_sq_eq, ← (finTwoMulEquiv n).sum_comp, Fintype.sum_sum_type,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h0 : (2 * i.1) % 2 = 0 := by omega
      have h1 : ¬ (2 * i.1 + 1) % 2 = 0 := by omega
      have hd0 : (⟨(2 * i.1) / 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      have hd1 : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      have hev : (complexToRealLinearEquiv n z) ⟨2 * i.1, by omega⟩ = (z i).re := by
        change (if (2 * i.1) % 2 = 0 then (z ⟨(2 * i.1) / 2, _⟩).re else _) = (z i).re
        simp only [h0, ↓reduceIte, hd0]
      have hod : (complexToRealLinearEquiv n z) ⟨2 * i.1 + 1, by omega⟩ = (z i).im := by
        change (if (2 * i.1 + 1) % 2 = 0 then _ else (z ⟨(2 * i.1 + 1) / 2, _⟩).im) = (z i).im
        simp only [h1, ↓reduceIte, hd1]
      change (complexToRealLinearEquiv n z ⟨2 * i.1, _⟩) ^ 2 +
          (complexToRealLinearEquiv n z ⟨2 * i.1 + 1, _⟩) ^ 2 = ‖z i‖ ^ 2
      rw [hev, hod, Complex.sq_norm, Complex.normSq_apply]; ring }

/-- Explicit coordinate formula for `complexToRealEuclidean`. -/
theorem complexToRealEuclidean_apply {n : ℕ} (z : CEuc n) (k : Fin (2 * n)) :
    complexToRealEuclidean n z k =
      if k.1 % 2 = 0 then (z ⟨k.1 / 2, by omega⟩).re else (z ⟨k.1 / 2, by omega⟩).im := by rfl

@[simp, grind =] theorem complexToRealEuclidean_apply_two_mul {n : ℕ} (z : CEuc n) (k : Fin n) :
    complexToRealEuclidean n z ⟨2 * k.1, by omega⟩ = (z k).re := by
  have h0 : (2 * k.1) % 2 = 0 := by omega
  have hd : (⟨(2 * k.1) / 2, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
  rw [complexToRealEuclidean_apply]; simp only [h0, ↓reduceIte, hd]

@[simp, grind =] theorem complexToRealEuclidean_apply_two_mul_add_one {n : ℕ} (z : CEuc n)
    (k : Fin n) : complexToRealEuclidean n z ⟨2 * k.1 + 1, by omega⟩ = (z k).im := by
  have h1 : ¬ (2 * k.1 + 1) % 2 = 0 := by omega
  have hd : (⟨(2 * k.1 + 1) / 2, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
  rw [complexToRealEuclidean_apply]; simp only [h1, ↓reduceIte, hd]

@[simp, grind =] theorem complexToRealEuclidean_symm_apply {n : ℕ} (x : Euc (2 * n)) (k : Fin n) :
    (complexToRealEuclidean n).symm x k = ⟨x ⟨2 * k.1, by omega⟩, x ⟨2 * k.1 + 1, by omega⟩⟩ := by
  rfl

/-- Realification `M̄ : ℝ → ℝ²ⁿ → ℝ²ⁿ` of a parametrized complex vector field `M : ℝ → ℂⁿ → ℂⁿ`. -/
noncomputable def realifyFamily {n : ℕ} (M : ℝ → CEuc n → CEuc n) (t : ℝ) (x : Euc (2 * n)) :
    Euc (2 * n) :=
  complexToRealEuclidean n (M t ((complexToRealEuclidean n).symm x))

theorem realifyFamily_def {n : ℕ} (M : ℝ → CEuc n → CEuc n) (t : ℝ) (x : Euc (2 * n)) :
    realifyFamily M t x = complexToRealEuclidean n (M t ((complexToRealEuclidean n).symm x)) := by
  rfl

@[simp, grind =] theorem realifyFamily_apply {n : ℕ} (M : ℝ → CEuc n → CEuc n) (t : ℝ)
    (x : Euc (2 * n)) :
    realifyFamily M t x = complexToRealEuclidean n (M t ((complexToRealEuclidean n).symm x)) := by
  rfl

/-- Realification of a `ℂ`-linear operator on `ℂⁿ` as a continuous `ℝ`-linear operator on `ℝ²ⁿ`. -/
noncomputable def realifyCLM {n : ℕ} (L : CEuc n →L[ℂ] CEuc n) : Op (2 * n) :=
  (complexToRealEuclidean n).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((L.restrictScalars ℝ).comp
      (complexToRealEuclidean n).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem realifyCLM_def {n : ℕ} (L : CEuc n →L[ℂ] CEuc n) : realifyCLM L =
    (complexToRealEuclidean n).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((L.restrictScalars ℝ).comp
        (complexToRealEuclidean n).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by rfl

@[simp, grind =] theorem realifyCLM_apply {n : ℕ} (L : CEuc n →L[ℂ] CEuc n) (x : Euc (2 * n)) :
    realifyCLM L x = complexToRealEuclidean n (L ((complexToRealEuclidean n).symm x)) := by rfl

@[simp] theorem realifyCLM_add {n : ℕ} (L₁ L₂ : CEuc n →L[ℂ] CEuc n) :
    realifyCLM (L₁ + L₂) = realifyCLM L₁ + realifyCLM L₂ := by ext1 x; simp [map_add]

@[simp] theorem realifyCLM_sub {n : ℕ} (L₁ L₂ : CEuc n →L[ℂ] CEuc n) :
    realifyCLM (L₁ - L₂) = realifyCLM L₁ - realifyCLM L₂ := by ext1 x; simp [map_sub]

@[simp] theorem realifyCLM_complexCast_smul_id {n : ℕ} (lam : ℝ) :
    realifyCLM ((lam : ℂ) • ContinuousLinearMap.id ℂ (CEuc n)) =
      lam • ContinuousLinearMap.id ℝ (Euc (2 * n)) := by ext1 x; simp

/-- Operator-norm preservation under `realifyCLM`: `‖realifyCLM L‖ = ‖L‖`. -/
@[simp] theorem norm_realifyCLM {n : ℕ} (L : CEuc n →L[ℂ] CEuc n) : ‖realifyCLM L‖ = ‖L‖ := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun x ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (realifyCLM L)) fun z ↦ ?_)
  · rw [realifyCLM_apply, LinearIsometryEquiv.norm_map]
    exact (L.le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  · have hz : L z = (complexToRealEuclidean n).symm (realifyCLM L (complexToRealEuclidean n z)) :=
      by simp
    rw [hz, LinearIsometryEquiv.norm_map]
    exact ((realifyCLM L).le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

/-- The real Fréchet derivative of `realifyFamily M t` at `x` equals the realified complex Fréchet
derivative of `M t` at `(complexToRealEuclidean n).symm x`. -/
theorem fderiv_realifyFamily {n : ℕ} (M : ℝ → CEuc n → CEuc n) (t : ℝ) (x : Euc (2 * n))
    (hM : DifferentiableAt ℂ (M t) ((complexToRealEuclidean n).symm x)) :
    fderiv ℝ (realifyFamily M t) x =
      realifyCLM (fderiv ℂ (M t) ((complexToRealEuclidean n).symm x)) :=
  ((complexToRealEuclidean n).hasFDerivAt.comp x
    (hM.hasFDerivAt.restrictScalars ℝ |>.comp x (complexToRealEuclidean n).symm.hasFDerivAt)).fderiv

end Realification

/-! ### 2. Nonlinear Nonautonomous ODEs & Section 2.1 Stability (`\label{DNU}`) -/

section NonlinearStability

/-- A curve `x : ℝ → ℝⁿ` is a forward solution of `x' = g(t, x)` starting at `(t₀, x₀)` if
`x t₀ = x₀` and `x` has right-hand derivative `g t (x t)` within `Ici t₀` at every `t ≥ t₀`. -/
def IsForwardSol {n : ℕ} (g : ℝ → Euc n → Euc n) (t₀ : ℝ) (x₀ : Euc n) (x : ℝ → Euc n) : Prop :=
  x t₀ = x₀ ∧ ∀ t ∈ Ici t₀, HasDerivWithinAt x (g t (x t)) (Ici t₀) t

theorem isForwardSol_def {n : ℕ} (g : ℝ → Euc n → Euc n) (t₀ : ℝ) (x₀ : Euc n) (x : ℝ → Euc n) :
    IsForwardSol g t₀ x₀ x =
      (x t₀ = x₀ ∧ ∀ t ∈ Ici t₀, HasDerivWithinAt x (g t (x t)) (Ici t₀) t) := by rfl

@[simp, grind =] theorem isForwardSol_iff {n : ℕ} {g : ℝ → Euc n → Euc n} {t₀ : ℝ} {x₀ : Euc n}
    {x : ℝ → Euc n} : IsForwardSol g t₀ x₀ x ↔
      x t₀ = x₀ ∧ ∀ t ∈ Ici t₀, HasDerivWithinAt x (g t (x t)) (Ici t₀) t := by exact Iff.rfl

theorem IsForwardSol.initial {n : ℕ} {g : ℝ → Euc n → Euc n} {t₀ : ℝ} {x₀ : Euc n} {x : ℝ → Euc n}
    (h : IsForwardSol g t₀ x₀ x) : x t₀ = x₀ := h.1

theorem IsForwardSol.hasDerivWithinAt {n : ℕ} {g : ℝ → Euc n → Euc n} {t₀ : ℝ} {x₀ : Euc n}
    {x : ℝ → Euc n} (h : IsForwardSol g t₀ x₀ x) {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt x (g t (x t)) (Ici t₀) t := h.2 t ht

theorem IsForwardSol.continuousOn {n : ℕ} {g : ℝ → Euc n → Euc n} {t₀ : ℝ} {x₀ : Euc n}
    {x : ℝ → Euc n} (h : IsForwardSol g t₀ x₀ x) : ContinuousOn x (Ici t₀) :=
  fun _ ht ↦ (h.hasDerivWithinAt ht).continuousWithinAt

theorem IsForwardSol.hasDerivAt {n : ℕ} {g : ℝ → Euc n → Euc n} {t₀ : ℝ} {x₀ : Euc n}
    {x : ℝ → Euc n} (h : IsForwardSol g t₀ x₀ x) {t : ℝ} (ht : t ∈ Ioi t₀) :
    HasDerivAt x (g t (x t)) t :=
  (h.hasDerivWithinAt (le_of_lt ht)).hasDerivAt (Ici_mem_nhds ht)

/-- Global existence and uniqueness of forward solutions on `[t₀, +∞)` for every `t₀ ≥ 0` and
initial state `x₀ ∈ ℝⁿ`. -/
def HasUniqueGlobalForwardSolutions {n : ℕ} (g : ℝ → Euc n → Euc n) : Prop :=
  ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc n, ∃ x : ℝ → Euc n,
    IsForwardSol g t₀ x₀ x ∧ ∀ y : ℝ → Euc n, IsForwardSol g t₀ x₀ y → EqOn y x (Ici t₀)

theorem hasUniqueGlobalForwardSolutions_def {n : ℕ} (g : ℝ → Euc n → Euc n) :
    HasUniqueGlobalForwardSolutions g = (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc n,
      ∃ x, IsForwardSol g t₀ x₀ x ∧ ∀ y, IsForwardSol g t₀ x₀ y → EqOn y x (Ici t₀)) := by rfl

@[simp, grind =] theorem hasUniqueGlobalForwardSolutions_iff {n : ℕ} {g : ℝ → Euc n → Euc n} :
    HasUniqueGlobalForwardSolutions g ↔ ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc n,
      ∃ x, IsForwardSol g t₀ x₀ x ∧ ∀ y, IsForwardSol g t₀ x₀ y → EqOn y x (Ici t₀) := by
  exact Iff.rfl

/-- Canonical forward trajectory `t ↦ x(t, t₀, x₀)` of `x' = g(t, x)` starting at `(t₀, x₀)`. -/
noncomputable def forwardSol {n : ℕ} (g : ℝ → Euc n → Euc n) (t₀ : ℝ) (x₀ : Euc n) : ℝ → Euc n :=
  @dite _ (∃ x : ℝ → Euc n, IsForwardSol g t₀ x₀ x) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ fun _ ↦ x₀)

theorem forwardSol_def {n : ℕ} (g : ℝ → Euc n → Euc n) (t₀ : ℝ) (x₀ : Euc n) :
    forwardSol g t₀ x₀ = @dite _ (∃ x, IsForwardSol g t₀ x₀ x) (Classical.propDecidable _)
      (fun h ↦ Classical.choose h) (fun _ ↦ fun _ ↦ x₀) := by rfl

/-- When a forward solution from `(t₀, x₀)` exists, `forwardSol g t₀ x₀` is a forward solution. -/
theorem isForwardSol_forwardSol_of_exists {n : ℕ} {g : ℝ → Euc n → Euc n} {t₀ : ℝ} {x₀ : Euc n}
    (h : ∃ x : ℝ → Euc n, IsForwardSol g t₀ x₀ x) :
    IsForwardSol g t₀ x₀ (forwardSol g t₀ x₀) := by
  have heq : forwardSol g t₀ x₀ = Classical.choose h := by
    simp only [forwardSol, dite_eq_left_of_eq_true (eq_true h)]
  rw [heq]; exact Classical.choose_spec h

/-- Under `HasUniqueGlobalForwardSolutions g`, `forwardSol g t₀ x₀` is a forward solution for every
`t₀ ≥ 0` and `x₀`. -/
theorem isForwardSol_forwardSol {n : ℕ} {g : ℝ → Euc n → Euc n}
    (hg : HasUniqueGlobalForwardSolutions g) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (x₀ : Euc n) :
    IsForwardSol g t₀ x₀ (forwardSol g t₀ x₀) :=
  let ⟨x, hx, _⟩ := hg t₀ ht₀ x₀; isForwardSol_forwardSol_of_exists ⟨x, hx⟩

@[simp] theorem forwardSol_initial {n : ℕ} (g : ℝ → Euc n → Euc n) (t₀ : ℝ) (x₀ : Euc n) :
    forwardSol g t₀ x₀ t₀ = x₀ := by
  by_cases h : ∃ x : ℝ → Euc n, IsForwardSol g t₀ x₀ x
  · exact (isForwardSol_forwardSol_of_exists h).initial
  · have heq : forwardSol g t₀ x₀ = fun _ ↦ x₀ := by
      simp only [forwardSol, dite_eq_right_of_eq_false (eq_false h)]
    rw [heq]

/-- Uniqueness of `forwardSol g t₀ x₀` on `[t₀, +∞)` under `HasUniqueGlobalForwardSolutions g`. -/
theorem eqOn_forwardSol_of_isForwardSol {n : ℕ} {g : ℝ → Euc n → Euc n}
    (hg : HasUniqueGlobalForwardSolutions g) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {x₀ : Euc n} {y : ℝ → Euc n}
    (hy : IsForwardSol g t₀ x₀ y) : EqOn y (forwardSol g t₀ x₀) (Ici t₀) := by
  obtain ⟨x, _, huniq⟩ := hg t₀ ht₀ x₀
  exact (huniq y hy).trans (huniq _ (isForwardSol_forwardSol hg ht₀ x₀)).symm

/-- The origin `0 ∈ ℝⁿ` is an equilibrium of `g` on `[0, +∞)`: `g t 0 = 0` for all `t ≥ 0`. -/
def HasOriginEquilibrium {n : ℕ} (g : ℝ → Euc n → Euc n) : Prop := ∀ t : ℝ, 0 ≤ t → g t 0 = 0

theorem hasOriginEquilibrium_def {n : ℕ} (g : ℝ → Euc n → Euc n) :
    HasOriginEquilibrium g = (∀ t : ℝ, 0 ≤ t → g t 0 = 0) := by rfl

@[simp, grind =] theorem hasOriginEquilibrium_iff {n : ℕ} {g : ℝ → Euc n → Euc n} :
    HasOriginEquilibrium g ↔ ∀ t : ℝ, 0 ≤ t → g t 0 = 0 := by exact Iff.rfl

/-- Class $\mathcal{N}$ comparison function: positive and nondecreasing on `[0, +∞)`. -/
def IsClassN (θ : ℝ → ℝ) : Prop := (∀ t : ℝ, 0 ≤ t → 0 < θ t) ∧ MonotoneOn θ (Ici 0)
theorem isClassN_def (θ : ℝ → ℝ) :
    IsClassN θ = ((∀ t : ℝ, 0 ≤ t → 0 < θ t) ∧ MonotoneOn θ (Ici 0)) := by rfl
@[simp, grind =] theorem isClassN_iff {θ : ℝ → ℝ} :
    IsClassN θ ↔ (∀ t : ℝ, 0 ≤ t → 0 < θ t) ∧ MonotoneOn θ (Ici 0) := by exact Iff.rfl

/-- Literal paper wording for class $\mathcal{K}$ (`γ 0 = 0` and nondecreasing on `[0, +∞)`). -/
def IsPaperClassK (γ : ℝ → ℝ) : Prop := γ 0 = 0 ∧ MonotoneOn γ (Ici 0)
theorem isPaperClassK_def (γ : ℝ → ℝ) : IsPaperClassK γ = (γ 0 = 0 ∧ MonotoneOn γ (Ici 0)) := by
  rfl
@[simp, grind =] theorem isPaperClassK_iff {γ : ℝ → ℝ} :
    IsPaperClassK γ ↔ γ 0 = 0 ∧ MonotoneOn γ (Ici 0) := by exact Iff.rfl

theorem IsPaperClassK.nonneg {γ : ℝ → ℝ} (h : IsPaperClassK γ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ γ r := h.1 ▸ h.2 le_rfl hr hr

/-- Every continuous strictly increasing `ODE.IsClassK` function satisfies `IsPaperClassK`. -/
theorem isPaperClassK_of_isClassK {γ : ℝ → ℝ} (h : ODE.IsClassK γ) : IsPaperClassK γ :=
  ⟨h.map_zero, h.monotoneOn⟩

/-- Literal paper wording for class $\mathcal{KL}$: `IsPaperClassK` in the first argument and
nonincreasing tending to `0` as `s → +∞` in the second argument. -/
def IsPaperClassKL (β : ℝ → ℝ → ℝ) : Prop :=
  (∀ s : ℝ, 0 ≤ s → IsPaperClassK (fun r ↦ β r s)) ∧
    (∀ r : ℝ, 0 ≤ r → AntitoneOn (fun s ↦ β r s) (Ici 0) ∧ Tendsto (fun s ↦ β r s) atTop (𝓝 0))

theorem isPaperClassKL_def (β : ℝ → ℝ → ℝ) : IsPaperClassKL β =
    ((∀ s : ℝ, 0 ≤ s → IsPaperClassK (fun r ↦ β r s)) ∧
      (∀ r : ℝ, 0 ≤ r → AntitoneOn (fun s ↦ β r s) (Ici 0) ∧
        Tendsto (fun s ↦ β r s) atTop (𝓝 0))) := by rfl

@[simp, grind =] theorem isPaperClassKL_iff {β : ℝ → ℝ → ℝ} :
    IsPaperClassKL β ↔ (∀ s : ℝ, 0 ≤ s → β 0 s = 0 ∧ MonotoneOn (fun r ↦ β r s) (Ici 0)) ∧
      (∀ r : ℝ, 0 ≤ r → AntitoneOn (fun s ↦ β r s) (Ici 0) ∧
        Tendsto (fun s ↦ β r s) atTop (𝓝 0)) := by exact Iff.rfl

/-- Every standard `ODE.IsClassKL` comparison function satisfies `IsPaperClassKL`. -/
theorem isPaperClassKL_of_isClassKL {β : ℝ → ℝ → ℝ} (h : ODE.IsClassKL β) : IsPaperClassKL β :=
  ⟨fun s hs ↦ isPaperClassK_of_isClassK (h.1 s hs), h.2⟩

/-- **Global nonuniform asymptotic stability (GNUAS)** (`\label{DNU}`). -/
def IsGNUAS {n : ℕ} (g : ℝ → Euc n → Euc n) : Prop :=
  (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ x₀ : Euc n, ‖x₀‖ < δ →
    ∀ x : ℝ → Euc n, IsForwardSol g t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ < η) ∧
  (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc n, ∀ x : ℝ → Euc n, IsForwardSol g t₀ x₀ x → Tendsto x atTop (𝓝 0))

theorem isGNUAS_def {n : ℕ} (g : ℝ → Euc n → Euc n) : IsGNUAS g =
    ((∀ t₀ : ℝ, 0 ≤ t₀ → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ x₀, ‖x₀‖ < δ → ∀ x, IsForwardSol g t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ < η) ∧
      (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ x, IsForwardSol g t₀ x₀ x → Tendsto x atTop (𝓝 0))) := by rfl

@[simp, grind =] theorem isGNUAS_iff {n : ℕ} {g : ℝ → Euc n → Euc n} : IsGNUAS g ↔
    (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ x₀, ‖x₀‖ < δ → ∀ x, IsForwardSol g t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ < η) ∧
      (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ x, IsForwardSol g t₀ x₀ x → Tendsto x atTop (𝓝 0)) := by
  exact Iff.rfl

/-- **Global uniform asymptotic stability (GUAS)**: `IsGNUAS` with stability radius `δ` independent
of the initial time `t₀ ≥ 0`. -/
def IsGUAS {n : ℕ} (g : ℝ → Euc n → Euc n) : Prop :=
  (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc n, ‖x₀‖ < δ →
    ∀ x : ℝ → Euc n, IsForwardSol g t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ < η) ∧
  (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc n, ∀ x : ℝ → Euc n, IsForwardSol g t₀ x₀ x → Tendsto x atTop (𝓝 0))

theorem isGUAS_def {n : ℕ} (g : ℝ → Euc n → Euc n) : IsGUAS g =
    ((∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ t₀ : ℝ, 0 ≤ t₀ →
      ∀ x₀, ‖x₀‖ < δ → ∀ x, IsForwardSol g t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ < η) ∧
      (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ x, IsForwardSol g t₀ x₀ x → Tendsto x atTop (𝓝 0))) := by rfl

@[simp, grind =] theorem isGUAS_iff {n : ℕ} {g : ℝ → Euc n → Euc n} : IsGUAS g ↔
    (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ t₀ : ℝ, 0 ≤ t₀ →
      ∀ x₀, ‖x₀‖ < δ → ∀ x, IsForwardSol g t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ < η) ∧
      (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ x, IsForwardSol g t₀ x₀ x → Tendsto x atTop (𝓝 0)) := by
  exact Iff.rfl

/-- Global uniform asymptotic stability implies global nonuniform asymptotic stability. -/
theorem IsGUAS.isGNUAS {n : ℕ} {g : ℝ → Euc n → Euc n} (h : IsGUAS g) : IsGNUAS g :=
  ⟨fun t₀ ht₀ η hη ↦ let ⟨δ, hδ, hb⟩ := h.1 η hη; ⟨δ, hδ, hb t₀ ht₀⟩, h.2⟩

/-- **Karafyllis–Tsinias nonuniform global asymptotic stability** (Karafyllis and Tsinias,
*SIAM J. Control Optim.* 42, 2003): `IsGNUAS g` together with uniform Lagrange boundedness and
uniform attractivity on compact sets `[0, T] × closedBall 0 R`. -/
def IsKarafyllisGNUAS {n : ℕ} (g : ℝ → Euc n → Euc n) : Prop :=
  IsGNUAS g ∧
  (∀ T : ℝ, 0 ≤ T → ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ t₀ ∈ Icc 0 T,
    ∀ x₀, ‖x₀‖ ≤ R → ∀ x, IsForwardSol g t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ ≤ M) ∧
  (∀ T : ℝ, 0 ≤ T → ∀ R : ℝ, 0 ≤ R → ∀ η : ℝ, 0 < η → ∃ S : ℝ, 0 ≤ S ∧ ∀ t₀ ∈ Icc 0 T,
    ∀ x₀, ‖x₀‖ ≤ R → ∀ x, IsForwardSol g t₀ x₀ x → ∀ t : ℝ, t₀ + S ≤ t → ‖x t‖ < η)

theorem isKarafyllisGNUAS_def {n : ℕ} (g : ℝ → Euc n → Euc n) : IsKarafyllisGNUAS g =
    (IsGNUAS g ∧
      (∀ T : ℝ, 0 ≤ T → ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ t₀ ∈ Icc 0 T,
        ∀ x₀, ‖x₀‖ ≤ R → ∀ x, IsForwardSol g t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ ≤ M) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ R : ℝ, 0 ≤ R → ∀ η : ℝ, 0 < η → ∃ S : ℝ, 0 ≤ S ∧ ∀ t₀ ∈ Icc 0 T,
        ∀ x₀, ‖x₀‖ ≤ R → ∀ x, IsForwardSol g t₀ x₀ x → ∀ t : ℝ, t₀ + S ≤ t → ‖x t‖ < η)) := by rfl

@[simp, grind =] theorem isKarafyllisGNUAS_iff {n : ℕ} {g : ℝ → Euc n → Euc n} :
    IsKarafyllisGNUAS g ↔ IsGNUAS g ∧
      (∀ T : ℝ, 0 ≤ T → ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ t₀ ∈ Icc 0 T,
        ∀ x₀, ‖x₀‖ ≤ R → ∀ x, IsForwardSol g t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ ≤ M) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ R : ℝ, 0 ≤ R → ∀ η : ℝ, 0 < η → ∃ S : ℝ, 0 ≤ S ∧ ∀ t₀ ∈ Icc 0 T,
        ∀ x₀, ‖x₀‖ ≤ R → ∀ x, IsForwardSol g t₀ x₀ x → ∀ t : ℝ, t₀ + S ≤ t → ‖x t‖ < η) := by
  exact Iff.rfl

theorem IsKarafyllisGNUAS.isGNUAS {n : ℕ} {g : ℝ → Euc n → Euc n} (h : IsKarafyllisGNUAS g) :
    IsGNUAS g := h.1

end NonlinearStability

/-! ### 3. Half-Line Carathéodory Linear Propagator & Dichotomy Spectrum -/

section LinearPropagator

/-- Canonical ℝ-linear equivalence identifying an `n × n` real matrix with the induced continuous
linear operator on `EuclideanSpace ℝ (Fin n)` carrying the Euclidean operator norm. -/
noncomputable def matrixToEuclideanCLM {n : ℕ} : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] Op n :=
  Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap

theorem matrixToEuclideanCLM_def {n : ℕ} :
    (matrixToEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] Op n) =
      Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap := by rfl

@[simp, grind =] theorem matrixToEuclideanCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : Euc n) : matrixToEuclideanCLM M v = Matrix.toEuclideanLin M v := by rfl

@[simp] theorem matrixToEuclideanCLM_one {n : ℕ} :
    matrixToEuclideanCLM (1 : Matrix (Fin n) (Fin n) ℝ) = ContinuousLinearMap.id ℝ (Euc n) := by
  ext v i; simp [Matrix.toEuclideanLin]

@[simp] theorem matrixToEuclideanCLM_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    matrixToEuclideanCLM (M * N) = (matrixToEuclideanCLM M).comp (matrixToEuclideanCLM N) := by
  ext v i; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]

private lemma mem_nhdsWithin_Ici_Icc {t : ℝ} : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t := by
  rw [← Ici_inter_Iic]
  exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds (by linarith)))

private lemma contDiff_clm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContDiff ℝ 1 (fun q : (E →L[ℝ] E) × (E →L[ℝ] E) ↦ q.1.comp q.2) :=
  (ContinuousLinearMap.compL ℝ E E E).isBoundedBilinearMap.contDiff

private lemma neg_comp_comp_add_comp_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X Y Z : E →L[ℝ] E) : (-X.comp Y).comp Z + X.comp (Y.comp Z) = 0 := by
  ext1 v; exact neg_add_cancel (X (Y (Z v)))

private lemma caratheodory_vec {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ODE.IsCaratheodoryLipschitzOn (fun τ (v : Euc n) ↦ A τ v) a b (fun τ ↦ ‖A τ‖) := by
  have hInt := hA.integrableOn_compact_subset (t := Icc a b)
    (fun _ ht ↦ ha.trans ht.1) isCompact_Icc
  simpa only [add_zero] using
    ODE.isCaratheodoryLipschitzOn_linear hab hInt.aestronglyMeasurable hInt.norm integrableOn_zero

private lemma caratheodory_leftComp {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ODE.IsCaratheodoryLipschitzOn (fun τ (X : Op n) ↦ (A τ).comp X) a b
      (fun τ ↦ ‖(ContinuousLinearMap.compL ℝ (Euc n) (Euc n) (Euc n)) (A τ)‖) := by
  let L := ContinuousLinearMap.compL ℝ (Euc n) (Euc n) (Euc n)
  have hInt := L.integrable_comp
    (hA.integrableOn_compact_subset (t := Icc a b) (fun _ ht ↦ ha.trans ht.1) isCompact_Icc)
  simpa only [L, ContinuousLinearMap.compL_apply, add_zero] using
    ODE.isCaratheodoryLipschitzOn_linear hab hInt.aestronglyMeasurable hInt.norm integrableOn_zero

private lemma caratheodory_rightNegComp {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ODE.IsCaratheodoryLipschitzOn (fun τ (X : Op n) ↦ -X.comp (A τ)) a b
      (fun τ ↦ ‖(-(ContinuousLinearMap.compL ℝ (Euc n) (Euc n) (Euc n)).flip) (A τ)‖) := by
  let L := -(ContinuousLinearMap.compL ℝ (Euc n) (Euc n) (Euc n)).flip
  have hInt := L.integrable_comp
    (hA.integrableOn_compact_subset (t := Icc a b) (fun _ ht ↦ ha.trans ht.1) isCompact_Icc)
  simpa only [L, neg_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, add_zero] using
    ODE.isCaratheodoryLipschitzOn_linear hab hInt.aestronglyMeasurable hInt.norm integrableOn_zero

/-- Half-line Carathéodory linear evolution operator `Φ_A(t, s) : ℝⁿ →L[ℝ] ℝⁿ` for `x' = A(t) x`
on `[0, +∞)`, returning `id` outside `Ici 0` or when `A` is not locally integrable on `Ici 0`. -/
noncomputable def linEvol {n : ℕ} (A : ℝ → Op n) (t s : ℝ) : Op n :=
  @dite _ (LocallyIntegrableOn A (Ici 0) volume ∧ 0 ≤ t ∧ 0 ≤ s) (Classical.propDecidable _)
    (fun h ↦ if hst : s ≤ t then
        (caratheodory_leftComp h.1 h.2.2 hst).forwardSol (ContinuousLinearMap.id ℝ (Euc n)) t
      else
        (caratheodory_leftComp h.1 h.2.1 (le_of_not_ge hst)).backwardSol
          (ContinuousLinearMap.id ℝ (Euc n)) t)
    (fun _ ↦ ContinuousLinearMap.id ℝ (Euc n))

/-- Initial-time identity `Φ_A(t, t) = id` for `t ≥ 0`. -/
@[simp] theorem linEvol_self {n : ℕ} (A : ℝ → Op n) {t : ℝ} (ht : 0 ≤ t) :
    linEvol A t t = ContinuousLinearMap.id ℝ (Euc n) := by
  by_cases hA : LocallyIntegrableOn A (Ici 0) volume
  · have h : LocallyIntegrableOn A (Ici 0) volume ∧ 0 ≤ t ∧ 0 ≤ t := ⟨hA, ht, ht⟩
    simp [linEvol, h]
  · simp [linEvol, hA]

private lemma forwardSol_leftComp_eq_linEvol {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {s b : ℝ} (hs : 0 ≤ s) (hsb : s ≤ b)
    {t : ℝ} (ht : t ∈ Icc s b) :
    (caratheodory_leftComp hA hs hsb).forwardSol (ContinuousLinearMap.id ℝ (Euc n)) t =
      linEvol A t s := by
  let idE := ContinuousLinearMap.id ℝ (Euc n)
  let hfb := caratheodory_leftComp hA hs hsb
  let hft := caratheodory_leftComp hA hs ht.1
  have hsub : Icc s t ⊆ Icc s b := Icc_subset_Icc_right ht.2
  have heq := hft.eqOn_forwardSol_of_eq_add_intervalIntegral
    ((hfb.continuousOn_forwardSol idE).mono hsub)
    (fun r hr ↦ hfb.forwardSol_eq_add_intervalIntegral idE r (hsub hr)) ⟨ht.1, le_rfl⟩
  have hcond : LocallyIntegrableOn A (Ici 0) volume ∧ 0 ≤ t ∧ 0 ≤ s := ⟨hA, hs.trans ht.1, hs⟩
  have hdite : linEvol A t s = hft.forwardSol idE t := by simp [linEvol, hcond, ht.1, idE]
  rw [hdite]; exact heq

private lemma backwardSol_leftComp_eq_linEvol {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {a s : ℝ} (ha : 0 ≤ a) (has : a ≤ s)
    {t : ℝ} (ht : t ∈ Icc a s) :
    (caratheodory_leftComp hA ha has).backwardSol (ContinuousLinearMap.id ℝ (Euc n)) t =
      linEvol A t s := by
  let idE := ContinuousLinearMap.id ℝ (Euc n)
  by_cases hst : s ≤ t
  · obtain rfl := le_antisymm ht.2 hst; simp [linEvol_self A (ha.trans has)]
  · let hfa := caratheodory_leftComp hA ha has
    let hft := caratheodory_leftComp hA (ha.trans ht.1) ht.2
    have hsub : Icc t s ⊆ Icc a s := Icc_subset_Icc_left ht.1
    have heq := hft.eqOn_backwardSol_of_eq_sub_intervalIntegral
      ((hfa.continuousOn_backwardSol idE).mono hsub)
      (fun r hr ↦ hfa.backwardSol_eq_sub_intervalIntegral idE r (hsub hr)) ⟨le_rfl, ht.2⟩
    have hcond : LocallyIntegrableOn A (Ici 0) volume ∧ 0 ≤ t ∧ 0 ≤ s :=
      ⟨hA, ha.trans ht.1, ha.trans has⟩
    have hdite : linEvol A t s = hft.backwardSol idE t := by simp [linEvol, hcond, hst, idE]
    rw [hdite]; exact heq

private lemma continuousOn_linEvol_left_Icc {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {a b s : ℝ} (ha : 0 ≤ a) (hs : s ∈ Icc a b) :
    ContinuousOn (fun t ↦ linEvol A t s) (Icc a b) := by
  let idE := ContinuousLinearMap.id ℝ (Euc n)
  rw [(Icc_union_Icc_eq_Icc hs.1 hs.2).symm]
  exact ContinuousOn.union_of_isClosed
    (((caratheodory_leftComp hA ha hs.1).continuousOn_backwardSol idE).congr
      fun t ht ↦ (backwardSol_leftComp_eq_linEvol hA ha hs.1 ht).symm)
    (((caratheodory_leftComp hA (ha.trans hs.1) hs.2).continuousOn_forwardSol idE).congr
      fun t ht ↦ (forwardSol_leftComp_eq_linEvol hA (ha.trans hs.1) hs.2 ht).symm)
    isClosed_Icc isClosed_Icc

private lemma linEvol_op_eq_add_integral {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    linEvol A t s = ContinuousLinearMap.id ℝ (Euc n) + ∫ τ in s..t, (A τ).comp (linEvol A τ s) := by
  let idE := ContinuousLinearMap.id ℝ (Euc n)
  by_cases hst : s ≤ t
  · rw [← forwardSol_leftComp_eq_linEvol hA hs hst ⟨hst, le_rfl⟩,
      (caratheodory_leftComp hA hs hst).forwardSol_eq_add_intervalIntegral idE t ⟨hst, le_rfl⟩]
    congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hst] at hτ; rw [forwardSol_leftComp_eq_linEvol hA hs hst hτ]
  · have hts : t ≤ s := le_of_not_ge hst
    rw [← backwardSol_leftComp_eq_linEvol hA ht hts ⟨le_rfl, hts⟩,
      (caratheodory_leftComp hA ht hts).backwardSol_eq_sub_intervalIntegral idE t ⟨le_rfl, hts⟩,
      sub_eq_add_neg, ← intervalIntegral.integral_symm]
    congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_ge hts] at hτ; rw [backwardSol_leftComp_eq_linEvol hA ht hts hτ]

/-- Integral equation for `linEvol`: `Φ_A(t, s) v = v + ∫ τ in s..t, A τ (Φ_A(τ, s) v)`. -/
theorem linEvol_eq_add_integral {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (v : Euc n) :
    linEvol A t s v = v + ∫ τ in s..t, A τ (linEvol A τ s v) := by
  let ev := ContinuousLinearMap.apply ℝ (Euc n) v
  have ha : 0 ≤ min s t := le_min hs ht
  have hint_op : IntegrableOn (fun τ ↦ (A τ).comp (linEvol A τ s)) (uIcc s t) volume := by
    rw [uIcc]
    exact (caratheodory_leftComp hA ha min_le_max).integrableOn_comp
      (continuousOn_linEvol_left_Icc hA ha ⟨min_le_left s t, le_max_left s t⟩)
  have heq := congrArg ev (linEvol_op_eq_add_integral hA ht hs)
  rw [map_add, ← ev.intervalIntegral_comp_comm hint_op.intervalIntegrable] at heq
  exact heq

private lemma eq_linEvol_of_eq_add_integral {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {a b s : ℝ} (ha : 0 ≤ a) (hs : s ∈ Icc a b)
    {v : Euc n} {x : ℝ → Euc n} (hx : ContinuousOn x (Icc a b))
    (hsol : ∀ t ∈ Icc a b, x t = v + ∫ τ in s..t, A τ (x τ)) {t : ℝ} (ht : t ∈ Icc a b) :
    x t = linEvol A t s v := by
  have hxs : x s = v := by simpa using hsol s hs
  have hlin_cont : ContinuousOn (fun r ↦ linEvol A r s v) (Icc a b) :=
    (ContinuousLinearMap.apply ℝ _ v).continuous.comp_continuousOn
      (continuousOn_linEvol_left_Icc hA ha hs)
  rcases le_total s t with hst | hts
  · have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
    have hfv := caratheodory_vec hA (ha.trans hs.1) hs.2
    have hbnd := ODE.norm_sub_le_of_eq_add_intervalIntegral hfv (hx.mono hsub)
      (hlin_cont.mono hsub) (hfv.integrableOn_comp (hlin_cont.mono hsub))
      (fun r hr ↦ by rw [hxs]; exact hsol r (hsub hr))
      (fun r hr ↦ by
        rw [linEvol_self A (ha.trans hs.1)]
        exact linEvol_eq_add_integral hA ((ha.trans hs.1).trans hr.1) (ha.trans hs.1) v)
      t ⟨hst, ht.2⟩
    simp only [hxs, linEvol_self A (ha.trans hs.1), ContinuousLinearMap.id_apply, sub_self,
      norm_zero, intervalIntegral.integral_zero, add_zero, zero_mul] at hbnd
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hbnd)
  · have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
    have hfv := caratheodory_vec hA ha hs.1
    have hbnd := ODE.norm_sub_le_of_eq_sub_intervalIntegral hfv (hx.mono hsub)
      (hlin_cont.mono hsub) (hfv.integrableOn_comp (hlin_cont.mono hsub))
      (fun r hr ↦ by
        rw [hxs, sub_eq_add_neg, ← intervalIntegral.integral_symm]; exact hsol r (hsub hr))
      (fun r hr ↦ by
        rw [linEvol_self A (ha.trans hs.1), sub_eq_add_neg, ← intervalIntegral.integral_symm]
        exact linEvol_eq_add_integral hA (ha.trans hr.1) (ha.trans hs.1) v)
      t ⟨ht.1, hts⟩
    simp only [hxs, linEvol_self A (ha.trans hs.1), ContinuousLinearMap.id_apply, sub_self,
      norm_zero, intervalIntegral.integral_zero, add_zero, zero_mul] at hbnd
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hbnd)

private lemma ac_and_ae_hasDerivAt_linEvol {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {B s : ℝ} (hB : 0 ≤ B) (hsB : s ∈ Icc 0 B)
    (v : Euc n) :
    AbsolutelyContinuousOnInterval (fun u ↦ linEvol A u s v) 0 B ∧
      ∀ᵐ u ∂volume.restrict (Icc 0 B),
        HasDerivAt (fun r ↦ linEvol A r s v) (A u (linEvol A u s v)) u := by
  let y : ℝ → Euc n := fun u ↦ linEvol A u s v
  have hy_cont : ContinuousOn y (Icc 0 B) :=
    (ContinuousLinearMap.apply ℝ _ v).continuous.comp_continuousOn
      (continuousOn_linEvol_left_Icc hA le_rfl hsB)
  have hint := (caratheodory_vec hA le_rfl hB).integrableOn_comp hy_cont
  refine (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := y) hB hint).mpr fun u hu ↦ ?_
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (uIcc_subset_Icc hsB ⟨le_rfl, hB⟩)).intervalIntegrable
    (hint.mono_set (uIcc_subset_Icc ⟨le_rfl, hB⟩ hu)).intervalIntegrable
  dsimp only [y] at hadj ⊢
  rw [linEvol_eq_add_integral hA hu.1 hsB.1 v, linEvol_eq_add_integral hA le_rfl hsB.1 v,
    ← hadj, add_assoc]

/-- Cocycle / transition property `Φ_A(t, r) ∘ Φ_A(r, s) = Φ_A(t, s)` for `t, r, s ≥ 0`. -/
theorem linEvol_comp {n : ℕ} {A : ℝ → Op n} (hA : LocallyIntegrableOn A (Ici 0) volume)
    {t r s : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (linEvol A t r).comp (linEvol A r s) = linEvol A t s := by
  ext1 v
  let B := max (max t r) s
  have hB : 0 ≤ B := hs.trans (le_max_right _ s)
  have hB_t : t ∈ Icc 0 B := ⟨ht, (le_max_left t r).trans (le_max_left _ s)⟩
  have hB_r : r ∈ Icc 0 B := ⟨hr, (le_max_right t r).trans (le_max_left _ s)⟩
  have hB_s : s ∈ Icc 0 B := ⟨hs, le_max_right _ s⟩
  have hy_cont : ContinuousOn (fun u ↦ linEvol A u s v) (Icc 0 B) :=
    (ContinuousLinearMap.apply ℝ _ v).continuous.comp_continuousOn
      (continuousOn_linEvol_left_Icc hA le_rfl hB_s)
  have hint_B := (caratheodory_vec hA le_rfl hB).integrableOn_comp hy_cont
  have hsol_r : ∀ u ∈ Icc 0 B,
      linEvol A u s v = linEvol A r s v + ∫ τ in r..u, A τ (linEvol A τ s v) := fun u hu ↦ by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint_B.mono_set (uIcc_subset_Icc hB_s hB_r)).intervalIntegrable
      (hint_B.mono_set (uIcc_subset_Icc hB_r hu)).intervalIntegrable
    rw [linEvol_eq_add_integral hA hu.1 hs v, linEvol_eq_add_integral hA hr hs v, ← hadj, add_assoc]
  exact (eq_linEvol_of_eq_add_integral hA le_rfl hB_r hy_cont hsol_r hB_t).symm

/-- Invertibility of `linEvol`: `Φ_A(t, s) ∘ Φ_A(s, t) = id` for `t, s ≥ 0`. -/
@[simp] theorem linEvol_comp_self {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (linEvol A t s).comp (linEvol A s t) = ContinuousLinearMap.id ℝ (Euc n) := by
  rw [linEvol_comp hA ht hs ht, linEvol_self A ht]

private lemma rightNegSol_eq_linEvol_zero_left {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {M : ℝ} (hM : 0 ≤ M) :
    EqOn ((caratheodory_rightNegComp hA le_rfl hM).forwardSol (ContinuousLinearMap.id ℝ (Euc n)))
      (fun s ↦ linEvol A 0 s) (Icc 0 M) := by
  let idE := ContinuousLinearMap.id ℝ (Euc n)
  let hfr := caratheodory_rightNegComp hA le_rfl hM
  let hfl := caratheodory_leftComp hA le_rfl hM
  have hprod_ac : AbsolutelyContinuousOnInterval
      (fun τ ↦ (hfr.forwardSol idE τ).comp (hfl.forwardSol idE τ)) 0 M :=
    ((hfr.absolutelyContinuousOnInterval_forwardSol idE).prodMk
      (hfl.absolutelyContinuousOnInterval_forwardSol idE)).comp_of_contDiffAt
      (φ := fun q : Op n × Op n ↦ q.1.comp q.2) fun _ _ ↦ contDiff_clm_comp.contDiffAt
  have hderiv_zero : ∀ᵐ τ ∂volume.restrict (Icc 0 M),
      HasDerivAt (fun u ↦ (hfr.forwardSol idE u).comp (hfl.forwardSol idE u)) 0 τ := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hfr.ae_hasDerivAt_forwardSol idE),
      (ae_restrict_iff' measurableSet_Icc).mp (hfl.ae_hasDerivAt_forwardSol idE)] with τ hR' hΦ' hτ
    exact ((hR' hτ).clm_comp (hΦ' hτ)).congr_deriv (neg_comp_comp_add_comp_comp _ _ _)
  have hconst := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := fun u ↦ (hfr.forwardSol idE u).comp (hfl.forwardSol idE u))
    (g := fun _ ↦ 0) hM integrableOn_zero).mp ⟨hprod_ac, hderiv_zero⟩
  intro s hs
  have hs_prod : (hfr.forwardSol idE s).comp (linEvol A s 0) = idE := by
    have hcs := hconst s hs
    rw [hfr.forwardSol_initial idE, hfl.forwardSol_initial idE, ContinuousLinearMap.comp_id,
      intervalIntegral.integral_zero, add_zero,
      forwardSol_leftComp_eq_linEvol hA le_rfl hM hs] at hcs
    exact hcs
  have hid_s : (linEvol A s 0).comp (linEvol A 0 s) = idE := linEvol_comp_self hA hs.1 le_rfl
  have h1 : hfr.forwardSol idE s =
      (hfr.forwardSol idE s).comp ((linEvol A s 0).comp (linEvol A 0 s)) := by
    rw [hid_s, ContinuousLinearMap.comp_id]
  rw [h1, ← ContinuousLinearMap.comp_assoc, hs_prod, ContinuousLinearMap.id_comp]

/-- Joint continuity of `(t, s) ↦ linEvol A t s` on `[0, +∞) × [0, +∞)`. -/
theorem continuousOn_linEvol {n : ℕ} {A : ℝ → Op n} (hA : LocallyIntegrableOn A (Ici 0) volume) :
    ContinuousOn (fun p : ℝ × ℝ ↦ linEvol A p.1 p.2) (Ici 0 ×ˢ Ici 0) := by
  have hleft : ContinuousOn (fun t ↦ linEvol A t 0) (Ici 0) := fun t ht ↦
    ((continuousOn_linEvol_left_Icc hA le_rfl ⟨le_rfl, by linarith [mem_Ici.mp ht]⟩) t
      ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin mem_nhdsWithin_Ici_Icc
  have hright : ContinuousOn (fun s ↦ linEvol A 0 s) (Ici 0) := fun s hs ↦ by
    have hM : 0 ≤ s + 1 := by linarith [mem_Ici.mp hs]
    exact (((caratheodory_rightNegComp hA le_rfl hM).continuousOn_forwardSol _).congr
      (rightNegSol_eq_linEvol_zero_left hA hM).symm s
      ⟨hs, by linarith⟩).mono_of_mem_nhdsWithin mem_nhdsWithin_Ici_Icc
  exact (contDiff_clm_comp.continuous.comp_continuousOn (hleft.prodMap hright)).congr
    fun p hp ↦ (linEvol_comp hA hp.1 le_rfl hp.2).symm

/-- Explicit propagator of the scalar multiple system `x' = c x`:
`linEvol (fun _ ↦ c • id) t s = exp (c * (t - s)) • id`. -/
theorem linEvol_const_smul_id {n : ℕ} (c : ℝ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    linEvol (fun _ ↦ c • ContinuousLinearMap.id ℝ (Euc n)) t s =
      Real.exp (c * (t - s)) • ContinuousLinearMap.id ℝ (Euc n) := by
  ext1 v
  let A : ℝ → Op n := fun _ ↦ c • ContinuousLinearMap.id ℝ _
  have hA : LocallyIntegrableOn A (Ici 0) volume := locallyIntegrableOn_const _
  let x : ℝ → Euc n := fun u ↦ Real.exp (c * (u - s)) • v
  have hx_deriv : ∀ u : ℝ, HasDerivAt x (A u (x u)) u := fun u ↦ by
    refine ((((hasDerivAt_id' u).sub_const s).const_mul c).exp.smul_const v).congr_deriv ?_
    simp only [x, A, smul_apply, ContinuousLinearMap.id_apply, smul_smul]; congr 1; ring
  have hx_cont : Continuous x :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).smul
      continuous_const
  have hsol : ∀ u ∈ Icc 0 (max t s), x u = v + ∫ τ in s..u, A τ (x τ) := fun u _ ↦ by
    have hint : IntervalIntegrable (fun τ ↦ A τ (x τ)) volume s u :=
      (hx_cont.const_smul c).intervalIntegrable s u
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hx_deriv r) hint]; simp [x]
  simpa only [x, smul_apply, ContinuousLinearMap.id_apply] using
    (eq_linEvol_of_eq_add_integral hA le_rfl ⟨hs, le_max_right t s⟩ hx_cont.continuousOn
      hsol ⟨ht, le_max_left t s⟩).symm

/-- Spectral-shift propagator identity:
`linEvol (fun τ ↦ A τ - lam • id) t s = exp (-lam * (t - s)) • linEvol A t s`. -/
theorem linEvol_sub_smul_id {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) (lam : ℝ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    linEvol (fun τ ↦ A τ - lam • ContinuousLinearMap.id ℝ (Euc n)) t s =
      Real.exp (-lam * (t - s)) • linEvol A t s := by
  ext1 v
  let A' : ℝ → Op n := fun τ ↦ A τ - lam • ContinuousLinearMap.id ℝ _
  have hA' : LocallyIntegrableOn A' (Ici 0) volume := hA.sub (locallyIntegrableOn_const _)
  let B := max t s
  have hB : 0 ≤ B := ht.trans (le_max_left t s)
  have hsB : s ∈ Icc 0 B := ⟨hs, le_max_right t s⟩
  have hy_ac := ac_and_ae_hasDerivAt_linEvol hA hB hsB v
  let φ : ℝ → ℝ := fun u ↦ Real.exp (-lam * (u - s))
  have hφ_cd : ContDiff ℝ 1 φ :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  let x : ℝ → Euc n := fun u ↦ φ u • linEvol A u s v
  have hx_ac : AbsolutelyContinuousOnInterval x 0 B :=
    (hφ_cd.contDiffOn.absolutelyContinuousOnInterval.prodMk hy_ac.1).comp_of_contDiffAt
      (φ := fun q : ℝ × Euc n ↦ q.1 • q.2) fun _ _ ↦ (contDiff_smul (n := 1)).contDiffAt
  have hx_ae : ∀ᵐ u ∂volume.restrict (Icc 0 B), HasDerivAt x (A' u (x u)) u := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hy_ac.2] with u hy' hu
    have hφ' : HasDerivAt φ (-lam * φ u) u := by
      refine ((((hasDerivAt_id' u).sub_const s).const_mul (-lam)).exp).congr_deriv ?_
      dsimp only [φ]; ring
    refine (hφ'.smul (hy' hu)).congr_deriv ?_
    simp only [A', x, sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]; module
  have hx_cont : ContinuousOn x (Icc 0 B) := by simpa only [uIcc_of_le hB] using hx_ac.continuousOn
  have hint_A'x := (caratheodory_vec hA' le_rfl hB).integrableOn_comp hx_cont
  have hx_int0 := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := x) hB hint_A'x).mp ⟨hx_ac, hx_ae⟩
  have hsol : ∀ u ∈ Icc 0 B, x u = v + ∫ τ in s..u, A' τ (x τ) := fun u hu ↦ by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint_A'x.mono_set (uIcc_subset_Icc ⟨le_rfl, hB⟩ hsB)).intervalIntegrable
      (hint_A'x.mono_set (uIcc_subset_Icc hsB hu)).intervalIntegrable
    have hxs : x s = v := by simp [x, φ, linEvol_self A hs]
    rw [hx_int0 u hu, ← hadj, ← add_assoc, ← hx_int0 s hsB, hxs]
  simpa only [x, φ, smul_apply] using
    (eq_linEvol_of_eq_add_integral hA' le_rfl hsB hx_cont hsol ⟨ht, le_max_left t s⟩).symm

/-- **Variation-of-constants (Duhamel) formula** for `linEvol (A + B)`:
`Φ_{A+B}(t, s) v = Φ_A(t, s) v + ∫ τ in s..t, Φ_A(t, τ) (B τ (Φ_{A+B}(τ, s) v))`. -/
theorem linEvol_add_eq_duhamel {n : ℕ} {A B : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) (hB : LocallyIntegrableOn B (Ici 0) volume)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (v : Euc n) :
    linEvol (fun τ ↦ A τ + B τ) t s v =
      linEvol A t s v +
        ∫ τ in s..t, linEvol A t τ (B τ (linEvol (fun u ↦ A u + B u) τ s v)) := by
  let idE := ContinuousLinearMap.id ℝ (Euc n)
  have hAB : LocallyIntegrableOn (fun τ ↦ A τ + B τ) (Ici 0) volume := hA.add hB
  let M := max t s
  have hM : 0 ≤ M := ht.trans (le_max_left t s)
  have htM : t ∈ Icc 0 M := ⟨ht, le_max_left t s⟩
  have hsM : s ∈ Icc 0 M := ⟨hs, le_max_right t s⟩
  let hfr := caratheodory_rightNegComp hA le_rfl hM
  have hR_eq := rightNegSol_eq_linEvol_zero_left hA hM
  let z : ℝ → Euc n := fun τ ↦ linEvol (fun u ↦ A u + B u) τ s v
  have hz_cont : ContinuousOn z (Icc 0 M) :=
    (ContinuousLinearMap.apply ℝ _ v).continuous.comp_continuousOn
      (continuousOn_linEvol_left_Icc hAB le_rfl hsM)
  have hz_ac := ac_and_ae_hasDerivAt_linEvol hAB hM hsM v
  let w : ℝ → Euc n := fun τ ↦ hfr.forwardSol idE τ (z τ)
  have happ_cd := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Euc n) (F := Euc n)).contDiff (n := 1)
  have hw_ac : AbsolutelyContinuousOnInterval w 0 M :=
    ((hfr.absolutelyContinuousOnInterval_forwardSol idE).prodMk hz_ac.1).comp_of_contDiffAt
      (φ := fun q : Op n × Euc n ↦ q.1 q.2) fun _ _ ↦ happ_cd.contDiffAt
  have hRBz_int : IntegrableOn (fun τ ↦ hfr.forwardSol idE τ (B τ (z τ))) (Icc 0 M) volume := by
    have hBz_int := (caratheodory_vec hB le_rfl hM).integrableOn_comp hz_cont
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hfr.continuousOn_forwardSol idE)
    refine (hBz_int.norm.const_mul (max C 0)).mono'
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((hfr.continuousOn_forwardSol idE).aestronglyMeasurable measurableSet_Icc
          |>.prodMk hBz_int.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact ((hfr.forwardSol idE τ).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((hC τ hτ).trans (le_max_left C 0)) (norm_nonneg _))
  have hw_ae : ∀ᵐ τ ∂volume.restrict (Icc 0 M),
      HasDerivAt w (hfr.forwardSol idE τ (B τ (z τ))) τ := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hfr.ae_hasDerivAt_forwardSol idE),
      (ae_restrict_iff' measurableSet_Icc).mp hz_ac.2] with τ hR' hz' hτ
    refine ((hR' hτ).clm_apply (hz' hτ)).congr_deriv ?_
    change -hfr.forwardSol idE τ (A τ (z τ)) + hfr.forwardSol idE τ (A τ (z τ) + B τ (z τ)) = _
    rw [map_add, neg_add_cancel_left]
  have hw_int0 := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := w) hM hRBz_int).mp ⟨hw_ac, hw_ae⟩
  have hw_st : w t - w s = ∫ τ in s..t, hfr.forwardSol idE τ (B τ (z τ)) := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hRBz_int.mono_set (uIcc_subset_Icc ⟨le_rfl, hM⟩ hsM)).intervalIntegrable
      (hRBz_int.mono_set (uIcc_subset_Icc hsM htM)).intervalIntegrable
    rw [hw_int0 t htM, hw_int0 s hsM, ← hadj]; abel
  have happ := congrArg (linEvol A t 0) hw_st
  rw [map_sub, ← (linEvol A t 0).intervalIntegral_comp_comm
      (hRBz_int.mono_set (uIcc_subset_Icc hsM htM)).intervalIntegrable] at happ
  have hwt : linEvol A t 0 (w t) = z t := by
    change ((linEvol A t 0).comp (hfr.forwardSol idE t)) (z t) = z t
    rw [hR_eq htM, linEvol_comp_self hA ht le_rfl, ContinuousLinearMap.id_apply]
  have hws : linEvol A t 0 (w s) = linEvol A t s v := by
    change ((linEvol A t 0).comp (hfr.forwardSol idE s)) (z s) = _
    rw [hR_eq hsM, linEvol_comp hA ht le_rfl hs, show z s = v from by simp [z, linEvol_self _ hs]]
  have hrhs : (∫ τ in s..t, linEvol A t 0 (hfr.forwardSol idE τ (B τ (z τ)))) =
      ∫ τ in s..t, linEvol A t τ (B τ (z τ)) :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      have hτM : τ ∈ Icc 0 M := uIcc_subset_Icc hsM htM hτ
      change ((linEvol A t 0).comp (hfr.forwardSol idE τ)) (B τ (z τ)) = _
      rw [hR_eq hτM, linEvol_comp hA ht le_rfl hτM.1]
  rw [hwt, hws, hrhs] at happ; rw [add_comm]; exact eq_add_of_sub_eq happ

/-- **Nonuniform exponential dichotomy (NUED)** on `J ⊆ [0, +∞)` with invariant projector `P` and
explicit constants `(K, α, ε)` (`\label{dichotomy}`). -/
def HasNUEDOnWith {n : ℕ} (A : ℝ → Op n) (J : Set ℝ) (P : ℝ → Op n) (K α ε : ℝ) : Prop :=
  J ⊆ Ici 0 ∧ (∀ t ∈ J, IsIdempotentElem (P t)) ∧ 1 ≤ K ∧ 0 < α ∧ 0 ≤ ε ∧ ε < α ∧
    (∀ t ∈ J, ∀ s ∈ J, (P t).comp (linEvol A t s) = (linEvol A t s).comp (P s)) ∧
    (∀ t ∈ J, ∀ s ∈ J, s ≤ t → ‖(linEvol A t s).comp (P s)‖ ≤ K * Real.exp (-α * (t - s) + ε * s)) ∧
    (∀ t ∈ J, ∀ s ∈ J, t ≤ s →
      ‖(linEvol A t s).comp (ContinuousLinearMap.id ℝ _ - P s)‖ ≤
        K * Real.exp (-α * (s - t) + ε * s))

theorem hasNUEDOnWith_def {n : ℕ} (A : ℝ → Op n) (J : Set ℝ) (P : ℝ → Op n) (K α ε : ℝ) :
    HasNUEDOnWith A J P K α ε =
      (J ⊆ Ici 0 ∧ (∀ t ∈ J, IsIdempotentElem (P t)) ∧ 1 ≤ K ∧ 0 < α ∧ 0 ≤ ε ∧ ε < α ∧
        (∀ t ∈ J, ∀ s ∈ J, (P t).comp (linEvol A t s) = (linEvol A t s).comp (P s)) ∧
        (∀ t ∈ J, ∀ s ∈ J, s ≤ t →
          ‖(linEvol A t s).comp (P s)‖ ≤ K * Real.exp (-α * (t - s) + ε * s)) ∧
        (∀ t ∈ J, ∀ s ∈ J, t ≤ s →
          ‖(linEvol A t s).comp (ContinuousLinearMap.id ℝ _ - P s)‖ ≤
            K * Real.exp (-α * (s - t) + ε * s))) := by rfl

@[simp, grind =] theorem hasNUEDOnWith_iff {n : ℕ} {A : ℝ → Op n} {J : Set ℝ} {P : ℝ → Op n}
    {K α ε : ℝ} : HasNUEDOnWith A J P K α ε ↔
      J ⊆ Ici 0 ∧ (∀ t ∈ J, IsIdempotentElem (P t)) ∧ 1 ≤ K ∧ 0 < α ∧ 0 ≤ ε ∧ ε < α ∧
        (∀ t ∈ J, ∀ s ∈ J, (P t).comp (linEvol A t s) = (linEvol A t s).comp (P s)) ∧
        (∀ t ∈ J, ∀ s ∈ J, s ≤ t →
          ‖(linEvol A t s).comp (P s)‖ ≤ K * Real.exp (-α * (t - s) + ε * s)) ∧
        (∀ t ∈ J, ∀ s ∈ J, t ≤ s →
          ‖(linEvol A t s).comp (ContinuousLinearMap.id ℝ _ - P s)‖ ≤
            K * Real.exp (-α * (s - t) + ε * s)) := by exact Iff.rfl

/-- Nonuniform exponential dichotomy on `J` with invariant projector `P`. -/
def HasNUEDOn {n : ℕ} (A : ℝ → Op n) (J : Set ℝ) (P : ℝ → Op n) : Prop :=
  ∃ K α ε : ℝ, HasNUEDOnWith A J P K α ε
theorem hasNUEDOn_def {n : ℕ} (A : ℝ → Op n) (J : Set ℝ) (P : ℝ → Op n) :
    HasNUEDOn A J P = (∃ K α ε : ℝ, HasNUEDOnWith A J P K α ε) := by rfl
@[simp, grind =] theorem hasNUEDOn_iff {n : ℕ} {A : ℝ → Op n} {J : Set ℝ} {P : ℝ → Op n} :
    HasNUEDOn A J P ↔ ∃ K α ε : ℝ, HasNUEDOnWith A J P K α ε := by exact Iff.rfl

/-- Nonuniform exponential dichotomy on `[0, +∞)` with invariant projector `P`. -/
def HasNUED {n : ℕ} (A P : ℝ → Op n) : Prop := HasNUEDOn A (Ici 0) P
theorem hasNUED_def {n : ℕ} (A P : ℝ → Op n) : HasNUED A P = HasNUEDOn A (Ici 0) P := by rfl
@[simp, grind =] theorem hasNUED_iff {n : ℕ} {A P : ℝ → Op n} :
    HasNUED A P ↔ ∃ K α ε : ℝ, HasNUEDOnWith A (Ici 0) P K α ε := by exact Iff.rfl

/-- Existence of a nonuniform exponential dichotomy on `J`. -/
def AdmitsNUEDOn {n : ℕ} (A : ℝ → Op n) (J : Set ℝ) : Prop := ∃ P, HasNUEDOn A J P
theorem admitsNUEDOn_def {n : ℕ} (A : ℝ → Op n) (J : Set ℝ) :
    AdmitsNUEDOn A J = (∃ P, HasNUEDOn A J P) := by rfl
@[simp, grind =] theorem admitsNUEDOn_iff {n : ℕ} {A : ℝ → Op n} {J : Set ℝ} :
    AdmitsNUEDOn A J ↔ ∃ P K α ε, HasNUEDOnWith A J P K α ε := by simp [AdmitsNUEDOn, HasNUEDOn]

/-- Existence of a nonuniform exponential dichotomy on `[0, +∞)`. -/
def AdmitsNUED {n : ℕ} (A : ℝ → Op n) : Prop := AdmitsNUEDOn A (Ici 0)
theorem admitsNUED_def {n : ℕ} (A : ℝ → Op n) : AdmitsNUED A = AdmitsNUEDOn A (Ici 0) := by rfl
@[simp, grind =] theorem admitsNUED_iff {n : ℕ} {A : ℝ → Op n} :
    AdmitsNUED A ↔ ∃ P K α ε, HasNUEDOnWith A (Ici 0) P K α ε := by simp [AdmitsNUED]

/-- **Nonuniform exponential stability (NUES)** on `J ⊆ [0, +∞)` with explicit constants
`(K, α, ε)` (`\label{NUES}`). -/
def IsNUESOnWith {n : ℕ} (A : ℝ → Op n) (J : Set ℝ) (K α ε : ℝ) : Prop :=
  J ⊆ Ici 0 ∧ 1 ≤ K ∧ 0 < α ∧ 0 ≤ ε ∧ ε < α ∧
    ∀ t ∈ J, ∀ s ∈ J, s ≤ t → ‖linEvol A t s‖ ≤ K * Real.exp (-α * (t - s) + ε * s)

theorem isNUESOnWith_def {n : ℕ} (A : ℝ → Op n) (J : Set ℝ) (K α ε : ℝ) : IsNUESOnWith A J K α ε =
    (J ⊆ Ici 0 ∧ 1 ≤ K ∧ 0 < α ∧ 0 ≤ ε ∧ ε < α ∧
      ∀ t ∈ J, ∀ s ∈ J, s ≤ t → ‖linEvol A t s‖ ≤ K * Real.exp (-α * (t - s) + ε * s)) := by rfl

@[simp, grind =] theorem isNUESOnWith_iff {n : ℕ} {A : ℝ → Op n} {J : Set ℝ} {K α ε : ℝ} :
    IsNUESOnWith A J K α ε ↔ J ⊆ Ici 0 ∧ 1 ≤ K ∧ 0 < α ∧ 0 ≤ ε ∧ ε < α ∧
      ∀ t ∈ J, ∀ s ∈ J, s ≤ t → ‖linEvol A t s‖ ≤ K * Real.exp (-α * (t - s) + ε * s) := by
  exact Iff.rfl

/-- Nonuniform exponential stability on `J ⊆ [0, +∞)`. -/
def IsNUESOn {n : ℕ} (A : ℝ → Op n) (J : Set ℝ) : Prop := ∃ K α ε : ℝ, IsNUESOnWith A J K α ε
theorem isNUESOn_def {n : ℕ} (A : ℝ → Op n) (J : Set ℝ) :
    IsNUESOn A J = (∃ K α ε : ℝ, IsNUESOnWith A J K α ε) := by rfl
@[simp, grind =] theorem isNUESOn_iff {n : ℕ} {A : ℝ → Op n} {J : Set ℝ} :
    IsNUESOn A J ↔ ∃ K α ε : ℝ, IsNUESOnWith A J K α ε := by exact Iff.rfl

/-- Nonuniform exponential stability on `[0, +∞)`. -/
def IsNUES {n : ℕ} (A : ℝ → Op n) : Prop := IsNUESOn A (Ici 0)
theorem isNUES_def {n : ℕ} (A : ℝ → Op n) : IsNUES A = IsNUESOn A (Ici 0) := by rfl
@[simp, grind =] theorem isNUES_iff {n : ℕ} {A : ℝ → Op n} :
    IsNUES A ↔ ∃ K α ε : ℝ, IsNUESOnWith A (Ici 0) K α ε := by exact Iff.rfl

/-- `IsNUESOnWith A J K α ε` is equivalent to `HasNUEDOnWith A J (fun _ ↦ id) K α ε`. -/
theorem isNUESOnWith_iff_hasNUEDOnWith_id {n : ℕ} (A : ℝ → Op n) (J : Set ℝ) (K α ε : ℝ) :
    IsNUESOnWith A J K α ε ↔ HasNUEDOnWith A J (fun _ ↦ ContinuousLinearMap.id ℝ _) K α ε := by
  rw [isNUESOnWith_iff, hasNUEDOnWith_iff]
  have hid : IsIdempotentElem (ContinuousLinearMap.id ℝ (Euc n)) := rfl
  refine ⟨fun ⟨hJ, hK, hα, hε0, hεα, hbnd⟩ ↦
    ⟨hJ, fun _ _ ↦ hid, hK, hα, hε0, hεα, fun _ _ _ _ ↦ rfl,
      by simpa only [ContinuousLinearMap.comp_id] using hbnd, fun _ _ _ _ _ ↦ ?_⟩,
    fun ⟨hJ, _, hK, hα, hε0, hεα, _, hbnd, _⟩ ↦
      ⟨hJ, hK, hα, hε0, hεα, by simpa only [ContinuousLinearMap.comp_id] using hbnd⟩⟩
  rw [sub_self, ContinuousLinearMap.comp_zero, norm_zero]
  exact mul_nonneg (zero_le_one.trans hK) (Real.exp_nonneg _)

/-- **Nonuniform exponential dichotomy spectrum** `Σ(A)` (`\label{sistemaperturbado}`). -/
def nonuniformSpectrum {n : ℕ} (A : ℝ → Op n) : Set ℝ :=
  {lam : ℝ | ¬ AdmitsNUED (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ _)}
theorem nonuniformSpectrum_def {n : ℕ} (A : ℝ → Op n) : nonuniformSpectrum A =
    {lam : ℝ | ¬ AdmitsNUED (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ _)} := by rfl
@[simp, grind =] theorem mem_nonuniformSpectrum_iff {n : ℕ} {A : ℝ → Op n} {lam : ℝ} :
    lam ∈ nonuniformSpectrum A ↔
      ¬ AdmitsNUED (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ _) := by exact Iff.rfl

/-- Fixed-`ε` nonuniform exponential dichotomy spectrum `Σ_ε(A)`. -/
def fixedEpsSpectrum {n : ℕ} (A : ℝ → Op n) (ε : ℝ) : Set ℝ :=
  {lam : ℝ | ¬ ∃ P K α,
    HasNUEDOnWith (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ _) (Ici 0) P K α ε}
theorem fixedEpsSpectrum_def {n : ℕ} (A : ℝ → Op n) (ε : ℝ) : fixedEpsSpectrum A ε =
    {lam : ℝ | ¬ ∃ P K α,
      HasNUEDOnWith (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ _) (Ici 0) P K α ε} := by rfl
@[simp, grind =] theorem mem_fixedEpsSpectrum_iff {n : ℕ} {A : ℝ → Op n} {ε lam : ℝ} :
    lam ∈ fixedEpsSpectrum A ε ↔ ¬ ∃ P K α,
      HasNUEDOnWith (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ _) (Ici 0) P K α ε := by
  exact Iff.rfl

theorem nonuniformSpectrum_subset_fixedEpsSpectrum {n : ℕ} (A : ℝ → Op n) (ε : ℝ) :
    nonuniformSpectrum A ⊆ fixedEpsSpectrum A ε :=
  fun _ hlam ⟨P, K, α, h⟩ ↦ hlam (admitsNUED_iff.mpr ⟨P, K, α, ε, h⟩)

/-- Half `(M e^{δ s}, ν)`-nonuniform bounded growth of `linEvol A` on `[0, +∞)`. -/
def HasHalfNonuniformBoundedGrowth {n : ℕ} (A : ℝ → Op n) : Prop :=
  ∃ M ν δ : ℝ, 1 ≤ M ∧ 0 ≤ ν ∧ 0 ≤ δ ∧
    ∀ t s : ℝ, 0 ≤ s → s ≤ t → ‖linEvol A t s‖ ≤ M * Real.exp (ν * (t - s) + δ * s)
theorem hasHalfNonuniformBoundedGrowth_def {n : ℕ} (A : ℝ → Op n) :
    HasHalfNonuniformBoundedGrowth A = (∃ M ν δ : ℝ, 1 ≤ M ∧ 0 ≤ ν ∧ 0 ≤ δ ∧
      ∀ t s : ℝ, 0 ≤ s → s ≤ t → ‖linEvol A t s‖ ≤ M * Real.exp (ν * (t - s) + δ * s)) := by rfl
@[simp, grind =] theorem hasHalfNonuniformBoundedGrowth_iff {n : ℕ} {A : ℝ → Op n} :
    HasHalfNonuniformBoundedGrowth A ↔ ∃ M ν δ : ℝ, 1 ≤ M ∧ 0 ≤ ν ∧ 0 ≤ δ ∧
      ∀ t s : ℝ, 0 ≤ s → s ≤ t → ‖linEvol A t s‖ ≤ M * Real.exp (ν * (t - s) + δ * s) := by
  exact Iff.rfl

/-- Two-sided `(M e^{δ s}, ν)`-nonuniform bounded growth of `linEvol A` on `[0, +∞)`. -/
def HasTwoSidedNonuniformBoundedGrowth {n : ℕ} (A : ℝ → Op n) : Prop :=
  ∃ M ν δ : ℝ, 1 ≤ M ∧ 0 ≤ ν ∧ 0 ≤ δ ∧
    ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ‖linEvol A t s‖ ≤ M * Real.exp (ν * |t - s| + δ * s)
theorem hasTwoSidedNonuniformBoundedGrowth_def {n : ℕ} (A : ℝ → Op n) :
    HasTwoSidedNonuniformBoundedGrowth A = (∃ M ν δ : ℝ, 1 ≤ M ∧ 0 ≤ ν ∧ 0 ≤ δ ∧
      ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ‖linEvol A t s‖ ≤ M * Real.exp (ν * |t - s| + δ * s)) := by rfl
@[simp, grind =] theorem hasTwoSidedNonuniformBoundedGrowth_iff {n : ℕ} {A : ℝ → Op n} :
    HasTwoSidedNonuniformBoundedGrowth A ↔ ∃ M ν δ : ℝ, 1 ≤ M ∧ 0 ≤ ν ∧ 0 ≤ δ ∧
      ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ‖linEvol A t s‖ ≤ M * Real.exp (ν * |t - s| + δ * s) := by
  exact Iff.rfl

theorem HasTwoSidedNonuniformBoundedGrowth.hasHalfNonuniformBoundedGrowth {n : ℕ} {A : ℝ → Op n}
    (h : HasTwoSidedNonuniformBoundedGrowth A) : HasHalfNonuniformBoundedGrowth A := by
  obtain ⟨M, ν, δ, hM, hν, hδ, hbnd⟩ := h
  refine ⟨M, ν, δ, hM, hν, hδ, fun t s hs hst ↦ ?_⟩
  simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using hbnd t s (hs.trans hst) hs

end LinearPropagator

/-! ### 4. Conditions (G1)–(G3\*), Conjectures, Injectivities & Polynomial Families -/

section ConjecturesAndPolynomials

/-- Piecewise continuity on `[0, +∞)`: bounded on every `[0, T]` and continuous outside finitely
many points in `[0, T]`. -/
def IsPiecewiseContinuousOnIci {E : Type*} [NormedAddCommGroup E] (ω : ℝ → E) : Prop :=
  ∀ T : ℝ, 0 ≤ T →
    BddAbove ((fun t ↦ ‖ω t‖) '' Icc 0 T) ∧ ∃ S : Finset ℝ, ContinuousOn ω (Icc 0 T \ ↑S)
theorem isPiecewiseContinuousOnIci_def {E : Type*} [NormedAddCommGroup E] (ω : ℝ → E) :
    IsPiecewiseContinuousOnIci ω = (∀ T : ℝ, 0 ≤ T → BddAbove ((fun t ↦ ‖ω t‖) '' Icc 0 T) ∧
      ∃ S : Finset ℝ, ContinuousOn ω (Icc 0 T \ ↑S)) := by rfl
@[simp, grind =] theorem isPiecewiseContinuousOnIci_iff {E : Type*} [NormedAddCommGroup E]
    {ω : ℝ → E} : IsPiecewiseContinuousOnIci ω ↔ ∀ T : ℝ, 0 ≤ T →
      BddAbove ((fun t ↦ ‖ω t‖) '' Icc 0 T) ∧ ∃ S : Finset ℝ, ContinuousOn ω (Icc 0 T \ ↑S) := by
  exact Iff.rfl

/-- Bounded piecewise continuity on `[0, +∞)`. -/
def IsBoundedPiecewiseContinuous {E : Type*} [NormedAddCommGroup E] (ω : ℝ → E) : Prop :=
  IsPiecewiseContinuousOnIci ω ∧ ∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → ‖ω t‖ ≤ B
theorem isBoundedPiecewiseContinuous_def {E : Type*} [NormedAddCommGroup E] (ω : ℝ → E) :
    IsBoundedPiecewiseContinuous ω =
      (IsPiecewiseContinuousOnIci ω ∧ ∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → ‖ω t‖ ≤ B) := by rfl
@[simp, grind =] theorem isBoundedPiecewiseContinuous_iff {E : Type*} [NormedAddCommGroup E]
    {ω : ℝ → E} : IsBoundedPiecewiseContinuous ω ↔
      IsPiecewiseContinuousOnIci ω ∧ ∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → ‖ω t‖ ≤ B := by exact Iff.rfl

theorem IsBoundedPiecewiseContinuous.isPiecewiseContinuousOnIci {E : Type*} [NormedAddCommGroup E]
    {ω : ℝ → E} (h : IsBoundedPiecewiseContinuous ω) : IsPiecewiseContinuousOnIci ω := h.1

/-- Composing a map `F : ℝ × E₁ → E₂` continuous on `[0, +∞) × E₁` (with `ProperSpace E₁`) along a
piecewise continuous curve `ω : ℝ → E₁` produces a locally integrable function on `[0, +∞)`. -/
theorem locallyIntegrableOn_comp_piecewiseContinuous
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [ProperSpace E₁] [NormedAddCommGroup E₂]
    {F : ℝ × E₁ → E₂} (hF : ContinuousOn F (Ici 0 ×ˢ univ))
    {ω : ℝ → E₁} (hω : IsPiecewiseContinuousOnIci ω) :
    LocallyIntegrableOn (fun t ↦ F (t, ω t)) (Ici 0) volume := by
  intro x hx
  obtain ⟨⟨R₀, hR₀⟩, S, hcont_ω⟩ := hω (x + 1) (by linarith [mem_Ici.mp hx])
  let R := max R₀ 0
  have hK : IsCompact (Icc 0 (x + 1) ×ˢ Metric.closedBall (0 : E₁) R) :=
    isCompact_Icc.prod (isCompact_closedBall 0 R)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hF.mono (prod_mono Icc_subset_Ici_self (subset_univ _)))
  let U : Set ℝ := Icc 0 (x + 1) \ (↑S : Set ℝ)
  have hg_cont : ContinuousOn (fun t ↦ F (t, ω t)) U :=
    hF.comp (continuousOn_id.prodMk hcont_ω) fun t ht ↦ ⟨ht.1.1, trivial⟩
  have hnull : volume (Icc 0 (x + 1) ∩ (↑S : Set ℝ)) = 0 :=
    measure_mono_null inter_subset_right (S.countable_toSet.measure_zero volume)
  have hmeas_union : AEStronglyMeasurable (fun t ↦ F (t, ω t))
      (volume.restrict (U ∪ (Icc 0 (x + 1) ∩ (↑S : Set ℝ)))) :=
    aestronglyMeasurable_union_iff.mpr
      ⟨hg_cont.aestronglyMeasurable (measurableSet_Icc.diff S.measurableSet),
        (Measure.restrict_eq_zero.mpr hnull).symm ▸ aestronglyMeasurable_zero_measure _⟩
  rw [Set.sdiff_union_inter] at hmeas_union
  refine ⟨Icc 0 (x + 1), mem_nhdsWithin_Ici_Icc,
    (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := max M 0)).mono' hmeas_union ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hω_ball : ω t ∈ Metric.closedBall (0 : E₁) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR₀ (mem_image_of_mem _ ht)).trans (le_max_left R₀ 0)
  exact (hM (t, ω t) ⟨ht, hω_ball⟩).trans (le_max_left M 0)

/-- **Condition (G1)** (`\label{MY}`): joint continuity on `[0, +∞) × ℝⁿ`, spatial `C¹` regularity
with jointly continuous spatial Fréchet derivative, and forward solution existence on `[t₀, +∞)`. -/
def SatisfiesG1 {n : ℕ} (f : ℝ → Euc n → Euc n) : Prop :=
  ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ) ∧ (∀ t ∈ Ici 0, ContDiff ℝ 1 (f t)) ∧
    ContinuousOn (fun p : ℝ × Euc n ↦ fderiv ℝ (f p.1) p.2) (Ici 0 ×ˢ univ) ∧
    (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀, ∃ x, IsForwardSol f t₀ x₀ x)

theorem satisfiesG1_def {n : ℕ} (f : ℝ → Euc n → Euc n) : SatisfiesG1 f =
    (ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ) ∧ (∀ t ∈ Ici 0, ContDiff ℝ 1 (f t)) ∧
      ContinuousOn (fun p : ℝ × Euc n ↦ fderiv ℝ (f p.1) p.2) (Ici 0 ×ˢ univ) ∧
      (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀, ∃ x, IsForwardSol f t₀ x₀ x)) := by rfl

@[simp, grind =] theorem satisfiesG1_iff {n : ℕ} {f : ℝ → Euc n → Euc n} : SatisfiesG1 f ↔
    ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ) ∧ (∀ t ∈ Ici 0, ContDiff ℝ 1 (f t)) ∧
      ContinuousOn (fun p : ℝ × Euc n ↦ fderiv ℝ (f p.1) p.2) (Ici 0 ×ˢ univ) ∧
      (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀, ∃ x, IsForwardSol f t₀ x₀ x) := by exact Iff.rfl

/-- Under `SatisfiesG1 f`, forward solutions on `[t₀, +∞)` exist and are unique by Grönwall's
inequality on compact time-state cylinders. -/
theorem SatisfiesG1.hasUniqueGlobalForwardSolutions {n : ℕ} {f : ℝ → Euc n → Euc n}
    (hf : SatisfiesG1 f) : HasUniqueGlobalForwardSolutions f := by
  intro t₀ ht₀ x₀
  obtain ⟨x, hx⟩ := hf.2.2.2 t₀ ht₀ x₀
  refine ⟨x, hx, fun y hy b hb ↦ ?_⟩
  have hx_c : ContinuousOn x (Icc t₀ b) := hx.continuousOn.mono Icc_subset_Ici_self
  have hy_c : ContinuousOn y (Icc t₀ b) := hy.continuousOn.mono Icc_subset_Ici_self
  obtain ⟨Rx, hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_c
  obtain ⟨Ry, hRy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_c
  let R := max (max Rx Ry) 0
  let B_set := Metric.closedBall (0 : Euc n) R
  have hK : IsCompact (Icc t₀ b ×ˢ B_set) := isCompact_Icc.prod (isCompact_closedBall 0 R)
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn
    (hf.2.2.1.mono (prod_mono (fun _ ht ↦ ht₀.trans ht.1) (subset_univ _)))
  let Klip : ℝ≥0 := Real.toNNReal (max L 0)
  have hlip : ∀ t ∈ Ico t₀ b, LipschitzOnWith Klip (f t) B_set := fun t ht ↦ by
    have hdiff : Differentiable ℝ (f t) := (hf.2.1 t (ht₀.trans ht.1)).differentiable one_ne_zero
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le (fun z _ ↦ hdiff.differentiableAt)
      (fun z hz ↦ ?_) (convex_closedBall 0 R)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right L 0)]
    exact (hL (t, z) ⟨⟨ht.1, ht.2.le⟩, hz⟩).trans (le_max_left L 0)
  have hx_mem : ∀ t ∈ Ico t₀ b, x t ∈ B_set := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hRx t ⟨ht.1, ht.2.le⟩).trans ((le_max_left Rx Ry).trans (le_max_left _ 0))
  have hy_mem : ∀ t ∈ Ico t₀ b, y t ∈ B_set := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hRy t ⟨ht.1, ht.2.le⟩).trans ((le_max_right Rx Ry).trans (le_max_left _ 0))
  have hdist := dist_le_of_trajectories_ODE_of_mem (δ := 0) hlip
    hy_c (fun t ht ↦ (hy.hasDerivWithinAt ht.1).mono (Ici_subset_Ici.mpr ht.1)) hy_mem
    hx_c (fun t ht ↦ (hx.hasDerivWithinAt ht.1).mono (Ici_subset_Ici.mpr ht.1)) hx_mem
    (by simp [hy.initial, hx.initial]) b ⟨hb, le_rfl⟩
  rw [zero_mul] at hdist; exact dist_le_zero.mp hdist

/-- Under `SatisfiesG1 f`, `t ↦ fderiv ℝ (f t) (ω t)` is locally integrable on `[0, +∞)` for every
piecewise continuous curve `ω`. -/
theorem SatisfiesG1.locallyIntegrableOn_fderiv_comp {n : ℕ} {f : ℝ → Euc n → Euc n}
    (hf : SatisfiesG1 f) {ω : ℝ → Euc n} (hω : IsPiecewiseContinuousOnIci ω) :
    LocallyIntegrableOn (fun t ↦ fderiv ℝ (f t) (ω t)) (Ici 0) volume :=
  locallyIntegrableOn_comp_piecewiseContinuous hf.2.2.1 hω

/-- **Condition (G2)** (`\label{MY}`): `f t 0 = 0` for all `t ≥ 0`. -/
def SatisfiesG2 {n : ℕ} (f : ℝ → Euc n → Euc n) : Prop := ∀ t : ℝ, 0 ≤ t → f t 0 = 0
theorem satisfiesG2_def {n : ℕ} (f : ℝ → Euc n → Euc n) :
    SatisfiesG2 f = (∀ t : ℝ, 0 ≤ t → f t 0 = 0) := by rfl
@[simp, grind =] theorem satisfiesG2_iff {n : ℕ} {f : ℝ → Euc n → Euc n} :
    SatisfiesG2 f ↔ ∀ t : ℝ, 0 ≤ t → f t 0 = 0 := by exact Iff.rfl
theorem satisfiesG2_iff_hasOriginEquilibrium {n : ℕ} {f : ℝ → Euc n → Euc n} :
    SatisfiesG2 f ↔ HasOriginEquilibrium f := by simp

/-- **Condition (G3)** (`\label{MY}`): for every piecewise continuous curve `ω` on `[0, +∞)`,
`Σ(Jf(t, ω(t))) ⊆ (-∞, 0)`. -/
def SatisfiesG3 {n : ℕ} (f : ℝ → Euc n → Euc n) : Prop :=
  ∀ ω : ℝ → Euc n, IsPiecewiseContinuousOnIci ω →
    nonuniformSpectrum (fun t ↦ fderiv ℝ (f t) (ω t)) ⊆ Iio 0
theorem satisfiesG3_def {n : ℕ} (f : ℝ → Euc n → Euc n) : SatisfiesG3 f =
    (∀ ω, IsPiecewiseContinuousOnIci ω →
      nonuniformSpectrum (fun t ↦ fderiv ℝ (f t) (ω t)) ⊆ Iio 0) := by rfl
@[simp, grind =] theorem satisfiesG3_iff {n : ℕ} {f : ℝ → Euc n → Euc n} : SatisfiesG3 f ↔
    ∀ ω, IsPiecewiseContinuousOnIci ω →
      nonuniformSpectrum (fun t ↦ fderiv ℝ (f t) (ω t)) ⊆ Iio 0 := by exact Iff.rfl

/-- **Condition (G3\*)**: for every bounded piecewise continuous curve `ω` on `[0, +∞)`,
`Σ(Jf(t, ω(t))) ⊆ (-∞, 0)`. -/
def SatisfiesG3Star {n : ℕ} (f : ℝ → Euc n → Euc n) : Prop :=
  ∀ ω : ℝ → Euc n, IsBoundedPiecewiseContinuous ω →
    nonuniformSpectrum (fun t ↦ fderiv ℝ (f t) (ω t)) ⊆ Iio 0
theorem satisfiesG3Star_def {n : ℕ} (f : ℝ → Euc n → Euc n) : SatisfiesG3Star f =
    (∀ ω, IsBoundedPiecewiseContinuous ω →
      nonuniformSpectrum (fun t ↦ fderiv ℝ (f t) (ω t)) ⊆ Iio 0) := by rfl
@[simp, grind =] theorem satisfiesG3Star_iff {n : ℕ} {f : ℝ → Euc n → Euc n} : SatisfiesG3Star f ↔
    ∀ ω, IsBoundedPiecewiseContinuous ω →
      nonuniformSpectrum (fun t ↦ fderiv ℝ (f t) (ω t)) ⊆ Iio 0 := by exact Iff.rfl

theorem SatisfiesG3.satisfiesG3Star {n : ℕ} {f : ℝ → Euc n → Euc n} (h : SatisfiesG3 f) :
    SatisfiesG3Star f := fun ω hω ↦ h ω hω.isPiecewiseContinuousOnIci

/-- **Partial injectivity** of a parametrized family `F : ℝ → X → Y` (`\label{injectivity}`(i)). -/
def IsPartiallyInjective {X Y : Type*} (F : ℝ → X → Y) : Prop :=
  ∀ τ : ℝ, 0 ≤ τ → ∃ t : ℝ, τ ≤ t ∧ ∀ x y : X, F t x = F t y → x = y
theorem isPartiallyInjective_def {X Y : Type*} (F : ℝ → X → Y) : IsPartiallyInjective F =
    (∀ τ : ℝ, 0 ≤ τ → ∃ t : ℝ, τ ≤ t ∧ ∀ x y, F t x = F t y → x = y) := by rfl
@[simp, grind =] theorem isPartiallyInjective_iff {X Y : Type*} {F : ℝ → X → Y} :
    IsPartiallyInjective F ↔ ∀ τ : ℝ, 0 ≤ τ → ∃ t : ℝ, τ ≤ t ∧ ∀ x y, F t x = F t y → x = y := by
  exact Iff.rfl

/-- **Pseudo partial injectivity** of `F : ℝ → X → Y` (`\label{injectivity}`(ii)). -/
def IsPseudoPartiallyInjective {X Y : Type*} (F : ℝ → X → Y) : Prop :=
  ∀ x y : X, ∀ τ : ℝ, 0 ≤ τ → ∃ t : ℝ, τ ≤ t ∧ (F t x = F t y → x = y)
theorem isPseudoPartiallyInjective_def {X Y : Type*} (F : ℝ → X → Y) :
    IsPseudoPartiallyInjective F =
      (∀ x y : X, ∀ τ : ℝ, 0 ≤ τ → ∃ t : ℝ, τ ≤ t ∧ (F t x = F t y → x = y)) := by rfl
@[simp, grind =] theorem isPseudoPartiallyInjective_iff {X Y : Type*} {F : ℝ → X → Y} :
    IsPseudoPartiallyInjective F ↔
      ∀ x y : X, ∀ τ : ℝ, 0 ≤ τ → ∃ t : ℝ, τ ≤ t ∧ (F t x = F t y → x = y) := by exact Iff.rfl

/-- **Eventual injectivity** of `F : ℝ → X → Y` (`\label{injectivity}`(iii)). -/
def IsEventuallyInjective {X Y : Type*} (F : ℝ → X → Y) : Prop :=
  ∃ τ : ℝ, 0 ≤ τ ∧ ∀ t : ℝ, τ ≤ t → ∀ x y : X, F t x = F t y → x = y
theorem isEventuallyInjective_def {X Y : Type*} (F : ℝ → X → Y) : IsEventuallyInjective F =
    (∃ τ : ℝ, 0 ≤ τ ∧ ∀ t : ℝ, τ ≤ t → ∀ x y, F t x = F t y → x = y) := by rfl
@[simp, grind =] theorem isEventuallyInjective_iff {X Y : Type*} {F : ℝ → X → Y} :
    IsEventuallyInjective F ↔
      ∃ τ : ℝ, 0 ≤ τ ∧ ∀ t : ℝ, τ ≤ t → ∀ x y, F t x = F t y → x = y := by exact Iff.rfl

/-- **Pseudo eventual injectivity** of `F : ℝ → X → Y` (`\label{injectivity}`(iv)). -/
def IsPseudoEventuallyInjective {X Y : Type*} (F : ℝ → X → Y) : Prop :=
  ∀ x y : X, ∃ τ : ℝ, 0 ≤ τ ∧ ∀ t : ℝ, τ ≤ t → (F t x = F t y → x = y)
theorem isPseudoEventuallyInjective_def {X Y : Type*} (F : ℝ → X → Y) :
    IsPseudoEventuallyInjective F =
      (∀ x y : X, ∃ τ : ℝ, 0 ≤ τ ∧ ∀ t : ℝ, τ ≤ t → (F t x = F t y → x = y)) := by rfl
@[simp, grind =] theorem isPseudoEventuallyInjective_iff {X Y : Type*} {F : ℝ → X → Y} :
    IsPseudoEventuallyInjective F ↔
      ∀ x y : X, ∃ τ : ℝ, 0 ≤ τ ∧ ∀ t : ℝ, τ ≤ t → (F t x = F t y → x = y) := by exact Iff.rfl

/-- System-level Nonuniform Nonautonomous Markus–Yamabe Conjecture predicate for a fixed vector
field `f` (open conjecture predicate). -/
def SatisfiesNNMYC {n : ℕ} (f : ℝ → Euc n → Euc n) : Prop :=
  SatisfiesG1 f → SatisfiesG2 f → SatisfiesG3 f → IsGNUAS f
theorem satisfiesNNMYC_def {n : ℕ} (f : ℝ → Euc n → Euc n) :
    SatisfiesNNMYC f = (SatisfiesG1 f → SatisfiesG2 f → SatisfiesG3 f → IsGNUAS f) := by rfl
@[simp, grind =] theorem satisfiesNNMYC_iff {n : ℕ} {f : ℝ → Euc n → Euc n} :
    SatisfiesNNMYC f ↔ (SatisfiesG1 f → SatisfiesG2 f → SatisfiesG3 f → IsGNUAS f) := by
  exact Iff.rfl

/-- System-level Bounded Nonuniform Nonautonomous Markus–Yamabe predicate for a fixed vector field
`f` (the universal statement `BoundedNNMYConjectureFor n` is refuted for every `n > 0` in
`DimensionRunawayCounterexample.lean`). -/
def SatisfiesBNNMYC {n : ℕ} (f : ℝ → Euc n → Euc n) : Prop :=
  SatisfiesG1 f → SatisfiesG2 f → SatisfiesG3Star f → IsGNUAS f
theorem satisfiesBNNMYC_def {n : ℕ} (f : ℝ → Euc n → Euc n) :
    SatisfiesBNNMYC f = (SatisfiesG1 f → SatisfiesG2 f → SatisfiesG3Star f → IsGNUAS f) := by rfl
@[simp, grind =] theorem satisfiesBNNMYC_iff {n : ℕ} {f : ℝ → Euc n → Euc n} :
    SatisfiesBNNMYC f ↔ (SatisfiesG1 f → SatisfiesG2 f → SatisfiesG3Star f → IsGNUAS f) := by
  exact Iff.rfl

/-- **Nonuniform Nonautonomous Markus–Yamabe Conjecture (NNMYC)** in dimension `n` (open
conjecture introduced by Castañeda, Huerta, and Robledo). -/
def NNMYConjectureFor (n : ℕ) : Prop := ∀ f : ℝ → Euc n → Euc n, SatisfiesNNMYC f
theorem nnmyConjectureFor_def (n : ℕ) :
    NNMYConjectureFor n = (∀ f : ℝ → Euc n → Euc n, SatisfiesNNMYC f) := by rfl
@[simp, grind =] theorem nnmyConjectureFor_iff {n : ℕ} : NNMYConjectureFor n ↔
    ∀ f : ℝ → Euc n → Euc n, SatisfiesG1 f → SatisfiesG2 f → SatisfiesG3 f → IsGNUAS f := by
  simp [NNMYConjectureFor]

/-- **Bounded Nonuniform Nonautonomous Markus–Yamabe Conjecture (B-NNMYC)** in dimension `n`
(refuted for every `n > 0` by `not_boundedNNMYConjectureFor_of_pos`). -/
def BoundedNNMYConjectureFor (n : ℕ) : Prop := ∀ f : ℝ → Euc n → Euc n, SatisfiesBNNMYC f
theorem boundedNNMYConjectureFor_def (n : ℕ) :
    BoundedNNMYConjectureFor n = (∀ f : ℝ → Euc n → Euc n, SatisfiesBNNMYC f) := by rfl
@[simp, grind =] theorem boundedNNMYConjectureFor_iff {n : ℕ} : BoundedNNMYConjectureFor n ↔
    ∀ f : ℝ → Euc n → Euc n, SatisfiesG1 f → SatisfiesG2 f → SatisfiesG3Star f → IsGNUAS f := by
  simp [BoundedNNMYConjectureFor]

/-- **Nonautonomous Weak Markus–Yamabe Conjecture (NWMYC)** in dimension `n`
(`main.tex:815–818`; refuted for every `n > 0` by `not_nonautonomousWeakMYConjectureFor_of_pos`):
every `f` satisfying `(G1)` and `(G3*)` is partially injective. -/
def NonautonomousWeakMYConjectureFor (n : ℕ) : Prop :=
  ∀ f : ℝ → Euc n → Euc n, SatisfiesG1 f → SatisfiesG3Star f → IsPartiallyInjective f
theorem nonautonomousWeakMYConjectureFor_def (n : ℕ) : NonautonomousWeakMYConjectureFor n =
    (∀ f : ℝ → Euc n → Euc n, SatisfiesG1 f → SatisfiesG3Star f → IsPartiallyInjective f) :=
  by rfl
@[simp, grind =] theorem nonautonomousWeakMYConjectureFor_iff {n : ℕ} :
    NonautonomousWeakMYConjectureFor n ↔ ∀ f : ℝ → Euc n → Euc n,
      SatisfiesG1 f → SatisfiesG3Star f → IsPartiallyInjective f := by exact Iff.rfl

/-- Evaluation of a parametrized complex polynomial map `P : ℝ → Fin n → MvPolynomial (Fin n) ℂ` on
`EuclideanSpace ℂ (Fin n)`. -/
noncomputable def evalPolyFamily {n : ℕ} (P : ℝ → Fin n → MvPolynomial (Fin n) ℂ) (t : ℝ)
    (z : CEuc n) : CEuc n := WithLp.toLp 2 fun i ↦ MvPolynomial.eval (fun j ↦ z j) (P t i)

theorem evalPolyFamily_def {n : ℕ} (P : ℝ → Fin n → MvPolynomial (Fin n) ℂ) (t : ℝ) (z : CEuc n) :
    evalPolyFamily P t z = WithLp.toLp 2 fun i ↦ MvPolynomial.eval (fun j ↦ z j) (P t i) := by rfl

@[simp, grind =] theorem evalPolyFamily_apply {n : ℕ} (P : ℝ → Fin n → MvPolynomial (Fin n) ℂ)
    (t : ℝ) (z : CEuc n) (i : Fin n) :
    evalPolyFamily P t z i = MvPolynomial.eval (fun j ↦ z j) (P t i) := by rfl

/-- Shifted linear-plus-cubic polynomial family `M_i(t, X) = λ X_i + H_i(t, X)` (`\label{M_t}`). -/
noncomputable def shiftedLinearCubicPoly {n : ℕ} (lam : ℝ)
    (H : ℝ → Fin n → MvPolynomial (Fin n) ℂ) (t : ℝ) (i : Fin n) : MvPolynomial (Fin n) ℂ :=
  MvPolynomial.C (lam : ℂ) * MvPolynomial.X i + H t i

theorem shiftedLinearCubicPoly_def {n : ℕ} (lam : ℝ) (H : ℝ → Fin n → MvPolynomial (Fin n) ℂ)
    (t : ℝ) (i : Fin n) :
    shiftedLinearCubicPoly lam H t i = MvPolynomial.C (lam : ℂ) * MvPolynomial.X i + H t i := by rfl

@[simp, grind =] theorem shiftedLinearCubicPoly_apply {n : ℕ} (lam : ℝ)
    (H : ℝ → Fin n → MvPolynomial (Fin n) ℂ) (t : ℝ) (i : Fin n) :
    shiftedLinearCubicPoly lam H t i = MvPolynomial.C (lam : ℂ) * MvPolynomial.X i + H t i := by rfl

@[simp] theorem evalPolyFamily_shiftedLinearCubicPoly {n : ℕ} (lam : ℝ)
    (H : ℝ → Fin n → MvPolynomial (Fin n) ℂ) (t : ℝ) (z : CEuc n) :
    evalPolyFamily (shiftedLinearCubicPoly lam H) t z = (lam : ℂ) • z + evalPolyFamily H t z := by
  ext i; simp

/-- Polynomial-family property **(i)** (`\label{M_t}`): continuity of `t ↦ M(t, z)` on `[0, +∞)`. -/
def SatisfiesPolyPropI {n : ℕ} (lam : ℝ) (H : ℝ → Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ z : CEuc n, ContinuousOn (fun t ↦ evalPolyFamily (shiftedLinearCubicPoly lam H) t z) (Ici 0)
theorem satisfiesPolyPropI_def {n : ℕ} (lam : ℝ) (H : ℝ → Fin n → MvPolynomial (Fin n) ℂ) :
    SatisfiesPolyPropI lam H = (∀ z,
      ContinuousOn (fun t ↦ evalPolyFamily (shiftedLinearCubicPoly lam H) t z) (Ici 0)) := by rfl
@[simp, grind =] theorem satisfiesPolyPropI_iff {n : ℕ} {lam : ℝ}
    {H : ℝ → Fin n → MvPolynomial (Fin n) ℂ} : SatisfiesPolyPropI lam H ↔ ∀ z,
      ContinuousOn (fun t ↦ evalPolyFamily (shiftedLinearCubicPoly lam H) t z) (Ici 0) := by
  exact Iff.rfl

/-- Polynomial-family property **(ii)** (`\label{M_t}`): for every `t ≥ 0`, `JH_t(z)` is nilpotent
and each coordinate `H_i(t, ·)` is either `0` or homogeneous of degree `3`. -/
def SatisfiesPolyPropII {n : ℕ} (H : ℝ → Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → (∀ z : Fin n → ℂ, IsNilpotent (TauCeti.jacobiMatrixAt (H t) z)) ∧
    (∀ i : Fin n, H t i = 0 ∨ (H t i).IsHomogeneous 3)
theorem satisfiesPolyPropII_def {n : ℕ} (H : ℝ → Fin n → MvPolynomial (Fin n) ℂ) :
    SatisfiesPolyPropII H = (∀ t : ℝ, 0 ≤ t →
      (∀ z, IsNilpotent (TauCeti.jacobiMatrixAt (H t) z)) ∧
      (∀ i, H t i = 0 ∨ (H t i).IsHomogeneous 3)) := by rfl
@[simp, grind =] theorem satisfiesPolyPropII_iff {n : ℕ} {H : ℝ → Fin n → MvPolynomial (Fin n) ℂ} :
    SatisfiesPolyPropII H ↔ ∀ t : ℝ, 0 ≤ t →
      (∀ z, IsNilpotent (TauCeti.jacobiMatrixAt (H t) z)) ∧
      (∀ i, H t i = 0 ∨ (H t i).IsHomogeneous 3) := by exact Iff.rfl

/-- Polynomial-family property **(iii)** (`\label{est-cubica}`): cubic norm bound
`‖H(t, z)‖ ≤ C a(t) ‖z‖³` on `[0, +∞)` with `C > 0` and continuous bounded `a`. -/
def SatisfiesPolyPropIII {n : ℕ} (H : ℝ → Fin n → MvPolynomial (Fin n) ℂ) (C : ℝ)
    (a : ℝ → ℝ) : Prop :=
  0 < C ∧ ContinuousOn a (Ici 0) ∧ (∃ A_max : ℝ, ∀ t : ℝ, 0 ≤ t → a t ≤ A_max) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ z, ‖evalPolyFamily H t z‖ ≤ C * a t * ‖z‖ ^ 3)
theorem satisfiesPolyPropIII_def {n : ℕ} (H : ℝ → Fin n → MvPolynomial (Fin n) ℂ) (C : ℝ)
    (a : ℝ → ℝ) : SatisfiesPolyPropIII H C a = (0 < C ∧ ContinuousOn a (Ici 0) ∧
      (∃ A_max : ℝ, ∀ t : ℝ, 0 ≤ t → a t ≤ A_max) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ z, ‖evalPolyFamily H t z‖ ≤ C * a t * ‖z‖ ^ 3)) := by rfl
@[simp, grind =] theorem satisfiesPolyPropIII_iff {n : ℕ} {H : ℝ → Fin n → MvPolynomial (Fin n) ℂ}
    {C : ℝ} {a : ℝ → ℝ} : SatisfiesPolyPropIII H C a ↔ 0 < C ∧ ContinuousOn a (Ici 0) ∧
      (∃ A_max : ℝ, ∀ t : ℝ, 0 ≤ t → a t ≤ A_max) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ z, ‖evalPolyFamily H t z‖ ≤ C * a t * ‖z‖ ^ 3) := by exact Iff.rfl

/-- Polynomial-family property **(iv)** (`\label{robustez}`, `main.tex:1120–1125`): asymptotic
Jacobian decay with strictly positive rate `ε > 0` along every bounded piecewise continuous curve
`ω : ℝ → ℂⁿ`. -/
def SatisfiesPolyPropIV {n : ℕ} (lam : ℝ) (H : ℝ → Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ ω : ℝ → CEuc n, IsBoundedPiecewiseContinuous ω →
    ∃ T_ω δ : ℝ, δ < -lam ∧ ∀ t : ℝ, 0 ≤ t → T_ω ≤ t →
      ‖fderiv ℂ (evalPolyFamily H t) (ω t)‖ ≤ δ * Real.exp (-ε * t)
theorem satisfiesPolyPropIV_def {n : ℕ} (lam : ℝ) (H : ℝ → Fin n → MvPolynomial (Fin n) ℂ) :
    SatisfiesPolyPropIV lam H = (∃ ε : ℝ, 0 < ε ∧ ∀ ω, IsBoundedPiecewiseContinuous ω →
      ∃ T_ω δ : ℝ, δ < -lam ∧ ∀ t : ℝ, 0 ≤ t → T_ω ≤ t →
        ‖fderiv ℂ (evalPolyFamily H t) (ω t)‖ ≤ δ * Real.exp (-ε * t)) := by rfl
@[simp, grind =] theorem satisfiesPolyPropIV_iff {n : ℕ} {lam : ℝ}
    {H : ℝ → Fin n → MvPolynomial (Fin n) ℂ} : SatisfiesPolyPropIV lam H ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ ω, IsBoundedPiecewiseContinuous ω →
        ∃ T_ω δ : ℝ, δ < -lam ∧ ∀ t : ℝ, 0 ≤ t → T_ω ≤ t →
          ‖fderiv ℂ (evalPolyFamily H t) (ω t)‖ ≤ δ * Real.exp (-ε * t) := by exact Iff.rfl

end ConjecturesAndPolynomials

end Papers.arxiv_2108_06416
