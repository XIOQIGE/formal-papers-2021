module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
William T. Redman, "On Koopman Mode Decomposition and Tensor Component Analysis", arXiv:2101.00555
(2021), https://arxiv.org/abs/2101.00555, DOI 10.1063/5.0046325. Original paper copyright (c)
2021 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Dynamics.Semigroup.Koopman

import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Koopman Operator and Point-Spectrum Koopman Mode Decomposition

Lean 4 formalization of Section II ("Koopman Mode Decomposition") of William T. Redman,
*On Koopman Mode Decomposition and Tensor Component Analysis* (`arXiv:2101.00555`,
`CHAOS_revision_1.tex`, lines 86–122).

## Main declarations

- **Koopman operators and semiflows**: `koopmanOp`, `koopmanLM`, `koopmanPow`, `koopmanLM_pow`,
  `IsSemiflow`, `isSemiflow_iff_comp`, `koopmanFlow`, `koopmanFlow_apply`, `koopmanFlow_zero`,
  `koopmanFlow_add`, `koopmanFlowLM`, `koopmanFlowLM_apply`, `koopmanFlowLM_zero`,
  `koopmanFlowLM_add`.
- **$L^2(\mu)$ Koopman operator**: `koopmanL2`, `coeFn_koopmanL2`, `koopmanL2_norm`,
  `koopmanL2_inner`, `koopmanL2_pow`, `coeFn_koopmanL2_pow`,
  `isKoopmanEigenfunction_of_koopmanL2`, `koopmanFlowL2_zero`, `koopmanFlowL2_add`.
- **Point-spectrum KMD**: `eigenfunction_iterate`, `isKoopmanEigenfunction_iterate`,
  `hasSum_kmd_iterate`, `kmd_time`, `koopmanLM_pow_kmd`, `kmd_step`, `koopmanLM_kmd`,
  `hasSum_kmd_ae_iterate`, `kmd_ae_time`, `kmd_ae_step`, `kmd_ae_finite`,
  `hasSum_kmd_l2_iterate`, `kmd_l2_time`, `hasSum_kmd_cont`, `kmd_cont`, `koopmanFlow_kmd`,
  `kmd_cont_of_isKoopmanGenEigenfunction`.
- **Finite-$R$ KMD approximation**: `kmdFiniteApprox`, `kmdFiniteApprox_def`,
  `kmdFiniteApprox_zero`, `kmdFiniteApprox_succ`, `kmdFiniteApprox_k_zero`,
  `kmd_finite_exact`, `koopmanLM_pow_kmd_finite_exact`, `hasSum_kmd_tail`,
  `kmd_sub_finiteApprox_eq_tsum`, `kmd_eq_finiteApprox_add_tsum`, `tendsto_kmdFiniteApprox`,
  `norm_kmd_sub_finiteApprox_le`, `norm_kmd_sub_finiteApprox_le_rpow`.
- **Concrete non-vacuity witnesses**: `lin2DMap`, `lin2DFlow`, `lin2DEigval`, `lin2DEigfun`,
  `lin2DMode`, `isSemiflow_lin2DFlow`, `linearIndependent_lin2DMode`, `hasSum_lin2D`,
  `kmd_lin2D_discrete`, `kmd_lin2D_nonstationary`, `kmd_lin2D_cont`, `swapFin2`,
  `measurePreserving_swapFin2`, `kmd_ae_swapFin2_witness`, `kmd_l2_swapFin2_witness`.

## Source correspondence

Corresponds to `CHAOS_revision_1.tex` Section II (lines 86–122):
- Eq. (1) (lines 88–93): `koopmanOp`, `koopmanLM`, `koopmanPow`, `IsSemiflow`,
  `koopmanFlow`, `koopmanFlow_apply`, `koopmanFlow_add`, `koopmanL2`.
- Eq. (2) (lines 95–101): `kmd_step`, `koopmanLM_kmd`, `kmd_ae_step`.
- Eq. (3) (lines 102–106, 114): `hasSum_kmd_iterate`, `kmd_time`,
  `koopmanLM_pow_kmd`, `hasSum_kmd_ae_iterate`, `kmd_ae_time`, `kmd_l2_time`,
  `norm_kmd_sub_finiteApprox_le_rpow`.
- Eq. (4) (lines 107–113): `hasSum_kmd_cont`, `kmd_cont`, `koopmanFlow_kmd`,
  `kmd_cont_of_isKoopmanGenEigenfunction`.
- Eq. (5) (lines 116–121): `kmdFiniteApprox`, `kmd_finite_exact`,
  `koopmanLM_pow_kmd_finite_exact`, `hasSum_kmd_tail`, `kmd_sub_finiteApprox_eq_tsum`,
  `kmd_eq_finiteApprox_add_tsum`, `tendsto_kmdFiniteApprox`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_00555

open scoped InnerProductSpace

/-! ### 1. Koopman composition operator, discrete iteration, semiflows, and L² isometry -/

section DiscreteKoopman

variable {P E : Type*}

/-- Discrete-time Koopman composition operator `(U f)(p) = f (T p)` acting on observables
`f : P → E` along a dynamical map `T : P → P`. -/
def koopmanOp (T : P → P) (f : P → E) : P → E :=
  Dynamics.Semigroup.discreteKoopmanOp T f

/-- Definitional unfolding of `Dynamics.Koopman.koopmanOp`. -/
lemma koopmanOp_def (T : P → P) (f : P → E) : koopmanOp T f = fun p ↦ f (T p) := rfl

/-- Pointwise evaluation of `Dynamics.Koopman.koopmanOp`. -/
@[simp, grind =]
lemma koopmanOp_apply (T : P → P) (f : P → E) (p : P) : koopmanOp T f p = f (T p) := rfl

/-- Iteration of the discrete-time Koopman composition operator matches iteration of `T`. -/
theorem koopmanOp_iterate (T : P → P) (k : ℕ) (f : P → E) :
    (koopmanOp T)^[k] f = koopmanOp (T^[k]) f :=
  Dynamics.Semigroup.discreteKoopmanOp_iterate T k f

variable (𝕜 : Type*) [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]

/-- Discrete-time Koopman composition operator bundled as a `𝕜`-linear endomorphism on
observables `P → E`. -/
def koopmanLM (T : P → P) : (P → E) →ₗ[𝕜] (P → E) :=
  Dynamics.Semigroup.discreteKoopmanLinearMap 𝕜 T

/-- Definitional unfolding of `Dynamics.Koopman.koopmanLM`. -/
lemma koopmanLM_def (T : P → P) (f : P → E) : koopmanLM 𝕜 T f = koopmanOp T f := rfl

/-- Pointwise evaluation of `Dynamics.Koopman.koopmanLM`. -/
@[simp, grind =]
lemma koopmanLM_apply (T : P → P) (f : P → E) (p : P) : koopmanLM 𝕜 T f p = f (T p) := rfl

/-- The `k`-th power of `koopmanLM 𝕜 T` equals `koopmanLM 𝕜 (T^[k])`. -/
theorem koopmanLM_pow (T : P → P) (k : ℕ) :
    koopmanLM 𝕜 (E := E) T ^ k = koopmanLM 𝕜 (T^[k]) := by
  induction k with
  | zero => ext f p; simp
  | succ k ih => rw [pow_succ', Module.End.mul_eq_comp, ih]; ext f p; simp

/-- Discrete-time Koopman iteration law: `(koopmanLM 𝕜 T ^ k) f p = f (T^[k] p)`. -/
@[simp, grind =]
theorem koopmanPow (T : P → P) (k : ℕ) (f : P → E) (p : P) :
    (koopmanLM 𝕜 T ^ k) f p = f (T^[k] p) := by
  rw [koopmanLM_pow, koopmanLM_apply]

end DiscreteKoopman

section ContinuousKoopman

export Dynamics.Semigroup (IsSemiflow)

/-- Pointfree characterization of `IsSemiflow Φ`: `Φ 0 = id` and
`Φ (s + t) = Φ s ∘ Φ t` for all `s, t ≥ 0`. -/
theorem isSemiflow_iff_comp {P : Type*} {Φ : ℝ → P → P} :
    IsSemiflow Φ ↔
      Φ 0 = id ∧ ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → Φ (s + t) = Φ s ∘ Φ t := by
  rw [Dynamics.Semigroup.isSemiflow_iff]
  constructor
  · rintro ⟨h0, hadd⟩
    exact ⟨funext h0, fun s t hs ht ↦ funext (hadd hs ht)⟩
  · rintro ⟨h0, hadd⟩
    exact ⟨fun p ↦ congrFun h0 p, fun s t hs ht p ↦ congrFun (hadd hs ht) p⟩

variable {P E : Type*}

/-- Continuous-time Koopman composition operator `(U^t f)(p) = f (Φ t p)`. -/
def koopmanFlow (Φ : ℝ → P → P) (t : ℝ) (f : P → E) : P → E :=
  Dynamics.Semigroup.koopmanOp Φ t f

/-- Definitional unfolding of `Dynamics.Koopman.koopmanFlow`. -/
lemma koopmanFlow_def (Φ : ℝ → P → P) (t : ℝ) (f : P → E) :
    koopmanFlow Φ t f = fun p ↦ f (Φ t p) := rfl

/-- Pointwise evaluation of `Dynamics.Koopman.koopmanFlow`. -/
@[simp, grind =]
lemma koopmanFlow_apply (Φ : ℝ → P → P) (t : ℝ) (f : P → E) (p : P) :
    koopmanFlow Φ t f p = f (Φ t p) := rfl

/-- For a semiflow `Φ`, the time-`0` Koopman operator acts as the identity. -/
theorem koopmanFlow_zero {Φ : ℝ → P → P} (hΦ : IsSemiflow Φ) (f : P → E) :
    koopmanFlow Φ 0 f = f :=
  hΦ.koopmanOp_zero f

/-- Semiflow composition law for the continuous-time Koopman operator: for `s, t ≥ 0`,
`koopmanFlow Φ (s + t) f = koopmanFlow Φ t (koopmanFlow Φ s f)`. -/
theorem koopmanFlow_add {Φ : ℝ → P → P} (hΦ : IsSemiflow Φ) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (f : P → E) :
    koopmanFlow Φ (s + t) f = koopmanFlow Φ t (koopmanFlow Φ s f) :=
  hΦ.koopmanOp_add hs ht f

variable (𝕜 : Type*) [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]

/-- Continuous-time Koopman operator at time `t` bundled as a `𝕜`-linear endomorphism on
`P → E`. -/
def koopmanFlowLM (Φ : ℝ → P → P) (t : ℝ) : (P → E) →ₗ[𝕜] (P → E) :=
  Dynamics.Semigroup.koopmanLinearMap 𝕜 Φ t

/-- Definitional unfolding of `Dynamics.Koopman.koopmanFlowLM`. -/
lemma koopmanFlowLM_def (Φ : ℝ → P → P) (t : ℝ) (f : P → E) :
    koopmanFlowLM 𝕜 Φ t f = koopmanFlow Φ t f := rfl

/-- Pointwise evaluation of `Dynamics.Koopman.koopmanFlowLM`. -/
@[simp, grind =]
lemma koopmanFlowLM_apply (Φ : ℝ → P → P) (t : ℝ) (f : P → E) (p : P) :
    koopmanFlowLM 𝕜 Φ t f p = f (Φ t p) := rfl

/-- For a semiflow `Φ`, `koopmanFlowLM 𝕜 Φ 0` is the identity linear map. -/
theorem koopmanFlowLM_zero {Φ : ℝ → P → P} (hΦ : IsSemiflow Φ) :
    koopmanFlowLM 𝕜 (E := E) Φ 0 = LinearMap.id :=
  hΦ.koopmanLinearMap_zero 𝕜

/-- Semigroup composition law for `koopmanFlowLM`: for `s, t ≥ 0`,
`koopmanFlowLM 𝕜 Φ (s + t) = (koopmanFlowLM 𝕜 Φ t).comp (koopmanFlowLM 𝕜 Φ s)`. -/
theorem koopmanFlowLM_add {Φ : ℝ → P → P} (hΦ : IsSemiflow Φ) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) :
    koopmanFlowLM 𝕜 (E := E) Φ (s + t) =
      (koopmanFlowLM 𝕜 Φ t).comp (koopmanFlowLM 𝕜 Φ s) :=
  hΦ.koopmanLinearMap_add 𝕜 hs ht

end ContinuousKoopman

section L2Koopman

open MeasureTheory

variable {P E : Type*} [MeasurableSpace P] {μ : Measure P}
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The `L²(μ; E)` Koopman linear isometry induced by a measure-preserving map `T : P → P` via
`MeasureTheory.Lp.compMeasurePreservingₗᵢ`. -/
noncomputable def koopmanL2 (T : P → P) (hT : MeasurePreserving T μ μ) :
    Lp E 2 μ →ₗᵢ[ℂ] Lp E 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ T hT

/-- Definitional unfolding of `Dynamics.Koopman.koopmanL2`. -/
lemma koopmanL2_def (T : P → P) (hT : MeasurePreserving T μ μ) :
    koopmanL2 (E := E) T hT = Lp.compMeasurePreservingₗᵢ ℂ T hT :=
  rfl

/-- Almost-everywhere evaluation of `koopmanL2 T hT f` as composition `f ∘ T`. -/
theorem coeFn_koopmanL2 (T : P → P) (hT : MeasurePreserving T μ μ) (f : Lp E 2 μ) :
    (koopmanL2 T hT f : P → E) =ᵐ[μ] f ∘ T := by
  rw [koopmanL2, Lp.compMeasurePreservingₗᵢ_apply]
  exact Lp.coeFn_compMeasurePreserving f hT

/-- `koopmanL2 T hT` preserves the `L²(μ; E)` norm. -/
theorem koopmanL2_norm (T : P → P) (hT : MeasurePreserving T μ μ) (f : Lp E 2 μ) :
    ‖koopmanL2 T hT f‖ = ‖f‖ :=
  (koopmanL2 T hT).norm_map f

/-- Powers of the linear map underlying `koopmanL2 T hT` match `koopmanL2` of the iterates
`T^[k]`. -/
theorem koopmanL2_pow (T : P → P) (hT : MeasurePreserving T μ μ) (k : ℕ) (f : Lp E 2 μ) :
    ((koopmanL2 T hT).toLinearMap ^ k) f = koopmanL2 (T^[k]) (hT.iterate k) f := by
  induction k with
  | zero =>
    apply Lp.ext
    refine (by simp : ((koopmanL2 T hT).toLinearMap ^ 0) f = f).symm ▸ ?_
    exact (coeFn_koopmanL2 (T^[0]) (hT.iterate 0) f).symm
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    apply Lp.ext
    have h1 : (((koopmanL2 T hT) (koopmanL2 (T^[k]) (hT.iterate k) f) : Lp E 2 μ) : P → E) =ᵐ[μ]
        (koopmanL2 (T^[k]) (hT.iterate k) f : P → E) ∘ T :=
      coeFn_koopmanL2 T hT _
    have h2 : ((koopmanL2 (T^[k]) (hT.iterate k) f : P → E) ∘ T) =ᵐ[μ]
        (f ∘ (T^[k])) ∘ T :=
      hT.quasiMeasurePreserving.ae_eq_comp (coeFn_koopmanL2 (T^[k]) (hT.iterate k) f)
    have h3 : (f ∘ (T^[k])) ∘ T = f ∘ (T^[k + 1]) := by
      ext p
      simp
    exact h1.trans (h2.trans (h3 ▸ (coeFn_koopmanL2 (T^[k + 1]) (hT.iterate (k + 1)) f).symm))

/-- Almost-everywhere evaluation of `((koopmanL2 T hT).toLinearMap ^ k) f` as `f ∘ T^[k]`. -/
theorem coeFn_koopmanL2_pow (T : P → P) (hT : MeasurePreserving T μ μ) (k : ℕ) (f : Lp E 2 μ) :
    (((koopmanL2 T hT).toLinearMap ^ k) f : P → E) =ᵐ[μ] fun p ↦ f (T^[k] p) := by
  rw [koopmanL2_pow]
  exact coeFn_koopmanL2 (T^[k]) (hT.iterate k) f

/-- Every nonzero `L²(μ; ℂ)` eigenvector of `koopmanL2 T hT` with eigenvalue `c : ℂ` defines a
measurable Koopman eigenfunction in the sense of `MeasureTheory.IsKoopmanEigenfunction`. -/
theorem isKoopmanEigenfunction_of_koopmanL2 {T : P → P} (hT : MeasurePreserving T μ μ)
    {c : ℂ} {φ : Lp ℂ 2 μ} (hφ0 : φ ≠ 0) (hφ : koopmanL2 T hT φ = c • φ) :
    IsKoopmanEigenfunction T μ c φ :=
  hT.isKoopmanEigenfunction_of_koopman_smul hφ0 hφ

/-- Time-`0` identity for the continuous-time `L²` Koopman semiflow. -/
theorem koopmanFlowL2_zero {Φ : ℝ → P → P} (hΦ : IsSemiflow Φ)
    (hmp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (Φ t) μ μ) (f : Lp E 2 μ) :
    koopmanL2 (Φ 0) (hmp le_rfl) f = f := by
  apply Lp.ext
  refine (coeFn_koopmanL2 (Φ 0) (hmp le_rfl) f).trans ?_
  filter_upwards with p
  simp [hΦ.map_zero]

/-- Semigroup composition law for the continuous-time `L²` Koopman semiflow. -/
theorem koopmanFlowL2_add {Φ : ℝ → P → P} (hΦ : IsSemiflow Φ)
    (hmp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (Φ t) μ μ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (f : Lp E 2 μ) :
    koopmanL2 (Φ (s + t)) (hmp (add_nonneg hs ht)) f =
      koopmanL2 (Φ t) (hmp ht) (koopmanL2 (Φ s) (hmp hs) f) := by
  apply Lp.ext
  have hL : (koopmanL2 (Φ (s + t)) (hmp (add_nonneg hs ht)) f : P → E) =ᵐ[μ]
      f ∘ Φ (s + t) :=
    coeFn_koopmanL2 (Φ (s + t)) (hmp (add_nonneg hs ht)) f
  have hR1 : (koopmanL2 (Φ t) (hmp ht) (koopmanL2 (Φ s) (hmp hs) f) : P → E) =ᵐ[μ]
      (koopmanL2 (Φ s) (hmp hs) f : P → E) ∘ Φ t :=
    coeFn_koopmanL2 (Φ t) (hmp ht) _
  have hR2 : ((koopmanL2 (Φ s) (hmp hs) f : P → E) ∘ Φ t) =ᵐ[μ] (f ∘ Φ s) ∘ Φ t :=
    (hmp ht).quasiMeasurePreserving.ae_eq_comp (coeFn_koopmanL2 (Φ s) (hmp hs) f)
  have hpt : f ∘ Φ (s + t) = (f ∘ Φ s) ∘ Φ t := by
    ext p
    simp [hΦ.map_add hs ht]
  exact hL.trans (hpt ▸ (hR1.trans hR2).symm)

end L2Koopman

section L2Inner

open MeasureTheory

/-- When `E` is a complex inner product space, `koopmanL2 T hT` preserves the `L²(μ; E)` inner
product. -/
theorem koopmanL2_inner {P E : Type*} [MeasurableSpace P] {μ : Measure P}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (T : P → P) (hT : MeasurePreserving T μ μ)
    (f g : Lp E 2 μ) :
    ⟪koopmanL2 T hT f, koopmanL2 T hT g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (koopmanL2 T hT).inner_map_map f g

end L2Inner

/-! ### 2. Point-spectrum Koopman Mode Decomposition (discrete, a.e./L², and continuous) -/

section DiscreteKMD

variable {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Pointwise iteration law for an eigenfunction `φ : P → ℂ` of `T : P → P`:
`φ (T^[k] p) = c ^ k * φ p`. -/
theorem eigenfunction_iterate {T : P → P} {φ : P → ℂ} {c : ℂ}
    (hφ : ∀ p, φ (T p) = c * φ p) (k : ℕ) (p : P) :
    φ (T^[k] p) = c ^ k * φ p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', hφ, ih, pow_succ]
    ring

/-- Convergent series form of discrete-time Koopman Mode Decomposition: if each `φ r` is an
eigenfunction of `T` with eigenvalue `lam r` and `f q = ∑' r, φ r q • v r` (witnessed by
`HasSum`), then `(lam r ^ k * φ r p) • v r` sums unconditionally to `f (T^[k] p)`. -/
theorem hasSum_kmd_iterate (T : P → P) (f : P → E) (lam : ℕ → ℂ) (φ : ℕ → P → ℂ) (v : ℕ → E)
    (hφ : ∀ r p, φ r (T p) = lam r * φ r p)
    (hf : ∀ q, HasSum (fun r ↦ φ r q • v r) (f q)) (k : ℕ) (p : P) :
    HasSum (fun r ↦ (lam r ^ k * φ r p) • v r) (f (T^[k] p)) := by
  refine (hf (T^[k] p)).congr_fun fun r ↦ ?_
  rw [eigenfunction_iterate (hφ r)]

/-- **Discrete-time Koopman Mode Decomposition** (Eq. (3)):
`f (T^[k] p) = ∑' r, (lam r ^ k * φ r p) • v r`. -/
theorem kmd_time (T : P → P) (f : P → E) (lam : ℕ → ℂ) (φ : ℕ → P → ℂ) (v : ℕ → E)
    (hφ : ∀ r p, φ r (T p) = lam r * φ r p)
    (hf : ∀ q, HasSum (fun r ↦ φ r q • v r) (f q)) (k : ℕ) (p : P) :
    f (T^[k] p) = ∑' r, (lam r ^ k * φ r p) • v r :=
  (hasSum_kmd_iterate T f lam φ v hφ hf k p).tsum_eq.symm

/-- Operator-power form of discrete-time KMD (Eq. (3)):
`(koopmanLM ℂ T ^ k) f p = ∑' r, (lam r ^ k * φ r p) • v r`. -/
theorem koopmanLM_pow_kmd (T : P → P) (f : P → E) (lam : ℕ → ℂ) (φ : ℕ → P → ℂ) (v : ℕ → E)
    (hφ : ∀ r p, φ r (T p) = lam r * φ r p)
    (hf : ∀ q, HasSum (fun r ↦ φ r q • v r) (f q)) (k : ℕ) (p : P) :
    (koopmanLM ℂ T ^ k) f p = ∑' r, (lam r ^ k * φ r p) • v r := by
  rw [koopmanPow, kmd_time T f lam φ v hφ hf k p]

/-- **Single-step Koopman Mode Decomposition** (Eq. (2), `k = 1` specialization):
`koopmanOp T f p = ∑' r, (lam r * φ r p) • v r`. -/
theorem kmd_step (T : P → P) (f : P → E) (lam : ℕ → ℂ) (φ : ℕ → P → ℂ) (v : ℕ → E)
    (hφ : ∀ r p, φ r (T p) = lam r * φ r p)
    (hf : ∀ q, HasSum (fun r ↦ φ r q • v r) (f q)) (p : P) :
    koopmanOp T f p = ∑' r, (lam r * φ r p) • v r := by
  simpa using kmd_time T f lam φ v hφ hf 1 p

/-- Linear-operator form of single-step KMD (Eq. (2)):
`koopmanLM ℂ T f p = ∑' r, (lam r * φ r p) • v r`. -/
theorem koopmanLM_kmd (T : P → P) (f : P → E) (lam : ℕ → ℂ) (φ : ℕ → P → ℂ) (v : ℕ → E)
    (hφ : ∀ r p, φ r (T p) = lam r * φ r p)
    (hf : ∀ q, HasSum (fun r ↦ φ r q • v r) (f q)) (p : P) :
    koopmanLM ℂ T f p = ∑' r, (lam r * φ r p) • v r :=
  kmd_step T f lam φ v hφ hf p

end DiscreteKMD

section AEAndL2KMD

open MeasureTheory

private lemma quasiMeasurePreserving_iterate {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {T : P → P} (hT : QuasiMeasurePreserving T μ μ) (k : ℕ) :
    QuasiMeasurePreserving (T^[k]) μ μ := by
  induction k with
  | zero => exact QuasiMeasurePreserving.id μ
  | succ k ih =>
    rw [Function.iterate_succ']
    exact hT.comp ih

private lemma ae_iterate_comp_of_isKoopmanEigenfunction {P : Type*} [MeasurableSpace P]
    {μ : Measure P} {T : P → P} (hT : QuasiMeasurePreserving T μ μ) {c : ℂ} {φ : P → ℂ}
    (hφ : IsKoopmanEigenfunction T μ c φ) (k : ℕ) :
    φ ∘ T^[k] =ᵐ[μ] fun p ↦ c ^ k * φ p := by
  induction k with
  | zero => simp [Filter.EventuallyEq]
  | succ k ih =>
    rw [Function.iterate_succ, ← Function.comp_assoc]
    refine (hT.ae_eq_comp ih).trans (hφ.comp_ae_eq.mono fun p hp ↦ ?_)
    dsimp [Function.comp_apply] at hp ⊢
    rw [hp, pow_succ]
    ring

variable {P : Type*} [MeasurableSpace P] {μ : Measure P}

/-- Every iterate `T^[k]` of a quasi-measure-preserving map preserves `IsKoopmanEigenfunction`
with eigenvalue `c ^ k`. -/
theorem isKoopmanEigenfunction_iterate {T : P → P} (hT : QuasiMeasurePreserving T μ μ)
    {c : ℂ} {φ : P → ℂ} (hφ : IsKoopmanEigenfunction T μ c φ) (k : ℕ) :
    IsKoopmanEigenfunction (T^[k]) μ (c ^ k) φ :=
  isKoopmanEigenfunction_iff.mpr
    ⟨hφ.aestronglyMeasurable, hφ.not_ae_eq_zero,
      ae_iterate_comp_of_isKoopmanEigenfunction hT hφ k⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Almost-everywhere `HasSum` version of discrete-time KMD using
`MeasureTheory.IsKoopmanEigenfunction` eigenfunctions. -/
theorem hasSum_kmd_ae_iterate {T : P → P} (hT : QuasiMeasurePreserving T μ μ) (f : P → E)
    (lam : ℕ → ℂ) (φ : ℕ → P → ℂ) (v : ℕ → E)
    (hφ : ∀ r, IsKoopmanEigenfunction T μ (lam r) (φ r))
    (hf : ∀ᵐ q ∂μ, HasSum (fun r ↦ φ r q • v r) (f q)) (k : ℕ) :
    ∀ᵐ p ∂μ, HasSum (fun r ↦ (lam r ^ k * φ r p) • v r) (f (T^[k] p)) := by
  have hf_iter : ∀ᵐ p ∂μ, HasSum (fun r ↦ φ r (T^[k] p) • v r) (f (T^[k] p)) :=
    hf.filter_mono (quasiMeasurePreserving_iterate hT k).tendsto_ae
  have hφ_all : ∀ᵐ p ∂μ, ∀ r : ℕ, φ r (T^[k] p) = lam r ^ k * φ r p :=
    ae_all_iff.mpr fun r ↦ ae_iterate_comp_of_isKoopmanEigenfunction hT (hφ r) k
  filter_upwards [hf_iter, hφ_all] with p hfp hφp
  refine hfp.congr_fun fun r ↦ ?_
  rw [hφp r]

/-- **Almost-everywhere discrete-time KMD** using `MeasureTheory.IsKoopmanEigenfunction`. -/
theorem kmd_ae_time {T : P → P} (hT : MeasurePreserving T μ μ) (f : P → E) (lam : ℕ → ℂ)
    (φ : ℕ → P → ℂ) (v : ℕ → E) (hφ : ∀ r, IsKoopmanEigenfunction T μ (lam r) (φ r))
    (hf : ∀ᵐ q ∂μ, HasSum (fun r ↦ φ r q • v r) (f q)) (k : ℕ) :
    ∀ᵐ p ∂μ, f (T^[k] p) = ∑' r, (lam r ^ k * φ r p) • v r := by
  filter_upwards [hasSum_kmd_ae_iterate hT.quasiMeasurePreserving f lam φ v hφ hf k] with p hp
  exact hp.tsum_eq.symm

/-- **Almost-everywhere single-step KMD** (`k = 1`) using `MeasureTheory.IsKoopmanEigenfunction`. -/
theorem kmd_ae_step {T : P → P} (hT : MeasurePreserving T μ μ) (f : P → E) (lam : ℕ → ℂ)
    (φ : ℕ → P → ℂ) (v : ℕ → E) (hφ : ∀ r, IsKoopmanEigenfunction T μ (lam r) (φ r))
    (hf : ∀ᵐ q ∂μ, HasSum (fun r ↦ φ r q • v r) (f q)) :
    ∀ᵐ p ∂μ, koopmanOp T f p = ∑' r, (lam r * φ r p) • v r := by
  filter_upwards [kmd_ae_time hT f lam φ v hφ hf 1] with p hp
  simpa using hp

/-- **Almost-everywhere finite-rank KMD** using `MeasureTheory.IsKoopmanEigenfunction`: if
`f =ᵐ[μ] ∑ r : Fin R, φ r · • v r` with each `φ r` (`r : Fin R`) a Koopman eigenfunction of
`T`, then `f (T^[k] p) = ∑ r : Fin R, (lam r ^ k * φ r p) • v r` for `μ`-almost every `p`. -/
theorem kmd_ae_finite {T : P → P} (hT : QuasiMeasurePreserving T μ μ) (f : P → E) (lam : ℕ → ℂ)
    (φ : ℕ → P → ℂ) (v : ℕ → E) (R : ℕ)
    (hφ : ∀ r : Fin R, IsKoopmanEigenfunction T μ (lam r) (φ r))
    (hf : ∀ᵐ q ∂μ, f q = ∑ r : Fin R, φ r q • v r) (k : ℕ) :
    ∀ᵐ p ∂μ, f (T^[k] p) = ∑ r : Fin R, (lam r ^ k * φ r p) • v r := by
  have hf_iter : ∀ᵐ p ∂μ, f (T^[k] p) = ∑ r : Fin R, φ r (T^[k] p) • v r :=
    hf.filter_mono (quasiMeasurePreserving_iterate hT k).tendsto_ae
  have hφ_all : ∀ᵐ p ∂μ, ∀ r : Fin R, φ r (T^[k] p) = lam r ^ k * φ r p :=
    ae_all_iff.mpr fun r ↦ ae_iterate_comp_of_isKoopmanEigenfunction hT (hφ r) k
  filter_upwards [hf_iter, hφ_all] with p hfp hφp
  rw [hfp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hφp r]

private lemma koopmanL2_smulRight_compLp {T : P → P} (hT : MeasurePreserving T μ μ) (v : E)
    (φ : Lp ℂ 2 μ) :
    koopmanL2 T hT (((ContinuousLinearMap.id ℂ ℂ).smulRight v).compLp φ) =
      ((ContinuousLinearMap.id ℂ ℂ).smulRight v).compLp (koopmanL2 T hT φ) := by
  let L : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  apply Lp.ext
  have h1 : (koopmanL2 T hT (L.compLp φ) : P → E) =ᵐ[μ] (L.compLp φ : P → E) ∘ T :=
    coeFn_koopmanL2 T hT (L.compLp φ)
  have h2 : ((L.compLp φ : P → E) ∘ T) =ᵐ[μ] fun p ↦ L (φ (T p)) :=
    hT.quasiMeasurePreserving.ae_eq_comp (L.coeFn_compLp' φ)
  have h3 : (L.compLp (koopmanL2 T hT φ) : P → E) =ᵐ[μ]
      fun p ↦ L ((koopmanL2 T hT φ : P → ℂ) p) :=
    L.coeFn_compLp' (koopmanL2 T hT φ)
  have h4 : (fun p ↦ L ((koopmanL2 T hT φ : P → ℂ) p)) =ᵐ[μ] fun p ↦ L (φ (T p)) :=
    (coeFn_koopmanL2 T hT φ).mono fun p hp ↦ congrArg L hp
  exact h1.trans (h2.trans (h3.trans h4).symm)

/-- **`L²`-convergent Koopman Mode Decomposition** (`HasSum` in `Lp E 2 μ`): if each
`φ r : Lp ℂ 2 μ` is an `L²` eigenvector of `koopmanL2 T hT` with eigenvalue `lam r`, and
`f : Lp E 2 μ` is the `L²` sum of the mode rank-1 terms `φ r • v r`, then applying
`((koopmanL2 T hT).toLinearMap ^ k)` scales the `r`-th mode by `lam r ^ k`. -/
theorem hasSum_kmd_l2_iterate {T : P → P} (hT : MeasurePreserving T μ μ) (f : Lp E 2 μ)
    (lam : ℕ → ℂ) (φ : ℕ → Lp ℂ 2 μ) (v : ℕ → E)
    (hφ : ∀ r, koopmanL2 T hT (φ r) = lam r • φ r)
    (hf : HasSum (fun r ↦ ((ContinuousLinearMap.id ℂ ℂ).smulRight (v r)).compLp (φ r)) f)
    (k : ℕ) :
    HasSum
      (fun r ↦
        (lam r ^ k) • (((ContinuousLinearMap.id ℂ ℂ).smulRight (v r)).compLp (φ r)))
      (((koopmanL2 T hT).toLinearMap ^ k) f) := by
  induction k with
  | zero =>
    simpa using hf
  | succ k ih =>
    have hmap := ih.map (koopmanL2 T hT) (koopmanL2 T hT).continuous
    rw [pow_succ', mul_apply_eq_comp]
    refine hmap.congr_fun fun r ↦ ?_
    dsimp only [Function.comp_apply]
    rw [map_smul, koopmanL2_smulRight_compLp, hφ r]
    have hsm :
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (v r)).compLp (lam r • φ r) =
          lam r • (((ContinuousLinearMap.id ℂ ℂ).smulRight (v r)).compLp (φ r)) :=
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (v r)).compLpₗ 2 μ |>.map_smul (lam r) (φ r)
    rw [hsm, smul_smul, pow_succ]

/-- **`L²(μ; E)` Koopman Mode Decomposition** (Eq. (3) in `Lp E 2 μ`). -/
theorem kmd_l2_time {T : P → P} (hT : MeasurePreserving T μ μ) (f : Lp E 2 μ)
    (lam : ℕ → ℂ) (φ : ℕ → Lp ℂ 2 μ) (v : ℕ → E)
    (hφ : ∀ r, koopmanL2 T hT (φ r) = lam r • φ r)
    (hf : HasSum (fun r ↦ ((ContinuousLinearMap.id ℂ ℂ).smulRight (v r)).compLp (φ r)) f)
    (k : ℕ) :
    ((koopmanL2 T hT).toLinearMap ^ k) f =
      ∑' r, (lam r ^ k) • (((ContinuousLinearMap.id ℂ ℂ).smulRight (v r)).compLp (φ r)) :=
  (hasSum_kmd_l2_iterate hT f lam φ v hφ hf k).tsum_eq.symm

end AEAndL2KMD

section ContinuousKMD

variable {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Convergent series form of continuous-time Koopman Mode Decomposition (Eq. (4)). -/
theorem hasSum_kmd_cont (Φ : ℝ → P → P) (f : P → E) (lam : ℕ → ℂ) (φ : ℕ → P → ℂ)
    (v : ℕ → E)
    (hφ : ∀ r t p, 0 ≤ t → φ r (Φ t p) = Complex.exp (lam r * (t : ℂ)) * φ r p)
    (hf : ∀ q, HasSum (fun r ↦ φ r q • v r) (f q)) {t : ℝ} (ht : 0 ≤ t) (p : P) :
    HasSum (fun r ↦ (Complex.exp (lam r * (t : ℂ)) * φ r p) • v r) (f (Φ t p)) := by
  refine (hf (Φ t p)).congr_fun fun r ↦ ?_
  rw [hφ r t p ht]

/-- **Continuous-time Koopman Mode Decomposition** (Eq. (4)):
`f (Φ t p) = ∑' r, (Complex.exp (lam r * t) * φ r p) • v r` for `0 ≤ t`. -/
theorem kmd_cont (Φ : ℝ → P → P) (f : P → E) (lam : ℕ → ℂ) (φ : ℕ → P → ℂ) (v : ℕ → E)
    (hφ : ∀ r t p, 0 ≤ t → φ r (Φ t p) = Complex.exp (lam r * (t : ℂ)) * φ r p)
    (hf : ∀ q, HasSum (fun r ↦ φ r q • v r) (f q)) {t : ℝ} (ht : 0 ≤ t) (p : P) :
    f (Φ t p) = ∑' r, (Complex.exp (lam r * (t : ℂ)) * φ r p) • v r :=
  (hasSum_kmd_cont Φ f lam φ v hφ hf ht p).tsum_eq.symm

/-- Operator form of continuous-time KMD (Eq. (4)). -/
theorem koopmanFlow_kmd (Φ : ℝ → P → P) (f : P → E) (lam : ℕ → ℂ) (φ : ℕ → P → ℂ)
    (v : ℕ → E)
    (hφ : ∀ r t p, 0 ≤ t → φ r (Φ t p) = Complex.exp (lam r * (t : ℂ)) * φ r p)
    (hf : ∀ q, HasSum (fun r ↦ φ r q • v r) (f q)) {t : ℝ} (ht : 0 ≤ t) (p : P) :
    koopmanFlow Φ t f p = ∑' r, (Complex.exp (lam r * (t : ℂ)) * φ r p) • v r :=
  kmd_cont Φ f lam φ v hφ hf ht p

/-- Continuous-time KMD derived from a semiflow `IsSemiflow Φ` and Koopman generator
eigenfunctions (`Dynamics.Semigroup.IsKoopmanGenEigenfunction`) with continuous forward orbits. -/
theorem kmd_cont_of_isKoopmanGenEigenfunction {Φ : ℝ → P → P} (hΦ : IsSemiflow Φ)
    (f : P → E) (lam : ℕ → ℂ) (φ : ℕ → P → ℂ) (v : ℕ → E)
    (hcont : ∀ r, Dynamics.Semigroup.HasContinuousKoopmanOrbit Φ (φ r))
    (hgen : ∀ r, Dynamics.Semigroup.IsKoopmanGenEigenfunction Φ (φ r) (lam r))
    (hf : ∀ q, HasSum (fun r ↦ φ r q • v r) (f q)) {t : ℝ} (ht : 0 ≤ t) (p : P) :
    f (Φ t p) = ∑' r, (Complex.exp (lam r * (t : ℂ)) * φ r p) • v r :=
  kmd_cont Φ f lam φ v
    (fun r _ q hq ↦
      hΦ.apply_eq_complexExp_of_isKoopmanGenEigenfunction (hcont r) (hgen r) hq q)
    hf ht p

end ContinuousKMD

/-! ### 3. Finite-R KMD approximation and truncation error -/

section FiniteApprox

variable {P E : Type*}

/-- Finite-`R` Koopman Mode Decomposition partial sum
`kmdFiniteApprox lam φ v R k p = ∑ r : Fin R, (lam r ^ k * φ r p) • v r` (Eq. (5)). -/
def kmdFiniteApprox [AddCommMonoid E] [Module ℂ E] (lam : ℕ → ℂ) (φ : ℕ → P → ℂ)
    (v : ℕ → E) (R k : ℕ) (p : P) : E :=
  ∑ r : Fin R, (lam r ^ k * φ r p) • v r

/-- Definitional unfolding of `Dynamics.Koopman.kmdFiniteApprox`. -/
lemma kmdFiniteApprox_def [AddCommMonoid E] [Module ℂ E] (lam : ℕ → ℂ) (φ : ℕ → P → ℂ)
    (v : ℕ → E) (R k : ℕ) (p : P) :
    kmdFiniteApprox lam φ v R k p = ∑ r : Fin R, (lam r ^ k * φ r p) • v r :=
  rfl

/-- With `R = 0` modes, `kmdFiniteApprox` vanishes. -/
@[simp, grind =]
lemma kmdFiniteApprox_zero [AddCommMonoid E] [Module ℂ E] (lam : ℕ → ℂ) (φ : ℕ → P → ℂ)
    (v : ℕ → E) (k : ℕ) (p : P) :
    kmdFiniteApprox lam φ v 0 k p = 0 := by
  simp [kmdFiniteApprox]

/-- Recurrence in the truncation rank `R` for `kmdFiniteApprox`. -/
lemma kmdFiniteApprox_succ [AddCommMonoid E] [Module ℂ E] (lam : ℕ → ℂ) (φ : ℕ → P → ℂ)
    (v : ℕ → E) (R k : ℕ) (p : P) :
    kmdFiniteApprox lam φ v (R + 1) k p =
      kmdFiniteApprox lam φ v R k p + (lam R ^ k * φ R p) • v R := by
  simp only [kmdFiniteApprox, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]

/-- At `k = 0`, `kmdFiniteApprox` reduces to the unscaled finite modal expansion. -/
@[simp, grind =]
lemma kmdFiniteApprox_k_zero [AddCommMonoid E] [Module ℂ E] (lam : ℕ → ℂ) (φ : ℕ → P → ℂ)
    (v : ℕ → E) (R : ℕ) (p : P) :
    kmdFiniteApprox lam φ v R 0 p = ∑ r : Fin R, φ r p • v r := by
  simp [kmdFiniteApprox]

/-- **Exact finite-rank KMD equality** (Eq. (5)): if `f q = ∑ r : Fin R, φ r q • v r`
for all `q` and each `φ r` (`r : Fin R`) is an eigenfunction of `T` with eigenvalue `lam r`, then
`f (T^[k] p) = kmdFiniteApprox lam φ v R k p`. -/
theorem kmd_finite_exact [AddCommGroup E] [Module ℂ E] (T : P → P) (f : P → E)
    (lam : ℕ → ℂ) (φ : ℕ → P → ℂ) (v : ℕ → E) (R : ℕ)
    (hφ : ∀ r : Fin R, ∀ q, φ r (T q) = lam r * φ r q)
    (hf : ∀ q, f q = ∑ r : Fin R, φ r q • v r) (k : ℕ) (p : P) :
    f (T^[k] p) = kmdFiniteApprox lam φ v R k p := by
  rw [hf (T^[k] p), kmdFiniteApprox]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [eigenfunction_iterate (hφ r)]

/-- Operator-power form of exact finite-rank KMD (Eq. (5)). -/
theorem koopmanLM_pow_kmd_finite_exact [AddCommGroup E] [Module ℂ E] (T : P → P) (f : P → E)
    (lam : ℕ → ℂ) (φ : ℕ → P → ℂ) (v : ℕ → E) (R : ℕ)
    (hφ : ∀ r : Fin R, ∀ q, φ r (T q) = lam r * φ r q)
    (hf : ∀ q, f q = ∑ r : Fin R, φ r q • v r) (k : ℕ) (p : P) :
    (koopmanLM ℂ T ^ k) f p = kmdFiniteApprox lam φ v R k p := by
  rw [koopmanPow, kmd_finite_exact T f lam φ v R hφ hf k p]

variable [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Exact tail-sum `HasSum` identity for the truncation error of `kmdFiniteApprox` when
`HasSum (fun r ↦ φ r q • v r) (f q)` holds. -/
theorem hasSum_kmd_tail (T : P → P) (f : P → E) (lam : ℕ → ℂ) (φ : ℕ → P → ℂ) (v : ℕ → E)
    (hφ : ∀ r q, φ r (T q) = lam r * φ r q)
    (hf : ∀ q, HasSum (fun r ↦ φ r q • v r) (f q)) (R k : ℕ) (p : P) :
    HasSum (fun j : ℕ ↦ (lam (j + R) ^ k * φ (j + R) p) • v (j + R))
      (f (T^[k] p) - kmdFiniteApprox lam φ v R k p) := by
  have hkmd := hasSum_kmd_iterate T f lam φ v hφ hf k p
  have hsum_eq :
      ∑ i ∈ Finset.range R, (lam i ^ k * φ i p) • v i = kmdFiniteApprox lam φ v R k p := by
    rw [kmdFiniteApprox, ← Fin.sum_univ_eq_sum_range]
  exact hsum_eq ▸ (hasSum_nat_add_iff' R).mpr hkmd

/-- **Exact finite-$R$ KMD tail-sum error identity**: the residual
`f (T^[k] p) - kmdFiniteApprox lam φ v R k p` equals the tail series `∑' j, ... (j + R)`. -/
theorem kmd_sub_finiteApprox_eq_tsum (T : P → P) (f : P → E) (lam : ℕ → ℂ) (φ : ℕ → P → ℂ)
    (v : ℕ → E) (hφ : ∀ r q, φ r (T q) = lam r * φ r q)
    (hf : ∀ q, HasSum (fun r ↦ φ r q • v r) (f q)) (R k : ℕ) (p : P) :
    f (T^[k] p) - kmdFiniteApprox lam φ v R k p =
      ∑' j : ℕ, (lam (j + R) ^ k * φ (j + R) p) • v (j + R) :=
  (hasSum_kmd_tail T f lam φ v hφ hf R k p).tsum_eq.symm

/-- Exact decomposition of `f (T^[k] p)` into the rank-`R` KMD approximation plus the tail sum. -/
theorem kmd_eq_finiteApprox_add_tsum (T : P → P) (f : P → E) (lam : ℕ → ℂ) (φ : ℕ → P → ℂ)
    (v : ℕ → E) (hφ : ∀ r q, φ r (T q) = lam r * φ r q)
    (hf : ∀ q, HasSum (fun r ↦ φ r q • v r) (f q)) (R k : ℕ) (p : P) :
    f (T^[k] p) =
      kmdFiniteApprox lam φ v R k p +
        ∑' j : ℕ, (lam (j + R) ^ k * φ (j + R) p) • v (j + R) := by
  rw [← kmd_sub_finiteApprox_eq_tsum T f lam φ v hφ hf R k p, add_sub_cancel]

/-- Convergence of the finite-`R` KMD approximations to `f (T^[k] p)` as `R → ∞`. -/
theorem tendsto_kmdFiniteApprox (T : P → P) (f : P → E) (lam : ℕ → ℂ) (φ : ℕ → P → ℂ)
    (v : ℕ → E) (hφ : ∀ r q, φ r (T q) = lam r * φ r q)
    (hf : ∀ q, HasSum (fun r ↦ φ r q • v r) (f q)) (k : ℕ) (p : P) :
    Filter.Tendsto (fun R ↦ kmdFiniteApprox lam φ v R k p) Filter.atTop (nhds (f (T^[k] p))) := by
  have ht := (hasSum_kmd_iterate T f lam φ v hφ hf k p).tendsto_sum_nat
  refine ht.congr fun R ↦ ?_
  rw [kmdFiniteApprox, ← Fin.sum_univ_eq_sum_range]

/-- Norm bound on the finite-`R` KMD truncation error when the tail terms are norm-summable. -/
theorem norm_kmd_sub_finiteApprox_le (T : P → P) (f : P → E) (lam : ℕ → ℂ) (φ : ℕ → P → ℂ)
    (v : ℕ → E) (hφ : ∀ r q, φ r (T q) = lam r * φ r q)
    (hf : ∀ q, HasSum (fun r ↦ φ r q • v r) (f q)) (R k : ℕ) (p : P)
    (hs : Summable (fun j : ℕ ↦ ‖lam (j + R)‖ ^ k * ‖φ (j + R) p‖ * ‖v (j + R)‖)) :
    ‖f (T^[k] p) - kmdFiniteApprox lam φ v R k p‖ ≤
      ∑' j : ℕ, ‖lam (j + R)‖ ^ k * ‖φ (j + R) p‖ * ‖v (j + R)‖ := by
  rw [kmd_sub_finiteApprox_eq_tsum T f lam φ v hφ hf R k p]
  refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr fun j ↦ ?_)
  · refine hs.congr fun j ↦ ?_
    rw [norm_smul, norm_mul, norm_pow, mul_assoc]
  · rw [norm_smul, norm_mul, norm_pow, mul_assoc]

/-- Exponential decay bound for the finite-`R` KMD error when tail eigenvalues satisfy
`‖lam (j + R)‖ ≤ ρ`. -/
theorem norm_kmd_sub_finiteApprox_le_rpow (T : P → P) (f : P → E) (lam : ℕ → ℂ)
    (φ : ℕ → P → ℂ) (v : ℕ → E) (hφ : ∀ r q, φ r (T q) = lam r * φ r q)
    (hf : ∀ q, HasSum (fun r ↦ φ r q • v r) (f q)) (R k : ℕ) (p : P) {ρ : ℝ}
    (hρ : ∀ j : ℕ, ‖lam (j + R)‖ ≤ ρ)
    (hs0 : Summable (fun j : ℕ ↦ ‖φ (j + R) p‖ * ‖v (j + R)‖)) :
    ‖f (T^[k] p) - kmdFiniteApprox lam φ v R k p‖ ≤
      ρ ^ k * ∑' j : ℕ, ‖φ (j + R) p‖ * ‖v (j + R)‖ := by
  have hterm : ∀ j : ℕ,
      ‖lam (j + R)‖ ^ k * ‖φ (j + R) p‖ * ‖v (j + R)‖ ≤
        ρ ^ k * (‖φ (j + R) p‖ * ‖v (j + R)‖) := fun j ↦ by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hρ j) k)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hs : Summable (fun j : ℕ ↦ ‖lam (j + R)‖ ^ k * ‖φ (j + R) p‖ * ‖v (j + R)‖) :=
    Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) k) (norm_nonneg _))
        (norm_nonneg _))
      hterm (hs0.mul_left (ρ ^ k))
  refine (norm_kmd_sub_finiteApprox_le T f lam φ v hφ hf R k p hs).trans ?_
  calc ∑' j : ℕ, ‖lam (j + R)‖ ^ k * ‖φ (j + R) p‖ * ‖v (j + R)‖
      ≤ ∑' j : ℕ, ρ ^ k * (‖φ (j + R) p‖ * ‖v (j + R)‖) :=
        hs.tsum_le_tsum hterm (hs0.mul_left (ρ ^ k))
    _ = ρ ^ k * ∑' j : ℕ, ‖φ (j + R) p‖ * ‖v (j + R)‖ := tsum_mul_left

end FiniteApprox

/-! ### 4. Concrete non-vacuity witnesses on Fin 2 → ℂ and L² -/

section Witnesses

/-- Coupled 2D linear dynamical map on `Fin 2 → ℂ`,
`T(p₀, p₁) = (3 p₀ + p₁, p₀ + 3 p₁)`. -/
def lin2DMap (p : Fin 2 → ℂ) : Fin 2 → ℂ :=
  fun i ↦ if i = 0 then 3 * p 0 + p 1 else p 0 + 3 * p 1

/-- Coupled 2D continuous-time linear semiflow on `Fin 2 → ℂ` with modal rates `4` and `2`. -/
noncomputable def lin2DFlow (t : ℝ) (p : Fin 2 → ℂ) : Fin 2 → ℂ :=
  fun i ↦
    if i = 0 then
      (Complex.exp (4 * (t : ℂ)) * (p 0 + p 1) + Complex.exp (2 * (t : ℂ)) * (p 0 - p 1)) / 2
    else
      (Complex.exp (4 * (t : ℂ)) * (p 0 + p 1) - Complex.exp (2 * (t : ℂ)) * (p 0 - p 1)) / 2

/-- Koopman eigenvalues `(4, 2, 0, ...)` for `lin2DMap` and `lin2DFlow`. -/
def lin2DEigval : ℕ → ℂ
  | 0 => 4
  | 1 => 2
  | _ + 2 => 0

/-- Koopman eigenfunctions `φ₀(p) = (p₀ + p₁)/2`, `φ₁(p) = (p₀ - p₁)/2` on `Fin 2 → ℂ`. -/
noncomputable def lin2DEigfun : ℕ → (Fin 2 → ℂ) → ℂ
  | 0 => fun p ↦ (p 0 + p 1) / 2
  | 1 => fun p ↦ (p 0 - p 1) / 2
  | _ + 2 => fun _ ↦ 0

/-- Koopman modes `v₀ = (1, 1)`, `v₁ = (1, -1)` in `Fin 2 → ℂ`. -/
def lin2DMode : ℕ → (Fin 2 → ℂ)
  | 0 => fun _ ↦ 1
  | 1 => fun i ↦ if i = 0 then 1 else -1
  | _ + 2 => 0

/-- `lin2DFlow` is a genuine continuous-time semiflow on `Fin 2 → ℂ`. -/
theorem isSemiflow_lin2DFlow : IsSemiflow lin2DFlow := by
  rw [Dynamics.Semigroup.isSemiflow_iff]
  refine ⟨fun p ↦ ?_, fun s t _ _ p ↦ ?_⟩
  · ext i
    fin_cases i <;> simp [lin2DFlow]
  · ext i
    fin_cases i <;>
      simp [lin2DFlow, mul_add, Complex.exp_add] <;>
      ring

/-- Pointwise discrete eigenfunction equation `φ r (lin2DMap p) = lin2DEigval r * φ r p`. -/
theorem lin2DEigfun_map (r : ℕ) (p : Fin 2 → ℂ) :
    lin2DEigfun r (lin2DMap p) = lin2DEigval r * lin2DEigfun r p := by
  rcases r with _ | _ | r
  · simp [lin2DEigfun, lin2DMap, lin2DEigval]
    ring
  · simp [lin2DEigfun, lin2DMap, lin2DEigval]
    ring
  · simp [lin2DEigfun, lin2DEigval]

/-- Pointwise continuous-time eigenfunction equation
`φ r (lin2DFlow t p) = exp (lin2DEigval r * t) * φ r p`. -/
theorem lin2DEigfun_flow (r : ℕ) (t : ℝ) (p : Fin 2 → ℂ) :
    lin2DEigfun r (lin2DFlow t p) =
      Complex.exp (lin2DEigval r * (t : ℂ)) * lin2DEigfun r p := by
  rcases r with _ | _ | r
  · simp [lin2DEigfun, lin2DFlow, lin2DEigval]
    ring
  · simp [lin2DEigfun, lin2DFlow, lin2DEigval]
    ring
  · simp [lin2DEigfun]

/-- The two Koopman modes `lin2DMode 0` and `lin2DMode 1` are linearly independent in
`Fin 2 → ℂ`. -/
theorem linearIndependent_lin2DMode :
    LinearIndependent ℂ (fun r : Fin 2 ↦ lin2DMode r) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp only [Fin.sum_univ_two, Fin.isValue, lin2DMode, Finset.sum_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul, mul_one, ↓reduceIte, one_ne_zero] at h0 h1
  fin_cases i
  · have hadd : 2 * c 0 = 0 := by linear_combination h0 + h1
    exact (mul_eq_zero.mp hadd).resolve_left (by norm_num)
  · have hsub : 2 * c 1 = 0 := by linear_combination h0 - h1
    exact (mul_eq_zero.mp hsub).resolve_left (by norm_num)

/-- Every state `q : Fin 2 → ℂ` is unconditionally summed by its 2D KMD modal expansion. -/
theorem hasSum_lin2D (q : Fin 2 → ℂ) :
    HasSum (fun r ↦ lin2DEigfun r q • lin2DMode r) q := by
  have hfin : (∑ r ∈ Finset.range 2, lin2DEigfun r q • lin2DMode r) = q := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    ext i
    fin_cases i <;> simp [lin2DEigfun, lin2DMode] <;> ring
  have hsum : HasSum (fun r ↦ lin2DEigfun r q • lin2DMode r)
      (∑ r ∈ Finset.range 2, lin2DEigfun r q • lin2DMode r) := by
    refine hasSum_sum_of_ne_finset_zero fun r hr ↦ ?_
    rw [Finset.mem_range, not_lt] at hr
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
    simp [lin2DEigfun, lin2DMode]
  rwa [hfin] at hsum

/-- **Concrete discrete-time KMD witness on `Fin 2 → ℂ`**:
`(lin2DMap^[k] p) = ∑' r, ... = kmdFiniteApprox lin2DEigval lin2DEigfun lin2DMode 2 k p`,
with non-trivial dynamics at `p = (1, 0)`. -/
theorem kmd_lin2D_discrete (k : ℕ) (p : Fin 2 → ℂ) :
    lin2DMap^[k] p = ∑' r, (lin2DEigval r ^ k * lin2DEigfun r p) • lin2DMode r ∧
      lin2DMap^[k] p = kmdFiniteApprox lin2DEigval lin2DEigfun lin2DMode 2 k p := by
  refine ⟨kmd_time lin2DMap id lin2DEigval lin2DEigfun lin2DMode lin2DEigfun_map hasSum_lin2D k p,
    kmd_finite_exact lin2DMap id lin2DEigval lin2DEigfun lin2DMode 2
      (fun r q ↦ lin2DEigfun_map r q) (fun q ↦ ?_) k p⟩
  simp only [id_eq, Fin.sum_univ_two, Fin.isValue]
  ext i
  fin_cases i <;> simp [lin2DEigfun, lin2DMode] <;> ring

/-- Explicit non-identity check on `lin2DMap` at `p₀ = (1, 0)`: `lin2DMap p₀ ≠ p₀` and
`kmdFiniteApprox` computes `(3, 1)` at `k = 1`. -/
theorem kmd_lin2D_nonstationary :
    let p₀ : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
    lin2DMap p₀ ≠ p₀ ∧
      kmdFiniteApprox lin2DEigval lin2DEigfun lin2DMode 2 1 p₀ =
        (fun i : Fin 2 ↦ if i = 0 then (3 : ℂ) else 1) := by
  dsimp only
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 := congrFun h 0
    simp [lin2DMap] at h0
  · ext i
    fin_cases i <;> simp [kmdFiniteApprox, Fin.sum_univ_two, lin2DEigval, lin2DEigfun,
      lin2DMode] <;> norm_num

/-- **Concrete continuous-time KMD witness on `Fin 2 → ℂ`** for the semiflow `lin2DFlow`. -/
theorem kmd_lin2D_cont {t : ℝ} (ht : 0 ≤ t) (p : Fin 2 → ℂ) :
    lin2DFlow t p =
      ∑' r, (Complex.exp (lin2DEigval r * (t : ℂ)) * lin2DEigfun r p) • lin2DMode r :=
  kmd_cont lin2DFlow id lin2DEigval lin2DEigfun lin2DMode
    (fun r t q _ ↦ lin2DEigfun_flow r t q) hasSum_lin2D ht p

/-- Coordinate swap involution on `Fin 2`. -/
def swapFin2 (i : Fin 2) : Fin 2 :=
  if i = 0 then 1 else 0

/-- The coordinate swap `swapFin2` preserves the symmetric counting measure `δ₀ + δ₁` on `Fin 2`. -/
theorem measurePreserving_swapFin2 :
    MeasureTheory.MeasurePreserving swapFin2
      (MeasureTheory.Measure.dirac (0 : Fin 2) + MeasureTheory.Measure.dirac (1 : Fin 2))
      (MeasureTheory.Measure.dirac (0 : Fin 2) + MeasureTheory.Measure.dirac (1 : Fin 2)) := by
  have hmeas : Measurable swapFin2 := measurable_of_finite swapFin2
  refine ⟨hmeas, MeasureTheory.Measure.ext fun s hs ↦ ?_⟩
  rw [MeasureTheory.Measure.map_apply hmeas hs]
  simp only [add_apply, MeasureTheory.Measure.dirac_apply' _ hs,
    MeasureTheory.Measure.dirac_apply' _ (hmeas hs)]
  have h0 : (0 : Fin 2) ∈ swapFin2 ⁻¹' s ↔ (1 : Fin 2) ∈ s := by simp [swapFin2]
  have h1 : (1 : Fin 2) ∈ swapFin2 ⁻¹' s ↔ (0 : Fin 2) ∈ s := by simp [swapFin2]
  by_cases hs0 : (0 : Fin 2) ∈ s <;> by_cases hs1 : (1 : Fin 2) ∈ s <;>
    simp [h0, h1, hs0, hs1, add_comm]

/-- **Concrete measure-preserving a.e. KMD witness**: on `Fin 2` with `μ = δ₀ + δ₁` and
`swapFin2`, the symmetric and antisymmetric modes are genuine
`MeasureTheory.IsKoopmanEigenfunction`s with eigenvalues `1` and `-1`, yielding a.e. KMD
reconstruction for every `f : Fin 2 → ℂ`. -/
theorem kmd_ae_swapFin2_witness (f : Fin 2 → ℂ) (k : ℕ) :
    let μ : MeasureTheory.Measure (Fin 2) :=
      MeasureTheory.Measure.dirac (0 : Fin 2) + MeasureTheory.Measure.dirac (1 : Fin 2)
    let lam : ℕ → ℂ := fun r ↦ if r = 0 then 1 else if r = 1 then -1 else 0
    let φ : ℕ → Fin 2 → ℂ := fun r i ↦
      if r = 0 then 1 else if r = 1 then (if i = 0 then 1 else -1) else 0
    let v : ℕ → ℂ := fun r ↦
      if r = 0 then (f 0 + f 1) / 2 else if r = 1 then (f 0 - f 1) / 2 else 0
    MeasureTheory.IsKoopmanEigenfunction swapFin2 μ (lam 0) (φ 0) ∧
      MeasureTheory.IsKoopmanEigenfunction swapFin2 μ (lam 1) (φ 1) ∧
      ∀ᵐ i ∂μ, f (swapFin2^[k] i) = ∑ r : Fin 2, (lam r ^ k * φ r i) • v r := by
  intro μ lam φ v
  have hne : ∀ g : Fin 2 → ℂ, g 0 ≠ 0 → ¬ (g =ᵐ[μ] 0) := by
    intro g hg0 h0
    have hmem : ∀ᵐ i ∂μ, g i = 0 := h0
    rw [MeasureTheory.ae_iff] at hmem
    have hμ0 : μ {(0 : Fin 2)} = 0 := le_antisymm
      ((MeasureTheory.measure_mono (Set.singleton_subset_iff.mpr hg0)).trans hmem.le) zero_le
    simp [μ] at hμ0
  have heig0 : MeasureTheory.IsKoopmanEigenfunction swapFin2 μ (lam 0) (φ 0) :=
    MeasureTheory.isKoopmanEigenfunction_iff.mpr
      ⟨Measurable.aestronglyMeasurable (measurable_of_finite _),
        hne (φ 0) (by simp [φ]), Filter.Eventually.of_forall fun i ↦ by simp [lam, φ]⟩
  have heig1 : MeasureTheory.IsKoopmanEigenfunction swapFin2 μ (lam 1) (φ 1) :=
    MeasureTheory.isKoopmanEigenfunction_iff.mpr
      ⟨Measurable.aestronglyMeasurable (measurable_of_finite _),
        hne (φ 1) (by simp [φ]),
        Filter.Eventually.of_forall fun i ↦ by fin_cases i <;> simp [lam, φ, swapFin2]⟩
  refine ⟨heig0, heig1, kmd_ae_finite measurePreserving_swapFin2.quasiMeasurePreserving
    f lam φ v 2 (fun r ↦ by fin_cases r <;> assumption)
    (Filter.Eventually.of_forall fun q ↦ by
      rw [Fin.sum_univ_two]; fin_cases q <;> simp [φ, v] <;> ring) k⟩

private lemma memLp_fin2 (g : Fin 2 → ℂ) :
    MeasureTheory.MemLp g 2
      (MeasureTheory.Measure.dirac (0 : Fin 2) + MeasureTheory.Measure.dirac (1 : Fin 2)) :=
  (MeasureTheory.memLp_top_of_bound
    (Measurable.aestronglyMeasurable (measurable_of_finite g)) (‖g 0‖ + ‖g 1‖)
    (Filter.Eventually.of_forall fun i ↦ by
      fin_cases i
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact le_add_of_nonneg_left (norm_nonneg _))).mono_exponent le_top

private lemma toLp_fin2_ne_zero (g : Fin 2 → ℂ) (hg0 : g 0 ≠ 0) :
    (memLp_fin2 g).toLp g ≠ 0 := by
  intro hlp
  let μ : MeasureTheory.Measure (Fin 2) :=
    MeasureTheory.Measure.dirac (0 : Fin 2) + MeasureTheory.Measure.dirac (1 : Fin 2)
  have hae : g =ᵐ[μ] 0 :=
    (memLp_fin2 g).coeFn_toLp.symm.trans
      ((MeasureTheory.Lp.ext_iff.mp hlp).trans (MeasureTheory.Lp.coeFn_zero _ _ _))
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff] at hae
  have hμ0 : μ {(0 : Fin 2)} = 0 := le_antisymm
    ((MeasureTheory.measure_mono (Set.singleton_subset_iff.mpr hg0)).trans hae.le) zero_le
  simp [μ] at hμ0

private lemma koopmanL2_toLp_fin2 (g : Fin 2 → ℂ) (c : ℂ) (hg : ∀ i, g (swapFin2 i) = c * g i) :
    koopmanL2 swapFin2 measurePreserving_swapFin2 ((memLp_fin2 g).toLp g) =
      c • (memLp_fin2 g).toLp g := by
  let μ : MeasureTheory.Measure (Fin 2) :=
    MeasureTheory.Measure.dirac (0 : Fin 2) + MeasureTheory.Measure.dirac (1 : Fin 2)
  apply MeasureTheory.Lp.ext
  have hcoe := (memLp_fin2 g).coeFn_toLp
  refine (coeFn_koopmanL2 swapFin2 measurePreserving_swapFin2 _).trans ?_
  filter_upwards [measurePreserving_swapFin2.quasiMeasurePreserving.ae_eq_comp hcoe,
    MeasureTheory.Lp.coeFn_smul c ((memLp_fin2 g).toLp g), hcoe] with i hi1 hi2 hi3
  rw [hi2, Pi.smul_apply, smul_eq_mul]
  exact hi1.trans ((hg i).trans (congrArg (c * ·) hi3.symm))

/-- **Concrete `L²` Hilbert-space KMD witness**: on `Fin 2` with `μ = δ₀ + δ₁` and `swapFin2`,
a non-constant `L²` observable decomposes into `L²` eigenvectors of `koopmanL2` with eigenvalues
`1` and `-1`, and `kmd_l2_time` reconstructs `(koopmanL2 ... ^ k) f`. -/
theorem kmd_l2_swapFin2_witness (k : ℕ) :
    let μ : MeasureTheory.Measure (Fin 2) :=
      MeasureTheory.Measure.dirac (0 : Fin 2) + MeasureTheory.Measure.dirac (1 : Fin 2)
    ∃ (f : MeasureTheory.Lp ℂ 2 μ) (lam : ℕ → ℂ) (φ : ℕ → MeasureTheory.Lp ℂ 2 μ)
        (v : ℕ → ℂ),
      (φ 0 ≠ 0 ∧ φ 1 ≠ 0) ∧
      (∀ r, koopmanL2 swapFin2 measurePreserving_swapFin2 (φ r) = lam r • φ r) ∧
      HasSum (fun r ↦ ((ContinuousLinearMap.id ℂ ℂ).smulRight (v r)).compLp (φ r)) f ∧
      ((koopmanL2 swapFin2 measurePreserving_swapFin2).toLinearMap ^ k) f =
        ∑' r, (lam r ^ k) • (((ContinuousLinearMap.id ℂ ℂ).smulRight (v r)).compLp (φ r)) := by
  intro μ
  let f0Fun : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
  let φ0Fun : Fin 2 → ℂ := fun _ ↦ 1
  let φ1Fun : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else -1
  let lam : ℕ → ℂ := fun r ↦ if r = 0 then 1 else if r = 1 then -1 else 0
  let φ : ℕ → MeasureTheory.Lp ℂ 2 μ := fun r ↦
    if r = 0 then (memLp_fin2 φ0Fun).toLp φ0Fun
    else if r = 1 then (memLp_fin2 φ1Fun).toLp φ1Fun else 0
  let v : ℕ → ℂ := fun r ↦ if r = 0 then 1 / 2 else if r = 1 then 1 / 2 else 0
  let f : MeasureTheory.Lp ℂ 2 μ := (memLp_fin2 f0Fun).toLp f0Fun
  have hφ0_eq : φ 0 = (memLp_fin2 φ0Fun).toLp φ0Fun := by simp [φ]
  have hφ1_eq : φ 1 = (memLp_fin2 φ1Fun).toLp φ1Fun := by simp [φ]
  have heig : ∀ r, koopmanL2 swapFin2 measurePreserving_swapFin2 (φ r) = lam r • φ r := fun r ↦ by
    rcases r with _ | _ | r
    · rw [hφ0_eq]
      exact koopmanL2_toLp_fin2 φ0Fun (lam 0) (fun i ↦ by simp [φ0Fun, lam])
    · rw [hφ1_eq]
      exact koopmanL2_toLp_fin2 φ1Fun (lam 1)
        (fun i ↦ by fin_cases i <;> simp [φ1Fun, swapFin2, lam])
    · simp [φ, lam]
  have hf_sum : HasSum (fun r ↦ ((ContinuousLinearMap.id ℂ ℂ).smulRight (v r)).compLp (φ r)) f := by
    have hfin :
        (∑ r ∈ Finset.range 2,
          ((ContinuousLinearMap.id ℂ ℂ).smulRight (v r)).compLp (φ r)) = f := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      apply MeasureTheory.Lp.ext
      filter_upwards [MeasureTheory.Lp.coeFn_add
          (((ContinuousLinearMap.id ℂ ℂ).smulRight (v 0)).compLp (φ 0))
          (((ContinuousLinearMap.id ℂ ℂ).smulRight (v 1)).compLp (φ 1)),
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (v 0)).coeFn_compLp' (φ 0),
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (v 1)).coeFn_compLp' (φ 1),
        (memLp_fin2 φ0Fun).coeFn_toLp, (memLp_fin2 φ1Fun).coeFn_toLp,
        (memLp_fin2 f0Fun).coeFn_toLp] with i hadd hl0 hl1 h0 h1 hf_i
      rw [hadd, Pi.add_apply, hl0, hl1, hφ0_eq, hφ1_eq, h0, h1, hf_i]
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      fin_cases i <;> simp [φ0Fun, φ1Fun, f0Fun, v]; norm_num
    have hs :
        HasSum (fun r ↦ ((ContinuousLinearMap.id ℂ ℂ).smulRight (v r)).compLp (φ r))
          (∑ r ∈ Finset.range 2,
            ((ContinuousLinearMap.id ℂ ℂ).smulRight (v r)).compLp (φ r)) := by
      refine hasSum_sum_of_ne_finset_zero fun r hr ↦ ?_
      rw [Finset.mem_range, not_lt] at hr
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
      rw [show φ (m + 2) = 0 by simp [φ]]
      exact (((ContinuousLinearMap.id ℂ ℂ).smulRight (v (m + 2))).compLpₗ 2 μ).map_zero
    rwa [hfin] at hs
  exact ⟨f, lam, φ, v,
    ⟨hφ0_eq ▸ toLp_fin2_ne_zero φ0Fun (by simp [φ0Fun]),
     hφ1_eq ▸ toLp_fin2_ne_zero φ1Fun (by simp [φ1Fun])⟩,
    heig, hf_sum, kmd_l2_time measurePreserving_swapFin2 f lam φ v heig hf_sum k⟩

end Witnesses

end Papers.arxiv_2101_00555
