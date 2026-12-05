module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipen Ganguly, Nirabhra Basu, Arindam
   Bhattacharyya, "Characteristics of almost conformal Ricci solitons on Sasakian manifold",
   arXiv:2104.04801 (v1), https://arxiv.org/abs/2104.04801. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04801.Basic

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hessian

/-!
# Potential Function Characterization on Sasakian Solitons (Theorem 3.1)

Formalization of Section 3, Theorem 3.1 (Equations 3.1–3.9) of `arXiv:2104.04801`:

- `covDeriv_ξ_inner_of_isAlmostConformalRicciSoliton`: Eq. (3.1),
  `⟪∇_ξ V, ξ⟫ = λ - p / 2 - 2n - 1 / (2n + 1)` for any almost conformal Ricci soliton.
- `covDeriv_mgradient_ξ`: Eq. (3.6), `∇_ξ (∇f) = (λ - p / 2 - 2n - 1 / (2n + 1)) ξ` for any
  almost conformal gradient Ricci soliton, proved rigorously from symmetry of `Hess f`.
- `inner_mgradient_eq_mvfderiv_of_mem_contactDistribution`: Eq. (3.9),
  `⟪∇f, y⟫ = y(p / 2 - λ)` for every `y ∈ D_x = ker η_x`, proved via the curvature Ricci
  identity and third-derivative symmetry of `Hess f`.
- `exists_ne_half_pressure_of_finrank`: for `1 ≤ n` on a nonempty Sasakian manifold, the literal
  Theorem 3.1 hypothesis `λ = p / 2` is unsatisfiable.
- `mfderiv_potential_eq_zero_of_finrank`: for `1 ≤ n` on a Sasakian manifold of dimension
  `2n + 1`, `λ = p / 2 + 2n + 1 / (2n + 1)` implies `df = 0` everywhere.
- `const_potential_iff_of_finrank`: sharp Theorem 3.1 equivalence on a preconnected Sasakian
  manifold of dimension `2n + 1` (`1 ≤ n`): `f` is constant iff `λ = p / 2 + 2n + 1 / (2n + 1)`.

## Source correspondence
- `main.tex` (`arXiv:2104.04801v1`):
  Section 3, Theorem 3.1 (lines 181–244, Equations 3.1, 3.6, and 3.9).

## Formalization notes
- See `Papers/arxiv-2104.04801/README.md` (`## Formalization Notes`) for Theorem 3.1
  (`λ = p / 2` vacuity vs. sharp threshold `λ = p / 2 + 2n + 1 / (2n + 1)` and dimensional
  restriction `1 ≤ n`).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_04801

open Bundle CovariantDerivative TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

section PotentialCharacterization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- On a `(2n + 1)`-dimensional Sasakian manifold admitting an almost conformal Ricci soliton
`(V, λ, p)`, the Reeb covariant derivative inner product satisfies
`⟪∇_ξ V, ξ⟫ = λ - p / 2 - 2n - 1 / (2n + 1)`. -/
theorem covDeriv_ξ_inner_of_isAlmostConformalRicciSoliton
    {S : AlmostContactMetricStructure I M} {n : ℕ} (hS : S.IsSasakian)
    (hdim : Module.finrank ℝ E = 2 * n + 1) {V : Π x : M, TangentSpace I x}
    {lam p : M → ℝ} (hsol : IsAlmostConformalRicciSoliton I V lam p) (x : M) :
    inner ℝ (leviCivitaConnection I M V x (S.ξ x)) (S.ξ x) =
      lam x - p x / 2 - (2 * n : ℝ) - 1 / (2 * (n : ℝ) + 1) := by
  have hsol_x := hsol.soliton_eq x (S.ξ x) (S.ξ x)
  have hcomm : inner ℝ (S.ξ x) (leviCivitaConnection I M V x (S.ξ x)) =
      inner ℝ (leviCivitaConnection I M V x (S.ξ x)) (S.ξ x) := real_inner_comm _ _
  rw [lieDerivMetric_apply, hS.ricciTensor_ξ_of_finrank hdim x (S.ξ x), S.η_ξ, mul_one,
    S.inner_ξ_ξ, mul_one, hdim, hcomm] at hsol_x
  have hcast : ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
  have hdiv : (2 : ℝ) / (2 * (n : ℝ) + 1) = 2 * (1 / (2 * (n : ℝ) + 1)) := by ring
  rw [hcast, hdiv] at hsol_x
  linarith

/-- On a `(2n + 1)`-dimensional Sasakian manifold admitting an almost conformal gradient Ricci
soliton `(f, λ, p)`, the covariant derivative of `grad f` along `ξ` satisfies
`∇_ξ (∇f) = (λ - p / 2 - 2n - 1 / (2n + 1)) ξ`. -/
theorem covDeriv_mgradient_ξ
    {S : AlmostContactMetricStructure I M} {n : ℕ} (hS : S.IsSasakian)
    (hdim : Module.finrank ℝ E = 2 * n + 1) {f lam p : M → ℝ}
    (hsol : IsAlmostConformalGradientRicciSoliton I f lam p) (x : M) :
    leviCivitaConnection I M (mgradient I f) x (S.ξ x) =
      (lam x - p x / 2 - (2 * n : ℝ) - 1 / (2 * (n : ℝ) + 1)) • S.ξ x := by
  have hf2 : ContMDiffAt I 𝓘(ℝ) 2 f x := (hsol.contMDiff.of_le (by simp)).contMDiffAt
  apply ext_inner_right ℝ
  intro w
  have hsol_x := hsol.soliton_eq x w (S.ξ x)
  rw [hS.ricciTensor_ξ_of_finrank hdim x w, S.inner_ξ_right, hdim] at hsol_x
  have hcast : ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hsol_x
  have hhess : inner ℝ (leviCivitaConnection I M (mgradient I f) x (S.ξ x)) w =
      hessian I f x w (S.ξ x) := by
    rw [← hessian_def, hessian_symm x hf2]
  rw [hhess, real_inner_smul_left, S.inner_ξ_left]
  linarith

/-- On a `(2n + 1)`-dimensional Sasakian manifold admitting an almost conformal gradient Ricci
soliton `(f, λ, p)`, for every vector `y ∈ D_x = ker η_x` in the contact distribution,
`⟪∇f(x), y⟫ = y(p / 2 - λ)`. -/
theorem inner_mgradient_eq_mvfderiv_of_mem_contactDistribution
    {S : AlmostContactMetricStructure I M} {n : ℕ} (hS : S.IsSasakian)
    (hdim : Module.finrank ℝ E = 2 * n + 1) {f lam p : M → ℝ}
    (hsol : IsAlmostConformalGradientRicciSoliton I f lam p) (x : M)
    {y : TangentSpace I x} (hy : y ∈ ContactDistribution S x) :
    inner ℝ (mgradient I f x) y = mvfderiv I (fun z ↦ p z / 2 - lam z) x y := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  set cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht0 : cov.torsion = 0 := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  have ht : cov.IsTorsionFree := (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2 ht0
  have hp : ContMDiff I 𝓘(ℝ) ∞ p := hsol.contMDiff_pressure_of_sasakian hS
  have hgrad : CMDiff ∞ (T% (mgradient I f)) :=
    contMDiff_mgradient (by simpa using hsol.contMDiff)
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  have hf2 : ContMDiffAt I 𝓘(ℝ) 2 f x := (hsol.contMDiff.of_le (by simp)).contMDiffAt
  have hy_η : S.η x y = 0 := (mem_contactDistribution_iff S x y).mp hy
  have hy_ξ : inner ℝ (S.ξ x) y = 0 := by rw [S.inner_ξ_left, hy_η]
  let c : M → ℝ := fun z ↦ lam z - p z / 2 - (2 * n : ℝ) - 1 / (2 * (n : ℝ) + 1)
  have hp_half : ContMDiff I 𝓘(ℝ) ∞ (fun z ↦ p z / 2) :=
    (hp.mul (contMDiff_const (c := (2 : ℝ)⁻¹))).congr fun z ↦ by
      simp only [Pi.mul_apply]; ring
  have hc_smooth : ContMDiff I 𝓘(ℝ) ∞ c :=
    ((hsol.contMDiff_lam.sub hp_half).sub (contMDiff_const (c := (2 * n : ℝ)))).sub
      (contMDiff_const (c := 1 / (2 * (n : ℝ) + 1)))
  have hcd : MDiffAt c x := hc_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hξd : MDiffAt (T% S.ξ) x := S.mdifferentiableAt_ξ x
  have hgrad_ξ : (fun z ↦ cov (mgradient I f) z (S.ξ z)) = c • S.ξ := funext fun z ↦
    covDeriv_mgradient_ξ hS hdim hsol z
  -- Step 1: Express `⟪∇f, y⟫` via `R(∇f, ξ) ξ` and pair-interchange symmetry.
  have hR_start : inner ℝ (mgradient I f x) y =
      inner ℝ (cov.curvatureTensor x (S.ξ x) y (mgradient I f x)) (S.ξ x) := by
    have hRξ := hS.curvatureTensor_ξ x (mgradient I f x) (S.ξ x)
    have hinner_Rξ : inner ℝ (cov.curvatureTensor x (mgradient I f x) (S.ξ x) (S.ξ x)) y =
        inner ℝ (mgradient I f x) y := by
      rw [hRξ, S.η_ξ, one_smul, inner_sub_left, real_inner_smul_left, hy_ξ, mul_zero, sub_zero]
    rw [← hinner_Rξ]
    exact hmc.inner_curvatureTensor_swap_pairs ht0 x (mgradient I f x) (S.ξ x) (S.ξ x) y
  -- Step 2: Apply the Ricci identity `R(ξ, y)(∇f) = ∇²(∇f)(ξ, y) - ∇²(∇f)(y, ξ)`.
  have hricci := cov.secondCovariantDerivative_sub_swap_of_isTorsionFree cov ht hgrad x (S.ξ x) y
  rw [hR_start, ← hricci, inner_sub_left]
  -- Step 3: Show `⟪∇²(∇f)(ξ, y), ξ⟫ = 0` by third-derivative symmetry and `∇_ξ ξ = 0`.
  have hterm1 : inner ℝ (cov.secondCovariantDerivative cov (mgradient I f) x (S.ξ x) y) (S.ξ x) =
      0 := by
    rw [inner_secondCovariantDerivative_mgradient_comm hsol.contMDiff x (S.ξ x) y (S.ξ x)]
    change inner ℝ (cov.secondCovariantDerivative cov (mgradient I f) x (S.ξ x) (S.ξ x)) y = 0
    rw [cov.secondCovariantDerivative_apply cov hgrad x hξ (S.ξ x), hgrad_ξ,
      cov.isCovariantDerivativeOnUniv.leibniz hξd hcd]
    change inner ℝ (c x • cov S.ξ x (S.ξ x) +
        mvfderiv I c x (S.ξ x) • S.ξ x -
        cov (mgradient I f) x (cov S.ξ x (S.ξ x))) y = 0
    dsimp only [cov]
    rw [hS.covDeriv_ξ x (S.ξ x), S.φ_ξ, neg_zero, smul_zero, zero_add, map_zero, sub_zero,
      real_inner_smul_left, hy_ξ, mul_zero]
  -- Step 4: Compute `⟪∇²(∇f)(y, ξ), ξ⟫ = mvfderiv I c x y`.
  have hterm2 : inner ℝ (cov.secondCovariantDerivative cov (mgradient I f) x y (S.ξ x)) (S.ξ x) =
      mvfderiv I c x y := by
    rw [cov.secondCovariantDerivative_apply cov hgrad x hξ y, hgrad_ξ,
      cov.isCovariantDerivativeOnUniv.leibniz hξd hcd]
    change inner ℝ (c x • cov S.ξ x y +
        mvfderiv I c x y • S.ξ x -
        cov (mgradient I f) x (cov S.ξ x y)) (S.ξ x) = _
    have hperp : inner ℝ (cov (mgradient I f) x (cov S.ξ x y)) (S.ξ x) = 0 := by
      rw [← hessian_def, hessian_symm x hf2, hessian_def]
      change inner ℝ (cov (mgradient I f) x (S.ξ x)) (cov S.ξ x y) = 0
      rw [covDeriv_mgradient_ξ hS hdim hsol x]
      dsimp only [cov]
      rw [hS.covDeriv_ξ x y, real_inner_smul_left, S.inner_ξ_left, map_neg, S.η_φ, neg_zero,
        mul_zero]
    rw [inner_sub_left, hperp, sub_zero, inner_add_left]
    dsimp only [cov]
    rw [hS.covDeriv_ξ x y, real_inner_smul_left, inner_neg_left, S.inner_ξ_right, S.η_φ, neg_zero,
      mul_zero, zero_add, real_inner_smul_left, S.inner_ξ_ξ, mul_one]
  -- Step 5: Identify `-mvfderiv I c x y = mvfderiv I (fun z ↦ p z / 2 - lam z) x y`.
  have hc_eq : c =
      (-(fun z ↦ p z / 2 - lam z)) - (fun _ : M ↦ (2 * n : ℝ) + 1 / (2 * (n : ℝ) + 1)) := by
    ext z; simp only [Pi.sub_apply, Pi.neg_apply, c]; ring
  have hg_diff : MDiffAt (fun z ↦ p z / 2 - lam z) x :=
    (hp_half.sub hsol.contMDiff_lam).contMDiffAt.mdifferentiableAt (by simp)
  have hderiv_c : mvfderiv I c x y = -mvfderiv I (fun z ↦ p z / 2 - lam z) x y := by
    rw [hc_eq, mvfderiv_sub (g := -(fun z ↦ p z / 2 - lam z)) hg_diff.neg mdifferentiableAt_const,
      sub_apply, mvfderiv_const, zero_apply, sub_zero,
      mvfderiv_neg (g := fun z ↦ p z / 2 - lam z), neg_apply]
  rw [hterm1, hterm2, zero_sub, hderiv_c, neg_neg]

/-- On a nonempty Sasakian manifold of dimension `2n + 1` with `1 ≤ n`, the condition
`λ = p / 2` is impossible for any almost conformal gradient Ricci soliton. -/
theorem exists_ne_half_pressure_of_finrank [Nonempty M]
    {S : AlmostContactMetricStructure I M} {n : ℕ} (hn : 1 ≤ n) (hS : S.IsSasakian)
    (hdim : Module.finrank ℝ E = 2 * n + 1) {f lam p : M → ℝ}
    (hsol : IsAlmostConformalGradientRicciSoliton I f lam p) :
    ¬ ∀ x : M, lam x = p x / 2 := by
  intro hlam
  have hD : ∀ (x : M) (u : TangentSpace I x), u ∈ ContactDistribution S x →
      mvfderiv I f x u = 0 := by
    intro x u hu
    have hdiff_zero : (fun z ↦ p z / 2 - lam z) = fun _ ↦ (0 : ℝ) := by
      ext z; linarith [hlam z]
    rw [← inner_mgradient,
      inner_mgradient_eq_mvfderiv_of_mem_contactDistribution hS hdim hsol x hu,
      hdiff_zero, mvfderiv_const, zero_apply]
  have hmf : ∀ x : M, mfderiv I 𝓘(ℝ) f x = 0 :=
    mfderiv_eq_zero_of_mvfderiv_eq_zero_on_contactDistribution hn hdim hS.1 hsol.contMDiff hD
  have hgrad0 : mgradient I f = 0 := by
    ext x
    rw [Pi.zero_apply, mgradient_eq_zero_iff]
    ext v
    change mfderiv I 𝓘(ℝ) f x v = 0
    rw [hmf x, zero_apply]
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hcov0 : leviCivitaConnection I M (mgradient I f) x₀ (S.ξ x₀) = 0 := by
    rw [hgrad0, (leviCivitaConnection I M).isCovariantDerivativeOnUniv.zero (Set.mem_univ x₀),
      zero_apply]
  have hcov_xi := covDeriv_mgradient_ξ hS hdim hsol x₀
  rw [hcov0] at hcov_xi
  have hinner := congrArg (fun v ↦ inner ℝ v (S.ξ x₀)) hcov_xi.symm
  rw [real_inner_smul_left, S.inner_ξ_ξ, mul_one, inner_zero_left, hlam x₀] at hinner
  have hpos1 : (0 : ℝ) < 1 / (2 * (n : ℝ) + 1) := by positivity
  have hpos2 : (0 : ℝ) ≤ (2 * n : ℝ) := by positivity
  linarith

/-- On a `(2n + 1)`-dimensional Sasakian manifold with `1 ≤ n` admitting an almost conformal
gradient Ricci soliton `(f, λ, p)` with `λ = p / 2 + 2n + 1 / (2n + 1)`, the differential
`df` vanishes everywhere. -/
theorem mfderiv_potential_eq_zero_of_finrank
    {S : AlmostContactMetricStructure I M} {n : ℕ} (hn : 1 ≤ n) (hS : S.IsSasakian)
    (hdim : Module.finrank ℝ E = 2 * n + 1) {f lam p : M → ℝ}
    (hsol : IsAlmostConformalGradientRicciSoliton I f lam p)
    (hlam : ∀ x : M, lam x = p x / 2 + (2 * n : ℝ) + 1 / (2 * (n : ℝ) + 1)) (x : M) :
    mfderiv I 𝓘(ℝ) f x = 0 := by
  have hdiff_const : (fun z ↦ p z / 2 - lam z) =
      fun _ ↦ -((2 * n : ℝ) + 1 / (2 * (n : ℝ) + 1)) := by
    ext z; linarith [hlam z]
  have hD : ∀ (z : M) (u : TangentSpace I z), u ∈ ContactDistribution S z →
      mvfderiv I f z u = 0 := by
    intro z u hu
    rw [← inner_mgradient,
      inner_mgradient_eq_mvfderiv_of_mem_contactDistribution hS hdim hsol z hu,
      hdiff_const, mvfderiv_const, zero_apply]
  exact mfderiv_eq_zero_of_mvfderiv_eq_zero_on_contactDistribution hn hdim hS.1 hsol.contMDiff hD x

/-- On a preconnected `(2n + 1)`-dimensional Sasakian manifold with `1 ≤ n` admitting an almost
conformal gradient Ricci soliton `(f, λ, p)`, the potential function `f` is constant if and only
if `λ = p / 2 + 2n + 1 / (2n + 1)` everywhere. -/
theorem const_potential_iff_of_finrank [PreconnectedSpace M]
    {S : AlmostContactMetricStructure I M} {n : ℕ} (hn : 1 ≤ n) (hS : S.IsSasakian)
    (hdim : Module.finrank ℝ E = 2 * n + 1) {f lam p : M → ℝ}
    (hsol : IsAlmostConformalGradientRicciSoliton I f lam p) :
    (∀ x y : M, f x = f y) ↔
      ∀ x : M, lam x = p x / 2 + (2 * n : ℝ) + 1 / (2 * (n : ℝ) + 1) := by
  constructor
  · intro hconst x
    have hf_const : f = fun _ ↦ f x := funext fun y ↦ hconst y x
    have hgrad0 : mgradient I f = 0 := by rw [hf_const, mgradient_const]
    have hcov0 : leviCivitaConnection I M (mgradient I f) x (S.ξ x) = 0 := by
      rw [hgrad0, (leviCivitaConnection I M).isCovariantDerivativeOnUniv.zero (Set.mem_univ x),
        zero_apply]
    have hcov_xi := covDeriv_mgradient_ξ hS hdim hsol x
    rw [hcov0] at hcov_xi
    have hinner := congrArg (fun v ↦ inner ℝ v (S.ξ x)) hcov_xi.symm
    rw [real_inner_smul_left, S.inner_ξ_ξ, mul_one, inner_zero_left] at hinner
    linarith
  · intro hlam
    exact eq_const_of_mvfderiv_eq_zero_on_contactDistribution hn hdim hS.1 hsol.contMDiff
      fun z u _ ↦ by
        change mfderiv I 𝓘(ℝ) f z u = 0
        rw [mfderiv_potential_eq_zero_of_finrank hn hS hdim hsol hlam z, zero_apply]

/-- On a `(2n + 1)`-dimensional Sasakian manifold with `1 ≤ n` admitting an almost conformal
gradient Ricci soliton `(f, λ, p)` (without connectedness assumptions), `df = 0` everywhere if and
only if `λ = p / 2 + 2n + 1 / (2n + 1)` everywhere. -/
theorem mfderiv_potential_eq_zero_iff_of_finrank
    {S : AlmostContactMetricStructure I M} {n : ℕ} (hn : 1 ≤ n) (hS : S.IsSasakian)
    (hdim : Module.finrank ℝ E = 2 * n + 1) {f lam p : M → ℝ}
    (hsol : IsAlmostConformalGradientRicciSoliton I f lam p) :
    (∀ x : M, mfderiv I 𝓘(ℝ) f x = 0) ↔
      ∀ x : M, lam x = p x / 2 + (2 * n : ℝ) + 1 / (2 * (n : ℝ) + 1) := by
  constructor
  · intro hmf x
    have hgrad0 : mgradient I f = 0 := by
      ext y
      rw [Pi.zero_apply, mgradient_eq_zero_iff]
      ext v
      change mfderiv I 𝓘(ℝ) f y v = 0
      rw [hmf y, zero_apply]
    have hcov0 : leviCivitaConnection I M (mgradient I f) x (S.ξ x) = 0 := by
      rw [hgrad0, (leviCivitaConnection I M).isCovariantDerivativeOnUniv.zero (Set.mem_univ x),
        zero_apply]
    have hcov_xi := covDeriv_mgradient_ξ hS hdim hsol x
    rw [hcov0] at hcov_xi
    have hinner := congrArg (fun v ↦ inner ℝ v (S.ξ x)) hcov_xi.symm
    rw [real_inner_smul_left, S.inner_ξ_ξ, mul_one, inner_zero_left] at hinner
    linarith
  · exact mfderiv_potential_eq_zero_of_finrank hn hS hdim hsol

end PotentialCharacterization

end Papers.arxiv_2104_04801
