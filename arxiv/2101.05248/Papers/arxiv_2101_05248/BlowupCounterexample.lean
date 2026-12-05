module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Lampros Flokas, Emmanouil-Vasileios Vlatakis-Gkaragkounis,
and Georgios Piliouras, "Solving Min-Max Optimization with Hidden Structure via
Gradient Descent Ascent", arXiv:2101.05248 (arXiv:2101.05248v1),
https://arxiv.org/abs/2101.05248. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2101_05248.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Calculus.Gradient

/-!
# Finite-Time Blowup Counterexamples Without Complete Gradient Flows

Rigorous finite-time blowup counterexamples demonstrating that the gradient-flow completeness
hypothesis (`HasCompleteGradFlow`) cannot be omitted from the time-reparametrization lemma
(Lemma 1), the reparametrization theorem (Theorem 1), or global GDA convergence (Theorem 5,
Corollary 1) under the paper's standing `C^2` regularity assumptions.

## Main declarations

* **Riccati cubic potential (`k(x) = x ^ 3 / 3`)**:
  `cubicPotential`, `contDiff_cubicPotential`, `gradient_cubicPotential`,
  `cubicPotential_ode_time_le_one`, `not_hasCompleteGradFlow_cubicPotential`,
  `blowup_lemma_reparam_incomplete`.
* **Double-exponential hidden bilinear game (`f(θ) = exp (exp θ) - exp 1`, `g(φ) = φ`,
  `L(x, y) = x * y`)**:
  `doubleExpAct`, `contDiff_doubleExpAct`, `gradient_doubleExpAct`,
  `doubleExpHiddenGame`, `not_hasCompleteGradFlow_doubleExpAct`,
  `doubleExpHiddenGame_gda_time_le_one`,
  `blowup_gda_hidden_bilinear_incomplete`.

## Source correspondence

Anchored to `arXiv:2101.05248v1`:

* Lemma 1 (`contents/theorems/lemma_reparam.tex`):
  `blowup_lemma_reparam_incomplete`.
* GDA dynamics and Theorem 1 (`contents/preliminaries.tex`,
  `contents/theorems/th_reparam.tex`):
  `blowup_gda_hidden_bilinear_incomplete`.

## Formalization notes

Documents the omitted global-existence / gradient-flow completeness assumption in `lemma_reparam`
and `theorem_reparametrization` for `Papers/arxiv-2101.05248/README.md` (`## Formalization Notes`).
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2101_05248

private lemma hasGradientAt_single_zero {φ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 1)} {φ' : ℝ}
    (hφ : HasDerivAt φ φ' (x 0)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0))
      (EuclideanSpace.single 0 φ') x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).toContinuousLinearMap x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  have hcomp := hφ.hasFDerivAt.comp x hp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, EuclideanSpace.inner_single_left,
    RCLike.conj_to_real]
  change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0 v) * φ' = φ' * v 0
  rw [PiLp.proj_apply, mul_comm]

private lemma const_of_hasDerivWithinAt_zero_Ico {T : ℝ} {ψ : ℝ → ℝ}
    (hψ : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt ψ 0 (Set.Ico 0 T) t)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) : ψ t = ψ 0 := by
  have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hmono : MonotoneOn ψ (Set.Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun s hs ↦ ((hψ s (hsub hs)).mono hsub).continuousWithinAt)
      (fun s hs ↦ (hψ s (hsub (interior_subset hs))).mono (interior_subset.trans hsub))
      (fun _ _ ↦ le_rfl)
  have hanti : AntitoneOn ψ (Set.Icc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun s hs ↦ ((hψ s (hsub hs)).mono hsub).continuousWithinAt)
      (fun s hs ↦ (hψ s (hsub (interior_subset hs))).mono (interior_subset.trans hsub))
      (fun _ _ ↦ le_rfl)
  exact le_antisymm (hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1)
    (hmono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1)

/-! ### 1. Incomplete Gradient Flow for `k(x) = x ^ 3 / 3` -/

section CubicPotentialBlowup

/-- Smooth (`C^∞`) cubic scalar potential `k(x) = (x 0) ^ 3 / 3` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def cubicPotential (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (x 0) ^ 3 / 3

/-- Defining equality for `cubicPotential`. -/
theorem cubicPotential_def (x : EuclideanSpace ℝ (Fin 1)) :
    cubicPotential x = (x 0) ^ 3 / 3 := by
  unfold cubicPotential
  rfl

/-- Evaluation formula for `cubicPotential`. -/
@[simp, grind =]
theorem cubicPotential_apply (x : EuclideanSpace ℝ (Fin 1)) :
    cubicPotential x = (x 0) ^ 3 / 3 := by
  unfold cubicPotential
  rfl

/-- `cubicPotential` is `C^n` for every order `n` (in particular `C^2`). -/
theorem contDiff_cubicPotential {n : WithTop ℕ∞} : ContDiff ℝ n cubicPotential :=
  ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).contDiff.pow 3).div_const 3

/-- Gradient of `cubicPotential` at `x` is `EuclideanSpace.single 0 ((x 0) ^ 2)`. -/
@[simp, grind =]
theorem gradient_cubicPotential (x : EuclideanSpace ℝ (Fin 1)) :
    gradient cubicPotential x = EuclideanSpace.single 0 ((x 0) ^ 2) := by
  have hd : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) ((x 0) ^ 2) (x 0) := by
    have h1 := (hasDerivAt_pow 3 (x 0)).div_const 3
    refine h1.congr_deriv ?_
    norm_num
  exact (hasGradientAt_single_zero hd).gradient

/-- Any half-open forward solution of `x' = gradient cubicPotential x` starting at
`x₀ = EuclideanSpace.single 0 1` on `[0, T)` with `0 < T` satisfies `T ≤ 1`. -/
theorem cubicPotential_ode_time_le_one {T : ℝ} (hT : 0 < T)
    {x : ℝ → EuclideanSpace ℝ (Fin 1)} (hx0 : x 0 = EuclideanSpace.single 0 1)
    (hx : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt x (gradient cubicPotential (x t)) (Set.Ico 0 T) t) :
    T ≤ 1 := by
  let u : ℝ → ℝ := fun t ↦ x t 0
  have hu0 : u 0 = 1 := by simp [u, hx0]
  have hu_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt u ((u t) ^ 2) (Set.Ico 0 T) t := by
    intro t ht
    have hp := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivWithinAt
      t (hx t ht)
    simpa [u, Function.comp_def, gradient_cubicPotential] using hp
  have hu_mono : MonotoneOn u (Set.Ico 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T)
      (fun t ht ↦ (hu_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (hu_deriv t (interior_subset ht)).mono interior_subset)
      (fun t _ ↦ sq_nonneg (u t))
  have hu_ge_one : ∀ t ∈ Set.Ico 0 T, 1 ≤ u t := fun t ht ↦ by
    rw [← hu0]
    exact hu_mono ⟨le_rfl, hT⟩ ht ht.1
  have hu_pos : ∀ t ∈ Set.Ico 0 T, 0 < u t := fun t ht ↦ lt_of_lt_of_le zero_lt_one (hu_ge_one t ht)
  let ψ : ℝ → ℝ := fun t ↦ t + (u t)⁻¹
  have hψ_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt ψ 0 (Set.Ico 0 T) t := by
    intro t ht
    have hne : u t ≠ 0 := (hu_pos t ht).ne'
    have hinv := (hu_deriv t ht).inv hne
    have hadd := (hasDerivAt_id' t).hasDerivWithinAt.add hinv
    refine hadd.congr_deriv ?_
    field_simp [hne]
    ring
  have hψ_const : ∀ t ∈ Set.Ico 0 T, ψ t = ψ 0 := fun t ht ↦
    const_of_hasDerivWithinAt_zero_Ico hψ_deriv ht
  have hlt : ∀ t ∈ Set.Ico 0 T, t < 1 := fun t ht ↦ by
    have heq := hψ_const t ht
    dsimp only [ψ] at heq
    rw [zero_add, hu0, inv_one] at heq
    have hpos_inv : 0 < (u t)⁻¹ := inv_pos.mpr (hu_pos t ht)
    linarith
  by_contra hgt
  have h1_mem : (1 : ℝ) ∈ Set.Ico 0 T := ⟨zero_le_one, not_le.mp hgt⟩
  exact lt_irrefl (1 : ℝ) (hlt 1 h1_mem)

/-- `cubicPotential` is `C^∞` yet fails `HasCompleteGradFlow`. -/
theorem not_hasCompleteGradFlow_cubicPotential : ¬ HasCompleteGradFlow cubicPotential := by
  intro hflow
  obtain ⟨γ, hγ0, hγd⟩ := hflow (EuclideanSpace.single 0 1)
  have hle := cubicPotential_ode_time_le_one (T := 2) zero_lt_two hγ0
    fun t _ ↦ (hγd t).hasDerivWithinAt
  linarith

/-- **Finite-time blowup counterexample to unguarded `lemma_reparametrization`**: even for a
`C^∞` potential `k` and constant positive speed `h(t) = 1`, neither the gradient-flow system
`Σ₁` nor the time-rescaled system `Σ₂` admits a global forward solution on `[0, ∞)` from
`x₀ = EuclideanSpace.single 0 1`. -/
theorem blowup_lemma_reparam_incomplete :
    ContDiff ℝ 2 cubicPotential ∧
    ¬ HasCompleteGradFlow cubicPotential ∧
    (∀ T > (0 : ℝ), ∀ x : ℝ → EuclideanSpace ℝ (Fin 1),
      x 0 = EuclideanSpace.single 0 1 →
      (∀ t ∈ Set.Ico 0 T,
        HasDerivWithinAt x (gradient cubicPotential (x t)) (Set.Ico 0 T) t) →
      T ≤ 1) ∧
    (¬ ∃ z : ℝ → EuclideanSpace ℝ (Fin 1),
      ODE.IsGlobalForwardODESol (fun y ↦ (1 : ℝ) • gradient cubicPotential y) Set.univ
        (EuclideanSpace.single 0 1) z) := by
  refine ⟨contDiff_cubicPotential, not_hasCompleteGradFlow_cubicPotential,
    fun T hT x hx0 hx ↦ cubicPotential_ode_time_le_one hT hx0 hx, ?_⟩
  rintro ⟨z, hz⟩
  have hle := cubicPotential_ode_time_le_one (T := 2) zero_lt_two hz.apply_zero fun t ht ↦ by
    have hd := (hz.hasDerivWithinAt ht.1).mono (s := Set.Ico (0 : ℝ) 2) (fun _ h ↦ h.1)
    simpa only [one_smul] using hd
  linarith

end CubicPotentialBlowup

/-! ### 2. Finite-Time GDA Blowup in a `C^∞` Hidden Bilinear Game -/

section HiddenBilinearBlowup

/-- Double-exponential `C^∞` activation `f(θ) = exp (exp (θ 0)) - exp 1` on
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def doubleExpAct (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.exp (Real.exp (x 0)) - Real.exp 1

/-- Defining equality for `doubleExpAct`. -/
theorem doubleExpAct_def (x : EuclideanSpace ℝ (Fin 1)) :
    doubleExpAct x = Real.exp (Real.exp (x 0)) - Real.exp 1 := by
  unfold doubleExpAct
  rfl

/-- Evaluation formula for `doubleExpAct`. -/
@[simp, grind =]
theorem doubleExpAct_apply (x : EuclideanSpace ℝ (Fin 1)) :
    doubleExpAct x = Real.exp (Real.exp (x 0)) - Real.exp 1 := by
  unfold doubleExpAct
  rfl

/-- `doubleExpAct` is `C^n` for every order `n` (in particular `C^2`). -/
theorem contDiff_doubleExpAct {n : WithTop ℕ∞} : ContDiff ℝ n doubleExpAct :=
  (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).contDiff.exp).exp).sub contDiff_const

/-- Gradient of `doubleExpAct` at `x` is
`EuclideanSpace.single 0 (Real.exp (x 0) * Real.exp (Real.exp (x 0)))`. -/
@[simp, grind =]
theorem gradient_doubleExpAct (x : EuclideanSpace ℝ (Fin 1)) :
    gradient doubleExpAct x =
      EuclideanSpace.single 0 (Real.exp (x 0) * Real.exp (Real.exp (x 0))) := by
  have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (Real.exp u) - Real.exp 1)
      (Real.exp (x 0) * Real.exp (Real.exp (x 0))) (x 0) := by
    have h1 := ((Real.hasDerivAt_exp (x 0)).exp).sub_const (Real.exp 1)
    refine h1.congr_deriv ?_
    ring
  exact (hasGradientAt_single_zero hd).gradient

/-- Every point of `EuclideanSpace ℝ (Fin 1)` is non-stationary for `doubleExpAct`. -/
theorem gradient_doubleExpAct_ne_zero (x : EuclideanSpace ℝ (Fin 1)) :
    gradient doubleExpAct x ≠ 0 := by
  intro hzero
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hzero
  simp only [gradient_doubleExpAct, PiLp.single_eq_same, PiLp.zero_apply] at h0
  exact mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _) h0

/-- Concrete `C^∞` hidden bilinear game with `f(θ) = exp (exp (θ 0)) - exp 1`, `g(φ) = φ 0`,
and `L(x, y) = x 0 * y 0`. -/
noncomputable def doubleExpHiddenGame :
    HiddenGame 1 1 (fun _ ↦ 1) (fun _ ↦ 1) where
  f _ := doubleExpAct
  g _ := coordZero
  L := bilinearPayoff (1 : Matrix (Fin 1) (Fin 1) ℝ)
  fContDiff _ := contDiff_doubleExpAct
  gContDiff _ := contDiff_coordZero
  LContDiff := contDiff_bilinearPayoff (1 : Matrix (Fin 1) (Fin 1) ℝ)
  LConvexConcave := isConvexConcave_bilinearPayoff (1 : Matrix (Fin 1) (Fin 1) ℝ)

@[simp, grind =]
theorem doubleExpHiddenGame_f (i : Fin 1) :
    doubleExpHiddenGame.f i = doubleExpAct := by
  unfold doubleExpHiddenGame
  rfl

@[simp, grind =]
theorem doubleExpHiddenGame_g (j : Fin 1) :
    doubleExpHiddenGame.g j = coordZero := by
  unfold doubleExpHiddenGame
  rfl

@[simp, grind =]
theorem doubleExpHiddenGame_L (x y : EuclideanSpace ℝ (Fin 1)) :
    doubleExpHiddenGame.L x y = x 0 * y 0 := by
  change bilinearPayoff (1 : Matrix (Fin 1) (Fin 1) ℝ) x y = x 0 * y 0
  simp [bilinearPayoff_apply, dotProduct, Matrix.mulVec]

/-- `(0, 0)` is a von Neumann solution of `doubleExpHiddenGame.L` and `(0, φ₀)` already evaluates
to `(0, φ₀ 0)`. -/
theorem zero_mem_vonNeumannSolutions_doubleExpHiddenGame :
    ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))) ∈
      vonNeumannSolutions doubleExpHiddenGame.L := by
  intro x y
  simp [doubleExpHiddenGame_L]

/-- `doubleExpAct` fails `HasCompleteGradFlow` because its gradient flow blows up in finite time. -/
theorem not_hasCompleteGradFlow_doubleExpAct : ¬ HasCompleteGradFlow doubleExpAct := by
  intro hflow
  obtain ⟨γ, hγ0, hγd⟩ := hflow 0
  let u : ℝ → ℝ := fun t ↦ γ t 0
  have hu0 : u 0 = 0 := by simp [u, hγ0]
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (Real.exp (u t) * Real.exp (Real.exp (u t))) t := by
    intro t
    have hp := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t (hγd t)
    simpa [u, Function.comp_def, gradient_doubleExpAct] using hp
  let φ : ℝ → ℝ := fun t ↦ t + Real.exp (-u t)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (1 - Real.exp (Real.exp (u t))) t := by
    intro t
    have hexp := ((hu_deriv t).neg).exp
    have hadd := (hasDerivAt_id' t).add hexp
    refine hadd.congr_deriv ?_
    have hmul : Real.exp (-u t) * Real.exp (u t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc 1 + Real.exp (-u t) * -(Real.exp (u t) * Real.exp (Real.exp (u t)))
        = 1 - (Real.exp (-u t) * Real.exp (u t)) * Real.exp (Real.exp (u t)) := by ring
      _ = 1 - 1 * Real.exp (Real.exp (u t)) := by rw [hmul]
      _ = 1 - Real.exp (Real.exp (u t)) := by ring
  have hφ_anti : Antitone φ := by
    refine antitone_of_deriv_nonpos (fun t ↦ (hφ_deriv t).differentiableAt) fun t ↦ ?_
    rw [(hφ_deriv t).deriv]
    have hexp_ge : 1 ≤ Real.exp (Real.exp (u t)) :=
      Real.one_le_exp (Real.exp_pos (u t)).le
    linarith
  have h1 : φ 1 ≤ φ 0 := hφ_anti zero_le_one
  dsimp only [φ] at h1
  rw [zero_add, hu0, neg_zero, Real.exp_zero] at h1
  linarith [Real.exp_pos (-u 1)]

/-- Every half-open forward GDA solution `(θ, φ)` of `doubleExpHiddenGame` on `[0, T)` (`T > 0`)
starting at `(0, EuclideanSpace.single 0 (-2))` satisfies `T ≤ 1`. -/
theorem doubleExpHiddenGame_gda_time_le_one {T : ℝ} (hT : 0 < T)
    {θ : ℝ → MinParam (fun _ : Fin 1 ↦ 1)} {φ : ℝ → MaxParam (fun _ : Fin 1 ↦ 1)}
    (hsol : ODE.IsForwardODESolIco doubleExpHiddenGame.gdaVec Set.univ
      (0, WithLp.toLp 2 (fun _ : Fin 1 ↦ EuclideanSpace.single 0 (-2)))
      T (fun t ↦ (θ t, φ t))) :
    T ≤ 1 := by
  let u : ℝ → ℝ := fun t ↦ θ t 0 0
  let v : ℝ → ℝ := fun t ↦ φ t 0 0
  have hu0 : u 0 = 0 := by
    have h0 := congrArg (fun p : MinParam (fun _ : Fin 1 ↦ 1) × MaxParam (fun _ : Fin 1 ↦ 1) ↦
      p.1 0 0) hsol.apply_zero
    simpa [u] using h0
  have hv0 : v 0 = -2 := by
    have h0 := congrArg (fun p : MinParam (fun _ : Fin 1 ↦ 1) × MaxParam (fun _ : Fin 1 ↦ 1) ↦
      p.2 0 0) hsol.apply_zero
    simpa [v] using h0
  have hpartMin : ∀ x y : EuclideanSpace ℝ (Fin 1),
      partialMin doubleExpHiddenGame.L x y 0 = y 0 := fun x y ↦ by
    rw [partialMin_apply]
    have hd : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ doubleExpHiddenGame.L z y)
        (EuclideanSpace.single 0 (y 0)) x := by
      have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ doubleExpHiddenGame.L z y) =
          fun z ↦ z 0 * y 0 := funext fun z ↦ doubleExpHiddenGame_L z y
      rw [heq]
      have h1 : HasDerivAt (fun r : ℝ ↦ r * y 0) (y 0) (x 0) := by
        simpa only [one_mul] using (hasDerivAt_id' (x 0)).mul_const (y 0)
      exact hasGradientAt_single_zero h1
    rw [hd.gradient, PiLp.single_eq_same]
  have hpartMax : ∀ x y : EuclideanSpace ℝ (Fin 1),
      partialMax doubleExpHiddenGame.L x y 0 = x 0 := fun x y ↦ by
    rw [partialMax_apply]
    have hd : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ doubleExpHiddenGame.L x z)
        (EuclideanSpace.single 0 (x 0)) y := by
      have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ doubleExpHiddenGame.L x z) =
          fun z ↦ x 0 * z 0 := funext fun z ↦ doubleExpHiddenGame_L x z
      rw [heq]
      have h1 : HasDerivAt (fun r : ℝ ↦ x 0 * r) (x 0) (y 0) := by
        simpa only [mul_one] using (hasDerivAt_id' (y 0)).const_mul (x 0)
      exact hasGradientAt_single_zero h1
    rw [hd.gradient, PiLp.single_eq_same]
  have hu_deriv : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt u (-v t * (Real.exp (u t) * Real.exp (Real.exp (u t))))
        (Set.Ico 0 T) t := fun t ht ↦ by
    have hd_min := (doubleExpHiddenGame.hasDerivWithinAt_gdaVec_iff.mp
      (hsol.hasDerivWithinAt ht)).1 0
    have hp := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivWithinAt t
      hd_min
    refine hp.congr_deriv ?_
    simp only [PiLp.proj_apply, HiddenGame.gdaMinVec_apply, PiLp.smul_apply, smul_eq_mul,
      doubleExpHiddenGame_f, gradient_doubleExpAct, PiLp.single_eq_same, hpartMin,
      HiddenGame.evalMax_apply, doubleExpHiddenGame_g, coordZero_apply, v, u]
  have hv_deriv : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt v (Real.exp (Real.exp (u t)) - Real.exp 1) (Set.Ico 0 T) t := fun t ht ↦ by
    have hd_max := (doubleExpHiddenGame.hasDerivWithinAt_gdaVec_iff.mp
      (hsol.hasDerivWithinAt ht)).2 0
    have hp := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivWithinAt t
      hd_max
    refine hp.congr_deriv ?_
    simp only [PiLp.proj_apply, HiddenGame.gdaMaxVec_apply, PiLp.smul_apply, smul_eq_mul,
      doubleExpHiddenGame_g, gradient_coordZero, PiLp.single_eq_same, hpartMax, mul_one,
      HiddenGame.evalMin_apply, doubleExpHiddenGame_f, doubleExpAct_apply, u]
  let W : ℝ → ℝ := fun t ↦ (v t) ^ 2 / 2 - Real.exp (-u t)
  have hW_deriv : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt W (-Real.exp 1 * v t) (Set.Ico 0 T) t := fun t ht ↦ by
    have hv2 := ((hv_deriv t ht).pow 2).div_const 2
    have hexp := ((hu_deriv t ht).neg).exp
    refine (hv2.sub hexp).congr_deriv ?_
    have hmul : Real.exp (-u t) * Real.exp (u t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    change (2 * v t * (Real.exp (Real.exp (u t)) - Real.exp 1) / 2 -
      Real.exp (-u t) * -(-v t * (Real.exp (u t) * Real.exp (Real.exp (u t))))) =
      -Real.exp 1 * v t
    calc 2 * v t * (Real.exp (Real.exp (u t)) - Real.exp 1) / 2 -
          Real.exp (-u t) * -(-v t * (Real.exp (u t) * Real.exp (Real.exp (u t))))
        = v t * Real.exp (Real.exp (u t)) -
            v t * (Real.exp (-u t) * Real.exp (u t)) * Real.exp (Real.exp (u t)) -
            Real.exp 1 * v t := by ring
      _ = v t * Real.exp (Real.exp (u t)) - v t * 1 * Real.exp (Real.exp (u t)) -
            Real.exp 1 * v t := by rw [hmul]
      _ = -Real.exp 1 * v t := by ring
  have hv_neg : ∀ t ∈ Set.Ico 0 T, v t < 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₀, ht₀, hv_ge⟩ := hnot
    let S : Set ℝ := {t ∈ Set.Icc 0 t₀ | 0 ≤ v t}
    have hv_cont : ContinuousOn v (Set.Icc 0 t₀) := fun s hs ↦
      (hv_deriv s ⟨hs.1, hs.2.trans_lt ht₀.2⟩).continuousWithinAt.mono
        fun r hr ↦ ⟨hr.1, hr.2.trans_lt ht₀.2⟩
    have hS_closed : IsClosed S :=
      hv_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
    have ht₀_S : t₀ ∈ S := ⟨⟨ht₀.1, le_rfl⟩, hv_ge⟩
    let tStar := sInf S
    have htStar_S : tStar ∈ S := hS_closed.csInf_mem ⟨t₀, ht₀_S⟩ hS_bdd
    have htStar_pos : 0 < tStar := lt_of_le_of_ne htStar_S.1.1 fun h0 ↦ by
      have hv0_ge : 0 ≤ v 0 := h0 ▸ htStar_S.2
      linarith [hv0]
    have hvt_nonpos : ∀ s ∈ Set.Icc 0 tStar, v s ≤ 0 := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt_s
      · by_contra hgt
        have hcont_left : ContinuousWithinAt v (Set.Ico 0 tStar) tStar :=
          (hv_cont tStar htStar_S.1).mono fun r hr ↦ ⟨hr.1, hr.2.le.trans htStar_S.1.2⟩
        have hpos_v : ∀ r ∈ Set.Ico 0 tStar, ¬ (0 ≤ v r) := fun r hr hvr ↦
          not_le_of_gt hr.2 (csInf_le hS_bdd ⟨⟨hr.1, hr.2.le.trans htStar_S.1.2⟩, hvr⟩)
        have : (𝓝[Set.Ico 0 tStar] tStar).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT htStar_pos]; infer_instance
        have hle0 : v tStar ≤ 0 := le_of_tendsto hcont_left
          (eventually_nhdsWithin_of_forall fun r hr ↦ (not_le.mp (hpos_v r hr)).le)
        linarith
      · by_contra hgt
        exact not_le_of_gt hlt_s
          (csInf_le hS_bdd ⟨⟨hs.1, hlt_s.le.trans htStar_S.1.2⟩, (not_le.mp hgt).le⟩)
    have hsub : Set.Icc 0 tStar ⊆ Set.Ico 0 T := fun s hs ↦
      ⟨hs.1, hs.2.trans_lt (htStar_S.1.2.trans_lt ht₀.2)⟩
    have hW_mono : MonotoneOn W (Set.Icc 0 tStar) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 tStar)
        (fun s hs ↦ ((hW_deriv s (hsub hs)).mono hsub).continuousWithinAt)
        (fun s hs ↦ (hW_deriv s (hsub (interior_subset hs))).mono (interior_subset.trans hsub))
        (fun s hs ↦ ?_)
      have hvs := hvt_nonpos s (interior_subset hs)
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Real.exp_pos 1).le) hvs
    have hW_ge : W 0 ≤ W tStar := hW_mono ⟨le_rfl, htStar_pos.le⟩ ⟨htStar_pos.le, le_rfl⟩
      htStar_pos.le
    have hW0 : W 0 = 1 := by
      dsimp only [W]
      rw [hv0, hu0, neg_zero, Real.exp_zero]
      norm_num
    have hvt_zero : v tStar = 0 := le_antisymm (hvt_nonpos tStar ⟨htStar_pos.le, le_rfl⟩) htStar_S.2
    have hW_lt : W tStar < 0 := by
      dsimp only [W]
      rw [hvt_zero]
      linarith [Real.exp_pos (-u tStar)]
    linarith
  have hW_mono : MonotoneOn W (Set.Ico 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T)
      (fun s hs ↦ (hW_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hW_deriv s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ ?_)
    have hvs := hv_neg s (interior_subset hs)
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Real.exp_pos 1).le) hvs.le
  have hv_le_neg_one : ∀ t ∈ Set.Ico 0 T, v t ≤ -1 := fun t ht ↦ by
    have hW0 : W 0 = 1 := by
      dsimp only [W]
      rw [hv0, hu0, neg_zero, Real.exp_zero]
      norm_num
    have hW_ge : 1 ≤ W t := hW0 ▸ hW_mono ⟨le_rfl, hT⟩ ht ht.1
    have hv_sq : 2 < (v t) ^ 2 := by
      dsimp only [W] at hW_ge
      linarith [Real.exp_pos (-u t)]
    have hvn := hv_neg t ht
    nlinarith
  let Z : ℝ → ℝ := fun t ↦ t + Real.exp (-u t)
  have hZ_deriv : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt Z (1 + v t * Real.exp (Real.exp (u t))) (Set.Ico 0 T) t := fun t ht ↦ by
    have hexp := ((hu_deriv t ht).neg).exp
    have hadd := (hasDerivAt_id' t).hasDerivWithinAt.add hexp
    refine hadd.congr_deriv ?_
    have hmul : Real.exp (-u t) * Real.exp (u t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc 1 + Real.exp (-u t) * -(-v t * (Real.exp (u t) * Real.exp (Real.exp (u t))))
        = 1 + v t * (Real.exp (-u t) * Real.exp (u t)) * Real.exp (Real.exp (u t)) := by ring
      _ = 1 + v t * 1 * Real.exp (Real.exp (u t)) := by rw [hmul]
      _ = 1 + v t * Real.exp (Real.exp (u t)) := by ring
  have hZ_anti : AntitoneOn Z (Set.Ico 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T)
      (fun s hs ↦ (hZ_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hZ_deriv s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ ?_)
    have hvs := hv_le_neg_one s (interior_subset hs)
    have hexp_ge : 1 ≤ Real.exp (Real.exp (u s)) := Real.one_le_exp (Real.exp_pos (u s)).le
    nlinarith
  have hlt : ∀ t ∈ Set.Ico 0 T, t < 1 := fun t ht ↦ by
    have hZ_le := hZ_anti ⟨le_rfl, hT⟩ ht ht.1
    dsimp only [Z] at hZ_le
    rw [zero_add, hu0, neg_zero, Real.exp_zero] at hZ_le
    linarith [Real.exp_pos (-u t)]
  by_contra hgt
  have h1_mem : (1 : ℝ) ∈ Set.Ico 0 T := ⟨zero_le_one, not_le.mp hgt⟩
  exact lt_irrefl (1 : ℝ) (hlt 1 h1_mem)

/-- **Finite-time GDA blowup counterexample to unguarded `theorem_reparametrization` /
`th_strict_convergence` / `cor_global_conv`**: `doubleExpHiddenGame` has `C^∞` block operators
`f` and `g`, `C^∞` bilinear payoff `L` with unique saddle `(0, 0)`, yet `f` fails
`HasCompleteGradFlow` and GDA from `(0, EuclideanSpace.single 0 (-2))` blows up in time `≤ 1` and
admits no global forward solution on `[0, ∞)`. -/
theorem blowup_gda_hidden_bilinear_incomplete :
    ContDiff ℝ 2 doubleExpAct ∧
    (∀ x, gradient doubleExpAct x ≠ 0) ∧
    ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))) ∈
      vonNeumannSolutions doubleExpHiddenGame.L ∧
    ¬ HasCompleteGradFlow doubleExpAct ∧
    (¬ ∃ γ : ℝ → MinParam (fun _ : Fin 1 ↦ 1) × MaxParam (fun _ : Fin 1 ↦ 1),
      ODE.IsGlobalForwardODESol doubleExpHiddenGame.gdaVec Set.univ
        (0, WithLp.toLp 2 (fun _ : Fin 1 ↦ EuclideanSpace.single 0 (-2))) γ) := by
  refine ⟨contDiff_doubleExpAct, gradient_doubleExpAct_ne_zero,
    zero_mem_vonNeumannSolutions_doubleExpHiddenGame, not_hasCompleteGradFlow_doubleExpAct, ?_⟩
  rintro ⟨γ, hγ⟩
  have hsol : ODE.IsForwardODESolIco doubleExpHiddenGame.gdaVec Set.univ
      (0, WithLp.toLp 2 (fun _ : Fin 1 ↦ EuclideanSpace.single 0 (-2)))
      2 (fun t ↦ ((γ t).1, (γ t).2)) :=
    ⟨zero_lt_two, hγ.apply_zero, fun _ _ ↦ trivial,
      fun t ht ↦ (hγ.hasDerivWithinAt ht.1).mono Ico_subset_Ici_self⟩
  have hle := doubleExpHiddenGame_gda_time_le_one zero_lt_two hsol
  linarith

end HiddenBilinearBlowup

end Papers.arxiv_2101_05248
