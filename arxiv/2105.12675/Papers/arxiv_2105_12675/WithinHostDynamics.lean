module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Beryl Musundi, "An Immuno-epidemiological Model Linking Between-host and Within-host Dynamics of
Cholera", arXiv:2105.12675 (2021-05-26), https://arxiv.org/abs/2105.12675. Original paper
copyright (c) 2021 Beryl Musundi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 /
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.CompactExit
public import Papers.arxiv_2105_12675.WithinHostDefs

/-!
# Within-Host Positivity, Global Existence, and Absorbing Set

This module establishes the positivity, global well-posedness, and dissipative absorbing-set
results for the 3D within-host cholera ODE system `Cholera.withinHostField`:

1. **Forward orthant invariance and a priori bounds**: Every local (and global) forward solution of
   `Cholera.withinHostField p` starting in `ODE.nonnegOrthant (Fin 3)` with `p.IsNonneg` remains
   nonnegative on its domain of existence and satisfies explicit linear/quadratic bounds in `t`
   trapping trajectories on `[0, T]` inside `ODE.boxCube (Fin 3) 0 (withinHostBoxBound p x₀ T)`.
2. **Global existence and uniqueness (Proposition 1)**: Combining the a priori compact-box bounds
   with the Compact-Exit dichotomy (`ODE.exists_globalForwardODESol_or_compact_exit`) and local
   Lipschitz uniqueness (`ODE.eqOn_Ici_of_locallyLipschitzOn`) yields a unique global forward
   solution in `ODE.nonnegOrthant (Fin 3)` for all nonnegative parameters `p.IsNonneg`.
3. **Exponential bounds, invariant boxes, and absorbing set (Theorem 1)**: Under dissipative
   positivity `p.IsDissipativePos`, `T + P` satisfies the sharp exponential bound with rate
   `m = min p.μ p.γ`, `W` satisfies the corresponding affine exponential comparison bound,
   `Cholera.withinHostInvariantSet B₁ B₂` is forward invariant for `Λ / m ≤ B₁` and
   `κ * B₁ / c ≤ B₂`, and every trajectory enters and remains in `Cholera.withinHostAbsorbingSet p`
   in finite time.
4. **Counterexample to the `μ + γ` candidate set and simulation benchmark**: Using the stationary
   infection-free equilibrium `E₀ = (Λ / μ, 0, 0)`, we construct a strictly positive parameter
   witness (including `Cholera.choleraSimParams` itself) that never enters
   `Cholera.withinHostAbsorbingSetOrig p`, and verify global existence and absorption into
   `Cholera.withinHostAbsorbingSet choleraSimParams` for `Cholera.choleraSimParams`.

## Main declarations

- `Cholera.withinHostBoxBound`, `Cholera.withinHost_mem_nonnegOrthant_of_local`,
  `Cholera.withinHost_mem_nonnegOrthant_of_global`, `Cholera.withinHost_local_sum_le`,
  `Cholera.withinHost_local_two_le`, `Cholera.withinHost_local_mem_boxCube`
- `Cholera.withinHost_global_sol_unique`, `Cholera.withinHost_exists_nonneg_global_sol`,
  `Cholera.withinHost_existsUnique_nonneg_global_sol`
- `Cholera.withinHost_global_sum_le_exp`, `Cholera.withinHost_global_two_le_exp`,
  `Cholera.withinHostInvariantSet`, `Cholera.withinHostInvariantSet_invariant`,
  `Cholera.withinHost_global_mem_boxCube`, `Cholera.withinHostAbsorbingSet_invariant_of_κ_le_c`,
  `Cholera.withinHost_eventually_sum_le_add`, `Cholera.withinHost_eventually_two_le_add`,
  `Cholera.withinHost_limsup_sum_le`, `Cholera.withinHost_limsup_two_le`,
  `Cholera.withinHost_eventually_mem_absorbingSet`, `Cholera.withinHost_exists_absorbing_time`
- `Cholera.withinHostField_dfe_eq_zero`, `Cholera.not_absorbing_withinHostAbsorbingSetOrig`,
  `Cholera.not_absorbing_withinHostAbsorbingSetOrig_simParams`,
  `Cholera.choleraSimParams_dynamics_benchmark`, `Cholera.choleraSimInit_dynamics_benchmark`

## Source correspondence

- Source paper: Beryl Musundi, *An Immuno-epidemiological Model Linking Between-host and
  Within-host Dynamics of Cholera*, `arXiv:2105.12675v1`, Section 2.2.
- Proposition 1 (positivity and global existence for nonnegative parameters):
  `Cholera.withinHost_mem_nonnegOrthant_of_local`, `Cholera.withinHost_exists_nonneg_global_sol`,
  `Cholera.withinHost_existsUnique_nonneg_global_sol`.
- Theorem 1 (dissipative exponential decay and repaired absorbing set):
  `Cholera.withinHost_global_sum_le_exp`, `Cholera.withinHost_global_two_le_exp`,
  `Cholera.withinHost_eventually_mem_absorbingSet`, `Cholera.withinHost_exists_absorbing_time`.
- Benchmark parameters (Section 2.3.1): `Cholera.choleraSimParams_dynamics_benchmark`,
  `Cholera.choleraSimInit_dynamics_benchmark`.

## Formalization Notes

- In Section 2.2 of `arXiv:2105.12675v1`, Theorem 1 states that
  `{(T, P, W) ∈ ℝ₊³ | T + P ≤ Λ / (μ + γ) + 1 ∧ W ≤ κ Λ / (c (μ + γ)) + 1}`
  (`Cholera.withinHostAbsorbingSetOrig p`) is an absorbing set for system `\label{1}` by bounding
  `-μ T - γ P ≤ -(μ + γ) (T + P)`. Whenever `Λ / μ > Λ / (μ + γ) + 1`, the stationary
  infection-free solution `(Λ / μ, 0, 0)` never enters `Cholera.withinHostAbsorbingSetOrig p`
  (`Cholera.not_absorbing_withinHostAbsorbingSetOrig`, and concretely on the paper's own
  simulation parameters in `Cholera.not_absorbing_withinHostAbsorbingSetOrig_simParams`).
  Replacing `μ + γ` by the sharp uniform dissipation rate `min μ γ` restores the absorbing-set
  property on `Cholera.withinHostAbsorbingSet p` (`Cholera.withinHost_eventually_mem_absorbingSet`).
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2105_12675.Cholera

noncomputable section

/-! ## 1. A Priori Bounds and Forward Orthant Invariance -/

/-- Explicit a priori coordinate bound on `[0, T]` for nonnegative trajectories of
`Cholera.withinHostField p` starting at `x₀`:
`max (x₀ 0 + x₀ 1 + p.Λ * T)`
`    (x₀ 2 + p.ε * p.κ * (x₀ 0 + x₀ 1) * T + p.ε * p.κ * p.Λ * T ^ 2 / 2)`. -/
def withinHostBoxBound (p : WithinHostParams) (x₀ : EuclideanSpace ℝ (Fin 3)) (T : ℝ) : ℝ :=
  max (x₀ 0 + x₀ 1 + p.Λ * T)
    (x₀ 2 + p.ε * p.κ * (x₀ 0 + x₀ 1) * T + p.ε * p.κ * p.Λ * T ^ 2 / 2)

/-- Defining equality for `Cholera.withinHostBoxBound`. -/
theorem withinHostBoxBound_def (p : WithinHostParams) (x₀ : EuclideanSpace ℝ (Fin 3)) (T : ℝ) :
    withinHostBoxBound p x₀ T =
      max (x₀ 0 + x₀ 1 + p.Λ * T)
        (x₀ 2 + p.ε * p.κ * (x₀ 0 + x₀ 1) * T + p.ε * p.κ * p.Λ * T ^ 2 / 2) := rfl

/-- When `p.IsNonneg`, `x₀ ∈ ODE.nonnegOrthant (Fin 3)`, and `0 ≤ T`,
`Cholera.withinHostBoxBound p x₀ T` is nonnegative. -/
theorem withinHostBoxBound_nonneg {p : WithinHostParams} (hp : p.IsNonneg)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3)) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ withinHostBoxBound p x₀ T := by
  rw [withinHostBoxBound_def]
  have h0 : 0 ≤ x₀ 0 := ODE.mem_nonnegOrthant_iff.mp hx₀ 0
  have h1 : 0 ≤ x₀ 1 := ODE.mem_nonnegOrthant_iff.mp hx₀ 1
  have hΛ : 0 ≤ p.Λ := hp.Λ_nonneg
  exact le_max_of_le_left (by positivity)

/-- `Cholera.withinHostBoxBound p x₀` is monotone on `[0, ∞)` when `p.IsNonneg` and
`x₀ ∈ ODE.nonnegOrthant (Fin 3)`. -/
theorem withinHostBoxBound_mono {p : WithinHostParams} (hp : p.IsNonneg)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    withinHostBoxBound p x₀ t₁ ≤ withinHostBoxBound p x₀ t₂ := by
  rw [withinHostBoxBound_def, withinHostBoxBound_def]
  have h0 : 0 ≤ x₀ 0 := ODE.mem_nonnegOrthant_iff.mp hx₀ 0
  have h1 : 0 ≤ x₀ 1 := ODE.mem_nonnegOrthant_iff.mp hx₀ 1
  have hΛ : 0 ≤ p.Λ := hp.Λ_nonneg
  have hε : 0 ≤ p.ε := hp.ε_nonneg
  have hκ : 0 ≤ p.κ := hp.κ_nonneg
  refine max_le_max ?_ ?_
  · gcongr
  · have hsq : t₁ ^ 2 ≤ t₂ ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg ht₁, abs_of_nonneg (ht₁.trans hle)]; exact hle)
    gcongr

private lemma abs_coord_le_norm (z : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : |z i| ≤ ‖z‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i

private lemma isCompact_boxCube_fin3 (l u : ℝ) : IsCompact (ODE.boxCube (Fin 3) l u) := by
  refine Metric.isCompact_of_isClosed_isBounded (ODE.isClosed_boxCube (Fin 3) l u) ?_
  let M : ℝ := max |l| |u|
  refine isBounded_iff_forall_norm_le.mpr ⟨3 * M, fun x hx ↦ ?_⟩
  have hcoord (i : Fin 3) : |x i| ≤ M := by
    have hxi := ODE.mem_boxCube_iff.mp hx i
    exact abs_le.mpr ⟨by linarith [neg_le_abs l, le_max_left |l| |u|],
      hxi.2.trans ((le_abs_self u).trans (le_max_right |l| |u|))⟩
  have hM : 0 ≤ M := le_max_of_le_left (abs_nonneg l)
  have hsq : ‖x‖ ^ 2 ≤ (3 * M) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have hs (i : Fin 3) : x i ^ 2 ≤ M ^ 2 := by
      simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (x i), hcoord i]) (hcoord i)
    nlinarith [hs 0, hs 1, hs 2, sq_nonneg M]
  exact le_of_sq_le_sq hsq (by positivity)

/-- **Forward invariance of the nonnegative orthant (local solutions)**: any local forward
solution `ODE.IsLocalForwardODESol (withinHostField p) Set.univ x₀ T x` starting at
`x₀ ∈ ODE.nonnegOrthant (Fin 3)` under `p.IsNonneg` stays in `ODE.nonnegOrthant (Fin 3)` on
`[0, T]`. -/
theorem withinHost_mem_nonnegOrthant_of_local {p : WithinHostParams} (hp : p.IsNonneg)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3)) {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsLocalForwardODESol (withinHostField p) Set.univ x₀ T x) :
    ∀ t ∈ Set.Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 3) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hx.continuousOn
  let M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right C 0
  have hMM : -M ≤ M := by linarith
  have hbox_x : ∀ t ∈ Set.Icc 0 T, x t ∈ ODE.boxCube (Fin 3) (-M) M := fun t ht i ↦ by
    have habs : |x t i| ≤ M :=
      (abs_coord_le_norm (x t) i).trans ((hC t ht).trans (le_max_left C 0))
    exact abs_le.mp habs
  have hloc_lip : LocallyLipschitzOn (ODE.boxCube (Fin 3) (-M) M) (withinHostField p) :=
    (locallyLipschitzOn_withinHostField p).mono (Set.subset_univ _)
  obtain ⟨L, hL⟩ := hloc_lip.exists_lipschitzOnWith_of_compact (isCompact_boxCube_fin3 (-M) M)
  let vClamp : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun _ y ↦ withinHostField p (ODE.clampCube hMM y)
  refine ODE.mem_nonnegOrthant_of_inward (v := vClamp) (L := (L : ℝ)) hx.continuousOn
    (fun t ht ↦ ?_) (by rw [hx.apply_zero]; exact hx₀) (fun t _ y z ↦ ?_)
    (fun t _ y hy i hyi ↦ ?_)
  · dsimp only [vClamp]
    rw [ODE.clampCube_eq_self hMM (hbox_x t (Ioo_subset_Icc_self ht))]
    exact hx.hasDerivAt ht
  · dsimp only [vClamp]
    rw [← dist_eq_norm, ← dist_eq_norm]
    have h1 := hL.dist_le_mul _ (ODE.clampCube_mem_boxCube hMM y)
      _ (ODE.clampCube_mem_boxCube hMM z)
    have h2 : dist (ODE.clampCube hMM y) (ODE.clampCube hMM z) ≤ dist y z := by
      simpa only [NNReal.coe_one, one_mul] using
        (ODE.lipschitzWith_one_clampCube hMM).dist_le_mul y z
    exact h1.trans (mul_le_mul_of_nonneg_left h2 L.2)
  · dsimp only [vClamp]
    have hclamp_nn : ODE.clampCube hMM y ∈ ODE.nonnegOrthant (Fin 3) := fun j ↦ by
      rw [ODE.clampCube_apply]
      have hyj : 0 ≤ y j := ODE.mem_nonnegOrthant_iff.mp hy j
      have hmono : (Set.projIcc (-M) M hMM 0 : ℝ) ≤ Set.projIcc (-M) M hMM (y j) :=
        Set.monotone_projIcc hMM hyj
      simpa only [Set.projIcc_of_mem hMM ⟨by linarith, hM⟩] using hmono
    have hclamp_i : ODE.clampCube hMM y i = 0 := by
      rw [ODE.clampCube_apply, hyi, Set.projIcc_of_mem hMM ⟨by linarith, hM⟩]
    exact withinHostField_inward hp hclamp_nn hclamp_i

/-- **Forward invariance of the nonnegative orthant (global solutions)**: any global forward
solution `ODE.IsGlobalForwardODESol (withinHostField p) Set.univ x₀ x` starting at
`x₀ ∈ ODE.nonnegOrthant (Fin 3)` under `p.IsNonneg` stays in `ODE.nonnegOrthant (Fin 3)` on
`[0, ∞)`. -/
theorem withinHost_mem_nonnegOrthant_of_global {p : WithinHostParams} (hp : p.IsNonneg)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsGlobalForwardODESol (withinHostField p) Set.univ x₀ x) :
    ∀ t ∈ Set.Ici 0, x t ∈ ODE.nonnegOrthant (Fin 3) := fun t ht ↦
  withinHost_mem_nonnegOrthant_of_local hp hx₀ (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩

private lemma hasDerivAt_coord {x : ℝ → EuclideanSpace ℝ (Fin 3)} {d : EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (hx : HasDerivAt x d t) (i : Fin 3) :
    HasDerivAt (fun s ↦ x s i) (d i) t := by
  change HasDerivAt (EuclideanSpace.proj i ∘ x) (EuclideanSpace.proj i d) t
  exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hx

private lemma hasDerivWithinAt_coord {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    {d : EuclideanSpace ℝ (Fin 3)} {S : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x d S t)
    (i : Fin 3) :
    HasDerivWithinAt (fun s ↦ x s i) (d i) S t := by
  change HasDerivWithinAt (EuclideanSpace.proj i ∘ x) (EuclideanSpace.proj i d) S t
  exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivWithinAt t hx

private lemma continuousOn_coord {x : ℝ → EuclideanSpace ℝ (Fin 3)} {S : Set ℝ}
    (hx : ContinuousOn x S) (i : Fin 3) :
    ContinuousOn (fun s ↦ x s i) S :=
  (EuclideanSpace.proj i).continuous.comp_continuousOn hx

/-- **A priori linear upper bound on total target cells plus pathogen load**: along any local
forward solution on `[0, T]` starting in `ODE.nonnegOrthant (Fin 3)` with `p.IsNonneg`,
`x t 0 + x t 1 ≤ x₀ 0 + x₀ 1 + p.Λ * t` for all `t ∈ [0, T]`. -/
theorem withinHost_local_sum_le {p : WithinHostParams} (hp : p.IsNonneg)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3)) {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsLocalForwardODESol (withinHostField p) Set.univ x₀ T x) :
    ∀ t ∈ Set.Icc 0 T, x t 0 + x t 1 ≤ x₀ 0 + x₀ 1 + p.Λ * t := by
  have hx_nn := withinHost_mem_nonnegOrthant_of_local hp hx₀ hx
  let g : ℝ → ℝ := fun s ↦ x s 0 + x s 1 - p.Λ * s
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    ((continuousOn_coord hx.continuousOn 0).add (continuousOn_coord hx.continuousOn 1)).sub
      (Continuous.continuousOn (continuous_const.mul continuous_id))
  have hg_deriv : ∀ s ∈ interior (Icc 0 T),
      HasDerivWithinAt g
        (withinHostField p (x s) 0 + withinHostField p (x s) 1 - p.Λ)
        (interior (Icc 0 T)) s := fun s hs ↦ by
    rw [interior_Icc] at hs
    have h0 := hasDerivAt_coord (hx.hasDerivAt hs) 0
    have h1 := hasDerivAt_coord (hx.hasDerivAt hs) 1
    have hlin : HasDerivAt (fun r : ℝ ↦ p.Λ * r) p.Λ s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul p.Λ
    exact ((h0.add h1).sub hlin).hasDerivWithinAt
  have hg_nonpos : ∀ s ∈ interior (Icc 0 T),
      withinHostField p (x s) 0 + withinHostField p (x s) 1 - p.Λ ≤ 0 := fun s hs ↦ by
    rw [interior_Icc] at hs
    have hsnn := hx_nn s (Ioo_subset_Icc_self hs)
    have hx0 : 0 ≤ x s 0 := ODE.mem_nonnegOrthant_iff.mp hsnn 0
    have hx1 : 0 ≤ x s 1 := ODE.mem_nonnegOrthant_iff.mp hsnn 1
    have hx2 : 0 ≤ x s 2 := ODE.mem_nonnegOrthant_iff.mp hsnn 2
    rw [withinHostField_apply_zero, withinHostField_apply_one]
    have hμ : 0 ≤ p.μ * x s 0 := mul_nonneg hp.μ_nonneg hx0
    have hγ : 0 ≤ p.γ * x s 1 := mul_nonneg hp.γ_nonneg hx1
    have hδ : 0 ≤ p.δ * x s 1 * x s 2 := mul_nonneg (mul_nonneg hp.δ_nonneg hx1) hx2
    linarith
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hg_cont hg_deriv hg_nonpos
  intro t ht
  have h0mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hx.nonneg⟩
  have hle : g t ≤ g 0 := hanti h0mem ht ht.1
  dsimp only [g] at hle
  rw [hx.apply_zero, mul_zero, sub_zero] at hle
  linarith

/-- **A priori quadratic upper bound on immune response**: along any local forward solution on
`[0, T]` starting in `ODE.nonnegOrthant (Fin 3)` with `p.IsNonneg`,
`x t 2 ≤ x₀ 2 + p.ε * p.κ * (x₀ 0 + x₀ 1) * t + p.ε * p.κ * p.Λ * t ^ 2 / 2` for all
`t ∈ [0, T]`. -/
theorem withinHost_local_two_le {p : WithinHostParams} (hp : p.IsNonneg)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3)) {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsLocalForwardODESol (withinHostField p) Set.univ x₀ T x) :
    ∀ t ∈ Set.Icc 0 T,
      x t 2 ≤ x₀ 2 + p.ε * p.κ * (x₀ 0 + x₀ 1) * t + p.ε * p.κ * p.Λ * t ^ 2 / 2 := by
  have hx_nn := withinHost_mem_nonnegOrthant_of_local hp hx₀ hx
  have hsum := withinHost_local_sum_le hp hx₀ hx
  let a : ℝ := p.ε * p.κ * (x₀ 0 + x₀ 1)
  let b : ℝ := p.ε * p.κ * p.Λ
  let h : ℝ → ℝ := fun s ↦ x s 2 - (a * s + b * s ^ 2 / 2)
  have hh_cont : ContinuousOn h (Icc 0 T) :=
    (continuousOn_coord hx.continuousOn 2).sub
      (Continuous.continuousOn (by fun_prop))
  have hh_deriv : ∀ s ∈ interior (Icc 0 T),
      HasDerivWithinAt h (withinHostField p (x s) 2 - (a + b * s))
        (interior (Icc 0 T)) s := fun s hs ↦ by
    rw [interior_Icc] at hs
    have h2 := hasDerivAt_coord (hx.hasDerivAt hs) 2
    have hpoly : HasDerivAt (fun r : ℝ ↦ a * r + b * r ^ 2 / 2) (a + b * s) s := by
      have ha : HasDerivAt (fun r : ℝ ↦ a * r) a s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul a
      have hb : HasDerivAt (fun r : ℝ ↦ b * r ^ 2 / 2) (b * s) s := by
        have hsq := ((hasDerivAt_pow 2 s).const_mul b).div_const (2 : ℝ)
        exact hsq.congr_deriv (by ring)
      exact ha.add hb
    exact (h2.sub hpoly).hasDerivWithinAt
  have hh_nonpos : ∀ s ∈ interior (Icc 0 T),
      withinHostField p (x s) 2 - (a + b * s) ≤ 0 := fun s hs ↦ by
    rw [interior_Icc] at hs
    have hs_icc := Ioo_subset_Icc_self hs
    have hsnn := hx_nn s hs_icc
    have hx0 : 0 ≤ x s 0 := ODE.mem_nonnegOrthant_iff.mp hsnn 0
    have hx2 : 0 ≤ x s 2 := ODE.mem_nonnegOrthant_iff.mp hsnn 2
    have hx1_le : x s 1 ≤ x₀ 0 + x₀ 1 + p.Λ * s := by linarith [hsum s hs_icc]
    have hεκ : 0 ≤ p.ε * p.κ := mul_nonneg hp.ε_nonneg hp.κ_nonneg
    have hεc : 0 ≤ p.ε * p.c * x s 2 :=
      mul_nonneg (mul_nonneg hp.ε_nonneg hp.c_nonneg) hx2
    rw [withinHostField_apply_two]
    have hmul : p.ε * p.κ * x s 1 ≤ p.ε * p.κ * (x₀ 0 + x₀ 1 + p.Λ * s) :=
      mul_le_mul_of_nonneg_left hx1_le hεκ
    have hfield : p.ε * (p.κ * x s 1 - p.c * x s 2) =
        p.ε * p.κ * x s 1 - p.ε * p.c * x s 2 := by ring
    have hab : a + b * s = p.ε * p.κ * (x₀ 0 + x₀ 1 + p.Λ * s) := by
      dsimp only [a, b]; ring
    linarith
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hh_cont hh_deriv hh_nonpos
  intro t ht
  have h0mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hx.nonneg⟩
  have hle : h t ≤ h 0 := hanti h0mem ht ht.1
  dsimp only [h, a, b] at hle
  rw [hx.apply_zero] at hle
  norm_num at hle
  linarith

/-- **Compact hypercube trapping on `[0, T]`**: every local forward solution of
`Cholera.withinHostField p` on `[0, T]` starting at `x₀ ∈ ODE.nonnegOrthant (Fin 3)` with
`p.IsNonneg` stays inside `ODE.boxCube (Fin 3) 0 (withinHostBoxBound p x₀ T)`. -/
theorem withinHost_local_mem_boxCube {p : WithinHostParams} (hp : p.IsNonneg)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3)) {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsLocalForwardODESol (withinHostField p) Set.univ x₀ T x) :
    ∀ t ∈ Set.Icc 0 T, x t ∈ ODE.boxCube (Fin 3) 0 (withinHostBoxBound p x₀ T) := by
  have hx_nn := withinHost_mem_nonnegOrthant_of_local hp hx₀ hx
  have hsum := withinHost_local_sum_le hp hx₀ hx
  have htwo := withinHost_local_two_le hp hx₀ hx
  intro t ht i
  have htnn := hx_nn t ht
  have hx0 : 0 ≤ x t 0 := ODE.mem_nonnegOrthant_iff.mp htnn 0
  have hx1 : 0 ≤ x t 1 := ODE.mem_nonnegOrthant_iff.mp htnn 1
  have hx2 : 0 ≤ x t 2 := ODE.mem_nonnegOrthant_iff.mp htnn 2
  have h01 : x t 0 + x t 1 ≤ withinHostBoxBound p x₀ T := by
    have hΛ : 0 ≤ p.Λ := hp.Λ_nonneg
    have h1 : x t 0 + x t 1 ≤ x₀ 0 + x₀ 1 + p.Λ * T :=
      (hsum t ht).trans (by gcongr; exact ht.2)
    exact h1.trans (le_max_left _ _)
  have hw : x t 2 ≤ withinHostBoxBound p x₀ T := by
    have hε : 0 ≤ p.ε := hp.ε_nonneg
    have hκ : 0 ≤ p.κ := hp.κ_nonneg
    have hΛ : 0 ≤ p.Λ := hp.Λ_nonneg
    have hx0_nn : 0 ≤ x₀ 0 := ODE.mem_nonnegOrthant_iff.mp hx₀ 0
    have hx1_nn : 0 ≤ x₀ 1 := ODE.mem_nonnegOrthant_iff.mp hx₀ 1
    have htsq : t ^ 2 ≤ T ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg ht.1, abs_of_nonneg hx.nonneg]; exact ht.2)
    have h1 : x t 2 ≤ x₀ 2 + p.ε * p.κ * (x₀ 0 + x₀ 1) * T + p.ε * p.κ * p.Λ * T ^ 2 / 2 :=
      (htwo t ht).trans (by gcongr; exact ht.2)
    exact h1.trans (le_max_right _ _)
  fin_cases i <;> dsimp
  · exact ⟨hx0, by linarith⟩
  · exact ⟨hx1, by linarith⟩
  · exact ⟨hx2, hw⟩

/-! ## 2. Global Existence and Uniqueness for Nonnegative Parameters (Proposition 1) -/

/-- **Uniqueness of global forward solutions**: any two global forward solutions of
`Cholera.withinHostField p` inside `Ω` starting from the same initial state `x₀` coincide on
`[0, ∞)`. -/
theorem withinHost_global_sol_unique {p : WithinHostParams}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {x y : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsGlobalForwardODESol (withinHostField p) Ω x₀ x)
    (hy : ODE.IsGlobalForwardODESol (withinHostField p) Ω x₀ y) :
    Set.EqOn x y (Set.Ici 0) :=
  ODE.eqOn_Ici_of_locallyLipschitzOn
    ((locallyLipschitzOn_withinHostField p).mono (Set.subset_univ _)) hx hy

/-- **Global existence of nonnegative solutions (Proposition 1)**: for all nonnegative parameters
`p.IsNonneg` and every initial state `x₀ ∈ ODE.nonnegOrthant (Fin 3)`, there exists a global
forward solution `x : ℝ → EuclideanSpace ℝ (Fin 3)` remaining in `ODE.nonnegOrthant (Fin 3)` for
all `t ≥ 0`. -/
theorem withinHost_exists_nonneg_global_sol {p : WithinHostParams} (hp : p.IsNonneg)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsGlobalForwardODESol (withinHostField p) (ODE.nonnegOrthant (Fin 3)) x₀ x := by
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ
      (locallyLipschitzOn_withinHostField p) (Set.mem_univ x₀) with
    ⟨x, hx, _⟩ | ⟨T_max, hT_pos, x, _, hx, _, hexit⟩
  · have hx_nn := withinHost_mem_nonnegOrthant_of_global hp hx₀ hx
    exact ⟨x, hx.apply_zero, hx_nn, fun t ht ↦ hx.hasDerivWithinAt ht⟩
  · let M : ℝ := withinHostBoxBound p x₀ T_max
    let K : Set (EuclideanSpace ℝ (Fin 3)) := ODE.boxCube (Fin 3) 0 M
    have hK_comp : IsCompact K := isCompact_boxCube_fin3 0 M
    obtain ⟨t₀, ht₀, hout⟩ := hexit K hK_comp (Set.subset_univ K)
    have hloc := hx.restrict_Icc ht₀.1 ht₀.2
    have hmem_t₀ : x t₀ ∈ ODE.boxCube (Fin 3) 0 (withinHostBoxBound p x₀ t₀) :=
      withinHost_local_mem_boxCube hp hx₀ hloc t₀ ⟨ht₀.1, le_rfl⟩
    have hmono : withinHostBoxBound p x₀ t₀ ≤ M :=
      withinHostBoxBound_mono hp hx₀ ht₀.1 ht₀.2.le
    have hmem_K : x t₀ ∈ K := fun i ↦ by
      have hi := ODE.mem_boxCube_iff.mp hmem_t₀ i
      exact ⟨hi.1, hi.2.trans hmono⟩
    exact False.elim (hout t₀ ⟨le_rfl, ht₀.2⟩ hmem_K)

/-- **Global existence and uniqueness of nonnegative solutions (Proposition 1)**: under
`p.IsNonneg` and `x₀ ∈ ODE.nonnegOrthant (Fin 3)`, there exists a global forward solution in
`ODE.nonnegOrthant (Fin 3)` and every other global forward solution in `ODE.nonnegOrthant (Fin 3)`
starting at `x₀` coincides with it on `[0, ∞)`. -/
theorem withinHost_existsUnique_nonneg_global_sol {p : WithinHostParams} (hp : p.IsNonneg)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsGlobalForwardODESol (withinHostField p) (ODE.nonnegOrthant (Fin 3)) x₀ x ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 3),
        ODE.IsGlobalForwardODESol (withinHostField p) (ODE.nonnegOrthant (Fin 3)) x₀ y →
        Set.EqOn y x (Set.Ici 0) := by
  obtain ⟨x, hx⟩ := withinHost_exists_nonneg_global_sol hp hx₀
  exact ⟨x, hx, fun y hy ↦ withinHost_global_sol_unique hy hx⟩

/-! ## 3. Dissipative Exponential Bounds, Compact Invariance, and Absorbing Set (Theorem 1) -/

/-- **Sharp exponential decay bound for `T + P`**: under `p.IsDissipativePos`, any global forward
solution starting at `x₀ ∈ ODE.nonnegOrthant (Fin 3)` satisfies
`x t 0 + x t 1 ≤ p.Λ / min p.μ p.γ + (x₀ 0 + x₀ 1 - p.Λ / min p.μ p.γ) * exp (-min p.μ p.γ * t)`
for all `t ≥ 0`. -/
theorem withinHost_global_sum_le_exp {p : WithinHostParams} (hp : p.IsDissipativePos)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsGlobalForwardODESol (withinHostField p) Set.univ x₀ x)
    {t : ℝ} (ht : 0 ≤ t) :
    x t 0 + x t 1 ≤
      p.Λ / min p.μ p.γ + (x₀ 0 + x₀ 1 - p.Λ / min p.μ p.γ) * Real.exp (-min p.μ p.γ * t) := by
  have hx_nn := withinHost_mem_nonnegOrthant_of_global hp.isNonneg hx₀ hx
  let m : ℝ := min p.μ p.γ
  have hm_pos : 0 < m := hp.min_μ_γ_pos
  let V : ℝ → ℝ := fun s ↦ x s 0 + x s 1
  let V' : ℝ → ℝ := fun s ↦ withinHostField p (x s) 0 + withinHostField p (x s) 1
  have hV_cont : ContinuousOn V (Ici 0) :=
    (continuousOn_coord hx.continuousOn 0).add (continuousOn_coord hx.continuousOn 1)
  have hV_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
    (hasDerivWithinAt_coord (hx.hasDerivWithinAt_Ici hs) 0).add
      (hasDerivWithinAt_coord (hx.hasDerivWithinAt_Ici hs) 1)
  have hV_le : ∀ s ∈ Ici (0 : ℝ), V' s ≤ -m * V s + p.Λ := fun s hs ↦ by
    have hsnn := hx_nn s hs
    have hx0 : 0 ≤ x s 0 := ODE.mem_nonnegOrthant_iff.mp hsnn 0
    have hx1 : 0 ≤ x s 1 := ODE.mem_nonnegOrthant_iff.mp hsnn 1
    have hx2 : 0 ≤ x s 2 := ODE.mem_nonnegOrthant_iff.mp hsnn 2
    have hmμ : m * x s 0 ≤ p.μ * x s 0 := mul_le_mul_of_nonneg_right (min_le_left _ _) hx0
    have hmγ : m * x s 1 ≤ p.γ * x s 1 := mul_le_mul_of_nonneg_right (min_le_right _ _) hx1
    have hδ : 0 ≤ p.δ * x s 1 * x s 2 :=
      mul_nonneg (mul_nonneg hp.isNonneg.δ_nonneg hx1) hx2
    dsimp only [V', V]
    rw [withinHostField_apply_zero, withinHostField_apply_one]
    linarith
  have haff := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg hm_pos hV_cont hV_deriv hV_le ht
  dsimp only [V] at haff
  rw [hx.apply_zero] at haff
  refine haff.trans_eq ?_
  dsimp only [m]
  ring

/-- **Exponential comparison bound for `W` given a tail bound on `T + P`**: under
`p.IsDissipativePos`, if `x s 0 + x s 1 ≤ B₁` for all `s ≥ a` (`0 ≤ a`), then for all `t ≥ a`,
`x t 2 ≤ x a 2 * exp (-(p.ε * p.c) * (t - a)) +`
`(p.κ * B₁ / p.c) * (1 - exp (-(p.ε * p.c) * (t - a)))`. -/
theorem withinHost_global_two_le_exp {p : WithinHostParams} (hp : p.IsDissipativePos)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsGlobalForwardODESol (withinHostField p) Set.univ x₀ x)
    {a B₁ : ℝ} (ha : 0 ≤ a) (hB₁ : ∀ s ≥ a, x s 0 + x s 1 ≤ B₁)
    {t : ℝ} (ht : a ≤ t) :
    x t 2 ≤
      x a 2 * Real.exp (-(p.ε * p.c) * (t - a)) +
        (p.κ * B₁ / p.c) * (1 - Real.exp (-(p.ε * p.c) * (t - a))) := by
  have hx_nn := withinHost_mem_nonnegOrthant_of_global hp.isNonneg hx₀ hx
  let r : ℝ := p.ε * p.c
  have hr_pos : 0 < r := mul_pos hp.ε_pos hp.c_pos
  let W : ℝ → ℝ := fun s ↦ x s 2
  let W' : ℝ → ℝ := fun s ↦ withinHostField p (x s) 2
  have hW_cont : ContinuousOn W (Ici a) :=
    (continuousOn_coord hx.continuousOn 2).mono (Ici_subset_Ici.mpr ha)
  have hW_deriv : ∀ s ∈ Ici a, HasDerivWithinAt W (W' s) (Ici s) s := fun s hs ↦
    hasDerivWithinAt_coord (hx.hasDerivWithinAt_Ici (ha.trans hs)) 2
  have hW_le : ∀ s ∈ Ici a, W' s ≤ -r * W s + p.ε * p.κ * B₁ := fun s hs ↦ by
    have hx0 : 0 ≤ x s 0 := ODE.mem_nonnegOrthant_iff.mp (hx_nn s (ha.trans hs)) 0
    have hx1_le : x s 1 ≤ B₁ := by linarith [hB₁ s hs]
    have hεκ : 0 ≤ p.ε * p.κ := mul_nonneg hp.isNonneg.ε_nonneg hp.isNonneg.κ_nonneg
    dsimp only [W', W, r]
    rw [withinHostField_apply_two]
    have hmul : p.ε * p.κ * x s 1 ≤ p.ε * p.κ * B₁ := mul_le_mul_of_nonneg_left hx1_le hεκ
    linarith
  have haff := ODE.le_affine_exp_of_hasDerivWithinAt_le hr_pos hW_cont hW_deriv hW_le ht
  have hεc_eq : p.ε * p.κ * B₁ / r = p.κ * B₁ / p.c := by
    dsimp only [r]
    field_simp [hp.ε_pos.ne', hp.c_pos.ne']
  rw [hεc_eq] at haff
  exact haff

/-- Positively invariant compact sublevel region
`{x ∈ ODE.nonnegOrthant (Fin 3) | x 0 + x 1 ≤ B₁ ∧ x 2 ≤ B₂}` for the dissipative within-host
system. -/
def withinHostInvariantSet (B₁ B₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x ∈ ODE.nonnegOrthant (Fin 3) ∧ x 0 + x 1 ≤ B₁ ∧ x 2 ≤ B₂}

/-- Defining equality for `Cholera.withinHostInvariantSet`. -/
theorem withinHostInvariantSet_def (B₁ B₂ : ℝ) :
    withinHostInvariantSet B₁ B₂ =
      {x | x ∈ ODE.nonnegOrthant (Fin 3) ∧ x 0 + x 1 ≤ B₁ ∧ x 2 ≤ B₂} := rfl

@[simp, grind =]
theorem mem_withinHostInvariantSet_iff {B₁ B₂ : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ withinHostInvariantSet B₁ B₂ ↔
      x ∈ ODE.nonnegOrthant (Fin 3) ∧ x 0 + x 1 ≤ B₁ ∧ x 2 ≤ B₂ := Iff.rfl

/-- `Cholera.withinHostInvariantSet B₁ B₂` is contained in
`ODE.boxCube (Fin 3) 0 (max (max B₁ B₂) 0)`. -/
theorem withinHostInvariantSet_subset_boxCube (B₁ B₂ : ℝ) :
    withinHostInvariantSet B₁ B₂ ⊆ ODE.boxCube (Fin 3) 0 (max (max B₁ B₂) 0) := by
  intro x hx i
  rw [mem_withinHostInvariantSet_iff] at hx
  rcases hx with ⟨hnn, h01, hx2⟩
  have hx0 : 0 ≤ x 0 := ODE.mem_nonnegOrthant_iff.mp hnn 0
  have hx1 : 0 ≤ x 1 := ODE.mem_nonnegOrthant_iff.mp hnn 1
  have hx2_nn : 0 ≤ x 2 := ODE.mem_nonnegOrthant_iff.mp hnn 2
  have hB₁ : B₁ ≤ max (max B₁ B₂) 0 := (le_max_left B₁ B₂).trans (le_max_left _ _)
  have hB₂ : B₂ ≤ max (max B₁ B₂) 0 := (le_max_right B₁ B₂).trans (le_max_left _ _)
  fin_cases i <;> dsimp
  · exact ⟨hx0, by linarith⟩
  · exact ⟨hx1, by linarith⟩
  · exact ⟨hx2_nn, hx2.trans hB₂⟩

/-- `Cholera.withinHostInvariantSet B₁ B₂` is compact in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_withinHostInvariantSet (B₁ B₂ : ℝ) :
    IsCompact (withinHostInvariantSet B₁ B₂) := by
  have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous
  have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous
  have hclosed : IsClosed (withinHostInvariantSet B₁ B₂) := by
    rw [withinHostInvariantSet_def]
    exact (ODE.isClosed_nonnegOrthant (Fin 3)).inter
      ((isClosed_Iic.preimage (h0.add h1)).inter (isClosed_Iic.preimage h2))
  let M : ℝ := max (max B₁ B₂) 0
  refine Metric.isCompact_of_isClosed_isBounded hclosed
    (isBounded_iff_forall_norm_le.mpr ⟨3 * M, fun x hx ↦ ?_⟩)
  have hbox := withinHostInvariantSet_subset_boxCube B₁ B₂ hx
  have hM : 0 ≤ M := le_max_right _ _
  have hsq : ‖x‖ ^ 2 ≤ (3 * M) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have hc (i : Fin 3) : x i ^ 2 ≤ M ^ 2 := by
      have hi := ODE.mem_boxCube_iff.mp hbox i
      exact sq_le_sq.mpr (by rw [abs_of_nonneg hi.1, abs_of_nonneg hM]; exact hi.2)
    nlinarith [hc 0, hc 1, hc 2, sq_nonneg M]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma convex_comb_le_of_bounds {A C θ B : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hA : A ≤ B) (hC : C ≤ B) :
    C + (A - C) * θ ≤ B := by
  have h1 : (A - C) * θ ≤ (B - C) * θ := mul_le_mul_of_nonneg_right (by linarith) hθ0
  have h2 : (B - C) * θ ≤ B - C := by nlinarith
  linarith

private lemma affine_convex_comb_le {A C θ B : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hA : A ≤ B) (hC : C ≤ B) :
    A * θ + C * (1 - θ) ≤ B := by
  have h1 : A * θ ≤ B * θ := mul_le_mul_of_nonneg_right hA hθ0
  have h2 : C * (1 - θ) ≤ B * (1 - θ) := mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr hθ1)
  linarith

/-- **Positive invariance of `Cholera.withinHostInvariantSet B₁ B₂`**: whenever
`p.IsDissipativePos`, `p.Λ / min p.μ p.γ ≤ B₁`, and `p.κ * B₁ / p.c ≤ B₂`, any global forward
solution starting in `Cholera.withinHostInvariantSet B₁ B₂` remains in it for all `t ≥ 0`. -/
theorem withinHostInvariantSet_invariant {p : WithinHostParams} (hp : p.IsDissipativePos)
    {B₁ B₂ : ℝ} (hB₁ : p.Λ / min p.μ p.γ ≤ B₁) (hB₂ : p.κ * B₁ / p.c ≤ B₂)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ withinHostInvariantSet B₁ B₂)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsGlobalForwardODESol (withinHostField p) Set.univ x₀ x) :
    ∀ t ≥ (0 : ℝ), x t ∈ withinHostInvariantSet B₁ B₂ := by
  rw [mem_withinHostInvariantSet_iff] at hx₀
  rcases hx₀ with ⟨hx₀_nn, hx₀_01, hx₀_2⟩
  have hx_nn := withinHost_mem_nonnegOrthant_of_global hp.isNonneg hx₀_nn hx
  have hsum_le : ∀ s ≥ (0 : ℝ), x s 0 + x s 1 ≤ B₁ := fun s hs ↦ by
    have hexp := withinHost_global_sum_le_exp hp hx₀_nn hx hs
    have hθ0 : 0 ≤ Real.exp (-min p.μ p.γ * s) := (Real.exp_pos _).le
    have hθ1 : Real.exp (-min p.μ p.γ * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.min_μ_γ_pos.le) hs)
    exact hexp.trans (convex_comb_le_of_bounds hθ0 hθ1 hx₀_01 hB₁)
  intro t ht
  refine mem_withinHostInvariantSet_iff.mpr ⟨hx_nn t ht, hsum_le t ht, ?_⟩
  have htwo := withinHost_global_two_le_exp hp hx₀_nn hx le_rfl hsum_le ht
  rw [hx.apply_zero, sub_zero] at htwo
  have hθ0 : 0 ≤ Real.exp (-(p.ε * p.c) * t) := (Real.exp_pos _).le
  have hθ1 : Real.exp (-(p.ε * p.c) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_pos hp.ε_pos hp.c_pos).le) ht)
  exact htwo.trans (affine_convex_comb_le hθ0 hθ1 hx₀_2 hB₂)

/-- **Uniform compact box trapping for all `t ≥ 0`**: under `p.IsDissipativePos`, every global
forward solution starting at `x₀ ∈ ODE.nonnegOrthant (Fin 3)` stays in a single compact hypercube
`ODE.boxCube (Fin 3) 0 M` (`0 ≤ M`) for all `t ≥ 0`. -/
theorem withinHost_global_mem_boxCube {p : WithinHostParams} (hp : p.IsDissipativePos)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsGlobalForwardODESol (withinHostField p) Set.univ x₀ x) :
    ∃ M ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), x t ∈ ODE.boxCube (Fin 3) 0 M := by
  let B₁ : ℝ := max (x₀ 0 + x₀ 1) (p.Λ / min p.μ p.γ)
  let B₂ : ℝ := max (x₀ 2) (p.κ * B₁ / p.c)
  let M : ℝ := max (max B₁ B₂) 0
  have hB₁_ge : p.Λ / min p.μ p.γ ≤ B₁ := le_max_right _ _
  have hB₂_ge : p.κ * B₁ / p.c ≤ B₂ := le_max_right _ _
  have hx₀_inv : x₀ ∈ withinHostInvariantSet B₁ B₂ :=
    mem_withinHostInvariantSet_iff.mpr ⟨hx₀, le_max_left _ _, le_max_left _ _⟩
  refine ⟨M, le_max_right _ _, fun t ht ↦ ?_⟩
  exact withinHostInvariantSet_subset_boxCube B₁ B₂
    (withinHostInvariantSet_invariant hp hB₁_ge hB₂_ge hx₀_inv hx t ht)

/-- **Forward invariance of `Cholera.withinHostAbsorbingSet p` when `p.κ ≤ p.c`**: under
`p.IsDissipativePos` and `p.κ ≤ p.c`, every global forward solution starting inside
`Cholera.withinHostAbsorbingSet p` remains inside `Cholera.withinHostAbsorbingSet p` for all
`t ≥ 0`. -/
theorem withinHostAbsorbingSet_invariant_of_κ_le_c {p : WithinHostParams}
    (hp : p.IsDissipativePos) (hκc : p.κ ≤ p.c)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ withinHostAbsorbingSet p)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsGlobalForwardODESol (withinHostField p) Set.univ x₀ x) :
    ∀ t ≥ (0 : ℝ), x t ∈ withinHostAbsorbingSet p := by
  rw [mem_withinHostAbsorbingSet_iff] at hx₀
  let B₁ : ℝ := p.Λ / min p.μ p.γ + 1
  let B₂ : ℝ := p.κ * p.Λ / (p.c * min p.μ p.γ) + 1
  have hB₁ : p.Λ / min p.μ p.γ ≤ B₁ := le_add_of_nonneg_right zero_le_one
  have hB₂ : p.κ * B₁ / p.c ≤ B₂ := by
    have hsplit : p.κ * B₁ / p.c = p.κ * p.Λ / (p.c * min p.μ p.γ) + p.κ / p.c := by
      dsimp only [B₁]; field_simp [hp.c_pos.ne', hp.min_μ_γ_pos.ne']
    have hle1 : p.κ / p.c ≤ 1 := (div_le_one hp.c_pos).mpr hκc
    dsimp only [B₂]
    linarith
  have hx₀_inv : x₀ ∈ withinHostInvariantSet B₁ B₂ :=
    mem_withinHostInvariantSet_iff.mpr hx₀
  intro t ht
  exact mem_withinHostAbsorbingSet_iff.mpr
    (mem_withinHostInvariantSet_iff.mp
      (withinHostInvariantSet_invariant hp hB₁ hB₂ hx₀_inv hx t ht))

private lemma tendsto_const_mul_exp_neg_zero (c r : ℝ) (hr : 0 < r) :
    Tendsto (fun t ↦ c * Real.exp (-r * t)) atTop (𝓝 0) := by
  have hneg : Tendsto (fun t : ℝ ↦ -r * t) atTop atBot :=
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-r * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  simpa only [mul_zero] using hexp.const_mul c

/-- **Eventual asymptotic upper bound for `T + P`**: under `p.IsDissipativePos`, for every
`ε > 0`, eventually `x t 0 + x t 1 ≤ p.Λ / min p.μ p.γ + ε` as `t → ∞`. -/
theorem withinHost_eventually_sum_le_add {p : WithinHostParams} (hp : p.IsDissipativePos)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsGlobalForwardODESol (withinHostField p) Set.univ x₀ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in Filter.atTop, x t 0 + x t 1 ≤ p.Λ / min p.μ p.γ + ε := by
  have htend := tendsto_const_mul_exp_neg_zero
    (x₀ 0 + x₀ 1 - p.Λ / min p.μ p.γ) (min p.μ p.γ) hp.min_μ_γ_pos
  have hev : ∀ᶠ t in Filter.atTop,
      (x₀ 0 + x₀ 1 - p.Λ / min p.μ p.γ) * Real.exp (-min p.μ p.γ * t) < ε :=
    htend.eventually (gt_mem_nhds hε)
  filter_upwards [hev, eventually_ge_atTop (0 : ℝ)] with t hlt ht0
  exact (withinHost_global_sum_le_exp hp hx₀ hx ht0).trans (by linarith)

/-- **Eventual asymptotic upper bound for `W`**: under `p.IsDissipativePos`, for every `ε > 0`,
eventually `x t 2 ≤ p.κ * p.Λ / (p.c * min p.μ p.γ) + ε` as `t → ∞`. -/
theorem withinHost_eventually_two_le_add {p : WithinHostParams} (hp : p.IsDissipativePos)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsGlobalForwardODESol (withinHostField p) Set.univ x₀ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in Filter.atTop, x t 2 ≤ p.κ * p.Λ / (p.c * min p.μ p.γ) + ε := by
  let δ : ℝ := ε * p.c / (2 * (p.κ + 1))
  have hδ : 0 < δ := by
    have hκ1 : 0 < p.κ + 1 := by linarith [hp.isNonneg.κ_nonneg]
    exact div_pos (mul_pos hε hp.c_pos) (by positivity)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (withinHost_eventually_sum_le_add hp hx₀ hx hδ)
  let a : ℝ := max T₀ 0
  have ha0 : 0 ≤ a := le_max_right T₀ 0
  let B₁ : ℝ := p.Λ / min p.μ p.γ + δ
  have hB₁ : ∀ s ≥ a, x s 0 + x s 1 ≤ B₁ := fun s hs ↦ hT₀ s ((le_max_left T₀ 0).trans hs)
  have htail_base : p.κ * B₁ / p.c ≤ p.κ * p.Λ / (p.c * min p.μ p.γ) + ε / 2 := by
    have hsplit : p.κ * B₁ / p.c = p.κ * p.Λ / (p.c * min p.μ p.γ) + p.κ * δ / p.c := by
      dsimp only [B₁]; field_simp [hp.c_pos.ne', hp.min_μ_γ_pos.ne']
    have hκδ : p.κ * δ / p.c ≤ ε / 2 := by
      have hκ1 : 0 < p.κ + 1 := by linarith [hp.isNonneg.κ_nonneg]
      have hcalc : p.κ * δ / p.c = (p.κ / (p.κ + 1)) * (ε / 2) := by
        dsimp only [δ]; field_simp [hp.c_pos.ne', hκ1.ne']
      rw [hcalc]
      have hle1 : p.κ / (p.κ + 1) ≤ 1 := (div_le_one hκ1).mpr (by linarith)
      nlinarith
    linarith
  have htail_nonneg : 0 ≤ p.κ * B₁ / p.c := by
    have hB₁_nn : 0 ≤ B₁ :=
      add_nonneg (div_nonneg hp.isNonneg.Λ_nonneg hp.min_μ_γ_pos.le) hδ.le
    exact div_nonneg (mul_nonneg hp.isNonneg.κ_nonneg hB₁_nn) hp.c_pos.le
  have htend_shift : Tendsto (fun t ↦ x a 2 * Real.exp (-(p.ε * p.c) * (t - a))) atTop (𝓝 0) := by
    have hrew : (fun t ↦ x a 2 * Real.exp (-(p.ε * p.c) * (t - a))) =
        (fun t ↦ (x a 2 * Real.exp (p.ε * p.c * a)) * Real.exp (-(p.ε * p.c) * t)) := by
      ext t
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hrew]
    exact tendsto_const_mul_exp_neg_zero _ (p.ε * p.c) (mul_pos hp.ε_pos hp.c_pos)
  have hev : ∀ᶠ t in Filter.atTop,
      x a 2 * Real.exp (-(p.ε * p.c) * (t - a)) < ε / 2 :=
    htend_shift.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hev, eventually_ge_atTop a] with t hlt hta
  have htwo := withinHost_global_two_le_exp hp hx₀ hx ha0 hB₁ hta
  have h1m : 1 - Real.exp (-(p.ε * p.c) * (t - a)) ≤ 1 := by
    linarith [Real.exp_pos (-(p.ε * p.c) * (t - a))]
  have hprod : (p.κ * B₁ / p.c) * (1 - Real.exp (-(p.ε * p.c) * (t - a))) ≤
      p.κ * B₁ / p.c := by
    nlinarith
  linarith

/-- **Limsup upper bound for `T + P`**: under `p.IsDissipativePos`,
`Filter.limsup (fun t ↦ x t 0 + x t 1) Filter.atTop ≤ p.Λ / min p.μ p.γ`. -/
theorem withinHost_limsup_sum_le {p : WithinHostParams} (hp : p.IsDissipativePos)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsGlobalForwardODESol (withinHostField p) Set.univ x₀ x) :
    Filter.limsup (fun t ↦ x t 0 + x t 1) Filter.atTop ≤ p.Λ / min p.μ p.γ := by
  have hx_nn := withinHost_mem_nonnegOrthant_of_global hp.isNonneg hx₀ hx
  have hlow : ∀ᶠ t in Filter.atTop, (0 : ℝ) ≤ x t 0 + x t 1 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have htnn := hx_nn t ht
    exact add_nonneg (ODE.mem_nonnegOrthant_iff.mp htnn 0) (ODE.mem_nonnegOrthant_iff.mp htnn 1)
  have hcb : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun t ↦ x t 0 + x t 1) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop hlow
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  exact Filter.limsup_le_of_le hcb (withinHost_eventually_sum_le_add hp hx₀ hx hε)

/-- **Limsup upper bound for `W`**: under `p.IsDissipativePos`,
`Filter.limsup (fun t ↦ x t 2) Filter.atTop ≤ p.κ * p.Λ / (p.c * min p.μ p.γ)`. -/
theorem withinHost_limsup_two_le {p : WithinHostParams} (hp : p.IsDissipativePos)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsGlobalForwardODESol (withinHostField p) Set.univ x₀ x) :
    Filter.limsup (fun t ↦ x t 2) Filter.atTop ≤ p.κ * p.Λ / (p.c * min p.μ p.γ) := by
  have hx_nn := withinHost_mem_nonnegOrthant_of_global hp.isNonneg hx₀ hx
  have hlow : ∀ᶠ t in Filter.atTop, (0 : ℝ) ≤ x t 2 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact ODE.mem_nonnegOrthant_iff.mp (hx_nn t ht) 2
  have hcb : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun t ↦ x t 2) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop hlow
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  exact Filter.limsup_le_of_le hcb (withinHost_eventually_two_le_add hp hx₀ hx hε)

/-- **Theorem 1 (Repaired Absorbing Set — filter form)**: under `p.IsDissipativePos`, every
global forward solution starting in `ODE.nonnegOrthant (Fin 3)` eventually enters and remains in
`Cholera.withinHostAbsorbingSet p`. -/
theorem withinHost_eventually_mem_absorbingSet {p : WithinHostParams} (hp : p.IsDissipativePos)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsGlobalForwardODESol (withinHostField p) Set.univ x₀ x) :
    ∀ᶠ t in Filter.atTop, x t ∈ withinHostAbsorbingSet p := by
  have hx_nn := withinHost_mem_nonnegOrthant_of_global hp.isNonneg hx₀ hx
  have h01 := withinHost_eventually_sum_le_add hp hx₀ hx zero_lt_one
  have h2 := withinHost_eventually_two_le_add hp hx₀ hx zero_lt_one
  filter_upwards [eventually_ge_atTop (0 : ℝ), h01, h2] with t ht hsum htwo
  exact mem_withinHostAbsorbingSet_iff.mpr ⟨hx_nn t ht, hsum, htwo⟩

/-- **Theorem 1 (Repaired Absorbing Set — explicit entry time)**: under `p.IsDissipativePos`,
for every global forward solution starting in `ODE.nonnegOrthant (Fin 3)`, there exists `t₁ ≥ 0`
such that `x t ∈ Cholera.withinHostAbsorbingSet p` for all `t ≥ t₁`. -/
theorem withinHost_exists_absorbing_time {p : WithinHostParams} (hp : p.IsDissipativePos)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsGlobalForwardODESol (withinHostField p) Set.univ x₀ x) :
    ∃ t₁ ≥ (0 : ℝ), ∀ t ≥ t₁, x t ∈ withinHostAbsorbingSet p := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (withinHost_eventually_mem_absorbingSet hp hx₀ hx)
  exact ⟨max t₀ 0, le_max_right t₀ 0, fun t ht ↦ ht₀ t ((le_max_left t₀ 0).trans ht)⟩

/-! ## 4. Counterexample to the Original Absorbing Set Formula and Benchmark -/

/-- Whenever `p.μ ≠ 0`, the infection-free stationary state `E₀ = (Λ / μ, 0, 0)` is a zero of the
full 3D within-host vector field `Cholera.withinHostField p`. -/
theorem withinHostField_dfe_eq_zero {p : WithinHostParams} (hμ : p.μ ≠ 0) :
    withinHostField p (WithLp.toLp 2 ![p.Λ / p.μ, 0, 0]) = 0 := by
  ext i
  fin_cases i
  · change withinHostField p (WithLp.toLp 2 ![p.Λ / p.μ, 0, 0]) 0 = 0
    rw [withinHostField_apply_zero]
    change p.Λ - p.μ * (p.Λ / p.μ) - p.α * (0 : ℝ) ^ 2 * (p.Λ / p.μ) = 0
    rw [mul_div_cancel₀ _ hμ]
    ring
  · change withinHostField p (WithLp.toLp 2 ![p.Λ / p.μ, 0, 0]) 1 = 0
    rw [withinHostField_apply_one]
    change p.α * (0 : ℝ) ^ 2 * (p.Λ / p.μ) - p.γ * 0 - p.δ * 0 * 0 = 0
    ring
  · change withinHostField p (WithLp.toLp 2 ![p.Λ / p.μ, 0, 0]) 2 = 0
    rw [withinHostField_apply_two]
    change p.ε * (p.κ * (0 : ℝ) - p.c * 0) = 0
    ring

/-- **Standing-assumption counterexample to `Cholera.withinHostAbsorbingSetOrig`**: there exist
strictly positive parameters `p` (`p.IsPos`, with slow immune scale `p.ε = 1 / 10`), an initial
state `x₀ ∈ ODE.nonnegOrthant (Fin 3)`, and its unique global forward solution `x` in
`ODE.nonnegOrthant (Fin 3)` that never enters `Cholera.withinHostAbsorbingSetOrig p`. -/
theorem not_absorbing_withinHostAbsorbingSetOrig :
    ∃ p : WithinHostParams, ∃ x₀ : EuclideanSpace ℝ (Fin 3), ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      p.IsPos ∧ x₀ ∈ ODE.nonnegOrthant (Fin 3) ∧
      ODE.IsGlobalForwardODESol (withinHostField p) (ODE.nonnegOrthant (Fin 3)) x₀ x ∧
      ∀ t ≥ (0 : ℝ), x t ∉ withinHostAbsorbingSetOrig p := by
  let p : WithinHostParams := ⟨10, 1, 1, 1, 1, 1 / 10, 1, 1⟩
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![10, 0, 0]
  let x : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ x₀
  have hp : p.IsPos := by rw [WithinHostParams.isPos_iff]; norm_num
  have hx₀_nn : x₀ ∈ ODE.nonnegOrthant (Fin 3) := fun i ↦ by
    fin_cases i <;> dsimp [x₀] <;> norm_num
  have hvf : withinHostField p x₀ = 0 := by
    simpa only [x₀, show p.Λ / p.μ = 10 by dsimp [p]; norm_num] using
      withinHostField_dfe_eq_zero hp.μ_pos.ne'
  have hx_sol : ODE.IsGlobalForwardODESol (withinHostField p) (ODE.nonnegOrthant (Fin 3)) x₀ x :=
    ⟨rfl, fun _ _ ↦ hx₀_nn, fun t _ ↦ by
      simpa only [x, hvf] using hasDerivWithinAt_const t (Ici (0 : ℝ)) x₀⟩
  refine ⟨p, x₀, x, hp, hx₀_nn, hx_sol, fun t _ hmem ↦ ?_⟩
  rw [mem_withinHostAbsorbingSetOrig_iff] at hmem
  have hsum : x t 0 + x t 1 ≤ p.Λ / (p.μ + p.γ) + 1 := hmem.2.1
  have hx_eval : x t 0 + x t 1 = 10 := by
    change (10 : ℝ) + 0 = 10
    norm_num
  have hrhs : p.Λ / (p.μ + p.γ) + 1 = 6 := by dsimp [p]; norm_num
  linarith

/-- **Standing-assumption counterexample on `Cholera.choleraSimParams`**: even for the paper's
own simulation parameter vector `Cholera.choleraSimParams` (`ε = 0.05`,
`Cholera.choleraSimParams_isPos`), the infection-free equilibrium `(Λ / μ, 0, 0) = (10, 0, 0)` is a
global nonnegative stationary solution that never enters
`Cholera.withinHostAbsorbingSetOrig choleraSimParams`. -/
theorem not_absorbing_withinHostAbsorbingSetOrig_simParams :
    ∃ x₀ : EuclideanSpace ℝ (Fin 3), ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      x₀ ∈ ODE.nonnegOrthant (Fin 3) ∧
      ODE.IsGlobalForwardODESol (withinHostField choleraSimParams)
        (ODE.nonnegOrthant (Fin 3)) x₀ x ∧
      ∀ t ≥ (0 : ℝ), x t ∉ withinHostAbsorbingSetOrig choleraSimParams := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![10, 0, 0]
  let x : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ x₀
  have hx₀_nn : x₀ ∈ ODE.nonnegOrthant (Fin 3) := fun i ↦ by
    fin_cases i <;> dsimp [x₀] <;> norm_num
  have hdfe_eq : choleraSimParams.Λ / choleraSimParams.μ = 10 := by
    rw [choleraSimParams_Λ, choleraSimParams_μ]
    norm_num
  have hvf : withinHostField choleraSimParams x₀ = 0 := by
    simpa only [x₀, hdfe_eq] using
      withinHostField_dfe_eq_zero choleraSimParams_isPos.μ_pos.ne'
  have hx_sol : ODE.IsGlobalForwardODESol (withinHostField choleraSimParams)
      (ODE.nonnegOrthant (Fin 3)) x₀ x :=
    ⟨rfl, fun _ _ ↦ hx₀_nn, fun t _ ↦ by
      simpa only [x, hvf] using hasDerivWithinAt_const t (Ici (0 : ℝ)) x₀⟩
  refine ⟨x₀, x, hx₀_nn, hx_sol, fun t _ hmem ↦ ?_⟩
  rw [mem_withinHostAbsorbingSetOrig_iff] at hmem
  have hsum : x t 0 + x t 1 ≤
      choleraSimParams.Λ / (choleraSimParams.μ + choleraSimParams.γ) + 1 := hmem.2.1
  have hx_eval : x t 0 + x t 1 = 10 := by
    change (10 : ℝ) + 0 = 10
    norm_num
  have hrhs : choleraSimParams.Λ / (choleraSimParams.μ + choleraSimParams.γ) + 1 = 8 / 3 := by
    rw [choleraSimParams_Λ, choleraSimParams_μ, choleraSimParams_γ]
    norm_num
  linarith

/-- **Numerical simulation dynamics benchmark (`Cholera.choleraSimParams`)**: for every
nonnegative initial condition `x₀ ∈ ODE.nonnegOrthant (Fin 3)`,
`Cholera.withinHostField choleraSimParams` admits a unique global forward solution in
`ODE.nonnegOrthant (Fin 3)` that is eventually absorbed into
`Cholera.withinHostAbsorbingSet choleraSimParams` (satisfying `x t 0 + x t 1 ≤ 11` and
`x t 2 ≤ 21`). -/
theorem choleraSimParams_dynamics_benchmark
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsGlobalForwardODESol (withinHostField choleraSimParams)
        (ODE.nonnegOrthant (Fin 3)) x₀ x ∧
      (∀ y : ℝ → EuclideanSpace ℝ (Fin 3),
        ODE.IsGlobalForwardODESol (withinHostField choleraSimParams)
          (ODE.nonnegOrthant (Fin 3)) x₀ y → Set.EqOn y x (Set.Ici 0)) ∧
      (∀ᶠ t in Filter.atTop,
        x t ∈ withinHostAbsorbingSet choleraSimParams ∧ x t 0 + x t 1 ≤ 11 ∧ x t 2 ≤ 21) := by
  have hp_diss : choleraSimParams.IsDissipativePos := choleraSimParams_isPos.isDissipativePos
  obtain ⟨x, hx, huniq⟩ := withinHost_existsUnique_nonneg_global_sol hp_diss.isNonneg hx₀
  have hev := withinHost_eventually_mem_absorbingSet hp_diss hx₀
    (hx.mono_domain (Set.subset_univ _))
  have h01_eq : choleraSimParams.Λ / min choleraSimParams.μ choleraSimParams.γ + 1 = 11 := by
    rw [choleraSimParams_Λ, choleraSimParams_μ, choleraSimParams_γ]
    norm_num
  have h2_eq : choleraSimParams.κ * choleraSimParams.Λ /
      (choleraSimParams.c * min choleraSimParams.μ choleraSimParams.γ) + 1 = 21 := by
    rw [choleraSimParams_κ, choleraSimParams_Λ, choleraSimParams_c,
      choleraSimParams_μ, choleraSimParams_γ]
    norm_num
  refine ⟨x, hx, huniq, ?_⟩
  filter_upwards [hev] with t ht
  have ht' := mem_withinHostAbsorbingSet_iff.mp ht
  exact ⟨ht, h01_eq ▸ ht'.2.1, h2_eq ▸ ht'.2.2⟩

/-- **Benchmark instantiation at `(T₀, P₀, W₀) = (0.5, 0.9, 0.9)`**: the numerical simulation
initial condition from Section 2.3.1 lies in `ODE.nonnegOrthant (Fin 3)` and generates a unique
global nonnegative trajectory eventually satisfying `T + P ≤ 11` and `W ≤ 21`. -/
theorem choleraSimInit_dynamics_benchmark :
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(0.5 : ℝ), 0.9, 0.9]
    x₀ ∈ ODE.nonnegOrthant (Fin 3) ∧
      ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
        ODE.IsGlobalForwardODESol (withinHostField choleraSimParams)
          (ODE.nonnegOrthant (Fin 3)) x₀ x ∧
        (∀ᶠ t in Filter.atTop,
          x t ∈ withinHostAbsorbingSet choleraSimParams ∧ x t 0 + x t 1 ≤ 11 ∧ x t 2 ≤ 21) := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(0.5 : ℝ), 0.9, 0.9]
  have hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3) := fun i ↦ by
    fin_cases i <;> dsimp [x₀] <;> norm_num
  obtain ⟨x, hx, _, hev⟩ := choleraSimParams_dynamics_benchmark hx₀
  exact ⟨hx₀, x, hx, hev⟩

end

end Papers.arxiv_2105_12675.Cholera

end
