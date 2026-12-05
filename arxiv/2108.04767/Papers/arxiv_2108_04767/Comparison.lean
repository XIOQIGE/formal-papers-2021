module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Michel Grundland, "Symmetries and
   Riemann Invariants", arXiv:2108.04767 (v1), https://arxiv.org/abs/2108.04767. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04767.Characteristics
public import Papers.arxiv_2108_04767.Rectification
public import Papers.arxiv_2108_04767.SymmetryReduction
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Relation Between Generalized Characteristics and Symmetry Reduction

This module unifies the generalized method of characteristics and the conditional symmetry
reduction method for multiple Riemann `k`-wave solutions of homogeneous first-order
hydrodynamic-type PDE systems from A. Michel Grundland, *Symmetries and Riemann Invariants*
(`arXiv:2108.04767v1`).

We establish both directions of the comparison stated in the study's objective and concluding
synthesis:
1. **Inclusion of generalized characteristics in conditional symmetry reduction**: in the
   homogeneous linear-invariant setting (`ψ^s(r) = r^s`), every Riemann `k`-wave constructed via
   the wave relation, holonomic parametrization, and Pfaffian wave system automatically satisfies
   the wave tangent-map decomposition, has differential rank at most `k`, solves the hydrodynamic
   system, is invariant under all `p - k` canonical horizontal symmetry generators, and transforms
   under coordinate rectification into a solution of the overdetermined conditional symmetry
   system. Moreover, around `x = 0`, `localKWaveSolution` simultaneously realizes local existence,
   uniqueness, rank bound, canonical symmetry invariance, and exact equivalence between the
   original hydrodynamic PDE and the rectified conditional symmetry system.
2. **Strict enlargement by relaxing differential constraints**: we construct an explicit
   non-degenerate three-variable two-component (`p = 3, q = 2`) nonlinear hydrodynamic system and
   a genuine rank-`2` Riemann double-wave solution (`k = 2`) obtained via the conditional symmetry
   system whose wave covectors satisfy the wave relation and have globally invertible leading wave
   matrix `Λ(u) = 1`, yet violate the hodograph involutivity condition, violate the second-order
   linear differential constraints for every choice of coefficients `α, β` on every neighborhood
   of `0`, and admit no uncoupled Pfaffian wave representation.

All definitions and proofs in this module rely solely on standard Lean axioms.

## Source correspondence

- `homogeneousImplicitHodographEq_iff`, `satisfiesKWaveEq_of_homogeneousImplicitHodographEq`,
  `satisfiesImplicitHodographEq_of_satisfiesKWaveEq`,
  `satisfiesPfaffianWaveSystem_of_decoupledKWave`,
  `conditionalSymmetrySystem_of_characteristicsKWave`,
  `conditionalSymmetrySystem_of_homogeneousImplicitCharacteristics`,
  `exists_open_nhds_localKWave_conditionalSymmetry_iff`: exact relation between the generalized
  method of characteristics (`eqs. (1.5)–(1.12)`) and the conditional symmetry reduction method
  (`eqs. (2.1)–(2.17)`) (`conference_pavel2021.tex`, Objective line 170 and lines 430–441).
- `relaxationMatrix`, `relaxationWave`, `relaxationGamma`, `relaxationDomain`,
  `relaxationRectifiedDomain`, `relaxationSolution`, `satisfiesWaveRelation_relaxation`,
  `satisfiesHolonomicParametrization_relaxation`, `isUnit_leadingWaveMatrix_relaxation`,
  `satisfiesKWaveEq_relaxationSolution`, `isUnit_phiMatrix_relaxationSolution`,
  `finrank_fderiv_relaxationSolution_zero`, `isGraphTangentOn_relaxationSolution`,
  `satisfiesHydrodynamicSystem_relaxationSolution`,
  `satisfiesConditionalSymmetrySystem_relaxation`,
  `not_satisfiesSecondOrderWaveConstraint_relaxation`,
  `not_satisfiesHodographInvolutivity_relaxation_nhds`,
  `not_satisfiesHodographInvolutivity_relaxation`,
  `not_satisfiesPfaffianWaveSystem_relaxation`,
  `exists_conditionalSymmetryKWave_not_secondOrderConstrained`: strict enlargement of the class
  of Riemann `k`-wave solutions through relaxation of the differential constraints `eqs. (1.7)`
  and `(1.10)` (`conference_pavel2021.tex`, lines 439–441).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_04767

open scoped Matrix Topology ContDiff

/-! ### Bridge from generalized characteristics to conditional symmetry reduction -/

/-- Equivalence between the homogeneous implicit hodograph equation (`psi s r = r s`) for
`lam s ∘ f` and the vector identity `riemannInvariants lam x (f (rMap x)) = rMap x` on `E`. -/
theorem homogeneousImplicitHodographEq_iff {p q k : ℕ}
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (f : (Fin k → ℝ) → (Fin q → ℝ))
    (rMap : (Fin p → ℝ) → (Fin k → ℝ)) (E : Set (Fin p → ℝ)) :
    SatisfiesImplicitHodographEq (fun s r ↦ lam s (f r)) (fun s r ↦ r s) rMap E ↔
      ∀ x ∈ E, riemannInvariants lam x (f (rMap x)) = rMap x := by
  rw [implicitHodographEq_iff_riemannInvariant_eq]
  exact forall₂_congr fun _ _ ↦ by simp [funext_iff]

/-- Any solution `rMap` of the homogeneous implicit hodograph equation yields a composite state
`u x = f (rMap x)` solving `SatisfiesKWaveEq lam f u E` with `riemannInvariants lam x (u x) =
rMap x`. -/
theorem satisfiesKWaveEq_of_homogeneousImplicitHodographEq {p q k : ℕ}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    {rMap : (Fin p → ℝ) → (Fin k → ℝ)} {E : Set (Fin p → ℝ)}
    (himp : SatisfiesImplicitHodographEq (fun s r ↦ lam s (f r)) (fun s r ↦ r s) rMap E) :
    SatisfiesKWaveEq lam f (fun x ↦ f (rMap x)) E ∧
      ∀ x ∈ E, riemannInvariants lam x (f (rMap x)) = rMap x := by
  have hr := (homogeneousImplicitHodographEq_iff lam f rMap E).mp himp
  exact ⟨(satisfiesKWaveEq_iff lam f _ E).mpr fun x hx ↦ by rw [hr x hx], hr⟩

/-- Conversely, for any solution `u` of `SatisfiesKWaveEq lam f u E`, the linear Riemann-invariant
map `x ↦ riemannInvariants lam x (u x)` solves the homogeneous implicit hodograph equation on
`E`. -/
theorem satisfiesImplicitHodographEq_of_satisfiesKWaveEq {p q k : ℕ}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {E : Set (Fin p → ℝ)}
    (hwave : SatisfiesKWaveEq lam f u E) :
    SatisfiesImplicitHodographEq (fun s r ↦ lam s (f r)) (fun s r ↦ r s)
      (fun x ↦ riemannInvariants lam x (u x)) E := by
  rw [homogeneousImplicitHodographEq_iff]
  exact fun x hx ↦ by rw [← (satisfiesKWaveEq_iff lam f u E).mp hwave x hx]

/-- Decoupled-speed specialization (including all simple waves `k = 1`): if `rMap` solves the
homogeneous implicit hodograph equation on an open set `E` and the pulled-back wave covectors
`r ↦ lam s (f r)` have vanishing off-diagonal partial derivatives (`s ≠ ℓ`) and nonvanishing
diagonal characteristic denominators, then `rMap` automatically satisfies
`SatisfiesPfaffianWaveSystem`. -/
theorem satisfiesPfaffianWaveSystem_of_decoupledKWave {p q k : ℕ}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    {rMap : (Fin p → ℝ) → (Fin k → ℝ)} {E : Set (Fin p → ℝ)} (hE : IsOpen E)
    (himp : SatisfiesImplicitHodographEq (fun s r ↦ lam s (f r)) (fun s r ↦ r s) rMap E)
    (hr : ∀ x ∈ E, DifferentiableAt ℝ rMap x)
    (hlam_diff : ∀ x ∈ E, ∀ s : Fin k, DifferentiableAt ℝ (fun r ↦ lam s (f r)) (rMap x))
    (hoff : ∀ x ∈ E, ∀ s ℓ : Fin k, s ≠ ℓ → coordDeriv (fun r ↦ lam s (f r)) (rMap x) ℓ = 0)
    (hden : ∀ x ∈ E, ∀ s : Fin k,
      1 - ∑ μ : Fin p, coordDeriv (fun r ↦ lam s (f r)) (rMap x) s μ * x μ ≠ 0) :
    SatisfiesPfaffianWaveSystem
      (fun s x ↦ (1 - ∑ μ : Fin p, coordDeriv (fun r ↦ lam s (f r)) (rMap x) s μ * x μ)⁻¹)
      (fun s r ↦ lam s (f r)) rMap E := by
  have hpsi_diff : ∀ x ∈ E, ∀ s : Fin k, DifferentiableAt ℝ (fun r : Fin k → ℝ ↦ r s) (rMap x) :=
    fun _ _ s ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) s).differentiableAt
  have hpsi_diag : ∀ (r : Fin k → ℝ) (s : Fin k), coordDeriv (fun r' : Fin k → ℝ ↦ r' s) r s = 1 :=
    fun r s ↦ by simpa using coordDeriv_proj r s s
  have hpsi_off : ∀ (r : Fin k → ℝ) (s ℓ : Fin k), s ≠ ℓ →
      coordDeriv (fun r' : Fin k → ℝ ↦ r' s) r ℓ = 0 := fun r s ℓ hsℓ ↦ by
    simpa [Pi.single_apply, hsℓ] using coordDeriv_proj r ℓ s
  have hpf := satisfiesPfaffianWaveSystem_of_implicitHodographEq
    (a := fun _ _ _ ↦ 0) (b := fun _ _ _ ↦ 0) hE himp hr hlam_diff hpsi_diff
    (fun x hx s ℓ hsℓ ↦ by rw [hoff x hx s ℓ hsℓ]; simp)
    (fun x _ s ℓ hsℓ ↦ by rw [hpsi_off (rMap x) s ℓ hsℓ]; simp)
    (fun x hx s ↦ by rw [hpsi_diag (rMap x) s]; exact hden x hx s)
  simp_rw [hpsi_diag] at hpf
  exact hpf

/-- Complete inclusion of homogeneous generalized-characteristics Riemann `k`-waves into the
conditional symmetry reduction framework: if `(lam, gamma)` satisfies `SatisfiesWaveRelation` on
`B`, `f` is a holonomic parametrization on `U` with `f '' U ⊆ B`, and `u` solves
`SatisfiesKWaveEq lam f u E` on an open set `E` whose linear Riemann-invariant map solves
`SatisfiesPfaffianWaveSystem` with invertible `leadingWaveMatrix` and `phiMatrix`, then `u`
simultaneously satisfies `HasWaveTangentDecomposition`, has differential rank at most `k`, solves
`SatisfiesHydrodynamicSystem`, is tangent to every canonical horizontal symmetry field, and yields
a rectified profile solving `SatisfiesConditionalSymmetrySystem`. -/
theorem conditionalSymmetrySystem_of_characteristicsKWave {p q k : ℕ} (hk : k ≤ p)
    {A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {xi : Fin k → (Fin p → ℝ) → ℝ} {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)}
    {gamma : Fin k → (Fin q → ℝ) → (Fin q → ℝ)}
    {B : Set (Fin q → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)} {U : Set (Fin k → ℝ)}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {E : Set (Fin p → ℝ)}
    (hE : IsOpen E) (hw : SatisfiesWaveRelation A lam gamma B)
    (hhol : SatisfiesHolonomicParametrization gamma f U) (hfB : ∀ r ∈ U, f r ∈ B)
    (hwave : SatisfiesKWaveEq lam f u E) (hrU : ∀ x ∈ E, riemannInvariants lam x (u x) ∈ U)
    (hpf : SatisfiesPfaffianWaveSystem xi (fun s r ↦ lam s (f r))
      (fun x ↦ riemannInvariants lam x (u x)) E)
    (hlam_diff : ∀ x ∈ E, ∀ s : Fin k, DifferentiableAt ℝ (lam s) (u x))
    (hΛ : ∀ x ∈ E, IsUnit (leadingWaveMatrix hk lam (u x)))
    (hphi : ∀ x ∈ E, IsUnit (phiMatrix lam f x (u x))) :
    HasWaveTangentDecomposition xi lam gamma u E ∧
      (∀ x ∈ E, Module.finrank ℝ (LinearMap.range (fderiv ℝ u x).toLinearMap) ≤ k) ∧
      SatisfiesHydrodynamicSystem A u E ∧
      (∀ a : Fin (p - k), IsGraphTangentOn (canonicalSymmetryField hk lam a) u E) ∧
      SatisfiesConditionalSymmetrySystem hk A lam (fun barX ↦ f (leadingProj hk barX))
        ((fun x ↦ rectifiedSpaceCoord hk lam x (u x)) '' E) := by
  let rMap : (Fin p → ℝ) → (Fin k → ℝ) := fun x ↦ riemannInvariants lam x (u x)
  have htan_comp := hasWaveTangentDecomposition_of_characteristics hhol hpf hrU
  have hwave_pt : ∀ x ∈ E, u x = f (rMap x) := (satisfiesKWaveEq_iff lam f u E).mp hwave
  have htan : HasWaveTangentDecomposition xi lam gamma u E := by
    rw [hasWaveTangentDecomposition_iff] at htan_comp ⊢
    intro x hx
    obtain ⟨hfc_diff, hfc_deriv⟩ := htan_comp x hx
    have hev : u =ᶠ[𝓝 x] fun y ↦ f (rMap y) := Filter.eventually_of_mem (hE.mem_nhds hx) hwave_pt
    refine ⟨hfc_diff.congr_of_eventuallyEq hev, fun μ ↦ ?_⟩
    rw [coordDeriv_apply, hev.fderiv_eq, ← coordDeriv_apply, hfc_deriv μ, ← hwave_pt x hx]
  have hu_diff : ∀ x ∈ E, DifferentiableAt ℝ u x := fun x hx ↦
    ((hasWaveTangentDecomposition_iff xi lam gamma u E).mp htan x hx).1
  have hf_diff : ∀ x ∈ E, DifferentiableAt ℝ f (riemannInvariants lam x (u x)) := fun x hx ↦
    ((satisfiesHolonomicParametrization_iff gamma f U).mp hhol _ (hrU x hx)).1
  have hhydro : SatisfiesHydrodynamicSystem A u E :=
    satisfiesHydrodynamicSystem_of_waveTangentDecomposition hw
      (fun x hx ↦ by rw [hwave_pt x hx]; exact hfB (rMap x) (hrU x hx)) htan
  have hsymm : ∀ a : Fin (p - k), IsGraphTangentOn (canonicalSymmetryField hk lam a) u E := by
    intro a; rw [canonicalSymmetryField_def]
    exact isGraphTangentOn_of_waveOrthogonal hE hwave hu_diff hlam_diff hf_diff hphi
      (fun x hx b j ↦ sum_lam_mul_canonicalSymmetryDir_eq_zero hk (hΛ x hx) j b) a
  exact ⟨htan, fun x hx ↦ finrank_range_fderiv_le_of_hasWaveTangentDecomposition htan hx, hhydro,
    hsymm, (satisfiesHydrodynamicSystem_kWave_iff_conditionalSymmetrySystem hk A hE hwave hu_diff
      hf_diff hlam_diff hΛ hphi).mp hhydro⟩

/-- Direct formulation starting from a map `rMap` solving the homogeneous implicit hodograph
system (`psi s r = r s`) and the Pfaffian wave system: the composite state `u x = f (rMap x)`
solves `SatisfiesKWaveEq`, `SatisfiesHydrodynamicSystem`, canonical horizontal symmetry tangency,
and the rectified `SatisfiesConditionalSymmetrySystem`. -/
theorem conditionalSymmetrySystem_of_homogeneousImplicitCharacteristics {p q k : ℕ} (hk : k ≤ p)
    {A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {xi : Fin k → (Fin p → ℝ) → ℝ} {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)}
    {gamma : Fin k → (Fin q → ℝ) → (Fin q → ℝ)}
    {B : Set (Fin q → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)} {U : Set (Fin k → ℝ)}
    {rMap : (Fin p → ℝ) → (Fin k → ℝ)} {E : Set (Fin p → ℝ)}
    (hE : IsOpen E) (hw : SatisfiesWaveRelation A lam gamma B)
    (hhol : SatisfiesHolonomicParametrization gamma f U) (hfB : ∀ r ∈ U, f r ∈ B)
    (hrU : ∀ x ∈ E, rMap x ∈ U)
    (himp : SatisfiesImplicitHodographEq (fun s r ↦ lam s (f r)) (fun s r ↦ r s) rMap E)
    (hpf : SatisfiesPfaffianWaveSystem xi (fun s r ↦ lam s (f r)) rMap E)
    (hlam_diff : ∀ x ∈ E, ∀ s : Fin k, DifferentiableAt ℝ (lam s) (f (rMap x)))
    (hΛ : ∀ x ∈ E, IsUnit (leadingWaveMatrix hk lam (f (rMap x))))
    (hphi : ∀ x ∈ E, IsUnit (phiMatrix lam f x (f (rMap x)))) :
    SatisfiesKWaveEq lam f (fun x ↦ f (rMap x)) E ∧
      SatisfiesHydrodynamicSystem A (fun x ↦ f (rMap x)) E ∧
      (∀ a : Fin (p - k),
        IsGraphTangentOn (canonicalSymmetryField hk lam a) (fun x ↦ f (rMap x)) E) ∧
      SatisfiesConditionalSymmetrySystem hk A lam (fun barX ↦ f (leadingProj hk barX))
        ((fun x ↦ rectifiedSpaceCoord hk lam x (f (rMap x))) '' E) := by
  obtain ⟨hwave, hr_eq⟩ := satisfiesKWaveEq_of_homogeneousImplicitHodographEq himp
  have hpf' : SatisfiesPfaffianWaveSystem xi (fun s r ↦ lam s (f r))
      (fun x ↦ riemannInvariants lam x (f (rMap x))) E := by
    rw [satisfiesPfaffianWaveSystem_iff] at hpf ⊢
    intro x hx
    obtain ⟨hrd, hpfx⟩ := hpf x hx
    have hev : (fun y ↦ riemannInvariants lam y (f (rMap y))) =ᶠ[𝓝 x] rMap :=
      Filter.eventually_of_mem (hE.mem_nhds hx) hr_eq
    refine ⟨hrd.congr_of_eventuallyEq hev, fun s μ ↦ ?_⟩
    rw [coordDeriv_apply, hev.fderiv_eq, ← coordDeriv_apply, hr_eq x hx]; exact hpfx s μ
  have hbridge := conditionalSymmetrySystem_of_characteristicsKWave hk hE hw hhol hfB hwave
    (fun x hx ↦ by rw [hr_eq x hx]; exact hrU x hx) hpf' hlam_diff hΛ hphi
  exact ⟨hwave, hbridge.2.2.1, hbridge.2.2.2.1, hbridge.2.2.2.2⟩

private lemma continuousAt_sum_real {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    {g : ι → X → ℝ} {x₀ : X} (hg : ∀ i ∈ s, ContinuousAt (g i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, g i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    have h := (hg a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))
    rw [Pi.add_def] at h; simpa only [Finset.sum_insert ha] using h

private lemma continuousAt_prod_real {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    {g : ι → X → ℝ} {x₀ : X} (hg : ∀ i ∈ s, ContinuousAt (g i) x₀) :
    ContinuousAt (fun x ↦ ∏ i ∈ s, g i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    have h := (hg a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))
    rw [Pi.mul_def] at h; simpa only [Finset.prod_insert ha] using h

private theorem eventually_isUnit_leadingWaveMatrix_nhds_zero {p q k : ℕ} (hk : k ≤ p)
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {u : (Fin p → ℝ) → (Fin q → ℝ)}
    (hu : ContinuousAt u 0) (hlam : ∀ s : Fin k, ContinuousAt (lam s) (u 0))
    (hΛ0 : IsUnit (leadingWaveMatrix hk lam (u 0))) :
    ∀ᶠ x in 𝓝 (0 : Fin p → ℝ), IsUnit (leadingWaveMatrix hk lam (u x)) := by
  have hentry : ∀ j ℓ : Fin k,
      ContinuousAt (fun x : Fin p → ℝ ↦ leadingWaveMatrix hk lam (u x) j ℓ) 0 := fun j ℓ ↦ by
    simp_rw [leadingWaveMatrix_apply]
    exact ((continuous_apply (Fin.castLE hk ℓ)).continuousAt.comp (hlam j)).comp hu
  have hdet : ContinuousAt (fun x : Fin p → ℝ ↦ (leadingWaveMatrix hk lam (u x)).det) 0 := by
    rw [show (fun x : Fin p → ℝ ↦ (leadingWaveMatrix hk lam (u x)).det) = fun x ↦
      ∑ σ : Equiv.Perm (Fin k),
        Equiv.Perm.sign σ • ∏ i : Fin k, leadingWaveMatrix hk lam (u x) (σ i) i by
      ext x; exact Matrix.det_apply _]
    exact continuousAt_sum_real fun σ _ ↦
      (continuousAt_prod_real fun i _ ↦ hentry (σ i) i).const_smul (Equiv.Perm.sign σ)
  have hdet0 : (leadingWaveMatrix hk lam (u 0)).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hΛ0)
  filter_upwards [hdet.tendsto.eventually_ne hdet0] with x hx
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx)

/-- Unified local neighborhood synthesis around `x = 0`: for `C^n` wave covectors `lam` (`n ≠ 0`)
with invertible leading wave matrix `Λ(f(0))` and `C^n` profile `f`, there exists an open
neighborhood `U` of `0` on which `localKWaveSolution` is `C^1`, solves `SatisfiesKWaveEq`, has
invertible `phiMatrix` and `leadingWaveMatrix`, has differential rank at most `k`, is invariant
under all `p - k` canonical symmetry vector fields, is locally unique among continuous solutions,
and satisfies `SatisfiesHydrodynamicSystem` if and only if its rectified profile `barX ↦
f (leadingProj hk barX)` satisfies `SatisfiesConditionalSymmetrySystem`. -/
theorem exists_open_nhds_localKWave_conditionalSymmetry_iff {p q k : ℕ} (hk : k ≤ p) {n : ℕ∞ω}
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    (hlam : ∀ s : Fin k, ContDiffAt ℝ n (lam s) (f 0)) (hf : ContDiffAt ℝ n f 0) (hn : n ≠ 0)
    (hΛ0 : IsUnit (leadingWaveMatrix hk lam (f 0))) :
    ∃ U : Set (Fin p → ℝ), IsOpen U ∧ (0 : Fin p → ℝ) ∈ U ∧
      SatisfiesKWaveEq lam f (localKWaveSolution hlam hf hn) U ∧
      ContDiffOn ℝ 1 (localKWaveSolution hlam hf hn) U ∧
      (∀ x ∈ U, IsUnit (phiMatrix lam f x (localKWaveSolution hlam hf hn x)) ∧
        IsUnit (leadingWaveMatrix hk lam (localKWaveSolution hlam hf hn x))) ∧
      (∀ x ∈ U,
        Module.finrank ℝ (LinearMap.range (fderiv ℝ (localKWaveSolution hlam hf hn) x).toLinearMap)
          ≤ k) ∧
      (∀ a : Fin (p - k),
        IsGraphTangentOn (canonicalSymmetryField hk lam a) (localKWaveSolution hlam hf hn) U) ∧
      (SatisfiesHydrodynamicSystem A (localKWaveSolution hlam hf hn) U ↔
        SatisfiesConditionalSymmetrySystem hk A lam (fun barX ↦ f (leadingProj hk barX))
          ((fun x ↦ rectifiedSpaceCoord hk lam x (localKWaveSolution hlam hf hn x)) '' U)) ∧
      (∀ u' : (Fin p → ℝ) → (Fin q → ℝ), ContinuousAt u' 0 →
        SatisfiesKWaveEq lam f u' U → u' =ᶠ[𝓝 0] localKWaveSolution hlam hf hn) := by
  let u := localKWaveSolution hlam hf hn
  obtain ⟨U₀, hU₀_open, h0U₀, hwave₀, hcd₀, hlam_d₀, hf_d₀, hphi₀, _⟩ :=
    exists_open_nhds_satisfiesKWaveEq hlam hf hn
  have hu_cont : ContinuousAt u 0 := (contDiffAt_localKWaveSolution hlam hf hn).continuousAt
  have hu0 : u 0 = f 0 := localKWaveSolution_zero hlam hf hn
  have hev_Λ := eventually_isUnit_leadingWaveMatrix_nhds_zero hk hu_cont
    (fun s ↦ by rw [hu0]; exact (hlam s).continuousAt) (by rw [hu0]; exact hΛ0)
  obtain ⟨U₁, hU₁_sub, hU₁_open, h0U₁⟩ := mem_nhds_iff.mp hev_Λ
  let U := U₀ ∩ U₁
  have hU_open : IsOpen U := hU₀_open.inter hU₁_open
  have h0U : (0 : Fin p → ℝ) ∈ U := ⟨h0U₀, h0U₁⟩
  have hwave : SatisfiesKWaveEq lam f u U :=
    (satisfiesKWaveEq_iff lam f u U).mpr fun x hx ↦
      (satisfiesKWaveEq_iff lam f u U₀).mp hwave₀ x hx.1
  have hcd : ContDiffOn ℝ 1 u U := hcd₀.mono Set.inter_subset_left
  have hu_diff : ∀ x ∈ U, DifferentiableAt ℝ u x := fun x hx ↦
    (hcd.contDiffAt (hU_open.mem_nhds hx)).differentiableAt_one
  have hlam_d : ∀ x ∈ U, ∀ s : Fin k, DifferentiableAt ℝ (lam s) (u x) := fun x hx ↦ hlam_d₀ x hx.1
  have hf_d : ∀ x ∈ U, DifferentiableAt ℝ f (riemannInvariants lam x (u x)) := fun x hx ↦
    hf_d₀ x hx.1
  have hphi : ∀ x ∈ U, IsUnit (phiMatrix lam f x (u x)) := fun x hx ↦ hphi₀ x hx.1
  have hΛ : ∀ x ∈ U, IsUnit (leadingWaveMatrix hk lam (u x)) := fun x hx ↦ hU₁_sub hx.2
  refine ⟨U, hU_open, h0U, hwave, hcd, fun x hx ↦ ⟨hphi x hx, hΛ x hx⟩,
    fun x hx ↦ finrank_range_fderiv_le_of_satisfiesKWaveEq hU_open hwave hx (hu_diff x hx)
      (hlam_d x hx) (hf_d x hx), fun a ↦ ?_,
    satisfiesHydrodynamicSystem_kWave_iff_conditionalSymmetrySystem hk A hU_open hwave hu_diff
      hf_d hlam_d hΛ hphi,
    fun u' hu'c hu'U ↦ eventuallyEq_localKWaveSolution_of_continuousAt hlam hf hn hu'c
      (Filter.eventually_of_mem (hU_open.mem_nhds h0U)
        ((satisfiesKWaveEq_iff lam f u' U).mp hu'U))⟩
  rw [canonicalSymmetryField_def]
  exact isGraphTangentOn_of_waveOrthogonal hU_open hwave hu_diff hlam_d hf_d hphi
    (fun x hx b j ↦ sum_lam_mul_canonicalSymmetryDir_eq_zero hk (hΛ x hx) j b) a

/-! ### Explicit multi-dimensional hydrodynamic double-wave relaxing differential constraints -/

private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | 0 => h0 | 1 => h1

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i
  | 0 => h0 | 1 => h1 | 2 => h2

/-- Three-variable two-component (`p = 3, q = 2`) nonlinear hydrodynamic system matrices
demonstrating strict enlargement of the class of Riemann `2`-waves under symmetry reduction. -/
def relaxationMatrix (i : Fin 3) (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  match i with
  | 0 => Matrix.of fun β α ↦
      match β, α with | 0, 0 => -(u 0 * u 1) | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1
  | 1 => -1
  | 2 => 1

/-- Unapplied functional definition of `relaxationMatrix`. -/
theorem relaxationMatrix_def :
    relaxationMatrix = fun (i : Fin 3) (u : Fin 2 → ℝ) ↦
      match i with
      | 0 => Matrix.of fun β α ↦
          match β, α with | 0, 0 => -(u 0 * u 1) | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1
      | 1 => -1
      | 2 => 1 := by rfl

/-- Evaluation of `relaxationMatrix` at spatial index `0`. -/
@[simp, grind =]
theorem relaxationMatrix_zero (u : Fin 2 → ℝ) :
    relaxationMatrix 0 u = Matrix.of fun β α ↦
      match β, α with | 0, 0 => -(u 0 * u 1) | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1 := by rfl

/-- Evaluation of `relaxationMatrix` at spatial index `1`. -/
@[simp, grind =]
theorem relaxationMatrix_one (u : Fin 2 → ℝ) : relaxationMatrix 1 u = -1 := by rfl

/-- Evaluation of `relaxationMatrix` at spatial index `2`. -/
@[simp, grind =]
theorem relaxationMatrix_two (u : Fin 2 → ℝ) : relaxationMatrix 2 u = 1 := by rfl

/-- Pair of nonlinear wave covectors `λ^0(u) = (1, 0, u_0 u_1)` and `λ^1(u) = (0, 1, 1)` on
`ℝ^2` with values in `ℝ^3`. -/
def relaxationWave (s : Fin 2) (u : Fin 2 → ℝ) (i : Fin 3) : ℝ :=
  match s, i with
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => u 0 * u 1
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1

/-- Unapplied functional definition of `relaxationWave`. -/
theorem relaxationWave_def :
    relaxationWave = fun (s : Fin 2) (u : Fin 2 → ℝ) (i : Fin 3) ↦
      match s, i with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => u 0 * u 1
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1 := by rfl

/-- Evaluation of `relaxationWave 0 u` at spatial index `0`. -/
@[simp, grind =]
theorem relaxationWave_zero_zero (u : Fin 2 → ℝ) : relaxationWave 0 u 0 = 1 := by rfl

/-- Evaluation of `relaxationWave 0 u` at spatial index `1`. -/
@[simp, grind =]
theorem relaxationWave_zero_one (u : Fin 2 → ℝ) : relaxationWave 0 u 1 = 0 := by rfl

/-- Evaluation of `relaxationWave 0 u` at spatial index `2`. -/
@[simp, grind =]
theorem relaxationWave_zero_two (u : Fin 2 → ℝ) : relaxationWave 0 u 2 = u 0 * u 1 := by rfl

/-- Evaluation of `relaxationWave 1 u` at spatial index `0`. -/
@[simp, grind =]
theorem relaxationWave_one_zero (u : Fin 2 → ℝ) : relaxationWave 1 u 0 = 0 := by rfl

/-- Evaluation of `relaxationWave 1 u` at spatial index `1`. -/
@[simp, grind =]
theorem relaxationWave_one_one (u : Fin 2 → ℝ) : relaxationWave 1 u 1 = 1 := by rfl

/-- Evaluation of `relaxationWave 1 u` at spatial index `2`. -/
@[simp, grind =]
theorem relaxationWave_one_two (u : Fin 2 → ℝ) : relaxationWave 1 u 2 = 1 := by rfl

/-- Standard coordinate polarization vector fields `γ_0(u) = (1, 0)` and `γ_1(u) = (0, 1)` on
hodograph space `ℝ^2`. -/
def relaxationGamma (s : Fin 2) (_u : Fin 2 → ℝ) : Fin 2 → ℝ := Pi.single s 1

/-- Unapplied functional definition of `relaxationGamma`. -/
theorem relaxationGamma_def :
    relaxationGamma = fun (s : Fin 2) (_u : Fin 2 → ℝ) ↦ Pi.single s 1 := by rfl

/-- Evaluation of `relaxationGamma s u`. -/
@[simp, grind =]
theorem relaxationGamma_apply (s : Fin 2) (u : Fin 2 → ℝ) :
    relaxationGamma s u = Pi.single s 1 := by rfl

/-- Open spatial domain `{x ∈ ℝ^3 | 1 - (x_1 + x_2) x_2 ≠ 0}` on which the double-wave Jacobian
is nonsingular. -/
def relaxationDomain : Set (Fin 3 → ℝ) := {x | 1 - (x 1 + x 2) * x 2 ≠ 0}

/-- Unapplied definition of `relaxationDomain`. -/
theorem relaxationDomain_def :
    relaxationDomain = {x : Fin 3 → ℝ | 1 - (x 1 + x 2) * x 2 ≠ 0} := by rfl

/-- Membership characterization for `relaxationDomain`. -/
@[simp, grind =]
theorem mem_relaxationDomain_iff (x : Fin 3 → ℝ) :
    x ∈ relaxationDomain ↔ 1 - (x 1 + x 2) * x 2 ≠ 0 := Iff.rfl

/-- Rectified spatial domain `{x̄ ∈ ℝ^3 | 1 - x̄_1 x̄_2 ≠ 0}` corresponding to `relaxationDomain`
under `rectifiedSpaceCoord`. -/
def relaxationRectifiedDomain : Set (Fin 3 → ℝ) := {barX | 1 - barX 1 * barX 2 ≠ 0}

/-- Unapplied definition of `relaxationRectifiedDomain`. -/
theorem relaxationRectifiedDomain_def :
    relaxationRectifiedDomain = {barX : Fin 3 → ℝ | 1 - barX 1 * barX 2 ≠ 0} := by rfl

/-- Membership characterization for `relaxationRectifiedDomain`. -/
@[simp, grind =]
theorem mem_relaxationRectifiedDomain_iff (barX : Fin 3 → ℝ) :
    barX ∈ relaxationRectifiedDomain ↔ 1 - barX 1 * barX 2 ≠ 0 := Iff.rfl

/-- Closed-form Riemann double-wave solution `u(x) = (x_0 / (1 - (x_1 + x_2) x_2), x_1 + x_2)` of
the hydrodynamic system `relaxationMatrix`. -/
noncomputable def relaxationSolution (x : Fin 3 → ℝ) (α : Fin 2) : ℝ :=
  match α with | 0 => x 0 / (1 - (x 1 + x 2) * x 2) | 1 => x 1 + x 2

/-- Unapplied functional definition of `relaxationSolution`. -/
theorem relaxationSolution_def :
    relaxationSolution = fun (x : Fin 3 → ℝ) (α : Fin 2) ↦
      match α with | 0 => x 0 / (1 - (x 1 + x 2) * x 2) | 1 => x 1 + x 2 := by rfl

/-- First component `relaxationSolution x 0`. -/
@[simp, grind =]
theorem relaxationSolution_zero (x : Fin 3 → ℝ) :
    relaxationSolution x 0 = x 0 / (1 - (x 1 + x 2) * x 2) := by rfl

/-- Second component `relaxationSolution x 1`. -/
@[simp, grind =]
theorem relaxationSolution_one (x : Fin 3 → ℝ) : relaxationSolution x 1 = x 1 + x 2 := by rfl

/-- The spatial domain `relaxationDomain` is open in `Fin 3 → ℝ`. -/
theorem isOpen_relaxationDomain : IsOpen relaxationDomain := by
  rw [relaxationDomain_def]
  have hc : Continuous fun x : Fin 3 → ℝ ↦ 1 - (x 1 + x 2) * x 2 :=
    continuous_const.sub (((continuous_apply 1).add (continuous_apply 2)).mul (continuous_apply 2))
  exact isOpen_ne_fun hc continuous_const

/-- The spatial origin `0` belongs to `relaxationDomain`. -/
theorem zero_mem_relaxationDomain : (0 : Fin 3 → ℝ) ∈ relaxationDomain := by simp

/-- The unit vector `(1, 0, 0)` along the first coordinate axis belongs to `relaxationDomain`. -/
theorem single_zero_mem_relaxationDomain :
    (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) ∈ relaxationDomain := by simp

/-- Smoothness (`C^∞`) of each wave covector `relaxationWave s` on `Fin 2 → ℝ`. -/
theorem contDiff_relaxationWave (s : Fin 2) : ContDiff ℝ ∞ (relaxationWave s) := by
  rw [contDiff_pi]; revert s
  refine forall_fin2 ?_ (forall_fin3 contDiff_const contDiff_const contDiff_const)
  exact forall_fin3 contDiff_const contDiff_const
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff)

/-- Differentiability of `relaxationWave s` at every state `u : Fin 2 → ℝ`. -/
theorem differentiableAt_relaxationWave (s : Fin 2) (u : Fin 2 → ℝ) :
    DifferentiableAt ℝ (relaxationWave s) u :=
  (contDiff_relaxationWave s).contDiffAt.differentiableAt (by decide)

/-- Smoothness (`C^∞`) of each polarization vector field `relaxationGamma s` on `Fin 2 → ℝ`. -/
theorem contDiff_relaxationGamma (s : Fin 2) : ContDiff ℝ ∞ (relaxationGamma s) :=
  contDiff_const

/-- Smoothness (`C^∞`) of `relaxationSolution` on `relaxationDomain`. -/
theorem contDiffOn_relaxationSolution :
    ContDiffOn ℝ ∞ relaxationSolution relaxationDomain := by
  rw [contDiffOn_pi]
  have p : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun y : Fin 3 → ℝ ↦ y i) relaxationDomain := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.contDiffOn
  exact forall_fin2
    ((p 0).div (contDiffOn_const.sub (((p 1).add (p 2)).mul (p 2)))
      fun x hx ↦ (mem_relaxationDomain_iff x).mp hx)
    ((p 1).add (p 2))

/-- Differentiability of `relaxationSolution` at every point `x ∈ relaxationDomain`. -/
theorem differentiableAt_relaxationSolution {x : Fin 3 → ℝ} (hx : x ∈ relaxationDomain) :
    DifferentiableAt ℝ relaxationSolution x := by
  rw [differentiableAt_pi]
  have p : ∀ i : Fin 3, ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ ↦ y i) x := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.contDiffAt
  exact forall_fin2
    (((p 0).div (contDiffAt_const.sub (((p 1).add (p 2)).mul (p 2)))
      ((mem_relaxationDomain_iff x).mp hx)).differentiableAt_one)
    (((p 1).add (p 2)).differentiableAt_one)

/-- The wave covectors `relaxationWave` and polarization vectors `relaxationGamma` satisfy
`SatisfiesWaveRelation` globally on `Set.univ`. -/
theorem satisfiesWaveRelation_relaxation :
    SatisfiesWaveRelation relaxationMatrix relaxationWave relaxationGamma Set.univ := by
  rw [satisfiesWaveRelation_iff_entry]; intro u _
  exact forall_fin2
    (forall_fin2 (by simp [Fin.sum_univ_three, Pi.single_apply])
      (by simp [Fin.sum_univ_three, Pi.single_apply]))
    (forall_fin2 (by simp [Fin.sum_univ_three, Pi.single_apply])
      (by simp [Fin.sum_univ_three, Pi.single_apply]))

/-- Both characteristic modes of `(relaxationMatrix, relaxationWave)` satisfy
`HasNontrivialWaveKernel` at every state `u : Fin 2 → ℝ`. -/
theorem hasNontrivialWaveKernel_relaxation (u : Fin 2 → ℝ) (s : Fin 2) :
    HasNontrivialWaveKernel relaxationMatrix (relaxationWave s) u :=
  satisfiesWaveRelation_relaxation.hasNontrivialWaveKernel (Set.mem_univ u) fun h0 ↦ by
    have h1 := congrFun h0 s; simp at h1

/-- The identity profile `id : (Fin 2 → ℝ) → (Fin 2 → ℝ)` is a global holonomic parametrization
for `relaxationGamma` on `Set.univ`. -/
theorem satisfiesHolonomicParametrization_relaxation :
    SatisfiesHolonomicParametrization relaxationGamma id Set.univ := by
  rw [satisfiesHolonomicParametrization_iff]
  refine fun r _ ↦ ⟨differentiableAt_id, fun s ↦ ?_⟩
  rw [coordDeriv_of_hasFDerivAt (hasFDerivAt_id r) s]; simp

/-- The leading `2 × 2` wave matrix of `relaxationWave` equals the identity matrix `1` at every
state `u`. -/
@[simp]
theorem leadingWaveMatrix_relaxation (u : Fin 2 → ℝ) :
    leadingWaveMatrix (by decide : 2 ≤ 3) relaxationWave u = 1 := by
  have hc0 : Fin.castLE (by decide : 2 ≤ 3) 0 = (0 : Fin 3) := by ext; simp
  have hc1 : Fin.castLE (by decide : 2 ≤ 3) 1 = (1 : Fin 3) := by ext; simp
  ext j ℓ; rw [leadingWaveMatrix_apply]; revert j ℓ
  exact forall_fin2 (forall_fin2 (by simp [hc0]) (by simp [hc1]))
    (forall_fin2 (by simp [hc0]) (by simp [hc1]))

/-- Global invertibility of `leadingWaveMatrix (by decide : 2 ≤ 3) relaxationWave u`. -/
theorem isUnit_leadingWaveMatrix_relaxation (u : Fin 2 → ℝ) :
    IsUnit (leadingWaveMatrix (by decide : 2 ≤ 3) relaxationWave u) := by
  rw [leadingWaveMatrix_relaxation]; exact isUnit_one

/-- On `relaxationDomain`, `relaxationSolution` satisfies the implicit Riemann `2`-wave equation
`SatisfiesKWaveEq relaxationWave id relaxationSolution relaxationDomain`. -/
theorem satisfiesKWaveEq_relaxationSolution :
    SatisfiesKWaveEq relaxationWave id relaxationSolution relaxationDomain := by
  rw [satisfiesKWaveEq_iff]; intro x hx
  have hden : 1 - (x 1 + x 2) * x 2 ≠ 0 := (mem_relaxationDomain_iff x).mp hx
  ext α; revert α; refine forall_fin2 ?_ (by simp [Fin.sum_univ_three])
  simp only [id_eq, riemannInvariants_apply, riemannInvariant_apply, Fin.sum_univ_three,
    relaxationWave_zero_zero, relaxationWave_zero_one, relaxationWave_zero_two,
    relaxationSolution_zero, relaxationSolution_one, one_mul, zero_mul, add_zero]
  have hq := div_mul_cancel₀ (x 0) hden
  have hring : x 0 + x 0 / (1 - (x 1 + x 2) * x 2) * (x 1 + x 2) * x 2 =
      x 0 / (1 - (x 1 + x 2) * x 2) -
        (x 0 / (1 - (x 1 + x 2) * x 2) * (1 - (x 1 + x 2) * x 2) - x 0) := by ring
  rw [hring, hq, sub_self, sub_zero]

private theorem coordDeriv_relaxationWave_zero (u : Fin 2 → ℝ) (α : Fin 2) :
    coordDeriv (relaxationWave 0) u α =
      (match α with | 0 => u 1 | 1 => u 0) • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) := by
  ext i; rw [coordDeriv_pi_apply (differentiableAt_relaxationWave 0 u) α i]
  revert i; refine forall_fin3 (by simp) (by simp) ?_
  have h0 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  have hprod : HasFDerivAt (fun v : Fin 2 → ℝ ↦ relaxationWave 0 v 2)
      (u 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 +
        u 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) u := by
    simpa only [Pi.mul_def, relaxationWave_zero_two] using h0.mul h1
  rw [coordDeriv_of_hasFDerivAt hprod α]; revert α; exact forall_fin2 (by simp) (by simp)

private theorem phiMatrix_relaxation_eq (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    phiMatrix relaxationWave id x u = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 - u 1 * x 2 | 0, 1 => -(u 0 * x 2) | 1, 0 => 0 | 1, 1 => 1 := by
  have hid_deriv : ∀ (r : Fin 2 → ℝ) (α j : Fin 2),
      coordDeriv (fun r' : Fin 2 → ℝ ↦ id r' α) r j = if j = α then 1 else 0 := fun r α j ↦ by
    simpa [Pi.single_apply, eq_comm] using coordDeriv_proj r j α
  have hr0 : ∀ α : Fin 2, coordDeriv (riemannInvariant (relaxationWave 0) x) u α =
      (match α with | 0 => u 1 | 1 => u 0) * x 2 := fun α ↦ by
    rw [coordDeriv_riemannInvariant_state x (differentiableAt_relaxationWave 0 u) α,
      Fin.sum_univ_three]
    have hc := fun i : Fin 3 ↦
      (coordDeriv_pi_apply (differentiableAt_relaxationWave 0 u) α i).symm.trans
        (congrFun (coordDeriv_relaxationWave_zero u α) i)
    rw [hc 0, hc 1, hc 2]; revert α; exact forall_fin2 (by simp) (by simp)
  have hr1 : ∀ α : Fin 2, coordDeriv (riemannInvariant (relaxationWave 1) x) u α = 0 := fun α ↦ by
    have hconst : riemannInvariant (relaxationWave 1) x = fun _ ↦ x 1 + x 2 := by
      ext v; simp [Fin.sum_univ_three]
    rw [hconst, coordDeriv_const]
  ext i j; rw [phiMatrix_apply, Fin.sum_univ_two]; simp_rw [hid_deriv]; revert i j
  exact forall_fin2
    (forall_fin2 (by rw [hr0 0, hr0 1]; simp) (by rw [hr0 0, hr0 1]; simp))
    (forall_fin2 (by rw [hr1 0, hr1 1]; simp) (by rw [hr1 0, hr1 1]; simp))

/-- Exact determinant formula `det φ(x, u) = 1 - u_1 x_2` for `(relaxationWave, id)`. -/
theorem det_phiMatrix_relaxation (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    (phiMatrix relaxationWave id x u).det = 1 - u 1 * x 2 := by
  rw [phiMatrix_relaxation_eq, Matrix.det_fin_two]; simp

/-- Along `relaxationSolution`, `(phiMatrix relaxationWave id x (relaxationSolution x)).det`
equals `1 - (x 1 + x 2) * x 2`. -/
theorem det_phiMatrix_relaxationSolution (x : Fin 3 → ℝ) :
    (phiMatrix relaxationWave id x (relaxationSolution x)).det = 1 - (x 1 + x 2) * x 2 := by
  rw [det_phiMatrix_relaxation, relaxationSolution_one]

/-- Invertibility of `phiMatrix relaxationWave id x (relaxationSolution x)` at every point of
`relaxationDomain`. -/
theorem isUnit_phiMatrix_relaxationSolution {x : Fin 3 → ℝ} (hx : x ∈ relaxationDomain) :
    IsUnit (phiMatrix relaxationWave id x (relaxationSolution x)) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_phiMatrix_relaxationSolution]
  exact (mem_relaxationDomain_iff x).mp hx

/-- At the spatial origin `x = 0`, `relaxationSolution` has differential rank `2`, confirming that
it is a genuine non-degenerate double wave rather than a constant or simple wave. -/
theorem finrank_fderiv_relaxationSolution_zero :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ relaxationSolution 0).toLinearMap) = 2 := by
  have hev : relaxationSolution =ᶠ[𝓝 (0 : Fin 3 → ℝ)]
      fun y ↦ id (riemannInvariants relaxationWave y (relaxationSolution y)) :=
    Filter.eventually_of_mem (isOpen_relaxationDomain.mem_nhds zero_mem_relaxationDomain)
      ((satisfiesKWaveEq_iff relaxationWave id relaxationSolution relaxationDomain).mp
        satisfiesKWaveEq_relaxationSolution)
  have hc := fun i : Fin 3 ↦ coordDeriv_of_satisfiesKWaveEq_nhds hev
    (differentiableAt_relaxationSolution zero_mem_relaxationDomain)
    (fun s ↦ differentiableAt_relaxationWave s (relaxationSolution 0))
    differentiableAt_id (isUnit_phiMatrix_relaxationSolution zero_mem_relaxationDomain) i
  have hid_c : ∀ ℓ : Fin 2, coordDeriv (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) 0 ℓ = Pi.single ℓ 1 :=
    fun ℓ ↦ by rw [coordDeriv_of_hasFDerivAt (hasFDerivAt_id 0) ℓ]; simp
  have hc0 : coordDeriv relaxationSolution 0 0 = Pi.single 0 1 := by
    simpa [phiMatrix_zero_space, Fin.sum_univ_two, hid_c] using hc 0
  have hc1 : coordDeriv relaxationSolution 0 1 = Pi.single 1 1 := by
    simpa [phiMatrix_zero_space, Fin.sum_univ_two, hid_c] using hc 1
  have htop : LinearMap.range (fderiv ℝ relaxationSolution 0).toLinearMap = ⊤ := by
    rw [eq_top_iff]; intro w _
    refine ⟨w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1, ?_⟩
    change fderiv ℝ relaxationSolution 0 (w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1) = w
    rw [map_add, map_smul, map_smul, ← coordDeriv_apply, ← coordDeriv_apply, hc0, hc1]
    ext α; revert α; exact forall_fin2 (by simp) (by simp)
  rw [htop, finrank_top, Module.finrank_fin_fun]

/-- The graph of `relaxationSolution` over `relaxationDomain` is invariant under the canonical
horizontal symmetry vector field `canonicalSymmetryField (by decide : 2 ≤ 3) relaxationWave a`. -/
theorem isGraphTangentOn_relaxationSolution (a : Fin (3 - 2)) :
    IsGraphTangentOn (canonicalSymmetryField (by decide : 2 ≤ 3) relaxationWave a)
      relaxationSolution relaxationDomain := by
  rw [canonicalSymmetryField_def]
  exact isGraphTangentOn_of_waveOrthogonal isOpen_relaxationDomain
    satisfiesKWaveEq_relaxationSolution (fun _ hx ↦ differentiableAt_relaxationSolution hx)
    (fun x _ s ↦ differentiableAt_relaxationWave s (relaxationSolution x))
    (fun _ _ ↦ differentiableAt_id) (fun _ hx ↦ isUnit_phiMatrix_relaxationSolution hx)
    (fun x _ b j ↦ sum_lam_mul_canonicalSymmetryDir_eq_zero (by decide : 2 ≤ 3)
      (isUnit_leadingWaveMatrix_relaxation (relaxationSolution x)) j b) a

/-- The rectifying spatial coordinate map sends `relaxationDomain` bijectively onto
`relaxationRectifiedDomain` along `relaxationSolution`. -/
theorem image_rectifiedSpaceCoord_relaxationDomain :
    (fun x ↦ rectifiedSpaceCoord (by decide : 2 ≤ 3) relaxationWave x (relaxationSolution x)) ''
      relaxationDomain = relaxationRectifiedDomain := by
  have hcast0 : Fin.castLE (by decide : 2 ≤ 3) 0 = (0 : Fin 3) := by ext; simp
  have hcast1 : Fin.castLE (by decide : 2 ≤ 3) 1 = (1 : Fin 3) := by ext; simp
  have htr0 : transverseIdx (by decide : 2 ≤ 3) 0 = (2 : Fin 3) := by ext; simp
  ext barX; constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_relaxationRectifiedDomain_iff]; dsimp only
    have h1 : rectifiedSpaceCoord (by decide : 2 ≤ 3) relaxationWave x (relaxationSolution x) 1 =
        x 1 + x 2 := by rw [← hcast1, rectifiedSpaceCoord_castLE]; simp [Fin.sum_univ_three]
    have h2 : rectifiedSpaceCoord (by decide : 2 ≤ 3) relaxationWave x (relaxationSolution x) 2 =
        x 2 := by rw [← htr0, rectifiedSpaceCoord_transverseIdx]
    rw [h1, h2]; exact (mem_relaxationDomain_iff x).mp hx
  · intro hbar
    have hden : 1 - barX 1 * barX 2 ≠ 0 := (mem_relaxationRectifiedDomain_iff barX).mp hbar
    let x : Fin 3 → ℝ := fun i ↦
      match i with | 0 => barX 0 * (1 - barX 1 * barX 2) | 1 => barX 1 - barX 2 | 2 => barX 2
    refine ⟨x, (mem_relaxationDomain_iff x).mpr (by simpa [x] using hden), ?_⟩
    dsimp only
    have hu0 : relaxationSolution x 0 = barX 0 := by
      simp only [relaxationSolution_zero, x, sub_add_cancel]
      exact mul_div_cancel_right₀ (barX 0) hden
    have hu1 : relaxationSolution x 1 = barX 1 := by simp [relaxationSolution_one, x]
    ext i; revert i; refine forall_fin3 ?_ ?_ ?_
    · rw [← hcast0, rectifiedSpaceCoord_castLE, hcast0]
      simp only [riemannInvariant_apply, Fin.sum_univ_three, relaxationWave_zero_zero,
        relaxationWave_zero_one, relaxationWave_zero_two, hu0, hu1, x]
      ring
    · rw [← hcast1, rectifiedSpaceCoord_castLE, hcast1]; simp [Fin.sum_univ_three, x]
    · rw [← htr0, rectifiedSpaceCoord_transverseIdx, htr0]

/-- `relaxationSolution` is an exact classical solution of the nonlinear hydrodynamic system
`SatisfiesHydrodynamicSystem relaxationMatrix relaxationSolution relaxationDomain`. -/
theorem satisfiesHydrodynamicSystem_relaxationSolution :
    SatisfiesHydrodynamicSystem relaxationMatrix relaxationSolution relaxationDomain := by
  refine satisfiesHydrodynamicSystem_of_waveRelation_coordDeriv relaxationMatrix
    isOpen_relaxationDomain satisfiesKWaveEq_relaxationSolution
    (fun _ hx ↦ differentiableAt_relaxationSolution hx)
    (fun x _ s ↦ differentiableAt_relaxationWave s (relaxationSolution x))
    (fun _ _ ↦ differentiableAt_id) (fun _ hx ↦ isUnit_phiMatrix_relaxationSolution hx) ?_
  intro x hx ℓ j
  have hcid : ∀ m : Fin 2, coordDeriv (id : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (riemannInvariants relaxationWave x (relaxationSolution x)) m =
      relaxationGamma m (relaxationSolution x) := fun m ↦ by
    rw [coordDeriv_of_hasFDerivAt (hasFDerivAt_id _) m]; simp
  rw [hcid ℓ]; revert ℓ; revert j; refine forall_fin2 (forall_fin2 ?_ ?_) (fun ℓ ↦ ?_)
  · have hw0 := (satisfiesWaveRelation_iff relaxationMatrix relaxationWave relaxationGamma
        Set.univ).mp satisfiesWaveRelation_relaxation (relaxationSolution x) trivial 0
    rw [hw0, smul_zero]
  · set φ := phiMatrix relaxationWave id x (relaxationSolution x)
    have hmul : φ * φ⁻¹ = 1 := Matrix.mul_nonsing_inv φ
      ((Matrix.isUnit_iff_isUnit_det φ).mp (isUnit_phiMatrix_relaxationSolution hx))
    have hφ10 : φ 1 0 = 0 := by simp [φ, phiMatrix_relaxation_eq]
    have hφ11 : φ 1 1 = 1 := by simp [φ, phiMatrix_relaxation_eq]
    have hinv10 : φ⁻¹ 1 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hφ10, hφ11] using congrFun (congrFun hmul 1) 0
    rw [hinv10, zero_smul]
  · have hpencil1 : wavePencil relaxationMatrix (relaxationWave 1) (relaxationSolution x) = 0 := by
      ext β α; simp [wavePencil_entry, Fin.sum_univ_three]
    rw [hpencil1, Matrix.zero_mulVec, smul_zero]

/-- In rectified coordinates, `leadingProj (by decide : 2 ≤ 3)` solves the overdetermined
conditional symmetry system on `relaxationRectifiedDomain`. -/
theorem satisfiesConditionalSymmetrySystem_relaxation :
    SatisfiesConditionalSymmetrySystem (by decide : 2 ≤ 3)
      relaxationMatrix relaxationWave (leadingProj (by decide : 2 ≤ 3))
      relaxationRectifiedDomain := by
  have hiff := satisfiesHydrodynamicSystem_kWave_iff_conditionalSymmetrySystem
    (by decide : 2 ≤ 3) relaxationMatrix isOpen_relaxationDomain
    satisfiesKWaveEq_relaxationSolution (fun _ hx ↦ differentiableAt_relaxationSolution hx)
    (fun _ _ ↦ differentiableAt_id)
    (fun x _ s ↦ differentiableAt_relaxationWave s (relaxationSolution x))
    (fun x _ ↦ isUnit_leadingWaveMatrix_relaxation (relaxationSolution x))
    (fun _ hx ↦ isUnit_phiMatrix_relaxationSolution hx)
  rw [image_rectifiedSpaceCoord_relaxationDomain] at hiff
  simpa using hiff.mp satisfiesHydrodynamicSystem_relaxationSolution

/-- Failure of the second-order linear differential constraint: on every set `U ⊆ ℝ^2` containing
`0` and for every pair of coefficient functions `alpha, beta`, the parametrized wave covectors
`fun s r ↦ relaxationWave s (id r)` violate `SatisfiesSecondOrderWaveConstraint`. -/
theorem not_satisfiesSecondOrderWaveConstraint_relaxation {U : Set (Fin 2 → ℝ)}
    (h0 : (0 : Fin 2 → ℝ) ∈ U) (alpha beta : Fin 2 → Fin 2 → (Fin 2 → ℝ) → ℝ) :
    ¬ SatisfiesSecondOrderWaveConstraint (fun s r ↦ relaxationWave s (id r)) alpha beta U := by
  intro h2nd
  have h01 := (((satisfiesSecondOrderWaveConstraint_iff _ alpha beta U).mp h2nd 0 h0).2 0 1
    (by decide)).2
  dsimp only [id_eq] at h01
  have hfirst1 : (fun r' : Fin 2 → ℝ ↦ coordDeriv (relaxationWave 0) r' 1) =
      fun r' ↦ r' 0 • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) := by
    ext r' i; exact congrFun (coordDeriv_relaxationWave_zero r' 1) i
  have hmixed : coordDeriv (fun r' ↦ coordDeriv (relaxationWave 0) r' 1) 0 0 =
      (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) := by
    rw [hfirst1]
    have hd : HasFDerivAt (fun r' : Fin 2 → ℝ ↦ r' 0 • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ))
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) 0 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
        (x := 0)).smul_const _
    rw [coordDeriv_of_hasFDerivAt hd 0]; simp
  have hc00 : coordDeriv (relaxationWave 0) 0 0 = 0 := by
    simpa using coordDeriv_relaxationWave_zero 0 0
  have hc01 : coordDeriv (relaxationWave 0) 0 1 = 0 := by
    simpa using coordDeriv_relaxationWave_zero 0 1
  rw [hmixed, hc00, hc01] at h01
  have heval := congrFun h01 2; simp at heval

/-- Local failure of hodograph involutivity on every neighborhood of the origin: for every
`V ∈ 𝓝 (0 : Fin 3 → ℝ)`, `(relaxationWave, relaxationGamma)` violates
`SatisfiesHodographInvolutivity` on the hodograph image `relaxationSolution '' V`. -/
theorem not_satisfiesHodographInvolutivity_relaxation_nhds {V : Set (Fin 3 → ℝ)}
    (hV : V ∈ 𝓝 (0 : Fin 3 → ℝ)) :
    ¬ SatisfiesHodographInvolutivity relaxationWave relaxationGamma (relaxationSolution '' V) := by
  intro hinv
  have hcont : Continuous fun t : ℝ ↦ t • (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) :=
    continuous_id.smul continuous_const
  have hev : ∀ᶠ t : ℝ in 𝓝 0, t • (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) ∈ V :=
    hcont.continuousAt.eventually (by simpa using hV)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let t : ℝ := ε / 2
  have ht_mem : t • (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) ∈ V :=
    hball (y := t) (by rw [Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]; linarith)
  let u_t := relaxationSolution (t • (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ))
  have hspan := (((satisfiesHodographInvolutivity_iff _ _ _).mp hinv u_t ⟨_, ht_mem, rfl⟩).2 0 1
    (by decide)).2
  rw [relaxationGamma_apply, ← coordDeriv_apply, coordDeriv_relaxationWave_zero] at hspan
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hspan
  have hu0 : u_t 0 = t := by simp [u_t]
  have hu1 : u_t 1 = 0 := by simp [u_t]
  have ha0 : a = 0 := by simpa [hu0, hu1] using congrFun hab 0
  have hb0 : b = 0 := by simpa [hu0, hu1] using congrFun hab 1
  have ht0 : t = 0 := by simpa [ha0, hb0, hu0, hu1] using (congrFun hab 2).symm
  exact (half_pos hε).ne' ht0

/-- Failure of `SatisfiesHodographInvolutivity` on the global hodograph image
`relaxationSolution '' relaxationDomain`. -/
theorem not_satisfiesHodographInvolutivity_relaxation :
    ¬ SatisfiesHodographInvolutivity relaxationWave relaxationGamma
      (relaxationSolution '' relaxationDomain) :=
  not_satisfiesHodographInvolutivity_relaxation_nhds
    (isOpen_relaxationDomain.mem_nhds zero_mem_relaxationDomain)

/-- Failure of the uncoupled Pfaffian wave system on every neighborhood of `0`: for any
`V ∈ 𝓝 (0 : Fin 3 → ℝ)`, there is no multiplier tuple `xi` for which the Riemann-invariant map of
`relaxationSolution` satisfies `SatisfiesPfaffianWaveSystem` on `V ∩ relaxationDomain`. -/
theorem not_satisfiesPfaffianWaveSystem_relaxation {V : Set (Fin 3 → ℝ)}
    (hV : V ∈ 𝓝 (0 : Fin 3 → ℝ)) :
    ¬ ∃ xi : Fin 2 → (Fin 3 → ℝ) → ℝ,
      SatisfiesPfaffianWaveSystem xi (fun s r ↦ relaxationWave s (id r))
        (fun x ↦ riemannInvariants relaxationWave x (relaxationSolution x))
        (V ∩ relaxationDomain) := by
  rintro ⟨xi, hpf⟩
  let w : Fin 3 → ℝ := Pi.single 0 1 + Pi.single 2 1
  have hcont : Continuous fun t : ℝ ↦ t • w := continuous_id.smul continuous_const
  have hnhds0 : V ∩ relaxationDomain ∈ 𝓝 ((0 : ℝ) • w) := by
    rw [zero_smul]
    exact Filter.inter_mem hV (isOpen_relaxationDomain.mem_nhds zero_mem_relaxationDomain)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.continuousAt.eventually hnhds0)
  let t : ℝ := min (ε / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hε) (by norm_num)
  have ht_mem : t • w ∈ V ∩ relaxationDomain := hball (y := t) (by
    rw [Real.dist_0_eq_abs, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
  set x := t • w
  obtain ⟨hr_diff, hpfx⟩ := (satisfiesPfaffianWaveSystem_iff _ _ _ _).mp hpf x ht_mem
  have h01 := hpfx 0 1
  simp only [id_eq, relaxationWave_zero_one, mul_zero] at h01
  have hev0 : (fun y ↦ riemannInvariants relaxationWave y (relaxationSolution y) 0) =ᶠ[𝓝 x]
      fun y ↦ relaxationSolution y 0 := by
    filter_upwards [isOpen_relaxationDomain.mem_nhds ht_mem.2] with y hy
    exact (congrFun ((satisfiesKWaveEq_iff relaxationWave id relaxationSolution
      relaxationDomain).mp satisfiesKWaveEq_relaxationSolution y hy) 0).symm
  rw [coordDeriv_pi_apply hr_diff 1 0, coordDeriv_apply, hev0.fderiv_eq] at h01
  let D : (Fin 3 → ℝ) → ℝ := fun y ↦ 1 - (y 1 + y 2) * y 2
  let u0 : (Fin 3 → ℝ) → ℝ := fun y ↦ relaxationSolution y 0
  change fderiv ℝ u0 x (Pi.single 1 1) = 0 at h01
  have hu0_diff : DifferentiableAt ℝ u0 x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt.comp x
      (differentiableAt_relaxationSolution ht_mem.2)
  have hD : HasFDerivAt D
      (-((x 1 + x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2 +
        x 2 • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2))) x := by
    have p1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt
    have p2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt
    simpa only [D, Pi.sub_def, Pi.mul_def, Pi.add_def, zero_sub] using
      (hasFDerivAt_const (1 : ℝ) x).sub ((p1.add p2).mul p2)
  have hprod_ev : (fun y ↦ D y * u0 y) =ᶠ[𝓝 x] fun y ↦ y 0 := by
    filter_upwards [isOpen_relaxationDomain.mem_nhds ht_mem.2] with y hy
    exact mul_div_cancel₀ (y 0) ((mem_relaxationDomain_iff y).mp hy)
  have hp0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt
  have happ := DFunLike.congr_fun
    (((hD.mul hu0_diff.hasFDerivAt).congr_of_eventuallyEq hprod_ev.symm).unique hp0)
    (Pi.single 1 1)
  simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Pi.single_apply, h01, mul_zero, zero_add] at happ
  have hx0 : x 0 = t := by simp [x, w]
  have hx1 : x 1 = 0 := by simp [x, w]
  have hx2 : x 2 = t := by simp [x, w]
  have hden : 1 - (0 + t) * t ≠ 0 := by
    simpa [hx1, hx2] using (mem_relaxationDomain_iff x).mp ht_mem.2
  have hu0_ne : u0 x ≠ 0 :=
    div_ne_zero (by rw [hx0]; exact ht_pos.ne') (by simpa [hx1, hx2] using hden)
  rcases (by simpa [hx1, hx2] using happ : u0 x = 0 ∨ t = 0) with hu0_zero | ht0
  · exact hu0_ne hu0_zero
  · exact ht_pos.ne' ht0

/-- Headline synthesis of strict constraint relaxation: there exist a three-variable two-component
nonlinear hydrodynamic system `A`, smooth (`C^∞`) wave covectors `lam` with globally invertible
`2 × 2` leading wave matrix, smooth (`C^∞`) holonomic polarization vector fields `gamma` satisfying
`SatisfiesWaveRelation` and `SatisfiesHolonomicParametrization`, an open neighborhood `E` of `0`
in `ℝ^3`, and an exact smooth (`C^∞`) Riemann `2`-wave solution `u` of differential rank `2` at
`0` that is invariant under the canonical symmetry algebra and solves the rectified conditional
symmetry system, yet violates `SatisfiesHodographInvolutivity`, violates
`SatisfiesSecondOrderWaveConstraint` for all `α, β`, and admits no uncoupled Pfaffian wave
representation on any neighborhood of `0`. -/
theorem exists_conditionalSymmetryKWave_not_secondOrderConstrained :
    ∃ (A : Fin 3 → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (lam : Fin 2 → (Fin 2 → ℝ) → (Fin 3 → ℝ))
      (gamma : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (E : Set (Fin 3 → ℝ)) (u : (Fin 3 → ℝ) → (Fin 2 → ℝ)),
      IsOpen E ∧ (0 : Fin 3 → ℝ) ∈ E ∧
      (∀ s : Fin 2, ContDiff ℝ ∞ (lam s) ∧ ContDiff ℝ ∞ (gamma s)) ∧
      ContDiffOn ℝ ∞ u E ∧
      SatisfiesWaveRelation A lam gamma Set.univ ∧
      SatisfiesHolonomicParametrization gamma id Set.univ ∧
      (∀ v : Fin 2 → ℝ, IsUnit (leadingWaveMatrix (by decide : 2 ≤ 3) lam v)) ∧
      SatisfiesKWaveEq lam id u E ∧
      (∀ x ∈ E, IsUnit (phiMatrix lam id x (u x))) ∧
      Module.finrank ℝ (LinearMap.range (fderiv ℝ u 0).toLinearMap) = 2 ∧
      (∀ a : Fin (3 - 2),
        IsGraphTangentOn (canonicalSymmetryField (by decide : 2 ≤ 3) lam a) u E) ∧
      SatisfiesHydrodynamicSystem A u E ∧
      SatisfiesConditionalSymmetrySystem (by decide : 2 ≤ 3) A lam
        (leadingProj (by decide : 2 ≤ 3))
        ((fun x ↦ rectifiedSpaceCoord (by decide : 2 ≤ 3) lam x (u x)) '' E) ∧
      (∀ V ∈ 𝓝 (0 : Fin 3 → ℝ), ¬ SatisfiesHodographInvolutivity lam gamma (u '' V)) ∧
      (∀ U : Set (Fin 2 → ℝ), (0 : Fin 2 → ℝ) ∈ U →
        ∀ alpha beta : Fin 2 → Fin 2 → (Fin 2 → ℝ) → ℝ,
          ¬ SatisfiesSecondOrderWaveConstraint (fun s r ↦ lam s (id r)) alpha beta U) ∧
      (∀ V ∈ 𝓝 (0 : Fin 3 → ℝ), ¬ ∃ xi : Fin 2 → (Fin 3 → ℝ) → ℝ,
        SatisfiesPfaffianWaveSystem xi (fun s r ↦ lam s (id r))
          (fun x ↦ riemannInvariants lam x (u x)) (V ∩ E)) := by
  refine ⟨relaxationMatrix, relaxationWave, relaxationGamma, relaxationDomain, relaxationSolution,
    isOpen_relaxationDomain, zero_mem_relaxationDomain,
    fun s ↦ ⟨contDiff_relaxationWave s, contDiff_relaxationGamma s⟩,
    contDiffOn_relaxationSolution, satisfiesWaveRelation_relaxation,
    satisfiesHolonomicParametrization_relaxation, isUnit_leadingWaveMatrix_relaxation,
    satisfiesKWaveEq_relaxationSolution, fun _ hx ↦ isUnit_phiMatrix_relaxationSolution hx,
    finrank_fderiv_relaxationSolution_zero, isGraphTangentOn_relaxationSolution,
    satisfiesHydrodynamicSystem_relaxationSolution, ?_,
    fun _ hV ↦ not_satisfiesHodographInvolutivity_relaxation_nhds hV,
    fun _ h0 alpha beta ↦ not_satisfiesSecondOrderWaveConstraint_relaxation h0 alpha beta,
    fun _ hV ↦ not_satisfiesPfaffianWaveSystem_relaxation hV⟩
  rw [image_rectifiedSpaceCoord_relaxationDomain]
  exact satisfiesConditionalSymmetrySystem_relaxation

end Papers.arxiv_2108_04767
