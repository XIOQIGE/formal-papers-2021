module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lyudmila Grigoryeva, Allen Hart, Juan-Pablo
   Ortega, "Learning strange attractors with reservoir systems", arXiv:2108.05024,
   https://arxiv.org/abs/2108.05024, DOI: https://doi.org/10.1088/1361-6544/ace492. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05024.LinearReservoirDefs
public import Papers.arxiv_2108_05024.RiemannianC1Space
public import Papers.arxiv_2108_05024.SpectralRadius

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Existence and Uniqueness of Differentiable Generalized Synchronizations

This file formalizes the existence and uniqueness of `C^1` generalized synchronizations (Section 2
of Grigoryeva, Hart, and Ortega, *Learning strange attractors with reservoir systems*,
`arXiv:2108.05024`):

1. **General nonlinear `C^2` state maps (Theorem 2.1)**:
   - `partialFxSup`, `partialFzSup`, `partialFxxSup`, `partialFxzSup`: supremum bounds
     `L_{F_x}`, `L_{F_z}`, `L_{F_{xx}}`, `L_{F_{xz}}` on partial derivatives over
     `V \times \omega(M)`.
   - `differentiable_generalized_synchronization`: construction of an invariant compact convex
     subset `W \subseteq V`, the `(\phi, \omega)`-Echo State Property on `W`, and a unique `C^1` map
     `f : M → W` satisfying `IsGeneralizedSynchronizationOn`, `IsGSRecursion`, and orbit
     uniqueness, obtained by Banach fixed-point contraction in `riemannianC1Norm g \delta`.
2. **Linear state-space specialization (Corollary 2.2)**:
   - `linearGS_exists_unique_of_opNorm_lt`: under `\|A\| < \min\{1, 1/\|T\phi^{-1}\|_\infty\}`,
     the linear system has both `HasEchoStateProperty` on `W` and `HasBoundedEchoStateProperty`,
     and `linearGS A C \phi \omega` is `C^1`, `W`-valued, and satisfies
     `IsGeneralizedSynchronizationOn`, `IsGeneralizedSynchronization`, `IsGSRecursion`, and
     uniqueness among bounded solutions to `IsGSRecursion`.
3. **Spectral-radius `C^0` existence (Proposition 2.3(i))**:
   - `linearGS_continuous_of_spectralRadius_lt_one`: on any manifold (not necessarily compact),
     `\rho(A) < 1` and bounded continuous `\omega` imply `linearGS A C \phi \omega` converges
     everywhere, is continuous and bounded, satisfies `IsGSRecursion` and
     `IsGeneralizedSynchronization`, and yields `HasBoundedEchoStateProperty`.

## Main declarations

* `partialFxSup`, `partialFzSup`, `partialFxxSup`, `partialFxzSup`.
* `differentiable_generalized_synchronization`.
* `linearGS_exists_unique_of_opNorm_lt`.
* `linearGS_continuous_of_spectralRadius_lt_one`.

## Source correspondence

- `RC21.tex` (compiled text up to `\end{document}`):
  - Section 2 (`RC21.tex:179-204`, eqs. `Ls for F`, `condition for lfx in differentiable`,
    `differentiable generalized synchronizations theorem`): `partialFxSup`, `partialFzSup`,
    `partialFxxSup`, `partialFxzSup`, `differentiable_generalized_synchronization`.
  - Section 2 (`RC21.tex:213-232`, eqs. `condition for GS linear`,
    `functional form GS linear case`, `GS linear case`): `linearGS_exists_unique_of_opNorm_lt`.
  - Section 2 (`RC21.tex:236-240`, `generalized synch with spectral radius` part (i)):
    `linearGS_continuous_of_spectralRadius_lt_one`.
-/

@[expose] public section

namespace Papers.arxiv_2108_05024

open Bundle Filter Manifold Metric Set Topology
open scoped Bundle Manifold NNReal

section PartialBounds

variable {N d : ℕ}

/-- Supremum bound `L_{F_x} = \sup_{(x, z) \in V \times Z} \|D_x F(x, z)\|` on the state
partial derivative of `F`. -/
noncomputable def partialFxSup
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (V : Set (EuclideanSpace ℝ (Fin N))) (Z : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) ↦
    ‖fderiv ℝ (fun x' ↦ F (x', p.2)) p.1‖) '' (V ×ˢ Z))

/-- Supremum bound `L_{F_z} = \sup_{(x, z) \in V \times Z} \|D_z F(x, z)\|` on the input
partial derivative of `F`. -/
noncomputable def partialFzSup
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (V : Set (EuclideanSpace ℝ (Fin N))) (Z : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) ↦
    ‖fderiv ℝ (fun z' ↦ F (p.1, z')) p.2‖) '' (V ×ˢ Z))

/-- Supremum bound `L_{F_{xx}} = \sup_{(x, z) \in V \times Z} \|D_{xx} F(x, z)\|` on the second
state partial derivative of `F`. -/
noncomputable def partialFxxSup
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (V : Set (EuclideanSpace ℝ (Fin N))) (Z : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) ↦
    ‖fderiv ℝ (fun x' ↦ fderiv ℝ (fun x'' ↦ F (x'', p.2)) x') p.1‖) '' (V ×ˢ Z))

/-- Supremum bound `L_{F_{xz}} = \sup_{(x, z) \in V \times Z} \|D_{xz} F(x, z)\|` on the mixed
partial derivative `D_x (D_z F)` of `F`. -/
noncomputable def partialFxzSup
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (V : Set (EuclideanSpace ℝ (Fin N))) (Z : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) ↦
    ‖fderiv ℝ (fun x' ↦ fderiv ℝ (fun z' ↦ F (x', z')) p.2) p.1‖) '' (V ×ˢ Z))

/-- Definitional equality for `partialFxSup`. -/
theorem partialFxSup_def
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (V : Set (EuclideanSpace ℝ (Fin N))) (Z : Set (EuclideanSpace ℝ (Fin d))) :
    partialFxSup F V Z = sSup ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) ↦
      ‖fderiv ℝ (fun x' ↦ F (x', p.2)) p.1‖) '' (V ×ˢ Z)) := rfl

/-- Definitional equality for `partialFzSup`. -/
theorem partialFzSup_def
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (V : Set (EuclideanSpace ℝ (Fin N))) (Z : Set (EuclideanSpace ℝ (Fin d))) :
    partialFzSup F V Z = sSup ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) ↦
      ‖fderiv ℝ (fun z' ↦ F (p.1, z')) p.2‖) '' (V ×ˢ Z)) := rfl

/-- Definitional equality for `partialFxxSup`. -/
theorem partialFxxSup_def
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (V : Set (EuclideanSpace ℝ (Fin N))) (Z : Set (EuclideanSpace ℝ (Fin d))) :
    partialFxxSup F V Z = sSup ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) ↦
      ‖fderiv ℝ (fun x' ↦ fderiv ℝ (fun x'' ↦ F (x'', p.2)) x') p.1‖) '' (V ×ˢ Z)) := rfl

/-- Definitional equality for `partialFxzSup`. -/
theorem partialFxzSup_def
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (V : Set (EuclideanSpace ℝ (Fin N))) (Z : Set (EuclideanSpace ℝ (Fin d))) :
    partialFxzSup F V Z = sSup ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) ↦
      ‖fderiv ℝ (fun x' ↦ fderiv ℝ (fun z' ↦ F (x', z')) p.2) p.1‖) '' (V ×ˢ Z)) := rfl

private theorem sSup_image_nonneg {α : Type*} (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (s : Set α) :
    0 ≤ sSup (f '' s) := by
  by_cases hs : s.Nonempty
  · obtain ⟨a, ha⟩ := hs
    by_cases hbdd : BddAbove (f '' s)
    · exact (hf a).trans (le_csSup hbdd ⟨a, ha, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty.mp hs, Set.image_empty, Real.sSup_empty]

theorem partialFxSup_nonneg
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (V : Set (EuclideanSpace ℝ (Fin N))) (Z : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ partialFxSup F V Z :=
  sSup_image_nonneg _ (fun _ ↦ ContinuousLinearMap.opNorm_nonneg _) _

theorem partialFzSup_nonneg
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (V : Set (EuclideanSpace ℝ (Fin N))) (Z : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ partialFzSup F V Z :=
  sSup_image_nonneg _ (fun _ ↦ ContinuousLinearMap.opNorm_nonneg _) _

theorem partialFxxSup_nonneg
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (V : Set (EuclideanSpace ℝ (Fin N))) (Z : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ partialFxxSup F V Z :=
  sSup_image_nonneg _ (fun _ ↦ ContinuousLinearMap.opNorm_nonneg _) _

theorem partialFxzSup_nonneg
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (V : Set (EuclideanSpace ℝ (Fin N))) (Z : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ partialFxzSup F V Z :=
  sSup_image_nonneg _ (fun _ ↦ ContinuousLinearMap.opNorm_nonneg _) _

/-- Condition `L_{F_x} < 1` and `L_{F_x} \cdot \|T\phi^{-1}\|_\infty < 1` matches
`L_{F_x} < \min\{1, 1/\|T\phi^{-1}\|_\infty\}` whenever `\|T\phi^{-1}\|_\infty > 0`. -/
private theorem lt_one_and_mul_lt_one_iff_lt_min_inv {a b : ℝ} (hb : 0 < b) :
    (a < 1 ∧ a * b < 1) ↔ a < min 1 (1 / b) := by
  rw [lt_min_iff, lt_div_iff₀ hb]

end PartialBounds

section NonlinearGS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [CompactSpace M] [LocallyCompactSpace H]
  {r_g : WithTop ℕ∞} {r_φ : WithTop ℕ∞} {N d : ℕ}

private theorem contDiffAt_fst_slice
    {F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {D_N : Set (EuclideanSpace ℝ (Fin N))} {D_d : Set (EuclideanSpace ℝ (Fin d))}
    (hDN : IsOpen D_N) (hF : ContDiffOn ℝ 2 F (D_N ×ˢ D_d))
    {x : EuclideanSpace ℝ (Fin N)} {z : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ D_N) (hz : z ∈ D_d) :
    ContDiffAt ℝ 2 (fun x' ↦ F (x', z)) x := by
  have hcomp : ContDiffOn ℝ 2 (fun x' ↦ F (x', z)) D_N :=
    hF.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hy ↦ ⟨hy, hz⟩
  exact hcomp.contDiffAt (hDN.mem_nhds hx)

private theorem fderiv_prod_apply
    {F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {D_N : Set (EuclideanSpace ℝ (Fin N))} {D_d : Set (EuclideanSpace ℝ (Fin d))}
    (hDN : IsOpen D_N) (hDd : IsOpen D_d) (hF : ContDiffOn ℝ 2 F (D_N ×ˢ D_d))
    {x : EuclideanSpace ℝ (Fin N)} {z : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ D_N) (hz : z ∈ D_d)
    (u : EuclideanSpace ℝ (Fin N)) (w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ F (x, z) (u, w) =
      fderiv ℝ (fun x' ↦ F (x', z)) x u + fderiv ℝ (fun z' ↦ F (x, z')) z w := by
  have hFd : DifferentiableAt ℝ F (x, z) :=
    (hF.contDiffAt ((hDN.prod hDd).mem_nhds ⟨hx, hz⟩)).differentiableAt (by simp)
  have h1 : fderiv ℝ (fun x' ↦ F (x', z)) x =
      (fderiv ℝ F (x, z)).comp (ContinuousLinearMap.inl ℝ _ _) := by
    have ha : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin N) ↦ (x', z))
        (ContinuousLinearMap.inl ℝ _ _) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const z x)
    exact (hFd.hasFDerivAt.comp x ha).fderiv
  have h2 : fderiv ℝ (fun z' ↦ F (x, z')) z =
      (fderiv ℝ F (x, z)).comp (ContinuousLinearMap.inr ℝ _ _) := by
    have ha : HasFDerivAt (fun z' : EuclideanSpace ℝ (Fin d) ↦ (x, z'))
        (ContinuousLinearMap.inr ℝ _ _) z :=
      (hasFDerivAt_const x z).prodMk (hasFDerivAt_id z)
    exact (hFd.hasFDerivAt.comp z ha).fderiv
  rw [h1, h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← map_add, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.mk_add_mk,
    add_zero, zero_add]

private theorem norm_sub_le_partialFxSup
    {F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {D_N : Set (EuclideanSpace ℝ (Fin N))} {D_d : Set (EuclideanSpace ℝ (Fin d))}
    (hDN : IsOpen D_N) (hF : ContDiffOn ℝ 2 F (D_N ×ˢ D_d))
    {V : Set (EuclideanSpace ℝ (Fin N))} (hVD : V ⊆ D_N) (hVc : Convex ℝ V)
    {Z : Set (EuclideanSpace ℝ (Fin d))} (hZD : Z ⊆ D_d)
    (hbdd : BddAbove ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) ↦
      ‖fderiv ℝ (fun x' ↦ F (x', p.2)) p.1‖) '' (V ×ˢ Z)))
    {x₁ x₂ : EuclideanSpace ℝ (Fin N)} (hx₁ : x₁ ∈ V) (hx₂ : x₂ ∈ V)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Z) :
    ‖F (x₁, z) - F (x₂, z)‖ ≤ partialFxSup F V Z * ‖x₁ - x₂‖ := by
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fun x' : EuclideanSpace ℝ (Fin N) ↦ F (x', z))
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) hVc hx₂ hx₁
  · exact (contDiffAt_fst_slice hDN hF (hVD hx) (hZD hz)).differentiableAt
      (mod_cast (by decide : (2 : ℕ) ≠ 0))
  · exact le_csSup hbdd ⟨(x, z), ⟨hx, hz⟩, rfl⟩

private theorem norm_fderiv_fst_sub_le_partialFxxSup
    {F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {D_N : Set (EuclideanSpace ℝ (Fin N))} {D_d : Set (EuclideanSpace ℝ (Fin d))}
    (hDN : IsOpen D_N) (hF : ContDiffOn ℝ 2 F (D_N ×ˢ D_d))
    {V : Set (EuclideanSpace ℝ (Fin N))} (hVD : V ⊆ D_N) (hVc : Convex ℝ V)
    {Z : Set (EuclideanSpace ℝ (Fin d))} (hZD : Z ⊆ D_d)
    (hbdd : BddAbove ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) ↦
      ‖fderiv ℝ (fun x' ↦ fderiv ℝ (fun x'' ↦ F (x'', p.2)) x') p.1‖) '' (V ×ˢ Z)))
    {x₁ x₂ : EuclideanSpace ℝ (Fin N)} (hx₁ : x₁ ∈ V) (hx₂ : x₂ ∈ V)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Z) :
    ‖fderiv ℝ (fun x' ↦ F (x', z)) x₁ - fderiv ℝ (fun x' ↦ F (x', z)) x₂‖ ≤
      partialFxxSup F V Z * ‖x₁ - x₂‖ := by
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fun x' : EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (fun x'' ↦ F (x'', z)) x')
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) hVc hx₂ hx₁
  · exact ((contDiffAt_fst_slice hDN hF (hVD hx) (hZD hz)).fderiv_right
      (mod_cast (by decide : 1 + 1 ≤ 2))).differentiableAt one_ne_zero
  · exact le_csSup hbdd ⟨(x, z), ⟨hx, hz⟩, rfl⟩

private theorem norm_fderiv_snd_sub_le_partialFxzSup
    {F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {D_N : Set (EuclideanSpace ℝ (Fin N))} {D_d : Set (EuclideanSpace ℝ (Fin d))}
    (hDN : IsOpen D_N) (hDd : IsOpen D_d) (hF : ContDiffOn ℝ 2 F (D_N ×ˢ D_d))
    {V : Set (EuclideanSpace ℝ (Fin N))} (hVD : V ⊆ D_N) (hVc : Convex ℝ V)
    {Z : Set (EuclideanSpace ℝ (Fin d))} (hZD : Z ⊆ D_d)
    (hbdd : BddAbove ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) ↦
      ‖fderiv ℝ (fun x' ↦ fderiv ℝ (fun z' ↦ F (x', z')) p.2) p.1‖) '' (V ×ˢ Z)))
    {x₁ x₂ : EuclideanSpace ℝ (Fin N)} (hx₁ : x₁ ∈ V) (hx₂ : x₂ ∈ V)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Z) :
    ‖fderiv ℝ (fun z' ↦ F (x₁, z')) z - fderiv ℝ (fun z' ↦ F (x₂, z')) z‖ ≤
      partialFxzSup F V Z * ‖x₁ - x₂‖ := by
  let inrCLM := ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin d))
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fun x' : EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (fun z' ↦ F (x', z')) z)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) hVc hx₂ hx₁
  · have hxz_mem : (x, z) ∈ D_N ×ˢ D_d := ⟨hVD hx, hZD hz⟩
    have hDF_x : ContDiffAt ℝ 1 (fun x' : EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ F (x', z)) x := by
      have hcd : ContDiffAt ℝ 2 F (x, z) := hF.contDiffAt ((hDN.prod hDd).mem_nhds hxz_mem)
      exact (hcd.fderiv_right (m := 1) (mod_cast (by decide : 1 + 1 ≤ 2))).comp x
        (contDiffAt_id.prodMk contDiffAt_const)
    have hcomp_eq : (fun x' : EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (fun z' ↦ F (x', z')) z) =ᶠ[𝓝 x]
        fun x' ↦ (fderiv ℝ F (x', z)).comp inrCLM := by
      filter_upwards [hDN.mem_nhds (hVD hx)] with x' hx'
      have hFd : DifferentiableAt ℝ F (x', z) :=
        (hF.contDiffAt ((hDN.prod hDd).mem_nhds ⟨hx', hZD hz⟩)).differentiableAt
          (mod_cast (by decide : (2 : ℕ) ≠ 0))
      have ha : HasFDerivAt (fun z' : EuclideanSpace ℝ (Fin d) ↦ (x', z')) inrCLM z :=
        (hasFDerivAt_const x' z).prodMk (hasFDerivAt_id z)
      exact (hFd.hasFDerivAt.comp z ha).fderiv
    have hpost : ContDiffAt ℝ 1 (fun x' : EuclideanSpace ℝ (Fin N) ↦
        (fderiv ℝ F (x', z)).comp inrCLM) x :=
      hDF_x.clm_comp contDiffAt_const
    exact (hpost.congr_of_eventuallyEq hcomp_eq).differentiableAt one_ne_zero
  · exact le_csSup hbdd ⟨(x, z), ⟨hx, hz⟩, rfl⟩

private theorem exists_compact_convex_invariant_subset
    {F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {D_N : Set (EuclideanSpace ℝ (Fin N))} {D_d : Set (EuclideanSpace ℝ (Fin d))}
    (hDN : IsOpen D_N) (hF : ContDiffOn ℝ 2 F (D_N ×ˢ D_d))
    {V : Set (EuclideanSpace ℝ (Fin N))} (hV_ne : V.Nonempty) (hVD : V ⊆ D_N)
    (hV_closed : IsClosed V) (hV_conv : Convex ℝ V)
    {Z : Set (EuclideanSpace ℝ (Fin d))} (hZ_comp : IsCompact Z) (hZD : Z ⊆ D_d)
    (hFV : MapsTo F (V ×ˢ Z) V)
    (hbdd_x : BddAbove ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) ↦
      ‖fderiv ℝ (fun x' ↦ F (x', p.2)) p.1‖) '' (V ×ˢ Z)))
    (hFx_lt : partialFxSup F V Z < 1) :
    ∃ W : Set (EuclideanSpace ℝ (Fin N)),
      W.Nonempty ∧ IsCompact W ∧ Convex ℝ W ∧ W ⊆ V ∧ MapsTo F (W ×ˢ Z) W := by
  obtain ⟨v₀, hv₀⟩ := hV_ne
  rcases Z.eq_empty_or_nonempty with rfl | hZ_ne
  · refine ⟨{v₀}, Set.singleton_nonempty v₀, isCompact_singleton, convex_singleton v₀,
      Set.singleton_subset_iff.mpr hv₀, ?_⟩
    rw [Set.prod_empty]
    exact Set.mapsTo_empty F {v₀}
  · have himg : IsCompact (F '' ({v₀} ×ˢ Z)) :=
      (isCompact_singleton.prod hZ_comp).image_of_continuousOn
        (hF.continuousOn.mono (Set.prod_mono (Set.singleton_subset_iff.mpr (hVD hv₀)) hZD))
    obtain ⟨r, hr0, hr⟩ : ∃ r ≥ 0, ∀ z ∈ Z, ‖F (v₀, z) - v₀‖ ≤ r := by
      have hsub : IsCompact ((fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y - v₀‖) ''
          (F '' ({v₀} ×ˢ Z))) :=
        himg.image (continuous_id.sub continuous_const).norm
      obtain ⟨r, hr⟩ := hsub.bddAbove
      refine ⟨max r 0, le_max_right _ _, fun z hz ↦ ?_⟩
      exact (hr ⟨F (v₀, z), ⟨(v₀, z), ⟨rfl, hz⟩, rfl⟩, rfl⟩).trans (le_max_left _ _)
    let c : ℝ := partialFxSup F V Z
    have hc0 : 0 ≤ c := partialFxSup_nonneg F V Z
    have h1c : 0 < 1 - c := sub_pos.mpr hFx_lt
    let R₀ : ℝ := r / (1 - c)
    have hR₀ : 0 ≤ R₀ := div_nonneg hr0 h1c.le
    let W : Set (EuclideanSpace ℝ (Fin N)) := V ∩ Metric.closedBall v₀ R₀
    refine ⟨W, ⟨v₀, hv₀, Metric.mem_closedBall_self hR₀⟩,
      (isCompact_closedBall v₀ R₀).of_isClosed_subset
        (hV_closed.inter isClosed_closedBall) Set.inter_subset_right,
      hV_conv.inter (convex_closedBall v₀ R₀), Set.inter_subset_left, ?_⟩
    rintro ⟨x, z⟩ ⟨⟨hxV, hxB⟩, hzZ⟩
    refine ⟨hFV ⟨hxV, hzZ⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hxB ⊢
    calc ‖F (x, z) - v₀‖
        = ‖(F (x, z) - F (v₀, z)) + (F (v₀, z) - v₀)‖ := by abel_nf
      _ ≤ ‖F (x, z) - F (v₀, z)‖ + ‖F (v₀, z) - v₀‖ := norm_add_le _ _
      _ ≤ c * ‖x - v₀‖ + r :=
          add_le_add (norm_sub_le_partialFxSup hDN hF hVD hV_conv hZD hbdd_x hxV hv₀ hzZ)
            (hr z hzZ)
      _ ≤ c * R₀ + r := add_le_add (mul_le_mul_of_nonneg_left hxB hc0) le_rfl
      _ = R₀ := by dsimp [R₀]; field_simp [h1c.ne']; ring

omit [LocallyCompactSpace E] [IsManifold I 1 M]
  [CompactSpace M] [LocallyCompactSpace H] in
private theorem unique_driveResponseSol_of_compact
    {F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {D_N : Set (EuclideanSpace ℝ (Fin N))} {D_d : Set (EuclideanSpace ℝ (Fin d))}
    (hDN : IsOpen D_N) (hF : ContDiffOn ℝ 2 F (D_N ×ˢ D_d))
    {V : Set (EuclideanSpace ℝ (Fin N))} (hVD : V ⊆ D_N) (hV_conv : Convex ℝ V)
    {W : Set (EuclideanSpace ℝ (Fin N))} (hW_comp : IsCompact W) (hWV : W ⊆ V)
    (φ : M ≃ₘ^r_φ⟮I, I⟯ M) (ω : M → EuclideanSpace ℝ (Fin d))
    (hωD : Set.range ω ⊆ D_d)
    (hbdd_x : BddAbove ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) ↦
      ‖fderiv ℝ (fun x' ↦ F (x', p.2)) p.1‖) '' (V ×ˢ Set.range ω)))
    (hFx_lt : partialFxSup F V (Set.range ω) < 1)
    {m : M} {x y : ℤ → EuclideanSpace ℝ (Fin N)}
    (hxW : ∀ t : ℤ, x t ∈ W) (hyW : ∀ t : ℤ, y t ∈ W)
    (hx : IsDriveResponseSol F φ ω m x) (hy : IsDriveResponseSol F φ ω m y) :
    x = y := by
  let c : ℝ := partialFxSup F V (Set.range ω)
  have hc0 : 0 ≤ c := partialFxSup_nonneg F V (Set.range ω)
  obtain ⟨B, hB⟩ := (hW_comp.image continuous_norm).bddAbove
  let K : ℝ := max (2 * B) 0
  have hK0 : 0 ≤ K := le_max_right _ _
  have hstep : ∀ t : ℤ, ‖x t - y t‖ ≤ c * ‖x (t - 1) - y (t - 1)‖ := by
    intro t
    rw [hx t, hy t]
    exact norm_sub_le_partialFxSup hDN hF hVD hV_conv hωD hbdd_x
      (hWV (hxW (t - 1))) (hWV (hyW (t - 1))) ⟨_, rfl⟩
  have hiter : ∀ k : ℕ, ∀ t : ℤ, ‖x t - y t‖ ≤ c ^ k * K := by
    intro k
    induction k with
    | zero =>
      intro t
      rw [pow_zero, one_mul]
      have hxt : ‖x t‖ ≤ B := hB ⟨x t, hxW t, rfl⟩
      have hyt : ‖y t‖ ≤ B := hB ⟨y t, hyW t, rfl⟩
      exact (norm_sub_le _ _).trans
        ((add_le_add hxt hyt).trans (by linarith [le_max_left (2 * B) 0]))
    | succ k ih =>
      intro t
      calc ‖x t - y t‖ ≤ c * ‖x (t - 1) - y (t - 1)‖ := hstep t
        _ ≤ c * (c ^ k * K) := mul_le_mul_of_nonneg_left (ih (t - 1)) hc0
        _ = c ^ (k + 1) * K := by ring
  ext1 t
  have htend : Tendsto (fun k : ℕ ↦ c ^ k * K) atTop (𝓝 (0 * K)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hFx_lt).mul_const K
  rw [zero_mul] at htend
  have hle0 : ‖x t - y t‖ ≤ 0 := ge_of_tendsto htend (Eventually.of_forall fun k ↦ hiter k t)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)

omit [LocallyCompactSpace E] [IsManifold I 1 M]
  [CompactSpace M] [LocallyCompactSpace H] in
private theorem mvfderiv_nonlinear_step
    {F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {D_N : Set (EuclideanSpace ℝ (Fin N))} {D_d : Set (EuclideanSpace ℝ (Fin d))}
    (hDN : IsOpen D_N) (hDd : IsOpen D_d) (hF : ContDiffOn ℝ 2 F (D_N ×ˢ D_d))
    (hr_φ : 1 ≤ r_φ) (φ : M ≃ₘ^r_φ⟮I, I⟯ M)
    (ω : C^1⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin d)), EuclideanSpace ℝ (Fin d)⟯)
    (hωD : Set.range ω ⊆ D_d)
    (f : C^1⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯)
    (hfD : ∀ m : M, f m ∈ D_N) :
    ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 (fun m ↦ F (f (φ.symm m), ω m)) ∧
    ∀ m : M, ∀ v : TangentSpace I m,
      mvfderiv I (fun y ↦ F (f (φ.symm y), ω y)) m v =
        fderiv ℝ (fun x' ↦ F (x', ω m)) (f (φ.symm m))
            (mvfderiv I (f : M → EuclideanSpace ℝ (Fin N)) (φ.symm m) (mfderiv I I φ.symm m v)) +
          fderiv ℝ (fun z' ↦ F (f (φ.symm m), z')) (ω m)
            (mvfderiv I (ω : M → EuclideanSpace ℝ (Fin d)) m v) := by
  have hφ_symm_1 : ContMDiff I I 1 φ.symm := φ.symm.contMDiff.of_le hr_φ
  have hpair_cm : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d)) 1
      (fun m ↦ (f (φ.symm m), ω m)) :=
    (f.contMDiff.comp hφ_symm_1).prodMk_space ω.contMDiff
  have hF_cm : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1
      (fun m ↦ F (f (φ.symm m), ω m)) := by
    intro m
    have hF_at : ContDiffAt ℝ 1 F (f (φ.symm m), ω m) :=
      (hF.contDiffAt ((hDN.prod hDd).mem_nhds ⟨hfD (φ.symm m), hωD ⟨m, rfl⟩⟩)).of_le
        (mod_cast (by decide : (1 : ℕ) ≤ 2))
    exact hF_at.contMDiffAt.comp m (hpair_cm m)
  refine ⟨hF_cm, fun m v ↦ ?_⟩
  have hFd : DifferentiableAt ℝ F (f (φ.symm m), ω m) :=
    (hF.contDiffAt ((hDN.prod hDd).mem_nhds ⟨hfD (φ.symm m), hωD ⟨m, rfl⟩⟩)).differentiableAt
      (mod_cast (by decide : (2 : ℕ) ≠ 0))
  have hpair_md : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d))
      (fun y ↦ (f (φ.symm y), ω y)) m :=
    hpair_cm.mdifferentiable one_ne_zero m
  have hf_md : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (f : M → _) (φ.symm m) :=
    f.contMDiff.mdifferentiable one_ne_zero (φ.symm m)
  have hφ_md : MDifferentiableAt I I φ.symm m := hφ_symm_1.mdifferentiable one_ne_zero m
  have hω_md : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (ω : M → _) m :=
    ω.contMDiff.mdifferentiable one_ne_zero m
  have hpair_deriv : mvfderiv I (fun y ↦ (f (φ.symm y), ω y)) m v =
      (mvfderiv I (f : M → _) (φ.symm m) (mfderiv I I φ.symm m v), mvfderiv I (ω : M → _) m v) := by
    refine Prod.ext ?_ ?_ <;> dsimp only
    · have h1 := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N))
          (EuclideanSpace ℝ (Fin d))).mvfderiv_comp_apply hpair_md v
      rw [show (⇑(ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N))
          (EuclideanSpace ℝ (Fin d))) ∘ fun y ↦ (f (φ.symm y), ω y)) =
          fun y ↦ f (φ.symm y) from rfl] at h1
      change mvfderiv I (fun y ↦ f (φ.symm y)) m v =
        (mvfderiv I (fun y ↦ (f (φ.symm y), ω y)) m v).1 at h1
      rw [← h1]
      exact mvfderiv_comp_apply m hf_md hφ_md v
    · have h2 := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N))
          (EuclideanSpace ℝ (Fin d))).mvfderiv_comp_apply hpair_md v
      rw [show (⇑(ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N))
          (EuclideanSpace ℝ (Fin d))) ∘ fun y ↦ (f (φ.symm y), ω y)) = (ω : M → _) from rfl] at h2
      change mvfderiv I (ω : M → _) m v =
        (mvfderiv I (fun y ↦ (f (φ.symm y), ω y)) m v).2 at h2
      exact h2.symm
  rw [show (fun y ↦ F (f (φ.symm y), ω y)) = F ∘ (fun y ↦ (f (φ.symm y), ω y)) from rfl,
    TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (g := fun y ↦ (f (φ.symm y), ω y)) (φ := F) hFd hpair_md v, hpair_deriv]
  exact fderiv_prod_apply hDN hDd hF (hfD (φ.symm m)) (hωD ⟨m, rfl⟩) _ _

/-- **Theorem 2.1 (Existence and uniqueness of differentiable generalized synchronizations,
`RC21.tex:189-204`).** Let `\phi \in \mathrm{Diff}^{r_\phi}(M)` (`r_\phi \ge 1`) be a dynamical
system on a compact manifold `M` endowed with a Riemannian metric `g`, let
`\omega \in C^1(M, \mathbb{R}^d)`, and let `F \in C^2(D_N \times D_d, D_N)` with `D_N, D_d` open,
`\omega(M) \subseteq D_d`, and `V \subseteq D_N` nonempty closed convex such that
`F(V \times \omega(M)) \subseteq V`. Assume the four partial-derivative suprema on
`V \times \omega(M)` are finite and satisfy
`L_{F_x} < 1` and `L_{F_x} \|T\phi^{-1}\|_\infty < 1`.
Then there exists a nonempty compact convex invariant subset `W \subseteq V` such that:
1. The system `(F, W, \omega)` has the `(\phi, \omega)`-Echo State Property, and there exists a
   generalized synchronization `f \in C^1(M, W)` realizing all `W`-valued drive-response solutions.
2. `f` is the unique `W`-valued (and hence unique `C^1(M, W)`) generalized synchronization. -/
theorem differentiable_generalized_synchronization
    (g : Bundle.ContMDiffRiemannianMetric I r_g E (fun x : M ↦ TangentSpace I x))
    (hr_φ : 1 ≤ r_φ) (φ : M ≃ₘ^r_φ⟮I, I⟯ M)
    (ω : C^1⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin d)), EuclideanSpace ℝ (Fin d)⟯)
    {F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {D_N : Set (EuclideanSpace ℝ (Fin N))} {D_d : Set (EuclideanSpace ℝ (Fin d))}
    (hDN : IsOpen D_N) (hDd : IsOpen D_d) (hF : ContDiffOn ℝ 2 F (D_N ×ˢ D_d))
    (hωD : Set.range ω ⊆ D_d)
    {V : Set (EuclideanSpace ℝ (Fin N))} (hV_ne : V.Nonempty) (hVD : V ⊆ D_N)
    (hV_closed : IsClosed V) (hV_conv : Convex ℝ V)
    (hFV : MapsTo F (V ×ˢ Set.range ω) V)
    (hbdd_x : BddAbove ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) ↦
      ‖fderiv ℝ (fun x' ↦ F (x', p.2)) p.1‖) '' (V ×ˢ Set.range ω)))
    (hbdd_z : BddAbove ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) ↦
      ‖fderiv ℝ (fun z' ↦ F (p.1, z')) p.2‖) '' (V ×ˢ Set.range ω)))
    (hbdd_xx : BddAbove ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) ↦
      ‖fderiv ℝ (fun x' ↦ fderiv ℝ (fun x'' ↦ F (x'', p.2)) x') p.1‖) '' (V ×ˢ Set.range ω)))
    (hbdd_xz : BddAbove ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) ↦
      ‖fderiv ℝ (fun x' ↦ fderiv ℝ (fun z' ↦ F (x', z')) p.2) p.1‖) '' (V ×ˢ Set.range ω)))
    (hFx_lt_one : partialFxSup F V (Set.range ω) < 1)
    (hFx_tan_lt_one : partialFxSup F V (Set.range ω) *
      supTangentMapNorm g φ.symm < 1) :
    ∃ W : Set (EuclideanSpace ℝ (Fin N)),
      W.Nonempty ∧ IsCompact W ∧ Convex ℝ W ∧ W ⊆ V ∧
      MapsTo F (W ×ˢ Set.range ω) W ∧
      HasEchoStateProperty F φ ω W ∧
      ∃ f : C^1⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯,
        Set.range f ⊆ W ∧
        IsGeneralizedSynchronizationOn F φ ω W f ∧
        IsGSRecursion F φ ω f ∧
        (∀ (m : M) (x : ℤ → EuclideanSpace ℝ (Fin N)),
          (∀ t : ℤ, x t ∈ W) → IsDriveResponseSol F φ ω m x →
          ∀ t : ℤ, x t = f ((φ.toEquiv ^ t) m)) ∧
        (∀ h : M → EuclideanSpace ℝ (Fin N),
          Set.range h ⊆ W → IsGSRecursion F φ ω h → h = f) := by
  classical
  have hZ_comp : IsCompact (Set.range (ω : M → EuclideanSpace ℝ (Fin d))) :=
    isCompact_range ω.contMDiff.continuous
  obtain ⟨W, ⟨v₀, hv₀W⟩, hW_comp, hW_conv, hWV, hFW⟩ :=
    exists_compact_convex_invariant_subset hDN hF hV_ne hVD hV_closed hV_conv
      hZ_comp hωD hFV hbdd_x hFx_lt_one
  have hφ_symm_1 : ContMDiff I I 1 φ.symm := φ.symm.contMDiff.of_le hr_φ
  let Lx : ℝ := partialFxSup F V (Set.range ω)
  let Lz : ℝ := partialFzSup F V (Set.range ω)
  let Lxx : ℝ := partialFxxSup F V (Set.range ω)
  let Lxz : ℝ := partialFxzSup F V (Set.range ω)
  have hLx0 : 0 ≤ Lx := partialFxSup_nonneg F V (Set.range ω)
  have hLz0 : 0 ≤ Lz := partialFzSup_nonneg F V (Set.range ω)
  have hLxx0 : 0 ≤ Lxx := partialFxxSup_nonneg F V (Set.range ω)
  have hLxz0 : 0 ≤ Lxz := partialFxzSup_nonneg F V (Set.range ω)
  let Tnorm : ℝ := supTangentMapNorm g φ.symm
  have hTnorm0 : 0 ≤ Tnorm := supTangentMapNorm_nonneg g hφ_symm_1
  let Dω : ℝ := supDerivNorm g ω
  have hDω0 : 0 ≤ Dω := supDerivNorm_nonneg g ω
  have h1c : 0 < 1 - Lx * Tnorm := sub_pos.mpr hFx_tan_lt_one
  let R : ℝ := (Lz * Dω) / (1 - Lx * Tnorm)
  have hR0 : 0 ≤ R := div_nonneg (mul_nonneg hLz0 hDω0) h1c.le
  have hR_eq : Lx * Tnorm * R + Lz * Dω = R := by
    dsimp [R]
    field_simp [h1c.ne']
    ring
  let K₂ : ℝ := Lxx * R * Tnorm + Lxz * Dω
  have hK₂0 : 0 ≤ K₂ := by positivity
  let δ₀ : ℝ := (1 - Lx) / (2 * (K₂ + 1))
  have hδ₀ : 0 < δ₀ := div_pos (sub_pos.mpr hFx_lt_one) (by positivity)
  let κ : ℝ := max (Lx + δ₀ * K₂) (Lx * Tnorm)
  have hκ0 : 0 ≤ κ := le_max_of_le_right (mul_nonneg hLx0 hTnorm0)
  have hκ1 : κ < 1 := by
    refine max_lt ?_ hFx_tan_lt_one
    have hmul : δ₀ * K₂ < (1 - Lx) / 2 := by
      dsimp [δ₀]
      calc ((1 - Lx) / (2 * (K₂ + 1))) * K₂
          = ((1 - Lx) / 2) * (K₂ / (K₂ + 1)) := by
              have hpos : (K₂ + 1 : ℝ) ≠ 0 := by positivity
              field_simp
        _ < ((1 - Lx) / 2) * 1 := mul_lt_mul_of_pos_left
            ((div_lt_one (by positivity)).mpr (lt_add_one K₂)) (by linarith)
        _ = (1 - Lx) / 2 := mul_one _
    linarith
  let _ := riemannianC1NormedAddCommGroup (F := EuclideanSpace ℝ (Fin N)) g δ₀ hδ₀
  let Ω : Set C^1⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯ :=
    {f | (∀ m : M, f m ∈ W) ∧ supDerivNorm g f ≤ R}
  have _ : CompleteSpace Ω :=
    completeSpace_sub_mapsTo_and_supDerivNorm_le g δ₀ hδ₀ hW_comp.isClosed R
  let stepFn : C^1⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯ →
      C^1⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯ := fun f ↦
    if hf : f ∈ Ω then
      ⟨fun m ↦ F (f (φ.symm m), ω m),
        (mvfderiv_nonlinear_step hDN hDd hF hr_φ φ ω hωD f
          fun m ↦ hVD (hWV (hf.1 m))).1⟩
    else ContMDiffMap.const v₀
  have hstep_mem : ∀ f ∈ Ω, stepFn f ∈ Ω := by
    intro f hf
    have hstep_apply : ∀ m : M, stepFn f m = F (f (φ.symm m), ω m) := fun m ↦ by
      simp only [stepFn, hf, ↓reduceDIte, ContMDiffMap.coeFn_mk]
    refine ⟨fun m ↦ ?_, ?_⟩
    · rw [hstep_apply m]
      exact hFW ⟨hf.1 (φ.symm m), ⟨m, rfl⟩⟩
    · let g_step : C^1⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯ :=
        stepFn f
      change supDerivNorm g g_step ≤ R
      rw [supDerivNorm_le_iff g g_step hR0]
      intro m
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      rw [pointwiseDerivNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ hR0 fun v ↦ ?_
      have hderiv := (mvfderiv_nonlinear_step hDN hDd hF hr_φ φ ω hωD f
        fun y ↦ hVD (hWV (hf.1 y))).2 m v
      have heq_fn : (g_step : M → EuclideanSpace ℝ (Fin N)) =
          fun y ↦ F (f (φ.symm y), ω y) := by
        ext1 y; exact hstep_apply y
      rw [heq_fn, hderiv]
      have hDx : ‖fderiv ℝ (fun x' ↦ F (x', ω m)) (f (φ.symm m))‖ ≤ Lx := by
        by_cases hM : Nonempty M
        · exact le_csSup hbdd_x ⟨(f (φ.symm m), ω m), ⟨hWV (hf.1 (φ.symm m)), ⟨m, rfl⟩⟩, rfl⟩
        · exact absurd ⟨m⟩ hM
      have hDz : ‖fderiv ℝ (fun z' ↦ F (f (φ.symm m), z')) (ω m)‖ ≤ Lz := by
        by_cases hM : Nonempty M
        · exact le_csSup hbdd_z ⟨(f (φ.symm m), ω m), ⟨hWV (hf.1 (φ.symm m)), ⟨m, rfl⟩⟩, rfl⟩
        · exact absurd ⟨m⟩ hM
      have h1 : ‖fderiv ℝ (fun x' ↦ F (x', ω m)) (f (φ.symm m))
            (mvfderiv I (f : M → _) (φ.symm m) (mfderiv I I φ.symm m v))‖ ≤
          Lx * (R * (Tnorm * ‖v‖)) := by
        calc _ ≤ ‖fderiv ℝ (fun x' ↦ F (x', ω m)) (f (φ.symm m))‖ *
              ‖mvfderiv I (f : M → _) (φ.symm m) (mfderiv I I φ.symm m v)‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ Lx * (supDerivNorm g f * riemannianTangentNorm g (φ.symm m)
                (mfderiv I I φ.symm m v)) := by
              refine mul_le_mul hDx ?_ (norm_nonneg _) hLx0
              simpa [riemannianTangentNorm_eq_norm] using
                riemannianTangentNorm_mfderiv_le_sup g f (φ.symm m) (mfderiv I I φ.symm m v)
          _ ≤ Lx * (R * (Tnorm * ‖v‖)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul hf.2 ?_
                (riemannianTangentNorm_nonneg g _ _) hR0) hLx0
              simpa [riemannianTangentNorm_eq_norm] using
                riemannianTangentNorm_tangentMap_le_sup g hφ_symm_1 m v
      have h2 : ‖fderiv ℝ (fun z' ↦ F (f (φ.symm m), z')) (ω m)
            (mvfderiv I (ω : M → _) m v)‖ ≤ Lz * (Dω * ‖v‖) := by
        calc _ ≤ ‖fderiv ℝ (fun z' ↦ F (f (φ.symm m), z')) (ω m)‖ *
              ‖mvfderiv I (ω : M → _) m v‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ Lz * (Dω * ‖v‖) := by
              refine mul_le_mul hDz ?_ (norm_nonneg _) hLz0
              simpa [riemannianTangentNorm_eq_norm] using
                riemannianTangentNorm_mfderiv_le_sup g ω m v
      calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
        _ ≤ Lx * (R * (Tnorm * ‖v‖)) + Lz * (Dω * ‖v‖) := add_le_add h1 h2
        _ = (Lx * Tnorm * R + Lz * Dω) * ‖v‖ := by ring
        _ = R * ‖v‖ := by rw [hR_eq]
  let step : Ω → Ω := fun f ↦ ⟨stepFn f.1, hstep_mem f.1 f.2⟩
  let kNN : ℝ≥0 := ⟨κ, hκ0⟩
  have hcontract : ContractingWith kNN step := by
    refine ⟨show kNN < 1 from hκ1, ?_⟩
    refine lipschitzWith_iff_dist_le_mul.mpr fun f₁ f₂ ↦ ?_
    simp_rw [Subtype.dist_eq, dist_riemannianC1]
    dsimp only [step, kNN]
    let d12 : C^1⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯ :=
      f₁.1 - f₂.1
    let s12 : C^1⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯ :=
      stepFn f₁.1 - stepFn f₂.1
    have hd12_coe : (d12 : M → EuclideanSpace ℝ (Fin N)) = (f₁.1 : M → _) - (f₂.1 : M → _) := rfl
    have hs12_coe : (s12 : M → EuclideanSpace ℝ (Fin N)) =
        (stepFn f₁.1 : M → _) - (stepFn f₂.1 : M → _) := rfl
    have hsup_bd : supNorm (s12 : M → _) ≤ Lx * supNorm (d12 : M → _) := by
      rw [supNorm_le_iff s12 (mul_nonneg hLx0 (supNorm_nonneg d12))]
      intro m
      simp only [s12, stepFn, f₁.2, f₂.2, ↓reduceDIte]
      calc ‖F (f₁.1 (φ.symm m), ω m) - F (f₂.1 (φ.symm m), ω m)‖
          ≤ Lx * ‖f₁.1 (φ.symm m) - f₂.1 (φ.symm m)‖ :=
            norm_sub_le_partialFxSup hDN hF hVD hV_conv hωD hbdd_x
              (hWV (f₁.2.1 (φ.symm m))) (hWV (f₂.2.1 (φ.symm m))) ⟨m, rfl⟩
        _ ≤ Lx * supNorm (d12 : M → _) :=
            mul_le_mul_of_nonneg_left (norm_le_supNorm d12 (φ.symm m)) hLx0
    have hderiv_bd : supDerivNorm g s12 ≤
        Lx * Tnorm * supDerivNorm g d12 + K₂ * supNorm (d12 : M → _) := by
      have hrhs : 0 ≤ Lx * Tnorm * supDerivNorm g d12 + K₂ * supNorm (d12 : M → _) :=
        add_nonneg (mul_nonneg (mul_nonneg hLx0 hTnorm0) (supDerivNorm_nonneg g d12))
          (mul_nonneg hK₂0 (supNorm_nonneg d12))
      rw [supDerivNorm_le_iff g s12 hrhs]
      intro m
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      rw [pointwiseDerivNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ hrhs fun v ↦ ?_
      have hmd1 : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (stepFn f₁.1 : M → _) m :=
        (stepFn f₁.1).contMDiff.mdifferentiable one_ne_zero m
      have hmd2 : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (stepFn f₂.1 : M → _) m :=
        (stepFn f₂.1).contMDiff.mdifferentiable one_ne_zero m
      rw [show (s12 : M → _) = (stepFn f₁.1 : M → _) - (stepFn f₂.1 : M → _) from rfl,
        mvfderiv_sub hmd1 hmd2, sub_apply]
      have h1_eq : (stepFn f₁.1 : M → _) = fun y ↦ F (f₁.1 (φ.symm y), ω y) := by
        ext1 y; simp [stepFn, f₁.2]
      have h2_eq : (stepFn f₂.1 : M → _) = fun y ↦ F (f₂.1 (φ.symm y), ω y) := by
        ext1 y; simp [stepFn, f₂.2]
      have hd1 := (mvfderiv_nonlinear_step hDN hDd hF hr_φ φ ω hωD f₁.1
        fun y ↦ hVD (hWV (f₁.2.1 y))).2 m v
      have hd2 := (mvfderiv_nonlinear_step hDN hDd hF hr_φ φ ω hωD f₂.1
        fun y ↦ hVD (hWV (f₂.2.1 y))).2 m v
      rw [h1_eq, h2_eq, hd1, hd2]
      set x₁ := f₁.1 (φ.symm m)
      set x₂ := f₂.1 (φ.symm m)
      set z := ω m
      set u₁ := mvfderiv I (f₁.1 : M → _) (φ.symm m) (mfderiv I I φ.symm m v)
      set u₂ := mvfderiv I (f₂.1 : M → _) (φ.symm m) (mfderiv I I φ.symm m v)
      set w := mvfderiv I (ω : M → _) m v
      set Ax₁ := fderiv ℝ (fun x' ↦ F (x', z)) x₁
      set Ax₂ := fderiv ℝ (fun x' ↦ F (x', z)) x₂
      set Az₁ := fderiv ℝ (fun z' ↦ F (x₁, z')) z
      set Az₂ := fderiv ℝ (fun z' ↦ F (x₂, z')) z
      have hsplit : (Ax₁ u₁ + Az₁ w) - (Ax₂ u₂ + Az₂ w) =
          Ax₁ (u₁ - u₂) + (Ax₁ - Ax₂) u₂ + (Az₁ - Az₂) w := by
        simp only [sub_apply, map_sub]
        abel
      rw [hsplit]
      have hAx1 : ‖Ax₁‖ ≤ Lx :=
        le_csSup hbdd_x ⟨(x₁, z), ⟨hWV (f₁.2.1 (φ.symm m)), ⟨m, rfl⟩⟩, rfl⟩
      have hu12 : u₁ - u₂ =
          mvfderiv I (d12 : M → _) (φ.symm m) (mfderiv I I φ.symm m v) := by
        have hf1_md := f₁.1.contMDiff.mdifferentiable one_ne_zero (φ.symm m)
        have hf2_md := f₂.1.contMDiff.mdifferentiable one_ne_zero (φ.symm m)
        rw [show (d12 : M → _) = (f₁.1 : M → _) - (f₂.1 : M → _) from rfl,
          mvfderiv_sub hf1_md hf2_md, sub_apply]
      have ht1 : ‖Ax₁ (u₁ - u₂)‖ ≤ Lx * Tnorm * supDerivNorm g d12 * ‖v‖ := by
        calc ‖Ax₁ (u₁ - u₂)‖ ≤ ‖Ax₁‖ * ‖u₁ - u₂‖ := Ax₁.le_opNorm _
          _ ≤ Lx * (supDerivNorm g d12 * riemannianTangentNorm g (φ.symm m)
                (mfderiv I I φ.symm m v)) := by
              refine mul_le_mul hAx1 ?_ (norm_nonneg _) hLx0
              rw [hu12]
              simpa [riemannianTangentNorm_eq_norm] using
                riemannianTangentNorm_mfderiv_le_sup g d12 (φ.symm m) (mfderiv I I φ.symm m v)
          _ ≤ Lx * (supDerivNorm g d12 * (Tnorm * ‖v‖)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
                (supDerivNorm_nonneg g d12)) hLx0
              simpa [riemannianTangentNorm_eq_norm] using
                riemannianTangentNorm_tangentMap_le_sup g hφ_symm_1 m v
          _ = Lx * Tnorm * supDerivNorm g d12 * ‖v‖ := by ring
      have hxdiff : ‖x₁ - x₂‖ ≤ supNorm (d12 : M → _) := norm_le_supNorm d12 (φ.symm m)
      have ht2 : ‖(Ax₁ - Ax₂) u₂‖ ≤ Lxx * R * Tnorm * supNorm (d12 : M → _) * ‖v‖ := by
        have hAx_diff : ‖Ax₁ - Ax₂‖ ≤ Lxx * ‖x₁ - x₂‖ :=
          norm_fderiv_fst_sub_le_partialFxxSup hDN hF hVD hV_conv hωD hbdd_xx
            (hWV (f₁.2.1 (φ.symm m))) (hWV (f₂.2.1 (φ.symm m))) ⟨m, rfl⟩
        have hu2 : ‖u₂‖ ≤ R * (Tnorm * ‖v‖) := by
          calc ‖u₂‖ ≤ supDerivNorm g f₂.1 * riemannianTangentNorm g (φ.symm m)
                (mfderiv I I φ.symm m v) := by
                dsimp only [u₂]
                simpa [riemannianTangentNorm_eq_norm] using
                  riemannianTangentNorm_mfderiv_le_sup g f₂.1 (φ.symm m) (mfderiv I I φ.symm m v)
            _ ≤ R * (Tnorm * ‖v‖) := by
                refine mul_le_mul f₂.2.2 ?_ (riemannianTangentNorm_nonneg g _ _) hR0
                simpa [riemannianTangentNorm_eq_norm] using
                  riemannianTangentNorm_tangentMap_le_sup g hφ_symm_1 m v
        calc ‖(Ax₁ - Ax₂) u₂‖ ≤ ‖Ax₁ - Ax₂‖ * ‖u₂‖ := (Ax₁ - Ax₂).le_opNorm u₂
          _ ≤ (Lxx * supNorm (d12 : M → _)) * (R * (Tnorm * ‖v‖)) :=
              mul_le_mul (hAx_diff.trans (mul_le_mul_of_nonneg_left hxdiff hLxx0)) hu2
                (norm_nonneg _) (mul_nonneg hLxx0 (supNorm_nonneg d12))
          _ = Lxx * R * Tnorm * supNorm (d12 : M → _) * ‖v‖ := by ring
      have ht3 : ‖(Az₁ - Az₂) w‖ ≤ Lxz * Dω * supNorm (d12 : M → _) * ‖v‖ := by
        have hAz_diff : ‖Az₁ - Az₂‖ ≤ Lxz * ‖x₁ - x₂‖ :=
          norm_fderiv_snd_sub_le_partialFxzSup hDN hDd hF hVD hV_conv hωD hbdd_xz
            (hWV (f₁.2.1 (φ.symm m))) (hWV (f₂.2.1 (φ.symm m))) ⟨m, rfl⟩
        have hw : ‖w‖ ≤ Dω * ‖v‖ := by
          dsimp only [w]
          simpa [riemannianTangentNorm_eq_norm] using riemannianTangentNorm_mfderiv_le_sup g ω m v
        calc ‖(Az₁ - Az₂) w‖ ≤ ‖Az₁ - Az₂‖ * ‖w‖ := (Az₁ - Az₂).le_opNorm w
          _ ≤ (Lxz * supNorm (d12 : M → _)) * (Dω * ‖v‖) :=
              mul_le_mul (hAz_diff.trans (mul_le_mul_of_nonneg_left hxdiff hLxz0)) hw
                (norm_nonneg _) (mul_nonneg hLxz0 (supNorm_nonneg d12))
          _ = Lxz * Dω * supNorm (d12 : M → _) * ‖v‖ := by ring
      calc ‖Ax₁ (u₁ - u₂) + (Ax₁ - Ax₂) u₂ + (Az₁ - Az₂) w‖
          ≤ ‖Ax₁ (u₁ - u₂) + (Ax₁ - Ax₂) u₂‖ + ‖(Az₁ - Az₂) w‖ := norm_add_le _ _
        _ ≤ (‖Ax₁ (u₁ - u₂)‖ + ‖(Ax₁ - Ax₂) u₂‖) + ‖(Az₁ - Az₂) w‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ Lx * Tnorm * supDerivNorm g d12 * ‖v‖ +
              Lxx * R * Tnorm * supNorm (d12 : M → _) * ‖v‖ +
              Lxz * Dω * supNorm (d12 : M → _) * ‖v‖ :=
            add_le_add (add_le_add ht1 ht2) ht3
        _ = (Lx * Tnorm * supDerivNorm g d12 + K₂ * supNorm (d12 : M → _)) * ‖v‖ := by
            dsimp [K₂]; ring
    calc riemannianC1Dist g δ₀ (stepFn f₁.1 : M → _) (stepFn f₂.1 : M → _)
        = supNorm (s12 : M → _) + δ₀ * supDerivNorm g s12 := by
            rw [riemannianC1Dist_def, riemannianC1Norm_def, hs12_coe]
      _ ≤ Lx * supNorm (d12 : M → _) +
            δ₀ * (Lx * Tnorm * supDerivNorm g d12 + K₂ * supNorm (d12 : M → _)) :=
          add_le_add hsup_bd (mul_le_mul_of_nonneg_left hderiv_bd hδ₀.le)
      _ = (Lx + δ₀ * K₂) * supNorm (d12 : M → _) + (Lx * Tnorm) * (δ₀ * supDerivNorm g d12) := by
          ring
      _ ≤ κ * supNorm (d12 : M → _) + κ * (δ₀ * supDerivNorm g d12) :=
          add_le_add
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (supNorm_nonneg d12))
            (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (mul_nonneg hδ₀.le (supDerivNorm_nonneg g d12)))
      _ = κ * riemannianC1Dist g δ₀ (f₁.1 : M → _) (f₂.1 : M → _) := by
          rw [riemannianC1Dist_def, riemannianC1Norm_def, hd12_coe]
          ring
  let f_init_base : C^1⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯ :=
    ContMDiffMap.const v₀
  have hf_init_mem : f_init_base ∈ Ω := by
    refine ⟨fun _ ↦ hv₀W, ?_⟩
    have h0 : (f_init_base : M → EuclideanSpace ℝ (Fin N)) = fun _ ↦ v₀ := rfl
    have hpt : ∀ m : M, pointwiseDerivNorm g f_init_base m = 0 := fun m ↦ by
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      rw [pointwiseDerivNorm_def, h0]
      simp only [mvfderiv_const]
      exact ContinuousLinearMap.opNorm_zero
    rw [supDerivNorm_le_iff g f_init_base hR0]
    intro m
    rw [hpt m]
    exact hR0
  let _ : Inhabited Ω := ⟨⟨f_init_base, hf_init_mem⟩⟩
  let fstar := hcontract.fixedPoint step
  have hfstar_eq : step fstar = fstar := hcontract.fixedPoint_isFixedPt
  have hrec : IsGSRecursion F φ ω fstar.1 := by
    intro m
    have hpt := congrArg (fun p : Ω ↦ p.1 m) hfstar_eq.symm
    simpa [step, stepFn, fstar.2] using hpt
  have hrange : Set.range fstar.1 ⊆ W := by
    rintro _ ⟨m, rfl⟩
    exact fstar.2.1 m
  have hesp : HasEchoStateProperty F φ ω W := by
    intro m
    refine ⟨fun t : ℤ ↦ fstar.1 ((φ.toEquiv ^ t) m),
      ⟨fun t ↦ fstar.2.1 _, hrec.isDriveResponseSol m⟩, ?_⟩
    rintro x ⟨hxW, hx⟩
    exact unique_driveResponseSol_of_compact hDN hF hVD hV_conv hW_comp hWV φ ω hωD
      hbdd_x hFx_lt_one hxW (fun t ↦ fstar.2.1 _) hx (hrec.isDriveResponseSol m)
  have hgs : IsGeneralizedSynchronizationOn F φ ω W fstar.1 :=
    IsGeneralizedSynchronizationOn.of_hasEchoStateProperty hrec hrange hesp
  refine ⟨W, ⟨v₀, hv₀W⟩, hW_comp, hW_conv, hWV, hFW, hesp, fstar.1, hrange, hgs, hrec, ?_, ?_⟩
  · intro m x hxW hx
    exact hrec.sol_eq hrange hesp hxW hx
  · intro h hhW hhrec
    exact hhrec.eq_of_hasEchoStateProperty hhW hrec hrange hesp

end NonlinearGS

section LinearCaseAndSpectralRadius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {r_g : WithTop ℕ∞} {r_φ : WithTop ℕ∞} {N : ℕ}

private noncomputable def realToE1CLE : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).symm

private noncomputable def linearStateMapE1 (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin N) :=
  matrixCLM A p.1 + (realToE1CLE.symm p.2) • C

private theorem linearStateMapE1_real (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) (z : ℝ) :
    linearStateMapE1 A C (x, realToE1CLE z) = linearStateMap A C (x, z) := by
  dsimp only [linearStateMapE1]
  rw [realToE1CLE.symm_apply_apply, linearStateMap_apply]

private theorem contDiff_linearStateMap_e1 (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) :
    ContDiff ℝ 2 (linearStateMapE1 A C) := by
  have h1 : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin 1) ↦
      matrixCLM A p.1) :=
    (matrixCLM A).contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin 1) ↦
      (realToE1CLE.symm p.2) • C) :=
    ((realToE1CLE.symm : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.comp contDiff_snd).smul
      contDiff_const
  exact h1.add h2

private theorem fderiv_linearStateMap_e1_fst (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin N))
    (z : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun x' ↦ linearStateMapE1 A C (x', z)) x = matrixCLM A :=
  ((matrixCLM A).hasFDerivAt.add_const (realToE1CLE.symm z • C)).fderiv

private theorem fderiv_linearStateMap_e1_snd (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin N))
    (z : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun z' ↦ linearStateMapE1 A C (x, z')) z =
      (realToE1CLE.symm : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).smulRight C :=
  (((realToE1CLE.symm : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.smul_const C).const_add
    (matrixCLM A x)).fderiv

/-- **Corollary 2.2 (`RC21.tex:213-232`).** For a linear state-space system
`F(x, z) = A x + z C` over a compact manifold `M` with Riemannian metric `g`, if
`\|A\| < 1` and `\|A\| \|T\phi^{-1}\|_\infty < 1`, then:
1. There exists a nonempty compact convex invariant subset `W \subseteq \mathbb{R}^N` on which
   `F` has the `(\phi, \omega)`-Echo State Property, and `F` also has the global bounded
   `(\phi, \omega)`-Echo State Property on `\ell^\infty(\mathbb{R}^N)`.
2. The generalized synchronization `linearGS A C \phi \omega` belongs to `C^1(M, \mathbb{R}^N)`,
   maps into `W`, satisfies the recursion `f(m) = A f(\phi^{-1}(m)) + \omega(m) C`, and is the
   unique bounded (and unique `W`-valued) generalized synchronization. -/
theorem linearGS_exists_unique_of_opNorm_lt
    [LocallyCompactSpace E] [IsManifold I 1 M]
    [CompactSpace M] [LocallyCompactSpace H]
    (g : Bundle.ContMDiffRiemannianMetric I r_g E (fun x : M ↦ TangentSpace I x))
    (hr_φ : 1 ≤ r_φ) (φ : M ≃ₘ^r_φ⟮I, I⟯ M) (ω : C^1⟮I, M; 𝓘(ℝ), ℝ⟯)
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hA1 : ‖matrixCLM A‖ < 1)
    (hAtan : ‖matrixCLM A‖ * supTangentMapNorm g φ.symm < 1) :
    ∃ W : Set (EuclideanSpace ℝ (Fin N)),
      W.Nonempty ∧ IsCompact W ∧ Convex ℝ W ∧
      MapsTo (linearStateMap A C) (W ×ˢ Set.range ω) W ∧
      HasEchoStateProperty (linearStateMap A C) φ ω W ∧
      HasBoundedEchoStateProperty (linearStateMap A C) φ ω ∧
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 (linearGS A C φ ω) ∧
      Set.range (linearGS A C φ ω) ⊆ W ∧
      IsGeneralizedSynchronizationOn (linearStateMap A C) φ ω W (linearGS A C φ ω) ∧
      IsGeneralizedSynchronization (linearStateMap A C) φ ω (linearGS A C φ ω) ∧
      IsGSRecursion (linearStateMap A C) φ ω (linearGS A C φ ω) ∧
      (∀ h : M → EuclideanSpace ℝ (Fin N),
        BddAbove (Set.range fun m : M ↦ ‖h m‖) →
        IsGSRecursion (linearStateMap A C) φ ω h →
        h = linearGS A C φ ω) := by
  let ωe1 : C^1⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)), EuclideanSpace ℝ (Fin 1)⟯ :=
    ⟨fun m ↦ realToE1CLE (ω m), realToE1CLE.toContinuousLinearMap.contMDiff.comp ω.contMDiff⟩
  have hF_cd : ContDiffOn ℝ 2 (linearStateMapE1 A C) (Set.univ ×ˢ Set.univ) :=
    (contDiff_linearStateMap_e1 A C).contDiffOn
  have hfx_const : ∀ p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin 1),
      ‖fderiv ℝ (fun x' ↦ linearStateMapE1 A C (x', p.2)) p.1‖ = ‖matrixCLM A‖ := fun p ↦ by
    rw [fderiv_linearStateMap_e1_fst A C p.1 p.2]
  have hfz_const : ∀ p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin 1),
      ‖fderiv ℝ (fun z' ↦ linearStateMapE1 A C (p.1, z')) p.2‖ =
        ‖(realToE1CLE.symm : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).smulRight C‖ := fun p ↦ by
    rw [fderiv_linearStateMap_e1_snd A C p.1 p.2]
  have hfxx_zero : ∀ p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin 1),
      ‖fderiv ℝ (fun x' ↦ fderiv ℝ (fun x'' ↦ linearStateMapE1 A C (x'', p.2)) x') p.1‖ = 0 :=
    fun p ↦ by
      have hfun : (fun x' ↦ fderiv ℝ (fun x'' ↦ linearStateMapE1 A C (x'', p.2)) x') =
          fun _ ↦ matrixCLM A := by
        ext1 x'; exact fderiv_linearStateMap_e1_fst A C x' p.2
      rw [hfun, fderiv_const_apply]
      exact ContinuousLinearMap.opNorm_zero
  have hfxz_zero : ∀ p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin 1),
      ‖fderiv ℝ (fun x' ↦ fderiv ℝ (fun z' ↦ linearStateMapE1 A C (x', z')) p.2) p.1‖ = 0 :=
    fun p ↦ by
      have hfun : (fun x' ↦ fderiv ℝ (fun z' ↦ linearStateMapE1 A C (x', z')) p.2) =
          fun _ ↦ (realToE1CLE.symm : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).smulRight C := by
        ext1 x'; exact fderiv_linearStateMap_e1_snd A C x' p.2
      rw [hfun, fderiv_const_apply]
      exact ContinuousLinearMap.opNorm_zero
  have hbdd_x : BddAbove ((fun p ↦ ‖fderiv ℝ (fun x' ↦ linearStateMapE1 A C (x', p.2)) p.1‖) ''
      (Set.univ ×ˢ Set.range ωe1)) :=
    ⟨‖matrixCLM A‖, by rintro _ ⟨p, _, rfl⟩; exact (hfx_const p).le⟩
  have hbdd_z : BddAbove ((fun p ↦ ‖fderiv ℝ (fun z' ↦ linearStateMapE1 A C (p.1, z')) p.2‖) ''
      (Set.univ ×ˢ Set.range ωe1)) :=
    ⟨‖(realToE1CLE.symm : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).smulRight C‖, by
      rintro _ ⟨p, _, rfl⟩; exact (hfz_const p).le⟩
  have hbdd_xx : BddAbove ((fun p ↦
      ‖fderiv ℝ (fun x' ↦ fderiv ℝ (fun x'' ↦ linearStateMapE1 A C (x'', p.2)) x') p.1‖) ''
      (Set.univ ×ˢ Set.range ωe1)) :=
    ⟨0, by rintro _ ⟨p, _, rfl⟩; exact (hfxx_zero p).le⟩
  have hbdd_xz : BddAbove ((fun p ↦
      ‖fderiv ℝ (fun x' ↦ fderiv ℝ (fun z' ↦ linearStateMapE1 A C (x', z')) p.2) p.1‖) ''
      (Set.univ ×ˢ Set.range ωe1)) :=
    ⟨0, by rintro _ ⟨p, _, rfl⟩; exact (hfxz_zero p).le⟩
  have hLx_le : partialFxSup (linearStateMapE1 A C) Set.univ (Set.range ωe1) ≤ ‖matrixCLM A‖ := by
    by_cases hM : Nonempty M
    · obtain ⟨m⟩ := hM
      exact csSup_le ⟨_, (0, ωe1 m), ⟨Set.mem_univ _, ⟨m, rfl⟩⟩, rfl⟩
        (by rintro _ ⟨p, _, rfl⟩; exact (hfx_const p).le)
    · rw [not_nonempty_iff] at hM
      have hempty : Set.range (ωe1 : M → EuclideanSpace ℝ (Fin 1)) = ∅ := Set.range_eq_empty _
      rw [partialFxSup_def, hempty, Set.prod_empty, Set.image_empty, Real.sSup_empty]
      exact norm_nonneg _
  have hLx_lt1 : partialFxSup (linearStateMapE1 A C) Set.univ (Set.range ωe1) < 1 :=
    hLx_le.trans_lt hA1
  have hLx_tan_lt1 : partialFxSup (linearStateMapE1 A C) Set.univ (Set.range ωe1) *
      supTangentMapNorm g φ.symm < 1 := by
    have hT0 : 0 ≤ supTangentMapNorm g φ.symm :=
      supTangentMapNorm_nonneg g (φ.symm.contMDiff.of_le hr_φ)
    exact (mul_le_mul_of_nonneg_right hLx_le hT0).trans_lt hAtan
  obtain ⟨W, hW_ne, hW_comp, hW_conv, _, hFW_e1, hesp_e1, f, hfW, _, hf_rec_e1, _, _⟩ :=
    differentiable_generalized_synchronization g hr_φ φ ωe1 isOpen_univ isOpen_univ hF_cd
      (Set.subset_univ _) ⟨0, Set.mem_univ _⟩ Set.Subset.rfl isClosed_univ convex_univ
      (Set.mapsTo_univ _ _) hbdd_x hbdd_z hbdd_xx hbdd_xz hLx_lt1 hLx_tan_lt1
  have hFW : MapsTo (linearStateMap A C) (W ×ˢ Set.range ω) W := by
    rintro ⟨x, z⟩ ⟨hxW, m, rfl⟩
    rw [← linearStateMapE1_real]
    exact hFW_e1 ⟨hxW, m, rfl⟩
  have htrans_sol : ∀ (m : M) (x : ℤ → EuclideanSpace ℝ (Fin N)),
      IsDriveResponseSol (linearStateMap A C) φ ω m x ↔
        IsDriveResponseSol (linearStateMapE1 A C) φ ωe1 m x := by
    intro m x
    simp only [isDriveResponseSol_iff]
    refine forall_congr' fun t ↦ ?_
    change x t = linearStateMap A C (x (t - 1), ω ((φ.toEquiv ^ t) m)) ↔
      x t = linearStateMapE1 A C (x (t - 1), realToE1CLE (ω ((φ.toEquiv ^ t) m)))
    rw [linearStateMapE1_real]
  have hesp_W : HasEchoStateProperty (linearStateMap A C) φ ω W := by
    intro m
    obtain ⟨x, ⟨hxW, hx⟩, hxu⟩ := hesp_e1 m
    exact ⟨x, ⟨hxW, (htrans_sol m x).mpr hx⟩, fun y ⟨hyW, hy⟩ ↦
      hxu y ⟨hyW, (htrans_sol m y).mp hy⟩⟩
  have hf_rec : IsGSRecursion (linearStateMap A C) φ ω f := by
    intro m
    have h := hf_rec_e1 m
    change f m = linearStateMapE1 A C (f (φ.symm m), realToE1CLE (ω m)) at h
    rwa [linearStateMapE1_real] at h
  have hρA : spectralRadius ℂ (A.map Complex.ofRealHom) < 1 := by
    rw [spectralRadius_map_ofReal_eq_gelfandRadius, ENNReal.ofReal_lt_one]
    exact (gelfandRadius_le_norm (matrixCLM A)).trans_lt hA1
  have hω_bdd : BddAbove (Set.range fun m : M ↦ ‖ω m‖) :=
    (isCompact_range ω.contMDiff.continuous.norm).bddAbove
  have hlin_sum : ∀ m : M, Summable (fun j : ℕ ↦
      ω ((φ.toEquiv ^ (-(j : ℤ))) m) • (matrixCLM A ^ j) C) :=
    linearGS_summable_of_spectralRadius_lt_one A C φ ω hρA hω_bdd
  have hlin_rec : IsGSRecursion (linearStateMap A C) φ ω (linearGS A C φ ω) := by
    intro m
    rw [linearGS_recursion A C φ ω m (hlin_sum (φ.symm m))]
    rfl
  obtain ⟨Kω, hKω⟩ := hω_bdd
  have hlin_bdd : BddAbove (Set.range fun m : M ↦ ‖linearGS A C φ ω m‖) := by
    refine ⟨∑' j : ℕ, Kω * ‖C‖ * ‖matrixCLM A ^ j‖, ?_⟩
    rintro _ ⟨m, rfl⟩
    have hsm : Summable (fun j ↦ Kω * ‖C‖ * ‖matrixCLM A ^ j‖) :=
      (summable_norm_matrixCLM_pow A hρA).mul_left (Kω * ‖C‖)
    have hbd : ∀ j : ℕ, ‖ω ((φ.toEquiv ^ (-(j : ℤ))) m) • (matrixCLM A ^ j) C‖ ≤
        Kω * ‖C‖ * ‖matrixCLM A ^ j‖ := fun j ↦ by
      rw [norm_smul]
      have hωj : ‖ω ((φ.toEquiv ^ (-(j : ℤ))) m)‖ ≤ Kω :=
        hKω ⟨(φ.toEquiv ^ (-(j : ℤ))) m, rfl⟩
      calc ‖ω ((φ.toEquiv ^ (-(j : ℤ))) m)‖ * ‖(matrixCLM A ^ j) C‖
          ≤ Kω * (‖matrixCLM A ^ j‖ * ‖C‖) :=
            mul_le_mul hωj ((matrixCLM A ^ j).le_opNorm C) (norm_nonneg _)
              (le_trans (norm_nonneg _) hωj)
        _ = Kω * ‖C‖ * ‖matrixCLM A ^ j‖ := by ring
    have hsm_norm : Summable (fun j : ℕ ↦ ‖ω ((φ.toEquiv ^ (-(j : ℤ))) m) • (matrixCLM A ^ j) C‖) :=
      (Summable.of_norm_bounded hsm hbd).norm
    exact (norm_tsum_le_tsum_norm hsm_norm).trans (hsm_norm.tsum_le_tsum hbd hsm)
  have hesp_bdd : HasBoundedEchoStateProperty (linearStateMap A C) φ ω := by
    intro m
    refine ⟨fun t : ℤ ↦ linearGS A C φ ω ((φ.toEquiv ^ t) m), ⟨?_, hlin_rec.isDriveResponseSol m⟩,
      ?_⟩
    · obtain ⟨B, hB⟩ := hlin_bdd
      exact ⟨B, by rintro _ ⟨t, rfl⟩; exact hB ⟨_, rfl⟩⟩
    · rintro y ⟨⟨By, hBy⟩, hy⟩
      ext1 t
      obtain ⟨Bf, hBf⟩ := hlin_bdd
      have hdiff : ∀ k : ℕ, ∀ s : ℤ,
          ‖y s - linearGS A C φ ω ((φ.toEquiv ^ s) m)‖ ≤
            ‖matrixCLM A‖ ^ k * (By + Bf) := by
        intro k
        induction k with
        | zero =>
          intro s
          rw [pow_zero, one_mul]
          exact (norm_sub_le _ _).trans (add_le_add (hBy ⟨s, rfl⟩) (hBf ⟨_, rfl⟩))
        | succ k ih =>
          intro s
          have hys := hy s
          have hgs := hlin_rec.isDriveResponseSol m s
          dsimp only [linearStateMap_apply] at hys hgs
          rw [hys, hgs, add_sub_add_right_eq_sub, ← map_sub]
          calc ‖matrixCLM A (y (s - 1) - linearGS A C φ ω ((φ.toEquiv ^ (s - 1)) m))‖
              ≤ ‖matrixCLM A‖ * ‖y (s - 1) - linearGS A C φ ω ((φ.toEquiv ^ (s - 1)) m)‖ :=
                (matrixCLM A).le_opNorm _
            _ ≤ ‖matrixCLM A‖ * (‖matrixCLM A‖ ^ k * (By + Bf)) :=
                mul_le_mul_of_nonneg_left (ih (s - 1)) (norm_nonneg _)
            _ = ‖matrixCLM A‖ ^ (k + 1) * (By + Bf) := by ring
      have htend : Tendsto (fun k : ℕ ↦ ‖matrixCLM A‖ ^ k * (By + Bf)) atTop
          (𝓝 (0 * (By + Bf))) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hA1).mul_const (By + Bf)
      rw [zero_mul] at htend
      have hle0 : ‖y t - linearGS A C φ ω ((φ.toEquiv ^ t) m)‖ ≤ 0 :=
        ge_of_tendsto htend (Eventually.of_forall fun k ↦ hdiff k t)
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)
  have hf_eq_lin : (f : M → EuclideanSpace ℝ (Fin N)) = linearGS A C φ ω := by
    have hfbdd : BddAbove (Set.range fun m : M ↦ ‖f m‖) :=
      (hW_comp.image continuous_norm).bddAbove.mono (by
        rintro _ ⟨m, rfl⟩; exact ⟨f m, hfW ⟨m, rfl⟩, rfl⟩)
    exact hf_rec.eq_of_hasBoundedEchoStateProperty hfbdd hlin_rec hlin_bdd hesp_bdd
  have hlin_cm : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 (linearGS A C φ ω) := by
    rw [← hf_eq_lin]
    exact f.contMDiff
  have hlin_range : Set.range (linearGS A C φ ω) ⊆ W := by
    rw [← hf_eq_lin]
    exact hfW
  have hlin_gson :
      IsGeneralizedSynchronizationOn (linearStateMap A C) φ ω W (linearGS A C φ ω) :=
    IsGeneralizedSynchronizationOn.of_hasEchoStateProperty hlin_rec hlin_range hesp_W
  have hlin_gs : IsGeneralizedSynchronization (linearStateMap A C) φ ω (linearGS A C φ ω) :=
    IsGeneralizedSynchronization.of_hasBoundedEchoStateProperty hlin_rec hlin_bdd hesp_bdd
  refine ⟨W, hW_ne, hW_comp, hW_conv, hFW, hesp_W, hesp_bdd, hlin_cm, hlin_range,
    hlin_gson, hlin_gs, hlin_rec, ?_⟩
  intro h hhbdd hhrec
  exact hhrec.eq_of_hasBoundedEchoStateProperty hhbdd hlin_rec hlin_bdd hesp_bdd

/-- **Proposition 2.3(i) (`RC21.tex:236-240`).** On any manifold `M` (not necessarily compact),
if `\rho(A) < 1` and `\omega : M \to \mathbb{R}` is continuous and bounded, then the linear
generalized synchronization series `linearGS A C \phi \omega` converges everywhere, defines a
continuous bounded generalized synchronization satisfying `f(m) = A f(\phi^{-1}(m)) + \omega(m) C`,
and yields the unique bounded drive-response solution for every `m \in M`. -/
theorem linearGS_continuous_of_spectralRadius_lt_one
    (φ : M ≃ₘ^r_φ⟮I, I⟯ M) (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (ω : M → ℝ) (hω_cont : Continuous ω) (hω_bdd : BddAbove (Set.range fun m : M ↦ ‖ω m‖))
    (hA : spectralRadius ℂ (A.map Complex.ofRealHom) < 1) :
    (∀ m : M, Summable (fun j : ℕ ↦
      ω ((φ.toEquiv ^ (-(j : ℤ))) m) • (matrixCLM A ^ j) C)) ∧
    Continuous (linearGS A C φ ω) ∧
    IsGeneralizedSynchronization (linearStateMap A C) φ ω (linearGS A C φ ω) ∧
    BddAbove (Set.range fun m : M ↦ ‖linearGS A C φ ω m‖) ∧
    HasBoundedEchoStateProperty (linearStateMap A C) φ ω := by
  have hsum : ∀ m : M, Summable (fun j : ℕ ↦
      ω ((φ.toEquiv ^ (-(j : ℤ))) m) • (matrixCLM A ^ j) C) :=
    linearGS_summable_of_spectralRadius_lt_one A C φ ω hA hω_bdd
  obtain ⟨Kω, hKω⟩ := hω_bdd
  have hu : Summable (fun j : ℕ ↦ Kω * ‖C‖ * ‖matrixCLM A ^ j‖) :=
    (summable_norm_matrixCLM_pow A hA).mul_left (Kω * ‖C‖)
  have hpow_iter : ∀ j : ℕ, (fun m : M ↦ (φ.toEquiv ^ (-(j : ℤ))) m) = (φ.symm^[j]) := by
    intro j
    ext m
    induction j generalizing m with
    | zero => simp
    | succ k ih =>
      have hk : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) + (-1 : ℤ) := by push_cast; ring
      rw [hk, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, Function.iterate_succ_apply]
      exact ih (φ.symm m)
  have hiter_cont : ∀ j : ℕ, Continuous (φ.symm^[j]) := by
    intro j
    induction j with
    | zero => exact continuous_id
    | succ k ih => simpa only [Function.iterate_succ'] using φ.symm.continuous.comp ih
  have hterm_cont : ∀ j : ℕ,
      Continuous (fun m : M ↦ ω ((φ.toEquiv ^ (-(j : ℤ))) m) • (matrixCLM A ^ j) C) := by
    intro j
    have hpow_cont : Continuous (fun m : M ↦ (φ.toEquiv ^ (-(j : ℤ))) m) := by
      rw [hpow_iter j]
      exact hiter_cont j
    exact (hω_cont.comp hpow_cont).smul continuous_const
  have hterm_bd : ∀ (j : ℕ) (m : M),
      ‖ω ((φ.toEquiv ^ (-(j : ℤ))) m) • (matrixCLM A ^ j) C‖ ≤
        Kω * ‖C‖ * ‖matrixCLM A ^ j‖ := by
    intro j m
    rw [norm_smul]
    have hωj : ‖ω ((φ.toEquiv ^ (-(j : ℤ))) m)‖ ≤ Kω :=
      hKω ⟨(φ.toEquiv ^ (-(j : ℤ))) m, rfl⟩
    calc ‖ω ((φ.toEquiv ^ (-(j : ℤ))) m)‖ * ‖(matrixCLM A ^ j) C‖
        ≤ Kω * (‖matrixCLM A ^ j‖ * ‖C‖) :=
          mul_le_mul hωj ((matrixCLM A ^ j).le_opNorm C) (norm_nonneg _)
            (le_trans (norm_nonneg _) hωj)
      _ = Kω * ‖C‖ * ‖matrixCLM A ^ j‖ := by ring
  have hcont : Continuous (linearGS A C φ ω) :=
    continuous_tsum hterm_cont hu hterm_bd
  have hrec : IsGSRecursion (linearStateMap A C) φ ω (linearGS A C φ ω) := by
    intro m
    rw [linearGS_recursion A C φ ω m (hsum (φ.symm m))]
    rfl
  have hbdd : BddAbove (Set.range fun m : M ↦ ‖linearGS A C φ ω m‖) := by
    refine ⟨∑' j : ℕ, Kω * ‖C‖ * ‖matrixCLM A ^ j‖, ?_⟩
    rintro _ ⟨m, rfl⟩
    have hu_norm : Summable (fun j : ℕ ↦ ‖ω ((φ.toEquiv ^ (-(j : ℤ))) m) • (matrixCLM A ^ j) C‖) :=
      (Summable.of_norm_bounded hu fun j ↦ hterm_bd j m).norm
    exact (norm_tsum_le_tsum_norm hu_norm).trans (hu_norm.tsum_le_tsum (fun j ↦ hterm_bd j m) hu)
  have hesp : HasBoundedEchoStateProperty (linearStateMap A C) φ ω := by
    obtain ⟨ρ, hρ0, hρ1, K_A, _, hK_A⟩ :
        ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ K_A > 0, ∀ j : ℕ, ‖matrixCLM A ^ j‖ ≤ K_A * ρ ^ j := by
      have hgr : gelfandRadius (matrixCLM A) < 1 := by
        rw [spectralRadius_map_ofReal_eq_gelfandRadius] at hA
        exact ENNReal.ofReal_lt_one.mp hA
      let ρ := (gelfandRadius (matrixCLM A) + 1) / 2
      have hρ0 : 0 < ρ := by have := gelfandRadius_nonneg (matrixCLM A); dsimp [ρ]; linarith
      have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
      exact ⟨ρ, hρ0, hρ1, norm_pow_le_mul_pow_of_gelfandRadius_lt (matrixCLM A)
        (by dsimp [ρ]; linarith)⟩
    intro m
    refine ⟨fun t : ℤ ↦ linearGS A C φ ω ((φ.toEquiv ^ t) m), ⟨?_, hrec.isDriveResponseSol m⟩,
      ?_⟩
    · obtain ⟨Bf, hBf⟩ := hbdd
      exact ⟨Bf, by rintro _ ⟨t, rfl⟩; exact hBf ⟨_, rfl⟩⟩
    · rintro y ⟨⟨By, hBy⟩, hy⟩
      obtain ⟨Bf, hBf⟩ := hbdd
      have hstep : ∀ s : ℤ, ∀ k : ℕ,
          y s - linearGS A C φ ω ((φ.toEquiv ^ s) m) =
            (matrixCLM A ^ k) (y (s - k) - linearGS A C φ ω ((φ.toEquiv ^ (s - k)) m)) := by
        intro s k
        induction k generalizing s with
        | zero => simp
        | succ k ih =>
          have hys := hy s
          have hgs_s := hrec.isDriveResponseSol m s
          dsimp only [linearStateMap_apply] at hys hgs_s
          rw [hys, hgs_s, add_sub_add_right_eq_sub, ← map_sub, ih (s - 1), pow_succ']
          have hsub : s - 1 - (k : ℤ) = s - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [hsub]
          rfl
      ext1 t
      have hbound : ∀ k : ℕ, ‖y t - linearGS A C φ ω ((φ.toEquiv ^ t) m)‖ ≤
          (K_A * (By + Bf)) * ρ ^ k := by
        intro k
        rw [hstep t k]
        calc ‖(matrixCLM A ^ k) (y (t - k) - linearGS A C φ ω ((φ.toEquiv ^ (t - k)) m))‖
            ≤ ‖matrixCLM A ^ k‖ * ‖y (t - k) - linearGS A C φ ω ((φ.toEquiv ^ (t - k)) m)‖ :=
              (matrixCLM A ^ k).le_opNorm _
          _ ≤ (K_A * ρ ^ k) * (By + Bf) :=
              mul_le_mul (hK_A k) ((norm_sub_le _ _).trans (add_le_add (hBy ⟨_, rfl⟩)
                (hBf ⟨_, rfl⟩))) (norm_nonneg _) (by positivity)
          _ = (K_A * (By + Bf)) * ρ ^ k := by ring
      have htend : Tendsto (fun k : ℕ ↦ (K_A * (By + Bf)) * ρ ^ k) atTop
          (𝓝 ((K_A * (By + Bf)) * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul (K_A * (By + Bf))
      rw [mul_zero] at htend
      have hle0 : ‖y t - linearGS A C φ ω ((φ.toEquiv ^ t) m)‖ ≤ 0 :=
        ge_of_tendsto htend (Eventually.of_forall hbound)
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)
  have hgs : IsGeneralizedSynchronization (linearStateMap A C) φ ω (linearGS A C φ ω) :=
    IsGeneralizedSynchronization.of_hasBoundedEchoStateProperty hrec hbdd hesp
  exact ⟨hsum, hcont, hgs, hbdd, hesp⟩

end LinearCaseAndSpectralRadius

end Papers.arxiv_2108_05024
