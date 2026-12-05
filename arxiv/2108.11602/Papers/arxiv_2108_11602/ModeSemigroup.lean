module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Del Zotto, "Enhanced Dissipation
   and Transition Threshold for the Poiseuille Flow in a Periodic Strip", arXiv:2108.11602,
   https://arxiv.org/abs/2108.11602, DOI: https://doi.org/10.1137/21m1444011. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11602.ModeGraphBounds
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
public import TauCeti.Analysis.Semigroups.Generator.IteratedDomain
public import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Dissipative.Perturbation
import TauCeti.Analysis.Semigroups.Generator.Similarity
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# One-Dimensional Mode Poiseuille Semigroup, Symmetries, and Orbit Calculus

Mode-by-mode Lumer–Phillips contraction semigroup generation, complex and conjugation symmetries,
energy dissipation identity, horizontal heat decay, and `domainPow 2` orbit differentiability for
the linearized 2D planar Poiseuille mode operator
$\mathcal{L}_{\nu, j} = \nu \Delta_j - i j y^2 + 2 \partial_x \Delta_j^{-1}$ on `ModeL2` under
standard Lean axioms (`arXiv:2108.11602`).

## Main declarations

- Unbounded `LinearPMap` and Lumer–Phillips contraction semigroup (`0 < ν`):
  `modePoiseuilleDomainSubmodule`, `modePoiseuillePMap`, `dense_modePoiseuillePMap_domain`,
  `isDissipative_modePoiseuillePMap`, `isMDissipative_modePoiseuillePMap`,
  `modePoiseuilleSemigroup`, `modePoiseuilleSemigroup_generator`,
  `modePoiseuilleSemigroup_domain`
- Symmetries, energy identity, horizontal heat decay, and `domainPow 2` orbit calculus:
  `isComplexLinear_modePoiseuilleSemigroup`, `modePoiseuilleSemigroup_smul_complex`,
  `modePoiseuilleSemigroup_modeConj`, `hasDerivWithinAt_norm_modePoiseuilleSemigroup_sq`,
  `norm_modePoiseuilleSemigroup_sq_add_integral_eq`, `norm_modePoiseuilleSemigroup_le_exp`,
  `hasDerivWithinAt_modeDerivY_modePoiseuilleSemigroup`,
  `hasDerivWithinAt_modeLaplacian_modePoiseuilleSemigroup`,
  `hasDerivWithinAt_modeMulY_modeDerivY_modePoiseuilleSemigroup`,
  `exists_ne_zero_mem_modePoiseuillePMap_domainPow_two`

## Source correspondence

- Linearized Poiseuille evolution $\omega(t) = e^{\mathcal{L}_\nu t} g$ `\eqref{IVP linearized}`
  (ll. 176–185) and time differentiation along mode orbits in Proposition 2.3 (ll. 268–282):
  `modePoiseuilleSemigroup`, `hasDerivWithinAt_modeDerivY_modePoiseuilleSemigroup`,
  `hasDerivWithinAt_modeLaplacian_modePoiseuilleSemigroup`,
  `hasDerivWithinAt_modeMulY_modeDerivY_modePoiseuilleSemigroup`
- Linearized energy inequality `(368)` and horizontal heat decay `(375)` in Lemma 3.1
  (ll. 366–378): `hasDerivWithinAt_norm_modePoiseuilleSemigroup_sq`,
  `norm_modePoiseuilleSemigroup_sq_add_integral_eq`, `norm_modePoiseuilleSemigroup_le_exp`

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2108_11602

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace

/-! ### 1. Generator `LinearPMap` and Lumer–Phillips Generation (`0 < ν`) -/

private lemma real_smul_eq_complex_smul' (c : ℝ) (w : ModeL2) : c • w = (c : ℂ) • w :=
  Lp.ext_iff.mpr <| by
    filter_upwards [Lp.coeFn_smul c w, Lp.coeFn_smul (c : ℂ) w] with y h1 h2
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.coe_smul]

private lemma mode_real_inner_eq_re (u v : ModeL2) : ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re :=
  L2.real_inner_eq_re_inner u v

/-- Domain submodule of `ModeL2` over $\mathbb{R}$ for the $j$-th Poiseuille mode operator. -/
def modePoiseuilleDomainSubmodule (j : ℤ) : Submodule ℝ ModeL2 where
  carrier := {w : ModeL2 | MemModePoiseuilleDomain j w}
  zero_mem' := memModePoiseuilleDomain_zero j
  add_mem' := memModePoiseuilleDomain_add
  smul_mem' r w hw := real_smul_eq_complex_smul' r w ▸ memModePoiseuilleDomain_smul (r : ℂ) hw

/-- Membership in `modePoiseuilleDomainSubmodule j` is equivalent to
`MemModePoiseuilleDomain j`. -/
@[simp, grind =] theorem mem_modePoiseuilleDomainSubmodule (j : ℤ) {w : ModeL2} :
    w ∈ modePoiseuilleDomainSubmodule j ↔ MemModePoiseuilleDomain j w := (Iff.rfl)

/-- `modePoiseuilleDomainSubmodule j` is closed under complex scalar multiplication. -/
theorem smul_complex_mem_modePoiseuilleDomainSubmodule (j : ℤ) (c : ℂ) {w : ModeL2}
    (hw : w ∈ modePoiseuilleDomainSubmodule j) : c • w ∈ modePoiseuilleDomainSubmodule j :=
  (mem_modePoiseuilleDomainSubmodule j).mpr
    (memModePoiseuilleDomain_smul c ((mem_modePoiseuilleDomainSubmodule j).mp hw))

/-- Unbounded $\mathbb{R}$-linear operator $\mathcal{L}_{\nu, j}$ on `ModeL2`. -/
def modePoiseuillePMap (ν : ℝ) (j : ℤ) : ModeL2 →ₗ.[ℝ] ModeL2 where
  domain := modePoiseuilleDomainSubmodule j
  toFun :=
    { toFun := fun w ↦ modePoiseuilleApply ν j w.1
      map_add' := fun u v ↦ modePoiseuilleApply_add ν u.2 v.2
      map_smul' := fun r w ↦ by
        rw [RingHom.id_apply]
        change modePoiseuilleApply ν j (r • w.1) = r • modePoiseuilleApply ν j w.1
        rw [real_smul_eq_complex_smul' r w.1, real_smul_eq_complex_smul' r]
        exact modePoiseuilleApply_smul ν (r : ℂ) w.2 }

/-- Domain of `modePoiseuillePMap ν j`. -/
@[simp, grind =] theorem modePoiseuillePMap_domain (ν : ℝ) (j : ℤ) :
    (modePoiseuillePMap ν j).domain = modePoiseuilleDomainSubmodule j := (rfl)

/-- Evaluation of `modePoiseuillePMap ν j` on its domain. -/
@[simp, grind =] theorem modePoiseuillePMap_apply (ν : ℝ) (j : ℤ)
    (w : (modePoiseuillePMap ν j).domain) :
    modePoiseuillePMap ν j w = modePoiseuilleApply ν j (w : ModeL2) := (rfl)

private def modePoiseuilleComplexPMap (ν : ℝ) (j : ℤ) : ModeL2 →ₗ.[ℂ] ModeL2 where
  domain :=
    { carrier := {w : ModeL2 | MemModePoiseuilleDomain j w}
      zero_mem' := memModePoiseuilleDomain_zero j
      add_mem' := memModePoiseuilleDomain_add
      smul_mem' := fun c _ hw ↦ memModePoiseuilleDomain_smul c hw }
  toFun :=
    { toFun := fun w ↦ modePoiseuilleApply ν j w.1
      map_add' := fun u v ↦ modePoiseuilleApply_add ν u.2 v.2
      map_smul' := fun c w ↦ by rw [RingHom.id_apply]; exact modePoiseuilleApply_smul ν c w.2 }

private lemma modePoiseuillePMap_eq_restrictScalars (ν : ℝ) (j : ℤ) :
    modePoiseuillePMap ν j = (modePoiseuilleComplexPMap ν j).restrictScalars ℝ :=
  LinearPMap.ext (Submodule.ext fun _ ↦
      (LinearPMap.mem_restrictScalars_domain ℝ (modePoiseuilleComplexPMap ν j)).symm)
    fun _ _ _ ↦ by rw [LinearPMap.restrictScalars_apply]; rfl

/-- The domain of `modePoiseuillePMap ν j` is dense in `ModeL2`. -/
theorem dense_modePoiseuillePMap_domain (ν : ℝ) (j : ℤ) :
    Dense ((modePoiseuillePMap ν j).domain : Set ModeL2) := by
  rw [modePoiseuillePMap_domain]; exact dense_memModePoiseuilleDomain j

/-- `modePoiseuillePMap ν j` is dissipative on `ModeL2` for every $\nu \ge 0$ and
$j \in \mathbb{Z}$. -/
theorem isDissipative_modePoiseuillePMap {ν : ℝ} (hν : 0 ≤ ν) (j : ℤ) :
    TauCeti.Semigroups.IsDissipative (modePoiseuillePMap ν j) := by
  rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos]; intro w
  rw [modePoiseuillePMap_apply, mode_real_inner_eq_re]
  exact re_inner_modePoiseuilleApply_le hν w.2

private def modePoiseuilleCorePMap (ν : ℝ) (j : ℤ) : ModeL2 →ₗ.[ℝ] ModeL2 where
  domain := modePoiseuilleDomainSubmodule j
  toFun :=
    { toFun := fun w ↦ (ν : ℂ) • modeLaplacian j w.1 - (Complex.I * (j : ℂ)) • modeMulY2 w.1
      map_add' := fun u v ↦ by
        by_cases hj : j = 0
        · subst hj; simp [modeDerivY2_add u.2.1 v.2.1, smul_add]
        · simp only [Submodule.coe_add, modeLaplacian_add j u.2.1 v.2.1,
            modeMulY2_add (u.2.2 hj) (v.2.2 hj), smul_add]; abel
      map_smul' := fun r w ↦ by
        rw [RingHom.id_apply]
        change (ν : ℂ) • modeLaplacian j (r • w.1) -
            (Complex.I * (j : ℂ)) • modeMulY2 (r • w.1) =
          r • ((ν : ℂ) • modeLaplacian j w.1 - (Complex.I * (j : ℂ)) • modeMulY2 w.1)
        rw [real_smul_eq_complex_smul' r w.1, real_smul_eq_complex_smul' r]
        by_cases hj : j = 0
        · subst hj
          simp only [modeLaplacian_zero_mode, Int.cast_zero, mul_zero, zero_smul, sub_zero,
            modeDerivY2_smul (r : ℂ) w.2.1, smul_comm (ν : ℂ) (r : ℂ)]
        · simp only [modeLaplacian_smul j (r : ℂ) w.2.1, modeMulY2_smul (r : ℂ) (w.2.2 hj),
            smul_sub, smul_comm (ν : ℂ) (r : ℂ), smul_comm (Complex.I * (j : ℂ)) (r : ℂ)] }

private lemma isDissipative_modePoiseuilleCorePMap {ν : ℝ} (hν : 0 ≤ ν) (j : ℤ) :
    TauCeti.Semigroups.IsDissipative (modePoiseuilleCorePMap ν j) := by
  rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos]; intro w
  change ⟪(ν : ℂ) • modeLaplacian j w.1 - (Complex.I * (j : ℂ)) • modeMulY2 w.1, w.1⟫_ℝ ≤ 0
  have hadv : (⟪(Complex.I * (j : ℂ)) • modeMulY2 w.1, w.1⟫_ℂ).re = 0 := by
    by_cases hj : j = 0
    · subst hj; simp
    · exact re_inner_I_mul_modeMulY2_self j (w.2.2 hj)
  rw [mode_real_inner_eq_re, inner_sub_left, inner_smul_left, inner_modeLaplacian_self j w.2.1]
  simp only [Complex.sub_re, Complex.mul_re, Complex.conj_ofReal, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_re, Complex.neg_im, zero_mul, sub_zero, hadv]
  nlinarith [show 0 ≤ (j : ℝ) ^ 2 * ‖w.1‖ ^ 2 + ‖modeDerivY w.1‖ ^ 2 by positivity]

private lemma memModeY_iff_weakMul {u w : ModeL2} :
    (MemModeY u ∧ modeMulY u = w) ↔
      ∀ φ : SchwartzMap ℝ ℂ,
        ⟪u, (SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ)) φ).toLp 2 volume⟫_ℂ =
          ⟪w, φ.toLp 2 volume⟫_ℂ := by
  have htg : Function.HasTemperateGrowth (fun y : ℝ ↦ (y : ℂ)) := by fun_prop
  refine ⟨fun ⟨hu, huw⟩ φ ↦ huw ▸ ?_, fun hpair ↦ ?_⟩
  · rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [coeFn_modeMulY hu, φ.coeFn_toLp 2 volume,
      (SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ)) φ).coeFn_toLp 2 volume] with y h1 h2 h3
    rw [h1, h2, h3, SchwartzMap.smulLeftCLM_apply_apply htg, RCLike.inner_apply,
      RCLike.inner_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]; ring
  · let h : ℝ → ℂ := fun y ↦ starRingEnd ℂ (w y - (y : ℂ) * u y)
    have hh_loc : LocallyIntegrable h volume :=
      locallyIntegrableOn_univ.mp <|
        Complex.conjCLE.toContinuousLinearMap.locallyIntegrableOn_comp <|
          locallyIntegrableOn_univ.mpr <| ((Lp.memLp w).locallyIntegrable one_le_two).sub
            (((Lp.memLp u).locallyIntegrable one_le_two).continuous_mul Complex.continuous_ofReal)
    have hh_zero : ∀ᵐ y ∂volume, h y = 0 :=
      ae_eq_zero_of_integral_contDiff_smul_eq_zero hh_loc fun χ hχ hχc ↦ by
        let φ : SchwartzMap ℝ ℂ :=
          (hχc.comp_left rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hχ)
        have hp := hpair φ; rw [L2.inner_def, L2.inner_def] at hp
        rw [← show ∫ y : ℝ, (⟪w y, (φ.toLp 2 volume) y⟫_ℂ -
            ⟪u y, ((SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ)) φ).toLp 2 volume) y⟫_ℂ) = 0 by
          rw [integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _), hp, sub_self]]
        refine integral_congr_ae ?_
        filter_upwards [φ.coeFn_toLp 2 volume,
          (SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ)) φ).coeFn_toLp 2 volume] with y h1 h2
        dsimp only [h]
        rw [h1, h2, SchwartzMap.smulLeftCLM_apply_apply htg, Complex.real_smul,
          RCLike.inner_apply, RCLike.inner_apply, smul_eq_mul, map_sub, map_mul,
          Complex.conj_ofReal]
        change (χ y : ℂ) * _ = (χ y : ℂ) * _ - ((y : ℂ) * (χ y : ℂ)) * _; ring
    have hw_eq : (w : ℝ → ℂ) =ᵐ[volume] fun y : ℝ ↦ (y : ℂ) * u y :=
      hh_zero.mono fun y hy ↦ sub_eq_zero.mp ((starRingEnd ℂ).injective (by simpa [h] using hy))
    have hu : MemModeY u := (Lp.memLp w).ae_eq hw_eq
    exact ⟨hu, Lp.ext_iff.mpr ((coeFn_modeMulY hu).trans hw_eq.symm)⟩

private abbrev ModeTripleL2 : Type := PiLp 2 (fun _ : Fin 3 ↦ ModeL2)

private lemma norm_modeTripleL2_sq (x : ModeTripleL2) :
    ‖x‖ ^ 2 = ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 + ‖x.ofLp 2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq x, PiLp.inner_apply, Fin.sum_univ_three,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

private lemma norm_modeTripleL2_coord_le (x : ModeTripleL2) (i : Fin 3) : ‖x.ofLp i‖ ≤ ‖x‖ := by
  have hsq : ‖x.ofLp i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_modeTripleL2_sq]
    fin_cases i
    · change ‖x.ofLp 0‖ ^ 2 ≤ _; linarith [sq_nonneg ‖x.ofLp 1‖, sq_nonneg ‖x.ofLp 2‖]
    · change ‖x.ofLp 1‖ ^ 2 ≤ _; linarith [sq_nonneg ‖x.ofLp 0‖, sq_nonneg ‖x.ofLp 2‖]
    · change ‖x.ofLp 2‖ ^ 2 ≤ _; linarith [sq_nonneg ‖x.ofLp 0‖, sq_nonneg ‖x.ofLp 1‖]
  nlinarith [norm_nonneg (x.ofLp i), norm_nonneg x]

private def modeFormSubmodule : Submodule ℝ ModeTripleL2 where
  carrier := {p : ModeTripleL2 | MemModeH1 (p.ofLp 0) ∧ p.ofLp 1 = modeDerivY (p.ofLp 0) ∧
    MemModeY (p.ofLp 0) ∧ p.ofLp 2 = modeMulY (p.ofLp 0)}
  zero_mem' := ⟨memModeH1_zero, modeDerivY_zero.symm, memModeY_zero, modeMulY_zero.symm⟩
  add_mem' := fun {p q} hp hq ↦
    ⟨memModeH1_add hp.1 hq.1,
      show p.ofLp 1 + q.ofLp 1 = modeDerivY (p.ofLp 0 + q.ofLp 0) by
        rw [hp.2.1, hq.2.1, modeDerivY_add hp.1 hq.1],
      memModeY_add hp.2.2.1 hq.2.2.1,
      show p.ofLp 2 + q.ofLp 2 = modeMulY (p.ofLp 0 + q.ofLp 0) by
        rw [hp.2.2.2, hq.2.2.2, modeMulY_add hp.2.2.1 hq.2.2.1]⟩
  smul_mem' := fun r {p} hp ↦ by
    have h0 : (r • p).ofLp 0 = (r : ℂ) • p.ofLp 0 := real_smul_eq_complex_smul' r (p.ofLp 0)
    have h1 : (r • p).ofLp 1 = (r : ℂ) • p.ofLp 1 := real_smul_eq_complex_smul' r (p.ofLp 1)
    have h2 : (r • p).ofLp 2 = (r : ℂ) • p.ofLp 2 := real_smul_eq_complex_smul' r (p.ofLp 2)
    exact ⟨h0 ▸ memModeH1_smul (r : ℂ) hp.1,
      by rw [h0, h1, hp.2.1, modeDerivY_smul (r : ℂ) hp.1],
      h0 ▸ memModeY_smul (r : ℂ) hp.2.2.1,
      by rw [h0, h2, hp.2.2.2, modeMulY_smul (r : ℂ) hp.2.2.1]⟩

private lemma real_smul_modeFormSubmodule_ofLp (r : ℝ) (p : ↥modeFormSubmodule) (i : Fin 3) :
    (r • p).1.ofLp i = (r : ℂ) • p.1.ofLp i :=
  real_smul_eq_complex_smul' r (p.1.ofLp i)

private def modeFormComplexSmul (c : ℂ) (q : ↥modeFormSubmodule) : ↥modeFormSubmodule :=
  ⟨c • q.1, memModeH1_smul c q.2.1,
    show c • q.1.ofLp 1 = modeDerivY (c • q.1.ofLp 0) by rw [q.2.2.1, modeDerivY_smul c q.2.1],
    memModeY_smul c q.2.2.2.1,
    show c • q.1.ofLp 2 = modeMulY (c • q.1.ofLp 0) by
      rw [q.2.2.2.2, modeMulY_smul c q.2.2.2.1]⟩

private lemma isClosed_modeFormSubmodule : IsClosed (modeFormSubmodule : Set ModeTripleL2) := by
  have hcoord : ∀ i : Fin 3, Continuous (fun p : ModeTripleL2 ↦ p.ofLp i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ModeL2)
  have heq : (modeFormSubmodule : Set ModeTripleL2) =
      ⋂ φ : SchwartzMap ℝ ℂ,
        {p : ModeTripleL2 | ⟪p.ofLp 0, modeDerivY (φ.toLp 2 volume)⟫_ℂ =
            -⟪p.ofLp 1, φ.toLp 2 volume⟫_ℂ} ∩
          {p : ModeTripleL2 |
            ⟪p.ofLp 0, (SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ)) φ).toLp 2 volume⟫_ℂ =
              ⟪p.ofLp 2, φ.toLp 2 volume⟫_ℂ} := by
    ext p; simp only [Set.mem_iInter, Set.mem_inter_iff]
    change (MemModeH1 (p.ofLp 0) ∧ p.ofLp 1 = modeDerivY (p.ofLp 0) ∧
      MemModeY (p.ofLp 0) ∧ p.ofLp 2 = modeMulY (p.ofLp 0)) ↔
      ∀ φ : SchwartzMap ℝ ℂ,
        (⟪p.ofLp 0, modeDerivY (φ.toLp 2 volume)⟫_ℂ = -⟪p.ofLp 1, φ.toLp 2 volume⟫_ℂ) ∧
          (⟪p.ofLp 0, (SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ)) φ).toLp 2 volume⟫_ℂ =
            ⟪p.ofLp 2, φ.toLp 2 volume⟫_ℂ)
    rw [forall_and]
    refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨memModeH1_iff_weakDeriv.mp ⟨h1, h2.symm⟩,
        memModeY_iff_weakMul.mp ⟨h3, h4.symm⟩⟩, fun ⟨hd, hy⟩ ↦ ?_⟩
    obtain ⟨h1, h2⟩ := memModeH1_iff_weakDeriv.mpr hd
    obtain ⟨h3, h4⟩ := memModeY_iff_weakMul.mpr hy
    exact ⟨h1, h2.symm, h3, h4.symm⟩
  rw [heq]; refine isClosed_iInter fun φ ↦ IsClosed.inter ?_ ?_
  · exact isClosed_eq (continuous_inner.comp ((hcoord 0).prodMk continuous_const))
      ((continuous_inner.comp ((hcoord 1).prodMk continuous_const)).neg)
  · exact isClosed_eq (continuous_inner.comp ((hcoord 0).prodMk continuous_const))
      (continuous_inner.comp ((hcoord 2).prodMk continuous_const))

private lemma core_one_sub_surjective_zero_mode {ν : ℝ} (hν : 0 < ν) :
    Function.Surjective fun w : (modePoiseuilleCorePMap ν 0).domain ↦
      (1 : ℝ) • (w : ModeL2) - modePoiseuilleCorePMap ν 0 w := by
  intro f
  have hden : ∀ ξ : ℝ, 0 < 1 + ν * (2 * Real.pi * ξ) ^ 2 := fun _ ↦ by positivity
  let m : ℝ → ℂ := fun ξ ↦ (((1 + ν * (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ)⁻¹)
  have hm_meas : AEStronglyMeasurable m volume :=
    ((Complex.continuous_ofReal.comp
      (continuous_const.add (continuous_const.mul
        ((continuous_const.mul continuous_id).pow 2)))).inv₀
      fun ξ ↦ Complex.ofReal_ne_zero.mpr (hden ξ).ne').aestronglyMeasurable
  have hm_bd : ∀ᵐ ξ ∂volume, ‖m ξ‖ ≤ 1 := .of_forall fun ξ ↦ by
    dsimp only [m]; rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hden ξ).le]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  let u : ModeL2 := modeFourierMultiplier m hm_meas 1 zero_le_one hm_bd f
  have hu_ae := coeFn_modeFourier_modeFourierMultiplier m hm_meas 1 zero_le_one hm_bd f
  have hu2 : MemModeH2 u :=
    ((Lp.memLp (modeFourier f)).const_smul (ν * (2 * Real.pi) ^ 2)⁻¹).mono
      ((Complex.continuous_ofReal.pow 2).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)) <| by
        filter_upwards [hu_ae] with ξ hξ; dsimp only [m] at hξ
        rw [hξ, ← mul_assoc, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          sq_abs, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hden ξ).le, Pi.smul_apply,
          norm_smul, Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [← div_eq_mul_inv, div_le_iff₀ (hden ξ)]
        have hmul : (ν * (2 * Real.pi) ^ 2)⁻¹ * (ν * (2 * Real.pi * ξ) ^ 2) = ξ ^ 2 := by
          have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
          field_simp [hν.ne', h2pi]
        rw [mul_add, hmul]; linarith [(by positivity : (0 : ℝ) ≤ (ν * (2 * Real.pi) ^ 2)⁻¹)]
  refine ⟨⟨u, hu2, fun h0 ↦ absurd rfl h0⟩, ?_⟩
  change (1 : ℝ) • u -
      ((ν : ℂ) • modeLaplacian 0 u - (Complex.I * ((0 : ℤ) : ℂ)) • modeMulY2 u) = f
  simp only [one_smul, modeLaplacian_zero_mode, Int.cast_zero, mul_zero, zero_smul, sub_zero]
  apply modeFourier.injective; apply Lp.ext_iff.mpr; rw [map_sub, map_smul]
  filter_upwards [Lp.coeFn_sub (modeFourier u) ((ν : ℂ) • modeFourier (modeDerivY2 u)),
    Lp.coeFn_smul (ν : ℂ) (modeFourier (modeDerivY2 u)), hu_ae,
    coeFn_modeFourier_modeDerivY2 hu2] with ξ h1 h2 h3 h4
  dsimp only [m] at h3
  rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h4, h3]
  have hne : ((1 + ν * (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hden ξ).ne'
  calc _ = ((1 + ν * (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) *
            (((1 + ν * (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ)⁻¹ * modeFourier f ξ) := by
        push_cast; ring
    _ = modeFourier f ξ := by rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-! #### Factored twisted Lax–Milgram form on `modeFormSubmodule` -/

private def modeTwistSign (j : ℤ) : ℝ := if 0 < j then 1 else -1

private lemma modeTwistSign_mul {j : ℤ} (hj : j ≠ 0) :
    (j : ℝ) * modeTwistSign j = |(j : ℝ)| := by
  dsimp only [modeTwistSign]; split_ifs with hpos
  · rw [mul_one, abs_of_pos (Int.cast_pos.mpr hpos)]
  · rw [mul_neg_one, abs_of_neg (Int.cast_lt_zero.mpr (lt_of_le_of_ne (not_lt.mp hpos) hj))]

private lemma abs_modeTwistSign (j : ℤ) : |modeTwistSign j| = 1 := by
  dsimp only [modeTwistSign]; split_ifs <;> norm_num

private def modeTwistFactor (j : ℤ) : ℂ := 1 - Complex.I * (modeTwistSign j : ℂ)

private lemma modeTwistFactor_ne_zero (j : ℤ) : modeTwistFactor j ≠ 0 := fun h0 ↦ by
  have := congrArg Complex.re h0; simp [modeTwistFactor] at this

private lemma norm_modeTwistFactor_le (j : ℤ) : ‖modeTwistFactor j‖ ≤ 2 := by
  calc ‖modeTwistFactor j‖
      ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (modeTwistSign j : ℂ)‖ := norm_sub_le _ _
    _ = 1 + |modeTwistSign j| := by
        rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    _ = 2 := by rw [abs_modeTwistSign]; norm_num

private def modeSesqVal (ν : ℝ) (j : ℤ) (p q : ↥modeFormSubmodule) : ℂ :=
  (((1 + ν * (j : ℝ) ^ 2 : ℝ)) : ℂ) * ⟪p.1.ofLp 0, q.1.ofLp 0⟫_ℂ +
    (ν : ℂ) * ⟪p.1.ofLp 1, q.1.ofLp 1⟫_ℂ +
    (Complex.I * (j : ℂ)) * ⟪p.1.ofLp 2, q.1.ofLp 2⟫_ℂ

private lemma modeSesqVal_add_left (ν : ℝ) (j : ℤ) (p1 p2 q : ↥modeFormSubmodule) :
    modeSesqVal ν j (p1 + p2) q = modeSesqVal ν j p1 q + modeSesqVal ν j p2 q := by
  dsimp only [modeSesqVal]
  simp only [Submodule.coe_add, WithLp.ofLp_add, Pi.add_apply, inner_add_left]; ring

private lemma modeSesqVal_smul_left (ν : ℝ) (j : ℤ) (r : ℝ) (p q : ↥modeFormSubmodule) :
    modeSesqVal ν j (r • p) q = (r : ℂ) * modeSesqVal ν j p q := by
  dsimp only [modeSesqVal]
  rw [real_smul_modeFormSubmodule_ofLp r p 0, real_smul_modeFormSubmodule_ofLp r p 1,
    real_smul_modeFormSubmodule_ofLp r p 2, inner_smul_left, inner_smul_left, inner_smul_left,
    Complex.conj_ofReal]; ring

private lemma modeSesqVal_add_right (ν : ℝ) (j : ℤ) (p q1 q2 : ↥modeFormSubmodule) :
    modeSesqVal ν j p (q1 + q2) = modeSesqVal ν j p q1 + modeSesqVal ν j p q2 := by
  dsimp only [modeSesqVal]
  simp only [Submodule.coe_add, WithLp.ofLp_add, Pi.add_apply, inner_add_right]; ring

private lemma modeSesqVal_smul_right_real (ν : ℝ) (j : ℤ) (r : ℝ) (p q : ↥modeFormSubmodule) :
    modeSesqVal ν j p (r • q) = (r : ℂ) * modeSesqVal ν j p q := by
  dsimp only [modeSesqVal]
  rw [real_smul_modeFormSubmodule_ofLp r q 0, real_smul_modeFormSubmodule_ofLp r q 1,
    real_smul_modeFormSubmodule_ofLp r q 2, inner_smul_right, inner_smul_right, inner_smul_right]
  ring

private lemma modeSesqVal_complexSmul_right (ν : ℝ) (j : ℤ) (c : ℂ) (p q : ↥modeFormSubmodule) :
    modeSesqVal ν j p (modeFormComplexSmul c q) = c * modeSesqVal ν j p q := by
  dsimp only [modeSesqVal, modeFormComplexSmul]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, inner_smul_right]; ring

private lemma norm_modeSesqVal_le {ν : ℝ} (hν : 0 < ν) (j : ℤ) (p q : ↥modeFormSubmodule) :
    ‖modeSesqVal ν j p q‖ ≤ ((1 + ν * (j : ℝ) ^ 2) + ν + |(j : ℝ)|) * (‖p‖ * ‖q‖) := by
  have hcoord_prod : ∀ i : Fin 3, ‖p.1.ofLp i‖ * ‖q.1.ofLp i‖ ≤ ‖p‖ * ‖q‖ := fun i ↦
    mul_le_mul (norm_modeTripleL2_coord_le p.1 i) (norm_modeTripleL2_coord_le q.1 i)
      (norm_nonneg _) (norm_nonneg p)
  dsimp only [modeSesqVal]
  calc ‖(((1 + ν * (j : ℝ) ^ 2 : ℝ)) : ℂ) * ⟪p.1.ofLp 0, q.1.ofLp 0⟫_ℂ +
          (ν : ℂ) * ⟪p.1.ofLp 1, q.1.ofLp 1⟫_ℂ +
          (Complex.I * (j : ℂ)) * ⟪p.1.ofLp 2, q.1.ofLp 2⟫_ℂ‖
      ≤ ‖(((1 + ν * (j : ℝ) ^ 2 : ℝ)) : ℂ) * ⟪p.1.ofLp 0, q.1.ofLp 0⟫_ℂ‖ +
          ‖(ν : ℂ) * ⟪p.1.ofLp 1, q.1.ofLp 1⟫_ℂ‖ +
          ‖(Complex.I * (j : ℂ)) * ⟪p.1.ofLp 2, q.1.ofLp 2⟫_ℂ‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (1 + ν * (j : ℝ) ^ 2) * (‖p.1.ofLp 0‖ * ‖q.1.ofLp 0‖) +
          ν * (‖p.1.ofLp 1‖ * ‖q.1.ofLp 1‖) +
          |(j : ℝ)| * (‖p.1.ofLp 2‖ * ‖q.1.ofLp 2‖) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hν.le,
          norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
        exact add_le_add
          (add_le_add
            (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity))
            (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hν.le))
          (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (abs_nonneg _))
    _ ≤ (1 + ν * (j : ℝ) ^ 2) * (‖p‖ * ‖q‖) +
          ν * (‖p‖ * ‖q‖) + |(j : ℝ)| * (‖p‖ * ‖q‖) :=
        add_le_add
          (add_le_add
            (mul_le_mul_of_nonneg_left (hcoord_prod 0) (by positivity))
            (mul_le_mul_of_nonneg_left (hcoord_prod 1) hν.le))
          (mul_le_mul_of_nonneg_left (hcoord_prod 2) (abs_nonneg _))
    _ = ((1 + ν * (j : ℝ) ^ 2) + ν + |(j : ℝ)|) * (‖p‖ * ‖q‖) := by ring

private def modeTwistedBilinLin (ν : ℝ) (j : ℤ) :
    ↥modeFormSubmodule →ₗ[ℝ] ↥modeFormSubmodule →ₗ[ℝ] ℝ where
  toFun p :=
    { toFun := fun q ↦ (modeTwistFactor j * modeSesqVal ν j p q).re
      map_add' := fun q1 q2 ↦ by rw [modeSesqVal_add_right, mul_add, Complex.add_re]
      map_smul' := fun r q ↦ by
        rw [RingHom.id_apply, modeSesqVal_smul_right_real, ← mul_assoc,
          mul_comm (modeTwistFactor j) (r : ℂ), mul_assoc, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul] }
  map_add' p1 p2 := LinearMap.ext fun q ↦ by
    change (modeTwistFactor j * modeSesqVal ν j (p1 + p2) q).re =
      (modeTwistFactor j * modeSesqVal ν j p1 q).re +
        (modeTwistFactor j * modeSesqVal ν j p2 q).re
    rw [modeSesqVal_add_left, mul_add, Complex.add_re]
  map_smul' r p := LinearMap.ext fun q ↦ by
    change (modeTwistFactor j * modeSesqVal ν j (r • p) q).re =
      r * (modeTwistFactor j * modeSesqVal ν j p q).re
    rw [modeSesqVal_smul_left, ← mul_assoc, mul_comm (modeTwistFactor j) (r : ℂ), mul_assoc,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private def modeTwistedBilinForm (ν : ℝ) (hν : 0 < ν) (j : ℤ) :
    ↥modeFormSubmodule →L[ℝ] ↥modeFormSubmodule →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (modeTwistedBilinLin ν j)
    (2 * ((1 + ν * (j : ℝ) ^ 2) + ν + |(j : ℝ)|)) fun p q ↦ by
      change |(modeTwistFactor j * modeSesqVal ν j p q).re| ≤
        2 * ((1 + ν * (j : ℝ) ^ 2) + ν + |(j : ℝ)|) * ‖p‖ * ‖q‖
      calc |(modeTwistFactor j * modeSesqVal ν j p q).re|
          ≤ ‖modeTwistFactor j * modeSesqVal ν j p q‖ := Complex.abs_re_le_norm _
        _ = ‖modeTwistFactor j‖ * ‖modeSesqVal ν j p q‖ := norm_mul _ _
        _ ≤ 2 * (((1 + ν * (j : ℝ) ^ 2) + ν + |(j : ℝ)|) * (‖p‖ * ‖q‖)) :=
            mul_le_mul (norm_modeTwistFactor_le j) (norm_modeSesqVal_le hν j p q)
              (norm_nonneg _) zero_le_two
        _ = 2 * ((1 + ν * (j : ℝ) ^ 2) + ν + |(j : ℝ)|) * ‖p‖ * ‖q‖ := by ring

private lemma modeTwistedBilinForm_apply (ν : ℝ) (hν : 0 < ν) (j : ℤ)
    (p q : ↥modeFormSubmodule) :
    modeTwistedBilinForm ν hν j p q = (modeTwistFactor j * modeSesqVal ν j p q).re := rfl

private lemma isCoercive_modeTwistedBilinForm {ν : ℝ} (hν : 0 < ν) {j : ℤ} (hj : j ≠ 0) :
    IsCoercive (modeTwistedBilinForm ν hν j) := by
  have hj_abs : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  refine ⟨min 1 ν, lt_min zero_lt_one hν, fun p ↦ ?_⟩
  rw [modeTwistedBilinForm_apply]
  have hdiag : (modeTwistFactor j * modeSesqVal ν j p p).re =
      (1 + ν * (j : ℝ) ^ 2) * ‖p.1.ofLp 0‖ ^ 2 +
        ν * ‖p.1.ofLp 1‖ ^ 2 + |(j : ℝ)| * ‖p.1.ofLp 2‖ ^ 2 := by
    dsimp only [modeSesqVal, modeTwistFactor]
    simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
      Complex.intCast_im]
    linear_combination (‖p.1.ofLp 2‖ ^ 2) * modeTwistSign_mul hj
  have hnsq : ‖p‖ * ‖p‖ = ‖p.1.ofLp 0‖ ^ 2 + ‖p.1.ofLp 1‖ ^ 2 + ‖p.1.ofLp 2‖ ^ 2 := by
    rw [← sq]; exact norm_modeTripleL2_sq p.1
  rw [hdiag, mul_assoc, hnsq]
  have hm1 : min 1 ν ≤ 1 := min_le_left _ _
  have hm2 : min 1 ν ≤ ν := min_le_right _ _
  have hc0 := mul_le_mul_of_nonneg_right
    (hm1.trans (le_add_of_nonneg_right (show 0 ≤ ν * (j : ℝ) ^ 2 by positivity)))
    (sq_nonneg ‖p.1.ofLp 0‖)
  have hc1 := mul_le_mul_of_nonneg_right hm2 (sq_nonneg ‖p.1.ofLp 1‖)
  have hc2 := mul_le_mul_of_nonneg_right (hm1.trans hj_abs) (sq_nonneg ‖p.1.ofLp 2‖)
  linarith

private def modeTwistedRhs (j : ℤ) (f : ModeL2) : StrongDual ℝ ↥modeFormSubmodule :=
  LinearMap.mkContinuous
    { toFun := fun q ↦ (modeTwistFactor j * ⟪f, q.1.ofLp 0⟫_ℂ).re
      map_add' := fun q1 q2 ↦ by
        simp only [Submodule.coe_add, WithLp.ofLp_add, Pi.add_apply, inner_add_right, mul_add,
          Complex.add_re]
      map_smul' := fun r q ↦ by
        rw [RingHom.id_apply, real_smul_modeFormSubmodule_ofLp r q 0, inner_smul_right,
          ← mul_assoc, mul_comm (modeTwistFactor j) (r : ℂ), mul_assoc, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul] }
    (2 * ‖f‖) fun q ↦ by
      change ‖(modeTwistFactor j * ⟪f, q.1.ofLp 0⟫_ℂ).re‖ ≤ 2 * ‖f‖ * ‖q‖
      rw [Real.norm_eq_abs]
      calc |(modeTwistFactor j * ⟪f, q.1.ofLp 0⟫_ℂ).re|
          ≤ ‖modeTwistFactor j * ⟪f, q.1.ofLp 0⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ = ‖modeTwistFactor j‖ * ‖⟪f, q.1.ofLp 0⟫_ℂ‖ := norm_mul _ _
        _ ≤ 2 * (‖f‖ * ‖q.1.ofLp 0‖) :=
            mul_le_mul (norm_modeTwistFactor_le j) (norm_inner_le_norm _ _)
              (norm_nonneg _) zero_le_two
        _ ≤ 2 * (‖f‖ * ‖q‖) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_modeTripleL2_coord_le q.1 0) (norm_nonneg f))
            zero_le_two
        _ = 2 * ‖f‖ * ‖q‖ := by ring

private lemma modeTwistedRhs_apply (j : ℤ) (f : ModeL2) (q : ↥modeFormSubmodule) :
    modeTwistedRhs j f q = (modeTwistFactor j * ⟪f, q.1.ofLp 0⟫_ℂ).re := rfl

private lemma modeSesqVal_eq_inner_of_re_eq {ν : ℝ} {j : ℤ} {p : ↥modeFormSubmodule}
    {f : ModeL2}
    (hp : ∀ q : ↥modeFormSubmodule,
      (modeTwistFactor j * modeSesqVal ν j p q).re =
        (modeTwistFactor j * ⟪f, q.1.ofLp 0⟫_ℂ).re)
    (q : ↥modeFormSubmodule) :
    modeSesqVal ν j p q = ⟪f, q.1.ofLp 0⟫_ℂ := by
  let Ψ : ↥modeFormSubmodule → ℂ := fun q' ↦ modeSesqVal ν j p q' - ⟪f, q'.1.ofLp 0⟫_ℂ
  have hτ_ne := modeTwistFactor_ne_zero j
  have hΨ_smul : ∀ (c : ℂ) q', Ψ (modeFormComplexSmul c q') = c * Ψ q' := fun c q' ↦ by
    have h0 : (modeFormComplexSmul c q').1.ofLp 0 = c • q'.1.ofLp 0 := rfl
    dsimp only [Ψ]; rw [modeSesqVal_complexSmul_right, h0, inner_smul_right]; ring
  have hΨ_re0 : ∀ q', (modeTwistFactor j * Ψ q').re = 0 := fun q' ↦ by
    dsimp only [Ψ]; rw [mul_sub, Complex.sub_re, hp q', sub_self]
  have hre : (Ψ q).re = 0 := by
    have h := hΨ_re0 (modeFormComplexSmul (modeTwistFactor j)⁻¹ q)
    rw [hΨ_smul, ← mul_assoc, mul_inv_cancel₀ hτ_ne, one_mul] at h; exact h
  have him : (Ψ q).im = 0 := by
    have h := hΨ_re0 (modeFormComplexSmul (-Complex.I * (modeTwistFactor j)⁻¹) q)
    rw [hΨ_smul, show modeTwistFactor j * ((-Complex.I * (modeTwistFactor j)⁻¹) * Ψ q) =
        -Complex.I * Ψ q by
      calc _ = (modeTwistFactor j * (modeTwistFactor j)⁻¹) * (-Complex.I * Ψ q) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hτ_ne, one_mul],
      Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at h
    linarith
  exact sub_eq_zero.mp (Complex.ext hre him)

private lemma exists_weak_solution_ne_zero {ν : ℝ} (hν : 0 < ν) {j : ℤ} (hj : j ≠ 0)
    (f : ModeL2) :
    ∃ u : ModeL2, MemModeH1 u ∧ MemModeY u ∧
      ∀ v : ModeL2, MemModeH1 v → MemModeY v →
        (((1 + ν * (j : ℝ) ^ 2 : ℝ)) : ℂ) * ⟪u, v⟫_ℂ +
          (ν : ℂ) * ⟪modeDerivY u, modeDerivY v⟫_ℂ +
          (Complex.I * (j : ℂ)) * ⟪modeMulY u, modeMulY v⟫_ℂ = ⟪f, v⟫_ℂ := by
  have hV_complete : CompleteSpace ↥modeFormSubmodule :=
    completeSpace_coe_iff_isComplete.mpr isClosed_modeFormSubmodule.isComplete
  obtain ⟨p, hp_eq⟩ := @IsCoercive.exists_forall_eq _ _ _ hV_complete _
    (isCoercive_modeTwistedBilinForm hν hj) (modeTwistedRhs j f)
  have hp_re : ∀ q : ↥modeFormSubmodule,
      (modeTwistFactor j * modeSesqVal ν j p q).re =
        (modeTwistFactor j * ⟪f, q.1.ofLp 0⟫_ℂ).re := fun q ↦ by
    simpa only [modeTwistedBilinForm_apply, modeTwistedRhs_apply] using hp_eq q
  obtain ⟨hu1, hp1, huY, hp2⟩ := p.2
  refine ⟨p.1.ofLp 0, hu1, huY, fun v hv1 hvY ↦ ?_⟩
  let fv : Fin 3 → ModeL2 := fun i ↦ match i with
    | ⟨0, _⟩ => v
    | ⟨1, _⟩ => modeDerivY v
    | ⟨2, _⟩ => modeMulY v
  let qv : ↥modeFormSubmodule := ⟨WithLp.toLp 2 fv, hv1, rfl, hvY, rfl⟩
  have h := modeSesqVal_eq_inner_of_re_eq hp_re qv
  dsimp only [modeSesqVal, qv, fv] at h; rw [hp1, hp2] at h; exact h

private lemma core_one_sub_surjective_ne_zero {ν : ℝ} (hν : 0 < ν) {j : ℤ} (hj : j ≠ 0) :
    Function.Surjective fun w : (modePoiseuilleCorePMap ν j).domain ↦
      (1 : ℝ) • (w : ModeL2) - modePoiseuilleCorePMap ν j w := by
  intro f; obtain ⟨u, hu1, huY, hweak⟩ := exists_weak_solution_ne_zero hν (neg_ne_zero.mpr hj) f
  have huY2 : MemModeY2 u :=
    (memModeY2_and_norm_sq_le_of_weak_eq (neg_ne_zero.mpr hj) hν.le hu1 huY hweak).1
  set rhs : ModeL2 :=
    (ν : ℂ)⁻¹ • ((((1 + ν * (j : ℝ) ^ 2 : ℝ)) : ℂ) • u +
      (Complex.I * (j : ℂ)) • modeMulY2 u - f)
  have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  have hinv : (ν : ℂ) * (ν : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hνc
  have hdu_weak : MemModeH1 (modeDerivY u) ∧ modeDerivY (modeDerivY u) = rhs := by
    rw [memModeH1_iff_weakDeriv]; intro φ
    have hφ1 := memModeH1_of_memModeH2 (memModeH2_schwartz φ)
    have hφY := memModeY_of_memModeY2 (memModeY2_schwartz φ)
    have hmul_eq : ⟪modeMulY u, modeMulY (φ.toLp 2 volume)⟫_ℂ =
        ⟪modeMulY2 u, φ.toLp 2 volume⟫_ℂ := by
      rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [coeFn_modeMulY huY, coeFn_modeMulY hφY,
        coeFn_modeMulY2 huY2] with y h1 h2 h3
      rw [h1, h2, h3, RCLike.inner_apply, RCLike.inner_apply, map_mul, map_mul, map_pow,
        Complex.conj_ofReal]; ring
    have hwφ := hweak (φ.toLp 2 volume) hφ1 hφY
    rw [hmul_eq, Int.cast_neg, neg_sq, Int.cast_neg] at hwφ
    dsimp only [rhs]
    rw [inner_smul_left, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
      map_inv₀, Complex.conj_ofReal, Complex.conj_ofReal, map_mul, Complex.conj_I, map_intCast]
    apply mul_left_cancel₀ hνc
    rw [mul_neg, ← mul_assoc, hinv, one_mul]
    linear_combination hwφ
  have hu2 : MemModeH2 u := memModeH2_iff_memModeH1_modeDerivY.mpr ⟨hu1, hdu_weak.1⟩
  refine ⟨⟨u, hu2, fun _ ↦ huY2⟩, ?_⟩
  change (1 : ℝ) • u - ((ν : ℂ) • modeLaplacian j u - (Complex.I * (j : ℂ)) • modeMulY2 u) = f
  rw [one_smul, modeLaplacian_def, modeDerivY2_eq_modeDerivY_modeDerivY hu2, hdu_weak.2]
  dsimp only [rhs]
  rw [smul_add, smul_smul, smul_smul (ν : ℂ) (ν : ℂ)⁻¹, hinv, one_smul,
    show (((1 + ν * (j : ℝ) ^ 2 : ℝ)) : ℂ) = 1 + (ν : ℂ) * (j : ℂ) ^ 2 by push_cast; ring]
  module

private lemma isMDissipative_modePoiseuilleCorePMap {ν : ℝ} (hν : 0 < ν) (j : ℤ) :
    TauCeti.Semigroups.IsMDissipative (modePoiseuilleCorePMap ν j) := by
  refine (isDissipative_modePoiseuilleCorePMap hν.le j).isMDissipative zero_lt_one ?_
  by_cases hj : j = 0
  · subst hj; exact core_one_sub_surjective_zero_mode hν
  · exact core_one_sub_surjective_ne_zero hν hj

private lemma linearPMap_congr_apply {A B : ModeL2 →ₗ.[ℝ] ModeL2} (hAB : A = B) {x : ModeL2}
    (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) : A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by subst hAB; rfl

/-- `modePoiseuillePMap ν j` is m-dissipative on `ModeL2` for every $\nu > 0$ and
$j \in \mathbb{Z}$. -/
theorem isMDissipative_modePoiseuillePMap {ν : ℝ} (hν : 0 < ν) (j : ℤ) :
    TauCeti.Semigroups.IsMDissipative (modePoiseuillePMap ν j) := by
  let B : ModeL2 →L[ℝ] ModeL2 := ((2 : ℂ) • modeStreamDx j).restrictScalars ℝ
  have hvadd : (B : ModeL2 →ₗ[ℝ] ModeL2) +ᵥ modePoiseuilleCorePMap ν j =
      modePoiseuillePMap ν j := by
    refine LinearPMap.ext rfl fun w _ _ ↦ ?_
    rw [LinearPMap.vadd_apply]
    change (2 : ℂ) • modeStreamDx j w +
      ((ν : ℂ) • modeLaplacian j w - (Complex.I * (j : ℂ)) • modeMulY2 w) =
      modePoiseuilleApply ν j w
    rw [modePoiseuilleApply_def]; abel
  have hA0 := isMDissipative_modePoiseuilleCorePMap hν j
  set μ : ℝ := 2 * ‖B‖ + 1
  have hμ : 0 < μ := by positivity
  have hsmall : ‖B‖ * μ⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ hμ, one_mul]; dsimp only [μ]; linarith [norm_nonneg B]
  refine (isDissipative_modePoiseuillePMap hν.le j).isMDissipative hμ fun y ↦ ?_
  obtain ⟨z, hz⟩ := (LinearPMap.smul_sub_bijective
    (B.mem_resolventSet_vadd (hA0.mem_resolventSet hμ)
      (hA0.norm_resolvent_le hμ) hsmall)).surjective y
  refine ⟨⟨z.1, z.2⟩, ?_⟩
  simpa only [linearPMap_congr_apply hvadd z.2 z.2] using hz

/-- The Lumer–Phillips $C_0$-contraction semigroup $e^{\mathcal{L}_{\nu, j} t}$ on `ModeL2`
for $\nu > 0$ and $j \in \mathbb{Z}$. -/
def modePoiseuilleSemigroup (ν : ℝ) (hν : 0 < ν) (j : ℤ) :
    TauCeti.Semigroups.ContractionSemigroup ModeL2 :=
  (isMDissipative_modePoiseuillePMap hν j).yosidaLimitSemigroup
    (dense_modePoiseuillePMap_domain ν j)

lemma modePoiseuilleSemigroup_def (ν : ℝ) (hν : 0 < ν) (j : ℤ) :
    modePoiseuilleSemigroup ν hν j =
      (isMDissipative_modePoiseuillePMap hν j).yosidaLimitSemigroup
        (dense_modePoiseuillePMap_domain ν j) := (rfl)

/-- The generator of `modePoiseuilleSemigroup ν hν j` is `modePoiseuillePMap ν j`. -/
@[simp, grind =] theorem modePoiseuilleSemigroup_generator (ν : ℝ) (hν : 0 < ν) (j : ℤ) :
    (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.generator =
      modePoiseuillePMap ν j :=
  (isMDissipative_modePoiseuillePMap hν j).yosidaLimitSemigroup_generator
    (dense_modePoiseuillePMap_domain ν j)

/-- The generator domain of `modePoiseuilleSemigroup ν hν j` is
`modePoiseuilleDomainSubmodule j`. -/
@[simp, grind =] theorem modePoiseuilleSemigroup_domain (ν : ℝ) (hν : 0 < ν) (j : ℤ) :
    (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.domain =
      modePoiseuilleDomainSubmodule j := by
  rw [← (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.generator_domain,
    modePoiseuilleSemigroup_generator, modePoiseuillePMap_domain]

/-! ### 2. Symmetries, Energy Identity, Horizontal Heat Decay, and `domainPow 2` Orbit Calculus -/

/-- `modePoiseuilleSemigroup ν hν j` is complex-linear on `ModeL2`. -/
theorem isComplexLinear_modePoiseuilleSemigroup (ν : ℝ) (hν : 0 < ν) (j : ℤ) :
    (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.IsComplexLinear :=
  TauCeti.Semigroups.StronglyContinuousSemigroup.isComplexLinear_of_generator_eq_restrictScalars _
    ((modePoiseuilleSemigroup_generator ν hν j).trans (modePoiseuillePMap_eq_restrictScalars ν j))

/-- Complex scalar homogeneity of `modePoiseuilleSemigroup` for $t \in \mathbb{R}_{\ge 0}$. -/
theorem modePoiseuilleSemigroup_apply_smul_complex (ν : ℝ) (hν : 0 < ν) (j : ℤ)
    (t : ℝ≥0) (c : ℂ) (w : ModeL2) :
    modePoiseuilleSemigroup ν hν j t (c • w) = c • modePoiseuilleSemigroup ν hν j t w :=
  (isComplexLinear_modePoiseuilleSemigroup ν hν j).map_smul t c w

/-- Complex scalar homogeneity of `realOperator t` for `modePoiseuilleSemigroup`. -/
theorem modePoiseuilleSemigroup_smul_complex (ν : ℝ) (hν : 0 < ν) (j : ℤ)
    (t : ℝ) (c : ℂ) (w : ModeL2) :
    (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t (c • w) =
      c • (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w :=
  (isComplexLinear_modePoiseuilleSemigroup ν hν j).realOperator_map_smul t c w

private def modeConjCLE : ModeL2 ≃L[ℝ] ModeL2 :=
  ContinuousLinearEquiv.equivOfInverse modeConj modeConj modeConj_modeConj modeConj_modeConj

private lemma modeConjCLE_apply (w : ModeL2) : modeConjCLE w = modeConj w := rfl

private lemma modeConjCLE_symm_apply (w : ModeL2) : modeConjCLE.symm w = modeConj w :=
  modeConjCLE.injective
    (by rw [modeConjCLE.apply_symm_apply, modeConjCLE_apply, modeConj_modeConj])

private lemma similar_modeConj_eq (ν : ℝ) (hν : 0 < ν) (j : ℤ) :
    (modePoiseuilleSemigroup ν hν (-j)).toStronglyContinuousSemigroup.similar modeConjCLE =
      (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup := by
  apply TauCeti.Semigroups.StronglyContinuousSemigroup.eq_of_generator_eq
  set T := (modePoiseuilleSemigroup ν hν (-j)).toStronglyContinuousSemigroup.similar modeConjCLE
  have hdom : T.generator.domain = (modePoiseuillePMap ν j).domain := by
    rw [T.generator_domain, modePoiseuillePMap_domain]; ext w
    rw [(modePoiseuilleSemigroup ν hν (-j)).toStronglyContinuousSemigroup.mem_similar_domain_iff
        modeConjCLE w, modeConjCLE_symm_apply, modePoiseuilleSemigroup_domain,
      mem_modePoiseuilleDomainSubmodule, mem_modePoiseuilleDomainSubmodule]
    exact ⟨fun h ↦ by simpa using memModePoiseuilleDomain_modeConj h,
      fun h ↦ memModePoiseuilleDomain_modeConj h⟩
  rw [modePoiseuilleSemigroup_generator]
  refine LinearPMap.ext hdom fun w hwT hwj ↦ ?_
  have hwT' : w ∈ T.domain := by rwa [← T.generator_domain]
  have hgen :=
    (modePoiseuilleSemigroup ν hν (-j)).toStronglyContinuousSemigroup.similar_generator_apply
      modeConjCLE hwT'
  have hleft : T.generator ⟨w, hwT⟩ = T.generator ⟨w, by rw [T.generator_domain]; exact hwT'⟩ :=
    rfl
  have hcw : MemModePoiseuilleDomain (-j) (modeConj w) := memModePoiseuilleDomain_modeConj hwj
  have hcw_symm : modeConjCLE.symm w ∈ (modePoiseuillePMap ν (-j)).domain := by
    rw [modeConjCLE_symm_apply]; exact hcw
  have hsub : (⟨modeConjCLE.symm w, hcw_symm⟩ : (modePoiseuillePMap ν (-j)).domain) =
      ⟨modeConj w, hcw⟩ := Subtype.ext (modeConjCLE_symm_apply w)
  rw [hleft, hgen, modeConjCLE_apply, modePoiseuillePMap_apply,
    linearPMap_congr_apply (modePoiseuilleSemigroup_generator ν hν (-j)) _ hcw_symm, hsub,
    modePoiseuillePMap_apply]
  change modeConj (modePoiseuilleApply ν (-j) (modeConj w)) = modePoiseuilleApply ν j w
  rw [← modePoiseuilleApply_modeConj ν hcw, modeConj_modeConj]

/-- Reality/conjugation symmetry of `modePoiseuilleSemigroup` for $t \in \mathbb{R}$:
evolving $\bar{w}$ on mode $-j$ equals conjugating the mode-$j$ evolution of $w$. -/
theorem modePoiseuilleSemigroup_modeConj (ν : ℝ) (hν : 0 < ν) (j : ℤ) (t : ℝ) (w : ModeL2) :
    (modePoiseuilleSemigroup ν hν (-j)).toStronglyContinuousSemigroup.realOperator t
        (modeConj w) =
      modeConj
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w) := by
  have hsim := congr_arg (fun S : TauCeti.Semigroups.StronglyContinuousSemigroup ModeL2 ↦
    S.realOperator t w) (similar_modeConj_eq ν hν j)
  simp only [TauCeti.Semigroups.StronglyContinuousSemigroup.similar_realOperator_apply,
    modeConjCLE_apply, modeConjCLE_symm_apply] at hsim
  have hconj := congr_arg modeConj hsim
  rwa [modeConj_modeConj] at hconj

/-- Reality/conjugation symmetry of `modePoiseuilleSemigroup` for $t \in \mathbb{R}_{\ge 0}$. -/
theorem modePoiseuilleSemigroup_apply_modeConj (ν : ℝ) (hν : 0 < ν) (j : ℤ)
    (t : ℝ≥0) (w : ModeL2) :
    modePoiseuilleSemigroup ν hν (-j) t (modeConj w) =
      modeConj (modePoiseuilleSemigroup ν hν j t w) := by
  simpa [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_coe,
    TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply] using
    modePoiseuilleSemigroup_modeConj ν hν j t w

/-- $L^2$-contraction bound for `modePoiseuilleSemigroup` at any $t \in \mathbb{R}$. -/
theorem norm_modePoiseuilleSemigroup_le (ν : ℝ) (hν : 0 < ν) (j : ℤ) (t : ℝ) (w₀ : ModeL2) :
    ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀‖ ≤ ‖w₀‖ :=
  (((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t).le_opNorm
    w₀).trans (mul_le_of_le_one_left (norm_nonneg w₀)
    ((modePoiseuilleSemigroup ν hν j).contracting_real t))

/-- Domain invariance of `realOperator t` on `modePoiseuilleDomainSubmodule j`. -/
theorem mem_modePoiseuilleDomain_realOperator (ν : ℝ) (hν : 0 < ν) (j : ℤ) (t : ℝ)
    {w₀ : ModeL2} (hw₀ : w₀ ∈ modePoiseuilleDomainSubmodule j) :
    (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀ ∈
      modePoiseuilleDomainSubmodule j := by
  rw [← modePoiseuilleSemigroup_domain ν hν j] at hw₀ ⊢
  exact (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator_mem_domain hw₀

private lemma modePoiseuilleApply_realOperator_eq (ν : ℝ) (hν : 0 < ν) (j : ℤ) (t : ℝ)
    {w₀ : ModeL2} (hw₀ : w₀ ∈ modePoiseuilleDomainSubmodule j) :
    modePoiseuilleApply ν j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀) =
      (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t
        (modePoiseuilleApply ν j w₀) := by
  let S := (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup
  have hwS : w₀ ∈ S.domain := by rwa [modePoiseuilleSemigroup_domain]
  have hcomm := S.realOperator_generator_map ⟨w₀, hwS⟩ (s := t)
  have hdom_t : S.realOperator t w₀ ∈ (modePoiseuillePMap ν j).domain :=
    mem_modePoiseuilleDomain_realOperator ν hν j t hw₀
  have hl := linearPMap_congr_apply (modePoiseuilleSemigroup_generator ν hν j)
    (by rw [S.generator_domain]; exact S.realOperator_mem_domain hwS) hdom_t
  have hr := linearPMap_congr_apply (modePoiseuilleSemigroup_generator ν hν j)
    (by rw [S.generator_domain]; exact hwS) hw₀
  rw [← modePoiseuillePMap_apply ν j ⟨_, hdom_t⟩, ← hl, hcomm, hr, modePoiseuillePMap_apply]

/-- Right-hand orbit derivative on `Set.Ici 0` for $w_0 \in \mathrm{domain}$. -/
theorem hasDerivWithinAt_modePoiseuilleSemigroup_of_mem_domain (ν : ℝ) (hν : 0 < ν) (j : ℤ)
    {w₀ : ModeL2} (hw₀ : w₀ ∈ modePoiseuilleDomainSubmodule j) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦
        (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀)
      (modePoiseuilleApply ν j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀))
      (Set.Ici 0) t := by
  let S := (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup
  have hwS : w₀ ∈ S.domain := by rwa [modePoiseuilleSemigroup_domain]
  have hd := S.realOperator_hasDerivWithinAt_Ici ⟨w₀, hwS⟩ ht
  have hdom_t : S.realOperator t w₀ ∈ (modePoiseuillePMap ν j).domain :=
    mem_modePoiseuilleDomain_realOperator ν hν j t hw₀
  have heq := linearPMap_congr_apply (modePoiseuilleSemigroup_generator ν hν j)
    (by rw [S.generator_domain]; exact S.realOperator_mem_domain hwS) hdom_t
  rwa [heq, modePoiseuillePMap_apply] at hd

private lemma continuousOn_graphBounded_domain (ν : ℝ) (hν : 0 < ν) (j : ℤ)
    {L : ModeL2 → ModeL2}
    (hsub : ∀ u v, MemModePoiseuilleDomain j u → MemModePoiseuilleDomain j v →
      L (u - v) = L u - L v)
    {C : ℝ} (hbd : ∀ u, MemModePoiseuilleDomain j u →
      ‖L u‖ ≤ C * (‖u‖ + ‖modePoiseuilleApply ν j u‖))
    {w₀ : ModeL2} (hw₀ : w₀ ∈ modePoiseuilleDomainSubmodule j) :
    ContinuousOn
      (fun s : ℝ ↦
        L ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀))
      (Set.Ici 0) := by
  let S := (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup
  rw [Metric.continuousOn_iff]; intro t ht ε hε
  have hC0 : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hc1 := Metric.continuousWithinAt_iff.mp ((S.realOperator_continuousOn_Ici w₀) t ht)
  have hc2 := Metric.continuousWithinAt_iff.mp
    ((S.realOperator_continuousOn_Ici (modePoiseuilleApply ν j w₀)) t ht)
  obtain ⟨δ1, hδ1, hb1⟩ := hc1 (ε / (2 * max C 1)) (by positivity)
  obtain ⟨δ2, hδ2, hb2⟩ := hc2 (ε / (2 * max C 1)) (by positivity)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun s hs hst ↦ ?_⟩
  have hws := mem_modePoiseuilleDomain_realOperator ν hν j s hw₀
  have hwt := mem_modePoiseuilleDomain_realOperator ν hν j t hw₀
  rw [dist_eq_norm, ← hsub _ _ hws hwt]
  have hp_sub : modePoiseuilleApply ν j (S.realOperator s w₀ - S.realOperator t w₀) =
      S.realOperator s (modePoiseuilleApply ν j w₀) -
        S.realOperator t (modePoiseuilleApply ν j w₀) := by
    have hneg : modePoiseuilleApply ν j (-S.realOperator t w₀) =
        -modePoiseuilleApply ν j (S.realOperator t w₀) := by
      simpa using modePoiseuilleApply_smul ν (-1 : ℂ) hwt
    rw [sub_eq_add_neg, modePoiseuilleApply_add ν hws (memModePoiseuilleDomain_neg hwt), hneg,
      ← sub_eq_add_neg, modePoiseuilleApply_realOperator_eq ν hν j s hw₀,
      modePoiseuilleApply_realOperator_eq ν hν j t hw₀]
  have hd1 : ‖S.realOperator s w₀ - S.realOperator t w₀‖ < ε / (2 * max C 1) := by
    simpa [dist_eq_norm] using hb1 hs (hst.trans_le (min_le_left _ _))
  have hd2 : ‖modePoiseuilleApply ν j (S.realOperator s w₀ - S.realOperator t w₀)‖ <
      ε / (2 * max C 1) := by
    rw [hp_sub]; simpa [dist_eq_norm] using hb2 hs (hst.trans_le (min_le_right _ _))
  calc ‖L (S.realOperator s w₀ - S.realOperator t w₀)‖
      ≤ max C 1 * (‖S.realOperator s w₀ - S.realOperator t w₀‖ +
          ‖modePoiseuilleApply ν j (S.realOperator s w₀ - S.realOperator t w₀)‖) :=
        (hbd _ (memModePoiseuilleDomain_sub hws hwt)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    _ < max C 1 * (ε / (2 * max C 1) + ε / (2 * max C 1)) :=
        mul_lt_mul_of_pos_left (add_lt_add hd1 hd2) hC0
    _ = ε := by field_simp [hC0.ne']; ring

/-- Energy dissipation derivative along a classical mode orbit on `Set.Ici 0`:
$\frac{d}{dt} \|e^{\mathcal{L}_{\nu, j} t} w_0\|^2 =
-2\nu (j^2 \|w(t)\|^2 + \|\partial_y w(t)\|^2)$. -/
theorem hasDerivWithinAt_norm_modePoiseuilleSemigroup_sq (ν : ℝ) (hν : 0 < ν) (j : ℤ)
    {w₀ : ModeL2} (hw₀ : w₀ ∈ modePoiseuilleDomainSubmodule j) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦
        ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀‖ ^ 2)
      (-2 * ν * ((j : ℝ) ^ 2 *
          ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀‖ ^ 2 +
        ‖modeDerivY
          ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
            t w₀)‖ ^ 2))
      (Set.Ici 0) t := by
  let S := (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup
  have hd := hasDerivWithinAt_modePoiseuilleSemigroup_of_mem_domain ν hν j hw₀ ht
  have hwt := mem_modePoiseuilleDomain_realOperator ν hν j t hw₀
  have hinner := hd.inner ℝ hd
  have hfn : (fun s : ℝ ↦ ‖S.realOperator s w₀‖ ^ 2) =
      fun s : ℝ ↦ ⟪S.realOperator s w₀, S.realOperator s w₀⟫_ℝ := by
    ext s; exact (real_inner_self_eq_norm_sq _).symm
  change HasDerivWithinAt (fun s : ℝ ↦ ‖S.realOperator s w₀‖ ^ 2) _ (Set.Ici 0) t
  rw [hfn]; convert hinner using 1
  rw [real_inner_comm _ (S.realOperator t w₀),
    mode_real_inner_eq_re, re_inner_modePoiseuilleApply_self ν hwt]; ring

/-- Integral energy identity on `modePoiseuilleDomainSubmodule j` for $T \ge 0$:
$\|w(T)\|^2 + 2\nu \int_0^T (j^2 \|w(s)\|^2 + \|\partial_y w(s)\|^2)\,ds = \|w_0\|^2$. -/
theorem norm_modePoiseuilleSemigroup_sq_add_integral_eq (ν : ℝ) (hν : 0 < ν) (j : ℤ)
    {w₀ : ModeL2} (hw₀ : w₀ ∈ modePoiseuilleDomainSubmodule j) {T : ℝ} (hT : 0 ≤ T) :
    ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator T w₀‖ ^ 2 +
      2 * ν * ∫ s in (0 : ℝ)..T,
        ((j : ℝ) ^ 2 *
          ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀‖ ^ 2 +
          ‖modeDerivY ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
            s w₀)‖ ^ 2) = ‖w₀‖ ^ 2 := by
  let S := (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup
  obtain ⟨C, _hC, hbd⟩ := exists_norm_modeDerivY_le_graphNorm hν j
  have hcdy := continuousOn_graphBounded_domain ν hν j
    (fun _ _ hu hv ↦ modeDerivY_sub (memModeH1_of_memModeH2 hu.1) (memModeH1_of_memModeH2 hv.1))
    hbd hw₀
  have hcw := S.realOperator_continuousOn_Ici w₀
  let g : ℝ → ℝ := fun s ↦ ‖S.realOperator s w₀‖ ^ 2
  let φ : ℝ → ℝ := fun s ↦
    (j : ℝ) ^ 2 * ‖S.realOperator s w₀‖ ^ 2 + ‖modeDerivY (S.realOperator s w₀)‖ ^ 2
  have hg_cont : ContinuousOn g (Set.Icc 0 T) := (hcw.norm.pow 2).mono Icc_subset_Ici_self
  have hφ_cont : ContinuousOn (fun s ↦ -2 * ν * φ s) (Set.Icc 0 T) :=
    (continuousOn_const.mul ((continuousOn_const.mul (hcw.norm.pow 2)).add
      (hcdy.norm.pow 2))).mono Icc_subset_Ici_self
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le_real hT hg_cont
    (fun s hs ↦ (hasDerivWithinAt_norm_modePoiseuilleSemigroup_sq ν hν j hw₀ hs.1.le).mono
      (Ioi_subset_Ici hs.1.le)) hφ_cont.integrableOn_Icc
  have hg0 : g 0 = ‖w₀‖ ^ 2 := by dsimp only [g]; rw [S.realOperator_zero_apply]
  have hint_const : ∫ s in (0 : ℝ)..T, (-2 * ν * φ s) = -2 * ν * ∫ s in (0 : ℝ)..T, φ s :=
    intervalIntegral.integral_const_mul (-2 * ν) φ
  rw [hg0, hint_const] at hftc; linarith

/-- Horizontal heat decay for `modePoiseuilleSemigroup` on all of `ModeL2` ($t \ge 0$):
$\|e^{\mathcal{L}_{\nu, j} t} w_0\| \le e^{-\nu j^2 t} \|w_0\|$. -/
theorem norm_modePoiseuilleSemigroup_le_exp (ν : ℝ) (hν : 0 < ν) (j : ℤ)
    {t : ℝ} (ht : 0 ≤ t) (w₀ : ModeL2) :
    ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀‖ ≤
      Real.exp (-ν * (j : ℝ) ^ 2 * t) * ‖w₀‖ := by
  let S := (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup
  have hclosed : IsClosed
      {w : ModeL2 | ‖S.realOperator t w‖ ≤ Real.exp (-ν * (j : ℝ) ^ 2 * t) * ‖w‖} :=
    isClosed_le (S.realOperator t).continuous.norm (continuous_const.mul continuous_norm)
  refine hclosed.closure_subset_iff.mpr (fun w hw ↦ ?_)
    ((dense_modePoiseuillePMap_domain ν j) w₀)
  rw [modePoiseuillePMap_domain] at hw
  let g : ℝ → ℝ := fun s ↦ Real.exp (2 * ν * (j : ℝ) ^ 2 * s) * ‖S.realOperator s w‖ ^ 2
  let g' : ℝ → ℝ := fun s ↦
    -2 * ν * Real.exp (2 * ν * (j : ℝ) ^ 2 * s) * ‖modeDerivY (S.realOperator s w)‖ ^ 2
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((S.realOperator_continuousOn_Ici w).norm.pow 2)).mono Icc_subset_Ici_self
  have hg_der : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt g (g' s) (Set.Ioi s) s := fun s hs ↦ by
    have hexp : HasDerivWithinAt (fun u : ℝ ↦ Real.exp (2 * ν * (j : ℝ) ^ 2 * u))
        (2 * ν * (j : ℝ) ^ 2 * Real.exp (2 * ν * (j : ℝ) ^ 2 * s)) (Set.Ici 0) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 2 * ν * (j : ℝ) ^ 2 * u) (2 * ν * (j : ℝ) ^ 2) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * ν * (j : ℝ) ^ 2)
      simpa [mul_comm] using h1.exp.hasDerivWithinAt
    have hmul := (hexp.mul (hasDerivWithinAt_norm_modePoiseuilleSemigroup_sq ν hν j hw hs.1)).mono
      (Ioi_subset_Ici hs.1)
    convert hmul using 1; dsimp only [g']; ring
  have hle := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le_Ico ht hg_cont hg_der
    (integrableOn_zero (μ := volume) (s := Set.Icc 0 t)) fun s _ ↦ by
      dsimp only [g']
      linarith [show 0 ≤ 2 * ν * Real.exp (2 * ν * (j : ℝ) ^ 2 * s) *
        ‖modeDerivY (S.realOperator s w)‖ ^ 2 by positivity]
  rw [intervalIntegral.integral_zero] at hle
  have hg0 : g 0 = ‖w‖ ^ 2 := by
    dsimp only [g]; rw [mul_zero, Real.exp_zero, one_mul, S.realOperator_zero_apply]
  have hgt : g t ≤ ‖w‖ ^ 2 := by linarith
  have hsq : ‖S.realOperator t w‖ ^ 2 ≤ (Real.exp (-ν * (j : ℝ) ^ 2 * t) * ‖w‖) ^ 2 := by
    have hexp_inv :
        Real.exp (-2 * ν * (j : ℝ) ^ 2 * t) * Real.exp (2 * ν * (j : ℝ) ^ 2 * t) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc ‖S.realOperator t w‖ ^ 2
        = Real.exp (-2 * ν * (j : ℝ) ^ 2 * t) * g t := by
            dsimp only [g]; rw [← mul_assoc, hexp_inv, one_mul]
      _ ≤ Real.exp (-2 * ν * (j : ℝ) ^ 2 * t) * ‖w‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hgt (Real.exp_nonneg _)
      _ = (Real.exp (-ν * (j : ℝ) ^ 2 * t) * ‖w‖) ^ 2 := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.exp_nonneg _) (norm_nonneg w))).2

/-- Explicit characterization of `(modePoiseuillePMap ν j).domainPow 2`. -/
theorem mem_modePoiseuillePMap_domainPow_two_iff (ν : ℝ) (j : ℤ) {w₀ : ModeL2} :
    w₀ ∈ (modePoiseuillePMap ν j).domainPow 2 ↔
      MemModePoiseuilleDomain j w₀ ∧ MemModePoiseuilleDomain j (modePoiseuilleApply ν j w₀) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, LinearPMap.mem_domainPow_succ, LinearPMap.domainPow_one]
  exact ⟨fun ⟨hw, hAw⟩ ↦ ⟨hw, hAw⟩, fun ⟨hw, hAw⟩ ↦ ⟨hw, hAw⟩⟩

/-- Invariance of `(modePoiseuillePMap ν j).domainPow 2` under `realOperator t`. -/
theorem mem_modePoiseuillePMap_domainPow_two_realOperator (ν : ℝ) (hν : 0 < ν) (j : ℤ) (t : ℝ)
    {w₀ : ModeL2} (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) :
    (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀ ∈
      (modePoiseuillePMap ν j).domainPow 2 := by
  rw [← modePoiseuilleSemigroup_generator ν hν j] at hw₀ ⊢
  exact
    (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator_mem_domainPow hw₀

private lemma hasDerivWithinAt_graphBounded_domainPow_two (ν : ℝ) (hν : 0 < ν) (j : ℤ)
    {L : ModeL2 → ModeL2}
    (hadd : ∀ u v, MemModePoiseuilleDomain j u → MemModePoiseuilleDomain j v →
      L (u + v) = L u + L v)
    (hsmul : ∀ (r : ℝ) u, MemModePoiseuilleDomain j u → L (r • u) = r • L u)
    {C : ℝ} (hbd : ∀ u, MemModePoiseuilleDomain j u →
      ‖L u‖ ≤ C * (‖u‖ + ‖modePoiseuilleApply ν j u‖))
    {w₀ : ModeL2} (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦
        L ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀))
      (L (modePoiseuilleApply ν j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀)))
      (Set.Ici 0) t := by
  obtain ⟨hw₀_dom, hw₁_dom⟩ := (mem_modePoiseuillePMap_domainPow_two_iff ν j).mp hw₀
  let S := (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup
  let w : ℝ → ModeL2 := fun s ↦ S.realOperator s w₀
  let w' : ℝ → ModeL2 := fun s ↦ S.realOperator s (modePoiseuilleApply ν j w₀)
  have hw_dom : ∀ s : ℝ, MemModePoiseuilleDomain j (w s) :=
    fun s ↦ mem_modePoiseuilleDomain_realOperator ν hν j s hw₀_dom
  have hw'_dom : ∀ s : ℝ, MemModePoiseuilleDomain j (w' s) :=
    fun s ↦ mem_modePoiseuilleDomain_realOperator ν hν j s hw₁_dom
  have hw'_eq : ∀ s : ℝ, modePoiseuilleApply ν j (w s) = w' s :=
    fun s ↦ modePoiseuilleApply_realOperator_eq ν hν j s hw₀_dom
  have hsubL : ∀ u v, MemModePoiseuilleDomain j u → MemModePoiseuilleDomain j v →
      L (u - v) = L u - L v := fun u v hu hv ↦ by
    have hneg : L (-v) = -L v := by simpa using hsmul (-1 : ℝ) v hv
    rw [sub_eq_add_neg, hadd u (-v) hu (memModePoiseuilleDomain_neg hv), hneg, ← sub_eq_add_neg]
  have hsubA : ∀ u v, MemModePoiseuilleDomain j u → MemModePoiseuilleDomain j v →
      modePoiseuilleApply ν j (u - v) = modePoiseuilleApply ν j u - modePoiseuilleApply ν j v :=
    fun u v hu hv ↦ by
      have hneg : modePoiseuilleApply ν j (-v) = -modePoiseuilleApply ν j v := by
        simpa using modePoiseuilleApply_smul ν (-1 : ℂ) hv
      rw [sub_eq_add_neg, modePoiseuilleApply_add ν hu (memModePoiseuilleDomain_neg hv), hneg,
        ← sub_eq_add_neg]
  have hsmulA : ∀ (r : ℝ) u, MemModePoiseuilleDomain j u →
      modePoiseuilleApply ν j (r • u) = r • modePoiseuilleApply ν j u := fun r u hu ↦ by
    rw [real_smul_eq_complex_smul', real_smul_eq_complex_smul']
    exact modePoiseuilleApply_smul ν (r : ℂ) hu
  have hdw := hasDerivWithinAt_iff_tendsto_slope.mp
    (hasDerivWithinAt_modePoiseuilleSemigroup_of_mem_domain ν hν j hw₀_dom ht)
  have hdw' := hasDerivWithinAt_iff_tendsto_slope.mp
    (hasDerivWithinAt_modePoiseuilleSemigroup_of_mem_domain ν hν j hw₁_dom ht)
  rw [hw'_eq t] at hdw ⊢
  rw [hasDerivWithinAt_iff_tendsto_slope, ← tendsto_sub_nhds_zero_iff,
    tendsto_zero_iff_norm_tendsto_zero]
  have hmaj : ∀ s : ℝ, ‖slope (fun u ↦ L (w u)) t s - L (w' t)‖ ≤
      C * (‖slope w t s - w' t‖ + ‖slope w' t s - modePoiseuilleApply ν j (w' t)‖) := fun s ↦ by
    have hsm_dom : ∀ u : ℝ, MemModePoiseuilleDomain j ((u - t)⁻¹ • (w u - w t)) := fun u ↦
      real_smul_eq_complex_smul' (u - t)⁻¹ (w u - w t) ▸
        memModePoiseuilleDomain_smul _ (memModePoiseuilleDomain_sub (hw_dom u) (hw_dom t))
    have hL_eq : slope (fun u ↦ L (w u)) t s - L (w' t) = L (slope w t s - w' t) := by
      rw [slope_def_module, slope_def_module, hsubL _ _ (hsm_dom s) (hw'_dom t),
        hsmul _ _ (memModePoiseuilleDomain_sub (hw_dom s) (hw_dom t)),
        hsubL _ _ (hw_dom s) (hw_dom t)]
    have hA_eq : modePoiseuilleApply ν j (slope w t s - w' t) =
        slope w' t s - modePoiseuilleApply ν j (w' t) := by
      rw [slope_def_module, slope_def_module, hsubA _ _ (hsm_dom s) (hw'_dom t),
        hsmulA _ _ (memModePoiseuilleDomain_sub (hw_dom s) (hw_dom t)),
        hsubA _ _ (hw_dom s) (hw_dom t), hw'_eq s, hw'_eq t]
    rw [hL_eq, ← hA_eq]
    exact hbd _
      (by rw [slope_def_module]; exact memModePoiseuilleDomain_sub (hsm_dom s) (hw'_dom t))
  refine squeeze_zero
    (f := fun s ↦ ‖slope (fun u ↦ L (w u)) t s - L (w' t)‖)
    (g := fun s ↦ C * (‖slope w t s - w' t‖ + ‖slope w' t s - modePoiseuilleApply ν j (w' t)‖))
    (fun _ ↦ norm_nonneg _) hmaj ?_
  have h1 := tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hdw)
  have h2 := tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hdw')
  simpa using (h1.add h2).const_mul C

section DomainPowTwoOrbitCalculus
variable (ν : ℝ) (hν : 0 < ν) (j : ℤ)

/-- Orbit differentiability of $s \mapsto e^{\mathcal{L}_{\nu, j} s} w_0$ on `Set.Ici 0` for
$w_0 \in \mathrm{domainPow}\;2$. -/
theorem hasDerivWithinAt_modePoiseuilleSemigroup {w₀ : ModeL2}
    (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦
        (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀)
      (modePoiseuilleApply ν j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀))
      (Set.Ici 0) t :=
  hasDerivWithinAt_modePoiseuilleSemigroup_of_mem_domain ν hν j
    (LinearPMap.domainPow_succ_le_domain _ 1 hw₀) ht

/-- Continuity of $s \mapsto e^{\mathcal{L}_{\nu, j} s} w_0$ on `Set.Ici 0`. -/
theorem continuousOn_modePoiseuilleSemigroup (w₀ : ModeL2) :
    ContinuousOn
      (fun s : ℝ ↦
        (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀)
      (Set.Ici 0) :=
  (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator_continuousOn_Ici w₀

/-- Orbit differentiability of $s \mapsto \partial_y (e^{\mathcal{L}_{\nu, j} s} w_0)$ on
`Set.Ici 0` for $w_0 \in \mathrm{domainPow}\;2$. -/
theorem hasDerivWithinAt_modeDerivY_modePoiseuilleSemigroup {w₀ : ModeL2}
    (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦ modeDerivY
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀))
      (modeDerivY (modePoiseuilleApply ν j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀)))
      (Set.Ici 0) t := by
  obtain ⟨C, _hC, hbd⟩ := exists_norm_modeDerivY_le_graphNorm hν j
  exact hasDerivWithinAt_graphBounded_domainPow_two ν hν j
    (fun _ _ hu hv ↦ modeDerivY_add (memModeH1_of_memModeH2 hu.1) (memModeH1_of_memModeH2 hv.1))
    (fun r u hu ↦ by
      rw [real_smul_eq_complex_smul', real_smul_eq_complex_smul']
      exact modeDerivY_smul (r : ℂ) (memModeH1_of_memModeH2 hu.1)) hbd hw₀ ht

/-- Continuity of $s \mapsto \partial_y (e^{\mathcal{L}_{\nu, j} s} w_0)$ on `Set.Ici 0` for
$w_0 \in \mathrm{domainPow}\;2$. -/
theorem continuousOn_modeDerivY_modePoiseuilleSemigroup {w₀ : ModeL2}
    (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) :
    ContinuousOn
      (fun s : ℝ ↦ modeDerivY
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀))
      (Set.Ici 0) :=
  DifferentiableOn.continuousOn fun _ ht ↦
    (hasDerivWithinAt_modeDerivY_modePoiseuilleSemigroup ν hν j hw₀ ht).differentiableWithinAt

/-- Orbit differentiability of $s \mapsto \partial_y^2 (e^{\mathcal{L}_{\nu, j} s} w_0)$ on
`Set.Ici 0` for $w_0 \in \mathrm{domainPow}\;2$. -/
theorem hasDerivWithinAt_modeDerivY2_modePoiseuilleSemigroup {w₀ : ModeL2}
    (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦ modeDerivY2
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀))
      (modeDerivY2 (modePoiseuilleApply ν j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀)))
      (Set.Ici 0) t := by
  obtain ⟨C, _hC, hbd⟩ := exists_norm_modeDerivY2_le_graphNorm hν j
  exact hasDerivWithinAt_graphBounded_domainPow_two ν hν j
    (fun _ _ hu hv ↦ modeDerivY2_add hu.1 hv.1)
    (fun r u hu ↦ by
      rw [real_smul_eq_complex_smul', real_smul_eq_complex_smul']
      exact modeDerivY2_smul (r : ℂ) hu.1) hbd hw₀ ht

/-- Continuity of $s \mapsto \partial_y^2 (e^{\mathcal{L}_{\nu, j} s} w_0)$ on `Set.Ici 0` for
$w_0 \in \mathrm{domainPow}\;2$. -/
theorem continuousOn_modeDerivY2_modePoiseuilleSemigroup {w₀ : ModeL2}
    (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) :
    ContinuousOn
      (fun s : ℝ ↦ modeDerivY2
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀))
      (Set.Ici 0) :=
  DifferentiableOn.continuousOn fun _ ht ↦
    (hasDerivWithinAt_modeDerivY2_modePoiseuilleSemigroup ν hν j hw₀ ht).differentiableWithinAt

/-- Orbit differentiability of $s \mapsto \Delta_j (e^{\mathcal{L}_{\nu, j} s} w_0)$ on
`Set.Ici 0` for $w_0 \in \mathrm{domainPow}\;2$. -/
theorem hasDerivWithinAt_modeLaplacian_modePoiseuilleSemigroup {w₀ : ModeL2}
    (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦ modeLaplacian j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀))
      (modeLaplacian j (modePoiseuilleApply ν j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀)))
      (Set.Ici 0) t := by
  obtain ⟨C, _hC, hbd⟩ := exists_norm_modeLaplacian_le_graphNorm hν j
  exact hasDerivWithinAt_graphBounded_domainPow_two ν hν j
    (fun _ _ hu hv ↦ modeLaplacian_add j hu.1 hv.1)
    (fun r u hu ↦ by
      rw [real_smul_eq_complex_smul', real_smul_eq_complex_smul']
      exact modeLaplacian_smul j (r : ℂ) hu.1) hbd hw₀ ht

/-- Continuity of $s \mapsto \Delta_j (e^{\mathcal{L}_{\nu, j} s} w_0)$ on `Set.Ici 0` for
$w_0 \in \mathrm{domainPow}\;2$. -/
theorem continuousOn_modeLaplacian_modePoiseuilleSemigroup {w₀ : ModeL2}
    (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) :
    ContinuousOn
      (fun s : ℝ ↦ modeLaplacian j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀))
      (Set.Ici 0) :=
  DifferentiableOn.continuousOn fun _ ht ↦
    (hasDerivWithinAt_modeLaplacian_modePoiseuilleSemigroup ν hν j hw₀ ht).differentiableWithinAt

/-- Orbit differentiability of $s \mapsto y (e^{\mathcal{L}_{\nu, j} s} w_0)$ on `Set.Ici 0` for
$j \ne 0$ and $w_0 \in \mathrm{domainPow}\;2$. -/
theorem hasDerivWithinAt_modeMulY_modePoiseuilleSemigroup (hj : j ≠ 0) {w₀ : ModeL2}
    (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦ modeMulY
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀))
      (modeMulY (modePoiseuilleApply ν j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀)))
      (Set.Ici 0) t := by
  obtain ⟨C, _hC, hbd⟩ := exists_norm_modeMulY_le_graphNorm hν hj
  exact hasDerivWithinAt_graphBounded_domainPow_two ν hν j
    (fun _ _ hu hv ↦ modeMulY_add (memModeY_of_memModeY2 (hu.2 hj))
      (memModeY_of_memModeY2 (hv.2 hj)))
    (fun r u hu ↦ by
      rw [real_smul_eq_complex_smul', real_smul_eq_complex_smul']
      exact modeMulY_smul (r : ℂ) (memModeY_of_memModeY2 (hu.2 hj))) hbd hw₀ ht

/-- Continuity of $s \mapsto y (e^{\mathcal{L}_{\nu, j} s} w_0)$ on `Set.Ici 0` for $j \ne 0$
and $w_0 \in \mathrm{domainPow}\;2$. -/
theorem continuousOn_modeMulY_modePoiseuilleSemigroup (hj : j ≠ 0) {w₀ : ModeL2}
    (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) :
    ContinuousOn
      (fun s : ℝ ↦ modeMulY
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀))
      (Set.Ici 0) :=
  DifferentiableOn.continuousOn fun _ ht ↦
    (hasDerivWithinAt_modeMulY_modePoiseuilleSemigroup ν hν j hj hw₀ ht).differentiableWithinAt

/-- Orbit differentiability of $s \mapsto y^2 (e^{\mathcal{L}_{\nu, j} s} w_0)$ on `Set.Ici 0`
for $j \ne 0$ and $w_0 \in \mathrm{domainPow}\;2$. -/
theorem hasDerivWithinAt_modeMulY2_modePoiseuilleSemigroup (hj : j ≠ 0) {w₀ : ModeL2}
    (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦ modeMulY2
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀))
      (modeMulY2 (modePoiseuilleApply ν j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀)))
      (Set.Ici 0) t := by
  obtain ⟨C, _hC, hbd⟩ := exists_norm_modeMulY2_le_graphNorm hν hj
  exact hasDerivWithinAt_graphBounded_domainPow_two ν hν j
    (fun _ _ hu hv ↦ modeMulY2_add (hu.2 hj) (hv.2 hj))
    (fun r u hu ↦ by
      rw [real_smul_eq_complex_smul', real_smul_eq_complex_smul']
      exact modeMulY2_smul (r : ℂ) (hu.2 hj)) hbd hw₀ ht

/-- Continuity of $s \mapsto y^2 (e^{\mathcal{L}_{\nu, j} s} w_0)$ on `Set.Ici 0` for $j \ne 0$
and $w_0 \in \mathrm{domainPow}\;2$. -/
theorem continuousOn_modeMulY2_modePoiseuilleSemigroup (hj : j ≠ 0) {w₀ : ModeL2}
    (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) :
    ContinuousOn
      (fun s : ℝ ↦ modeMulY2
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀))
      (Set.Ici 0) :=
  DifferentiableOn.continuousOn fun _ ht ↦
    (hasDerivWithinAt_modeMulY2_modePoiseuilleSemigroup ν hν j hj hw₀ ht).differentiableWithinAt

/-- Orbit differentiability of $s \mapsto y \partial_y (e^{\mathcal{L}_{\nu, j} s} w_0)$ on
`Set.Ici 0` for $j \ne 0$ and $w_0 \in \mathrm{domainPow}\;2$. -/
theorem hasDerivWithinAt_modeMulY_modeDerivY_modePoiseuilleSemigroup (hj : j ≠ 0) {w₀ : ModeL2}
    (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦ modeMulY (modeDerivY
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀)))
      (modeMulY (modeDerivY (modePoiseuilleApply ν j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀))))
      (Set.Ici 0) t := by
  obtain ⟨C, _hC, hbd⟩ := exists_norm_modeMulY_modeDerivY_le_graphNorm hν hj
  exact hasDerivWithinAt_graphBounded_domainPow_two ν hν j
    (fun _ _ hu hv ↦ by
      rw [modeDerivY_add (memModeH1_of_memModeH2 hu.1) (memModeH1_of_memModeH2 hv.1),
        modeMulY_add (memModeY_modeDerivY_of_memModePoiseuilleDomain hj hu)
          (memModeY_modeDerivY_of_memModePoiseuilleDomain hj hv)])
    (fun r u hu ↦ by
      rw [real_smul_eq_complex_smul' r u, real_smul_eq_complex_smul' r,
        modeDerivY_smul (r : ℂ) (memModeH1_of_memModeH2 hu.1),
        modeMulY_smul (r : ℂ) (memModeY_modeDerivY_of_memModePoiseuilleDomain hj hu)])
    hbd hw₀ ht

/-- Continuity of $s \mapsto y \partial_y (e^{\mathcal{L}_{\nu, j} s} w_0)$ on `Set.Ici 0` for
$j \ne 0$ and $w_0 \in \mathrm{domainPow}\;2$. -/
theorem continuousOn_modeMulY_modeDerivY_modePoiseuilleSemigroup (hj : j ≠ 0) {w₀ : ModeL2}
    (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) :
    ContinuousOn
      (fun s : ℝ ↦ modeMulY (modeDerivY
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀)))
      (Set.Ici 0) :=
  DifferentiableOn.continuousOn fun _ ht ↦
    (hasDerivWithinAt_modeMulY_modeDerivY_modePoiseuilleSemigroup ν hν j hj hw₀
      ht).differentiableWithinAt

/-- Orbit differentiability of
$s \mapsto \partial_x \Delta_j^{-1} (e^{\mathcal{L}_{\nu, j} s} w_0)$ on `Set.Ici 0` for
$w_0 \in \mathrm{domainPow}\;2$. -/
theorem hasDerivWithinAt_modeStreamDx_modePoiseuilleSemigroup {w₀ : ModeL2}
    (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦ modeStreamDx j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀))
      (modeStreamDx j (modePoiseuilleApply ν j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀)))
      (Set.Ici 0) t :=
  ((modeStreamDx j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_modePoiseuilleSemigroup ν hν j hw₀ ht)

/-- Continuity of $s \mapsto \partial_x \Delta_j^{-1} (e^{\mathcal{L}_{\nu, j} s} w_0)$ on
`Set.Ici 0`. -/
theorem continuousOn_modeStreamDx_modePoiseuilleSemigroup (w₀ : ModeL2) :
    ContinuousOn
      (fun s : ℝ ↦ modeStreamDx j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀))
      (Set.Ici 0) :=
  (modeStreamDx j).continuous.comp_continuousOn (continuousOn_modePoiseuilleSemigroup ν hν j w₀)

/-- Orbit differentiability of
$s \mapsto \partial_y \Delta_j^{-1} (e^{\mathcal{L}_{\nu, j} s} w_0)$ on `Set.Ici 0` for
$w_0 \in \mathrm{domainPow}\;2$. -/
theorem hasDerivWithinAt_modeStreamDy_modePoiseuilleSemigroup {w₀ : ModeL2}
    (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦ modeStreamDy j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀))
      (modeStreamDy j (modePoiseuilleApply ν j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀)))
      (Set.Ici 0) t :=
  ((modeStreamDy j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_modePoiseuilleSemigroup ν hν j hw₀ ht)

/-- Continuity of $s \mapsto \partial_y \Delta_j^{-1} (e^{\mathcal{L}_{\nu, j} s} w_0)$ on
`Set.Ici 0`. -/
theorem continuousOn_modeStreamDy_modePoiseuilleSemigroup (w₀ : ModeL2) :
    ContinuousOn
      (fun s : ℝ ↦ modeStreamDy j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀))
      (Set.Ici 0) :=
  (modeStreamDy j).continuous.comp_continuousOn (continuousOn_modePoiseuilleSemigroup ν hν j w₀)

end DomainPowTwoOrbitCalculus

/-- Non-vacuity witness: for every $\nu > 0$ and $j \in \mathbb{Z}$ (in particular $j = 1$),
there exists a nonzero mode $w_0 \in \mathrm{domainPow}\;2$. -/
theorem exists_ne_zero_mem_modePoiseuillePMap_domainPow_two {ν : ℝ} (hν : 0 < ν) (j : ℤ) :
    ∃ w₀ : ModeL2, w₀ ≠ 0 ∧ w₀ ∈ (modePoiseuillePMap ν j).domainPow 2 := by
  let S := (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup
  have hg_pos : 0 < ‖modeGaussian‖ := norm_pos_iff.mpr modeGaussian_ne_zero
  obtain ⟨w₀, hw₀_dom, hw₀_ball⟩ := Metric.mem_closure_iff.mp
    ((S.dense_domainPow 2) modeGaussian) (‖modeGaussian‖ / 2) (by positivity)
  rw [modePoiseuilleSemigroup_generator] at hw₀_dom
  refine ⟨w₀, fun h0 ↦ ?_, hw₀_dom⟩
  rw [h0, dist_zero_right] at hw₀_ball
  linarith

end Papers.arxiv_2108_11602
