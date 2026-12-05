module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Moczurad, Piotr Zgliczyński,
   "Central configurations on the plane with $N$ heavy and $k$ light bodies", arXiv:2109.09110
   (v1), https://arxiv.org/abs/2109.09110, DOI: https://doi.org/10.1016/j.cnsns.2022.106533.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09110.NonDegenerateCC

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The Planar Symmetry-Reduced System and Non-Degeneracy Equivalence

This module develops the planar symmetry-reduced system $\mathcal{RS}$ eliminating rotational
degeneracy, proves the bidirectional equivalence between non-degenerate normalized central
configurations and non-degenerate solutions of $\mathcal{RS}$ when $x_{k_1} \ne x_n$ (together
with degeneracy when $x_{k_1} = x_n$), and establishes concrete two-body and Euler three-body
benchmarks, formalizing Sections 3.2–3.3 (``, ``,
``, ``) of Moczurad and Zgliczyński, *Central
configurations on the plane with $N$ heavy and $k$ light bodies* (`arXiv:2109.09110v1`).

## Main declarations

- `rsSubmodule`, `rsProj`, `rsMap`, `IsReducedSystemSol`, `IsNonDegenerateRSSol`: coordinate-pinned
  reduced subspace, continuous linear projection, reduced residual map, and non-degenerate solutions
  of $\mathcal{RS}$.
- `isNormalizedCC_of_reduced_without_y_zero`, `isNormalizedCC_of_isReducedSystemSol`,
  `isNonDegenerateRSSol_of_isNonDegenerateCC_aligned`,
  `exists_rot_perm_isNonDegenerateRSSol_of_isNonDegenerateCC`,
  `not_isNonDegenerateRSSol_of_eq_x`, `isNonDegenerateCC_of_isNonDegenerateRSSol`: full
  bidirectional equivalence between non-degenerate planar normalized central configurations and
  non-degenerate solutions of $\mathcal{RS}$ when $x_{k_1} \ne x_n$, together with degeneracy when
  $x_{k_1} = x_n$.
- `isNonDegenerateRSSol_twoBodyPrimaryConfig`, `isNonDegenerateCC_twoBodyPrimaryConfig`,
  `eulerVerticalThreeBodyConfig`, `not_isNonDegenerateRSSol_eulerVerticalThreeBodyConfig`: concrete
  two-body and Euler three-body benchmarks.

## Source correspondence

From `loc-pot-main.tex`:
- `` (Section 3.2, ``, ``):
  `rsSubmodule`, `rsProj`, `rsMap`, `IsReducedSystemSol`, `isReducedSystemSol_comExtend_iff`,
  `IsNonDegenerateRSSol`.
- `` (Theorem 2, Section 3.2): `isNormalizedCC_of_reduced_without_y_zero`,
  `isNormalizedCC_of_isReducedSystemSol`.
- `` (Theorem 3 and Remark 4, Section 3.3):
  `isNonDegenerateRSSol_of_isNonDegenerateCC_aligned`,
  `exists_rot_perm_isNonDegenerateRSSol_succ`,
  `exists_rot_perm_isNonDegenerateRSSol_of_isNonDegenerateCC`, `not_isNonDegenerateRSSol_of_eq_x`.
- `` (Theorem 5, Section 3.3): `isNonDegenerateCC_of_isNonDegenerateRSSol`.
- `` (Appendix A.8): `isNonDegenerateRSSol_twoBodyPrimaryConfig`,
  `isNonDegenerateCC_twoBodyPrimaryConfig`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_09110

open Dynamics

open scoped InnerProductSpace

/-! ### Symmetry-reduced system $\mathcal{RS}$ -/

section ReducedSystem

/-- Coordinate-pinned reduced subspace $\{u \mid u_{k_1, y} = 0\}$ eliminating the planar
$\mathrm{SO}(2)$ rotational degree of freedom at body $k_1$. -/
@[expose]
def rsSubmodule (k : ℕ) (k₁ : Fin k) : Submodule ℝ (Fin k → EuclideanSpace ℝ (Fin 2)) where
  carrier := {u | u k₁ 1 = 0}
  add_mem' {u v} hu hv := by
    change (u + v) k₁ 1 = 0; rw [Pi.add_apply, PiLp.add_apply, hu, hv, add_zero]
  zero_mem' := rfl
  smul_mem' c {u} hu := by
    change (c • u) k₁ 1 = 0; rw [Pi.smul_apply, PiLp.smul_apply, hu, smul_zero]

lemma rsSubmodule_def (k : ℕ) (k₁ : Fin k) :
    (rsSubmodule k k₁ : Set (Fin k → EuclideanSpace ℝ (Fin 2))) = {u | u k₁ 1 = 0} := by rfl

@[simp, grind =]
lemma mem_rsSubmodule_iff {k : ℕ} {k₁ : Fin k} {u : Fin k → EuclideanSpace ℝ (Fin 2)} :
    u ∈ rsSubmodule k k₁ ↔ u k₁ 1 = 0 := by rfl

/-- Dimension identity $\dim_{\mathbb{R}} (\mathrm{rsSubmodule}\, k\, k_1) + 1 = 2k$. -/
theorem finrank_rsSubmodule_add_one (k : ℕ) (k₁ : Fin k) :
    Module.finrank ℝ (rsSubmodule k k₁) + 1 = 2 * k := by
  let φ : (Fin k → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ :=
    (PiLp.projₗ (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1).comp (LinearMap.proj k₁)
  have hker : LinearMap.ker φ = rsSubmodule k k₁ := by ext u; rfl
  have hsurj : Function.Surjective φ := fun t ↦ ⟨Pi.single k₁ (planarVec 0 t), by simp [φ]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hfr : Module.finrank ℝ (Fin k → EuclideanSpace ℝ (Fin 2)) = k * 2 := by
    rw [Module.finrank_pi_fintype]; simp
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hker, hfr] at hrn
  omega

/-- Dimension $\dim_{\mathbb{R}} (\mathrm{rsSubmodule}\, k\, k_1) = 2k - 1$. -/
theorem finrank_rsSubmodule (k : ℕ) (k₁ : Fin k) :
    Module.finrank ℝ (rsSubmodule k k₁) = 2 * k - 1 := by
  have h := finrank_rsSubmodule_add_one k k₁; omega

private noncomputable def rsProjRaw (k : ℕ) (k₁ : Fin k) :
    (Fin k → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Fin k → EuclideanSpace ℝ (Fin 2)) where
  toFun u := Function.update u k₁ (planarVec (u k₁ 0) 0)
  map_add' u v := by
    funext i; by_cases hi : i = k₁
    · subst hi; ext c; fin_cases c <;> simp
    · simp [hi]
  map_smul' c u := by
    funext i; by_cases hi : i = k₁
    · subst hi; ext d; fin_cases d <;> simp
    · simp [hi]
  cont := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i = k₁
    · subst hi
      rw [show (fun u : Fin k → EuclideanSpace ℝ (Fin 2) ↦
          Function.update u i (planarVec (u i 0) 0) i) = fun u ↦ (u i 0) • planarVec 1 0 from
        funext fun u ↦ by ext c; fin_cases c <;> simp]
      exact ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0).continuous.comp
        (continuous_apply i)).smul continuous_const
    · simpa [Function.update_of_ne hi] using continuous_apply i

/-- Continuous linear projection from `Fin k → EuclideanSpace ℝ (Fin 2)` onto
`rsSubmodule k k₁` zeroing out the $(k_1, 1)$ coordinate. -/
noncomputable def rsProj (k : ℕ) (k₁ : Fin k) :
    (Fin k → EuclideanSpace ℝ (Fin 2)) →L[ℝ] rsSubmodule k k₁ :=
  (rsProjRaw k k₁).codRestrict (rsSubmodule k k₁) (fun u ↦ by simp [rsProjRaw])

lemma coe_rsProj_apply (k : ℕ) (k₁ : Fin k) (u : Fin k → EuclideanSpace ℝ (Fin 2)) :
    (rsProj k k₁ u : Fin k → EuclideanSpace ℝ (Fin 2)) =
      Function.update u k₁ (planarVec (u k₁ 0) 0) := by rfl

@[simp, grind =]
lemma rsProj_val_apply_self (k : ℕ) (k₁ : Fin k) (u : Fin k → EuclideanSpace ℝ (Fin 2)) :
    (rsProj k k₁ u).1 k₁ = planarVec (u k₁ 0) 0 := by simp [coe_rsProj_apply]

lemma rsProj_val_apply_of_ne (k : ℕ) (k₁ : Fin k) (u : Fin k → EuclideanSpace ℝ (Fin 2))
    {i : Fin k} (hi : i ≠ k₁) :
    (rsProj k k₁ u).1 i = u i := by simp [coe_rsProj_apply, hi]

@[simp, grind =]
lemma rsProj_apply_coe (k : ℕ) (k₁ : Fin k) (u : rsSubmodule k k₁) :
    rsProj k k₁ u.1 = u := by
  refine Subtype.ext (funext fun i ↦ ?_)
  by_cases hi : i = k₁
  · subst hi; rw [rsProj_val_apply_self, ← u.2, planarVec_eta]
  · exact rsProj_val_apply_of_ne k k₁ u.1 hi

/-- Retraction identity `(rsProj k k₁) ∘L (rsSubmodule k k₁).subtypeL = id`. -/
@[simp]
theorem rsProj_comp_subtypeL (k : ℕ) (k₁ : Fin k) :
    (rsProj k k₁).comp (rsSubmodule k k₁).subtypeL =
      ContinuousLinearMap.id ℝ (rsSubmodule k k₁) := by
  ext u : 1; exact rsProj_apply_coe k k₁ u

/-- Vanishing characterization of `rsProj`: all bodies $i \ne k_1$ vanish and
$u_{k_1, x} = 0$. -/
theorem rsProj_eq_zero_iff {k : ℕ} {k₁ : Fin k} {u : Fin k → EuclideanSpace ℝ (Fin 2)} :
    rsProj k k₁ u = 0 ↔ (∀ i : Fin k, i ≠ k₁ → u i = 0) ∧ u k₁ 0 = 0 := by
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, ?_⟩, fun ⟨hne, hx⟩ ↦ ?_⟩
  · have hi' := congr_fun (congr_arg Subtype.val h) i
    rwa [rsProj_val_apply_of_ne k k₁ u hi] at hi'
  · simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      (congr_fun (congr_arg Subtype.val h) k₁)
  · refine Subtype.ext (funext fun i ↦ ?_)
    by_cases hi : i = k₁
    · subst hi; rw [rsProj_val_apply_self, hx, planarVec_zero, Submodule.coe_zero, Pi.zero_apply]
    · rw [rsProj_val_apply_of_ne k k₁ u hi, hne i hi, Submodule.coe_zero, Pi.zero_apply]

/-- Reduced residual map $\mathcal{RS}(u) = \mathrm{rsProj}_{k, k_1}(\tilde{R}(u))$ on
`rsSubmodule k k₁`. -/
noncomputable def rsMap {k : ℕ} (m : Fin (k + 1) → ℝ) (k₁ : Fin k)
    (u : rsSubmodule k k₁) : rsSubmodule k k₁ :=
  rsProj k k₁ (ccResidualRed m u.1)

lemma rsMap_def {k : ℕ} (m : Fin (k + 1) → ℝ) (k₁ : Fin k) :
    rsMap m k₁ = fun u : rsSubmodule k k₁ ↦ rsProj k k₁ (ccResidualRed m u.1) := by rfl

@[simp, grind =]
lemma rsMap_apply {k : ℕ} (m : Fin (k + 1) → ℝ) (k₁ : Fin k) (u : rsSubmodule k k₁) :
    rsMap m k₁ u = rsProj k k₁ (ccResidualRed m u.1) := by rfl

/-- Smoothness ($C^r$ for every $r \le \omega$) of `rsMap` wherever the center-of-mass
extension is collision-free. -/
theorem contDiffAt_rsMap {k : ℕ} {r : WithTop ℕ∞} (m : Fin (k + 1) → ℝ) (k₁ : Fin k)
    {u : rsSubmodule k k₁} (hq : IsCollisionFree (comExtend m u.1)) :
    ContDiffAt ℝ r (rsMap m k₁) u :=
  (((rsProj k k₁).contDiff.contDiffAt.comp u.1 (contDiffAt_ccResidualRed m hq)).comp u
    (rsSubmodule k k₁).subtypeL.contDiff.contDiffAt)

lemma differentiableAt_rsMap {k : ℕ} (m : Fin (k + 1) → ℝ) (k₁ : Fin k)
    {u : rsSubmodule k k₁} (hq : IsCollisionFree (comExtend m u.1)) :
    DifferentiableAt ℝ (rsMap m k₁) u :=
  (contDiffAt_rsMap (r := 1) m k₁ hq).differentiableAt one_ne_zero

/-- Explicit Fréchet derivative of `rsMap`: restricting $D\tilde{R}(u)$ to
`rsSubmodule k k₁` (column removal) and projecting via `rsProj k k₁` (row removal). -/
theorem hasFDerivAt_rsMap {k : ℕ} (m : Fin (k + 1) → ℝ) (k₁ : Fin k)
    {u : rsSubmodule k k₁} (hq : IsCollisionFree (comExtend m u.1)) :
    HasFDerivAt (rsMap m k₁)
      ((rsProj k k₁).comp ((fderiv ℝ (ccResidualRed m) u.1).comp (rsSubmodule k k₁).subtypeL))
      u :=
  (((rsProj k k₁).hasFDerivAt.comp u.1
    (differentiableAt_ccResidualRed m hq).hasFDerivAt).comp u
    (rsSubmodule k k₁).subtypeL.hasFDerivAt)

theorem fderiv_rsMap {k : ℕ} (m : Fin (k + 1) → ℝ) (k₁ : Fin k)
    {u : rsSubmodule k k₁} (hq : IsCollisionFree (comExtend m u.1)) :
    fderiv ℝ (rsMap m k₁) u =
      (rsProj k k₁).comp ((fderiv ℝ (ccResidualRed m) u.1).comp (rsSubmodule k k₁).subtypeL) :=
  (hasFDerivAt_rsMap m k₁ hq).fderiv

/-- A planar $(k + 1)$-body configuration $q$ is a **solution of the reduced system $\mathcal{RS}$**
at body $k_1$ if it is collision-free, satisfies the center-of-mass elimination for the last body,
has $q_{k_1, y} = 0$, and satisfies $\tilde{R}_i(q_1, \dots, q_k) = 0$ for $i \ne k_1$ together
with $\tilde{R}_{k_1, x}(q_1, \dots, q_k) = 0$. -/
def IsReducedSystemSol {k : ℕ} (m : Fin (k + 1) → ℝ) (k₁ : Fin k)
    (q : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsCollisionFree q ∧ q (Fin.last k) = comLastBody m (Fin.init q) ∧ q k₁.castSucc 1 = 0 ∧
    (∀ i : Fin k, i ≠ k₁ → ccResidualRed m (Fin.init q) i = 0) ∧
    ccResidualRed m (Fin.init q) k₁ 0 = 0

lemma isReducedSystemSol_def {k : ℕ} (m : Fin (k + 1) → ℝ) (k₁ : Fin k)
    (q : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) :
    IsReducedSystemSol m k₁ q =
      (IsCollisionFree q ∧ q (Fin.last k) = comLastBody m (Fin.init q) ∧ q k₁.castSucc 1 = 0 ∧
        (∀ i : Fin k, i ≠ k₁ → ccResidualRed m (Fin.init q) i = 0) ∧
        ccResidualRed m (Fin.init q) k₁ 0 = 0) := by rfl

@[simp, grind =]
lemma isReducedSystemSol_iff {k : ℕ} {m : Fin (k + 1) → ℝ} {k₁ : Fin k}
    {q : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)} :
    IsReducedSystemSol m k₁ q ↔
      IsCollisionFree q ∧ q (Fin.last k) = comLastBody m (Fin.init q) ∧ q k₁.castSucc 1 = 0 ∧
        (∀ i : Fin k, i ≠ k₁ → ccResidualRed m (Fin.init q) i = 0) ∧
        ccResidualRed m (Fin.init q) k₁ 0 = 0 := by rfl

/-- Equivalence between `IsReducedSystemSol` on `comExtend m u.1` and the zero-locus
equation `rsMap m k₁ u = 0` for `u : rsSubmodule k k₁`. -/
theorem isReducedSystemSol_comExtend_iff {k : ℕ} {m : Fin (k + 1) → ℝ} {k₁ : Fin k}
    (u : rsSubmodule k k₁) :
    IsReducedSystemSol m k₁ (comExtend m u.1) ↔
      IsCollisionFree (comExtend m u.1) ∧ rsMap m k₁ u = 0 := by
  rw [isReducedSystemSol_iff, comExtend_last, init_comExtend, comExtend_castSucc, rsMap_apply,
    rsProj_eq_zero_iff]
  exact ⟨fun ⟨hcf, _, _, hne, hx⟩ ↦ ⟨hcf, hne, hx⟩, fun ⟨hcf, hne, hx⟩ ↦ ⟨hcf, rfl, u.2, hne, hx⟩⟩

/-- Any planar normalized central configuration with $m_{\mathrm{last}} \ne 0$ and $q_{k_1, y} = 0$
solves the reduced system $\mathcal{RS}$. -/
theorem isReducedSystemSol_of_isNormalizedCC {k : ℕ} {m : Fin (k + 1) → ℝ}
    (hm : m (Fin.last k) ≠ 0) {k₁ : Fin k} {q : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)}
    (hq : IsNormalizedCC m q) (hy : q k₁.castSucc 1 = 0) :
    IsReducedSystemSol m k₁ q := by
  have hext := comExtend_init_of_sum_smul_eq_zero hq.sum_smul_eq_zero hm
  have hF0 := (isNormalizedCC_iff_ccVectorField_eq_zero.mp hq).2
  have hR0 : ∀ i : Fin k, ccResidualRed m (Fin.init q) i = 0 := fun i ↦ by
    rw [ccResidualRed_apply_eq_smul_ccVectorFieldRed, ccVectorFieldRed_apply, hext, hF0,
      Pi.zero_apply, smul_zero]
  refine ⟨hq.isCollisionFree, ?_, hy, fun i _ ↦ hR0 i, by rw [hR0 k₁]; rfl⟩
  simpa [comExtend_last] using (congr_fun hext (Fin.last k)).symm

/-- A planar $(k + 1)$-body configuration $q$ is a **non-degenerate solution of $\mathcal{RS}$** at
body $k_1$ if it solves $\mathcal{RS}$ (so $q_{k_1, y} = 0$) and the Jacobian
`fderiv ℝ (rsMap m k₁) ⟨Fin.init q, h⟩` on `rsSubmodule k k₁` is bijective. -/
def IsNonDegenerateRSSol {k : ℕ} (m : Fin (k + 1) → ℝ) (k₁ : Fin k)
    (q : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ h : q k₁.castSucc 1 = 0,
    IsReducedSystemSol m k₁ q ∧ Function.Bijective (fderiv ℝ (rsMap m k₁) ⟨Fin.init q, h⟩)

lemma isNonDegenerateRSSol_def {k : ℕ} (m : Fin (k + 1) → ℝ) (k₁ : Fin k)
    (q : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) :
    IsNonDegenerateRSSol m k₁ q = ∃ h : q k₁.castSucc 1 = 0,
      IsReducedSystemSol m k₁ q ∧
        Function.Bijective (fderiv ℝ (rsMap m k₁) ⟨Fin.init q, h⟩) := by rfl

@[simp, grind =]
lemma isNonDegenerateRSSol_iff {k : ℕ} {m : Fin (k + 1) → ℝ} {k₁ : Fin k}
    {q : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)} :
    IsNonDegenerateRSSol m k₁ q ↔ ∃ h : q k₁.castSucc 1 = 0,
      IsReducedSystemSol m k₁ q ∧
        Function.Bijective (fderiv ℝ (rsMap m k₁) ⟨Fin.init q, h⟩) := by rfl

lemma IsNonDegenerateRSSol.isReducedSystemSol {k : ℕ} {m : Fin (k + 1) → ℝ} {k₁ : Fin k}
    {q : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)} (hq : IsNonDegenerateRSSol m k₁ q) :
    IsReducedSystemSol m k₁ q := hq.choose_spec.1

/-- Rank characterization of `IsNonDegenerateRSSol`: bijectivity of the endomorphism
`fderiv ℝ (rsMap m k₁) ⟨Fin.init q, h⟩` is equivalent to full rank $2k - 1$. -/
theorem isNonDegenerateRSSol_iff_finrank {k : ℕ} {m : Fin (k + 1) → ℝ} {k₁ : Fin k}
    {q : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)} :
    IsNonDegenerateRSSol m k₁ q ↔
      ∃ h : q k₁.castSucc 1 = 0,
        IsReducedSystemSol m k₁ q ∧
          Module.finrank ℝ
            (LinearMap.range (fderiv ℝ (rsMap m k₁) ⟨Fin.init q, h⟩).toLinearMap) =
              2 * k - 1 := by
  rw [isNonDegenerateRSSol_iff]
  refine exists_congr fun h ↦ and_congr_right fun _ ↦ ?_
  let L := (fderiv ℝ (rsMap m k₁) ⟨Fin.init q, h⟩).toLinearMap
  change Function.Bijective L ↔ Module.finrank ℝ (LinearMap.range L) = 2 * k - 1
  rw [← finrank_rsSubmodule k k₁]
  refine ⟨fun hbij ↦ by rw [LinearMap.range_eq_top.mpr hbij.2, finrank_top], fun hfin ↦ ?_⟩
  have hsurj : Function.Surjective L :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hfin)
  exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩

end ReducedSystem

/-! ### Equivalence between normalized non-degenerate CCs and the reduced system -/

section EquivalenceTheorems

/-- **Recovery of the full normalized CC equations from the reduced equations without
$y_{k_1} = 0$**: for positive masses, if $q$ is collision-free, satisfies the center-of-mass
equation for the last body, satisfies $\tilde{R}_i = 0$ for $i \ne k_1$ and
$\tilde{R}_{k_1, x} = 0$, and has $q_{k_1, x} \ne q_{\mathrm{last}, x}$, then $q$ is a normalized
central configuration. -/
theorem isNormalizedCC_of_reduced_without_y_zero {k : ℕ} {m : Fin (k + 1) → ℝ}
    (hm : ∀ i, 0 < m i) {k₁ : Fin k} {q : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)}
    (hcf : IsCollisionFree q) (hlast : q (Fin.last k) = comLastBody m (Fin.init q))
    (hred_ne : ∀ i : Fin k, i ≠ k₁ → ccResidualRed m (Fin.init q) i = 0)
    (hred_x : ccResidualRed m (Fin.init q) k₁ 0 = 0)
    (hx_ne : q k₁.castSucc 0 ≠ q (Fin.last k) 0) :
    IsNormalizedCC m q := by
  refine (isNormalizedCC_iff_comReduced hm).mpr ⟨hlast, hcf, ?_⟩
  have hwedge := sum_planarWedge_sub_comLastBody_ccResidualRed (hm (Fin.last k)).ne' (Fin.init q)
  rw [Finset.sum_eq_single k₁] at hwedge
  · rw [← hlast, show Fin.init q k₁ = q k₁.castSucc from rfl, planarWedge_def, PiLp.sub_apply,
      hred_x, mul_zero, sub_zero] at hwedge
    have hy0 : ccResidualRed m (Fin.init q) k₁ 1 = 0 :=
      (mul_eq_zero.mp hwedge).resolve_left (sub_ne_zero.mpr hx_ne)
    have hR0 : ∀ i : Fin k, ccResidualRed m (Fin.init q) i = 0 := fun i ↦ by
      by_cases hi : i = k₁
      · subst hi; exact PiLp.ext (Fin.forall_fin_two.mpr ⟨hred_x, hy0⟩)
      · exact hred_ne i hi
    funext i
    have hsmul := hR0 i
    rw [ccResidualRed_apply_eq_smul_ccVectorFieldRed] at hsmul
    exact (smul_eq_zero.mp hsmul).resolve_left (hm i.castSucc).ne'
  · intro i _ hi; rw [hred_ne i hi, planarWedge_zero_right]
  · intro hmem; exact absurd (Finset.mem_univ k₁) hmem

/-- **Recovery of normalized central configurations from $\mathcal{RS}$**: any solution $q$ of
$\mathcal{RS}$ with positive masses and $q_{k_1, x} \ne q_{\mathrm{last}, x}$ is a normalized
central configuration. -/
theorem isNormalizedCC_of_isReducedSystemSol {k : ℕ} {m : Fin (k + 1) → ℝ} (hm : ∀ i, 0 < m i)
    {k₁ : Fin k} {q : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)}
    (hq : IsReducedSystemSol m k₁ q) (hx_ne : q k₁.castSucc 0 ≠ q (Fin.last k) 0) :
    IsNormalizedCC m q :=
  isNormalizedCC_of_reduced_without_y_zero hm hq.1 hq.2.1 hq.2.2.2.1 hq.2.2.2.2 hx_ne

/-- Linearized reduced angular-momentum relation at an equilibrium of $\tilde{R}$: when
$m_{\mathrm{last}} \ne 0$, `comExtend m q'` is collision-free, and $\tilde{R}(q') = 0$, every
tangent vector $v$ satisfies
$\sum_{i=1}^k (q'_i - q_{\mathrm{last}}(q')) \wedge (D\tilde{R}(q')v)_i = 0$. -/
theorem sum_planarWedge_fderiv_ccResidualRed_eq_zero {k : ℕ} {m : Fin (k + 1) → ℝ}
    (hm : m (Fin.last k) ≠ 0) {q' : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hq' : IsCollisionFree (comExtend m q')) (hR0 : ccResidualRed m q' = 0)
    (v : Fin k → EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin k, planarWedge (q' i - comLastBody m q') (fderiv ℝ (ccResidualRed m) q' v i) = 0 := by
  let γ : ℝ → Fin k → EuclideanSpace ℝ (Fin 2) := fun t ↦ q' + t • v
  have hγ0 : γ 0 = q' := by simp [γ]
  have hγ_deriv : HasDerivAt γ v 0 :=
    ((hasDerivAt_const (0 : ℝ) q').add ((hasDerivAt_id (0 : ℝ)).smul_const v)).congr_deriv (by simp)
  have hR_deriv : HasDerivAt (ccResidualRed m ∘ γ) (fderiv ℝ (ccResidualRed m) q' v) 0 := by
    have hdf : HasFDerivAt (ccResidualRed m) (fderiv ℝ (ccResidualRed m) q') (γ 0) := by
      rw [hγ0]; exact (differentiableAt_ccResidualRed m hq').hasFDerivAt
    exact hdf.comp_hasDerivAt 0 hγ_deriv
  have hR_comp : ∀ (i : Fin k) (c : Fin 2),
      HasDerivAt (fun t ↦ ccResidualRed m (γ t) i c)
        (fderiv ℝ (ccResidualRed m) q' v i c) 0 := fun i c ↦
    ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) c).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ _) i)).hasFDerivAt.comp_hasDerivAt
        0 hR_deriv
  have hpos_comp : ∀ (i : Fin k) (c : Fin 2),
      HasDerivAt (fun t : ℝ ↦ (γ t i - comLastBody m (γ t)) c)
        ((v i - comLastBody m v) c) 0 := fun i c ↦ by
    have hlin : (fun t : ℝ ↦ (γ t i - comLastBody m (γ t)) c) =
        fun t ↦ (q' i - comLastBody m q') c + t * (v i - comLastBody m v) c := by
      funext t; simp only [γ, comLastBody_add, comLastBody_smul, Pi.add_apply, Pi.smul_apply]
      rw [show q' i + t • v i - (comLastBody m q' + t • comLastBody m v) =
        (q' i - comLastBody m q') + t • (v i - comLastBody m v) by module,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hlin]
    exact ((hasDerivAt_const (0 : ℝ) ((q' i - comLastBody m q') c)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const ((v i - comLastBody m v) c))).congr_deriv (by ring)
  have hterm : ∀ i : Fin k,
      HasDerivAt (fun t ↦ planarWedge (γ t i - comLastBody m (γ t)) (ccResidualRed m (γ t) i))
        (planarWedge (q' i - comLastBody m q') (fderiv ℝ (ccResidualRed m) q' v i)) 0 := fun i ↦ by
    have hR0_i : ∀ c : Fin 2, ccResidualRed m (γ 0) i c = 0 := fun c ↦ by rw [hγ0, hR0]; rfl
    simp_rw [planarWedge_def]
    exact (((hpos_comp i 0).mul (hR_comp i 1)).congr_deriv (by rw [hR0_i 1, hγ0]; ring)).sub
      (((hpos_comp i 1).mul (hR_comp i 0)).congr_deriv (by rw [hR0_i 0, hγ0]; ring))
  have hsum_deriv := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
  rw [show (fun t ↦ ∑ i : Fin k,
      planarWedge (γ t i - comLastBody m (γ t)) (ccResidualRed m (γ t) i)) = fun _ ↦ 0 from
    funext fun t ↦ sum_planarWedge_sub_comLastBody_ccResidualRed hm (γ t)] at hsum_deriv
  exact hsum_deriv.unique (hasDerivAt_const 0 0)

/-- **Aligned non-degeneracy transfer from full CC to $\mathcal{RS}$**: if $q$ is a planar
non-degenerate normalized central configuration with positive masses satisfying
$q_{k_1, y} = 0$, $q_{k_1, x} \ne 0$, and $q_{k_1, x} \ne q_{\mathrm{last}, x}$, then $q$ is a
non-degenerate solution of $\mathcal{RS}$ at $k_1$. -/
theorem isNonDegenerateRSSol_of_isNonDegenerateCC_aligned {k : ℕ} {m : Fin (k + 1) → ℝ}
    (hm : ∀ i, 0 < m i) {k₁ : Fin k} {q : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)}
    (hq : IsNonDegenerateCC m q) (hy : q k₁.castSucc 1 = 0)
    (hx0 : q k₁.castSucc 0 ≠ 0) (hx_ne : q k₁.castSucc 0 ≠ q (Fin.last k) 0) :
    IsNonDegenerateRSSol m k₁ q := by
  have hlast_ne : m (Fin.last k) ≠ 0 := (hm (Fin.last k)).ne'
  refine isNonDegenerateRSSol_iff_finrank.mpr
    ⟨hy, isReducedSystemSol_of_isNormalizedCC hlast_ne hq.isNormalizedCC hy, ?_⟩
  have hext := comExtend_init_of_sum_smul_eq_zero hq.isNormalizedCC.sum_smul_eq_zero hlast_ne
  have hcf_ext : IsCollisionFree (comExtend m (Fin.init q)) :=
    hext.symm ▸ hq.isNormalizedCC.isCollisionFree
  let J := fderiv ℝ (ccResidualRed m) (Fin.init q)
  have hrank_J : Module.finrank ℝ (LinearMap.range J.toLinearMap) = 2 * k - 1 := by
    have h1 := (isNonDegenerateCC_planar_iff.mp hq).2
    rw [rank_fderiv_ccVectorField_eq_add hm hq.isNormalizedCC,
      ← rank_fderiv_ccResidualRed_eq hm (Fin.init q)] at h1
    change Module.finrank ℝ (LinearMap.range J.toLinearMap) + 2 + 1 = 2 * (k + 1) at h1
    have hk_pos : 0 < k := k₁.pos
    omega
  let ξ : Fin k → EuclideanSpace ℝ (Fin 2) := fun i ↦ planarJ (q i.castSucc)
  have hJξ : J ξ = 0 := fderiv_ccResidualRed_init_planarJ_eq_zero hlast_ne hq.isNormalizedCC
  have hξ_y : ξ k₁ 1 ≠ 0 := by simpa [ξ] using hx0
  have hcol : LinearMap.range (J.comp (rsSubmodule k k₁).subtypeL).toLinearMap =
      LinearMap.range J.toLinearMap := by
    refine le_antisymm (LinearMap.range_comp_le_range _ _) ?_
    rintro _ ⟨v, rfl⟩
    let c : ℝ := v k₁ 1 / ξ k₁ 1
    have hw_mem : v - c • ξ ∈ rsSubmodule k k₁ := by
      rw [mem_rsSubmodule_iff, Pi.sub_apply, PiLp.sub_apply, Pi.smul_apply, PiLp.smul_apply,
        smul_eq_mul]
      dsimp only [c]; rw [div_mul_cancel₀ _ hξ_y, sub_self]
    exact ⟨⟨v - c • ξ, hw_mem⟩, by
      change J (v - c • ξ) = J v; rw [map_sub, map_smul, hJξ, smul_zero, sub_zero]⟩
  have hF0 := (isNormalizedCC_iff_ccVectorField_eq_zero.mp hq.isNormalizedCC).2
  have hR0 : ccResidualRed m (Fin.init q) = 0 := funext fun i ↦ by
    rw [ccResidualRed_apply_eq_smul_ccVectorFieldRed, ccVectorFieldRed_apply, hext, hF0,
      Pi.zero_apply, smul_zero, Pi.zero_apply]
  have hlast_eq : comLastBody m (Fin.init q) = q (Fin.last k) := by
    simpa [comExtend_last] using congr_fun hext (Fin.last k)
  have hinj_proj : Function.Injective
      ((rsProj k k₁).toLinearMap.domRestrict (LinearMap.range J.toLinearMap)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨_, v, rfl⟩ hz_ker
    have hz_proj : rsProj k k₁ (J v) = 0 := hz_ker
    obtain ⟨hz_ne, hz_x⟩ := rsProj_eq_zero_iff.mp hz_proj
    have hwedge := sum_planarWedge_fderiv_ccResidualRed_eq_zero hlast_ne hcf_ext hR0 v
    rw [Finset.sum_eq_single k₁] at hwedge
    · change planarWedge (Fin.init q k₁ - comLastBody m (Fin.init q)) (J v k₁) = 0 at hwedge
      rw [hlast_eq, show Fin.init q k₁ = q k₁.castSucc from rfl, planarWedge_def, PiLp.sub_apply,
        hz_x, mul_zero, sub_zero] at hwedge
      have hz_y : J v k₁ 1 = 0 := (mul_eq_zero.mp hwedge).resolve_left (sub_ne_zero.mpr hx_ne)
      refine Subtype.ext (funext fun i ↦ ?_)
      by_cases hi : i = k₁
      · subst hi; exact PiLp.ext (Fin.forall_fin_two.mpr ⟨hz_x, hz_y⟩)
      · exact hz_ne i hi
    · intro i _ hi
      change planarWedge _ (J v i) = 0
      rw [hz_ne i hi, planarWedge_zero_right]
    · intro hmem; exact absurd (Finset.mem_univ k₁) hmem
  rw [fderiv_rsMap m k₁ hcf_ext]
  have hrange_rs : LinearMap.range
      ((rsProj k k₁).comp (J.comp (rsSubmodule k k₁).subtypeL)).toLinearMap =
      LinearMap.range ((rsProj k k₁).toLinearMap.domRestrict (LinearMap.range J.toLinearMap)) := by
    change LinearMap.range
        ((rsProj k k₁).toLinearMap.comp (J.comp (rsSubmodule k k₁).subtypeL).toLinearMap) = _
    rw [LinearMap.range_comp, hcol, LinearMap.range_domRestrict]
  rw [hrange_rs, LinearMap.finrank_range_of_inj hinj_proj, hrank_J]

/-- **Existence of rotational frame and body permutation yielding a non-degenerate $\mathcal{RS}$
solution** on `Fin (k + 2)` (pinned at body `Fin.last k`): every planar non-degenerate normalized
central configuration with positive masses becomes, after a planar rotation and a permutation of
bodies, a non-degenerate solution of $\mathcal{RS}$ with $x_{k_1} \ne x_{\mathrm{last}}$ and
$x_{k_1} \ne 0$. -/
theorem exists_rot_perm_isNonDegenerateRSSol_succ {k : ℕ} {m : Fin (k + 2) → ℝ}
    (hm : ∀ i, 0 < m i) {q : Fin (k + 2) → EuclideanSpace ℝ (Fin 2)}
    (hq : IsNonDegenerateCC m q) :
    ∃ (θ : ℝ) (σ : Equiv.Perm (Fin (k + 2))),
      let q' := fun i ↦ planarRot θ (q (σ i))
      IsNonDegenerateRSSol (m ∘ σ) (Fin.last k) q' ∧
        q' (Fin.last k).castSucc 0 ≠ q' (Fin.last (k + 1)) 0 ∧
        q' (Fin.last k).castSucc 0 ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (k + 2), q i₀ ≠ 0 := by
    by_contra h; push Not at h
    exact hq.isNormalizedCC.isCollisionFree.ne (by simp : (0 : Fin (k + 2)) ≠ 1)
      ((h 0).trans (h 1).symm)
  obtain ⟨θ, hθ⟩ := exists_planarRot_eq_planarVec_norm (q i₀)
  let qθ : Fin (k + 2) → EuclideanSpace ℝ (Fin 2) := fun i ↦ planarRot θ (q i)
  have hqθ : IsNonDegenerateCC m qθ := (isNonDegenerateCC_planarRot_iff θ).mpr hq
  have hi₀_y : qθ i₀ 1 = 0 := by
    simpa [qθ] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hθ
  have hi₀_x : qθ i₀ 0 ≠ 0 := by
    have hx_eq : qθ i₀ 0 = ‖q i₀‖ := by
      simpa [qθ] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hθ
    rw [hx_eq]; exact norm_ne_zero_iff.mpr hi₀
  have hex_j₀ : ∃ j₀ : Fin (k + 2), qθ j₀ 0 ≠ qθ i₀ 0 := by
    by_contra hall; push Not at hall
    have hsum0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      hqθ.isNormalizedCC.sum_smul_eq_zero
    have hsum_calc : (∑ j : Fin (k + 2), m j • qθ j) 0 = totalMass m * qθ i₀ 0 := by
      let proj0 := PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0
      change proj0 (∑ j : Fin (k + 2), m j • qθ j) = totalMass m * qθ i₀ 0
      rw [map_sum]
      simp only [proj0, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, hall, ← Finset.sum_mul,
        ← totalMass_def]
    rw [hsum_calc, PiLp.zero_apply] at hsum0
    exact mul_ne_zero (totalMass_ne_zero (by positivity) hm) hi₀_x hsum0
  obtain ⟨j₀, hj₀⟩ := hex_j₀
  have hij₀ : i₀ ≠ j₀ := fun h ↦ hj₀ (h ▸ rfl)
  let a : Fin (k + 2) := (Fin.last k).castSucc
  let b : Fin (k + 2) := Fin.last (k + 1)
  have hab : a ≠ b := Fin.castSucc_ne_last (Fin.last k)
  let σ₁ : Equiv.Perm (Fin (k + 2)) := Equiv.swap b j₀
  let i₁ : Fin (k + 2) := σ₁.symm i₀
  have hi₁_ne_b : i₁ ≠ b := fun h ↦
    hij₀ (by simpa only [i₁, σ₁, Equiv.apply_symm_apply, Equiv.swap_apply_left] using
      congr_arg σ₁ h)
  let σ : Equiv.Perm (Fin (k + 2)) := (Equiv.swap a i₁).trans σ₁
  have hσ_a : σ a = i₀ := by simp [σ, i₁]
  have hσ_b : σ b = j₀ := by simp [σ, σ₁, Equiv.swap_apply_of_ne_of_ne hab.symm hi₁_ne_b.symm]
  let q' : Fin (k + 2) → EuclideanSpace ℝ (Fin 2) := qθ ∘ σ
  have hq'_y : q' a 1 = 0 := by simpa [q', hσ_a] using hi₀_y
  have hq'_x0 : q' a 0 ≠ 0 := by simpa [q', hσ_a] using hi₀_x
  have hq'_xne : q' a 0 ≠ q' b 0 := by simpa [q', hσ_a, hσ_b] using hj₀.symm
  exact ⟨θ, σ, isNonDegenerateRSSol_of_isNonDegenerateCC_aligned (fun i ↦ hm (σ i))
    ((isNonDegenerateCC_comp_equiv_iff σ).mpr hqθ) hq'_y hq'_x0 hq'_xne, hq'_xne, hq'_x0⟩

/-- **Existence of rotational frame and body permutation yielding a non-degenerate $\mathcal{RS}$
solution** on `Fin (k + 1)`: for any planar non-degenerate normalized central configuration $q$ with
positive masses, $k \ge 1$ holds automatically and there exist an angle $\theta$, a body permutation
$\sigma$, and a pinned index $k_1 : \mathrm{Fin}\, k$ making $i \mapsto O(\theta) q_{\sigma(i)}$ a
non-degenerate solution of $\mathcal{RS}$. -/
theorem exists_rot_perm_isNonDegenerateRSSol_of_isNonDegenerateCC {k : ℕ}
    {m : Fin (k + 1) → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)} (hq : IsNonDegenerateCC m q) :
    ∃ (θ : ℝ) (σ : Equiv.Perm (Fin (k + 1))) (k₁ : Fin k),
      let q' := fun i ↦ planarRot θ (q (σ i))
      IsNonDegenerateRSSol (m ∘ σ) k₁ q' ∧
        q' k₁.castSucc 0 ≠ q' (Fin.last k) 0 ∧
        q' k₁.castSucc 0 ≠ 0 := by
  have hk2 : 2 ≤ k + 1 := two_le_of_isNonDegenerateCC_planar hq
  rcases k with _ | k'
  · omega
  · obtain ⟨θ, σ, hrs, hx_ne, hx0⟩ := exists_rot_perm_isNonDegenerateRSSol_succ hm hq
    exact ⟨θ, σ, Fin.last k', hrs, hx_ne, hx0⟩

/-- **Degeneracy of $\mathcal{RS}$ when $x_{k_1} = x_{\mathrm{last}}$**: no planar normalized
central configuration $q$ with positive masses and $q_{k_1, x} = q_{\mathrm{last}, x}$ can be a
non-degenerate solution of $\mathcal{RS}$. -/
theorem not_isNonDegenerateRSSol_of_eq_x {k : ℕ} {m : Fin (k + 1) → ℝ} (hm : ∀ i, 0 < m i)
    {k₁ : Fin k} {q : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)}
    (hq : IsNormalizedCC m q) (hx_eq : q k₁.castSucc 0 = q (Fin.last k) 0) :
    ¬ IsNonDegenerateRSSol m k₁ q := by
  rintro ⟨hy', _, hbij⟩
  have hlast_ne : m (Fin.last k) ≠ 0 := (hm (Fin.last k)).ne'
  have hext := comExtend_init_of_sum_smul_eq_zero hq.sum_smul_eq_zero hlast_ne
  have hcf_ext : IsCollisionFree (comExtend m (Fin.init q)) := hext.symm ▸ hq.isCollisionFree
  have hlast_eq : comLastBody m (Fin.init q) = q (Fin.last k) := by
    simpa [comExtend_last] using congr_fun hext (Fin.last k)
  have hF0 := (isNormalizedCC_iff_ccVectorField_eq_zero.mp hq).2
  have hR0 : ccResidualRed m (Fin.init q) = 0 := funext fun i ↦ by
    rw [ccResidualRed_apply_eq_smul_ccVectorFieldRed, ccVectorFieldRed_apply, hext, hF0,
      Pi.zero_apply, smul_zero, Pi.zero_apply]
  let Λ : rsSubmodule k k₁ → ℝ := fun z ↦
    ∑ i : Fin k, planarWedge (q i.castSucc - q (Fin.last k)) (z.1 i)
  have hΛ_proj : ∀ w : Fin k → EuclideanSpace ℝ (Fin 2),
      Λ (rsProj k k₁ w) = ∑ i : Fin k, planarWedge (q i.castSucc - q (Fin.last k)) (w i) := by
    intro w
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = k₁
    · subst hi
      rw [rsProj_val_apply_self, planarWedge_def, planarWedge_def, PiLp.sub_apply, PiLp.sub_apply,
        hx_eq, sub_self, planarVec_apply_zero, planarVec_apply_one]; ring
    · rw [rsProj_val_apply_of_ne k k₁ w hi]
  have hΛ_range : ∀ u : rsSubmodule k k₁,
      Λ (fderiv ℝ (rsMap m k₁) ⟨Fin.init q, hy'⟩ u) = 0 := fun u ↦ by
    rw [fderiv_rsMap m k₁ hcf_ext, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hΛ_proj]
    have hw := sum_planarWedge_fderiv_ccResidualRed_eq_zero hlast_ne hcf_ext hR0 u.1
    rwa [hlast_eq] at hw
  let z₀ : rsSubmodule k k₁ := ⟨Pi.single k₁ (planarVec 1 0), by simp⟩
  obtain ⟨u, hu⟩ := hbij.2 z₀
  have hΛ_z₀ : Λ z₀ = 0 := by rw [← hu]; exact hΛ_range u
  have hΛ_calc : Λ z₀ = -(q k₁.castSucc 1 - q (Fin.last k) 1) := by
    dsimp only [Λ, z₀]
    rw [Finset.sum_eq_single k₁]
    · simp [planarWedge_def]
    · intro i _ hi; simp [hi]
    · intro hmem; exact absurd (Finset.mem_univ k₁) hmem
  rw [hΛ_calc, neg_eq_zero, sub_eq_zero] at hΛ_z₀
  exact hq.isCollisionFree.ne (Fin.castSucc_ne_last k₁)
    (PiLp.ext (Fin.forall_fin_two.mpr ⟨hx_eq, hΛ_z₀⟩))

/-- Any planar normalized central configuration with positive masses satisfying $q_{k_1, y} = 0$ and
$q_{k_1, x} = q_{\mathrm{last}, x}$ is a degenerate solution of $\mathcal{RS}$ (solves
$\mathcal{RS}$ yet fails `IsNonDegenerateRSSol`). -/
theorem isReducedSystemSol_and_not_isNonDegenerateRSSol_of_eq_x {k : ℕ}
    {m : Fin (k + 1) → ℝ} (hm : ∀ i, 0 < m i) {k₁ : Fin k}
    {q : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)} (hq : IsNormalizedCC m q)
    (hy : q k₁.castSucc 1 = 0) (hx_eq : q k₁.castSucc 0 = q (Fin.last k) 0) :
    IsReducedSystemSol m k₁ q ∧ ¬ IsNonDegenerateRSSol m k₁ q :=
  ⟨isReducedSystemSol_of_isNormalizedCC (hm (Fin.last k)).ne' hq hy,
    not_isNonDegenerateRSSol_of_eq_x hm hq hx_eq⟩

/-- **Non-degeneracy transfer from $\mathcal{RS}$ to full normalized CCs**: any non-degenerate
solution $q$ of $\mathcal{RS}$ with positive masses and $q_{k_1, x} \ne q_{\mathrm{last}, x}$ is a
non-degenerate normalized central configuration. -/
theorem isNonDegenerateCC_of_isNonDegenerateRSSol {k : ℕ} {m : Fin (k + 1) → ℝ}
    (hm : ∀ i, 0 < m i) {k₁ : Fin k} {q : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)}
    (hrs : IsNonDegenerateRSSol m k₁ q) (hx_ne : q k₁.castSucc 0 ≠ q (Fin.last k) 0) :
    IsNonDegenerateCC m q := by
  obtain ⟨hy, hsol, hfin_rs⟩ := isNonDegenerateRSSol_iff_finrank.mp hrs
  have hq : IsNormalizedCC m q := isNormalizedCC_of_isReducedSystemSol hm hsol hx_ne
  refine isNonDegenerateCC_planar_iff.mpr ⟨hq, ?_⟩
  have hlast_ne : m (Fin.last k) ≠ 0 := (hm (Fin.last k)).ne'
  have hext := comExtend_init_of_sum_smul_eq_zero hq.sum_smul_eq_zero hlast_ne
  have hcf_ext : IsCollisionFree (comExtend m (Fin.init q)) := hext.symm ▸ hq.isCollisionFree
  let J := fderiv ℝ (ccResidualRed m) (Fin.init q)
  have hsub : LinearMap.range (fderiv ℝ (rsMap m k₁) ⟨Fin.init q, hy⟩).toLinearMap ≤
      Submodule.map (rsProj k k₁).toLinearMap (LinearMap.range J.toLinearMap) := by
    rw [fderiv_rsMap m k₁ hcf_ext]
    change LinearMap.range
        ((rsProj k k₁).toLinearMap.comp (J.comp (rsSubmodule k k₁).subtypeL).toLinearMap) ≤ _
    rw [LinearMap.range_comp]; exact Submodule.map_mono (LinearMap.range_comp_le_range _ _)
  have hge : 2 * k - 1 ≤ Module.finrank ℝ (LinearMap.range J.toLinearMap) :=
    hfin_rs.symm.trans_le ((Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _))
  have hk_pos : 0 < k := k₁.pos
  have hle_full := finrank_range_fderiv_ccVectorField_planar_add_one_le (by omega) hq
  rw [rank_fderiv_ccVectorField_eq_add hm hq,
    ← rank_fderiv_ccResidualRed_eq hm (Fin.init q)] at hle_full ⊢
  change Module.finrank ℝ (LinearMap.range J.toLinearMap) + 2 + 1 ≤ 2 * (k + 1) at hle_full
  change Module.finrank ℝ (LinearMap.range J.toLinearMap) + 2 + 1 = 2 * (k + 1)
  omega

end EquivalenceTheorems

/-! ### Concrete two-body and Euler three-body benchmarks -/

section ConcreteBenchmarks

private noncomputable def rsFinOneCLE : rsSubmodule 1 0 ≃L[ℝ] ℝ where
  toFun u := u.1 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := by simp
  invFun x := ⟨fun _ ↦ planarVec x 0, by simp⟩
  left_inv u := Subtype.ext (funext (Fin.forall_fin_one.mpr (by
    dsimp only; rw [← u.2, planarVec_eta])))
  right_inv x := by simp
  continuous_toFun := (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0).continuous.comp
    ((continuous_apply 0).comp continuous_subtype_val)
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun _ ↦ by
    rw [show (fun x : ℝ ↦ planarVec x 0) = fun x ↦ x • planarVec 1 0 from
      funext fun x ↦ by ext c; fin_cases c <;> simp]
    exact continuous_id.smul continuous_const) fun _ ↦ by simp

private lemma erase_zero_fin2' : Finset.univ.erase (0 : Fin 2) = {1} := by
  ext i; fin_cases i <;> simp

/-- **Two-body primary configuration is a non-degenerate solution of $\mathcal{RS}$**: the
equal-mass primary configuration $q_1 = (-1/2, 0)$, $q_2 = (1/2, 0)$ with $m = (1/2, 1/2)$ is a
non-degenerate solution of the reduced system $\mathcal{RS}$ at $k_1 = 0$. -/
theorem isNonDegenerateRSSol_twoBodyPrimaryConfig :
    IsNonDegenerateRSSol twoBodyEqualMass 0 twoBodyPrimaryConfig := by
  have hy : twoBodyPrimaryConfig (0 : Fin 1).castSucc 1 = 0 := by simp
  refine ⟨hy, isReducedSystemSol_of_isNormalizedCC (twoBodyEqualMass_pos (Fin.last 1)).ne'
    isNormalizedCC_twoBodyPrimaryConfig hy, ?_⟩
  let u₀ : rsSubmodule 1 0 := ⟨Fin.init twoBodyPrimaryConfig, hy⟩
  let g : ℝ → ℝ := fun x ↦ (1 / 2) * x + (1 / 16) * (x ^ 2)⁻¹
  have hg_eq : ∀ x : ℝ, x < 0 →
      rsFinOneCLE (rsMap twoBodyEqualMass 0 (rsFinOneCLE.symm x)) = g x := by
    intro x hx
    let u' : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ planarVec x 0
    have hlast : comLastBody twoBodyEqualMass u' = planarVec (-x) 0 := by
      rw [comLastBody_def, Fin.sum_univ_one]; ext c; fin_cases c <;> simp [u']
    have hext0 : comExtend twoBodyEqualMass u' 0 = planarVec x 0 :=
      comExtend_castSucc twoBodyEqualMass u' 0
    have hext1 : comExtend twoBodyEqualMass u' 1 = planarVec (-x) 0 := by
      simpa using (comExtend_last twoBodyEqualMass u').trans hlast
    have hnorm : ‖comExtend twoBodyEqualMass u' 0 - comExtend twoBodyEqualMass u' 1‖ = -2 * x := by
      rw [hext0, hext1, planarVec_sub, show x - -x = -(-2 * x) by ring, norm_planarVec,
        show (-(-2 * x)) ^ 2 + (0 - 0 : ℝ) ^ 2 = (-2 * x) ^ 2 by ring]
      exact Real.sqrt_sq (by linarith)
    change (rsProj 1 0 (ccResidualRed twoBodyEqualMass u')).1 0 0 = g x
    rw [rsProj_val_apply_self, planarVec_apply_zero,
      ccResidualRed_apply_eq_smul_ccVectorFieldRed, ccVectorFieldRed_apply,
      show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl, ccVectorField_apply, newtonianGrad_apply,
      erase_zero_fin2', Finset.sum_singleton, hnorm, hext0, hext1, twoBodyEqualMass_apply,
      twoBodyEqualMass_apply, planarVec_sub, planarVec_smul, planarVec_add, planarVec_smul,
      planarVec_apply_zero]
    dsimp only [g]; field_simp [hx.ne]; ring
  have hg_deriv : HasDerivAt g (3 / 2) (-1 / 2) :=
    (((hasDerivAt_id (-1 / 2)).const_mul (1 / 2)).add
      (((hasDerivAt_pow 2 (-1 / 2)).inv (by norm_num)).const_mul (1 / 16))).congr_deriv
        (by norm_num)
  have hcomp_deriv : HasDerivAt
      (rsFinOneCLE ∘ rsMap twoBodyEqualMass 0 ∘ rsFinOneCLE.symm) (3 / 2) (-1 / 2) :=
    hg_deriv.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)) hg_eq)
  have hu₀_symm : rsFinOneCLE.symm (-1 / 2) = u₀ := rsFinOneCLE.injective (by
    rw [rsFinOneCLE.apply_symm_apply]; change (-1 / 2 : ℝ) = twoBodyPrimaryConfig 0 0; simp)
  let G := fderiv ℝ (rsFinOneCLE ∘ rsMap twoBodyEqualMass 0 ∘ rsFinOneCLE.symm) (-1 / 2)
  have hG_conj : G = (rsFinOneCLE : rsSubmodule 1 0 →L[ℝ] ℝ).comp
      ((fderiv ℝ (rsMap twoBodyEqualMass 0) u₀).comp
        (rsFinOneCLE.symm : ℝ →L[ℝ] rsSubmodule 1 0)) := by
    change fderiv ℝ ((rsFinOneCLE ∘ rsMap twoBodyEqualMass 0) ∘ rsFinOneCLE.symm) (-1 / 2) = _
    rw [rsFinOneCLE.symm.comp_right_fderiv, rsFinOneCLE.comp_fderiv, hu₀_symm,
      ContinuousLinearMap.comp_assoc]
  have hG_one : G 1 = 3 / 2 := by
    simpa only [G, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hcomp_deriv.hasFDerivAt.fderiv
  have hG_bij : Function.Bijective G := by
    have hG_eq : ∀ t : ℝ, G t = (3 / 2) * t := fun t ↦ by
      simpa [hG_one, mul_comm] using G.map_smul t (1 : ℝ)
    exact Function.bijective_iff_has_inverse.mpr
      ⟨fun s ↦ (2 / 3) * s, fun t ↦ by dsimp only; rw [hG_eq]; ring,
        fun s ↦ by dsimp only; rw [hG_eq]; ring⟩
  have hF_eq : (fderiv ℝ (rsMap twoBodyEqualMass 0) u₀ : rsSubmodule 1 0 → rsSubmodule 1 0) =
      rsFinOneCLE.symm ∘ G ∘ rsFinOneCLE := by funext v; simp [hG_conj]
  rw [hF_eq]; exact rsFinOneCLE.symm.bijective.comp (hG_bij.comp rsFinOneCLE.bijective)

/-- **Two-body primary configuration is a non-degenerate normalized central configuration**:
`twoBodyPrimaryConfig` with `twoBodyEqualMass` satisfies `IsNonDegenerateCC`. -/
theorem isNonDegenerateCC_twoBodyPrimaryConfig :
    IsNonDegenerateCC twoBodyEqualMass twoBodyPrimaryConfig :=
  isNonDegenerateCC_of_isNonDegenerateRSSol twoBodyEqualMass_pos
    isNonDegenerateRSSol_twoBodyPrimaryConfig (by simp; norm_num)

/-- Equal three-body mass vector $m = (4/5, 4/5, 4/5)$ normalizing the unit-spacing Euler collinear
central configuration. -/
noncomputable def eulerThreeBodyEqualMass : Fin 3 → ℝ := fun _ ↦ 4 / 5

@[simp, grind =]
lemma eulerThreeBodyEqualMass_apply (i : Fin 3) : eulerThreeBodyEqualMass i = 4 / 5 := by rfl

lemma eulerThreeBodyEqualMass_pos (i : Fin 3) : 0 < eulerThreeBodyEqualMass i := by norm_num

/-- Symmetric vertical Euler collinear three-body configuration $((0, -1), (0, 0), (0, 1))$. -/
noncomputable def eulerVerticalThreeBodyConfig : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![planarVec 0 (-1), planarVec 0 0, planarVec 0 1]

@[simp, grind =]
lemma eulerVerticalThreeBodyConfig_zero : eulerVerticalThreeBodyConfig 0 = planarVec 0 (-1) := by
  rfl

@[simp, grind =]
lemma eulerVerticalThreeBodyConfig_one : eulerVerticalThreeBodyConfig 1 = planarVec 0 0 := by rfl

@[simp, grind =]
lemma eulerVerticalThreeBodyConfig_two : eulerVerticalThreeBodyConfig 2 = planarVec 0 1 := by rfl

private lemma erase_zero_fin3 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by
  ext i; fin_cases i <;> simp

private lemma erase_one_fin3 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by
  ext i; fin_cases i <;> simp

private lemma erase_two_fin3 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by
  ext i; fin_cases i <;> simp

private lemma norm_planarVec_zero_sub (y₁ y₂ : ℝ) :
    ‖planarVec 0 y₁ - planarVec 0 y₂‖ = |y₁ - y₂| := by
  rw [planarVec_sub, norm_planarVec, show (0 - 0 : ℝ) ^ 2 + (y₁ - y₂) ^ 2 = (y₁ - y₂) ^ 2 by ring,
    Real.sqrt_sq_eq_abs]

/-- `eulerVerticalThreeBodyConfig` is a planar normalized central configuration for
`eulerThreeBodyEqualMass`. -/
theorem isNormalizedCC_eulerVerticalThreeBodyConfig :
    IsNormalizedCC eulerThreeBodyEqualMass eulerVerticalThreeBodyConfig := by
  have hcf : IsCollisionFree eulerVerticalThreeBodyConfig := by
    rw [isCollisionFree_iff]; intro i j hij; fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | (intro h; have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
         norm_num [eulerVerticalThreeBodyConfig_zero, eulerVerticalThreeBodyConfig_one,
           eulerVerticalThreeBodyConfig_two] at h1)
  refine isNormalizedCC_iff_ccVectorField_eq_zero.mpr
    ⟨hcf, funext (Fin.forall_fin_succ.mpr ⟨?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩)⟩
  · rw [ccVectorField_apply, newtonianGrad_apply, erase_zero_fin3,
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    simp only [eulerVerticalThreeBodyConfig_zero, eulerVerticalThreeBodyConfig_one,
      eulerVerticalThreeBodyConfig_two, norm_planarVec_zero_sub, eulerThreeBodyEqualMass_apply]
    exact PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp, by simp; norm_num⟩)
  · change ccVectorField eulerThreeBodyEqualMass eulerVerticalThreeBodyConfig 1 = 0
    rw [ccVectorField_apply, newtonianGrad_apply, erase_one_fin3,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
    simp only [eulerVerticalThreeBodyConfig_zero, eulerVerticalThreeBodyConfig_one,
      eulerVerticalThreeBodyConfig_two, norm_planarVec_zero_sub, eulerThreeBodyEqualMass_apply]
    exact PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
  · change ccVectorField eulerThreeBodyEqualMass eulerVerticalThreeBodyConfig 2 = 0
    rw [ccVectorField_apply, newtonianGrad_apply, erase_two_fin3,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    simp only [eulerVerticalThreeBodyConfig_zero, eulerVerticalThreeBodyConfig_one,
      eulerVerticalThreeBodyConfig_two, norm_planarVec_zero_sub, eulerThreeBodyEqualMass_apply]
    exact PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp, by simp; norm_num⟩)

/-- Non-vacuity witness for vertical-alignment degeneracy: `eulerVerticalThreeBodyConfig` is a
normalized central configuration with positive masses satisfying $q_{1, y} = 0$ and
$q_{1, x} = q_{2, x} = 0$, hence solves $\mathcal{RS}$ at $k_1 = 1$ yet is degenerate. -/
theorem not_isNonDegenerateRSSol_eulerVerticalThreeBodyConfig :
    IsReducedSystemSol eulerThreeBodyEqualMass 1 eulerVerticalThreeBodyConfig ∧
      ¬ IsNonDegenerateRSSol eulerThreeBodyEqualMass 1 eulerVerticalThreeBodyConfig :=
  isReducedSystemSol_and_not_isNonDegenerateRSSol_of_eq_x eulerThreeBodyEqualMass_pos
    isNormalizedCC_eulerVerticalThreeBodyConfig (by simp) (by simp)

end ConcreteBenchmarks

end Papers.arxiv_2109_09110
