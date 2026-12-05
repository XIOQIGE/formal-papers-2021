module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "A continuous version of
   multiple zeta functions and multiple zeta values", arXiv:2111.15062,
   https://arxiv.org/abs/2111.15062, DOI: https://doi.org/10.5802/crmath.440. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Pi
public import Papers.arxiv_2111_15062.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Unit-Simplex Decomposition for Continuous Multiple Zeta Functions

This module formalizes the $x_l \mapsto 1/x_l$ inversion to $(0, 1)^r$ and the $S_r$-chamber
simplex decomposition of continuous multiple zeta functions
(`arXiv:2111.15062v2`, `main.tex`, v2 lines 247–265):

$$
\zeta^{\mathcal{C}}(s_1, \dots, s_r) = \sum_{\sigma \in S_r} I_\sigma(s_1, \dots, s_r).
$$

## Main declarations

- `Papers.arxiv_2111_15062.openSimplex`: the standard open simplex
  $0 < x_0 < x_1 < \dots < x_{r-1} < 1$.
- `Papers.arxiv_2111_15062.contMZVSimplexIntegrand`,
  `Papers.arxiv_2111_15062.contMZVSimplexIntegral`: the permutation chamber integrand and
  integral $I_\sigma(s)$ on `openSimplex r`.
- `Papers.arxiv_2111_15062.integrableOn_contMZVSimplexIntegrand`: Bochner integrability of each
  chamber integrand on `openSimplex r` for `s ∈ cmzvConvRegion r`.
- `Papers.arxiv_2111_15062.contMZV_eq_sum_contMZVSimplexIntegral`: the unit-simplex
  decomposition $\zeta^{\mathcal{C}}(s) = \sum_{\sigma \in S_r} I_\sigma(s)$.

## Source correspondence

- Simplex splitting (`v2 lines 247–265`): `openSimplex`, `contMZVSimplexIntegrand`,
  `contMZVSimplexIntegral`, `integrableOn_contMZVSimplexIntegrand`,
  `contMZV_eq_sum_contMZVSimplexIntegral`.
-/

public section

namespace Papers.arxiv_2111_15062

open Filter MeasureTheory Set

/-- The open standard $r$-simplex $\{x \in (0, 1)^r \mid x_0 < x_1 < \dots < x_{r-1}\}$. -/
def openSimplex (r : ℕ) : Set (Fin r → ℝ) :=
  {x | (∀ l, x l ∈ Set.Ioo (0 : ℝ) 1) ∧ StrictMono x}

/-- Definitional characterization of `openSimplex`. -/
lemma openSimplex_def (r : ℕ) :
    openSimplex r = {x | (∀ l, x l ∈ Set.Ioo (0 : ℝ) 1) ∧ StrictMono x} := by rfl

@[simp, grind =]
lemma mem_openSimplex_iff {r : ℕ} {x : Fin r → ℝ} :
    x ∈ openSimplex r ↔ (∀ l, x l ∈ Set.Ioo (0 : ℝ) 1) ∧ StrictMono x := by
  rw [openSimplex_def]; rfl

lemma measurableSet_openSimplex (r : ℕ) : MeasurableSet (openSimplex r) := by
  have heq : openSimplex r = (⋂ l : Fin r, {x : Fin r → ℝ | x l ∈ Set.Ioo (0 : ℝ) 1}) ∩
      ⋂ p : Fin r × Fin r, {x : Fin r → ℝ | p.1 < p.2 → x p.1 < x p.2} := by
    ext x
    simp only [mem_openSimplex_iff, StrictMono, mem_inter_iff, mem_iInter, mem_ofPred_eq,
      Prod.forall]
  rw [heq]
  refine MeasurableSet.inter (MeasurableSet.iInter fun l ↦
    measurableSet_Ioo.preimage (measurable_pi_apply l)) (MeasurableSet.iInter fun p ↦ ?_)
  by_cases hp : p.1 < p.2
  · simp only [hp, forall_const]
    exact (isOpen_lt (continuous_apply p.1) (continuous_apply p.2)).measurableSet
  · simp only [hp, IsEmpty.forall_iff, ofPred_true, MeasurableSet.univ]

/-- The permutation-chamber integrand $I_\sigma$ on the open simplex
$0 < x_0 < \dots < x_{r-1} < 1$. -/
noncomputable def contMZVSimplexIntegrand {r : ℕ} (σ : Equiv.Perm (Fin r))
    (s : Fin r → ℂ) (x : Fin r → ℝ) : ℂ :=
  (∏ j : Fin r, ((∑ i ∈ Finset.Iic j, (x (σ i))⁻¹ : ℝ) : ℂ) ^ (-s j)) *
    ∏ l : Fin r, ((x l : ℂ) ^ 2)⁻¹

/-- Definitional characterization of `contMZVSimplexIntegrand`. -/
lemma contMZVSimplexIntegrand_def {r : ℕ} (σ : Equiv.Perm (Fin r))
    (s : Fin r → ℂ) (x : Fin r → ℝ) :
    contMZVSimplexIntegrand σ s x =
      (∏ j : Fin r, ((∑ i ∈ Finset.Iic j, (x (σ i))⁻¹ : ℝ) : ℂ) ^ (-s j)) *
        ∏ l : Fin r, ((x l : ℂ) ^ 2)⁻¹ := by rfl

@[simp, grind =]
lemma contMZVSimplexIntegrand_apply {r : ℕ} (σ : Equiv.Perm (Fin r))
    (s : Fin r → ℂ) (x : Fin r → ℝ) :
    contMZVSimplexIntegrand σ s x =
      (∏ j : Fin r, ((∑ i ∈ Finset.Iic j, (x (σ i))⁻¹ : ℝ) : ℂ) ^ (-s j)) *
        ∏ l : Fin r, ((x l : ℂ) ^ 2)⁻¹ := by rfl

/-- The simplex-chamber integral $I_\sigma(s_1, \dots, s_r)$ over `openSimplex r`. -/
noncomputable def contMZVSimplexIntegral {r : ℕ} (σ : Equiv.Perm (Fin r))
    (s : Fin r → ℂ) : ℂ :=
  ∫ x in openSimplex r, contMZVSimplexIntegrand σ s x

/-- Definitional characterization of `contMZVSimplexIntegral`. -/
lemma contMZVSimplexIntegral_def {r : ℕ} (σ : Equiv.Perm (Fin r)) (s : Fin r → ℂ) :
    contMZVSimplexIntegral σ s = ∫ x in openSimplex r, contMZVSimplexIntegrand σ s x := by rfl

private lemma measure_diag_eq_zero {r : ℕ} {a b : Fin r} (hab : a ≠ b) :
    volume {x : Fin r → ℝ | x a = x b} = 0 := by
  classical
  let φ : (Fin r → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) a -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) b
  have hset : {x : Fin r → ℝ | x a = x b} = (LinearMap.ker φ : Set (Fin r → ℝ)) := by
    ext x; simp [φ, sub_eq_zero]
  rw [hset]
  refine Measure.addHaar_submodule volume (LinearMap.ker φ) fun htop ↦ ?_
  have hmem : Pi.single a (1 : ℝ) ∈ LinearMap.ker φ := htop.symm ▸ Submodule.mem_top
  rw [LinearMap.mem_ker] at hmem
  simp [φ, Pi.single_eq_of_ne hab.symm] at hmem

private lemma strictMono_comp_perm_unique {r : ℕ} {x : Fin r → ℝ} {σ τ : Equiv.Perm (Fin r)}
    (hσ : StrictMono (x ∘ σ)) (hτ : StrictMono (x ∘ τ)) : σ = τ := by
  refine Equiv.ext fun i ↦ ?_
  have hcard : ∀ (ρ : Equiv.Perm (Fin r)) (k : Fin r), StrictMono (x ∘ ρ) →
      (Finset.univ.filter fun j : Fin r ↦ x j < x (ρ k)).card = k.1 := fun ρ k hρ ↦ by
    have heq : Finset.univ.filter (fun j : Fin r ↦ x j < x (ρ k)) =
        (Finset.Iio k).map ρ.toEmbedding := by
      ext j; constructor
      · intro hj
        have hlt : x j < x (ρ k) := (Finset.mem_filter.mp hj).2
        refine Finset.mem_map.mpr ⟨ρ.symm j, Finset.mem_Iio.mpr ?_, by simp⟩
        rw [← hρ.lt_iff_lt]; simpa [Function.comp_apply] using hlt
      · intro hj
        rcases Finset.mem_map.mp hj with ⟨m, hm, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ (Finset.mem_Iio.mp hm)⟩
    rw [heq, Finset.card_map, Fin.card_Iio]
  have hinv : σ.symm (τ i) = i := Fin.ext <| by
    rw [← hcard σ (σ.symm (τ i)) hσ, Equiv.apply_symm_apply]
    exact hcard τ i hτ
  exact ((Equiv.symm_apply_eq σ).mp hinv).symm

private lemma contMZV_eq_integral_unitCube {r : ℕ} {s : Fin r → ℂ}
    (hs : s ∈ cmzvConvRegion r) :
    IntegrableOn (contMZVSimplexIntegrand (Equiv.refl (Fin r)) s)
      (Set.univ.pi fun _ : Fin r ↦ Set.Ioo (0 : ℝ) 1) ∧
    contMZV s = ∫ x in Set.univ.pi fun _ : Fin r ↦ Set.Ioo (0 : ℝ) 1,
      contMZVSimplexIntegrand (Equiv.refl (Fin r)) s x := by
  let U : Set (Fin r → ℝ) := Set.univ.pi fun _ : Fin r ↦ Set.Ioo (0 : ℝ) 1
  let D_open : Set (Fin r → ℝ) := Set.univ.pi fun _ : Fin r ↦ Set.Ioi (1 : ℝ)
  have hU_meas : MeasurableSet U := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hD_ae : D_open =ᵐ[volume] cmzvDomain r := by
    rw [cmzvDomain_def, volume_pi]
    exact Measure.pi_Ioi_ae_eq_pi_Ici
  let invMap : (Fin r → ℝ) → (Fin r → ℝ) := fun x j ↦ (x j)⁻¹
  have himg : invMap '' U = D_open := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩ j _
      exact one_lt_inv₀ (hx j trivial).1 |>.mpr (hx j trivial).2
    · intro hy
      refine ⟨fun j ↦ (y j)⁻¹, fun j _ ↦ ?_, funext fun j ↦ inv_inv (y j)⟩
      have hy1 : 1 < y j := hy j trivial
      exact ⟨inv_pos.mpr (zero_lt_one.trans hy1), inv_lt_one_of_one_lt₀ hy1⟩
  have hinj : InjOn invMap U := fun x _ y _ hxy ↦ funext fun j ↦
    inv_injective (congrFun hxy j)
  let df : (Fin r → ℝ) → (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) := fun x ↦
    ContinuousLinearMap.pi fun j ↦
      (-(x j ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) j
  have hfderiv : ∀ x ∈ U, HasFDerivWithinAt invMap (df x) U x := fun x hx ↦ by
    refine (hasFDerivAt_pi.2 fun j ↦ ?_).hasFDerivWithinAt
    have h1 : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(x j ^ 2)⁻¹) (x j) :=
      hasDerivAt_inv (hx j trivial).1.ne'
    exact h1.comp_hasFDerivAt x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) j).hasFDerivAt
  have hdet : ∀ x ∈ U, |(df x).det| = ∏ j : Fin r, (x j ^ 2)⁻¹ := fun x hx ↦ by
    have hdet_eq : (df x).det = ∏ j : Fin r, -(x j ^ 2)⁻¹ := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin r))]
      have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin r)) (Pi.basisFun ℝ (Fin r))
          ((df x : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ)) : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ)) =
          Matrix.diagonal (fun j ↦ -(x j ^ 2)⁻¹) := by
        ext i j
        simp only [df, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.proj_apply,
          Pi.basisFun_repr, Pi.basisFun_apply, Matrix.diagonal_apply]
        by_cases hij : i = j <;> simp [hij]
      rw [hmat, Matrix.det_diagonal]
    rw [hdet_eq, Finset.abs_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos (hx j trivial).1))]
  have hint_D : IntegrableOn (cmzvIntegrand s) D_open :=
    (integrableOn_cmzvIntegrand hs).congr_set_ae hD_ae
  have hint_pull : IntegrableOn (fun x ↦ |(df x).det| • cmzvIntegrand s (invMap x)) U := by
    rw [← integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hU_meas hfderiv hinj, himg]
    exact hint_D
  have heq_on : Set.EqOn (fun x ↦ |(df x).det| • cmzvIntegrand s (invMap x))
      (contMZVSimplexIntegrand (Equiv.refl (Fin r)) s) U := by
    intro x hx
    change |(df x).det| • cmzvIntegrand s (invMap x) = _
    rw [hdet x hx, cmzvIntegrand_apply, contMZVSimplexIntegrand_apply, Complex.real_smul,
      Complex.ofReal_prod, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    push_cast; rfl
  refine ⟨hint_pull.congr_fun heq_on hU_meas, ?_⟩
  rw [contMZV_def, ← setIntegral_congr_set hD_ae, ← himg,
    integral_image_eq_integral_abs_det_fderiv_smul volume hU_meas hfderiv hinj]
  exact setIntegral_congr_fun hU_meas heq_on

private lemma preimage_chamber_eq_openSimplex {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    (MeasurableEquiv.piCongrLeft (fun _ : Fin r ↦ ℝ) σ).symm ⁻¹'
        {x ∈ Set.univ.pi fun _ : Fin r ↦ Set.Ioo (0 : ℝ) 1 | StrictMono (x ∘ σ.symm)} =
      openSimplex r := by
  have hsymm : ∀ (y : Fin r → ℝ) (i : Fin r),
      (MeasurableEquiv.piCongrLeft (fun _ : Fin r ↦ ℝ) σ).symm y i = y (σ i) := fun _ _ ↦ rfl
  ext y
  have hcomp : (MeasurableEquiv.piCongrLeft (fun _ : Fin r ↦ ℝ) σ).symm y ∘ σ.symm = y :=
    funext fun i ↦ by rw [Function.comp_apply, hsymm, Equiv.apply_symm_apply]
  simp only [mem_preimage, mem_ofPred_eq, mem_openSimplex_iff, mem_univ_pi, mem_Ioo, hcomp, hsymm]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by simpa only [Equiv.apply_symm_apply] using h1 (σ.symm i), h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun k ↦ h1 (σ k), h2⟩⟩

private lemma simplexIntegrand_refl_comp_symm {r : ℕ} (σ : Equiv.Perm (Fin r))
    (s : Fin r → ℂ) (y : Fin r → ℝ) :
    contMZVSimplexIntegrand (Equiv.refl (Fin r)) s
        ((MeasurableEquiv.piCongrLeft (fun _ : Fin r ↦ ℝ) σ).symm y) =
      contMZVSimplexIntegrand σ s y := by
  have hsymm : ∀ i : Fin r,
      (MeasurableEquiv.piCongrLeft (fun _ : Fin r ↦ ℝ) σ).symm y i = y (σ i) := fun _ ↦ rfl
  simp only [contMZVSimplexIntegrand_apply, Equiv.refl_apply, hsymm]
  congr 1
  exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl

/-- Integrability of the permutation-chamber integrand `contMZVSimplexIntegrand σ s` on
`openSimplex r` for every `s ∈ cmzvConvRegion r` and `σ : Equiv.Perm (Fin r)`. -/
theorem integrableOn_contMZVSimplexIntegrand {r : ℕ} (σ : Equiv.Perm (Fin r))
    {s : Fin r → ℂ} (hs : s ∈ cmzvConvRegion r) :
    IntegrableOn (contMZVSimplexIntegrand σ s) (openSimplex r) := by
  let U : Set (Fin r → ℝ) := Set.univ.pi fun _ : Fin r ↦ Set.Ioo (0 : ℝ) 1
  have hU_int := (contMZV_eq_integral_unitCube hs).1
  let em := MeasurableEquiv.piCongrLeft (fun _ : Fin r ↦ ℝ) σ
  have hmp : MeasurePreserving em volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin r ↦ ℝ) σ
  let C : Set (Fin r → ℝ) := {x ∈ U | StrictMono (x ∘ σ.symm)}
  have hC_int : IntegrableOn (contMZVSimplexIntegrand (Equiv.refl (Fin r)) s) C :=
    hU_int.mono_set fun _ hx ↦ hx.1
  have hpre : em.symm ⁻¹' C = openSimplex r := preimage_chamber_eq_openSimplex σ
  have hcomp_int :
      IntegrableOn ((contMZVSimplexIntegrand (Equiv.refl (Fin r)) s) ∘ em.symm)
        (openSimplex r) := by
    rw [← hpre, hmp.symm.integrableOn_comp_preimage em.symm.measurableEmbedding]
    exact hC_int
  exact hcomp_int.congr_fun (fun y _ ↦ simplexIntegrand_refl_comp_symm σ s y)
    (measurableSet_openSimplex r)

/-- **Unit-simplex splitting**: for every `s ∈ cmzvConvRegion r`,
$\zeta^{\mathcal{C}}(s) = \sum_{\sigma \in S_r} I_\sigma(s)$. -/
theorem contMZV_eq_sum_contMZVSimplexIntegral {r : ℕ} {s : Fin r → ℂ}
    (hs : s ∈ cmzvConvRegion r) :
    contMZV s = ∑ σ : Equiv.Perm (Fin r), contMZVSimplexIntegral σ s := by
  let U : Set (Fin r → ℝ) := Set.univ.pi fun _ : Fin r ↦ Set.Ioo (0 : ℝ) 1
  obtain ⟨hU_int, hU_eq⟩ := contMZV_eq_integral_unitCube hs
  let C : Equiv.Perm (Fin r) → Set (Fin r → ℝ) := fun σ ↦ {x ∈ U | StrictMono (x ∘ σ.symm)}
  have hC_meas : ∀ σ, MeasurableSet (C σ) := fun σ ↦ by
    have heq : C σ = U ∩ ⋂ p : Fin r × Fin r,
        {x : Fin r → ℝ | p.1 < p.2 → x (σ.symm p.1) < x (σ.symm p.2)} := by
      ext x; simp [C, StrictMono, mem_iInter, Prod.forall]
    rw [heq]
    refine (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).inter
      (MeasurableSet.iInter fun p ↦ ?_)
    by_cases hp : p.1 < p.2
    · simp only [hp, forall_const]
      exact (isOpen_lt (continuous_apply (σ.symm p.1))
        (continuous_apply (σ.symm p.2))).measurableSet
    · simp only [hp, IsEmpty.forall_iff, Set.ofPred_true, MeasurableSet.univ]
  have hdisj : Pairwise (Function.onFun Disjoint C) := fun σ τ hne ↦ by
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hxσ hxτ
    exact hne (Equiv.symm_bijective.injective (strictMono_comp_perm_unique hxσ.2 hxτ.2))
  let D : Set (Fin r → ℝ) :=
    ⋃ a : Fin r, ⋃ b : {b : Fin r // a ≠ b}, {x : Fin r → ℝ | x a = x b.1}
  have hD_null : volume D = 0 := by
    rw [measure_iUnion_null_iff]
    intro a
    rw [measure_iUnion_null_iff]
    intro ⟨b, hab⟩
    exact measure_diag_eq_zero hab
  have hcov : U \ D ⊆ ⋃ σ : Equiv.Perm (Fin r), C σ := by
    intro x ⟨hxU, hxD⟩
    have hinj : Function.Injective x := fun a b hab ↦ by
      by_contra hne
      exact hxD (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨⟨b, hne⟩, hab⟩⟩)
    let img := Finset.univ.image x
    have hcard : img.card = r := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    let emb : Fin r ↪o ℝ := img.orderEmbOfFin hcard
    have hrange : Set.range emb = Set.range x := by
      ext y; constructor
      · rintro ⟨i, rfl⟩
        have hmem : emb i ∈ img := by
          rw [← Finset.mem_coe]
          exact Finset.orderEmbOfFin_mem img hcard i
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
        exact ⟨k, hk⟩
      · rintro ⟨k, rfl⟩
        have hmem : x k ∈ (img : Set ℝ) :=
          Finset.mem_coe.mpr (Finset.mem_image_of_mem x (Finset.mem_univ k))
        rw [← img.range_orderEmbOfFin hcard] at hmem
        exact hmem
    have hex : ∀ i : Fin r, emb i ∈ Set.range x := fun i ↦ hrange ▸ Set.mem_range_self i
    let fInv : Fin r → Fin r := fun i ↦ Classical.choose (hex i)
    have hfInv : ∀ i : Fin r, x (fInv i) = emb i := fun i ↦ Classical.choose_spec (hex i)
    have hbij : Function.Bijective fInv := by
      refine (Fintype.bijective_iff_injective_and_card fInv).mpr ⟨fun i j hij ↦ ?_, rfl⟩
      apply emb.injective
      rw [← hfInv i, ← hfInv j, hij]
    let τ : Equiv.Perm (Fin r) := Equiv.ofBijective fInv hbij
    refine mem_iUnion.mpr ⟨τ.symm, hxU, fun i j hij ↦ ?_⟩
    have hi : x (τ.symm.symm i) = emb i := by
      rw [Equiv.symm_symm, Equiv.ofBijective_apply]
      exact hfInv i
    have hj : x (τ.symm.symm j) = emb j := by
      rw [Equiv.symm_symm, Equiv.ofBijective_apply]
      exact hfInv j
    rw [Function.comp_apply, Function.comp_apply, hi, hj]
    exact emb.strictMono hij
  have hsub : (⋃ σ : Equiv.Perm (Fin r), C σ) ⊆ U := iUnion_subset fun _ _ hx ↦ hx.1
  have hae : (⋃ σ : Equiv.Perm (Fin r), C σ) =ᵐ[volume] U := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
    · exact measure_mono_null (Set.sdiff_subset_iff.mpr fun x hxU ↦ by
        by_cases hxD : x ∈ D
        · exact Or.inr hxD
        · exact Or.inl (hcov ⟨hxU, hxD⟩)) hD_null
  have hterm : ∀ σ : Equiv.Perm (Fin r),
      (∫ x in C σ, contMZVSimplexIntegrand (Equiv.refl (Fin r)) s x) =
        contMZVSimplexIntegral σ s := by
    intro σ
    rw [contMZVSimplexIntegral_def]
    let em := MeasurableEquiv.piCongrLeft (fun _ : Fin r ↦ ℝ) σ
    have hmp : MeasurePreserving em volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ : Fin r ↦ ℝ) σ
    have hpre : em.symm ⁻¹' C σ = openSimplex r := preimage_chamber_eq_openSimplex σ
    rw [← hpre, ← hmp.symm.setIntegral_preimage_emb em.symm.measurableEmbedding _ (C σ), hpre]
    exact setIntegral_congr_fun (measurableSet_openSimplex r) fun y _ ↦
      simplexIntegrand_refl_comp_symm σ s y
  rw [hU_eq, ← setIntegral_congr_set hae, integral_iUnion_fintype hC_meas hdisj
    (fun σ ↦ hU_int.mono_set fun _ hx ↦ hx.1)]
  exact Finset.sum_congr rfl fun σ _ ↦ hterm σ

end Papers.arxiv_2111_15062
