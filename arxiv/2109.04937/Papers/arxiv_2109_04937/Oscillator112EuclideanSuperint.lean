module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose F. Carinena, Manuel F. Ranada, Mariano
   Santander, "Superintegrability of 3-dimensional Hamiltonian systems with conformally
   Euclidean metrics. Oscillator-related and Kepler-related systems", arXiv:2109.04937v1,
   https://arxiv.org/abs/2109.04937. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04937.Oscillator112Euclidean

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.Geometry.Manifold.DifferentialForm.Opens

/-!
# Functional Dependence of `K_5` and Maximal Superintegrability (Proposition 3)

Formalization under standard Lean axioms of the functional dependence of $K_5$ and the maximal
superintegrability theorems from Section 3.1 of J. F. Cariñena, M. F. Rañada, and M. Santander,
*Superintegrability of 3-dimensional Hamiltonian systems with conformally Euclidean metrics.
Oscillator-related and Kepler-related systems* (`arXiv:2109.04937v1`):

- Exact algebraic syzygy expressing $(k_{5,\mathrm{raw}})^2$ as a polynomial in $(K_1, K_2, K_4)$,
  density of $\{k_{5,\mathrm{raw}} \neq 0\}$, and the exterior identity
  $dK_1 \wedge dK_2 \wedge dK_3 \wedge dK_4 \wedge dK_5 = 0$ everywhere on `octantPhaseDomain`.
- Quadratic maximal superintegrability of $H_{k23}$ choosing either $K_{RL1}$ or $K_{RL2}$.
- **Proposition 3**: quartic maximal superintegrability of $H_{k234}$ on `octantPhaseDomain` for
  all $k_1, k_2, k_3, k_4 \in \mathbb{R}$, choosing any one of $K_{6a}, K_{6b}, K_{6c}$.

## Main declarations

- **Syzygy & functional dependence of `K_5`**: `k5RawEuc_eq_reduced`, `k5RawEuc_sq_syzygy`,
  `dense_k5RawEuc_ne_zero`, `wedge_k1234_k5RawEuc_eq_zero`, `wedge_k1234_k5Euc_eq_zero`.
- **Maximal superintegrability of `H_{k23}`**: `isMaximallySuperintegrable_hamK23_kRL1`,
  `isMaximallySuperintegrable_hamK23_kRL2`.
- **Proposition 3 (`H_{k234}`)**: `prop3_isMaximallySuperintegrable_k6a`,
  `prop3_isMaximallySuperintegrable_k6b`, `prop3_isMaximallySuperintegrable_k6c`.
-/

public section

open Filter Function Module Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2109_04937

/-! ### 1. Exact Algebraic Syzygy and Functional Dependence of `K_5` -/

section FunctionalDependenceK5

/-- Cancellation of `(z, p_z)` in `k5RawEuc` whenever `z ≠ 0`:
`k5RawEuc = 4 k₁ x y (x p_y - y p_x) - y p_y K₁ + x p_x K₂`. -/
theorem k5RawEuc_eq_reduced (k₁ k₂ k₃ : ℝ) {u : Phase3} (hz : u.1 2 ≠ 0) :
    k5RawEuc k₁ k₂ k₃ u =
      4 * k₁ * u.1 0 * u.1 1 * (u.1 0 * u.2 1 - u.1 1 * u.2 0) -
        u.1 1 * u.2 1 * k1Euc k₁ k₂ u + u.1 0 * u.2 0 * k2Euc k₁ k₃ u := by
  simp only [k5RawEuc_def, kRL1_def, kRL2_def, k1Euc_def, k2Euc_def]
  field_simp [hz]; ring

/-- Exact polynomial syzygy relating `k5RawEuc²` to `(K₁, K₂, K₄)` on `octantPhaseDomain`:
`(k5RawEuc)² = K₁ K₂ K₄ - 2 k₃ K₁² - 2 k₂ K₂² - 2 k₁ (K₄² - 16 k₂ k₃)`. -/
theorem k5RawEuc_sq_syzygy (k₁ k₂ k₃ : ℝ) {u : Phase3} (hu : u ∈ octantPhaseDomain) :
    k5RawEuc k₁ k₂ k₃ u ^ 2 =
      k1Euc k₁ k₂ u * k2Euc k₁ k₃ u * k4Aniso k₂ k₃ u -
        2 * k₃ * k1Euc k₁ k₂ u ^ 2 - 2 * k₂ * k2Euc k₁ k₃ u ^ 2 -
        2 * k₁ * (k4Aniso k₂ k₃ u ^ 2 - 16 * k₂ * k₃) := by
  have hx := octantPhaseDomain_coord_ne_zero hu 0
  have hy := octantPhaseDomain_coord_ne_zero hu 1
  have hz := octantPhaseDomain_coord_ne_zero hu 2
  rw [k5RawEuc_eq_reduced k₁ k₂ k₃ hz]
  simp only [k1Euc_def, k2Euc_def, k4Aniso_def, kj3_def]
  field_simp [hx, hy]; ring

/-- The locus `{u ∈ octantPhaseDomain | k5RawEuc u ≠ 0}` is dense in `octantPhaseDomain`. -/
theorem dense_k5RawEuc_ne_zero (k₁ k₂ k₃ : ℝ) :
    Dense {u : octantPhaseDomain | k5RawEuc k₁ k₂ k₃ u.1 ≠ 0} := by
  rw [Metric.dense_iff]
  intro u ε hε
  let q := u.1.1
  let p := u.1.2
  have hx : q 0 ≠ 0 := octantPhaseDomain_coord_ne_zero u.2 0
  have hy : q 1 ≠ 0 := octantPhaseDomain_coord_ne_zero u.2 1
  have hz : q 2 ≠ 0 := octantPhaseDomain_coord_ne_zero u.2 2
  let v : E3 := !₂[2 * q 0, q 1, 0]
  let c0 : ℝ := k5RawEuc k₁ k₂ k₃ u.1
  let c1 : ℝ := 4 * k₁ * q 0 * q 1 * (q 0 * q 1 - q 1 * (2 * q 0)) -
    q 1 ^ 2 * k1Euc k₁ k₂ u.1 - q 1 * p 1 * (4 * p 0 * q 0) +
    2 * q 0 ^ 2 * k2Euc k₁ k₃ u.1 + q 0 * p 0 * (2 * p 1 * q 1)
  let c2 : ℝ := -(q 1 ^ 2 * (4 * p 0 * q 0) + q 1 * p 1 * (4 * q 0 ^ 2)) +
    (2 * q 0 ^ 2 * (2 * p 1 * q 1) + q 0 * p 0 * q 1 ^ 2)
  let c3 : ℝ := -(2 * q 0 ^ 2 * q 1 ^ 2)
  let P : Polynomial ℝ :=
    Polynomial.C c0 + Polynomial.C c1 * Polynomial.X +
      Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c3 * Polynomial.X ^ 3
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun f : Polynomial ℝ ↦ f.coeff 3) h0
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hcoeff
    norm_num [c3] at hcoeff
    rcases hcoeff with h | h
    · exact hx h
    · exact hy h
  have hδ_pos : 0 < ε / (‖v‖ + 1) := div_pos hε (by positivity)
  obtain ⟨s, hs_mem, hs_not⟩ :=
    (Set.Ioo_infinite hδ_pos).exists_notMem_finset P.roots.toFinset
  have hs_eval : Polynomial.eval s P ≠ 0 :=
    (Polynomial.mem_roots hP_ne).not.1 (by simpa using hs_not)
  let y : octantPhaseDomain := ⟨(q, p + s • v), (mem_octantPhaseDomain_iff _).2
    ((mem_octantPhaseDomain_iff u.1).1 u.2)⟩
  refine ⟨y, ?_, ?_⟩
  · change dist (y.1) (u.1) < ε
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg hs_mem.1.le]
    have hlt : s * ‖v‖ < (ε / (‖v‖ + 1)) * (‖v‖ + 1) := by
      nlinarith [hs_mem.1, hs_mem.2, norm_nonneg v]
    rwa [div_mul_cancel₀ ε (by positivity)] at hlt
  · have hval : k5RawEuc k₁ k₂ k₃ y.1 = Polynomial.eval s P := by
      rw [k5RawEuc_eq_reduced k₁ k₂ k₃ (u := y.1) hz]
      simp only [P, c0, c1, c2, c3, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow]
      rw [k5RawEuc_eq_reduced k₁ k₂ k₃ (u := u.1) hz]
      simp only [y, v, k1Euc_def, k2Euc_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q, p,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    simpa [hval] using hs_eval

private lemma continuous_finset_sum' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Functional dependence `dK₁ ∧ dK₂ ∧ dK₃ ∧ dK₄ ∧ d(k5RawEuc) = 0` everywhere on
`octantPhaseDomain`. -/
theorem wedge_k1234_k5RawEuc_eq_zero (k₁ k₂ k₃ k₄ : ℝ) (u : octantPhaseDomain) :
    Dynamics.wedgeOneForms (I := 𝓘(ℝ, Phase3)) (M := octantPhaseDomain) 5
      (fun i : Fin 5 ↦ TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Phase3)
        (fun y : octantPhaseDomain ↦
          ![k1Euc k₁ k₂ y.1, k2Euc k₁ k₃ y.1, k3Euc k₁ k₄ y.1,
            k4Aniso k₂ k₃ y.1, k5RawEuc k₁ k₂ k₃ y.1] i))) u = 0 := by
  let F₀ : Phase3 → Fin 5 → ℝ := fun y i ↦
    ![k1Euc k₁ k₂ y, k2Euc k₁ k₃ y, k3Euc k₁ k₄ y, k4Aniso k₂ k₃ y, k5RawEuc k₁ k₂ k₃ y] i
  have hF₀_cd : ContDiffOn ℝ ω F₀ octantPhaseDomain := by
    refine contDiffOn_pi.2 fun i ↦ ?_
    fin_cases i
    · exact contDiffOn_k1Euc k₁ k₂
    · exact contDiffOn_k2Euc k₁ k₃
    · exact contDiffOn_k3Euc k₁ k₄
    · exact contDiffOn_k4Aniso k₂ k₃
    · exact contDiffOn_k5RawEuc k₁ k₂ k₃
  have hdiff : ∀ y ∈ octantPhaseDomain, ∀ i : Fin 5,
      DifferentiableAt ℝ (fun x ↦ F₀ x i) y := fun y hy i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i).differentiableAt.comp y
      (((hF₀_cd.of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)).contDiffAt
        (octantPhaseDomain.isOpen.mem_nhds hy)).differentiableAt (by simp))
  apply DFunLike.coe_injective
  funext v
  change (Dynamics.wedgeOneForms (I := 𝓘(ℝ, Phase3)) (M := octantPhaseDomain) 5 _ u) v = 0
  rw [Dynamics.wedgeOneForms_apply_eq_det]
  let w : Fin 5 → Phase3 := fun j ↦
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Phase3)) u (v j)
  have hentry : ∀ (y : octantPhaseDomain) (i : Fin 5) (vv : TangentSpace 𝓘(ℝ, Phase3) y),
      TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Phase3)
        (fun x : octantPhaseDomain ↦ F₀ x.1 i)) y ![vv] =
        fderiv ℝ (fun x ↦ F₀ x i) y.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Phase3)) y vv) := by
    intro y i vv
    rw [TauCeti.mextDeriv_ofFunction_apply]
    have hfun : (fun x : octantPhaseDomain ↦ F₀ x.1 i) = (fun x ↦ F₀ x i) ∘ Subtype.val := rfl
    rw [hfun, mfderiv_comp y (hdiff y.1 y.2 i).mdifferentiableAt
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)),
      TauCeti.Manifold.mfderiv_subtype_val, mfderiv_eq_fderiv]
    rfl
  change Matrix.det (fun i j : Fin 5 ↦
    TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Phase3)
      (fun x : octantPhaseDomain ↦ F₀ x.1 i)) u ![v j]) = 0
  simp_rw [hentry u]
  let g : octantPhaseDomain → ℝ :=
    fun y ↦ Matrix.det (fun i j : Fin 5 ↦ fderiv ℝ (fun x ↦ F₀ x i) y.1 (w j))
  change g u = 0
  have hg_cont : Continuous g := by
    have hfd_cont : ContinuousOn (fderiv ℝ F₀) octantPhaseDomain :=
      (hF₀_cd.fderiv_of_isOpen octantPhaseDomain.isOpen (m := 0) (by simp)).continuousOn
    have hent_cont : ∀ i j : Fin 5,
        Continuous (fun y : octantPhaseDomain ↦ fderiv ℝ (fun x ↦ F₀ x i) y.1 (w j)) := by
      intro i j
      have hcomp : Continuous (fun y : octantPhaseDomain ↦ fderiv ℝ F₀ y.1 (w j) i) := by
        let L : (Phase3 →L[ℝ] (Fin 5 → ℝ)) →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i).comp
            (ContinuousLinearMap.apply ℝ (Fin 5 → ℝ) (w j))
        exact L.continuous.comp (hfd_cont.comp_continuous continuous_subtype_val fun y ↦ y.2)
      refine hcomp.congr fun y ↦ ?_
      rw [fderiv_pi (hdiff y.1 y.2), ContinuousLinearMap.pi_apply]
    have hg_eq : g = fun y ↦ ∑ σ : Equiv.Perm (Fin 5),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 5, fderiv ℝ (fun x ↦ F₀ x (σ i)) y.1 (w i) := by
      ext y; exact Matrix.det_apply' (Matrix.of fun i j ↦ fderiv ℝ (fun x ↦ F₀ x i) y.1 (w j))
    rw [hg_eq]
    exact continuous_finset_sum' Finset.univ _ fun σ _ ↦
      continuous_const.mul (continuous_finset_prod' Finset.univ _ fun i _ ↦ hent_cont (σ i) i)
  have hg_zero_dense : ∀ y : octantPhaseDomain, k5RawEuc k₁ k₂ k₃ y.1 ≠ 0 → g y = 0 := by
    intro y hy5
    have hsyz_ev : (fun x : Phase3 ↦ k5RawEuc k₁ k₂ k₃ x ^ 2) =ᶠ[𝓝 y.1]
        (fun x : Phase3 ↦
          k1Euc k₁ k₂ x * k2Euc k₁ k₃ x * k4Aniso k₂ k₃ x -
            2 * k₃ * k1Euc k₁ k₂ x ^ 2 - 2 * k₂ * k2Euc k₁ k₃ x ^ 2 -
            2 * k₁ * (k4Aniso k₂ k₃ x ^ 2 - 16 * k₂ * k₃)) := by
      filter_upwards [octantPhaseDomain.isOpen.mem_nhds y.2] with x hx
      exact k5RawEuc_sq_syzygy k₁ k₂ k₃ hx
    have hd0 : DifferentiableAt ℝ (k1Euc k₁ k₂) y.1 := hdiff y.1 y.2 0
    have hd1 : DifferentiableAt ℝ (k2Euc k₁ k₃) y.1 := hdiff y.1 y.2 1
    have hd3 : DifferentiableAt ℝ (k4Aniso k₂ k₃) y.1 := hdiff y.1 y.2 3
    have hd4 : DifferentiableAt ℝ (k5RawEuc k₁ k₂ k₃) y.1 := hdiff y.1 y.2 4
    have hL : HasFDerivAt (fun x ↦ k5RawEuc k₁ k₂ k₃ x ^ 2)
        ((2 * k5RawEuc k₁ k₂ k₃ y.1) • fderiv ℝ (k5RawEuc k₁ k₂ k₃) y.1) y.1 := by
      refine (hd4.hasFDerivAt.pow 2).congr_fderiv (ContinuousLinearMap.ext fun ξ ↦ ?_)
      simp [smul_eq_mul]
    let a0 : ℝ := k2Euc k₁ k₃ y.1 * k4Aniso k₂ k₃ y.1 - 4 * k₃ * k1Euc k₁ k₂ y.1
    let a1 : ℝ := k1Euc k₁ k₂ y.1 * k4Aniso k₂ k₃ y.1 - 4 * k₂ * k2Euc k₁ k₃ y.1
    let a3 : ℝ := k1Euc k₁ k₂ y.1 * k2Euc k₁ k₃ y.1 - 4 * k₁ * k4Aniso k₂ k₃ y.1
    have hR : HasFDerivAt (fun x : Phase3 ↦
        k1Euc k₁ k₂ x * k2Euc k₁ k₃ x * k4Aniso k₂ k₃ x -
          2 * k₃ * k1Euc k₁ k₂ x ^ 2 - 2 * k₂ * k2Euc k₁ k₃ x ^ 2 -
          2 * k₁ * (k4Aniso k₂ k₃ x ^ 2 - 16 * k₂ * k₃))
        (a0 • fderiv ℝ (k1Euc k₁ k₂) y.1 + a1 • fderiv ℝ (k2Euc k₁ k₃) y.1 +
          a3 • fderiv ℝ (k4Aniso k₂ k₃) y.1) y.1 := by
      have ht1 := (hd0.hasFDerivAt.mul hd1.hasFDerivAt).mul hd3.hasFDerivAt
      have ht2 := (hd0.hasFDerivAt.pow 2).const_mul (2 * k₃)
      have ht3 := (hd1.hasFDerivAt.pow 2).const_mul (2 * k₂)
      have ht4 := ((hd3.hasFDerivAt.pow 2).sub_const (16 * k₂ * k₃)).const_mul (2 * k₁)
      refine (((ht1.sub ht2).sub ht3).sub ht4).congr_fderiv (ContinuousLinearMap.ext fun ξ ↦ ?_)
      simp only [a0, a1, a3, add_apply, sub_apply, smul_apply, Pi.mul_apply, smul_eq_mul]; ring
    have heq_fd : (2 * k5RawEuc k₁ k₂ k₃ y.1) • fderiv ℝ (k5RawEuc k₁ k₂ k₃) y.1 =
        a0 • fderiv ℝ (k1Euc k₁ k₂) y.1 + a1 • fderiv ℝ (k2Euc k₁ k₃) y.1 +
          a3 • fderiv ℝ (k4Aniso k₂ k₃) y.1 :=
      (hL.congr_of_eventuallyEq hsyz_ev.symm).unique hR
    let c : Fin 4 → ℝ :=
      ![a0 / (2 * k5RawEuc k₁ k₂ k₃ y.1), a1 / (2 * k5RawEuc k₁ k₂ k₃ y.1),
        0, a3 / (2 * k5RawEuc k₁ k₂ k₃ y.1)]
    let α : Fin 5 → TauCeti.RoughForm 𝓘(ℝ, Phase3) octantPhaseDomain ℝ 1 :=
      fun i ↦ TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Phase3)
        (fun x : octantPhaseDomain ↦ F₀ x.1 i))
    have hα_lin : α (Fin.last 4) y = ∑ i : Fin 4, c i • α i.castSucc y := by
      apply DFunLike.coe_injective
      funext vv
      have hvv : vv = ![vv 0] := by ext j; rw [Subsingleton.elim j 0]; rfl
      rw [hvv, Fin.sum_univ_four]
      simp only [α, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul, hentry y]
      let ξ : Phase3 := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Phase3)) y (vv 0)
      have hpt := DFunLike.congr_fun heq_fd ξ
      simp only [add_apply, smul_apply, smul_eq_mul] at hpt
      have h2ne : 2 * k5RawEuc k₁ k₂ k₃ y.1 ≠ 0 := mul_ne_zero two_ne_zero hy5
      change fderiv ℝ (k5RawEuc k₁ k₂ k₃) y.1 ξ =
        a0 / (2 * k5RawEuc k₁ k₂ k₃ y.1) * fderiv ℝ (k1Euc k₁ k₂) y.1 ξ +
          a1 / (2 * k5RawEuc k₁ k₂ k₃ y.1) * fderiv ℝ (k2Euc k₁ k₃) y.1 ξ +
          0 * fderiv ℝ (k3Euc k₁ k₄) y.1 ξ +
          a3 / (2 * k5RawEuc k₁ k₂ k₃ y.1) * fderiv ℝ (k4Aniso k₂ k₃) y.1 ξ
      field_simp [h2ne]; linarith
    have hwedge0 := Dynamics.wedgeOneForms_eq_zero_of_last_eq_sum 4 α y c hα_lin
    let vy : Fin 5 → TangentSpace 𝓘(ℝ, Phase3) y := fun j ↦
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Phase3)) y).symm (w j)
    have hval := DFunLike.congr_fun hwedge0 vy
    rw [Dynamics.wedgeOneForms_apply_eq_det] at hval
    have hmat : (fun i j : Fin 5 ↦ α i y ![vy j]) =
        fun i j : Fin 5 ↦ fderiv ℝ (fun x ↦ F₀ x i) y.1 (w j) := by
      ext i j
      simp only [α, vy, hentry y]
      exact congrArg (fderiv ℝ (fun x ↦ F₀ x i) y.1)
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Phase3)) y).apply_symm_apply (w j))
    simpa [g, hmat] using hval
  have hcl : IsClosed {y : octantPhaseDomain | g y = 0} :=
    isClosed_eq hg_cont continuous_const
  have hsub : {y : octantPhaseDomain | k5RawEuc k₁ k₂ k₃ y.1 ≠ 0} ⊆
      {y : octantPhaseDomain | g y = 0} := hg_zero_dense
  have huniv : Set.univ ⊆ {y : octantPhaseDomain | g y = 0} := by
    rw [← (dense_k5RawEuc_ne_zero k₁ k₂ k₃).closure_eq]
    exact closure_minimal hsub hcl
  exact huniv (Set.mem_univ u)

/-- Functional dependence `dK₁ ∧ dK₂ ∧ dK₃ ∧ dK₄ ∧ dK₅ = 0` everywhere on
`octantPhaseDomain` (`main.tex:612`). -/
theorem wedge_k1234_k5Euc_eq_zero (k₁ k₂ k₃ k₄ : ℝ) (u : octantPhaseDomain) :
    Dynamics.wedgeOneForms (I := 𝓘(ℝ, Phase3)) (M := octantPhaseDomain) 5
      (fun i : Fin 5 ↦ TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Phase3)
        (fun y : octantPhaseDomain ↦
          ![k1Euc k₁ k₂ y.1, k2Euc k₁ k₃ y.1, k3Euc k₁ k₄ y.1,
            k4Aniso k₂ k₃ y.1, k5Euc k₁ k₂ k₃ k₄ y.1] i))) u = 0 := by
  have hraw := wedge_k1234_k5RawEuc_eq_zero k₁ k₂ k₃ k₄ u
  apply DFunLike.coe_injective
  funext v
  have hval := DFunLike.congr_fun hraw v
  change (Dynamics.wedgeOneForms (I := 𝓘(ℝ, Phase3)) (M := octantPhaseDomain) 5 _ u) v = 0
  rw [Dynamics.wedgeOneForms_apply_eq_det] at hval ⊢
  let A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j ↦
    TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Phase3)
      (fun y : octantPhaseDomain ↦
        ![k1Euc k₁ k₂ y.1, k2Euc k₁ k₃ y.1, k3Euc k₁ k₄ y.1,
          k4Aniso k₂ k₃ y.1, k5RawEuc k₁ k₂ k₃ y.1] i)) u ![v j]
  let r : Fin 5 → ℝ := ![1, 1, 1, 1, Real.sqrt (2 * k₄)]
  have hmat : (fun i j : Fin 5 ↦
      TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Phase3)
        (fun y : octantPhaseDomain ↦
          ![k1Euc k₁ k₂ y.1, k2Euc k₁ k₃ y.1, k3Euc k₁ k₄ y.1,
            k4Aniso k₂ k₃ y.1, k5Euc k₁ k₂ k₃ k₄ y.1] i)) u ![v j]) =
      Matrix.of fun i j ↦ r i * 1 * A i j := by
    ext i j
    fin_cases i
    · simp [r, A]
    · simp [r, A]
    · simp [r, A]
    · simp [r, A]
    · change TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Phase3)
          (fun y : octantPhaseDomain ↦ k5Euc k₁ k₂ k₃ k₄ y.1)) u ![v j] =
        Real.sqrt (2 * k₄) * 1 *
          TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Phase3)
            (fun y : octantPhaseDomain ↦ k5RawEuc k₁ k₂ k₃ y.1)) u ![v j]
      have hd_raw : DifferentiableAt ℝ (k5RawEuc k₁ k₂ k₃) u.1 :=
        (((contDiffOn_k5RawEuc k₁ k₂ k₃).of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)).contDiffAt
          (octantPhaseDomain.isOpen.mem_nhds u.2)).differentiableAt (by simp)
      have hfd_euc : HasFDerivAt (k5Euc k₁ k₂ k₃ k₄)
          (Real.sqrt (2 * k₄) • fderiv ℝ (k5RawEuc k₁ k₂ k₃) u.1) u.1 := by
        rw [show k5Euc k₁ k₂ k₃ k₄ = fun y ↦ Real.sqrt (2 * k₄) * k5RawEuc k₁ k₂ k₃ y from
          funext (k5Euc_def k₁ k₂ k₃ k₄)]
        exact hd_raw.hasFDerivAt.const_mul (Real.sqrt (2 * k₄))
      have hsub : MDifferentiableAt 𝓘(ℝ, Phase3) 𝓘(ℝ, Phase3)
          (Subtype.val : octantPhaseDomain → Phase3) u :=
        (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
      rw [mul_one, TauCeti.mextDeriv_ofFunction_apply, TauCeti.mextDeriv_ofFunction_apply]
      have h1 : (fun y : octantPhaseDomain ↦ k5Euc k₁ k₂ k₃ k₄ y.1) =
          k5Euc k₁ k₂ k₃ k₄ ∘ Subtype.val := rfl
      have h2 : (fun y : octantPhaseDomain ↦ k5RawEuc k₁ k₂ k₃ y.1) =
          k5RawEuc k₁ k₂ k₃ ∘ Subtype.val := rfl
      rw [h1, h2, mfderiv_comp u hfd_euc.differentiableAt.mdifferentiableAt hsub,
        mfderiv_comp u hd_raw.mdifferentiableAt hsub, TauCeti.Manifold.mfderiv_subtype_val,
        mfderiv_eq_fderiv, mfderiv_eq_fderiv, hfd_euc.fderiv]
      rfl
  rw [hmat, det_mul_row_col r (fun _ ↦ 1) A]
  have hAdet : A.det = 0 := hval
  rw [hAdet, mul_zero]

end FunctionalDependenceK5

/-! ### 2. Maximal Superintegrability of `H_{k23}` and Proposition 3 (`H_{k234}`) -/

section Proposition3

/-- Block-diagonal `5 × 5` determinant helper with upper-left diagonal `(2, 4, 6)` and zero
upper-right `3 × 2` block. -/
theorem det_fin5_diag3 (r3 r4 : Fin 5 → ℝ) :
    (Matrix.of ![![2, 0, 0, 0, 0], ![0, 4, 0, 0, 0], ![0, 0, 6, 0, 0], r3, r4]).det =
      48 * (r3 3 * r4 4 - r3 4 * r4 3) := by
  let M5 : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of ![![2, 0, 0, 0, 0], ![0, 4, 0, 0, 0], ![0, 0, 6, 0, 0], r3, r4]
  let M4 : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![4, 0, 0, 0], ![0, 6, 0, 0],
      ![r3 1, r3 2, r3 3, r3 4], ![r4 1, r4 2, r4 3, r4 4]]
  let M3 : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![6, 0, 0], ![r3 2, r3 3, r3 4], ![r4 2, r4 3, r4 4]]
  let M2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![r3 3, r3 4], ![r4 3, r4 4]]
  have hsub5 : M5.submatrix Fin.succ Fin.succ = M4 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hsub4 : M4.submatrix Fin.succ Fin.succ = M3 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hsub3 : M3.submatrix Fin.succ Fin.succ = M2 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hd5 : M5.det = 2 * M4.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
    simp [M5, ← hsub5]
  have hd4 : M4.det = 4 * M3.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [M4, ← hsub4]
  have hd3 : M3.det = 6 * M2.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_three]
    simp [M3, ← hsub3]
  rw [hd5, hd4, hd3, Matrix.det_fin_two]
  simp [M2]; ring

private def eucW : Fin 5 → Phase3 :=
  ![(0, e3 0), (0, e3 1), (0, e3 2), (e3 0, 0), (e3 1, 0)]

private def eucWScale (b : Fin 3 → Bool) : Fin 5 → ℝ :=
  ![signCoord b 0, signCoord b 1, signCoord b 2, signCoord b 0, signCoord b 1]

private lemma eucW_cov (b : Fin 3 → Bool) (col : Fin 5) :
    eucW col = eucWScale b col • signReflect b (eucW col) := by
  fin_cases col
  · exact signReflect_snd_e3 b 0
  · exact signReflect_snd_e3 b 1
  · exact signReflect_snd_e3 b 2
  · exact signReflect_fst_e3 b 0
  · exact signReflect_fst_e3 b 1

private lemma eucWScale_ne (b : Fin 3 → Bool) (col : Fin 5) : eucWScale b col ≠ 0 := by
  fin_cases col <;> exact signCoord_ne_zero b _

private def eucRay (P : ℝ) : Phase3 := (!₂[1, 1, 1], P • !₂[1, 2, 3])

private lemma eucRay_mem_pos (P : ℝ) : eucRay P ∈ octantPhaseOctant (fun _ ↦ true) := by
  rw [mem_octantPhaseOctant_iff]; intro i; fin_cases i <;> norm_num [eucRay]

private lemma eucRay_coord_fst (P : ℝ) (i : Fin 3) : (eucRay P).1 i = 1 := by
  fin_cases i <;> rfl

private def eucQuadRow (k₁ c : ℝ) (i : Fin 3) : Fin 5 → Polynomial ℝ :=
  let vel : Fin 3 → ℝ := ![1, 2, 3]
  let a : ℝ := if i = 2 then 16 * k₁ else 4 * k₁
  ![if i = 0 then Polynomial.C (2 * vel 0) * Polynomial.X else 0,
    if i = 1 then Polynomial.C (2 * vel 1) * Polynomial.X else 0,
    if i = 2 then Polynomial.C (2 * vel 2) * Polynomial.X else 0,
    if i = 0 then Polynomial.C (a - 4 * c) else 0,
    if i = 1 then Polynomial.C (a - 4 * c) else 0]

private def eucK4Row (k₂ k₃ : ℝ) : Fin 5 → Polynomial ℝ :=
  ![Polynomial.C (-2) * Polynomial.X, Polynomial.C 2 * Polynomial.X, 0,
    Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C (4 * (k₃ - k₂)),
    Polynomial.C (-2) * Polynomial.X ^ 2 + Polynomial.C (4 * (k₂ - k₃))]

private def eucRL1Row (k₁ k₂ : ℝ) : Fin 5 → Polynomial ℝ :=
  ![Polynomial.C 1 * Polynomial.X, 0, Polynomial.C 1 * Polynomial.X,
    Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C (4 * k₁ + 4 * k₂), 0]

private def eucRL2Row (k₁ k₃ : ℝ) : Fin 5 → Polynomial ℝ :=
  ![0, Polynomial.C (-1) * Polynomial.X, Polynomial.C 2 * Polynomial.X,
    0, Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C (4 * k₁ + 4 * k₃)]

private def eucXpxRow : Fin 5 → Polynomial ℝ :=
  ![Polynomial.C 1, 0, 0, Polynomial.C 1 * Polynomial.X, 0]

private def eucYpyRow : Fin 5 → Polynomial ℝ :=
  ![0, Polynomial.C 1, 0, 0, Polynomial.C 2 * Polynomial.X]

private lemma coprod_innerSL_eucW (a b : E3) (col : Fin 5) :
    ((innerSL ℝ a).coprod (innerSL ℝ b)) (eucW col) = ![b 0, b 1, b 2, a 0, a 1] col := by
  fin_cases col <;> simp [eucW]

private lemma eval_eucQuadRow (k₁ k₂ k₃ k₄ P : ℝ) (i : Fin 3) (col : Fin 5) :
    fderiv ℝ (fun y ↦ k123Euc k₁ k₂ k₃ k₄ y i) (eucRay P) (eucW col) =
      Polynomial.eval P (eucQuadRow k₁ (![k₂, k₃, k₄] i) i col) := by
  have hx : (eucRay P).1 0 ≠ 0 := by rw [eucRay_coord_fst]; norm_num
  have hy : (eucRay P).1 1 ≠ 0 := by rw [eucRay_coord_fst]; norm_num
  have hz : (eucRay P).1 2 ≠ 0 := by rw [eucRay_coord_fst]; norm_num
  match i with
  | 0 =>
    rw [show (fun y ↦ k123Euc k₁ k₂ k₃ k₄ y 0) = k1Euc k₁ k₂ by ext y; simp [k123Euc_def]]
    rw [(hasFDerivAt_k1Euc k₁ k₂ hx).fderiv, coprod_innerSL_eucW]
    fin_cases col <;> simp [eucRay, eucQuadRow]
  | 1 =>
    rw [show (fun y ↦ k123Euc k₁ k₂ k₃ k₄ y 1) = k2Euc k₁ k₃ by ext y; simp [k123Euc_def]]
    rw [(hasFDerivAt_k2Euc k₁ k₃ hy).fderiv, coprod_innerSL_eucW]
    fin_cases col <;> simp [eucRay, eucQuadRow]; ring
  | 2 =>
    rw [show (fun y ↦ k123Euc k₁ k₂ k₃ k₄ y 2) = k3Euc k₁ k₄ by ext y; simp [k123Euc_def]]
    rw [(hasFDerivAt_k3Euc k₁ k₄ hz).fderiv, coprod_innerSL_eucW]
    fin_cases col <;> simp [eucRay, eucQuadRow]; ring

private lemma eval_eucK4Row (k₂ k₃ P : ℝ) (col : Fin 5) :
    fderiv ℝ (k4Aniso k₂ k₃) (eucRay P) (eucW col) =
      Polynomial.eval P (eucK4Row k₂ k₃ col) := by
  have hx : (eucRay P).1 0 ≠ 0 := by rw [eucRay_coord_fst]; norm_num
  have hy : (eucRay P).1 1 ≠ 0 := by rw [eucRay_coord_fst]; norm_num
  have heq : k4Aniso k₂ k₃ = centrifugalAng 0 1 k₂ k₃ :=
    funext fun u ↦ (k4Aniso_def k₂ k₃ u).trans (kj3_eq_centrifugalAng k₂ k₃ u)
  rw [heq, (hasFDerivAt_centrifugalAng 0 1 k₂ k₃ hx hy).fderiv, coprod_innerSL_eucW]
  fin_cases col <;> simp [eucRay, eucK4Row] <;> ring

private lemma eval_eucRL1Row (k₁ k₂ P : ℝ) (col : Fin 5) :
    fderiv ℝ (kRL1 k₁ k₂) (eucRay P) (eucW col) =
      Polynomial.eval P (eucRL1Row k₁ k₂ col) := by
  have hx : (eucRay P).1 0 ≠ 0 := by rw [eucRay_coord_fst]; norm_num
  rw [(hasFDerivAt_kRL1 k₁ k₂ hx).fderiv, coprod_innerSL_eucW]
  fin_cases col <;> simp [eucRay, eucRL1Row] <;> ring

private lemma eval_eucRL2Row (k₁ k₃ P : ℝ) (col : Fin 5) :
    fderiv ℝ (kRL2 k₁ k₃) (eucRay P) (eucW col) =
      Polynomial.eval P (eucRL2Row k₁ k₃ col) := by
  have hy : (eucRay P).1 1 ≠ 0 := by rw [eucRay_coord_fst]; norm_num
  rw [(hasFDerivAt_kRL2 k₁ k₃ hy).fderiv, coprod_innerSL_eucW]
  fin_cases col <;> simp [eucRay, eucRL2Row] <;> ring

private lemma eval_eucXpxRow (P : ℝ) (col : Fin 5) :
    fderiv ℝ xpxDivZ (eucRay P) (eucW col) = Polynomial.eval P (eucXpxRow col) := by
  have hz : (eucRay P).1 2 ≠ 0 := by rw [eucRay_coord_fst]; norm_num
  rw [(hasFDerivAt_xpxDivZ hz).fderiv, coprod_innerSL_eucW]
  fin_cases col <;> simp [eucRay, eucXpxRow]

private lemma eval_eucYpyRow (P : ℝ) (col : Fin 5) :
    fderiv ℝ ypyDivZ (eucRay P) (eucW col) = Polynomial.eval P (eucYpyRow col) := by
  have hz : (eucRay P).1 2 ≠ 0 := by rw [eucRay_coord_fst]; norm_num
  rw [(hasFDerivAt_ypyDivZ hz).fderiv, coprod_innerSL_eucW]
  fin_cases col <;> simp [eucRay, eucYpyRow]; ring

private lemma kRL1_eucRay (k₁ k₂ P : ℝ) :
    kRL1 k₁ k₂ (eucRay P) = Polynomial.eval P (Polynomial.C 2 * Polynomial.X ^ 2 +
      Polynomial.C (2 * k₁ - 2 * k₂)) := by
  simp [kRL1_def, eucRay]; ring

private lemma kRL2_eucRay (k₁ k₃ P : ℝ) :
    kRL2 k₁ k₃ (eucRay P) = Polynomial.eval P (Polynomial.C 2 * Polynomial.X ^ 2 +
      Polynomial.C (2 * k₁ - 2 * k₃)) := by
  simp [kRL2_def, eucRay]; ring

private lemma coeff_lt_zero_of_natDegree_le {p : Polynomial ℝ} {d k : ℕ}
    (hd : p.natDegree ≤ d) (hk : d < k) : p.coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd hk)

private lemma natDegree_C_le (a : ℝ) (n : ℕ) : (Polynomial.C a).natDegree ≤ n := by
  rw [Polynomial.natDegree_C]; exact Nat.zero_le n

private lemma natDegree_C_mul_X_le (a : ℝ) : (Polynomial.C a * Polynomial.X).natDegree ≤ 1 := by
  simpa using Polynomial.natDegree_C_mul_X_pow_le a 1

private lemma natDegree_C_mul_X_pow_add_C_le (a b : ℝ) (n : ℕ) :
    (Polynomial.C a * Polynomial.X ^ n + Polynomial.C b).natDegree ≤ n :=
  (Polynomial.natDegree_add_le _ _).trans
    (max_le (Polynomial.natDegree_C_mul_X_pow_le a n) (natDegree_C_le b n))

private lemma natDegree_mul_le_add {p q : Polynomial ℝ} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) : (p * q).natDegree ≤ a + b :=
  Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp hq)

private lemma natDegree_add_le_of_le {p q : Polynomial ℝ} {d : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) : (p + q).natDegree ≤ d :=
  (Polynomial.natDegree_add_le _ _).trans (max_le hp hq)

private lemma natDegree_eucRL1Row (k₁ k₂ : ℝ) (col : Fin 5) :
    (eucRL1Row k₁ k₂ col).natDegree ≤ 1 + (![0, 0, 0, 1, 1] : Fin 5 → ℕ) col := by
  fin_cases col
  · exact natDegree_C_mul_X_le 1
  · simp [eucRL1Row]
  · exact natDegree_C_mul_X_le 1
  · exact natDegree_C_mul_X_pow_add_C_le 3 (4 * k₁ + 4 * k₂) 2
  · simp [eucRL1Row]

private lemma natDegree_eucRL2Row (k₁ k₃ : ℝ) (col : Fin 5) :
    (eucRL2Row k₁ k₃ col).natDegree ≤ 1 + (![0, 0, 0, 1, 1] : Fin 5 → ℕ) col := by
  fin_cases col
  · simp [eucRL2Row]
  · exact natDegree_C_mul_X_le (-1)
  · exact natDegree_C_mul_X_le 2
  · simp [eucRL2Row]
  · exact natDegree_C_mul_X_pow_add_C_le 6 (4 * k₁ + 4 * k₃) 2

private lemma natDegree_eucXpxRow (col : Fin 5) :
    (eucXpxRow col).natDegree ≤ (![0, 0, 0, 1, 1] : Fin 5 → ℕ) col := by
  fin_cases col
  · simp [eucXpxRow]
  · simp [eucXpxRow]
  · simp [eucXpxRow]
  · exact natDegree_C_mul_X_le 1
  · simp [eucXpxRow]

private lemma natDegree_eucYpyRow (col : Fin 5) :
    (eucYpyRow col).natDegree ≤ (![0, 0, 0, 1, 1] : Fin 5 → ℕ) col := by
  fin_cases col
  · simp [eucYpyRow]
  · simp [eucYpyRow]
  · simp [eucYpyRow]
  · simp [eucYpyRow]
  · exact natDegree_C_mul_X_le 2

private lemma coeff_four_prod_quad (a b c d : ℝ) :
    ((Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b) *
      (Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C d)).coeff 4 = a * c := by
  have hexp : (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b) *
      (Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C d) =
      Polynomial.C (a * c) * Polynomial.X ^ 4 +
        (Polynomial.C (a * d + b * c) * Polynomial.X ^ 2 + Polynomial.C (b * d)) := by
    simp only [map_add, map_mul]; ring
  rw [hexp, Polynomial.coeff_add]
  have hlow : (Polynomial.C (a * d + b * c) * Polynomial.X ^ 2 +
      Polynomial.C (b * d)).coeff 4 = 0 :=
    coeff_lt_zero_of_natDegree_le (natDegree_C_mul_X_pow_add_C_le _ _ 2) (by omega)
  rw [hlow, add_zero, Polynomial.coeff_C_mul_X_pow]; norm_num

private lemma isMaximallySuperintegrable_octant_of_fifth (k₁ k₂ k₃ k₄ : ℝ)
    {G5 : Phase3 → ℝ} (hG5_an : ContDiffOn ℝ ω G5 octantPhaseDomain)
    (hG5_int : (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain).IsFirstIntegral
      (hamK234On k₁ k₂ k₃ k₄) (Set.domRestrict octantPhaseDomain G5))
    (rScale5 : (Fin 3 → Bool) → ℝ) (hr5_ne : ∀ b, rScale5 b ≠ 0)
    (hG5_cov : ∀ b u, G5 (signReflect b u) = rScale5 b * G5 u)
    (rdeg5 : ℕ) (row5 : Fin 5 → Polynomial ℝ)
    (hrow5_eval : ∀ P col, fderiv ℝ G5 (eucRay P) (eucW col) = Polynomial.eval P (row5 col))
    (hrow5_deg : ∀ col, (row5 col).natDegree ≤ rdeg5 + (![0, 0, 0, 1, 1] : Fin 5 → ℕ) col)
    (hdet5 : 4 * (row5 4).coeff (rdeg5 + 1) + 2 * (row5 3).coeff (rdeg5 + 1) ≠ 0) :
    Dynamics.IsMaximallySuperintegrable
      (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain)
      (hamK234On k₁ k₂ k₃ k₄)
      (k123EucOn k₁ k₂ k₃ k₄)
      (fun u (j : Fin 2) ↦ ![k4Aniso k₂ k₃ u.1, G5 u.1] j) := by
  let G₀ : Phase3 → Fin 2 → ℝ := fun u j ↦ ![k4Aniso k₂ k₃ u, G5 u] j
  let G : octantPhaseDomain → Fin 2 → ℝ := fun u j ↦ G₀ u.1 j
  let K₅₀ : Phase3 → Fin 5 → ℝ := fun u i ↦
    ![k1Euc k₁ k₂ u, k2Euc k₁ k₃ u, k3Euc k₁ k₄ u, k4Aniso k₂ k₃ u, G5 u] i
  let K₅ : octantPhaseDomain → Fin 5 → ℝ := fun u i ↦ K₅₀ u.1 i
  have hK₅₀_an : ContDiffOn ℝ ω K₅₀ octantPhaseDomain := by
    refine contDiffOn_pi.2 fun i ↦ ?_
    fin_cases i
    · exact contDiffOn_k1Euc k₁ k₂
    · exact contDiffOn_k2Euc k₁ k₃
    · exact contDiffOn_k3Euc k₁ k₄
    · exact contDiffOn_k4Aniso k₂ k₃
    · exact hG5_an
  let rDeg : Fin 5 → ℕ := ![1, 1, 1, 1, rdeg5]
  let cDeg : Fin 5 → ℕ := ![0, 0, 0, 1, 1]
  let M : Matrix (Fin 5) (Fin 5) (Polynomial ℝ) := Matrix.of
    ![eucQuadRow k₁ k₂ 0, eucQuadRow k₁ k₃ 1, eucQuadRow k₁ k₄ 2, eucK4Row k₂ k₃, row5]
  have hM_deg : ∀ r col k, rDeg r + cDeg col < k → (M r col).coeff k = 0 := by
    intro r col k hk
    have hnd : (M r col).natDegree ≤ rDeg r + cDeg col := by
      fin_cases r
      · fin_cases col
        · exact natDegree_C_mul_X_le _
        · simp [M, eucQuadRow]
        · simp [M, eucQuadRow]
        · exact natDegree_C_le _ _
        · simp [M, eucQuadRow]
      · fin_cases col
        · simp [M, eucQuadRow]
        · exact natDegree_C_mul_X_le _
        · simp [M, eucQuadRow]
        · simp [M, eucQuadRow]
        · exact natDegree_C_le _ _
      · fin_cases col
        · simp [M, eucQuadRow]
        · simp [M, eucQuadRow]
        · exact natDegree_C_mul_X_le _
        · simp [M, eucQuadRow]
        · simp [M, eucQuadRow]
      · fin_cases col
        · exact natDegree_C_mul_X_le _
        · exact natDegree_C_mul_X_le _
        · simp [M, eucK4Row]
        · exact natDegree_C_mul_X_pow_add_C_le _ _ 2
        · exact natDegree_C_mul_X_pow_add_C_le _ _ 2
      · exact hrow5_deg col
    exact coeff_lt_zero_of_natDegree_le hnd hk
  have hlead_eq : (Matrix.of fun r col ↦ (M r col).coeff (rDeg r + cDeg col)) =
      Matrix.of ![![2, 0, 0, 0, 0], ![0, 4, 0, 0, 0], ![0, 0, 6, 0, 0],
        ![-2, 2, 0, 4, -2], fun col ↦ (row5 col).coeff (rdeg5 + cDeg col)] := by
    ext r col
    fin_cases r
    · fin_cases col <;> simp [M, rDeg, cDeg, eucQuadRow, Polynomial.coeff_C]
    · fin_cases col <;> simp [M, rDeg, cDeg, eucQuadRow, Polynomial.coeff_C]; norm_num
    · fin_cases col <;> simp [M, rDeg, cDeg, eucQuadRow, Polynomial.coeff_C]; norm_num
    · fin_cases col <;> simp [M, rDeg, cDeg, eucK4Row, Polynomial.coeff_C]
    · simp [M, rDeg, cDeg]
  have hlead_det : (Matrix.of fun r col ↦ (M r col).coeff (rDeg r + cDeg col)).det ≠ 0 := by
    rw [hlead_eq, det_fin5_diag3]
    change 48 * (4 * (row5 4).coeff (rdeg5 + 1) - (-2) * (row5 3).coeff (rdeg5 + 1)) ≠ 0
    have hval : 48 * (4 * (row5 4).coeff (rdeg5 + 1) - (-2) * (row5 3).coeff (rdeg5 + 1)) =
        48 * (4 * (row5 4).coeff (rdeg5 + 1) + 2 * (row5 3).coeff (rdeg5 + 1)) := by ring
    rw [hval]
    exact mul_ne_zero (by norm_num) hdet5
  obtain ⟨P, hP_det⟩ := Dynamics.exists_eval_det_ne_zero_of_weighted_lead_det_ne_zero
    5 rDeg cDeg M hM_deg hlead_det
  have hzt_mem : eucRay P ∈ octantPhaseDomain :=
    octantPhaseOctant_subset _ (eucRay_mem_pos P)
  have hdiffK : ∀ r : Fin 5, DifferentiableAt ℝ (fun y ↦ K₅₀ y r) (eucRay P) := fun r ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) r).differentiableAt.comp (eucRay P)
      (((hK₅₀_an.of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)).contDiffAt
        (octantPhaseDomain.isOpen.mem_nhds hzt_mem)).differentiableAt (by simp))
  have hmat_eval : (fun r col : Fin 5 ↦ fderiv ℝ K₅₀ (eucRay P) (eucW col) r) =
      M.map (Polynomial.evalRingHom P) := by
    ext r col
    rw [fderiv_pi hdiffK, ContinuousLinearMap.pi_apply]
    fin_cases r
    · simpa [K₅₀, M, k123Euc_def] using eval_eucQuadRow k₁ k₂ k₃ k₄ P 0 col
    · simpa [K₅₀, M, k123Euc_def] using eval_eucQuadRow k₁ k₂ k₃ k₄ P 1 col
    · simpa [K₅₀, M, k123Euc_def] using eval_eucQuadRow k₁ k₂ k₃ k₄ P 2 col
    · simpa [K₅₀, M] using eval_eucK4Row k₂ k₃ P col
    · simpa [K₅₀, M] using hrow5_eval P col
  have hdet_pos : Matrix.det (fun r col : Fin 5 ↦ fderiv ℝ K₅₀ (eucRay P) (eucW col) r) ≠ 0 := by
    rw [hmat_eval]; exact hP_det
  have hdet_all_set := signReflect_fderiv_det_ne_zero (P := fun _ : E3 ↦ True) K₅₀ hK₅₀_an
    (fun b ↦ by rw [← octantPhaseOctant_def]; exact octantPhaseOctant_subset b)
    (fun _ _ _ ↦ trivial)
    (fun b r ↦ ![1, 1, 1, 1, rScale5 b] r)
    (fun b r ↦ by fin_cases r <;> simp [hr5_ne b])
    (fun b u r ↦ by
      fin_cases r
      · simpa [K₅₀, k123Euc_def] using k123Euc_signReflect k₁ k₂ k₃ k₄ b u 0
      · simpa [K₅₀, k123Euc_def] using k123Euc_signReflect k₁ k₂ k₃ k₄ b u 1
      · simpa [K₅₀, k123Euc_def] using k123Euc_signReflect k₁ k₂ k₃ k₄ b u 2
      · simpa [K₅₀, k4Aniso_def, kj3_eq_centrifugalAng] using
          centrifugalAng_signReflect 0 1 k₂ k₃ b u
      · simpa [K₅₀] using hG5_cov b u)
    eucW eucWScale eucW_cov eucWScale_ne
    (by rw [← octantPhaseOctant_def]; exact eucRay_mem_pos P) hdet_pos
  have hdet_all : ∀ b : Fin 3 → Bool, ∃ z ∈ octantPhaseOctant b,
      Matrix.det (fun r col : Fin 5 ↦ fderiv ℝ K₅₀ z (eucW col) r) ≠ 0 := fun b ↦ by
    rw [octantPhaseOctant_def]; exact hdet_all_set b
  have hK₅_dense : Dense {u : octantPhaseDomain |
      TauCeti.IsRegularPoint 𝓘(ℝ, Phase3) 𝓘(ℝ, Fin 5 → ℝ) K₅ u} :=
    Dynamics.dense_setOf_isRegularPoint_of_analytic octantPhaseDomain K₅₀ hK₅₀_an K₅
      (fun _ ↦ rfl) eucW octantPhaseOctant isOpen_octantPhaseOctant
      isPreconnected_octantPhaseOctant octantPhaseOctant_subset
      octantPhaseDomain_subset_iUnion hdet_all
  have hdense : Dense {u : octantPhaseDomain |
      TauCeti.IsRegularPoint 𝓘(ℝ, Phase3) 𝓘(ℝ, Fin 3 ⊕ Fin 2 → ℝ)
        (Dynamics.joinIntegrals (k123EucOn k₁ k₂ k₃ k₄) G) u} := by
    refine hK₅_dense.mono fun u hu ↦ ?_
    rw [Set.mem_ofPred_eq, TauCeti.isRegularPoint_iff] at hu ⊢
    let e : (Fin 5 → ℝ) →L[ℝ] (Fin 3 ⊕ Fin 2 → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x s ↦ x (finSumFinEquiv (m := 3) (n := 2) s)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    have he_surj : Function.Surjective e := fun y ↦
      ⟨fun i ↦ y ((finSumFinEquiv (m := 3) (n := 2)).symm i), by ext s; simp [e]⟩
    have hjoin : Dynamics.joinIntegrals (k123EucOn k₁ k₂ k₃ k₄) G = e ∘ K₅ := by
      ext z (i | j)
      · fin_cases i <;> (simp [e, K₅, K₅₀, k123EucOn_apply, k123Euc_def]; rfl)
      · fin_cases j <;> rfl
    have hK₅_diff : MDifferentiableAt 𝓘(ℝ, Phase3) 𝓘(ℝ, Fin 5 → ℝ) K₅ u :=
      (contMDiff_on_open hK₅₀_an u).mdifferentiableAt (by simp)
    rw [hjoin, mfderiv_comp u e.hasMFDerivAt.mdifferentiableAt hK₅_diff, e.hasMFDerivAt.mfderiv]
    exact he_surj.comp hu
  exact {
    integrable := isIntegrableSystem_k123Euc k₁ k₂ k₃ k₄
    contMDiff_hamiltonian := by
      rw [show hamK234On k₁ k₂ k₃ k₄ = fun u : octantPhaseDomain ↦ hamK234 k₁ k₂ k₃ k₄ u.1 from
        funext (hamK234On_apply k₁ k₂ k₃ k₄)]
      exact contMDiff_on_open (contDiffOn_hamK234 k₁ k₂ k₃ k₄)
    isFirstIntegral_involutive := isFirstIntegral_k123Euc k₁ k₂ k₃ k₄
    contMDiff_additional := by
      refine contMDiff_pi_module_iff.2 fun j ↦ ?_
      fin_cases j
      · exact contMDiff_on_open (contDiffOn_k4Aniso k₂ k₃)
      · exact contMDiff_on_open hG5_an
    isFirstIntegral_additional := fun j ↦ by
      fin_cases j
      · exact isFirstIntegral_k4Aniso_hamK234 k₁ k₂ k₃ k₄
      · exact hG5_int
    dense_setOf_isRegularPoint := hdense
    card_additional_pos := by simp
    card_sum_eq := by simp
  }

/-- **Maximal superintegrability of `H_{k23}` via `K_{RL1}` (Section 3.1, Eqs. (18)–(21)).** -/
theorem isMaximallySuperintegrable_hamK23_kRL1 (k₁ k₂ k₃ : ℝ) :
    Dynamics.IsMaximallySuperintegrable
      (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain)
      (hamK23On k₁ k₂ k₃)
      (k123EucOn k₁ k₂ k₃ 0)
      (fun u (j : Fin 2) ↦ ![k4Aniso k₂ k₃ u.1, kRL1 k₁ k₂ u.1] j) := by
  rw [← hamK234On_zero_eq_hamK23On]
  refine isMaximallySuperintegrable_octant_of_fifth k₁ k₂ k₃ 0 (contDiffOn_kRL1 k₁ k₂)
    (by rw [hamK234On_zero_eq_hamK23On]; exact isFirstIntegral_kRL1_hamK23 k₁ k₂ k₃)
    (fun b ↦ signCoord b 2) (fun b ↦ signCoord_ne_zero b 2) (kRL1_signReflect k₁ k₂)
    1 (eucRL1Row k₁ k₂) (eval_eucRL1Row k₁ k₂) (natDegree_eucRL1Row k₁ k₂) ?_
  have h3 : (eucRL1Row k₁ k₂ 3).coeff 2 = 3 := by simp [eucRL1Row]
  have h4 : (eucRL1Row k₁ k₂ 4).coeff 2 = 0 := by simp [eucRL1Row]
  rw [h3, h4]; norm_num

/-- **Maximal superintegrability of `H_{k23}` via `K_{RL2}` (Section 3.1, Eqs. (18)–(21)).** -/
theorem isMaximallySuperintegrable_hamK23_kRL2 (k₁ k₂ k₃ : ℝ) :
    Dynamics.IsMaximallySuperintegrable
      (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain)
      (hamK23On k₁ k₂ k₃)
      (k123EucOn k₁ k₂ k₃ 0)
      (fun u (j : Fin 2) ↦ ![k4Aniso k₂ k₃ u.1, kRL2 k₁ k₃ u.1] j) := by
  rw [← hamK234On_zero_eq_hamK23On]
  refine isMaximallySuperintegrable_octant_of_fifth k₁ k₂ k₃ 0 (contDiffOn_kRL2 k₁ k₃)
    (by rw [hamK234On_zero_eq_hamK23On]; exact isFirstIntegral_kRL2_hamK23 k₁ k₂ k₃)
    (fun b ↦ signCoord b 2) (fun b ↦ signCoord_ne_zero b 2) (kRL2_signReflect k₁ k₃)
    1 (eucRL2Row k₁ k₃) (eval_eucRL2Row k₁ k₃) (natDegree_eucRL2Row k₁ k₃) ?_
  have h3 : (eucRL2Row k₁ k₃ 3).coeff 2 = 0 := by simp [eucRL2Row]
  have h4 : (eucRL2Row k₁ k₃ 4).coeff 2 = 6 := by simp [eucRL2Row]
  rw [h3, h4]; norm_num

/-- **Proposition 3 (via `K_{6a}`).** For all `k₁, k₂, k₃, k₄ : ℝ`, `H_{k234}` is maximally
superintegrable on `octantPhaseDomain` with involutive triple `(K₁, K₂, K₃)` and additional
integrals `(K₄, K_{6a})`. -/
theorem prop3_isMaximallySuperintegrable_k6a (k₁ k₂ k₃ k₄ : ℝ) :
    Dynamics.IsMaximallySuperintegrable
      (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain)
      (hamK234On k₁ k₂ k₃ k₄)
      (k123EucOn k₁ k₂ k₃ k₄)
      (fun u (j : Fin 2) ↦ ![k4Aniso k₂ k₃ u.1, k6aEuc k₁ k₂ k₃ k₄ u.1] j) := by
  let pRL1 : Polynomial ℝ := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (2 * k₁ - 2 * k₂)
  let pRL2 : Polynomial ℝ := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (2 * k₁ - 2 * k₃)
  let row5 : Fin 5 → Polynomial ℝ := fun col ↦
    pRL1 * eucRL2Row k₁ k₃ col + pRL2 * eucRL1Row k₁ k₂ col +
      Polynomial.C (2 * k₄) * (Polynomial.C 1 * Polynomial.X * eucYpyRow col +
        Polynomial.C 2 * Polynomial.X * eucXpxRow col)
  refine isMaximallySuperintegrable_octant_of_fifth k₁ k₂ k₃ k₄
    (contDiffOn_k6aEuc k₁ k₂ k₃ k₄) (isFirstIntegral_k6aEuc k₁ k₂ k₃ k₄)
    (fun _ ↦ 1) (fun _ ↦ one_ne_zero)
    (fun b u ↦ by
      simp only [one_mul, k6aEuc_def, kRL1_signReflect, kRL2_signReflect, xpxDivZ_signReflect,
        ypyDivZ_signReflect]
      linear_combination (kRL1 k₁ k₂ u * kRL2 k₁ k₃ u +
        2 * k₄ * xpxDivZ u * ypyDivZ u) * signCoord_sq b 2)
    3 row5 (fun P col ↦ ?_) (fun col ↦ ?_) ?_
  · have hmem : eucRay P ∈ octantPhaseDomain := octantPhaseOctant_subset _ (eucRay_mem_pos P)
    have h1 := (hasFDerivAt_kRL1 k₁ k₂ (octantPhaseDomain_coord_ne_zero hmem 0)).differentiableAt
    have h2 := (hasFDerivAt_kRL2 k₁ k₃ (octantPhaseDomain_coord_ne_zero hmem 1)).differentiableAt
    have hx := (hasFDerivAt_xpxDivZ (octantPhaseDomain_coord_ne_zero hmem 2)).differentiableAt
    have hy := (hasFDerivAt_ypyDivZ (octantPhaseDomain_coord_ne_zero hmem 2)).differentiableAt
    have hfun : k6aEuc k₁ k₂ k₃ k₄ =
        kRL1 k₁ k₂ * kRL2 k₁ k₃ + (fun y ↦ 2 * k₄ * xpxDivZ y) * ypyDivZ :=
      funext (k6aEuc_def k₁ k₂ k₃ k₄)
    rw [hfun, ((h1.hasFDerivAt.mul h2.hasFDerivAt).add
      ((hx.hasFDerivAt.const_mul (2 * k₄)).mul hy.hasFDerivAt)).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, eval_eucRL1Row, eval_eucRL2Row,
      eval_eucXpxRow, eval_eucYpyRow, kRL1_eucRay, kRL2_eucRay]
    have hxval : xpxDivZ (eucRay P) = P := by simp [xpxDivZ_def, eucRay]
    have hyval : ypyDivZ (eucRay P) = 2 * P := by simp [ypyDivZ_def, eucRay]; ring
    rw [hxval, hyval]
    simp only [row5, pRL1, pRL2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    ring
  · have hp1 : pRL1.natDegree ≤ 2 := natDegree_C_mul_X_pow_add_C_le _ _ 2
    have hp2 : pRL2.natDegree ≤ 2 := natDegree_C_mul_X_pow_add_C_le _ _ 2
    have ht1 : (pRL1 * eucRL2Row k₁ k₃ col).natDegree ≤ 3 + (![0, 0, 0, 1, 1] : Fin 5 → ℕ) col :=
      (natDegree_mul_le_add hp1 (natDegree_eucRL2Row k₁ k₃ col)).trans (by omega)
    have ht2 : (pRL2 * eucRL1Row k₁ k₂ col).natDegree ≤ 3 + (![0, 0, 0, 1, 1] : Fin 5 → ℕ) col :=
      (natDegree_mul_le_add hp2 (natDegree_eucRL1Row k₁ k₂ col)).trans (by omega)
    have ht3 : (Polynomial.C (2 * k₄) * (Polynomial.C 1 * Polynomial.X * eucYpyRow col +
        Polynomial.C 2 * Polynomial.X * eucXpxRow col)).natDegree ≤
        3 + (![0, 0, 0, 1, 1] : Fin 5 → ℕ) col := by
      refine (natDegree_mul_le_add (natDegree_C_le (2 * k₄) 0)
        (natDegree_add_le_of_le
          (natDegree_mul_le_add (natDegree_C_mul_X_le 1) (natDegree_eucYpyRow col))
          (natDegree_mul_le_add (natDegree_C_mul_X_le 2) (natDegree_eucXpxRow col)))).trans
        (by omega)
    exact natDegree_add_le_of_le (natDegree_add_le_of_le ht1 ht2) ht3
  · have h3 : (row5 3).coeff 4 = 6 := by
      change (pRL1 * 0 + pRL2 * (Polynomial.C 3 * Polynomial.X ^ 2 +
          Polynomial.C (4 * k₁ + 4 * k₂)) +
        Polynomial.C (2 * k₄) * (Polynomial.C 1 * Polynomial.X * 0 +
          Polynomial.C 2 * Polynomial.X * (Polynomial.C 1 * Polynomial.X))).coeff 4 = 6
      rw [mul_zero, zero_add, mul_zero, zero_add, Polynomial.coeff_add]
      have hrem : (Polynomial.C (2 * k₄) *
          (Polynomial.C 2 * Polynomial.X * (Polynomial.C 1 * Polynomial.X))).coeff 4 = 0 :=
        coeff_lt_zero_of_natDegree_le
          (natDegree_mul_le_add (natDegree_C_le _ 0)
            (natDegree_mul_le_add (natDegree_C_mul_X_le 2) (natDegree_C_mul_X_le 1))) (by omega)
      rw [hrem, add_zero, coeff_four_prod_quad]; norm_num
    have h4 : (row5 4).coeff 4 = 12 := by
      change (pRL1 * (Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C (4 * k₁ + 4 * k₃)) +
          pRL2 * 0 +
        Polynomial.C (2 * k₄) * (Polynomial.C 1 * Polynomial.X * (Polynomial.C 2 * Polynomial.X) +
          Polynomial.C 2 * Polynomial.X * 0)).coeff 4 = 12
      rw [mul_zero, add_zero, mul_zero, add_zero, Polynomial.coeff_add]
      have hrem : (Polynomial.C (2 * k₄) *
          (Polynomial.C 1 * Polynomial.X * (Polynomial.C 2 * Polynomial.X))).coeff 4 = 0 :=
        coeff_lt_zero_of_natDegree_le
          (natDegree_mul_le_add (natDegree_C_le _ 0)
            (natDegree_mul_le_add (natDegree_C_mul_X_le 1) (natDegree_C_mul_X_le 2))) (by omega)
      rw [hrem, add_zero, coeff_four_prod_quad]; norm_num
    rw [h3, h4]; norm_num

/-- **Proposition 3 (via `K_{6b}`).** For all `k₁, k₂, k₃, k₄ : ℝ`, `H_{k234}` is maximally
superintegrable on `octantPhaseDomain` with involutive triple `(K₁, K₂, K₃)` and additional
integrals `(K₄, K_{6b})`. -/
theorem prop3_isMaximallySuperintegrable_k6b (k₁ k₂ k₃ k₄ : ℝ) :
    Dynamics.IsMaximallySuperintegrable
      (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain)
      (hamK234On k₁ k₂ k₃ k₄)
      (k123EucOn k₁ k₂ k₃ k₄)
      (fun u (j : Fin 2) ↦ ![k4Aniso k₂ k₃ u.1, k6bEuc k₁ k₂ k₄ u.1] j) := by
  let pRL1 : Polynomial ℝ := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (2 * k₁ - 2 * k₂)
  let row5 : Fin 5 → Polynomial ℝ := fun col ↦
    Polynomial.C 2 * pRL1 * eucRL1Row k₁ k₂ col +
      Polynomial.C (4 * k₄) * Polynomial.X * eucXpxRow col
  refine isMaximallySuperintegrable_octant_of_fifth k₁ k₂ k₃ k₄
    (contDiffOn_k6bEuc k₁ k₂ k₄) (isFirstIntegral_k6bEuc k₁ k₂ k₃ k₄)
    (fun _ ↦ 1) (fun _ ↦ one_ne_zero)
    (fun b u ↦ by
      simp only [one_mul, k6bEuc_def, kRL1_signReflect, xpxDivZ_signReflect, mul_pow,
        signCoord_sq, one_mul])
    3 row5 (fun P col ↦ ?_) (fun col ↦ ?_) ?_
  · have hmem : eucRay P ∈ octantPhaseDomain := octantPhaseOctant_subset _ (eucRay_mem_pos P)
    have h1 := (hasFDerivAt_kRL1 k₁ k₂ (octantPhaseDomain_coord_ne_zero hmem 0)).differentiableAt
    have hx := (hasFDerivAt_xpxDivZ (octantPhaseDomain_coord_ne_zero hmem 2)).differentiableAt
    have hfun : k6bEuc k₁ k₂ k₄ =
        (fun y ↦ kRL1 k₁ k₂ y ^ 2) + (fun y ↦ 2 * k₄ * xpxDivZ y ^ 2) :=
      funext (k6bEuc_def k₁ k₂ k₄)
    rw [hfun, ((h1.hasFDerivAt.pow 2).add ((hx.hasFDerivAt.pow 2).const_mul (2 * k₄))).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, eval_eucRL1Row, eval_eucXpxRow,
      kRL1_eucRay]
    have hxval : xpxDivZ (eucRay P) = P := by simp [xpxDivZ_def, eucRay]
    rw [hxval]
    simp only [row5, pRL1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    ring
  · have hp1 : (Polynomial.C 2 * pRL1).natDegree ≤ 2 :=
      (natDegree_mul_le_add (natDegree_C_le 2 0)
        (natDegree_C_mul_X_pow_add_C_le _ _ 2)).trans (by omega)
    have ht1 : (Polynomial.C 2 * pRL1 * eucRL1Row k₁ k₂ col).natDegree ≤
        3 + (![0, 0, 0, 1, 1] : Fin 5 → ℕ) col :=
      (natDegree_mul_le_add hp1 (natDegree_eucRL1Row k₁ k₂ col)).trans (by omega)
    have ht2 : (Polynomial.C (4 * k₄) * Polynomial.X * eucXpxRow col).natDegree ≤
        3 + (![0, 0, 0, 1, 1] : Fin 5 → ℕ) col :=
      (natDegree_mul_le_add (natDegree_C_mul_X_le (4 * k₄))
        (natDegree_eucXpxRow col)).trans (by omega)
    exact natDegree_add_le_of_le ht1 ht2
  · have h3 : (row5 3).coeff 4 = 12 := by
      change (Polynomial.C 2 * pRL1 * (Polynomial.C 3 * Polynomial.X ^ 2 +
          Polynomial.C (4 * k₁ + 4 * k₂)) +
        Polynomial.C (4 * k₄) * Polynomial.X * (Polynomial.C 1 * Polynomial.X)).coeff 4 = 12
      have hrem : (Polynomial.C (4 * k₄) * Polynomial.X * (Polynomial.C 1 * Polynomial.X)).coeff 4 =
          0 := coeff_lt_zero_of_natDegree_le
        (natDegree_mul_le_add (natDegree_C_mul_X_le (4 * k₄)) (natDegree_C_mul_X_le 1)) (by omega)
      rw [Polynomial.coeff_add, hrem, add_zero, mul_assoc, Polynomial.coeff_C_mul,
        coeff_four_prod_quad]; norm_num
    have h4 : (row5 4).coeff 4 = 0 := by simp [row5, eucRL1Row, eucXpxRow]
    rw [h3, h4]; norm_num

/-- **Proposition 3 (via `K_{6c}`).** For all `k₁, k₂, k₃, k₄ : ℝ`, `H_{k234}` is maximally
superintegrable on `octantPhaseDomain` with involutive triple `(K₁, K₂, K₃)` and additional
integrals `(K₄, K_{6c})`. -/
theorem prop3_isMaximallySuperintegrable_k6c (k₁ k₂ k₃ k₄ : ℝ) :
    Dynamics.IsMaximallySuperintegrable
      (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain)
      (hamK234On k₁ k₂ k₃ k₄)
      (k123EucOn k₁ k₂ k₃ k₄)
      (fun u (j : Fin 2) ↦ ![k4Aniso k₂ k₃ u.1, k6cEuc k₁ k₃ k₄ u.1] j) := by
  let pRL2 : Polynomial ℝ := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (2 * k₁ - 2 * k₃)
  let row5 : Fin 5 → Polynomial ℝ := fun col ↦
    Polynomial.C 2 * pRL2 * eucRL2Row k₁ k₃ col +
      Polynomial.C (8 * k₄) * Polynomial.X * eucYpyRow col
  refine isMaximallySuperintegrable_octant_of_fifth k₁ k₂ k₃ k₄
    (contDiffOn_k6cEuc k₁ k₃ k₄) (isFirstIntegral_k6cEuc k₁ k₂ k₃ k₄)
    (fun _ ↦ 1) (fun _ ↦ one_ne_zero)
    (fun b u ↦ by
      simp only [one_mul, k6cEuc_def, kRL2_signReflect, ypyDivZ_signReflect, mul_pow,
        signCoord_sq, one_mul])
    3 row5 (fun P col ↦ ?_) (fun col ↦ ?_) ?_
  · have hmem : eucRay P ∈ octantPhaseDomain := octantPhaseOctant_subset _ (eucRay_mem_pos P)
    have h2 := (hasFDerivAt_kRL2 k₁ k₃ (octantPhaseDomain_coord_ne_zero hmem 1)).differentiableAt
    have hy := (hasFDerivAt_ypyDivZ (octantPhaseDomain_coord_ne_zero hmem 2)).differentiableAt
    have hfun : k6cEuc k₁ k₃ k₄ =
        (fun y ↦ kRL2 k₁ k₃ y ^ 2) + (fun y ↦ 2 * k₄ * ypyDivZ y ^ 2) :=
      funext (k6cEuc_def k₁ k₃ k₄)
    rw [hfun, ((h2.hasFDerivAt.pow 2).add ((hy.hasFDerivAt.pow 2).const_mul (2 * k₄))).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, eval_eucRL2Row, eval_eucYpyRow,
      kRL2_eucRay]
    have hyval : ypyDivZ (eucRay P) = 2 * P := by simp [ypyDivZ_def, eucRay]; ring
    rw [hyval]
    simp only [row5, pRL2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    ring
  · have hp2 : (Polynomial.C 2 * pRL2).natDegree ≤ 2 :=
      (natDegree_mul_le_add (natDegree_C_le 2 0)
        (natDegree_C_mul_X_pow_add_C_le _ _ 2)).trans (by omega)
    have ht1 : (Polynomial.C 2 * pRL2 * eucRL2Row k₁ k₃ col).natDegree ≤
        3 + (![0, 0, 0, 1, 1] : Fin 5 → ℕ) col :=
      (natDegree_mul_le_add hp2 (natDegree_eucRL2Row k₁ k₃ col)).trans (by omega)
    have ht2 : (Polynomial.C (8 * k₄) * Polynomial.X * eucYpyRow col).natDegree ≤
        3 + (![0, 0, 0, 1, 1] : Fin 5 → ℕ) col :=
      (natDegree_mul_le_add (natDegree_C_mul_X_le (8 * k₄))
        (natDegree_eucYpyRow col)).trans (by omega)
    exact natDegree_add_le_of_le ht1 ht2
  · have h3 : (row5 3).coeff 4 = 0 := by simp [row5, eucRL2Row, eucYpyRow]
    have h4 : (row5 4).coeff 4 = 24 := by
      change (Polynomial.C 2 * pRL2 * (Polynomial.C 6 * Polynomial.X ^ 2 +
          Polynomial.C (4 * k₁ + 4 * k₃)) +
        Polynomial.C (8 * k₄) * Polynomial.X * (Polynomial.C 2 * Polynomial.X)).coeff 4 = 24
      have hrem : (Polynomial.C (8 * k₄) * Polynomial.X * (Polynomial.C 2 * Polynomial.X)).coeff 4 =
          0 := coeff_lt_zero_of_natDegree_le
        (natDegree_mul_le_add (natDegree_C_mul_X_le (8 * k₄)) (natDegree_C_mul_X_le 2)) (by omega)
      rw [Polynomial.coeff_add, hrem, add_zero, mul_assoc, Polynomial.coeff_C_mul,
        coeff_four_prod_quad]; norm_num
    rw [h3, h4]; norm_num

end Proposition3

end Papers.arxiv_2109_04937

end
