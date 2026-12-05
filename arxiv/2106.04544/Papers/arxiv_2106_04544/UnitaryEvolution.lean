module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Barrett, Isaac Goldbring,
   "Everettian mechanics with hyperfinitely many worlds", arXiv:2106.04544 (v1),
   https://arxiv.org/abs/2106.04544. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04544.LoebSpectralTransfer

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Internal and Nonstandard Hull Unitary Evolution

Formalizes the stagewise unitary exponential `e^{-it B_i}`, the internal unitary evolution
`V_t = e^{-it B}` (`main.tex:338, 386`), its descent `e^{-it °B}` to `NonstandardHull H_hyp`,
the one-parameter group laws, and commutativity with the hull resolvent `(°B + i)⁻¹`.
-/

@[expose] public section

open Filter Set Submodule TopologicalSpace MeasureTheory TauCeti
open scoped Topology ENNReal InnerProductSpace LinearPMap

namespace Papers.arxiv_2106_04544

universe u v

/-! ### Stagewise unitary exponential and elementary derivative bounds -/

section UnitaryEvolution

variable {I : Type u} {U : Ultrafilter I}
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma orthonormalBasis_norm_sum_sq {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (b : OrthonormalBasis (Fin n) ℂ V) (c : Fin n → ℂ) :
    ‖∑ k : Fin n, c k • b k‖ ^ 2 = ∑ k : Fin n, ‖c k‖ ^ 2 := by
  have h1 : (b.repr (∑ k : Fin n, c k • b k)).ofLp = c := by
    ext k
    simp only [map_sum, map_smul, b.repr_self]
    simp [Pi.single_apply]
  rw [← b.repr.norm_map, PiLp.norm_sq_eq_of_L2, h1]

/-- Stagewise unitary exponential `e^{-it T}` on a finite-dimensional inner product space `V`
when `T` is symmetric (defaulting to `LinearMap.id` otherwise). -/
noncomputable def stageUnitaryExp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (t : ℝ) (T : V →ₗ[ℂ] V) : V →ₗ[ℂ] V := by
  classical
  exact if h : FiniteDimensional ℂ V ∧ T.IsSymmetric then
    have : FiniteDimensional ℂ V := h.1
    let n := Module.finrank ℂ V
    let b : OrthonormalBasis (Fin n) ℂ V := h.2.eigenvectorBasis rfl
    let ev : Fin n → ℝ := h.2.eigenvalues rfl
    { toFun := fun v ↦
        ∑ k : Fin n, (Complex.exp (-Complex.I * (t : ℂ) * (ev k : ℂ)) * b.repr v k) • b k
      map_add' := fun u v ↦ by
        simp_rw [map_add, PiLp.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, PiLp.smul_apply, smul_eq_mul, smul_smul]
        congr 1
        ring }
  else LinearMap.id

lemma stageUnitaryExp_apply_eigenvector {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {T : V →ₗ[ℂ] V} (hfd : FiniteDimensional ℂ V)
    (hsym : T.IsSymmetric) (t : ℝ) (v : V) :
    stageUnitaryExp t T v =
      ∑ k : Fin (Module.finrank ℂ V),
        (Complex.exp (-Complex.I * (t : ℂ) * (hsym.eigenvalues rfl k : ℂ)) *
          (hsym.eigenvectorBasis rfl).repr v k) • (hsym.eigenvectorBasis rfl) k := by
  classical
  rw [stageUnitaryExp]
  split_ifs with h
  · dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  · exact False.elim (h ⟨hfd, hsym⟩)

private lemma norm_exp_neg_I_mul_real (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

theorem norm_stageUnitaryExp_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {T : V →ₗ[ℂ] V} (hfd : FiniteDimensional ℂ V) (hsym : T.IsSymmetric) (t : ℝ) (v : V) :
    ‖stageUnitaryExp t T v‖ = ‖v‖ := by
  rw [stageUnitaryExp_apply_eigenvector hfd hsym]
  set b := hsym.eigenvectorBasis rfl
  set ev := hsym.eigenvalues rfl
  have hsq : ‖∑ k : Fin (Module.finrank ℂ V),
      (Complex.exp (-Complex.I * (t : ℂ) * (ev k : ℂ)) * b.repr v k) • b k‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [orthonormalBasis_norm_sum_sq]
    have hv : ∑ k : Fin (Module.finrank ℂ V), ‖b.repr v k‖ ^ 2 = ‖v‖ ^ 2 := by
      have hsum := orthonormalBasis_norm_sum_sq b (fun k ↦ b.repr v k)
      rw [b.sum_repr v] at hsum
      exact hsum.symm
    rw [← hv]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [norm_mul, show (-Complex.I * (t : ℂ) * (ev k : ℂ)) = -Complex.I * ((t * ev k : ℝ) : ℂ) by
      push_cast; ring, norm_exp_neg_I_mul_real, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem stageUnitaryExp_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {T : V →ₗ[ℂ] V} (hfd : FiniteDimensional ℂ V) (hsym : T.IsSymmetric) (v : V) :
    stageUnitaryExp 0 T v = v := by
  rw [stageUnitaryExp_apply_eigenvector hfd hsym]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  exact (hsym.eigenvectorBasis rfl).sum_repr v

theorem stageUnitaryExp_add {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {T : V →ₗ[ℂ] V} (hfd : FiniteDimensional ℂ V) (hsym : T.IsSymmetric) (s t : ℝ) (v : V) :
    stageUnitaryExp (s + t) T v = stageUnitaryExp s T (stageUnitaryExp t T v) := by
  simp_rw [stageUnitaryExp_apply_eigenvector hfd hsym]
  set b := hsym.eigenvectorBasis rfl
  set ev := hsym.eigenvalues rfl
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  have hofLp : (∑ x : Fin (Module.finrank ℂ V),
      b.repr ((Complex.exp (-Complex.I * (t : ℂ) * (ev x : ℂ)) * b.repr v x) • b x)).ofLp j =
      ∑ x : Fin (Module.finrank ℂ V),
        (b.repr ((Complex.exp (-Complex.I * (t : ℂ) * (ev x : ℂ)) * b.repr v x) • b x)).ofLp j := by
    induction (Finset.univ : Finset (Fin (Module.finrank ℂ V))) using Finset.cons_induction with
    | empty => simp only [Finset.sum_empty, PiLp.zero_apply]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
  rw [hofLp]
  have hcoord : (∑ k : Fin (Module.finrank ℂ V),
      b.repr ((Complex.exp (-Complex.I * (t : ℂ) * (ev k : ℂ)) * b.repr v k) • b k) j) =
      Complex.exp (-Complex.I * (t : ℂ) * (ev j : ℂ)) * b.repr v j := by
    rw [Finset.sum_eq_single j]
    · simp [map_smul, PiLp.smul_apply, smul_eq_mul, b.repr_apply_apply]
    · intro k _ hkj
      simp [map_smul, PiLp.smul_apply, smul_eq_mul, b.repr_apply_apply, Ne.symm hkj]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
  rw [hcoord, ← mul_assoc, ← Complex.exp_add]
  congr 3
  simp only [Complex.ofReal_add]
  ring

lemma stageResolventNegI_apply_eigenvector' {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {T : V →ₗ[ℂ] V} (hfd : FiniteDimensional ℂ V)
    (hsym : T.IsSymmetric) (w : V) :
    stageResolventNegI T w =
      ∑ j : Fin (Module.finrank ℂ V),
        ((-Complex.I - (hsym.eigenvalues rfl j : ℂ))⁻¹ *
          (hsym.eigenvectorBasis rfl).repr w j) • (hsym.eigenvectorBasis rfl) j := by
  classical
  rw [stageResolventNegI_def]
  split_ifs with h
  · dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  · exact False.elim (h ⟨hfd, hsym⟩)

theorem stageUnitaryExp_stageResolventNegI_comm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {T : V →ₗ[ℂ] V} (hfd : FiniteDimensional ℂ V)
    (hsym : T.IsSymmetric) (t : ℝ) (v : V) :
    stageUnitaryExp t T (stageResolventNegI T v) =
      stageResolventNegI T (stageUnitaryExp t T v) := by
  simp_rw [stageUnitaryExp_apply_eigenvector hfd hsym,
    stageResolventNegI_apply_eigenvector' hfd hsym]
  set b := hsym.eigenvectorBasis rfl
  set ev := hsym.eigenvalues rfl
  refine Finset.sum_congr (M := V) rfl fun j _ ↦ ?_
  rw [map_sum b.repr, map_sum b.repr]
  have hofLp₁ : (∑ x : Fin (Module.finrank ℂ V),
      b.repr (((-Complex.I - (ev x : ℂ))⁻¹ * b.repr v x) • b x)).ofLp j =
      ∑ x : Fin (Module.finrank ℂ V),
        (b.repr (((-Complex.I - (ev x : ℂ))⁻¹ * b.repr v x) • b x)).ofLp j := by
    induction (Finset.univ : Finset (Fin (Module.finrank ℂ V))) using Finset.cons_induction with
    | empty => simp only [Finset.sum_empty, PiLp.zero_apply]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
  have hofLp₂ : (∑ x : Fin (Module.finrank ℂ V),
      b.repr ((Complex.exp (-Complex.I * (t : ℂ) * (ev x : ℂ)) * b.repr v x) • b x)).ofLp j =
      ∑ x : Fin (Module.finrank ℂ V),
        (b.repr ((Complex.exp (-Complex.I * (t : ℂ) * (ev x : ℂ)) * b.repr v x) • b x)).ofLp j := by
    induction (Finset.univ : Finset (Fin (Module.finrank ℂ V))) using Finset.cons_induction with
    | empty => simp only [Finset.sum_empty, PiLp.zero_apply]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
  rw [hofLp₁, hofLp₂]
  have hc₁ : (∑ k : Fin (Module.finrank ℂ V),
      b.repr (((-Complex.I - (ev k : ℂ))⁻¹ * b.repr v k) • b k) j) =
      (-Complex.I - (ev j : ℂ))⁻¹ * b.repr v j := by
    rw [Finset.sum_eq_single j]
    · simp [map_smul, PiLp.smul_apply, smul_eq_mul, b.repr_apply_apply]
    · intro k _ hkj
      simp [map_smul, PiLp.smul_apply, smul_eq_mul, b.repr_apply_apply, Ne.symm hkj]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
  have hc₂ : (∑ k : Fin (Module.finrank ℂ V),
      b.repr ((Complex.exp (-Complex.I * (t : ℂ) * (ev k : ℂ)) * b.repr v k) • b k) j) =
      Complex.exp (-Complex.I * (t : ℂ) * (ev j : ℂ)) * b.repr v j := by
    rw [Finset.sum_eq_single j]
    · simp [map_smul, PiLp.smul_apply, smul_eq_mul, b.repr_apply_apply]
    · intro k _ hkj
      simp [map_smul, PiLp.smul_apply, smul_eq_mul, b.repr_apply_apply, Ne.symm hkj]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
  rw [hc₁, hc₂, ← mul_assoc, ← mul_assoc, mul_comm (Complex.exp _) ((-Complex.I - (ev j : ℂ))⁻¹)]

lemma norm_exp_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ))
  have hg : ∀ t ∈ Set.Icc (min (0 : ℝ) θ) (max 0 θ),
      HasDerivWithinAt g (Complex.I * Complex.exp (Complex.I * (t : ℂ)))
        (Set.Icc (min (0 : ℝ) θ) (max 0 θ)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    have h2 : HasDerivAt g (Complex.I • Complex.exp (Complex.I * (t : ℂ))) t :=
      HasDerivAt.scomp t (Complex.hasDerivAt_exp (Complex.I * (t : ℂ))) h1
    rw [smul_eq_mul] at h2
    exact h2.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (min (0 : ℝ) θ) (max 0 θ),
      ‖Complex.I * Complex.exp (Complex.I * (t : ℂ))‖ ≤ (1 : ℝ) := by
    intro t _
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
    simp
  have hmvt := (convex_Icc (min (0 : ℝ) θ) (max 0 θ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hg hbound (left_mem_Icc.mpr inf_le_sup) (right_mem_Icc.mpr inf_le_sup)
  dsimp only [g] at hmvt
  rw [Real.norm_eq_abs, one_mul] at hmvt
  rcases le_total 0 θ with h0 | h0
  · simp only [min_eq_left h0, max_eq_right h0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      sub_zero, abs_of_nonneg h0] at hmvt ⊢
    exact hmvt
  · simp only [min_eq_right h0, max_eq_left h0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      zero_sub, abs_neg, abs_of_nonpos h0] at hmvt ⊢
    rwa [norm_sub_rev]

lemma norm_exp_I_sub_one_sub_I_mul_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)‖ ≤ θ ^ 2 := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)
  let f' : ℝ → ℂ := fun t ↦ Complex.I * (Complex.exp (Complex.I * (t : ℂ)) - 1)
  have hf : ∀ t ∈ Set.Icc (min (0 : ℝ) θ) (max 0 θ),
      HasDerivWithinAt f (f' t) (Set.Icc (min (0 : ℝ) θ) (max 0 θ)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
        (Complex.I • Complex.exp (Complex.I * (t : ℂ))) t :=
      HasDerivAt.scomp t (Complex.hasDerivAt_exp (Complex.I * (t : ℂ))) h1
    have h3 : HasDerivAt f (Complex.I * Complex.exp (Complex.I * (t : ℂ)) - Complex.I) t := by
      convert (h2.sub_const 1).sub h1 using 1
    have h4 : Complex.I * Complex.exp (Complex.I * (t : ℂ)) - Complex.I = f' t := by
      dsimp only [f']
      ring
    rw [h4] at h3
    exact h3.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (min (0 : ℝ) θ) (max 0 θ), ‖f' t‖ ≤ |θ| := by
    intro t ht
    dsimp only [f']
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (norm_exp_I_sub_one_le t).trans ?_
    rw [abs_le]
    rcases le_total 0 θ with h0 | h0
    · simp only [min_eq_left h0, max_eq_right h0, Set.mem_Icc] at ht
      rw [abs_of_nonneg h0]
      exact ⟨by linarith [ht.1], ht.2⟩
    · simp only [min_eq_right h0, max_eq_left h0, Set.mem_Icc] at ht
      rw [abs_of_nonpos h0]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmvt := (convex_Icc (min (0 : ℝ) θ) (max 0 θ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hf hbound (left_mem_Icc.mpr inf_le_sup) (right_mem_Icc.mpr inf_le_sup)
  have hf0 : f 0 = 0 := by simp [f]
  rw [Real.norm_eq_abs] at hmvt
  rcases le_total 0 θ with h0 | h0
  · simp only [min_eq_left h0, max_eq_right h0, hf0, sub_zero, abs_of_nonneg h0] at hmvt
    rw [← sq_abs, abs_of_nonneg h0, sq]
    exact hmvt
  · simp only [min_eq_right h0, max_eq_left h0, hf0, zero_sub, norm_neg, abs_neg,
      abs_of_nonpos h0] at hmvt
    rw [← sq_abs, abs_of_nonpos h0, sq]
    exact hmvt

/-! ### Internal and nonstandard-hull unitary evolution `V_t = e^{-it B}` -/

lemma finRep_coe {H_hyp : HyperfiniteSubspace U H} (x : finSubmodule H_hyp) :
    (finRep x : Germ U.toFilter H) = x.1 :=
  Quot.out_eq x.1

lemma finRep_mem {H_hyp : HyperfiniteSubspace U H} (x : finSubmodule H_hyp) :
    ∀ᶠ i in U.toFilter, finRep x i ∈ H_hyp.stage i := by
  have h := x.2.1
  rwa [← finRep_coe x, HyperfiniteSubspace.internalMem_coe] at h

lemma toHull_eq_iff {H_hyp : HyperfiniteSubspace U H} (x y : finSubmodule H_hyp) :
    toHull H_hyp x = toHull H_hyp y ↔ x - y ∈ monSubmodule H_hyp := by
  rw [← sub_eq_zero, ← map_sub, toHull_eq_zero_iff]

/-- Stagewise unitary evolution `e^{-it T} P_V v` as an ambient vector in `H` lying in `V`. -/
noncomputable def stageUnitaryVec {V : Submodule ℂ H} (T : V →ₗ[ℂ] V) (t : ℝ) (v : H) : H := by
  classical
  exact if h : v ∈ V then (stageUnitaryExp t T ⟨v, h⟩ : H)
  else if hfd : FiniteDimensional ℂ V then
    have : FiniteDimensional ℂ V := hfd
    (stageUnitaryExp t T (V.orthogonalProjectionOnto v) : H)
  else 0

lemma stageUnitaryVec_def {V : Submodule ℂ H} (T : V →ₗ[ℂ] V) (t : ℝ) (v : H) :
    stageUnitaryVec T t v = by
      classical
      exact if h : v ∈ V then (stageUnitaryExp t T ⟨v, h⟩ : H)
      else if hfd : FiniteDimensional ℂ V then
        have : FiniteDimensional ℂ V := hfd
        (stageUnitaryExp t T (V.orthogonalProjectionOnto v) : H)
      else 0 :=
  rfl

lemma stageUnitaryVec_mem {V : Submodule ℂ H} (T : V →ₗ[ℂ] V) (t : ℝ) (v : H) :
    stageUnitaryVec T t v ∈ V := by
  classical
  dsimp only [stageUnitaryVec]
  split_ifs with hv hfd
  · exact (stageUnitaryExp t T ⟨v, hv⟩).2
  · exact (stageUnitaryExp t T _).2
  · exact V.zero_mem

lemma stageUnitaryVec_of_mem {V : Submodule ℂ H} (T : V →ₗ[ℂ] V) (t : ℝ)
    {v : H} (hv : v ∈ V) :
    stageUnitaryVec T t v = (stageUnitaryExp t T ⟨v, hv⟩ : H) := by
  classical
  dsimp only [stageUnitaryVec]
  split_ifs
  rfl

lemma stageUnitaryVec_eq_proj_exp {V : Submodule ℂ H} (T : V →ₗ[ℂ] V) (t : ℝ) (v : H)
    (hfd : FiniteDimensional ℂ V) :
    stageUnitaryVec T t v =
      have : FiniteDimensional ℂ V := hfd
      (stageUnitaryExp t T (V.orthogonalProjectionOnto v) : H) := by
  classical
  have : FiniteDimensional ℂ V := hfd
  by_cases hv : v ∈ V
  · rw [stageUnitaryVec_of_mem T t hv]
    exact congrArg (fun x : V ↦ (stageUnitaryExp t T x : H))
      (V.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v, hv⟩).symm
  · dsimp only [stageUnitaryVec]
    split_ifs
    rfl

private lemma norm_stageUnitaryVec_le {V : Submodule ℂ H} {T : V →ₗ[ℂ] V}
    (hfd : FiniteDimensional ℂ V) (hsym : T.IsSymmetric) (t : ℝ) (v : H) :
    ‖stageUnitaryVec T t v‖ ≤ ‖v‖ := by
  classical
  dsimp only [stageUnitaryVec]
  split_ifs with hv
  · rw [norm_coe, norm_stageUnitaryExp_eq hfd hsym]
    rfl
  · rw [norm_coe, norm_stageUnitaryExp_eq hfd hsym, ← norm_coe]
    let p : V := V.orthogonalProjectionOnto v
    have horth : ⟪(p : H), v - (p : H)⟫_ℂ = 0 := by
      rw [inner_sub_right, ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left p v,
        Submodule.coe_inner, sub_self]
    have hpyth : ‖(p : H) + (v - (p : H))‖ ^ 2 = ‖(p : H)‖ ^ 2 + ‖v - (p : H)‖ ^ 2 := by
      rw [@norm_add_sq ℂ, horth, map_zero, mul_zero, add_zero]
    rw [add_sub_cancel] at hpyth
    have hsq : ‖(p : H)‖ ^ 2 ≤ ‖v‖ ^ 2 := by linarith [sq_nonneg ‖v - (p : H)‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_stageUnitaryVec_eq_of_mem {V : Submodule ℂ H} {T : V →ₗ[ℂ] V}
    (hfd : FiniteDimensional ℂ V) (hsym : T.IsSymmetric) (t : ℝ) {v : H} (hv : v ∈ V) :
    ‖stageUnitaryVec T t v‖ = ‖v‖ := by
  rw [stageUnitaryVec_of_mem T t hv, norm_coe, norm_stageUnitaryExp_eq hfd hsym]
  rfl

private lemma stageUnitaryVec_zero_of_mem {V : Submodule ℂ H} {T : V →ₗ[ℂ] V}
    (hfd : FiniteDimensional ℂ V) (hsym : T.IsSymmetric) {v : H} (hv : v ∈ V) :
    stageUnitaryVec T 0 v = v := by
  rw [stageUnitaryVec_of_mem T 0 hv, stageUnitaryExp_zero hfd hsym]

private lemma stageUnitaryVec_add {V : Submodule ℂ H} {T : V →ₗ[ℂ] V}
    (hfd : FiniteDimensional ℂ V) (hsym : T.IsSymmetric) (s t : ℝ) (v : H) :
    stageUnitaryVec T (s + t) v = stageUnitaryVec T s (stageUnitaryVec T t v) := by
  classical
  rw [stageUnitaryVec_of_mem T s (stageUnitaryVec_mem T t v)]
  by_cases hv : v ∈ V
  · rw [stageUnitaryVec_of_mem T (s + t) hv]
    have hsub : (⟨stageUnitaryVec T t v, stageUnitaryVec_mem T t v⟩ : V) =
        stageUnitaryExp t T ⟨v, hv⟩ :=
      Subtype.ext (stageUnitaryVec_of_mem T t hv)
    rw [hsub]
    exact congrArg Subtype.val (stageUnitaryExp_add hfd hsym s t ⟨v, hv⟩)
  · have hval1 : stageUnitaryVec T (s + t) v =
        (stageUnitaryExp (s + t) T (V.orthogonalProjectionOnto v) : H) := by
      dsimp only [stageUnitaryVec]; split_ifs; rfl
    have hval2 : stageUnitaryVec T t v =
        (stageUnitaryExp t T (V.orthogonalProjectionOnto v) : H) := by
      dsimp only [stageUnitaryVec]; split_ifs; rfl
    have hsub : (⟨stageUnitaryVec T t v, stageUnitaryVec_mem T t v⟩ : V) =
        stageUnitaryExp t T (V.orthogonalProjectionOnto v) :=
      Subtype.ext hval2
    rw [hval1, hsub]
    exact congrArg Subtype.val (stageUnitaryExp_add hfd hsym s t _)

lemma stageUnitaryVec_eq_stageProj {V : Submodule ℂ H} {T : V →ₗ[ℂ] V}
    (hfd : FiniteDimensional ℂ V) (v : H) (t : ℝ) :
    stageUnitaryVec T t (stageProj V v) = stageUnitaryVec T t v := by
  classical
  have hmem : stageProj V v ∈ V := by
    rw [stageProj_of_finiteDimensional hfd]
    exact (V.orthogonalProjectionOnto v).2
  rw [stageUnitaryVec_of_mem T t hmem]
  by_cases hv : v ∈ V
  · rw [stageUnitaryVec_of_mem T t hv]
    have hsub : (⟨stageProj V v, hmem⟩ : V) = ⟨v, hv⟩ := by
      apply Subtype.ext
      exact (stageProj_of_finiteDimensional hfd v).trans
        (congrArg Subtype.val (V.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v, hv⟩))
    rw [hsub]
  · have hval : stageUnitaryVec T t v =
        (stageUnitaryExp t T (V.orthogonalProjectionOnto v) : H) := by
      dsimp only [stageUnitaryVec]; split_ifs; rfl
    have hsub : (⟨stageProj V v, hmem⟩ : V) = V.orthogonalProjectionOnto v := by
      apply Subtype.ext
      exact stageProj_of_finiteDimensional hfd v
    rw [hval, hsub]

/-- Internal unitary evolution `V_t = e^{-it B}` acting on `*H` (`main.tex:386`). -/
noncomputable def InternalSelfAdjointOp.internalUnitary {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (t : ℝ) (x : Germ U.toFilter H) : Germ U.toFilter H :=
  Germ.liftOn x
    (fun f : I → H ↦ ((fun i : I ↦ stageUnitaryVec (B.op i) t (f i)) : Germ U.toFilter H))
    (fun _ _ hfg ↦ Germ.coe_eq.mpr (hfg.mono fun i hi ↦ congrArg (stageUnitaryVec (B.op i) t) hi))

theorem InternalSelfAdjointOp.internalUnitary_coe {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (t : ℝ) (f : I → H) :
    B.internalUnitary t (f : Germ U.toFilter H) =
      ((fun i : I ↦ stageUnitaryVec (B.op i) t (f i)) : Germ U.toFilter H) :=
  rfl

theorem InternalSelfAdjointOp.internalUnitary_internalMem {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (t : ℝ) (x : Germ U.toFilter H) :
    H_hyp.InternalMem (B.internalUnitary t x) := by
  refine Germ.inductionOn x fun f ↦ ?_
  rw [B.internalUnitary_coe, HyperfiniteSubspace.internalMem_coe]
  exact Eventually.of_forall fun i ↦ stageUnitaryVec_mem (B.op i) t (f i)

theorem InternalSelfAdjointOp.internalUnitary_isFiniteNorm {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (t : ℝ) {x : Germ U.toFilter H} (hx : IsFiniteNorm U x) :
    IsFiniteNorm U (B.internalUnitary t x) := by
  revert hx
  refine Germ.inductionOn x fun f hf ↦ ?_
  rw [B.internalUnitary_coe, isFiniteNorm_coe]
  rw [isFiniteNorm_coe] at hf
  obtain ⟨M, hM⟩ := hf
  refine ⟨M, ?_⟩
  filter_upwards [H_hyp.eventually_finiteDimensional, B.eventually_isSymmetric,
    hM] with i hfd hsym hMi
  exact (norm_stageUnitaryVec_le hfd hsym t (f i)).trans hMi

/-- Stagewise unitary evolution restricted to `finSubmodule H_hyp`. -/
noncomputable def InternalSelfAdjointOp.internalUnitaryFin {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (t : ℝ) :
    finSubmodule H_hyp →ₗ[ℂ] finSubmodule H_hyp where
  toFun x := ⟨B.internalUnitary t x.1, B.internalUnitary_internalMem t x.1,
    B.internalUnitary_isFiniteNorm t x.2.2⟩
  map_add' x y := by
    rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    revert hx hy
    refine Germ.inductionOn₂ x y fun f g hf hg ↦ ?_
    apply Subtype.ext
    change B.internalUnitary t ((f : Germ U.toFilter H) + (g : Germ U.toFilter H)) =
      B.internalUnitary t (f : Germ U.toFilter H) + B.internalUnitary t (g : Germ U.toFilter H)
    rw [← Germ.coe_add, B.internalUnitary_coe, B.internalUnitary_coe, B.internalUnitary_coe,
      ← Germ.coe_add]
    refine Germ.coe_eq.mpr ?_
    have hf_mem : ∀ᶠ i in U.toFilter, f i ∈ H_hyp.stage i := hf.1
    have hg_mem : ∀ᶠ i in U.toFilter, g i ∈ H_hyp.stage i := hg.1
    filter_upwards [hf_mem, hg_mem] with i hfi hgi
    simp only [Pi.add_apply]
    rw [stageUnitaryVec_of_mem _ _ ((H_hyp.stage i).add_mem hfi hgi),
      stageUnitaryVec_of_mem _ _ hfi, stageUnitaryVec_of_mem _ _ hgi]
    have hsub : (⟨f i + g i, (H_hyp.stage i).add_mem hfi hgi⟩ : H_hyp.stage i) =
        ⟨f i, hfi⟩ + ⟨g i, hgi⟩ := rfl
    rw [hsub, map_add, Submodule.coe_add]
  map_smul' c x := by
    rcases x with ⟨x, hx⟩
    revert hx
    refine Germ.inductionOn x fun f hf ↦ ?_
    apply Subtype.ext
    change B.internalUnitary t (c • (f : Germ U.toFilter H)) =
      c • B.internalUnitary t (f : Germ U.toFilter H)
    rw [← Germ.coe_smul, B.internalUnitary_coe, B.internalUnitary_coe, ← Germ.coe_smul]
    refine Germ.coe_eq.mpr ?_
    have hf_mem : ∀ᶠ i in U.toFilter, f i ∈ H_hyp.stage i := hf.1
    filter_upwards [hf_mem] with i hfi
    simp only [Pi.smul_apply]
    rw [stageUnitaryVec_of_mem _ _ ((H_hyp.stage i).smul_mem c hfi),
      stageUnitaryVec_of_mem _ _ hfi]
    have hsub : (⟨c • f i, (H_hyp.stage i).smul_mem c hfi⟩ : H_hyp.stage i) =
        c • ⟨f i, hfi⟩ := rfl
    rw [hsub, map_smul, Submodule.coe_smul]

@[simp]
theorem InternalSelfAdjointOp.internalUnitaryFin_coe {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (t : ℝ) (x : finSubmodule H_hyp) :
    ((B.internalUnitaryFin t x : finSubmodule H_hyp) : Germ U.toFilter H) =
      B.internalUnitary t x.1 :=
  rfl

theorem InternalSelfAdjointOp.norm_internalUnitaryFin_toHull {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (t : ℝ) (x : finSubmodule H_hyp) :
    ‖toHull H_hyp (B.internalUnitaryFin t x)‖ = ‖toHull H_hyp x‖ := by
  have hrep : ∀ᶠ i in U.toFilter,
      finRep (B.internalUnitaryFin t x) i = stageUnitaryVec (B.op i) t (finRep x i) := by
    refine Germ.coe_eq.mp ?_
    rw [finRep_coe, B.internalUnitaryFin_coe, ← finRep_coe x, B.internalUnitary_coe]
  have hnorm : Tendsto (fun i ↦ ‖finRep (B.internalUnitaryFin t x) i‖)
      U.toFilter (𝓝 ‖toHull H_hyp x‖) := by
    refine (tendsto_norm_toHull x).congr' ?_
    filter_upwards [H_hyp.eventually_finiteDimensional, B.eventually_isSymmetric,
      finRep_mem x, hrep] with i hfd hsym hxi hri
    rw [hri, norm_stageUnitaryVec_eq_of_mem hfd hsym t hxi]
  exact tendsto_nhds_unique (tendsto_norm_toHull (B.internalUnitaryFin t x)) hnorm

/-- Unitary time evolution `e^{-it B}` descended to `NonstandardHull H_hyp`. -/
noncomputable def InternalSelfAdjointOp.hullUnitary {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (t : ℝ) :
    NonstandardHull H_hyp →ₗᵢ[ℂ] NonstandardHull H_hyp where
  toLinearMap := Submodule.liftQ (monSubmodule H_hyp)
    ((toHull H_hyp).comp (B.internalUnitaryFin t)) (by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, ← norm_eq_zero,
        B.norm_internalUnitaryFin_toHull t x, norm_eq_zero, toHull_eq_zero_iff]
      exact hx)
  norm_map' y := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (monSubmodule H_hyp) y
    exact B.norm_internalUnitaryFin_toHull t x

theorem InternalSelfAdjointOp.hullUnitary_toHull {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (t : ℝ) (x : finSubmodule H_hyp) :
    B.hullUnitary t (toHull H_hyp x) = toHull H_hyp (B.internalUnitaryFin t x) :=
  rfl

theorem InternalSelfAdjointOp.hullUnitary_zero {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (y : NonstandardHull H_hyp) :
    B.hullUnitary 0 y = y := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (monSubmodule H_hyp) y
  change toHull H_hyp (B.internalUnitaryFin 0 x) = toHull H_hyp x
  congr 1
  apply Subtype.ext
  rw [B.internalUnitaryFin_coe, ← finRep_coe x, B.internalUnitary_coe]
  refine Germ.coe_eq.mpr ?_
  filter_upwards [H_hyp.eventually_finiteDimensional, B.eventually_isSymmetric,
    finRep_mem x] with i hfd hsym hxi
  exact stageUnitaryVec_zero_of_mem hfd hsym hxi

theorem InternalSelfAdjointOp.hullUnitary_add {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (s t : ℝ) (y : NonstandardHull H_hyp) :
    B.hullUnitary (s + t) y = B.hullUnitary s (B.hullUnitary t y) := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (monSubmodule H_hyp) y
  change toHull H_hyp (B.internalUnitaryFin (s + t) x) =
    toHull H_hyp (B.internalUnitaryFin s (B.internalUnitaryFin t x))
  congr 1
  apply Subtype.ext
  have hrep : ∀ᶠ i in U.toFilter,
      finRep (B.internalUnitaryFin t x) i = stageUnitaryVec (B.op i) t (finRep x i) := by
    refine Germ.coe_eq.mp ?_
    rw [finRep_coe, B.internalUnitaryFin_coe, ← finRep_coe x, B.internalUnitary_coe]
  rw [B.internalUnitaryFin_coe, B.internalUnitaryFin_coe,
    ← finRep_coe (B.internalUnitaryFin t x), ← finRep_coe x,
    B.internalUnitary_coe, B.internalUnitary_coe]
  refine Germ.coe_eq.mpr ?_
  filter_upwards [H_hyp.eventually_finiteDimensional, B.eventually_isSymmetric,
    hrep] with i hfd hsym hri
  rw [hri, stageUnitaryVec_add hfd hsym]

theorem InternalSelfAdjointOp.hullUnitary_hullResolventNegI_comm
    {H_hyp : HyperfiniteSubspace U H} (B : InternalSelfAdjointOp H_hyp) (t : ℝ)
    (y : NonstandardHull H_hyp) :
    B.hullUnitary t (B.hullResolventNegI y) = B.hullResolventNegI (B.hullUnitary t y) := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (monSubmodule H_hyp) y
  change B.hullUnitary t (B.hullResolventNegI (toHull H_hyp x)) =
    B.hullResolventNegI (B.hullUnitary t (toHull H_hyp x))
  rw [B.hullResolventNegI_toHull, B.hullUnitary_toHull, B.hullUnitary_toHull,
    B.hullResolventNegI_toHull]
  congr 1
  apply Subtype.ext
  have hres : ∀ᶠ i in U.toFilter,
      finRep (stageResolventFin B x) i = stageResolventFun B x i :=
    Germ.coe_eq.mp (finRep_coe (stageResolventFin B x))
  have huni : ∀ᶠ i in U.toFilter,
      finRep (B.internalUnitaryFin t x) i = stageUnitaryVec (B.op i) t (finRep x i) := by
    refine Germ.coe_eq.mp ?_
    rw [finRep_coe, B.internalUnitaryFin_coe, ← finRep_coe x, B.internalUnitary_coe]
  rw [B.internalUnitaryFin_coe, ← finRep_coe (stageResolventFin B x), B.internalUnitary_coe]
  refine Germ.coe_eq.mpr ?_
  filter_upwards [H_hyp.eventually_finiteDimensional, B.eventually_isSymmetric,
    finRep_mem x, hres, huni] with i hfd hsym hxi hri hui
  rw [stageResolventFun_def] at hri ⊢
  dsimp only at hri ⊢
  split_ifs at hri
  have hmem₁ : finRep (stageResolventFin B x) i ∈ H_hyp.stage i := by
    rw [hri]; exact (stageResolventNegI (B.op i) ⟨finRep x i, hxi⟩).2
  have hmem₂ : finRep (B.internalUnitaryFin t x) i ∈ H_hyp.stage i := by
    rw [hui]; exact stageUnitaryVec_mem (B.op i) t (finRep x i)
  split_ifs
  rw [stageUnitaryVec_of_mem _ _ hmem₁]
  have hsub₁ : (⟨finRep (stageResolventFin B x) i, hmem₁⟩ : H_hyp.stage i) =
      stageResolventNegI (B.op i) ⟨finRep x i, hxi⟩ :=
    Subtype.ext hri
  have hsub₂ : (⟨finRep (B.internalUnitaryFin t x) i, hmem₂⟩ : H_hyp.stage i) =
      stageUnitaryExp t (B.op i) ⟨finRep x i, hxi⟩ := by
    apply Subtype.ext
    change finRep (B.internalUnitaryFin t x) i = (stageUnitaryExp t (B.op i) ⟨finRep x i, hxi⟩ : H)
    rw [hui, stageUnitaryVec_of_mem _ _ hxi]
  rw [hsub₁, hsub₂, stageUnitaryExp_stageResolventNegI_comm hfd hsym]

end UnitaryEvolution
end Papers.arxiv_2106_04544
