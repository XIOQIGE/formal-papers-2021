module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyungjun Choi, Seung-Yeal Ha, Hansol Park,
   "Emergent behaviors of discrete Lohe aggregation flows", arXiv:2110.12366 (v3),
   https://arxiv.org/abs/2110.12366. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12366.DiscreteModels

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Continuous Lohe Flow Properties, Invariance, and Rotating-Frame Splitting

Formalizes Proposition 2.1 and the continuous Lohe sphere invariance and
rotating-frame splitting from Sections 2.1 and 2.2 of `arXiv:2110.12366v3`, proved under standard
Lean axioms.

## Main declarations

- Interval calculus helpers: `eq_on_Ici_of_hasDerivAt_zero`,
  `antitoneOn_Ici_of_hasDerivAt_nonpos`, `hasDerivAt_conjTranspose`, `hasDerivAt_re_trace`,
  `hasDerivAt_frobMul`.
- Proposition 2.1: `IsContinuousLoheRightInvSol.mul_conjTranspose_eq`,
  `IsContinuousLoheMatrixSol.mem_unitaryGroup`, `IsContinuousLoheMatrixSol.mul_conjTranspose_eq`,
  `isContinuousLoheMatrixSol_iff_rightInvSol`, `IsContinuousLoheMatrixSol.mul_unitary`,
  `IsContinuousLoheRightInvSol.mul_unitary`, `freeLoheFlow_eq_exp`,
  `isContinuousLoheMatrixSol_of_freeFlow_mul`, `isContinuousLoheMatrixSol_exp_I_smul_mul`.
- Sphere flow invariance and rotating-frame reduction: `IsContinuousLoheSphereSol.norm_eq_one`,
  `isContinuousLoheSphereSol_exp_neg_smul`.

## Source correspondence

Corresponds to Sections 2.1 and 2.2 of `main.tex`
(`arXiv:2110.12366v3`):
- Proposition 2.1 (`\label{P2.1}`, lines 180–200).
- Continuous sphere model `(B-5)` unit-sphere invariance and homogeneous rotating-frame
  reduction (lines 281–286, 364, 477).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_12366

open Filter Set Topology
open scoped Matrix ComplexOrder

/-! ### Calculus Helpers on `[0, \infty)` and Matrix Norms -/

section FlowCalculusHelpers

/-- A function continuous on `[0, \infty)` with zero derivative on `(0, \infty)` is constant on
`[0, \infty)`. -/
theorem eq_on_Ici_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hcont : ContinuousOn f (Ici 0)) (hderiv : ∀ t > 0, HasDerivAt f 0 t)
    {t : ℝ} (ht : 0 ≤ t) : f t = f 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rfl
  · have hconst : ∀ s ∈ Ioo 0 t, f t = f s := fun s hs ↦
      constant_of_has_deriv_right_zero
        (hcont.mono fun τ hτ ↦ mem_Ici.2 (hs.1.le.trans hτ.1))
        (fun τ hτ ↦ (hderiv τ (hs.1.trans_le hτ.1)).hasDerivWithinAt) t ⟨hs.2.le, le_rfl⟩
    have hlim₀ : Tendsto f (𝓝[Ioi 0] 0) (𝓝 (f 0)) :=
      (hcont 0 (mem_Ici.2 le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hlim_t : Tendsto f (𝓝[Ioi 0] 0) (𝓝 (f t)) :=
      tendsto_const_nhds.congr' (Filter.mem_of_superset (Ioo_mem_nhdsGT ht_pos) hconst)
    have : (𝓝[Ioi (0 : ℝ)] 0).NeBot := nhdsGT_neBot 0
    exact tendsto_nhds_unique hlim_t hlim₀

/-- A real function continuous on `[0, \infty)` with nonpositive derivative on `(0, \infty)` is
antitone on `[0, \infty)`. -/
theorem antitoneOn_Ici_of_hasDerivAt_nonpos {g : ℝ → ℝ} (hcont : ContinuousOn g (Ici 0))
    (hderiv : ∀ t > 0, ∃ g' : ℝ, HasDerivAt g g' t ∧ g' ≤ 0) : AntitoneOn g (Ici 0) := by
  have hanti_pos : AntitoneOn g (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) (hcont.mono Ioi_subset_Ici_self)
      (fun t ht ↦ by
        rw [interior_Ioi] at ht; obtain ⟨_, hg', _⟩ := hderiv t ht
        exact hg'.differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioi] at ht; obtain ⟨_, hg', hle⟩ := hderiv t ht; rwa [hg'.deriv])
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  rcases eq_or_lt_of_le (mem_Ici.1 ha) with rfl | ha_pos
  · have hlim₀ : Tendsto g (𝓝[Ioi 0] 0) (𝓝 (g 0)) :=
      (hcont 0 (mem_Ici.2 le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have : (𝓝[Ioi (0 : ℝ)] 0).NeBot := nhdsGT_neBot 0
    refine ge_of_tendsto hlim₀ ?_
    filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
    exact hanti_pos hs.1 (hs.1.trans hs.2) hs.2.le
  · exact hanti_pos ha_pos (ha_pos.trans hlt) hab

open scoped Matrix.Norms.Frobenius in
private noncomputable def conjTransposeCLM (d : ℕ) :
    Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ Aᴴ, map_add' := Matrix.conjTranspose_add
      map_smul' := fun r A ↦ by rw [Matrix.conjTranspose_smul, RingHom.id_apply]; simp }
    1 fun A ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Matrix.frobenius_norm_conjTranspose]

/-- Derivative of conjugate transpose `t ↦ (f t)ᴴ` in the Frobenius norm topology. -/
theorem hasDerivAt_conjTranspose {d : ℕ} {f : ℝ → Matrix (Fin d) (Fin d) ℂ}
    {f' : Matrix (Fin d) (Fin d) ℂ} {t : ℝ} :
    open scoped Matrix.Norms.Frobenius in
    HasDerivAt f f' t → HasDerivAt (fun s ↦ (f s)ᴴ) f'ᴴ t := by
  open scoped Matrix.Norms.Frobenius in
  intro hf; exact (conjTransposeCLM d).hasFDerivAt.comp_hasDerivAt t hf

/-- Product rule for `Matrix` multiplication in `HasDerivAt`. -/
theorem hasDerivAt_frobMul {d : ℕ} {f g : ℝ → Matrix (Fin d) (Fin d) ℂ}
    {f' g' : Matrix (Fin d) (Fin d) ℂ} {t : ℝ} :
    open scoped Matrix.Norms.Frobenius in
    HasDerivAt f f' t → HasDerivAt g g' t →
    HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t := by
  intro hf hg
  have hf_entry : ∀ a k, HasDerivAt (fun s ↦ f s a k) (f' a k) t :=
    fun a k ↦ (hasDerivAt_pi.1 ((hasDerivAt_pi.1 hf) a)) k
  have hg_entry : ∀ k b, HasDerivAt (fun s ↦ g s k b) (g' k b) t :=
    fun k b ↦ (hasDerivAt_pi.1 ((hasDerivAt_pi.1 hg) k)) b
  refine hasDerivAt_pi.2 fun a ↦ hasDerivAt_pi.2 fun b ↦ ?_
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
    (hf_entry a k).mul (hg_entry k b)
  refine hs.congr_deriv ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]

open scoped Matrix.Norms.Frobenius in
/-- Continuity of `A ↦ Aᴴ` in the Frobenius norm topology. -/
theorem continuous_conjTranspose_frob (d : ℕ) :
    open scoped Matrix.Norms.Frobenius in
    Continuous (fun A : Matrix (Fin d) (Fin d) ℂ ↦ Aᴴ) := by
  open scoped Matrix.Norms.Frobenius in exact (conjTransposeCLM d).continuous

open scoped Matrix.Norms.Frobenius in
/-- Continuous linear functional `A ↦ \mathrm{Re}\,\mathrm{tr}(A)` in the Frobenius norm. -/
noncomputable def reTraceCLM (d : ℕ) : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A.trace.re, map_add' := fun A B ↦ by simp [Matrix.trace_add]
      map_smul' := fun r A ↦ by
        simp only [Matrix.trace_smul, RingHom.id_apply]
        change ((r : ℂ) * A.trace).re = r * A.trace.re; simp } (d : ℝ) fun A ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Real.norm_eq_abs]
      calc |A.trace.re| ≤ ‖A.trace‖ := Complex.abs_re_le_norm _
        _ ≤ ∑ i : Fin d, ‖A i i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin d, ‖A‖ :=
            Finset.sum_le_sum fun i _ ↦ Matrix.norm_apply_le_frobenius_norm A i i
        _ = (d : ℝ) * ‖A‖ := by simp

/-- Derivative of `t ↦ \mathrm{Re}\,\mathrm{tr}(f t)` in the Frobenius norm topology. -/
theorem hasDerivAt_re_trace {d : ℕ} {f : ℝ → Matrix (Fin d) (Fin d) ℂ}
    {f' : Matrix (Fin d) (Fin d) ℂ} {t : ℝ} :
    open scoped Matrix.Norms.Frobenius in
    HasDerivAt f f' t → HasDerivAt (fun s ↦ (f s).trace.re) f'.trace.re t := by
  open scoped Matrix.Norms.Frobenius in
  intro hf; exact (reTraceCLM d).hasFDerivAt.comp_hasDerivAt t hf

private lemma skewHermitian_loheGen {N d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    (κ : ℝ) (U : Fin N → Matrix (Fin d) (Fin d) ℂ) (i : Fin N) :
    (-(Complex.I) • H + (κ : ℂ) • skewCoupling U i)ᴴ =
      -(-(Complex.I) • H + (κ : ℂ) • skewCoupling U i) := by
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH.eq, Matrix.conjTranspose_smul,
    conjTranspose_skewCoupling]
  have hI : star (-Complex.I) = Complex.I := by simp
  have hκ : star (κ : ℂ) = (κ : ℂ) := by simp
  rw [hI, hκ, smul_neg, neg_add, neg_smul, neg_neg]

private lemma unitary_mul_conjTranspose {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) : U * Uᴴ = 1 := hU.2

private lemma unitary_conjTranspose_mul {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) : Uᴴ * U = 1 := hU.1

end FlowCalculusHelpers

/-! ### Section 2.1: Proposition 2.1 — Basic Properties of the Continuous Lohe Matrix Model -/

section ContinuousLoheMatrixBasic

variable {N d : ℕ}

/-- **Proposition 2.1(i)** (right-invariant form `(B-1)`): `U_i(t) U_i(t)ᴴ` is a first integral on
`[0, \infty)` when each `H_i` is Hermitian. -/
theorem IsContinuousLoheRightInvSol.mul_conjTranspose_eq
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ i, (H i).IsHermitian) {κ : ℝ}
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ} (hU : IsContinuousLoheRightInvSol H κ U)
    (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    U i t * (U i t)ᴴ = U i 0 * (U i 0)ᴴ := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨hU_cont, hU_deriv⟩ := isContinuousLoheRightInvSol_iff.1 hU
  refine eq_on_Ici_of_hasDerivAt_zero (f := fun s ↦ U i s * (U i s)ᴴ)
    ((hU_cont i).mul ((continuous_conjTranspose_frob d).comp_continuousOn (hU_cont i)))
    (fun s hs ↦ ?_) ht
  obtain ⟨V, hV, hVU⟩ := hU_deriv i s hs
  have hzero : V * (U i s)ᴴ + U i s * Vᴴ = 0 := by
    rw [show U i s * Vᴴ = (V * (U i s)ᴴ)ᴴ by simp [Matrix.conjTranspose_mul], hVU,
      skewHermitian_loheGen (hH i), add_neg_cancel]
  exact (hasDerivAt_frobMul hV (hasDerivAt_conjTranspose hV)).congr_deriv hzero

/-- **Proposition 2.1(i)** (unitary group invariance for `(B-3-0)`): if `U` solves
`IsContinuousLoheMatrixSol H κ U` with Hermitian `H_i` and `U_i(0) \in \mathbf{U}(d)`, then
`U_i(t) \in \mathbf{U}(d)` for all `t \ge 0`. -/
theorem IsContinuousLoheMatrixSol.mem_unitaryGroup
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ i, (H i).IsHermitian) {κ : ℝ}
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ} (hU : IsContinuousLoheMatrixSol H κ U)
    (hU₀ : ∀ i, U i 0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    U i t ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨hU_cont, hU_deriv⟩ := isContinuousLoheMatrixSol_iff.1 hU
  let N_mat : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s ↦ U i s * (U i s)ᴴ - 1
  have hN_cont : ContinuousOn N_mat (Ici 0) :=
    ((hU_cont i).mul ((continuous_conjTranspose_frob d).comp_continuousOn (hU_cont i))).sub
      continuousOn_const
  have hN_sq_eq : (fun τ ↦ frobNorm (N_mat τ) ^ 2) =
      fun τ ↦ ((N_mat τ)ᴴ * N_mat τ).trace.re :=
    funext fun τ ↦ frobNorm_sq_eq_re_trace_conjTranspose_mul (N_mat τ)
  have hg_eq : frobNorm (N_mat t) ^ 2 = frobNorm (N_mat 0) ^ 2 := by
    rw [congr_fun hN_sq_eq t, congr_fun hN_sq_eq 0]
    refine eq_on_Ici_of_hasDerivAt_zero
      ((reTraceCLM d).continuous.comp_continuousOn
        (((continuous_conjTranspose_frob d).comp_continuousOn hN_cont).mul hN_cont))
      (fun s hs ↦ ?_) ht
    set A := -(Complex.I) • H i + (κ : ℂ) • skewCoupling (fun k ↦ U k s) i
    have hA : Aᴴ = -A := skewHermitian_loheGen (hH i) κ _ i
    have hN_d : HasDerivAt N_mat (A * N_mat s - N_mat s * A) s := by
      refine ((hasDerivAt_frobMul (hU_deriv i s hs)
        (hasDerivAt_conjTranspose (hU_deriv i s hs))).sub_const 1).congr_deriv ?_
      rw [Matrix.conjTranspose_mul, hA]
      simp only [N_mat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_neg, Matrix.mul_assoc]; abel
    have hN_herm : (N_mat s)ᴴ = N_mat s := by
      simp [N_mat, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
    have h1 : (A * N_mat s - N_mat s * A)ᴴ = A * N_mat s - N_mat s * A := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hN_herm, hA, Matrix.mul_neg, Matrix.neg_mul]; abel
    have htr_zero : (((A * N_mat s - N_mat s * A)ᴴ * N_mat s +
        (N_mat s)ᴴ * (A * N_mat s - N_mat s * A)).trace).re = 0 := by
      rw [h1, hN_herm]
      have htr : ((A * N_mat s - N_mat s * A) * N_mat s +
          N_mat s * (A * N_mat s - N_mat s * A)).trace = 0 := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
          Matrix.mul_assoc]
        rw [Matrix.trace_mul_comm (N_mat s) (A * N_mat s), Matrix.mul_assoc,
          ← Matrix.mul_assoc (N_mat s) (N_mat s) A, Matrix.trace_mul_comm (N_mat s * N_mat s) A]
        ring
      rw [htr, Complex.zero_re]
    have htr_d := hasDerivAt_re_trace (hasDerivAt_frobMul (hasDerivAt_conjTranspose hN_d) hN_d)
    rwa [htr_zero] at htr_d
  rw [show N_mat 0 = 0 from sub_eq_zero.2 (unitary_mul_conjTranspose (hU₀ i)),
    frobNorm_zero, zero_pow two_ne_zero, sq_eq_zero_iff, frobNorm_eq_zero] at hg_eq
  exact Matrix.mem_unitaryGroup_iff.2 (sub_eq_zero.1 hg_eq)

/-- **Proposition 2.1(i)** (first integral for `(B-3-0)`): `U_i(t) U_i(t)ᴴ = U_i(0) U_i(0)ᴴ` for
`t \ge 0` when `H_i` is Hermitian and `U_i(0) \in \mathbf{U}(d)`. -/
theorem IsContinuousLoheMatrixSol.mul_conjTranspose_eq
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ i, (H i).IsHermitian) {κ : ℝ}
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ} (hU : IsContinuousLoheMatrixSol H κ U)
    (hU₀ : ∀ i, U i 0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    U i t * (U i t)ᴴ = U i 0 * (U i 0)ᴴ := by
  rw [unitary_mul_conjTranspose (hU.mem_unitaryGroup hH hU₀ i ht),
    unitary_mul_conjTranspose (hU₀ i)]

/-- Equivalence between the first-order Lohe matrix system `(B-3-0)` and the right-invariant
Cauchy problem `(B-1)` for unitary initial configurations and Hermitian Hamiltonians. -/
theorem isContinuousLoheMatrixSol_iff_rightInvSol
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ i, (H i).IsHermitian) {κ : ℝ}
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hU₀ : ∀ i, U i 0 ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    IsContinuousLoheMatrixSol H κ U ↔ IsContinuousLoheRightInvSol H κ U := by
  constructor
  · intro hU; obtain ⟨hU_cont, hU_deriv⟩ := isContinuousLoheMatrixSol_iff.1 hU
    refine isContinuousLoheRightInvSol_iff.2 ⟨hU_cont, fun i t ht ↦ ⟨_, hU_deriv i t ht, ?_⟩⟩
    rw [Matrix.mul_assoc, unitary_mul_conjTranspose (hU.mem_unitaryGroup hH hU₀ i ht.le),
      Matrix.mul_one]
  · intro hU; obtain ⟨hU_cont, hU_deriv⟩ := isContinuousLoheRightInvSol_iff.1 hU
    refine isContinuousLoheMatrixSol_iff.2 ⟨hU_cont, fun i t ht ↦ ?_⟩
    have hunit : U i t ∈ Matrix.unitaryGroup (Fin d) ℂ :=
      Matrix.mem_unitaryGroup_iff.2 <| by
        change U i t * (U i t)ᴴ = 1
        rw [hU.mul_conjTranspose_eq hH i ht.le, unitary_mul_conjTranspose (hU₀ i)]
    obtain ⟨V, hV, hVU⟩ := hU_deriv i t ht
    rwa [show (-(Complex.I) • H i + (κ : ℂ) • skewCoupling (fun k ↦ U k t) i) * U i t = V by
      rw [← hVU, Matrix.mul_assoc, unitary_conjTranspose_mul hunit, Matrix.mul_one]]

/-- **Proposition 2.1(ii)** (right-translation invariance for `(B-3-0)`): if `U` solves
`IsContinuousLoheMatrixSol H κ U` and `L \in \mathbf{U}(d)`, then `V_i(t) = U_i(t) L` solves the
same system with translated initial data `U_i(0) L`. -/
theorem IsContinuousLoheMatrixSol.mul_unitary
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} {κ : ℝ}
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ} (hU : IsContinuousLoheMatrixSol H κ U)
    {L : Matrix (Fin d) (Fin d) ℂ} (hL : L ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    IsContinuousLoheMatrixSol H κ (fun i t ↦ U i t * L) := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨hU_cont, hU_deriv⟩ := isContinuousLoheMatrixSol_iff.1 hU
  refine isContinuousLoheMatrixSol_iff.2 ⟨fun i ↦ (hU_cont i).mul continuousOn_const,
    fun i t ht ↦ ?_⟩
  have hd := hasDerivAt_frobMul (hU_deriv i t ht) (hasDerivAt_const t L)
  rw [Matrix.mul_zero, add_zero, Matrix.mul_assoc,
    ← skewCoupling_mul_unitary (fun k ↦ U k t) hL i] at hd
  exact hd

/-- **Proposition 2.1(ii)** (right-translation invariance for `(B-1)`): if `U` solves
`IsContinuousLoheRightInvSol H κ U` and `L \in \mathbf{U}(d)`, then `V_i(t) = U_i(t) L` solves the
same right-invariant system. -/
theorem IsContinuousLoheRightInvSol.mul_unitary
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} {κ : ℝ}
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ} (hU : IsContinuousLoheRightInvSol H κ U)
    {L : Matrix (Fin d) (Fin d) ℂ} (hL : L ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    IsContinuousLoheRightInvSol H κ (fun i t ↦ U i t * L) := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨hU_cont, hU_deriv⟩ := isContinuousLoheRightInvSol_iff.1 hU
  refine isContinuousLoheRightInvSol_iff.2 ⟨fun i ↦ (hU_cont i).mul continuousOn_const,
    fun i t ht ↦ ?_⟩
  obtain ⟨V, hV, hVU⟩ := hU_deriv i t ht
  have hd := hasDerivAt_frobMul hV (hasDerivAt_const t L)
  rw [Matrix.mul_zero, add_zero] at hd
  refine ⟨V * L, hd, ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc V L, ← Matrix.mul_assoc L Lᴴ,
    unitary_mul_conjTranspose hL, Matrix.one_mul, hVU,
    skewCoupling_mul_unitary (fun k ↦ U k t) hL i]

private lemma exp_neg_I_smul_mul_exp_I_smul (H : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) *
      NormedSpace.exp ((Complex.I * (t : ℂ)) • H) = 1 := by
  have hcomm : Commute (-(Complex.I * (t : ℂ)) • H) ((Complex.I * (t : ℂ)) • H) := by
    change (-(Complex.I * (t : ℂ)) • H) * ((Complex.I * (t : ℂ)) • H) =
      ((Complex.I * (t : ℂ)) • H) * (-(Complex.I * (t : ℂ)) • H)
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_comm]
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, neg_add_cancel, zero_smul,
    NormedSpace.exp_zero]

private lemma hasDerivAt_exp_I_mul_real (c : ℂ) (H : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    open scoped Matrix.Norms.Frobenius in
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((c * (s : ℂ)) • H))
      ((c • H) * NormedSpace.exp ((c * (t : ℂ)) • H)) t ∧
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((c * (s : ℂ)) • H))
      (NormedSpace.exp ((c * (t : ℂ)) • H) * (c • H)) t := by
  open scoped Matrix.Norms.Frobenius in
  have hsmul : ∀ s : ℝ, (c * (s : ℂ)) • H = s • (c • H) := fun s ↦ by
    ext a b; simp [Complex.real_smul]; ring
  simp_rw [hsmul]
  exact ⟨hasDerivAt_exp_smul_const' (c • H) t, hasDerivAt_exp_smul_const (c • H) t⟩

private lemma skewCoupling_unitary_mul (U : Fin N → Matrix (Fin d) (Fin d) ℂ)
    {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : Q ∈ Matrix.unitaryGroup (Fin d) ℂ) (i : Fin N) :
    skewCoupling (fun k ↦ Q * U k) i * (Q * U i) = Q * (skewCoupling U i * U i) := by
  have hconj : skewCoupling (fun k ↦ Q * U k) i = Q * skewCoupling U i * Qᴴ := by
    rw [skewCoupling_eq_sum, skewCoupling_eq_sum, Matrix.mul_smul, Matrix.smul_mul,
      Finset.mul_sum, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hconj]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Qᴴ Q, unitary_conjTranspose_mul hQ, Matrix.one_mul]

/-- Uniqueness of the free Lohe flow `\dot{F}(t) = -\mathrm{i} H F(t)` with `F(0) = I_d` on
`[0, \infty)`: `F(t) = \exp(-\mathrm{i} t H)`. -/
theorem freeLoheFlow_eq_exp {H : Matrix (Fin d) (Fin d) ℂ} {F : ℝ → Matrix (Fin d) (Fin d) ℂ} :
    open scoped Matrix.Norms.Frobenius in
    ContinuousOn F (Ici 0) → F 0 = 1 →
    (∀ t : ℝ, 0 < t → HasDerivAt F (-(Complex.I) • H * F t) t) →
    ∀ {t : ℝ}, 0 ≤ t → F t = NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) := by
  open scoped Matrix.Norms.Frobenius in
  intro hF_cont hF₀ hF_deriv t ht
  let E_pos : ℝ → Matrix (Fin d) (Fin d) ℂ :=
    fun s ↦ NormedSpace.exp ((Complex.I * (s : ℂ)) • H)
  have hE_cont : Continuous E_pos :=
    continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_exp_I_mul_real Complex.I H s).1.continuousAt
  have hprod : E_pos t * F t = E_pos 0 * F 0 := by
    refine eq_on_Ici_of_hasDerivAt_zero (hE_cont.continuousOn.mul hF_cont) (fun s hs ↦ ?_) ht
    have hd := hasDerivAt_frobMul (hasDerivAt_exp_I_mul_real Complex.I H s).2 (hF_deriv s hs)
    have hzero : E_pos s * (Complex.I • H) * F s + E_pos s * (-(Complex.I) • H * F s) = 0 := by
      rw [Matrix.mul_assoc (E_pos s), ← Matrix.mul_add, ← Matrix.add_mul, ← add_smul,
        add_neg_cancel, zero_smul, Matrix.zero_mul, Matrix.mul_zero]
    rwa [hzero] at hd
  rw [show E_pos 0 = 1 by simp [E_pos], hF₀, Matrix.mul_one] at hprod
  calc F t = (NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) * E_pos t) * F t := by
        rw [exp_neg_I_smul_mul_exp_I_smul, Matrix.one_mul]
    _ = NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) := by
        rw [Matrix.mul_assoc, hprod, Matrix.mul_one]

/-- **Proposition 2.1(iii)** (forward solution splitting): if `F` solves the free flow
`\dot{F} = -\mathrm{i} H F` (`F(0) = I_d`) for Hermitian `H` and `L` solves the pure Lohe flow
`(B-4)` (`H_i = 0`) with unitary initial data `U_0`, then `F(t) = \exp(-\mathrm{i} t H)` and
`U_i(t) := F(t) L_i(t)` solves `(B-1)` with identical Hamiltonian `H` and `U_i(0) = U_{0,i}`. -/
theorem isContinuousLoheMatrixSol_of_freeFlow_mul
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) {κ : ℝ}
    {L : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ} {U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hL : IsContinuousLoheMatrixSol (fun _ ↦ 0) κ L)
    (hL₀ : ∀ i, L i 0 = U₀ i) (hU₀ : ∀ i, U₀ i ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {F : ℝ → Matrix (Fin d) (Fin d) ℂ} :
    open scoped Matrix.Norms.Frobenius in
    ContinuousOn F (Ici 0) → F 0 = 1 →
    (∀ t : ℝ, 0 < t → HasDerivAt F (-(Complex.I) • H * F t) t) →
    (∀ t ≥ 0, F t = NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)) ∧
      IsContinuousLoheMatrixSol (fun _ ↦ H) κ (fun i t ↦ F t * L i t) ∧
      (∀ i, F 0 * L i 0 = U₀ i) ∧
      ∀ i, ∀ t ≥ 0, F t * L i t ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  open scoped Matrix.Norms.Frobenius in
  intro hF_cont hF₀ hF_deriv
  obtain ⟨hL_cont, hL_deriv⟩ := isContinuousLoheMatrixSol_iff.1 hL
  have hF_eq : ∀ t ≥ 0, F t = NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) :=
    fun t ht ↦ freeLoheFlow_eq_exp hF_cont hF₀ hF_deriv ht
  have hU_sol : IsContinuousLoheMatrixSol (fun _ ↦ H) κ (fun i t ↦ F t * L i t) := by
    refine isContinuousLoheMatrixSol_iff.2
      ⟨fun i ↦ hF_cont.mul (hL_cont i), fun i t ht ↦ ?_⟩
    have hFt_unit : F t ∈ Matrix.unitaryGroup (Fin d) ℂ := by
      rw [hF_eq t ht.le]; exact exp_neg_I_smul_mem_unitaryGroup hH t
    have hd := hasDerivAt_frobMul (hF_deriv t ht) (hL_deriv i t ht)
    have halg : (-(Complex.I) • H * F t) * L i t +
        F t * ((-(Complex.I) • (0 : Matrix (Fin d) (Fin d) ℂ) +
          (κ : ℂ) • skewCoupling (fun k ↦ L k t) i) * L i t) =
        (-(Complex.I) • H + (κ : ℂ) • skewCoupling (fun k ↦ F t * L k t) i) *
          (F t * L i t) := by
      simp only [smul_zero, zero_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc]
      rw [← skewCoupling_unitary_mul (fun k ↦ L k t) hFt_unit i]
    rwa [halg] at hd
  have hinit : ∀ i, F 0 * L i 0 = U₀ i := fun i ↦ by rw [hF₀, Matrix.one_mul, hL₀ i]
  exact ⟨hF_eq, hU_sol, hinit, fun i t ht ↦
    hU_sol.mem_unitaryGroup (fun _ ↦ hH) (fun k ↦ by rw [hinit k]; exact hU₀ k) i ht⟩

/-- **Proposition 2.1(iii)** (converse solution splitting): if `U` solves `(B-1)` with homogeneous
Hermitian Hamiltonian `H` and unitary initial data, then `L_i(t) := \exp(\mathrm{i} t H) U_i(t)`
solves the pure Lohe flow `(B-4)` (`H_i = 0`), stays in `\mathbf{U}(d)`, and recovers
`U_i(t) = \exp(-\mathrm{i} t H) L_i(t)`. -/
theorem isContinuousLoheMatrixSol_exp_I_smul_mul
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) {κ : ℝ}
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hU : IsContinuousLoheMatrixSol (fun _ ↦ H) κ U)
    (hU₀ : ∀ i, U i 0 ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    IsContinuousLoheMatrixSol (fun _ ↦ 0) κ
        (fun i t ↦ NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * U i t) ∧
      (∀ (i : Fin N) (t : ℝ), NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) *
        (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * U i t) = U i t) ∧
      ∀ (i : Fin N) (t : ℝ), 0 ≤ t → NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * U i t ∈
        Matrix.unitaryGroup (Fin d) ℂ := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨hU_cont, hU_deriv⟩ := isContinuousLoheMatrixSol_iff.1 hU
  let Q : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t ↦ NormedSpace.exp ((Complex.I * (t : ℂ)) • H)
  have hQ_unit : ∀ t : ℝ, Q t ∈ Matrix.unitaryGroup (Fin d) ℂ := fun t ↦ by
    have heq : (Complex.I * (t : ℂ)) • H = -(Complex.I * ((-t : ℝ) : ℂ)) • H := by
      push_cast; rw [mul_neg, neg_neg]
    dsimp [Q]; rw [heq]; exact exp_neg_I_smul_mem_unitaryGroup hH (-t)
  have hQ_cont : Continuous Q :=
    continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_exp_I_mul_real Complex.I H t).1.continuousAt
  have hL_sol : IsContinuousLoheMatrixSol (fun _ ↦ 0) κ (fun i t ↦ Q t * U i t) := by
    refine isContinuousLoheMatrixSol_iff.2
      ⟨fun i ↦ hQ_cont.continuousOn.mul (hU_cont i), fun i t ht ↦ ?_⟩
    have hd := hasDerivAt_frobMul (hasDerivAt_exp_I_mul_real Complex.I H t).2 (hU_deriv i t ht)
    have halg : (Q t * (Complex.I • H)) * U i t +
        Q t * ((-(Complex.I) • H + (κ : ℂ) • skewCoupling (fun k ↦ U k t) i) * U i t) =
        (-(Complex.I) • (0 : Matrix (Fin d) (Fin d) ℂ) +
          (κ : ℂ) • skewCoupling (fun k ↦ Q t * U k t) i) * (Q t * U i t) := by
      rw [smul_zero, zero_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc (Q t),
        ← add_assoc, ← Matrix.mul_add (Q t), ← Matrix.add_mul, ← add_smul,
        add_neg_cancel, zero_smul, Matrix.zero_mul, Matrix.mul_zero, zero_add, Matrix.smul_mul,
        Matrix.mul_smul, ← skewCoupling_unitary_mul (fun k ↦ U k t) (hQ_unit t) i, Matrix.smul_mul]
    rwa [halg] at hd
  refine ⟨hL_sol, fun i t ↦ by
      rw [← Matrix.mul_assoc, exp_neg_I_smul_mul_exp_I_smul, Matrix.one_mul],
    fun i t ht ↦ Submonoid.mul_mem _ (hQ_unit t) (hU.mem_unitaryGroup (fun _ ↦ hH) hU₀ i ht)⟩

end ContinuousLoheMatrixBasic

/-! ### Section 2.2: Continuous Swarm Sphere Invariance and Homogeneous Splitting -/

section ContinuousLoheSphereBasic

variable {N d : ℕ}

private lemma continuousOn_finset_sum_aux {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℝ → E} {S : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) : ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr
      fun t _ ↦ by simp [Finset.sum_insert ha]

private lemma toEuclideanLin_coord (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    Matrix.toEuclideanLin M v a = ∑ b : Fin d, M a b * v b := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_mul_apply (A B : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  ext a
  simp_rw [toEuclideanLin_coord, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inner_skew_toEuclideanLin_self {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ωᵀ = -Ω)
    (u : EuclideanSpace ℝ (Fin d)) : inner ℝ u (Matrix.toEuclideanLin Ω u) = 0 := by
  have hadj : inner ℝ (Matrix.toEuclideanLin Ω u) u =
      inner ℝ u (Matrix.toEuclideanLin (-Ω) u) := by
    rw [← show Ωᴴ = -Ω by simpa using hΩ, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact (LinearMap.adjoint_inner_right _ u u).symm
  rw [map_neg, LinearMap.neg_apply, inner_neg_right, real_inner_comm u] at hadj; linarith

private lemma inner_exp_skew_toEuclideanLin {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ωᵀ = -Ω)
    (r : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (Matrix.toEuclideanLin (NormedSpace.exp (r • Ω)) u)
      (Matrix.toEuclideanLin (NormedSpace.exp (r • Ω)) v) = inner ℝ u v := by
  set Q := NormedSpace.exp (r • Ω)
  have hcomm : Commute ((-r) • Ω) (r • Ω) := by
    change ((-r) • Ω) * (r • Ω) = (r • Ω) * ((-r) • Ω)
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_comm]
  have horth : Qᵀ * Q = 1 := by
    rw [show Qᵀ = NormedSpace.exp ((-r) • Ω) by
        rw [← Matrix.exp_transpose, Matrix.transpose_smul, hΩ, smul_neg, ← neg_smul],
      ← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero]
  have hadj : inner ℝ (Matrix.toEuclideanLin Q u) (Matrix.toEuclideanLin Q v) =
      inner ℝ u (Matrix.toEuclideanLin Qᵀ (Matrix.toEuclideanLin Q v)) := by
    rw [show Qᵀ = Qᴴ from rfl, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact (LinearMap.adjoint_inner_right _ u _).symm
  rw [hadj, ← toEuclideanLin_mul_apply, horth]; simp

private lemma norm_exp_skew_toEuclideanLin {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ωᵀ = -Ω)
    (r : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin (NormedSpace.exp (r • Ω)) u‖ = ‖u‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [← real_inner_self_eq_norm_sq, inner_exp_skew_toEuclideanLin hΩ r u u,
      real_inner_self_eq_norm_sq]

/-- Unit-sphere invariance of the continuous Lohe sphere model `(B-5)`: if each `\Omega_i` is
skew-symmetric and `‖x_i(0)‖ = 1`, then `‖x_i(t)‖ = 1` for all `t \ge 0`. -/
theorem IsContinuousLoheSphereSol.norm_eq_one
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} (hΩ : ∀ i, (Ω i)ᵀ = -Ω i) {κ : ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsContinuousLoheSphereSol Ω κ x)
    (hx₀ : ∀ i, ‖x i 0‖ = 1) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    ‖x i t‖ = 1 := by
  obtain ⟨hx_cont, hx_deriv⟩ := isContinuousLoheSphereSol_iff.1 hx
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hx₀ i
  · let y : ℝ → ℝ := fun s ↦ ‖x i s‖ ^ 2 - 1
    let a : ℝ → ℝ := fun s ↦ -2 * κ * inner ℝ (x i s) (sphereMean (fun k ↦ x k s))
    have hm_cont : ContinuousOn (fun s ↦ sphereMean (fun k ↦ x k s)) (Ici 0) := by
      simp only [sphereMean_def]
      exact (continuousOn_const (c := (N : ℝ)⁻¹)).smul
        (continuousOn_finset_sum_aux Finset.univ fun k _ ↦ hx_cont k)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_const.mul ((hx_cont i |>.mono Icc_subset_Ici_self).inner
        (hm_cont.mono Icc_subset_Ici_self)) : ContinuousOn a (Icc 0 t))
    let C : ℝ := max M 0 + 1
    let g : ℝ → ℝ := fun s ↦ Real.exp (-(2 * C) * s) * y s ^ 2
    have hg_cont : ContinuousOn g (Icc 0 t) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (((((hx_cont i).mono Icc_subset_Ici_self).norm.pow 2).sub continuousOn_const).pow 2)
    have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g
        (2 * Real.exp (-(2 * C) * s) * (a s - C) * y s ^ 2) s := fun s hs ↦ by
      have hy_d : HasDerivAt y (a s * y s) s := by
        have halg : 2 * inner ℝ (x i s) (Matrix.toEuclideanLin (Ω i) (x i s) +
            κ • sphereTangentProj (x i s) (sphereMean (fun k ↦ x k s))) = a s * y s := by
          rw [inner_add_right, inner_skew_toEuclideanLin_self (hΩ i), zero_add,
            inner_smul_right, sphereTangentProj_def, inner_sub_right, inner_smul_right,
            real_inner_self_eq_norm_sq]
          dsimp [a, y]; ring
        simpa [y, halg] using (hx_deriv i s hs.1).norm_sq.sub_const (1 : ℝ)
      have hexp_d : HasDerivAt (fun τ ↦ Real.exp (-(2 * C) * τ))
          (-(2 * C) * Real.exp (-(2 * C) * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-(2 * C))).exp
      refine (hexp_d.mul (hy_d.pow 2)).congr_deriv ?_
      change -(2 * C) * Real.exp (-(2 * C) * s) * y s ^ 2 +
        Real.exp (-(2 * C) * s) * ((2 : ℕ) * y s ^ (2 - 1) * (a s * y s)) = _
      push_cast; ring
    have hg_anti : AntitoneOn g (Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hg_cont
        (fun s hs ↦ by
          rw [interior_Icc] at hs; exact (hg_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ ?_)
      rw [interior_Icc] at hs; rw [(hg_deriv s hs).deriv]
      have ha_abs : |a s| ≤ M := Real.norm_eq_abs (a s) ▸ hM s ⟨hs.1.le, hs.2.le⟩
      have ha_le : a s ≤ C :=
        (le_abs_self (a s)).trans (ha_abs.trans (by dsimp [C]; linarith [le_max_left M 0]))
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (sq_nonneg _)
    have hgt_le : g t ≤ 0 := by
      have hy₀ : y 0 = 0 := by simp [y, hx₀ i]
      simpa [g, hy₀] using hg_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    have hgt_eq : g t = 0 := le_antisymm hgt_le (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    have hyt_eq : y t = 0 := (mul_eq_zero.1 hgt_eq).elim
      (fun hexp ↦ False.elim ((Real.exp_pos _).ne' hexp)) sq_eq_zero_iff.1
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by dsimp [y] at hyt_eq; linarith)

/-- Homogeneous solution splitting for the continuous Lohe sphere model `(B-5)`
(`main.tex` lines 364, 477): for skew-symmetric `\Omega` and a solution `x` to `(B-5)` with
`\Omega_i = \Omega` and `‖x_i(0)‖ = 1`, the rotating-frame configuration
`y_i(t) := e^{-t \Omega} x_i(t)` solves `(B-6)` (`\Omega_i = 0`) with `y_i(0) = x_i(0)` and
`‖y_i(t)‖ = 1` for all `t \ge 0`. -/
theorem isContinuousLoheSphereSol_exp_neg_smul
    {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ωᵀ = -Ω) {κ : ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsContinuousLoheSphereSol (fun _ ↦ Ω) κ x) (hx₀ : ∀ i, ‖x i 0‖ = 1) :
    IsContinuousLoheSphereSol (fun _ ↦ 0) κ
        (fun i t ↦ Matrix.toEuclideanLin (NormedSpace.exp ((-t) • Ω)) (x i t)) ∧
      (∀ i, Matrix.toEuclideanLin (NormedSpace.exp ((-(0 : ℝ)) • Ω)) (x i 0) = x i 0) ∧
      ∀ i, ∀ t ≥ 0, ‖Matrix.toEuclideanLin (NormedSpace.exp ((-t) • Ω)) (x i t)‖ = 1 := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨hx_cont, hx_deriv⟩ := isContinuousLoheSphereSol_iff.1 hx
  let Q : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ NormedSpace.exp ((-t) • Ω)
  have hQ_d : ∀ t : ℝ, HasDerivAt Q (Q t * (-Ω)) t := fun t ↦ by
    have hsmul : ∀ s : ℝ, (-s) • Ω = s • (-Ω) := fun s ↦ by rw [neg_smul, smul_neg]
    dsimp [Q]; simp_rw [hsmul]; exact hasDerivAt_exp_smul_const (-Ω) t
  have hQ_cont : Continuous Q := continuous_iff_continuousAt.2 fun t ↦ (hQ_d t).continuousAt
  let projCLM : Fin d → Fin d → Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := fun a b ↦
    LinearMap.mkContinuous
      { toFun := fun M ↦ M a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 fun M ↦ by rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm M a b
  let y : Fin N → ℝ → EuclideanSpace ℝ (Fin d) := fun i t ↦ Matrix.toEuclideanLin (Q t) (x i t)
  have hy_cont : ∀ i, ContinuousOn (y i) (Ici 0) := fun i ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_continuousOn <|
      continuousOn_pi.2 fun a ↦ (continuousOn_finset_sum_aux Finset.univ fun b _ ↦
        ((projCLM a b).continuous.comp hQ_cont).continuousOn.mul
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) b).comp_continuousOn (hx_cont i))).congr
        fun t _ ↦ (toEuclideanLin_coord (Q t) (x i t) a).symm
  have hy_sol : IsContinuousLoheSphereSol (fun _ ↦ 0) κ y := by
    refine isContinuousLoheSphereSol_iff.2 ⟨hy_cont, fun i t ht ↦ ?_⟩
    have hxd_coord : ∀ b : Fin d, HasDerivAt (fun s ↦ x i s b)
        ((Matrix.toEuclideanLin Ω (x i t) +
          κ • sphereTangentProj (x i t) (sphereMean (fun k ↦ x k t))) b) t := fun b ↦
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) b).hasFDerivAt.comp_hasDerivAt t (hx_deriv i t ht)
    let rhs := Matrix.toEuclideanLin (0 : Matrix (Fin d) (Fin d) ℝ) (y i t) +
      κ • sphereTangentProj (y i t) (sphereMean (fun k ↦ y k t))
    have hm : sphereMean (fun k ↦ y k t) =
        Matrix.toEuclideanLin (Q t) (sphereMean (fun k ↦ x k t)) := by
      simp [y, sphereMean_def, map_smul, map_sum]
    have hrhs_eq : rhs = Matrix.toEuclideanLin (Q t)
        (κ • sphereTangentProj (x i t) (sphereMean (fun k ↦ x k t))) := by
      simp only [rhs, map_zero, LinearMap.zero_apply, zero_add, hm, sphereTangentProj_def, y,
        map_smul, map_sub]
      rw [inner_exp_skew_toEuclideanLin hΩ (-t)]
    have hcoord_d : ∀ a : Fin d, HasDerivAt (fun s ↦ y i s a) (rhs a) t := fun a ↦ by
      have hd_sum := HasDerivAt.fun_sum (u := Finset.univ) fun b _ ↦
        ((projCLM a b).hasFDerivAt.comp_hasDerivAt t (hQ_d t)).mul (hxd_coord b)
      have hfun : (fun s ↦ ∑ b : Fin d, (projCLM a b ∘ Q) s * (x i s).ofLp b) =
          fun s ↦ (y i s).ofLp a := funext fun s ↦ (toEuclideanLin_coord (Q s) (x i s) a).symm
      change HasDerivAt (fun s ↦ ∑ b : Fin d, (projCLM a b ∘ Q) s * (x i s).ofLp b) _ t at hd_sum
      rw [hfun] at hd_sum
      refine hd_sum.congr_deriv ?_
      rw [hrhs_eq, ← show (Matrix.toEuclideanLin (Q t * (-Ω)) (x i t) +
          Matrix.toEuclideanLin (Q t) (Matrix.toEuclideanLin Ω (x i t) +
            κ • sphereTangentProj (x i t) (sphereMean (fun k ↦ x k t)))) =
          Matrix.toEuclideanLin (Q t)
            (κ • sphereTangentProj (x i t) (sphereMean (fun k ↦ x k t))) by
        rw [map_add, ← toEuclideanLin_mul_apply, Matrix.mul_neg, map_neg, LinearMap.neg_apply,
          neg_add_cancel_left]]
      rw [PiLp.add_apply, toEuclideanLin_coord, toEuclideanLin_coord, ← Finset.sum_add_distrib]
      rfl
    have hfderiv : HasFDerivAt (y i) (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) rhs) t := by
      rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
      intro a; rw [hasFDerivWithinAt_univ]
      exact (hcoord_d a).hasFDerivAt.congr_fderiv (by ext; simp)
    simpa [rhs] using hfderiv.hasDerivAt
  refine ⟨hy_sol, fun i ↦ by simp, fun i t ht ↦ ?_⟩
  rw [norm_exp_skew_toEuclideanLin hΩ (-t)]
  exact hx.norm_eq_one (fun _ ↦ hΩ) hx₀ i ht

end ContinuousLoheSphereBasic

end Papers.arxiv_2110_12366
