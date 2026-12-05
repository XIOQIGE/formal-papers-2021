module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue M. Lu, "Householder Dice: A Matrix-Free
   Algorithm for Simulating Dynamics on Gaussian and Random Orthogonal Ensembles",
   arXiv:2101.07464, https://arxiv.org/abs/2101.07464, DOI:
   https://doi.org/10.1109/tit.2021.3114351. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07464.Householder
public import Papers.arxiv_2101_07464.Dynamics
public import Papers.arxiv_2101_07464.GaussianDiceStep

/-!
# Gaussian Householder Dice: Pathwise Coupling and Theorem 1 (``)

Pathwise equivalence between direct matrix simulation on the invariant representation `gaussRep`
(``) and Algorithm 1 (`hdGaussianTrajectory`, ``),
distributional invariance (`map_gaussRep_eq`), and Theorem 1 (``) over both `ℝ`
(`thm_gaussian_real`) and `ℂ` (`thm_gaussian_complex`) from `arXiv:2101.07464`. Uses standard Lean
axioms.

## Main declarations

* `gaussRep_mulVec_eq`, `gaussRep_conjTranspose_mulVec_eq`, `gaussRep_applyMode_eq`:
  matrix-vector action of the invariant representation `` on step iterates.
* `directTrajectory_gaussRep_eq`: pointwise pathwise coupling between `directTrajectory` on
  `gaussRep` and `hdGaussianTrajectory` for all `xInit, g, G`.
* `measurable_gaussRep`, `map_snocGaussStep`, `map_gaussRep_eq`: measurability, step-vector
  product decomposition, and inductive distributional invariance of `(xInit, gaussRep k ...)`.
* `thm_gaussian`, `thm_gaussian_real`, `thm_gaussian_complex`: Theorem 1 (``)
  for general invariant i.i.d. laws, real Ginibre matrices, and complex Ginibre matrices.
-/

public section
noncomputable section

namespace Papers.arxiv_2101_07464

open Complex Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal Matrix

/-! ### Pathwise coupling via `gaussRep` (``) -/

section PathwiseCoupling

private lemma castVec_eq_self {𝕜 : Type*} {p : ℕ} (h : p = p) (v : Fin p → 𝕜) :
    castVec h v = v := castVec_rfl v

private lemma applyMode_eq_direct {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (Q : Matrix (Fin m) (Fin n) 𝕜) {md : AccessMode} (hmd : md = .direct)
    (v : Fin (inDim m n md) → 𝕜) :
    applyMode Q md v = castVec (by rw [hmd, outDim_direct])
      (Q *ᵥ castVec (by rw [hmd, inDim_direct]) v) := by
  subst hmd
  have h1 : applyMode Q .direct v = applyMode Q .direct (castVec (by rw [inDim_direct]) v) := by
    congr 1; exact (castVec_eq_self _ _).symm
  exact (h1.trans (applyMode_direct Q _)).trans (castVec_eq_self _ _).symm

private lemma applyMode_eq_adjoint {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (Q : Matrix (Fin m) (Fin n) 𝕜) {md : AccessMode} (hmd : md = .adjoint)
    (v : Fin (inDim m n md) → 𝕜) :
    applyMode Q md v = castVec (by rw [hmd, outDim_adjoint])
      (Qᴴ *ᵥ castVec (by rw [hmd, inDim_adjoint]) v) := by
  subst hmd
  have h1 : applyMode Q .adjoint v =
      applyMode Q .adjoint (castVec (by rw [inDim_adjoint]) v) := by
    congr 1; exact (castVec_eq_self _ _).symm
  exact (h1.trans (applyMode_adjoint Q _)).trans (castVec_eq_self _ _).symm

/-- Action of `gaussRep k` on `x_t` when step `t` (`t.1 < k`) is `.direct`. -/
theorem gaussRep_mulVec_eq {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (k : ℕ) (hk : k ≤ T)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode)
    (g : GaussStepPrefix 𝕜 m n mode k hk) (G : Matrix (Fin m) (Fin n) 𝕜)
    (t : Fin T) (ht : t.1 < k) (hmd : mode t = .direct) :
    let st := gaussHDState hm hn f xInit k hk g
    let xt := castVec (by rw [hmd, inDim_direct]) (castVec
      (trajDim_step_eq m n T d initMode mode finalMode t) (st.xPref ⟨d + t.1, by omega⟩))
    gaussRep hm hn k hk f xInit g G *ᵥ xt =
      ∑ i ∈ Finset.range (t.1 + 1), (star (st.rluv.v i) ⬝ᵥ xt) • st.rluv.u i := by
  intro st xt
  have hsf := gaussHDState_step_formulas hm hn f xInit k hk g
  have hRs := gaussHDState_R_mulVec_of_suffixZero hm hn f xInit hk g
  let rt := rCount mode t.1
  have hrt1_le : rt + 1 ≤ rCount mode k := by
    rw [← rCount_succ_direct mode t.isLt hmd]; exact rCount_mono mode ht
  have hRt := (hsf t.1 ht).1 hmd
  let w := prefixProdRight st.rluv.R (rt + 1) *ᵥ xt
  have hw_zero : ∀ a : Fin n, rt + 1 ≤ a.1 → w a = 0 := by
    rw [← suffixProj_mulVec_eq_zero_iff]
    have hPR1 : w = st.rluv.R rt *ᵥ (prefixProdRight st.rluv.R rt *ᵥ xt) := by
      dsimp [w]; rw [prefixProdRight_step, ← Matrix.mulVec_mulVec]
    rw [hPR1, hRt.1]
    exact suffixProj_succ_mulVec_genHouseholder ⟨rt, rCount_lt mode hn t.isLt⟩ _
  have hPR_const : ∀ j, rt + 1 ≤ j → prefixProdRight st.rluv.R j *ᵥ xt = w := fun j hj ↦
    prefixProdRight_mulVec_eq_of_suffixZero hj st.rluv.R xt hw_zero
      fun s _ _ u hu ↦ hRs s hu
  have htail : (((prefixProdRight st.rluv.L (lCount mode k))ᴴ * suffixProj m (lCount mode k) *
      G * suffixProj n (rCount mode k) * prefixProdRight st.rluv.R (rCount mode k)) :
        Matrix (Fin m) (Fin n) 𝕜) *ᵥ xt = 0 := by
    simp only [← Matrix.mulVec_mulVec]
    rw [hPR_const (rCount mode k) hrt1_le, suffixProj_mulVec_of_suffixZero hrt1_le hw_zero,
      Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hfuture : ∀ i ∈ Finset.Ico (t.1 + 1) k,
      (star (st.rluv.v i) ⬝ᵥ xt) • st.rluv.u i = 0 := by
    intro i hi
    obtain ⟨hit, hik⟩ := Finset.mem_Ico.mp hi
    have hdot : star (st.rluv.v i) ⬝ᵥ xt = 0 := by
      let ti : Fin T := ⟨i, lt_of_lt_of_le hik hk⟩
      have hri_ge : rt + 1 ≤ rCount mode i := by
        rw [← rCount_succ_direct mode t.isLt hmd]; exact rCount_mono mode hit
      by_cases hmi : mode ti = .direct
      · rw [((hsf i hik).1 hmi).2.2, ← vecMul_eq_star_conjTranspose_mulVec, star_single_one,
          ← Matrix.dotProduct_mulVec, hPR_const (rCount mode i + 1) (by omega)]
        exact single_dotProduct_of_suffixZero
          (k := ⟨rCount mode i, rCount_lt mode hn (lt_of_lt_of_le hik hk)⟩) hri_ge hw_zero
      · have hmi' : mode ti = .adjoint := by cases h : mode ti <;> simp_all
        rw [((hsf i hik).2 hmi').2.2, Matrix.mulVec_mulVec, ← suffixProj_conjTranspose,
          ← Matrix.conjTranspose_mul, ← vecMul_eq_star_conjTranspose_mulVec,
          ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, hPR_const (rCount mode i) hri_ge,
          suffixProj_mulVec_of_suffixZero hri_ge hw_zero, dotProduct_zero]
    rw [hdot, zero_smul]
  rw [gaussRep_def, Matrix.add_mulVec, Matrix.sum_mulVec, htail, add_zero]
  simp_rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul]
  rw [← Finset.sum_range_add_sum_Ico _ (show t.1 + 1 ≤ k from ht),
    Finset.sum_eq_zero hfuture, add_zero]

/-- Action of `(gaussRep k)ᴴ` on `x_t` when step `t` (`t.1 < k`) is `.adjoint`. -/
theorem gaussRep_conjTranspose_mulVec_eq {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (k : ℕ) (hk : k ≤ T)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode)
    (g : GaussStepPrefix 𝕜 m n mode k hk) (G : Matrix (Fin m) (Fin n) 𝕜)
    (t : Fin T) (ht : t.1 < k) (hmd : mode t = .adjoint) :
    let st := gaussHDState hm hn f xInit k hk g
    let xt := castVec (by rw [hmd, inDim_adjoint]) (castVec
      (trajDim_step_eq m n T d initMode mode finalMode t) (st.xPref ⟨d + t.1, by omega⟩))
    (gaussRep hm hn k hk f xInit g G)ᴴ *ᵥ xt =
      ∑ i ∈ Finset.range (t.1 + 1), (star (st.rluv.u i) ⬝ᵥ xt) • st.rluv.v i := by
  intro st xt
  have hsf := gaussHDState_step_formulas hm hn f xInit k hk g
  have hLs := gaussHDState_L_mulVec_of_suffixZero hm hn f xInit hk g
  let ℓt := lCount mode t.1
  have hℓt1_le : ℓt + 1 ≤ lCount mode k := by
    rw [← lCount_succ_adjoint mode t.isLt hmd]; exact lCount_mono mode ht
  have hLt := (hsf t.1 ht).2 hmd
  let w := prefixProdRight st.rluv.L (ℓt + 1) *ᵥ xt
  have hw_zero : ∀ a : Fin m, ℓt + 1 ≤ a.1 → w a = 0 := by
    rw [← suffixProj_mulVec_eq_zero_iff]
    have hPL1 : w = st.rluv.L ℓt *ᵥ (prefixProdRight st.rluv.L ℓt *ᵥ xt) := by
      dsimp [w]; rw [prefixProdRight_step, ← Matrix.mulVec_mulVec]
    rw [hPL1, hLt.1]
    exact suffixProj_succ_mulVec_genHouseholder ⟨ℓt, lCount_lt mode hm t.isLt⟩ _
  have hPL_const : ∀ j, ℓt + 1 ≤ j → prefixProdRight st.rluv.L j *ᵥ xt = w := fun j hj ↦
    prefixProdRight_mulVec_eq_of_suffixZero hj st.rluv.L xt hw_zero
      fun s _ _ u hu ↦ hLs s hu
  have hrepH : (gaussRep hm hn k hk f xInit g G)ᴴ =
      ∑ i ∈ Finset.range k, Matrix.vecMulVec (st.rluv.v i) (star (st.rluv.u i)) +
        (((prefixProdRight st.rluv.R (rCount mode k))ᴴ * suffixProj n (rCount mode k) *
          Gᴴ * suffixProj m (lCount mode k) * prefixProdRight st.rluv.L (lCount mode k)) :
          Matrix (Fin n) (Fin m) 𝕜) := by
    rw [gaussRep_def, Matrix.conjTranspose_add, Matrix.conjTranspose_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.conjTranspose_vecMulVec, star_star]
    · dsimp only [st]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        suffixProj_conjTranspose, ← Matrix.mul_assoc]
  have htail : (((prefixProdRight st.rluv.R (rCount mode k))ᴴ * suffixProj n (rCount mode k) *
      Gᴴ * suffixProj m (lCount mode k) * prefixProdRight st.rluv.L (lCount mode k)) :
        Matrix (Fin n) (Fin m) 𝕜) *ᵥ xt = 0 := by
    simp only [← Matrix.mulVec_mulVec]
    rw [hPL_const (lCount mode k) hℓt1_le, suffixProj_mulVec_of_suffixZero hℓt1_le hw_zero,
      Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hfuture : ∀ i ∈ Finset.Ico (t.1 + 1) k,
      (star (st.rluv.u i) ⬝ᵥ xt) • st.rluv.v i = 0 := by
    intro i hi
    obtain ⟨hit, hik⟩ := Finset.mem_Ico.mp hi
    have hdot : star (st.rluv.u i) ⬝ᵥ xt = 0 := by
      let ti : Fin T := ⟨i, lt_of_lt_of_le hik hk⟩
      have hℓi_ge : ℓt + 1 ≤ lCount mode i := by
        rw [← lCount_succ_adjoint mode t.isLt hmd]; exact lCount_mono mode hit
      by_cases hmi : mode ti = .direct
      · rw [((hsf i hik).1 hmi).2.1, Matrix.mulVec_mulVec, ← suffixProj_conjTranspose,
          ← Matrix.conjTranspose_mul, ← vecMul_eq_star_conjTranspose_mulVec,
          ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, hPL_const (lCount mode i) hℓi_ge,
          suffixProj_mulVec_of_suffixZero hℓi_ge hw_zero, dotProduct_zero]
      · have hmi' : mode ti = .adjoint := by cases h : mode ti <;> simp_all
        rw [((hsf i hik).2 hmi').2.1, ← vecMul_eq_star_conjTranspose_mulVec, star_single_one,
          ← Matrix.dotProduct_mulVec, hPL_const (lCount mode i + 1) (by omega)]
        exact single_dotProduct_of_suffixZero
          (k := ⟨lCount mode i, lCount_lt mode hm (lt_of_lt_of_le hik hk)⟩) hℓi_ge hw_zero
    rw [hdot, zero_smul]
  rw [hrepH, Matrix.add_mulVec, Matrix.sum_mulVec, htail, add_zero]
  simp_rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul]
  rw [← Finset.sum_range_add_sum_Ico _ (show t.1 + 1 ≤ k from ht),
    Finset.sum_eq_zero hfuture, add_zero]

/-- Action of `gaussRep k` on step vector `x_t` for `t.1 < k` matches Algorithm 1 output `y_t`
(``, ``). -/
theorem gaussRep_applyMode_eq {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (k : ℕ) (hk : k ≤ T)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode)
    (g : GaussStepPrefix 𝕜 m n mode k hk) (G : Matrix (Fin m) (Fin n) 𝕜)
    (t : Fin T) (ht : t.1 < k) :
    let st := gaussHDState hm hn f xInit k hk g
    let xt := castVec (trajDim_step_eq m n T d initMode mode finalMode t)
      (st.xPref ⟨d + t.1, by omega⟩)
    applyMode (gaussRep hm hn k hk f xInit g G) (mode t) xt =
      if hmd : mode t = .direct then
        castVec (by rw [hmd, outDim_direct]) (∑ i ∈ Finset.range (t.1 + 1),
          (star (st.rluv.v i) ⬝ᵥ castVec (by rw [hmd, inDim_direct]) xt) • st.rluv.u i)
      else
        have hmd' : mode t = .adjoint := by cases h : mode t <;> simp_all
        castVec (by rw [hmd', outDim_adjoint]) (∑ i ∈ Finset.range (t.1 + 1),
          (star (st.rluv.u i) ⬝ᵥ castVec (by rw [hmd', inDim_adjoint]) xt) • st.rluv.v i) := by
  intro st xt
  by_cases hmd : mode t = .direct
  · rw [dite_eq_left hmd, applyMode_eq_direct _ hmd,
      gaussRep_mulVec_eq hm hn k hk f xInit g G t ht hmd]
  · have hmd' : mode t = .adjoint := by cases h : mode t <;> simp_all
    rw [dite_eq_right hmd, applyMode_eq_adjoint _ hmd',
      gaussRep_conjTranspose_mulVec_eq hm hn k hk f xInit g G t ht hmd']

/-- **Pathwise coupling**: for EVERY `xInit, g, G`, direct simulation on `gaussRep T ... G` equals
the matrix-free Algorithm 1 trajectory `hdGaussianTrajectory`. -/
theorem directTrajectory_gaussRep_eq {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) (g : GaussStepVecs 𝕜 m n T mode)
    (G : Matrix (Fin m) (Fin n) 𝕜) :
    directTrajectory (gaussRep hm hn T le_rfl f xInit (restrictStepVecs T le_rfl g) G) f xInit =
      hdGaussianTrajectory hm hn f xInit g := by
  rw [hdGaussianTrajectory_eq_oracleIterate]
  refine directTrajectory_eq_oracleIterate _ (gaussOracle hm hn g) f xInit fun t ↦ ?_
  have hxtT : (oracleIterate (gaussOracle hm hn g) f xInit) ⟨d + t.1, by omega⟩ =
      (gaussHDState hm hn f xInit T le_rfl (restrictStepVecs T le_rfl g)).xPref
        ⟨d + t.1, by omega⟩ :=
    (gaussHDState_xPref_eq_oracleIterate hm hn f xInit g le_rfl ⟨d + t.1, by omega⟩).symm
  have hxt_lt : (gaussHDState hm hn f xInit T le_rfl (restrictStepVecs T le_rfl g)).xPref
        ⟨d + t.1, by omega⟩ =
      (gaussHDState hm hn f xInit t.1 (Nat.le_of_lt t.isLt)
        (restrictStepVecs t.1 (Nat.le_of_lt t.isLt) g)).xPref ⟨d + t.1, by omega⟩ :=
    gaussHDState_xPref_lt hm hn f xInit g (Nat.le_of_lt t.isLt) le_rfl (Nat.le_of_lt t.isLt)
      ⟨d + t.1, by omega⟩
  have hpr := gaussHDState_prefix_le hm hn f xInit g t.isLt le_rfl t.isLt
  have hrestr : (fun j : Fin t.1 ↦ restrictStepVecs (t.1 + 1) t.isLt g j.castSucc) =
      restrictStepVecs t.1 (Nat.le_of_lt t.isLt) g :=
    funext fun j ↦ by simp [restrictStepVecs_apply]
  have hlast : restrictStepVecs (t.1 + 1) t.isLt g (Fin.last t.1) = g t := by
    rw [restrictStepVecs_apply]; simp only [Fin.val_last, Fin.eta]
  rw [hxtT, gaussRep_applyMode_eq hm hn T le_rfl f xInit (restrictStepVecs T le_rfl g) G t t.isLt,
    hdGaussianTrajectory_step_y]
  by_cases hmd : mode t = .direct
  · rw [dite_eq_left hmd, gaussAdvance_direct hm hn t.1 t.isLt _ _ _ hmd]; dsimp only
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : i < t.1 + 1 := Finset.mem_range.mp hi
    have hu := hpr.2.2.1 i hi1
    have hv := hpr.2.2.2 i hi1
    rw [gaussHDState_succ_rluv hm hn f xInit t.1 t.isLt, hrestr, hlast,
      gaussAdvance_direct hm hn t.1 t.isLt _ _ _ hmd] at hu hv
    dsimp only at hu hv
    rw [hu, hv, hxt_lt]
  · have hmd' : mode t = .adjoint := by cases h : mode t <;> simp_all
    rw [dite_eq_right hmd, gaussAdvance_adjoint hm hn t.1 t.isLt _ _ _ hmd']; dsimp only
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : i < t.1 + 1 := Finset.mem_range.mp hi
    have hu := hpr.2.2.1 i hi1
    have hv := hpr.2.2.2 i hi1
    rw [gaussHDState_succ_rluv hm hn f xInit t.1 t.isLt, hrestr, hlast,
      gaussAdvance_adjoint hm hn t.1 t.isLt _ _ _ hmd'] at hu hv
    dsimp only at hu hv
    rw [hu, hv, hxt_lt]

end PathwiseCoupling

/-! ### Distributional invariance and Theorem 1 (``) -/

section DistributionalInvariance

private lemma measurable_matrix_mul_pair {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SecondCountableTopology 𝕜] {p q r : ℕ}
    {A : α → Matrix (Fin p) (Fin q) 𝕜} (hA : Measurable A)
    {B : α → Matrix (Fin q) (Fin r) 𝕜} (hB : Measurable B) : Measurable fun a ↦ A a * B a := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    ((measurable_matrix_entry i k).comp hA).mul ((measurable_matrix_entry k j).comp hB)

private lemma measurable_matrix_mulVec_pair {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SecondCountableTopology 𝕜] {p q : ℕ}
    {A : α → Matrix (Fin p) (Fin q) 𝕜} (hA : Measurable A) {x : α → Fin q → 𝕜}
    (hx : Measurable x) : Measurable fun a ↦ A a *ᵥ x a := by
  refine measurable_pi_iff.mpr fun i ↦ ?_; simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    ((measurable_matrix_entry i j).comp hA).mul ((measurable_pi_apply j).comp hx)

private lemma measurable_matrix_conjTranspose {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {p q : ℕ} {A : α → Matrix (Fin p) (Fin q) 𝕜}
    (hA : Measurable A) : Measurable fun a ↦ (A a)ᴴ := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [Matrix.conjTranspose_apply]
  exact continuous_star.measurable.comp ((measurable_matrix_entry j i).comp hA)

private lemma measurable_vecMulVec_pair {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SecondCountableTopology 𝕜] {p q : ℕ}
    {u : α → Fin p → 𝕜} (hu : Measurable u) {v : α → Fin q → 𝕜} (hv : Measurable v) :
    Measurable fun a ↦ Matrix.vecMulVec (u a) (v a) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    ((measurable_pi_apply i).comp hu).mul ((measurable_pi_apply j).comp hv)

private lemma measurable_matrix_add_pair {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SecondCountableTopology 𝕜] {p q : ℕ}
    {A B : α → Matrix (Fin p) (Fin q) 𝕜} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun a ↦ A a + B a := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [Matrix.add_apply]
  exact ((measurable_matrix_entry i j).comp hA).add ((measurable_matrix_entry i j).comp hB)

private lemma measurable_matrix_sum {α 𝕜 ι : Type*} [MeasurableSpace α] [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SecondCountableTopology 𝕜] {p q : ℕ}
    (s : Finset ι) {F : ι → α → Matrix (Fin p) (Fin q) 𝕜} (hF : ∀ x ∈ s, Measurable (F x)) :
    Measurable fun a ↦ ∑ x ∈ s, F x a := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [Matrix.sum_apply]
  exact Finset.measurable_sum s fun x hx ↦ (measurable_matrix_entry i j).comp (hF x hx)

private lemma measurable_snocGaussStep {𝕜 : Type*} [MeasurableSpace 𝕜] {m n T : ℕ}
    {mode : Fin T → AccessMode} {k : ℕ} (hk1 : k + 1 ≤ T) :
    Measurable fun p : GaussStepPrefix 𝕜 m n mode k (Nat.le_of_succ_le hk1) ×
        (Fin (outDim m n (mode ⟨k, hk1⟩)) → 𝕜) ↦ snocGaussStep hk1 p.1 p.2 := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases hi : i.1 < k
  · have heq : (fun p : GaussStepPrefix 𝕜 m n mode k (Nat.le_of_succ_le hk1) ×
          (Fin (outDim m n (mode ⟨k, hk1⟩)) → 𝕜) ↦ snocGaussStep hk1 p.1 p.2 i) =
        fun p ↦ p.1 ⟨i.1, hi⟩ := funext fun p ↦ by rw [snocGaussStep_def]; exact dite_eq_left hi
    rw [heq]; exact (measurable_pi_apply (⟨i.1, hi⟩ : Fin k)).comp measurable_fst
  · have hik : i = Fin.last k := Fin.ext (by have := i.isLt; simp; omega)
    subst hik
    have heq : (fun p : GaussStepPrefix 𝕜 m n mode k (Nat.le_of_succ_le hk1) ×
          (Fin (outDim m n (mode ⟨k, hk1⟩)) → 𝕜) ↦
          snocGaussStep hk1 p.1 p.2 (Fin.last k)) = Prod.snd :=
      funext fun p ↦ snocGaussStep_last hk1 p.1 p.2
    rw [heq]; exact measurable_snd

/-- Joint measurability of `((xInit, g), G) ↦ gaussRep hm hn k hk f xInit g G`. -/
theorem measurable_gaussRep {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [SecondCountableTopology 𝕜] {m n T d : ℕ} {initMode : Fin d → AccessMode}
    {mode : Fin T → AccessMode} {finalMode : AccessMode} (hm : T ≤ m) (hn : T ≤ n)
    (k : ℕ) (hk : k ≤ T) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t))) :
    Measurable fun p : (InitVec 𝕜 m n T d initMode mode finalMode ×
        GaussStepPrefix 𝕜 m n mode k hk) × Matrix (Fin m) (Fin n) 𝕜 ↦
      gaussRep hm hn k hk f p.1.1 p.1.2 p.2 := by
  simp_rw [gaussRep_def]
  obtain ⟨_, hR, hL, hu, hv⟩ := measurable_gaussHDState hm hn f hf k hk
  have hsum : Measurable fun p : (InitVec 𝕜 m n T d initMode mode finalMode ×
        GaussStepPrefix 𝕜 m n mode k hk) × Matrix (Fin m) (Fin n) 𝕜 ↦
      ∑ i ∈ Finset.range k, Matrix.vecMulVec
        ((gaussHDState hm hn f p.1.1 k hk p.1.2).rluv.u i)
        (star ((gaussHDState hm hn f p.1.1 k hk p.1.2).rluv.v i)) :=
    measurable_matrix_sum (Finset.range k) fun i _ ↦ measurable_vecMulVec_pair
      ((hu i).comp measurable_fst) (measurable_pi_iff.mpr fun j ↦
        continuous_star.measurable.comp ((measurable_pi_apply j).comp ((hv i).comp measurable_fst)))
  have hPL : Measurable fun p : (InitVec 𝕜 m n T d initMode mode finalMode ×
        GaussStepPrefix 𝕜 m n mode k hk) × Matrix (Fin m) (Fin n) 𝕜 ↦
      (prefixProdRight (gaussHDState hm hn f p.1.1 k hk p.1.2).rluv.L (lCount mode k))ᴴ :=
    measurable_matrix_conjTranspose
      ((measurable_prefixProdRight _ fun j _ ↦ hL j).comp measurable_fst)
  have hPR : Measurable fun p : (InitVec 𝕜 m n T d initMode mode finalMode ×
        GaussStepPrefix 𝕜 m n mode k hk) × Matrix (Fin m) (Fin n) 𝕜 ↦
      prefixProdRight (gaussHDState hm hn f p.1.1 k hk p.1.2).rluv.R (rCount mode k) :=
    (measurable_prefixProdRight _ fun j _ ↦ hR j).comp measurable_fst
  exact measurable_matrix_add_pair hsum (measurable_matrix_mul_pair (measurable_matrix_mul_pair
    (measurable_matrix_mul_pair (measurable_matrix_mul_pair hPL measurable_const) measurable_snd)
    measurable_const) hPR)

/-- Product factorization of `gaussStepMeasurePrefix` at `k + 1` via `snocGaussStep`. -/
theorem map_snocGaussStep {𝕜 : Type*} [MeasurableSpace 𝕜] (μ₀ : Measure 𝕜)
    [IsProbabilityMeasure μ₀] {m n T : ℕ} {mode : Fin T → AccessMode} {k : ℕ}
    (hk1 : k + 1 ≤ T) :
    ((gaussStepMeasurePrefix μ₀ m n mode k (Nat.le_of_succ_le hk1)).prod
        (Measure.pi fun _ : Fin (outDim m n (mode ⟨k, hk1⟩)) ↦ μ₀)).map
      (fun p ↦ snocGaussStep hk1 p.1 p.2) =
      gaussStepMeasurePrefix μ₀ m n mode (k + 1) hk1 := by
  symm; rw [gaussStepMeasurePrefix_def]; refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_snocGaussStep hk1) (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : GaussStepPrefix 𝕜 m n mode k (Nat.le_of_succ_le hk1) ×
        (Fin (outDim m n (mode ⟨k, hk1⟩)) → 𝕜) ↦ snocGaussStep hk1 p.1 p.2) ⁻¹'
        (Set.univ.pi s) =
      (Set.univ.pi fun j : Fin k ↦ s j.castSucc) ×ˢ s (Fin.last k) := by
    ext ⟨gPref, gk⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    rw [Fin.forall_fin_succ']
    simp [snocGaussStep_castSucc, snocGaussStep_last]
  rw [hpre, Measure.prod_prod, gaussStepMeasurePrefix_def, Measure.pi_pi, Fin.prod_univ_castSucc]
  rfl

private lemma map_prod_snd_mul_rowReplace_star {𝕜 α : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] [MeasurableSpace α] {ν : Measure α} {μ₀ : Measure 𝕜}
    [IsProbabilityMeasure μ₀] (hstar : μ₀.map star = μ₀)
    (hinv : ∀ p (U : Matrix (Fin p) (Fin p) 𝕜), Uᴴ * U = 1 →
      (Measure.pi fun _ : Fin p ↦ μ₀).map U.mulVec = Measure.pi fun _ : Fin p ↦ μ₀)
    {m n : ℕ} (k : Fin m) {L : α → Matrix (Fin m) (Fin m) 𝕜} (hL_meas : Measurable L)
    (hL_unit : ∀ a, (L a)ᴴ * L a = 1) :
    (ν.prod ((Measure.pi fun _ : Fin n ↦ μ₀).prod (matMeasure μ₀ m n))).map
        (fun x : α × ((Fin n → 𝕜) × Matrix (Fin m) (Fin n) 𝕜) ↦
          (x.1, L x.1 * rowReplace k x.2.2 (star x.2.1))) =
      ν.prod (matMeasure μ₀ m n) := by
  let sw : α × ((Fin n → 𝕜) × Matrix (Fin m) (Fin n) 𝕜) →
      α × ((Fin n → 𝕜) × Matrix (Fin m) (Fin n) 𝕜) :=
    Prod.map id (Prod.map (star : (Fin n → 𝕜) → (Fin n → 𝕜)) id)
  let main : α × ((Fin n → 𝕜) × Matrix (Fin m) (Fin n) 𝕜) → α × Matrix (Fin m) (Fin n) 𝕜 :=
    fun x ↦ (x.1, L x.1 * rowReplace k x.2.2 x.2.1)
  have hstar_vec : Measurable (star : (Fin n → 𝕜) → (Fin n → 𝕜)) :=
    measurable_pi_iff.mpr fun i ↦ continuous_star.measurable.comp (measurable_pi_apply i)
  have hsw : Measurable sw := measurable_id.prodMap (hstar_vec.prodMap measurable_id)
  have hmain : Measurable main := by
    refine measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_)
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun r _ ↦
      ((measurable_matrix_entry i r).comp (hL_meas.comp measurable_fst)).mul
        ((measurable_matrix_entry r j).comp ((measurable_rowReplace k).comp
          ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))))
  have hstar_pi : (Measure.pi fun _ : Fin n ↦ μ₀).map (star : (Fin n → 𝕜) → (Fin n → 𝕜)) =
      Measure.pi fun _ : Fin n ↦ μ₀ := by
    change (Measure.pi fun _ : Fin n ↦ μ₀).map (fun v i ↦ star (v i)) = _
    rw [Measure.pi_map_pi fun _ ↦ continuous_star.aemeasurable]; congr 1; funext _; exact hstar
  have hsw_map : (ν.prod ((Measure.pi fun _ : Fin n ↦ μ₀).prod (matMeasure μ₀ m n))).map sw =
      ν.prod ((Measure.pi fun _ : Fin n ↦ μ₀).prod (matMeasure μ₀ m n)) := by
    change (ν.prod ((Measure.pi fun _ : Fin n ↦ μ₀).prod (matMeasure μ₀ m n))).map
      (Prod.map id (Prod.map (star : (Fin n → 𝕜) → (Fin n → 𝕜)) id)) = _
    rw [← Measure.map_prod_map _ _ measurable_id (hstar_vec.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hstar_vec measurable_id, Measure.map_id, Measure.map_id, hstar_pi]
  have hcomp : (fun x : α × ((Fin n → 𝕜) × Matrix (Fin m) (Fin n) 𝕜) ↦
      (x.1, L x.1 * rowReplace k x.2.2 (star x.2.1))) = main ∘ sw := rfl
  rw [hcomp, ← Measure.map_map hmain hsw, hsw_map]
  exact map_prod_snd_mul_rowReplace hinv k hL_meas hL_unit

private lemma prod_reassoc_snoc_map {α β γ δ θ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] [MeasurableSpace θ] (ν : Measure α)
    (μb : Measure β) [IsProbabilityMeasure μb] (μc : Measure γ) [IsProbabilityMeasure μc]
    (μd : Measure δ) [IsProbabilityMeasure μd] (snoc : β → γ → θ)
    (hsnoc : Measurable fun q : β × γ ↦ snoc q.1 q.2) :
    ((ν.prod μb).prod (μc.prod μd)).map
        (fun p : (α × β) × (γ × δ) ↦ (p.1.1, (snoc p.1.2 p.2.1, p.2.2))) =
      ν.prod (((μb.prod μc).map (fun q ↦ snoc q.1 q.2)).prod μd) := by
  let m1 : (α × β) × (γ × δ) → ((α × β) × γ) × δ := (MeasurableEquiv.prodAssoc).symm
  let m2 : ((α × β) × γ) × δ → (α × (β × γ)) × δ := Prod.map MeasurableEquiv.prodAssoc id
  let m3 : (α × (β × γ)) × δ → α × ((β × γ) × δ) := MeasurableEquiv.prodAssoc
  let m4 : α × ((β × γ) × δ) → α × (θ × δ) := Prod.map id (Prod.map (fun q ↦ snoc q.1 q.2) id)
  have hm1 : Measurable m1 := (MeasurableEquiv.prodAssoc).symm.measurable
  have hm2 : Measurable m2 := (MeasurableEquiv.prodAssoc).measurable.prodMap measurable_id
  have hm3 : Measurable m3 := (MeasurableEquiv.prodAssoc).measurable
  have hm4 : Measurable m4 := measurable_id.prodMap (hsnoc.prodMap measurable_id)
  have hcomp : (fun p : (α × β) × (γ × δ) ↦ (p.1.1, (snoc p.1.2 p.2.1, p.2.2))) =
      m4 ∘ m3 ∘ m2 ∘ m1 := rfl
  have hmap1 : ((ν.prod μb).prod (μc.prod μd)).map m1 = ((ν.prod μb).prod μc).prod μd :=
    (measurePreserving_prodAssoc (ν.prod μb) μc μd).symm.map_eq
  have hmap2 : (((ν.prod μb).prod μc).prod μd).map m2 = (ν.prod (μb.prod μc)).prod μd := by
    rw [← Measure.map_prod_map _ _ (MeasurableEquiv.prodAssoc).measurable measurable_id,
      Measure.map_id, (measurePreserving_prodAssoc ν μb μc).map_eq]
  have hmap3 : ((ν.prod (μb.prod μc)).prod μd).map m3 = ν.prod ((μb.prod μc).prod μd) :=
    (measurePreserving_prodAssoc ν (μb.prod μc) μd).map_eq
  have hmap4 : (ν.prod ((μb.prod μc).prod μd)).map m4 =
      ν.prod (((μb.prod μc).map (fun q ↦ snoc q.1 q.2)).prod μd) := by
    rw [← Measure.map_prod_map _ _ measurable_id (hsnoc.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hsnoc measurable_id, Measure.map_id, Measure.map_id]
  rw [hcomp, ← Measure.map_map hm4 (hm3.comp (hm2.comp hm1)),
    ← Measure.map_map hm3 (hm2.comp hm1), ← Measure.map_map hm2 hm1,
    hmap1, hmap2, hmap3, hmap4]

private lemma map_castVec_pi {𝕜 : Type*} [MeasurableSpace 𝕜] (μ₀ : Measure 𝕜) {p q : ℕ}
    (h : p = q) :
    (Measure.pi fun _ : Fin p ↦ μ₀).map (castVec h) = Measure.pi fun _ : Fin q ↦ μ₀ := by
  subst h
  rw [show (castVec (rfl : p = p) : (Fin p → 𝕜) → (Fin p → 𝕜)) = id from funext castVec_rfl,
    Measure.map_id]

/-- **Inductive distributional invariance**: for any `k ≤ T`, `(xInit, gaussRep k ... xInit g G)`
has law `ν.prod (matMeasure μ₀ m n)`. -/
theorem map_gaussRep_eq {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [SecondCountableTopology 𝕜] {m n T d : ℕ} {initMode : Fin d → AccessMode}
    {mode : Fin T → AccessMode} {finalMode : AccessMode} (hm : T ≤ m) (hn : T ≤ n)
    (ν : Measure (InitVec 𝕜 m n T d initMode mode finalMode))
    (μ₀ : Measure 𝕜) [IsProbabilityMeasure μ₀] (hstar : μ₀.map star = μ₀)
    (hinv : ∀ p (U : Matrix (Fin p) (Fin p) 𝕜), Uᴴ * U = 1 →
      (Measure.pi fun _ : Fin p ↦ μ₀).map U.mulVec = Measure.pi fun _ : Fin p ↦ μ₀)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t)))
    (k : ℕ) (hk : k ≤ T) :
    (ν.prod ((gaussStepMeasurePrefix μ₀ m n mode k hk).prod (matMeasure μ₀ m n))).map
      (fun p ↦ (p.1, gaussRep hm hn k hk f p.1 p.2.1 p.2.2)) =
      ν.prod (matMeasure μ₀ m n) := by
  induction k with
  | zero =>
    have hfn : (fun p : InitVec 𝕜 m n T d initMode mode finalMode ×
          (GaussStepPrefix 𝕜 m n mode 0 hk × Matrix (Fin m) (Fin n) 𝕜) ↦
          (p.1, gaussRep hm hn 0 hk f p.1 p.2.1 p.2.2)) = Prod.map id Prod.snd := by
      funext p; rw [gaussRep_zero]; rfl
    rw [hfn, ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
      Measure.map_snd_prod, measure_univ, one_smul]
  | succ k ih =>
    have hk_le : k ≤ T := Nat.le_of_succ_le hk
    let μPref := gaussStepMeasurePrefix μ₀ m n mode k hk_le
    let μgk := Measure.pi fun _ : Fin (outDim m n (mode ⟨k, hk⟩)) ↦ μ₀
    let μG := matMeasure μ₀ m n
    have hsnoc_meas := measurable_snocGaussStep (𝕜 := 𝕜) (m := m) (n := n) (mode := mode) hk
    have hreass := prod_reassoc_snoc_map ν μPref μgk μG (snocGaussStep hk) hsnoc_meas
    rw [map_snocGaussStep μ₀ hk] at hreass
    let F : InitVec 𝕜 m n T d initMode mode finalMode ×
          (GaussStepPrefix 𝕜 m n mode (k + 1) hk × Matrix (Fin m) (Fin n) 𝕜) →
        InitVec 𝕜 m n T d initMode mode finalMode × Matrix (Fin m) (Fin n) 𝕜 :=
      fun p ↦ (p.1, gaussRep hm hn (k + 1) hk f p.1 p.2.1 p.2.2)
    have hF_meas : Measurable F :=
      measurable_fst.prodMk ((measurable_gaussRep hm hn (k + 1) hk f hf).comp
        ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)))
    let S : (InitVec 𝕜 m n T d initMode mode finalMode × GaussStepPrefix 𝕜 m n mode k hk_le) ×
          ((Fin (outDim m n (mode ⟨k, hk⟩)) → 𝕜) × Matrix (Fin m) (Fin n) 𝕜) →
        InitVec 𝕜 m n T d initMode mode finalMode ×
          (GaussStepPrefix 𝕜 m n mode (k + 1) hk × Matrix (Fin m) (Fin n) 𝕜) :=
      fun p ↦ (p.1.1, (snocGaussStep hk p.1.2 p.2.1, p.2.2))
    have hS_meas : Measurable S :=
      (measurable_fst.comp measurable_fst).prodMk ((hsnoc_meas.comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd))
    change (ν.prod ((gaussStepMeasurePrefix μ₀ m n mode (k + 1) hk).prod μG)).map F = _
    rw [← hreass, Measure.map_map hF_meas hS_meas]
    have hcomp : F ∘ S = (fun q : (InitVec 𝕜 m n T d initMode mode finalMode ×
            GaussStepPrefix 𝕜 m n mode k hk_le) × Matrix (Fin m) (Fin n) 𝕜 ↦
          (q.1.1, gaussRep hm hn k hk_le f q.1.1 q.1.2 q.2)) ∘
        (fun p ↦ (p.1, gaussStepMat hm hn k hk f p.1.1 p.1.2 p.2.1 p.2.2)) := by
      funext p; exact congrArg (p.1.1, ·) (gaussRep_step hm hn k hk f p.1.1 p.1.2 p.2.1 p.2.2)
    have hrep_meas : Measurable fun q : (InitVec 𝕜 m n T d initMode mode finalMode ×
          GaussStepPrefix 𝕜 m n mode k hk_le) × Matrix (Fin m) (Fin n) 𝕜 ↦
        (q.1.1, gaussRep hm hn k hk_le f q.1.1 q.1.2 q.2) :=
      (measurable_fst.comp measurable_fst).prodMk (measurable_gaussRep hm hn k hk_le f hf)
    have hrep2_meas : Measurable fun p : InitVec 𝕜 m n T d initMode mode finalMode ×
          (GaussStepPrefix 𝕜 m n mode k hk_le × Matrix (Fin m) (Fin n) 𝕜) ↦
        (p.1, gaussRep hm hn k hk_le f p.1 p.2.1 p.2.2) :=
      measurable_fst.prodMk ((measurable_gaussRep hm hn k hk_le f hf).comp
        ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)))
    have hcomp2 : (fun q : (InitVec 𝕜 m n T d initMode mode finalMode ×
            GaussStepPrefix 𝕜 m n mode k hk_le) × Matrix (Fin m) (Fin n) 𝕜 ↦
          (q.1.1, gaussRep hm hn k hk_le f q.1.1 q.1.2 q.2)) =
        (fun p : InitVec 𝕜 m n T d initMode mode finalMode ×
            (GaussStepPrefix 𝕜 m n mode k hk_le × Matrix (Fin m) (Fin n) 𝕜) ↦
          (p.1, gaussRep hm hn k hk_le f p.1 p.2.1 p.2.2)) ∘ MeasurableEquiv.prodAssoc := rfl
    obtain ⟨hX, hR, hL, _, _⟩ := measurable_gaussHDState hm hn f hf k hk_le
    have hxt : Measurable fun a : InitVec 𝕜 m n T d initMode mode finalMode ×
          GaussStepPrefix 𝕜 m n mode k hk_le ↦
        castVec (trajDim_step_eq m n T d initMode mode finalMode ⟨k, hk⟩)
          ((gaussHDState hm hn f a.1 k hk_le a.2).xPref ⟨d + k, by omega⟩) :=
      (measurable_castVec _).comp
        ((measurable_pi_apply (⟨d + k, by omega⟩ : Fin (d + k + 1))).comp hX)
    by_cases hmd : mode ⟨k, hk⟩ = .direct
    · let r := rCount mode k
      let hr : r < n := rCount_lt mode hn hk
      let Rfn : InitVec 𝕜 m n T d initMode mode finalMode × GaussStepPrefix 𝕜 m n mode k hk_le →
          Matrix (Fin n) (Fin n) 𝕜 := fun a ↦
        genHouseholder ⟨r, hr⟩ (prefixProdRight (gaussHDState hm hn f a.1 k hk_le a.2).rluv.R r *ᵥ
          castVec (by rw [hmd, inDim_direct]) (castVec (trajDim_step_eq m n T d initMode mode
            finalMode ⟨k, hk⟩) ((gaussHDState hm hn f a.1 k hk_le a.2).xPref ⟨d + k, by omega⟩)))
      have hRfn_meas : Measurable Rfn :=
        (measurable_genHouseholder _).comp (measurable_matrix_mulVec_pair
          (measurable_prefixProdRight _ fun j _ ↦ hR j) ((measurable_castVec _).comp hxt))
      have hRfn_unit : ∀ a, (Rfn a)ᴴ * Rfn a = 1 :=
        fun a ↦ genHouseholder_conjTranspose_mul ⟨r, hr⟩ _
      have hstep_meas : Measurable fun p : (InitVec 𝕜 m n T d initMode mode finalMode ×
            GaussStepPrefix 𝕜 m n mode k hk_le) ×
            ((Fin (outDim m n (mode ⟨k, hk⟩)) → 𝕜) × Matrix (Fin m) (Fin n) 𝕜) ↦
          (p.1, gaussStepMat hm hn k hk f p.1.1 p.1.2 p.2.1 p.2.2) := by
        simp_rw [gaussStepMat_direct hm hn k hk _ _ _ _ _ hmd]
        refine measurable_fst.prodMk (measurable_matrix_mul_pair ((measurable_colReplace _).comp
          ((measurable_snd.comp measurable_snd).prodMk ((measurable_castVec _).comp
            (measurable_fst.comp measurable_snd)))) (hRfn_meas.comp measurable_fst))
      have hstep_map : ((ν.prod μPref).prod (μgk.prod μG)).map (fun p ↦
            (p.1, gaussStepMat hm hn k hk f p.1.1 p.1.2 p.2.1 p.2.2)) =
          (ν.prod μPref).prod μG := by
        let cv : (Fin (outDim m n (mode ⟨k, hk⟩)) → 𝕜) → (Fin m → 𝕜) :=
          castVec (by rw [hmd, outDim_direct])
        have hcv_meas : Measurable cv := measurable_castVec _
        let sw : (InitVec 𝕜 m n T d initMode mode finalMode ×
              GaussStepPrefix 𝕜 m n mode k hk_le) ×
              ((Fin (outDim m n (mode ⟨k, hk⟩)) → 𝕜) × Matrix (Fin m) (Fin n) 𝕜) →
            (InitVec 𝕜 m n T d initMode mode finalMode × GaussStepPrefix 𝕜 m n mode k hk_le) ×
              ((Fin m → 𝕜) × Matrix (Fin m) (Fin n) 𝕜) :=
          Prod.map id (Prod.map cv id)
        have hsw_meas : Measurable sw := measurable_id.prodMap (hcv_meas.prodMap measurable_id)
        have hsw_map : ((ν.prod μPref).prod (μgk.prod μG)).map sw =
            (ν.prod μPref).prod ((Measure.pi fun _ : Fin m ↦ μ₀).prod μG) := by
          change ((ν.prod μPref).prod (μgk.prod μG)).map (Prod.map id (Prod.map cv id)) = _
          rw [← Measure.map_prod_map _ _ measurable_id (hcv_meas.prodMap measurable_id),
            ← Measure.map_prod_map _ _ hcv_meas measurable_id, Measure.map_id, Measure.map_id,
            map_castVec_pi μ₀ (by rw [hmd, outDim_direct])]
        let main : (InitVec 𝕜 m n T d initMode mode finalMode ×
              GaussStepPrefix 𝕜 m n mode k hk_le) ×
              ((Fin m → 𝕜) × Matrix (Fin m) (Fin n) 𝕜) →
            (InitVec 𝕜 m n T d initMode mode finalMode × GaussStepPrefix 𝕜 m n mode k hk_le) ×
              Matrix (Fin m) (Fin n) 𝕜 :=
          fun y ↦ (y.1, colReplace ⟨r, hr⟩ y.2.2 y.2.1 * Rfn y.1)
        have hmain_meas : Measurable main :=
          measurable_fst.prodMk (measurable_matrix_mul_pair ((measurable_colReplace _).comp
            ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)))
            (hRfn_meas.comp measurable_fst))
        have heq : (fun p : (InitVec 𝕜 m n T d initMode mode finalMode ×
              GaussStepPrefix 𝕜 m n mode k hk_le) ×
              ((Fin (outDim m n (mode ⟨k, hk⟩)) → 𝕜) × Matrix (Fin m) (Fin n) 𝕜) ↦
            (p.1, gaussStepMat hm hn k hk f p.1.1 p.1.2 p.2.1 p.2.2)) = main ∘ sw := by
          funext p; exact congrArg (p.1, ·) (gaussStepMat_direct hm hn k hk _ _ _ _ _ hmd)
        rw [heq, ← Measure.map_map hmain_meas hsw_meas, hsw_map]
        exact map_prod_snd_colReplace_mul hinv ⟨r, hr⟩ hRfn_meas hRfn_unit
      rw [hcomp, ← Measure.map_map hrep_meas hstep_meas, hstep_map, hcomp2,
        ← Measure.map_map hrep2_meas (MeasurableEquiv.prodAssoc).measurable,
        (measurePreserving_prodAssoc ν μPref μG).map_eq]
      exact ih hk_le
    · have hmd' : mode ⟨k, hk⟩ = .adjoint := by cases h : mode ⟨k, hk⟩ <;> simp_all
      let ℓ := lCount mode k
      let hℓ : ℓ < m := lCount_lt mode hm hk
      let Lfn : InitVec 𝕜 m n T d initMode mode finalMode × GaussStepPrefix 𝕜 m n mode k hk_le →
          Matrix (Fin m) (Fin m) 𝕜 := fun a ↦
        (genHouseholder ⟨ℓ, hℓ⟩ (prefixProdRight (gaussHDState hm hn f a.1 k hk_le a.2).rluv.L ℓ *ᵥ
          castVec (by rw [hmd', inDim_adjoint]) (castVec (trajDim_step_eq m n T d initMode mode
            finalMode ⟨k, hk⟩) ((gaussHDState hm hn f a.1 k hk_le a.2).xPref ⟨d + k, by omega⟩))))ᴴ
      have hLfn_meas : Measurable Lfn := measurable_matrix_conjTranspose
        ((measurable_genHouseholder _).comp (measurable_matrix_mulVec_pair
          (measurable_prefixProdRight _ fun j _ ↦ hL j) ((measurable_castVec _).comp hxt)))
      have hLfn_unit : ∀ a, (Lfn a)ᴴ * Lfn a = 1 := fun a ↦ by
        dsimp only [Lfn]; rw [Matrix.conjTranspose_conjTranspose]
        exact genHouseholder_mul_conjTranspose ⟨ℓ, hℓ⟩ _
      have hstep_meas : Measurable fun p : (InitVec 𝕜 m n T d initMode mode finalMode ×
            GaussStepPrefix 𝕜 m n mode k hk_le) ×
            ((Fin (outDim m n (mode ⟨k, hk⟩)) → 𝕜) × Matrix (Fin m) (Fin n) 𝕜) ↦
          (p.1, gaussStepMat hm hn k hk f p.1.1 p.1.2 p.2.1 p.2.2) := by
        simp_rw [gaussStepMat_adjoint hm hn k hk _ _ _ _ _ hmd']
        refine measurable_fst.prodMk (measurable_matrix_mul_pair (hLfn_meas.comp measurable_fst)
          ((measurable_rowReplace _).comp ((measurable_snd.comp measurable_snd).prodMk
            (measurable_pi_iff.mpr fun i ↦ continuous_star.measurable.comp
              ((measurable_pi_apply i).comp ((measurable_castVec _).comp
                (measurable_fst.comp measurable_snd)))))))
      have hstep_map : ((ν.prod μPref).prod (μgk.prod μG)).map (fun p ↦
            (p.1, gaussStepMat hm hn k hk f p.1.1 p.1.2 p.2.1 p.2.2)) =
          (ν.prod μPref).prod μG := by
        let cv : (Fin (outDim m n (mode ⟨k, hk⟩)) → 𝕜) → (Fin n → 𝕜) :=
          castVec (by rw [hmd', outDim_adjoint])
        have hcv_meas : Measurable cv := measurable_castVec _
        let sw : (InitVec 𝕜 m n T d initMode mode finalMode ×
              GaussStepPrefix 𝕜 m n mode k hk_le) ×
              ((Fin (outDim m n (mode ⟨k, hk⟩)) → 𝕜) × Matrix (Fin m) (Fin n) 𝕜) →
            (InitVec 𝕜 m n T d initMode mode finalMode × GaussStepPrefix 𝕜 m n mode k hk_le) ×
              ((Fin n → 𝕜) × Matrix (Fin m) (Fin n) 𝕜) :=
          Prod.map id (Prod.map cv id)
        have hsw_meas : Measurable sw := measurable_id.prodMap (hcv_meas.prodMap measurable_id)
        have hsw_map : ((ν.prod μPref).prod (μgk.prod μG)).map sw =
            (ν.prod μPref).prod ((Measure.pi fun _ : Fin n ↦ μ₀).prod μG) := by
          change ((ν.prod μPref).prod (μgk.prod μG)).map (Prod.map id (Prod.map cv id)) = _
          rw [← Measure.map_prod_map _ _ measurable_id (hcv_meas.prodMap measurable_id),
            ← Measure.map_prod_map _ _ hcv_meas measurable_id, Measure.map_id, Measure.map_id,
            map_castVec_pi μ₀ (by rw [hmd', outDim_adjoint])]
        let main : (InitVec 𝕜 m n T d initMode mode finalMode ×
              GaussStepPrefix 𝕜 m n mode k hk_le) ×
              ((Fin n → 𝕜) × Matrix (Fin m) (Fin n) 𝕜) →
            (InitVec 𝕜 m n T d initMode mode finalMode × GaussStepPrefix 𝕜 m n mode k hk_le) ×
              Matrix (Fin m) (Fin n) 𝕜 :=
          fun y ↦ (y.1, Lfn y.1 * rowReplace ⟨ℓ, hℓ⟩ y.2.2 (star y.2.1))
        have hmain_meas : Measurable main :=
          measurable_fst.prodMk (measurable_matrix_mul_pair (hLfn_meas.comp measurable_fst)
            ((measurable_rowReplace _).comp ((measurable_snd.comp measurable_snd).prodMk
              (measurable_pi_iff.mpr fun i ↦ continuous_star.measurable.comp
                ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))))))
        have heq : (fun p : (InitVec 𝕜 m n T d initMode mode finalMode ×
              GaussStepPrefix 𝕜 m n mode k hk_le) ×
              ((Fin (outDim m n (mode ⟨k, hk⟩)) → 𝕜) × Matrix (Fin m) (Fin n) 𝕜) ↦
            (p.1, gaussStepMat hm hn k hk f p.1.1 p.1.2 p.2.1 p.2.2)) = main ∘ sw := by
          funext p; exact congrArg (p.1, ·) (gaussStepMat_adjoint hm hn k hk _ _ _ _ _ hmd')
        rw [heq, ← Measure.map_map hmain_meas hsw_meas, hsw_map]
        exact map_prod_snd_mul_rowReplace_star hstar hinv ⟨ℓ, hℓ⟩ hLfn_meas hLfn_unit
      rw [hcomp, ← Measure.map_map hrep_meas hstep_meas, hstep_map, hcomp2,
        ← Measure.map_map hrep2_meas (MeasurableEquiv.prodAssoc).measurable,
        (measurePreserving_prodAssoc ν μPref μG).map_eq]
      exact ih hk_le

/-- General **Theorem 1** (``) over `RCLike 𝕜` for any unitary-invariant and
conjugation-invariant i.i.d. base law `μ₀`: the joint trajectory distributions under Algorithm 1
and direct simulation coincide. -/
theorem thm_gaussian {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [SecondCountableTopology 𝕜] {m n T d : ℕ} {initMode : Fin d → AccessMode}
    {mode : Fin T → AccessMode} {finalMode : AccessMode} (hm : T ≤ m) (hn : T ≤ n)
    (ν : Measure (InitVec 𝕜 m n T d initMode mode finalMode))
    (μ₀ : Measure 𝕜) [IsProbabilityMeasure μ₀] (hstar : μ₀.map star = μ₀)
    (hinv : ∀ p (U : Matrix (Fin p) (Fin p) 𝕜), Uᴴ * U = 1 →
      (Measure.pi fun _ : Fin p ↦ μ₀).map U.mulVec = Measure.pi fun _ : Fin p ↦ μ₀)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t))) :
    (ν.prod (gaussStepMeasure μ₀ m n T mode)).map (fun p ↦ hdGaussianTrajectory hm hn f p.1 p.2) =
      (ν.prod (matMeasure μ₀ m n)).map (fun p ↦ directTrajectory p.2 f p.1) := by
  have hdir_meas : Measurable fun p : InitVec 𝕜 m n T d initMode mode finalMode ×
      Matrix (Fin m) (Fin n) 𝕜 ↦ directTrajectory p.2 f p.1 :=
    (measurable_directTrajectory f hf).comp (measurable_snd.prodMk measurable_fst)
  have hrep_meas : Measurable fun q : InitVec 𝕜 m n T d initMode mode finalMode ×
        (GaussStepPrefix 𝕜 m n mode T le_rfl × Matrix (Fin m) (Fin n) 𝕜) ↦
      (q.1, gaussRep hm hn T le_rfl f q.1 q.2.1 q.2.2) :=
    measurable_fst.prodMk ((measurable_gaussRep hm hn T le_rfl f hf).comp
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))
  have hhd_meas : Measurable fun p : InitVec 𝕜 m n T d initMode mode finalMode ×
      GaussStepVecs 𝕜 m n T mode ↦ hdGaussianTrajectory hm hn f p.1 p.2 :=
    measurable_hdGaussianTrajectory hm hn f hf
  symm
  rw [← map_gaussRep_eq hm hn ν μ₀ hstar hinv f hf T le_rfl, Measure.map_map hdir_meas hrep_meas]
  have hcomp : ((fun p ↦ directTrajectory p.2 f p.1) ∘
        fun q : InitVec 𝕜 m n T d initMode mode finalMode ×
          (GaussStepPrefix 𝕜 m n mode T le_rfl × Matrix (Fin m) (Fin n) 𝕜) ↦
          (q.1, gaussRep hm hn T le_rfl f q.1 q.2.1 q.2.2)) =
      (fun p : InitVec 𝕜 m n T d initMode mode finalMode × GaussStepVecs 𝕜 m n T mode ↦
        hdGaussianTrajectory hm hn f p.1 p.2) ∘ Prod.map id Prod.fst := by
    funext ⟨xInit, g, G⟩
    dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
    rw [← directTrajectory_gaussRep_eq hm hn f xInit g G, restrictStepVecs_T]
  have hproj : (ν.prod ((gaussStepMeasurePrefix μ₀ m n mode T le_rfl).prod (matMeasure μ₀ m n))).map
      (Prod.map id Prod.fst) = ν.prod (gaussStepMeasure μ₀ m n T mode) := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
      Measure.map_fst_prod, measure_univ, one_smul, gaussStepMeasurePrefix_T]
  rw [hcomp, ← Measure.map_map hhd_meas (measurable_id.prodMap measurable_fst), hproj]

/-- **Theorem 1 (``, Real Ginibre Ensemble)**: for `T ≤ min m n`, the joint
distribution of the trajectory generated by Algorithm 1 matches direct simulation on a real
Ginibre matrix `Q ~ stdRealMatrixMeasure m n`. -/
theorem thm_gaussian_real {m n T d : ℕ} {initMode : Fin d → AccessMode}
    {mode : Fin T → AccessMode} {finalMode : AccessMode} (hm : T ≤ m) (hn : T ≤ n)
    (ν : Measure (InitVec ℝ m n T d initMode mode finalMode))
    (f : StepFn ℝ m n T d initMode mode finalMode)
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t))) :
    (ν.prod (gaussStepMeasure (gaussianReal 0 1) m n T mode)).map
        (fun p ↦ hdGaussianTrajectory hm hn f p.1 p.2) =
      (ν.prod (stdRealMatrixMeasure m n)).map (fun p ↦ directTrajectory p.2 f p.1) := by
  rw [stdRealMatrixMeasure_eq_matMeasure]
  exact thm_gaussian hm hn ν (gaussianReal 0 1) Measure.map_id
    (fun _ _ hU ↦ by rw [← stdRealVecMeasure_def]; exact map_mulVec_stdRealVecMeasure hU) f hf

/-- **Theorem 1 (``, Complex Ginibre Ensemble)**: for `T ≤ min m n`, the joint
distribution of the trajectory generated by Algorithm 1 matches direct simulation on a complex
Ginibre matrix `Q ~ stdComplexMatrixMeasure m n`. -/
theorem thm_gaussian_complex {m n T d : ℕ} {initMode : Fin d → AccessMode}
    {mode : Fin T → AccessMode} {finalMode : AccessMode} (hm : T ≤ m) (hn : T ≤ n)
    (ν : Measure (InitVec ℂ m n T d initMode mode finalMode))
    (f : StepFn ℂ m n T d initMode mode finalMode)
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t))) :
    (ν.prod (gaussStepMeasure stdComplexGaussian m n T mode)).map
        (fun p ↦ hdGaussianTrajectory hm hn f p.1 p.2) =
      (ν.prod (stdComplexMatrixMeasure m n)).map (fun p ↦ directTrajectory p.2 f p.1) := by
  rw [stdComplexMatrixMeasure_eq_matMeasure]
  exact thm_gaussian hm hn ν stdComplexGaussian map_star_stdComplexGaussian
    (fun _ _ hU ↦ by rw [← stdComplexVecMeasure_def]; exact map_mulVec_stdComplexVecMeasure hU) f hf

end DistributionalInvariance

end Papers.arxiv_2101_07464
