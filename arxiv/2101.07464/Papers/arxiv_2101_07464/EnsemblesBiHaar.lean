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

public import Papers.arxiv_2101_07464.EnsemblesBiHaarStep

import Mathlib.Tactic.Ring

/-!
# Bi-Invariant Random Matrix Ensemble `Q = U Σ V` (``): General Theorem

Measurability (`measurable_biHaarHDState`, `measurable_biHaarRep`, `measurable_hdBiHaarTrajectory`),
inductive Haar invariance (`map_biHaarRep_eq`), and unified distributional trajectory equivalence
(`thm_biHaar`) for `Q = U * S * V` (``, Section 3.4) of `arXiv:2101.07464`
(Yue M. Lu, "Householder Dice"), proved under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2101_07464

open Complex Filter Function Matrix MeasureTheory ProbabilityTheory Set TauCeti
open scoped ComplexConjugate ENNReal Matrix

/-! ### Joint measurability of `biHaarHDState`, `biHaarRep`, and `hdBiHaarTrajectory` -/

section BiHaarMeasurability

private lemma measurable_unitaryGroup_mulVec_pair {α 𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [MeasurableSpace α] [MeasurableSpace 𝕜] [MeasurableAdd₂ 𝕜] [MeasurableMul₂ 𝕜] {p : ℕ}
    {U : α → Matrix.unitaryGroup (Fin p) 𝕜} (hU : Measurable U) {v : α → Fin p → 𝕜}
    (hv : Measurable v) : Measurable fun a ↦ (U a).1 *ᵥ v a := by
  refine measurable_pi_iff.mpr fun i ↦ ?_; simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    ((measurable_matrix_entry i j).comp (measurable_subtype_coe.comp hU)).mul
      ((measurable_pi_apply j).comp hv)

private lemma measurable_matrix_mulVec_pair' {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SecondCountableTopology 𝕜] {p q : ℕ}
    {A : α → Matrix (Fin p) (Fin q) 𝕜} (hA : Measurable A) {v : α → Fin q → 𝕜}
    (hv : Measurable v) : Measurable fun a ↦ A a *ᵥ v a := by
  refine measurable_pi_iff.mpr fun i ↦ ?_; simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    ((measurable_matrix_entry i j).comp hA).mul ((measurable_pi_apply j).comp hv)

private lemma measurable_matrix_conjTranspose' {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {p q : ℕ} {A : α → Matrix (Fin p) (Fin q) 𝕜}
    (hA : Measurable A) : Measurable fun a ↦ (A a)ᴴ := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [Matrix.conjTranspose_apply]
  exact continuous_star.measurable.comp ((measurable_matrix_entry j i).comp hA)

private lemma measurable_update_nat' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → ℕ → β} (hf : ∀ j, Measurable fun a ↦ f a j) (idx : ℕ) {v : α → β}
    (hv : Measurable v) : ∀ j, Measurable fun a ↦ Function.update (f a) idx (v a) j := fun j ↦ by
  by_cases hj : j = idx
  · subst hj; simpa only [Function.update_self] using hv
  · simpa only [Function.update_of_ne hj] using hf j

private lemma measurable_haarStepLR_Y' {Ω 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [MeasurableSpace Ω] {p : ℕ} (m : AccessMode) {L R : Ω → ℕ → Matrix.unitaryGroup (Fin p) 𝕜}
    (hL : ∀ j, Measurable fun ω ↦ L ω j) (hR : ∀ j, Measurable fun ω ↦ R ω j)
    (k : ℕ) (hk : k < p) {xt gk : Ω → Fin p → 𝕜} (hxt : Measurable xt) (hgk : Measurable gk) :
    Measurable (fun ω ↦ haarStepL m (L ω) (R ω) k hk (xt ω) (gk ω)) ∧
      Measurable (fun ω ↦ haarStepR m (L ω) (R ω) k hk (xt ω) (gk ω)) ∧
      Measurable (fun ω ↦ haarStepY m (L ω) (R ω) k hk (xt ω) (gk ω)) := by
  have hp := measurable_haarStepP m hL hR k hxt
  have hLk : Measurable fun ω ↦ haarStepL m (L ω) (R ω) k hk (xt ω) (gk ω) := by
    simp_rw [haarStepL_def]; cases m
    · exact (measurable_genHouseholderUnitary ⟨k, hk⟩).comp hgk
    · exact (measurable_genHouseholderUnitary ⟨k, hk⟩).comp hp
  have hRk : Measurable fun ω ↦ haarStepR m (L ω) (R ω) k hk (xt ω) (gk ω) := by
    simp_rw [haarStepR_def]; cases m
    · exact (measurable_genHouseholderUnitary ⟨k, hk⟩).comp hp
    · exact (measurable_genHouseholderUnitary ⟨k, hk⟩).comp hgk
  have hy : Measurable fun ω ↦ haarStepY m (L ω) (R ω) k hk (xt ω) (gk ω) := by
    simp_rw [haarStepY_def]; cases m
    · have hprod := measurable_unitaryPrefixProdRight (fun j ω ↦ Function.update (L ω) k
        (haarStepL .direct (L ω) (R ω) k hk (xt ω) (gk ω)) j) (k := k + 1)
        fun j _ ↦ measurable_update_nat' hL k hLk j
      exact measurable_unitaryGroup_mulVec_pair
        (measurable_unitaryGroup_mul (continuous_inv.measurable.comp hprod) hRk) hp
    · have hprod := measurable_unitaryPrefixProdRight (fun j ω ↦ Function.update (R ω) k
        (haarStepR .adjoint (L ω) (R ω) k hk (xt ω) (gk ω)) j) (k := k + 1)
        fun j _ ↦ measurable_update_nat' hR k hRk j
      exact measurable_unitaryGroup_mulVec_pair
        (measurable_unitaryGroup_mul (continuous_inv.measurable.comp hprod) hLk) hp
  exact ⟨hLk, hRk, hy⟩

private lemma measurable_biHaarStepAdvance {Ω 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] [SecondCountableTopology 𝕜] [MeasurableSpace Ω] {m n : ℕ}
    {S : Ω → Matrix (Fin m) (Fin n) 𝕜} (hS : Measurable S) (md : AccessMode)
    {LU RU : Ω → ℕ → Matrix.unitaryGroup (Fin m) 𝕜}
    {LV RV : Ω → ℕ → Matrix.unitaryGroup (Fin n) 𝕜}
    (hLU : ∀ j, Measurable fun ω ↦ LU ω j) (hRU : ∀ j, Measurable fun ω ↦ RU ω j)
    (hLV : ∀ j, Measurable fun ω ↦ LV ω j) (hRV : ∀ j, Measurable fun ω ↦ RV ω j)
    (k : ℕ) (hk_m : k < m) (hk_n : k < n) {xt : Ω → Fin (inDim m n md) → 𝕜}
    (hxt : Measurable xt) {gUk : Ω → Fin m → 𝕜} (hgU : Measurable gUk)
    {gVk : Ω → Fin n → 𝕜} (hgV : Measurable gVk) :
    (∀ j, Measurable fun ω ↦ (biHaarStepAdvance (S ω) md (LU ω) (RU ω) (LV ω) (RV ω)
      k hk_m hk_n (xt ω) (gUk ω) (gVk ω)).1.1 j) ∧
    (∀ j, Measurable fun ω ↦ (biHaarStepAdvance (S ω) md (LU ω) (RU ω) (LV ω) (RV ω)
      k hk_m hk_n (xt ω) (gUk ω) (gVk ω)).1.2.1 j) ∧
    (∀ j, Measurable fun ω ↦ (biHaarStepAdvance (S ω) md (LU ω) (RU ω) (LV ω) (RV ω)
      k hk_m hk_n (xt ω) (gUk ω) (gVk ω)).1.2.2.1 j) ∧
    (∀ j, Measurable fun ω ↦ (biHaarStepAdvance (S ω) md (LU ω) (RU ω) (LV ω) (RV ω)
      k hk_m hk_n (xt ω) (gUk ω) (gVk ω)).1.2.2.2 j) ∧
    Measurable fun ω ↦ (biHaarStepAdvance (S ω) md (LU ω) (RU ω) (LV ω) (RV ω)
      k hk_m hk_n (xt ω) (gUk ω) (gVk ω)).2 := by
  cases md
  · have hxt' : Measurable fun ω ↦ castVec (inDim_direct m n) (xt ω) :=
      (measurable_castVec _).comp hxt
    obtain ⟨hLVk, hRVk, hyV⟩ := measurable_haarStepLR_Y' .direct hLV hRV k hk_n hxt' hgV
    have hw : Measurable fun ω ↦
        S ω *ᵥ haarStepY .direct (LV ω) (RV ω) k hk_n
          (castVec (inDim_direct m n) (xt ω)) (gVk ω) :=
      measurable_matrix_mulVec_pair' hS hyV
    obtain ⟨hLUk, hRUk, hyU⟩ := measurable_haarStepLR_Y' .direct hLU hRU k hk_m hw hgU
    simp only [biHaarStepAdvance_direct _ rfl]
    exact ⟨measurable_update_nat' hLU k hLUk, measurable_update_nat' hRU k hRUk,
      measurable_update_nat' hLV k hLVk, measurable_update_nat' hRV k hRVk,
      (measurable_castVec _).comp hyU⟩
  · have hxt' : Measurable fun ω ↦ castVec (inDim_adjoint m n) (xt ω) :=
      (measurable_castVec _).comp hxt
    obtain ⟨hLUk, hRUk, hyU⟩ := measurable_haarStepLR_Y' .adjoint hLU hRU k hk_m hxt' hgU
    have hw : Measurable fun ω ↦
        (S ω)ᴴ *ᵥ haarStepY .adjoint (LU ω) (RU ω) k hk_m
          (castVec (inDim_adjoint m n) (xt ω)) (gUk ω) :=
      measurable_matrix_mulVec_pair' (measurable_matrix_conjTranspose' hS) hyU
    obtain ⟨hLVk, hRVk, hyV⟩ := measurable_haarStepLR_Y' .adjoint hLV hRV k hk_n hw hgV
    simp only [biHaarStepAdvance_adjoint _ rfl]
    exact ⟨measurable_update_nat' hLU k hLUk, measurable_update_nat' hRU k hRUk,
      measurable_update_nat' hLV k hLVk, measurable_update_nat' hRV k hRVk,
      (measurable_castVec _).comp hyV⟩

/-- Joint measurability of `biHaarHDState` in `(S, xInit, gU, gV)` at every stage `k ≤ T`. -/
theorem measurable_biHaarHDState {Ω 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [SecondCountableTopology 𝕜] [MeasurableSpace Ω] {m n T d : ℕ} (hm : T ≤ m) (hn : T ≤ n)
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    {S : Ω → Matrix (Fin m) (Fin n) 𝕜} (hS : Measurable S)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t)))
    (xInit : Ω → InitVec 𝕜 m n T d initMode mode finalMode) (hxInit : Measurable xInit) :
    ∀ (k : ℕ) (hk : k ≤ T) (gU : Ω → HaarStepVecs 𝕜 m k) (gV : Ω → HaarStepVecs 𝕜 n k),
      Measurable gU → Measurable gV →
      Measurable (fun ω ↦ (biHaarHDState hm hn (S ω) f (xInit ω) k hk (gU ω) (gV ω)).x) ∧
      (∀ j, Measurable fun ω ↦ (biHaarHDState hm hn (S ω) f (xInit ω) k hk (gU ω) (gV ω)).LU j) ∧
      (∀ j, Measurable fun ω ↦ (biHaarHDState hm hn (S ω) f (xInit ω) k hk (gU ω) (gV ω)).RU j) ∧
      (∀ j, Measurable fun ω ↦ (biHaarHDState hm hn (S ω) f (xInit ω) k hk (gU ω) (gV ω)).LV j) ∧
      (∀ j, Measurable fun ω ↦ (biHaarHDState hm hn (S ω) f (xInit ω) k hk (gU ω) (gV ω)).RV j)
  | 0, _, gU, gV, _, _ => by
    simp_rw [biHaarHDState_zero]
    refine ⟨measurable_pi_iff.mpr fun i ↦ ?_, fun _ ↦ measurable_const, fun _ ↦ measurable_const,
      fun _ ↦ measurable_const, fun _ ↦ measurable_const⟩
    by_cases hi : i.1 < d + 1
    · simp only [dite_eq_left hi]
      exact (measurable_castVec _).comp
        ((measurable_pi_apply (⟨i.1, hi⟩ : Fin (d + 1))).comp hxInit)
    · simp only [dite_eq_right hi]; exact measurable_const
  | k + 1, hk1, gU, gV, hgU, hgV => by
    have hgUP : Measurable fun ω (j : Fin k) ↦ gU ω j.castSucc :=
      measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j.castSucc).comp hgU
    have hgVP : Measurable fun ω (j : Fin k) ↦ gV ω j.castSucc :=
      measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j.castSucc).comp hgV
    obtain ⟨ihX, ihLU, ihRU, ihLV, ihRV⟩ := measurable_biHaarHDState hm hn hS f hf xInit hxInit
      k (Nat.le_of_succ_le hk1) _ _ hgUP hgVP
    have hxt : Measurable fun ω ↦ castVec (trajDim_step_eq m n T d initMode mode finalMode
        ⟨k, hk1⟩) ((biHaarHDState hm hn (S ω) f (xInit ω) k (Nat.le_of_succ_le hk1)
          (fun j ↦ gU ω j.castSucc) (fun j ↦ gV ω j.castSucc)).x ⟨d + k, by omega⟩) :=
      (measurable_castVec _).comp ((measurable_pi_apply _).comp ihX)
    obtain ⟨hLU', hRU', hLV', hRV', hy⟩ := measurable_biHaarStepAdvance hS (mode ⟨k, hk1⟩)
      ihLU ihRU ihLV ihRV k (lt_of_lt_of_le hk1 hm) (lt_of_lt_of_le hk1 hn) hxt
      ((measurable_pi_apply (Fin.last k)).comp hgU) ((measurable_pi_apply (Fin.last k)).comp hgV)
    have hwin : Measurable fun ω (j : Fin (d + 1)) ↦
        (biHaarHDState hm hn (S ω) f (xInit ω) k (Nat.le_of_succ_le hk1)
          (fun j ↦ gU ω j.castSucc) (fun j ↦ gV ω j.castSucc)).x ⟨d + k - j.1, by omega⟩ :=
      measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply _).comp ihX
    have hnext := (hf ⟨k, hk1⟩).comp (hy.prodMk hwin)
    simp only [biHaarHDState_succ]
    refine ⟨measurable_pi_iff.mpr fun i ↦ ?_, hLU', hRU', hLV', hRV'⟩
    by_cases hi : i = ⟨d + k + 1, by omega⟩
    · subst hi; simp only [Function.update_self]; exact hnext
    · simp only [Function.update_of_ne hi]; exact (measurable_pi_apply i).comp ihX

/-- Joint measurability of `biHaarRep`. -/
theorem measurable_biHaarRep {Ω 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [SecondCountableTopology 𝕜] [MeasurableSpace Ω] {m n T d : ℕ} (hm : T ≤ m) (hn : T ≤ n)
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (S : Matrix (Fin m) (Fin n) 𝕜) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t))) (k : ℕ) (hk : k ≤ T)
    {xInit : Ω → InitVec 𝕜 m n T d initMode mode finalMode} (hxInit : Measurable xInit)
    {gU : Ω → HaarStepVecs 𝕜 m k} (hgU : Measurable gU)
    {gV : Ω → HaarStepVecs 𝕜 n k} (hgV : Measurable gV)
    {U_sub : Ω → Matrix.unitaryGroup (Fin (m - k)) 𝕜} (hU : Measurable U_sub)
    {V_sub : Ω → Matrix.unitaryGroup (Fin (n - k)) 𝕜} (hV : Measurable V_sub) :
    Measurable fun ω ↦ biHaarRep hm hn S f k hk (xInit ω) (gU ω) (gV ω) (U_sub ω) (V_sub ω) := by
  have hst := measurable_biHaarHDState hm hn (S := fun _ ↦ S) measurable_const f hf xInit hxInit
    k hk gU gV hgU hgV
  have hUM : Measurable fun ω ↦ (haarRepMatrix m k (fun j ↦ (biHaarHDState hm hn S f (xInit ω)
      k hk (gU ω) (gV ω)).LU j) (fun j ↦ (biHaarHDState hm hn S f (xInit ω) k hk (gU ω)
      (gV ω)).RU j) (U_sub ω)).1 := by
    simp_rw [haarRepMatrix_def]
    exact measurable_subtype_coe.comp (measurable_unitaryGroup_mul (measurable_unitaryGroup_mul
      (continuous_inv.measurable.comp (measurable_unitaryPrefixProdRight _ fun j _ ↦ hst.2.1 j))
      ((measurable_blockTailUnitary m k).comp hU))
      (measurable_unitaryPrefixProdRight _ fun j _ ↦ hst.2.2.1 j))
  have hVM : Measurable fun ω ↦ (haarRepMatrix n k (fun j ↦ (biHaarHDState hm hn S f (xInit ω)
      k hk (gU ω) (gV ω)).LV j) (fun j ↦ (biHaarHDState hm hn S f (xInit ω) k hk (gU ω)
      (gV ω)).RV j) (V_sub ω)).1 := by
    simp_rw [haarRepMatrix_def]
    exact measurable_subtype_coe.comp (measurable_unitaryGroup_mul (measurable_unitaryGroup_mul
      (continuous_inv.measurable.comp (measurable_unitaryPrefixProdRight _ fun j _ ↦ hst.2.2.2.1 j))
      ((measurable_blockTailUnitary n k).comp hV))
      (measurable_unitaryPrefixProdRight _ fun j _ ↦ hst.2.2.2.2 j))
  simp_rw [biHaarRep_def]
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  refine Finset.measurable_sum Finset.univ fun l _ ↦
    (Finset.measurable_sum Finset.univ fun r _ ↦
      ((measurable_matrix_entry i r).comp hUM).mul measurable_const).mul
      ((measurable_matrix_entry l j).comp hVM)

/-- Joint measurability of `hdBiHaarTrajectory` in `(xInit, S, gU, gV)`. -/
theorem measurable_hdBiHaarTrajectory {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [SecondCountableTopology 𝕜] {m n T d : ℕ} (hm : T ≤ m) (hn : T ≤ n)
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t))) :
    Measurable fun p : (InitVec 𝕜 m n T d initMode mode finalMode ×
        Matrix (Fin m) (Fin n) 𝕜) × (HaarStepVecs 𝕜 m T × HaarStepVecs 𝕜 n T) ↦
      hdBiHaarTrajectory hm hn p.1.2 f p.1.1 p.2.1 p.2.2 := by
  simp_rw [hdBiHaarTrajectory_def]
  let Ω₀ := (InitVec 𝕜 m n T d initMode mode finalMode × Matrix (Fin m) (Fin n) 𝕜) ×
    (HaarStepVecs 𝕜 m T × HaarStepVecs 𝕜 n T)
  exact (measurable_biHaarHDState hm hn (measurable_snd.comp measurable_fst) f hf
    (fun p : Ω₀ ↦ p.1.1) (measurable_fst.comp measurable_fst) T le_rfl
    (fun p : Ω₀ ↦ p.2.1) (fun p : Ω₀ ↦ p.2.2) (measurable_fst.comp measurable_snd)
    (measurable_snd.comp measurable_snd)).1

end BiHaarMeasurability

/-! ### Inductive Haar invariance and Theorem 3 (``) -/

section BiHaarInvariance

private lemma pi_singleton_zero_eq_zero' {𝕜 : Type*} [Zero 𝕜] [MeasurableSpace 𝕜]
    {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ {0} = 0) {p : ℕ} (hp : 0 < p) :
    (Measure.pi fun _ : Fin p ↦ μ₀) ({0} : Set (Fin p → 𝕜)) = 0 := by
  rw [Measure.pi_singleton]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hp⟩ : Fin p)) hμ₀

private lemma measurePreserving_prodProdProdComm {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μα : Measure α) (μβ : Measure β) (μγ : Measure γ) (μδ : Measure δ)
    [SFinite μα] [SFinite μβ] [SFinite μγ] [SFinite μδ] :
    MeasurePreserving (fun x : (α × β) × (γ × δ) ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2)))
      ((μα.prod μβ).prod (μγ.prod μδ)) ((μα.prod μγ).prod (μβ.prod μδ)) := by
  have h1 := measurePreserving_prodAssoc μα μβ (μγ.prod μδ)
  have h2 := (MeasurePreserving.id μα).prod (measurePreserving_prodAssoc μβ μγ μδ).symm
  have h3 := (MeasurePreserving.id μα).prod
    ((Measure.measurePreserving_swap (μ := μβ) (ν := μγ)).prod (MeasurePreserving.id μδ))
  have h4 := (MeasurePreserving.id μα).prod (measurePreserving_prodAssoc μγ μβ μδ)
  have h5 := (measurePreserving_prodAssoc μα μγ (μβ.prod μδ)).symm
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

private lemma measurable_unitary_mul_const_mul {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] [SecondCountableTopology 𝕜] [MeasurableSpace α] {m n : ℕ}
    (S : Matrix (Fin m) (Fin n) 𝕜) {U : α → Matrix.unitaryGroup (Fin m) 𝕜} (hU : Measurable U)
    {V : α → Matrix.unitaryGroup (Fin n) 𝕜} (hV : Measurable V) :
    Measurable fun a ↦ (U a).1 * S * (V a).1 := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun l _ ↦
    (Finset.measurable_sum Finset.univ fun r _ ↦
      ((measurable_matrix_entry i r).comp (measurable_subtype_coe.comp hU)).mul
        measurable_const).mul
      ((measurable_matrix_entry l j).comp (measurable_subtype_coe.comp hV))

private lemma measurable_tailBlockOneUnitary' {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {p k : ℕ} (hk : k < p) :
    Measurable (tailBlockOneUnitary (𝕜 := 𝕜) hk) := by
  change Measurable fun Q ↦ tailBlockOneUnitary (𝕜 := 𝕜) hk Q
  simp_rw [tailBlockOneUnitary_def]
  exact (unitaryGroupReindex _).symm.continuous.measurable.comp
    ((measurable_cornerBlockOneUnitary _).comp (unitaryGroupReindex _).continuous.measurable)

/-- **Inductive distributional invariance** for `Q = U * S * V`: for every stage `k ≤ T`,
`(xInit, biHaarRep ... k ...)` has the same law as `(xInit, U * S * V)` under independent Haar
matrices `(U, V) ~ haarProb(U(m)) × haarProb(U(n))`. -/
theorem map_biHaarRep_eq {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [SecondCountableTopology 𝕜] {m n T d : ℕ} (hm : T ≤ m) (hn : T ≤ n)
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (S : Matrix (Fin m) (Fin n) 𝕜) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t)))
    {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀] (hμ₀_zero : μ₀ {0} = 0)
    (hμ₀_inv : ∀ p (U : Matrix.unitaryGroup (Fin p) 𝕜),
      (Measure.pi fun _ : Fin p ↦ μ₀).map U.1.mulVec = Measure.pi fun _ : Fin p ↦ μ₀)
    {ν : Measure (InitVec 𝕜 m n T d initMode mode finalMode)} [SFinite ν] :
    ∀ (k : ℕ) (hk : k ≤ T),
      (ν.prod (((haarStepMeasurePrefix μ₀ m k).prod (haarStepMeasurePrefix μ₀ n k)).prod
          ((TauCeti.haarProb (Matrix.unitaryGroup (Fin (m - k)) 𝕜)).prod
           (TauCeti.haarProb (Matrix.unitaryGroup (Fin (n - k)) 𝕜))))).map
          (fun x : InitVec 𝕜 m n T d initMode mode finalMode ×
              ((HaarStepVecs 𝕜 m k × HaarStepVecs 𝕜 n k) ×
               (Matrix.unitaryGroup (Fin (m - k)) 𝕜 ×
                Matrix.unitaryGroup (Fin (n - k)) 𝕜)) ↦
            (x.1, biHaarRep hm hn S f k hk x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)) =
        (ν.prod ((TauCeti.haarProb (Matrix.unitaryGroup (Fin m) 𝕜)).prod
          (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) 𝕜)))).map
          (fun p : InitVec 𝕜 m n T d initMode mode finalMode ×
              (Matrix.unitaryGroup (Fin m) 𝕜 × Matrix.unitaryGroup (Fin n) 𝕜) ↦
            (p.1, p.2.1.1 * S * p.2.2.1))
  | 0, hk => by
    let ηm : Measure (Matrix.unitaryGroup (Fin m) 𝕜) := TauCeti.haarProb _
    let ηn : Measure (Matrix.unitaryGroup (Fin n) 𝕜) := TauCeti.haarProb _
    have hcomp :
        (fun x : InitVec 𝕜 m n T d initMode mode finalMode ×
            ((HaarStepVecs 𝕜 m 0 × HaarStepVecs 𝕜 n 0) ×
             (Matrix.unitaryGroup (Fin m) 𝕜 × Matrix.unitaryGroup (Fin n) 𝕜)) ↦
          (x.1, biHaarRep hm hn S f 0 hk x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)) =
        (fun p : InitVec 𝕜 m n T d initMode mode finalMode ×
            (Matrix.unitaryGroup (Fin m) 𝕜 × Matrix.unitaryGroup (Fin n) 𝕜) ↦
          (p.1, p.2.1.1 * S * p.2.2.1)) ∘ Prod.map id Prod.snd := by
      funext x; exact Prod.ext rfl (biHaarRep_zero hm hn S f x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)
    have hmul_meas : Measurable fun p : InitVec 𝕜 m n T d initMode mode finalMode ×
        (Matrix.unitaryGroup (Fin m) 𝕜 × Matrix.unitaryGroup (Fin n) 𝕜) ↦
        (p.1, p.2.1.1 * S * p.2.2.1) :=
      measurable_fst.prodMk (measurable_unitary_mul_const_mul S
        (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))
    have hproj :
        (ν.prod (((haarStepMeasurePrefix μ₀ m 0).prod (haarStepMeasurePrefix μ₀ n 0)).prod
            (ηm.prod ηn))).map (Prod.map id Prod.snd) =
          ν.prod (ηm.prod ηn) := by
      rw [← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
        Measure.map_snd_prod, measure_univ, one_smul]
    change (ν.prod (((haarStepMeasurePrefix μ₀ m 0).prod (haarStepMeasurePrefix μ₀ n 0)).prod
        (ηm.prod ηn))).map (fun x ↦
          (x.1, biHaarRep hm hn S f 0 hk x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)) = _
    rw [hcomp, ← Measure.map_map hmul_meas (measurable_id.prodMap measurable_snd), hproj]
  | k + 1, hk1 => by
    let hk : k ≤ T := Nat.le_of_succ_le hk1
    let hk_m : k < m := lt_of_lt_of_le hk1 hm
    let hk_n : k < n := lt_of_lt_of_le hk1 hn
    let prefU := haarStepMeasurePrefix μ₀ m k
    let prefV := haarStepMeasurePrefix μ₀ n k
    let μU_vec : Measure (Fin m → 𝕜) := Measure.pi fun _ : Fin m ↦ μ₀
    let μV_vec : Measure (Fin n → 𝕜) := Measure.pi fun _ : Fin n ↦ μ₀
    let μU_tail : Measure (Fin (m - k) → 𝕜) := Measure.pi fun _ : Fin (m - k) ↦ μ₀
    let μV_tail : Measure (Fin (n - k) → 𝕜) := Measure.pi fun _ : Fin (n - k) ↦ μ₀
    let ηU_k : Measure (Matrix.unitaryGroup (Fin (m - k)) 𝕜) := TauCeti.haarProb _
    let ηU_k1 : Measure (Matrix.unitaryGroup (Fin (m - (k + 1))) 𝕜) := TauCeti.haarProb _
    let ηV_k : Measure (Matrix.unitaryGroup (Fin (n - k)) 𝕜) := TauCeti.haarProb _
    let ηV_k1 : Measure (Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜) := TauCeti.haarProb _
    let eU := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ (Fin m → 𝕜)) (Fin.last k)
    let eV := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ (Fin n → 𝕜)) (Fin.last k)
    have hmp_eU :
        MeasurePreserving eU (haarStepMeasurePrefix μ₀ m (k + 1)) (μU_vec.prod prefU) := by
      dsimp only [prefU]; rw [haarStepMeasurePrefix_def, haarStepMeasurePrefix_def]
      exact measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μU_vec) (Fin.last k)
    have hmp_eV :
        MeasurePreserving eV (haarStepMeasurePrefix μ₀ n (k + 1)) (μV_vec.prod prefV) := by
      dsimp only [prefV]; rw [haarStepMeasurePrefix_def, haarStepMeasurePrefix_def]
      exact measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μV_vec) (Fin.last k)
    let α₀ := InitVec 𝕜 m n T d initMode mode finalMode ×
      (HaarStepVecs 𝕜 m k × HaarStepVecs 𝕜 n k)
    let να₀ : Measure α₀ := ν.prod (prefU.prod prefV)
    have hmp1 := (MeasurePreserving.id ν).prod
      ((hmp_eU.prod hmp_eV).prod (MeasurePreserving.id (ηU_k1.prod ηV_k1)))
    have hmp2 := (MeasurePreserving.id ν).prod
      ((measurePreserving_prodProdProdComm μU_vec prefU μV_vec prefV).prod
        (MeasurePreserving.id (ηU_k1.prod ηV_k1)))
    have hmp3 := (MeasurePreserving.id ν).prod
      ((Measure.measurePreserving_swap (μ := μU_vec.prod μV_vec) (ν := prefU.prod prefV)).prod
        (MeasurePreserving.id (ηU_k1.prod ηV_k1)))
    have hmp4 := (MeasurePreserving.id ν).prod
      (measurePreserving_prodAssoc (prefU.prod prefV) (μU_vec.prod μV_vec) (ηU_k1.prod ηV_k1))
    have hmp5 := (measurePreserving_prodAssoc ν (prefU.prod prefV)
      ((μU_vec.prod μV_vec).prod (ηU_k1.prod ηV_k1))).symm
    have hmp6 := (MeasurePreserving.id να₀).prod
      (measurePreserving_prodProdProdComm μU_vec μV_vec ηU_k1 ηV_k1)
    let rearrFn : InitVec 𝕜 m n T d initMode mode finalMode ×
          ((HaarStepVecs 𝕜 m (k + 1) × HaarStepVecs 𝕜 n (k + 1)) ×
           (Matrix.unitaryGroup (Fin (m - (k + 1))) 𝕜 ×
            Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜)) →
        α₀ × (((Fin m → 𝕜) × Matrix.unitaryGroup (Fin (m - (k + 1))) 𝕜) ×
          ((Fin n → 𝕜) × Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜)) :=
      (Prod.map id fun x ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2))) ∘
        MeasurableEquiv.prodAssoc.symm ∘
        Prod.map id MeasurableEquiv.prodAssoc ∘
        Prod.map id (Prod.map Prod.swap id) ∘
        Prod.map id (Prod.map (fun x ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2))) id) ∘
        Prod.map id (Prod.map (Prod.map eU eV) id)
    have hrearr : MeasurePreserving rearrFn
        (ν.prod (((haarStepMeasurePrefix μ₀ m (k + 1)).prod
            (haarStepMeasurePrefix μ₀ n (k + 1))).prod (ηU_k1.prod ηV_k1)))
        (να₀.prod ((μU_vec.prod ηU_k1).prod (μV_vec.prod ηV_k1))) :=
      hmp6.comp (hmp5.comp (hmp4.comp (hmp3.comp (hmp2.comp hmp1))))
    have hst_meas := measurable_biHaarHDState hm hn (S := fun _ ↦ S) measurable_const f hf
      (fun a₀ : α₀ ↦ a₀.1) measurable_fst k hk (fun a₀ : α₀ ↦ a₀.2.1)
      (fun a₀ : α₀ ↦ a₀.2.2) (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd)
    have hxt_meas : Measurable fun a₀ : α₀ ↦
        castVec (trajDim_step_eq m n T d initMode mode finalMode ⟨k, hk1⟩)
          ((biHaarHDState hm hn S f a₀.1 k hk a₀.2.1 a₀.2.2).x ⟨d + k, by omega⟩) :=
      (measurable_castVec _).comp ((measurable_pi_apply _).comp hst_meas.1)
    have hμU_tail_zero : μU_tail {0} = 0 := pi_singleton_zero_eq_zero' hμ₀_zero (by omega)
    have hμV_tail_zero : μV_tail {0} = 0 := pi_singleton_zero_eq_zero' hμ₀_zero (by omega)
    have hμU_tail_inv : ∀ U : Matrix.unitaryGroup (Fin (m - k)) 𝕜,
        μU_tail.map U.1.mulVec = μU_tail := hμ₀_inv (m - k)
    have hμV_tail_inv : ∀ V : Matrix.unitaryGroup (Fin (n - k)) 𝕜,
        μV_tail.map V.1.mulVec = μV_tail := hμ₀_inv (n - k)
    let applyIH : InitVec 𝕜 m n T d initMode mode finalMode ×
          ((HaarStepVecs 𝕜 m k × HaarStepVecs 𝕜 n k) ×
           (Matrix.unitaryGroup (Fin (m - k)) 𝕜 × Matrix.unitaryGroup (Fin (n - k)) 𝕜)) →
        InitVec 𝕜 m n T d initMode mode finalMode × Matrix (Fin m) (Fin n) 𝕜 :=
      fun x ↦ (x.1, biHaarRep hm hn S f k hk x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)
    have happlyIH_meas : Measurable applyIH :=
      measurable_fst.prodMk (measurable_biHaarRep hm hn S f hf k hk measurable_fst
        (measurable_fst.comp (measurable_fst.comp measurable_snd))
        (measurable_snd.comp (measurable_fst.comp measurable_snd))
        (measurable_fst.comp (measurable_snd.comp measurable_snd))
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have heU_eq : ∀ g : HaarStepVecs 𝕜 m (k + 1),
        eU g = (g (Fin.last k), fun j : Fin k ↦ g j.castSucc) := fun g ↦
      Prod.ext rfl (funext fun j ↦ by simp [eU, MeasurableEquiv.piFinSuccAbove]; rfl)
    have heV_eq : ∀ g : HaarStepVecs 𝕜 n (k + 1),
        eV g = (g (Fin.last k), fun j : Fin k ↦ g j.castSucc) := fun g ↦
      Prod.ext rfl (funext fun j ↦ by simp [eV, MeasurableEquiv.piFinSuccAbove]; rfl)
    have hrearr_apply : ∀ xInit gU gV U_sub' V_sub',
        rearrFn (xInit, ((gU, gV), (U_sub', V_sub'))) =
          ((xInit, (fun j : Fin k ↦ gU j.castSucc, fun j : Fin k ↦ gV j.castSucc)),
            ((gU (Fin.last k), U_sub'), (gV (Fin.last k), V_sub'))) := fun _ gU gV _ _ ↦ by
      simp only [rearrFn, Function.comp_apply, Prod.map_apply, id_eq, Prod.swap_prod_mk,
        heU_eq, heV_eq]
      rfl
    have hIH := map_biHaarRep_eq hm hn S f hf hμ₀_zero hμ₀_inv (ν := ν) k hk
    by_cases hmd : mode ⟨k, hk1⟩ = .direct
    · let α₁ := α₀ × ((Fin n → 𝕜) × Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜)
      let να₁ : Measure α₁ := να₀.prod (μV_vec.prod ηV_k1)
      let pU : α₁ → Fin m → 𝕜 := fun a₁ ↦
        let st := biHaarHDState hm hn S f a₁.1.1 k hk a₁.1.2.1 a₁.1.2.2
        let xt := castVec (trajDim_step_eq m n T d initMode mode finalMode ⟨k, hk1⟩)
          (st.x ⟨d + k, by omega⟩)
        let yV := haarStepY .direct st.LV st.RV k hk_n
          (castVec (by rw [hmd, inDim_direct]) xt) a₁.2.1
        haarStepP .direct st.LU st.RU k (S *ᵥ yV)
      have hpU_meas : Measurable pU := by
        have hst1 := measurable_biHaarHDState hm hn (S := fun _ ↦ S) measurable_const f hf
          (fun a₁ : α₁ ↦ a₁.1.1) (measurable_fst.comp measurable_fst) k hk
          (fun a₁ : α₁ ↦ a₁.1.2.1) (fun a₁ : α₁ ↦ a₁.1.2.2)
          (measurable_fst.comp (measurable_snd.comp measurable_fst))
          (measurable_snd.comp (measurable_snd.comp measurable_fst))
        have hyV := (measurable_haarStepLR_Y' .direct hst1.2.2.2.1 hst1.2.2.2.2 k hk_n
          ((measurable_castVec (by rw [hmd, inDim_direct])).comp (hxt_meas.comp measurable_fst))
          (measurable_fst.comp measurable_snd)).2.2
        exact measurable_haarStepP .direct hst1.2.1 hst1.2.2.1 k
          (measurable_matrix_mulVec_pair' measurable_const hyV)
      let α₂ := α₀ × Matrix.unitaryGroup (Fin (m - k)) 𝕜
      let να₂ : Measure α₂ := να₀.prod ηU_k
      let pV : α₂ → Fin n → 𝕜 := fun a₂ ↦
        let st := biHaarHDState hm hn S f a₂.1.1 k hk a₂.1.2.1 a₂.1.2.2
        let xt := castVec (trajDim_step_eq m n T d initMode mode finalMode ⟨k, hk1⟩)
          (st.x ⟨d + k, by omega⟩)
        haarStepP .direct st.LV st.RV k (castVec (by rw [hmd, inDim_direct]) xt)
      have hpV_meas : Measurable pV := by
        have hst2 := measurable_biHaarHDState hm hn (S := fun _ ↦ S) measurable_const f hf
          (fun a₂ : α₂ ↦ a₂.1.1) (measurable_fst.comp measurable_fst) k hk
          (fun a₂ : α₂ ↦ a₂.1.2.1) (fun a₂ : α₂ ↦ a₂.1.2.2)
          (measurable_fst.comp (measurable_snd.comp measurable_fst))
          (measurable_snd.comp (measurable_snd.comp measurable_fst))
        exact measurable_haarStepP .direct hst2.2.2.2.1 hst2.2.2.2.2 k
          ((measurable_castVec (by rw [hmd, inDim_direct])).comp (hxt_meas.comp measurable_fst))
      let m1Fn : α₀ × (((Fin m → 𝕜) × Matrix.unitaryGroup (Fin (m - (k + 1))) 𝕜) ×
            ((Fin n → 𝕜) × Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜)) →
          α₁ × ((Fin m → 𝕜) × Matrix.unitaryGroup (Fin (m - (k + 1))) 𝕜) :=
        fun x ↦ ((x.1, x.2.2), x.2.1)
      have hm1 : MeasurePreserving m1Fn
          (να₀.prod ((μU_vec.prod ηU_k1).prod (μV_vec.prod ηV_k1)))
          (να₁.prod (μU_vec.prod ηU_k1)) :=
        (measurePreserving_prodAssoc να₀ (μV_vec.prod ηV_k1) (μU_vec.prod ηU_k1)).symm.comp
          ((MeasurePreserving.id να₀).prod
            (Measure.measurePreserving_swap (μ := μU_vec.prod ηU_k1) (ν := μV_vec.prod ηV_k1)))
      let projU : α₁ × ((Fin m → 𝕜) × Matrix.unitaryGroup (Fin (m - (k + 1))) 𝕜) →
          α₁ × ((Fin (m - k) → 𝕜) × Matrix.unitaryGroup (Fin (m - (k + 1))) 𝕜) :=
        Prod.map id (Prod.map (vecTail k) id)
      have hprojU_meas : Measurable projU :=
        measurable_id.prodMap ((measurable_vecTail k).prodMap measurable_id)
      have hprojU_map :
          (να₁.prod (μU_vec.prod ηU_k1)).map projU = να₁.prod (μU_tail.prod ηU_k1) := by
        rw [← Measure.map_prod_map _ _ measurable_id ((measurable_vecTail k).prodMap measurable_id),
          Measure.map_id, ← Measure.map_prod_map _ _ (measurable_vecTail k) measurable_id,
          Measure.map_id, map_vecTail_pi μ₀ m k]
      let stepU : α₁ × ((Fin (m - k) → 𝕜) × Matrix.unitaryGroup (Fin (m - (k + 1))) 𝕜) →
          α₁ × Matrix.unitaryGroup (Fin (m - k)) 𝕜 :=
        fun x ↦ (x.1, (tailHouseholderUnitary hk_m x.2.1)⁻¹ *
          tailBlockOneUnitary hk_m x.2.2 * tailHouseholderUnitary hk_m (vecTail k (pU x.1)))
      have hstepU_meas : Measurable stepU :=
        measurable_fst.prodMk (measurable_unitaryGroup_mul (measurable_unitaryGroup_mul
          (continuous_inv.measurable.comp
            ((measurable_tailHouseholderUnitary hk_m).comp (measurable_fst.comp measurable_snd)))
          ((measurable_tailBlockOneUnitary' hk_m).comp (measurable_snd.comp measurable_snd)))
          ((measurable_tailHouseholderUnitary hk_m).comp
            ((measurable_vecTail k).comp (hpU_meas.comp measurable_fst))))
      have hstepU_map : (να₁.prod (μU_tail.prod ηU_k1)).map stepU = να₁.prod ηU_k :=
        map_prod_snd_tail_householder_haar (ν := να₁) hk_m hpU_meas hμU_tail_zero hμU_tail_inv
      let m2Fn : α₁ × Matrix.unitaryGroup (Fin (m - k)) 𝕜 →
          α₂ × ((Fin n → 𝕜) × Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜) :=
        fun y ↦ ((y.1.1, y.2), y.1.2)
      have hm2 : MeasurePreserving m2Fn (να₁.prod ηU_k) (να₂.prod (μV_vec.prod ηV_k1)) :=
        (measurePreserving_prodAssoc να₀ ηU_k (μV_vec.prod ηV_k1)).symm.comp
          (((MeasurePreserving.id να₀).prod
            (Measure.measurePreserving_swap (μ := μV_vec.prod ηV_k1) (ν := ηU_k))).comp
            (measurePreserving_prodAssoc να₀ (μV_vec.prod ηV_k1) ηU_k))
      let projV : α₂ × ((Fin n → 𝕜) × Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜) →
          α₂ × ((Fin (n - k) → 𝕜) × Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜) :=
        Prod.map id (Prod.map (vecTail k) id)
      have hprojV_meas : Measurable projV :=
        measurable_id.prodMap ((measurable_vecTail k).prodMap measurable_id)
      have hprojV_map :
          (να₂.prod (μV_vec.prod ηV_k1)).map projV = να₂.prod (μV_tail.prod ηV_k1) := by
        rw [← Measure.map_prod_map _ _ measurable_id ((measurable_vecTail k).prodMap measurable_id),
          Measure.map_id, ← Measure.map_prod_map _ _ (measurable_vecTail k) measurable_id,
          Measure.map_id, map_vecTail_pi μ₀ n k]
      let stepV : α₂ × ((Fin (n - k) → 𝕜) × Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜) →
          α₂ × Matrix.unitaryGroup (Fin (n - k)) 𝕜 :=
        fun x ↦ (x.1, (tailHouseholderUnitary hk_n x.2.1)⁻¹ *
          tailBlockOneUnitary hk_n x.2.2 * tailHouseholderUnitary hk_n (vecTail k (pV x.1)))
      have hstepV_meas : Measurable stepV :=
        measurable_fst.prodMk (measurable_unitaryGroup_mul (measurable_unitaryGroup_mul
          (continuous_inv.measurable.comp
            ((measurable_tailHouseholderUnitary hk_n).comp (measurable_fst.comp measurable_snd)))
          ((measurable_tailBlockOneUnitary' hk_n).comp (measurable_snd.comp measurable_snd)))
          ((measurable_tailHouseholderUnitary hk_n).comp
            ((measurable_vecTail k).comp (hpV_meas.comp measurable_fst))))
      have hstepV_map : (να₂.prod (μV_tail.prod ηV_k1)).map stepV = να₂.prod ηV_k :=
        map_prod_snd_tail_householder_haar (ν := να₂) hk_n hpV_meas hμV_tail_zero hμV_tail_inv
      let m3Fn : α₂ × Matrix.unitaryGroup (Fin (n - k)) 𝕜 →
          InitVec 𝕜 m n T d initMode mode finalMode ×
            ((HaarStepVecs 𝕜 m k × HaarStepVecs 𝕜 n k) ×
             (Matrix.unitaryGroup (Fin (m - k)) 𝕜 × Matrix.unitaryGroup (Fin (n - k)) 𝕜)) :=
        fun z ↦ (z.1.1.1, (z.1.1.2, (z.1.2, z.2)))
      have hm3 : MeasurePreserving m3Fn (να₂.prod ηV_k)
          (ν.prod ((prefU.prod prefV).prod (ηU_k.prod ηV_k))) :=
        (measurePreserving_prodAssoc ν (prefU.prod prefV) (ηU_k.prod ηV_k)).comp
          (measurePreserving_prodAssoc να₀ ηU_k ηV_k)
      let tot := applyIH ∘ m3Fn ∘ stepV ∘ projV ∘ m2Fn ∘ stepU ∘ projU ∘ m1Fn ∘ rearrFn
      have htot_eq :
          (fun x : InitVec 𝕜 m n T d initMode mode finalMode ×
              ((HaarStepVecs 𝕜 m (k + 1) × HaarStepVecs 𝕜 n (k + 1)) ×
               (Matrix.unitaryGroup (Fin (m - (k + 1))) 𝕜 ×
                Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜)) ↦
            (x.1, biHaarRep hm hn S f (k + 1) hk1 x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)) =
          tot := by
        funext ⟨xInit, ⟨⟨gU, gV⟩, ⟨U_sub', V_sub'⟩⟩⟩
        refine Prod.ext rfl ?_
        rw [biHaarRep_step]
        dsimp only [tot, Function.comp_apply]
        rw [hrearr_apply]
        dsimp only [m1Fn, projU, stepU, m2Fn, projV, stepV, m3Fn, applyIH, pU, pV,
          Prod.map_apply, id_eq]
        simp only [dite_eq_left hmd, haarStepSub_def]
      have hT1 := hm1.measurable.comp hrearr.measurable
      have hT2 := hstepU_meas.comp (hprojU_meas.comp hT1)
      have hT3 := hstepV_meas.comp (hprojV_meas.comp (hm2.measurable.comp hT2))
      rw [htot_eq]
      dsimp only [tot]
      rw [← Measure.map_map happlyIH_meas (hm3.measurable.comp hT3),
        ← Measure.map_map hm3.measurable hT3,
        ← Measure.map_map hstepV_meas (hprojV_meas.comp (hm2.measurable.comp hT2)),
        ← Measure.map_map hprojV_meas (hm2.measurable.comp hT2),
        ← Measure.map_map hm2.measurable hT2,
        ← Measure.map_map hstepU_meas (hprojU_meas.comp hT1),
        ← Measure.map_map hprojU_meas hT1,
        ← Measure.map_map hm1.measurable hrearr.measurable,
        hrearr.map_eq, hm1.map_eq, hprojU_map, hstepU_map, hm2.map_eq, hprojV_map, hstepV_map,
        hm3.map_eq]
      exact hIH
    · have hmd' : mode ⟨k, hk1⟩ = .adjoint := by cases h : mode ⟨k, hk1⟩ <;> simp_all
      let α₁' := α₀ × ((Fin m → 𝕜) × Matrix.unitaryGroup (Fin (m - (k + 1))) 𝕜)
      let να₁' : Measure α₁' := να₀.prod (μU_vec.prod ηU_k1)
      let pV' : α₁' → Fin n → 𝕜 := fun a₁ ↦
        let st := biHaarHDState hm hn S f a₁.1.1 k hk a₁.1.2.1 a₁.1.2.2
        let xt := castVec (trajDim_step_eq m n T d initMode mode finalMode ⟨k, hk1⟩)
          (st.x ⟨d + k, by omega⟩)
        let yU := haarStepY .adjoint st.LU st.RU k hk_m
          (castVec (by rw [hmd', inDim_adjoint]) xt) a₁.2.1
        haarStepP .adjoint st.LV st.RV k (Sᴴ *ᵥ yU)
      have hpV'_meas : Measurable pV' := by
        have hst1 := measurable_biHaarHDState hm hn (S := fun _ ↦ S) measurable_const f hf
          (fun a₁ : α₁' ↦ a₁.1.1) (measurable_fst.comp measurable_fst) k hk
          (fun a₁ : α₁' ↦ a₁.1.2.1) (fun a₁ : α₁' ↦ a₁.1.2.2)
          (measurable_fst.comp (measurable_snd.comp measurable_fst))
          (measurable_snd.comp (measurable_snd.comp measurable_fst))
        have hyU := (measurable_haarStepLR_Y' .adjoint hst1.2.1 hst1.2.2.1 k hk_m
          ((measurable_castVec (by rw [hmd', inDim_adjoint])).comp (hxt_meas.comp measurable_fst))
          (measurable_fst.comp measurable_snd)).2.2
        exact measurable_haarStepP .adjoint hst1.2.2.2.1 hst1.2.2.2.2 k
          (measurable_matrix_mulVec_pair' measurable_const hyU)
      let α₂' := α₀ × Matrix.unitaryGroup (Fin (n - k)) 𝕜
      let να₂' : Measure α₂' := να₀.prod ηV_k
      let pU' : α₂' → Fin m → 𝕜 := fun a₂ ↦
        let st := biHaarHDState hm hn S f a₂.1.1 k hk a₂.1.2.1 a₂.1.2.2
        let xt := castVec (trajDim_step_eq m n T d initMode mode finalMode ⟨k, hk1⟩)
          (st.x ⟨d + k, by omega⟩)
        haarStepP .adjoint st.LU st.RU k (castVec (by rw [hmd', inDim_adjoint]) xt)
      have hpU'_meas : Measurable pU' := by
        have hst2 := measurable_biHaarHDState hm hn (S := fun _ ↦ S) measurable_const f hf
          (fun a₂ : α₂' ↦ a₂.1.1) (measurable_fst.comp measurable_fst) k hk
          (fun a₂ : α₂' ↦ a₂.1.2.1) (fun a₂ : α₂' ↦ a₂.1.2.2)
          (measurable_fst.comp (measurable_snd.comp measurable_fst))
          (measurable_snd.comp (measurable_snd.comp measurable_fst))
        exact measurable_haarStepP .adjoint hst2.2.1 hst2.2.2.1 k
          ((measurable_castVec (by rw [hmd', inDim_adjoint])).comp (hxt_meas.comp measurable_fst))
      let m1Fn : α₀ × (((Fin m → 𝕜) × Matrix.unitaryGroup (Fin (m - (k + 1))) 𝕜) ×
            ((Fin n → 𝕜) × Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜)) →
          α₁' × ((Fin n → 𝕜) × Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜) :=
        fun x ↦ ((x.1, x.2.1), x.2.2)
      have hm1 : MeasurePreserving m1Fn
          (να₀.prod ((μU_vec.prod ηU_k1).prod (μV_vec.prod ηV_k1)))
          (να₁'.prod (μV_vec.prod ηV_k1)) :=
        (measurePreserving_prodAssoc να₀ (μU_vec.prod ηU_k1) (μV_vec.prod ηV_k1)).symm
      let projV : α₁' × ((Fin n → 𝕜) × Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜) →
          α₁' × ((Fin (n - k) → 𝕜) × Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜) :=
        Prod.map id (Prod.map (vecTail k) id)
      have hprojV_meas : Measurable projV :=
        measurable_id.prodMap ((measurable_vecTail k).prodMap measurable_id)
      have hprojV_map :
          (να₁'.prod (μV_vec.prod ηV_k1)).map projV = να₁'.prod (μV_tail.prod ηV_k1) := by
        rw [← Measure.map_prod_map _ _ measurable_id ((measurable_vecTail k).prodMap measurable_id),
          Measure.map_id, ← Measure.map_prod_map _ _ (measurable_vecTail k) measurable_id,
          Measure.map_id, map_vecTail_pi μ₀ n k]
      let stepV : α₁' × ((Fin (n - k) → 𝕜) × Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜) →
          α₁' × Matrix.unitaryGroup (Fin (n - k)) 𝕜 :=
        fun x ↦ (x.1, (tailHouseholderUnitary hk_n (vecTail k (pV' x.1)))⁻¹ *
          tailBlockOneUnitary hk_n x.2.2 * tailHouseholderUnitary hk_n x.2.1)
      have hstepV_meas : Measurable stepV :=
        measurable_fst.prodMk (measurable_unitaryGroup_mul (measurable_unitaryGroup_mul
          (continuous_inv.measurable.comp ((measurable_tailHouseholderUnitary hk_n).comp
            ((measurable_vecTail k).comp (hpV'_meas.comp measurable_fst))))
          ((measurable_tailBlockOneUnitary' hk_n).comp (measurable_snd.comp measurable_snd)))
          ((measurable_tailHouseholderUnitary hk_n).comp (measurable_fst.comp measurable_snd)))
      have hstepV_map : (να₁'.prod (μV_tail.prod ηV_k1)).map stepV = να₁'.prod ηV_k :=
        map_prod_snd_tail_householder_haar_right (ν := να₁') hk_n hpV'_meas
          hμV_tail_zero hμV_tail_inv
      let m2Fn : α₁' × Matrix.unitaryGroup (Fin (n - k)) 𝕜 →
          α₂' × ((Fin m → 𝕜) × Matrix.unitaryGroup (Fin (m - (k + 1))) 𝕜) :=
        fun y ↦ ((y.1.1, y.2), y.1.2)
      have hm2 : MeasurePreserving m2Fn (να₁'.prod ηV_k) (να₂'.prod (μU_vec.prod ηU_k1)) :=
        (measurePreserving_prodAssoc να₀ ηV_k (μU_vec.prod ηU_k1)).symm.comp
          (((MeasurePreserving.id να₀).prod
            (Measure.measurePreserving_swap (μ := μU_vec.prod ηU_k1) (ν := ηV_k))).comp
            (measurePreserving_prodAssoc να₀ (μU_vec.prod ηU_k1) ηV_k))
      let projU : α₂' × ((Fin m → 𝕜) × Matrix.unitaryGroup (Fin (m - (k + 1))) 𝕜) →
          α₂' × ((Fin (m - k) → 𝕜) × Matrix.unitaryGroup (Fin (m - (k + 1))) 𝕜) :=
        Prod.map id (Prod.map (vecTail k) id)
      have hprojU_meas : Measurable projU :=
        measurable_id.prodMap ((measurable_vecTail k).prodMap measurable_id)
      have hprojU_map :
          (να₂'.prod (μU_vec.prod ηU_k1)).map projU = να₂'.prod (μU_tail.prod ηU_k1) := by
        rw [← Measure.map_prod_map _ _ measurable_id ((measurable_vecTail k).prodMap measurable_id),
          Measure.map_id, ← Measure.map_prod_map _ _ (measurable_vecTail k) measurable_id,
          Measure.map_id, map_vecTail_pi μ₀ m k]
      let stepU : α₂' × ((Fin (m - k) → 𝕜) × Matrix.unitaryGroup (Fin (m - (k + 1))) 𝕜) →
          α₂' × Matrix.unitaryGroup (Fin (m - k)) 𝕜 :=
        fun x ↦ (x.1, (tailHouseholderUnitary hk_m (vecTail k (pU' x.1)))⁻¹ *
          tailBlockOneUnitary hk_m x.2.2 * tailHouseholderUnitary hk_m x.2.1)
      have hstepU_meas : Measurable stepU :=
        measurable_fst.prodMk (measurable_unitaryGroup_mul (measurable_unitaryGroup_mul
          (continuous_inv.measurable.comp ((measurable_tailHouseholderUnitary hk_m).comp
            ((measurable_vecTail k).comp (hpU'_meas.comp measurable_fst))))
          ((measurable_tailBlockOneUnitary' hk_m).comp (measurable_snd.comp measurable_snd)))
          ((measurable_tailHouseholderUnitary hk_m).comp (measurable_fst.comp measurable_snd)))
      have hstepU_map : (να₂'.prod (μU_tail.prod ηU_k1)).map stepU = να₂'.prod ηU_k :=
        map_prod_snd_tail_householder_haar_right (ν := να₂') hk_m hpU'_meas
          hμU_tail_zero hμU_tail_inv
      let m3Fn : α₂' × Matrix.unitaryGroup (Fin (m - k)) 𝕜 →
          InitVec 𝕜 m n T d initMode mode finalMode ×
            ((HaarStepVecs 𝕜 m k × HaarStepVecs 𝕜 n k) ×
             (Matrix.unitaryGroup (Fin (m - k)) 𝕜 × Matrix.unitaryGroup (Fin (n - k)) 𝕜)) :=
        fun z ↦ (z.1.1.1, (z.1.1.2, (z.2, z.1.2)))
      have hm3 : MeasurePreserving m3Fn (να₂'.prod ηU_k)
          (ν.prod ((prefU.prod prefV).prod (ηU_k.prod ηV_k))) :=
        (measurePreserving_prodAssoc ν (prefU.prod prefV) (ηU_k.prod ηV_k)).comp
          (((MeasurePreserving.id να₀).prod
            (Measure.measurePreserving_swap (μ := ηV_k) (ν := ηU_k))).comp
            (measurePreserving_prodAssoc να₀ ηV_k ηU_k))
      let tot := applyIH ∘ m3Fn ∘ stepU ∘ projU ∘ m2Fn ∘ stepV ∘ projV ∘ m1Fn ∘ rearrFn
      have htot_eq :
          (fun x : InitVec 𝕜 m n T d initMode mode finalMode ×
              ((HaarStepVecs 𝕜 m (k + 1) × HaarStepVecs 𝕜 n (k + 1)) ×
               (Matrix.unitaryGroup (Fin (m - (k + 1))) 𝕜 ×
                Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜)) ↦
            (x.1, biHaarRep hm hn S f (k + 1) hk1 x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)) =
          tot := by
        funext ⟨xInit, ⟨⟨gU, gV⟩, ⟨U_sub', V_sub'⟩⟩⟩
        refine Prod.ext rfl ?_
        rw [biHaarRep_step]
        dsimp only [tot, Function.comp_apply]
        rw [hrearr_apply]
        dsimp only [m1Fn, projV, stepV, m2Fn, projU, stepU, m3Fn, applyIH, pU', pV',
          Prod.map_apply, id_eq]
        simp only [dite_eq_right hmd, haarStepSub_def]
      have hT1 := hm1.measurable.comp hrearr.measurable
      have hT2 := hstepV_meas.comp (hprojV_meas.comp hT1)
      have hT3 := hstepU_meas.comp (hprojU_meas.comp (hm2.measurable.comp hT2))
      rw [htot_eq]
      dsimp only [tot]
      rw [← Measure.map_map happlyIH_meas (hm3.measurable.comp hT3),
        ← Measure.map_map hm3.measurable hT3,
        ← Measure.map_map hstepU_meas (hprojU_meas.comp (hm2.measurable.comp hT2)),
        ← Measure.map_map hprojU_meas (hm2.measurable.comp hT2),
        ← Measure.map_map hm2.measurable hT2,
        ← Measure.map_map hstepV_meas (hprojV_meas.comp hT1),
        ← Measure.map_map hprojV_meas hT1,
        ← Measure.map_map hm1.measurable hrearr.measurable,
        hrearr.map_eq, hm1.map_eq, hprojV_map, hstepV_map, hm2.map_eq, hprojU_map, hstepU_map,
        hm3.map_eq]
      exact hIH

/-- Unified Theorem 3 (``): coupled two-matrix Householder Dice matches direct
simulation on `Q = U * S * V` for arbitrary `S : Matrix (Fin m) (Fin n) 𝕜` when `T ≤ min m n`. -/
theorem thm_biHaar {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [SecondCountableTopology 𝕜] {m n T d : ℕ} (hm : T ≤ m) (hn : T ≤ n)
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (S : Matrix (Fin m) (Fin n) 𝕜) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t)))
    (ν : Measure (InitVec 𝕜 m n T d initMode mode finalMode)) [IsProbabilityMeasure ν]
    {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀] (hμ₀_zero : μ₀ {0} = 0)
    (hμ₀_inv : ∀ p (U : Matrix.unitaryGroup (Fin p) 𝕜),
      (Measure.pi fun _ : Fin p ↦ μ₀).map U.1.mulVec = Measure.pi fun _ : Fin p ↦ μ₀) :
    (ν.prod ((haarStepMeasure μ₀ m T).prod (haarStepMeasure μ₀ n T))).map
        (fun p ↦ hdBiHaarTrajectory hm hn S f p.1 p.2.1 p.2.2) =
      (ν.prod ((TauCeti.haarProb (Matrix.unitaryGroup (Fin m) 𝕜)).prod
        (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) 𝕜)))).map
        (fun p ↦ directTrajectory (p.2.1.1 * S * p.2.2.1) f p.1) := by
  let ηmT : Measure (Matrix.unitaryGroup (Fin (m - T)) 𝕜) := TauCeti.haarProb _
  let ηnT : Measure (Matrix.unitaryGroup (Fin (n - T)) 𝕜) := TauCeti.haarProb _
  let dir : InitVec 𝕜 m n T d initMode mode finalMode × Matrix (Fin m) (Fin n) 𝕜 →
      TrajVec 𝕜 m n T d initMode mode finalMode :=
    fun p ↦ directTrajectory p.2 f p.1
  have hdir_meas : Measurable dir :=
    (measurable_directTrajectory f hf).comp (measurable_snd.prodMk measurable_fst)
  let repMap : InitVec 𝕜 m n T d initMode mode finalMode ×
        ((HaarStepVecs 𝕜 m T × HaarStepVecs 𝕜 n T) ×
         (Matrix.unitaryGroup (Fin (m - T)) 𝕜 × Matrix.unitaryGroup (Fin (n - T)) 𝕜)) →
      InitVec 𝕜 m n T d initMode mode finalMode × Matrix (Fin m) (Fin n) 𝕜 :=
    fun x ↦ (x.1, biHaarRep hm hn S f T le_rfl x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)
  have hrep_meas : Measurable repMap :=
    measurable_fst.prodMk (measurable_biHaarRep hm hn S f hf T le_rfl measurable_fst
      (measurable_fst.comp (measurable_fst.comp measurable_snd))
      (measurable_snd.comp (measurable_fst.comp measurable_snd))
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  let mulMap : InitVec 𝕜 m n T d initMode mode finalMode ×
        (Matrix.unitaryGroup (Fin m) 𝕜 × Matrix.unitaryGroup (Fin n) 𝕜) →
      InitVec 𝕜 m n T d initMode mode finalMode × Matrix (Fin m) (Fin n) 𝕜 :=
    fun p ↦ (p.1, p.2.1.1 * S * p.2.2.1)
  have hmul_meas : Measurable mulMap :=
    measurable_fst.prodMk (measurable_unitary_mul_const_mul S
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))
  have hrep := map_biHaarRep_eq hm hn S f hf hμ₀_zero hμ₀_inv (ν := ν) T le_rfl
  have hR : (ν.prod ((TauCeti.haarProb (Matrix.unitaryGroup (Fin m) 𝕜)).prod
        (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) 𝕜)))).map
        (fun p ↦ directTrajectory (p.2.1.1 * S * p.2.2.1) f p.1) =
      (ν.prod (((haarStepMeasurePrefix μ₀ m T).prod (haarStepMeasurePrefix μ₀ n T)).prod
        (ηmT.prod ηnT))).map (dir ∘ repMap) := by
    change (ν.prod _).map (dir ∘ mulMap) = _
    rw [← Measure.map_map hdir_meas hmul_meas, ← hrep, Measure.map_map hdir_meas hrep_meas]
  have hhd_meas : Measurable fun p : InitVec 𝕜 m n T d initMode mode finalMode ×
      (HaarStepVecs 𝕜 m T × HaarStepVecs 𝕜 n T) ↦
      hdBiHaarTrajectory hm hn S f p.1 p.2.1 p.2.2 :=
    (measurable_hdBiHaarTrajectory hm hn f hf).comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hcomp : dir ∘ repMap =
      (fun p : InitVec 𝕜 m n T d initMode mode finalMode ×
          (HaarStepVecs 𝕜 m T × HaarStepVecs 𝕜 n T) ↦
        hdBiHaarTrajectory hm hn S f p.1 p.2.1 p.2.2) ∘ Prod.map id Prod.fst := by
    funext x; exact directTrajectory_biHaarRep_eq hm hn S f x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2
  have hproj :
      (ν.prod (((haarStepMeasurePrefix μ₀ m T).prod (haarStepMeasurePrefix μ₀ n T)).prod
          (ηmT.prod ηnT))).map (Prod.map id Prod.fst) =
        ν.prod ((haarStepMeasure μ₀ m T).prod (haarStepMeasure μ₀ n T)) := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
      Measure.map_fst_prod, measure_univ, one_smul, haarStepMeasurePrefix_eq_haarStepMeasure,
      haarStepMeasurePrefix_eq_haarStepMeasure]
  rw [hR, hcomp, ← Measure.map_map hhd_meas (measurable_id.prodMap measurable_fst), hproj]

end BiHaarInvariance

end Papers.arxiv_2101_07464
