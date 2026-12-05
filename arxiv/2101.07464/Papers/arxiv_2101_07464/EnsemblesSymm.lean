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

public import Papers.arxiv_2101_07464.EnsemblesSymmStep

import Mathlib.Tactic.Ring

/-!
# Two-Step Symmetric/Hermitian Gaussian Householder Dice Equivalence

Measurability, inductive distributional invariance (`map_symmGaussRep_eq`), pathwise coupling
(`directTrajectory_symmGaussRep_eq`), and general two-step trajectory equivalence theorems
(`thm_symmGauss_sq`, `thm_symmGauss`) for `c • (Q + Qᴴ)` (`2 * T ≤ n`) from Section 3.4
(``) of `arXiv:2101.07464` (Yue M. Lu, "Householder Dice"), proved under
standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2101_07464

open Complex Filter Function Matrix MeasureTheory ProbabilityTheory Set TauCeti
open scoped ComplexConjugate ENNReal Matrix NNReal

/-! ### Measurability, step identity, and inductive distributional invariance -/

section SymmDistributional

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

private lemma measurable_dotProduct_pair {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SecondCountableTopology 𝕜] {p : ℕ}
    {u v : α → Fin p → 𝕜} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a ↦ u a ⬝ᵥ v a := by
  simp only [dotProduct]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).comp hu).mul ((measurable_pi_apply i).comp hv)

private lemma measurable_star_vec {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {p : ℕ} {v : α → Fin p → 𝕜} (hv : Measurable v) :
    Measurable fun a ↦ star (v a) :=
  measurable_pi_iff.mpr fun i ↦ continuous_star.measurable.comp ((measurable_pi_apply i).comp hv)

private lemma measurable_update_nat_fn {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → ℕ → β} (hf : ∀ j, Measurable fun a ↦ f a j) (k : ℕ) {v : α → β}
    (hv : Measurable v) : ∀ j, Measurable fun a ↦ Function.update (f a) k (v a) j := fun j ↦ by
  by_cases hj : j = k
  · subst hj; simpa only [Function.update_self] using hv
  · simpa only [Function.update_of_ne hj] using hf j

private lemma measurable_symmGaussHDState {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] [SecondCountableTopology 𝕜] {n T d : ℕ} (hT : 2 * T ≤ n) (c : ℝ)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t))) :
    ∀ (k : ℕ) (hk : k ≤ T),
      (Measurable fun p : (Fin (d + 1) → Fin n → 𝕜) ×
          GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * k) (by omega) ↦
          (symmGaussHDState hT c f p.1 k hk p.2).x) ∧
      (∀ j, Measurable fun p : (Fin (d + 1) → Fin n → 𝕜) ×
          GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * k) (by omega) ↦
          (symmGaussHDState hT c f p.1 k hk p.2).rluv.R j) ∧
      (∀ j, Measurable fun p : (Fin (d + 1) → Fin n → 𝕜) ×
          GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * k) (by omega) ↦
          (symmGaussHDState hT c f p.1 k hk p.2).rluv.L j) ∧
      (∀ j, Measurable fun p : (Fin (d + 1) → Fin n → 𝕜) ×
          GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * k) (by omega) ↦
          (symmGaussHDState hT c f p.1 k hk p.2).rluv.u j) ∧
      (∀ j, Measurable fun p : (Fin (d + 1) → Fin n → 𝕜) ×
          GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * k) (by omega) ↦
          (symmGaussHDState hT c f p.1 k hk p.2).rluv.v j) := by
  intro k hk
  induction k with
  | zero =>
    simp_rw [symmGaussHDState_zero]
    refine ⟨measurable_pi_iff.mpr fun i ↦ ?_, fun _ ↦ measurable_const, fun _ ↦ measurable_const,
      fun _ ↦ measurable_const, fun _ ↦ measurable_const⟩
    by_cases hi : i.1 < d + 1
    · simp_rw [dite_eq_left hi]
      exact (measurable_pi_apply (⟨i.1, hi⟩ : Fin (d + 1))).comp measurable_fst
    · simp_rw [dite_eq_right hi]; exact measurable_const
  | succ k ih =>
    have hk_le : k ≤ T := Nat.le_of_succ_le hk
    have hk_n : k < n := by omega
    obtain ⟨ihX, ihR, ihL, ihu, ihv⟩ := ih hk_le
    let P := (Fin (d + 1) → Fin n → 𝕜) ×
      GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * (k + 1)) (by omega)
    let restr : P → (Fin (d + 1) → Fin n → 𝕜) ×
        GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * k) (by omega) :=
      fun p ↦ (p.1, fun j ↦ p.2 ⟨j.1, by omega⟩)
    have hrestr : Measurable restr := measurable_fst.prodMk (measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply (⟨j.1, by omega⟩ : Fin (2 * (k + 1)))).comp measurable_snd)
    have hX := ihX.comp hrestr
    let stFn : P → SymmGaussHDState 𝕜 n T d :=
      fun p ↦ symmGaussHDState hT c f (restr p).1 k hk_le (restr p).2
    let xtFn : P → Fin n → 𝕜 := fun p ↦ (stFn p).x ⟨d + k, by omega⟩
    have hxt : Measurable xtFn := (measurable_pi_apply _).comp hX
    let PRkFn : P → Matrix (Fin n) (Fin n) 𝕜 := fun p ↦ prefixProdRight (stFn p).rluv.R k
    let PLkFn : P → Matrix (Fin n) (Fin n) 𝕜 := fun p ↦ prefixProdRight (stFn p).rluv.L k
    have hPRk : Measurable PRkFn := measurable_prefixProdRight _ fun j _ ↦ (ihR j).comp hrestr
    have hPLk : Measurable PLkFn := measurable_prefixProdRight _ fun j _ ↦ (ihL j).comp hrestr
    let RkFn : P → Matrix (Fin n) (Fin n) 𝕜 :=
      fun p ↦ genHouseholder ⟨k, hk_n⟩ (PRkFn p *ᵥ xtFn p)
    let LkFn : P → Matrix (Fin n) (Fin n) 𝕜 :=
      fun p ↦ genHouseholder ⟨k, hk_n⟩ (PLkFn p *ᵥ xtFn p)
    have hRk : Measurable RkFn :=
      (measurable_genHouseholder _).comp (measurable_matrix_mulVec_pair hPRk hxt)
    have hLk : Measurable LkFn :=
      (measurable_genHouseholder _).comp (measurable_matrix_mulVec_pair hPLk hxt)
    let R'Fn : P → ℕ → Matrix (Fin n) (Fin n) 𝕜 :=
      fun p ↦ Function.update (stFn p).rluv.R k (RkFn p)
    let L'Fn : P → ℕ → Matrix (Fin n) (Fin n) 𝕜 :=
      fun p ↦ Function.update (stFn p).rluv.L k (LkFn p)
    have hR' : ∀ j, Measurable (R'Fn · j) :=
      measurable_update_nat_fn (fun j ↦ (ihR j).comp hrestr) k hRk
    have hL' : ∀ j, Measurable (L'Fn · j) :=
      measurable_update_nat_fn (fun j ↦ (ihL j).comp hrestr) k hLk
    have hg0 : Measurable fun p : P ↦ castVec (outDim_square n _) (p.2 ⟨2 * k, by omega⟩) :=
      (measurable_castVec _).comp ((measurable_pi_apply _).comp measurable_snd)
    have hg1 : Measurable fun p : P ↦
        castVec (outDim_square n _) (p.2 ⟨2 * k + 1, by omega⟩) :=
      (measurable_castVec _).comp ((measurable_pi_apply _).comp measurable_snd)
    let u0Fn : P → Fin n → 𝕜 := fun p ↦
      (PLkFn p)ᴴ *ᵥ (suffixProj n k *ᵥ castVec (outDim_square n _) (p.2 ⟨2 * k, by omega⟩))
    let v0Fn : P → Fin n → 𝕜 := fun p ↦
      (prefixProdRight (R'Fn p) (k + 1))ᴴ *ᵥ Pi.single ⟨k, hk_n⟩ (1 : 𝕜)
    let u1Fn : P → Fin n → 𝕜 := fun p ↦
      (prefixProdRight (L'Fn p) (k + 1))ᴴ *ᵥ Pi.single ⟨k, hk_n⟩ (1 : 𝕜)
    let v1Fn : P → Fin n → 𝕜 := fun p ↦
      (prefixProdRight (R'Fn p) (k + 1))ᴴ *ᵥ
        (suffixProj n (k + 1) *ᵥ castVec (outDim_square n _) (p.2 ⟨2 * k + 1, by omega⟩))
    have hu0 : Measurable u0Fn := measurable_matrix_mulVec_pair
      (measurable_matrix_conjTranspose hPLk) (measurable_matrix_mulVec_pair measurable_const hg0)
    have hv0 : Measurable v0Fn := measurable_matrix_mulVec_pair
      (measurable_matrix_conjTranspose (measurable_prefixProdRight _ fun j _ ↦ hR' j))
      measurable_const
    have hu1 : Measurable u1Fn := measurable_matrix_mulVec_pair
      (measurable_matrix_conjTranspose (measurable_prefixProdRight _ fun j _ ↦ hL' j))
      measurable_const
    have hv1 : Measurable v1Fn := measurable_matrix_mulVec_pair
      (measurable_matrix_conjTranspose (measurable_prefixProdRight _ fun j _ ↦ hR' j))
      (measurable_matrix_mulVec_pair measurable_const hg1)
    let u'Fn : P → ℕ → Fin n → 𝕜 := fun p ↦
      Function.update (Function.update (stFn p).rluv.u (2 * k) (u0Fn p)) (2 * k + 1) (u1Fn p)
    let v'Fn : P → ℕ → Fin n → 𝕜 := fun p ↦
      Function.update (Function.update (stFn p).rluv.v (2 * k) (v0Fn p)) (2 * k + 1) (v1Fn p)
    have hu' := measurable_update_nat_fn
      (measurable_update_nat_fn (fun j ↦ (ihu j).comp hrestr) (2 * k) hu0) (2 * k + 1) hu1
    have hv' := measurable_update_nat_fn
      (measurable_update_nat_fn (fun j ↦ (ihv j).comp hrestr) (2 * k) hv0) (2 * k + 1) hv1
    have hyk : Measurable fun p : P ↦ (c : 𝕜) •
        (∑ i ∈ Finset.range (2 * k + 1), (star (v'Fn p i) ⬝ᵥ xtFn p) • u'Fn p i +
         ∑ i ∈ Finset.range (2 * k + 2), (star (u'Fn p i) ⬝ᵥ xtFn p) • v'Fn p i) :=
      measurable_pi_iff.mpr fun idx ↦ by
        simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul]
        exact measurable_const.mul ((Finset.measurable_sum _ fun i _ ↦
            (measurable_dotProduct_pair (measurable_star_vec (hv' i)) hxt).mul
              ((measurable_pi_apply idx).comp (hu' i))).add
          (Finset.measurable_sum _ fun i _ ↦
            (measurable_dotProduct_pair (measurable_star_vec (hu' i)) hxt).mul
              ((measurable_pi_apply idx).comp (hv' i))))
    have hwin : Measurable fun (p : P) (j : Fin (d + 1)) ↦ (stFn p).x ⟨d + k - j.1, by omega⟩ :=
      measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply _).comp hX
    have hnext := (hf ⟨k, hk⟩).comp (hyk.prodMk hwin)
    have hsp := fun p : P ↦ symmGaussHDState_succ_parts hT c f p.1 k hk p.2
    refine ⟨measurable_pi_iff.mpr fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · simp_rw [fun p : P ↦ (hsp p).1]
      by_cases hi : i = ⟨d + k + 1, by omega⟩
      · subst hi; simp only [Function.update_self]; exact hnext
      · simp only [Function.update_of_ne hi]; exact (measurable_pi_apply i).comp hX
    · simp_rw [fun p : P ↦ congrFun (hsp p).2.1 j]; exact hR' j
    · simp_rw [fun p : P ↦ congrFun (hsp p).2.2.1 j]; exact hL' j
    · simp_rw [fun p : P ↦ congrFun (hsp p).2.2.2.1 j]; exact hu' j
    · simp_rw [fun p : P ↦ congrFun (hsp p).2.2.2.2 j]; exact hv' j

private lemma measurable_symmGaussRep {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] [SecondCountableTopology 𝕜] {n T d : ℕ} (hT : 2 * T ≤ n) (c : ℝ)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t))) (k : ℕ) (hk : k ≤ T) :
    Measurable fun p : ((Fin (d + 1) → Fin n → 𝕜) ×
        GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * k) (by omega)) × Matrix (Fin n) (Fin n) 𝕜 ↦
      symmGaussRep hT c f k hk p.1.1 p.1.2 p.2 := by
  let P := ((Fin (d + 1) → Fin n → 𝕜) ×
    GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * k) (by omega)) × Matrix (Fin n) (Fin n) 𝕜
  simp_rw [symmGaussRep_def]
  obtain ⟨_, hR, hL, hu, hv⟩ := measurable_symmGaussHDState hT c f hf k hk
  have hPR : Measurable fun p : P ↦
      prefixProdRight (symmGaussHDState hT c f p.1.1 k hk p.1.2).rluv.R k :=
    (measurable_prefixProdRight _ fun j _ ↦ hR j).comp measurable_fst
  have hPL : Measurable fun p : P ↦
      prefixProdRight (symmGaussHDState hT c f p.1.1 k hk p.1.2).rluv.L k :=
    (measurable_prefixProdRight _ fun j _ ↦ hL j).comp measurable_fst
  have hmat : Measurable fun p : P ↦
      (prefixProdRight (symmGaussHDState hT c f p.1.1 k hk p.1.2).rluv.L k)ᴴ * suffixProj n k *
        p.2 * suffixProj n k *
        prefixProdRight (symmGaussHDState hT c f p.1.1 k hk p.1.2).rluv.R k :=
    measurable_matrix_mul_pair (measurable_matrix_mul_pair (measurable_matrix_mul_pair
      (measurable_matrix_mul_pair (measurable_matrix_conjTranspose hPL) measurable_const)
      measurable_snd) measurable_const) hPR
  refine measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ ?_
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  exact (Finset.measurable_sum _ fun i _ ↦
    ((measurable_pi_apply a).comp ((hu i).comp measurable_fst)).mul
      (continuous_star.measurable.comp ((measurable_pi_apply b).comp
        ((hv i).comp measurable_fst)))).add ((measurable_matrix_entry a b).comp hmat)

private lemma measurable_snocTwoGaussStep {𝕜 : Type*} [MeasurableSpace 𝕜] {n T k : ℕ}
    (hk1 : k + 1 ≤ T) :
    Measurable fun p : GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * k) (by omega) ×
        ((Fin n → 𝕜) × (Fin n → 𝕜)) ↦ snocTwoGaussStep hk1 p.1 p.2.1 p.2.2 := by
  let P := GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * k) (by omega) ×
    ((Fin n → 𝕜) × (Fin n → 𝕜))
  refine measurable_pi_iff.mpr fun i ↦ ?_
  rcases i with ⟨iv, ilt⟩
  by_cases hiv : iv < 2 * k
  · have heq : (fun p : P ↦ snocTwoGaussStep hk1 p.1 p.2.1 p.2.2 ⟨iv, ilt⟩) =
        fun p ↦ p.1 ⟨iv, hiv⟩ := funext fun p ↦ snocTwoGaussStep_lt hk1 p.1 p.2.1 p.2.2 ⟨iv, hiv⟩
    rw [heq]; exact (measurable_pi_apply (⟨iv, hiv⟩ : Fin (2 * k))).comp measurable_fst
  · by_cases hi0 : iv = 2 * k
    · subst hi0
      have heq : (fun p : P ↦ snocTwoGaussStep hk1 p.1 p.2.1 p.2.2 ⟨2 * k, ilt⟩) =
          fun p ↦ castVec (outDim_square n _).symm p.2.1 :=
        funext fun p ↦ snocTwoGaussStep_even hk1 p.1 p.2.1 p.2.2
      rw [heq]; exact (measurable_castVec _).comp (measurable_fst.comp measurable_snd)
    · have hi1 : iv = 2 * k + 1 := by omega
      subst hi1
      have heq : (fun p : P ↦ snocTwoGaussStep hk1 p.1 p.2.1 p.2.2 ⟨2 * k + 1, ilt⟩) =
          fun p ↦ castVec (outDim_square n _).symm p.2.2 :=
        funext fun p ↦ snocTwoGaussStep_odd hk1 p.1 p.2.1 p.2.2
      rw [heq]; exact (measurable_castVec _).comp (measurable_snd.comp measurable_snd)

private lemma map_castVec_pi {𝕜 : Type*} [MeasurableSpace 𝕜] (μ₀ : Measure 𝕜) {p q : ℕ}
    (h : p = q) :
    (Measure.pi fun _ : Fin p ↦ μ₀).map (castVec h) = Measure.pi fun _ : Fin q ↦ μ₀ := by
  subst h
  rw [show (castVec (rfl : p = p) : (Fin p → 𝕜) → (Fin p → 𝕜)) = id from funext castVec_rfl,
    Measure.map_id]

private lemma map_snocTwoGaussStep {𝕜 : Type*} [MeasurableSpace 𝕜] (μ₀ : Measure 𝕜)
    [IsProbabilityMeasure μ₀] {n T k : ℕ} (hk1 : k + 1 ≤ T) :
    ((gaussStepMeasurePrefix μ₀ n n (goeStepMode T) (2 * k) (by omega)).prod
        ((Measure.pi fun _ : Fin n ↦ μ₀).prod (Measure.pi fun _ : Fin n ↦ μ₀))).map
      (fun p ↦ snocTwoGaussStep hk1 p.1 p.2.1 p.2.2) =
      gaussStepMeasurePrefix μ₀ n n (goeStepMode T) (2 * (k + 1)) (by omega) := by
  symm; rw [gaussStepMeasurePrefix_def]; refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_snocTwoGaussStep hk1) (MeasurableSet.univ_pi hs)]
  let h0 : n = outDim n n (goeStepMode T ⟨2 * k, by omega⟩) := (outDim_square n _).symm
  let h1 : n = outDim n n (goeStepMode T ⟨2 * k + 1, by omega⟩) := (outDim_square n _).symm
  have hpre : (fun p : GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * k) (by omega) ×
        ((Fin n → 𝕜) × (Fin n → 𝕜)) ↦ snocTwoGaussStep hk1 p.1 p.2.1 p.2.2) ⁻¹'
        (Set.univ.pi s) =
      (Set.univ.pi fun j : Fin (2 * k) ↦ s ⟨j.1, by omega⟩) ×ˢ
        ((castVec h0 ⁻¹' s ⟨2 * k, by omega⟩) ×ˢ (castVec h1 ⁻¹' s ⟨2 * k + 1, by omega⟩)) := by
    ext ⟨gPref, gk0, gk1⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j ↦ ?_, ?_, ?_⟩
      · simpa only [snocTwoGaussStep_lt] using h ⟨j.1, by omega⟩
      · simpa only [snocTwoGaussStep_even] using h ⟨2 * k, by omega⟩
      · simpa only [snocTwoGaussStep_odd] using h ⟨2 * k + 1, by omega⟩
    · rintro ⟨hL, hE, hO⟩ ⟨i, hi⟩
      by_cases hik : i < 2 * k
      · simpa only [snocTwoGaussStep_lt hk1 gPref gk0 gk1 ⟨i, hik⟩] using hL ⟨i, hik⟩
      · by_cases hi0 : i = 2 * k
        · subst hi0; simpa only [snocTwoGaussStep_even] using hE
        · have hi1 : i = 2 * k + 1 := by omega
          subst hi1; simpa only [snocTwoGaussStep_odd] using hO
  rw [hpre, Measure.prod_prod, Measure.prod_prod, gaussStepMeasurePrefix_def, Measure.pi_pi]
  have hm0 : (Measure.pi fun _ : Fin n ↦ μ₀) (castVec h0 ⁻¹' s ⟨2 * k, by omega⟩) =
      (Measure.pi fun _ ↦ μ₀) (s ⟨2 * k, by omega⟩) := by
    rw [← Measure.map_apply (measurable_castVec h0) (hs ⟨2 * k, by omega⟩), map_castVec_pi]
  have hm1 : (Measure.pi fun _ : Fin n ↦ μ₀) (castVec h1 ⁻¹' s ⟨2 * k + 1, by omega⟩) =
      (Measure.pi fun _ ↦ μ₀) (s ⟨2 * k + 1, by omega⟩) := by
    rw [← Measure.map_apply (measurable_castVec h1) (hs ⟨2 * k + 1, by omega⟩), map_castVec_pi]
  rw [hm0, hm1]
  have heq : ∏ i : Fin (2 * (k + 1)), (Measure.pi fun _ ↦ μ₀) (s i) =
      (∏ j : Fin (2 * k), (Measure.pi fun _ ↦ μ₀) (s ⟨j.1, by omega⟩)) *
        ((Measure.pi fun _ ↦ μ₀) (s ⟨2 * k, by omega⟩) *
          (Measure.pi fun _ ↦ μ₀) (s ⟨2 * k + 1, by omega⟩)) := by
    let e := finCongr (show 2 * (k + 1) = (2 * k + 1) + 1 by omega)
    rw [Fintype.prod_equiv e (fun i ↦ (Measure.pi fun _ ↦ μ₀) (s i))
      (fun i ↦ (Measure.pi fun _ ↦ μ₀) (s (e.symm i))) (fun i ↦ by rw [Equiv.symm_apply_apply]),
      Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, mul_assoc]; rfl
  exact heq.symm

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
  have hmain : Measurable main := measurable_fst.prodMk (measurable_matrix_mul_pair
    (hL_meas.comp measurable_fst) ((measurable_rowReplace k).comp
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
  rw [show (fun x : α × ((Fin n → 𝕜) × Matrix (Fin m) (Fin n) 𝕜) ↦
        (x.1, L x.1 * rowReplace k x.2.2 (star x.2.1))) = main ∘ sw from rfl,
    ← Measure.map_map hmain hsw, hsw_map]
  exact map_prod_snd_mul_rowReplace hinv k hL_meas hL_unit

private lemma prod_reassoc_snocTwo {α β γ δ θ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] [MeasurableSpace θ] (ν : Measure α)
    (μb : Measure β) [IsProbabilityMeasure μb] (μc : Measure γ) [IsProbabilityMeasure μc]
    (μd : Measure δ) [IsProbabilityMeasure μd] (snoc : β → γ → θ)
    (hsnoc : Measurable fun q : β × γ ↦ snoc q.1 q.2) :
    ((ν.prod μb).prod (μc.prod μd)).map
        (fun p : (α × β) × (γ × δ) ↦ (p.1.1, (snoc p.1.2 p.2.1, p.2.2))) =
      ν.prod (((μb.prod μc).map (fun q ↦ snoc q.1 q.2)).prod μd) := by
  let m1 := (MeasurableEquiv.prodAssoc (α := α × β) (β := γ) (γ := δ)).symm
  let m2 := Prod.map (MeasurableEquiv.prodAssoc (α := α) (β := β) (γ := γ)) (id : δ → δ)
  let m3 := MeasurableEquiv.prodAssoc (α := α) (β := β × γ) (γ := δ)
  let m4 := Prod.map (id : α → α) (Prod.map (fun q : β × γ ↦ snoc q.1 q.2) (id : δ → δ))
  have hm2 : Measurable m2 := (MeasurableEquiv.prodAssoc).measurable.prodMap measurable_id
  have hm4 : Measurable m4 := measurable_id.prodMap (hsnoc.prodMap measurable_id)
  rw [show (fun p : (α × β) × (γ × δ) ↦ (p.1.1, (snoc p.1.2 p.2.1, p.2.2))) =
      m4 ∘ m3 ∘ m2 ∘ m1 from rfl, ← Measure.map_map hm4 (m3.measurable.comp (hm2.comp
      m1.measurable)), ← Measure.map_map m3.measurable (hm2.comp m1.measurable),
    ← Measure.map_map hm2 m1.measurable,
    (measurePreserving_prodAssoc (ν.prod μb) μc μd).symm.map_eq]
  rw [show (((ν.prod μb).prod μc).prod μd).map m2 = (ν.prod (μb.prod μc)).prod μd by
      rw [← Measure.map_prod_map _ _ (MeasurableEquiv.prodAssoc).measurable measurable_id,
        Measure.map_id, (measurePreserving_prodAssoc ν μb μc).map_eq],
    (measurePreserving_prodAssoc ν (μb.prod μc) μd).map_eq,
    ← Measure.map_prod_map _ _ measurable_id (hsnoc.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hsnoc measurable_id, Measure.map_id, Measure.map_id]

/-- **Inductive distributional invariance** for `symmGaussRep`: for all `k ≤ T`,
`(xInit, symmGaussRep ... k ... xInit g G)` has law `ν.prod (matMeasure μ₀ n n)`. -/
theorem map_symmGaussRep_eq {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [SecondCountableTopology 𝕜] {n T d : ℕ} (hT : 2 * T ≤ n) (c : ℝ)
    (ν : Measure (Fin (d + 1) → Fin n → 𝕜)) (μ₀ : Measure 𝕜) [IsProbabilityMeasure μ₀]
    (hstar : μ₀.map star = μ₀)
    (hinv : ∀ p (U : Matrix (Fin p) (Fin p) 𝕜), Uᴴ * U = 1 →
      (Measure.pi fun _ : Fin p ↦ μ₀).map U.mulVec = Measure.pi fun _ : Fin p ↦ μ₀)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t))) (k : ℕ) (hk : k ≤ T) :
    (ν.prod ((gaussStepMeasurePrefix μ₀ n n (goeStepMode T) (2 * k) (by omega)).prod
        (matMeasure μ₀ n n))).map
        (fun p ↦ (p.1, symmGaussRep hT c f k hk p.1 p.2.1 p.2.2)) =
      ν.prod (matMeasure μ₀ n n) := by
  induction k with
  | zero =>
    have hfn : (fun p : (Fin (d + 1) → Fin n → 𝕜) ×
          (GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * 0) (by omega) ×
            Matrix (Fin n) (Fin n) 𝕜) ↦
          (p.1, symmGaussRep hT c f 0 hk p.1 p.2.1 p.2.2)) = Prod.map id Prod.snd := by
      funext p; rw [symmGaussRep_zero]; rfl
    rw [hfn, ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
      Measure.map_snd_prod, measure_univ, one_smul]
  | succ k ih =>
    have hk_le : k ≤ T := Nat.le_of_succ_le hk
    let μPref := gaussStepMeasurePrefix μ₀ n n (goeStepMode T) (2 * k) (by omega)
    let μvec := Measure.pi fun _ : Fin n ↦ μ₀
    let μG := matMeasure μ₀ n n
    have hsnoc_meas := measurable_snocTwoGaussStep (𝕜 := 𝕜) (n := n) (T := T) hk
    have hreass := prod_reassoc_snocTwo ν μPref (μvec.prod μvec) μG
      (fun q p ↦ snocTwoGaussStep hk q p.1 p.2) hsnoc_meas
    rw [map_snocTwoGaussStep μ₀ hk] at hreass
    let F : (Fin (d + 1) → Fin n → 𝕜) ×
          (GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * (k + 1)) (by omega) ×
            Matrix (Fin n) (Fin n) 𝕜) →
        (Fin (d + 1) → Fin n → 𝕜) × Matrix (Fin n) (Fin n) 𝕜 :=
      fun p ↦ (p.1, symmGaussRep hT c f (k + 1) hk p.1 p.2.1 p.2.2)
    have hF_meas : Measurable F :=
      measurable_fst.prodMk ((measurable_symmGaussRep hT c f hf (k + 1) hk).comp
        ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)))
    let S : ((Fin (d + 1) → Fin n → 𝕜) ×
            GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * k) (by omega)) ×
          (((Fin n → 𝕜) × (Fin n → 𝕜)) × Matrix (Fin n) (Fin n) 𝕜) →
        (Fin (d + 1) → Fin n → 𝕜) ×
          (GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * (k + 1)) (by omega) ×
            Matrix (Fin n) (Fin n) 𝕜) :=
      fun p ↦ (p.1.1, (snocTwoGaussStep hk p.1.2 p.2.1.1 p.2.1.2, p.2.2))
    have hS_meas : Measurable S :=
      (measurable_fst.comp measurable_fst).prodMk ((hsnoc_meas.comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd))
    change (ν.prod ((gaussStepMeasurePrefix μ₀ n n (goeStepMode T)
        (2 * (k + 1)) (by omega)).prod μG)).map F = _
    rw [← hreass, Measure.map_map hF_meas hS_meas]
    obtain ⟨hX, hR, hL, _, _⟩ := measurable_symmGaussHDState hT c f hf k hk_le
    let A := (Fin (d + 1) → Fin n → 𝕜) ×
      GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * k) (by omega)
    let hk_n : k < n := by omega
    let Rfn : A → Matrix (Fin n) (Fin n) 𝕜 := fun a ↦
      genHouseholder ⟨k, hk_n⟩
        (prefixProdRight (symmGaussHDState hT c f a.1 k hk_le a.2).rluv.R k *ᵥ
          (symmGaussHDState hT c f a.1 k hk_le a.2).x ⟨d + k, by omega⟩)
    let Lfn : A → Matrix (Fin n) (Fin n) 𝕜 := fun a ↦
      (genHouseholder ⟨k, hk_n⟩
        (prefixProdRight (symmGaussHDState hT c f a.1 k hk_le a.2).rluv.L k *ᵥ
          (symmGaussHDState hT c f a.1 k hk_le a.2).x ⟨d + k, by omega⟩))ᴴ
    have hRfn_meas : Measurable Rfn := (measurable_genHouseholder _).comp
      (measurable_matrix_mulVec_pair (measurable_prefixProdRight _ fun j _ ↦ hR j)
        ((measurable_pi_apply _).comp hX))
    have hLfn_meas : Measurable Lfn := measurable_matrix_conjTranspose
      ((measurable_genHouseholder _).comp (measurable_matrix_mulVec_pair
        (measurable_prefixProdRight _ fun j _ ↦ hL j) ((measurable_pi_apply _).comp hX)))
    have hRfn_unit : ∀ a, (Rfn a)ᴴ * Rfn a = 1 := fun a ↦ genHouseholder_conjTranspose_mul _ _
    have hLfn_unit : ∀ a, (Lfn a)ᴴ * Lfn a = 1 := fun a ↦ by
      dsimp only [Lfn]; rw [Matrix.conjTranspose_conjTranspose]
      exact genHouseholder_mul_conjTranspose _ _
    let step1 : A × (((Fin n → 𝕜) × (Fin n → 𝕜)) × Matrix (Fin n) (Fin n) 𝕜) →
        (A × (Fin n → 𝕜)) × ((Fin n → 𝕜) × Matrix (Fin n) (Fin n) 𝕜) :=
      fun p ↦ ((p.1, p.2.1.1), (p.2.1.2, p.2.2))
    let rowStep : (A × (Fin n → 𝕜)) × ((Fin n → 𝕜) × Matrix (Fin n) (Fin n) 𝕜) →
        (A × (Fin n → 𝕜)) × Matrix (Fin n) (Fin n) 𝕜 :=
      fun q ↦ (q.1, Lfn q.1.1 * rowReplace ⟨k, hk_n⟩ q.2.2 (star q.2.1))
    let assocCol : (A × (Fin n → 𝕜)) × Matrix (Fin n) (Fin n) 𝕜 →
        A × ((Fin n → 𝕜) × Matrix (Fin n) (Fin n) 𝕜) := MeasurableEquiv.prodAssoc
    let colStep : A × ((Fin n → 𝕜) × Matrix (Fin n) (Fin n) 𝕜) →
        A × Matrix (Fin n) (Fin n) 𝕜 :=
      fun q ↦ (q.1, colReplace ⟨k, hk_n⟩ q.2.2 q.2.1 * Rfn q.1)
    have hstep1_meas : Measurable step1 :=
      ((measurable_fst.prodMk (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
        ((measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)))
    have hstep1_map : ((ν.prod μPref).prod ((μvec.prod μvec).prod μG)).map step1 =
        ((ν.prod μPref).prod μvec).prod (μvec.prod μG) := by
      let m1 := Prod.map (id : A → A) (MeasurableEquiv.prodAssoc (α := Fin n → 𝕜)
        (β := Fin n → 𝕜) (γ := Matrix (Fin n) (Fin n) 𝕜))
      let m2 : A × ((Fin n → 𝕜) × ((Fin n → 𝕜) × Matrix (Fin n) (Fin n) 𝕜)) →
          (A × (Fin n → 𝕜)) × ((Fin n → 𝕜) × Matrix (Fin n) (Fin n) 𝕜) :=
        MeasurableEquiv.prodAssoc.symm
      have hm1 : Measurable m1 := measurable_id.prodMap (MeasurableEquiv.prodAssoc).measurable
      have hm2 : Measurable m2 := (MeasurableEquiv.prodAssoc).symm.measurable
      have hc : step1 = m2 ∘ m1 := rfl
      rw [hc, ← Measure.map_map hm2 hm1, ← Measure.map_prod_map _ _ measurable_id
          (MeasurableEquiv.prodAssoc).measurable, Measure.map_id,
        (measurePreserving_prodAssoc μvec μvec μG).map_eq,
        (measurePreserving_prodAssoc (ν.prod μPref) μvec (μvec.prod μG)).symm.map_eq]
    have hrow_meas : Measurable rowStep :=
      measurable_fst.prodMk (measurable_matrix_mul_pair
        (hLfn_meas.comp (measurable_fst.comp measurable_fst))
        ((measurable_rowReplace ⟨k, hk_n⟩).comp ((measurable_snd.comp measurable_snd).prodMk
          (measurable_star_vec (measurable_fst.comp measurable_snd)))))
    have hrow_map : (((ν.prod μPref).prod μvec).prod (μvec.prod μG)).map rowStep =
        ((ν.prod μPref).prod μvec).prod μG :=
      map_prod_snd_mul_rowReplace_star hstar hinv ⟨k, hk_n⟩
        (hLfn_meas.comp measurable_fst) (fun q ↦ hLfn_unit q.1)
    have hcol_meas : Measurable colStep :=
      measurable_fst.prodMk (measurable_matrix_mul_pair
        ((measurable_colReplace ⟨k, hk_n⟩).comp
          ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)))
        (hRfn_meas.comp measurable_fst))
    have hcol_map : ((ν.prod μPref).prod (μvec.prod μG)).map colStep = (ν.prod μPref).prod μG :=
      map_prod_snd_colReplace_mul hinv ⟨k, hk_n⟩ hRfn_meas hRfn_unit
    let applyIH' : (Fin (d + 1) → Fin n → 𝕜) ×
          (GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * k) (by omega) ×
            Matrix (Fin n) (Fin n) 𝕜) →
        (Fin (d + 1) → Fin n → 𝕜) × Matrix (Fin n) (Fin n) 𝕜 :=
      fun p ↦ (p.1, symmGaussRep hT c f k hk_le p.1 p.2.1 p.2.2)
    have happlyIH'_meas : Measurable applyIH' :=
      measurable_fst.prodMk ((measurable_symmGaussRep hT c f hf k hk_le).comp
        ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)))
    let applyIH : A × Matrix (Fin n) (Fin n) 𝕜 →
        (Fin (d + 1) → Fin n → 𝕜) × Matrix (Fin n) (Fin n) 𝕜 :=
      applyIH' ∘ MeasurableEquiv.prodAssoc
    have happlyIH_meas : Measurable applyIH :=
      happlyIH'_meas.comp (MeasurableEquiv.prodAssoc).measurable
    have hcomp : F ∘ S = applyIH ∘ colStep ∘ assocCol ∘ rowStep ∘ step1 := by
      funext ⟨a, ⟨⟨gk0, gk1⟩, G⟩⟩
      dsimp only [Function.comp_apply, F, S, step1, rowStep, assocCol, colStep, applyIH, applyIH']
      refine congrArg (a.1, ·) ?_
      rw [symmGaussRep_step hT c f k hk a.1 a.2 gk0 gk1 G, symmGaussStepMat_def]
      rfl
    have hassocCol_mp : MeasurePreserving assocCol (((ν.prod μPref).prod μvec).prod μG)
        ((ν.prod μPref).prod (μvec.prod μG)) :=
      measurePreserving_prodAssoc (ν.prod μPref) μvec μG
    rw [hcomp, ← Measure.map_map happlyIH_meas (hcol_meas.comp (hassocCol_mp.measurable.comp
        (hrow_meas.comp hstep1_meas))),
      ← Measure.map_map hcol_meas (hassocCol_mp.measurable.comp (hrow_meas.comp hstep1_meas)),
      ← Measure.map_map hassocCol_mp.measurable (hrow_meas.comp hstep1_meas),
      ← Measure.map_map hrow_meas hstep1_meas,
      hstep1_map, hrow_map, hassocCol_mp.map_eq, hcol_map,
      ← Measure.map_map happlyIH'_meas (MeasurableEquiv.prodAssoc).measurable,
      (measurePreserving_prodAssoc ν μPref μG).map_eq]
    exact ih hk_le

end SymmDistributional

/-! ### Two-step GOE(n) and GUE(n) Householder Dice theorems -/

section SymmGaussianTheorems

/-- Cast-free two-step distributional equivalence for `c • (Q + Qᴴ)` (`2 * T ≤ n`). -/
theorem thm_symmGauss_sq {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [SecondCountableTopology 𝕜] {n T d : ℕ} (hT : 2 * T ≤ n) (c : ℝ)
    (mode : Fin T → AccessMode)
    (ν : Measure (Fin (d + 1) → Fin n → 𝕜)) (μ₀ : Measure 𝕜) [IsProbabilityMeasure μ₀]
    (hstar : μ₀.map star = μ₀)
    (hinv : ∀ p (U : Matrix (Fin p) (Fin p) 𝕜), Uᴴ * U = 1 →
      (Measure.pi fun _ : Fin p ↦ μ₀).map U.mulVec = Measure.pi fun _ : Fin p ↦ μ₀)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t))) :
    (ν.prod (gaussStepMeasure μ₀ n n (2 * T) (goeStepMode T))).map
        (fun p ↦ hdSymmGaussTrajectorySq hT c f p.1 p.2) =
      (ν.prod ((matMeasure μ₀ n n).map fun Q ↦ (c : 𝕜) • (Q + Qᴴ))).map
        (fun p ↦ squareDirectTrajectory mode p.2 f p.1) := by
  let symmFn : Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜 := fun Q ↦ (c : 𝕜) • (Q + Qᴴ)
  have hsymm_meas : Measurable symmFn := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    simp only [symmFn, Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, smul_eq_mul]
    exact measurable_const.mul ((measurable_matrix_entry i j).add
      (continuous_star.measurable.comp (measurable_matrix_entry j i)))
  let dir : (Fin (d + 1) → Fin n → 𝕜) × Matrix (Fin n) (Fin n) 𝕜 →
      Fin (T + d + 1) → Fin n → 𝕜 := fun p ↦ squareDirectTrajectory mode p.2 f p.1
  have hdir_meas : Measurable dir :=
    (measurable_squareDirectTrajectory mode f hf).comp (measurable_snd.prodMk measurable_fst)
  let hdTraj : (Fin (d + 1) → Fin n → 𝕜) × GaussStepVecs 𝕜 n n (2 * T) (goeStepMode T) →
      Fin (T + d + 1) → Fin n → 𝕜 := fun p ↦ hdSymmGaussTrajectorySq hT c f p.1 p.2
  have hhd_meas : Measurable hdTraj := by
    simp only [hdTraj, hdSymmGaussTrajectorySq_def, restrictStepVecs_T]
    exact (measurable_symmGaussHDState hT c f hf T le_rfl).1
  let repMap : (Fin (d + 1) → Fin n → 𝕜) ×
        (GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * T) le_rfl × Matrix (Fin n) (Fin n) 𝕜) →
      (Fin (d + 1) → Fin n → 𝕜) × Matrix (Fin n) (Fin n) 𝕜 :=
    fun q ↦ (q.1, symmGaussRep hT c f T le_rfl q.1 q.2.1 q.2.2)
  have hrep_meas : Measurable repMap :=
    measurable_fst.prodMk ((measurable_symmGaussRep hT c f hf T le_rfl).comp
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))
  let dirSymm : (Fin (d + 1) → Fin n → 𝕜) × Matrix (Fin n) (Fin n) 𝕜 →
      Fin (T + d + 1) → Fin n → 𝕜 := dir ∘ Prod.map id symmFn
  have hdirSymm_meas : Measurable dirSymm := hdir_meas.comp (measurable_id.prodMap hsymm_meas)
  have h1 : (ν.prod ((matMeasure μ₀ n n).map symmFn)).map dir =
      (ν.prod (matMeasure μ₀ n n)).map dirSymm := by
    have hp : ν.prod ((matMeasure μ₀ n n).map symmFn) =
        (ν.prod (matMeasure μ₀ n n)).map (Prod.map id symmFn) := by
      rw [← Measure.map_prod_map _ _ measurable_id hsymm_meas, Measure.map_id]
    rw [hp, Measure.map_map hdir_meas (measurable_id.prodMap hsymm_meas)]
  have h2 : (ν.prod (matMeasure μ₀ n n)).map dirSymm =
      (ν.prod ((gaussStepMeasurePrefix μ₀ n n (goeStepMode T) (2 * T) le_rfl).prod
        (matMeasure μ₀ n n))).map (dirSymm ∘ repMap) := by
    rw [← map_symmGaussRep_eq hT c ν μ₀ hstar hinv f hf T le_rfl,
      Measure.map_map hdirSymm_meas hrep_meas]
  have hcomp : dirSymm ∘ repMap = hdTraj ∘ Prod.map id Prod.fst := by
    funext ⟨xInit, g, G⟩
    dsimp only [Function.comp_apply, dirSymm, dir, symmFn, repMap, hdTraj, Prod.map_apply, id_eq]
    have hc := squareDirectTrajectory_symmGaussRep_eq hT c mode f xInit g G
    rw [restrictStepVecs_T] at hc
    exact hc
  have hproj : (ν.prod ((gaussStepMeasurePrefix μ₀ n n (goeStepMode T) (2 * T) le_rfl).prod
        (matMeasure μ₀ n n))).map (Prod.map id Prod.fst) =
      ν.prod (gaussStepMeasure μ₀ n n (2 * T) (goeStepMode T)) := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
      Measure.map_fst_prod, measure_univ, one_smul, gaussStepMeasurePrefix_T]
  rw [h1, h2, hcomp, ← Measure.map_map hhd_meas (measurable_id.prodMap measurable_fst), hproj]

/-- General two-step symmetric/Hermitian Householder Dice trajectory matching `directTrajectory`
for `c • (Q + Qᴴ)` (`2 * T ≤ n`). -/
def hdSymmGaussTrajectory {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : 2 * T ≤ n) (c : ℝ)
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (f : StepFn 𝕜 n n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 n n T d initMode mode finalMode)
    (g : GaussStepVecs 𝕜 n n (2 * T) (goeStepMode T)) :
    TrajVec 𝕜 n n T d initMode mode finalMode :=
  let fSq : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜) :=
    fun t y win ↦ castVec (trajDim_square n T d initMode mode finalMode ⟨d + t.1 + 1, by omega⟩)
      (f t (castVec (outDim_square n (mode t)).symm y) (fun j ↦ castVec
        (trajDim_square n T d initMode mode finalMode ⟨d + t.1 - j.1, by omega⟩).symm (win j)))
  let xInitSq : Fin (d + 1) → Fin n → 𝕜 :=
    fun i ↦ castVec (trajDim_square n T d initMode mode finalMode ⟨i.1, by omega⟩) (xInit i)
  fun i ↦ castVec (trajDim_square n T d initMode mode finalMode i).symm
    (hdSymmGaussTrajectorySq hT c fSq xInitSq g i)

theorem hdSymmGaussTrajectory_def {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : 2 * T ≤ n) (c : ℝ)
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (f : StepFn 𝕜 n n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 n n T d initMode mode finalMode)
    (g : GaussStepVecs 𝕜 n n (2 * T) (goeStepMode T)) :
    hdSymmGaussTrajectory hT c f xInit g =
      let fSq : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜) :=
        fun t y win ↦ castVec
          (trajDim_square n T d initMode mode finalMode ⟨d + t.1 + 1, by omega⟩)
          (f t (castVec (outDim_square n (mode t)).symm y) (fun j ↦ castVec
            (trajDim_square n T d initMode mode finalMode ⟨d + t.1 - j.1, by omega⟩).symm
            (win j)))
      let xInitSq : Fin (d + 1) → Fin n → 𝕜 :=
        fun i ↦ castVec (trajDim_square n T d initMode mode finalMode ⟨i.1, by omega⟩) (xInit i)
      fun i ↦ castVec (trajDim_square n T d initMode mode finalMode i).symm
        (hdSymmGaussTrajectorySq hT c fSq xInitSq g i) := (rfl)

/-- General pathwise coupling for `directTrajectory`: running `directTrajectory` on
`(c : 𝕜) • (rep + repᴴ)` yields `hdSymmGaussTrajectory`. -/
theorem directTrajectory_symmGaussRep_eq {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : 2 * T ≤ n)
    (c : ℝ) {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (f : StepFn 𝕜 n n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 n n T d initMode mode finalMode)
    (g : GaussStepVecs 𝕜 n n (2 * T) (goeStepMode T)) (G : Matrix (Fin n) (Fin n) 𝕜) :
    let fSq : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜) :=
      fun t y win ↦ castVec (trajDim_square n T d initMode mode finalMode ⟨d + t.1 + 1, by omega⟩)
        (f t (castVec (outDim_square n (mode t)).symm y) (fun j ↦ castVec
          (trajDim_square n T d initMode mode finalMode ⟨d + t.1 - j.1, by omega⟩).symm (win j)))
    let xInitSq : Fin (d + 1) → Fin n → 𝕜 :=
      fun i ↦ castVec (trajDim_square n T d initMode mode finalMode ⟨i.1, by omega⟩) (xInit i)
    let rep := symmGaussRep hT c fSq T le_rfl xInitSq (restrictStepVecs (2 * T) le_rfl g) G
    directTrajectory ((c : 𝕜) • (rep + repᴴ)) f xInit =
      hdSymmGaussTrajectory hT c f xInit g := by
  intro fSq xInitSq rep
  ext i idx
  have heq := directTrajectory_square_eq ((c : 𝕜) • (rep + repᴴ)) f xInit fSq xInitSq
    (fun _ ↦ rfl) (fun t y win ↦ by simp [fSq]) i
  rw [squareDirectTrajectory_symmGaussRep_eq hT c mode fSq xInitSq g G] at heq
  have heq' := congrArg (castVec (trajDim_square n T d initMode mode finalMode i).symm) heq
  rw [castVec_symm_castVec] at heq'
  rw [hdSymmGaussTrajectory_def]
  exact congrFun heq' idx

/-- General two-step distributional equivalence bridged to `directTrajectory` (`m = n`). -/
theorem thm_symmGauss {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [SecondCountableTopology 𝕜] {n T d : ℕ} (hT : 2 * T ≤ n) (c : ℝ)
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (ν : Measure (InitVec 𝕜 n n T d initMode mode finalMode)) (μ₀ : Measure 𝕜)
    [IsProbabilityMeasure μ₀] (hstar : μ₀.map star = μ₀)
    (hinv : ∀ p (U : Matrix (Fin p) (Fin p) 𝕜), Uᴴ * U = 1 →
      (Measure.pi fun _ : Fin p ↦ μ₀).map U.mulVec = Measure.pi fun _ : Fin p ↦ μ₀)
    (f : StepFn 𝕜 n n T d initMode mode finalMode)
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t))) :
    (ν.prod (gaussStepMeasure μ₀ n n (2 * T) (goeStepMode T))).map
        (fun p ↦ hdSymmGaussTrajectory hT c f p.1 p.2) =
      (ν.prod ((matMeasure μ₀ n n).map fun Q ↦ (c : 𝕜) • (Q + Qᴴ))).map
        (fun p ↦ directTrajectory p.2 f p.1) := by
  let castInit : InitVec 𝕜 n n T d initMode mode finalMode → (Fin (d + 1) → Fin n → 𝕜) :=
    fun xInit i ↦ castVec (trajDim_square n T d initMode mode finalMode ⟨i.1, by omega⟩) (xInit i)
  let fSq : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜) :=
    fun t y win ↦ castVec (trajDim_square n T d initMode mode finalMode ⟨d + t.1 + 1, by omega⟩)
      (f t (castVec (outDim_square n (mode t)).symm y) (fun j ↦ castVec
        (trajDim_square n T d initMode mode finalMode ⟨d + t.1 - j.1, by omega⟩).symm (win j)))
  let castTraj : (Fin (T + d + 1) → Fin n → 𝕜) → TrajVec 𝕜 n n T d initMode mode finalMode :=
    fun x i ↦ castVec (trajDim_square n T d initMode mode finalMode i).symm (x i)
  have hcastInit : Measurable castInit :=
    measurable_pi_iff.mpr fun i ↦ (measurable_castVec _).comp (measurable_pi_apply i)
  have hfSq : ∀ t : Fin T, Measurable (Function.uncurry (fSq t)) := fun t ↦
    (measurable_castVec _).comp ((hf t).comp (((measurable_castVec _).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun j ↦ (measurable_castVec _).comp
        ((measurable_pi_apply j).comp measurable_snd))))
  have hcastTraj : Measurable castTraj :=
    measurable_pi_iff.mpr fun i ↦ (measurable_castVec _).comp (measurable_pi_apply i)
  have hsq_meas : Measurable (fun p : (Fin (d + 1) → Fin n → 𝕜) ×
      GaussStepVecs 𝕜 n n (2 * T) (goeStepMode T) ↦ hdSymmGaussTrajectorySq hT c fSq p.1 p.2) := by
    simp only [hdSymmGaussTrajectorySq_def, restrictStepVecs_T]
    exact (measurable_symmGaussHDState hT c fSq hfSq T le_rfl).1
  have hdir_meas : Measurable (fun p : (Fin (d + 1) → Fin n → 𝕜) × Matrix (Fin n) (Fin n) 𝕜 ↦
      squareDirectTrajectory mode p.2 fSq p.1) :=
    (measurable_squareDirectTrajectory mode fSq hfSq).comp (measurable_snd.prodMk measurable_fst)
  have hbase := thm_symmGauss_sq hT c mode (ν.map castInit) μ₀ hstar hinv fSq hfSq
  have hL_fun : (fun p : InitVec 𝕜 n n T d initMode mode finalMode ×
        GaussStepVecs 𝕜 n n (2 * T) (goeStepMode T) ↦
        hdSymmGaussTrajectory hT c f p.1 p.2) =
      castTraj ∘ (fun p ↦ hdSymmGaussTrajectorySq hT c fSq p.1 p.2) ∘ Prod.map castInit id := by
    funext ⟨xInit, g⟩; rw [hdSymmGaussTrajectory_def]; rfl
  have hR_fun : (fun p : InitVec 𝕜 n n T d initMode mode finalMode × Matrix (Fin n) (Fin n) 𝕜 ↦
        directTrajectory p.2 f p.1) =
      castTraj ∘ (fun p ↦ squareDirectTrajectory mode p.2 fSq p.1) ∘ Prod.map castInit id := by
    funext ⟨xInit, Q⟩ i
    have heq := directTrajectory_square_eq Q f xInit fSq (castInit xInit)
      (fun _ ↦ rfl) (fun t y win ↦ by simp [fSq]) i
    have heq' := congrArg (castVec (trajDim_square n T d initMode mode finalMode i).symm) heq
    rw [castVec_symm_castVec] at heq'; exact heq'
  rw [hL_fun, hR_fun,
    ← Measure.map_map hcastTraj (hsq_meas.comp (hcastInit.prodMap measurable_id)),
    ← Measure.map_map hcastTraj (hdir_meas.comp (hcastInit.prodMap measurable_id)),
    ← Measure.map_map hsq_meas (hcastInit.prodMap measurable_id),
    ← Measure.map_map hdir_meas (hcastInit.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hcastInit measurable_id,
    ← Measure.map_prod_map _ _ hcastInit measurable_id,
    Measure.map_id, Measure.map_id, hbase]

end SymmGaussianTheorems

end Papers.arxiv_2101_07464
