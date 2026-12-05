module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adem Kaya, "Multigrid as an exact solver",
   arXiv:2101.12005 (v1), https://arxiv.org/abs/2101.12005. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import «Papers».arxiv_2101_12005.TwoGridExactSolver

/-!
# Exact-Solver Iteration-Count Analysis, Dyadic W-Cycle, and Three-Grid V-Cycle

Formalizes the sharp 1-iteration kernel characterization and multi-level iteration-matrix
results for `arXiv:2101.12005v1` (`manuscript.tex`) under standard
Lean axioms:

1. **Iteration-Count Analysis (`manuscript.tex:528` — exact-solver iteration count for
   `(ω₁, ω₂) = (1, 1 / 2)`)**:
   - On `n = 3` (`p = 0`), `R^{TG}(1, 1 / 2) = 0` (`twoGridMatrix_exact_weights_three`).
   - For odd `n = 2p + 3 ≥ 5` (`1 ≤ p`), `R^{TG}(1, 1 / 2) ≠ 0`
     (`twoGridMatrix_exact_weights_ne_zero`, witnessed at `n = 5` by
     `twoGridMatrix_exact_weights_ne_zero_five`), `R^{TG}(1, 1 / 2) *ᵥ e = 0 ↔ e ∈
     symmModeSubmodule p` (`mulVec_twoGridMatrix_exact_weights_symm`,
     `mulVec_twoGridMatrix_exact_weights_eq_zero_iff`), and the antisymmetric mode
     `v₁^h - v_{n-2}^h` lies outside `symmModeSubmodule p` (`not_mem_symmModeSubmodule_antisymm`).
2. **Multi-level iteration matrices (`manuscript.tex:529-531` — dyadic W-cycle vs. three-grid
   V-cycle)**:
   - Recursive dyadic W-cycle `wCycleMatrix L [1, 1 / 2]` equals `twoGridMatrix (dyadicCoarseDim L)
     [1, 1 / 2]` (`wCycleMatrix_exact_weights_eq_twoGridMatrix`), so `(R^W_L(1, 1 / 2))² = 0`
     (`wCycleMatrix_exact_weights_sq_eq_zero`) while `R^W_L(1, 1 / 2) ≠ 0` for `L ≥ 1`
     (`wCycleMatrix_exact_weights_ne_zero`).
   - By contrast, `threeGridVCycleMatrix [1, 1 / 2]` on `n = 9` has eigenvalue `1 / 16` on
     `![5, 2, 1, 0, 1, 2, 5]` (`threeGridVCycleMatrix_exact_weights_eig`), hence `(R^V)^m ≠ 0` for
     all `m` (`threeGridVCycleMatrix_exact_weights_pow_ne_zero`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2101_12005

/-! ### 1. Iteration-Count Analysis and Symmetric Kernel Characterization -/

/-- On `n = 3` (`p = 0`, single interior grid point), `R^{TG}(1, 1 / 2) = 0`, so 1 two-grid
iteration is exact on all vectors. -/
theorem twoGridMatrix_exact_weights_three :
    twoGridMatrix 0 [1, 1 / 2] = 0 := by
  have heig := (twoGridMatrix_exact_weights_sq_eq_zero 0).1 ⟨0, by omega⟩
  have hcomp : compMode 0 ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    Fin.ext (by rw [val_compMode]; omega)
  have hvec : twoGridEigenvector 0 [1, 1 / 2] ⟨0, by omega⟩ =
      (2 : ℝ) • fineSineMode 0 ⟨0, by omega⟩ := by
    rw [twoGridEigenvector_def]
    simp only [le_rfl, ↓reduceIte, twoGridCoeffOne_eq_one, one_smul, hcomp, two_smul]
  rw [hvec, Matrix.mulVec_smul, smul_eq_zero] at heig
  have hmul := heig.resolve_left two_ne_zero
  have hmode0 : fineSineMode 0 ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
    rw [fineSineMode_apply]
    have harg : ((((0 + 1) * (0 + 1) : ℕ) : ℝ) * Real.pi / ((2 * 0 + 1 : ℕ) + 1)) =
        Real.pi / 2 := by push_cast; ring
    rw [harg, Real.sin_pi_div_two]
  have hentry : twoGridMatrix 0 [1, 1 / 2] ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
    have h0 := congrFun hmul ⟨0, by omega⟩
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one] at h0
    have hidx : (0 : Fin (2 * 0 + 1)) = ⟨0, by omega⟩ := rfl
    rwa [hidx, hmode0, mul_one, Pi.zero_apply] at h0
  ext i j; fin_cases i; fin_cases j; exact hentry

private noncomputable def exactTwoGridLowCoeff (p : ℕ) (k : Fin p) : ℝ :=
  let kf : Fin (2 * p + 1) := ⟨k.1, by omega⟩
  2 * Real.sin (modeAngle p kf) ^ 2 * Real.cos (modeAngle p kf) ^ 2 *
    fineEig p kf * weightedJacobiSmootherEig p [1, 1 / 2] kf / coarseEig p k

private lemma mulVec_twoGridMatrix_exact_weights_low (p : ℕ) (k : Fin p) :
    let kf : Fin (2 * p + 1) := ⟨k.1, by omega⟩
    twoGridMatrix p [1, 1 / 2] *ᵥ fineSineMode p kf =
      exactTwoGridLowCoeff p k • (fineSineMode p kf + fineSineMode p (compMode p kf)) := by
  intro kf
  have hpair := mulVec_twoGridMatrix_coupled_pair p [1, 1 / 2] k 0
  simp only [zero_smul, add_zero, zero_mul] at hpair
  change twoGridMatrix p [1, 1 / 2] *ᵥ fineSineMode p kf = _ at hpair
  rw [hpair, exactTwoGridLowCoeff]
  have hce : coarseEig p k ≠ 0 := ne_of_gt (coarseEig_pos p k)
  have hce_expand : coarseEig p k =
      2 * fineEig p kf * Real.cos (modeAngle p kf) ^ 4 +
        2 * fineEig p (compMode p kf) * Real.sin (modeAngle p kf) ^ 4 := by rw [coarseEig_def]
  have heq_coeff :
      weightedJacobiSmootherEig p [1, 1 / 2] kf -
          2 * Real.cos (modeAngle p kf) ^ 4 * fineEig p kf *
            weightedJacobiSmootherEig p [1, 1 / 2] kf / coarseEig p k =
        2 * Real.sin (modeAngle p kf) ^ 2 * Real.cos (modeAngle p kf) ^ 2 *
          fineEig p kf * weightedJacobiSmootherEig p [1, 1 / 2] kf / coarseEig p k := by
    rw [hce_expand]
    have hden : 2 * fineEig p kf * Real.cos (modeAngle p kf) ^ 4 +
        2 * fineEig p (compMode p kf) * Real.sin (modeAngle p kf) ^ 4 ≠ 0 := by
      rw [← hce_expand]; exact hce
    have hrel_eig : fineEig p (compMode p kf) * Real.sin (modeAngle p kf) ^ 2 =
        fineEig p kf * Real.cos (modeAngle p kf) ^ 2 := by
      rw [fineEig_eq_four_div_sq_mul_sin_sq, fineEig_eq_four_div_sq_mul_sin_sq,
        sin_modeAngle_compMode]; ring
    rw [sub_div' hden, div_eq_div_iff hden hden]
    linear_combination
      2 * (2 * fineEig p kf * Real.cos (modeAngle p kf) ^ 4 +
        2 * fineEig p (compMode p kf) * Real.sin (modeAngle p kf) ^ 4) *
      weightedJacobiSmootherEig p [1, 1 / 2] kf * Real.sin (modeAngle p kf) ^ 2 * hrel_eig
  simp only [zero_add]; rw [heq_coeff, ← smul_add]

private lemma exactTwoGridLowCoeff_pos (p : ℕ) (k : Fin p) :
    0 < exactTwoGridLowCoeff p k := by
  let kf : Fin (2 * p + 1) := ⟨k.1, by omega⟩
  have hang_pos : 0 < modeAngle p kf := by rw [modeAngle_def]; positivity
  have hang_lt_quarter : modeAngle p kf < Real.pi / 4 := by
    rw [modeAngle_def, div_lt_div_iff₀ (by positivity) four_pos]
    have hk_le : (k.1 : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast k.isLt
    have hkf_val : (kf.1 : ℝ) = (k.1 : ℝ) := rfl
    rw [hkf_val]; push_cast; nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (modeAngle p kf) :=
    Real.sin_pos_of_pos_of_lt_pi hang_pos (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos (modeAngle p kf) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos2_pos : 0 < 1 - 2 * Real.sin (modeAngle p kf) ^ 2 := by
    have hid : 1 - 2 * Real.sin (modeAngle p kf) ^ 2 = Real.cos (2 * modeAngle p kf) := by
      rw [Real.cos_two_mul, Real.cos_sq']; ring
    rw [hid]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hfac2_pos : 0 < 1 - 2 * (1 / 2 : ℝ) * Real.sin (modeAngle p kf) ^ 2 := by
    have hsin_le := Real.sin_le_one (modeAngle p kf); nlinarith
  have hsmoother_pos : 0 < weightedJacobiSmootherEig p [1, 1 / 2] kf := by
    simp only [weightedJacobiSmootherEig_cons, weightedJacobiSmootherEig_nil, mul_one,
      weightedJacobiStepEig_def]
    exact mul_pos hcos2_pos hfac2_pos
  have hfe := fineEig_pos p kf; have hce := coarseEig_pos p k
  rw [exactTwoGridLowCoeff]; positivity

private lemma fineSineMode_at_zero_pos (p : ℕ) (k : Fin (2 * p + 1)) :
    0 < fineSineMode p k ⟨0, by omega⟩ := by
  rw [fineSineMode_apply]
  have hpos :
      0 < (((0 + 1) * (k.1 + 1) : ℕ) : ℝ) * Real.pi / ((2 * p + 1 : ℕ) + 1) := by positivity
  have hlt :
      (((0 + 1) * (k.1 + 1) : ℕ) : ℝ) * Real.pi / ((2 * p + 1 : ℕ) + 1) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    have hk : ((0 + 1) * (k.1 + 1) : ℝ) < ((2 * p + 1 : ℕ) + 1 : ℝ) := by
      exact_mod_cast (by omega : (0 + 1) * (k.1 + 1) < (2 * p + 1) + 1)
    push_cast at hk ⊢; nlinarith [Real.pi_pos]
  exact Real.sin_pos_of_pos_of_lt_pi hpos hlt

/-- **Iteration-count analysis (`manuscript.tex:528`)**: for every odd grid size `n = 2p + 3 ≥ 5`
(`1 ≤ p`), the two-grid iteration matrix `R^{TG}(1, 1 / 2)` is nonzero (defective with `2 × 2`
nilpotent Jordan blocks), so 1 iteration is NOT exact on all vectors. -/
theorem twoGridMatrix_exact_weights_ne_zero (p : ℕ) (hp : 1 ≤ p) :
    twoGridMatrix p [1, 1 / 2] ≠ 0 := by
  intro hzero
  let k₀ : Fin p := ⟨0, by omega⟩
  let kf : Fin (2 * p + 1) := ⟨0, by omega⟩
  have h0 := congrFun (mulVec_twoGridMatrix_exact_weights_low p k₀) ⟨0, by omega⟩
  rw [hzero, Matrix.zero_mulVec, Pi.zero_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h0
  have h0' : (0 : ℝ) = exactTwoGridLowCoeff p k₀ *
      (fineSineMode p kf ⟨0, by omega⟩ + fineSineMode p (compMode p kf) ⟨0, by omega⟩) := h0
  have hcoeff := exactTwoGridLowCoeff_pos p k₀
  have h1 := fineSineMode_at_zero_pos p kf
  have h2 := fineSineMode_at_zero_pos p (compMode p kf)
  have hpos : 0 < exactTwoGridLowCoeff p k₀ *
      (fineSineMode p kf ⟨0, by omega⟩ + fineSineMode p (compMode p kf) ⟨0, by omega⟩) := by
    positivity
  linarith

/-- Concrete `n = 5` (`p = 1`) witness refuting 1-iteration exactness of `R^{TG}(1, 1 / 2)`. -/
theorem twoGridMatrix_exact_weights_ne_zero_five :
    twoGridMatrix 1 [1, 1 / 2] ≠ 0 :=
  twoGridMatrix_exact_weights_ne_zero 1 le_rfl

/-- Symmetric mode subspace `span {v_k^h + v_{n-1-k}^h : 0 ≤ k ≤ p}` on which `R^{TG}(1, 1 / 2)`
is exact in a single iteration. -/
noncomputable def symmModeSubmodule (p : ℕ) : Submodule ℝ (Fin (2 * p + 1) → ℝ) :=
  Submodule.span ℝ
    (Set.range fun k : {k : Fin (2 * p + 1) // k.1 ≤ p} ↦
      fineSineMode p k.1 + fineSineMode p (compMode p k.1))

/-- Definitional unfolding of `symmModeSubmodule`. -/
theorem symmModeSubmodule_def (p : ℕ) :
    symmModeSubmodule p =
      Submodule.span ℝ
        (Set.range fun k : {k : Fin (2 * p + 1) // k.1 ≤ p} ↦
          fineSineMode p k.1 + fineSineMode p (compMode p k.1)) := by rfl

/-- `R^{TG}(1, 1 / 2)` annihilates every vector in `symmModeSubmodule p` in 1 iteration. -/
theorem mulVec_twoGridMatrix_exact_weights_symm (p : ℕ) (e : Fin (2 * p + 1) → ℝ)
    (he : e ∈ symmModeSubmodule p) :
    twoGridMatrix p [1, 1 / 2] *ᵥ e = 0 := by
  rw [symmModeSubmodule_def] at he
  refine Submodule.span_induction ?_ (Matrix.mulVec_zero _)
    (fun x y _ _ hx hy ↦ by rw [Matrix.mulVec_add, hx, hy, add_zero])
    (fun a x _ hx ↦ by rw [Matrix.mulVec_smul, hx, smul_zero]) he
  rintro x ⟨⟨k, hk⟩, rfl⟩
  have heig := (twoGridMatrix_exact_weights_sq_eq_zero p).1 k
  rw [twoGridEigenvector_def] at heig
  simp only [hk, ↓reduceIte, twoGridCoeffOne_eq_one, one_smul] at heig
  exact heig

private lemma fineSineMode_expansion (p : ℕ) (e : Fin (2 * p + 1) → ℝ) :
    e = ∑ k : Fin (2 * p + 1),
      ((2 / (((2 * p + 1 : ℕ) : ℝ) + 1)) * dotProduct (fineSineMode p k) e) •
        fineSineMode p k := by
  let m := 2 * p + 1
  ext r; rw [Finset.sum_apply]
  change e r = ∑ k : Fin m,
      (((2 / ((m : ℝ) + 1)) * dotProduct (fineSineMode p k) e) • fineSineMode p k) r
  have hterm : ∀ k : Fin m,
      (((2 / ((m : ℝ) + 1)) * dotProduct (fineSineMode p k) e) • fineSineMode p k) r =
        ∑ j : Fin m, e j * (Matrix.dstOneMatrix m r k * Matrix.dstOneMatrix m k j) := fun k ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcomm : Matrix.discreteSineMode m k j = Matrix.discreteSineMode m j k := by
      simp only [Matrix.discreteSineMode_apply, mul_comm (k.1 + 1)]
    have hsq : Real.sqrt (2 / ((m : ℝ) + 1)) * Real.sqrt (2 / ((m : ℝ) + 1)) =
        2 / ((m : ℝ) + 1) := Real.mul_self_sqrt (by positivity)
    simp only [Matrix.dstOneMatrix_apply, fineSineMode_def]
    calc (2 / ((m : ℝ) + 1)) * (Matrix.discreteSineMode m k j * e j) *
            Matrix.discreteSineMode m k r
        = e j * ((Real.sqrt (2 / ((m : ℝ) + 1)) * Real.sqrt (2 / ((m : ℝ) + 1))) *
            (Matrix.discreteSineMode m k r * Matrix.discreteSineMode m k j)) := by
            rw [hsq]; ring
      _ = e j * (Real.sqrt (2 / ((m : ℝ) + 1)) * Matrix.discreteSineMode m k r *
            (Real.sqrt (2 / ((m : ℝ) + 1)) * Matrix.discreteSineMode m j k)) := by
            rw [hcomm]; ring
  simp_rw [hterm]; rw [Finset.sum_comm]
  have hinner : ∀ j : Fin m,
      (∑ k : Fin m, e j * (Matrix.dstOneMatrix m r k * Matrix.dstOneMatrix m k j)) =
        e j * (if r = j then 1 else 0) := fun j ↦ by
    rw [← Finset.mul_sum]
    have hmul := congrFun (congrFun (Matrix.dstOneMatrix_mul_self m) r) j
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul; rw [hmul]
  simp_rw [hinner, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma fin_val_ne {n : ℕ} {a b : Fin n} (h : a.1 ≠ b.1) : a ≠ b :=
  fun hab ↦ h (congrArg Fin.val hab)

/-- **Sharp 1-iteration kernel characterization**: `R^{TG}(1, 1 / 2) e = 0` if and only if
`e ∈ symmModeSubmodule p`. -/
theorem mulVec_twoGridMatrix_exact_weights_eq_zero_iff (p : ℕ) (e : Fin (2 * p + 1) → ℝ) :
    twoGridMatrix p [1, 1 / 2] *ᵥ e = 0 ↔ e ∈ symmModeSubmodule p := by
  refine ⟨fun he ↦ ?_, mulVec_twoGridMatrix_exact_weights_symm p e⟩
  let α : Fin (2 * p + 1) → ℝ := fun k ↦
    (2 / (((2 * p + 1 : ℕ) : ℝ) + 1)) * dotProduct (fineSineMode p k) e
  have hsymm_pair : ∀ k : Fin (2 * p + 1),
      twoGridMatrix p [1, 1 / 2] *ᵥ (fineSineMode p k + fineSineMode p (compMode p k)) = 0 := by
    intro k
    have heig := (twoGridMatrix_exact_weights_sq_eq_zero p).1 k
    rw [twoGridEigenvector_def] at heig
    split_ifs at heig with hk
    · rwa [twoGridCoeffOne_eq_one, one_smul] at heig
    · rw [(smootherEig_exact_weights_compMode_ne_zero p k (by omega)).2, one_smul] at heig
      exact heig
  have hmul_lt : ∀ (k : Fin (2 * p + 1)) (hk : k.1 < p),
      twoGridMatrix p [1, 1 / 2] *ᵥ fineSineMode p k =
        exactTwoGridLowCoeff p ⟨k.1, hk⟩ •
          (fineSineMode p k + fineSineMode p (compMode p k)) :=
    fun k hk ↦ mulVec_twoGridMatrix_exact_weights_low p ⟨k.1, hk⟩
  have hmul_mid : twoGridMatrix p [1, 1 / 2] *ᵥ fineSineMode p ⟨p, by omega⟩ = 0 := by
    have hcomp : compMode p ⟨p, by omega⟩ = ⟨p, by omega⟩ := by
      have hp_val : (⟨p, by omega⟩ : Fin (2 * p + 1)).1 = p := rfl
      exact Fin.ext (by rw [val_compMode, hp_val]; omega)
    have hpair := hsymm_pair ⟨p, by omega⟩
    rw [hcomp, ← two_smul ℝ, Matrix.mulVec_smul, smul_eq_zero] at hpair
    exact hpair.resolve_left two_ne_zero
  have hmul_gt : ∀ (k : Fin (2 * p + 1)) (hk : p < k.1),
      twoGridMatrix p [1, 1 / 2] *ᵥ fineSineMode p k =
        (-exactTwoGridLowCoeff p ⟨2 * p - k.1, by omega⟩) •
          (fineSineMode p (compMode p k) + fineSineMode p k) := by
    intro k hk
    have hadd : twoGridMatrix p [1, 1 / 2] *ᵥ fineSineMode p (compMode p k) +
        twoGridMatrix p [1, 1 / 2] *ᵥ fineSineMode p k = 0 := by
      rw [← Matrix.mulVec_add]; have hs := hsymm_pair (compMode p k); rwa [compMode_compMode] at hs
    have hlow := mulVec_twoGridMatrix_exact_weights_low p ⟨2 * p - k.1, by omega⟩
    dsimp only at hlow
    have hcomp_eq : (⟨2 * p - k.1, by omega⟩ : Fin (2 * p + 1)) = compMode p k :=
      Fin.ext (by rw [val_compMode])
    rw [hcomp_eq, compMode_compMode] at hlow
    rw [eq_neg_of_add_eq_zero_right hadd, hlow, neg_smul]
  have hα_symm : ∀ k : Fin (2 * p + 1), α (compMode p k) = α k := by
    have hlow_eq : ∀ k₀ : Fin p, α (compMode p ⟨k₀.1, by omega⟩) = α ⟨k₀.1, by omega⟩ := by
      intro k₀
      let kf₀ : Fin (2 * p + 1) := ⟨k₀.1, by omega⟩
      have hkf₀_val : kf₀.1 = k₀.1 := rfl
      have hdot : dotProduct (fineSineMode p kf₀) (twoGridMatrix p [1, 1 / 2] *ᵥ e) = 0 := by
        rw [he, dotProduct_zero]
      conv_lhs at hdot => rw [fineSineMode_expansion p e]
      change dotProduct (fineSineMode p kf₀)
        (twoGridMatrix p [1, 1 / 2] *ᵥ ∑ k : Fin (2 * p + 1), α k • fineSineMode p k) = 0 at hdot
      rw [Matrix.mulVec_sum, dotProduct_sum] at hdot
      have hterm : ∀ k : Fin (2 * p + 1),
          dotProduct (fineSineMode p kf₀) (twoGridMatrix p [1, 1 / 2] *ᵥ (α k • fineSineMode p k)) =
          (if k = kf₀ then
            α kf₀ * exactTwoGridLowCoeff p k₀ * ((((2 * p + 1 : ℕ) : ℝ) + 1) / 2) else 0) +
          (if k = compMode p kf₀ then
            -(α (compMode p kf₀) * exactTwoGridLowCoeff p k₀ *
              ((((2 * p + 1 : ℕ) : ℝ) + 1) / 2)) else 0) := fun k ↦ by
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
        rcases lt_trichotomy k.1 p with hk | hkp | hk
        · rw [hmul_lt k hk]
          have hne_c : kf₀ ≠ compMode p k :=
            fin_val_ne (by rw [val_compMode, hkf₀_val]; omega)
          simp only [fineSineMode_def, dotProduct_smul, dotProduct_add, smul_eq_mul]
          rw [Matrix.dotProduct_discreteSineMode_eq_zero hne_c, add_zero]
          by_cases hkk₀ : k = kf₀
          · subst hkk₀
            have hne_self : kf₀ ≠ compMode p kf₀ :=
              fin_val_ne (by rw [val_compMode, hkf₀_val]; omega)
            have hk_idx : (⟨kf₀.1, hk⟩ : Fin p) = k₀ := Fin.ext rfl
            rw [Matrix.dotProduct_discreteSineMode_self, hk_idx,
              ite_eq_right_iff.mpr (fun h ↦ False.elim (hne_self h))]
            simp only [↓reduceIte, add_zero]; ring
          · have hne_c2 : k ≠ compMode p kf₀ :=
              fin_val_ne (by rw [val_compMode, hkf₀_val]; omega)
            rw [Matrix.dotProduct_discreteSineMode_eq_zero (Ne.symm hkk₀), mul_zero, mul_zero,
              ite_eq_right_iff.mpr (fun h ↦ False.elim (hkk₀ h)),
              ite_eq_right_iff.mpr (fun h ↦ False.elim (hne_c2 h)), add_zero]
        · have hk_eq : k = ⟨p, by omega⟩ := Fin.ext hkp
          have hne1 : k ≠ kf₀ := fin_val_ne (by rw [hkp, hkf₀_val]; omega)
          have hne2 : k ≠ compMode p kf₀ :=
            fin_val_ne (by rw [hkp, val_compMode, hkf₀_val]; omega)
          rw [hk_eq, hmul_mid, dotProduct_zero, mul_zero, ← hk_eq,
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hne1 h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hne2 h)), add_zero]
        · rw [hmul_gt k hk]
          have hne_k : kf₀ ≠ k := fin_val_ne (by rw [hkf₀_val]; omega)
          simp only [fineSineMode_def, dotProduct_smul, dotProduct_add, smul_eq_mul]
          rw [Matrix.dotProduct_discreteSineMode_eq_zero hne_k, add_zero]
          by_cases hkc : k = compMode p kf₀
          · subst hkc
            have hne_self : compMode p kf₀ ≠ kf₀ :=
              fin_val_ne (by rw [val_compMode, hkf₀_val]; omega)
            have hk_idx : (⟨2 * p - (compMode p kf₀).1, by omega⟩ : Fin p) = k₀ :=
              Fin.ext (by dsimp only; rw [val_compMode, hkf₀_val]; omega)
            rw [compMode_compMode, Matrix.dotProduct_discreteSineMode_self, hk_idx,
              ite_eq_right_iff.mpr (fun h ↦ False.elim (hne_self h))]
            simp only [↓reduceIte, zero_add]; ring
          · have hne_c : kf₀ ≠ compMode p k := by
              intro h; apply hkc; rw [h, compMode_compMode]
            rw [Matrix.dotProduct_discreteSineMode_eq_zero hne_c, mul_zero, mul_zero,
              ite_eq_right_iff.mpr (fun h ↦ False.elim (Ne.symm hne_k h)),
              ite_eq_right_iff.mpr (fun h ↦ False.elim (hkc h)), add_zero]
      rw [Finset.sum_congr rfl (fun k _ ↦ hterm k), Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq'] at hdot
      simp only [Finset.mem_univ, ↓reduceIte] at hdot
      have hpos1 := exactTwoGridLowCoeff_pos p k₀
      have hpos2 : (0 : ℝ) < (((2 * p + 1 : ℕ) : ℝ) + 1) / 2 := by positivity
      have hdiff : (α kf₀ - α (compMode p kf₀)) *
          (exactTwoGridLowCoeff p k₀ * ((((2 * p + 1 : ℕ) : ℝ) + 1) / 2)) = 0 := by linarith
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · exact (sub_eq_zero.mp h1).symm
      · have : 0 < exactTwoGridLowCoeff p k₀ * ((((2 * p + 1 : ℕ) : ℝ) + 1) / 2) := by positivity
        linarith
    intro k
    rcases lt_trichotomy k.1 p with hk | hkp | hk
    · exact hlow_eq ⟨k.1, hk⟩
    · have hk_eq : k = ⟨p, by omega⟩ := Fin.ext hkp
      have hcomp : compMode p ⟨p, by omega⟩ = ⟨p, by omega⟩ := by
        have hp_val : (⟨p, by omega⟩ : Fin (2 * p + 1)).1 = p := rfl
        exact Fin.ext (by rw [val_compMode, hp_val]; omega)
      rw [hk_eq, hcomp]
    · have hk_lt : (compMode p k).1 < p := by rw [val_compMode]; omega
      have h := hlow_eq ⟨(compMode p k).1, hk_lt⟩
      have hkc : (⟨(compMode p k).1, by omega⟩ : Fin (2 * p + 1)) = compMode p k := Fin.ext rfl
      rw [hkc, compMode_compMode] at h; exact h.symm
  have he_symm_sum : e = ∑ k : Fin (2 * p + 1),
      (α k / 2) • (fineSineMode p k + fineSineMode p (compMode p k)) := by
    have hcomp_sum : (∑ k : Fin (2 * p + 1), α k • fineSineMode p (compMode p k)) = e := by
      have ha : (∑ k : Fin (2 * p + 1), α k • fineSineMode p (compMode p k)) =
          ∑ k : Fin (2 * p + 1), α (compMode p k) • fineSineMode p (compMode p k) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hα_symm k]
      have hb : (∑ k : Fin (2 * p + 1), α (compMode p k) • fineSineMode p (compMode p k)) =
          ∑ k : Fin (2 * p + 1), α k • fineSineMode p k :=
        Equiv.sum_comp ⟨compMode p, compMode p, compMode_compMode p, compMode_compMode p⟩
          (fun k ↦ α k • fineSineMode p k)
      rw [ha, hb, ← fineSineMode_expansion p e]
    have hsum2 : (∑ k : Fin (2 * p + 1), α k • fineSineMode p k) +
        (∑ k : Fin (2 * p + 1), α k • fineSineMode p (compMode p k)) = (2 : ℝ) • e := by
      rw [← fineSineMode_expansion p e, hcomp_sum, two_smul]
    rw [← Finset.sum_add_distrib] at hsum2
    have hterm_eq : ∀ k : Fin (2 * p + 1),
        α k • fineSineMode p k + α k • fineSineMode p (compMode p k) =
          (2 : ℝ) • ((α k / 2) • (fineSineMode p k + fineSineMode p (compMode p k))) := by
      intro k; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [hterm_eq, ← Finset.smul_sum] at hsum2
    exact smul_right_injective (Fin (2 * p + 1) → ℝ) two_ne_zero hsum2.symm
  rw [he_symm_sum, symmModeSubmodule_def]
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
  by_cases hk : k.1 ≤ p
  · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
  · have hkc : (compMode p k).1 ≤ p := by rw [val_compMode]; omega
    refine Submodule.subset_span ⟨⟨compMode p k, hkc⟩, ?_⟩
    dsimp only; rw [compMode_compMode]; exact add_comm _ _

/-- For every odd `n = 2p + 3 ≥ 5` (`1 ≤ p`), the antisymmetric mode `v₁^h - v_{n-2}^h`
does not belong to `symmModeSubmodule p` and is not annihilated in 1 iteration of
`R^{TG}(1, 1 / 2)`. -/
theorem not_mem_symmModeSubmodule_antisymm (p : ℕ) (hp : 1 ≤ p) :
    fineSineMode p ⟨0, by omega⟩ - fineSineMode p (compMode p ⟨0, by omega⟩) ∉
      symmModeSubmodule p := by
  rw [← mulVec_twoGridMatrix_exact_weights_eq_zero_iff]
  intro hzero
  let k₀ : Fin p := ⟨0, by omega⟩
  let kf : Fin (2 * p + 1) := ⟨0, by omega⟩
  have hsymm :
      twoGridMatrix p [1, 1 / 2] *ᵥ (fineSineMode p kf + fineSineMode p (compMode p kf)) = 0 := by
    have heig := (twoGridMatrix_exact_weights_sq_eq_zero p).1 kf
    rw [twoGridEigenvector_def] at heig
    have h0le : kf.1 ≤ p := Nat.zero_le p
    simp only [h0le, ↓reduceIte, twoGridCoeffOne_eq_one, one_smul] at heig
    exact heig
  have hlow := mulVec_twoGridMatrix_exact_weights_low p k₀
  dsimp only at hlow
  have hhigh :
      twoGridMatrix p [1, 1 / 2] *ᵥ fineSineMode p (compMode p kf) =
        -(twoGridMatrix p [1, 1 / 2] *ᵥ fineSineMode p kf) := by
    rw [Matrix.mulVec_add] at hsymm
    exact eq_neg_of_add_eq_zero_right hsymm
  rw [Matrix.mulVec_sub, hhigh, sub_neg_eq_add, hlow, ← two_smul ℝ, smul_smul] at hzero
  have h0 := congrFun hzero ⟨0, by omega⟩
  rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.zero_apply] at h0
  have hcoeff := exactTwoGridLowCoeff_pos p k₀
  have h1 := fineSineMode_at_zero_pos p kf
  have h2 := fineSineMode_at_zero_pos p (compMode p kf)
  have hpos : 0 < (2 * exactTwoGridLowCoeff p k₀) *
      (fineSineMode p kf ⟨0, by omega⟩ + fineSineMode p (compMode p kf) ⟨0, by omega⟩) := by
    positivity
  linarith

/-! ### 2. Multi-Level Dyadic W-Cycle vs. Three-Grid V-Cycle -/

/-- Coarse grid dimension `2^L - 1` at dyadic level `L` (so fine dimension is `2^{L+1} - 1`,
corresponding to `n = 2^{L+1} + 1` grid points). -/
@[expose] def dyadicCoarseDim (L : ℕ) : ℕ := 2 ^ L - 1

/-- Definitional unfolding of `dyadicCoarseDim`. -/
theorem dyadicCoarseDim_def (L : ℕ) : dyadicCoarseDim L = 2 ^ L - 1 := by rfl

/-- Dimension recurrence `2 * dyadicCoarseDim L + 1 = dyadicCoarseDim (L + 1)`. -/
theorem dyadicCoarseDim_succ (L : ℕ) :
    2 * dyadicCoarseDim L + 1 = dyadicCoarseDim (L + 1) := by
  rw [dyadicCoarseDim_def, dyadicCoarseDim_def]
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h2 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ']
  omega

/-- Dyadic W-cycle iteration matrix `R^W_L` with 2 recursive coarse-grid calls at each level
(`L = 0` gives the 3-point two-grid operator `twoGridMatrix 0 ωs`). -/
noncomputable def wCycleMatrix :
    (L : ℕ) → List ℝ →
      Matrix (Fin (2 * dyadicCoarseDim L + 1)) (Fin (2 * dyadicCoarseDim L + 1)) ℝ
  | 0, ωs => twoGridMatrix (dyadicCoarseDim 0) ωs
  | L + 1, ωs =>
    let p' := dyadicCoarseDim (L + 1)
    let e : Fin (2 * dyadicCoarseDim L + 1) ≃ Fin p' := finCongr (dyadicCoarseDim_succ L)
    twoGridMatrix p' ωs +
      prolongation1D p' * Matrix.reindex e e (wCycleMatrix L ωs ^ 2) *
        (coarseStiffness p')⁻¹ * restriction1D p' * fineStiffness p' *
        weightedJacobiSmoother p' ωs

/-- Definitional unfolding of `wCycleMatrix` at level `0`. -/
@[simp]
theorem wCycleMatrix_zero (ωs : List ℝ) :
    wCycleMatrix 0 ωs = twoGridMatrix (dyadicCoarseDim 0) ωs := by rfl

/-- Definitional unfolding of `wCycleMatrix` at level `L + 1`. -/
theorem wCycleMatrix_succ (L : ℕ) (ωs : List ℝ) :
    wCycleMatrix (L + 1) ωs =
      let p' := dyadicCoarseDim (L + 1)
      let e : Fin (2 * dyadicCoarseDim L + 1) ≃ Fin p' := finCongr (dyadicCoarseDim_succ L)
      twoGridMatrix p' ωs +
        prolongation1D p' * Matrix.reindex e e (wCycleMatrix L ωs ^ 2) *
          (coarseStiffness p')⁻¹ * restriction1D p' * fineStiffness p' *
          weightedJacobiSmoother p' ωs := by rfl

/-- For `(ω₁, ω₂) = (1, 1 / 2)`, the dyadic W-cycle iteration matrix equals the two-grid
iteration matrix at every level `L`. -/
theorem wCycleMatrix_exact_weights_eq_twoGridMatrix (L : ℕ) :
    wCycleMatrix L [1, 1 / 2] = twoGridMatrix (dyadicCoarseDim L) [1, 1 / 2] := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [wCycleMatrix_succ]; dsimp only
    rw [ih, (twoGridMatrix_exact_weights_sq_eq_zero (dyadicCoarseDim L)).2]
    have hzero :
        Matrix.reindex (finCongr (dyadicCoarseDim_succ L)) (finCongr (dyadicCoarseDim_succ L))
          (0 : Matrix (Fin (2 * dyadicCoarseDim L + 1))
            (Fin (2 * dyadicCoarseDim L + 1)) ℝ) = 0 := by ext i j; simp
    rw [hzero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul,
      Matrix.zero_mul, add_zero]

/-- The dyadic W-cycle with `(ω₁, ω₂) = (1, 1 / 2)` is an exact solver in 2 iterations at
every dyadic grid level `L` (`n = 2^{L+1} + 1`). -/
theorem wCycleMatrix_exact_weights_sq_eq_zero (L : ℕ) :
    wCycleMatrix L [1, 1 / 2] ^ 2 = 0 := by
  rw [wCycleMatrix_exact_weights_eq_twoGridMatrix,
    (twoGridMatrix_exact_weights_sq_eq_zero (dyadicCoarseDim L)).2]

/-- For `L ≥ 1` (`n = 2^{L+1} + 1 ≥ 5`), 1 dyadic W-cycle iteration with `(1, 1 / 2)` is not
exact on all vectors (`R^W_L(1, 1 / 2) ≠ 0`). -/
theorem wCycleMatrix_exact_weights_ne_zero (L : ℕ) (hL : 1 ≤ L) :
    wCycleMatrix L [1, 1 / 2] ≠ 0 := by
  rw [wCycleMatrix_exact_weights_eq_twoGridMatrix]
  apply twoGridMatrix_exact_weights_ne_zero
  rw [dyadicCoarseDim_def]
  have hpow : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
  omega

/-- Single-recursive-call 3-grid V-cycle iteration matrix on `n = 9` (`p = 3` fine interior points,
`p = 1` coarse interior points). -/
noncomputable def threeGridVCycleMatrix (ωs : List ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  twoGridMatrix 3 ωs +
    prolongation1D 3 * twoGridMatrix 1 ωs * (coarseStiffness 3)⁻¹ *
      restriction1D 3 * fineStiffness 3 * weightedJacobiSmoother 3 ωs

/-- Definitional unfolding of `threeGridVCycleMatrix`. -/
theorem threeGridVCycleMatrix_def (ωs : List ℝ) :
    threeGridVCycleMatrix ωs =
      twoGridMatrix 3 ωs +
        prolongation1D 3 * twoGridMatrix 1 ωs * (coarseStiffness 3)⁻¹ *
          restriction1D 3 * fineStiffness 3 * weightedJacobiSmoother 3 ωs := by rfl

private lemma weightedJacobiStep_mulVec_eq (p : ℕ) (ω : ℝ) (x : Fin (2 * p + 1) → ℝ) :
    weightedJacobiStep p ω *ᵥ x =
      x - (ω / 2) • (Matrix.poissonTridiag (2 * p + 1) *ᵥ x) := by
  rw [weightedJacobiStep_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    stiffnessDiag_inv_mul_fineStiffness, Matrix.smul_mulVec, smul_smul, mul_one_div]

private lemma coarseStiffness_inv_mulVec_eq {p : ℕ} {rhs sol : Fin p → ℝ}
    (h : coarseStiffness p *ᵥ sol = rhs) :
    (coarseStiffness p)⁻¹ *ᵥ rhs = sol := by
  have hdet : IsUnit (coarseStiffness p).det :=
    (Matrix.isUnit_iff_isUnit_det (coarseStiffness p)).mp (isUnit_coarseStiffness p)
  rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- On `n = 9`, the 3-grid V-cycle with `(ω₁, ω₂) = (1, 1 / 2)` has nonzero eigenvalue `1 / 16`
on `![5, 2, 1, 0, 1, 2, 5]`. -/
theorem threeGridVCycleMatrix_exact_weights_eig :
    threeGridVCycleMatrix [1, 1 / 2] *ᵥ (![5, 2, 1, 0, 1, 2, 5] : Fin 7 → ℝ) =
      (1 / 16 : ℝ) • (![5, 2, 1, 0, 1, 2, 5] : Fin 7 → ℝ) := by
  let v : Fin 7 → ℝ := ![5, 2, 1, 0, 1, 2, 5]
  let u₁ : Fin 7 → ℝ := ![3, 5 / 2, 1, 1 / 2, 1, 5 / 2, 3]
  let u₂ : Fin 7 → ℝ := ![5 / 4, 2, 3 / 2, 1, 3 / 2, 2, 5 / 4]
  let rFine : Fin 7 → ℝ := ![32, 80, 0, -64, 0, 80, 32]
  let rCoarse : Fin 3 → ℝ := ![96, -64, 96]
  let wCoarse : Fin 3 → ℝ := ![2, 1, 2]
  have hu₁ : weightedJacobiStep 3 (1 / 2) *ᵥ v = u₁ := by
    rw [weightedJacobiStep_mulVec_eq]; ext i; fin_cases i <;>
      simp [v, u₁, Matrix.mulVec, dotProduct, Fin.sum_univ_seven,
        Matrix.poissonTridiag_apply] <;> norm_num
  have hu₂ : weightedJacobiSmoother 3 [1, 1 / 2] *ᵥ v = u₂ := by
    rw [weightedJacobiSmoother_cons, weightedJacobiSmoother_cons, weightedJacobiSmoother_nil,
      Matrix.mul_one, ← Matrix.mulVec_mulVec, hu₁, weightedJacobiStep_mulVec_eq]
    ext i; fin_cases i <;> simp [u₁, u₂, Matrix.mulVec, dotProduct, Fin.sum_univ_seven,
      Matrix.poissonTridiag_apply] <;> norm_num
  have hrFine : fineStiffness 3 *ᵥ u₂ = rFine := by
    rw [fineStiffness_def, Matrix.dirichletLaplacian1D_def, gridSpacing_def, Matrix.smul_mulVec]
    ext i; fin_cases i <;> simp [u₂, rFine, Matrix.mulVec, dotProduct, Fin.sum_univ_seven,
      Matrix.poissonTridiag_apply] <;> norm_num
  have hrCoarse : restriction1D 3 *ᵥ rFine = rCoarse := by
    ext i; fin_cases i <;>
      simp [rFine, rCoarse, Matrix.mulVec, dotProduct, Fin.sum_univ_seven] <;> norm_num
  have hwCoarse : (coarseStiffness 3)⁻¹ *ᵥ rCoarse = wCoarse := by
    refine coarseStiffness_inv_mulVec_eq ?_
    rw [coarseStiffness_eq_two_smul_dirichletLaplacian1D 3, Matrix.dirichletLaplacian1D_def,
      coarseGridSpacing_def, gridSpacing_def, Matrix.smul_mulVec, Matrix.smul_mulVec, smul_smul]
    ext i; fin_cases i <;> simp [wCoarse, rCoarse, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.poissonTridiag_apply] <;> norm_num
  have hprol3 : prolongation1D 3 *ᵥ wCoarse = (![1, 2, 3 / 2, 1, 3 / 2, 2, 1] : Fin 7 → ℝ) := by
    ext i; fin_cases i <;>
      simp [wCoarse, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have htg3 : twoGridMatrix 3 [1, 1 / 2] *ᵥ v =
      (![1 / 4, 0, 0, 0, 0, 0, 1 / 4] : Fin 7 → ℝ) := by
    rw [twoGridMatrix_def, ← Matrix.mulVec_mulVec, hu₂, Matrix.amgErrorPropagation_def,
      Matrix.amgCoarseCorrection_def, ← coarseStiffness_def, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hrFine, hrCoarse,
      hwCoarse, hprol3]
    ext i; fin_cases i <;> simp [u₂] <;> norm_num
  have htg1 : twoGridMatrix 1 [1, 1 / 2] *ᵥ wCoarse = (![1 / 8, 0, 1 / 8] : Fin 3 → ℝ) := by
    let z₁ : Fin 3 → ℝ := ![5 / 4, 3 / 2, 5 / 4]
    let z : Fin 3 → ℝ := ![3 / 4, 5 / 4, 3 / 4]
    let rz : Fin 3 → ℝ := ![4, 16, 4]
    have hz₁ : weightedJacobiStep 1 (1 / 2) *ᵥ wCoarse = z₁ := by
      rw [weightedJacobiStep_mulVec_eq]; ext i; fin_cases i <;>
        simp [wCoarse, z₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.poissonTridiag_apply] <;> norm_num
    have hz : weightedJacobiSmoother 1 [1, 1 / 2] *ᵥ wCoarse = z := by
      rw [weightedJacobiSmoother_cons, weightedJacobiSmoother_cons, weightedJacobiSmoother_nil,
        Matrix.mul_one, ← Matrix.mulVec_mulVec, hz₁, weightedJacobiStep_mulVec_eq]
      ext i; fin_cases i <;> simp [z₁, z, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.poissonTridiag_apply] <;> norm_num
    have hrz : fineStiffness 1 *ᵥ z = rz := by
      rw [fineStiffness_def, Matrix.dirichletLaplacian1D_def, gridSpacing_def, Matrix.smul_mulVec]
      ext i; fin_cases i <;> simp [z, rz, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.poissonTridiag_apply] <;> norm_num
    have hrc1 : restriction1D 1 *ᵥ rz = (![20] : Fin 1 → ℝ) := by
      ext i; fin_cases i; simp [rz, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
    have hwc1 : (coarseStiffness 1)⁻¹ *ᵥ (![20] : Fin 1 → ℝ) = (![5 / 4] : Fin 1 → ℝ) := by
      refine coarseStiffness_inv_mulVec_eq ?_
      rw [coarseStiffness_eq_two_smul_dirichletLaplacian1D 1, Matrix.dirichletLaplacian1D_def,
        coarseGridSpacing_def, gridSpacing_def, Matrix.smul_mulVec, Matrix.smul_mulVec, smul_smul]
      ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, Matrix.poissonTridiag_apply]; norm_num
    have hprol1 : prolongation1D 1 *ᵥ (![5 / 4] : Fin 1 → ℝ) =
        (![5 / 8, 5 / 4, 5 / 8] : Fin 3 → ℝ) := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> norm_num
    rw [twoGridMatrix_def, ← Matrix.mulVec_mulVec, hz, Matrix.amgErrorPropagation_def,
      Matrix.amgCoarseCorrection_def, ← coarseStiffness_def, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hrz, hrc1, hwc1,
      hprol1]
    ext i; fin_cases i <;> simp [z] <;> norm_num
  have hprol_fin : prolongation1D 3 *ᵥ (![1 / 8, 0, 1 / 8] : Fin 3 → ℝ) =
      (![1 / 16, 1 / 8, 1 / 16, 0, 1 / 16, 1 / 8, 1 / 16] : Fin 7 → ℝ) := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  change threeGridVCycleMatrix [1, 1 / 2] *ᵥ v = (1 / 16 : ℝ) • v
  rw [threeGridVCycleMatrix_def, Matrix.add_mulVec, htg3]
  simp only [← Matrix.mulVec_mulVec]
  rw [hu₂, hrFine, hrCoarse, hwCoarse, htg1, hprol_fin]
  ext i; fin_cases i <;> simp [v] <;> norm_num

/-- The 3-grid V-cycle with `(ω₁, ω₂) = (1, 1 / 2)` is NOT nilpotent: `(R^V(1, 1 / 2))^m ≠ 0`
for every `m : ℕ`. -/
theorem threeGridVCycleMatrix_exact_weights_pow_ne_zero (m : ℕ) :
    threeGridVCycleMatrix [1, 1 / 2] ^ m ≠ 0 := by
  let v : Fin 7 → ℝ := ![5, 2, 1, 0, 1, 2, 5]
  have hpow : (threeGridVCycleMatrix [1, 1 / 2] ^ m) *ᵥ v = ((1 / 16 : ℝ) ^ m) • v := by
    induction m with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul]
      change ((1 / 16 : ℝ) ^ r) • (threeGridVCycleMatrix [1, 1 / 2] *ᵥ v) =
        ((1 / 16 : ℝ) ^ (r + 1)) • v
      rw [threeGridVCycleMatrix_exact_weights_eig, smul_smul, ← pow_succ]
  intro hzero
  have h0 := congrFun hpow ⟨0, by omega⟩
  rw [hzero, Matrix.zero_mulVec, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h0
  have hv0 : v ⟨0, by omega⟩ = 5 := rfl
  rw [hv0] at h0
  have hpos : (0 : ℝ) < (1 / 16 : ℝ) ^ m * 5 := by positivity
  linarith

end Papers.arxiv_2101_12005
