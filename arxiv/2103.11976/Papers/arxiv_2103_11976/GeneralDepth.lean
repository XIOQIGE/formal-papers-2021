module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Akshay, D. Rabinovich, E. Campos, J.
   Biamonte, "Parameter Concentration in Quantum Approximate Optimization", arXiv:2103.11976,
   https://arxiv.org/abs/2103.11976, DOI: https://doi.org/10.1103/PhysRevA.104.L010401. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11976.Defs

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.Compact

/-!
# General-Depth QAOA Recurrence, Symmetries, Optima Existence, and BBBV Bound

This module establishes the general-$p$ structural properties of QAOA variational state
preparation (`arXiv:2103.11976`, Sections 3--4): target-state independence, the recursive
amplitude formula `qaoaAmplitude_succ`, $2\pi$- and $\pi$-periodicity, reflection symmetry
`qaoaOverlap_reflect`, compactness-based global existence of optimal parameters
`optimalParamSet_nonempty`, equation `\eqref{objfun}`
(`sInf_qaoaEnergy_eq_one_sub_sSup_qaoaOverlap`), the Grover/BBBV amplitude bound
`norm_scaledAmplitude_le`, and asymptotic saturation of the bound at the leading-order ansatz
`tendsto_scaledAmplitude_leadingAnsatz`.
-/

public section

namespace Papers.arxiv_2103_11976

open Complex Cslib.Quantum Finset Matrix
open scoped BigOperators InnerProductSpace Real

/-! ### Target-state independence, general-`p` recurrence, periodicity, symmetry, and BBBV bound -/

/-- Recursive closed-form amplitude $s_p(n, \theta) = \sqrt{2^n}\, g_p(\theta)$ independent of the
computational basis target state $t$. -/
noncomputable def scaledAmplitude (n : ℕ) : {p : ℕ} → QAOAParams p → ℂ
  | 0, _ => 1
  | 1, θ =>
      Complex.exp (-Complex.I * (n : ℂ) * (θ.beta 0 : ℂ)) +
        ((Real.cos (θ.beta 0) : ℂ) ^ n) * (Complex.exp (-Complex.I * (θ.gamma 0 : ℂ)) - 1)
  | p + 2, θ =>
      let θShift : QAOAParams (p + 1) :=
        { gamma := θ.init.gamma
          beta := Function.update θ.init.beta (Fin.last p)
            (θ.init.beta (Fin.last p) + θ.beta (Fin.last (p + 1))) }
      scaledAmplitude n θShift +
        scaledAmplitude n θ.init *
          ((Real.cos (θ.beta (Fin.last (p + 1))) : ℂ) ^ n) *
          (Complex.exp (-Complex.I * (θ.gamma (Fin.last (p + 1)) : ℂ)) - 1)

theorem scaledAmplitude_zero (n : ℕ) (θ : QAOAParams 0) :
    scaledAmplitude n θ = 1 := by rfl

theorem scaledAmplitude_one (n : ℕ) (θ : QAOAParams 1) :
    scaledAmplitude n θ =
      Complex.exp (-Complex.I * (n : ℂ) * (θ.beta 0 : ℂ)) +
        ((Real.cos (θ.beta 0) : ℂ) ^ n) * (Complex.exp (-Complex.I * (θ.gamma 0 : ℂ)) - 1) := by rfl

theorem scaledAmplitude_succ_succ (n p : ℕ) (θ : QAOAParams (p + 2)) :
    scaledAmplitude n θ =
      scaledAmplitude n
          { gamma := θ.init.gamma
            beta := Function.update θ.init.beta (Fin.last p)
              (θ.init.beta (Fin.last p) + θ.beta (Fin.last (p + 1))) } +
        scaledAmplitude n θ.init *
          ((Real.cos (θ.beta (Fin.last (p + 1))) : ℂ) ^ n) *
          (Complex.exp (-Complex.I * (θ.gamma (Fin.last (p + 1)) : ℂ)) - 1) := by rfl

/-- Shifted state after applying an extra mixer rotation $e^{-i\beta \mathcal{H}_x}$: this
merges into the last mixer angle for $p \ge 1$. -/
private lemma applyMatrix_mixerUnitary_qaoaState {n p : ℕ} (t : Fin n → Bool)
    (θ : QAOAParams (p + 1)) (β : ℝ) :
    applyMatrix (mixerUnitary n β) (qaoaState t θ) =
      qaoaState t
        { gamma := θ.gamma
          beta := Function.update θ.beta (Fin.last p) (θ.beta (Fin.last p) + β) } := by
  have hinit :
      QAOAParams.init
        { gamma := θ.gamma
          beta := Function.update θ.beta (Fin.last p) (θ.beta (Fin.last p) + β) } = θ.init := by
    ext k
    · simp
    · simp
  ext y
  rw [qaoaState_succ, qaoaState_succ, hinit, qaoaLayer_eq, qaoaLayer_eq,
    applyMatrix_ofLp, applyMatrix_ofLp, applyMatrix_ofLp, applyMatrix_ofLp, applyMatrix_ofLp]
  dsimp only
  rw [Function.update_self, Matrix.mulVec_mulVec, ← mixerUnitary_add, add_comm]

/-- Exact formula relating `qaoaAmplitude` to the target-independent `scaledAmplitude` for all
depths $p \ge 0$. -/
theorem qaoaAmplitude_eq_scaledAmplitude {n p : ℕ} (t : Fin n → Bool) (θ : QAOAParams p) :
    qaoaAmplitude t θ = ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) * scaledAmplitude n θ := by
  induction p with
  | zero =>
      rw [qaoaAmplitude_eq_inner, qaoaState_zero, inner_ket_plusState, scaledAmplitude, mul_one]
  | succ p ih =>
      cases p with
      | zero =>
          rw [qaoaAmplitude_eq_ofLp, qaoaState_succ, qaoaLayer_eq,
            applyMatrix_ofLp, applyMatrix_ofLp]
          simp only [qaoaState_zero, phaseUnitary_mulVec, Matrix.mulVec_add,
            Matrix.mulVec_smul, mixerUnitary_mulVec_plusState, plusState_apply, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, Fin.last_zero]
          have hket :
              (mixerUnitary n (θ.beta 0) *ᵥ (ket t).ofLp) t = (Real.cos (θ.beta 0) : ℂ) ^ n := by
            rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single t]
            · simp [ket_apply]
            · intro b _ hbt; simp [ket_apply, hbt]
            · intro h; exact (h (Finset.mem_univ t)).elim
          rw [hket, scaledAmplitude]
          ring
      | succ p =>
          rw [qaoaAmplitude_eq_ofLp, qaoaState_succ, qaoaLayer_eq,
            applyMatrix_ofLp, applyMatrix_ofLp,
            phaseUnitary_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul]
          have hfirst :
              (mixerUnitary n (θ.beta (Fin.last (p + 1))) *ᵥ (qaoaState t θ.init).ofLp) t =
                qaoaAmplitude t
                  { gamma := θ.init.gamma
                    beta := Function.update θ.init.beta (Fin.last p)
                      (θ.init.beta (Fin.last p) + θ.beta (Fin.last (p + 1))) } := by
            rw [qaoaAmplitude_eq_ofLp, ← applyMatrix_mixerUnitary_qaoaState, applyMatrix_ofLp]
          have hket :
              (mixerUnitary n (θ.beta (Fin.last (p + 1))) *ᵥ (ket t).ofLp) t =
                (Real.cos (θ.beta (Fin.last (p + 1))) : ℂ) ^ n := by
            rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single t]
            · simp [ket_apply]
            · intro b _ hbt; simp [ket_apply, hbt]
            · intro h; exact (h (Finset.mem_univ t)).elim
          rw [hfirst, hket, ← qaoaAmplitude_eq_ofLp, ih, ih, scaledAmplitude]
          ring

/-- Target-state independence: `qaoaOverlap t θ` depends only on `n`, `p`, and `θ`. -/
theorem qaoaOverlap_eq_scaled {n p : ℕ} (t : Fin n → Bool) (θ : QAOAParams p) :
    qaoaOverlap t θ = ‖scaledAmplitude n θ‖ ^ 2 / (2 : ℝ) ^ n := by
  rw [qaoaOverlap_eq_norm_sq, qaoaAmplitude_eq_scaledAmplitude, norm_mul, mul_pow, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (by positivity), div_eq_inv_mul]

theorem qaoaOverlap_target_indep {n p : ℕ} (t₁ t₂ : Fin n → Bool) (θ : QAOAParams p) :
    qaoaOverlap t₁ θ = qaoaOverlap t₂ θ := by
  rw [qaoaOverlap_eq_scaled, qaoaOverlap_eq_scaled]

/-- General-$p$ amplitude recurrence generalizing eq. (11) (`main.tex:190`) to arbitrary depth
$p + 1 \ge 2$. -/
theorem qaoaAmplitude_succ {n p : ℕ} (t : Fin n → Bool) (θ : QAOAParams (p + 1)) (γ β : ℝ) :
    qaoaAmplitude t (θ.snoc γ β) =
      qaoaAmplitude t
          { gamma := θ.gamma
            beta := Function.update θ.beta (Fin.last p) (θ.beta (Fin.last p) + β) } +
        qaoaAmplitude t θ * ((Real.cos β : ℂ) ^ n) * (Complex.exp (-Complex.I * (γ : ℂ)) - 1) := by
  rw [qaoaAmplitude_eq_scaledAmplitude, qaoaAmplitude_eq_scaledAmplitude,
    qaoaAmplitude_eq_scaledAmplitude, scaledAmplitude]
  simp only [QAOAParams.init_snoc, QAOAParams.snoc_gamma_last, QAOAParams.snoc_beta_last]
  ring

/-- Periodicity of `scaledAmplitude` under shifting a `gamma` coordinate by $2\pi k$. -/
theorem scaledAmplitude_add_two_pi_gamma {n p : ℕ} (θ : QAOAParams p) (k : Fin p) (m : ℤ) :
    scaledAmplitude n
        { gamma := Function.update θ.gamma k (θ.gamma k + m * (2 * Real.pi))
          beta := θ.beta } = scaledAmplitude n θ := by
  have hphase : ∀ j : Fin p,
      phaseUnitary (fun _ : Fin n ↦ false)
          (Function.update θ.gamma k (θ.gamma k + m * (2 * Real.pi)) j) =
        phaseUnitary (fun _ : Fin n ↦ false) (θ.gamma j) := fun j ↦ by
    by_cases hj : j = k
    · subst hj
      rw [Function.update_self, phaseUnitary_eq, phaseUnitary_eq]
      congr 2
      have harg : -Complex.I * ((θ.gamma j + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
          -Complex.I * (θ.gamma j : ℂ) + (-m : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · rw [Function.update_of_ne hj]
  have hst : ∀ (r : ℕ) (φ₁ φ₂ : QAOAParams r),
      (∀ j, phaseUnitary (fun _ : Fin n ↦ false) (φ₁.gamma j) =
        phaseUnitary (fun _ : Fin n ↦ false) (φ₂.gamma j)) →
      φ₁.beta = φ₂.beta →
      qaoaState (fun _ : Fin n ↦ false) φ₁ = qaoaState (fun _ : Fin n ↦ false) φ₂ := by
    intro r
    induction r with
    | zero => intro _ _ _ _; rw [qaoaState_zero, qaoaState_zero]
    | succ r ih =>
        intro φ₁ φ₂ hph hβ
        rw [qaoaState_succ, qaoaState_succ, qaoaLayer_eq, qaoaLayer_eq, hβ, hph (Fin.last r)]
        congr 2
        exact ih φ₁.init φ₂.init
          (fun j ↦ by simpa [QAOAParams.init_gamma] using hph j.castSucc)
          (by funext j; simp [hβ])
  have hamp := congrArg (⟪ket (fun _ : Fin n ↦ false), ·⟫_ℂ)
    (hst p { gamma := Function.update θ.gamma k (θ.gamma k + m * (2 * Real.pi)), beta := θ.beta }
      θ hphase rfl)
  rw [← qaoaAmplitude_eq_inner, ← qaoaAmplitude_eq_inner] at hamp
  rw [qaoaAmplitude_eq_scaledAmplitude, qaoaAmplitude_eq_scaledAmplitude] at hamp
  have hne : ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
  exact mul_left_cancel₀ hne hamp

/-- Sign periodicity of `mixerUnitary`: $e^{-i(\beta + m\pi)\mathcal{H}_x} = (-1)^{mn}
e^{-i\beta\mathcal{H}_x}$. -/
theorem mixerUnitary_add_int_pi (n : ℕ) (β : ℝ) (m : ℤ) :
    mixerUnitary n (β + m * Real.pi) = ((-1 : ℂ) ^ m) ^ n • mixerUnitary n β := by
  ext y x
  rw [Matrix.smul_apply, smul_eq_mul, mixerUnitary_apply, mixerUnitary_apply]
  have hstep : ∀ i : Fin n,
      (if y i = x i then (Real.cos (β + m * Real.pi) : ℂ)
        else -Complex.I * (Real.sin (β + m * Real.pi) : ℂ)) =
      (-1 : ℂ) ^ m * (if y i = x i then (Real.cos β : ℂ) else -Complex.I * (Real.sin β : ℂ)) := by
    intro i
    have hcos : (Real.cos (β + m * Real.pi) : ℂ) = (-1 : ℂ) ^ m * (Real.cos β : ℂ) := by
      rw [Real.cos_add_int_mul_pi]; push_cast; ring
    have hsin : (Real.sin (β + m * Real.pi) : ℂ) = (-1 : ℂ) ^ m * (Real.sin β : ℂ) := by
      rw [Real.sin_add_int_mul_pi]; push_cast; ring
    split_ifs <;> simp [hcos, hsin]
    ring
  simp_rw [hstep]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Norm invariance of `scaledAmplitude` under shifting a `beta` coordinate by $m\pi$. -/
theorem norm_scaledAmplitude_add_pi_beta {n p : ℕ} (θ : QAOAParams p) (k : Fin p) (m : ℤ) :
    ‖scaledAmplitude n
        { gamma := θ.gamma
          beta := Function.update θ.beta k (θ.beta k + m * Real.pi) }‖ =
      ‖scaledAmplitude n θ‖ := by
  have hst : ∀ (r : ℕ) (φ₁ φ₂ : QAOAParams r),
      φ₁.gamma = φ₂.gamma →
      (∀ j, ∃ c : ℂ, ‖c‖ = 1 ∧ mixerUnitary n (φ₁.beta j) = c • mixerUnitary n (φ₂.beta j)) →
      ∃ c : ℂ, ‖c‖ = 1 ∧
        qaoaState (fun _ : Fin n ↦ false) φ₁ = c • qaoaState (fun _ : Fin n ↦ false) φ₂ := by
    intro r
    induction r with
    | zero =>
        intro _ _ _ _; exact ⟨1, by simp, by simp [qaoaState_zero]⟩
    | succ r ih =>
        intro φ₁ φ₂ hγ hβ
        rcases ih φ₁.init φ₂.init (by funext j; simp [hγ])
          (fun j ↦ by simpa [QAOAParams.init_beta] using hβ j.castSucc) with ⟨c₁, hc₁, hprev⟩
        rcases hβ (Fin.last r) with ⟨c₂, hc₂, hmix⟩
        refine ⟨c₂ * c₁, by rw [norm_mul, hc₂, hc₁, mul_one], ?_⟩
        rw [qaoaState_succ, qaoaState_succ, qaoaLayer_eq, qaoaLayer_eq, hγ, hmix, hprev]
        ext y
        simp only [applyMatrix_ofLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          Matrix.mulVec_smul, Matrix.smul_mulVec]
        ring
  rcases hst p
      { gamma := θ.gamma, beta := Function.update θ.beta k (θ.beta k + m * Real.pi) } θ rfl
      (fun j ↦ by
        dsimp only
        by_cases hj : j = k
        · subst hj
          refine ⟨((-1 : ℂ) ^ m) ^ n, ?_, ?_⟩
          · simp
          · rw [Function.update_self, mixerUnitary_add_int_pi]
        · exact ⟨1, by simp, by rw [Function.update_of_ne hj, one_smul]⟩) with ⟨c, hc, hstate⟩
  have hamp : qaoaAmplitude (fun _ : Fin n ↦ false)
      { gamma := θ.gamma, beta := Function.update θ.beta k (θ.beta k + m * Real.pi) } =
      c * qaoaAmplitude (fun _ : Fin n ↦ false) θ := by
    simp only [qaoaAmplitude_eq_inner, hstate, inner_smul_right]
  rw [qaoaAmplitude_eq_scaledAmplitude, qaoaAmplitude_eq_scaledAmplitude] at hamp
  have hne : ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
  have hsc : scaledAmplitude n
      { gamma := θ.gamma, beta := Function.update θ.beta k (θ.beta k + m * Real.pi) } =
      c * scaledAmplitude n θ := by
    apply mul_left_cancel₀ hne
    rw [hamp]; ring
  rw [hsc, norm_mul, hc, one_mul]

/-- General-$p$ reflection symmetry: `scaledAmplitude n θ.reflect` equals
$(-1)^{pn} \overline{\mathrm{scaledAmplitude}\ n\ \theta}$, so `qaoaOverlap` is invariant under
$(\gamma_k, \beta_k) \mapsto (2\pi - \gamma_k, \pi - \beta_k)$ (`main.tex:175`, Figure
`\ref{circle}`). -/
theorem scaledAmplitude_reflect {n p : ℕ} (θ : QAOAParams p) :
    scaledAmplitude n θ.reflect =
      ((-1 : ℂ) ^ n) ^ p * starRingEnd ℂ (scaledAmplitude n θ) := by
  have hconj_state : ∀ (r : ℕ) (φ : QAOAParams r),
      (qaoaState (fun _ : Fin n ↦ false) φ.reflect).ofLp =
        ((-1 : ℂ) ^ n) ^ r • (fun x ↦ starRingEnd ℂ ((qaoaState (fun _ : Fin n ↦ false) φ).ofLp x))
          := by
    intro r
    induction r with
    | zero =>
        intro φ
        funext x
        simp [qaoaState_zero, plusState_apply]
    | succ r ih =>
        intro φ
        have hprev := ih φ.init
        have hmix : ∀ y x, mixerUnitary n (Real.pi - φ.beta (Fin.last r)) y x =
            (-1 : ℂ) ^ n * starRingEnd ℂ (mixerUnitary n (φ.beta (Fin.last r)) y x) := by
          intro y x
          rw [mixerUnitary_apply, mixerUnitary_apply, map_prod]
          have hterm : ∀ i : Fin n,
              (if y i = x i then (Real.cos (Real.pi - φ.beta (Fin.last r)) : ℂ)
                else -Complex.I * (Real.sin (Real.pi - φ.beta (Fin.last r)) : ℂ)) =
              (-1 : ℂ) * starRingEnd ℂ
                (if y i = x i then (Real.cos (φ.beta (Fin.last r)) : ℂ)
                  else -Complex.I * (Real.sin (φ.beta (Fin.last r)) : ℂ)) := fun i ↦ by
            split_ifs
            · rw [Real.cos_pi_sub, Complex.conj_ofReal]; push_cast; ring
            · rw [Real.sin_pi_sub, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
          simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
        have hph : ∀ y x,
            phaseUnitary (fun _ : Fin n ↦ false) (2 * Real.pi - φ.gamma (Fin.last r)) y x =
              starRingEnd ℂ (phaseUnitary (fun _ : Fin n ↦ false) (φ.gamma (Fin.last r)) y x) := by
          intro y x
          rw [phaseUnitary_eq, phaseUnitary_eq]
          have hexp : Complex.exp (-Complex.I * ((2 * Real.pi - φ.gamma (Fin.last r) : ℝ) : ℂ)) =
              starRingEnd ℂ (Complex.exp (-Complex.I * (φ.gamma (Fin.last r) : ℂ))) := by
            rw [← Complex.exp_conj]
            simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
            have harg : -Complex.I * ((2 * Real.pi - φ.gamma (Fin.last r) : ℝ) : ℂ) =
                Complex.I * (φ.gamma (Fin.last r) : ℂ) + (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
              push_cast; ring
            rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
          by_cases h : y = x
          · subst h
            by_cases ht : y = fun _ ↦ false
            · subst ht
              simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
                targetProj_apply, ↓reduceIte, mul_one, map_add, map_sub, map_one, hexp]
            · simp [targetProj_apply, ht]
          · simp [targetProj_apply, h]
        funext y
        rw [qaoaState_succ, qaoaState_succ, qaoaLayer_eq, qaoaLayer_eq,
          applyMatrix_ofLp, applyMatrix_ofLp, applyMatrix_ofLp, applyMatrix_ofLp]
        simp only [QAOAParams.reflect_gamma, QAOAParams.reflect_beta]
        have hinit_refl : φ.reflect.init = φ.init.reflect := by ext k <;> simp
        rw [hinit_refl]
        simp only [Matrix.mulVec, dotProduct, hprev, Pi.smul_apply, smul_eq_mul, hmix, hph]
        simp only [map_sum, map_mul, Finset.mul_sum, pow_succ]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        ring
  have hpt := congrFun (hconj_state p θ) (fun _ ↦ false)
  have hamp1 : qaoaAmplitude (fun _ : Fin n ↦ false) θ.reflect =
      (qaoaState (fun _ : Fin n ↦ false) θ.reflect).ofLp (fun _ ↦ false) :=
    qaoaAmplitude_eq_ofLp _ _
  have hamp2 : qaoaAmplitude (fun _ : Fin n ↦ false) θ =
      (qaoaState (fun _ : Fin n ↦ false) θ).ofLp (fun _ ↦ false) :=
    qaoaAmplitude_eq_ofLp _ _
  simp only [Pi.smul_apply, smul_eq_mul] at hpt
  rw [← hamp1, ← hamp2, qaoaAmplitude_eq_scaledAmplitude, qaoaAmplitude_eq_scaledAmplitude] at hpt
  simp only [map_mul, map_inv₀, Complex.conj_ofReal] at hpt
  have hne : ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
  apply mul_left_cancel₀ hne
  rw [hpt]; ring

/-- Overlap invariance under reflection symmetry (`main.tex:175`). -/
theorem qaoaOverlap_reflect {n p : ℕ} (t : Fin n → Bool) (θ : QAOAParams p) :
    qaoaOverlap t θ.reflect = qaoaOverlap t θ := by
  rw [qaoaOverlap_eq_scaled, qaoaOverlap_eq_scaled, scaledAmplitude_reflect, norm_mul, norm_pow,
    norm_pow, norm_neg, norm_one, one_pow, one_pow, one_mul, Complex.norm_conj]

/-- Continuity of `scaledAmplitude` in the parameter vector `θ`. -/
@[fun_prop]
theorem continuous_scaledAmplitude (n p : ℕ) :
    Continuous (fun x : (Fin p → ℝ) × (Fin p → ℝ) ↦ scaledAmplitude n ⟨x.1, x.2⟩) := by
  induction p with
  | zero =>
      simp only [scaledAmplitude]
      exact continuous_const
  | succ p ih =>
      cases p with
      | zero =>
          simp only [scaledAmplitude]
          have hβ : Continuous (fun x : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ x.2 0) :=
            (continuous_apply 0).comp continuous_snd
          have hγ : Continuous (fun x : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ x.1 0) :=
            (continuous_apply 0).comp continuous_fst
          fun_prop
      | succ p =>
          simp only [scaledAmplitude]
          have hinit : Continuous (fun x : (Fin (p + 2) → ℝ) × (Fin (p + 2) → ℝ) ↦
              ((Fin.init x.1), (Fin.init x.2))) := by
            refine Continuous.prodMk ?_ ?_
            · exact continuous_pi fun k ↦ (continuous_apply k.castSucc).comp continuous_fst
            · exact continuous_pi fun k ↦ (continuous_apply k.castSucc).comp continuous_snd
          have hshift : Continuous (fun x : (Fin (p + 2) → ℝ) × (Fin (p + 2) → ℝ) ↦
              (Fin.init x.1,
                Function.update (Fin.init x.2) (Fin.last p)
                  (Fin.init x.2 (Fin.last p) + x.2 (Fin.last (p + 1))))) := by
            refine Continuous.prodMk ?_ ?_
            · exact continuous_pi fun k ↦ (continuous_apply k.castSucc).comp continuous_fst
            · refine continuous_pi fun k ↦ ?_
              by_cases hk : k = Fin.last p
              · subst hk
                simp only [Function.update_self]
                exact ((continuous_apply (Fin.last p).castSucc).comp continuous_snd).add
                  ((continuous_apply (Fin.last (p + 1))).comp continuous_snd)
              · simp only [Function.update_of_ne hk]
                exact (continuous_apply k.castSucc).comp continuous_snd
          have hlastβ : Continuous (fun x : (Fin (p + 2) → ℝ) × (Fin (p + 2) → ℝ) ↦
              x.2 (Fin.last (p + 1))) :=
            (continuous_apply (Fin.last (p + 1))).comp continuous_snd
          have hlastγ : Continuous (fun x : (Fin (p + 2) → ℝ) × (Fin (p + 2) → ℝ) ↦
              x.1 (Fin.last (p + 1))) :=
            (continuous_apply (Fin.last (p + 1))).comp continuous_fst
          have hinit_eq : ∀ x : (Fin (p + 2) → ℝ) × (Fin (p + 2) → ℝ),
              QAOAParams.init ⟨x.1, x.2⟩ = ⟨Fin.init x.1, Fin.init x.2⟩ := fun x ↦ by
            ext k <;> simp [Fin.init]
          simp_rw [hinit_eq]
          exact (ih.comp hshift).add
            (((ih.comp hinit).mul
                ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp hlastβ)).pow n)).mul
              ((Complex.continuous_exp.comp
                (continuous_const.mul
                  (Complex.continuous_ofReal.comp hlastγ))).sub continuous_const))

/-- Helper: reduce any real vector modulo a positive period `T` into `[0, T)`. -/
private noncomputable def modPeriod {p : ℕ} (T : ℝ) (v : Fin p → ℝ) : Fin p → ℝ :=
  fun k ↦ v k - ⌊v k / T⌋ * T

private lemma modPeriod_mem {p : ℕ} {T : ℝ} (hT : 0 < T) (v : Fin p → ℝ) (k : Fin p) :
    0 ≤ modPeriod T v k ∧ modPeriod T v k < T := by
  unfold modPeriod
  have h1 : (⌊v k / T⌋ : ℝ) ≤ v k / T := Int.floor_le _
  have h2 : v k / T < (⌊v k / T⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  constructor
  · have := (le_div_iff₀ hT).mp h1; linarith
  · have := (div_lt_iff₀ hT).mp h2; linarith

private lemma norm_scaledAmplitude_mod_domain {n p : ℕ} (θ : QAOAParams p) :
    ‖scaledAmplitude n
        ⟨modPeriod (2 * Real.pi) θ.gamma, modPeriod Real.pi θ.beta⟩‖ =
      ‖scaledAmplitude n θ‖ := by
  have hγ : ∀ (s : Finset (Fin p)) (γ β : Fin p → ℝ),
      scaledAmplitude n
          ⟨fun k ↦ if k ∈ s then modPeriod (2 * Real.pi) γ k else γ k, β⟩ =
        scaledAmplitude n ⟨γ, β⟩ := by
    classical
    intro s
    induction s using Finset.induction with
    | empty => intro γ β; simp
    | insert a s ha ih =>
        intro γ β
        let γ₁ : Fin p → ℝ := fun k ↦ if k ∈ s then modPeriod (2 * Real.pi) γ k else γ k
        have hupd :
            (fun k ↦ if k ∈ insert a s then modPeriod (2 * Real.pi) γ k else γ k) =
              Function.update γ₁ a (γ₁ a + (-⌊γ a / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi)) := by
          funext k
          by_cases hk : k = a
          · subst hk
            simp [γ₁, ha, modPeriod]
            ring
          · simp [γ₁, hk]
        rw [hupd, scaledAmplitude_add_two_pi_gamma ⟨γ₁, β⟩ a (-⌊γ a / (2 * Real.pi)⌋), ih]
  have hβ : ∀ (s : Finset (Fin p)) (γ β : Fin p → ℝ),
      ‖scaledAmplitude n
          ⟨γ, fun k ↦ if k ∈ s then modPeriod Real.pi β k else β k⟩‖ =
        ‖scaledAmplitude n ⟨γ, β⟩‖ := by
    classical
    intro s
    induction s using Finset.induction with
    | empty => intro γ β; simp
    | insert a s ha ih =>
        intro γ β
        let β₁ : Fin p → ℝ := fun k ↦ if k ∈ s then modPeriod Real.pi β k else β k
        have hupd :
            (fun k ↦ if k ∈ insert a s then modPeriod Real.pi β k else β k) =
              Function.update β₁ a (β₁ a + (-⌊β a / Real.pi⌋ : ℤ) * Real.pi) := by
          funext k
          by_cases hk : k = a
          · subst hk
            simp [β₁, ha, modPeriod]
            ring
          · simp [β₁, hk]
        rw [hupd, norm_scaledAmplitude_add_pi_beta ⟨γ, β₁⟩ a (-⌊β a / Real.pi⌋), ih]
  have h1 := hβ Finset.univ (modPeriod (2 * Real.pi) θ.gamma) θ.beta
  have h2 := hγ Finset.univ θ.gamma θ.beta
  simp only [Finset.mem_univ, ↓reduceIte] at h1 h2
  rw [h1, h2]

/-- Any parameter vector maximizing `qaoaOverlap` on `InDomain` actually maximizes `qaoaOverlap`
globally over all `θ' : QAOAParams p` (by periodicity). -/
theorem qaoaOverlap_le_of_isOptimalParams {n p : ℕ} {t : Fin n → Bool} {θ : QAOAParams p}
    (hopt : IsOptimalParams t θ) (θ' : QAOAParams p) :
    qaoaOverlap t θ' ≤ qaoaOverlap t θ := by
  have hmax := (isOptimalParams_iff_max_overlap t θ).mp hopt
  let θm : QAOAParams p := ⟨modPeriod (2 * Real.pi) θ'.gamma, modPeriod Real.pi θ'.beta⟩
  have hdom : θm.InDomain :=
    ⟨fun k ↦ modPeriod_mem (by positivity) θ'.gamma k,
     fun k ↦ modPeriod_mem Real.pi_pos θ'.beta k⟩
  have heq : qaoaOverlap t θ' = qaoaOverlap t θm := by
    rw [qaoaOverlap_eq_scaled, qaoaOverlap_eq_scaled, norm_scaledAmplitude_mod_domain]
  rw [heq]
  exact hmax.2 θm hdom

/-- Global existence of optimal $p$-depth QAOA parameters in $[0, 2\pi)^p \times [0, \pi)^p$ for
every $n, p \in \mathbb{N}$ and every computational basis target state `t`. -/
theorem optimalParamSet_nonempty {n p : ℕ} (t : Fin n → Bool) :
    (optimalParamSet (p := p) t).Nonempty := by
  let S : Set ((Fin p → ℝ) × (Fin p → ℝ)) :=
    (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ
      (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) Real.pi)
  have hcomp : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hne : S.Nonempty := by
    refine ⟨(0, 0), ?_, ?_⟩
    · intro k _; exact ⟨le_rfl, by positivity⟩
    · intro k _; exact ⟨le_rfl, Real.pi_pos.le⟩
  have hcont : Continuous (fun x : (Fin p → ℝ) × (Fin p → ℝ) ↦
      ‖scaledAmplitude n ⟨x.1, x.2⟩‖ ^ 2 / (2 : ℝ) ^ n) :=
    (((continuous_scaledAmplitude n p).norm).pow 2).div_const _
  rcases hcomp.exists_isMaxOn hne hcont.continuousOn with ⟨⟨γ₀, β₀⟩, _, hmax⟩
  let θ₀ : QAOAParams p := ⟨modPeriod (2 * Real.pi) γ₀, modPeriod Real.pi β₀⟩
  refine ⟨θ₀, (isOptimalParams_iff_max_overlap t θ₀).mpr ⟨?_, ?_⟩⟩
  · exact ⟨fun k ↦ modPeriod_mem (by positivity) γ₀ k,
      fun k ↦ modPeriod_mem Real.pi_pos β₀ k⟩
  · intro θ' hθ'
    have hmem : (θ'.gamma, θ'.beta) ∈ S := by
      refine ⟨fun k _ ↦ ⟨(hθ'.1 k).1, (hθ'.1 k).2.le⟩,
        fun k _ ↦ ⟨(hθ'.2 k).1, (hθ'.2 k).2.le⟩⟩
    rw [qaoaOverlap_eq_scaled, qaoaOverlap_eq_scaled]
    dsimp only [θ₀]
    rw [norm_scaledAmplitude_mod_domain (θ := ⟨γ₀, β₀⟩)]
    exact hmax hmem

/-- Equation `\eqref{objfun}` (`main.tex:110`):
$\inf_{\theta \in \mathrm{Dom}} \bra{\psi(\theta)} \mathcal{H}_z \ket{\psi(\theta)} =
1 - \sup_{\theta \in \mathrm{Dom}} |\braket{t}{\psi(\theta)}|^2$. -/
theorem sInf_qaoaEnergy_eq_one_sub_sSup_qaoaOverlap {n p : ℕ} (t : Fin n → Bool) :
    sInf {e : ℝ | ∃ θ : QAOAParams p, θ.InDomain ∧ e = qaoaEnergy t θ} =
      1 - sSup {f : ℝ | ∃ θ : QAOAParams p, θ.InDomain ∧ f = qaoaOverlap t θ} := by
  rcases optimalParamSet_nonempty (p := p) t with ⟨θ₀, hθ₀⟩
  have hmax := (isOptimalParams_iff_max_overlap t θ₀).mp hθ₀
  have hbdd : BddBelow {e : ℝ | ∃ θ : QAOAParams p, θ.InDomain ∧ e = qaoaEnergy t θ} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨θ, _, rfl⟩
    rw [qaoaEnergy_eq_one_sub_overlap]
    have h1 : ‖qaoaAmplitude t θ‖ ≤ 1 := by
      rw [qaoaAmplitude_eq_inner]
      calc ‖⟪ket t, qaoaState t θ⟫_ℂ‖ ≤ ‖ket t‖ * ‖qaoaState t θ‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [norm_ket, norm_qaoaState, mul_one]
    rw [qaoaOverlap_eq_norm_sq]
    nlinarith [norm_nonneg (qaoaAmplitude t θ)]
  have hinf : sInf {e : ℝ | ∃ θ : QAOAParams p, θ.InDomain ∧ e = qaoaEnergy t θ} =
      qaoaEnergy t θ₀ := by
    apply le_antisymm
    · exact csInf_le hbdd ⟨θ₀, hθ₀.1, rfl⟩
    · exact le_csInf ⟨qaoaEnergy t θ₀, θ₀, hθ₀.1, rfl⟩
        (by rintro _ ⟨θ, hθ, rfl⟩; exact hθ₀.2 θ hθ)
  have hsup : sSup {f : ℝ | ∃ θ : QAOAParams p, θ.InDomain ∧ f = qaoaOverlap t θ} =
      qaoaOverlap t θ₀ := by
    apply le_antisymm
    · exact csSup_le ⟨qaoaOverlap t θ₀, θ₀, hθ₀.1, rfl⟩
        (by rintro _ ⟨θ, hθ, rfl⟩; exact hmax.2 θ hθ)
    · exact le_csSup ⟨qaoaOverlap t θ₀, by rintro _ ⟨θ, hθ, rfl⟩; exact hmax.2 θ hθ⟩
        ⟨θ₀, hθ₀.1, rfl⟩
  rw [hinf, hsup, qaoaEnergy_eq_one_sub_overlap]

/-! ### General-$p$ BBBV amplitude bound and asymptotic saturation of eq. `\eqref{guess}` -/

/-- Exact hybrid/BBBV upper bound for arbitrary depth $p$:
$|s_p(n, \theta)| \le 2p + 1$, hence $|\braket{t}{\psi_p(\theta)}| \le (2p + 1) / \sqrt{2^n}$. -/
theorem norm_scaledAmplitude_le (n p : ℕ) (θ : QAOAParams p) :
    ‖scaledAmplitude n θ‖ ≤ 2 * (p : ℝ) + 1 := by
  let t0 : Fin n → Bool := fun _ ↦ false
  -- Compare `qaoaState t0 θ` with the unmarked mixer-only state `φ_p = e^{-in ∑ β_k} |+⟩^⊗n`.
  have hdiff : ∀ (r : ℕ) (φ : QAOAParams r),
      ∃ α : ℝ, ‖qaoaState t0 φ - Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ)) • plusState n‖ ≤
        (2 * (r : ℝ)) * (Real.sqrt (2 ^ n : ℝ))⁻¹ := by
    intro r
    induction r with
    | zero =>
        intro φ
        refine ⟨0, ?_⟩
        simp [qaoaState_zero]
    | succ r ih =>
        intro φ
        rcases ih φ.init with ⟨α, hα⟩
        let β := φ.beta (Fin.last r)
        let γ := φ.gamma (Fin.last r)
        refine ⟨α + β, ?_⟩
        have hstep :
            qaoaState t0 φ - Complex.exp (-Complex.I * (n : ℂ) * ((α + β : ℝ) : ℂ)) • plusState n =
              applyMatrix (mixerUnitary n β)
                (applyMatrix (phaseUnitary t0 γ) (qaoaState t0 φ.init) -
                  Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ)) • plusState n) := by
          ext x
          rw [qaoaState_succ, qaoaLayer_eq]
          simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, applyMatrix_ofLp, Matrix.mulVec_sub,
            Matrix.mulVec_smul, mixerUnitary_mulVec_plusState, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul]
          congr 1
          rw [← mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
        rw [hstep, norm_applyMatrix_of_unitary (mixerUnitary_conjTranspose_mul n β)]
        have hsplit :
            applyMatrix (phaseUnitary t0 γ) (qaoaState t0 φ.init) -
                Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ)) • plusState n =
              applyMatrix (phaseUnitary t0 γ)
                (qaoaState t0 φ.init -
                  Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ)) • plusState n) +
                (applyMatrix (phaseUnitary t0 γ)
                  (Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ)) • plusState n) -
                  Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ)) • plusState n) := by
          ext x
          simp only [WithLp.ofLp_add, WithLp.ofLp_sub, applyMatrix_ofLp, Matrix.mulVec_sub,
            Pi.add_apply, Pi.sub_apply]
          ring
        rw [hsplit]
        have h1 :
            ‖applyMatrix (phaseUnitary t0 γ)
                (qaoaState t0 φ.init -
                  Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ)) • plusState n)‖ ≤
              (2 * (r : ℝ)) * (Real.sqrt (2 ^ n : ℝ))⁻¹ := by
          rw [norm_applyMatrix_of_unitary (phaseUnitary_conjTranspose_mul t0 γ)]
          exact hα
        have h2 :
            ‖applyMatrix (phaseUnitary t0 γ)
                (Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ)) • plusState n) -
                Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ)) • plusState n‖ ≤
              2 * (Real.sqrt (2 ^ n : ℝ))⁻¹ := by
          have heq :
              applyMatrix (phaseUnitary t0 γ)
                  (Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ)) • plusState n) -
                  Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ)) • plusState n =
                ((Complex.exp (-Complex.I * (γ : ℂ)) - 1) *
                  (Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ)) *
                    ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ))) • ket t0 := by
            ext x
            simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, applyMatrix_ofLp, Matrix.mulVec_smul,
              phaseUnitary_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              plusState_apply]
            ring
          rw [heq, norm_smul, norm_ket, mul_one, norm_mul, norm_mul]
          have hphase1 : ‖Complex.exp (-Complex.I * (γ : ℂ)) - 1‖ ≤ 2 := by
            have hn1 : ‖Complex.exp (-Complex.I * (γ : ℂ))‖ = 1 := by
              rw [show -Complex.I * (γ : ℂ) = ((-γ : ℝ) : ℂ) * Complex.I by push_cast; ring]
              exact Complex.norm_exp_ofReal_mul_I (-γ)
            calc ‖Complex.exp (-Complex.I * (γ : ℂ)) - 1‖
                ≤ ‖Complex.exp (-Complex.I * (γ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ = 1 + 1 := by rw [hn1, norm_one]
              _ = 2 := by norm_num
          have hphase2 : ‖Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ))‖ = 1 := by
            rw [show -Complex.I * (n : ℂ) * (α : ℂ) = ((-(n : ℝ) * α : ℝ) : ℂ) * Complex.I by
              push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I (-(n : ℝ) * α)
          have hsqrt : ‖((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ)‖ = (Real.sqrt (2 ^ n : ℝ))⁻¹ := by
            rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          rw [hphase2, one_mul, hsqrt]
          gcongr
        calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
          _ ≤ (2 * (r : ℝ)) * (Real.sqrt (2 ^ n : ℝ))⁻¹ + 2 * (Real.sqrt (2 ^ n : ℝ))⁻¹ :=
              add_le_add h1 h2
          _ = (2 * ((r + 1 : ℕ) : ℝ)) * (Real.sqrt (2 ^ n : ℝ))⁻¹ := by push_cast; ring
  rcases hdiff p θ with ⟨α, hα⟩
  have hsqrt_pos : (0 : ℝ) < (Real.sqrt (2 ^ n : ℝ))⁻¹ := by positivity
  have hamp : ‖qaoaAmplitude t0 θ‖ ≤ (2 * (p : ℝ) + 1) * (Real.sqrt (2 ^ n : ℝ))⁻¹ := by
    have h1 : qaoaAmplitude t0 θ =
        ⟪ket t0, qaoaState t0 θ - Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ)) • plusState n⟫_ℂ +
          Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ)) * ⟪ket t0, plusState n⟫_ℂ := by
      rw [qaoaAmplitude_eq_inner, inner_sub_right, inner_smul_right]; ring
    rw [h1]
    have h2 : ‖⟪ket t0, qaoaState t0 θ -
        Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ)) • plusState n⟫_ℂ‖ ≤
        (2 * (p : ℝ)) * (Real.sqrt (2 ^ n : ℝ))⁻¹ := by
      calc _ ≤ ‖ket t0‖ * ‖qaoaState t0 θ -
              Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ)) • plusState n‖ :=
            norm_inner_le_norm _ _
        _ ≤ 1 * ((2 * (p : ℝ)) * (Real.sqrt (2 ^ n : ℝ))⁻¹) := by
            rw [norm_ket]; gcongr
        _ = (2 * (p : ℝ)) * (Real.sqrt (2 ^ n : ℝ))⁻¹ := one_mul _
    have h3 : ‖Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ)) * ⟪ket t0, plusState n⟫_ℂ‖ =
        (Real.sqrt (2 ^ n : ℝ))⁻¹ := by
      have hn2 : ‖Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ))‖ = 1 := by
        rw [show -Complex.I * (n : ℂ) * (α : ℂ) = ((-(n : ℝ) * α : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I (-(n : ℝ) * α)
      rw [norm_mul, inner_ket_plusState, hn2, one_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
      _ ≤ (2 * (p : ℝ)) * (Real.sqrt (2 ^ n : ℝ))⁻¹ + (Real.sqrt (2 ^ n : ℝ))⁻¹ := by
          rw [h3]; gcongr
      _ = (2 * (p : ℝ) + 1) * (Real.sqrt (2 ^ n : ℝ))⁻¹ := by ring
  rw [qaoaAmplitude_eq_scaledAmplitude, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hamp
  rw [mul_comm] at hamp
  exact le_of_mul_le_mul_right hamp hsqrt_pos

/-- Exact Grover-type overlap upper bound: $F_p(\boldsymbol{\gamma}, \boldsymbol{\beta}) \le
(2p + 1)^2 / 2^n$ for all $n, p, t, \theta$. -/
theorem qaoaOverlap_le {n p : ℕ} (t : Fin n → Bool) (θ : QAOAParams p) :
    qaoaOverlap t θ ≤ (2 * (p : ℝ) + 1) ^ 2 / (2 : ℝ) ^ n := by
  rw [qaoaOverlap_eq_scaled]
  gcongr
  exact norm_scaledAmplitude_le n p θ

/-- Leading-order QAOA parameter ansatz $\gamma_k = \pi, \beta_k = \pi / n$ (`\eqref{guess}`,
`main.tex:194`). -/
noncomputable def leadingAnsatz (n p : ℕ) : QAOAParams p where
  gamma _ := Real.pi
  beta _ := Real.pi / (n : ℝ)

private lemma tendsto_cos_mul_pi_div_pow (m : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ (Real.cos ((m : ℝ) * Real.pi / (n : ℝ))) ^ n)
      Filter.atTop (nhds 1) := by
  have hsub : Filter.Tendsto (fun n : ℕ ↦ (Real.cos ((m : ℝ) * Real.pi / (n : ℝ))) ^ n - 1)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ ((m : ℝ) * Real.pi) ^ 2 / (2 * (n : ℝ))) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (max (4 * m) 1)] with n hn
      have hm : 4 * m ≤ n := le_trans (le_max_left _ _) hn
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hθ_nonneg : 0 ≤ (m : ℝ) * Real.pi / (n : ℝ) := by positivity
      have hθ_le : (m : ℝ) * Real.pi / (n : ℝ) ≤ Real.pi / 4 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 4)]
        have hmn : (4 * (m : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hm
        nlinarith [Real.pi_pos]
      have hcos_le : Real.cos ((m : ℝ) * Real.pi / (n : ℝ)) ≤ 1 := Real.cos_le_one _
      have hcos_nonneg : 0 ≤ Real.cos ((m : ℝ) * Real.pi / (n : ℝ)) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hcos_ge : 1 - ((m : ℝ) * Real.pi / (n : ℝ)) ^ 2 / 2 ≤
          Real.cos ((m : ℝ) * Real.pi / (n : ℝ)) :=
        Real.one_sub_sq_div_two_le_cos
      have hpow_le : (Real.cos ((m : ℝ) * Real.pi / (n : ℝ))) ^ n ≤ 1 :=
        pow_le_one₀ hcos_nonneg hcos_le
      have hsq_le : ((m : ℝ) * Real.pi / (n : ℝ)) ^ 2 ≤ (Real.pi / 4) ^ 2 := by nlinarith
      have hbase_nn : 0 ≤ 1 - ((m : ℝ) * Real.pi / (n : ℝ)) ^ 2 / 2 := by
        nlinarith [Real.pi_lt_four]
      have hpow_ge : 1 - ((m : ℝ) * Real.pi) ^ 2 / (2 * (n : ℝ)) ≤
          (Real.cos ((m : ℝ) * Real.pi / (n : ℝ))) ^ n := by
        have h1 : (1 - ((m : ℝ) * Real.pi / (n : ℝ)) ^ 2 / 2) ^ n ≤
            (Real.cos ((m : ℝ) * Real.pi / (n : ℝ))) ^ n :=
          pow_le_pow_left₀ hbase_nn hcos_ge n
        have hbern : 1 - (n : ℝ) * (((m : ℝ) * Real.pi / (n : ℝ)) ^ 2 / 2) ≤
            (1 - ((m : ℝ) * Real.pi / (n : ℝ)) ^ 2 / 2) ^ n := by
          have h2 : -2 ≤ -(((m : ℝ) * Real.pi / (n : ℝ)) ^ 2 / 2) := by
            nlinarith [Real.pi_lt_four]
          simpa [sub_eq_add_neg] using one_add_mul_le_pow h2 n
        have halg : (n : ℝ) * (((m : ℝ) * Real.pi / (n : ℝ)) ^ 2 / 2) =
            ((m : ℝ) * Real.pi) ^ 2 / (2 * (n : ℝ)) := by
          field_simp
        linarith
      rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    · have h1 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h2 := h1.const_mul (((m : ℝ) * Real.pi) ^ 2 / 2)
      simp only [mul_zero] at h2
      exact h2.congr fun n ↦ by ring
  simpa using hsub.add_const (1 : ℝ)

/-- General-$p$ asymptotic saturation of the BBBV bound by the leading-order ansatz
$\gamma_k = \pi, \beta_k = \pi / n$ (`\eqref{guess}`, `main.tex:194`, `main.tex:243`):
for every $p \ge 1$, $s_p(n, \mathrm{leadingAnsatz}\ n\ p) \to (-1)^p (2p + 1)$ as $n \to \infty$,
so $2^n F_p(\mathrm{leadingAnsatz}\ n\ p) \to (2p + 1)^2$. -/
theorem tendsto_scaledAmplitude_leadingAnsatz (p : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ scaledAmplitude n (leadingAnsatz n p))
      Filter.atTop (nhds (((-1 : ℂ) ^ p) * (2 * (p : ℂ) + 1))) := by
  have hgen : ∀ (k : ℕ) (m : ℕ),
      Filter.Tendsto
        (fun n : ℕ ↦ scaledAmplitude n
          { gamma := fun _ : Fin (k + 1) ↦ Real.pi
            beta := Function.update (fun _ : Fin (k + 1) ↦ Real.pi / (n : ℝ))
              (Fin.last k) ((m : ℝ) * Real.pi / (n : ℝ)) })
        Filter.atTop
        (nhds (((-1 : ℂ) ^ (k + 1)) *
          (if Even m then (2 * (k : ℂ) + 1) else (2 * (k : ℂ) + 3)))) := by
    intro k
    induction k with
    | zero =>
        intro m
        have hcos : Filter.Tendsto
            (fun n : ℕ ↦ ((Real.cos ((m : ℝ) * Real.pi / (n : ℝ)) : ℂ) ^ n))
            Filter.atTop (nhds 1) := by
          have h := (Complex.continuous_ofReal.tendsto 1).comp (tendsto_cos_mul_pi_div_pow m)
          simpa only [Function.comp_def, Complex.ofReal_pow, Complex.ofReal_one] using h
        have hlim : Filter.Tendsto
            (fun n : ℕ ↦ (-1 : ℂ) ^ m + ((Real.cos ((m : ℝ) * Real.pi / (n : ℝ)) : ℂ) ^ n) *
              (-2 : ℂ))
            Filter.atTop (nhds ((-1 : ℂ) ^ m + 1 * (-2 : ℂ))) :=
          tendsto_const_nhds.add (hcos.mul tendsto_const_nhds)
        have hval : (-1 : ℂ) ^ m + 1 * (-2 : ℂ) =
            ((-1 : ℂ) ^ 1) * (if Even m then (2 * (0 : ℂ) + 1) else (2 * (0 : ℂ) + 3)) := by
          by_cases hm : Even m
          · simp only [hm, ↓reduceIte, hm.neg_one_pow]; ring
          · simp only [hm, ↓reduceIte, (Nat.not_even_iff_odd.mp hm).neg_one_pow]; ring
        rw [hval] at hlim
        simp only [Nat.cast_zero, zero_add]
        refine hlim.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [scaledAmplitude, Fin.last_zero, Function.update_self]
        have hexp1 : Complex.exp (-Complex.I * (n : ℂ) * (((m : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ)) =
            (-1 : ℂ) ^ m := by
          have harg : -Complex.I * (n : ℂ) * (((m : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ) =
              -((m : ℂ) * (Real.pi * Complex.I)) := by
            push_cast; field_simp
          rw [harg, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_pi_mul_I, ← inv_pow,
            inv_neg, inv_one]
        have hexp2 : Complex.exp (-Complex.I * (Real.pi : ℂ)) - 1 = (-2 : ℂ) := by
          have harg : -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) := by ring
          rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]
          norm_num
        rw [hexp1, hexp2]
    | succ k ih =>
        intro m
        have hshift := ih (m + 1)
        have hbase := ih 1
        have hcos : Filter.Tendsto
            (fun n : ℕ ↦ ((Real.cos ((m : ℝ) * Real.pi / (n : ℝ)) : ℂ) ^ n))
            Filter.atTop (nhds 1) := by
          have h := (Complex.continuous_ofReal.tendsto 1).comp (tendsto_cos_mul_pi_div_pow m)
          simpa only [Function.comp_def, Complex.ofReal_pow, Complex.ofReal_one] using h
        have hcomb := hshift.add ((hbase.mul hcos).mul (tendsto_const_nhds (x := (-2 : ℂ))))
        have hval :
            ((-1 : ℂ) ^ (k + 1)) *
                (if Even (m + 1) then (2 * (k : ℂ) + 1) else (2 * (k : ℂ) + 3)) +
              (((-1 : ℂ) ^ (k + 1)) *
                (if Even (1 : ℕ) then (2 * (k : ℂ) + 1) else (2 * (k : ℂ) + 3)) * 1) * (-2 : ℂ) =
            ((-1 : ℂ) ^ (k + 2)) *
              (if Even m then (2 * ((k + 1 : ℕ) : ℂ) + 1) else (2 * ((k + 1 : ℕ) : ℂ) + 3)) := by
          have h1not : ¬ Even (1 : ℕ) := by decide
          simp only [h1not, ↓reduceIte]
          by_cases hm : Even m
          · have hm1 : ¬ Even (m + 1) := by
              rw [Nat.even_add_one]; exact not_not.mpr hm
            simp only [hm, hm1, ↓reduceIte]; push_cast; ring
          · have hm1 : Even (m + 1) := by
              rw [Nat.even_add_one]; exact hm
            simp only [hm, hm1, ↓reduceIte]; push_cast; ring
        rw [hval] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n _
        rw [scaledAmplitude_succ_succ]
        have hinit_eq :
            QAOAParams.init
              { gamma := fun _ : Fin (k + 2) ↦ Real.pi
                beta := Function.update (fun _ : Fin (k + 2) ↦ Real.pi / (n : ℝ))
                  (Fin.last (k + 1)) ((m : ℝ) * Real.pi / (n : ℝ)) } =
            { gamma := fun _ : Fin (k + 1) ↦ Real.pi
              beta := Function.update (fun _ : Fin (k + 1) ↦ Real.pi / (n : ℝ))
                (Fin.last k) ((1 : ℕ) * Real.pi / (n : ℝ)) } := by
          ext j
          · simp
          · simp only [QAOAParams.init_beta, Function.update_of_ne (Fin.castSucc_ne_last j)]
            by_cases hj : j = Fin.last k
            · subst hj; simp
            · simp [Function.update_of_ne hj]
        rw [hinit_eq]
        simp only [Function.update_self]
        have hshift_β :
            Function.update
              (Function.update (fun _ : Fin (k + 1) ↦ Real.pi / (n : ℝ))
                (Fin.last k) ((1 : ℕ) * Real.pi / (n : ℝ)))
              (Fin.last k)
              ((1 : ℕ) * Real.pi / (n : ℝ) + ((m : ℝ) * Real.pi / (n : ℝ))) =
            Function.update (fun _ : Fin (k + 1) ↦ Real.pi / (n : ℝ))
              (Fin.last k) (((m + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) := by
          ext j
          by_cases hj : j = Fin.last k
          · subst hj
            simp only [Function.update_self]
            push_cast; ring
          · simp only [Function.update_of_ne hj]
        have hexp2 : Complex.exp (-Complex.I * (Real.pi : ℂ)) - 1 = (-2 : ℂ) := by
          have harg : -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) := by ring
          rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]
          norm_num
        simp only [hshift_β, hexp2]
  cases p with
  | zero =>
      simp only [scaledAmplitude, pow_zero, Nat.cast_zero, mul_zero, zero_add, mul_one]
      exact tendsto_const_nhds
  | succ k =>
      have h := hgen k 1
      have h1not : ¬ Even (1 : ℕ) := by decide
      simp only [h1not, ↓reduceIte] at h
      have hval : ((-1 : ℂ) ^ (k + 1)) * (2 * (k : ℂ) + 3) =
          ((-1 : ℂ) ^ (k + 1)) * (2 * ((k + 1 : ℕ) : ℂ) + 1) := by push_cast; ring
      rw [hval] at h
      refine h.congr fun n ↦ ?_
      congr 1
      ext j
      · rfl
      · by_cases hj : j = Fin.last k
        · subst hj; simp [leadingAnsatz]
        · simp [leadingAnsatz, Function.update_of_ne hj]

end Papers.arxiv_2103_11976
