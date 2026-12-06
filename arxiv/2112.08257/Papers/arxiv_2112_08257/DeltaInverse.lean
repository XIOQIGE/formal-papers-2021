module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavle Saksida, "Discrete nonlinear Fourier
   transforms and their inverses", arXiv:2112.08257, https://arxiv.org/abs/2112.08257, DOI:
   https://doi.org/10.1088/1361-6420/ac73ae. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2112_08257.DeltaFourierMeasures

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Inverse of the Delta Nonlinear Fourier Transform $\mathcal{F}^D$

Recursive layer-peeling inversion of $\mathcal{F}^D_r$ and $\mathcal{F}^D$, zero-weight
non-identifiability counterexamples ($N = 1$ and $N = 2$), identity termination, pole-range
counterexamples ($N = 1$ and $N = 2$), sharp range characterizations, step-weighted recovery, and
an intended-domain $N = 2$ benchmark in Section 4 of Pavle Saksida, *Discrete nonlinear Fourier
transforms and their inverses*, `arXiv:2112.08257` (`main.tex`),
proved under standard Lean axioms.

## Main declarations

- **Recursive inverse & zero-weight non-identifiability**: `invDeltaPole`, `invDeltaWeight`,
  `norm_invDeltaWeight_lt_pi_div_two`, `invDeltaStep`, `invDeltaIter`, `invDeltaRecoverPole`,
  `invDeltaRecoverWeight`, `invDeltaRecover`, `eq_reducedDeltaTransform_mul_invDeltaIter`,
  `reducedDeltaTransform_zero_weight_nonidentifiable`,
  `reducedDeltaTransform_zero_weight_nonidentifiable_two`, `invDeltaPole_reducedDeltaTransform`,
  `invDeltaWeight_reducedDeltaTransform`, `invDeltaStep_reducedDeltaTransform`,
  `invDeltaStep_reducedDeltaTransform_snoc`, `invDeltaRecoverPole_reducedDeltaTransform`,
  `invDeltaRecoverWeight_reducedDeltaTransform`, `invDeltaRecover_reducedDeltaTransform`,
  `invDeltaRecover_deltaTransform`, `reducedDeltaTransform_injective`, `deltaTransform_injective`.
- **Termination, pole-range counterexamples, sharp range `iff` & step-weighted recovery**:
  `invDeltaIter_self_reducedDeltaTransform`, `not_mem_range_reducedDeltaTransform_of_pole_gt_one`,
  `not_mem_range_reducedDeltaTransform_two_of_pole_gt_one`, `mem_range_reducedDeltaTransform_iff`,
  `mem_range_reducedDeltaTransform_iff_iter`, `invDeltaStepWeightedRecover`,
  `invDeltaStepWeightedRecover_reducedDeltaTransform`, `invDeltaStepWeightedRecover_deltaGap_succ`,
  `invDeltaStepWeightedRecover_deltaGap_castSucc`, `exists_intended_domain_deltaInverse_witness`.

## Source correspondence

- Section 4, Theorem 1 (, lines 602--659), proof of Theorem 1
  (, lines 752--804), Corollary 2 (lines 807--812), and
  Remark 1 (lines 814--821).

## Formalization Notes

- **Section 4, Theorem 1 (lines 617--624)**: When a weight $u_n = 0$ vanishes, the
  factor $\mathrm{Ad}_{E(-x_n, z)} R(0) = I$ drops out of $\mathcal{F}^D_r[u](z)$, making the
  corresponding pole $x_n$ information-theoretically unrecoverable
  (`reducedDeltaTransform_zero_weight_nonidentifiable`,
  `reducedDeltaTransform_zero_weight_nonidentifiable_two`). Adding the tacit nonvanishing
  assumption `∀ n, u n ≠ 0` gives exact recovery (`invDeltaRecover_reducedDeltaTransform`,
  `invDeltaRecover_deltaTransform`).
- **Section 4, Corollary 2 (lines 807--812)**: Sufficiency of $\mathcal{A}_N = I$ for representing
  $\mathcal{A}$ as $\mathcal{F}^D_r[u]$ of a distribution supported on $(0, 1)$ requires the
  extracted poles to be strictly increasing in $(0, 1)$, as shown for $N = 1$ and $N = 2$ by
  `not_mem_range_reducedDeltaTransform_of_pole_gt_one` and
  `not_mem_range_reducedDeltaTransform_two_of_pole_gt_one`. Sharp characterizations are given in
  `mem_range_reducedDeltaTransform_iff` and `mem_range_reducedDeltaTransform_iff_iter`.
-/

public section

open Complex Filter Finset Function MeasureTheory Set
open scoped Interval Matrix Real Topology

namespace Papers.arxiv_2112_08257

private lemma sinc_norm_pos_of_lt_pi_div_two {w : ℂ} (hw : ‖w‖ < Real.pi / 2) :
    0 < Real.sinc ‖w‖ := by
  rcases eq_or_lt_of_le (norm_nonneg w) with h0 | hpos
  · rw [← h0]; simp
  · rw [Real.sinc_of_ne_zero hpos.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos])) hpos

/-! ### 1. Recursive Layer-Peeling Inverse and Zero-Weight Non-Identifiability -/

section DeltaInverseAlgorithm

/-- Rightmost atom extractor $y(\mathcal{A}) = \max \mathrm{supp}(F^{-1}[\mathcal{A}_{0, 1}])$ (or
`0` when the support is empty). -/
noncomputable def invDeltaPole (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  if h : (invFourierAtomic (fun z ↦ A z 0 1)).support.Nonempty then
    ((invFourierAtomic (fun z ↦ A z 0 1)).support).max' h else 0

/-- Definitional unfolding of `invDeltaPole`. -/
theorem invDeltaPole_def (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    invDeltaPole A = if h : (invFourierAtomic (fun z ↦ A z 0 1)).support.Nonempty then
      ((invFourierAtomic (fun z ↦ A z 0 1)).support).max' h else 0 := by rfl

/-- Complex weight extractor $w(\mathcal{A}) = e^{i \arg(b)} \arctan(\|b\| / \|a\|)$, where
$b = F^{-1}[\mathcal{A}_{0, 1}](y(\mathcal{A}))$ and $a = F^{-1}[\mathcal{A}_{0, 0}](0)$. -/
noncomputable def invDeltaWeight (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  let b := invFourierAtomic (fun z ↦ A z 0 1) (invDeltaPole A)
  let a := invFourierAtomic (fun z ↦ A z 0 0) 0
  Complex.exp (Complex.I * Complex.arg b) * (Real.arctan (‖b‖ / ‖a‖) : ℂ)

/-- Definitional unfolding of `invDeltaWeight`. -/
theorem invDeltaWeight_def (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    invDeltaWeight A =
      let y := invDeltaPole A
      let b := invFourierAtomic (fun z ↦ A z 0 1) y
      let a := invFourierAtomic (fun z ↦ A z 0 0) 0
      Complex.exp (Complex.I * Complex.arg b) * (Real.arctan (‖b‖ / ‖a‖) : ℂ) := by rfl

/-- Every extracted weight `invDeltaWeight A` satisfies `‖invDeltaWeight A‖ < π / 2`. -/
theorem norm_invDeltaWeight_lt_pi_div_two (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    ‖invDeltaWeight A‖ < Real.pi / 2 := by
  rw [invDeltaWeight_def]; dsimp only
  set b := invFourierAtomic (fun z ↦ A z 0 1) (invDeltaPole A)
  set a := invFourierAtomic (fun z ↦ A z 0 0) 0
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_of_nonneg (Real.arctan_nonneg.mpr (by positivity))]
  exact Real.arctan_lt_pi_div_two _

/-- Single layer-peeling step
$\mathcal{A} \mapsto \bigl(z \mapsto E(-y, z) R(w)^{-1} E(y, z) \mathcal{A}(z)\bigr)$ with
$y = \mathrm{invDeltaPole}\,\mathcal{A}$ and $w = \mathrm{invDeltaWeight}\,\mathcal{A}$. -/
noncomputable def invDeltaStep (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  phaseMatrix (-invDeltaPole A) z * (rotMatrix (invDeltaWeight A))⁻¹ *
    phaseMatrix (invDeltaPole A) z * A z

/-- Definitional unfolding of `invDeltaStep`. -/
theorem invDeltaStep_def (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    invDeltaStep A = fun z ↦ phaseMatrix (-invDeltaPole A) z *
      (rotMatrix (invDeltaWeight A))⁻¹ * phaseMatrix (invDeltaPole A) z * A z := by rfl

@[simp, grind =] theorem invDeltaStep_apply (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ) :
    invDeltaStep A z = phaseMatrix (-invDeltaPole A) z *
      (rotMatrix (invDeltaWeight A))⁻¹ * phaseMatrix (invDeltaPole A) z * A z := by rfl

/-- Unconditional algebraic left-inversion identity
$\mathrm{Ad}_{E(-y, z)} R(w) \cdot (\mathrm{invDeltaStep}\,\mathcal{A})(z) = \mathcal{A}(z)$. -/
theorem adPhase_rotMatrix_mul_invDeltaStep (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ) :
    adPhase (-invDeltaPole A) z (rotMatrix (invDeltaWeight A)) * invDeltaStep A z = A z := by
  have had : phaseMatrix (-invDeltaPole A) z * (rotMatrix (invDeltaWeight A))⁻¹ *
      phaseMatrix (invDeltaPole A) z =
      adPhase (-invDeltaPole A) z (rotMatrix (invDeltaWeight A))⁻¹ := by rw [adPhase_def, neg_neg]
  rw [invDeltaStep_apply, had, ← mul_assoc, ← adPhase_mul, mul_rotMatrix_inv, adPhase_one, one_mul]

/-- Iterated layer-peeling sequence $\mathcal{A}_k = \mathrm{invDeltaStep}^{[k]}(\mathcal{A})$. -/
noncomputable def invDeltaIter (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    ℝ → Matrix (Fin 2) (Fin 2) ℂ := (invDeltaStep^[k]) A

/-- Definitional unfolding of `invDeltaIter`. -/
theorem invDeltaIter_def (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    invDeltaIter A k = (invDeltaStep^[k]) A := by rfl

@[simp, grind =] theorem invDeltaIter_zero (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    invDeltaIter A 0 = A := by rfl

/-- Outer one-step unfolding $\mathcal{A}_{k + 1} = \mathrm{invDeltaStep}(\mathcal{A}_k)$. -/
theorem invDeltaIter_succ (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    invDeltaIter A (k + 1) = invDeltaStep (invDeltaIter A k) :=
  Function.iterate_succ_apply' invDeltaStep k A

/-- Inner one-step unfolding
$\mathcal{A}_{k + 1} = \mathrm{invDeltaIter}(\mathrm{invDeltaStep}\,\mathcal{A}, k)$. -/
theorem invDeltaIter_succ' (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    invDeltaIter A (k + 1) = invDeltaIter (invDeltaStep A) k :=
  Function.iterate_succ_apply invDeltaStep k A

/-- Recovered `i`-th pole $x_i = \mathrm{invDeltaPole}(\mathcal{A}_{N - 1 - i})$ (`i : Fin N`). -/
noncomputable def invDeltaRecoverPole {N : ℕ} (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (i : Fin N) :
    ℝ := invDeltaPole (invDeltaIter A (N - 1 - (i : ℕ)))

/-- Definitional unfolding of `invDeltaRecoverPole`. -/
theorem invDeltaRecoverPole_def {N : ℕ} (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (i : Fin N) :
    invDeltaRecoverPole A i = invDeltaPole (invDeltaIter A (N - 1 - (i : ℕ))) := by rfl

/-- Recovered `i`-th weight $u_i = \mathrm{invDeltaWeight}(\mathcal{A}_{N - 1 - i})$
(`i : Fin N`). -/
noncomputable def invDeltaRecoverWeight {N : ℕ} (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (i : Fin N) :
    ℂ := invDeltaWeight (invDeltaIter A (N - 1 - (i : ℕ)))

/-- Definitional unfolding of `invDeltaRecoverWeight`. -/
theorem invDeltaRecoverWeight_def {N : ℕ} (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (i : Fin N) :
    invDeltaRecoverWeight A i = invDeltaWeight (invDeltaIter A (N - 1 - (i : ℕ))) := by rfl

/-- Recovered `i`-th pole-weight pair $(x_i, u_i)$ (`i : Fin N`). -/
noncomputable def invDeltaRecover {N : ℕ} (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (i : Fin N) :
    ℝ × ℂ := (invDeltaRecoverPole A i, invDeltaRecoverWeight A i)

/-- Definitional unfolding of `invDeltaRecover`. -/
theorem invDeltaRecover_def {N : ℕ} (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (i : Fin N) :
    invDeltaRecover A i = (invDeltaRecoverPole A i, invDeltaRecoverWeight A i) := by rfl

@[simp, grind =] theorem invDeltaRecover_fst {N : ℕ} (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (i : Fin N) : (invDeltaRecover A i).1 = invDeltaRecoverPole A i := by rfl
@[simp, grind =] theorem invDeltaRecover_snd {N : ℕ} (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (i : Fin N) : (invDeltaRecover A i).2 = invDeltaRecoverWeight A i := by rfl
@[simp, grind =] theorem invDeltaRecoverPole_last {m : ℕ} (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    invDeltaRecoverPole (N := m + 1) A (Fin.last m) = invDeltaPole A := by
  simp [invDeltaRecoverPole_def]
@[simp, grind =] theorem invDeltaRecoverWeight_last {m : ℕ} (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    invDeltaRecoverWeight (N := m + 1) A (Fin.last m) = invDeltaWeight A := by
  simp [invDeltaRecoverWeight_def]

@[simp, grind =] theorem invDeltaRecoverPole_castSucc {m : ℕ} (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (j : Fin m) : invDeltaRecoverPole (N := m + 1) A j.castSucc =
      invDeltaRecoverPole (N := m) (invDeltaStep A) j := by
  rw [invDeltaRecoverPole_def, invDeltaRecoverPole_def,
    show m + 1 - 1 - (j.castSucc : ℕ) = (m - 1 - (j : ℕ)) + 1 by have := j.isLt; simp; omega,
    invDeltaIter_succ']

@[simp, grind =] theorem invDeltaRecoverWeight_castSucc {m : ℕ}
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin m) :
    invDeltaRecoverWeight (N := m + 1) A j.castSucc =
      invDeltaRecoverWeight (N := m) (invDeltaStep A) j := by
  rw [invDeltaRecoverWeight_def, invDeltaRecoverWeight_def,
    show m + 1 - 1 - (j.castSucc : ℕ) = (m - 1 - (j : ℕ)) + 1 by have := j.isLt; simp; omega,
    invDeltaIter_succ']

/-- Unconditional factorization of any matrix family `A` after `N` layer-peeling steps:
$\mathcal{A}(z) = \mathcal{F}^D_r[\mathrm{invDeltaRecover}\,\mathcal{A}](z) \cdot
\mathcal{A}_N(z)$. -/
theorem eq_reducedDeltaTransform_mul_invDeltaIter {N : ℕ} (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (z : ℝ) : A z =
      reducedDeltaTransform (invDeltaRecoverPole (N := N) A) (invDeltaRecoverWeight (N := N) A) z *
        invDeltaIter A N z := by
  induction N generalizing A with
  | zero => simp
  | succ m ih =>
    have hinitP : Fin.init (invDeltaRecoverPole (N := m + 1) A) =
        invDeltaRecoverPole (N := m) (invDeltaStep A) := funext (invDeltaRecoverPole_castSucc A)
    have hinitW : Fin.init (invDeltaRecoverWeight (N := m + 1) A) =
        invDeltaRecoverWeight (N := m) (invDeltaStep A) :=
      funext (invDeltaRecoverWeight_castSucc A)
    rw [reducedDeltaTransform_succ_eq_last_mul_init, invDeltaRecoverPole_last,
      invDeltaRecoverWeight_last, hinitP, hinitW, invDeltaIter_succ', mul_assoc,
      ← ih (invDeltaStep A), adPhase_rotMatrix_mul_invDeltaStep]

@[simp, grind =] theorem invDeltaPole_one :
    invDeltaPole (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
  have h0 : (fun z : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 0 := by ext; simp
  rw [invDeltaPole_def, h0, invFourierAtomic_zero]; simp

@[simp, grind =] theorem invDeltaWeight_one :
    invDeltaWeight (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
  have h0 : (fun z : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 0 := by ext; simp
  rw [invDeltaWeight_def]; dsimp only; rw [h0, invFourierAtomic_zero]; simp

@[simp, grind =] theorem invDeltaStep_one :
    invDeltaStep (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = fun _ ↦ 1 := by funext z; simp

@[simp, grind =] theorem invDeltaIter_one (k : ℕ) :
    invDeltaIter (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) k = fun _ ↦ 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [invDeltaIter_succ, ih, invDeltaStep_one]

/-- Zero-weight non-identifiability counterexample at $N = 1$: $x_1 = (1/3)$ and $x_2 = (2/3)$
with $u = (0)$ satisfy all standing pole and norm bounds ($0 < x_n < 1$, $\|u_n\| < \pi / 2$),
yet produce identical transforms $\mathcal{F}^D_r[u] \equiv I$ and $\mathcal{F}^D[u](z) = E(1, z)$,
so neither `invDeltaRecover` nor any function of the transform can recover the pole location. -/
theorem reducedDeltaTransform_zero_weight_nonidentifiable :
    let x₁ : Fin 1 → ℝ := ![1 / 3]; let x₂ : Fin 1 → ℝ := ![2 / 3]; let u : Fin 1 → ℂ := ![0]
    (StrictMono x₁ ∧ ∀ n, x₁ n ∈ Ioo (0 : ℝ) 1) ∧ (StrictMono x₂ ∧ ∀ n, x₂ n ∈ Ioo (0 : ℝ) 1) ∧
      (∀ n, ‖u n‖ < Real.pi / 2) ∧
      (reducedDeltaTransform x₁ u = (fun _ ↦ 1) ∧ reducedDeltaTransform x₂ u = (fun _ ↦ 1)) ∧
      deltaTransform x₁ u = deltaTransform x₂ u ∧
      invDeltaRecover (N := 1) (reducedDeltaTransform x₁ u) 0 ≠ (x₁ 0, u 0) ∧
      ¬ ∃ F : (ℝ → Matrix (Fin 2) (Fin 2) ℂ) → Fin 1 → ℝ,
          F (reducedDeltaTransform x₁ u) = x₁ ∧ F (reducedDeltaTransform x₂ u) = x₂ := by
  intro x₁ x₂ u
  have hu0 : u = 0 := by ext i; fin_cases i; rfl
  have hx₁ : StrictMono x₁ ∧ ∀ n, x₁ n ∈ Ioo (0 : ℝ) 1 :=
    ⟨Subsingleton.strictMono _, fun i ↦ by fin_cases i; simp [x₁]; norm_num⟩
  have hx₂ : StrictMono x₂ ∧ ∀ n, x₂ n ∈ Ioo (0 : ℝ) 1 :=
    ⟨Subsingleton.strictMono _, fun i ↦ by fin_cases i; simp [x₂]; norm_num⟩
  have hu_lt : ∀ n, ‖u n‖ < Real.pi / 2 := fun i ↦ by
    fin_cases i; simp only [u, Matrix.cons_val_fin_one, norm_zero]; linarith [Real.pi_pos]
  have hr₁ : reducedDeltaTransform x₁ u = fun _ ↦ 1 := by
    funext z; rw [hu0, reducedDeltaTransform_zero_weights]
  have hr₂ : reducedDeltaTransform x₂ u = fun _ ↦ 1 := by
    funext z; rw [hu0, reducedDeltaTransform_zero_weights]
  have hd : deltaTransform x₁ u = deltaTransform x₂ u := by
    funext z; rw [deltaTransform_eq_phaseMatrix_mul_reducedDeltaTransform hx₁.1 hx₁.2,
      deltaTransform_eq_phaseMatrix_mul_reducedDeltaTransform hx₂.1 hx₂.2, hr₁, hr₂]
  refine ⟨hx₁, hx₂, hu_lt, ⟨hr₁, hr₂⟩, hd, ?_, ?_⟩
  · rw [hr₁]; intro hbad; have hfst := congrArg Prod.fst hbad
    simp only [invDeltaRecover_fst, invDeltaRecoverPole_def, Fin.val_zero, Nat.sub_self,
      invDeltaIter_zero, invDeltaPole_one, x₁, Matrix.cons_val_fin_one] at hfst; norm_num at hfst
  · rintro ⟨F, hF₁, hF₂⟩; rw [hr₁] at hF₁; rw [hr₂] at hF₂
    have heq : x₁ 0 = x₂ 0 := congrFun (hF₁.symm.trans hF₂) 0
    simp only [x₁, x₂, Matrix.cons_val_fin_one] at heq; norm_num at heq

private lemma exp_arg_mul_arctan_div_eq {w : ℂ} (hw_lt : ‖w‖ < Real.pi / 2) {P : ℝ} (hP : 0 < P) :
    let b : ℂ := w * Real.sinc ‖w‖ * (P : ℂ); let a : ℂ := ((P * Real.cos ‖w‖ : ℝ) : ℂ)
    Complex.exp (Complex.I * Complex.arg b) * (Real.arctan (‖b‖ / ‖a‖) : ℂ) = w := by
  intro b a
  have hsinc_pos : 0 < Real.sinc ‖w‖ := sinc_norm_pos_of_lt_pi_div_two hw_lt
  have hcos_pos : 0 < Real.cos ‖w‖ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [norm_nonneg w, Real.pi_pos], hw_lt⟩
  have hb_eq : b = ((Real.sinc ‖w‖ * P : ℝ) : ℂ) * w := by dsimp [b]; push_cast; ring
  have harg : Complex.arg b = Complex.arg w := by
    rw [hb_eq]; exact Complex.arg_real_mul w (mul_pos hsinc_pos hP)
  have hsin_eq : ‖w‖ * Real.sinc ‖w‖ = Real.sin ‖w‖ := by
    by_cases h0 : ‖w‖ = 0
    · simp [h0]
    · rw [Real.sinc_of_ne_zero h0, mul_div_cancel₀ _ h0]
  have hnorm_b : ‖b‖ = Real.sin ‖w‖ * P := by
    dsimp [b]; rw [norm_mul, norm_mul, Complex.norm_of_nonneg hsinc_pos.le,
      Complex.norm_of_nonneg hP.le, hsin_eq]
  have hnorm_a : ‖a‖ = P * Real.cos ‖w‖ := Complex.norm_of_nonneg (mul_pos hP hcos_pos).le
  have hdiv : ‖b‖ / ‖a‖ = Real.tan ‖w‖ := by
    rw [hnorm_b, hnorm_a, Real.tan_eq_sin_div_cos]; field_simp [hP.ne', hcos_pos.ne']
  have harctan : Real.arctan (‖b‖ / ‖a‖) = ‖w‖ := by
    rw [hdiv]; exact Real.arctan_tan (by linarith [norm_nonneg w, Real.pi_pos]) hw_lt
  rw [harg, harctan, mul_comm Complex.I, mul_comm (Complex.exp _), Complex.norm_mul_exp_arg_mul_I]

/-- Top-pole extraction on `Fin (m + 1)`: when `StrictMono x`, `u (Fin.last m) ≠ 0`, and
`∀ n, ‖u n‖ < π / 2`, `invDeltaPole (reducedDeltaTransform x u) = x (Fin.last m)`. -/
theorem invDeltaPole_reducedDeltaTransform {m : ℕ} {x : Fin (m + 1) → ℝ} (hx_mono : StrictMono x)
    {u : Fin (m + 1) → ℂ} (hu_last : u (Fin.last m) ≠ 0) (hu_lt : ∀ n, ‖u n‖ < Real.pi / 2) :
    invDeltaPole (reducedDeltaTransform x u) = x (Fin.last m) := by
  have hlast_idx : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp [Fin.last]
  have hne : (deltaBetaMeasure x u).support.Nonempty := ⟨x ⟨m + 1 - 1, by omega⟩,
    last_mem_support_deltaBetaMeasure (Nat.succ_pos m) hx_mono (hlast_idx ▸ hu_last) hu_lt⟩
  rw [invDeltaPole_def]
  simp only [invFourierAtomic_reducedDeltaTransform_zero_one, hne, ↓reduceDIte]
  rw [max'_support_deltaBetaMeasure (Nat.succ_pos m) hx_mono (hlast_idx ▸ hu_last) hu_lt hne,
    hlast_idx]

/-- Top-weight extraction on `Fin (m + 1)`: when `StrictMono x`, `u (Fin.last m) ≠ 0`, and
`∀ n, ‖u n‖ < π / 2`, `invDeltaWeight (reducedDeltaTransform x u) = u (Fin.last m)`. -/
theorem invDeltaWeight_reducedDeltaTransform {m : ℕ} {x : Fin (m + 1) → ℝ} (hx_mono : StrictMono x)
    {u : Fin (m + 1) → ℂ} (hu_last : u (Fin.last m) ≠ 0) (hu_lt : ∀ n, ‖u n‖ < Real.pi / 2) :
    invDeltaWeight (reducedDeltaTransform x u) = u (Fin.last m) := by
  have hlast_idx : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp [Fin.last]
  rw [invDeltaWeight_def, invDeltaPole_reducedDeltaTransform hx_mono hu_last hu_lt]; dsimp only
  rw [invFourierAtomic_reducedDeltaTransform_zero_one,
    invFourierAtomic_reducedDeltaTransform_zero_zero, deltaAlphaMeasure_apply_zero hx_mono,
    ← hlast_idx, deltaBetaMeasure_apply_last (Nat.succ_pos m) hx_mono, hlast_idx,
    ← Complex.ofReal_prod]
  set P : ℝ := ∏ j ∈ Finset.univ.erase (Fin.last m), Real.cos ‖u j‖
  have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [norm_nonneg (u j), Real.pi_pos], hu_lt j⟩
  have hcos_split : deltaCosProd u = P * Real.cos ‖u (Fin.last m)‖ := by
    rw [deltaCosProd_def]
    exact (Finset.prod_erase_mul Finset.univ (fun j ↦ Real.cos ‖u j‖)
      (Finset.mem_univ (Fin.last m))).symm
  rw [hcos_split]; exact exp_arg_mul_arctan_div_eq (hu_lt (Fin.last m)) hP_pos

/-- One-step layer peeling on `Fin (m + 1)`: when `StrictMono x`, `u (Fin.last m) ≠ 0`, and
`∀ n, ‖u n‖ < π / 2`, applying `invDeltaStep` to `reducedDeltaTransform x u` yields
`reducedDeltaTransform (Fin.init x) (Fin.init u)`. -/
theorem invDeltaStep_reducedDeltaTransform {m : ℕ} {x : Fin (m + 1) → ℝ} (hx_mono : StrictMono x)
    {u : Fin (m + 1) → ℂ} (hu_last : u (Fin.last m) ≠ 0) (hu_lt : ∀ n, ‖u n‖ < Real.pi / 2) :
    invDeltaStep (reducedDeltaTransform x u) =
      reducedDeltaTransform (Fin.init x) (Fin.init u) := by
  funext z; rw [invDeltaStep_apply, invDeltaPole_reducedDeltaTransform hx_mono hu_last hu_lt,
    invDeltaWeight_reducedDeltaTransform hx_mono hu_last hu_lt,
    reducedDeltaTransform_succ_eq_last_mul_init]
  have had : phaseMatrix (-x (Fin.last m)) z * (rotMatrix (u (Fin.last m)))⁻¹ *
      phaseMatrix (x (Fin.last m)) z =
      adPhase (-x (Fin.last m)) z (rotMatrix (u (Fin.last m)))⁻¹ := by rw [adPhase_def, neg_neg]
  rw [had, ← mul_assoc, ← adPhase_mul, rotMatrix_inv_mul, adPhase_one, one_mul]

/-- Non-degenerate $N = 2$ zero-weight non-identifiability counterexample with nonzero potential
$u = (0, 1/2)$: $x_1 = (1/4, 2/3)$ and $x_2 = (1/2, 2/3)$ are strictly increasing in $(0, 1)$ and
$\|u_n\| < \pi / 2$, yet produce identical reduced and full transforms, so no map on the transform
can recover the zero-weight pole location. -/
theorem reducedDeltaTransform_zero_weight_nonidentifiable_two :
    let x₁ : Fin 2 → ℝ := ![1 / 4, 2 / 3]; let x₂ : Fin 2 → ℝ := ![1 / 2, 2 / 3]
    let u : Fin 2 → ℂ := ![0, 1 / 2]
    StrictMono x₁ ∧ (∀ n, x₁ n ∈ Ioo (0 : ℝ) 1) ∧ StrictMono x₂ ∧ (∀ n, x₂ n ∈ Ioo (0 : ℝ) 1) ∧
      u ≠ 0 ∧ (∀ n, ‖u n‖ < Real.pi / 2) ∧
      reducedDeltaTransform x₁ u = reducedDeltaTransform x₂ u ∧
      deltaTransform x₁ u = deltaTransform x₂ u ∧
      invDeltaRecover (N := 2) (reducedDeltaTransform x₁ u) 0 ≠ (x₁ 0, u 0) ∧
      ¬ ∃ F : (ℝ → Matrix (Fin 2) (Fin 2) ℂ) → Fin 2 → ℝ,
          F (reducedDeltaTransform x₁ u) = x₁ ∧ F (reducedDeltaTransform x₂ u) = x₂ := by
  intro x₁ x₂ u
  have hx₁_mono : StrictMono x₁ := by
    rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; simp [x₁]; norm_num
  have hx₁_mem : ∀ n, x₁ n ∈ Ioo (0 : ℝ) 1 := fun i ↦ by fin_cases i <;> (simp [x₁]; norm_num)
  have hx₂_mono : StrictMono x₂ := by
    rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; simp [x₂]; norm_num
  have hx₂_mem : ∀ n, x₂ n ∈ Ioo (0 : ℝ) 1 := fun i ↦ by fin_cases i <;> (simp [x₂]; norm_num)
  have hu_ne_zero : u ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 1; simp [u] at h1
  have hu_lt : ∀ n, ‖u n‖ < Real.pi / 2 := fun n ↦ by
    fin_cases n
    · change ‖(0 : ℂ)‖ < Real.pi / 2; rw [norm_zero]; linarith [Real.pi_pos]
    · change ‖(1 / 2 : ℂ)‖ < Real.pi / 2; norm_num; linarith [Real.pi_gt_three]
  have hinit_u : Fin.init u = 0 := by ext i; fin_cases i; rfl
  have hr : reducedDeltaTransform x₁ u = reducedDeltaTransform x₂ u := by
    funext z; rw [reducedDeltaTransform_succ_eq_last_mul_init x₁ u,
      reducedDeltaTransform_succ_eq_last_mul_init x₂ u, hinit_u,
      reducedDeltaTransform_zero_weights, reducedDeltaTransform_zero_weights, mul_one, mul_one]; rfl
  have hd : deltaTransform x₁ u = deltaTransform x₂ u := by
    funext z; rw [deltaTransform_eq_phaseMatrix_mul_reducedDeltaTransform hx₁_mono hx₁_mem,
      deltaTransform_eq_phaseMatrix_mul_reducedDeltaTransform hx₂_mono hx₂_mem, hr]
  have hu_last : u (Fin.last 1) ≠ 0 := by change (1 / 2 : ℂ) ≠ 0; norm_num
  refine ⟨hx₁_mono, hx₁_mem, hx₂_mono, hx₂_mem, hu_ne_zero, hu_lt, hr, hd, ?_, ?_⟩
  · intro hbad; have hfst := congrArg Prod.fst hbad
    have hcs : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
    rw [invDeltaRecover_fst, hcs, invDeltaRecoverPole_castSucc,
      invDeltaStep_reducedDeltaTransform hx₁_mono hu_last hu_lt, hinit_u] at hfst
    have hstep1 : reducedDeltaTransform (Fin.init x₁) 0 = (fun _ ↦ 1) :=
      funext (reducedDeltaTransform_zero_weights _)
    rw [hstep1, invDeltaRecoverPole_def, Fin.val_zero, Nat.sub_self, invDeltaIter_zero,
      invDeltaPole_one] at hfst
    change (0 : ℝ) = 1 / 4 at hfst; norm_num at hfst
  · rintro ⟨F, hF₁, hF₂⟩; rw [hr] at hF₁
    have heq : x₁ 0 = x₂ 0 := congrFun (hF₁.symm.trans hF₂) 0
    change (1 / 4 : ℝ) = 1 / 2 at heq; norm_num at heq

/-- `Fin.snoc` form of one-step layer peeling for `reducedDeltaTransform`. -/
theorem invDeltaStep_reducedDeltaTransform_snoc {m : ℕ} {x₀ : Fin m → ℝ} {y : ℝ}
    (hx_mono : StrictMono (Fin.snoc x₀ y)) {u₀ : Fin m → ℂ} {w : ℂ} (hw_ne : w ≠ 0)
    (hu_lt : ∀ n, ‖(Fin.snoc u₀ w : Fin (m + 1) → ℂ) n‖ < Real.pi / 2) :
    invDeltaPole (reducedDeltaTransform (Fin.snoc x₀ y) (Fin.snoc u₀ w)) = y ∧
      invDeltaWeight (reducedDeltaTransform (Fin.snoc x₀ y) (Fin.snoc u₀ w)) = w ∧
      invDeltaStep (reducedDeltaTransform (Fin.snoc x₀ y) (Fin.snoc u₀ w)) =
        reducedDeltaTransform x₀ u₀ := by
  have hw_last : (Fin.snoc u₀ w : Fin (m + 1) → ℂ) (Fin.last m) ≠ 0 := by simpa using hw_ne
  exact ⟨by simpa using invDeltaPole_reducedDeltaTransform hx_mono hw_last hu_lt,
    by simpa using invDeltaWeight_reducedDeltaTransform hx_mono hw_last hu_lt,
    by simpa using invDeltaStep_reducedDeltaTransform hx_mono hw_last hu_lt⟩

/-- Exact recursive recovery of the pole vector `x` from `reducedDeltaTransform x u` under
`StrictMono x`, `∀ n, u n ≠ 0`, and `∀ n, ‖u n‖ < π / 2`. -/
@[simp] theorem invDeltaRecoverPole_reducedDeltaTransform {N : ℕ} {x : Fin N → ℝ}
    (hx_mono : StrictMono x) {u : Fin N → ℂ} (hu_ne : ∀ n, u n ≠ 0)
    (hu_lt : ∀ n, ‖u n‖ < Real.pi / 2) : invDeltaRecoverPole (reducedDeltaTransform x u) = x := by
  induction N with
  | zero => ext i; exact Fin.elim0 i
  | succ m ih =>
    have hx_init : StrictMono (Fin.init x) :=
      fun _ _ hab ↦ hx_mono (Fin.castSucc_lt_castSucc_iff.mpr hab)
    have hu_init_ne : ∀ k, Fin.init u k ≠ 0 := fun k ↦ hu_ne k.castSucc
    have hu_init_lt : ∀ k, ‖Fin.init u k‖ < Real.pi / 2 := fun k ↦ hu_lt k.castSucc
    ext i; rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · rw [invDeltaRecoverPole_castSucc,
        invDeltaStep_reducedDeltaTransform hx_mono (hu_ne (Fin.last m)) hu_lt,
        ih hx_init hu_init_ne hu_init_lt, Fin.init_def]
    · exact (invDeltaRecoverPole_last _).trans
        (invDeltaPole_reducedDeltaTransform hx_mono (hu_ne (Fin.last m)) hu_lt)

/-- Exact recursive recovery of the weight vector `u` from `reducedDeltaTransform x u` under
`StrictMono x`, `∀ n, u n ≠ 0`, and `∀ n, ‖u n‖ < π / 2`. -/
@[simp] theorem invDeltaRecoverWeight_reducedDeltaTransform {N : ℕ} {x : Fin N → ℝ}
    (hx_mono : StrictMono x) {u : Fin N → ℂ} (hu_ne : ∀ n, u n ≠ 0)
    (hu_lt : ∀ n, ‖u n‖ < Real.pi / 2) :
    invDeltaRecoverWeight (reducedDeltaTransform x u) = u := by
  induction N with
  | zero => ext i; exact Fin.elim0 i
  | succ m ih =>
    have hx_init : StrictMono (Fin.init x) :=
      fun _ _ hab ↦ hx_mono (Fin.castSucc_lt_castSucc_iff.mpr hab)
    have hu_init_ne : ∀ k, Fin.init u k ≠ 0 := fun k ↦ hu_ne k.castSucc
    have hu_init_lt : ∀ k, ‖Fin.init u k‖ < Real.pi / 2 := fun k ↦ hu_lt k.castSucc
    ext i; rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · rw [invDeltaRecoverWeight_castSucc,
        invDeltaStep_reducedDeltaTransform hx_mono (hu_ne (Fin.last m)) hu_lt,
        ih hx_init hu_init_ne hu_init_lt, Fin.init_def]
    · exact (invDeltaRecoverWeight_last _).trans
        (invDeltaWeight_reducedDeltaTransform hx_mono (hu_ne (Fin.last m)) hu_lt)

/-- Exact recursive recovery of every pole-weight pair `(x i, u i)` from
`reducedDeltaTransform x u` under `StrictMono x`, `∀ n, u n ≠ 0`, and `∀ n, ‖u n‖ < π / 2`. -/
theorem invDeltaRecover_reducedDeltaTransform {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    {u : Fin N → ℂ} (hu_ne : ∀ n, u n ≠ 0) (hu_lt : ∀ n, ‖u n‖ < Real.pi / 2) (i : Fin N) :
    invDeltaRecover (reducedDeltaTransform x u) i = (x i, u i) := by
  rw [invDeltaRecover_def, invDeltaRecoverPole_reducedDeltaTransform hx_mono hu_ne hu_lt,
    invDeltaRecoverWeight_reducedDeltaTransform hx_mono hu_ne hu_lt]

/-- Exact recursive recovery of `(x i, u i)` directly from the unreduced transform
`deltaTransform x u` via gauge reduction $z \mapsto E(-1, z)\,\mathcal{F}^D[u](z)$ for strictly
increasing poles in `(0, 1)` and nonzero weights with `‖u n‖ < π / 2`. -/
theorem invDeltaRecover_deltaTransform {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1) {u : Fin N → ℂ} (hu_ne : ∀ n, u n ≠ 0)
    (hu_lt : ∀ n, ‖u n‖ < Real.pi / 2) (i : Fin N) :
    invDeltaRecover (fun z ↦ phaseMatrix (-1) z * deltaTransform x u z) i = (x i, u i) := by
  rw [funext (phaseMatrix_neg_one_mul_deltaTransform hx_mono hx_mem u)]
  exact invDeltaRecover_reducedDeltaTransform hx_mono hu_ne hu_lt i

/-- Joint injectivity of `reducedDeltaTransform` on strictly increasing pole configurations and
nonzero weight vectors bounded by `π / 2`. -/
theorem reducedDeltaTransform_injective {N : ℕ} {x₁ x₂ : Fin N → ℝ} {u₁ u₂ : Fin N → ℂ}
    (hx₁ : StrictMono x₁) (hu₁_ne : ∀ n, u₁ n ≠ 0) (hu₁_lt : ∀ n, ‖u₁ n‖ < Real.pi / 2)
    (hx₂ : StrictMono x₂) (hu₂_ne : ∀ n, u₂ n ≠ 0) (hu₂_lt : ∀ n, ‖u₂ n‖ < Real.pi / 2)
    (hEq : reducedDeltaTransform x₁ u₁ = reducedDeltaTransform x₂ u₂) : x₁ = x₂ ∧ u₁ = u₂ :=
  ⟨by rw [← invDeltaRecoverPole_reducedDeltaTransform hx₁ hu₁_ne hu₁_lt, hEq,
        invDeltaRecoverPole_reducedDeltaTransform hx₂ hu₂_ne hu₂_lt],
    by rw [← invDeltaRecoverWeight_reducedDeltaTransform hx₁ hu₁_ne hu₁_lt, hEq,
        invDeltaRecoverWeight_reducedDeltaTransform hx₂ hu₂_ne hu₂_lt]⟩

/-- Joint injectivity of `deltaTransform` on strictly increasing poles in `(0, 1)` and nonzero
weights bounded by `π / 2`. -/
theorem deltaTransform_injective {N : ℕ} {x₁ x₂ : Fin N → ℝ} {u₁ u₂ : Fin N → ℂ}
    (hx₁ : StrictMono x₁) (hx₁_mem : ∀ n, x₁ n ∈ Ioo (0 : ℝ) 1) (hu₁_ne : ∀ n, u₁ n ≠ 0)
    (hu₁_lt : ∀ n, ‖u₁ n‖ < Real.pi / 2) (hx₂ : StrictMono x₂)
    (hx₂_mem : ∀ n, x₂ n ∈ Ioo (0 : ℝ) 1) (hu₂_ne : ∀ n, u₂ n ≠ 0)
    (hu₂_lt : ∀ n, ‖u₂ n‖ < Real.pi / 2) (hEq : deltaTransform x₁ u₁ = deltaTransform x₂ u₂) :
    x₁ = x₂ ∧ u₁ = u₂ := by
  refine reducedDeltaTransform_injective hx₁ hu₁_ne hu₁_lt hx₂ hu₂_ne hu₂_lt (funext fun z ↦ ?_)
  rw [← phaseMatrix_neg_one_mul_deltaTransform hx₁ hx₁_mem u₁ z,
    ← phaseMatrix_neg_one_mul_deltaTransform hx₂ hx₂_mem u₂ z, hEq]

end DeltaInverseAlgorithm

/-! ### 2. Termination, Pole-Range Counterexamples, Sharp `iff`, and Step-Weighted Recovery -/

section RangeAndStepWeighted

/-- Necessity of identity termination after `N` layer-peeling steps: for any strictly increasing
poles `x : Fin N → ℝ` and any weights `u : Fin N → ℂ` with `‖u n‖ < π / 2` (even allowing zero
weights), `invDeltaIter (reducedDeltaTransform x u) N = fun _ ↦ 1`. -/
theorem invDeltaIter_self_reducedDeltaTransform {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    {u : Fin N → ℂ} (hu_lt : ∀ n, ‖u n‖ < Real.pi / 2) :
    invDeltaIter (reducedDeltaTransform x u) N = fun _ ↦ 1 := by
  induction N with
  | zero => funext z; simp
  | succ m ih =>
    have hx_init : StrictMono (Fin.init x) :=
      fun _ _ hab ↦ hx_mono (Fin.castSucc_lt_castSucc_iff.mpr hab)
    have hu_init_lt : ∀ k, ‖Fin.init u k‖ < Real.pi / 2 := fun k ↦ hu_lt k.castSucc
    by_cases hlast : u (Fin.last m) = 0
    · have heq : reducedDeltaTransform x u = reducedDeltaTransform (Fin.init x) (Fin.init u) := by
        funext z; rw [reducedDeltaTransform_succ_eq_last_mul_init, hlast, rotMatrix_zero,
          adPhase_one, one_mul]
      rw [heq, invDeltaIter_succ, ih hx_init hu_init_lt, invDeltaStep_one]
    · rw [invDeltaIter_succ', invDeltaStep_reducedDeltaTransform hx_mono hlast hu_lt]
      exact ih hx_init hu_init_lt

/-- Counterexample refuting unguarded sufficiency of $\mathcal{A}_N = I$ for $(0, 1)$-supported
distributions: at $N = 1$, $\mathcal{A}(z) = \mathrm{Ad}_{E(-2, z)} R(1/2)$ lies in
$L\mathrm{SU}(2)$, has nonempty off-diagonal Fourier support $\{2\}$ and positive zero-mode
$\cos(1/2) > 0$, and satisfies $\mathcal{A}_1 = I$, yet cannot equal $\mathcal{F}^D_r[u]$ for any
pole in $(0, 1)$ and any complex weight. -/
theorem not_mem_range_reducedDeltaTransform_of_pole_gt_one :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦ adPhase (-2) z (rotMatrix (1 / 2 : ℂ))
    MemLSU2 A ∧
      (invFourierAtomic (fun z ↦ A z 0 1)).support = {2} ∧
      0 < (invFourierAtomic (fun z ↦ A z 0 0) 0).re ∧
      invDeltaIter A 1 = (fun _ ↦ 1) ∧
      ¬ ∃ (x : Fin 1 → ℝ) (u : Fin 1 → ℂ),
          (∀ n, x n ∈ Ioo (0 : ℝ) 1) ∧ reducedDeltaTransform x u = A := by
  intro A
  let x₀ : Fin 1 → ℝ := ![2]; let u₀ : Fin 1 → ℂ := ![1 / 2]
  have hA_eq : A = reducedDeltaTransform x₀ u₀ := by
    funext z; simp [A, x₀, u₀, reducedDeltaTransform_def]
  have hx₀ : StrictMono x₀ := Subsingleton.strictMono _
  have hu₀_ne : u₀ ⟨0, zero_lt_one⟩ ≠ 0 := by simp [u₀]
  have hu₀_lt : ∀ n, ‖u₀ n‖ < Real.pi / 2 := fun i ↦ by
    fin_cases i; simp only [u₀, Matrix.cons_val_fin_one, one_div, norm_inv, RCLike.norm_ofNat]
    linarith [Real.pi_gt_three]
  have hsupp : (invFourierAtomic (fun z ↦ A z 0 1)).support = {2} := by
    rw [hA_eq, invFourierAtomic_reducedDeltaTransform_zero_one]
    refine Finset.Subset.antisymm ?_ ?_
    · rw [deltaBetaMeasure_eq_last_add zero_lt_one]
      have herase : (Finset.univ : Finset (Fin 1)).erase ⟨1 - 1, by omega⟩ = ∅ := by
        ext i; fin_cases i; simp
      have hicc : Finset.Icc 2 ((1 + 1) / 2) = ∅ := by decide
      rw [herase, hicc, Finset.sum_empty, Finset.sum_empty, add_zero, add_zero]
      have hx0 : x₀ ⟨1 - 1, by omega⟩ = 2 := rfl
      rw [hx0]; exact Finsupp.support_single_subset
    · rw [Finset.singleton_subset_iff]
      exact last_mem_support_deltaBetaMeasure zero_lt_one hx₀ hu₀_ne hu₀_lt
  have hre : 0 < (invFourierAtomic (fun z ↦ A z 0 0) 0).re := by
    rw [hA_eq, invFourierAtomic_reducedDeltaTransform_zero_zero,
      deltaAlphaMeasure_apply_zero hx₀, Complex.ofReal_re]
    exact deltaCosProd_pos hu₀_lt
  refine ⟨hA_eq ▸ memLSU2_reducedDeltaTransform x₀ u₀, hsupp, hre,
    hA_eq ▸ invDeltaIter_self_reducedDeltaTransform hx₀ hu₀_lt, ?_⟩
  rintro ⟨x, u, hx_mem, hEq⟩
  have hmem2 : (2 : ℝ) ∈ (deltaBetaMeasure x u).support := by
    rw [← invFourierAtomic_reducedDeltaTransform_zero_one, hEq, hsupp]; simp
  have hle := le_last_of_mem_support_deltaBetaMeasure zero_lt_one (Subsingleton.strictMono x) hmem2
  linarith [(hx_mem ⟨1 - 1, zero_lt_one⟩).2]

/-- Non-degenerate $N = 2$ counterexample refuting unguarded sufficiency of $\mathcal{A}_N = I$ for
$(0, 1)$-supported distributions: for $x_0 = (1/2, 2)$ and $u_0 = (1/3, 1/4)$, the loop element
$\mathcal{A} = \mathcal{F}^D_r[u_0] \in L\mathrm{SU}(2)$ has two active nonzero poles and satisfies
$\mathcal{A}_2 = I$, yet cannot equal $\mathcal{F}^D_r[u]$ for any strictly increasing poles
$x : \mathrm{Fin}\,2 \to \mathbb{R}$ in $(0, 1)$ and any weights
$u : \mathrm{Fin}\,2 \to \mathbb{C}$. -/
theorem not_mem_range_reducedDeltaTransform_two_of_pole_gt_one :
    let x₀ : Fin 2 → ℝ := ![1 / 2, 2]; let u₀ : Fin 2 → ℂ := ![1 / 3, 1 / 4]
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℂ := reducedDeltaTransform x₀ u₀
    MemLSU2 A ∧ invDeltaIter A 2 = (fun _ ↦ 1) ∧
      ¬ ∃ (x : Fin 2 → ℝ) (u : Fin 2 → ℂ),
          StrictMono x ∧ (∀ n, x n ∈ Ioo (0 : ℝ) 1) ∧ reducedDeltaTransform x u = A := by
  intro x₀ u₀ A
  have hx₀ : StrictMono x₀ := by
    rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; simp [x₀]; norm_num
  have hu₀_last : u₀ ⟨2 - 1, by omega⟩ ≠ 0 := by change (1 / 4 : ℂ) ≠ 0; norm_num
  have hu₀_lt : ∀ n, ‖u₀ n‖ < Real.pi / 2 := fun n ↦ by
    fin_cases n
    · change ‖(1 / 3 : ℂ)‖ < Real.pi / 2; norm_num; linarith [Real.pi_gt_three]
    · change ‖(1 / 4 : ℂ)‖ < Real.pi / 2; norm_num; linarith [Real.pi_gt_three]
  refine ⟨memLSU2_reducedDeltaTransform x₀ u₀,
    invDeltaIter_self_reducedDeltaTransform hx₀ hu₀_lt, ?_⟩
  rintro ⟨x, u, hx_mono, hx_mem, hEq⟩
  have hmem : x₀ ⟨2 - 1, by omega⟩ ∈ (deltaBetaMeasure x u).support := by
    rw [← invFourierAtomic_reducedDeltaTransform_zero_one, hEq,
      invFourierAtomic_reducedDeltaTransform_zero_one]
    exact last_mem_support_deltaBetaMeasure (by omega) hx₀ hu₀_last hu₀_lt
  have hle := le_last_of_mem_support_deltaBetaMeasure (by omega) hx_mono hmem
  have hx0_val : x₀ ⟨2 - 1, by omega⟩ = 2 := rfl
  rw [hx0_val] at hle; linarith [(hx_mem ⟨2 - 1, by omega⟩).2]

/-- Sharp reconstruction characterization of the range of `reducedDeltaTransform` on strictly
increasing poles in `(0, 1)` and nonzero weights bounded by `π / 2`. -/
theorem mem_range_reducedDeltaTransform_iff {N : ℕ} (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    (∃ (x : Fin N → ℝ) (u : Fin N → ℂ),
        StrictMono x ∧ (∀ n, x n ∈ Ioo (0 : ℝ) 1) ∧ (∀ n, u n ≠ 0) ∧
          (∀ n, ‖u n‖ < Real.pi / 2) ∧ reducedDeltaTransform x u = A) ↔
      StrictMono (invDeltaRecoverPole (N := N) A) ∧
        (∀ i : Fin N, invDeltaRecoverPole A i ∈ Ioo (0 : ℝ) 1) ∧
        (∀ i : Fin N, invDeltaRecoverWeight A i ≠ 0) ∧
        (∀ i : Fin N, ‖invDeltaRecoverWeight A i‖ < Real.pi / 2) ∧
        reducedDeltaTransform (invDeltaRecoverPole (N := N) A)
          (invDeltaRecoverWeight (N := N) A) = A := by
  constructor
  · rintro ⟨x, u, hx_mono, hx_mem, hu_ne, hu_lt, rfl⟩
    rw [invDeltaRecoverPole_reducedDeltaTransform hx_mono hu_ne hu_lt,
      invDeltaRecoverWeight_reducedDeltaTransform hx_mono hu_ne hu_lt]
    exact ⟨hx_mono, hx_mem, hu_ne, hu_lt, rfl⟩
  · rintro ⟨hx_mono, hx_mem, hu_ne, hu_lt, hA⟩
    exact ⟨invDeltaRecoverPole A, invDeltaRecoverWeight A, hx_mono, hx_mem, hu_ne, hu_lt, hA⟩

/-- Intrinsic termination characterization of the range of `reducedDeltaTransform`: `A` equals
`reducedDeltaTransform x u` for strictly increasing poles in `(0, 1)` and nonzero weights with
`‖u n‖ < π / 2` if and only if `invDeltaIter A N = fun _ ↦ 1`, the extracted poles are strictly
increasing in `(0, 1)`, and the extracted weights are nonzero. -/
theorem mem_range_reducedDeltaTransform_iff_iter {N : ℕ} (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    (∃ (x : Fin N → ℝ) (u : Fin N → ℂ),
        StrictMono x ∧ (∀ n, x n ∈ Ioo (0 : ℝ) 1) ∧ (∀ n, u n ≠ 0) ∧
          (∀ n, ‖u n‖ < Real.pi / 2) ∧ reducedDeltaTransform x u = A) ↔
      invDeltaIter A N = (fun _ ↦ 1) ∧ StrictMono (invDeltaRecoverPole (N := N) A) ∧
        (∀ i : Fin N, invDeltaRecoverPole A i ∈ Ioo (0 : ℝ) 1) ∧
        (∀ i : Fin N, invDeltaRecoverWeight A i ≠ 0) := by
  constructor
  · rintro ⟨x, u, hx_mono, hx_mem, hu_ne, hu_lt, rfl⟩
    rw [invDeltaRecoverPole_reducedDeltaTransform hx_mono hu_ne hu_lt,
      invDeltaRecoverWeight_reducedDeltaTransform hx_mono hu_ne hu_lt]
    exact ⟨invDeltaIter_self_reducedDeltaTransform hx_mono hu_lt, hx_mono, hx_mem, hu_ne⟩
  · rintro ⟨hiter, hx_mono, hx_mem, hu_ne⟩
    refine ⟨invDeltaRecoverPole A, invDeltaRecoverWeight A, hx_mono, hx_mem, hu_ne,
      fun i ↦ norm_invDeltaWeight_lt_pi_div_two _, ?_⟩
    funext z; have hmul := eq_reducedDeltaTransform_mul_invDeltaIter (N := N) A z
    rw [hiter, mul_one] at hmul; exact hmul.symm

/-- Recovery functional for step-weighted delta potentials $\widehat{u}_n = g(x)_n u_n$, dividing
each recovered weight by the gap factor $g(\mathrm{invDeltaRecoverPole}\,\mathcal{A})_i$ computed
from the recovered pole vector. -/
noncomputable def invDeltaStepWeightedRecover {N : ℕ} (g : (Fin N → ℝ) → Fin N → ℝ)
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (i : Fin N) : ℝ × ℂ :=
  (invDeltaRecoverPole A i, invDeltaRecoverWeight A i / (g (invDeltaRecoverPole A) i : ℂ))

/-- Definitional unfolding of `invDeltaStepWeightedRecover`. -/
theorem invDeltaStepWeightedRecover_def {N : ℕ} (g : (Fin N → ℝ) → Fin N → ℝ)
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (i : Fin N) : invDeltaStepWeightedRecover g A i =
      (invDeltaRecoverPole A i, invDeltaRecoverWeight A i / (g (invDeltaRecoverPole A) i : ℂ)) := by
  rfl

@[simp, grind =] theorem invDeltaStepWeightedRecover_fst {N : ℕ} (g : (Fin N → ℝ) → Fin N → ℝ)
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (i : Fin N) :
    (invDeltaStepWeightedRecover g A i).1 = invDeltaRecoverPole A i := by rfl
@[simp, grind =] theorem invDeltaStepWeightedRecover_snd {N : ℕ} (g : (Fin N → ℝ) → Fin N → ℝ)
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (i : Fin N) :
    (invDeltaStepWeightedRecover g A i).2 =
      invDeltaRecoverWeight A i / (g (invDeltaRecoverPole A) i : ℂ) := by rfl

/-- Exact recovery of `(x i, u i)` from the reduced delta transform of a step-weighted potential
`n ↦ (g x n : ℂ) * u n` whenever `StrictMono x`, `u n ≠ 0`, `g x n ≠ 0`, and
`‖(g x n : ℂ) * u n‖ < π / 2`. -/
theorem invDeltaStepWeightedRecover_reducedDeltaTransform {N : ℕ}
    (g : (Fin N → ℝ) → Fin N → ℝ) {x : Fin N → ℝ} (hx_mono : StrictMono x) {u : Fin N → ℂ}
    (hu_ne : ∀ n, u n ≠ 0) (hg_ne : ∀ n, g x n ≠ 0)
    (hu_lt : ∀ n, ‖(g x n : ℂ) * u n‖ < Real.pi / 2) (i : Fin N) :
    invDeltaStepWeightedRecover g (reducedDeltaTransform x (fun n ↦ (g x n : ℂ) * u n)) i =
      (x i, u i) := by
  have hprod_ne : ∀ n, (g x n : ℂ) * u n ≠ 0 := fun n ↦
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (hg_ne n)) (hu_ne n)
  rw [invDeltaStepWeightedRecover_def,
    invDeltaRecoverPole_reducedDeltaTransform hx_mono hprod_ne hu_lt,
    invDeltaRecoverWeight_reducedDeltaTransform hx_mono hprod_ne hu_lt,
    mul_div_cancel_left₀ (u i) (Complex.ofReal_ne_zero.mpr (hg_ne i))]

/-- Forward-gap specialization (`Δx_n = x_{n+1} - x_n` via `deltaGap x n.succ`) of step-weighted
recovery for strictly increasing poles in `(0, 1)`. -/
theorem invDeltaStepWeightedRecover_deltaGap_succ {N : ℕ} {x : Fin N → ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1) {u : Fin N → ℂ}
    (hu_ne : ∀ n, u n ≠ 0) (hu_lt : ∀ n, ‖(deltaGap x n.succ : ℂ) * u n‖ < Real.pi / 2)
    (i : Fin N) :
    invDeltaStepWeightedRecover (fun y n ↦ deltaGap y n.succ)
      (reducedDeltaTransform x (fun n ↦ (deltaGap x n.succ : ℂ) * u n)) i = (x i, u i) :=
  invDeltaStepWeightedRecover_reducedDeltaTransform (fun y n ↦ deltaGap y n.succ) hx_mono hu_ne
    (fun n ↦ (deltaGap_pos hx_mono hx_mem n.succ).ne') hu_lt i

/-- Backward-gap specialization (`Δx_n = x_n - x_{n-1}` via `deltaGap x n.castSucc`) of
step-weighted recovery for strictly increasing poles in `(0, 1)`. -/
theorem invDeltaStepWeightedRecover_deltaGap_castSucc {N : ℕ} {x : Fin N → ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1) {u : Fin N → ℂ}
    (hu_ne : ∀ n, u n ≠ 0) (hu_lt : ∀ n, ‖(deltaGap x n.castSucc : ℂ) * u n‖ < Real.pi / 2)
    (i : Fin N) :
    invDeltaStepWeightedRecover (fun y n ↦ deltaGap y n.castSucc)
      (reducedDeltaTransform x (fun n ↦ (deltaGap x n.castSucc : ℂ) * u n)) i = (x i, u i) :=
  invDeltaStepWeightedRecover_reducedDeltaTransform (fun y n ↦ deltaGap y n.castSucc) hx_mono
    hu_ne (fun n ↦ (deltaGap_pos hx_mono hx_mem n.castSucc).ne') hu_lt i

/-- Concrete non-degenerate $N = 2$ intended-domain witness with $x = (1/4, 2/3)$ and
$u = ((1 + i)/4, (1 - 2i)/5)$ jointly inhabiting all hypotheses of the forward and inverse delta
nonlinear Fourier transform theorems. -/
theorem exists_intended_domain_deltaInverse_witness :
    let x : Fin 2 → ℝ := ![1 / 4, 2 / 3]
    let u : Fin 2 → ℂ := ![(1 + Complex.I) / 4, (1 - 2 * Complex.I) / 5]
    StrictMono x ∧ (∀ n, x n ∈ Ioo (0 : ℝ) 1) ∧ (∀ n, u n ≠ 0) ∧
      (∀ n, ‖u n‖ < Real.pi / 2) ∧ MemLSU2 (deltaTransform x u) ∧
      invDeltaRecover (reducedDeltaTransform x u) = (fun i ↦ (x i, u i)) ∧
      invDeltaIter (reducedDeltaTransform x u) 2 = (fun _ ↦ 1) := by
  intro x u
  have hx_mono : StrictMono x := by
    rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; simp [x]; norm_num
  have hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by fin_cases n <;> (simp [x]; norm_num)
  have hu_ne : ∀ n, u n ≠ 0 := fun n ↦ by
    fin_cases n <;> (intro h0; have hre := congrArg Complex.re h0; simp [u] at hre)
  have hu_lt : ∀ n, ‖u n‖ < Real.pi / 2 := fun n ↦ by
    fin_cases n
    · change ‖((1 : ℂ) + Complex.I) / 4‖ < Real.pi / 2
      have hle : ‖((1 : ℂ) + Complex.I) / 4‖ ≤ (1 + 1) / 4 := by
        rw [norm_div, RCLike.norm_ofNat]; gcongr; simpa using norm_add_le (1 : ℂ) Complex.I
      linarith [Real.pi_gt_three]
    · change ‖((1 : ℂ) - 2 * Complex.I) / 5‖ < Real.pi / 2
      have hle : ‖((1 : ℂ) - 2 * Complex.I) / 5‖ ≤ (1 + 2) / 5 := by
        rw [norm_div, RCLike.norm_ofNat]; gcongr
        simpa [norm_mul] using norm_sub_le (1 : ℂ) (2 * Complex.I)
      linarith [Real.pi_gt_three]
  exact ⟨hx_mono, hx_mem, hu_ne, hu_lt, memLSU2_deltaTransform hx_mono hx_mem u,
    funext (invDeltaRecover_reducedDeltaTransform hx_mono hu_ne hu_lt),
    invDeltaIter_self_reducedDeltaTransform hx_mono hu_lt⟩

end RangeAndStepWeighted

end Papers.arxiv_2112_08257

end
