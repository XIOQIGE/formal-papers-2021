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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2112_08257.DeltaDyson
public import Papers.arxiv_2112_08257.DualTransform
public import Papers.arxiv_2112_08257.EulerInverse

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Dual Dyson Expansion, Euler Bridge, and Constant-Mass Pole Recovery

Trigonometric Dyson expansion of the reduced dual nonlinear Fourier transform
$\widehat{\mathcal{F}^D_d}$, atomic inverse linear Fourier and Bohr-mean evaluation of
$\mathcal{C}(\xi)$, cosine-normalized stratum and Euler discrete nonlinear Fourier bridges,
constant-mass pole recovery via $(\mathcal{F}^E)^{-1}$, equidistant primal weight recovery, and an
intended-domain witness in Section 6 of Pavle Saksida, *Discrete nonlinear Fourier transforms and
their inverses*, `arXiv:2112.08257` (`main.tex`), proved under
standard Lean axioms.

## Main declarations

- **Dyson & Bohr mean**: `abs_deltaGap_lt_pi_div_two`, `dualCosProd`, `dualCosProd_eq_deltaCosProd`,
  `dualCosProd_pos`, `dualCosProd_deltaGap_pos`, `dualSinCosProd`,
  `reducedDualDeltaTransform_eq_Icc_altSum`, `reducedDualDeltaTransform_eq_dyson`,
  `reducedDualDeltaTransform_zero_zero_eq_fourierAtomic`,
  `invFourierAtomic_reducedDualDeltaTransform_zero`,
  `tendsto_bohrMean_reducedDualDeltaTransform_zero_zero`.
- **Normalized transform & Euler bridge**: `dualNormalizedTransform_eq_stratum`, `dualEulerLax`,
  `dualEulerPropagator`, `dualEulerPropagator_sub`, `dualNormalizedTransform_eq_eulerTransform`,
  `dualAlphaCoeff`, `dualBetaCoeff`, `dualNormalizedTransform_zero_zero_eq_dft`,
  `dualNormalizedTransform_zero_one_eq_dft`, `dft_symm_I_mul_dualBeta_last`,
  `dft_symm_neg_I_mul_dualBeta_last`.
- **Constant-mass pole & equidistant weight recovery**: `recoverConstantMassGaps`,
  `recoverConstantMassPoles`, `recoverConstantMassGaps_eq`, `recoverConstantMassPoles_eq`,
  `recoverConstantMassPoles_unreduced_eq`, `recoverConstantMassPolesGen`,
  `recoverConstantMassPolesGen_eq`, `recoverEquidistantWeights`, `recoverEquidistantWeights_eq`,
  `exists_intended_domain_dualTransform_witness`.

## Source correspondence

- Section 6 (lines 1176--1298): equidistant primal remark (lines 1176--1183),
  Theorem 3 (lines 1192--1201), dual Dyson expansion (lines 1204--1226),
  $\mathcal{C}(\xi)$ evaluation (lines 1227--1231), normalized stratum expansion
  stratum expansion (lines 1231--1244), dual Euler difference system
  (lines 1245--1257), nonlinear discrete Fourier coefficients (lines 1259--1284),
  and pole recovery (lines 1285--1297). Note lines 1223 and 1236 write upper limit $M - 1$ where
  all degrees $1 \le d \le M$ ($M = N + 1$) appear (matching lines 1267, 1272); line 1252 writes
  $K^G(N, \zeta)$ for $K^G(n, \zeta)$; and in lines 1287, 1291, since $i (-1)^1 = -i$ in
  , $(F^D)^{-1}[i \beta^D](N) = \tan \xi_N$ (`dft_symm_I_mul_dualBeta_last`)
  whereas $-i \beta^D$ gives $-\tan \xi_N$ (`dft_symm_neg_I_mul_dualBeta_last`).

## Formalization Notes

None (Section 6 invokes `invEulerRecover` from `EulerInverse.lean`).
-/

public section

open Complex Filter Finset Function MeasureTheory Set
open scoped Interval Matrix Real Topology

namespace Papers.arxiv_2112_08257

/-! ### 1. Gap Angle Bound, Dual Trigonometric Products, and Dual Dyson Expansion -/

section DualDyson

private lemma norm_neg_I_mul_ofReal (r : ℝ) : ‖-Complex.I * (r : ℂ)‖ = |r| := by
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Every consecutive gap `deltaGap x n` of strictly increasing poles in `(0, 1)` satisfies
`|deltaGap x n| < π / 2` (for all `N : ℕ`, including `N = 0`). -/
theorem abs_deltaGap_lt_pi_div_two {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1) (n : Fin (N + 1)) :
    |deltaGap x n| < Real.pi / 2 := by
  rw [abs_of_pos (deltaGap_pos hx_mono hx_mem n)]
  linarith [deltaGap_le_one hx_mem n, Real.pi_gt_three]

/-- Cosine product $\mathcal{C}(\xi) = \prod_{n=0}^N \cos \xi_n$ of `ξ : Fin (N + 1) → ℝ`. -/
noncomputable def dualCosProd {N : ℕ} (ξ : Fin (N + 1) → ℝ) : ℝ :=
  ∏ n : Fin (N + 1), Real.cos (ξ n)

/-- Definitional unfolding of `dualCosProd`. -/
theorem dualCosProd_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) :
    dualCosProd ξ = ∏ n : Fin (N + 1), Real.cos (ξ n) := by rfl

@[simp, grind =] theorem dualCosProd_zero_vec {N : ℕ} :
    dualCosProd (0 : Fin (N + 1) → ℝ) = 1 := by simp [dualCosProd_def]

/-- Bridge identifying `dualCosProd ξ` with `deltaCosProd (fun n ↦ -I * ξ n)`. -/
theorem dualCosProd_eq_deltaCosProd {N : ℕ} (ξ : Fin (N + 1) → ℝ) :
    dualCosProd ξ = deltaCosProd (fun n ↦ -Complex.I * (ξ n : ℂ)) := by
  rw [dualCosProd_def, deltaCosProd_def]
  exact Finset.prod_congr rfl fun n _ ↦ by rw [norm_neg_I_mul_ofReal, Real.cos_abs]

/-- Strict positivity of `dualCosProd ξ` when `|ξ n| < π / 2` for all `n`. -/
theorem dualCosProd_pos {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : ∀ n, |ξ n| < Real.pi / 2) :
    0 < dualCosProd ξ := by
  rw [dualCosProd_eq_deltaCosProd]
  exact deltaCosProd_pos fun n ↦ by rw [norm_neg_I_mul_ofReal]; exact hξ n

/-- Nonvanishing of `dualCosProd ξ` when `|ξ n| < π / 2` for all `n`. -/
theorem dualCosProd_ne_zero {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : ∀ n, |ξ n| < Real.pi / 2) :
    dualCosProd ξ ≠ 0 := (dualCosProd_pos hξ).ne'

/-- Strict positivity of `dualCosProd (deltaGap x)` for strictly increasing poles in `(0, 1)`. -/
theorem dualCosProd_deltaGap_pos {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1) : 0 < dualCosProd (deltaGap x) :=
  dualCosProd_pos (abs_deltaGap_lt_pi_div_two hx_mono hx_mem)

/-- Mixed sine-cosine product $\mathcal{S}_{n_1, \dots, n_d}(\xi)$. -/
noncomputable def dualSinCosProd {N d : ℕ} (ξ : Fin (N + 1) → ℝ) (f : Fin d → Fin (N + 1)) : ℝ :=
  (∏ k : Fin d, Real.sin (ξ (f k))) *
    ∏ m ∈ Finset.univ.filter (fun m ↦ ∀ k, f k ≠ m), Real.cos (ξ m)

/-- Definitional unfolding of `dualSinCosProd`. -/
theorem dualSinCosProd_def {N d : ℕ} (ξ : Fin (N + 1) → ℝ) (f : Fin d → Fin (N + 1)) :
    dualSinCosProd ξ f = (∏ k : Fin d, Real.sin (ξ (f k))) *
      ∏ m ∈ Finset.univ.filter (fun m ↦ ∀ k, f k ≠ m), Real.cos (ξ m) := by rfl

@[simp, grind =] theorem dualSinCosProd_zero {N : ℕ} (ξ : Fin (N + 1) → ℝ)
    (f : Fin 0 → Fin (N + 1)) : dualSinCosProd ξ f = dualCosProd ξ := by
  simp [dualSinCosProd_def, dualCosProd_def]

@[simp, grind =] theorem dualSinCosProd_one {N : ℕ} (ξ : Fin (N + 1) → ℝ)
    (f : Fin 1 → Fin (N + 1)) :
    dualSinCosProd ξ f = Real.sin (ξ (f 0)) * ∏ m ∈ Finset.univ.erase (f 0), Real.cos (ξ m) := by
  rw [dualSinCosProd_def, Fin.prod_univ_one]; congr 2; ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  exact ⟨fun h ↦ (h 0).symm, fun h k ↦ by fin_cases k; exact h.symm⟩

private lemma mul_sinc_abs_eq_sin (r : ℝ) : r * Real.sinc |r| = Real.sin r := by
  have hsinc : Real.sinc |r| = Real.sinc r := by
    rcases abs_cases r with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  rw [hsinc]
  by_cases hr : r = 0
  · subst hr; simp
  · rw [Real.sinc_of_ne_zero hr, mul_div_cancel₀ _ hr]

private lemma list_prod_complex_smul_pow {α : Type*} (c : α → ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (L : List α) : (L.map fun k ↦ c k • M).prod = (L.map c).prod • M ^ L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.length_cons,
      pow_succ', smul_mul_assoc, mul_smul_comm, smul_smul]

private lemma deltaDysonCoeff_neg_I_mul_eq {N d : ℕ} (ξ : Fin (N + 1) → ℝ)
    (f : Fin d → Fin (N + 1)) :
    deltaDysonCoeff (fun n ↦ -Complex.I * (ξ n : ℂ)) f =
      (dualSinCosProd ξ f : ℂ) • dualLMatrix ^ d := by
  rw [deltaDysonCoeff_def, eulerOrderedOffDiagProd_def]
  have hcos : (∏ m ∈ Finset.univ.filter (fun m ↦ ∀ k, f k ≠ m),
        Real.cos ‖-Complex.I * (ξ m : ℂ)‖) =
      ∏ m ∈ Finset.univ.filter (fun m ↦ ∀ k, f k ≠ m), Real.cos (ξ m) :=
    Finset.prod_congr rfl fun m _ ↦ by rw [norm_neg_I_mul_ofReal, Real.cos_abs]
  have hoff : ∀ n : Fin (N + 1),
      offDiagMatrix ((-Complex.I * (ξ n : ℂ)) * Real.sinc ‖-Complex.I * (ξ n : ℂ)‖) =
        (Real.sin (ξ n) : ℂ) • dualLMatrix := fun n ↦ by
    have h1 : (-Complex.I * (ξ n : ℂ)) * Real.sinc ‖-Complex.I * (ξ n : ℂ)‖ =
        (Real.sin (ξ n) : ℝ) • (-Complex.I) := by
      rw [norm_neg_I_mul_ofReal, Complex.real_smul, ← mul_sinc_abs_eq_sin (ξ n)]; push_cast; ring
    rw [h1, offDiagMatrix_real_smul, ← dualLMatrix_def]; ext i j; simp [Complex.real_smul]
  rw [hcos, List.map_congr_left fun k _ ↦ hoff (f k),
    list_prod_complex_smul_pow (fun k : Fin d ↦ (Real.sin (ξ (f k)) : ℂ)) dualLMatrix _,
    List.length_reverse, List.length_finRange, List.map_reverse, List.prod_reverse,
    ← Fin.prod_univ_def, dualSinCosProd_def]
  ext i j
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_prod]
  ring

/-- Unified alternating-sum trigonometric Dyson expansion of `reducedDualDeltaTransform ξ v ζ`. -/
theorem reducedDualDeltaTransform_eq_Icc_altSum {N : ℕ} (ξ v : Fin (N + 1) → ℝ) (ζ : ℝ) :
    reducedDualDeltaTransform ξ v ζ =
      (dualCosProd ξ : ℂ) • 1 +
        ∑ d ∈ Finset.Icc 1 (N + 1), ∑ f ∈ simplexDomain (N + 1) d,
          phaseMatrix (-2 * altSum (v ∘ f)) ζ * ((dualSinCosProd ξ f : ℂ) • dualLMatrix ^ d) := by
  rw [reducedDualDeltaTransform_eq_reducedDeltaTransform, reducedDeltaTransform_eq_Icc_altSum,
    ← dualCosProd_eq_deltaCosProd]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun f _ ↦ by
    rw [deltaDysonCoeff_neg_I_mul_eq])

/-- Trigonometric Dyson expansion of `reducedDualDeltaTransform ξ v ζ` splitting $d = 1$ and
$2 \le d \le N + 1$. -/
theorem reducedDualDeltaTransform_eq_dyson {N : ℕ} (ξ v : Fin (N + 1) → ℝ) (ζ : ℝ) :
    reducedDualDeltaTransform ξ v ζ =
      (dualCosProd ξ : ℂ) • 1 +
        (∑ n : Fin (N + 1),
          phaseMatrix (-2 * v n) ζ * ((dualSinCosProd ξ ![n] : ℂ) • dualLMatrix)) +
        ∑ d ∈ Finset.Icc 2 (N + 1), ∑ f ∈ simplexDomain (N + 1) d,
          phaseMatrix (-2 * altSum (v ∘ f)) ζ * ((dualSinCosProd ξ f : ℂ) • dualLMatrix ^ d) := by
  rw [reducedDualDeltaTransform_eq_Icc_altSum,
    show Finset.Icc 1 (N + 1) = insert 1 (Finset.Icc 2 (N + 1)) by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), sum_simplexDomain_one, add_assoc]
  congr 2; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (fun _ : Fin 1 ↦ n) = ![n] by ext i; fin_cases i; rfl]; simp

end DualDyson

/-! ### 2. Atomic Linear Inverse Fourier and Bohr-Mean Evaluation of `dualCosProd` -/

section BohrMeanCosProd

private lemma eulerAltMonomial_neg_I_mul_real_even {M : ℕ} (t : Fin M → ℝ) :
    ∀ (k : ℕ) (f : Fin (2 * k) → Fin M),
      eulerAltMonomial (fun n ↦ -Complex.I * (t n : ℂ)) f = ∏ r : Fin (2 * k), (t (f r) : ℂ)
  | 0, _ => by simp
  | k + 1, f => by
    have hlen : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    let w : Fin (2 * k + 1 + 1) → Fin M := f ∘ Fin.cast hlen.symm
    have hw : eulerAltMonomial (fun n ↦ -Complex.I * (t n : ℂ)) f =
        eulerAltMonomial (fun n ↦ -Complex.I * (t n : ℂ)) w :=
      (eulerAltMonomial_comp_cast hlen.symm _ f).symm
    have hprod : (∏ r : Fin (2 * (k + 1)), (t (f r) : ℂ)) = ∏ r, (t (w r) : ℂ) :=
      Fintype.prod_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun _ ↦ rfl
    rw [hw, hprod, ← Fin.snoc_init_self w, eulerAltMonomial_snoc,
      ← Fin.snoc_init_self (Fin.init w), eulerAltMonomial_snoc,
      eulerAltMonomial_neg_I_mul_real_even t k (Fin.init (Fin.init w)),
      Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, RCLike.star_def, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal, neg_neg, ← Complex.ofReal_prod]
    linear_combination
      -(t (w (Fin.last (2 * k + 1))) : ℂ) * (t (Fin.init w (Fin.last (2 * k))) : ℂ) *
        ((∏ i : Fin (2 * k), t (Fin.init (Fin.init w) i) : ℝ) : ℂ) * Complex.I_sq

private lemma matrix_finset_sum_apply_local {α : Type*} (s : Finset α)
    (F : α → Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) : (∑ x ∈ s, F x) i j = ∑ x ∈ s, F x i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

private lemma finsupp_finset_sum_apply {α : Type*} (s : Finset α) (F : α → ℝ →₀ ℂ) (x : ℝ) :
    (∑ a ∈ s, F a) x = ∑ a ∈ s, F a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]

private lemma phaseMatrix_mul_zero_apply (t ζ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    (phaseMatrix t ζ * M) 0 j = Complex.exp (Real.pi * Complex.I * t * ζ) * M 0 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private noncomputable def deltaZeroZeroMeasure {M : ℕ} (x : Fin M → ℝ) (w : Fin M → ℂ) : ℝ →₀ ℂ :=
  Finsupp.single 0 (deltaCosProd w : ℂ) +
    ∑ k ∈ Finset.Icc 1 (M / 2), ∑ f ∈ simplexDomain M (2 * k),
      Finsupp.single (altSum (x ∘ f))
        (((∏ m ∈ Finset.univ.filter (fun m ↦ ∀ r, f r ≠ m), Real.cos ‖w m‖ : ℝ) : ℂ) *
          ((-1 : ℂ) ^ k * eulerAltMonomial (fun n ↦ w n * Real.sinc ‖w n‖) f))

private lemma reducedDeltaTransform_zero_zero_eq_fourierAtomic {M : ℕ} (x : Fin M → ℝ)
    (w : Fin M → ℂ) (z : ℝ) :
    reducedDeltaTransform x w z 0 0 = fourierAtomic (deltaZeroZeroMeasure x w) z := by
  rw [reducedDeltaTransform_eq_Icc_altSum, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, Complex.real_smul, mul_one, deltaZeroZeroMeasure, fourierAtomic_add,
    fourierAtomic_single]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  congr 1; rw [matrix_finset_sum_apply_local,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) Even]
  have hodd : ∑ d ∈ (Finset.Icc 1 M).filter (fun d ↦ ¬ Even d),
      (∑ f ∈ simplexDomain M d, phaseMatrix (-2 * altSum (x ∘ f)) z * deltaDysonCoeff w f) 0 0 =
      0 := by
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    rcases Nat.even_or_odd' d with ⟨m, rfl | rfl⟩
    · exact absurd (even_two_mul m) (Finset.mem_filter.mp hd).2
    · rw [matrix_finset_sum_apply_local]; refine Finset.sum_eq_zero fun f _ ↦ ?_
      have hlen : 2 * m + 1 = 2 * (m + 1) - 1 := by omega
      have hg :=
        (eulerOrderedOffDiagProd_comp_cast hlen.symm (fun n ↦ w n * Real.sinc ‖w n‖) f).symm
      rw [phaseMatrix_mul_zero_apply, deltaDysonCoeff_def, Matrix.smul_apply, hg,
        eulerOrderedOffDiagProd_odd (by omega)]; simp
  rw [hodd, add_zero, fourierAtomic_finset_sum]; symm
  refine Finset.sum_bij (fun k _ ↦ 2 * k) ?_ (fun _ _ _ _ h ↦ by omega) ?_ ?_
  · intro k hk; have hk' := Finset.mem_Icc.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, even_two_mul k⟩
  · intro d hd; rcases (Finset.mem_filter.mp hd).2 with ⟨k, rfl⟩
    have hd' := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    exact ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
  · intro k _
    rw [fourierAtomic_finset_sum, matrix_finset_sum_apply_local]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [fourierAtomic_single, phaseMatrix_mul_zero_apply, deltaDysonCoeff_def, Matrix.smul_apply,
      eulerOrderedOffDiagProd_even, qsuMatrix_zero_zero, Complex.real_smul]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    have hexp : Complex.exp (Real.pi * Complex.I * (-2 * ((altSum (x ∘ f) : ℝ) : ℂ)) * (z : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * ((altSum (x ∘ f) : ℝ) : ℂ) * (z : ℂ)) := by
      congr 1; ring
    rw [hexp]; ring

private lemma deltaZeroZeroMeasure_apply_zero {M : ℕ} {x : Fin M → ℝ} (hx : StrictMono x)
    (w : Fin M → ℂ) : deltaZeroZeroMeasure x w 0 = (deltaCosProd w : ℂ) := by
  rw [deltaZeroZeroMeasure, Finsupp.add_apply, Finsupp.single_eq_same, finsupp_finset_sum_apply]
  suffices ∑ k ∈ Finset.Icc 1 (M / 2), (∑ f ∈ simplexDomain M (2 * k),
      Finsupp.single (altSum (x ∘ f))
        (((∏ m ∈ Finset.univ.filter (fun m ↦ ∀ r, f r ≠ m), Real.cos ‖w m‖ : ℝ) : ℂ) *
          ((-1 : ℂ) ^ k * eulerAltMonomial (fun n ↦ w n * Real.sinc ‖w n‖) f))) 0 = 0 by
    rw [this, add_zero]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [finsupp_finset_sum_apply]; refine Finset.sum_eq_zero fun f hf ↦ Finsupp.single_eq_of_ne ?_
  exact (altSum_even_pos (Finset.mem_Icc.mp hk).1 hx (mem_simplexDomain_iff.mp hf)).ne

private lemma invFourierAtomic_reducedDeltaTransform_zero {M : ℕ} {x : Fin M → ℝ}
    (hx : StrictMono x) (w : Fin M → ℂ) :
    invFourierAtomic (fun z ↦ reducedDeltaTransform x w z 0 0) 0 = (deltaCosProd w : ℂ) := by
  rw [funext (reducedDeltaTransform_zero_zero_eq_fourierAtomic x w), invFourierAtomic_fourierAtomic,
    deltaZeroZeroMeasure_apply_zero hx w]

private lemma deltaZeroZeroMeasure_dual {N : ℕ} (ξ v : Fin (N + 1) → ℝ) :
    deltaZeroZeroMeasure v (fun n ↦ -Complex.I * (ξ n : ℂ)) =
      Finsupp.single 0 (dualCosProd ξ : ℂ) +
        ∑ k ∈ Finset.Icc 1 ((N + 1) / 2), ∑ f ∈ simplexDomain (N + 1) (2 * k),
          Finsupp.single (altSum (v ∘ f)) ((-1 : ℂ) ^ k * (dualSinCosProd ξ f : ℂ)) := by
  rw [deltaZeroZeroMeasure, ← dualCosProd_eq_deltaCosProd]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_)
  congr 1
  have hv : (fun n : Fin (N + 1) ↦ (-Complex.I * (ξ n : ℂ)) * Real.sinc ‖-Complex.I * (ξ n : ℂ)‖) =
      fun n ↦ -Complex.I * (Real.sin (ξ n) : ℂ) := funext fun n ↦ by
    rw [norm_neg_I_mul_ofReal, show -Complex.I * (ξ n : ℂ) * (Real.sinc |ξ n| : ℂ) =
      -Complex.I * (((ξ n * Real.sinc |ξ n|) : ℝ) : ℂ) by push_cast; ring, mul_sinc_abs_eq_sin]
  have hcos : (∏ m ∈ Finset.univ.filter (fun m ↦ ∀ r, f r ≠ m),
      Real.cos ‖-Complex.I * (ξ m : ℂ)‖) =
      ∏ m ∈ Finset.univ.filter (fun m ↦ ∀ r, f r ≠ m), Real.cos (ξ m) :=
    Finset.prod_congr rfl fun m _ ↦ by rw [norm_neg_I_mul_ofReal, Real.cos_abs]
  rw [hv, eulerAltMonomial_neg_I_mul_real_even, hcos, dualSinCosProd_def, Complex.ofReal_mul,
    Complex.ofReal_prod, Complex.ofReal_prod]; ring

/-- Explicit atomic Fourier representation of `reducedDualDeltaTransform ξ v ζ 0 0`. -/
theorem reducedDualDeltaTransform_zero_zero_eq_fourierAtomic {N : ℕ} (ξ v : Fin (N + 1) → ℝ)
    (ζ : ℝ) :
    reducedDualDeltaTransform ξ v ζ 0 0 =
      fourierAtomic
        (Finsupp.single 0 (dualCosProd ξ : ℂ) +
          ∑ k ∈ Finset.Icc 1 ((N + 1) / 2), ∑ f ∈ simplexDomain (N + 1) (2 * k),
            Finsupp.single (altSum (v ∘ f)) ((-1 : ℂ) ^ k * (dualSinCosProd ξ f : ℂ))) ζ := by
  rw [reducedDualDeltaTransform_eq_reducedDeltaTransform,
    reducedDeltaTransform_zero_zero_eq_fourierAtomic, deltaZeroZeroMeasure_dual]

/-- Evaluating `invFourierAtomic` at `0` on `ζ ↦ reducedDualDeltaTransform ξ v ζ 0 0` recovers
`dualCosProd ξ` whenever `StrictMono v`. -/
theorem invFourierAtomic_reducedDualDeltaTransform_zero {N : ℕ} (ξ : Fin (N + 1) → ℝ)
    {v : Fin (N + 1) → ℝ} (hv : StrictMono v) :
    invFourierAtomic (fun ζ ↦ reducedDualDeltaTransform ξ v ζ 0 0) 0 = (dualCosProd ξ : ℂ) := by
  have h : (fun ζ ↦ reducedDualDeltaTransform ξ v ζ 0 0) =
      fun ζ ↦ reducedDeltaTransform v (fun n ↦ -Complex.I * (ξ n : ℂ)) ζ 0 0 :=
    funext fun ζ ↦
      congrFun (congrFun (reducedDualDeltaTransform_eq_reducedDeltaTransform ξ v ζ) 0) 0
  rw [h, invFourierAtomic_reducedDeltaTransform_zero hv, dualCosProd_eq_deltaCosProd]

/-- Bohr-mean limit $\lim_{T \to \infty} (2T)^{-1} \int_{-T}^T
\widehat{\mathcal{F}^D_d}[\xi, v](\zeta)_{0, 0}\,d\zeta = \mathcal{C}(\xi)$ for `StrictMono v`. -/
theorem tendsto_bohrMean_reducedDualDeltaTransform_zero_zero {N : ℕ} (ξ : Fin (N + 1) → ℝ)
    {v : Fin (N + 1) → ℝ} (hv : StrictMono v) :
    Tendsto (fun T : ℝ ↦
        ((2 * T : ℝ) : ℂ)⁻¹ * ∫ ζ in -T..T, reducedDualDeltaTransform ξ v ζ 0 0)
      atTop (𝓝 (dualCosProd ξ : ℂ)) := by
  have hlim := tendsto_bohrMean_fourierAtomic
    (deltaZeroZeroMeasure v (fun n ↦ -Complex.I * (ξ n : ℂ))) 0
  rw [deltaZeroZeroMeasure_apply_zero hv, ← dualCosProd_eq_deltaCosProd] at hlim
  refine hlim.congr fun T ↦ congrArg (_ * ·) (intervalIntegral.integral_congr fun ζ _ ↦ ?_)
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  rw [reducedDualDeltaTransform_eq_reducedDeltaTransform,
    reducedDeltaTransform_zero_zero_eq_fourierAtomic]

end BohrMeanCosProd

/-! ### 3. Cosine-Normalized Dual Transform, Dual Difference IVP, and Euler Bridge -/

section NormalizedAndEulerBridge

private lemma inv_dualCosProd_mul_dualSinCosProd {N d : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : ∀ n, |ξ n| < Real.pi / 2) {f : Fin d → Fin (N + 1)} (hf : Injective f) :
    (dualCosProd ξ)⁻¹ * dualSinCosProd ξ f = ∏ k : Fin d, Real.tan (ξ (f k)) := by
  let S : Finset (Fin (N + 1)) := Finset.univ.image f
  have hcompl : Finset.univ.filter (fun m ↦ ∀ k, f k ≠ m) = Finset.univ \ S := by ext m; simp [S]
  have hsplit : dualCosProd ξ = (∏ k : Fin d, Real.cos (ξ (f k))) *
      ∏ m ∈ Finset.univ.filter (fun m ↦ ∀ k, f k ≠ m), Real.cos (ξ m) := by
    rw [dualCosProd_def, hcompl,
      ← Finset.prod_image (f := fun m ↦ Real.cos (ξ m)) (fun _ _ _ _ h ↦ hf h), mul_comm]
    exact (Finset.prod_sdiff (Finset.subset_univ S)).symm
  have hrest_ne : (∏ m ∈ Finset.univ.filter (fun m ↦ ∀ k, f k ≠ m), Real.cos (ξ m)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp (hξ m)).1], (abs_lt.mp (hξ m)).2⟩).ne'
  have hcancel : ∀ a b c : ℝ, b ≠ 0 → (a * b)⁻¹ * (c * b) = a⁻¹ * c := fun a b c hb ↦ by
    rw [mul_inv, show a⁻¹ * b⁻¹ * (c * b) = a⁻¹ * c * (b⁻¹ * b) by ring,
      inv_mul_cancel₀ hb, mul_one]
  rw [dualSinCosProd_def, hsplit, hcancel _ _ _ hrest_ne, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [Real.tan_eq_sin_div_cos, div_eq_inv_mul]

/-- Stratum expansion of the cosine-normalized reduced dual transform $\mathcal{H}[w](\zeta)$ at
the canonical constant-mass grid $v_n = n / (N + 1)$ (`|ξ n| < π / 2`). -/
theorem dualNormalizedTransform_eq_stratum {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : ∀ n, |ξ n| < Real.pi / 2) (ζ : ℝ) :
    (dualCosProd ξ : ℂ)⁻¹ •
      reducedDualDeltaTransform ξ (fun n : Fin (N + 1) ↦ (n : ℝ) / ((N + 1 : ℕ) : ℝ)) ζ =
    1 + ∑ l ∈ Finset.range (N + 1),
      phaseMatrix (-2 * ((l : ℝ) / ((N + 1 : ℕ) : ℝ))) ζ *
        ∑ d ∈ Finset.Icc 1 (N + 1),
          ((∑ f ∈ simplexStratum (N + 1) d (l : ℤ),
            ∏ k : Fin d, Real.tan (ξ (f k))) : ℂ) • dualLMatrix ^ d := by
  have hc_ne : (dualCosProd ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (dualCosProd_ne_zero hξ)
  rw [reducedDualDeltaTransform_eq_Icc_altSum, smul_add, smul_smul, inv_mul_cancel₀ hc_ne,
    one_smul]
  congr 1; rw [Finset.smul_sum]
  have hd_eq : ∀ d ∈ Finset.Icc 1 (N + 1),
      (dualCosProd ξ : ℂ)⁻¹ • ∑ f ∈ simplexDomain (N + 1) d,
          phaseMatrix (-2 * altSum ((fun n : Fin (N + 1) ↦ (n : ℝ) / ((N + 1 : ℕ) : ℝ)) ∘ f)) ζ *
            ((dualSinCosProd ξ f : ℂ) • dualLMatrix ^ d) =
      ∑ l ∈ Finset.range (N + 1), phaseMatrix (-2 * ((l : ℝ) / ((N + 1 : ℕ) : ℝ))) ζ *
        (((∑ f ∈ simplexStratum (N + 1) d (l : ℤ), ∏ k : Fin d, Real.tan (ξ (f k))) : ℂ) •
          dualLMatrix ^ d) := fun d hd ↦ by
    rw [Finset.smul_sum,
      sum_simplexDomain_eq_sum_simplexStratum (Nat.succ_pos N) (Finset.mem_Icc.mp hd).1]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_smul, Finset.mul_sum]; refine Finset.sum_congr rfl fun f hf ↦ ?_
    obtain ⟨hf_mono, hf_sum⟩ := mem_simplexStratum_iff.mp hf
    have halt : altSum ((fun n : Fin (N + 1) ↦ (n : ℝ) / ((N + 1 : ℕ) : ℝ)) ∘ f) =
        (l : ℝ) / ((N + 1 : ℕ) : ℝ) := by
      rw [show ((fun n : Fin (N + 1) ↦ (n : ℝ) / ((N + 1 : ℕ) : ℝ)) ∘ f) =
          (((N + 1 : ℕ) : ℝ)⁻¹) • fun k : Fin d ↦ ((f k : ℤ) : ℝ) by ext k; simp [div_eq_inv_mul],
        altSum_smul, altSum_intCast, hf_sum, Int.cast_natCast, smul_eq_mul, div_eq_inv_mul]
    rw [halt, ← mul_smul_comm, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      inv_dualCosProd_mul_dualSinCosProd hξ hf_mono.injective, Complex.ofReal_prod]
  rw [Finset.sum_congr rfl hd_eq, Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm

/-- Dual discrete Euler Lax matrix
$K^G(n, z) = \mathrm{offDiagMatrix}(-e^{-2 \pi i n z / (N + 1)} i \tan \xi_n)$. -/
noncomputable def dualEulerLax {N : ℕ} (ξ : Fin (N + 1) → ℝ) (n : Fin (N + 1))
    (z : ZMod (N + 1)) : Matrix (Fin 2) (Fin 2) ℂ :=
  offDiagMatrix (-Complex.exp
    (-2 * Real.pi * Complex.I * (n : ℝ) * (z.val : ℝ) / ((N + 1 : ℕ) : ℂ)) *
    Complex.I * Real.tan (ξ n))

/-- Definitional unfolding of `dualEulerLax`. -/
theorem dualEulerLax_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (n : Fin (N + 1)) (z : ZMod (N + 1)) :
    dualEulerLax ξ n z = offDiagMatrix (-Complex.exp
      (-2 * Real.pi * Complex.I * (n : ℝ) * (z.val : ℝ) / ((N + 1 : ℕ) : ℂ)) *
      Complex.I * Real.tan (ξ n)) := by rfl

@[simp, grind =] theorem dualEulerLax_apply_zero_zero {N : ℕ} (ξ : Fin (N + 1) → ℝ)
    (n : Fin (N + 1)) (z : ZMod (N + 1)) : dualEulerLax ξ n z 0 0 = 0 := by simp [dualEulerLax_def]
@[simp, grind =] theorem dualEulerLax_apply_zero_one {N : ℕ} (ξ : Fin (N + 1) → ℝ)
    (n : Fin (N + 1)) (z : ZMod (N + 1)) :
    dualEulerLax ξ n z 0 1 = -Complex.exp
      (-2 * Real.pi * Complex.I * (n : ℝ) * (z.val : ℝ) / ((N + 1 : ℕ) : ℂ)) *
      Complex.I * Real.tan (ξ n) := by simp [dualEulerLax_def]
@[simp, grind =] theorem dualEulerLax_apply_one_zero {N : ℕ} (ξ : Fin (N + 1) → ℝ)
    (n : Fin (N + 1)) (z : ZMod (N + 1)) :
    dualEulerLax ξ n z 1 0 = -Complex.exp
      (2 * Real.pi * Complex.I * (n : ℝ) * (z.val : ℝ) / ((N + 1 : ℕ) : ℂ)) *
      Complex.I * Real.tan (ξ n) := by
  rw [dualEulerLax_def, offDiagMatrix_one_zero]
  simp only [RCLike.star_def, map_mul, map_neg, ← Complex.exp_conj, Complex.conj_ofReal]
  have hconj : (starRingEnd ℂ)
      (-2 * Real.pi * Complex.I * (n : ℝ) * (z.val : ℝ) / ((N + 1 : ℕ) : ℂ)) =
      2 * Real.pi * Complex.I * (n : ℝ) * (z.val : ℝ) / ((N + 1 : ℕ) : ℂ) := by simp [map_ofNat]
  rw [hconj, Complex.conj_I]; ring
@[simp, grind =] theorem dualEulerLax_apply_one_one {N : ℕ} (ξ : Fin (N + 1) → ℝ)
    (n : Fin (N + 1)) (z : ZMod (N + 1)) : dualEulerLax ξ n z 1 1 = 0 := by simp [dualEulerLax_def]

private lemma ofReal_smul_qsuMatrix_zero (r : ℝ) (b : ℂ) :
    (r : ℂ) • qsuMatrix 0 b = qsuMatrix 0 ((r : ℂ) * b) := by
  have h : (r : ℂ) • qsuMatrix 0 b = r • qsuMatrix 0 b := by ext i j; simp [Complex.real_smul]
  rw [h, qsuMatrix_real_smul, smul_zero, Complex.real_smul]

private lemma one_add_dualEulerLax_eq_eulerStepMatrix {N : ℕ} (ξ : Fin (N + 1) → ℝ)
    (n : Fin (N + 1)) (z : ZMod (N + 1)) :
    1 + dualEulerLax ξ n z =
      eulerStepMatrix
        (fun m : Fin (N + 1) ↦ -Complex.I * ((N + 1 : ℕ) : ℂ) * Real.tan (ξ m)) n z := by
  have hM : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  rw [eulerStepMatrix_def, eulerGaugeLax_def, eulerPhaseMatrix_def, phaseMatrix_def,
    dualEulerLax_def, offDiagMatrix_def, offDiagMatrix_def, qsuMatrix_mul]
  congr 1; simp only [mul_zero, sub_zero, zero_mul, add_zero]
  rw [← Complex.ofReal_natCast (N + 1), ← Complex.ofReal_inv, ofReal_smul_qsuMatrix_zero]
  congr 1
  have hexp : Complex.exp (Real.pi * Complex.I *
      ((((-2 * (n : ℤ) : ℤ) : ℝ) / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((z.val : ℕ) : ℝ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℝ) * (z.val : ℝ) / ((N + 1 : ℕ) : ℂ)) := by
    congr 1; push_cast; ring
  rw [hexp, Complex.ofReal_inv, Complex.ofReal_natCast]; field_simp [hM]; push_cast; ring

/-- Dual difference propagator $\Psi(n, z)$ solving $\Psi(0, z) = I$ and
$\Psi(n + 1, z) - \Psi(n, z) = K^G(n, z) \Psi(n, z)$ for `n < N + 1`. -/
noncomputable def dualEulerPropagator {N : ℕ} (ξ : Fin (N + 1) → ℝ) (z : ZMod (N + 1)) :
    ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | n + 1 =>
      if hn : n < N + 1 then (1 + dualEulerLax ξ ⟨n, hn⟩ z) * dualEulerPropagator ξ z n
      else dualEulerPropagator ξ z n

@[simp, grind =] theorem dualEulerPropagator_zero {N : ℕ} (ξ : Fin (N + 1) → ℝ)
    (z : ZMod (N + 1)) : dualEulerPropagator ξ z 0 = 1 := by rfl

/-- One-step recurrence for `dualEulerPropagator`. -/
theorem dualEulerPropagator_succ {N : ℕ} (ξ : Fin (N + 1) → ℝ) (z : ZMod (N + 1)) (n : ℕ) :
    dualEulerPropagator ξ z (n + 1) =
      if hn : n < N + 1 then (1 + dualEulerLax ξ ⟨n, hn⟩ z) * dualEulerPropagator ξ z n
      else dualEulerPropagator ξ z n := by rfl

/-- Forward finite-difference equation $\Psi(n + 1, z) - \Psi(n, z) = K^G(n, z) \Psi(n, z)$. -/
theorem dualEulerPropagator_sub {N : ℕ} (ξ : Fin (N + 1) → ℝ) (z : ZMod (N + 1)) {n : ℕ}
    (hn : n < N + 1) :
    dualEulerPropagator ξ z (n + 1) - dualEulerPropagator ξ z n =
      dualEulerLax ξ ⟨n, hn⟩ z * dualEulerPropagator ξ z n := by
  simp [dualEulerPropagator_succ, hn, add_mul, one_mul]

/-- Exact agreement between `dualEulerPropagator` and `eulerPropagator` with potential
$w_m = -i (N + 1) \tan \xi_m$. -/
theorem dualEulerPropagator_eq_eulerPropagator {N : ℕ} (ξ : Fin (N + 1) → ℝ) (z : ZMod (N + 1))
    (n : ℕ) :
    dualEulerPropagator ξ z n =
      eulerPropagator
        (fun m : Fin (N + 1) ↦ -Complex.I * ((N + 1 : ℕ) : ℂ) * Real.tan (ξ m)) z n := by
  induction n with
  | zero => rw [dualEulerPropagator_zero, eulerPropagator_zero]
  | succ n ih =>
    rw [dualEulerPropagator_succ, eulerPropagator_succ, ih]
    split_ifs with hn <;> [rw [one_add_dualEulerLax_eq_eulerStepMatrix]; rfl]

/-- Exact bridge identifying the cosine-normalized reduced dual transform $\mathcal{H}[w](z)$ on
`ZMod (N + 1)` with `eulerTransform` of $n \mapsto -i (N + 1) \tan \xi_n$ (`|ξ n| < π / 2`). -/
theorem dualNormalizedTransform_eq_eulerTransform {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : ∀ n, |ξ n| < Real.pi / 2) (z : ZMod (N + 1)) :
    (dualCosProd ξ : ℂ)⁻¹ • reducedDualDeltaTransform ξ
      (fun n : Fin (N + 1) ↦ (n : ℝ) / ((N + 1 : ℕ) : ℝ)) (z.val : ℝ) =
    eulerTransform (fun n : Fin (N + 1) ↦ -Complex.I * ((N + 1 : ℕ) : ℂ) * Real.tan (ξ n)) z := by
  have hw : ∀ n : Fin (N + 1), ‖-Complex.I * (ξ n : ℂ)‖ < Real.pi / 2 := fun n ↦ by
    rw [norm_neg_I_mul_ofReal]; exact hξ n
  have hM : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  rw [dualCosProd_eq_deltaCosProd, reducedDualDeltaTransform_eq_reducedDeltaTransform,
    inv_deltaCosProd_smul_reducedDeltaTransform _ hw,
    ← eulerTransform_eq_equidistant_dyson
      (fun n : Fin (N + 1) ↦ -Complex.I * ((N + 1 : ℕ) : ℂ) * Real.tan (ξ n)) z]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_)
  refine congrArg (phaseMatrix _ _ * ·) (congrArg (eulerOrderedOffDiagProd · f) (funext fun n ↦ ?_))
  rw [norm_neg_I_mul_ofReal]
  calc (Real.cos |ξ n| : ℂ)⁻¹ * (-Complex.I * (ξ n : ℂ) * (Real.sinc |ξ n| : ℂ))
    _ = -Complex.I * ((((Real.cos |ξ n|)⁻¹ * (ξ n * Real.sinc |ξ n|) : ℝ) : ℂ)) := by
        push_cast; ring
    _ = (((N + 1 : ℕ) : ℂ)⁻¹) * (-Complex.I * ((N + 1 : ℕ) : ℂ) * Real.tan (ξ n)) := by
        rw [inv_cos_mul_sinc_eq_tan (ξ n)]; field_simp [hM]

/-- Dual nonlinear discrete Fourier coefficient $\widehat{\alpha}^D(l)$ (`l : ZMod (N + 1)`). -/
noncomputable def dualAlphaCoeff {N : ℕ} (ξ : Fin (N + 1) → ℝ) (l : ZMod (N + 1)) : ℂ :=
  (if l = 0 then (1 : ℂ) else 0) + ∑ k ∈ Finset.Icc 1 ((N + 1) / 2), (-1 : ℂ) ^ k *
    ∑ f ∈ simplexStratum (N + 1) (2 * k) (l.val : ℤ), ∏ r : Fin (2 * k), (Real.tan (ξ (f r)) : ℂ)

/-- Definitional unfolding of `dualAlphaCoeff`. -/
theorem dualAlphaCoeff_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (l : ZMod (N + 1)) :
    dualAlphaCoeff ξ l = (if l = 0 then (1 : ℂ) else 0) +
      ∑ k ∈ Finset.Icc 1 ((N + 1) / 2), (-1 : ℂ) ^ k *
        ∑ f ∈ simplexStratum (N + 1) (2 * k) (l.val : ℤ),
          ∏ r : Fin (2 * k), (Real.tan (ξ (f r)) : ℂ) := by rfl

/-- Dual nonlinear discrete Fourier coefficient $\mathcal{S}_r(l)$ (`l : ZMod (N + 1)`). -/
noncomputable def dualBetaCoeff {N : ℕ} (ξ : Fin (N + 1) → ℝ) (l : ZMod (N + 1)) : ℂ :=
  ∑ k ∈ Finset.Icc 1 ((N + 2) / 2), Complex.I * (-1 : ℂ) ^ k *
    ∑ f ∈ simplexStratum (N + 1) (2 * k - 1) (l.val : ℤ),
      ∏ r : Fin (2 * k - 1), (Real.tan (ξ (f r)) : ℂ)

/-- Definitional unfolding of `dualBetaCoeff`. -/
theorem dualBetaCoeff_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (l : ZMod (N + 1)) :
    dualBetaCoeff ξ l = ∑ k ∈ Finset.Icc 1 ((N + 2) / 2), Complex.I * (-1 : ℂ) ^ k *
      ∑ f ∈ simplexStratum (N + 1) (2 * k - 1) (l.val : ℤ),
        ∏ r : Fin (2 * k - 1), (Real.tan (ξ (f r)) : ℂ) := by rfl

private lemma eulerAltMonomial_neg_I_mul_real_odd {M k : ℕ} (hk : 1 ≤ k) (t : Fin M → ℝ)
    (f : Fin (2 * k - 1) → Fin M) :
    eulerAltMonomial (fun n ↦ -Complex.I * (t n : ℂ)) f =
      -Complex.I * ∏ r : Fin (2 * k - 1), (t (f r) : ℂ) := by
  have hlen : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
  let w : Fin (2 * (k - 1) + 1) → Fin M := f ∘ Fin.cast hlen
  have hw : eulerAltMonomial (fun n ↦ -Complex.I * (t n : ℂ)) f =
      eulerAltMonomial (fun n ↦ -Complex.I * (t n : ℂ)) w :=
    (eulerAltMonomial_comp_cast hlen _ f).symm
  have hprod : (∏ r : Fin (2 * k - 1), (t (f r) : ℂ)) = ∏ r, (t (w r) : ℂ) :=
    Fintype.prod_equiv (Fin.castOrderIso hlen.symm).toEquiv _ _ fun _ ↦ rfl
  rw [hw, hprod, ← Fin.snoc_init_self w, eulerAltMonomial_snoc,
    eulerAltMonomial_neg_I_mul_real_even t (k - 1) (Fin.init w), Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, RCLike.star_def, map_prod, Complex.conj_ofReal]
  ring

private lemma eulerAltMonomial_scaled {M d : ℕ} (c : ℝ) (v : Fin M → ℂ) (f : Fin d → Fin M) :
    eulerAltMonomial (fun n ↦ (c : ℂ) * v n) f = (c : ℂ) ^ d * eulerAltMonomial v f := by
  rw [eulerAltMonomial_def, eulerAltMonomial_def]
  have hite : ∀ r : Fin d,
      (if Even (d - 1 - (r : ℕ)) then (c : ℂ) * v (f r) else star ((c : ℂ) * v (f r))) =
        (c : ℂ) * (if Even (d - 1 - (r : ℕ)) then v (f r) else star (v (f r))) := fun r ↦ by
    split_ifs <;> simp [RCLike.star_def, Complex.conj_ofReal]
  simp_rw [hite]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact agreement `dualAlphaCoeff ξ = eulerAlphaCoeff (fun n ↦ -I * (N + 1) * tan (ξ n))`. -/
theorem dualAlphaCoeff_eq_eulerAlphaCoeff {N : ℕ} (ξ : Fin (N + 1) → ℝ) :
    dualAlphaCoeff ξ =
      eulerAlphaCoeff (fun n : Fin (N + 1) ↦ -Complex.I * ((N + 1 : ℕ) : ℂ) * Real.tan (ξ n)) := by
  have hM : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  ext l; rw [dualAlphaCoeff_def, eulerAlphaCoeff_def]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hsc : (fun n : Fin (N + 1) ↦ -Complex.I * ((N + 1 : ℕ) : ℂ) * (Real.tan (ξ n) : ℂ)) =
      fun n ↦ (((N + 1 : ℕ) : ℝ) : ℂ) * (-Complex.I * (Real.tan (ξ n) : ℂ)) := by ext n; simp; ring
  rw [hsc, eulerAltMonomial_scaled, eulerAltMonomial_neg_I_mul_real_even, Complex.ofReal_natCast,
    mul_assoc ((-1 : ℂ) ^ k), ← mul_assoc ((((N + 1 : ℕ) : ℂ)⁻¹) ^ (2 * k)),
    ← mul_pow, inv_mul_cancel₀ hM, one_pow, one_mul]

/-- Exact agreement `dualBetaCoeff ξ = eulerBetaCoeff (fun n ↦ -I * (N + 1) * tan (ξ n))`. -/
theorem dualBetaCoeff_eq_eulerBetaCoeff {N : ℕ} (ξ : Fin (N + 1) → ℝ) :
    dualBetaCoeff ξ =
      eulerBetaCoeff (fun n : Fin (N + 1) ↦ -Complex.I * ((N + 1 : ℕ) : ℂ) * Real.tan (ξ n)) := by
  have hM : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  ext l; rw [dualBetaCoeff_def, eulerBetaCoeff_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hsc : (fun n : Fin (N + 1) ↦ -Complex.I * ((N + 1 : ℕ) : ℂ) * (Real.tan (ξ n) : ℂ)) =
      fun n ↦ (((N + 1 : ℕ) : ℝ) : ℂ) * (-Complex.I * (Real.tan (ξ n) : ℂ)) := by ext n; simp; ring
  rw [hsc, eulerAltMonomial_scaled, eulerAltMonomial_neg_I_mul_real_odd (Finset.mem_Icc.mp hk).1,
    Complex.ofReal_natCast]
  have hpow : (-1 : ℂ) ^ k = (-1 : ℂ) ^ (k - 1) * (-1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by have := (Finset.mem_Icc.mp hk).1; omega, pow_succ]
  rw [hpow, mul_assoc ((-1 : ℂ) ^ (k - 1)),
    ← mul_assoc ((((N + 1 : ℕ) : ℂ)⁻¹) ^ (2 * k - 1)), ← mul_pow, inv_mul_cancel₀ hM, one_pow]
  ring

/-- The $(0, 0)$ entry $\alpha^D(z)$ of the normalized dual transform equals
`ZMod.dft (dualAlphaCoeff ξ) z`. -/
theorem dualNormalizedTransform_zero_zero_eq_dft {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : ∀ n, |ξ n| < Real.pi / 2) (z : ZMod (N + 1)) :
    ((dualCosProd ξ : ℂ)⁻¹ • reducedDualDeltaTransform ξ
      (fun n : Fin (N + 1) ↦ (n : ℝ) / ((N + 1 : ℕ) : ℝ)) (z.val : ℝ)) 0 0 =
    ZMod.dft (dualAlphaCoeff ξ) z := by
  rw [dualNormalizedTransform_eq_eulerTransform hξ z, dualAlphaCoeff_eq_eulerAlphaCoeff,
    eulerTransform_zero_zero_eq_dft]

/-- The $(0, 1)$ entry $\beta^D(z)$ of the normalized dual transform equals
`ZMod.dft (dualBetaCoeff ξ) z`. -/
theorem dualNormalizedTransform_zero_one_eq_dft {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : ∀ n, |ξ n| < Real.pi / 2) (z : ZMod (N + 1)) :
    ((dualCosProd ξ : ℂ)⁻¹ • reducedDualDeltaTransform ξ
      (fun n : Fin (N + 1) ↦ (n : ℝ) / ((N + 1 : ℕ) : ℝ)) (z.val : ℝ)) 0 1 =
    ZMod.dft (dualBetaCoeff ξ) z := by
  rw [dualNormalizedTransform_eq_eulerTransform hξ z, dualBetaCoeff_eq_eulerBetaCoeff,
    eulerTransform_zero_one_eq_dft]

/-- Top-stratum collapse `dualBetaCoeff ξ N = -I * tan (ξ (Fin.last N))`. -/
theorem dualBetaCoeff_last {N : ℕ} (ξ : Fin (N + 1) → ℝ) :
    dualBetaCoeff ξ (N : ZMod (N + 1)) = -Complex.I * (Real.tan (ξ (Fin.last N)) : ℂ) := by
  have hM : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  rw [dualBetaCoeff_eq_eulerBetaCoeff, show (N : ZMod (N + 1)) = ((N + 1 - 1 : ℕ) : ZMod (N + 1))
    by simp, eulerBetaCoeff_last]
  have hfin : (⟨N + 1 - 1, Nat.sub_lt (NeZero.pos (N + 1)) zero_lt_one⟩ : Fin (N + 1)) =
      Fin.last N := by ext; simp [Fin.last]
  rw [hfin]; field_simp [hM]

/-- Applying `ZMod.dft.symm` to $z \mapsto i \beta^D(z)$ at index `N` isolates $+\tan \xi_N$. -/
theorem dft_symm_I_mul_dualBeta_last {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : ∀ n, |ξ n| < Real.pi / 2) :
    ZMod.dft.symm (fun z : ZMod (N + 1) ↦
      Complex.I * ((dualCosProd ξ : ℂ)⁻¹ • reducedDualDeltaTransform ξ
        (fun n : Fin (N + 1) ↦ (n : ℝ) / ((N + 1 : ℕ) : ℝ)) (z.val : ℝ)) 0 1)
      (N : ZMod (N + 1)) = (Real.tan (ξ (Fin.last N)) : ℂ) := by
  have hfun : (fun z : ZMod (N + 1) ↦
      Complex.I * ((dualCosProd ξ : ℂ)⁻¹ • reducedDualDeltaTransform ξ
        (fun n : Fin (N + 1) ↦ (n : ℝ) / ((N + 1 : ℕ) : ℝ)) (z.val : ℝ)) 0 1) =
      Complex.I • ZMod.dft (dualBetaCoeff ξ) :=
    funext fun z ↦ by rw [Pi.smul_apply, smul_eq_mul, dualNormalizedTransform_zero_one_eq_dft hξ z]
  rw [hfun, map_smul, LinearEquiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, dualBetaCoeff_last]
  linear_combination -(Real.tan (ξ (Fin.last N)) : ℂ) * Complex.I_sq

/-- Applying `ZMod.dft.symm` to $z \mapsto -i \beta^D(z)$ at index `N` yields $-\tan \xi_N$. -/
theorem dft_symm_neg_I_mul_dualBeta_last {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : ∀ n, |ξ n| < Real.pi / 2) :
    ZMod.dft.symm (fun z : ZMod (N + 1) ↦
      -Complex.I * ((dualCosProd ξ : ℂ)⁻¹ • reducedDualDeltaTransform ξ
        (fun n : Fin (N + 1) ↦ (n : ℝ) / ((N + 1 : ℕ) : ℝ)) (z.val : ℝ)) 0 1)
      (N : ZMod (N + 1)) = -(Real.tan (ξ (Fin.last N)) : ℂ) := by
  have hneg : (fun z : ZMod (N + 1) ↦
      -Complex.I * ((dualCosProd ξ : ℂ)⁻¹ • reducedDualDeltaTransform ξ
        (fun n : Fin (N + 1) ↦ (n : ℝ) / ((N + 1 : ℕ) : ℝ)) (z.val : ℝ)) 0 1) =
      -(fun z : ZMod (N + 1) ↦ Complex.I * ((dualCosProd ξ : ℂ)⁻¹ • reducedDualDeltaTransform ξ
        (fun n : Fin (N + 1) ↦ (n : ℝ) / ((N + 1 : ℕ) : ℝ)) (z.val : ℝ)) 0 1) :=
    funext fun z ↦ by rw [Pi.neg_apply, neg_mul]
  rw [hneg, map_neg, Pi.neg_apply, dft_symm_I_mul_dualBeta_last hξ]

end NormalizedAndEulerBridge

/-! ### 4. Constant-Mass Pole Recovery, Equidistant Primal Recovery, and `N = 2` Witness -/

section ConstantMassAndEquidistantRecovery

/-- Gap recovery functional extracting $\xi_n$ (`n : Fin (N + 1)`) from $\mathcal{B}$ via
`invFourierAtomic` at `0` followed by `invEulerRecover` on `ZMod (N + 1)`. -/
noncomputable def recoverConstantMassGaps {N : ℕ} (B : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (n : Fin (N + 1)) : ℝ :=
  let c : ℂ := invFourierAtomic (fun ζ ↦ B ζ 0 0) 0
  let H : ZMod (N + 1) → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦ c⁻¹ • B (z.val : ℝ)
  Real.arctan ((Complex.I * invEulerRecover H n / ((N + 1 : ℕ) : ℂ)).re)

/-- Definitional unfolding of `recoverConstantMassGaps`. -/
theorem recoverConstantMassGaps_def {N : ℕ} (B : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (n : Fin (N + 1)) :
    recoverConstantMassGaps B n = Real.arctan ((Complex.I *
      invEulerRecover (fun z : ZMod (N + 1) ↦
        (invFourierAtomic (fun ζ ↦ B ζ 0 0) 0)⁻¹ • B (z.val : ℝ)) n /
      ((N + 1 : ℕ) : ℂ)).re) := by rfl

/-- Pole recovery functional reconstructing $x_m = \sum_{j \le m} \xi_j$ (`m : Fin N`). -/
noncomputable def recoverConstantMassPoles {N : ℕ} (B : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (m : Fin N) : ℝ :=
  cumulPole (recoverConstantMassGaps B) m.castSucc.succ

/-- Definitional unfolding of `recoverConstantMassPoles`. -/
theorem recoverConstantMassPoles_def {N : ℕ} (B : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (m : Fin N) :
    recoverConstantMassPoles B m = cumulPole (recoverConstantMassGaps B) m.castSucc.succ := by rfl

@[simp, grind =] theorem recoverConstantMassPoles_apply {N : ℕ}
    (B : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (m : Fin N) :
    recoverConstantMassPoles B m = cumulPole (recoverConstantMassGaps B) m.castSucc.succ := by rfl

private lemma strictMono_canonicalGrid (N : ℕ) :
    StrictMono (fun n : Fin (N + 1) ↦ (n : ℝ) / ((N + 1 : ℕ) : ℝ)) :=
  fun _ _ hab ↦ div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by positivity)

/-- Exact gap recovery via $(\mathcal{F}^E)^{-1}$ for the canonical constant-mass reduced dual
transform (`StrictMono x`, `x n ∈ (0, 1)`). -/
theorem recoverConstantMassGaps_eq {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1) :
    recoverConstantMassGaps (reducedDualDeltaTransform (deltaGap x)
      (fun n ↦ cumulMass 0 (fun _ : Fin N ↦ (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) n.castSucc)) =
      deltaGap x := by
  have hgrid : (fun n : Fin (N + 1) ↦
      cumulMass 0 (fun _ : Fin N ↦ (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) n.castSucc) =
      fun n : Fin (N + 1) ↦ (n : ℝ) / ((N + 1 : ℕ) : ℝ) :=
    funext fun n ↦ cumulMass_zero_const_inv n.castSucc
  have hξ := abs_deltaGap_lt_pi_div_two hx_mono hx_mem
  have hM : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  rw [hgrid]; ext n
  rw [recoverConstantMassGaps_def,
    invFourierAtomic_reducedDualDeltaTransform_zero (deltaGap x) (strictMono_canonicalGrid N),
    funext (dualNormalizedTransform_eq_eulerTransform hξ), invEulerRecover_eulerTransform]
  have halg : Complex.I * (-Complex.I * ((N + 1 : ℕ) : ℂ) * (Real.tan (deltaGap x n) : ℂ)) /
      ((N + 1 : ℕ) : ℂ) = (Real.tan (deltaGap x n) : ℂ) := by
    have hI : Complex.I * -Complex.I = 1 := by linear_combination -Complex.I_sq
    rw [show Complex.I * (-Complex.I * ((N + 1 : ℕ) : ℂ) * (Real.tan (deltaGap x n) : ℂ)) =
        (Complex.I * -Complex.I) * (((N + 1 : ℕ) : ℂ) * (Real.tan (deltaGap x n) : ℂ)) by ring,
      hI, one_mul, mul_div_cancel_left₀ _ hM]
  rw [halg, Complex.ofReal_re]
  exact Real.arctan_tan (abs_lt.mp (hξ n)).1 (abs_lt.mp (hξ n)).2

/-- Constant-mass pole recovery theorem: for strictly increasing poles in `(0, 1)` and constant
Dirac mass $u_c = 1 / (N + 1)$ (`u₀ = 0`), `recoverConstantMassPoles` reconstructs `x` exactly. -/
theorem recoverConstantMassPoles_eq {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1) :
    recoverConstantMassPoles (reducedDualDeltaTransform (deltaGap x)
      (fun n ↦ cumulMass 0 (fun _ : Fin N ↦ (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) n.castSucc)) = x := by
  ext m
  rw [recoverConstantMassPoles_def, recoverConstantMassGaps_eq hx_mono hx_mem, cumulPole_deltaGap,
    deltaExtPole_succ_castSucc]

/-- Direct recovery of `x` from the unreduced forward dual transform
$\mathcal{F}^D_d[\Delta x, u_c]$ via conjugation by `dualConjMatrix` and left phase stripping. -/
theorem recoverConstantMassPoles_unreduced_eq {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1) :
    let D := dualDeltaTransform (deltaGap x) 0 (fun _ : Fin N ↦ (1 : ℝ) / ((N + 1 : ℕ) : ℝ))
    recoverConstantMassPoles
      (fun ζ ↦ phaseMatrix (-1) ζ * (dualConjMatrix⁻¹ * D (-ζ) * dualConjMatrix)) = x := by
  intro D
  have hred : (fun ζ ↦ phaseMatrix (-1) ζ * (dualConjMatrix⁻¹ * D (-ζ) * dualConjMatrix)) =
      reducedDualDeltaTransform (deltaGap x)
        (fun n ↦ cumulMass 0 (fun _ : Fin N ↦ (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) n.castSucc) := by
    ext ζ i j
    have hc := conjDualDeltaTransform_eq (deltaGap x) 0
      (fun _ : Fin N ↦ (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) ζ
    rw [conjDualDeltaTransform_def] at hc
    change (phaseMatrix (-1) ζ * (dualConjMatrix⁻¹ * D (-ζ) * dualConjMatrix)) i j = _
    rw [hc, ← mul_assoc, phaseMatrix_mul_phaseMatrix, neg_add_cancel, phaseMatrix_zero_left,
      one_mul]
  rw [hred, recoverConstantMassPoles_eq hx_mono hx_mem]

/-- General constant-mass pole recovery functional for arbitrary initial mass `u₀ : ℝ` and positive
constant Dirac mass `uc : ℝ`, stripping `adPhase u₀` and rescaling frequency by `(N + 1) * uc`. -/
noncomputable def recoverConstantMassPolesGen {N : ℕ} (u₀ uc : ℝ)
    (B : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (m : Fin N) : ℝ :=
  recoverConstantMassPoles
    (fun ζ ↦ adPhase u₀ (ζ / (((N + 1 : ℕ) : ℝ) * uc)) (B (ζ / (((N + 1 : ℕ) : ℝ) * uc)))) m

/-- Definitional unfolding of `recoverConstantMassPolesGen`. -/
theorem recoverConstantMassPolesGen_def {N : ℕ} (u₀ uc : ℝ)
    (B : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (m : Fin N) :
    recoverConstantMassPolesGen u₀ uc B m = recoverConstantMassPoles
      (fun ζ ↦ adPhase u₀ (ζ / (((N + 1 : ℕ) : ℝ) * uc)) (B (ζ / (((N + 1 : ℕ) : ℝ) * uc)))) m := by
  rfl

private lemma phaseMatrix_mul_div_scale (t c ζ : ℝ) (hc : c ≠ 0) :
    phaseMatrix (t * c) (ζ / c) = phaseMatrix t ζ := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  rw [phaseMatrix_def, phaseMatrix_def]; congr 2; push_cast; field_simp [hcC]

private lemma adPhase_mul_div_scale (t c ζ : ℝ) (hc : c ≠ 0) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    adPhase (t * c) (ζ / c) M = adPhase t ζ M := by
  rw [adPhase_def, adPhase_def, show -(t * c) = (-t) * c by ring,
    phaseMatrix_mul_div_scale t c ζ hc, phaseMatrix_mul_div_scale (-t) c ζ hc]

/-- Exact pole recovery for arbitrary initial mass `u₀ : ℝ` and arbitrary constant Dirac mass
`0 < uc` (`StrictMono x`, `x n ∈ (0, 1)`). -/
theorem recoverConstantMassPolesGen_eq {N : ℕ} (u₀ : ℝ) {uc : ℝ} (huc : 0 < uc) {x : Fin N → ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1) :
    recoverConstantMassPolesGen u₀ uc (reducedDualDeltaTransform (deltaGap x)
      (fun n ↦ cumulMass u₀ (fun _ : Fin N ↦ uc) n.castSucc)) = x := by
  have hscale_ne : (((N + 1 : ℕ) : ℝ) * uc) ≠ 0 := by positivity
  have hM_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have htrans : (fun ζ : ℝ ↦
      adPhase u₀ (ζ / (((N + 1 : ℕ) : ℝ) * uc)) (reducedDualDeltaTransform (deltaGap x)
        (fun n ↦ cumulMass u₀ (fun _ : Fin N ↦ uc) n.castSucc) (ζ / (((N + 1 : ℕ) : ℝ) * uc)))) =
      reducedDualDeltaTransform (deltaGap x)
        (fun n ↦ cumulMass 0 (fun _ : Fin N ↦ (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) n.castSucc) := by
    funext ζ
    rw [reducedDualDeltaTransform_def, adPhase_list_prod, List.map_map,
      reducedDualDeltaTransform_def]
    congr 1; refine List.map_congr_left fun n _ ↦ ?_
    rw [Function.comp_apply, cumulMass_const_castSucc, ← adPhase_add_left,
      show u₀ + -(u₀ + (n : ℝ) * uc) = -((n : ℝ) / ((N + 1 : ℕ) : ℝ)) * (((N + 1 : ℕ) : ℝ) * uc)
        by field_simp [hM_ne]; ring,
      adPhase_mul_div_scale _ _ ζ hscale_ne, cumulMass_zero_const_inv n.castSucc, Fin.val_castSucc]
  ext m; rw [recoverConstantMassPolesGen_def, htrans, recoverConstantMassPoles_eq hx_mono hx_mem]

/-- Equidistant primal weight recovery functional reconstructing `u : Fin N → ℂ` (`‖u m‖ < π / 2`)
from `F = deltaTransform (fun m : Fin N ↦ (m + 1) / (N + 1)) u`. -/
noncomputable def recoverEquidistantWeights {N : ℕ} (F : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (m : Fin N) : ℂ :=
  let Fr : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦ phaseMatrix (-1) z * F z
  let c : ℂ := invFourierAtomic (fun z ↦ Fr z 0 0) 0
  let q : ℂ := invEulerRecover (fun z : ZMod (N + 1) ↦ c⁻¹ • Fr (z.val : ℝ)) m.succ /
    ((N + 1 : ℕ) : ℂ)
  ((Real.arctan ‖q‖ / ‖q‖ : ℝ) : ℂ) * q

/-- Definitional unfolding of `recoverEquidistantWeights`. -/
theorem recoverEquidistantWeights_def {N : ℕ} (F : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (m : Fin N) :
    recoverEquidistantWeights F m =
      (let q : ℂ := invEulerRecover (fun z : ZMod (N + 1) ↦
          (invFourierAtomic (fun ζ ↦ (phaseMatrix (-1) ζ * F ζ) 0 0) 0)⁻¹ •
            (phaseMatrix (-1) (z.val : ℝ) * F (z.val : ℝ))) m.succ / ((N + 1 : ℕ) : ℂ)
       ((Real.arctan ‖q‖ / ‖q‖ : ℝ) : ℂ) * q) := by rfl

private lemma reducedDeltaTransform_equidistant_eq_cons_zero {N : ℕ} (u : Fin N → ℂ) (z : ℝ) :
    reducedDeltaTransform (fun m : Fin N ↦ ((m : ℝ) + 1) / ((N + 1 : ℕ) : ℝ)) u z =
      reducedDeltaTransform (fun n : Fin (N + 1) ↦ (n : ℝ) / ((N + 1 : ℕ) : ℝ))
        (Fin.cons 0 u) z := by
  rw [reducedDeltaTransform_def, reducedDeltaTransform_def, List.finRange_succ, List.reverse_cons,
    List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
    ← List.map_reverse, List.map_map]
  simp only [Fin.cons_zero, rotMatrix_zero, adPhase_one, mul_one]
  exact congrArg _ (List.map_congr_left fun m _ ↦ by simp [Function.comp_apply])

private lemma arctan_div_norm_mul_tan_vec {u : ℂ} (hu : ‖u‖ < Real.pi / 2) :
    let q : ℂ := (Real.cos ‖u‖ : ℂ)⁻¹ * (u * Real.sinc ‖u‖)
    ((Real.arctan ‖q‖ / ‖q‖ : ℝ) : ℂ) * q = u := by
  intro q
  by_cases hu0 : u = 0
  · subst hu0; simp [q]
  · have hr_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hcos_pos : 0 < Real.cos ‖u‖ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu⟩
    have hsin_pos : 0 < Real.sin ‖u‖ :=
      Real.sin_pos_of_pos_of_lt_pi hr_pos (by linarith [Real.pi_pos])
    have htan_pos : 0 < Real.tan ‖u‖ := by rw [Real.tan_eq_sin_div_cos]; positivity
    have hreal : (Real.cos ‖u‖)⁻¹ * Real.sinc ‖u‖ = Real.tan ‖u‖ / ‖u‖ := by
      rw [Real.sinc_of_ne_zero hr_pos.ne', Real.tan_eq_sin_div_cos]
      field_simp [hcos_pos.ne', hr_pos.ne']
    have hq_eq : q = ((Real.tan ‖u‖ / ‖u‖ : ℝ) : ℂ) * u := by
      simp only [q, ← hreal, Complex.ofReal_mul, Complex.ofReal_inv]; ring
    have hq_norm : ‖q‖ = Real.tan ‖u‖ := by
      rw [hq_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hr_pos.ne']
    have harctan : Real.arctan ‖q‖ = ‖u‖ := by
      rw [hq_norm]; exact Real.arctan_tan (by linarith [Real.pi_pos]) hu
    rw [harctan, hq_norm, hq_eq, ← mul_assoc, ← Complex.ofReal_mul,
      div_mul_div_cancel₀ htan_pos.ne', div_self hr_pos.ne', Complex.ofReal_one, one_mul]

/-- Exact recovery of complex weights `u : Fin N → ℂ` (`‖u m‖ < π / 2`) at equidistant interior
poles $x_m = (m + 1) / (N + 1)$ via $(\mathcal{F}^E)^{-1}$ on `ZMod (N + 1)`. -/
theorem recoverEquidistantWeights_eq {N : ℕ} {u : Fin N → ℂ} (hu : ∀ m, ‖u m‖ < Real.pi / 2) :
    recoverEquidistantWeights
      (deltaTransform (fun m : Fin N ↦ ((m : ℝ) + 1) / ((N + 1 : ℕ) : ℝ)) u) = u := by
  let x_eq : Fin N → ℝ := fun m ↦ ((m : ℝ) + 1) / ((N + 1 : ℕ) : ℝ)
  have hx_mono : StrictMono x_eq := fun a b hab ↦
    div_lt_div_of_pos_right (by linarith [show (a : ℝ) < (b : ℝ) from Nat.cast_lt.mpr hab])
      (by positivity)
  have hx_mem : ∀ m : Fin N, x_eq m ∈ Ioo (0 : ℝ) 1 := fun m ↦
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.succ_lt_succ m.isLt)⟩
  let u' : Fin (N + 1) → ℂ := Fin.cons 0 u
  have hu' : ∀ n : Fin (N + 1), ‖u' n‖ < Real.pi / 2 :=
    Fin.cases (by simp [u', Real.pi_pos]) fun m ↦ by simpa [u'] using hu m
  have hM : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  have hFr : (fun z : ℝ ↦ phaseMatrix (-1) z * deltaTransform x_eq u z) =
      reducedDeltaTransform (fun n : Fin (N + 1) ↦ (n : ℝ) / ((N + 1 : ℕ) : ℝ)) u' :=
    funext fun z ↦ by
      rw [phaseMatrix_neg_one_mul_deltaTransform hx_mono hx_mem u z,
        reducedDeltaTransform_equidistant_eq_cons_zero]
  have hFr00 : (fun ζ : ℝ ↦ (phaseMatrix (-1) ζ * deltaTransform x_eq u ζ) 0 0) =
      fun ζ ↦ reducedDeltaTransform (fun n : Fin (N + 1) ↦ (n : ℝ) / ((N + 1 : ℕ) : ℝ)) u' ζ 0 0 :=
    funext fun ζ ↦ congrFun (congrFun (congrFun hFr ζ) 0) 0
  have hH : (fun z : ZMod (N + 1) ↦
      (deltaCosProd u' : ℂ)⁻¹ •
        reducedDeltaTransform (fun n : Fin (N + 1) ↦ (n : ℝ) / ((N + 1 : ℕ) : ℝ)) u' (z.val : ℝ)) =
      eulerTransform (fun n : Fin (N + 1) ↦
        ((N + 1 : ℕ) : ℂ) * ((Real.cos ‖u' n‖ : ℂ)⁻¹ * (u' n * Real.sinc ‖u' n‖))) :=
    funext fun z ↦ by
      rw [inv_deltaCosProd_smul_reducedDeltaTransform _ hu' (z.val : ℝ),
        ← eulerTransform_eq_equidistant_dyson
          (fun n : Fin (N + 1) ↦
            ((N + 1 : ℕ) : ℂ) * ((Real.cos ‖u' n‖ : ℂ)⁻¹ * (u' n * Real.sinc ‖u' n‖))) z]
      refine congrArg (1 + ·) (Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_)
      refine congrArg (phaseMatrix _ _ * ·)
        (congrArg (eulerOrderedOffDiagProd · f) (funext fun n ↦ ?_))
      rw [inv_mul_cancel_left₀ hM]
  ext m; change recoverEquidistantWeights (deltaTransform x_eq u) m = u m
  rw [recoverEquidistantWeights_def, hFr00,
    invFourierAtomic_reducedDeltaTransform_zero (strictMono_canonicalGrid N) u']
  have harg : (fun z : ZMod (N + 1) ↦ (deltaCosProd u' : ℂ)⁻¹ •
        (phaseMatrix (-1) (z.val : ℝ) * deltaTransform x_eq u (z.val : ℝ))) =
      eulerTransform (fun n : Fin (N + 1) ↦
        ((N + 1 : ℕ) : ℂ) * ((Real.cos ‖u' n‖ : ℂ)⁻¹ * (u' n * Real.sinc ‖u' n‖))) := by
    rw [← hH]; funext z; rw [congrFun hFr (z.val : ℝ)]
  have hu'_succ : u' m.succ = u m := by simp [u']
  rw [harg, invEulerRecover_eulerTransform, hu'_succ, mul_div_cancel_left₀ _ hM]
  exact arctan_div_norm_mul_tan_vec (hu m)

/-- Concrete intended-domain witness at $N = 2$ with non-equidistant poles
$x = (1 / 5, 3 / 4) \in (0, 1)^2$ (`Δx = (1/5, 11/20, 1/4)`) and constant positive Dirac masses
$u = (1 / 3, 1 / 3)$ satisfying $\sum_m u_m = 2 / 3 < 1$. -/
theorem exists_intended_domain_dualTransform_witness :
    ∃ (x u : Fin 2 → ℝ),
      StrictMono x ∧ (∀ m, x m ∈ Ioo (0 : ℝ) 1) ∧
      (∀ m, 0 < u m) ∧ (∑ m : Fin 2, u m) < 1 ∧
      deltaGap x 0 ≠ deltaGap x 1 ∧
      MemLSU2 (dualDeltaTransform (deltaGap x) 0 u) ∧
      recoverConstantMassPoles
        (reducedDualDeltaTransform (deltaGap x) (fun n ↦ cumulMass 0 u n.castSucc)) = x := by
  let x : Fin 2 → ℝ := ![1 / 5, 3 / 4]
  let u : Fin 2 → ℝ := ![1 / 3, 1 / 3]
  have hx_mono : StrictMono x := by
    rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; norm_num [x]
  have hx_mem : ∀ m : Fin 2, x m ∈ Ioo (0 : ℝ) 1 := fun m ↦ by fin_cases m <;> norm_num [x]
  have hu_pos : ∀ m : Fin 2, 0 < u m := fun m ↦ by fin_cases m <;> norm_num [u]
  have hu_sum : (∑ m : Fin 2, u m) < 1 := by simp [Fin.sum_univ_two, u]; norm_num
  have hgap : deltaGap x 0 ≠ deltaGap x 1 := by
    have h0 : deltaGap x 0 = 1 / 5 := by rw [deltaGap_zero_of_pos (by decide)]; norm_num [x]
    have h1 : deltaGap x 1 = 11 / 20 := by
      simpa [x] using (deltaGap_succ_of_lt x ⟨0, by decide⟩).trans (by norm_num [x])
    rw [h0, h1]; norm_num
  have hu_eq : u = fun _ : Fin 2 ↦ (1 : ℝ) / ((2 + 1 : ℕ) : ℝ) := by
    ext m; fin_cases m <;> norm_num [u]
  refine ⟨x, u, hx_mono, hx_mem, hu_pos, hu_sum, hgap,
    memLSU2_dualDeltaTransform (deltaGap x) 0 u, ?_⟩
  rw [hu_eq]; exact recoverConstantMassPoles_eq hx_mono hx_mem

end ConstantMassAndEquidistantRecovery

end Papers.arxiv_2112_08257

end
