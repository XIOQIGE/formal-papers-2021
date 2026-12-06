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

public import Papers.arxiv_2112_08257.DeltaDyson
public import Papers.arxiv_2112_08257.EulerInverse

import Mathlib.Data.Nat.Choose.Sum

/-!
# Signed Trigonometric Dyson Measures and Atom Isolation for $\mathcal{F}^D_r$

Signed trigonometric Dyson coefficients $\mathcal{S}_f(u)$, even and odd trigonometric spectral
parts $A[u](z)$ and $B[u](z)$, atomic linear inverse Fourier measures `deltaAlphaMeasure` and
`deltaBetaMeasure`, support cardinality bound $2^{N - 1}$, and zero-atom and rightmost-atom
isolation in Section 4 of Pavle Saksida, *Discrete nonlinear Fourier transforms and their
inverses*, `arXiv:2112.08257` (`main.tex`), proved under standard
Lean axioms.

## Main declarations

- **Signed trigonometric products & atomic Fourier measures**: `deltaSignedProd`,
  `deltaSignedProd_polar`, `deltaDysonCoeff_even`, `deltaDysonCoeff_odd`, `deltaEvenPart`,
  `deltaOddPart`, `reducedDeltaTransform_eq_qsuMatrix`, `deltaAlphaMeasure`, `deltaBetaMeasure`,
  `fourierAtomic_deltaAlphaMeasure`, `fourierAtomic_deltaBetaMeasure`,
  `invFourierAtomic_reducedDeltaTransform_zero_zero`,
  `invFourierAtomic_reducedDeltaTransform_zero_one`, `deltaBetaMeasure_eq_last_add`,
  `card_support_deltaBetaMeasure_le`.
- **Atom isolation at `0` and `x_{N - 1}`**: `deltaAlphaMeasure_apply_zero`,
  `nonneg_of_mem_support_deltaAlphaMeasure`, `zero_mem_support_deltaAlphaMeasure`,
  `min'_support_deltaAlphaMeasure`, `not_altSum_lt_last_two`,
  `le_last_of_mem_support_deltaBetaMeasure`, `deltaBetaMeasure_apply_last`,
  `last_mem_support_deltaBetaMeasure`, `max'_support_deltaBetaMeasure`.

## Source correspondence

- Section 4, Lemma 1 (lines 663--691; proved in `AlternatingSums.lean`
  and applied here in `le_last_of_mem_support_deltaBetaMeasure` and `deltaBetaMeasure_apply_last`)
  and proof of Theorem 1 (, ,
  , lines 693--765).

## Formalization Notes

- **Section 4, Lemma 1 (lines 663--671) & intermediate proof displays**:
  At $k = 1$ and $n_1 = N$, the singleton alternating sum equals $x_N$ rather than satisfying
  strict inequality (`not_altSum_lt_last_two`), while all other odd tuples satisfy strict
  inequality (`altSum_odd_lt_last`) so the top pole $x_{N - 1}$ is isolated cleanly in
  `deltaBetaMeasure_apply_last`. In the intermediate proof equations,
  (line 705) omits the imaginary unit $i$ in $e^{i (-1)^{d - k} \phi_{n_k}}$, line 713 writes
  $\mathcal{C}(u) - \overline{A[u](z)}$ for $\mathcal{C}(u) + \overline{A[u](z)}$, and
   (lines 724--725) writes $n_{2k}$ for $n_{2k - 2}$.
-/

public section

open Complex Filter Finset Function MeasureTheory Set
open scoped Interval Matrix Real Topology

namespace Papers.arxiv_2112_08257

private lemma finsupp_finset_sum_apply {ι : Type*} (s : Finset ι) (g : ι → ℝ →₀ ℂ) (y : ℝ) :
    (∑ i ∈ s, g i) y = ∑ i ∈ s, g i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]

private lemma card_support_finset_sum_le {ι : Type*} (s : Finset ι) (g : ι → ℝ →₀ ℂ) :
    (∑ i ∈ s, g i).support.card ≤ ∑ i ∈ s, (g i).support.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Finset.card_le_card Finsupp.support_add).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _))

private lemma qsuMatrix_finset_sum {ι : Type*} (s : Finset ι) (a b : ι → ℂ) :
    (∑ i ∈ s, qsuMatrix (a i) (b i)) = qsuMatrix (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, ih, qsuMatrix_add, Finset.sum_insert hi, Finset.sum_insert hi]

private lemma phaseMatrix_neg_two_mul_qsuMatrix (y z : ℝ) (a b : ℂ) :
    phaseMatrix (-2 * y) z * qsuMatrix a b =
      qsuMatrix (Complex.exp (-2 * Real.pi * Complex.I * y * z) * a)
        (Complex.exp (-2 * Real.pi * Complex.I * y * z) * b) := by
  rw [phaseMatrix_def, qsuMatrix_mul]
  simp only [zero_mul, sub_zero]
  congr 1 <;> (congr 2; push_cast; ring)

private lemma sinc_norm_pos_of_lt_pi_div_two {w : ℂ} (hw : ‖w‖ < Real.pi / 2) :
    0 < Real.sinc ‖w‖ := by
  rcases eq_or_lt_of_le (norm_nonneg w) with h0 | hpos
  · rw [← h0]; simp
  · rw [Real.sinc_of_ne_zero hpos.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos])) hpos

/-! ### 1. Signed Trigonometric Products, Even/Odd Parts, and Atomic Fourier Measures -/

section SignedProductsAndMeasures

/-- Signed trigonometric Dyson scalar
$\mathcal{S}_f(u) = M(u\,\mathrm{sinc}\,\|u\|, f) \prod_{m \notin \mathrm{range}(f)} \cos \|u_m\|$
associated with an index tuple `f : Fin d → Fin N`. -/
noncomputable def deltaSignedProd {N d : ℕ} (u : Fin N → ℂ) (f : Fin d → Fin N) : ℂ :=
  eulerAltMonomial (fun n ↦ u n * Real.sinc ‖u n‖) f *
    ∏ m ∈ Finset.univ.filter (fun m ↦ ∀ k, f k ≠ m), (Real.cos ‖u m‖ : ℂ)

/-- Definitional unfolding of `deltaSignedProd`. -/
theorem deltaSignedProd_def {N d : ℕ} (u : Fin N → ℂ) (f : Fin d → Fin N) :
    deltaSignedProd u f =
      eulerAltMonomial (fun n ↦ u n * Real.sinc ‖u n‖) f *
        ∏ m ∈ Finset.univ.filter (fun m ↦ ∀ k, f k ≠ m), (Real.cos ‖u m‖ : ℂ) := by rfl

@[simp, grind =] theorem deltaSignedProd_zero {N : ℕ} (u : Fin N → ℂ) (f : Fin 0 → Fin N) :
    deltaSignedProd u f = (deltaCosProd u : ℂ) := by
  simp [deltaSignedProd_def, deltaCosProd_def]

@[simp, grind =] theorem deltaSignedProd_one {N : ℕ} (u : Fin N → ℂ) (f : Fin 1 → Fin N) :
    deltaSignedProd u f =
      u (f 0) * Real.sinc ‖u (f 0)‖ *
        ∏ m ∈ Finset.univ.erase (f 0), (Real.cos ‖u m‖ : ℂ) := by
  rw [deltaSignedProd_def, eulerAltMonomial_one]
  congr 2; ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  exact ⟨fun h ↦ (h 0).symm, fun h k ↦ by fin_cases k; exact h.symm⟩

/-- Reindexing `deltaSignedProd` along `Fin.cast` preserves its value. -/
theorem deltaSignedProd_comp_cast {N d₁ d₂ : ℕ} (h : d₁ = d₂) (u : Fin N → ℂ)
    (f : Fin d₂ → Fin N) : deltaSignedProd u (f ∘ Fin.cast h) = deltaSignedProd u f := by
  subst h; rfl

/-- Polar-coordinate representation
$\mathcal{S}_f(r e^{i \varphi}) = \bigl(\prod_{k=0}^{d-1} e^{i (-1)^{d - 1 - k} \varphi_{f(k)}}
\sin r_{f(k)}\bigr) \prod_{m \notin \mathrm{range}(f)} \cos r_m$ for nonnegative radii `r`. -/
theorem deltaSignedProd_polar {N d : ℕ} {u : Fin N → ℂ} {r φ : Fin N → ℝ}
    (hr : ∀ n, 0 ≤ r n) (hu : ∀ n, u n = (r n : ℂ) * Complex.exp (Complex.I * φ n))
    (f : Fin d → Fin N) :
    deltaSignedProd u f =
      (∏ k : Fin d,
        Complex.exp (Complex.I * (-1 : ℂ) ^ (d - 1 - (k : ℕ)) * φ (f k)) *
          Real.sin (r (f k))) *
        ∏ m ∈ Finset.univ.filter (fun m ↦ ∀ k, f k ≠ m), (Real.cos (r m) : ℂ) := by
  have hnorm : ∀ m : Fin N, ‖u m‖ = r m := fun m ↦ by
    rw [hu m, norm_mul, Complex.norm_of_nonneg (hr m), mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsinc : ∀ m : Fin N,
      u m * Real.sinc ‖u m‖ = Complex.exp (Complex.I * φ m) * Real.sin (r m) := fun m ↦ by
    have h01 := congrArg (fun M ↦ M 0 1) (rotMatrix_polar (φ := φ m) (hr m))
    simp only [rotMatrix_zero_one, qsuMatrix_zero_one, ← hu m] at h01
    exact h01
  rw [deltaSignedProd_def, eulerAltMonomial_def]
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [hsinc (f k)]
    by_cases he : Even (d - 1 - (k : ℕ))
    · have he' := he
      rcases he with ⟨q, hq⟩
      have hp : (-1 : ℂ) ^ (d - 1 - (k : ℕ)) = 1 := by
        rw [hq, ← two_mul, pow_mul, neg_one_sq, one_pow]
      simp only [he', ↓reduceIte, hp, mul_one]
    · rcases Nat.even_or_odd' (d - 1 - (k : ℕ)) with ⟨q, hq | hq⟩
      · exact absurd ⟨q, by omega⟩ he
      · have hp : (-1 : ℂ) ^ (d - 1 - (k : ℕ)) = -1 := by
          rw [hq, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
        simp only [he, ↓reduceIte, hp, mul_neg, mul_one, RCLike.star_def, map_mul,
          Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
  · refine Finset.prod_congr rfl fun m _ ↦ by rw [hnorm m]

/-- Even-degree ordered trigonometric Dyson block
$\mathcal{V}_f(u) = \mathrm{qsuMatrix}((-1)^k \mathcal{S}_f(u), 0)$ for
`f : Fin (2 * k) → Fin N`. -/
theorem deltaDysonCoeff_even {N k : ℕ} (u : Fin N → ℂ) (f : Fin (2 * k) → Fin N) :
    deltaDysonCoeff u f = qsuMatrix ((-1 : ℂ) ^ k * deltaSignedProd u f) 0 := by
  rw [deltaDysonCoeff_def, eulerOrderedOffDiagProd_even, qsuMatrix_real_smul, smul_zero,
    Complex.real_smul, deltaSignedProd_def, Complex.ofReal_prod]
  congr 1; ring

/-- Odd-degree ordered trigonometric Dyson block
$\mathcal{V}_f(u) = \mathrm{qsuMatrix}(0, (-1)^{k - 1} \mathcal{S}_f(u))$ for `1 ≤ k` and
`f : Fin (2 * k - 1) → Fin N`. -/
theorem deltaDysonCoeff_odd {N k : ℕ} (hk : 1 ≤ k) (u : Fin N → ℂ)
    (f : Fin (2 * k - 1) → Fin N) :
    deltaDysonCoeff u f = qsuMatrix 0 ((-1 : ℂ) ^ (k - 1) * deltaSignedProd u f) := by
  rw [deltaDysonCoeff_def, eulerOrderedOffDiagProd_odd hk, offDiagMatrix_def,
    qsuMatrix_real_smul, smul_zero, Complex.real_smul, deltaSignedProd_def, Complex.ofReal_prod]
  congr 1; ring

/-- Non-constant diagonal trigonometric part $A[u](z)$ summing the positive even-degree Dyson
terms of $\mathcal{F}^D_r[u](z)$. -/
noncomputable def deltaEvenPart {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) (z : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 (N / 2), (-1 : ℂ) ^ k *
    ∑ f ∈ simplexDomain N (2 * k),
      Complex.exp (-2 * Real.pi * Complex.I * altSum (x ∘ f) * z) * deltaSignedProd u f

/-- Definitional unfolding of `deltaEvenPart`. -/
theorem deltaEvenPart_def {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) (z : ℝ) :
    deltaEvenPart x u z =
      ∑ k ∈ Finset.Icc 1 (N / 2), (-1 : ℂ) ^ k *
        ∑ f ∈ simplexDomain N (2 * k),
          Complex.exp (-2 * Real.pi * Complex.I * altSum (x ∘ f) * z) *
            deltaSignedProd u f := by rfl

/-- Off-diagonal trigonometric part $B[u](z)$ summing the odd-degree Dyson terms of
$\mathcal{F}^D_r[u](z)$. -/
noncomputable def deltaOddPart {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) (z : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 ((N + 1) / 2), (-1 : ℂ) ^ (k - 1) *
    ∑ f ∈ simplexDomain N (2 * k - 1),
      Complex.exp (-2 * Real.pi * Complex.I * altSum (x ∘ f) * z) * deltaSignedProd u f

/-- Definitional unfolding of `deltaOddPart`. -/
theorem deltaOddPart_def {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) (z : ℝ) :
    deltaOddPart x u z =
      ∑ k ∈ Finset.Icc 1 ((N + 1) / 2), (-1 : ℂ) ^ (k - 1) *
        ∑ f ∈ simplexDomain N (2 * k - 1),
          Complex.exp (-2 * Real.pi * Complex.I * altSum (x ∘ f) * z) *
            deltaSignedProd u f := by rfl

/-- Quaternionic `qsuMatrix` decomposition
$\mathcal{F}^D_r[u](z) = \mathrm{qsuMatrix}(\mathcal{C}(u) + A[u](z), B[u](z))$. -/
theorem reducedDeltaTransform_eq_qsuMatrix {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) (z : ℝ) :
    reducedDeltaTransform x u z =
      qsuMatrix ((deltaCosProd u : ℂ) + deltaEvenPart x u z) (deltaOddPart x u z) := by
  rw [reducedDeltaTransform_eq_Icc_altSum,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Even]
  have h0 : (deltaCosProd u : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      qsuMatrix (deltaCosProd u : ℂ) 0 := by
    rw [← qsuMatrix_one_zero_eq, qsuMatrix_real_smul, smul_zero, Complex.real_smul, mul_one]
  have heven :
      (∑ d ∈ (Finset.Icc 1 N).filter Even, ∑ f ∈ simplexDomain N d,
        phaseMatrix (-2 * altSum (x ∘ f)) z * deltaDysonCoeff u f) =
      qsuMatrix (deltaEvenPart x u z) 0 := by
    rw [deltaEvenPart_def]
    symm
    have hbij :
        (∑ k ∈ Finset.Icc 1 (N / 2),
          qsuMatrix ((-1 : ℂ) ^ k * ∑ f ∈ simplexDomain N (2 * k),
            Complex.exp (-2 * Real.pi * Complex.I * altSum (x ∘ f) * z) *
              deltaSignedProd u f) 0) =
        ∑ d ∈ (Finset.Icc 1 N).filter Even, ∑ f ∈ simplexDomain N d,
          phaseMatrix (-2 * altSum (x ∘ f)) z * deltaDysonCoeff u f := by
      refine Finset.sum_bij (fun k _ ↦ 2 * k) ?_ (fun _ _ _ _ h ↦ by omega) ?_ ?_
      · intro k hk
        have hk' := Finset.mem_Icc.mp hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, even_two_mul k⟩
      · intro d hd
        rcases (Finset.mem_filter.mp hd).2 with ⟨k, rfl⟩
        have hd' := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
        exact ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
      · intro k _
        simp_rw [deltaDysonCoeff_even, phaseMatrix_neg_two_mul_qsuMatrix, mul_zero]
        rw [qsuMatrix_finset_sum, Finset.sum_const_zero, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun f _ ↦ by ring
    rw [← hbij, qsuMatrix_finset_sum, Finset.sum_const_zero]
  have hodd :
      (∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ Even d), ∑ f ∈ simplexDomain N d,
        phaseMatrix (-2 * altSum (x ∘ f)) z * deltaDysonCoeff u f) =
      qsuMatrix 0 (deltaOddPart x u z) := by
    rw [deltaOddPart_def]
    symm
    have hbij :
        (∑ k ∈ Finset.Icc 1 ((N + 1) / 2),
          qsuMatrix 0 ((-1 : ℂ) ^ (k - 1) * ∑ f ∈ simplexDomain N (2 * k - 1),
            Complex.exp (-2 * Real.pi * Complex.I * altSum (x ∘ f) * z) *
              deltaSignedProd u f)) =
        ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ Even d), ∑ f ∈ simplexDomain N d,
          phaseMatrix (-2 * altSum (x ∘ f)) z * deltaDysonCoeff u f := by
      refine Finset.sum_bij (fun k _ ↦ 2 * k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        have hk' := Finset.mem_Icc.mp hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          fun ⟨m, hm⟩ ↦ by omega⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := (Finset.mem_Icc.mp hk₁).1; have h2 := (Finset.mem_Icc.mp hk₂).1; omega
      · intro d hd
        have hd' := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
        rcases Nat.even_or_odd' d with ⟨m, rfl | rfl⟩
        · exact absurd (even_two_mul m) (Finset.mem_filter.mp hd).2
        · exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        simp_rw [deltaDysonCoeff_odd (Finset.mem_Icc.mp hk).1, phaseMatrix_neg_two_mul_qsuMatrix,
          mul_zero]
        rw [qsuMatrix_finset_sum, Finset.sum_const_zero, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun f _ ↦ by ring
    rw [← hbij, qsuMatrix_finset_sum, Finset.sum_const_zero]
  rw [h0, heven, hodd, qsuMatrix_add, qsuMatrix_add]
  congr 1 <;> ring

/-- Entrywise formula $(\mathcal{F}^D_r[u](z))_{0, 0} = \mathcal{C}(u) + A[u](z)$. -/
theorem reducedDeltaTransform_zero_zero {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) (z : ℝ) :
    reducedDeltaTransform x u z 0 0 = (deltaCosProd u : ℂ) + deltaEvenPart x u z := by
  rw [reducedDeltaTransform_eq_qsuMatrix, qsuMatrix_zero_zero]

/-- Entrywise formula $(\mathcal{F}^D_r[u](z))_{0, 1} = B[u](z)$. -/
theorem reducedDeltaTransform_zero_one {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) (z : ℝ) :
    reducedDeltaTransform x u z 0 1 = deltaOddPart x u z := by
  rw [reducedDeltaTransform_eq_qsuMatrix, qsuMatrix_zero_one]

/-- Finitely supported complex atomic distribution
$F^{-1}[\mathcal{C}(u) + A[u]] = \mathcal{C}(u)\,\delta_0 + \sum_{k \ge 1} (-1)^k \sum_f
\mathcal{S}_f(u)\,\delta_{\mathrm{altSum}(x \circ f)}$ whose forward `fourierAtomic` equals
$(\mathcal{F}^D_r[u](z))_{0, 0}$. -/
noncomputable def deltaAlphaMeasure {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) : ℝ →₀ ℂ :=
  Finsupp.single 0 (deltaCosProd u : ℂ) +
    ∑ k ∈ Finset.Icc 1 (N / 2), ∑ f ∈ simplexDomain N (2 * k),
      Finsupp.single (altSum (x ∘ f)) ((-1 : ℂ) ^ k * deltaSignedProd u f)

/-- Definitional unfolding of `deltaAlphaMeasure`. -/
theorem deltaAlphaMeasure_def {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) :
    deltaAlphaMeasure x u =
      Finsupp.single 0 (deltaCosProd u : ℂ) +
        ∑ k ∈ Finset.Icc 1 (N / 2), ∑ f ∈ simplexDomain N (2 * k),
          Finsupp.single (altSum (x ∘ f)) ((-1 : ℂ) ^ k * deltaSignedProd u f) := by rfl

/-- Finitely supported complex atomic distribution
$F^{-1}[B[u]] = \sum_{k \ge 1} (-1)^{k - 1} \sum_f
\mathcal{S}_f(u)\,\delta_{\mathrm{altSum}(x \circ f)}$ whose forward `fourierAtomic` equals
$(\mathcal{F}^D_r[u](z))_{0, 1}$. -/
noncomputable def deltaBetaMeasure {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) : ℝ →₀ ℂ :=
  ∑ k ∈ Finset.Icc 1 ((N + 1) / 2), ∑ f ∈ simplexDomain N (2 * k - 1),
    Finsupp.single (altSum (x ∘ f)) ((-1 : ℂ) ^ (k - 1) * deltaSignedProd u f)

/-- Definitional unfolding of `deltaBetaMeasure`. -/
theorem deltaBetaMeasure_def {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) :
    deltaBetaMeasure x u =
      ∑ k ∈ Finset.Icc 1 ((N + 1) / 2), ∑ f ∈ simplexDomain N (2 * k - 1),
        Finsupp.single (altSum (x ∘ f)) ((-1 : ℂ) ^ (k - 1) * deltaSignedProd u f) := by rfl

/-- Forward linear Fourier transform of `deltaAlphaMeasure x u` equals
`reducedDeltaTransform x u z 0 0`. -/
@[simp, grind =] theorem fourierAtomic_deltaAlphaMeasure {N : ℕ} (x : Fin N → ℝ)
    (u : Fin N → ℂ) (z : ℝ) :
    fourierAtomic (deltaAlphaMeasure x u) z = reducedDeltaTransform x u z 0 0 := by
  rw [deltaAlphaMeasure_def, fourierAtomic_add, fourierAtomic_single,
    reducedDeltaTransform_zero_zero, deltaEvenPart_def]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    fourierAtomic_finset_sum, fourierAtomic_single]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ ↦ by ring

/-- Forward linear Fourier transform of `deltaBetaMeasure x u` equals
`reducedDeltaTransform x u z 0 1`. -/
@[simp, grind =] theorem fourierAtomic_deltaBetaMeasure {N : ℕ} (x : Fin N → ℝ)
    (u : Fin N → ℂ) (z : ℝ) :
    fourierAtomic (deltaBetaMeasure x u) z = reducedDeltaTransform x u z 0 1 := by
  rw [deltaBetaMeasure_def, reducedDeltaTransform_zero_one, deltaOddPart_def]
  simp only [fourierAtomic_finset_sum, fourierAtomic_single]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ ↦ by ring

/-- Linear inverse Fourier transform of $z \mapsto (\mathcal{F}^D_r[u](z))_{0, 0}$ equals
`deltaAlphaMeasure x u`. -/
@[simp] theorem invFourierAtomic_reducedDeltaTransform_zero_zero {N : ℕ} (x : Fin N → ℝ)
    (u : Fin N → ℂ) :
    invFourierAtomic (fun z ↦ reducedDeltaTransform x u z 0 0) = deltaAlphaMeasure x u := by
  rw [← funext (fourierAtomic_deltaAlphaMeasure x u), invFourierAtomic_fourierAtomic]

/-- Linear inverse Fourier transform of $z \mapsto (\mathcal{F}^D_r[u](z))_{0, 1}$ equals
`deltaBetaMeasure x u`. -/
@[simp] theorem invFourierAtomic_reducedDeltaTransform_zero_one {N : ℕ} (x : Fin N → ℝ)
    (u : Fin N → ℂ) :
    invFourierAtomic (fun z ↦ reducedDeltaTransform x u z 0 1) = deltaBetaMeasure x u := by
  rw [← funext (fourierAtomic_deltaBetaMeasure x u), invFourierAtomic_fourierAtomic]

/-- Decomposition of `deltaBetaMeasure x u` (`0 < N`) into the top single-pole Dirac term at
`x ⟨N - 1, _⟩`, the remaining `N - 1` single-pole terms, and the `k ≥ 2` odd-simplex terms. -/
theorem deltaBetaMeasure_eq_last_add {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) (u : Fin N → ℂ) :
    deltaBetaMeasure x u =
      Finsupp.single (x ⟨N - 1, by omega⟩) (deltaSignedProd u ![⟨N - 1, by omega⟩]) +
        (∑ n ∈ Finset.univ.erase ⟨N - 1, by omega⟩,
          Finsupp.single (x n) (deltaSignedProd u ![n])) +
        ∑ k ∈ Finset.Icc 2 ((N + 1) / 2), ∑ f ∈ simplexDomain N (2 * k - 1),
          Finsupp.single (altSum (x ∘ f)) ((-1 : ℂ) ^ (k - 1) * deltaSignedProd u f) := by
  rw [deltaBetaMeasure_def, show Finset.Icc 1 ((N + 1) / 2) =
      insert 1 (Finset.Icc 2 ((N + 1) / 2)) by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp)]
  congr 1
  simp only [Nat.sub_self, pow_zero, one_mul]
  rw [sum_simplexDomain_one]
  simp only [altSum_one, Function.comp_apply]
  have hfun : ∀ n : Fin N, (fun _ : Fin 1 ↦ n) = ![n] := fun n ↦ by ext i; fin_cases i; rfl
  simp_rw [hfun]
  exact (Finset.add_sum_erase Finset.univ
    (fun n : Fin N ↦ Finsupp.single (x n) (deltaSignedProd u ![n]))
    (Finset.mem_univ ⟨N - 1, by omega⟩)).symm

private lemma sum_odd_choose_eq_two_pow {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 ((N + 1) / 2), N.choose (2 * k - 1) = 2 ^ (N - 1) := by
  have hbij :
      ∑ k ∈ Finset.Icc 1 ((N + 1) / 2), N.choose (2 * k - 1) =
        ∑ d ∈ (Finset.range (N + 1)).filter (fun d ↦ ¬ Even d), N.choose d := by
    refine Finset.sum_bij (fun k _ ↦ 2 * k - 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun ⟨m, hm⟩ ↦ by omega⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := (Finset.mem_Icc.mp hk₁).1; have h2 := (Finset.mem_Icc.mp hk₂).1; omega
    · intro d hd
      have hd' := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
      rcases Nat.even_or_odd' d with ⟨m, rfl | rfl⟩
      · exact absurd (even_two_mul m) (Finset.mem_filter.mp hd).2
      · exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  rw [hbij]
  set E : ℕ := ∑ d ∈ (Finset.range (N + 1)).filter Even, N.choose d
  set O : ℕ := ∑ d ∈ (Finset.range (N + 1)).filter (fun d ↦ ¬ Even d), N.choose d
  have hsum : E + O = 2 ^ N := by
    rw [← Nat.sum_range_choose N]
    exact Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) Even (fun d ↦ N.choose d)
  have halt : (E : ℤ) - (O : ℤ) = 0 := by
    have h0 := Int.alternating_sum_range_choose_of_ne (n := N) (by omega)
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) Even] at h0
    have hev : (∑ d ∈ (Finset.range (N + 1)).filter Even, ((-1 : ℤ) ^ d * (N.choose d : ℤ))) =
        (E : ℤ) := by
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
      rcases (Finset.mem_filter.mp hd).2 with ⟨m, rfl⟩
      rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    have hod : (∑ d ∈ (Finset.range (N + 1)).filter (fun d ↦ ¬ Even d),
        ((-1 : ℤ) ^ d * (N.choose d : ℤ))) = -(O : ℤ) := by
      rw [Nat.cast_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun d hd ↦ ?_
      rcases Nat.even_or_odd' d with ⟨m, rfl | rfl⟩
      · exact absurd (even_two_mul m) (Finset.mem_filter.mp hd).2
      · rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_mul]
    rw [hev, hod] at h0; linarith
  have h2pow : 2 ^ N = 2 * 2 ^ (N - 1) := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
  omega

/-- For `1 ≤ N`, the atomic distribution `deltaBetaMeasure x u` has at most `2 ^ (N - 1)` atoms in
its support, corresponding to the `∑_{k=1}^{⌈N/2⌉} N.choose (2k - 1) = 2^{N - 1}` odd-sized
ordered tuples in `Fin N`. -/
theorem card_support_deltaBetaMeasure_le {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ) (u : Fin N → ℂ) :
    (deltaBetaMeasure x u).support.card ≤ 2 ^ (N - 1) := by
  rw [deltaBetaMeasure_def]
  calc (∑ k ∈ Finset.Icc 1 ((N + 1) / 2), ∑ f ∈ simplexDomain N (2 * k - 1),
          Finsupp.single (altSum (x ∘ f)) ((-1 : ℂ) ^ (k - 1) * deltaSignedProd u f)).support.card
      ≤ ∑ k ∈ Finset.Icc 1 ((N + 1) / 2),
          (∑ f ∈ simplexDomain N (2 * k - 1),
            Finsupp.single (altSum (x ∘ f))
              ((-1 : ℂ) ^ (k - 1) * deltaSignedProd u f)).support.card :=
        card_support_finset_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 ((N + 1) / 2), ∑ _f ∈ simplexDomain N (2 * k - 1), 1 := by
        refine Finset.sum_le_sum fun k _ ↦ (card_support_finset_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun f _ ↦ ?_
        simpa using Finset.card_le_card Finsupp.support_single_subset
    _ = ∑ k ∈ Finset.Icc 1 ((N + 1) / 2), N.choose (2 * k - 1) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_const, smul_eq_mul, mul_one, card_simplexDomain]
    _ = 2 ^ (N - 1) := sum_odd_choose_eq_two_pow hN

end SignedProductsAndMeasures

/-! ### 2. Atom Isolation at `0` and `x_{N - 1}` -/

section AtomIsolation

/-- For strictly increasing poles `x`, evaluating `deltaAlphaMeasure x u` at `0` isolates the
cosine product `deltaCosProd u` because every positive even-length alternating sum is strictly
positive. -/
theorem deltaAlphaMeasure_apply_zero {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    (u : Fin N → ℂ) : deltaAlphaMeasure x u 0 = (deltaCosProd u : ℂ) := by
  rw [deltaAlphaMeasure_def, Finsupp.add_apply, Finsupp.single_eq_same, finsupp_finset_sum_apply]
  suffices (∑ k ∈ Finset.Icc 1 (N / 2), (∑ f ∈ simplexDomain N (2 * k),
      Finsupp.single (altSum (x ∘ f)) ((-1 : ℂ) ^ k * deltaSignedProd u f)) 0) = 0 by
    rw [this, add_zero]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [finsupp_finset_sum_apply]
  refine Finset.sum_eq_zero fun f hf ↦ ?_
  have hpos := altSum_even_pos (Finset.mem_Icc.mp hk).1 hx_mono (mem_simplexDomain_iff.mp hf)
  exact Finsupp.single_eq_of_ne hpos.ne

/-- For strictly increasing poles `x`, every atom `y ∈ (deltaAlphaMeasure x u).support` satisfies
`0 ≤ y`. -/
theorem nonneg_of_mem_support_deltaAlphaMeasure {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    {u : Fin N → ℂ} {y : ℝ} (hy : y ∈ (deltaAlphaMeasure x u).support) : 0 ≤ y := by
  by_contra hlt
  push Not at hlt
  refine Finsupp.mem_support_iff.mp hy ?_
  rw [deltaAlphaMeasure_def, Finsupp.add_apply, Finsupp.single_eq_of_ne hlt.ne, zero_add,
    finsupp_finset_sum_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [finsupp_finset_sum_apply]
  refine Finset.sum_eq_zero fun f hf ↦ ?_
  have hpos := altSum_even_pos (Finset.mem_Icc.mp hk).1 hx_mono (mem_simplexDomain_iff.mp hf)
  exact Finsupp.single_eq_of_ne (lt_trans hlt hpos).ne

/-- Under `StrictMono x` and `∀ n, ‖u n‖ < π / 2`, `0` lies in the support of
`deltaAlphaMeasure x u`. -/
theorem zero_mem_support_deltaAlphaMeasure {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    {u : Fin N → ℂ} (hu_lt : ∀ n, ‖u n‖ < Real.pi / 2) :
    (0 : ℝ) ∈ (deltaAlphaMeasure x u).support := by
  rw [Finsupp.mem_support_iff, deltaAlphaMeasure_apply_zero hx_mono]
  exact Complex.ofReal_ne_zero.mpr (deltaCosProd_ne_zero hu_lt)

/-- Under `StrictMono x` and `∀ n, ‖u n‖ < π / 2`, `0` is the minimum (leftmost) atom in the
support of `deltaAlphaMeasure x u`. -/
theorem min'_support_deltaAlphaMeasure {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    {u : Fin N → ℂ} (hu_lt : ∀ n, ‖u n‖ < Real.pi / 2)
    (hne : (deltaAlphaMeasure x u).support.Nonempty :=
      ⟨0, zero_mem_support_deltaAlphaMeasure hx_mono hu_lt⟩) :
    (deltaAlphaMeasure x u).support.min' hne = 0 :=
  le_antisymm
    (Finset.min'_le _ _ (zero_mem_support_deltaAlphaMeasure hx_mono hu_lt))
    (Finset.le_min' _ _ _ fun _ hy ↦ nonneg_of_mem_support_deltaAlphaMeasure hx_mono hy)

/-- Non-degenerate $N = 2$ counterexample to unguarded Lemma 1 at $k = 1$ (odd length
$2k - 1 = 1$): for strictly increasing $x = (1/3, 2/3)$ in $(0, 1)$ and strictly increasing
$f = (1) : \mathrm{Fin}\,1 \to \mathrm{Fin}\,2$, `altSum (x ∘ f) = x 1 = 2/3`, refuting
`altSum (x ∘ f) < x 1`. -/
theorem not_altSum_lt_last_two :
    let x : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let f : Fin 1 → Fin 2 := ![1]
    StrictMono x ∧ (∀ i, x i ∈ Ioo (0 : ℝ) 1) ∧ StrictMono f ∧ ¬ (altSum (x ∘ f) < x 1) := by
  intro x f
  refine ⟨?_, ?_, Subsingleton.strictMono _, ?_⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro i; fin_cases i; simp [x]; norm_num
  · intro i; fin_cases i <;> (simp [x]; norm_num)
  · simp [f]

/-- For `0 < N` and `StrictMono x`, every atom `y ∈ (deltaBetaMeasure x u).support` satisfies
`y ≤ x ⟨N - 1, _⟩`. -/
theorem le_last_of_mem_support_deltaBetaMeasure {N : ℕ} (hN : 0 < N) {x : Fin N → ℝ}
    (hx_mono : StrictMono x) {u : Fin N → ℂ} {y : ℝ}
    (hy : y ∈ (deltaBetaMeasure x u).support) : y ≤ x ⟨N - 1, by omega⟩ := by
  by_contra hgt
  push Not at hgt
  refine Finsupp.mem_support_iff.mp hy ?_
  rw [deltaBetaMeasure_def, finsupp_finset_sum_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [finsupp_finset_sum_apply]
  refine Finset.sum_eq_zero fun f hf ↦ ?_
  have hle := altSum_odd_le_last (Finset.mem_Icc.mp hk).1 hN hx_mono (mem_simplexDomain_iff.mp hf)
  exact Finsupp.single_eq_of_ne (lt_of_le_of_lt hle hgt).ne'

/-- For `0 < N` and `StrictMono x`, evaluating `deltaBetaMeasure x u` at the top pole
`x ⟨N - 1, _⟩` isolates the single-pole amplitude $\mathcal{S}_{[N - 1]}(u)$ because all other
odd-length alternating sums are strictly smaller than `x ⟨N - 1, _⟩`. -/
theorem deltaBetaMeasure_apply_last {N : ℕ} (hN : 0 < N) {x : Fin N → ℝ} (hx_mono : StrictMono x)
    (u : Fin N → ℂ) :
    deltaBetaMeasure x u (x ⟨N - 1, by omega⟩) =
      u ⟨N - 1, by omega⟩ * Real.sinc ‖u ⟨N - 1, by omega⟩‖ *
        ∏ m ∈ Finset.univ.erase ⟨N - 1, by omega⟩, (Real.cos ‖u m‖ : ℂ) := by
  rw [deltaBetaMeasure_eq_last_add hN, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.single_eq_same, deltaSignedProd_one, Matrix.cons_val_fin_one]
  have h1 : (∑ n ∈ Finset.univ.erase ⟨N - 1, by omega⟩,
      Finsupp.single (x n) (deltaSignedProd u ![n])) (x ⟨N - 1, by omega⟩) = 0 := by
    rw [finsupp_finset_sum_apply]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    exact Finsupp.single_eq_of_ne (hx_mono.injective.ne (Finset.mem_erase.mp hn).1.symm)
  have h2 : (∑ k ∈ Finset.Icc 2 ((N + 1) / 2), ∑ f ∈ simplexDomain N (2 * k - 1),
      Finsupp.single (altSum (x ∘ f))
        ((-1 : ℂ) ^ (k - 1) * deltaSignedProd u f)) (x ⟨N - 1, by omega⟩) = 0 := by
    rw [finsupp_finset_sum_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [finsupp_finset_sum_apply]
    refine Finset.sum_eq_zero fun f hf ↦ ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hlt := altSum_odd_lt_last (by omega) hN hx_mono (mem_simplexDomain_iff.mp hf) (Or.inl hk2)
    exact Finsupp.single_eq_of_ne hlt.ne'
  rw [h1, h2, add_zero, add_zero]

/-- Under `0 < N`, `StrictMono x`, `u ⟨N - 1, _⟩ ≠ 0`, and `∀ n, ‖u n‖ < π / 2`, the top pole
`x ⟨N - 1, _⟩` belongs to `(deltaBetaMeasure x u).support`. -/
theorem last_mem_support_deltaBetaMeasure {N : ℕ} (hN : 0 < N) {x : Fin N → ℝ}
    (hx_mono : StrictMono x) {u : Fin N → ℂ} (hu_last : u ⟨N - 1, by omega⟩ ≠ 0)
    (hu_lt : ∀ n, ‖u n‖ < Real.pi / 2) :
    x ⟨N - 1, by omega⟩ ∈ (deltaBetaMeasure x u).support := by
  rw [Finsupp.mem_support_iff, deltaBetaMeasure_apply_last hN hx_mono]
  refine mul_ne_zero (mul_ne_zero hu_last ?_) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ ?_)
  · exact Complex.ofReal_ne_zero.mpr (sinc_norm_pos_of_lt_pi_div_two (hu_lt _)).ne'
  · exact Complex.ofReal_ne_zero.mpr
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [norm_nonneg (u m), Real.pi_pos], hu_lt m⟩).ne'

/-- Under `0 < N`, `StrictMono x`, `u ⟨N - 1, _⟩ ≠ 0`, and `∀ n, ‖u n‖ < π / 2`, the maximum
(rightmost) atom in `(deltaBetaMeasure x u).support` equals `x ⟨N - 1, _⟩`. -/
theorem max'_support_deltaBetaMeasure {N : ℕ} (hN : 0 < N) {x : Fin N → ℝ}
    (hx_mono : StrictMono x) {u : Fin N → ℂ} (hu_last : u ⟨N - 1, by omega⟩ ≠ 0)
    (hu_lt : ∀ n, ‖u n‖ < Real.pi / 2)
    (hne : (deltaBetaMeasure x u).support.Nonempty :=
      ⟨x ⟨N - 1, by omega⟩, last_mem_support_deltaBetaMeasure hN hx_mono hu_last hu_lt⟩) :
    (deltaBetaMeasure x u).support.max' hne = x ⟨N - 1, by omega⟩ :=
  le_antisymm
    (Finset.max'_le _ _ _ fun _ hy ↦ le_last_of_mem_support_deltaBetaMeasure hN hx_mono hy)
    (Finset.le_max' _ _ (last_mem_support_deltaBetaMeasure hN hx_mono hu_last hu_lt))

end AtomIsolation

end Papers.arxiv_2112_08257

end
