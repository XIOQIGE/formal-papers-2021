module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pinaki Prasad Kar, Priyabrat Gochhayat,
   "Zeros of quasi-orthogonal q-Laguerre polynomials", arXiv:2108.07517,
   https://arxiv.org/abs/2108.07517, DOI: https://doi.org/10.1016/j.jmaa.2021.125605. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Laguerre

/-!
# Monic $q$-Laguerre Polynomials, Parameters, and Contiguous Relations

Algebraic and analytic foundations for the monic $q$-Laguerre polynomial sequence
$\{\tilde{L}_n^{(\delta)}(z; q)\}_{n=0}^\infty$ in `ℝ[X]`, its recurrence and root-location
parameters $a_n, b_n, c_n, A_x, B_n$, parameter sign and comparison inequalities on the
quasi-orthogonal regime $\delta \in (-2, -1)$ with $0 < q < 1$, joint continuity of polynomial
evaluation, evaluation at $z = 0$, hypergeometric bridges to `QCalculus.qLaguerre` and
`QCalculus.phi11`, and the mixed $q$-contiguous relations in `ℝ[X]` governing zero interlacing and
bounds on the negative zero.

## Main declarations

- `qLaguerreRecA`, `qLaguerreRecB`, `monicQLaguerre`, `monicQLaguerre_rec`: recurrence
  coefficients $a_n$, three-term subdiagonal coefficients, and monic $q$-Laguerre polynomials
  $\tilde{L}_n^{(\delta)}(z; q) \in \mathbb{R}[X]$.
- `qLaguerreParamB`, `qLaguerreParamC`, `qLaguerreBoundA`, `qLaguerreBoundB`: auxiliary parameters
  $b_n$, $c_n$, $A_x$, and $B_n$.
- `monic_monicQLaguerre`, `natDegree_monicQLaguerre`, `degree_monicQLaguerre`,
  `leadingCoeff_monicQLaguerre`, `monicQLaguerre_ne_zero`: monicity, exact degree, leading
  coefficient, and nonvanishing of `monicQLaguerre`.
- `continuousOn_eval_monicQLaguerre`, `continuous_eval_monicQLaguerre_param`: joint continuity of
  $(\delta, q, z) \mapsto \tilde{L}_n^{(\delta)}(z; q)$ for $0 < q$ and parametric continuity along
  continuous curves $g : \mathbb{R} \to \mathbb{R}$.
- `qLaguerreRecB_pos_of_gt_neg_one`, `qLaguerreRecB_pos_of_gt_neg_two`, `qLaguerreRecA_pos`,
  `qLaguerreParamB_pos`, `qLaguerreParamC_pos`, `neg_qLaguerreParamC_lt_zero`,
  `qLaguerreBoundA_lt_zero`, `qLaguerreBoundA_sub_lt_zero`, `qLaguerreBoundB_lt_zero`,
  `neg_qLaguerreParamC_lt_qLaguerreBoundB`: positivity, negativity, and comparison inequalities for
  $0 < q < 1$.
- `monicQLaguerre_succ_eq`, `monicQLaguerre_param_shift`, `eval_zero_monicQLaguerre`,
  `eval_zero_monicQLaguerre_sign_of_gt_neg_one`, `eval_zero_monicQLaguerre_sign_of_mem_Ioo`: mixed
  degree-parameter recurrence, two-term parameter shift, closed form at $z = 0$, and alternating
  sign formulas at $z = 0$.
- `eval_monicQLaguerre_eq_qLaguerre`, `eval_monicQLaguerre_eq_phi11`,
  `qPochhammer_rpow_ne_zero_of_gt_neg_one`, `qPochhammer_rpow_ne_zero_of_mem_Ioo`: exact evaluation
  bridges to `QCalculus.qLaguerre` and `QCalculus.phi11`, with nonvanishing criteria for
  $(q^{\delta+1}; q)_n$.
- `monicQLaguerre_contiguous_s2t3e1`, `monicQLaguerre_contiguous_s3t1e1`,
  `monicQLaguerre_contiguous_s3t3e1`, `monicQLaguerre_contiguous_s3t4e1`,
  `monicQLaguerre_contiguous_s4e1`, `monicQLaguerre_contiguous_s4e2`: six mixed $q$-contiguous
  identities in `ℝ[X]`.

## Source correspondence

- `main.tex` (`arXiv:2108.07517v1`):
  - `main.tex:96-113` (`\eqref{s1e3}`, `\eqref{s1e4}`): `qLaguerreRecA`, `qLaguerreRecB`,
    `monicQLaguerre`, `monicQLaguerre_rec`, `eval_monicQLaguerre_eq_qLaguerre`,
    `eval_monicQLaguerre_eq_phi11`.
  - `main.tex:159-162`: `monicQLaguerre_succ_eq`, `monicQLaguerre_param_shift`,
    `eval_zero_monicQLaguerre`.
  - `main.tex:246, 252-255` (`\eqref{s2t3e1}`): `qLaguerreParamB`, `qLaguerreParamB_pos`,
    `monicQLaguerre_contiguous_s2t3e1`.
  - `main.tex:309, 315-318` (`\eqref{s3t1e1}`): `qLaguerreParamC`, `qLaguerreParamC_pos`,
    `neg_qLaguerreParamC_lt_zero`, `monicQLaguerre_contiguous_s3t1e1`.
  - `main.tex:413-416` (`\eqref{s3t3e1}`): `monicQLaguerre_contiguous_s3t3e1`.
  - `main.tex:453-456` (`\eqref{s3t4e1}`): `monicQLaguerre_contiguous_s3t4e1`.
  - `main.tex:592-606, 648-655` (`\eqref{s4e1}`, `\eqref{s4e2}`, `\eqref{s4t1e6}`):
    `qLaguerreBoundA`, `qLaguerreBoundB`, `qLaguerreBoundA_lt_zero`,
    `qLaguerreBoundA_sub_lt_zero`, `qLaguerreBoundB_lt_zero`,
    `neg_qLaguerreParamC_lt_qLaguerreBoundB`, `monicQLaguerre_contiguous_s4e1`,
    `monicQLaguerre_contiguous_s4e2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_07517

open Polynomial

/-! ### Parameters and monic $q$-Laguerre polynomials -/

/-- Diagonal recurrence coefficient
$a_n(\delta, q) = \frac{1 - q^n + q(1 - q^{\delta + n - 1})}{q^{\delta + 2n - 1}}$
of the monic $q$-Laguerre three-term recurrence relation. -/
noncomputable def qLaguerreRecA (n : ℕ) (δ q : ℝ) : ℝ :=
  (1 - q ^ n + q * (1 - q ^ (δ + (n : ℝ) - 1))) / q ^ (δ + 2 * (n : ℝ) - 1)

theorem qLaguerreRecA_def (n : ℕ) (δ q : ℝ) : qLaguerreRecA n δ q =
    (1 - q ^ n + q * (1 - q ^ (δ + (n : ℝ) - 1))) / q ^ (δ + 2 * (n : ℝ) - 1) := rfl

/-- Subdiagonal recurrence coefficient
$\frac{(1 - q^{n - 1})(1 - q^{\delta + n - 1})}{q^{2\delta + 4n - 5}}$
of the monic $q$-Laguerre three-term recurrence relation. -/
noncomputable def qLaguerreRecB (n : ℕ) (δ q : ℝ) : ℝ :=
  (1 - q ^ (n - 1)) * (1 - q ^ (δ + (n : ℝ) - 1)) / q ^ (2 * δ + 4 * (n : ℝ) - 5)

theorem qLaguerreRecB_def (n : ℕ) (δ q : ℝ) : qLaguerreRecB n δ q =
    (1 - q ^ (n - 1)) * (1 - q ^ (δ + (n : ℝ) - 1)) / q ^ (2 * δ + 4 * (n : ℝ) - 5) := rfl

/-- The monic $q$-Laguerre polynomial $\tilde{L}_n^{(\delta)}(X; q) \in \mathbb{R}[X]$ defined by
$\tilde{L}_0^{(\delta)} = 1$,
$\tilde{L}_1^{(\delta)} = X - \frac{1 - q^{\delta + 1}}{q^{\delta + 1}}$, and
$\tilde{L}_{m+2}^{(\delta)} =
  (X - a_{m+2}) \tilde{L}_{m+1}^{(\delta)} - b'_{m+2} \tilde{L}_m^{(\delta)}$. -/
noncomputable def monicQLaguerre : ℕ → ℝ → ℝ → ℝ[X]
  | 0, _, _ => 1
  | 1, δ, q => X - C ((1 - q ^ (δ + 1)) / q ^ (δ + 1))
  | m + 2, δ, q =>
    (X - C (qLaguerreRecA (m + 2) δ q)) * monicQLaguerre (m + 1) δ q -
      C (qLaguerreRecB (m + 2) δ q) * monicQLaguerre m δ q

@[simp, grind =] theorem monicQLaguerre_zero (δ q : ℝ) : monicQLaguerre 0 δ q = 1 := rfl

@[simp, grind =] theorem monicQLaguerre_one (δ q : ℝ) :
    monicQLaguerre 1 δ q = X - C ((1 - q ^ (δ + 1)) / q ^ (δ + 1)) := rfl

@[grind =] theorem monicQLaguerre_add_two (m : ℕ) (δ q : ℝ) :
    monicQLaguerre (m + 2) δ q =
      (X - C (qLaguerreRecA (m + 2) δ q)) * monicQLaguerre (m + 1) δ q -
        C (qLaguerreRecB (m + 2) δ q) * monicQLaguerre m δ q := rfl

/-- Three-term recurrence relation for `monicQLaguerre n δ q` when $2 \le n$. -/
theorem monicQLaguerre_rec {n : ℕ} (hn : 2 ≤ n) (δ q : ℝ) :
    monicQLaguerre n δ q =
      (X - C (qLaguerreRecA n δ q)) * monicQLaguerre (n - 1) δ q -
        C (qLaguerreRecB n δ q) * monicQLaguerre (n - 2) δ q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩; rfl

/-- Auxiliary parameter $b_n(\delta, q) = \frac{1 - q^{\delta + n}}{q^{\delta + 2n - 1}}$. -/
noncomputable def qLaguerreParamB (n : ℕ) (δ q : ℝ) : ℝ :=
  (1 - q ^ (δ + (n : ℝ))) / q ^ (δ + 2 * (n : ℝ) - 1)

theorem qLaguerreParamB_def (n : ℕ) (δ q : ℝ) :
    qLaguerreParamB n δ q = (1 - q ^ (δ + (n : ℝ))) / q ^ (δ + 2 * (n : ℝ) - 1) := rfl

/-- Auxiliary parameter $c_n(\delta, q) = -\frac{1 - q^{\delta + 1}}{q^{\delta + n + 1}}$. -/
noncomputable def qLaguerreParamC (n : ℕ) (δ q : ℝ) : ℝ :=
  -(1 - q ^ (δ + 1)) / q ^ (δ + (n : ℝ) + 1)

theorem qLaguerreParamC_def (n : ℕ) (δ q : ℝ) :
    qLaguerreParamC n δ q = -(1 - q ^ (δ + 1)) / q ^ (δ + (n : ℝ) + 1) := rfl

/-- Upper negative-root bound parameter
$A_x(\delta, q) =
  \frac{(1 - q^{\delta + 1})(1 - q^{\delta + 2})}{q^{\delta + 1}(1 - q^{\delta + x + 1})}$. -/
noncomputable def qLaguerreBoundA (x δ q : ℝ) : ℝ :=
  (1 - q ^ (δ + 1)) * (1 - q ^ (δ + 2)) / (q ^ (δ + 1) * (1 - q ^ (δ + x + 1)))

theorem qLaguerreBoundA_def (x δ q : ℝ) : qLaguerreBoundA x δ q =
    (1 - q ^ (δ + 1)) * (1 - q ^ (δ + 2)) / (q ^ (δ + 1) * (1 - q ^ (δ + x + 1))) := rfl

/-- Lower negative-root bound parameter
$B_n(\delta, q) =
  \frac{(1 - q^{\delta + 1})(1 - q^{\delta + 3})}{q^{\delta + 1}((1 - q^n) +
    q(1 - q^{\delta + n + 1}))}$. -/
noncomputable def qLaguerreBoundB (n : ℕ) (δ q : ℝ) : ℝ :=
  (1 - q ^ (δ + 1)) * (1 - q ^ (δ + 3)) /
    (q ^ (δ + 1) * ((1 - q ^ n) + q * (1 - q ^ (δ + (n : ℝ) + 1))))

theorem qLaguerreBoundB_def (n : ℕ) (δ q : ℝ) : qLaguerreBoundB n δ q =
    (1 - q ^ (δ + 1)) * (1 - q ^ (δ + 3)) /
      (q ^ (δ + 1) * ((1 - q ^ n) + q * (1 - q ^ (δ + (n : ℝ) + 1)))) := rfl

/-! ### Private exponential and algebraic helpers -/

section Helpers

private lemma one_sub_pow_pos {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {k : ℕ} (hk : 1 ≤ k) :
    0 < 1 - q ^ k :=
  sub_pos.mpr (pow_lt_one₀ hq₀.le hq₁ (by omega))

private lemma one_sub_pow_ne_zero {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    1 - q ^ k ≠ 0 := by
  rcases lt_or_gt_of_ne hq₁ with hlt | hgt
  · exact (one_sub_pow_pos hq₀ hlt hk).ne'
  · exact sub_ne_zero.mpr (one_lt_pow₀ hgt (by omega : k ≠ 0)).ne

private lemma qPochhammer_self_ne_zero {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1) (k : ℕ) :
    TauCeti.qPochhammer q q k ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro i _ h
  exact one_sub_pow_ne_zero hq₀ hq₁ (Nat.succ_le_succ (Nat.zero_le i))
    (by rw [← pow_succ'] at h; exact sub_eq_zero.mpr h.symm)

private lemma one_sub_rpow_pos {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {x : ℝ} (hx : 0 < x) :
    0 < 1 - q ^ x :=
  sub_pos.mpr (Real.rpow_lt_one hq₀.le hq₁ hx)

private lemma one_lt_rpow_of_neg {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {x : ℝ} (hx : x < 0) :
    1 < q ^ x := by
  rw [show x = -(-x) by ring, Real.rpow_neg hq₀.le]
  exact (one_lt_inv₀ (Real.rpow_pos_of_pos hq₀ _)).mpr
    (Real.rpow_lt_one hq₀.le hq₁ (neg_pos.mpr hx))

private lemma one_sub_rpow_neg {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {x : ℝ} (hx : x < 0) :
    1 - q ^ x < 0 :=
  sub_neg.mpr (one_lt_rpow_of_neg hq₀ hq₁ hx)

private lemma rpow_two_mul {q : ℝ} (hq : 0 < q) (x : ℝ) : q ^ (2 * x) = (q ^ x) ^ 2 := by
  rw [two_mul, Real.rpow_add hq, sq]

private lemma rpow_four_mul {q : ℝ} (hq : 0 < q) (x : ℝ) : q ^ (4 * x) = (q ^ x) ^ 4 := by
  rw [show (4 : ℝ) * x = 2 * (2 * x) by ring, rpow_two_mul hq, rpow_two_mul hq]
  ring

private lemma rpow_ofNat_eq (q : ℝ) (n : ℕ) [n.AtLeastTwo] :
    q ^ (ofNat(n) : ℝ) = q ^ n :=
  Real.rpow_natCast q n

private lemma continuousOn_rpow_pos {e : ℝ × ℝ × ℝ → ℝ}
    (he : ContinuousOn e {p : ℝ × ℝ × ℝ | 0 < p.2.1}) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ p.2.1 ^ e p) {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
  ContinuousOn.rpow (continuous_fst.comp continuous_snd).continuousOn he
    fun _ hp ↦ Or.inl hp.ne'

private lemma continuousOn_div_rpow {f e : ℝ × ℝ × ℝ → ℝ}
    (hf : ContinuousOn f {p : ℝ × ℝ × ℝ | 0 < p.2.1})
    (he : ContinuousOn e {p : ℝ × ℝ × ℝ | 0 < p.2.1}) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p / p.2.1 ^ e p) {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
  hf.div (continuousOn_rpow_pos he) fun _ hp ↦ (Real.rpow_pos_of_pos hp _).ne'

private lemma one_sub_rpow_dm2_ne_zero {δ q : ℝ} (hδ : -2 < δ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (m : ℕ) : 1 - q ^ δ * (q ^ m * q ^ 2) ≠ 0 := by
  have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 m
  simpa only [Nat.cast_add, Nat.cast_ofNat, Real.rpow_add hq₀, Real.rpow_natCast,
    rpow_ofNat_eq] using (one_sub_rpow_pos hq₀ hq₁ (x := δ + ((m + 2 : ℕ) : ℝ)) (by linarith)).ne'

private lemma one_sub_rpow_dm2_one_ne_zero {δ q : ℝ} (hδ : -2 < δ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (m : ℕ) : 1 - q ^ δ * (q ^ m * q ^ 2) * q ≠ 0 := by
  have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 m
  simpa only [Nat.cast_add, Nat.cast_ofNat, Real.rpow_add hq₀, Real.rpow_natCast, Real.rpow_one,
    rpow_ofNat_eq] using
    (one_sub_rpow_pos hq₀ hq₁ (x := δ + ((m + 2 : ℕ) : ℝ) + 1) (by linarith)).ne'

end Helpers

/-! ### Monicity, degree, continuity, and parameter sign lemmas -/

private theorem monic_and_natDegree_monicQLaguerre (n : ℕ) (δ q : ℝ) :
    (monicQLaguerre n δ q).Monic ∧ (monicQLaguerre n δ q).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨monic_one, natDegree_one⟩
  | one => exact ⟨monic_X_sub_C _, natDegree_X_sub_C _⟩
  | more m ih0 ih1 =>
    have hmul_monic : ((X - C (qLaguerreRecA (m + 2) δ q)) * monicQLaguerre (m + 1) δ q).Monic :=
      (monic_X_sub_C _).mul ih1.1
    have hmul_deg :
        ((X - C (qLaguerreRecA (m + 2) δ q)) * monicQLaguerre (m + 1) δ q).natDegree = m + 2 := by
      rw [(monic_X_sub_C _).natDegree_mul ih1.1, natDegree_X_sub_C, ih1.2]; omega
    have hsub_lt :
        (C (qLaguerreRecB (m + 2) δ q) * monicQLaguerre m δ q).natDegree <
          ((X - C (qLaguerreRecA (m + 2) δ q)) * monicQLaguerre (m + 1) δ q).natDegree := by
      have hle := natDegree_C_mul_le (qLaguerreRecB (m + 2) δ q) (monicQLaguerre m δ q)
      have hm := ih0.2; omega
    rw [monicQLaguerre_add_two]
    exact ⟨hmul_monic.sub_of_left (degree_lt_degree hsub_lt),
      (natDegree_sub_eq_left_of_natDegree_lt hsub_lt).trans hmul_deg⟩

/-- Every polynomial `monicQLaguerre n δ q` is monic. -/
theorem monic_monicQLaguerre (n : ℕ) (δ q : ℝ) : (monicQLaguerre n δ q).Monic :=
  (monic_and_natDegree_monicQLaguerre n δ q).1

/-- The `natDegree` of `monicQLaguerre n δ q` is `n`. -/
@[simp, grind =] theorem natDegree_monicQLaguerre (n : ℕ) (δ q : ℝ) :
    (monicQLaguerre n δ q).natDegree = n :=
  (monic_and_natDegree_monicQLaguerre n δ q).2

/-- Every polynomial `monicQLaguerre n δ q` is nonzero. -/
theorem monicQLaguerre_ne_zero (n : ℕ) (δ q : ℝ) : monicQLaguerre n δ q ≠ 0 :=
  (monic_monicQLaguerre n δ q).ne_zero

/-- The `degree` of `monicQLaguerre n δ q` is `n`. -/
@[simp, grind =] theorem degree_monicQLaguerre (n : ℕ) (δ q : ℝ) :
    (monicQLaguerre n δ q).degree = n := by
  rw [degree_eq_natDegree (monicQLaguerre_ne_zero n δ q), natDegree_monicQLaguerre]

/-- The leading coefficient of `monicQLaguerre n δ q` is `1`. -/
@[simp, grind =] theorem leadingCoeff_monicQLaguerre (n : ℕ) (δ q : ℝ) :
    (monicQLaguerre n δ q).leadingCoeff = 1 :=
  (monic_monicQLaguerre n δ q).leadingCoeff

/-- Joint continuity of $(\delta, q, z) \mapsto \tilde{L}_n^{(\delta)}(z; q)$ on the open half-space
$\{(\delta, q, z) \in \mathbb{R}^3 \mid 0 < q\}$. -/
theorem continuousOn_eval_monicQLaguerre (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ (monicQLaguerre n p.1 p.2.1).eval p.2.2)
      {p : ℝ × ℝ × ℝ | 0 < p.2.1} := by
  have hδ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ p.1) {p | 0 < p.2.1} := continuous_fst.continuousOn
  have hq : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ p.2.1) {p | 0 < p.2.1} :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hz : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ p.2.2) {p | 0 < p.2.1} :=
    (continuous_snd.comp continuous_snd).continuousOn
  induction n using Nat.twoStepInduction with
  | zero =>
    simpa only [monicQLaguerre_zero, eval_one] using continuousOn_const
  | one =>
    simp only [monicQLaguerre_one, eval_sub, eval_X, eval_C]
    exact hz.sub (continuousOn_div_rpow
      (continuousOn_const.sub (continuousOn_rpow_pos (hδ.add continuousOn_const)))
      (hδ.add continuousOn_const))
  | more m ih0 ih1 =>
    simp only [monicQLaguerre_add_two, eval_sub, eval_mul, eval_X, eval_C,
      qLaguerreRecA_def, qLaguerreRecB_def]
    exact ((hz.sub (continuousOn_div_rpow
      ((continuousOn_const.sub (hq.pow (m + 2))).add (hq.mul (continuousOn_const.sub
        (continuousOn_rpow_pos ((hδ.add continuousOn_const).sub continuousOn_const)))))
      ((hδ.add continuousOn_const).sub continuousOn_const))).mul ih1).sub
      ((continuousOn_div_rpow
        ((continuousOn_const.sub (hq.pow (m + 1))).mul (continuousOn_const.sub
          (continuousOn_rpow_pos ((hδ.add continuousOn_const).sub continuousOn_const))))
        (((continuousOn_const.mul hδ).add continuousOn_const).sub continuousOn_const)).mul ih0)

/-- Continuity of $\delta \mapsto \tilde{L}_n^{(\delta)}(g(\delta); q)$ for fixed $0 < q$ and
any continuous curve $g : \mathbb{R} \to \mathbb{R}$. -/
theorem continuous_eval_monicQLaguerre_param (n : ℕ) {q : ℝ} (hq : 0 < q) {g : ℝ → ℝ}
    (hg : Continuous g) : Continuous (fun δ ↦ (monicQLaguerre n δ q).eval (g δ)) :=
  (continuousOn_eval_monicQLaguerre n).comp_continuous
    (continuous_id.prodMk (continuous_const.prodMk hg)) fun _ ↦ hq

/-- Strict positivity of `qLaguerreRecB n α q` when $2 \le n$, $-1 < \alpha$, and $0 < q < 1$. -/
theorem qLaguerreRecB_pos_of_gt_neg_one {n : ℕ} {α q : ℝ} (hn : 2 ≤ n) (hα : -1 < α)
    (hq₀ : 0 < q) (hq₁ : q < 1) : 0 < qLaguerreRecB n α q := by
  rw [qLaguerreRecB_def]; have hn_real : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  exact div_pos (mul_pos (one_sub_pow_pos hq₀ hq₁ (by omega))
    (one_sub_rpow_pos hq₀ hq₁ (by linarith))) (Real.rpow_pos_of_pos hq₀ _)

/-- Strict positivity of `qLaguerreRecB n δ q` when $3 \le n$, $-2 < \delta$, and $0 < q < 1$. -/
theorem qLaguerreRecB_pos_of_gt_neg_two {n : ℕ} {δ q : ℝ} (hn : 3 ≤ n) (hδ : -2 < δ)
    (hq₀ : 0 < q) (hq₁ : q < 1) : 0 < qLaguerreRecB n δ q := by
  rw [qLaguerreRecB_def]; have hn_real : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  exact div_pos (mul_pos (one_sub_pow_pos hq₀ hq₁ (by omega))
    (one_sub_rpow_pos hq₀ hq₁ (by linarith))) (Real.rpow_pos_of_pos hq₀ _)

/-- Strict positivity of `qLaguerreRecA n δ q` when $3 \le n$, $-2 < \delta$, and $0 < q < 1$. -/
theorem qLaguerreRecA_pos {n : ℕ} {δ q : ℝ} (hn : 3 ≤ n) (hδ : -2 < δ)
    (hq₀ : 0 < q) (hq₁ : q < 1) : 0 < qLaguerreRecA n δ q := by
  rw [qLaguerreRecA_def]; have hn_real : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  exact div_pos (add_pos (one_sub_pow_pos hq₀ hq₁ (by omega))
    (mul_pos hq₀ (one_sub_rpow_pos hq₀ hq₁ (by linarith)))) (Real.rpow_pos_of_pos hq₀ _)

/-- Strict positivity of `qLaguerreParamB n δ q` when $2 \le n$, $-2 < \delta$, and $0 < q < 1$. -/
theorem qLaguerreParamB_pos {n : ℕ} {δ q : ℝ} (hn : 2 ≤ n) (hδ : -2 < δ)
    (hq₀ : 0 < q) (hq₁ : q < 1) : 0 < qLaguerreParamB n δ q := by
  rw [qLaguerreParamB_def]; have hn_real : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  exact div_pos (one_sub_rpow_pos hq₀ hq₁ (by linarith)) (Real.rpow_pos_of_pos hq₀ _)

/-- Strict positivity of `qLaguerreParamC n δ q` when $\delta < -1$ and $0 < q < 1$. -/
theorem qLaguerreParamC_pos (n : ℕ) {δ q : ℝ} (hδ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    0 < qLaguerreParamC n δ q := by
  rw [qLaguerreParamC_def]
  exact div_pos (neg_pos.mpr (one_sub_rpow_neg hq₀ hq₁ (by linarith))) (Real.rpow_pos_of_pos hq₀ _)

/-- Negativity $-c_n(\delta, q) < 0$ when $\delta < -1$ and $0 < q < 1$. -/
theorem neg_qLaguerreParamC_lt_zero (n : ℕ) {δ q : ℝ} (hδ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    -qLaguerreParamC n δ q < 0 :=
  neg_lt_zero.mpr (qLaguerreParamC_pos n hδ hq₀ hq₁)

/-- Negativity $A_n(\delta, q) < 0$ when $1 \le n$, $-2 < \delta < -1$, and $0 < q < 1$. -/
theorem qLaguerreBoundA_lt_zero {n : ℕ} {δ q : ℝ} (hn : 1 ≤ n) (hδ₀ : -2 < δ) (hδ₁ : δ < -1)
    (hq₀ : 0 < q) (hq₁ : q < 1) : qLaguerreBoundA (n : ℝ) δ q < 0 := by
  rw [qLaguerreBoundA_def]; have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (one_sub_rpow_neg hq₀ hq₁ (by linarith))
    (one_sub_rpow_pos hq₀ hq₁ (by linarith)))
    (mul_pos (Real.rpow_pos_of_pos hq₀ _) (one_sub_rpow_pos hq₀ hq₁ (by linarith)))

/-- Negativity $A_{n - \delta - 2}(\delta, q) < 0$ when $2 \le n$, $-2 < \delta < -1$,
and $0 < q < 1$. -/
theorem qLaguerreBoundA_sub_lt_zero {n : ℕ} {δ q : ℝ} (hn : 2 ≤ n) (hδ₀ : -2 < δ) (hδ₁ : δ < -1)
    (hq₀ : 0 < q) (hq₁ : q < 1) : qLaguerreBoundA ((n : ℝ) - δ - 2) δ q < 0 := by
  rw [qLaguerreBoundA_def]; have hn_real : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (one_sub_rpow_neg hq₀ hq₁ (by linarith))
    (one_sub_rpow_pos hq₀ hq₁ (by linarith)))
    (mul_pos (Real.rpow_pos_of_pos hq₀ _) (one_sub_rpow_pos hq₀ hq₁ (by linarith)))

/-- Negativity $B_n(\delta, q) < 0$ when $1 \le n$, $-2 < \delta < -1$, and $0 < q < 1$. -/
theorem qLaguerreBoundB_lt_zero {n : ℕ} {δ q : ℝ} (hn : 1 ≤ n) (hδ₀ : -2 < δ) (hδ₁ : δ < -1)
    (hq₀ : 0 < q) (hq₁ : q < 1) : qLaguerreBoundB n δ q < 0 := by
  rw [qLaguerreBoundB_def]; have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (one_sub_rpow_neg hq₀ hq₁ (by linarith))
    (one_sub_rpow_pos hq₀ hq₁ (by linarith)))
    (mul_pos (Real.rpow_pos_of_pos hq₀ _) (add_pos (one_sub_pow_pos hq₀ hq₁ hn)
      (mul_pos hq₀ (one_sub_rpow_pos hq₀ hq₁ (by linarith)))))

/-- Strict comparison $-c_{n-1}(\delta, q) < B_n(\delta, q)$ for $2 \le n$, $-2 < \delta < -1$,
and $0 < q < 1$. -/
theorem neg_qLaguerreParamC_lt_qLaguerreBoundB {n : ℕ} {δ q : ℝ} (hn : 2 ≤ n) (hδ₀ : -2 < δ)
    (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    -qLaguerreParamC (n - 1) δ q < qLaguerreBoundB n δ q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [qLaguerreParamC_def, qLaguerreBoundB_def]
  have hq1_neg : 1 - q ^ (δ + 1) < 0 := one_sub_rpow_neg hq₀ hq₁ (by linarith)
  have hqd1_pos : 0 < q ^ (δ + 1) := Real.rpow_pos_of_pos hq₀ _
  have hqm1_pos : 0 < q ^ (m + 1) := pow_pos hq₀ _
  have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast hn
  have hden_pos : 0 < (1 - q ^ (m + 2)) + q * (1 - q ^ (δ + ((m + 2 : ℕ) : ℝ) + 1)) :=
    add_pos (one_sub_pow_pos hq₀ hq₁ (by omega))
      (mul_pos hq₀ (one_sub_rpow_pos hq₀ hq₁ (by linarith)))
  have hexp_c : q ^ (δ + (((m + 2 - 1 : ℕ) : ℝ)) + 1) = q ^ (δ + 1) * q ^ (m + 1) := by
    rw [show m + 2 - 1 = m + 1 by omega,
      show δ + ((m + 1 : ℕ) : ℝ) + 1 = (δ + 1) + ((m + 1 : ℕ) : ℝ) by ring,
      Real.rpow_add hq₀, Real.rpow_natCast]
  have hexp_b : q * (1 - q ^ (δ + ((m + 2 : ℕ) : ℝ) + 1)) - q ^ (m + 1) * (1 - q ^ (δ + 3)) =
      q - q ^ (m + 1) := by
    simp only [Nat.cast_add, Nat.cast_ofNat, Real.rpow_add hq₀, Real.rpow_natCast, Real.rpow_one,
      rpow_ofNat_eq, pow_succ q m]; ring
  have hkey : q ^ (m + 1) * (1 - q ^ (δ + 3)) <
      (1 - q ^ (m + 2)) + q * (1 - q ^ (δ + ((m + 2 : ℕ) : ℝ) + 1)) := by
    have hdiff_pos : 0 < (1 - q ^ (m + 2)) + q * (1 - q ^ m) :=
      add_pos_of_pos_of_nonneg (one_sub_pow_pos hq₀ hq₁ (by omega))
        (mul_nonneg hq₀.le (sub_nonneg.mpr (pow_le_one₀ hq₀.le hq₁.le)))
    have hdiff_eq : ((1 - q ^ (m + 2)) + q * (1 - q ^ (δ + ((m + 2 : ℕ) : ℝ) + 1))) -
        q ^ (m + 1) * (1 - q ^ (δ + 3)) = (1 - q ^ (m + 2)) + q * (1 - q ^ m) := by
      rw [pow_succ' q m] at hexp_b ⊢; linarith
    linarith
  rw [hexp_c, neg_div, neg_neg,
    show (1 - q ^ (δ + 1)) / (q ^ (δ + 1) * q ^ (m + 1)) =
      ((1 - q ^ (δ + 1)) / q ^ (δ + 1)) * (1 / q ^ (m + 1)) by
      simpa only [mul_one] using mul_div_mul_comm (1 - q ^ (δ + 1)) 1 (q ^ (δ + 1)) (q ^ (m + 1)),
    mul_div_mul_comm (1 - q ^ (δ + 1)) (1 - q ^ (δ + 3))]
  refine mul_lt_mul_of_neg_left ?_ (div_neg_of_neg_of_pos hq1_neg hqd1_pos)
  rwa [div_lt_div_iff₀ hden_pos hqm1_pos, one_mul, mul_comm]

/-! ### Simultaneous induction: mixed contiguous recurrence and parameter shift -/

private theorem monicQLaguerre_succ_and_shift {q : ℝ} (hq : 0 < q) (n : ℕ) :
    (∀ δ : ℝ,
      monicQLaguerre (n + 1) δ q =
        -C ((1 - q ^ (δ + (n : ℝ) + 1)) / q ^ (δ + 2 * (n : ℝ) + 1)) * monicQLaguerre n δ q +
          X * monicQLaguerre n (δ + 1) q) ∧
    (∀ δ : ℝ,
      monicQLaguerre (n + 1) δ q =
        monicQLaguerre (n + 1) (δ + 1) q +
          C ((1 - q ^ (n + 1)) / q ^ (δ + 2 * ((n + 1 : ℕ) : ℝ))) *
            monicQLaguerre n (δ + 1) q) := by
  induction n with
  | zero =>
    refine ⟨fun δ ↦ ?_, fun δ ↦ ?_⟩
    · refine Polynomial.funext fun z ↦ ?_
      simp only [Nat.zero_add, monicQLaguerre_one, monicQLaguerre_zero, Nat.cast_zero, mul_zero,
        add_zero, eval_sub, eval_add, eval_mul, eval_neg, eval_X, eval_C, eval_one]
      ring
    · refine Polynomial.funext fun z ↦ ?_
      simp only [Nat.zero_add, monicQLaguerre_one, monicQLaguerre_zero, Nat.cast_one, mul_one,
        pow_one, eval_sub, eval_add, eval_X, eval_C, Real.rpow_add hq, Real.rpow_one,
        rpow_ofNat_eq]
      have hu : q ^ δ ≠ 0 := (Real.rpow_pos_of_pos hq δ).ne'
      have hq0 : q ≠ 0 := hq.ne'
      field_simp
      ring
  | succ m ih =>
    rcases ih with ⟨ih_succ, ih_shift⟩
    have hsucc_step : ∀ δ : ℝ,
        monicQLaguerre (m + 2) δ q =
          -C ((1 - q ^ (δ + ((m + 1 : ℕ) : ℝ) + 1)) / q ^ (δ + 2 * ((m + 1 : ℕ) : ℝ) + 1)) *
              monicQLaguerre (m + 1) δ q +
            X * monicQLaguerre (m + 1) (δ + 1) q := by
      intro δ
      refine Polynomial.funext fun z ↦ ?_
      have h_sh := congrArg (eval z) (ih_shift δ)
      have h_su := congrArg (eval z) (ih_succ δ)
      simp only [monicQLaguerre_add_two, qLaguerreRecA_def, qLaguerreRecB_def,
        show m + 2 - 1 = m + 1 by omega, eval_sub, eval_add, eval_mul, eval_neg, eval_X, eval_C,
        Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Real.rpow_add hq, Real.rpow_sub hq,
        rpow_two_mul hq, rpow_four_mul hq, Real.rpow_natCast, Real.rpow_one, rpow_ofNat_eq,
        pow_succ q m, pow_add q m 2]
        at h_sh h_su ⊢
      have hu : q ^ δ ≠ 0 := (Real.rpow_pos_of_pos hq δ).ne'
      have hv : q ^ m ≠ 0 := (pow_pos hq m).ne'
      have hq0 : q ≠ 0 := hq.ne'
      linear_combination (norm := (field_simp; ring))
        z * h_sh - ((1 - q ^ m * q) / (q ^ δ * (q ^ m) ^ 2 * q ^ 2)) * h_su
    refine ⟨hsucc_step, fun δ ↦ ?_⟩
    rw [hsucc_step δ, monicQLaguerre_add_two m (δ + 1) q]
    refine Polynomial.funext fun z ↦ ?_
    have h_sh := congrArg (eval z) (ih_shift δ)
    simp only [qLaguerreRecA_def, qLaguerreRecB_def, show m + 2 - 1 = m + 1 by omega,
      eval_sub, eval_add, eval_mul, eval_neg, eval_X, eval_C,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Real.rpow_add hq, Real.rpow_sub hq,
      rpow_two_mul hq, rpow_four_mul hq, Real.rpow_natCast, Real.rpow_one, rpow_ofNat_eq,
      pow_succ q m, pow_add q m 2]
      at h_sh ⊢
    have hu : q ^ δ ≠ 0 := (Real.rpow_pos_of_pos hq δ).ne'
    have hv : q ^ m ≠ 0 := (pow_pos hq m).ne'
    have hq0 : q ≠ 0 := hq.ne'
    linear_combination (norm := (field_simp; ring))
      -((1 - q ^ δ * q ^ m * q ^ 2) / (q ^ δ * (q ^ m) ^ 2 * q ^ 3)) * h_sh

/-- Mixed degree-parameter recurrence
$\tilde{L}_{n+1}^{(\delta)}(X; q) = -\frac{1 - q^{\delta + n + 1}}{q^{\delta + 2n + 1}}
\tilde{L}_n^{(\delta)}(X; q) + X \tilde{L}_n^{(\delta + 1)}(X; q)$ for $0 < q$. -/
theorem monicQLaguerre_succ_eq (n : ℕ) (δ : ℝ) {q : ℝ} (hq : 0 < q) :
    monicQLaguerre (n + 1) δ q =
      -C ((1 - q ^ (δ + (n : ℝ) + 1)) / q ^ (δ + 2 * (n : ℝ) + 1)) * monicQLaguerre n δ q +
        X * monicQLaguerre n (δ + 1) q :=
  (monicQLaguerre_succ_and_shift hq n).1 δ

/-- Two-term parameter-shift relation
$\tilde{L}_{n+1}^{(\delta)}(X; q) = \tilde{L}_{n+1}^{(\delta + 1)}(X; q) +
\frac{1 - q^{n+1}}{q^{\delta + 2(n+1)}} \tilde{L}_n^{(\delta + 1)}(X; q)$ for $0 < q$. -/
theorem monicQLaguerre_param_shift (n : ℕ) (δ : ℝ) {q : ℝ} (hq : 0 < q) :
    monicQLaguerre (n + 1) δ q =
      monicQLaguerre (n + 1) (δ + 1) q +
        C ((1 - q ^ (n + 1)) / q ^ (δ + 2 * ((n + 1 : ℕ) : ℝ))) * monicQLaguerre n (δ + 1) q :=
  (monicQLaguerre_succ_and_shift hq n).2 δ

/-! ### Constant term at zero and hypergeometric bridges -/

/-- Closed-form constant term
$\tilde{L}_n^{(\delta)}(0; q) = \frac{(-1)^n (q^{\delta + 1}; q)_n}{q^{n(\delta + n)}}$
for $0 < q$. -/
theorem eval_zero_monicQLaguerre (n : ℕ) (δ : ℝ) {q : ℝ} (hq : 0 < q) :
    (monicQLaguerre n δ q).eval 0 =
      (-1 : ℝ) ^ n * TauCeti.qPochhammer (q ^ (δ + 1)) q n / q ^ ((n : ℝ) * (δ + (n : ℝ))) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsu := congrArg (eval 0) (monicQLaguerre_succ_eq m δ hq)
    simp only [eval_add, eval_mul, eval_neg, eval_C, eval_X, zero_mul, add_zero] at hsu
    rw [hsu, ih, TauCeti.qPochhammer_succ, pow_succ (-1 : ℝ) m,
      show q ^ (δ + (m : ℝ) + 1) = q ^ (δ + 1) * q ^ m by
        rw [show δ + (m : ℝ) + 1 = (δ + 1) + (m : ℝ) by ring, Real.rpow_add hq, Real.rpow_natCast],
      show q ^ (((m + 1 : ℕ) : ℝ) * (δ + ((m + 1 : ℕ) : ℝ))) =
          q ^ (δ + 2 * (m : ℝ) + 1) * q ^ ((m : ℝ) * (δ + (m : ℝ))) by
        rw [← Real.rpow_add hq]; congr 1; push_cast; ring]
    have hd1 : q ^ (δ + 2 * (m : ℝ) + 1) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
    have hd2 : q ^ ((m : ℝ) * (δ + (m : ℝ))) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
    field_simp

/-- Strict positivity of $(-1)^n \tilde{L}_n^{(\alpha)}(0; q)$ for $-1 < \alpha$ and $0 < q < 1$. -/
theorem eval_zero_monicQLaguerre_sign_of_gt_neg_one (n : ℕ) {α q : ℝ} (hα : -1 < α)
    (hq₀ : 0 < q) (hq₁ : q < 1) :
    0 < (-1 : ℝ) ^ n * (monicQLaguerre n α q).eval 0 := by
  rw [eval_zero_monicQLaguerre n α hq₀,
    show (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * TauCeti.qPochhammer (q ^ (α + 1)) q n /
        q ^ ((n : ℝ) * (α + (n : ℝ)))) =
      TauCeti.qPochhammer (q ^ (α + 1)) q n / q ^ ((n : ℝ) * (α + (n : ℝ))) by
      rw [← mul_div_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
        one_mul]]
  exact div_pos
    (TauCeti.qPochhammer_pos (Real.rpow_lt_one hq₀.le hq₁ (by linarith)) hq₀.le hq₁.le n)
    (Real.rpow_pos_of_pos hq₀ _)

/-- Strict positivity of $(-1)^{n - 1} \tilde{L}_n^{(\delta)}(0; q)$ for $1 \le n$,
$-2 < \delta < -1$, and $0 < q < 1$. -/
theorem eval_zero_monicQLaguerre_sign_of_mem_Ioo {n : ℕ} {δ q : ℝ} (hn : 1 ≤ n) (hδ₀ : -2 < δ)
    (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    0 < (-1 : ℝ) ^ (n - 1) * (monicQLaguerre n δ q).eval 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, eval_zero_monicQLaguerre (m + 1) δ hq₀, TauCeti.qPochhammer_succ_left,
    show q ^ (δ + 1) * q = q ^ (δ + 2) by
      rw [show δ + 2 = (δ + 1) + 1 by ring, Real.rpow_add hq₀ (δ + 1) 1, Real.rpow_one],
    show (-1 : ℝ) ^ m * ((-1 : ℝ) ^ (m + 1) * ((1 - q ^ (δ + 1)) *
        TauCeti.qPochhammer (q ^ (δ + 2)) q m) /
        q ^ (((m + 1 : ℕ) : ℝ) * (δ + ((m + 1 : ℕ) : ℝ)))) =
      (-(1 - q ^ (δ + 1))) * TauCeti.qPochhammer (q ^ (δ + 2)) q m /
        q ^ (((m + 1 : ℕ) : ℝ) * (δ + ((m + 1 : ℕ) : ℝ))) by
      rw [pow_succ (-1 : ℝ) m, ← mul_div_assoc]
      congr 1
      have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      linear_combination (-(1 - q ^ (δ + 1)) * TauCeti.qPochhammer (q ^ (δ + 2)) q m) * hsq]
  exact div_pos
    (mul_pos (neg_pos.mpr (one_sub_rpow_neg hq₀ hq₁ (by linarith)))
      (TauCeti.qPochhammer_pos (Real.rpow_lt_one hq₀.le hq₁ (by linarith)) hq₀.le hq₁.le m))
    (Real.rpow_pos_of_pos hq₀ _)

/-- Nonvanishing $(q^{\delta + 1}; q)_n \ne 0$ when $-1 < \delta$ and $0 < q < 1$. -/
theorem qPochhammer_rpow_ne_zero_of_gt_neg_one (n : ℕ) {δ q : ℝ} (hδ : -1 < δ)
    (hq₀ : 0 < q) (hq₁ : q < 1) : TauCeti.qPochhammer (q ^ (δ + 1)) q n ≠ 0 :=
  (TauCeti.qPochhammer_pos (Real.rpow_lt_one hq₀.le hq₁ (by linarith)) hq₀.le hq₁.le n).ne'

/-- Nonvanishing $(q^{\delta + 1}; q)_n \ne 0$ when $-2 < \delta < -1$ and $0 < q < 1$. -/
theorem qPochhammer_rpow_ne_zero_of_mem_Ioo (n : ℕ) {δ q : ℝ} (hδ₀ : -2 < δ) (hδ₁ : δ < -1)
    (hq₀ : 0 < q) (hq₁ : q < 1) : TauCeti.qPochhammer (q ^ (δ + 1)) q n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]; intro k _
  cases k with
  | zero => rw [pow_zero, mul_one]; exact (one_lt_rpow_of_neg hq₀ hq₁ (by linarith)).ne'
  | succ j =>
    rw [← Real.rpow_natCast, ← Real.rpow_add hq₀]
    exact (Real.rpow_lt_one hq₀.le hq₁ (by push_cast; linarith)).ne

private theorem qPochhammer_inv_pow_diff {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1) (n j : ℕ) :
    TauCeti.qPochhammer ((q ^ n)⁻¹) q (j + 1) / TauCeti.qPochhammer q q (j + 1) -
      TauCeti.qPochhammer ((q ^ n)⁻¹) q j / TauCeti.qPochhammer q q j =
      TauCeti.qPochhammer ((q ^ (n + 1))⁻¹) q (j + 1) / TauCeti.qPochhammer q q (j + 1) *
        q ^ (j + 1) := by
  have hq0 : q ≠ 0 := hq₀.ne'
  have hpq := qPochhammer_self_ne_zero hq₀ hq₁ j
  have hqj : 1 - q ^ j * q ≠ 0 := by rw [← pow_succ]; exact one_sub_pow_ne_zero hq₀ hq₁ (by omega)
  rw [TauCeti.qPochhammer_succ ((q ^ n)⁻¹) q j,
    show TauCeti.qPochhammer q q (j + 1) = TauCeti.qPochhammer q q j * (1 - q ^ (j + 1)) by
      rw [TauCeti.qPochhammer_succ, ← pow_succ'],
    TauCeti.qPochhammer_succ_left ((q ^ (n + 1))⁻¹) q j,
    show (q ^ (n + 1))⁻¹ * q = (q ^ n)⁻¹ by rw [pow_succ]; field_simp,
    pow_succ q n, pow_succ q j]
  field_simp; ring

private theorem qLaguerre_mixed_rec {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1) (n : ℕ) (δ z : ℝ) :
    (1 - q ^ (n + 1)) * QCalculus.qLaguerre (n + 1) δ q z =
      (1 - q ^ (δ + (n : ℝ) + 1)) * QCalculus.qLaguerre n δ q z -
        q ^ (δ + (n : ℝ) + 1) * z * QCalculus.qLaguerre n (δ + 1) q z := by
  have hq0 : q ≠ 0 := hq₀.ne'
  have hqq_n := qPochhammer_self_ne_zero hq₀ hq₁ n
  have hqn1 := one_sub_pow_ne_zero hq₀ hq₁ (k := n + 1) (by omega)
  have hpoch_cancel : (1 - q ^ (n + 1)) * (TauCeti.qPochhammer q q (n + 1))⁻¹ =
      (TauCeti.qPochhammer q q n)⁻¹ := by
    rw [TauCeti.qPochhammer_succ, ← pow_succ', mul_inv]; field_simp
  let T : ℕ → ℝ := fun k ↦
    TauCeti.qPochhammer ((q ^ n)⁻¹) q k / TauCeti.qPochhammer q q k * (q ^ ((n : ℝ) + δ + 1)) ^ k
  have hTn1 : T (n + 1) = 0 := by
    simp only [T, QCalculus.qPochhammer_inv_pow_eq_zero_of_lt hq0 (Nat.lt_succ_self n),
      zero_div, zero_mul]
  rw [QCalculus.qLaguerre_eq_sum_range hq0 (n + 1) δ z,
    QCalculus.qLaguerre_eq_sum_range hq0 n δ z, QCalculus.qLaguerre_eq_sum_range hq0 n (δ + 1) z,
    ← mul_assoc (1 - q ^ (n + 1)), hpoch_cancel, mul_left_comm (1 - q ^ (δ + (n : ℝ) + 1)),
    show q ^ (δ + (n : ℝ) + 1) * z * ((TauCeti.qPochhammer q q n)⁻¹ *
        ∑ k ∈ Finset.range (n + 1),
          TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer (-z) q k /
            TauCeti.qPochhammer q q k * (q ^ ((n : ℝ) + (δ + 1) + 1)) ^ k) =
      (TauCeti.qPochhammer q q n)⁻¹ *
        (q ^ (δ + (n : ℝ) + 1) * z * ∑ k ∈ Finset.range (n + 1),
          TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer (-z) q k /
            TauCeti.qPochhammer q q k * (q ^ ((n : ℝ) + (δ + 1) + 1)) ^ k) by ring, ← mul_sub]
  congr 1
  have hrhs : (1 - q ^ (δ + (n : ℝ) + 1)) * (∑ k ∈ Finset.range (n + 1),
          TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer (-z) q k /
            TauCeti.qPochhammer q q k * (q ^ ((n : ℝ) + δ + 1)) ^ k) -
        q ^ (δ + (n : ℝ) + 1) * z * (∑ k ∈ Finset.range (n + 1),
          TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer (-z) q k /
            TauCeti.qPochhammer q q k * (q ^ ((n : ℝ) + (δ + 1) + 1)) ^ k) =
      (∑ k ∈ Finset.range (n + 2), T k * TauCeti.qPochhammer (-z) q k) -
        ∑ j ∈ Finset.range (n + 1),
          T j * q ^ ((n : ℝ) + δ + 1) * TauCeti.qPochhammer (-z) q (j + 1) := by
    rw [Finset.sum_range_succ _ (n + 1), hTn1, zero_mul, add_zero,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hqj : q ^ j ≠ 0 := pow_ne_zero j hq0
    have hz_step : -z * TauCeti.qPochhammer (-z) q j =
        (q ^ j)⁻¹ * (TauCeti.qPochhammer (-z) q j - TauCeti.qPochhammer (-z) q (j + 1)) := by
      rw [TauCeti.qPochhammer_succ (-z) q j]; field_simp; ring
    have hq_pow : (q ^ ((n : ℝ) + (δ + 1) + 1)) ^ j = (q ^ ((n : ℝ) + δ + 1)) ^ j * q ^ j := by
      rw [show (n : ℝ) + (δ + 1) + 1 = ((n : ℝ) + δ + 1) + 1 by ring,
        Real.rpow_add hq₀, Real.rpow_one, mul_pow]
    simp only [T]
    rw [show q ^ (δ + (n : ℝ) + 1) = q ^ ((n : ℝ) + δ + 1) by congr 1; ring, hq_pow]
    linear_combination (norm := (field_simp; ring))
      (TauCeti.qPochhammer ((q ^ n)⁻¹) q j / TauCeti.qPochhammer q q j *
        q ^ ((n : ℝ) + δ + 1) * (q ^ ((n : ℝ) + δ + 1)) ^ j * q ^ j) * hz_step
  rw [hrhs, Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' _ (n + 1),
    add_sub_right_comm, ← Finset.sum_sub_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) (by simp [T])
  simp only [T]
  have hdiff := qPochhammer_inv_pow_diff hq₀ hq₁ n j
  rw [show (q ^ (((n + 1 : ℕ) : ℝ) + δ + 1)) ^ (j + 1) =
        (q ^ ((n : ℝ) + δ + 1)) ^ (j + 1) * q ^ (j + 1) by
      rw [show ((n + 1 : ℕ) : ℝ) + δ + 1 = ((n : ℝ) + δ + 1) + 1 by push_cast; ring,
        Real.rpow_add hq₀, Real.rpow_one, mul_pow],
    pow_succ (q ^ ((n : ℝ) + δ + 1)) j]
  linear_combination (norm := ring)
    -(TauCeti.qPochhammer (-z) q (j + 1) * (q ^ ((n : ℝ) + δ + 1)) ^ j *
        q ^ ((n : ℝ) + δ + 1)) * hdiff

/-- Evaluation bridge expressing `monicQLaguerre n δ q` at `z` in terms of `QCalculus.qLaguerre`
for $0 < q$ and $q \ne 1$:
$\tilde{L}_n^{(\delta)}(z; q) = (-1)^n q^{-n(\delta + n)} (q; q)_n L_n^{(\delta)}(z; q)$. -/
theorem eval_monicQLaguerre_eq_qLaguerre (n : ℕ) (δ : ℝ) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1)
    (z : ℝ) :
    (monicQLaguerre n δ q).eval z =
      (-1 : ℝ) ^ n * (q ^ ((n : ℝ) * (δ + (n : ℝ))))⁻¹ * TauCeti.qPochhammer q q n *
        QCalculus.qLaguerre n δ q z := by
  induction n generalizing δ with
  | zero => simp
  | succ m ih =>
    have hsu := congrArg (eval z) (monicQLaguerre_succ_eq m δ hq₀)
    simp only [eval_add, eval_mul, eval_neg, eval_C, eval_X] at hsu
    rw [hsu, ih δ, ih (δ + 1), TauCeti.qPochhammer_succ q q m, ← pow_succ' q m,
      pow_succ (-1 : ℝ) m]
    have hrec := qLaguerre_mixed_rec hq₀ hq₁ m δ z
    have hexp1 : q ^ (((m + 1 : ℕ) : ℝ) * (δ + ((m + 1 : ℕ) : ℝ))) =
        q ^ ((m : ℝ) * (δ + (m : ℝ))) * q ^ (δ + 2 * (m : ℝ) + 1) := by
      rw [← Real.rpow_add hq₀]; congr 1; push_cast; ring
    have hexp2 : q ^ ((m : ℝ) * (δ + 1 + (m : ℝ))) =
        q ^ ((m : ℝ) * (δ + (m : ℝ))) * q ^ (δ + 2 * (m : ℝ) + 1) /
          q ^ (δ + (m : ℝ) + 1) := by
      have h4 : q ^ (δ + (m : ℝ) + 1) ≠ 0 := (Real.rpow_pos_of_pos hq₀ _).ne'
      rw [eq_div_iff h4, ← Real.rpow_add hq₀, ← hexp1]; congr 1; push_cast; ring
    have hd1 : q ^ ((m : ℝ) * (δ + (m : ℝ))) ≠ 0 := (Real.rpow_pos_of_pos hq₀ _).ne'
    have hd2 : q ^ (δ + 2 * (m : ℝ) + 1) ≠ 0 := (Real.rpow_pos_of_pos hq₀ _).ne'
    have hd4 : q ^ (δ + (m : ℝ) + 1) ≠ 0 := (Real.rpow_pos_of_pos hq₀ _).ne'
    rw [hexp1, hexp2]
    linear_combination (norm := (field_simp; ring))
      ((-1 : ℝ) ^ m * TauCeti.qPochhammer q q m /
        (q ^ ((m : ℝ) * (δ + (m : ℝ))) * q ^ (δ + 2 * (m : ℝ) + 1))) * hrec

private theorem phi11_inv_pow_contiguous {q b : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1) {n : ℕ}
    (hb : TauCeti.qPochhammer b q (n + 1) ≠ 0) (w : ℝ) :
    QCalculus.phi11 ((q ^ (n + 1))⁻¹) b q (q * w) =
      QCalculus.phi11 ((q ^ n)⁻¹) b q w +
        w / (1 - b) * QCalculus.phi11 ((q ^ n)⁻¹) (b * q) q (q * w) := by
  have hq0 : q ≠ 0 := hq₀.ne'
  have h1b : 1 - b ≠ 0 := fun h ↦
    hb (by rw [TauCeti.qPochhammer_succ_left, h, zero_mul])
  have hpad : ∑ k ∈ Finset.range (n + 1),
        TauCeti.qPochhammer ((q ^ n)⁻¹) q k /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer b q k) *
          ((-1 : ℝ) ^ k * q ^ k.choose 2) * w ^ k =
      ∑ k ∈ Finset.range (n + 2),
        TauCeti.qPochhammer ((q ^ n)⁻¹) q k /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer b q k) *
          ((-1 : ℝ) ^ k * q ^ k.choose 2) * w ^ k := by
    rw [Finset.sum_range_succ _ (n + 1),
      QCalculus.qPochhammer_inv_pow_eq_zero_of_lt hq0 (Nat.lt_succ_self n),
      zero_div, zero_mul, zero_mul, add_zero]
  rw [QCalculus.phi11_inv_pow_eq_sum_range hq0 (n + 1) b (q * w),
    QCalculus.phi11_inv_pow_eq_sum_range hq0 n b w, hpad,
    QCalculus.phi11_inv_pow_eq_sum_range hq0 n (b * q) (q * w),
    Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' _ (n + 1),
    Finset.mul_sum, add_right_comm _ _ (∑ k ∈ Finset.range (n + 1), _), ← Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ ?_) (by simp)
  have hbj1 : TauCeti.qPochhammer b q (j + 1) ≠ 0 :=
    TauCeti.qPochhammer_ne_zero_iff.mpr fun i hi ↦
      TauCeti.qPochhammer_ne_zero_iff.mp hb i (lt_of_lt_of_le hi (Finset.mem_range.mp hj))
  have hbqj : TauCeti.qPochhammer (b * q) q j ≠ 0 := fun h0 ↦
    hbj1 (by rw [TauCeti.qPochhammer_succ_left, h0, mul_zero])
  have hqqj1 := qPochhammer_self_ne_zero hq₀ hq₁ (j + 1)
  have hqqj := qPochhammer_self_ne_zero hq₀ hq₁ j
  have hcho : (j + 1).choose 2 = j.choose 2 + j := by
    rw [Nat.choose_succ_succ j 1, Nat.choose_one_right, add_comm]
  have hdiff := qPochhammer_inv_pow_diff hq₀ hq₁ n j
  rw [hcho, pow_add q (j.choose 2) j, pow_succ (-1 : ℝ) j, mul_pow q w (j + 1), pow_succ w j,
    mul_pow q w j, TauCeti.qPochhammer_succ_left b q j]
  linear_combination (norm := (field_simp; ring))
    ((-1 : ℝ) ^ j * (-1) * q ^ j.choose 2 * q ^ j * w ^ j * w /
      ((1 - b) * TauCeti.qPochhammer (b * q) q j)) * hdiff.symm

/-- Evaluation bridge expressing `monicQLaguerre n δ q` at `z` in terms of `QCalculus.phi11`
for $0 < q$ and $(q^{\delta + 1}; q)_n \ne 0$:
$\tilde{L}_n^{(\delta)}(z; q) = \frac{(-1)^n (q^{\delta + 1}; q)_n}{q^{n(\delta + n)}}
{}_1\phi_1(q^{-n}; q^{\delta + 1}; q, -q^{\delta + n + 1} z)$. -/
theorem eval_monicQLaguerre_eq_phi11 (n : ℕ) {δ q : ℝ} (hq : 0 < q)
    (hpoch : TauCeti.qPochhammer (q ^ (δ + 1)) q n ≠ 0) (z : ℝ) :
    (monicQLaguerre n δ q).eval z =
      (-1 : ℝ) ^ n * TauCeti.qPochhammer (q ^ (δ + 1)) q n / q ^ ((n : ℝ) * (δ + (n : ℝ))) *
        QCalculus.phi11 (q⁻¹ ^ n) (q ^ (δ + 1)) q (-(q ^ (δ + (n : ℝ) + 1) * z)) := by
  induction n generalizing δ with
  | zero => rw [inv_pow, QCalculus.phi11_inv_pow_eq_sum_range hq.ne' 0]; simp
  | succ m ih =>
    have hq1 : q ≠ 1 := fun h1 ↦ by subst h1; exact hpoch (by simp)
    have hp_m : TauCeti.qPochhammer (q ^ (δ + 1)) q m ≠ 0 := fun h0 ↦
      hpoch (by rw [TauCeti.qPochhammer_succ, h0, zero_mul])
    have h1b : 1 - q ^ (δ + 1) ≠ 0 := fun h0 ↦
      hpoch (by rw [TauCeti.qPochhammer_succ_left, h0, zero_mul])
    have hshift_b : q ^ (δ + 1) * q = q ^ (δ + 1 + 1) := by
      rw [Real.rpow_add hq (δ + 1) 1, Real.rpow_one]
    have hp_m_shift : TauCeti.qPochhammer (q ^ (δ + 1 + 1)) q m ≠ 0 := fun h0 ↦
      hpoch (by rw [TauCeti.qPochhammer_succ_left, hshift_b, h0, mul_zero])
    have hsu := congrArg (eval z) (monicQLaguerre_succ_eq m δ hq)
    simp only [eval_add, eval_mul, eval_neg, eval_C, eval_X] at hsu
    rw [hsu, ih hp_m, ih hp_m_shift]
    have hcont := phi11_inv_pow_contiguous hq hq1 hpoch (-(q ^ (δ + (m : ℝ) + 1) * z))
    have hw1 : q * -(q ^ (δ + (m : ℝ) + 1) * z) = -(q ^ (δ + ((m + 1 : ℕ) : ℝ) + 1) * z) := by
      rw [show δ + ((m + 1 : ℕ) : ℝ) + 1 = 1 + (δ + (m : ℝ) + 1) by push_cast; ring,
        Real.rpow_add hq 1 (δ + (m : ℝ) + 1), Real.rpow_one]; ring
    have hw_eq : -(q ^ (δ + ((m + 1 : ℕ) : ℝ) + 1) * z) = -(q ^ (δ + 1 + (m : ℝ) + 1) * z) := by
      congr 2; congr 1; push_cast; ring
    simp only [inv_pow] at hcont ⊢
    rw [hw1, hshift_b] at hcont; rw [hcont, hw_eq]
    set P1 := QCalculus.phi11 ((q ^ m)⁻¹) (q ^ (δ + 1)) q (-(q ^ (δ + (m : ℝ) + 1) * z))
    set P2 := QCalculus.phi11 ((q ^ m)⁻¹) (q ^ (δ + 1 + 1)) q (-(q ^ (δ + 1 + (m : ℝ) + 1) * z))
    have hbm : q ^ (δ + 1) * q ^ m = q ^ (δ + (m : ℝ) + 1) := by
      rw [show δ + (m : ℝ) + 1 = (δ + 1) + (m : ℝ) by ring,
        Real.rpow_add hq (δ + 1) (m : ℝ), Real.rpow_natCast]
    have hexp1 : q ^ (((m + 1 : ℕ) : ℝ) * (δ + ((m + 1 : ℕ) : ℝ))) =
        q ^ ((m : ℝ) * (δ + (m : ℝ))) * q ^ (δ + 2 * (m : ℝ) + 1) := by
      rw [← Real.rpow_add hq]; congr 1; push_cast; ring
    have hexp2 : q ^ (((m + 1 : ℕ) : ℝ) * (δ + ((m + 1 : ℕ) : ℝ))) =
        q ^ ((m : ℝ) * (δ + 1 + (m : ℝ))) * q ^ (δ + (m : ℝ) + 1) := by
      rw [← Real.rpow_add hq]; congr 1; push_cast; ring
    have hd1 : q ^ ((m : ℝ) * (δ + (m : ℝ))) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
    have hd2 : q ^ (δ + 2 * (m : ℝ) + 1) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
    have hd3 : q ^ ((m : ℝ) * (δ + 1 + (m : ℝ))) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
    have hd4 : q ^ (δ + (m : ℝ) + 1) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
    have hterm1 : -((1 - q ^ (δ + (m : ℝ) + 1)) / q ^ (δ + 2 * (m : ℝ) + 1)) *
        ((-1 : ℝ) ^ m * TauCeti.qPochhammer (q ^ (δ + 1)) q m /
          q ^ ((m : ℝ) * (δ + (m : ℝ))) * P1) =
        (-1 : ℝ) ^ (m + 1) * TauCeti.qPochhammer (q ^ (δ + 1)) q (m + 1) /
          q ^ (((m + 1 : ℕ) : ℝ) * (δ + ((m + 1 : ℕ) : ℝ))) * P1 := by
      rw [TauCeti.qPochhammer_succ, hbm, hexp1, pow_succ (-1 : ℝ) m]; field_simp
    have hterm2 : z * ((-1 : ℝ) ^ m * TauCeti.qPochhammer (q ^ (δ + 1 + 1)) q m /
          q ^ ((m : ℝ) * (δ + 1 + (m : ℝ))) * P2) =
        (-1 : ℝ) ^ (m + 1) * TauCeti.qPochhammer (q ^ (δ + 1)) q (m + 1) /
          q ^ (((m + 1 : ℕ) : ℝ) * (δ + ((m + 1 : ℕ) : ℝ))) *
          (-(q ^ (δ + (m : ℝ) + 1) * z) / (1 - q ^ (δ + 1)) * P2) := by
      rw [TauCeti.qPochhammer_succ_left, hshift_b, hexp2, pow_succ (-1 : ℝ) m]; field_simp
    linear_combination hterm1 + hterm2

/-! ### Mixed $q$-contiguous relations in `ℝ[X]` -/

/-- Mixed $q$-contiguous relation
$\tilde{L}_n^{(\delta)}(X; q) = (X - b_n) \tilde{L}_{n-1}^{(\delta)}(X; q) -
\frac{1 - q^{n-1}}{q^{\delta + 2n - 2}} X \tilde{L}_{n-2}^{(\delta + 1)}(X; q)$
for $2 \le n$ and $0 < q$. -/
theorem monicQLaguerre_contiguous_s2t3e1 {n : ℕ} (hn : 2 ≤ n) (δ : ℝ) {q : ℝ} (hq : 0 < q) :
    monicQLaguerre n δ q =
      (X - C (qLaguerreParamB n δ q)) * monicQLaguerre (n - 1) δ q -
        C ((1 - q ^ (n - 1)) / q ^ (δ + 2 * (n : ℝ) - 2)) * X *
          monicQLaguerre (n - 2) (δ + 1) q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine Polynomial.funext fun z ↦ ?_
  have hsu := congrArg (eval z) (monicQLaguerre_succ_eq (m + 1) δ hq)
  have hsh := congrArg (eval z) (monicQLaguerre_param_shift m δ hq)
  simp only [qLaguerreParamB_def, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
    eval_sub, eval_add, eval_mul, eval_neg, eval_X, eval_C] at hsu hsh ⊢
  rw [show δ + ((m + 1 : ℕ) : ℝ) + 1 = δ + ((m + 2 : ℕ) : ℝ) by push_cast; ring,
    show δ + 2 * ((m + 1 : ℕ) : ℝ) + 1 = δ + 2 * ((m + 2 : ℕ) : ℝ) - 1 by push_cast; ring] at hsu
  rw [show δ + 2 * ((m + 1 : ℕ) : ℝ) = δ + 2 * ((m + 2 : ℕ) : ℝ) - 2 by push_cast; ring] at hsh
  linear_combination hsu - z * hsh

/-- Mixed $q$-contiguous relation
$X \tilde{L}_n^{(\delta + 2)}(X; q) = (X - c_n) \tilde{L}_n^{(\delta + 1)}(X; q) -
\frac{1 - q^{\delta + n + 1}}{q^{\delta + 2n + 1}} \tilde{L}_n^{(\delta)}(X; q)$ for $0 < q$. -/
theorem monicQLaguerre_contiguous_s3t1e1 (n : ℕ) (δ : ℝ) {q : ℝ} (hq : 0 < q) :
    X * monicQLaguerre n (δ + 2) q =
      (X - C (qLaguerreParamC n δ q)) * monicQLaguerre n (δ + 1) q -
        C ((1 - q ^ (δ + (n : ℝ) + 1)) / q ^ (δ + 2 * (n : ℝ) + 1)) * monicQLaguerre n δ q := by
  refine Polynomial.funext fun z ↦ ?_
  have hsu0 := congrArg (eval z) (monicQLaguerre_succ_eq n δ hq)
  have hsu1 := congrArg (eval z) (monicQLaguerre_succ_eq n (δ + 1) hq)
  have hsh := congrArg (eval z) (monicQLaguerre_param_shift n δ hq)
  rw [show δ + 1 + 1 = δ + 2 by ring] at hsu1
  simp only [qLaguerreParamC_def, eval_sub, eval_add, eval_mul, eval_neg, eval_X, eval_C,
    Nat.cast_add, Nat.cast_one, Real.rpow_add hq, rpow_two_mul hq, Real.rpow_natCast,
    Real.rpow_one, pow_succ q n]
    at hsu0 hsu1 hsh ⊢
  have hu : q ^ δ ≠ 0 := (Real.rpow_pos_of_pos hq δ).ne'
  have hv : q ^ n ≠ 0 := (pow_pos hq n).ne'
  have hq0 : q ≠ 0 := hq.ne'
  linear_combination (norm := (field_simp; ring)) -hsu1 - hsh + hsu0

/-- Mixed $q$-contiguous relation
$\frac{1 - q^{\delta + n + 1}}{1 - q^n} \tilde{L}_n^{(\delta)}(X; q) =
\frac{q^n (1 - q^{\delta + 1})}{1 - q^n} \tilde{L}_n^{(\delta + 1)}(X; q) +
X \tilde{L}_{n - 1}^{(\delta + 2)}(X; q)$ for $1 \le n$, $0 < q$, and $q \ne 1$. -/
theorem monicQLaguerre_contiguous_s3t3e1 {n : ℕ} (hn : 1 ≤ n) (δ : ℝ) {q : ℝ}
    (hq₀ : 0 < q) (hq₁ : q ≠ 1) :
    C ((1 - q ^ (δ + (n : ℝ) + 1)) / (1 - q ^ n)) * monicQLaguerre n δ q =
      C (q ^ n * (1 - q ^ (δ + 1)) / (1 - q ^ n)) * monicQLaguerre n (δ + 1) q +
        X * monicQLaguerre (n - 1) (δ + 2) q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine Polynomial.funext fun z ↦ ?_
  have hsu := congrArg (eval z) (monicQLaguerre_succ_eq m (δ + 1) hq₀)
  have hsh := congrArg (eval z) (monicQLaguerre_param_shift m δ hq₀)
  rw [show δ + 1 + 1 = δ + 2 by ring] at hsu
  simp only [Nat.add_sub_cancel, eval_add, eval_mul, eval_neg, eval_X, eval_C,
    Nat.cast_add, Nat.cast_one, Real.rpow_add hq₀, rpow_two_mul hq₀, Real.rpow_natCast,
    Real.rpow_one, pow_succ q m]
    at hsu hsh ⊢
  have hu : q ^ δ ≠ 0 := (Real.rpow_pos_of_pos hq₀ δ).ne'
  have hv : q ^ m ≠ 0 := (pow_pos hq₀ m).ne'
  have hq0 : q ≠ 0 := hq₀.ne'
  have hqm1 : 1 - q ^ m * q ≠ 0 := by
    rw [← pow_succ]; exact one_sub_pow_ne_zero hq₀ hq₁ (by omega)
  linear_combination (norm := (field_simp; ring))
    ((1 - q ^ δ * (q ^ m * q) * q) / (1 - q ^ m * q)) * hsh + hsu

/-- Mixed $q$-contiguous relation
$\frac{1 - q^{n - 1}}{1 - q^{\delta + n}} X^2 \tilde{L}_{n - 2}^{(\delta + 2)}(X; q) =
\frac{q^{\delta + 2n}}{1 - q^{\delta + n}} c_n \tilde{L}_n^{(\delta)}(X; q) +
(X + c_{n - 1}) \tilde{L}_{n - 1}^{(\delta)}(X; q)$
for $2 \le n$, $-2 < \delta$, and $0 < q < 1$. -/
theorem monicQLaguerre_contiguous_s3t4e1 {n : ℕ} {δ q : ℝ} (hn : 2 ≤ n) (hδ : -2 < δ)
    (hq₀ : 0 < q) (hq₁ : q < 1) :
    C ((1 - q ^ (n - 1)) / (1 - q ^ (δ + (n : ℝ)))) * X ^ 2 * monicQLaguerre (n - 2) (δ + 2) q =
      C (q ^ (δ + 2 * (n : ℝ)) / (1 - q ^ (δ + (n : ℝ))) * qLaguerreParamC n δ q) *
          monicQLaguerre n δ q +
        (X + C (qLaguerreParamC (n - 1) δ q)) * monicQLaguerre (n - 1) δ q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine Polynomial.funext fun z ↦ ?_
  have hsu1 := congrArg (eval z) (monicQLaguerre_succ_eq (m + 1) δ hq₀)
  have hsu2 := congrArg (eval z) (monicQLaguerre_succ_eq m (δ + 1) hq₀)
  have hs2 := congrArg (eval z) (monicQLaguerre_contiguous_s2t3e1 hn δ hq₀)
  rw [show δ + 1 + 1 = δ + 2 by ring] at hsu2
  have hdn := one_sub_rpow_dm2_ne_zero hδ hq₀ hq₁ m
  simp only [qLaguerreParamB_def, qLaguerreParamC_def,
    show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
    eval_sub, eval_add, eval_mul, eval_pow, eval_neg, eval_X, eval_C,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Real.rpow_add hq₀, Real.rpow_sub hq₀,
    rpow_two_mul hq₀, Real.rpow_natCast, Real.rpow_one, rpow_ofNat_eq, pow_succ q m]
    at hsu1 hsu2 hs2 ⊢
  have hu : q ^ δ ≠ 0 := (Real.rpow_pos_of_pos hq₀ δ).ne'
  have hv : q ^ m ≠ 0 := (pow_pos hq₀ m).ne'
  have hq0 : q ≠ 0 := hq₀.ne'
  generalize hDn : 1 - q ^ δ * (q ^ m * q ^ 2) = Dn at hdn hs2 ⊢
  linear_combination (norm := (field_simp; subst_vars; ring))
    -((1 - q ^ m * q) / Dn) * z * hsu2 - ((1 - q ^ m * q) / Dn) * hsu1 + hs2

/-- Mixed $q$-contiguous relation
$X^3 \tilde{L}_{n - 2}^{(\delta + 3)}(X; q) =
\frac{1 - q^{\delta + n + 1}}{1 - q^{n - 1}} b_n (X - A_n) \tilde{L}_{n - 1}^{(\delta)}(X; q) +
(X - A_{n - \delta - 2}) \tilde{L}_n^{(\delta)}(X; q)$
for $2 \le n$, $-2 < \delta$, and $0 < q < 1$. -/
theorem monicQLaguerre_contiguous_s4e1 {n : ℕ} {δ q : ℝ} (hn : 2 ≤ n) (hδ : -2 < δ)
    (hq₀ : 0 < q) (hq₁ : q < 1) :
    X ^ 3 * monicQLaguerre (n - 2) (δ + 3) q =
      C ((1 - q ^ (δ + (n : ℝ) + 1)) / (1 - q ^ (n - 1)) * qLaguerreParamB n δ q) *
          (X - C (qLaguerreBoundA (n : ℝ) δ q)) * monicQLaguerre (n - 1) δ q +
        (X - C (qLaguerreBoundA ((n : ℝ) - δ - 2) δ q)) * monicQLaguerre n δ q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine Polynomial.funext fun z ↦ ?_
  have hs3t1 := congrArg (eval z) (monicQLaguerre_contiguous_s3t1e1 m (δ + 1) hq₀)
  have hs3t4 := congrArg (eval z) (monicQLaguerre_contiguous_s3t4e1 hn hδ hq₀ hq₁)
  have hs2t3 := congrArg (eval z) (monicQLaguerre_contiguous_s2t3e1 hn δ hq₀)
  rw [show δ + 1 + 2 = δ + 3 by ring, show δ + 1 + 1 = δ + 2 by ring] at hs3t1
  have hqm1 : 1 - q ^ m * q ≠ 0 := by
    rw [← pow_succ]; exact (one_sub_pow_pos hq₀ hq₁ (by omega)).ne'
  have hdn := one_sub_rpow_dm2_ne_zero hδ hq₀ hq₁ m
  have hdn1 := one_sub_rpow_dm2_one_ne_zero hδ hq₀ hq₁ m
  simp only [qLaguerreBoundA_def,
    show δ + (((m + 2 : ℕ) : ℝ) - δ - 2) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring]
  simp only [qLaguerreParamB_def, qLaguerreParamC_def,
    show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
    eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Real.rpow_add hq₀, Real.rpow_sub hq₀,
    rpow_two_mul hq₀, Real.rpow_natCast, Real.rpow_one, rpow_ofNat_eq, pow_succ q m]
    at hs3t1 hs3t4 hs2t3 ⊢
  have hu : q ^ δ ≠ 0 := (Real.rpow_pos_of_pos hq₀ δ).ne'
  have hv : q ^ m ≠ 0 := (pow_pos hq₀ m).ne'
  have hq0 : q ≠ 0 := hq₀.ne'
  generalize hDn1 : 1 - q ^ δ * (q ^ m * q ^ 2) * q = Dn1 at hdn1 ⊢
  generalize hDn : 1 - q ^ δ * (q ^ m * q ^ 2) = Dn at hdn hs3t4 hs2t3 ⊢
  generalize hDm1 : 1 - q ^ m * q = Dm1 at hqm1 hs3t4 hs2t3 ⊢
  linear_combination (norm := (field_simp; subst_vars; ring))
    z ^ 2 * hs3t1 +
      (z - -(1 - q ^ δ * q * q) / (q ^ δ * q * q ^ m * q)) * (Dn / Dm1) * hs3t4 -
      (Dn / Dm1) * z * hs2t3

/-- Mixed $q$-contiguous relation
$X^4 \tilde{L}_{n - 2}^{(\delta + 4)}(X; q) =
\frac{A_{n - \delta - 2} b_n ((1 - q^n) + q(1 - q^{\delta + n + 1}))}{q^n (1 - q^{\delta + 1})}
(X - B_n) \tilde{L}_{n - 1}^{(\delta)}(X; q) +
\left(X^2 + \frac{(1 + q)(1 - q^{\delta + 2})}{q^{\delta + n + 1}} X -
\frac{A_{n - \delta - 2} (1 - q^{\delta + 3})}{q^{\delta + n + 1}}\right)
\tilde{L}_n^{(\delta)}(X; q)$
for $2 \le n$, $-2 < \delta < -1$, and $0 < q < 1$. -/
theorem monicQLaguerre_contiguous_s4e2 {n : ℕ} {δ q : ℝ} (hn : 2 ≤ n) (hδ₀ : -2 < δ)
    (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    X ^ 4 * monicQLaguerre (n - 2) (δ + 4) q =
      C (qLaguerreBoundA ((n : ℝ) - δ - 2) δ q * qLaguerreParamB n δ q *
            ((1 - q ^ n) + q * (1 - q ^ (δ + (n : ℝ) + 1))) /
          (q ^ n * (1 - q ^ (δ + 1)))) *
        (X - C (qLaguerreBoundB n δ q)) * monicQLaguerre (n - 1) δ q +
      (X ^ 2 + C ((1 + q) * (1 - q ^ (δ + 2)) / q ^ (δ + (n : ℝ) + 1)) * X -
          C (qLaguerreBoundA ((n : ℝ) - δ - 2) δ q * (1 - q ^ (δ + 3)) /
            q ^ (δ + (n : ℝ) + 1))) *
        monicQLaguerre n δ q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine Polynomial.funext fun z ↦ ?_
  have hs3t1 := congrArg (eval z) (monicQLaguerre_contiguous_s3t1e1 m (δ + 2) hq₀)
  have hs4e1 := congrArg (eval z) (monicQLaguerre_contiguous_s4e1 hn hδ₀ hq₀ hq₁)
  have hs3t4 := congrArg (eval z) (monicQLaguerre_contiguous_s3t4e1 hn hδ₀ hq₀ hq₁)
  rw [show δ + 2 + 2 = δ + 4 by ring, show δ + 2 + 1 = δ + 3 by ring] at hs3t1
  have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast hn
  have hqm1 : 1 - q ^ m * q ≠ 0 := by
    rw [← pow_succ]; exact (one_sub_pow_pos hq₀ hq₁ (by omega)).ne'
  have hqd1 : 1 - q ^ δ * q ≠ 0 := by
    simpa only [Real.rpow_add hq₀, Real.rpow_one] using
      (one_sub_rpow_neg hq₀ hq₁ (x := δ + 1) (by linarith)).ne
  have hdn := one_sub_rpow_dm2_ne_zero hδ₀ hq₀ hq₁ m
  have hdn1 := one_sub_rpow_dm2_one_ne_zero hδ₀ hq₀ hq₁ m
  have hdenB : (1 - q ^ m * q ^ 2) + q * (1 - q ^ δ * (q ^ m * q ^ 2) * q) ≠ 0 := by
    simpa only [pow_add q m 2, Nat.cast_add, Nat.cast_ofNat, Real.rpow_add hq₀, Real.rpow_natCast,
      Real.rpow_one, rpow_ofNat_eq] using
      (add_pos (one_sub_pow_pos hq₀ hq₁ (k := m + 2) (by omega))
        (mul_pos hq₀ (one_sub_rpow_pos hq₀ hq₁ (x := δ + ((m + 2 : ℕ) : ℝ) + 1) (by linarith)))).ne'
  simp only [qLaguerreBoundA_def,
    show δ + (((m + 2 : ℕ) : ℝ) - δ - 2) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring] at hs4e1 ⊢
  simp only [qLaguerreParamB_def, qLaguerreParamC_def, qLaguerreBoundB_def,
    show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
    eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Real.rpow_add hq₀, Real.rpow_sub hq₀,
    rpow_two_mul hq₀, Real.rpow_natCast, Real.rpow_one, rpow_ofNat_eq,
    pow_succ q m, pow_add q m 2]
    at hs3t1 hs4e1 hs3t4 ⊢
  have hu : q ^ δ ≠ 0 := (Real.rpow_pos_of_pos hq₀ δ).ne'
  have hv : q ^ m ≠ 0 := (pow_pos hq₀ m).ne'
  have hq0 : q ≠ 0 := hq₀.ne'
  generalize hDB : (1 - q ^ m * q ^ 2) + q * (1 - q ^ δ * (q ^ m * q ^ 2) * q) = DB at hdenB ⊢
  generalize hDn1 : 1 - q ^ δ * (q ^ m * q ^ 2) * q = Dn1 at hdn1 hs4e1 ⊢
  generalize hDn : 1 - q ^ δ * (q ^ m * q ^ 2) = Dn at hdn hs4e1 hs3t4 ⊢
  generalize hQd1 : 1 - q ^ δ * q = Qd1 at hqd1 hs4e1 hs3t4 ⊢
  generalize hDm1 : 1 - q ^ m * q = Dm1 at hqm1 hs4e1 hs3t4 ⊢
  linear_combination (norm := (field_simp; subst_vars; ring))
    z ^ 3 * hs3t1 +
      (z - -(1 - q ^ δ * q ^ 2 * q) / (q ^ δ * q ^ 2 * q ^ m * q)) * hs4e1 -
      ((1 - q ^ δ * q ^ 2 * q ^ m * q) / (q ^ δ * q ^ 2 * (q ^ m) ^ 2 * q)) *
        (Dn / Dm1) * z * hs3t4

end Papers.arxiv_2108_07517
