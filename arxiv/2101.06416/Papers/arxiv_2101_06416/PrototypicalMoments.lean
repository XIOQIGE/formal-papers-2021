module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Aharonov, F. Colombo, I. Sabadini, T.
   Shushi, D. C. Struppa, J. Tollaksen, "A new method to generate superoscillating functions and
   supershifts", arXiv:2101.06416 (v1), https://arxiv.org/abs/2101.06416, DOI:
   https://doi.org/10.1098/rspa.2021.0020. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06416.Defs

/-!
# Prototypical Superoscillation Frequencies, Fourier Calculus, and Moment Limits

Formalization of the frequency properties, Aharonov–Berry coefficient and trigonometric
identities, generalized Fourier sum calculus, superoscillation predicate lemmas, and
combinatorial hypercube moment bounds and limits from Section 1 and Sections 3(I)–3(II) of
Y. Aharonov, F. Colombo, I. Sabadini, T. Shushi, D. C. Struppa, and J. Tollaksen,
*A new method to generate superoscillating functions and supershifts*
(`main.tex`), proved under standard Lean axioms.

## Main declarations

- Frequencies and Aharonov–Berry identities: `abs_equidistantBandFreq_le_one`,
  `equidistantBandFreq_mem_Icc`, `strictAnti_equidistantBandFreq`,
  `injective_equidistantBandFreq`, `sum_aharonovBerryCoeff`,
  `aharonovBerryTrig_eq_aharonovBerrySeq`.
- Generalized Fourier sum calculus and superoscillation predicates: `contDiff_fourierSum`,
  `iteratedDeriv_fourierSum`, `iteratedDeriv_fourierSum_zero`, `iteratedDeriv_aharonovBerrySeq`,
  `iteratedDeriv_aharonovBerrySeq_zero`,
  `IsSuperoscillatingOn.isSuperoscillatingSeq_of_interior_nonempty`,
  `IsSuperoscillatingSeq.exists_isSuperoscillatingOn`, `isSuperoscillatingSeq_of_forall_compact`.
- Combinatorial hypercube moment bounds and asymptotic limits:
  `abs_sum_aharonovBerryCoeff_mul_pow_le`, `sum_aharonovBerryCoeff_mul_equidistantBandFreq`,
  `sum_aharonovBerryCoeff_mul_equidistantBandFreq_sq`, `iteratedDeriv_two_aharonovBerrySeq_zero`,
  `iteratedDeriv_two_aharonovBerrySeq_zero_ne`, `tendsto_sum_aharonovBerryCoeff_mul_pow`,
  `tendsto_sum_aharonovBerryCoeff_mul_I_pow`, `tendsto_iteratedDeriv_aharonovBerrySeq_zero`.
-/

public section

namespace Papers.arxiv_2101_06416

/-! ### 1. Equidistant Band-Limited Frequencies and Aharonov–Berry Identities -/

/-- Every equidistant frequency $1 - 2j/n$ lies in $[-1, 1]$ in absolute value for all
$n \in \mathbb{N}$ and $j \in \{0, \dots, n\}$. -/
theorem abs_equidistantBandFreq_le_one (n : ℕ) (j : Fin (n + 1)) :
    |equidistantBandFreq n j| ≤ 1 := by
  rw [equidistantBandFreq_apply]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hj_nonneg : (0 : ℝ) ≤ 2 * (j : ℝ) / (n : ℝ) := by positivity
    have hj_two : 2 * (j : ℝ) / (n : ℝ) ≤ 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Every equidistant frequency $1 - 2j/n$ belongs to the unit band $[-1, 1]$. -/
theorem equidistantBandFreq_mem_Icc (n : ℕ) (j : Fin (n + 1)) :
    equidistantBandFreq n j ∈ Set.Icc (-1) 1 :=
  abs_le.mp (abs_equidistantBandFreq_le_one n j)

/-- For $n \ge 1$, the equidistant frequencies $j \mapsto 1 - 2j/n$ are strictly decreasing. -/
theorem strictAnti_equidistantBandFreq {n : ℕ} (hn : 1 ≤ n) :
    StrictAnti (equidistantBandFreq n) := by
  intro i j hij
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [equidistantBandFreq_apply, equidistantBandFreq_apply]
  exact sub_lt_sub_left
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) two_pos) hn_pos) 1

/-- For $n \ge 1$, the equidistant frequencies $j \mapsto 1 - 2j/n$ are pairwise distinct. -/
theorem injective_equidistantBandFreq {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (equidistantBandFreq n) :=
  (strictAnti_equidistantBandFreq hn).injective

/-- For every $n \in \mathbb{N}$ and $a \in \mathbb{R}$, the Aharonov–Berry coefficients sum
to $1$. -/
theorem sum_aharonovBerryCoeff (n : ℕ) (a : ℝ) :
    ∑ j : Fin (n + 1), aharonovBerryCoeff n a j = 1 := by
  have hbin := add_pow ((1 - a) / 2) ((1 + a) / 2) n
  rw [show (1 - a) / 2 + (1 + a) / 2 = 1 by ring, one_pow] at hbin
  simp_rw [aharonovBerryCoeff_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun j : ℕ ↦ (n.choose j : ℝ) * ((1 + a) / 2) ^ (n - j) * ((1 - a) / 2) ^ j)]
  conv_rhs => rw [hbin]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- For every $n \ge 1$ and $a, x \in \mathbb{R}$, the trigonometric expression
$(\cos(x/n) + i a \sin(x/n))^n$ equals the band-limited Fourier sum
$\sum_{j=0}^n C_j(n, a) e^{i(1 - 2j/n)x}$. -/
theorem aharonovBerryTrig_eq_aharonovBerrySeq {n : ℕ} (hn : 1 ≤ n) (a x : ℝ) :
    aharonovBerryTrig n a x = aharonovBerrySeq n a x := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  set θ : ℂ := (x : ℂ) / (n : ℂ)
  have hlin : Complex.cos θ + Complex.I * (a : ℂ) * Complex.sin θ =
      ((1 - (a : ℂ)) / 2) * Complex.exp (-θ * Complex.I) +
        ((1 + (a : ℂ)) / 2) * Complex.exp (θ * Complex.I) := by
    rw [Complex.cos, Complex.sin]; ring_nf; simp only [Complex.I_sq]; ring
  rw [aharonovBerryTrig_apply, aharonovBerrySeq_apply, hlin, add_pow]
  simp_rw [aharonovBerryCoeff_apply, equidistantBandFreq_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
    Complex.ofReal ((n.choose j : ℝ) * ((1 + a) / 2) ^ (n - j) * ((1 - a) / 2) ^ j) *
      Complex.exp (Complex.I * Complex.ofReal (1 - 2 * (j : ℝ) / (n : ℝ)) * (x : ℂ)))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hexp : Complex.exp ((j : ℂ) * (-θ * Complex.I)) *
      Complex.exp (((n - j : ℕ) : ℂ) * (θ * Complex.I)) =
      Complex.exp (Complex.I * Complex.ofReal (1 - 2 * (j : ℝ) / (n : ℝ)) * (x : ℂ)) := by
    rw [← Complex.exp_add, Nat.cast_sub hj_le]; congr 1; push_cast; dsimp [θ]
    field_simp [hn0]; ring
  calc (((1 - (a : ℂ)) / 2) ^ j * Complex.exp ((j : ℂ) * (-θ * Complex.I))) *
        (((1 + (a : ℂ)) / 2) ^ (n - j) * Complex.exp (((n - j : ℕ) : ℂ) * (θ * Complex.I))) *
        (n.choose j : ℂ)
      = ((n.choose j : ℂ) * ((1 + (a : ℂ)) / 2) ^ (n - j) * ((1 - (a : ℂ)) / 2) ^ j) *
          (Complex.exp ((j : ℂ) * (-θ * Complex.I)) *
            Complex.exp (((n - j : ℕ) : ℂ) * (θ * Complex.I))) := by ring
    _ = _ := by rw [hexp]; push_cast; ring

/-! ### 2. Generalized Fourier Sums, Iterated Derivatives, and Superoscillation Predicates -/

/-- Every finite generalized Fourier sum is $C^m$ smooth on $\mathbb{R}$ for every smoothness
order $m$. -/
theorem contDiff_fourierSum {n : ℕ} {m : WithTop ℕ∞} (X : Fin (n + 1) → ℂ)
    (h : Fin (n + 1) → ℝ) :
    ContDiff ℝ m (fourierSum X h) := by
  have hfun : fourierSum X h = fun x : ℝ ↦
      ∑ j : Fin (n + 1), X j * Complex.exp ((Complex.I * (h j : ℂ)) * Complex.ofRealCLM x) := by
    ext x; rw [fourierSum_apply]; rfl
  rw [hfun]
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul
    (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))

private lemma hasDerivAt_const_mul_cexp_real (c w : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * Complex.exp (w * (t : ℂ)))
      ((c * w) * Complex.exp (w * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ w * (t : ℂ)) w x := by
    simpa [mul_one] using Complex.ofRealCLM.hasDerivAt.const_mul w
  simpa [mul_assoc, mul_comm w] using
    ((Complex.hasDerivAt_exp (w * (x : ℂ))).comp x hlin).const_mul c

/-- For every order $p \in \mathbb{N}$, the $p$-th derivative of a finite generalized Fourier sum
is $\sum_{j=0}^n X_j (i h_j)^p e^{i h_j x}$. -/
theorem iteratedDeriv_fourierSum {n : ℕ} (p : ℕ) (X : Fin (n + 1) → ℂ) (h : Fin (n + 1) → ℝ)
    (x : ℝ) :
    iteratedDeriv p (fourierSum X h) x =
      ∑ j : Fin (n + 1),
        X j * (Complex.I * (h j : ℂ)) ^ p * Complex.exp (Complex.I * (h j : ℂ) * (x : ℂ)) := by
  induction p generalizing x with
  | zero => simp
  | succ p ih =>
    rw [iteratedDeriv_succ, funext ih]
    have hderiv : HasDerivAt
        (fun t : ℝ ↦ ∑ j : Fin (n + 1),
          X j * (Complex.I * (h j : ℂ)) ^ p * Complex.exp (Complex.I * (h j : ℂ) * (t : ℂ)))
        (∑ j : Fin (n + 1),
          (X j * (Complex.I * (h j : ℂ)) ^ p * (Complex.I * (h j : ℂ))) *
            Complex.exp (Complex.I * (h j : ℂ) * (x : ℂ))) x :=
      HasDerivAt.fun_sum fun j _ ↦
        hasDerivAt_const_mul_cexp_real (X j * (Complex.I * (h j : ℂ)) ^ p)
          (Complex.I * (h j : ℂ)) x
    rw [hderiv.deriv]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring

/-- At the origin $x = 0$, the $p$-th derivative of `fourierSum X h` equals
$\sum_{j=0}^n X_j (i h_j)^p$. -/
theorem iteratedDeriv_fourierSum_zero {n : ℕ} (p : ℕ) (X : Fin (n + 1) → ℂ)
    (h : Fin (n + 1) → ℝ) :
    iteratedDeriv p (fourierSum X h) 0 =
      ∑ j : Fin (n + 1), X j * (Complex.I * (h j : ℂ)) ^ p := by
  simp [iteratedDeriv_fourierSum]

/-- Explicit $p$-th derivative formula
$F_n^{(p)}(x, a) = \sum_{j=0}^n C_j(n, a) (i(1 - 2j/n))^p e^{i(1 - 2j/n)x}$ for the prototypical
superoscillating sequence. -/
theorem iteratedDeriv_aharonovBerrySeq (p n : ℕ) (a x : ℝ) :
    iteratedDeriv p (aharonovBerrySeq n a) x =
      ∑ j : Fin (n + 1),
        (aharonovBerryCoeff n a j : ℂ) * (Complex.I * (equidistantBandFreq n j : ℂ)) ^ p *
          Complex.exp (Complex.I * (equidistantBandFreq n j : ℂ) * (x : ℂ)) := by
  rw [aharonovBerrySeq_eq_fourierSum, iteratedDeriv_fourierSum]

/-- At the origin $x = 0$, the $p$-th derivative of `aharonovBerrySeq n a` equals
$\sum_{j=0}^n C_j(n, a) (i(1 - 2j/n))^p$. -/
theorem iteratedDeriv_aharonovBerrySeq_zero (p n : ℕ) (a : ℝ) :
    iteratedDeriv p (aharonovBerrySeq n a) 0 =
      ∑ j : Fin (n + 1),
        (aharonovBerryCoeff n a j : ℂ) * (Complex.I * (equidistantBandFreq n j : ℂ)) ^ p := by
  rw [aharonovBerrySeq_eq_fourierSum, iteratedDeriv_fourierSum_zero]

/-- Superoscillation on a compact set with nonempty interior yields `IsSuperoscillatingSeq`. -/
theorem IsSuperoscillatingOn.isSuperoscillatingSeq_of_interior_nonempty
    {X : ∀ n : ℕ, Fin (n + 1) → ℂ} {h : ∀ n : ℕ, Fin (n + 1) → ℝ} {g : ℝ → ℝ} {a : ℝ}
    {K : Set ℝ} (hSO : IsSuperoscillatingOn X h g a K) (hK : Set.Nonempty (interior K)) :
    IsSuperoscillatingSeq X h g a := by
  rw [isSuperoscillatingSeq_iff]; exact ⟨K, hK, hSO⟩

/-- Every superoscillating sequence admits a compact superoscillation set. -/
theorem IsSuperoscillatingSeq.exists_isSuperoscillatingOn
    {X : ∀ n : ℕ, Fin (n + 1) → ℂ} {h : ∀ n : ℕ, Fin (n + 1) → ℝ} {g : ℝ → ℝ} {a : ℝ}
    (hSO : IsSuperoscillatingSeq X h g a) :
    ∃ K : Set ℝ, IsSuperoscillatingOn X h g a K := by
  rw [isSuperoscillatingSeq_iff] at hSO; rcases hSO with ⟨K, _, hK⟩; exact ⟨K, hK⟩

/-- Uniform convergence on every compact subset of $\mathbb{R}$ implies `IsSuperoscillatingSeq`
(witnessed on the compact interval $[-1, 1]$). -/
theorem isSuperoscillatingSeq_of_forall_compact
    {X : ∀ n : ℕ, Fin (n + 1) → ℂ} {h : ∀ n : ℕ, Fin (n + 1) → ℝ} {g : ℝ → ℝ} {a : ℝ}
    (hh : ∀ n : ℕ, ∀ j : Fin (n + 1), |h n j| ≤ 1) (hg : Continuous g) (ha : 1 < |g a|)
    (hconv : ∀ K : Set ℝ, IsCompact K →
      TendstoUniformlyOn (genFourierSeq X h)
        (fun x : ℝ ↦ Complex.exp (Complex.I * (g a : ℂ) * (x : ℂ))) Filter.atTop K) :
    IsSuperoscillatingSeq X h g a := by
  rw [isSuperoscillatingSeq_iff]
  refine ⟨Set.Icc (-1) 1, ?_, ?_⟩
  · rw [interior_Icc]; exact ⟨0, by norm_num, by norm_num⟩
  · rw [isSuperoscillatingOn_iff]
    exact ⟨hh, isCompact_Icc, hg, ha, hconv (Set.Icc (-1) 1) isCompact_Icc⟩

/-! ### 3. Combinatorial Hypercube Moment Identity, Bounds, and Asymptotics -/

private noncomputable def bernoulliWeight (a : ℝ) (b : Bool) : ℝ :=
  if b then (1 + a) / 2 else (1 - a) / 2

private def spinSign (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma sum_choose_bernoulli_eq_hypercube (n : ℕ) (a : ℝ) (Ψ : ℝ → ℝ) :
    ∑ j : Fin (n + 1), aharonovBerryCoeff n a j * Ψ ((n : ℝ) - 2 * (j : ℝ)) =
      ∑ s : Fin n → Bool,
        (∏ r : Fin n, bernoulliWeight a (s r)) * Ψ (∑ r : Fin n, spinSign (s r)) := by
  induction n generalizing Ψ with
  | zero => simp [aharonovBerryCoeff_apply]
  | succ n ih =>
    set p : ℝ := (1 + a) / 2
    set q : ℝ := (1 - a) / 2
    let c (m : ℕ) (j : Fin (m + 1)) := aharonovBerryCoeff m a j
    have hrhs : ∑ s : Fin (n + 1) → Bool,
        (∏ r : Fin (n + 1), bernoulliWeight a (s r)) * Ψ (∑ r : Fin (n + 1), spinSign (s r)) =
        p * (∑ j : Fin (n + 1), c n j * Ψ (1 + ((n : ℝ) - 2 * (j : ℝ)))) +
          q * (∑ j : Fin (n + 1), c n j * Ψ (-1 + ((n : ℝ) - 2 * (j : ℝ)))) := by
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).sum_comp,
        Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.cons_succ]
      change (∑ s : Fin n → Bool,
            (p * ∏ r : Fin n, bernoulliWeight a (s r)) * Ψ (1 + ∑ r : Fin n, spinSign (s r))) +
          ∑ s : Fin n → Bool,
            (q * ∏ r : Fin n, bernoulliWeight a (s r)) * Ψ (-1 + ∑ r : Fin n, spinSign (s r)) = _
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [← ih (fun t ↦ Ψ (1 + t)), ← ih (fun t ↦ Ψ (-1 + t)),
        Fin.sum_univ_succ, Fin.sum_univ_succ]
    change ∑ j : Fin (n + 2), c (n + 1) j * Ψ (((n + 1 : ℕ) : ℝ) - 2 * (j : ℝ)) = _
    rw [hrhs, Fin.sum_univ_succ (f :=
      fun j : Fin (n + 1) ↦ c n j * Ψ (1 + ((n : ℝ) - 2 * (j : ℝ)))),
      Fin.sum_univ_castSucc (f := fun j : Fin (n + 1) ↦ c n j * Ψ (-1 + ((n : ℝ) - 2 * (j : ℝ)))),
      Fin.sum_univ_succ (f := fun m : Fin (n + 2) ↦
        c (n + 1) m * Ψ (((n + 1 : ℕ) : ℝ) - 2 * (m : ℝ))),
      Fin.sum_univ_castSucc (f := fun m : Fin (n + 1) ↦
        c (n + 1) m.succ * Ψ (((n + 1 : ℕ) : ℝ) - 2 * (m.succ : ℝ))),
      mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    have h0 : c (n + 1) 0 * Ψ (((n + 1 : ℕ) : ℝ) - 2 * ((0 : Fin (n + 2)) : ℝ)) =
        p * (c n 0 * Ψ (1 + ((n : ℝ) - 2 * ((0 : Fin (n + 1)) : ℝ)))) := by
      simp only [c, aharonovBerryCoeff_apply, Fin.val_zero, Nat.choose_zero_right, Nat.cast_one,
        Nat.sub_zero, pow_zero, mul_one, one_mul, Nat.cast_zero, Nat.cast_add, pow_succ', p]
      ring_nf
    have hlast : c (n + 1) (Fin.last n).succ *
        Ψ (((n + 1 : ℕ) : ℝ) - 2 * ((Fin.last n).succ : ℝ)) =
        q * (c n (Fin.last n) * Ψ (-1 + ((n : ℝ) - 2 * (Fin.last n : ℝ)))) := by
      simp only [c, aharonovBerryCoeff_apply, Fin.val_succ, Fin.val_last, Nat.choose_self,
        Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul, Nat.cast_add, pow_succ', q]
      ring_nf
    have hmid : ∑ k : Fin n, c (n + 1) k.castSucc.succ *
        Ψ (((n + 1 : ℕ) : ℝ) - 2 * (k.castSucc.succ : ℝ)) =
        (∑ k : Fin n, p * (c n k.succ * Ψ (1 + ((n : ℝ) - 2 * (k.succ : ℝ))))) +
          ∑ k : Fin n, q * (c n k.castSucc * Ψ (-1 + ((n : ℝ) - 2 * (k.castSucc : ℝ)))) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 : (k : ℕ) + 1 ≤ n := k.isLt
      have hsub : n - (k : ℕ) = (n - ((k : ℕ) + 1)) + 1 := by omega
      have hsub' : n + 1 - ((k : ℕ) + 1) = n - (k : ℕ) := by omega
      have ha1 : 1 + ((n : ℝ) - 2 * (((k : ℕ) + 1 : ℕ) : ℝ)) =
          ((n + 1 : ℕ) : ℝ) - 2 * (((k : ℕ) + 1 : ℕ) : ℝ) := by push_cast; ring
      have ha2 : -1 + ((n : ℝ) - 2 * (k : ℝ)) =
          ((n + 1 : ℕ) : ℝ) - 2 * (((k : ℕ) + 1 : ℕ) : ℝ) := by push_cast; ring
      simp only [c, aharonovBerryCoeff_apply, Fin.val_succ, Fin.val_castSucc, p, q]
      rw [ha1, ha2, hsub', Nat.choose_succ_succ, Nat.cast_add, hsub, pow_succ', pow_succ']; ring
    rw [h0, hlast, hmid]; ring

private lemma sum_aharonovBerryCoeff_comp_eq_hypercube {n : ℕ} (hn : 1 ≤ n) (a : ℝ)
    (Φ : ℝ → ℝ) :
    ∑ j : Fin (n + 1), aharonovBerryCoeff n a j * Φ (equidistantBandFreq n j) =
      ∑ s : Fin n → Bool,
        (∏ r : Fin n, bernoulliWeight a (s r)) * Φ ((∑ r : Fin n, spinSign (s r)) / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  simpa [equidistantBandFreq_apply, sub_div, div_self hn0] using
    sum_choose_bernoulli_eq_hypercube n a (fun t ↦ Φ (t / (n : ℝ)))

private def tupleMult {p n : ℕ} (u : Fin p → Fin n) (r : Fin n) : ℕ :=
  (Finset.univ.filter (fun q : Fin p ↦ u q = r)).card

private lemma sum_tupleMult {p n : ℕ} (u : Fin p → Fin n) :
    ∑ r : Fin n, tupleMult u r = p := by
  simpa [tupleMult] using
    (Finset.card_eq_sum_card_fiberwise
      (f := u) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm

private lemma prod_spinSign_comp {p n : ℕ} (s : Fin n → Bool) (u : Fin p → Fin n) :
    ∏ q : Fin p, spinSign (s (u q)) = ∏ r : Fin n, spinSign (s r) ^ tupleMult u r := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := u) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hcongr : ∏ q ∈ Finset.univ.filter (fun q : Fin p ↦ u q = r), spinSign (s (u q)) =
      ∏ _q ∈ Finset.univ.filter (fun q : Fin p ↦ u q = r), spinSign (s r) :=
    Finset.prod_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2]
  rw [hcongr, Finset.prod_const, tupleMult]

private lemma sum_bernoulliWeight_mul_spinSign_pow (a : ℝ) (m : ℕ) :
    ∑ b : Bool, bernoulliWeight a b * spinSign b ^ m = if Odd m then a else 1 := by
  rw [Fintype.sum_bool]
  simp only [bernoulliWeight, spinSign, ↓reduceIte, Bool.false_eq_true, one_pow, mul_one]
  by_cases hm : Odd m
  · simp only [hm, ↓reduceIte, hm.neg_one_pow]; ring
  · simp only [hm, ↓reduceIte, (Nat.not_odd_iff_even.mp hm).neg_one_pow]; ring

private lemma sum_aharonovBerryCoeff_mul_pow_eq_tupleSum {n : ℕ} (hn : 1 ≤ n) (a : ℝ) (p : ℕ) :
    ∑ j : Fin (n + 1), aharonovBerryCoeff n a j * equidistantBandFreq n j ^ p =
      (1 / (n : ℝ) ^ p) *
        ∑ u : Fin p → Fin n, ∏ r : Fin n, (if Odd (tupleMult u r) then a else 1) := by
  rw [sum_aharonovBerryCoeff_comp_eq_hypercube hn a (fun t ↦ t ^ p)]
  simp_rw [div_pow, ← mul_div_assoc]
  rw [← Finset.sum_div, one_div_mul_eq_div]; congr 1
  simp_rw [Fintype.sum_pow, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp_rw [prod_spinSign_comp, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum
    (fun (r : Fin n) (b : Bool) ↦ bernoulliWeight a b * spinSign b ^ tupleMult u r)]
  exact Finset.prod_congr rfl fun r _ ↦ sum_bernoulliWeight_mul_spinSign_pow a (tupleMult u r)

private lemma abs_prod_odd_tupleMult_le {p n : ℕ} (a : ℝ) (u : Fin p → Fin n) :
    |∏ r : Fin n, (if Odd (tupleMult u r) then a else 1)| ≤ (max 1 |a|) ^ p := by
  rw [Finset.abs_prod]
  have hM : (1 : ℝ) ≤ max 1 |a| := le_max_left 1 |a|
  have hterm : ∀ r : Fin n,
      |if Odd (tupleMult u r) then a else 1| ≤ (max 1 |a|) ^ tupleMult u r := by
    intro r
    by_cases hodd : Odd (tupleMult u r)
    · simp only [hodd, ↓reduceIte]
      have hpos : 1 ≤ tupleMult u r := by rcases hodd with ⟨k, hk⟩; omega
      exact (le_max_right 1 |a|).trans ((pow_one (max 1 |a|)).symm.le.trans
        (pow_le_pow_right₀ hM hpos))
    · simp only [hodd, ↓reduceIte, abs_one]; exact one_le_pow₀ hM
  calc ∏ r : Fin n, |if Odd (tupleMult u r) then a else 1|
      ≤ ∏ r : Fin n, (max 1 |a|) ^ tupleMult u r := by gcongr with r; exact hterm r
    _ = (max 1 |a|) ^ (∑ r : Fin n, tupleMult u r) := Finset.prod_pow_eq_pow_sum _ _ _
    _ = (max 1 |a|) ^ p := by rw [sum_tupleMult]

/-- For every $n \ge 1$, $a \in \mathbb{R}$, and $p \in \mathbb{N}$, the $p$-th discrete frequency
moment $\sum_{j=0}^n C_j(n, a) (1 - 2j/n)^p$ is bounded in absolute value by $(\max(1, |a|))^p$
uniformly in $n$. -/
theorem abs_sum_aharonovBerryCoeff_mul_pow_le {n : ℕ} (hn : 1 ≤ n) (a : ℝ) (p : ℕ) :
    |∑ j : Fin (n + 1), aharonovBerryCoeff n a j * equidistantBandFreq n j ^ p| ≤
      (max 1 |a|) ^ p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ p :=
    pow_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)) p
  rw [sum_aharonovBerryCoeff_mul_pow_eq_tupleSum hn a p, abs_mul,
    abs_of_pos (one_div_pos.mpr hn_pos)]
  calc 1 / (n : ℝ) ^ p * |∑ u : Fin p → Fin n, ∏ r : Fin n, (if Odd (tupleMult u r) then a else 1)|
      ≤ 1 / (n : ℝ) ^ p *
          ∑ u : Fin p → Fin n, |∏ r : Fin n, (if Odd (tupleMult u r) then a else 1)| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ 1 / (n : ℝ) ^ p * ∑ _u : Fin p → Fin n, (max 1 |a|) ^ p := by
        gcongr with u; exact abs_prod_odd_tupleMult_le a u
    _ = (max 1 |a|) ^ p := by simp [Fintype.card_pi, Fintype.card_fin]; field_simp [hn_pos.ne']

private lemma prod_odd_tupleMult_of_injective {p n : ℕ} (a : ℝ) {u : Fin p → Fin n}
    (hu : Function.Injective u) :
    ∏ r : Fin n, (if Odd (tupleMult u r) then a else 1) = a ^ p := by
  have hterm : ∀ r : Fin n,
      (if Odd (tupleMult u r) then a else 1) = if r ∈ Finset.univ.image u then a else 1 := by
    intro r
    by_cases hr : r ∈ Finset.univ.image u
    · rcases Finset.mem_image.mp hr with ⟨q, _, rfl⟩
      have hflt : Finset.univ.filter (fun q' : Fin p ↦ u q' = u q) = {q} := by
        ext q'; simp [hu.eq_iff]
      simp [hr, tupleMult, hflt]
    · have hflt : Finset.univ.filter (fun q' : Fin p ↦ u q' = r) = ∅ := by
        ext q'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        exact fun hq' ↦ hr (Finset.mem_image.mpr ⟨q', Finset.mem_univ q', hq'⟩)
      simp [hr, tupleMult, hflt]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.prod_const, Finset.card_image_of_injective _ hu, Finset.card_fin]

/-- For every $n \ge 1$ and $a \in \mathbb{R}$, the first discrete frequency moment satisfies
$\sum_{j=0}^n C_j(n, a) (1 - 2j/n) = a$. -/
theorem sum_aharonovBerryCoeff_mul_equidistantBandFreq {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    ∑ j : Fin (n + 1), aharonovBerryCoeff n a j * equidistantBandFreq n j = a := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have h1 := sum_aharonovBerryCoeff_mul_pow_eq_tupleSum hn a 1
  simp only [pow_one] at h1; rw [h1]
  have hinj : ∀ u : Fin 1 → Fin n,
      ∏ r : Fin n, (if Odd (tupleMult u r) then a else 1) = a := fun u ↦ by
    simpa using prod_odd_tupleMult_of_injective (u := u) a (fun x y _ ↦ Subsingleton.elim x y)
  simp_rw [hinj]; simp [Finset.sum_const, Fintype.card_pi, Fintype.card_fin]; field_simp [hn0]

/-- For every $n \ge 1$ and $a \in \mathbb{R}$, the second discrete frequency moment satisfies
$\sum_{j=0}^n C_j(n, a) (1 - 2j/n)^2 = a^2 + (1 - a^2) / n$. -/
theorem sum_aharonovBerryCoeff_mul_equidistantBandFreq_sq {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    ∑ j : Fin (n + 1), aharonovBerryCoeff n a j * equidistantBandFreq n j ^ 2 =
      a ^ 2 + (1 - a ^ 2) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  rw [sum_aharonovBerryCoeff_mul_pow_eq_tupleSum hn a 2]
  have hcase : ∀ u : Fin 2 → Fin n,
      (∏ r : Fin n, (if Odd (tupleMult u r) then a else 1)) =
        if u 0 = u 1 then 1 else a ^ 2 := by
    intro u; by_cases h01 : u 0 = u 1
    · simp only [h01, ↓reduceIte]; refine Finset.prod_eq_one fun r _ ↦ ?_
      by_cases hr : r = u 1
      · subst hr; have hflt : Finset.univ.filter (fun q : Fin 2 ↦ u q = u 1) = Finset.univ := by
          ext q; fin_cases q <;> simp [h01]
        simp [tupleMult, hflt]
      · have hflt : Finset.univ.filter (fun q : Fin 2 ↦ u q = r) = ∅ := by
          ext q; fin_cases q <;> simp [h01, Ne.symm hr]
        simp [tupleMult, hflt]
    · simp only [h01, ↓reduceIte]
      refine prod_odd_tupleMult_of_injective a fun q₁ q₂ hq ↦ ?_
      fin_cases q₁ <;> fin_cases q₂ <;> first | rfl | exact (h01 hq).elim | exact (h01 hq.symm).elim
  simp_rw [hcase]
  let e : (Fin 2 → Fin n) ≃ Fin n × Fin n :=
    { toFun := fun u ↦ (u 0, u 1), invFun := fun p i ↦ if i = 0 then p.1 else p.2,
      left_inv := fun u ↦ by ext i; fin_cases i <;> rfl,
      right_inv := fun p ↦ by ext <;> rfl }
  rw [show (∑ u : Fin 2 → Fin n, if u 0 = u 1 then (1 : ℝ) else a ^ 2) =
      ∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₁ = r₂ then (1 : ℝ) else a ^ 2 by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]; rfl]
  have hinner : ∀ r₁ : Fin n,
      (∑ r₂ : Fin n, if r₁ = r₂ then (1 : ℝ) else a ^ 2) = 1 + ((n : ℝ) - 1) * a ^ 2 := by
    intro r₁; rw [Finset.sum_ite,
      show Finset.univ.filter (fun r₂ : Fin n ↦ r₁ = r₂) = {r₁} by ext r₂; simp [eq_comm],
      show Finset.univ.filter (fun r₂ : Fin n ↦ ¬ r₁ = r₂) = Finset.univ.erase r₁ by
        ext r₂; simp [eq_comm]]
    simp [Nat.cast_sub hn]
  simp_rw [hinner]; simp [Finset.sum_const, Fintype.card_fin]; field_simp [hn0]; ring

/-- For every $n \ge 1$ and $a \in \mathbb{R}$, the second derivative of the prototypical
superoscillating sequence at $x = 0$ is $-a^2 + (a^2 - 1)/n$. -/
theorem iteratedDeriv_two_aharonovBerrySeq_zero {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    iteratedDeriv 2 (aharonovBerrySeq n a) 0 =
      -(a : ℂ) ^ 2 + ((a : ℂ) ^ 2 - 1) / (n : ℂ) := by
  rw [iteratedDeriv_aharonovBerrySeq_zero]
  have hsq : ∀ j : Fin (n + 1),
      (aharonovBerryCoeff n a j : ℂ) * (Complex.I * (equidistantBandFreq n j : ℂ)) ^ 2 =
        -((aharonovBerryCoeff n a j * equidistantBandFreq n j ^ 2 : ℝ) : ℂ) := fun j ↦ by
    rw [mul_pow, Complex.I_sq]; push_cast; ring
  simp_rw [hsq, Finset.sum_neg_distrib, ← Complex.ofReal_sum,
    sum_aharonovBerryCoeff_mul_equidistantBandFreq_sq hn a]
  push_cast; ring

/-- For every finite $n \ge 1$ and $|a| > 1$, the second derivative $F_n''(0, a)$ strictly differs
from the target exponential derivative $(ia)^2 = -a^2$ at the origin. -/
theorem iteratedDeriv_two_aharonovBerrySeq_zero_ne {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 1 < |a|) :
    iteratedDeriv 2 (aharonovBerrySeq n a) 0 ≠ (Complex.I * (a : ℂ)) ^ 2 := by
  rw [iteratedDeriv_two_aharonovBerrySeq_zero hn a, mul_pow, Complex.I_sq, neg_one_mul]
  intro heq
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have hdiv : ((a : ℂ) ^ 2 - 1) / (n : ℂ) = 0 := by linear_combination heq
  have hreal : a ^ 2 - 1 = 0 := by exact_mod_cast (div_eq_zero_iff.mp hdiv).resolve_right hn0
  have ha_sq : 1 < a ^ 2 := by
    simpa [sq_abs] using sq_lt_sq.mpr (by simpa using ha : |1| < |a|)
  linarith

private lemma card_nonInjective_le (p n : ℕ) :
    (Finset.univ.filter (fun u : Fin p → Fin n ↦ ¬ Function.Injective u)).card ≤
      p ^ 2 * n ^ (p - 1) := by
  classical
  let pairs : Finset (Fin p × Fin p) := Finset.univ.filter (fun q ↦ q.1 ≠ q.2)
  let diagSet (q : Fin p × Fin p) := Finset.univ.filter (fun u : Fin p → Fin n ↦ u q.1 = u q.2)
  have hsub : Finset.univ.filter (fun u : Fin p → Fin n ↦ ¬ Function.Injective u) ⊆
      pairs.biUnion diagSet := by
    intro u hu; have hnot : ¬ Function.Injective u := (Finset.mem_filter.mp hu).2
    simp only [Function.Injective, not_forall] at hnot
    rcases hnot with ⟨q₁, q₂, hqeq, hqne⟩
    exact Finset.mem_biUnion.mpr ⟨(q₁, q₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqeq⟩⟩
  have hcard_diag : ∀ q ∈ pairs, (diagSet q).card ≤ n ^ (p - 1) := by
    intro q hq; have hqne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
    let res : {u : Fin p → Fin n // u ∈ diagSet q} → ({i : Fin p // i ≠ q.2} → Fin n) :=
      fun u i ↦ u.1 i.1
    have hres : Function.Injective res := by
      intro u₁ u₂ h; apply Subtype.ext; funext i; by_cases hi : i = q.2
      · subst hi; exact (Finset.mem_filter.mp u₁.2).2.symm.trans
          ((congr_fun h ⟨q.1, hqne⟩).trans (Finset.mem_filter.mp u₂.2).2)
      · exact congr_fun h ⟨i, hi⟩
    have hle := Fintype.card_le_of_injective res hres
    rw [Fintype.card_coe, Fintype.card_pi, Finset.prod_const, Fintype.card_fin] at hle
    simpa using hle
  calc (Finset.univ.filter (fun u : Fin p → Fin n ↦ ¬ Function.Injective u)).card
      ≤ (pairs.biUnion diagSet).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ pairs, (diagSet q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ pairs, n ^ (p - 1) := Finset.sum_le_sum hcard_diag
    _ = pairs.card * n ^ (p - 1) := by simp
    _ ≤ p ^ 2 * n ^ (p - 1) := Nat.mul_le_mul_right _
        ((Finset.card_filter_le _ _).trans_eq (by simp [sq]))

/-- As $n \to \infty$, the $p$-th discrete frequency moment
$\sum_{j=0}^n C_j(n, a) (1 - 2j/n)^p$ converges to $a^p$ for every $a \in \mathbb{R}$ and
$p \in \mathbb{N}$. -/
theorem tendsto_sum_aharonovBerryCoeff_mul_pow (a : ℝ) (p : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ j : Fin (n + 1), aharonovBerryCoeff n a j * equidistantBandFreq n j ^ p)
      Filter.atTop (nhds (a ^ p)) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp only [pow_zero, mul_one, sum_aharonovBerryCoeff, tendsto_const_nhds]
  · have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp0
    set M : ℝ := max 1 |a|
    have hbound : ∀ n : ℕ, 1 ≤ n →
        |(∑ j : Fin (n + 1), aharonovBerryCoeff n a j * equidistantBandFreq n j ^ p) - a ^ p| ≤
          (2 * (p : ℝ) ^ 2 * M ^ p) / (n : ℝ) := by
      intro n hn; classical
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
      have hnp_pos : (0 : ℝ) < (n : ℝ) ^ p := pow_pos hn_pos p
      rw [sum_aharonovBerryCoeff_mul_pow_eq_tupleSum hn a p]
      have hap : a ^ p = (1 / (n : ℝ) ^ p) * ∑ _u : Fin p → Fin n, a ^ p := by
        simp [Fintype.card_pi, Fintype.card_fin]; field_simp [hnp_pos.ne']
      rw [hap, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (one_div_pos.mpr hnp_pos)]
      let term (u : Fin p → Fin n) := (∏ r : Fin n, (if Odd (tupleMult u r) then a else 1)) - a ^ p
      let nonInj := Finset.univ.filter (fun u : Fin p → Fin n ↦ ¬ Function.Injective u)
      have hsplit : ∑ u : Fin p → Fin n, term u = ∑ u ∈ nonInj, term u := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun u : Fin p → Fin n ↦ Function.Injective u) term]
        have hzero : ∑ u ∈ Finset.univ.filter (fun u : Fin p → Fin n ↦ Function.Injective u),
            term u = 0 := Finset.sum_eq_zero fun u hu ↦ by
          simp [term, prod_odd_tupleMult_of_injective a (Finset.mem_filter.mp hu).2]
        rw [hzero, zero_add]
      have hterm_le : ∀ u : Fin p → Fin n, |term u| ≤ 2 * M ^ p := fun u ↦ by
        have haM : |a ^ p| ≤ M ^ p :=
          (abs_pow a p).le.trans (pow_le_pow_left₀ (abs_nonneg a) (le_max_right 1 |a|) p)
        linarith [abs_sub (∏ r : Fin n, (if Odd (tupleMult u r) then a else 1)) (a ^ p),
          abs_prod_odd_tupleMult_le a u]
      have hcard_real : (nonInj.card : ℝ) ≤ (p : ℝ) ^ 2 * (n : ℝ) ^ (p - 1) := by
        exact_mod_cast card_nonInjective_le p n
      have hpow_split : (n : ℝ) ^ p = (n : ℝ) ^ (p - 1) * (n : ℝ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ]
      calc 1 / (n : ℝ) ^ p * |∑ u : Fin p → Fin n, term u|
          ≤ 1 / (n : ℝ) ^ p * ∑ u ∈ nonInj, |term u| := by
            rw [hsplit]; gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ 1 / (n : ℝ) ^ p * ∑ _u ∈ nonInj, (2 * M ^ p) := by gcongr with u; exact hterm_le u
        _ ≤ 1 / (n : ℝ) ^ p * (((p : ℝ) ^ 2 * (n : ℝ) ^ (p - 1)) * (2 * M ^ p)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            have : (0 : ℝ) ≤ M := zero_le_one.trans (le_max_left 1 |a|)
            gcongr
        _ = (2 * (p : ℝ) ^ 2 * M ^ p) / (n : ℝ) := by
            rw [hpow_split]; field_simp [hn_pos.ne', (pow_pos hn_pos (p - 1)).ne']
    rw [Metric.tendsto_nhds]
    have htend0 : Filter.Tendsto (fun n : ℕ ↦ (2 * (p : ℝ) ^ 2 * M ^ p) / (n : ℝ))
        Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    intro ε hε
    filter_upwards [Filter.eventually_ge_atTop 1,
      (Metric.tendsto_nhds.mp htend0) ε hε] with n hn hlt
    rw [Real.dist_eq] at hlt ⊢; rw [sub_zero] at hlt
    exact lt_of_le_of_lt (hbound n hn) (lt_of_le_of_lt (le_abs_self _) hlt)

/-- As $n \to \infty$, $\sum_{j=0}^n C_j(n, a) (i(1 - 2j/n))^p \to (ia)^p$ for every
$a \in \mathbb{R}$ and $p \in \mathbb{N}$. -/
theorem tendsto_sum_aharonovBerryCoeff_mul_I_pow (a : ℝ) (p : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ j : Fin (n + 1),
        (aharonovBerryCoeff n a j : ℂ) * (Complex.I * (equidistantBandFreq n j : ℂ)) ^ p)
      Filter.atTop (nhds ((Complex.I * (a : ℂ)) ^ p)) := by
  have hrew : (fun n : ℕ ↦ ∑ j : Fin (n + 1),
        (aharonovBerryCoeff n a j : ℂ) * (Complex.I * (equidistantBandFreq n j : ℂ)) ^ p) =
      fun n : ℕ ↦ Complex.I ^ p *
        ((∑ j : Fin (n + 1), aharonovBerryCoeff n a j * equidistantBandFreq n j ^ p : ℝ) : ℂ) := by
    ext n; rw [Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_pow, Complex.ofReal_mul, Complex.ofReal_pow]; ring
  rw [hrew, mul_pow]
  have ht := ((Complex.continuous_ofReal.tendsto (a ^ p)).comp
    (tendsto_sum_aharonovBerryCoeff_mul_pow a p)).const_mul (Complex.I ^ p)
  simpa [Complex.ofReal_pow] using ht

/-- As $n \to \infty$, the $p$-th derivative $F_n^{(p)}(0, a)$ of the prototypical
superoscillating sequence at the origin converges to $(ia)^p$. -/
theorem tendsto_iteratedDeriv_aharonovBerrySeq_zero (a : ℝ) (p : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ iteratedDeriv p (aharonovBerrySeq n a) 0)
      Filter.atTop (nhds ((Complex.I * (a : ℂ)) ^ p)) := by
  simp_rw [iteratedDeriv_aharonovBerrySeq_zero]
  exact tendsto_sum_aharonovBerryCoeff_mul_I_pow a p

end Papers.arxiv_2101_06416
end
