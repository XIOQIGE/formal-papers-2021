/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Farmer, "Strong multiplicity one
   for the Selberg class", arXiv:2101.02771, https://arxiv.org/abs/2101.02771, DOI:
   https://doi.org/10.1112/mtk.12093. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.SelbergClass.LogDerivative
public import Papers.arxiv_2101_02771.Kernel

/-!
# Euler-Product Coefficient and Prime-Square Mean Bounds

Prime-power Dirichlet coefficient identities and prime-square mean-value bounds for Selberg-class
$L$-functions in Michael Farmer, *"Strong multiplicity one for the Selberg class"*
(`arXiv:2101.02771`, Sections 2–3), proved under standard Lean axioms:

1. **Shared power and summability helpers** (`nat_rpow_eq_rpow_mul`, `norm_cpow_nat_eq_rpow`,
   `log_le_inv_mul_rpow`, `rpow_eighth_sq_eq`, `summable_extend_of_injective`): elementary
   real/complex power, logarithmic growth, and series summability estimates.
2. **Prime-square mean bounds** (`exists_primeSquareMeanSum_le_exp`,
   `exists_primeSquareMeanSum_le_auxGrowth`): unconditional bound
   $\sum_{p \le e^x} \|a_F(p^2) - a_G(p^2)\|^2 p^{-1} \log p \ll_\varepsilon e^{\varepsilon x}$
   (eq. (2)) and unified growth bound via `auxGrowth` (Section 2).
3. **Euler-product prime and prime-power relations** (`logDerivCoeff_prime_eq_coeff`,
   `logDerivCoeff_prime_sq_eq`, `exists_norm_logDerivCoeff_prime_pow_le`):
   $b_F(p) = a_F(p)$, $b_F(p^2) = a_F(p^2) - \frac{1}{2} a_F(p)^2$, and
   $b_F(p^k) \ll_{F,k,\varepsilon} p^\varepsilon$.

## Main declarations

- `Papers.«arxiv-2101.02771».exists_primeSquareMeanSum_le_exp`
- `Papers.«arxiv-2101.02771».exists_primeSquareMeanSum_le_auxGrowth`
- `Papers.«arxiv-2101.02771».logDerivCoeff_prime_eq_coeff`
- `Papers.«arxiv-2101.02771».logDerivCoeff_prime_sq_eq`
- `Papers.«arxiv-2101.02771».exists_norm_logDerivCoeff_prime_pow_le`

## Source correspondence

- `main.tex` (`arXiv:2101.02771`):
  - Section 2 (eq. (2)–(3)):
    `exists_primeSquareMeanSum_le_exp`, `exists_primeSquareMeanSum_le_auxGrowth`,
    `logDerivCoeff_prime_eq_coeff`, `exists_norm_logDerivCoeff_prime_pow_le`.
  - Section 3: `logDerivCoeff_prime_sq_eq`.
-/

public section

namespace Papers.arxiv_2101_02771

open Complex Filter MeasureTheory Set Topology SelbergClass
open scoped BigOperators

noncomputable section

/-! ### 0. Shared Power and Summability Helpers -/

/-- Real power of a natural-number power `((n ^ k : ℕ) : ℝ) ^ x = (n : ℝ) ^ (k * x)`. -/
theorem nat_rpow_eq_rpow_mul (n k : ℕ) (x : ℝ) :
    ((n ^ k : ℕ) : ℝ) ^ x = (n : ℝ) ^ ((k : ℝ) * x) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]

/-- Norm of a positive natural number raised to a complex power `z`. -/
theorem norm_cpow_nat_eq_rpow {n : ℕ} (hn : 0 < n) (z : ℂ) :
    ‖(n : ℂ) ^ z‖ = (n : ℝ) ^ z.re := by
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn)]

/-- Continuity of a finite sum of continuous complex-valued functions. -/
theorem continuous_finset_sum' {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : α ↦ (0 : ℂ))
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of a finite sum of continuous real-valued functions. -/
theorem continuous_finset_sum_real {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : α ↦ (0 : ℝ))
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Summability of a complex-valued family dominated in norm by a summable real family. -/
theorem summable_of_norm_le {α : Type*} {f : α → ℂ} {g : α → ℝ} (hg : Summable g)
    (h : ∀ a, ‖f a‖ ≤ g a) : Summable f :=
  (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h hg).of_norm

private lemma norm_tsum_le_of_norm_le {α : Type*} {f : α → ℂ} {g : α → ℝ} (hg : Summable g)
    (h : ∀ a, ‖f a‖ ≤ g a) : ‖∑' a, f a‖ ≤ ∑' a, g a :=
  (norm_tsum_le_tsum_norm (summable_of_norm_le hg h).norm).trans
    ((summable_of_norm_le hg h).norm.tsum_le_tsum h hg)

private lemma tendsto_base_div_add_one_rpow_sub (N : ℕ) (c : ℝ) :
    Tendsto (fun t : ℝ ↦ ((N : ℝ) / ((N : ℝ) + 1)) ^ (t - c)) atTop (𝓝 0) := by
  have hnn : 0 ≤ (N : ℝ) / ((N : ℝ) + 1) :=
    div_nonneg (Nat.cast_nonneg N) (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have h1 := tendsto_rpow_atTop_of_base_lt_one ((N : ℝ) / ((N : ℝ) + 1)) (by linarith)
    (by rw [div_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) N])]; linarith)
  simpa [Function.comp_def, sub_eq_add_neg] using
    h1.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -c)))

/-- Logarithmic power bound `Real.log x ≤ (1 / α) * x ^ α` for `0 < x` and `0 < α`. -/
theorem log_le_inv_mul_rpow {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ (1 / α) * x ^ α := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1; rw [one_div, inv_mul_eq_div, le_div_iff₀' hα]; linarith

/-- Squaring identity `(x ^ (1 / 8)) ^ 2 = x ^ (1 / 4)` for `0 ≤ x`. -/
theorem rpow_eighth_sq_eq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 8 : ℝ)) ^ 2 = x ^ (1 / 4 : ℝ) := by
  rw [← Real.rpow_natCast (x ^ (1 / 8 : ℝ)), ← Real.rpow_mul hx]; congr 1; push_cast; ring

/-- Eighth-root logarithmic bound `Real.log x ≤ 8 * x ^ (1 / 8)` for `0 < x`. -/
theorem log_le_eight_rpow_eighth {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by
  have h := log_le_inv_mul_rpow hx (by norm_num : (0 : ℝ) < 1 / 8)
  norm_num at h; exact h

/-- Zero-extension along an injective map into `ℕ` preserves summability. -/
theorem summable_extend_of_injective {α : Type*} {f : α → ℕ} (hf : Function.Injective f)
    {a : α → ℝ} (ha : Summable a) : Summable (Function.extend f a (fun _ ↦ 0)) := by
  classical
  have heq : (Set.range f).indicator (Function.extend f a (fun _ ↦ 0)) =
      Function.extend f a (fun _ ↦ 0) := by
    ext n; by_cases hn : n ∈ Set.range f
    · rw [Set.indicator_of_mem hn]
    · rw [Set.indicator_of_notMem hn, Function.extend_apply' _ _ _ hn]
  rw [← heq, ← summable_subtype_iff_indicator]
  exact (Equiv.ofInjective f hf).summable_iff.mp
    (ha.congr fun p ↦ (hf.extend_apply a (fun _ ↦ 0) p).symm)

/-! ### 1. Prime-Square Mean Bounds (Section 2, eq. (2)) -/

private lemma sum_Icc_rpow_sub_one_le {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (ε - 1) ≤ (1 + 1 / ε) * (N : ℝ) ^ ε := by
  rcases le_or_gt 1 ε with hε1 | hε1
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    calc ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (ε - 1)
        ≤ ∑ _ ∈ Finset.Icc 1 N, (N : ℝ) ^ (ε - 1) := Finset.sum_le_sum fun n hn ↦
          Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast (Finset.mem_Icc.mp hn).2)
            (by linarith)
      _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (ε - 1) := by simp [Finset.sum_const, Nat.card_Icc]
      _ = (N : ℝ) ^ ε := by rw [← Real.rpow_add hN_pos]; congr 1; ring
      _ ≤ (1 + 1 / ε) * (N : ℝ) ^ ε := by nlinarith [show 0 ≤ (1 / ε) * (N : ℝ) ^ ε by positivity]
  · induction N, hN using Nat.le_induction with
    | base => simp; linarith [show 0 ≤ 1 / ε by positivity]
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hk_lt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k < k + 1)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
        (f := fun x : ℝ ↦ x ^ ε) (f' := fun x : ℝ ↦ ε * x ^ (ε - 1)) hk_lt
        (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (by linarith [hx.1]))
        fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1]))
      have hden : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
      rw [hden, div_one] at hslope
      have hc_le : ((k + 1 : ℕ) : ℝ) ^ (ε - 1) ≤ c ^ (ε - 1) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [hc.1]) hc.2.le (by linarith : ε - 1 ≤ 0)
      have h1 : ((k + 1 : ℕ) : ℝ) ^ (ε - 1) ≤ (((k + 1 : ℕ) : ℝ) ^ ε - (k : ℝ) ^ ε) / ε := by
        rw [le_div_iff₀' hε, ← hslope]; exact mul_le_mul_of_nonneg_left hc_le hε.le
      have hdiff_nn := sub_nonneg.mpr (Real.rpow_le_rpow hk_pos.le hk_lt.le hε.le)
      have h2 : (((k + 1 : ℕ) : ℝ) ^ ε - (k : ℝ) ^ ε) / ε =
          (1 / ε) * (((k + 1 : ℕ) : ℝ) ^ ε - (k : ℝ) ^ ε) := by ring
      nlinarith

/-- Unconditional prime-square mean bound (eq. (2)): for $F, G \in \mathcal{S}$ and any
$\varepsilon > 0$, there exists $C_\varepsilon > 0$ such that
$\sum_{p \le e^x} \|a_F(p^2) - a_G(p^2)\|^2 p^{-1} \log p \le C_\varepsilon e^{\varepsilon x}$
for all $x \ge 0$. -/
theorem exists_primeSquareMeanSum_le_exp {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → primeSquareMeanSum F G x ≤ C * Real.exp (ε * x) := by
  obtain ⟨C_F, hCF⟩ := hF.ramanujan (ε / 8) (by linarith)
  obtain ⟨C_G, hCG⟩ := hG.ramanujan (ε / 8) (by linarith)
  let K : ℝ := max C_F 0 + max C_G 0 + 1
  let C : ℝ := K ^ 2 * (2 / ε) * (1 + 1 / ε)
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩; rw [primeSquareMeanSum_def]
  set N : ℕ := ⌊Real.exp x⌋₊
  have hN_ge1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast Real.one_le_exp hx)
  have hterm : ∀ p ∈ (Finset.Iic N).filter Nat.Prime,
      ‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ ^ 2 / (p : ℝ) * Real.log (p : ℝ) ≤
        K ^ 2 * (2 / ε) * (p : ℝ) ^ (ε - 1) := fun p hp ↦ by
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
    have hrpow2 : ((p ^ 2 : ℕ) : ℝ) ^ (ε / 8) = (p : ℝ) ^ (ε / 4) := by
      rw [nat_rpow_eq_rpow_mul]; congr 1; push_cast; ring
    have haF : ‖F.coeff (p ^ 2)‖ ≤ max C_F 0 * (p : ℝ) ^ (ε / 4) :=
      (hCF _ (Nat.one_le_pow 2 p hp_pr.pos)).trans
        ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans_eq (by rw [hrpow2]))
    have haG : ‖G.coeff (p ^ 2)‖ ≤ max C_G 0 * (p : ℝ) ^ (ε / 4) :=
      (hCG _ (Nat.one_le_pow 2 p hp_pr.pos)).trans
        ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans_eq (by rw [hrpow2]))
    have hdiff : ‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ ≤ K * (p : ℝ) ^ (ε / 4) := by
      have := (norm_sub_le _ _).trans (add_le_add haF haG)
      dsimp [K]; nlinarith [Real.rpow_nonneg hp_pos.le (ε / 4)]
    have hdiff_sq : ‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ ^ 2 ≤ K ^ 2 * (p : ℝ) ^ (ε / 2) := by
      calc ‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ ^ 2 ≤ (K * (p : ℝ) ^ (ε / 4)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hdiff 2
        _ = K ^ 2 * (p : ℝ) ^ (ε / 2) := by
            rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (ε / 4)), ← Real.rpow_mul hp_pos.le]
            congr 2; ring
    have hlog : Real.log (p : ℝ) ≤ (2 / ε) * (p : ℝ) ^ (ε / 2) := by
      simpa [one_div_div] using log_le_inv_mul_rpow hp_pos (by linarith : 0 < ε / 2)
    calc ‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ ^ 2 / (p : ℝ) * Real.log (p : ℝ)
        ≤ (K ^ 2 * (p : ℝ) ^ (ε / 2)) / (p : ℝ) * ((2 / ε) * (p : ℝ) ^ (ε / 2)) := by gcongr
      _ = K ^ 2 * (2 / ε) * ((p : ℝ) ^ (ε / 2) * (p : ℝ) ^ (ε / 2) * (p : ℝ) ^ (-1 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one (p : ℝ)]; ring
      _ = K ^ 2 * (2 / ε) * (p : ℝ) ^ (ε - 1) := by
          rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]; congr 2; ring
  have hsub : (Finset.Iic N).filter Nat.Prime ⊆ Finset.Icc 1 N := fun p hp ↦ by
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Icc] at hp ⊢; exact ⟨hp.2.pos, hp.1⟩
  have hN_rpow : (N : ℝ) ^ ε ≤ Real.exp (ε * x) :=
    (Real.rpow_le_rpow (Nat.cast_nonneg N) (Nat.floor_le (Real.exp_nonneg x)) hε.le).trans_eq
      (by rw [← Real.exp_mul, mul_comm])
  calc ∑ p ∈ (Finset.Iic N).filter Nat.Prime,
        ‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ ^ 2 / (p : ℝ) * Real.log (p : ℝ)
      ≤ K ^ 2 * (2 / ε) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (ε - 1) := by
        rw [Finset.mul_sum]; exact (Finset.sum_le_sum hterm).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
    _ ≤ C * Real.exp (ε * x) := by
        have h1 := sum_Icc_rpow_sub_one_le hN_ge1 hε
        dsimp [C]; nlinarith [show 0 ≤ K ^ 2 * (2 / ε) by positivity,
          show 0 ≤ K ^ 2 * (2 / ε) * (1 + 1 / ε) by positivity]

/-- Nonnegativity of `primeSquareMeanSum F G x`. -/
theorem primeSquareMeanSum_nonneg (F G : SelbergLFunction) (x : ℝ) :
    0 ≤ primeSquareMeanSum F G x := by
  rw [primeSquareMeanSum_def]; refine Finset.sum_nonneg fun p hp ↦ ?_
  have := Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le : (1 : ℝ) ≤ p)
  positivity

private lemma primeSquareMeanSum_mono {F G : SelbergLFunction} {x y : ℝ} (hxy : x ≤ y) :
    primeSquareMeanSum F G x ≤ primeSquareMeanSum F G y := by
  rw [primeSquareMeanSum_def, primeSquareMeanSum_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun p hp _ ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_Iic] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono (Real.exp_le_exp.mpr hxy)), hp.2⟩
  · have := Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le : (1 : ℝ) ≤ p)
    positivity

/-- Unified prime-square mean bound (Section 2) in terms of `auxGrowth isCase1 ε x` for
all $x \ge 2$. -/
theorem exists_primeSquareMeanSum_le_auxGrowth {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) (isCase1 : Bool)
    (hReg : isCase1 = false → HasPrimeSquareMeanBound F G) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → primeSquareMeanSum F G x ≤ C * auxGrowth isCase1 ε x := by
  cases isCase1
  · obtain ⟨C₀, x₀, hx₀, hbound⟩ := hReg rfl ε hε
    have hsm0 := primeSquareMeanSum_nonneg F G x₀
    let C : ℝ := max C₀ 0 + primeSquareMeanSum F G x₀ + 1
    have hC_pos : 0 < C := by dsimp [C]; linarith [le_max_right C₀ 0]
    refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
    rw [auxGrowth_def]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hexp_ge1 : 1 ≤ Real.exp (ε * x / Real.log x) := Real.one_le_exp (by positivity)
    by_cases hxx₀ : x₀ ≤ x
    · exact (hbound x hxx₀).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [le_max_left C₀ 0]) (by positivity))
    · push Not at hxx₀
      exact (primeSquareMeanSum_mono hxx₀.le).trans
        ((by dsimp [C]; linarith [le_max_right C₀ 0] : primeSquareMeanSum F G x₀ ≤ C * 1).trans
          (mul_le_mul_of_nonneg_left hexp_ge1 hC_pos.le))
  · obtain ⟨C, hC, hbound⟩ := exists_primeSquareMeanSum_le_exp hF hG hε
    refine ⟨C, hC, fun x hx ↦ ?_⟩
    rw [auxGrowth_def]; simp only [↓reduceIte]; exact hbound x (by linarith)

/-! ### 2. Euler-Product Prime and Prime-Power Relations (Sections 1.3 and 3) -/

private lemma nat_div_cpow_eq {a b : ℕ} (hb : 0 < b) (z : ℂ) :
    ((a : ℂ) / (b : ℂ)) ^ z = (a : ℂ) ^ z / (b : ℂ) ^ z := by
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hcp := congrArg (· ^ z) (show ((a : ℝ) : ℂ) = (((a : ℝ) / (b : ℝ) : ℝ) : ℂ) * ((b : ℝ) : ℂ)
      by rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hb0.ne'])
  rw [Complex.mul_cpow_ofReal_nonneg (div_nonneg (Nat.cast_nonneg a) hb0.le) hb0.le z] at hcp
  simp only [Complex.ofReal_natCast, Complex.ofReal_div] at hcp
  exact eq_div_of_mul_eq
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hb.ne'))) hcp.symm

private lemma tendsto_nat_div_cpow_zero {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun t : ℝ ↦ ((a : ℂ) / (b : ℂ)) ^ (t : ℂ)) atTop (𝓝 0) := by
  have hb_pos : 0 < b := by omega
  have hpos_div : (0 : ℝ) < (a : ℝ) / (b : ℝ) :=
    div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb_pos)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (tendsto_rpow_atTop_of_base_lt_one ((a : ℝ) / (b : ℝ)) (by linarith)
    ((div_lt_one (Nat.cast_pos.mpr hb_pos)).mpr (by exact_mod_cast hab))).congr fun t ↦ ?_
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    Complex.norm_cpow_eq_rpow_re_of_pos hpos_div, Complex.ofReal_re]

private lemma tendsto_finset_nat_div_cpow_zero {a : ℕ} (ha : 0 < a) (s : Finset ℕ)
    (hs : ∀ j ∈ s, a < j) (β : ℕ → ℂ) :
    Tendsto (fun t : ℝ ↦ ∑ j ∈ s, β j * ((a : ℂ) / (j : ℂ)) ^ (t : ℂ)) atTop (𝓝 0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hjs ih_s =>
    simp_rw [Finset.sum_insert hjs]
    simpa only [mul_zero, add_zero] using
      ((tendsto_nat_div_cpow_zero ha (hs j (Finset.mem_insert_self _ _))).const_mul (β j)).add
        (ih_s fun x hx ↦ hs x (Finset.mem_insert_of_mem hx))

private lemma fin_prod_nat_cpow {k : ℕ} (f : Fin k → ℕ) (z : ℂ) :
    (∏ i : Fin k, (f i : ℂ) ^ z) = ((∏ i : Fin k, f i : ℕ) : ℂ) ^ z := by
  induction k with
  | zero => simp
  | succ k ih => rw [Fin.prod_univ_succ, ih (fun i ↦ f i.succ), Fin.prod_univ_succ, Nat.cast_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

private lemma sum_pow_eq_piFinset_prod {s : Finset ℕ} (g : ℕ → ℂ) (k : ℕ) :
    (∑ m ∈ s, g m) ^ k = ∑ f ∈ Fintype.piFinset (fun _ : Fin k ↦ s), ∏ i : Fin k, g (f i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun (p : Σ _ : ℕ, (Fin k → ℕ)) _ ↦
        (Fin.cons p.1 p.2 : Fin (k + 1) → ℕ))
      (fun p hp ↦ Fintype.mem_piFinset.mpr fun i ↦ Fin.cases (Finset.mem_sigma.mp hp).1
        (fun j ↦ Fintype.mem_piFinset.mp (Finset.mem_sigma.mp hp).2 j) i)
      (fun p₁ _ p₂ _ h ↦ by
        have h0 : p₁.1 = p₂.1 := congrFun h 0
        have h2 : p₁.2 = p₂.2 := funext fun j ↦ by simpa using congrFun h j.succ
        cases p₁; cases p₂; subst h0; subst h2; rfl)
      (fun f hf ↦ ⟨⟨f 0, fun j ↦ f j.succ⟩, Finset.mem_sigma.mpr ⟨Fintype.mem_piFinset.mp hf 0,
          Fintype.mem_piFinset.mpr fun (j : Fin k) ↦ Fintype.mem_piFinset.mp hf j.succ⟩,
        by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i⟩)
      (fun p _ ↦ by rw [Fin.prod_univ_succ]; rfl)

private lemma finset_Icc_dirichlet_poly_coeff_eq {N M : ℕ} (hN : 2 ≤ N) (hNM : N ≤ M)
    {β : ℕ → ℂ} {L : ℂ} (hlim : Tendsto (fun t : ℝ ↦
        (N : ℂ) ^ (t : ℂ) * ∑ d ∈ Finset.Icc 1 M, β d * (d : ℂ) ^ (-(t : ℂ)))
      atTop (𝓝 L)) : β N = L := by
  have hsplit : ∀ {a : ℕ}, 1 ≤ a → a ≤ M → (∀ j ∈ Finset.Icc 1 (a - 1), β j = 0) →
      ∀ t : ℝ, (a : ℂ) ^ (t : ℂ) * ∑ j ∈ Finset.Icc 1 M, β j * (j : ℂ) ^ (-(t : ℂ)) =
        β a + ∑ j ∈ Finset.Icc (a + 1) M, β j * ((a : ℂ) / (j : ℂ)) ^ (t : ℂ) := by
    intro a ha1 haM hleft t; rw [Finset.mul_sum,
      show Finset.Icc 1 M = Finset.Icc 1 (a - 1) ∪ insert a (Finset.Icc (a + 1) M) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [Finset.mem_Icc, Finset.mem_insert] at hj1 hj2; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      Finset.sum_eq_zero fun j hj ↦ by rw [hleft j hj, zero_mul, mul_zero], zero_add]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j hj ↦ ?_)
    · rw [mul_comm ((a : ℂ) ^ (t : ℂ)), mul_assoc,
        ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (by omega)), neg_add_cancel,
        Complex.cpow_zero, mul_one]
    · rw [nat_div_cpow_eq (by have := (Finset.mem_Icc.mp hj).1; omega), Complex.cpow_neg]; ring
  have hzero : ∀ k ≤ N, ∀ d ∈ Finset.Icc 1 M, d < k → β d = 0 := by
    intro k; induction k with
    | zero => intro _ d _ hd; omega
    | succ k ih =>
      intro hk d hd hdk
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hdk) with hlt | rfl
      · exact ih (by omega) d hd hlt
      · have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
        have hlim0 : Tendsto (fun t : ℝ ↦ ((d : ℂ) / (N : ℂ)) ^ (t : ℂ) *
            ((N : ℂ) ^ (t : ℂ) * ∑ j ∈ Finset.Icc 1 M, β j * (j : ℂ) ^ (-(t : ℂ))))
            atTop (𝓝 0) := by
          simpa using (tendsto_nat_div_cpow_zero hd_pos (by omega : d < N)).mul hlim
        refine tendsto_nhds_unique
          ((((tendsto_const_nhds (x := β d)).add (tendsto_finset_nat_div_cpow_zero hd_pos
            (Finset.Icc (d + 1) M) (fun j hj ↦ by have := (Finset.mem_Icc.mp hj).1; omega) β)
            ).congr fun t ↦ ?_).trans (by rw [add_zero])) hlim0
        rw [← mul_assoc, nat_div_cpow_eq (by omega : 0 < N),
          div_mul_cancel₀ _ (Complex.cpow_ne_zero_iff.mpr
            (Or.inl (Nat.cast_ne_zero.mpr (by omega)))),
          hsplit hd_pos (by omega) (fun j hj ↦ by
            have hj' := Finset.mem_Icc.mp hj
            exact ih (by omega) j (Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩) (by omega)) t]
  refine tendsto_nhds_unique
    ((((tendsto_const_nhds (x := β N)).add (tendsto_finset_nat_div_cpow_zero (by omega : 0 < N)
      (Finset.Icc (N + 1) M) (fun j hj ↦ by have := (Finset.mem_Icc.mp hj).1; omega) β)
      ).congr fun t ↦ ?_).trans (by rw [add_zero])) hlim
  rw [hsplit (by omega : 1 ≤ N) hNM (fun j hj ↦ by
    have hj' := Finset.mem_Icc.mp hj
    exact hzero N le_rfl j (Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩) (by omega)) t]

private lemma summable_norm_rpow_neg_two_of_lSeriesSummable {c : ℕ → ℂ}
    (hs : LSeriesSummable c (2 : ℂ)) : Summable fun n : ℕ ↦ ‖c n‖ * (n : ℝ) ^ (-2 : ℝ) :=
  hs.norm.congr fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow (by norm_num : (-2 : ℝ) ≠ 0)]
    · rw [LSeries.term_of_ne_zero hn, norm_div, norm_cpow_nat_eq_rpow (Nat.pos_of_ne_zero hn),
        div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]; simp

private lemma norm_tsum_tail_dirichlet_le {c : ℕ → ℂ} {N : ℕ}
    (hsum2 : Summable fun n : ℕ ↦ ‖c n‖ * (n : ℝ) ^ (-2 : ℝ)) {t : ℝ} (ht : 2 ≤ t) :
    ‖∑' n : ℕ, if N + 1 ≤ n then c n * (n : ℂ) ^ (-(t : ℂ)) else 0‖ ≤
      (∑' n : ℕ, ‖c n‖ * (n : ℝ) ^ (-2 : ℝ)) * ((N + 1 : ℝ)) ^ (-(t - 2)) := by
  refine (norm_tsum_le_of_norm_le (hsum2.mul_right _) fun n ↦ ?_).trans_eq tsum_mul_right
  split_ifs with hn
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [norm_mul, norm_cpow_nat_eq_rpow (by omega), Complex.neg_re, Complex.ofReal_re,
      show (n : ℝ) ^ (-t) = (n : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (-(t - 2)) by
        rw [← Real.rpow_add hn_pos]; congr 1; ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hn) (by linarith))
      (by positivity)
  · simp only [norm_zero]; positivity

private lemma tendsto_nat_cpow_mul_tail_zero {c : ℕ → ℂ} {N : ℕ} (hN : 2 ≤ N)
    (hsum2 : Summable fun n : ℕ ↦ ‖c n‖ * (n : ℝ) ^ (-2 : ℝ)) :
    Tendsto (fun t : ℝ ↦ (N : ℂ) ^ (t : ℂ) *
      ∑' n : ℕ, if N + 1 ≤ n then c n * (n : ℂ) ^ (-(t : ℂ)) else 0) atTop (𝓝 0) := by
  set C_a : ℝ := ∑' n : ℕ, ‖c n‖ * (n : ℝ) ^ (-2 : ℝ)
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' (a := fun t : ℝ ↦
      C_a * (N : ℝ) ^ (2 : ℝ) * ((N : ℝ) / ((N : ℝ) + 1)) ^ (t - 2)) ?_
    (by simpa only [mul_zero] using
      Tendsto.const_mul (C_a * (N : ℝ) ^ (2 : ℝ)) (tendsto_base_div_add_one_rpow_sub N 2))
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
  rw [norm_norm, norm_mul, norm_cpow_nat_eq_rpow (by omega), Complex.ofReal_re]
  refine (mul_le_mul_of_nonneg_left (norm_tsum_tail_dirichlet_le hsum2 ht)
    (by positivity)).trans_eq ?_
  rw [Real.div_rpow hN_rpos.le (by positivity), div_eq_mul_inv,
    ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1),
    show (N : ℝ) ^ t = (N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (t - 2) by
      rw [← Real.rpow_add hN_rpos]; congr 1; ring]; ring

private lemma lSeries_eq_Icc_add_tail {c : ℕ → ℂ} {N : ℕ} {t : ℝ}
    (hsumm : LSeriesSummable c (t : ℂ)) :
    LSeries c (t : ℂ) = (∑ m ∈ Finset.Icc 1 N, c m * (m : ℂ) ^ (-(t : ℂ))) +
      ∑' n : ℕ, if N + 1 ≤ n then c n * (n : ℂ) ^ (-(t : ℂ)) else 0 := by
  let f₀ : ℕ → ℂ := fun n ↦ if n = 0 then 0 else c n * (n : ℂ) ^ (-(t : ℂ))
  have hterm : ∀ n : ℕ, LSeries.term c (t : ℂ) n = f₀ n := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f₀]
    · simp only [f₀, hn, ↓reduceIte, LSeries.term_of_ne_zero hn, div_eq_mul_inv,
        ← Complex.cpow_neg]
  have hsum' : Summable f₀ := hsumm.congr hterm
  let ga : ℕ → ℂ := fun n ↦ if N + 1 ≤ n then c n * (n : ℂ) ^ (-(t : ℂ)) else 0
  have hsum_t : Summable ga := summable_of_norm_le hsum'.norm fun n ↦ by
    by_cases h1 : N + 1 ≤ n
    · have hn0 : n ≠ 0 := by omega
      simp only [f₀, ga, h1, hn0, ↓reduceIte, le_rfl]
    · simp only [ga, h1, ↓reduceIte, norm_zero, norm_nonneg]
  have hsum_Icc : ∑ n ∈ Finset.range (N + 1), f₀ n =
      ∑ m ∈ Finset.Icc 1 N, c m * (m : ℂ) ^ (-(t : ℂ)) := by
    rw [show Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) by
          ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), show f₀ 0 = 0 by simp [f₀],
          zero_add]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
    dsimp only [f₀]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hm0
  have hsum_ga0 : ∑ n ∈ Finset.range (N + 1), ga n = 0 := by
    rw [show Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) by
          ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        show ga 0 = 0 by dsimp only [ga]; simp, zero_add]
    exact Finset.sum_eq_zero fun n hn ↦ by
      have := Finset.mem_Icc.mp hn; dsimp only [ga]; exact ite_eq_right_iff.mpr fun h ↦ absurd h
        (by omega)
  rw [LSeries, tsum_congr hterm, ← hsum'.sum_add_tsum_nat_add (N + 1),
    ← hsum_t.sum_add_tsum_nat_add (N + 1), hsum_Icc, hsum_ga0, zero_add]
  refine congrArg (∑ m ∈ Finset.Icc 1 N, c m * (m : ℂ) ^ (-(t : ℂ)) + ·) (tsum_congr fun k ↦ ?_)
  dsimp only [f₀, ga]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]

private lemma tendsto_dirichlet_coeff_atTop {c : ℕ → ℂ}
    (hsumm : ∀ t : ℝ, 2 ≤ t → LSeriesSummable c (t : ℂ))
    (hsum2 : Summable fun n : ℕ ↦ ‖c n‖ * (n : ℝ) ^ (-2 : ℝ)) {N : ℕ} (hN : 2 ≤ N) :
    Tendsto (fun t : ℝ ↦ (N : ℂ) ^ (t : ℂ) * (LSeries c (t : ℂ) -
        ∑ d ∈ Finset.Icc 1 (N - 1), c d * (d : ℂ) ^ (-(t : ℂ)))) atTop (𝓝 (c N)) := by
  refine (((tendsto_const_nhds (x := c N)).add
    (tendsto_nat_cpow_mul_tail_zero hN hsum2)).congr' ?_).trans (by rw [add_zero])
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
  rw [lSeries_eq_Icc_add_tail (hsumm t ht),
    show Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
    add_comm (c N * (N : ℂ) ^ (-(t : ℂ))), add_assoc, add_sub_cancel_left,
    mul_add, ← mul_assoc, mul_comm ((N : ℂ) ^ (t : ℂ)) (c N), mul_assoc,
    ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (by omega)), add_neg_cancel, Complex.cpow_zero,
    mul_one]

private def expTruncCoeff (b : ℕ → ℂ) (N d : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), ((k.factorial : ℂ))⁻¹ *
    ∑ f ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 2 N),
      if (∏ i : Fin k, f i) = d then ∏ i : Fin k, b (f i) else 0

private lemma exp_trunc_dirichlet_poly_general (b : ℕ → ℂ) {N : ℕ} (hN : 2 ≤ N) (t : ℝ) :
    (∑ k ∈ Finset.range (N + 1),
      (∑ m ∈ Finset.Icc 2 N, b m * (m : ℂ) ^ (-(t : ℂ))) ^ k / (k.factorial : ℂ)) =
    ∑ d ∈ Finset.Icc 1 (N ^ N), expTruncCoeff b N d * (d : ℂ) ^ (-(t : ℂ)) := by
  dsimp only [expTruncCoeff]; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
  rw [div_eq_inv_mul, sum_pow_eq_piFinset_prod, Finset.mul_sum]
  have hterm_eq : ∀ f ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 2 N),
      ((k.factorial : ℂ))⁻¹ * ∏ i : Fin k, (b (f i) * (f i : ℂ) ^ (-(t : ℂ))) =
      ∑ d ∈ Finset.Icc 1 (N ^ N), ((k.factorial : ℂ))⁻¹ *
        (if (∏ i : Fin k, f i) = d then ∏ i : Fin k, b (f i) else 0) *
        (d : ℂ) ^ (-(t : ℂ)) := by
    intro f hf; have hf_mem := Fintype.mem_piFinset.mp hf
    have hge : 1 ≤ ∏ i : Fin k, f i :=
      Finset.one_le_prod fun i _ ↦ by have := (Finset.mem_Icc.mp (hf_mem i)).1; omega
    have hle : ∏ i : Fin k, f i ≤ N ^ N :=
      (Finset.prod_le_prod fun i _ ↦ (Finset.mem_Icc.mp (hf_mem i)).2).trans_eq
        (show (∏ _ : Fin k, N) = N ^ k by simp) |>.trans
          (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Finset.sum_eq_single (∏ i : Fin k, f i)]
    · simp [Finset.prod_mul_distrib, fin_prod_nat_cpow]; ring
    · intro d _ hd; simp [hd.symm]
    · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hge, hle⟩) hnot
  rw [Finset.sum_congr rfl hterm_eq, Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [Finset.sum_mul]

private lemma tendsto_exp_trunc_sub_funVal_atTop_general {F : SelbergLFunction}
    (hF : F.IsSelbergClass) {N : ℕ} (hN : 2 ≤ N) :
    Tendsto (fun t : ℝ ↦ (N : ℂ) ^ (t : ℂ) *
        ((∑ k ∈ Finset.range (N + 1),
          (∑ m ∈ Finset.Icc 2 N, F.logDerivCoeff m * (m : ℂ) ^ (-(t : ℂ))) ^ k /
            (k.factorial : ℂ)) - F.funVal (t : ℂ)))
      atTop (𝓝 0) := by
  have hb1 : F.logDerivCoeff 1 = 0 := by_contra fun h ↦
    absurd (hF.eulerProduct_support 1 h) not_isPrimePow_one
  let S : ℝ → ℂ := fun t ↦ ∑ m ∈ Finset.Icc 2 N, F.logDerivCoeff m * (m : ℂ) ^ (-(t : ℂ))
  let R : ℝ → ℂ := fun t ↦
    ∑' m : ℕ, if N + 1 ≤ m then F.logDerivCoeff m * (m : ℂ) ^ (-(t : ℂ)) else 0
  let P : ℝ → ℂ := fun t ↦ ∑ k ∈ Finset.range (N + 1), S t ^ k / (k.factorial : ℂ)
  have hsplit_L : ∀ t : ℝ, 2 ≤ t → LSeries F.logDerivCoeff (t : ℂ) = S t + R t := fun t ht ↦ by
    rw [lSeries_eq_Icc_add_tail (hF.lSeriesSummable_logDerivCoeff (by simp; linarith)),
      show Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hb1, zero_mul, zero_add]
  have hsum2 := summable_norm_rpow_neg_two_of_lSeriesSummable
    (hF.lSeriesSummable_logDerivCoeff (s := (2 : ℂ)) (by simp))
  set C_R : ℝ := ∑' m : ℕ, ‖F.logDerivCoeff m‖ * (m : ℝ) ^ (-2 : ℝ)
  set C_S : ℝ := ∑ m ∈ Finset.Icc 2 N, ‖F.logDerivCoeff m‖
  have hS_bound : ∀ t : ℝ, 0 ≤ t → ‖S t‖ ≤ C_S * (2 : ℝ) ^ (-t) := fun t _ ↦
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m hm ↦ by
      rw [norm_mul, norm_cpow_nat_eq_rpow (by have := (Finset.mem_Icc.mp hm).1; omega),
        Complex.neg_re, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos zero_lt_two (by exact_mod_cast (Finset.mem_Icc.mp hm).1)
          (by linarith)) (norm_nonneg _)).trans_eq (Finset.sum_mul _ _ _).symm)
  rw [tendsto_zero_iff_norm_tendsto_zero]; set C₁ : ℝ := C_S ^ (N + 1) * Real.exp C_S
  set C₂ : ℝ := 2 * Real.exp C_S * C_R * (N : ℝ) ^ (2 : ℝ)
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ (C₁ + C₂) * ((N : ℝ) / ((N : ℝ) + 1)) ^ (t - 2)) ?_
    (by simpa only [mul_zero] using
      Tendsto.const_mul (C₁ + C₂) (tendsto_base_div_add_one_rpow_sub N 2))
  filter_upwards [eventually_ge_atTop (max 2 (Real.log (C_R + 1) / Real.log 2 + 2))] with t ht
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCS_nn : 0 ≤ C_S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hR_le1 : ‖R t‖ ≤ 1 := by
    have h1 := norm_tsum_tail_dirichlet_le (N := N) hsum2 ht2
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1), ← div_eq_mul_inv] at h1
    have h2 : Real.log (C_R + 1) / Real.log 2 ≤ t - 2 := by
      have := (le_max_right 2 _).trans ht; linarith
    have h3 : C_R + 1 ≤ ((N + 1 : ℝ)) ^ (t - 2) := by
      calc C_R + 1 = Real.exp (Real.log (C_R + 1)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp ((t - 2) * Real.log 2) :=
            Real.exp_le_exp.mpr ((div_le_iff₀ (Real.log_pos one_lt_two)).mp h2)
        _ = (2 : ℝ) ^ (t - 2) := by rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
        _ ≤ ((N + 1 : ℝ)) ^ (t - 2) := Real.rpow_le_rpow zero_le_two
            (by exact_mod_cast (by omega : (2 : ℕ) ≤ N + 1)) (by linarith)
    exact h1.trans ((div_le_one (Real.rpow_pos_of_pos (by positivity) _)).mpr (by linarith))
  have hS_le : ‖S t‖ ≤ C_S := (hS_bound t (by linarith)).trans (by
    simpa using mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)) hCS_nn)
  have hexp_tail : ‖Complex.exp (S t) - P t‖ ≤ C₁ * ((N + 1 : ℝ)) ^ (-t) := by
    have hsum_exp : HasSum (fun k : ℕ ↦ S t ^ k / (k.factorial : ℂ)) (Complex.exp (S t)) := by
      simp [Complex.exp_eq_exp_ℂ, NormedSpace.expSeries_div_hasSum_exp]
    rw [← hsum_exp.tsum_eq, ← (hsum_exp.summable.sum_add_tsum_nat_add (N + 1)),
      add_sub_cancel_left]
    have hsumm_shift :
        Summable fun k : ℕ ↦ ‖S t‖ ^ (k + (N + 1)) / ((k + (N + 1)).factorial : ℝ) :=
      ((Real.summable_pow_div_factorial ‖S t‖).comp_injective
        (add_left_injective (N + 1))).congr fun k ↦ by simp
    calc ‖∑' k : ℕ, S t ^ (k + (N + 1)) / ((k + (N + 1)).factorial : ℂ)‖
        ≤ ∑' k : ℕ, ‖S t‖ ^ (k + (N + 1)) / ((k + (N + 1)).factorial : ℝ) :=
          norm_tsum_le_of_norm_le hsumm_shift fun k ↦ by simp
      _ ≤ ∑' k : ℕ, ‖S t‖ ^ (N + 1) * (‖S t‖ ^ k / (k.factorial : ℝ)) :=
          hsumm_shift.tsum_le_tsum (fun k ↦ by
            rw [pow_add, mul_comm (‖S t‖ ^ k), mul_div_assoc]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
              (Nat.cast_pos.mpr (Nat.factorial_pos _))
              (Nat.cast_le.mpr (Nat.factorial_le (by omega)))) (by positivity))
            ((Real.summable_pow_div_factorial ‖S t‖).mul_left _)
      _ = ‖S t‖ ^ (N + 1) * Real.exp ‖S t‖ := by rw [tsum_mul_left, Real.exp_eq_exp_ℝ,
            ← (NormedSpace.expSeries_div_hasSum_exp ‖S t‖).tsum_eq]
      _ ≤ (C_S * (2 : ℝ) ^ (-t)) ^ (N + 1) * Real.exp C_S :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hS_bound t (by linarith)) _)
            (Real.exp_le_exp.mpr hS_le) (Real.exp_nonneg _) (by positivity)
      _ = C₁ * ((2 : ℝ) ^ (N + 1)) ^ (-t) := by
          dsimp only [C₁]; rw [mul_pow, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two,
            ← Real.rpow_natCast ((2 : ℝ) ^ (-t)), ← Real.rpow_mul zero_le_two]; ring_nf
      _ ≤ C₁ * ((N + 1 : ℝ)) ^ (-t) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity)
            (by exact_mod_cast (Nat.lt_two_pow_self (n := N + 1)).le) (by linarith)) (by
              positivity)
  have hexpR_sub : ‖Complex.exp (R t) - 1‖ ≤ 2 * ‖R t‖ := by
    have := Complex.norm_exp_sub_one_le (x := R t) (by linarith); linarith
  have hL_eq : F.funVal (t : ℂ) = Complex.exp (S t) * Complex.exp (R t) := by
    rw [← hF.eulerProduct_eq (t : ℂ) (by simp; linarith), hsplit_L t ht2, Complex.exp_add]
  have hnorm_diff : ‖P t - F.funVal (t : ℂ)‖ ≤
      C₁ * ((N + 1 : ℝ)) ^ (-t) + 2 * Real.exp C_S * C_R * ((N + 1 : ℝ)) ^ (-(t - 2)) := by
    rw [show P t - F.funVal (t : ℂ) =
      (P t - Complex.exp (S t)) - Complex.exp (S t) * (Complex.exp (R t) - 1) by rw [hL_eq]; ring]
    have hreS : (S t).re ≤ C_S := (Complex.re_le_norm _).trans hS_le
    calc ‖(P t - Complex.exp (S t)) - Complex.exp (S t) * (Complex.exp (R t) - 1)‖
        ≤ ‖Complex.exp (S t) - P t‖ + ‖Complex.exp (S t)‖ * ‖Complex.exp (R t) - 1‖ :=
          (norm_sub_le _ _).trans_eq (by rw [norm_sub_rev, norm_mul])
      _ ≤ C₁ * ((N + 1 : ℝ)) ^ (-t) + Real.exp C_S * (2 * (C_R * ((N + 1 : ℝ)) ^ (-(t - 2)))) :=
          add_le_add hexp_tail (mul_le_mul
            (by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hreS)
            (hexpR_sub.trans (mul_le_mul_of_nonneg_left
              (norm_tsum_tail_dirichlet_le (N := N) hsum2 ht2) zero_le_two))
            (norm_nonneg _) (Real.exp_nonneg _))
      _ = C₁ * ((N + 1 : ℝ)) ^ (-t) +
            2 * Real.exp C_S * C_R * ((N + 1 : ℝ)) ^ (-(t - 2)) := by ring
  rw [norm_norm, norm_mul, norm_cpow_nat_eq_rpow (by omega), Complex.ofReal_re]
  have hdiv_le1 : (N : ℝ) / ((N : ℝ) + 1) ≤ 1 :=
    (div_le_one (by linarith [Nat.cast_nonneg (α := ℝ) N])).mpr (by linarith)
  have hpow_le : ((N : ℝ) / ((N : ℝ) + 1)) ^ t ≤ ((N : ℝ) / ((N : ℝ) + 1)) ^ (t - 2) :=
    Real.rpow_le_rpow_of_exponent_ge (div_pos hN_pos (by linarith)) hdiv_le1 (by linarith)
  calc (N : ℝ) ^ t * ‖P t - F.funVal (t : ℂ)‖ ≤ (N : ℝ) ^ t * (C₁ * ((N + 1 : ℝ)) ^ (-t) +
          2 * Real.exp C_S * C_R * ((N + 1 : ℝ)) ^ (-(t - 2))) := by gcongr
    _ = C₁ * ((N : ℝ) / ((N : ℝ) + 1)) ^ t + C₂ * ((N : ℝ) / ((N : ℝ) + 1)) ^ (t - 2) := by
        dsimp only [C₂]; rw [Real.div_rpow hN_pos.le (by positivity),
          Real.div_rpow hN_pos.le (by positivity), div_eq_mul_inv, div_eq_mul_inv,
          ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1),
          ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1),
          show (N : ℝ) ^ t = (N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (t - 2) by
            rw [← Real.rpow_add hN_pos]; congr 1; ring]; ring
    _ ≤ (C₁ + C₂) * ((N : ℝ) / ((N : ℝ) + 1)) ^ (t - 2) := by
        nlinarith [show 0 ≤ C₁ by positivity]

private lemma expTruncCoeff_logDerivCoeff_eq_coeff {F : SelbergLFunction} (hF : F.IsSelbergClass)
    {N : ℕ} (hN : 2 ≤ N) : expTruncCoeff F.logDerivCoeff N N = F.coeff N := by
  have hN_le_NN : N ≤ N ^ N :=
    (pow_one N).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have hsum_a2 := summable_norm_rpow_neg_two_of_lSeriesSummable
    (hF.dirichlet_summable (2 : ℂ) (by simp))
  have hlim_L : Tendsto (fun t : ℝ ↦ (N : ℂ) ^ (t : ℂ) * (F.funVal (t : ℂ) -
      ∑ d ∈ Finset.Icc 1 (N - 1), F.coeff d * (d : ℂ) ^ (-(t : ℂ)))) atTop (𝓝 (F.coeff N)) := by
    refine (tendsto_dirichlet_coeff_atTop
      (fun t ht ↦ hF.dirichlet_summable (t : ℂ) (by simp; linarith)) hsum_a2 hN).congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    rw [hF.dirichlet_eq (t : ℂ) (by simp; linarith)]
  have hlim_P : Tendsto (fun t : ℝ ↦ (N : ℂ) ^ (t : ℂ) * ((∑ k ∈ Finset.range (N + 1),
        (∑ m ∈ Finset.Icc 2 N, F.logDerivCoeff m * (m : ℂ) ^ (-(t : ℂ))) ^ k /
          (k.factorial : ℂ)) -
      ∑ d ∈ Finset.Icc 1 (N - 1), F.coeff d * (d : ℂ) ^ (-(t : ℂ)))) atTop (𝓝 (F.coeff N)) := by
    simpa only [add_zero] using
      (hlim_L.add (tendsto_exp_trunc_sub_funVal_atTop_general hF hN)).congr fun t ↦ by ring
  let β : ℕ → ℂ := fun d ↦ expTruncCoeff F.logDerivCoeff N d - if d ≤ N - 1 then F.coeff d else 0
  have hβ_lim : Tendsto (fun t : ℝ ↦
      (N : ℂ) ^ (t : ℂ) * ∑ d ∈ Finset.Icc 1 (N ^ N), β d * (d : ℂ) ^ (-(t : ℂ)))
      atTop (𝓝 (F.coeff N)) := by
    refine hlim_P.congr fun t ↦ ?_; congr 1
    have hQ_eq : ∑ j ∈ Finset.Icc (1 : ℕ) (N - 1), F.coeff j * (j : ℂ) ^ (-(t : ℂ)) =
        ∑ j ∈ Finset.Icc (1 : ℕ) (N ^ N),
          (if j ≤ N - 1 then F.coeff j else 0) * (j : ℂ) ^ (-(t : ℂ)) := by
      refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans (Finset.sum_subset (M := ℂ)
        (Finset.Icc_subset_Icc_right ((Nat.sub_le N 1).trans hN_le_NN)) fun j hj_mem hj ↦ ?_)
      · simp [(Finset.mem_Icc.mp hj).2]
      · rw [Finset.mem_Icc] at hj_mem hj
        simp [show ¬ j ≤ N - 1 from fun hle ↦ hj ⟨hj_mem.1, hle⟩]
    rw [exp_trunc_dirichlet_poly_general F.logDerivCoeff hN t, hQ_eq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [β]; ring
  have hN_not : ¬ N ≤ N - 1 := by omega
  simpa [β, hN_not] using finset_Icc_dirichlet_poly_coeff_eq hN hN_le_NN hβ_lim

private lemma prime_dvd_of_two_le_dvd_prime_pow {p m k : ℕ} (hp : p.Prime) (hm2 : 2 ≤ m)
    (hdvd : m ∣ p ^ k) : p ∣ m := by
  obtain ⟨q, hq_pr, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  exact ((hp.eq_one_or_self_of_dvd q (hq_pr.dvd_of_dvd_pow (hqm.trans hdvd))).resolve_left
    hq_pr.ne_one) ▸ hqm

private lemma expTruncCoeff_prime_pow_split (b : ℕ → ℂ) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    expTruncCoeff b (p ^ k) (p ^ k) = b (p ^ k) + ∑ r ∈ Finset.Icc 2 k, ((r.factorial : ℂ))⁻¹ *
        ∑ f ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 (p ^ k)),
          if (∏ i : Fin r, f i) = p ^ k then ∏ i : Fin r, b (f i) else 0 := by
  have hpk2 : 2 ≤ p ^ k :=
    (hp.two_le).trans ((pow_one p).symm.trans_le (Nat.pow_le_pow_right hp.pos hk))
  have hk_lt : k < p ^ k + 1 :=
    (Nat.lt_two_pow_self).trans_le ((Nat.pow_le_pow_left hp.two_le k).trans (Nat.le_succ _))
  dsimp only [expTruncCoeff]
  have hrange : Finset.range (p ^ k + 1) =
      insert 0 (insert 1 (Finset.Icc 2 k ∪ Finset.Icc (k + 1) (p ^ k))) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp),
    Finset.sum_eq_zero (fun f _ ↦ by simp [show (1 : ℕ) ≠ p ^ k by omega]), mul_zero, zero_add,
    Finset.sum_insert (by simp only [Finset.mem_union, Finset.mem_Icc]; omega)]
  have h1_term : ((1 : ℕ).factorial : ℂ)⁻¹ *
      ∑ f ∈ Fintype.piFinset (fun _ : Fin 1 ↦ Finset.Icc 2 (p ^ k)),
        (if (∏ i : Fin 1, f i) = p ^ k then ∏ i : Fin 1, b (f i) else 0) = b (p ^ k) := by
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, Fin.prod_univ_one]
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ p ^ k)]
    · simp
    · intro f _ hne
      simp [show f 0 ≠ p ^ k from fun h ↦ hne (funext fun i ↦ by fin_cases i; exact h)]
    · exact fun hnot ↦
        absurd (Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Icc.mpr ⟨hpk2, le_rfl⟩) hnot
  have htail_zero : ∀ r ∈ Finset.Icc (k + 1) (p ^ k), ((r.factorial : ℂ))⁻¹ *
      ∑ f ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 (p ^ k)),
        (if (∏ i : Fin r, f i) = p ^ k then ∏ i : Fin r, b (f i) else 0) = 0 := by
    intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.sum_eq_zero (fun f hf ↦ by
      have hf_mem := Fintype.mem_piFinset.mp hf
      have hne : (∏ i : Fin r, f i) ≠ p ^ k := fun heq ↦ by
        have hpr_dvd : p ^ r ∣ p ^ k := by
          have h1 : (∏ _ : Fin r, p) ∣ ∏ i : Fin r, f i :=
            Finset.prod_dvd_prod_of_dvd (fun _ ↦ p) f fun i _ ↦
              prime_dvd_of_two_le_dvd_prime_pow hp (Finset.mem_Icc.mp (hf_mem i)).1
                (heq ▸ Finset.dvd_prod_of_mem f (Finset.mem_univ i))
          simpa [heq] using h1
        have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpr_dvd; omega
      simp [hne]), mul_zero]
  rw [h1_term, Finset.sum_union (Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
    simp only [Finset.mem_Icc] at hr1 hr2; omega), Finset.sum_eq_zero htail_zero, add_zero]

/-- At every prime $p$, $b_F(p) = a_F(p)$ (Theorem 1.1). -/
theorem logDerivCoeff_prime_eq_coeff {F : SelbergLFunction} (hF : F.IsSelbergClass) {p : ℕ}
    (hp : p.Prime) : F.logDerivCoeff p = F.coeff p :=
  hF.logDerivCoeff_prime_eq_coeff hp

/-- At every prime square $p^2$, $b_F(p^2) = a_F(p^2) - \frac{1}{2} a_F(p)^2$ (Section 3). -/
theorem logDerivCoeff_prime_sq_eq {F : SelbergLFunction} (hF : F.IsSelbergClass) {p : ℕ}
    (hp : p.Prime) :
    F.logDerivCoeff (p ^ 2) = F.coeff (p ^ 2) - (1 / 2 : ℂ) * F.coeff p ^ 2 := by
  have hp2 : 2 ≤ p ^ 2 := (hp.two_le).trans (Nat.le_self_pow (by omega) p)
  have h1 := expTruncCoeff_logDerivCoeff_eq_coeff hF hp2
  have h2 := expTruncCoeff_prime_pow_split F.logDerivCoeff hp (by omega : 1 ≤ 2)
  rw [Finset.Icc_self, Finset.sum_singleton] at h2
  have hsum2 : ∑ f ∈ Fintype.piFinset (fun _ : Fin 2 ↦ Finset.Icc 2 (p ^ 2)),
        (if (∏ i : Fin 2, f i) = p ^ 2 then ∏ i : Fin 2, F.logDerivCoeff (f i) else 0) =
      F.logDerivCoeff p ^ 2 := by
    rw [Finset.sum_eq_single (fun _ : Fin 2 ↦ p)]
    · simp [sq]
    · intro f hf hne; have hf_mem := Fintype.mem_piFinset.mp hf
      have hprod_ne : (∏ i : Fin 2, f i) ≠ p ^ 2 := fun heq ↦ by
        rw [Fin.prod_univ_two] at heq
        rcases prime_dvd_of_two_le_dvd_prime_pow hp (Finset.mem_Icc.mp (hf_mem 0)).1
          ⟨f 1, heq.symm⟩ with ⟨u, hu⟩
        rcases prime_dvd_of_two_le_dvd_prime_pow hp (Finset.mem_Icc.mp (hf_mem 1)).1
          ⟨f 0, by rw [← heq, mul_comm]⟩ with ⟨v, hv⟩
        have huv1 : u * v = 1 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
          (by calc p ^ 2 * (u * v) = (p * u) * (p * v) := by ring
            _ = p ^ 2 * 1 := by rw [← hu, ← hv, heq, mul_one])
        refine hne (funext fun i ↦ ?_)
        fin_cases i <;> simp [hu, hv, Nat.eq_one_of_mul_eq_one_right huv1,
          Nat.eq_one_of_mul_eq_one_left huv1]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hprod_ne
    · exact fun hnot ↦ absurd (Fintype.mem_piFinset.mpr fun _ ↦
          Finset.mem_Icc.mpr ⟨hp.two_le, Nat.le_self_pow (by omega) p⟩) hnot
  rw [hsum2, show ((2 : ℕ).factorial : ℂ)⁻¹ = (1 / 2 : ℂ) by norm_num,
    logDerivCoeff_prime_eq_coeff hF hp] at h2
  linear_combination h1 - h2

private lemma norm_fin_prod_le {r : ℕ} {g : Fin r → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ i : Fin r, ‖g i‖ ≤ B) : ‖∏ i : Fin r, g i‖ ≤ B ^ r := by
  induction r with
  | zero => simp
  | succ m ihm =>
    rw [Fin.prod_univ_succ, norm_mul, pow_succ']
    exact mul_le_mul (hg 0) (ihm fun j ↦ hg j.succ) (norm_nonneg _) hB

/-- Ramanujan-type bound $\|b_F(p^k)\| \le C_{k,\varepsilon} p^\varepsilon$ at every fixed
prime power exponent $k \ge 1$ (Section 2). -/
theorem exists_norm_logDerivCoeff_prime_pow_le {F : SelbergLFunction} (hF : F.IsSelbergClass) :
    ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime → ‖F.logDerivCoeff (p ^ k)‖ ≤ C * (p : ℝ) ^ ε := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk ε hε
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hεk : 0 < ε / (k : ℝ) := div_pos hε hk_pos
    obtain ⟨Ca, hCa⟩ := hF.ramanujan (ε / (k : ℝ)) hεk
    have hprev_exists : ∀ e : ℕ, ∃ Ce : ℝ, 0 < Ce ∧ (e ∈ Finset.Icc 1 (k - 1) → ∀ p : ℕ, p.Prime →
          ‖F.logDerivCoeff (p ^ e)‖ ≤ Ce * (p : ℝ) ^ (ε / k)) := fun e ↦ by
      by_cases he : e ∈ Finset.Icc 1 (k - 1)
      · obtain ⟨Ce, hCe0, hCeb⟩ := ih e (by have := (Finset.mem_Icc.mp he).2; omega)
          (Finset.mem_Icc.mp he).1 (ε / (k : ℝ)) hεk
        exact ⟨Ce, hCe0, fun _ ↦ hCeb⟩
      · exact ⟨1, zero_lt_one, fun hmem ↦ absurd hmem he⟩
    choose Ce hCe_pos hCe_bound using hprev_exists
    let M_prev : ℝ := 1 + ∑ e ∈ Finset.Icc 1 (k - 1), Ce e
    have hM_prev_pos : 0 < M_prev := by
      have : 0 ≤ ∑ e ∈ Finset.Icc 1 (k - 1), Ce e := Finset.sum_nonneg fun e _ ↦ (hCe_pos e).le
      linarith
    let C : ℝ := max Ca 0 + 1 + ∑ r ∈ Finset.Icc 2 k, ((k : ℝ) ^ r) * (M_prev ^ r)
    refine ⟨C, by positivity, fun p hp ↦ ?_⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
    have hpk_ge2 : 2 ≤ p ^ k :=
      (hp.two_le).trans ((pow_one p).symm.trans_le (Nat.pow_le_pow_right hp.pos hk))
    have hb_eq : F.logDerivCoeff (p ^ k) = F.coeff (p ^ k) -
        ∑ r ∈ Finset.Icc 2 k, ((r.factorial : ℂ))⁻¹ *
          ∑ f ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 (p ^ k)),
            if (∏ i : Fin r, f i) = p ^ k then ∏ i : Fin r, F.logDerivCoeff (f i) else 0 := by
      linear_combination expTruncCoeff_logDerivCoeff_eq_coeff hF hpk_ge2 -
        expTruncCoeff_prime_pow_split F.logDerivCoeff hp hk
    have ha_bound : ‖F.coeff (p ^ k)‖ ≤ (max Ca 0 + 1) * (p : ℝ) ^ ε := by
      calc ‖F.coeff (p ^ k)‖ ≤ Ca * ((p ^ k : ℕ) : ℝ) ^ (ε / (k : ℝ)) :=
            hCa (p ^ k) (Nat.one_le_pow k p hp.pos)
        _ ≤ (max Ca 0 + 1) * ((p ^ k : ℕ) : ℝ) ^ (ε / (k : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith [le_max_left Ca 0]) (by positivity)
        _ = (max Ca 0 + 1) * (p : ℝ) ^ ε := by
            rw [nat_rpow_eq_rpow_mul]; congr 2; field_simp [hk_pos.ne']
    have htail_bound : ‖∑ r ∈ Finset.Icc 2 k, ((r.factorial : ℂ))⁻¹ *
          ∑ f ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 (p ^ k)),
            if (∏ i : Fin r, f i) = p ^ k then ∏ i : Fin r, F.logDerivCoeff (f i) else 0‖ ≤
        (∑ r ∈ Finset.Icc 2 k, ((k : ℝ) ^ r) * (M_prev ^ r)) * (p : ℝ) ^ ε := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
      have hr_mem := Finset.mem_Icc.mp hr; rw [norm_mul, norm_inv, Complex.norm_natCast]
      let S_pow : Finset ℕ := (Finset.Icc 1 (k - 1)).image (fun e ↦ p ^ e)
      let Pi_sub := Fintype.piFinset (fun _ : Fin r ↦ S_pow)
      have hpi_sub :
          Pi_sub ⊆ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 (p ^ k)) := fun f hf ↦
        Fintype.mem_piFinset.mpr fun i ↦ by
          rcases Finset.mem_image.mp (Fintype.mem_piFinset.mp hf i) with ⟨e, he, hfe⟩
          have he' := Finset.mem_Icc.mp he; rw [← hfe]
          exact Finset.mem_Icc.mpr ⟨(hp.two_le).trans
            ((pow_one p).symm.trans_le (Nat.pow_le_pow_right hp.pos he'.1)),
            Nat.pow_le_pow_right hp.pos (by omega)⟩
      have hsum_restrict : ∑ f ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 (p ^ k)),
            (if (∏ i : Fin r, f i) = p ^ k then ∏ i : Fin r, F.logDerivCoeff (f i) else 0) =
          ∑ f ∈ Pi_sub,
            (if (∏ i : Fin r, f i) = p ^ k then ∏ i : Fin r, F.logDerivCoeff (f i) else 0) := by
        refine (Finset.sum_subset hpi_sub fun f hf hf_not ↦ ?_).symm
        have hf_mem := Fintype.mem_piFinset.mp hf
        have hne : (∏ i : Fin r, f i) ≠ p ^ k := fun heq ↦ by
          refine hf_not (Fintype.mem_piFinset.mpr fun i ↦ ?_)
          have hi_mem := Finset.mem_Icc.mp (hf_mem i)
          obtain ⟨e, he_le, he_eq⟩ := (Nat.dvd_prime_pow hp).mp
            (heq ▸ Finset.dvd_prod_of_mem f (Finset.mem_univ i))
          rcases Nat.eq_zero_or_pos e with rfl | he1
          · simp [he_eq] at hi_mem
          · rcases lt_or_ge e k with hlt | hge
            · exact Finset.mem_image.mpr ⟨e, Finset.mem_Icc.mpr ⟨he1, by omega⟩, he_eq.symm⟩
            · have hek : e = k := by omega
              rw [hek] at he_eq
              obtain ⟨j, hji⟩ : ∃ j : Fin r, j ≠ i := by
                rcases r with _ | _ | m
                · omega
                · omega
                · by_cases hi0 : i = ⟨0, by omega⟩
                  · exact ⟨⟨1, by omega⟩, by simp [hi0]⟩
                  · exact ⟨⟨0, by omega⟩, Ne.symm hi0⟩
              have hprod_ge : f i * f j ≤ ∏ l : Fin r, f l :=
                (Finset.prod_pair hji.symm).symm.trans_le
                  (Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
                    fun l _ _ ↦ by have := (Finset.mem_Icc.mp (hf_mem l)).1; omega)
              have : p ^ k * 2 ≤ p ^ k * f j :=
                Nat.mul_le_mul_left _ (Finset.mem_Icc.mp (hf_mem j)).1
              rw [he_eq, heq] at hprod_ge; omega
        simp [hne]
      rw [hsum_restrict]
      have hterm_norm : ∀ f ∈ Pi_sub,
          ‖if (∏ i : Fin r, f i) = p ^ k then ∏ i : Fin r, F.logDerivCoeff (f i) else 0‖ ≤
          M_prev ^ r * (p : ℝ) ^ ε := fun f hf ↦ by
        split_ifs
        · have hfi : ∀ i : Fin r, ‖F.logDerivCoeff (f i)‖ ≤ M_prev * (p : ℝ) ^ (ε / k) := fun i ↦
          by
            obtain ⟨e, he, hfe⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp hf i)
            rw [← hfe]
            exact (hCe_bound e he p hp).trans (mul_le_mul_of_nonneg_right
              (by have := Finset.single_le_sum (fun e' _ ↦ (hCe_pos e').le) he
                  dsimp only [M_prev]; linarith) (by positivity))
          refine (norm_fin_prod_le (by positivity) hfi).trans ?_
          rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (ε / (k : ℝ))), ← Real.rpow_mul hp_pos.le]
          refine mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hp_ge1 ?_) (by positivity)
          rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
          have hrk : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr_mem.2
          nlinarith
        · simp only [norm_zero]; positivity
      have hcard_le : (Pi_sub.card : ℝ) ≤ (k : ℝ) ^ r := by
        rw [show Pi_sub.card = S_pow.card ^ r by simp [Pi_sub, Fintype.card_piFinset],
          Nat.cast_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast Finset.card_image_le.trans (by simp [Nat.card_Icc])) r
      calc ((r.factorial : ℝ))⁻¹ * ‖∑ f ∈ Pi_sub,
              if (∏ i : Fin r, f i) = p ^ k then ∏ i : Fin r, F.logDerivCoeff (f i) else 0‖
          ≤ 1 * ∑ f ∈ Pi_sub, (M_prev ^ r * (p : ℝ) ^ ε) :=
            mul_le_mul (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos r))
              ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm_norm))
              (norm_nonneg _) zero_le_one
        _ ≤ ((k : ℝ) ^ r * M_prev ^ r) * (p : ℝ) ^ ε := by
            rw [one_mul, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcard_le (by positivity)) (by positivity)
    calc ‖F.logDerivCoeff (p ^ k)‖ ≤ ‖F.coeff (p ^ k)‖ +
          ‖∑ r ∈ Finset.Icc 2 k, ((r.factorial : ℂ))⁻¹ *
            ∑ f ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 (p ^ k)),
              if (∏ i : Fin r, f i) = p ^ k then ∏ i : Fin r, F.logDerivCoeff (f i) else 0‖ := by
          rw [hb_eq]; exact norm_sub_le _ _
      _ ≤ C * (p : ℝ) ^ ε := by dsimp only [C]; linarith [ha_bound, htail_bound]

end

end Papers.arxiv_2101_02771

end
