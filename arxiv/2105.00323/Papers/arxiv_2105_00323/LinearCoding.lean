module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Vahid, Shih-Chun Lin, I-Hsiang
   Wang, Yi-Chun Lai, "Content Delivery over Broadcast Erasure Channels with Distributed Random
   Cache", arXiv:2105.00323 (v1), https://arxiv.org/abs/2105.00323, DOI:
   https://doi.org/10.1109/JSAIT.2021.3126622. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00323.Operational

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Random $\mathbb{F}_2$ Linear Coding, Probabilistic Code Selection, and Product Marginalization

This module establishes the shared finite-blocklength linear-coding, ensemble code-selection, and
product-PMF coordinate-marginalization machinery on `JointChannelSample` for `arXiv:2105.00323v1`:

1. **$\mathbb{F}_2$ linear combinations, restricted-kernel unique decoding, and random-matrix
   union bound**: `f2LinearComb`, `f2HasTrivialRestrictedKernel`, `f2SolveLinearSystem`,
   `f2SolveLinearSystem_eq_of_trivialKernel`, `f2_random_matrix_kernel_failure_prob_le`, and
   `f2_random_matrix_kernel_failure_prob_le_pow`.
2. **Probabilistic-method code selection**: `exists_code_of_typical_ensemble_bound`, extracting a
   deterministic finite-blocklength encoder/decoder pair whose `rx1AvgErrorProb` and
   `rx2AvgErrorProb` are both bounded by the ensemble error on typical channel/cache realizations
   plus twice the atypical tail probability.
3. **Product-PMF coordinate marginalization**: `sum_pmf_pi_const_comp_emb`,
   `sum_uniform_zmod2_comp_emb`, `sum_iidBernoulliPMF_coord`, and `sum_iidBernoulliPMF_pair`.

## Source correspondence

In `main.tex` and `Hetro_BIC.tex`:
- `\label{Section:Problem_BIC}` (lines 302–310): operational block-coding error averaging and
  block concatenation marginalization.
- `\label{Section:Achievability_NonBlind}`,
  `\label{Section:Achievability_BlindInner}`: random $\mathbb{F}_2$ linear equation decoding.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_00323

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

/-! ### 1. $\mathbb{F}_2$ linear combinations, restricted-kernel solver, and random-matrix bound -/

section F2LinearCoding

/-- Linear combination $\sum_{i=0}^{m-1} c_i w_i \in \mathbb{F}_2$ of `w : Fin m → ZMod 2` with
coefficient vector `coeffs : Fin m → ZMod 2`. -/
def f2LinearComb {m : ℕ} (coeffs w : Fin m → ZMod 2) : ZMod 2 :=
  ∑ i : Fin m, coeffs i * w i

lemma f2LinearComb_def {m : ℕ} (coeffs w : Fin m → ZMod 2) :
    f2LinearComb coeffs w = ∑ i : Fin m, coeffs i * w i := by rfl

@[simp, grind =]
theorem f2LinearComb_zero {m : ℕ} (coeffs : Fin m → ZMod 2) :
    f2LinearComb coeffs (0 : Fin m → ZMod 2) = 0 := by
  simp [f2LinearComb_def]

@[simp, grind =]
theorem f2LinearComb_zero_left {m : ℕ} (w : Fin m → ZMod 2) :
    f2LinearComb (0 : Fin m → ZMod 2) w = 0 := by
  simp [f2LinearComb_def]

theorem f2LinearComb_add {m : ℕ} (coeffs w₁ w₂ : Fin m → ZMod 2) :
    f2LinearComb coeffs (w₁ + w₂) = f2LinearComb coeffs w₁ + f2LinearComb coeffs w₂ := by
  simp only [f2LinearComb_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem f2LinearComb_add_left {m : ℕ} (coeffs₁ coeffs₂ w : Fin m → ZMod 2) :
    f2LinearComb (coeffs₁ + coeffs₂) w = f2LinearComb coeffs₁ w + f2LinearComb coeffs₂ w := by
  simp only [f2LinearComb_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Self-inverse XOR cancellation on the right in $\mathbb{F}_2$: $(u + v) + v = u$. -/
@[simp, grind =]
theorem f2XorCancelRight (u v : ZMod 2) : (u + v) + v = u := by
  revert u v; decide

/-- Self-inverse XOR cancellation on the left in $\mathbb{F}_2$: $(u + v) + u = v$. -/
@[simp, grind =]
theorem f2XorCancelLeft (u v : ZMod 2) : (u + v) + u = v := by
  revert u v; decide

/-- Self-annihilation in $\mathbb{F}_2$: $u + u = 0$. -/
@[simp, grind =]
theorem f2AddSelf (u : ZMod 2) : u + u = 0 := by
  revert u; decide

@[simp, grind =]
theorem f2VecAddSelf {m : ℕ} (w : Fin m → ZMod 2) : w + w = 0 := by
  ext i; exact f2AddSelf (w i)

theorem f2VecAddCancelRight {m : ℕ} (u v : Fin m → ZMod 2) : (u + v) + v = u := by
  ext i; exact f2XorCancelRight (u i) (v i)

theorem f2LinearComb_cached_add_uncached {m : ℕ} (coeffs w : Fin m → ZMod 2) (e : Fin m → Bool) :
    f2LinearComb coeffs (cachedMsg e w) + f2LinearComb coeffs (uncachedMsg e w) =
      f2LinearComb coeffs w := by
  rw [← f2LinearComb_add, cachedMsg_add_uncachedMsg]

/-- Triviality of the kernel of the active rows of `M : Fin T → Fin m → ZMod 2` restricted to
vectors vanishing on the known mask `known : Fin m → Bool`. -/
def f2HasTrivialRestrictedKernel {T m : ℕ} (active : Fin T → Bool)
    (M : Fin T → Fin m → ZMod 2) (known : Fin m → Bool) : Prop :=
  ∀ v : Fin m → ZMod 2, cachedMsg known v = 0 →
    (∀ t : Fin T, active t = true → f2LinearComb (M t) v = 0) → v = 0

lemma f2HasTrivialRestrictedKernel_def {T m : ℕ} (active : Fin T → Bool)
    (M : Fin T → Fin m → ZMod 2) (known : Fin m → Bool) :
    f2HasTrivialRestrictedKernel active M known =
      (∀ v : Fin m → ZMod 2, cachedMsg known v = 0 →
        (∀ t : Fin T, active t = true → f2LinearComb (M t) v = 0) → v = 0) := by rfl

instance instDecidableF2HasTrivialRestrictedKernel {T m : ℕ} (active : Fin T → Bool)
    (M : Fin T → Fin m → ZMod 2) (known : Fin m → Bool) :
    Decidable (f2HasTrivialRestrictedKernel active M known) := by
  rw [f2HasTrivialRestrictedKernel_def]; infer_instance

/-- Classical linear-system decoder returning a vector `u : Fin m → ZMod 2` matching `knownVal` on
`known` and satisfying `f2LinearComb (M t) u = rhs t` on all active rows `active t = true` (or `0`
if no solution exists). -/
noncomputable def f2SolveLinearSystem {T m : ℕ} (active : Fin T → Bool)
    (M : Fin T → Fin m → ZMod 2) (rhs : Fin T → ZMod 2)
    (known : Fin m → Bool) (knownVal : Fin m → ZMod 2) : Fin m → ZMod 2 :=
  if h : ∃ u : Fin m → ZMod 2,
      cachedMsg known u = cachedMsg known knownVal ∧
      ∀ t : Fin T, active t = true → f2LinearComb (M t) u = rhs t then
    Classical.choose h
  else 0

/-- Exact recovery guarantee: whenever `f2HasTrivialRestrictedKernel active M known` holds and
every active entry of `rhs` equals `f2LinearComb (M t) w` with `cachedMsg known knownVal =
cachedMsg known w`, `f2SolveLinearSystem` uniquely recovers `w`. -/
theorem f2SolveLinearSystem_eq_of_trivialKernel {T m : ℕ}
    {active : Fin T → Bool} {M : Fin T → Fin m → ZMod 2} {rhs : Fin T → ZMod 2}
    {known : Fin m → Bool} {knownVal w : Fin m → ZMod 2}
    (hker : f2HasTrivialRestrictedKernel active M known)
    (hknown : cachedMsg known knownVal = cachedMsg known w)
    (hrhs : ∀ t : Fin T, active t = true → rhs t = f2LinearComb (M t) w) :
    f2SolveLinearSystem active M rhs known knownVal = w := by
  classical
  have hex : ∃ u : Fin m → ZMod 2,
      cachedMsg known u = cachedMsg known knownVal ∧
      ∀ t : Fin T, active t = true → f2LinearComb (M t) u = rhs t :=
    ⟨w, hknown.symm, fun t ht ↦ (hrhs t ht).symm⟩
  have hchoose :
      cachedMsg known (f2SolveLinearSystem active M rhs known knownVal) =
        cachedMsg known knownVal ∧
      ∀ t : Fin T, active t = true →
        f2LinearComb (M t) (f2SolveLinearSystem active M rhs known knownVal) = rhs t := by
    unfold f2SolveLinearSystem
    split_ifs
    exact Classical.choose_spec hex
  set u := f2SolveLinearSystem active M rhs known knownVal
  have hv_known : cachedMsg known (u + w) = 0 := by
    rw [cachedMsg_add, hchoose.1, hknown, f2VecAddSelf]
  have hv_rows : ∀ t : Fin T, active t = true → f2LinearComb (M t) (u + w) = 0 := by
    intro t ht
    rw [f2LinearComb_add, hchoose.2 t ht, hrhs t ht, f2AddSelf]
  have hv0 : u + w = 0 := hker (u + w) hv_known hv_rows
  calc
    u = (u + w) + w := (f2VecAddCancelRight u w).symm
    _ = 0 + w := by rw [hv0]
    _ = w := zero_add w

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  revert x; decide

private lemma card_row_orth_twice {m : ℕ} {v : Fin m → ZMod 2} (hv : v ≠ 0) :
    2 * (Finset.univ.filter fun r : Fin m → ZMod 2 ↦ f2LinearComb r v = 0).card =
      Fintype.card (Fin m → ZMod 2) := by
  have hex : ∃ i₀ : Fin m, v i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hv (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hvi₀ : v i₀ = 1 := zmod2_eq_one_of_ne_zero hi₀
  let S0 := Finset.univ.filter fun r : Fin m → ZMod 2 ↦ f2LinearComb r v = 0
  let S1 := Finset.univ.filter fun r : Fin m → ZMod 2 ↦ ¬(f2LinearComb r v = 0)
  have hsum : S0.card + S1.card = Fintype.card (Fin m → ZMod 2) := by
    rw [← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not _
  let flip : (Fin m → ZMod 2) → (Fin m → ZMod 2) := fun r ↦ Function.update r i₀ (r i₀ + 1)
  have hflip_comb (r : Fin m → ZMod 2) : f2LinearComb (flip r) v = f2LinearComb r v + 1 := by
    have hadd : flip r = r + Function.update (0 : Fin m → ZMod 2) i₀ 1 := by
      ext j; by_cases hj : j = i₀
      · subst hj; simp [flip]
      · simp [flip, hj]
    rw [hadd, f2LinearComb_add_left]
    congr 1
    rw [f2LinearComb_def, Finset.sum_eq_single i₀]
    · simp [hvi₀]
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hbij : S0.card = S1.card := by
    refine Finset.card_bij (fun r _ ↦ flip r) ?_ ?_ ?_
    · intro r hr
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [hflip_comb, hr, zero_add]
      decide
    · intro r₁ _ r₂ _ heq
      ext j
      have hj := congrFun heq j
      by_cases hji : j = i₀
      · subst hji
        simp only [flip, Function.update_self] at hj
        exact add_right_cancel hj
      · simpa [flip, hji] using hj
    · intro r hr
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨flip r, ?_, ?_⟩
      · simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hflip_comb, zmod2_eq_one_of_ne_zero hr]; decide
      · ext j; by_cases hj : j = i₀
        · subst hj; simp [flip]
        · simp [flip, hj]
  change 2 * S0.card = Fintype.card (Fin m → ZMod 2)
  omega

private lemma card_matrix_annihilator_mul {T m : ℕ} (active : Fin T → Bool)
    {v : Fin m → ZMod 2} (hv : v ≠ 0) :
    2 ^ (cachedBitCount active) *
      (Finset.univ.filter fun M : Fin T → Fin m → ZMod 2 ↦
        ∀ t : Fin T, active t = true → f2LinearComb (M t) v = 0).card =
      Fintype.card (Fin T → Fin m → ZMod 2) := by
  let rowSet : Fin T → Finset (Fin m → ZMod 2) := fun t ↦
    Finset.univ.filter fun r ↦ active t = true → f2LinearComb r v = 0
  have hpi : (Finset.univ.filter fun M : Fin T → Fin m → ZMod 2 ↦
      ∀ t : Fin T, active t = true → f2LinearComb (M t) v = 0) =
      Fintype.piFinset rowSet := by
    ext M; simp [rowSet, Fintype.mem_piFinset]
  rw [hpi, Fintype.card_piFinset]
  have hfactor (t : Fin T) :
      (if active t = true then 2 else 1) * (rowSet t).card = Fintype.card (Fin m → ZMod 2) := by
    cases hb : active t with
    | false => simp [rowSet, hb]
    | true => simpa [rowSet, hb] using card_row_orth_twice hv
  have hpow : 2 ^ (cachedBitCount active) =
      ∏ t : Fin T, (if active t = true then 2 else 1) := by
    simp [cachedBitCount_def, Finset.prod_ite]
  rw [hpow, ← Finset.prod_mul_distrib]
  simp_rw [hfactor, Fintype.card_pi]

private lemma card_restricted_vectors {m : ℕ} (known : Fin m → Bool) :
    (Finset.univ.filter fun v : Fin m → ZMod 2 ↦ cachedMsg known v = 0).card =
      2 ^ (uncachedBitCount known) := by
  let coordSet : Fin m → Finset (ZMod 2) := fun i ↦
    if known i = true then {0} else Finset.univ
  have hpi : (Finset.univ.filter fun v : Fin m → ZMod 2 ↦ cachedMsg known v = 0) =
      Fintype.piFinset coordSet := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, coordSet]
    refine ⟨fun hv i ↦ ?_, fun hv ↦ ?_⟩
    · have hvi := congrFun hv i
      cases hk : known i with
      | false => simp
      | true =>
        simp only [cachedMsg_apply, hk, erasureSymbol_true, Pi.zero_apply] at hvi
        simp [hvi]
    · ext i
      have hvi := hv i
      cases hk : known i with
      | false => simp [hk]
      | true =>
        simp only [hk, ↓reduceIte, Finset.mem_singleton] at hvi
        simp [hk, hvi]
  rw [hpi, Fintype.card_piFinset]
  have hcard (i : Fin m) : (coordSet i).card = if known i = false then 2 else 1 := by
    cases hk : known i <;> simp [coordSet, hk]
  simp_rw [hcard]
  simp [uncachedBitCount_def, Finset.prod_ite]

/-- **Random $\mathbb{F}_2$ linear code kernel union bound**: for a uniformly random generator
matrix `M : Fin T → Fin m → ZMod 2`, the fraction of matrices failing
`f2HasTrivialRestrictedKernel active M known` is at most
$2^{\mathrm{uncachedBitCount}(\mathrm{known})} \cdot
(1 / 2)^{\mathrm{cachedBitCount}(\mathrm{active})}$, and hence at most $(1 / 2)^d$ whenever
$\mathrm{uncachedBitCount}(\mathrm{known}) + d \le \mathrm{cachedBitCount}(\mathrm{active})$. -/
theorem f2_random_matrix_kernel_failure_prob_le {T m : ℕ} (active : Fin T → Bool)
    (known : Fin m → Bool) :
    (Fintype.card (Fin T → Fin m → ZMod 2) : ℝ)⁻¹ *
      ((Finset.univ.filter fun M : Fin T → Fin m → ZMod 2 ↦
        ¬f2HasTrivialRestrictedKernel active M known).card : ℝ) ≤
      (2 : ℝ) ^ (uncachedBitCount known) * ((1 / 2 : ℝ) ^ (cachedBitCount active)) := by
  let V := Finset.univ.filter fun v : Fin m → ZMod 2 ↦ cachedMsg known v = 0 ∧ v ≠ 0
  let B : (Fin m → ZMod 2) → Finset (Fin T → Fin m → ZMod 2) := fun v ↦
    Finset.univ.filter fun M ↦ ∀ t : Fin T, active t = true → f2LinearComb (M t) v = 0
  have hsub : (Finset.univ.filter fun M : Fin T → Fin m → ZMod 2 ↦
      ¬f2HasTrivialRestrictedKernel active M known) ⊆ V.biUnion B := by
    intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      f2HasTrivialRestrictedKernel_def] at hM
    push Not at hM
    obtain ⟨v, hvk, hvr, hvnz⟩ := hM
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvk, hvnz⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvr⟩⟩
  have hcard_le : ((Finset.univ.filter fun M : Fin T → Fin m → ZMod 2 ↦
      ¬f2HasTrivialRestrictedKernel active M known).card : ℝ) ≤
      ∑ v ∈ V, ((B v).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hN_pos : (0 : ℝ) < (Fintype.card (Fin T → Fin m → ZMod 2) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hBv (v : Fin m → ZMod 2) (hv : v ∈ V) :
      (Fintype.card (Fin T → Fin m → ZMod 2) : ℝ)⁻¹ * ((B v).card : ℝ) =
        (1 / 2 : ℝ) ^ (cachedBitCount active) := by
    have hvnz : v ≠ 0 := (Finset.mem_filter.mp hv).2.2
    have hmul : ((2 : ℝ) ^ (cachedBitCount active)) * ((B v).card : ℝ) =
        (Fintype.card (Fin T → Fin m → ZMod 2) : ℝ) := by
      exact_mod_cast card_matrix_annihilator_mul active hvnz
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (cachedBitCount active) := by positivity
    rw [inv_mul_eq_div, div_eq_iff hN_pos.ne', ← hmul, one_div, inv_pow,
      inv_mul_cancel_left₀ h2pos.ne']
  have hV_le : V.card ≤ 2 ^ (uncachedBitCount known) := by
    rw [← card_restricted_vectors known]
    exact Finset.card_le_card fun v hv ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩
  calc
    (Fintype.card (Fin T → Fin m → ZMod 2) : ℝ)⁻¹ *
        ((Finset.univ.filter fun M : Fin T → Fin m → ZMod 2 ↦
          ¬f2HasTrivialRestrictedKernel active M known).card : ℝ) ≤
        (Fintype.card (Fin T → Fin m → ZMod 2) : ℝ)⁻¹ * ∑ v ∈ V, ((B v).card : ℝ) :=
      mul_le_mul_of_nonneg_left hcard_le (inv_nonneg.mpr hN_pos.le)
    _ = ∑ v ∈ V, (Fintype.card (Fin T → Fin m → ZMod 2) : ℝ)⁻¹ * ((B v).card : ℝ) :=
      Finset.mul_sum _ _ _
    _ = ∑ _v ∈ V, (1 / 2 : ℝ) ^ (cachedBitCount active) :=
      Finset.sum_congr rfl fun v hv ↦ hBv v hv
    _ = (V.card : ℝ) * ((1 / 2 : ℝ) ^ (cachedBitCount active)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (uncachedBitCount known) * ((1 / 2 : ℝ) ^ (cachedBitCount active)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast hV_le

theorem f2_random_matrix_kernel_failure_prob_le_pow {T m d : ℕ} (active : Fin T → Bool)
    (known : Fin m → Bool) (hd : uncachedBitCount known + d ≤ cachedBitCount active) :
    (Fintype.card (Fin T → Fin m → ZMod 2) : ℝ)⁻¹ *
      ((Finset.univ.filter fun M : Fin T → Fin m → ZMod 2 ↦
        ¬f2HasTrivialRestrictedKernel active M known).card : ℝ) ≤
      (1 / 2 : ℝ) ^ d := by
  refine (f2_random_matrix_kernel_failure_prob_le active known).trans ?_
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hd
  rw [hr, add_assoc, pow_add (1 / 2 : ℝ) (uncachedBitCount known) (d + r), ← mul_assoc]
  have hcancel : (2 : ℝ) ^ (uncachedBitCount known) * ((1 / 2 : ℝ) ^ (uncachedBitCount known)) =
      1 := by
    rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
  rw [hcancel, one_mul, pow_add]
  have hr1 : (1 / 2 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) d]

end F2LinearCoding

/-! ### 2. Probabilistic-method code selection from typical-event ensemble bounds -/

section ProbabilisticMethod

/-- Finite-set averaging principle: every function `f : Θ → ℝ` on a nonempty finite type attains a
value at most its uniform average. -/
theorem exists_le_univ_avg {Θ : Type*} [Fintype Θ] [Nonempty Θ] (f : Θ → ℝ) :
    ∃ θ : Θ, f θ ≤ (Fintype.card Θ : ℝ)⁻¹ * ∑ θ' : Θ, f θ' := by
  by_contra hall
  push Not at hall
  have hcard_pos : (0 : ℝ) < (Fintype.card Θ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_lt : ∑ _θ : Θ, ((Fintype.card Θ : ℝ)⁻¹ * ∑ θ' : Θ, f θ') < ∑ θ : Θ, f θ :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun θ _ ↦ hall θ
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel_left₀ hcard_pos.ne'] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- **Master probabilistic-method code existence theorem**: if an ensemble `(enc θ, dec θ)` indexed
by a nonempty finite parameter space `Θ` has uniform-`Θ` expected error indicator sum at most
`ε_code` on every `good` channel/cache realization `g` (`0 ≤ ε_code`), and the probability of
`¬good g` under `globalStateCachePMF` is at most `ε_bad`, then there exists a single deterministic
`θ : Θ` whose `rx1AvgErrorProb` and `rx2AvgErrorProb` are both at most `ε_code + 2 * ε_bad`. -/
theorem exists_code_of_typical_ensemble_bound
    {Θ : Type*} [Fintype Θ] [Nonempty Θ] {n m₁ m₂ : ℕ}
    (enc : Θ → DelayedCSITNonBlindEncoder n m₁ m₂)
    (dec : Θ → DelayedCSITBlockDecoder n m₁ m₂)
    (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (good : GlobalStateCache n m₁ m₂ → Prop) [DecidablePred good]
    {ε_code ε_bad : ℝ} (hε_code0 : 0 ≤ ε_code)
    (hcode : ∀ (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂),
      good g →
      (Fintype.card Θ : ℝ)⁻¹ * ∑ θ : Θ,
        (rx1ErrorIndicator (enc θ) (dec θ) w₁ w₂ g +
          rx2ErrorIndicator (enc θ) (dec θ) w₁ w₂ g) ≤ ε_code)
    (hbad : ∑ g : GlobalStateCache n m₁ m₂,
      (if good g then 0 else
        (globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
          hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 g).toReal) ≤ ε_bad) :
    ∃ θ : Θ,
      rx1AvgErrorProb (enc θ) (dec θ) δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ≤
        ε_code + 2 * ε_bad ∧
      rx2AvgErrorProb (enc θ) (dec θ) δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ≤
        ε_code + 2 * ε_bad := by
  let pG := globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  let W := (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2)
  let cW : ℝ := (Fintype.card W : ℝ)⁻¹
  let cΘ : ℝ := (Fintype.card Θ : ℝ)⁻¹
  have hcW_pos : 0 < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcΘ_pos : 0 < (Fintype.card Θ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let f : Θ → ℝ := fun θ ↦
    rx1AvgErrorProb (enc θ) (dec θ) δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 +
      rx2AvgErrorProb (enc θ) (dec θ) δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  obtain ⟨θ₀, hθ₀⟩ := exists_le_univ_avg f
  have hpointwise (w : W) (g : GlobalStateCache n m₁ m₂) :
      cΘ * ∑ θ : Θ, (rx1ErrorIndicator (enc θ) (dec θ) w.1 w.2 g +
        rx2ErrorIndicator (enc θ) (dec θ) w.1 w.2 g) ≤
        if good g then ε_code else 2 := by
    by_cases hg : good g
    · simp only [hg, ↓reduceIte]; exact hcode w.1 w.2 g hg
    · simp only [hg, ↓reduceIte]
      calc
        cΘ * ∑ θ : Θ, (rx1ErrorIndicator (enc θ) (dec θ) w.1 w.2 g +
            rx2ErrorIndicator (enc θ) (dec θ) w.1 w.2 g) ≤
            cΘ * ∑ _θ : Θ, (2 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun θ _ ↦ ?_)
            (inv_nonneg.mpr hcΘ_pos.le)
          linarith [rx1ErrorIndicator_le_one (enc θ) (dec θ) w.1 w.2 g,
            rx2ErrorIndicator_le_one (enc θ) (dec θ) w.1 w.2 g]
        _ = 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            inv_mul_cancel_left₀ hcΘ_pos.ne']
  have hswap : cΘ * ∑ θ : Θ, f θ =
      cW * ∑ w : W, ∑ g : GlobalStateCache n m₁ m₂, (pG g).toReal *
        (cΘ * ∑ θ : Θ, (rx1ErrorIndicator (enc θ) (dec θ) w.1 w.2 g +
          rx2ErrorIndicator (enc θ) (dec θ) w.1 w.2 g)) := by
    dsimp only [f]
    simp_rw [rx1AvgErrorProb_def, rx2AvgErrorProb_def, rx1CondErrorProb_def, rx2CondErrorProb_def,
      ← mul_add, ← Finset.sum_add_distrib, ← mul_add]
    rw [← Finset.mul_sum, mul_left_comm cΘ cW]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun θ _ ↦ by dsimp [pG]; ring
  have hg_bound : ∑ g : GlobalStateCache n m₁ m₂,
      (pG g).toReal * (if good g then ε_code else 2) ≤ ε_code + 2 * ε_bad := by
    calc
      ∑ g : GlobalStateCache n m₁ m₂, (pG g).toReal * (if good g then ε_code else 2) ≤
          ∑ g : GlobalStateCache n m₁ m₂,
            ((pG g).toReal * ε_code +
              2 * (if good g then 0 else (pG g).toReal)) := by
        refine Finset.sum_le_sum fun g _ ↦ ?_
        have hp_nn : 0 ≤ (pG g).toReal := ENNReal.toReal_nonneg
        by_cases hg : good g
        · simp [hg]
        · simp [hg]; nlinarith
      _ = (∑ g : GlobalStateCache n m₁ m₂, (pG g).toReal) * ε_code +
            2 * ∑ g : GlobalStateCache n m₁ m₂, (if good g then 0 else (pG g).toReal) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 1 * ε_code + 2 * ε_bad := by
        rw [pG.sum_toReal_eq_one]
        linarith
      _ = ε_code + 2 * ε_bad := by ring
  have havg_le : cΘ * ∑ θ : Θ, f θ ≤ ε_code + 2 * ε_bad := by
    rw [hswap]
    calc
      cW * ∑ w : W, ∑ g : GlobalStateCache n m₁ m₂, (pG g).toReal *
          (cΘ * ∑ θ : Θ, (rx1ErrorIndicator (enc θ) (dec θ) w.1 w.2 g +
            rx2ErrorIndicator (enc θ) (dec θ) w.1 w.2 g)) ≤
          cW * ∑ _w : W, (ε_code + 2 * ε_bad) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ ?_)
          (inv_nonneg.mpr hcW_pos.le)
        exact (Finset.sum_le_sum fun g _ ↦
          mul_le_mul_of_nonneg_left (hpointwise w g) ENNReal.toReal_nonneg).trans hg_bound
      _ = ε_code + 2 * ε_bad := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcW_pos.ne']
  have hf_le : f θ₀ ≤ ε_code + 2 * ε_bad := hθ₀.trans havg_le
  have h1_nn := rx1AvgErrorProb_nonneg (enc θ₀) (dec θ₀)
    δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  have h2_nn := rx2AvgErrorProb_nonneg (enc θ₀) (dec θ₀)
    δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  exact ⟨θ₀, by dsimp [f] at hf_le; linarith, by dsimp [f] at hf_le; linarith⟩

end ProbabilisticMethod

/-! ### 3. Product-PMF coordinate marginalization -/

section Marginalization

/-- **Coordinate-embedding marginalization for `PMF.pi`**: for any injection `emb : κ ↪ ι` between
finite types and any `p : PMF α`, averaging a function `φ (fun k ↦ s (emb k))` under
`PMF.pi (fun _ : ι ↦ p)` equals averaging `φ u` under `PMF.pi (fun _ : κ ↦ p)`. -/
theorem sum_pmf_pi_const_comp_emb {ι κ α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype α]
    (p : PMF α) (emb : κ ↪ ι) (φ : (κ → α) → ℝ) :
    ∑ s : ι → α, (PMF.pi (fun _ : ι ↦ p) s).toReal * φ (fun k ↦ s (emb k)) =
      ∑ u : κ → α, (PMF.pi (fun _ : κ ↦ p) u).toReal * φ u := by
  classical
  let P : ι → Prop := fun i ↦ ∃ k : κ, emb k = i
  let eRange : κ ≃ {i : ι // P i} :=
    { toFun := fun k ↦ ⟨emb k, k, rfl⟩
      invFun := fun x ↦ Classical.choose x.2
      left_inv := fun k ↦ emb.injective (Classical.choose_spec (⟨k, rfl⟩ : P (emb k)))
      right_inv := fun x ↦ Subtype.ext (Classical.choose_spec x.2) }
  let eSplit : (ι → α) ≃ ({i : ι // P i} → α) × ({i : ι // ¬P i} → α) :=
    Equiv.piEquivPiSubtypeProd P (fun _ ↦ α)
  let eTotal : (ι → α) ≃ (κ → α) × ({i : ι // ¬P i} → α) :=
    eSplit.trans (Equiv.prodCongr (Equiv.piCongrLeft' (fun _ ↦ α) eRange).symm (Equiv.refl _))
  have hproj (s : ι → α) : (fun k ↦ s (emb k)) = (eTotal s).1 := by
    ext k; simp [eTotal, eSplit, eRange]
  have hprod_split (s : ι → α) :
      (PMF.pi (fun _ : ι ↦ p) s).toReal =
        (PMF.pi (fun _ : κ ↦ p) (eTotal s).1).toReal *
          ∏ j : {i : ι // ¬P i}, (p ((eTotal s).2 j)).toReal := by
    rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
      ← Fintype.prod_subtype_mul_prod_subtype P (fun i ↦ (p (s i)).toReal)]
    congr 1
    rw [← hproj s]
    exact (eRange.prod_comp (fun x : {i : ι // P i} ↦ (p (s x.1)).toReal)).symm
  simp_rw [hproj, hprod_split]
  rw [← eTotal.symm.sum_comp]
  simp_rw [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have htail : ∑ v : {i : ι // ¬P i} → α, ∏ j : {i : ι // ¬P i}, (p (v j)).toReal = 1 := by
    rw [← Fintype.prod_sum (fun (_ : {i : ι // ¬P i}) (a : α) ↦ (p a).toReal)]
    simp_rw [p.sum_toReal_eq_one, Finset.prod_const_one]
  calc
    ∑ v : {i : ι // ¬P i} → α,
        ((PMF.pi (fun _ : κ ↦ p) u).toReal * ∏ j : {i : ι // ¬P i}, (p (v j)).toReal) * φ u =
        (PMF.pi (fun _ : κ ↦ p) u).toReal * φ u *
          ∑ v : {i : ι // ¬P i} → α, ∏ j : {i : ι // ¬P i}, (p (v j)).toReal := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    _ = (PMF.pi (fun _ : κ ↦ p) u).toReal * φ u := by rw [htail, mul_one]

/-- Coordinate-embedding marginalization for uniform averages on `ι → ZMod 2`. -/
theorem sum_uniform_zmod2_comp_emb {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (emb : κ ↪ ι) (φ : (κ → ZMod 2) → ℝ) :
    (Fintype.card (ι → ZMod 2) : ℝ)⁻¹ * ∑ w : ι → ZMod 2, φ (fun k ↦ w (emb k)) =
      (Fintype.card (κ → ZMod 2) : ℝ)⁻¹ * ∑ u : κ → ZMod 2, φ u := by
  let p : PMF (ZMod 2) := PMF.uniformFintype (ZMod 2)
  have hp_val (x : ZMod 2) : (p x).toReal = (2 : ℝ)⁻¹ := by
    simp [p, PMF.uniformFintype_apply]
  have hp_pi_ι (w : ι → ZMod 2) :
      (PMF.pi (fun _ : ι ↦ p) w).toReal = (Fintype.card (ι → ZMod 2) : ℝ)⁻¹ := by
    rw [PMF.pi_apply, ENNReal.toReal_prod]
    simp_rw [hp_val]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Nat.cast_pow, Nat.cast_ofNat, inv_pow]
  have hp_pi_κ (u : κ → ZMod 2) :
      (PMF.pi (fun _ : κ ↦ p) u).toReal = (Fintype.card (κ → ZMod 2) : ℝ)⁻¹ := by
    rw [PMF.pi_apply, ENNReal.toReal_prod]
    simp_rw [hp_val]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Nat.cast_pow, Nat.cast_ofNat, inv_pow]
  calc
    (Fintype.card (ι → ZMod 2) : ℝ)⁻¹ * ∑ w : ι → ZMod 2, φ (fun k ↦ w (emb k))
      = ∑ w : ι → ZMod 2, (PMF.pi (fun _ : ι ↦ p) w).toReal * φ (fun k ↦ w (emb k)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ ↦ by rw [hp_pi_ι w]
    _ = ∑ u : κ → ZMod 2, (PMF.pi (fun _ : κ ↦ p) u).toReal * φ u :=
        sum_pmf_pi_const_comp_emb p emb φ
    _ = (Fintype.card (κ → ZMod 2) : ℝ)⁻¹ * ∑ u : κ → ZMod 2, φ u := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ ↦ by rw [hp_pi_κ u]

/-- Single-coordinate marginal expectation for `iidBernoulliPMF`. -/
theorem sum_iidBernoulliPMF_coord {n : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (t : Fin n) (φ : Bool → ℝ) :
    ∑ s : Fin n → Bool, (iidBernoulliPMF n δ hδ0 hδ1 s).toReal * φ (s t) =
      (1 - δ) * φ true + δ * φ false := by
  let emb : Unit ↪ Fin n := ⟨fun _ ↦ t, fun _ _ _ ↦ rfl⟩
  have h : ∑ s : Fin n → Bool,
      (PMF.pi (fun _ ↦ bernoulliBoolPMF δ hδ0 hδ1) s).toReal * φ (s t) =
      ∑ u : Unit → Bool,
        (PMF.pi (fun _ : Unit ↦ bernoulliBoolPMF δ hδ0 hδ1) u).toReal * φ (u ()) :=
    sum_pmf_pi_const_comp_emb (bernoulliBoolPMF δ hδ0 hδ1) emb (fun u ↦ φ (u ()))
  rw [iidBernoulliPMF_def, h]
  let eUnit : (Unit → Bool) ≃ Bool := Equiv.funUnique Unit Bool
  have hval (b : Bool) :
      (PMF.pi (fun _ : Unit ↦ bernoulliBoolPMF δ hδ0 hδ1) (eUnit.symm b)).toReal =
        if b then 1 - δ else δ := by
    rw [PMF.pi_apply, Fintype.prod_unique]
    cases b <;> simp [eUnit] <;> linarith
  rw [← eUnit.symm.sum_comp]
  simp_rw [hval]
  rw [Fintype.sum_bool]
  simp [eUnit]

/-- Pairwise distinct-coordinate expectation for `iidBernoulliPMF`. -/
theorem sum_iidBernoulliPMF_pair {n : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {t₁ t₂ : Fin n} (hne : t₁ ≠ t₂) (φ : Bool → Bool → ℝ) :
    ∑ s : Fin n → Bool, (iidBernoulliPMF n δ hδ0 hδ1 s).toReal * φ (s t₁) (s t₂) =
      ∑ b₁ : Bool, ∑ b₂ : Bool,
        (if b₁ then 1 - δ else δ) * (if b₂ then 1 - δ else δ) * φ b₁ b₂ := by
  let emb : Bool ↪ Fin n :=
    ⟨fun b ↦ if b then t₂ else t₁, fun b₁ b₂ h ↦ by
      cases b₁ <;> cases b₂ <;> simp_all [hne.symm]⟩
  have h : ∑ s : Fin n → Bool,
      (PMF.pi (fun _ ↦ bernoulliBoolPMF δ hδ0 hδ1) s).toReal * φ (s t₁) (s t₂) =
      ∑ u : Bool → Bool,
        (PMF.pi (fun _ : Bool ↦ bernoulliBoolPMF δ hδ0 hδ1) u).toReal * φ (u false) (u true) :=
    sum_pmf_pi_const_comp_emb (bernoulliBoolPMF δ hδ0 hδ1) emb (fun u ↦ φ (u false) (u true))
  rw [iidBernoulliPMF_def, h, ← (Equiv.boolArrowEquivProd Bool).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
  let u : Bool → Bool := (Equiv.boolArrowEquivProd Bool).symm (b₁, b₂)
  have hu_f : u false = b₁ := by simp [u]
  have hu_t : u true = b₂ := by simp [u]
  have hpi : (PMF.pi (fun _ : Bool ↦ bernoulliBoolPMF δ hδ0 hδ1) u).toReal =
      (if b₁ then 1 - δ else δ) * (if b₂ then 1 - δ else δ) := by
    rw [PMF.pi_apply, ENNReal.toReal_prod, Fintype.prod_bool,
      hu_t, hu_f, toReal_bernoulliBoolPMF_apply, toReal_bernoulliBoolPMF_apply, mul_comm]
  change (PMF.pi (fun _ : Bool ↦ bernoulliBoolPMF δ hδ0 hδ1) u).toReal * φ (u false) (u true) = _
  rw [hpi, hu_f, hu_t]

end Marginalization

end Papers.arxiv_2105_00323

end
