module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir N. Potapov, "An Upper Bound on the
   Number of Bent Functions", arXiv:2107.14583 (v1), https://arxiv.org/abs/2107.14583, DOI:
   https://doi.org/10.1109/REDUNDANCY52534.2021.9606445. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14583.Preliminaries
public import Papers.arxiv_2107_14583.DegreeAndRecovery

/-!
# Dual Bent Functions, Rothaus's Degree Bound, and Dual Face Restrictions

This module formalizes the dual bent function construction, Rothaus's algebraic degree bound
$\deg(b) \le n / 2$ for bent functions ($n \ge 4$), the classical degree-based upper bound on the
number of bent functions $N_n$, the lower bound implication of Tokareva's bent-sum decomposition
hypothesis, and the Section 3 bound $T_n = 2^{\sum_{i=0}^{n/2} \binom{n-2}{i}}$ on restrictions of
dual bent functions to an $(n-2)$-dimensional coordinate face $\Gamma$ from Vladimir N. Potapov,
*"An Upper Bound on the Number of Bent Functions"* (`arXiv:2107.14583v1`), under standard Lean
axioms:

1. **Dual bent function $g$ ($W_b = 2^{n/2}(-1)^g$)**:
   Definition of `dualBent`, the sign-factorization formula
   `walshHadamard_eq_two_pow_mul_zmod2Sign_dualBent` and its integer counterpart
   `walshHadamardInt_two_mul_eq`, the Walsh–Hadamard transform of the dual bent function
   `walshHadamard_dualBent`, closure `isBent_dualBent`, involutivity `dualBent_dualBent`, and
   injectivity `dualBent_injOn`.
2. **Coordinate subcube subspaces and Rothaus's algebraic degree bound**:
   The coordinate subcube linear subspace `subcubeSubspace`, the complementary vector `complVec`
   with `dualSubspace (subcubeSubspace y) = subcubeSubspace (complVec y)`, the subcube Walsh sum
   identity `sum_subcubeFace_complVec_walshHadamardInt`, the parity bridge `onesCount` connecting
   `moebiusTransform` to signed subcube sums, Rothaus's algebraic degree theorem
   `algDegree_le_half_of_isBent` ($\deg(b) \le n / 2$ for $n \ge 4$), the $n = 2$ sharpness
   theorem `algDegree_eq_two_of_isBent_fin_two`, and the dual bent degree bound
   `algDegree_dualBent_le_half`.
3. **Bent function counts $N_n$, classical degree bound, Tokareva's conjecture, and dual face
   restrictions**:
   The finset `bentFunctions` and count `numBentFunctions` ($N_n$), the degree-based upper bounds
   `numBentFunctions_le_two_pow_sum_choose`, `numBentFunctions_two_mul_le`, and
   `logb_two_numBentFunctions_two_mul_le`, the conditional lower bounds
   `two_pow_sum_choose_le_sq_numBentFunctions_of_tokareva`,
   `two_pow_half_even_le_sq_numBentFunctions_of_tokareva`, and
   `logb_two_numBentFunctions_two_mul_ge_of_tokareva` from
   `BooleanFunction.TokarevaBentSumConjecture`,
   and the dual face restriction `dualFaceRestriction` with `algDegree_dualFaceRestriction_le_half`,
   `card_image_dualFaceRestriction_bentFunctions_le`, and coset-sum determination on the
   $(n-2)$-dimensional coordinate face `coordFaceSubspace`.

## Main declarations

* `Papers.arxiv_2107_14583.dualBent`: the dual Boolean function $g : F^n \to F$ of $b$ satisfying
  $W_b(y) = 2^{n/2}(-1)^{g(y)}$ when $b$ is bent.
* `Papers.arxiv_2107_14583.walshHadamard_eq_two_pow_mul_zmod2Sign_dualBent`:
  $W_b(y) = 2^{n/2}(-1)^{g(y)}$ for every bent function $b$.
* `Papers.arxiv_2107_14583.isBent_dualBent` and `Papers.arxiv_2107_14583.dualBent_dualBent`:
  the dual of a bent function is bent, and double duality recovers $b$.
* `Papers.arxiv_2107_14583.subcubeSubspace` and `Papers.arxiv_2107_14583.complVec`:
  coordinate subcube linear subspace $\Gamma_y$ and complementary vector $\bar{1} \oplus y$ with
  $\Gamma_y^\perp = \Gamma_{\bar{1} \oplus y}$.
* `Papers.arxiv_2107_14583.sum_subcubeFace_complVec_walshHadamardInt`:
  $\sum_{u \in \Gamma_{\bar{1} \oplus y}} W_f^{\mathbb{Z}}(u) =
  2^{n - \mathrm{wt}(y)} \sum_{x \in \Gamma_y} (-1)^{f(x)}$.
* `Papers.arxiv_2107_14583.algDegree_le_half_of_isBent`: Rothaus's degree bound
  $\deg(b) \le n / 2$ for every bent function $b$ in $n \ge 4$ variables.
* `Papers.arxiv_2107_14583.algDegree_dualBent_le_half`: $\deg(g) \le n / 2$ for the dual bent
  function $g$ of a bent function $b$ in $n \ge 4$ variables.
* `Papers.arxiv_2107_14583.bentFunctions` and `Papers.arxiv_2107_14583.numBentFunctions`:
  the finset of $n$-ary bent functions and its cardinality $N_n$.
* `Papers.arxiv_2107_14583.numBentFunctions_le_two_pow_sum_choose` and
  `Papers.arxiv_2107_14583.logb_two_numBentFunctions_two_mul_le`: classical upper bound
  $N_n \le 2^{\sum_{i=0}^{n/2} \binom{n}{i}}$ and $\log_2 N_{2m} \le 2^{2m-1} + \frac{1}{2}
  \binom{2m}{m}$.
* `Papers.arxiv_2107_14583.two_pow_sum_choose_le_sq_numBentFunctions_of_tokareva` and
  `Papers.arxiv_2107_14583.logb_two_numBentFunctions_two_mul_ge_of_tokareva`: conditional lower
  bounds on $N_n^2$ and $\log_2 N_{2m}$ from `BooleanFunction.TokarevaBentSumConjecture`.
* `Papers.arxiv_2107_14583.dualFaceRestriction` and
  `Papers.arxiv_2107_14583.card_image_dualFaceRestriction_bentFunctions_le`:
  restriction $g' = g|_\Gamma$ of the dual bent function to the $(n-2)$-dimensional coordinate face
  and the upper bound $T_n = 2^{\sum_{i=0}^{n/2} \binom{n-2}{i}}$ on the number of such
  restrictions.

## Source correspondence

* Section 1, lines 115–120: `algDegree_le_half_of_isBent`, `bentFunctions`, `numBentFunctions`,
  `numBentFunctions_le_two_pow_sum_choose`, `numBentFunctions_two_mul_le`,
  `logb_two_numBentFunctions_two_mul_le`.
* Section 1, lines 126–128: `two_pow_sum_choose_le_sq_numBentFunctions_of_tokareva`,
  `two_pow_half_even_le_sq_numBentFunctions_of_tokareva`,
  `logb_two_numBentFunctions_two_mul_ge_of_tokareva` (conditioned on
  `BooleanFunction.TokarevaBentSumConjecture`).
* Section 3, lines 210–219: `dualBent`, `walshHadamard_eq_two_pow_mul_zmod2Sign_dualBent`,
  `isBent_dualBent`, `algDegree_dualBent_le_half`, `dualFaceRestriction`,
  `algDegree_dualFaceRestriction_le_half`, `card_image_dualFaceRestriction_bentFunctions_le`,
  `coordFaceSubspace`, `dualFaceRestriction_eq_iff_forall_sum_coset_dualSubspace_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_14583

open scoped Papers.arxiv_2107_14583

/-! ### Section 3: Dual Bent Function $g$ ($W_b = 2^{n/2}(-1)^g$) -/

private theorem zmod2_eq_zero_or_one' (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod2_add_self' (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private theorem two_rpow_half_pos (n : ℕ) : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2) := by
  positivity

private theorem two_rpow_half_ne_zero (n : ℕ) : (2 : ℝ) ^ ((n : ℝ) / 2) ≠ 0 :=
  (two_rpow_half_pos n).ne'

private theorem two_rpow_half_mul_self (n : ℕ) :
    (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2) = (2 : ℝ) ^ n := by
  have h2 : (0 : ℝ) ≤ 2 := by positivity
  rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2), add_halves, Real.rpow_natCast]

private theorem two_rpow_two_mul_div_two (m : ℕ) :
    (2 : ℝ) ^ (((2 * m : ℕ) : ℝ) / 2) = (2 : ℝ) ^ m := by
  push_cast
  rw [mul_div_cancel_left₀ (m : ℝ) two_ne_zero, Real.rpow_natCast]

/-- The dual Boolean function $g : F^n \to F$ of $b : F^n \to F$, defined by $g(y) = 1$ if
$W_b(y) < 0$ and $g(y) = 0$ otherwise. When $b$ is bent, $W_b(y) = 2^{n/2}(-1)^{g(y)}$. -/
noncomputable def dualBent {n : ℕ} (b : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) : ZMod 2 :=
  if walshHadamard b y < 0 then 1 else 0

/-- Definitional unfolding of `dualBent`. -/
theorem dualBent_def {n : ℕ} (b : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) :
    dualBent b y = if walshHadamard b y < 0 then 1 else 0 := rfl

/-- `dualBent b y` equals $1$ if and only if $W_b(y) < 0$. -/
@[simp, grind =]
theorem dualBent_eq_one_iff {n : ℕ} (b : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) :
    dualBent b y = 1 ↔ walshHadamard b y < 0 := by
  rw [dualBent_def]; split_ifs with h <;> simp [h]

/-- `dualBent b y` equals $0$ if and only if $0 \le W_b(y)$. -/
@[simp, grind =]
theorem dualBent_eq_zero_iff {n : ℕ} (b : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) :
    dualBent b y = 0 ↔ 0 ≤ walshHadamard b y := by
  rw [dualBent_def]
  split_ifs with h
  · refine ⟨fun h10 ↦ absurd h10 one_ne_zero, fun hge ↦ absurd h (not_lt.mpr hge)⟩
  · exact ⟨fun _ ↦ not_lt.mp h, fun _ ↦ rfl⟩

/-- Sign of `dualBent b y`: $(-1)^{g(y)} = -1$ if $W_b(y) < 0$ and $1$ otherwise. -/
theorem zmod2Sign_dualBent {n : ℕ} (b : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) :
    zmod2Sign (dualBent b y) = if walshHadamard b y < 0 then -1 else 1 := by
  rw [dualBent_def]; split_ifs <;> rfl

/-- For any bent function $b : F^n \to F$, its Walsh–Hadamard transform factors as
$W_b(y) = 2^{n/2}(-1)^{g(y)}$ where $g = \mathrm{dualBent}(b)$. -/
theorem walshHadamard_eq_two_pow_mul_zmod2Sign_dualBent {n : ℕ}
    {b : (Fin n → ZMod 2) → ZMod 2} (hb : IsBent b) (y : Fin n → ZMod 2) :
    walshHadamard b y = (2 : ℝ) ^ ((n : ℝ) / 2) * zmod2Sign (dualBent b y) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2) := two_rpow_half_pos n
  rw [zmod2Sign_dualBent]
  rcases (isBent_iff b).mp hb y with hW | hW
  · have hnot : ¬ walshHadamard b y < 0 := by linarith
    split_ifs; linarith
  · have hlt : walshHadamard b y < 0 := by linarith
    split_ifs; linarith

/-- For a bent function $b$ in even dimension $n = 2m$, the real Walsh–Hadamard transform satisfies
$W_b(y) = 2^m (-1)^{g(y)}$. -/
theorem walshHadamard_two_mul_eq {m : ℕ}
    {b : (Fin (2 * m) → ZMod 2) → ZMod 2} (hb : IsBent b) (y : Fin (2 * m) → ZMod 2) :
    walshHadamard b y = (2 : ℝ) ^ m * zmod2Sign (dualBent b y) := by
  rw [walshHadamard_eq_two_pow_mul_zmod2Sign_dualBent hb y, two_rpow_two_mul_div_two]

/-- For a bent function $b$ in even dimension $n = 2m$, the integer Walsh–Hadamard transform
satisfies $W_b^{\mathbb{Z}}(y) = 2^m (-1)^{g(y)}$. -/
theorem walshHadamardInt_two_mul_eq {m : ℕ}
    {b : (Fin (2 * m) → ZMod 2) → ZMod 2} (hb : IsBent b) (y : Fin (2 * m) → ZMod 2) :
    walshHadamardInt b y = (2 : ℤ) ^ m * zmod2SignInt (dualBent b y) := by
  have hreal : ((walshHadamardInt b y : ℤ) : ℝ) =
      (((2 : ℤ) ^ m * zmod2SignInt (dualBent b y) : ℤ) : ℝ) := by
    rw [cast_walshHadamardInt, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, cast_zmod2SignInt]
    exact walshHadamard_two_mul_eq hb y
  exact_mod_cast hreal

/-- For any bent function $b : F^n \to F$, the integer Walsh–Hadamard transform satisfies
$W_b^{\mathbb{Z}}(y) = 2^{n / 2} (-1)^{g(y)}$. -/
theorem walshHadamardInt_eq_two_pow_half_mul_zmod2SignInt_dualBent {n : ℕ}
    {b : (Fin n → ZMod 2) → ZMod 2} (hb : IsBent b) (y : Fin n → ZMod 2) :
    walshHadamardInt b y = (2 : ℤ) ^ (n / 2) * zmod2SignInt (dualBent b y) := by
  rcases (even_of_isBent hb).exists_two_nsmul with ⟨m, hm⟩
  rw [smul_eq_mul] at hm
  have hpow : (2 : ℝ) ^ ((n : ℝ) / 2) = (2 : ℝ) ^ (n / 2) := by
    subst hm; rw [two_rpow_two_mul_div_two, Nat.mul_div_right m (by omega)]
  have hreal : ((walshHadamardInt b y : ℤ) : ℝ) =
      (((2 : ℤ) ^ (n / 2) * zmod2SignInt (dualBent b y) : ℤ) : ℝ) := by
    rw [cast_walshHadamardInt, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, cast_zmod2SignInt,
      walshHadamard_eq_two_pow_mul_zmod2Sign_dualBent hb y, hpow]
  exact_mod_cast hreal

/-- The Walsh–Hadamard transform of the dual bent function $g = \mathrm{dualBent}(b)$ satisfies
$W_g(x) = 2^{n/2}(-1)^{b(x)}$ for every bent function $b : F^n \to F$. -/
theorem walshHadamard_dualBent {n : ℕ} {b : (Fin n → ZMod 2) → ZMod 2}
    (hb : IsBent b) (x : Fin n → ZMod 2) :
    walshHadamard (dualBent b) x = (2 : ℝ) ^ ((n : ℝ) / 2) * zmod2Sign (b x) := by
  have hinv := fourierTransform_fourierTransform (fun z ↦ zmod2Sign (b z)) x
  change fourierTransform (walshHadamard b) x = (2 : ℝ) ^ n * zmod2Sign (b x) at hinv
  have hW : walshHadamard b =
      fun y ↦ (2 : ℝ) ^ ((n : ℝ) / 2) * zmod2Sign (dualBent b y) := by
    ext y; exact walshHadamard_eq_two_pow_mul_zmod2Sign_dualBent hb y
  rw [hW, fourierTransform_smul, ← walshHadamard_def, ← two_rpow_half_mul_self n,
    mul_assoc] at hinv
  exact mul_left_cancel₀ (two_rpow_half_ne_zero n) hinv

/-- If $b : F^n \to F$ is a bent function, then its dual Boolean function $g = \mathrm{dualBent}(b)$
is also a bent function. -/
theorem isBent_dualBent {n : ℕ} {b : (Fin n → ZMod 2) → ZMod 2}
    (hb : IsBent b) : IsBent (dualBent b) := by
  rw [isBent_iff]
  intro x
  rw [walshHadamard_dualBent hb x]
  rcases zmod2_eq_zero_or_one' (b x) with h0 | h1
  · left; rw [h0, zmod2Sign_zero, mul_one]
  · right; rw [h1, zmod2Sign_one, mul_neg, mul_one]

/-- Double duality for bent functions: taking `dualBent` twice on a bent function $b$ recovers
$b$. -/
theorem dualBent_dualBent {n : ℕ} {b : (Fin n → ZMod 2) → ZMod 2}
    (hb : IsBent b) : dualBent (dualBent b) = b := by
  ext x
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2) := two_rpow_half_pos n
  rw [dualBent_def, walshHadamard_dualBent hb x]
  rcases zmod2_eq_zero_or_one' (b x) with h0 | h1
  · rw [h0, zmod2Sign_zero, mul_one]; split_ifs with hlt <;> [linarith; rfl]
  · rw [h1, zmod2Sign_one, mul_neg, mul_one]; split_ifs with hlt <;> [rfl; linarith]

/-- The dual bent map `dualBent` is injective on the set of $n$-ary bent functions. -/
theorem dualBent_injOn {n : ℕ} : Set.InjOn (dualBent (n := n)) {b | IsBent b} := by
  intro b₁ hb₁ b₂ hb₂ h
  rw [← dualBent_dualBent hb₁, ← dualBent_dualBent hb₂, h]

/-- Two bent functions $b_1, b_2 : F^n \to F$ have the same Walsh–Hadamard transform on a subset
$S \subseteq F^n$ if and only if their dual bent functions agree on $S$. -/
theorem walshHadamard_eqOn_iff_dualBent_eqOn {n : ℕ}
    {b₁ b₂ : (Fin n → ZMod 2) → ZMod 2} (hb₁ : IsBent b₁) (hb₂ : IsBent b₂)
    (S : Set (Fin n → ZMod 2)) :
    (∀ y ∈ S, walshHadamard b₁ y = walshHadamard b₂ y) ↔
      ∀ y ∈ S, dualBent b₁ y = dualBent b₂ y := by
  refine forall₂_congr fun y _ ↦ ⟨fun hW ↦ by rw [dualBent_def, dualBent_def, hW], fun hdual ↦ ?_⟩
  rw [walshHadamard_eq_two_pow_mul_zmod2Sign_dualBent hb₁ y,
    walshHadamard_eq_two_pow_mul_zmod2Sign_dualBent hb₂ y, hdual]

/-- For bent functions $b_1, b_2 : F^n \to F$ and a linear subspace $\Gamma \subseteq F^n$, the
dual bent functions $\mathrm{dualBent}(b_1)$ and $\mathrm{dualBent}(b_2)$ agree on $\Gamma$ if and
only if the signed coset sums $\sum_{x \in z \oplus \Gamma^\perp} (-1)^{b_1(x)}$ and
$\sum_{x \in z \oplus \Gamma^\perp} (-1)^{b_2(x)}$ agree for all $z \in F^n$. -/
theorem dualBent_eqOn_subspace_iff_forall_sum_coset_dualSubspace_eq {n : ℕ}
    (Γ : Submodule (ZMod 2) (Fin n → ZMod 2))
    {b₁ b₂ : (Fin n → ZMod 2) → ZMod 2} (hb₁ : IsBent b₁) (hb₂ : IsBent b₂) :
    (∀ y ∈ Γ, dualBent b₁ y = dualBent b₂ y) ↔
      ∀ z : Fin n → ZMod 2,
        (∑ u : Fin n → ZMod 2 with u ∈ dualSubspace Γ, zmod2Sign (b₁ (z + u))) =
          ∑ u : Fin n → ZMod 2 with u ∈ dualSubspace Γ, zmod2Sign (b₂ (z + u)) := by
  rw [← walshHadamard_eqOn_iff_forall_sum_coset_dualSubspace_eq]
  exact (walshHadamard_eqOn_iff_dualBent_eqOn hb₁ hb₂ (Γ : Set (Fin n → ZMod 2))).symm

/-! ### Coordinate Subcube Subspaces, Complementary Subcubes, and Rothaus's Degree Bound -/

/-- The coordinate subcube face $\Gamma_y$ viewed as a linear subspace of
$(\mathbb{Z}/2\mathbb{Z})^n$. -/
def subcubeSubspace {n : ℕ} (y : Fin n → ZMod 2) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {x : Fin n → ZMod 2 | ∀ i : Fin n, x i ≠ 0 → y i ≠ 0}
  zero_mem' i hi := absurd rfl hi
  add_mem' {x₁ x₂} hx₁ hx₂ i hi := by
    by_cases h1 : x₁ i = 0
    · exact hx₂ i fun h2 ↦ hi (by simp [h1, h2])
    · exact hx₁ i h1
  smul_mem' c {x} hx i hi := hx i fun h0 ↦ hi (by simp [h0])

/-- Membership in `subcubeSubspace y` is equivalent to membership in `subcubeFace y`. -/
@[simp, grind =]
theorem mem_subcubeSubspace_iff {n : ℕ} {x y : Fin n → ZMod 2} :
    x ∈ subcubeSubspace y ↔ x ∈ subcubeFace y := by
  rw [mem_subcubeFace_iff]; rfl

/-- Filtering `Finset.univ` by membership in `subcubeSubspace y` yields `subcubeFace y`. -/
theorem filter_mem_subcubeSubspace {n : ℕ} (y : Fin n → ZMod 2) :
    Finset.univ.filter (· ∈ subcubeSubspace y) = subcubeFace y := by
  ext x; simp

/-- The cardinality of `subcubeSubspace y` is $2^{\mathrm{wt}(y)}$. -/
theorem card_subcubeSubspace {n : ℕ} (y : Fin n → ZMod 2) :
    Fintype.card (subcubeSubspace y) = 2 ^ hammingWeight y := by
  rw [Fintype.card_subtype, filter_mem_subcubeSubspace, card_subcubeFace, hammingWeight_def]

/-- The dimension of `subcubeSubspace y` over $\mathbb{Z}/2\mathbb{Z}$ equals $\mathrm{wt}(y)$. -/
theorem finrank_subcubeSubspace {n : ℕ} (y : Fin n → ZMod 2) :
    Module.finrank (ZMod 2) (subcubeSubspace y) = hammingWeight y := by
  have hcard := card_subspace_eq_two_pow_finrank (subcubeSubspace y)
  rw [card_subcubeSubspace] at hcard
  exact Nat.pow_right_injective (by decide : 1 < 2) hcard.symm

/-- The complementary vector $\bar{1} \oplus y$ of $y \in F^n$, obtained by flipping every
coordinate of $y$. -/
def complVec {n : ℕ} (y : Fin n → ZMod 2) : Fin n → ZMod 2 := fun i ↦ 1 + y i

/-- Definitional unfolding of `complVec`. -/
theorem complVec_def {n : ℕ} (y : Fin n → ZMod 2) : complVec y = fun i ↦ 1 + y i := rfl

/-- Coordinate evaluation of `complVec`. -/
@[simp, grind =]
theorem complVec_apply {n : ℕ} (y : Fin n → ZMod 2) (i : Fin n) : complVec y i = 1 + y i := rfl

/-- `complVec` is an involution on $F^n$. -/
@[simp, grind =]
theorem complVec_complVec {n : ℕ} (y : Fin n → ZMod 2) : complVec (complVec y) = y := by
  ext i; rw [complVec_apply, complVec_apply, ← add_assoc, zmod2_add_self', zero_add]

private theorem complVec_ne_zero_iff {n : ℕ} (y : Fin n → ZMod 2) (i : Fin n) :
    complVec y i ≠ 0 ↔ y i = 0 := by
  rw [complVec_apply]
  rcases zmod2_eq_zero_or_one' (y i) with h0 | h1 <;> [simp [h0]; simp [h1, zmod2_add_self']]

private theorem complVec_eq_zero_iff {n : ℕ} (y : Fin n → ZMod 2) (i : Fin n) :
    complVec y i = 0 ↔ y i ≠ 0 := by
  rw [complVec_apply]
  rcases zmod2_eq_zero_or_one' (y i) with h0 | h1 <;> [simp [h0]; simp [h1, zmod2_add_self']]

/-- The support of `complVec y` is the complement of the support of $y$. -/
@[simp]
theorem vecSupport_complVec {n : ℕ} (y : Fin n → ZMod 2) :
    vecSupport (complVec y) = (vecSupport y)ᶜ := by
  ext i
  rw [Finset.mem_compl, mem_vecSupport_iff, mem_vecSupport_iff, complVec_ne_zero_iff, not_not]

/-- The Hamming weights of `complVec y` and $y$ sum to $n$. -/
theorem hammingWeight_complVec_add_hammingWeight {n : ℕ} (y : Fin n → ZMod 2) :
    hammingWeight (complVec y) + hammingWeight y = n := by
  rw [hammingWeight_def, hammingWeight_def, vecSupport_complVec,
    Finset.card_compl_add_card, Fintype.card_fin]

/-- The Hamming weight of `complVec y` is $n - \mathrm{wt}(y)$. -/
@[simp, grind =]
theorem hammingWeight_complVec {n : ℕ} (y : Fin n → ZMod 2) :
    hammingWeight (complVec y) = n - hammingWeight y := by
  have h := hammingWeight_complVec_add_hammingWeight y; omega

/-- The orthogonal dual of the coordinate subcube subspace $\Gamma_y$ is the complementary
coordinate subcube subspace $\Gamma_{\bar{1} \oplus y}$. -/
@[simp]
theorem dualSubspace_subcubeSubspace {n : ℕ} (y : Fin n → ZMod 2) :
    dualSubspace (subcubeSubspace y) = subcubeSubspace (complVec y) := by
  ext u
  rw [mem_dualSubspace, mem_subcubeSubspace_iff, mem_subcubeFace_iff]
  constructor
  · intro h i hui
    rw [complVec_ne_zero_iff]
    by_contra hyi
    have hsingle : (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) ∈ subcubeSubspace y := by
      rw [mem_subcubeSubspace_iff, mem_subcubeFace_iff]
      intro j hj
      by_cases hij : j = i
      · subst hij; exact hyi
      · simp [Pi.single_eq_of_ne hij] at hj
    have hdot := h (Pi.single i 1) hsingle
    rw [single_dotProduct, one_mul] at hdot
    exact hui hdot
  · intro hu x hx
    rw [mem_subcubeSubspace_iff, mem_subcubeFace_iff] at hx
    rw [dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hxi : x i = 0
    · rw [hxi, zero_mul]
    · have hyi : y i ≠ 0 := hx i hxi
      have hc0 : complVec y i = 0 := (complVec_eq_zero_iff y i).mpr hyi
      have hui : u i = 0 := by
        by_contra hune
        exact hu i hune hc0
      rw [hui, mul_zero]

/-- The orthogonal dual of the complementary subcube subspace $\Gamma_{\bar{1} \oplus y}$ is
$\Gamma_y$. -/
theorem dualSubspace_subcubeSubspace_complVec {n : ℕ} (y : Fin n → ZMod 2) :
    dualSubspace (subcubeSubspace (complVec y)) = subcubeSubspace y := by
  rw [dualSubspace_subcubeSubspace, complVec_complVec]

/-- Character sum over the complementary subcube face $\Gamma_{\bar{1} \oplus y}$:
$\sum_{u \in \Gamma_{\bar{1} \oplus y}} \phi_x(u) = 2^{n - \mathrm{wt}(y)}$ if $x \in \Gamma_y$ and
$0$ otherwise. -/
theorem sum_subcubeFace_complVec_hypercubeChar {n : ℕ}
    (x y : Fin n → ZMod 2) :
    (∑ u ∈ subcubeFace (complVec y), hypercubeChar x u) =
      if x ∈ subcubeFace y then (2 : ℝ) ^ (n - hammingWeight y) else 0 := by
  have h := sum_subspace_hypercubeChar (subcubeSubspace (complVec y)) x
  rw [filter_mem_subcubeSubspace, dualSubspace_subcubeSubspace_complVec,
    card_subcubeSubspace, hammingWeight_complVec, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [h]
  by_cases hx : x ∈ subcubeFace y <;> simp [hx]

/-- Real subcube Walsh–Hadamard sum identity:
$\sum_{u \in \Gamma_{\bar{1} \oplus y}} W_f(u) =
2^{n - \mathrm{wt}(y)} \sum_{x \in \Gamma_y} (-1)^{f(x)}$. -/
theorem sum_subcubeFace_complVec_walshHadamard {n : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) :
    (∑ u ∈ subcubeFace (complVec y), walshHadamard f u) =
      (2 : ℝ) ^ (n - hammingWeight y) * ∑ x ∈ subcubeFace y, zmod2Sign (f x) := by
  simp only [walshHadamard_def, fourierTransform_def]
  rw [Finset.sum_comm]
  calc
    (∑ x : Fin n → ZMod 2,
        ∑ u ∈ subcubeFace (complVec y), zmod2Sign (f x) * hypercubeChar u x)
      = ∑ x : Fin n → ZMod 2,
          zmod2Sign (f x) * (∑ u ∈ subcubeFace (complVec y), hypercubeChar x u) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ ↦ by rw [hypercubeChar_comm u x]
    _ = ∑ x : Fin n → ZMod 2,
          zmod2Sign (f x) *
            (if x ∈ subcubeFace y then (2 : ℝ) ^ (n - hammingWeight y) else 0) := by
        simp_rw [sum_subcubeFace_complVec_hypercubeChar]
    _ = (2 : ℝ) ^ (n - hammingWeight y) * ∑ x ∈ subcubeFace y, zmod2Sign (f x) := by
        simp_rw [mul_ite, mul_zero, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum, mul_comm]

/-- Integer subcube Walsh–Hadamard sum identity:
$\sum_{u \in \Gamma_{\bar{1} \oplus y}} W_f^{\mathbb{Z}}(u) =
2^{n - \mathrm{wt}(y)} \sum_{x \in \Gamma_y} (-1)^{f(x)}$. -/
theorem sum_subcubeFace_complVec_walshHadamardInt {n : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) :
    (∑ u ∈ subcubeFace (complVec y), walshHadamardInt f u) =
      (2 : ℤ) ^ (n - hammingWeight y) * ∑ x ∈ subcubeFace y, zmod2SignInt (f x) := by
  have hreal :
      (((∑ u ∈ subcubeFace (complVec y), walshHadamardInt f u : ℤ) : ℝ)) =
        ((((2 : ℤ) ^ (n - hammingWeight y) *
          ∑ x ∈ subcubeFace y, zmod2SignInt (f x) : ℤ) : ℝ)) := by
    push_cast
    simp_rw [cast_walshHadamardInt, cast_zmod2SignInt]
    exact sum_subcubeFace_complVec_walshHadamard f y
  exact_mod_cast hreal

/-- The number of vectors $x \in S$ where a Boolean function $f : F^n \to F$ takes the value $1$. -/
def onesCount {n : ℕ} (S : Finset (Fin n → ZMod 2))
    (f : (Fin n → ZMod 2) → ZMod 2) : ℕ :=
  (S.filter fun x ↦ f x = 1).card

/-- Definitional unfolding of `onesCount`. -/
theorem onesCount_def {n : ℕ} (S : Finset (Fin n → ZMod 2))
    (f : (Fin n → ZMod 2) → ZMod 2) :
    onesCount S f = (S.filter fun x ↦ f x = 1).card := rfl

/-- `onesCount S f` is at most `S.card`. -/
theorem onesCount_le_card {n : ℕ} (S : Finset (Fin n → ZMod 2))
    (f : (Fin n → ZMod 2) → ZMod 2) :
    onesCount S f ≤ S.card :=
  Finset.card_filter_le S _

/-- Modulo-2 sum of a Boolean function $f$ over a finset $S$ equals the cast of `onesCount S f` to
`ZMod 2`. -/
theorem sum_zmod2_eq_cast_onesCount {n : ℕ} (S : Finset (Fin n → ZMod 2))
    (f : (Fin n → ZMod 2) → ZMod 2) :
    (∑ x ∈ S, f x) = (onesCount S f : ZMod 2) := by
  rw [onesCount_def, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases zmod2_eq_zero_or_one' (f x) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The Möbius transform $M[f](y)$ equals the parity of `onesCount (subcubeFace y) f` in
`ZMod 2`. -/
theorem moebiusTransform_eq_cast_onesCount {n : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) :
    moebiusTransform f y = (onesCount (subcubeFace y) f : ZMod 2) :=
  sum_zmod2_eq_cast_onesCount (subcubeFace y) f

/-- Signed integer sum of $(-1)^{f(x)}$ over a finset $S$ in terms of `S.card` and
`onesCount S f`. -/
theorem sum_zmod2SignInt_eq_card_sub_two_mul_onesCount {n : ℕ}
    (S : Finset (Fin n → ZMod 2)) (f : (Fin n → ZMod 2) → ZMod 2) :
    (∑ x ∈ S, zmod2SignInt (f x)) = (S.card : ℤ) - 2 * (onesCount S f : ℤ) := by
  have hpoint : ∀ x : Fin n → ZMod 2,
      zmod2SignInt (f x) = 1 - 2 * (if f x = 1 then (1 : ℤ) else 0) := by
    intro x
    rcases zmod2_eq_zero_or_one' (f x) with h0 | h1
    · rw [h0]; rfl
    · rw [h1]; rfl
  simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, onesCount_def, Finset.card_filter]
  push_cast
  rfl

/-- Signed integer sum of $(-1)^{f(x)}$ over the subcube face $\Gamma_y$:
$\sum_{x \in \Gamma_y} (-1)^{f(x)} = 2^{\mathrm{wt}(y)} - 2\,\mathrm{onesCount}(\Gamma_y, f)$. -/
theorem sum_subcubeFace_zmod2SignInt {n : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) :
    (∑ x ∈ subcubeFace y, zmod2SignInt (f x)) =
      (2 : ℤ) ^ hammingWeight y - 2 * (onesCount (subcubeFace y) f : ℤ) := by
  rw [sum_zmod2SignInt_eq_card_sub_two_mul_onesCount, card_subcubeFace, hammingWeight_def,
    Nat.cast_pow, Nat.cast_ofNat]

/-- **Rothaus's Algebraic Degree Bound**: every bent function $b : F^n \to F$ in $n \ge 4$
variables has algebraic degree at most $n / 2$. -/
theorem algDegree_le_half_of_isBent {n : ℕ} {b : (Fin n → ZMod 2) → ZMod 2}
    (hn : 4 ≤ n) (hb : IsBent b) :
    algDegree b ≤ n / 2 :=
  BooleanFunction.algebraicDegree_le_half_of_isBentFunction hn hb

/-- For $n = 0$, every Boolean function $b : F^0 \to F$ has algebraic degree $0$. -/
@[simp]
theorem algDegree_fin_zero (b : (Fin 0 → ZMod 2) → ZMod 2) :
    algDegree b = 0 :=
  Nat.eq_zero_of_le_zero (algDegree_le_n b)

/-- Sharpness of the $n \ge 4$ hypothesis in Rothaus's degree bound: in dimension $n = 2$, every
bent function $b : F^2 \to F$ has algebraic degree $2 > 2 / 2$. -/
theorem algDegree_eq_two_of_isBent_fin_two {b : (Fin 2 → ZMod 2) → ZMod 2}
    (hb : IsBent b) :
    algDegree b = 2 :=
  BooleanFunction.algebraicDegree_eq_two_of_isBentFunction_fin_two hb

/-- The dual bent function $g = \mathrm{dualBent}(b)$ of any bent function $b : F^n \to F$ in
$n \ge 4$ variables has algebraic degree at most $n / 2$. -/
theorem algDegree_dualBent_le_half {n : ℕ} {b : (Fin n → ZMod 2) → ZMod 2}
    (hn : 4 ≤ n) (hb : IsBent b) :
    algDegree (dualBent b) ≤ n / 2 :=
  algDegree_le_half_of_isBent hn (isBent_dualBent hb)

/-! ### Bent Function Count $N_n$, Classical Upper Bound, Tokareva's Conjecture, and Dual Face
Restriction Bound $T_n$ -/

/-- The finset of all bent functions $b : F^n \to F$ in $n$ variables. -/
noncomputable def bentFunctions (n : ℕ) : Finset ((Fin n → ZMod 2) → ZMod 2) := by
  classical exact Finset.univ.filter IsBent

/-- Definitional unfolding of `bentFunctions`. -/
theorem bentFunctions_def (n : ℕ) :
    bentFunctions n =
      (@Finset.filter ((Fin n → ZMod 2) → ZMod 2) IsBent
        (Classical.decPred IsBent) Finset.univ) := rfl

/-- Membership in `bentFunctions n` is equivalent to `IsBent`. -/
@[simp, grind =]
theorem mem_bentFunctions_iff {n : ℕ} {b : (Fin n → ZMod 2) → ZMod 2} :
    b ∈ bentFunctions n ↔ IsBent b := by
  classical simp [bentFunctions]

/-- The number $N_n$ of bent functions on $n$ variables. -/
noncomputable def numBentFunctions (n : ℕ) : ℕ :=
  (bentFunctions n).card

/-- Definitional unfolding of `numBentFunctions`. -/
theorem numBentFunctions_def (n : ℕ) :
    numBentFunctions n = (bentFunctions n).card := rfl

/-- In odd dimension $n$, the finset `bentFunctions n` is empty. -/
theorem bentFunctions_eq_empty_of_odd {n : ℕ} (hodd : Odd n) :
    bentFunctions n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro b hb
  rw [mem_bentFunctions_iff] at hb
  exact (Nat.not_even_iff_odd.mpr hodd) (even_of_isBent hb)

/-- In odd dimension $n$, the number of bent functions $N_n$ is $0$. -/
theorem numBentFunctions_eq_zero_of_odd {n : ℕ} (hodd : Odd n) :
    numBentFunctions n = 0 := by
  rw [numBentFunctions_def, bentFunctions_eq_empty_of_odd hodd, Finset.card_empty]

/-- The standard quadratic bent function `stdQuadBent m` belongs to `bentFunctions (2 * m)`. -/
theorem stdQuadBent_mem_bentFunctions (m : ℕ) :
    stdQuadBent m ∈ bentFunctions (2 * m) :=
  mem_bentFunctions_iff.mpr (isBent_stdQuadBent m)

/-- For every $m \in \mathbb{N}$, `bentFunctions (2 * m)` is nonempty. -/
theorem bentFunctions_two_mul_nonempty (m : ℕ) :
    (bentFunctions (2 * m)).Nonempty :=
  ⟨stdQuadBent m, stdQuadBent_mem_bentFunctions m⟩

/-- For every $m \in \mathbb{N}$, the number of bent functions $N_{2m}$ in $2m$ variables is
strictly positive. -/
theorem numBentFunctions_two_mul_pos (m : ℕ) :
    0 < numBentFunctions (2 * m) :=
  Finset.card_pos.mpr (bentFunctions_two_mul_nonempty m)

/-- If $b \in \mathrm{bentFunctions}(n)$, then $\mathrm{dualBent}(b) \in
\mathrm{bentFunctions}(n)$. -/
theorem dualBent_mem_bentFunctions {n : ℕ} {b : (Fin n → ZMod 2) → ZMod 2}
    (hb : b ∈ bentFunctions n) :
    dualBent b ∈ bentFunctions n :=
  mem_bentFunctions_iff.mpr (isBent_dualBent (mem_bentFunctions_iff.mp hb))

/-- For $n \ge 4$, every bent function belongs to the finset of Boolean functions of algebraic
degree at most $n / 2$. -/
theorem bentFunctions_subset_algDegree_le_half {n : ℕ} (hn : 4 ≤ n) :
    bentFunctions n ⊆
      Finset.univ.filter (fun f : (Fin n → ZMod 2) → ZMod 2 ↦ algDegree f ≤ n / 2) := by
  intro b hb
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ b, algDegree_le_half_of_isBent hn (mem_bentFunctions_iff.mp hb)⟩

/-- Classical degree-based upper bound on the number of bent functions: for $n \ge 4$,
$N_n \le 2^{\sum_{i=0}^{n/2} \binom{n}{i}}$. -/
theorem numBentFunctions_le_two_pow_sum_choose {n : ℕ} (hn : 4 ≤ n) :
    numBentFunctions n ≤ 2 ^ (∑ i ∈ Finset.range (n / 2 + 1), n.choose i) := by
  rw [numBentFunctions_def, ← card_algDegree_le n (n / 2)]
  exact Finset.card_le_card (bentFunctions_subset_algDegree_le_half hn)

/-- Classical degree-based upper bound on $N_{2m}$ for $m \ge 2$:
$N_{2m} \le 2^{2^{2m-1} + \frac{1}{2}\binom{2m}{m}}$. -/
theorem numBentFunctions_two_mul_le {m : ℕ} (hm : 2 ≤ m) :
    numBentFunctions (2 * m) ≤ 2 ^ (2 ^ (2 * m - 1) + (2 * m).choose m / 2) := by
  have h := numBentFunctions_le_two_pow_sum_choose (n := 2 * m) (by omega)
  rwa [Nat.mul_div_right m (by omega), sum_range_choose_half_even (by omega)] at h

private theorem logb_two_two : Real.logb 2 2 = 1 := by
  rw [Real.logb, div_self (Real.log_pos (by norm_num)).ne']

private theorem two_dvd_centralBinom {m : ℕ} (hm : 1 ≤ m) : 2 ∣ (2 * m).choose m := by
  have h1 := Nat.choose_succ_succ (2 * m - 1) (m - 1)
  have h2 : (2 * m - 1).choose m = (2 * m - 1).choose (m - 1) := by
    rw [← Nat.choose_symm (by omega : m ≤ 2 * m - 1)]
    congr 1; omega
  have h3 : (2 * m - 1).succ = 2 * m := by omega
  have h4 : (m - 1).succ = m := by omega
  rw [h3, h4, h2] at h1
  exact ⟨(2 * m - 1).choose (m - 1), by omega⟩

private theorem cast_centralBinom_div_two {m : ℕ} (hm : 1 ≤ m) :
    (((2 * m).choose m / 2 : ℕ) : ℝ) = ((2 * m).choose m : ℝ) / 2 := by
  rcases two_dvd_centralBinom hm with ⟨k, hk⟩
  rw [hk, Nat.mul_div_cancel_left _ (by decide)]
  push_cast
  ring

/-- Logarithmic form of the classical degree-based upper bound:
$\log_2 N_{2m} \le 2^{2m-1} + \frac{1}{2}\binom{2m}{m}$ for all $m \ge 2$. -/
theorem logb_two_numBentFunctions_two_mul_le {m : ℕ} (hm : 2 ≤ m) :
    Real.logb 2 (numBentFunctions (2 * m) : ℝ) ≤
      (2 : ℝ) ^ (2 * m - 1) + ((2 * m).choose m : ℝ) / 2 := by
  have hpos : (0 : ℝ) < (numBentFunctions (2 * m) : ℝ) := by
    exact_mod_cast numBentFunctions_two_mul_pos m
  have hle : (numBentFunctions (2 * m) : ℝ) ≤
      (2 : ℝ) ^ (2 ^ (2 * m - 1) + (2 * m).choose m / 2) := by
    exact_mod_cast numBentFunctions_two_mul_le hm
  calc
    Real.logb 2 (numBentFunctions (2 * m) : ℝ)
      ≤ Real.logb 2 ((2 : ℝ) ^ (2 ^ (2 * m - 1) + (2 * m).choose m / 2)) :=
        Real.logb_le_logb_of_le (by norm_num) hpos hle
    _ = (2 : ℝ) ^ (2 * m - 1) + ((2 * m).choose m : ℝ) / 2 := by
        rw [Real.logb_pow, logb_two_two, mul_one]
        push_cast
        rw [cast_centralBinom_div_two (by omega)]

private theorem numBentFunctions_eq_natCard_isBentFunction (n : ℕ) :
    numBentFunctions n =
      Nat.card {b : (Fin n → Bool) → Bool // BooleanFunction.IsBentFunction b} := by
  classical
  rw [numBentFunctions_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij (fun b _ ↦ BooleanFunction.zmod2FunEquivBoolFun n b) ?_ ?_ ?_
  · intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_bentFunctions_iff.mp hb⟩
  · intro b₁ _ b₂ _ hEq
    exact (BooleanFunction.zmod2FunEquivBoolFun n).injective hEq
  · intro g hg
    refine ⟨(BooleanFunction.zmod2FunEquivBoolFun n).symm g, ?_, Equiv.apply_symm_apply _ g⟩
    have hmem : BooleanFunction.IsBentFunction
        (BooleanFunction.zmod2FunEquivBoolFun n
          ((BooleanFunction.zmod2FunEquivBoolFun n).symm g)) := by
      rw [Equiv.apply_symm_apply]
      exact (Finset.mem_filter.mp hg).2
    exact mem_bentFunctions_iff.mpr hmem

/-- Under `BooleanFunction.TokarevaBentSumConjecture n`, the square of the number of bent functions
$N_n^2$ is at least the number $2^{\sum_{i=0}^{n/2} \binom{n}{i}}$ of Boolean functions of degree
at most $n / 2$. -/
theorem two_pow_sum_choose_le_sq_numBentFunctions_of_tokareva {n : ℕ}
    (hTok : BooleanFunction.TokarevaBentSumConjecture n) :
    2 ^ (∑ i ∈ Finset.range (n / 2 + 1), n.choose i) ≤ (numBentFunctions n) ^ 2 := by
  rw [numBentFunctions_eq_natCard_isBentFunction]
  exact BooleanFunction.two_pow_sum_choose_le_sq_card_bent_of_tokareva hTok

/-- In even dimension $n = 2m$ ($m \ge 1$), `BooleanFunction.TokarevaBentSumConjecture (2 * m)`
implies $2^{2^{2m-1} + \frac{1}{2}\binom{2m}{m}} \le N_{2m}^2$. -/
theorem two_pow_half_even_le_sq_numBentFunctions_of_tokareva {m : ℕ} (hm : 1 ≤ m)
    (hTok : BooleanFunction.TokarevaBentSumConjecture (2 * m)) :
    2 ^ (2 ^ (2 * m - 1) + (2 * m).choose m / 2) ≤ (numBentFunctions (2 * m)) ^ 2 := by
  have h := two_pow_sum_choose_le_sq_numBentFunctions_of_tokareva hTok
  rwa [Nat.mul_div_right m (by omega), sum_range_choose_half_even hm] at h

/-- Logarithmic lower bound on $N_{2m}$ under `BooleanFunction.TokarevaBentSumConjecture (2 * m)`
($m \ge 1$): halving the exponent $2^{2m-1} + \frac{1}{2}\binom{2m}{m}$ yields
$2^{2m-2} + \frac{1}{4}\binom{2m}{m} \le \log_2 N_{2m}$. -/
theorem logb_two_numBentFunctions_two_mul_ge_of_tokareva {m : ℕ} (hm : 1 ≤ m)
    (hTok : BooleanFunction.TokarevaBentSumConjecture (2 * m)) :
    (2 : ℝ) ^ (2 * m - 2) + ((2 * m).choose m : ℝ) / 4 ≤
      Real.logb 2 (numBentFunctions (2 * m) : ℝ) := by
  have hle :
      (2 : ℝ) ^ (2 ^ (2 * m - 1) + (2 * m).choose m / 2) ≤
        ((numBentFunctions (2 * m) : ℝ)) ^ (2 : ℕ) := by
    exact_mod_cast two_pow_half_even_le_sq_numBentFunctions_of_tokareva hm hTok
  have hlog :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hle
  rw [Real.logb_pow, Real.logb_pow, logb_two_two, mul_one] at hlog
  have hpow : (2 : ℝ) ^ (2 * m - 1) = 2 * (2 : ℝ) ^ (2 * m - 2) := by
    rw [show 2 * m - 1 = (2 * m - 2) + 1 by omega, pow_succ']
  push_cast at hlog
  rw [hpow, cast_centralBinom_div_two hm] at hlog
  linarith

/-- The restriction $g' = g|_\Gamma : F^{n-2} \to F$ of the dual bent function
$g = \mathrm{dualBent}(b)$ to the $(n-2)$-dimensional coordinate face $\Gamma$ embedded via
`embedFace n`. -/
noncomputable def dualFaceRestriction {n : ℕ}
    (b : (Fin n → ZMod 2) → ZMod 2) : (Fin (n - 2) → ZMod 2) → ZMod 2 :=
  fun x ↦ dualBent b (embedFace n x)

/-- Definitional unfolding of `dualFaceRestriction`. -/
theorem dualFaceRestriction_def {n : ℕ} (b : (Fin n → ZMod 2) → ZMod 2) :
    dualFaceRestriction b = fun x ↦ dualBent b (embedFace n x) := rfl

/-- Evaluation of `dualFaceRestriction`. -/
@[simp, grind =]
theorem dualFaceRestriction_apply {n : ℕ} (b : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin (n - 2) → ZMod 2) :
    dualFaceRestriction b x = dualBent b (embedFace n x) := rfl

/-- The algebraic degree of `dualFaceRestriction b` is at most the algebraic degree of
`dualBent b`. -/
theorem algDegree_dualFaceRestriction_le {n : ℕ}
    (b : (Fin n → ZMod 2) → ZMod 2) :
    algDegree (dualFaceRestriction b) ≤ algDegree (dualBent b) :=
  algDegree_comp_embedFace_le (dualBent b)

/-- For any bent function $b : F^n \to F$ in $n \ge 4$ variables, the dual face restriction
$g' = \mathrm{dualFaceRestriction}(b)$ has algebraic degree at most $n / 2$. -/
theorem algDegree_dualFaceRestriction_le_half {n : ℕ}
    {b : (Fin n → ZMod 2) → ZMod 2} (hn : 4 ≤ n) (hb : IsBent b) :
    algDegree (dualFaceRestriction b) ≤ n / 2 :=
  (algDegree_dualFaceRestriction_le b).trans (algDegree_dualBent_le_half hn hb)

/-- For any finset $S$ of $n$-ary bent functions ($n \ge 4$), the number of distinct dual face
restrictions $g' = g|_\Gamma$ for $b \in S$ is at most
$T_n = 2^{\sum_{i=0}^{n/2} \binom{n-2}{i}}$. -/
theorem card_image_dualFaceRestriction_le_dualRestrictionBound {n : ℕ} (hn : 4 ≤ n)
    (S : Finset ((Fin n → ZMod 2) → ZMod 2)) (hS : ∀ b ∈ S, IsBent b) :
    (S.image dualFaceRestriction).card ≤ dualRestrictionBound n := by
  classical
  have himg :
      S.image dualFaceRestriction =
        (S.image dualBent).image (fun g x ↦ g (embedFace n x)) := by
    rw [Finset.image_image]
    rfl
  rw [himg]
  refine card_image_comp_embedFace_le_dualRestrictionBound (S.image dualBent) ?_
  intro g hg
  rcases Finset.mem_image.mp hg with ⟨b, hbS, rfl⟩
  exact algDegree_dualBent_le_half hn (hS b hbS)

/-- The number of distinct restrictions $g' = g|_\Gamma$ of dual bent functions to the
$(n-2)$-dimensional coordinate face $\Gamma$ over all $n$-ary bent functions ($n \ge 4$) is at
most $T_n = \mathrm{dualRestrictionBound}(n) = 2^{\sum_{i=0}^{n/2} \binom{n-2}{i}}$. -/
theorem card_image_dualFaceRestriction_bentFunctions_le {n : ℕ} (hn : 4 ≤ n) :
    ((bentFunctions n).image dualFaceRestriction).card ≤
      dualRestrictionBound n :=
  card_image_dualFaceRestriction_le_dualRestrictionBound hn (bentFunctions n)
    fun _ hb ↦ mem_bentFunctions_iff.mp hb

/-- The vector $v \in F^n$ whose first $n - 2$ coordinates are $1$ and whose last two coordinates
are $0$, generating the $(n-2)$-dimensional coordinate face $\Gamma$. -/
def coordFaceVec (n : ℕ) : Fin n → ZMod 2 :=
  fun i ↦ if i.val < n - 2 then 1 else 0

/-- Definitional unfolding of `coordFaceVec`. -/
theorem coordFaceVec_def (n : ℕ) (i : Fin n) :
    coordFaceVec n i = if i.val < n - 2 then 1 else 0 := rfl

/-- Evaluation of `coordFaceVec`. -/
@[simp, grind =]
theorem coordFaceVec_apply (n : ℕ) (i : Fin n) :
    coordFaceVec n i = if i.val < n - 2 then 1 else 0 := rfl

/-- The $(n-2)$-dimensional coordinate face $\Gamma = \Gamma_{\mathrm{coordFaceVec}(n)}$ as a
linear subspace of $F^n$. -/
def coordFaceSubspace (n : ℕ) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  subcubeSubspace (coordFaceVec n)

/-- A vector $y \in F^n$ belongs to `coordFaceSubspace n` if and only if $y_i = 0$ for all
$i \ge n - 2$. -/
@[simp, grind =]
theorem mem_coordFaceSubspace_iff {n : ℕ} {y : Fin n → ZMod 2} :
    y ∈ coordFaceSubspace n ↔ ∀ i : Fin n, n - 2 ≤ i.val → y i = 0 := by
  rw [coordFaceSubspace, mem_subcubeSubspace_iff, mem_subcubeFace_iff]
  constructor
  · intro h i hi
    by_contra hyi
    have hc := h i hyi
    simp [coordFaceVec, not_lt.mpr hi] at hc
  · intro h i hyi
    have hlt : i.val < n - 2 := by
      by_contra hge
      exact hyi (h i (not_lt.mp hge))
    simp [coordFaceVec, hlt]

/-- For every $x \in F^{n-2}$, `embedFace n x` belongs to `coordFaceSubspace n`. -/
theorem embedFace_mem_coordFaceSubspace {n : ℕ} (x : Fin (n - 2) → ZMod 2) :
    embedFace n x ∈ coordFaceSubspace n := by
  rw [mem_coordFaceSubspace_iff]
  intro i hi
  simp [not_lt.mpr hi]

/-- A vector $y \in F^n$ belongs to `coordFaceSubspace n` if and only if it lies in the range of
`embedFace n`. -/
theorem mem_coordFaceSubspace_iff_exists_embedFace {n : ℕ} {y : Fin n → ZMod 2} :
    y ∈ coordFaceSubspace n ↔ ∃ x : Fin (n - 2) → ZMod 2, embedFace n x = y := by
  constructor
  · intro hy
    rw [mem_coordFaceSubspace_iff] at hy
    refine ⟨fun j ↦ y ⟨j.val, by omega⟩, ?_⟩
    ext i
    by_cases hlt : i.val < n - 2
    · simp [hlt]
    · rw [hy i (not_lt.mp hlt)]
      simp [hlt]
  · rintro ⟨x, rfl⟩
    exact embedFace_mem_coordFaceSubspace x

/-- The Hamming weight of `coordFaceVec n` equals $n - 2$. -/
@[simp, grind =]
theorem hammingWeight_coordFaceVec (n : ℕ) :
    hammingWeight (coordFaceVec n) = n - 2 := by
  have heq : coordFaceVec n = embedFace n (fun _ : Fin (n - 2) ↦ (1 : ZMod 2)) := by
    ext i
    simp [coordFaceVec_apply, embedFace_apply]
  rw [heq, hammingWeight_embedFace, hammingWeight_def]
  have hsupp : vecSupport (fun _ : Fin (n - 2) ↦ (1 : ZMod 2)) = Finset.univ := by
    ext j
    simp
  rw [hsupp, Finset.card_univ, Fintype.card_fin]

/-- The dimension of `coordFaceSubspace n` over $\mathbb{Z}/2\mathbb{Z}$ is $n - 2$. -/
theorem finrank_coordFaceSubspace (n : ℕ) :
    Module.finrank (ZMod 2) (coordFaceSubspace n) = n - 2 := by
  rw [coordFaceSubspace, finrank_subcubeSubspace, hammingWeight_coordFaceVec]

/-- For $n \ge 2$, the dual subspace `(coordFaceSubspace n)⊥` has cardinality $4$ and dimension
$2$. -/
theorem card_dualSubspace_coordFaceSubspace {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (dualSubspace (coordFaceSubspace n)) = 4 := by
  rw [coordFaceSubspace, dualSubspace_subcubeSubspace, card_subcubeSubspace,
    hammingWeight_complVec, hammingWeight_coordFaceVec,
    show n - (n - 2) = 2 by omega]
  rfl

/-- For any two bent functions $b_1, b_2 : F^n \to F$, their dual face restrictions
$g_1' = \mathrm{dualFaceRestriction}(b_1)$ and $g_2' = \mathrm{dualFaceRestriction}(b_2)$ are
equal if and only if the signed coset sums $\sum_{x \in z \oplus \Gamma^\perp} (-1)^{b_1(x)}$ and
$\sum_{x \in z \oplus \Gamma^\perp} (-1)^{b_2(x)}$ agree for all $z \in F^n$. -/
theorem dualFaceRestriction_eq_iff_forall_sum_coset_dualSubspace_eq {n : ℕ}
    {b₁ b₂ : (Fin n → ZMod 2) → ZMod 2} (hb₁ : IsBent b₁) (hb₂ : IsBent b₂) :
    dualFaceRestriction b₁ = dualFaceRestriction b₂ ↔
      ∀ z : Fin n → ZMod 2,
        (∑ u : Fin n → ZMod 2 with u ∈ dualSubspace (coordFaceSubspace n),
            zmod2Sign (b₁ (z + u))) =
          ∑ u : Fin n → ZMod 2 with u ∈ dualSubspace (coordFaceSubspace n),
            zmod2Sign (b₂ (z + u)) := by
  rw [← dualBent_eqOn_subspace_iff_forall_sum_coset_dualSubspace_eq (coordFaceSubspace n) hb₁ hb₂]
  constructor
  · intro h y hy
    rcases mem_coordFaceSubspace_iff_exists_embedFace.mp hy with ⟨x, rfl⟩
    exact congr_fun h x
  · intro h
    ext x
    exact h (embedFace n x) (embedFace_mem_coordFaceSubspace x)

end Papers.arxiv_2107_14583
