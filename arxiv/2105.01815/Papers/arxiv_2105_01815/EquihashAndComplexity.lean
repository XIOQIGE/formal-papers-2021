module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph J. Kearney, Carlos A. Perez-Delgado,
   "Vulnerability of Blockchain Technologies to Quantum Attacks", arXiv:2105.01815,
   https://arxiv.org/abs/2105.01815v1, DOI: https://doi.org/10.1016/j.array.2021.100065. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equihash Generalized Birthday Problem and Quantum Asymptotic Separations

Formalizes the ZCash Equihash $k$-XOR problem, the Grassi et al. quantum vs. Wagner classical
complexity comparison, and the Shor/Grover asymptotic runtime separations from Joseph J. Kearney
and Carlos A. Perez-Delgado, *Vulnerability of Blockchain Technologies to Quantum Attacks*
(`arXiv:2105.01815`, Sections 2.1, 5.1–5.5):

* **Equihash generalized birthday ($k$-XOR) problem (`main.tex:245`)**: models $n$-bit strings
  canonically as vectors in `Fin n → ZMod 2` (where finite summation is bitwise XOR), proves the
  $k = 1$ exact birthday-collision characterization, and establishes a combinatorial pigeonhole
  existence theorem guaranteeing a $2^k$-element zero-XOR subset whenever
  $N \ge (2^n + 1) \cdot 2^{k - 1}$.
* **Grassi et al. quantum vs. Wagner classical complexity (`main.tex:285`)**: compares
  $2^{n / (2 + \lfloor \log_2 k \rfloor)}$ against $2^{n / (1 + \lfloor \log_2 k \rfloor)}$,
  proving strict inequality for all $n \ge 1$, the exact exponential speedup ratio
  $2^{n / ((1 + \lfloor \log_2 k \rfloor)(2 + \lfloor \log_2 k \rfloor))}$, the `IsLittleO`
  asymptotic dominance as $n \to \infty$, and the comparison against quadratic Grover speedup.
  Note the parameter-convention shift in `main.tex`: at `main.tex:245` (`IsEquihashSolution`),
  $k$ denotes the $\log_2$ summand count ($2^k$ indices), whereas at `main.tex:285`
  (`wagnerExponent`/`grassiExponent`), $k$ denotes the summand count itself.
* **Shor and Grover asymptotic separations (`main.tex:84, 88, 168, 190, 206, 230`)**: proves
  $n^2 \log n \log \log n = o(n^3)$, $n^3 = o(2^n)$, and $\sqrt{N} = o(N)$ as $n, N \to \infty$.

## Main definitions

* `Papers.«arxiv-2105.01815».IsEquihashSolution`: $2^k$ distinct indices with zero XOR sum.
* `Papers.«arxiv-2105.01815».wagnerExponent`, `grassiExponent`, `wagnerComplexity`,
  `grassiComplexity`: Wagner classical and Grassi et al. quantum $k$-XOR complexity bounds.
* `Papers.«arxiv-2105.01815».shorTimeFine`, `shorTimeCoarse`: Shor's time complexity bounds.

## Main results

* `Papers.«arxiv-2105.01815».exists_equihashSolution_k_one_iff`: exact $k = 1$ collision
  equivalence.
* `Papers.«arxiv-2105.01815».exists_equihashSolution_of_large_N`: pigeonhole existence theorem.
* `Papers.«arxiv-2105.01815».grassiComplexity_lt_wagnerComplexity`,
  `Papers.«arxiv-2105.01815».wagner_div_grassi_eq`,
  `Papers.«arxiv-2105.01815».grassiComplexity_isLittleO_wagnerComplexity`: quantum $k$-XOR speedup.
* `Papers.«arxiv-2105.01815».shorTimeFine_isLittleO_shorTimeCoarse`,
  `Papers.«arxiv-2105.01815».shorTimeCoarse_isLittleO_classicalExp`,
  `Papers.«arxiv-2105.01815».groverTime_isLittleO_classicalSearch`: asymptotic separations.
-/

public section

namespace Papers.arxiv_2105_01815

open Asymptotics Filter Finset

/-! ### Equihash Generalized Birthday ($k$-XOR) Problem (`main.tex:245`) -/

/-- An Equihash solution (`main.tex:245`) for parameters `(n, k)` on a sequence of `N` bitstrings
`X : Fin N → (Fin n → ZMod 2)`: a subset `S` of `2 ^ k` distinct indices whose bitwise XOR
(addition in `Fin n → ZMod 2`) vanishes. -/
def IsEquihashSolution {N n : ℕ} (k : ℕ) (X : Fin N → (Fin n → ZMod 2))
    (S : Finset (Fin N)) : Prop :=
  S.card = 2 ^ k ∧ ∑ i ∈ S, X i = 0

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private theorem zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    have h' : a + b + b = 0 + b := congrArg (· + b) h
    rw [add_assoc, zmod2_add_self, add_zero, zero_add] at h'
    exact h'
  · rintro rfl
    exact zmod2_add_self a

private theorem vec_zmod2_add_self {n : ℕ} (v : Fin n → ZMod 2) : v + v = 0 := by
  ext j
  exact zmod2_add_self (v j)

/-- For $k = 1$, Equihash reduces exactly to finding a collision $X_i = X_j$ with $i \neq j$
(the classical birthday problem, `main.tex:245`). -/
theorem exists_equihashSolution_k_one_iff {N n : ℕ} (X : Fin N → (Fin n → ZMod 2)) :
    (∃ S : Finset (Fin N), IsEquihashSolution 1 X S) ↔
      ∃ i j : Fin N, i ≠ j ∧ X i = X j := by
  constructor
  · rintro ⟨S, hcard, hsum⟩
    rw [pow_one, Finset.card_eq_two] at hcard
    rcases hcard with ⟨i, j, hij, rfl⟩
    refine ⟨i, j, hij, ?_⟩
    rw [Finset.sum_pair hij] at hsum
    ext coord
    have hc := congrFun hsum coord
    exact (zmod2_add_eq_zero_iff (X i coord) (X j coord)).mp hc
  · rintro ⟨i, j, hij, hEq⟩
    refine ⟨{i, j}, ?_, ?_⟩
    · simp [Finset.card_pair hij]
    · rw [Finset.sum_pair hij, hEq, vec_zmod2_add_self]

/-- **Pigeonhole existence theorem for Equihash (`main.tex:245`)**: for every $k \ge 1$,
$n \in \mathbb{N}$, and list length $N \ge (2^n + 1) \cdot 2^{k - 1}$, every sequence of $N$
$n$-bit strings admits a valid Equihash solution $S$ of $2^k$ distinct indices with zero XOR. -/
theorem exists_equihashSolution_of_large_N {N n k : ℕ} (hk : 1 ≤ k)
    (hN : (2 ^ n + 1) * 2 ^ (k - 1) ≤ N) (X : Fin N → (Fin n → ZMod 2)) :
    ∃ S : Finset (Fin N), IsEquihashSolution k X S := by
  set b := 2 ^ (k - 1)
  set M := 2 ^ n + 1
  have hb_pos : 0 < b := Nat.two_pow_pos (k - 1)
  have hbound : ∀ (r : Fin M) (t : Fin b), r.val * b + t.val < N := by
    intro r t
    have h1 : r.val * b + t.val < (r.val + 1) * b := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (r.val + 1) * b ≤ M * b := Nat.mul_le_mul_right b r.isLt
    exact lt_of_lt_of_le h1 (h2.trans hN)
  let block : Fin M → Finset (Fin N) := fun r ↦
    Finset.univ.image (fun t : Fin b ↦ ⟨r.val * b + t.val, hbound r t⟩)
  have hblock_card : ∀ r : Fin M, (block r).card = b := by
    intro r
    rw [Finset.card_image_of_injective]
    · simp
    · intro t₁ t₂ h
      have hval : r.val * b + t₁.val = r.val * b + t₂.val := congrArg Fin.val h
      exact Fin.ext (Nat.add_left_cancel hval)
  have hblock_disj : ∀ r₁ r₂ : Fin M, r₁ ≠ r₂ → Disjoint (block r₁) (block r₂) := by
    intro r₁ r₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨t₁, -, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨t₂, -, heq⟩
    have hval : r₂.val * b + t₂.val = r₁.val * b + t₁.val := congrArg Fin.val heq
    have hdiv₁ : (r₁.val * b + t₁.val) / b = r₁.val := by
      rw [mul_comm r₁.val, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt t₁.isLt, add_zero]
    have hdiv₂ : (r₂.val * b + t₂.val) / b = r₂.val := by
      rw [mul_comm r₂.val, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt t₂.isLt, add_zero]
    exact hne (Fin.ext (by rw [← hdiv₁, ← hval, hdiv₂]))
  let f : Fin M → (Fin n → ZMod 2) := fun r ↦ ∑ i ∈ block r, X i
  have hcard_lt : Fintype.card (Fin n → ZMod 2) < Fintype.card (Fin M) := by
    simp [M]
  obtain ⟨r₁, r₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
  have hdisj : Disjoint (block r₁) (block r₂) := hblock_disj r₁ r₂ hne
  refine ⟨block r₁ ∪ block r₂, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, hblock_card r₁, hblock_card r₂]
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_rhs => rw [hk_eq, pow_succ]
    ring
  · rw [Finset.sum_union hdisj]
    change f r₁ + f r₂ = 0
    rw [hfeq, vec_zmod2_add_self]

/-! ### Grassi et al. Quantum vs. Wagner Classical $k$-XOR Complexity (`main.tex:285`) -/

/-- Wagner classical $k$-XOR algorithm exponent $n / (1 + \lfloor \log_2 k \rfloor)$
(`main.tex:285`). -/
noncomputable def wagnerExponent (n k : ℕ) : ℝ :=
  (n : ℝ) / (1 + (Nat.log 2 k : ℝ))

/-- Grassi et al. quantum $k$-XOR algorithm exponent $n / (2 + \lfloor \log_2 k \rfloor)$
(`main.tex:285`). -/
noncomputable def grassiExponent (n k : ℕ) : ℝ :=
  (n : ℝ) / (2 + (Nat.log 2 k : ℝ))

/-- Wagner classical $k$-XOR time/memory bound $2^{n / (1 + \lfloor \log_2 k \rfloor)}$
(`main.tex:285`). -/
noncomputable def wagnerComplexity (n k : ℕ) : ℝ :=
  (2 : ℝ) ^ wagnerExponent n k

/-- Grassi et al. quantum $k$-XOR time/memory bound $2^{n / (2 + \lfloor \log_2 k \rfloor)}$
(`main.tex:285`). -/
noncomputable def grassiComplexity (n k : ℕ) : ℝ :=
  (2 : ℝ) ^ grassiExponent n k

/-- Strict exponent improvement of Grassi et al.'s quantum $k$-XOR algorithm over Wagner's
classical algorithm for every $n \ge 1$ (`main.tex:285`). -/
theorem grassiExponent_lt_wagnerExponent {n : ℕ} (hn : 0 < n) (k : ℕ) :
    grassiExponent n k < wagnerExponent n k := by
  unfold grassiExponent wagnerExponent
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hd1 : (0 : ℝ) < 1 + (Nat.log 2 k : ℝ) := by positivity
  have hdlt : (1 : ℝ) + (Nat.log 2 k : ℝ) < 2 + (Nat.log 2 k : ℝ) := by linarith
  exact div_lt_div_of_pos_left hn0 hd1 hdlt

/-- Strict complexity improvement $2^{n/(2 + \lfloor \log_2 k \rfloor)} <
2^{n/(1 + \lfloor \log_2 k \rfloor)}$ for every $n \ge 1$ (`main.tex:285`). -/
theorem grassiComplexity_lt_wagnerComplexity {n : ℕ} (hn : 0 < n) (k : ℕ) :
    grassiComplexity n k < wagnerComplexity n k := by
  unfold grassiComplexity wagnerComplexity
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (grassiExponent_lt_wagnerExponent hn k)

/-- Exact multiplicative quantum speedup ratio of Grassi et al. over Wagner (`main.tex:285`):
$2^{E_{\mathrm{Wagner}}(n, k)} / 2^{E_{\mathrm{Grassi}}(n, k)} =
2^{n / ((1 + \lfloor \log_2 k \rfloor)(2 + \lfloor \log_2 k \rfloor))}$. -/
theorem wagner_div_grassi_eq (n k : ℕ) :
    wagnerComplexity n k / grassiComplexity n k =
      (2 : ℝ) ^ ((n : ℝ) / ((1 + (Nat.log 2 k : ℝ)) * (2 + (Nat.log 2 k : ℝ)))) := by
  unfold wagnerComplexity grassiComplexity wagnerExponent grassiExponent
  rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  congr 1
  have h1 : (1 : ℝ) + (Nat.log 2 k : ℝ) ≠ 0 := by positivity
  have h2 : (2 : ℝ) + (Nat.log 2 k : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- **Exponential asymptotic dominance of Grassi et al. over Wagner (`main.tex:285`)**: for every
fixed $k \in \mathbb{N}$, as the bit-length $n \to \infty$,
$2^{n/(2 + \lfloor \log_2 k \rfloor)} = o(2^{n/(1 + \lfloor \log_2 k \rfloor)})$. -/
theorem grassiComplexity_isLittleO_wagnerComplexity (k : ℕ) :
    (fun n : ℕ ↦ grassiComplexity n k) =o[atTop] (fun n : ℕ ↦ wagnerComplexity n k) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · set c : ℝ := ((1 + (Nat.log 2 k : ℝ)) * (2 + (Nat.log 2 k : ℝ)))⁻¹
    have hc_pos : 0 < c := by positivity
    have hr_lt : (2 : ℝ) ^ (-c) < 1 := by
      rw [Real.rpow_neg (by norm_num)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hc_pos)
    have hr_nonneg : 0 ≤ (2 : ℝ) ^ (-c) := by positivity
    have hpow : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ (-c)) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt
    refine hpow.congr fun n ↦ ?_
    have hdiv := wagner_div_grassi_eq n k
    have hposW : 0 < wagnerComplexity n k := Real.rpow_pos_of_pos (by norm_num) _
    have hposG : 0 < grassiComplexity n k := Real.rpow_pos_of_pos (by norm_num) _
    have hratio : grassiComplexity n k / wagnerComplexity n k =
        (wagnerComplexity n k / grassiComplexity n k)⁻¹ := by
      field_simp
    rw [hratio, hdiv, ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    congr 1
    simp only [c]
    ring
  · exact Eventually.of_forall fun n hW ↦
      absurd hW (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'

/-- Ratio between the Grassi quantum exponent and Wagner classical exponent: equals `1 / 2`
(quadratic) for $k = 1$, and strictly exceeds `1 / 2` for $k \ge 2$ (`main.tex:285`). -/
theorem grassiExponent_ratio_vs_grover {n : ℕ} (hn : 0 < n) (k : ℕ) :
    grassiExponent n k / wagnerExponent n k =
      (1 + (Nat.log 2 k : ℝ)) / (2 + (Nat.log 2 k : ℝ)) ∧
    (k = 1 → grassiExponent n k / wagnerExponent n k = 1 / 2) ∧
    (2 ≤ k → 1 / 2 < grassiExponent n k / wagnerExponent n k) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : (1 : ℝ) + (Nat.log 2 k : ℝ) ≠ 0 := by positivity
  have h2 : (2 : ℝ) + (Nat.log 2 k : ℝ) ≠ 0 := by positivity
  have hratio : grassiExponent n k / wagnerExponent n k =
      (1 + (Nat.log 2 k : ℝ)) / (2 + (Nat.log 2 k : ℝ)) := by
    unfold grassiExponent wagnerExponent
    field_simp
  refine ⟨hratio, ?_, ?_⟩
  · intro hk1
    rw [hratio, hk1]
    norm_num
  · intro hk2
    rw [hratio]
    have hlog : (1 : ℝ) ≤ (Nat.log 2 k : ℝ) := by
      exact_mod_cast (Nat.le_log_of_pow_le (by norm_num) (by simpa using hk2) : 1 ≤ Nat.log 2 k)
    have hden : (0 : ℝ) < 2 + (Nat.log 2 k : ℝ) := by positivity
    rw [div_lt_div_iff₀ (by norm_num) hden]
    linarith

/-! ### Shor Polynomial vs. Classical Exponential and Grover Separations (`main.tex:84, 88`) -/

/-- Fine Shor runtime function $n^2 \log n \log \log n$ (`main.tex:84`). -/
noncomputable def shorTimeFine (n : ℝ) : ℝ :=
  n ^ 2 * Real.log n * Real.log (Real.log n)

/-- Succinct cubic Shor runtime bound $n^3$ (`main.tex:84, 168, 190, 206, 230`). -/
def shorTimeCoarse (n : ℝ) : ℝ :=
  n ^ 3

/-- **Shor's fine bound is strictly dominated by its cubic bound (`main.tex:84`)**:
$n^2 \log n \log \log n = o(n^3)$ as $n \to \infty$. -/
theorem shorTimeFine_isLittleO_shorTimeCoarse :
    shorTimeFine =o[atTop] shorTimeCoarse := by
  have hlog : Real.log =o[atTop] (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2)) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have hloglog_le : (fun x : ℝ ↦ Real.log (Real.log x)) =O[atTop] Real.log := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with x hx
    have hlog_gt1 : 1 < Real.log x := by
      have h1 : Real.log (Real.exp 1) < Real.log x :=
        Real.log_lt_log (Real.exp_pos 1) hx
      simpa using h1
    have hloglog_nonneg : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlog_gt1.le
    have hloglog_le : Real.log (Real.log x) ≤ Real.log x :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg hloglog_nonneg,
      abs_of_pos (show 0 < Real.log x by linarith)]
    exact hloglog_le
  have hloglog : (fun x : ℝ ↦ Real.log (Real.log x)) =o[atTop] (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2)) :=
    hloglog_le.trans_isLittleO hlog
  have hprod : (fun x : ℝ ↦ Real.log x * Real.log (Real.log x)) =o[atTop]
      (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2)) :=
    hlog.mul hloglog
  have hprod' : (fun x : ℝ ↦ Real.log x * Real.log (Real.log x)) =o[atTop] (fun x : ℝ ↦ x) := by
    refine hprod.congr' (Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_add hx]
    norm_num
  have hmul : (fun x : ℝ ↦ x ^ 2 * (Real.log x * Real.log (Real.log x))) =o[atTop]
      (fun x : ℝ ↦ x ^ 2 * x) :=
    (Asymptotics.isBigO_refl (fun x : ℝ ↦ x ^ 2) atTop).mul_isLittleO hprod'
  refine hmul.congr' (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · unfold shorTimeFine; ring
  · unfold shorTimeCoarse; ring

/-- **Exponential-to-polynomial quantum speedup (`main.tex:84, 168, 190, 206, 230`)**: Shor's
cubic runtime $n^3$ is strictly dominated by classical exponential $2^n$ as $n \to \infty$. -/
theorem shorTimeCoarse_isLittleO_classicalExp :
    shorTimeCoarse =o[atTop] (fun n : ℝ ↦ (2 : ℝ) ^ n) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · set c : ℝ := Real.log 2 / 4
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hc : 0 < c := by positivity
    have hinv : Tendsto (fun x : ℝ ↦ (c ^ 4)⁻¹ * x⁻¹) atTop (nhds 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul ((c ^ 4)⁻¹)
    have hnonneg : ∀ᶠ x in atTop, (0 : ℝ) ≤ shorTimeCoarse x / (2 : ℝ) ^ x := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      unfold shorTimeCoarse
      positivity
    have hle : ∀ᶠ x in atTop, shorTimeCoarse x / (2 : ℝ) ^ x ≤ (c ^ 4)⁻¹ * x⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hcx : c * x ≤ Real.exp (c * x) := by linarith [Real.add_one_le_exp (c * x)]
      have hpow4 : (c * x) ^ 4 ≤ Real.exp (c * x) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hcx 4
      have hexp : Real.exp (c * x) ^ 4 = (2 : ℝ) ^ x := by
        rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1
        simp only [c]
        norm_num
        ring
      have hpow_le : c ^ 4 * x ^ 4 ≤ (2 : ℝ) ^ x := by
        simpa only [mul_pow, hexp] using hpow4
      have hc4x4 : 0 < c ^ 4 * x ^ 4 := by positivity
      unfold shorTimeCoarse
      calc
        x ^ 3 / (2 : ℝ) ^ x ≤ x ^ 3 / (c ^ 4 * x ^ 4) :=
          div_le_div_of_nonneg_left (by positivity) hc4x4 hpow_le
        _ = (c ^ 4)⁻¹ * x⁻¹ := by
          have hx0 : x ≠ 0 := hx.ne'
          have hc0 : c ≠ 0 := hc.ne'
          field_simp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv hnonneg hle
  · exact Eventually.of_forall fun n hn ↦
      absurd hn (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) n).ne'

/-- **Quadratic Grover speedup over classical unstructured search (`main.tex:88`)**:
$\sqrt{N} = o(N)$ as $N \to \infty$. -/
theorem groverTime_isLittleO_classicalSearch :
    (fun N : ℝ ↦ Real.sqrt N) =o[atTop] (fun N : ℝ ↦ N) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hsqrt : Tendsto Real.sqrt atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun x ↦
        (Real.sqrt_eq_rpow x).symm
    have hinv : Tendsto (fun N : ℝ ↦ (Real.sqrt N)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hsqrt
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN.le
    have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
    field_simp
    linarith [hsq]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN h0
    exact absurd h0 hN.ne'

end Papers.arxiv_2105_01815
