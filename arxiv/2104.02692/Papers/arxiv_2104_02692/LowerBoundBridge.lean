module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Cohen Antonir, Asaf Shapira, "Exact
   Limit Theorems for Restricted Integer Partitions", arXiv:2104.02692,
   https://arxiv.org/abs/2104.02692. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2104_02692.Defs

import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics

/-!
# Section 2 Preliminary Recalls and Bridge Lower Bounds for Restricted Partitions

This module recalls the Section 2 preliminary restricted-partition bounds from
`PaperLib.Combinatorics.Partition.Restricted` into `Papers.arxiv_2104_02692` and proves the
Dixmier–Nicolas sandwich (``), the bridge-interval lower bound
(``, `\eqref{lemma 3.1}`), and the Szekeres and
Dixmier–Nicolas block lower bounds for Section 2 (``) of *Exact Limit Theorems
for Restricted Integer Partitions* (`arXiv:2104.02692v1`), under standard Lean axioms. Following
`main.tex:183,386,400`, $p_k(n)$ is represented as partitions into $k$ positive parts
(`Nat.Partition.exactPartsCount k n`).

## Main declarations

- Preliminary recalls: `restrictedCount_le_pow_ncard`, `choose_le_factorial_mul_exactPartsCount`,
  `factorial_mul_exactPartsCount_le_choose`, `restrictedCount_Icc_one_eq_exactPartsCount`,
  `restrictedCount_le_restrictedCount_Icc_ncard`, `exists_log_restrictedCount_Icc_sqrt_bounds`,
  `exists_log_restrictedCount_Icc_sqrt_bounds_uniform`,
  `exists_le_log_restrictedCount_Icc_ceil_sqrt_floor_mul`.
- Dixmier–Nicolas sandwich (``, `\eqref{Thm - a result of [2]}`):
  `exists_log_restrictedCount_Icc_ceil_sqrt_sandwich`.
- Bridge-interval bound (``, `\eqref{lemma 3.1}`):
  `exists_le_log_restrictedCount_insert_one_Icc`.
- Block lower bounds:
  `sixteen_lt_log_inv_of_log_log_ge_four`, `restrictedCount_Icc_one_le_pow_mul_insert_one`,
  `log_restrictedCount_insert_one_block_ge_szekeres`,
  `log_restrictedCount_block_ge_dixmier_nicolas`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_02692

open Nat.Partition
open scoped BigOperators Nat

/-! ### 1. Section 2 Preliminary Recalls -/

section PreliminaryRecalls

/-- Trivial polynomial upper bound (``):
$p_A(n) \le (n + 1)^{|A \setminus \{0\}|}$ when $A \setminus \{0\}$ is finite. -/
theorem restrictedCount_le_pow_ncard {A : Set ℕ} (hA : (A \ {0}).Finite) (n : ℕ) :
    restrictedCount A n ≤ (n + 1) ^ (A \ {0}).ncard :=
  Nat.Partition.restrictedCount_le_pow_ncard hA n

/-- Lower bound for fixed-length partitions (``):
$\binom{n - 1}{k - 1} \le k!\, p_k(n)$ for $k, n \ge 1$. -/
theorem choose_le_factorial_mul_exactPartsCount {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (n - 1).choose (k - 1) ≤ k ! * exactPartsCount k n :=
  Nat.Partition.choose_le_factorial_mul_exactPartsCount hk hn

/-- Upper bound for fixed-length partitions (``):
$k!\, p_k(n) \le \binom{n + \binom{k}{2} - 1}{k - 1}$ for $k, n \ge 1$. -/
theorem factorial_mul_exactPartsCount_le_choose {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    k ! * exactPartsCount k n ≤ (n + k.choose 2 - 1).choose (k - 1) :=
  Nat.Partition.factorial_mul_exactPartsCount_le_choose hk hn

/-- Bounded-part to fixed-length identity (``):
$p_{\{1, \dots, k\}}(n) = p_k(n + k)$ for $k \ge 1$. -/
theorem restrictedCount_Icc_one_eq_exactPartsCount {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    restrictedCount (Set.Icc 1 k) n = exactPartsCount k (n + k) :=
  Nat.Partition.restrictedCount_Icc_one_eq_exactPartsCount hk n

/-- Initial-segment extremality (``):
$p_A(n) \le p_{\{1, \dots, |A \setminus \{0\}|\}}(n)$ when $A \setminus \{0\}$ is finite. -/
theorem restrictedCount_le_restrictedCount_Icc_ncard {A : Set ℕ} (hA : (A \ {0}).Finite) (n : ℕ) :
    restrictedCount A n ≤ restrictedCount (Set.Icc 1 (A \ {0}).ncard) n :=
  Nat.Partition.restrictedCount_le_restrictedCount_Icc_ncard hA n

/-- Pointwise quantitative Szekeres bounds (``) for
$p_{\{1, \dots, \lfloor \gamma \sqrt{n} \rfloor\}}(n)$ when $0 < \gamma < 1$. -/
theorem exists_log_restrictedCount_Icc_sqrt_bounds {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ N₀ : ℕ, ∀ n > N₀,
      1 ≤ restrictedCount (Set.Icc 1 ⌊γ * Real.sqrt n⌋₊) n ∧
      (2 * γ * Real.log (1 / γ) + γ / 2) * Real.sqrt n ≤
        Real.log (restrictedCount (Set.Icc 1 ⌊γ * Real.sqrt n⌋₊) n : ℝ) ∧
      Real.log (restrictedCount (Set.Icc 1 ⌊γ * Real.sqrt n⌋₊) n : ℝ) ≤
        (2 * γ * Real.log (1 / γ) + 4 * γ) * Real.sqrt n :=
  Nat.Partition.exists_log_restrictedCount_Icc_sqrt_bounds hγ0 hγ1

/-- Uniform quantitative Szekeres bounds (``) over
$\gamma \in [\gamma_0, 1)$ for $\gamma_0 > 0$. -/
theorem exists_log_restrictedCount_Icc_sqrt_bounds_uniform {γ₀ : ℝ} (hγ0 : 0 < γ₀) :
    ∃ N₀ : ℕ, ∀ ⦃γ : ℝ⦄, γ₀ ≤ γ → γ < 1 → ∀ n > N₀,
      1 ≤ restrictedCount (Set.Icc 1 ⌊γ * Real.sqrt n⌋₊) n ∧
      (2 * γ * Real.log (1 / γ) + γ / 2) * Real.sqrt n ≤
        Real.log (restrictedCount (Set.Icc 1 ⌊γ * Real.sqrt n⌋₊) n : ℝ) ∧
      Real.log (restrictedCount (Set.Icc 1 ⌊γ * Real.sqrt n⌋₊) n : ℝ) ≤
        (2 * γ * Real.log (1 / γ) + 4 * γ) * Real.sqrt n :=
  Nat.Partition.exists_log_restrictedCount_Icc_sqrt_bounds_uniform hγ0

/-- Quantitative Dixmier–Nicolas lower bound on truncated large-part intervals (the `Furthermore`
part of ``) for $p_{\{\lceil \lambda \sqrt{n} \rceil, \dots,
\lfloor \varepsilon n \rfloor\}}(n)$. -/
theorem exists_le_log_restrictedCount_Icc_ceil_sqrt_floor_mul {ε : ℝ} (hε0 : 0 < ε) :
    ∃ lam₀ ≥ Real.exp (Real.exp 1), ∀ ⦃lam : ℝ⦄, lam₀ ≤ lam →
      ∃ N₁ : ℕ, ∀ n > N₁,
        1 ≤ restrictedCount (Set.Icc ⌈lam * Real.sqrt n⌉₊ ⌊ε * n⌋₊) n ∧
        (2 * Real.log lam - 3 * Real.log (Real.log lam)) / lam * Real.sqrt n ≤
          Real.log (restrictedCount (Set.Icc ⌈lam * Real.sqrt n⌉₊ ⌊ε * n⌋₊) n : ℝ) :=
  Nat.Partition.exists_le_log_restrictedCount_Icc_ceil_sqrt_floor_mul hε0

end PreliminaryRecalls

/-! ### 2. Two-Sided Dixmier–Nicolas Sandwich -/

section DixmierNicolasSandwich

/-- Whenever $1 \in A$, every $n \in \mathbb{N}$ has at least one partition with parts in $A$. -/
theorem one_le_restrictedCount_of_one_mem {A : Set ℕ} (h1 : 1 ∈ A) (n : ℕ) :
    1 ≤ restrictedCount A n :=
  (restrictedCount_singleton_one n).symm.trans_le
    (restrictedCount_mono (Set.singleton_subset_iff.mpr h1) n)

private lemma log_two_pow_lt {k : ℕ} (hk : 1 ≤ k) : Real.log ((2 : ℝ) ^ k) < k := by
  have h2e : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlog2 : Real.log 2 < 1 := (Real.log_lt_log (by norm_num) h2e).trans_eq (Real.log_exp 1)
  have hk_pos : (0 : ℝ) < k := by positivity
  rw [Real.log_pow]
  nlinarith

/-- For every positive real $x > 0$, $\log x \le x$. -/
theorem log_pos_le_self {x : ℝ} (hx : 0 < x) : Real.log x ≤ x :=
  (Real.log_le_sub_one_of_pos hx).trans (by linarith)

/-- For every positive integer $k \ge 1$, $\log k \le 2 \sqrt{k}$. -/
theorem log_nat_le_two_mul_sqrt {k : ℕ} (hk : 1 ≤ k) :
    Real.log (k : ℝ) ≤ 2 * Real.sqrt k := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hsq : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt k) := by
    conv_lhs => rw [← Real.sq_sqrt hk_pos.le]
    rw [Real.log_pow]; ring
  linarith [log_pos_le_self (Real.sqrt_pos.mpr hk_pos)]

/-- Combined quantitative Dixmier–Nicolas lower and upper bounds (``,
`\eqref{Thm - a result of [2]}`) for partitions with parts at least
$\lceil \lambda \sqrt{n} \rceil$: there exists $\lambda_0 \ge e^e$ such that for every
$\lambda \ge \lambda_0$ and all sufficiently large $n$,
$\frac{2 \log \lambda - 3 \log \log \lambda}{\lambda} \sqrt{n} \le
\log p_{\{\lceil \lambda \sqrt{n} \rceil, \dots, n\}}(n) \le
\frac{2 \log \lambda + 4}{\lambda} \sqrt{n}$. -/
theorem exists_log_restrictedCount_Icc_ceil_sqrt_sandwich :
    ∃ lam₀ ≥ Real.exp (Real.exp 1), ∀ ⦃lam : ℝ⦄, lam₀ ≤ lam →
      ∃ n₃ : ℕ, ∀ n > n₃,
        1 ≤ restrictedCount (Set.Icc ⌈lam * Real.sqrt n⌉₊ n) n ∧
        (2 * Real.log lam - 3 * Real.log (Real.log lam)) / lam * Real.sqrt n ≤
          Real.log (restrictedCount (Set.Icc ⌈lam * Real.sqrt n⌉₊ n) n : ℝ) ∧
        Real.log (restrictedCount (Set.Icc ⌈lam * Real.sqrt n⌉₊ n) n : ℝ) ≤
          (2 * Real.log lam + 4) / lam * Real.sqrt n := by
  obtain ⟨lam₀, hlam₀, hlow_all⟩ :=
    Nat.Partition.exists_le_log_restrictedCount_Icc_ceil_sqrt_floor_mul (ε := 1) zero_lt_one
  refine ⟨lam₀, hlam₀, fun lam hlam ↦ ?_⟩
  have hgt1 : 1 < lam :=
    (by simpa using Real.exp_lt_exp.mpr (Real.exp_pos 1) :
      (1 : ℝ) < Real.exp (Real.exp 1)).trans_le (hlam₀.trans hlam)
  obtain ⟨N₁, hN₁⟩ := hlow_all hlam
  obtain ⟨N₀, hN₀⟩ := exists_log_restrictedCount_Icc_ceil_sqrt_le hgt1
  refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
  obtain ⟨hpos, hlo⟩ := hN₁ n (lt_of_le_of_lt (le_max_right _ _) hn)
  have hfl : ⌊(1 : ℝ) * (n : ℝ)⌋₊ = n := by rw [one_mul, Nat.floor_natCast]
  rw [hfl] at hpos hlo
  exact ⟨hpos, hlo, hN₀ n (lt_of_le_of_lt (le_max_left _ _) hn)⟩

end DixmierNicolasSandwich

/-! ### 3. Bridge-Interval Lower Bound via Padded Weak Compositions -/

section BridgeIntervalLowerBound

private lemma choose_le_restrictedCount_insert_one_Icc {n B U K m : ℕ}
    (hn : 2 ≤ n) (hB : 1 ≤ B) (hBU : n + B - 1 ≤ U) (hsum : K * (n + B - 1) ≤ m) :
    (K + B - 1).choose K ≤ restrictedCount (insert 1 (Set.Icc n U)) m := by
  let S : Set (Fin B → ℕ) := {x : Fin B → ℕ | ∑ i, x i = K}
  let ms : (Fin B → ℕ) → Multiset ℕ := fun x ↦ ∑ i : Fin B, Multiset.replicate (x i) (n + i.1)
  have hms_sum : ∀ x : Fin B → ℕ, (ms x).sum = ∑ i : Fin B, x i * (n + i.1) := fun x ↦ by
    classical
    dsimp only [ms]
    refine Finset.induction_on (Finset.univ : Finset (Fin B)) (by simp) fun i s hi ih ↦ ?_
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Multiset.sum_add, Multiset.sum_replicate,
      smul_eq_mul, ih]
  have hms_le : ∀ x ∈ S, (ms x).sum ≤ m := fun x hx ↦ by
    have hxK : ∑ i : Fin B, x i = K := hx
    calc (ms x).sum = ∑ i : Fin B, x i * (n + i.1) := hms_sum x
      _ ≤ ∑ i : Fin B, x i * (n + B - 1) :=
          Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left (x i) (by omega)
      _ = K * (n + B - 1) := by rw [← Finset.sum_mul, hxK]
      _ ≤ m := hsum
  have hms_mem : ∀ (x : Fin B → ℕ) {a : ℕ}, a ∈ ms x → a ∈ Set.Icc n U := fun x {a} ha ↦ by
    have hc : 0 < (ms x).count a := Multiset.count_pos.mpr ha
    dsimp only [ms] at hc; rw [Multiset.count_sum'] at hc
    have hex : ∃ i : Fin B, 0 < (Multiset.replicate (x i) (n + i.1)).count a := by
      by_contra! h0
      have hz : ∑ i : Fin B, (Multiset.replicate (x i) (n + i.1)).count a = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Nat.le_zero.mp (h0 i)
      omega
    obtain ⟨i, hi⟩ := hex
    have ha_eq : a = n + i.1 := Multiset.eq_of_mem_replicate (Multiset.count_pos.mp hi)
    exact ⟨by omega, by omega⟩
  have hms_count : ∀ (x : Fin B → ℕ) (j : Fin B), (ms x).count (n + j.1) = x j := fun x j ↦ by
    dsimp only [ms]; rw [Multiset.count_sum']
    have hcongr : ∑ i : Fin B, (Multiset.replicate (x i) (n + i.1)).count (n + j.1) =
        ∑ i : Fin B, if i = j then x i else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Multiset.count_replicate]; simp [Fin.val_inj]
    rw [hcongr]; simp
  let g : (Fin B → ℕ) → Nat.Partition m := fun x ↦
    if hs : (ms x).sum ≤ m then
      ⟨ms x + Multiset.replicate (m - (ms x).sum) 1,
        fun {a} ha ↦ (Multiset.mem_add.mp ha).elim
          (fun h ↦ by have hI := (hms_mem x h).1; omega)
          (fun h ↦ by rw [Multiset.eq_of_mem_replicate h]; exact Nat.one_pos),
        by rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; omega⟩
    else indiscrete m
  have hinj : Set.InjOn g S := fun x₁ hx₁ x₂ hx₂ hEq ↦ funext fun j ↦ by
    have hs₁ := hms_le x₁ hx₁; have hs₂ := hms_le x₂ hx₂
    have hparts := congrArg (fun p : Nat.Partition m ↦ p.parts.count (n + j.1)) hEq
    simp only [g, hs₁, hs₂, ↓reduceDIte, Multiset.count_add, hms_count,
      Multiset.count_replicate, show (1 : ℕ) ≠ n + j.1 by omega, ↓reduceIte, add_zero] at hparts
    exact hparts
  have hmaps :
      g '' S ⊆ {p : Nat.Partition m | ∀ a ∈ p.parts, a ∈ insert 1 (Set.Icc n U)} := by
    rintro _ ⟨x, hx, rfl⟩ a ha
    have hs := hms_le x hx
    simp only [g, hs, ↓reduceDIte] at ha
    rcases Multiset.mem_add.mp ha with ha | ha
    · exact Set.mem_insert_of_mem 1 (hms_mem x ha)
    · rw [Multiset.eq_of_mem_replicate ha]; exact Set.mem_insert 1 _
  rw [Nat.choose_symm_of_eq_add (by omega : K + B - 1 = K + (B - 1)),
    ← ncard_weakCompositions_fin hB K, ← hinj.ncard_image, restrictedCount_def]
  exact Set.ncard_le_ncard hmaps (Set.toFinite _)

/-- Bridge-interval lower bound for restricted partitions (``, `\eqref{lemma 3.1}`): for every
$0 < \alpha < 1$, there exists $n_1 \in \mathbb{N}$ such
that for all $n > n_1$ and all $m \in \mathbb{N}$ satisfying $16 \alpha n^2 \le m \le \alpha n^4 /
16$,
setting $A := \{1\} \cup \{n, \dots, \lfloor \alpha n^2 \rfloor\}$, we have $p_A(m) \ge 1$ and
$\log p_A(m) \ge (2 \log(1 / \alpha) - 8) \sqrt{\alpha m}$. -/
theorem exists_le_log_restrictedCount_insert_one_Icc {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ n₁ : ℕ, ∀ n > n₁, ∀ m : ℕ,
      16 * α * (n : ℝ) ^ 2 ≤ (m : ℝ) → (m : ℝ) ≤ α * (n : ℝ) ^ 4 / 16 →
        1 ≤ restrictedCount (insert 1 (Set.Icc n ⌊α * (n : ℝ) ^ 2⌋₊)) m ∧
        (2 * Real.log (1 / α) - 8) * Real.sqrt (α * (m : ℝ)) ≤
          Real.log (restrictedCount (insert 1 (Set.Icc n ⌊α * (n : ℝ) ^ 2⌋₊)) m : ℝ) := by
  by_cases hcoef : 2 * Real.log (1 / α) - 8 ≤ 0
  · refine ⟨0, fun n _ m _ _ ↦ ?_⟩
    have hpos := one_le_restrictedCount_of_one_mem
      (Set.mem_insert 1 (Set.Icc n ⌊α * (n : ℝ) ^ 2⌋₊)) m
    exact ⟨hpos, (mul_nonpos_of_nonpos_of_nonneg hcoef (Real.sqrt_nonneg _)).trans
      (Real.log_nonneg (by exact_mod_cast hpos))⟩
  · push Not at hcoef
    let n₁ : ℕ := max 2 ⌈max (4 / α ^ 2) (Real.log (1 / α) / (8 * α))⌉₊
    refine ⟨n₁, fun n hn m hm_lo hm_hi ↦ ?_⟩
    have hn2 : 2 ≤ n := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hn)
    have hn_max : max (4 / α ^ 2) (Real.log (1 / α) / (8 * α)) < (n : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast lt_of_le_of_lt (le_max_right _ _) hn)
    have hn_α2 : 4 / α ^ 2 < (n : ℝ) := (le_max_left _ _).trans_lt hn_max
    have hn_log : Real.log (1 / α) / (8 * α) < (n : ℝ) := (le_max_right _ _).trans_lt hn_max
    have hn_pos : (0 : ℝ) < n := by positivity
    have hαn2 : 4 < α ^ 2 * (n : ℝ) := by
      linarith [(div_lt_iff₀ (by positivity : 0 < α ^ 2)).mp hn_α2]
    have hαn : 4 < α * (n : ℝ) := by nlinarith [hαn2, hα1]
    have hm_pos : (0 : ℝ) < m := by nlinarith [hm_lo, hαn, hn_pos]
    set k := ⌊2 * Real.sqrt (α * (m : ℝ))⌋₊
    set r := ⌊Real.sqrt ((m : ℝ) / (16 * α))⌋₊
    set U := ⌊α * (n : ℝ) ^ 2⌋₊
    have hsq_ge : 4 * α * (n : ℝ) ≤ Real.sqrt (α * (m : ℝ)) := by
      have h1 : (4 * α * (n : ℝ)) ^ 2 ≤ α * (m : ℝ) := by nlinarith [hm_lo, hα0]
      exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt h1)
    have hk1 : 1 ≤ k := Nat.le_floor (by push_cast; linarith)
    have hk_le : (k : ℝ) ≤ 2 * Real.sqrt (α * (m : ℝ)) := Nat.floor_le (by positivity)
    have hk_gt : 2 * Real.sqrt (α * (m : ℝ)) - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
    have hr_le : (r : ℝ) ≤ Real.sqrt ((m : ℝ) / (16 * α)) := Nat.floor_le (by positivity)
    have hr_gt : Real.sqrt ((m : ℝ) / (16 * α)) - 1 < (r : ℝ) := Nat.sub_one_lt_floor _
    have hprod_sq :
        2 * Real.sqrt (α * (m : ℝ)) * Real.sqrt ((m : ℝ) / (16 * α)) = (m : ℝ) / 2 := by
      calc 2 * Real.sqrt (α * (m : ℝ)) * Real.sqrt ((m : ℝ) / (16 * α))
          = 2 * Real.sqrt ((α * (m : ℝ)) * ((m : ℝ) / (16 * α))) := by
            rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
        _ = 2 * Real.sqrt (((m : ℝ) / 4) ^ 2) := by congr 2; field_simp [hα0.ne']; ring
        _ = (m : ℝ) / 2 := by rw [Real.sqrt_sq (by positivity)]; ring
    have hchoose_le : (k + r).choose k ≤ restrictedCount (insert 1 (Set.Icc n U)) m := by
      rcases le_total (m : ℝ) (4 * α ^ 3 * (n : ℝ) ^ 4) with hcase1 | hcase2
      · have hr_ub : Real.sqrt ((m : ℝ) / (16 * α)) ≤ α * (n : ℝ) ^ 2 / 2 := by
          have h1 : (m : ℝ) / (16 * α) ≤ (α * (n : ℝ) ^ 2 / 2) ^ 2 := by
            rw [div_le_iff₀ (by positivity)]; nlinarith [hcase1, hα0]
          exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
        have hBU : n + (r + 1) - 1 ≤ U := by
          rw [show n + (r + 1) - 1 = n + r by omega]
          exact Nat.le_floor (by push_cast; nlinarith [hr_le, hr_ub, hαn, hn_pos])
        have hkm : k * (n + (r + 1) - 1) ≤ m := by
          rw [show n + (r + 1) - 1 = n + r by omega]
          have hkn : 2 * Real.sqrt (α * (m : ℝ)) * (n : ℝ) ≤ (m : ℝ) / 2 := by
            have hsq : (4 * Real.sqrt (α * (m : ℝ)) * (n : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 := by
              calc (4 * Real.sqrt (α * (m : ℝ)) * (n : ℝ)) ^ 2
                  = 16 * (α * (m : ℝ)) * (n : ℝ) ^ 2 := by
                    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
                _ ≤ (m : ℝ) ^ 2 := by nlinarith [hm_lo, hm_pos]
            linarith [(Real.sqrt_sq (by positivity)).symm.trans_le
              ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hm_pos.le))]
          have hreal : ((k * (n + r) : ℕ) : ℝ) ≤ (m : ℝ) := by
            push_cast
            calc (k : ℝ) * ((n : ℝ) + (r : ℝ))
                ≤ 2 * Real.sqrt (α * (m : ℝ)) *
                    ((n : ℝ) + Real.sqrt ((m : ℝ) / (16 * α))) :=
                  mul_le_mul hk_le (by linarith) (by positivity) (by positivity)
              _ ≤ (m : ℝ) := by linarith
          exact_mod_cast hreal
        have hch := choose_le_restrictedCount_insert_one_Icc hn2 (Nat.succ_pos r) hBU hkm
        rwa [show k + (r + 1) - 1 = k + r by omega] at hch
      · have hm_ge_inv : (n : ℝ) ^ 2 / (4 * α) ≤ (m : ℝ) := by
          have h1 : (n : ℝ) ^ 2 / (4 * α) ≤ 4 * α ^ 3 * (n : ℝ) ^ 4 := by
            rw [div_le_iff₀ (by positivity)]
            have h2 : 1 ≤ 16 * α ^ 4 * (n : ℝ) ^ 2 := by nlinarith [hαn2]
            nlinarith [h2, hn_pos]
          exact h1.trans hcase2
        have hk_ub : 2 * Real.sqrt (α * (m : ℝ)) ≤ α * (n : ℝ) ^ 2 / 2 := by
          have h1 : α * (m : ℝ) ≤ (α * (n : ℝ) ^ 2 / 4) ^ 2 := by nlinarith [hm_hi, hα0]
          linarith [(Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))]
        have hBU : n + (k + 1) - 1 ≤ U := by
          rw [show n + (k + 1) - 1 = n + k by omega]
          exact Nat.le_floor (by push_cast; nlinarith [hk_le, hk_ub, hαn, hn_pos])
        have hrm : r * (n + (k + 1) - 1) ≤ m := by
          rw [show n + (k + 1) - 1 = n + k by omega]
          have hrn : Real.sqrt ((m : ℝ) / (16 * α)) * (n : ℝ) ≤ (m : ℝ) / 2 := by
            have hsq : (2 * Real.sqrt ((m : ℝ) / (16 * α)) * (n : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 := by
              calc (2 * Real.sqrt ((m : ℝ) / (16 * α)) * (n : ℝ)) ^ 2
                  = 4 * ((m : ℝ) / (16 * α)) * (n : ℝ) ^ 2 := by
                    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
                _ = (m : ℝ) * ((n : ℝ) ^ 2 / (4 * α)) := by field_simp [hα0.ne']; ring
                _ ≤ (m : ℝ) ^ 2 :=
                  (mul_le_mul_of_nonneg_left hm_ge_inv hm_pos.le).trans_eq (sq (m : ℝ)).symm
            linarith [(Real.sqrt_sq (by positivity)).symm.trans_le
              ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hm_pos.le))]
          have hreal : ((r * (n + k) : ℕ) : ℝ) ≤ (m : ℝ) := by
            push_cast
            calc (r : ℝ) * ((n : ℝ) + (k : ℝ))
                ≤ Real.sqrt ((m : ℝ) / (16 * α)) *
                    ((n : ℝ) + 2 * Real.sqrt (α * (m : ℝ))) :=
                  mul_le_mul hr_le (by linarith) (by positivity) (by positivity)
              _ ≤ (m : ℝ) := by linarith
          exact_mod_cast hreal
        have hch := choose_le_restrictedCount_insert_one_Icc hn2 (Nat.succ_pos k) hBU hrm
        have hsymm : (r + (k + 1) - 1).choose r = (k + r).choose k := by
          rw [show r + (k + 1) - 1 = k + r by omega]
          exact Nat.choose_symm_of_eq_add (by omega)
        rwa [hsymm] at hch
    have hpos_cnt : 1 ≤ restrictedCount (insert 1 (Set.Icc n U)) m :=
      (Nat.succ_le_of_lt (Nat.choose_pos (Nat.le_add_right k r))).trans hchoose_le
    refine ⟨hpos_cnt, ?_⟩
    have hk_pos : (0 : ℝ) < k := by positivity
    have hkr_gt : Real.sqrt ((m : ℝ) / (16 * α)) ≤ ((k + r : ℕ) : ℝ) := by
      have hk1_r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      push_cast; linarith
    have hratio : 1 / (8 * α) ≤ ((k + r : ℕ) : ℝ) / k := by
      have hs16 : Real.sqrt 16 = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hident : Real.sqrt ((m : ℝ) / (16 * α)) / (2 * Real.sqrt (α * (m : ℝ))) =
          1 / (8 * α) := by
        rw [Real.sqrt_div hm_pos.le, Real.sqrt_mul hα0.le,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), hs16]
        have hsm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
        have hsα : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα0).ne'
        field_simp [hsm, hsα]
        rw [Real.sq_sqrt hα0.le]; ring
      rw [← hident]
      exact (div_le_div_of_nonneg_left (by positivity) hk_pos hk_le).trans
        (div_le_div_of_nonneg_right hkr_gt hk_pos.le)
    have hpow_le : (1 / (8 * α)) ^ k ≤ (restrictedCount (insert 1 (Set.Icc n U)) m : ℝ) :=
      (pow_le_pow_left₀ (by positivity) hratio k).trans
        ((Real.div_pow_le_choose hk1 (Nat.le_add_right k r)).trans (by exact_mod_cast hchoose_le))
    have hlog8 : Real.log 8 < 3 := by
      simpa [show (8 : ℝ) = 2 ^ 3 by norm_num] using log_two_pow_lt (k := 3) (by decide)
    have hlog_8α : Real.log (1 / α) - 3 ≤ Real.log (1 / (8 * α)) := by
      have hdiv : 1 / (8 * α) = (1 / α) / 8 := by ring
      rw [hdiv, Real.log_div (one_div_pos.mpr hα0).ne' (by norm_num : (8 : ℝ) ≠ 0)]
      linarith
    have hlog_pos : 0 < Real.log (1 / α) - 3 := by linarith
    have hexcess : Real.log (1 / α) - 3 ≤ 2 * Real.sqrt (α * (m : ℝ)) := by
      linarith [(div_lt_iff₀ (by positivity : 0 < 8 * α)).mp hn_log]
    have hlog_pow := Real.log_le_log (by positivity) hpow_le
    rw [Real.log_pow] at hlog_pow
    have hprod : (2 * Real.sqrt (α * (m : ℝ)) - 1) * (Real.log (1 / α) - 3) ≤
        (k : ℝ) * Real.log (1 / (8 * α)) :=
      (mul_le_mul_of_nonneg_right hk_gt.le hlog_pos.le).trans
        (mul_le_mul_of_nonneg_left hlog_8α hk_pos.le)
    linarith

end BridgeIntervalLowerBound

/-! ### 4. Scale-Gap Block Lower Bounds -/

section BlockLowerBounds

/-- For $0 < \alpha < 1$ with $4 \le \log \log(1 / \alpha)$, we have $16 < \log(1 / \alpha)$. -/
theorem sixteen_lt_log_inv_of_log_log_ge_four {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (h : 4 ≤ Real.log (Real.log (1 / α))) : 16 < Real.log (1 / α) := by
  have hl_pos : 0 < Real.log (1 / α) := Real.log_pos (by rw [one_lt_div hα0]; exact hα1)
  have he4_le : Real.exp 4 ≤ Real.log (1 / α) :=
    (Real.exp_le_exp.mpr h).trans_eq (Real.exp_log hl_pos)
  have h2e : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have he4_gt : (16 : ℝ) < Real.exp 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ < Real.exp 1 ^ 4 := pow_lt_pow_left₀ h2e (by norm_num) (by norm_num)
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  exact he4_gt.trans_le he4_le

/-- Convolution comparison between initial-segment partitions and $\{1\} \cup \{s, \dots, U\}$:
for $2 \le s \le U$ and any $m_1 \in \mathbb{N}$,
$p_{\{1, \dots, U\}}(m_1) \le (m_1 + 1)^s p_{\{1\} \cup \{s, \dots, U\}}(m_1)$. -/
theorem restrictedCount_Icc_one_le_pow_mul_insert_one {s U : ℕ} (hs2 : 2 ≤ s) (hsU : s ≤ U)
    (m₁ : ℕ) :
    restrictedCount (Set.Icc 1 U) m₁ ≤
      (m₁ + 1) ^ s * restrictedCount (insert 1 (Set.Icc s U)) m₁ := by
  let A₁ : Set ℕ := Set.Icc 2 (s - 1)
  let A₂ : Set ℕ := insert 1 (Set.Icc s U)
  have hunion : Set.Icc 1 U = A₁ ∪ A₂ := by
    ext x; simp only [A₁, A₂, Set.mem_union, Set.mem_Icc, Set.mem_insert_iff]; omega
  have hdisj : Disjoint (A₁ \ {0}) (A₂ \ {0}) := by
    rw [Set.disjoint_left]
    rintro x ⟨hx1, _⟩ ⟨hx2, _⟩
    simp only [A₁, A₂, Set.mem_Icc, Set.mem_insert_iff] at hx1 hx2; omega
  have hA₁_coe : A₁ = (Finset.Icc 2 (s - 1) : Set ℕ) := (Finset.coe_Icc 2 (s - 1)).symm
  have hA₁_card : (Finset.Icc 2 (s - 1)).card = s - 2 := by rw [Nat.card_Icc]; omega
  rw [hunion, restrictedCount_union_eq_sum hdisj m₁]
  calc ∑ j ∈ Finset.range (m₁ + 1), restrictedCount A₁ j * restrictedCount A₂ (m₁ - j)
      ≤ ∑ _j ∈ Finset.range (m₁ + 1), (m₁ + 1) ^ (s - 2) * restrictedCount A₂ m₁ := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjm : j ≤ m₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 : restrictedCount A₁ j ≤ (m₁ + 1) ^ (s - 2) := by
          rw [hA₁_coe]
          exact (restrictedCount_finset_le_pow _ j).trans
            (hA₁_card ▸ Nat.pow_le_pow_left (Nat.add_le_add_right hjm 1) (s - 2))
        exact Nat.mul_le_mul h1 (restrictedCount_insert_one_mono (Set.Icc s U) (Nat.sub_le m₁ j))
    _ = (m₁ + 1) * ((m₁ + 1) ^ (s - 2) * restrictedCount A₂ m₁) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ = (m₁ + 1) ^ (s - 1) * restrictedCount A₂ m₁ := by
        rw [← mul_assoc, ← pow_succ', show s - 2 + 1 = s - 1 by omega]
    _ ≤ (m₁ + 1) ^ s * restrictedCount A₂ m₁ :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos m₁) (by omega))

/-- Szekeres block lower bound for $\{1\} \cup \{s, \dots, \lfloor \alpha s^2 \rfloor\}$ at the
logarithmic slice $m_1 = \lfloor m / \log(1 / \alpha) \rfloor$. -/
theorem log_restrictedCount_insert_one_block_ge_szekeres {α : ℝ} {s m N_Sz : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hlog_log : 4 ≤ Real.log (Real.log (1 / α)))
    (hsq_α : Real.sqrt α ≤ 1 / 100)
    (hs_ge : (12 / α) ^ 2 ≤ (s : ℝ))
    (hm_lo : α * ((s ^ 2 : ℕ) : ℝ) ^ 2 / 16 ≤ (m : ℝ))
    (hm_hi : (m : ℝ) ≤ 16 * α * ((s ^ 2 : ℕ) : ℝ) ^ 2)
    (hδm_ge2 : 2 ≤ (1 / Real.log (1 / α)) * (m : ℝ))
    (hN_Sz : ∀ ⦃γ : ℝ⦄, Real.sqrt (α / (16 * (1 / Real.log (1 / α)))) ≤ γ → γ < 1 →
      ∀ n > N_Sz,
        1 ≤ restrictedCount (Set.Icc 1 ⌊γ * Real.sqrt n⌋₊) n ∧
        (2 * γ * Real.log (1 / γ) + γ / 2) * Real.sqrt n ≤
          Real.log (restrictedCount (Set.Icc 1 ⌊γ * Real.sqrt n⌋₊) n : ℝ) ∧
        Real.log (restrictedCount (Set.Icc 1 ⌊γ * Real.sqrt n⌋₊) n : ℝ) ≤
          (2 * γ * Real.log (1 / γ) + 4 * γ) * Real.sqrt n)
    (hm₁_gt : N_Sz < ⌊(1 / Real.log (1 / α)) * (m : ℝ)⌋₊) :
    let δ := 1 / Real.log (1 / α)
    let m₁ := ⌊δ * (m : ℝ)⌋₊
    let N := s ^ 2
    1 ≤ restrictedCount (insert 1 (Set.Icc s ⌊α * (N : ℝ)⌋₊)) m₁ ∧
      (Real.log (1 / α) - 4 * Real.log (Real.log (1 / α))) * (α * (N : ℝ)) ≤
        Real.log (restrictedCount (insert 1 (Set.Icc s ⌊α * (N : ℝ)⌋₊)) m₁ : ℝ) := by
  intro δ m₁ N
  have hpos_ins :=
    one_le_restrictedCount_of_one_mem (Set.mem_insert 1 (Set.Icc s ⌊α * (N : ℝ)⌋₊)) m₁
  refine ⟨hpos_ins, ?_⟩
  have hlog_gt16 := sixteen_lt_log_inv_of_log_log_ge_four hα0 hα1 hlog_log
  have hlog_inv_pos : 0 < Real.log (1 / α) := by linarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp only [δ]; rw [div_le_div_iff₀ hlog_inv_pos (by norm_num)]; linarith
  have hs_ge144 : (144 : ℝ) ≤ (s : ℝ) := by
    have h12 : (12 : ℝ) < 12 / α := by rw [lt_div_iff₀ hα0]; linarith
    nlinarith [h12, hs_ge]
  have hs2 : 2 ≤ s := by exact_mod_cast (show (2 : ℝ) ≤ s by linarith)
  have hs_pos : (0 : ℝ) < s := by positivity
  have hN_cast : (N : ℝ) = (s : ℝ) ^ 2 := by dsimp only [N]; push_cast; rfl
  have hN_pos : (0 : ℝ) < N := by rw [hN_cast]; positivity
  have h12_sq : 12 / α ≤ Real.sqrt s :=
    (Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 12 / α)).symm.trans_le (Real.sqrt_le_sqrt hs_ge)
  have hs_le_floor : s ≤ ⌊α * (N : ℝ)⌋₊ := by
    refine Nat.le_floor ?_
    have hsq_le_s : Real.sqrt s ≤ (s : ℝ) := by
      have h1 : Real.sqrt s * 1 ≤ Real.sqrt s * Real.sqrt s :=
        mul_le_mul_of_nonneg_left (by
          simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ s)) (Real.sqrt_nonneg s)
      linarith [Real.mul_self_sqrt hs_pos.le]
    have h1 : 12 ≤ (s : ℝ) * α := (div_le_iff₀ hα0).mp (h12_sq.trans hsq_le_s)
    rw [hN_cast]; nlinarith [h1, hs_ge144]
  have hm₁_ge2 : 2 ≤ m₁ := Nat.le_floor (by push_cast; exact hδm_ge2)
  have hm₁_pos : (0 : ℝ) < m₁ := by positivity
  have hm₁_le : (m₁ : ℝ) ≤ δ * (m : ℝ) := Nat.floor_le (by positivity)
  have hm₁_gt_sub : δ * (m : ℝ) - 1 < (m₁ : ℝ) := Nat.sub_one_lt_floor _
  have hm₁_ge_half : (1 / 2 : ℝ) * (δ * (m : ℝ)) ≤ (m₁ : ℝ) := by linarith
  have hm₁_lb : δ * α * (N : ℝ) ^ 2 / 32 ≤ (m₁ : ℝ) := by
    calc δ * α * (N : ℝ) ^ 2 / 32 = (1 / 2) * (δ * (α * (N : ℝ) ^ 2 / 16)) := by ring
      _ ≤ (1 / 2) * (δ * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_lo hδ_pos.le) (by norm_num)
      _ ≤ (m₁ : ℝ) := hm₁_ge_half
  set γ : ℝ := α * (N : ℝ) / Real.sqrt (m₁ : ℝ)
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hγ_mul : γ * Real.sqrt (m₁ : ℝ) = α * (N : ℝ) :=
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hm₁_pos).ne'
  have hfl_eq : ⌊γ * Real.sqrt (m₁ : ℝ)⌋₊ = ⌊α * (N : ℝ)⌋₊ := by rw [hγ_mul]
  have hγ_lo : Real.sqrt (α / (16 * δ)) ≤ γ := by
    have hm₁_ub : (m₁ : ℝ) ≤ (4 * Real.sqrt (δ * α) * (N : ℝ)) ^ 2 := by
      calc (m₁ : ℝ) ≤ δ * (m : ℝ) := hm₁_le
        _ ≤ δ * (16 * α * (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hm_hi hδ_pos.le
        _ = (4 * Real.sqrt (δ * α) * (N : ℝ)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hsq_ub : Real.sqrt (m₁ : ℝ) ≤ 4 * Real.sqrt (δ * α) * (N : ℝ) :=
      (Real.sqrt_le_sqrt hm₁_ub).trans_eq (Real.sqrt_sq (by positivity))
    have hs16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hident :
        Real.sqrt (α / (16 * δ)) = α * (N : ℝ) / (4 * Real.sqrt (δ * α) * (N : ℝ)) := by
      rw [Real.sqrt_div hα0.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16),
        Real.sqrt_mul hδ_pos.le, hs16]
      have hsα : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα0).ne'
      have hsδ : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ_pos).ne'
      field_simp [hsα, hsδ, hN_pos.ne']
      rw [Real.sq_sqrt hα0.le]
    rw [hident]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_ub
  have hγ_hi : γ < 1 := by
    have hγ2_le : γ ^ 2 ≤ 32 * α / δ := by
      dsimp only [γ]
      rw [div_pow, Real.sq_sqrt hm₁_pos.le]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hm₁_lb).trans_eq
        (by field_simp [hα0.ne', hδ_pos.ne', hN_pos.ne'])
    have hlog_ub : Real.log (1 / α) ≤ 2 / Real.sqrt α := by
      have h1 : Real.log (1 / α) = 2 * Real.log (1 / Real.sqrt α) := by
        rw [show 1 / α = (1 / Real.sqrt α) ^ 2 by
          rw [div_pow, one_pow, Real.sq_sqrt hα0.le], Real.log_pow]
        ring
      have h2 := log_pos_le_self (one_div_pos.mpr (Real.sqrt_pos.mpr hα0))
      rw [h1]
      calc 2 * Real.log (1 / Real.sqrt α) ≤ 2 * (1 / Real.sqrt α) := by linarith
        _ = 2 / Real.sqrt α := by ring
    have h32_lt1 : 32 * α / δ < 1 := by
      have h1 : 32 * α / δ = 32 * α * Real.log (1 / α) := by
        dsimp only [δ]; field_simp [hlog_inv_pos.ne']
      have h2 : 32 * α * Real.log (1 / α) ≤ 64 * Real.sqrt α := by
        calc 32 * α * Real.log (1 / α)
            ≤ 32 * α * (2 / Real.sqrt α) := mul_le_mul_of_nonneg_left hlog_ub (by positivity)
          _ = 64 * Real.sqrt α := by
              have hsα : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα0).ne'
              field_simp [hsα]; rw [Real.sq_sqrt hα0.le]; ring
      linarith
    by_contra! hge1
    have h1_sq : (1 : ℝ) ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ zero_le_one hge1 2
    linarith only [h1_sq, hγ2_le, h32_lt1]
  obtain ⟨hpos_Icc, hlo_Icc, _⟩ := hN_Sz hγ_lo hγ_hi m₁ hm₁_gt
  rw [hfl_eq] at hpos_Icc hlo_Icc
  have hlo_simp : 2 * Real.log (1 / γ) * (α * (N : ℝ)) ≤
      Real.log (restrictedCount (Set.Icc 1 ⌊α * (N : ℝ)⌋₊) m₁ : ℝ) := by
    have hrew : (2 * γ * Real.log (1 / γ) + γ / 2) * Real.sqrt (m₁ : ℝ) =
        (2 * Real.log (1 / γ) + 1 / 2) * (γ * Real.sqrt (m₁ : ℝ)) := by ring
    rw [hrew, hγ_mul] at hlo_Icc
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (by positivity : 0 ≤ α * (N : ℝ))]
  have h2log_γ :
      Real.log (1 / α) - 3 * Real.log (Real.log (1 / α)) ≤ 2 * Real.log (1 / γ) := by
    have hinv_γ2 : (1 / α) / (32 * Real.log (1 / α)) ≤ (1 / γ) ^ 2 := by
      have h1 : (1 / γ) ^ 2 = (m₁ : ℝ) / (α ^ 2 * (N : ℝ) ^ 2) := by
        dsimp only [γ]; rw [one_div_div, div_pow, Real.sq_sqrt hm₁_pos.le, mul_pow]
      rw [h1]
      exact (le_of_eq (by dsimp only [δ]; field_simp [hα0.ne', hlog_inv_pos.ne', hN_pos.ne'])).trans
        (div_le_div_of_nonneg_right hm₁_lb (by positivity))
    have hlog_sq := Real.log_le_log (by positivity) hinv_γ2
    rw [Real.log_pow, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) hlog_inv_pos.ne'] at hlog_sq
    have hlog32 : Real.log 32 < 5 := by
      simpa [show (32 : ℝ) = 2 ^ 5 by norm_num] using log_two_pow_lt (k := 5) (by decide)
    push_cast at hlog_sq; linarith
  have hcnt_rel := restrictedCount_Icc_one_le_pow_mul_insert_one hs2 hs_le_floor m₁
  have hlog_rel : Real.log (restrictedCount (Set.Icc 1 ⌊α * (N : ℝ)⌋₊) m₁ : ℝ) ≤
      (s : ℝ) * Real.log ((m₁ : ℝ) + 1) +
        Real.log (restrictedCount (insert 1 (Set.Icc s ⌊α * (N : ℝ)⌋₊)) m₁ : ℝ) := by
    have hreal : (restrictedCount (Set.Icc 1 ⌊α * (N : ℝ)⌋₊) m₁ : ℝ) ≤
        ((m₁ : ℝ) + 1) ^ s *
          (restrictedCount (insert 1 (Set.Icc s ⌊α * (N : ℝ)⌋₊)) m₁ : ℝ) := by
      exact_mod_cast hcnt_rel
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hpos_Icc) hreal
    rwa [Real.log_mul (by positivity) (Nat.cast_pos.mpr hpos_ins).ne', Real.log_pow] at hlog
  have hpen_le : (s : ℝ) * Real.log ((m₁ : ℝ) + 1) ≤
      Real.log (Real.log (1 / α)) * (α * (N : ℝ)) := by
    have hm₁_s6 : (m₁ : ℝ) + 1 ≤ (s : ℝ) ^ 6 := by
      have hδm_le_half := mul_le_mul_of_nonneg_right hδ_le_half (Nat.cast_nonneg m)
      have h1 : (m₁ : ℝ) + 1 ≤ (m : ℝ) := by linarith only [hm₁_le, hδm_ge2, hδm_le_half]
      have hN2 : ((s ^ 2 : ℕ) : ℝ) ^ 2 = (s : ℝ) ^ 4 := by push_cast; ring
      have hm_s4 : (m : ℝ) ≤ 16 * α * (s : ℝ) ^ 4 := by rwa [hN2] at hm_hi
      have h2 : (m : ℝ) ≤ 16 * (s : ℝ) ^ 4 :=
        hm_s4.trans (mul_le_mul_of_nonneg_right (by linarith only [hα1]) (by positivity))
      have h3 : (16 : ℝ) ≤ (s : ℝ) ^ 2 :=
        (by norm_num : (16 : ℝ) ≤ 144 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hs_ge144 2)
      calc (m₁ : ℝ) + 1 ≤ 16 * (s : ℝ) ^ 4 := h1.trans h2
        _ ≤ (s : ℝ) ^ 2 * (s : ℝ) ^ 4 := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = (s : ℝ) ^ 6 := by ring
    have hlog_m1 : Real.log ((m₁ : ℝ) + 1) ≤ 12 * Real.sqrt s := by
      have h1 := Real.log_le_log (by positivity) hm₁_s6
      rw [Real.log_pow, Nat.cast_ofNat] at h1
      linarith only [h1, log_nat_le_two_mul_sqrt (by omega : 1 ≤ s)]
    have h12_mul : 12 * (s : ℝ) * Real.sqrt s ≤ α * (N : ℝ) := by
      have h1 : 12 ≤ Real.sqrt s * α := (div_le_iff₀ hα0).mp h12_sq
      calc 12 * (s : ℝ) * Real.sqrt s = 12 * ((s : ℝ) * Real.sqrt s) := by ring
        _ ≤ Real.sqrt s * α * ((s : ℝ) * Real.sqrt s) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = α * (N : ℝ) := by
            calc Real.sqrt s * α * ((s : ℝ) * Real.sqrt s)
                = α * (s : ℝ) * (Real.sqrt s * Real.sqrt s) := by ring
              _ = α * (N : ℝ) := by rw [Real.mul_self_sqrt hs_pos.le, hN_cast]; ring
    have hs_mul : (s : ℝ) * Real.log ((m₁ : ℝ) + 1) ≤ α * (N : ℝ) :=
      (mul_le_mul_of_nonneg_left hlog_m1 hs_pos.le).trans
        (by rw [show (s : ℝ) * (12 * Real.sqrt s) =
          12 * (s : ℝ) * Real.sqrt s by ring]; exact h12_mul)
    exact hs_mul.trans ((one_mul (α * (N : ℝ))).symm.trans_le
      (mul_le_mul_of_nonneg_right (by linarith only [hlog_log]) (by positivity)))
  have hmul_γ := mul_le_mul_of_nonneg_right h2log_γ (by positivity : 0 ≤ α * (N : ℝ))
  calc (Real.log (1 / α) - 4 * Real.log (Real.log (1 / α))) * (α * (N : ℝ))
      = (Real.log (1 / α) - 3 * Real.log (Real.log (1 / α))) * (α * (N : ℝ)) -
          Real.log (Real.log (1 / α)) * (α * (N : ℝ)) := by ring
    _ ≤ 2 * Real.log (1 / γ) * (α * (N : ℝ)) - (s : ℝ) * Real.log ((m₁ : ℝ) + 1) :=
        sub_le_sub hmul_γ hpen_le
    _ ≤ Real.log (restrictedCount (insert 1 (Set.Icc s ⌊α * (N : ℝ)⌋₊)) m₁ : ℝ) := by
        linarith only [hlo_simp, hlog_rel]

/-- Dixmier–Nicolas block lower bound on $\{N, \dots, \lfloor \alpha N^2 \rfloor\}$ for the
complementary remainder $m_2 = m - \lfloor m / \log(1 / \alpha) \rfloor$. -/
theorem log_restrictedCount_block_ge_dixmier_nicolas {α : ℝ} {N m N_DN : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hlog_log : 4 ≤ Real.log (Real.log (1 / α)))
    (hsq_α : Real.sqrt α ≤ 1 / 100)
    (hN1 : 1 ≤ N)
    (hm_lo : α * (N : ℝ) ^ 2 / 16 ≤ (m : ℝ))
    (hm_hi : (m : ℝ) ≤ 16 * α * (N : ℝ) ^ 2)
    (hN_DN : ∀ ⦃lam : ℝ⦄, 1 / (4 * Real.sqrt α) ≤ lam → lam ≤ Real.sqrt (32 / α) →
      ∀ n > N_DN,
        1 ≤ restrictedCount (Set.Icc ⌈lam * Real.sqrt n⌉₊ ⌊(1 / 32 : ℝ) * n⌋₊) n ∧
        (2 * Real.log lam - 3 * Real.log (Real.log lam)) / lam * Real.sqrt n ≤
          Real.log (restrictedCount (Set.Icc ⌈lam * Real.sqrt n⌉₊ ⌊(1 / 32 : ℝ) * n⌋₊) n : ℝ))
    (hm₂_gt : N_DN < m - ⌊(1 / Real.log (1 / α)) * (m : ℝ)⌋₊) :
    let δ := 1 / Real.log (1 / α)
    let m₂ := m - ⌊δ * (m : ℝ)⌋₊
    let c := (m : ℝ) / (α * (N : ℝ) ^ 2)
    1 ≤ restrictedCount (Set.Icc N ⌊α * (N : ℝ) ^ 2⌋₊) m₂ ∧
      (c * Real.log (1 / α) - 80 * Real.log (Real.log (1 / α))) * (α * (N : ℝ)) ≤
        Real.log (restrictedCount (Set.Icc N ⌊α * (N : ℝ) ^ 2⌋₊) m₂ : ℝ) := by
  intro δ m₂ c
  have hlog_inv_ge16 := sixteen_lt_log_inv_of_log_log_ge_four hα0 hα1 hlog_log
  have hlog_inv_pos : 0 < Real.log (1 / α) := by linarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp only [δ]; rw [div_le_div_iff₀ hlog_inv_pos (by norm_num)]; linarith
  have hN_pos : (0 : ℝ) < N := by positivity
  have hfl_le_m : ⌊δ * (m : ℝ)⌋₊ ≤ m := by
    calc ⌊δ * (m : ℝ)⌋₊ ≤ ⌊(1 : ℝ) * (m : ℝ)⌋₊ :=
          Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m))
      _ = m := by rw [one_mul, Nat.floor_natCast]
  have hm₂_cast : (m₂ : ℝ) = (m : ℝ) - (⌊δ * (m : ℝ)⌋₊ : ℝ) := Nat.cast_sub hfl_le_m
  have hm₂_ge : (1 - δ) * (m : ℝ) ≤ (m₂ : ℝ) := by
    rw [hm₂_cast]; linarith [Nat.floor_le (by positivity : 0 ≤ δ * (m : ℝ))]
  have hm₂_le_m : (m₂ : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m _
  have hm₂_lb : α * (N : ℝ) ^ 2 / 32 ≤ (m₂ : ℝ) := by
    calc α * (N : ℝ) ^ 2 / 32 = (1 / 2) * (α * (N : ℝ) ^ 2 / 16) := by ring
      _ ≤ (1 - δ) * (m : ℝ) := mul_le_mul (by linarith) hm_lo (by positivity) (by linarith)
      _ ≤ (m₂ : ℝ) := hm₂_ge
  have hm₂_pos : 0 < (m₂ : ℝ) := lt_of_lt_of_le (by positivity) hm₂_lb
  set lam' : ℝ := (N : ℝ) / Real.sqrt (m₂ : ℝ)
  have hlam'_pos : 0 < lam' := by dsimp only [lam']; positivity
  have hlam'_lo : 1 / (4 * Real.sqrt α) ≤ lam' := by
    have hsq_ub : Real.sqrt (m₂ : ℝ) ≤ 4 * Real.sqrt α * (N : ℝ) := by
      have h1 : (m₂ : ℝ) ≤ (4 * Real.sqrt α * (N : ℝ)) ^ 2 := by
        calc (m₂ : ℝ) ≤ 16 * α * (N : ℝ) ^ 2 := hm₂_le_m.trans hm_hi
          _ = (4 * Real.sqrt α * (N : ℝ)) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hα0.le]; ring
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    dsimp only [lam']
    rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hm₂_pos)]; linarith
  have hlam'_hi : lam' ≤ Real.sqrt (32 / α) := by
    have hsq_lb : Real.sqrt (α / 32) * (N : ℝ) ≤ Real.sqrt (m₂ : ℝ) := by
      have h1 : (Real.sqrt (α / 32) * (N : ℝ)) ^ 2 ≤ (m₂ : ℝ) := by
        calc (Real.sqrt (α / 32) * (N : ℝ)) ^ 2
            = α * (N : ℝ) ^ 2 / 32 := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
          _ ≤ (m₂ : ℝ) := hm₂_lb
      exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt h1)
    have hident : (N : ℝ) / (Real.sqrt (α / 32) * (N : ℝ)) = Real.sqrt (32 / α) := by
      rw [Real.sqrt_div hα0.le, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 32)]
      have hsα : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα0).ne'
      have hs32 : Real.sqrt 32 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hsα, hs32, hN_pos.ne']
    rw [← hident]
    exact div_le_div_of_nonneg_left hN_pos.le (by positivity) hsq_lb
  have hceil_eq : ⌈lam' * Real.sqrt (m₂ : ℝ)⌉₊ = N := by
    dsimp only [lam']; rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hm₂_pos).ne', Nat.ceil_natCast]
  have hfl_sub : ⌊(1 / 32 : ℝ) * (m₂ : ℝ)⌋₊ ≤ ⌊α * (N : ℝ) ^ 2⌋₊ :=
    Nat.floor_mono (calc (1 / 32 : ℝ) * (m₂ : ℝ)
        ≤ (1 / 32 : ℝ) * (16 * α * (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hm₂_le_m.trans hm_hi) (by norm_num)
      _ ≤ α * (N : ℝ) ^ 2 := by linarith [show 0 ≤ α * (N : ℝ) ^ 2 by positivity])
  obtain ⟨hpos_sub, hlo_sub⟩ := hN_DN hlam'_lo hlam'_hi m₂ hm₂_gt
  rw [hceil_eq] at hpos_sub hlo_sub
  have hmono : restrictedCount (Set.Icc N ⌊(1 / 32 : ℝ) * (m₂ : ℝ)⌋₊) m₂ ≤
      restrictedCount (Set.Icc N ⌊α * (N : ℝ) ^ 2⌋₊) m₂ :=
    restrictedCount_mono (Set.Icc_subset_Icc_right hfl_sub) m₂
  refine ⟨hpos_sub.trans hmono, ?_⟩
  have hlog_mono := Real.log_le_log (Nat.cast_pos.mpr hpos_sub) (Nat.cast_le.mpr hmono)
  have hlo_simp : (2 * Real.log lam' - 3 * Real.log (Real.log lam')) * ((m₂ : ℝ) / (N : ℝ)) ≤
      Real.log (restrictedCount (Set.Icc N ⌊α * (N : ℝ) ^ 2⌋₊) m₂ : ℝ) := by
    have hrew : (2 * Real.log lam' - 3 * Real.log (Real.log lam')) / lam' * Real.sqrt (m₂ : ℝ) =
        (2 * Real.log lam' - 3 * Real.log (Real.log lam')) * ((m₂ : ℝ) / (N : ℝ)) := by
      dsimp only [lam']
      have hsm : Real.sqrt (m₂ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm₂_pos).ne'
      field_simp [hsm, hN_pos.ne']
      rw [Real.sq_sqrt hm₂_pos.le]; ring
    linarith
  have hlam'_gt1 : 1 < lam' :=
    lt_of_lt_of_le ((one_lt_div (by positivity)).mpr (by linarith)) hlam'_lo
  have hlam'_le_inv : lam' ≤ 1 / α := by
    have hα_le : α ≤ 1 / 10000 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg α) hsq_α 2
      rw [Real.sq_sqrt hα0.le] at h1; norm_num at h1; exact h1
    have hsq32 : 32 / α ≤ (1 / α) ^ 2 := by
      rw [div_pow, one_pow, div_le_div_iff₀ hα0 (by positivity)]; nlinarith [hα0, hα_le]
    exact hlam'_hi.trans ((Real.sqrt_le_sqrt hsq32).trans_eq (Real.sqrt_sq (by positivity)))
  have h2log_lam : Real.log (1 / α) - 4 ≤ 2 * Real.log lam' := by
    have hsq : (1 / α) / 16 ≤ lam' ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hlam'_lo 2
      have h2 : (1 / (4 * Real.sqrt α)) ^ 2 = (1 / α) / 16 := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hα0.le]; ring
      linarith
    have hlog := Real.log_le_log (by positivity) hsq
    rw [Real.log_pow, Real.log_div (by positivity) (by norm_num)] at hlog
    have hlog16 : Real.log 16 < 4 := by
      simpa [show (16 : ℝ) = 2 ^ 4 by norm_num] using log_two_pow_lt (k := 4) (by decide)
    push_cast at hlog; linarith
  have hlog_log_lam : Real.log (Real.log lam') ≤ Real.log (Real.log (1 / α)) :=
    Real.log_le_log (Real.log_pos hlam'_gt1) (Real.log_le_log hlam'_pos hlam'_le_inv)
  have hcoef_ge : Real.log (1 / α) - 4 * Real.log (Real.log (1 / α)) ≤
      2 * Real.log lam' - 3 * Real.log (Real.log lam') := by linarith
  have hcoef_pos : 0 ≤ Real.log (1 / α) - 4 * Real.log (Real.log (1 / α)) := by
    have hL8 := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.log (1 / α) / 8)
    rw [Real.log_div hlog_inv_pos.ne' (by norm_num)] at hL8
    have hlog8 : Real.log 8 < 3 := by
      simpa [show (8 : ℝ) = 2 ^ 3 by norm_num] using log_two_pow_lt (k := 3) (by decide)
    linarith
  have hm_pos : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_lo
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_hi : c ≤ 16 := by dsimp only [c]; rw [div_le_iff₀ (by positivity)]; linarith
  have hm₂_div_N : (1 - δ) * c * (α * (N : ℝ)) ≤ (m₂ : ℝ) / (N : ℝ) := by
    have h1 : (m : ℝ) / (N : ℝ) = c * (α * (N : ℝ)) := by
      dsimp only [c]; field_simp [hα0.ne', hN_pos.ne']
    calc (1 - δ) * c * (α * (N : ℝ)) = ((1 - δ) * (m : ℝ)) / (N : ℝ) := by
          rw [mul_assoc, ← h1]; ring
      _ ≤ (m₂ : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hm₂_ge hN_pos.le
  have hprod1 : (Real.log (1 / α) - 4 * Real.log (Real.log (1 / α))) *
      ((1 - δ) * c * (α * (N : ℝ))) ≤
      (2 * Real.log lam' - 3 * Real.log (Real.log lam')) * ((m₂ : ℝ) / (N : ℝ)) :=
    mul_le_mul hcoef_ge hm₂_div_N
      (mul_nonneg (mul_nonneg (by linarith) hc_pos.le) (by positivity)) (by linarith)
  have h1mδ_mul : Real.log (1 / α) - 5 * Real.log (Real.log (1 / α)) ≤
      (1 - δ) * (Real.log (1 / α) - 4 * Real.log (Real.log (1 / α))) := by
    set L := Real.log (1 / α)
    have hident : (1 - δ) * (L - 4 * Real.log L) =
        L - 1 - 4 * Real.log L + 4 * Real.log L / L := by
      rw [show δ = 1 / L from rfl]; field_simp [hlog_inv_pos.ne']; ring
    linarith [show 0 ≤ 4 * Real.log L / L from
      div_nonneg (by linarith : 0 ≤ 4 * Real.log L) hlog_inv_pos.le]
  have hfinal_coef : c * Real.log (1 / α) - 80 * Real.log (Real.log (1 / α)) ≤
      c * ((1 - δ) * (Real.log (1 / α) - 4 * Real.log (Real.log (1 / α)))) := by
    have hm := mul_le_mul_of_nonneg_left h1mδ_mul hc_pos.le
    nlinarith [hm, hc_hi, hlog_log]
  have hmul_αN := mul_le_mul_of_nonneg_right hfinal_coef (by positivity : 0 ≤ α * (N : ℝ))
  linarith

end BlockLowerBounds

end Papers.arxiv_2104_02692
