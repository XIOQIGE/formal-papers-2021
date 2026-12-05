module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Rödl, Marcelo Sales, "A blurred
   view of Van der Waerden type theorems", arXiv:2102.04651, https://arxiv.org/abs/2102.04651,
   DOI: https://doi.org/10.1017/s0963548321000535. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04651.ApproxSzemerediLower
public import Papers.arxiv_2102_04651.ApproxSzemerediUpper

/-!
# Two-Sided Bounds for Approximate Cube-Free Numbers

This module combines the Rankin digit-expansion lower bound (`ApproxSzemerediLower`) and the
iterated cube blow-up / grid-averaging upper bound (`ApproxSzemerediUpper`) to establish the main
multidimensional density theorem for $\varepsilon$-approximate cubes $C_\varepsilon(m, k)$ in
Rödl and Sales, *A blurred view of Van der Waerden type theorems* (`arXiv:2102.04651`,
`arXiv:2102.04651v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.04651».approxCubeFreeNumber_upper`: upper bound
  $f_\varepsilon(N, m, k) \le N^{m - c_2 (\log(1/\varepsilon))^{-1}}$ for $m \ge 1$, $k \ge 3$,
  $0 < \varepsilon \le 1/2$, and $N \ge N_0$.
* `Papers.«arxiv-2102.04651».approxCubeFreeNumber_bounds`: main two-sided asymptotic exponent
  bounds on $f_\varepsilon(N, m, k)$ for $m \ge 1$, $k \ge 3$, and $0 < \varepsilon < 1/125$ with
  $\ell = \lceil \log_2 k \rceil$.
* `Papers.«arxiv-2102.04651».approxCubeFreeNumber_bounds_nonvacuous`: intended-domain joint
  instantiation on $m = 2$, $k = 3$, $\varepsilon = 1/200$.

## Source correspondence

Corresponds to `FuzzyAP_k.tex` (`arXiv:2102.04651v2`), Section 1
and Section 3:
* `\label{th:approximateszemeredi}`: `Papers.«arxiv-2102.04651».approxCubeFreeNumber_bounds`.

## Formalization notes

In `\label{th:approximateszemeredi}` (line 298), the threshold notation $N_0 := N_0(k, \varepsilon)$
implicitly depends on the fixed dimension $m$ as well (via absorbing the $2^m$ averaging factor in
Section 3.2, line 887); since $m \ge 1$ and $k \ge 3$ are bound at the outer level, $\exists N_0$
inside $\forall \varepsilon \in (0, 1/125)$ naturally accommodates $N_0(m, k, \varepsilon)$ while
keeping $c_1, c_2$ independent of $\varepsilon$ and $N$.
-/

public section

namespace Papers.arxiv_2102_04651

section MainApproxSzemeredi

/-- Upper bound on the extremal $\varepsilon$-approximate cube-free number $f_\varepsilon(N, m, k)$:
for $m \ge 1$ and $k \ge 3$, there exists $c_2 > 0$ depending only on $m$ and $k$ such that for
every $0 < \varepsilon \le 1/2$ and all sufficiently large $N \ge N_0$,
$f_\varepsilon(N, m, k) \le N^{m - c_2 (\log(1/\varepsilon))^{-1}}$. -/
theorem approxCubeFreeNumber_upper (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 3 ≤ k) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        (approxCubeFreeNumber ε N m k : ℝ) ≤
          (N : ℝ) ^ ((m : ℝ) - c₂ / Real.log (1 / ε)) := by
  obtain ⟨c₂, hc₂_pos, hup⟩ := hasApproxCube_of_rpow_lt_card m hm k hk
  refine ⟨c₂, hc₂_pos, fun ε hε₀ hε_half ↦ ?_⟩
  obtain ⟨N₀, hN₀, hN_fn⟩ := hup ε hε₀ hε_half
  refine ⟨N₀, hN₀, fun N hN ↦ ?_⟩
  obtain ⟨S, hS_box, hS_card, hS_free⟩ :=
    exists_subset_approxCubeFreeNumber ε N m k (by omega)
  by_contra hgt
  push Not at hgt
  rw [← hS_card] at hgt
  exact hS_free (hN_fn N hN S hS_box hgt)

/-- **Two-sided bounds for approximate cube-free numbers**: for integers $m \ge 1$ and $k \ge 3$,
there exist positive constants $c_1, c_2 > 0$ depending only on $k$ and $m$ such that for every
$0 < \varepsilon < 1/125$, there exists an integer $N_0 \ge 1$ such that for all $N \ge N_0$,
$$N^{m - c_1 (\log(1/\varepsilon))^{1/\ell - 1}} \le f_\varepsilon(N, m, k)
  \le N^{m - c_2 (\log(1/\varepsilon))^{-1}},$$
where $\ell = \lceil \log_2 k \rceil$. -/
theorem approxCubeFreeNumber_bounds (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 3 ≤ k) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 / 125 →
        ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
          (N : ℝ) ^ ((m : ℝ) - c₁ * (Real.log (1 / ε)) ^
              (1 / ((Nat.ceil (Real.logb 2 (k : ℝ)) : ℕ) : ℝ) - 1)) ≤
            (approxCubeFreeNumber ε N m k : ℝ) ∧
          (approxCubeFreeNumber ε N m k : ℝ) ≤
            (N : ℝ) ^ ((m : ℝ) - c₂ / Real.log (1 / ε)) := by
  obtain ⟨c₁, hc₁_pos, hlow⟩ := approxCubeFreeNumber_rankin_lower k hk
  obtain ⟨c₂, hc₂_pos, hup⟩ := approxCubeFreeNumber_upper m hm k hk
  refine ⟨c₁, c₂, hc₁_pos, hc₂_pos, fun ε hε₀ hε_lt ↦ ?_⟩
  obtain ⟨N₁, hN₁, hlow_N⟩ := hlow ε hε₀ hε_lt.le
  obtain ⟨N₂, hN₂, hup_N⟩ := hup ε hε₀ (by linarith)
  refine ⟨max N₁ N₂, le_trans hN₁ (le_max_left _ _), fun N hN ↦ ?_⟩
  exact ⟨hlow_N m hm N (le_trans (le_max_left _ _) hN), hup_N N (le_trans (le_max_right _ _) hN)⟩

/-- Non-vacuity witness on a non-degenerate multidimensional grid ($m = 2$, $k = 3$,
$\varepsilon = 1/200$): exhibits $c_1, c_2 > 0$ and $N \ge 2$ where $1 \le f_\varepsilon(N, 2, 3) <
N^2$ and both bounds of `approxCubeFreeNumber_bounds` hold simultaneously. -/
theorem approxCubeFreeNumber_bounds_nonvacuous :
    ∃ (c₁ c₂ : ℝ) (N : ℕ), 0 < c₁ ∧ 0 < c₂ ∧ 2 ≤ N ∧
      1 ≤ approxCubeFreeNumber (1 / 200) N 2 3 ∧
      approxCubeFreeNumber (1 / 200) N 2 3 < N ^ 2 ∧
      (N : ℝ) ^ ((2 : ℝ) - c₁ * (Real.log (1 / (1 / 200))) ^
          (1 / ((Nat.ceil (Real.logb 2 (3 : ℝ)) : ℕ) : ℝ) - 1)) ≤
        (approxCubeFreeNumber (1 / 200) N 2 3 : ℝ) ∧
      (approxCubeFreeNumber (1 / 200) N 2 3 : ℝ) ≤
        (N : ℝ) ^ ((2 : ℝ) - c₂ / Real.log (1 / (1 / 200))) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbounds⟩ :=
    approxCubeFreeNumber_bounds 2 (by decide) 3 (by decide)
  obtain ⟨N₀, _, hN₀⟩ := hbounds (1 / 200) (by norm_num) (by norm_num)
  let N : ℕ := max N₀ 3
  obtain ⟨hlo, hhi⟩ := hN₀ N (le_max_left _ _)
  have hN3 : 3 ≤ N := le_max_right _ _
  have h1_le : 1 ≤ approxCubeFreeNumber (1 / 200) N 2 3 := by
    have hsing_sub : ({fun _ : Fin 2 ↦ 1} : Finset (Fin 2 → ℕ)) ⊆ boxFinset 2 N := by
      intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      rw [mem_boxFinset]
      exact fun _ ↦ ⟨le_rfl, by omega⟩
    have hsing_free : ¬ HasApproxCube (1 / 200) 2 3 ({fun _ : Fin 2 ↦ 1} : Finset (Fin 2 → ℕ)) := by
      intro h
      obtain ⟨C, hCS, hC⟩ := hasApproxCube_iff.mp h
      have hcard := hC.card_eq
      have hle := Finset.card_le_card hCS
      rw [hcard, Finset.card_singleton] at hle
      omega
    simpa using le_approxCubeFreeNumber hsing_sub hsing_free
  have hlt_sq : approxCubeFreeNumber (1 / 200) N 2 3 < N ^ 2 := by
    have hlog_pos : 0 < Real.log (1 / (1 / 200 : ℝ)) := by
      rw [one_div_div]
      exact Real.log_pos (by norm_num)
    have hexp_lt : (2 : ℝ) - c₂ / Real.log (1 / (1 / 200)) < 2 := by
      have : 0 < c₂ / Real.log (1 / (1 / 200)) := div_pos hc₂ hlog_pos
      linarith
    have hN1 : (1 : ℝ) < (N : ℝ) := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      linarith
    have hrpow_lt : (N : ℝ) ^ ((2 : ℝ) - c₂ / Real.log (1 / (1 / 200))) < ((N ^ 2 : ℕ) : ℝ) := by
      calc
        (N : ℝ) ^ ((2 : ℝ) - c₂ / Real.log (1 / (1 / 200))) < (N : ℝ) ^ (2 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt hN1 hexp_lt
        _ = ((N ^ 2 : ℕ) : ℝ) := by norm_cast
    exact_mod_cast lt_of_le_of_lt hhi hrpow_lt
  exact ⟨c₁, c₂, N, hc₁, hc₂, by omega, h1_le, hlt_sq, hlo, hhi⟩

end MainApproxSzemeredi

end Papers.arxiv_2102_04651
