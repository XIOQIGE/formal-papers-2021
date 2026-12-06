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

* `Papers.«arxiv-2102.04651».approxCubeFreeNumber_upper_of_le`,
  `Papers.«arxiv-2102.04651».approxCubeFreeNumber_upper`: upper bound
  $f_\varepsilon(N, m, k) \le N^{m - c_2 (\log(1/\varepsilon))^{-1}}$ for $m \ge 1$, $k \ge 3$,
  $0 < \varepsilon \le 1/2$, and $N \ge k$ (and hence $N \ge N_0$).
* `Papers.«arxiv-2102.04651».approxCubeFreeNumber_bounds`: main two-sided asymptotic exponent
  bounds on $f_\varepsilon(N, m, k)$ for $m \ge 1$, $k \ge 3$, and $0 < \varepsilon < 1/125$ with
  $\ell = \lceil \log_2 k \rceil$, constants $c_1, c_2 > 0$ depending only on $(k, m)$, and
  threshold $N_0 = N_0(k, \varepsilon)$ uniform in $m$.
* `Papers.«arxiv-2102.04651».approxCubeFreeNumber_bounds_nonvacuous`: intended-domain joint
  instantiation on $m = 2$, $k = 3$, $\varepsilon = 1/200$.

## Source correspondence

Corresponds to `FuzzyAP_k.tex` (`arXiv:2102.04651v2`), Section 1
and Section 3:
* Theorem 1.7: `Papers.«arxiv-2102.04651».approxCubeFreeNumber_bounds`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_04651

section MainApproxSzemeredi

/-- Uniform-threshold upper bound on the extremal $\varepsilon$-approximate cube-free number
$f_\varepsilon(N, m, k)$: for $m \ge 1$ and $k \ge 3$, there exists $c_2 > 0$ depending only on
$m$ and $k$ such that for every $0 < \varepsilon \le 1/2$ and all $N \ge k$,
$f_\varepsilon(N, m, k) \le N^{m - c_2 (\log(1/\varepsilon))^{-1}}$. -/
theorem approxCubeFreeNumber_upper_of_le (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 3 ≤ k) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∀ N : ℕ, k ≤ N →
        (approxCubeFreeNumber ε N m k : ℝ) ≤
          (N : ℝ) ^ ((m : ℝ) - c₂ / Real.log (1 / ε)) := by
  obtain ⟨c₂, hc₂_pos, hup⟩ := hasApproxCube_of_rpow_lt_card_of_le m hm k hk
  refine ⟨c₂, hc₂_pos, fun ε hε₀ hε_half N hN ↦ ?_⟩
  obtain ⟨S, hS_box, hS_card, hS_free⟩ :=
    exists_subset_approxCubeFreeNumber ε N m k (by omega)
  by_contra hgt
  push Not at hgt
  rw [← hS_card] at hgt
  exact hS_free (hup ε hε₀ hε_half N hN S hS_box hgt)

/-- Upper bound on the extremal $\varepsilon$-approximate cube-free number $f_\varepsilon(N, m, k)$:
for $m \ge 1$ and $k \ge 3$, there exists $c_2 > 0$ depending only on $m$ and $k$ such that for
every $0 < \varepsilon \le 1/2$ and all sufficiently large $N \ge N_0$,
$f_\varepsilon(N, m, k) \le N^{m - c_2 (\log(1/\varepsilon))^{-1}}$. -/
theorem approxCubeFreeNumber_upper (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 3 ≤ k) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        (approxCubeFreeNumber ε N m k : ℝ) ≤
          (N : ℝ) ^ ((m : ℝ) - c₂ / Real.log (1 / ε)) := by
  obtain ⟨c₂, hc₂_pos, hup⟩ := approxCubeFreeNumber_upper_of_le m hm k hk
  exact ⟨c₂, hc₂_pos, fun ε hε₀ hε_half ↦ ⟨k, by omega, hup ε hε₀ hε_half⟩⟩

/-- **Two-sided bounds for approximate cube-free numbers** (Theorem 1.7): for every integer
$k \ge 3$, there exist positive constants $c_1(m), c_2(m) > 0$ depending only on $k$ and $m$ such
that for every $0 < \varepsilon < 1/125$, there exists an integer $N_0 = N_0(k, \varepsilon) \ge 1$
(uniform in $m$) such that for all $m \ge 1$ and all $N \ge N_0$,
$$N^{m - c_1 (\log(1/\varepsilon))^{1/\ell - 1}} \le f_\varepsilon(N, m, k)
  \le N^{m - c_2 (\log(1/\varepsilon))^{-1}},$$
where $\ell = \lceil \log_2 k \rceil$. -/
theorem approxCubeFreeNumber_bounds (k : ℕ) (hk : 3 ≤ k) :
    ∃ c₁ c₂ : ℕ → ℝ,
      (∀ m : ℕ, 1 ≤ m → 0 < c₁ m ∧ 0 < c₂ m) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 / 125 →
        ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ m : ℕ, 1 ≤ m → ∀ N : ℕ, N₀ ≤ N →
          (N : ℝ) ^ ((m : ℝ) - c₁ m * (Real.log (1 / ε)) ^
              (1 / ((Nat.ceil (Real.logb 2 (k : ℝ)) : ℕ) : ℝ) - 1)) ≤
            (approxCubeFreeNumber ε N m k : ℝ) ∧
          (approxCubeFreeNumber ε N m k : ℝ) ≤
            (N : ℝ) ^ ((m : ℝ) - c₂ m / Real.log (1 / ε)) := by
  classical
  obtain ⟨c₁, hc₁_pos, hlow⟩ := approxCubeFreeNumber_rankin_lower k hk
  let c₂ : ℕ → ℝ := fun m ↦
    if hm : 1 ≤ m then (approxCubeFreeNumber_upper_of_le m hm k hk).choose else 1
  have hc₂_pos : ∀ m : ℕ, 1 ≤ m → 0 < c₂ m := by
    intro m hm
    dsimp only [c₂]
    split_ifs
    exact (approxCubeFreeNumber_upper_of_le m hm k hk).choose_spec.1
  have hup_spec : ∀ (m : ℕ) (hm : 1 ≤ m) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 → ∀ N : ℕ, k ≤ N →
      (approxCubeFreeNumber ε N m k : ℝ) ≤ (N : ℝ) ^ ((m : ℝ) - c₂ m / Real.log (1 / ε)) := by
    intro m hm ε hε₀ hε_half N hN
    dsimp only [c₂]
    split_ifs
    exact (approxCubeFreeNumber_upper_of_le m hm k hk).choose_spec.2 ε hε₀ hε_half N hN
  refine ⟨fun _ ↦ c₁, c₂, fun m hm ↦ ⟨hc₁_pos, hc₂_pos m hm⟩, fun ε hε₀ hε_lt ↦ ?_⟩
  obtain ⟨N₁, hN₁, hlow_N⟩ := hlow ε hε₀ hε_lt.le
  refine ⟨max N₁ k, le_trans hN₁ (le_max_left _ _), fun m hm N hN ↦ ?_⟩
  exact ⟨hlow_N m hm N (le_trans (le_max_left _ _) hN),
    hup_spec m hm ε hε₀ (by linarith) N (le_trans (le_max_right _ _) hN)⟩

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
  obtain ⟨c₁, c₂, hc_pos, hbounds⟩ := approxCubeFreeNumber_bounds 3 (by decide)
  obtain ⟨hc₁, hc₂⟩ := hc_pos 2 (by decide)
  obtain ⟨N₀, _, hN₀⟩ := hbounds (1 / 200) (by norm_num) (by norm_num)
  let N : ℕ := max N₀ 3
  obtain ⟨hlo, hhi⟩ := hN₀ 2 (by decide) N (le_max_left _ _)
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
    have hexp_lt : (2 : ℝ) - c₂ 2 / Real.log (1 / (1 / 200)) < 2 := by
      have : 0 < c₂ 2 / Real.log (1 / (1 / 200)) := div_pos hc₂ hlog_pos
      linarith
    have hN1 : (1 : ℝ) < (N : ℝ) := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      linarith
    have hrpow_lt :
        (N : ℝ) ^ ((2 : ℝ) - c₂ 2 / Real.log (1 / (1 / 200))) < ((N ^ 2 : ℕ) : ℝ) := by
      calc
        (N : ℝ) ^ ((2 : ℝ) - c₂ 2 / Real.log (1 / (1 / 200))) < (N : ℝ) ^ (2 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt hN1 hexp_lt
        _ = ((N ^ 2 : ℕ) : ℝ) := by norm_cast
    exact_mod_cast lt_of_le_of_lt hhi hrpow_lt
  exact ⟨c₁ 2, c₂ 2, N, hc₁, hc₂, by omega, h1_le, hlt_sq, hlo, hhi⟩

end MainApproxSzemeredi

end Papers.arxiv_2102_04651
