module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erkan Taşdemir, Melih Göcen, and Yüksel Soykan, "Global Dynamical Behaviours and Periodicity of a
Certain Quadratic-Rational Difference Equation with Delay", arXiv:2112.09983,
https://arxiv.org/abs/2112.09983. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Dynamics.DifferenceEquation.MonotoneDelay
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Positivity

/-!
# Foundational Recurrence, Reduction, Equilibrium, and Orbit API (`arXiv:2112.09983`)

Foundational definitions, change-of-variables equivalence, unique positive equilibria, backward
uniqueness from equilibrium, and canonical `ℤ → ℝ` delay-orbit constructions for
$x_{n+1} = A + B \frac{x_{n-m}}{x_n^2}$ ($A, B > 0$) and its rescaled normal form
$y_{n+1} = 1 + p \frac{y_{n-m}}{y_n^2}$ ($y_n = x_n / A$, $p = B / A^2$).

## Main declarations

- `quadRatStep`, `reducedRatStep`, `quadRatChronoStep`, `reducedRatChronoStep`,
  `quadRatStep_div_eq_reducedRatStep`, `quadRatChronoStep_div_eq_reducedRatChronoStep`: lag-ordered
  and chronological step maps.
- `IsQuadRatDelaySol`, `IsReducedRatDelaySol`: positive solution predicates on `ℤ → ℝ`, with
  positivity and strict lower bounds (`IsReducedRatDelaySol.pos_of_ge`,
  `IsReducedRatDelaySol.one_lt_of_pos_int`, `IsReducedRatDelaySol.one_lt_nat`,
  `IsQuadRatDelaySol.pos_of_ge`, `IsQuadRatDelaySol.lt_nat`).
- `isReducedRatDelaySol_div_iff`, `isQuadRatDelaySol_mul_iff`: equivalence under $y_k = x_k / A$,
  $p = B / A^2$.
- `reducedRatEq`, `quadRatEq`: unique positive equilibria $\bar{y} = (1 + \sqrt{1 + 4p}) / 2$
  and $\bar{x} = (A + \sqrt{A^2 + 4B}) / 2$, with quadratic identities,
  `isReducedRatDelaySol_const_iff`, and `isQuadRatDelaySol_const_iff`.
- `IsReducedRatDelaySol.eq_reducedRatEq_of_eventually_eq`,
  `IsReducedRatDelaySol.frequently_ne_reducedRatEq`: backward uniqueness from equilibrium.
- `reducedRatOrbit`, `quadRatOrbit`: canonical `ℤ → ℝ` orbits via `Dynamics.delayOrbit` and
  bridges to `Dynamics.IsDelaySolution`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.09983v1`), Section 1
(lines 168–306) and Section 2 (lines 325–331):
- `\label{erk}` (Eq. (5), line 171): `quadRatStep`, `quadRatChronoStep`, `IsQuadRatDelaySol`,
  `quadRatOrbit`, `quadRatEq`.
- `\label{eqn2222}` (Eq. (11), lines 291–300): `reducedRatStep`, `reducedRatChronoStep`,
  `quadRatStep_div_eq_reducedRatStep`, `IsReducedRatDelaySol`, `isReducedRatDelaySol_div_iff`,
  `isQuadRatDelaySol_mul_iff`, `reducedRatOrbit`.
- Equilibrium $\bar{y} = (1 + \sqrt{1 + 4p}) / 2$ (lines 301–305): `reducedRatEq`,
  `isReducedRatDelaySol_const_iff`, `quadRatEq`, `isQuadRatDelaySol_const_iff`.
- Positivity and $y_n > 1$ (lines 325–331): `IsReducedRatDelaySol.pos_of_ge`,
  `IsReducedRatDelaySol.one_lt_of_pos_int`, `IsReducedRatDelaySol.one_lt_nat`.

## Formalization Notes

None.
-/

@[expose] public section

open Dynamics

namespace Papers.arxiv_2112_09983

section StepMaps

/-- Lag-ordered step map $u \mapsto A + B \cdot u_m / u_0^2$ on `Fin (m + 1) → ℝ`. -/
noncomputable def quadRatStep (A B : ℝ) (m : ℕ) (u : Fin (m + 1) → ℝ) : ℝ :=
  A + B * (u (Fin.last m) / (u 0) ^ 2)

/-- Definitional unfolding of `quadRatStep`. -/
theorem quadRatStep_def (A B : ℝ) (m : ℕ) :
    quadRatStep A B m = fun u ↦ A + B * (u (Fin.last m) / (u 0) ^ 2) := rfl

@[simp, grind =]
theorem quadRatStep_apply (A B : ℝ) (m : ℕ) (u : Fin (m + 1) → ℝ) :
    quadRatStep A B m u = A + B * (u (Fin.last m) / (u 0) ^ 2) := rfl

/-- Lag-ordered reduced step map $u \mapsto 1 + p \cdot u_m / u_0^2$ on `Fin (m + 1) → ℝ`. -/
noncomputable def reducedRatStep (p : ℝ) (m : ℕ) (u : Fin (m + 1) → ℝ) : ℝ :=
  1 + p * (u (Fin.last m) / (u 0) ^ 2)

/-- Definitional unfolding of `reducedRatStep`. -/
theorem reducedRatStep_def (p : ℝ) (m : ℕ) :
    reducedRatStep p m = fun u ↦ 1 + p * (u (Fin.last m) / (u 0) ^ 2) := rfl

@[simp, grind =]
theorem reducedRatStep_apply (p : ℝ) (m : ℕ) (u : Fin (m + 1) → ℝ) :
    reducedRatStep p m u = 1 + p * (u (Fin.last m) / (u 0) ^ 2) := rfl

/-- Rescaling `quadRatStep A B m u` by `A ≠ 0` yields `reducedRatStep (B / A ^ 2) m` on `u / A`. -/
theorem quadRatStep_div_eq_reducedRatStep {A B : ℝ} (hA : A ≠ 0) (m : ℕ) (u : Fin (m + 1) → ℝ) :
    quadRatStep A B m u / A = reducedRatStep (B / A ^ 2) m (fun i ↦ u i / A) := by
  simp only [quadRatStep_apply, reducedRatStep_apply]
  by_cases hu : u 0 = 0 <;> [simp [hu, hA]; field_simp [hA, hu]]

/-- Chronological step map $v \mapsto A + B \cdot v_0 / v_m^2$ compatible with `delayOrbit`. -/
noncomputable def quadRatChronoStep (A B : ℝ) (m : ℕ) (v : Fin (m + 1) → ℝ) : ℝ :=
  A + B * (v 0 / (v (Fin.last m)) ^ 2)

/-- Definitional unfolding of `quadRatChronoStep`. -/
theorem quadRatChronoStep_def (A B : ℝ) (m : ℕ) :
    quadRatChronoStep A B m = fun v ↦ A + B * (v 0 / (v (Fin.last m)) ^ 2) := rfl

@[simp, grind =]
theorem quadRatChronoStep_apply (A B : ℝ) (m : ℕ) (v : Fin (m + 1) → ℝ) :
    quadRatChronoStep A B m v = A + B * (v 0 / (v (Fin.last m)) ^ 2) := rfl

/-- Chronological reduced step map $v \mapsto 1 + p \cdot v_0 / v_m^2$ for `delayOrbit`. -/
noncomputable def reducedRatChronoStep (p : ℝ) (m : ℕ) (v : Fin (m + 1) → ℝ) : ℝ :=
  1 + p * (v 0 / (v (Fin.last m)) ^ 2)

/-- Definitional unfolding of `reducedRatChronoStep`. -/
theorem reducedRatChronoStep_def (p : ℝ) (m : ℕ) :
    reducedRatChronoStep p m = fun v ↦ 1 + p * (v 0 / (v (Fin.last m)) ^ 2) := rfl

@[simp, grind =]
theorem reducedRatChronoStep_apply (p : ℝ) (m : ℕ) (v : Fin (m + 1) → ℝ) :
    reducedRatChronoStep p m v = 1 + p * (v 0 / (v (Fin.last m)) ^ 2) := rfl

/-- Rescaling `quadRatChronoStep A B m v` by `A ≠ 0` yields `reducedRatChronoStep` on `v / A`. -/
theorem quadRatChronoStep_div_eq_reducedRatChronoStep {A B : ℝ} (hA : A ≠ 0) (m : ℕ)
    (v : Fin (m + 1) → ℝ) :
    quadRatChronoStep A B m v / A = reducedRatChronoStep (B / A ^ 2) m (fun i ↦ v i / A) := by
  simp only [quadRatChronoStep_apply, reducedRatChronoStep_apply]
  by_cases hv : v (Fin.last m) = 0 <;> [simp [hv, hA]; field_simp [hA, hv]]

end StepMaps

section Solutions

/-- Predicate stating that `x : ℤ → ℝ` is positive on `[-m, 0]` and satisfies
$x_{n+1} = A + B \frac{x_{n-m}}{x_n^2}$ for every `n : ℕ`. -/
def IsQuadRatDelaySol (A B : ℝ) (m : ℕ) (x : ℤ → ℝ) : Prop :=
  (∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ 0 → 0 < x k) ∧
    ∀ n : ℕ, x ((n : ℤ) + 1) = A + B * (x ((n : ℤ) - (m : ℤ)) / (x (n : ℤ)) ^ 2)

/-- Definitional unfolding of `IsQuadRatDelaySol`. -/
theorem isQuadRatDelaySol_def (A B : ℝ) (m : ℕ) (x : ℤ → ℝ) :
    IsQuadRatDelaySol A B m x = ((∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ 0 → 0 < x k) ∧
      ∀ n : ℕ, x ((n : ℤ) + 1) = A + B * (x ((n : ℤ) - (m : ℤ)) / (x (n : ℤ)) ^ 2)) := rfl

@[simp, grind =]
theorem isQuadRatDelaySol_iff {A B : ℝ} {m : ℕ} {x : ℤ → ℝ} :
    IsQuadRatDelaySol A B m x ↔ (∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ 0 → 0 < x k) ∧
      ∀ n : ℕ, x ((n : ℤ) + 1) = A + B * (x ((n : ℤ) - (m : ℤ)) / (x (n : ℤ)) ^ 2) := Iff.rfl

/-- Initial values of `IsQuadRatDelaySol` on `[-m, 0]` are strictly positive. -/
theorem IsQuadRatDelaySol.init_pos {A B : ℝ} {m : ℕ} {x : ℤ → ℝ} (hx : IsQuadRatDelaySol A B m x)
    {k : ℤ} (hk₁ : -(m : ℤ) ≤ k) (hk₂ : k ≤ 0) : 0 < x k := hx.1 k hk₁ hk₂

/-- Forward recurrence step of `IsQuadRatDelaySol` at `n : ℕ`. -/
theorem IsQuadRatDelaySol.step {A B : ℝ} {m : ℕ} {x : ℤ → ℝ} (hx : IsQuadRatDelaySol A B m x)
    (n : ℕ) : x ((n : ℤ) + 1) = A + B * (x ((n : ℤ) - (m : ℤ)) / (x (n : ℤ)) ^ 2) := hx.2 n

/-- Forward recurrence step of `IsQuadRatDelaySol` at any nonnegative integer `k : ℤ`. -/
theorem IsQuadRatDelaySol.step_int {A B : ℝ} {m : ℕ} {x : ℤ → ℝ} (hx : IsQuadRatDelaySol A B m x)
    {k : ℤ} (hk : 0 ≤ k) : x (k + 1) = A + B * (x (k - (m : ℤ)) / (x k) ^ 2) := by
  simpa only [Int.toNat_of_nonneg hk] using hx.step k.toNat

/-- Predicate stating that `y : ℤ → ℝ` is positive on `[-m, 0]` and satisfies
$y_{n+1} = 1 + p \frac{y_{n-m}}{y_n^2}$ for every `n : ℕ`. -/
def IsReducedRatDelaySol (p : ℝ) (m : ℕ) (y : ℤ → ℝ) : Prop :=
  (∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ 0 → 0 < y k) ∧
    ∀ n : ℕ, y ((n : ℤ) + 1) = 1 + p * (y ((n : ℤ) - (m : ℤ)) / (y (n : ℤ)) ^ 2)

/-- Definitional unfolding of `IsReducedRatDelaySol`. -/
theorem isReducedRatDelaySol_def (p : ℝ) (m : ℕ) (y : ℤ → ℝ) :
    IsReducedRatDelaySol p m y = ((∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ 0 → 0 < y k) ∧
      ∀ n : ℕ, y ((n : ℤ) + 1) = 1 + p * (y ((n : ℤ) - (m : ℤ)) / (y (n : ℤ)) ^ 2)) := rfl

@[simp, grind =]
theorem isReducedRatDelaySol_iff {p : ℝ} {m : ℕ} {y : ℤ → ℝ} :
    IsReducedRatDelaySol p m y ↔ (∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ 0 → 0 < y k) ∧
      ∀ n : ℕ, y ((n : ℤ) + 1) = 1 + p * (y ((n : ℤ) - (m : ℤ)) / (y (n : ℤ)) ^ 2) := Iff.rfl

/-- Initial values of `IsReducedRatDelaySol` on `[-m, 0]` are strictly positive. -/
theorem IsReducedRatDelaySol.init_pos {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hy : IsReducedRatDelaySol p m y) {k : ℤ} (hk₁ : -(m : ℤ) ≤ k) (hk₂ : k ≤ 0) :
    0 < y k := hy.1 k hk₁ hk₂

/-- Forward recurrence step of `IsReducedRatDelaySol` at `n : ℕ`. -/
theorem IsReducedRatDelaySol.step {p : ℝ} {m : ℕ} {y : ℤ → ℝ} (hy : IsReducedRatDelaySol p m y)
    (n : ℕ) : y ((n : ℤ) + 1) = 1 + p * (y ((n : ℤ) - (m : ℤ)) / (y (n : ℤ)) ^ 2) := hy.2 n

/-- Forward recurrence step of `IsReducedRatDelaySol` at any nonnegative integer `k : ℤ`. -/
theorem IsReducedRatDelaySol.step_int {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hy : IsReducedRatDelaySol p m y) {k : ℤ} (hk : 0 ≤ k) :
    y (k + 1) = 1 + p * (y (k - (m : ℤ)) / (y k) ^ 2) := by
  simpa only [Int.toNat_of_nonneg hk] using hy.step k.toNat

/-- Expressing the forward step of `IsReducedRatDelaySol` via `reducedRatStep`. -/
theorem IsReducedRatDelaySol.step_eq_reducedRatStep {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hy : IsReducedRatDelaySol p m y) (n : ℕ) :
    y ((n : ℤ) + 1) = reducedRatStep p m (fun i : Fin (m + 1) ↦ y ((n : ℤ) - (i.val : ℤ))) := by
  simpa [reducedRatStep_apply] using hy.step n

/-- Change-of-variables equivalence ($y_k = x_k / A$, $p = B / A^2$) for $A > 0$. -/
theorem isReducedRatDelaySol_div_iff {A B : ℝ} {m : ℕ} {x : ℤ → ℝ} (hA : 0 < A) :
    IsReducedRatDelaySol (B / A ^ 2) m (fun k ↦ x k / A) ↔ IsQuadRatDelaySol A B m x := by
  rw [isReducedRatDelaySol_iff, isQuadRatDelaySol_iff]
  refine and_congr
    (forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      ⟨fun h ↦ by simpa [div_mul_cancel₀ _ hA.ne'] using mul_pos h hA, fun h ↦ div_pos h hA⟩)
    (forall_congr' fun n ↦ ?_)
  let u : Fin (m + 1) → ℝ := fun i ↦ if i = 0 then x (n : ℤ) else x ((n : ℤ) - (m : ℤ))
  have hstep := quadRatStep_div_eq_reducedRatStep (B := B) hA.ne' m u
  have hlast : u (Fin.last m) = x ((n : ℤ) - (m : ℤ)) := by
    rcases m with _ | m' <;> [simp [u]; simp [u, Fin.last_pos.ne']]
  simp only [quadRatStep_apply, reducedRatStep_apply, hlast, show u 0 = x (n : ℤ) from rfl] at hstep
  rw [← hstep, div_left_inj₀ hA.ne']

/-- Inverse change-of-variables equivalence ($x_k = A y_k$, $p = B / A^2$) for $A > 0$. -/
theorem isQuadRatDelaySol_mul_iff {A B : ℝ} {m : ℕ} {y : ℤ → ℝ} (hA : 0 < A) :
    IsQuadRatDelaySol A B m (fun k ↦ A * y k) ↔ IsReducedRatDelaySol (B / A ^ 2) m y := by
  rw [← isReducedRatDelaySol_div_iff hA,
    show (fun k : ℤ ↦ A * y k / A) = y from funext fun k ↦ mul_div_cancel_left₀ (y k) hA.ne']

/-- Every solution of `IsReducedRatDelaySol p m` ($p > 0$) is strictly positive for $k \ge -m$. -/
theorem IsReducedRatDelaySol.pos_of_ge {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hy : IsReducedRatDelaySol p m y) {k : ℤ} (hk : -(m : ℤ) ≤ k) : 0 < y k := by
  suffices hnat : ∀ n : ℕ, 0 < y (n : ℤ) by
    by_cases hk0 : k ≤ 0
    · exact hy.init_pos hk hk0
    · rw [← Int.toNat_of_nonneg (by omega : 0 ≤ k)]; exact hnat k.toNat
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n'
    · exact hy.init_pos (by omega) le_rfl
    · rw [Nat.cast_add_one, hy.step n']
      have hyn' : 0 < y (n' : ℤ) := ih n' (Nat.lt_succ_self n')
      have hlag : 0 < y ((n' : ℤ) - (m : ℤ)) := by
        by_cases hlt : n' < m
        · exact hy.init_pos (by omega) (by omega)
        · rw [show (n' : ℤ) - (m : ℤ) = ((n' - m : ℕ) : ℤ) by omega]; exact ih (n' - m) (by omega)
      positivity

/-- Every solution of `IsReducedRatDelaySol p m` ($p > 0$) is strictly positive at `n : ℕ`. -/
theorem IsReducedRatDelaySol.pos_nat {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hy : IsReducedRatDelaySol p m y) (n : ℕ) : 0 < y n := hy.pos_of_ge hp (by omega)

/-- Every solution of `IsReducedRatDelaySol p m` ($p > 0$) is nonzero for $k \ge -m$. -/
theorem IsReducedRatDelaySol.ne_zero_of_ge {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hy : IsReducedRatDelaySol p m y) {k : ℤ} (hk : -(m : ℤ) ≤ k) : y k ≠ 0 :=
  (hy.pos_of_ge hp hk).ne'

/-- Every solution of `IsReducedRatDelaySol p m` ($p > 0$) satisfies $1 < y_k$ for $k \ge 1$. -/
theorem IsReducedRatDelaySol.one_lt_of_pos_int {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hy : IsReducedRatDelaySol p m y) {k : ℤ} (hk : 1 ≤ k) : 1 < y k := by
  rw [show k = (k - 1) + 1 by omega, hy.step_int (by omega)]
  have hlag : 0 < y (k - 1 - (m : ℤ)) := hy.pos_of_ge hp (by omega)
  have hden : 0 < y (k - 1) := hy.pos_of_ge hp (by omega)
  have hterm : 0 < p * (y (k - 1 - (m : ℤ)) / (y (k - 1)) ^ 2) := by positivity
  linarith

/-- Every solution of `IsReducedRatDelaySol p m` ($p > 0$) satisfies $1 < y_n$ for $n \ge 1$. -/
theorem IsReducedRatDelaySol.one_lt_nat {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hy : IsReducedRatDelaySol p m y) {n : ℕ} (hn : 1 ≤ n) : 1 < y n :=
  hy.one_lt_of_pos_int hp (by exact_mod_cast hn)

/-- Every solution of `IsQuadRatDelaySol A B m` ($A, B > 0$) is strictly positive for $k \ge -m$. -/
theorem IsQuadRatDelaySol.pos_of_ge {A B : ℝ} {m : ℕ} {x : ℤ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hx : IsQuadRatDelaySol A B m x) {k : ℤ} (hk : -(m : ℤ) ≤ k) :
    0 < x k := by
  have hy := (isReducedRatDelaySol_div_iff hA).mpr hx
  simpa [div_mul_cancel₀ _ hA.ne'] using mul_pos (hy.pos_of_ge (div_pos hB (pow_pos hA 2)) hk) hA

/-- Every solution of `IsQuadRatDelaySol A B m` ($A, B > 0$) satisfies $A < x_k$ for $k \ge 1$. -/
theorem IsQuadRatDelaySol.lt_of_pos_int {A B : ℝ} {m : ℕ} {x : ℤ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hx : IsQuadRatDelaySol A B m x) {k : ℤ} (hk : 1 ≤ k) : A < x k :=
  (one_lt_div hA).mp (((isReducedRatDelaySol_div_iff hA).mpr hx).one_lt_of_pos_int
    (div_pos hB (pow_pos hA 2)) hk)

/-- Every solution of `IsQuadRatDelaySol A B m` ($A, B > 0$) satisfies $A < x_n$ for $n \ge 1$. -/
theorem IsQuadRatDelaySol.lt_nat {A B : ℝ} {m : ℕ} {x : ℤ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hx : IsQuadRatDelaySol A B m x) {n : ℕ} (hn : 1 ≤ n) : A < x n :=
  hx.lt_of_pos_int hA hB (by exact_mod_cast hn)

end Solutions

section Equilibria

/-- Unique positive equilibrium $\bar{y} = \frac{1 + \sqrt{1 + 4p}}{2}$ for $p > 0$. -/
noncomputable def reducedRatEq (p : ℝ) : ℝ := (1 + √(1 + 4 * p)) / 2

/-- Definitional unfolding of `reducedRatEq`. -/
theorem reducedRatEq_def (p : ℝ) : reducedRatEq p = (1 + √(1 + 4 * p)) / 2 := rfl

/-- For $p > 0$, the positive equilibrium satisfies $1 < \bar{y}$. -/
theorem one_lt_reducedRatEq {p : ℝ} (hp : 0 < p) : 1 < reducedRatEq p := by
  rw [reducedRatEq_def]
  have hsqrt : 1 < √(1 + 4 * p) := (Real.lt_sqrt zero_le_one).mpr (by linarith)
  linarith

/-- For $p > 0$, the equilibrium `reducedRatEq p` is strictly positive. -/
theorem reducedRatEq_pos {p : ℝ} (hp : 0 < p) : 0 < reducedRatEq p :=
  zero_lt_one.trans (one_lt_reducedRatEq hp)

/-- For $p > 0$, the equilibrium `reducedRatEq p` is nonzero. -/
theorem reducedRatEq_ne_zero {p : ℝ} (hp : 0 < p) : reducedRatEq p ≠ 0 := (reducedRatEq_pos hp).ne'

/-- Defining quadratic identity $\bar{y}^2 = \bar{y} + p$ for $p > 0$. -/
theorem reducedRatEq_sq {p : ℝ} (hp : 0 < p) : (reducedRatEq p) ^ 2 = reducedRatEq p + p := by
  rw [reducedRatEq_def]
  have hsq : √(1 + 4 * p) ^ 2 = 1 + 4 * p := Real.sq_sqrt (by linarith)
  calc
    ((1 + √(1 + 4 * p)) / 2) ^ 2 = (1 + 2 * √(1 + 4 * p) + √(1 + 4 * p) ^ 2) / 4 := by ring
    _ = (1 + 2 * √(1 + 4 * p) + (1 + 4 * p)) / 4 := by rw [hsq]
    _ = (1 + √(1 + 4 * p)) / 2 + p := by ring

/-- Equilibrium fixed-point identity $1 + p / \bar{y} = \bar{y}$ for $p > 0$. -/
theorem one_add_div_reducedRatEq {p : ℝ} (hp : 0 < p) :
    1 + p / reducedRatEq p = reducedRatEq p := by
  have hne := reducedRatEq_ne_zero hp; have hsq := reducedRatEq_sq hp; field_simp [hne]; linarith

/-- Equilibrium recurrence identity $1 + p (\bar{y} / \bar{y}^2) = \bar{y}$ for $p > 0$. -/
theorem one_add_mul_div_sq_reducedRatEq {p : ℝ} (hp : 0 < p) :
    1 + p * (reducedRatEq p / (reducedRatEq p) ^ 2) = reducedRatEq p := by
  have hne := reducedRatEq_ne_zero hp
  rw [show p * (reducedRatEq p / (reducedRatEq p) ^ 2) = p / reducedRatEq p by field_simp [hne]]
  exact one_add_div_reducedRatEq hp

/-- Identity $p / \bar{y}^2 = 1 - 1 / \bar{y}$ for $p > 0$. -/
theorem div_sq_reducedRatEq {p : ℝ} (hp : 0 < p) :
    p / (reducedRatEq p) ^ 2 = 1 - 1 / reducedRatEq p := by
  have hne := reducedRatEq_ne_zero hp; have hsq := reducedRatEq_sq hp; field_simp [hne]; linarith

/-- Among positive reals $c > 0$, $c = 1 + p / c$ holds if and only if $c = \bar{y}$. -/
theorem eq_reducedRatEq_iff {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    c = 1 + p / c ↔ c = reducedRatEq p := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ (one_add_div_reducedRatEq hp).symm⟩
  have hc_sq : c ^ 2 = c + p := by
    have hmul := congrArg (· * c) heq; field_simp [hc.ne'] at hmul; linarith
  have hy_sq := reducedRatEq_sq hp
  have hy_gt := one_lt_reducedRatEq hp
  have hfac : (c - reducedRatEq p) * (c + reducedRatEq p - 1) = 0 := by
    calc (c - reducedRatEq p) * (c + reducedRatEq p - 1)
        = (c ^ 2 - c) - ((reducedRatEq p) ^ 2 - reducedRatEq p) := by ring
      _ = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hsub | hsum <;> linarith

/-- On `fun _ ↦ c` ($c > 0$), `reducedRatStep p m` fixes `c` iff `c = reducedRatEq p`. -/
theorem reducedRatStep_const_eq_iff {p c : ℝ} {m : ℕ} (hp : 0 < p) (hc : 0 < c) :
    reducedRatStep p m (fun _ ↦ c) = c ↔ c = reducedRatEq p := by
  rw [reducedRatStep_apply, show p * (c / c ^ 2) = p / c by field_simp [hc.ne'], eq_comm]
  exact eq_reducedRatEq_iff hp hc

/-- On `fun _ ↦ c` ($c > 0$), `reducedRatChronoStep p m` fixes `c` iff `c = reducedRatEq p`. -/
theorem reducedRatChronoStep_const_eq_iff {p c : ℝ} {m : ℕ} (hp : 0 < p) (hc : 0 < c) :
    reducedRatChronoStep p m (fun _ ↦ c) = c ↔ c = reducedRatEq p := by
  rw [reducedRatChronoStep_apply, ← reducedRatStep_apply (u := fun _ : Fin (m + 1) ↦ c)]
  exact reducedRatStep_const_eq_iff hp hc

/-- For $p > 0$, `fun _ ↦ c` satisfies `IsReducedRatDelaySol p m` iff `c = reducedRatEq p`. -/
theorem isReducedRatDelaySol_const_iff {p c : ℝ} {m : ℕ} (hp : 0 < p) :
    IsReducedRatDelaySol p m (fun _ ↦ c) ↔ c = reducedRatEq p :=
  ⟨fun hy ↦ (reducedRatStep_const_eq_iff (m := m) hp (hy.init_pos (k := 0) (by omega) le_rfl)).mp
    (by simpa [reducedRatStep_apply] using (hy.step 0).symm),
    fun h ↦ h ▸ ⟨fun _ _ _ ↦ reducedRatEq_pos hp,
      fun _ ↦ (one_add_mul_div_sq_reducedRatEq hp).symm⟩⟩

/-- Unique positive equilibrium $\bar{x} = \frac{A + \sqrt{A^2 + 4B}}{2}$ for $A, B > 0$. -/
noncomputable def quadRatEq (A B : ℝ) : ℝ := (A + √(A ^ 2 + 4 * B)) / 2

/-- Definitional unfolding of `quadRatEq`. -/
theorem quadRatEq_def (A B : ℝ) : quadRatEq A B = (A + √(A ^ 2 + 4 * B)) / 2 := rfl

/-- Rescaling relation $\bar{x} = A \bar{y}$ with $p = B / A^2$ for $A, B > 0$. -/
theorem quadRatEq_eq_mul_reducedRatEq {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    quadRatEq A B = A * reducedRatEq (B / A ^ 2) := by
  have hrad : 0 ≤ A ^ 2 + 4 * B := by positivity
  rw [quadRatEq_def, reducedRatEq_def,
    show 1 + 4 * (B / A ^ 2) = (A ^ 2 + 4 * B) / A ^ 2 by field_simp [hA.ne'],
    Real.sqrt_div hrad, Real.sqrt_sq hA.le]
  field_simp [hA.ne']

/-- For $A, B > 0$, the positive equilibrium satisfies $A < \bar{x}$. -/
theorem lt_quadRatEq {A B : ℝ} (hA : 0 < A) (hB : 0 < B) : A < quadRatEq A B := by
  rw [quadRatEq_eq_mul_reducedRatEq hA hB]
  simpa using mul_lt_mul_of_pos_left (one_lt_reducedRatEq (div_pos hB (pow_pos hA 2))) hA

/-- For $A, B > 0$, the equilibrium `quadRatEq A B` is strictly positive. -/
theorem quadRatEq_pos {A B : ℝ} (hA : 0 < A) (hB : 0 < B) : 0 < quadRatEq A B :=
  hA.trans (lt_quadRatEq hA hB)

/-- Defining quadratic identity $\bar{x}^2 = A \bar{x} + B$ for $A, B > 0$. -/
theorem quadRatEq_sq {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (quadRatEq A B) ^ 2 = A * quadRatEq A B + B := by
  rw [quadRatEq_eq_mul_reducedRatEq hA hB]
  have hsq := reducedRatEq_sq (div_pos hB (pow_pos hA 2))
  calc (A * reducedRatEq (B / A ^ 2)) ^ 2 = A ^ 2 * (reducedRatEq (B / A ^ 2)) ^ 2 := by ring
    _ = A ^ 2 * (reducedRatEq (B / A ^ 2) + B / A ^ 2) := by rw [hsq]
    _ = A * (A * reducedRatEq (B / A ^ 2)) + B := by field_simp [hA.ne']

/-- For $A, B > 0$, `fun _ ↦ c` satisfies `IsQuadRatDelaySol A B m` iff `c = quadRatEq A B`. -/
theorem isQuadRatDelaySol_const_iff {A B c : ℝ} {m : ℕ} (hA : 0 < A) (hB : 0 < B) :
    IsQuadRatDelaySol A B m (fun _ ↦ c) ↔ c = quadRatEq A B := by
  rw [← isReducedRatDelaySol_div_iff hA, isReducedRatDelaySol_const_iff (div_pos hB (pow_pos hA 2)),
    quadRatEq_eq_mul_reducedRatEq hA hB, div_eq_iff hA.ne', mul_comm]

end Equilibria

section BackwardUniqueness

/-- Backward uniqueness from equilibrium: if $p > 0$, $m \ge 1$, and `y` eventually equals
`reducedRatEq p`, then `y k = reducedRatEq p` for all $k \ge -m$. -/
theorem IsReducedRatDelaySol.eq_reducedRatEq_of_eventually_eq {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hm : 1 ≤ m) (hy : IsReducedRatDelaySol p m y)
    (hev : ∀ᶠ n : ℕ in Filter.atTop, y n = reducedRatEq p) :
    ∀ k : ℤ, -(m : ℤ) ≤ k → y k = reducedRatEq p := by
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  have hback : ∀ d : ℕ, ∀ j : ℤ, -(m : ℤ) ≤ j → (N : ℤ) - (d : ℤ) ≤ j → y j = reducedRatEq p := by
    intro d; induction d with
    | zero =>
      intro j _ hjN
      rw [← Int.toNat_of_nonneg (by omega : 0 ≤ j)]; exact hN j.toNat (by omega)
    | succ d ih =>
      intro j hjm hjd
      by_cases hjprev : (N : ℤ) - (d : ℤ) ≤ j
      · exact ih j hjm hjprev
      · let n : ℕ := (j + (m : ℤ)).toNat
        have hn_eq : (n : ℤ) = j + (m : ℤ) := Int.toNat_of_nonneg (by omega)
        have hyn : y (n : ℤ) = reducedRatEq p := ih (n : ℤ) (by omega) (by omega)
        have hyn1 : y ((n : ℤ) + 1) = reducedRatEq p := ih ((n : ℤ) + 1) (by omega) (by omega)
        have hstep := hy.step n
        rw [hyn1, hyn, show (n : ℤ) - (m : ℤ) = j by omega] at hstep
        have heq := one_add_mul_div_sq_reducedRatEq hp
        have hy_sq_ne : (reducedRatEq p) ^ 2 ≠ 0 := pow_ne_zero 2 (reducedRatEq_ne_zero hp)
        have hmul : p * (y j / (reducedRatEq p) ^ 2) =
            p * (reducedRatEq p / (reducedRatEq p) ^ 2) := by linarith
        exact (div_left_inj₀ hy_sq_ne).mp (mul_left_cancel₀ hp.ne' hmul)
  exact fun k hk ↦ hback (N + m) k hk (by omega)

/-- Every non-equilibrium solution of `IsReducedRatDelaySol p m` ($p > 0$, $m \ge 1$) differs from
`reducedRatEq p` infinitely often along `ℕ`. -/
theorem IsReducedRatDelaySol.frequently_ne_reducedRatEq {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hm : 1 ≤ m) (hy : IsReducedRatDelaySol p m y)
    (hne : ∃ k : ℤ, -(m : ℤ) ≤ k ∧ y k ≠ reducedRatEq p) :
    ∃ᶠ n : ℕ in Filter.atTop, y n ≠ reducedRatEq p := fun hev ↦ by
  rcases hne with ⟨k, hk, hky⟩
  exact hky (hy.eq_reducedRatEq_of_eventually_eq hp hm
    (hev.mono fun n hn ↦ Classical.not_not.mp hn) k hk)

end BackwardUniqueness

section Orbits

/-- Canonical `ℤ → ℝ` trajectory of $y_{n+1} = 1 + p \frac{y_{n-m}}{y_n^2}$ from `init` on
`[-m, 0]` via `Dynamics.delayOrbit` (extended by `init 0` for $k < -m$). -/
noncomputable def reducedRatOrbit (p : ℝ) (m : ℕ) (init : Fin (m + 1) → ℝ) (k : ℤ) : ℝ :=
  if -(m : ℤ) ≤ k then delayOrbit (reducedRatChronoStep p m) init (k + (m : ℤ)).toNat else init 0

/-- Definitional unfolding of `reducedRatOrbit`. -/
theorem reducedRatOrbit_def (p : ℝ) (m : ℕ) (init : Fin (m + 1) → ℝ) (k : ℤ) :
    reducedRatOrbit p m init k =
      if -(m : ℤ) ≤ k then delayOrbit (reducedRatChronoStep p m) init (k + (m : ℤ)).toNat
      else init 0 := rfl

private theorem reducedRatOrbit_of_ge (p : ℝ) (m : ℕ) (init : Fin (m + 1) → ℝ) {k : ℤ}
    (hk : -(m : ℤ) ≤ k) : reducedRatOrbit p m init k =
      delayOrbit (reducedRatChronoStep p m) init (k + (m : ℤ)).toNat := by
  simp [reducedRatOrbit_def, hk]

@[simp, grind =]
theorem reducedRatOrbit_init (p : ℝ) (m : ℕ) (init : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    reducedRatOrbit p m init ((i.val : ℤ) - (m : ℤ)) = init i := by
  rw [reducedRatOrbit_of_ge _ _ _ (by omega),
    show ((i.val : ℤ) - (m : ℤ) + (m : ℤ)).toNat = i.val by omega, delayOrbit_lt _ _ i.isLt]

/-- Evaluating `reducedRatOrbit p m init` on `[-m, 0]` recovers the corresponding `init` entry. -/
theorem reducedRatOrbit_of_mem_Icc (p : ℝ) (m : ℕ) (init : Fin (m + 1) → ℝ) {k : ℤ}
    (hk₁ : -(m : ℤ) ≤ k) (hk₂ : k ≤ 0) :
    reducedRatOrbit p m init k = init ⟨(k + (m : ℤ)).toNat, by omega⟩ := by
  rw [reducedRatOrbit_of_ge _ _ _ hk₁, delayOrbit_lt _ _ (by omega)]

@[simp, grind =]
theorem reducedRatOrbit_step (p : ℝ) (m : ℕ) (init : Fin (m + 1) → ℝ) (n : ℕ) :
    reducedRatOrbit p m init ((n : ℤ) + 1) = 1 + p * (reducedRatOrbit p m init ((n : ℤ) - (m : ℤ)) /
      (reducedRatOrbit p m init (n : ℤ)) ^ 2) := by
  rw [reducedRatOrbit_of_ge _ _ _ (by omega),
    show ((n : ℤ) + 1 + (m : ℤ)).toNat = n + (m + 1) by omega, delayOrbit_add,
    reducedRatChronoStep_apply, reducedRatOrbit_of_ge _ _ _ (by omega),
    show ((n : ℤ) - (m : ℤ) + (m : ℤ)).toNat = n by omega,
    reducedRatOrbit_of_ge _ _ _ (by omega), show ((n : ℤ) + (m : ℤ)).toNat = n + m by omega]
  simp [Fin.val_last]

/-- Every `reducedRatOrbit` from a positive `init` satisfies `IsReducedRatDelaySol p m`. -/
theorem isReducedRatDelaySol_reducedRatOrbit {p : ℝ} {m : ℕ} {init : Fin (m + 1) → ℝ}
    (hinit : ∀ i : Fin (m + 1), 0 < init i) :
    IsReducedRatDelaySol p m (reducedRatOrbit p m init) :=
  ⟨fun _ hk₁ hk₂ ↦ by rw [reducedRatOrbit_of_mem_Icc p m init hk₁ hk₂]; exact hinit _,
    reducedRatOrbit_step p m init⟩

/-- Shifting `IsReducedRatDelaySol p m` by `-m` yields `IsDelaySolution` for
`reducedRatChronoStep p m`. -/
theorem isDelaySolution_shift_of_isReducedRatDelaySol {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hy : IsReducedRatDelaySol p m y) :
    IsDelaySolution (reducedRatChronoStep p m) (fun r : ℕ ↦ y ((r : ℤ) - (m : ℤ))) := fun r ↦ by
  rw [reducedRatChronoStep_apply]; dsimp only
  rw [show ((r + (m + 1) : ℕ) : ℤ) - (m : ℤ) = (r : ℤ) + 1 by omega,
    show ((r + (0 : Fin (m + 1)).val : ℕ) : ℤ) - (m : ℤ) = (r : ℤ) - (m : ℤ) by simp,
    show ((r + (Fin.last m).val : ℕ) : ℤ) - (m : ℤ) = (r : ℤ) by simp [Fin.val_last]]
  exact hy.step r

/-- Uniqueness on $[-m, \infty)$: every `IsReducedRatDelaySol p m` agrees for $k \ge -m$ with
`reducedRatOrbit` initialized by `i ↦ y (i - m)`. -/
theorem IsReducedRatDelaySol.eq_reducedRatOrbit_of_ge {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hy : IsReducedRatDelaySol p m y) {k : ℤ} (hk : -(m : ℤ) ≤ k) :
    y k = reducedRatOrbit p m (fun i : Fin (m + 1) ↦ y ((i.val : ℤ) - (m : ℤ))) k := by
  have hval := congrFun (eq_delayOrbit_of_isDelaySolution
    (isDelaySolution_shift_of_isReducedRatDelaySol hy)) (k + (m : ℤ)).toNat
  rw [reducedRatOrbit_of_ge _ _ _ hk, ← hval]
  simp only [show (((k + (m : ℤ)).toNat : ℤ) - (m : ℤ)) = k by omega]

/-- Canonical `ℤ → ℝ` trajectory of $x_{n+1} = A + B \frac{x_{n-m}}{x_n^2}$ from `init` on
`[-m, 0]` via `Dynamics.delayOrbit` (extended by `init 0` for $k < -m$). -/
noncomputable def quadRatOrbit (A B : ℝ) (m : ℕ) (init : Fin (m + 1) → ℝ) (k : ℤ) : ℝ :=
  if -(m : ℤ) ≤ k then delayOrbit (quadRatChronoStep A B m) init (k + (m : ℤ)).toNat else init 0

/-- Definitional unfolding of `quadRatOrbit`. -/
theorem quadRatOrbit_def (A B : ℝ) (m : ℕ) (init : Fin (m + 1) → ℝ) (k : ℤ) :
    quadRatOrbit A B m init k =
      if -(m : ℤ) ≤ k then delayOrbit (quadRatChronoStep A B m) init (k + (m : ℤ)).toNat
      else init 0 := rfl

private theorem quadRatOrbit_of_ge (A B : ℝ) (m : ℕ) (init : Fin (m + 1) → ℝ) {k : ℤ}
    (hk : -(m : ℤ) ≤ k) : quadRatOrbit A B m init k =
      delayOrbit (quadRatChronoStep A B m) init (k + (m : ℤ)).toNat := by
  simp [quadRatOrbit_def, hk]

@[simp, grind =]
theorem quadRatOrbit_init (A B : ℝ) (m : ℕ) (init : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    quadRatOrbit A B m init ((i.val : ℤ) - (m : ℤ)) = init i := by
  rw [quadRatOrbit_of_ge _ _ _ _ (by omega),
    show ((i.val : ℤ) - (m : ℤ) + (m : ℤ)).toNat = i.val by omega, delayOrbit_lt _ _ i.isLt]

/-- Evaluating `quadRatOrbit A B m init` on `[-m, 0]` recovers the corresponding `init` entry. -/
theorem quadRatOrbit_of_mem_Icc (A B : ℝ) (m : ℕ) (init : Fin (m + 1) → ℝ) {k : ℤ}
    (hk₁ : -(m : ℤ) ≤ k) (hk₂ : k ≤ 0) :
    quadRatOrbit A B m init k = init ⟨(k + (m : ℤ)).toNat, by omega⟩ := by
  rw [quadRatOrbit_of_ge _ _ _ _ hk₁, delayOrbit_lt _ _ (by omega)]

@[simp, grind =]
theorem quadRatOrbit_step (A B : ℝ) (m : ℕ) (init : Fin (m + 1) → ℝ) (n : ℕ) :
    quadRatOrbit A B m init ((n : ℤ) + 1) = A + B * (quadRatOrbit A B m init ((n : ℤ) - (m : ℤ)) /
      (quadRatOrbit A B m init (n : ℤ)) ^ 2) := by
  rw [quadRatOrbit_of_ge _ _ _ _ (by omega),
    show ((n : ℤ) + 1 + (m : ℤ)).toNat = n + (m + 1) by omega, delayOrbit_add,
    quadRatChronoStep_apply, quadRatOrbit_of_ge _ _ _ _ (by omega),
    show ((n : ℤ) - (m : ℤ) + (m : ℤ)).toNat = n by omega,
    quadRatOrbit_of_ge _ _ _ _ (by omega), show ((n : ℤ) + (m : ℤ)).toNat = n + m by omega]
  simp [Fin.val_last]

/-- Every `quadRatOrbit` from a positive `init` satisfies `IsQuadRatDelaySol A B m`. -/
theorem isQuadRatDelaySol_quadRatOrbit {A B : ℝ} {m : ℕ} {init : Fin (m + 1) → ℝ}
    (hinit : ∀ i : Fin (m + 1), 0 < init i) :
    IsQuadRatDelaySol A B m (quadRatOrbit A B m init) :=
  ⟨fun _ hk₁ hk₂ ↦ by rw [quadRatOrbit_of_mem_Icc A B m init hk₁ hk₂]; exact hinit _,
    quadRatOrbit_step A B m init⟩

/-- Shifting `IsQuadRatDelaySol A B m` by `-m` yields `IsDelaySolution` for
`quadRatChronoStep A B m`. -/
theorem isDelaySolution_shift_of_isQuadRatDelaySol {A B : ℝ} {m : ℕ} {x : ℤ → ℝ}
    (hx : IsQuadRatDelaySol A B m x) :
    IsDelaySolution (quadRatChronoStep A B m) (fun r : ℕ ↦ x ((r : ℤ) - (m : ℤ))) := fun r ↦ by
  rw [quadRatChronoStep_apply]; dsimp only
  rw [show ((r + (m + 1) : ℕ) : ℤ) - (m : ℤ) = (r : ℤ) + 1 by omega,
    show ((r + (0 : Fin (m + 1)).val : ℕ) : ℤ) - (m : ℤ) = (r : ℤ) - (m : ℤ) by simp,
    show ((r + (Fin.last m).val : ℕ) : ℤ) - (m : ℤ) = (r : ℤ) by simp [Fin.val_last]]
  exact hx.step r

/-- Uniqueness on $[-m, \infty)$: every `IsQuadRatDelaySol A B m` agrees for $k \ge -m$ with
`quadRatOrbit` initialized by `i ↦ x (i - m)`. -/
theorem IsQuadRatDelaySol.eq_quadRatOrbit_of_ge {A B : ℝ} {m : ℕ} {x : ℤ → ℝ}
    (hx : IsQuadRatDelaySol A B m x) {k : ℤ} (hk : -(m : ℤ) ≤ k) :
    x k = quadRatOrbit A B m (fun i : Fin (m + 1) ↦ x ((i.val : ℤ) - (m : ℤ))) k := by
  have hval := congrFun (eq_delayOrbit_of_isDelaySolution
    (isDelaySolution_shift_of_isQuadRatDelaySol hx)) (k + (m : ℤ)).toNat
  rw [quadRatOrbit_of_ge _ _ _ _ hk, ← hval]
  simp only [show (((k + (m : ℤ)).toNat : ℤ) - (m : ℤ)) = k by omega]

end Orbits

end Papers.arxiv_2112_09983
