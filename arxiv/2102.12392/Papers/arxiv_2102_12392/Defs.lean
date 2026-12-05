module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Pletser, "Closed Form Equations
   for Triangular Numbers Multiple of Other Triangular Numbers", arXiv:2102.12392 (v1),
   https://arxiv.org/abs/2102.12392. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.Pell
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Triangular Numbers and Rank-`r` Recurrence Equations (`arXiv:2102.12392v1`, Section 1)

Core definitions and recurrence identities for triangular numbers `T_t = t (t + 1) / 2` and
multiples `T_\xi = k T_t` from Section 1 of Vladimir Pletser, *"Closed Form Equations for
Triangular Numbers Multiple of Other Triangular Numbers"* (`arXiv:2102.12392v1`).

## Main declarations

- `Papers.arxiv_2102_12392.triangularNumber` — integer-valued triangular number
  `T_t = t * (t + 1) / 2` for `t : ℤ` (`main.tex:36, 69`).
- `Papers.arxiv_2102_12392.triangularReal` — real-valued triangular polynomial
  `T_t = t * (t + 1) / 2` for `t : ℝ`.
- `Papers.arxiv_2102_12392.IsTriangularMultiple` — predicate `T_\xi = k T_t` (``).
- `Papers.arxiv_2102_12392.isTriangularMultiple_zero_iff`, `isTriangularMultiple_one_iff`,
  `isTriangularMultiple_sq_bound`, `isTriangularMultiple_sq_finite`,
  `isTriangularMultiple_sq_le_five`, `isTriangularMultiple_sq_two_pos_solutions_counterexample`,
  `isTriangularMultiple_infinite_of_not_isSquare` — solution classifications and bounds for
  `k = 0`, `k = 1`, `k = m ^ 2` (`m ≥ 2`), and positive non-square `k` (`main.tex:18-21, 44-47`).
- `Papers.arxiv_2102_12392.IsRankRecurrence` — rank-`r` linear non-homogeneous recurrence
  `u_n = 2 (\kappa + 1) u_{n - r} - u_{n - 2 r} + \kappa` (``, ``).
- `Papers.arxiv_2102_12392.IsTriangularRecurrence` — induced recurrence for `T_{t_n}` and
  `T_{\xi_n}` (``, ``).
- `Papers.arxiv_2102_12392.isRankRecurrence_eq_of_eq_on_window` — uniqueness of a rank-`r`
  recurrence solution on `ℤ` from `2 r` consecutive initial values (`main.tex:122-128`).
- `Papers.arxiv_2102_12392.mkRankRecurrenceInt`, `mkRankRecurrenceInt_seed`,
  `mkRankRecurrenceInt_step`, `mkRankRecurrenceInt_isRankRecurrence`,
  `isRankRecurrence_int_valued` — integer-valued rank-`r` recurrence builder and integrality.
- `Papers.arxiv_2102_12392.triangularReal_isTriangularRecurrence` — derivation of the
  triangular-value recurrences (``) and (``) from
  (``) and (``).
- `Papers.arxiv_2102_12392.isTriangularMultiple_of_triangularRecurrence` — propagation of
  `T_{\xi_n} = k T_{t_n}` across all `n : ℤ` from `2 r` consecutive seed indices.

## Source correspondence

- `main.tex` (`arXiv:2102.12392v1`), Abstract and Section 1
  (`main.tex:18-21, 34-73`), equations ``, ``, ``,
  ``, ``, and symmetry `t_j = t_{-(j+1)}` (`main.tex:69, 126`).

## Formalization Notes

- **Square-multiplier uniqueness claim (`main.tex:20-21, 44-46`)**: The Abstract and Section 1
  claim that when `k` is a squared integer there is either no or only one positive solution of
  `T_\xi = k T_t`. While the non-negative solution set is always finite for `k = m ^ 2` with
  `m ≥ 2` (`isTriangularMultiple_sq_finite`), uniqueness fails in general: for `k = 6930 ^ 2`,
  both `(1, 9800)` and `(1732, 12006224)` are positive solutions
  (`isTriangularMultiple_sq_two_pos_solutions_counterexample`).
-/

public section

namespace Papers.arxiv_2102_12392

/-- The `t`-th triangular number `T_t = t (t + 1) / 2` extended to all integers `t : ℤ`
(`main.tex:36, 68-69`). -/
@[expose] def triangularNumber (t : ℤ) : ℤ :=
  t * (t + 1) / 2

/-- Unfolding lemma for `triangularNumber`. -/
theorem triangularNumber_def (t : ℤ) :
    triangularNumber t = t * (t + 1) / 2 :=
  rfl

/-- Exact divisibility identity `2 * triangularNumber t = t * (t + 1)`. -/
@[simp]
theorem two_mul_triangularNumber (t : ℤ) :
    2 * triangularNumber t = t * (t + 1) := by
  rw [triangularNumber_def]
  have heven : Even (t * (t + 1)) := by
    rcases Int.even_or_odd t with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (2 * m + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
  obtain ⟨q, hq⟩ := heven
  omega

/-- Negative-index reflection symmetry `T_{-t} = T_{t - 1}` (`main.tex:69`). -/
@[simp]
theorem triangularNumber_neg (t : ℤ) :
    triangularNumber (-t) = triangularNumber (t - 1) := by
  have h1 := two_mul_triangularNumber (-t)
  have h2 := two_mul_triangularNumber (t - 1)
  linarith [show (-t) * (-t + 1) = (t - 1) * (t - 1 + 1) by ring]

/-- Discriminant identity `8 T_t + 1 = (2 t + 1) ^ 2`. -/
theorem eight_mul_triangularNumber_add_one (t : ℤ) :
    8 * triangularNumber t + 1 = (2 * t + 1) ^ 2 := by
  have h := two_mul_triangularNumber t
  linarith [show 4 * (t * (t + 1)) + 1 = (2 * t + 1) ^ 2 by ring]

/-- Value of `triangularNumber` at `0`. -/
@[simp]
theorem triangularNumber_zero : triangularNumber 0 = 0 := by
  decide

/-- Value of `triangularNumber` at `-1`. -/
theorem triangularNumber_neg_one : triangularNumber (-1) = 0 := by
  decide

/-- Value of `triangularNumber` at `1`. -/
@[simp]
theorem triangularNumber_one : triangularNumber 1 = 1 := by
  decide

/-- Real-valued triangular polynomial `T_t = t (t + 1) / 2` used in closed-form equations
(`main.tex:36, 171, 198, 284, 337`). -/
@[expose] noncomputable def triangularReal (t : ℝ) : ℝ :=
  t * (t + 1) / 2

/-- Unfolding lemma for `triangularReal`. -/
theorem triangularReal_def (t : ℝ) :
    triangularReal t = t * (t + 1) / 2 :=
  rfl

/-- Evaluation lemma for `triangularReal`. -/
@[simp]
theorem triangularReal_apply (t : ℝ) :
    triangularReal t = t * (t + 1) / 2 :=
  rfl

/-- Negative-index reflection symmetry `T_{-t} = T_{t - 1}` over `ℝ` (`main.tex:69`). -/
theorem triangularReal_neg (t : ℝ) :
    triangularReal (-t) = triangularReal (t - 1) := by
  simp only [triangularReal_apply]
  ring

/-- Coercion compatibility between `triangularNumber` and `triangularReal`. -/
@[simp]
theorem cast_triangularNumber (t : ℤ) :
    (triangularNumber t : ℝ) = triangularReal (t : ℝ) := by
  have h : (2 : ℝ) * (triangularNumber t : ℝ) = (t : ℝ) * ((t : ℝ) + 1) := by
    exact_mod_cast two_mul_triangularNumber t
  simp only [triangularReal_apply]
  linarith

/-- Discriminant identity `8 T_t + 1 = (2 t + 1) ^ 2` over `ℝ`. -/
theorem eight_mul_triangularReal_add_one (t : ℝ) :
    8 * triangularReal t + 1 = (2 * t + 1) ^ 2 := by
  simp only [triangularReal_apply]
  ring

/-- The Diophantine relation `T_\xi = k T_t` (``, `main.tex:41`). -/
@[expose] def IsTriangularMultiple (k t ξ : ℤ) : Prop :=
  triangularNumber ξ = k * triangularNumber t

/-- Unfolding equivalence for `IsTriangularMultiple`. -/
@[simp]
theorem isTriangularMultiple_iff (k t ξ : ℤ) :
    IsTriangularMultiple k t ξ ↔ triangularNumber ξ = k * triangularNumber t :=
  Iff.rfl

/-- Characterization of `T_\xi = 0 * T_t` (`main.tex:66-67`): `T_\xi = 0 ↔ \xi = 0 ∨ \xi = -1`. -/
theorem isTriangularMultiple_zero_iff (t ξ : ℤ) :
    IsTriangularMultiple 0 t ξ ↔ ξ = 0 ∨ ξ = -1 := by
  simp only [isTriangularMultiple_iff, zero_mul]
  constructor
  · intro h
    have h2 : ξ * (ξ + 1) = 0 := by
      have := two_mul_triangularNumber ξ
      omega
    rcases mul_eq_zero.mp h2 with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by omega)
  · rintro (rfl | rfl) <;> simp

/-- Characterization of `T_\xi = 1 * T_t` (`main.tex:66-67`):
`T_\xi = T_t ↔ \xi = t ∨ \xi = -t - 1`. -/
theorem isTriangularMultiple_one_iff (t ξ : ℤ) :
    IsTriangularMultiple 1 t ξ ↔ ξ = t ∨ ξ = -t - 1 := by
  simp only [isTriangularMultiple_iff, one_mul]
  constructor
  · intro h
    have h2 : (ξ - t) * (ξ + t + 1) = 0 := by
      have ht := two_mul_triangularNumber t
      have hξ := two_mul_triangularNumber ξ
      nlinarith
    rcases mul_eq_zero.mp h2 with h0 | h1
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rintro (rfl | rfl)
    · rfl
    · have : (-t - 1 : ℤ) = -(t + 1) := by ring
      rw [this, triangularNumber_neg]
      ring_nf

/-- Pell-type quadratic reformulation of `T_\xi = k T_t`:
`(2 \xi + 1) ^ 2 - k (2 t + 1) ^ 2 = 1 - k`. -/
theorem isTriangularMultiple_iff_pell (k t ξ : ℤ) :
    IsTriangularMultiple k t ξ ↔
      (2 * ξ + 1) ^ 2 - k * (2 * t + 1) ^ 2 = 1 - k := by
  simp only [isTriangularMultiple_iff]
  have ht : k * (8 * triangularNumber t + 1) = k * (2 * t + 1) ^ 2 := by
    rw [eight_mul_triangularNumber_add_one t]
  have hξ := eight_mul_triangularNumber_add_one ξ
  constructor
  · intro h
    linarith [show k * (8 * triangularNumber t + 1) = 8 * (k * triangularNumber t) + k by ring]
  · intro h
    have h8 : 8 * triangularNumber ξ = 8 * (k * triangularNumber t) := by
      linarith [show k * (8 * triangularNumber t + 1) = 8 * (k * triangularNumber t) + k by ring]
    omega

/-- For any squared integer multiplier `k = m ^ 2` with `m ≥ 2`, every non-negative integer
solution `(t, \xi)` (`t ≥ 0`, `\xi ≥ 0`) of `T_\xi = m ^ 2 T_t` satisfies the finite upper bounds
`m (2 t + 1) ≤ m ^ 2 - 1` and `2 \xi + 1 ≤ m ^ 2 - 2` (`main.tex:20-21, 44-46`). -/
theorem isTriangularMultiple_sq_bound {m t ξ : ℤ} (hm : 2 ≤ m) (ht : 0 ≤ t) (hξ : 0 ≤ ξ)
    (h : IsTriangularMultiple (m ^ 2) t ξ) :
    m * (2 * t + 1) ≤ m ^ 2 - 1 ∧ 2 * ξ + 1 ≤ m ^ 2 - 2 := by
  rw [isTriangularMultiple_iff_pell] at h
  have hfac : (m * (2 * t + 1) - (2 * ξ + 1)) * (m * (2 * t + 1) + (2 * ξ + 1)) = m ^ 2 - 1 := by
    linarith [show (m * (2 * t + 1) - (2 * ξ + 1)) * (m * (2 * t + 1) + (2 * ξ + 1)) =
      m ^ 2 * (2 * t + 1) ^ 2 - (2 * ξ + 1) ^ 2 by ring]
  have hm2_pos : 0 < m ^ 2 - 1 := by nlinarith
  have hsum_pos : 0 < m * (2 * t + 1) + (2 * ξ + 1) := by nlinarith
  have hdiff_pos : 0 < m * (2 * t + 1) - (2 * ξ + 1) := by
    by_contra hle
    push Not at hle
    have hnonpos : (m * (2 * t + 1) - (2 * ξ + 1)) * (m * (2 * t + 1) + (2 * ξ + 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hsum_pos)
    linarith
  have hdiff_ge : 1 ≤ m * (2 * t + 1) - (2 * ξ + 1) := by omega
  have hsum_le : m * (2 * t + 1) + (2 * ξ + 1) ≤ m ^ 2 - 1 := by nlinarith
  constructor <;> omega

/-- For any squared integer multiplier `k = m ^ 2` with `m ≥ 2`, the set of non-negative integer
solutions `(t, \xi)` (`t ≥ 0`, `\xi ≥ 0`) of `T_\xi = m ^ 2 T_t` is finite, lying inside
`[0, m ^ 2] × [0, m ^ 2]` (`main.tex:20-21, 44-46`). -/
theorem isTriangularMultiple_sq_finite {m : ℤ} (hm : 2 ≤ m) :
    {p : ℤ × ℤ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ IsTriangularMultiple (m ^ 2) p.1 p.2}.Finite := by
  refine ((Set.finite_Icc 0 (m ^ 2)).prod (Set.finite_Icc 0 (m ^ 2))).subset ?_
  rintro ⟨t, ξ⟩ ⟨ht, hξ, hmul⟩
  obtain ⟨h1, h2⟩ := isTriangularMultiple_sq_bound hm ht hξ hmul
  have h1' : 2 * t + 1 ≤ m ^ 2 - 1 := by nlinarith
  exact ⟨⟨ht, by omega⟩, ⟨hξ, by omega⟩⟩

/-- For `k = m ^ 2` with `2 ≤ m ≤ 5` (`k ∈ {4, 9, 16, 25}`), the unique non-negative solution of
`T_\xi = m ^ 2 T_t` is `(0, 0)`, so there are no positive solutions (`main.tex:20-21, 44-46`). -/
theorem isTriangularMultiple_sq_le_five {m t ξ : ℤ} (hm : 2 ≤ m) (hm5 : m ≤ 5)
    (ht : 0 ≤ t) (hξ : 0 ≤ ξ) (h : IsTriangularMultiple (m ^ 2) t ξ) :
    t = 0 ∧ ξ = 0 := by
  obtain ⟨hb, _⟩ := isTriangularMultiple_sq_bound hm ht hξ h
  by_cases ht0 : t = 0
  · subst ht0
    rw [isTriangularMultiple_iff_pell] at h
    have hξsq : (2 * ξ + 1) ^ 2 = 1 := by linarith
    exact ⟨rfl, by nlinarith⟩
  · exfalso
    by_cases ht1 : t = 1
    · subst ht1
      rw [isTriangularMultiple_iff_pell] at h
      have hsq : (2 * ξ + 1) ^ 2 = 8 * m ^ 2 + 1 := by linarith
      have hlo : (3 * m - 1) ^ 2 < (2 * ξ + 1) ^ 2 := by nlinarith
      have hhi : (2 * ξ + 1) ^ 2 < (3 * m) ^ 2 := by nlinarith
      have hle1 : 3 * m - 1 < 2 * ξ + 1 := by nlinarith
      have hle2 : 2 * ξ + 1 < 3 * m := by nlinarith
      omega
    · have ht2 : 2 ≤ t := by omega
      have h5m : 5 * m ≤ m * (2 * t + 1) := by nlinarith
      have hm2 : m ^ 2 ≤ 5 * m := by nlinarith
      linarith [hb, h5m, hm2]

/-- For `k = 36 = 6 ^ 2`, `(t, \xi) = (1, 8)` is a positive integer solution of `T_\xi = 36 T_t`
(`main.tex:20-21, 44-46`). -/
theorem isTriangularMultiple_thirtySix_witness :
    IsTriangularMultiple (6 ^ 2) 1 8 := by
  rw [isTriangularMultiple_iff]
  decide

/-- Counterexample to the claim in the Abstract and Section 1 (`main.tex:20-21, 44-46`) that a
squared integer multiplier `k = m ^ 2` admits at most one positive solution: for `k = 6930 ^ 2`,
both `(1, 9800)` and `(1732, 12006224)` satisfy `T_\xi = 6930 ^ 2 T_t`. -/
theorem isTriangularMultiple_sq_two_pos_solutions_counterexample :
    IsTriangularMultiple (6930 ^ 2) 1 9800 ∧
    IsTriangularMultiple (6930 ^ 2) 1732 12006224 ∧
    (1 : ℤ) ≠ 1732 := by
  refine ⟨?_, ?_, by decide⟩ <;> · rw [isTriangularMultiple_iff_pell]; norm_num

/-- For every positive non-square integer `k > 0`, there are infinitely many positive integer
solutions `(t, \xi)` (`t > 0`, `\xi > 0`) to `T_\xi = k T_t` (`main.tex:18-20, 46-47`). -/
theorem isTriangularMultiple_infinite_of_not_isSquare {k : ℤ} (hk : 0 < k) (hnsq : ¬IsSquare k) :
    {p : ℤ × ℤ | 0 < p.1 ∧ 0 < p.2 ∧ IsTriangularMultiple k p.1 p.2}.Infinite := by
  obtain ⟨a, ha⟩ := Pell.IsFundamental.exists_of_not_isSquare hk hnsq
  obtain ⟨_, hay0, _⟩ := (Pell.pos_generator_iff_fundamental a).mpr ha
  let b : ℕ → Pell.Solution₁ k := fun n ↦ a ^ (2 * (n + 1))
  let t : ℕ → ℤ := fun n ↦ ((b n).x + (b n).y - 1) / 2
  let ξ : ℕ → ℤ := fun n ↦ ((b n).x + k * (b n).y - 1) / 2
  have hb_spec : ∀ n : ℕ, 0 < t n ∧ 0 < ξ n ∧
      2 * t n + 1 = (b n).x + (b n).y ∧ 2 * ξ n + 1 = (b n).x + k * (b n).y := by
    intro n
    set c : Pell.Solution₁ k := a ^ (n + 1)
    have hcx : 0 < c.x := Pell.Solution₁.x_pow_pos ha.x_pos (n + 1)
    have hcy : 0 < c.y := Pell.Solution₁.y_pow_succ_pos ha.x_pos hay0 n
    have hbc : b n = c * c := by dsimp [b, c]; rw [two_mul, pow_add]
    have hbx : (b n).x = 2 * c.x ^ 2 - 1 := by
      rw [hbc, Pell.Solution₁.x_mul]
      linarith [c.prop, show c.x * c.x = c.x ^ 2 by ring, show c.y * c.y = c.y ^ 2 by ring]
    have hby : (b n).y = 2 * (c.x * c.y) := by rw [hbc, Pell.Solution₁.y_mul]; ring
    have ht_eq : t n = c.x ^ 2 + c.x * c.y - 1 := by dsimp [t]; rw [hbx, hby]; omega
    have hξ_eq : ξ n = c.x ^ 2 + k * (c.x * c.y) - 1 := by
      have hnum : (b n).x + k * (b n).y - 1 = 2 * (c.x ^ 2 + k * (c.x * c.y) - 1) := by
        rw [hbx, hby]; ring
      dsimp [ξ]; rw [hnum]; omega
    have hcx2 : 1 ≤ c.x ^ 2 := by nlinarith
    have hcxy : 1 ≤ c.x * c.y := by nlinarith
    have hkcxy : 1 ≤ k * (c.x * c.y) := by nlinarith
    exact ⟨by omega, by omega, by rw [ht_eq, hbx, hby]; ring, by rw [hξ_eq, hbx, hby]; ring⟩
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (t n, ξ n)) ?_ ?_
  · intro m n hmn
    obtain ⟨_, _, ht2m, hξ2m⟩ := hb_spec m
    obtain ⟨_, _, ht2n, hξ2n⟩ := hb_spec n
    rcases Prod.mk.inj hmn with ⟨htm, hξm⟩
    have hkby : (k - 1) * (b m).y = (k - 1) * (b n).y := by
      have h1 : (k - 1) * (b m).y = (2 * ξ m + 1) - (2 * t m + 1) := by rw [ht2m, hξ2m]; ring
      have h2 : (k - 1) * (b n).y = (2 * ξ n + 1) - (2 * t n + 1) := by rw [ht2n, hξ2n]; ring
      rw [h1, h2, htm, hξm]
    have hby_eq : (b m).y = (b n).y := mul_left_cancel₀ (fun h0 ↦ hnsq ⟨1, by omega⟩) hkby
    have hexp : ((2 * (m + 1) : ℕ) : ℤ) = ((2 * (n + 1) : ℕ) : ℤ) :=
      ha.y_strictMono.injective (by simpa only [b, zpow_natCast] using hby_eq)
    omega
  · intro n
    obtain ⟨htn, hξn, ht2n, hξ2n⟩ := hb_spec n
    refine ⟨htn, hξn, (isTriangularMultiple_iff_pell k (t n) (ξ n)).mpr ?_⟩
    rw [ht2n, hξ2n]
    calc ((b n).x + k * (b n).y) ^ 2 - k * ((b n).x + (b n).y) ^ 2
        = (1 - k) * ((b n).x ^ 2 - k * (b n).y ^ 2) := by ring
      _ = 1 - k := by rw [(b n).prop]; ring

/-- Rank-`r` linear non-homogeneous recurrence satisfied by `t_n` (``) and `\xi_n`
(``) (`main.tex:52-53`). -/
@[expose] def IsRankRecurrence (r : ℕ) (κ : ℝ) (u : ℤ → ℝ) : Prop :=
  ∀ n : ℤ, u n = 2 * (κ + 1) * u (n - (r : ℤ)) - u (n - 2 * (r : ℤ)) + κ

/-- Unfolding equivalence for `IsRankRecurrence`. -/
theorem isRankRecurrence_iff (r : ℕ) (κ : ℝ) (u : ℤ → ℝ) :
    IsRankRecurrence r κ u ↔
      ∀ n : ℤ, u n = 2 * (κ + 1) * u (n - (r : ℤ)) - u (n - 2 * (r : ℤ)) + κ :=
  Iff.rfl

/-- Induced linear non-homogeneous recurrence satisfied by `T_{t_n}` (`C = 1`, ``)
and `T_{\xi_n}` (`C = k`, ``) (`main.tex:54-55`). -/
@[expose] def IsTriangularRecurrence (r : ℕ) (κ γ C : ℝ) (w : ℤ → ℝ) : Prop :=
  ∀ n : ℤ, w n =
    (4 * (κ + 1) ^ 2 - 2) * w (n - (r : ℤ)) - w (n - 2 * (r : ℤ)) + C * (triangularReal κ - γ)

/-- Unfolding equivalence for `IsTriangularRecurrence`. -/
theorem isTriangularRecurrence_iff (r : ℕ) (κ γ C : ℝ) (w : ℤ → ℝ) :
    IsTriangularRecurrence r κ γ C w ↔
      ∀ n : ℤ, w n =
        (4 * (κ + 1) ^ 2 - 2) * w (n - (r : ℤ)) - w (n - 2 * (r : ℤ)) +
          C * (triangularReal κ - γ) :=
  Iff.rfl

/-- Forward step of `IsRankRecurrence` at index `m + 2 r`. -/
theorem IsRankRecurrence.step_forward {r : ℕ} {κ : ℝ} {u : ℤ → ℝ}
    (hu : IsRankRecurrence r κ u) (m : ℤ) :
    u (m + 2 * (r : ℤ)) = 2 * (κ + 1) * u (m + (r : ℤ)) - u m + κ := by
  have h := hu (m + 2 * (r : ℤ))
  have h1 : m + 2 * (r : ℤ) - (r : ℤ) = m + (r : ℤ) := by ring
  have h2 : m + 2 * (r : ℤ) - 2 * (r : ℤ) = m := by ring
  rw [h1, h2] at h
  exact h

/-- Backward step of `IsRankRecurrence` solving for `u m` from `u (m + r)` and `u (m + 2 r)`. -/
theorem IsRankRecurrence.step_backward {r : ℕ} {κ : ℝ} {u : ℤ → ℝ}
    (hu : IsRankRecurrence r κ u) (m : ℤ) :
    u m = 2 * (κ + 1) * u (m + (r : ℤ)) - u (m + 2 * (r : ℤ)) + κ := by
  have h := hu.step_forward m
  linarith

/-- Forward step of `IsTriangularRecurrence` at index `m + 2 r`. -/
theorem IsTriangularRecurrence.step_forward {r : ℕ} {κ γ C : ℝ} {w : ℤ → ℝ}
    (hw : IsTriangularRecurrence r κ γ C w) (m : ℤ) :
    w (m + 2 * (r : ℤ)) =
      (4 * (κ + 1) ^ 2 - 2) * w (m + (r : ℤ)) - w m + C * (triangularReal κ - γ) := by
  have h := hw (m + 2 * (r : ℤ))
  have h1 : m + 2 * (r : ℤ) - (r : ℤ) = m + (r : ℤ) := by ring
  have h2 : m + 2 * (r : ℤ) - 2 * (r : ℤ) = m := by ring
  rw [h1, h2] at h
  exact h

/-- Uniqueness of solutions to `IsRankRecurrence`: any two solutions on `ℤ` agreeing on `2 r`
consecutive integers `n₀, ..., n₀ + 2 r - 1` are equal everywhere (`main.tex:122-128`). -/
theorem isRankRecurrence_eq_of_eq_on_window {r : ℕ} (hr : 1 ≤ r) {κ : ℝ} {u v : ℤ → ℝ}
    (hu : IsRankRecurrence r κ u) (hv : IsRankRecurrence r κ v) (n₀ : ℤ)
    (hinit : ∀ j : ℕ, j < 2 * r → u (n₀ + (j : ℤ)) = v (n₀ + (j : ℤ))) :
    ∀ n : ℤ, u n = v n := by
  have hfwd : ∀ k : ℕ, u (n₀ + (k : ℤ)) = v (n₀ + (k : ℤ)) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases hk : k < 2 * r
      · exact hinit k hk
      · have hk2 : 2 * r ≤ k := Nat.not_lt.mp hk
        set m : ℤ := n₀ + ((k - 2 * r : ℕ) : ℤ)
        have hm_eq : m + 2 * (r : ℤ) = n₀ + (k : ℤ) := by dsimp [m]; omega
        have hm1_eq : m + (r : ℤ) = n₀ + ((k - r : ℕ) : ℤ) := by dsimp [m]; omega
        have h1 := ih (k - r) (by omega)
        have h2 := ih (k - 2 * r) (by omega)
        rw [← hm_eq, hu.step_forward m, hv.step_forward m, hm1_eq, h1, h2]
  have hbwd : ∀ k : ℕ, u (n₀ - (k : ℤ)) = v (n₀ - (k : ℤ)) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      cases k with
      | zero => simpa using hinit 0 (by omega)
      | succ k' =>
        set m : ℤ := n₀ - ((k' + 1 : ℕ) : ℤ)
        have hstep1 : u (m + (r : ℤ)) = v (m + (r : ℤ)) := by
          by_cases hle : r ≤ k' + 1
          · have hrew : m + (r : ℤ) = n₀ - ((k' + 1 - r : ℕ) : ℤ) := by dsimp [m]; omega
            rw [hrew]; exact ih (k' + 1 - r) (by omega)
          · have hrew : m + (r : ℤ) = n₀ + ((r - (k' + 1) : ℕ) : ℤ) := by dsimp [m]; omega
            rw [hrew]; exact hfwd (r - (k' + 1))
        have hstep2 : u (m + 2 * (r : ℤ)) = v (m + 2 * (r : ℤ)) := by
          by_cases hle : 2 * r ≤ k' + 1
          · have hrew : m + 2 * (r : ℤ) = n₀ - ((k' + 1 - 2 * r : ℕ) : ℤ) := by dsimp [m]; omega
            rw [hrew]; exact ih (k' + 1 - 2 * r) (by omega)
          · have hrew : m + 2 * (r : ℤ) = n₀ + ((2 * r - (k' + 1) : ℕ) : ℤ) := by dsimp [m]; omega
            rw [hrew]; exact hfwd (2 * r - (k' + 1))
        rw [hu.step_backward m, hv.step_backward m, hstep1, hstep2]
  intro n
  by_cases hn : n₀ ≤ n
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hn)
    rw [show n = n₀ + (k : ℤ) by omega]; exact hfwd k
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hn)))
    rw [show n = n₀ - (k : ℤ) by omega]; exact hbwd k

/-- Uniqueness of solutions to `IsTriangularRecurrence` from `2 r` consecutive initial values. -/
theorem isTriangularRecurrence_eq_of_eq_on_window {r : ℕ} (hr : 1 ≤ r) {κ γ C : ℝ}
    {w₁ w₂ : ℤ → ℝ} (hw₁ : IsTriangularRecurrence r κ γ C w₁)
    (hw₂ : IsTriangularRecurrence r κ γ C w₂) (n₀ : ℤ)
    (hinit : ∀ j : ℕ, j < 2 * r → w₁ (n₀ + (j : ℤ)) = w₂ (n₀ + (j : ℤ))) :
    ∀ n : ℤ, w₁ n = w₂ n := by
  have hfwd : ∀ k : ℕ, w₁ (n₀ + (k : ℤ)) = w₂ (n₀ + (k : ℤ)) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases hk : k < 2 * r
      · exact hinit k hk
      · have hk2 : 2 * r ≤ k := Nat.not_lt.mp hk
        set m : ℤ := n₀ + ((k - 2 * r : ℕ) : ℤ)
        have hm_eq : m + 2 * (r : ℤ) = n₀ + (k : ℤ) := by dsimp [m]; omega
        have hm1_eq : m + (r : ℤ) = n₀ + ((k - r : ℕ) : ℤ) := by dsimp [m]; omega
        have h1 := ih (k - r) (by omega)
        have h2 := ih (k - 2 * r) (by omega)
        rw [← hm_eq, hw₁.step_forward m, hw₂.step_forward m, hm1_eq, h1, h2]
  have hbwd : ∀ k : ℕ, w₁ (n₀ - (k : ℤ)) = w₂ (n₀ - (k : ℤ)) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      cases k with
      | zero => simpa using hinit 0 (by omega)
      | succ k' =>
        set m : ℤ := n₀ - ((k' + 1 : ℕ) : ℤ)
        have hstep1 : w₁ (m + (r : ℤ)) = w₂ (m + (r : ℤ)) := by
          by_cases hle : r ≤ k' + 1
          · have hrew : m + (r : ℤ) = n₀ - ((k' + 1 - r : ℕ) : ℤ) := by dsimp [m]; omega
            rw [hrew]; exact ih (k' + 1 - r) (by omega)
          · have hrew : m + (r : ℤ) = n₀ + ((r - (k' + 1) : ℕ) : ℤ) := by dsimp [m]; omega
            rw [hrew]; exact hfwd (r - (k' + 1))
        have hstep2 : w₁ (m + 2 * (r : ℤ)) = w₂ (m + 2 * (r : ℤ)) := by
          by_cases hle : 2 * r ≤ k' + 1
          · have hrew : m + 2 * (r : ℤ) = n₀ - ((k' + 1 - 2 * r : ℕ) : ℤ) := by dsimp [m]; omega
            rw [hrew]; exact ih (k' + 1 - 2 * r) (by omega)
          · have hrew : m + 2 * (r : ℤ) = n₀ + ((2 * r - (k' + 1) : ℕ) : ℤ) := by dsimp [m]; omega
            rw [hrew]; exact hfwd (2 * r - (k' + 1))
        have hf1 := hw₁.step_forward m
        have hf2 := hw₂.step_forward m
        rw [hstep1, hstep2] at hf1
        linarith
  intro n
  by_cases hn : n₀ ≤ n
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hn)
    rw [show n = n₀ + (k : ℤ) by omega]; exact hfwd k
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hn)))
    rw [show n = n₀ - (k : ℤ) by omega]; exact hbwd k

/-- Quadratic Pell-type invariant `(2 u_n + 1)^2 - 2 (\kappa + 1) (2 u_n + 1) (2 u_{n-r} + 1) +
(2 u_{n-r} + 1)^2 = -4 \gamma - 2 \kappa` propagated along every residue class modulo `r`
from the initial window `0 ≤ m < r`. -/
theorem rankRecurrence_quadratic_invariant {r : ℕ} (hr : 1 ≤ r) {κ γ : ℝ} {u : ℤ → ℝ}
    (hu : IsRankRecurrence r κ u)
    (hinit : ∀ m : ℕ, m < r →
      (2 * u m + 1) ^ 2 - 2 * (κ + 1) * (2 * u m + 1) * (2 * u ((m : ℤ) - (r : ℤ)) + 1) +
        (2 * u ((m : ℤ) - (r : ℤ)) + 1) ^ 2 = -4 * γ - 2 * κ) :
    ∀ n : ℤ,
      (2 * u n + 1) ^ 2 - 2 * (κ + 1) * (2 * u n + 1) * (2 * u (n - (r : ℤ)) + 1) +
        (2 * u (n - (r : ℤ)) + 1) ^ 2 = -4 * γ - 2 * κ := by
  set c : ℝ := κ + 1
  let v : ℤ → ℝ := fun n ↦ 2 * u n + 1
  let Q : ℤ → ℝ := fun n ↦ v n ^ 2 - 2 * c * v n * v (n - (r : ℤ)) + v (n - (r : ℤ)) ^ 2
  have hv_rec : ∀ m : ℤ, v m + v (m - 2 * (r : ℤ)) = 2 * c * v (m - (r : ℤ)) := by
    intro m
    have hm := hu m
    dsimp [v, c]
    linarith
  have hQ_step : ∀ m : ℤ, Q m = Q (m - (r : ℤ)) := by
    intro m
    have hrm := hv_rec m
    have hsub : m - (r : ℤ) - (r : ℤ) = m - 2 * (r : ℤ) := by ring
    dsimp [Q]
    rw [hsub]
    calc
      v m ^ 2 - 2 * c * v m * v (m - (r : ℤ)) + v (m - (r : ℤ)) ^ 2
          = (v m + v (m - 2 * (r : ℤ)) - 2 * c * v (m - (r : ℤ))) * (v m - v (m - 2 * (r : ℤ))) +
              (v (m - (r : ℤ)) ^ 2 - 2 * c * v (m - (r : ℤ)) * v (m - 2 * (r : ℤ)) +
                v (m - 2 * (r : ℤ)) ^ 2) := by ring
      _ = v (m - (r : ℤ)) ^ 2 - 2 * c * v (m - (r : ℤ)) * v (m - 2 * (r : ℤ)) +
            v (m - 2 * (r : ℤ)) ^ 2 := by rw [hrm]; ring
  have hQ_shift : ∀ (m : ℤ) (k : ℤ), Q (m + k * (r : ℤ)) = Q m := by
    intro m k
    have hpos : ∀ j : ℕ, Q (m + (j : ℤ) * (r : ℤ)) = Q m := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hs := hQ_step (m + ((j + 1 : ℕ) : ℤ) * (r : ℤ))
        have hrew : m + ((j + 1 : ℕ) : ℤ) * (r : ℤ) - (r : ℤ) = m + (j : ℤ) * (r : ℤ) := by
          push_cast; ring
        rw [hrew] at hs
        exact hs.trans ih
    have hneg : ∀ j : ℕ, Q (m - (j : ℤ) * (r : ℤ)) = Q m := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hs := hQ_step (m - (j : ℤ) * (r : ℤ))
        have hrew : m - (j : ℤ) * (r : ℤ) - (r : ℤ) = m - ((j + 1 : ℕ) : ℤ) * (r : ℤ) := by
          push_cast; ring
        rw [hrew] at hs
        exact hs.symm.trans ih
    rcases le_or_gt 0 k with hk | hk
    · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hk
      rw [show m + k * (r : ℤ) = m + (j : ℤ) * (r : ℤ) by nlinarith]
      exact hpos j
    · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (le_of_lt hk))
      rw [show m + k * (r : ℤ) = m - (j : ℤ) * (r : ℤ) by nlinarith]
      exact hneg j
  intro n
  have hrpos : (0 : ℤ) < (r : ℤ) := Int.ofNat_lt.mpr hr
  set q : ℤ := n / (r : ℤ)
  set rem : ℤ := n % (r : ℤ)
  have hrem_nonneg : 0 ≤ rem := Int.emod_nonneg n (ne_of_gt hrpos)
  have hrem_lt : rem < (r : ℤ) := Int.emod_lt_of_pos n hrpos
  have hdecomp : n = rem + q * (r : ℤ) := by
    have := Int.emod_add_mul_ediv n (r : ℤ)
    dsimp [rem, q]
    linarith
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hrem_nonneg
  have hm_lt : m < r := by omega
  have hQm : Q (m : ℤ) = -4 * γ - 2 * κ := hinit m hm_lt
  have hQn : Q n = Q (m : ℤ) := by
    rw [hdecomp, show rem = (m : ℤ) by omega]
    exact hQ_shift (m : ℤ) q
  exact hQn.trans hQm

/-- Derivation of the triangular-number recurrence (``, `main.tex:54`) from the
index recurrence (``) and the quadratic invariant on `0 ≤ m < r`. -/
theorem triangularReal_isTriangularRecurrence {r : ℕ} (hr : 1 ≤ r) {κ γ : ℝ} {u : ℤ → ℝ}
    (hu : IsRankRecurrence r κ u)
    (hinit : ∀ m : ℕ, m < r →
      (2 * u m + 1) ^ 2 - 2 * (κ + 1) * (2 * u m + 1) * (2 * u ((m : ℤ) - (r : ℤ)) + 1) +
        (2 * u ((m : ℤ) - (r : ℤ)) + 1) ^ 2 = -4 * γ - 2 * κ) :
    IsTriangularRecurrence r κ γ 1 (fun n ↦ triangularReal (u n)) := by
  have hinv := rankRecurrence_quadratic_invariant hr hu hinit
  set c : ℝ := κ + 1
  let v : ℤ → ℝ := fun n ↦ 2 * u n + 1
  intro n
  have hv_rec : v n + v (n - 2 * (r : ℤ)) = 2 * c * v (n - (r : ℤ)) := by
    have hn := hu n
    dsimp [v, c]
    linarith
  have hQ_prev : v (n - (r : ℤ)) ^ 2 - 2 * c * v (n - (r : ℤ)) * v (n - 2 * (r : ℤ)) +
      v (n - 2 * (r : ℤ)) ^ 2 = -4 * γ - 2 * κ := by
    have h := hinv (n - (r : ℤ))
    have hsub : n - (r : ℤ) - (r : ℤ) = n - 2 * (r : ℤ) := by ring
    dsimp [v, c]
    rw [hsub] at h
    exact h
  have hv_sq : v n ^ 2 + v (n - 2 * (r : ℤ)) ^ 2 =
      (4 * c ^ 2 - 2) * v (n - (r : ℤ)) ^ 2 + 2 * (-4 * γ - 2 * κ) := by
    have hv_n : v n = 2 * c * v (n - (r : ℤ)) - v (n - 2 * (r : ℤ)) := by linarith [hv_rec]
    rw [hv_n, ← hQ_prev]
    ring
  have hT0 : 8 * triangularReal (u n) + 1 = v n ^ 2 := eight_mul_triangularReal_add_one (u n)
  have hT1 : 8 * triangularReal (u (n - (r : ℤ))) + 1 = v (n - (r : ℤ)) ^ 2 :=
    eight_mul_triangularReal_add_one (u (n - (r : ℤ)))
  have hT2 : 8 * triangularReal (u (n - 2 * (r : ℤ))) + 1 = v (n - 2 * (r : ℤ)) ^ 2 :=
    eight_mul_triangularReal_add_one (u (n - 2 * (r : ℤ)))
  have hTk : 8 * triangularReal κ + 1 = (2 * κ + 1) ^ 2 := eight_mul_triangularReal_add_one κ
  dsimp [c] at hv_sq
  rw [← hT0, ← hT1, ← hT2] at hv_sq
  linarith [hv_sq, hTk]

/-- For `r = 1`, the initial-window quadratic invariant holds automatically from `u 0 = 0`,
`\kappa = u 0 + u 1`, and `\gamma = u 0 * u 1`, yielding (``) directly. -/
theorem triangularReal_isTriangularRecurrence_rankOne {κ γ : ℝ} {u : ℤ → ℝ}
    (hu : IsRankRecurrence 1 κ u) (hu0 : u 0 = 0)
    (hκ : κ = u 0 + u 1) (hγ : γ = u 0 * u 1) :
    IsTriangularRecurrence 1 κ γ 1 (fun n ↦ triangularReal (u n)) := by
  apply triangularReal_isTriangularRecurrence le_rfl hu
  intro m hm
  have hm0 : m = 0 := Nat.lt_one_iff.mp hm
  subst hm0
  have hstep := hu 1
  simp only [Nat.cast_one, sub_self, mul_one] at hstep
  rw [hu0] at hstep hκ
  have hum1 : u (-1) = 0 := by
    have h12 : (1 : ℤ) - 2 = -1 := by norm_num
    rw [h12] at hstep
    linarith [hstep, hκ]
  simp only [Nat.cast_zero, Nat.cast_one, zero_sub]
  simp only [hu0, hum1, hκ, hγ]
  ring

/-- Scaling a solution of `IsTriangularRecurrence r \kappa \gamma 1` by `k` yields a solution of
`IsTriangularRecurrence r \kappa \gamma k` (``, `main.tex:55`). -/
theorem IsTriangularRecurrence.smul {r : ℕ} {κ γ : ℝ} {w : ℤ → ℝ}
    (hw : IsTriangularRecurrence r κ γ 1 w) (k : ℝ) :
    IsTriangularRecurrence r κ γ k (fun n ↦ k * w n) := by
  intro n
  have hn := hw n
  calc
    k * w n = k * ((4 * (κ + 1) ^ 2 - 2) * w (n - (r : ℤ)) - w (n - 2 * (r : ℤ)) +
        1 * (triangularReal κ - γ)) := by rw [hn]
    _ = (4 * (κ + 1) ^ 2 - 2) * (k * w (n - (r : ℤ))) - (k * w (n - 2 * (r : ℤ))) +
        k * (triangularReal κ - γ) := by ring

/-- Propagation of `T_{\xi_n} = k T_{t_n}` (``) to all `n : ℤ` whenever `T_{t_n}` and
`T_{\xi_n}` satisfy (``) and (``) and agree on `2 r` consecutive
seed indices. -/
theorem isTriangularMultiple_of_triangularRecurrence {r : ℕ} (hr : 1 ≤ r) {k : ℤ} {κ γ : ℝ}
    {t ξ : ℤ → ℤ}
    (ht : IsTriangularRecurrence r κ γ 1 (fun n ↦ triangularReal (t n)))
    (hξ : IsTriangularRecurrence r κ γ (k : ℝ) (fun n ↦ triangularReal (ξ n)))
    (n₀ : ℤ) (hinit : ∀ j : ℕ, j < 2 * r →
      IsTriangularMultiple k (t (n₀ + (j : ℤ))) (ξ (n₀ + (j : ℤ)))) :
    ∀ n : ℤ, IsTriangularMultiple k (t n) (ξ n) := by
  have hscaled := ht.smul (k : ℝ)
  have heq := isTriangularRecurrence_eq_of_eq_on_window hr hξ hscaled n₀ (by
    intro j hj
    have hmul := hinit j hj
    rw [isTriangularMultiple_iff] at hmul
    have hcast : (triangularNumber (ξ (n₀ + (j : ℤ))) : ℝ) =
        (k : ℝ) * (triangularNumber (t (n₀ + (j : ℤ))) : ℝ) := by
      exact_mod_cast hmul
    simpa [cast_triangularNumber] using hcast)
  intro n
  rw [isTriangularMultiple_iff]
  have hn := heq n
  simp only [← cast_triangularNumber] at hn
  exact_mod_cast hn

/-- Forward recursion on `k : ℕ` computing `u (n₀ + k)` for a rank-`(r' + 1)` recurrence. -/
private def mkRankFwd (r' : ℕ) (κ n₀ : ℤ) (seed : ℤ → ℤ) (k : ℕ) : ℤ :=
  if k < 2 * (r' + 1) then seed (n₀ + (k : ℤ))
  else 2 * (κ + 1) * mkRankFwd r' κ n₀ seed (k - (r' + 1)) -
    mkRankFwd r' κ n₀ seed (k - 2 * (r' + 1)) + κ
termination_by k

/-- Backward recursion on `k : ℕ` computing `u (n₀ - k)` for a rank-`(r' + 1)` recurrence. -/
private def mkRankBwd (r' : ℕ) (κ n₀ : ℤ) (seed : ℤ → ℤ) : ℕ → ℤ
  | 0 => seed n₀
  | k + 1 =>
    let r := r' + 1
    let u1 := if r ≤ k + 1 then mkRankBwd r' κ n₀ seed (k + 1 - r)
      else mkRankFwd r' κ n₀ seed (r - (k + 1))
    let u2 := if 2 * r ≤ k + 1 then mkRankBwd r' κ n₀ seed (k + 1 - 2 * r)
      else mkRankFwd r' κ n₀ seed (2 * r - (k + 1))
    2 * (κ + 1) * u1 - u2 + κ
termination_by k => k

/-- Explicit integer-valued rank-`r` recurrence sequence agreeing with `seed` on the initial
window `n₀, ..., n₀ + 2 r - 1` (for `r = 0`, returns `seed n`) (`main.tex:52-53, 122-128`). -/
def mkRankRecurrenceInt (r : ℕ) (κ : ℤ) (n₀ : ℤ) (seed : ℤ → ℤ) (n : ℤ) : ℤ :=
  match r with
  | 0 => seed n
  | r' + 1 =>
    if n₀ ≤ n then mkRankFwd r' κ n₀ seed (n - n₀).toNat
    else mkRankBwd r' κ n₀ seed (n₀ - n).toNat

private theorem mkRankRecurrenceInt_add (r' : ℕ) (κ n₀ : ℤ) (seed : ℤ → ℤ) (k : ℕ) :
    mkRankRecurrenceInt (r' + 1) κ n₀ seed (n₀ + (k : ℤ)) = mkRankFwd r' κ n₀ seed k := by
  have hle : n₀ ≤ n₀ + (k : ℤ) := by omega
  simp only [mkRankRecurrenceInt, hle, ↓reduceIte, add_sub_cancel_left, Int.toNat_natCast]

private theorem mkRankRecurrenceInt_sub (r' : ℕ) (κ n₀ : ℤ) (seed : ℤ → ℤ) (k : ℕ) :
    mkRankRecurrenceInt (r' + 1) κ n₀ seed (n₀ - (k : ℤ)) = mkRankBwd r' κ n₀ seed k := by
  cases k with
  | zero =>
    rw [show n₀ - ((0 : ℕ) : ℤ) = n₀ + ((0 : ℕ) : ℤ) by simp, mkRankRecurrenceInt_add, mkRankFwd]
    simp [mkRankBwd]
  | succ k' =>
    have hlt : ¬(n₀ ≤ n₀ - ((k' + 1 : ℕ) : ℤ)) := by omega
    have hsub : n₀ - (n₀ - ((k' + 1 : ℕ) : ℤ)) = ((k' + 1 : ℕ) : ℤ) := by ring
    simp only [mkRankRecurrenceInt, hlt, ↓reduceIte, hsub, Int.toNat_natCast]

private theorem mkRank_shift (r' : ℕ) (κ n₀ : ℤ) (seed : ℤ → ℤ) (i s : ℕ) :
    (if s ≤ i then mkRankBwd r' κ n₀ seed (i - s) else mkRankFwd r' κ n₀ seed (s - i)) =
    mkRankRecurrenceInt (r' + 1) κ n₀ seed (n₀ - (i : ℤ) + (s : ℤ)) := by
  split_ifs with hle
  · rw [show n₀ - (i : ℤ) + (s : ℤ) = n₀ - ((i - s : ℕ) : ℤ) by omega, mkRankRecurrenceInt_sub]
  · rw [show n₀ - (i : ℤ) + (s : ℤ) = n₀ + ((s - i : ℕ) : ℤ) by omega, mkRankRecurrenceInt_add]

/-- On the initial window `n₀, ..., n₀ + 2 r - 1` (`1 ≤ r`), `mkRankRecurrenceInt r \kappa n₀ seed`
agrees with `seed`. -/
theorem mkRankRecurrenceInt_seed {r : ℕ} (hr : 1 ≤ r) (κ n₀ : ℤ) (seed : ℤ → ℤ) {j : ℕ}
    (hj : j < 2 * r) :
    mkRankRecurrenceInt r κ n₀ seed (n₀ + (j : ℤ)) = seed (n₀ + (j : ℤ)) := by
  cases r with
  | zero => omega
  | succ r' => rw [mkRankRecurrenceInt_add, mkRankFwd]; simp only [hj, ↓reduceIte]

/-- Integer-valued rank-`r` recurrence satisfied by `mkRankRecurrenceInt r \kappa n₀ seed` for
all `n : ℤ` (`1 ≤ r`) (`main.tex:52-53`). -/
theorem mkRankRecurrenceInt_step {r : ℕ} (hr : 1 ≤ r) (κ n₀ : ℤ) (seed : ℤ → ℤ) (n : ℤ) :
    mkRankRecurrenceInt r κ n₀ seed n =
      2 * (κ + 1) * mkRankRecurrenceInt r κ n₀ seed (n - (r : ℤ)) -
        mkRankRecurrenceInt r κ n₀ seed (n - 2 * (r : ℤ)) + κ := by
  cases r with
  | zero => omega
  | succ r' =>
    set R : ℤ := ((r' + 1 : ℕ) : ℤ)
    by_cases hn : n₀ + 2 * R ≤ n
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (show n₀ ≤ n by omega))
      rw [show n = n₀ + (m : ℤ) by omega,
        show n₀ + (m : ℤ) - R = n₀ + ((m - (r' + 1) : ℕ) : ℤ) by omega,
        show n₀ + (m : ℤ) - 2 * R = n₀ + ((m - 2 * (r' + 1) : ℕ) : ℤ) by omega,
        mkRankRecurrenceInt_add, mkRankRecurrenceInt_add, mkRankRecurrenceInt_add, mkRankFwd]
      simp only [show ¬(m < 2 * (r' + 1)) by omega, ↓reduceIte]
    · obtain ⟨k', hk'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n₀ - (n - 2 * R) - 1 by omega)
      set idx : ℕ := k' + 1
      have hbwd_eq : mkRankRecurrenceInt (r' + 1) κ n₀ seed (n - 2 * R) =
          mkRankBwd r' κ n₀ seed idx := by
        rw [show n - 2 * R = n₀ - (idx : ℤ) by dsimp [idx]; omega, mkRankRecurrenceInt_sub]
      have hbwd_unfold : mkRankBwd r' κ n₀ seed idx =
          2 * (κ + 1) * mkRankRecurrenceInt (r' + 1) κ n₀ seed (n - R) -
            mkRankRecurrenceInt (r' + 1) κ n₀ seed n + κ := by
        dsimp [idx]; rw [mkRankBwd]
        change 2 * (κ + 1) * (if r' + 1 ≤ idx then _ else _) -
          (if 2 * (r' + 1) ≤ idx then _ else _) + κ = _
        rw [mkRank_shift, mkRank_shift,
          show n₀ - (idx : ℤ) + ((r' + 1 : ℕ) : ℤ) = n - R by omega,
          show n₀ - (idx : ℤ) + ((2 * (r' + 1) : ℕ) : ℤ) = n by omega]
      linarith [hbwd_eq, hbwd_unfold]

/-- The real-cast sequence `n ↦ (mkRankRecurrenceInt r \kappa n₀ seed n : ℝ)` satisfies
`IsRankRecurrence r (\kappa : ℝ)` for every `1 ≤ r` (`main.tex:52-53`). -/
theorem mkRankRecurrenceInt_isRankRecurrence {r : ℕ} (hr : 1 ≤ r) (κ n₀ : ℤ) (seed : ℤ → ℤ) :
    IsRankRecurrence r (κ : ℝ) (fun n ↦ (mkRankRecurrenceInt r κ n₀ seed n : ℝ)) := by
  intro n
  have h : (mkRankRecurrenceInt r κ n₀ seed n : ℝ) =
      ((2 * (κ + 1) * mkRankRecurrenceInt r κ n₀ seed (n - (r : ℤ)) -
        mkRankRecurrenceInt r κ n₀ seed (n - 2 * (r : ℤ)) + κ : ℤ) : ℝ) :=
    congrArg Int.cast (mkRankRecurrenceInt_step hr κ n₀ seed n)
  push_cast at h; exact h

/-- Integrality theorem: any real solution `u : ℤ → ℝ` of `IsRankRecurrence r (\kappa : ℝ)`
with integer parameter `\kappa : ℤ` that takes integer values `seed (n₀ + j)` on `2 r`
consecutive indices `n₀, ..., n₀ + 2 r - 1` (`1 ≤ r`) is everywhere equal to the integer
sequence `(mkRankRecurrenceInt r \kappa n₀ seed n : ℝ)`. -/
theorem isRankRecurrence_int_valued {r : ℕ} (hr : 1 ≤ r) {κ : ℤ} {u : ℤ → ℝ}
    (hu : IsRankRecurrence r (κ : ℝ) u) (n₀ : ℤ) (seed : ℤ → ℤ)
    (hinit : ∀ j : ℕ, j < 2 * r → u (n₀ + (j : ℤ)) = (seed (n₀ + (j : ℤ)) : ℝ)) :
    ∀ n : ℤ, u n = (mkRankRecurrenceInt r κ n₀ seed n : ℝ) := by
  refine isRankRecurrence_eq_of_eq_on_window hr hu
    (mkRankRecurrenceInt_isRankRecurrence hr κ n₀ seed) n₀ fun j hj ↦ ?_
  rw [mkRankRecurrenceInt_seed hr κ n₀ seed hj, hinit j hj]

end Papers.arxiv_2102_12392
