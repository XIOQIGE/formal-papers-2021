module

/- Source paper attribution (adapted work):
   Adapted from: Guoce Xin and Yingrui Zhang, "The q,t-symmetry of the generalized q,t-Catalan
   number C_{(k_1,k_2,k_3)}(q,t) and C_{(k,k,k,k)}(q,t)", arXiv:2104.04338 (v2),
   https://arxiv.org/abs/2104.04338. Copyright (c) 2021-2022 Guoce Xin and Yingrui Zhang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/

public import Papers.arxiv_2104_04338.Defs

/-!
# Bijective Proof of $q,t$-Symmetry for $C_{(k_1,k_2,k_3)}(q,t)$

This module formalizes Section 3 of Xin and Zhang (`arXiv:2104.04338v2`), giving an explicit
statistic-swapping involution on length-$3$ $\vec{k}$-Dyck paths `KDyckPath ![a, c, e]` and a
direct bijective proof of $C_{(a,c,e)}(q, t) = C_{(a,c,e)}(t, q)$:

- **Oddness indicator and parity transformation (`oddChi`, `oddChi_ceil_transformed`)**: The
  $\{0, 1\}$-valued integer oddness indicator $\chi(x\text{ is odd})$, its even-adjustment laws,
  and the ceiling-parity transformation identity recovering $\chi(d\text{ is odd})$ from
  $Y = \chi(c + \lceil d / 2 \rceil\text{ is odd})$ and $d' = 2\lfloor d / 2 \rfloor + Y$.
- **Case $a \le c$ (`phiLeCoords`, `phiLe`)**: Simplified two-branch bounce formula
  `bounce_three_eq_of_le`, classification predicates `IsCaseL1`..`IsCaseL22`, piecewise-linear
  coordinate involution `phiLeCoords`, path involution `phiLe` preserving `L11` and `L22` while
  exchanging `L12` and `L21`, and statistic swap `area_phiLe` / `bounce_phiLe`.
- **Case $c < a$ (`psiGtCoords`, `psiGt`)**: Three-branch bounce formula
  `bounce_three_eq_three_cases`, classification predicates `IsCaseG1`..`IsCaseG32`, literal
  printed-formula coordinates `psiGtPrintedCoords` with counterexamples, repaired coordinate
  involution `psiGtCoords`, path involution `psiGt` preserving `G11` and `G32` while exchanging
  `G12 ↔ G21` and `G22 ↔ G31`, and statistic swap `area_psiGt` / `bounce_psiGt`.
- **Unified involution and $q,t$-symmetry (`qtInvolutionThree`,
  `qtCatalanVec_three_symm_bijective`)**: Self-inverse equivalence `qtInvolutionThree a c e`
  combining `phiLe` and `psiGt` for all `(a, c, e)` and deducing
  `qtCatalanVec ![a, c, e] q t = qtCatalanVec ![a, c, e] t q` via `Equiv.sum_comp`.

## Main declarations

- `Papers.arxiv_2104_04338.oddChi`, `Papers.arxiv_2104_04338.even_sub_oddChi`,
  `Papers.arxiv_2104_04338.even_add_oddChi`, `Papers.arxiv_2104_04338.oddChi_ceil_transformed`
- `Papers.arxiv_2104_04338.bounce_three_eq_of_le`, `Papers.arxiv_2104_04338.IsCaseL1`,
  `Papers.arxiv_2104_04338.IsCaseL2`, `Papers.arxiv_2104_04338.IsCaseL11`,
  `Papers.arxiv_2104_04338.IsCaseL12`, `Papers.arxiv_2104_04338.IsCaseL21`,
  `Papers.arxiv_2104_04338.IsCaseL22`
- `Papers.arxiv_2104_04338.phiLeCoords`, `Papers.arxiv_2104_04338.phiLe`,
  `Papers.arxiv_2104_04338.phiLe_involutive`, `Papers.arxiv_2104_04338.area_phiLe`,
  `Papers.arxiv_2104_04338.bounce_phiLe`
- `Papers.arxiv_2104_04338.bounce_three_eq_three_cases`, `Papers.arxiv_2104_04338.IsCaseG1`,
  `Papers.arxiv_2104_04338.IsCaseG2`, `Papers.arxiv_2104_04338.IsCaseG3`,
  `Papers.arxiv_2104_04338.IsCaseG11`, `Papers.arxiv_2104_04338.IsCaseG12`,
  `Papers.arxiv_2104_04338.IsCaseG21`, `Papers.arxiv_2104_04338.IsCaseG22`,
  `Papers.arxiv_2104_04338.IsCaseG31`, `Papers.arxiv_2104_04338.IsCaseG32`
- `Papers.arxiv_2104_04338.psiGtPrintedCoords`,
  `Papers.arxiv_2104_04338.erratum_psiGt_printed_out_of_range`,
  `Papers.arxiv_2104_04338.erratum_psiGt_printed_not_involutive_or_stat_swap`
- `Papers.arxiv_2104_04338.psiGtCoords`, `Papers.arxiv_2104_04338.psiGt`,
  `Papers.arxiv_2104_04338.psiGt_involutive`, `Papers.arxiv_2104_04338.area_psiGt`,
  `Papers.arxiv_2104_04338.bounce_psiGt`
- `Papers.arxiv_2104_04338.qtInvolutionThree`,
  `Papers.arxiv_2104_04338.qtInvolutionThree_symm`,
  `Papers.arxiv_2104_04338.area_qtInvolutionThree`,
  `Papers.arxiv_2104_04338.bounce_qtInvolutionThree`,
  `Papers.arxiv_2104_04338.qtCatalanVec_three_symm_bijective`

## Source correspondence

Source preprint: Guoce Xin and Yingrui Zhang, `arXiv:2104.04338v2` (`Qtsym34K2.tex`), Section 3
(``, pp. 5--11): Lemma 4 (``), Section 3.1 and Proposition 5
(``), Section 3.2 and Proposition 6 (``), and the
bijective proof of Theorem 1 (``).

## Formalization Notes

In Section 3.2 (`Qtsym34K2.tex`, line 753, `arXiv:2104.04338v2`), the sixth branch (`G32`) of the
coordinate formula for $\psi(b, d)$ is printed with a minus sign:
`b' = a - b - d - (c + ⌈d / 2⌉ - Y) / 2`, whereas the analogous `L22` branch in Section 3.1 (line
495) has `+ (c + ⌈d / 2⌉ - Y) / 2`. With the printed minus sign on positive-integer step vectors
`![a, c, e]` satisfying `c < a`, `psiGtPrintedCoords` can produce a negative coordinate outside
`KDyckPath ![2, 1, 1]` (`erratum_psiGt_printed_out_of_range`, `(b, d) = (1, 1) ↦ (-1, 0)`) and,
even when the image coordinates lie inside `KDyckPath ![4, 2, 1]`, fails both involutivity and the
area-bounce swap (`erratum_psiGt_printed_not_involutive_or_stat_swap`, `(b, d) = (2, 0) ↦ (1, 0)`).
Replacing that `-` by `+` in `psiGtCoords` restores range preservation, case involutivity on `G32`,
full involutivity, and exact area-bounce interchange (`psiGt_involutive`, `area_psiGt`,
`bounce_psiGt`).
-/

@[expose] public section

namespace Papers.arxiv_2104_04338

/-! ### Oddness Indicator and Ceiling-Parity Transformation -/

/-- Integer indicator of oddness: `1` if `x` is odd and `0` otherwise. -/
def oddChi (x : ℤ) : ℤ := if Odd x then 1 else 0

/-- Definitional formula for `oddChi`. -/
theorem oddChi_def (x : ℤ) : oddChi x = if Odd x then 1 else 0 := rfl

/-- `oddChi x` evaluates to `1` when `x` is odd. -/
@[simp, grind =] theorem oddChi_of_odd {x : ℤ} (h : Odd x) : oddChi x = 1 := by
  rw [oddChi_def]; simp [h]

/-- `oddChi x` evaluates to `0` when `x` is even. -/
@[simp, grind =] theorem oddChi_of_even {x : ℤ} (h : Even x) : oddChi x = 0 := by
  rw [oddChi_def]; simp [Int.not_odd_iff_even.mpr h]

/-- Subtracting `oddChi x` from any integer `x` yields an even integer. -/
theorem even_sub_oddChi (x : ℤ) : Even (x - oddChi x) := by
  rcases Int.even_or_odd x with hx | hx
  · simp [hx]
  · rw [oddChi_of_odd hx]; obtain ⟨k, rfl⟩ := hx; exact ⟨k, by ring⟩

/-- Adding `oddChi x` to any integer `x` yields an even integer. -/
theorem even_add_oddChi (x : ℤ) : Even (x + oddChi x) := by
  rcases Int.even_or_odd x with hx | hx
  · simp [hx]
  · rw [oddChi_of_odd hx]; obtain ⟨k, rfl⟩ := hx; exact ⟨k + 1, by ring⟩

/-- Exactness of integer division by `2` on `x - oddChi x`. -/
theorem two_mul_sub_oddChi_div_two (x : ℤ) : 2 * ((x - oddChi x) / 2) = x - oddChi x := by
  obtain ⟨k, hk⟩ := even_sub_oddChi x; omega

private lemma oddChi_eq_emod (x : ℤ) : oddChi x = x % 2 := by
  rcases Int.even_or_odd x with hx | hx
  · rw [oddChi_of_even hx]; obtain ⟨k, rfl⟩ := hx; omega
  · rw [oddChi_of_odd hx]; obtain ⟨k, rfl⟩ := hx; omega

private lemma sub_emod_two_div_two (x : ℤ) : (x - x % 2) / 2 = x / 2 := by
  omega

private lemma rat_floor_div_two (x : ℤ) : ⌊(x : ℚ) / 2⌋ = x / 2 := by
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hq : (((k + k : ℤ) : ℚ) / 2) = (k : ℚ) := by push_cast; ring
    rw [hq, Int.floor_intCast]; omega
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv, Int.floor_eq_iff]; push_cast; constructor <;> ring_nf <;> norm_num

private lemma rat_ceil_div_two (x : ℤ) : ⌈(x : ℚ) / 2⌉ = (x + 1) / 2 := by
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hq : (((k + k : ℤ) : ℚ) / 2) = (k : ℚ) := by push_cast; ring
    rw [hq, Int.ceil_intCast]; omega
  · have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hdiv, Int.ceil_eq_iff]; push_cast; constructor <;> ring_nf <;> norm_num

private lemma oddChi_ceil_transformed_int (c d : ℤ) :
    (c + (2 * (d / 2) + (c + (d + 1) / 2) % 2 + 1) / 2) % 2 = d % 2 := by
  have hd_inner : (2 * (d / 2) + (c + (d + 1) / 2) % 2 + 1) / 2 =
      d / 2 + (c + (d + 1) / 2) % 2 := by omega
  rw [hd_inner]; omega

/-- For nonnegative integers `c` and `d`, if `Y = oddChi (c + ⌈(d : ℚ) / 2⌉)`,
`d' = 2 * ⌊(d : ℚ) / 2⌋ + Y`, and `Y' = oddChi (c + ⌈(d' : ℚ) / 2⌉)`, then `Y' = oddChi d`. -/
theorem oddChi_ceil_transformed (c d : ℕ) {Y d' Y' : ℤ}
    (hY : Y = oddChi ((c : ℤ) + ⌈(d : ℚ) / 2⌉))
    (hd' : d' = 2 * ⌊(d : ℚ) / 2⌋ + Y)
    (hY' : Y' = oddChi ((c : ℤ) + ⌈(d' : ℚ) / 2⌉)) :
    Y' = oddChi d := by
  subst hY; subst hd'; subst hY'
  have hd_cast : (d : ℚ) = ((d : ℤ) : ℚ) := (Int.cast_natCast d).symm
  rw [hd_cast]
  simp only [oddChi_eq_emod, rat_floor_div_two, rat_ceil_div_two]
  exact oddChi_ceil_transformed_int c d

private lemma kdyckPath_three_ext {a c e : ℕ} {D₁ D₂ : KDyckPath ![a, c, e]}
    (h₀ : (D₁.blueSteps 0 : ℤ) = D₂.blueSteps 0)
    (h₁ : (D₁.blueSteps 1 : ℤ) = D₂.blueSteps 1) : D₁ = D₂ := by
  apply (blueStepsEquiv3 a c e).injective
  apply Subtype.ext
  rw [blueStepsEquiv3_apply, blueStepsEquiv3_apply]
  exact Prod.ext (Nat.cast_injective h₀) (Nat.cast_injective h₁)

/-! ### Case $a \le c$: Simplified Bounce, Classification `L1..L22`, and Involution $\varphi$ -/

/-- Simplified two-branch closed-form bounce formula for `D : KDyckPath ![a, c, e]` when `a ≤ c`. -/
theorem bounce_three_eq_of_le {a c e : ℕ} (hac : a ≤ c) (D : KDyckPath ![a, c, e]) :
    (D.bounce : ℤ) =
      if 2 * ((a : ℤ) - D.blueSteps 0) ≤ D.blueSteps 1 then
        3 * (D.blueSteps 0 : ℤ) + D.blueSteps 1 - a
      else
        2 * (D.blueSteps 0 : ℤ) + ⌈((D.blueSteps 1 : ℤ) : ℚ) / 2⌉ := by
  rw [bounce_three_eq_blueSteps, bounce3BlueStepsFormula_def]
  have hmin : min ((a : ℤ) - D.blueSteps 0) c = (a : ℤ) - D.blueSteps 0 :=
    min_eq_left (by omega)
  rw [hmin]; split_ifs <;> ring

/-- Classification condition `L1`: `2 * (a - b) ≤ d`. -/
def IsCaseL1 (a b d : ℤ) : Prop := 2 * (a - b) ≤ d

@[simp, grind =] theorem isCaseL1_iff (a b d : ℤ) :
    IsCaseL1 a b d ↔ 2 * (a - b) ≤ d := Iff.rfl

/-- Classification condition `L2`: `d < 2 * (a - b)`. -/
def IsCaseL2 (a b d : ℤ) : Prop := d < 2 * (a - b)

@[simp, grind =] theorem isCaseL2_iff (a b d : ℤ) :
    IsCaseL2 a b d ↔ d < 2 * (a - b) := Iff.rfl

/-- Refined classification condition `L11`: `2 * (a - b) ≤ d` and `3 * b + d - a ≤ c`. -/
def IsCaseL11 (a c b d : ℤ) : Prop := 2 * (a - b) ≤ d ∧ 3 * b + d - a ≤ c

@[simp, grind =] theorem isCaseL11_iff (a c b d : ℤ) :
    IsCaseL11 a c b d ↔ 2 * (a - b) ≤ d ∧ 3 * b + d - a ≤ c := Iff.rfl

/-- Refined classification condition `L12`: `2 * (a - b) ≤ d` and `c < 3 * b + d - a`. -/
def IsCaseL12 (a c b d : ℤ) : Prop := 2 * (a - b) ≤ d ∧ c < 3 * b + d - a

@[simp, grind =] theorem isCaseL12_iff (a c b d : ℤ) :
    IsCaseL12 a c b d ↔ 2 * (a - b) ≤ d ∧ c < 3 * b + d - a := Iff.rfl

/-- Refined classification condition `L21`: `d < 2 * (a - b)` and `2 * b + ⌈(d : ℚ) / 2⌉ ≤ c`. -/
def IsCaseL21 (a c b d : ℤ) : Prop := d < 2 * (a - b) ∧ 2 * b + ⌈(d : ℚ) / 2⌉ ≤ c

@[simp, grind =] theorem isCaseL21_iff (a c b d : ℤ) :
    IsCaseL21 a c b d ↔ d < 2 * (a - b) ∧ 2 * b + ⌈(d : ℚ) / 2⌉ ≤ c := Iff.rfl

/-- Refined classification condition `L22`: `d < 2 * (a - b)` and `c < 2 * b + ⌈(d : ℚ) / 2⌉`. -/
def IsCaseL22 (a c b d : ℤ) : Prop := d < 2 * (a - b) ∧ c < 2 * b + ⌈(d : ℚ) / 2⌉

@[simp, grind =] theorem isCaseL22_iff (a c b d : ℤ) :
    IsCaseL22 a c b d ↔ d < 2 * (a - b) ∧ c < 2 * b + ⌈(d : ℚ) / 2⌉ := Iff.rfl

/-- Decomposition of condition `L1` into `L11` and `L12`. -/
theorem isCaseL1_iff_or (a c b d : ℤ) :
    IsCaseL1 a b d ↔ IsCaseL11 a c b d ∨ IsCaseL12 a c b d := by
  simp only [isCaseL1_iff, isCaseL11_iff, isCaseL12_iff]; omega

/-- Decomposition of condition `L2` into `L21` and `L22`. -/
theorem isCaseL2_iff_or (a c b d : ℤ) :
    IsCaseL2 a b d ↔ IsCaseL21 a c b d ∨ IsCaseL22 a c b d := by
  simp only [isCaseL2_iff, isCaseL21_iff, isCaseL22_iff]; omega

/-- Exhaustive partition of `(a, b, d)` into `L1` or `L2`. -/
theorem isCaseL1_or_isCaseL2 (a b d : ℤ) : IsCaseL1 a b d ∨ IsCaseL2 a b d := by
  simp only [isCaseL1_iff, isCaseL2_iff]; omega

/-- Coordinate map `(b, d) ↦ (b', d')` defining the involution $\varphi$ in the regime `a ≤ c`. -/
def phiLeCoords (a c b d : ℤ) : ℤ × ℤ :=
  let X := oddChi (a - b + c - d)
  let Y := oddChi (c + ⌈(d : ℚ) / 2⌉)
  if 2 * (a - b) ≤ d ∧ 3 * b + d - a ≤ c then
    (b, 3 * a - 5 * b + c - d)
  else if 2 * (a - b) ≤ d then
    ((a - b + c - d - X) / 2, 2 * a - 2 * b + X)
  else if 2 * b + ⌈(d : ℚ) / 2⌉ ≤ c then
    (a - ⌊(d : ℚ) / 2⌋, 2 * d - 2 * b + c - 3 * ⌈(d : ℚ) / 2⌉)
  else
    (a - b - d + (c + ⌈(d : ℚ) / 2⌉ - Y) / 2, 2 * ⌊(d : ℚ) / 2⌋ + Y)

/-- Definitional formula for `phiLeCoords`. -/
theorem phiLeCoords_def (a c b d : ℤ) :
    phiLeCoords a c b d =
      let X := oddChi (a - b + c - d)
      let Y := oddChi (c + ⌈(d : ℚ) / 2⌉)
      if 2 * (a - b) ≤ d ∧ 3 * b + d - a ≤ c then
        (b, 3 * a - 5 * b + c - d)
      else if 2 * (a - b) ≤ d then
        ((a - b + c - d - X) / 2, 2 * a - 2 * b + X)
      else if 2 * b + ⌈(d : ℚ) / 2⌉ ≤ c then
        (a - ⌊(d : ℚ) / 2⌋, 2 * d - 2 * b + c - 3 * ⌈(d : ℚ) / 2⌉)
      else
        (a - b - d + (c + ⌈(d : ℚ) / 2⌉ - Y) / 2, 2 * ⌊(d : ℚ) / 2⌋ + Y) := rfl

private lemma phiLeCoords_eq_int (a c b d : ℤ) :
    phiLeCoords a c b d =
      if 2 * (a - b) ≤ d ∧ 3 * b + d - a ≤ c then
        (b, 3 * a - 5 * b + c - d)
      else if 2 * (a - b) ≤ d then
        ((a - b + c - d) / 2, 2 * a - 2 * b + (a - b + c - d) % 2)
      else if 2 * b + (d + 1) / 2 ≤ c then
        (a - d / 2, 2 * d - 2 * b + c - 3 * ((d + 1) / 2))
      else
        (a - b - d + (c + (d + 1) / 2) / 2, 2 * (d / 2) + (c + (d + 1) / 2) % 2) := by
  rw [phiLeCoords_def]; dsimp only
  simp only [oddChi_eq_emod, sub_emod_two_div_two, rat_floor_div_two, rat_ceil_div_two]

/-- When `a ≤ c`, `0 ≤ b ≤ a`, and `0 ≤ d ≤ a - b + c`, the image `(b', d') = phiLeCoords a c b d`
satisfies `0 ≤ b' ≤ a` and `0 ≤ d' ≤ a - b' + c`. -/
theorem phiLeCoords_bounds {a c b d : ℤ} (hac : a ≤ c) (hb0 : 0 ≤ b) (hba : b ≤ a)
    (hd0 : 0 ≤ d) (hd : d ≤ a - b + c) :
    0 ≤ (phiLeCoords a c b d).1 ∧ (phiLeCoords a c b d).1 ≤ a ∧
      0 ≤ (phiLeCoords a c b d).2 ∧ (phiLeCoords a c b d).2 ≤ a - (phiLeCoords a c b d).1 + c := by
  rw [phiLeCoords_eq_int]; split_ifs <;> dsimp only <;> omega

/-- The statistic-swapping involution $\varphi$ on `KDyckPath ![a, c, e]` when `a ≤ c`. -/
def phiLe {a c e : ℕ} (hac : a ≤ c) (D : KDyckPath ![a, c, e]) : KDyckPath ![a, c, e] :=
  let coords := phiLeCoords (a : ℤ) (c : ℤ) (D.blueSteps 0 : ℤ) (D.blueSteps 1 : ℤ)
  have hbds : 0 ≤ coords.1 ∧ coords.1 ≤ a ∧ 0 ≤ coords.2 ∧ coords.2 ≤ a - coords.1 + c :=
    phiLeCoords_bounds (Nat.cast_le.mpr hac) (Nat.cast_nonneg _)
      (Nat.cast_le.mpr D.blueSteps_three_bounds.1) (Nat.cast_nonneg _)
      (by obtain ⟨_, h01, _⟩ := D.blueSteps_three_bounds; omega)
  (blueStepsEquiv3 a c e).symm ⟨(coords.1.natAbs, coords.2.natAbs), by omega⟩

/-- Definitional formula for `phiLe`. -/
theorem phiLe_def {a c e : ℕ} (hac : a ≤ c) (D : KDyckPath ![a, c, e]) :
    phiLe hac D =
      let coords := phiLeCoords (a : ℤ) (c : ℤ) (D.blueSteps 0 : ℤ) (D.blueSteps 1 : ℤ)
      have hbds : 0 ≤ coords.1 ∧ coords.1 ≤ a ∧ 0 ≤ coords.2 ∧ coords.2 ≤ a - coords.1 + c :=
        phiLeCoords_bounds (Nat.cast_le.mpr hac) (Nat.cast_nonneg _)
          (Nat.cast_le.mpr D.blueSteps_three_bounds.1) (Nat.cast_nonneg _)
          (by obtain ⟨_, h01, _⟩ := D.blueSteps_three_bounds; omega)
      (blueStepsEquiv3 a c e).symm
        ⟨(coords.1.natAbs, coords.2.natAbs), by omega⟩ := rfl

/-- First integer coordinate `((phiLe hac D).blueSteps 0 : ℤ)` of `phiLe hac D`. -/
theorem coe_blueSteps_zero_phiLe {a c e : ℕ} (hac : a ≤ c) (D : KDyckPath ![a, c, e]) :
    ((phiLe hac D).blueSteps 0 : ℤ) =
      (phiLeCoords a c (D.blueSteps 0) (D.blueSteps 1)).1 := by
  obtain ⟨hb0, hb01, _⟩ := D.blueSteps_three_bounds
  have hbds := phiLeCoords_bounds (Nat.cast_le.mpr hac) (Nat.cast_nonneg (D.blueSteps 0))
    (Nat.cast_le.mpr hb0) (Nat.cast_nonneg (D.blueSteps 1)) (by omega)
  rw [phiLe_def]; dsimp only; rw [blueStepsEquiv3_symm_apply]; dsimp only [Matrix.cons_val_zero]
  omega

/-- Second integer coordinate `((phiLe hac D).blueSteps 1 : ℤ)` of `phiLe hac D`. -/
theorem coe_blueSteps_one_phiLe {a c e : ℕ} (hac : a ≤ c) (D : KDyckPath ![a, c, e]) :
    ((phiLe hac D).blueSteps 1 : ℤ) =
      (phiLeCoords a c (D.blueSteps 0) (D.blueSteps 1)).2 := by
  obtain ⟨hb0, hb01, _⟩ := D.blueSteps_three_bounds
  have hbds := phiLeCoords_bounds (Nat.cast_le.mpr hac) (Nat.cast_nonneg (D.blueSteps 0))
    (Nat.cast_le.mpr hb0) (Nat.cast_nonneg (D.blueSteps 1)) (by omega)
  rw [phiLe_def]; dsimp only; rw [blueStepsEquiv3_symm_apply]
  dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]; omega

private lemma sub_div_two_transformed_int (c d : ℤ) :
    (c + (d / 2 + (c + (d + 1) / 2) % 2)) / 2 =
      (c + (d + 1) / 2) / 2 + (c + (d + 1) / 2) % 2 - d % 2 := by
  have hpar := oddChi_ceil_transformed_int c d
  have hd2 : (2 * (d / 2) + (c + (d + 1) / 2) % 2 + 1) / 2 =
      d / 2 + (c + (d + 1) / 2) % 2 := by omega
  rw [hd2] at hpar
  omega

private lemma if_true_eq {α : Type*} {p : Prop} [Decidable p] {x y : α} (h : p) :
    (if p then x else y) = x := by split_ifs; rfl

private lemma if_false_eq {α : Type*} {p : Prop} [Decidable p] {x y : α} (h : ¬ p) :
    (if p then x else y) = y := by split_ifs; rfl

private lemma phiLeCoords_involutive (a c b d : ℤ) :
    phiLeCoords a c (phiLeCoords a c b d).1 (phiLeCoords a c b d).2 = (b, d) := by
  by_cases h11 : 2 * (a - b) ≤ d ∧ 3 * b + d - a ≤ c
  · have h1 : phiLeCoords a c b d = (b, 3 * a - 5 * b + c - d) := by
      rw [phiLeCoords_eq_int, if_true_eq h11]
    rw [h1, phiLeCoords_eq_int]; dsimp only
    rw [if_true_eq (by omega)]
    exact Prod.ext (by omega) (by omega)
  · by_cases h12 : 2 * (a - b) ≤ d
    · have h1 : phiLeCoords a c b d = ((a - b + c - d) / 2, 2 * a - 2 * b + (a - b + c - d) % 2) :=
        by rw [phiLeCoords_eq_int, if_false_eq h11, if_true_eq h12]
      rw [h1, phiLeCoords_eq_int]; dsimp only
      have hd1 : (2 * a - 2 * b + (a - b + c - d) % 2) / 2 = a - b := by omega
      have hd2 : (2 * a - 2 * b + (a - b + c - d) % 2 + 1) / 2 =
          a - b + (a - b + c - d) % 2 := by omega
      rw [if_false_eq (by omega), if_false_eq (by omega), if_true_eq (by rw [hd2]; omega), hd1, hd2]
      exact Prod.ext (by omega) (by omega)
    · by_cases h21 : 2 * b + (d + 1) / 2 ≤ c
      · have h1 : phiLeCoords a c b d = (a - d / 2, 2 * d - 2 * b + c - 3 * ((d + 1) / 2)) := by
          rw [phiLeCoords_eq_int, if_false_eq h11, if_false_eq h12, if_true_eq h21]
        rw [h1, phiLeCoords_eq_int]; dsimp only
        have hsum : a - (a - d / 2) + c - (2 * d - 2 * b + c - 3 * ((d + 1) / 2)) =
            2 * b + d % 2 := by omega
        have hq : (2 * b + d % 2) / 2 = b := by omega
        have hr : (2 * b + d % 2) % 2 = d % 2 := by omega
        rw [if_false_eq (by omega), if_true_eq (by omega), hsum, hq, hr]
        exact Prod.ext (by omega) (by omega)
      · have h1 : phiLeCoords a c b d =
            (a - b - d + (c + (d + 1) / 2) / 2, 2 * (d / 2) + (c + (d + 1) / 2) % 2) := by
          rw [phiLeCoords_eq_int, if_false_eq h11, if_false_eq h12, if_false_eq h21]
        rw [h1, phiLeCoords_eq_int]; dsimp only
        have hd1 : (2 * (d / 2) + (c + (d + 1) / 2) % 2) / 2 = d / 2 := by omega
        have hd2 : (2 * (d / 2) + (c + (d + 1) / 2) % 2 + 1) / 2 =
            d / 2 + (c + (d + 1) / 2) % 2 := by omega
        have hY' := oddChi_ceil_transformed_int c d
        rw [hd2] at hY'
        rw [if_false_eq (by omega), if_false_eq (by omega), if_false_eq (by rw [hd2]; omega),
          hd1, hd2, hY', sub_div_two_transformed_int]
        exact Prod.ext (by omega) (by omega)

/-- `phiLe hac` preserves classification condition `L11`. -/
theorem isCaseL11_phiLe {a c e : ℕ} (hac : a ≤ c) (D : KDyckPath ![a, c, e]) :
    IsCaseL11 a c ((phiLe hac D).blueSteps 0) ((phiLe hac D).blueSteps 1) ↔
      IsCaseL11 a c (D.blueSteps 0) (D.blueSteps 1) := by
  rw [isCaseL11_iff, isCaseL11_iff, coe_blueSteps_zero_phiLe, coe_blueSteps_one_phiLe,
    phiLeCoords_eq_int]
  split_ifs <;> dsimp only <;> omega

/-- `phiLe hac` maps condition `L21` onto `L12`. -/
theorem isCaseL12_phiLe {a c e : ℕ} (hac : a ≤ c) (D : KDyckPath ![a, c, e]) :
    IsCaseL12 a c ((phiLe hac D).blueSteps 0) ((phiLe hac D).blueSteps 1) ↔
      IsCaseL21 a c (D.blueSteps 0) (D.blueSteps 1) := by
  rw [isCaseL12_iff, isCaseL21_iff, coe_blueSteps_zero_phiLe, coe_blueSteps_one_phiLe,
    phiLeCoords_eq_int, rat_ceil_div_two]
  split_ifs <;> dsimp only <;> omega

/-- `phiLe hac` maps condition `L12` onto `L21`. -/
theorem isCaseL21_phiLe {a c e : ℕ} (hac : a ≤ c) (D : KDyckPath ![a, c, e]) :
    IsCaseL21 a c ((phiLe hac D).blueSteps 0) ((phiLe hac D).blueSteps 1) ↔
      IsCaseL12 a c (D.blueSteps 0) (D.blueSteps 1) := by
  rw [isCaseL21_iff, isCaseL12_iff, coe_blueSteps_zero_phiLe, coe_blueSteps_one_phiLe,
    rat_ceil_div_two, phiLeCoords_eq_int]
  split_ifs <;> dsimp only <;> omega

/-- `phiLe hac` preserves classification condition `L22`. -/
theorem isCaseL22_phiLe {a c e : ℕ} (hac : a ≤ c) (D : KDyckPath ![a, c, e]) :
    IsCaseL22 a c ((phiLe hac D).blueSteps 0) ((phiLe hac D).blueSteps 1) ↔
      IsCaseL22 a c (D.blueSteps 0) (D.blueSteps 1) := by
  rw [isCaseL22_iff, isCaseL22_iff, coe_blueSteps_zero_phiLe, coe_blueSteps_one_phiLe,
    rat_ceil_div_two, rat_ceil_div_two, phiLeCoords_eq_int]
  split_ifs <;> dsimp only <;> omega

/-- The map `phiLe hac` is an involution on `KDyckPath ![a, c, e]` whenever `a ≤ c`. -/
theorem phiLe_involutive {a c e : ℕ} (hac : a ≤ c) :
    Function.Involutive (phiLe (e := e) hac) := fun D ↦ by
  have hinv := phiLeCoords_involutive a c (D.blueSteps 0) (D.blueSteps 1)
  rw [Prod.ext_iff] at hinv
  refine kdyckPath_three_ext ?_ ?_
  · rw [coe_blueSteps_zero_phiLe, coe_blueSteps_zero_phiLe, coe_blueSteps_one_phiLe]; exact hinv.1
  · rw [coe_blueSteps_one_phiLe, coe_blueSteps_zero_phiLe, coe_blueSteps_one_phiLe]; exact hinv.2

@[simp, grind =] theorem phiLe_phiLe {a c e : ℕ} (hac : a ≤ c) (D : KDyckPath ![a, c, e]) :
    phiLe hac (phiLe hac D) = D :=
  phiLe_involutive hac D

/-- Under `a ≤ c`, `phiLe hac` sends the bounce of `D` to the area of `phiLe hac D`. -/
@[simp, grind =] theorem area_phiLe {a c e : ℕ} (hac : a ≤ c) (D : KDyckPath ![a, c, e]) :
    (phiLe hac D).area = D.bounce := by
  apply Nat.cast_injective (R := ℤ)
  rw [area_three_eq_blueSteps, bounce_three_eq_of_le hac, coe_blueSteps_zero_phiLe,
    coe_blueSteps_one_phiLe, phiLeCoords_eq_int, rat_ceil_div_two]
  split_ifs <;> dsimp only <;> omega

/-- Under `a ≤ c`, `phiLe hac` sends the area of `D` to the bounce of `phiLe hac D`. -/
@[simp, grind =] theorem bounce_phiLe {a c e : ℕ} (hac : a ≤ c) (D : KDyckPath ![a, c, e]) :
    (phiLe hac D).bounce = D.area := by
  simpa only [phiLe_phiLe] using (area_phiLe hac (phiLe hac D)).symm

/-! ### Case $c < a$: Bounce Split, Classification `G1..G32`, Erratum, and Involution $\psi$ -/

/-- Three-branch closed-form bounce formula for `D : KDyckPath ![a, c, e]` separating
`c < a - b ∧ 2 * c ≤ d`, `a - b ≤ c ∧ 2 * (a - b) ≤ d`, and `d < min (2 * (a - b)) (2 * c)`. -/
theorem bounce_three_eq_three_cases (a c e : ℕ) (D : KDyckPath ![a, c, e]) :
    (D.bounce : ℤ) =
      if (c : ℤ) < (a : ℤ) - D.blueSteps 0 ∧ 2 * (c : ℤ) ≤ D.blueSteps 1 then
        2 * (D.blueSteps 0 : ℤ) - c + D.blueSteps 1
      else if (a : ℤ) - D.blueSteps 0 ≤ c ∧ 2 * ((a : ℤ) - D.blueSteps 0) ≤ D.blueSteps 1 then
        3 * (D.blueSteps 0 : ℤ) + D.blueSteps 1 - a
      else
        2 * (D.blueSteps 0 : ℤ) + ⌈((D.blueSteps 1 : ℤ) : ℚ) / 2⌉ := by
  rw [bounce_three_eq_blueSteps, bounce3BlueStepsFormula_def]
  simp only [rat_ceil_div_two]
  split_ifs <;> omega

/-- Classification condition `G1`: `c < a - b` and `2 * c ≤ d`. -/
def IsCaseG1 (a c b d : ℤ) : Prop := c < a - b ∧ 2 * c ≤ d

@[simp, grind =] theorem isCaseG1_iff (a c b d : ℤ) :
    IsCaseG1 a c b d ↔ c < a - b ∧ 2 * c ≤ d := Iff.rfl

/-- Classification condition `G2`: `a - b ≤ c` and `2 * (a - b) ≤ d`. -/
def IsCaseG2 (a c b d : ℤ) : Prop := a - b ≤ c ∧ 2 * (a - b) ≤ d

@[simp, grind =] theorem isCaseG2_iff (a c b d : ℤ) :
    IsCaseG2 a c b d ↔ a - b ≤ c ∧ 2 * (a - b) ≤ d := Iff.rfl

/-- Classification condition `G3`: `d < min (2 * (a - b)) (2 * c)`. -/
def IsCaseG3 (a c b d : ℤ) : Prop := d < min (2 * (a - b)) (2 * c)

@[simp, grind =] theorem isCaseG3_iff (a c b d : ℤ) :
    IsCaseG3 a c b d ↔ d < min (2 * (a - b)) (2 * c) := Iff.rfl

/-- Refined classification condition `G11`: `c < a - b` and `2 * c ≤ d`, excluding
`b = 0 ∧ 2 * c = d`. -/
def IsCaseG11 (a c b d : ℤ) : Prop := (c < a - b ∧ 2 * c ≤ d) ∧ ¬ (b = 0 ∧ 2 * c = d)

@[simp, grind =] theorem isCaseG11_iff (a c b d : ℤ) :
    IsCaseG11 a c b d ↔ (c < a - b ∧ 2 * c ≤ d) ∧ ¬ (b = 0 ∧ 2 * c = d) := Iff.rfl

/-- Refined classification condition `G12`: `b = 0` and `2 * c = d`. -/
def IsCaseG12 (c b d : ℤ) : Prop := b = 0 ∧ 2 * c = d

@[simp, grind =] theorem isCaseG12_iff (c b d : ℤ) :
    IsCaseG12 c b d ↔ b = 0 ∧ 2 * c = d := Iff.rfl

/-- Refined classification condition `G21`: `a - b = c` and `2 * (a - b) = d`. -/
def IsCaseG21 (a c b d : ℤ) : Prop := a - b = c ∧ 2 * (a - b) = d

@[simp, grind =] theorem isCaseG21_iff (a c b d : ℤ) :
    IsCaseG21 a c b d ↔ a - b = c ∧ 2 * (a - b) = d := Iff.rfl

/-- Refined classification condition `G22`: `a - b ≤ c` and `2 * (a - b) ≤ d`, excluding
`a - b = c ∧ 2 * (a - b) = d`. -/
def IsCaseG22 (a c b d : ℤ) : Prop :=
  (a - b ≤ c ∧ 2 * (a - b) ≤ d) ∧ ¬ (a - b = c ∧ 2 * (a - b) = d)
@[simp, grind =] theorem isCaseG22_iff (a c b d : ℤ) :
    IsCaseG22 a c b d ↔ (a - b ≤ c ∧ 2 * (a - b) ≤ d) ∧ ¬ (a - b = c ∧ 2 * (a - b) = d) := Iff.rfl

/-- Refined classification condition `G31`: `d < min (2 * (a - b)) (2 * c)` and
`2 * b + ⌈(d : ℚ) / 2⌉ ≤ c`. -/
def IsCaseG31 (a c b d : ℤ) : Prop := d < min (2 * (a - b)) (2 * c) ∧ 2 * b + ⌈(d : ℚ) / 2⌉ ≤ c

@[simp, grind =] theorem isCaseG31_iff (a c b d : ℤ) :
    IsCaseG31 a c b d ↔ d < min (2 * (a - b)) (2 * c) ∧ 2 * b + ⌈(d : ℚ) / 2⌉ ≤ c := Iff.rfl

/-- Refined classification condition `G32`: `d < min (2 * (a - b)) (2 * c)` and
`c < 2 * b + ⌈(d : ℚ) / 2⌉`. -/
def IsCaseG32 (a c b d : ℤ) : Prop := d < min (2 * (a - b)) (2 * c) ∧ c < 2 * b + ⌈(d : ℚ) / 2⌉

@[simp, grind =] theorem isCaseG32_iff (a c b d : ℤ) :
    IsCaseG32 a c b d ↔ d < min (2 * (a - b)) (2 * c) ∧ c < 2 * b + ⌈(d : ℚ) / 2⌉ := Iff.rfl

/-- Exhaustive partition of `(a, c, b, d)` into `G1`, `G2`, or `G3`. -/
theorem isCaseG1_or_isCaseG2_or_isCaseG3 (a c b d : ℤ) :
    IsCaseG1 a c b d ∨ IsCaseG2 a c b d ∨ IsCaseG3 a c b d := by
  simp only [isCaseG1_iff, isCaseG2_iff, isCaseG3_iff]; omega

/-- Under `c < a`, condition `G1` decomposes into `G11` and `G12`. -/
theorem isCaseG1_iff_or {a c b d : ℤ} (hca : c < a) :
    IsCaseG1 a c b d ↔ IsCaseG11 a c b d ∨ IsCaseG12 c b d := by
  simp only [isCaseG1_iff, isCaseG11_iff, isCaseG12_iff]; omega

/-- Decomposition of condition `G2` into `G21` and `G22`. -/
theorem isCaseG2_iff_or (a c b d : ℤ) :
    IsCaseG2 a c b d ↔ IsCaseG21 a c b d ∨ IsCaseG22 a c b d := by
  simp only [isCaseG2_iff, isCaseG21_iff, isCaseG22_iff]; omega

/-- Decomposition of condition `G3` into `G31` and `G32`. -/
theorem isCaseG3_iff_or (a c b d : ℤ) :
    IsCaseG3 a c b d ↔ IsCaseG31 a c b d ∨ IsCaseG32 a c b d := by
  simp only [isCaseG3_iff, isCaseG31_iff, isCaseG32_iff]; omega

/-- Literal coordinate formula printed in Section 3.2 of `arXiv:2104.04338v2`, with the minus
sign `a - b - d - (c + ⌈(d : ℚ) / 2⌉ - Y) / 2` in the sixth (`G32`) branch. -/
def psiGtPrintedCoords (a c b d : ℤ) : ℤ × ℤ :=
  let X := oddChi (a - b + c - d)
  let Y := oddChi (c + ⌈(d : ℚ) / 2⌉)
  if c < a - b ∧ 2 * c ≤ d ∧ ¬ (b = 0 ∧ d = 2 * c) then
    (a - b + c - d, d)
  else if b = 0 ∧ d = 2 * c then
    (a - c, d)
  else if b = a - c ∧ d = 2 * (a - b) then
    (0, d)
  else if a - b ≤ c ∧ 2 * (a - b) ≤ d ∧ ¬ (b = a - c ∧ d = 2 * (a - b)) then
    ((a - b + c - d - X) / 2, 2 * a - 2 * b + X)
  else if d < min (2 * (a - b)) (2 * c) ∧ 2 * b + ⌈(d : ℚ) / 2⌉ ≤ c then
    (a - ⌊(d : ℚ) / 2⌋, 2 * d - 2 * b + c - 3 * ⌈(d : ℚ) / 2⌉)
  else
    (a - b - d - (c + ⌈(d : ℚ) / 2⌉ - Y) / 2, 2 * ⌊(d : ℚ) / 2⌋ + Y)

/-- Definitional formula for `psiGtPrintedCoords`. -/
theorem psiGtPrintedCoords_def (a c b d : ℤ) :
    psiGtPrintedCoords a c b d =
      let X := oddChi (a - b + c - d)
      let Y := oddChi (c + ⌈(d : ℚ) / 2⌉)
      if c < a - b ∧ 2 * c ≤ d ∧ ¬ (b = 0 ∧ d = 2 * c) then
        (a - b + c - d, d)
      else if b = 0 ∧ d = 2 * c then
        (a - c, d)
      else if b = a - c ∧ d = 2 * (a - b) then
        (0, d)
      else if a - b ≤ c ∧ 2 * (a - b) ≤ d ∧ ¬ (b = a - c ∧ d = 2 * (a - b)) then
        ((a - b + c - d - X) / 2, 2 * a - 2 * b + X)
      else if d < min (2 * (a - b)) (2 * c) ∧ 2 * b + ⌈(d : ℚ) / 2⌉ ≤ c then
        (a - ⌊(d : ℚ) / 2⌋, 2 * d - 2 * b + c - 3 * ⌈(d : ℚ) / 2⌉)
      else
        (a - b - d - (c + ⌈(d : ℚ) / 2⌉ - Y) / 2, 2 * ⌊(d : ℚ) / 2⌋ + Y) := rfl

/-- On the positive-integer step vector `![2, 1, 1]` (`1 < 2`), the valid path `D` with
`(b, d) = (1, 1)` lies in branch `G32`, and `psiGtPrintedCoords` assigns first coordinate `-1`,
which cannot be realized by any path in `KDyckPath ![2, 1, 1]`. -/
theorem erratum_psiGt_printed_out_of_range :
    ∃ D : KDyckPath ![2, 1, 1],
      D.blueSteps 0 = 1 ∧ D.blueSteps 1 = 1 ∧
      IsCaseG32 2 1 (D.blueSteps 0) (D.blueSteps 1) ∧
      (psiGtPrintedCoords 2 1 (D.blueSteps 0) (D.blueSteps 1)).1 = -1 ∧
      ¬ ∃ D' : KDyckPath ![2, 1, 1],
        ((D'.blueSteps 0 : ℤ), (D'.blueSteps 1 : ℤ)) =
          psiGtPrintedCoords 2 1 (D.blueSteps 0) (D.blueSteps 1) := by
  let D : KDyckPath ![2, 1, 1] := (blueStepsEquiv3 2 1 1).symm ⟨(1, 1), by decide⟩
  have hD0 : D.blueSteps 0 = 1 := by simp [D]
  have hD1 : D.blueSteps 1 = 1 := by simp [D]
  have hprt : psiGtPrintedCoords 2 1 1 1 = (-1, 0) := by
    rw [psiGtPrintedCoords_def]
    simp only [oddChi_eq_emod, rat_floor_div_two, rat_ceil_div_two]; decide
  refine ⟨D, hD0, hD1, ?_, ?_, ?_⟩
  · rw [hD0, hD1, isCaseG32_iff, show ((1 : ℕ) : ℤ) = 1 from rfl, rat_ceil_div_two]; decide
  · rw [hD0, hD1]; push_cast; rw [hprt]
  · rintro ⟨D', hD'⟩
    rw [hD0, hD1] at hD'; push_cast at hD'; rw [hprt, Prod.ext_iff] at hD'
    have hnonneg : (0 : ℤ) ≤ D'.blueSteps 0 := Nat.cast_nonneg _
    omega

/-- On the positive-integer step vector `![4, 2, 1]` (`2 < 4`), the valid path `D` with
`(b, d) = (2, 0)` maps under `psiGtPrintedCoords` to `(1, 0)`, which corresponds to a valid path
`D' : KDyckPath ![4, 2, 1]`, yet `D'.area ≠ D.bounce`, `D'.bounce ≠ D.area`, and iterating
`psiGtPrintedCoords` gives `(4, 0) ≠ (2, 0)`. -/
theorem erratum_psiGt_printed_not_involutive_or_stat_swap :
    ∃ D D' : KDyckPath ![4, 2, 1],
      (blueStepsEquiv3 4 2 1 D : ℕ × ℕ) = (2, 0) ∧
      (blueStepsEquiv3 4 2 1 D' : ℕ × ℕ) = (1, 0) ∧
      psiGtPrintedCoords 4 2 (D.blueSteps 0) (D.blueSteps 1) =
        ((D'.blueSteps 0 : ℤ), (D'.blueSteps 1 : ℤ)) ∧
      D'.area ≠ D.bounce ∧
      D'.bounce ≠ D.area ∧
      psiGtPrintedCoords 4 2 (D'.blueSteps 0) (D'.blueSteps 1) = (4, 0) ∧
      psiGtPrintedCoords 4 2 (D'.blueSteps 0) (D'.blueSteps 1) ≠
        ((D.blueSteps 0 : ℤ), (D.blueSteps 1 : ℤ)) := by
  let D : KDyckPath ![4, 2, 1] := (blueStepsEquiv3 4 2 1).symm ⟨(2, 0), by decide⟩
  let D' : KDyckPath ![4, 2, 1] := (blueStepsEquiv3 4 2 1).symm ⟨(1, 0), by decide⟩
  have hD0 : D.blueSteps 0 = 2 := by simp [D]
  have hD1 : D.blueSteps 1 = 0 := by simp [D]
  have hD'0 : D'.blueSteps 0 = 1 := by simp [D']
  have hD'1 : D'.blueSteps 1 = 0 := by simp [D']
  have hAreaD : (D.area : ℤ) = 6 := by rw [area_three_eq_blueSteps, hD0, hD1]; norm_num
  have hAreaD' : (D'.area : ℤ) = 8 := by rw [area_three_eq_blueSteps, hD'0, hD'1]; norm_num
  have hBounceD : (D.bounce : ℤ) = 4 := by
    rw [bounce_three_eq_blueSteps, bounce3BlueStepsFormula_def, hD0, hD1]; simp
  have hBounceD' : (D'.bounce : ℤ) = 2 := by
    rw [bounce_three_eq_blueSteps, bounce3BlueStepsFormula_def, hD'0, hD'1]; simp
  have hprt1 : psiGtPrintedCoords 4 2 2 0 = (1, 0) := by
    rw [psiGtPrintedCoords_def]
    simp only [oddChi_eq_emod, rat_floor_div_two, rat_ceil_div_two]; decide
  have hprt2 : psiGtPrintedCoords 4 2 1 0 = (4, 0) := by
    rw [psiGtPrintedCoords_def]
    simp only [oddChi_eq_emod, rat_floor_div_two, rat_ceil_div_two]; decide
  refine ⟨D, D', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [blueStepsEquiv3_apply, hD0, hD1]
  · rw [blueStepsEquiv3_apply, hD'0, hD'1]
  · rw [hD0, hD1, hD'0, hD'1]; push_cast; exact hprt1
  · intro h; rw [h] at hAreaD'; omega
  · intro h; rw [h] at hBounceD'; omega
  · rw [hD'0, hD'1]; push_cast; exact hprt2
  · rw [hD'0, hD'1, hD0, hD1]; push_cast; rw [hprt2]; decide

/-- Repaired coordinate map `(b, d) ↦ (b', d')` defining the involution $\psi$ when `c < a`,
with `+ (c + ⌈(d : ℚ) / 2⌉ - Y) / 2` in the sixth (`G32`) branch. -/
def psiGtCoords (a c b d : ℤ) : ℤ × ℤ :=
  let X := oddChi (a - b + c - d)
  let Y := oddChi (c + ⌈(d : ℚ) / 2⌉)
  if c < a - b ∧ 2 * c ≤ d ∧ ¬ (b = 0 ∧ d = 2 * c) then
    (a - b + c - d, d)
  else if b = 0 ∧ d = 2 * c then
    (a - c, d)
  else if b = a - c ∧ d = 2 * (a - b) then
    (0, d)
  else if a - b ≤ c ∧ 2 * (a - b) ≤ d ∧ ¬ (b = a - c ∧ d = 2 * (a - b)) then
    ((a - b + c - d - X) / 2, 2 * a - 2 * b + X)
  else if d < min (2 * (a - b)) (2 * c) ∧ 2 * b + ⌈(d : ℚ) / 2⌉ ≤ c then
    (a - ⌊(d : ℚ) / 2⌋, 2 * d - 2 * b + c - 3 * ⌈(d : ℚ) / 2⌉)
  else
    (a - b - d + (c + ⌈(d : ℚ) / 2⌉ - Y) / 2, 2 * ⌊(d : ℚ) / 2⌋ + Y)

/-- Definitional formula for `psiGtCoords`. -/
theorem psiGtCoords_def (a c b d : ℤ) :
    psiGtCoords a c b d =
      let X := oddChi (a - b + c - d)
      let Y := oddChi (c + ⌈(d : ℚ) / 2⌉)
      if c < a - b ∧ 2 * c ≤ d ∧ ¬ (b = 0 ∧ d = 2 * c) then
        (a - b + c - d, d)
      else if b = 0 ∧ d = 2 * c then
        (a - c, d)
      else if b = a - c ∧ d = 2 * (a - b) then
        (0, d)
      else if a - b ≤ c ∧ 2 * (a - b) ≤ d ∧ ¬ (b = a - c ∧ d = 2 * (a - b)) then
        ((a - b + c - d - X) / 2, 2 * a - 2 * b + X)
      else if d < min (2 * (a - b)) (2 * c) ∧ 2 * b + ⌈(d : ℚ) / 2⌉ ≤ c then
        (a - ⌊(d : ℚ) / 2⌋, 2 * d - 2 * b + c - 3 * ⌈(d : ℚ) / 2⌉)
      else
        (a - b - d + (c + ⌈(d : ℚ) / 2⌉ - Y) / 2, 2 * ⌊(d : ℚ) / 2⌋ + Y) := rfl

private lemma psiGtCoords_eq_int (a c b d : ℤ) :
    psiGtCoords a c b d =
      if c < a - b ∧ 2 * c ≤ d ∧ ¬ (b = 0 ∧ d = 2 * c) then
        (a - b + c - d, d)
      else if b = 0 ∧ d = 2 * c then
        (a - c, d)
      else if b = a - c ∧ d = 2 * (a - b) then
        (0, d)
      else if a - b ≤ c ∧ 2 * (a - b) ≤ d ∧ ¬ (b = a - c ∧ d = 2 * (a - b)) then
        ((a - b + c - d) / 2, 2 * a - 2 * b + (a - b + c - d) % 2)
      else if d < min (2 * (a - b)) (2 * c) ∧ 2 * b + (d + 1) / 2 ≤ c then
        (a - d / 2, 2 * d - 2 * b + c - 3 * ((d + 1) / 2))
      else
        (a - b - d + (c + (d + 1) / 2) / 2, 2 * (d / 2) + (c + (d + 1) / 2) % 2) := by
  rw [psiGtCoords_def]; dsimp only
  simp only [oddChi_eq_emod, sub_emod_two_div_two, rat_floor_div_two, rat_ceil_div_two]

/-- When `c < a`, `0 ≤ b ≤ a`, and `0 ≤ d ≤ a - b + c`, the image `(b', d') = psiGtCoords a c b d`
satisfies `0 ≤ b' ≤ a` and `0 ≤ d' ≤ a - b' + c`. -/
theorem psiGtCoords_bounds {a c b d : ℤ} (hca : c < a) (hb0 : 0 ≤ b) (hba : b ≤ a)
    (hd0 : 0 ≤ d) (hd : d ≤ a - b + c) :
    0 ≤ (psiGtCoords a c b d).1 ∧ (psiGtCoords a c b d).1 ≤ a ∧
      0 ≤ (psiGtCoords a c b d).2 ∧ (psiGtCoords a c b d).2 ≤ a - (psiGtCoords a c b d).1 + c := by
  rw [psiGtCoords_eq_int]; split_ifs <;> dsimp only <;> omega

/-- The statistic-swapping involution $\psi$ on `KDyckPath ![a, c, e]` when `c < a`. -/
def psiGt {a c e : ℕ} (hca : c < a) (D : KDyckPath ![a, c, e]) : KDyckPath ![a, c, e] :=
  let coords := psiGtCoords (a : ℤ) (c : ℤ) (D.blueSteps 0 : ℤ) (D.blueSteps 1 : ℤ)
  have hbds : 0 ≤ coords.1 ∧ coords.1 ≤ a ∧ 0 ≤ coords.2 ∧ coords.2 ≤ a - coords.1 + c :=
    psiGtCoords_bounds (Nat.cast_lt.mpr hca) (Nat.cast_nonneg _)
      (Nat.cast_le.mpr D.blueSteps_three_bounds.1) (Nat.cast_nonneg _)
      (by obtain ⟨_, h01, _⟩ := D.blueSteps_three_bounds; omega)
  (blueStepsEquiv3 a c e).symm ⟨(coords.1.natAbs, coords.2.natAbs), by omega⟩

/-- Definitional formula for `psiGt`. -/
theorem psiGt_def {a c e : ℕ} (hca : c < a) (D : KDyckPath ![a, c, e]) :
    psiGt hca D =
      let coords := psiGtCoords (a : ℤ) (c : ℤ) (D.blueSteps 0 : ℤ) (D.blueSteps 1 : ℤ)
      have hbds : 0 ≤ coords.1 ∧ coords.1 ≤ a ∧ 0 ≤ coords.2 ∧ coords.2 ≤ a - coords.1 + c :=
        psiGtCoords_bounds (Nat.cast_lt.mpr hca) (Nat.cast_nonneg _)
          (Nat.cast_le.mpr D.blueSteps_three_bounds.1) (Nat.cast_nonneg _)
          (by obtain ⟨_, h01, _⟩ := D.blueSteps_three_bounds; omega)
      (blueStepsEquiv3 a c e).symm
        ⟨(coords.1.natAbs, coords.2.natAbs), by omega⟩ := rfl

/-- First integer coordinate `((psiGt hca D).blueSteps 0 : ℤ)` of `psiGt hca D`. -/
theorem coe_blueSteps_zero_psiGt {a c e : ℕ} (hca : c < a) (D : KDyckPath ![a, c, e]) :
    ((psiGt hca D).blueSteps 0 : ℤ) =
      (psiGtCoords a c (D.blueSteps 0) (D.blueSteps 1)).1 := by
  obtain ⟨hb0, hb01, _⟩ := D.blueSteps_three_bounds
  have hbds := psiGtCoords_bounds (Nat.cast_lt.mpr hca) (Nat.cast_nonneg (D.blueSteps 0))
    (Nat.cast_le.mpr hb0) (Nat.cast_nonneg (D.blueSteps 1)) (by omega)
  rw [psiGt_def]; dsimp only; rw [blueStepsEquiv3_symm_apply]; dsimp only [Matrix.cons_val_zero]
  omega

/-- Second integer coordinate `((psiGt hca D).blueSteps 1 : ℤ)` of `psiGt hca D`. -/
theorem coe_blueSteps_one_psiGt {a c e : ℕ} (hca : c < a) (D : KDyckPath ![a, c, e]) :
    ((psiGt hca D).blueSteps 1 : ℤ) =
      (psiGtCoords a c (D.blueSteps 0) (D.blueSteps 1)).2 := by
  obtain ⟨hb0, hb01, _⟩ := D.blueSteps_three_bounds
  have hbds := psiGtCoords_bounds (Nat.cast_lt.mpr hca) (Nat.cast_nonneg (D.blueSteps 0))
    (Nat.cast_le.mpr hb0) (Nat.cast_nonneg (D.blueSteps 1)) (by omega)
  rw [psiGt_def]; dsimp only; rw [blueStepsEquiv3_symm_apply]
  dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]; omega

private lemma psiGtCoords_involutive {a c b d : ℤ} (hca : c < a) (hb0 : 0 ≤ b)
    (hd : d ≤ a - b + c) :
    psiGtCoords a c (psiGtCoords a c b d).1 (psiGtCoords a c b d).2 = (b, d) := by
  by_cases h11 : c < a - b ∧ 2 * c ≤ d ∧ ¬ (b = 0 ∧ d = 2 * c)
  · have h1 : psiGtCoords a c b d = (a - b + c - d, d) := by
      rw [psiGtCoords_eq_int, if_true_eq h11]
    rw [h1, psiGtCoords_eq_int]; dsimp only
    rw [if_true_eq (by omega)]
    exact Prod.ext (by omega) (by omega)
  · by_cases h12 : b = 0 ∧ d = 2 * c
    · have h1 : psiGtCoords a c b d = (a - c, d) := by
        rw [psiGtCoords_eq_int, if_false_eq h11, if_true_eq h12]
      rw [h1, psiGtCoords_eq_int]; dsimp only
      rw [if_false_eq (by omega), if_false_eq (by omega), if_true_eq (by omega)]
      exact Prod.ext (by omega) (by omega)
    · by_cases h21 : b = a - c ∧ d = 2 * (a - b)
      · have h1 : psiGtCoords a c b d = (0, d) := by
          rw [psiGtCoords_eq_int, if_false_eq h11, if_false_eq h12, if_true_eq h21]
        rw [h1, psiGtCoords_eq_int]; dsimp only
        rw [if_false_eq (by omega), if_true_eq (by omega)]
        exact Prod.ext (by omega) (by omega)
      · by_cases h22 : a - b ≤ c ∧ 2 * (a - b) ≤ d ∧ ¬ (b = a - c ∧ d = 2 * (a - b))
        · have h1 : psiGtCoords a c b d =
              ((a - b + c - d) / 2, 2 * a - 2 * b + (a - b + c - d) % 2) := by
            rw [psiGtCoords_eq_int, if_false_eq h11, if_false_eq h12, if_false_eq h21,
              if_true_eq h22]
          rw [h1, psiGtCoords_eq_int]; dsimp only
          have hd1 : (2 * a - 2 * b + (a - b + c - d) % 2) / 2 = a - b := by omega
          have hd2 : (2 * a - 2 * b + (a - b + c - d) % 2 + 1) / 2 =
              a - b + (a - b + c - d) % 2 := by omega
          rw [if_false_eq (by omega), if_false_eq (by omega), if_false_eq (by omega),
            if_false_eq (by omega), if_true_eq (by rw [hd2]; omega), hd1, hd2]
          exact Prod.ext (by omega) (by omega)
        · by_cases h31 : d < min (2 * (a - b)) (2 * c) ∧ 2 * b + (d + 1) / 2 ≤ c
          · have h1 : psiGtCoords a c b d = (a - d / 2, 2 * d - 2 * b + c - 3 * ((d + 1) / 2)) :=
              by rw [psiGtCoords_eq_int, if_false_eq h11, if_false_eq h12, if_false_eq h21,
                if_false_eq h22, if_true_eq h31]
            rw [h1, psiGtCoords_eq_int]; dsimp only
            have hsum : a - (a - d / 2) + c - (2 * d - 2 * b + c - 3 * ((d + 1) / 2)) =
                2 * b + d % 2 := by omega
            have hq : (2 * b + d % 2) / 2 = b := by omega
            have hr : (2 * b + d % 2) % 2 = d % 2 := by omega
            rw [if_false_eq (by omega), if_false_eq (by omega), if_false_eq (by omega),
              if_true_eq (by omega), hsum, hq, hr]
            exact Prod.ext (by omega) (by omega)
          · have h1 : psiGtCoords a c b d =
                (a - b - d + (c + (d + 1) / 2) / 2, 2 * (d / 2) + (c + (d + 1) / 2) % 2) := by
              rw [psiGtCoords_eq_int, if_false_eq h11, if_false_eq h12, if_false_eq h21,
                if_false_eq h22, if_false_eq h31]
            rw [h1, psiGtCoords_eq_int]; dsimp only
            have hd1 : (2 * (d / 2) + (c + (d + 1) / 2) % 2) / 2 = d / 2 := by omega
            have hd2 : (2 * (d / 2) + (c + (d + 1) / 2) % 2 + 1) / 2 =
                d / 2 + (c + (d + 1) / 2) % 2 := by omega
            have hY' := oddChi_ceil_transformed_int c d
            rw [hd2] at hY'
            rw [if_false_eq (by omega), if_false_eq (by omega), if_false_eq (by omega),
              if_false_eq (by omega), if_false_eq (by rw [hd2]; omega),
              hd1, hd2, hY', sub_div_two_transformed_int]
            exact Prod.ext (by omega) (by omega)

/-- `psiGt hca` preserves classification condition `G11`. -/
theorem isCaseG11_psiGt {a c e : ℕ} (hca : c < a) (D : KDyckPath ![a, c, e]) :
    IsCaseG11 a c ((psiGt hca D).blueSteps 0) ((psiGt hca D).blueSteps 1) ↔
      IsCaseG11 a c (D.blueSteps 0) (D.blueSteps 1) := by
  obtain ⟨hb0, hb01, _⟩ := D.blueSteps_three_bounds
  rw [isCaseG11_iff, isCaseG11_iff, coe_blueSteps_zero_psiGt, coe_blueSteps_one_psiGt,
    psiGtCoords_eq_int]
  split_ifs <;> dsimp only <;> omega

/-- `psiGt hca` maps condition `G21` onto `G12`. -/
theorem isCaseG12_psiGt {a c e : ℕ} (hca : c < a) (D : KDyckPath ![a, c, e]) :
    IsCaseG12 c ((psiGt hca D).blueSteps 0) ((psiGt hca D).blueSteps 1) ↔
      IsCaseG21 a c (D.blueSteps 0) (D.blueSteps 1) := by
  obtain ⟨hb0, hb01, _⟩ := D.blueSteps_three_bounds
  rw [isCaseG12_iff, isCaseG21_iff, coe_blueSteps_zero_psiGt, coe_blueSteps_one_psiGt,
    psiGtCoords_eq_int]
  split_ifs <;> dsimp only <;> omega

/-- `psiGt hca` maps condition `G12` onto `G21`. -/
theorem isCaseG21_psiGt {a c e : ℕ} (hca : c < a) (D : KDyckPath ![a, c, e]) :
    IsCaseG21 a c ((psiGt hca D).blueSteps 0) ((psiGt hca D).blueSteps 1) ↔
      IsCaseG12 c (D.blueSteps 0) (D.blueSteps 1) := by
  obtain ⟨hb0, hb01, _⟩ := D.blueSteps_three_bounds
  rw [isCaseG21_iff, isCaseG12_iff, coe_blueSteps_zero_psiGt, coe_blueSteps_one_psiGt,
    psiGtCoords_eq_int]
  split_ifs <;> dsimp only <;> omega

/-- `psiGt hca` maps condition `G31` onto `G22`. -/
theorem isCaseG22_psiGt {a c e : ℕ} (hca : c < a) (D : KDyckPath ![a, c, e]) :
    IsCaseG22 a c ((psiGt hca D).blueSteps 0) ((psiGt hca D).blueSteps 1) ↔
      IsCaseG31 a c (D.blueSteps 0) (D.blueSteps 1) := by
  obtain ⟨hb0, hb01, _⟩ := D.blueSteps_three_bounds
  rw [isCaseG22_iff, isCaseG31_iff, coe_blueSteps_zero_psiGt, coe_blueSteps_one_psiGt,
    psiGtCoords_eq_int, rat_ceil_div_two]
  split_ifs <;> dsimp only <;> omega

/-- `psiGt hca` maps condition `G22` onto `G31`. -/
theorem isCaseG31_psiGt {a c e : ℕ} (hca : c < a) (D : KDyckPath ![a, c, e]) :
    IsCaseG31 a c ((psiGt hca D).blueSteps 0) ((psiGt hca D).blueSteps 1) ↔
      IsCaseG22 a c (D.blueSteps 0) (D.blueSteps 1) := by
  obtain ⟨hb0, hb01, _⟩ := D.blueSteps_three_bounds
  rw [isCaseG31_iff, isCaseG22_iff, coe_blueSteps_zero_psiGt, coe_blueSteps_one_psiGt,
    rat_ceil_div_two, psiGtCoords_eq_int]
  split_ifs <;> dsimp only <;> omega

/-- `psiGt hca` preserves classification condition `G32`. -/
theorem isCaseG32_psiGt {a c e : ℕ} (hca : c < a) (D : KDyckPath ![a, c, e]) :
    IsCaseG32 a c ((psiGt hca D).blueSteps 0) ((psiGt hca D).blueSteps 1) ↔
      IsCaseG32 a c (D.blueSteps 0) (D.blueSteps 1) := by
  obtain ⟨hb0, hb01, _⟩ := D.blueSteps_three_bounds
  rw [isCaseG32_iff, isCaseG32_iff, coe_blueSteps_zero_psiGt, coe_blueSteps_one_psiGt,
    rat_ceil_div_two, rat_ceil_div_two, psiGtCoords_eq_int]
  split_ifs <;> dsimp only <;> omega

/-- The repaired map `psiGt hca` is an involution on `KDyckPath ![a, c, e]` whenever `c < a`. -/
theorem psiGt_involutive {a c e : ℕ} (hca : c < a) :
    Function.Involutive (psiGt (e := e) hca) := fun D ↦ by
  obtain ⟨_, hb01, _⟩ := D.blueSteps_three_bounds
  have hinv := psiGtCoords_involutive (d := (D.blueSteps 1 : ℤ)) (Nat.cast_lt.mpr hca)
    (Nat.cast_nonneg (D.blueSteps 0)) (by omega)
  rw [Prod.ext_iff] at hinv
  refine kdyckPath_three_ext ?_ ?_
  · rw [coe_blueSteps_zero_psiGt, coe_blueSteps_zero_psiGt, coe_blueSteps_one_psiGt]; exact hinv.1
  · rw [coe_blueSteps_one_psiGt, coe_blueSteps_zero_psiGt, coe_blueSteps_one_psiGt]; exact hinv.2

@[simp, grind =] theorem psiGt_psiGt {a c e : ℕ} (hca : c < a) (D : KDyckPath ![a, c, e]) :
    psiGt hca (psiGt hca D) = D :=
  psiGt_involutive hca D

/-- Under `c < a`, `psiGt hca` sends the bounce of `D` to the area of `psiGt hca D`. -/
@[simp, grind =] theorem area_psiGt {a c e : ℕ} (hca : c < a) (D : KDyckPath ![a, c, e]) :
    (psiGt hca D).area = D.bounce := by
  obtain ⟨hb0, hb01, _⟩ := D.blueSteps_three_bounds
  apply Nat.cast_injective (R := ℤ)
  rw [area_three_eq_blueSteps, bounce_three_eq_three_cases, coe_blueSteps_zero_psiGt,
    coe_blueSteps_one_psiGt, psiGtCoords_eq_int, rat_ceil_div_two]
  split_ifs <;> dsimp only <;> omega

/-- Under `c < a`, `psiGt hca` sends the area of `D` to the bounce of `psiGt hca D`. -/
@[simp, grind =] theorem bounce_psiGt {a c e : ℕ} (hca : c < a) (D : KDyckPath ![a, c, e]) :
    (psiGt hca D).bounce = D.area := by
  simpa only [psiGt_psiGt] using (area_psiGt hca (psiGt hca D)).symm

/-! ### Unified Involution and Bijective Proof of $q,t$-Symmetry -/

/-- Unified statistic-swapping self-inverse equivalence on `KDyckPath ![a, c, e]` combining
`phiLe` (`a ≤ c`) and `psiGt` (`c < a`). -/
def qtInvolutionThree (a c e : ℕ) : KDyckPath ![a, c, e] ≃ KDyckPath ![a, c, e] :=
  Function.Involutive.toPerm
    (fun D : KDyckPath ![a, c, e] ↦
      if hac : a ≤ c then phiLe hac D else psiGt (Nat.lt_of_not_ge hac) D)
    (fun D ↦ by
      split_ifs with hac
      · exact phiLe_involutive hac D
      · exact psiGt_involutive (Nat.lt_of_not_ge hac) D)

/-- Definitional formula for `qtInvolutionThree`. -/
theorem qtInvolutionThree_def (a c e : ℕ) :
    qtInvolutionThree a c e =
      Function.Involutive.toPerm
        (fun D : KDyckPath ![a, c, e] ↦
          if hac : a ≤ c then phiLe hac D else psiGt (Nat.lt_of_not_ge hac) D)
        (fun D ↦ by
          split_ifs with hac
          · exact phiLe_involutive hac D
          · exact psiGt_involutive (Nat.lt_of_not_ge hac) D) := rfl

/-- When `a ≤ c`, `qtInvolutionThree a c e` agrees with `phiLe hac`. -/
theorem qtInvolutionThree_apply_of_le {a c e : ℕ} (hac : a ≤ c) (D : KDyckPath ![a, c, e]) :
    qtInvolutionThree a c e D = phiLe hac D := by
  change (if hac' : a ≤ c then phiLe hac' D else psiGt (Nat.lt_of_not_ge hac') D) = phiLe hac D
  split_ifs; rfl

/-- When `c < a`, `qtInvolutionThree a c e` agrees with `psiGt hca`. -/
theorem qtInvolutionThree_apply_of_gt {a c e : ℕ} (hca : c < a) (D : KDyckPath ![a, c, e]) :
    qtInvolutionThree a c e D = psiGt hca D := by
  change (if hac' : a ≤ c then phiLe hac' D else psiGt (Nat.lt_of_not_ge hac') D) = psiGt hca D
  split_ifs with hac'
  · exact absurd hac' (Nat.not_le_of_gt hca)
  · rfl

/-- `qtInvolutionThree a c e` equals its own inverse equivalence. -/
@[simp, grind =] theorem qtInvolutionThree_symm (a c e : ℕ) :
    (qtInvolutionThree a c e).symm = qtInvolutionThree a c e :=
  Equiv.ext fun _ ↦ rfl

/-- `qtInvolutionThree a c e` is involutive on `KDyckPath ![a, c, e]`. -/
theorem qtInvolutionThree_involutive (a c e : ℕ) :
    Function.Involutive (qtInvolutionThree a c e) := fun D ↦ by
  rcases le_or_gt a c with hac | hca
  · rw [qtInvolutionThree_apply_of_le hac, qtInvolutionThree_apply_of_le hac, phiLe_phiLe]
  · rw [qtInvolutionThree_apply_of_gt hca, qtInvolutionThree_apply_of_gt hca, psiGt_psiGt]

@[simp, grind =] theorem qtInvolutionThree_apply_apply (a c e : ℕ) (D : KDyckPath ![a, c, e]) :
    qtInvolutionThree a c e (qtInvolutionThree a c e D) = D :=
  qtInvolutionThree_involutive a c e D

/-- `qtInvolutionThree a c e` sends the bounce of `D` to the area of its image. -/
@[simp, grind =] theorem area_qtInvolutionThree (a c e : ℕ) (D : KDyckPath ![a, c, e]) :
    (qtInvolutionThree a c e D).area = D.bounce := by
  rcases le_or_gt a c with hac | hca
  · rw [qtInvolutionThree_apply_of_le hac, area_phiLe]
  · rw [qtInvolutionThree_apply_of_gt hca, area_psiGt]

/-- `qtInvolutionThree a c e` sends the area of `D` to the bounce of its image. -/
@[simp, grind =] theorem bounce_qtInvolutionThree (a c e : ℕ) (D : KDyckPath ![a, c, e]) :
    (qtInvolutionThree a c e D).bounce = D.area := by
  rcases le_or_gt a c with hac | hca
  · rw [qtInvolutionThree_apply_of_le hac, bounce_phiLe]
  · rw [qtInvolutionThree_apply_of_gt hca, bounce_psiGt]

/-- Direct bijective proof of $q,t$-symmetry $C_{(a,c,e)}(q, t) = C_{(a,c,e)}(t, q)$ over any
commutative semiring `R` via the statistic-swapping involution `qtInvolutionThree`. -/
theorem qtCatalanVec_three_symm_bijective {R : Type*} [CommSemiring R] (a c e : ℕ) (q t : R) :
    qtCatalanVec ![a, c, e] q t = qtCatalanVec ![a, c, e] t q := by
  rw [qtCatalanVec_def, qtCatalanVec_def, ← Equiv.sum_comp (qtInvolutionThree a c e)]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [area_qtInvolutionThree, bounce_qtInvolutionThree, mul_comm]

end Papers.arxiv_2104_04338
