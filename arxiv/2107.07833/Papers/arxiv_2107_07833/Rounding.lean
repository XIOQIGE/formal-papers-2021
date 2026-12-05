module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Boolean functions on $S_n$
   which are nearly linear", arXiv:2107.07833, https://arxiv.org/abs/2107.07833, DOI:
   https://doi.org/10.19086/da.30186. Original paper copyright (c) 2021 Yuval Filmus, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.SpectralDecomposition

/-!
# Pointwise Distance and Nearest-Element Rounding Operators

Pointwise Euclidean distance and nearest-element rounding operators onto $\{0, 1\}$,
$\{0, \pm 1\}$, and $\mathbb{Z}$, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_07833.distZeroOne`, `Papers.arxiv_2107_07833.roundZeroOne`,
  `Papers.arxiv_2107_07833.abs_sub_roundZeroOne`,
  `Papers.arxiv_2107_07833.distZeroOne_sq_le_two_mul`,
  `Papers.arxiv_2107_07833.one_le_distZeroOne_sq_of_int`,
  `Papers.arxiv_2107_07833.distZeroOne_natCast_sq_le_mul_sub_one`: Euclidean distance and
  nearest-point rounding onto $\{0, 1\}$, Lipschitz bounds, and integer/natural quadratic margin
  inequalities.
- `Papers.arxiv_2107_07833.distZeroOneNegOne`,
  `Papers.arxiv_2107_07833.roundZeroOneNegOne`,
  `Papers.arxiv_2107_07833.abs_sub_roundZeroOneNegOne`,
  `Papers.arxiv_2107_07833.distZeroOneNegOne_sub_of_distZeroOne_le`,
  `Papers.arxiv_2107_07833.roundZeroOneNegOne_eq_zero_iff_of_dist_le`: distance and rounding
  onto $\{0, \pm 1\}$.
- `Papers.arxiv_2107_07833.roundInt`, `Papers.arxiv_2107_07833.distInt`,
  `Papers.arxiv_2107_07833.roundInt_add_intCast`,
  `Papers.arxiv_2107_07833.abs_sub_roundInt_le_half`,
  `Papers.arxiv_2107_07833.abs_sub_roundInt_le`,
  `Papers.arxiv_2107_07833.abs_sub_roundInt_le_distZeroOne_add_int`,
  `Papers.arxiv_2107_07833.eq_roundInt_of_abs_sub_lt_half`: nearest-integer rounding and
  distance to $\mathbb{Z}$ on $\mathbb{R}$.

## Source correspondence

- `filmus2021.tex` (`arXiv:2107.07833`):
  - Section 1 Notation (`\dist`, `\round`): `Papers.arxiv_2107_07833.distZeroOne`,
    `Papers.arxiv_2107_07833.roundZeroOne`, `Papers.arxiv_2107_07833.distZeroOneNegOne`,
    `Papers.arxiv_2107_07833.roundZeroOneNegOne`, `Papers.arxiv_2107_07833.roundInt`,
    `Papers.arxiv_2107_07833.distInt`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2107_07833

open BooleanFunction

/-! ### Pointwise Distance and Rounding onto $\{0, 1\}$ -/

section DistRoundZeroOne

/-- Euclidean distance $\mathrm{dist}(x, \{0, 1\}) := \min(|x|, |x - 1|)$ from $x \in \mathbb{R}$
to $\{0, 1\}$. -/
def distZeroOne (x : ℝ) : ℝ := min |x| |x - 1|

/-- Definitional unfolding of `distZeroOne`. -/
theorem distZeroOne_def (x : ℝ) : distZeroOne x = min |x| |x - 1| := by rfl

/-- Nearest-point rounding $\mathrm{round}(x, \{0, 1\})$ sending $x \le 1 / 2$ to $0$ and
$x > 1 / 2$ to $1$. -/
def roundZeroOne (x : ℝ) : ℝ := if x ≤ 1 / 2 then 0 else 1

/-- Definitional unfolding of `roundZeroOne`. -/
theorem roundZeroOne_def (x : ℝ) : roundZeroOne x = if x ≤ 1 / 2 then 0 else 1 := by rfl

/-- Distance to $\{0, 1\}$ is nonnegative. -/
theorem distZeroOne_nonneg (x : ℝ) : 0 ≤ distZeroOne x := by
  rw [distZeroOne_def]
  exact le_min (abs_nonneg x) (abs_nonneg (x - 1))

@[simp, grind =] lemma distZeroOne_zero : distZeroOne 0 = 0 := by rw [distZeroOne_def]; simp

@[simp, grind =] lemma distZeroOne_one : distZeroOne 1 = 0 := by rw [distZeroOne_def]; simp

@[simp, grind =] lemma distZeroOne_one_sub (x : ℝ) : distZeroOne (1 - x) = distZeroOne x := by
  rw [distZeroOne_def, distZeroOne_def, abs_sub_comm 1 x,
    show 1 - x - 1 = -x by ring, abs_neg, min_comm]

@[simp, grind =] lemma distZeroOne_eq_zero_iff {x : ℝ} : distZeroOne x = 0 ↔ x = 0 ∨ x = 1 := by
  rw [distZeroOne_def, le_antisymm_iff]
  simp only [le_min (abs_nonneg x) (abs_nonneg (x - 1)), and_true, min_le_iff, abs_nonpos_iff,
    sub_eq_zero]

lemma distZeroOne_le_abs (x : ℝ) : distZeroOne x ≤ |x| := by
  rw [distZeroOne_def]; exact min_le_left _ _

lemma distZeroOne_le_abs_sub_one (x : ℝ) : distZeroOne x ≤ |x - 1| := by
  rw [distZeroOne_def]; exact min_le_right _ _

/-- For any $b \in \{0, 1\}$, $\mathrm{dist}(x, \{0, 1\}) \le |x - b|$. -/
theorem distZeroOne_le_abs_sub_of_mem {x b : ℝ} (hb : b = 0 ∨ b = 1) :
    distZeroOne x ≤ |x - b| := by
  rcases hb with rfl | rfl <;> [rw [sub_zero]; skip]
  · exact distZeroOne_le_abs x
  · exact distZeroOne_le_abs_sub_one x

/-- Triangle inequality $\mathrm{dist}(x, \{0, 1\}) \le \mathrm{dist}(y, \{0, 1\}) + |x - y|$. -/
theorem distZeroOne_le_add_abs_sub (x y : ℝ) : distZeroOne x ≤ distZeroOne y + |x - y| := by
  rw [distZeroOne_def, distZeroOne_def]
  rcases min_cases |y| |y - 1| with ⟨hy, _⟩ | ⟨hy, _⟩
  · rw [hy]; exact (min_le_left _ _).trans (by simpa [add_comm |y|] using abs_sub_le x y 0)
  · rw [hy]; exact (min_le_right _ _).trans
      ((le_of_eq (by ring_nf : |x - 1| = |(x - y) + (y - 1)|)).trans
        ((abs_add_le (x - y) (y - 1)).trans_eq (add_comm _ _)))

/-- The distance function $\mathrm{dist}(\cdot, \{0, 1\})$ is $1$-Lipschitz on $\mathbb{R}$. -/
theorem abs_distZeroOne_sub_le (x y : ℝ) : |distZeroOne x - distZeroOne y| ≤ |x - y| := by
  rw [abs_sub_le_iff]; refine ⟨by linarith [distZeroOne_le_add_abs_sub x y], ?_⟩
  have hyx := distZeroOne_le_add_abs_sub y x; rw [abs_sub_comm y x] at hyx; linarith

/-- Perturbation bound $\mathrm{dist}(x + y, \{0, 1\}) \le \mathrm{dist}(x, \{0, 1\}) + |y|$. -/
theorem distZeroOne_add_le (x y : ℝ) : distZeroOne (x + y) ≤ distZeroOne x + |y| := by
  simpa only [add_sub_cancel_left] using distZeroOne_le_add_abs_sub (x + y) x

/-- Quadratic triangle inequality
$\mathrm{dist}(x, \{0, 1\})^2 \le 2\,\mathrm{dist}(y, \{0, 1\})^2 + 2\,(x - y)^2$. -/
theorem distZeroOne_sq_le_two_mul (x y : ℝ) :
    distZeroOne x ^ 2 ≤ 2 * distZeroOne y ^ 2 + 2 * (x - y) ^ 2 := by
  have hsq := pow_le_pow_left₀ (distZeroOne_nonneg x) (distZeroOne_le_add_abs_sub x y) 2
  nlinarith [sq_nonneg (distZeroOne y - |x - y|), sq_abs (x - y)]

@[simp, grind =] lemma roundZeroOne_zero : roundZeroOne 0 = 0 := by
  rw [roundZeroOne_def]; norm_num

@[simp, grind =] lemma roundZeroOne_one : roundZeroOne 1 = 1 := by
  rw [roundZeroOne_def]; norm_num

/-- Every rounded value $\mathrm{round}(x, \{0, 1\})$ lies in $\{0, 1\}$. -/
theorem roundZeroOne_mem (x : ℝ) : roundZeroOne x = 0 ∨ roundZeroOne x = 1 := by
  rw [roundZeroOne_def]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Composing any real-valued function with `roundZeroOne` produces a $\{0, 1\}$-valued
function. -/
theorem isBooleanValued_comp_roundZeroOne {α : Type*} (f : α → ℝ) :
    IsBooleanValued (fun x ↦ roundZeroOne (f x)) :=
  isBooleanValued_iff.mpr fun x ↦ roundZeroOne_mem (f x)

/-- Nearest-point identity $|x - \mathrm{round}(x, \{0, 1\})| = \mathrm{dist}(x, \{0, 1\})$. -/
@[simp, grind =] theorem abs_sub_roundZeroOne (x : ℝ) :
    |x - roundZeroOne x| = distZeroOne x := by
  rw [roundZeroOne_def, distZeroOne_def]; split_ifs with h <;>
    [rw [sub_zero, eq_comm, min_eq_left_iff]; rw [eq_comm, min_eq_right_iff]] <;>
    (rcases abs_cases x with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases (x - 1) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith)

/-- Squared rounding error
$(x - \mathrm{round}(x, \{0, 1\}))^2 = \mathrm{dist}(x, \{0, 1\})^2$. -/
@[simp, grind =] theorem sub_roundZeroOne_sq (x : ℝ) :
    (x - roundZeroOne x) ^ 2 = distZeroOne x ^ 2 := by
  rw [← sq_abs (x - roundZeroOne x), abs_sub_roundZeroOne]

/-- Squared optimality $(x - \mathrm{round}(x, \{0, 1\}))^2 \le (x - b)^2$ for
$b \in \{0, 1\}$. -/
theorem sub_roundZeroOne_sq_le_of_mem {x b : ℝ} (hb : b = 0 ∨ b = 1) :
    (x - roundZeroOne x) ^ 2 ≤ (x - b) ^ 2 := by
  rw [sub_roundZeroOne_sq, ← sq_abs (x - b)]
  exact pow_le_pow_left₀ (distZeroOne_nonneg x) (distZeroOne_le_abs_sub_of_mem hb) 2

/-- Rounding sends every $x < 1 / 2$ to $0$. -/
theorem roundZeroOne_eq_zero_of_lt_half {x : ℝ} (hx : x < 1 / 2) : roundZeroOne x = 0 := by
  rw [roundZeroOne_def]; split_ifs <;> first | rfl | linarith

/-- Rounding sends every $x > 1 / 2$ to $1$. -/
theorem roundZeroOne_eq_one_of_half_lt {x : ℝ} (hx : 1 / 2 < x) : roundZeroOne x = 1 := by
  rw [roundZeroOne_def]; split_ifs <;> first | rfl | linarith

/-- Equivariance under $x \mapsto 1 - x$ away from $1 / 2$: if
$\mathrm{dist}(x, \{0, 1\}) < 1 / 2$, then
$\mathrm{round}(1 - x, \{0, 1\}) = 1 - \mathrm{round}(x, \{0, 1\})$. -/
theorem roundZeroOne_one_sub_of_distZeroOne_lt_half {x : ℝ} (hx : distZeroOne x < 1 / 2) :
    roundZeroOne (1 - x) = 1 - roundZeroOne x := by
  have hne : x ≠ 1 / 2 := by rintro rfl; rw [distZeroOne_def] at hx; norm_num at hx
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [roundZeroOne_eq_zero_of_lt_half hlt, roundZeroOne_eq_one_of_half_lt (by linarith),
      sub_zero]
  · rw [roundZeroOne_eq_one_of_half_lt hgt, roundZeroOne_eq_zero_of_lt_half (by linarith),
      sub_self]

/-- Any $x$ strictly within $1 / 2$ of $b \in \{0, 1\}$ rounds to $b$. -/
theorem roundZeroOne_eq_of_mem_zero_one_of_abs_sub_lt_half {x b : ℝ} (hb : b = 0 ∨ b = 1)
    (h : |x - b| < 1 / 2) : roundZeroOne x = b := by
  rcases hb with rfl | rfl
  · exact roundZeroOne_eq_zero_of_lt_half (by linarith [(abs_lt.mp h).2])
  · exact roundZeroOne_eq_one_of_half_lt (by linarith [(abs_lt.mp h).1])

/-- Any integer $z \notin \{0, 1\}$ satisfies $1 \le \mathrm{dist}(z, \{0, 1\})^2$. -/
theorem one_le_distZeroOne_sq_of_int {z : ℤ} (hz : (z : ℝ) ≠ 0 ∧ (z : ℝ) ≠ 1) :
    1 ≤ distZeroOne (z : ℝ) ^ 2 := by
  have hz0 : z ≠ 0 := fun h ↦ hz.1 (by simp [h])
  have hz1 : z ≠ 1 := fun h ↦ hz.2 (by simp [h])
  have hle1 : 1 ≤ distZeroOne (z : ℝ) := by
    rw [distZeroOne_def, le_min_iff]
    rcases show z ≤ -1 ∨ 2 ≤ z by omega with hneg | hpos
    · have hzr : (z : ℝ) ≤ -1 := by exact_mod_cast hneg
      exact ⟨by linarith [neg_le_abs (z : ℝ)], by linarith [neg_le_abs ((z : ℝ) - 1)]⟩
    · have hzr : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hpos
      exact ⟨by linarith [le_abs_self (z : ℝ)], by linarith [le_abs_self ((z : ℝ) - 1)]⟩
  nlinarith

/-- For every natural number $z \in \mathbb{N}$, $\mathrm{dist}(z, \{0, 1\})^2 \le z(z - 1)$. -/
theorem distZeroOne_natCast_sq_le_mul_sub_one (z : ℕ) :
    distZeroOne (z : ℝ) ^ 2 ≤ (z : ℝ) * ((z : ℝ) - 1) := by
  rcases z with _ | _ | n
  · simp
  · simp
  · have hge1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
    have hle : distZeroOne ((n + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) - 1 :=
      (distZeroOne_le_abs_sub_one _).trans_eq (abs_of_nonneg (by linarith))
    nlinarith [pow_le_pow_left₀ (distZeroOne_nonneg _) hle 2]

/-- Rounding a natural number $z \in \mathbb{N}$ to $\{0, 1\}$ yields $0$ for $z = 0$ and $1$ for
$z \ge 1$. -/
theorem roundZeroOne_natCast_eq_min (z : ℕ) :
    roundZeroOne (z : ℝ) = if z = 0 then 0 else 1 := by
  rcases z with _ | n
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    exact roundZeroOne_eq_one_of_half_lt (by linarith)

end DistRoundZeroOne

/-! ### Pointwise Distance and Rounding onto $\{0, \pm 1\}$ and $\mathbb{Z}$ -/

section DistRoundSignedAndInt

/-- Euclidean distance $\mathrm{dist}(x, \{0, \pm 1\}) := \min(|x|, \min(|x - 1|, |x + 1|))$ from
$x \in \mathbb{R}$ to $\{-1, 0, 1\}$. -/
def distZeroOneNegOne (x : ℝ) : ℝ := min |x| (min |x - 1| |x + 1|)

/-- Definitional unfolding of `distZeroOneNegOne`. -/
theorem distZeroOneNegOne_def (x : ℝ) :
    distZeroOneNegOne x = min |x| (min |x - 1| |x + 1|) := by rfl

/-- Nearest-point integer rounding $\mathrm{round}(x, \{0, \pm 1\}) \in \{-1, 0, 1\}$. -/
def roundZeroOneNegOne (x : ℝ) : ℤ :=
  if x < -1 / 2 then -1 else if 1 / 2 < x then 1 else 0

/-- Definitional unfolding of `roundZeroOneNegOne`. -/
theorem roundZeroOneNegOne_def (x : ℝ) :
    roundZeroOneNegOne x = if x < -1 / 2 then -1 else if 1 / 2 < x then 1 else 0 := by rfl

/-- Nearest-integer rounding $\mathrm{round}(x, \mathbb{Z}) := \lfloor x + 1 / 2 \rfloor$. -/
def roundInt (x : ℝ) : ℤ := ⌊x + 1 / 2⌋

/-- Definitional unfolding of `roundInt`. -/
theorem roundInt_def (x : ℝ) : roundInt x = ⌊x + 1 / 2⌋ := by rfl

/-- Euclidean distance $\mathrm{dist}(x, \mathbb{Z}) := |x - \mathrm{round}(x, \mathbb{Z})|$ from
$x \in \mathbb{R}$ to $\mathbb{Z}$. -/
def distInt (x : ℝ) : ℝ := |x - (roundInt x : ℝ)|

/-- Definitional unfolding of `distInt`. -/
theorem distInt_def (x : ℝ) : distInt x = |x - (roundInt x : ℝ)| := by rfl

/-- Distance to $\{0, \pm 1\}$ is nonnegative. -/
theorem distZeroOneNegOne_nonneg (x : ℝ) : 0 ≤ distZeroOneNegOne x := by
  rw [distZeroOneNegOne_def]
  exact le_min (abs_nonneg x) (le_min (abs_nonneg (x - 1)) (abs_nonneg (x + 1)))

@[simp, grind =] lemma distZeroOneNegOne_zero : distZeroOneNegOne 0 = 0 := by
  rw [distZeroOneNegOne_def]; simp

@[simp, grind =] lemma distZeroOneNegOne_one : distZeroOneNegOne 1 = 0 := by
  rw [distZeroOneNegOne_def]; simp

@[grind =] lemma distZeroOneNegOne_neg_one : distZeroOneNegOne (-1) = 0 := by
  rw [distZeroOneNegOne_def]; simp

@[simp, grind =] lemma distZeroOneNegOne_neg (x : ℝ) :
    distZeroOneNegOne (-x) = distZeroOneNegOne x := by
  rw [distZeroOneNegOne_def, distZeroOneNegOne_def, abs_neg,
    show -x - 1 = -(x + 1) by ring, show -x + 1 = -(x - 1) by ring, abs_neg, abs_neg,
    min_comm |x + 1| |x - 1|]

@[simp, grind =] lemma distZeroOneNegOne_eq_zero_iff {x : ℝ} :
    distZeroOneNegOne x = 0 ↔ x = 0 ∨ x = 1 ∨ x = -1 := by
  rw [distZeroOneNegOne_def, le_antisymm_iff]
  have hnn : 0 ≤ min |x| (min |x - 1| |x + 1|) :=
    le_min (abs_nonneg x) (le_min (abs_nonneg (x - 1)) (abs_nonneg (x + 1)))
  simp only [hnn, and_true, min_le_iff, abs_nonpos_iff, sub_eq_zero, add_eq_zero_iff_eq_neg]

@[simp, grind =] lemma roundZeroOneNegOne_zero : roundZeroOneNegOne 0 = 0 := by
  rw [roundZeroOneNegOne_def]; norm_num

@[simp, grind =] lemma roundZeroOneNegOne_one : roundZeroOneNegOne 1 = 1 := by
  rw [roundZeroOneNegOne_def]; norm_num

@[grind =] lemma roundZeroOneNegOne_neg_one : roundZeroOneNegOne (-1) = -1 := by
  rw [roundZeroOneNegOne_def]; norm_num

@[simp, grind =] lemma roundZeroOneNegOne_neg (x : ℝ) :
    roundZeroOneNegOne (-x) = -roundZeroOneNegOne x := by
  rw [roundZeroOneNegOne_def, roundZeroOneNegOne_def]; split_ifs <;> first | decide | linarith

/-- Every rounded value $\mathrm{round}(x, \{0, \pm 1\})$ belongs to $\{-1, 0, 1\}$. -/
theorem roundZeroOneNegOne_mem (x : ℝ) :
    roundZeroOneNegOne x = -1 ∨ roundZeroOneNegOne x = 0 ∨ roundZeroOneNegOne x = 1 := by
  rw [roundZeroOneNegOne_def]
  split_ifs <;> [exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl)]

/-- Every rounded value $\mathrm{round}(x, \{0, \pm 1\})$ has integer absolute value at most
$1$. -/
theorem abs_roundZeroOneNegOne_le_one (x : ℝ) : |roundZeroOneNegOne x| ≤ 1 := by
  rcases roundZeroOneNegOne_mem x with h | h | h <;> rw [h] <;> norm_num

/-- For every $d \in \{-1, 0, 1\}$, $\mathrm{dist}(x, \{0, \pm 1\}) \le |x - d|$. -/
theorem distZeroOneNegOne_le_abs_sub {x : ℝ} {d : ℤ} (hd : d = -1 ∨ d = 0 ∨ d = 1) :
    distZeroOneNegOne x ≤ |x - (d : ℝ)| := by
  rw [distZeroOneNegOne_def]; rcases hd with rfl | rfl | rfl <;> simp [sub_neg_eq_add]

private lemma abs_triple_ineq (x : ℝ) :
    (x < -1 / 2 → |x + 1| ≤ |x| ∧ |x + 1| ≤ |x - 1|) ∧
    (1 / 2 < x → |x - 1| ≤ |x| ∧ |x - 1| ≤ |x + 1|) ∧
    (¬ x < -1 / 2 → ¬ 1 / 2 < x → |x| ≤ |x - 1| ∧ |x| ≤ |x + 1|) := by
  rcases abs_cases x with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (x - 1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (x + 1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    exact ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ ⟨by linarith, by linarith⟩,
      fun _ _ ↦ ⟨by linarith, by linarith⟩⟩

/-- Nearest-point identity
$|x - \mathrm{round}(x, \{0, \pm 1\})| = \mathrm{dist}(x, \{0, \pm 1\})$. -/
@[simp, grind =] theorem abs_sub_roundZeroOneNegOne (x : ℝ) :
    |x - (roundZeroOneNegOne x : ℝ)| = distZeroOneNegOne x := by
  obtain ⟨hn, hp, hm⟩ := abs_triple_ineq x
  rw [roundZeroOneNegOne_def, distZeroOneNegOne_def]; split_ifs with h1 h2
  · obtain ⟨ha, hb⟩ := hn h1; simp [sub_neg_eq_add, min_eq_right hb, min_eq_right ha]
  · obtain ⟨ha, hb⟩ := hp h2; simp [min_eq_left hb, min_eq_right ha]
  · obtain ⟨ha, hb⟩ := hm h1 h2; simp [min_eq_left (le_min ha hb)]

/-- Squared rounding error
$(x - \mathrm{round}(x, \{0, \pm 1\}))^2 = \mathrm{dist}(x, \{0, \pm 1\})^2$. -/
@[simp, grind =] theorem sub_roundZeroOneNegOne_sq (x : ℝ) :
    (x - (roundZeroOneNegOne x : ℝ)) ^ 2 = distZeroOneNegOne x ^ 2 := by
  rw [← sq_abs (x - (roundZeroOneNegOne x : ℝ)), abs_sub_roundZeroOneNegOne]

/-- Squared optimality $(x - \mathrm{round}(x, \{0, \pm 1\}))^2 \le (x - d)^2$ for
$d \in \{-1, 0, 1\}$. -/
theorem sub_roundZeroOneNegOne_sq_le_of_mem {x : ℝ} {d : ℤ} (hd : d = -1 ∨ d = 0 ∨ d = 1) :
    (x - (roundZeroOneNegOne x : ℝ)) ^ 2 ≤ (x - (d : ℝ)) ^ 2 := by
  rw [sub_roundZeroOneNegOne_sq, ← sq_abs (x - (d : ℝ))]
  exact pow_le_pow_left₀ (distZeroOneNegOne_nonneg x) (distZeroOneNegOne_le_abs_sub hd) 2

/-- Triangle inequality
$\mathrm{dist}(x, \{0, \pm 1\}) \le \mathrm{dist}(y, \{0, \pm 1\}) + |x - y|$. -/
theorem distZeroOneNegOne_le_add_abs_sub (x y : ℝ) :
    distZeroOneNegOne x ≤ distZeroOneNegOne y + |x - y| := by
  have hd := distZeroOneNegOne_le_abs_sub (x := x) (roundZeroOneNegOne_mem y)
  have htri : |x - (roundZeroOneNegOne y : ℝ)| ≤
      |y - (roundZeroOneNegOne y : ℝ)| + |x - y| := by
    calc |x - (roundZeroOneNegOne y : ℝ)|
        = |(y - (roundZeroOneNegOne y : ℝ)) + (x - y)| := by ring_nf
      _ ≤ |y - (roundZeroOneNegOne y : ℝ)| + |x - y| := abs_add_le _ _
  rw [abs_sub_roundZeroOneNegOne] at htri
  exact hd.trans htri

/-- Difference of two reals within $\varepsilon$ of $\{0, 1\}$ lies within $2\varepsilon$ of
$\{0, \pm 1\}$. -/
theorem distZeroOneNegOne_sub_of_distZeroOne_le {x y ε : ℝ} (hx : distZeroOne x ≤ ε)
    (hy : distZeroOne y ≤ ε) : distZeroOneNegOne (x - y) ≤ 2 * ε := by
  have hx' : |x - roundZeroOne x| ≤ ε := (abs_sub_roundZeroOne x).trans_le hx
  have hy' : |y - roundZeroOne y| ≤ ε := (abs_sub_roundZeroOne y).trans_le hy
  have htri : |(x - y) - (roundZeroOne x - roundZeroOne y)| ≤ 2 * ε :=
    (le_of_eq (by ring_nf :
      |(x - y) - (roundZeroOne x - roundZeroOne y)| =
        |(x - roundZeroOne x) - (y - roundZeroOne y)|)).trans
      ((abs_sub _ _).trans (by linarith))
  rcases roundZeroOne_mem x with hb1 | hb1 <;> rcases roundZeroOne_mem y with hb2 | hb2
  · exact (distZeroOneNegOne_le_abs_sub (d := 0) (Or.inr (Or.inl rfl))).trans
      (by simpa [hb1, hb2] using htri)
  · exact (distZeroOneNegOne_le_abs_sub (d := -1) (Or.inl rfl)).trans
      (by simpa [hb1, hb2] using htri)
  · exact (distZeroOneNegOne_le_abs_sub (d := 1) (Or.inr (Or.inr rfl))).trans
      (by simpa [hb1, hb2] using htri)
  · exact (distZeroOneNegOne_le_abs_sub (d := 0) (Or.inr (Or.inl rfl))).trans
      (by simpa [hb1, hb2] using htri)

/-- When $\varepsilon < 1 / 4$ and $\mathrm{dist}(x, \{0, \pm 1\}) \le 2\varepsilon$, $x$ rounds
to $0$ in $\{0, \pm 1\}$ if and only if $|x| \le 2\varepsilon$. -/
theorem roundZeroOneNegOne_eq_zero_iff_of_dist_le {x ε : ℝ} (hε : ε < 1 / 4)
    (hd : distZeroOneNegOne x ≤ 2 * ε) :
    roundZeroOneNegOne x = 0 ↔ |x| ≤ 2 * ε := by
  refine ⟨fun h0 ↦ ?_, fun habs ↦ ?_⟩
  · have habs := abs_sub_roundZeroOneNegOne x
    rw [h0, Int.cast_zero, sub_zero] at habs; exact habs.trans_le hd
  · obtain ⟨hl, hu⟩ := abs_le.mp habs
    rw [roundZeroOneNegOne_def]; split_ifs <;> first | rfl | linarith

@[simp, grind =] lemma roundInt_zero : roundInt 0 = 0 := by
  rw [roundInt_def, zero_add]; exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩

@[simp, grind =] lemma roundInt_intCast (z : ℤ) : roundInt (z : ℝ) = z := by
  rw [roundInt_def]; exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

/-- Equivariance of nearest-integer rounding under integer shifts:
$\mathrm{round}(x + z, \mathbb{Z}) = \mathrm{round}(x, \mathbb{Z}) + z$. -/
@[simp, grind =] theorem roundInt_add_intCast (x : ℝ) (z : ℤ) :
    roundInt (x + (z : ℝ)) = roundInt x + z := by
  rw [roundInt_def, roundInt_def, show x + (z : ℝ) + 1 / 2 = x + 1 / 2 + (z : ℝ) by ring,
    Int.floor_add_intCast]

/-- Equivariance of nearest-integer rounding under integer subtraction:
$\mathrm{round}(x - z, \mathbb{Z}) = \mathrm{round}(x, \mathbb{Z}) - z$. -/
@[simp, grind =] theorem roundInt_sub_intCast (x : ℝ) (z : ℤ) :
    roundInt (x - (z : ℝ)) = roundInt x - z := by
  rw [sub_eq_add_neg, ← Int.cast_neg, roundInt_add_intCast, sub_eq_add_neg]

/-- Rounding to the nearest integer leaves an error of absolute value at most $1 / 2$. -/
theorem abs_sub_roundInt_le_half (x : ℝ) : |x - (roundInt x : ℝ)| ≤ 1 / 2 := by
  rw [roundInt_def, abs_le]
  exact ⟨by linarith [Int.floor_le (x + 1 / 2)], by linarith [Int.lt_floor_add_one (x + 1 / 2)]⟩

/-- Optimality of `roundInt`: for every $z \in \mathbb{Z}$,
$|x - \mathrm{round}(x, \mathbb{Z})| \le |x - z|$. -/
theorem abs_sub_roundInt_le (x : ℝ) (z : ℤ) :
    |x - (roundInt x : ℝ)| ≤ |x - (z : ℝ)| := by
  let r := roundInt x
  have hhalf : |x - (r : ℝ)| ≤ 1 / 2 := abs_sub_roundInt_le_half x
  rcases lt_trichotomy z r with hlt | rfl | hgt
  · have hzr : (z : ℝ) ≤ (r : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    have hr_le : (r : ℝ) ≤ x + 1 / 2 := by dsimp [r]; rw [roundInt_def]; exact Int.floor_le _
    exact hhalf.trans ((by linarith : (1 / 2 : ℝ) ≤ x - (z : ℝ)).trans (le_abs_self _))
  · exact le_rfl
  · have hrz : (r : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hgt
    have hr_gt : x + 1 / 2 < (r : ℝ) + 1 := by
      dsimp [r]; rw [roundInt_def]; exact Int.lt_floor_add_one (x + 1 / 2)
    exact hhalf.trans ((by linarith : (1 / 2 : ℝ) ≤ -(x - (z : ℝ))).trans (neg_le_abs _))

/-- Squared optimality $(x - \mathrm{round}(x, \mathbb{Z}))^2 \le (x - z)^2$ for
$z \in \mathbb{Z}$. -/
theorem sub_roundInt_sq_le (x : ℝ) (z : ℤ) :
    (x - (roundInt x : ℝ)) ^ 2 ≤ (x - (z : ℝ)) ^ 2 := by
  rw [← sq_abs (x - (roundInt x : ℝ)), ← sq_abs (x - (z : ℝ))]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_roundInt_le x z) 2

/-- Integer-shift bound $|e - \mathrm{round}(e, \mathbb{Z})| \le \mathrm{dist}(e + m, \{0, 1\})$
for every $e \in \mathbb{R}$ and $m \in \mathbb{Z}$. -/
theorem abs_sub_roundInt_le_distZeroOne_add_int (e : ℝ) (m : ℤ) :
    |e - (roundInt e : ℝ)| ≤ distZeroOne (e + (m : ℝ)) := by
  rw [distZeroOne_def, le_min_iff]
  exact ⟨by simpa [sub_neg_eq_add] using abs_sub_roundInt_le e (-m),
    (abs_sub_roundInt_le e (1 - m)).trans_eq (by push_cast; ring_nf)⟩

/-- Any $x \in \mathbb{R}$ strictly within $1 / 2$ of an integer $z$ satisfies
$\mathrm{round}(x, \mathbb{Z}) = z$. -/
theorem eq_roundInt_of_abs_sub_lt_half {x : ℝ} {z : ℤ} (h : |x - (z : ℝ)| < 1 / 2) :
    roundInt x = z := by
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  rw [roundInt_def, Int.floor_eq_iff]; exact ⟨by linarith, by linarith⟩

/-- Distance to $\mathbb{Z}$ is nonnegative. -/
theorem distInt_nonneg (x : ℝ) : 0 ≤ distInt x := by
  rw [distInt_def]; exact abs_nonneg _

@[simp, grind =] lemma distInt_zero : distInt 0 = 0 := by rw [distInt_def]; simp

@[simp, grind =] lemma distInt_intCast (z : ℤ) : distInt (z : ℝ) = 0 := by rw [distInt_def]; simp

/-- Periodicity of distance to $\mathbb{Z}$ under integer shifts. -/
@[simp, grind =] theorem distInt_add_intCast (x : ℝ) (z : ℤ) :
    distInt (x + (z : ℝ)) = distInt x := by
  rw [distInt_def, distInt_def, roundInt_add_intCast]; push_cast; ring_nf

/-- Distance to $\mathbb{Z}$ is at most $1 / 2$. -/
theorem distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := by
  rw [distInt_def]; exact abs_sub_roundInt_le_half x

/-- Optimality of `distInt`: for every $z \in \mathbb{Z}$, $\mathrm{dist}(x, \mathbb{Z}) \le
|x - z|$. -/
theorem distInt_le_abs_sub (x : ℝ) (z : ℤ) : distInt x ≤ |x - (z : ℝ)| := by
  rw [distInt_def]; exact abs_sub_roundInt_le x z

/-- Squared optimality $\mathrm{dist}(x, \mathbb{Z})^2 \le (x - z)^2$ for $z \in \mathbb{Z}$. -/
theorem distInt_sq_le (x : ℝ) (z : ℤ) : distInt x ^ 2 ≤ (x - (z : ℝ)) ^ 2 := by
  rw [distInt_def, sq_abs]; exact sub_roundInt_sq_le x z

/-- Integer-shift bound $\mathrm{dist}(e, \mathbb{Z}) \le \mathrm{dist}(e + m, \{0, 1\})$ for
every $e \in \mathbb{R}$ and $m \in \mathbb{Z}$. -/
theorem distInt_le_distZeroOne_add_int (e : ℝ) (m : ℤ) :
    distInt e ≤ distZeroOne (e + (m : ℝ)) := by
  rw [distInt_def]; exact abs_sub_roundInt_le_distZeroOne_add_int e m

/-- Triangle inequality $\mathrm{dist}(x, \mathbb{Z}) \le \mathrm{dist}(y, \mathbb{Z}) +
|x - y|$. -/
theorem distInt_le_add_abs_sub (x y : ℝ) : distInt x ≤ distInt y + |x - y| := by
  refine (distInt_le_abs_sub x (roundInt y)).trans ?_
  calc |x - (roundInt y : ℝ)|
      = |(y - (roundInt y : ℝ)) + (x - y)| := by ring_nf
    _ ≤ |y - (roundInt y : ℝ)| + |x - y| := abs_add_le _ _
    _ = distInt y + |x - y| := by rw [distInt_def]

end DistRoundSignedAndInt

end Papers.arxiv_2107_07833
