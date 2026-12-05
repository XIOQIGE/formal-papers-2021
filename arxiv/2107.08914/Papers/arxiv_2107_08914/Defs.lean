module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. D. Cong, "Semigroup property of
   fractional differential operators and its applications", arXiv:2107.08914,
   https://arxiv.org/abs/2107.08914. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Definitions and Core Calculus for Fractional Differential Operators (`arXiv:2107.08914`)

Formalizes the closed-interval Riemann–Liouville fractional integral $J_a^\alpha$ (with
$J_a^0 = \mathrm{id}$), Riemann–Liouville fractional derivative ${}^{RL}D_a^\alpha$ and its
$L^1$ and continuous differentiability predicates (Definition 1), Caputo fractional derivative
${}^C D_a^\alpha$ via Taylor subtraction $f - T_{m-1}[f; a]$ and its $L^1$ and continuous
differentiability predicates (Definition 2), together with fundamental-theorem, Taylor-remainder,
semigroup, and Miller–Ross commutation lemmas on $[a, b]$.

## Main declarations

- `Papers.arxiv_2107_08914.rlIntegral`: left-sided Riemann–Liouville fractional integral
  $J_a^\alpha$ with $J_a^0 = \mathrm{id}$.
- `Papers.arxiv_2107_08914.rlDerivWithin`,
  `Papers.arxiv_2107_08914.IsContRLDiffOn`, `Papers.arxiv_2107_08914.IsRLDiffOn`:
  Riemann–Liouville fractional derivative on $[a, b]$ and its continuous/$L^1$ differentiability
  predicates.
- `Papers.arxiv_2107_08914.taylorPolyWithin`,
  `Papers.arxiv_2107_08914.caputoDerivWithin`,
  `Papers.arxiv_2107_08914.IsContCaputoDiffOn`, `Papers.arxiv_2107_08914.IsCaputoDiffOn`:
  Taylor polynomial at $a$ within $[a, b]$, Caputo fractional derivative on $[a, b]$, and its
  continuous/$L^1$ differentiability predicates.
- `Papers.arxiv_2107_08914.derivWithin_rlIntegral_eq_rlIntegral_derivWithin`:
  Miller–Ross commutation $D(J_a^\alpha g) = J_a^\alpha(Dg)$ for $g \in C^1([a, b])$ with
  $g(a) = 0$.

## Source correspondence

* `main.tex` (`arXiv:2107.08914`):
  - Section 2 (`\label{sec.preliminaries}`): `rlIntegral`.
  - Definition 1 (`\label{def.RL}`, `main.tex:147-160`): `rlDerivWithin`, `IsRLDiffOn`,
    `IsContRLDiffOn`.
  - Definition 2 (`\label{def.Cap}`, `main.tex:168-182`): `taylorPolyWithin`, `caputoDerivWithin`,
    `IsCaputoDiffOn`, `IsContCaputoDiffOn`.
  - Miller–Ross Theorem 2(b) and Diethelm Lemmas 2.12 and 3.11:
    `derivWithin_rlIntegral_eq_rlIntegral_derivWithin`, `isContCaputoDiffOn_of_contDiffOn_ceil`.

## Formalization notes

* In Definition 2 (`main.tex:169-170`), the preamble writes that ${}^{RL}D_a^\alpha f$ exists and
  belongs to $L_1[a, b]$ before defining ${}^C D_a^\alpha f := {}^{RL}D_a^\alpha(f - T_{m-1}[f;a])$,
  which is a slip for existence of ${}^{RL}D_a^\alpha(f - T_{m-1}[f;a])$.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2107_08914

/-! ### 1. Riemann–Liouville Fractional Integral with $J_a^0 = \mathrm{id}$ -/

section RLIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-sided Riemann–Liouville fractional integral $J_a^\alpha f(x)$ for $\alpha \ge 0$,
taking $J_a^0 = \mathrm{id}$. -/
noncomputable def rlIntegral (α a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  if α = 0 then f x else riemannLiouvilleIntegral α a f x

/-- Definitional unfolding of `rlIntegral`. -/
lemma rlIntegral_def (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    rlIntegral α a f x = if α = 0 then f x else riemannLiouvilleIntegral α a f x := by rfl

/-- At order $\alpha = 0$, `rlIntegral 0 a` is the identity operator. -/
@[simp, grind =] theorem rlIntegral_zero_order (a : ℝ) (f : ℝ → E) (x : ℝ) :
    rlIntegral 0 a f x = f x := by
  simp [rlIntegral_def]

/-- For $\alpha > 0$, `rlIntegral` agrees with `MeasureTheory.riemannLiouvilleIntegral`. -/
theorem rlIntegral_of_pos {α : ℝ} (hα : 0 < α) (a : ℝ) (f : ℝ → E) (x : ℝ) :
    rlIntegral α a f x = riemannLiouvilleIntegral α a f x := by
  simp [rlIntegral_def, hα.ne']

/-- For $\alpha > 0$ and $x \le a$, `rlIntegral α a f x = 0`. -/
theorem rlIntegral_of_le {α a x : ℝ} (hα : 0 < α) (hx : x ≤ a) (f : ℝ → E) :
    rlIntegral α a f x = 0 := by
  rw [rlIntegral_of_pos hα, riemannLiouvilleIntegral_of_le hx]

/-- For $\alpha > 0$, `rlIntegral α a f a = 0`. -/
@[simp, grind =] theorem rlIntegral_same {α : ℝ} (hα : 0 < α) (a : ℝ) (f : ℝ → E) :
    rlIntegral α a f a = 0 :=
  rlIntegral_of_le hα le_rfl f

/-- `rlIntegral` maps the zero function to `0`. -/
@[simp, grind =] theorem rlIntegral_zero (α a x : ℝ) :
    rlIntegral α a (0 : ℝ → E) x = 0 := by
  rw [rlIntegral_def]; split_ifs <;> simp

/-- `rlIntegral` commutes with negation. -/
@[simp, grind =] theorem rlIntegral_neg (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    rlIntegral α a (-f) x = -rlIntegral α a f x := by
  rw [rlIntegral_def, rlIntegral_def]; split_ifs <;> simp

/-- `rlIntegral` commutes with real scalar multiplication. -/
@[simp, grind =] theorem rlIntegral_const_smul (α a c : ℝ) (f : ℝ → E) (x : ℝ) :
    rlIntegral α a (c • f) x = c • rlIntegral α a f x := by
  rw [rlIntegral_def, rlIntegral_def]; split_ifs <;> simp

/-- Locality of `rlIntegral` on `[a, x]`. -/
theorem rlIntegral_congr {α a x : ℝ} {f g : ℝ → E} (h : EqOn f g (Icc a x)) (hax : a ≤ x) :
    rlIntegral α a f x = rlIntegral α a g x := by
  rw [rlIntegral_def, rlIntegral_def]
  split_ifs
  · exact h ⟨hax, le_rfl⟩
  · exact riemannLiouvilleIntegral_congr (h.mono Ioo_subset_Icc_self)

/-- Additivity of `rlIntegral` on functions continuous on `[a, x]`. -/
theorem rlIntegral_add {α a x : ℝ} {f g : ℝ → E} (hα : 0 ≤ α)
    (hf : ContinuousOn f (Icc a x)) (hg : ContinuousOn g (Icc a x)) :
    rlIntegral α a (f + g) x = rlIntegral α a f x + rlIntegral α a g x := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · simp
  · rw [rlIntegral_of_pos hpos, rlIntegral_of_pos hpos, rlIntegral_of_pos hpos]
    exact riemannLiouvilleIntegral_add
      (ContinuousOn.riemannLiouvilleIntegrable hpos hf)
      (ContinuousOn.riemannLiouvilleIntegrable hpos hg)

/-- Subtractivity of `rlIntegral` on functions continuous on `[a, x]`. -/
theorem rlIntegral_sub {α a x : ℝ} {f g : ℝ → E} (hα : 0 ≤ α)
    (hf : ContinuousOn f (Icc a x)) (hg : ContinuousOn g (Icc a x)) :
    rlIntegral α a (f - g) x = rlIntegral α a f x - rlIntegral α a g x := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · simp
  · rw [rlIntegral_of_pos hpos, rlIntegral_of_pos hpos, rlIntegral_of_pos hpos]
    exact riemannLiouvilleIntegral_sub
      (ContinuousOn.riemannLiouvilleIntegrable hpos hf)
      (ContinuousOn.riemannLiouvilleIntegrable hpos hg)

/-- At order $\alpha = 1$, `rlIntegral 1 a f x = ∫ t in Ioo a x, f t`. -/
theorem rlIntegral_one_eq_setIntegral (a : ℝ) (f : ℝ → E) (x : ℝ) :
    rlIntegral 1 a f x = ∫ t in Ioo a x, f t := by
  rw [rlIntegral_of_pos one_pos, riemannLiouvilleIntegral_one]

/-- At order $\alpha = 1$ with $a \le x$, `rlIntegral 1 a f x = ∫ t in a..x, f t`. -/
theorem rlIntegral_one_eq_intervalIntegral {a x : ℝ} (hax : a ≤ x) (f : ℝ → E) :
    rlIntegral 1 a f x = ∫ t in a..x, f t := by
  rw [rlIntegral_one_eq_setIntegral, intervalIntegral.integral_of_le hax,
    integral_Ioc_eq_integral_Ioo]

/-- Continuity of `rlIntegral α a f` on `[a, b]` for $\alpha \ge 0$ and $a \le b$. -/
theorem continuousOn_rlIntegral {α a b : ℝ} {f : ℝ → E} (hα : 0 ≤ α) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (rlIntegral α a f) (Icc a b) := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · exact hf.congr fun x _ ↦ rlIntegral_zero_order a f x
  · refine (continuousOn_riemannLiouvilleIntegral hpos hab hf).congr fun x _ ↦ ?_
    exact rlIntegral_of_pos hpos a f x

/-- Semigroup property of `rlIntegral` for all $\alpha, \beta \ge 0$ on $C([a, b])$. -/
theorem rlIntegral_rlIntegral [CompleteSpace E] {α β a b x : ℝ} {f : ℝ → E}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) :
    rlIntegral α a (rlIntegral β a f) x = rlIntegral (α + β) a f x := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simp
  · rcases eq_or_lt_of_le hβ with rfl | hβ_pos
    · simp only [add_zero]
      exact rlIntegral_congr (fun t _ ↦ rlIntegral_zero_order a f t) hx.1
    · have hcongr : rlIntegral α a (rlIntegral β a f) x =
          riemannLiouvilleIntegral α a (riemannLiouvilleIntegral β a f) x := by
        rw [rlIntegral_of_pos hα_pos]
        exact riemannLiouvilleIntegral_congr fun t _ ↦ rlIntegral_of_pos hβ_pos a f t
      rw [hcongr, riemannLiouvilleIntegral_riemannLiouvilleIntegral hα_pos hβ_pos hf hx,
        rlIntegral_of_pos (add_pos hα_pos hβ_pos)]

/-- Power rule for `rlIntegral` on $(t - a)^\beta$ when $\alpha > 0$, $\beta > -1$, and $a < x$. -/
theorem rlIntegral_sub_rpow {α β a x : ℝ} (hα : 0 < α) (hβ : -1 < β) (hax : a < x) :
    rlIntegral α a (fun t ↦ (t - a) ^ β) x =
      Real.Gamma (β + 1) / Real.Gamma (α + β + 1) * (x - a) ^ (α + β) := by
  rw [rlIntegral_of_pos hα, riemannLiouvilleIntegral_sub_rpow hα hβ hax]

/-- Constant rule for `rlIntegral` on $[a, x]$ when $\alpha > 0$ and $a \le x$. -/
theorem rlIntegral_const [CompleteSpace E] {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) (c : E) :
    rlIntegral α a (fun _ ↦ c) x = ((x - a) ^ α / Real.Gamma (α + 1)) • c := by
  rw [rlIntegral_of_pos hα, riemannLiouvilleIntegral_const hα hax c]

end RLIntegral

/-! ### 2. Riemann–Liouville Fractional Derivative and Differentiability Classes -/

section RLDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-sided Riemann–Liouville fractional derivative of order $\alpha \ge 0$ within $[a, b]$:
${}^{RL}D_a^\alpha f = D^{\lceil \alpha \rceil} J_a^{\lceil \alpha \rceil - \alpha} f$. -/
noncomputable def rlDerivWithin (α a b : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  iteratedDerivWithin (Nat.ceil α) (rlIntegral ((Nat.ceil α : ℝ) - α) a f) (Icc a b) x

/-- Definitional unfolding of `rlDerivWithin`. -/
lemma rlDerivWithin_def (α a b : ℝ) (f : ℝ → E) (x : ℝ) :
    rlDerivWithin α a b f x =
      iteratedDerivWithin (Nat.ceil α) (rlIntegral ((Nat.ceil α : ℝ) - α) a f) (Icc a b) x := by
  rfl

/-- At order $\alpha = 0$, `rlDerivWithin 0` is the identity operator. -/
@[simp, grind =] theorem rlDerivWithin_zero_order (a b : ℝ) (f : ℝ → E) (x : ℝ) :
    rlDerivWithin 0 a b f x = f x := by
  simp [rlDerivWithin_def]

/-- At integer order $n \in \mathbb{N}$, `rlDerivWithin n` reduces to `iteratedDerivWithin n`. -/
theorem rlDerivWithin_natCast (n : ℕ) (a b : ℝ) (f : ℝ → E) (x : ℝ) :
    rlDerivWithin (n : ℝ) a b f x = iteratedDerivWithin n f (Icc a b) x := by
  have h0 : ((Nat.ceil (n : ℝ) : ℝ) - (n : ℝ)) = 0 := by simp
  have hfun : rlIntegral ((Nat.ceil (n : ℝ) : ℝ) - (n : ℝ)) a f = f := by
    ext t; rw [h0, rlIntegral_zero_order]
  rw [rlDerivWithin_def, hfun, Nat.ceil_natCast]

/-- At order $\alpha = 1$, `rlDerivWithin 1` reduces to `derivWithin`. -/
theorem rlDerivWithin_one (a b : ℝ) (f : ℝ → E) (x : ℝ) :
    rlDerivWithin 1 a b f x = derivWithin f (Icc a b) x := by
  simpa only [Nat.cast_one, iteratedDerivWithin_one] using rlDerivWithin_natCast 1 a b f x

/-- For $0 < \alpha < 1$, `rlDerivWithin α a b f x` equals
`derivWithin (riemannLiouvilleIntegral (1 - α) a f) (Icc a b) x`. -/
theorem rlDerivWithin_of_pos_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (a b : ℝ) (f : ℝ → E) (x : ℝ) :
    rlDerivWithin α a b f x =
      derivWithin (riemannLiouvilleIntegral (1 - α) a f) (Icc a b) x := by
  have hceil : Nat.ceil α = 1 :=
    (Nat.ceil_eq_iff Nat.one_ne_zero).mpr ⟨by simpa using hα0, by simpa using hα1.le⟩
  have hpos : 0 < (1 : ℝ) - α := sub_pos.mpr hα1
  have hfun : rlIntegral ((1 : ℝ) - α) a f = riemannLiouvilleIntegral (1 - α) a f := by
    ext t; exact rlIntegral_of_pos hpos a f t
  rw [rlDerivWithin_def, hceil, Nat.cast_one, hfun, iteratedDerivWithin_one]

/-- Continuously Riemann–Liouville $\alpha$-differentiable predicate on $[a, b]$ (`def.RL`):
$\alpha \ge 0$, $f \in C([a, b])$, and $J_a^{\lceil \alpha \rceil - \alpha} f \in
C^{\lceil \alpha \rceil}([a, b])$. -/
def IsContRLDiffOn (α a b : ℝ) (f : ℝ → E) : Prop :=
  0 ≤ α ∧ ContinuousOn f (Icc a b) ∧
    ContDiffOn ℝ (Nat.ceil α) (rlIntegral ((Nat.ceil α : ℝ) - α) a f) (Icc a b)

/-- Unfolding equivalence for `IsContRLDiffOn`. -/
@[simp, grind =] theorem isContRLDiffOn_iff {α a b : ℝ} {f : ℝ → E} :
    IsContRLDiffOn α a b f ↔ 0 ≤ α ∧ ContinuousOn f (Icc a b) ∧
      ContDiffOn ℝ (Nat.ceil α) (rlIntegral ((Nat.ceil α : ℝ) - α) a f) (Icc a b) := by
  exact Iff.rfl

/-- Extract $\alpha \ge 0$ from `IsContRLDiffOn`. -/
theorem IsContRLDiffOn.nonneg {α a b : ℝ} {f : ℝ → E} (hf : IsContRLDiffOn α a b f) : 0 ≤ α :=
  hf.1

/-- Extract continuity of $f$ on $[a, b]$ from `IsContRLDiffOn`. -/
theorem IsContRLDiffOn.continuousOn {α a b : ℝ} {f : ℝ → E} (hf : IsContRLDiffOn α a b f) :
    ContinuousOn f (Icc a b) :=
  hf.2.1

/-- Extract $C^{\lceil \alpha \rceil}([a, b])$ regularity of $J_a^{\lceil \alpha \rceil - \alpha} f$
from `IsContRLDiffOn`. -/
theorem IsContRLDiffOn.contDiffOn_rlIntegral {α a b : ℝ} {f : ℝ → E}
    (hf : IsContRLDiffOn α a b f) :
    ContDiffOn ℝ (Nat.ceil α) (rlIntegral ((Nat.ceil α : ℝ) - α) a f) (Icc a b) :=
  hf.2.2

/-- Continuity on $[a, b]$ of `rlDerivWithin α a b f` whenever $a < b$ and
`IsContRLDiffOn α a b f`. -/
theorem IsContRLDiffOn.continuousOn_rlDerivWithin {α a b : ℝ} {f : ℝ → E} (hab : a < b)
    (hf : IsContRLDiffOn α a b f) :
    ContinuousOn (rlDerivWithin α a b f) (Icc a b) := by
  exact hf.contDiffOn_rlIntegral.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)

/-- At $\alpha = 0$, `IsContRLDiffOn 0 a b f` holds iff $f$ is continuous on $[a, b]$. -/
theorem isContRLDiffOn_zero_iff {a b : ℝ} {f : ℝ → E} :
    IsContRLDiffOn 0 a b f ↔ ContinuousOn f (Icc a b) := by
  have hfun : rlIntegral ((Nat.ceil (0 : ℝ) : ℝ) - 0) a f = f := by ext t; simp
  rw [isContRLDiffOn_iff, hfun, Nat.ceil_zero, Nat.cast_zero, contDiffOn_zero]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨le_rfl, h, h⟩⟩

/-- At integer order $n \in \mathbb{N}$, `IsContRLDiffOn n a b f` holds iff $f \in C^n([a, b])$. -/
theorem isContRLDiffOn_natCast_iff {n : ℕ} {a b : ℝ} {f : ℝ → E} :
    IsContRLDiffOn (n : ℝ) a b f ↔ ContDiffOn ℝ n f (Icc a b) := by
  have hfun : rlIntegral ((Nat.ceil (n : ℝ) : ℝ) - n) a f = f := by
    ext t; simp
  rw [isContRLDiffOn_iff, hfun, Nat.ceil_natCast]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨Nat.cast_nonneg n, h.continuousOn, h⟩⟩

/-- At order $\alpha = 1$, `IsContRLDiffOn 1 a b f` holds iff $f \in C^1([a, b])$. -/
theorem isContRLDiffOn_one_iff {a b : ℝ} {f : ℝ → E} :
    IsContRLDiffOn 1 a b f ↔ ContDiffOn ℝ 1 f (Icc a b) := by
  simpa only [Nat.cast_one] using isContRLDiffOn_natCast_iff (n := 1) (a := a) (b := b) (f := f)

/-- $L^1$-setting Riemann–Liouville $\alpha$-differentiable predicate on $[a, b]$ (`def.RL`):
$\alpha \ge 0$, $f \in L_1(a, b)$, and either $\alpha = 0$ or
$J_a^{\lceil \alpha \rceil - \alpha} f$ has derivatives up to order $\lceil \alpha \rceil - 1$ on
$(a, b)$ with $\lceil \alpha \rceil$-th derivative in $L_1(a, b)$. -/
def IsRLDiffOn (α a b : ℝ) (f : ℝ → E) : Prop :=
  0 ≤ α ∧ IntegrableOn f (Ioo a b) ∧
    (α = 0 ∨
      ((∀ k < Nat.ceil α,
          DifferentiableOn ℝ (iteratedDeriv k (rlIntegral ((Nat.ceil α : ℝ) - α) a f)) (Ioo a b)) ∧
        IntegrableOn (iteratedDeriv (Nat.ceil α) (rlIntegral ((Nat.ceil α : ℝ) - α) a f))
          (Ioo a b)))

/-- Unfolding equivalence for `IsRLDiffOn`. -/
@[simp, grind =] theorem isRLDiffOn_iff {α a b : ℝ} {f : ℝ → E} :
    IsRLDiffOn α a b f ↔ 0 ≤ α ∧ IntegrableOn f (Ioo a b) ∧
      (α = 0 ∨
        ((∀ k < Nat.ceil α,
            DifferentiableOn ℝ (iteratedDeriv k (rlIntegral ((Nat.ceil α : ℝ) - α) a f))
              (Ioo a b)) ∧
          IntegrableOn (iteratedDeriv (Nat.ceil α) (rlIntegral ((Nat.ceil α : ℝ) - α) a f))
            (Ioo a b))) := by
  exact Iff.rfl

/-- Every continuously RL $\alpha$-differentiable function on $[a, b]$ ($a < b$) is RL
$\alpha$-differentiable on $[a, b]$. -/
theorem IsContRLDiffOn.isRLDiffOn {α a b : ℝ} {f : ℝ → E} (hab : a < b)
    (hf : IsContRLDiffOn α a b f) : IsRLDiffOn α a b f := by
  refine ⟨hf.1, hf.2.1.integrableOn_Icc.mono_set Ioo_subset_Icc_self, ?_⟩
  rcases eq_or_lt_of_le hf.1 with rfl | hpos
  · exact Or.inl rfl
  · right
    set g := rlIntegral ((Nat.ceil α : ℝ) - α) a f
    have hg : ContDiffOn ℝ (Nat.ceil α) g (Icc a b) := hf.2.2
    have heq : EqOn (iteratedDeriv (Nat.ceil α) g) (iteratedDerivWithin (Nat.ceil α) g (Icc a b))
        (Ioo a b) := fun t ht ↦
      (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
        (hg.contDiffAt (Icc_mem_nhds ht.1 ht.2)) (Ioo_subset_Icc_self ht)).symm
    have hcont : ContinuousOn (iteratedDerivWithin (Nat.ceil α) g (Icc a b)) (Icc a b) :=
      hg.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
    have hint : IntegrableOn (iteratedDeriv (Nat.ceil α) g) (Ioo a b) := by
      refine (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
      intro t ht; exact (heq ht).symm
    refine ⟨fun k hk ↦ ?_, hint⟩
    have hg_oo : ContDiffOn ℝ (Nat.ceil α) g (Ioo a b) := hg.mono Ioo_subset_Icc_self
    have hdiff_oo : DifferentiableOn ℝ (iteratedDerivWithin k g (Ioo a b)) (Ioo a b) :=
      hg_oo.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hk) isOpen_Ioo.uniqueDiffOn
    exact hdiff_oo.congr fun t ht ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo ht).symm

/-- Congruence of `rlDerivWithin` on $[a, b]$. -/
theorem rlDerivWithin_congr {α a b x : ℝ} {f g : ℝ → E}
    (hx : x ∈ Icc a b) (hfg : EqOn f g (Icc a b)) :
    rlDerivWithin α a b f x = rlDerivWithin α a b g x := by
  rw [rlDerivWithin_def, rlDerivWithin_def]
  have heq : EqOn (rlIntegral ((Nat.ceil α : ℝ) - α) a f)
      (rlIntegral ((Nat.ceil α : ℝ) - α) a g) (Icc a b) := fun t ht ↦
    rlIntegral_congr (fun s hs ↦ hfg ⟨hs.1, hs.2.trans ht.2⟩) ht.1
  exact iteratedDerivWithin_congr heq hx

/-- Congruence of `IsContRLDiffOn` on $[a, b]$. -/
theorem IsContRLDiffOn.congr {α a b : ℝ} {f g : ℝ → E}
    (hfg : EqOn f g (Icc a b)) (hf : IsContRLDiffOn α a b f) : IsContRLDiffOn α a b g := by
  have heq : EqOn (rlIntegral ((Nat.ceil α : ℝ) - α) a f)
      (rlIntegral ((Nat.ceil α : ℝ) - α) a g) (Icc a b) := fun t ht ↦
    rlIntegral_congr (fun s hs ↦ hfg ⟨hs.1, hs.2.trans ht.2⟩) ht.1
  exact ⟨hf.1, hf.2.1.congr hfg.symm, hf.2.2.congr heq.symm⟩

/-- Zero function is continuously RL $\alpha$-differentiable for all $\alpha \ge 0$. -/
theorem isContRLDiffOn_zero {α : ℝ} (hα : 0 ≤ α) (a b : ℝ) :
    IsContRLDiffOn α a b (0 : ℝ → E) := by
  refine ⟨hα, continuousOn_const, ?_⟩
  have hfun : rlIntegral ((Nat.ceil α : ℝ) - α) a (0 : ℝ → E) = 0 := by ext t; simp
  rw [hfun]
  exact contDiffOn_const

/-- `rlDerivWithin` vanishes on the zero function. -/
@[simp] theorem rlDerivWithin_zero_fun (α a b x : ℝ) :
    rlDerivWithin α a b (0 : ℝ → E) x = 0 := by
  have hfun : rlIntegral ((Nat.ceil α : ℝ) - α) a (0 : ℝ → E) = 0 := by ext t; simp
  rw [rlDerivWithin_def, hfun, iteratedDerivWithin_const_zero]

/-- `IsContRLDiffOn` is closed under negation. -/
theorem IsContRLDiffOn.neg {α a b : ℝ} {f : ℝ → E} (hf : IsContRLDiffOn α a b f) :
    IsContRLDiffOn α a b (-f) := by
  refine ⟨hf.1, hf.2.1.neg, ?_⟩
  have hfun : rlIntegral ((Nat.ceil α : ℝ) - α) a (-f) =
      -rlIntegral ((Nat.ceil α : ℝ) - α) a f := by ext t; simp
  rw [hfun]
  exact hf.2.2.neg

/-- `rlDerivWithin` commutes with negation on $[a, b]$. -/
theorem rlDerivWithin_neg {α a b x : ℝ} {f : ℝ → E} :
    rlDerivWithin α a b (-f) x = -rlDerivWithin α a b f x := by
  have hfun : rlIntegral ((Nat.ceil α : ℝ) - α) a (-f) =
      -rlIntegral ((Nat.ceil α : ℝ) - α) a f := by ext t; simp
  rw [rlDerivWithin_def, rlDerivWithin_def, hfun]
  exact iteratedDerivWithin_neg _

/-- `IsContRLDiffOn` is closed under real scalar multiplication. -/
theorem IsContRLDiffOn.const_smul {α a b : ℝ} (c : ℝ) {f : ℝ → E} (hf : IsContRLDiffOn α a b f) :
    IsContRLDiffOn α a b (c • f) := by
  refine ⟨hf.1, hf.2.1.const_smul c, ?_⟩
  have hfun : rlIntegral ((Nat.ceil α : ℝ) - α) a (c • f) =
      c • rlIntegral ((Nat.ceil α : ℝ) - α) a f := by ext t; simp
  rw [hfun]
  exact hf.2.2.const_smul c

/-- `rlDerivWithin` commutes with scalar multiplication on $[a, b]$. -/
theorem rlDerivWithin_const_smul {α a b x : ℝ} (c : ℝ) {f : ℝ → E} :
    rlDerivWithin α a b (c • f) x = c • rlDerivWithin α a b f x := by
  have hfun : rlIntegral ((Nat.ceil α : ℝ) - α) a (c • f) =
      c • rlIntegral ((Nat.ceil α : ℝ) - α) a f := by ext t; simp
  rw [rlDerivWithin_def, rlDerivWithin_def, hfun]
  exact iteratedDerivWithin_const_smul_field c _

/-- `IsContRLDiffOn` is closed under addition. -/
theorem IsContRLDiffOn.add {α a b : ℝ} {f g : ℝ → E}
    (hf : IsContRLDiffOn α a b f) (hg : IsContRLDiffOn α a b g) :
    IsContRLDiffOn α a b (f + g) := by
  refine ⟨hf.1, hf.2.1.add hg.2.1, ?_⟩
  have hsub_nn : 0 ≤ (Nat.ceil α : ℝ) - α := sub_nonneg.mpr (Nat.le_ceil α)
  have heq : EqOn (rlIntegral ((Nat.ceil α : ℝ) - α) a (f + g))
      (rlIntegral ((Nat.ceil α : ℝ) - α) a f + rlIntegral ((Nat.ceil α : ℝ) - α) a g)
      (Icc a b) := fun t ht ↦
    rlIntegral_add hsub_nn (hf.2.1.mono (Icc_subset_Icc_right ht.2))
      (hg.2.1.mono (Icc_subset_Icc_right ht.2))
  exact (hf.2.2.add hg.2.2).congr heq

/-- `IsContRLDiffOn` is closed under subtraction. -/
theorem IsContRLDiffOn.sub {α a b : ℝ} {f g : ℝ → E}
    (hf : IsContRLDiffOn α a b f) (hg : IsContRLDiffOn α a b g) :
    IsContRLDiffOn α a b (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Additivity of `rlDerivWithin` on $[a, b]$ ($a < b$). -/
theorem rlDerivWithin_add {α a b x : ℝ} {f g : ℝ → E} (hab : a < b) (hx : x ∈ Icc a b)
    (hf : IsContRLDiffOn α a b f) (hg : IsContRLDiffOn α a b g) :
    rlDerivWithin α a b (f + g) x = rlDerivWithin α a b f x + rlDerivWithin α a b g x := by
  have hsub_nn : 0 ≤ (Nat.ceil α : ℝ) - α := sub_nonneg.mpr (Nat.le_ceil α)
  have heq : EqOn (rlIntegral ((Nat.ceil α : ℝ) - α) a (f + g))
      (rlIntegral ((Nat.ceil α : ℝ) - α) a f + rlIntegral ((Nat.ceil α : ℝ) - α) a g)
      (Icc a b) := fun t ht ↦
    rlIntegral_add hsub_nn (hf.2.1.mono (Icc_subset_Icc_right ht.2))
      (hg.2.1.mono (Icc_subset_Icc_right ht.2))
  rw [rlDerivWithin_def, iteratedDerivWithin_congr heq hx,
    iteratedDerivWithin_add hx (uniqueDiffOn_Icc hab) (hf.2.2 x hx) (hg.2.2 x hx)]
  rfl

/-- Subtractivity of `rlDerivWithin` on $[a, b]$ ($a < b$). -/
theorem rlDerivWithin_sub {α a b x : ℝ} {f g : ℝ → E} (hab : a < b) (hx : x ∈ Icc a b)
    (hf : IsContRLDiffOn α a b f) (hg : IsContRLDiffOn α a b g) :
    rlDerivWithin α a b (f - g) x = rlDerivWithin α a b f x - rlDerivWithin α a b g x := by
  rw [sub_eq_add_neg, rlDerivWithin_add hab hx hf hg.neg, rlDerivWithin_neg, sub_eq_add_neg]

end RLDeriv

/-! ### 3. Caputo Fractional Derivative and Differentiability Classes -/

section CaputoDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Taylor polynomial of order $m$ ($m$ terms, degrees $0, \dots, m - 1$) of $f$ centered at $a$
within $[a, b]$. -/
noncomputable def taylorPolyWithin (m : ℕ) (f : ℝ → E) (a b t : ℝ) : E :=
  ∑ k ∈ Finset.range m,
    ((t - a) ^ k / (k.factorial : ℝ)) • iteratedDerivWithin k f (Icc a b) a

/-- Definitional unfolding of `taylorPolyWithin`. -/
lemma taylorPolyWithin_def (m : ℕ) (f : ℝ → E) (a b t : ℝ) :
    taylorPolyWithin m f a b t =
      ∑ k ∈ Finset.range m,
        ((t - a) ^ k / (k.factorial : ℝ)) • iteratedDerivWithin k f (Icc a b) a := by rfl

@[simp, grind =] theorem taylorPolyWithin_zero (f : ℝ → E) (a b t : ℝ) :
    taylorPolyWithin 0 f a b t = 0 := by
  simp [taylorPolyWithin_def]

@[simp, grind =] theorem taylorPolyWithin_one (f : ℝ → E) (a b t : ℝ) :
    taylorPolyWithin 1 f a b t = f a := by
  simp [taylorPolyWithin_def]

/-- Evaluation of `taylorPolyWithin` at $a$ when $m \ge 1$. -/
@[simp] theorem taylorPolyWithin_at_left {m : ℕ} (hm : 1 ≤ m) (f : ℝ → E) (a b : ℝ) :
    taylorPolyWithin m f a b a = f a := by
  rw [taylorPolyWithin_def, Finset.sum_eq_single 0]
  · simp
  · intro k hk hk0
    simp [zero_pow hk0]
  · intro h0
    exact absurd (Finset.mem_range.mpr (by omega)) h0

/-- `taylorPolyWithin` is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_taylorPolyWithin (m : ℕ) (f : ℝ → E) (a b : ℝ) :
    ContDiff ℝ ∞ (taylorPolyWithin m f a b) := by
  have hfun : taylorPolyWithin m f a b = fun t ↦
      ∑ k ∈ Finset.range m, ((t - a) ^ k / (k.factorial : ℝ)) •
        iteratedDerivWithin k f (Icc a b) a :=
    funext fun t ↦ taylorPolyWithin_def m f a b t
  rw [hfun]
  exact ContDiff.sum fun k _ ↦
    (((contDiff_id.sub contDiff_const).pow k).div_const _).smul contDiff_const

private lemma iteratedDeriv_sub_pow_at_self (k j : ℕ) (a : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ (s - a) ^ j) a = if j = k then (k.factorial : ℝ) else 0 := by
  rw [show (fun s : ℝ ↦ (s - a) ^ j) = fun s ↦ (s + (-a)) ^ j by ext s; rw [sub_eq_add_neg],
    iteratedDeriv_comp_add_const k (fun x : ℝ ↦ x ^ j) (-a)]
  dsimp only
  rw [add_neg_cancel, iteratedDeriv_fun_pow_zero]
  split_ifs with h1 h2 h2
  · subst h1; rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- For $k \ge m$ and $a < b$, the $k$-th derivative of `taylorPolyWithin m f a b` on `[a, b]`
vanishes identically. -/
theorem iteratedDerivWithin_taylorPolyWithin_eq_zero {m k : ℕ} (hmk : m ≤ k) {a b x : ℝ}
    (hab : a < b) (hx : x ∈ Icc a b) (f : ℝ → E) :
    iteratedDerivWithin k (taylorPolyWithin m f a b) (Icc a b) x = 0 := by
  have hcd := contDiff_taylorPolyWithin m f a b
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    (hcd.contDiffAt.of_le (by simp)) hx]
  have hfun : taylorPolyWithin m f a b = fun t ↦
      ∑ j ∈ Finset.range m, ((t - a) ^ j / (j.factorial : ℝ)) •
        iteratedDerivWithin j f (Icc a b) a :=
    funext fun t ↦ taylorPolyWithin_def m f a b t
  rw [hfun, iteratedDeriv_fun_sum fun j _ ↦
    (((contDiffAt_id.sub contDiffAt_const).pow j).div_const _).smul contDiffAt_const]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [iteratedDeriv_smul_const (((contDiffAt_id.sub contDiffAt_const).pow j).div_const _),
    iteratedDeriv_div_const,
    show (fun t : ℝ ↦ (t - a) ^ j) = fun t ↦ (t + (-a)) ^ j by ext t; rw [sub_eq_add_neg],
    iteratedDeriv_comp_add_const k (fun s : ℝ ↦ s ^ j) (-a)]
  dsimp only
  rw [iteratedDeriv_pow,
    Nat.descFactorial_eq_zero_iff_lt.mpr ((Finset.mem_range.mp hj).trans_le hmk),
    Nat.cast_zero, zero_mul, zero_div, zero_smul]

/-- For $k < m$ and $a < b$, the $k$-th derivative of `taylorPolyWithin m f a b` at $a$ equals
`iteratedDerivWithin k f (Icc a b) a`. -/
theorem iteratedDerivWithin_taylorPolyWithin_at_left {m k : ℕ} (hkm : k < m) {a b : ℝ}
    (hab : a < b) (f : ℝ → E) :
    iteratedDerivWithin k (taylorPolyWithin m f a b) (Icc a b) a =
      iteratedDerivWithin k f (Icc a b) a := by
  have hcd := contDiff_taylorPolyWithin m f a b
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    (hcd.contDiffAt.of_le (by simp)) ⟨le_rfl, hab.le⟩]
  have hfun : taylorPolyWithin m f a b = fun t ↦
      ∑ j ∈ Finset.range m, ((t - a) ^ j / (j.factorial : ℝ)) •
        iteratedDerivWithin j f (Icc a b) a :=
    funext fun t ↦ taylorPolyWithin_def m f a b t
  rw [hfun, iteratedDeriv_fun_sum fun j _ ↦
    (((contDiffAt_id.sub contDiffAt_const).pow j).div_const _).smul contDiffAt_const]
  have hterm : ∀ j ∈ Finset.range m,
      iteratedDeriv k (fun t ↦ ((t - a) ^ j / (j.factorial : ℝ)) •
        iteratedDerivWithin j f (Icc a b) a) a =
        if j = k then iteratedDerivWithin j f (Icc a b) a else 0 := fun j _ ↦ by
    rw [iteratedDeriv_smul_const (((contDiffAt_id.sub contDiffAt_const).pow j).div_const _),
      iteratedDeriv_div_const, iteratedDeriv_sub_pow_at_self]
    split_ifs with hjk
    · subst hjk; rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), one_smul]
    · rw [zero_div, zero_smul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [Finset.mem_range.mpr hkm]

/-- Derivative of `taylorPolyWithin (m + 1) f a b` within `[a, b]` ($a < b$) equals
`taylorPolyWithin m (derivWithin f (Icc a b)) a b`. -/
theorem derivWithin_taylorPolyWithin_succ {m : ℕ} {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b)
    (f : ℝ → E) :
    derivWithin (taylorPolyWithin (m + 1) f a b) (Icc a b) x =
      taylorPolyWithin m (derivWithin f (Icc a b)) a b x := by
  have hunique := uniqueDiffOn_Icc hab
  have hfun : taylorPolyWithin (m + 1) f a b = fun t ↦
      ∑ j ∈ Finset.range (m + 1), ((t - a) ^ j / (j.factorial : ℝ)) •
        iteratedDerivWithin j f (Icc a b) a :=
    funext fun t ↦ taylorPolyWithin_def (m + 1) f a b t
  have hhd : HasDerivAt (fun t ↦ ∑ j ∈ Finset.range (m + 1),
      ((t - a) ^ j / (j.factorial : ℝ)) • iteratedDerivWithin j f (Icc a b) a)
      (∑ j ∈ Finset.range (m + 1),
        (if j = 0 then (0 : E)
         else ((x - a) ^ (j - 1) / ((j - 1).factorial : ℝ)) •
           iteratedDerivWithin j f (Icc a b) a)) x := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    rcases j with _ | j
    · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte]
      exact hasDerivAt_const x _
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hp := (((hasDerivAt_id' x).sub_const a).pow (j + 1)).div_const
        (((j + 1).factorial : ℝ))
      have hsm := hp.smul_const (iteratedDerivWithin (j + 1) f (Icc a b) a)
      refine hsm.congr_deriv ?_
      have hfac : ((j + 1).factorial : ℝ) = (j + 1 : ℝ) * (j.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hj1 : (j + 1 : ℝ) ≠ 0 := by positivity
      rw [Nat.add_sub_cancel, mul_one, hfac]
      congr 1
      push_cast
      field_simp [hj1]
  rw [hfun, hhd.hasDerivWithinAt.derivWithin (hunique.uniqueDiffWithinAt hx),
    Finset.sum_range_succ', ite_eq_left rfl, add_zero, taylorPolyWithin_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
    iteratedDerivWithin_succ']

/-- Left-sided Caputo fractional derivative of order $\alpha \ge 0$ within $[a, b]$ (`def.Cap`):
${}^C D_a^\alpha f = {}^{RL}D_a^\alpha(f - T_{\lceil \alpha \rceil - 1}[f; a])$ (with
${}^C D_a^0 = \mathrm{id}$). -/
noncomputable def caputoDerivWithin (α a b : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  rlDerivWithin α a b (fun t ↦ f t - taylorPolyWithin (Nat.ceil α) f a b t) x

/-- Definitional unfolding of `caputoDerivWithin`. -/
lemma caputoDerivWithin_def (α a b : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivWithin α a b f x =
      rlDerivWithin α a b (fun t ↦ f t - taylorPolyWithin (Nat.ceil α) f a b t) x := by rfl

/-- At order $\alpha = 0$, `caputoDerivWithin 0` is the identity operator. -/
@[simp, grind =] theorem caputoDerivWithin_zero_order (a b : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivWithin 0 a b f x = f x := by
  simp [caputoDerivWithin_def]

/-- For $0 < \alpha < 1$, `caputoDerivWithin α a b f x = rlDerivWithin α a b (fun t ↦ f t - f a) x`.
-/
theorem caputoDerivWithin_of_pos_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (a b : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivWithin α a b f x = rlDerivWithin α a b (fun t ↦ f t - f a) x := by
  have hceil : Nat.ceil α = 1 :=
    (Nat.ceil_eq_iff Nat.one_ne_zero).mpr ⟨by simpa using hα0, by simpa using hα1.le⟩
  rw [caputoDerivWithin_def, hceil]
  simp only [taylorPolyWithin_one]

/-- For $n \in \mathbb{N}$ and $x \in [a, b]$ ($a < b$), `caputoDerivWithin n` agrees with
`iteratedDerivWithin n`. -/
theorem caputoDerivWithin_natCast {n : ℕ} {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b)
    (f : ℝ → E) (hf : ContDiffOn ℝ n f (Icc a b)) :
    caputoDerivWithin (n : ℝ) a b f x = iteratedDerivWithin n f (Icc a b) x := by
  rw [caputoDerivWithin_def, Nat.ceil_natCast, rlDerivWithin_natCast]
  have hcd_poly : ContDiffOn ℝ n (taylorPolyWithin n f a b) (Icc a b) :=
    (contDiff_taylorPolyWithin n f a b).contDiffOn.of_le (by simp)
  rw [show (fun t ↦ f t - taylorPolyWithin n f a b t) = f - taylorPolyWithin n f a b from rfl,
    iteratedDerivWithin_sub hx (uniqueDiffOn_Icc hab) (hf x hx) (hcd_poly x hx),
    iteratedDerivWithin_taylorPolyWithin_eq_zero le_rfl hab hx f, sub_zero]

/-- Continuously Caputo $\alpha$-differentiable predicate on $[a, b]$ (`def.Cap`):
$\alpha \ge 0$, $f \in C^{\lceil \alpha \rceil - 1}([a, b])$, and
$f - T_{\lceil \alpha \rceil - 1}[f; a]$ is continuously Riemann–Liouville $\alpha$-differentiable
on $[a, b]$. -/
def IsContCaputoDiffOn (α a b : ℝ) (f : ℝ → E) : Prop :=
  0 ≤ α ∧ ContDiffOn ℝ ((Nat.ceil α - 1 : ℕ)) f (Icc a b) ∧
    IsContRLDiffOn α a b (fun t ↦ f t - taylorPolyWithin (Nat.ceil α) f a b t)

/-- Unfolding equivalence for `IsContCaputoDiffOn`. -/
@[simp, grind =] theorem isContCaputoDiffOn_iff {α a b : ℝ} {f : ℝ → E} :
    IsContCaputoDiffOn α a b f ↔ 0 ≤ α ∧ ContDiffOn ℝ ((Nat.ceil α - 1 : ℕ)) f (Icc a b) ∧
      IsContRLDiffOn α a b (fun t ↦ f t - taylorPolyWithin (Nat.ceil α) f a b t) := by
  exact Iff.rfl

/-- Extract $\alpha \ge 0$ from `IsContCaputoDiffOn`. -/
theorem IsContCaputoDiffOn.nonneg {α a b : ℝ} {f : ℝ → E} (hf : IsContCaputoDiffOn α a b f) :
    0 ≤ α := hf.1

/-- Extract $C^{\lceil \alpha \rceil - 1}([a, b])$ regularity from `IsContCaputoDiffOn`. -/
theorem IsContCaputoDiffOn.contDiffOn {α a b : ℝ} {f : ℝ → E} (hf : IsContCaputoDiffOn α a b f) :
    ContDiffOn ℝ ((Nat.ceil α - 1 : ℕ)) f (Icc a b) := hf.2.1

/-- Extract `IsContRLDiffOn` of the Taylor-subtracted function from `IsContCaputoDiffOn`. -/
theorem IsContCaputoDiffOn.isContRLDiffOn_sub_taylor {α a b : ℝ} {f : ℝ → E}
    (hf : IsContCaputoDiffOn α a b f) :
    IsContRLDiffOn α a b (fun t ↦ f t - taylorPolyWithin (Nat.ceil α) f a b t) := hf.2.2

/-- Continuity of $f$ on $[a, b]$ from `IsContCaputoDiffOn`. -/
theorem IsContCaputoDiffOn.continuousOn {α a b : ℝ} {f : ℝ → E} (hf : IsContCaputoDiffOn α a b f) :
    ContinuousOn f (Icc a b) := hf.2.1.continuousOn

/-- Continuity of `caputoDerivWithin α a b f` on $[a, b]$ for $a < b$. -/
theorem IsContCaputoDiffOn.continuousOn_caputoDerivWithin {α a b : ℝ} {f : ℝ → E} (hab : a < b)
    (hf : IsContCaputoDiffOn α a b f) :
    ContinuousOn (caputoDerivWithin α a b f) (Icc a b) :=
  hf.isContRLDiffOn_sub_taylor.continuousOn_rlDerivWithin hab

/-- At $\alpha = 0$, `IsContCaputoDiffOn 0 a b f` holds iff $f \in C([a, b])$. -/
theorem isContCaputoDiffOn_zero_iff {a b : ℝ} {f : ℝ → E} :
    IsContCaputoDiffOn 0 a b f ↔ ContinuousOn f (Icc a b) := by
  rw [isContCaputoDiffOn_iff, Nat.ceil_zero]
  simp only [Nat.zero_sub, Nat.cast_zero, contDiffOn_zero, taylorPolyWithin_zero, sub_zero,
    isContRLDiffOn_zero_iff]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨le_rfl, h, h⟩⟩

/-- At $0 < \alpha < 1$, `IsContCaputoDiffOn α a b f` holds iff
`IsContRLDiffOn α a b (fun t ↦ f t - f a)`. -/
theorem isContCaputoDiffOn_of_pos_lt_one_iff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {a b : ℝ}
    {f : ℝ → E} :
    IsContCaputoDiffOn α a b f ↔ IsContRLDiffOn α a b (fun t ↦ f t - f a) := by
  have hceil : Nat.ceil α = 1 :=
    (Nat.ceil_eq_iff Nat.one_ne_zero).mpr ⟨by simpa using hα0, by simpa using hα1.le⟩
  rw [isContCaputoDiffOn_iff, hceil]
  simp only [Nat.sub_self, Nat.cast_zero, contDiffOn_zero, taylorPolyWithin_one]
  refine ⟨fun h ↦ h.2.2, fun h ↦ ⟨hα0.le, ?_, h⟩⟩
  have hcont : ContinuousOn (fun t ↦ (f t - f a) + f a) (Icc a b) :=
    h.continuousOn.add continuousOn_const
  simpa using hcont

/-- At integer order $n \in \mathbb{N}$, `IsContCaputoDiffOn n a b f` holds iff $f \in C^n([a, b])$.
-/
theorem isContCaputoDiffOn_natCast_iff {n : ℕ} {a b : ℝ} {f : ℝ → E} :
    IsContCaputoDiffOn (n : ℝ) a b f ↔ ContDiffOn ℝ n f (Icc a b) := by
  rw [isContCaputoDiffOn_iff, Nat.ceil_natCast, isContRLDiffOn_natCast_iff]
  have hcd_poly : ContDiffOn ℝ n (taylorPolyWithin n f a b) (Icc a b) :=
    (contDiff_taylorPolyWithin n f a b).contDiffOn.of_le (by simp)
  constructor
  · rintro ⟨_, _, hsub⟩
    have hsum := hsub.add hcd_poly
    simpa [sub_add_cancel] using hsum
  · intro hf
    exact ⟨Nat.cast_nonneg n, hf.of_le (Nat.cast_le.mpr (Nat.sub_le n 1)), hf.sub hcd_poly⟩

/-- $L^1$-setting Caputo $\alpha$-differentiable predicate on $[a, b]$ (`def.Cap`). -/
def IsCaputoDiffOn (α a b : ℝ) (f : ℝ → E) : Prop :=
  0 ≤ α ∧ ContDiffOn ℝ ((Nat.ceil α - 1 : ℕ)) f (Icc a b) ∧
    IsRLDiffOn α a b (fun t ↦ f t - taylorPolyWithin (Nat.ceil α) f a b t)

/-- Unfolding equivalence for `IsCaputoDiffOn`. -/
@[simp, grind =] theorem isCaputoDiffOn_iff {α a b : ℝ} {f : ℝ → E} :
    IsCaputoDiffOn α a b f ↔ 0 ≤ α ∧ ContDiffOn ℝ ((Nat.ceil α - 1 : ℕ)) f (Icc a b) ∧
      IsRLDiffOn α a b (fun t ↦ f t - taylorPolyWithin (Nat.ceil α) f a b t) := by
  exact Iff.rfl

/-- Every continuously Caputo $\alpha$-differentiable function on $[a, b]$ ($a < b$) is Caputo
$\alpha$-differentiable on $[a, b]$. -/
theorem IsContCaputoDiffOn.isCaputoDiffOn {α a b : ℝ} {f : ℝ → E} (hab : a < b)
    (hf : IsContCaputoDiffOn α a b f) : IsCaputoDiffOn α a b f :=
  ⟨hf.1, hf.2.1, hf.2.2.isRLDiffOn hab⟩

/-- Congruence of `caputoDerivWithin` on $[a, b]$ ($a < b$). -/
theorem caputoDerivWithin_congr {α a b x : ℝ} {f g : ℝ → E} (hab : a < b)
    (hx : x ∈ Icc a b) (hfg : EqOn f g (Icc a b)) :
    caputoDerivWithin α a b f x = caputoDerivWithin α a b g x := by
  rw [caputoDerivWithin_def, caputoDerivWithin_def]
  have hpoly : ∀ t, taylorPolyWithin (Nat.ceil α) f a b t =
      taylorPolyWithin (Nat.ceil α) g a b t := fun t ↦ by
    simp only [taylorPolyWithin_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDerivWithin_congr hfg ⟨le_rfl, hab.le⟩]
  refine rlDerivWithin_congr hx fun t ht ↦ ?_
  rw [hfg ht, hpoly t]

/-- Congruence of `IsContCaputoDiffOn` on $[a, b]$ ($a < b$). -/
theorem IsContCaputoDiffOn.congr {α a b : ℝ} {f g : ℝ → E} (hab : a < b)
    (hfg : EqOn f g (Icc a b)) (hf : IsContCaputoDiffOn α a b f) : IsContCaputoDiffOn α a b g := by
  have hpoly : ∀ t, taylorPolyWithin (Nat.ceil α) f a b t =
      taylorPolyWithin (Nat.ceil α) g a b t := fun t ↦ by
    simp only [taylorPolyWithin_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDerivWithin_congr hfg ⟨le_rfl, hab.le⟩]
  refine ⟨hf.1, hf.2.1.congr hfg.symm, hf.2.2.congr fun t ht ↦ ?_⟩
  rw [hfg ht, hpoly t]

/-- Zero function is continuously Caputo $\alpha$-differentiable for all $\alpha \ge 0$. -/
theorem isContCaputoDiffOn_zero {α : ℝ} (hα : 0 ≤ α) (a b : ℝ) :
    IsContCaputoDiffOn α a b (0 : ℝ → E) := by
  refine ⟨hα, contDiffOn_const, ?_⟩
  have hfun : (fun t ↦ (0 : ℝ → E) t - taylorPolyWithin (Nat.ceil α) (0 : ℝ → E) a b t) = 0 := by
    ext t; simp [taylorPolyWithin_def]
  rw [hfun]
  exact isContRLDiffOn_zero hα a b

/-- Constant functions are continuously Caputo $\alpha$-differentiable for all $\alpha \ge 0$. -/
theorem isContCaputoDiffOn_const {α a b : ℝ} (hα : 0 ≤ α) (c : E) :
    IsContCaputoDiffOn α a b (fun _ ↦ c) := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · rw [isContCaputoDiffOn_zero_iff]; exact continuousOn_const
  · refine ⟨hα, contDiffOn_const, ?_⟩
    have hm : 1 ≤ Nat.ceil α := Nat.ceil_pos.mpr hpos
    have hfun : (fun t ↦ c - taylorPolyWithin (Nat.ceil α) (fun _ ↦ c) a b t) = 0 := by
      ext t
      rw [Pi.zero_apply, sub_eq_zero, taylorPolyWithin_def, Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0
        simp [iteratedDerivWithin_const, hk0]
      · intro h0
        exact absurd (Finset.mem_range.mpr hm) h0
    rw [hfun]
    exact isContRLDiffOn_zero hα a b

/-- Constant functions have zero Caputo derivative for all $\alpha > 0$. -/
theorem caputoDerivWithin_const {α a b x : ℝ} (hα : 0 < α) (c : E) :
    caputoDerivWithin α a b (fun _ ↦ c) x = 0 := by
  have hm : 1 ≤ Nat.ceil α := Nat.ceil_pos.mpr hα
  have hfun : (fun t ↦ c - taylorPolyWithin (Nat.ceil α) (fun _ ↦ c) a b t) = 0 := by
    ext t
    rw [Pi.zero_apply, sub_eq_zero, taylorPolyWithin_def, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      simp [iteratedDerivWithin_const, hk0]
    · intro h0
      exact absurd (Finset.mem_range.mpr hm) h0
  rw [caputoDerivWithin_def, hfun, rlDerivWithin_zero_fun]

end CaputoDeriv

/-! ### 4. Fundamental Theorem, Higher-Order $J_a^n$, Taylor Remainder, and Miller–Ross -/

section CalculusBridges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma hasDerivWithinAt_rlIntegral_one {a b x : ℝ} {g : ℝ → E} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (rlIntegral 1 a g) (g x) (Icc a b) x := by
  let gext : ℝ → E := fun t ↦ g (max a (min b t))
  have hmem : ∀ t : ℝ, max a (min b t) ∈ Icc a b := fun t ↦
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hgext_cont : Continuous gext :=
    hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem
  have hgext_eq : ∀ t ∈ Icc a b, gext t = g t := fun t ht ↦ by
    simp [gext, min_eq_right ht.2, max_eq_right ht.1]
  have hd : HasDerivAt (fun y ↦ ∫ t in a..y, gext t) (gext x) x :=
    intervalIntegral.integral_hasDerivAt_right (hgext_cont.intervalIntegrable a x)
      hgext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hgext_cont.continuousAt
  rw [hgext_eq x hx] at hd
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rw [rlIntegral_one_eq_intervalIntegral hy.1]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hy.1] at ht
    exact (hgext_eq t ⟨ht.1, ht.2.trans hy.2⟩).symm
  · rw [rlIntegral_one_eq_intervalIntegral hx.1]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hx.1] at ht
    exact (hgext_eq t ⟨ht.1, ht.2.trans hx.2⟩).symm

/-- Within $[a, b]$ ($a < b$), the derivative of `rlIntegral 1 a g` at any $x \in [a, b]$
equals $g(x)$. -/
theorem derivWithin_rlIntegral_one {a b x : ℝ} {g : ℝ → E} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hx : x ∈ Icc a b) :
    derivWithin (rlIntegral 1 a g) (Icc a b) x = g x :=
  (hasDerivWithinAt_rlIntegral_one hab.le hg hx).derivWithin
    ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt hx)

/-- Order-$1$ Riemann–Liouville integral of a continuous function on $[a, b]$ ($a < b$) is
$C^1([a, b])$. -/
theorem contDiffOn_rlIntegral_one {a b : ℝ} {g : ℝ → E} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) :
    ContDiffOn ℝ 1 (rlIntegral 1 a g) (Icc a b) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)]
  exact ⟨fun x hx ↦ (hasDerivWithinAt_rlIntegral_one hab.le hg hx).differentiableWithinAt,
    hg.congr fun x hx ↦ derivWithin_rlIntegral_one hab hg hx⟩

/-- For $n \in \mathbb{N}$ and $g \in C([a, b])$ ($a < b$), `rlIntegral n a g ∈ C^n([a, b])` and
for $0 \le k \le n$,
`iteratedDerivWithin k (rlIntegral n a g) (Icc a b) x = rlIntegral (n - k) a g x`
for all $x \in [a, b]$. -/
theorem contDiffOn_and_iteratedDerivWithin_rlIntegral_nat {n : ℕ} {a b : ℝ} {g : ℝ → E}
    (hab : a < b) (hg : ContinuousOn g (Icc a b)) :
    ContDiffOn ℝ n (rlIntegral (n : ℝ) a g) (Icc a b) ∧
      ∀ k ≤ n, ∀ x ∈ Icc a b,
        iteratedDerivWithin k (rlIntegral (n : ℝ) a g) (Icc a b) x =
          rlIntegral ((n - k : ℕ) : ℝ) a g x := by
  induction n with
  | zero =>
    refine ⟨?_, fun k hk x _ ↦ ?_⟩
    · rw [Nat.cast_zero, contDiffOn_zero]
      exact hg.congr fun x _ ↦ by rw [Nat.cast_zero, rlIntegral_zero_order]
    · obtain rfl : k = 0 := Nat.le_zero.mp hk
      simp
  | succ n ih =>
    obtain ⟨ih_cd, ih_der⟩ := ih
    have hunique := uniqueDiffOn_Icc hab
    set F := rlIntegral ((n + 1 : ℕ) : ℝ) a g
    set H := rlIntegral (n : ℝ) a g
    have hH_cont : ContinuousOn H (Icc a b) :=
      continuousOn_rlIntegral (Nat.cast_nonneg n) hab.le hg
    have hFH : EqOn F (rlIntegral 1 a H) (Icc a b) := fun x hx ↦ by
      simp only [F, H]
      rw [Nat.cast_add, Nat.cast_one, add_comm,
        ← rlIntegral_rlIntegral zero_le_one (Nat.cast_nonneg n) hg hx]
    have hhas : ∀ x ∈ Icc a b, HasDerivWithinAt F (H x) (Icc a b) x := fun x hx ↦
      (hasDerivWithinAt_rlIntegral_one hab.le hH_cont hx).congr_of_eventuallyEq
        (Eventually.mono self_mem_nhdsWithin fun y hy ↦ hFH hy) (hFH hx)
    have hdF : EqOn (derivWithin F (Icc a b)) H (Icc a b) := fun x hx ↦
      (hhas x hx).derivWithin (hunique.uniqueDiffWithinAt hx)
    have hcdF : ContDiffOn ℝ (n + 1 : ℕ) F (Icc a b) := by
      rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by norm_cast,
        contDiffOn_succ_iff_derivWithin hunique]
      exact ⟨fun x hx ↦ (hhas x hx).differentiableWithinAt, fun h ↦ by simp at h,
        ih_cd.congr hdF⟩
    refine ⟨hcdF, fun k hk x hx ↦ ?_⟩
    rcases k with _ | j
    · simp [F]
    · rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hdF hx,
        ih_der j (Nat.le_of_succ_le_succ hk) x hx, Nat.succ_sub_succ_eq_sub]

/-- For $n \in \mathbb{N}$ and $g \in C([a, b])$ ($a < b$), `rlIntegral n a g ∈ C^n([a, b])`. -/
theorem contDiffOn_rlIntegral_nat {n : ℕ} {a b : ℝ} {g : ℝ → E}
    (hab : a < b) (hg : ContinuousOn g (Icc a b)) :
    ContDiffOn ℝ n (rlIntegral (n : ℝ) a g) (Icc a b) :=
  (contDiffOn_and_iteratedDerivWithin_rlIntegral_nat hab hg).1

/-- For $k \le n$ and $g \in C([a, b])$ ($a < b$),
`iteratedDerivWithin k (rlIntegral n a g) (Icc a b) x = rlIntegral (n - k) a g x`
for all $x \in [a, b]$. -/
theorem iteratedDerivWithin_rlIntegral_nat {n k : ℕ} {a b x : ℝ} {g : ℝ → E} (hk : k ≤ n)
    (hab : a < b) (hg : ContinuousOn g (Icc a b)) (hx : x ∈ Icc a b) :
    iteratedDerivWithin k (rlIntegral (n : ℝ) a g) (Icc a b) x =
      rlIntegral ((n - k : ℕ) : ℝ) a g x :=
  (contDiffOn_and_iteratedDerivWithin_rlIntegral_nat hab hg).2 k hk x hx

/-- For $n \in \mathbb{N}$ and $g \in C([a, b])$ ($a < b$),
`iteratedDerivWithin n (rlIntegral n a g) (Icc a b) x = g x` for all $x \in [a, b]$. -/
theorem iteratedDerivWithin_rlIntegral_nat_self {n : ℕ} {a b x : ℝ} {g : ℝ → E}
    (hab : a < b) (hg : ContinuousOn g (Icc a b)) (hx : x ∈ Icc a b) :
    iteratedDerivWithin n (rlIntegral (n : ℝ) a g) (Icc a b) x = g x := by
  simpa using iteratedDerivWithin_rlIntegral_nat le_rfl hab hg hx

/-- Fundamental theorem of calculus on $[a, b]$ in terms of `rlIntegral 1`:
for $f \in C^1([a, b])$ and $x \in [a, b]$, $J_a^1 (D f)(x) = f(x) - f(a)$. -/
theorem rlIntegral_one_derivWithin {a b x : ℝ} {f : ℝ → E}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hx : x ∈ Icc a b) :
    rlIntegral 1 a (derivWithin f (Icc a b)) x = f x - f a := by
  rw [rlIntegral_one_eq_setIntegral]
  have hcongr : ∫ t in Ioo a x, derivWithin f (Icc a b) t = ∫ t in Ioo a x, deriv f t := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    exact derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2))
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.1]
  exact intervalIntegral.integral_deriv_of_contDiffOn_Icc
    (hf.mono (Icc_subset_Icc_right hx.2)) hx.1

/-- Fundamental theorem of calculus on $[a, b]$: for $f \in C^1([a, b])$ and $x \in [a, b]$,
$f(x) = f(a) + J_a^1(D f)(x)$. -/
theorem eq_add_rlIntegral_one_derivWithin {a b x : ℝ} {f : ℝ → E}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hx : x ∈ Icc a b) :
    f x = f a + rlIntegral 1 a (derivWithin f (Icc a b)) x :=
  eq_add_of_sub_eq' (rlIntegral_one_derivWithin hf hx).symm

/-- Exact Taylor–RL integral remainder formula for $f \in C^k([a, b])$ ($a < b$):
$f(x) - T_k[f; a](x) = J_a^k (D^k f - (D^k f)(a))(x)$ for all $x \in [a, b]$. -/
theorem sub_taylorPolyWithin_succ_eq_rlIntegral {k : ℕ} {a b x : ℝ} {f : ℝ → E}
    (hab : a < b) (hf : ContDiffOn ℝ k f (Icc a b)) (hx : x ∈ Icc a b) :
    f x - taylorPolyWithin (k + 1) f a b x =
      rlIntegral (k : ℝ) a
        (fun t ↦ iteratedDerivWithin k f (Icc a b) t - iteratedDerivWithin k f (Icc a b) a) x := by
  induction k generalizing f x with
  | zero =>
    simp
  | succ k ih =>
    have hunique := uniqueDiffOn_Icc hab
    have hf1 : ContDiffOn ℝ 1 f (Icc a b) := hf.of_le (by exact_mod_cast Nat.succ_pos k)
    have hpoly_cd : ContDiffOn ℝ 1 (taylorPolyWithin (k + 2) f a b) (Icc a b) :=
      (contDiff_taylorPolyWithin (k + 2) f a b).contDiffOn.of_le (by simp)
    have hsub_cd : ContDiffOn ℝ 1 (fun t ↦ f t - taylorPolyWithin (k + 2) f a b t) (Icc a b) :=
      hf1.sub hpoly_cd
    have hftc := rlIntegral_one_derivWithin hsub_cd hx
    have hpoly_a : taylorPolyWithin (k + 2) f a b a = f a :=
      taylorPolyWithin_at_left (by omega) f a b
    rw [hpoly_a, sub_self, sub_zero] at hftc
    have hder_sub : EqOn (derivWithin (fun t ↦ f t - taylorPolyWithin (k + 2) f a b t) (Icc a b))
        (fun t ↦ derivWithin f (Icc a b) t -
          taylorPolyWithin (k + 1) (derivWithin f (Icc a b)) a b t)
        (Icc a b) := fun t ht ↦ by
      rw [show (fun s ↦ f s - taylorPolyWithin (k + 2) f a b s) =
          f - taylorPolyWithin (k + 2) f a b from rfl,
        derivWithin_sub (hf1.differentiableOn (by simp) t ht)
          (hpoly_cd.differentiableOn (by simp) t ht),
        derivWithin_taylorPolyWithin_succ hab ht f]
    have hfd_cd : ContDiffOn ℝ k (derivWithin f (Icc a b)) (Icc a b) := by
      have hf_succ : ContDiffOn ℝ ((k : ℕ∞ω) + 1) f (Icc a b) := by
        simpa [Nat.cast_add] using hf
      exact hf_succ.derivWithin hunique le_rfl
    have hrem_cont : ContinuousOn
        (fun t ↦ iteratedDerivWithin (k + 1) f (Icc a b) t -
          iteratedDerivWithin (k + 1) f (Icc a b) a) (Icc a b) :=
      (hf.continuousOn_iteratedDerivWithin le_rfl hunique).sub continuousOn_const
    rw [← hftc, rlIntegral_congr (hder_sub.mono (Icc_subset_Icc_right hx.2)) hx.1]
    have hcongr_ih : EqOn
        (fun t ↦ derivWithin f (Icc a b) t -
          taylorPolyWithin (k + 1) (derivWithin f (Icc a b)) a b t)
        (rlIntegral (k : ℝ) a (fun t ↦
          iteratedDerivWithin (k + 1) f (Icc a b) t -
            iteratedDerivWithin (k + 1) f (Icc a b) a)) (Icc a b) := fun t ht ↦ by
      dsimp only
      rw [ih hfd_cd ht]
      simp only [iteratedDerivWithin_succ']
    rw [rlIntegral_congr (hcongr_ih.mono (Icc_subset_Icc_right hx.2)) hx.1,
      rlIntegral_rlIntegral zero_le_one (Nat.cast_nonneg k) hrem_cont hx,
      add_comm (1 : ℝ) (k : ℝ), Nat.cast_add, Nat.cast_one]

/-- Exact Taylor–RL integral remainder formula for $f \in C^m([a, b])$ ($1 \le m$, $a < b$):
$f(x) - T_{m-1}[f; a](x) = J_a^m (D^m f)(x)$ for all $x \in [a, b]$. -/
theorem sub_taylorPolyWithin_eq_rlIntegral {m : ℕ} (hm : 1 ≤ m) {a b x : ℝ} {f : ℝ → E}
    (hab : a < b) (hf : ContDiffOn ℝ m f (Icc a b)) (hx : x ∈ Icc a b) :
    f x - taylorPolyWithin m f a b x =
      rlIntegral (m : ℝ) a (iteratedDerivWithin m f (Icc a b)) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hfk : ContDiffOn ℝ k f (Icc a b) := hf.of_le (by exact_mod_cast Nat.le_succ k)
  rw [sub_taylorPolyWithin_succ_eq_rlIntegral hab hfk hx]
  have hunique := uniqueDiffOn_Icc hab
  have hdk_cd1 : ContDiffOn ℝ 1 (iteratedDerivWithin k f (Icc a b)) (Icc a b) :=
    ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hunique).mp hf).2
  have hcongr : EqOn
      (fun t ↦ iteratedDerivWithin k f (Icc a b) t - iteratedDerivWithin k f (Icc a b) a)
      (rlIntegral 1 a (iteratedDerivWithin (k + 1) f (Icc a b))) (Icc a b) := fun t ht ↦ by
    dsimp only
    rw [← rlIntegral_one_derivWithin hdk_cd1 ht, iteratedDerivWithin_succ]
  have hd_succ_cont : ContinuousOn (iteratedDerivWithin (k + 1) f (Icc a b)) (Icc a b) :=
    hf.continuousOn_iteratedDerivWithin le_rfl hunique
  have hord : (k : ℝ) + 1 = ((k.succ : ℕ) : ℝ) := by push_cast; rfl
  rw [rlIntegral_congr (hcongr.mono (Icc_subset_Icc_right hx.2)) hx.1,
    rlIntegral_rlIntegral (Nat.cast_nonneg k) zero_le_one hd_succ_cont hx, hord]

/-- Miller–Ross commutation (`Theorem 2(b)`): if $g \in C^1([a, b])$ ($a < b$) and $g(a) = 0$,
then for all $\alpha \ge 0$, $J_a^\alpha g \in C^1([a, b])$ and
$D(J_a^\alpha g)(x) = J_a^\alpha(Dg)(x)$ for all $x \in [a, b]$. -/
theorem derivWithin_rlIntegral_eq_rlIntegral_derivWithin {α a b : ℝ} {g : ℝ → E}
    (hα : 0 ≤ α) (hab : a < b) (hg : ContDiffOn ℝ 1 g (Icc a b)) (hga : g a = 0) :
    ContDiffOn ℝ 1 (rlIntegral α a g) (Icc a b) ∧
      ∀ x ∈ Icc a b,
        derivWithin (rlIntegral α a g) (Icc a b) x =
          rlIntegral α a (derivWithin g (Icc a b)) x := by
  have hunique := uniqueDiffOn_Icc hab
  have hdg_cont : ContinuousOn (derivWithin g (Icc a b)) (Icc a b) :=
    hg.continuousOn_derivWithin hunique le_rfl
  have hg_ftc : EqOn g (rlIntegral 1 a (derivWithin g (Icc a b))) (Icc a b) := fun t ht ↦ by
    rw [rlIntegral_one_derivWithin hg ht, hga, sub_zero]
  have hcomm : EqOn (rlIntegral α a g)
      (rlIntegral 1 a (rlIntegral α a (derivWithin g (Icc a b)))) (Icc a b) := fun t ht ↦ by
    rw [rlIntegral_congr (hg_ftc.mono (Icc_subset_Icc_right ht.2)) ht.1,
      rlIntegral_rlIntegral hα zero_le_one hdg_cont ht, add_comm α 1,
      ← rlIntegral_rlIntegral zero_le_one hα hdg_cont ht]
  have hJ_cont : ContinuousOn (rlIntegral α a (derivWithin g (Icc a b))) (Icc a b) :=
    continuousOn_rlIntegral hα hab.le hdg_cont
  have h1_cd := contDiffOn_rlIntegral_one hab hJ_cont
  refine ⟨h1_cd.congr hcomm, fun x hx ↦ ?_⟩
  rw [derivWithin_congr hcomm (hcomm hx), derivWithin_rlIntegral_one hab hJ_cont hx]

/-- Diethelm Lemma 2.12: if $f \in C^1([a, b])$ ($a < b$) and $f(a) = 0$, then for every
$0 \le \beta \le 1$, $f$ is continuously Riemann–Liouville $\beta$-differentiable on $[a, b]$
and ${}^{RL}D_a^\beta f = J_a^{1 - \beta}(D f)$ on $[a, b]$. -/
theorem isContRLDiffOn_of_contDiffOn_one_at_left {β a b : ℝ} {f : ℝ → E}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hab : a < b) (hf : ContDiffOn ℝ 1 f (Icc a b))
    (hfa : f a = 0) :
    IsContRLDiffOn β a b f ∧ ∀ x ∈ Icc a b,
      rlDerivWithin β a b f x = rlIntegral (1 - β) a (derivWithin f (Icc a b)) x := by
  rcases eq_or_lt_of_le hβ0 with rfl | hpos
  · refine ⟨isContRLDiffOn_zero_iff.mpr hf.continuousOn, fun x hx ↦ ?_⟩
    rw [rlDerivWithin_zero_order, sub_zero, rlIntegral_one_derivWithin hf hx, hfa, sub_zero]
  · rcases eq_or_lt_of_le hβ1 with rfl | hlt
    · refine ⟨isContRLDiffOn_one_iff.mpr hf, fun x hx ↦ ?_⟩
      rw [rlDerivWithin_one, sub_self, rlIntegral_zero_order]
    · have hceil : Nat.ceil β = 1 :=
        (Nat.ceil_eq_iff Nat.one_ne_zero).mpr ⟨by simpa using hpos, by simpa using hβ1⟩
      have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
      obtain ⟨hcd, hder⟩ := derivWithin_rlIntegral_eq_rlIntegral_derivWithin h1β hab hf hfa
      refine ⟨⟨hβ0, hf.continuousOn, ?_⟩, fun x hx ↦ ?_⟩
      · simpa [hceil] using hcd
      · rw [rlDerivWithin_def, hceil, Nat.cast_one, iteratedDerivWithin_one]
        exact hder x hx

private lemma rlIntegral_sub_taylorPolyWithin_non_nat {α a b x : ℝ} {f : ℝ → E}
    (hα_pos : 0 < α) (hab : a < b)
    (hf : ContDiffOn ℝ ((Nat.ceil α - 1 : ℕ)) f (Icc a b)) (hx : x ∈ Icc a b) :
    rlIntegral ((Nat.ceil α : ℝ) - α) a
        (fun t ↦ f t - taylorPolyWithin (Nat.ceil α) f a b t) x =
      rlIntegral ((Nat.ceil α - 1 : ℕ) : ℝ) a
        (rlIntegral ((Nat.ceil α : ℝ) - α) a
          (fun t ↦ iteratedDerivWithin (Nat.ceil α - 1) f (Icc a b) t -
            iteratedDerivWithin (Nat.ceil α - 1) f (Icc a b) a)) x := by
  have hm_pos : 1 ≤ Nat.ceil α := Nat.ceil_pos.mpr hα_pos
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.ceil α ≠ 0)
  have hk_sub : Nat.ceil α - 1 = k := by omega
  rw [hk_sub] at hf ⊢
  set u : ℝ → E := fun t ↦
    iteratedDerivWithin k f (Icc a b) t - iteratedDerivWithin k f (Icc a b) a
  have hu_cont : ContinuousOn u (Icc a b) :=
    (hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)).sub continuousOn_const
  have hmα_nn : 0 ≤ (Nat.ceil α : ℝ) - α := sub_nonneg.mpr (Nat.le_ceil α)
  have hcongr : EqOn (fun t ↦ f t - taylorPolyWithin (Nat.ceil α) f a b t)
      (rlIntegral (k : ℝ) a u) (Icc a b) := fun t ht ↦ by
    dsimp only
    rw [hk, Nat.succ_eq_add_one, sub_taylorPolyWithin_succ_eq_rlIntegral hab hf ht]
  rw [rlIntegral_congr (hcongr.mono (Icc_subset_Icc_right hx.2)) hx.1,
    rlIntegral_rlIntegral hmα_nn (Nat.cast_nonneg k) hu_cont hx,
    add_comm ((Nat.ceil α : ℝ) - α) (k : ℝ),
    ← rlIntegral_rlIntegral (Nat.cast_nonneg k) hmα_nn hu_cont hx]

/-- Equivalence between `IsContCaputoDiffOn α` (for non-integer $\alpha > 0$) and
`IsContCaputoDiffOn (α - (⌈α⌉ - 1))` on the `(⌈α⌉ - 1)`-th derivative of $f$ (as well as
`IsContRLDiffOn (α - (⌈α⌉ - 1))` on $D^{⌈α⌉-1} f - D^{⌈α⌉-1} f(a)$). -/
theorem isContCaputoDiffOn_non_nat_iff {α a b : ℝ} {f : ℝ → E}
    (hα_pos : 0 < α) (hα_nonnat : ∀ n : ℕ, α ≠ n) (hab : a < b) :
    IsContCaputoDiffOn α a b f ↔
      ContDiffOn ℝ ((Nat.ceil α - 1 : ℕ)) f (Icc a b) ∧
        IsContCaputoDiffOn (α - ((Nat.ceil α - 1 : ℕ) : ℝ)) a b
          (iteratedDerivWithin (Nat.ceil α - 1) f (Icc a b)) := by
  have hm_pos : 1 ≤ Nat.ceil α := Nat.ceil_pos.mpr hα_pos
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.ceil α ≠ 0)
  have hk_sub : Nat.ceil α - 1 = k := by omega
  have hlo : (k : ℝ) < α := by
    by_contra hle; push Not at hle; exact absurd (Nat.ceil_le.mpr hle) (by omega)
  have hhi : α < (Nat.ceil α : ℝ) :=
    lt_of_le_of_ne (Nat.le_ceil α) (fun h ↦ hα_nonnat (Nat.ceil α) h)
  have hβ0 : 0 < α - (k : ℝ) := sub_pos.mpr hlo
  have hβ1 : α - (k : ℝ) < 1 := by
    have hm_real : (Nat.ceil α : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hk
    linarith
  have hβ_ceil : Nat.ceil (α - (k : ℝ)) = 1 :=
    (Nat.ceil_eq_iff Nat.one_ne_zero).mpr ⟨by simpa using hβ0, by simpa using hβ1.le⟩
  have hmα_eq : (Nat.ceil α : ℝ) - α = 1 - (α - (k : ℝ)) := by
    have hm_real : (Nat.ceil α : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hk
    linarith
  have hunique := uniqueDiffOn_Icc hab
  rw [hk_sub]
  constructor
  · rintro ⟨_, hfk, hrl⟩
    have hfk' : ContDiffOn ℝ k f (Icc a b) := by rwa [hk_sub] at hfk
    refine ⟨hfk', ?_⟩
    rw [isContCaputoDiffOn_of_pos_lt_one_iff hβ0 hβ1, isContRLDiffOn_iff]
    set u : ℝ → E := fun t ↦
      iteratedDerivWithin k f (Icc a b) t - iteratedDerivWithin k f (Icc a b) a
    have hu_cont : ContinuousOn u (Icc a b) :=
      (hfk'.continuousOn_iteratedDerivWithin le_rfl hunique).sub continuousOn_const
    have hcongr : EqOn (rlIntegral ((Nat.ceil α : ℝ) - α) a
          (fun t ↦ f t - taylorPolyWithin (Nat.ceil α) f a b t))
        (rlIntegral (k : ℝ) a (rlIntegral (1 - (α - (k : ℝ))) a u)) (Icc a b) := fun t ht ↦ by
      rw [rlIntegral_sub_taylorPolyWithin_non_nat hα_pos hab hfk ht, hmα_eq, hk_sub]
    have hJk_cd : ContDiffOn ℝ (k + 1 : ℕ)
        (rlIntegral (k : ℝ) a (rlIntegral (1 - (α - (k : ℝ))) a u)) (Icc a b) := by
      have hcd := hrl.contDiffOn_rlIntegral
      rw [hk] at hcd
      exact hcd.congr fun t ht ↦ by simpa [hk] using (hcongr ht).symm
    have hJk_der : EqOn
        (iteratedDerivWithin k (rlIntegral (k : ℝ) a (rlIntegral (1 - (α - (k : ℝ))) a u))
          (Icc a b))
        (rlIntegral (1 - (α - (k : ℝ))) a u) (Icc a b) := fun t ht ↦
      iteratedDerivWithin_rlIntegral_nat_self hab
        (continuousOn_rlIntegral (sub_nonneg.mpr hβ1.le) hab.le hu_cont) ht
    have hv_cd1 : ContDiffOn ℝ 1 (rlIntegral (1 - (α - (k : ℝ))) a u) (Icc a b) := by
      have hsub := ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hunique).mp
        hJk_cd).2
      exact hsub.congr fun t ht ↦ (hJk_der ht).symm
    refine ⟨hβ0.le, hu_cont, ?_⟩
    simpa [hβ_ceil] using hv_cd1
  · rintro ⟨hfk, hcap⟩
    rw [isContCaputoDiffOn_of_pos_lt_one_iff hβ0 hβ1] at hcap
    have hfk' : ContDiffOn ℝ ((Nat.ceil α - 1 : ℕ)) f (Icc a b) := by rwa [hk_sub]
    refine ⟨hα_pos.le, hfk', hα_pos.le, hfk.continuousOn.sub
      (contDiff_taylorPolyWithin _ _ a b).continuous.continuousOn, ?_⟩
    set u : ℝ → E := fun t ↦
      iteratedDerivWithin k f (Icc a b) t - iteratedDerivWithin k f (Icc a b) a
    set v : ℝ → E := rlIntegral (1 - (α - (k : ℝ))) a u
    have hv_cd1 : ContDiffOn ℝ 1 v (Icc a b) := by
      simpa [hβ_ceil] using hcap.contDiffOn_rlIntegral
    have hva : v a = 0 := rlIntegral_same (sub_pos.mpr hβ1) a u
    have hv_eq : EqOn v (rlIntegral 1 a (derivWithin v (Icc a b))) (Icc a b) := fun t ht ↦ by
      rw [rlIntegral_one_derivWithin hv_cd1 ht, hva, sub_zero]
    have hdv_cont : ContinuousOn (derivWithin v (Icc a b)) (Icc a b) :=
      hv_cd1.continuousOn_derivWithin hunique le_rfl
    have hJ_eq : EqOn (rlIntegral ((Nat.ceil α : ℝ) - α) a
          (fun t ↦ f t - taylorPolyWithin (Nat.ceil α) f a b t))
        (rlIntegral ((k + 1 : ℕ) : ℝ) a (derivWithin v (Icc a b))) (Icc a b) := fun t ht ↦ by
      rw [rlIntegral_sub_taylorPolyWithin_non_nat hα_pos hab hfk' ht,
        hmα_eq, hk_sub, rlIntegral_congr (hv_eq.mono (Icc_subset_Icc_right ht.2)) ht.1,
        rlIntegral_rlIntegral (Nat.cast_nonneg k) zero_le_one hdv_cont ht,
        Nat.cast_add, Nat.cast_one]
    rw [hk]
    exact (contDiffOn_rlIntegral_nat hab hdv_cont).congr fun t ht ↦ by
      simpa [hk] using hJ_eq ht

/-- For non-integer $\alpha > 0$ and $f \in C^{\lceil\alpha\rceil - 1}([a, b])$ ($a < b$),
`caputoDerivWithin α a b f x = caputoDerivWithin (α - (⌈α⌉ - 1)) a b (D^{⌈α⌉ - 1} f) x`
for all $x \in [a, b]$. -/
theorem caputoDerivWithin_eq_non_nat_reduce {α a b x : ℝ} {f : ℝ → E}
    (hα_pos : 0 < α) (hα_nonnat : ∀ n : ℕ, α ≠ n) (hab : a < b)
    (hf : ContDiffOn ℝ ((Nat.ceil α - 1 : ℕ)) f (Icc a b)) (hx : x ∈ Icc a b) :
    caputoDerivWithin α a b f x =
      caputoDerivWithin (α - ((Nat.ceil α - 1 : ℕ) : ℝ)) a b
        (iteratedDerivWithin (Nat.ceil α - 1) f (Icc a b)) x := by
  have hm_pos : 1 ≤ Nat.ceil α := Nat.ceil_pos.mpr hα_pos
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.ceil α ≠ 0)
  have hk_sub : Nat.ceil α - 1 = k := by omega
  have hlo : (k : ℝ) < α := by
    by_contra hle; push Not at hle; exact absurd (Nat.ceil_le.mpr hle) (by omega)
  have hhi : α < (Nat.ceil α : ℝ) :=
    lt_of_le_of_ne (Nat.le_ceil α) (fun h ↦ hα_nonnat (Nat.ceil α) h)
  have hβ0 : 0 < α - (k : ℝ) := sub_pos.mpr hlo
  have hβ1 : α - (k : ℝ) < 1 := by
    have hm_real : (Nat.ceil α : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hk
    linarith
  have hmα_eq : (Nat.ceil α : ℝ) - α = 1 - (α - (k : ℝ)) := by
    have hm_real : (Nat.ceil α : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hk
    linarith
  have hf' : ContDiffOn ℝ k f (Icc a b) := by rwa [hk_sub] at hf
  rw [hk_sub]
  set u : ℝ → E := fun t ↦
    iteratedDerivWithin k f (Icc a b) t - iteratedDerivWithin k f (Icc a b) a
  have hu_cont : ContinuousOn u (Icc a b) :=
    (hf'.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)).sub continuousOn_const
  have hv_cont : ContinuousOn (rlIntegral (1 - (α - (k : ℝ))) a u) (Icc a b) :=
    continuousOn_rlIntegral (sub_nonneg.mpr hβ1.le) hab.le hu_cont
  have hcongr : EqOn (rlIntegral ((Nat.ceil α : ℝ) - α) a
        (fun t ↦ f t - taylorPolyWithin (Nat.ceil α) f a b t))
      (rlIntegral (k : ℝ) a (rlIntegral (1 - (α - (k : ℝ))) a u)) (Icc a b) := fun t ht ↦ by
    rw [rlIntegral_sub_taylorPolyWithin_non_nat hα_pos hab hf ht, hmα_eq, hk_sub]
  have hdcongr : EqOn
      (iteratedDerivWithin k (rlIntegral (k : ℝ) a (rlIntegral (1 - (α - (k : ℝ))) a u))
        (Icc a b))
      (rlIntegral (1 - (α - (k : ℝ))) a u) (Icc a b) := fun t ht ↦
    iteratedDerivWithin_rlIntegral_nat_self hab hv_cont ht
  have hrl_eq : rlIntegral (1 - (α - (k : ℝ))) a u =
      riemannLiouvilleIntegral (1 - (α - (k : ℝ))) a u :=
    funext fun t ↦ rlIntegral_of_pos (sub_pos.mpr hβ1) a u t
  rw [caputoDerivWithin_def, rlDerivWithin_def, iteratedDerivWithin_congr hcongr hx, hk,
    iteratedDerivWithin_succ, derivWithin_congr hdcongr (hdcongr hx), hrl_eq,
    caputoDerivWithin_of_pos_lt_one hβ0 hβ1, rlDerivWithin_of_pos_lt_one hβ0 hβ1]

/-- Diethelm Lemma 3.11: if $f \in C^{\lceil \alpha \rceil}([a, b])$ ($\alpha \ge 0$, $a < b$),
then $f$ is continuously Caputo $\alpha$-differentiable on $[a, b]$,
${}^C D_a^\alpha f(x) = J_a^{\lceil \alpha \rceil - \alpha}(D^{\lceil \alpha \rceil} f)(x)$
for all $x \in [a, b]$, and if $\alpha \notin \mathbb{N}$ then $({}^C D_a^\alpha f)(a) = 0$. -/
theorem isContCaputoDiffOn_of_contDiffOn_ceil {α a b : ℝ} {f : ℝ → E}
    (hα : 0 ≤ α) (hab : a < b) (hf : ContDiffOn ℝ (Nat.ceil α) f (Icc a b)) :
    IsContCaputoDiffOn α a b f ∧
      (∀ x ∈ Icc a b,
        caputoDerivWithin α a b f x =
          rlIntegral ((Nat.ceil α : ℝ) - α) a
            (iteratedDerivWithin (Nat.ceil α) f (Icc a b)) x) ∧
      ((∀ n : ℕ, α ≠ n) → caputoDerivWithin α a b f a = 0) := by
  by_cases hnat : ∃ n : ℕ, α = n
  · obtain ⟨n, rfl⟩ := hnat
    refine ⟨isContCaputoDiffOn_natCast_iff.mpr (by simpa using hf), fun x hx ↦ ?_, fun h ↦ ?_⟩
    · rw [caputoDerivWithin_natCast hab hx f (by simpa using hf), Nat.ceil_natCast]
      simp
    · exact absurd rfl (h n)
  · push Not at hnat
    have hα_pos : 0 < α := lt_of_le_of_ne hα (fun h ↦ hnat 0 (by exact_mod_cast h.symm))
    have hm_pos : 1 ≤ Nat.ceil α := Nat.ceil_pos.mpr hα_pos
    have hunique := uniqueDiffOn_Icc hab
    have hfk : ContDiffOn ℝ ((Nat.ceil α - 1 : ℕ)) f (Icc a b) :=
      hf.of_le (Nat.cast_le.mpr (Nat.sub_le (Nat.ceil α) 1))
    have hdm_cont : ContinuousOn (iteratedDerivWithin (Nat.ceil α) f (Icc a b)) (Icc a b) :=
      hf.continuousOn_iteratedDerivWithin le_rfl hunique
    have hmα_pos : 0 < (Nat.ceil α : ℝ) - α := sub_pos.mpr
      (lt_of_le_of_ne (Nat.le_ceil α) (fun h ↦ hnat (Nat.ceil α) h))
    have hJ_cont : ContinuousOn
        (rlIntegral ((Nat.ceil α : ℝ) - α) a (iteratedDerivWithin (Nat.ceil α) f (Icc a b)))
        (Icc a b) :=
      continuousOn_rlIntegral hmα_pos.le hab.le hdm_cont
    have hcongr : EqOn (rlIntegral ((Nat.ceil α : ℝ) - α) a
          (fun t ↦ f t - taylorPolyWithin (Nat.ceil α) f a b t))
        (rlIntegral (Nat.ceil α : ℝ) a
          (rlIntegral ((Nat.ceil α : ℝ) - α) a (iteratedDerivWithin (Nat.ceil α) f (Icc a b))))
        (Icc a b) := fun t ht ↦ by
      have hsub : EqOn (fun s ↦ f s - taylorPolyWithin (Nat.ceil α) f a b s)
          (rlIntegral (Nat.ceil α : ℝ) a (iteratedDerivWithin (Nat.ceil α) f (Icc a b)))
          (Icc a b) := fun s hs ↦ sub_taylorPolyWithin_eq_rlIntegral hm_pos hab hf hs
      rw [rlIntegral_congr (hsub.mono (Icc_subset_Icc_right ht.2)) ht.1,
        rlIntegral_rlIntegral hmα_pos.le (Nat.cast_nonneg _) hdm_cont ht,
        add_comm ((Nat.ceil α : ℝ) - α),
        ← rlIntegral_rlIntegral (Nat.cast_nonneg _) hmα_pos.le hdm_cont ht]
    have hcd_rl : IsContRLDiffOn α a b
        (fun t ↦ f t - taylorPolyWithin (Nat.ceil α) f a b t) := by
      refine ⟨hα, hf.continuousOn.sub (contDiff_taylorPolyWithin _ _ a b).continuous.continuousOn,
        ?_⟩
      exact (contDiffOn_rlIntegral_nat hab hJ_cont).congr hcongr
    refine ⟨⟨hα, hfk, hcd_rl⟩, fun x hx ↦ ?_, fun _ ↦ ?_⟩
    · rw [caputoDerivWithin_def, rlDerivWithin_def, iteratedDerivWithin_congr hcongr hx]
      exact iteratedDerivWithin_rlIntegral_nat_self hab hJ_cont hx
    · rw [caputoDerivWithin_def, rlDerivWithin_def,
        iteratedDerivWithin_congr hcongr ⟨le_rfl, hab.le⟩,
        iteratedDerivWithin_rlIntegral_nat_self hab hJ_cont ⟨le_rfl, hab.le⟩,
        rlIntegral_same hmα_pos]

/-! ### 5. Non-Vacuity Witnesses -/

/-- Nontrivial witness for `IsContRLDiffOn`: `id` is continuously RL $(1 / 2)$-differentiable
on $[0, 1]$ with nonzero derivative at $1$. -/
theorem exists_isContRLDiffOn_witness :
    ∃ f : ℝ → ℝ, IsContRLDiffOn (1 / 2) 0 1 f ∧ rlDerivWithin (1 / 2) 0 1 f 1 ≠ 0 := by
  have hid : ContDiffOn ℝ 1 (id : ℝ → ℝ) (Icc 0 1) := by fun_prop
  obtain ⟨hrl, hder⟩ := isContRLDiffOn_of_contDiffOn_one_at_left (β := 1 / 2)
    (by norm_num) (by norm_num) zero_lt_one hid rfl
  refine ⟨id, hrl, ?_⟩
  rw [hder 1 ⟨zero_le_one, le_rfl⟩]
  have hd : EqOn (derivWithin (id : ℝ → ℝ) (Icc 0 1)) (fun _ ↦ 1) (Icc 0 1) := fun t ht ↦
    derivWithin_id t (Icc 0 1) ((uniqueDiffOn_Icc zero_lt_one).uniqueDiffWithinAt ht)
  rw [rlIntegral_congr hd zero_le_one, rlIntegral_const (by norm_num) zero_le_one (1 : ℝ),
    smul_eq_mul, mul_one]
  have hG : 0 < Real.Gamma (1 - (1 / 2 : ℝ) + 1) := Real.Gamma_pos_of_pos (by norm_num)
  exact ne_of_gt (by positivity)

/-- Nontrivial witness for `IsContCaputoDiffOn`: $t \mapsto t^2 + 1$ is continuously Caputo
$(3 / 2)$-differentiable on $[0, 1]$ with nonzero initial value and nonzero Caputo derivative
at $1$. -/
theorem exists_isContCaputoDiffOn_witness :
    ∃ f : ℝ → ℝ, IsContCaputoDiffOn (3 / 2) 0 1 f ∧ f 0 ≠ 0 ∧
      caputoDerivWithin (3 / 2) 0 1 f 1 ≠ 0 := by
  let f : ℝ → ℝ := fun t ↦ t ^ 2 + 1
  have hceil : Nat.ceil (3 / 2 : ℝ) = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  have hcd : ContDiffOn ℝ (Nat.ceil (3 / 2 : ℝ)) f (Icc 0 1) := by
    rw [hceil]; fun_prop
  obtain ⟨hcap, hval, _⟩ := isContCaputoDiffOn_of_contDiffOn_ceil (by norm_num) zero_lt_one hcd
  refine ⟨f, hcap, by norm_num [f], ?_⟩
  rw [hval 1 ⟨zero_le_one, le_rfl⟩, hceil]
  have hd2 : EqOn (iteratedDerivWithin 2 f (Icc 0 1)) (fun _ ↦ 2) (Icc 0 1) := fun t ht ↦ by
    have hsm : ContDiff ℝ ∞ f := by fun_prop
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hsm.contDiffAt.of_le (by simp)) ht]
    have hdsum : iteratedDeriv 2 f t = iteratedDeriv 2 (fun s : ℝ ↦ s ^ 2) t := by
      have hc1 : ContDiffAt ℝ 2 (fun s : ℝ ↦ s ^ 2) t := by fun_prop
      have hc2 : ContDiffAt ℝ 2 (fun _ : ℝ ↦ (1 : ℝ)) t := by fun_prop
      rw [show f = (fun s : ℝ ↦ s ^ 2) + (fun _ ↦ 1) from rfl,
        iteratedDeriv_add hc1 hc2, iteratedDeriv_const, ite_eq_right (by norm_num), add_zero]
    rw [hdsum, iteratedDeriv_pow]
    norm_num [Nat.descFactorial]
  rw [rlIntegral_congr hd2 zero_le_one, rlIntegral_const (by norm_num) zero_le_one (2 : ℝ),
    smul_eq_mul]
  have hG : 0 < Real.Gamma (((2 : ℕ) : ℝ) - 3 / 2 + 1) := Real.Gamma_pos_of_pos (by norm_num)
  exact ne_of_gt (by positivity)

end CalculusBridges

end Papers.arxiv_2107_08914
