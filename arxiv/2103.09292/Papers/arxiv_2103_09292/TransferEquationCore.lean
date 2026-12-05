module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James David Nixon, "Second Order Transfer
   Equations; and Generalizations to Arbitrary Orders", arXiv:2103.09292,
   https://arxiv.org/abs/2103.09292. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Core Existence Theory for Arbitrary-Order Holomorphic Transfer Equations

This module formalizes the existence, local contraction, rightward continuation, uniqueness, and
gluing theory for arbitrary $k$-th order holomorphic transfer equations
$$y(s + k) = F\bigl(s, y(s), y(s + 1), \dots, y(s + k - 1)\bigr)$$
on an arbitrary horizontal strip $\mathcal{S} \subseteq \mathbb{C}$, under standard Lean axioms.

Rather than passing an unproved global infinite-composition family directly into the contraction
argument, the existence proof here constructs the solution on each compactly-bounded sub-strip
$\{s \in \mathbb{C} : b_1 < \mathrm{Im}(s) < b_2\}$ with $\ell < b_1 < b_2 < h$ via a Picard
iteration in a sufficiently far-left half-strip $\mathrm{Re}(s) < -J$, establishes a
coordinatewise Cauchy Lipschitz bound with contraction constant $1 / 4$, passes to the uniform
holomorphic limit, continues rightward by recursion on the real-part shift, proves uniqueness of
left-bounded solutions on each sub-strip, and glues along a monotone exhaustion of $(\ell, h)$.

## Main declarations

* `Papers.arxiv_2103_09292.IsHorizontalStrip`, `isHorizontalStrip_def`, `isHorizontalStrip_iff`,
  `isHorizontalStrip_univ`, `isHorizontalStrip_symm`, `IsHorizontalStrip.isOpen`,
  `IsHorizontalStrip.convex`, `IsHorizontalStrip.isPreconnected`, `IsHorizontalStrip.nonempty`,
  `IsHorizontalStrip.add_real_mem`, `IsHorizontalStrip.sub_real_mem`: horizontal strips
  $\{s \in \mathbb{C} : \ell < \mathrm{Im}(s) < h\}$ for $\ell < h$ in $\overline{\mathbb{R}}$.
* `Papers.arxiv_2103_09292.summable_sSup_transfer_iff`: equivalence between summability of
  sup-norms on $K \times N^k$ and existence of a summable dominating sequence $c : \mathbb{N} \to
  \mathbb{R}$.
* `Papers.arxiv_2103_09292.norm_sub_le_of_differentiableOn_pi_ball` and
  `Papers.arxiv_2103_09292.norm_sub_le_quarter_of_differentiableOn_pi_ball`: Cauchy
  coordinate-Lipschitz estimates on complex polydiscs via single-variable Cauchy estimates and
  mean-value telescoping.
* `Papers.arxiv_2103_09292.eqOn_transfer_substrip` and
  `Papers.arxiv_2103_09292.exists_holomorphic_transfer_substrip`: left-bounded uniqueness and
  Picard-iteration existence with rightward continuation on open sub-strips.
* `Papers.arxiv_2103_09292.exists_holomorphic_transfer_solution_leftBounded`,
  `Papers.arxiv_2103_09292.exists_holomorphic_transfer_solution`, and
  `Papers.arxiv_2103_09292.exists_holomorphic_secondOrder_transfer_solution`: repaired main
  existence theorems for arbitrary order $k \in \mathbb{N}$ and second order $k = 2$.

## Source correspondence

* Nixon (`arXiv:2103.09292v1`), Section 1 (``) and Section 4 (``,
  *Existence Of Solutions For $k$'th Order Transfer Equations*):
  `exists_holomorphic_transfer_solution` and `exists_holomorphic_secondOrder_transfer_solution`.

## Formalization Notes

* In Nixon (`arXiv:2103.09292v1`), the main existence theorem assumes only $A \in \mathbb{C}$
  while requiring $y : \mathcal{S} \to \mathcal{G}$; when $A \notin \mathcal{G}$ (for instance
  $\mathcal{S} = \{s \in \mathbb{C} : |\mathrm{Im}(s)| < 1\}$,
  $\mathcal{G} = \{z \in \mathbb{C} : 0 < |z| < 1\}$, $A = 0 \notin \mathcal{G}$, and
  $F(s, z_1, \dots, z_k) = z_1 / (1 + e^{-s})$), no solution $y : \mathcal{S} \to \mathcal{G}$
  exists at all without $A \in \mathcal{G}$. Here the hypothesis `hA : A ∈ G` is made explicit.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2103_09292

/-! ### Unit shift operator -/

/-- The unit complex shift operator `shiftOp y s = y (s + 1)` (`\mathcal{T}` in the source). -/
def shiftOp (y : ℂ → ℂ) (s : ℂ) : ℂ :=
  y (s + 1)

/-- Definitional equality for `shiftOp`. -/
theorem shiftOp_def (y : ℂ → ℂ) : shiftOp y = fun s ↦ y (s + 1) := by
  unfold shiftOp; rfl

/-- Evaluation of `shiftOp` at `s`. -/
@[simp, grind =]
theorem shiftOp_apply (y : ℂ → ℂ) (s : ℂ) : shiftOp y s = y (s + 1) := by
  unfold shiftOp; rfl

/-- Iterating `shiftOp` `n` times shifts the argument by `(n : ℂ)`. -/
@[simp]
theorem shiftOp_iterate (n : ℕ) (y : ℂ → ℂ) (s : ℂ) :
    (shiftOp^[n] y) s = y (s + n) := by
  induction n generalizing y s with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, shiftOp_apply]
    congr 1; push_cast; ring

/-! ### Horizontal strips -/

/-- A subset `S ⊆ ℂ` is a **horizontal strip** if it has the form
`{s : ℂ | l < (s.im : EReal) ∧ (s.im : EReal) < h}` for some extended real bounds `l < h`. -/
def IsHorizontalStrip (S : Set ℂ) : Prop :=
  ∃ l h : EReal, l < h ∧ S = {s : ℂ | l < (s.im : EReal) ∧ (s.im : EReal) < h}

/-- Definitional equality for `IsHorizontalStrip`. -/
theorem isHorizontalStrip_def (S : Set ℂ) :
    IsHorizontalStrip S =
      ∃ l h : EReal, l < h ∧ S = {s : ℂ | l < (s.im : EReal) ∧ (s.im : EReal) < h} := by
  unfold IsHorizontalStrip
  rfl

/-- Characterization of `IsHorizontalStrip`. -/
theorem isHorizontalStrip_iff (S : Set ℂ) :
    IsHorizontalStrip S ↔
      ∃ l h : EReal, l < h ∧ S = {s : ℂ | l < (s.im : EReal) ∧ (s.im : EReal) < h} := by
  unfold IsHorizontalStrip
  rfl

/-- The whole complex plane `ℂ` is a horizontal strip (with bounds `⊥` and `⊤`). -/
theorem isHorizontalStrip_univ : IsHorizontalStrip Set.univ := by
  refine ⟨⊥, ⊤, bot_lt_top, ?_⟩
  ext s
  simp [EReal.bot_lt_coe, EReal.coe_lt_top]

/-- Every symmetric horizontal strip `{s : ℂ | |s.im| < a}` with `0 < a` is a horizontal
strip. -/
theorem isHorizontalStrip_symm {a : ℝ} (ha : 0 < a) :
    IsHorizontalStrip {s : ℂ | |s.im| < a} := by
  refine ⟨((-a : ℝ) : EReal), (a : EReal), EReal.coe_lt_coe_iff.mpr (by linarith), ?_⟩
  ext s
  simp only [Set.mem_ofPred_eq, EReal.coe_lt_coe_iff, abs_lt]

/-- Every real horizontal strip `{s : ℂ | b₁ < s.im ∧ s.im < b₂}` with `b₁ < b₂` is a
horizontal strip. -/
theorem isHorizontalStrip_Ioo {b₁ b₂ : ℝ} (hb : b₁ < b₂) :
    IsHorizontalStrip {s : ℂ | b₁ < s.im ∧ s.im < b₂} := by
  refine ⟨(b₁ : EReal), (b₂ : EReal), EReal.coe_lt_coe_iff.mpr hb, ?_⟩
  ext s
  simp [EReal.coe_lt_coe_iff]

/-- Every horizontal strip is open in `ℂ`. -/
theorem IsHorizontalStrip.isOpen {S : Set ℂ} (hS : IsHorizontalStrip S) : IsOpen S := by
  rcases hS with ⟨l, h, _, rfl⟩
  have hcont : Continuous fun s : ℂ ↦ (s.im : EReal) :=
    continuous_coe_real_ereal.comp Complex.continuous_im
  exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)

/-- Every horizontal strip is real-convex. -/
theorem IsHorizontalStrip.convex {S : Set ℂ} (hS : IsHorizontalStrip S) : Convex ℝ S := by
  rcases hS with ⟨l, h, _, rfl⟩
  intro s₁ hs₁ s₂ hs₂ a b ha hb hab
  have him : (a • s₁ + b • s₂).im = a * s₁.im + b * s₂.im := by
    simp
  have hmin : min s₁.im s₂.im ≤ a * s₁.im + b * s₂.im := by
    calc
      min s₁.im s₂.im = (a + b) * min s₁.im s₂.im := by rw [hab, one_mul]
      _ = a * min s₁.im s₂.im + b * min s₁.im s₂.im := add_mul a b _
      _ ≤ a * s₁.im + b * s₂.im :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
  have hmax : a * s₁.im + b * s₂.im ≤ max s₁.im s₂.im := by
    calc
      a * s₁.im + b * s₂.im ≤ a * max s₁.im s₂.im + b * max s₁.im s₂.im :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = (a + b) * max s₁.im s₂.im := (add_mul a b _).symm
      _ = max s₁.im s₂.im := by rw [hab, one_mul]
  have hlo : l < ((a * s₁.im + b * s₂.im : ℝ) : EReal) := by
    have hmin_coe : l < ((min s₁.im s₂.im : ℝ) : EReal) := by
      rcases le_total s₁.im s₂.im with hle | hle
      · rw [min_eq_left hle]; exact hs₁.1
      · rw [min_eq_right hle]; exact hs₂.1
    exact hmin_coe.trans_le (EReal.coe_le_coe_iff.mpr hmin)
  have hhi : ((a * s₁.im + b * s₂.im : ℝ) : EReal) < h := by
    have hmax_coe : ((max s₁.im s₂.im : ℝ) : EReal) < h := by
      rcases le_total s₁.im s₂.im with hle | hle
      · rw [max_eq_right hle]; exact hs₂.2
      · rw [max_eq_left hle]; exact hs₁.2
    exact (EReal.coe_le_coe_iff.mpr hmax).trans_lt hmax_coe
  rw [Set.mem_ofPred_eq, him]
  exact ⟨hlo, hhi⟩

/-- Every horizontal strip is preconnected. -/
theorem IsHorizontalStrip.isPreconnected {S : Set ℂ} (hS : IsHorizontalStrip S) :
    IsPreconnected S :=
  hS.convex.isPreconnected

/-- Every horizontal strip is nonempty. -/
theorem IsHorizontalStrip.nonempty {S : Set ℂ} (hS : IsHorizontalStrip S) : S.Nonempty := by
  rcases hS with ⟨l, h, hlh, rfl⟩
  obtain ⟨y, hly, hyh⟩ := EReal.exists_between_coe_real hlh
  refine ⟨(y : ℂ) * Complex.I, ?_⟩
  simpa using ⟨hly, hyh⟩

/-- Horizontal strips are invariant under real rightward translation `s ↦ s + r`. -/
theorem IsHorizontalStrip.add_real_mem {S : Set ℂ} (hS : IsHorizontalStrip S) {s : ℂ}
    (hs : s ∈ S) (r : ℝ) : s + r ∈ S := by
  rcases hS with ⟨l, h, _, rfl⟩
  simpa using hs

/-- Horizontal strips are invariant under real leftward translation `s ↦ s - r`. -/
theorem IsHorizontalStrip.sub_real_mem {S : Set ℂ} (hS : IsHorizontalStrip S) {s : ℂ}
    (hs : s ∈ S) (r : ℝ) : s - r ∈ S := by
  rcases hS with ⟨l, h, _, rfl⟩
  simpa using hs

/-! ### Summability equivalence -/

/-- Equivalence between summability of the sup-norms of `F (s - j) z - A` over `K × N^k` and
existence of a summable dominating sequence `c : ℕ → ℝ`. -/
theorem summable_sSup_transfer_iff {k : ℕ} {F : ℂ → (Fin k → ℂ) → ℂ} {A : ℂ}
    {K N : Set ℂ} :
    ((∀ j : ℕ,
        BddAbove ((fun p : ℂ × (Fin k → ℂ) ↦ ‖F (p.1 - ((j + 1 : ℕ) : ℂ)) p.2 - A‖) ''
          (K ×ˢ Set.univ.pi fun _ ↦ N))) ∧
      Summable (fun j : ℕ ↦
        sSup ((fun p : ℂ × (Fin k → ℂ) ↦ ‖F (p.1 - ((j + 1 : ℕ) : ℂ)) p.2 - A‖) ''
          (K ×ˢ Set.univ.pi fun _ ↦ N)))) ↔
      ∃ c : ℕ → ℝ, Summable c ∧
        ∀ j : ℕ, 1 ≤ j → ∀ s ∈ K, ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) →
          ‖F (s - j) z - A‖ ≤ c j := by
  let S_im : ℕ → Set ℝ := fun j ↦
    (fun p : ℂ × (Fin k → ℂ) ↦ ‖F (p.1 - ((j + 1 : ℕ) : ℂ)) p.2 - A‖) ''
      (K ×ˢ Set.univ.pi fun _ ↦ N)
  constructor
  · rintro ⟨hbdd, hsum⟩
    refine ⟨fun j ↦ match j with | 0 => 0 | j + 1 => sSup (S_im j), ?_, ?_⟩
    · rw [← summable_nat_add_iff 1]
      exact hsum
    · intro j hj s hs z hz
      cases j with
      | zero => omega
      | succ m =>
        refine le_csSup (hbdd m) ⟨(s, z), ⟨hs, fun i _ ↦ hz i⟩, rfl⟩
  · rintro ⟨c, hc, hle⟩
    refine ⟨fun j ↦ ⟨c (j + 1), ?_⟩, ?_⟩
    · rintro _ ⟨⟨s, z⟩, ⟨hs, hz⟩, rfl⟩
      exact hle (j + 1) (Nat.succ_pos j) s hs z fun i ↦ hz i (mem_univ i)
    · by_cases hne : (K ×ˢ Set.univ.pi fun _ : Fin k ↦ N).Nonempty
      · obtain ⟨⟨s₀, z₀⟩, hs₀, hz₀⟩ := hne
        have hbdd_j : ∀ j, BddAbove (S_im j) := fun j ↦ ⟨c (j + 1), by
          rintro _ ⟨⟨s, z⟩, ⟨hs, hz⟩, rfl⟩
          exact hle (j + 1) (Nat.succ_pos j) s hs z fun i ↦ hz i (mem_univ i)⟩
        refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) ((summable_nat_add_iff 1).mpr hc)
        · exact (norm_nonneg _).trans
            (le_csSup (hbdd_j j) ⟨(s₀, z₀), ⟨hs₀, hz₀⟩, rfl⟩)
        · refine csSup_le ⟨‖F (s₀ - ((j + 1 : ℕ) : ℂ)) z₀ - A‖,
            ⟨(s₀, z₀), ⟨hs₀, hz₀⟩, rfl⟩⟩ ?_
          rintro _ ⟨⟨s, z⟩, ⟨hs, hz⟩, rfl⟩
          exact hle (j + 1) (Nat.succ_pos j) s hs z fun i ↦ hz i (mem_univ i)
      · have hempty : ∀ j, S_im j = ∅ := by
          intro j
          dsimp only [S_im]
          rw [Set.image_eq_empty]
          exact not_nonempty_iff_eq_empty.mp hne
        change Summable fun j : ℕ ↦ sSup (S_im j)
        simp_rw [hempty, Real.sSup_empty]
        exact summable_zero

/-! ### Cauchy coordinate-Lipschitz estimate -/

/-- **Cauchy coordinate-Lipschitz estimate on a polydisc.** If `f : (Fin k → ℂ) → ℂ` is
holomorphic on the polydisc of radius `2 * δ` around `A` and satisfies `‖f w - A‖ ≤ M` on the
corresponding closed polydisc, then `f` is `(2 * k * M / δ)`-Lipschitz on the closed polydisc of
radius `δ` around `A`. -/
theorem norm_sub_le_of_differentiableOn_pi_ball {k : ℕ} {f : (Fin k → ℂ) → ℂ}
    {A : ℂ} {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hf_diff : DifferentiableOn ℂ f (Set.univ.pi fun _ : Fin k ↦ Metric.ball A (2 * δ)))
    (hf_bd : ∀ w ∈ Set.univ.pi (fun _ : Fin k ↦ Metric.closedBall A (2 * δ)),
      ‖f w - A‖ ≤ M)
    {z z' : Fin k → ℂ}
    (hz : z ∈ Set.univ.pi fun _ : Fin k ↦ Metric.closedBall A δ)
    (hz' : z' ∈ Set.univ.pi fun _ : Fin k ↦ Metric.closedBall A δ) :
    ‖f z - f z'‖ ≤ (2 * (k : ℝ) * M / δ) * ‖z - z'‖ := by
  have hcoord : ∀ (u : Fin k → ℂ), (u ∈ Set.univ.pi fun _ : Fin k ↦ Metric.closedBall A δ) →
      ∀ (i : Fin k) {t₁ t₂ : ℂ}, t₁ ∈ Metric.closedBall A δ → t₂ ∈ Metric.closedBall A δ →
      ‖f (Function.update u i t₁) - f (Function.update u i t₂)‖ ≤ (2 * M / δ) * ‖t₁ - t₂‖ := by
    intro u hu i t₁ t₂ ht₁ ht₂
    let g : ℂ → ℂ := fun t ↦ f (Function.update u i t) - A
    have hmaps_ball : MapsTo (Function.update u i) (Metric.ball A (2 * δ))
        (Set.univ.pi fun _ : Fin k ↦ Metric.ball A (2 * δ)) := by
      intro w hw j _
      by_cases hji : j = i
      · subst hji; simpa using hw
      · simp only [Function.update_of_ne hji]
        exact closedBall_subset_ball (by linarith) (hu j (mem_univ j))
    have hg_diff : DifferentiableOn ℂ g (Metric.ball A (2 * δ)) := by
      have hupd : DifferentiableOn ℂ (Function.update u i) (Metric.ball A (2 * δ)) :=
        fun t _ ↦ (hasFDerivAt_update u t).differentiableAt.differentiableWithinAt
      exact (hf_diff.comp hupd hmaps_ball).sub_const A
    have hg_at : ∀ t ∈ Metric.closedBall A δ, DifferentiableAt ℂ g t := fun t ht ↦
      hg_diff.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) ht))
    have hg_deriv : ∀ t ∈ Metric.closedBall A δ, ‖deriv g t‖ ≤ 2 * M / δ := by
      intro t ht
      have hsub : Metric.ball t δ ⊆ Metric.ball A (2 * δ) :=
        ball_subset_ball' (by rw [mem_closedBall] at ht; linarith)
      have hbd_ball : ∀ w ∈ Metric.ball t δ, ‖g w‖ ≤ M := fun w hw ↦
        hf_bd _ fun j hj ↦ ball_subset_closedBall (hmaps_ball (hsub hw) j hj)
      rw [norm_deriv_eq_norm_fderiv]
      exact TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le (hg_diff.mono hsub) hδ hbd_ball
    have hmv := (convex_closedBall A δ).norm_image_sub_le_of_norm_deriv_le hg_at hg_deriv ht₂ ht₁
    simpa [g] using hmv
  let blend : ℕ → Fin k → ℂ := fun m i ↦ if (i : ℕ) < m then z i else z' i
  have hblend_mem : ∀ m, blend m ∈ Set.univ.pi fun _ : Fin k ↦ Metric.closedBall A δ := by
    intro m i _
    dsimp [blend]
    split_ifs
    · exact hz i (mem_univ i)
    · exact hz' i (mem_univ i)
  have hblend0 : blend 0 = z' := by
    ext i
    simp [blend]
  have hblendk : blend k = z := by
    ext i
    simp [blend, i.isLt]
  have hstep : ∀ m (hm : m < k),
      ‖f (blend (m + 1)) - f (blend m)‖ ≤ (2 * M / δ) * ‖z - z'‖ := by
    intro m hm
    let i₀ : Fin k := ⟨m, hm⟩
    have hb0 : blend m = Function.update (blend m) i₀ (z' i₀) := by
      ext j
      by_cases hj : j = i₀
      · subst hj; simp [blend, i₀]
      · simp [blend, Function.update_of_ne hj]
    have hb1 : blend (m + 1) = Function.update (blend m) i₀ (z i₀) := by
      ext j
      by_cases hj : j = i₀
      · subst hj; simp [blend, i₀]
      · have hjne : (j : ℕ) ≠ m := fun h ↦ hj (Fin.ext h)
        have hlt : (j : ℕ) < m + 1 ↔ (j : ℕ) < m := Nat.lt_succ_iff_lt_or_eq.trans
          (or_iff_left hjne)
        simp [blend, Function.update_of_ne hj, hlt]
    rw [hb1, hb0]
    simp only [Function.update_idem]
    refine (hcoord (blend m) (hblend_mem m) i₀ (hz i₀ (mem_univ i₀))
      (hz' i₀ (mem_univ i₀))).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa [Pi.sub_apply] using norm_le_pi_norm (z - z') i₀
  have htelesc : f z - f z' = ∑ m ∈ Finset.range k, (f (blend (m + 1)) - f (blend m)) := by
    rw [← hblendk, ← hblend0]
    exact (Finset.sum_range_sub (fun m ↦ f (blend m)) k).symm
  calc
    ‖f z - f z'‖ = ‖∑ m ∈ Finset.range k, (f (blend (m + 1)) - f (blend m))‖ := by rw [htelesc]
    _ ≤ ∑ m ∈ Finset.range k, ‖f (blend (m + 1)) - f (blend m)‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.range k, (2 * M / δ) * ‖z - z'‖ := by
      refine Finset.sum_le_sum fun m hm ↦ hstep m (Finset.mem_range.mp hm)
    _ = (k : ℝ) * ((2 * M / δ) * ‖z - z'‖) := by simp
    _ = (2 * (k : ℝ) * M / δ) * ‖z - z'‖ := by ring

/-- When `M = δ / (8 * max 1 k)`, the Cauchy coordinate-Lipschitz estimate yields a `(1 / 4)`
contraction on `Set.univ.pi (fun _ : Fin k ↦ closedBall A δ)`. -/
theorem norm_sub_le_quarter_of_differentiableOn_pi_ball {k : ℕ} {f : (Fin k → ℂ) → ℂ}
    {A : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hf_diff : DifferentiableOn ℂ f (Set.univ.pi fun _ : Fin k ↦ Metric.ball A (2 * δ)))
    (hf_bd : ∀ w ∈ Set.univ.pi (fun _ : Fin k ↦ Metric.closedBall A (2 * δ)),
      ‖f w - A‖ ≤ δ / (8 * max (1 : ℝ) k))
    {z z' : Fin k → ℂ}
    (hz : z ∈ Set.univ.pi fun _ : Fin k ↦ Metric.closedBall A δ)
    (hz' : z' ∈ Set.univ.pi fun _ : Fin k ↦ Metric.closedBall A δ) :
    ‖f z - f z'‖ ≤ (1 / 4 : ℝ) * ‖z - z'‖ := by
  have hM : 0 ≤ δ / (8 * max (1 : ℝ) k) := by positivity
  refine (norm_sub_le_of_differentiableOn_pi_ball hδ hM hf_diff hf_bd hz hz').trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hmax_pos : (0 : ℝ) < max (1 : ℝ) k := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hk_le : (k : ℝ) ≤ max (1 : ℝ) k := le_max_right _ _
  calc
    2 * (k : ℝ) * (δ / (8 * max (1 : ℝ) k)) / δ
      = (k : ℝ) / (4 * max (1 : ℝ) k) := by field_simp; ring
    _ ≤ max (1 : ℝ) k / (4 * max (1 : ℝ) k) :=
      div_le_div_of_nonneg_right hk_le (by positivity)
    _ = 1 / 4 := by field_simp

/-! ### Private auxiliary lemmas for left half-strip bounds, uniqueness, Picard iteration, and
exhaustion -/

private theorem exists_leftHalfStrip_bound {k : ℕ} {S G : Set ℂ} {A : ℂ}
    {F : ℂ → (Fin k → ℂ) → ℂ} {l h : EReal}
    (hS : S = {s : ℂ | l < (s.im : EReal) ∧ (s.im : EReal) < h})
    (hF_sum : ∀ K ⊆ S, IsCompact K → ∀ N ⊆ G, IsCompact N →
      ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
        ∀ s ∈ K, ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) → ‖F (s - j) z - A‖ ≤ c j)
    {δ : ℝ} (hδ : 0 < δ) (hN : Metric.closedBall A (2 * δ) ⊆ G)
    {b₁ b₂ : ℝ} (hl : l < (b₁ : EReal)) (hh : (b₂ : EReal) < h) :
    ∃ J₀ : ℕ, ∀ s : ℂ, s.re < -(J₀ : ℝ) → b₁ ≤ s.im → s.im ≤ b₂ →
      ∀ w ∈ Set.univ.pi (fun _ : Fin k ↦ Metric.closedBall A (2 * δ)),
        ‖F s w - A‖ ≤ δ / (8 * max (1 : ℝ) k) := by
  let K : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc b₁ b₂
  have hK_compact : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK_sub : K ⊆ S := by
    intro s hs
    rw [hS, Set.mem_ofPred_eq]
    have hs_im := hs.2
    exact ⟨hl.trans_le (EReal.coe_le_coe_iff.mpr hs_im.1),
      (EReal.coe_le_coe_iff.mpr hs_im.2).trans_lt hh⟩
  have hN_compact : IsCompact (Metric.closedBall A (2 * δ)) := isCompact_closedBall A (2 * δ)
  obtain ⟨c, hc, hcle⟩ := hF_sum K hK_sub hK_compact (Metric.closedBall A (2 * δ)) hN hN_compact
  let M : ℝ := δ / (8 * max (1 : ℝ) k)
  have hM : 0 < M := by positivity
  obtain ⟨J₀, hJ₀⟩ := Metric.tendsto_atTop.mp hc.tendsto_atTop_zero M hM
  refine ⟨J₀, fun s hs_re hs_im₁ hs_im₂ w hw ↦ ?_⟩
  let j : ℕ := Nat.ceil (-s.re)
  have hj_gt : (J₀ : ℝ) < (j : ℝ) := lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
  have hj_ge : J₀ ≤ j := Nat.le_of_lt (by exact_mod_cast hj_gt)
  have hj_pos : 1 ≤ j := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le J₀)
    (by exact_mod_cast hj_gt))
  have hs_neg_pos : 0 ≤ -s.re := by linarith [(Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
  have hj_lt : (j : ℝ) < -s.re + 1 := Nat.ceil_lt_add_one hs_neg_pos
  have hs₀_mem : s + (j : ℂ) ∈ K := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [add_re, natCast_re]
      linarith [Nat.le_ceil (-s.re)]
    · simp only [add_re, natCast_re]
      linarith
    · simpa using ⟨hs_im₁, hs_im₂⟩
  have heq : s = (s + (j : ℂ)) - (j : ℂ) := by ring
  rw [heq]
  have hbd1 : ‖F ((s + (j : ℂ)) - (j : ℂ)) w - A‖ ≤ c j :=
    hcle j hj_pos (s + (j : ℂ)) hs₀_mem w fun i ↦ hw i (mem_univ i)
  have hbd2 : c j < M := by
    have hdist := hJ₀ j hj_ge
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self (c j)).trans_lt hdist
  exact hbd1.trans hbd2.le

private theorem substrip_mem_of_bounds {S : Set ℂ} {l h : EReal}
    (hS : S = {s : ℂ | l < (s.im : EReal) ∧ (s.im : EReal) < h})
    {b₁ b₂ : ℝ} (hl : l < (b₁ : EReal)) (hh : (b₂ : EReal) < h) :
    {s : ℂ | b₁ < s.im ∧ s.im < b₂} ⊆ S := by
  intro s hs
  rw [hS, Set.mem_ofPred_eq]
  exact ⟨hl.trans (EReal.coe_lt_coe_iff.mpr hs.1), (EReal.coe_lt_coe_iff.mpr hs.2).trans hh⟩

/-! ### Sub-strip uniqueness and Picard-iteration existence -/

/-- **Uniqueness on a sub-strip for left-bounded transfer solutions.** If two functions `y₁, y₂`
satisfy the `k`-th order transfer equation on `{s : ℂ | b₁ < s.im ∧ s.im < b₂}` and both remain in
`closedBall A δ` for sufficiently negative `s.re`, then `y₁ = y₂` on the entire sub-strip. -/
theorem eqOn_transfer_substrip {k : ℕ} {S G : Set ℂ} {A : ℂ}
    {F : ℂ → (Fin k → ℂ) → ℂ} {l h : EReal}
    (hS : S = {s : ℂ | l < (s.im : EReal) ∧ (s.im : EReal) < h})
    (hF_diff : DifferentiableOn ℂ (fun p : ℂ × (Fin k → ℂ) ↦ F p.1 p.2)
      (S ×ˢ Set.univ.pi fun _ ↦ G))
    (hF_sum : ∀ K ⊆ S, IsCompact K → ∀ N ⊆ G, IsCompact N →
      ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
        ∀ s ∈ K, ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) → ‖F (s - j) z - A‖ ≤ c j)
    {δ : ℝ} (hδ : 0 < δ) (hN : Metric.closedBall A (2 * δ) ⊆ G)
    {b₁ b₂ : ℝ} (hl : l < (b₁ : EReal)) (hh : (b₂ : EReal) < h)
    {y₁ y₂ : ℂ → ℂ}
    (hy₁_eq : ∀ s, b₁ < s.im → s.im < b₂ → y₁ (s + k) = F s (fun i ↦ y₁ (s + i)))
    (hy₂_eq : ∀ s, b₁ < s.im → s.im < b₂ → y₂ (s + k) = F s (fun i ↦ y₂ (s + i)))
    (hy₁_bd : ∃ J₁ : ℝ, ∀ s, b₁ < s.im → s.im < b₂ → s.re < -J₁ →
      y₁ s ∈ Metric.closedBall A δ)
    (hy₂_bd : ∃ J₂ : ℝ, ∀ s, b₁ < s.im → s.im < b₂ → s.re < -J₂ →
      y₂ s ∈ Metric.closedBall A δ) :
    Set.EqOn y₁ y₂ {s : ℂ | b₁ < s.im ∧ s.im < b₂} := by
  obtain ⟨J₀, hJ₀⟩ := exists_leftHalfStrip_bound hS hF_sum hδ hN hl hh
  obtain ⟨J₁, hJ₁⟩ := hy₁_bd
  obtain ⟨J₂, hJ₂⟩ := hy₂_bd
  let J : ℝ := max (J₀ : ℝ) (max J₁ J₂)
  have hU_sub : {s : ℂ | b₁ < s.im ∧ s.im < b₂} ⊆ S := substrip_mem_of_bounds hS hl hh
  have hF_coord_diff : ∀ s ∈ S,
      DifferentiableOn ℂ (F s) (Set.univ.pi fun _ : Fin k ↦ Metric.ball A (2 * δ)) := by
    intro s hs
    have hpair : Differentiable ℂ (fun w : Fin k → ℂ ↦ (s, w)) :=
      (differentiable_const s).prodMk differentiable_id
    have hmaps : MapsTo (fun w : Fin k → ℂ ↦ (s, w))
        (Set.univ.pi fun _ : Fin k ↦ Metric.ball A (2 * δ)) (S ×ˢ Set.univ.pi fun _ ↦ G) := by
      intro w hw
      exact ⟨hs, fun i _ ↦ hN (ball_subset_closedBall (hw i (mem_univ i)))⟩
    exact hF_diff.comp hpair.differentiableOn hmaps
  have hleft_pow : ∀ n : ℕ, ∀ s : ℂ, b₁ < s.im → s.im < b₂ → s.re < -J →
      ‖y₁ s - y₂ s‖ ≤ (1 / 4 : ℝ) ^ n * (2 * δ) := by
    intro n
    induction n with
    | zero =>
      intro s hs₁ hs₂ hs_re
      have hre₁ : s.re < -J₁ :=
        lt_of_lt_of_le hs_re (by linarith [le_max_right (J₀ : ℝ) (max J₁ J₂), le_max_left J₁ J₂])
      have hre₂ : s.re < -J₂ :=
        lt_of_lt_of_le hs_re (by linarith [le_max_right (J₀ : ℝ) (max J₁ J₂), le_max_right J₁ J₂])
      have hy₁s : ‖y₁ s - A‖ ≤ δ := by
        simpa [dist_eq_norm] using hJ₁ s hs₁ hs₂ hre₁
      have hy₂s : ‖y₂ s - A‖ ≤ δ := by
        simpa [dist_eq_norm] using hJ₂ s hs₁ hs₂ hre₂
      calc
        ‖y₁ s - y₂ s‖ = ‖(y₁ s - A) - (y₂ s - A)‖ := by ring_nf
        _ ≤ ‖y₁ s - A‖ + ‖y₂ s - A‖ := norm_sub_le _ _
        _ ≤ δ + δ := add_le_add hy₁s hy₂s
        _ = (1 / 4 : ℝ) ^ 0 * (2 * δ) := by ring
    | succ n ih =>
      intro s hs₁ hs₂ hs_re
      have hsk_im₁ : b₁ < (s - k).im := by simpa using hs₁
      have hsk_im₂ : (s - k).im < b₂ := by simpa using hs₂
      have hsk_S : s - k ∈ S := hU_sub ⟨hsk_im₁, hsk_im₂⟩
      have hsk_re : (s - k).re < -(J₀ : ℝ) := by
        simp only [sub_re, natCast_re]
        have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith [le_max_left (J₀ : ℝ) (max J₁ J₂)]
      have hsk_bd : ∀ w ∈ Set.univ.pi (fun _ : Fin k ↦ Metric.closedBall A (2 * δ)),
          ‖F (s - k) w - A‖ ≤ δ / (8 * max (1 : ℝ) k) :=
        hJ₀ (s - k) hsk_re hsk_im₁.le hsk_im₂.le
      have hy₁_at : y₁ s = F (s - k) (fun i ↦ y₁ (s - k + i)) := by
        simpa [sub_add_cancel] using hy₁_eq (s - k) hsk_im₁ hsk_im₂
      have hy₂_at : y₂ s = F (s - k) (fun i ↦ y₂ (s - k + i)) := by
        simpa [sub_add_cancel] using hy₂_eq (s - k) hsk_im₁ hsk_im₂
      have hshift_mem : ∀ i : Fin k, b₁ < (s - k + i).im ∧ (s - k + i).im < b₂ ∧
          (s - k + i).re < -J := by
        intro i
        refine ⟨by simpa using hs₁, by simpa using hs₂, ?_⟩
        simp only [add_re, sub_re, natCast_re]
        have hi_lt : (i : ℝ) < k := by exact_mod_cast i.isLt
        linarith
      have hre₁_bound : -J ≤ -J₁ := by
        linarith [le_max_right (J₀ : ℝ) (max J₁ J₂), le_max_left J₁ J₂]
      have hre₂_bound : -J ≤ -J₂ := by
        linarith [le_max_right (J₀ : ℝ) (max J₁ J₂), le_max_right J₁ J₂]
      have hz₁ : (fun i : Fin k ↦ y₁ (s - k + i)) ∈
          Set.univ.pi fun _ : Fin k ↦ Metric.closedBall A δ := fun i _ ↦ by
        obtain ⟨h1, h2, h3⟩ := hshift_mem i
        exact hJ₁ _ h1 h2 (h3.trans_le hre₁_bound)
      have hz₂ : (fun i : Fin k ↦ y₂ (s - k + i)) ∈
          Set.univ.pi fun _ : Fin k ↦ Metric.closedBall A δ := fun i _ ↦ by
        obtain ⟨h1, h2, h3⟩ := hshift_mem i
        exact hJ₂ _ h1 h2 (h3.trans_le hre₂_bound)
      have hdiff_norm : ‖(fun i : Fin k ↦ y₁ (s - k + i)) - (fun i : Fin k ↦ y₂ (s - k + i))‖ ≤
          (1 / 4 : ℝ) ^ n * (2 * δ) := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro i
        obtain ⟨h1, h2, h3⟩ := hshift_mem i
        exact ih _ h1 h2 h3
      rw [hy₁_at, hy₂_at]
      calc
        ‖F (s - k) (fun i ↦ y₁ (s - k + i)) - F (s - k) (fun i ↦ y₂ (s - k + i))‖
          ≤ (1 / 4 : ℝ) *
              ‖(fun i : Fin k ↦ y₁ (s - k + i)) - (fun i : Fin k ↦ y₂ (s - k + i))‖ :=
            norm_sub_le_quarter_of_differentiableOn_pi_ball hδ (hF_coord_diff _ hsk_S)
              hsk_bd hz₁ hz₂
        _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ n * (2 * δ)) :=
          mul_le_mul_of_nonneg_left hdiff_norm (by norm_num)
        _ = (1 / 4 : ℝ) ^ (n + 1) * (2 * δ) := by ring
  have hleft_eq : ∀ s : ℂ, b₁ < s.im → s.im < b₂ → s.re < -J → y₁ s = y₂ s := by
    intro s hs₁ hs₂ hs_re
    have htend : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n * (2 * δ)) atTop (𝓝 (0 * (2 * δ))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const (2 * δ)
    rw [zero_mul] at htend
    have hle0 : ‖y₁ s - y₂ s‖ ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦ hleft_pow n s hs₁ hs₂ hs_re
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)
  have hstep_eq : ∀ m : ℕ, ∀ s : ℂ, b₁ < s.im → s.im < b₂ → s.re < -J + m → y₁ s = y₂ s := by
    intro m
    induction m with
    | zero =>
      intro s hs₁ hs₂ hs_re
      exact hleft_eq s hs₁ hs₂ (by simpa using hs_re)
    | succ m ih =>
      intro s hs₁ hs₂ hs_re
      have hsk_im₁ : b₁ < (s - k).im := by simpa using hs₁
      have hsk_im₂ : (s - k).im < b₂ := by simpa using hs₂
      have hy₁_at : y₁ s = F (s - k) (fun i ↦ y₁ (s - k + i)) := by
        simpa [sub_add_cancel] using hy₁_eq (s - k) hsk_im₁ hsk_im₂
      have hy₂_at : y₂ s = F (s - k) (fun i ↦ y₂ (s - k + i)) := by
        simpa [sub_add_cancel] using hy₂_eq (s - k) hsk_im₁ hsk_im₂
      rw [hy₁_at, hy₂_at]
      congr 1
      ext i
      refine ih (s - k + i) (by simpa using hs₁) (by simpa using hs₂) ?_
      simp only [add_re, sub_re, natCast_re]
      have hi_le : (i : ℝ) + 1 ≤ k := by
        exact_mod_cast i.isLt
      push_cast at hs_re
      linarith
  intro s hs
  exact hstep_eq (Nat.ceil (max 0 (s.re + J + 1))) s hs.1 hs.2 <| by
    have hle : s.re + J + 1 ≤ (Nat.ceil (max 0 (s.re + J + 1)) : ℝ) :=
      (le_max_right 0 _).trans (Nat.le_ceil _)
    linarith

/-- **Sub-strip Picard existence and rightward continuation.** For a bounded open sub-strip
`{s : ℂ | b₁ < s.im ∧ s.im < b₂}` strictly inside `S`, Picard iteration on a left half-strip
converges uniformly to a holomorphic solution, which continues rightward to a holomorphic solution
on the entire sub-strip taking values in `G`. -/
theorem exists_holomorphic_transfer_substrip {k : ℕ} {S G : Set ℂ} {A : ℂ}
    {F : ℂ → (Fin k → ℂ) → ℂ} {l h : EReal}
    (hS : S = {s : ℂ | l < (s.im : EReal) ∧ (s.im : EReal) < h})
    (hG : IsOpen G)
    (hF_diff : DifferentiableOn ℂ (fun p : ℂ × (Fin k → ℂ) ↦ F p.1 p.2)
      (S ×ˢ Set.univ.pi fun _ ↦ G))
    (hF_maps : ∀ s ∈ S, ∀ z : Fin k → ℂ, (∀ i, z i ∈ G) → F s z ∈ G)
    (hF_sum : ∀ K ⊆ S, IsCompact K → ∀ N ⊆ G, IsCompact N →
      ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
        ∀ s ∈ K, ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) → ‖F (s - j) z - A‖ ≤ c j)
    {δ : ℝ} (hδ : 0 < δ) (hN : Metric.closedBall A (2 * δ) ⊆ G)
    {b₁ b₂ : ℝ} (hl : l < (b₁ : EReal)) (hb : b₁ < b₂) (hh : (b₂ : EReal) < h) :
    ∃ y : ℂ → ℂ,
      DifferentiableOn ℂ y {s : ℂ | b₁ < s.im ∧ s.im < b₂} ∧
      MapsTo y {s : ℂ | b₁ < s.im ∧ s.im < b₂} G ∧
      (∀ s, b₁ < s.im → s.im < b₂ → y (s + k) = F s (fun i ↦ y (s + i))) ∧
      ∃ J : ℝ, ∀ s, b₁ < s.im → s.im < b₂ → s.re < -J → y s ∈ Metric.closedBall A δ := by
  obtain ⟨J₀, hJ₀⟩ := exists_leftHalfStrip_bound hS hF_sum hδ hN hl hh
  let J : ℝ := J₀
  let U : Set ℂ := {s : ℂ | b₁ < s.im ∧ s.im < b₂}
  let H : Set ℂ := {s : ℂ | s.re < -J ∧ b₁ < s.im ∧ s.im < b₂}
  have hS_str : IsHorizontalStrip S := ⟨l, h, hl.trans ((EReal.coe_lt_coe_iff.mpr hb).trans hh), hS⟩
  have hS_open : IsOpen S := hS_str.isOpen
  have hU_sub : U ⊆ S := substrip_mem_of_bounds hS hl hh
  have hH_sub_U : H ⊆ U := fun _ hs ↦ ⟨hs.2.1, hs.2.2⟩
  have hH_open : IsOpen H :=
    (isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
  have hM_le_δ : δ / (8 * max (1 : ℝ) k) ≤ δ := by
    have hden : (1 : ℝ) ≤ 8 * max (1 : ℝ) k := by
      have := le_max_left (1 : ℝ) k
      linarith
    exact div_le_self hδ.le hden
  have hH_shift_k : ∀ s ∈ H, s - k ∈ H := by
    intro s hs
    refine ⟨?_, by simpa using hs.2.1, by simpa using hs.2.2⟩
    simp only [sub_re, natCast_re]
    have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith [hs.1]
  have hH_shift_ki : ∀ s ∈ H, ∀ i : Fin k, s - k + i ∈ H := by
    intro s hs i
    refine ⟨?_, by simpa using hs.2.1, by simpa using hs.2.2⟩
    simp only [add_re, sub_re, natCast_re]
    have hi_lt : (i : ℝ) < k := by exact_mod_cast i.isLt
    linarith [hs.1]
  have hF_coord_diff : ∀ s ∈ S,
      DifferentiableOn ℂ (F s) (Set.univ.pi fun _ : Fin k ↦ Metric.ball A (2 * δ)) := by
    intro s hs
    exact hF_diff.comp ((differentiable_const s).prodMk differentiable_id).differentiableOn
      fun w hw ↦ ⟨hs, fun i _ ↦ hN (ball_subset_closedBall (hw i (mem_univ i)))⟩
  let ySeq : ℕ → ℂ → ℂ := Nat.rec (fun _ ↦ A) fun _ prev s ↦ F (s - k) (fun i ↦ prev (s - k + i))
  have hySeq_prop : ∀ n : ℕ,
      DifferentiableOn ℂ (ySeq n) H ∧ MapsTo (ySeq n) H (Metric.closedBall A δ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨differentiableOn_const A, fun s _ ↦ mem_closedBall_self hδ.le⟩
    | succ n ih =>
      have hd : DifferentiableOn ℂ (ySeq (n + 1)) H := by
        have hpair : DifferentiableOn ℂ
            (fun s : ℂ ↦ (s - (k : ℂ), fun i : Fin k ↦ ySeq n (s - (k : ℂ) + (i : ℂ)))) H := by
          refine (differentiable_id.sub_const (k : ℂ)).differentiableOn.prodMk ?_
          rw [differentiableOn_pi]
          intro i
          exact ih.1.comp ((differentiable_id.sub_const _).add_const _).differentiableOn
            fun s hs ↦ hH_shift_ki s hs i
        have hmaps : MapsTo
            (fun s : ℂ ↦ (s - (k : ℂ), fun i : Fin k ↦ ySeq n (s - (k : ℂ) + (i : ℂ)))) H
            (S ×ˢ Set.univ.pi fun _ ↦ G) := by
          intro s hs
          refine ⟨hU_sub (hH_sub_U (hH_shift_k s hs)), fun i _ ↦ ?_⟩
          have hy_mem := ih.2 (hH_shift_ki s hs i)
          exact hN (closedBall_subset_closedBall (by linarith) hy_mem)
        exact hF_diff.comp hpair hmaps
      have hm : MapsTo (ySeq (n + 1)) H (Metric.closedBall A δ) := by
        intro s hs
        rw [mem_closedBall_iff_norm]
        have hsk := hH_shift_k s hs
        have hw : (fun i : Fin k ↦ ySeq n (s - k + i)) ∈
            Set.univ.pi fun _ : Fin k ↦ Metric.closedBall A (2 * δ) := fun i _ ↦
          closedBall_subset_closedBall (by linarith) (ih.2 (hH_shift_ki s hs i))
        exact (hJ₀ (s - k) hsk.1 hsk.2.1.le hsk.2.2.le _ hw).trans hM_le_δ
      exact ⟨hd, hm⟩
  have hySeq_step : ∀ n : ℕ, ∀ s ∈ H,
      ‖ySeq (n + 1) s - ySeq n s‖ ≤ (1 / 4 : ℝ) ^ n * δ := by
    intro n
    induction n with
    | zero =>
      intro s hs
      simpa [ySeq, dist_eq_norm] using (hySeq_prop 1).2 hs
    | succ n ih =>
      intro s hs
      have hsk := hH_shift_k s hs
      have hz₁ : (fun i : Fin k ↦ ySeq (n + 1) (s - k + i)) ∈
          Set.univ.pi fun _ : Fin k ↦ Metric.closedBall A δ := fun i _ ↦
        (hySeq_prop (n + 1)).2 (hH_shift_ki s hs i)
      have hz₀ : (fun i : Fin k ↦ ySeq n (s - k + i)) ∈
          Set.univ.pi fun _ : Fin k ↦ Metric.closedBall A δ := fun i _ ↦
        (hySeq_prop n).2 (hH_shift_ki s hs i)
      have hpi : ‖(fun i : Fin k ↦ ySeq (n + 1) (s - k + i)) -
          (fun i : Fin k ↦ ySeq n (s - k + i))‖ ≤ (1 / 4 : ℝ) ^ n * δ := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro i
        exact ih (s - k + i) (hH_shift_ki s hs i)
      calc
        ‖ySeq (n + 2) s - ySeq (n + 1) s‖
          = ‖F (s - k) (fun i ↦ ySeq (n + 1) (s - k + i)) -
              F (s - k) (fun i ↦ ySeq n (s - k + i))‖ := rfl
        _ ≤ (1 / 4 : ℝ) * ‖(fun i : Fin k ↦ ySeq (n + 1) (s - k + i)) -
              (fun i : Fin k ↦ ySeq n (s - k + i))‖ :=
          norm_sub_le_quarter_of_differentiableOn_pi_ball hδ
            (hF_coord_diff _ (hU_sub (hH_sub_U hsk)))
            (hJ₀ (s - k) hsk.1 hsk.2.1.le hsk.2.2.le) hz₁ hz₀
        _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ n * δ) :=
          mul_le_mul_of_nonneg_left hpi (by norm_num)
        _ = (1 / 4 : ℝ) ^ (n + 1) * δ := by ring
  let d : ℕ → ℂ → ℂ := fun n s ↦ ySeq (n + 1) s - ySeq n s
  let y_loc : ℂ → ℂ := fun s ↦ A + ∑' n : ℕ, d n s
  have hsum_geom : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n * δ) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right δ
  have hunif_sum : TendstoUniformlyOn (fun N s ↦ ∑ n ∈ Finset.range N, d n s)
      (fun s ↦ ∑' n : ℕ, d n s) atTop H :=
    tendstoUniformlyOn_tsum_nat hsum_geom hySeq_step
  have hunif : TendstoUniformlyOn ySeq y_loc atTop H := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif_sum ⊢
    intro ε hε
    filter_upwards [hunif_sum ε hε] with N hN_bd s hs
    have htele : ySeq N s = A + ∑ n ∈ Finset.range N, d n s := by
      have hsum := Finset.sum_range_sub (fun m ↦ ySeq m s) N
      change ∑ n ∈ Finset.range N, (ySeq (n + 1) s - ySeq n s) = ySeq N s - A at hsum
      linear_combination -hsum
    simpa [htele, y_loc, dist_eq_norm] using hN_bd s hs
  have hy_loc_diff : DifferentiableOn ℂ y_loc H :=
    hunif.differentiableOn (Eventually.of_forall fun n ↦ (hySeq_prop n).1) hH_open
  have hy_loc_mem : MapsTo y_loc H (Metric.closedBall A δ) := by
    intro s hs
    exact isClosed_closedBall.mem_of_tendsto (hunif.tendsto_at hs)
      (Eventually.of_forall fun n ↦ (hySeq_prop n).2 hs)
  have hy_loc_eq : ∀ s ∈ H, y_loc s = F (s - k) (fun i ↦ y_loc (s - k + i)) := by
    intro s hs
    have hsk := hH_shift_k s hs
    have hlhs : Tendsto (fun n ↦ ySeq (n + 1) s) atTop (𝓝 (y_loc s)) :=
      (hunif.tendsto_at hs).comp (tendsto_add_atTop_nat 1)
    have hpi_lim : Tendsto (fun n ↦ (fun i : Fin k ↦ ySeq n (s - k + i))) atTop
        (𝓝 (fun i : Fin k ↦ y_loc (s - k + i))) := by
      rw [tendsto_pi_nhds]
      intro i
      exact hunif.tendsto_at (hH_shift_ki s hs i)
    have hF_cont : ContinuousAt (F (s - k)) (fun i : Fin k ↦ y_loc (s - k + i)) := by
      have hopen_prod : IsOpen (Set.univ.pi fun _ : Fin k ↦ G) :=
        isOpen_set_pi Set.finite_univ fun _ _ ↦ hG
      have hpair_cont : ContinuousAt (fun w : Fin k → ℂ ↦ (s - k, w))
          (fun i : Fin k ↦ y_loc (s - k + i)) :=
        continuous_const.prodMk continuous_id |>.continuousAt
      have hF_at : ContinuousAt (fun p : ℂ × (Fin k → ℂ) ↦ F p.1 p.2)
          (s - k, fun i : Fin k ↦ y_loc (s - k + i)) := by
        refine hF_diff.continuousOn.continuousAt ?_
        refine (hS_open.prod hopen_prod).mem_nhds ⟨hU_sub (hH_sub_U hsk), fun i _ ↦ ?_⟩
        exact hN (closedBall_subset_closedBall (by linarith) (hy_loc_mem (hH_shift_ki s hs i)))
      exact hF_at.comp hpair_cont
    have hrhs : Tendsto (fun n ↦ ySeq (n + 1) s) atTop
        (𝓝 (F (s - k) (fun i ↦ y_loc (s - k + i)))) :=
      hF_cont.tendsto.comp hpi_lim
    exact tendsto_nhds_unique hlhs hrhs
  let extStep : ℕ → ℂ → ℂ := Nat.rec y_loc fun _ prev s ↦ F (s - k) (fun i ↦ prev (s - k + i))
  let U_m : ℕ → Set ℂ := fun m ↦ {s ∈ U | s.re < -J + m}
  have hU_m_open : ∀ m, IsOpen (U_m m) := fun m ↦
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hUm_shift : ∀ m s, s ∈ U_m (m + 1) → ∀ i : Fin k, s - k + i ∈ U_m m := by
    intro m s hs i
    refine ⟨⟨by simpa using hs.1.1, by simpa using hs.1.2⟩, ?_⟩
    simp only [add_re, sub_re, natCast_re]
    have hi_le : (i : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
    have hsre := hs.2
    push_cast at hsre
    linarith
  have hext_step_eq : ∀ m : ℕ, ∀ s ∈ U_m m, extStep (m + 1) s = extStep m s := by
    intro m
    induction m with
    | zero =>
      intro s hs
      have hsH : s ∈ H := ⟨by simpa using hs.2, hs.1.1, hs.1.2⟩
      exact (hy_loc_eq s hsH).symm
    | succ m ih =>
      intro s hs
      change F (s - k) (fun i ↦ extStep (m + 1) (s - k + i)) =
        F (s - k) (fun i ↦ extStep m (s - k + i))
      congr 1
      ext i
      exact ih (s - k + i) (hUm_shift m s hs i)
  have hext_mono_eq : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → ∀ s ∈ U_m m₁, extStep m₂ s = extStep m₁ s := by
    intro m₁ m₂ hm s hs
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction d with
    | zero => simp
    | succ d ih =>
      have hs_m₂ : s ∈ U_m (m₁ + d) := ⟨hs.1, hs.2.trans_le (by
        have hdn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        push_cast
        linarith)⟩
      change extStep (m₁ + d + 1) s = extStep m₁ s
      exact (hext_step_eq (m₁ + d) s hs_m₂).trans ih
  have hext_prop : ∀ m : ℕ,
      DifferentiableOn ℂ (extStep m) (U_m m) ∧ MapsTo (extStep m) (U_m m) G := by
    intro m
    induction m with
    | zero =>
      have hU0_eq : U_m 0 = H := by
        ext s
        simp only [U_m, U, H, Nat.cast_zero, add_zero, Set.mem_ofPred_eq]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h3, h1, h2⟩, fun ⟨h3, h1, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
      rw [hU0_eq]
      refine ⟨hy_loc_diff, fun s hs ↦ ?_⟩
      exact hN (closedBall_subset_closedBall (by linarith) (hy_loc_mem hs))
    | succ m ih =>
      have hpair : DifferentiableOn ℂ
          (fun s : ℂ ↦ (s - (k : ℂ), fun i : Fin k ↦ extStep m (s - (k : ℂ) + (i : ℂ))))
          (U_m (m + 1)) := by
        refine (differentiable_id.sub_const (k : ℂ)).differentiableOn.prodMk ?_
        rw [differentiableOn_pi]
        intro i
        exact ih.1.comp ((differentiable_id.sub_const _).add_const _).differentiableOn
          fun s hs ↦ hUm_shift m s hs i
      have hmaps : MapsTo
          (fun s : ℂ ↦ (s - (k : ℂ), fun i : Fin k ↦ extStep m (s - (k : ℂ) + (i : ℂ))))
          (U_m (m + 1)) (S ×ˢ Set.univ.pi fun _ ↦ G) := by
        intro s hs
        refine ⟨hU_sub ⟨by simpa using hs.1.1, by simpa using hs.1.2⟩, fun i _ ↦ ?_⟩
        exact ih.2 (hUm_shift m s hs i)
      refine ⟨hF_diff.comp hpair hmaps, fun s hs ↦ ?_⟩
      exact hF_maps _ (hU_sub ⟨by simpa using hs.1.1, by simpa using hs.1.2⟩) _ fun i ↦
        ih.2 (hUm_shift m s hs i)
  let y_strip : ℂ → ℂ := fun s ↦ extStep (Nat.ceil (max 0 (s.re + J + 1))) s
  have hy_strip_eqOn : ∀ m : ℕ, Set.EqOn y_strip (extStep m) (U_m m) := by
    intro m s hs
    let n : ℕ := Nat.ceil (max 0 (s.re + J + 1))
    have hsn : s ∈ U_m n := ⟨hs.1, by
      have hle : s.re + J + 1 ≤ (n : ℝ) := (le_max_right 0 _).trans (Nat.le_ceil _)
      linarith⟩
    have hm_le : m ≤ max m n := le_max_left m n
    have hn_le : n ≤ max m n := le_max_right m n
    exact (hext_mono_eq n (max m n) hn_le s hsn).symm.trans (hext_mono_eq m (max m n) hm_le s hs)
  refine ⟨y_strip, ?_, ?_, ?_, J, ?_⟩
  · intro s hs
    let m : ℕ := Nat.ceil (max 0 (s.re + J + 1))
    have hsm : s ∈ U_m m := ⟨hs, by
      have hle : s.re + J + 1 ≤ (m : ℝ) := (le_max_right 0 _).trans (Nat.le_ceil _)
      linarith⟩
    have hd_at : DifferentiableAt ℂ (extStep m) s :=
      (hext_prop m).1.differentiableAt ((hU_m_open m).mem_nhds hsm)
    have hcongr : y_strip =ᶠ[𝓝 s] extStep m :=
      Filter.eventuallyEq_of_mem ((hU_m_open m).mem_nhds hsm) fun t ht ↦ hy_strip_eqOn m ht
    exact (hd_at.congr_of_eventuallyEq hcongr).differentiableWithinAt
  · intro s hs
    let m : ℕ := Nat.ceil (max 0 (s.re + J + 1))
    have hsm : s ∈ U_m m := ⟨hs, by
      have hle : s.re + J + 1 ≤ (m : ℝ) := (le_max_right 0 _).trans (Nat.le_ceil _)
      linarith⟩
    rw [hy_strip_eqOn m hsm]
    exact (hext_prop m).2 hsm
  · intro s hs₁ hs₂
    let n : ℕ := Nat.ceil (max 0 ((s + (k : ℂ)).re + J + 1))
    have hsk_mem : s + (k : ℂ) ∈ U_m (n + 1) := ⟨⟨by simpa using hs₁, by simpa using hs₂⟩, by
      have hle : (s + (k : ℂ)).re + J + 1 ≤ (n : ℝ) := (le_max_right 0 _).trans (Nat.le_ceil _)
      push_cast
      linarith⟩
    rw [hy_strip_eqOn (n + 1) hsk_mem]
    change F ((s + (k : ℂ)) - k) (fun i ↦ extStep n ((s + (k : ℂ)) - k + i)) =
      F s (fun i ↦ y_strip (s + i))
    have hsub_add : (s + (k : ℂ)) - (k : ℂ) = s := by ring
    rw [hsub_add]
    congr 1
    ext i
    have hi_mem : s + i ∈ U_m n := by
      have hki := hUm_shift n (s + (k : ℂ)) hsk_mem i
      simpa [hsub_add] using hki
    exact (hy_strip_eqOn n hi_mem).symm
  · intro s hs₁ hs₂ hs_re
    have hs0 : s ∈ U_m 0 := ⟨⟨hs₁, hs₂⟩, by simpa using hs_re⟩
    rw [hy_strip_eqOn 0 hs0]
    exact hy_loc_mem ⟨hs_re, hs₁, hs₂⟩

private theorem exists_strip_exhaustion (l h : EReal) (hlh : l < h) :
    ∃ b₁ b₂ : ℕ → ℝ,
      Antitone b₁ ∧ Monotone b₂ ∧
      (∀ n, l < (b₁ n : EReal) ∧ b₁ n < b₂ n ∧ (b₂ n : EReal) < h) ∧
      (∀ y : ℝ, l < (y : EReal) → (y : EReal) < h → ∃ n, b₁ n < y ∧ y < b₂ n) := by
  obtain ⟨m₀, hlm₀, hm₀h⟩ := EReal.exists_between_coe_real hlh
  have hlower : ∃ b₁ : ℕ → ℝ, Antitone b₁ ∧
      (∀ n, l < (b₁ n : EReal) ∧ b₁ n < m₀) ∧
      (∀ y : ℝ, l < (y : EReal) → ∃ n, b₁ n < y) := by
    induction l using EReal.rec with
    | bot =>
      refine ⟨fun n ↦ m₀ - (n + 1 : ℝ), ?_, fun n ↦ ⟨EReal.bot_lt_coe _, ?_⟩, ?_⟩
      · intro a b hab
        have : (a : ℝ) ≤ b := by exact_mod_cast hab
        linarith
      · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      · intro y _
        refine ⟨Nat.ceil (max 0 (m₀ - y)), ?_⟩
        have hle : m₀ - y ≤ (Nat.ceil (max 0 (m₀ - y)) : ℝ) :=
          (le_max_right 0 _).trans (Nat.le_ceil _)
        linarith
    | coe l₀ =>
      have hl₀m : l₀ < m₀ := EReal.coe_lt_coe_iff.mp hlm₀
      have hdiff_pos : 0 < m₀ - l₀ := sub_pos.mpr hl₀m
      refine ⟨fun n ↦ l₀ + (m₀ - l₀) / (n + 2 : ℝ), ?_, fun n ↦ ?_, ?_⟩
      · intro a b hab
        have hpos : (0 : ℝ) < (a : ℝ) + 2 := by positivity
        have hle : (a : ℝ) + 2 ≤ (b : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hab 2
        have := div_le_div_of_nonneg_left hdiff_pos.le hpos hle
        linarith
      · have hn_ge : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
        refine ⟨EReal.coe_lt_coe_iff.mpr ?_, ?_⟩
        · linarith [div_pos hdiff_pos hn_pos]
        · have hdiv_lt : (m₀ - l₀) / ((n : ℝ) + 2) < m₀ - l₀ :=
            div_lt_self hdiff_pos hn_ge
          linarith
      · intro y hy
        have hl₀y : l₀ < y := EReal.coe_lt_coe_iff.mp hy
        have hyl₀ : 0 < y - l₀ := sub_pos.mpr hl₀y
        let n : ℕ := Nat.ceil (max 0 ((m₀ - l₀) / (y - l₀)))
        refine ⟨n, ?_⟩
        have hn_ge : (m₀ - l₀) / (y - l₀) ≤ (n : ℝ) := (le_max_right 0 _).trans (Nat.le_ceil _)
        have hn_lt : (m₀ - l₀) / (y - l₀) < (n : ℝ) + 2 := by linarith
        have hdiv : (m₀ - l₀) / ((n : ℝ) + 2) < y - l₀ :=
          (div_lt_iff₀ (by positivity)).mpr <| by
            have := (div_lt_iff₀ hyl₀).mp hn_lt
            linarith
        linarith
    | top => exact (not_top_lt hlm₀).elim
  have hupper : ∃ b₂ : ℕ → ℝ, Monotone b₂ ∧
      (∀ n, m₀ < b₂ n ∧ (b₂ n : EReal) < h) ∧
      (∀ y : ℝ, (y : EReal) < h → ∃ n, y < b₂ n) := by
    induction h using EReal.rec with
    | bot => exact (not_lt_bot hm₀h).elim
    | coe h₀ =>
      have hm₀h₀ : m₀ < h₀ := EReal.coe_lt_coe_iff.mp hm₀h
      have hdiff_pos : 0 < h₀ - m₀ := sub_pos.mpr hm₀h₀
      refine ⟨fun n ↦ h₀ - (h₀ - m₀) / (n + 2 : ℝ), ?_, fun n ↦ ?_, ?_⟩
      · intro a b hab
        have hpos : (0 : ℝ) < (a : ℝ) + 2 := by positivity
        have hle : (a : ℝ) + 2 ≤ (b : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hab 2
        have := div_le_div_of_nonneg_left hdiff_pos.le hpos hle
        linarith
      · have hn_ge : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
        refine ⟨?_, EReal.coe_lt_coe_iff.mpr ?_⟩
        · have hdiv_lt : (h₀ - m₀) / ((n : ℝ) + 2) < h₀ - m₀ :=
            div_lt_self hdiff_pos hn_ge
          linarith
        · linarith [div_pos hdiff_pos hn_pos]
      · intro y hy
        have hyh₀ : y < h₀ := EReal.coe_lt_coe_iff.mp hy
        have hh₀y : 0 < h₀ - y := sub_pos.mpr hyh₀
        let n : ℕ := Nat.ceil (max 0 ((h₀ - m₀) / (h₀ - y)))
        refine ⟨n, ?_⟩
        have hn_ge : (h₀ - m₀) / (h₀ - y) ≤ (n : ℝ) := (le_max_right 0 _).trans (Nat.le_ceil _)
        have hn_lt : (h₀ - m₀) / (h₀ - y) < (n : ℝ) + 2 := by linarith
        have hdiv : (h₀ - m₀) / ((n : ℝ) + 2) < h₀ - y :=
          (div_lt_iff₀ (by positivity)).mpr <| by
            have := (div_lt_iff₀ hh₀y).mp hn_lt
            linarith
        linarith
    | top =>
      refine ⟨fun n ↦ m₀ + (n + 1 : ℝ), ?_, fun n ↦ ⟨?_, EReal.coe_lt_top _⟩, ?_⟩
      · intro a b hab
        have : (a : ℝ) ≤ b := by exact_mod_cast hab
        linarith
      · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      · intro y _
        refine ⟨Nat.ceil (max 0 (y - m₀)), ?_⟩
        have hle : y - m₀ ≤ (Nat.ceil (max 0 (y - m₀)) : ℝ) :=
          (le_max_right 0 _).trans (Nat.le_ceil _)
        linarith
  obtain ⟨b₁, hb₁_anti, hb₁_bds, hb₁_cov⟩ := hlower
  obtain ⟨b₂, hb₂_mono, hb₂_bds, hb₂_cov⟩ := hupper
  refine ⟨b₁, b₂, hb₁_anti, hb₂_mono, fun n ↦
    ⟨(hb₁_bds n).1, (hb₁_bds n).2.trans (hb₂_bds n).1, (hb₂_bds n).2⟩, fun y hy₁ hy₂ ↦ ?_⟩
  obtain ⟨n₁, hn₁⟩ := hb₁_cov y hy₁
  obtain ⟨n₂, hn₂⟩ := hb₂_cov y hy₂
  refine ⟨max n₁ n₂, ?_, ?_⟩
  · exact (hb₁_anti (le_max_left n₁ n₂)).trans_lt hn₁
  · exact hn₂.trans_le (hb₂_mono (le_max_right n₁ n₂))

/-! ### Main Existence Theorems -/

/-- **Main Existence Theorem (Repaired, with left-boundedness) for $k$-th Order Holomorphic
Transfer Equations.**
Constructs a holomorphic solution `y : S → G` of `y (s + k) = F s (fun i ↦ y (s + i))` that
moreover stays in a compact neighborhood `closedBall A δ ⊆ G` as `Re(s) → -∞` on every
closed sub-strip inside `S`. -/
theorem exists_holomorphic_transfer_solution_leftBounded {k : ℕ} {S G : Set ℂ} {A : ℂ}
    {F : ℂ → (Fin k → ℂ) → ℂ} (hS : IsHorizontalStrip S) (hG : IsOpen G) (hA : A ∈ G)
    (hF_diff : DifferentiableOn ℂ (fun p : ℂ × (Fin k → ℂ) ↦ F p.1 p.2)
      (S ×ˢ Set.univ.pi fun _ ↦ G))
    (hF_maps : ∀ s ∈ S, ∀ z : Fin k → ℂ, (∀ i, z i ∈ G) → F s z ∈ G)
    (hF_sum : ∀ K ⊆ S, IsCompact K → ∀ N ⊆ G, IsCompact N →
      ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
        ∀ s ∈ K, ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) → ‖F (s - j) z - A‖ ≤ c j) :
    ∃ y : ℂ → ℂ, DifferentiableOn ℂ y S ∧ MapsTo y S G ∧
      (∀ s ∈ S, y (s + k) = F s (fun i ↦ y (s + i))) ∧
      ∃ δ : ℝ, 0 < δ ∧ Metric.closedBall A (2 * δ) ⊆ G ∧
        ∀ b₁ b₂ : ℝ, b₁ < b₂ → {s : ℂ | b₁ ≤ s.im ∧ s.im ≤ b₂} ⊆ S →
          ∃ J : ℝ, ∀ s, b₁ < s.im → s.im < b₂ → s.re < -J → y s ∈ Metric.closedBall A δ := by
  classical
  obtain ⟨r, hr, hrG⟩ := Metric.isOpen_iff.mp hG A hA
  let δ : ℝ := r / 4
  have hδ : 0 < δ := by positivity
  have hN : Metric.closedBall A (2 * δ) ⊆ G :=
    (closedBall_subset_ball (by simp only [δ]; linarith)).trans hrG
  obtain ⟨l, h, hlh, hS_eq⟩ := hS
  obtain ⟨b₁, b₂, hb₁_anti, hb₂_mono, hb_bds, hb_cov⟩ := exists_strip_exhaustion l h hlh
  have hsub_ex : ∀ n : ℕ, ∃ y_n : ℂ → ℂ,
      DifferentiableOn ℂ y_n {s : ℂ | b₁ n < s.im ∧ s.im < b₂ n} ∧
      MapsTo y_n {s : ℂ | b₁ n < s.im ∧ s.im < b₂ n} G ∧
      (∀ s, b₁ n < s.im → s.im < b₂ n → y_n (s + k) = F s (fun i ↦ y_n (s + i))) ∧
      ∃ J_n : ℝ, ∀ s, b₁ n < s.im → s.im < b₂ n → s.re < -J_n →
        y_n s ∈ Metric.closedBall A δ := fun n ↦
    exists_holomorphic_transfer_substrip hS_eq hG hF_diff hF_maps hF_sum hδ hN
      (hb_bds n).1 (hb_bds n).2.1 (hb_bds n).2.2
  choose y_n hy_diff hy_maps hy_eq hy_bd using hsub_ex
  have hagree : ∀ m n : ℕ, m ≤ n →
      Set.EqOn (y_n m) (y_n n) {s : ℂ | b₁ m < s.im ∧ s.im < b₂ m} := by
    intro m n hmn
    refine eqOn_transfer_substrip hS_eq hF_diff hF_sum hδ hN
      (hb_bds m).1 (hb_bds m).2.2
      (hy_eq m) (fun s hs₁ hs₂ ↦ hy_eq n s ((hb₁_anti hmn).trans_lt hs₁)
        (hs₂.trans_le (hb₂_mono hmn)))
      (hy_bd m) ?_
    obtain ⟨J_n, hJ_n⟩ := hy_bd n
    exact ⟨J_n, fun s hs₁ hs₂ hs_re ↦
      hJ_n s ((hb₁_anti hmn).trans_lt hs₁) (hs₂.trans_le (hb₂_mono hmn)) hs_re⟩
  have hcov_S : ∀ s ∈ S, ∃ n : ℕ, b₁ n < s.im ∧ s.im < b₂ n := by
    intro s hs
    rw [hS_eq, Set.mem_ofPred_eq] at hs
    exact hb_cov s.im hs.1 hs.2
  let y : ℂ → ℂ := fun s ↦ if hs : s ∈ S then y_n (Nat.find (hcov_S s hs)) s else A
  have hy_eqOn_n : ∀ n : ℕ, Set.EqOn y (y_n n) {s : ℂ | b₁ n < s.im ∧ s.im < b₂ n} := by
    intro n s hs
    have hsS : s ∈ S := substrip_mem_of_bounds hS_eq (hb_bds n).1 (hb_bds n).2.2 hs
    let m : ℕ := Nat.find (hcov_S s hsS)
    have hmn : m ≤ n := Nat.find_le hs
    have hsm : b₁ m < s.im ∧ s.im < b₂ m := Nat.find_spec (hcov_S s hsS)
    change (if hs' : s ∈ S then y_n (Nat.find (hcov_S s hs')) s else A) = y_n n s
    split_ifs
    exact hagree m n hmn hsm
  refine ⟨y, ?_, ?_, ?_, δ, hδ, hN, ?_⟩
  · intro s hs
    obtain ⟨n, hsn⟩ := hcov_S s hs
    let U_n : Set ℂ := {t : ℂ | b₁ n < t.im ∧ t.im < b₂ n}
    have hUn_open : IsOpen U_n :=
      (isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)
    have hd_at : DifferentiableAt ℂ (y_n n) s :=
      (hy_diff n).differentiableAt (hUn_open.mem_nhds hsn)
    have hcongr : y =ᶠ[𝓝 s] y_n n :=
      Filter.eventuallyEq_of_mem (hUn_open.mem_nhds hsn) fun t ht ↦ hy_eqOn_n n ht
    exact (hd_at.congr_of_eventuallyEq hcongr).differentiableWithinAt
  · intro s hs
    obtain ⟨n, hsn⟩ := hcov_S s hs
    rw [hy_eqOn_n n hsn]
    exact hy_maps n hsn
  · intro s hs
    obtain ⟨n, hsn⟩ := hcov_S s hs
    have hsk : b₁ n < (s + (k : ℂ)).im ∧ (s + (k : ℂ)).im < b₂ n := by simpa using hsn
    have hsi : ∀ i : Fin k, b₁ n < (s + (i : ℂ)).im ∧ (s + (i : ℂ)).im < b₂ n := fun i ↦ by
      simpa using hsn
    rw [hy_eqOn_n n hsk, hy_eq n s hsn.1 hsn.2]
    congr 1
    ext i
    exact (hy_eqOn_n n (hsi i)).symm
  · intro c₁ c₂ hc hsub
    have hc₁_mem : ((c₁ : ℂ) * Complex.I) ∈ S := hsub ⟨by simp, by simpa using hc.le⟩
    have hc₂_mem : ((c₂ : ℂ) * Complex.I) ∈ S := hsub ⟨by simpa using hc.le, by simp⟩
    rw [hS_eq, Set.mem_ofPred_eq] at hc₁_mem hc₂_mem
    have hl_c₁ : l < (c₁ : EReal) := by simpa using hc₁_mem.1
    have hc₁_h : (c₁ : EReal) < h := by simpa using hc₁_mem.2
    have hl_c₂ : l < (c₂ : EReal) := by simpa using hc₂_mem.1
    have hc₂_h : (c₂ : EReal) < h := by simpa using hc₂_mem.2
    obtain ⟨n₁, hn₁⟩ := hb_cov c₁ hl_c₁ hc₁_h
    obtain ⟨n₂, hn₂⟩ := hb_cov c₂ hl_c₂ hc₂_h
    let n : ℕ := max n₁ n₂
    have hbn₁ : b₁ n < c₁ := (hb₁_anti (le_max_left n₁ n₂)).trans_lt hn₁.1
    have hbn₂ : c₂ < b₂ n := hn₂.2.trans_le (hb₂_mono (le_max_right n₁ n₂))
    obtain ⟨J_n, hJ_n⟩ := hy_bd n
    refine ⟨J_n, fun s hs₁ hs₂ hs_re ↦ ?_⟩
    have hsn : b₁ n < s.im ∧ s.im < b₂ n := ⟨hbn₁.trans hs₁, hs₂.trans hbn₂⟩
    rw [hy_eqOn_n n hsn]
    exact hJ_n s hsn.1 hsn.2 hs_re

/-- **Main Existence Theorem (Repaired) for $k$-th Order Holomorphic Transfer Equations.**
Let `S` be a horizontal strip, `G` an open subset of `ℂ`, and `A ∈ G`. Suppose `F` is holomorphic
on `S × G^k`, maps `S × G^k` into `G`, and satisfies the uniform summability decay condition
`∑_{j=1}^∞ ‖F (s - j) z - A‖_{K, N^k} < ∞` on all compact `K ⊆ S` and `N ⊆ G`. Then there
exists a holomorphic map `y : S → G` solving `y (s + k) = F s (fun i ↦ y (s + i))` on `S`. -/
theorem exists_holomorphic_transfer_solution {k : ℕ} {S G : Set ℂ} {A : ℂ}
    {F : ℂ → (Fin k → ℂ) → ℂ} (hS : IsHorizontalStrip S) (hG : IsOpen G) (hA : A ∈ G)
    (hF_diff : DifferentiableOn ℂ (fun p : ℂ × (Fin k → ℂ) ↦ F p.1 p.2)
      (S ×ˢ Set.univ.pi fun _ ↦ G))
    (hF_maps : ∀ s ∈ S, ∀ z : Fin k → ℂ, (∀ i, z i ∈ G) → F s z ∈ G)
    (hF_sum : ∀ K ⊆ S, IsCompact K → ∀ N ⊆ G, IsCompact N →
      ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
        ∀ s ∈ K, ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) → ‖F (s - j) z - A‖ ≤ c j) :
    ∃ y : ℂ → ℂ, DifferentiableOn ℂ y S ∧ MapsTo y S G ∧
      ∀ s ∈ S, y (s + k) = F s (fun i ↦ y (s + i)) := by
  obtain ⟨y, hy_diff, hy_maps, hy_eq, _⟩ :=
    exists_holomorphic_transfer_solution_leftBounded hS hG hA hF_diff hF_maps hF_sum
  exact ⟨y, hy_diff, hy_maps, hy_eq⟩

/-- **Main Existence Theorem (Repaired) for Second-Order Holomorphic Transfer Equations.**
Specialization of `exists_holomorphic_transfer_solution` to `k = 2`, yielding a holomorphic
solution `y : S → G` of `y (s + 2) = F s (y s) (y (s + 1))`. -/
theorem exists_holomorphic_secondOrder_transfer_solution {S G : Set ℂ} {A : ℂ}
    {F : ℂ → ℂ → ℂ → ℂ} (hS : IsHorizontalStrip S) (hG : IsOpen G) (hA : A ∈ G)
    (hF_diff : DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ ↦ F p.1 p.2.1 p.2.2) (S ×ˢ G ×ˢ G))
    (hF_maps : ∀ s ∈ S, ∀ z w, z ∈ G → w ∈ G → F s z w ∈ G)
    (hF_sum : ∀ K ⊆ S, IsCompact K → ∀ N ⊆ G, IsCompact N →
      ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
        ∀ s ∈ K, ∀ z ∈ N, ∀ w ∈ N, ‖F (s - j) z w - A‖ ≤ c j) :
    ∃ y : ℂ → ℂ, DifferentiableOn ℂ y S ∧ MapsTo y S G ∧
      ∀ s ∈ S, y (s + 2) = F s (y s) (y (s + 1)) := by
  let F' : ℂ → (Fin 2 → ℂ) → ℂ := fun s z ↦ F s (z 0) (z 1)
  have hF'_diff : DifferentiableOn ℂ (fun p : ℂ × (Fin 2 → ℂ) ↦ F' p.1 p.2)
      (S ×ˢ Set.univ.pi fun _ ↦ G) := by
    let proj : ℂ × (Fin 2 → ℂ) → ℂ × ℂ × ℂ := fun p ↦ (p.1, p.2 0, p.2 1)
    have hproj_diff : Differentiable ℂ proj := by
      dsimp only [proj]
      fun_prop
    have hproj_maps : MapsTo proj (S ×ˢ Set.univ.pi fun _ ↦ G) (S ×ˢ G ×ˢ G) := by
      intro p hp
      exact ⟨hp.1, hp.2 0 (mem_univ 0), hp.2 1 (mem_univ 1)⟩
    exact hF_diff.comp hproj_diff.differentiableOn hproj_maps
  have hF'_maps : ∀ s ∈ S, ∀ z : Fin 2 → ℂ, (∀ i, z i ∈ G) → F' s z ∈ G :=
    fun s hs z hz ↦ hF_maps s hs (z 0) (z 1) (hz 0) (hz 1)
  have hF'_sum : ∀ K ⊆ S, IsCompact K → ∀ N ⊆ G, IsCompact N →
      ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
        ∀ s ∈ K, ∀ z : Fin 2 → ℂ, (∀ i, z i ∈ N) → ‖F' (s - j) z - A‖ ≤ c j := by
    intro K hKS hK N hNG hN
    obtain ⟨c, hc, hcle⟩ := hF_sum K hKS hK N hNG hN
    exact ⟨c, hc, fun j hj s hs z hz ↦ hcle j hj s hs (z 0) (hz 0) (z 1) (hz 1)⟩
  obtain ⟨y, hy_diff, hy_maps, hy_eq⟩ :=
    exists_holomorphic_transfer_solution hS hG hA hF'_diff hF'_maps hF'_sum
  refine ⟨y, hy_diff, hy_maps, fun s hs ↦ ?_⟩
  simpa [F'] using hy_eq s hs

/-- **Supremum-norm series formulation of the Main Existence Theorem**:
directly accepts the supremum-norm series assumption over compact `K ×ˢ N^k` and expresses the
functional equation both via shifted evaluation `y (s + k)` and via the iterated unit shift
`shiftOp^[k] y`. -/
theorem exists_holomorphic_transfer_solution_sSup {k : ℕ} {S G : Set ℂ} {A : ℂ}
    {F : ℂ → (Fin k → ℂ) → ℂ} (hS : IsHorizontalStrip S) (hG : IsOpen G) (hA : A ∈ G)
    (hF_diff : DifferentiableOn ℂ (fun p : ℂ × (Fin k → ℂ) ↦ F p.1 p.2)
      (S ×ˢ Set.univ.pi fun _ ↦ G))
    (hF_maps : ∀ s ∈ S, ∀ z : Fin k → ℂ, (∀ i, z i ∈ G) → F s z ∈ G)
    (hF_bdd : ∀ K ⊆ S, IsCompact K → ∀ N ⊆ G, IsCompact N →
      ∀ j : ℕ, BddAbove ((fun p : ℂ × (Fin k → ℂ) ↦
        ‖F (p.1 - ((j + 1 : ℕ) : ℂ)) p.2 - A‖) '' (K ×ˢ Set.univ.pi fun _ ↦ N)))
    (hF_sum : ∀ K ⊆ S, IsCompact K → ∀ N ⊆ G, IsCompact N →
      Summable (fun j : ℕ ↦ sSup ((fun p : ℂ × (Fin k → ℂ) ↦
        ‖F (p.1 - ((j + 1 : ℕ) : ℂ)) p.2 - A‖) '' (K ×ˢ Set.univ.pi fun _ ↦ N)))) :
    ∃ y : ℂ → ℂ, DifferentiableOn ℂ y S ∧ MapsTo y S G ∧
      (∀ s ∈ S, y (s + k) = F s (fun i ↦ y (s + i))) ∧
      (∀ s ∈ S, (shiftOp^[k] y) s = F s (fun i ↦ (shiftOp^[(i : ℕ)] y) s)) := by
  obtain ⟨y, hy_diff, hy_maps, hy_eq⟩ :=
    exists_holomorphic_transfer_solution hS hG hA hF_diff hF_maps fun K hKS hK N hNG hN ↦
      summable_sSup_transfer_iff.mp ⟨hF_bdd K hKS hK N hNG hN, hF_sum K hKS hK N hNG hN⟩
  refine ⟨y, hy_diff, hy_maps, hy_eq, fun s hs ↦ ?_⟩
  simpa only [shiftOp_iterate] using hy_eq s hs

end Papers.arxiv_2103_09292
