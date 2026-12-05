module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James David Nixon, "Infinite Compositions
   and Complex Dynamics; Generalizing Schr\"{o}der and Abel Functions", arXiv:2108.13519,
   https://arxiv.org/abs/2108.13519. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13519.InfiniteComposition
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Entire Functions and the Modified Abel Equation

This module formalizes the Modified Abel Theorem and its exponential and logistic specializations
for entire functions $f : \mathbb{C} \to \mathbb{C}$. Given a left-shift-invariant open domain
$\mathcal{G} \subseteq \mathbb{C}$ and a holomorphic weight $u : \mathcal{G} \to \mathbb{C}$ such
that $\sum_{j=1}^\infty \sup_{s \in \mathcal{S}} |u(s - j)| < \infty$ on every compact subset
$\mathcal{S} \subseteq \mathcal{G}$, the infinite right-composition
$$F(s) = \Omega_{j=1}^\infty u(s - j) f(z) \bullet z$$
converges locally uniformly on $\mathcal{G} \times \mathbb{C}$ to a holomorphic function
$F : \mathcal{G} \to \mathbb{C}$ satisfying the modified Abel equation
$F(s + 1) = u(s) f(F(s))$.

We then instantiate this construction for the exponential weight $u(s) = e^s$ on $\mathbb{C}$ and
for the logistic weight family $u_\beta(s) = (e^{-\beta s} + 1)^{-1}$ ($\Re(\beta) > 0$) away from
the shifted poles $\beta(s - j) = (2k + 1)\pi i$. All results are proved under standard Lean
axioms.

## Main declarations

* `abelTerm`: step map `(s, z) ↦ u (s - (j + 1)) * f z` in the modified Abel composition.
* `modifiedAbel`: infinite right-composition limit `omegaCompLimit (abelTerm u f) s 0`.
* `modifiedAbel_tendstoLocallyUniformlyOn_and_differentiableOn`: the Modified Abel Theorem,
  proving locally uniform convergence on `G ×ˢ Set.univ`, holomorphy on `G`, and the functional
  equation `F(s + 1) = u(s) f(F(s))`.
* `expAbel`, `expAbel_differentiable`, `expAbel_functional_eq`: entire modified Abel function for
  $u(s) = e^s$.
* `logisticWeight`, `logisticAbelDomain`, `logisticAbel`, `isOpen_logisticAbelDomain`,
  `logisticAbel_differentiableOn`, `logisticAbel_functional_eq`: holomorphic logistic modified
  Abel family for $\Re(\beta) > 0$.

## Source correspondence

* `main.tex`, Section 3, Theorem 3.1 (`\label{thmABL}`,
  lines 198–226), exponential specialization (lines 228–238), and logistic family (lines 248–262).

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2108_13519

/-- Step map $H_j(s, z) = u(s - (j + 1)) f(z)$ of the modified Abel infinite right-composition. -/
def abelTerm (u f : ℂ → ℂ) (j : ℕ) (s z : ℂ) : ℂ :=
  u (s - (j + 1 : ℕ)) * f z

theorem abelTerm_def (u f : ℂ → ℂ) :
    abelTerm u f = fun j s z ↦ u (s - (j + 1 : ℕ)) * f z := by
  unfold abelTerm; rfl

@[simp]
theorem abelTerm_apply (u f : ℂ → ℂ) (j : ℕ) (s z : ℂ) :
    abelTerm u f j s z = u (s - (j + 1 : ℕ)) * f z := by
  unfold abelTerm; rfl

/-- Shifting the index `j` by `1` in `abelTerm` is equivalent to shifting `s` to `s - 1`. -/
theorem abelTerm_succ (u f : ℂ → ℂ) (j : ℕ) (s z : ℂ) :
    abelTerm u f (j + 1) s z = abelTerm u f j (s - 1) z := by
  simp only [abelTerm_apply]
  congr 2
  push_cast
  ring

/-- Infinite right-composition limit $F(s) = \Omega_{j=1}^\infty u(s - j) f(z) \bullet 0$ solving
the modified Abel equation. -/
noncomputable def modifiedAbel (u f : ℂ → ℂ) (s : ℂ) : ℂ :=
  omegaCompLimit (abelTerm u f) s 0

theorem modifiedAbel_def (u f : ℂ → ℂ) (s : ℂ) :
    modifiedAbel u f s = omegaCompLimit (abelTerm u f) s 0 := by
  unfold modifiedAbel; rfl

private lemma omegaCompParam_abelTerm_shift (u f : ℂ → ℂ) (n : ℕ) (s z : ℂ) :
    omegaCompParam (fun j ↦ abelTerm u f (j + 1)) n s z =
      omegaCompParam (abelTerm u f) n (s - 1) z := by
  simp only [omegaCompParam_def]
  congr 1
  ext j w
  exact abelTerm_succ u f j s w

private lemma omegaCompLimit_abelTerm_shift (u f : ℂ → ℂ) (s : ℂ) :
    omegaCompLimit (fun j ↦ abelTerm u f (j + 1)) s 0 = modifiedAbel u f (s - 1) := by
  simp only [modifiedAbel_def, omegaCompLimit_def, omegaCompParam_abelTerm_shift]

/-- General form of the Modified Abel Theorem where `u` is holomorphic on an auxiliary open domain
`D` containing all positive integer left-shifts `s - (j + 1)` of `s ∈ G`. -/
private theorem modifiedAbel_aux {u f : ℂ → ℂ} {G D : Set ℂ}
    (hf : Differentiable ℂ f) (hG_open : IsOpen G)
    (hG_maps : ∀ j : ℕ, ∀ s ∈ G, s - (j + 1 : ℕ) ∈ D)
    (hu_diff : DifferentiableOn ℂ u D)
    (hu_sum : ∀ S ⊆ G, IsCompact S →
      ∃ M : ℕ → ℝ, Summable M ∧ ∀ j, ∀ s ∈ S, ‖u (s - (j + 1 : ℕ))‖ ≤ M j) :
    TendstoLocallyUniformlyOn (fun n (p : ℂ × ℂ) ↦ omegaCompParam (abelTerm u f) n p.1 p.2)
      (fun p ↦ modifiedAbel u f p.1) atTop (G ×ˢ Set.univ) ∧
    DifferentiableOn ℂ (modifiedAbel u f) G ∧
    (∀ s ∈ G, modifiedAbel u f s = u (s - 1) * f (modifiedAbel u f (s - 1))) := by
  have hH_diff_G : ∀ j, DifferentiableOn ℂ
      (fun p : ℂ × ℂ ↦ abelTerm u f j p.1 p.2) (G ×ˢ Set.univ) := by
    intro j
    have hshift_diff : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ p.1 - (j + 1 : ℕ)) (G ×ˢ Set.univ) :=
      differentiableOn_fst.sub_const ((j + 1 : ℕ) : ℂ)
    have hshift_maps : MapsTo (fun p : ℂ × ℂ ↦ p.1 - (j + 1 : ℕ)) (G ×ˢ Set.univ) D := by
      intro p hp
      exact hG_maps j p.1 hp.1
    have hu_comp : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ u (p.1 - (j + 1 : ℕ))) (G ×ˢ Set.univ) :=
      hu_diff.comp hshift_diff hshift_maps
    have hf_comp : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ f p.2) (G ×ˢ Set.univ) :=
      (hf.comp differentiable_snd).differentiableOn
    exact hu_comp.mul hf_comp
  have hlocal : ∀ s₀ ∈ G, ∃ r > 0, ball s₀ r ⊆ G ∧
      TendstoLocallyUniformlyOn (fun n (p : ℂ × ℂ) ↦ omegaCompParam (abelTerm u f) n p.1 p.2)
        (fun p ↦ modifiedAbel u f p.1) atTop (ball s₀ r ×ˢ Set.univ) ∧
      DifferentiableOn ℂ (modifiedAbel u f) (ball s₀ r) ∧
      (∀ s ∈ ball s₀ r, modifiedAbel u f s = u (s - 1) * f (modifiedAbel u f (s - 1))) := by
    intro s₀ hs₀
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hG_open s₀ hs₀
    let r : ℝ := δ / 2
    have hr_pos : 0 < r := half_pos hδ_pos
    have hCB_sub : closedBall s₀ r ⊆ G :=
      (closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub
    have hB_sub : ball s₀ r ⊆ G := ball_subset_closedBall.trans hCB_sub
    have hsum_B : ∀ N ⊆ (Set.univ : Set ℂ), IsCompact N →
        ∃ M : ℕ → ℝ, Summable M ∧ ∀ j, ∀ s ∈ ball s₀ r, ∀ z ∈ N,
          ‖abelTerm u f j s z - 0‖ ≤ M j := by
      intro N _ hN_comp
      obtain ⟨Mu, hMu_sum, hMu⟩ := hu_sum (closedBall s₀ r) hCB_sub (isCompact_closedBall s₀ r)
      obtain ⟨C, hC⟩ := hN_comp.exists_bound_of_continuousOn hf.continuous.continuousOn
      let C' : ℝ := max C 0
      refine ⟨fun j ↦ Mu j * C', hMu_sum.mul_right C', ?_⟩
      intro j s hs z hz
      have hs_cb : s ∈ closedBall s₀ r := ball_subset_closedBall hs
      have hMu_nonneg : 0 ≤ Mu j :=
        (norm_nonneg _).trans (hMu j s hs_cb)
      have hf_le : ‖f z‖ ≤ C' := (hC z hz).trans (le_max_left C 0)
      rw [sub_zero, abelTerm_apply, norm_mul]
      exact mul_le_mul (hMu j s hs_cb) hf_le (norm_nonneg _) hMu_nonneg
    obtain ⟨hloc, _, hdiff, hshift⟩ :=
      infiniteComposition_tendstoLocallyUniformlyOn_and_differentiableOn
        (S := ball s₀ r) (G := Set.univ) (A := (0 : ℂ)) (H := abelTerm u f)
        isOpen_ball isOpen_univ (mem_univ 0)
        (fun j ↦ (hH_diff_G j).mono (prod_mono_left hB_sub))
        (fun _ ↦ mapsTo_univ _ _)
        hsum_B
    refine ⟨r, hr_pos, hB_sub, ?_, ?_, ?_⟩
    · simpa only [← modifiedAbel_def] using hloc
    · simpa only [← modifiedAbel_def] using hdiff
    · intro s hs
      have h0 := hshift s hs
      rw [← modifiedAbel_def, omegaCompLimit_abelTerm_shift, abelTerm_apply] at h0
      simpa using h0
  choose r hr_pos hr_sub hloc hdiff hshift using hlocal
  refine ⟨?_, ?_, ?_⟩
  · have hunion_eq :
        (⋃ s₀ ∈ (Set.univ : Set G), ball s₀.1 (r s₀.1 s₀.2) ×ˢ (Set.univ : Set ℂ)) =
          G ×ˢ Set.univ := by
      ext p
      simp only [mem_iUnion, mem_univ, Subtype.exists, mem_prod, and_true]
      constructor
      · rintro ⟨s₀, hs₀, -, hp⟩
        exact hr_sub s₀ hs₀ hp
      · intro hp
        exact ⟨p.1, hp, trivial, mem_ball_self (hr_pos p.1 hp)⟩
    rw [← hunion_eq]
    exact tendstoLocallyUniformlyOn_biUnion (fun s₀ _ ↦ isOpen_ball.prod isOpen_univ)
      (fun s₀ _ ↦ hloc s₀.1 s₀.2)
  · intro s₀ hs₀
    exact ((hdiff s₀ hs₀).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self (hr_pos s₀ hs₀)))).differentiableWithinAt
  · intro s₀ hs₀
    exact hshift s₀ hs₀ s₀ (mem_ball_self (hr_pos s₀ hs₀))

private lemma sub_nat_succ_mem {G : Set ℂ} (hG_shift : ∀ s ∈ G, s - 1 ∈ G)
    {s : ℂ} (hs : s ∈ G) (j : ℕ) : s - (j + 1 : ℕ) ∈ G := by
  induction j with
  | zero => simpa using hG_shift s hs
  | succ j ih =>
    have h : s - ((j + 1 + 1 : ℕ) : ℂ) = s - (j + 1 : ℕ) - 1 := by push_cast; ring
    rw [h]
    exact hG_shift _ ih

/-- The Modified Abel Theorem: if `f : ℂ → ℂ` is entire, `G ⊆ ℂ` is open and invariant under
`s ↦ s - 1`, and `u` is holomorphic on `G` with summable uniform bounds for `u(s - (j + 1))` on
every compact subset `S ⊆ G`, then the finite right-compositions of `abelTerm u f` converge
locally uniformly on `G ×ˢ Set.univ` to a holomorphic function `modifiedAbel u f` on `G`
satisfying `F(s) = u(s - 1) f(F(s - 1))` for `s ∈ G` and `F(s + 1) = u(s) f(F(s))` whenever
`s + 1 ∈ G`. -/
theorem modifiedAbel_tendstoLocallyUniformlyOn_and_differentiableOn
    {u f : ℂ → ℂ} {G : Set ℂ}
    (hf : Differentiable ℂ f) (hG_open : IsOpen G) (hG_shift : ∀ s ∈ G, s - 1 ∈ G)
    (hu_diff : DifferentiableOn ℂ u G)
    (hu_sum : ∀ S ⊆ G, IsCompact S →
      ∃ M : ℕ → ℝ, Summable M ∧ ∀ j, ∀ s ∈ S, ‖u (s - (j + 1 : ℕ))‖ ≤ M j) :
    TendstoLocallyUniformlyOn (fun n (p : ℂ × ℂ) ↦ omegaCompParam (abelTerm u f) n p.1 p.2)
      (fun p ↦ modifiedAbel u f p.1) atTop (G ×ˢ Set.univ) ∧
    DifferentiableOn ℂ (modifiedAbel u f) G ∧
    (∀ s ∈ G, modifiedAbel u f s = u (s - 1) * f (modifiedAbel u f (s - 1))) ∧
    (∀ {s : ℂ}, s + 1 ∈ G → modifiedAbel u f (s + 1) = u s * f (modifiedAbel u f s)) := by
  obtain ⟨hconv, hdiff, hshift⟩ := modifiedAbel_aux hf hG_open
    (fun j s hs ↦ sub_nat_succ_mem hG_shift hs j) hu_diff hu_sum
  refine ⟨hconv, hdiff, hshift, ?_⟩
  intro s hs
  simpa [add_sub_cancel_right] using hshift (s + 1) hs

/-- Holomorphy of `modifiedAbel u f` on `G` under the hypotheses of the Modified Abel Theorem. -/
theorem modifiedAbel_differentiableOn {u f : ℂ → ℂ} {G : Set ℂ}
    (hf : Differentiable ℂ f) (hG_open : IsOpen G) (hG_shift : ∀ s ∈ G, s - 1 ∈ G)
    (hu_diff : DifferentiableOn ℂ u G)
    (hu_sum : ∀ S ⊆ G, IsCompact S →
      ∃ M : ℕ → ℝ, Summable M ∧ ∀ j, ∀ s ∈ S, ‖u (s - (j + 1 : ℕ))‖ ≤ M j) :
    DifferentiableOn ℂ (modifiedAbel u f) G :=
  (modifiedAbel_tendstoLocallyUniformlyOn_and_differentiableOn
    hf hG_open hG_shift hu_diff hu_sum).2.1

/-- Functional equation `F(s + 1) = u(s) * f(F(s))` for `modifiedAbel u f` when `s + 1 ∈ G`. -/
theorem modifiedAbel_functional_eq {u f : ℂ → ℂ} {G : Set ℂ}
    (hf : Differentiable ℂ f) (hG_open : IsOpen G) (hG_shift : ∀ s ∈ G, s - 1 ∈ G)
    (hu_diff : DifferentiableOn ℂ u G)
    (hu_sum : ∀ S ⊆ G, IsCompact S →
      ∃ M : ℕ → ℝ, Summable M ∧ ∀ j, ∀ s ∈ S, ‖u (s - (j + 1 : ℕ))‖ ≤ M j)
    {s : ℂ} (hs : s + 1 ∈ G) :
    modifiedAbel u f (s + 1) = u s * f (modifiedAbel u f s) :=
  (modifiedAbel_tendstoLocallyUniformlyOn_and_differentiableOn
    hf hG_open hG_shift hu_diff hu_sum).2.2.2 hs

/-! ### Exponential Specialization ($u(s) = e^s$) -/

/-- Exponential modified Abel function $F_{\exp}(s) = \Omega_{j=1}^\infty e^{s - j} f(z) \bullet 0$
associated to an entire function `f`. -/
noncomputable def expAbel (f : ℂ → ℂ) : ℂ → ℂ :=
  modifiedAbel Complex.exp f

theorem expAbel_def (f : ℂ → ℂ) :
    expAbel f = modifiedAbel Complex.exp f := by
  unfold expAbel; rfl

theorem expAbel_apply (f : ℂ → ℂ) (s : ℂ) :
    expAbel f s = modifiedAbel Complex.exp f s := by
  unfold expAbel; rfl

private lemma exp_shift_summable_on_compact {S : Set ℂ} (hS : IsCompact S) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ j, ∀ s ∈ S, ‖Complex.exp (s - (j + 1 : ℕ))‖ ≤ M j := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn Complex.continuous_exp.continuousOn
  let C' : ℝ := max C 0
  have hr_nonneg : 0 ≤ Real.exp (-1) := (Real.exp_pos (-1)).le
  have hr_lt_one : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hgeom : Summable (fun j : ℕ ↦ C' * Real.exp (-1) * (Real.exp (-1)) ^ j) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left (C' * Real.exp (-1))
  refine ⟨fun j ↦ C' * Real.exp (-1) * (Real.exp (-1)) ^ j, hgeom, ?_⟩
  intro j s hs
  have hsplit : s - ((j + 1 : ℕ) : ℂ) = s + (-(j + 1 : ℕ) : ℂ) := sub_eq_add_neg _ _
  rw [hsplit, Complex.exp_add, norm_mul, Complex.norm_exp (-(j + 1 : ℕ) : ℂ)]
  have hre : ((-(j + 1 : ℕ) : ℂ)).re = -(j + 1 : ℝ) := by simp
  have hexp_pow : Real.exp (-(j + 1 : ℝ)) = Real.exp (-1) * (Real.exp (-1)) ^ j := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [hre, hexp_pow]
  change ‖Complex.exp s‖ * (Real.exp (-1) * Real.exp (-1) ^ j) ≤
    C' * Real.exp (-1) * Real.exp (-1) ^ j
  rw [mul_assoc C']
  exact mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left C 0))
    (mul_nonneg hr_nonneg (pow_nonneg hr_nonneg j))

/-- For any entire function `f`, the finite right-compositions of `abelTerm Complex.exp f`
converge locally uniformly on `Set.univ ×ˢ Set.univ` to `expAbel f`. -/
theorem expAbel_tendstoLocallyUniformlyOn {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    TendstoLocallyUniformlyOn
      (fun n (p : ℂ × ℂ) ↦ omegaCompParam (abelTerm Complex.exp f) n p.1 p.2)
      (fun p ↦ expAbel f p.1) atTop (Set.univ ×ˢ Set.univ) := by
  have h := (modifiedAbel_tendstoLocallyUniformlyOn_and_differentiableOn hf isOpen_univ
    (fun _ _ ↦ mem_univ _) Complex.differentiable_exp.differentiableOn
    (fun _ _ hS ↦ exp_shift_summable_on_compact hS)).1
  simpa only [← expAbel_apply] using h

/-- For any entire function `f`, `expAbel f` is entire on `ℂ`. -/
theorem expAbel_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (expAbel f) := by
  rw [expAbel_def, ← differentiableOn_univ]
  exact modifiedAbel_differentiableOn hf isOpen_univ (fun _ _ ↦ mem_univ _)
    Complex.differentiable_exp.differentiableOn (fun _ _ hS ↦ exp_shift_summable_on_compact hS)

/-- Shift form of the exponential modified Abel equation for all `s : ℂ`. -/
theorem expAbel_shift_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f) (s : ℂ) :
    expAbel f s = Complex.exp (s - 1) * f (expAbel f (s - 1)) := by
  rw [expAbel_apply, expAbel_apply]
  exact (modifiedAbel_tendstoLocallyUniformlyOn_and_differentiableOn hf isOpen_univ
    (fun _ _ ↦ mem_univ _) Complex.differentiable_exp.differentiableOn
    (fun _ _ hS ↦ exp_shift_summable_on_compact hS)).2.2.1 s (mem_univ s)

/-- For any entire function `f`, `expAbel f` satisfies the exponential modified Abel equation
`F_exp(s + 1) = exp(s) * f(F_exp(s))` for all `s : ℂ`. -/
theorem expAbel_functional_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f) (s : ℂ) :
    expAbel f (s + 1) = Complex.exp s * f (expAbel f s) := by
  rw [expAbel_apply, expAbel_apply]
  exact modifiedAbel_functional_eq hf isOpen_univ (fun _ _ ↦ mem_univ _)
    Complex.differentiable_exp.differentiableOn (fun _ _ hS ↦ exp_shift_summable_on_compact hS)
    (mem_univ (s + 1))

/-! ### Logistic Specialization ($u_\beta(s) = (e^{-\beta s} + 1)^{-1}$) -/

/-- Logistic weight $u_\beta(s) = (e^{-\beta s} + 1)^{-1}$. -/
noncomputable def logisticWeight (beta s : ℂ) : ℂ :=
  1 / (Complex.exp (-beta * s) + 1)

theorem logisticWeight_def (beta : ℂ) :
    logisticWeight beta = fun s ↦ 1 / (Complex.exp (-beta * s) + 1) := by
  unfold logisticWeight; rfl

@[simp]
theorem logisticWeight_apply (beta s : ℂ) :
    logisticWeight beta s = 1 / (Complex.exp (-beta * s) + 1) := by
  unfold logisticWeight; rfl

/-- Natural domain of holomorphy of the logistic modified Abel function $F_\beta$, consisting of
all $s \in \mathbb{C}$ whose positive integer left-shifts avoid the poles of $u_\beta$. -/
def logisticAbelDomain (beta : ℂ) : Set ℂ :=
  {s : ℂ | ∀ (j : ℕ) (k : ℤ), beta * (s - (j + 1 : ℕ)) ≠ (2 * k + 1) * Real.pi * Complex.I}

theorem logisticAbelDomain_def (beta : ℂ) :
    logisticAbelDomain beta =
      {s : ℂ | ∀ (j : ℕ) (k : ℤ), beta * (s - (j + 1 : ℕ)) ≠ (2 * k + 1) * Real.pi * Complex.I} :=
  by unfold logisticAbelDomain; rfl

@[simp]
theorem mem_logisticAbelDomain_iff {beta s : ℂ} :
    s ∈ logisticAbelDomain beta ↔
      ∀ (j : ℕ) (k : ℤ), beta * (s - (j + 1 : ℕ)) ≠ (2 * k + 1) * Real.pi * Complex.I := by
  rw [logisticAbelDomain_def]; rfl

/-- Left-shift invariance of `logisticAbelDomain beta`. -/
theorem sub_one_mem_logisticAbelDomain {beta s : ℂ} (hs : s ∈ logisticAbelDomain beta) :
    s - 1 ∈ logisticAbelDomain beta := by
  rw [mem_logisticAbelDomain_iff] at hs ⊢
  intro j k
  have hshift : s - 1 - ((j + 1 : ℕ) : ℂ) = s - ((j + 1 + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [hshift]
  exact hs (j + 1) k

/-- Logistic modified Abel function
$F_\beta(s) = \Omega_{j=1}^\infty \frac{f(z)}{e^{\beta(j - s)} + 1} \bullet 0$. -/
noncomputable def logisticAbel (beta : ℂ) (f : ℂ → ℂ) : ℂ → ℂ :=
  modifiedAbel (logisticWeight beta) f

theorem logisticAbel_def (beta : ℂ) (f : ℂ → ℂ) :
    logisticAbel beta f = modifiedAbel (logisticWeight beta) f := by
  unfold logisticAbel; rfl

theorem logisticAbel_apply (beta : ℂ) (f : ℂ → ℂ) (s : ℂ) :
    logisticAbel beta f s = modifiedAbel (logisticWeight beta) f s := by
  unfold logisticAbel; rfl

/-- Domain where the single logistic weight `logisticWeight beta` has nonvanishing denominator. -/
private def logisticWeightDomain (beta : ℂ) : Set ℂ :=
  {w : ℂ | ∀ k : ℤ, beta * w ≠ (2 * k + 1) * Real.pi * Complex.I}

private lemma exp_neg_mul_add_one_eq_zero_iff {beta w : ℂ} :
    Complex.exp (-beta * w) + 1 = 0 ↔ ∃ k : ℤ, beta * w = (2 * k + 1) * Real.pi * Complex.I := by
  constructor
  · intro h
    have hexp_neg : Complex.exp (-beta * w) = -1 := eq_neg_of_add_eq_zero_left h
    have hexp_one : Complex.exp (-beta * w + Real.pi * Complex.I) = 1 := by
      rw [Complex.exp_add, hexp_neg, Complex.exp_pi_mul_I]
      ring
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp_one
    refine ⟨-n, ?_⟩
    push_cast
    linear_combination -hn
  · rintro ⟨k, hk⟩
    have harg : -beta * w = ((-k - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
        Real.pi * Complex.I := by
      push_cast
      linear_combination -hk
    have hexp1 : Complex.exp (((-k - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
      Complex.exp_eq_one_iff.mpr ⟨-k - 1, rfl⟩
    rw [harg, Complex.exp_add, hexp1, Complex.exp_pi_mul_I]
    ring

private lemma mem_logisticWeightDomain_iff {beta w : ℂ} :
    w ∈ logisticWeightDomain beta ↔ Complex.exp (-beta * w) + 1 ≠ 0 := by
  simp only [logisticWeightDomain, mem_ofPred_eq, ne_eq, exp_neg_mul_add_one_eq_zero_iff,
    not_exists]

private lemma isOpen_logisticWeightDomain (beta : ℂ) : IsOpen (logisticWeightDomain beta) := by
  have h_eq : logisticWeightDomain beta = (fun w : ℂ ↦ Complex.exp (-beta * w) + 1) ⁻¹' {0}ᶜ := by
    ext w
    simp [mem_logisticWeightDomain_iff]
  rw [h_eq]
  exact isOpen_compl_singleton.preimage
    ((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).add continuous_const)

private lemma differentiableOn_logisticWeight (beta : ℂ) :
    DifferentiableOn ℂ (logisticWeight beta) (logisticWeightDomain beta) := by
  rw [logisticWeight_def]
  refine DifferentiableOn.div (differentiableOn_const 1) ?_ ?_
  · exact ((Complex.differentiable_exp.comp
      ((differentiable_id.const_mul (-beta)))).add_const 1).differentiableOn
  · intro w hw
    exact mem_logisticWeightDomain_iff.mp hw

private lemma mem_logisticWeightDomain_of_re_lt_zero {beta w : ℂ} (hre : (beta * w).re < 0) :
    w ∈ logisticWeightDomain beta := by
  intro k hk
  have hzero : ((2 * (k : ℂ) + 1) * Real.pi * Complex.I).re = 0 := by
    have hcast : (2 * (k : ℂ) + 1) * (Real.pi : ℂ) * Complex.I =
        (((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hcast, Complex.mul_I_re]
    simp
  rw [hk] at hre
  exact lt_irrefl 0 (hzero ▸ hre)

/-- For `0 < beta.re`, `logisticAbelDomain beta` is an open subset of `ℂ`. -/
theorem isOpen_logisticAbelDomain {beta : ℂ} (hbeta : 0 < beta.re) :
    IsOpen (logisticAbelDomain beta) := by
  rw [isOpen_iff_mem_nhds]
  intro s₀ hs₀
  obtain ⟨N, hN⟩ := exists_nat_gt (((beta * s₀).re + ‖beta‖) / beta.re)
  let U : Set ℂ := ball s₀ 1 ∩
    ⋂ j ∈ Finset.range N, (fun s : ℂ ↦ s - (j + 1 : ℕ)) ⁻¹' logisticWeightDomain beta
  have hU_open : IsOpen U := by
    refine isOpen_ball.inter (isOpen_biInter_finset fun j _ ↦ ?_)
    exact (isOpen_logisticWeightDomain beta).preimage (continuous_id.sub continuous_const)
  have hs₀_mem : s₀ ∈ U := by
    refine ⟨mem_ball_self zero_lt_one, mem_iInter₂.mpr fun j _ ↦ ?_⟩
    exact fun k ↦ (mem_logisticAbelDomain_iff.mp hs₀) j k
  refine mem_of_superset (hU_open.mem_nhds hs₀_mem) ?_
  intro s hs
  rw [mem_logisticAbelDomain_iff]
  intro j
  by_cases hj : j < N
  · exact mem_iInter₂.mp hs.2 j (Finset.mem_range.mpr hj)
  · have hNj : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (not_lt.mp hj)
    have hdist : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using hs.1
    have hdiff_re : (beta * (s - s₀)).re ≤ ‖beta‖ := by
      calc (beta * (s - s₀)).re
        _ ≤ ‖beta * (s - s₀)‖ := Complex.re_le_norm _
        _ = ‖beta‖ * ‖s - s₀‖ := norm_mul _ _
        _ ≤ ‖beta‖ * 1 := mul_le_mul_of_nonneg_left hdist.le (norm_nonneg _)
        _ = ‖beta‖ := mul_one _
    have hN_mul : (beta * s₀).re + ‖beta‖ < (N : ℝ) * beta.re :=
      (div_lt_iff₀ hbeta).mp hN
    have hre_eq : (beta * (s - (j + 1 : ℕ))).re =
        (beta * s₀).re + (beta * (s - s₀)).re - ((j : ℝ) + 1) * beta.re := by
      have halg : beta * (s - ((j + 1 : ℕ) : ℂ)) =
          beta * s₀ + beta * (s - s₀) - ((j : ℝ) + 1 : ℝ) * beta := by
        push_cast
        ring
      rw [halg]
      simp [Complex.sub_re, Complex.add_re]
    have hre_neg : (beta * (s - (j + 1 : ℕ))).re < 0 := by
      rw [hre_eq]
      have h1 : (N : ℝ) * beta.re < ((j : ℝ) + 1) * beta.re :=
        mul_lt_mul_of_pos_right (by linarith) hbeta
      linarith
    exact mem_logisticWeightDomain_of_re_lt_zero hre_neg

private lemma logisticWeight_shift_summable_on_compact {beta : ℂ} (hbeta : 0 < beta.re)
    {S : Set ℂ} (hS_sub : S ⊆ logisticAbelDomain beta) (hS_comp : IsCompact S) :
    ∃ M : ℕ → ℝ, Summable M ∧
      ∀ j, ∀ s ∈ S, ‖logisticWeight beta (s - (j + 1 : ℕ))‖ ≤ M j := by
  obtain ⟨B, hB⟩ := hS_comp.exists_bound_of_continuousOn
    ((continuous_const : Continuous fun _ : ℂ ↦ beta).mul continuous_id).continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt ((B + 1) / beta.re)
  have hcont_j : ∀ j : ℕ, ContinuousOn (fun s : ℂ ↦ logisticWeight beta (s - (j + 1 : ℕ))) S := by
    intro j
    refine (differentiableOn_logisticWeight beta).continuousOn.comp
      (continuous_id.sub continuous_const).continuousOn ?_
    intro s hs
    exact fun k ↦ (mem_logisticAbelDomain_iff.mp (hS_sub hs)) j k
  choose C hC using fun j ↦ hS_comp.exists_bound_of_continuousOn (hcont_j j)
  let M : ℕ → ℝ := fun j ↦
    (if j < N then max (C j) 0 else 0) + 2 * Real.exp B * (Real.exp (-beta.re)) ^ (j + 1)
  have hM_fin : Summable (fun j : ℕ ↦ if j < N then max (C j) 0 else 0) := by
    refine summable_of_ne_finset_zero (s := Finset.range N) ?_
    intro j hj
    have hj' : ¬ j < N := by simpa [Finset.mem_range] using hj
    simp [hj']
  have hr_nonneg : 0 ≤ Real.exp (-beta.re) := (Real.exp_pos _).le
  have hr_lt_one : Real.exp (-beta.re) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hbeta)
  have hM_tail : Summable (fun j : ℕ ↦ 2 * Real.exp B * (Real.exp (-beta.re)) ^ (j + 1)) := by
    have hrewrite : (fun j : ℕ ↦ 2 * Real.exp B * (Real.exp (-beta.re)) ^ (j + 1)) =
        fun j : ℕ ↦ (2 * Real.exp B * Real.exp (-beta.re)) * (Real.exp (-beta.re)) ^ j := by
      ext j; ring
    rw [hrewrite]
    exact (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left _
  refine ⟨M, hM_fin.add hM_tail, ?_⟩
  intro j s hs
  have htail_nonneg : 0 ≤ 2 * Real.exp B * (Real.exp (-beta.re)) ^ (j + 1) := by positivity
  by_cases hj : j < N
  · have hCj : ‖logisticWeight beta (s - (j + 1 : ℕ))‖ ≤ max (C j) 0 :=
      (hC j s hs).trans (le_max_left _ _)
    have hhead : (if j < N then max (C j) 0 else 0) = max (C j) 0 :=
      ite_eq_left_iff.mpr fun h ↦ absurd hj h
    simpa only [M, hhead] using hCj.trans (le_add_of_nonneg_right htail_nonneg)
  · have hhead_zero : (if j < N then max (C j) 0 else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hj
    have hNj : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (not_lt.mp hj)
    have hs_re : (beta * s).re ≤ B := (Complex.re_le_norm (beta * s)).trans (hB s hs)
    have hN_mul : B + 1 < (N : ℝ) * beta.re := (div_lt_iff₀ hbeta).mp hN
    let x : ℝ := (-beta * (s - (j + 1 : ℕ))).re
    have hx_eq : x = ((j : ℝ) + 1) * beta.re - (beta * s).re := by
      have halg : -beta * (s - ((j + 1 : ℕ) : ℂ)) =
          ((j : ℝ) + 1 : ℝ) * beta - beta * s := by push_cast; ring
      change (-beta * (s - ((j + 1 : ℕ) : ℂ))).re = _
      rw [halg]
      simp [Complex.sub_re]
    have hx_ge_one : 1 ≤ x := by
      have h1 : (N : ℝ) * beta.re < ((j : ℝ) + 1) * beta.re :=
        mul_lt_mul_of_pos_right (by linarith) hbeta
      linarith
    have hexp_ge_two : 2 ≤ Real.exp x := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      exact h2.trans (Real.exp_le_exp.mpr hx_ge_one)
    let z : ℂ := Complex.exp (-beta * (s - (j + 1 : ℕ)))
    have hz_norm : ‖z‖ = Real.exp x := Complex.norm_exp _
    have hdenom_lower : Real.exp x / 2 ≤ ‖z + 1‖ := by
      have htri : ‖z‖ ≤ ‖z + 1‖ + 1 := by
        simpa using norm_sub_le (z + 1) 1
      rw [hz_norm] at htri
      linarith
    have hexp_pos : 0 < Real.exp x / 2 := by positivity
    have hweight_le : ‖logisticWeight beta (s - (j + 1 : ℕ))‖ ≤ 2 * Real.exp (-x) := by
      rw [logisticWeight_apply, norm_div, norm_one]
      calc 1 / ‖z + 1‖
        _ ≤ 1 / (Real.exp x / 2) := one_div_le_one_div_of_le hexp_pos hdenom_lower
        _ = 2 * (Real.exp x)⁻¹ := by ring
        _ = 2 * Real.exp (-x) := by rw [Real.exp_neg]
    have hexp_bound : Real.exp (-x) ≤ Real.exp B * (Real.exp (-beta.re)) ^ (j + 1) := by
      have hneg_x : -x ≤ B + (j + 1 : ℕ) * (-beta.re) := by
        push_cast
        linarith
      calc Real.exp (-x)
        _ ≤ Real.exp (B + (j + 1 : ℕ) * (-beta.re)) := Real.exp_le_exp.mpr hneg_x
        _ = Real.exp B * Real.exp ((j + 1 : ℕ) * (-beta.re)) := Real.exp_add _ _
        _ = Real.exp B * (Real.exp (-beta.re)) ^ (j + 1) := by rw [Real.exp_nat_mul]
    have hfinal : ‖logisticWeight beta (s - (j + 1 : ℕ))‖ ≤
        2 * Real.exp B * (Real.exp (-beta.re)) ^ (j + 1) := by
      calc ‖logisticWeight beta (s - (j + 1 : ℕ))‖
        _ ≤ 2 * Real.exp (-x) := hweight_le
        _ ≤ 2 * (Real.exp B * (Real.exp (-beta.re)) ^ (j + 1)) :=
          mul_le_mul_of_nonneg_left hexp_bound (by positivity)
        _ = 2 * Real.exp B * (Real.exp (-beta.re)) ^ (j + 1) := by ring
    simpa only [M, hhead_zero, zero_add] using hfinal

/-- For `0 < beta.re` and any entire function `f`, the finite right-compositions of the logistic
modified Abel family converge locally uniformly on `logisticAbelDomain beta ×ˢ Set.univ` to
`logisticAbel beta f`. -/
theorem logisticAbel_tendstoLocallyUniformlyOn {beta : ℂ} {f : ℂ → ℂ}
    (hbeta : 0 < beta.re) (hf : Differentiable ℂ f) :
    TendstoLocallyUniformlyOn
      (fun n (p : ℂ × ℂ) ↦ omegaCompParam (abelTerm (logisticWeight beta) f) n p.1 p.2)
      (fun p ↦ logisticAbel beta f p.1) atTop (logisticAbelDomain beta ×ˢ Set.univ) := by
  have h := (modifiedAbel_aux hf (isOpen_logisticAbelDomain hbeta)
    (fun j s hs k ↦ (mem_logisticAbelDomain_iff.mp hs) j k)
    (differentiableOn_logisticWeight beta)
    (fun _ hS_sub hS_comp ↦ logisticWeight_shift_summable_on_compact hbeta hS_sub hS_comp)).1
  simpa only [← logisticAbel_apply] using h

/-- For `0 < beta.re` and any entire function `f`, `logisticAbel beta f` is holomorphic on
`logisticAbelDomain beta`. -/
theorem logisticAbel_differentiableOn {beta : ℂ} {f : ℂ → ℂ}
    (hbeta : 0 < beta.re) (hf : Differentiable ℂ f) :
    DifferentiableOn ℂ (logisticAbel beta f) (logisticAbelDomain beta) := by
  rw [logisticAbel_def]
  exact (modifiedAbel_aux hf (isOpen_logisticAbelDomain hbeta)
    (fun j s hs k ↦ (mem_logisticAbelDomain_iff.mp hs) j k)
    (differentiableOn_logisticWeight beta)
    (fun _ hS_sub hS_comp ↦ logisticWeight_shift_summable_on_compact hbeta hS_sub hS_comp)).2.1

/-- Shift form of the logistic modified Abel equation on `logisticAbelDomain beta`. -/
theorem logisticAbel_shift_eq {beta : ℂ} {f : ℂ → ℂ}
    (hbeta : 0 < beta.re) (hf : Differentiable ℂ f)
    {s : ℂ} (hs : s ∈ logisticAbelDomain beta) :
    logisticAbel beta f s =
      f (logisticAbel beta f (s - 1)) / (Complex.exp (-beta * (s - 1)) + 1) := by
  have h := (modifiedAbel_aux hf (isOpen_logisticAbelDomain hbeta)
    (fun j s' hs' k ↦ (mem_logisticAbelDomain_iff.mp hs') j k)
    (differentiableOn_logisticWeight beta)
    (fun _ hS_sub hS_comp ↦ logisticWeight_shift_summable_on_compact hbeta hS_sub hS_comp)).2.2
    s hs
  rw [← logisticAbel_apply, ← logisticAbel_apply, logisticWeight_apply, one_div_mul_eq_div] at h
  exact h

/-- Membership of `s + 1` in `logisticAbelDomain beta` decomposes into `s ∈ logisticAbelDomain beta`
together with avoidance of the unshifted poles `beta * s = (2 * k + 1) * π * I`. -/
theorem add_one_mem_logisticAbelDomain_iff {beta s : ℂ} :
    s + 1 ∈ logisticAbelDomain beta ↔
      s ∈ logisticAbelDomain beta ∧
        ∀ k : ℤ, beta * s ≠ (2 * k + 1) * Real.pi * Complex.I := by
  rw [mem_logisticAbelDomain_iff, mem_logisticAbelDomain_iff]
  constructor
  · intro h
    refine ⟨fun j k ↦ ?_, fun k ↦ ?_⟩
    · have hshift : s - ((j + 1 : ℕ) : ℂ) = s + 1 - ((j + 1 + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [hshift]
      exact h (j + 1) k
    · simpa using h 0 k
  · rintro ⟨hs, h0⟩ j k
    cases j with
    | zero => simpa using h0 k
    | succ j =>
      have hshift : s + 1 - ((j + 1 + 1 : ℕ) : ℂ) = s - ((j + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [hshift]
      exact hs j k

/-- Whenever `s + 1 ∈ logisticAbelDomain beta`, the logistic denominator `exp(-beta * s) + 1` is
nonzero. -/
theorem exp_neg_mul_add_one_ne_zero_of_add_one_mem_logisticAbelDomain {beta s : ℂ}
    (hs : s + 1 ∈ logisticAbelDomain beta) :
    Complex.exp (-beta * s) + 1 ≠ 0 :=
  mem_logisticWeightDomain_iff.mp (add_one_mem_logisticAbelDomain_iff.mp hs).2

/-- Every `s : ℂ` in the closed half-plane `(beta * s).re ≤ 0` belongs to
`logisticAbelDomain beta` when `0 < beta.re`. -/
theorem mem_logisticAbelDomain_of_re_le_zero {beta s : ℂ} (hbeta : 0 < beta.re)
    (hs : (beta * s).re ≤ 0) :
    s ∈ logisticAbelDomain beta := by
  rw [mem_logisticAbelDomain_iff]
  intro j
  apply mem_logisticWeightDomain_of_re_lt_zero
  have halg : beta * (s - ((j + 1 : ℕ) : ℂ)) = beta * s - ((j : ℝ) + 1 : ℝ) * beta := by
    push_cast; ring
  have hj_pos : 0 < ((j : ℝ) + 1) * beta.re := by positivity
  have hre : (beta * (s - ((j + 1 : ℕ) : ℂ))).re = (beta * s).re - ((j : ℝ) + 1) * beta.re := by
    rw [halg]
    simp
  linarith

/-- For `0 < beta.re`, `0 ∈ logisticAbelDomain beta` (witnessing nonemptiness of the domain). -/
theorem zero_mem_logisticAbelDomain {beta : ℂ} (hbeta : 0 < beta.re) :
    (0 : ℂ) ∈ logisticAbelDomain beta :=
  mem_logisticAbelDomain_of_re_le_zero hbeta (by simp)

/-- For `0 < beta.re` and any entire function `f`, `logisticAbel beta f` satisfies the logistic
modified Abel functional equation `F_beta(s + 1) = f(F_beta(s)) / (exp(-beta * s) + 1)` whenever
`s + 1 ∈ logisticAbelDomain beta`. -/
theorem logisticAbel_functional_eq {beta : ℂ} {f : ℂ → ℂ}
    (hbeta : 0 < beta.re) (hf : Differentiable ℂ f)
    {s : ℂ} (hs : s + 1 ∈ logisticAbelDomain beta) :
    logisticAbel beta f (s + 1) =
      f (logisticAbel beta f s) / (Complex.exp (-beta * s) + 1) := by
  simpa [add_sub_cancel_right] using logisticAbel_shift_eq hbeta hf hs

end Papers.arxiv_2108_13519
