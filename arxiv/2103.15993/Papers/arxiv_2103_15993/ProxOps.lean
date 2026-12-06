module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Y. Aravkin, Robert Baraldi,
   Dominique Orban, "A Proximal Quasi-Newton Trust-Region Method for Nonsmooth Regularized
   Optimization", arXiv:2103.15993, https://arxiv.org/abs/2103.15993, DOI:
   https://doi.org/10.1137/21m1409536. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_15993.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact

/-!
# Proximal Operators for Trust-Region Subproblems (Section 5)

Closed-form proximal operators and dual characterizations for trust-region subproblems of the form
$\psi(s; x) = h(x + s) + \chi(s; \Delta \mathbb{B}_p)$ from Section 5 of Aravkin, Baraldi, and
Orban, *A Proximal Quasi-Newton Trust-Region Method for Nonsmooth Regularized Optimization*
(`arXiv:2103.15993`):

- Section 5.1 ($p = \infty$, $h$ separable): coordinate decoupling, 1D convex box-constrained
  proximal formula, separable convex closed form, $\ell_1$ soft-thresholding projection formula,
  and $\ell_0$ finite candidate-set characterization.
- Section 5.2 ($p = 2$, $h(x) = \lambda \|x\|_1$): $\ell_1$-norm conjugate identity, Euclidean
  ball projection optimality, dual box-constrained minimization and primal recovery, and the
  interior and boundary characterizations of the dual optimum via the scalar root equation.

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2103_15993

open Filter Topology Set
open scoped RealInnerProductSpace BigOperators

/-! ### Private EReal and EuclideanSpace helpers -/

private theorem ereal_sum_ne_bot {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr
      ⟨hf a (Finset.mem_insert_self a s),
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))⟩

private theorem ereal_sum_eq_top_of_mem {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) {j : ι} (hj : j ∈ s) (htop : f j = ⊤) :
    (∑ i ∈ s, f i) = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s f hj, htop]
  exact EReal.top_add_of_ne_bot
    (ereal_sum_ne_bot _ _ fun i hi ↦ hf i (Finset.mem_of_mem_erase hi))

private theorem ereal_sum_coe {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private theorem ereal_sum_ne_top {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hbot : ∀ i ∈ s, f i ≠ ⊥) (htop : ∀ i ∈ s, f i ≠ ⊤) : (∑ i ∈ s, f i) ≠ ⊤ := by
  classical
  have h : (∑ i ∈ s, f i) = ((∑ i ∈ s, (f i).toReal : ℝ) : EReal) := by
    rw [ereal_sum_coe]
    exact Finset.sum_congr rfl fun i hi ↦ (EReal.coe_toReal (htop i hi) (hbot i hi)).symm
  rw [h]; exact EReal.coe_ne_top _

private theorem ereal_le_of_add_coe_le {a b : EReal} {c : ℝ}
    (h : a + (c : EReal) ≤ b + (c : EReal)) : a ≤ b := by
  have h1 := add_le_add h (le_refl ((-c : ℝ) : EReal))
  rwa [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero,
    add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] at h1

private theorem euclidean_norm_sq_eq_sum {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private theorem euclidean_inner_eq_sum {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫ = ∑ i : Fin n, u i * v i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

private theorem euclidean_rpow_two_div_eq_sum {n : ℕ} (q s : EuclideanSpace ℝ (Fin n)) (ν : ℝ) :
    ((‖q - s‖ ^ (2 : ℝ) / (2 * ν) : ℝ) : EReal) =
      ∑ i : Fin n, ((‖q i - s i‖ ^ (2 : ℝ) / (2 * ν) : ℝ) : EReal) := by
  rw [← ereal_sum_coe]; congr 1
  rw [Real.rpow_two, euclidean_norm_sq_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]; rfl

public section

/-! ### Balls, projections, and regularizer norms on `EuclideanSpace ℝ (Fin n)` -/

section Carriers

variable {n : ℕ}

/-- The $\ell_\infty$-ball
$\Delta \mathbb{B}_\infty = \{s \in \mathbb{R}^n \mid |s_i| \le \Delta\}$. -/
@[nolint defsWithUnderscore]
def linfBall (Δ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {s | ∀ i, |s i| ≤ Δ}

theorem linfBall_def (Δ : ℝ) :
    linfBall (n := n) Δ = {s : EuclideanSpace ℝ (Fin n) | ∀ i, |s i| ≤ Δ} := by rfl

@[simp]
theorem mem_linfBall_iff {Δ : ℝ} {s : EuclideanSpace ℝ (Fin n)} :
    s ∈ linfBall Δ ↔ ∀ i, |s i| ≤ Δ := by rfl

/-- The Euclidean ball $\Delta \mathbb{B}_2 = \{s \in \mathbb{R}^n \mid \|s\|_2 \le \Delta\}$. -/
@[nolint defsWithUnderscore]
noncomputable def l2Ball (Δ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 Δ

theorem l2Ball_def (Δ : ℝ) :
    l2Ball (n := n) Δ = Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) Δ := by rfl

@[simp]
theorem mem_l2Ball_iff {Δ : ℝ} {s : EuclideanSpace ℝ (Fin n)} : s ∈ l2Ball Δ ↔ ‖s‖ ≤ Δ := by
  rw [l2Ball_def, Metric.mem_closedBall, dist_zero_right]

/-- Scalar projection onto $[a, b]$: $\mathrm{proj}_{[a, b]}(t) = \max(a, \min(b, t))$. -/
@[nolint defsWithUnderscore]
def projIcc (a b t : ℝ) : ℝ := max a (min b t)

theorem projIcc_def (a b t : ℝ) : projIcc a b t = max a (min b t) := by rfl

theorem projIcc_mem_Icc {a b : ℝ} (hab : a ≤ b) (t : ℝ) : projIcc a b t ∈ Set.Icc a b := by
  rw [projIcc_def]
  exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

theorem projIcc_eq_self {a b t : ℝ} (ht : t ∈ Set.Icc a b) : projIcc a b t = t := by
  rw [projIcc_def, min_eq_right ht.2, max_eq_right ht.1]

theorem projIcc_variational_ineq {a b t u : ℝ} (hab : a ≤ b) (hu : u ∈ Set.Icc a b) :
    0 ≤ (projIcc a b t - t) * (u - projIcc a b t) := by
  rw [projIcc_def]
  rcases le_total t a with hta | hat
  · rw [min_eq_right (hta.trans hab), max_eq_left hta]
    exact mul_nonneg (sub_nonneg.mpr hta) (sub_nonneg.mpr hu.1)
  · rcases le_total t b with htb | hbt
    · rw [min_eq_right htb, max_eq_right hat, sub_self, zero_mul]
    · rw [min_eq_left hbt, max_eq_right hab]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hbt) (sub_nonpos.mpr hu.2)

/-- Coordinatewise projection onto the box $[l, u] \subset \mathbb{R}^n$. -/
@[nolint defsWithUnderscore]
def projBox (lo hi v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ projIcc (lo i) (hi i) (v i))

theorem projBox_def (lo hi v : EuclideanSpace ℝ (Fin n)) :
    projBox lo hi v = WithLp.toLp 2 (fun i ↦ projIcc (lo i) (hi i) (v i)) := by rfl

@[simp]
theorem projBox_apply (lo hi v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    projBox lo hi v i = projIcc (lo i) (hi i) (v i) := by rfl

/-- Projection onto the Euclidean ball $\Delta \mathbb{B}_2$. -/
@[nolint defsWithUnderscore]
noncomputable def projL2Ball (Δ : ℝ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if ‖y‖ ≤ Δ then y else (Δ / ‖y‖) • y

theorem projL2Ball_def (Δ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    projL2Ball Δ y = if ‖y‖ ≤ Δ then y else (Δ / ‖y‖) • y := by rfl

/-- The $\ell_1$-norm $\|x\|_1 = \sum_{i=1}^n |x_i|$ on $\mathbb{R}^n$. -/
@[nolint defsWithUnderscore]
def l1Norm (x : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ i : Fin n, |x i|

theorem l1Norm_def (x : EuclideanSpace ℝ (Fin n)) : l1Norm x = ∑ i : Fin n, |x i| := by rfl

/-- The $\ell_0$-cardinality $\|x\|_0 = |\{i \mid x_i \ne 0\}|$ as a real number. -/
@[nolint defsWithUnderscore]
noncomputable def l0Card (x : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact ((Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card : ℝ)

theorem l0Card_def (x : EuclideanSpace ℝ (Fin n)) :
    l0Card x = ∑ i : Fin n, (if x i ≠ 0 then (1 : ℝ) else 0) := by
  classical
  rw [l0Card, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

end Carriers

/-! ### Part 1: Section 5.1 ($p = \infty$, $h$ separable) -/

section LinfSeparable

variable {n : ℕ}

private theorem charIndicator_linfBall_eq_sum (Δ : ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.charIndicator (linfBall Δ) s =
      ∑ i : Fin n, VariationalAnalysis.charIndicator (Set.Icc (-Δ) Δ) (s i) := by
  by_cases hs : s ∈ linfBall Δ
  · rw [VariationalAnalysis.charIndicator_of_mem hs]
    exact (Finset.sum_eq_zero fun i _ ↦
      VariationalAnalysis.charIndicator_of_mem (abs_le.mp (hs i))).symm
  · rw [VariationalAnalysis.charIndicator_of_notMem hs]
    rw [mem_linfBall_iff] at hs; push Not at hs; obtain ⟨j, hj⟩ := hs
    refine (ereal_sum_eq_top_of_mem Finset.univ _ (fun i _ ↦ ?_) (Finset.mem_univ j) ?_).symm
    · by_cases hi : s i ∈ Set.Icc (-Δ) Δ
      · rw [VariationalAnalysis.charIndicator_of_mem hi]; exact EReal.zero_ne_bot
      · rw [VariationalAnalysis.charIndicator_of_notMem hi]; exact top_ne_bot
    · exact VariationalAnalysis.charIndicator_of_notMem (fun h ↦ not_le.mpr hj (abs_le.mpr h))

/-- Coordinate decoupling of $\mathrm{prox}_{\nu \psi}(q)$ for separable $h(y) = \sum_i h_i(y_i)$
and $\psi(s) = h(x + s) + \chi(s; \Delta \mathbb{B}_\infty)$ (Section 5.1). -/
theorem mem_proxMap_separable_linf_iff
    {h_i : Fin n → ℝ → EReal} (h_ne_bot : ∀ i t, h_i i t ≠ ⊥)
    {ν Δ : ℝ} {x q s : EuclideanSpace ℝ (Fin n)} :
    s ∈ proxMap (fun u : EuclideanSpace ℝ (Fin n) ↦
        (∑ i : Fin n, h_i i (x i + u i)) + VariationalAnalysis.charIndicator (linfBall Δ) u) ν q ↔
      ∀ i : Fin n, s i ∈ proxMap (fun t : ℝ ↦
        h_i i (x i + t) + VariationalAnalysis.charIndicator (Set.Icc (-Δ) Δ) t) ν (q i) := by
  let ψ : EuclideanSpace ℝ (Fin n) → EReal := fun u ↦
    (∑ i : Fin n, h_i i (x i + u i)) + VariationalAnalysis.charIndicator (linfBall Δ) u
  let ψi : Fin n → ℝ → EReal := fun i t ↦
    h_i i (x i + t) + VariationalAnalysis.charIndicator (Set.Icc (-Δ) Δ) t
  have hobj_ne_bot : ∀ i t, VariationalAnalysis.highOrderProxObj (ψi i) 2 ν (q i) t ≠ ⊥ := by
    intro i t
    rw [VariationalAnalysis.highOrderProxObj_apply]
    refine EReal.add_ne_bot_iff.mpr ⟨EReal.add_ne_bot_iff.mpr ⟨h_ne_bot i (x i + t), ?_⟩,
      EReal.coe_ne_bot _⟩
    by_cases ht : t ∈ Set.Icc (-Δ) Δ
    · rw [VariationalAnalysis.charIndicator_of_mem ht]; exact EReal.zero_ne_bot
    · rw [VariationalAnalysis.charIndicator_of_notMem ht]; exact top_ne_bot
  have hobj_eq : ∀ u : EuclideanSpace ℝ (Fin n),
      VariationalAnalysis.highOrderProxObj ψ 2 ν q u =
        ∑ i : Fin n, VariationalAnalysis.highOrderProxObj (ψi i) 2 ν (q i) (u i) := by
    intro u
    simp only [VariationalAnalysis.highOrderProxObj_apply, ψ, ψi]
    rw [charIndicator_linfBall_eq_sum, euclidean_rpow_two_div_eq_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  constructor
  · intro hs i
    have htop_s : VariationalAnalysis.highOrderProxObj ψ 2 ν q s ≠ ⊤ := by
      have h1 := (mem_proxMap_iff.mp hs).2.1
      have h2 := (mem_proxMap_iff.mp hs).2.2
      rw [VariationalAnalysis.highOrderProxObj_apply]
      change (∑ i, h_i i (x i + s i)) + VariationalAnalysis.charIndicator (linfBall Δ) s +
        ((‖q - s‖ ^ (2 : ℝ) / (2 * ν) : ℝ) : EReal) ≠ ⊤
      rwa [h2]
    have htop_i : ∀ j, VariationalAnalysis.highOrderProxObj (ψi j) 2 ν (q j) (s j) ≠ ⊤ := by
      intro j htop
      apply htop_s
      rw [hobj_eq]
      exact ereal_sum_eq_top_of_mem Finset.univ _ (fun k _ ↦ hobj_ne_bot k (s k))
        (Finset.mem_univ j) htop
    rw [proxMap_def]
    refine VariationalAnalysis.mem_highOrderProxOp_of_isMinOn
      (hobj_ne_bot i (s i)) (htop_i i) fun t _ ↦ ?_
    change VariationalAnalysis.highOrderProxObj (ψi i) 2 ν (q i) (s i) ≤
      VariationalAnalysis.highOrderProxObj (ψi i) 2 ν (q i) t
    classical
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Function.update (fun j ↦ s j) i t)
    have hs' : s ∈ VariationalAnalysis.highOrderProxOp ψ 2 ν q := by rwa [← proxMap_def]
    have hmin := VariationalAnalysis.isMinOn_highOrderProxObj_of_mem_highOrderProxOp
      hs' (Set.mem_univ u)
    change VariationalAnalysis.highOrderProxObj ψ 2 ν q s ≤
      VariationalAnalysis.highOrderProxObj ψ 2 ν q u at hmin
    rw [hobj_eq, hobj_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hmin
    have hrest : ∑ j ∈ Finset.univ.erase i,
        VariationalAnalysis.highOrderProxObj (ψi j) 2 ν (q j) (u j) =
        ∑ j ∈ Finset.univ.erase i,
          VariationalAnalysis.highOrderProxObj (ψi j) 2 ν (q j) (s j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have huj : u j = s j := by simp [u, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [huj]
    rw [hrest, show u i = t by simp [u]] at hmin
    set R := ∑ j ∈ Finset.univ.erase i, VariationalAnalysis.highOrderProxObj (ψi j) 2 ν (q j) (s j)
    have hR_coe : R = (R.toReal : EReal) :=
      (EReal.coe_toReal (ereal_sum_ne_top _ _ (fun j _ ↦ hobj_ne_bot j (s j))
        (fun j _ ↦ htop_i j)) (ereal_sum_ne_bot _ _ fun j _ ↦ hobj_ne_bot j (s j))).symm
    rw [hR_coe] at hmin
    exact ereal_le_of_add_coe_le hmin
  · intro hs
    rw [proxMap_def]
    have htop_i : ∀ i, VariationalAnalysis.highOrderProxObj (ψi i) 2 ν (q i) (s i) ≠ ⊤ := by
      intro i
      have h1 := (mem_proxMap_iff.mp (hs i)).2.1
      have h2 := (mem_proxMap_iff.mp (hs i)).2.2
      rw [VariationalAnalysis.highOrderProxObj_apply]
      change h_i i (x i + s i) + VariationalAnalysis.charIndicator (Set.Icc (-Δ) Δ) (s i) +
        ((‖q i - s i‖ ^ (2 : ℝ) / (2 * ν) : ℝ) : EReal) ≠ ⊤
      rwa [h2]
    refine VariationalAnalysis.mem_highOrderProxOp_of_isMinOn
      (by change VariationalAnalysis.highOrderProxObj ψ 2 ν q s ≠ ⊥
          rw [hobj_eq]; exact ereal_sum_ne_bot _ _ fun i _ ↦ hobj_ne_bot i (s i))
      (by change VariationalAnalysis.highOrderProxObj ψ 2 ν q s ≠ ⊤
          rw [hobj_eq]; exact ereal_sum_ne_top _ _ (fun i _ ↦ hobj_ne_bot i (s i))
            (fun i _ ↦ htop_i i)) fun u _ ↦ ?_
    change VariationalAnalysis.highOrderProxObj ψ 2 ν q s ≤
      VariationalAnalysis.highOrderProxObj ψ 2 ν q u
    rw [hobj_eq, hobj_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsi' : s i ∈ VariationalAnalysis.highOrderProxOp (ψi i) 2 ν (q i) := by
      have := hs i; rwa [← proxMap_def]
    exact VariationalAnalysis.isMinOn_highOrderProxObj_of_mem_highOrderProxOp
      hsi' (Set.mem_univ (u i))

private theorem convex_ereal_combo {g : ℝ → EReal} (hg_bot : ∀ t, g t ≠ ⊥)
    (hg_conv : Convex ℝ {p : ℝ × ℝ | g p.1 ≤ (p.2 : EReal)})
    {a b α β : ℝ} (ha : g a ≠ ⊤) (hb : g b ≠ ⊤)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    g (α * a + β * b) ≤ ((α * (g a).toReal + β * (g b).toReal : ℝ) : EReal) := by
  have ha' : (a, (g a).toReal) ∈ {p : ℝ × ℝ | g p.1 ≤ (p.2 : EReal)} := by
    simp [EReal.coe_toReal ha (hg_bot a)]
  have hb' : (b, (g b).toReal) ∈ {p : ℝ × ℝ | g p.1 ≤ (p.2 : EReal)} := by
    simp [EReal.coe_toReal hb (hg_bot b)]
  simpa [Prod.smul_mk, smul_eq_mul] using hg_conv ha' hb' hα hβ hαβ

private theorem proxObj_strict_convex_1d {g : ℝ → EReal} (hg_bot : ∀ t, g t ≠ ⊥)
    (hg_conv : Convex ℝ {p : ℝ × ℝ | g p.1 ≤ (p.2 : EReal)})
    {ν x q a b α β : ℝ} (hν : 0 < ν) (hab : a ≠ b)
    (ha : g (x + a) ≠ ⊤) (hb : g (x + b) ≠ ⊤)
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1) :
    g (x + (α * a + β * b)) + (((α * a + β * b - q) ^ 2 / (2 * ν) : ℝ) : EReal) <
      ((α * ((g (x + a)).toReal + (a - q) ^ 2 / (2 * ν)) +
        β * ((g (x + b)).toReal + (b - q) ^ 2 / (2 * ν)) : ℝ) : EReal) := by
  have hg_le : g (x + (α * a + β * b)) ≤
      ((α * (g (x + a)).toReal + β * (g (x + b)).toReal : ℝ) : EReal) := by
    have hxc : x + (α * a + β * b) = α * (x + a) + β * (x + b) := by
      calc x + (α * a + β * b) = (α + β) * x + (α * a + β * b) := by rw [hαβ, one_mul]
        _ = α * (x + a) + β * (x + b) := by ring
    rw [hxc]
    exact convex_ereal_combo hg_bot hg_conv ha hb (le_of_lt hα) (le_of_lt hβ) hαβ
  have hq_lt : (α * a + β * b - q) ^ 2 / (2 * ν) <
      α * ((a - q) ^ 2 / (2 * ν)) + β * ((b - q) ^ 2 / (2 * ν)) := by
    have hdiff : α * (a - q) ^ 2 + β * (b - q) ^ 2 - (α * a + β * b - q) ^ 2 =
        α * β * (a - b) ^ 2 := by
      have h1 : α * a + β * b - q = α * (a - q) + β * (b - q) := by
        calc α * a + β * b - q = α * a + β * b - (α + β) * q := by rw [hαβ, one_mul]
          _ = α * (a - q) + β * (b - q) := by ring
      have h2 : α * (1 - α) = α * β := by nlinarith
      have h3 : β * (1 - β) = α * β := by nlinarith
      rw [h1]; nlinarith
    have hpos : 0 < α * β * (a - b) ^ 2 := by
      have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
      positivity
    calc (α * a + β * b - q) ^ 2 / (2 * ν)
        < (α * (a - q) ^ 2 + β * (b - q) ^ 2) / (2 * ν) :=
          div_lt_div_of_pos_right (by linarith) (by positivity)
      _ = α * ((a - q) ^ 2 / (2 * ν)) + β * ((b - q) ^ 2 / (2 * ν)) := by ring
  calc g (x + (α * a + β * b)) + (((α * a + β * b - q) ^ 2 / (2 * ν) : ℝ) : EReal)
      ≤ ((α * (g (x + a)).toReal + β * (g (x + b)).toReal : ℝ) : EReal) +
          (((α * a + β * b - q) ^ 2 / (2 * ν) : ℝ) : EReal) := add_le_add hg_le le_rfl
    _ < ((α * ((g (x + a)).toReal + (a - q) ^ 2 / (2 * ν)) +
          β * ((g (x + b)).toReal + (b - q) ^ 2 / (2 * ν)) : ℝ) : EReal) := by
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith

private theorem convex_ne_top_of_between {g : ℝ → EReal} (hg_bot : ∀ t, g t ≠ ⊥)
    (hg_conv : Convex ℝ {p : ℝ × ℝ | g p.1 ≤ (p.2 : EReal)})
    {x a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (ha : g (x + a) ≠ ⊤) (hb : g (x + b) ≠ ⊤) : g (x + c) ≠ ⊤ := by
  by_cases h : a = b
  · have hca : c = a := le_antisymm (h ▸ hcb) hac
    rwa [hca]
  · have hden : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (hac.trans hcb) h)
    set α := (b - c) / (b - a)
    set β := (c - a) / (b - a)
    have hαβ : α + β = 1 := by simp only [α, β]; field_simp [ne_of_gt hden]; ring
    have hcomb : x + c = α * (x + a) + β * (x + b) := by
      simp only [α, β]; field_simp [ne_of_gt hden]; ring
    have hle := convex_ereal_combo hg_bot hg_conv ha hb
      (div_nonneg (sub_nonneg.mpr hcb) (le_of_lt hden))
      (div_nonneg (sub_nonneg.mpr hac) (le_of_lt hden)) hαβ
    rw [← hcomb] at hle
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle

private theorem proxObj_lt_of_strict_between {g : ℝ → EReal} (hg_bot : ∀ t, g t ≠ ⊥)
    (hg_conv : Convex ℝ {p : ℝ × ℝ | g p.1 ≤ (p.2 : EReal)})
    {ν x q a c b : ℝ} (hν : 0 < ν) (hac : a < c) (hcb : c < b)
    (ha : g (x + a) ≠ ⊤) (hb : g (x + b) ≠ ⊤)
    (hle : (g (x + a)).toReal + (a - q) ^ 2 / (2 * ν) ≤
      (g (x + b)).toReal + (b - q) ^ 2 / (2 * ν)) :
    g (x + c) + (((c - q) ^ 2 / (2 * ν) : ℝ) : EReal) <
      g (x + b) + (((b - q) ^ 2 / (2 * ν) : ℝ) : EReal) := by
  have hden : 0 < b - a := by linarith
  set α := (b - c) / (b - a)
  set β := (c - a) / (b - a)
  have hα : 0 < α := div_pos (by linarith) hden
  have hβ : 0 < β := div_pos (by linarith) hden
  have hαβ : α + β = 1 := by simp only [α, β]; field_simp [ne_of_gt hden]; ring
  have hcomb : α * a + β * b = c := by simp only [α, β]; field_simp [ne_of_gt hden]; ring
  have hsc := proxObj_strict_convex_1d (q := q) hg_bot hg_conv hν (ne_of_lt (hac.trans hcb))
    ha hb hα hβ hαβ
  rw [hcomb] at hsc
  have hrhs : g (x + b) + (((b - q) ^ 2 / (2 * ν) : ℝ) : EReal) =
      (((g (x + b)).toReal + (b - q) ^ 2 / (2 * ν) : ℝ) : EReal) := by
    rw [EReal.coe_add, EReal.coe_toReal hb (hg_bot (x + b))]
  rw [hrhs]
  have hcomb_le : α * ((g (x + a)).toReal + (a - q) ^ 2 / (2 * ν)) +
      β * ((g (x + b)).toReal + (b - q) ^ 2 / (2 * ν)) ≤
      (g (x + b)).toReal + (b - q) ^ 2 / (2 * ν) := by
    calc α * ((g (x + a)).toReal + (a - q) ^ 2 / (2 * ν)) +
          β * ((g (x + b)).toReal + (b - q) ^ 2 / (2 * ν))
        ≤ α * ((g (x + b)).toReal + (b - q) ^ 2 / (2 * ν)) +
          β * ((g (x + b)).toReal + (b - q) ^ 2 / (2 * ν)) :=
          add_le_add (mul_le_mul_of_nonneg_left hle (le_of_lt hα)) le_rfl
      _ = (α + β) * ((g (x + b)).toReal + (b - q) ^ 2 / (2 * ν)) := by ring
      _ = (g (x + b)).toReal + (b - q) ^ 2 / (2 * ν) := by rw [hαβ, one_mul]
  exact lt_of_lt_of_le hsc (EReal.coe_le_coe_iff.mpr hcomb_le)

/-- 1D convex box-constrained proximal formula (Section 5.1): if $g : \mathbb{R} \to
\overline{\mathbb{R}}$ is proper and convex, $p_{\mathrm{uncon}} \in \mathrm{prox}_{\nu g}(q + x)$,
and $\mathrm{dom}\,g \cap [x - \Delta, x + \Delta] \neq \emptyset$, then
$\mathrm{prox}_{\nu (g(x + \cdot) + \chi(\cdot; [-\Delta, \Delta]))}(q) =
\{\mathrm{proj}_{[-\Delta, \Delta]}(p_{\mathrm{uncon}} - x)\}$. -/
theorem proxMap_convex_Icc_eq {g : ℝ → EReal}
    (hg_proper : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {p : ℝ × ℝ | g p.1 ≤ (p.2 : EReal)})
    {ν Δ x q p_uncon : ℝ} (hν : 0 < ν) (hΔ : 0 ≤ Δ)
    (hfeas : ∃ s ∈ Set.Icc (-Δ) Δ, g (x + s) ≠ ⊤)
    (hp : p_uncon ∈ proxMap g ν (q + x)) :
    proxMap (fun t : ℝ ↦ g (x + t) + VariationalAnalysis.charIndicator (Set.Icc (-Δ) Δ) t) ν q =
      {projIcc (-Δ) Δ (p_uncon - x)} := by
  have hg_bot : ∀ t, g t ≠ ⊥ := hg_proper.1
  set tstar : ℝ := p_uncon - x
  set t0 : ℝ := projIcc (-Δ) Δ tstar
  have ht0_mem : t0 ∈ Set.Icc (-Δ) Δ := projIcc_mem_Icc (by linarith) tstar
  let F : ℝ → EReal := fun t ↦ g (x + t) + (((t - q) ^ 2 / (2 * ν) : ℝ) : EReal)
  let Fc : ℝ → EReal := fun t ↦
    VariationalAnalysis.highOrderProxObj
      (fun u : ℝ ↦ g (x + u) + VariationalAnalysis.charIndicator (Set.Icc (-Δ) Δ) u) 2 ν q t
  have hFc_of_mem : ∀ {t}, t ∈ Set.Icc (-Δ) Δ → Fc t = F t := by
    intro t ht
    simp only [Fc, F, VariationalAnalysis.highOrderProxObj_apply,
      VariationalAnalysis.charIndicator_of_mem ht, add_zero, Real.rpow_two,
      Real.norm_eq_abs, sq_abs]
    congr 3; ring
  have hFc_of_notMem : ∀ {t}, t ∉ Set.Icc (-Δ) Δ → Fc t = ⊤ := by
    intro t ht
    simp only [Fc, VariationalAnalysis.highOrderProxObj_apply,
      VariationalAnalysis.charIndicator_of_notMem ht]
    rw [EReal.add_top_of_ne_bot (hg_bot (x + t)), EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  have hp_min : ∀ t : ℝ, F tstar ≤ F t := by
    intro t
    have hF_eq : ∀ u, F u = VariationalAnalysis.highOrderProxObj g 2 ν (q + x) (x + u) := fun u ↦ by
      simp only [F, VariationalAnalysis.highOrderProxObj_apply, Real.rpow_two, Real.norm_eq_abs,
        sq_abs]
      congr 3; ring
    rw [hF_eq, hF_eq, show x + tstar = p_uncon by simp [tstar]]
    exact VariationalAnalysis.isMinOn_highOrderProxObj_of_mem_highOrderProxOp
      (by rwa [← proxMap_def]) (Set.mem_univ (x + t))
  have hg_tstar_top : g (x + tstar) ≠ ⊤ := by
    rw [show x + tstar = p_uncon by simp [tstar]]
    exact VariationalAnalysis.apply_ne_top_of_mem_highOrderProxOp (by rwa [← proxMap_def])
  have hg_t0_top : g (x + t0) ≠ ⊤ := by
    obtain ⟨s, hs_mem, hs_top⟩ := hfeas
    by_cases hlt : tstar < -Δ
    · have ht0_eq : t0 = -Δ := by
        rw [show t0 = projIcc (-Δ) Δ tstar from rfl, projIcc_def,
          min_eq_right (le_trans (le_of_lt hlt) (by linarith)), max_eq_left (le_of_lt hlt)]
      rw [ht0_eq]
      exact convex_ne_top_of_between hg_bot hg_conv (le_of_lt hlt) hs_mem.1 hg_tstar_top hs_top
    · push Not at hlt
      by_cases hgt : Δ < tstar
      · have ht0_eq : t0 = Δ := by
          rw [show t0 = projIcc (-Δ) Δ tstar from rfl, projIcc_def,
            min_eq_left (le_of_lt hgt), max_eq_right (by linarith : -Δ ≤ Δ)]
        rw [ht0_eq]
        exact convex_ne_top_of_between hg_bot hg_conv hs_mem.2 (le_of_lt hgt) hs_top hg_tstar_top
      · push Not at hgt
        rwa [show t0 = tstar from projIcc_eq_self ⟨hlt, hgt⟩]
  have hF_t0_bot : F t0 ≠ ⊥ := EReal.add_ne_bot_iff.mpr ⟨hg_bot (x + t0), EReal.coe_ne_bot _⟩
  have hF_t0_top : F t0 ≠ ⊤ := by
    rw [show F t0 = (((g (x + t0)).toReal + (t0 - q) ^ 2 / (2 * ν) : ℝ) : EReal) by
      simp [F, EReal.coe_toReal hg_t0_top (hg_bot (x + t0))]]
    exact EReal.coe_ne_top _
  have hstrict : ∀ t : ℝ, t ≠ t0 → Fc t0 < Fc t := by
    intro t ht_ne
    rw [hFc_of_mem ht0_mem]
    by_cases ht_mem : t ∈ Set.Icc (-Δ) Δ
    · rw [hFc_of_mem ht_mem]
      by_cases hg_t_top : g (x + t) = ⊤
      · rw [show F t = ⊤ by simp [F, hg_t_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]]
        exact lt_top_iff_ne_top.mpr hF_t0_top
      · have hF_val : ∀ u, g (x + u) ≠ ⊤ →
            F u = (((g (x + u)).toReal + (u - q) ^ 2 / (2 * ν) : ℝ) : EReal) := fun u hu ↦ by
          simp [F, EReal.coe_toReal hu (hg_bot (x + u))]
        have hle_t : (g (x + tstar)).toReal + (tstar - q) ^ 2 / (2 * ν) ≤
            (g (x + t)).toReal + (t - q) ^ 2 / (2 * ν) := by
          have h := hp_min t
          rwa [hF_val tstar hg_tstar_top, hF_val t hg_t_top, EReal.coe_le_coe_iff] at h
        by_cases hlt : tstar < -Δ
        · have ht0_eq : t0 = -Δ := by
            rw [show t0 = projIcc (-Δ) Δ tstar from rfl, projIcc_def,
              min_eq_right (le_trans (le_of_lt hlt) (by linarith)), max_eq_left (le_of_lt hlt)]
          rw [ht0_eq]
          exact proxObj_lt_of_strict_between hg_bot hg_conv hν hlt
            (lt_of_le_of_ne ht_mem.1 (by rw [← ht0_eq]; exact ht_ne.symm))
            hg_tstar_top hg_t_top hle_t
        · push Not at hlt
          by_cases hgt : Δ < tstar
          · have ht0_eq : t0 = Δ := by
              rw [show t0 = projIcc (-Δ) Δ tstar from rfl, projIcc_def,
                min_eq_left (le_of_lt hgt), max_eq_right (by linarith : -Δ ≤ Δ)]
            have ht_lt : t < Δ := lt_of_le_of_ne ht_mem.2 (by rw [← ht0_eq]; exact ht_ne)
            have hden : 0 < tstar - t := by linarith
            set α := (tstar - Δ) / (tstar - t)
            set β := (Δ - t) / (tstar - t)
            have hα : 0 < α := div_pos (by linarith) hden
            have hβ : 0 < β := div_pos (by linarith) hden
            have hαβ : α + β = 1 := by simp only [α, β]; field_simp [ne_of_gt hden]; ring
            have hsc := proxObj_strict_convex_1d (q := q) hg_bot hg_conv hν
              (by linarith : t ≠ tstar) hg_t_top hg_tstar_top hα hβ hαβ
            rw [show α * t + β * tstar = Δ by simp only [α, β]; field_simp [ne_of_gt hden]; ring]
              at hsc
            rw [ht0_eq, hF_val t hg_t_top]
            have hcomb_le : α * ((g (x + t)).toReal + (t - q) ^ 2 / (2 * ν)) +
                β * ((g (x + tstar)).toReal + (tstar - q) ^ 2 / (2 * ν)) ≤
                (g (x + t)).toReal + (t - q) ^ 2 / (2 * ν) := by
              calc α * ((g (x + t)).toReal + (t - q) ^ 2 / (2 * ν)) +
                    β * ((g (x + tstar)).toReal + (tstar - q) ^ 2 / (2 * ν))
                  ≤ α * ((g (x + t)).toReal + (t - q) ^ 2 / (2 * ν)) +
                    β * ((g (x + t)).toReal + (t - q) ^ 2 / (2 * ν)) :=
                    add_le_add le_rfl (mul_le_mul_of_nonneg_left hle_t (le_of_lt hβ))
                _ = (α + β) * ((g (x + t)).toReal + (t - q) ^ 2 / (2 * ν)) := by ring
                _ = (g (x + t)).toReal + (t - q) ^ 2 / (2 * ν) := by rw [hαβ, one_mul]
            exact lt_of_lt_of_le hsc (EReal.coe_le_coe_iff.mpr hcomb_le)
          · push Not at hgt
            have ht0_eq : t0 = tstar := projIcc_eq_self ⟨hlt, hgt⟩
            have hsc := proxObj_strict_convex_1d (q := q) hg_bot hg_conv hν
              (by rw [← ht0_eq]; exact ht_ne.symm) hg_tstar_top hg_t_top
              (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
            have hlt_mid := lt_of_le_of_lt (hp_min ((1 / 2) * tstar + (1 / 2) * t)) hsc
            rw [hF_val tstar hg_tstar_top, EReal.coe_lt_coe_iff] at hlt_mid
            rw [ht0_eq, hF_val tstar hg_tstar_top, hF_val t hg_t_top, EReal.coe_lt_coe_iff]
            linarith
    · rw [hFc_of_notMem ht_mem]; exact lt_top_iff_ne_top.mpr hF_t0_top
  ext t
  simp only [Set.mem_singleton_iff]
  constructor
  · intro ht
    by_contra hne
    have hmin := VariationalAnalysis.isMinOn_highOrderProxObj_of_mem_highOrderProxOp
      (by rwa [← proxMap_def]) (Set.mem_univ t0)
    exact not_lt_of_ge hmin (hstrict t hne)
  · rintro rfl
    rw [proxMap_def]
    refine VariationalAnalysis.mem_highOrderProxOp_of_isMinOn
      (by change Fc t0 ≠ ⊥; rwa [hFc_of_mem ht0_mem])
      (by change Fc t0 ≠ ⊤; rwa [hFc_of_mem ht0_mem]) fun u _ ↦ ?_
    change Fc t0 ≤ Fc u
    by_cases hu : u = t0
    · rw [hu]
    · exact le_of_lt (hstrict u hu)

/-- Separable convex $\ell_\infty$-trust-region proximal operator closed form (Section 5.1). -/
theorem proxMap_separable_convex_linf_eq
    {h_i : Fin n → ℝ → EReal}
    (h_proper : ∀ i, VariationalAnalysis.IsProperPotential (h_i i))
    (h_conv : ∀ i, Convex ℝ {p : ℝ × ℝ | h_i i p.1 ≤ (p.2 : EReal)})
    {ν Δ : ℝ} (hν : 0 < ν) (hΔ : 0 ≤ Δ)
    {x q p_uncon : EuclideanSpace ℝ (Fin n)}
    (hfeas : ∀ i, ∃ s ∈ Set.Icc (-Δ) Δ, h_i i (x i + s) ≠ ⊤)
    (hp : ∀ i, p_uncon i ∈ proxMap (h_i i) ν (q i + x i)) :
    proxMap (fun u : EuclideanSpace ℝ (Fin n) ↦
        (∑ i : Fin n, h_i i (x i + u i)) + VariationalAnalysis.charIndicator (linfBall Δ) u) ν q =
      {projBox (WithLp.toLp 2 fun _ ↦ -Δ) (WithLp.toLp 2 fun _ ↦ Δ) (p_uncon - x)} := by
  ext s
  rw [mem_proxMap_separable_linf_iff (fun i ↦ (h_proper i).1), Set.mem_singleton_iff]
  constructor
  · intro hs; ext i
    have hi := hs i
    rw [proxMap_convex_Icc_eq (h_proper i) (h_conv i) hν hΔ (hfeas i) (hp i),
      Set.mem_singleton_iff] at hi
    simpa [projBox_apply] using hi
  · rintro rfl i
    rw [proxMap_convex_Icc_eq (h_proper i) (h_conv i) hν hΔ (hfeas i) (hp i),
      Set.mem_singleton_iff]
    simp [projBox_apply]

/-- Piecewise 3-branch soft-thresholding identity (`proxops.tex`, Section 5.1):
the soft-thresholded shifted argument equals
$\mathrm{proj}_{[q - \nu \lambda, q + \nu \lambda]}(-x)$. -/
theorem softThresh_sub_eq_projIcc {lam ν x q : ℝ} (hlam : 0 ≤ lam) (hν : 0 < ν) :
    (if x + q > ν * lam then q - ν * lam
     else if |x + q| ≤ ν * lam then -x
     else q + ν * lam) =
      projIcc (q - ν * lam) (q + ν * lam) (-x) := by
  have hτ : 0 ≤ ν * lam := mul_nonneg (le_of_lt hν) hlam
  rw [projIcc_def]
  split_ifs with h1 h2
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  · rw [abs_le] at h2
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · have h3 : x + q < -(ν * lam) := by
      by_contra hc; push Not at hc h1; exact h2 (abs_le.mpr ⟨hc, h1⟩)
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]

private theorem mem_proxMap_abs_1d {lam ν u : ℝ} (hlam : 0 ≤ lam) (hν : 0 < ν) :
    (if u > ν * lam then u - ν * lam else if |u| ≤ ν * lam then 0 else u + ν * lam) ∈
      proxMap (fun t : ℝ ↦ ((lam * |t| : ℝ) : EReal)) ν u := by
  set tstar : ℝ := if u > ν * lam then u - ν * lam else if |u| ≤ ν * lam then 0 else u + ν * lam
  set sstar : ℝ := (u - tstar) / ν
  have hτ : 0 ≤ ν * lam := mul_nonneg (le_of_lt hν) hlam
  have hs_abs : |sstar| ≤ lam := by
    simp only [sstar, tstar]
    split_ifs with h1 h2
    · rw [show (u - (u - ν * lam)) / ν = lam by field_simp [ne_of_gt hν]; ring, abs_of_nonneg hlam]
    · rw [sub_zero, abs_div, abs_of_pos hν, div_le_iff₀ hν]; linarith
    · rw [show (u - (u + ν * lam)) / ν = -lam by field_simp [ne_of_gt hν]; ring, abs_neg,
        abs_of_nonneg hlam]
  have hs_tight : sstar * tstar = lam * |tstar| := by
    simp only [sstar, tstar]
    split_ifs with h1 h2
    · rw [abs_of_pos (by linarith : 0 < u - ν * lam)]; field_simp [ne_of_gt hν]; ring
    · simp
    · have hneg : u + ν * lam < 0 := by
        by_contra hc; push Not at hc h1; exact h2 (abs_le.mpr ⟨by linarith, h1⟩)
      rw [abs_of_neg hneg]; field_simp [ne_of_gt hν]; ring
  rw [proxMap_def]
  refine VariationalAnalysis.mem_highOrderProxOp_of_isMinOn
    (by rw [VariationalAnalysis.highOrderProxObj_apply, ← EReal.coe_add]; exact EReal.coe_ne_bot _)
    (by rw [VariationalAnalysis.highOrderProxObj_apply, ← EReal.coe_add]; exact EReal.coe_ne_top _)
    fun t _ ↦ ?_
  change VariationalAnalysis.highOrderProxObj (fun t : ℝ ↦ ((lam * |t| : ℝ) : EReal)) 2 ν u tstar ≤
    VariationalAnalysis.highOrderProxObj (fun t : ℝ ↦ ((lam * |t| : ℝ) : EReal)) 2 ν u t
  simp only [VariationalAnalysis.highOrderProxObj_apply, ← EReal.coe_add, EReal.coe_le_coe_iff,
    Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hst : sstar * t ≤ lam * |t| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hs_abs (abs_nonneg t))
  have hquad : (u - t) ^ 2 / (2 * ν) - (u - tstar) ^ 2 / (2 * ν) =
      (t - tstar) ^ 2 / (2 * ν) - (sstar * t - sstar * tstar) := by
    simp only [sstar]; field_simp [ne_of_gt hν]; ring
  have hsq : 0 ≤ (t - tstar) ^ 2 / (2 * ν) := div_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- Closed-form proximal operator for $h(x) = \lambda \|x\|_1$ with $\ell_\infty$ trust region
(Section 5.1). -/
theorem proxMap_l1_linf_eq {lam ν Δ : ℝ} (hlam : 0 ≤ lam) (hν : 0 < ν) (hΔ : 0 ≤ Δ)
    (x q s : EuclideanSpace ℝ (Fin n)) :
    s ∈ proxMap (fun u : EuclideanSpace ℝ (Fin n) ↦
        ((lam * l1Norm (x + u) : ℝ) : EReal) +
          VariationalAnalysis.charIndicator (linfBall Δ) u) ν q ↔
      ∀ i, s i = projIcc (-Δ) Δ (projIcc (q i - ν * lam) (q i + ν * lam) (-x i)) := by
  have hsep : (fun u : EuclideanSpace ℝ (Fin n) ↦
      ((lam * l1Norm (x + u) : ℝ) : EReal) + VariationalAnalysis.charIndicator (linfBall Δ) u) =
      (fun u : EuclideanSpace ℝ (Fin n) ↦
        (∑ i : Fin n, ((lam * |x i + u i| : ℝ) : EReal)) +
          VariationalAnalysis.charIndicator (linfBall Δ) u) := by
    ext u; congr 1; rw [l1Norm_def, Finset.mul_sum, ereal_sum_coe]; rfl
  rw [hsep]
  let p_uncon : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦
    if q i + x i > ν * lam then (q i + x i) - ν * lam
    else if |q i + x i| ≤ ν * lam then 0
    else (q i + x i) + ν * lam
  have hproper : ∀ _i : Fin n,
      VariationalAnalysis.IsProperPotential (fun t : ℝ ↦ ((lam * |t| : ℝ) : EReal)) :=
    fun _ ↦ ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
  have hconv : ∀ _i : Fin n,
      Convex ℝ {p : ℝ × ℝ | ((lam * |p.1| : ℝ) : EReal) ≤ (p.2 : EReal)} := by
    intro _ a ha b hb α β hα hβ _
    simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at ha hb ⊢
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    calc lam * |α * a.1 + β * b.1|
        ≤ lam * (|α * a.1| + |β * b.1|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hlam
      _ = α * (lam * |a.1|) + β * (lam * |b.1|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]; ring
      _ ≤ α * a.2 + β * b.2 :=
          add_le_add (mul_le_mul_of_nonneg_left ha hα) (mul_le_mul_of_nonneg_left hb hβ)
  have hmain := proxMap_separable_convex_linf_eq hproper hconv hν hΔ
    (x := x) (q := q) (p_uncon := p_uncon)
    (fun _ ↦ ⟨0, ⟨by linarith, hΔ⟩, EReal.coe_ne_top _⟩)
    (fun i ↦ mem_proxMap_abs_1d hlam hν)
  rw [hmain, Set.mem_singleton_iff]
  have hcoord : ∀ i, p_uncon i - x i = projIcc (q i - ν * lam) (q i + ν * lam) (-x i) := by
    intro i; rw [← softThresh_sub_eq_projIcc hlam hν]
    simp only [p_uncon, show q i + x i = x i + q i from add_comm _ _]
    split_ifs <;> ring
  constructor
  · rintro rfl i; simp [projBox_apply, hcoord i]
  · intro hs; ext i; simp [projBox_apply, hcoord i, hs i]

/-- 1D existence for the $\ell_0$ box-constrained proximal operator (Section 5.1). -/
theorem proxMap_l0_Icc_nonempty {lam ν Δ x q : ℝ} (hlam : 0 ≤ lam) (hν : 0 < ν) (hΔ : 0 ≤ Δ) :
    (proxMap (fun t : ℝ ↦
        ((if x + t ≠ 0 then lam else 0 : ℝ) : EReal) +
          VariationalAnalysis.charIndicator (Set.Icc (-Δ) Δ) t) ν q).Nonempty := by
  let g0 : ℝ → ℝ := fun t ↦ (if x + t ≠ 0 then lam else 0) + (q - t) ^ 2 / (2 * ν)
  set t1 : ℝ := projIcc (-Δ) Δ q
  have ht1_mem : t1 ∈ Set.Icc (-Δ) Δ := projIcc_mem_Icc (by linarith) q
  have hg0_le_t1 : ∀ t ∈ Set.Icc (-Δ) Δ, x + t ≠ 0 → g0 t1 ≤ g0 t := by
    intro t ht hne
    have hv := projIcc_variational_ineq (a := -Δ) (b := Δ) (t := q) (by linarith) ht
    have hq : (q - t1) ^ 2 ≤ (q - t) ^ 2 := by
      have hident : (q - t) ^ 2 - (q - t1) ^ 2 = (t - t1) ^ 2 + 2 * (t1 - q) * (t - t1) := by ring
      nlinarith [sq_nonneg (t - t1)]
    have h1 : (if x + t1 ≠ 0 then lam else 0) ≤ lam := by split_ifs <;> linarith
    have h2 : (q - t1) ^ 2 / (2 * ν) ≤ (q - t) ^ 2 / (2 * ν) :=
      div_le_div_of_nonneg_right hq (by positivity)
    simp only [g0, ite_eq_left_iff.mpr fun h ↦ absurd hne h]
    linarith
  have hmem_of_min : ∀ c ∈ Set.Icc (-Δ) Δ, (∀ t ∈ Set.Icc (-Δ) Δ, g0 c ≤ g0 t) →
      c ∈ proxMap (fun t : ℝ ↦
        ((if x + t ≠ 0 then lam else 0 : ℝ) : EReal) +
          VariationalAnalysis.charIndicator (Set.Icc (-Δ) Δ) t) ν q := by
    intro c hc hmin
    rw [proxMap_def]
    refine VariationalAnalysis.mem_highOrderProxOp_of_isMinOn
      (by rw [VariationalAnalysis.highOrderProxObj_apply,
        VariationalAnalysis.charIndicator_of_mem hc, add_zero, ← EReal.coe_add]
          exact EReal.coe_ne_bot _)
      (by rw [VariationalAnalysis.highOrderProxObj_apply,
        VariationalAnalysis.charIndicator_of_mem hc, add_zero, ← EReal.coe_add]
          exact EReal.coe_ne_top _)
      fun t _ ↦ ?_
    change VariationalAnalysis.highOrderProxObj
        (fun t : ℝ ↦ ((if x + t ≠ 0 then lam else 0 : ℝ) : EReal) +
          VariationalAnalysis.charIndicator (Set.Icc (-Δ) Δ) t) 2 ν q c ≤
      VariationalAnalysis.highOrderProxObj
        (fun t : ℝ ↦ ((if x + t ≠ 0 then lam else 0 : ℝ) : EReal) +
          VariationalAnalysis.charIndicator (Set.Icc (-Δ) Δ) t) 2 ν q t
    simp only [VariationalAnalysis.highOrderProxObj_apply,
      VariationalAnalysis.charIndicator_of_mem hc, add_zero, Real.rpow_two,
      Real.norm_eq_abs, sq_abs]
    by_cases ht : t ∈ Set.Icc (-Δ) Δ
    · rw [VariationalAnalysis.charIndicator_of_mem ht, add_zero, ← EReal.coe_add,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hmin t ht
    · rw [VariationalAnalysis.charIndicator_of_notMem ht,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  by_cases hneg : -x ∈ Set.Icc (-Δ) Δ
  · rcases le_total (g0 t1) (g0 (-x)) with hle | hle
    · refine ⟨t1, hmem_of_min t1 ht1_mem fun t ht ↦ ?_⟩
      by_cases hxt : x + t = 0
      · rwa [show t = -x by linarith]
      · exact hg0_le_t1 t ht hxt
    · refine ⟨-x, hmem_of_min (-x) hneg fun t ht ↦ ?_⟩
      by_cases hxt : x + t = 0
      · rw [show t = -x by linarith]
      · exact hle.trans (hg0_le_t1 t ht hxt)
  · refine ⟨t1, hmem_of_min t1 ht1_mem fun t ht ↦ hg0_le_t1 t ht fun h0 ↦
      hneg ((show t = -x by linarith) ▸ ht)⟩

/-- Every minimizer of the $\ell_0$ $\ell_\infty$-trust-region proximal operator has each coordinate
in the four-point candidate set $\{-\Delta, \Delta, q_i, -x_i\} \cap [-\Delta, \Delta]$ (and in
fact equals either $\mathrm{proj}_{[-\Delta, \Delta]}(q_i)$ or $-x_i$) (Section 5.1). -/
theorem proxMap_l0_linf_candidates {lam ν Δ : ℝ} (hlam : 0 ≤ lam) (hν : 0 < ν) (hΔ : 0 ≤ Δ)
    (x q : EuclideanSpace ℝ (Fin n)) :
    (proxMap (fun u : EuclideanSpace ℝ (Fin n) ↦
        ((lam * l0Card (x + u) : ℝ) : EReal) +
          VariationalAnalysis.charIndicator (linfBall Δ) u) ν q).Nonempty ∧
    ∀ s ∈ proxMap (fun u : EuclideanSpace ℝ (Fin n) ↦
        ((lam * l0Card (x + u) : ℝ) : EReal) +
          VariationalAnalysis.charIndicator (linfBall Δ) u) ν q,
      ∀ i : Fin n,
        (s i = projIcc (-Δ) Δ (q i) ∨ (s i = -x i ∧ -x i ∈ Set.Icc (-Δ) Δ)) ∧
          s i ∈ ({-Δ, Δ, q i, -x i} : Set ℝ) ∩ Set.Icc (-Δ) Δ := by
  let hi : Fin n → ℝ → EReal := fun _ t ↦ ((if t ≠ 0 then lam else 0 : ℝ) : EReal)
  have hsep : (fun u : EuclideanSpace ℝ (Fin n) ↦
      ((lam * l0Card (x + u) : ℝ) : EReal) + VariationalAnalysis.charIndicator (linfBall Δ) u) =
      (fun u : EuclideanSpace ℝ (Fin n) ↦
        (∑ i : Fin n, hi i (x i + u i)) + VariationalAnalysis.charIndicator (linfBall Δ) u) := by
    ext u; congr 1
    rw [l0Card_def, Finset.mul_sum, ereal_sum_coe]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    change lam * (if x i + u i ≠ 0 then (1 : ℝ) else 0) = if x i + u i ≠ 0 then lam else 0
    split_ifs <;> ring
  rw [hsep]
  constructor
  · choose f hf using fun i : Fin n ↦
      proxMap_l0_Icc_nonempty (x := x i) (q := q i) hlam hν hΔ
    let s0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 f
    refine ⟨s0, ?_⟩
    rw [mem_proxMap_separable_linf_iff (h_i := hi) (fun _ _ ↦ EReal.coe_ne_bot _)]
    exact hf
  · intro s hs i
    rw [mem_proxMap_separable_linf_iff (h_i := hi) (fun _ _ ↦ EReal.coe_ne_bot _)] at hs
    have hi_mem' : s i ∈ VariationalAnalysis.highOrderProxOp
        (fun t : ℝ ↦ hi i (x i + t) + VariationalAnalysis.charIndicator (Set.Icc (-Δ) Δ) t)
        2 ν (q i) := by
      rw [← proxMap_def]; exact hs i
    have hsi_mem : s i ∈ Set.Icc (-Δ) Δ := by
      by_contra hnot
      have htop := VariationalAnalysis.apply_ne_top_of_mem_highOrderProxOp hi_mem'
      rw [VariationalAnalysis.charIndicator_of_notMem hnot,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at htop
      exact htop rfl
    set t1 : ℝ := projIcc (-Δ) Δ (q i)
    have ht1_mem : t1 ∈ Set.Icc (-Δ) Δ := projIcc_mem_Icc (by linarith) (q i)
    have ht1_cand : t1 ∈ ({-Δ, Δ, q i, -x i} : Set ℝ) := by
      simp only [t1, projIcc_def]
      rcases le_total (q i) (-Δ) with h1 | h1
      · rw [min_eq_right (h1.trans (by linarith)), max_eq_left h1]; simp
      · rcases le_total (q i) Δ with h2 | h2
        · rw [min_eq_right h2, max_eq_right h1]; simp
        · rw [min_eq_left h2, max_eq_right (by linarith : -Δ ≤ Δ)]; simp
    have hcase : s i = t1 ∨ (s i = -x i ∧ -x i ∈ Set.Icc (-Δ) Δ) := by
      by_cases hxt : x i + s i = 0
      · exact Or.inr ⟨by linarith, (show s i = -x i by linarith) ▸ hsi_mem⟩
      · left; by_contra hne
        have hmin := VariationalAnalysis.isMinOn_highOrderProxObj_of_mem_highOrderProxOp
          hi_mem' (Set.mem_univ t1)
        change VariationalAnalysis.highOrderProxObj
            (fun t ↦ hi i (x i + t) + VariationalAnalysis.charIndicator (Set.Icc (-Δ) Δ) t)
            2 ν (q i) (s i) ≤
          VariationalAnalysis.highOrderProxObj
            (fun t ↦ hi i (x i + t) + VariationalAnalysis.charIndicator (Set.Icc (-Δ) Δ) t)
            2 ν (q i) t1 at hmin
        simp only [hi, VariationalAnalysis.highOrderProxObj_apply,
          VariationalAnalysis.charIndicator_of_mem hsi_mem,
          VariationalAnalysis.charIndicator_of_mem ht1_mem, add_zero, ← EReal.coe_add,
          EReal.coe_le_coe_iff, Real.rpow_two, Real.norm_eq_abs, sq_abs,
          ite_eq_left_iff.mpr fun h ↦ absurd hxt h] at hmin
        have hv := projIcc_variational_ineq (a := -Δ) (b := Δ) (t := q i) (by linarith) hsi_mem
        have hident : (q i - s i) ^ 2 - (q i - t1) ^ 2 =
            (s i - t1) ^ 2 + 2 * (t1 - q i) * (s i - t1) := by ring
        have hsq_pos : 0 < (s i - t1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
        have hq_lt : (q i - t1) ^ 2 / (2 * ν) < (q i - s i) ^ 2 / (2 * ν) :=
          div_lt_div_of_pos_right (by nlinarith) (by positivity)
        have h1 : (if x i + t1 ≠ 0 then lam else 0) ≤ lam := by split_ifs <;> linarith
        linarith
    refine ⟨hcase, ?_, hsi_mem⟩
    rcases hcase with hEq | ⟨hEq, _⟩
    · rwa [hEq]
    · rw [hEq]; simp

end LinfSeparable

/-! ### Part 2: Section 5.2 ($p = 2$, $h(x) = \lambda \|x\|_1$) -/

section L2L1Dual

variable {n : ℕ}

/-- Upper bound $\langle w, v \rangle \le \lambda \|v\|_1$ for $w \in \lambda \mathbb{B}_\infty$. -/
theorem inner_le_mul_l1Norm {lam : ℝ} {w v : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ linfBall lam) : ⟪w, v⟫ ≤ lam * l1Norm v := by
  rw [euclidean_inner_eq_sum, l1Norm_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc w i * v i ≤ |w i * v i| := le_abs_self _
    _ = |w i| * |v i| := abs_mul _ _
    _ ≤ lam * |v i| := mul_le_mul_of_nonneg_right (hw i) (abs_nonneg _)

/-- Conjugate identity $\lambda \|x + s\|_1 = \sup_{w \in \lambda \mathbb{B}_\infty}
\langle w, x + s \rangle$ (Section 5.2). -/
theorem l1Norm_eq_sSup_linfBall {lam : ℝ} (hlam : 0 ≤ lam) (x s : EuclideanSpace ℝ (Fin n)) :
    lam * l1Norm (x + s) =
      sSup ((fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪w, x + s⟫) '' linfBall lam) := by
  let w0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦
    if 0 ≤ (x + s) i then lam else -lam
  have hw0_mem : w0 ∈ linfBall lam := fun i ↦ by
    change |if 0 ≤ (x + s) i then lam else -lam| ≤ lam
    split_ifs <;> simp [abs_of_nonneg hlam]
  have hw0_val : ⟪w0, x + s⟫ = lam * l1Norm (x + s) := by
    rw [euclidean_inner_eq_sum, l1Norm_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (if 0 ≤ (x + s) i then lam else -lam) * (x + s) i = lam * |(x + s) i|
    split_ifs with h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  symm
  refine IsGreatest.csSup_eq ⟨⟨w0, hw0_mem, hw0_val⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact inner_le_mul_l1Norm hw

theorem projL2Ball_mem {Δ : ℝ} (hΔ : 0 ≤ Δ) (y : EuclideanSpace ℝ (Fin n)) :
    projL2Ball Δ y ∈ l2Ball Δ := by
  rw [mem_l2Ball_iff, projL2Ball_def]
  split_ifs with h
  · exact h
  · have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt hΔ (lt_of_not_ge h)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hΔ (le_of_lt hy_pos)),
      div_mul_cancel₀ Δ (ne_of_gt hy_pos)]

theorem projL2Ball_eq_smul_of_ge {Δ : ℝ} (hΔ : 0 < Δ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : Δ ≤ ‖y‖) : projL2Ball Δ y = (Δ / ‖y‖) • y := by
  rw [projL2Ball_def]
  split_ifs with h
  · rw [le_antisymm h hy, div_self (ne_of_gt hΔ), one_smul]
  · rfl

theorem norm_projL2Ball_sub {Δ : ℝ} (hΔ : 0 ≤ Δ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖projL2Ball Δ y - y‖ = max (‖y‖ - Δ) 0 := by
  rw [projL2Ball_def]
  split_ifs with h
  · rw [sub_self, norm_zero, max_eq_right (sub_nonpos.mpr h)]
  · have hlt : Δ < ‖y‖ := lt_of_not_ge h
    have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt hΔ hlt
    have hcoeff : Δ / ‖y‖ - 1 ≤ 0 := sub_nonpos.mpr ((div_le_one hy_pos).mpr (le_of_lt hlt))
    rw [show (Δ / ‖y‖) • y - y = (Δ / ‖y‖ - 1) • y by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_nonpos hcoeff, neg_sub, sub_mul, one_mul,
      div_mul_cancel₀ Δ (ne_of_gt hy_pos), max_eq_left (sub_nonneg.mpr (le_of_lt hlt))]

theorem projL2Ball_variational_ineq {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (y : EuclideanSpace ℝ (Fin n)) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ l2Ball Δ) :
    0 ≤ ⟪projL2Ball Δ y - y, u - projL2Ball Δ y⟫ := by
  rw [mem_l2Ball_iff] at hu; rw [projL2Ball_def]
  split_ifs with h
  · rw [sub_self, inner_zero_left]
  · have hlt : Δ < ‖y‖ := lt_of_not_ge h
    have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt hΔ hlt
    rw [show (Δ / ‖y‖) • y - y = (-(1 - Δ / ‖y‖)) • y by rw [neg_sub, sub_smul, one_smul],
      inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hcoeff : 0 < 1 - Δ / ‖y‖ := sub_pos.mpr ((div_lt_one hy_pos).mpr hlt)
    have hcs : ⟪y, u⟫ ≤ Δ * ‖y‖ := by
      calc ⟪y, u⟫ ≤ ‖y‖ * ‖u‖ := real_inner_le_norm y u
        _ ≤ ‖y‖ * Δ := mul_le_mul_of_nonneg_left hu (norm_nonneg y)
        _ = Δ * ‖y‖ := mul_comm _ _
    have hsq : Δ / ‖y‖ * ‖y‖ ^ 2 = Δ * ‖y‖ := by field_simp [ne_of_gt hy_pos]
    simp only [conj_trivial]; nlinarith

/-- Optimality, uniqueness, and minimum value of the Euclidean ball projection `projL2Ball Δ y`
(`eq:uw`, Section 5.2). -/
theorem projL2Ball_isMinOn {Δ ν : ℝ} (hΔ : 0 ≤ Δ) (hν : 0 < ν)
    (y : EuclideanSpace ℝ (Fin n)) :
    projL2Ball Δ y ∈ l2Ball Δ ∧
    IsMinOn (fun s : EuclideanSpace ℝ (Fin n) ↦ (2 * ν)⁻¹ * ‖s - y‖ ^ 2) (l2Ball Δ)
      (projL2Ball Δ y) ∧
    (∀ u ∈ l2Ball Δ, u ≠ projL2Ball Δ y →
      (2 * ν)⁻¹ * ‖projL2Ball Δ y - y‖ ^ 2 < (2 * ν)⁻¹ * ‖u - y‖ ^ 2) ∧
    (2 * ν)⁻¹ * ‖projL2Ball Δ y - y‖ ^ 2 = (2 * ν)⁻¹ * (max (‖y‖ - Δ) 0) ^ 2 := by
  have hdiff : ∀ u, ‖u - y‖ ^ 2 =
      ‖u - projL2Ball Δ y‖ ^ 2 + 2 * ⟪projL2Ball Δ y - y, u - projL2Ball Δ y⟫ +
        ‖projL2Ball Δ y - y‖ ^ 2 := fun u ↦ by
    rw [show u - y = (u - projL2Ball Δ y) + (projL2Ball Δ y - y) by abel,
      norm_add_sq_real, real_inner_comm]
  refine ⟨projL2Ball_mem hΔ y, fun u hu ↦ ?_, fun u hu hne ↦ ?_, by rw [norm_projL2Ball_sub hΔ y]⟩
  · have hv := projL2Ball_variational_ineq hΔ y hu
    exact mul_le_mul_of_nonneg_left
      (by rw [hdiff u]; nlinarith [sq_nonneg ‖u - projL2Ball Δ y‖]) (by positivity)
  · have hv := projL2Ball_variational_ineq hΔ y hu
    have hpos : 0 < ‖u - projL2Ball Δ y‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    exact mul_lt_mul_of_pos_left (by rw [hdiff u]; nlinarith) (by positivity)

private theorem continuous_projL2Ball {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Continuous (projL2Ball (n := n) Δ) := by
  by_cases hΔ0 : Δ = 0
  · subst hΔ0
    have hconst : projL2Ball (n := n) 0 = fun _ ↦ 0 := by
      ext y i; rw [projL2Ball_def]; split_ifs with h
      · rw [norm_eq_zero.mp (le_antisymm h (norm_nonneg y))]
      · simp
    rw [hconst]; exact continuous_const
  · have hΔ_pos : 0 < Δ := lt_of_le_of_ne hΔ (Ne.symm hΔ0)
    have hrew : projL2Ball (n := n) Δ = fun y ↦ (Δ / max Δ ‖y‖) • y := by
      ext y; rw [projL2Ball_def]; split_ifs with h
      · rw [max_eq_left h, div_self (ne_of_gt hΔ_pos), one_smul]
      · rw [max_eq_right (le_of_not_ge h)]
    rw [hrew]
    refine Continuous.smul
      (Continuous.div continuous_const (continuous_const.max continuous_norm) fun y ↦
        ne_of_gt (lt_of_lt_of_le hΔ_pos (le_max_left Δ ‖y‖))) continuous_id

/-- Lower endpoint $q - \nu \lambda \mathbf{1}$ of the dual box (`eq:hardprox_dual`). -/
@[nolint defsWithUnderscore]
def dualBoxLo (q : EuclideanSpace ℝ (Fin n)) (ν lam : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ q i - ν * lam)

theorem dualBoxLo_def (q : EuclideanSpace ℝ (Fin n)) (ν lam : ℝ) :
    dualBoxLo q ν lam = WithLp.toLp 2 (fun i ↦ q i - ν * lam) := by rfl

@[simp]
theorem dualBoxLo_apply (q : EuclideanSpace ℝ (Fin n)) (ν lam : ℝ) (i : Fin n) :
    dualBoxLo q ν lam i = q i - ν * lam := by rfl

/-- Upper endpoint $q + \nu \lambda \mathbf{1}$ of the dual box (`eq:hardprox_dual`). -/
@[nolint defsWithUnderscore]
def dualBoxHi (q : EuclideanSpace ℝ (Fin n)) (ν lam : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ q i + ν * lam)

theorem dualBoxHi_def (q : EuclideanSpace ℝ (Fin n)) (ν lam : ℝ) :
    dualBoxHi q ν lam = WithLp.toLp 2 (fun i ↦ q i + ν * lam) := by rfl

@[simp]
theorem dualBoxHi_apply (q : EuclideanSpace ℝ (Fin n)) (ν lam : ℝ) (i : Fin n) :
    dualBoxHi q ν lam i = q i + ν * lam := by rfl

/-- The dual box $[q - \nu \lambda \mathbf{1}, q + \nu \lambda \mathbf{1}]$ (`eq:hardprox_dual`). -/
@[nolint defsWithUnderscore]
def dualBox (q : EuclideanSpace ℝ (Fin n)) (ν lam : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ i, q i - ν * lam ≤ y i ∧ y i ≤ q i + ν * lam}

theorem dualBox_def (q : EuclideanSpace ℝ (Fin n)) (ν lam : ℝ) :
    dualBox q ν lam = {y | ∀ i, q i - ν * lam ≤ y i ∧ y i ≤ q i + ν * lam} := by rfl

@[simp]
theorem mem_dualBox_iff {q y : EuclideanSpace ℝ (Fin n)} {ν lam : ℝ} :
    y ∈ dualBox q ν lam ↔ ∀ i, q i - ν * lam ≤ y i ∧ y i ≤ q i + ν * lam := by rfl

/-- The dual objective $\frac{1}{2}\nu^{-1}(\|y + x\|^2 - \mathrm{dist}(y; \Delta \mathbb{B}_2)^2)$
(`eq:hardprox_dual`). -/
@[nolint defsWithUnderscore]
noncomputable def dualObj (x : EuclideanSpace ℝ (Fin n)) (ν Δ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * ν)⁻¹ * (‖y + x‖ ^ 2 - (max (‖y‖ - Δ) 0) ^ 2)

theorem dualObj_def (x : EuclideanSpace ℝ (Fin n)) (ν Δ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    dualObj x ν Δ y = (2 * ν)⁻¹ * (‖y + x‖ ^ 2 - (max (‖y‖ - Δ) 0) ^ 2) := by rfl

theorem continuous_dualObj (x : EuclideanSpace ℝ (Fin n)) (ν Δ : ℝ) :
    Continuous (dualObj x ν Δ) := by
  have h : dualObj x ν Δ = fun y ↦ (2 * ν)⁻¹ * (‖y + x‖ ^ 2 - (max (‖y‖ - Δ) 0) ^ 2) := by
    ext y; exact dualObj_def x ν Δ y
  rw [h]
  exact continuous_const.mul
    (((continuous_id.add continuous_const).norm.pow 2).sub
      (((continuous_norm.sub continuous_const).max continuous_const).pow 2))

theorem isCompact_dualBox (q : EuclideanSpace ℝ (Fin n)) (ν lam : ℝ) :
    IsCompact (dualBox q ν lam) := by
  have hclosed : IsClosed (dualBox q ν lam) := by
    have h : dualBox q ν lam =
        ⋂ i : Fin n,
          {y : EuclideanSpace ℝ (Fin n) | q i - ν * lam ≤ y i ∧ y i ≤ q i + ν * lam} := by
      ext y; simp [mem_dualBox_iff]
    rw [h]
    refine isClosed_iInter fun i ↦ ?_
    have hc : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) :=
      (EuclideanSpace.proj i).continuous
    exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  have hsub : dualBox q ν lam ⊆ Metric.closedBall q (Real.sqrt (n : ℝ) * |ν * lam|) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖y - q‖ ^ 2 ≤ (Real.sqrt (n : ℝ) * |ν * lam|) ^ 2 := by
      rw [euclidean_norm_sq_eq_sum, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), sq_abs]
      calc ∑ i : Fin n, ((y - q) i) ^ 2
          ≤ ∑ _i : Fin n, (ν * lam) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hi := hy i
            have habs : |y i - q i| ≤ |ν * lam| := by
              rw [abs_of_nonneg (by linarith : 0 ≤ ν * lam)]
              exact abs_le.mpr ⟨by linarith, by linarith⟩
            rw [show ((y - q) i) ^ 2 = |y i - q i| ^ 2 by rw [sq_abs]; rfl, ← sq_abs (ν * lam)]
            exact sq_le_sq.mpr (by simpa [abs_abs] using habs)
        _ = (n : ℝ) * (ν * lam) ^ 2 := by simp
    nlinarith [norm_nonneg (y - q), mul_nonneg (Real.sqrt_nonneg (n : ℝ)) (abs_nonneg (ν * lam))]
  exact (isCompact_closedBall q (Real.sqrt (n : ℝ) * |ν * lam|)).of_isClosed_subset hclosed hsub

theorem exists_isMinOn_dualObj (x q : EuclideanSpace ℝ (Fin n)) {ν lam : ℝ} (Δ : ℝ)
    (hν : 0 < ν) (hlam : 0 ≤ lam) :
    ∃ y ∈ dualBox q ν lam, IsMinOn (dualObj x ν Δ) (dualBox q ν lam) y :=
  (isCompact_dualBox q ν lam).exists_isMinOn
    ⟨q, fun _ ↦ ⟨by linarith [mul_nonneg (le_of_lt hν) hlam],
      by linarith [mul_nonneg (le_of_lt hν) hlam]⟩⟩
    (continuous_dualObj x ν Δ).continuousOn

private theorem dualObj_sub_ge {x y y0 : EuclideanSpace ℝ (Fin n)} {ν Δ : ℝ}
    (hν : 0 < ν) (hΔ : 0 ≤ Δ) :
    ν⁻¹ * ⟪x + projL2Ball Δ y0, y - y0⟫ ≤ dualObj x ν Δ y - dualObj x ν Δ y0 := by
  set s0 := projL2Ball Δ y0
  have hmin_y := (projL2Ball_isMinOn hΔ hν y).2.1 (projL2Ball_mem hΔ y0)
  have hdist_le : (max (‖y‖ - Δ) 0) ^ 2 ≤ ‖y - s0‖ ^ 2 := by
    rw [← norm_projL2Ball_sub hΔ y, norm_sub_rev y s0]
    exact le_of_mul_le_mul_left hmin_y (by positivity : (0 : ℝ) < (2 * ν)⁻¹)
  have hdist_y0 : (max (‖y0‖ - Δ) 0) ^ 2 = ‖y0 - s0‖ ^ 2 := by
    rw [← norm_projL2Ball_sub hΔ y0, norm_sub_rev]
  have hident : (‖y + x‖ ^ 2 - ‖y - s0‖ ^ 2) - (‖y0 + x‖ ^ 2 - ‖y0 - s0‖ ^ 2) =
      2 * ⟪x + s0, y - y0⟫ := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_add_sq_real, norm_sub_sq_real,
      inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_comm x y, real_inner_comm x y0, real_inner_comm s0 y, real_inner_comm s0 y0]
    ring
  rw [dualObj_def, dualObj_def, hdist_y0,
    ← show (2 * ν)⁻¹ * (2 * ⟪x + s0, y - y0⟫) = ν⁻¹ * ⟪x + s0, y - y0⟫ by
      field_simp [ne_of_gt hν], ← hident]
  have h2ν : 0 < (2 * ν)⁻¹ := by positivity
  nlinarith

private theorem isMinOn_dualObj_iff_variational {x q y0 : EuclideanSpace ℝ (Fin n)}
    {ν lam Δ : ℝ} (hν : 0 < ν) (hΔ : 0 ≤ Δ) (hy0 : y0 ∈ dualBox q ν lam) :
    IsMinOn (dualObj x ν Δ) (dualBox q ν lam) y0 ↔
      ∀ y ∈ dualBox q ν lam, 0 ≤ ⟪x + projL2Ball Δ y0, y - y0⟫ := by
  constructor
  · intro hmin y hy
    have hineq : ∀ k : ℕ,
        0 ≤ ⟪x + projL2Ball Δ (y0 + ((k + 1 : ℝ)⁻¹) • (y - y0)), y - y0⟫ := by
      intro k
      set t : ℝ := ((k + 1 : ℝ))⁻¹
      have ht_pos : 0 < t := by positivity
      have ht_le : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      set yt := y0 + t • (y - y0)
      have hyt_mem : yt ∈ dualBox q ν lam := fun i ↦ by
        have h1 := hy0 i; have h2 := hy i
        change q i - ν * lam ≤ y0 i + t * (y i - y0 i) ∧ y0 i + t * (y i - y0 i) ≤ q i + ν * lam
        constructor <;> nlinarith
      have hmin_t : 0 ≤ dualObj x ν Δ yt - dualObj x ν Δ y0 := sub_nonneg.mpr (hmin hyt_mem)
      have hswap := dualObj_sub_ge (x := x) (y := y0) (y0 := yt) hν hΔ
      rw [show y0 - yt = (-t) • (y - y0) by simp only [yt, neg_smul]; abel, inner_smul_right]
        at hswap
      exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (ν⁻¹ * t) * ⟪x + projL2Ball Δ yt, y - y0⟫)
        (by positivity)
    have htend : Tendsto (fun k : ℕ ↦
        ⟪x + projL2Ball Δ (y0 + ((k + 1 : ℝ)⁻¹) • (y - y0)), y - y0⟫)
        atTop (𝓝 ⟪x + projL2Ball Δ y0, y - y0⟫) := by
      have ht0 : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hsm : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ))⁻¹ • (y - y0)) atTop
          (𝓝 ((0 : ℝ) • (y - y0))) := ht0.smul tendsto_const_nhds
      have hy_tend : Tendsto (fun k : ℕ ↦ y0 + ((k + 1 : ℝ)⁻¹) • (y - y0)) atTop (𝓝 y0) := by
        simpa using (tendsto_const_nhds (x := y0)).add hsm
      have hp_tend := ((continuous_projL2Ball hΔ).tendsto y0).comp hy_tend
      exact ((tendsto_const_nhds (x := x)).add hp_tend).inner tendsto_const_nhds
    exact ge_of_tendsto htend (Eventually.of_forall hineq)
  · intro hvi y hy
    change dualObj x ν Δ y0 ≤ dualObj x ν Δ y
    have hge := dualObj_sub_ge (x := x) (y := y) (y0 := y0) hν hΔ
    have hnn := mul_nonneg (inv_nonneg.mpr (le_of_lt hν)) (hvi y hy)
    linarith

private theorem variational_dualBox_iff_inner_eq {x q y0 : EuclideanSpace ℝ (Fin n)}
    {ν lam Δ : ℝ} (hν : 0 < ν) (hy0 : y0 ∈ dualBox q ν lam) :
    (∀ y ∈ dualBox q ν lam, 0 ≤ ⟪x + projL2Ball Δ y0, y - y0⟫) ↔
      ⟪ν⁻¹ • (q - y0), x + projL2Ball Δ y0⟫ = lam * l1Norm (x + projL2Ball Δ y0) := by
  set s := projL2Ball Δ y0
  set w0 := ν⁻¹ • (q - y0)
  have hw_of_box : ∀ {z}, z ∈ dualBox q ν lam → ν⁻¹ • (q - z) ∈ linfBall lam := by
    intro z hz i
    have hi := hz i
    change |ν⁻¹ * (q i - z i)| ≤ lam
    rw [abs_mul, abs_of_pos (inv_pos.mpr hν), inv_mul_le_iff₀ hν, abs_le]
    constructor <;> linarith
  constructor
  · intro hvi
    have hcoord : ∀ (i : Fin n) (val : ℝ),
        q i - ν * lam ≤ val → val ≤ q i + ν * lam → 0 ≤ (x + s) i * (val - y0 i) := by
      classical
      intro i val hlo hhi
      let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Function.update (fun j ↦ y0 j) i val)
      have hy_mem : y ∈ dualBox q ν lam := fun j ↦ by
        by_cases hji : j = i
        · subst hji; rw [show y j = val by simp [y]]; exact ⟨hlo, hhi⟩
        · rw [show y j = y0 j by simp [y, Function.update_of_ne hji]]; exact hy0 j
      have h0 := hvi y hy_mem
      rw [euclidean_inner_eq_sum] at h0
      have hsum : ∑ j : Fin n, (x + s) j * (y - y0) j = (x + s) i * (val - y0 i) := by
        rw [Finset.sum_eq_single i]
        · simp [y]
        · intro j _ hji
          change (x + s) j * (y j - y0 j) = 0
          rw [show y j = y0 j by simp [y, Function.update_of_ne hji], sub_self, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rwa [hsum] at h0
    refine le_antisymm (inner_le_mul_l1Norm (hw_of_box hy0)) ?_
    rw [euclidean_inner_eq_sum, l1Norm_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := hy0 i
    rcases lt_trichotomy ((x + s) i) 0 with hlt | heq | hgt
    · have h0 := hcoord i (q i + ν * lam) (by linarith) le_rfl
      have hy0_eq : y0 i = q i + ν * lam := by nlinarith
      change lam * |(x + s) i| ≤ (ν⁻¹ * (q i - y0 i)) * (x + s) i
      rw [hy0_eq, abs_of_neg hlt,
        show ν⁻¹ * (q i - (q i + ν * lam)) = -lam by field_simp [ne_of_gt hν]; ring]
      linarith
    · rw [heq, abs_zero, mul_zero, mul_zero]
    · have h0 := hcoord i (q i - ν * lam) le_rfl (by linarith)
      have hy0_eq : y0 i = q i - ν * lam := by nlinarith
      change lam * |(x + s) i| ≤ (ν⁻¹ * (q i - y0 i)) * (x + s) i
      rw [hy0_eq, abs_of_pos hgt,
        show ν⁻¹ * (q i - (q i - ν * lam)) = lam by field_simp [ne_of_gt hν]; ring]
  · intro heq y hy
    have hdiff : y - y0 = ν • (w0 - ν⁻¹ • (q - y)) := by
      simp only [w0, ← smul_sub, smul_smul, mul_inv_cancel₀ (ne_of_gt hν), one_smul]; abel
    rw [hdiff, inner_smul_right, real_inner_comm (w0 - ν⁻¹ • (q - y)) (x + s), inner_sub_left, heq]
    exact mul_nonneg (le_of_lt hν) (sub_nonneg.mpr (inner_le_mul_l1Norm (hw_of_box hy)))

/-- Strong duality and primal recovery for $h(x) = \lambda \|x\|_1$ with Euclidean ball trust
region (`eq:hardprox_dual`, Section 5.2): for $y^+ \in [q - \nu\lambda\mathbf{1},
q + \nu\lambda\mathbf{1}]$, $y^+$ minimizes the dual objective on the dual box if and only if
$s = \mathrm{proj}_{\Delta\mathbb{B}_2}(y^+)$ is the unique element of the proximal mapping and
$w^+ = \nu^{-1}(q - y^+) \in \lambda\mathbb{B}_\infty$ attains
$\langle w^+, x + s \rangle = \lambda \|x + s\|_1$. -/
theorem proxMap_l1_l2_of_dual_opt {lam ν Δ : ℝ} (hν : 0 < ν) (hΔ : 0 ≤ Δ)
    {x q y0 : EuclideanSpace ℝ (Fin n)} (hy0 : y0 ∈ dualBox q ν lam) :
    IsMinOn (dualObj x ν Δ) (dualBox q ν lam) y0 ↔
      proxMap (fun s : EuclideanSpace ℝ (Fin n) ↦
          ((lam * l1Norm (x + s) : ℝ) : EReal) +
            VariationalAnalysis.charIndicator (l2Ball Δ) s) ν q = {projL2Ball Δ y0} ∧
        ν⁻¹ • (q - y0) ∈ linfBall lam ∧
        ⟪ν⁻¹ • (q - y0), x + projL2Ball Δ y0⟫ = lam * l1Norm (x + projL2Ball Δ y0) := by
  set s := projL2Ball Δ y0
  set w0 := ν⁻¹ • (q - y0)
  have hw0_mem : w0 ∈ linfBall lam := fun i ↦ by
    have hi := hy0 i
    change |ν⁻¹ * (q i - y0 i)| ≤ lam
    rw [abs_mul, abs_of_pos (inv_pos.mpr hν), inv_mul_le_iff₀ hν, abs_le]
    constructor <;> linarith
  rw [isMinOn_dualObj_iff_variational hν hΔ hy0, variational_dualBox_iff_inner_eq hν hy0]
  refine ⟨fun htight ↦ ⟨?_, hw0_mem, htight⟩, fun h ↦ h.2.2⟩
  have hs_mem : s ∈ l2Ball Δ := projL2Ball_mem hΔ y0
  have hy0_eq : y0 = q - ν • w0 := by
    simp only [w0, smul_smul, mul_inv_cancel₀ (ne_of_gt hν), one_smul]; abel
  let ψ : EuclideanSpace ℝ (Fin n) → EReal := fun v ↦
    ((lam * l1Norm (x + v) : ℝ) : EReal) + VariationalAnalysis.charIndicator (l2Ball Δ) v
  have hstrict : ∀ u, u ≠ s →
      VariationalAnalysis.highOrderProxObj ψ 2 ν q s <
        VariationalAnalysis.highOrderProxObj ψ 2 ν q u := by
    intro u hu_ne
    simp only [ψ, VariationalAnalysis.highOrderProxObj_apply,
      VariationalAnalysis.charIndicator_of_mem hs_mem, add_zero]
    by_cases hu : u ∈ l2Ball Δ
    · rw [VariationalAnalysis.charIndicator_of_mem hu, add_zero, ← EReal.coe_add,
        ← EReal.coe_add, EReal.coe_lt_coe_iff, Real.rpow_two, Real.rpow_two]
      have hvi := projL2Ball_variational_ineq hΔ y0 hu
      rw [show s - y0 = (s - q) + ν • w0 by rw [hy0_eq]; abel,
        inner_add_left, inner_smul_left, conj_trivial] at hvi
      have hvi' : 0 ≤ ν⁻¹ * ⟪s - q, u - s⟫ + ⟪w0, u - s⟫ := by
        have h := mul_nonneg (inv_nonneg.mpr (le_of_lt hν)) hvi
        rwa [mul_add, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hν), one_mul] at h
      have hnorm_diff : ‖q - u‖ ^ 2 / (2 * ν) - ‖q - s‖ ^ 2 / (2 * ν) =
          ‖u - s‖ ^ 2 / (2 * ν) + ν⁻¹ * ⟪s - q, u - s⟫ := by
        rw [show q - u = (q - s) - (u - s) by abel, norm_sub_sq_real,
          show ⟪q - s, u - s⟫ = -⟪s - q, u - s⟫ by rw [← inner_neg_left]; congr 1; abel]
        field_simp [ne_of_gt hν]; ring
      have hl1_diff : ⟪w0, u - s⟫ ≤ lam * l1Norm (x + u) - lam * l1Norm (x + s) := by
        rw [show u - s = (x + u) - (x + s) by abel, inner_sub_right, htight]
        linarith [inner_le_mul_l1Norm (v := x + u) hw0_mem]
      have hsq_pos : 0 < ‖u - s‖ ^ 2 / (2 * ν) :=
        div_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne))) (by positivity)
      linarith
    · rw [VariationalAnalysis.charIndicator_of_notMem hu,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), ← EReal.coe_add]
      exact EReal.coe_lt_top _
  ext u; simp only [Set.mem_singleton_iff]
  constructor
  · intro hu; by_contra hne
    exact not_lt_of_ge (VariationalAnalysis.isMinOn_highOrderProxObj_of_mem_highOrderProxOp
      (by rwa [← proxMap_def]) (Set.mem_univ s)) (hstrict u hne)
  · rintro rfl; rw [proxMap_def]
    refine VariationalAnalysis.mem_highOrderProxOp_of_isMinOn
      (by rw [VariationalAnalysis.highOrderProxObj_apply,
        VariationalAnalysis.charIndicator_of_mem hs_mem, add_zero, ← EReal.coe_add]
          exact EReal.coe_ne_bot _)
      (by rw [VariationalAnalysis.highOrderProxObj_apply,
        VariationalAnalysis.charIndicator_of_mem hs_mem, add_zero, ← EReal.coe_add]
          exact EReal.coe_ne_top _)
      fun u _ ↦ ?_
    change VariationalAnalysis.highOrderProxObj ψ 2 ν q s ≤
      VariationalAnalysis.highOrderProxObj ψ 2 ν q u
    by_cases hu : u = s
    · rw [hu]
    · exact le_of_lt (hstrict u hu)

private theorem projBox_eq_iff_variational {lo hi v y : EuclideanSpace ℝ (Fin n)}
    (hle : ∀ i, lo i ≤ hi i) :
    y = projBox lo hi v ↔
      (∀ i, lo i ≤ y i ∧ y i ≤ hi i) ∧
        ∀ z : EuclideanSpace ℝ (Fin n),
          (∀ i, lo i ≤ z i ∧ z i ≤ hi i) → 0 ≤ ⟪y - v, z - y⟫ := by
  have hp_box : ∀ i, lo i ≤ projBox lo hi v i ∧ projBox lo hi v i ≤ hi i := fun i ↦
    projIcc_mem_Icc (hle i) (v i)
  have hp_vi : ∀ z : EuclideanSpace ℝ (Fin n),
      (∀ i, lo i ≤ z i ∧ z i ≤ hi i) → 0 ≤ ⟪projBox lo hi v - v, z - projBox lo hi v⟫ :=
    fun z hz ↦ by
      rw [euclidean_inner_eq_sum]
      exact Finset.sum_nonneg fun i _ ↦ projIcc_variational_ineq (hle i) (hz i)
  refine ⟨by rintro rfl; exact ⟨hp_box, hp_vi⟩, ?_⟩
  rintro ⟨hy_box, hy_vi⟩
  have h1 := hy_vi (projBox lo hi v) hp_box
  have h2 := hp_vi y hy_box
  have h3 : ⟪y - v, projBox lo hi v - y⟫ + ⟪projBox lo hi v - v, y - projBox lo hi v⟫ =
      -‖y - projBox lo hi v‖ ^ 2 := by
    rw [show projBox lo hi v - y = -(y - projBox lo hi v) by abel, inner_neg_right,
      ← inner_neg_left, ← inner_add_left,
      show -(y - v) + (projBox lo hi v - v) = -(y - projBox lo hi v) by abel,
      inner_neg_left, real_inner_self_eq_norm_sq]
  have hnorm0 : ‖y - projBox lo hi v‖ = 0 := by nlinarith [norm_nonneg (y - projBox lo hi v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Interior case ($\|y^+\| \le \Delta$) of the dual characterization (Section 5.2):
$y^+ = \mathrm{proj}_{[q - \nu\lambda\mathbf{1}, q + \nu\lambda\mathbf{1}]}(-x)$ and
$s = y^+$ is the unique primal solution. -/
theorem proxMap_l1_l2_case_interior {lam ν Δ : ℝ} (hlam : 0 ≤ lam) (hν : 0 < ν) (hΔ : 0 < Δ)
    {x q y0 : EuclideanSpace ℝ (Fin n)} (hy0 : y0 ∈ dualBox q ν lam)
    (hmin : IsMinOn (dualObj x ν Δ) (dualBox q ν lam) y0) (hnorm : ‖y0‖ ≤ Δ) :
    y0 = projBox (dualBoxLo q ν lam) (dualBoxHi q ν lam) (-x) ∧
      proxMap (fun s : EuclideanSpace ℝ (Fin n) ↦
          ((lam * l1Norm (x + s) : ℝ) : EReal) +
            VariationalAnalysis.charIndicator (l2Ball Δ) s) ν q = {y0} := by
  have hproj : projL2Ball Δ y0 = y0 := by
    rw [projL2Ball_def, ite_eq_left_iff.mpr fun h ↦ absurd hnorm h]
  have hvi := (isMinOn_dualObj_iff_variational hν (le_of_lt hΔ) hy0).mp hmin
  have hle : ∀ i, dualBoxLo q ν lam i ≤ dualBoxHi q ν lam i := fun i ↦ by
    simp only [dualBoxLo_apply, dualBoxHi_apply]; linarith [mul_nonneg (le_of_lt hν) hlam]
  have hy0_eq : y0 = projBox (dualBoxLo q ν lam) (dualBoxHi q ν lam) (-x) := by
    rw [projBox_eq_iff_variational hle]
    exact ⟨hy0, fun z hz ↦ by
      have h1 := hvi z hz; rwa [hproj, show x + y0 = y0 - (-x) by abel] at h1⟩
  have hprox := ((proxMap_l1_l2_of_dual_opt hν (le_of_lt hΔ) hy0).mp hmin).1
  rw [hproj] at hprox
  exact ⟨hy0_eq, hprox⟩

/-- Boundary case ($\|y^+\| \ge \Delta$) of the dual characterization (Section 5.2):
setting $\eta = \|y^+\| > 0$, we have
$y^+ = \mathrm{proj}_{[q - \nu\lambda\mathbf{1}, q + \nu\lambda\mathbf{1}]}(-(\eta/\Delta) x)$,
$\eta$ solves the scalar root equation
$\eta = \|\mathrm{proj}_{[q - \nu\lambda\mathbf{1}, q + \nu\lambda\mathbf{1}]}(-(\eta/\Delta) x)\|$,
and $s = (\Delta/\eta) y^+$ is the unique primal solution. -/
theorem proxMap_l1_l2_case_boundary {lam ν Δ : ℝ} (hlam : 0 ≤ lam) (hν : 0 < ν) (hΔ : 0 < Δ)
    {x q y0 : EuclideanSpace ℝ (Fin n)} (hy0 : y0 ∈ dualBox q ν lam)
    (hmin : IsMinOn (dualObj x ν Δ) (dualBox q ν lam) y0) (hnorm : Δ ≤ ‖y0‖) :
    let η := ‖y0‖
    y0 = projBox (dualBoxLo q ν lam) (dualBoxHi q ν lam) (-(η / Δ) • x) ∧
    η = ‖projBox (dualBoxLo q ν lam) (dualBoxHi q ν lam) (-(η / Δ) • x)‖ ∧
    proxMap (fun s : EuclideanSpace ℝ (Fin n) ↦
        ((lam * l1Norm (x + s) : ℝ) : EReal) +
          VariationalAnalysis.charIndicator (l2Ball Δ) s) ν q = {(Δ / η) • y0} := by
  intro η
  have hη_pos : 0 < η := lt_of_lt_of_le hΔ hnorm
  have hproj : projL2Ball Δ y0 = (Δ / η) • y0 := projL2Ball_eq_smul_of_ge hΔ hnorm
  have hvi := (isMinOn_dualObj_iff_variational hν (le_of_lt hΔ) hy0).mp hmin
  have hle : ∀ i, dualBoxLo q ν lam i ≤ dualBoxHi q ν lam i := fun i ↦ by
    simp only [dualBoxLo_apply, dualBoxHi_apply]; linarith [mul_nonneg (le_of_lt hν) hlam]
  have hy0_eq : y0 = projBox (dualBoxLo q ν lam) (dualBoxHi q ν lam) (-(η / Δ) • x) := by
    rw [projBox_eq_iff_variational hle]
    refine ⟨hy0, fun z hz ↦ ?_⟩
    have h1 := hvi z hz; rw [hproj] at h1
    have h2 : 0 ≤ (η / Δ) * ⟪x + (Δ / η) • y0, z - y0⟫ :=
      mul_nonneg (div_nonneg (le_of_lt hη_pos) (le_of_lt hΔ)) h1
    rw [← real_inner_smul_left, smul_add, smul_smul,
      div_mul_div_cancel₀ (ne_of_gt hΔ), div_self (ne_of_gt hη_pos), one_smul,
      show (η / Δ) • x + y0 = y0 - (-(η / Δ) • x) by rw [neg_smul, sub_neg_eq_add, add_comm]] at h2
    exact h2
  have hprox := ((proxMap_l1_l2_of_dual_opt hν (le_of_lt hΔ) hy0).mp hmin).1
  rw [hproj] at hprox
  exact ⟨hy0_eq, by rw [← hy0_eq], hprox⟩

/-- Converse of the boundary scalar root characterization (Section 5.2): if $\eta \ge \Delta$
solves $\eta = \|\mathrm{proj}_{[q - \nu\lambda\mathbf{1}, q + \nu\lambda\mathbf{1}]}
(-(\eta/\Delta) x)\|$, then
$y^+ := \mathrm{proj}_{[q - \nu\lambda\mathbf{1}, q + \nu\lambda\mathbf{1}]}(-(\eta/\Delta) x)$
minimizes the dual objective on the dual box and $s = (\Delta/\eta) y^+$ is the unique element of
the proximal mapping. -/
theorem proxMap_l1_l2_of_boundary_root {lam ν Δ η : ℝ} (hlam : 0 ≤ lam) (hν : 0 < ν) (hΔ : 0 < Δ)
    (hη : Δ ≤ η) {x q : EuclideanSpace ℝ (Fin n)}
    (hroot : η = ‖projBox (dualBoxLo q ν lam) (dualBoxHi q ν lam) (-(η / Δ) • x)‖) :
    let y0 := projBox (dualBoxLo q ν lam) (dualBoxHi q ν lam) (-(η / Δ) • x)
    IsMinOn (dualObj x ν Δ) (dualBox q ν lam) y0 ∧
      proxMap (fun s : EuclideanSpace ℝ (Fin n) ↦
          ((lam * l1Norm (x + s) : ℝ) : EReal) +
            VariationalAnalysis.charIndicator (l2Ball Δ) s) ν q = {(Δ / η) • y0} := by
  intro y0
  have hη_pos : 0 < η := lt_of_lt_of_le hΔ hη
  have hle : ∀ i, dualBoxLo q ν lam i ≤ dualBoxHi q ν lam i := fun i ↦ by
    simp only [dualBoxLo_apply, dualBoxHi_apply]; linarith [mul_nonneg (le_of_lt hν) hlam]
  have hbox := (projBox_eq_iff_variational (v := -(η / Δ) • x) (y := y0) hle).mp rfl
  have hy0_mem : y0 ∈ dualBox q ν lam := hbox.1
  have hvi_box := hbox.2
  have hproj : projL2Ball Δ y0 = (Δ / η) • y0 := by
    rw [projL2Ball_eq_smul_of_ge hΔ (hroot.symm ▸ hη), hroot.symm]
  have hmin : IsMinOn (dualObj x ν Δ) (dualBox q ν lam) y0 := by
    rw [isMinOn_dualObj_iff_variational hν (le_of_lt hΔ) hy0_mem]
    intro z hz
    have h2 : 0 ≤ (Δ / η) * ⟪y0 - (-(η / Δ) • x), z - y0⟫ :=
      mul_nonneg (div_nonneg (le_of_lt hΔ) (le_of_lt hη_pos)) (hvi_box z hz)
    rwa [← real_inner_smul_left, neg_smul, sub_neg_eq_add, smul_add, smul_smul,
      div_mul_div_cancel₀ (ne_of_gt hη_pos), div_self (ne_of_gt hΔ), one_smul,
      add_comm, ← hproj] at h2
  have hprox := ((proxMap_l1_l2_of_dual_opt hν (le_of_lt hΔ) hy0_mem).mp hmin).1
  rw [hproj] at hprox
  exact ⟨hmin, hprox⟩

end L2L1Dual

end

end Papers.arxiv_2103_15993
