module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Kordonis, Athanasios-Rafail Lagos,
   George P. Papavassilopoulos, "Dynamic Games of Social Distancing during an Epidemic: Analysis
   of Asymmetric Solutions", arXiv:2105.12431 (v1), https://arxiv.org/abs/2105.12431. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2105_12431.Model

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

/-!
# Individual Player Optimization, Threshold Structure, and Monotonicity

This module formalizes Section 3 and Appendices A.2 and A.3 of Kordonis, Lagos, and
Papavassilopoulos (`arXiv:2105.12431v1`), analyzing the individual player's best-response
optimization problem for given aggregate quantities $\bar{u}_k > 0$ and $I^f_k > 0$
($k = 0, \dots, N-1$) under standard Lean axioms:

- Decomposition of the auxiliary problem $\min_{u \in U} \tilde{J}^i(u)$ (problem (8))
  into the one-dimensional composite problem $\min_A \{-b^i e^{-A} + f(A)\}$ (problem (9))
  and the parametric linear program $f(A)$ (equation (10)).
- Proposition 1:
  - **(i)** Every minimizer of $\tilde{J}^i$ over $U = [u_m, u_M]^N$ belongs to the extreme set
    $\tilde{U} = \{u_m, u_M\}^N$.
  - **(ii)** Equivalence of optimal values and minimizers between $\tilde{J}^i$ on $U$ and the
    composite problem on $[A_m, A_M]$.
  - **(iii)** Extended-real domain characterization ($f(A) = \infty \iff A \notin [A_m, A_M]$) and
    continuity, antitonicity, convexity, and explicit $N$-piece sorted-breakpoint piecewise
    affinity of $f$ on $[A_m, A_M]$.
  - **(iv)** Finiteness and sharp cardinality bound ($\le N + 1$) on the set of minimizers of
    $\tilde{J}^i$ in $U$.
  - **(v)** Threshold characterization of every optimal control in terms of the ratios
    $\bar{u}_k / I^f_k$.
- Corollary 1: exact finite-grid reduction of individual player optimization over $U$ to the
  $(N + 1)$-point candidate threshold set
  $\Lambda = \{\bar{u}_k / I^f_k : k = 0, \dots, N-1\} \cup \{0\}$.
- Proposition 2: antitonicity of composite minimizers $A$ and optimal actions $u^i$ with respect
  to the vulnerability parameter $b^i$, and pointwise comparability of any two optimal actions for
  equal $b^i$.

## Main declarations

- `Papers.arxiv_2105_12431.A_min`, `Papers.arxiv_2105_12431.A_max`,
  `Papers.arxiv_2105_12431.feasibleAt`, `Papers.arxiv_2105_12431.lpValueReal`,
  `Papers.arxiv_2105_12431.lpValue`, `Papers.arxiv_2105_12431.compositeObj`:
  carriers for the parametric linear program and composite optimization problem.
- `Papers.arxiv_2105_12431.mem_extremeActionSpace_of_isMinOn_auxCost`,
  `Papers.arxiv_2105_12431.auxCost_equiv_composite`,
  `Papers.arxiv_2105_12431.lpValue_properties`,
  `Papers.arxiv_2105_12431.ncard_minimizers_auxCost_le`,
  `Papers.arxiv_2105_12431.exists_threshold_of_isMinOn_auxCost`:
  parts (i)–(v) of the equivalence and structure proposition.
- `Papers.arxiv_2105_12431.thresholdStrategy`, `Papers.arxiv_2105_12431.thresholdGrid`,
  `Papers.arxiv_2105_12431.mem_image_thresholdStrategy_of_isMinOn_auxCost`,
  `Papers.arxiv_2105_12431.sInf_auxCost_eq_sInf_thresholdGrid`,
  `Papers.arxiv_2105_12431.sInf_playerCost_eq_sInf_thresholdGrid`:
  finite-grid threshold algorithm and exact value equivalence.
- `Papers.arxiv_2105_12431.composite_minimizer_antitone_in_b`,
  `Papers.arxiv_2105_12431.optimal_action_antitone_in_b`,
  `Papers.arxiv_2105_12431.optimal_action_comparable_of_eq_b`:
  monotonicity and comparability of optimal controls across player parameters.

## Source correspondence

- Problems/equations (9)–(10) (`dynamicGame_.tex:250-260`):
  `A_min`, `A_max`, `feasibleAt`, `lpValueReal`, `lpValue`, `compositeObj`.
- Proposition 1 (`dynamicGame_.tex:263-272`; Appendix A.2, `dynamicGame_.tex:612-659`):
  `mem_extremeActionSpace_of_isMinOn_auxCost`, `auxCost_equiv_composite`, `lpValue_properties`,
  `ncard_minimizers_auxCost_le`, `exists_threshold_of_isMinOn_auxCost`.
- Corollary 1 (`dynamicGame_.tex:279-289`): `thresholdStrategy`, `thresholdGrid`,
  `mem_image_thresholdStrategy_of_isMinOn_auxCost`, `sInf_auxCost_eq_sInf_thresholdGrid`,
  `sInf_playerCost_eq_sInf_thresholdGrid`, `isMinOn_playerCost_of_isMinOn_thresholdGrid`.
- Proposition 2 (`dynamicGame_.tex:293-301`; Appendix A.3, `dynamicGame_.tex:663-690`):
  `composite_minimizer_antitone_in_b`, `optimal_action_antitone_in_b`,
  `optimal_action_comparable_of_eq_b`.
-/

open Set
open scoped BigOperators

namespace Papers.arxiv_2105_12431

private lemma sum_update_mul {n : ℕ} (u w : Fin n → ℝ) (k₀ : Fin n) (x : ℝ) :
    ∑ k : Fin n, Function.update u k₀ x k * w k =
      (∑ k : Fin n, u k * w k) + (x - u k₀) * w k₀ := by
  classical
  have h1 := Finset.add_sum_erase Finset.univ (fun k ↦ Function.update u k₀ x k * w k)
    (Finset.mem_univ k₀)
  have h2 := Finset.add_sum_erase Finset.univ (fun k ↦ u k * w k) (Finset.mem_univ k₀)
  have heq : ∑ k ∈ Finset.univ.erase k₀, Function.update u k₀ x k * w k =
      ∑ k ∈ Finset.univ.erase k₀, u k * w k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  simp only [Function.update_self] at h1
  linarith

private lemma update_mem_actionSpace {P : GameParams} {u : Fin P.N → ℝ}
    (hu : u ∈ ActionSpace P) (k₀ : Fin P.N) {x : ℝ} (hx : x ∈ Icc P.u_m P.u_M) :
    Function.update u k₀ x ∈ ActionSpace P := by
  classical
  intro k
  by_cases hk : k = k₀
  · subst hk; simpa [Function.update_self] using hx
  · simpa [Function.update_of_ne hk] using hu k

private lemma continuous_sum_mul {n : ℕ} (w : Fin n → ℝ) :
    Continuous (fun u : Fin n → ℝ ↦ ∑ k : Fin n, u k * w k) := by
  induction n with
  | zero => simpa using continuous_const
  | succ n ih =>
    have heq : (fun u : Fin (n + 1) → ℝ ↦ ∑ k : Fin (n + 1), u k * w k) =
        fun u ↦ (∑ k : Fin n, u k.castSucc * w k.castSucc) + u (Fin.last n) * w (Fin.last n) :=
      funext fun _ ↦ Fin.sum_univ_castSucc _
    rw [heq]
    have hproj : Continuous (fun u : Fin (n + 1) → ℝ ↦ fun k : Fin n ↦ u k.castSucc) :=
      continuous_pi fun k ↦ continuous_apply k.castSucc
    exact ((ih (fun k ↦ w k.castSucc)).comp hproj).add
      ((continuous_apply (Fin.last n)).mul continuous_const)

private lemma continuous_auxCost {N : ℕ} (r b : ℝ) (ubar If : Fin N → ℝ) :
    Continuous (auxCost r b ubar If) := by
  have heq : auxCost r b ubar If =
      fun u ↦ -b * Real.exp (-r * ∑ k : Fin N, u k * If k) - ∑ k : Fin N, u k * ubar k :=
    funext (auxCost_def r b ubar If)
  rw [heq]
  exact (continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul (continuous_sum_mul If)))).sub (continuous_sum_mul ubar)

private lemma strictMono_of_lt_succ {n : ℕ} {f : Fin (n + 1) → ℝ}
    (h : ∀ m : Fin n, f m.castSucc < f m.succ) : StrictMono f := by
  intro x y hxy
  obtain ⟨d, hd⟩ : ∃ d : ℕ, y.val = x.val + (d + 1) := ⟨y.val - x.val - 1, by omega⟩
  induction d generalizing y with
  | zero =>
    let m : Fin n := ⟨x.val, by omega⟩
    have hx : x = m.castSucc := Fin.ext rfl
    have hy : y = m.succ := Fin.ext (by simp [m, hd])
    exact hx ▸ hy ▸ h m
  | succ d ih =>
    let y' : Fin (n + 1) := ⟨x.val + (d + 1), by omega⟩
    let m : Fin n := ⟨x.val + (d + 1), by omega⟩
    have hy' : y' = m.castSucc := Fin.ext rfl
    have hy : y = m.succ := Fin.ext (by simp [m, hd]; omega)
    exact lt_trans (ih (by simp [Fin.lt_def, y']) rfl) (hy' ▸ hy ▸ h m)

private lemma finUnivNonempty (P : GameParams) : (Finset.univ : Finset (Fin P.N)).Nonempty :=
  ⟨⟨0, P.hN⟩, Finset.mem_univ _⟩

private lemma continuous_finset_sup'_local {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | cons a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_cons_self a ∅)
    · have hfun : (fun x ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) :=
        funext fun _ ↦ Finset.sup'_cons ht _
      rw [hfun]
      exact (hf a (Finset.mem_cons_self a t)).max
        (ih ht fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma ncard_range_le_card {α β : Type*} [Finite α] (f : α → β) :
    (Set.range f).ncard ≤ Nat.card α := by
  rw [← Set.image_univ]
  exact le_trans (Set.ncard_image_le Set.finite_univ) (by simp)

private lemma not_isMinOn_open_of_exp_affine {b a d c s L R x₀ : ℝ} (hb : 0 < b) (ha : a ≠ 0)
    {S : Set ℝ} {g : ℝ → ℝ} (hLR : Icc L R ⊆ S)
    (hg : ∀ x ∈ Icc L R, g x = -b * Real.exp (a * x + d) + (c + s * x))
    (hL : L < x₀) (hR : x₀ < R) :
    ¬ IsMinOn g S x₀ := by
  intro hmin
  rw [isMinOn_iff] at hmin
  have hLR_lt : L < R := lt_trans hL hR
  have hden : 0 < R - L := sub_pos.mpr hLR_lt
  set θ : ℝ := (R - x₀) / (R - L)
  have hθ : 0 < θ := div_pos (sub_pos.mpr hR) hden
  have h1θ_eq : 1 - θ = (x₀ - L) / (R - L) := by
    dsimp [θ]; field_simp [ne_of_gt hden]; ring
  have h1θ : 0 < 1 - θ := h1θ_eq ▸ div_pos (sub_pos.mpr hL) hden
  have hcomb : θ * L + (1 - θ) * R = x₀ := by
    rw [h1θ_eq]; dsimp [θ]; field_simp [ne_of_gt hden]; ring
  have hne_arg : a * L + d ≠ a * R + d := fun heq ↦
    ne_of_lt hLR_lt (mul_left_cancel₀ ha (by linarith))
  have hexp : Real.exp (a * x₀ + d) <
      θ * Real.exp (a * L + d) + (1 - θ) * Real.exp (a * R + d) := by
    have harg : θ • (a * L + d) + (1 - θ) • (a * R + d) = a * x₀ + d := by
      simp only [smul_eq_mul]; rw [← hcomb]; ring
    rw [← harg]
    simpa only [smul_eq_mul] using
      strictConvexOn_exp.2 (mem_univ _) (mem_univ _) hne_arg hθ h1θ (by ring)
  have hminL := hmin L (hLR ⟨le_rfl, le_of_lt hLR_lt⟩)
  have hminR := hmin R (hLR ⟨le_of_lt hLR_lt, le_rfl⟩)
  rw [hg x₀ ⟨le_of_lt hL, le_of_lt hR⟩, hg L ⟨le_rfl, le_of_lt hLR_lt⟩] at hminL
  rw [hg x₀ ⟨le_of_lt hL, le_of_lt hR⟩, hg R ⟨le_of_lt hLR_lt, le_rfl⟩] at hminR
  have hlin : c + s * x₀ = θ * (c + s * L) + (1 - θ) * (c + s * R) := by
    rw [← hcomb]; ring
  have h1 := mul_le_mul_of_nonneg_left hminL (le_of_lt hθ)
  have h2 := mul_le_mul_of_nonneg_left hminR (le_of_lt h1θ)
  nlinarith [hexp, hlin, h1, h2]

public section

/-! ### Composite Optimization Carriers and Feasibility -/

/-- Minimum cumulative exposure $A_m = r u_m \sum_{k=0}^{N-1} I^f_k$ over the action box $U$. -/
def A_min (P : GameParams) (If : Fin P.N → ℝ) : ℝ :=
  P.r * P.u_m * ∑ k : Fin P.N, If k

/-- Definitional equality for `A_min`. -/
lemma A_min_def (P : GameParams) (If : Fin P.N → ℝ) :
    A_min P If = P.r * P.u_m * ∑ k : Fin P.N, If k := by
  rfl

/-- Maximum cumulative exposure $A_M = r u_M \sum_{k=0}^{N-1} I^f_k$ over the action box $U$. -/
def A_max (P : GameParams) (If : Fin P.N → ℝ) : ℝ :=
  P.r * P.u_M * ∑ k : Fin P.N, If k

/-- Definitional equality for `A_max`. -/
lemma A_max_def (P : GameParams) (If : Fin P.N → ℝ) :
    A_max P If = P.r * P.u_M * ∑ k : Fin P.N, If k := by
  rfl

/-- Strict ordering $A_m < A_M$ whenever $I^f_k > 0$ for all $k$. -/
lemma A_min_lt_A_max (P : GameParams) {If : Fin P.N → ℝ} (hIf : ∀ k, 0 < If k) :
    A_min P If < A_max P If := by
  rw [A_min_def, A_max_def]
  have hsum : 0 < ∑ k : Fin P.N, If k := Finset.sum_pos (fun k _ ↦ hIf k) (finUnivNonempty P)
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left P.hu_lt P.hr) hsum

/-- Strict positivity $0 < A_m$ whenever $I^f_k > 0$ for all $k$. -/
lemma A_min_pos (P : GameParams) {If : Fin P.N → ℝ} (hIf : ∀ k, 0 < If k) :
    0 < A_min P If := by
  rw [A_min_def]
  exact mul_pos (mul_pos P.hr P.hum) (Finset.sum_pos (fun k _ ↦ hIf k) (finUnivNonempty P))

/-- Linear-program slice $\{u \in U : \sum_{k=0}^{N-1} u_k I^f_k = A / r\}$ at cumulative exposure
level $A$. -/
def feasibleAt (P : GameParams) (If : Fin P.N → ℝ) (A : ℝ) : Set (Fin P.N → ℝ) :=
  {u ∈ ActionSpace P | ∑ k : Fin P.N, u k * If k = A / P.r}

/-- Definitional equality for `feasibleAt`. -/
lemma feasibleAt_def (P : GameParams) (If : Fin P.N → ℝ) (A : ℝ) :
    feasibleAt P If A = {u ∈ ActionSpace P | ∑ k : Fin P.N, u k * If k = A / P.r} := by
  rfl

/-- Membership characterization for `feasibleAt`. -/
@[simp]
lemma mem_feasibleAt_iff {P : GameParams} {If : Fin P.N → ℝ} {A : ℝ} {u : Fin P.N → ℝ} :
    u ∈ feasibleAt P If A ↔ u ∈ ActionSpace P ∧ ∑ k : Fin P.N, u k * If k = A / P.r := by
  rfl

/-- Every feasible slice is contained in `ActionSpace P`. -/
lemma feasibleAt_subset_actionSpace (P : GameParams) (If : Fin P.N → ℝ) (A : ℝ) :
    feasibleAt P If A ⊆ ActionSpace P :=
  fun _ hu ↦ hu.1

/-- Every feasible slice `feasibleAt P If A` is compact. -/
lemma isCompact_feasibleAt (P : GameParams) (If : Fin P.N → ℝ) (A : ℝ) :
    IsCompact (feasibleAt P If A) :=
  (isCompact_actionSpace P).inter_right
    (isClosed_eq (continuous_sum_mul If) continuous_const)

/-- Every feasible slice `feasibleAt P If A` is convex. -/
lemma convex_feasibleAt (P : GameParams) (If : Fin P.N → ℝ) (A : ℝ) :
    Convex ℝ (feasibleAt P If A) := by
  intro u hu v hv a b ha hb hab
  refine ⟨convex_actionSpace P hu.1 hv.1 ha hb hab, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑ k : Fin P.N, (a * u k + b * v k) * If k
      = a * (∑ k : Fin P.N, u k * If k) + b * (∑ k : Fin P.N, v k * If k) := by
        simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (a + b) * (A / P.r) := by rw [hu.2, hv.2]; ring
    _ = A / P.r := by rw [hab, one_mul]

/-- Exact feasibility characterization: when $I^f_k > 0$ for all $k$, `feasibleAt P If A` is
nonempty if and only if $A \in [A_m, A_M]$. -/
lemma feasibleAt_nonempty_iff (P : GameParams) {If : Fin P.N → ℝ} (hIf : ∀ k, 0 < If k)
    (A : ℝ) :
    (feasibleAt P If A).Nonempty ↔ A ∈ Icc (A_min P If) (A_max P If) := by
  have hr_ne : P.r ≠ 0 := ne_of_gt P.hr
  constructor
  · rintro ⟨u, hu_box, hu_sum⟩
    have hlow : P.u_m * ∑ k : Fin P.N, If k ≤ A / P.r := by
      rw [← hu_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hu_box k).1 (le_of_lt (hIf k))
    have hhigh : A / P.r ≤ P.u_M * ∑ k : Fin P.N, If k := by
      rw [← hu_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hu_box k).2 (le_of_lt (hIf k))
    have hmul : P.r * (A / P.r) = A := mul_div_cancel₀ A hr_ne
    exact ⟨by rw [A_min_def]; nlinarith [P.hr], by rw [A_max_def]; nlinarith [P.hr]⟩
  · rintro ⟨hmin, hmax⟩
    have hden_pos : 0 < A_max P If - A_min P If := sub_pos.mpr (A_min_lt_A_max P hIf)
    set θ : ℝ := (A - A_min P If) / (A_max P If - A_min P If)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hmin) (le_of_lt hden_pos)
    have hθ1 : θ ≤ 1 := (div_le_one hden_pos).mpr (sub_le_sub_right hmax _)
    set c : ℝ := (1 - θ) * P.u_m + θ * P.u_M
    refine ⟨fun _ ↦ c, ⟨fun _ ↦ ⟨by nlinarith [P.hu_lt], by nlinarith [P.hu_lt]⟩, ?_⟩⟩
    rw [← Finset.mul_sum]
    have hsum_ne : (∑ k : Fin P.N, If k) ≠ 0 :=
      ne_of_gt (Finset.sum_pos (fun k _ ↦ hIf k) (finUnivNonempty P))
    dsimp [c, θ]
    rw [A_min_def, A_max_def]
    field_simp [hr_ne, hsum_ne, ne_of_gt hden_pos, sub_ne_zero.mpr (ne_of_gt P.hu_lt)]
    ring

/-- At $A = A_m$, the constant lower-bound vector $u \equiv u_m$ is the unique feasible action. -/
lemma feasibleAt_A_min_eq_singleton (P : GameParams) {If : Fin P.N → ℝ} (hIf : ∀ k, 0 < If k) :
    feasibleAt P If (A_min P If) = {fun _ ↦ P.u_m} := by
  have hr_ne : P.r ≠ 0 := ne_of_gt P.hr
  ext u; simp only [mem_feasibleAt_iff, mem_singleton_iff]
  refine ⟨fun ⟨hu_box, hu_sum⟩ ↦ ?_, fun h ↦ h ▸ ⟨fun _ ↦ ⟨le_rfl, le_of_lt P.hu_lt⟩,
    by rw [← Finset.mul_sum, A_min_def]; field_simp [hr_ne]⟩⟩
  have hdiff : ∑ k : Fin P.N, (u k - P.u_m) * If k = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hu_sum, A_min_def]
    field_simp [hr_ne]; ring
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    mul_nonneg (sub_nonneg.mpr (hu_box k).1) (le_of_lt (hIf k))).mp hdiff
  ext k
  linarith [(mul_eq_zero.mp (hall k (Finset.mem_univ k))).resolve_right (ne_of_gt (hIf k))]

/-- At $A = A_M$, the constant upper-bound vector $u \equiv u_M$ is the unique feasible action. -/
lemma feasibleAt_A_max_eq_singleton (P : GameParams) {If : Fin P.N → ℝ} (hIf : ∀ k, 0 < If k) :
    feasibleAt P If (A_max P If) = {fun _ ↦ P.u_M} := by
  have hr_ne : P.r ≠ 0 := ne_of_gt P.hr
  ext u; simp only [mem_feasibleAt_iff, mem_singleton_iff]
  refine ⟨fun ⟨hu_box, hu_sum⟩ ↦ ?_, fun h ↦ h ▸ ⟨fun _ ↦ ⟨le_of_lt P.hu_lt, le_rfl⟩,
    by rw [← Finset.mul_sum, A_max_def]; field_simp [hr_ne]⟩⟩
  have hdiff : ∑ k : Fin P.N, (P.u_M - u k) * If k = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hu_sum, A_max_def]
    field_simp [hr_ne]; ring
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    mul_nonneg (sub_nonneg.mpr (hu_box k).2) (le_of_lt (hIf k))).mp hdiff
  ext k
  linarith [(mul_eq_zero.mp (hall k (Finset.mem_univ k))).resolve_right (ne_of_gt (hIf k))]

/-- Real-valued parametric linear-program optimal value
$f_{\mathbb{R}}(A) = \inf \{-\sum_{k=0}^{N-1} u_k \bar{u}_k : u \in U,\ \sum_k u_k I^f_k = A / r\}$
on the feasible domain. -/
noncomputable def lpValueReal (P : GameParams) (ubar If : Fin P.N → ℝ) (A : ℝ) : ℝ :=
  sInf ((fun u : Fin P.N → ℝ ↦ -∑ k : Fin P.N, u k * ubar k) '' feasibleAt P If A)

/-- Definitional equality for `lpValueReal`. -/
lemma lpValueReal_def (P : GameParams) (ubar If : Fin P.N → ℝ) (A : ℝ) :
    lpValueReal P ubar If A =
      sInf ((fun u : Fin P.N → ℝ ↦ -∑ k : Fin P.N, u k * ubar k) '' feasibleAt P If A) := by
  rfl

/-- Extended-real parametric linear-program value function $f : \mathbb{R} \to \mathbb{R} \cup
\{\infty\}$, equal to `lpValueReal P ubar If A` whenever `feasibleAt P If A` is nonempty and `⊤`
when infeasible. -/
noncomputable def lpValue (P : GameParams) (ubar If : Fin P.N → ℝ) (A : ℝ) : WithTop ℝ := by
  classical
  exact if (feasibleAt P If A).Nonempty then (lpValueReal P ubar If A : WithTop ℝ) else ⊤

/-- Unfolding of `lpValue` on nonempty feasible slices. -/
lemma lpValue_of_nonempty {P : GameParams} (ubar : Fin P.N → ℝ) {If : Fin P.N → ℝ} {A : ℝ}
    (hne : (feasibleAt P If A).Nonempty) :
    lpValue P ubar If A = (lpValueReal P ubar If A : WithTop ℝ) := by
  classical
  simp [lpValue, hne]

/-- On empty feasible slices, `lpValue` evaluates to `⊤`. -/
lemma lpValue_of_not_nonempty {P : GameParams} (ubar : Fin P.N → ℝ) {If : Fin P.N → ℝ} {A : ℝ}
    (hempty : ¬ (feasibleAt P If A).Nonempty) :
    lpValue P ubar If A = ⊤ := by
  classical
  simp [lpValue, hempty]

/-- Composite objective value $-b e^{-A} + f_A$ at cumulative exposure $A$ and linear-program value
$f_A$. -/
noncomputable def compositeObj (b fA A : ℝ) : ℝ :=
  -b * Real.exp (-A) + fA

/-- Definitional evaluation of `compositeObj`. -/
@[simp]
lemma compositeObj_apply (b fA A : ℝ) :
    compositeObj b fA A = -b * Real.exp (-A) + fA := by
  rfl

/-- Whenever `feasibleAt P If A` is nonempty, `lpValueReal P ubar If A` is attained by some
minimizer $u \in \mathrm{feasibleAt}\ P\ I^f\ A$. -/
lemma exists_isMinOn_feasibleAt {P : GameParams} (ubar : Fin P.N → ℝ) {If : Fin P.N → ℝ} {A : ℝ}
    (hne : (feasibleAt P If A).Nonempty) :
    ∃ u ∈ feasibleAt P If A,
      IsMinOn (fun v : Fin P.N → ℝ ↦ -∑ k : Fin P.N, v k * ubar k) (feasibleAt P If A) u ∧
        -∑ k : Fin P.N, u k * ubar k = lpValueReal P ubar If A := by
  obtain ⟨u, hu_mem, hu_min⟩ :=
    (isCompact_feasibleAt P If A).exists_isMinOn hne (continuous_sum_mul ubar).neg.continuousOn
  have hleast : IsLeast
      ((fun v : Fin P.N → ℝ ↦ -∑ k : Fin P.N, v k * ubar k) '' feasibleAt P If A)
      (-∑ k : Fin P.N, u k * ubar k) :=
    ⟨⟨u, hu_mem, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact hu_min hv⟩
  exact ⟨u, hu_mem, hu_min, (lpValueReal_def P ubar If A).trans hleast.csInf_eq |>.symm⟩

/-- Pointwise lower bound: for every $u \in \mathrm{feasibleAt}\ P\ I^f\ A$,
`lpValueReal P ubar If A ≤ -∑ k, u k * ubar k`. -/
lemma lpValueReal_le_of_mem_feasibleAt {P : GameParams} (ubar : Fin P.N → ℝ) {If : Fin P.N → ℝ}
    {A : ℝ} {u : Fin P.N → ℝ} (hu : u ∈ feasibleAt P If A) :
    lpValueReal P ubar If A ≤ -∑ k : Fin P.N, u k * ubar k := by
  obtain ⟨w, _, hw_min, hw_eq⟩ := exists_isMinOn_feasibleAt ubar ⟨u, hu⟩
  exact hw_eq ▸ hw_min hu

/-- For $u \in \mathrm{feasibleAt}\ P\ I^f\ A$, $u$ minimizes $v \mapsto -\sum_k v_k \bar{u}_k$ on
`feasibleAt P If A` if and only if
$-\sum_k u_k \bar{u}_k = \mathrm{lpValueReal}\ P\ \bar{u}\ I^f\ A$. -/
lemma isMinOn_feasibleAt_iff_eq_lpValueReal {P : GameParams} (ubar : Fin P.N → ℝ)
    {If : Fin P.N → ℝ} {A : ℝ} {u : Fin P.N → ℝ} (hu : u ∈ feasibleAt P If A) :
    IsMinOn (fun v : Fin P.N → ℝ ↦ -∑ k : Fin P.N, v k * ubar k) (feasibleAt P If A) u ↔
      -∑ k : Fin P.N, u k * ubar k = lpValueReal P ubar If A := by
  rw [isMinOn_iff]
  refine ⟨fun hmin ↦ ?_, fun heq v hv ↦ heq ▸ lpValueReal_le_of_mem_feasibleAt ubar hv⟩
  have hleast : IsLeast
      ((fun v : Fin P.N → ℝ ↦ -∑ k : Fin P.N, v k * ubar k) '' feasibleAt P If A)
      (-∑ k : Fin P.N, u k * ubar k) :=
    ⟨⟨u, hu, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact hmin v hv⟩
  exact ((lpValueReal_def P ubar If A).trans hleast.csInf_eq).symm

/-! ### Bang-Bang Optimality and Composite Problem Equivalence -/

/-- Every minimizer of `auxCost P.r b ubar If` over `ActionSpace P` (for $b > 0$ and $I^f_k > 0$)
belongs to the bang-bang set `ExtremeActionSpace P` ($\{u_m, u_M\}^N$). -/
theorem mem_extremeActionSpace_of_isMinOn_auxCost (P : GameParams) {b : ℝ} (hb : 0 < b)
    (ubar : Fin P.N → ℝ) {If : Fin P.N → ℝ} (hIf : ∀ k, 0 < If k) {u : Fin P.N → ℝ}
    (hu : u ∈ ActionSpace P) (hmin : IsMinOn (auxCost P.r b ubar If) (ActionSpace P) u) :
    u ∈ ExtremeActionSpace P := by
  rw [isMinOn_iff] at hmin
  intro k
  obtain ⟨hlow, hhigh⟩ := hu k
  by_contra hne
  push Not at hne
  have hlt_m : P.u_m < u k := lt_of_le_of_ne hlow (Ne.symm hne.1)
  have hlt_M : u k < P.u_M := lt_of_le_of_ne hhigh hne.2
  let φ : ℝ → ℝ := fun x ↦ auxCost P.r b ubar If (Function.update u k x)
  have hφ_min : IsMinOn φ (Icc P.u_m P.u_M) (u k) := by
    rw [isMinOn_iff]
    intro x hx
    dsimp [φ]
    rw [Function.update_eq_self]
    exact hmin _ (update_mem_actionSpace hu k hx)
  set d : ℝ := -P.r * ((∑ j : Fin P.N, u j * If j) - u k * If k)
  set c : ℝ := -((∑ j : Fin P.N, u j * ubar j) - u k * ubar k)
  have hφ_eq : ∀ x ∈ Icc P.u_m P.u_M,
      φ x = -b * Real.exp ((-P.r * If k) * x + d) + (c + (-ubar k) * x) := by
    intro x _
    dsimp [φ]
    rw [auxCost_def, sum_update_mul u If k x, sum_update_mul u ubar k x]
    have hexp : -P.r * ((∑ j : Fin P.N, u j * If j) + (x - u k) * If k) =
        (-P.r * If k) * x + d := by dsimp [d]; ring
    rw [hexp]; dsimp [c]; ring
  have ha_ne : -P.r * If k ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (ne_of_gt P.hr)) (ne_of_gt (hIf k))
  exact not_isMinOn_open_of_exp_affine hb ha_ne Subset.rfl hφ_eq hlt_m hlt_M hφ_min

/-- Minimizer correspondence: for $u \in U$, $u$ minimizes $\tilde{J}^i$ on $U$ if and only if
$A := r \sum_k u_k I^f_k$ belongs to $[A_m, A_M]$, minimizes $-b e^{-A'} + f(A')$ on $[A_m, A_M]$,
and $u$ minimizes $v \mapsto -\sum_k v_k \bar{u}_k$ on `feasibleAt P If A`. -/
theorem isMinOn_auxCost_iff_composite (P : GameParams) (b : ℝ) (ubar : Fin P.N → ℝ)
    {If : Fin P.N → ℝ} (hIf : ∀ k, 0 < If k) {u : Fin P.N → ℝ} (hu : u ∈ ActionSpace P) :
    IsMinOn (auxCost P.r b ubar If) (ActionSpace P) u ↔
      let A := P.r * ∑ k : Fin P.N, u k * If k
      A ∈ Icc (A_min P If) (A_max P If) ∧
        IsMinOn (fun A' ↦ -b * Real.exp (-A') + lpValueReal P ubar If A')
          (Icc (A_min P If) (A_max P If)) A ∧
        IsMinOn (fun v : Fin P.N → ℝ ↦ -∑ k : Fin P.N, v k * ubar k) (feasibleAt P If A) u := by
  have hr_ne : P.r ≠ 0 := ne_of_gt P.hr
  set A : ℝ := P.r * ∑ k : Fin P.N, u k * If k
  have hu_fe : u ∈ feasibleAt P If A := ⟨hu, by dsimp [A]; field_simp [hr_ne]⟩
  have hA_mem : A ∈ Icc (A_min P If) (A_max P If) :=
    (feasibleAt_nonempty_iff P hIf A).mp ⟨u, hu_fe⟩
  have haux_eq : auxCost P.r b ubar If u =
      -b * Real.exp (-A) + (-∑ k : Fin P.N, u k * ubar k) := by
    rw [auxCost_def]
    have hexp : -P.r * ∑ k : Fin P.N, u k * If k = -A := by dsimp [A]; ring
    rw [hexp]; ring
  constructor
  · intro hmin
    rw [isMinOn_iff] at hmin
    have hcomp_le : ∀ A' ∈ Icc (A_min P If) (A_max P If),
        auxCost P.r b ubar If u ≤ -b * Real.exp (-A') + lpValueReal P ubar If A' := by
      intro A' hA'
      obtain ⟨v, hv_fe, _, hv_val⟩ :=
        exists_isMinOn_feasibleAt ubar ((feasibleAt_nonempty_iff P hIf A').mpr hA')
      have hv_sum : P.r * ∑ k : Fin P.N, v k * If k = A' := hv_fe.2 ▸ mul_div_cancel₀ A' hr_ne
      calc auxCost P.r b ubar If u ≤ auxCost P.r b ubar If v := hmin v hv_fe.1
        _ = -b * Real.exp (-A') + lpValueReal P ubar If A' := by
          rw [auxCost_def, ← hv_val]
          have hexp : -P.r * ∑ k : Fin P.N, v k * If k = -A' := by linarith [hv_sum]
          rw [hexp]; ring
    have hlp_le := lpValueReal_le_of_mem_feasibleAt ubar hu_fe
    have hlp_eq : -∑ k : Fin P.N, u k * ubar k = lpValueReal P ubar If A := by
      have h1 := hcomp_le A hA_mem; rw [haux_eq] at h1; linarith
    refine ⟨hA_mem, ?_, (isMinOn_feasibleAt_iff_eq_lpValueReal ubar hu_fe).mpr hlp_eq⟩
    rw [isMinOn_iff]
    intro A' hA'
    have h1 := hcomp_le A' hA'
    rwa [haux_eq, hlp_eq] at h1
  · rintro ⟨_, hminA, hmin_fe⟩
    rw [isMinOn_iff] at hminA ⊢
    have hlp_eq : -∑ k : Fin P.N, u k * ubar k = lpValueReal P ubar If A :=
      (isMinOn_feasibleAt_iff_eq_lpValueReal ubar hu_fe).mp hmin_fe
    intro v hv
    set Av : ℝ := P.r * ∑ k : Fin P.N, v k * If k
    have hv_fe : v ∈ feasibleAt P If Av := ⟨hv, by dsimp [Av]; field_simp [hr_ne]⟩
    have h1 := hminA Av ((feasibleAt_nonempty_iff P hIf Av).mp ⟨v, hv_fe⟩)
    have h2 := lpValueReal_le_of_mem_feasibleAt ubar hv_fe
    have hv_eq : auxCost P.r b ubar If v =
        -b * Real.exp (-Av) + (-∑ k : Fin P.N, v k * ubar k) := by
      rw [auxCost_def]
      have hexp : -P.r * ∑ k : Fin P.N, v k * If k = -Av := by dsimp [Av]; ring
      rw [hexp]; ring
    rw [haux_eq, hlp_eq, hv_eq]
    linarith

/-- Equality of optimal values between $\min_{u \in U} \tilde{J}^i(u)$ and the composite problem
$\min_{A \in [A_m, A_M]} \{-b e^{-A} + f(A)\}$. -/
theorem sInf_auxCost_eq_sInf_composite (P : GameParams) (b : ℝ) (ubar : Fin P.N → ℝ)
    {If : Fin P.N → ℝ} (hIf : ∀ k, 0 < If k) :
    sInf (auxCost P.r b ubar If '' ActionSpace P) =
      sInf ((fun A ↦ -b * Real.exp (-A) + lpValueReal P ubar If A) ''
        Icc (A_min P If) (A_max P If)) := by
  obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
    (isCompact_actionSpace P).exists_isMinOn (nonempty_actionSpace P)
      (continuous_auxCost P.r b ubar If).continuousOn
  obtain ⟨hA_mem, hA_min, hu_fe_min⟩ :=
    (isMinOn_auxCost_iff_composite P b ubar hIf huStar_mem).mp huStar_min
  set AStar : ℝ := P.r * ∑ k : Fin P.N, uStar k * If k
  have hu_fe : uStar ∈ feasibleAt P If AStar :=
    ⟨huStar_mem, by dsimp [AStar]; field_simp [ne_of_gt P.hr]⟩
  have hlp_eq := (isMinOn_feasibleAt_iff_eq_lpValueReal ubar hu_fe).mp hu_fe_min
  have hval_eq : -b * Real.exp (-AStar) + lpValueReal P ubar If AStar =
      auxCost P.r b ubar If uStar := by
    rw [auxCost_def, ← hlp_eq]
    have hexp : -P.r * ∑ k : Fin P.N, uStar k * If k = -AStar := by dsimp [AStar]; ring
    rw [hexp]; ring
  have hleast_u : IsLeast (auxCost P.r b ubar If '' ActionSpace P)
      (auxCost P.r b ubar If uStar) :=
    ⟨⟨uStar, huStar_mem, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact huStar_min hv⟩
  have hleast_A : IsLeast
      ((fun A ↦ -b * Real.exp (-A) + lpValueReal P ubar If A) '' Icc (A_min P If) (A_max P If))
      (auxCost P.r b ubar If uStar) :=
    ⟨⟨AStar, hA_mem, hval_eq⟩, by rintro _ ⟨A, hA, rfl⟩; exact hval_eq ▸ hA_min hA⟩
  rw [hleast_u.csInf_eq, hleast_A.csInf_eq]

/-- Equivalence of the auxiliary player problem $\min_{u \in U} \tilde{J}^i(u)$ and the composite
problem $\min_{A \in [A_m, A_M]} \{-b e^{-A} + f(A)\}$: equality of optimal values and exact
correspondence of minimizers. -/
theorem auxCost_equiv_composite (P : GameParams) (b : ℝ) (ubar : Fin P.N → ℝ)
    {If : Fin P.N → ℝ} (hIf : ∀ k, 0 < If k) :
    sInf (auxCost P.r b ubar If '' ActionSpace P) =
        sInf ((fun A ↦ -b * Real.exp (-A) + lpValueReal P ubar If A) ''
          Icc (A_min P If) (A_max P If)) ∧
      ∀ u ∈ ActionSpace P,
        (IsMinOn (auxCost P.r b ubar If) (ActionSpace P) u ↔
          let A := P.r * ∑ k : Fin P.N, u k * If k
          A ∈ Icc (A_min P If) (A_max P If) ∧
            IsMinOn (fun A' ↦ -b * Real.exp (-A') + lpValueReal P ubar If A')
              (Icc (A_min P If) (A_max P If)) A ∧
            IsMinOn (fun v : Fin P.N → ℝ ↦ -∑ k : Fin P.N, v k * ubar k)
              (feasibleAt P If A) u) :=
  ⟨sInf_auxCost_eq_sInf_composite P b ubar hIf,
    fun _ hu ↦ isMinOn_auxCost_iff_composite P b ubar hIf hu⟩

/-! ### Sorted Breakpoint Structure and Regularity of `lpValue` -/

/-- Stable permutation of `Fin P.N` sorting the marginal ratios $\bar{u}_k / I^f_k$ in
non-increasing order. -/
noncomputable def ratioPerm (P : GameParams) (ubar If : Fin P.N → ℝ) : Equiv.Perm (Fin P.N) :=
  Tuple.sortDesc (fun k : Fin P.N ↦ ubar k / If k)

/-- The sorted ratio sequence $m \mapsto \bar{u}_{\sigma(m)} / I^f_{\sigma(m)}$ is antitone. -/
lemma antitone_sortedRatio (P : GameParams) (ubar If : Fin P.N → ℝ) :
    Antitone (fun m : Fin P.N ↦
      ubar (ratioPerm P ubar If m) / If (ratioPerm P ubar If m)) :=
  Tuple.antitone_sortDesc (fun k : Fin P.N ↦ ubar k / If k)

/-- Canonical bang-bang action at sorted breakpoint $r \in \{0, \dots, N\}$, assigning $u_M$ to the
first $r$ sorted indices and $u_m$ to the remaining $N - r$ indices. -/
noncomputable def breakpointAction (P : GameParams) (ubar If : Fin P.N → ℝ)
    (r : Fin (P.N + 1)) (k : Fin P.N) : ℝ :=
  if ((ratioPerm P ubar If).symm k).val < r.val then P.u_M else P.u_m

/-- Every `breakpointAction` belongs to `ExtremeActionSpace P`. -/
lemma breakpointAction_mem_extremeActionSpace (P : GameParams) (ubar If : Fin P.N → ℝ)
    (r : Fin (P.N + 1)) :
    breakpointAction P ubar If r ∈ ExtremeActionSpace P := by
  intro k
  dsimp [breakpointAction]
  split_ifs <;> simp

/-- Every `breakpointAction` belongs to `ActionSpace P`. -/
lemma breakpointAction_mem_actionSpace (P : GameParams) (ubar If : Fin P.N → ℝ)
    (r : Fin (P.N + 1)) :
    breakpointAction P ubar If r ∈ ActionSpace P :=
  extremeActionSpace_subset_actionSpace P (breakpointAction_mem_extremeActionSpace P ubar If r)

/-- Breakpoint exposure $B_r = r \sum_{k=0}^{N-1} u^{(r)}_k I^f_k$ for $r \in \{0, \dots, N\}$. -/
noncomputable def lpBreakpoint (P : GameParams) (ubar If : Fin P.N → ℝ)
    (r : Fin (P.N + 1)) : ℝ :=
  P.r * ∑ k : Fin P.N, breakpointAction P ubar If r k * If k

/-- At $r = 0$, `breakpointAction` evaluates to $u_m$ at every step $k$. -/
@[simp]
lemma breakpointAction_zero_apply (P : GameParams) (ubar If : Fin P.N → ℝ) (k : Fin P.N) :
    breakpointAction P ubar If 0 k = P.u_m := by
  simp [breakpointAction]

/-- At $r = 0$, `breakpointAction` equals the constant vector $u_m$. -/
lemma breakpointAction_zero (P : GameParams) (ubar If : Fin P.N → ℝ) :
    breakpointAction P ubar If 0 = fun _ ↦ P.u_m :=
  funext (breakpointAction_zero_apply P ubar If)

/-- At $r = N$, `breakpointAction` evaluates to $u_M$ at every step $k$. -/
@[simp]
lemma breakpointAction_last_apply (P : GameParams) (ubar If : Fin P.N → ℝ) (k : Fin P.N) :
    breakpointAction P ubar If (Fin.last P.N) k = P.u_M := by
  simp [breakpointAction]

/-- At $r = N$, `breakpointAction` equals the constant vector $u_M$. -/
lemma breakpointAction_last (P : GameParams) (ubar If : Fin P.N → ℝ) :
    breakpointAction P ubar If (Fin.last P.N) = fun _ ↦ P.u_M :=
  funext (breakpointAction_last_apply P ubar If)

/-- Left endpoint identity $B_0 = A_m$. -/
@[simp]
lemma lpBreakpoint_zero (P : GameParams) (ubar If : Fin P.N → ℝ) :
    lpBreakpoint P ubar If 0 = A_min P If := by
  simp [lpBreakpoint, A_min_def, ← Finset.mul_sum, mul_assoc]

/-- Right endpoint identity $B_N = A_M$. -/
@[simp]
lemma lpBreakpoint_last (P : GameParams) (ubar If : Fin P.N → ℝ) :
    lpBreakpoint P ubar If (Fin.last P.N) = A_max P If := by
  simp [lpBreakpoint, A_max_def, ← Finset.mul_sum, mul_assoc]

private lemma breakpointAction_succ_eq_update (P : GameParams) (ubar If : Fin P.N → ℝ)
    (m : Fin P.N) :
    breakpointAction P ubar If m.succ =
      Function.update (breakpointAction P ubar If m.castSucc) (ratioPerm P ubar If m) P.u_M := by
  classical
  ext k
  by_cases hk : k = ratioPerm P ubar If m
  · subst hk
    rw [Function.update_self]
    simp [breakpointAction]
  · rw [Function.update_of_ne hk]
    have hne : ((ratioPerm P ubar If).symm k).val ≠ m.val := fun heq ↦
      hk ((ratioPerm P ubar If).symm_apply_eq.mp (Fin.ext heq))
    dsimp only [breakpointAction]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2; omega
    · exfalso; simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2; omega
    · rfl

private lemma breakpointAction_apply_perm_self (P : GameParams) (ubar If : Fin P.N → ℝ)
    (m : Fin P.N) :
    breakpointAction P ubar If m.castSucc (ratioPerm P ubar If m) = P.u_m := by
  simp [breakpointAction]

/-- Consecutive breakpoint spacing $B_{m+1} - B_m = r (u_M - u_m) I^f_{\sigma(m)}$. -/
lemma lpBreakpoint_succ_sub (P : GameParams) (ubar If : Fin P.N → ℝ) (m : Fin P.N) :
    lpBreakpoint P ubar If m.succ - lpBreakpoint P ubar If m.castSucc =
      P.r * (P.u_M - P.u_m) * If (ratioPerm P ubar If m) := by
  rw [lpBreakpoint, lpBreakpoint, breakpointAction_succ_eq_update,
    sum_update_mul _ If (ratioPerm P ubar If m) P.u_M, breakpointAction_apply_perm_self]
  ring

/-- Strict monotonicity $B_0 < B_1 < \dots < B_N$ of `lpBreakpoint` whenever $I^f_k > 0$. -/
lemma strictMono_lpBreakpoint (P : GameParams) (ubar : Fin P.N → ℝ) {If : Fin P.N → ℝ}
    (hIf : ∀ k, 0 < If k) :
    StrictMono (lpBreakpoint P ubar If) := by
  refine strictMono_of_lt_succ fun m ↦ ?_
  have hdiff := lpBreakpoint_succ_sub P ubar If m
  have hpos := mul_pos (mul_pos P.hr (sub_pos.mpr P.hu_lt)) (hIf (ratioPerm P ubar If m))
  linarith

private lemma Icc_lpBreakpoint_subset (P : GameParams) (ubar : Fin P.N → ℝ) {If : Fin P.N → ℝ}
    (hIf : ∀ k, 0 < If k) {r₁ r₂ : Fin (P.N + 1)} :
    Icc (lpBreakpoint P ubar If r₁) (lpBreakpoint P ubar If r₂) ⊆
      Icc (A_min P If) (A_max P If) := by
  intro x hx
  have hmon := (strictMono_lpBreakpoint P ubar hIf).monotone
  exact ⟨lpBreakpoint_zero P ubar If ▸ le_trans (hmon (Fin.zero_le _)) hx.1,
    lpBreakpoint_last P ubar If ▸ le_trans hx.2 (hmon (Fin.le_last _))⟩

/-- Slope $-\bar{u}_{\sigma(m)} / (r I^f_{\sigma(m)})$ of `lpValueReal` on the $m$-th breakpoint
interval $[B_m, B_{m+1}]$. -/
noncomputable def lpPieceSlope (P : GameParams) (ubar If : Fin P.N → ℝ) (m : Fin P.N) : ℝ :=
  -ubar (ratioPerm P ubar If m) / (P.r * If (ratioPerm P ubar If m))

/-- Intercept of the $m$-th supporting affine piece of `lpValueReal`. -/
noncomputable def lpPieceIntercept (P : GameParams) (ubar If : Fin P.N → ℝ) (m : Fin P.N) : ℝ :=
  (-∑ k : Fin P.N, breakpointAction P ubar If m.castSucc k * ubar k) -
    lpPieceSlope P ubar If m * lpBreakpoint P ubar If m.castSucc

/-- The affine piece slopes `lpPieceSlope P ubar If` are non-decreasing (`Monotone`) in $m$. -/
lemma monotone_lpPieceSlope (P : GameParams) (ubar : Fin P.N → ℝ) {If : Fin P.N → ℝ}
    (hIf : ∀ k, 0 < If k) :
    Monotone (lpPieceSlope P ubar If) := by
  intro m₁ m₂ hm
  have hant := antitone_sortedRatio P ubar If hm
  have hr : P.r ≠ 0 := ne_of_gt P.hr
  have h1 : lpPieceSlope P ubar If m₁ =
      -(ubar (ratioPerm P ubar If m₁) / If (ratioPerm P ubar If m₁)) / P.r := by
    dsimp [lpPieceSlope]; field_simp [hr, ne_of_gt (hIf _)]
  have h2 : lpPieceSlope P ubar If m₂ =
      -(ubar (ratioPerm P ubar If m₂) / If (ratioPerm P ubar If m₂)) / P.r := by
    dsimp [lpPieceSlope]; field_simp [hr, ne_of_gt (hIf _)]
  rw [h1, h2]
  exact div_le_div_of_nonneg_right (neg_le_neg hant) (le_of_lt P.hr)

private lemma lagrangian_gap_eq {P : GameParams} (ubar : Fin P.N → ℝ) {If : Fin P.N → ℝ}
    (hIf : ∀ k, 0 < If k) (m : Fin P.N) {A : ℝ} {v : Fin P.N → ℝ}
    (hv : v ∈ feasibleAt P If A) :
    (-∑ k : Fin P.N, v k * ubar k) -
        (lpPieceIntercept P ubar If m + lpPieceSlope P ubar If m * A) =
      ∑ j : Fin P.N,
        (breakpointAction P ubar If m.castSucc (ratioPerm P ubar If j) -
            v (ratioPerm P ubar If j)) *
          (ubar (ratioPerm P ubar If j) / If (ratioPerm P ubar If j) -
            ubar (ratioPerm P ubar If m) / If (ratioPerm P ubar If m)) *
          If (ratioPerm P ubar If j) := by
  set σ := ratioPerm P ubar If
  set u₀ := breakpointAction P ubar If m.castSucc
  set lam := ubar (σ m) / If (σ m)
  have hr_ne : P.r ≠ 0 := ne_of_gt P.hr
  have hslope : lpPieceSlope P ubar If m = -lam / P.r := by
    dsimp [lpPieceSlope, lam, σ]; field_simp [hr_ne, ne_of_gt (hIf (σ m))]
  have hsum_u₀ : ∑ k : Fin P.N, u₀ k * If k = lpBreakpoint P ubar If m.castSucc / P.r := by
    dsimp [lpBreakpoint, u₀]; field_simp [hr_ne]
  have hlhs : (-∑ k : Fin P.N, v k * ubar k) -
      (lpPieceIntercept P ubar If m + lpPieceSlope P ubar If m * A) =
      (∑ k : Fin P.N, (u₀ k - v k) * ubar k) -
        lam * ∑ k : Fin P.N, (u₀ k - v k) * If k := by
    dsimp [lpPieceIntercept]
    rw [hslope]
    simp only [sub_mul, Finset.sum_sub_distrib, hsum_u₀, hv.2]
    dsimp [u₀]; ring
  rw [hlhs, ← Equiv.sum_comp σ (fun k ↦ (u₀ k - v k) * ubar k),
    ← Equiv.sum_comp σ (fun k ↦ (u₀ k - v k) * If k), Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hIfj : If (σ j) ≠ 0 := ne_of_gt (hIf (σ j))
  field_simp [hIfj]

private lemma lagrangian_term_nonneg {P : GameParams} (ubar : Fin P.N → ℝ) {If : Fin P.N → ℝ}
    (hIf : ∀ k, 0 < If k) (m j : Fin P.N) {v : Fin P.N → ℝ} (hv_box : v ∈ ActionSpace P) :
    0 ≤ (breakpointAction P ubar If m.castSucc (ratioPerm P ubar If j) -
          v (ratioPerm P ubar If j)) *
        (ubar (ratioPerm P ubar If j) / If (ratioPerm P ubar If j) -
          ubar (ratioPerm P ubar If m) / If (ratioPerm P ubar If m)) *
        If (ratioPerm P ubar If j) := by
  set σ := ratioPerm P ubar If
  refine mul_nonneg ?_ (le_of_lt (hIf (σ j)))
  by_cases hlt : j.val < m.val
  · have hu₀ : breakpointAction P ubar If m.castSucc (σ j) = P.u_M := by
      simp [breakpointAction, σ, hlt]
    rw [hu₀]
    exact mul_nonneg (sub_nonneg.mpr (hv_box (σ j)).2)
      (sub_nonneg.mpr (antitone_sortedRatio P ubar If (le_of_lt hlt)))
  · have hu₀ : breakpointAction P ubar If m.castSucc (σ j) = P.u_m := by
      simp [breakpointAction, σ, hlt]
    rw [hu₀]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hv_box (σ j)).1)
      (sub_nonpos.mpr (antitone_sortedRatio P ubar If (le_of_not_gt hlt)))

/-- Global affine lower bound: every supporting line `lpPieceIntercept m + lpPieceSlope m * A`
lies at or below `lpValueReal P ubar If A` on `[A_min P If, A_max P If]`. -/
lemma lpPieceAffine_le_lpValueReal (P : GameParams) (ubar : Fin P.N → ℝ) {If : Fin P.N → ℝ}
    (hIf : ∀ k, 0 < If k) (m : Fin P.N) {A : ℝ} (hA : A ∈ Icc (A_min P If) (A_max P If)) :
    lpPieceIntercept P ubar If m + lpPieceSlope P ubar If m * A ≤ lpValueReal P ubar If A := by
  obtain ⟨v, hv_fe, _, hv_val⟩ :=
    exists_isMinOn_feasibleAt ubar ((feasibleAt_nonempty_iff P hIf A).mpr hA)
  rw [← hv_val, ← sub_nonneg, lagrangian_gap_eq ubar hIf m hv_fe]
  exact Finset.sum_nonneg fun j _ ↦ lagrangian_term_nonneg ubar hIf m j hv_fe.1

/-- Exact affine formula on each breakpoint subinterval: for $m \in \{0, \dots, N-1\}$ and
$A \in [B_m, B_{m+1}]$, `lpValueReal P ubar If A` equals
`lpPieceIntercept P ubar If m + lpPieceSlope P ubar If m * A`. -/
theorem lpValueReal_eq_affine_on_Icc (P : GameParams) (ubar : Fin P.N → ℝ) {If : Fin P.N → ℝ}
    (hIf : ∀ k, 0 < If k) (m : Fin P.N) {A : ℝ}
    (hA : A ∈ Icc (lpBreakpoint P ubar If m.castSucc) (lpBreakpoint P ubar If m.succ)) :
    lpValueReal P ubar If A = lpPieceIntercept P ubar If m + lpPieceSlope P ubar If m * A := by
  set σ := ratioPerm P ubar If
  set B := lpBreakpoint P ubar If
  have hr_ne : P.r ≠ 0 := ne_of_gt P.hr
  have hIfm_pos : 0 < If (σ m) := hIf (σ m)
  have hIfm_ne : If (σ m) ≠ 0 := ne_of_gt hIfm_pos
  have hden_pos : 0 < P.r * If (σ m) := mul_pos P.hr hIfm_pos
  set x : ℝ := P.u_m + (A - B m.castSucc) / (P.r * If (σ m))
  have hx_mem : x ∈ Icc P.u_m P.u_M := by
    refine ⟨?_, ?_⟩
    · have h0 := div_nonneg (sub_nonneg.mpr hA.1) (le_of_lt hden_pos); linarith
    · have hdiv : (A - B m.castSucc) / (P.r * If (σ m)) ≤ P.u_M - P.u_m := by
        rw [div_le_iff₀ hden_pos]
        linarith [hA.2, lpBreakpoint_succ_sub P ubar If m]
      linarith
  set uA := Function.update (breakpointAction P ubar If m.castSucc) (σ m) x
  have huA_fe : uA ∈ feasibleAt P If A := by
    refine ⟨update_mem_actionSpace (breakpointAction_mem_actionSpace P ubar If m.castSucc)
      (σ m) hx_mem, ?_⟩
    dsimp [uA]
    rw [sum_update_mul _ If (σ m) x, breakpointAction_apply_perm_self]
    have hB0 : ∑ k : Fin P.N, breakpointAction P ubar If m.castSucc k * If k =
        B m.castSucc / P.r := by dsimp [B, lpBreakpoint]; field_simp [hr_ne]
    rw [hB0]; dsimp [x]; field_simp [hr_ne, hIfm_ne]; ring
  have huA_cost : -∑ k : Fin P.N, uA k * ubar k =
      lpPieceIntercept P ubar If m + lpPieceSlope P ubar If m * A := by
    dsimp [uA, lpPieceIntercept, lpPieceSlope, x, B]
    rw [sum_update_mul _ ubar (σ m) _, breakpointAction_apply_perm_self]
    dsimp [σ]; field_simp [hr_ne, hIfm_ne]; ring
  refine le_antisymm ?_
    (lpPieceAffine_le_lpValueReal P ubar hIf m (Icc_lpBreakpoint_subset P ubar hIf hA))
  exact huA_cost ▸ lpValueReal_le_of_mem_feasibleAt ubar huA_fe

/-- Every $A \in [A_m, A_M]$ lies in at least one breakpoint interval $[B_m, B_{m+1}]$. -/
lemma exists_mem_Icc_lpBreakpoint (P : GameParams) (ubar : Fin P.N → ℝ) {If : Fin P.N → ℝ}
    (hIf : ∀ k, 0 < If k) {A : ℝ} (hA : A ∈ Icc (A_min P If) (A_max P If)) :
    ∃ m : Fin P.N, A ∈ Icc (lpBreakpoint P ubar If m.castSucc) (lpBreakpoint P ubar If m.succ) := by
  set B := lpBreakpoint P ubar If
  have hB0 : B 0 = A_min P If := lpBreakpoint_zero P ubar If
  have hBN : B (Fin.last P.N) = A_max P If := lpBreakpoint_last P ubar If
  rcases eq_or_lt_of_le hA.2 with rfl | hlt
  · let m : Fin P.N := ⟨P.N - 1, Nat.sub_lt P.hN zero_lt_one⟩
    have hsucc : m.succ = Fin.last P.N := Fin.ext (by simp [m]; have := P.hN; omega)
    have hle : B m.castSucc ≤ B m.succ :=
      (strictMono_lpBreakpoint P ubar hIf).monotone (le_of_lt Fin.castSucc_lt_succ)
    exact ⟨m, by rwa [hsucc, hBN] at hle, by rw [hsucc, hBN]⟩
  · have hAN : A < B (Fin.last P.N) := hBN.symm ▸ hlt
    let hex : ∃ n, ∃ hn : n < P.N + 1, A < B ⟨n, hn⟩ := ⟨P.N, Nat.lt_succ_self P.N, hAN⟩
    let n₀ := Nat.find hex
    obtain ⟨hn₀_lt, hA_lt⟩ := Nat.find_spec hex
    have hn₀_pos : 0 < n₀ := by
      by_contra h0
      have hA0 : A < B 0 := by convert hA_lt using 2; exact Fin.ext (Nat.eq_zero_of_not_pos h0).symm
      linarith [hA.1, hB0]
    let m : Fin P.N := ⟨n₀ - 1, by omega⟩
    refine ⟨m, ?_, ?_⟩
    · by_contra hnot
      push Not at hnot
      exact Nat.find_min hex (m := n₀ - 1) (by omega) ⟨by omega, hnot⟩
    · have hsucc : m.succ = ⟨n₀, hn₀_lt⟩ := Fin.ext (by simp [m]; omega)
      exact le_of_lt (hsucc ▸ hA_lt)

private lemma lpValueReal_eq_sup'_affine (P : GameParams) (ubar : Fin P.N → ℝ) {If : Fin P.N → ℝ}
    (hIf : ∀ k, 0 < If k) {A : ℝ} (hA : A ∈ Icc (A_min P If) (A_max P If)) :
    lpValueReal P ubar If A =
      Finset.univ.sup' (finUnivNonempty P)
        (fun m : Fin P.N ↦ lpPieceIntercept P ubar If m + lpPieceSlope P ubar If m * A) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨m, hm⟩ := exists_mem_Icc_lpBreakpoint P ubar hIf hA
    rw [lpValueReal_eq_affine_on_Icc P ubar hIf m hm]
    exact Finset.le_sup'
      (fun k : Fin P.N ↦ lpPieceIntercept P ubar If k + lpPieceSlope P ubar If k * A)
      (Finset.mem_univ m)
  · rw [Finset.sup'_le_iff]
    exact fun m _ ↦ lpPieceAffine_le_lpValueReal P ubar hIf m hA

/-- On $[A_m, A_M]$, `lpValue P ubar If A` coincides with
`(lpValueReal P ubar If A : WithTop ℝ)`. -/
lemma lpValue_eq_coe_lpValueReal (P : GameParams) (ubar : Fin P.N → ℝ) {If : Fin P.N → ℝ}
    (hIf : ∀ k, 0 < If k) {A : ℝ} (hA : A ∈ Icc (A_min P If) (A_max P If)) :
    lpValue P ubar If A = (lpValueReal P ubar If A : WithTop ℝ) :=
  lpValue_of_nonempty ubar ((feasibleAt_nonempty_iff P hIf A).mpr hA)

/-- Exact `⊤`-domain characterization: `lpValue P ubar If A = ⊤` if and only if
$A \notin [A_m, A_M]$. -/
theorem lpValue_eq_top_iff (P : GameParams) (ubar : Fin P.N → ℝ) {If : Fin P.N → ℝ}
    (hIf : ∀ k, 0 < If k) (A : ℝ) :
    lpValue P ubar If A = ⊤ ↔ A ∉ Icc (A_min P If) (A_max P If) := by
  by_cases hA : A ∈ Icc (A_min P If) (A_max P If)
  · simp [lpValue_eq_coe_lpValueReal P ubar hIf hA, hA]
  · simp [lpValue_of_not_nonempty ubar (mt (feasibleAt_nonempty_iff P hIf A).mp hA), hA]

/-- Continuity of `lpValueReal P ubar If` on $[A_m, A_M]$. -/
theorem continuousOn_lpValueReal (P : GameParams) (ubar : Fin P.N → ℝ) {If : Fin P.N → ℝ}
    (hIf : ∀ k, 0 < If k) :
    ContinuousOn (lpValueReal P ubar If) (Icc (A_min P If) (A_max P If)) := by
  have hcont : Continuous (fun A : ℝ ↦
      Finset.univ.sup' (finUnivNonempty P)
        (fun m : Fin P.N ↦ lpPieceIntercept P ubar If m + lpPieceSlope P ubar If m * A)) :=
    continuous_finset_sup'_local Finset.univ (finUnivNonempty P)
      (fun m : Fin P.N ↦ fun A : ℝ ↦ lpPieceIntercept P ubar If m + lpPieceSlope P ubar If m * A)
      fun _ _ ↦ continuous_const.add (continuous_const.mul continuous_id)
  exact hcont.continuousOn.congr fun A hA ↦ lpValueReal_eq_sup'_affine P ubar hIf hA

/-- Antitonicity (non-increasing property) of `lpValueReal P ubar If` on $[A_m, A_M]$ when
$\bar{u}_k > 0$ and $I^f_k > 0$ for all $k$. -/
theorem antitoneOn_lpValueReal (P : GameParams) {ubar If : Fin P.N → ℝ}
    (hubar : ∀ k, 0 < ubar k) (hIf : ∀ k, 0 < If k) :
    AntitoneOn (lpValueReal P ubar If) (Icc (A_min P If) (A_max P If)) := by
  intro A₁ hA₁ A₂ hA₂ hle
  rw [lpValueReal_eq_sup'_affine P ubar hIf hA₁, lpValueReal_eq_sup'_affine P ubar hIf hA₂,
    Finset.sup'_le_iff]
  intro m _
  have hsl : lpPieceSlope P ubar If m ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt (hubar _)))
      (le_of_lt (mul_pos P.hr (hIf _)))
  have hline : lpPieceIntercept P ubar If m + lpPieceSlope P ubar If m * A₂ ≤
      lpPieceIntercept P ubar If m + lpPieceSlope P ubar If m * A₁ := by
    linarith [mul_le_mul_of_nonpos_left hle hsl]
  exact le_trans hline (Finset.le_sup'
    (fun k : Fin P.N ↦ lpPieceIntercept P ubar If k + lpPieceSlope P ubar If k * A₁)
    (Finset.mem_univ m))

/-- Convexity of `lpValueReal P ubar If` on $[A_m, A_M]$. -/
theorem convexOn_lpValueReal (P : GameParams) (ubar : Fin P.N → ℝ) {If : Fin P.N → ℝ}
    (hIf : ∀ k, 0 < If k) :
    ConvexOn ℝ (Icc (A_min P If) (A_max P If)) (lpValueReal P ubar If) := by
  refine ⟨convex_Icc _ _, fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ ?_⟩
  have hcomb_mem : a • A₁ + b • A₂ ∈ Icc (A_min P If) (A_max P If) :=
    convex_Icc _ _ hA₁ hA₂ ha hb hab
  simp only [smul_eq_mul] at hcomb_mem ⊢
  rw [lpValueReal_eq_sup'_affine P ubar hIf hcomb_mem, Finset.sup'_le_iff]
  intro m _
  have h1 := lpPieceAffine_le_lpValueReal P ubar hIf m hA₁
  have h2 := lpPieceAffine_le_lpValueReal P ubar hIf m hA₂
  have hlin : lpPieceIntercept P ubar If m + lpPieceSlope P ubar If m * (a * A₁ + b * A₂) =
      a * (lpPieceIntercept P ubar If m + lpPieceSlope P ubar If m * A₁) +
        b * (lpPieceIntercept P ubar If m + lpPieceSlope P ubar If m * A₂) := by
    calc lpPieceIntercept P ubar If m + lpPieceSlope P ubar If m * (a * A₁ + b * A₂)
        = (a + b) * lpPieceIntercept P ubar If m +
            lpPieceSlope P ubar If m * (a * A₁ + b * A₂) := by rw [hab, one_mul]
      _ = _ := by ring
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- Structural and analytical properties of the parametric linear-program value function:
infeasibility (`⊤`) outside $[A_m, A_M]$, and continuity, antitonicity, convexity, and $N$-piece
sorted-breakpoint piecewise affinity on $[A_m, A_M]$. -/
theorem lpValue_properties (P : GameParams) {ubar If : Fin P.N → ℝ}
    (hubar : ∀ k, 0 < ubar k) (hIf : ∀ k, 0 < If k) :
    (∀ A : ℝ, lpValue P ubar If A = ⊤ ↔ A ∉ Icc (A_min P If) (A_max P If)) ∧
      ContinuousOn (lpValueReal P ubar If) (Icc (A_min P If) (A_max P If)) ∧
      AntitoneOn (lpValueReal P ubar If) (Icc (A_min P If) (A_max P If)) ∧
      ConvexOn ℝ (Icc (A_min P If) (A_max P If)) (lpValueReal P ubar If) ∧
      ∃ (B : Fin (P.N + 1) → ℝ) (c s : Fin P.N → ℝ),
        B 0 = A_min P If ∧
        B (Fin.last P.N) = A_max P If ∧
        StrictMono B ∧
        Monotone s ∧
        ∀ (m : Fin P.N) (A : ℝ), A ∈ Icc (B m.castSucc) (B m.succ) →
          lpValueReal P ubar If A = c m + s m * A :=
  ⟨lpValue_eq_top_iff P ubar hIf,
    continuousOn_lpValueReal P ubar hIf,
    antitoneOn_lpValueReal P hubar hIf,
    convexOn_lpValueReal P ubar hIf,
    ⟨lpBreakpoint P ubar If, lpPieceIntercept P ubar If, lpPieceSlope P ubar If,
      lpBreakpoint_zero P ubar If, lpBreakpoint_last P ubar If,
      strictMono_lpBreakpoint P ubar hIf, monotone_lpPieceSlope P ubar hIf,
      fun m _ hA ↦ lpValueReal_eq_affine_on_Icc P ubar hIf m hA⟩⟩

/-! ### Breakpoint Minimizer Uniqueness, Cardinality Bound, and Threshold Algorithm -/

/-- Candidate threshold strategy $u^{\lambda'}$ assigning $u_M$ when $\bar{u}_k / I^f_k > \lambda'$
and $u_m$ when $\bar{u}_k / I^f_k \le \lambda'$. -/
noncomputable def thresholdStrategy (P : GameParams) (ubar If : Fin P.N → ℝ)
    (lam : ℝ) (k : Fin P.N) : ℝ := by
  classical
  exact if lam < ubar k / If k then P.u_M else P.u_m

/-- Above the threshold ($\lambda' < \bar{u}_k / I^f_k$), `thresholdStrategy` takes value $u_M$. -/
@[simp]
lemma thresholdStrategy_of_lt (P : GameParams) (ubar If : Fin P.N → ℝ) {lam : ℝ} {k : Fin P.N}
    (h : lam < ubar k / If k) :
    thresholdStrategy P ubar If lam k = P.u_M := by
  classical
  simp [thresholdStrategy, h]

/-- At or below the threshold ($\bar{u}_k / I^f_k \le \lambda'$), `thresholdStrategy` takes value
$u_m$. -/
@[simp]
lemma thresholdStrategy_of_le (P : GameParams) (ubar If : Fin P.N → ℝ) {lam : ℝ} {k : Fin P.N}
    (h : ubar k / If k ≤ lam) :
    thresholdStrategy P ubar If lam k = P.u_m := by
  classical
  simp [thresholdStrategy, not_lt_of_ge h]

/-- Every `thresholdStrategy` belongs to `ExtremeActionSpace P`. -/
lemma thresholdStrategy_mem_extremeActionSpace (P : GameParams) (ubar If : Fin P.N → ℝ)
    (lam : ℝ) :
    thresholdStrategy P ubar If lam ∈ ExtremeActionSpace P := by
  intro k
  rcases le_or_gt (ubar k / If k) lam with hle | hlt
  · exact Or.inl (thresholdStrategy_of_le P ubar If hle)
  · exact Or.inr (thresholdStrategy_of_lt P ubar If hlt)

/-- Every `thresholdStrategy` belongs to `ActionSpace P`. -/
lemma thresholdStrategy_mem_actionSpace (P : GameParams) (ubar If : Fin P.N → ℝ) (lam : ℝ) :
    thresholdStrategy P ubar If lam ∈ ActionSpace P :=
  extremeActionSpace_subset_actionSpace P
    (thresholdStrategy_mem_extremeActionSpace P ubar If lam)

/-- Finite candidate threshold grid $\Lambda = \{\bar{u}_k / I^f_k : k = 0, \dots, N-1\} \cup
\{0\}$. -/
noncomputable def thresholdGrid (P : GameParams) (ubar If : Fin P.N → ℝ) : Set ℝ :=
  Set.range (fun k : Fin P.N ↦ ubar k / If k) ∪ {0}

/-- Definitional equality for `thresholdGrid`. -/
lemma thresholdGrid_def (P : GameParams) (ubar If : Fin P.N → ℝ) :
    thresholdGrid P ubar If = Set.range (fun k : Fin P.N ↦ ubar k / If k) ∪ {0} := by
  rfl

/-- Zero always belongs to `thresholdGrid P ubar If`. -/
@[simp]
lemma zero_mem_thresholdGrid (P : GameParams) (ubar If : Fin P.N → ℝ) :
    (0 : ℝ) ∈ thresholdGrid P ubar If :=
  Or.inr rfl

/-- Every ratio $\bar{u}_k / I^f_k$ belongs to `thresholdGrid P ubar If`. -/
lemma ratio_mem_thresholdGrid (P : GameParams) (ubar If : Fin P.N → ℝ) (k : Fin P.N) :
    ubar k / If k ∈ thresholdGrid P ubar If :=
  Or.inl ⟨k, rfl⟩

/-- `thresholdGrid P ubar If` is finite and has cardinality at most $N + 1$. -/
lemma finite_and_ncard_thresholdGrid_le (P : GameParams) (ubar If : Fin P.N → ℝ) :
    (thresholdGrid P ubar If).Finite ∧ (thresholdGrid P ubar If).ncard ≤ P.N + 1 := by
  have hfin : (Set.range (fun k : Fin P.N ↦ ubar k / If k)).Finite := Set.finite_range _
  refine ⟨hfin.union (Set.finite_singleton 0), ?_⟩
  rw [thresholdGrid_def]
  have hr := ncard_range_le_card (fun k : Fin P.N ↦ ubar k / If k)
  have hu := Set.ncard_union_le (Set.range (fun k : Fin P.N ↦ ubar k / If k)) {0}
  simp only [Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin] at hr hu
  omega

private lemma eq_breakpointAction_of_isMinOn_auxCost (P : GameParams) {b : ℝ} (hb : 0 < b)
    (ubar : Fin P.N → ℝ) {If : Fin P.N → ℝ} (hIf : ∀ k, 0 < If k) {u : Fin P.N → ℝ}
    (hu : u ∈ ActionSpace P) (hmin : IsMinOn (auxCost P.r b ubar If) (ActionSpace P) u) :
    ∃ r : Fin (P.N + 1),
      u = breakpointAction P ubar If r ∧
        (∀ (h0 : 0 < r.val) (hN : r.val < P.N),
          ubar (ratioPerm P ubar If ⟨r.val, hN⟩) / If (ratioPerm P ubar If ⟨r.val, hN⟩) <
            ubar (ratioPerm P ubar If ⟨r.val - 1, by omega⟩) /
              If (ratioPerm P ubar If ⟨r.val - 1, by omega⟩)) := by
  set A : ℝ := P.r * ∑ k : Fin P.N, u k * If k
  obtain ⟨hA_mem, hA_min, hu_fe_min⟩ :=
    (isMinOn_auxCost_iff_composite P b ubar hIf hu).mp hmin
  have hr_ne : P.r ≠ 0 := ne_of_gt P.hr
  have hu_fe : u ∈ feasibleAt P If A := ⟨hu, by dsimp [A]; field_simp [hr_ne]⟩
  set B := lpBreakpoint P ubar If
  set σ := ratioPerm P ubar If
  obtain ⟨m₀, hm₀⟩ := exists_mem_Icc_lpBreakpoint P ubar hIf hA_mem
  have hnot_open : ¬ (B m₀.castSucc < A ∧ A < B m₀.succ) := by
    rintro ⟨h1, h2⟩
    refine not_isMinOn_open_of_exp_affine (a := -1) (d := 0)
      (c := lpPieceIntercept P ubar If m₀) (s := lpPieceSlope P ubar If m₀)
      hb (by norm_num) (Icc_lpBreakpoint_subset P ubar hIf) ?_ h1 h2 hA_min
    intro x hx
    rw [lpValueReal_eq_affine_on_Icc P ubar hIf m₀ hx]; ring_nf
  obtain ⟨r, hrA⟩ : ∃ r : Fin (P.N + 1), A = B r := by
    rcases eq_or_lt_of_le hm₀.1 with h1 | h1
    · exact ⟨m₀.castSucc, h1.symm⟩
    · rcases eq_or_lt_of_le hm₀.2 with h2 | h2
      · exact ⟨m₀.succ, h2⟩
      · exact absurd ⟨h1, h2⟩ hnot_open
  have hstrict_jump : ∀ (h0 : 0 < r.val) (hN : r.val < P.N),
      ubar (σ ⟨r.val, hN⟩) / If (σ ⟨r.val, hN⟩) <
        ubar (σ ⟨r.val - 1, by omega⟩) / If (σ ⟨r.val - 1, by omega⟩) := by
    intro h0 hN
    set mPrev : Fin P.N := ⟨r.val - 1, by omega⟩
    set mCurr : Fin P.N := ⟨r.val, hN⟩
    have hmPrev_succ : mPrev.succ = r := Fin.ext (by simp [mPrev, Nat.sub_add_cancel h0])
    have hmCurr_cast : mCurr.castSucc = r := Fin.ext (by simp [mCurr])
    have hle := antitone_sortedRatio P ubar If
      (show mPrev ≤ mCurr from Fin.le_iff_val_le_val.mpr (Nat.sub_le r.val 1))
    refine lt_of_le_of_ne hle fun heq_ratio ↦ ?_
    have hsl_eq : lpPieceSlope P ubar If mPrev = lpPieceSlope P ubar If mCurr := by
      have h1 : lpPieceSlope P ubar If mPrev = -(ubar (σ mPrev) / If (σ mPrev)) / P.r := by
        dsimp [lpPieceSlope, σ]; field_simp [hr_ne, ne_of_gt (hIf (σ mPrev))]
      have h2 : lpPieceSlope P ubar If mCurr = -(ubar (σ mCurr) / If (σ mCurr)) / P.r := by
        dsimp [lpPieceSlope, σ]; field_simp [hr_ne, ne_of_gt (hIf (σ mCurr))]
      rw [h1, h2, heq_ratio]
    have hBr_left : B r ∈ Icc (B mPrev.castSucc) (B mPrev.succ) := by
      rw [hmPrev_succ]
      exact ⟨(strictMono_lpBreakpoint P ubar hIf).monotone
        (hmPrev_succ ▸ le_of_lt Fin.castSucc_lt_succ), le_rfl⟩
    have hBr_right : B r ∈ Icc (B mCurr.castSucc) (B mCurr.succ) := by
      rw [hmCurr_cast]
      exact ⟨le_rfl, (strictMono_lpBreakpoint P ubar hIf).monotone
        (hmCurr_cast ▸ le_of_lt Fin.castSucc_lt_succ)⟩
    have hc_eq : lpPieceIntercept P ubar If mPrev = lpPieceIntercept P ubar If mCurr := by
      have hv1 := lpValueReal_eq_affine_on_Icc P ubar hIf mPrev hBr_left
      have hv2 := lpValueReal_eq_affine_on_Icc P ubar hIf mCurr hBr_right
      rw [hsl_eq] at hv1; linarith
    have hlt1 : B mPrev.castSucc < A := by
      rw [hrA, ← hmPrev_succ]
      exact strictMono_lpBreakpoint P ubar hIf Fin.castSucc_lt_succ
    have hlt2 : A < B mCurr.succ := by
      rw [hrA, ← hmCurr_cast]
      exact strictMono_lpBreakpoint P ubar hIf Fin.castSucc_lt_succ
    refine not_isMinOn_open_of_exp_affine (a := -1) (d := 0)
      (c := lpPieceIntercept P ubar If mCurr) (s := lpPieceSlope P ubar If mCurr)
      hb (by norm_num) (Icc_lpBreakpoint_subset P ubar hIf) ?_ hlt1 hlt2 hA_min
    intro x hx
    rcases le_or_gt x (B r) with hxl | hxr
    · rw [lpValueReal_eq_affine_on_Icc P ubar hIf mPrev ⟨hx.1, hmPrev_succ.symm ▸ hxl⟩,
        hc_eq, hsl_eq]
      ring_nf
    · rw [lpValueReal_eq_affine_on_Icc P ubar hIf mCurr ⟨hmCurr_cast.symm ▸ le_of_lt hxr, hx.2⟩]
      ring_nf
  refine ⟨r, ?_, hstrict_jump⟩
  by_cases hr0 : r.val = 0
  · rcases (show r = 0 from Fin.ext hr0) with rfl
    have hA0 : A = A_min P If := by dsimp [B] at hrA; rwa [lpBreakpoint_zero] at hrA
    rw [hA0, feasibleAt_A_min_eq_singleton P hIf, mem_singleton_iff] at hu_fe
    rw [hu_fe, breakpointAction_zero]
  · by_cases hrN : r.val = P.N
    · rcases (show r = Fin.last P.N from Fin.ext hrN) with rfl
      have hAN : A = A_max P If := by dsimp [B] at hrA; rwa [lpBreakpoint_last] at hrA
      rw [hAN, feasibleAt_A_max_eq_singleton P hIf, mem_singleton_iff] at hu_fe
      rw [hu_fe, breakpointAction_last]
    · have h0 : 0 < r.val := Nat.pos_of_ne_zero hr0
      have hN : r.val < P.N := lt_of_le_of_ne (Nat.lt_succ_iff.mp r.isLt) hrN
      have hjump := hstrict_jump h0 hN
      set mCurr : Fin P.N := ⟨r.val, hN⟩
      set mPrev : Fin P.N := ⟨r.val - 1, by omega⟩
      have hmCurr_cast : mCurr.castSucc = r := Fin.ext (by simp [mCurr])
      have hu_val : -∑ k : Fin P.N, u k * ubar k = lpValueReal P ubar If A :=
        (isMinOn_feasibleAt_iff_eq_lpValueReal ubar hu_fe).mp hu_fe_min
      have hBr_mem : A ∈ Icc (B mCurr.castSucc) (B mCurr.succ) := by
        rw [hrA, hmCurr_cast]
        exact ⟨le_rfl, (strictMono_lpBreakpoint P ubar hIf).monotone
          (hmCurr_cast ▸ le_of_lt Fin.castSucc_lt_succ)⟩
      have haff_val := lpValueReal_eq_affine_on_Icc P ubar hIf mCurr hBr_mem
      have hgap0 : ∑ j : Fin P.N,
          (breakpointAction P ubar If mCurr.castSucc (σ j) - u (σ j)) *
            (ubar (σ j) / If (σ j) - ubar (σ mCurr) / If (σ mCurr)) * If (σ j) = 0 := by
        have hgap := lagrangian_gap_eq ubar hIf mCurr hu_fe
        linarith [hu_val, haff_val, hgap]
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        lagrangian_term_nonneg ubar hIf mCurr j hu).mp hgap0
      have hleft_eq : ∀ j : Fin P.N, j.val < r.val →
          u (σ j) = breakpointAction P ubar If mCurr.castSucc (σ j) := by
        intro j hj
        have hrat_gt : ubar (σ mCurr) / If (σ mCurr) < ubar (σ j) / If (σ j) :=
          lt_of_lt_of_le hjump (antitone_sortedRatio P ubar If
            (show j ≤ mPrev by simp [Fin.le_iff_val_le_val, mPrev]; omega))
        have hpos_prod := mul_pos (sub_pos.mpr hrat_gt) (hIf (σ j))
        have hterm := hall0 j (Finset.mem_univ j)
        rw [mul_assoc] at hterm
        rcases mul_eq_zero.mp hterm with hdiff | hpos_zero
        · linarith
        · exact absurd hpos_zero (ne_of_gt hpos_prod)
      have hsum_eq : ∑ j : Fin P.N,
          (u (σ j) - breakpointAction P ubar If mCurr.castSucc (σ j)) * If (σ j) = 0 := by
        have h1 : ∑ k : Fin P.N, breakpointAction P ubar If mCurr.castSucc k * If k =
            A / P.r := by rw [hrA, hmCurr_cast]; dsimp [B, lpBreakpoint]; field_simp [hr_ne]
        rw [Equiv.sum_comp σ (fun k ↦ (u k - breakpointAction P ubar If mCurr.castSucc k) * If k)]
        simp only [sub_mul, Finset.sum_sub_distrib, hu_fe.2, h1, sub_self]
      have hnonneg_rem : ∀ j : Fin P.N,
          0 ≤ (u (σ j) - breakpointAction P ubar If mCurr.castSucc (σ j)) * If (σ j) := by
        intro j
        by_cases hj : j.val < r.val
        · rw [hleft_eq j hj, sub_self, zero_mul]
        · have hu0_m : breakpointAction P ubar If mCurr.castSucc (σ j) = P.u_m := by
            simp [breakpointAction, σ, mCurr, hj]
          rw [hu0_m]
          exact mul_nonneg (sub_nonneg.mpr (hu (σ j)).1) (le_of_lt (hIf (σ j)))
      have hall_rem := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg_rem j).mp hsum_eq
      rw [← hmCurr_cast]
      ext k
      obtain ⟨j, rfl⟩ := σ.surjective k
      rcases mul_eq_zero.mp (hall_rem j (Finset.mem_univ j)) with hdiff | hIf0
      · linarith
      · exact absurd hIf0 (ne_of_gt (hIf (σ j)))

/-- There are finitely many minimizers of `auxCost P.r b ubar If` in `ActionSpace P`, and their
cardinality is at most $N + 1$. -/
theorem ncard_minimizers_auxCost_le (P : GameParams) {b : ℝ} (hb : 0 < b)
    (ubar : Fin P.N → ℝ) {If : Fin P.N → ℝ} (hIf : ∀ k, 0 < If k) :
    {u ∈ ActionSpace P | IsMinOn (auxCost P.r b ubar If) (ActionSpace P) u}.Finite ∧
      {u ∈ ActionSpace P | IsMinOn (auxCost P.r b ubar If) (ActionSpace P) u}.ncard ≤ P.N + 1 := by
  have hsub : {u ∈ ActionSpace P | IsMinOn (auxCost P.r b ubar If) (ActionSpace P) u} ⊆
      Set.range (breakpointAction P ubar If) := by
    rintro u ⟨hu, hmin⟩
    obtain ⟨r, rfl, _⟩ := eq_breakpointAction_of_isMinOn_auxCost P hb ubar hIf hu hmin
    exact ⟨r, rfl⟩
  have hfin_range : (Set.range (breakpointAction P ubar If)).Finite := Set.finite_range _
  refine ⟨hfin_range.subset hsub, ?_⟩
  calc {u ∈ ActionSpace P | IsMinOn (auxCost P.r b ubar If) (ActionSpace P) u}.ncard
      ≤ (Set.range (breakpointAction P ubar If)).ncard := Set.ncard_le_ncard hsub hfin_range
    _ ≤ Nat.card (Fin (P.N + 1)) := ncard_range_le_card (breakpointAction P ubar If)
    _ = P.N + 1 := by simp

private lemma breakpointAction_eq_threshold_of_lt_N (P : GameParams) (ubar If : Fin P.N → ℝ)
    {r : Fin (P.N + 1)} (hrN : r.val < P.N)
    (hjump : ∀ (h0 : 0 < r.val) (hN : r.val < P.N),
      ubar (ratioPerm P ubar If ⟨r.val, hN⟩) / If (ratioPerm P ubar If ⟨r.val, hN⟩) <
        ubar (ratioPerm P ubar If ⟨r.val - 1, by omega⟩) /
          If (ratioPerm P ubar If ⟨r.val - 1, by omega⟩)) :
    ∃ k₀ : Fin P.N,
      thresholdStrategy P ubar If (ubar k₀ / If k₀) = breakpointAction P ubar If r := by
  set σ := ratioPerm P ubar If
  by_cases hr0 : r.val = 0
  · rcases (show r = 0 from Fin.ext hr0) with rfl
    let m0 : Fin P.N := ⟨0, P.hN⟩
    refine ⟨σ m0, funext fun k ↦ ?_⟩
    have hle : ubar k / If k ≤ ubar (σ m0) / If (σ m0) := by
      have hk := antitone_sortedRatio P ubar If
        (show m0 ≤ σ.symm k from Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
      simpa [σ, σ.apply_symm_apply] using hk
    rw [thresholdStrategy_of_le P ubar If hle, breakpointAction_zero]
  · have h0 : 0 < r.val := Nat.pos_of_ne_zero hr0
    have hjmp := hjump h0 hrN
    set mCurr : Fin P.N := ⟨r.val, hrN⟩
    set mPrev : Fin P.N := ⟨r.val - 1, by omega⟩
    refine ⟨σ mCurr, funext fun k ↦ ?_⟩
    set j := σ.symm k
    have hk_eq : ubar k / If k = ubar (σ j) / If (σ j) := by simp [j, σ]
    by_cases hj : j.val < r.val
    · have hgt : ubar (σ mCurr) / If (σ mCurr) < ubar k / If k := by
        rw [hk_eq]
        exact lt_of_lt_of_le hjmp (antitone_sortedRatio P ubar If
          (show j ≤ mPrev by simp [Fin.le_iff_val_le_val, mPrev]; omega))
      rw [thresholdStrategy_of_lt P ubar If hgt]
      simp [breakpointAction, σ, j, hj]
    · have hle : ubar k / If k ≤ ubar (σ mCurr) / If (σ mCurr) := by
        rw [hk_eq]
        exact antitone_sortedRatio P ubar If
          (show mCurr ≤ j by simp [Fin.le_iff_val_le_val, mCurr]; omega)
      rw [thresholdStrategy_of_le P ubar If hle]
      simp [breakpointAction, σ, j, hj]

/-- Threshold structure of optimal controls: for every minimizer $u \in U$ of `auxCost`, there
exists $\lambda' \in \mathbb{R}$ such that $\bar{u}_k / I^f_k \le \lambda' \implies u_k = u_m$ and
$\bar{u}_k / I^f_k > \lambda' \implies u_k = u_M$. -/
theorem exists_threshold_of_isMinOn_auxCost (P : GameParams) {b : ℝ} (hb : 0 < b)
    (ubar : Fin P.N → ℝ) {If : Fin P.N → ℝ} (hIf : ∀ k, 0 < If k) {u : Fin P.N → ℝ}
    (hu : u ∈ ActionSpace P) (hmin : IsMinOn (auxCost P.r b ubar If) (ActionSpace P) u) :
    ∃ lam : ℝ, ∀ k : Fin P.N,
      (ubar k / If k ≤ lam → u k = P.u_m) ∧ (lam < ubar k / If k → u k = P.u_M) := by
  obtain ⟨r, rfl, hjump⟩ := eq_breakpointAction_of_isMinOn_auxCost P hb ubar hIf hu hmin
  suffices hex : ∃ lam : ℝ, thresholdStrategy P ubar If lam = breakpointAction P ubar If r by
    obtain ⟨lam, hlam⟩ := hex
    exact ⟨lam, fun k ↦ hlam ▸
      ⟨thresholdStrategy_of_le P ubar If, thresholdStrategy_of_lt P ubar If⟩⟩
  by_cases hrN : r.val = P.N
  · rcases (show r = Fin.last P.N from Fin.ext hrN) with rfl
    set σ := ratioPerm P ubar If
    let mLast : Fin P.N := ⟨P.N - 1, Nat.sub_lt P.hN zero_lt_one⟩
    refine ⟨ubar (σ mLast) / If (σ mLast) - 1, funext fun k ↦ ?_⟩
    have hge : ubar (σ mLast) / If (σ mLast) ≤ ubar k / If k := by
      have hk := antitone_sortedRatio P ubar If
        (show σ.symm k ≤ mLast by simp only [Fin.le_iff_val_le_val, mLast]; omega)
      simpa [σ, σ.apply_symm_apply] using hk
    rw [thresholdStrategy_of_lt P ubar If (by linarith), breakpointAction_last]
  · obtain ⟨k₀, hk₀⟩ := breakpointAction_eq_threshold_of_lt_N P ubar If
      (lt_of_le_of_ne (Nat.lt_succ_iff.mp r.isLt) hrN) hjump
    exact ⟨ubar k₀ / If k₀, hk₀⟩

/-- Every minimizer $u \in U$ of `auxCost` (for $b > 0$, $\bar{u}_k > 0$, and $I^f_k > 0$) equals
`thresholdStrategy P ubar If lam` for some candidate threshold `lam ∈ thresholdGrid P ubar If`. -/
theorem mem_image_thresholdStrategy_of_isMinOn_auxCost (P : GameParams) {b : ℝ} (hb : 0 < b)
    {ubar If : Fin P.N → ℝ} (hubar : ∀ k, 0 < ubar k) (hIf : ∀ k, 0 < If k)
    {u : Fin P.N → ℝ} (hu : u ∈ ActionSpace P)
    (hmin : IsMinOn (auxCost P.r b ubar If) (ActionSpace P) u) :
    ∃ lam ∈ thresholdGrid P ubar If, thresholdStrategy P ubar If lam = u := by
  obtain ⟨r, rfl, hjump⟩ := eq_breakpointAction_of_isMinOn_auxCost P hb ubar hIf hu hmin
  by_cases hrN : r.val = P.N
  · rcases (show r = Fin.last P.N from Fin.ext hrN) with rfl
    refine ⟨0, zero_mem_thresholdGrid P ubar If, funext fun k ↦ ?_⟩
    rw [thresholdStrategy_of_lt P ubar If (div_pos (hubar k) (hIf k)), breakpointAction_last]
  · obtain ⟨k₀, hk₀⟩ := breakpointAction_eq_threshold_of_lt_N P ubar If
      (lt_of_le_of_ne (Nat.lt_succ_iff.mp r.isLt) hrN) hjump
    exact ⟨ubar k₀ / If k₀, ratio_mem_thresholdGrid P ubar If k₀, hk₀⟩

private lemma sInf_image_subset_eq {α : Type*} {f : α → ℝ} {S T : Set α} {x : α}
    (hTS : T ⊆ S) (hxT : x ∈ T) (hmin : IsMinOn f S x) :
    sInf (f '' S) = sInf (f '' T) := by
  have hS : IsLeast (f '' S) (f x) :=
    ⟨⟨x, hTS hxT, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact hmin hv⟩
  have hT : IsLeast (f '' T) (f x) :=
    ⟨⟨x, hxT, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact hmin (hTS hv)⟩
  rw [hS.csInf_eq, hT.csInf_eq]

/-- Exact finite-grid reduction for `auxCost`: the minimum of `auxCost` over the continuous box
`ActionSpace P` equals its minimum over `thresholdStrategy P ubar If '' thresholdGrid P ubar If`. -/
theorem sInf_auxCost_eq_sInf_thresholdGrid (P : GameParams) {b : ℝ} (hb : 0 < b)
    {ubar If : Fin P.N → ℝ} (hubar : ∀ k, 0 < ubar k) (hIf : ∀ k, 0 < If k) :
    sInf (auxCost P.r b ubar If '' ActionSpace P) =
      sInf (auxCost P.r b ubar If '' (thresholdStrategy P ubar If '' thresholdGrid P ubar If)) := by
  obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
    (isCompact_actionSpace P).exists_isMinOn (nonempty_actionSpace P)
      (continuous_auxCost P.r b ubar If).continuousOn
  obtain ⟨lamStar, hlam_mem, hlam_eq⟩ :=
    mem_image_thresholdStrategy_of_isMinOn_auxCost P hb hubar hIf huStar_mem huStar_min
  refine sInf_image_subset_eq ?_ ⟨lamStar, hlam_mem, hlam_eq⟩ huStar_min
  rintro _ ⟨lam, _, rfl⟩
  exact thresholdStrategy_mem_actionSpace P ubar If lam

/-- Exact finite-grid reduction for the original player cost `playerCost`: minimizing $J^i$ over
`ActionSpace P` has the same minimum value as minimizing $J^i(u^{\lambda'})$ over
$\lambda' \in \Lambda$. -/
theorem sInf_playerCost_eq_sInf_thresholdGrid (P : GameParams) {G s S0 : ℝ}
    (hG : 0 < G) (hs : 0 < s) (hS0 : 0 < S0)
    {ubar If : Fin P.N → ℝ} (hubar : ∀ k, 0 < ubar k) (hIf : ∀ k, 0 < If k) :
    sInf (playerCost G s P.r S0 ubar If '' ActionSpace P) =
      sInf (playerCost G s P.r S0 ubar If ''
        (thresholdStrategy P ubar If '' thresholdGrid P ubar If)) := by
  obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
    (isCompact_actionSpace P).exists_isMinOn (nonempty_actionSpace P)
      (continuous_auxCost P.r (S0 * G / s) ubar If).continuousOn
  obtain ⟨lamStar, hlam_mem, hlam_eq⟩ :=
    mem_image_thresholdStrategy_of_isMinOn_auxCost P (div_pos (mul_pos hS0 hG) hs)
      hubar hIf huStar_mem huStar_min
  refine sInf_image_subset_eq ?_ ⟨lamStar, hlam_mem, hlam_eq⟩
    ((isMinOn_playerCost_iff_isMinOn_auxCost hs ubar If uStar).mpr huStar_min)
  rintro _ ⟨lam, _, rfl⟩
  exact thresholdStrategy_mem_actionSpace P ubar If lam

/-- Any threshold $\lambda'$ minimizing $J^i(u^{\lambda'})$ over the finite grid $\Lambda$ yields
an exact global minimizer $u^{\lambda'}$ of $J^i$ over `ActionSpace P`. -/
theorem isMinOn_playerCost_of_isMinOn_thresholdGrid (P : GameParams)
    {G s S0 : ℝ} (hG : 0 < G) (hs : 0 < s) (hS0 : 0 < S0)
    {ubar If : Fin P.N → ℝ} (hubar : ∀ k, 0 < ubar k) (hIf : ∀ k, 0 < If k)
    {lam : ℝ} (hmin : IsMinOn
      (fun l : ℝ ↦ playerCost G s P.r S0 ubar If (thresholdStrategy P ubar If l))
      (thresholdGrid P ubar If) lam) :
    IsMinOn (playerCost G s P.r S0 ubar If) (ActionSpace P)
      (thresholdStrategy P ubar If lam) := by
  have hb : 0 < S0 * G / s := div_pos (mul_pos hS0 hG) hs
  obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
    (isCompact_actionSpace P).exists_isMinOn (nonempty_actionSpace P)
      (continuous_auxCost P.r (S0 * G / s) ubar If).continuousOn
  have hp_min := (isMinOn_playerCost_iff_isMinOn_auxCost hs ubar If uStar).mpr huStar_min
  obtain ⟨lamStar, hlamStar_mem, hlamStar_eq⟩ :=
    mem_image_thresholdStrategy_of_isMinOn_auxCost P hb hubar hIf huStar_mem huStar_min
  rw [isMinOn_iff] at hmin hp_min ⊢
  intro v hv
  have h1 := hmin lamStar hlamStar_mem
  rw [hlamStar_eq] at h1
  exact le_trans h1 (hp_min v hv)

/-! ### Monotonicity and Comparability Across Player Parameters -/

/-- Antitonicity of composite minimizers in $b$: if $b_1 < b_2$, $A_1 \in [A_m, A_M]$ minimizes
$-b_1 e^{-A} + f(A)$ on $[A_m, A_M]$, and $A_2 \in [A_m, A_M]$ minimizes $-b_2 e^{-A} + f(A)$ on
$[A_m, A_M]$, then $A_2 \le A_1$. -/
theorem composite_minimizer_antitone_in_b (P : GameParams) {b₁ b₂ : ℝ} (hb : b₁ < b₂)
    (ubar If : Fin P.N → ℝ) {A₁ A₂ : ℝ}
    (hA₁_mem : A₁ ∈ Icc (A_min P If) (A_max P If))
    (hA₁_min : IsMinOn (fun A ↦ -b₁ * Real.exp (-A) + lpValueReal P ubar If A)
      (Icc (A_min P If) (A_max P If)) A₁)
    (hA₂_mem : A₂ ∈ Icc (A_min P If) (A_max P If))
    (hA₂_min : IsMinOn (fun A ↦ -b₂ * Real.exp (-A) + lpValueReal P ubar If A)
      (Icc (A_min P If) (A_max P If)) A₂) :
    A₂ ≤ A₁ := by
  have h1 : -b₁ * Real.exp (-A₁) + lpValueReal P ubar If A₁ ≤
      -b₁ * Real.exp (-A₂) + lpValueReal P ubar If A₂ := hA₁_min hA₂_mem
  have h2 : -b₂ * Real.exp (-A₂) + lpValueReal P ubar If A₂ ≤
      -b₂ * Real.exp (-A₁) + lpValueReal P ubar If A₁ := hA₂_min hA₁_mem
  have hprod : (b₂ - b₁) * Real.exp (-A₁) ≤ (b₂ - b₁) * Real.exp (-A₂) := by linarith
  have hexp := Real.exp_le_exp.mp (le_of_mul_le_mul_left hprod (sub_pos.mpr hb))
  linarith

private lemma threshold_comparable {P : GameParams} {ubar If u₁ u₂ : Fin P.N → ℝ}
    (hu₁ : u₁ ∈ ActionSpace P) (hu₂ : u₂ ∈ ActionSpace P) {lam₁ lam₂ : ℝ}
    (ht₁ : ∀ k : Fin P.N,
      (ubar k / If k ≤ lam₁ → u₁ k = P.u_m) ∧ (lam₁ < ubar k / If k → u₁ k = P.u_M))
    (ht₂ : ∀ k : Fin P.N,
      (ubar k / If k ≤ lam₂ → u₂ k = P.u_m) ∧ (lam₂ < ubar k / If k → u₂ k = P.u_M)) :
    (∀ k : Fin P.N, u₂ k ≤ u₁ k) ∨ (∀ k : Fin P.N, u₁ k ≤ u₂ k) := by
  rcases le_total lam₁ lam₂ with h12 | h21
  · refine Or.inl fun k ↦ ?_
    rcases le_or_gt (ubar k / If k) lam₂ with hle | hgt
    · rw [(ht₂ k).1 hle]; exact (hu₁ k).1
    · rw [(ht₁ k).2 (lt_of_le_of_lt h12 hgt)]; exact (hu₂ k).2
  · refine Or.inr fun k ↦ ?_
    rcases le_or_gt (ubar k / If k) lam₁ with hle | hgt
    · rw [(ht₁ k).1 hle]; exact (hu₂ k).1
    · rw [(ht₂ k).2 (lt_of_le_of_lt h21 hgt)]; exact (hu₁ k).2

/-- Antitonicity of optimal actions in $b$: if $0 < b_1 < b_2$, $I^f_k > 0$ for all $k$, $u_1 \in
U$ minimizes `auxCost P.r b₁ ubar If`, and $u_2 \in U$ minimizes `auxCost P.r b₂ ubar If`, then
$u_2(k) \le u_1(k)$ for every $k$. -/
theorem optimal_action_antitone_in_b (P : GameParams) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁)
    (hb : b₁ < b₂) (ubar : Fin P.N → ℝ) {If : Fin P.N → ℝ} (hIf : ∀ k, 0 < If k)
    {u₁ u₂ : Fin P.N → ℝ}
    (hu₁ : u₁ ∈ ActionSpace P) (hmin₁ : IsMinOn (auxCost P.r b₁ ubar If) (ActionSpace P) u₁)
    (hu₂ : u₂ ∈ ActionSpace P) (hmin₂ : IsMinOn (auxCost P.r b₂ ubar If) (ActionSpace P) u₂) :
    ∀ k : Fin P.N, u₂ k ≤ u₁ k := by
  have hb₂ : 0 < b₂ := lt_trans hb₁ hb
  obtain ⟨lam₁, ht₁⟩ := exists_threshold_of_isMinOn_auxCost P hb₁ ubar hIf hu₁ hmin₁
  obtain ⟨lam₂, ht₂⟩ := exists_threshold_of_isMinOn_auxCost P hb₂ ubar hIf hu₂ hmin₂
  rcases threshold_comparable hu₁ hu₂ ht₁ ht₂ with h21 | h12
  · exact h21
  · obtain ⟨hA₁_mem, hA₁_min, _⟩ :=
      (isMinOn_auxCost_iff_composite P b₁ ubar hIf hu₁).mp hmin₁
    obtain ⟨hA₂_mem, hA₂_min, _⟩ :=
      (isMinOn_auxCost_iff_composite P b₂ ubar hIf hu₂).mp hmin₂
    have hA_le := composite_minimizer_antitone_in_b P hb ubar If hA₁_mem hA₁_min hA₂_mem hA₂_min
    have hsum_le : ∑ k : Fin P.N, u₂ k * If k ≤ ∑ k : Fin P.N, u₁ k * If k :=
      le_of_mul_le_mul_left hA_le P.hr
    have hdiff_nonneg : ∀ k ∈ Finset.univ, 0 ≤ (u₂ k - u₁ k) * If k :=
      fun k _ ↦ mul_nonneg (sub_nonneg.mpr (h12 k)) (le_of_lt (hIf k))
    have hsum_zero : ∑ k : Fin P.N, (u₂ k - u₁ k) * If k = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg hdiff_nonneg)
      simp only [sub_mul, Finset.sum_sub_distrib]; linarith
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hsum_zero
    intro k
    rcases mul_eq_zero.mp (hall0 k (Finset.mem_univ k)) with hk0 | hIf0
    · linarith
    · exact absurd hIf0 (ne_of_gt (hIf k))

/-- Pointwise comparability of optimal actions for equal $b > 0$: any two minimizers $u_1, u_2 \in
U$ of `auxCost P.r b ubar If` satisfy either $\forall k,\ u_2(k) \le u_1(k)$ or $\forall k,\ u_1(k)
\le u_2(k)$. -/
theorem optimal_action_comparable_of_eq_b (P : GameParams) {b : ℝ} (hb : 0 < b)
    (ubar : Fin P.N → ℝ) {If : Fin P.N → ℝ} (hIf : ∀ k, 0 < If k) {u₁ u₂ : Fin P.N → ℝ}
    (hu₁ : u₁ ∈ ActionSpace P) (hmin₁ : IsMinOn (auxCost P.r b ubar If) (ActionSpace P) u₁)
    (hu₂ : u₂ ∈ ActionSpace P) (hmin₂ : IsMinOn (auxCost P.r b ubar If) (ActionSpace P) u₂) :
    (∀ k : Fin P.N, u₂ k ≤ u₁ k) ∨ (∀ k : Fin P.N, u₁ k ≤ u₂ k) := by
  obtain ⟨lam₁, ht₁⟩ := exists_threshold_of_isMinOn_auxCost P hb ubar hIf hu₁ hmin₁
  obtain ⟨lam₂, ht₂⟩ := exists_threshold_of_isMinOn_auxCost P hb ubar hIf hu₂ hmin₂
  exact threshold_comparable hu₁ hu₂ ht₁ ht₂

/-- Non-vacuity witness on the six-type, 52-interval game `paperSixTypeParams`: for strictly
positive step exposures $I^f_k > 0$ and the population profile $u \equiv u_m$, every player type
$j \in \{0, \dots, 5\}$ admits a bang-bang threshold minimizer $u^{(j)} \in \tilde{U}$ of
`playerCost`, and higher-indexed (more vulnerable) types socialize pointwise no more than
lower-indexed types. -/
theorem paperSixTypeParams_optimal_monotone :
    let P := paperSixTypeParams
    let prof : AdmissibleProfile P :=
      { act := fun _ _ ↦ P.u_m
        mem_actionSpace := fun _ _ _ ↦ ⟨le_rfl, le_of_lt P.hu_lt⟩
        measurable_act := measurable_const }
    let ubar := ubarStep P prof
    let If : Fin P.N → ℝ := fun k ↦ P.dt k
    ∃ uOpt : Fin P.M → Fin P.N → ℝ,
      (∀ j, uOpt j ∈ ExtremeActionSpace P) ∧
      (∀ j, ∃ lam ∈ thresholdGrid P ubar If, thresholdStrategy P ubar If lam = uOpt j) ∧
      (∀ j, IsMinOn (playerCost (P.G j) (P.s j) P.r (P.S0 j) ubar If)
        (ActionSpace P) (uOpt j)) ∧
      (∀ j₁ j₂, j₁ < j₂ → ∀ k, uOpt j₂ k ≤ uOpt j₁ k) := by
  classical
  set P := paperSixTypeParams
  let prof : AdmissibleProfile P :=
    { act := fun _ _ ↦ P.u_m
      mem_actionSpace := fun _ _ _ ↦ ⟨le_rfl, le_of_lt P.hu_lt⟩
      measurable_act := measurable_const }
  set ubar := ubarStep P prof
  set If : Fin P.N → ℝ := fun k ↦ P.dt k
  have hubar : ∀ k, 0 < ubar k := ubarStep_pos P prof
  have hIf : ∀ k, 0 < If k := P.dt_pos
  have hex : ∀ j : Fin P.M, ∃ u ∈ ActionSpace P,
      IsMinOn (auxCost P.r (P.bParam j) ubar If) (ActionSpace P) u :=
    fun j ↦ (isCompact_actionSpace P).exists_isMinOn (nonempty_actionSpace P)
      (continuous_auxCost P.r (P.bParam j) ubar If).continuousOn
  choose uOpt huOpt_mem huOpt_min using hex
  refine ⟨uOpt, ?_, ?_, ?_, ?_⟩
  · exact fun j ↦ mem_extremeActionSpace_of_isMinOn_auxCost P (P.bParam_pos j) ubar hIf
      (huOpt_mem j) (huOpt_min j)
  · exact fun j ↦ mem_image_thresholdStrategy_of_isMinOn_auxCost P (P.bParam_pos j)
      hubar hIf (huOpt_mem j) (huOpt_min j)
  · intro j
    rw [isMinOn_playerCost_iff_isMinOn_auxCost (P.hs_pos j), ← P.bParam_def]
    exact huOpt_min j
  · intro j₁ j₂ hj
    exact optimal_action_antitone_in_b P (P.bParam_pos j₁) (P.bParam_strictMono hj)
      ubar hIf (huOpt_mem j₁) (huOpt_min j₁) (huOpt_mem j₂) (huOpt_min j₂)

end

end Papers.arxiv_2105_12431
