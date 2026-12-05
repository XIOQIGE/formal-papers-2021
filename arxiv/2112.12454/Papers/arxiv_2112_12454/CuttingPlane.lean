module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ken Kobayashi, Yuichi Takano, and
Kazuhide Nakata, "Cardinality-constrained Distributionally Robust Portfolio Optimization",
arXiv:2112.12454 (2021-12-23), https://arxiv.org/abs/2112.12454. Original paper copyright (c) 2021
Ken Kobayashi, Yuichi Takano, and Kazuhide Nakata, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2112_12454.LowerLevelConvexity

/-!
# Cutting-Plane Algorithm and Finite Global Convergence

Formalization of Section 3.2 of Ken Kobayashi, Yuichi Takano, and
Kazuhide Nakata,
*Cardinality-constrained Distributionally Robust Portfolio Optimization* (`arXiv:2112.12454`).

This module formalizes:
1. The upper-level master problem `\eqref{prob:master}` (`masterOptimalVal`) and existence of an
   exact global minimizer over $\mathcal{Z}_N^k$.
2. The initial relaxed feasible region $\mathcal{F}_1$ (`\eqref{eq:initial_relax_region}`),
   subgradient cutting-plane updates (`\eqref{eq:cut_subgrad}`), surrogate upper-level problem
   `\eqref{prob:master_relax}` (`IsSurrogateSubproblemOptimal`), exact attainment of surrogate
   subproblems, and strict cut-off of strictly underestimated iterates.
3. Algorithm 1 (`\label{alg:upper_level_cpa}`, `IsCuttingPlaneRun`) and Theorem 2 (lines 489–501):
   finite termination in at most $\binom{N}{k}$ iterations (`cuttingPlane_finite_termination`)
   and $\varepsilon$-optimality of the returned solution (`cuttingPlane_eps_optimal`).

## Main declarations

- `Papers.arxiv_2112_12454.masterOptimalVal`,
  `Papers.arxiv_2112_12454.exists_isMinOn_master`.
- `Papers.arxiv_2112_12454.initialRelaxRegion`,
  `Papers.arxiv_2112_12454.SubgradientCut`,
  `Papers.arxiv_2112_12454.cutFeasibleRegion`,
  `Papers.arxiv_2112_12454.IsSurrogateSubproblemOptimal`,
  `Papers.arxiv_2112_12454.exists_isSurrogateSubproblemOptimal_cutFeasibleRegion`,
  `Papers.arxiv_2112_12454.not_mem_append_cutFeasibleRegion_of_lt`.
- `Papers.arxiv_2112_12454.CuttingPlaneIter`,
  `Papers.arxiv_2112_12454.IsCuttingPlaneRun`,
  `Papers.arxiv_2112_12454.cuttingPlane_finite_termination`,
  `Papers.arxiv_2112_12454.cuttingPlane_eps_optimal`.

## Source correspondence

- `main.tex` Section 3.2:
  - Eq. `\eqref{prob:master}` (line 373) → `masterOptimalVal`, `exists_isMinOn_master`.
  - Eq. `\eqref{eq:initial_relax_region}`, `\eqref{prob:master_relax}`, and
    `\eqref{eq:cut_subgrad}` (lines 438–461) → `initialRelaxRegion`, `SubgradientCut`,
    `cutFeasibleRegion`, `IsSurrogateSubproblemOptimal`,
    `exists_isSurrogateSubproblemOptimal_cutFeasibleRegion`,
    `not_mem_append_cutFeasibleRegion_of_lt`.
  - Algorithm 1 (`\label{alg:upper_level_cpa}`, lines 467–484) and Theorem 2 (lines 489–501) →
    `CuttingPlaneIter`, `IsCuttingPlaneRun`, `cuttingPlane_finite_termination`,
    `cuttingPlane_eps_optimal`.

## Formalization Notes

None in Section 3.2.
-/

public section

open Set
open scoped BigOperators Matrix MatrixOrder

namespace Papers.arxiv_2112_12454

/-! ### Master Problem and Surrogate Subproblems -/

section SurrogateSubproblem

/-- Optimal objective value $f^\star = \min_{z \in \mathcal{Z}_N^k} f(z)$ of the upper-level
master problem `\eqref{prob:master}` (lines 373 and 455). -/
@[expose, nolint unusedArguments] noncomputable def masterOptimalVal {N L k : ℕ} [NeZero L]
    (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ) (κ₁ κ₂ γ : ℝ)
    (a b : Fin L → ℝ) : ℝ :=
  sInf ((lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b) '' binaryCardSet N k)

lemma masterOptimalVal_def {N L k : ℕ} [NeZero L] (μhat : Fin N → ℝ)
    (sigmaHat : Matrix (Fin N) (Fin N) ℝ) (κ₁ κ₂ γ : ℝ) (a b : Fin L → ℝ) :
    masterOptimalVal (k := k) μhat sigmaHat κ₁ κ₂ γ a b =
      sInf ((lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b) '' binaryCardSet N k) := rfl

/-- The upper-level master problem `\eqref{prob:master}` attains its global minimum
`masterOptimalVal` on `binaryCardSet N k` whenever `k ≤ N`. -/
theorem exists_isMinOn_master {N L k : ℕ} [NeZero L] (hkN : k ≤ N) (μhat : Fin N → ℝ)
    (sigmaHat : Matrix (Fin N) (Fin N) ℝ) (κ₁ κ₂ γ : ℝ) (a b : Fin L → ℝ) :
    ∃ zStar ∈ binaryCardSet N k,
      IsMinOn (lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b) (binaryCardSet N k) zStar ∧
        lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b zStar =
          masterOptimalVal (k := k) μhat sigmaHat κ₁ κ₂ γ a b := by
  have hne : (binaryCardSet N k).Nonempty := (binaryCardSet_nonempty_iff N k).mpr hkN
  have hfin : (binaryCardSet N k).Finite := finite_binaryCardSet N k
  obtain ⟨zStar, hzStar, hmin⟩ :=
    hfin.exists_minimalFor (lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b) (binaryCardSet N k) hne
  have hisMin : IsMinOn (lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b) (binaryCardSet N k) zStar := by
    intro z hz
    by_contra hlt
    exact absurd (hmin hz (not_le.mp hlt).le) hlt
  have heq : lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b zStar =
      masterOptimalVal (k := k) μhat sigmaHat κ₁ κ₂ γ a b := by
    rw [masterOptimalVal_def]
    refine le_antisymm ?_ (csInf_le (hfin.image _).bddBelow ⟨zStar, hzStar, rfl⟩)
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hisMin hz
  exact ⟨zStar, hzStar, hisMin, heq⟩

/-- Initial relaxed feasible region
$\mathcal{F}_1 = \{(z, \theta) \in \mathcal{Z}_N^k \times \mathbb{R} \mid
\theta \ge \theta_{\text{LB}}\}$ (`\eqref{eq:initial_relax_region}`, line 438). -/
@[expose] def initialRelaxRegion (N k : ℕ) (θLB : ℝ) : Set ((Fin N → ℝ) × ℝ) :=
  {p | p.1 ∈ binaryCardSet N k ∧ θLB ≤ p.2}

lemma initialRelaxRegion_def (N k : ℕ) (θLB : ℝ) :
    initialRelaxRegion N k θLB = {p | p.1 ∈ binaryCardSet N k ∧ θLB ≤ p.2} := rfl

@[simp, grind =] lemma mem_initialRelaxRegion_iff {N k : ℕ} {θLB : ℝ} {p : (Fin N → ℝ) × ℝ} :
    p ∈ initialRelaxRegion N k θLB ↔ p.1 ∈ binaryCardSet N k ∧ θLB ≤ p.2 := Iff.rfl

/-- A linear subgradient cut `(zHat, fHat, g)` defining $\theta \ge \hat{f} + g^\top (z - \hat{z})$
in `\eqref{eq:cut_subgrad}`. -/
@[ext] structure SubgradientCut (N : ℕ) where
  /-- Base binary vector $\hat{z}$ at which the cut was generated. -/
  zHat : Fin N → ℝ
  /-- Lower-level optimal value $f(\hat{z})$ at the base point. -/
  fHat : ℝ
  /-- Subgradient $g(\hat{z}) \in \partial f(\hat{z})$. -/
  g : Fin N → ℝ

/-- Feasible region $\mathcal{F}_t$ obtained by intersecting `initialRelaxRegion N k θLB` with a
finite list of subgradient cuts (`\eqref{eq:cut_subgrad}`, line 459). -/
@[expose] def cutFeasibleRegion (N k : ℕ) (θLB : ℝ) (cuts : List (SubgradientCut N)) :
    Set ((Fin N → ℝ) × ℝ) :=
  {p | p ∈ initialRelaxRegion N k θLB ∧ ∀ c ∈ cuts, c.fHat + c.g ⬝ᵥ (p.1 - c.zHat) ≤ p.2}

lemma cutFeasibleRegion_def (N k : ℕ) (θLB : ℝ) (cuts : List (SubgradientCut N)) :
    cutFeasibleRegion N k θLB cuts =
      {p | p ∈ initialRelaxRegion N k θLB ∧
        ∀ c ∈ cuts, c.fHat + c.g ⬝ᵥ (p.1 - c.zHat) ≤ p.2} := rfl

@[simp, grind =] lemma mem_cutFeasibleRegion_iff {N k : ℕ} {θLB : ℝ}
    {cuts : List (SubgradientCut N)} {p : (Fin N → ℝ) × ℝ} :
    p ∈ cutFeasibleRegion N k θLB cuts ↔
      p ∈ initialRelaxRegion N k θLB ∧ ∀ c ∈ cuts, c.fHat + c.g ⬝ᵥ (p.1 - c.zHat) ≤ p.2 := Iff.rfl

@[simp] lemma cutFeasibleRegion_nil (N k : ℕ) (θLB : ℝ) :
    cutFeasibleRegion N k θLB [] = initialRelaxRegion N k θLB := by
  ext p; simp

lemma cutFeasibleRegion_append_singleton (N k : ℕ) (θLB : ℝ) (cuts : List (SubgradientCut N))
    (c : SubgradientCut N) :
    cutFeasibleRegion N k θLB (cuts ++ [c]) =
      cutFeasibleRegion N k θLB cuts ∩
        {p : (Fin N → ℝ) × ℝ | p.1 ∈ binaryCardSet N k ∧ c.fHat + c.g ⬝ᵥ (p.1 - c.zHat) ≤ p.2} := by
  ext p
  simp only [mem_cutFeasibleRegion_iff, List.mem_append, List.mem_singleton, Set.mem_inter_iff,
    Set.mem_ofPred_eq, mem_initialRelaxRegion_iff, or_imp, forall_and, forall_eq]
  tauto

/-- Optimality predicate for the surrogate upper-level problem `\eqref{prob:master_relax}`:
$(z_t, \theta_t)$ minimizes $\theta$ over $\mathcal{F}_t$. -/
@[expose] def IsSurrogateSubproblemOptimal {N : ℕ} (F : Set ((Fin N → ℝ) × ℝ))
    (z_t : Fin N → ℝ) (θ_t : ℝ) : Prop :=
  (z_t, θ_t) ∈ F ∧ ∀ p ∈ F, θ_t ≤ p.2

lemma isSurrogateSubproblemOptimal_def {N : ℕ} (F : Set ((Fin N → ℝ) × ℝ))
    (z_t : Fin N → ℝ) (θ_t : ℝ) :
    IsSurrogateSubproblemOptimal F z_t θ_t = ((z_t, θ_t) ∈ F ∧ ∀ p ∈ F, θ_t ≤ p.2) := rfl

@[simp, grind =] lemma isSurrogateSubproblemOptimal_iff {N : ℕ} {F : Set ((Fin N → ℝ) × ℝ)}
    {z_t : Fin N → ℝ} {θ_t : ℝ} :
    IsSurrogateSubproblemOptimal F z_t θ_t ↔ (z_t, θ_t) ∈ F ∧ ∀ p ∈ F, θ_t ≤ p.2 := Iff.rfl

private def fiberMinTheta {N : ℕ} (θLB : ℝ) (cuts : List (SubgradientCut N))
    (z : Fin N → ℝ) : ℝ :=
  cuts.foldl (fun acc c ↦ max acc (c.fHat + c.g ⬝ᵥ (z - c.zHat))) θLB

private lemma le_foldl_max {α : Type*} (l : List α) (f : α → ℝ) (init : ℝ) :
    init ≤ l.foldl (fun acc x ↦ max acc (f x)) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact (le_max_left init (f a)).trans (ih _)

private lemma mem_le_foldl_max {α : Type*} {l : List α} {f : α → ℝ} {init : ℝ} {x : α}
    (hx : x ∈ l) :
    f x ≤ l.foldl (fun acc y ↦ max acc (f y)) init := by
  induction l generalizing init with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · exact (le_max_right init (f x)).trans (le_foldl_max t f _)
    · exact ih ht

private lemma foldl_max_le {α : Type*} {l : List α} {f : α → ℝ} {init ub : ℝ}
    (hinit : init ≤ ub) (hall : ∀ x ∈ l, f x ≤ ub) :
    l.foldl (fun acc y ↦ max acc (f y)) init ≤ ub := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact ih (max_le hinit (hall a List.mem_cons_self)) fun x hx ↦
      hall x (List.mem_cons_of_mem a hx)

/-- **Existence of Optimal Solution to Surrogate Subproblem `\eqref{prob:master_relax}`**
(lines 447–448): for any `k ≤ N` and any finite list of cuts, `cutFeasibleRegion N k θLB cuts`
admits an optimal solution `(z_t, θ_t)` minimizing `θ`. -/
theorem exists_isSurrogateSubproblemOptimal_cutFeasibleRegion {N k : ℕ} (hkN : k ≤ N)
    (θLB : ℝ) (cuts : List (SubgradientCut N)) :
    ∃ (z_t : Fin N → ℝ) (θ_t : ℝ),
      IsSurrogateSubproblemOptimal (cutFeasibleRegion N k θLB cuts) z_t θ_t := by
  have hne : (binaryCardSet N k).Nonempty := (binaryCardSet_nonempty_iff N k).mpr hkN
  have hfin : (binaryCardSet N k).Finite := finite_binaryCardSet N k
  obtain ⟨z_t, hz_t, hmin⟩ :=
    hfin.exists_minimalFor (fiberMinTheta θLB cuts) (binaryCardSet N k) hne
  refine ⟨z_t, fiberMinTheta θLB cuts z_t, ?_, ?_⟩
  · rw [mem_cutFeasibleRegion_iff, mem_initialRelaxRegion_iff]
    dsimp only [fiberMinTheta]
    exact ⟨⟨hz_t, le_foldl_max cuts _ θLB⟩, fun c hc ↦
      mem_le_foldl_max (f := fun c : SubgradientCut N ↦ c.fHat + c.g ⬝ᵥ (z_t - c.zHat)) hc⟩
  · rintro ⟨z, θ⟩ hp
    rw [mem_cutFeasibleRegion_iff, mem_initialRelaxRegion_iff] at hp
    have hfib : fiberMinTheta θLB cuts z ≤ θ :=
      foldl_max_le hp.1.2 fun c hc ↦ hp.2 c hc
    have hle_z : fiberMinTheta θLB cuts z_t ≤ fiberMinTheta θLB cuts z := by
      by_contra hlt
      exact absurd (hmin hp.1.1 (not_le.mp hlt).le) hlt
    exact hle_z.trans hfib

/-- **Strict Cut-Off Property** (line 461): if `θ_t < f_t`, adding the subgradient cut at
`z_t` removes `(z_t, θ_t)` from the surrogate feasible region. -/
theorem not_mem_append_cutFeasibleRegion_of_lt {N k : ℕ} {θLB : ℝ}
    {cuts : List (SubgradientCut N)} {z_t : Fin N → ℝ} {θ_t f_t : ℝ} {g_t : Fin N → ℝ}
    (hlt : θ_t < f_t) :
    (z_t, θ_t) ∉ cutFeasibleRegion N k θLB (cuts ++ [⟨z_t, f_t, g_t⟩]) := by
  intro hmem
  rw [mem_cutFeasibleRegion_iff] at hmem
  have hc := hmem.2 ⟨z_t, f_t, g_t⟩ (List.mem_append_right cuts List.mem_cons_self)
  simp only [sub_self, dotProduct_zero, add_zero] at hc
  linarith

end SurrogateSubproblem

/-! ### Cutting-Plane Algorithm (Algorithm 1) and Finite Convergence (Theorem 2) -/

section CuttingPlaneConvergence

/-- State at a single iteration of Algorithm 1 (`\label{alg:upper_level_cpa}`, lines 467–484). -/
structure CuttingPlaneIter (N : ℕ) where
  /-- Accumulated subgradient cuts defining the current surrogate feasible region
  $\mathcal{F}_t$. -/
  cuts : List (SubgradientCut N)
  /-- Optimal binary vector $z_t \in \mathcal{Z}_N^k$ of the surrogate subproblem. -/
  z : Fin N → ℝ
  /-- Optimal auxiliary objective value $\theta_t$ of the surrogate subproblem. -/
  θ : ℝ
  /-- Lower-level optimal value $f(z_t)$. -/
  fVal : ℝ
  /-- Optimal lower-level dual multiplier vector $\omega^\star(z_t)$. -/
  ωStar : Fin N → ℝ
  /-- Lower bound $\text{LB}_t = \theta_t$. -/
  lb : ℝ
  /-- Incumbent upper bound $\text{UB}_t$. -/
  ub : ℝ
  /-- Incumbent binary portfolio support $\hat{z}_t \in \mathcal{Z}_N^k$. -/
  incumbent : Fin N → ℝ

/-- Validity predicate for a trajectory `iter : ℕ → CuttingPlaneIter N` of Algorithm 1
(`\label{alg:upper_level_cpa}`, Steps 0–4) up to step `T` with tolerance `ε ≥ 0`. -/
@[nolint unusedArguments] def IsCuttingPlaneRun {N L k : ℕ} [NeZero L] (μhat : Fin N → ℝ)
    (sigmaHat : Matrix (Fin N) (Fin N) ℝ) (κ₁ κ₂ γ : ℝ) (a b : Fin L → ℝ)
    (θLB ε : ℝ) (T : ℕ) (iter : ℕ → CuttingPlaneIter N) : Prop :=
  -- Step 0 & first surrogate/lower-level evaluation (iteration 1 in 1-based indexing)
  (iter 0).cuts = [] ∧
  IsSurrogateSubproblemOptimal (cutFeasibleRegion N k θLB (iter 0).cuts) (iter 0).z (iter 0).θ ∧
  (iter 0).lb = (iter 0).θ ∧
  (iter 0).fVal = lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b (iter 0).z ∧
  (∃ (B : Fin L → Matrix (Fin N) (Fin N) ℝ) (β : Fin L → Fin N → ℝ) (η : Fin L → ℝ)
    (lam : Fin N → ℝ) (π : ℝ),
    IsLowerDualFeasible μhat sigmaHat κ₁ κ₂ a (iter 0).ωStar B β η lam π ∧
      lowerDualObj γ b (iter 0).z (iter 0).ωStar η π =
        lowerDualVal μhat sigmaHat κ₁ κ₂ γ a b (iter 0).z) ∧
  (iter 0).ub = (iter 0).fVal ∧
  (iter 0).incumbent = (iter 0).z ∧
  -- Subsequent iterations t → t + 1 while termination condition UB_t - LB_t ≤ ε has not fired
  ∀ t < T, ε < (iter t).ub - (iter t).lb →
    (iter (t + 1)).cuts =
      (iter t).cuts ++ [⟨(iter t).z, (iter t).fVal, subgradient γ (iter t).ωStar⟩] ∧
    IsSurrogateSubproblemOptimal (cutFeasibleRegion N k θLB (iter (t + 1)).cuts)
      (iter (t + 1)).z (iter (t + 1)).θ ∧
    (iter (t + 1)).lb = (iter (t + 1)).θ ∧
    (iter (t + 1)).fVal = lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b (iter (t + 1)).z ∧
    (∃ (B : Fin L → Matrix (Fin N) (Fin N) ℝ) (β : Fin L → Fin N → ℝ) (η : Fin L → ℝ)
      (lam : Fin N → ℝ) (π : ℝ),
      IsLowerDualFeasible μhat sigmaHat κ₁ κ₂ a (iter (t + 1)).ωStar B β η lam π ∧
        lowerDualObj γ b (iter (t + 1)).z (iter (t + 1)).ωStar η π =
          lowerDualVal μhat sigmaHat κ₁ κ₂ γ a b (iter (t + 1)).z) ∧
    (if (iter (t + 1)).fVal < (iter t).ub
      then (iter (t + 1)).ub = (iter (t + 1)).fVal ∧ (iter (t + 1)).incumbent = (iter (t + 1)).z
      else (iter (t + 1)).ub = (iter t).ub ∧ (iter (t + 1)).incumbent = (iter t).incumbent)

private lemma cuttingPlane_step_props {N L k : ℕ} [NeZero L] {μhat : Fin N → ℝ}
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} {κ₁ κ₂ γ θLB ε : ℝ} {a b : Fin L → ℝ}
    {T : ℕ} {iter : ℕ → CuttingPlaneIter N}
    (hrun : IsCuttingPlaneRun (k := k) μhat sigmaHat κ₁ κ₂ γ a b θLB ε T iter)
    {t : ℕ} (ht : t ≤ T) (hnot : ∀ s < t, ε < (iter s).ub - (iter s).lb) :
    (iter t).z ∈ binaryCardSet N k ∧
    (iter t).incumbent ∈ binaryCardSet N k ∧
    (iter t).ub = lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b (iter t).incumbent ∧
    (iter t).ub ≤ (iter t).fVal ∧
    (∀ s ≤ t, ⟨(iter s).z, (iter s).fVal, subgradient γ (iter s).ωStar⟩ ∈ (iter (t + 1)).cuts ∨
      t = T ∨ (iter t).ub - (iter t).lb ≤ ε) ∧
    (∀ r ≤ t, ∀ s < r,
      (iter s).fVal + subgradient γ (iter s).ωStar ⬝ᵥ ((iter r).z - (iter s).z) ≤ (iter r).θ) := by
  induction t with
  | zero =>
    obtain ⟨_, hsub0, _, hf0, _, hub0, hinc0, hstep_all⟩ := hrun
    have hz0 : (iter 0).z ∈ binaryCardSet N k := hsub0.1.1.1
    refine ⟨hz0, hinc0 ▸ hz0, by rw [hinc0, hub0, hf0], by rw [hub0], ?_, ?_⟩
    · intro s hs
      have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
      subst hs0
      by_cases hT0 : T = 0
      · exact Or.inr (Or.inl hT0.symm)
      · by_cases hterm0 : (iter 0).ub - (iter 0).lb ≤ ε
        · exact Or.inr (Or.inr hterm0)
        · left
          push Not at hterm0
          have hltT : 0 < T := Nat.pos_of_ne_zero hT0
          have hstep := (hstep_all 0 hltT hterm0).1
          rw [hstep]
          exact List.mem_append_right _ List.mem_cons_self
    · intro r hr s hs
      omega
  | succ t ih =>
    have ht_le : t ≤ T := Nat.le_of_succ_le ht
    have hlt_T : t < T := Nat.lt_of_succ_le ht
    have hnot_t : ∀ s < t, ε < (iter s).ub - (iter s).lb :=
      fun s hs ↦ hnot s (Nat.lt_succ_of_lt hs)
    obtain ⟨hzt, hinct, hub_inct, hub_ft, hcuts_t, hprev_t⟩ := ih ht_le hnot_t
    have hnot_tt : ε < (iter t).ub - (iter t).lb := hnot t (Nat.lt_succ_self t)
    have hstep := hrun.2.2.2.2.2.2.2 t hlt_T hnot_tt
    rcases hstep with ⟨hcuts_s, hsub_s, _, hf_s, _, hinc_s⟩
    have hzt1 : (iter (t + 1)).z ∈ binaryCardSet N k := hsub_s.1.1.1
    have hinc_props : (iter (t + 1)).incumbent ∈ binaryCardSet N k ∧
        (iter (t + 1)).ub = lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b (iter (t + 1)).incumbent ∧
        (iter (t + 1)).ub ≤ (iter (t + 1)).fVal := by
      split_ifs at hinc_s with hlt_ub
      · exact ⟨hinc_s.2 ▸ hzt1, by rw [hinc_s.2, hinc_s.1, hf_s], by rw [hinc_s.1]⟩
      · push Not at hlt_ub
        exact ⟨hinc_s.2 ▸ hinct, by rw [hinc_s.2, hinc_s.1, hub_inct],
          by rw [hinc_s.1]; exact hlt_ub⟩
    have hcuts_s_mem : ∀ s ≤ t,
        ⟨(iter s).z, (iter s).fVal, subgradient γ (iter s).ωStar⟩ ∈ (iter (t + 1)).cuts := by
      intro s hs
      rcases hcuts_t s hs with hmem | hT_eq | hterm_t
      · exact hmem
      · omega
      · linarith
    refine ⟨hzt1, hinc_props.1, hinc_props.2.1, hinc_props.2.2, ?_, ?_⟩
    · intro s hs
      by_cases hT1 : t + 1 = T
      · exact Or.inr (Or.inl hT1)
      · by_cases hterm1 : (iter (t + 1)).ub - (iter (t + 1)).lb ≤ ε
        · exact Or.inr (Or.inr hterm1)
        · left
          push Not at hterm1
          have hltT1 : t + 1 < T := Nat.lt_of_le_of_ne ht hT1
          have hstep2 := (hrun.2.2.2.2.2.2.2 (t + 1) hltT1 hterm1).1
          rw [hstep2]
          rcases Nat.of_le_succ hs with hs_le | rfl
          · exact List.mem_append_left _ (hcuts_s_mem s hs_le)
          · exact List.mem_append_right _ List.mem_cons_self
    · intro r hr s hs
      rcases Nat.of_le_succ hr with hr_le | rfl
      · exact hprev_t r hr_le s hs
      · exact hsub_s.1.2 _ (hcuts_s_mem s (Nat.le_of_lt_succ hs))

/-- **Theorem 2 (Finite Termination of Algorithm 1, lines 489–501)**:
when `0 ≤ ε` and `1 ≤ k ≤ N`, Algorithm 1 cannot run for `Nat.choose N k` steps without
satisfying the termination condition `UB_t - LB_t ≤ ε`; equivalently, it terminates within at
most `Nat.choose N k` iterations. -/
theorem cuttingPlane_finite_termination {N L k : ℕ} [NeZero L] (hk : 1 ≤ k) (hkN : k ≤ N)
    (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ) (κ₁ κ₂ γ θLB ε : ℝ)
    (hε : 0 ≤ ε) (a b : Fin L → ℝ) (iter : ℕ → CuttingPlaneIter N)
    (hrun : IsCuttingPlaneRun (k := k) μhat sigmaHat κ₁ κ₂ γ a b θLB ε (Nat.choose N k) iter) :
    ∃ t ≤ Nat.choose N k, (iter t).ub - (iter t).lb ≤ ε := by
  by_contra hall; push Not at hall
  have hnot : ∀ s < Nat.choose N k, ε < (iter s).ub - (iter s).lb :=
    fun s hs ↦ hall s hs.le
  obtain ⟨_, _, _, _, _, hprev⟩ := cuttingPlane_step_props hrun le_rfl hnot
  have hfVal_eq : ∀ s ≤ Nat.choose N k,
      (iter s).fVal = lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b (iter s).z := by
    intro s hs
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · exact hrun.2.2.2.1
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs_pos.ne'
      exact (hrun.2.2.2.2.2.2.2 m (by omega) (hnot m (by omega))).2.2.2.1
  have hinj : Set.InjOn (fun s ↦ (iter s).z) (Finset.range (Nat.choose N k + 1) : Set ℕ) := by
    intro s₁ hs₁ s₂ hs₂ heq
    dsimp only at heq
    simp only [Finset.coe_range, Set.mem_Iio] at hs₁ hs₂
    have hf_eq : (iter s₁).fVal = (iter s₂).fVal := by
      rw [hfVal_eq s₁ (Nat.le_of_lt_succ hs₁), hfVal_eq s₂ (Nat.le_of_lt_succ hs₂), heq]
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · have hcut := hprev s₂ (Nat.le_of_lt_succ hs₂) s₁ hlt
      rw [heq, sub_self, dotProduct_zero, add_zero] at hcut
      have hlb_eq : (iter s₂).lb = (iter s₂).θ := by
        rcases Nat.eq_zero_or_pos s₂ with rfl | hs₂_pos
        · omega
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs₂_pos.ne'
          exact (hrun.2.2.2.2.2.2.2 m (Nat.lt_of_succ_lt_succ hs₂)
            (hnot m (Nat.lt_of_succ_lt_succ hs₂))).2.2.1
      have hub_le : (iter s₂).ub ≤ (iter s₂).fVal :=
        (cuttingPlane_step_props hrun (Nat.le_of_lt_succ hs₂)
          (fun r hr ↦ hnot r (Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ hs₂)))).2.2.2.1
      have hnot_s₂ := hall s₂ (Nat.le_of_lt_succ hs₂)
      linarith
    · rfl
    · have hcut := hprev s₁ (Nat.le_of_lt_succ hs₁) s₂ hgt
      rw [← heq, sub_self, dotProduct_zero, add_zero] at hcut
      have hlb_eq : (iter s₁).lb = (iter s₁).θ := by
        rcases Nat.eq_zero_or_pos s₁ with rfl | hs₁_pos
        · omega
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs₁_pos.ne'
          exact (hrun.2.2.2.2.2.2.2 m (Nat.lt_of_succ_lt_succ hs₁)
            (hnot m (Nat.lt_of_succ_lt_succ hs₁))).2.2.1
      have hub_le : (iter s₁).ub ≤ (iter s₁).fVal :=
        (cuttingPlane_step_props hrun (Nat.le_of_lt_succ hs₁)
          (fun r hr ↦ hnot r (Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ hs₁)))).2.2.2.1
      have hnot_s₁ := hall s₁ (Nat.le_of_lt_succ hs₁)
      linarith
  have hmaps : Set.MapsTo (fun s ↦ (iter s).z)
      (Finset.range (Nat.choose N k + 1) : Set ℕ) (binaryCardSet N k) := by
    intro s hs
    simp only [Finset.coe_range, Set.mem_Iio] at hs
    exact (cuttingPlane_step_props hrun (Nat.le_of_lt_succ hs)
      (fun r hr ↦ hnot r (Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ hs)))).1
  have hcard_le := Set.ncard_le_ncard_of_injOn (fun s ↦ (iter s).z) hmaps hinj
    (finite_binaryCardSet N k)
  rw [Set.ncard_coe_finset, Finset.card_range, ncard_binaryCardSet] at hcard_le
  have hchoose_pos : 0 < Nat.choose N k := Nat.choose_pos hkN
  have hN_pos : 0 < N := Nat.lt_of_lt_of_le hk hkN
  linarith [hcard_le, hchoose_pos, hN_pos]

/-- **Theorem 2 ($\varepsilon$-Optimality at Termination, lines 451–454 & 490)**:
if `θLB ≤ masterOptimalVal`, `1 ≤ k ≤ N`, `sigmaHat.PosDef`, `0 < κ₁`, `0 < κ₂`, `0 < γ`, and
Algorithm 1 terminates at step `T` with `UB_T - LB_T ≤ ε` (having not terminated earlier), then the
returned solution `incumbent T ∈ binaryCardSet N k` is $\varepsilon$-optimal for the master problem
`\eqref{prob:master}`:
$f^\star \le f(\hat{z}_T) \le f^\star + \varepsilon$. -/
theorem cuttingPlane_eps_optimal {N L k : ℕ} [NeZero L] (hk : 1 ≤ k) (hkN : k ≤ N)
    (μhat : Fin N → ℝ) {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef)
    {κ₁ κ₂ γ θLB ε : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hγ : 0 < γ)
    (a b : Fin L → ℝ)
    (hθLB : θLB ≤ masterOptimalVal (k := k) μhat sigmaHat κ₁ κ₂ γ a b)
    {T : ℕ} {iter : ℕ → CuttingPlaneIter N}
    (hrun : IsCuttingPlaneRun (k := k) μhat sigmaHat κ₁ κ₂ γ a b θLB ε T iter)
    (hnot : ∀ s < T, ε < (iter s).ub - (iter s).lb)
    (hterm : (iter T).ub - (iter T).lb ≤ ε) :
    (iter T).incumbent ∈ binaryCardSet N k ∧
      masterOptimalVal (k := k) μhat sigmaHat κ₁ κ₂ γ a b ≤
        lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b (iter T).incumbent ∧
      lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b (iter T).incumbent ≤
        masterOptimalVal (k := k) μhat sigmaHat κ₁ κ₂ γ a b + ε := by
  obtain ⟨_, hinc_mem, hub_eq, _, _, _⟩ := cuttingPlane_step_props hrun le_rfl hnot
  obtain ⟨zStar, hzStar, _, hzStar_eq⟩ :=
    exists_isMinOn_master hkN μhat sigmaHat κ₁ κ₂ γ a b
  have hfin : (binaryCardSet N k).Finite := finite_binaryCardSet N k
  have hmaster_le : masterOptimalVal (k := k) μhat sigmaHat κ₁ κ₂ γ a b ≤
      lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b (iter T).incumbent := by
    rw [masterOptimalVal_def]
    exact csInf_le (hfin.image _).bddBelow ⟨(iter T).incumbent, hinc_mem, rfl⟩
  have hstar_in_cuts : ∀ t ≤ T,
      (zStar, lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b zStar) ∈
        cutFeasibleRegion N k θLB (iter t).cuts := by
    intro t ht
    induction t with
    | zero =>
      rw [hrun.1, cutFeasibleRegion_nil, mem_initialRelaxRegion_iff]
      dsimp only
      exact ⟨hzStar, by linarith [hθLB, hzStar_eq]⟩
    | succ t ih =>
      have ht_le : t ≤ T := Nat.le_of_succ_le ht
      have hlt_T : t < T := Nat.lt_of_succ_le ht
      have hstep := hrun.2.2.2.2.2.2.2 t hlt_T (hnot t hlt_T)
      rw [hstep.1, cutFeasibleRegion_append_singleton, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨ih ht_le, hzStar, ?_⟩
      have hzt : (iter t).z ∈ binaryCardSet N k :=
        (cuttingPlane_step_props hrun ht_le (fun r hr ↦ hnot r (Nat.lt_of_lt_of_le hr ht_le))).1
      have hzt_ne : (iter t).z ≠ 0 := by
        intro h0
        have hsum : ∑ n : Fin N, (iter t).z n = 0 := by simp [h0]
        have hcast : (k : ℝ) = (0 : ℕ) := by simpa using hzt.2.symm.trans hsum
        have hk0 : k = 0 := Nat.cast_injective hcast
        omega
      have hzStar_ne : zStar ≠ 0 := by
        intro h0
        have hsum : ∑ n : Fin N, zStar n = 0 := by simp [h0]
        have hcast : (k : ℝ) = (0 : ℕ) := by simpa using hzStar.2.symm.trans hsum
        have hk0 : k = 0 := Nat.cast_injective hcast
        omega
      have hex_t : ∃ (B : Fin L → Matrix (Fin N) (Fin N) ℝ) (β : Fin L → Fin N → ℝ)
          (η : Fin L → ℝ) (lam : Fin N → ℝ) (π : ℝ),
          IsLowerDualFeasible μhat sigmaHat κ₁ κ₂ a (iter t).ωStar B β η lam π ∧
            lowerDualObj γ b (iter t).z (iter t).ωStar η π =
              lowerDualVal μhat sigmaHat κ₁ κ₂ γ a b (iter t).z := by
        rcases Nat.eq_zero_or_pos t with rfl | ht_pos
        · exact hrun.2.2.2.2.1
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht_pos.ne'
          exact (hrun.2.2.2.2.2.2.2 m (by omega) (hnot m (by omega))).2.2.2.2.1
      obtain ⟨B_t, β_t, η_t, lam_t, π_t, hDual_t, hVal_t⟩ := hex_t
      have hf_t : (iter t).fVal = lowerDualVal μhat sigmaHat κ₁ κ₂ γ a b (iter t).z := by
        have h1 : (iter t).fVal = lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b (iter t).z := by
          rcases Nat.eq_zero_or_pos t with rfl | ht_pos
          · exact hrun.2.2.2.1
          · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht_pos.ne'
            exact (hrun.2.2.2.2.2.2.2 m (by omega) (hnot m (by omega))).2.2.2.1
        rw [h1, lowerDualVal_eq_lowerPrimalVal hk μhat hSigma hκ₁ hκ₂ hγ a b hzt]
      have hcut := lowerDualVal_ge_add_subgradient μhat hSigma hκ₁ hκ₂ hγ a b hDual_t hVal_t
        hzStar.1.isUnitIntervalVec hzStar_ne
      rw [lowerDualVal_eq_lowerPrimalVal hk μhat hSigma hκ₁ hκ₂ hγ a b hzStar] at hcut
      linarith
  have hlb_le : (iter T).lb ≤ masterOptimalVal (k := k) μhat sigmaHat κ₁ κ₂ γ a b := by
    have hsub_T : IsSurrogateSubproblemOptimal (cutFeasibleRegion N k θLB (iter T).cuts)
        (iter T).z (iter T).θ ∧ (iter T).lb = (iter T).θ := by
      rcases Nat.eq_zero_or_pos T with rfl | hT_pos
      · exact ⟨hrun.2.1, hrun.2.2.1⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT_pos.ne'
        have hs := hrun.2.2.2.2.2.2.2 m (Nat.lt_succ_self m) (hnot m (Nat.lt_succ_self m))
        exact ⟨hs.2.1, hs.2.2.1⟩
    have hθ_le := hsub_T.1.2 _ (hstar_in_cuts T le_rfl)
    linarith [hsub_T.2, hzStar_eq]
  refine ⟨hinc_mem, hmaster_le, ?_⟩
  linarith [hub_eq]

end CuttingPlaneConvergence

end Papers.arxiv_2112_12454
