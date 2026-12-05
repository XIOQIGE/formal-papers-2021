module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Besbes, Yuri Fonseca, Ilan Lobel,
   "Contextual Inverse Optimization: Offline and Online Learning", arXiv:2106.14015 (v1),
   https://arxiv.org/abs/2106.14015. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.Circumradius
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Compactness.Compact

/-!
# Problem Formulation, Proxy Policies, Circumcenters, and Online Histories

Foundational definitions and bounds for contextual inverse optimization (`arXiv:2106.14015v1`,
Sections 2–3 and 4.1–4.2) on canonical carriers `EuclideanSpace ℝ (Fin n)` and
`Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`.

## Main declarations

* Forward problem: `IsBoundedCompact`, `IsUnitLipschitz`, `forwardOptSet`,
  `forwardOptSet_nonempty`.
* Offline setting: `OfflineDataset`, `IsConsistentDataset`, `offlineKnowledgeSet`,
  `OfflinePolicy`, `IsFeasibleOfflinePolicy`, `offlineRegret`, `offlineWorstCaseRegret`,
  `IsProxyOfflinePolicy`, `proxyWorstCaseLoss`.
* Geometry: `uncertaintyAngle`, `IsCircumcenter`, `LambdaClass`, `circumcenterSelect`.
* Online setting: `OnlineHistory`, `OnlinePolicy`, `IsFeasibleOnlinePolicy`,
  `onlineKnowledgeSet`, `historyAt`, `playAction`, `onlineRegret`, `onlineWorstCaseRegret`,
  `effectiveDiff`, `greedyCircumcenterPolicy`.

## Source correspondence

* `OPL_Section_1_2.tex`: normalized
  feasible sets (`IsBoundedCompact`), `1`-Lipschitz contexts (`IsUnitLipschitz`), forward problem
  `\label{eq:forward_problem}` (`forwardOptSet`), offline dataset and knowledge set
  `\label{eq:knowledge_set_offline}`, offline regret `\label{def:regret-offline}` /
  `\label{eq:wcr-offline}`, online history and knowledge set `\label{eq:knowledge_set}`, and
  online regret `\label{def:regret}` / `\label{eq:multi-period-goal}`.
* `OPL_Section_3.tex`: `\label{def:proxy}`, and `\Lambda(\bar{\alpha})` in
  `\label{theorem:one_period_problem}`.
* `OPL_Section_4.tex`: greedy policy `\label{def:greedy}` and
  effective difference (`effectiveDiff`).

## Formalization Notes

None for the definitions in this module.
-/

public section

namespace Papers.arxiv_2106_14015

open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Feasible Sets, Context Maps, and Forward Problem -/

section ForwardProblem

/-- Normalized feasible action sets: nonempty, compact subsets of `EuclideanSpace ℝ (Fin n)`
with diameter at most `1`. -/
def IsBoundedCompact (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  X.Nonempty ∧ IsCompact X ∧ ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ 1
theorem isBoundedCompact_def (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) :
    IsBoundedCompact n X = (X.Nonempty ∧ IsCompact X ∧ ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ 1) := (rfl)
@[simp, grind =]
theorem isBoundedCompact_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} :
    IsBoundedCompact n X ↔ X.Nonempty ∧ IsCompact X ∧ ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ 1 := Iff.rfl

/-- Any normalized feasible set `X` has metric diameter at most `1`. -/
theorem Metric.diam_le_one_of_isBoundedCompact {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsBoundedCompact n X) : Metric.diam X ≤ 1 :=
  Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ by
    simpa [dist_eq_norm] using hX.2.2 x hx y hy

/-- Any two-point set `{x, y}` with `‖x - y‖ ≤ 1` satisfies `IsBoundedCompact`. -/
theorem isBoundedCompact_pair {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} (hxy : ‖x - y‖ ≤ 1) :
    IsBoundedCompact n ({x, y} : Set (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨⟨x, by simp⟩, (Set.Finite.insert x (Set.finite_singleton y)).isCompact, ?_⟩
  intro a ha b hb
  rcases Set.mem_insert_iff.1 ha with rfl | ha'
  · rcases Set.mem_insert_iff.1 hb with rfl | hb'
    · simp
    · rw [Set.mem_singleton_iff.1 hb']; exact hxy
  · rw [Set.mem_singleton_iff.1 ha']
    rcases Set.mem_insert_iff.1 hb with rfl | hb'
    · rw [norm_sub_rev]; exact hxy
    · rw [Set.mem_singleton_iff.1 hb']; simp

/-- The closed ball of radius `1 / 2` centered at `0` satisfies `IsBoundedCompact`. -/
theorem isBoundedCompact_closedBall_half (n : ℕ) :
    IsBoundedCompact n (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) := by
  refine ⟨⟨0, Metric.mem_closedBall_self (by norm_num)⟩,
    isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), fun x hx y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ 1 / 2 + 1 / 2 := add_le_add hx hy
    _ = 1 := by norm_num

/-- Normalized context functions: `1`-Lipschitz maps from `ℝ^n` into `ℝ^d`. -/
def IsUnitLipschitz {n d : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)) : Prop :=
  LipschitzWith 1 f
theorem isUnitLipschitz_def {n d : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)) :
    IsUnitLipschitz f = LipschitzWith 1 f := (rfl)
@[simp, grind =]
theorem isUnitLipschitz_iff {n d : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} :
    IsUnitLipschitz f ↔ LipschitzWith 1 f := Iff.rfl

/-- Under `IsBoundedCompact n X` and `IsUnitLipschitz f`, images in `X` differ by at most `1`. -/
theorem norm_sub_le_of_isBoundedCompact {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    (hX : IsBoundedCompact n X) (hf : IsUnitLipschitz f)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) (hy : y ∈ X) : ‖f x - f y‖ ≤ 1 := by
  calc ‖f x - f y‖ = dist (f x) (f y) := (dist_eq_norm _ _).symm
    _ ≤ ((1 : NNReal) : ℝ) * dist x y := (isUnitLipschitz_iff.1 hf).dist_le_mul x y
    _ = ‖x - y‖ := by simp [dist_eq_norm]
    _ ≤ 1 := hX.2.2 x hx y hy

private lemma inner_sub_le_one_of_isBoundedCompact {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    (hX : IsBoundedCompact n X) (hf : IsUnitLipschitz f)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) (hy : y ∈ X)
    (c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ⟪f x - f y, c.1⟫_ℝ ≤ 1 :=
  calc ⟪f x - f y, c.1⟫_ℝ ≤ ‖f x - f y‖ * ‖c.1‖ := real_inner_le_norm _ _
    _ = ‖f x - f y‖ := by rw [norm_eq_of_mem_sphere c, mul_one]
    _ ≤ 1 := norm_sub_le_of_isBoundedCompact hX hf hx hy

/-- Forward contextual optimization solution set `ψ(c, X, f)` of minimizers of
`x ↦ ⟪f x, c⟫_ℝ` over `x ∈ X`. -/
def forwardOptSet {n d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ X | ∀ y ∈ X, ⟪f x, c⟫_ℝ ≤ ⟪f y, c⟫_ℝ}
theorem forwardOptSet_def {n d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)) :
    forwardOptSet c X f = {x ∈ X | ∀ y ∈ X, ⟪f x, c⟫_ℝ ≤ ⟪f y, c⟫_ℝ} := (rfl)
@[simp, grind =]
theorem mem_forwardOptSet_iff {n d : ℕ} {c : EuclideanSpace ℝ (Fin d)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ forwardOptSet c X f ↔ x ∈ X ∧ ∀ y ∈ X, ⟪f x, c⟫_ℝ ≤ ⟪f y, c⟫_ℝ := Iff.rfl

/-- Every element of `forwardOptSet c X f` lies in `X`. -/
theorem forwardOptSet_subset {n d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)) : forwardOptSet c X f ⊆ X :=
  fun _ hx ↦ hx.1

/-- For normalized `X` and `1`-Lipschitz `f`, `forwardOptSet c X f` is nonempty. -/
theorem forwardOptSet_nonempty {n d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    (hX : IsBoundedCompact n X) (hf : IsUnitLipschitz f) : (forwardOptSet c X f).Nonempty := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪f x, c⟫_ℝ) :=
    (isUnitLipschitz_iff.1 hf).continuous.inner continuous_const
  obtain ⟨x, hxX, hmin⟩ := hX.2.1.exists_isMinOn hX.1 hcont.continuousOn
  exact ⟨x, mem_forwardOptSet_iff.2 ⟨hxX, fun y hy ↦ hmin hy⟩⟩

/-- Any two minimizers in `forwardOptSet c X f` attain the same objective value. -/
theorem inner_eq_of_mem_forwardOptSet {n d : ℕ} {c : EuclideanSpace ℝ (Fin d)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ forwardOptSet c X f) (hy : y ∈ forwardOptSet c X f) : ⟪f x, c⟫_ℝ = ⟪f y, c⟫_ℝ :=
  le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)

/-- For `x ∈ forwardOptSet c X f` and `y ∈ X`, `0 ≤ ⟪f y - f x, c⟫_ℝ`. -/
theorem forwardOptSet_sub_nonneg {n d : ℕ} {c : EuclideanSpace ℝ (Fin d)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ forwardOptSet c X f) (hy : y ∈ X) :
    0 ≤ ⟪f y - f x, c⟫_ℝ := by rw [inner_sub_left, sub_nonneg]; exact hx.2 y hy

end ForwardProblem

/-! ### 2. Offline Setting, Proxy Policies, and Circumcenters -/

section OfflineSetting

/-- An offline dataset of `size` contextual optimization observations `(X_i, f_i, x⋆_i)`. -/
@[ext]
structure OfflineDataset (n d : ℕ) where
  /-- Number of historical observations. -/
  size : ℕ
  /-- Feasible action sets `X_i`. -/
  feasible : Fin size → Set (EuclideanSpace ℝ (Fin n))
  /-- Context functions `f_i`. -/
  context : Fin size → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)
  /-- Observed optimal actions `x⋆_i`. -/
  optAction : Fin size → EuclideanSpace ℝ (Fin n)

/-- Dataset `D` is valid and consistent with unit cost `cStar`. -/
def IsConsistentDataset {n d : ℕ} (cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (D : OfflineDataset n d) : Prop :=
  ∀ i : Fin D.size, IsBoundedCompact n (D.feasible i) ∧ IsUnitLipschitz (D.context i) ∧
    D.optAction i ∈ forwardOptSet cStar.1 (D.feasible i) (D.context i)
theorem isConsistentDataset_def {n d : ℕ} (cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (D : OfflineDataset n d) :
    IsConsistentDataset cStar D = (∀ i : Fin D.size, IsBoundedCompact n (D.feasible i) ∧
      IsUnitLipschitz (D.context i) ∧
      D.optAction i ∈ forwardOptSet cStar.1 (D.feasible i) (D.context i)) := (rfl)
@[simp, grind =]
theorem isConsistentDataset_iff {n d : ℕ} {cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {D : OfflineDataset n d} :
    IsConsistentDataset cStar D ↔ ∀ i : Fin D.size, IsBoundedCompact n (D.feasible i) ∧
      IsUnitLipschitz (D.context i) ∧
      D.optAction i ∈ forwardOptSet cStar.1 (D.feasible i) (D.context i) := Iff.rfl

/-- Offline knowledge set `C(D)` of unit vectors `c ∈ S^d` consistent with `D`. -/
def offlineKnowledgeSet {n d : ℕ} (D : OfflineDataset n d) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  {c | ∀ (i : Fin D.size) (y : EuclideanSpace ℝ (Fin n)), y ∈ D.feasible i →
    ⟪D.context i (D.optAction i), c.1⟫_ℝ ≤ ⟪D.context i y, c.1⟫_ℝ}
theorem offlineKnowledgeSet_def {n d : ℕ} (D : OfflineDataset n d) :
    offlineKnowledgeSet D = {c | ∀ (i : Fin D.size) (y : EuclideanSpace ℝ (Fin n)),
      y ∈ D.feasible i → ⟪D.context i (D.optAction i), c.1⟫_ℝ ≤ ⟪D.context i y, c.1⟫_ℝ} := (rfl)
@[simp, grind =]
theorem mem_offlineKnowledgeSet_iff {n d : ℕ} {D : OfflineDataset n d}
    {c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    c ∈ offlineKnowledgeSet D ↔ ∀ (i : Fin D.size) (y : EuclideanSpace ℝ (Fin n)),
      y ∈ D.feasible i → ⟪D.context i (D.optAction i), c.1⟫_ℝ ≤ ⟪D.context i y, c.1⟫_ℝ :=
  Iff.rfl

/-- Any true cost vector consistent with `D` belongs to `offlineKnowledgeSet D`. -/
theorem mem_offlineKnowledgeSet_of_isConsistent {n d : ℕ}
    {cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} {D : OfflineDataset n d}
    (hD : IsConsistentDataset cStar D) : cStar ∈ offlineKnowledgeSet D :=
  fun i y hy ↦ ((isConsistentDataset_iff.1 hD) i).2.2.2 y hy

/-- An offline policy maps `(D, X, f)` to an action in `ℝ^n`. -/
abbrev OfflinePolicy (n d : ℕ) : Type :=
  OfflineDataset n d → Set (EuclideanSpace ℝ (Fin n)) →
    (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin n)

/-- Feasibility of an offline policy: `π D X f ∈ X` for normalized `X` and `1`-Lipschitz `f`. -/
def IsFeasibleOfflinePolicy {n d : ℕ} (π : OfflinePolicy n d) : Prop :=
  ∀ D X f, IsBoundedCompact n X → IsUnitLipschitz f → π D X f ∈ X
theorem isFeasibleOfflinePolicy_def {n d : ℕ} (π : OfflinePolicy n d) :
    IsFeasibleOfflinePolicy π =
      (∀ D X f, IsBoundedCompact n X → IsUnitLipschitz f → π D X f ∈ X) := (rfl)
@[simp, grind =]
theorem isFeasibleOfflinePolicy_iff {n d : ℕ} {π : OfflinePolicy n d} :
    IsFeasibleOfflinePolicy π ↔
      ∀ D X f, IsBoundedCompact n X → IsUnitLipschitz f → π D X f ∈ X := Iff.rfl

/-- Instantaneous offline regret `⟪f (π D X f) - f xStar, cStar.1⟫_ℝ`. -/
noncomputable def offlineRegret {n d : ℕ} (π : OfflinePolicy n d) (D : OfflineDataset n d)
    (cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin n)) : ℝ := ⟪f (π D X f) - f xStar, cStar.1⟫_ℝ
theorem offlineRegret_def {n d : ℕ} (π : OfflinePolicy n d) (D : OfflineDataset n d)
    (cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    offlineRegret π D cStar X f xStar = ⟪f (π D X f) - f xStar, cStar.1⟫_ℝ := (rfl)

/-- For a feasible offline policy and optimal `xStar`, `offlineRegret` is nonnegative. -/
theorem offlineRegret_nonneg {n d : ℕ} {π : OfflinePolicy n d} (hπ : IsFeasibleOfflinePolicy π)
    {D : OfflineDataset n d} {cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin n)} (hX : IsBoundedCompact n X) (hf : IsUnitLipschitz f)
    (hxStar : xStar ∈ forwardOptSet cStar.1 X f) : 0 ≤ offlineRegret π D cStar X f xStar := by
  rw [offlineRegret_def]; exact forwardOptSet_sub_nonneg hxStar (hπ D X f hX hf)

/-- For a feasible offline policy, normalized `X`, and `1`-Lipschitz `f`, `offlineRegret ≤ 1`. -/
theorem offlineRegret_le_one {n d : ℕ} {π : OfflinePolicy n d} (hπ : IsFeasibleOfflinePolicy π)
    {D : OfflineDataset n d} {cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin n)} (hX : IsBoundedCompact n X) (hf : IsUnitLipschitz f)
    (hxStar : xStar ∈ forwardOptSet cStar.1 X f) : offlineRegret π D cStar X f xStar ≤ 1 := by
  rw [offlineRegret_def]
  exact inner_sub_le_one_of_isBoundedCompact hX hf (hπ D X f hX hf) hxStar.1 cStar

/-- Worst-case offline regret `WCR^π(D)` over `cStar ∈ offlineKnowledgeSet D`, `X`, `f`, and
`xStar ∈ forwardOptSet cStar.1 X f`. -/
noncomputable def offlineWorstCaseRegret {n d : ℕ} (π : OfflinePolicy n d)
    (D : OfflineDataset n d) : ℝ :=
  sSup {r : ℝ | ∃ cStar ∈ offlineKnowledgeSet D, ∃ X f xStar,
    IsBoundedCompact n X ∧ IsUnitLipschitz f ∧ xStar ∈ forwardOptSet cStar.1 X f ∧
    offlineRegret π D cStar X f xStar = r}
theorem offlineWorstCaseRegret_def {n d : ℕ} (π : OfflinePolicy n d) (D : OfflineDataset n d) :
    offlineWorstCaseRegret π D = sSup {r : ℝ | ∃ cStar ∈ offlineKnowledgeSet D, ∃ X f xStar,
      IsBoundedCompact n X ∧ IsUnitLipschitz f ∧ xStar ∈ forwardOptSet cStar.1 X f ∧
      offlineRegret π D cStar X f xStar = r} := (rfl)

/-- For a feasible offline policy, `0 ≤ offlineWorstCaseRegret π D`. -/
theorem offlineWorstCaseRegret_nonneg {n d : ℕ} {π : OfflinePolicy n d}
    (hπ : IsFeasibleOfflinePolicy π) (D : OfflineDataset n d) :
    0 ≤ offlineWorstCaseRegret π D := by
  rw [offlineWorstCaseRegret_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, _, _, _, hX, hf, hxStar, hr⟩ ↦
    hr ▸ offlineRegret_nonneg hπ hX hf hxStar

/-- For a feasible offline policy, `offlineWorstCaseRegret π D ≤ 1`. -/
theorem offlineWorstCaseRegret_le_one {n d : ℕ} {π : OfflinePolicy n d}
    (hπ : IsFeasibleOfflinePolicy π) (D : OfflineDataset n d) :
    offlineWorstCaseRegret π D ≤ 1 := by
  rw [offlineWorstCaseRegret_def]
  exact Real.sSup_le
    (fun _ ⟨_, _, _, _, _, hX, hf, hxStar, hr⟩ ↦ hr ▸ offlineRegret_le_one hπ hX hf hxStar)
    zero_le_one

/-- Any valid offline instance gives a lower bound on `offlineWorstCaseRegret`. -/
theorem le_offlineWorstCaseRegret {n d : ℕ} {π : OfflinePolicy n d}
    (hπ : IsFeasibleOfflinePolicy π) {D : OfflineDataset n d}
    {cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hcStar : cStar ∈ offlineKnowledgeSet D) {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin n)} (hX : IsBoundedCompact n X) (hf : IsUnitLipschitz f)
    (hxStar : xStar ∈ forwardOptSet cStar.1 X f) :
    offlineRegret π D cStar X f xStar ≤ offlineWorstCaseRegret π D := by
  rw [offlineWorstCaseRegret_def]
  exact le_csSup ⟨1, fun _ ⟨_, _, _, _, _, hX', hf', hxStar', hr⟩ ↦
      hr ▸ offlineRegret_le_one hπ hX' hf' hxStar'⟩
    ⟨cStar, hcStar, X, f, xStar, hX, hf, hxStar, rfl⟩

/-- Proxy offline policy predicate: whenever `offlineKnowledgeSet D` is nonempty, `π D X f`
solves `forwardOptSet cPi.1 X f` for a single proxy cost `cPi ∈ S^d`. -/
def IsProxyOfflinePolicy {n d : ℕ} (π : OfflinePolicy n d) : Prop :=
  ∀ D : OfflineDataset n d, (offlineKnowledgeSet D).Nonempty →
    ∃ cPi : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ X f, IsBoundedCompact n X → IsUnitLipschitz f → π D X f ∈ forwardOptSet cPi.1 X f
theorem isProxyOfflinePolicy_def {n d : ℕ} (π : OfflinePolicy n d) :
    IsProxyOfflinePolicy π = (∀ D : OfflineDataset n d, (offlineKnowledgeSet D).Nonempty →
      ∃ cPi : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∀ X f, IsBoundedCompact n X → IsUnitLipschitz f →
          π D X f ∈ forwardOptSet cPi.1 X f) := (rfl)
@[simp, grind =]
theorem isProxyOfflinePolicy_iff {n d : ℕ} {π : OfflinePolicy n d} :
    IsProxyOfflinePolicy π ↔ ∀ D : OfflineDataset n d, (offlineKnowledgeSet D).Nonempty →
      ∃ cPi : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∀ X f, IsBoundedCompact n X → IsUnitLipschitz f →
          π D X f ∈ forwardOptSet cPi.1 X f := Iff.rfl

section ProxyLossVars
variable (n : ℕ) {d : ℕ} (cPi cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)

/-- Worst-case regret loss `L(cPi, cStar)` of proxy cost `cPi` against true cost `cStar`. -/
noncomputable def proxyWorstCaseLoss : ℝ :=
  sSup {r : ℝ | ∃ X : Set (EuclideanSpace ℝ (Fin n)),
    ∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d),
    ∃ xPi xStar : EuclideanSpace ℝ (Fin n), IsBoundedCompact n X ∧ IsUnitLipschitz f ∧
    xPi ∈ forwardOptSet cPi.1 X f ∧ xStar ∈ forwardOptSet cStar.1 X f ∧
    ⟪f xPi - f xStar, cStar.1⟫_ℝ = r}
theorem proxyWorstCaseLoss_def : proxyWorstCaseLoss n cPi cStar =
    sSup {r : ℝ | ∃ X : Set (EuclideanSpace ℝ (Fin n)),
      ∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d),
      ∃ xPi xStar : EuclideanSpace ℝ (Fin n), IsBoundedCompact n X ∧ IsUnitLipschitz f ∧
      xPi ∈ forwardOptSet cPi.1 X f ∧ xStar ∈ forwardOptSet cStar.1 X f ∧
      ⟪f xPi - f xStar, cStar.1⟫_ℝ = r} := (rfl)

/-- `proxyWorstCaseLoss n cPi cStar` is nonnegative. -/
theorem proxyWorstCaseLoss_nonneg : 0 ≤ proxyWorstCaseLoss n cPi cStar := by
  rw [proxyWorstCaseLoss_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, hxPi, hxStar, hr⟩ ↦
    hr ▸ forwardOptSet_sub_nonneg hxStar hxPi.1

/-- `proxyWorstCaseLoss n cPi cStar` is at most `1`. -/
theorem proxyWorstCaseLoss_le_one : proxyWorstCaseLoss n cPi cStar ≤ 1 := by
  rw [proxyWorstCaseLoss_def]
  exact Real.sSup_le (fun _ ⟨_, _, _, _, hX, hf, hxPi, hxStar, hr⟩ ↦
    hr ▸ inner_sub_le_one_of_isBoundedCompact hX hf hxPi.1 hxStar.1 cStar) zero_le_one

end ProxyLossVars

/-- Any valid proxy comparison instance bounds `proxyWorstCaseLoss` from below. -/
theorem le_proxyWorstCaseLoss {n d : ℕ}
    {cPi cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xPi xStar : EuclideanSpace ℝ (Fin n)} (hX : IsBoundedCompact n X) (hf : IsUnitLipschitz f)
    (hxPi : xPi ∈ forwardOptSet cPi.1 X f) (hxStar : xStar ∈ forwardOptSet cStar.1 X f) :
    ⟪f xPi - f xStar, cStar.1⟫_ℝ ≤ proxyWorstCaseLoss n cPi cStar := by
  rw [proxyWorstCaseLoss_def]
  exact le_csSup ⟨1, fun _ ⟨_, _, _, _, hX', hf', hxPi', hxStar', hr⟩ ↦
      hr ▸ inner_sub_le_one_of_isBoundedCompact hX' hf' hxPi'.1 hxStar'.1 cStar⟩
    ⟨X, f, xPi, xStar, hX, hf, hxPi, hxStar, rfl⟩

/-- Uncertainty angle `α(C)` of `C ⊆ ℝ^d` via `InnerProductGeometry.sphericalCircumradius`. -/
noncomputable def uncertaintyAngle {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  InnerProductGeometry.sphericalCircumradius C
theorem uncertaintyAngle_def {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) :
    uncertaintyAngle C = InnerProductGeometry.sphericalCircumradius C := (rfl)
/-- `uncertaintyAngle C` is nonnegative. -/
theorem uncertaintyAngle_nonneg {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ uncertaintyAngle C := InnerProductGeometry.sphericalCircumradius_nonneg C
/-- `uncertaintyAngle C` is at most `π`. -/
theorem uncertaintyAngle_le_pi {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) :
    uncertaintyAngle C ≤ Real.pi := InnerProductGeometry.sphericalCircumradius_le_pi C

/-- Circumcenter predicate `IsCircumcenter C u` on `S^d`. -/
def IsCircumcenter {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : Prop :=
  InnerProductGeometry.IsSphericalCircumcenter C u
theorem isCircumcenter_def {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    IsCircumcenter C u = InnerProductGeometry.IsSphericalCircumcenter C u := (rfl)
@[simp, grind =]
theorem isCircumcenter_iff {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    IsCircumcenter C u ↔ InnerProductGeometry.IsSphericalCircumcenter C u := Iff.rfl

/-- The class `Λ(ᾱ)` of nonempty, closed, weakly geodesically convex subsets of `S^d` with
`uncertaintyAngle ≤ alphaBar`. -/
def LambdaClass (d : ℕ) (alphaBar : ℝ) :
    Set (Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
  {C | C.Nonempty ∧ IsClosed C ∧ InnerProductGeometry.IsWeaklyGeodesicallyConvex C ∧
    uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C) ≤ alphaBar}
theorem lambdaClass_def (d : ℕ) (alphaBar : ℝ) :
    LambdaClass d alphaBar =
      {C | C.Nonempty ∧ IsClosed C ∧ InnerProductGeometry.IsWeaklyGeodesicallyConvex C ∧
        uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C) ≤ alphaBar} :=
  (rfl)
@[simp, grind =]
theorem mem_lambdaClass_iff {d : ℕ} {alphaBar : ℝ}
    {C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} :
    C ∈ LambdaClass d alphaBar ↔ C.Nonempty ∧ IsClosed C ∧
      InnerProductGeometry.IsWeaklyGeodesicallyConvex C ∧
      uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C) ≤ alphaBar := Iff.rfl

private lemma exists_isCircumcenter_of_one_le {d : ℕ} (hd : 1 ≤ d)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : C.Nonempty) :
    ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, IsCircumcenter C u := by
  have : NeZero d := ⟨by omega⟩; exact InnerProductGeometry.exists_isSphericalCircumcenter hC

/-- Canonical selection of a circumcenter of a nonempty subset `C ⊆ ℝ^d` when `1 ≤ d`. -/
noncomputable def circumcenterSelect {d : ℕ} (hd : 1 ≤ d)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : C.Nonempty) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  Classical.choose (exists_isCircumcenter_of_one_le hd hC)

/-- `circumcenterSelect hd hC` satisfies `IsCircumcenter C`. -/
theorem circumcenterSelect_spec {d : ℕ} (hd : 1 ≤ d)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : C.Nonempty) :
    IsCircumcenter C (circumcenterSelect hd hC) :=
  Classical.choose_spec (exists_isCircumcenter_of_one_le hd hC)

/-- When `(C \ {0}).Nonempty` and `uncertaintyAngle C < π / 2`, `circumcenterSelect hd hC`
equals any circumcenter of `C`. -/
theorem circumcenterSelect_eq_of_isCircumcenter {d : ℕ} (hd : 1 ≤ d)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : C.Nonempty) (hC0 : (C \ {0}).Nonempty)
    (hα : uncertaintyAngle C < Real.pi / 2)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hu : IsCircumcenter C u) :
    circumcenterSelect hd hC = u := (circumcenterSelect_spec hd hC).unique hC0 hα hu

end OfflineSetting

/-! ### 3. Online Setting, Histories, and Effective Difference -/

section OnlineSetting

/-- Information history `ℐ_t` available at the start of 0-indexed period `t`. -/
@[ext]
structure OnlineHistory (n d : ℕ) (t : ℕ) where
  /-- Past feasible sets `X_s` (`s < t`). -/
  pastFeasible : Fin t → Set (EuclideanSpace ℝ (Fin n))
  /-- Past context functions `f_s` (`s < t`). -/
  pastContext : Fin t → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)
  /-- Past chosen actions `x_s^π` (`s < t`). -/
  pastChosen : Fin t → EuclideanSpace ℝ (Fin n)
  /-- Past optimal actions `x_s^⋆` (`s < t`). -/
  pastOptimal : Fin t → EuclideanSpace ℝ (Fin n)
  /-- Current period feasible set `X_t`. -/
  currFeasible : Set (EuclideanSpace ℝ (Fin n))
  /-- Current period context function `f_t`. -/
  currContext : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)

/-- Non-anticipatory online policy mapping period `t` and `OnlineHistory n d t` to `ℝ^n`. -/
abbrev OnlinePolicy (n d : ℕ) : Type :=
  (t : ℕ) → OnlineHistory n d t → EuclideanSpace ℝ (Fin n)

/-- Feasibility of an online policy: `π t h ∈ h.currFeasible` for normalized `h.currFeasible`
and `1`-Lipschitz `h.currContext`. -/
def IsFeasibleOnlinePolicy {n d : ℕ} (π : OnlinePolicy n d) : Prop :=
  ∀ (t : ℕ) (h : OnlineHistory n d t),
    IsBoundedCompact n h.currFeasible → IsUnitLipschitz h.currContext → π t h ∈ h.currFeasible
theorem isFeasibleOnlinePolicy_def {n d : ℕ} (π : OnlinePolicy n d) :
    IsFeasibleOnlinePolicy π = (∀ (t : ℕ) (h : OnlineHistory n d t),
      IsBoundedCompact n h.currFeasible → IsUnitLipschitz h.currContext →
      π t h ∈ h.currFeasible) := (rfl)
@[simp, grind =]
theorem isFeasibleOnlinePolicy_iff {n d : ℕ} {π : OnlinePolicy n d} :
    IsFeasibleOnlinePolicy π ↔ ∀ (t : ℕ) (h : OnlineHistory n d t),
      IsBoundedCompact n h.currFeasible → IsUnitLipschitz h.currContext →
      π t h ∈ h.currFeasible := Iff.rfl

/-- Online knowledge set `C(ℐ_t)` of `c ∈ C₀` consistent with past observations in `h`. -/
def onlineKnowledgeSet {n d : ℕ} (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    {t : ℕ} (h : OnlineHistory n d t) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  {c ∈ C₀ | ∀ (s : Fin t) (y : EuclideanSpace ℝ (Fin n)), y ∈ h.pastFeasible s →
    ⟪h.pastContext s (h.pastOptimal s), c.1⟫_ℝ ≤ ⟪h.pastContext s y, c.1⟫_ℝ}
theorem onlineKnowledgeSet_def {n d : ℕ}
    (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    {t : ℕ} (h : OnlineHistory n d t) :
    onlineKnowledgeSet C₀ h = {c ∈ C₀ | ∀ (s : Fin t) (y : EuclideanSpace ℝ (Fin n)),
      y ∈ h.pastFeasible s →
      ⟪h.pastContext s (h.pastOptimal s), c.1⟫_ℝ ≤ ⟪h.pastContext s y, c.1⟫_ℝ} := (rfl)
@[simp, grind =]
theorem mem_onlineKnowledgeSet_iff {n d : ℕ}
    {C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} {t : ℕ} {h : OnlineHistory n d t}
    {c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    c ∈ onlineKnowledgeSet C₀ h ↔ c ∈ C₀ ∧ ∀ (s : Fin t) (y : EuclideanSpace ℝ (Fin n)),
      y ∈ h.pastFeasible s →
      ⟪h.pastContext s (h.pastOptimal s), c.1⟫_ℝ ≤ ⟪h.pastContext s y, c.1⟫_ℝ := Iff.rfl

/-- Every online knowledge set is contained in `C₀`. -/
theorem onlineKnowledgeSet_subset {n d : ℕ}
    (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) {t : ℕ}
    (h : OnlineHistory n d t) : onlineKnowledgeSet C₀ h ⊆ C₀ := fun _ hc ↦ hc.1

@[simp]
theorem onlineKnowledgeSet_zero {n d : ℕ}
    (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (h : OnlineHistory n d 0) :
    onlineKnowledgeSet C₀ h = C₀ := by
  ext c; simp only [mem_onlineKnowledgeSet_iff, and_iff_left_iff_imp]; intro _ s
  exact Fin.elim0 s

section HistoryAt

variable {n d : ℕ} (π : OnlinePolicy n d) (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
  (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
  (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n))

/-- Recursively constructed history `ℐ_t` induced by policy `π` and `(Xseq, fseq, xStarSeq)`. -/
def historyAt : (t : ℕ) → OnlineHistory n d t
  | t =>
    { pastFeasible := fun s ↦ Xseq s.1
      pastContext := fun s ↦ fseq s.1
      pastChosen := fun s ↦ π s.1 (historyAt s.1)
      pastOptimal := fun s ↦ xStarSeq s.1
      currFeasible := Xseq t
      currContext := fseq t }
decreasing_by exact s.isLt

/-- Action `x_t^π` selected by `π` at period `t` along `(Xseq, fseq, xStarSeq)`. -/
def playAction (t : ℕ) : EuclideanSpace ℝ (Fin n) := π t (historyAt π Xseq fseq xStarSeq t)
theorem playAction_def (t : ℕ) :
    playAction π Xseq fseq xStarSeq t = π t (historyAt π Xseq fseq xStarSeq t) := (rfl)

@[simp] theorem historyAt_pastFeasible (t : ℕ) (s : Fin t) :
    (historyAt π Xseq fseq xStarSeq t).pastFeasible s = Xseq s.1 := by rw [historyAt]
@[simp] theorem historyAt_pastContext (t : ℕ) (s : Fin t) :
    (historyAt π Xseq fseq xStarSeq t).pastContext s = fseq s.1 := by rw [historyAt]
@[simp] theorem historyAt_pastChosen (t : ℕ) (s : Fin t) :
    (historyAt π Xseq fseq xStarSeq t).pastChosen s = playAction π Xseq fseq xStarSeq s.1 := by
  rw [historyAt, playAction_def]
@[simp] theorem historyAt_pastOptimal (t : ℕ) (s : Fin t) :
    (historyAt π Xseq fseq xStarSeq t).pastOptimal s = xStarSeq s.1 := by rw [historyAt]
@[simp] theorem historyAt_currFeasible (t : ℕ) :
    (historyAt π Xseq fseq xStarSeq t).currFeasible = Xseq t := by rw [historyAt]
@[simp] theorem historyAt_currContext (t : ℕ) :
    (historyAt π Xseq fseq xStarSeq t).currContext = fseq t := by rw [historyAt]

/-- Stepwise intersection formula for `onlineKnowledgeSet` along `historyAt`. -/
theorem onlineKnowledgeSet_historyAt_succ
    (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (t : ℕ) :
    onlineKnowledgeSet C₀ (historyAt π Xseq fseq xStarSeq (t + 1)) =
      onlineKnowledgeSet C₀ (historyAt π Xseq fseq xStarSeq t) ∩
        {c | ∀ y ∈ Xseq t, ⟪fseq t (xStarSeq t), c.1⟫_ℝ ≤ ⟪fseq t y, c.1⟫_ℝ} := by
  ext c
  simp only [mem_onlineKnowledgeSet_iff, historyAt_pastFeasible, historyAt_pastContext,
    historyAt_pastOptimal, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hc₀, h⟩
    refine ⟨⟨hc₀, fun s y hy ↦ h s.castSucc y hy⟩, fun y hy ↦ ?_⟩
    simpa using h ⟨t, Nat.lt_succ_self t⟩ y hy
  · rintro ⟨⟨hc₀, hprev⟩, hcurr⟩
    refine ⟨hc₀, fun s y hy ↦ ?_⟩
    by_cases hs : s.1 < t
    · exact hprev ⟨s.1, hs⟩ y hy
    · have hst : s.1 = t := by omega
      rw [hst] at hy ⊢; exact hcurr y hy

/-- `onlineKnowledgeSet` along `historyAt` is antitone in the period index `t`. -/
theorem onlineKnowledgeSet_antitone (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    Antitone (fun t ↦ onlineKnowledgeSet C₀ (historyAt π Xseq fseq xStarSeq t)) :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [onlineKnowledgeSet_historyAt_succ]; exact Set.inter_subset_left

end HistoryAt

/-- Along a valid sequence, a feasible online policy chooses a feasible action at period `t`. -/
theorem playAction_mem_feasible {n d : ℕ} {π : OnlinePolicy n d} (hπ : IsFeasibleOnlinePolicy π)
    (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) {t : ℕ} (hX : IsBoundedCompact n (Xseq t))
    (hf : IsUnitLipschitz (fseq t)) : playAction π Xseq fseq xStarSeq t ∈ Xseq t := by
  rw [playAction_def]
  have hmem := hπ t (historyAt π Xseq fseq xStarSeq t) (by simpa using hX) (by simpa using hf)
  simpa using hmem

/-- A true cost vector `cStar ∈ C₀` consistent with revealed optimal actions up to `t` stays
in `onlineKnowledgeSet C₀ (historyAt π Xseq fseq xStarSeq t)`. -/
theorem mem_onlineKnowledgeSet_true {n d : ℕ} (π : OnlinePolicy n d)
    {C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hc₀ : cStar ∈ C₀)
    {Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ}
    (hopt : ∀ s < t, xStarSeq s ∈ forwardOptSet cStar.1 (Xseq s) (fseq s)) :
    cStar ∈ onlineKnowledgeSet C₀ (historyAt π Xseq fseq xStarSeq t) := by
  rw [mem_onlineKnowledgeSet_iff]
  refine ⟨hc₀, fun s y hy ↦ ?_⟩
  simp only [historyAt_pastFeasible, historyAt_pastContext, historyAt_pastOptimal] at hy ⊢
  exact (hopt s.1 s.2).2 y hy

/-- Cumulative online regret `R_T^π(cStar, Xseq, fseq)` over `T` periods `0, …, T - 1`. -/
noncomputable def onlineRegret {n d : ℕ} (π : OnlinePolicy n d) (T : ℕ)
    (cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ t ∈ Finset.range T,
    ⟪fseq t (playAction π Xseq fseq xStarSeq t) - fseq t (xStarSeq t), cStar.1⟫_ℝ
theorem onlineRegret_def {n d : ℕ} (π : OnlinePolicy n d) (T : ℕ)
    (cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    onlineRegret π T cStar Xseq fseq xStarSeq = ∑ t ∈ Finset.range T,
      ⟪fseq t (playAction π Xseq fseq xStarSeq t) - fseq t (xStarSeq t), cStar.1⟫_ℝ := (rfl)

/-- For a feasible online policy on a valid sequence, `onlineRegret` is nonnegative. -/
theorem onlineRegret_nonneg {n d : ℕ} {π : OnlinePolicy n d} (hπ : IsFeasibleOnlinePolicy π)
    {T : ℕ} {cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hvalid : ∀ t < T, IsBoundedCompact n (Xseq t) ∧ IsUnitLipschitz (fseq t) ∧
      xStarSeq t ∈ forwardOptSet cStar.1 (Xseq t) (fseq t)) :
    0 ≤ onlineRegret π T cStar Xseq fseq xStarSeq := by
  rw [onlineRegret_def]
  refine Finset.sum_nonneg fun t ht ↦ ?_
  obtain ⟨hX, hf, hxStar⟩ := hvalid t (Finset.mem_range.1 ht)
  exact forwardOptSet_sub_nonneg hxStar (playAction_mem_feasible hπ Xseq fseq xStarSeq hX hf)

/-- For a feasible online policy on a valid sequence, `onlineRegret` is at most `T`. -/
theorem onlineRegret_le_T {n d : ℕ} {π : OnlinePolicy n d} (hπ : IsFeasibleOnlinePolicy π)
    {T : ℕ} {cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hvalid : ∀ t < T, IsBoundedCompact n (Xseq t) ∧ IsUnitLipschitz (fseq t) ∧
      xStarSeq t ∈ forwardOptSet cStar.1 (Xseq t) (fseq t)) :
    onlineRegret π T cStar Xseq fseq xStarSeq ≤ (T : ℝ) := by
  rw [onlineRegret_def]
  calc ∑ t ∈ Finset.range T,
        ⟪fseq t (playAction π Xseq fseq xStarSeq t) - fseq t (xStarSeq t), cStar.1⟫_ℝ
      ≤ ∑ _t ∈ Finset.range T, (1 : ℝ) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        obtain ⟨hX, hf, hxStar⟩ := hvalid t (Finset.mem_range.1 ht)
        exact inner_sub_le_one_of_isBoundedCompact hX hf
          (playAction_mem_feasible hπ Xseq fseq xStarSeq hX hf) hxStar.1 cStar
    _ = (T : ℝ) := by simp

/-- Worst-case `T`-period online regret `WCR_T^π(C₀)`. -/
noncomputable def onlineWorstCaseRegret {n d : ℕ} (π : OnlinePolicy n d) (T : ℕ)
    (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) : ℝ :=
  sSup {r : ℝ | ∃ cStar ∈ C₀, ∃ Xseq fseq xStarSeq,
    (∀ t < T, IsBoundedCompact n (Xseq t) ∧ IsUnitLipschitz (fseq t) ∧
      xStarSeq t ∈ forwardOptSet cStar.1 (Xseq t) (fseq t)) ∧
    onlineRegret π T cStar Xseq fseq xStarSeq = r}
theorem onlineWorstCaseRegret_def {n d : ℕ} (π : OnlinePolicy n d) (T : ℕ)
    (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    onlineWorstCaseRegret π T C₀ = sSup {r : ℝ | ∃ cStar ∈ C₀, ∃ Xseq fseq xStarSeq,
      (∀ t < T, IsBoundedCompact n (Xseq t) ∧ IsUnitLipschitz (fseq t) ∧
        xStarSeq t ∈ forwardOptSet cStar.1 (Xseq t) (fseq t)) ∧
      onlineRegret π T cStar Xseq fseq xStarSeq = r} := (rfl)

/-- For a feasible online policy, `0 ≤ onlineWorstCaseRegret π T C₀`. -/
theorem onlineWorstCaseRegret_nonneg {n d : ℕ} {π : OnlinePolicy n d}
    (hπ : IsFeasibleOnlinePolicy π) (T : ℕ)
    (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    0 ≤ onlineWorstCaseRegret π T C₀ := by
  rw [onlineWorstCaseRegret_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, _, _, _, hvalid, hr⟩ ↦ hr ▸ onlineRegret_nonneg hπ hvalid

/-- For a feasible online policy, `onlineWorstCaseRegret π T C₀ ≤ T`. -/
theorem onlineWorstCaseRegret_le_T {n d : ℕ} {π : OnlinePolicy n d}
    (hπ : IsFeasibleOnlinePolicy π) (T : ℕ)
    (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    onlineWorstCaseRegret π T C₀ ≤ (T : ℝ) := by
  rw [onlineWorstCaseRegret_def]
  exact Real.sSup_le
    (fun _ ⟨_, _, _, _, _, hvalid, hr⟩ ↦ hr ▸ onlineRegret_le_T hπ hvalid) (Nat.cast_nonneg T)

/-- Any valid online instance sequence gives a lower bound on `onlineWorstCaseRegret`. -/
theorem le_onlineWorstCaseRegret {n d : ℕ} {π : OnlinePolicy n d} (hπ : IsFeasibleOnlinePolicy π)
    {T : ℕ} {C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hcStar : cStar ∈ C₀)
    {Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hvalid : ∀ t < T, IsBoundedCompact n (Xseq t) ∧ IsUnitLipschitz (fseq t) ∧
      xStarSeq t ∈ forwardOptSet cStar.1 (Xseq t) (fseq t)) :
    onlineRegret π T cStar Xseq fseq xStarSeq ≤ onlineWorstCaseRegret π T C₀ := by
  rw [onlineWorstCaseRegret_def]
  exact le_csSup ⟨(T : ℝ), fun _ ⟨_, _, _, _, _, hv, hr⟩ ↦ hr ▸ onlineRegret_le_T hπ hv⟩
    ⟨cStar, hcStar, Xseq, fseq, xStarSeq, hvalid, rfl⟩

/-- Normalized effective difference `δ_t^π`: `(f xPi - f xStar) / ‖f xPi - f xStar‖`, or `0` if
`f xPi = f xStar`. -/
noncomputable def effectiveDiff {n d : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xPi xStar : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin d) :=
  ‖f xPi - f xStar‖⁻¹ • (f xPi - f xStar)
theorem effectiveDiff_def {n d : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xPi xStar : EuclideanSpace ℝ (Fin n)) :
    effectiveDiff f xPi xStar = ‖f xPi - f xStar‖⁻¹ • (f xPi - f xStar) := (rfl)
@[simp]
theorem effectiveDiff_of_eq {n d : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    {xPi xStar : EuclideanSpace ℝ (Fin n)} (h : f xPi = f xStar) :
    effectiveDiff f xPi xStar = 0 := by simp [effectiveDiff_def, h]

/-- `effectiveDiff` vanishes iff `f xPi = f xStar`. -/
theorem effectiveDiff_eq_zero_iff {n d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xPi xStar : EuclideanSpace ℝ (Fin n)} : effectiveDiff f xPi xStar = 0 ↔ f xPi = f xStar := by
  rw [effectiveDiff_def, smul_eq_zero, inv_eq_zero, norm_eq_zero, sub_eq_zero, or_self]

/-- `effectiveDiff` always has norm at most `1`. -/
theorem norm_effectiveDiff_le_one {n d : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xPi xStar : EuclideanSpace ℝ (Fin n)) : ‖effectiveDiff f xPi xStar‖ ≤ 1 := by
  by_cases h : f xPi = f xStar
  · simp [h]
  · rw [effectiveDiff_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (norm_pos_iff.2 (sub_ne_zero.2 h)).ne']

/-- When `f xPi ≠ f xStar`, `effectiveDiff` has unit norm. -/
theorem norm_effectiveDiff_eq_one_of_ne {n d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xPi xStar : EuclideanSpace ℝ (Fin n)} (h : f xPi ≠ f xStar) :
    ‖effectiveDiff f xPi xStar‖ = 1 := by
  rw [effectiveDiff_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_pos_iff.2 (sub_ne_zero.2 h)).ne'

/-- If `xStar` is optimal for `c` on `X` and `xPi ∈ X`, `0 ≤ ⟪effectiveDiff f xPi xStar, c⟫_ℝ`.
-/
theorem inner_effectiveDiff_nonneg_of_opt {n d : ℕ} {c : EuclideanSpace ℝ (Fin d)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xPi xStar : EuclideanSpace ℝ (Fin n)} (hxPi : xPi ∈ X)
    (hxStar : xStar ∈ forwardOptSet c X f) : 0 ≤ ⟪effectiveDiff f xPi xStar, c⟫_ℝ := by
  rw [effectiveDiff_def, real_inner_smul_left]
  exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (forwardOptSet_sub_nonneg hxStar hxPi)

/-- If `xPi` is optimal for `cPi` on `X` and `xStar ∈ X`,
`⟪effectiveDiff f xPi xStar, cPi⟫_ℝ ≤ 0`. -/
theorem inner_effectiveDiff_nonpos_of_proxy {n d : ℕ} {cPi : EuclideanSpace ℝ (Fin d)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xPi xStar : EuclideanSpace ℝ (Fin n)} (hxPi : xPi ∈ forwardOptSet cPi X f)
    (hxStar : xStar ∈ X) : ⟪effectiveDiff f xPi xStar, cPi⟫_ℝ ≤ 0 := by
  rw [effectiveDiff_def, real_inner_smul_left]
  have hle : ⟪f xPi - f xStar, cPi⟫_ℝ ≤ 0 := by
    rw [inner_sub_left, sub_nonpos]; exact hxPi.2 xStar hxStar
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg _)) hle

/-- Exact decomposition of instantaneous regret via `effectiveDiff`. -/
theorem regret_eq_norm_mul_inner_effectiveDiff {n d : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xPi xStar : EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin d)) :
    ⟪f xPi - f xStar, c⟫_ℝ = ‖f xPi - f xStar‖ * ⟪effectiveDiff f xPi xStar, c⟫_ℝ := by
  by_cases h : f xPi = f xStar
  · simp [h]
  · have hpos : 0 < ‖f xPi - f xStar‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
    rw [effectiveDiff_def, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- Under normalization, instantaneous regret is bounded by `⟪effectiveDiff f xPi xStar, c⟫_ℝ`.
-/
theorem regret_le_inner_effectiveDiff {n d : ℕ} {c : EuclideanSpace ℝ (Fin d)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xPi xStar : EuclideanSpace ℝ (Fin n)} (hX : IsBoundedCompact n X) (hf : IsUnitLipschitz f)
    (hxPi : xPi ∈ X) (hxStar : xStar ∈ forwardOptSet c X f) :
    ⟪f xPi - f xStar, c⟫_ℝ ≤ ⟪effectiveDiff f xPi xStar, c⟫_ℝ := by
  rw [regret_eq_norm_mul_inner_effectiveDiff]
  exact mul_le_of_le_one_left (inner_effectiveDiff_nonneg_of_opt hxPi hxStar)
    (norm_sub_le_of_isBoundedCompact hX hf hxPi hxStar.1)

private lemma nontrivial_of_sphere_nonempty {E : Type*} [NormedAddCommGroup E]
    {S : Set (Metric.sphere (0 : E) 1)} (hS : S.Nonempty) : Nontrivial E := by
  obtain ⟨u, _⟩ := hS
  refine ⟨⟨(u : E), 0, fun h0 ↦ ?_⟩⟩
  have hn := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at hn; exact zero_ne_one hn

private noncomputable def greedyCircumcenterVec {n d : ℕ}
    (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) {t : ℕ}
    (h : OnlineHistory n d t) : EuclideanSpace ℝ (Fin d) :=
  @dite _ (onlineKnowledgeSet C₀ h).Nonempty (Classical.propDecidable _)
    (fun hC ↦
      have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_of_sphere_nonempty hC
      (Classical.choose (InnerProductGeometry.exists_isSphericalCircumcenter
        (hC.image (Subtype.val : _ → EuclideanSpace ℝ (Fin d))))).1)
    (fun _ ↦ 0)

/-- The greedy circumcenter policy `π_greedy`: select an optimal action in
`forwardOptSet c h.currFeasible h.currContext`, where `c` is a circumcenter of
`onlineKnowledgeSet C₀ h`. -/
noncomputable def greedyCircumcenterPolicy (n : ℕ) {d : ℕ}
    (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) : OnlinePolicy n d :=
  fun _t h ↦
    let c := greedyCircumcenterVec C₀ h
    @dite _ (forwardOptSet c h.currFeasible h.currContext).Nonempty (Classical.propDecidable _)
      (fun hopt ↦ Classical.choose hopt) (fun _ ↦ 0)

/-- `greedyCircumcenterPolicy n C₀` is always a feasible online policy. -/
theorem isFeasibleOnlinePolicy_greedyCircumcenterPolicy (n : ℕ) {d : ℕ}
    (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    IsFeasibleOnlinePolicy (greedyCircumcenterPolicy n C₀) := by
  intro t h hX hf; dsimp only [greedyCircumcenterPolicy]
  split_ifs with hopt
  · exact (Classical.choose_spec hopt).1
  · exact absurd (forwardOptSet_nonempty _ hX hf) hopt

/-- When `onlineKnowledgeSet C₀ h` is nonempty and the current problem is valid,
`greedyCircumcenterPolicy n C₀ t h` is optimal for some circumcenter of `onlineKnowledgeSet C₀ h`.
-/
theorem greedyCircumcenterPolicy_mem_forwardOptSet {n d : ℕ}
    {C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} {t : ℕ} {h : OnlineHistory n d t}
    (hC : (onlineKnowledgeSet C₀ h).Nonempty) (hX : IsBoundedCompact n h.currFeasible)
    (hf : IsUnitLipschitz h.currContext) :
    ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      IsCircumcenter ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) ''
        onlineKnowledgeSet C₀ h) u ∧
      greedyCircumcenterPolicy n C₀ t h ∈ forwardOptSet u.1 h.currFeasible h.currContext := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_of_sphere_nonempty hC
  let hex := InnerProductGeometry.exists_isSphericalCircumcenter
    (hC.image (Subtype.val : _ → EuclideanSpace ℝ (Fin d)))
  let u := Classical.choose hex
  have hu : IsCircumcenter ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) ''
      onlineKnowledgeSet C₀ h) u := isCircumcenter_iff.2 (Classical.choose_spec hex)
  have hvec : greedyCircumcenterVec C₀ h = u.1 := by
    dsimp only [greedyCircumcenterVec]; split_ifs; rfl
  refine ⟨u, hu, ?_⟩
  dsimp only [greedyCircumcenterPolicy]; rw [hvec]
  split_ifs with hopt
  · exact Classical.choose_spec hopt
  · exact absurd (forwardOptSet_nonempty u.1 hX hf) hopt

/-- When `onlineKnowledgeSet C₀ h` is nonempty with uncertainty angle `< π / 2`,
`greedyCircumcenterPolicy n C₀ t h` is optimal for its unique circumcenter `u`. -/
theorem greedyCircumcenterPolicy_mem_forwardOptSet_of_isCircumcenter {n d : ℕ}
    {C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} {t : ℕ} {h : OnlineHistory n d t}
    (hC : (onlineKnowledgeSet C₀ h).Nonempty)
    (hα : uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) ''
      onlineKnowledgeSet C₀ h) < Real.pi / 2)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : IsCircumcenter ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) ''
      onlineKnowledgeSet C₀ h) u)
    (hX : IsBoundedCompact n h.currFeasible) (hf : IsUnitLipschitz h.currContext) :
    greedyCircumcenterPolicy n C₀ t h ∈ forwardOptSet u.1 h.currFeasible h.currContext := by
  obtain ⟨u₀, hu₀, _⟩ := greedyCircumcenterPolicy_mem_forwardOptSet hC hX hf
  have hC0 : (((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) ''
      onlineKnowledgeSet C₀ h) \ {0}).Nonempty := by
    obtain ⟨c, hc⟩ := hC
    refine ⟨c.1, ⟨c, hc, rfl⟩, fun h0 ↦ ?_⟩
    have hn := norm_eq_of_mem_sphere c; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have heq : u₀ = u := (isCircumcenter_iff.1 hu₀).unique hC0 hα (isCircumcenter_iff.1 hu)
  rwa [← heq]

end OnlineSetting

end Papers.arxiv_2106_14015
