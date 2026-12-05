module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. E. Beasley, "A discrete optimisation
   approach for target path planning whilst evading sensors", arXiv:2106.08826 (June 2021, rev.
   September 2021), https://arxiv.org/abs/2106.08826. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_08826.Movement
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Sensor Detection and Knockout Constraints

Formalization of sensor detection, sensor knockout, Big-$M$ deactivation, and detection
post-processing from Section 3 of J. E. Beasley, *A discrete optimisation
approach for target path planning whilst evading sensors* (`arXiv:2106.08826`, June 2021, rev.
September 2021).

## Main declarations

- **Vulnerable and safe sets**: `Papers.arxiv_2106_08826.vulnerableVertices`,
  `Papers.arxiv_2106_08826.safeVertices`, `Papers.arxiv_2106_08826.safeGraph`,
  `Papers.arxiv_2106_08826.safeGraph_walk_iff`,
  `Papers.arxiv_2106_08826.safeGraph_edist_le_iff`.
- **Constraints**: `Papers.arxiv_2106_08826.IsBinaryKnockoutVars`,
  `Papers.arxiv_2106_08826.SatisfiesKnockoutAtVertex`,
  `Papers.arxiv_2106_08826.SatisfiesKnockoutUseful`,
  `Papers.arxiv_2106_08826.SatisfiesKnockoutBudget`,
  `Papers.arxiv_2106_08826.knockoutWindowCount`,
  `Papers.arxiv_2106_08826.SatisfiesSensorDisabledUpper`,
  `Papers.arxiv_2106_08826.SatisfiesSensorDisabledLower`,
  `Papers.arxiv_2106_08826.SatisfiesDetectLower`,
  `Papers.arxiv_2106_08826.SatisfiesDetectLimit`,
  `Papers.arxiv_2106_08826.SatisfiesExcessAgentsKnockout`,
  `Papers.arxiv_2106_08826.IsKnockoutFeasible`.
- **Big-$M$, post-processing & zero-budget vanishing**:
  `Papers.arxiv_2106_08826.sensorDisabled_eq_one_iff_of_pos`,
  `Papers.arxiv_2106_08826.sensorDisabled_iff_eq_one_iff`,
  `Papers.arxiv_2106_08826.satisfiesSensorDisabled_iff_eq_one_iff`,
  `Papers.arxiv_2106_08826.knockoutWindowCount_le_div_of_budget`,
  `Papers.arxiv_2106_08826.knockoutWindowCount_le_budget_div_min`,
  `Papers.arxiv_2106_08826.knockoutWindowCount_le_card_mul`,
  `Papers.arxiv_2106_08826.paperBigM_zero_cost_counterexample`,
  `Papers.arxiv_2106_08826.canonicalDetectVar`,
  `Papers.arxiv_2106_08826.canonicalDetectVar_postprocess`,
  `Papers.arxiv_2106_08826.IsKnockoutFeasible.postprocess`,
  `Papers.arxiv_2106_08826.alphaVar_eq_zero_of_budget_nonpos`,
  `Papers.arxiv_2106_08826.lam_eq_zero_of_budget_nonpos`.

## Formalization Notes

- Line 1042 states $M = B / \min [C_a \mid C_a > 0,\, a = 1,\dots,A]$ suffices for
  `\label{eqlam2}`. This holds when `∀ a, 0 < C a` and `0 < B`
  (`knockoutWindowCount_le_budget_div_min`), but fails when some agent has `C a = 0` while another
  has `C a' > 0` (`paperBigM_zero_cost_counterexample`); `M = Fintype.card α * T` holds
  unconditionally (`knockoutWindowCount_le_card_mul`).
-/

@[expose] public section

namespace Papers.arxiv_2106_08826

/-! ### Private helpers -/

section Helpers
private lemma exists_nat_of_isBinary {x : ℝ} (hx : Optimization.IsBinary x) :
    ∃ n : ℕ, x = (n : ℝ) := by
  rcases hx with rfl | rfl <;> [exact ⟨0, by norm_num⟩; exact ⟨1, by norm_num⟩]

private lemma exists_nat_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, ∃ n : ℕ, f i = (n : ℝ)) : ∃ n : ℕ, ∑ i ∈ s, f i = (n : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨n₁, hn₁⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨n₂, hn₂⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact ⟨n₁ + n₂, by rw [Finset.sum_insert ha, hn₁, hn₂, Nat.cast_add]⟩
end Helpers

/-! ### Vulnerable vertices and safe induced subgraph -/

section VulnerableAndSafe

variable {V σ : Type*} [Fintype V] [DecidableEq V] [Fintype σ]

/-- The set of vulnerable non-target vertices in range of at least `Ω` sensors
(`V = {v ≠ target | ∑ s, d s v ≥ Ω}`). -/
def vulnerableVertices (d : σ → V → Bool) (target : V) (Ω : ℕ) : Finset V :=
  Finset.univ.filter (fun v ↦
    v ≠ target ∧ Ω ≤ (Finset.univ.filter (fun s ↦ d s v = true)).card)

lemma vulnerableVertices_def (d : σ → V → Bool) (target : V) (Ω : ℕ) :
    vulnerableVertices d target Ω = Finset.univ.filter (fun v ↦
      v ≠ target ∧ Ω ≤ (Finset.univ.filter (fun s ↦ d s v = true)).card) := rfl

@[simp, grind =]
lemma mem_vulnerableVertices_iff {d : σ → V → Bool} {target : V} {Ω : ℕ} {v : V} :
    v ∈ vulnerableVertices d target Ω ↔
      v ≠ target ∧ Ω ≤ (Finset.univ.filter (fun s ↦ d s v = true)).card := by
  rw [vulnerableVertices_def, Finset.mem_filter]; simp

lemma target_notMem_vulnerableVertices (d : σ → V → Bool) (target : V) (Ω : ℕ) :
    target ∉ vulnerableVertices d target Ω := by simp

/-- When no sensor detects at `target` (`hd_target`) and `0 < Ω`, membership in
`vulnerableVertices` simplifies to having at least `Ω` detecting sensors. -/
lemma mem_vulnerableVertices_iff_of_hd_target {d : σ → V → Bool} {target : V} {Ω : ℕ}
    (hd_target : ∀ s, d s target = false) (hΩ : 0 < Ω) {v : V} :
    v ∈ vulnerableVertices d target Ω ↔
      Ω ≤ (Finset.univ.filter (fun s ↦ d s v = true)).card := by
  rw [mem_vulnerableVertices_iff]; refine ⟨fun h ↦ h.2, fun hcard ↦ ⟨fun hvt ↦ ?_, hcard⟩⟩
  subst hvt; have hzero : (Finset.univ.filter (fun s ↦ d s v = true)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro s _; simp [hd_target s]
  omega

/-- Safe vertices outside `vulnerableVertices d target Ω`. -/
def safeVertices (d : σ → V → Bool) (target : V) (Ω : ℕ) : Set V :=
  {v : V | v ∉ vulnerableVertices d target Ω}

lemma safeVertices_def (d : σ → V → Bool) (target : V) (Ω : ℕ) :
    safeVertices d target Ω = {v : V | v ∉ vulnerableVertices d target Ω} := rfl
@[simp, grind =]
lemma mem_safeVertices_iff {d : σ → V → Bool} {target : V} {Ω : ℕ} {v : V} :
    v ∈ safeVertices d target Ω ↔ v ∉ vulnerableVertices d target Ω := Iff.rfl
lemma target_mem_safeVertices (d : σ → V → Bool) (target : V) (Ω : ℕ) :
    target ∈ safeVertices d target Ω := target_notMem_vulnerableVertices d target Ω

/-- Under `hd_target` and `0 < Ω`, `safeVertices` consists precisely of vertices covered by
strictly fewer than `Ω` sensors. -/
lemma safeVertices_eq_of_hd_target {d : σ → V → Bool} {target : V} {Ω : ℕ}
    (hd_target : ∀ s, d s target = false) (hΩ : 0 < Ω) :
    safeVertices d target Ω =
      {v : V | (Finset.univ.filter (fun s ↦ d s v = true)).card < Ω} := by
  ext v; rw [mem_safeVertices_iff, mem_vulnerableVertices_iff_of_hd_target hd_target hΩ, not_le]
  rfl

/-- The safe induced subgraph `G.induce {v : V | v ∉ vulnerableVertices d target Ω}` avoiding
all vulnerable vertices. -/
def safeGraph (G : SimpleGraph V) (d : σ → V → Bool) (target : V) (Ω : ℕ) :
    SimpleGraph (safeVertices d target Ω) := G.induce (safeVertices d target Ω)

lemma safeGraph_def (G : SimpleGraph V) (d : σ → V → Bool) (target : V) (Ω : ℕ) :
    safeGraph G d target Ω = G.induce (safeVertices d target Ω) := rfl
@[simp, grind =]
lemma safeGraph_adj {G : SimpleGraph V} {d : σ → V → Bool} {target : V} {Ω : ℕ}
    {u v : safeVertices d target Ω} : (safeGraph G d target Ω).Adj u v ↔ G.Adj u.1 v.1 := Iff.rfl

/-- Canonical graph embedding from `safeGraph G d target Ω` into `G`. -/
def safeGraphEmb (G : SimpleGraph V) (d : σ → V → Bool) (target : V) (Ω : ℕ) :
    safeGraph G d target Ω ↪g G := SimpleGraph.Embedding.induce (safeVertices d target Ω)

@[simp]
lemma coe_safeGraphEmb (G : SimpleGraph V) (d : σ → V → Bool) (target : V) (Ω : ℕ) :
    ⇑(safeGraphEmb G d target Ω) = Subtype.val := rfl

private lemma safeGraph_walk_to_graph {G : SimpleGraph V} {d : σ → V → Bool} {target : V} {Ω : ℕ}
    {u v : safeVertices d target Ω} (w : (safeGraph G d target Ω).Walk u v) :
    ∃ w' : G.Walk u.1 v.1, (∀ z ∈ w'.support, z ∈ safeVertices d target Ω) ∧
      w'.length = w.length := by
  induction w with
  | nil =>
    rename_i u₀; refine ⟨.nil, fun z hz ↦ ?_, rfl⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ u₀.2
  | @cons x y z hadj w ih =>
    obtain ⟨w', hsafe, hlen⟩ := ih
    refine ⟨.cons (safeGraph_adj.mp hadj) w', fun a ha ↦ ?_, by simp [hlen]⟩
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at ha
    rcases ha with rfl | ha <;> [exact x.2; exact hsafe a ha]

private lemma graph_walk_to_safeGraph {G : SimpleGraph V} {d : σ → V → Bool} {target : V} {Ω : ℕ}
    {u v : V} (hu : u ∈ safeVertices d target Ω) (hv : v ∈ safeVertices d target Ω)
    (w' : G.Walk u v) (hsafe : ∀ z ∈ w'.support, z ∈ safeVertices d target Ω) :
    ∃ w : (safeGraph G d target Ω).Walk ⟨u, hu⟩ ⟨v, hv⟩, w.length = w'.length := by
  induction w' with
  | nil => exact ⟨.nil, rfl⟩
  | @cons x y z hadj w' ih =>
    have hy : y ∈ safeVertices d target Ω := hsafe y (by simp)
    obtain ⟨w, hlen⟩ := ih hy hv (fun a ha ↦ hsafe a (by simp [ha]))
    exact ⟨.cons (safeGraph_adj.mpr hadj) w, by simp [hlen]⟩

/-- Walks of length at most `k` in `safeGraph` correspond bijectively to walks of length at most
`k` in `G` whose entire support lies in `safeVertices`. -/
theorem safeGraph_walk_iff {G : SimpleGraph V} {d : σ → V → Bool} {target : V} {Ω : ℕ}
    {u v : V} (hu : u ∈ safeVertices d target Ω) (hv : v ∈ safeVertices d target Ω) (k : ℕ) :
    (∃ w : (safeGraph G d target Ω).Walk ⟨u, hu⟩ ⟨v, hv⟩, w.length ≤ k) ↔
      ∃ w' : G.Walk u v, (∀ z ∈ w'.support, z ∈ safeVertices d target Ω) ∧ w'.length ≤ k := by
  constructor
  · rintro ⟨w, hwk⟩; obtain ⟨w', hsafe, hlen⟩ := safeGraph_walk_to_graph w
    exact ⟨w', hsafe, hlen ▸ hwk⟩
  · rintro ⟨w', hwsafe, hwk⟩; obtain ⟨w, hlen⟩ := graph_walk_to_safeGraph hu hv w' hwsafe
    exact ⟨w, hlen ▸ hwk⟩

/-- Extended distance in `safeGraph` is at most `k` iff there is a `G`-walk of length `≤ k`
avoiding `vulnerableVertices`. -/
theorem safeGraph_edist_le_iff {G : SimpleGraph V} {d : σ → V → Bool} {target : V} {Ω : ℕ}
    {u v : V} (hu : u ∈ safeVertices d target Ω) (hv : v ∈ safeVertices d target Ω) (k : ℕ) :
    (safeGraph G d target Ω).edist ⟨u, hu⟩ ⟨v, hv⟩ ≤ (k : ℕ∞) ↔
      ∃ w' : G.Walk u v, (∀ z ∈ w'.support, z ∈ safeVertices d target Ω) ∧ w'.length ≤ k := by
  rw [← safeGraph_walk_iff hu hv k]; constructor
  · intro hed
    obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hed)
    exact ⟨w, Nat.cast_le.mp (hw.symm ▸ hed)⟩
  · rintro ⟨w, hwk⟩; exact (SimpleGraph.edist_le w).trans (Nat.cast_le.mpr hwk)

end VulnerableAndSafe

/-! ### Knockout and detection constraint predicates -/

section KnockoutDefinitions

variable {V α σ : Type*} {T : ℕ}

/-- Binary integrality of knockout actions `αVar`, disabled sensors `lam`, and detections `y`. -/
def IsBinaryKnockoutVars (αVar : α → Fin (T + 1) → V → ℝ)
    (lam : σ → Fin (T + 1) → ℝ) (y : σ → α → Fin (T + 1) → ℝ) : Prop :=
  (∀ a t v, Optimization.IsBinary (αVar a t v)) ∧
    (∀ s t, Optimization.IsBinary (lam s t)) ∧ (∀ s a t, Optimization.IsBinary (y s a t))

lemma isBinaryKnockoutVars_def (αVar : α → Fin (T + 1) → V → ℝ)
    (lam : σ → Fin (T + 1) → ℝ) (y : σ → α → Fin (T + 1) → ℝ) :
    IsBinaryKnockoutVars αVar lam y = ((∀ a t v, Optimization.IsBinary (αVar a t v)) ∧
      (∀ s t, Optimization.IsBinary (lam s t)) ∧ (∀ s a t, Optimization.IsBinary (y s a t))) := rfl
@[simp, grind =]
lemma isBinaryKnockoutVars_iff {αVar : α → Fin (T + 1) → V → ℝ}
    {lam : σ → Fin (T + 1) → ℝ} {y : σ → α → Fin (T + 1) → ℝ} :
    IsBinaryKnockoutVars αVar lam y ↔ (∀ a t v, Optimization.IsBinary (αVar a t v)) ∧
      (∀ s t, Optimization.IsBinary (lam s t)) ∧ (∀ s a t, Optimization.IsBinary (y s a t)) :=
  Iff.rfl
lemma IsBinaryKnockoutVars.alphaVar {αVar : α → Fin (T + 1) → V → ℝ} {lam : σ → Fin (T + 1) → ℝ}
    {y : σ → α → Fin (T + 1) → ℝ} (h : IsBinaryKnockoutVars αVar lam y) :
    ∀ a t v, Optimization.IsBinary (αVar a t v) := h.1
lemma IsBinaryKnockoutVars.lam {αVar : α → Fin (T + 1) → V → ℝ} {lam : σ → Fin (T + 1) → ℝ}
    {y : σ → α → Fin (T + 1) → ℝ} (h : IsBinaryKnockoutVars αVar lam y) :
    ∀ s t, Optimization.IsBinary (lam s t) := h.2.1
lemma IsBinaryKnockoutVars.y {αVar : α → Fin (T + 1) → V → ℝ} {lam : σ → Fin (T + 1) → ℝ}
    {y : σ → α → Fin (T + 1) → ℝ} (h : IsBinaryKnockoutVars αVar lam y) :
    ∀ s a t, Optimization.IsBinary (y s a t) := h.2.2

/-- Knockout-at-vertex coupling: `αVar a t v ≤ x a t (some v)` for `0 < t.val`. -/
def SatisfiesKnockoutAtVertex (x : α → Fin (T + 1) → Option V → ℝ)
    (αVar : α → Fin (T + 1) → V → ℝ) : Prop :=
  ∀ a (t : Fin (T + 1)) v, 0 < t.val → αVar a t v ≤ x a t (some v)
lemma satisfiesKnockoutAtVertex_def (x : α → Fin (T + 1) → Option V → ℝ)
    (αVar : α → Fin (T + 1) → V → ℝ) : SatisfiesKnockoutAtVertex x αVar =
      (∀ a (t : Fin (T + 1)) v, 0 < t.val → αVar a t v ≤ x a t (some v)) := rfl
@[simp, grind =]
lemma satisfiesKnockoutAtVertex_iff {x : α → Fin (T + 1) → Option V → ℝ}
    {αVar : α → Fin (T + 1) → V → ℝ} : SatisfiesKnockoutAtVertex x αVar ↔
      ∀ a (t : Fin (T + 1)) v, 0 < t.val → αVar a t v ≤ x a t (some v) := Iff.rfl

/-- Knockout relevance: `αVar a t v = 0` whenever `∀ s, K s v = false`. -/
def SatisfiesKnockoutUseful (K : σ → V → Bool) (αVar : α → Fin (T + 1) → V → ℝ) : Prop :=
  ∀ a (t : Fin (T + 1)) v, 0 < t.val → (∀ s, K s v = false) → αVar a t v = 0
lemma satisfiesKnockoutUseful_def (K : σ → V → Bool) (αVar : α → Fin (T + 1) → V → ℝ) :
    SatisfiesKnockoutUseful K αVar =
      (∀ a (t : Fin (T + 1)) v, 0 < t.val → (∀ s, K s v = false) → αVar a t v = 0) := rfl
@[simp, grind =]
lemma satisfiesKnockoutUseful_iff {K : σ → V → Bool} {αVar : α → Fin (T + 1) → V → ℝ} :
    SatisfiesKnockoutUseful K αVar ↔
      ∀ a (t : Fin (T + 1)) v, 0 < t.val → (∀ s, K s v = false) → αVar a t v = 0 := Iff.rfl

section KnockoutWindowDefs
variable [Fintype V] [Fintype α]

/-- Total knockout budget constraint: total knockout cost at `t ≥ 1` is `≤ B`. -/
def SatisfiesKnockoutBudget (C : α → ℝ) (B : ℝ) (αVar : α → Fin (T + 1) → V → ℝ) : Prop :=
  ∑ a : α, ∑ v : V,
    ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), C a * αVar a t v ≤ B
lemma satisfiesKnockoutBudget_def (C : α → ℝ) (B : ℝ) (αVar : α → Fin (T + 1) → V → ℝ) :
    SatisfiesKnockoutBudget C B αVar = (∑ a : α, ∑ v : V,
      ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), C a * αVar a t v ≤ B) := rfl
@[simp, grind =]
lemma satisfiesKnockoutBudget_iff {C : α → ℝ} {B : ℝ} {αVar : α → Fin (T + 1) → V → ℝ} :
    SatisfiesKnockoutBudget C B αVar ↔ ∑ a : α, ∑ v : V,
      ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), C a * αVar a t v ≤ B := Iff.rfl

/-- Active knockout window count for sensor `s` at time `t`, summing `αVar a τ j` over
`K s j = true`, `a`, and `τ ∈ [max 1 (t - Δ a), t]`. -/
def knockoutWindowCount (K : σ → V → Bool) (Δ : α → ℕ)
    (αVar : α → Fin (T + 1) → V → ℝ) (s : σ) (t : Fin (T + 1)) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j ↦ K s j = true), ∑ a : α,
    ∑ τ ∈ Finset.univ.filter (fun τ : Fin (T + 1) ↦ max 1 (t.val - Δ a) ≤ τ.val ∧ τ.val ≤ t.val),
      αVar a τ j
lemma knockoutWindowCount_def (K : σ → V → Bool) (Δ : α → ℕ) (αVar : α → Fin (T + 1) → V → ℝ)
    (s : σ) (t : Fin (T + 1)) : knockoutWindowCount K Δ αVar s t =
      ∑ j ∈ Finset.univ.filter (fun j ↦ K s j = true), ∑ a : α, ∑ τ ∈ Finset.univ.filter
        (fun τ : Fin (T + 1) ↦ max 1 (t.val - Δ a) ≤ τ.val ∧ τ.val ≤ t.val), αVar a τ j := rfl

/-- Upper Big-$M$ knockout constraint: `lam s t ≤ knockoutWindowCount`. -/
def SatisfiesSensorDisabledUpper (K : σ → V → Bool) (Δ : α → ℕ)
    (αVar : α → Fin (T + 1) → V → ℝ) (lam : σ → Fin (T + 1) → ℝ) : Prop :=
  ∀ s (t : Fin (T + 1)), 0 < t.val → lam s t ≤ knockoutWindowCount K Δ αVar s t
lemma satisfiesSensorDisabledUpper_def (K : σ → V → Bool) (Δ : α → ℕ)
    (αVar : α → Fin (T + 1) → V → ℝ) (lam : σ → Fin (T + 1) → ℝ) :
    SatisfiesSensorDisabledUpper K Δ αVar lam =
      (∀ s (t : Fin (T + 1)), 0 < t.val → lam s t ≤ knockoutWindowCount K Δ αVar s t) := rfl
@[simp, grind =]
lemma satisfiesSensorDisabledUpper_iff {K : σ → V → Bool} {Δ : α → ℕ}
    {αVar : α → Fin (T + 1) → V → ℝ} {lam : σ → Fin (T + 1) → ℝ} :
    SatisfiesSensorDisabledUpper K Δ αVar lam ↔
      ∀ s (t : Fin (T + 1)), 0 < t.val → lam s t ≤ knockoutWindowCount K Δ αVar s t := Iff.rfl

/-- Lower Big-$M$ knockout constraint: `knockoutWindowCount / M ≤ lam s t`. -/
def SatisfiesSensorDisabledLower (K : σ → V → Bool) (Δ : α → ℕ) (M : ℝ)
    (αVar : α → Fin (T + 1) → V → ℝ) (lam : σ → Fin (T + 1) → ℝ) : Prop :=
  ∀ s (t : Fin (T + 1)), 0 < t.val → knockoutWindowCount K Δ αVar s t / M ≤ lam s t
lemma satisfiesSensorDisabledLower_def (K : σ → V → Bool) (Δ : α → ℕ) (M : ℝ)
    (αVar : α → Fin (T + 1) → V → ℝ) (lam : σ → Fin (T + 1) → ℝ) :
    SatisfiesSensorDisabledLower K Δ M αVar lam =
      (∀ s (t : Fin (T + 1)), 0 < t.val → knockoutWindowCount K Δ αVar s t / M ≤ lam s t) := rfl
@[simp, grind =]
lemma satisfiesSensorDisabledLower_iff {K : σ → V → Bool} {Δ : α → ℕ} {M : ℝ}
    {αVar : α → Fin (T + 1) → V → ℝ} {lam : σ → Fin (T + 1) → ℝ} :
    SatisfiesSensorDisabledLower K Δ M αVar lam ↔
      ∀ s (t : Fin (T + 1)), 0 < t.val → knockoutWindowCount K Δ αVar s t / M ≤ lam s t := Iff.rfl
end KnockoutWindowDefs

/-- Sensor detection lower bound: whenever `v ∈ vulnerableVertices d target Ω`,
`d s v = true`, and `0 < t.val`, we require `x a t (some v) - lam s t ≤ y s a t`. -/
def SatisfiesDetectLower [Fintype V] [DecidableEq V] [Fintype σ]
    (d : σ → V → Bool) (target : V) (Ω : ℕ) (x : α → Fin (T + 1) → Option V → ℝ)
    (lam : σ → Fin (T + 1) → ℝ) (y : σ → α → Fin (T + 1) → ℝ) : Prop :=
  ∀ s a (t : Fin (T + 1)) v, 0 < t.val →
    v ∈ vulnerableVertices d target Ω → d s v = true → x a t (some v) - lam s t ≤ y s a t
lemma satisfiesDetectLower_def [Fintype V] [DecidableEq V] [Fintype σ]
    (d : σ → V → Bool) (target : V) (Ω : ℕ) (x : α → Fin (T + 1) → Option V → ℝ)
    (lam : σ → Fin (T + 1) → ℝ) (y : σ → α → Fin (T + 1) → ℝ) :
    SatisfiesDetectLower d target Ω x lam y = (∀ s a (t : Fin (T + 1)) v, 0 < t.val →
      v ∈ vulnerableVertices d target Ω → d s v = true → x a t (some v) - lam s t ≤ y s a t) := rfl
@[simp, grind =]
lemma satisfiesDetectLower_iff [Fintype V] [DecidableEq V] [Fintype σ]
    {d : σ → V → Bool} {target : V} {Ω : ℕ} {x : α → Fin (T + 1) → Option V → ℝ}
    {lam : σ → Fin (T + 1) → ℝ} {y : σ → α → Fin (T + 1) → ℝ} :
    SatisfiesDetectLower d target Ω x lam y ↔ ∀ s a (t : Fin (T + 1)) v, 0 < t.val →
      v ∈ vulnerableVertices d target Ω → d s v = true → x a t (some v) - lam s t ≤ y s a t :=
  Iff.rfl

/-- Agent detection threshold: `∑ s, y s a t ≤ Ω - 1` for `0 < t.val`. -/
def SatisfiesDetectLimit [Fintype σ] (Ω : ℕ) (y : σ → α → Fin (T + 1) → ℝ) : Prop :=
  ∀ a (t : Fin (T + 1)), 0 < t.val → ∑ s : σ, y s a t ≤ (Ω : ℝ) - 1
lemma satisfiesDetectLimit_def [Fintype σ] (Ω : ℕ) (y : σ → α → Fin (T + 1) → ℝ) :
    SatisfiesDetectLimit Ω y =
      (∀ a (t : Fin (T + 1)), 0 < t.val → ∑ s : σ, y s a t ≤ (Ω : ℝ) - 1) := rfl
@[simp, grind =]
lemma satisfiesDetectLimit_iff [Fintype σ] {Ω : ℕ} {y : σ → α → Fin (T + 1) → ℝ} :
    SatisfiesDetectLimit Ω y ↔
      ∀ a (t : Fin (T + 1)), 0 < t.val → ∑ s : σ, y s a t ≤ (Ω : ℝ) - 1 := Iff.rfl

/-- Excess-agent elimination with knockouts: any agent `a` that neither
reaches `target` nor performs a knockout action at times `t ≥ 1` transitions to `none` at
`t = 1`. -/
def SatisfiesExcessAgentsKnockout [Fintype V] (x : α → Fin (T + 1) → Option V → ℝ)
    (αVar : α → Fin (T + 1) → V → ℝ) (target : V) : Prop :=
  ∀ a (hT : 0 < T),
    1 - (∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), x a t (some target)) -
      (∑ v : V, ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), αVar a t v) ≤
      x a ⟨1, Nat.succ_lt_succ hT⟩ none
lemma satisfiesExcessAgentsKnockout_def [Fintype V] (x : α → Fin (T + 1) → Option V → ℝ)
    (αVar : α → Fin (T + 1) → V → ℝ) (target : V) :
    SatisfiesExcessAgentsKnockout x αVar target = (∀ a (hT : 0 < T),
      1 - (∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), x a t (some target)) -
        (∑ v : V, ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), αVar a t v) ≤
        x a ⟨1, Nat.succ_lt_succ hT⟩ none) := rfl
@[simp, grind =]
lemma satisfiesExcessAgentsKnockout_iff [Fintype V] {x : α → Fin (T + 1) → Option V → ℝ}
    {αVar : α → Fin (T + 1) → V → ℝ} {target : V} :
    SatisfiesExcessAgentsKnockout x αVar target ↔ ∀ a (hT : 0 < T),
      1 - (∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), x a t (some target)) -
        (∑ v : V, ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), αVar a t v) ≤
        x a ⟨1, Nat.succ_lt_succ hT⟩ none := Iff.rfl

section KnockoutFeasibleBundle
variable [Fintype V] [DecidableEq V] [Fintype α] [Fintype σ]

/-- Combined knockout and detection feasibility bundle for Section 3.3 constraints. -/
def IsKnockoutFeasible (K : σ → V → Bool) (d : σ → V → Bool) (target : V) (Ω : ℕ)
    (C : α → ℝ) (B : ℝ) (Δ : α → ℕ) (M : ℝ) (x : α → Fin (T + 1) → Option V → ℝ)
    (αVar : α → Fin (T + 1) → V → ℝ) (lam : σ → Fin (T + 1) → ℝ)
    (y : σ → α → Fin (T + 1) → ℝ) : Prop :=
  IsBinaryKnockoutVars αVar lam y ∧ SatisfiesKnockoutAtVertex x αVar ∧
    SatisfiesKnockoutUseful K αVar ∧ SatisfiesKnockoutBudget C B αVar ∧
    SatisfiesSensorDisabledUpper K Δ αVar lam ∧ SatisfiesSensorDisabledLower K Δ M αVar lam ∧
    SatisfiesDetectLower d target Ω x lam y ∧ SatisfiesDetectLimit Ω y
lemma isKnockoutFeasible_def (K : σ → V → Bool) (d : σ → V → Bool) (target : V) (Ω : ℕ)
    (C : α → ℝ) (B : ℝ) (Δ : α → ℕ) (M : ℝ) (x : α → Fin (T + 1) → Option V → ℝ)
    (αVar : α → Fin (T + 1) → V → ℝ) (lam : σ → Fin (T + 1) → ℝ)
    (y : σ → α → Fin (T + 1) → ℝ) : IsKnockoutFeasible K d target Ω C B Δ M x αVar lam y =
      (IsBinaryKnockoutVars αVar lam y ∧ SatisfiesKnockoutAtVertex x αVar ∧
        SatisfiesKnockoutUseful K αVar ∧ SatisfiesKnockoutBudget C B αVar ∧
        SatisfiesSensorDisabledUpper K Δ αVar lam ∧
        SatisfiesSensorDisabledLower K Δ M αVar lam ∧
        SatisfiesDetectLower d target Ω x lam y ∧ SatisfiesDetectLimit Ω y) := rfl
@[simp, grind =]
lemma isKnockoutFeasible_iff {K : σ → V → Bool} {d : σ → V → Bool} {target : V} {Ω : ℕ}
    {C : α → ℝ} {B : ℝ} {Δ : α → ℕ} {M : ℝ} {x : α → Fin (T + 1) → Option V → ℝ}
    {αVar : α → Fin (T + 1) → V → ℝ} {lam : σ → Fin (T + 1) → ℝ}
    {y : σ → α → Fin (T + 1) → ℝ} :
    IsKnockoutFeasible K d target Ω C B Δ M x αVar lam y ↔
      IsBinaryKnockoutVars αVar lam y ∧ SatisfiesKnockoutAtVertex x αVar ∧
        SatisfiesKnockoutUseful K αVar ∧ SatisfiesKnockoutBudget C B αVar ∧
        SatisfiesSensorDisabledUpper K Δ αVar lam ∧
        SatisfiesSensorDisabledLower K Δ M αVar lam ∧
        SatisfiesDetectLower d target Ω x lam y ∧ SatisfiesDetectLimit Ω y := Iff.rfl

section KnockoutFeasibleProjections
variable {K : σ → V → Bool} {d : σ → V → Bool} {target : V} {Ω : ℕ} {C : α → ℝ} {B : ℝ}
  {Δ : α → ℕ} {M : ℝ} {x : α → Fin (T + 1) → Option V → ℝ}
  {αVar : α → Fin (T + 1) → V → ℝ} {lam : σ → Fin (T + 1) → ℝ}
  {y : σ → α → Fin (T + 1) → ℝ}
lemma IsKnockoutFeasible.binary (h : IsKnockoutFeasible K d target Ω C B Δ M x αVar lam y) :
    IsBinaryKnockoutVars αVar lam y := h.1
lemma IsKnockoutFeasible.atVertex (h : IsKnockoutFeasible K d target Ω C B Δ M x αVar lam y) :
    SatisfiesKnockoutAtVertex x αVar := h.2.1
lemma IsKnockoutFeasible.useful (h : IsKnockoutFeasible K d target Ω C B Δ M x αVar lam y) :
    SatisfiesKnockoutUseful K αVar := h.2.2.1
lemma IsKnockoutFeasible.budget (h : IsKnockoutFeasible K d target Ω C B Δ M x αVar lam y) :
    SatisfiesKnockoutBudget C B αVar := h.2.2.2.1
lemma IsKnockoutFeasible.disabledUpper (h : IsKnockoutFeasible K d target Ω C B Δ M x αVar lam y) :
    SatisfiesSensorDisabledUpper K Δ αVar lam := h.2.2.2.2.1
lemma IsKnockoutFeasible.disabledLower (h : IsKnockoutFeasible K d target Ω C B Δ M x αVar lam y) :
    SatisfiesSensorDisabledLower K Δ M αVar lam := h.2.2.2.2.2.1
lemma IsKnockoutFeasible.detectLower (h : IsKnockoutFeasible K d target Ω C B Δ M x αVar lam y) :
    SatisfiesDetectLower d target Ω x lam y := h.2.2.2.2.2.2.1
lemma IsKnockoutFeasible.detectLimit (h : IsKnockoutFeasible K d target Ω C B Δ M x αVar lam y) :
    SatisfiesDetectLimit Ω y := h.2.2.2.2.2.2.2
end KnockoutFeasibleProjections
end KnockoutFeasibleBundle

/-- `SatisfiesExcessAgents` implies `SatisfiesExcessAgentsKnockout` whenever knockout variables
are nonnegative at positive times. -/
lemma satisfiesExcessAgentsKnockout_of_satisfiesExcessAgents [Fintype V]
    {x : α → Fin (T + 1) → Option V → ℝ} {αVar : α → Fin (T + 1) → V → ℝ} {target : V}
    (hnn : ∀ a (t : Fin (T + 1)) v, 0 < t.val → 0 ≤ αVar a t v)
    (hex : SatisfiesExcessAgents x target) :
    SatisfiesExcessAgentsKnockout x αVar target := fun a hT ↦ by
  have hsum_nn : 0 ≤ ∑ v : V,
      ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), αVar a t v :=
    Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun t ht ↦ hnn a t v (Finset.mem_filter.mp ht).2
  linarith [hex a hT]

/-- When `αVar` vanishes at all positive times, `SatisfiesExcessAgentsKnockout` reduces to
`SatisfiesExcessAgents`. -/
lemma satisfiesExcessAgentsKnockout_iff_satisfiesExcessAgents_of_zero [Fintype V]
    {x : α → Fin (T + 1) → Option V → ℝ} {αVar : α → Fin (T + 1) → V → ℝ} {target : V}
    (hzero : ∀ a (t : Fin (T + 1)) v, 0 < t.val → αVar a t v = 0) :
    SatisfiesExcessAgentsKnockout x αVar target ↔ SatisfiesExcessAgents x target := by
  have hsum : ∀ a : α, ∑ v : V,
      ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), αVar a t v = 0 := fun a ↦
    Finset.sum_eq_zero fun v _ ↦
      Finset.sum_eq_zero fun t ht ↦ hzero a t v (Finset.mem_filter.mp ht).2
  simp only [satisfiesExcessAgentsKnockout_iff, satisfiesExcessAgents_iff]
  exact forall₂_congr fun a _ ↦ by rw [hsum a, sub_zero]

/-- Under `\label{eqexcess1}` and binary movement/knockout variables, an agent that does not exit
to `none` at `t = 1` must either visit `target` or initiate a knockout action at some `t ≥ 1`. -/
theorem SatisfiesExcessAgentsKnockout.target_or_knockout_of_stay [Fintype V]
    {x : α → Fin (T + 1) → Option V → ℝ} {αVar : α → Fin (T + 1) → V → ℝ} {target : V}
    (hex : SatisfiesExcessAgentsKnockout x αVar target)
    (hxbin : IsBinaryMovementVars x) (hαbin : ∀ a t v, Optimization.IsBinary (αVar a t v))
    {a : α} (hT : 0 < T) (hstay : x a ⟨1, Nat.succ_lt_succ hT⟩ none = 0) :
    (∃ t : Fin (T + 1), 0 < t.val ∧ x a t (some target) = 1) ∨
      (∃ (t : Fin (T + 1)) (v : V), 0 < t.val ∧ αVar a t v = 1) := by
  by_contra hnone; push Not at hnone
  have hx0 : ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
      x a t (some target) = 0 := Finset.sum_eq_zero fun t ht ↦
    (hxbin a t (some target)).eq_zero_of_ne_one (hnone.1 t (Finset.mem_filter.mp ht).2)
  have hα0 : ∑ v : V, ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
      αVar a t v = 0 := Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun t ht ↦
    (hαbin a t v).eq_zero_of_ne_one (hnone.2 t v (Finset.mem_filter.mp ht).2)
  linarith [hex a hT]
end KnockoutDefinitions

/-! ### Big-M exactness and window-count bounds for sensor deactivation -/

section BigMExactness
variable {V α σ : Type*} {T : ℕ} [Fintype V] [Fintype α]

/-- Every `knockoutWindowCount K Δ αVar s t` for binary `αVar` is a natural number cast to `ℝ`. -/
lemma knockoutWindowCount_eq_natCast (K : σ → V → Bool) (Δ : α → ℕ)
    {αVar : α → Fin (T + 1) → V → ℝ} (hbin : ∀ a t v, Optimization.IsBinary (αVar a t v))
    (s : σ) (t : Fin (T + 1)) : ∃ n : ℕ, knockoutWindowCount K Δ αVar s t = (n : ℝ) := by
  rw [knockoutWindowCount_def]
  exact exists_nat_sum _ fun j _ ↦ exists_nat_sum _ fun a _ ↦ exists_nat_sum _ fun τ _ ↦
    exists_nat_of_isBinary (hbin a τ j)

/-- For binary `αVar`, `knockoutWindowCount K Δ αVar s t` is either `0` or at least `1`. -/
lemma knockoutWindowCount_zero_or_one_le (K : σ → V → Bool) (Δ : α → ℕ)
    {αVar : α → Fin (T + 1) → V → ℝ} (hbin : ∀ a t v, Optimization.IsBinary (αVar a t v))
    (s : σ) (t : Fin (T + 1)) :
    knockoutWindowCount K Δ αVar s t = 0 ∨ 1 ≤ knockoutWindowCount K Δ αVar s t := by
  obtain ⟨n, hn⟩ := knockoutWindowCount_eq_natCast K Δ hbin s t; rw [hn]; cases n with
  | zero => left; norm_num
  | succ k => right; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)

lemma knockoutWindowCount_nonneg (K : σ → V → Bool) (Δ : α → ℕ)
    {αVar : α → Fin (T + 1) → V → ℝ} (hnn : ∀ a t v, 0 ≤ αVar a t v) (s : σ)
    (t : Fin (T + 1)) : 0 ≤ knockoutWindowCount K Δ αVar s t := by
  rw [knockoutWindowCount_def]
  exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun a _ ↦
    Finset.sum_nonneg fun τ _ ↦ hnn a τ j

lemma knockoutWindowCount_eq_zero_of_zero (K : σ → V → Bool) (Δ : α → ℕ)
    {αVar : α → Fin (T + 1) → V → ℝ}
    (hzero : ∀ a (τ : Fin (T + 1)) v, 0 < τ.val → αVar a τ v = 0)
    (s : σ) (t : Fin (T + 1)) : knockoutWindowCount K Δ αVar s t = 0 := by
  rw [knockoutWindowCount_def]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun τ hτ ↦
    hzero a τ j (lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
      (Finset.mem_filter.mp hτ).2.1)

/-- Unconditional Big-$M$ soundness at `(s, t)`: if `αVar` and `lam s t` are binary, `0 < M`,
and `lam s t ≤ w` and `w / M ≤ lam s t`, then `lam s t = 1 ↔ 0 < w`. -/
theorem sensorDisabled_eq_one_iff_of_pos {K : σ → V → Bool} {Δ : α → ℕ} {M : ℝ}
    {αVar : α → Fin (T + 1) → V → ℝ} {lam : σ → Fin (T + 1) → ℝ} {s : σ} {t : Fin (T + 1)}
    (hα : ∀ a t v, Optimization.IsBinary (αVar a t v))
    (hlam : Optimization.IsBinary (lam s t)) (hM : 0 < M)
    (hup : lam s t ≤ knockoutWindowCount K Δ αVar s t)
    (hlo : knockoutWindowCount K Δ αVar s t / M ≤ lam s t) :
    lam s t = 1 ↔ 0 < knockoutWindowCount K Δ αVar s t := by
  rcases knockoutWindowCount_zero_or_one_le K Δ hα s t with hw0 | hw1
  · rw [hw0] at hup ⊢; simp [le_antisymm hup hlam.nonneg]
  · have hwpos : 0 < knockoutWindowCount K Δ αVar s t := lt_of_lt_of_le zero_lt_one hw1
    have hdivpos := div_pos hwpos hM
    rcases hlam with h0 | h1
    · rw [h0] at hlo; linarith
    · exact ⟨fun _ ↦ hwpos, fun _ ↦ h1⟩

/-- Pointwise Big-$M$ exactness (`\label{eqlam1}` + `\label{eqlam2}`): when `αVar`, `lam s t` are
binary, `0 < M`, and `knockoutWindowCount K Δ αVar s t ≤ M`, the Big-$M$ inequalities hold iff
`lam s t = 1 ↔ 0 < knockoutWindowCount K Δ αVar s t`. -/
theorem sensorDisabled_iff_eq_one_iff {K : σ → V → Bool} {Δ : α → ℕ} {M : ℝ}
    {αVar : α → Fin (T + 1) → V → ℝ} {lam : σ → Fin (T + 1) → ℝ} {s : σ} {t : Fin (T + 1)}
    (hα : ∀ a t v, Optimization.IsBinary (αVar a t v))
    (hlam : Optimization.IsBinary (lam s t)) (hM : 0 < M)
    (hleM : knockoutWindowCount K Δ αVar s t ≤ M) :
    (lam s t ≤ knockoutWindowCount K Δ αVar s t ∧
        knockoutWindowCount K Δ αVar s t / M ≤ lam s t) ↔
      (lam s t = 1 ↔ 0 < knockoutWindowCount K Δ αVar s t) := by
  refine ⟨fun ⟨hup, hlo⟩ ↦ sensorDisabled_eq_one_iff_of_pos hα hlam hM hup hlo, fun hiff ↦ ?_⟩
  rcases knockoutWindowCount_zero_or_one_le K Δ hα s t with hw0 | hw1
  · have hlam0 : lam s t = 0 := hlam.eq_zero_of_ne_one fun h1 ↦ by have := hiff.mp h1; linarith
    rw [hw0, hlam0]; norm_num
  · rw [hiff.mpr (lt_of_lt_of_le zero_lt_one hw1)]; exact ⟨hw1, (div_le_one hM).mpr hleM⟩

/-- Equivalent zero-characterization form of `sensorDisabled_iff_eq_one_iff`. -/
theorem sensorDisabled_iff_eq_zero_iff {K : σ → V → Bool} {Δ : α → ℕ} {M : ℝ}
    {αVar : α → Fin (T + 1) → V → ℝ} {lam : σ → Fin (T + 1) → ℝ} {s : σ} {t : Fin (T + 1)}
    (hα : ∀ a t v, Optimization.IsBinary (αVar a t v))
    (hlam : Optimization.IsBinary (lam s t)) (hM : 0 < M)
    (hleM : knockoutWindowCount K Δ αVar s t ≤ M) :
    (lam s t ≤ knockoutWindowCount K Δ αVar s t ∧
        knockoutWindowCount K Δ αVar s t / M ≤ lam s t) ↔
      (lam s t = 0 ↔ knockoutWindowCount K Δ αVar s t = 0) := by
  rw [sensorDisabled_iff_eq_one_iff hα hlam hM hleM]
  have hwnn := knockoutWindowCount_nonneg K Δ (fun a t v ↦ (hα a t v).nonneg) s t
  rcases hlam with h0 | h1 <;> [rw [h0]; rw [h1]] <;> constructor <;> intro h
  · exact ⟨fun _ ↦ by_contra fun hne ↦ by
      have := h.mpr (lt_of_le_of_ne hwnn (Ne.symm hne)); linarith, fun _ ↦ rfl⟩
  · exact ⟨fun h01 ↦ by norm_num at h01, fun hwpos ↦ by
      rw [h.mp rfl] at hwpos; exact absurd hwpos (lt_irrefl 0)⟩
  · exact ⟨fun h10 ↦ by norm_num at h10, fun hw0 ↦ by have := h.mp rfl; linarith⟩
  · exact ⟨fun _ ↦ by_contra fun hle ↦ by
      have := h.mpr (le_antisymm (not_lt.mp hle) hwnn); linarith, fun _ ↦ rfl⟩

/-- Global Big-$M$ exactness across all sensors and positive times `t ≥ 1`. -/
theorem satisfiesSensorDisabled_iff_eq_one_iff {K : σ → V → Bool} {Δ : α → ℕ} {M : ℝ}
    {αVar : α → Fin (T + 1) → V → ℝ} {lam : σ → Fin (T + 1) → ℝ}
    {y : σ → α → Fin (T + 1) → ℝ} (hbin : IsBinaryKnockoutVars αVar lam y) (hM : 0 < M)
    (hleM : ∀ s (t : Fin (T + 1)), 0 < t.val → knockoutWindowCount K Δ αVar s t ≤ M) :
    (SatisfiesSensorDisabledUpper K Δ αVar lam ∧
        SatisfiesSensorDisabledLower K Δ M αVar lam) ↔
      ∀ s (t : Fin (T + 1)), 0 < t.val →
        (lam s t = 1 ↔ 0 < knockoutWindowCount K Δ αVar s t) := by
  simp only [satisfiesSensorDisabledUpper_iff, satisfiesSensorDisabledLower_iff]
  exact ⟨fun ⟨hup, hlo⟩ s t ht ↦ (sensorDisabled_iff_eq_one_iff hbin.alphaVar (hbin.lam s t) hM
      (hleM s t ht)).mp ⟨hup s t ht, hlo s t ht⟩,
    fun hiff ↦ ⟨fun s t ht ↦ ((sensorDisabled_iff_eq_one_iff hbin.alphaVar (hbin.lam s t) hM
      (hleM s t ht)).mpr (hiff s t ht)).1, fun s t ht ↦ ((sensorDisabled_iff_eq_one_iff
      hbin.alphaVar (hbin.lam s t) hM (hleM s t ht)).mpr (hiff s t ht)).2⟩⟩

omit [Fintype V] [Fintype α] in
/-- Non-redundancy of `\label{eqlam1}` and `\label{eqlam2}`: omitting `\label{eqlam1}` permits
`lam = 1` when `knockoutWindowCount = 0`, while omitting `\label{eqlam2}` permits `lam = 0` when
`knockoutWindowCount = 1`. -/
theorem sensorDisabled_constraints_nonredundant :
    (∀ M : ℝ, 0 < M →
      SatisfiesSensorDisabledLower (V := Unit) (α := Unit) (σ := Unit) (T := 1)
        (fun _ _ ↦ true) (fun _ ↦ 0) M (fun _ _ _ ↦ 0) (fun _ _ ↦ 1) ∧
      ¬ SatisfiesSensorDisabledUpper (V := Unit) (α := Unit) (σ := Unit) (T := 1)
        (fun _ _ ↦ true) (fun _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ ↦ 1)) ∧
    (∀ M : ℝ, 0 < M →
      SatisfiesSensorDisabledUpper (V := Unit) (α := Unit) (σ := Unit) (T := 1)
        (fun _ _ ↦ true) (fun _ ↦ 0) (fun _ _ _ ↦ 1) (fun _ _ ↦ 0) ∧
      ¬ SatisfiesSensorDisabledLower (V := Unit) (α := Unit) (σ := Unit) (T := 1)
        (fun _ _ ↦ true) (fun _ ↦ 0) M (fun _ _ _ ↦ 1) (fun _ _ ↦ 0)) := by
  constructor <;> intro M hM <;> constructor
  · intro s t _
    rw [knockoutWindowCount_eq_zero_of_zero _ _ (fun _ _ _ _ ↦ rfl) s t, zero_div]
    exact zero_le_one
  · intro hup; have hle := hup () ⟨1, by simp⟩ (by simp)
    rw [knockoutWindowCount_eq_zero_of_zero _ _ (fun _ _ _ _ ↦ rfl) () ⟨1, by simp⟩] at hle
    linarith
  · intro s t _; exact knockoutWindowCount_nonneg _ _ (fun _ _ _ ↦ zero_le_one) s t
  · intro hlo; have hle := hlo () ⟨1, by simp⟩ (by simp)
    have hcard : (Finset.univ.filter (fun τ : Fin 2 ↦
        max 1 ((⟨1, by simp⟩ : Fin 2).val - 0) ≤ τ.val ∧
        τ.val ≤ (⟨1, by simp⟩ : Fin 2).val)).card = 1 := by decide
    have h1 : knockoutWindowCount (T := 1) (fun _ _ ↦ true) (fun _ ↦ 0)
        (fun (_ : Unit) _ (_ : Unit) ↦ (1 : ℝ)) () ⟨1, by simp⟩ = 1 := by
      rw [knockoutWindowCount_def]
      simp only [Finset.filter_true, Finset.univ_unique, PUnit.default_eq_unit,
        Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hcard
    rw [h1] at hle; have hpos : 0 < (1 : ℝ) / M := div_pos zero_lt_one hM; linarith

/-- Budget bound on `knockoutWindowCount`: if `0 < cMin ≤ C a` for all `a`, then
`SatisfiesKnockoutBudget C B αVar` implies `knockoutWindowCount K Δ αVar s t ≤ B / cMin`. -/
theorem knockoutWindowCount_le_div_of_budget {K : σ → V → Bool} {Δ : α → ℕ} {C : α → ℝ}
    {B cMin : ℝ} {αVar : α → Fin (T + 1) → V → ℝ}
    (hnn : ∀ a t v, 0 ≤ αVar a t v) (hcMin : 0 < cMin) (hC : ∀ a, cMin ≤ C a)
    (hbud : SatisfiesKnockoutBudget C B αVar) (s : σ) (t : Fin (T + 1)) :
    knockoutWindowCount K Δ αVar s t ≤ B / cMin := by
  refine (le_div_iff₀ hcMin).mpr ?_; rw [mul_comm, knockoutWindowCount_def, Finset.mul_sum]
  have hstep1 :
      ∑ j ∈ Finset.univ.filter (fun j ↦ K s j = true), cMin * ∑ a : α, ∑ τ ∈ Finset.univ.filter
        (fun τ : Fin (T + 1) ↦ max 1 (t.val - Δ a) ≤ τ.val ∧ τ.val ≤ t.val), αVar a τ j ≤
      ∑ j : V, ∑ a : α, ∑ τ ∈ Finset.univ.filter (fun τ : Fin (T + 1) ↦ 0 < τ.val),
        C a * αVar a τ j := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ ↦
      mul_nonneg hcMin.le (Finset.sum_nonneg fun a _ ↦
        Finset.sum_nonneg fun τ _ ↦ hnn a τ j))).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ ↦ ?_; rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun τ hτ ↦ mul_le_mul_of_nonneg_right (hC a) (hnn a τ j)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun τ hτ ↦ ?_)
        (fun τ _ _ ↦ mul_nonneg (hcMin.le.trans (hC a)) (hnn a τ j)))
    rw [Finset.mem_filter] at hτ ⊢
    exact ⟨Finset.mem_univ τ,
      lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) hτ.2.1⟩
  exact hstep1.trans ((Finset.sum_comm).le.trans hbud)

/-- Validity of `M = B / min_a C_a` (`line 1042`) when `[Nonempty α]` and `∀ a, 0 < C a`. -/
theorem knockoutWindowCount_le_budget_div_min [Nonempty α]
    {K : σ → V → Bool} {Δ : α → ℕ} {C : α → ℝ} {B : ℝ} {αVar : α → Fin (T + 1) → V → ℝ}
    (hnn : ∀ a t v, 0 ≤ αVar a t v) (hCpos : ∀ a, 0 < C a)
    (hbud : SatisfiesKnockoutBudget C B αVar) (s : σ) (t : Fin (T + 1)) :
    let cMin := (Finset.univ.image C).min' (Finset.image_nonempty.mpr Finset.univ_nonempty)
    0 < cMin ∧ knockoutWindowCount K Δ αVar s t ≤ B / cMin := by
  have hne : (Finset.univ.image C).Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  obtain ⟨a₀, _, ha₀⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
  have hcMin_pos : 0 < (Finset.univ.image C).min' hne := by rw [← ha₀]; exact hCpos a₀
  exact ⟨hcMin_pos, knockoutWindowCount_le_div_of_budget hnn hcMin_pos
    (fun a ↦ Finset.min'_le _ (C a) (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)) hbud s t⟩

/-- Unconditional Big-$M$ bound `knockoutWindowCount K Δ αVar s t ≤ Fintype.card α * T`. -/
theorem knockoutWindowCount_le_card_mul {K : σ → V → Bool} {Δ : α → ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} {αVar : α → Fin (T + 1) → V → ℝ}
    (hxbin : IsBinaryMovementVars x) (hxsum : SatisfiesPosSum x)
    (hnn : ∀ a t v, 0 ≤ αVar a t v) (hat : SatisfiesKnockoutAtVertex x αVar)
    (s : σ) (t : Fin (T + 1)) :
    knockoutWindowCount K Δ αVar s t ≤ (Fintype.card α : ℝ) * (T : ℝ) := by
  rw [knockoutWindowCount_def]
  have hswap :
      ∑ j ∈ Finset.univ.filter (fun j ↦ K s j = true), ∑ a : α, ∑ τ ∈ Finset.univ.filter
        (fun τ : Fin (T + 1) ↦ max 1 (t.val - Δ a) ≤ τ.val ∧ τ.val ≤ t.val), αVar a τ j =
      ∑ a : α, ∑ τ ∈ Finset.univ.filter
          (fun τ : Fin (T + 1) ↦ max 1 (t.val - Δ a) ≤ τ.val ∧ τ.val ≤ t.val),
        ∑ j ∈ Finset.univ.filter (fun j ↦ K s j = true), αVar a τ j := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  rw [hswap]
  have hcard_pos : (Finset.univ.filter (fun τ : Fin (T + 1) ↦ 0 < τ.val)).card = T := by
    have hcomp : Finset.univ.filter (fun τ : Fin (T + 1) ↦ 0 < τ.val) =
        Finset.univ.erase (0 : Fin (T + 1)) := by
      ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Fin.ext_iff, Fin.val_zero, and_true]; exact Nat.pos_iff_ne_zero
    rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hagent : ∀ a : α, ∑ τ ∈ Finset.univ.filter
      (fun τ : Fin (T + 1) ↦ max 1 (t.val - Δ a) ≤ τ.val ∧ τ.val ≤ t.val),
      ∑ j ∈ Finset.univ.filter (fun j ↦ K s j = true), αVar a τ j ≤ (T : ℝ) := by
    intro a
    have hτ_bound : ∀ τ ∈ Finset.univ.filter
        (fun τ : Fin (T + 1) ↦ max 1 (t.val - Δ a) ≤ τ.val ∧ τ.val ≤ t.val),
        ∑ j ∈ Finset.univ.filter (fun j ↦ K s j = true), αVar a τ j ≤ 1 := fun τ hτ ↦ by
      have hpos : 0 < τ.val := lt_of_lt_of_le
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) (Finset.mem_filter.mp hτ).2.1
      have hle_sumV := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun j ↦ K s j = true) Finset.univ) (fun j _ _ ↦ hnn a τ j)
      have hle_x : ∑ j : V, αVar a τ j ≤ ∑ j : V, x a τ (some j) :=
        Finset.sum_le_sum fun j _ ↦ hat a τ j hpos
      have hsum_opt : ∑ j : V, x a τ (some j) ≤ ∑ w : Option V, x a τ w := by
        rw [Fintype.sum_option]; linarith [(hxbin a τ none).nonneg]
      linarith [hxsum a τ hpos]
    have hcard_le : (Finset.univ.filter (fun τ : Fin (T + 1) ↦
        max 1 (t.val - Δ a) ≤ τ.val ∧ τ.val ≤ t.val)).card ≤ T :=
      (Finset.card_le_card fun τ hτ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ τ,
        lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
          (Finset.mem_filter.mp hτ).2.1⟩).trans hcard_pos.le
    exact (Finset.sum_le_sum hτ_bound).trans (by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hcard_le)
  exact (Finset.sum_le_sum fun a _ ↦ hagent a).trans (by simp)

omit [Fintype V] [Fintype α] in
/-- Sharpness counterexample for `M = B / min {C a | 0 < C a}` when some agent has `C a = 0`:
on `SimpleGraph.pathGraph 2` (`target = 1`, `γ = 0`, `T = 3`, two sensors covering vertex `0`
with `Ω = 2`), with `C = ![0, 1]` and `B = 1` (`M = 1`), agent `0` satisfies all movement,
target-arrival, target-exit, excess-agent, knockout-at-vertex, knockout-useful, budget,
sensor-disabled-upper, and detection constraints while incurring `knockoutWindowCount = 2 > 1 = M`
at `t = 2`, making `\label{eqlam2}` infeasible for any binary `lam`. -/
theorem paperBigM_zero_cost_counterexample :
    let G := SimpleGraph.pathGraph 2
    let γ : Fin 2 → Fin 2 := fun _ ↦ 0
    let target : Fin 2 := 1
    let d : Fin 2 → Fin 2 → Bool := fun _ v ↦ decide (v = 0)
    let K : Fin 2 → Fin 2 → Bool := fun _ v ↦ decide (v = 0)
    let C : Fin 2 → ℝ := ![0, 1]
    ∃ (B M : ℝ) (αVar : Fin 2 → Fin 4 → Fin 2 → ℝ) (lam0 : Fin 2 → Fin 4 → ℝ)
      (y0 : Fin 2 → Fin 2 → Fin 4 → ℝ) (x : Fin 2 → Fin 4 → Option (Fin 2) → ℝ),
      B = 1 ∧ M = 1 ∧ (∀ a, 0 ≤ C a) ∧ C 0 = 0 ∧ C 1 = 1 ∧
      (∀ s, d s target = false) ∧ (∀ a, γ a ≠ target) ∧
      IsMovementFeasible G γ 3 x ∧ SatisfiesFixedTarget x target ∧
      SatisfiesHorizonTarget x target ∧ SatisfiesTargetExit x target ∧
      SatisfiesExcessAgentsKnockout x αVar target ∧
      IsBinaryKnockoutVars αVar lam0 y0 ∧
      SatisfiesKnockoutAtVertex x αVar ∧ SatisfiesKnockoutUseful K αVar ∧
      SatisfiesKnockoutBudget C B αVar ∧
      SatisfiesSensorDisabledUpper K (fun _ ↦ 1) αVar lam0 ∧
      SatisfiesDetectLower d target 2 x lam0 y0 ∧ SatisfiesDetectLimit 2 y0 ∧
      M < knockoutWindowCount K (fun _ ↦ 1) αVar 0 ⟨2, by simp⟩ ∧
      ¬ ∃ lam : Fin 2 → Fin 4 → ℝ, (∀ s t, Optimization.IsBinary (lam s t)) ∧
          SatisfiesSensorDisabledLower K (fun _ ↦ 1) M αVar lam := by
  let G := SimpleGraph.pathGraph 2
  let γ : Fin 2 → Fin 2 := fun _ ↦ 0
  let target : Fin 2 := 1
  let d : Fin 2 → Fin 2 → Bool := fun _ v ↦ decide (v = 0)
  let K : Fin 2 → Fin 2 → Bool := fun _ v ↦ decide (v = 0)
  let C : Fin 2 → ℝ := ![0, 1]
  let pos : Fin 2 → Fin 4 → Option (Fin 2) := fun a t ↦
    if a = 0 then if t.val ≤ 2 then some 0 else some 1
    else if t.val = 0 then some 0 else none
  let x := indicatorOfWalk pos
  let αVar : Fin 2 → Fin 4 → Fin 2 → ℝ := fun a t v ↦
    if a = 0 ∧ (t.val = 1 ∨ t.val = 2) ∧ v = 0 then 1 else 0
  let lam0 : Fin 2 → Fin 4 → ℝ := fun _ t ↦ if 0 < t.val then 1 else 0
  let y0 : Fin 2 → Fin 2 → Fin 4 → ℝ := fun _ _ _ ↦ 0
  have hwalk : IsAbsorbingWalk G γ 3 pos := by
    refine ⟨fun a ↦ by fin_cases a <;> rfl, fun a t ↦ ?_⟩
    fin_cases a <;> fin_cases t <;> simp [pos, G, SimpleGraph.pathGraph_adj]
  have hxfeas := isMovementFeasible_indicatorOfWalk_iff.mpr hwalk
  have hfixed : SatisfiesFixedTarget x target := by
    rw [satisfiesFixedTarget_iff, Fin.sum_univ_two]
    norm_num [x, indicatorOfWalk_apply, pos, Fin.last, target]
  have htgt : SatisfiesHorizonTarget x target := by
    rw [satisfiesHorizonTarget_iff, Fin.sum_univ_two]
    simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [x, indicatorOfWalk_apply, pos, target]
  have hexit : SatisfiesTargetExit x target := fun a t ht ↦ by
    fin_cases a <;> fin_cases t <;> first
      | exact absurd ht (by decide)
      | norm_num [x, indicatorOfWalk_apply, pos, target]
  have hexcess : SatisfiesExcessAgentsKnockout x αVar target := fun a _ ↦ by
    fin_cases a <;>
      · simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
        norm_num [x, indicatorOfWalk_apply, pos, αVar, target]
  have hbin : IsBinaryKnockoutVars αVar lam0 y0 :=
    ⟨fun _ _ _ ↦ Optimization.isBinary_ite _, fun _ _ ↦ Optimization.isBinary_ite _,
      fun _ _ _ ↦ Optimization.isBinary_zero⟩
  have hat : SatisfiesKnockoutAtVertex x αVar := fun a t v ht ↦ by
    fin_cases a <;> fin_cases t <;> fin_cases v <;> first
      | exact absurd ht (by decide)
      | norm_num [αVar, x, indicatorOfWalk_apply, pos]
  have huseful : SatisfiesKnockoutUseful K αVar := fun a t v _ hK ↦ by
    have h0 := hK 0
    have hv : v ≠ 0 := by intro h; subst h; simp [K] at h0
    simp [αVar, hv]
  have hbud : SatisfiesKnockoutBudget C 1 αVar := by
    rw [satisfiesKnockoutBudget_iff, Fin.sum_univ_two]
    simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [C, αVar]
  have hK0 : Finset.univ.filter (fun j : Fin 2 ↦ K 0 j = true) = {0} := by decide
  have hK1 : Finset.univ.filter (fun j : Fin 2 ↦ K 1 j = true) = {0} := by decide
  have hup : SatisfiesSensorDisabledUpper K (fun _ ↦ 1) αVar lam0 := fun s t ht ↦ by
    rw [knockoutWindowCount_def]
    have hKs : Finset.univ.filter (fun j : Fin 2 ↦ K s j = true) = {0} := by
      fin_cases s <;> [exact hK0; exact hK1]
    rw [hKs, Finset.sum_singleton, Fin.sum_univ_two]
    fin_cases t
    · exact absurd ht (by decide)
    · have hf : Finset.univ.filter (fun τ : Fin 4 ↦ max 1 (1 - 1) ≤ τ.val ∧ τ.val ≤ 1) =
          {1} := by decide
      rw [hf, Finset.sum_singleton, Finset.sum_singleton]; norm_num [lam0, αVar]
    · have hf : Finset.univ.filter (fun τ : Fin 4 ↦ max 1 (2 - 1) ≤ τ.val ∧ τ.val ≤ 2) =
          {1, 2} := by decide
      rw [hf, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2),
        Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]; norm_num [lam0, αVar]
    · have hf : Finset.univ.filter (fun τ : Fin 4 ↦ max 1 (3 - 1) ≤ τ.val ∧ τ.val ≤ 3) =
          {2, 3} := by decide
      rw [hf, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
        Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]; norm_num [lam0, αVar]
  have hdet_lo : SatisfiesDetectLower d target 2 x lam0 y0 := fun s a t v ht _ _ ↦ by
    have hlam1 : lam0 s t = 1 := by dsimp [lam0]; split_ifs <;> [rfl; omega]
    have hxle : x a t (some v) ≤ 1 := (hxfeas.binary a t (some v)).le_one
    dsimp only [y0]; linarith
  have hdet_lim : SatisfiesDetectLimit 2 y0 := fun _ _ _ ↦ by simp [y0]
  have hcnt : knockoutWindowCount K (fun _ ↦ 1) αVar 0 ⟨2, by simp⟩ = 2 := by
    rw [knockoutWindowCount_def, hK0, Finset.sum_singleton, Fin.sum_univ_two]
    have hf : Finset.univ.filter (fun τ : Fin 4 ↦
        max 1 ((⟨2, by simp⟩ : Fin 4).val - 1) ≤ τ.val ∧
        τ.val ≤ (⟨2, by simp⟩ : Fin 4).val) = {1, 2} := by decide
    rw [hf, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2),
      Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]; norm_num [αVar]
  refine ⟨1, 1, αVar, lam0, y0, x, rfl, rfl, fun a ↦ by fin_cases a <;> norm_num [C],
    rfl, rfl, fun _ ↦ rfl, fun _ ↦ by dsimp [γ, target]; decide, hxfeas, hfixed, htgt, hexit,
    hexcess, hbin, hat, huseful, hbud, hup, hdet_lo, hdet_lim, by linarith, ?_⟩
  rintro ⟨lam, hlam_bin, hlo⟩; have hle := hlo 0 ⟨2, by simp⟩ (by simp)
  rw [hcnt, div_one] at hle; linarith [(hlam_bin 0 ⟨2, by simp⟩).le_one]

end BigMExactness

/-! ### Post-processing normalization of detection variables -/

section PostProcessing

variable {V α σ : Type*} {T : ℕ} [Fintype V] [DecidableEq V] [Fintype σ]

/-- Canonical minimal binary detection indicator (`lines 1068-1070`): `1` iff `0 < t.val`,
sensor `s` is active (`lam s t = 0`), and agent `a` occupies some `v ∈ vulnerableVertices`
detectable by `s` at time `t`. -/
noncomputable def canonicalDetectVar (d : σ → V → Bool) (target : V) (Ω : ℕ)
    (x : α → Fin (T + 1) → Option V → ℝ) (lam : σ → Fin (T + 1) → ℝ)
    (s : σ) (a : α) (t : Fin (T + 1)) : ℝ :=
  @ite ℝ (0 < t.val ∧ lam s t = 0 ∧
      ∃ v ∈ vulnerableVertices d target Ω, d s v = true ∧ x a t (some v) = 1)
    (Classical.propDecidable _) 1 0
lemma canonicalDetectVar_def (d : σ → V → Bool) (target : V) (Ω : ℕ)
    (x : α → Fin (T + 1) → Option V → ℝ) (lam : σ → Fin (T + 1) → ℝ)
    (s : σ) (a : α) (t : Fin (T + 1)) :
    canonicalDetectVar d target Ω x lam s a t = @ite ℝ (0 < t.val ∧ lam s t = 0 ∧
      ∃ v ∈ vulnerableVertices d target Ω, d s v = true ∧ x a t (some v) = 1)
      (Classical.propDecidable _) 1 0 := rfl
@[simp, grind =]
lemma canonicalDetectVar_eq_one_iff {d : σ → V → Bool} {target : V} {Ω : ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} {lam : σ → Fin (T + 1) → ℝ}
    {s : σ} {a : α} {t : Fin (T + 1)} :
    canonicalDetectVar d target Ω x lam s a t = 1 ↔ 0 < t.val ∧ lam s t = 0 ∧
      ∃ v ∈ vulnerableVertices d target Ω, d s v = true ∧ x a t (some v) = 1 := by
  classical
  rw [canonicalDetectVar_def]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h01 ↦ by norm_num at h01, fun hc ↦ absurd hc h⟩
@[simp, grind =]
lemma canonicalDetectVar_eq_zero_iff {d : σ → V → Bool} {target : V} {Ω : ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} {lam : σ → Fin (T + 1) → ℝ}
    {s : σ} {a : α} {t : Fin (T + 1)} :
    canonicalDetectVar d target Ω x lam s a t = 0 ↔ ¬ (0 < t.val ∧ lam s t = 0 ∧
      ∃ v ∈ vulnerableVertices d target Ω, d s v = true ∧ x a t (some v) = 1) := by
  classical
  rw [canonicalDetectVar_def]; split_ifs with h
  · exact ⟨fun h10 ↦ by norm_num at h10, fun hnh ↦ absurd h hnh⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- Every entry of `canonicalDetectVar` is binary (`0` or `1`). -/
theorem isBinary_canonicalDetectVar (d : σ → V → Bool) (target : V) (Ω : ℕ)
    (x : α → Fin (T + 1) → Option V → ℝ) (lam : σ → Fin (T + 1) → ℝ)
    (s : σ) (a : α) (t : Fin (T + 1)) :
    Optimization.IsBinary (canonicalDetectVar d target Ω x lam s a t) := by
  rw [canonicalDetectVar_def]; exact @Optimization.isBinary_ite _ (Classical.propDecidable _)

/-- `canonicalDetectVar` always satisfies `\label{deq2}` whenever `x` and `lam` are binary. -/
theorem satisfiesDetectLower_canonicalDetectVar {d : σ → V → Bool} {target : V} {Ω : ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} {lam : σ → Fin (T + 1) → ℝ}
    (hxbin : IsBinaryMovementVars x) (hlam : ∀ s t, Optimization.IsBinary (lam s t)) :
    SatisfiesDetectLower d target Ω x lam (canonicalDetectVar d target Ω x lam) := by
  intro s a t v ht hv hd
  have hy_nn := (isBinary_canonicalDetectVar d target Ω x lam s a t).nonneg
  rcases hxbin a t (some v) with hx0 | hx1
  · rw [hx0]; linarith [(hlam s t).nonneg]
  · rcases hlam s t with hl0 | hl1
    · rw [hx1, hl0, canonicalDetectVar_eq_one_iff.mpr ⟨ht, hl0, v, hv, hd, hx1⟩]; norm_num
    · rw [hx1, hl1]; linarith

/-- Pointwise minimality of `canonicalDetectVar`: any nonnegative `y` satisfying `\label{deq2}`
dominates `canonicalDetectVar` everywhere. -/
theorem canonicalDetectVar_le_of_satisfiesDetectLower {d : σ → V → Bool} {target : V} {Ω : ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} {lam : σ → Fin (T + 1) → ℝ}
    {y : σ → α → Fin (T + 1) → ℝ}
    (hynn : ∀ s a t, 0 ≤ y s a t) (hdeq2 : SatisfiesDetectLower d target Ω x lam y)
    (s : σ) (a : α) (t : Fin (T + 1)) :
    canonicalDetectVar d target Ω x lam s a t ≤ y s a t := by
  rcases isBinary_canonicalDetectVar d target Ω x lam s a t with hy0 | hy1
  · rw [hy0]; exact hynn s a t
  · obtain ⟨ht, hl0, v, hv, hd, hx1⟩ := canonicalDetectVar_eq_one_iff.mp hy1
    have hle := hdeq2 s a t v ht hv hd; rw [hx1, hl0, sub_zero] at hle; linarith

/-- Post-processing normalization (`lines 1068-1070`): replacing `y` by `canonicalDetectVar`
preserves binary integrality, and `\label{deq3}`, and minimizes `y` pointwise. -/
theorem canonicalDetectVar_postprocess {d : σ → V → Bool} {target : V} {Ω : ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} {αVar : α → Fin (T + 1) → V → ℝ}
    {lam : σ → Fin (T + 1) → ℝ} {y : σ → α → Fin (T + 1) → ℝ}
    (hxbin : IsBinaryMovementVars x) (hbin : IsBinaryKnockoutVars αVar lam y)
    (hdeq2 : SatisfiesDetectLower d target Ω x lam y) (hdeq3 : SatisfiesDetectLimit Ω y) :
    let yStar := canonicalDetectVar d target Ω x lam
    IsBinaryKnockoutVars αVar lam yStar ∧ SatisfiesDetectLower d target Ω x lam yStar ∧
      SatisfiesDetectLimit Ω yStar ∧ (∀ s a t, yStar s a t ≤ y s a t) := by
  have hle := canonicalDetectVar_le_of_satisfiesDetectLower
    (fun s a t ↦ (hbin.y s a t).nonneg) hdeq2
  exact ⟨⟨hbin.alphaVar, hbin.lam, isBinary_canonicalDetectVar d target Ω x lam⟩,
    satisfiesDetectLower_canonicalDetectVar hxbin hbin.lam,
    fun a t ht ↦ (Finset.sum_le_sum fun s _ ↦ hle s a t).trans (hdeq3 a t ht), hle⟩

/-- Post-processing preservation of the full `IsKnockoutFeasible` bundle. -/
theorem IsKnockoutFeasible.postprocess [Fintype α]
    {K : σ → V → Bool} {d : σ → V → Bool} {target : V} {Ω : ℕ} {C : α → ℝ} {B : ℝ}
    {Δ : α → ℕ} {M : ℝ} {x : α → Fin (T + 1) → Option V → ℝ}
    {αVar : α → Fin (T + 1) → V → ℝ} {lam : σ → Fin (T + 1) → ℝ}
    {y : σ → α → Fin (T + 1) → ℝ} (hxbin : IsBinaryMovementVars x)
    (hfeas : IsKnockoutFeasible K d target Ω C B Δ M x αVar lam y) :
    IsKnockoutFeasible K d target Ω C B Δ M x αVar lam (canonicalDetectVar d target Ω x lam) ∧
      ∀ s a t, canonicalDetectVar d target Ω x lam s a t ≤ y s a t := by
  obtain ⟨hbin', hdeq2', hdeq3', hle⟩ :=
    canonicalDetectVar_postprocess hxbin hfeas.binary hfeas.detectLower hfeas.detectLimit
  exact ⟨⟨hbin', hfeas.atVertex, hfeas.useful, hfeas.budget, hfeas.disabledUpper,
    hfeas.disabledLower, hdeq2', hdeq3'⟩, hle⟩

end PostProcessing

/-! ### Zero-budget shortest-path reduction (Section 3.4, B = 0) -/

section ZeroBudget

variable {V α σ : Type*} {T : ℕ} [Fintype V] [Fintype α]

/-- When `B ≤ 0` and every agent has strictly positive knockout cost `0 < C a`, all positive-time
knockout actions vanish (`αVar a t v = 0`). -/
theorem alphaVar_eq_zero_of_budget_nonpos {C : α → ℝ} {B : ℝ} {αVar : α → Fin (T + 1) → V → ℝ}
    (hnn : ∀ a t v, 0 ≤ αVar a t v) (hC : ∀ a, 0 < C a) (hB : B ≤ 0)
    (hbud : SatisfiesKnockoutBudget C B αVar) :
    ∀ a (t : Fin (T + 1)) v, 0 < t.val → αVar a t v = 0 := by
  have hsum_nn : ∀ a : α, 0 ≤ ∑ v : V,
      ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), C a * αVar a t v := fun a ↦
    Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun t _ ↦ mul_nonneg (hC a).le (hnn a t v)
  have htotal0 : ∑ a : α, ∑ v : V,
      ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), C a * αVar a t v = 0 :=
    le_antisymm (hbud.trans hB) (Finset.sum_nonneg fun a _ ↦ hsum_nn a)
  intro a t v ht
  have ha0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ ↦ hsum_nn a')).mp htotal0 a
    (Finset.mem_univ a)
  have hv0 := (Finset.sum_eq_zero_iff_of_nonneg (fun v' _ ↦
    Finset.sum_nonneg fun t' _ ↦ mul_nonneg (hC a).le (hnn a t' v'))).mp ha0 v (Finset.mem_univ v)
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ ↦
    mul_nonneg (hC a).le (hnn a t' v))).mp hv0 t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)
  exact (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt (hC a))

/-- Under `B ≤ 0` and `∀ a, 0 < C a`, every sensor remains active (`lam s t = 0`) for `t ≥ 1`. -/
theorem lam_eq_zero_of_budget_nonpos {K : σ → V → Bool} {Δ : α → ℕ} {C : α → ℝ} {B : ℝ}
    {αVar : α → Fin (T + 1) → V → ℝ} {lam : σ → Fin (T + 1) → ℝ}
    {y : σ → α → Fin (T + 1) → ℝ}
    (hbin : IsBinaryKnockoutVars αVar lam y) (hC : ∀ a, 0 < C a) (hB : B ≤ 0)
    (hbud : SatisfiesKnockoutBudget C B αVar)
    (hup : SatisfiesSensorDisabledUpper K Δ αVar lam) :
    ∀ s (t : Fin (T + 1)), 0 < t.val → lam s t = 0 := by
  have hα0 := alphaVar_eq_zero_of_budget_nonpos
    (fun a t v ↦ (hbin.alphaVar a t v).nonneg) hC hB hbud
  intro s t ht
  exact le_antisymm ((hup s t ht).trans (knockoutWindowCount_eq_zero_of_zero K Δ hα0 s t).le)
    (hbin.lam s t).nonneg

end ZeroBudget

end Papers.arxiv_2106_08826
