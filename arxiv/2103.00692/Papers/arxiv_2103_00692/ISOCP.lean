module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Ranjan Jha, Anamika Dubey,
   "Network-Level Optimization for Unbalanced Power Distribution System: Approximation and
   Relaxation", arXiv:2103.00692v1, https://arxiv.org/abs/2103.00692v1. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
 -/

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Papers.arxiv_2103_00692.BranchFlow

/-!
# Iterative Second-Order Cone Programming (ISOCP) for Three-Phase D-OPF

Formalizes Section IV-B of Rahul Ranjan Jha and Anamika Dubey, *Network-Level Optimization for
Unbalanced Power Distribution System: Approximation and Relaxation* (`arXiv:2103.00692v1`,
2021-02-28):

1. Second-order cone programming (SOCP) relaxation `(24)`–`(25)` of the quadratic branch flow
   equalities `(8)`–`(9)`, proving `nlpFeasibleSet ⊆ socpFeasibleSet`, exactness iff the
   feasibility gaps vanish, convexity (`Convex ℝ (socpFeasibleSet net)`), and compactness.
2. Feasibility gaps `(26)`–`(27)`, exact nonlinear directional constraints `(28)`–`(30)` / `(39)`,
   first-order linearized directional constraints `(31)`–`(32)` / `(41)` with exact Fréchet
   derivative identities, and Algorithm 2 iterate update `(33)`–`(38)`.
3. **Lemma 1** (`f_{SOCP}^* ≤ f^* ≤ f_{Sys}^*`), **Lemma 2** (convergence to `f^*` as the
   feasibility gap `e(x^{(k)}) → 0`), and **Theorem 1** (geometric decay `γ^{(k)} ≤ γ < 1` implies
   `e(x^{(k)}) → 0` and convergence to `f^*`).

## Main declarations

- `Papers.arxiv_2103_00692.IsSOCPFeasible`, `Papers.arxiv_2103_00692.socpFeasibleSet`,
  `Papers.arxiv_2103_00692.convex_socpFeasibleSet`,
  `Papers.arxiv_2103_00692.isCompact_socpFeasibleSet`.
- `Papers.arxiv_2103_00692.ISOCPGapIdx`, `Papers.arxiv_2103_00692.isocpGapVec`,
  `Papers.arxiv_2103_00692.SatisfiesExactDirectionalConstraint`,
  `Papers.arxiv_2103_00692.SatisfiesLinearizedDirectionalConstraint`.
- `Papers.arxiv_2103_00692.isocp_lemma1_sandwich`,
  `Papers.arxiv_2103_00692.isocp_lemma2_sandwich_convergence`,
  `Papers.arxiv_2103_00692.isocp_lemma2_iterate_convergence`,
  `Papers.arxiv_2103_00692.isocp_theorem1_geometric_convergence`.

## Source correspondence

Anchored to `main.tex`:
- Section IV-B (Equations `(24)`–`(25)`, lines 394–408): `IsSOCPFeasible`,
  `socpFeasibleSet`, `nlpFeasibleSet_subset_socpFeasibleSet`, `convex_socpFeasibleSet`,
  `isCompact_socpFeasibleSet`.
- Section IV-B1 & IV-B2 (Equations `(26)`–`(38)` and Algorithm 2, lines 411–525):
  `ISOCPGapIdx`, `isocpGapVec`, `isocpGapMaxErr`, `SatisfiesExactDirectionalConstraint`,
  `SatisfiesLinearizedDirectionalConstraint`, `isocpNextIterate`, `IsISOCPSubproblemFeasible`.
- Section IV-B3 (`Lemma 1`, `Lemma 2`, `Theorem 1`, lines 527–564):
  `isocp_lemma1_sandwich`, `isocp_lemma2_sandwich_convergence`,
  `isocp_lemma2_iterate_convergence`, `isocp_theorem1_geometric_convergence`,
  `nlpOptimal_satisfies_exactDirectionalConstraint`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `Papers/arxiv_2103_00692/WitnessesAndErrata.lean`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2103_00692

variable {V : Type*} (net : RadialDistNetwork V)

/-! ### 1. SOCP Relaxation `(24)`–`(25)` and Convexity / Compactness -/

/-- Second-order cone programming (SOCP) relaxation `(24)`–`(25)` of the three-phase D-OPF:
linear power flow equations `(5)`–`(7)` with CVR loads `(11)`–`(12)`, rotated second-order
cone inequalities `(P_{ij}^{pp})^2 + (Q_{ij}^{pp})^2 ≤ v_i^p l_{ij}^{pp}` and
`(l_{ij}^{pq})^2 ≤ l_{ij}^{pp} l_{ij}^{qq}`, and operational box bounds `(13)`–`(16)`. -/
def IsSOCPFeasible [Finite V] (x : DistOPFVec net) : Prop :=
  IsLinearPowerFlowFeasible net x ∧
  (∀ (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child),
    branchPowerGap net e p hp x ≤ 0) ∧
  (∀ (e : Branch net) (p q : Fin 3) (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child),
    branchCrossGap net e p q hp hq x ≤ 0) ∧
  x ∈ Optimization.feasibleBox (opfLower net) (opfUpper net)

@[simp] lemma isSOCPFeasible_iff [Finite V] (x : DistOPFVec net) :
    IsSOCPFeasible net x ↔
      IsLinearPowerFlowFeasible net x ∧
      (∀ (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child),
        branchPowerGap net e p hp x ≤ 0) ∧
      (∀ (e : Branch net) (p q : Fin 3) (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child),
        branchCrossGap net e p q hp hq x ≤ 0) ∧
      x ∈ Optimization.feasibleBox (opfLower net) (opfUpper net) := .rfl

/-- Set of all SOCP-feasible points in `DistOPFVec net`. -/
def socpFeasibleSet [Finite V] : Set (DistOPFVec net) := {x | IsSOCPFeasible net x}

@[simp, grind =] lemma mem_socpFeasibleSet_iff [Finite V] {x : DistOPFVec net} :
    x ∈ socpFeasibleSet net ↔ IsSOCPFeasible net x := .rfl

theorem nlpFeasibleSet_subset_socpFeasibleSet [Finite V] :
    nlpFeasibleSet net ⊆ socpFeasibleSet net := fun _ hx ↦
  ⟨hx.1, fun e p hp ↦ (hx.2.1 e p hp).le, fun e p q hp hq ↦ (hx.2.2.1 e p q hp hq).le, hx.2.2.2⟩

/-- Exactness criterion (Section IV-B, line 407): an SOCP-feasible point is NLP-feasible if and
only if all feasibility gaps `(26)`–`(27)` vanish. -/
theorem mem_nlpFeasibleSet_iff_mem_socpFeasibleSet_and_zero_gaps [Finite V] {x : DistOPFVec net} :
    x ∈ nlpFeasibleSet net ↔
      x ∈ socpFeasibleSet net ∧
      (∀ (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child),
        branchPowerGap net e p hp x = 0) ∧
      (∀ (e : Branch net) (p q : Fin 3) (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child),
        branchCrossGap net e p q hp hq x = 0) :=
  ⟨fun hx ↦ ⟨nlpFeasibleSet_subset_socpFeasibleSet net hx, hx.2.1, hx.2.2.1⟩,
   fun ⟨hsocp, hg1, hg2⟩ ↦ ⟨hsocp.1, hg1, hg2, hsocp.2.2.2⟩⟩

private lemma rotated_soc_convex_comb {a₁ b₁ u₁ w₁ a₂ b₂ u₂ w₂ t₁ t₂ : ℝ}
    (hu₁ : 0 ≤ u₁) (hw₁ : 0 ≤ w₁) (hu₂ : 0 ≤ u₂) (hw₂ : 0 ≤ w₂)
    (hc₁ : a₁ ^ 2 + b₁ ^ 2 ≤ u₁ * w₁) (hc₂ : a₂ ^ 2 + b₂ ^ 2 ≤ u₂ * w₂)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    (t₁ * a₁ + t₂ * a₂) ^ 2 + (t₁ * b₁ + t₂ * b₂) ^ 2 ≤
      (t₁ * u₁ + t₂ * u₂) * (t₁ * w₁ + t₂ * w₂) := by
  have hsum_nn : 0 ≤ u₁ * w₂ + u₂ * w₁ := by positivity
  have hsq_bound : (2 * (a₁ * a₂ + b₁ * b₂)) ^ 2 ≤ (u₁ * w₂ + u₂ * w₁) ^ 2 := by
    have hprod : (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) ≤ (u₁ * w₁) * (u₂ * w₂) :=
      mul_le_mul hc₁ hc₂ (by positivity) (by positivity)
    have hlagrange :
        (a₁ * a₂ + b₁ * b₂) ^ 2 + (a₁ * b₂ - a₂ * b₁) ^ 2 =
          (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := by ring
    have hid :
        (u₁ * w₂ + u₂ * w₁) ^ 2 - (2 * (a₁ * a₂ + b₁ * b₂)) ^ 2 =
          (u₁ * w₂ - u₂ * w₁) ^ 2 + 4 * ((u₁ * w₁) * (u₂ * w₂) - (a₁ * a₂ + b₁ * b₂) ^ 2) := by
      ring
    nlinarith [sq_nonneg (u₁ * w₂ - u₂ * w₁), sq_nonneg (a₁ * b₂ - a₂ * b₁)]
  have hcross : 2 * (a₁ * a₂ + b₁ * b₂) ≤ u₁ * w₂ + u₂ * w₁ := by
    nlinarith [sq_nonneg (u₁ * w₂ + u₂ * w₁ - 2 * (a₁ * a₂ + b₁ * b₂))]
  have hexpand :
      (t₁ * u₁ + t₂ * u₂) * (t₁ * w₁ + t₂ * w₂) -
        ((t₁ * a₁ + t₂ * a₂) ^ 2 + (t₁ * b₁ + t₂ * b₂) ^ 2) =
      t₁ ^ 2 * (u₁ * w₁ - (a₁ ^ 2 + b₁ ^ 2)) +
        t₂ ^ 2 * (u₂ * w₂ - (a₂ ^ 2 + b₂ ^ 2)) +
        (t₁ * t₂) * ((u₁ * w₂ + u₂ * w₁) - 2 * (a₁ * a₂ + b₁ * b₂)) := by ring
  nlinarith [sq_nonneg t₁, sq_nonneg t₂, mul_nonneg ht₁ ht₂]

/-- Convexity of the relaxed SOCP feasible set `socpFeasibleSet net` (Section IV-B, line 395). -/
theorem convex_socpFeasibleSet [Finite V] : Convex ℝ (socpFeasibleSet net) := by
  intro x hx y hy a b ha hb hab
  have hbox : a • x + b • y ∈ Optimization.feasibleBox (opfLower net) (opfUpper net) :=
    Optimization.convex_feasibleBox (opfLower net) (opfUpper net) hx.2.2.2 hy.2.2.2 ha hb hab
  refine ⟨⟨fun e p hp ↦ ?_, fun e p hp ↦ ?_, fun e p hp ↦ ?_⟩, fun e p hp ↦ ?_,
    fun e p q hp hq ↦ ?_, hbox⟩
  · have hxa := hx.1.1 e p hp
    have hya := hy.1.1 e p hp
    suffices haff : activeBalanceResidual net e p hp (a • x + b • y) =
        a * activeBalanceResidual net e p hp x + b * activeBalanceResidual net e p hp y by
      rw [haff, hxa, hya]; ring
    rw [activeBalanceResidual_def, activeBalanceResidual_def, activeBalanceResidual_def]
    simp only [cvrLoadP_def, map_add, map_smul, smul_eq_mul, mul_sub, mul_add, add_mul,
      Finset.mul_sum, Finset.sum_add_distrib]
    have h1 : (a + b) * net.pLoadNominal e.child p = net.pLoadNominal e.child p := by
      rw [hab, one_mul]
    have h2 : (a + b) * net.pDG e.child p = net.pDG e.child p := by rw [hab, one_mul]
    have h3 : (a + b) * (net.cvrP * (net.pLoadNominal e.child p / 2)) =
        net.cvrP * (net.pLoadNominal e.child p / 2) := by rw [hab, one_mul]
    ring_nf
    linarith [h1, h2, h3]
  · have hxr := hx.1.2.1 e p hp
    have hyr := hy.1.2.1 e p hp
    suffices haff : reactiveBalanceResidual net e p hp (a • x + b • y) =
        a * reactiveBalanceResidual net e p hp x + b * reactiveBalanceResidual net e p hp y by
      rw [haff, hxr, hyr]; ring
    rw [reactiveBalanceResidual_def, reactiveBalanceResidual_def, reactiveBalanceResidual_def]
    simp only [cvrLoadQ_def, map_add, map_smul, smul_eq_mul, mul_sub, mul_add, add_mul,
      Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (a + b) * net.qLoadNominal e.child p = net.qLoadNominal e.child p := by
      rw [hab, one_mul]
    have h2 : (a + b) * (net.cvrQ * (net.qLoadNominal e.child p / 2)) =
        net.cvrQ * (net.qLoadNominal e.child p / 2) := by rw [hab, one_mul]
    ring_nf
    linarith [h1, h2]
  · have hxv := hx.1.2.2 e p hp
    have hyv := hy.1.2.2 e p hp
    rw [voltageDropResidual_eq_clm] at hxv hyv ⊢
    simp only [map_add, map_smul, smul_eq_mul, hxv, hyv, mul_zero, add_zero]
  · rw [branchPowerGap_def]
    simp only [map_add, map_smul, smul_eq_mul]
    have hx1 := hx.2.1 e p hp
    have hy1 := hy.2.1 e p hp
    rw [branchPowerGap_def] at hx1 hy1
    have hcomb := rotated_soc_convex_comb
      (v_pos_of_mem_feasibleBox net hx.2.2.2 e.parent p (net.phases_mono e.adj hp)).le
      (lDiag_nonneg_of_mem_feasibleBox net hx.2.2.2 e p hp)
      (v_pos_of_mem_feasibleBox net hy.2.2.2 e.parent p (net.phases_mono e.adj hp)).le
      (lDiag_nonneg_of_mem_feasibleBox net hy.2.2.2 e p hp)
      (sub_nonpos.mp hx1) (sub_nonpos.mp hy1) ha hb
    linarith
  · rw [branchCrossGap_def]
    simp only [map_add, map_smul, smul_eq_mul]
    have hx2 := hx.2.2.1 e p q hp hq
    have hy2 := hy.2.2.1 e p q hp hq
    rw [branchCrossGap_def] at hx2 hy2
    have hcomb := rotated_soc_convex_comb
      (a₁ := lCrossProj e p q hp hq x) (b₁ := 0)
      (a₂ := lCrossProj e p q hp hq y) (b₂ := 0)
      (lDiag_nonneg_of_mem_feasibleBox net hx.2.2.2 e p hp)
      (lDiag_nonneg_of_mem_feasibleBox net hx.2.2.2 e q hq)
      (lDiag_nonneg_of_mem_feasibleBox net hy.2.2.2 e p hp)
      (lDiag_nonneg_of_mem_feasibleBox net hy.2.2.2 e q hq)
      (by linarith) (by linarith) ha hb
    linarith

theorem isClosed_socpFeasibleSet [Finite V] : IsClosed (socpFeasibleSet net) := by
  have heq : socpFeasibleSet net =
      {x : DistOPFVec net | IsLinearPowerFlowFeasible net x} ∩
      (⋂ (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child),
        {x | branchPowerGap net e p hp x ≤ 0}) ∩
      (⋂ (e : Branch net) (p : Fin 3) (q : Fin 3) (hp : p ∈ net.phases e.child)
        (hq : q ∈ net.phases e.child), {x | branchCrossGap net e p q hp hq x ≤ 0}) ∩
      Optimization.feasibleBox (opfLower net) (opfUpper net) := by
    ext x; simp [socpFeasibleSet, IsSOCPFeasible, and_assoc]
  rw [heq]
  exact (((isClosed_isLinearPowerFlowFeasible net).inter
    (isClosed_iInter fun e ↦ isClosed_iInter fun p ↦ isClosed_iInter fun hp ↦
      isClosed_le (contDiff_branchPowerGap net e p hp).continuous continuous_const)).inter
    (isClosed_iInter fun e ↦ isClosed_iInter fun p ↦ isClosed_iInter fun q ↦
      isClosed_iInter fun hp ↦ isClosed_iInter fun hq ↦
      isClosed_le (contDiff_branchCrossGap net e p q hp hq).continuous continuous_const)).inter
    (Optimization.isClosed_feasibleBox _ _)

/-- Compactness of `socpFeasibleSet net` in `DistOPFVec net`. -/
theorem isCompact_socpFeasibleSet [Finite V] : IsCompact (socpFeasibleSet net) :=
  (Optimization.isCompact_feasibleBox (opfLower net) (opfUpper net)).of_isClosed_subset
    (isClosed_socpFeasibleSet net) fun _ hx ↦ hx.2.2.2

/-! ### 2. Feasibility Gaps `(26)`–`(27)` & Directional Constraints `(28)`–`(33)`, `(39)`–`(41)` -/

/-- Index type for all branch feasibility gap components `e_{ij}^{pp}` and `e_{ij}^{pq}` (`p < q`)
in `(26)`–`(27)`. -/
inductive ISOCPGapIdx : Type _
  | diagGap (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child)
  | crossGap (e : Branch net) (p q : Fin 3) (hpq : p < q)
      (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child)

instance [Finite V] : Finite (ISOCPGapIdx net) := by
  let emb : ISOCPGapIdx net → (Branch net × Fin 3) ⊕ (Branch net × Fin 3 × Fin 3) := fun
    | .diagGap e p _ => Sum.inl (e, p)
    | .crossGap e p q _ _ _ => Sum.inr (e, p, q)
  refine Finite.of_injective emb fun a b h ↦ ?_
  cases a <;> cases b <;> cases h <;> rfl

noncomputable instance [Finite V] : Fintype (ISOCPGapIdx net) := Fintype.ofFinite _

/-- Vector-valued feasibility gap `e(x)` combining `(26)` and `(27)` (line 534). -/
noncomputable def isocpGapVec (x : DistOPFVec net) (i : ISOCPGapIdx net) : ℝ :=
  match i with
  | .diagGap e p hp => branchPowerGap net e p hp x
  | .crossGap e p q _ hp hq => branchCrossGap net e p q hp hq x

@[simp] lemma isocpGapVec_diagGap (x : DistOPFVec net) (e : Branch net) (p : Fin 3)
    (hp : p ∈ net.phases e.child) :
    isocpGapVec net x (.diagGap e p hp) = branchPowerGap net e p hp x := rfl

@[simp] lemma isocpGapVec_crossGap (x : DistOPFVec net) (e : Branch net) (p q : Fin 3)
    (hpq : p < q) (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child) :
    isocpGapVec net x (.crossGap e p q hpq hp hq) = branchCrossGap net e p q hp hq x := rfl

theorem continuous_isocpGapVec [Finite V] : Continuous (isocpGapVec net) := by
  refine continuous_pi fun i ↦ ?_
  cases i with
  | diagGap e p hp => exact (contDiff_branchPowerGap net e p hp).continuous
  | crossGap e p q _ hp hq => exact (contDiff_branchCrossGap net e p q hp hq).continuous

/-- Algorithm 2 stopping error `ε^{(k)} = max(|e_{ij}^{pp(k)}|, |e_{ij}^{pq(k)}|)` (lines 492,
513, 519), defined as the `ℓ_∞` supremum norm `‖isocpGapVec net x‖`. -/
noncomputable def isocpGapMaxErr [Finite V] (x : DistOPFVec net) : ℝ :=
  ‖isocpGapVec net x‖

lemma isocpGapMaxErr_nonneg [Finite V] (x : DistOPFVec net) :
    0 ≤ isocpGapMaxErr net x :=
  norm_nonneg _

lemma abs_isocpGapVec_le_isocpGapMaxErr [Finite V] (x : DistOPFVec net) (i : ISOCPGapIdx net) :
    |isocpGapVec net x i| ≤ isocpGapMaxErr net x :=
  norm_le_pi_norm (isocpGapVec net x) i

lemma isocpGapMaxErr_le_iff [Finite V] (x : DistOPFVec net) {ε : ℝ} (hε : 0 ≤ ε) :
    isocpGapMaxErr net x ≤ ε ↔ ∀ i : ISOCPGapIdx net, |isocpGapVec net x i| ≤ ε :=
  pi_norm_le_iff_of_nonneg hε

lemma isocpGapMaxErr_eq_zero_iff [Finite V] (x : DistOPFVec net) :
    isocpGapMaxErr net x = 0 ↔ ∀ i : ISOCPGapIdx net, isocpGapVec net x i = 0 := by
  rw [isocpGapMaxErr, norm_eq_zero, funext_iff]
  rfl

theorem isocpGapVec_nonpos_of_mem_socpFeasibleSet [Finite V] {x : DistOPFVec net}
    (hx : x ∈ socpFeasibleSet net) (i : ISOCPGapIdx net) :
    isocpGapVec net x i ≤ 0 := by
  cases i with
  | diagGap e p hp => exact hx.2.1 e p hp
  | crossGap e p q _ hp hq => exact hx.2.2.1 e p q hp hq

theorem isocpGapVec_eq_zero_iff_mem_nlpFeasibleSet [Finite V] {x : DistOPFVec net}
    (hx : x ∈ socpFeasibleSet net) :
    (∀ i : ISOCPGapIdx net, isocpGapVec net x i = 0) ↔ x ∈ nlpFeasibleSet net := by
  rw [mem_nlpFeasibleSet_iff_mem_socpFeasibleSet_and_zero_gaps]
  refine ⟨fun h ↦ ⟨hx, fun e p hp ↦ h (.diagGap e p hp), fun e p q hp hq ↦ ?_⟩,
    fun ⟨_, h1, h2⟩ i ↦ ?_⟩
  · rcases lt_trichotomy p q with hpq | rfl | hqp
    · exact h (.crossGap e p q hpq hp hq)
    · simp [branchCrossGap_def, lCrossProj_self, sq]
    · rw [branchCrossGap_def, lCrossProj_symm, mul_comm (lDiagProj e p hp x)]
      exact h (.crossGap e q p hqp hq hp)
  · cases i with
    | diagGap e p hp => exact h1 e p hp
    | crossGap e p q _ hp hq => exact h2 e p q hp hq

/-- Exact nonlinear directional constraint `(28)`–`(30)` / `(39)`:
`e(x^{(k+1)}) ≥ γ e(x^{(k)})` componentwise. -/
def SatisfiesExactDirectionalConstraint (γ : ℝ)
    (xCurr xNext : DistOPFVec net) : Prop :=
  ∀ i : ISOCPGapIdx net, γ * isocpGapVec net xCurr i ≤ isocpGapVec net xNext i

/-- Recursive directional contraction across all iterations `k ∈ ℕ`. -/
def SatisfiesExactDirectionalSteps (γ : ℝ) (x : ℕ → DistOPFVec net) : Prop :=
  ∀ k : ℕ, SatisfiesExactDirectionalConstraint net γ (x k) (x (k + 1))

/-- True NLP-feasible points always satisfy the exact directional constraint `(39)` from any
SOCP-feasible iterate `xCurr` whenever `0 ≤ γ` (Section IV-B3, line 563). -/
theorem nlpOptimal_satisfies_exactDirectionalConstraint [Finite V] {γ : ℝ} (hγ : 0 ≤ γ)
    {xCurr xOpt : DistOPFVec net} (hxCurr : xCurr ∈ socpFeasibleSet net)
    (hxOpt : xOpt ∈ nlpFeasibleSet net) :
    SatisfiesExactDirectionalConstraint net γ xCurr xOpt := by
  intro i
  have h0 : isocpGapVec net xOpt i = 0 :=
    (isocpGapVec_eq_zero_iff_mem_nlpFeasibleSet net
      (nlpFeasibleSet_subset_socpFeasibleSet net hxOpt)).mpr hxOpt i
  rw [h0]
  exact mul_nonpos_of_nonneg_of_nonpos hγ (isocpGapVec_nonpos_of_mem_socpFeasibleSet net hxCurr i)

/-- Left-hand side of the linearized directional constraint `(31)` for `e_{ij}^{pp}`:
`2 P_{ij}^{pp(k)} ΔP_{ij}^{pp} + 2 Q_{ij}^{pp(k)} ΔQ_{ij}^{pp} - l_{ij}^{pp(k)} Δv_i^p -
v_i^{p(k)} Δl_{ij}^{pp}`. -/
noncomputable def linearizedPowerDirectionalLHS (e : Branch net) (p : Fin 3)
    (hp : p ∈ net.phases e.child) (xCurr dx : DistOPFVec net) : ℝ :=
  let hp_parent : p ∈ net.phases e.parent := net.phases_mono e.adj hp
  2 * PProj e p hp xCurr * PProj e p hp dx +
    2 * QProj e p hp xCurr * QProj e p hp dx -
    lDiagProj e p hp xCurr * vProj e.parent p hp_parent dx -
    vProj e.parent p hp_parent xCurr * lDiagProj e p hp dx

lemma linearizedPowerDirectionalLHS_def (e : Branch net) (p : Fin 3)
    (hp : p ∈ net.phases e.child) (xCurr dx : DistOPFVec net) :
    linearizedPowerDirectionalLHS net e p hp xCurr dx =
      let hp_parent : p ∈ net.phases e.parent := net.phases_mono e.adj hp
      2 * PProj e p hp xCurr * PProj e p hp dx +
        2 * QProj e p hp xCurr * QProj e p hp dx -
        lDiagProj e p hp xCurr * vProj e.parent p hp_parent dx -
        vProj e.parent p hp_parent xCurr * lDiagProj e p hp dx := rfl

/-- Left-hand side of the linearized directional constraint `(32)` for `e_{ij}^{pq}`:
`2 l_{ij}^{pq(k)} Δl_{ij}^{pq} - l_{ij}^{pp(k)} Δl_{ij}^{qq} - l_{ij}^{qq(k)} Δl_{ij}^{pp}`. -/
noncomputable def linearizedCrossDirectionalLHS (e : Branch net) (p q : Fin 3)
    (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child)
    (xCurr dx : DistOPFVec net) : ℝ :=
  2 * lCrossProj e p q hp hq xCurr * lCrossProj e p q hp hq dx -
    lDiagProj e p hp xCurr * lDiagProj e q hq dx -
    lDiagProj e q hq xCurr * lDiagProj e p hp dx

lemma linearizedCrossDirectionalLHS_def (e : Branch net) (p q : Fin 3)
    (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child)
    (xCurr dx : DistOPFVec net) :
    linearizedCrossDirectionalLHS net e p q hp hq xCurr dx =
      2 * lCrossProj e p q hp hq xCurr * lCrossProj e p q hp hq dx -
        lDiagProj e p hp xCurr * lDiagProj e q hq dx -
        lDiagProj e q hq xCurr * lDiagProj e p hp dx := rfl

/-- Linearized directional constraints `(31)`–`(32)` and `(41)` on step `dx = Δx^{(k+1)}`. -/
def SatisfiesLinearizedDirectionalConstraint (γ : ℝ) (xCurr dx : DistOPFVec net) : Prop :=
  (∀ (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child),
    (γ - 1) * branchPowerGap net e p hp xCurr ≤ linearizedPowerDirectionalLHS net e p hp xCurr dx) ∧
  (∀ (e : Branch net) (p q : Fin 3) (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child),
    (γ - 1) * branchCrossGap net e p q hp hq xCurr ≤
      linearizedCrossDirectionalLHS net e p q hp hq xCurr dx)

/-- Exact Fréchet derivative verification of `(31)` and `(41)` for `e_{ij}^{pp}`. -/
theorem linearizedPowerDirectionalLHS_eq_fderiv [Finite V]
    (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child)
    (xCurr dx : DistOPFVec net) :
    fderiv ℝ (branchPowerGap net e p hp) xCurr dx =
      linearizedPowerDirectionalLHS net e p hp xCurr dx := by
  set hp_parent : p ∈ net.phases e.parent := net.phases_mono e.adj hp
  have hP := (PProj e p hp).hasFDerivAt (x := xCurr)
  have hQ := (QProj e p hp).hasFDerivAt (x := xCurr)
  have hv := (vProj e.parent p hp_parent).hasFDerivAt (x := xCurr)
  have hl := (lDiagProj e p hp).hasFDerivAt (x := xCurr)
  have hP2 : HasFDerivAt (fun y ↦ (PProj e p hp y) ^ 2)
      ((2 * PProj e p hp xCurr) • PProj e p hp) xCurr := by
    convert hP.mul hP using 1
    · ext y; simp [sq]
    · ext w; simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hQ2 : HasFDerivAt (fun y ↦ (QProj e p hp y) ^ 2)
      ((2 * QProj e p hp xCurr) • QProj e p hp) xCurr := by
    convert hQ.mul hQ using 1
    · ext y; simp [sq]
    · ext w; simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hgap : HasFDerivAt (branchPowerGap net e p hp)
      (((2 * PProj e p hp xCurr) • PProj e p hp + (2 * QProj e p hp xCurr) • QProj e p hp) -
        (vProj e.parent p hp_parent xCurr • lDiagProj e p hp +
          lDiagProj e p hp xCurr • vProj e.parent p hp_parent)) xCurr :=
    (hP2.add hQ2).sub (hv.mul hl)
  rw [hgap.fderiv]
  simp only [linearizedPowerDirectionalLHS, add_apply, sub_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- Exact Fréchet derivative verification of `(32)` and `(41)` for `e_{ij}^{pq}`. -/
theorem linearizedCrossDirectionalLHS_eq_fderiv [Finite V]
    (e : Branch net) (p q : Fin 3) (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child)
    (xCurr dx : DistOPFVec net) :
    fderiv ℝ (branchCrossGap net e p q hp hq) xCurr dx =
      linearizedCrossDirectionalLHS net e p q hp hq xCurr dx := by
  have hlC := (lCrossProj e p q hp hq).hasFDerivAt (x := xCurr)
  have hlp := (lDiagProj e p hp).hasFDerivAt (x := xCurr)
  have hlq := (lDiagProj e q hq).hasFDerivAt (x := xCurr)
  have hlC2 : HasFDerivAt (fun y ↦ (lCrossProj e p q hp hq y) ^ 2)
      ((2 * lCrossProj e p q hp hq xCurr) • lCrossProj e p q hp hq) xCurr := by
    convert hlC.mul hlC using 1
    · ext y; simp [sq]
    · ext w; simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hgap : HasFDerivAt (branchCrossGap net e p q hp hq)
      ((2 * lCrossProj e p q hp hq xCurr) • lCrossProj e p q hp hq -
        (lDiagProj e p hp xCurr • lDiagProj e q hq +
          lDiagProj e q hq xCurr • lDiagProj e p hp)) xCurr :=
    hlC2.sub (hlp.mul hlq)
  rw [hgap.fderiv]
  simp only [linearizedCrossDirectionalLHS, sub_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- Algorithm 2 iterate update `(33)`: `x^{(k+1)} = x^{(k)} + α Δx^{(k+1)}`. -/
noncomputable def isocpNextIterate (α : ℝ) (xCurr dx : DistOPFVec net) :
    DistOPFVec net :=
  xCurr + α • dx

@[simp] lemma isocpNextIterate_apply (α : ℝ) (xCurr dx : DistOPFVec net)
    (idx : DistOPFIdx net) :
    isocpNextIterate net α xCurr dx idx = xCurr idx + α * dx idx := rfl

/-- Feasibility of step `dx = Δx^{(k+1)}` for the `(k+1)`-th ISOCP subproblem `(35)`–`(38)` with
acceleration factor `α` and directional contraction factor `γ`. -/
def IsISOCPSubproblemFeasible [Finite V] (γ α : ℝ) (xCurr dx : DistOPFVec net) : Prop :=
  isocpNextIterate net α xCurr dx ∈ socpFeasibleSet net ∧
    SatisfiesLinearizedDirectionalConstraint net γ xCurr dx

/-! ### 3. Lemma 1, Lemma 2, and Theorem 1 (Section IV-B3) -/

/-- **Lemma 1 (Section IV-B3, line 530)**: `f_{SOCP}^* ≤ f^* ≤ f_{Sys}^*`, where
`f_{SOCP}^* = inf_{x ∈ socpFeasibleSet} f(x)` is the optimal value of the relaxed SOCP,
`f^* = inf_{x ∈ nlpFeasibleSet} f(x)` is the global optimal value of the original NLP D-OPF,
and `f_{Sys}^* = f(u_{Sys})` is the substation active power of any realized physical
NLP-feasible power flow `u_{Sys} ∈ nlpFeasibleSet net`. -/
theorem isocp_lemma1_sandwich [Finite V]
    {uSys : DistOPFVec net} (huSys : uSys ∈ nlpFeasibleSet net) :
    sInf (cvrObjective net '' socpFeasibleSet net) ≤
      sInf (cvrObjective net '' nlpFeasibleSet net) ∧
      sInf (cvrObjective net '' nlpFeasibleSet net) ≤ cvrObjective net uSys := by
  have hNLP : (nlpFeasibleSet net).Nonempty := ⟨uSys, huSys⟩
  have hcont : Continuous (cvrObjective net) := (contDiff_cvrObjective net).continuous
  have hBDD_socp : BddBelow (cvrObjective net '' socpFeasibleSet net) :=
    ((isCompact_socpFeasibleSet net).image hcont).bddBelow
  have hBDD_nlp : BddBelow (cvrObjective net '' nlpFeasibleSet net) :=
    ((isCompact_nlpFeasibleSet net).image hcont).bddBelow
  exact ⟨csInf_le_csInf hBDD_socp (hNLP.image _)
      (Set.image_mono (nlpFeasibleSet_subset_socpFeasibleSet net)),
    csInf_le hBDD_nlp ⟨uSys, huSys, rfl⟩⟩

/-- **Lemma 2(a) (Section IV-B3, lines 539–541)**: two-sided squeeze convergence of
`(f_{SOCP}^{(k)})` and `(f_{Sys}^{(k)})` to `f^*` whenever `f_{SOCP}^{(k)} ≤ f^* ≤ f_{Sys}^{(k)}`
and `f_{Sys}^{(k)} - f_{SOCP}^{(k)} → 0`. -/
theorem isocp_lemma2_sandwich_convergence
    {fSOCP fSys : ℕ → ℝ} {fStar : ℝ}
    (hsandwich : ∀ k : ℕ, fSOCP k ≤ fStar ∧ fStar ≤ fSys k)
    (hdiff : Filter.Tendsto (fun k ↦ fSys k - fSOCP k) Filter.atTop (nhds 0)) :
    Filter.Tendsto fSOCP Filter.atTop (nhds fStar) ∧
      Filter.Tendsto fSys Filter.atTop (nhds fStar) := by
  have hSOCP : Filter.Tendsto fSOCP Filter.atTop (nhds fStar) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k ↦ fStar - (fSys k - fSOCP k)) (h := fun _ ↦ fStar) ?_ tendsto_const_nhds
      (fun k ↦ by linarith [(hsandwich k).2]) (fun k ↦ (hsandwich k).1)
    simpa using tendsto_const_nhds.sub hdiff
  have hSys : Filter.Tendsto fSys Filter.atTop (nhds fStar) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun _ ↦ fStar) (h := fun k ↦ fStar + (fSys k - fSOCP k)) tendsto_const_nhds ?_
      (fun k ↦ (hsandwich k).2) (fun k ↦ by linarith [(hsandwich k).1])
    simpa using tendsto_const_nhds.add hdiff
  exact ⟨hSOCP, hSys⟩

/-- **Lemma 2(b) (Section IV-B3, lines 539–541)**: if `(x^{(k)})` is a sequence of SOCP-feasible
iterates with `cvrObjective net (x^{(k)}) ≤ f^*` (as holds when `x^{(k)}` minimizes `cvrObjective`
over a superset of `nlpFeasibleSet net`, e.g., the `k`-th directional SOCP subproblem) and
`lim_{k → ∞} e(x^{(k)}) = 0`, then every cluster point of `(x^{(k)})` is globally optimal for
the NLP D-OPF and `lim_{k → ∞} f(x^{(k)}) = f^*`. -/
theorem isocp_lemma2_iterate_convergence [Finite V]
    {x : ℕ → DistOPFVec net}
    (hxSOCP : ∀ k : ℕ, x k ∈ socpFeasibleSet net)
    (hle : ∀ k : ℕ, cvrObjective net (x k) ≤ sInf (cvrObjective net '' nlpFeasibleSet net))
    (hgap : Filter.Tendsto (fun k ↦ isocpGapVec net (x k)) Filter.atTop (nhds 0)) :
    (∀ xStar ∈ Optimization.clusterSet x,
      xStar ∈ nlpFeasibleSet net ∧
        cvrObjective net xStar = sInf (cvrObjective net '' nlpFeasibleSet net)) ∧
    Filter.Tendsto (fun k ↦ cvrObjective net (x k)) Filter.atTop
      (nhds (sInf (cvrObjective net '' nlpFeasibleSet net))) := by
  set fStar := sInf (cvrObjective net '' nlpFeasibleSet net)
  have hcontObj : Continuous (cvrObjective net) := (contDiff_cvrObjective net).continuous
  have hBDD_nlp : BddBelow (cvrObjective net '' nlpFeasibleSet net) :=
    ((isCompact_nlpFeasibleSet net).image hcontObj).bddBelow
  have hcluster_opt : ∀ xStar ∈ Optimization.clusterSet x,
      xStar ∈ nlpFeasibleSet net ∧ cvrObjective net xStar = fStar := by
    intro xStar hxStar
    rcases hxStar.tendsto_subseq with ⟨φ, hφ_mono, hφ_lim⟩
    have hxStar_socp : xStar ∈ socpFeasibleSet net :=
      (isClosed_socpFeasibleSet net).isSeqClosed (fun n ↦ hxSOCP (φ n)) hφ_lim
    have hgap_sub1 : Filter.Tendsto (fun n ↦ isocpGapVec net (x (φ n))) Filter.atTop (nhds 0) :=
      hgap.comp hφ_mono.tendsto_atTop
    have hgap_sub2 : Filter.Tendsto (fun n ↦ isocpGapVec net (x (φ n))) Filter.atTop
        (nhds (isocpGapVec net xStar)) :=
      (continuous_isocpGapVec net).continuousAt.tendsto.comp hφ_lim
    have hgap_zero : isocpGapVec net xStar = 0 := tendsto_nhds_unique hgap_sub2 hgap_sub1
    have hxStar_nlp : xStar ∈ nlpFeasibleSet net :=
      (isocpGapVec_eq_zero_iff_mem_nlpFeasibleSet net hxStar_socp).mp
        (fun i ↦ congrFun hgap_zero i)
    have hge : fStar ≤ cvrObjective net xStar := csInf_le hBDD_nlp ⟨xStar, hxStar_nlp, rfl⟩
    have hobj_lim : Filter.Tendsto (fun n ↦ cvrObjective net (x (φ n))) Filter.atTop
        (nhds (cvrObjective net xStar)) :=
      hcontObj.continuousAt.tendsto.comp hφ_lim
    have hle' : cvrObjective net xStar ≤ fStar :=
      le_of_tendsto' hobj_lim fun n ↦ hle (φ n)
    exact ⟨hxStar_nlp, le_antisymm hle' hge⟩
  refine ⟨hcluster_opt, ?_⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hfreq⟩
  choose u hu_ge hu_far using hfreq
  let φ : ℕ → ℕ := Nat.rec (u 0) (fun _ prev ↦ u (prev + 1))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ n)) (hu_ge (φ n + 1))
  obtain ⟨xStar, hxStar_socp, ψ, hψ_strict, hψ_lim⟩ :=
    (isCompact_socpFeasibleSet net).tendsto_subseq fun n ↦ hxSOCP (φ n)
  have hxStar_mem : xStar ∈ Optimization.clusterSet x := by
    rw [Optimization.mem_clusterSet_iff]
    have hcomp_tendsto : Filter.Tendsto (φ ∘ ψ) Filter.atTop Filter.atTop :=
      (hφ_strict.comp hψ_strict).tendsto_atTop
    have hle_inf : Filter.map (fun n ↦ x (φ (ψ n))) Filter.atTop ≤
        nhds xStar ⊓ Filter.map x Filter.atTop :=
      le_inf hψ_lim (Filter.map_mono hcomp_tendsto)
    exact Filter.neBot_of_le hle_inf
  have hobj_eq : cvrObjective net xStar = fStar := (hcluster_opt xStar hxStar_mem).2
  have hdist_lim : Filter.Tendsto (fun n ↦ dist (cvrObjective net (x (φ (ψ n)))) fStar)
      Filter.atTop (nhds 0) := by
    have h1 := (hcontObj.continuousAt.tendsto.comp hψ_lim).dist
      (tendsto_const_nhds (x := fStar))
    simpa [hobj_eq, dist_self] using h1
  rw [Metric.tendsto_atTop] at hdist_lim
  obtain ⟨N, hN⟩ := hdist_lim ε hε
  have h1 := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1
  have h2 : ε ≤ dist (cvrObjective net (x (φ (ψ N)))) fStar := by
    cases hψN : ψ N with
    | zero => simpa [φ, hψN] using hu_far 0
    | succ m => simpa [φ, hψN] using hu_far (φ m + 1)
  linarith

/-- **Theorem 1 (Section IV-B3, lines 543–554)**: if `0 ≤ γ < 1` and the SOCP-feasible sequence
`(x^{(k)})` satisfies the geometric directional contraction `e(x^{(k+1)}) ≥ γ e(x^{(k)})` (`(39)`),
then:
1. Recursive geometric bound `(40)`: `γ^k e_i(x^{(0)}) ≤ e_i(x^{(k)}) ≤ 0` for all `k, i`;
2. `lim_{k → ∞} e(x^{(k)}) = 0` and `lim_{k → ∞} ‖e(x^{(k)})‖ = 0`;
3. `Optimization.clusterSet x` is nonempty, compact, and contained in `nlpFeasibleSet net`;
4. If `cvrObjective net (x^{(k)}) ≤ f^*`, then `lim_{k → ∞} f(x^{(k)}) = f^*`. -/
theorem isocp_theorem1_geometric_convergence [Finite V]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {x : ℕ → DistOPFVec net}
    (hxSOCP : ∀ k : ℕ, x k ∈ socpFeasibleSet net)
    (hdir : SatisfiesExactDirectionalSteps net γ x) :
    (∀ (k : ℕ) (i : ISOCPGapIdx net),
      γ ^ k * isocpGapVec net (x 0) i ≤ isocpGapVec net (x k) i ∧
        isocpGapVec net (x k) i ≤ 0) ∧
    Filter.Tendsto (fun k ↦ isocpGapVec net (x k)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ ‖isocpGapVec net (x k)‖) Filter.atTop (nhds 0) ∧
    ((Optimization.clusterSet x).Nonempty ∧
      IsCompact (Optimization.clusterSet x) ∧
      Optimization.clusterSet x ⊆ nlpFeasibleSet net) ∧
    ((∀ k : ℕ, cvrObjective net (x k) ≤ sInf (cvrObjective net '' nlpFeasibleSet net)) →
      Filter.Tendsto (fun k ↦ cvrObjective net (x k)) Filter.atTop
        (nhds (sInf (cvrObjective net '' nlpFeasibleSet net)))) := by
  have hrec : ∀ (k : ℕ) (i : ISOCPGapIdx net),
      γ ^ k * isocpGapVec net (x 0) i ≤ isocpGapVec net (x k) i ∧
        isocpGapVec net (x k) i ≤ 0 := by
    intro k
    induction k with
    | zero =>
      intro i
      simpa using isocpGapVec_nonpos_of_mem_socpFeasibleSet net (hxSOCP 0) i
    | succ k ih =>
      intro i
      refine ⟨?_, isocpGapVec_nonpos_of_mem_socpFeasibleSet net (hxSOCP (k + 1)) i⟩
      calc
        γ ^ (k + 1) * isocpGapVec net (x 0) i
            = γ * (γ ^ k * isocpGapVec net (x 0) i) := by ring
        _ ≤ γ * isocpGapVec net (x k) i := mul_le_mul_of_nonneg_left (ih i).1 hγ0
        _ ≤ isocpGapVec net (x (k + 1)) i := hdir k i
  have hgap_lim : Filter.Tendsto (fun k ↦ isocpGapVec net (x k)) Filter.atTop (nhds 0) := by
    rw [tendsto_pi_nhds]
    intro i
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k ↦ γ ^ k * isocpGapVec net (x 0) i) (h := fun _ ↦ 0) ?_ tendsto_const_nhds
      (fun k ↦ (hrec k i).1) (fun k ↦ (hrec k i).2)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const (isocpGapVec net (x 0) i)
  have hnorm_lim : Filter.Tendsto (fun k ↦ ‖isocpGapVec net (x k)‖) Filter.atTop (nhds 0) := by
    simpa using hgap_lim.norm
  have hev : ∀ᶠ k in Filter.atTop, x k ∈ socpFeasibleSet net := Filter.Eventually.of_forall hxSOCP
  have hne := Optimization.clusterSet_nonempty_of_isCompact (isCompact_socpFeasibleSet net) hev
  have hcomp := Optimization.isCompact_clusterSet_of_isCompact (isCompact_socpFeasibleSet net) hev
  have hsubset : Optimization.clusterSet x ⊆ nlpFeasibleSet net := by
    intro xStar hxStar
    rcases hxStar.tendsto_subseq with ⟨φ, hφ_mono, hφ_lim⟩
    have hxStar_socp : xStar ∈ socpFeasibleSet net :=
      (isClosed_socpFeasibleSet net).isSeqClosed (fun n ↦ hxSOCP (φ n)) hφ_lim
    have hgap_zero : isocpGapVec net xStar = 0 :=
      tendsto_nhds_unique ((continuous_isocpGapVec net).continuousAt.tendsto.comp hφ_lim)
        (hgap_lim.comp hφ_mono.tendsto_atTop)
    exact (isocpGapVec_eq_zero_iff_mem_nlpFeasibleSet net hxStar_socp).mp
      fun i ↦ congrFun hgap_zero i
  exact ⟨hrec, hgap_lim, hnorm_lim, ⟨hne, hcomp, hsubset⟩, fun hle ↦
    (isocp_lemma2_iterate_convergence net hxSOCP hle hgap_lim).2⟩

end Papers.arxiv_2103_00692
