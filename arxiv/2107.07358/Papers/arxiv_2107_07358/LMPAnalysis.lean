module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Rafail Ostrovsky, Yuval
   Rabani, Leonard J. Schulman, Rakesh Venkat, "A Refined Approximation for Euclidean k-Means",
   arXiv:2107.07358, https://arxiv.org/abs/2107.07358. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07358.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primal-Dual LMP Analysis, `[DKKR03]` Discretization, and Dual Continuity

Formalizes Sections 1.1 (`[DKKR03]` Lemma 24), 2.1 (`JV(δ)` invariants and conflict graph `H`),
2.2 (the `[ANSW20]` analysis), and 2.3 (the refined Case B analysis attaining
`ρ* = (1 + √δ*)² < 6.12903`) of Grandoni, Ostrovsky, Rabani, Schulman, and Venkat,
*A Refined Approximation for Euclidean k-Means* (`arXiv:2107.07358`), together with exact
Lipschitz continuity of Jain–Vazirani Phase 1 duals and the 3-colorability lemma for functional
graphs used in Section 2.4.

## Main definitions

* `Papers.arxiv_2107_07358.DualGrowthOutput`: invariant specification of Jain–Vazirani Phase 1.
* `Papers.arxiv_2107_07358.conflictAdj`, `distConflictAdj`, `IsMaximalIndepSetOn`: conflict
  graphs `H` (`main.tex:206`) and maximal independent sets.
* `Papers.arxiv_2107_07358.dkkrCentroids`: candidate center set of means of `m`-tuples of
  demand points (`[DKKR03]` Lemma 24, `main.tex:140`).

## Main results

* `Papers.arxiv_2107_07358.answ_lmp_bound`: `[ANSW20]` LMP analysis (Section 2.2,
  `main.tex:212-271`).
* `Papers.arxiv_2107_07358.refined_caseB`, `refined_lmp_bound`, `refined_lmp_bound_deltaStar`:
  refined averaging analysis (Section 2.3, `main.tex:273-294`) achieving `ρ* < 6.12903`.
* `Papers.arxiv_2107_07358.refined_lmp_perturbed`: `η`-perturbed LMP inequality for union
  conflict graphs between two close values `λ₁, λ₂`.
* `Papers.arxiv_2107_07358.jv_dual_lipschitz`: `|α₁(j) - α₂(j)| ≤ 2^|D| |λ₁ - λ₂|`.
* `Papers.arxiv_2107_07358.dkkr03_discretization`:
  `optKMeansCostOn D p (dkkrCentroids (D.image p) m) k ≤ (1 + 1 / m) * optKMeansCost D p k`.
* `Papers.arxiv_2107_07358.functional_graph_indep_set`: every loopless functional graph on `U`
  has an independent set of size at least `|U| / 3`.
-/

public section

namespace Papers.arxiv_2107_07358

open scoped RealInnerProductSpace

/-! ### Phase 1 Invariants and Conflict Graphs (Section 2.1) -/

section PrimalDualLMP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ιF ιD : Type*}

/-- Output invariants of the Jain–Vazirani dual-growth phase (`main.tex:203-206`) on candidate
facilities `F`, demands `D`, point embeddings `f : ιF → E`, `p : ιD → E`, and opening cost `lam`. -/
@[ext]
public structure DualGrowthOutput (F : Finset ιF) (D : Finset ιD) (f : ιF → E) (p : ιD → E)
    (lam : ℝ) where
  /-- Final dual values `α_j ≥ 0`. -/
  alpha : ιD → ℝ
  /-- Set of tentatively open facilities `O_t ⊆ F`. -/
  openF : Finset ιF
  /-- Witness facility `w(j) ∈ O_t` that froze demand `j`. -/
  witness : ιD → ιF
  /-- Tentatively-open time `t_i` of facility `i ∈ O_t`. -/
  openTime : ιF → ℝ
  /-- Tentatively open facilities belong to `F`. -/
  openF_subset : openF ⊆ F
  /-- Dual nonnegativity `α_j ≥ 0`. -/
  alpha_nonneg : ∀ j ∈ D, 0 ≤ alpha j
  /-- Dual feasibility `∑_{j ∈ D} max(0, α_j - c(j, i)) ≤ λ` for all `i ∈ F`. -/
  dual_le : ∀ i ∈ F, ∑ j ∈ D, max 0 (alpha j - sqDist (p j) (f i)) ≤ lam
  /-- Tightness `∑_{j ∈ D} max(0, α_j - c(j, i)) = λ` for all `i ∈ O_t`. -/
  tight : ∀ i ∈ openF, ∑ j ∈ D, max 0 (alpha j - sqDist (p j) (f i)) = lam
  /-- Opening time upper-bounds every contributing client: `j ∈ N(i) → α_j ≤ t_i`. -/
  openTime_ge : ∀ i ∈ openF, ∀ j ∈ D, sqDist (p j) (f i) < alpha j → alpha j ≤ openTime i
  /-- Nonnegativity of opening times. -/
  openTime_nonneg : ∀ i ∈ openF, 0 ≤ openTime i
  /-- Every client's witness is tentatively open. -/
  witness_mem : ∀ j ∈ D, witness j ∈ openF
  /-- Every client's dual covers the squared distance to its witness: `c(j, w(j)) ≤ α_j`. -/
  witness_dist : ∀ j ∈ D, sqDist (p j) (f (witness j)) ≤ alpha j
  /-- Every client froze at or after its witness opened: `t_{w(j)} ≤ α_j`. -/
  witness_time : ∀ j ∈ D, openTime (witness j) ≤ alpha j

/-- Underlying dual feasible solution `DP_{FL}(λ)` of a `DualGrowthOutput`. -/
public def DualGrowthOutput.toDual {F : Finset ιF} {D : Finset ιD} {f : ιF → E} {p : ιD → E}
    {lam : ℝ} (out : DualGrowthOutput F D f p lam) :
    FacilityLocationDual F D (fun j i => sqDist (p j) (f i)) lam where
  alpha := out.alpha
  alpha_nonneg := out.alpha_nonneg
  dual_le := out.dual_le

/-- Conflict-graph adjacency `H` of `JV(δ)` (`main.tex:206`): two distinct facilities `i, i'`
conflict iff (1) some client `j ∈ D` contributes positively to both `i` and `i'`, and
(2) `c(i, i') ≤ δ * min(t_i, t_{i'})`. -/
@[expose] public def conflictAdj {F : Finset ιF} {D : Finset ιD} {f : ιF → E} {p : ιD → E}
    {lam : ℝ} (out : DualGrowthOutput F D f p lam) (δ : ℝ) (i i' : ιF) : Prop :=
  i ≠ i' ∧
  (∃ j ∈ D, sqDist (p j) (f i) < out.alpha j ∧ sqDist (p j) (f i') < out.alpha j) ∧
  sqDist (f i) (f i') ≤ δ * min (out.openTime i) (out.openTime i')

/-- Pure-distance conflict adjacency `H_dist(δ)`: `i ≠ i'` and
`c(i, i') ≤ δ * min(t_i, t_{i'})`. -/
@[expose] public def distConflictAdj (f : ιF → E) (t : ιF → ℝ) (δ : ℝ) (i i' : ιF) : Prop :=
  i ≠ i' ∧ sqDist (f i) (f i') ≤ δ * min (t i) (t i')

/-- `IS ⊆ V` is an independent set with respect to a symmetric relation `adj`. -/
@[expose] public def IsIndepSetOn (V : Finset ιF) (adj : ιF → ιF → Prop) (IS : Finset ιF) : Prop :=
  IS ⊆ V ∧ ∀ i ∈ IS, ∀ i' ∈ IS, ¬ adj i i'

/-- `IS ⊆ V` is a dominating set with respect to `adj`: every `v ∈ V` is in `IS` or adjacent to
some element of `IS`. -/
@[expose] public def IsDominatingSetOn (V : Finset ιF) (adj : ιF → ιF → Prop)
    (IS : Finset ιF) : Prop :=
  IS ⊆ V ∧ ∀ v ∈ V, v ∈ IS ∨ ∃ i' ∈ IS, adj v i'

/-- `IS ⊆ V` is a maximal independent set of `(V, adj)` (both independent and dominating). -/
@[expose] public def IsMaximalIndepSetOn (V : Finset ιF) (adj : ιF → ιF → Prop)
    (IS : Finset ιF) : Prop :=
  IsIndepSetOn V adj IS ∧ IsDominatingSetOn V adj IS

/-! ### Case A, Case B (ANSW20 & Refined), and Case C Per-Client Inequalities -/

omit [InnerProductSpace ℝ E] in
/-- Case A (`main.tex:226-229`): when `|S| = 1`, for any `ρ ≥ 1`,
`c(j, IS) ≤ ρ * (α_j - ∑_{i ∈ S} (α_j - c(j, i)))`. -/
public theorem lmp_caseA [DecidableEq E] {IS S : Finset ιF} {f : ιF → E} {x : E} {α ρ : ℝ}
    (hSIS : S ⊆ IS) (hcard : S.card = 1) (hρ : 1 ≤ ρ) :
    sqDistToSet x (IS.image f) ≤ ρ * (α - ∑ i ∈ S, (α - sqDist x (f i))) := by
  obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hcard
  have hi₀ : i₀ ∈ IS := hSIS (Finset.mem_singleton_self i₀)
  simp only [Finset.sum_singleton, sub_sub_cancel]
  have hle : sqDistToSet x (IS.image f) ≤ sqDist x (f i₀) :=
    sqDistToSet_le x (Finset.mem_image_of_mem f hi₀)
  have hnn : 0 ≤ sqDist x (f i₀) := sqDist_nonneg _ _
  nlinarith

/-- Core Euclidean centroid lower bound for Case B (`main.tex:231-238`):
if `S` has size `s ≥ 2` and every distinct pair `i, i' ∈ S` satisfies `c(i, i') ≥ δ * α`, then
`∑_{i ∈ S} c(x, i) ≥ ((s - 1) * δ * α) / 2`. -/
public theorem lmp_caseB_centroid_lb {S : Finset ιF} {f : ιF → E} {x : E} {α δ : ℝ}
    (hcard : 2 ≤ S.card) (hsep : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → δ * α ≤ sqDist (f i) (f i')) :
    ((S.card : ℝ) - 1) * δ * α / 2 ≤ ∑ i ∈ S, sqDist x (f i) := by
  classical
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  have h1 : indexedClusterCost S f ≤ ∑ i ∈ S, sqDist x (f i) := by
    have := indexedClusterCost_le_sum_sqDist S hSne f x
    refine this.trans_eq (Finset.sum_congr rfl fun i _ => sqDist_comm (f i) x)
  rw [indexedClusterCost_eq_pairwise S hSne f] at h1
  have hdouble :
      ((S.card : ℝ) * ((S.card : ℝ) - 1)) * (δ * α) ≤
        ∑ i ∈ S, ∑ i' ∈ S, sqDist (f i) (f i') := by
    have hinner : ∀ i ∈ S, ((S.card : ℝ) - 1) * (δ * α) ≤ ∑ i' ∈ S, sqDist (f i) (f i') := by
      intro i hi
      have hsplit : ∑ i' ∈ S, sqDist (f i) (f i') =
          sqDist (f i) (f i) + ∑ i' ∈ S.erase i, sqDist (f i) (f i') :=
        (Finset.add_sum_erase S (fun i' => sqDist (f i) (f i')) hi).symm
      rw [hsplit, sqDist_self, zero_add]
      calc ((S.card : ℝ) - 1) * (δ * α)
          = ((S.erase i).card : ℝ) * (δ * α) := by
              rw [Finset.card_erase_of_mem hi, Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one]
        _ = ∑ _i' ∈ S.erase i, (δ * α) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i' ∈ S.erase i, sqDist (f i) (f i') := by
              refine Finset.sum_le_sum fun i' hi' => ?_
              have hne : i ≠ i' := (Finset.ne_of_mem_erase hi').symm
              exact hsep i hi i' (Finset.mem_of_mem_erase hi') hne
    calc ((S.card : ℝ) * ((S.card : ℝ) - 1)) * (δ * α)
        = ∑ _i ∈ S, ((S.card : ℝ) - 1) * (δ * α) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ S, ∑ i' ∈ S, sqDist (f i) (f i') := Finset.sum_le_sum hinner
  have hdiv : ((S.card : ℝ) - 1) * δ * α / 2 ≤
      (1 / (2 * (S.card : ℝ))) * ∑ i ∈ S, ∑ i' ∈ S, sqDist (f i) (f i') := by
    have hpos : (0 : ℝ) < 2 * (S.card : ℝ) := by positivity
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos]
    nlinarith
  exact hdiv.trans h1

/-- `[ANSW20]` Case B inequality (Section 2.2, `main.tex:231-251`): for `|S| ≥ 2`, `δ > 2`, and
`ρ ≥ 1 / (δ / 2 - 1)`, `c(j, IS) ≤ ρ * (α_j - ∑_{i ∈ S} (α_j - c(j, i)))`. -/
public theorem answ_caseB [DecidableEq E] {IS S : Finset ιF} {f : ιF → E} {x : E} {α δ ρ : ℝ}
    (hSIS : S ⊆ IS) (hcard : 2 ≤ S.card) (hδ : 2 < δ) (hρ : 1 / (δ / 2 - 1) ≤ ρ)
    (hα_lt : ∀ i ∈ S, sqDist x (f i) ≤ α)
    (hsep : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → δ * α ≤ sqDist (f i) (f i')) :
    sqDistToSet x (IS.image f) ≤ ρ * (α - ∑ i ∈ S, (α - sqDist x (f i))) := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i₀, hi₀⟩ := hSne
  have hα_nn : 0 ≤ α := (sqDist_nonneg x (f i₀)).trans (hα_lt i₀ hi₀)
  have hc_le_α : sqDistToSet x (IS.image f) ≤ α :=
    (sqDistToSet_le x (Finset.mem_image_of_mem f (hSIS hi₀))).trans (hα_lt i₀ hi₀)
  have hΔ : ((S.card : ℝ) - 1) * δ * α / 2 ≤ ∑ i ∈ S, sqDist x (f i) :=
    lmp_caseB_centroid_lb hcard hsep
  have hsum_eq : α - ∑ i ∈ S, (α - sqDist x (f i)) =
      (∑ i ∈ S, sqDist x (f i)) - ((S.card : ℝ) - 1) * α := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum_eq]
  have hs_ge2 : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
  have hden_pos : 0 < δ / 2 - 1 := by linarith
  have hbudget_ge : (δ / 2 - 1) * α ≤
      (∑ i ∈ S, sqDist x (f i)) - ((S.card : ℝ) - 1) * α := by
    have hprod_nn : 0 ≤ (δ / 2 - 1) * α := mul_nonneg hden_pos.le hα_nn
    have hstep : (δ / 2 - 1) * α ≤ ((S.card : ℝ) - 1) * ((δ / 2 - 1) * α) := by nlinarith
    linarith
  have hbudget_nn : 0 ≤ (∑ i ∈ S, sqDist x (f i)) - ((S.card : ℝ) - 1) * α := by
    nlinarith
  have h1 : (δ / 2 - 1) * sqDistToSet x (IS.image f) ≤
      (∑ i ∈ S, sqDist x (f i)) - ((S.card : ℝ) - 1) * α := by
    nlinarith
  have hρ_mul : 1 ≤ ρ * (δ / 2 - 1) := by
    rwa [div_le_iff₀ hden_pos] at hρ
  have hcost_nn : 0 ≤ sqDistToSet x (IS.image f) := sqDistToSet_nonneg _ _
  nlinarith

/-- **Refined Case B inequality** (Section 2.3, `main.tex:273-294`, main new lemma of
`arXiv:2107.07358`): using the averaging bound `c(j, IS) ≤ (1 / s) ∑_{i ∈ S} c(j, i) = Δ / s`,
for `|S| ≥ 2`, `δ > 2`, and `ρ ≥ (δ / 4) / (δ / 2 - 1)`,
`c(j, IS) ≤ ρ * (α_j - ∑_{i ∈ S} (α_j - c(j, i)))`. -/
public theorem refined_caseB [DecidableEq E] {IS S : Finset ιF} {f : ιF → E} {x : E} {α δ ρ : ℝ}
    (hSIS : S ⊆ IS) (hcard : 2 ≤ S.card) (hδ : 2 < δ) (hρ : (δ / 4) / (δ / 2 - 1) ≤ ρ)
    (hα_nn : 0 ≤ α)
    (hsep : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → δ * α ≤ sqDist (f i) (f i')) :
    sqDistToSet x (IS.image f) ≤ ρ * (α - ∑ i ∈ S, (α - sqDist x (f i))) := by
  set Δ := ∑ i ∈ S, sqDist x (f i)
  have hs_ge2 : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
  have hs_pos : (0 : ℝ) < (S.card : ℝ) := by linarith
  have havg : (S.card : ℝ) * sqDistToSet x (IS.image f) ≤ Δ := by
    calc (S.card : ℝ) * sqDistToSet x (IS.image f)
        = ∑ _i ∈ S, sqDistToSet x (IS.image f) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, sqDist x (f i) :=
          Finset.sum_le_sum fun i hi => sqDistToSet_le x (Finset.mem_image_of_mem f (hSIS hi))
  have hΔ : ((S.card : ℝ) - 1) * δ * α / 2 ≤ Δ := lmp_caseB_centroid_lb hcard hsep
  have hsum_eq : α - ∑ i ∈ S, (α - sqDist x (f i)) = Δ - ((S.card : ℝ) - 1) * α := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum_eq]
  have hden_pos : 0 < δ / 2 - 1 := by linarith
  have hρ_ineq : δ / 4 ≤ ρ * (δ / 2 - 1) := by
    rwa [div_le_iff₀ hden_pos] at hρ
  have hρ_gt_half : 1 / 2 < ρ := by nlinarith
  have hcoeff_nn : 0 ≤ ρ - 1 / (S.card : ℝ) := by
    have hinv : 1 / (S.card : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hs_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith
  -- Pure algebraic core (equivalent to the paper's monotonicity in Δ):
  -- `(ρ - 1/s) Δ ≥ (ρ - 1/2) Δ ≥ (ρ - 1/2) * ((s - 1) δ α / 2) ≥ ρ (s - 1) α`.
  have hkey : (ρ - 1 / (S.card : ℝ)) * Δ ≥ ρ * ((S.card : ℝ) - 1) * α := by
    have h1 : (ρ - 1 / (S.card : ℝ)) * (((S.card : ℝ) - 1) * δ * α / 2) ≤
        (ρ - 1 / (S.card : ℝ)) * Δ := mul_le_mul_of_nonneg_left hΔ hcoeff_nn
    have hinv : 1 / (S.card : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hs_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h2 : (ρ - 1 / 2) * (((S.card : ℝ) - 1) * δ * α / 2) ≤
        (ρ - 1 / (S.card : ℝ)) * (((S.card : ℝ) - 1) * δ * α / 2) := by
      have hs1_nn : 0 ≤ (S.card : ℝ) - 1 := by linarith
      have hδ_nn : 0 ≤ δ := by linarith
      have hnn : 0 ≤ ((S.card : ℝ) - 1) * δ * α / 2 := by positivity
      nlinarith
    have h3 : ρ * ((S.card : ℝ) - 1) * α ≤
        (ρ - 1 / 2) * (((S.card : ℝ) - 1) * δ * α / 2) := by
      have hs1_nn : 0 ≤ ((S.card : ℝ) - 1) * α := by nlinarith
      have hfac : ρ ≤ (ρ - 1 / 2) * (δ / 2) := by linarith
      calc ρ * ((S.card : ℝ) - 1) * α
          = ρ * (((S.card : ℝ) - 1) * α) := by ring
        _ ≤ ((ρ - 1 / 2) * (δ / 2)) * (((S.card : ℝ) - 1) * α) :=
            mul_le_mul_of_nonneg_right hfac hs1_nn
        _ = (ρ - 1 / 2) * (((S.card : ℝ) - 1) * δ * α / 2) := by ring
    linarith
  have hc_le : sqDistToSet x (IS.image f) ≤ (1 / (S.card : ℝ)) * Δ := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hs_pos]
    linarith
  linarith

/-- Strict improvement of the refined Case B factor over `[ANSW20]` for `2 < δ < 4`
(`main.tex:293`). -/
public theorem refined_caseB_improves_answ {δ : ℝ} (hδ2 : 2 < δ) (hδ4 : δ < 4) :
    (δ / 4) / (δ / 2 - 1) < 1 / (δ / 2 - 1) := by
  have hden : 0 < δ / 2 - 1 := by linarith
  rw [div_lt_div_iff₀ hden hden]
  nlinarith

omit [InnerProductSpace ℝ E] in
/-- Case C inequality (`main.tex:253-269`): when `witness i ∈ O_t` satisfies `c(x, i) ≤ α` and
`t_i ≤ α`, and either `i ∈ IS` or some `i' ∈ IS` has `c(i, i') ≤ δ * t_i`, then
`c(x, IS) ≤ (1 + √δ)² * α`. -/
public theorem lmp_caseC [DecidableEq E] {IS : Finset ιF} {f : ιF → E} {x : E} {i : ιF}
    {α t_i δ : ℝ} (hδ : 0 ≤ δ) (ht_nn : 0 ≤ t_i) (hdist : sqDist x (f i) ≤ α) (ht : t_i ≤ α)
    (hdom : i ∈ IS ∨ ∃ i' ∈ IS, sqDist (f i) (f i') ≤ δ * t_i) :
    sqDistToSet x (IS.image f) ≤ (1 + Real.sqrt δ) ^ 2 * α := by
  have hα_nn : 0 ≤ α := ht_nn.trans ht
  rcases hdom with hi | ⟨i', hi', hclose⟩
  · have hle : sqDistToSet x (IS.image f) ≤ α :=
      (sqDistToSet_le x (Finset.mem_image_of_mem f hi)).trans hdist
    have h1 : 1 ≤ (1 + Real.sqrt δ) ^ 2 := by nlinarith [Real.sqrt_nonneg δ]
    nlinarith
  · have htri : Real.sqrt (sqDist x (f i')) ≤
        Real.sqrt (sqDist x (f i)) + Real.sqrt (sqDist (f i) (f i')) :=
      sqrt_sqDist_triangle x (f i) (f i')
    have h1 : Real.sqrt (sqDist x (f i)) ≤ Real.sqrt α := Real.sqrt_le_sqrt hdist
    have h2 : Real.sqrt (sqDist (f i) (f i')) ≤ Real.sqrt δ * Real.sqrt α := by
      calc Real.sqrt (sqDist (f i) (f i'))
          ≤ Real.sqrt (δ * t_i) := Real.sqrt_le_sqrt hclose
        _ ≤ Real.sqrt (δ * α) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht hδ)
        _ = Real.sqrt δ * Real.sqrt α := Real.sqrt_mul hδ α
    have hbound : Real.sqrt (sqDist x (f i')) ≤ (1 + Real.sqrt δ) * Real.sqrt α := by
      linarith
    have hsq : sqDist x (f i') ≤ (1 + Real.sqrt δ) ^ 2 * α := by
      have hnn : 0 ≤ Real.sqrt (sqDist x (f i')) := Real.sqrt_nonneg _
      have hsq' : Real.sqrt (sqDist x (f i')) ^ 2 ≤ ((1 + Real.sqrt δ) * Real.sqrt α) ^ 2 := by
        nlinarith
      rw [Real.sq_sqrt (sqDist_nonneg _ _), mul_pow, Real.sq_sqrt hα_nn] at hsq'
      exact hsq'
    exact (sqDistToSet_le x (Finset.mem_image_of_mem f hi')).trans hsq

omit [InnerProductSpace ℝ E] in
/-- Generic LMP summation lemma combining a per-client bound with tightness of `IS ⊆ O_t` and
weak duality (`main.tex:216-223`). -/
public theorem lmp_of_per_client [DecidableEq E] {F : Finset ιF} (hF : F.Nonempty) {D : Finset ιD}
    {f : ιF → E} {p : ιD → E} {lam ρ : ℝ} (hρ : 0 ≤ ρ)
    (out : DualGrowthOutput F D f p lam) {IS : Finset ιF} (hIS : IS ⊆ out.openF)
    (hclient : ∀ j ∈ D,
      sqDistToSet (p j) (IS.image f) ≤
        ρ * (out.alpha j - ∑ i ∈ IS, max 0 (out.alpha j - sqDist (p j) (f i)))) :
    IsLMPApprox F D f p lam ρ IS := by
  rw [isLMPApprox_iff, indexedKMeansCost_eq_sum]
  have htight_sum : ∑ j ∈ D, ∑ i ∈ IS, max 0 (out.alpha j - sqDist (p j) (f i)) =
      lam * (IS.card : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ i ∈ IS, ∑ j ∈ D, max 0 (out.alpha j - sqDist (p j) (f i))
        = ∑ _i ∈ IS, lam := Finset.sum_congr rfl fun i hi => out.tight i (hIS hi)
      _ = lam * (IS.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum : ∑ j ∈ D, sqDistToSet (p j) (IS.image f) ≤
      ρ * (out.toDual.obj - lam * (IS.card : ℝ)) := by
    calc ∑ j ∈ D, sqDistToSet (p j) (IS.image f)
        ≤ ∑ j ∈ D, ρ * (out.alpha j - ∑ i ∈ IS, max 0 (out.alpha j - sqDist (p j) (f i))) :=
            Finset.sum_le_sum hclient
      _ = ρ * ((∑ j ∈ D, out.alpha j) -
            ∑ j ∈ D, ∑ i ∈ IS, max 0 (out.alpha j - sqDist (p j) (f i))) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      _ = ρ * (out.toDual.obj - lam * (IS.card : ℝ)) := by
            rw [htight_sum]
            rfl
  have hdual : out.toDual.obj ≤ optFacilityLocationLP F D (fun j i => sqDist (p j) (f i)) lam :=
    dual_le_optFacilityLocationLP hF out.toDual
  exact hsum.trans (mul_le_mul_of_nonneg_left (by linarith) hρ)

/-- **`[ANSW20]` LMP Theorem** (Section 2.2, `main.tex:212-271`): for any `δ > 2`, any maximal
independent set `IS` of the conflict graph `H` (or `H_dist`) gives an LMP `ρ`-approximation for
Euclidean Facility Location with `ρ = max (1 / (δ / 2 - 1)) ((1 + √δ)²)`. -/
public theorem answ_lmp_bound [DecidableEq E] {F : Finset ιF} (hF : F.Nonempty) {D : Finset ιD}
    {f : ιF → E} {p : ιD → E} {lam δ : ℝ} (hδ : 2 < δ)
    (out : DualGrowthOutput F D f p lam) {IS : Finset ιF}
    (hMIS : IsMaximalIndepSetOn out.openF (conflictAdj out δ) IS) :
    IsLMPApprox F D f p lam (max (1 / (δ / 2 - 1)) ((1 + Real.sqrt δ) ^ 2)) IS := by
  classical
  set ρ := max (1 / (δ / 2 - 1)) ((1 + Real.sqrt δ) ^ 2)
  have hρ_C : (1 + Real.sqrt δ) ^ 2 ≤ ρ := le_max_right _ _
  have hρ_B : 1 / (δ / 2 - 1) ≤ ρ := le_max_left _ _
  have hρ_ge1 : 1 ≤ ρ := by
    have : 1 ≤ (1 + Real.sqrt δ) ^ 2 := by nlinarith [Real.sqrt_nonneg δ]
    exact this.trans hρ_C
  apply lmp_of_per_client hF (by linarith) out hMIS.1.1
  intro j hj
  let S : Finset ιF := IS.filter (fun i => sqDist (p j) (f i) < out.alpha j)
  have hSsub : S ⊆ IS := Finset.filter_subset _ IS
  have hsum_eq : ∑ i ∈ IS, max 0 (out.alpha j - sqDist (p j) (f i)) =
      ∑ i ∈ S, (out.alpha j - sqDist (p j) (f i)) := by
    rw [← Finset.sum_subset hSsub]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hlt : sqDist (p j) (f i) < out.alpha j := (Finset.mem_filter.mp hi).2
      exact max_eq_right (by linarith)
    · intro i hi hnot
      have hge : out.alpha j ≤ sqDist (p j) (f i) := by
        by_contra hlt
        push Not at hlt
        exact hnot (Finset.mem_filter.mpr ⟨hi, hlt⟩)
      exact max_eq_left (by linarith)
  rw [hsum_eq]
  rcases Nat.lt_trichotomy S.card 1 with h0 | h1 | hge2
  · have hempty : S = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hempty, Finset.sum_empty, sub_zero]
    have hw_mem := out.witness_mem j hj
    have hdom : out.witness j ∈ IS ∨
        ∃ i' ∈ IS, sqDist (f (out.witness j)) (f i') ≤ δ * out.openTime (out.witness j) := by
      rcases hMIS.2.2 (out.witness j) hw_mem with hmem | ⟨i', hi', hadj⟩
      · exact Or.inl hmem
      · refine Or.inr ⟨i', hi', hadj.2.2.trans ?_⟩
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
    have hc := lmp_caseC (by linarith) (out.openTime_nonneg _ hw_mem)
      (out.witness_dist j hj) (out.witness_time j hj) hdom
    exact hc.trans (mul_le_mul_of_nonneg_right hρ_C (out.alpha_nonneg j hj))
  · exact lmp_caseA (Finset.filter_subset _ IS) h1 hρ_ge1
  · refine answ_caseB (Finset.filter_subset _ IS) hge2 hδ hρ_B ?_ ?_
    · intro i hi; exact (Finset.mem_filter.mp hi).2.le
    · intro i hi i' hi' hne
      have hiIS : i ∈ IS := (Finset.mem_filter.mp hi).1
      have hi'IS : i' ∈ IS := (Finset.mem_filter.mp hi').1
      have hlt1 : sqDist (p j) (f i) < out.alpha j := (Finset.mem_filter.mp hi).2
      have hlt2 : sqDist (p j) (f i') < out.alpha j := (Finset.mem_filter.mp hi').2
      have hnadj : ¬ conflictAdj out δ i i' := hMIS.1.2 i hiIS i' hi'IS
      have hgt : δ * min (out.openTime i) (out.openTime i') < sqDist (f i) (f i') := by
        by_contra hle
        push Not at hle
        exact hnadj ⟨hne, ⟨j, hj, hlt1, hlt2⟩, hle⟩
      have ht1 := out.openTime_ge i (hMIS.1.1 hiIS) j hj hlt1
      have ht2 := out.openTime_ge i' (hMIS.1.1 hi'IS) j hj hlt2
      have hmin : out.alpha j ≤ min (out.openTime i) (out.openTime i') := le_min ht1 ht2
      nlinarith

/-- **Refined LMP Theorem** (Section 2.3, `main.tex:273-294`): for any `δ > 2`, any maximal
independent set `IS` of `H` gives an LMP `ρ`-approximation for Euclidean Facility Location with
`ρ = max ((δ / 4) / (δ / 2 - 1)) ((1 + √δ)²)`. -/
public theorem refined_lmp_bound [DecidableEq E] {F : Finset ιF} (hF : F.Nonempty) {D : Finset ιD}
    {f : ιF → E} {p : ιD → E} {lam δ : ℝ} (hδ : 2 < δ)
    (out : DualGrowthOutput F D f p lam) {IS : Finset ιF}
    (hMIS : IsMaximalIndepSetOn out.openF (conflictAdj out δ) IS) :
    IsLMPApprox F D f p lam (max ((δ / 4) / (δ / 2 - 1)) ((1 + Real.sqrt δ) ^ 2)) IS := by
  classical
  set ρ := max ((δ / 4) / (δ / 2 - 1)) ((1 + Real.sqrt δ) ^ 2)
  have hρ_C : (1 + Real.sqrt δ) ^ 2 ≤ ρ := le_max_right _ _
  have hρ_B : (δ / 4) / (δ / 2 - 1) ≤ ρ := le_max_left _ _
  have hρ_ge1 : 1 ≤ ρ := by
    have : 1 ≤ (1 + Real.sqrt δ) ^ 2 := by nlinarith [Real.sqrt_nonneg δ]
    exact this.trans hρ_C
  apply lmp_of_per_client hF (by linarith) out hMIS.1.1
  intro j hj
  let S : Finset ιF := IS.filter (fun i => sqDist (p j) (f i) < out.alpha j)
  have hSsub : S ⊆ IS := Finset.filter_subset _ IS
  have hsum_eq : ∑ i ∈ IS, max 0 (out.alpha j - sqDist (p j) (f i)) =
      ∑ i ∈ S, (out.alpha j - sqDist (p j) (f i)) := by
    rw [← Finset.sum_subset hSsub]
    · refine Finset.sum_congr rfl fun i hi =>
        max_eq_right (by linarith [(Finset.mem_filter.mp hi).2])
    · intro i hi hnot
      have hge : out.alpha j ≤ sqDist (p j) (f i) := by
        by_contra hlt; push Not at hlt
        exact hnot (Finset.mem_filter.mpr ⟨hi, hlt⟩)
      exact max_eq_left (by linarith)
  rw [hsum_eq]
  rcases Nat.lt_trichotomy S.card 1 with h0 | h1 | hge2
  · have hempty : S = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hempty, Finset.sum_empty, sub_zero]
    have hw_mem := out.witness_mem j hj
    have hdom : out.witness j ∈ IS ∨
        ∃ i' ∈ IS, sqDist (f (out.witness j)) (f i') ≤ δ * out.openTime (out.witness j) := by
      rcases hMIS.2.2 (out.witness j) hw_mem with hmem | ⟨i', hi', hadj⟩
      · exact Or.inl hmem
      · refine Or.inr ⟨i', hi', hadj.2.2.trans ?_⟩
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
    have hc := lmp_caseC (by linarith) (out.openTime_nonneg _ hw_mem)
      (out.witness_dist j hj) (out.witness_time j hj) hdom
    exact hc.trans (mul_le_mul_of_nonneg_right hρ_C (out.alpha_nonneg j hj))
  · exact lmp_caseA (Finset.filter_subset _ IS) h1 hρ_ge1
  · refine refined_caseB (Finset.filter_subset _ IS) hge2 hδ hρ_B (out.alpha_nonneg j hj) ?_
    intro i hi i' hi' hne
    have hiIS : i ∈ IS := (Finset.mem_filter.mp hi).1
    have hi'IS : i' ∈ IS := (Finset.mem_filter.mp hi').1
    have hlt1 : sqDist (p j) (f i) < out.alpha j := (Finset.mem_filter.mp hi).2
    have hlt2 : sqDist (p j) (f i') < out.alpha j := (Finset.mem_filter.mp hi').2
    have hnadj : ¬ conflictAdj out δ i i' := hMIS.1.2 i hiIS i' hi'IS
    have hgt : δ * min (out.openTime i) (out.openTime i') < sqDist (f i) (f i') := by
      by_contra hle; push Not at hle
      exact hnadj ⟨hne, ⟨j, hj, hlt1, hlt2⟩, hle⟩
    have ht1 := out.openTime_ge i (hMIS.1.1 hiIS) j hj hlt1
    have ht2 := out.openTime_ge i' (hMIS.1.1 hi'IS) j hj hlt2
    have hmin : out.alpha j ≤ min (out.openTime i) (out.openTime i') := le_min ht1 ht2
    nlinarith

/-- Specialization of `refined_lmp_bound` at `δ = δ*` (`main.tex:293`): `JV(δ*)` is an LMP
`ρ*`-approximation for Euclidean Facility Location with `ρ* < 6.12903`. -/
public theorem refined_lmp_bound_deltaStar [DecidableEq E] {F : Finset ιF} (hF : F.Nonempty)
    {D : Finset ιD} {f : ιF → E} {p : ιD → E} {lam : ℝ}
    (out : DualGrowthOutput F D f p lam) {IS : Finset ιF}
    (hMIS : IsMaximalIndepSetOn out.openF (conflictAdj out deltaStar) IS) :
    IsLMPApprox F D f p lam rhoStar IS := by
  have h := refined_lmp_bound hF two_lt_deltaStar out hMIS
  have hrho : (1 + Real.sqrt deltaStar) ^ 2 = rhoStar := rfl
  rwa [refined_balance_eq, hrho, max_self] at h

/-- Perturbed refined LMP bound for a facility set `K` containing an independent core `I ⊆ K`
(with `K` dominating every client's witness under `out₂`, and every `i ∈ I` `τ`-almost-tight under
`out₂` with `α₂(j) - η ≤ T i` whenever `c(j, i) + η < α₂(j)`). Used for both exact union
interpolation and single-defect interpolation in Section 2.4. -/
public theorem refined_lmp_perturbed [DecidableEq E] {F : Finset ιF} (hF : F.Nonempty)
    {D : Finset ιD} {f : ιF → E} {p : ιD → E} {lam₂ δ η τ : ℝ}
    (hδ : deltaStar ≤ δ) (hη : 0 ≤ η)
    (out₂ : DualGrowthOutput F D f p lam₂)
    (T : ιF → ℝ) {K I : Finset ιF} (hIK : I ⊆ K)
    (hI_indep : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → δ * min (T i) (T i') < sqDist (f i) (f i'))
    (hI_time : ∀ i ∈ I, ∀ j ∈ D, sqDist (p j) (f i) + η < out₂.alpha j → out₂.alpha j - η ≤ T i)
    (hI_tight : ∀ i ∈ I, lam₂ - τ ≤ ∑ j ∈ D, max 0 (out₂.alpha j - sqDist (p j) (f i)))
    (hK_dom : ∀ j ∈ D,
      out₂.witness j ∈ K ∨
        ∃ i' ∈ K, sqDist (f (out₂.witness j)) (f i') ≤ δ * out₂.openTime (out₂.witness j)) :
    indexedKMeansCost D p (K.image f) ≤
      (1 + Real.sqrt δ) ^ 2 *
        (optFacilityLocationLP F D (fun j i => sqDist (p j) (f i)) lam₂ -
          lam₂ * (I.card : ℝ) +
          (I.card : ℝ) * τ + 2 * (D.card : ℝ) * (I.card : ℝ) * η) := by
  classical
  set ρ := (1 + Real.sqrt δ) ^ 2
  have hδ2 : 2 < δ := lt_of_lt_of_le two_lt_deltaStar hδ
  have hρ_ge_rhoStar : rhoStar ≤ ρ := by
    rw [rhoStar_eq_sq]
    have hsqrt : Real.sqrt deltaStar ≤ Real.sqrt δ := Real.sqrt_le_sqrt hδ
    have hnn : 0 ≤ 1 + Real.sqrt deltaStar := by positivity
    nlinarith
  have hρ_B : (δ / 4) / (δ / 2 - 1) ≤ ρ :=
    (refined_caseB_factor_le_rhoStar hδ).trans hρ_ge_rhoStar
  have hρ_ge1 : 1 ≤ ρ := by nlinarith [Real.sqrt_nonneg δ]
  have hclient : ∀ j ∈ D,
      sqDistToSet (p j) (K.image f) ≤
        ρ * (out₂.alpha j - ∑ i ∈ I, max 0 (out₂.alpha j - sqDist (p j) (f i)) +
          2 * (I.card : ℝ) * η) := by
    intro j hj
    let S : Finset ιF := I.filter (fun i => sqDist (p j) (f i) + η < out₂.alpha j)
    have hSsubI : S ⊆ I := Finset.filter_subset _ I
    have hSsubK : S ⊆ K := hSsubI.trans hIK
    have hsum_le : ∑ i ∈ I, max 0 (out₂.alpha j - sqDist (p j) (f i)) ≤
        (∑ i ∈ S, (out₂.alpha j - sqDist (p j) (f i))) + (I.card : ℝ) * η := by
      have hsplit : ∑ i ∈ I, max 0 (out₂.alpha j - sqDist (p j) (f i)) =
          (∑ i ∈ S, max 0 (out₂.alpha j - sqDist (p j) (f i))) +
            ∑ i ∈ I \ S, max 0 (out₂.alpha j - sqDist (p j) (f i)) :=
        (Finset.sum_sdiff hSsubI).symm.trans (add_comm _ _)
      rw [hsplit]
      have h1 : ∑ i ∈ S, max 0 (out₂.alpha j - sqDist (p j) (f i)) =
          ∑ i ∈ S, (out₂.alpha j - sqDist (p j) (f i)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hlt := (Finset.mem_filter.mp hi).2
        exact max_eq_right (by linarith)
      have h2 : ∑ i ∈ I \ S, max 0 (out₂.alpha j - sqDist (p j) (f i)) ≤ (I.card : ℝ) * η := by
        calc ∑ i ∈ I \ S, max 0 (out₂.alpha j - sqDist (p j) (f i))
            ≤ ∑ _i ∈ I \ S, η := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hmem := Finset.mem_sdiff.mp hi
                have hle : out₂.alpha j ≤ sqDist (p j) (f i) + η := by
                  by_contra hlt; push Not at hlt
                  exact hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, hlt⟩)
                exact max_le hη (by linarith)
          _ = ((I \ S).card : ℝ) * η := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (I.card : ℝ) * η := by
                have hle : ((I \ S).card : ℝ) ≤ (I.card : ℝ) := by
                  exact_mod_cast Finset.card_le_card Finset.sdiff_subset
                exact mul_le_mul_of_nonneg_right hle hη
      linarith
    rcases Nat.lt_trichotomy S.card 1 with h0 | h1 | hge2
    · have hempty : S = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hempty, Finset.sum_empty] at hsum_le
      have hc := lmp_caseC (by linarith) (out₂.openTime_nonneg _ (out₂.witness_mem j hj))
        (out₂.witness_dist j hj) (out₂.witness_time j hj) (hK_dom j hj)
      have hnn : 0 ≤ (I.card : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη
      nlinarith
    · have hA := lmp_caseA (x := p j) (f := f) (α := out₂.alpha j) hSsubK h1 hρ_ge1
      have hnn : 0 ≤ (I.card : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη
      nlinarith
    · -- Case `S.card ≥ 2`: apply `refined_caseB` to `α̃ = out₂.alpha j - η ≥ 0`!
      set αtilde := out₂.alpha j - η
      have hαtilde_nn : 0 ≤ αtilde := by
        obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hlt := (Finset.mem_filter.mp hi₀).2
        linarith [sqDist_nonneg (p j) (f i₀)]
      have hB := refined_caseB (x := p j) hSsubK hge2 hδ2 hρ_B hαtilde_nn (α := αtilde) (by
        intro i hi i' hi' hne
        have hiI := (Finset.mem_filter.mp hi).1
        have hi'I := (Finset.mem_filter.mp hi').1
        have ht1 := hI_time i hiI j hj (Finset.mem_filter.mp hi).2
        have ht2 := hI_time i' hi'I j hj (Finset.mem_filter.mp hi').2
        have hmin : αtilde ≤ min (T i) (T i') := le_min ht1 ht2
        have hgt := hI_indep i hiI i' hi'I hne
        nlinarith)
      have hshift :
          αtilde - ∑ i ∈ S, (αtilde - sqDist (p j) (f i)) =
            (out₂.alpha j - ∑ i ∈ S, (out₂.alpha j - sqDist (p j) (f i))) +
              ((S.card : ℝ) - 1) * η := by
        simp only [αtilde, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hshift] at hB
      have hScard_le : ((S.card : ℝ) - 1) * η ≤ (I.card : ℝ) * η := by
        have hle : (S.card : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast Finset.card_le_card hSsubI
        nlinarith
      nlinarith
  -- Sum `hclient` over `j ∈ D` and combine with `hI_tight` and weak duality.
  have htight_sum : (I.card : ℝ) * (lam₂ - τ) ≤
      ∑ j ∈ D, ∑ i ∈ I, max 0 (out₂.alpha j - sqDist (p j) (f i)) := by
    rw [Finset.sum_comm]
    calc (I.card : ℝ) * (lam₂ - τ)
        = ∑ _i ∈ I, (lam₂ - τ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ I, ∑ j ∈ D, max 0 (out₂.alpha j - sqDist (p j) (f i)) :=
            Finset.sum_le_sum fun i hi => hI_tight i hi
  have hdual : out₂.toDual.obj ≤ optFacilityLocationLP F D (fun j i => sqDist (p j) (f i)) lam₂ :=
    dual_le_optFacilityLocationLP hF out₂.toDual
  rw [indexedKMeansCost_eq_sum]
  calc ∑ j ∈ D, sqDistToSet (p j) (K.image f)
      ≤ ∑ j ∈ D, ρ * (out₂.alpha j - ∑ i ∈ I, max 0 (out₂.alpha j - sqDist (p j) (f i)) +
          2 * (I.card : ℝ) * η) := Finset.sum_le_sum hclient
    _ = ρ * ((∑ j ∈ D, out₂.alpha j) -
          (∑ j ∈ D, ∑ i ∈ I, max 0 (out₂.alpha j - sqDist (p j) (f i))) +
          (D.card : ℝ) * (2 * (I.card : ℝ) * η)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, nsmul_eq_mul]
    _ ≤ ρ * (optFacilityLocationLP F D (fun j i => sqDist (p j) (f i)) lam₂ -
          lam₂ * (I.card : ℝ) + (I.card : ℝ) * τ +
          2 * (D.card : ℝ) * (I.card : ℝ) * η) := by
          have hρ_nn : 0 ≤ ρ := by positivity
          apply mul_le_mul_of_nonneg_left _ hρ_nn
          change out₂.toDual.obj - _ + _ ≤ _
          linarith

/-! ### Exact Lipschitz Continuity of Phase 1 Duals -/

omit [InnerProductSpace ℝ E] in
/-- **Lipschitz Continuity of Jain–Vazirani Phase 1 Duals**:
for any two `DualGrowthOutput`s `out₁` (at `lam₁`) and `out₂` (at `lam₂`) on the same instance,
every demand `j ∈ D` satisfies `|out₁.alpha j - out₂.alpha j| ≤ 2^|D| * |lam₁ - lam₂|`. -/
public theorem jv_dual_lipschitz {F : Finset ιF} {D : Finset ιD} {f : ιF → E} {p : ιD → E}
    {lam₁ lam₂ : ℝ} (out₁ : DualGrowthOutput F D f p lam₁)
    (out₂ : DualGrowthOutput F D f p lam₂) :
    ∀ j ∈ D, |out₁.alpha j - out₂.alpha j| ≤ (2 : ℝ) ^ D.card * |lam₁ - lam₂| := by
  classical
  set Δ := |lam₁ - lam₂|
  have hΔ_nn : 0 ≤ Δ := abs_nonneg _
  -- Prove by induction on `r ≤ D.card`: there is a subset `P ⊆ D` of size `r` of the `r` smallest
  -- values of `m(j) = min(α₁ j, α₂ j)` on which `∑_{j ∈ P} |α₁ j - α₂ j| ≤ (2^r - 1) * Δ`.
  let m (j : ιD) : ℝ := min (out₁.alpha j) (out₂.alpha j)
  have hstep : ∀ (P : Finset ιD) (j₀ : ιD),
      P ⊆ D → j₀ ∈ D \ P →
      (∀ j ∈ D \ P, m j₀ ≤ m j) →
      |out₁.alpha j₀ - out₂.alpha j₀| ≤
        Δ + ∑ j ∈ P, |out₁.alpha j - out₂.alpha j| := by
    intro P j₀ hPD hj₀ hmin
    have hj₀D : j₀ ∈ D := (Finset.mem_sdiff.mp hj₀).1
    -- Symmetric helper: assuming `oA.alpha j₀ ≤ oB.alpha j₀`, bound `oB.alpha j₀ - oA.alpha j₀`.
    have hsym : ∀ {lA lB : ℝ} (oA : DualGrowthOutput F D f p lA)
        (oB : DualGrowthOutput F D f p lB),
        (∀ j ∈ D \ P, min (oA.alpha j₀) (oB.alpha j₀) ≤ min (oA.alpha j) (oB.alpha j)) →
        oA.alpha j₀ ≤ oB.alpha j₀ →
        oB.alpha j₀ - oA.alpha j₀ ≤
          |lA - lB| + ∑ j ∈ P, |oA.alpha j - oB.alpha j| := by
      intro lA lB oA oB hmin' hle
      set i := oA.witness j₀
      have hiO : i ∈ oA.openF := oA.witness_mem j₀ hj₀D
      have hiF : i ∈ F := oA.openF_subset hiO
      let N : Finset ιD := D.filter (fun j => sqDist (p j) (f i) < oA.alpha j)
      have hNsub : N ⊆ D := Finset.filter_subset _ D
      have htight : ∑ j ∈ N, (oA.alpha j - sqDist (p j) (f i)) = lA := by
        calc ∑ j ∈ N, (oA.alpha j - sqDist (p j) (f i))
            = ∑ j ∈ N, max 0 (oA.alpha j - sqDist (p j) (f i)) :=
                Finset.sum_congr rfl fun j hj =>
                  (max_eq_right (by linarith [(Finset.mem_filter.mp hj).2])).symm
          _ = ∑ j ∈ D, max 0 (oA.alpha j - sqDist (p j) (f i)) := by
                refine Finset.sum_subset hNsub fun j hj hnot => ?_
                have hge : oA.alpha j ≤ sqDist (p j) (f i) := by
                  by_contra hlt; push Not at hlt
                  exact hnot (Finset.mem_filter.mpr ⟨hj, hlt⟩)
                exact max_eq_left (by linarith)
          _ = lA := oA.tight i hiO
      have hterm_ge : ∀ j ∈ N, j ≠ j₀ →
          max 0 (oB.alpha j - sqDist (p j) (f i)) ≥
            (oA.alpha j - sqDist (p j) (f i)) -
              (if j ∈ P then |oA.alpha j - oB.alpha j| else 0) := by
        intro j hj _
        have hjD : j ∈ D := (Finset.mem_filter.mp hj).1
        have hlt : sqDist (p j) (f i) < oA.alpha j := (Finset.mem_filter.mp hj).2
        by_cases hjP : j ∈ P
        · simp only [hjP, ↓reduceIte]
          have habs : oA.alpha j - oB.alpha j ≤ |oA.alpha j - oB.alpha j| := le_abs_self _
          have hm : oB.alpha j - sqDist (p j) (f i) ≤ max 0 (oB.alpha j - sqDist (p j) (f i)) :=
            le_max_right _ _
          linarith
        · simp only [hjP, ↓reduceIte, sub_zero]
          have hj_sdiff : j ∈ D \ P := Finset.mem_sdiff.mpr ⟨hjD, hjP⟩
          have h1 : oA.alpha j ≤ oA.openTime i := oA.openTime_ge i hiO j hjD hlt
          have h2 : oA.openTime i ≤ oA.alpha j₀ := oA.witness_time j₀ hj₀D
          have h3 : min (oA.alpha j₀) (oB.alpha j₀) = oA.alpha j₀ := min_eq_left hle
          have h4 : oA.alpha j₀ ≤ min (oA.alpha j) (oB.alpha j) := h3 ▸ hmin' j hj_sdiff
          have h5 : oA.alpha j ≤ oB.alpha j := (h1.trans h2).trans (h4.trans (min_le_right _ _))
          have hm : oB.alpha j - sqDist (p j) (f i) ≤ max 0 (oB.alpha j - sqDist (p j) (f i)) :=
            le_max_right _ _
          linarith
      have hB_le : ∑ j ∈ insert j₀ N, max 0 (oB.alpha j - sqDist (p j) (f i)) ≤ lB := by
        have hsub : insert j₀ N ⊆ D := Finset.insert_subset hj₀D hNsub
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_max_left _ _).trans
          (oB.dual_le i hiF)
      have hP_sum : ∑ j ∈ N, (if j ∈ P then |oA.alpha j - oB.alpha j| else 0) ≤
          ∑ j ∈ P, |oA.alpha j - oB.alpha j| := by
        rw [Finset.sum_ite_mem]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          fun _ _ _ => abs_nonneg _
      by_cases hj₀N : j₀ ∈ N
      · have hEq : insert j₀ N = N := Finset.insert_eq_of_mem hj₀N
        rw [hEq] at hB_le
        have hj₀_term : max 0 (oB.alpha j₀ - sqDist (p j₀) (f i)) =
            (oA.alpha j₀ - sqDist (p j₀) (f i)) + (oB.alpha j₀ - oA.alpha j₀) := by
          have hlt := (Finset.mem_filter.mp hj₀N).2
          rw [max_eq_right (by linarith)]
          ring
        have hsum_ge : lA + (oB.alpha j₀ - oA.alpha j₀) - ∑ j ∈ P, |oA.alpha j - oB.alpha j| ≤
            ∑ j ∈ N, max 0 (oB.alpha j - sqDist (p j) (f i)) := by
          have hsplit1 := Finset.add_sum_erase N
            (fun j => max 0 (oB.alpha j - sqDist (p j) (f i))) hj₀N
          have hsplit2 := Finset.add_sum_erase N (fun j => oA.alpha j - sqDist (p j) (f i)) hj₀N
          have hsplit3 : ∑ j ∈ N.erase j₀, (if j ∈ P then |oA.alpha j - oB.alpha j| else 0) ≤
              ∑ j ∈ N, (if j ∈ P then |oA.alpha j - oB.alpha j| else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ => by split_ifs <;> positivity
          have herase : ∑ j ∈ N.erase j₀,
              ((oA.alpha j - sqDist (p j) (f i)) -
                (if j ∈ P then |oA.alpha j - oB.alpha j| else 0)) ≤
              ∑ j ∈ N.erase j₀, max 0 (oB.alpha j - sqDist (p j) (f i)) :=
            Finset.sum_le_sum fun j hj =>
              hterm_ge j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
          rw [Finset.sum_sub_distrib] at herase
          linarith
        have hdiff : lB - lA ≤ |lA - lB| := by
          rw [abs_sub_comm]
          exact le_abs_self _
        linarith
      · have hdist_eq : sqDist (p j₀) (f i) = oA.alpha j₀ := by
          have hle_d := oA.witness_dist j₀ hj₀D
          have hge_d : oA.alpha j₀ ≤ sqDist (p j₀) (f i) := by
            by_contra hlt; push Not at hlt
            exact hj₀N (Finset.mem_filter.mpr ⟨hj₀D, hlt⟩)
          exact le_antisymm hle_d hge_d
        rw [Finset.sum_insert hj₀N] at hB_le
        have hj₀_term : max 0 (oB.alpha j₀ - sqDist (p j₀) (f i)) = oB.alpha j₀ - oA.alpha j₀ := by
          rw [hdist_eq, max_eq_right (by linarith)]
        have hsum_N : lA - ∑ j ∈ P, |oA.alpha j - oB.alpha j| ≤
            ∑ j ∈ N, max 0 (oB.alpha j - sqDist (p j) (f i)) := by
          have hall : ∑ j ∈ N, ((oA.alpha j - sqDist (p j) (f i)) -
              (if j ∈ P then |oA.alpha j - oB.alpha j| else 0)) ≤
              ∑ j ∈ N, max 0 (oB.alpha j - sqDist (p j) (f i)) :=
            Finset.sum_le_sum fun j hj => hterm_ge j hj (fun heq => hj₀N (heq ▸ hj))
          rw [Finset.sum_sub_distrib] at hall
          linarith
        have hdiff : lB - lA ≤ |lA - lB| := by
          rw [abs_sub_comm]
          exact le_abs_self _
        linarith
    rcases le_total (out₁.alpha j₀) (out₂.alpha j₀) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      exact hsym out₁ out₂ hmin hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      have hmin2 : ∀ j ∈ D \ P,
          min (out₂.alpha j₀) (out₁.alpha j₀) ≤ min (out₂.alpha j) (out₁.alpha j) := by
        intro j hj
        rw [min_comm (out₂.alpha j₀), min_comm (out₂.alpha j)]
        exact hmin j hj
      have hres := hsym out₂ out₁ hmin2 hle
      rw [abs_sub_comm] at hres
      have heq_sum : ∑ j ∈ P, |out₂.alpha j - out₁.alpha j| =
          ∑ j ∈ P, |out₁.alpha j - out₂.alpha j| :=
        Finset.sum_congr rfl fun j _ => abs_sub_comm _ _
      rw [heq_sum] at hres
      exact hres
  -- Build a chain of subsets `P_r ⊆ D` of size `r` (`0 ≤ r ≤ D.card`) by greedily adding the
  -- minimizer of `m` in `D \ P_r`.
  have hbuild : ∀ r ≤ D.card, ∃ P : Finset ιD,
      P ⊆ D ∧ P.card = r ∧
      (∀ j ∈ P, |out₁.alpha j - out₂.alpha j| ≤ (2 : ℝ) ^ r * Δ) ∧
      ∑ j ∈ P, |out₁.alpha j - out₂.alpha j| ≤ ((2 : ℝ) ^ r - 1) * Δ := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨∅, Finset.empty_subset D, Finset.card_empty, by simp, by simp⟩
    | succ r ih =>
      intro hr
      obtain ⟨P, hPD, hPcard, hPpt, hPsum⟩ := ih (Nat.le_of_succ_le hr)
      have hne : (D \ P).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : D ⊆ P := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hsub
        omega
      obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image (D \ P) m hne
      have hj₀notP : j₀ ∉ P := (Finset.mem_sdiff.mp hj₀).2
      have hj₀bound := hstep P j₀ hPD hj₀ hmin
      have hj₀le : |out₁.alpha j₀ - out₂.alpha j₀| ≤ (2 : ℝ) ^ r * Δ := by linarith
      refine ⟨insert j₀ P, Finset.insert_subset (Finset.mem_sdiff.mp hj₀).1 hPD,
        by rw [Finset.card_insert_of_notMem hj₀notP, hPcard], ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjP
        · have hpow : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (r + 1) := by
            rw [pow_succ]
            linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) r]
          nlinarith
        · have hpow : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (r + 1) := by
            rw [pow_succ]
            linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) r]
          exact (hPpt j hjP).trans (mul_le_mul_of_nonneg_right hpow hΔ_nn)
      · rw [Finset.sum_insert hj₀notP, pow_succ]
        linarith
  obtain ⟨P, hPD, hPcard, hPpt, _⟩ := hbuild D.card le_rfl
  have hPeq : P = D := Finset.eq_of_subset_of_card_le hPD (by omega)
  rw [hPeq] at hPpt
  exact hPpt

end PrimalDualLMP

/-! ### `[DKKR03]` Lemma 24 Candidate Center Discretization (`main.tex:140`) -/

section Discretization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]

/-- Set of centers of mass of all `m`-tuples (multisets of size `m` with repetitions) of points
from `P ⊆ E` (`[DKKR03]` Lemma 24, `main.tex:140`). -/
noncomputable def dkkrCentroids (P : Finset E) (m : ℕ) : Finset E :=
  (Fintype.piFinset (fun _ : Fin m => P)).image (fun g => ((m : ℝ)⁻¹) • ∑ t : Fin m, g t)

/-- Membership characterization for `dkkrCentroids P m`. -/
public theorem mem_dkkrCentroids {P : Finset E} {m : ℕ} {y : E} :
    y ∈ dkkrCentroids P m ↔
      ∃ g : Fin m → E, (∀ t : Fin m, g t ∈ P) ∧ ((m : ℝ)⁻¹) • ∑ t : Fin m, g t = y := by
  unfold dkkrCentroids
  simp only [Finset.mem_image, Fintype.mem_piFinset]

omit [DecidableEq E] in
/-- Variance of the sample mean over all `m`-tuples from a nonempty indexed finite cluster `(C, p)`:
`∑_{g : Fin m → C} d²(mean (p ∘ g), μ_C) = (|C|^(m - 1) / m) * w_C`. -/
private theorem sum_sqDist_sampleMean_indexed {ι : Type*} (C : Finset ι) (hC : C.Nonempty)
    (p : ι → E) (m : ℕ) (hm : 1 ≤ m) :
    ∑ g ∈ Fintype.piFinset (fun _ : Fin m => C),
      sqDist (((m : ℝ)⁻¹) • ∑ t : Fin m, p (g t)) (indexedCentroid C p) =
        ((C.card : ℝ) ^ (m - 1) / (m : ℝ)) * indexedClusterCost C p := by
  classical
  set μ := indexedCentroid C p
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hcard_ne : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hC)
  have hsum_zero : ∑ j ∈ C, (p j - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    dsimp only [μ]
    rw [indexedCentroid_eq_inv_smul]
    simp only [smul_smul, mul_inv_cancel₀ hcard_ne, one_smul, sub_self]
  have hdiff : ∀ g : Fin m → ι,
      ((m : ℝ)⁻¹) • (∑ t : Fin m, p (g t)) - μ = ((m : ℝ)⁻¹) • ∑ t : Fin m, (p (g t) - μ) := by
    intro g
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
  have hsq : ∀ g : Fin m → ι,
      sqDist (((m : ℝ)⁻¹) • ∑ t : Fin m, p (g t)) μ =
        ((m : ℝ)⁻¹ ^ 2) * ∑ s : Fin m, ∑ t : Fin m, ⟪p (g s) - μ, p (g t) - μ⟫ := by
    intro g
    rw [sqDist_eq_norm_sq, hdiff g, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le),
      mul_pow, ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun s _ => inner_sum _ _ _
  calc ∑ g ∈ Fintype.piFinset (fun _ : Fin m => C),
          sqDist (((m : ℝ)⁻¹) • ∑ t : Fin m, p (g t)) μ
      = ((m : ℝ)⁻¹ ^ 2) * ∑ g ∈ Fintype.piFinset (fun _ : Fin m => C),
          ∑ s : Fin m, ∑ t : Fin m, ⟪p (g s) - μ, p (g t) - μ⟫ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun g _ => hsq g
    _ = ((m : ℝ)⁻¹ ^ 2) * ∑ s : Fin m, ∑ t : Fin m,
          ∑ g ∈ Fintype.piFinset (fun _ : Fin m => C), ⟪p (g s) - μ, p (g t) - μ⟫ := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ((m : ℝ)⁻¹ ^ 2) * ∑ s : Fin m,
          ∑ g ∈ Fintype.piFinset (fun _ : Fin m => C), ⟪p (g s) - μ, p (g s) - μ⟫ := by
          congr 1
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_eq_single s]
          · intro t _ hts
            let P := Fintype.piFinset (fun _ : Fin m => C)
            obtain ⟨x₀, hx₀⟩ := hC
            let proj (g : Fin m → ι) : Fin m → ι := Function.update g t x₀
            have hmaps : ∀ g ∈ P, proj g ∈ P := by
              intro g hg
              rw [Fintype.mem_piFinset] at hg ⊢
              intro k
              by_cases hkt : k = t
              · subst hkt; simp [proj, hx₀]
              · simp [proj, hkt, hg k]
            rw [← Finset.sum_fiberwise_of_maps_to hmaps]
            refine Finset.sum_eq_zero fun h hh => ?_
            by_cases hht : h t = x₀
            · have hfib : P.filter (fun g => proj g = h) = C.image (Function.update h t) := by
                ext g
                simp only [Finset.mem_filter, Finset.mem_image, P, Fintype.mem_piFinset]
                constructor
                · rintro ⟨hg, hproj⟩
                  refine ⟨g t, hg t, ?_⟩
                  ext k
                  by_cases hkt : k = t
                  · subst hkt; simp
                  · have := congrFun hproj k
                    simpa [proj, hkt] using this.symm
                · rintro ⟨x, hx, rfl⟩
                  refine ⟨fun k => ?_, ?_⟩
                  · by_cases hkt : k = t
                    · subst hkt; simp [hx]
                    · have hh' := Fintype.mem_piFinset.mp hh k
                      simpa [hkt] using hh'
                  · ext k
                    by_cases hkt : k = t
                    · subst hkt; simp [proj, hht]
                    · simp [proj, hkt]
              rw [hfib, Finset.sum_image]
              · have hne_st : s ≠ t := hts.symm
                have hconst : ∀ x ∈ C,
                    ⟪p (Function.update h t x s) - μ, p (Function.update h t x t) - μ⟫ =
                      ⟪p (h s) - μ, p x - μ⟫ := by
                  intro x _
                  simp [Function.update_of_ne hne_st]
                rw [Finset.sum_congr rfl hconst, ← inner_sum, hsum_zero, inner_zero_right]
              · intro x₁ _ x₂ _ heq
                simpa using congrFun heq t
            · have hemp : P.filter (fun g => proj g = h) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro g _ heq
                exact hht (by simpa [proj] using (congrFun heq t).symm)
              rw [hemp, Finset.sum_empty]
          · intro hnot; exact absurd (Finset.mem_univ s) hnot
    _ = ((m : ℝ)⁻¹ ^ 2) * ∑ _s : Fin m, ((C.card : ℝ) ^ (m - 1) * indexedClusterCost C p) := by
          congr 1
          refine Finset.sum_congr rfl fun s _ => ?_
          let P := Fintype.piFinset (fun _ : Fin m => C)
          have hmaps : ∀ g ∈ P, g s ∈ C := fun g hg => Fintype.mem_piFinset.mp hg s
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          have hfib_card : ∀ x ∈ C, (P.filter (fun g => g s = x)).card = C.card ^ (m - 1) := by
            intro x hx
            let Q := Fintype.piFinset (fun _ : {k : Fin m // k ≠ s} => C)
            have hbij : (P.filter (fun g => g s = x)).card = Q.card := by
              refine Finset.card_bij (fun g _ => fun k => g k.1) ?_ ?_ ?_
              · intro g hg
                rw [Fintype.mem_piFinset]
                intro k
                exact Fintype.mem_piFinset.mp (Finset.mem_filter.mp hg).1 k.1
              · intro g₁ hg₁ g₂ hg₂ heq
                ext k
                by_cases hks : k = s
                · subst hks
                  rw [(Finset.mem_filter.mp hg₁).2, (Finset.mem_filter.mp hg₂).2]
                · exact congrFun heq ⟨k, hks⟩
              · intro q hq
                refine ⟨fun k => if hk : k = s then x else q ⟨k, hk⟩, ?_, ?_⟩
                · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k => ?_, by simp⟩
                  by_cases hk : k = s
                  · simp [hk, hx]
                  · simp [hk, Fintype.mem_piFinset.mp hq ⟨k, hk⟩]
                · ext k
                  simp [k.2]
            rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
              Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
          calc ∑ x ∈ C, ∑ g ∈ P.filter (fun g => g s = x), ⟪p (g s) - μ, p (g s) - μ⟫
              = ∑ x ∈ C, ((C.card : ℝ) ^ (m - 1) * sqDist (p x) μ) := by
                  refine Finset.sum_congr rfl fun x hx => ?_
                  have hconst : ∀ g ∈ P.filter (fun g => g s = x),
                      ⟪p (g s) - μ, p (g s) - μ⟫ = sqDist (p x) μ := by
                    intro g hg
                    rw [(Finset.mem_filter.mp hg).2, real_inner_self_eq_norm_sq]
                    rfl
                  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
                    hfib_card x hx, Nat.cast_pow]
            _ = (C.card : ℝ) ^ (m - 1) * indexedClusterCost C p := by
                  rw [← Finset.mul_sum]; rfl
    _ = ((C.card : ℝ) ^ (m - 1) / (m : ℝ)) * indexedClusterCost C p := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm_ne]

/-- Indexed single-cluster `[DKKR03]` Lemma 24: for any nonempty finite indexed cluster `(C, p)`
with `C.image p ⊆ P` and `m ≥ 1`, there exists `muHat ∈ dkkrCentroids P m` with
`∑_{j ∈ C} d²(p j, muHat) ≤ (1 + 1 / m) * w_C`. -/
public theorem exists_dkkrCentroid_indexed {ι : Type*} {P : Finset E} {C : Finset ι} {p : ι → E}
    (hCP : ∀ j ∈ C, p j ∈ P) (hC : C.Nonempty) {m : ℕ} (hm : 1 ≤ m) :
    ∃ muHat ∈ dkkrCentroids P m,
      ∑ j ∈ C, sqDist (p j) muHat ≤ (1 + 1 / (m : ℝ)) * indexedClusterCost C p := by
  classical
  let Q := Fintype.piFinset (fun _ : Fin m => C)
  have hQne : Q.Nonempty := by
    obtain ⟨j₀, hj₀⟩ := hC
    exact ⟨fun _ => j₀, Fintype.mem_piFinset.mpr fun _ => hj₀⟩
  obtain ⟨g₀, hg₀, hmin⟩ := Finset.exists_min_image Q
    (fun g => sqDist (((m : ℝ)⁻¹) • ∑ t : Fin m, p (g t)) (indexedCentroid C p)) hQne
  set muHat := ((m : ℝ)⁻¹) • ∑ t : Fin m, p (g₀ t)
  have hQcard : (Q.card : ℝ) = (C.card : ℝ) ^ m := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
  have hcard_pos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hC)
  have hsum_ge : (Q.card : ℝ) * sqDist muHat (indexedCentroid C p) ≤
      ∑ g ∈ Q, sqDist (((m : ℝ)⁻¹) • ∑ t : Fin m, p (g t)) (indexedCentroid C p) := by
    calc (Q.card : ℝ) * sqDist muHat (indexedCentroid C p)
        = ∑ _g ∈ Q, sqDist muHat (indexedCentroid C p) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ g ∈ Q, sqDist (((m : ℝ)⁻¹) • ∑ t : Fin m, p (g t)) (indexedCentroid C p) :=
            Finset.sum_le_sum fun g hg => hmin g hg
  have hsum_eq := sum_sqDist_sampleMean_indexed C hC p m hm
  have hC_pow : (C.card : ℝ) ^ m = (C.card : ℝ) ^ (m - 1) * (C.card : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  have hdist_le : (C.card : ℝ) * sqDist muHat (indexedCentroid C p) ≤
      (1 / (m : ℝ)) * indexedClusterCost C p := by
    have hpow_pos : (0 : ℝ) < (C.card : ℝ) ^ (m - 1) := by positivity
    rw [hQcard, hC_pow] at hsum_ge
    have h1 : (C.card : ℝ) ^ (m - 1) * ((C.card : ℝ) * sqDist muHat (indexedCentroid C p)) ≤
        (C.card : ℝ) ^ (m - 1) * ((1 / (m : ℝ)) * indexedClusterCost C p) := by
      have h2 : ((C.card : ℝ) ^ (m - 1) / (m : ℝ)) * indexedClusterCost C p =
          (C.card : ℝ) ^ (m - 1) * ((1 / (m : ℝ)) * indexedClusterCost C p) := by ring
      linarith
    exact le_of_mul_le_mul_left h1 hpow_pos
  have hmem : muHat ∈ dkkrCentroids P m := by
    refine Finset.mem_image.mpr ⟨fun t => p (g₀ t), ?_, rfl⟩
    rw [Fintype.mem_piFinset]
    intro t
    exact hCP (g₀ t) (Fintype.mem_piFinset.mp hg₀ t)
  refine ⟨muHat, hmem, ?_⟩
  rw [sum_sqDist_eq_indexedClusterCost_add C hC p muHat, sqDist_comm (indexedCentroid C p) muHat]
  linarith

/-- Single-cluster `[DKKR03]` Lemma 24: for any nonempty finite cluster `C ⊆ P` and `m ≥ 1`, there
exists `muHat ∈ dkkrCentroids P m` with `∑_{j ∈ C} d²(j, muHat) ≤ (1 + 1 / m) * w_C`. -/
public theorem exists_dkkrCentroid_cluster {P C : Finset E} (hCP : C ⊆ P) (hC : C.Nonempty)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ muHat ∈ dkkrCentroids P m, ∑ j ∈ C, sqDist j muHat ≤ (1 + 1 / (m : ℝ)) * clusterCost C :=
  exists_dkkrCentroid_indexed (p := id) (fun _ hj => hCP hj) hC hm

/-- **`[DKKR03]` Lemma 24 Discretization (`main.tex:140`)**: for any indexed demand set `(D, p)`,
budget `k ≥ 1`, and `m ≥ 1`, restricting candidate centers to `dkkrCentroids (D.image p) m` loses
at most a multiplicative factor `(1 + 1 / m)` compared to unrestricted Euclidean `k`-Means over all
of `E`. -/
public theorem dkkr03_discretization {ι : Type*} (D : Finset ι) (hD : D.Nonempty) (p : ι → E)
    {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    optKMeansCostOn D p (dkkrCentroids (D.image p) m) k ≤
      (1 + 1 / (m : ℝ)) * optKMeansCost D p k := by
  classical
  set F := dkkrCentroids (D.image p) m
  have h1_pos : (0 : ℝ) < 1 + 1 / (m : ℝ) := by positivity
  rw [← div_le_iff₀' h1_pos]
  apply le_optKMeansCost D p hk
  intro S hSne hScard
  rw [div_le_iff₀' h1_pos]
  have hnear : ∀ j ∈ D, ∃ s ∈ S, sqDistToSet (p j) S = sqDist (p j) s :=
    fun j _ => exists_mem_sqDistToSet_eq (p j) hSne
  let assign (j : ι) : E := if hj : j ∈ D then (hnear j hj).choose else hSne.choose
  have hassign_mem : ∀ j ∈ D, assign j ∈ S := by
    intro j hj; simp only [assign, hj, ↓reduceDIte]; exact (hnear j hj).choose_spec.1
  have hassign_eq : ∀ j ∈ D, sqDistToSet (p j) S = sqDist (p j) (assign j) := by
    intro j hj; simp only [assign, hj, ↓reduceDIte]; exact (hnear j hj).choose_spec.2
  let cell (s : E) : Finset ι := D.filter (fun j => assign j = s)
  let S_act : Finset E := S.filter (fun s => (cell s).Nonempty)
  have hS_act_ne : S_act.Nonempty := by
    obtain ⟨j₀, hj₀⟩ := hD
    exact ⟨assign j₀, Finset.mem_filter.mpr
      ⟨hassign_mem j₀ hj₀, ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, rfl⟩⟩⟩⟩
  have hS_act_card : S_act.card ≤ k :=
    (Finset.card_le_card (Finset.filter_subset _ S)).trans hScard
  have hex_approx : ∀ s ∈ S_act, ∃ muHat ∈ F,
      ∑ j ∈ cell s, sqDist (p j) muHat ≤ (1 + 1 / (m : ℝ)) * indexedClusterCost (cell s) p := by
    intro s hs
    have hCne : (cell s).Nonempty := (Finset.mem_filter.mp hs).2
    exact exists_dkkrCentroid_indexed
      (fun j hj => Finset.mem_image_of_mem p (Finset.mem_filter.mp hj).1) hCne hm
  let rep (s : E) : E := if hs : s ∈ S_act then (hex_approx s hs).choose else s
  let T : Finset E := S_act.image rep
  have hTF : T ⊆ F := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    simp only [rep, hs, ↓reduceDIte]
    exact (hex_approx s hs).choose_spec.1
  have hTne : T.Nonempty := hS_act_ne.image rep
  have hTcard : T.card ≤ k := (Finset.card_image_le).trans hS_act_card
  refine (optKMeansCostOn_le D p hTF hTne hTcard).trans ?_
  have hmaps : ∀ j ∈ D, assign j ∈ S_act := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨hassign_mem j hj, ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩⟩
  have hcost_T : indexedKMeansCost D p T ≤
      ∑ s ∈ S_act, ∑ j ∈ cell s, sqDist (p j) (rep s) := by
    rw [indexedKMeansCost_eq_sum, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun j hj => ?_
    exact sqDistToSet_le (p j) (Finset.mem_image_of_mem rep hs)
  have hcost_S : indexedKMeansCost D p S =
      ∑ s ∈ S_act, ∑ j ∈ cell s, sqDist (p j) s := by
    rw [indexedKMeansCost_eq_sum, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j hj => ?_
    rw [hassign_eq j (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2]
  rw [hcost_S, Finset.mul_sum]
  refine hcost_T.trans (Finset.sum_le_sum fun s hs => ?_)
  have happrox : ∑ j ∈ cell s, sqDist (p j) (rep s) ≤
      (1 + 1 / (m : ℝ)) * indexedClusterCost (cell s) p := by
    simp only [rep, hs, ↓reduceDIte]
    exact (hex_approx s hs).choose_spec.2
  have hCne : (cell s).Nonempty := (Finset.mem_filter.mp hs).2
  have hopt := indexedClusterCost_le_sum_sqDist (cell s) hCne p s
  exact happrox.trans (mul_le_mul_of_nonneg_left hopt h1_pos.le)

end Discretization

/-! ### 3-Colorability of Functional Graphs (Used in Case 1 of Section 2.4) -/

section FunctionalGraph

/-- Every loopless functional graph on a finite set `U` (directed edges `u ↦ nn u` with
`nn u ≠ u`) admits an independent set `W ⊆ U` of size at least `|U| / 3`, i.e.,
`U.card ≤ 3 * W.card` and `∀ u ∈ W, nn u ∉ W`. -/
public theorem functional_graph_indep_set {α : Type*} (U : Finset α) (nn : α → α)
    (hloopless : ∀ u ∈ U, nn u ≠ u) :
    ∃ W : Finset α, W ⊆ U ∧ U.card ≤ 3 * W.card ∧ ∀ u ∈ W, nn u ∉ W := by
  classical
  -- Prove a 3-coloring `c : α → Fin 3` such that `∀ u ∈ U, nn u ∈ U → c u ≠ c (nn u)`.
  suffices hcol : ∃ c : α → Fin 3, ∀ u ∈ U, nn u ∈ U → c u ≠ c (nn u) by
    obtain ⟨c, hc⟩ := hcol
    let C (i : Fin 3) : Finset α := U.filter (fun u => c u = i)
    have hsum : (C 0).card + (C 1).card + (C 2).card = U.card := by
      have h := Finset.card_eq_sum_card_fiberwise (s := U) (t := (Finset.univ : Finset (Fin 3)))
        (f := c) (fun _ _ => Finset.mem_univ _)
      simpa [C, Fin.sum_univ_three] using h.symm
    obtain ⟨i₀, _, himax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
      (fun i => (C i).card) Finset.univ_nonempty
    refine ⟨C i₀, Finset.filter_subset _ U, ?_, ?_⟩
    · have h0 := himax 0 (Finset.mem_univ _)
      have h1 := himax 1 (Finset.mem_univ _)
      have h2 := himax 2 (Finset.mem_univ _)
      omega
    · intro u hu hnn
      have hu' := Finset.mem_filter.mp hu
      have hnn' := Finset.mem_filter.mp hnn
      exact hc u hu'.1 hnn'.1 (hu'.2.trans hnn'.2.symm)
  -- Strong induction on `U.card` using the fact that some vertex has in-degree + out-degree ≤ 2.
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    by_cases hU : U = ∅
    · exact ⟨fun _ => 0, fun u hu => absurd (hU ▸ hu) (Finset.notMem_empty u)⟩
    · have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU
      -- Count in-neighbors inside `U`: `∑ u ∈ U, (U.filter (fun v => nn v = u)).card ≤ U.card`.
      let inDeg (u : α) : ℕ := (U.filter (fun v => nn v = u)).card
      have hsum_in : ∑ u ∈ U, inDeg u ≤ U.card := by
        have hpart : ∑ u ∈ U, (U.filter (fun v => nn v = u)).card =
            (U.filter (fun v => nn v ∈ U)).card := by
          calc ∑ u ∈ U, (U.filter (fun v => nn v = u)).card
              = ∑ u ∈ U, ((U.filter (fun v => nn v ∈ U)).filter (fun v => nn v = u)).card := by
                  refine Finset.sum_congr rfl fun u hu => ?_
                  congr 1; ext v; simp only [Finset.mem_filter]; constructor
                  · rintro ⟨hvU, rfl⟩; exact ⟨⟨hvU, hu⟩, rfl⟩
                  · rintro ⟨⟨hvU, _⟩, rfl⟩; exact ⟨hvU, rfl⟩
            _ = (U.filter (fun v => nn v ∈ U)).card :=
                  (Finset.card_eq_sum_card_fiberwise (s := U.filter (fun v => nn v ∈ U)) (t := U)
                    (f := nn) (fun v hv => (Finset.mem_filter.mp hv).2)).symm
        exact hpart.le.trans (Finset.card_le_card (Finset.filter_subset _ U))
      -- Therefore some `u₀ ∈ U` has `inDeg u₀ ≤ 1`!
      have hex_low : ∃ u₀ ∈ U, inDeg u₀ ≤ 1 := by
        by_contra hall
        push Not at hall
        have hge2 : 2 * U.card ≤ ∑ u ∈ U, inDeg u := by
          calc 2 * U.card = ∑ _u ∈ U, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ u ∈ U, inDeg u := Finset.sum_le_sum fun u hu => hall u hu
        have hpos : 0 < U.card := Finset.card_pos.mpr hUne
        omega
      obtain ⟨u₀, hu₀, hdeg1⟩ := hex_low
      have hcard_lt : (U.erase u₀).card < n := by
        rw [Finset.card_erase_of_mem hu₀, hn]
        have hpos : 0 < n := hn ▸ Finset.card_pos.mpr hUne
        omega
      obtain ⟨c, hc⟩ := ih (U.erase u₀).card hcard_lt (U.erase u₀)
        (fun u hu => hloopless u (Finset.mem_of_mem_erase hu)) rfl
      -- Forbidden colors for `u₀`: `c (nn u₀)` plus at most 1 in-neighbor's color!
      let forb : Finset (Fin 3) :=
        insert (c (nn u₀)) ((U.filter (fun v => nn v = u₀)).image c)
      have hforb_card : forb.card ≤ 2 := by
        calc forb.card ≤ ((U.filter (fun v => nn v = u₀)).image c).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ (U.filter (fun v => nn v = u₀)).card + 1 :=
                Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ 2 := by change inDeg u₀ + 1 ≤ 2; omega
      have hex_col : ∃ col : Fin 3, col ∉ forb := by
        by_contra hall
        push Not at hall
        have hsub : (Finset.univ : Finset (Fin 3)) ⊆ forb := fun x _ => hall x
        have h3 : 3 ≤ forb.card := by simpa using Finset.card_le_card hsub
        omega
      obtain ⟨col, hcol_not⟩ := hex_col
      refine ⟨Function.update c u₀ col, ?_⟩
      intro u hu hnn
      by_cases hu_eq : u = u₀
      · subst hu_eq
        have hne : nn u ≠ u := hloopless u hu
        rw [Function.update_self, Function.update_of_ne hne]
        intro heq
        exact hcol_not (heq ▸ Finset.mem_insert_self _ _)
      · by_cases hnn_eq : nn u = u₀
        · rw [Function.update_of_ne hu_eq, hnn_eq, Function.update_self]
          intro heq
          apply hcol_not
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, ?_, heq⟩)
          exact Finset.mem_filter.mpr ⟨hu, hnn_eq⟩
        · rw [Function.update_of_ne hu_eq, Function.update_of_ne hnn_eq]
          exact hc u (Finset.mem_erase.mpr ⟨hu_eq, hu⟩) (Finset.mem_erase.mpr ⟨hnn_eq, hnn⟩)

end FunctionalGraph

end Papers.arxiv_2107_07358
