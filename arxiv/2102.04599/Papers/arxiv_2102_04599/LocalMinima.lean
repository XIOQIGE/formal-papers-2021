/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weibo Fu, Guanyang Wang, Jun Yan, "On the
   minimax spherical designs", arXiv:2102.04599, https://arxiv.org/abs/2102.04599, DOI:
   https://doi.org/10.1002/rsa.21087. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04599.Defs
public import Mathlib.Topology.Order.LocalExtr

/-!
# Local Minima of Discrete Hypercube Energy: KKT Conditions, Second-Order Descent, and Cardinality

First-order optimality conditions (`claim: intersection`, `lem: local minimal`), a general
second-order descent criterion for saddle points, and the active-set cardinality lower bound
$|M_v| \ge 3$ (`claim:cardinality`) for local minima of `discreteEnergySq` on $(S^{p-1})^n$.

## Main declarations

- `Papers.«arxiv-2102.04599».ambientTangent`, `Papers.«arxiv-2102.04599».mem_ambientTangent_iff`:
  tangent subspace $( \mathbb{R} v )^\perp \subseteq \mathbb{R}^p$ at a unit vector $v$.
- `Papers.«arxiv-2102.04599».maxSignSet`, `Papers.«arxiv-2102.04599».halfMaxSignSet`,
  `Papers.«arxiv-2102.04599».IsHalfMaxSignSet`: active sign maximizer set $\pm M_v$ and
  antipodal-representative half-maximizer subsets $M_v$.
- `Papers.«arxiv-2102.04599».energyDerivMap`,
  `Papers.«arxiv-2102.04599».not_mem_range_energyDerivMap_of_forall_neg`,
  `Papers.«arxiv-2102.04599».exists_coeff_linearComb_parallel_of_isLocalMin`:
  directional derivative map $D$, non-intersection with $\mathbb{R}_{<0}^{|M_v|}$, and KKT
  multiplier condition $\sum_{\alpha \in M_v} c_\alpha \alpha_i V_\alpha \parallel v_i$.
- `Papers.«arxiv-2102.04599».not_isLocalMin_of_second_order_descent`: second-order descent
  criterion showing a configuration is not a local minimum of `discreteEnergySq`.
- `Papers.«arxiv-2102.04599».four_le_discreteEnergySq`,
  `Papers.«arxiv-2102.04599».not_discreteEnergySq_eq_four_fin_four_three`,
  `Papers.«arxiv-2102.04599».three_le_card_halfMaxSignSet_of_isLocalMin`: lower bound $4 \le l(v)$,
  impossibility of $l(v) = 4$ in $(S^2)^4$, and $|M_v| \ge 3$ at non-degenerate local minima.

## Source correspondence

References `journal_submission.tex` (`arXiv:2102.04599`):
- Section 2.3 (lines 517–586), Claim `\label{claim: intersection}` and Lemma
  `\label{lem: local minimal}`: `ambientTangent`, `maxSignSet`, `halfMaxSignSet`,
  `IsHalfMaxSignSet`, `energyDerivMap`, `not_mem_range_energyDerivMap_of_forall_neg`,
  `exists_coeff_linearComb_parallel_of_isLocalMin`.
- Section 2.3 (lines 785–812, 937–945), Claim `\label{claim:cardinality}` and orthogonal exclusion
  in Proposition `\label{prop: case3}`: `four_le_discreteEnergySq`,
  `not_discreteEnergySq_eq_four_fin_four_three`, `three_le_card_halfMaxSignSet_of_isLocalMin`.

## Formalization notes

None.
-/

public section

noncomputable section

open Metric
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2102_04599

/-! ### Tangent Space and Active Sign Maximizers -/

/-- Tangent space $T_v S^{p-1}$ translated to the origin, i.e. $(\mathbb{R} v)^\perp$. -/
def ambientTangent {p : ℕ} (v : UnitSphere p) : Submodule ℝ (EuclideanSpace ℝ (Fin p)) :=
  (ℝ ∙ (v : EuclideanSpace ℝ (Fin p)))ᗮ

/-- Explicit orthogonal-complement formula for `ambientTangent`. -/
theorem ambientTangent_def {p : ℕ} (v : UnitSphere p) :
    ambientTangent v = (ℝ ∙ (v : EuclideanSpace ℝ (Fin p)))ᗮ :=
  (rfl)

@[simp, grind =]
theorem mem_ambientTangent_iff {p : ℕ} (v : UnitSphere p) (t : EuclideanSpace ℝ (Fin p)) :
    t ∈ ambientTangent v ↔ ⟪(v : EuclideanSpace ℝ (Fin p)), t⟫_ℝ = 0 := by
  rw [ambientTangent_def, Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- Active sign maximizer set
$\pm M_v = \{ \alpha \in \{\pm 1\}^n \mid \|V_\alpha\|^2 = l(v) \}$. -/
def maxSignSet {n p : ℕ} (v : Fin n → UnitSphere p) : Finset (SignVec n) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun α ↦ ‖signedSum v α‖ ^ 2 = discreteEnergySq v

/-- Explicit `Finset.filter` formula for `maxSignSet`. -/
theorem maxSignSet_def {n p : ℕ} (v : Fin n → UnitSphere p) :
    maxSignSet v =
      let _ := Classical.propDecidable
      Finset.univ.filter fun α ↦ ‖signedSum v α‖ ^ 2 = discreteEnergySq v :=
  (rfl)

@[simp, grind =]
theorem mem_maxSignSet_iff {n p : ℕ} (v : Fin n → UnitSphere p) (α : SignVec n) :
    α ∈ maxSignSet v ↔ ‖signedSum v α‖ ^ 2 = discreteEnergySq v := by
  classical
  simp [maxSignSet_def]

/-- `maxSignSet v` is always nonempty. -/
theorem maxSignSet_nonempty {n p : ℕ} (v : Fin n → UnitSphere p) : (maxSignSet v).Nonempty := by
  obtain ⟨α, hα⟩ := exists_norm_signedSum_sq_eq_discreteEnergySq v
  exact ⟨α, (mem_maxSignSet_iff v α).mpr hα⟩

/-- Sign-flip invariance of membership in `maxSignSet v`. -/
@[grind =]
theorem neg_mem_maxSignSet_iff {n p : ℕ} (v : Fin n → UnitSphere p) (α : SignVec n) :
    -α ∈ maxSignSet v ↔ α ∈ maxSignSet v := by
  simp [mem_maxSignSet_iff]

/-- Canonical half-maximizer set choosing elements of `maxSignSet v` with first entry `1`. -/
def halfMaxSignSet {n p : ℕ} (hn : 1 ≤ n) (v : Fin n → UnitSphere p) : Finset (SignVec n) :=
  let _ := Classical.propDecidable
  (maxSignSet v).filter fun α ↦ α.1 ⟨0, hn⟩ = 1

/-- Explicit `Finset.filter` formula for `halfMaxSignSet`. -/
theorem halfMaxSignSet_def {n p : ℕ} (hn : 1 ≤ n) (v : Fin n → UnitSphere p) :
    halfMaxSignSet hn v =
      let _ := Classical.propDecidable
      (maxSignSet v).filter fun α ↦ α.1 ⟨0, hn⟩ = 1 :=
  (rfl)

@[simp, grind =]
theorem mem_halfMaxSignSet_iff {n p : ℕ} (hn : 1 ≤ n) (v : Fin n → UnitSphere p)
    (α : SignVec n) :
    α ∈ halfMaxSignSet hn v ↔ α ∈ maxSignSet v ∧ α.1 ⟨0, hn⟩ = 1 := by
  classical
  simp [halfMaxSignSet_def]

/-- Every element of `halfMaxSignSet hn v` belongs to `maxSignSet v`. -/
theorem halfMaxSignSet_subset {n p : ℕ} (hn : 1 ≤ n) (v : Fin n → UnitSphere p) :
    halfMaxSignSet hn v ⊆ maxSignSet v := by
  intro α hα
  exact ((mem_halfMaxSignSet_iff hn v α).mp hα).1

/-- No negation of an element of `halfMaxSignSet hn v` lies in `halfMaxSignSet hn v`. -/
theorem neg_notMem_halfMaxSignSet {n p : ℕ} (hn : 1 ≤ n) (v : Fin n → UnitSphere p)
    {α : SignVec n} (hα : α ∈ halfMaxSignSet hn v) :
    -α ∉ halfMaxSignSet hn v := by
  rw [mem_halfMaxSignSet_iff] at hα ⊢
  intro hneg
  have h1 : α.1 ⟨0, hn⟩ = 1 := hα.2
  have h2 : (-α).1 ⟨0, hn⟩ = 1 := hneg.2
  rw [coe_neg_signVec, h1] at h2
  norm_num at h2

/-- Every active maximizer or its negation belongs to `halfMaxSignSet hn v`. -/
theorem mem_maxSignSet_iff_mem_or_neg_mem_halfMaxSignSet {n p : ℕ} (hn : 1 ≤ n)
    (v : Fin n → UnitSphere p) (α : SignVec n) :
    α ∈ maxSignSet v ↔ α ∈ halfMaxSignSet hn v ∨ -α ∈ halfMaxSignSet hn v := by
  constructor
  · intro hα
    rcases α.2 ⟨0, hn⟩ with h1 | h1
    · exact Or.inl ((mem_halfMaxSignSet_iff hn v α).mpr ⟨hα, h1⟩)
    · refine Or.inr ((mem_halfMaxSignSet_iff hn v (-α)).mpr ⟨?_, ?_⟩)
      · rwa [neg_mem_maxSignSet_iff]
      · simp [h1]
  · rintro (h | h)
    · exact ((mem_halfMaxSignSet_iff hn v α).mp h).1
    · exact (neg_mem_maxSignSet_iff v α).mp ((mem_halfMaxSignSet_iff hn v (-α)).mp h).1

/-- `halfMaxSignSet hn v` is nonempty. -/
theorem halfMaxSignSet_nonempty {n p : ℕ} (hn : 1 ≤ n) (v : Fin n → UnitSphere p) :
    (halfMaxSignSet hn v).Nonempty := by
  obtain ⟨α, hα⟩ := maxSignSet_nonempty v
  rcases (mem_maxSignSet_iff_mem_or_neg_mem_halfMaxSignSet hn v α).mp hα with h | h
  · exact ⟨α, h⟩
  · exact ⟨-α, h⟩

/-- Predicate expressing that `M` is an antipodal-representative half-maximizer set $M_v$ for
`v`: $M \subseteq \pm M_v$, $\pm M_v = M \cup (-M)$, and $M \cap (-M) = \emptyset$. -/
def IsHalfMaxSignSet {n p : ℕ} (v : Fin n → UnitSphere p) (M : Finset (SignVec n)) : Prop :=
  (∀ α ∈ M, α ∈ maxSignSet v) ∧
    (∀ α ∈ maxSignSet v, α ∈ M ∨ -α ∈ M) ∧
    (∀ α ∈ M, -α ∉ M)

/-- Explicit characterization of `IsHalfMaxSignSet`. -/
theorem isHalfMaxSignSet_def {n p : ℕ} (v : Fin n → UnitSphere p) (M : Finset (SignVec n)) :
    IsHalfMaxSignSet v M ↔
      (∀ α ∈ M, α ∈ maxSignSet v) ∧
        (∀ α ∈ maxSignSet v, α ∈ M ∨ -α ∈ M) ∧
        (∀ α ∈ M, -α ∉ M) :=
  Iff.rfl

/-- `halfMaxSignSet hn v` satisfies `IsHalfMaxSignSet v`. -/
theorem isHalfMaxSignSet_halfMaxSignSet {n p : ℕ} (hn : 1 ≤ n) (v : Fin n → UnitSphere p) :
    IsHalfMaxSignSet v (halfMaxSignSet hn v) :=
  ⟨fun _ hα ↦ halfMaxSignSet_subset hn v hα,
    fun α hα ↦ (mem_maxSignSet_iff_mem_or_neg_mem_halfMaxSignSet hn v α).mp hα,
    fun _ hα ↦ neg_notMem_halfMaxSignSet hn v hα⟩

/-- Any half-maximizer set `M` is nonempty. -/
theorem isHalfMaxSignSet_nonempty {n p : ℕ} {v : Fin n → UnitSphere p} {M : Finset (SignVec n)}
    (hM : IsHalfMaxSignSet v M) :
    M.Nonempty := by
  obtain ⟨α, hα⟩ := maxSignSet_nonempty v
  rcases hM.2.1 α hα with h | h
  · exact ⟨α, h⟩
  · exact ⟨-α, h⟩

/-- Permutation invariance of `IsLocalMin` on `discreteEnergySq`. -/
theorem isLocalMin_discreteEnergySq_comp_perm {n p : ℕ} {v : Fin n → UnitSphere p}
    (hv : IsLocalMin (discreteEnergySq (n := n) (p := p)) v) (σ : Equiv.Perm (Fin n)) :
    IsLocalMin (discreteEnergySq (n := n) (p := p)) (v ∘ σ) := by
  let f : (Fin n → UnitSphere p) → (Fin n → UnitSphere p) := fun w ↦ w ∘ σ.symm
  have hf_cont : Continuous f := continuous_pi fun i ↦ continuous_apply (σ.symm i)
  have hf_eq : f (v ∘ σ) = v := by ext i : 1; simp [f]
  have hcomp : discreteEnergySq (n := n) (p := p) ∘ f = discreteEnergySq := by
    ext w; exact discreteEnergySq_comp_perm w σ.symm
  have hv' : IsLocalMin (discreteEnergySq (n := n) (p := p)) (f (v ∘ σ)) := by
    rwa [hf_eq]
  have hloc : IsLocalMin (discreteEnergySq (n := n) (p := p) ∘ f) (v ∘ σ) :=
    hv'.comp_continuous hf_cont.continuousAt
  simpa only [hcomp, discreteEnergySq_comp_perm] using hloc

/-- Sign-flip invariance of `IsLocalMin` on `discreteEnergySq`. -/
theorem isLocalMin_discreteEnergySq_signFlip {n p : ℕ} {v : Fin n → UnitSphere p}
    (hv : IsLocalMin (discreteEnergySq (n := n) (p := p)) v) (δ : SignVec n) :
    IsLocalMin (discreteEnergySq (n := n) (p := p)) (signFlip δ v) := by
  have hf_cont : Continuous (signFlip (n := n) (p := p) δ) := by
    refine continuous_pi fun i ↦ continuous_induced_rng.mpr ?_
    have hsmul : Continuous (fun w : Fin n → UnitSphere p ↦
        δ.1 i • (w i : EuclideanSpace ℝ (Fin p))) :=
      (continuous_subtype_val.comp (continuous_apply i)).const_smul (δ.1 i)
    simpa only [Function.comp_def, coe_signFlip_apply] using hsmul
  have hf_eq : signFlip δ (signFlip δ v) = v := signFlip_signFlip δ v
  have hcomp : discreteEnergySq (n := n) (p := p) ∘ signFlip (n := n) (p := p) δ =
      discreteEnergySq := by
    ext w; exact discreteEnergySq_signFlip δ w
  have hv' : IsLocalMin (discreteEnergySq (n := n) (p := p)) (signFlip δ (signFlip δ v)) := by
    rwa [hf_eq]
  have hloc : IsLocalMin (discreteEnergySq (n := n) (p := p) ∘ signFlip (n := n) (p := p) δ)
      (signFlip δ v) :=
    hv'.comp_continuous hf_cont.continuousAt
  simpa only [hcomp, discreteEnergySq_signFlip] using hloc

/-! ### Directional Derivative Map and First-Order KKT Condition -/

/-- Directional derivative map
$D : \prod_{i=1}^n T_i \to \mathbb{R}^{M_v}$,
$(t_i) \mapsto (\langle V_\alpha, \sum_j \alpha_j t_j \rangle)_{\alpha \in M_v}$. -/
def energyDerivMap {n p : ℕ} (v : Fin n → UnitSphere p) (M : Finset (SignVec n)) :
    (∀ i : Fin n, ambientTangent (v i)) →ₗ[ℝ] (M → ℝ) where
  toFun t α := ⟪signedSum v α.1, ∑ j : Fin n, α.1.1 j • (t j).1⟫_ℝ
  map_add' t₁ t₂ := by
    ext α
    simp only [Pi.add_apply, Submodule.coe_add, smul_add, Finset.sum_add_distrib, inner_add_right]
  map_smul' c t := by
    ext α
    simp only [Pi.smul_apply, SetLike.val_smul, RingHom.id_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun j _ ↦ smul_comm (α.1.1 j) c (t j).1, ← Finset.smul_sum,
      inner_smul_right]

@[simp]
theorem energyDerivMap_apply {n p : ℕ} (v : Fin n → UnitSphere p) (M : Finset (SignVec n))
    (t : ∀ i : Fin n, ambientTangent (v i)) (α : M) :
    energyDerivMap v M t α = ⟪signedSum v α.1, ∑ j : Fin n, α.1.1 j • (t j).1⟫_ℝ :=
  (rfl)

private lemma norm_add_tangent_ge_one {p : ℕ} {v : UnitSphere p} {t : EuclideanSpace ℝ (Fin p)}
    (ht : t ∈ ambientTangent v) :
    1 ≤ ‖(v : EuclideanSpace ℝ (Fin p)) + t‖ := by
  have hinner : ⟪(v : EuclideanSpace ℝ (Fin p)), t⟫_ℝ = 0 :=
    (mem_ambientTangent_iff v t).mp ht
  have hsq : 1 ≤ ‖(v : EuclideanSpace ℝ (Fin p)) + t‖ ^ 2 := by
    rw [norm_add_sq_real, norm_eq_of_mem_sphere v, hinner]
    nlinarith [sq_nonneg ‖t‖]
  exact (one_le_sq_iff_one_le_abs _).mp hsq |>.trans_eq (abs_of_nonneg (norm_nonneg _))

private lemma norm_add_tangent_sq_eq {p : ℕ} {v : UnitSphere p} {t : EuclideanSpace ℝ (Fin p)}
    (ht : t ∈ ambientTangent v) :
    ‖(v : EuclideanSpace ℝ (Fin p)) + t‖ ^ 2 = 1 + ‖t‖ ^ 2 := by
  have hinner : ⟪(v : EuclideanSpace ℝ (Fin p)), t⟫_ℝ = 0 :=
    (mem_ambientTangent_iff v t).mp ht
  rw [norm_add_sq_real, norm_eq_of_mem_sphere v, hinner]
  ring

private def retractSphere {p : ℕ} (v : UnitSphere p) (t : ambientTangent v) (ε : ℝ) :
    UnitSphere p :=
  let u : EuclideanSpace ℝ (Fin p) := (v : EuclideanSpace ℝ (Fin p)) + ε • t.1
  ⟨‖u‖⁻¹ • u, by
    have hu_ge : 1 ≤ ‖u‖ := norm_add_tangent_ge_one (Submodule.smul_mem _ ε t.2)
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg u),
      inv_mul_cancel₀ (by linarith)]⟩

private lemma retractSphere_val {p : ℕ} (v : UnitSphere p) (t : ambientTangent v) (ε : ℝ) :
    (retractSphere v t ε : EuclideanSpace ℝ (Fin p)) =
      ‖(v : EuclideanSpace ℝ (Fin p)) + ε • t.1‖⁻¹ •
        ((v : EuclideanSpace ℝ (Fin p)) + ε • t.1) :=
  rfl

private lemma sphere_retract_error_le {p : ℕ} (v : UnitSphere p) (t : ambientTangent v)
    (ε : ℝ) (hε : 0 ≤ ε) :
    ‖(retractSphere v t ε : EuclideanSpace ℝ (Fin p)) -
        ((v : EuclideanSpace ℝ (Fin p)) + ε • t.1)‖ ≤
      ε ^ 2 * ‖t.1‖ ^ 2 := by
  let u : EuclideanSpace ℝ (Fin p) := (v : EuclideanSpace ℝ (Fin p)) + ε • t.1
  have hu_ge : 1 ≤ ‖u‖ := norm_add_tangent_ge_one (Submodule.smul_mem _ ε t.2)
  have hu_sq : ‖u‖ ^ 2 = 1 + ε ^ 2 * ‖t.1‖ ^ 2 := by
    have h := norm_add_tangent_sq_eq (Submodule.smul_mem _ ε t.2)
    simpa [u, norm_smul, Real.norm_of_nonneg hε, mul_pow] using h
  have hsub : (retractSphere v t ε : EuclideanSpace ℝ (Fin p)) - u = (‖u‖⁻¹ - 1) • u := by
    rw [retractSphere_val]
    change ‖u‖⁻¹ • u - u = (‖u‖⁻¹ - 1) • u
    rw [sub_smul, one_smul]
  rw [hsub, norm_smul, Real.norm_eq_abs]
  have hinv_le : ‖u‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu_ge
  rw [abs_of_nonpos (sub_nonpos.mpr hinv_le), neg_sub, sub_mul, one_mul,
    inv_mul_cancel₀ (by linarith)]
  have hle_sq : ‖u‖ - 1 ≤ ‖u‖ ^ 2 - 1 := by
    nlinarith
  linarith [hu_sq]

private lemma dist_retractSphere_le {p : ℕ} (v : UnitSphere p) (t : ambientTangent v)
    {ε : ℝ} (hε : 0 ≤ ε) :
    dist (retractSphere v t ε) v ≤ ε * ‖t.1‖ + ε ^ 2 * ‖t.1‖ ^ 2 := by
  rw [Subtype.dist_eq, dist_eq_norm]
  have h1 := sphere_retract_error_le v t ε hε
  have hsplit : (retractSphere v t ε : EuclideanSpace ℝ (Fin p)) - v.1 =
      ((retractSphere v t ε : EuclideanSpace ℝ (Fin p)) - (v.1 + ε • t.1)) + ε • t.1 := by
    abel
  rw [hsplit]
  calc
    ‖((retractSphere v t ε : EuclideanSpace ℝ (Fin p)) - (v.1 + ε • t.1)) + ε • t.1‖
      ≤ ‖(retractSphere v t ε : EuclideanSpace ℝ (Fin p)) - (v.1 + ε • t.1)‖ +
          ‖ε • t.1‖ := norm_add_le _ _
    _ ≤ ε ^ 2 * ‖t.1‖ ^ 2 + ε * ‖t.1‖ := by
        rw [norm_smul, Real.norm_of_nonneg hε]; exact add_le_add h1 le_rfl
    _ = ε * ‖t.1‖ + ε ^ 2 * ‖t.1‖ ^ 2 := add_comm _ _

private lemma tendsto_retractSphere {n p : ℕ} (v : Fin n → UnitSphere p)
    (t : ∀ i : Fin n, ambientTangent (v i)) {B_t : ℝ} (hB_pos : 0 < B_t)
    (hti_le : ∀ i : Fin n, ‖(t i).1‖ ≤ B_t) :
    Filter.Tendsto (fun ε : ℝ ↦ fun i ↦ retractSphere (v i) (t i) (max ε 0)) (𝓝 0) (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hpos : 0 < min (δ / (4 * B_t)) (min 1 (B_t⁻¹)) :=
    lt_min (by positivity) (lt_min zero_lt_one (inv_pos.mpr hB_pos))
  rw [Metric.eventually_nhds_iff]
  refine ⟨min (δ / (4 * B_t)) (min 1 (B_t⁻¹)), hpos, fun ε hε ↦ ?_⟩
  set e := max ε 0
  have he_nonneg : 0 ≤ e := le_max_right _ _
  have he_lt : e < min (δ / (4 * B_t)) (min 1 (B_t⁻¹)) := by
    rw [Real.dist_eq, sub_zero, abs_lt] at hε
    exact max_lt hε.2 hpos
  have he_d : e < δ / (4 * B_t) := lt_of_lt_of_le he_lt (min_le_left _ _)
  have he_B : e ≤ B_t⁻¹ := (le_of_lt he_lt).trans ((min_le_right _ _).trans (min_le_right _ _))
  have heB1 : e * B_t ≤ 1 := by
    have := mul_le_mul_of_nonneg_right he_B hB_pos.le
    rwa [inv_mul_cancel₀ hB_pos.ne'] at this
  have heB_lt : e * B_t < δ / 4 := by
    calc
      e * B_t < (δ / (4 * B_t)) * B_t := mul_lt_mul_of_pos_right he_d hB_pos
      _ = δ / 4 := by field_simp [hB_pos.ne']
  rw [dist_pi_lt_iff hδ]
  intro i
  have h1 := dist_retractSphere_le (v i) (t i) he_nonneg
  have hti : e * ‖(t i).1‖ ≤ e * B_t := mul_le_mul_of_nonneg_left (hti_le i) he_nonneg
  have hti2 : e ^ 2 * ‖(t i).1‖ ^ 2 ≤ (e * B_t) * (e * B_t) := by
    have hsq : ‖(t i).1‖ ^ 2 ≤ B_t ^ 2 := by
      have := hti_le i
      nlinarith [norm_nonneg (t i).1]
    calc
      e ^ 2 * ‖(t i).1‖ ^ 2 ≤ e ^ 2 * B_t ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg e)
      _ = (e * B_t) * (e * B_t) := by ring
  calc
    dist (retractSphere (v i) (t i) e) (v i)
      ≤ e * ‖(t i).1‖ + e ^ 2 * ‖(t i).1‖ ^ 2 := h1
    _ ≤ e * B_t + (e * B_t) * (e * B_t) := add_le_add hti hti2
    _ ≤ 2 * (e * B_t) := by nlinarith [mul_nonneg he_nonneg hB_pos.le]
    _ < δ := by linarith

private lemma norm_signedSum_le_natCast {n p : ℕ} (v : Fin n → UnitSphere p) (α : SignVec n) :
    ‖signedSum v α‖ ≤ n := by
  rw [signedSum_def]
  calc
    ‖∑ i : Fin n, α.1 i • (v i : EuclideanSpace ℝ (Fin p))‖ ≤
        ∑ i : Fin n, ‖α.1 i • (v i : EuclideanSpace ℝ (Fin p))‖ :=
      norm_sum_le _ _
    _ = ∑ _i : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_signVec, norm_eq_of_mem_sphere (v i), mul_one]
    _ = n := by simp

private lemma signedSum_retract_close {n p : ℕ} (v : Fin n → UnitSphere p)
    (t : ∀ i : Fin n, ambientTangent (v i)) (ht : ∀ i, ‖(t i).1‖ ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ i, dist (retractSphere (v i) (t i) ε) (v i) ≤ ε + ε ^ 2) ∧
    (∀ α : SignVec n,
      ‖signedSum (fun i ↦ retractSphere (v i) (t i) ε) α -
        (signedSum v α + ε • ∑ j : Fin n, α.1 j • (t j).1)‖ ≤
        n * ε ^ 2) := by
  have herr : ∀ i : Fin n,
      ‖(retractSphere (v i) (t i) ε : EuclideanSpace ℝ (Fin p)) -
          ((v i : EuclideanSpace ℝ (Fin p)) + ε • (t i).1)‖ ≤
        ε ^ 2 := fun i ↦ by
    have h1 := sphere_retract_error_le (v i) (t i) ε hε
    have ht_sq : ‖(t i).1‖ ^ 2 ≤ 1 := by
      have := sq_le_sq' (by linarith [norm_nonneg (t i).1, ht i]) (ht i)
      simpa using this
    exact h1.trans (mul_le_of_le_one_right (sq_nonneg ε) ht_sq)
  refine ⟨fun i ↦ ?_, fun α ↦ ?_⟩
  · have h1 := dist_retractSphere_le (v i) (t i) hε
    have ht_sq : ‖(t i).1‖ ^ 2 ≤ 1 := by
      have := sq_le_sq' (by linarith [norm_nonneg (t i).1, ht i]) (ht i)
      simpa using this
    have h2 : ε * ‖(t i).1‖ ≤ ε := mul_le_of_le_one_right hε (ht i)
    have h3 : ε ^ 2 * ‖(t i).1‖ ^ 2 ≤ ε ^ 2 := mul_le_of_le_one_right (sq_nonneg ε) ht_sq
    linarith
  · have hsum_eq : signedSum (fun i ↦ retractSphere (v i) (t i) ε) α -
        (signedSum v α + ε • ∑ j : Fin n, α.1 j • (t j).1) =
        ∑ i : Fin n, α.1 i • ((retractSphere (v i) (t i) ε : EuclideanSpace ℝ (Fin p)) -
          ((v i : EuclideanSpace ℝ (Fin p)) + ε • (t i).1)) := by
      simp only [signedSum_def, Finset.smul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_sub, smul_add, smul_comm (α.1 i) ε (t i).1]
    rw [hsum_eq]
    calc
      ‖∑ i : Fin n, α.1 i • ((retractSphere (v i) (t i) ε : EuclideanSpace ℝ (Fin p)) -
          ((v i : EuclideanSpace ℝ (Fin p)) + ε • (t i).1))‖
        ≤ ∑ i : Fin n, ‖α.1 i • ((retractSphere (v i) (t i) ε : EuclideanSpace ℝ (Fin p)) -
            ((v i : EuclideanSpace ℝ (Fin p)) + ε • (t i).1))‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, ε ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_signVec, one_mul]; exact herr i
      _ = n * ε ^ 2 := by simp

/-- Claim `claim: intersection`: at a local minimum `v` of `discreteEnergySq`, no vector in the
range of `energyDerivMap v M` has all coordinates strictly negative. -/
theorem not_mem_range_energyDerivMap_of_forall_neg {n p : ℕ} (hn : 1 ≤ n)
    {v : Fin n → UnitSphere p} (hv : IsLocalMin (discreteEnergySq (n := n) (p := p)) v)
    {M : Finset (SignVec n)} (hM : IsHalfMaxSignSet v M) {y : M → ℝ}
    (hy : ∀ α : M, y α < 0) :
    y ∉ LinearMap.range (energyDerivMap v M) := by
  intro ⟨t₀, ht₀⟩
  have hy' : ∀ α : M, energyDerivMap v M t₀ α < 0 := fun α ↦ by rw [ht₀]; exact hy α
  let S : ℝ := ∑ i : Fin n, ‖(t₀ i).1‖
  have hS_pos : 0 < S + 1 := by
    have : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  let t : ∀ i : Fin n, ambientTangent (v i) := fun i ↦ (S + 1)⁻¹ • t₀ i
  have ht_norm : ∀ i : Fin n, ‖(t i).1‖ ≤ 1 := fun i ↦ by
    change ‖(S + 1)⁻¹ • (t₀ i).1‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le)]
    have hi : ‖(t₀ i).1‖ ≤ S :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (t₀ j).1) (Finset.mem_univ i)
    rw [inv_mul_le_one₀ hS_pos]
    linarith
  have ht_neg : ∀ α : M, energyDerivMap v M t α < 0 := fun α ↦ by
    have hmap : t = (S + 1)⁻¹ • t₀ := rfl
    rw [hmap, map_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hS_pos) (hy' α)
  obtain ⟨r, hr_mem, hr_max⟩ :=
    Finset.exists_max_image Finset.univ (fun α : M ↦ energyDerivMap v M t α)
      (Finset.univ_nonempty_iff.mpr (isHalfMaxSignSet_nonempty hM).coe_sort)
  have hr_neg : energyDerivMap v M t r < 0 := ht_neg r
  set r₀ : ℝ := energyDerivMap v M t r
  let nonMax : Finset (SignVec n) := Finset.univ.filter fun α ↦ α ∉ maxSignSet v
  have hgap : ∃ Δ > 0, ∀ α ∈ nonMax, ‖signedSum v α‖ ^ 2 ≤ discreteEnergySq v - Δ := by
    by_cases hne : nonMax.Nonempty
    · obtain ⟨β, hβ_mem, hβ_max⟩ :=
        Finset.exists_max_image nonMax (fun α ↦ ‖signedSum v α‖ ^ 2) hne
      have hβ_lt : ‖signedSum v β‖ ^ 2 < discreteEnergySq v := by
        have hnot : β ∉ maxSignSet v := (Finset.mem_filter.mp hβ_mem).2
        rw [mem_maxSignSet_iff] at hnot
        exact lt_of_le_of_ne (norm_signedSum_sq_le_discreteEnergySq v β) hnot
      refine ⟨discreteEnergySq v - ‖signedSum v β‖ ^ 2, sub_pos.mpr hβ_lt, fun α hα ↦ ?_⟩
      linarith [hβ_max α hα]
    · exact ⟨1, zero_lt_one, fun α hα ↦ absurd ⟨α, hα⟩ hne⟩
  obtain ⟨Δ, hΔ_pos, hΔ⟩ := hgap
  let vtilde : ℝ → Fin n → UnitSphere p := fun e i ↦ retractSphere (v i) (t i) e
  have htend : Filter.Tendsto (fun ε : ℝ ↦ vtilde (max ε 0)) (𝓝 0) (𝓝 v) :=
    tendsto_retractSphere v t zero_lt_one ht_norm
  have hev : ∀ᶠ ε in 𝓝 0, discreteEnergySq v ≤ discreteEnergySq (vtilde (max ε 0)) :=
    htend.eventually hv
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hev
  let C : ℝ := 6 * (n : ℝ) ^ 2 + 1
  have hC_pos : 0 < C := by positivity
  let ε : ℝ := min (min (δ₀ / 2) 1) (min (-r₀ / C) (Δ / (8 * (n : ℝ) * (2 * (n : ℝ) + 1))))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hε_pos : 0 < ε := by
    refine lt_min (lt_min (by positivity) zero_lt_one) (lt_min ?_ ?_)
    · exact div_pos (neg_pos.mpr hr_neg) hC_pos
    · positivity
  have hε_le_δ : ε < δ₀ := lt_of_le_of_lt (min_le_left _ _)
    (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos))
  have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_r : ε ≤ -r₀ / C := (min_le_right _ _).trans (min_le_left _ _)
  have hε_Δ : ε ≤ Δ / (8 * (n : ℝ) * (2 * (n : ℝ) + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hle_min : discreteEnergySq v ≤ discreteEnergySq (vtilde ε) := by
    have hdist : dist ε 0 < δ₀ := by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_le_δ
    simpa [max_eq_left hε_pos.le] using hδ₀ hdist
  have hlt_all : ∀ α : SignVec n, ‖signedSum (vtilde ε) α‖ ^ 2 < discreteEnergySq v := by
    have hclose := (signedSum_retract_close v t ht_norm hε_pos.le).2
    have hmax_lt : ∀ α ∈ M, ‖signedSum (vtilde ε) α‖ ^ 2 < discreteEnergySq v := by
      intro α hα
      set T := ∑ j : Fin n, α.1 j • (t j).1
      set V := signedSum v α
      have hT_le : ‖T‖ ≤ n := by
        calc
          ‖T‖ ≤ ∑ j : Fin n, ‖α.1 j • (t j).1‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
              rw [norm_smul, Real.norm_eq_abs, abs_signVec, one_mul]; exact ht_norm j
          _ = n := by simp
      have hV_le : ‖V‖ ≤ n := norm_signedSum_le_natCast v α
      have hV_sq : ‖V‖ ^ 2 = discreteEnergySq v := (mem_maxSignSet_iff v α).mp (hM.1 α hα)
      have hinner_le : ⟪V, T⟫_ℝ ≤ r₀ := by
        simpa [T, V, r₀] using hr_max ⟨α, hα⟩ (Finset.mem_univ _)
      have hlin_sq : ‖V + ε • T‖ ^ 2 ≤ discreteEnergySq v + 2 * r₀ * ε + n ^ 2 * ε ^ 2 := by
        rw [norm_add_sq_real, hV_sq, norm_smul, Real.norm_of_nonneg hε_pos.le]
        have h1 : 2 * ⟪V, ε • T⟫_ℝ ≤ 2 * r₀ * ε := by
          rw [inner_smul_right]; nlinarith
        have h2 : (ε * ‖T‖) ^ 2 ≤ (n : ℝ) ^ 2 * ε ^ 2 := by
          calc
            (ε * ‖T‖) ^ 2 = ε ^ 2 * ‖T‖ ^ 2 := by ring
            _ ≤ ε ^ 2 * (n : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg T) hT_le 2) (sq_nonneg ε)
            _ = (n : ℝ) ^ 2 * ε ^ 2 := by ring
        linarith
      have hVT_le : ‖V + ε • T‖ ≤ 2 * (n : ℝ) := by
        calc
          ‖V + ε • T‖ ≤ ‖V‖ + ‖ε • T‖ := norm_add_le _ _
          _ = ‖V‖ + ε * ‖T‖ := by rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
          _ ≤ n + 1 * n := add_le_add hV_le (mul_le_mul hε_le1 hT_le (norm_nonneg T) zero_le_one)
          _ = 2 * (n : ℝ) := by ring
      have htri : ‖signedSum (vtilde ε) α‖ ≤ ‖V + ε • T‖ + n * ε ^ 2 := by
        have h := norm_add_le (signedSum (vtilde ε) α - (V + ε • T)) (V + ε • T)
        rw [sub_add_cancel] at h
        linarith [hclose α]
      have hsq : ‖signedSum (vtilde ε) α‖ ^ 2 ≤
          ‖V + ε • T‖ ^ 2 + 2 * (2 * (n : ℝ)) * (n * ε ^ 2) + (n * ε ^ 2) ^ 2 := by
        have h0 : ‖signedSum (vtilde ε) α‖ ^ 2 ≤ (‖V + ε • T‖ + n * ε ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h1 : 2 * ‖V + ε • T‖ * (n * ε ^ 2) ≤ 2 * (2 * (n : ℝ)) * (n * ε ^ 2) := by gcongr
        linarith [show (‖V + ε • T‖ + (n : ℝ) * ε ^ 2) ^ 2 =
          ‖V + ε • T‖ ^ 2 + 2 * ‖V + ε • T‖ * ((n : ℝ) * ε ^ 2) + ((n : ℝ) * ε ^ 2) ^ 2
          by ring]
      have hC_bound : n ^ 2 * ε ^ 2 + 2 * (2 * (n : ℝ)) * (n * ε ^ 2) + (n * ε ^ 2) ^ 2 ≤
          C * ε ^ 2 := by
        have hε2 : ε ^ 2 ≤ 1 := by nlinarith [hε_pos, hε_le1]
        have hε4 : ε ^ 4 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε, hε2]
        have h3 : ((n : ℝ) * ε ^ 2) ^ 2 ≤ (n : ℝ) ^ 2 * ε ^ 2 := by
          calc
            ((n : ℝ) * ε ^ 2) ^ 2 = (n : ℝ) ^ 2 * ε ^ 4 := by ring
            _ ≤ (n : ℝ) ^ 2 * ε ^ 2 := mul_le_mul_of_nonneg_left hε4 (sq_nonneg _)
        have h2 : 2 * (2 * (n : ℝ)) * (n * ε ^ 2) = 4 * (n : ℝ) ^ 2 * ε ^ 2 := by ring
        have hC_eq : C * ε ^ 2 = 6 * (n : ℝ) ^ 2 * ε ^ 2 + ε ^ 2 := by dsimp only [C]; ring
        have hε_sq0 : 0 ≤ ε ^ 2 := sq_nonneg ε
        linarith
      have hCr : C * ε ≤ -r₀ := by
        rw [mul_comm]
        exact (le_div_iff₀ hC_pos).mp hε_r
      have hCr2 : C * ε ^ 2 ≤ -r₀ * ε := by
        calc
          C * ε ^ 2 = (C * ε) * ε := by ring
          _ ≤ (-r₀) * ε := mul_le_mul_of_nonneg_right hCr hε_pos.le
      have hrε : r₀ * ε < 0 := mul_neg_of_neg_of_pos hr_neg hε_pos
      linarith
    intro α
    by_cases hα : α ∈ maxSignSet v
    · rcases hM.2.1 α hα with h | h
      · exact hmax_lt α h
      · simpa [norm_signedSum_neg] using hmax_lt (-α) h
    · have hα_non : α ∈ nonMax := Finset.mem_filter.mpr ⟨Finset.mem_univ α, hα⟩
      have hV_le : ‖signedSum v α‖ ≤ n := norm_signedSum_le_natCast v α
      have hdiff_le : ‖signedSum (vtilde ε) α‖ - ‖signedSum v α‖ ≤
          (n : ℝ) * (ε + ε ^ 2) := by
        have hsum_diff : signedSum (vtilde ε) α - signedSum v α =
            ∑ i : Fin n, α.1 i • ((vtilde ε i : EuclideanSpace ℝ (Fin p)) - (v i).1) := by
          simp only [signedSum_def, ← Finset.sum_sub_distrib, smul_sub]
        have hnorm_diff : ‖signedSum (vtilde ε) α - signedSum v α‖ ≤
            (n : ℝ) * (ε + ε ^ 2) := by
          rw [hsum_diff]
          calc
            ‖∑ i : Fin n, α.1 i •
                ((vtilde ε i : EuclideanSpace ℝ (Fin p)) - (v i).1)‖
              ≤ ∑ i : Fin n, ‖α.1 i •
                  ((vtilde ε i : EuclideanSpace ℝ (Fin p)) - (v i).1)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _i : Fin n, (ε + ε ^ 2) := Finset.sum_le_sum fun i _ ↦ by
                rw [norm_smul, Real.norm_eq_abs, abs_signVec, one_mul]
                simpa [vtilde, Subtype.dist_eq, dist_eq_norm] using
                  (signedSum_retract_close v t ht_norm hε_pos.le).1 i
            _ = (n : ℝ) * (ε + ε ^ 2) := by simp; ring
        linarith [norm_sub_norm_le (signedSum (vtilde ε) α) (signedSum v α)]
      have hε_sq : ε ^ 2 ≤ ε := by nlinarith [hε_pos, hε_le1]
      have hε_bound : (n : ℝ) * (ε + ε ^ 2) ≤ 2 * (n : ℝ) * ε := by
        calc
          (n : ℝ) * (ε + ε ^ 2) ≤ (n : ℝ) * (ε + ε) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl hε_sq) (Nat.cast_nonneg n)
          _ = 2 * (n : ℝ) * ε := by ring
      have htri : ‖signedSum (vtilde ε) α‖ ≤ ‖signedSum v α‖ + 2 * (n : ℝ) * ε := by
        linarith
      have hsq : ‖signedSum (vtilde ε) α‖ ^ 2 ≤
          ‖signedSum v α‖ ^ 2 + 4 * (n : ℝ) * (2 * (n : ℝ) + 1) * ε := by
        have h0 : ‖signedSum (vtilde ε) α‖ ^ 2 ≤
            (‖signedSum v α‖ + 2 * (n : ℝ) * ε) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h4 : 4 * (n : ℝ) * ‖signedSum v α‖ * ε ≤ 4 * (n : ℝ) ^ 2 * ε := by
          have hmul : 4 * (n : ℝ) * ‖signedSum v α‖ ≤ 4 * (n : ℝ) ^ 2 := by
            nlinarith [hV_le]
          exact mul_le_mul_of_nonneg_right hmul hε_pos.le
        have h4b : (2 * (n : ℝ) * ε) ^ 2 ≤ 4 * (n : ℝ) ^ 2 * ε := by
          calc
            (2 * (n : ℝ) * ε) ^ 2 = 4 * (n : ℝ) ^ 2 * ε ^ 2 := by ring
            _ ≤ 4 * (n : ℝ) ^ 2 * ε := mul_le_mul_of_nonneg_left hε_sq (by positivity)
        have h4c : 4 * (n : ℝ) ^ 2 * ε + 4 * (n : ℝ) ^ 2 * ε ≤
            4 * (n : ℝ) * (2 * (n : ℝ) + 1) * ε := by
          have : 0 ≤ 4 * (n : ℝ) * ε := by positivity
          linarith
        linarith [show (‖signedSum v α‖ + 2 * (n : ℝ) * ε) ^ 2 =
          ‖signedSum v α‖ ^ 2 + 4 * (n : ℝ) * ‖signedSum v α‖ * ε + (2 * (n : ℝ) * ε) ^ 2
          by ring]
      have hΔ_bound : 8 * (n : ℝ) * (2 * (n : ℝ) + 1) * ε ≤ Δ := by
        rw [mul_comm]
        exact (le_div_iff₀ (by positivity)).mp hε_Δ
      have hlt_sq : 4 * (n : ℝ) * (2 * (n : ℝ) + 1) * ε < Δ := by linarith
      have hnon : ‖signedSum v α‖ ^ 2 ≤ discreteEnergySq v - Δ := hΔ α hα_non
      linarith
  obtain ⟨α₀, hα₀⟩ := exists_norm_signedSum_sq_eq_discreteEnergySq (vtilde ε)
  linarith [hlt_all α₀]

/-- Lemma `lem: local minimal`: at a local minimum `v` of `discreteEnergySq`, there exists a
nonzero multiplier vector `c : M → ℝ` such that $\sum_{\alpha \in M} c_\alpha \alpha_i V_\alpha$
is a scalar multiple of $v_i$ for every $i$. -/
theorem exists_coeff_linearComb_parallel_of_isLocalMin {n p : ℕ} (hn : 1 ≤ n)
    {v : Fin n → UnitSphere p} (hv : IsLocalMin (discreteEnergySq (n := n) (p := p)) v)
    {M : Finset (SignVec n)} (hM : IsHalfMaxSignSet v M) :
    ∃ c : M → ℝ, c ≠ 0 ∧
      ∀ i : Fin n, ∃ μ : ℝ,
        ∑ α : M, (c α * α.1.1 i) • signedSum v α.1 = μ • (v i : EuclideanSpace ℝ (Fin p)) := by
  have hM_ne : M.Nonempty := isHalfMaxSignSet_nonempty hM
  have : Nonempty M := hM_ne.coe_sort
  let y₀ : M → ℝ := fun _ ↦ -1
  have hy₀ : y₀ ∉ LinearMap.range (energyDerivMap v M) :=
    not_mem_range_energyDerivMap_of_forall_neg hn hv hM fun _ ↦ by norm_num [y₀]
  have hlt : LinearMap.range (energyDerivMap v M) < ⊤ :=
    lt_top_iff_ne_top.mpr fun htop ↦ hy₀ (htop ▸ Submodule.mem_top)
  obtain ⟨φ, hφ_ne, hφ_le⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  let c : M → ℝ := fun α ↦ φ (Pi.single α 1)
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hφ_ne
    refine LinearMap.ext fun y' ↦ ?_
    have hy_sum : y' = ∑ α : M, y' α • Pi.single α (1 : ℝ) := by
      ext β; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy_sum]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun α _ ↦ by
      have : c α = 0 := congrFun hc0 α
      simp [c, this]
  refine ⟨c, hc_ne, fun i ↦ ?_⟩
  have horth : ∑ α : M, (c α * α.1.1 i) • signedSum v α.1 ∈ (ambientTangent (v i))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    classical
    let t : ∀ j : Fin n, ambientTangent (v j) := fun j ↦ if hji : j = i then hji ▸ ⟨w, hw⟩ else 0
    have hDt : energyDerivMap v M t ∈ LinearMap.range (energyDerivMap v M) := ⟨t, rfl⟩
    have hker : φ (energyDerivMap v M t) = 0 := LinearMap.mem_ker.mp (hφ_le hDt)
    have hφ_eval : ∀ y : M → ℝ, φ y = ∑ α : M, c α * y α := fun y ↦ by
      have hy_sum : y = ∑ α : M, y α • Pi.single α (1 : ℝ) := by
        ext β; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy_sum]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, mul_comm, c]
    have hsum_t : ∀ α : M, (∑ j : Fin n, α.1.1 j • (t j).1) = α.1.1 i • w := fun α ↦ by
      rw [Finset.sum_eq_single i]
      · simp [t]
      · intro j _ hji; simp [t, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h0 : ∑ α : M, c α * (α.1.1 i * ⟪signedSum v α.1, w⟫_ℝ) = 0 := by
      simpa only [hφ_eval, energyDerivMap_apply, hsum_t, inner_smul_right] using hker
    rw [inner_sum]
    simp_rw [inner_smul_right, mul_assoc, real_inner_comm _ w]
    exact h0
  rw [ambientTangent_def, Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at horth
  obtain ⟨μ, hμ⟩ := horth
  exact ⟨μ, hμ.symm⟩

/-! ### Second-Order Descent Criterion and Active-Set Cardinality Lower Bound -/

private lemma inv_sqrt_one_add_bounds {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    1 - a / 2 ≤ (Real.sqrt (1 + a))⁻¹ ∧ (Real.sqrt (1 + a))⁻¹ ≤ 1 - a / 2 + a ^ 2 ∧
      (Real.sqrt (1 + a))⁻¹ ≤ 1 := by
  have hs_pos : 0 < Real.sqrt (1 + a) := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : Real.sqrt (1 + a) ^ 2 = 1 + a := Real.sq_sqrt (by linarith)
  have hlow_sq : (Real.sqrt (1 + a) * (1 - a / 2)) ^ 2 ≤ 1 := by
    rw [mul_pow, hs_sq]
    nlinarith [sq_nonneg a]
  have hlow_prod : Real.sqrt (1 + a) * (1 - a / 2) ≤ 1 := by
    have hnonneg : 0 ≤ Real.sqrt (1 + a) * (1 - a / 2) := mul_nonneg hs_pos.le (by linarith)
    nlinarith [hlow_sq]
  have hlow : 1 - a / 2 ≤ (Real.sqrt (1 + a))⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hs_pos]
    linarith [hlow_prod]
  have hhigh_sq : 1 ≤ (Real.sqrt (1 + a) * (1 - a / 2 + a ^ 2)) ^ 2 := by
    rw [mul_pow, hs_sq]
    nlinarith [sq_nonneg a, sq_nonneg (a ^ 2)]
  have hhigh_prod : 1 ≤ Real.sqrt (1 + a) * (1 - a / 2 + a ^ 2) := by
    have hnonneg : 0 ≤ Real.sqrt (1 + a) * (1 - a / 2 + a ^ 2) :=
      mul_nonneg hs_pos.le (by nlinarith [sq_nonneg a])
    nlinarith [hhigh_sq]
  have hhigh : (Real.sqrt (1 + a))⁻¹ ≤ 1 - a / 2 + a ^ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hs_pos]
    linarith [hhigh_prod]
  have hle1 : (Real.sqrt (1 + a))⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]
    right
    rw [Real.one_le_sqrt]
    linarith
  exact ⟨hlow, hhigh, hle1⟩

private lemma second_order_retract_error {p : ℕ} (v : UnitSphere p) (t : ambientTangent v)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hεt : ε ^ 2 * ‖t.1‖ ^ 2 ≤ 1) :
    let s : ℝ := ‖t.1‖ ^ 2
    ‖(retractSphere v t ε : EuclideanSpace ℝ (Fin p)) -
        ((v : EuclideanSpace ℝ (Fin p)) + ε • t.1 -
          (ε ^ 2 / 2 * s) • (v : EuclideanSpace ℝ (Fin p)))‖ ≤
      (s ^ 2 + s * ‖t.1‖) * ε ^ 3 := by
  intro s
  let u : EuclideanSpace ℝ (Fin p) := (v : EuclideanSpace ℝ (Fin p)) + ε • t.1
  have hu_sq : ‖u‖ ^ 2 = 1 + ε ^ 2 * s := by
    have h := norm_add_tangent_sq_eq (Submodule.smul_mem _ ε t.2)
    simpa [u, s, norm_smul, Real.norm_of_nonneg hε0, mul_pow] using h
  have hu_eq : ‖u‖ = Real.sqrt (1 + ε ^ 2 * s) := by
    rw [← hu_sq, Real.sqrt_sq (norm_nonneg u)]
  set a : ℝ := ε ^ 2 * s
  have ha0 : 0 ≤ a := mul_nonneg (sq_nonneg ε) (sq_nonneg _)
  obtain ⟨hlow, hhigh, hle1⟩ := inv_sqrt_one_add_bounds ha0 hεt
  rw [← hu_eq] at hlow hhigh hle1
  have hsplit : (retractSphere v t ε : EuclideanSpace ℝ (Fin p)) -
      ((v : EuclideanSpace ℝ (Fin p)) + ε • t.1 -
        (ε ^ 2 / 2 * s) • (v : EuclideanSpace ℝ (Fin p))) =
      (‖u‖⁻¹ - (1 - a / 2)) • (v : EuclideanSpace ℝ (Fin p)) +
        (ε * (‖u‖⁻¹ - 1)) • t.1 := by
    rw [retractSphere_val]
    change ‖u‖⁻¹ • u - ((v : EuclideanSpace ℝ (Fin p)) + ε • t.1 -
      (ε ^ 2 / 2 * s) • (v : EuclideanSpace ℝ (Fin p))) = _
    dsimp only [u, a]
    module
  rw [hsplit]
  have hc1 : |‖u‖⁻¹ - (1 - a / 2)| ≤ a ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hc2 : |ε * (‖u‖⁻¹ - 1)| ≤ ε * (a / 2) := by
    rw [abs_mul, abs_of_nonneg hε0]
    have habs : |‖u‖⁻¹ - 1| ≤ a / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact mul_le_mul_of_nonneg_left habs hε0
  have hε4 : ε ^ 4 ≤ ε ^ 3 := by nlinarith [pow_nonneg hε0 3]
  calc
    ‖(‖u‖⁻¹ - (1 - a / 2)) • (v : EuclideanSpace ℝ (Fin p)) + (ε * (‖u‖⁻¹ - 1)) • t.1‖
      ≤ ‖(‖u‖⁻¹ - (1 - a / 2)) • (v : EuclideanSpace ℝ (Fin p))‖ +
          ‖(ε * (‖u‖⁻¹ - 1)) • t.1‖ := norm_add_le _ _
    _ = |‖u‖⁻¹ - (1 - a / 2)| * 1 + |ε * (‖u‖⁻¹ - 1)| * ‖t.1‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_eq_of_mem_sphere v]
    _ ≤ a ^ 2 + ε * (a / 2) * ‖t.1‖ := by
        nlinarith [norm_nonneg t.1]
    _ = s ^ 2 * ε ^ 4 + (s * ‖t.1‖ / 2) * ε ^ 3 := by dsimp only [a]; ring
    _ ≤ s ^ 2 * ε ^ 3 + s * ‖t.1‖ * ε ^ 3 := by
        have h1 : s ^ 2 * ε ^ 4 ≤ s ^ 2 * ε ^ 3 := mul_le_mul_of_nonneg_left hε4 (sq_nonneg s)
        have h2 : s * ‖t.1‖ / 2 * ε ^ 3 ≤ s * ‖t.1‖ * ε ^ 3 := by
          have : 0 ≤ s * ‖t.1‖ * ε ^ 3 := by positivity
          linarith
        linarith
    _ = (s ^ 2 + s * ‖t.1‖) * ε ^ 3 := by ring

/-- General second-order descent criterion: if `M` is a half-maximizer set of `v` and tangent
vectors `t_i ∈ T_{v_i} S^{p-1}` vanish to first order and have strictly negative second-order
variation on every `α ∈ M`, then `v` is not a local minimum of `discreteEnergySq`. -/
theorem not_isLocalMin_of_second_order_descent {n p : ℕ} {v : Fin n → UnitSphere p}
    {M : Finset (SignVec n)} (hM : IsHalfMaxSignSet v M)
    (t : ∀ i : Fin n, ambientTangent (v i))
    (ht1 : ∀ α : M, ⟪signedSum v α.1, ∑ j : Fin n, α.1.1 j • (t j).1⟫_ℝ = 0)
    (ht2 : ∀ α : M,
      ‖∑ j : Fin n, α.1.1 j • (t j).1‖ ^ 2 -
        ∑ j : Fin n, α.1.1 j * ‖(t j).1‖ ^ 2 * ⟪signedSum v α.1, (v j).1⟫_ℝ < 0) :
    ¬ IsLocalMin (discreteEnergySq (n := n) (p := p)) v := by
  intro hv
  have : Nonempty M := (isHalfMaxSignSet_nonempty hM).coe_sort
  let q : M → ℝ := fun α ↦
    ‖∑ j : Fin n, α.1.1 j • (t j).1‖ ^ 2 -
      ∑ j : Fin n, α.1.1 j * ‖(t j).1‖ ^ 2 * ⟪signedSum v α.1, (v j).1⟫_ℝ
  obtain ⟨r, -, hr_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset M) q Finset.univ_nonempty
  set q₀ : ℝ := q r
  have hq₀_neg : q₀ < 0 := ht2 r
  let B_t : ℝ := (∑ i : Fin n, ‖(t i).1‖) + 1
  have hB_pos : 0 < B_t := by
    have : 0 ≤ ∑ i : Fin n, ‖(t i).1‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hti_le : ∀ i : Fin n, ‖(t i).1‖ ≤ B_t := fun i ↦ by
    have hi : ‖(t i).1‖ ≤ ∑ j : Fin n, ‖(t j).1‖ :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (t j).1) (Finset.mem_univ i)
    linarith
  let nonMax : Finset (SignVec n) := Finset.univ.filter fun α ↦ α ∉ maxSignSet v
  have hgap : ∃ Δ > 0, ∀ α ∈ nonMax, ‖signedSum v α‖ ^ 2 ≤ discreteEnergySq v - Δ := by
    by_cases hne : nonMax.Nonempty
    · obtain ⟨β, hβ_mem, hβ_max⟩ :=
        Finset.exists_max_image nonMax (fun α ↦ ‖signedSum v α‖ ^ 2) hne
      have hβ_lt : ‖signedSum v β‖ ^ 2 < discreteEnergySq v := by
        have hnot : β ∉ maxSignSet v := (Finset.mem_filter.mp hβ_mem).2
        rw [mem_maxSignSet_iff] at hnot
        exact lt_of_le_of_ne (norm_signedSum_sq_le_discreteEnergySq v β) hnot
      refine ⟨discreteEnergySq v - ‖signedSum v β‖ ^ 2, sub_pos.mpr hβ_lt, fun α hα ↦ ?_⟩
      linarith [hβ_max α hα]
    · exact ⟨1, zero_lt_one, fun α hα ↦ absurd ⟨α, hα⟩ hne⟩
  obtain ⟨Δ, hΔ_pos, hΔ⟩ := hgap
  let vtilde : ℝ → Fin n → UnitSphere p := fun e i ↦ retractSphere (v i) (t i) e
  have htend : Filter.Tendsto (fun ε : ℝ ↦ vtilde (max ε 0)) (𝓝 0) (𝓝 v) :=
    tendsto_retractSphere v t hB_pos hti_le
  have hev : ∀ᶠ ε in 𝓝 0, discreteEnergySq v ≤ discreteEnergySq (vtilde (max ε 0)) :=
    htend.eventually hv
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hev
  let K : ℝ := ∑ i : Fin n, (‖(t i).1‖ ^ 4 + ‖(t i).1‖ ^ 3)
  let L₁ : ℝ := B_t + B_t ^ 2 + 1
  let M_2 : ℝ :=
    (n : ℝ) ^ 2 * B_t ^ 3 + (n : ℝ) ^ 2 * B_t ^ 4 / 4 + 2 * (n : ℝ) * L₁ * K + K ^ 2 + 1
  have hM2_pos : 0 < M_2 := by positivity
  let C_Δ : ℝ := 4 * (n : ℝ) * (B_t + B_t ^ 2) * ((n : ℝ) + (n : ℝ) * (B_t + B_t ^ 2)) + 1
  have hCΔ_pos : 0 < C_Δ := by positivity
  let ε : ℝ := min (min (δ₀ / 2) 1) (min (min B_t⁻¹ (-q₀ / (2 * M_2))) (Δ / (2 * C_Δ)))
  have hε_pos : 0 < ε := by
    refine lt_min (lt_min (by positivity) zero_lt_one) (lt_min (lt_min ?_ ?_) ?_)
    · exact inv_pos.mpr hB_pos
    · exact div_pos (neg_pos.mpr hq₀_neg) (by positivity)
    · exact div_pos hΔ_pos (by positivity)
  have hε_δ : ε < δ₀ := lt_of_le_of_lt (min_le_left _ _)
    (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos))
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hεB : ε ≤ B_t⁻¹ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεq : ε ≤ -q₀ / (2 * M_2) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεΔ : ε ≤ Δ / (2 * C_Δ) := (min_le_right _ _).trans (min_le_right _ _)
  have hε_sq_t : ∀ i : Fin n, ε ^ 2 * ‖(t i).1‖ ^ 2 ≤ 1 := fun i ↦ by
    have h1 : ε * B_t ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hεB hB_pos.le
      rwa [inv_mul_cancel₀ hB_pos.ne'] at this
    have h2 : ε * ‖(t i).1‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hti_le i) hε_pos.le).trans h1
    nlinarith [mul_nonneg hε_pos.le (norm_nonneg (t i).1)]
  have hle_min : discreteEnergySq v ≤ discreteEnergySq (vtilde ε) := by
    have hdist : dist ε 0 < δ₀ := by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_δ
    simpa [max_eq_left hε_pos.le] using hδ₀ hdist
  have hlt_all : ∀ α : SignVec n, ‖signedSum (vtilde ε) α‖ ^ 2 < discreteEnergySq v := by
    have hmax_lt : ∀ α ∈ M, ‖signedSum (vtilde ε) α‖ ^ 2 < discreteEnergySq v := by
      intro α hα
      set V := signedSum v α
      set T := ∑ j : Fin n, α.1 j • (t j).1
      set W := ∑ j : Fin n, (α.1 j * ‖(t j).1‖ ^ 2) • (v j).1
      set P := V + ε • T - (ε ^ 2 / 2) • W
      have hV_sq : ‖V‖ ^ 2 = discreteEnergySq v := (mem_maxSignSet_iff v α).mp (hM.1 α hα)
      have hVT : ⟪V, T⟫_ℝ = 0 := ht1 ⟨α, hα⟩
      have hVW : ⟪V, W⟫_ℝ = ∑ j : Fin n, α.1 j * ‖(t j).1‖ ^ 2 * ⟪V, (v j).1⟫_ℝ := by
        simp only [W, inner_sum, inner_smul_right, mul_assoc]
      have hT_le : ‖T‖ ≤ (n : ℝ) * B_t := by
        calc
          ‖T‖ ≤ ∑ j : Fin n, ‖α.1 j • (t j).1‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Fin n, B_t := Finset.sum_le_sum fun j _ ↦ by
              rw [norm_smul, Real.norm_eq_abs, abs_signVec, one_mul]; exact hti_le j
          _ = (n : ℝ) * B_t := by simp
      have hW_le : ‖W‖ ≤ (n : ℝ) * B_t ^ 2 := by
        calc
          ‖W‖ ≤ ∑ j : Fin n, ‖(α.1 j * ‖(t j).1‖ ^ 2) • (v j).1‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Fin n, B_t ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_signVec, one_mul,
                abs_of_nonneg (sq_nonneg _), norm_eq_of_mem_sphere (v j), mul_one]
              nlinarith [hti_le j, norm_nonneg (t j).1]
          _ = (n : ℝ) * B_t ^ 2 := by simp
      have hV_le : ‖V‖ ≤ n := norm_signedSum_le_natCast v α
      have hP_le : ‖P‖ ≤ (n : ℝ) * L₁ := by
        calc
          ‖P‖ ≤ ‖V‖ + ‖ε • T‖ + ‖(ε ^ 2 / 2) • W‖ := by
            have h1 := norm_sub_le (V + ε • T) ((ε ^ 2 / 2) • W)
            have h2 := norm_add_le V (ε • T)
            linarith
          _ ≤ n + 1 * ((n : ℝ) * B_t) + 1 * ((n : ℝ) * B_t ^ 2) := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hε_pos.le,
                Real.norm_of_nonneg (by positivity)]
              have hε2 : ε ^ 2 / 2 ≤ 1 := by nlinarith [hε_pos, hε1]
              exact add_le_add
                (add_le_add hV_le (mul_le_mul hε1 hT_le (norm_nonneg T) zero_le_one))
                (mul_le_mul hε2 hW_le (norm_nonneg W) zero_le_one)
          _ = (n : ℝ) * L₁ := by dsimp only [L₁]; ring
      have hP_sq : ‖P‖ ^ 2 =
          discreteEnergySq v + ε ^ 2 * q ⟨α, hα⟩ - ε ^ 3 * ⟪T, W⟫_ℝ + (ε ^ 4 / 4) * ‖W‖ ^ 2 := by
        have hP_eq : P = (V + ε • T) - (ε ^ 2 / 2) • W := rfl
        rw [hP_eq, norm_sub_sq_real, norm_add_sq_real, inner_smul_right, hVT, mul_zero,
          mul_zero, add_zero, hV_sq, inner_add_left, inner_smul_right, inner_smul_right,
          inner_smul_left, RCLike.conj_to_real, norm_smul, norm_smul,
          Real.norm_of_nonneg hε_pos.le, Real.norm_of_nonneg (by positivity)]
        have hq_def : q ⟨α, hα⟩ = ‖T‖ ^ 2 - ⟪V, W⟫_ℝ := by
          dsimp only [q]; rw [hVW]
        rw [hq_def]
        ring
      have herr_P : ‖signedSum (vtilde ε) α - P‖ ≤ K * ε ^ 3 := by
        have hdiff_sum : signedSum (vtilde ε) α - P =
            ∑ i : Fin n, α.1 i • ((vtilde ε i : EuclideanSpace ℝ (Fin p)) -
              ((v i).1 + ε • (t i).1 - (ε ^ 2 / 2 * ‖(t i).1‖ ^ 2) • (v i).1)) := by
          simp only [P, V, T, W, signedSum_def, Finset.smul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [smul_sub, smul_add, smul_smul]
          module
        rw [hdiff_sum]
        calc
          ‖∑ i : Fin n, α.1 i • _‖ ≤ ∑ i : Fin n, ‖α.1 i • _‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin n, (‖(t i).1‖ ^ 4 + ‖(t i).1‖ ^ 3) * ε ^ 3 :=
              Finset.sum_le_sum fun i _ ↦ by
                rw [norm_smul, Real.norm_eq_abs, abs_signVec, one_mul]
                have h2 := second_order_retract_error (v i) (t i) hε_pos.le hε1 (hε_sq_t i)
                have hpow : (‖(t i).1‖ ^ 2) ^ 2 + ‖(t i).1‖ ^ 2 * ‖(t i).1‖ =
                    ‖(t i).1‖ ^ 4 + ‖(t i).1‖ ^ 3 := by ring
                simpa [vtilde, hpow] using h2
          _ = K * ε ^ 3 := by rw [← Finset.sum_mul]
      have htri : ‖signedSum (vtilde ε) α‖ ≤ ‖P‖ + K * ε ^ 3 := by
        have h := norm_add_le (signedSum (vtilde ε) α - P) P
        rw [sub_add_cancel] at h
        linarith
      have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ by positivity
      have hsq_tri : ‖signedSum (vtilde ε) α‖ ^ 2 ≤
          ‖P‖ ^ 2 + 2 * ((n : ℝ) * L₁) * (K * ε ^ 3) + (K * ε ^ 3) ^ 2 := by
        have h0 : ‖signedSum (vtilde ε) α‖ ^ 2 ≤ (‖P‖ + K * ε ^ 3) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h1 : 2 * ‖P‖ * (K * ε ^ 3) ≤ 2 * ((n : ℝ) * L₁) * (K * ε ^ 3) := by gcongr
        linarith [show (‖P‖ + K * ε ^ 3) ^ 2 =
          ‖P‖ ^ 2 + 2 * ‖P‖ * (K * ε ^ 3) + (K * ε ^ 3) ^ 2 by ring]
      have hTW : -⟪T, W⟫_ℝ ≤ (n : ℝ) ^ 2 * B_t ^ 3 := by
        have hcs : |⟪T, W⟫_ℝ| ≤ ‖T‖ * ‖W‖ := abs_real_inner_le_norm T W
        have hle : ‖T‖ * ‖W‖ ≤ (n : ℝ) * B_t * ((n : ℝ) * B_t ^ 2) :=
          mul_le_mul hT_le hW_le (norm_nonneg W) (by positivity)
        linarith [(abs_le.mp (hcs.trans hle)).1]
      have hW_sq : ‖W‖ ^ 2 ≤ (n : ℝ) ^ 2 * B_t ^ 4 := by
        have := pow_le_pow_left₀ (norm_nonneg W) hW_le 2
        linarith [show ((n : ℝ) * B_t ^ 2) ^ 2 = (n : ℝ) ^ 2 * B_t ^ 4 by ring]
      have hε_pow4 : ε ^ 4 ≤ ε ^ 3 := by
        calc
          ε ^ 4 = ε ^ 3 * ε := by ring
          _ ≤ ε ^ 3 * 1 := mul_le_mul_of_nonneg_left hε1 (pow_nonneg hε_pos.le 3)
          _ = ε ^ 3 := mul_one _
      have hε_pow6 : ε ^ 6 ≤ ε ^ 3 := by
        have h3 : ε ^ 3 ≤ 1 := by
          calc
            ε ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hε_pos.le hε1 3
            _ = 1 := one_pow 3
        calc
          ε ^ 6 = ε ^ 3 * ε ^ 3 := by ring
          _ ≤ 1 * ε ^ 3 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hε_pos.le 3)
          _ = ε ^ 3 := one_mul _
      have hrem :
          -ε ^ 3 * ⟪T, W⟫_ℝ + (ε ^ 4 / 4) * ‖W‖ ^ 2 +
              2 * ((n : ℝ) * L₁) * (K * ε ^ 3) + (K * ε ^ 3) ^ 2 ≤
            M_2 * ε ^ 3 := by
        have h1 : -ε ^ 3 * ⟪T, W⟫_ℝ ≤ (n : ℝ) ^ 2 * B_t ^ 3 * ε ^ 3 := by
          have := mul_le_mul_of_nonneg_left hTW (pow_nonneg hε_pos.le 3)
          linarith
        have h2 : (ε ^ 4 / 4) * ‖W‖ ^ 2 ≤ ((n : ℝ) ^ 2 * B_t ^ 4 / 4) * ε ^ 3 := by
          have h2a : (ε ^ 4 / 4) * ‖W‖ ^ 2 ≤ (ε ^ 4 / 4) * ((n : ℝ) ^ 2 * B_t ^ 4) :=
            mul_le_mul_of_nonneg_left hW_sq (by positivity)
          have h2b : (ε ^ 4 / 4) * ((n : ℝ) ^ 2 * B_t ^ 4) ≤
              (ε ^ 3 / 4) * ((n : ℝ) ^ 2 * B_t ^ 4) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hε_pow4 (by norm_num))
              (by positivity)
          linarith
        have h3 : (K * ε ^ 3) ^ 2 ≤ K ^ 2 * ε ^ 3 := by
          have : (K * ε ^ 3) ^ 2 = K ^ 2 * ε ^ 6 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hε_pow6 (sq_nonneg K)
        have h4 : 0 ≤ ε ^ 3 := pow_nonneg hε_pos.le 3
        have hM2_eq : M_2 * ε ^ 3 =
            (n : ℝ) ^ 2 * B_t ^ 3 * ε ^ 3 + ((n : ℝ) ^ 2 * B_t ^ 4 / 4) * ε ^ 3 +
              2 * ((n : ℝ) * L₁) * (K * ε ^ 3) + K ^ 2 * ε ^ 3 + ε ^ 3 := by
          dsimp only [M_2]; ring
        linarith
      have hq_le : q ⟨α, hα⟩ ≤ q₀ := hr_max ⟨α, hα⟩ (Finset.mem_univ _)
      have hM2_bound : M_2 * ε ≤ -q₀ / 2 := by
        have h := (le_div_iff₀ (by positivity : 0 < 2 * M_2)).mp hεq
        linarith
      have hcombine : ε ^ 2 * q ⟨α, hα⟩ + M_2 * ε ^ 3 < 0 := by
        have h1 : ε ^ 2 * q ⟨α, hα⟩ ≤ ε ^ 2 * q₀ := mul_le_mul_of_nonneg_left hq_le (sq_nonneg ε)
        have h2 : M_2 * ε ^ 3 = ε ^ 2 * (M_2 * ε) := by ring
        have h3 : ε ^ 2 * (M_2 * ε) ≤ ε ^ 2 * (-q₀ / 2) :=
          mul_le_mul_of_nonneg_left hM2_bound (sq_nonneg ε)
        have h4 : ε ^ 2 * (q₀ / 2) < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hε_pos) (by linarith)
        linarith
      linarith
    intro α
    by_cases hα : α ∈ maxSignSet v
    · rcases hM.2.1 α hα with h | h
      · exact hmax_lt α h
      · simpa [norm_signedSum_neg] using hmax_lt (-α) h
    · have hα_non : α ∈ nonMax := Finset.mem_filter.mpr ⟨Finset.mem_univ α, hα⟩
      have hV_le : ‖signedSum v α‖ ≤ n := norm_signedSum_le_natCast v α
      have herr_step : ∀ i : Fin n,
          ‖(vtilde ε i : EuclideanSpace ℝ (Fin p)) - (v i).1‖ ≤
            ε * (B_t + B_t ^ 2) := fun i ↦ by
        have hdist : ‖(vtilde ε i : EuclideanSpace ℝ (Fin p)) - (v i).1‖ ≤
            ε * ‖(t i).1‖ + ε ^ 2 * ‖(t i).1‖ ^ 2 := by
          simpa [vtilde, Subtype.dist_eq, dist_eq_norm] using
            dist_retractSphere_le (v i) (t i) hε_pos.le
        have hti_sq : ‖(t i).1‖ ^ 2 ≤ B_t ^ 2 := by
          have := hti_le i
          nlinarith [norm_nonneg (t i).1]
        have hε_sq : ε ^ 2 ≤ ε := by nlinarith [hε_pos, hε1]
        have ha : ε ^ 2 * ‖(t i).1‖ ^ 2 ≤ ε * B_t ^ 2 :=
          mul_le_mul hε_sq hti_sq (sq_nonneg _) hε_pos.le
        have hb : ε * ‖(t i).1‖ ≤ ε * B_t :=
          mul_le_mul_of_nonneg_left (hti_le i) hε_pos.le
        linarith
      have hnorm_diff : ‖signedSum (vtilde ε) α - signedSum v α‖ ≤
          (n : ℝ) * (B_t + B_t ^ 2) * ε := by
        have hsum_diff : signedSum (vtilde ε) α - signedSum v α =
            ∑ i : Fin n, α.1 i •
              ((vtilde ε i : EuclideanSpace ℝ (Fin p)) - (v i).1) := by
          simp only [signedSum_def, ← Finset.sum_sub_distrib, smul_sub]
        rw [hsum_diff]
        calc
          ‖∑ i : Fin n, α.1 i • _‖ ≤ ∑ i : Fin n, ‖α.1 i • _‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin n, ε * (B_t + B_t ^ 2) := Finset.sum_le_sum fun i _ ↦ by
              rw [norm_smul, Real.norm_eq_abs, abs_signVec, one_mul]; exact herr_step i
          _ = (n : ℝ) * (B_t + B_t ^ 2) * ε := by simp; ring
      have hdiff_le : ‖signedSum (vtilde ε) α‖ ≤
          ‖signedSum v α‖ + (n : ℝ) * (B_t + B_t ^ 2) * ε := by
        linarith [norm_sub_norm_le (signedSum (vtilde ε) α) (signedSum v α)]
      have hsum_bd : ‖signedSum (vtilde ε) α‖ + ‖signedSum v α‖ ≤
          2 * ((n : ℝ) + (n : ℝ) * (B_t + B_t ^ 2)) := by
        have h1 : (n : ℝ) * (B_t + B_t ^ 2) * ε ≤ (n : ℝ) * (B_t + B_t ^ 2) := by
          calc
            (n : ℝ) * (B_t + B_t ^ 2) * ε ≤ (n : ℝ) * (B_t + B_t ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left hε1 (by positivity)
            _ = (n : ℝ) * (B_t + B_t ^ 2) := mul_one _
        nlinarith [hV_le, hdiff_le, h1]
      have hsq_diff : ‖signedSum (vtilde ε) α‖ ^ 2 - ‖signedSum v α‖ ^ 2 ≤ C_Δ * ε := by
        have hfac : ‖signedSum (vtilde ε) α‖ ^ 2 - ‖signedSum v α‖ ^ 2 =
            (‖signedSum (vtilde ε) α‖ - ‖signedSum v α‖) *
              (‖signedSum (vtilde ε) α‖ + ‖signedSum v α‖) := by ring
        have hd1 : ‖signedSum (vtilde ε) α‖ - ‖signedSum v α‖ ≤
            (n : ℝ) * (B_t + B_t ^ 2) * ε := by linarith
        have hs1 : 0 ≤ ‖signedSum (vtilde ε) α‖ + ‖signedSum v α‖ := by positivity
        have hmul1 : (‖signedSum (vtilde ε) α‖ - ‖signedSum v α‖) *
            (‖signedSum (vtilde ε) α‖ + ‖signedSum v α‖) ≤
            (n : ℝ) * (B_t + B_t ^ 2) * ε *
              (2 * ((n : ℝ) + (n : ℝ) * (B_t + B_t ^ 2))) := by
          by_cases hneg : 0 ≤ ‖signedSum (vtilde ε) α‖ - ‖signedSum v α‖
          · exact mul_le_mul hd1 hsum_bd hs1 (by positivity)
          · push Not at hneg
            have hlt0 : (‖signedSum (vtilde ε) α‖ - ‖signedSum v α‖) *
                (‖signedSum (vtilde ε) α‖ + ‖signedSum v α‖) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg hneg.le hs1
            have hpos0 : 0 ≤ (n : ℝ) * (B_t + B_t ^ 2) * ε *
                (2 * ((n : ℝ) + (n : ℝ) * (B_t + B_t ^ 2))) := by positivity
            linarith
        have hC_eq : (n : ℝ) * (B_t + B_t ^ 2) * ε * (2 * ((n : ℝ) + (n : ℝ) * (B_t + B_t ^ 2))) ≤
            C_Δ * ε := by
          have hpos_prod :
              0 ≤ (n : ℝ) * (B_t + B_t ^ 2) * ((n : ℝ) + (n : ℝ) * (B_t + B_t ^ 2)) := by
            positivity
          have hle_coef :
              2 * ((n : ℝ) * (B_t + B_t ^ 2) * ((n : ℝ) + (n : ℝ) * (B_t + B_t ^ 2))) ≤ C_Δ := by
            dsimp only [C_Δ]; linarith
          calc
            (n : ℝ) * (B_t + B_t ^ 2) * ε * (2 * ((n : ℝ) + (n : ℝ) * (B_t + B_t ^ 2)))
              = (2 * ((n : ℝ) * (B_t + B_t ^ 2) * ((n : ℝ) + (n : ℝ) * (B_t + B_t ^ 2)))) * ε :=
                by ring
            _ ≤ C_Δ * ε := mul_le_mul_of_nonneg_right hle_coef hε_pos.le
        linarith
      have hCΔ_bound : C_Δ * ε ≤ Δ / 2 := by
        have := (le_div_iff₀ (by positivity : 0 < 2 * C_Δ)).mp hεΔ
        linarith
      have hnon : ‖signedSum v α‖ ^ 2 ≤ discreteEnergySq v - Δ := hΔ α hα_non
      linarith
  obtain ⟨α₀, hα₀⟩ := exists_norm_signedSum_sq_eq_discreteEnergySq (vtilde ε)
  linarith [hlt_all α₀]

/-- Lower bound `4 ≤ discreteEnergySq v` for every configuration `v : Fin 4 → UnitSphere p`. -/
theorem four_le_discreteEnergySq {p : ℕ} (v : Fin 4 → UnitSphere p) :
    4 ≤ discreteEnergySq v := by
  simpa using natCast_le_discreteEnergySq v

/-- In $(S^2)^4$, `discreteEnergySq v = 4` is impossible because four vectors in $\mathbb{R}^3$
cannot be mutually orthogonal. -/
theorem not_discreteEnergySq_eq_four_fin_four_three (v : Fin 4 → UnitSphere 3) :
    discreteEnergySq v ≠ 4 := by
  intro hEq
  have hortho := (discreteEnergySq_eq_natCast_iff_pairwise_ortho v).mp (by simpa using hEq)
  have hon : Orthonormal ℝ (fun i : Fin 4 ↦ (v i).1) :=
    orthonormal_iff_ite.mpr fun i j ↦ by
      split_ifs with hij
      · subst hij; rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (v i), one_pow]
      · exact hortho hij
  have hle := hon.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hle
  omega

/-- Claim `claim:cardinality`: at any non-degenerate local minimum `v : Fin 4 → UnitSphere 3`
spanning $\mathbb{R}^3$ with distinct lines $\mathbb{R} v_i$, every half-maximizer set `M`
satisfies `3 ≤ M.card`. -/
theorem three_le_card_halfMaxSignSet_of_isLocalMin {v : Fin 4 → UnitSphere 3}
    (hv : IsLocalMin (discreteEnergySq (n := 4) (p := 3)) v)
    (hspan : Submodule.span ℝ (Set.range fun i : Fin 4 ↦ (v i : EuclideanSpace ℝ (Fin 3))) = ⊤)
    (hneq : ∀ i j : Fin 4, i ≠ j →
      (v i : EuclideanSpace ℝ (Fin 3)) ≠ (v j : EuclideanSpace ℝ (Fin 3)) ∧
      (v i : EuclideanSpace ℝ (Fin 3)) ≠ -(v j : EuclideanSpace ℝ (Fin 3)))
    {M : Finset (SignVec 4)} (hM : IsHalfMaxSignSet v M) :
    3 ≤ M.card := by
  by_contra hlt
  push Not at hlt
  have hM_ne : M.Nonempty := isHalfMaxSignSet_nonempty hM
  have hcard_pos : 0 < M.card := hM_ne.card_pos
  obtain ⟨c, hc_ne, hpar⟩ := exists_coeff_linearComb_parallel_of_isLocalMin
    (by decide : 1 ≤ 4) hv hM
  have hV_norm_ge : ∀ α ∈ M, 4 ≤ ‖signedSum v α‖ ^ 2 := fun α hα ↦ by
    have hsq : ‖signedSum v α‖ ^ 2 = discreteEnergySq v := (mem_maxSignSet_iff v α).mp (hM.1 α hα)
    linarith [four_le_discreteEnergySq v]
  have hV_ne : ∀ α ∈ M, signedSum v α ≠ 0 := fun α hα h0 ↦ by
    have h4 := hV_norm_ge α hα
    rw [h0, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h4
    linarith
  have hcard_eq : M.card = 1 ∨ M.card = 2 := by omega
  rcases hcard_eq with h1 | h2
  · obtain ⟨α, hα_eq⟩ := Finset.card_eq_one.mp h1
    have hα_mem : α ∈ M := hα_eq ▸ Finset.mem_singleton_self α
    have hcα : c ⟨α, hα_mem⟩ ≠ 0 := by
      intro hc0
      apply hc_ne
      ext ⟨β, hβ⟩
      have hβα : β = α := Finset.mem_singleton.mp (hα_eq ▸ hβ)
      subst hβα
      exact hc0
    have hpar_i : ∀ i : Fin 4, ∃ κ : ℝ, (v i).1 = κ • signedSum v α := fun i ↦ by
      obtain ⟨μ, hμ⟩ := hpar i
      have hsum : ∑ γ : M, (c γ * γ.1.1 i) • signedSum v γ.1 =
          (c ⟨α, hα_mem⟩ * α.1 i) • signedSum v α := by
        have huniv : (Finset.univ : Finset M) = {⟨α, hα_mem⟩} := by
          ext ⟨γ, hγ⟩
          have hγα : γ = α := Finset.mem_singleton.mp (hα_eq ▸ hγ)
          simp [hγα]
        rw [huniv, Finset.sum_singleton]
      rw [hsum] at hμ
      have hcoef_ne : c ⟨α, hα_mem⟩ * α.1 i ≠ 0 := mul_ne_zero hcα (signVec_ne_zero α i)
      have hμ_ne : μ ≠ 0 := by
        intro hμ0
        rw [hμ0, zero_smul] at hμ
        exact hV_ne α hα_mem ((smul_eq_zero.mp hμ).resolve_left hcoef_ne)
      refine ⟨(c ⟨α, hα_mem⟩ * α.1 i) / μ, ?_⟩
      have hinv : μ⁻¹ • ((c ⟨α, hα_mem⟩ * α.1 i) • signedSum v α) =
          μ⁻¹ • (μ • (v i).1) := congrArg (μ⁻¹ • ·) hμ
      rw [smul_smul, smul_smul, inv_mul_cancel₀ hμ_ne, one_smul, ← div_eq_inv_mul] at hinv
      exact hinv.symm
    obtain ⟨κ₀, hκ₀⟩ := hpar_i 0
    obtain ⟨κ₁, hκ₁⟩ := hpar_i 1
    have hv_rel : (v 0).1 = (κ₀ / κ₁) • (v 1).1 := by
      have hκ₁_ne : κ₁ ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hκ₁
        have hn1 := norm_eq_of_mem_sphere (v 1)
        rw [hκ₁, norm_zero] at hn1
        norm_num at hn1
      rw [hκ₀, hκ₁, smul_smul, div_mul_cancel₀ _ hκ₁_ne]
    have hnorm_eq : |(κ₀ / κ₁)| = 1 := by
      have hn0 := norm_eq_of_mem_sphere (v 0)
      rw [hv_rel, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere (v 1), mul_one] at hn0
      exact hn0
    rcases abs_eq (zero_le_one' ℝ) |>.mp hnorm_eq with hk | hk
    · exact (hneq 0 1 (by decide)).1 (by simpa [hk] using hv_rel)
    · exact (hneq 0 1 (by decide)).2 (by simpa [hk] using hv_rel)
  · obtain ⟨α, β, hαβ, hM_eq⟩ := Finset.card_eq_two.mp h2
    have hα_mem : α ∈ M := hM_eq ▸ Finset.mem_insert_self α {β}
    have hβ_mem : β ∈ M := hM_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self β)
    have hneg_αβ : β ≠ -α := fun h ↦ hM.2.2 α hα_mem (h ▸ hβ_mem)
    set x := c ⟨α, hα_mem⟩
    set y := c ⟨β, hβ_mem⟩
    have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
      by_contra hxy
      push Not at hxy
      apply hc_ne
      ext ⟨γ, hγ⟩
      have hmem : γ = α ∨ γ = β := by simpa [hM_eq] using hγ
      rcases hmem with rfl | rfl
      · exact hxy.1
      · exact hxy.2
    have hsum_eq : ∀ i : Fin 4,
        ∑ γ : M, (c γ * γ.1.1 i) • signedSum v γ.1 =
          (x * α.1 i) • signedSum v α + (y * β.1 i) • signedSum v β := fun i ↦ by
      have hne_sub : (⟨α, hα_mem⟩ : M) ≠ ⟨β, hβ_mem⟩ := fun h ↦ hαβ (congrArg Subtype.val h)
      have huniv : (Finset.univ : Finset M) = {⟨α, hα_mem⟩, ⟨β, hβ_mem⟩} := by
        ext ⟨γ, hγ⟩
        have hmem : γ = α ∨ γ = β := by simpa [hM_eq] using hγ
        rcases hmem with rfl | rfl <;> simp
      rw [huniv, Finset.sum_pair hne_sub]
    by_cases hdep : ∃ k : ℝ, signedSum v β = k • signedSum v α
    · obtain ⟨k, hk⟩ := hdep
      have hk_abs : |k| = 1 := by
        have hna : ‖signedSum v α‖ ^ 2 = discreteEnergySq v :=
          (mem_maxSignSet_iff v α).mp (hM.1 α hα_mem)
        have hnb : ‖signedSum v β‖ ^ 2 = discreteEnergySq v :=
          (mem_maxSignSet_iff v β).mp (hM.1 β hβ_mem)
        have hpos : 0 < ‖signedSum v α‖ := norm_pos_iff.mpr (hV_ne α hα_mem)
        have hnb2 : ‖signedSum v β‖ = |k| * ‖signedSum v α‖ := by
          rw [hk, norm_smul, Real.norm_eq_abs]
        have hsq_eq : ‖signedSum v β‖ = ‖signedSum v α‖ :=
          (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hnb.trans hna.symm)
        rw [hsq_eq] at hnb2
        exact mul_right_cancel₀ hpos.ne' (by simpa using hnb2.symm)
      let β' : SignVec 4 := if k = 1 then β else -β
      have hV_eq : signedSum v β' = signedSum v α := by
        rcases abs_eq (zero_le_one' ℝ) |>.mp hk_abs with rfl | rfl
        · simp [β', hk]
        · have hk1 : (-1 : ℝ) ≠ 1 := by norm_num
          simp [β', hk1, hk]
      have hβ'_ne_α : β' ≠ α := by
        dsimp only [β']
        split_ifs
        · exact hαβ.symm
        · exact fun h ↦ hneg_αβ (neg_eq_iff_eq_neg.mp h)
      have hβ'_ne_neg_α : β' ≠ -α := fun h ↦ by
        have hneg : signedSum v β' = -signedSum v α := by rw [h, signedSum_neg]
        have h0 : (2 : ℝ) • signedSum v α = 0 := by
          have : signedSum v α + signedSum v α = 0 := by
            calc
              signedSum v α + signedSum v α = signedSum v α + signedSum v β' := by rw [hV_eq]
              _ = signedSum v α + -signedSum v α := by rw [hneg]
              _ = 0 := add_neg_cancel _
          simpa [two_smul] using this
        exact hV_ne α hα_mem ((smul_eq_zero.mp h0).resolve_left two_ne_zero)
      let S : Finset (Fin 4) := Finset.univ.filter fun i ↦ α.1 i ≠ β'.1 i
      have hS_ne : S.Nonempty := by
        by_contra hSne
        rw [Finset.not_nonempty_iff_eq_empty] at hSne
        apply hβ'_ne_α
        ext i
        have hi : i ∉ S := hSne ▸ Finset.notMem_empty i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        exact hi.symm
      have hSc_ne : Sᶜ.Nonempty := by
        by_contra hSne
        rw [Finset.not_nonempty_iff_eq_empty] at hSne
        apply hβ'_ne_neg_α
        ext i
        have hi : i ∈ S := by
          by_contra hni
          exact Finset.notMem_empty i (hSne ▸ Finset.mem_compl.mpr hni)
        have hne : α.1 i ≠ β'.1 i := (Finset.mem_filter.mp hi).2
        rcases α.2 i with ha | ha <;> rcases β'.2 i with hb | hb
        · exact absurd (ha.trans hb.symm) hne
        · simp [ha, hb]
        · simp [ha, hb]
        · exact absurd (ha.trans hb.symm) hne
      have hS_card : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by
        have h1 : 1 ≤ S.card := hS_ne.card_pos
        have h2 : S.card + Sᶜ.card = 4 := by
          rw [Finset.card_add_card_compl, Fintype.card_fin]
        have h3 : 1 ≤ Sᶜ.card := hSc_ne.card_pos
        omega
      have hdiff_zero : ∑ i ∈ S, (α.1 i - β'.1 i) • (v i).1 = 0 := by
        have h0 : signedSum v α - signedSum v β' = 0 := sub_eq_zero.mpr hV_eq.symm
        rw [signedSum_def, signedSum_def, ← Finset.sum_sub_distrib] at h0
        simp_rw [← sub_smul] at h0
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ α.1 i ≠ β'.1 i)] at h0
        have hrest : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ α.1 i ≠ β'.1 i),
            (α.1 i - β'.1 i) • (v i).1 = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have heq : α.1 i = β'.1 i := not_not.mp (Finset.mem_filter.mp hi).2
            simp [heq]
        rw [hrest, add_zero] at h0
        exact h0
      rcases hS_card with hS1 | hS2 | hS3
      · obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hS1
        have hi_mem : i ∈ S := hi_eq ▸ Finset.mem_singleton_self i
        have hne : α.1 i ≠ β'.1 i := (Finset.mem_filter.mp hi_mem).2
        rw [hi_eq, Finset.sum_singleton] at hdiff_zero
        have hvi : (v i).1 = 0 := (smul_eq_zero.mp hdiff_zero).resolve_left (sub_ne_zero.mpr hne)
        have hnorm := norm_eq_of_mem_sphere (v i)
        rw [hvi, norm_zero] at hnorm
        norm_num at hnorm
      · obtain ⟨i, j, hij, hij_eq⟩ := Finset.card_eq_two.mp hS2
        have hi_mem : i ∈ S := hij_eq ▸ Finset.mem_insert_self i {j}
        have hj_mem : j ∈ S := hij_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
        have hi_ne : α.1 i ≠ β'.1 i := (Finset.mem_filter.mp hi_mem).2
        have hj_ne : α.1 j ≠ β'.1 j := (Finset.mem_filter.mp hj_mem).2
        rw [hij_eq, Finset.sum_pair hij] at hdiff_zero
        have hci : α.1 i - β'.1 i = 2 * α.1 i := by
          rcases α.2 i with ha | ha <;> rcases β'.2 i with hb | hb <;> simp_all <;> norm_num
        have hcj : α.1 j - β'.1 j = 2 * α.1 j := by
          rcases α.2 j with ha | ha <;> rcases β'.2 j with hb | hb <;> simp_all <;> norm_num
        rw [hci, hcj] at hdiff_zero
        have hv_eq : (v i).1 = (-(α.1 j * α.1 i)) • (v j).1 := by
          have h1 : (2 * α.1 i) • (v i).1 = (-(2 * α.1 j)) • (v j).1 := by
            rw [neg_smul]
            exact eq_neg_of_add_eq_zero_left hdiff_zero
          have h2 := congrArg ((2 * α.1 i)⁻¹ • ·) h1
          rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero (signVec_ne_zero α i)),
            one_smul, smul_smul] at h2
          have hcoef : (2 * α.1 i)⁻¹ * -(2 * α.1 j) = -(α.1 j * α.1 i) := by
            have hα_sq : α.1 i ^ 2 = 1 := by rw [sq, signVec_mul_self α i]
            field_simp [signVec_ne_zero α i]
            rw [hα_sq]
            ring
          rwa [hcoef] at h2
        have hprod : -(α.1 j * α.1 i) = 1 ∨ -(α.1 j * α.1 i) = -1 := by
          rcases α.2 i with ha | ha <;> rcases α.2 j with hj_v | hj_v <;> norm_num [ha, hj_v]
        rcases hprod with hp | hp
        · exact (hneq i j hij).1 (by simpa [hp] using hv_eq)
        · exact (hneq i j hij).2 (by simpa [hp] using hv_eq)
      · have hSc_card : Sᶜ.card = 1 := by
          have h4 : S.card + Sᶜ.card = 4 := by
            rw [Finset.card_add_card_compl, Fintype.card_fin]
          omega
        obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hSc_card
        have hk_not : k ∉ S := Finset.mem_compl.mp (hk_eq ▸ Finset.mem_singleton_self k)
        have hk_same : α.1 k = β'.1 k := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk_not
          exact hk_not
        have hadd_sum : signedSum v α + signedSum v β' = (2 * α.1 k) • (v k).1 := by
          rw [signedSum_def, signedSum_def, ← Finset.sum_add_distrib]
          simp_rw [← add_smul]
          rw [Finset.sum_eq_single k]
          · rw [← hk_same, ← two_mul]
          · intro i _ hik
            have hi_in : i ∈ S := by
              by_contra hni
              have hi_c : i ∈ Sᶜ := Finset.mem_compl.mpr hni
              rw [hk_eq, Finset.mem_singleton] at hi_c
              exact hik hi_c
            have hi_ne : α.1 i ≠ β'.1 i := (Finset.mem_filter.mp hi_in).2
            have hzero : α.1 i + β'.1 i = 0 := by
              rcases α.2 i with ha | ha <;> rcases β'.2 i with hb | hb <;> simp_all
            simp [hzero]
          · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem
        rw [hV_eq, ← two_smul ℝ] at hadd_sum
        have hV_eq_vk : signedSum v α = α.1 k • (v k).1 := by
          have h := congrArg ((2 : ℝ)⁻¹ • ·) hadd_sum
          rw [smul_smul, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, ← mul_assoc,
            inv_mul_cancel₀ two_ne_zero, one_mul] at h
          exact h
        have hnorm_sq1 : ‖signedSum v α‖ ^ 2 = 1 := by
          rw [hV_eq_vk, norm_smul, Real.norm_eq_abs, abs_signVec, one_mul,
            norm_eq_of_mem_sphere (v k), one_pow]
        linarith [hV_norm_ge α hα_mem]
    · have hlin : LinearIndependent ℝ ![signedSum v α, signedSum v β] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hg' : g 0 • signedSum v α + g 1 • signedSum v β = 0 := by
          simpa [Fin.sum_univ_two] using hg
        have hg1 : g 1 = 0 := by
          by_contra h1
          apply hdep
          refine ⟨-g 0 / g 1, ?_⟩
          have h := congrArg ((g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hg')
          rw [smul_smul, inv_mul_cancel₀ h1, one_smul, smul_neg, smul_smul, ← neg_smul] at h
          rwa [neg_div, div_eq_inv_mul, neg_mul_eq_neg_mul, neg_mul]
        have hg0 : g 0 = 0 := by
          rw [hg1, zero_smul, add_zero] at hg'
          exact (smul_eq_zero.mp hg').resolve_right (hV_ne α hα_mem)
        intro i; fin_cases i <;> assumption
      let W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
        Submodule.span ℝ {signedSum v α, signedSum v β}
      have hvi_mem : ∀ i : Fin 4, (v i : EuclideanSpace ℝ (Fin 3)) ∈ W := fun i ↦ by
        obtain ⟨μ, hμ⟩ := hpar i
        rw [hsum_eq i] at hμ
        have hμ_ne : μ ≠ 0 := by
          intro hμ0
          rw [hμ0, zero_smul] at hμ
          have hc_zero := (Fintype.linearIndependent_iff.mp hlin) ![x * α.1 i, y * β.1 i]
            (by simpa [Fin.sum_univ_two] using hμ)
          have h0 : x * α.1 i = 0 := hc_zero 0
          have h1 : y * β.1 i = 0 := hc_zero 1
          have hx0 : x = 0 := (mul_eq_zero.mp h0).resolve_right (signVec_ne_zero α i)
          have hy0 : y = 0 := (mul_eq_zero.mp h1).resolve_right (signVec_ne_zero β i)
          rcases hxy_ne with hx | hy
          · exact hx hx0
          · exact hy hy0
        have hlin_mem : μ • (v i : EuclideanSpace ℝ (Fin 3)) ∈ W := by
          rw [← hμ]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
        have hinv := Submodule.smul_mem W μ⁻¹ hlin_mem
        rwa [smul_smul, inv_mul_cancel₀ hμ_ne, one_smul] at hinv
      have htop_le : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) ≤ W := by
        rw [← hspan, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact hvi_mem i
      have hW_fin : Module.finrank ℝ W ≤ 2 := by
        let s : Set (EuclideanSpace ℝ (Fin 3)) := {signedSum v α, signedSum v β}
        have hle : Module.finrank ℝ (Submodule.span ℝ s) ≤ s.toFinset.card :=
          finrank_span_le_card (R := ℝ) s
        have hcard2 : s.toFinset.card ≤ 2 := by
          classical
          simpa [s] using (Finset.card_insert_le (signedSum v α) {signedSum v β})
        exact hle.trans hcard2
      have htop_fin : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) ≤
          Module.finrank ℝ W := Submodule.finrank_mono htop_le
      rw [finrank_top, finrank_euclideanSpace_fin] at htop_fin
      omega

end Papers.arxiv_2102_04599
