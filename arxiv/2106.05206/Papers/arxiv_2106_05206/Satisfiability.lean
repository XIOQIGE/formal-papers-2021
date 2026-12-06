module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Deyo and Veit Elser, "Avoiding Traps in
   Nonconvex Problems", arXiv:2106.05206 (v2), https://arxiv.org/abs/2106.05206. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2106_05206.DouglasRachford
public import Papers.arxiv_2106_05206.SatisfiabilityDefs

/-!
# Bipartite Divide-and-Concur Satisfiability Consensus, Feasibility, and Witness

Formalization of the second half of Section 3 (``, `\eqref{conj}`,
lines 148–207) of Sean Deyo and Veit Elser, *Avoiding Traps in Nonconvex Problems*
(`arXiv:2106.05206v2`), building on `Papers.arxiv_2106_05206.SatisfiabilityDefs` to establish the
variable-consensus linear subspace $B \subseteq \mathbb{R}^{|E|}$ and its closed-form
edge-averaging orthogonal projection $P_B$, exact equivalence and assignment bijection between
$A \cap B$ and satisfying Boolean assignments, fixed-point and zero-constraint-error solution
certificates for $\mathrm{DR}_n[\delta]$ and generalized Douglas–Rachford, and a concrete
satisfiable $3$-SAT witness.

## Main declarations

- **Variable-consensus subspace $B$ and exact orthogonal projection $P_B$**:
  `Papers.arxiv_2106_05206.satSetB`, `Papers.arxiv_2106_05206.satSubspaceB`,
  `Papers.arxiv_2106_05206.convex_satSetB`, `Papers.arxiv_2106_05206.isClosed_satSetB`,
  `Papers.arxiv_2106_05206.nonempty_satSetB`, `Papers.arxiv_2106_05206.incEdges`,
  `Papers.arxiv_2106_05206.satProjB`, `Papers.arxiv_2106_05206.satProjB_mem_satSetB`,
  `Papers.arxiv_2106_05206.sub_satProjB_mem_orthogonal`,
  `Papers.arxiv_2106_05206.isMetricProj_satProjB`,
  `Papers.arxiv_2106_05206.nearestPts_satSetB_eq_singleton`.
- **Exact feasibility, assignment bijection, and Douglas–Rachford certificates**:
  `Papers.arxiv_2106_05206.embedSatAssign`,
  `Papers.arxiv_2106_05206.embedSatAssign_mem_satSetB`,
  `Papers.arxiv_2106_05206.embedSatAssign_mem_satSetA_iff`,
  `Papers.arxiv_2106_05206.extractSatAssign`,
  `Papers.arxiv_2106_05206.nonempty_satSetA_inter_satSetB_iff`,
  `Papers.arxiv_2106_05206.satAssignEquivInter`,
  `Papers.arxiv_2106_05206.ncard_satSetA_inter_satSetB`,
  `Papers.arxiv_2106_05206.doubleReflectDR_sat_eq_self_of_mem_inter`,
  `Papers.arxiv_2106_05206.doubleReflectDR_three_sat_embedSatAssign`,
  `Papers.arxiv_2106_05206.proj_mem_sat_inter_of_constraintError_eq_zero`,
  `Papers.arxiv_2106_05206.evalSatCNF_extractSatAssign_of_constraintError_eq_zero`,
  `Papers.arxiv_2106_05206.exists_constraintError_sat_eq_zero_iff`,
  `Papers.arxiv_2106_05206.exists_constraintError_satProjA_satProjB_eq_zero_iff`,
  `Papers.arxiv_2106_05206.ae_existsUnique_nearestPts_satSetA_and_eq_satProjB`.
- **Concrete satisfiable $3$-SAT witness**: `Papers.arxiv_2106_05206.witness3SatEdges`,
  `Papers.arxiv_2106_05206.witness3SatPolarity`,
  `Papers.arxiv_2106_05206.witness3SatAssign`,
  `Papers.arxiv_2106_05206.witness3SatBadAssign`,
  `Papers.arxiv_2106_05206.isSignPolarity_witness3SatPolarity`,
  `Papers.arxiv_2106_05206.isUniformKSat_witness3SatEdges`,
  `Papers.arxiv_2106_05206.evalSatCNF_witness3SatAssign`,
  `Papers.arxiv_2106_05206.not_evalSatCNF_witness3SatBadAssign`,
  `Papers.arxiv_2106_05206.ncard_satSetA_witness3Sat`,
  `Papers.arxiv_2106_05206.nonempty_inter_witness3Sat`,
  `Papers.arxiv_2106_05206.doubleReflectDR_three_witness3Sat`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2106.05206v2`), Section 3
(``, subsection *Experiments with logical satisfiability*, lines 148–207):

- Lines 162–167 (continuous variable-consensus constraint $B$ and orthogonal projection $P_B$):
  `satSetB`, `satSubspaceB`, `convex_satSetB`, `isClosed_satSetB`, `nonempty_satSetB`, `incEdges`,
  `satProjB`, `satProjB_mem_satSetB`, `sub_satProjB_mem_orthogonal`, `isMetricProj_satProjB`,
  `nearestPts_satSetB_eq_singleton`.
- Lines 148–169 & 189–192 (exactness of $A \cap B$ for `\eqref{conj}`, $\mathrm{DR}_3[\delta]$
  fixed points, and constraint-error $\epsilon = \|P_A(x) - P_B(R_A(x))\|$ solution extraction):
  `embedSatAssign`, `extractSatAssign`, `nonempty_satSetA_inter_satSetB_iff`,
  `satAssignEquivInter`, `doubleReflectDR_sat_eq_self_of_mem_inter`,
  `doubleReflectDR_three_sat_embedSatAssign`, `proj_mem_sat_inter_of_constraintError_eq_zero`,
  `evalSatCNF_extractSatAssign_of_constraintError_eq_zero`,
  `exists_constraintError_sat_eq_zero_iff`,
  `exists_constraintError_satProjA_satProjB_eq_zero_iff`,
  `ae_existsUnique_nearestPts_satSetA_and_eq_satProjB`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2106_05206

open Finset Function Metric Set
open scoped RealInnerProductSpace

/-! ### Section 4: Continuous Variable-Consensus Constraint `satSetB` and Projection `satProjB` -/

section SatSetB

variable {C V : Type*}

/-- Continuous variable-consensus constraint set $B \subseteq \mathbb{R}^{|E|}$ requiring all edge
variables incident on the same Boolean variable $v \in V$ to share a common real value $\bar{x}_v$.
-/
def satSetB (E : Finset (C × V)) : Set (SatSearchSpace E) :=
  {x | ∀ v : V, ∃ xBar : ℝ, ∀ c : C, ∀ h : (c, v) ∈ E, x ⟨(c, v), h⟩ = xBar}

/-- Definitional unfolding of `satSetB`. -/
theorem satSetB_def (E : Finset (C × V)) :
    satSetB E =
      {x | ∀ v : V, ∃ xBar : ℝ, ∀ c : C, ∀ h : (c, v) ∈ E, x ⟨(c, v), h⟩ = xBar} := by rfl

@[simp, grind =]
theorem mem_satSetB_iff {E : Finset (C × V)} {x : SatSearchSpace E} :
    x ∈ satSetB E ↔ ∀ v : V, ∃ xBar : ℝ, ∀ c : C, ∀ h : (c, v) ∈ E, x ⟨(c, v), h⟩ = xBar := by
  rfl

/-- Pairwise edge characterization of `satSetB`: $x \in B$ iff $x_{e_1} = x_{e_2}$ whenever $e_1$
and $e_2$ are incident on the same variable vertex. -/
theorem mem_satSetB_iff_forall_eq {E : Finset (C × V)} {x : SatSearchSpace E} :
    x ∈ satSetB E ↔ ∀ e₁ e₂ : E, e₁.1.2 = e₂.1.2 → x e₁ = x e₂ := by
  classical
  constructor
  · rintro hx ⟨⟨c₁, v₁⟩, h₁⟩ ⟨⟨c₂, v₂⟩, h₂⟩ hv
    dsimp only at hv
    subst hv
    obtain ⟨xBar, hxBar⟩ := hx v₁
    rw [hxBar c₁ h₁, hxBar c₂ h₂]
  · intro hpair v
    by_cases hv : ∃ c : C, (c, v) ∈ E
    · exact ⟨x ⟨(hv.choose, v), hv.choose_spec⟩,
        fun c h ↦ hpair ⟨(c, v), h⟩ ⟨(hv.choose, v), hv.choose_spec⟩ rfl⟩
    · exact ⟨0, fun c h ↦ False.elim (hv ⟨c, h⟩)⟩

/-- Linear subspace of `SatSearchSpace E` whose underlying carrier is `satSetB E`. -/
def satSubspaceB (E : Finset (C × V)) : Submodule ℝ (SatSearchSpace E) where
  carrier := satSetB E
  zero_mem' := mem_satSetB_iff_forall_eq.mpr fun _ _ _ ↦ rfl
  add_mem' {x y} hx hy := mem_satSetB_iff_forall_eq.mpr fun e₁ e₂ hv ↦ by
    rw [PiLp.add_apply, PiLp.add_apply, mem_satSetB_iff_forall_eq.mp hx e₁ e₂ hv,
      mem_satSetB_iff_forall_eq.mp hy e₁ e₂ hv]
  smul_mem' r {x} hx := mem_satSetB_iff_forall_eq.mpr fun e₁ e₂ hv ↦ by
    rw [PiLp.smul_apply, PiLp.smul_apply, mem_satSetB_iff_forall_eq.mp hx e₁ e₂ hv]

@[simp] theorem coe_satSubspaceB (E : Finset (C × V)) :
    (satSubspaceB E : Set (SatSearchSpace E)) = satSetB E := by rfl

@[simp] theorem mem_satSubspaceB_iff {E : Finset (C × V)} {x : SatSearchSpace E} :
    x ∈ satSubspaceB E ↔ x ∈ satSetB E := by rfl

/-- The origin $0$ belongs to `satSetB E`. -/
theorem zero_mem_satSetB (E : Finset (C × V)) : (0 : SatSearchSpace E) ∈ satSetB E :=
  (satSubspaceB E).zero_mem

/-- The consensus constraint set `satSetB E` is nonempty. -/
theorem nonempty_satSetB (E : Finset (C × V)) : (satSetB E).Nonempty :=
  ⟨0, zero_mem_satSetB E⟩

/-- The consensus constraint set `satSetB E` is convex over $\mathbb{R}$. -/
theorem convex_satSetB (E : Finset (C × V)) : Convex ℝ (satSetB E) :=
  (satSubspaceB E).convex

/-- The consensus constraint set `satSetB E` is closed in `SatSearchSpace E`. -/
theorem isClosed_satSetB (E : Finset (C × V)) : IsClosed (satSetB E) :=
  (satSubspaceB E).isClosed_of_finiteDimensional

/-- Finset of attached edges $e' \in E$ incident on variable $v \in V$. -/
def incEdges [DecidableEq V] (E : Finset (C × V)) (v : V) : Finset E :=
  E.attach.filter (fun e' ↦ e'.1.2 = v)

/-- Definitional unfolding of `incEdges`. -/
theorem incEdges_def [DecidableEq V] (E : Finset (C × V)) (v : V) :
    incEdges E v = E.attach.filter (fun e' ↦ e'.1.2 = v) := by rfl

@[simp, grind =]
theorem mem_incEdges_iff [DecidableEq V] {E : Finset (C × V)} {v : V} {e' : E} :
    e' ∈ incEdges E v ↔ e'.1.2 = v := by simp [incEdges_def]

/-- Every edge `e : E` belongs to `incEdges E e.1.2`. -/
theorem self_mem_incEdges [DecidableEq V] {E : Finset (C × V)} (e : E) :
    e ∈ incEdges E e.1.2 :=
  mem_incEdges_iff.mpr rfl

/-- For every edge `e : E`, `incEdges E e.1.2` is nonempty. -/
theorem incEdges_nonempty_of_edge [DecidableEq V] {E : Finset (C × V)} (e : E) :
    (incEdges E e.1.2).Nonempty :=
  ⟨e, self_mem_incEdges e⟩

/-- Exact closed-form orthogonal projection `satProjB E` onto `satSetB E`, replacing each edge
coordinate $x_{c \to v}$ by the arithmetic mean of $x$ over all edges incident on $v$. -/
def satProjB [DecidableEq V] (E : Finset (C × V)) (x : SatSearchSpace E) : SatSearchSpace E :=
  WithLp.toLp 2 (fun e : E ↦ ((incEdges E e.1.2).card : ℝ)⁻¹ * ∑ e' ∈ incEdges E e.1.2, x e')

/-- Definitional unfolding of `satProjB`. -/
theorem satProjB_def [DecidableEq V] (E : Finset (C × V)) (x : SatSearchSpace E) :
    satProjB E x =
      WithLp.toLp 2
        (fun e : E ↦ ((incEdges E e.1.2).card : ℝ)⁻¹ * ∑ e' ∈ incEdges E e.1.2, x e') := by rfl

@[simp, grind =]
theorem satProjB_apply [DecidableEq V] (E : Finset (C × V)) (x : SatSearchSpace E) (e : E) :
    satProjB E x e = ((incEdges E e.1.2).card : ℝ)⁻¹ * ∑ e' ∈ incEdges E e.1.2, x e' := by rfl

/-- Every projected vector `satProjB E x` belongs to `satSetB E`. -/
theorem satProjB_mem_satSetB [DecidableEq V] (E : Finset (C × V)) (x : SatSearchSpace E) :
    satProjB E x ∈ satSetB E :=
  mem_satSetB_iff_forall_eq.mpr fun e₁ e₂ hv ↦ by
    rw [satProjB_apply, satProjB_apply, hv]

/-- Orthogonality of the residual: for every $x \in \mathbb{R}^{|E|}$,
$x - P_B(x) \in (\mathrm{satSubspaceB}\,E)^\perp$. -/
theorem sub_satProjB_mem_orthogonal [DecidableEq V] (E : Finset (C × V)) (x : SatSearchSpace E) :
    x - satProjB E x ∈ (satSubspaceB E)ᗮ := by
  classical
  refine (Submodule.mem_orthogonal' (satSubspaceB E) (x - satProjB E x)).mpr fun y hy ↦ ?_
  rw [PiLp.inner_apply]
  have hmaps : ∀ e ∈ (Finset.univ : Finset E), e.1.2 ∈ E.image Prod.snd :=
    fun e _ ↦ Finset.mem_image_of_mem Prod.snd e.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  obtain ⟨yBar, hyBar⟩ := mem_satSetB_iff.mp hy v
  have hfilt : Finset.univ.filter (fun e : E ↦ e.1.2 = v) = incEdges E v := by
    rw [incEdges_def, Finset.attach_eq_univ]
  rw [hfilt]
  rcases (incEdges E v).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Finset.sum_empty]
  · have hcard_ne : ((incEdges E v).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
    let m : ℝ := ((incEdges E v).card : ℝ)⁻¹ * ∑ e' ∈ incEdges E v, x e'
    have hterm : ∀ e ∈ incEdges E v, ⟪(x - satProjB E x) e, y e⟫ = yBar * (x e - m) := by
      intro e he
      rcases e with ⟨⟨c, v'⟩, h⟩
      have hv : v' = v := mem_incEdges_iff.mp he
      subst hv
      rw [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, satProjB_apply, hyBar c h]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul]
    have havg : ((incEdges E v).card : ℝ) * m = ∑ e' ∈ incEdges E v, x e' :=
      mul_inv_cancel_left₀ hcard_ne _
    rw [havg, sub_self, mul_zero]

private theorem satProjB_mem_and_sub_orthogonal [DecidableEq V] (E : Finset (C × V))
    (x : SatSearchSpace E) :
    satProjB E x ∈ ((satSubspaceB E).toAffineSubspace : Set (SatSearchSpace E)) ∧
      x - satProjB E x ∈ (satSubspaceB E).toAffineSubspace.directionᗮ := by
  rw [Submodule.coe_toAffineSubspace, coe_satSubspaceB, Submodule.toAffineSubspace_direction]
  exact ⟨satProjB_mem_satSetB E x, sub_satProjB_mem_orthogonal E x⟩

/-- `satProjB E` is a single-valued metric projection selector onto `satSetB E`. -/
theorem isMetricProj_satProjB [DecidableEq V] (E : Finset (C × V)) :
    VariationalAnalysis.IsMetricProj (satSetB E) (satProjB E) := by
  simpa only [Submodule.coe_toAffineSubspace, coe_satSubspaceB] using
    VariationalAnalysis.isMetricProj_affineSubspace_of_orthogonal
      (satProjB_mem_and_sub_orthogonal E)

/-- For every $x \in \mathbb{R}^{|E|}$, `satProjB E x` is the unique nearest point to $x$ in
`satSetB E`. -/
theorem nearestPts_satSetB_eq_singleton [DecidableEq V] (E : Finset (C × V))
    (x : SatSearchSpace E) :
    VariationalAnalysis.nearestPts (satSetB E) x = {satProjB E x} := by
  simpa only [Submodule.coe_toAffineSubspace, coe_satSubspaceB] using
    VariationalAnalysis.nearestPts_affineSubspace_eq_singleton
      (satProjB_mem_and_sub_orthogonal E) x

/-- `satProjB E` is firmly nonexpansive on `SatSearchSpace E`. -/
theorem isFirmlyNonexpansive_satProjB [DecidableEq V] (E : Finset (C × V)) :
    IsFirmlyNonexpansive (satProjB E) :=
  (isMetricProj_satProjB E).isFirmlyNonexpansive_of_convex (convex_satSetB E)

/-- `satProjB E` is $1$-Lipschitz on `SatSearchSpace E`. -/
theorem lipschitzWith_one_satProjB [DecidableEq V] (E : Finset (C × V)) :
    LipschitzWith 1 (satProjB E) :=
  (isMetricProj_satProjB E).lipschitzWith_one_of_convex (convex_satSetB E)

end SatSetB

/-! ### Section 5: Exact Feasibility, Assignment Bijection, and `DR_n[δ]` Certificates -/

section FeasibilityAndDR

variable {C V : Type*}

private theorem boolSign_decide_eq_one {t : ℝ} (ht : t = 1 ∨ t = -1) :
    boolSign (decide (t = 1)) = t := by
  rcases ht with rfl | rfl <;> norm_num

/-- Canonical embedding of a Boolean variable assignment $\sigma : V \to \mathrm{Bool}$ into
`SatSearchSpace E` setting $x_{c \to v} = \mathrm{boolSign}(\sigma(v))$. -/
def embedSatAssign (E : Finset (C × V)) (σ : V → Bool) : SatSearchSpace E :=
  WithLp.toLp 2 (fun e : E ↦ boolSign (σ e.1.2))

/-- Definitional unfolding of `embedSatAssign`. -/
theorem embedSatAssign_def (E : Finset (C × V)) (σ : V → Bool) :
    embedSatAssign E σ = WithLp.toLp 2 (fun e : E ↦ boolSign (σ e.1.2)) := by rfl

@[simp, grind =] theorem embedSatAssign_apply (E : Finset (C × V)) (σ : V → Bool) (e : E) :
    embedSatAssign E σ e = boolSign (σ e.1.2) := by rfl

/-- Every embedded Boolean assignment `embedSatAssign E σ` lies in the consensus set `satSetB E`. -/
theorem embedSatAssign_mem_satSetB (E : Finset (C × V)) (σ : V → Bool) :
    embedSatAssign E σ ∈ satSetB E := by
  rw [mem_satSetB_iff]
  intro v
  exact ⟨boolSign (σ v), fun c h ↦ embedSatAssign_apply E σ ⟨(c, v), h⟩⟩

/-- `embedSatAssign E σ` lies in `satSetA E polarity` if and only if $\sigma$ satisfies the CNF
formula `evalSatCNF E polarity σ`. -/
@[grind =] theorem embedSatAssign_mem_satSetA_iff {E : Finset (C × V)} {polarity : E → ℝ}
    {σ : V → Bool} : embedSatAssign E σ ∈ satSetA E polarity ↔ evalSatCNF E polarity σ := by
  rw [mem_satSetA_iff, evalSatCNF_iff]
  simp_rw [evalSatClause_iff, embedSatAssign_apply]
  exact and_iff_right (fun e : E ↦ boolSign_eq_one_or_neg_one (σ e.1.2))

/-- `embedSatAssign E σ` lies in `satSetA E polarity ∩ satSetB E` if and only if
`evalSatCNF E polarity σ`. -/
theorem embedSatAssign_mem_inter_iff {E : Finset (C × V)} {polarity : E → ℝ}
    {σ : V → Bool} :
    embedSatAssign E σ ∈ satSetA E polarity ∩ satSetB E ↔ evalSatCNF E polarity σ := by
  rw [Set.mem_inter_iff, embedSatAssign_mem_satSetA_iff]
  exact and_iff_left (embedSatAssign_mem_satSetB E σ)

/-- When every variable $v \in V$ occurs in at least one clause, `embedSatAssign E` is injective. -/
theorem embedSatAssign_injective {E : Finset (C × V)} (hV : ∀ v : V, ∃ c : C, (c, v) ∈ E) :
    Function.Injective (embedSatAssign E) := by
  intro σ₁ σ₂ h
  ext v
  obtain ⟨c, hcv⟩ := hV v
  exact boolSign_injective (congrArg (fun z : SatSearchSpace E ↦ z ⟨(c, v), hcv⟩) h)

/-- Extraction of a Boolean assignment $\sigma : V \to \mathrm{Bool}$ from an edge vector
$x \in \mathbb{R}^{|E|}$, reading $x_{c \to v} = 1$ on an arbitrary incident edge (defaulting to
`true` on isolated variables). -/
def extractSatAssign (E : Finset (C × V)) (x : SatSearchSpace E) (v : V) : Bool := by
  classical
  exact if h : ∃ c : C, (c, v) ∈ E then decide (x ⟨(h.choose, v), h.choose_spec⟩ = 1) else true

/-- Definitional unfolding of `extractSatAssign`. -/
theorem extractSatAssign_def (E : Finset (C × V)) (x : SatSearchSpace E) :
    extractSatAssign E x = fun v ↦ (by
      classical
      exact if h : ∃ c : C, (c, v) ∈ E then
        decide (x ⟨(h.choose, v), h.choose_spec⟩ = 1) else true) := by rfl

/-- For any $\pm 1$ vector $x \in B$, `boolSign (extractSatAssign E x e.1.2)` recovers $x_e$ on
every edge $e \in E$. -/
theorem boolSign_extractSatAssign_eq {E : Finset (C × V)} {x : SatSearchSpace E}
    (hxA : ∀ e : E, x e = 1 ∨ x e = -1) (hxB : x ∈ satSetB E) (e : E) :
    boolSign (extractSatAssign E x e.1.2) = x e := by
  classical
  rcases e with ⟨⟨c, v⟩, hcv⟩
  rw [extractSatAssign_def]
  dsimp only
  split_ifs with hex
  · have hcons : x ⟨(hex.choose, v), hex.choose_spec⟩ = x ⟨(c, v), hcv⟩ :=
      mem_satSetB_iff_forall_eq.mp hxB ⟨(hex.choose, v), hex.choose_spec⟩ ⟨(c, v), hcv⟩ rfl
    rw [hcons]
    exact boolSign_decide_eq_one (hxA ⟨(c, v), hcv⟩)
  · exact False.elim (hex ⟨c, hcv⟩)

/-- Embedding `extractSatAssign E x` recovers any feasible vector
$x \in \mathrm{satSetA}\,E\,\mathrm{polarity} \cap \mathrm{satSetB}\,E$. -/
theorem embedSatAssign_extractSatAssign {E : Finset (C × V)} {polarity : E → ℝ}
    {x : SatSearchSpace E} (hx : x ∈ satSetA E polarity ∩ satSetB E) :
    embedSatAssign E (extractSatAssign E x) = x := by
  ext e
  exact boolSign_extractSatAssign_eq (mem_satSetA_iff.mp hx.1).1 hx.2 e

/-- Every feasible vector $x \in \mathrm{satSetA}\,E\,\mathrm{polarity} \cap \mathrm{satSetB}\,E$
extracts to a satisfying Boolean assignment `extractSatAssign E x`. -/
theorem evalSatCNF_extractSatAssign {E : Finset (C × V)} {polarity : E → ℝ}
    {x : SatSearchSpace E} (hx : x ∈ satSetA E polarity ∩ satSetB E) :
    evalSatCNF E polarity (extractSatAssign E x) := by
  rwa [← embedSatAssign_mem_inter_iff, embedSatAssign_extractSatAssign hx]

/-- When every variable $v \in V$ occurs in at least one clause, `extractSatAssign E` is a left
inverse to `embedSatAssign E`. -/
theorem extractSatAssign_embedSatAssign {E : Finset (C × V)} (hV : ∀ v : V, ∃ c : C, (c, v) ∈ E)
    (σ : V → Bool) : extractSatAssign E (embedSatAssign E σ) = σ := by
  classical
  ext v
  rw [extractSatAssign_def]
  dsimp only
  split_ifs with hex
  · rw [embedSatAssign_apply]
    cases hσ : σ v <;> norm_num
  · exact False.elim (hex (hV v))

/-- **Exact Divide-and-Concur Feasibility Equivalence**: the intersection
`satSetA E polarity ∩ satSetB E` is nonempty if and only if the CNF instance is satisfiable. -/
theorem nonempty_satSetA_inter_satSetB_iff {E : Finset (C × V)} {polarity : E → ℝ} :
    (satSetA E polarity ∩ satSetB E).Nonempty ↔ IsSatisfiableSatCNF E polarity := by
  rw [isSatisfiableSatCNF_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨extractSatAssign E x, evalSatCNF_extractSatAssign hx⟩,
    fun ⟨σ, hσ⟩ ↦ ⟨embedSatAssign E σ, embedSatAssign_mem_inter_iff.mpr hσ⟩⟩

/-- Explicit bijection between satisfying Boolean assignments $\sigma : V \to \mathrm{Bool}$ and
divide-and-concur feasible vectors in `satSetA E polarity ∩ satSetB E` when every variable occurs
in at least one clause. -/
def satAssignEquivInter (E : Finset (C × V)) (polarity : E → ℝ)
    (hV : ∀ v : V, ∃ c : C, (c, v) ∈ E) :
    {σ : V → Bool // evalSatCNF E polarity σ} ≃ ↑(satSetA E polarity ∩ satSetB E) where
  toFun σ := ⟨embedSatAssign E σ.1, embedSatAssign_mem_inter_iff.mpr σ.2⟩
  invFun x := ⟨extractSatAssign E x.1, evalSatCNF_extractSatAssign x.2⟩
  left_inv σ := Subtype.ext (extractSatAssign_embedSatAssign hV σ.1)
  right_inv x := Subtype.ext (embedSatAssign_extractSatAssign x.2)

@[simp] theorem satAssignEquivInter_apply (E : Finset (C × V)) (polarity : E → ℝ)
    (hV : ∀ v : V, ∃ c : C, (c, v) ∈ E) (σ : {σ : V → Bool // evalSatCNF E polarity σ}) :
    (satAssignEquivInter E polarity hV σ : SatSearchSpace E) = embedSatAssign E σ.1 := by rfl

@[simp] theorem satAssignEquivInter_symm_apply (E : Finset (C × V)) (polarity : E → ℝ)
    (hV : ∀ v : V, ∃ c : C, (c, v) ∈ E) (x : ↑(satSetA E polarity ∩ satSetB E)) :
    (satAssignEquivInter E polarity hV).symm x =
      ⟨extractSatAssign E x.1, evalSatCNF_extractSatAssign x.2⟩ := by rfl

/-- When every variable occurs in at least one clause, the number of feasible vectors in
`satSetA E polarity ∩ satSetB E` equals the number of satisfying Boolean assignments. -/
theorem ncard_satSetA_inter_satSetB {E : Finset (C × V)} {polarity : E → ℝ}
    (hV : ∀ v : V, ∃ c : C, (c, v) ∈ E) :
    (satSetA E polarity ∩ satSetB E).ncard = {σ : V → Bool | evalSatCNF E polarity σ}.ncard := by
  simp only [Set.ncard_def]
  exact Nat.card_congr (satAssignEquivInter E polarity hV).symm

section WithProjB

variable [DecidableEq V]

/-- Every divide-and-concur feasible vector $x \in A \cap B$ is a fixed point of
`doubleReflectDR n δ P_A (satProjB E)` for any metric projection selector $P_A$ onto `satSetA`. -/
theorem doubleReflectDR_sat_eq_self_of_mem_inter (n : ℕ) (δ : ℝ) {E : Finset (C × V)}
    {polarity : E → ℝ} {P_A : SatSearchSpace E → SatSearchSpace E}
    (hPA : VariationalAnalysis.IsMetricProj (satSetA E polarity) P_A)
    {x : SatSearchSpace E} (hx : x ∈ satSetA E polarity ∩ satSetB E) :
    doubleReflectDR n δ P_A (satProjB E) x = x :=
  doubleReflectDR_eq_self_of_mem_inter n δ hPA (isMetricProj_satProjB E) hx

/-- Every embedded satisfying assignment `embedSatAssign E σ` is fixed by
`doubleReflectDR n δ P_A (satProjB E)`. -/
theorem doubleReflectDR_sat_embedSatAssign (n : ℕ) (δ : ℝ) {E : Finset (C × V)}
    {polarity : E → ℝ} {P_A : SatSearchSpace E → SatSearchSpace E}
    (hPA : VariationalAnalysis.IsMetricProj (satSetA E polarity) P_A)
    {σ : V → Bool} (hσ : evalSatCNF E polarity σ) :
    doubleReflectDR n δ P_A (satProjB E) (embedSatAssign E σ) = embedSatAssign E σ :=
  doubleReflectDR_sat_eq_self_of_mem_inter n δ hPA (embedSatAssign_mem_inter_iff.mpr hσ)

/-- Specialization to $\mathrm{DR}_3[\delta]$ ($n = 3$ double reflections): every satisfying
assignment `embedSatAssign E σ` is a fixed point for every $\delta \in \mathbb{R}$. -/
theorem doubleReflectDR_three_sat_embedSatAssign (δ : ℝ) {E : Finset (C × V)}
    {polarity : E → ℝ} {P_A : SatSearchSpace E → SatSearchSpace E}
    (hPA : VariationalAnalysis.IsMetricProj (satSetA E polarity) P_A)
    {σ : V → Bool} (hσ : evalSatCNF E polarity σ) :
    doubleReflectDR 3 δ P_A (satProjB E) (embedSatAssign E σ) = embedSatAssign E σ :=
  doubleReflectDR_sat_embedSatAssign 3 δ hPA hσ

/-- Every divide-and-concur feasible vector $x \in A \cap B$ is a fixed point of
`genDouglasRachford β P_A (satProjB E)`. -/
theorem genDouglasRachford_sat_eq_self_of_mem_inter (β : ℝ) {E : Finset (C × V)}
    {polarity : E → ℝ} {P_A : SatSearchSpace E → SatSearchSpace E}
    (hPA : VariationalAnalysis.IsMetricProj (satSetA E polarity) P_A)
    {x : SatSearchSpace E} (hx : x ∈ satSetA E polarity ∩ satSetB E) :
    genDouglasRachford β P_A (satProjB E) x = x :=
  genDouglasRachford_eq_self_of_mem_inter β hPA (isMetricProj_satProjB E) hx

/-- Every divide-and-concur feasible vector $x \in A \cap B$ has vanishing Douglas–Rachford
constraint error `constraintError P_A (satProjB E) x = 0`. -/
theorem constraintError_sat_eq_zero_of_mem_inter {E : Finset (C × V)} {polarity : E → ℝ}
    {P_A : SatSearchSpace E → SatSearchSpace E}
    (hPA : VariationalAnalysis.IsMetricProj (satSetA E polarity) P_A)
    {x : SatSearchSpace E} (hx : x ∈ satSetA E polarity ∩ satSetB E) :
    constraintError P_A (satProjB E) x = 0 :=
  constraintError_eq_zero_of_mem_inter hPA (isMetricProj_satProjB E) hx

/-- Any iterate $x \in \mathbb{R}^{|E|}$ with `constraintError P_A (satProjB E) x = 0` projects via
$P_A$ into `satSetA E polarity ∩ satSetB E`. -/
theorem proj_mem_sat_inter_of_constraintError_eq_zero {E : Finset (C × V)} {polarity : E → ℝ}
    {P_A : SatSearchSpace E → SatSearchSpace E}
    (hPA : VariationalAnalysis.IsMetricProj (satSetA E polarity) P_A)
    {x : SatSearchSpace E} (herr : constraintError P_A (satProjB E) x = 0) :
    P_A x ∈ satSetA E polarity ∩ satSetB E :=
  mem_inter_of_constraintError_eq_zero_of_isMetricProj hPA (isMetricProj_satProjB E) herr

/-- **Constraint-Error Solution Certificate**: any iterate $x \in \mathbb{R}^{|E|}$ achieving
`constraintError P_A (satProjB E) x = 0` yields a satisfying Boolean assignment
`extractSatAssign E (P_A x)`. -/
theorem evalSatCNF_extractSatAssign_of_constraintError_eq_zero {E : Finset (C × V)}
    {polarity : E → ℝ} {P_A : SatSearchSpace E → SatSearchSpace E}
    (hPA : VariationalAnalysis.IsMetricProj (satSetA E polarity) P_A)
    {x : SatSearchSpace E} (herr : constraintError P_A (satProjB E) x = 0) :
    evalSatCNF E polarity (extractSatAssign E (P_A x)) :=
  evalSatCNF_extractSatAssign (proj_mem_sat_inter_of_constraintError_eq_zero hPA herr)

/-- Two-way characterization of CNF satisfiability by existence of a zero-constraint-error point
for `(P_A, satProjB E)`. -/
theorem exists_constraintError_sat_eq_zero_iff {E : Finset (C × V)} {polarity : E → ℝ}
    {P_A : SatSearchSpace E → SatSearchSpace E}
    (hPA : VariationalAnalysis.IsMetricProj (satSetA E polarity) P_A) :
    (∃ x : SatSearchSpace E, constraintError P_A (satProjB E) x = 0) ↔
      IsSatisfiableSatCNF E polarity := by
  rw [isSatisfiableSatCNF_iff]
  constructor
  · rintro ⟨x, herr⟩
    exact ⟨extractSatAssign E (P_A x),
      evalSatCNF_extractSatAssign_of_constraintError_eq_zero hPA herr⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨embedSatAssign E σ,
      constraintError_sat_eq_zero_of_mem_inter hPA (embedSatAssign_mem_inter_iff.mpr hσ)⟩

/-- Closed-form constraint-error characterization of CNF satisfiability using the explicit
projections `(satProjA E polarity, satProjB E)`. -/
theorem exists_constraintError_satProjA_satProjB_eq_zero_iff [DecidableEq C]
    {E : Finset (C × V)} {polarity : E → ℝ} (hp : IsSignPolarity polarity)
    (hE : ∀ c : C, ∃ v : V, (c, v) ∈ E) :
    (∃ x : SatSearchSpace E, constraintError (satProjA E polarity) (satProjB E) x = 0) ↔
      IsSatisfiableSatCNF E polarity :=
  exists_constraintError_sat_eq_zero_iff (isMetricProj_satProjA hp hE)

/-- For $\beta \ne 0$, any fixed point $x$ of `genDouglasRachford β P_A (satProjB E)` extracts via
`extractSatAssign E (P_A x)` to a satisfying Boolean assignment. -/
theorem evalSatCNF_extractSatAssign_of_isFixedPt_genDouglasRachford {β : ℝ} (hβ : β ≠ 0)
    {E : Finset (C × V)} {polarity : E → ℝ} {P_A : SatSearchSpace E → SatSearchSpace E}
    (hPA : VariationalAnalysis.IsMetricProj (satSetA E polarity) P_A) {x : SatSearchSpace E}
    (hfix : Function.IsFixedPt (genDouglasRachford β P_A (satProjB E)) x) :
    evalSatCNF E polarity (extractSatAssign E (P_A x)) :=
  evalSatCNF_extractSatAssign
    (mem_inter_of_isFixedPt_genDouglasRachford_of_isMetricProj hβ hPA (isMetricProj_satProjB E)
      hfix)

/-- For $\beta \ne 0$, `genDouglasRachford β P_A (satProjB E)` admits a fixed point if and only if
the CNF instance is satisfiable. -/
theorem exists_isFixedPt_genDouglasRachford_sat_iff {β : ℝ} (hβ : β ≠ 0)
    {E : Finset (C × V)} {polarity : E → ℝ} {P_A : SatSearchSpace E → SatSearchSpace E}
    (hPA : VariationalAnalysis.IsMetricProj (satSetA E polarity) P_A) :
    (∃ x : SatSearchSpace E, Function.IsFixedPt (genDouglasRachford β P_A (satProjB E)) x) ↔
      IsSatisfiableSatCNF E polarity := by
  rw [isSatisfiableSatCNF_iff]
  constructor
  · rintro ⟨x, hfix⟩
    exact ⟨extractSatAssign E (P_A x),
      evalSatCNF_extractSatAssign_of_isFixedPt_genDouglasRachford hβ hPA hfix⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨embedSatAssign E σ,
      genDouglasRachford_sat_eq_self_of_mem_inter β hPA (embedSatAssign_mem_inter_iff.mpr hσ)⟩

/-- Almost-everywhere nearest-point uniqueness on `SatSearchSpace E` for `(satSetA, satSetB)`:
with respect to any additive Haar measure $\mu$, `nearestPts (satSetA E polarity) x` is a singleton
$\mu$-almost everywhere while `nearestPts (satSetB E) x = {satProjB E x}` holds everywhere. -/
theorem ae_existsUnique_nearestPts_satSetA_and_eq_satProjB {E : Finset (C × V)}
    [MeasurableSpace (SatSearchSpace E)] [BorelSpace (SatSearchSpace E)]
    {polarity : E → ℝ} (hp : IsSignPolarity polarity) (hE : ∀ c : C, ∃ v : V, (c, v) ∈ E)
    (μ : MeasureTheory.Measure (SatSearchSpace E)) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ, (∃! a, a ∈ VariationalAnalysis.nearestPts (satSetA E polarity) x) ∧
      VariationalAnalysis.nearestPts (satSetB E) x = {satProjB E x} := by
  filter_upwards [VariationalAnalysis.ae_existsUnique_mem_nearestPts_of_isClosed
    ((nonempty_satSetA_iff hp).mpr hE) (isClosed_satSetA E polarity) μ] with x hx
  exact ⟨hx, nearestPts_satSetB_eq_singleton E x⟩

end WithProjB

end FeasibilityAndDR

/-! ### Section 6: Concrete Satisfiable $3$-SAT Intended-Domain Witness -/

section Witness3Sat

/-- Complete $2 \times 3$ bipartite clause–variable edge set on $2$ clauses and $3$ variables, so
each clause has width $3$ and $|E| = 6$. -/
def witness3SatEdges : Finset (Fin 2 × Fin 3) := Finset.univ

/-- Mixed $\pm 1$ polarity assignment on `witness3SatEdges` encoding the two-$3$-clause CNF
$(x_0 \lor \lnot x_1 \lor x_2) \land (\lnot x_0 \lor x_1 \lor \lnot x_2)$. -/
def witness3SatPolarity (e : witness3SatEdges) : ℝ :=
  if e.1.1 = 0 then (if e.1.2 = 1 then -1 else 1)
  else (if e.1.2 = 1 then 1 else -1)

/-- Concrete satisfying Boolean assignment $(x_0, x_1, x_2) = (\mathrm{true}, \mathrm{true},
\mathrm{false})$ for `(witness3SatEdges, witness3SatPolarity)`. -/
def witness3SatAssign : Fin 3 → Bool := ![true, true, false]

/-- Concrete falsifying Boolean assignment $(x_0, x_1, x_2) = (\mathrm{false}, \mathrm{true},
\mathrm{false})$ failing clause $0$ of `(witness3SatEdges, witness3SatPolarity)`. -/
def witness3SatBadAssign : Fin 3 → Bool := ![false, true, false]

/-- `witness3SatPolarity` takes values in $\{1, -1\}$. -/
theorem isSignPolarity_witness3SatPolarity : IsSignPolarity witness3SatPolarity := by
  rw [isSignPolarity_iff]
  rintro ⟨⟨c, v⟩, _⟩
  fin_cases c <;> fin_cases v <;> simp [witness3SatPolarity]

/-- Every clause of `witness3SatPolarity` contains both $+1$ and $-1$ literal polarities. -/
theorem witness3SatPolarity_mixed (c : Fin 2) :
    (∃ e ∈ clauseEdges witness3SatEdges c, witness3SatPolarity e = 1) ∧
      (∃ e ∈ clauseEdges witness3SatEdges c, witness3SatPolarity e = -1) := by
  fin_cases c
  · exact ⟨⟨⟨(0, 0), Finset.mem_univ _⟩, by simp, by norm_num [witness3SatPolarity]⟩,
      ⟨⟨(0, 1), Finset.mem_univ _⟩, by simp, by norm_num [witness3SatPolarity]⟩⟩
  · exact ⟨⟨⟨(1, 1), Finset.mem_univ _⟩, by simp, by norm_num [witness3SatPolarity]⟩,
      ⟨⟨(1, 0), Finset.mem_univ _⟩, by simp, by norm_num [witness3SatPolarity]⟩⟩

/-- `witness3SatEdges` is a uniform $3$-SAT instance (`|E_c| = 3` for every clause $c$). -/
theorem isUniformKSat_witness3SatEdges : IsUniformKSat 3 witness3SatEdges := by
  rw [isUniformKSat_iff]
  intro c
  fin_cases c <;> decide

/-- `witness3SatAssign` satisfies every clause of `(witness3SatEdges, witness3SatPolarity)`. -/
theorem evalSatCNF_witness3SatAssign :
    evalSatCNF witness3SatEdges witness3SatPolarity witness3SatAssign := by
  rw [evalSatCNF_iff]
  intro c
  fin_cases c <;> rw [evalSatClause_iff]
  · exact ⟨0, Finset.mem_univ _, by norm_num [witness3SatPolarity, witness3SatAssign]⟩
  · exact ⟨1, Finset.mem_univ _, by norm_num [witness3SatPolarity, witness3SatAssign]⟩

/-- `witness3SatBadAssign` does not satisfy `(witness3SatEdges, witness3SatPolarity)`, witnessing
non-tautological structure of the $3$-SAT instance. -/
theorem not_evalSatCNF_witness3SatBadAssign :
    ¬ evalSatCNF witness3SatEdges witness3SatPolarity witness3SatBadAssign := by
  rw [evalSatCNF_iff]
  intro hsat
  have h0 := hsat 0
  rw [evalSatClause_iff] at h0
  obtain ⟨v, _, hv⟩ := h0
  fin_cases v <;> norm_num [witness3SatPolarity, witness3SatBadAssign] at hv

/-- The concrete $3$-SAT instance `(witness3SatEdges, witness3SatPolarity)` is satisfiable. -/
theorem isSatisfiableSatCNF_witness3Sat :
    IsSatisfiableSatCNF witness3SatEdges witness3SatPolarity :=
  isSatisfiableSatCNF_iff.mpr ⟨witness3SatAssign, evalSatCNF_witness3SatAssign⟩

/-- Exact $3$-SAT cardinality `(satSetA witness3SatEdges witness3SatPolarity).ncard = 7 ^ |C| = 49`.
-/
theorem ncard_satSetA_witness3Sat :
    (satSetA witness3SatEdges witness3SatPolarity).ncard = 7 ^ Fintype.card (Fin 2) ∧
      (satSetA witness3SatEdges witness3SatPolarity).ncard = 49 := by
  have hcard := ncard_satSetA_three_sat isSignPolarity_witness3SatPolarity
    isUniformKSat_witness3SatEdges
  refine ⟨hcard, ?_⟩
  rw [hcard]
  norm_num

/-- The divide-and-concur feasible intersection `satSetA ∩ satSetB` is nonempty on the concrete
$3$-SAT witness. -/
theorem nonempty_inter_witness3Sat :
    (satSetA witness3SatEdges witness3SatPolarity ∩ satSetB witness3SatEdges).Nonempty :=
  nonempty_satSetA_inter_satSetB_iff.mpr isSatisfiableSatCNF_witness3Sat

/-- Root-mean-square Euclidean norm $\|x^*\| = \sqrt{6}$ of the embedded $3$-SAT solution. -/
theorem norm_embedSatAssign_witness3Sat :
    ‖embedSatAssign witness3SatEdges witness3SatAssign‖ = √6 := by
  have hmem : embedSatAssign witness3SatEdges witness3SatAssign ∈
      satSetA witness3SatEdges witness3SatPolarity :=
    embedSatAssign_mem_satSetA_iff.mpr evalSatCNF_witness3SatAssign
  have hcard : (witness3SatEdges.card : ℝ) = 6 := by
    have hc : witness3SatEdges.card = 6 := by decide
    exact_mod_cast hc
  rw [norm_of_mem_satSetA hmem, hcard]

/-- For every $\delta \in \mathbb{R}$, the embedded $3$-SAT assignment is a fixed point of
$\mathrm{DR}_3[\delta]$ under the explicit projections `(satProjA, satProjB)` with zero constraint
error. -/
theorem doubleReflectDR_three_witness3Sat (δ : ℝ) :
    let P_A := satProjA witness3SatEdges witness3SatPolarity
    let P_B := satProjB witness3SatEdges
    let xStar := embedSatAssign witness3SatEdges witness3SatAssign
    doubleReflectDR 3 δ P_A P_B xStar = xStar ∧ constraintError P_A P_B xStar = 0 := by
  have hE : ∀ c : Fin 2, ∃ v : Fin 3, (c, v) ∈ witness3SatEdges :=
    fun c ↦ ⟨0, Finset.mem_univ (c, 0)⟩
  have hPA := isMetricProj_satProjA isSignPolarity_witness3SatPolarity hE
  refine ⟨doubleReflectDR_three_sat_embedSatAssign δ hPA evalSatCNF_witness3SatAssign,
    constraintError_sat_eq_zero_of_mem_inter hPA
      (embedSatAssign_mem_inter_iff.mpr evalSatCNF_witness3SatAssign)⟩

end Witness3Sat

end Papers.arxiv_2106_05206
