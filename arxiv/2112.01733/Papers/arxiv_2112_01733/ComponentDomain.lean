/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bianchi, Alberto G. Setti, Radosław
   K. Wojciechowski, "The generalized porous medium equation on graphs: existence and uniqueness
   of solutions with $$\ell ^1$$ data", arXiv:2112.01733, https://arxiv.org/abs/2112.01733, DOI:
   https://doi.org/10.1007/s00526-022-02249-w. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01733.RangeCondition

/-!
# Connected-Component Gluing and Theorem 1 (Step V & `\label{thm:main1}`)

Formalizes Section 4.1 Step V (`lines 1667–1720`) and Section 1 Theorem 1 (`\label{thm:main1}`,
`lines 313–330`) of Davide Bianchi, Alberto G. Setti, and Radosław K. Wojciechowski, *The
generalized porous medium equation on graphs: existence and uniqueness of solutions with $\ell^1$
data* (`arXiv:2112.01733v2`).

Removing the connectedness hypothesis of `RangeCondition.lean` (without requiring `Countable X`,
since each connected component is automatically countable by `GPME.countable_of_connected`), we
decompose an arbitrary weighted graph $(X, w, \kappa, \mu)$ into the connected components $C$ of
`supportGraph w hw`. Each component's vertex set `C.supp` carries an induced connected graph with
canonical fixed exhaustion `compExhaustion hw C` and ultrafilter domain `compOmega`. We define
the global dense domain
$$
\Omega = \bigl\{ u \in \mathrm{dom}(\mathcal{L}) \mid \forall C,\ \boldsymbol{\pi}_C u \in
\Omega_C \bigr\}
$$
and establish:
1. Density $\overline{\Omega} = \ell^1(X, \mu)$ and accretivity of $\mathcal{L}|_\Omega$.
2. Signed resolvent surjectivity on $\ell^{1, \pm}(X, \mu)$ with contractivity
   $\|u\|_1 \le \|g\|_1$.
3. Componentwise gluing when each component independently satisfies sign definiteness, `(H1)`,
   `(H2)`, or `(H3)` (`lines 1717–1720`).
4. Global $m$-accretivity of $\mathcal{L}|_\Omega$ under `(H1)`, `(H2)`, or `(H3)` (`thm:main1`).

## Main declarations

- **Connected-component restrictions & exhaustions**:
  `GPME.weight_eq_zero_of_connectedComponentMk_ne`, `GPME.connected_supportGraph_component`,
  `GPME.compExhaustion`, `GPME.isFiniteExhaustion_compExhaustion`, `GPME.compOmega`,
  `GPME.restrictWeightedLp`.
- **Global dense domain $\Omega$ (`Step V`)**: `GPME.gpmeMainOmega`,
  `GPME.gpmeMainOmega_subset_inGpmeDomain`, `GPME.ofFinsupp_mem_gpmeMainOmega`,
  `GPME.closure_gpmeMainOmega_eq_univ`, `GPME.isAccretive_gpmePartialOp_mainOmega`.
- **Componentwise & global range conditions and Theorem 1 (`\label{thm:main1}`)**:
  `GPME.existsUnique_gpmeMainOmega_solve_of_component_sol`,
  `GPME.existsUnique_gpmeMainOmega_solve_of_componentwise`,
  `GPME.existsUnique_gpmeMainOmega_solve_signed`,
  `GPME.existsUnique_gpmeMainOmega_solve_nonneg`,
  `GPME.existsUnique_gpmeMainOmega_solve_nonpos`,
  `GPME.hasRangeConditionOn_gpmeMainOmega_nonnegCone`,
  `GPME.hasRangeConditionOn_gpmeMainOmega_nonposCone`,
  `GPME.existsUnique_gpmeMainOmega_solve_of_locallyFinite`,
  `GPME.existsUnique_gpmeMainOmega_solve_of_measureLowerBound`,
  `GPME.existsUnique_gpmeMainOmega_solve_of_bddDeg_nemytskii`,
  `GPME.isMAccretive_gpmePartialOp_mainOmega_of_H1_or_H2_or_H3`,
  `GPME.thm_main1`.
- **Positive and negative witnesses**: `GPME.natRay_thm_main1_witness`,
  `GPME.disjointMixed_componentwise_witness`, `GPME.starGeom_fails_H1_H2_H3_witness`.

## Source correspondence

- `GPMEgraphs_REVISED-FINAL.tex` (`arXiv:2112.01733v2`):
  - Section 4.1 Step V (`lines 1667–1714`) & mixed-component Remark (`lines 1717–1720`):
    `GPME.gpmeMainOmega`, `GPME.closure_gpmeMainOmega_eq_univ`,
    `GPME.isAccretive_gpmePartialOp_mainOmega`,
    `GPME.existsUnique_gpmeMainOmega_solve_of_component_sol`,
    `GPME.existsUnique_gpmeMainOmega_solve_of_componentwise`.
  - Section 1 Theorem 1 (`\label{thm:main1}`, `lines 313–330`): `GPME.thm_main1`,
    `GPME.isMAccretive_gpmePartialOp_mainOmega_of_H1_or_H2_or_H3`.

## References

- D. Bianchi, A. G. Setti, and R. K. Wojciechowski, *The generalized porous medium equation on
  graphs: existence and uniqueness of solutions with $\ell^1$ data*, Calc. Var. Partial
  Differential Equations 61 (2022), Art. 171, `arXiv:2112.01733v2`.
-/

@[expose] public section

open WeightedGraph SimpleGraph
open scoped ENNReal Topology

namespace Papers.arxiv_2112_01733.GPME

/-! ### Connected Components and Induced Subgraphs -/

section ConnectedComponents

variable {X : Type*} {w : X → X → ℝ}

/-- Weights vanish between vertices in distinct connected components of `supportGraph w hw`. -/
theorem weight_eq_zero_of_connectedComponentMk_ne (hw : IsGraphWeight w) {x y : X}
    (h : (supportGraph w hw).connectedComponentMk x ≠
      (supportGraph w hw).connectedComponentMk y) : w x y = 0 := by
  by_contra hne
  have hpos : 0 < w x y := lt_of_le_of_ne (hw.nonneg x y) (Ne.symm hne)
  exact h (ConnectedComponent.connectedComponentMk_eq_of_adj ((supportGraph_adj w hw x y).mpr hpos))

/-- Weights vanish between `x ∈ C.supp` and `y ∉ C.supp` for a connected component `C`. -/
theorem weight_eq_zero_of_mem_notMem (hw : IsGraphWeight w)
    {C : (supportGraph w hw).ConnectedComponent} {x y : X} (hx : x ∈ C.supp) (hy : y ∉ C.supp) :
    w x y = 0 := by
  refine weight_eq_zero_of_connectedComponentMk_ne hw ?_
  rw [ConnectedComponent.mem_supp_iff] at hx hy
  rw [hx]
  exact Ne.symm hy

/-- The induced support graph on any connected component `C.supp` is connected. -/
theorem connected_supportGraph_component (hw : IsGraphWeight w)
    (C : (supportGraph w hw).ConnectedComponent) :
    (supportGraph (fun a b : C.supp ↦ w a b) (isGraphWeight_restrict hw C.supp)).Connected := by
  obtain ⟨x₀, hx₀⟩ := C.nonempty_supp
  let G := supportGraph (fun a b : C.supp ↦ w a b) (isGraphWeight_restrict hw C.supp)
  let hhom : C.toSimpleGraph →g G :=
    { toFun := id
      map_rel' := fun {_ _} h ↦ by
        change 0 < w _ _
        simpa [ConnectedComponent.toSimpleGraph, supportGraph_adj] using h }
  exact G.connected_iff_exists_forall_reachable.mpr
    ⟨⟨x₀, hx₀⟩, fun b ↦ (C.reachable_toSimpleGraph hx₀ b.2).map hhom⟩

/-- Canonical finite exhaustion of the connected component `C.supp`, chosen purely from
`(w, hw, C)` and independent of forcing `g` and resolvent step `λ`. -/
noncomputable def compExhaustion (hw : IsGraphWeight w)
    (C : (supportGraph w hw).ConnectedComponent) : ℕ → Set C.supp :=
  Classical.choose
    (exists_isFiniteExhaustion_of_connected (isGraphWeight_restrict hw C.supp)
      (connected_supportGraph_component hw C))

/-- The canonical exhaustion `compExhaustion hw C` is a finite exhaustion of `C.supp`. -/
lemma isFiniteExhaustion_compExhaustion (hw : IsGraphWeight w)
    (C : (supportGraph w hw).ConnectedComponent) :
    IsFiniteExhaustion (compExhaustion hw C) :=
  Classical.choose_spec
    (exists_isFiniteExhaustion_of_connected (isGraphWeight_restrict hw C.supp)
      (connected_supportGraph_component hw C))

/-- Component approximating domain $\Omega_C \subseteq \ell^1(C, \mu|_C)$ built from
`gpmeUltrafilter` and `compExhaustion hw C`. -/
noncomputable def compOmega (hw : IsGraphWeight w) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x)
    (φ : ℝ → ℝ) (C : (supportGraph w hw).ConnectedComponent) :
    Set (WeightedLp (fun a : C.supp ↦ μ a) (fun a : C.supp ↦ hμ a) 1) :=
  gpmeOmegaFilter (fun a b : C.supp ↦ w a b) (fun a : C.supp ↦ κ a) (fun a : C.supp ↦ μ a)
    (fun a : C.supp ↦ hμ a) φ (gpmeUltrafilter : Filter ℕ) (compExhaustion hw C)
    (isFiniteExhaustion_compExhaustion hw C).1

lemma compOmega_def (hw : IsGraphWeight w) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ)
    (C : (supportGraph w hw).ConnectedComponent) :
    compOmega hw κ μ hμ φ C =
      gpmeOmegaFilter (fun a b : C.supp ↦ w a b) (fun a : C.supp ↦ κ a) (fun a : C.supp ↦ μ a)
        (fun a : C.supp ↦ hμ a) φ (gpmeUltrafilter : Filter ℕ) (compExhaustion hw C)
        (isFiniteExhaustion_compExhaustion hw C).1 := rfl

@[simp, grind =]
lemma mem_compOmega_iff {hw : IsGraphWeight w} {κ μ : X → ℝ} {hμ : ∀ x, 0 < μ x} {φ : ℝ → ℝ}
    {C : (supportGraph w hw).ConnectedComponent}
    {u : WeightedLp (fun a : C.supp ↦ μ a) (fun a : C.supp ↦ hμ a) 1} :
    u ∈ compOmega hw κ μ hμ φ C ↔
      u ∈ gpmeOmegaFilter (fun a b : C.supp ↦ w a b) (fun a : C.supp ↦ κ a) (fun a : C.supp ↦ μ a)
        (fun a : C.supp ↦ hμ a) φ (gpmeUltrafilter : Filter ℕ) (compExhaustion hw C)
        (isFiniteExhaustion_compExhaustion hw C).1 := Iff.rfl

end ConnectedComponents

/-! ### Restriction of $\ell^1(X, \mu)$ Functions and Operators to Subsets & Components -/

section ComponentRestriction

variable {X : Type*}

/-- Restriction of any $\ell^1(X, \mu)$ function to a subset $A \subseteq X$ belongs to
$\ell^1(A, \mu|_A)$. -/
lemma memWeightedLp_one_restrictToSet {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) (A : Set X)
    (u : WeightedLp μ hμ 1) :
    MemWeightedLp (fun a : A ↦ μ a) 1 (restrictToSet A u) := by
  rw [memWeightedLp_one_iff (fun a : A ↦ hμ a)]
  exact u.summable_abs_mul.comp_injective Subtype.val_injective

/-- Continuous linear restriction map $\boldsymbol{\pi}_A : \ell^1(X, \mu) \to \ell^1(A, \mu|_A)$
with operator norm at most $1$. -/
noncomputable def restrictWeightedLp (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (A : Set X) :
    WeightedLp μ hμ 1 →L[ℝ] WeightedLp (fun a : A ↦ μ a) (fun a : A ↦ hμ a) 1 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WeightedLp.ofMem (fun a : A ↦ hμ a) (restrictToSet A u)
        (memWeightedLp_one_restrictToSet hμ A u)
      map_add' := fun u v ↦ by
        ext a
        simp only [WeightedLp.coe_ofMem, WeightedLp.add_apply, restrictToSet_apply]
      map_smul' := fun c u ↦ by
        ext a
        simp only [WeightedLp.coe_ofMem, RingHom.id_apply, WeightedLp.smul_apply,
          restrictToSet_apply] }
    1
    fun u ↦ by
      change ‖WeightedLp.ofMem (fun a : A ↦ hμ a) (restrictToSet A u)
          (memWeightedLp_one_restrictToSet hμ A u)‖ ≤ 1 * ‖u‖
      rw [one_mul, WeightedLp.norm_one_eq_tsum, u.norm_one_eq_tsum]
      have heq :
          (∑' a : A, |WeightedLp.ofMem (fun a : A ↦ hμ a) (restrictToSet A u)
              (memWeightedLp_one_restrictToSet hμ A u) a| * μ a) =
            ∑' a : A, |u a.1| * μ a.1 :=
        tsum_congr fun a ↦ by rw [WeightedLp.coe_ofMem, restrictToSet_apply]
      rw [heq]
      exact Summable.tsum_subtype_le _ A (fun x ↦ mul_nonneg (abs_nonneg _) (hμ x).le)
        u.summable_abs_mul

@[simp, grind =]
lemma coe_restrictWeightedLp (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (A : Set X)
    (u : WeightedLp μ hμ 1) (a : A) :
    restrictWeightedLp μ hμ A u a = u a.1 := by
  simp [restrictWeightedLp, WeightedLp.coe_ofMem, restrictToSet_apply]

lemma norm_restrictWeightedLp_le (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (A : Set X)
    (u : WeightedLp μ hμ 1) :
    ‖restrictWeightedLp μ hμ A u‖ ≤ ‖u‖ := by
  have h := (restrictWeightedLp μ hμ A).le_opNorm u
  have hnorm : ‖restrictWeightedLp μ hμ A‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact h.trans (mul_le_of_le_one_left (norm_nonneg u) hnorm)

private lemma sum_norm_restrictWeightedLp_le {w : X → X → ℝ} (hw : IsGraphWeight w)
    {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) (u : WeightedLp μ hμ 1)
    (T : Finset (supportGraph w hw).ConnectedComponent) :
    ∑ C ∈ T, ‖restrictWeightedLp μ hμ C.supp u‖ ≤ ‖u‖ := by
  classical
  let g : (supportGraph w hw).ConnectedComponent → X → ℝ :=
    fun C x ↦ if C = (supportGraph w hw).connectedComponentMk x then |u x| * μ x else 0
  have hg_sum : ∀ C, Summable (g C) := fun C ↦
    u.summable_abs_mul.of_nonneg_of_le
      (fun x ↦ by
        dsimp [g]; split_ifs
        · exact mul_nonneg (abs_nonneg _) (hμ x).le
        · exact le_rfl)
      (fun x ↦ by
        dsimp [g]; split_ifs
        · exact le_rfl
        · exact mul_nonneg (abs_nonneg _) (hμ x).le)
  have hC_eq : ∀ C : (supportGraph w hw).ConnectedComponent,
      ‖restrictWeightedLp μ hμ C.supp u‖ = ∑' x : X, g C x := fun C ↦ by
    rw [WeightedLp.norm_one_eq_tsum]
    have h1 : (∑' a : C.supp, |restrictWeightedLp μ hμ C.supp u a| * μ a) =
        ∑' a : C.supp, |u a.1| * μ a.1 :=
      tsum_congr fun a ↦ by rw [coe_restrictWeightedLp]
    rw [h1, tsum_subtype C.supp (fun x ↦ |u x| * μ x)]
    refine tsum_congr fun x ↦ ?_
    rw [Set.indicator_apply, ConnectedComponent.mem_supp_iff]
    simp only [g, eq_comm]
  simp_rw [hC_eq]
  rw [← Summable.tsum_finsetSum (fun C _ ↦ hg_sum C)]
  have hinner : ∀ x : X, (∑ C ∈ T, g C x) =
      if (supportGraph w hw).connectedComponentMk x ∈ T then |u x| * μ x else 0 :=
    fun x ↦ Finset.sum_ite_eq' T ((supportGraph w hw).connectedComponentMk x) fun _ ↦ |u x| * μ x
  simp_rw [hinner]
  rw [u.norm_one_eq_tsum]
  refine Summable.tsum_le_tsum
    (fun x ↦ by split_ifs <;> [exact le_rfl; exact mul_nonneg (abs_nonneg _) (hμ x).le])
    ?_ u.summable_abs_mul
  exact u.summable_abs_mul.of_nonneg_of_le
    (fun x ↦ by split_ifs <;> [exact mul_nonneg (abs_nonneg _) (hμ x).le; exact le_rfl])
    (fun x ↦ by split_ifs <;> [exact le_rfl; exact mul_nonneg (abs_nonneg _) (hμ x).le])

private lemma sum_filter_component_eq {w : X → X → ℝ} (hw : IsGraphWeight w)
    (S : Finset X) (C : (supportGraph w hw).ConnectedComponent)
    [DecidablePred fun x ↦ (supportGraph w hw).connectedComponentMk x = C]
    [DecidablePred (· ∈ C.supp)] (f : X → ℝ) :
    ∑ x ∈ S.filter (fun x ↦ (supportGraph w hw).connectedComponentMk x = C), f x =
      ∑ a ∈ (S.filter fun x ↦ (supportGraph w hw).connectedComponentMk x = C).subtype
        (· ∈ C.supp), f a.1 := by
  symm
  refine Finset.sum_nbij Subtype.val
    (fun a ha ↦ Finset.mem_subtype.mp ha)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_subtype.mpr hx, rfl⟩)
    fun _ _ ↦ rfl

private lemma sum_finset_abs_mul_le_sum_norm_restrict {w : X → X → ℝ} (hw : IsGraphWeight w)
    [DecidableEq (supportGraph w hw).ConnectedComponent]
    {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) (u : WeightedLp μ hμ 1) (S : Finset X) :
    ∑ x ∈ S, |u x| * μ x ≤
      ∑ C ∈ S.image (supportGraph w hw).connectedComponentMk,
        ‖restrictWeightedLp μ hμ C.supp u‖ := by
  classical
  let p := (supportGraph w hw).connectedComponentMk
  let T := S.image p
  have hsum_split : ∑ x ∈ S, |u x| * μ x =
      ∑ C ∈ T, ∑ x ∈ S.filter (fun x ↦ p x = C), |u x| * μ x :=
    (Finset.sum_fiberwise_of_maps_to (fun x hx ↦ Finset.mem_image_of_mem p hx)
      (fun x ↦ |u x| * μ x)).symm
  rw [hsum_split]
  refine Finset.sum_le_sum fun C _ ↦ ?_
  rw [WeightedLp.norm_one_eq_tsum, sum_filter_component_eq hw S C (fun x ↦ |u x| * μ x)]
  let F : Finset C.supp := (S.filter (fun x ↦ p x = C)).subtype (· ∈ C.supp)
  have hF_sum : (∑ a ∈ F, |u a.1| * μ a.1) =
      ∑ a ∈ F, |restrictWeightedLp μ hμ C.supp u a| * μ a :=
    Finset.sum_congr rfl fun a _ ↦ by rw [coe_restrictWeightedLp]
  change (∑ a ∈ F, |u a.1| * μ a.1) ≤ _
  rw [hF_sum]
  exact (restrictWeightedLp μ hμ C.supp u).summable_abs_mul.sum_le_tsum F
    fun a _ ↦ mul_nonneg (abs_nonneg _) (hμ a.1).le

lemma restrictWeightedLp_ofFinsupp {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) (A : Set X) (ψ : X →₀ ℝ) :
    ∃ ψA : A →₀ ℝ, restrictWeightedLp μ hμ A (WeightedLp.ofFinsupp μ hμ 1 ψ) =
      WeightedLp.ofFinsupp (fun a : A ↦ μ a) (fun a : A ↦ hμ a) 1 ψA := by
  classical
  let F : Finset A := ψ.support.subtype (· ∈ A)
  refine ⟨Finsupp.onFinset F (fun a ↦ ψ a.1) fun a ha ↦ by
    simpa [F, Finset.mem_subtype, Finsupp.mem_support_iff] using ha, ?_⟩
  ext a
  simp [coe_restrictWeightedLp, WeightedLp.coe_ofFinsupp]

lemma tsum_weight_mul_component {w : X → X → ℝ} (hw : IsGraphWeight w)
    {C : (supportGraph w hw).ConnectedComponent} (a : C.supp) (f : X → ℝ) :
    ∑' y : X, w a.1 y * f y = ∑' b : C.supp, w a.1 b.1 * f b.1 := by
  symm
  refine tsum_subtype_eq_of_support_subset (f := fun y ↦ w a.1 y * f y) fun y hy ↦ ?_
  by_contra hyC
  have h0 := weight_eq_zero_of_mem_notMem hw a.2 hyC
  exact hy (by simp [h0])

lemma weightedDegree_component {w : X → X → ℝ} (hw : IsGraphWeight w)
    {C : (supportGraph w hw).ConnectedComponent} (a : C.supp) :
    weightedDegree (fun x y : C.supp ↦ w x y) a = weightedDegree w a.1 := by
  rw [weightedDegree_def, weightedDegree_def]
  simpa using (tsum_weight_mul_component hw a (fun _ ↦ 1)).symm

lemma inFormalDomain_component_of_inFormalDomain {w : X → X → ℝ} (hw : IsGraphWeight w)
    {C : (supportGraph w hw).ConnectedComponent} {v : X → ℝ} (hv : InFormalDomain w v) :
    InFormalDomain (fun x y : C.supp ↦ w x y) (restrictToSet C.supp v) := fun a ↦
  (hv a.1).comp_injective Subtype.val_injective

lemma inFormalDomain_of_component {w : X → X → ℝ} (hw : IsGraphWeight w) {v : X → ℝ}
    (hv : ∀ C : (supportGraph w hw).ConnectedComponent,
      InFormalDomain (fun x y : C.supp ↦ w x y) (restrictToSet C.supp v)) :
    InFormalDomain w v := fun x ↦ by
  classical
  let C := (supportGraph w hw).connectedComponentMk x
  rw [← summable_subtype_and_compl (s := C.supp)]
  refine ⟨hv C ⟨x, ConnectedComponent.connectedComponentMk_mem⟩, summable_zero.congr fun y ↦ ?_⟩
  have h0 := weight_eq_zero_of_mem_notMem hw (C := C)
    ConnectedComponent.connectedComponentMk_mem y.2
  simp [h0]

lemma weightedSchrodinger_component_eq {w : X → X → ℝ} (hw : IsGraphWeight w) (κ μ : X → ℝ)
    {C : (supportGraph w hw).ConnectedComponent} (v : X → ℝ) (a : C.supp) :
    weightedSchrodinger (fun x y : C.supp ↦ w x y) (fun b : C.supp ↦ κ b) (fun b : C.supp ↦ μ b)
      (restrictToSet C.supp v) a = weightedSchrodinger w κ μ v a.1 := by
  rw [weightedSchrodinger_def, formalSchrodinger_def, formalLaplacian_def,
    weightedSchrodinger_def, formalSchrodinger_def, formalLaplacian_def]
  have hlap : (∑' b : C.supp, w a.1 b.1 * (restrictToSet C.supp v a - restrictToSet C.supp v b)) =
      ∑' y : X, w a.1 y * (v a.1 - v y) := by
    simpa [restrictToSet_apply] using (tsum_weight_mul_component hw a (fun y ↦ v a.1 - v y)).symm
  rw [hlap, restrictToSet_apply]

lemma restrictWeightedLp_mem_inGpmeDomain {w : X → X → ℝ} (hw : IsGraphWeight w) (κ : X → ℝ)
    {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ)
    (C : (supportGraph w hw).ConnectedComponent) {u : WeightedLp μ hμ 1}
    (hu : InGpmeDomain w κ μ hμ φ u) :
    InGpmeDomain (fun x y : C.supp ↦ w x y) (fun a : C.supp ↦ κ a) (fun a : C.supp ↦ μ a)
      (fun a : C.supp ↦ hμ a) φ (restrictWeightedLp μ hμ C.supp u) := by
  have hnem : nemytskii φ ⇑(restrictWeightedLp μ hμ C.supp u) =
      restrictToSet C.supp (nemytskii φ u) :=
    funext fun a ↦ by simp [nemytskii_apply, restrictToSet_apply]
  rw [inGpmeDomain_iff, hnem]
  refine ⟨inFormalDomain_component_of_inFormalDomain hw hu.1, ?_⟩
  rw [memWeightedLp_one_iff (fun a : C.supp ↦ hμ a)]
  have h1 : Summable (fun a : C.supp ↦ |weightedSchrodinger w κ μ (nemytskii φ u) a.1| * μ a.1) :=
    ((memWeightedLp_one_iff hμ _).mp hu.2).comp_injective Subtype.val_injective
  exact h1.congr fun a ↦ by rw [weightedSchrodinger_component_eq hw κ μ _ a]

lemma restrictWeightedLp_gpmeOp_eq {w : X → X → ℝ} (hw : IsGraphWeight w) (κ : X → ℝ)
    {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ)
    (C : (supportGraph w hw).ConnectedComponent) {u : WeightedLp μ hμ 1}
    (hu : InGpmeDomain w κ μ hμ φ u) :
    restrictWeightedLp μ hμ C.supp (gpmeOp w κ μ hμ φ u) =
      gpmeOp (fun x y : C.supp ↦ w x y) (fun a : C.supp ↦ κ a) (fun a : C.supp ↦ μ a)
        (fun a : C.supp ↦ hμ a) φ (restrictWeightedLp μ hμ C.supp u) := by
  have hres_dom := restrictWeightedLp_mem_inGpmeDomain hw κ hμ φ C hu
  ext a
  rw [coe_restrictWeightedLp, gpmeOp_apply_of_mem hu, gpmeOp_apply_of_mem hres_dom,
    show nemytskii φ ⇑(restrictWeightedLp μ hμ C.supp u) = restrictToSet C.supp (nemytskii φ u) from
      funext fun b ↦ by simp [nemytskii_apply, restrictToSet_apply],
    weightedSchrodinger_component_eq hw κ μ _ a]

private lemma locallyFinite_component {w : X → X → ℝ} (hw : IsGraphWeight w)
    (hloc : ∀ x, Finite ((supportGraph w hw).neighborSet x))
    (C : (supportGraph w hw).ConnectedComponent) :
    ∀ a : C.supp, Finite
      ((supportGraph (fun x y : C.supp ↦ w x y)
        (isGraphWeight_restrict hw C.supp)).neighborSet a) :=
  fun a ↦
    @Finite.of_injective _ ((supportGraph w hw).neighborSet a.1) (hloc a.1)
      (fun b ↦ ⟨b.1.1, show (supportGraph w hw).Adj a.1 b.1.1 from b.2⟩)
      fun _ _ h ↦ Subtype.ext (Subtype.ext
        (congrArg (fun z : (supportGraph w hw).neighborSet a.1 ↦ z.1) h))

private lemma memWeightedLp_nemytskii_component {w : X → X → ℝ} (hw : IsGraphWeight w)
    {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ}
    (hPhi : ∀ u : WeightedLp μ hμ 1, MemWeightedLp μ 1 (nemytskii φ u))
    (C : (supportGraph w hw).ConnectedComponent)
    (uC : WeightedLp (fun a : C.supp ↦ μ a) (fun a : C.supp ↦ hμ a) 1) :
    MemWeightedLp (fun a : C.supp ↦ μ a) 1 (nemytskii φ uC) := by
  classical
  let uExtRaw : X → ℝ := extendByZero C.supp uC
  have huExt_mem : MemWeightedLp μ 1 uExtRaw := by
    rw [memWeightedLp_one_iff hμ, ← summable_subtype_and_compl (s := C.supp)]
    refine ⟨uC.summable_abs_mul.congr fun a ↦ ?_, summable_zero.congr fun a ↦ ?_⟩
    · simp [uExtRaw, extendByZero_of_mem _ a.2]
    · simp [uExtRaw, extendByZero_of_notMem _ a.2]
  let uExt : WeightedLp μ hμ 1 := WeightedLp.ofMem hμ uExtRaw huExt_mem
  have hExt_phi : Summable (fun x : X ↦ |nemytskii φ uExt x| * μ x) :=
    (memWeightedLp_one_iff hμ _).mp (hPhi uExt)
  rw [memWeightedLp_one_iff (fun a : C.supp ↦ hμ a)]
  refine (hExt_phi.comp_injective Subtype.val_injective).congr fun a ↦ ?_
  have ha : a.1 ∈ C.supp := a.2
  simp [uExt, uExtRaw, nemytskii_apply, WeightedLp.coe_ofMem, extendByZero_of_mem _ ha]

end ComponentRestriction

/-! ### Global Dense Domain $\Omega$ and Theorem 1 (Step V & `\label{thm:main1}`) -/

section GlobalMainDomain

variable {X : Type*}

/-- Global approximating domain $\Omega \subseteq \mathrm{dom}(\mathcal{L})$ of Step V
(`lines 1679–1682`), independent of forcing $g$ and step $\lambda$: functions
$u \in \mathrm{dom}(\mathcal{L})$ whose restriction to each connected component $C$ lies in
`compOmega hw κ μ hμ φ C`. -/
def gpmeMainOmega {w : X → X → ℝ} (hw : IsGraphWeight w) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x)
    (φ : ℝ → ℝ) : Set (WeightedLp μ hμ 1) :=
  {u | InGpmeDomain w κ μ hμ φ u ∧
    ∀ C : (supportGraph w hw).ConnectedComponent,
      restrictWeightedLp μ hμ C.supp u ∈ compOmega hw κ μ hμ φ C}

lemma gpmeMainOmega_def {w : X → X → ℝ} (hw : IsGraphWeight w) (κ μ : X → ℝ)
    (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ) :
    gpmeMainOmega hw κ μ hμ φ =
      {u | InGpmeDomain w κ μ hμ φ u ∧
        ∀ C : (supportGraph w hw).ConnectedComponent,
          restrictWeightedLp μ hμ C.supp u ∈ compOmega hw κ μ hμ φ C} := rfl

@[simp, grind =]
lemma mem_gpmeMainOmega_iff {w : X → X → ℝ} (hw : IsGraphWeight w) {κ μ : X → ℝ}
    {hμ : ∀ x, 0 < μ x} {φ : ℝ → ℝ} {u : WeightedLp μ hμ 1} :
    u ∈ gpmeMainOmega hw κ μ hμ φ ↔
      InGpmeDomain w κ μ hμ φ u ∧
        ∀ C : (supportGraph w hw).ConnectedComponent,
          restrictWeightedLp μ hμ C.supp u ∈ compOmega hw κ μ hμ φ C := Iff.rfl

theorem gpmeMainOmega_subset_inGpmeDomain {w : X → X → ℝ} (hw : IsGraphWeight w) (κ μ : X → ℝ)
    (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ) :
    gpmeMainOmega hw κ μ hμ φ ⊆ {u | InGpmeDomain w κ μ hμ φ u} :=
  fun _ hu ↦ hu.1

/-- Every finitely supported function $u \in C_c(X)$ belongs to `gpmeMainOmega hw κ μ hμ φ` when
$\phi(0) = 0$ (`\label{lem:FC}`, Step V `line 1683`). -/
theorem ofFinsupp_mem_gpmeMainOmega {w : X → X → ℝ} (hw : IsGraphWeight w) (κ : X → ℝ)
    {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (ψ : X →₀ ℝ) :
    WeightedLp.ofFinsupp μ hμ 1 ψ ∈ gpmeMainOmega hw κ μ hμ φ := by
  refine ⟨ofFinsupp_mem_inGpmeDomain hw κ hμ hφ0 ψ, fun C ↦ ?_⟩
  obtain ⟨ψC, hψC⟩ := restrictWeightedLp_ofFinsupp hμ C.supp ψ
  rw [hψC, mem_compOmega_iff]
  exact ofFinsupp_mem_gpmeOmegaFilter (isGraphWeight_restrict hw C.supp) (fun a : C.supp ↦ κ a)
    (fun a : C.supp ↦ hμ a) hφ0 gpmeUltrafilter_le_atTop (isFiniteExhaustion_compExhaustion hw C) ψC

/-- Density of `gpmeMainOmega` in $\ell^1(X, \mu)$ for any graph when $\phi(0) = 0$
(`\label{thm:main1}`, `line 1683`). -/
theorem closure_gpmeMainOmega_eq_univ {w : X → X → ℝ} (hw : IsGraphWeight w) (κ : X → ℝ)
    {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) :
    closure (gpmeMainOmega hw κ μ hμ φ) = Set.univ := by
  refine Set.Subset.antisymm (Set.subset_univ _) ?_
  have hdense :=
    (WeightedLp.denseRange_ofFinsupp (μ := μ) (hμ := hμ) (p := 1) ENNReal.one_ne_top).closure_range
  rw [← hdense]
  refine closure_mono ?_
  rintro _ ⟨ψ, rfl⟩
  exact ofFinsupp_mem_gpmeMainOmega hw κ hμ hφ0 ψ

/-- Accretivity of $\mathcal{L}|_\Omega$ on $\ell^1(X, \mu)$ for any graph
(`\label{thm:main1}`, Step V `lines 1684–1689`). -/
theorem isAccretive_gpmePartialOp_mainOmega {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : StrictMono φ) :
    AccretiveOperator.IsAccretive
      (gpmePartialOp w κ μ hμ φ (gpmeMainOmega hw κ μ hμ φ)) := by
  classical
  rw [gpmePartialOp_def, AccretiveOperator.isAccretive_ofPartFun_iff]
  intro u hu v hv t ht
  rw [mem_gpmeMainOmega_iff] at hu hv
  let z : WeightedLp μ hμ 1 := u - v + t • (gpmeOp w κ μ hμ φ u - gpmeOp w κ μ hμ φ v)
  rw [(u - v).norm_one_eq_tsum]
  refine Real.tsum_le_of_sum_le (fun x ↦ mul_nonneg (abs_nonneg _) (hμ x).le) fun S ↦ ?_
  have h1 := sum_finset_abs_mul_le_sum_norm_restrict hw hμ (u - v) S
  have h2 : ∑ C ∈ S.image (supportGraph w hw).connectedComponentMk,
      ‖restrictWeightedLp μ hμ C.supp (u - v)‖ ≤
      ∑ C ∈ S.image (supportGraph w hw).connectedComponentMk,
        ‖restrictWeightedLp μ hμ C.supp z‖ := by
    refine Finset.sum_le_sum fun C _ ↦ ?_
    have haccC := isAccretive_gpmePartialOp_omegaFilter (l := (gpmeUltrafilter : Filter ℕ))
      (isGraphWeight_restrict hw C.supp) (fun a : C.supp ↦ hκ a) (fun a : C.supp ↦ hμ a) hφ
      (compExhaustion hw C) (isFiniteExhaustion_compExhaustion hw C).1
    have hres_le := (AccretiveOperator.isAccretive_ofPartFun_iff.mp haccC)
      (hu.2 C) (hv.2 C) ht
    have hlin1 : restrictWeightedLp μ hμ C.supp (u - v) =
        restrictWeightedLp μ hμ C.supp u - restrictWeightedLp μ hμ C.supp v := map_sub _ _ _
    have hlin2 : restrictWeightedLp μ hμ C.supp z =
        (restrictWeightedLp μ hμ C.supp u - restrictWeightedLp μ hμ C.supp v) +
          t • (gpmeOp (fun a b : C.supp ↦ w a b) (fun a : C.supp ↦ κ a) (fun a : C.supp ↦ μ a)
            (fun a : C.supp ↦ hμ a) φ (restrictWeightedLp μ hμ C.supp u) -
          gpmeOp (fun a b : C.supp ↦ w a b) (fun a : C.supp ↦ κ a) (fun a : C.supp ↦ μ a)
            (fun a : C.supp ↦ hμ a) φ (restrictWeightedLp μ hμ C.supp v)) := by
      dsimp only [z]
      rw [map_add, map_sub, map_smul, map_sub, restrictWeightedLp_gpmeOp_eq hw κ hμ φ C hu.1,
        restrictWeightedLp_gpmeOp_eq hw κ hμ φ C hv.1]
    rw [hlin1, hlin2]
    exact hres_le
  exact h1.trans (h2.trans (sum_norm_restrictWeightedLp_le hw hμ z _))

private lemma gpmeMainOmega_resolvent_unique {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : StrictMono φ)
    {lam : ℝ} (hlam : 0 < lam) {g u u' : WeightedLp μ hμ 1}
    (hu : u ∈ gpmeMainOmega hw κ μ hμ φ) (hu' : u' ∈ gpmeMainOmega hw κ μ hμ φ)
    (hsol : u + lam • gpmeOp w κ μ hμ φ u = g)
    (hsol' : u' + lam • gpmeOp w κ μ hμ φ u' = g) : u' = u :=
  (isAccretive_gpmePartialOp_mainOmega hw hκ hμ hφ).resolvent_unique hlam.le
    ((mem_gpmePartialOp_iff).mpr ⟨hu', rfl⟩)
    ((mem_gpmePartialOp_iff).mpr ⟨hu, rfl⟩)
    hsol' hsol

/-- Componentwise gluing (`Step V`, `lines 1691–1711`): if for every connected component `C`, the
component equation $(\mathrm{id}_C + \lambda \mathcal{L}_C) u_C = \boldsymbol{\pi}_C g$ admits a
solution $u_C \in \Omega_C$ with $\|u_C\|_C \le \|\boldsymbol{\pi}_C g\|_C$, then gluing the $u_C$
yields the unique solution $u \in \Omega$ to $(\mathrm{id} + \lambda \mathcal{L}) u = g$ with
$\|u\|_1 \le \|g\|_1$. -/
theorem existsUnique_gpmeMainOmega_solve_of_component_sol {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    {lam : ℝ} (hlam : 0 < lam) (g : WeightedLp μ hμ 1)
    (hcomp : ∀ C : (supportGraph w hw).ConnectedComponent,
      ∃ uC : WeightedLp (fun a : C.supp ↦ μ a) (fun a : C.supp ↦ hμ a) 1,
        uC ∈ compOmega hw κ μ hμ φ C ∧
        uC + lam • gpmeOp (fun a b : C.supp ↦ w a b) (fun a : C.supp ↦ κ a)
          (fun a : C.supp ↦ μ a) (fun a : C.supp ↦ hμ a) φ uC =
          restrictWeightedLp μ hμ C.supp g ∧
        ‖uC‖ ≤ ‖restrictWeightedLp μ hμ C.supp g‖) :
    ∃! u : WeightedLp μ hμ 1,
      u ∈ gpmeMainOmega hw κ μ hμ φ ∧
      u + lam • gpmeOp w κ μ hμ φ u = g ∧
      ‖u‖ ≤ ‖g‖ := by
  classical
  choose uC huC_om huC_sol huC_bd using hcomp
  let p := (supportGraph w hw).connectedComponentMk
  let uRaw : X → ℝ := fun x ↦ uC (p x) ⟨x, ConnectedComponent.connectedComponentMk_mem⟩
  have huRaw_comp : ∀ (C : (supportGraph w hw).ConnectedComponent) (a : C.supp),
      uRaw a.1 = uC C a := fun C a ↦ by
    dsimp only [uRaw]
    cases a with
    | mk x hx =>
      simp only [ConnectedComponent.mem_supp_iff] at hx
      subst hx
      rfl
  have hfin_bd : ∀ S : Finset X, ∑ x ∈ S, |uRaw x| * μ x ≤ ‖g‖ := fun S ↦ by
    let T := S.image p
    have hsplit : ∑ x ∈ S, |uRaw x| * μ x =
        ∑ C ∈ T, ∑ x ∈ S.filter (fun x ↦ p x = C), |uRaw x| * μ x :=
      (Finset.sum_fiberwise_of_maps_to (fun x hx ↦ Finset.mem_image_of_mem p hx)
        (fun x ↦ |uRaw x| * μ x)).symm
    have hcomp_le : ∀ C ∈ T, ∑ x ∈ S.filter (fun x ↦ p x = C), |uRaw x| * μ x ≤ ‖uC C‖ :=
      fun C _ ↦ by
        rw [(uC C).norm_one_eq_tsum, sum_filter_component_eq hw S C (fun x ↦ |uRaw x| * μ x)]
        let F : Finset C.supp := (S.filter (fun x ↦ p x = C)).subtype (· ∈ C.supp)
        have hF : (∑ a ∈ F, |uRaw a.1| * μ a.1) = ∑ a ∈ F, |uC C a| * μ a.1 :=
          Finset.sum_congr rfl fun a _ ↦ by rw [huRaw_comp C a]
        change (∑ a ∈ F, |uRaw a.1| * μ a.1) ≤ _
        rw [hF]
        exact (uC C).summable_abs_mul.sum_le_tsum F fun a _ ↦ mul_nonneg (abs_nonneg _) (hμ a.1).le
    rw [hsplit]
    calc ∑ C ∈ T, ∑ x ∈ S.filter (fun x ↦ p x = C), |uRaw x| * μ x
        ≤ ∑ C ∈ T, ‖uC C‖ := Finset.sum_le_sum hcomp_le
      _ ≤ ∑ C ∈ T, ‖restrictWeightedLp μ hμ C.supp g‖ :=
          Finset.sum_le_sum fun C _ ↦ huC_bd C
      _ ≤ ‖g‖ := sum_norm_restrictWeightedLp_le hw hμ g T
  have hmem : MemWeightedLp μ 1 uRaw := (memWeightedLp_one_iff hμ uRaw).mpr
    (summable_of_sum_le (fun x ↦ mul_nonneg (abs_nonneg _) (hμ x).le) hfin_bd)
  let u : WeightedLp μ hμ 1 := WeightedLp.ofMem hμ uRaw hmem
  have hu_norm : ‖u‖ ≤ ‖g‖ := by
    rw [u.norm_one_eq_tsum]
    have heq : (∑' x : X, |u x| * μ x) = ∑' x : X, |uRaw x| * μ x :=
      tsum_congr fun x ↦ by rw [WeightedLp.coe_ofMem]
    rw [heq]
    exact Real.tsum_le_of_sum_le (fun x ↦ mul_nonneg (abs_nonneg _) (hμ x).le) hfin_bd
  have hu_rest : ∀ C : (supportGraph w hw).ConnectedComponent,
      restrictWeightedLp μ hμ C.supp u = uC C := fun C ↦ by
    ext a
    rw [coe_restrictWeightedLp]
    have hu_coe : u a.1 = uRaw a.1 := WeightedLp.coe_ofMem hμ uRaw hmem a.1
    rw [hu_coe]
    exact huRaw_comp C a
  have hv_dom : InFormalDomain w (nemytskii φ u) :=
    inFormalDomain_of_component hw fun C ↦ by
      have hC_dom := (huC_om C).1.1
      have hnem_eq : restrictToSet C.supp (nemytskii φ ⇑u) = nemytskii φ ⇑(uC C) := by
        ext a
        simp [restrictToSet_apply, nemytskii_apply, ← hu_rest C, coe_restrictWeightedLp]
      rwa [hnem_eq]
  have hpt_sol : ∀ x : X, u x + lam * weightedSchrodinger w κ μ (nemytskii φ u) x = g x := by
    intro x
    let C := p x
    let a : C.supp := ⟨x, ConnectedComponent.connectedComponentMk_mem⟩
    have hC_sol := congrArg
      (fun f : WeightedLp (fun b : C.supp ↦ μ b) (fun b : C.supp ↦ hμ b) 1 ↦ f a) (huC_sol C)
    rw [WeightedLp.add_apply, WeightedLp.smul_apply, gpmeOp_apply_of_mem (huC_om C).1,
      coe_restrictWeightedLp] at hC_sol
    have hu_ax : uC C a = u x := by
      have h1 := congrArg
        (fun f : WeightedLp (fun b : C.supp ↦ μ b) (fun b : C.supp ↦ hμ b) 1 ↦ f a)
        (hu_rest C).symm
      simpa [coe_restrictWeightedLp] using h1
    have hsch_eq : weightedSchrodinger (fun x y : C.supp ↦ w x y) (fun b : C.supp ↦ κ b)
        (fun b : C.supp ↦ μ b) (nemytskii φ ⇑(uC C)) a =
        weightedSchrodinger w κ μ (nemytskii φ ⇑u) x := by
      have hnem_eq : nemytskii φ ⇑(uC C) = restrictToSet C.supp (nemytskii φ ⇑u) := by
        ext b
        simp [nemytskii_apply, restrictToSet_apply, ← hu_rest C, coe_restrictWeightedLp]
      rw [hnem_eq]
      exact weightedSchrodinger_component_eq hw κ μ _ a
    rw [hu_ax, hsch_eq] at hC_sol
    exact hC_sol
  have hv_memLp : MemWeightedLp μ 1 (weightedSchrodinger w κ μ (nemytskii φ u)) := by
    have heq : weightedSchrodinger w κ μ (nemytskii φ u) = ⇑(lam⁻¹ • (g - u)) := by
      ext x
      rw [WeightedLp.smul_apply, WeightedLp.sub_apply]
      have hmul : lam * weightedSchrodinger w κ μ (nemytskii φ u) x = g x - u x := by
        linarith [hpt_sol x]
      rw [← hmul, inv_mul_cancel_left₀ hlam.ne']
    rw [heq]
    exact (lam⁻¹ • (g - u)).coe_memWeightedLp
  have hu_dom : InGpmeDomain w κ μ hμ φ u := ⟨hv_dom, hv_memLp⟩
  have hu_om : u ∈ gpmeMainOmega hw κ μ hμ φ := ⟨hu_dom, fun C ↦ by rw [hu_rest C]; exact huC_om C⟩
  have hu_sol : u + lam • gpmeOp w κ μ hμ φ u = g := by
    ext x
    rw [WeightedLp.add_apply, WeightedLp.smul_apply, gpmeOp_apply_of_mem hu_dom]
    exact hpt_sol x
  refine ⟨u, ⟨hu_om, hu_sol, hu_norm⟩, ?_⟩
  rintro u' ⟨hu'_om, hu'_sol, _⟩
  exact gpmeMainOmega_resolvent_unique hw hκ hμ hφ.strictMono hlam hu_om hu'_om hu_sol hu'_sol

/-- **Mixed-hypothesis componentwise solvability Remark** (`lines 1717–1720`): $(\mathrm{id} +
\lambda \mathcal{L}|_\Omega) u = g$ admits a unique solution $u \in \Omega$ with
$\|u\|_1 \le \|g\|_1$ provided every connected component $C$ independently satisfies either
$\boldsymbol{\pi}_C g \ge 0$, $\boldsymbol{\pi}_C g \le 0$, local finiteness `(H1)`, positive
measure lower bound `(H2)`, or bounded degree ratio with
$\Phi(\ell^1(C, \mu|_C)) \subseteq \ell^1(C, \mu|_C)$ `(H3)`. -/
theorem existsUnique_gpmeMainOmega_solve_of_componentwise {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    {lam : ℝ} (hlam : 0 < lam) (g : WeightedLp μ hμ 1)
    (hmix : ∀ C : (supportGraph w hw).ConnectedComponent,
      (∀ a : C.supp, 0 ≤ g a.1) ∨
      (∀ a : C.supp, g a.1 ≤ 0) ∨
      (∀ a : C.supp, Finite
        ((supportGraph (fun x y : C.supp ↦ w x y) (isGraphWeight_restrict hw C.supp)).neighborSet
          a)) ∨
      (∃ c : ℝ, 0 < c ∧ ∀ a : C.supp, c ≤ μ a.1) ∨
      (BddAbove (Set.range fun a : C.supp ↦
          weightedDegree (fun x y : C.supp ↦ w x y) a / μ a.1) ∧
        ∀ uC : WeightedLp (fun a : C.supp ↦ μ a) (fun a : C.supp ↦ hμ a) 1,
          MemWeightedLp (fun a : C.supp ↦ μ a) 1 (nemytskii φ uC))) :
    ∃! u : WeightedLp μ hμ 1,
      u ∈ gpmeMainOmega hw κ μ hμ φ ∧
      u + lam • gpmeOp w κ μ hμ φ u = g ∧
      ‖u‖ ≤ ‖g‖ := by
  refine existsUnique_gpmeMainOmega_solve_of_component_sol hw hκ hμ hφ hlam g fun C ↦ ?_
  have hwC := isGraphWeight_restrict hw C.supp
  have hXC := isFiniteExhaustion_compExhaustion hw C
  let gC := restrictWeightedLp μ hμ C.supp g
  rcases hmix C with hnn | hnp | hlocC | hμC | ⟨hbddC, hPhiC⟩
  · obtain ⟨uC, huC, _⟩ := existsUnique_gpmeOmegaFilter_solve_signed hwC (fun a : C.supp ↦ hκ a)
      (fun a : C.supp ↦ hμ a) hφ gpmeUltrafilter_le_atTop hXC hlam gC
      (Or.inl fun a ↦ by simpa [gC] using hnn a)
    exact ⟨uC, huC.1, huC.2.1, huC.2.2.1⟩
  · obtain ⟨uC, huC, _⟩ := existsUnique_gpmeOmegaFilter_solve_signed hwC (fun a : C.supp ↦ hκ a)
      (fun a : C.supp ↦ hμ a) hφ gpmeUltrafilter_le_atTop hXC hlam gC
      (Or.inr fun a ↦ by simpa [gC] using hnp a)
    exact ⟨uC, huC.1, huC.2.1, huC.2.2.1⟩
  · classical
    have hlocC' : (supportGraph (fun a b : C.supp ↦ w a b)
        (isGraphWeight_restrict hw C.supp)).LocallyFinite :=
      fun a ↦ Fintype.ofFinite _
    obtain ⟨uC, huC, _⟩ := existsUnique_gpmeOmegaFilter_solve_of_locallyFinite hwC hlocC'
      (fun a : C.supp ↦ hκ a) (fun a : C.supp ↦ hμ a) hφ hXC hlam gC
    exact ⟨uC, huC.1, huC.2.1, huC.2.2⟩
  · obtain ⟨uC, huC, _⟩ := existsUnique_gpmeOmegaFilter_solve_of_measureLowerBound hwC
      (fun a : C.supp ↦ hκ a) (fun a : C.supp ↦ hμ a) hμC hφ hXC hlam gC
    exact ⟨uC, huC.1, huC.2.1, huC.2.2⟩
  · obtain ⟨uC, huC, _⟩ := existsUnique_gpmeOmegaFilter_solve_of_bddDeg_nemytskii hwC
      (fun a : C.supp ↦ hκ a) (fun a : C.supp ↦ hμ a) hbddC hφ hPhiC hXC hlam gC
    exact ⟨uC, huC.1, huC.2.1, huC.2.2⟩

/-- **Signed range condition for `gpmeMainOmega`** (`\label{thm:main1}`, Steps III & V):
for any graph, $\lambda > 0$, and signed $g \in \ell^{1, \pm}(X, \mu)$, there exists a unique
$u \in \Omega$ solving $(\mathrm{id} + \lambda \mathcal{L}) u = g$; it preserves the sign of $g$
and satisfies $\|u\|_1 \le \|g\|_1$. -/
theorem existsUnique_gpmeMainOmega_solve_signed {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    {lam : ℝ} (hlam : 0 < lam) (g : WeightedLp μ hμ 1)
    (hsgn : (∀ x, 0 ≤ g x) ∨ (∀ x, g x ≤ 0)) :
    ∃! u : WeightedLp μ hμ 1,
      u ∈ gpmeMainOmega hw κ μ hμ φ ∧
      u + lam • gpmeOp w κ μ hμ φ u = g ∧
      ‖u‖ ≤ ‖g‖ ∧
      ((∀ x, 0 ≤ g x) → ∀ x, 0 ≤ u x) ∧
      ((∀ x, g x ≤ 0) → ∀ x, u x ≤ 0) := by
  have hcomp : ∀ C : (supportGraph w hw).ConnectedComponent,
      ∃ uC : WeightedLp (fun a : C.supp ↦ μ a) (fun a : C.supp ↦ hμ a) 1,
        uC ∈ compOmega hw κ μ hμ φ C ∧
        uC + lam • gpmeOp (fun a b : C.supp ↦ w a b) (fun a : C.supp ↦ κ a)
          (fun a : C.supp ↦ μ a) (fun a : C.supp ↦ hμ a) φ uC =
          restrictWeightedLp μ hμ C.supp g ∧
        ‖uC‖ ≤ ‖restrictWeightedLp μ hμ C.supp g‖ ∧
        ((∀ x, 0 ≤ g x) → ∀ a : C.supp, 0 ≤ uC a) ∧
        ((∀ x, g x ≤ 0) → ∀ a : C.supp, uC a ≤ 0) := fun C ↦ by
    have hsgnC : (∀ a : C.supp, 0 ≤ restrictWeightedLp μ hμ C.supp g a) ∨
        (∀ a : C.supp, restrictWeightedLp μ hμ C.supp g a ≤ 0) :=
      hsgn.imp (fun h a ↦ by simp [h a.1]) (fun h a ↦ by simp [h a.1])
    obtain ⟨uC, ⟨huC_om, huC_sol, huC_bd, huC_nn, huC_np⟩, _⟩ :=
      existsUnique_gpmeOmegaFilter_solve_signed (isGraphWeight_restrict hw C.supp)
        (fun a : C.supp ↦ hκ a) (fun a : C.supp ↦ hμ a) hφ gpmeUltrafilter_le_atTop
        (isFiniteExhaustion_compExhaustion hw C) hlam (restrictWeightedLp μ hμ C.supp g) hsgnC
    exact ⟨uC, huC_om, huC_sol, huC_bd,
      fun hg a ↦ huC_nn (fun b ↦ by simp [hg b.1]) a,
      fun hg a ↦ huC_np (fun b ↦ by simp [hg b.1]) a⟩
  choose uC huC_om huC_sol huC_bd huC_nn huC_np using hcomp
  obtain ⟨u, ⟨hu_om, hu_sol, hu_bd⟩, _⟩ :=
    existsUnique_gpmeMainOmega_solve_of_component_sol hw hκ hμ hφ hlam g
      fun C ↦ ⟨uC C, huC_om C, huC_sol C, huC_bd C⟩
  have hC_match : ∀ C : (supportGraph w hw).ConnectedComponent,
      restrictWeightedLp μ hμ C.supp u = uC C := fun C ↦ by
    have haccC := isAccretive_gpmePartialOp_omegaFilter (l := (gpmeUltrafilter : Filter ℕ))
      (isGraphWeight_restrict hw C.supp) (fun a : C.supp ↦ hκ a) (fun a : C.supp ↦ hμ a)
      hφ.strictMono (compExhaustion hw C) (isFiniteExhaustion_compExhaustion hw C).1
    have hu_res_sol : restrictWeightedLp μ hμ C.supp u +
        lam • gpmeOp (fun a b : C.supp ↦ w a b) (fun a : C.supp ↦ κ a) (fun a : C.supp ↦ μ a)
          (fun a : C.supp ↦ hμ a) φ (restrictWeightedLp μ hμ C.supp u) =
          restrictWeightedLp μ hμ C.supp g := by
      have h1 := congrArg (restrictWeightedLp μ hμ C.supp) hu_sol
      rw [map_add, map_smul, restrictWeightedLp_gpmeOp_eq hw κ hμ φ C hu_om.1] at h1
      exact h1
    exact haccC.resolvent_unique hlam.le
      ((mem_gpmePartialOp_iff).mpr ⟨hu_om.2 C, rfl⟩)
      ((mem_gpmePartialOp_iff).mpr ⟨huC_om C, rfl⟩)
      hu_res_sol (huC_sol C)
  refine ⟨u, ⟨hu_om, hu_sol, hu_bd, fun hg x ↦ ?_, fun hg x ↦ ?_⟩, ?_⟩
  · let C := (supportGraph w hw).connectedComponentMk x
    have h := huC_nn C hg ⟨x, ConnectedComponent.connectedComponentMk_mem⟩
    rwa [← hC_match C, coe_restrictWeightedLp] at h
  · let C := (supportGraph w hw).connectedComponentMk x
    have h := huC_np C hg ⟨x, ConnectedComponent.connectedComponentMk_mem⟩
    rwa [← hC_match C, coe_restrictWeightedLp] at h
  · rintro u' ⟨hu'_om, hu'_sol, _⟩
    exact gpmeMainOmega_resolvent_unique hw hκ hμ hφ.strictMono hlam hu_om hu'_om hu_sol hu'_sol

/-- Nonnegative-cone resolvent solvability for `gpmeMainOmega` (`\label{thm:main1}`). -/
theorem existsUnique_gpmeMainOmega_solve_nonneg {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    {lam : ℝ} (hlam : 0 < lam) (g : WeightedLp μ hμ 1) (hg : ∀ x, 0 ≤ g x) :
    ∃! u : WeightedLp μ hμ 1,
      u ∈ gpmeMainOmega hw κ μ hμ φ ∧
      u + lam • gpmeOp w κ μ hμ φ u = g ∧
      ‖u‖ ≤ ‖g‖ ∧
      ∀ x, 0 ≤ u x := by
  obtain ⟨u, ⟨hu_om, hu_sol, hu_bd, hu_nn, _⟩, _⟩ :=
    existsUnique_gpmeMainOmega_solve_signed hw hκ hμ hφ hlam g (Or.inl hg)
  refine ⟨u, ⟨hu_om, hu_sol, hu_bd, hu_nn hg⟩, ?_⟩
  rintro u' ⟨hu'_om, hu'_sol, _⟩
  exact gpmeMainOmega_resolvent_unique hw hκ hμ hφ.strictMono hlam hu_om hu'_om hu_sol hu'_sol

/-- Nonpositive-cone resolvent solvability for `gpmeMainOmega` (`\label{thm:main1}`). -/
theorem existsUnique_gpmeMainOmega_solve_nonpos {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    {lam : ℝ} (hlam : 0 < lam) (g : WeightedLp μ hμ 1) (hg : ∀ x, g x ≤ 0) :
    ∃! u : WeightedLp μ hμ 1,
      u ∈ gpmeMainOmega hw κ μ hμ φ ∧
      u + lam • gpmeOp w κ μ hμ φ u = g ∧
      ‖u‖ ≤ ‖g‖ ∧
      ∀ x, u x ≤ 0 := by
  obtain ⟨u, ⟨hu_om, hu_sol, hu_bd, _, hu_np⟩, _⟩ :=
    existsUnique_gpmeMainOmega_solve_signed hw hκ hμ hφ hlam g (Or.inr hg)
  refine ⟨u, ⟨hu_om, hu_sol, hu_bd, hu_np hg⟩, ?_⟩
  rintro u' ⟨hu'_om, hu'_sol, _⟩
  exact gpmeMainOmega_resolvent_unique hw hκ hμ hφ.strictMono hlam hu_om hu'_om hu_sol hu'_sol

/-- Invariant nonnegative-cone range condition `HasRangeConditionOn (L|_Ω) (nonnegCone μ hμ 1)`. -/
theorem hasRangeConditionOn_gpmeMainOmega_nonnegCone {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ) :
    AccretiveOperator.HasRangeConditionOn
      (gpmePartialOp w κ μ hμ φ (gpmeMainOmega hw κ μ hμ φ))
      (WeightedLp.nonnegCone μ hμ 1) := by
  intro lam hlam g hg
  obtain ⟨u, ⟨hu_om, hu_sol, _, hu_nn⟩, _⟩ :=
    existsUnique_gpmeMainOmega_solve_nonneg hw hκ hμ hφ hlam g hg
  exact ⟨u, hu_nn, gpmeOp w κ μ hμ φ u, (mem_gpmePartialOp_iff).mpr ⟨hu_om, rfl⟩, hu_sol⟩

/-- Invariant nonpositive-cone range condition `HasRangeConditionOn (L|_Ω) (nonposCone μ hμ 1)`. -/
theorem hasRangeConditionOn_gpmeMainOmega_nonposCone {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ) :
    AccretiveOperator.HasRangeConditionOn
      (gpmePartialOp w κ μ hμ φ (gpmeMainOmega hw κ μ hμ φ))
      (WeightedLp.nonposCone μ hμ 1) := by
  intro lam hlam g hg
  obtain ⟨u, ⟨hu_om, hu_sol, _, hu_np⟩, _⟩ :=
    existsUnique_gpmeMainOmega_solve_nonpos hw hκ hμ hφ hlam g hg
  exact ⟨u, hu_np, gpmeOp w κ μ hμ φ u, (mem_gpmePartialOp_iff).mpr ⟨hu_om, rfl⟩, hu_sol⟩

/-- Global `(H1)` solvability for `(id + λ L|_Ω) u = g` (`\label{m-accretivity_A}`). -/
theorem existsUnique_gpmeMainOmega_solve_of_locallyFinite {w : X → X → ℝ} (hw : IsGraphWeight w)
    (hloc : ∀ x, Finite ((supportGraph w hw).neighborSet x)) {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x)
    (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ) {lam : ℝ} (hlam : 0 < lam)
    (g : WeightedLp μ hμ 1) :
    ∃! u : WeightedLp μ hμ 1,
      u ∈ gpmeMainOmega hw κ μ hμ φ ∧
      u + lam • gpmeOp w κ μ hμ φ u = g ∧
      ‖u‖ ≤ ‖g‖ :=
  existsUnique_gpmeMainOmega_solve_of_componentwise hw hκ hμ hφ hlam g fun C ↦
    Or.inr (Or.inr (Or.inl (locallyFinite_component hw hloc C)))

/-- Global `(H2)` solvability for `(id + λ L|_Ω) u = g` (`\label{m-accretivity_B}`). -/
theorem existsUnique_gpmeMainOmega_solve_of_measureLowerBound {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x)
    (hμ_lb : ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    {lam : ℝ} (hlam : 0 < lam) (g : WeightedLp μ hμ 1) :
    ∃! u : WeightedLp μ hμ 1,
      u ∈ gpmeMainOmega hw κ μ hμ φ ∧
      u + lam • gpmeOp w κ μ hμ φ u = g ∧
      ‖u‖ ≤ ‖g‖ :=
  existsUnique_gpmeMainOmega_solve_of_componentwise hw hκ hμ hφ hlam g fun _ ↦
    let ⟨c, hc, hge⟩ := hμ_lb
    Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hc, fun a ↦ hge a.1⟩)))

/-- Global `(H3)` solvability for `(id + λ L|_Ω) u = g` (`\label{m-accretivity_C}`). -/
theorem existsUnique_gpmeMainOmega_solve_of_bddDeg_nemytskii {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x)
    (hbdd : BddAbove (Set.range fun x ↦ weightedDegree w x / μ x))
    {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    (hPhi : ∀ u : WeightedLp μ hμ 1, MemWeightedLp μ 1 (nemytskii φ u))
    {lam : ℝ} (hlam : 0 < lam) (g : WeightedLp μ hμ 1) :
    ∃! u : WeightedLp μ hμ 1,
      u ∈ gpmeMainOmega hw κ μ hμ φ ∧
      u + lam • gpmeOp w κ μ hμ φ u = g ∧
      ‖u‖ ≤ ‖g‖ := by
  obtain ⟨M, hM⟩ := hbdd
  refine existsUnique_gpmeMainOmega_solve_of_componentwise hw hκ hμ hφ hlam g fun C ↦ ?_
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨M, ?_⟩, memWeightedLp_nemytskii_component hw hμ hPhi C⟩)))
  rintro _ ⟨a, rfl⟩
  dsimp only
  rw [weightedDegree_component hw a]
  exact hM ⟨a.1, rfl⟩

/-- Under any of `(H1)`, `(H2)`, or `(H3)`, the restricted GPME operator $\mathcal{L}|_\Omega$ is
$m$-accretive on $\ell^1(X, \mu)$ (`\label{thm:main1}`). -/
theorem isMAccretive_gpmePartialOp_mainOmega_of_H1_or_H2_or_H3 {w : X → X → ℝ}
    (hw : IsGraphWeight w) {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x)
    {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    (hH : (∀ x, Finite ((supportGraph w hw).neighborSet x)) ∨
      (∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ μ x) ∨
      (BddAbove (Set.range fun x ↦ weightedDegree w x / μ x) ∧
        ∀ u : WeightedLp μ hμ 1, MemWeightedLp μ 1 (nemytskii φ u))) :
    AccretiveOperator.IsMAccretive (gpmePartialOp w κ μ hμ φ (gpmeMainOmega hw κ μ hμ φ)) := by
  refine ⟨isAccretive_gpmePartialOp_mainOmega hw hκ hμ hφ.strictMono, fun lam hlam ↦ ?_⟩
  refine Set.Subset.antisymm (Set.subset_univ _) fun g _ ↦ ?_
  rcases hH with hloc | hμ_lb | ⟨hbdd, hPhi⟩
  · obtain ⟨u, ⟨hu_om, hu_sol, _⟩, _⟩ :=
      existsUnique_gpmeMainOmega_solve_of_locallyFinite hw hloc hκ hμ hφ hlam g
    exact ⟨u, gpmeOp w κ μ hμ φ u, (mem_gpmePartialOp_iff).mpr ⟨hu_om, rfl⟩, hu_sol⟩
  · obtain ⟨u, ⟨hu_om, hu_sol, _⟩, _⟩ :=
      existsUnique_gpmeMainOmega_solve_of_measureLowerBound hw hκ hμ hμ_lb hφ hlam g
    exact ⟨u, gpmeOp w κ μ hμ φ u, (mem_gpmePartialOp_iff).mpr ⟨hu_om, rfl⟩, hu_sol⟩
  · obtain ⟨u, ⟨hu_om, hu_sol, _⟩, _⟩ :=
      existsUnique_gpmeMainOmega_solve_of_bddDeg_nemytskii hw hκ hμ hbdd hφ hPhi hlam g
    exact ⟨u, gpmeOp w κ μ hμ φ u, (mem_gpmePartialOp_iff).mpr ⟨hu_om, rfl⟩, hu_sol⟩

/-- **Theorem 1** (`\label{thm:main1}`, `lines 313–330`): for any weighted graph
$G = (X, w, \kappa, \mu)$ and admissible filtration map $\phi$, the domain
$\Omega = \mathrm{gpmeMainOmega}\ hw\ \kappa\ \mu\ h\mu\ \phi \subseteq \mathrm{dom}(\mathcal{L})$
satisfies:
1. $\Omega$ is dense in $\ell^1(X, \mu)$ and $\mathcal{L}|_\Omega$ is accretive;
2. for every $\lambda > 0$ and signed datum $g \in \ell^{1, \pm}(X, \mu)$, there is a unique
   solution $u \in \ell^{1, \pm}(X, \mu) \cap \Omega$ to $(\mathrm{id} + \lambda \mathcal{L}) u = g$
   with $\|u\|_1 \le \|g\|_1$;
3. under any of `(H1)` local finiteness, `(H2)` $\inf_X \mu > 0$, or `(H3)` bounded
   $(\sum_y w(\cdot, y)) / \mu$ with $\Phi(\ell^1) \subseteq \ell^1$, $\mathcal{L}|_\Omega$ is
   $m$-accretive and for every $\lambda > 0$ and $g \in \ell^1(X, \mu)$ there is a unique solution
   $u \in \Omega$ to $(\mathrm{id} + \lambda \mathcal{L}) u = g$ with $\|u\|_1 \le \|g\|_1$. -/
theorem thm_main1 {w : X → X → ℝ} (hw : IsGraphWeight w) {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x)
    (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ) :
    let Ω := gpmeMainOmega hw κ μ hμ φ
    Ω ⊆ {u | InGpmeDomain w κ μ hμ φ u} ∧
    closure Ω = Set.univ ∧
    AccretiveOperator.IsAccretive (gpmePartialOp w κ μ hμ φ Ω) ∧
    (∀ ⦃lam : ℝ⦄, 0 < lam → ∀ g ∈ WeightedLp.nonnegCone μ hμ 1,
      ∃! u : WeightedLp μ hμ 1,
        u ∈ Ω ∧ u ∈ WeightedLp.nonnegCone μ hμ 1 ∧
        u + lam • gpmeOp w κ μ hμ φ u = g ∧ ‖u‖ ≤ ‖g‖) ∧
    (∀ ⦃lam : ℝ⦄, 0 < lam → ∀ g ∈ WeightedLp.nonposCone μ hμ 1,
      ∃! u : WeightedLp μ hμ 1,
        u ∈ Ω ∧ u ∈ WeightedLp.nonposCone μ hμ 1 ∧
        u + lam • gpmeOp w κ μ hμ φ u = g ∧ ‖u‖ ≤ ‖g‖) ∧
    (((∀ x, Finite ((supportGraph w hw).neighborSet x)) ∨
        (∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ μ x) ∨
        (BddAbove (Set.range fun x ↦ weightedDegree w x / μ x) ∧
          ∀ u : WeightedLp μ hμ 1, MemWeightedLp μ 1 (nemytskii φ u))) →
      AccretiveOperator.IsMAccretive (gpmePartialOp w κ μ hμ φ Ω) ∧
      ∀ ⦃lam : ℝ⦄, 0 < lam → ∀ g : WeightedLp μ hμ 1,
        ∃! u : WeightedLp μ hμ 1,
          u ∈ Ω ∧ u + lam • gpmeOp w κ μ hμ φ u = g ∧ ‖u‖ ≤ ‖g‖) := by
  refine ⟨gpmeMainOmega_subset_inGpmeDomain hw κ μ hμ φ,
    closure_gpmeMainOmega_eq_univ hw κ hμ hφ.map_zero,
    isAccretive_gpmePartialOp_mainOmega hw hκ hμ hφ.strictMono,
    fun _ hlam g hg ↦ by
      obtain ⟨u, ⟨hu_om, hu_sol, hu_bd, hu_nn⟩, hu_uniq⟩ :=
        existsUnique_gpmeMainOmega_solve_nonneg hw hκ hμ hφ hlam g hg
      exact ⟨u, ⟨hu_om, hu_nn, hu_sol, hu_bd⟩, fun u' ⟨h1, h2, h3, h4⟩ ↦
        hu_uniq u' ⟨h1, h3, h4, h2⟩⟩,
    fun _ hlam g hg ↦ by
      obtain ⟨u, ⟨hu_om, hu_sol, hu_bd, hu_np⟩, hu_uniq⟩ :=
        existsUnique_gpmeMainOmega_solve_nonpos hw hκ hμ hφ hlam g hg
      exact ⟨u, ⟨hu_om, hu_np, hu_sol, hu_bd⟩, fun u' ⟨h1, h2, h3, h4⟩ ↦
        hu_uniq u' ⟨h1, h3, h4, h2⟩⟩,
    fun hH ↦ ⟨isMAccretive_gpmePartialOp_mainOmega_of_H1_or_H2_or_H3 hw hκ hμ hφ hH,
      fun _ hlam g ↦ by
        rcases hH with hloc | hμ_lb | ⟨hbdd, hPhi⟩
        · exact existsUnique_gpmeMainOmega_solve_of_locallyFinite hw hloc hκ hμ hφ hlam g
        · exact existsUnique_gpmeMainOmega_solve_of_measureLowerBound hw hκ hμ hμ_lb hφ hlam g
        · exact existsUnique_gpmeMainOmega_solve_of_bddDeg_nemytskii hw hκ hμ hbdd hφ hPhi hlam g⟩⟩

end GlobalMainDomain

/-! ### Non-Vacuity, Mixed-Component, and Sharpness Witnesses -/

section Witnesses

/-- Unit-weight nearest-neighbor ray graph on $\mathbb{N}$. -/
def rayUnitWeight (m n : ℕ) : ℝ :=
  if m + 1 = n ∨ n + 1 = m then 1 else 0

lemma rayUnitWeight_def (m n : ℕ) :
    rayUnitWeight m n = if m + 1 = n ∨ n + 1 = m then 1 else 0 := rfl

lemma isGraphWeight_rayUnitWeight : IsGraphWeight rayUnitWeight := by
  refine ⟨fun m n ↦ ?_, fun m n ↦ ?_, fun m ↦ ?_, fun m ↦ ?_⟩
  · rw [rayUnitWeight_def]; split_ifs <;> norm_num
  · rw [rayUnitWeight_def, rayUnitWeight_def]; simp only [or_comm]
  · rw [rayUnitWeight_def]; simp
  · refine summable_of_ne_finset_zero (s := {m - 1, m + 1}) fun n hn ↦ ?_
    have hnot : ¬ (m + 1 = n ∨ n + 1 = m) := by rintro (h | h) <;> apply hn <;> simp <;> omega
    rw [rayUnitWeight_def]; simp [hnot]

private lemma finite_neighbors_rayUnitWeight (m : ℕ) :
    Finite ((supportGraph rayUnitWeight isGraphWeight_rayUnitWeight).neighborSet m) :=
  Finite.of_injective
    (fun b : (supportGraph rayUnitWeight isGraphWeight_rayUnitWeight).neighborSet m ↦
      (⟨b.1, by
        have hb : 0 < rayUnitWeight m b.1 := b.2
        rw [rayUnitWeight_def] at hb
        split_ifs at hb with h
        · rcases h with h1 | h1 <;> simp <;> omega
        · exact absurd hb (lt_irrefl 0)⟩ : ({m - 1, m + 1} : Finset ℕ)))
    fun b₁ b₂ h ↦ Subtype.ext (congrArg (fun z : ({m - 1, m + 1} : Finset ℕ) ↦ (z : ℕ)) h)

/-- Star graph on $\mathbb{N}$ centered at $0$ with geometric weights $w(0, n) = 2^{-n}$ for
$n \ge 1$. -/
noncomputable def starGeomWeight (m n : ℕ) : ℝ :=
  if m = 0 ∧ 0 < n then (1 / 2 : ℝ) ^ n
  else if n = 0 ∧ 0 < m then (1 / 2 : ℝ) ^ m
  else 0

lemma starGeomWeight_def (m n : ℕ) :
    starGeomWeight m n =
      if m = 0 ∧ 0 < n then (1 / 2 : ℝ) ^ n
      else if n = 0 ∧ 0 < m then (1 / 2 : ℝ) ^ m
      else 0 := rfl

lemma isGraphWeight_starGeomWeight : IsGraphWeight starGeomWeight := by
  refine ⟨fun m n ↦ ?_, fun m n ↦ ?_, fun m ↦ ?_, fun m ↦ ?_⟩
  · rw [starGeomWeight_def]; split_ifs <;> positivity
  · rw [starGeomWeight_def, starGeomWeight_def]
    by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn]
  · rw [starGeomWeight_def]; by_cases hm : m = 0 <;> simp [hm]
  · cases m with
    | zero =>
      refine Summable.of_nonneg_of_le (fun _ ↦ ?_) (fun n ↦ ?_) summable_geometric_two
      · rw [starGeomWeight_def]; split_ifs <;> positivity
      · rw [starGeomWeight_def]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd h2.2 (lt_irrefl 0)
        · positivity
    | succ k =>
      refine summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun n hn ↦ ?_
      have hn0 : n ≠ 0 := Finset.notMem_singleton.mp hn
      rw [starGeomWeight_def]; simp [hn0]

/-- Positive witness for `thm_main1` on the infinite locally finite ray graph $\mathbb{N}$ with
$\mu \equiv 1$, $\kappa \equiv 0$, and porous medium nonlinearity $\phi(s) = s |s|$:
$\mathcal{L}|_\Omega$ is $m$-accretive and resolves `WeightedLp.single _ _ 1 0 1` uniquely inside
`gpmeMainOmega ∩ nonnegCone` with norm bound `≤ 1`. -/
theorem natRay_thm_main1_witness :
    let μ : ℕ → ℝ := fun _ ↦ 1
    let hμ : ∀ n, 0 < μ n := fun _ ↦ zero_lt_one
    AccretiveOperator.IsMAccretive
      (gpmePartialOp rayUnitWeight (fun _ ↦ 0) μ hμ (pmeFiltration 2)
        (gpmeMainOmega isGraphWeight_rayUnitWeight (fun _ ↦ 0) μ hμ (pmeFiltration 2))) ∧
    ∃! u : WeightedLp μ hμ 1,
      u ∈ gpmeMainOmega isGraphWeight_rayUnitWeight (fun _ ↦ 0) μ hμ (pmeFiltration 2) ∧
      u + (1 : ℝ) • gpmeOp rayUnitWeight (fun _ ↦ 0) μ hμ (pmeFiltration 2) u =
        WeightedLp.single μ hμ 1 0 1 ∧
      ‖u‖ ≤ 1 ∧ ∀ n, 0 ≤ u n := by
  let μ : ℕ → ℝ := fun _ ↦ 1
  have hμ : ∀ n, 0 < μ n := fun _ ↦ zero_lt_one
  have hφ : IsFiltrationMap (pmeFiltration 2) := isFiltrationMap_pmeFiltration (by norm_num)
  have hmain := thm_main1 isGraphWeight_rayUnitWeight (fun _ ↦ le_rfl) hμ hφ
  refine ⟨(hmain.2.2.2.2.2 (Or.inl finite_neighbors_rayUnitWeight)).1, ?_⟩
  have hsingle_nn : WeightedLp.single μ hμ 1 0 1 ∈ WeightedLp.nonnegCone μ hμ 1 := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; simp
    · simp [WeightedLp.single_apply_of_ne _ hn]
  obtain ⟨u, ⟨hu_om, hu_nn, hu_sol, hu_bd⟩, hu_uniq⟩ :=
    hmain.2.2.2.1 zero_lt_one (WeightedLp.single μ hμ 1 0 1) hsingle_nn
  have hsnorm : ‖WeightedLp.single μ hμ 1 0 1‖ = 1 := by simp [μ]
  refine ⟨u, ⟨hu_om, hu_sol, hu_bd.trans_eq hsnorm, hu_nn⟩, ?_⟩
  rintro u' ⟨h1, h2, h3, h4⟩
  exact hu_uniq u' ⟨h1, h4, h2, h3.trans_eq hsnorm.symm⟩

/-- Disjoint-union graph weight on `ℕ ⊕ ℕ` combining `rayUnitWeight` on the left copy with
`starGeomWeight` on the right copy. -/
noncomputable def mixedDisjointWeight : ℕ ⊕ ℕ → ℕ ⊕ ℕ → ℝ
  | Sum.inl m, Sum.inl n => rayUnitWeight m n
  | Sum.inr m, Sum.inr n => starGeomWeight m n
  | _, _ => 0

lemma isGraphWeight_mixedDisjointWeight : IsGraphWeight mixedDisjointWeight := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · cases x <;> cases y <;> simp [mixedDisjointWeight,
      isGraphWeight_rayUnitWeight.nonneg, isGraphWeight_starGeomWeight.nonneg]
  · cases x <;> cases y <;> simp [mixedDisjointWeight,
      isGraphWeight_rayUnitWeight.symm, isGraphWeight_starGeomWeight.symm]
  · cases x <;> simp [mixedDisjointWeight, isGraphWeight_rayUnitWeight.diag,
      isGraphWeight_starGeomWeight.diag]
  · refine Summable.sum (mixedDisjointWeight x) ?_ ?_
    · cases x with
      | inl m => exact isGraphWeight_rayUnitWeight.summable m
      | inr _ => exact summable_zero.congr fun n ↦ by simp [mixedDisjointWeight]
    · cases x with
      | inl _ => exact summable_zero.congr fun n ↦ by simp [mixedDisjointWeight]
      | inr m => exact isGraphWeight_starGeomWeight.summable m

private lemma mixedDisjoint_isLeft_const {x y : ℕ ⊕ ℕ}
    (h : (supportGraph mixedDisjointWeight isGraphWeight_mixedDisjointWeight).Reachable x y) :
    x.isLeft = y.isLeft := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons a b c hab _ ih =>
    have hstep : a.isLeft = b.isLeft := by
      rw [supportGraph_adj] at hab
      cases a <;> cases b <;> simp [mixedDisjointWeight] at hab ⊢
    exact hstep.trans ih

/-- Positive witness for the mixed-hypothesis Remark (`lines 1717–1720`): on `ℕ ⊕ ℕ` combining
the locally finite geometric-measure ray `μ(inl n) = 4⁻ⁿ` (which fails `(H2)` and `(H3)`) with
the non-locally-finite constant-measure star graph `μ(inr n) = 1` (which fails `(H1)`), all three
global hypotheses `(H1)`, `(H2)`, `(H3)` fail, yet
`existsUnique_gpmeMainOmega_solve_of_componentwise` yields a unique solution $u \in \Omega$ for
every $g \in \ell^1(X, \mu)$ and $\lambda > 0$. -/
theorem disjointMixed_componentwise_witness :
    let μ : ℕ ⊕ ℕ → ℝ := fun x ↦ match x with | Sum.inl n => (1 / 4 : ℝ) ^ n | Sum.inr _ => 1
    let hμ : ∀ x, 0 < μ x := fun x ↦ by cases x <;> positivity
    ¬ (∀ x, Finite ((supportGraph mixedDisjointWeight
        isGraphWeight_mixedDisjointWeight).neighborSet x)) ∧
    ¬ (∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ μ x) ∧
    ¬ BddAbove (Set.range fun x ↦ weightedDegree mixedDisjointWeight x / μ x) ∧
    ∀ ⦃lam : ℝ⦄, 0 < lam → ∀ g : WeightedLp μ hμ 1,
      ∃! u : WeightedLp μ hμ 1,
        u ∈ gpmeMainOmega isGraphWeight_mixedDisjointWeight (fun _ ↦ 0) μ hμ id ∧
        u + lam • gpmeOp mixedDisjointWeight (fun _ ↦ 0) μ hμ id u = g ∧
        ‖u‖ ≤ ‖g‖ := by
  let μ : ℕ ⊕ ℕ → ℝ := fun x ↦ match x with | Sum.inl n => (1 / 4 : ℝ) ^ n | Sum.inr _ => 1
  have hμ : ∀ x, 0 < μ x := fun x ↦ by cases x <;> positivity
  have hnot_loc : ¬ (∀ x, Finite ((supportGraph mixedDisjointWeight
      isGraphWeight_mixedDisjointWeight).neighborSet x)) := by
    intro hloc
    have hinf : ((supportGraph mixedDisjointWeight
        isGraphWeight_mixedDisjointWeight).neighborSet (Sum.inr 0)).Infinite :=
      Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (Sum.inr (n + 1) : ℕ ⊕ ℕ))
        (fun _ _ h ↦ Nat.succ.inj (Sum.inr.inj h)) fun n ↦ by
        rw [mem_neighborSet, supportGraph_adj]
        simp [mixedDisjointWeight, starGeomWeight]
    exact hinf (Set.finite_coe_iff.mpr (hloc (Sum.inr 0)))
  have hnot_lb : ¬ (∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ μ x) := by
    rintro ⟨c, hc, hge⟩
    have htend : Filter.Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hc)).exists
    have hle := hge (Sum.inl n)
    dsimp only [μ] at hle
    linarith
  have hnot_bdd : ¬ BddAbove (Set.range fun x ↦ weightedDegree mixedDisjointWeight x / μ x) := by
    rintro ⟨B, hB⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max B 0)
    have hdeg : 1 ≤ weightedDegree mixedDisjointWeight (Sum.inl n) := by
      rw [weightedDegree_def]
      have h1 : mixedDisjointWeight (Sum.inl n) (Sum.inl (n + 1)) = 1 := by
        simp [mixedDisjointWeight, rayUnitWeight]
      rw [← h1]
      exact (isGraphWeight_mixedDisjointWeight.summable (Sum.inl n)).le_tsum (Sum.inl (n + 1))
        fun y _ ↦ isGraphWeight_mixedDisjointWeight.nonneg _ y
    have hdiv : (4 : ℝ) ^ n ≤ weightedDegree mixedDisjointWeight (Sum.inl n) / μ (Sum.inl n) := by
      change (4 : ℝ) ^ n ≤ weightedDegree mixedDisjointWeight (Sum.inl n) / (1 / 4 : ℝ) ^ n
      rw [one_div, inv_pow, div_inv_eq_mul]
      exact le_mul_of_one_le_left (by positivity) hdeg
    have h4 : (n : ℝ) < (4 : ℝ) ^ n := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 4) : n < 4 ^ n)
    have hleB := hB ⟨Sum.inl n, rfl⟩
    linarith [le_max_left B 0]
  have hid : IsFiltrationMap (id : ℝ → ℝ) := ⟨strictMono_id, Function.surjective_id, rfl⟩
  refine ⟨hnot_loc, hnot_lb, hnot_bdd, fun lam hlam g ↦ ?_⟩
  refine existsUnique_gpmeMainOmega_solve_of_componentwise isGraphWeight_mixedDisjointWeight
    (fun _ ↦ le_rfl) hμ hid hlam g fun C ↦ ?_
  obtain ⟨r, hr⟩ := C.exists_rep
  let G := supportGraph mixedDisjointWeight isGraphWeight_mixedDisjointWeight
  cases r with
  | inl m =>
    refine Or.inr (Or.inr (Or.inl fun a ↦ ?_))
    have ha_eq : G.connectedComponentMk a.1 = C := by
      rw [← ConnectedComponent.mem_supp_iff]
      exact a.2
    have ha_reach : G.Reachable (Sum.inl m) a.1 :=
      (ConnectedComponent.exact (ha_eq.trans hr.symm)).symm
    have hisLeft : a.1.isLeft = true := (mixedDisjoint_isLeft_const ha_reach).symm
    obtain ⟨k, hk⟩ : ∃ k : ℕ, a.1 = Sum.inl k := by
      cases h : a.1 with
      | inl k => exact ⟨k, rfl⟩
      | inr _ => simp [h] at hisLeft
    refine Finite.of_injective
      (fun b : (supportGraph (fun x y : C.supp ↦ mixedDisjointWeight x y)
          (isGraphWeight_restrict isGraphWeight_mixedDisjointWeight C.supp)).neighborSet a ↦
        (⟨b.1.1, by
          have hb := b.2
          rw [mem_neighborSet, supportGraph_adj, hk] at hb
          cases hbv : b.1.1 with
          | inl j =>
            rw [hbv, mixedDisjointWeight] at hb
            have hlt : 0 < rayUnitWeight k j := hb
            rw [rayUnitWeight_def] at hlt
            split_ifs at hlt with hkj
            · rcases hkj with rfl | rfl <;> simp
            · exact absurd hlt (lt_irrefl 0)
          | inr _ =>
            rw [hbv] at hb
            exact absurd hb (lt_irrefl 0)⟩ :
          ({Sum.inl (k - 1), Sum.inl (k + 1)} : Finset (ℕ ⊕ ℕ))))
      fun _ _ h ↦ Subtype.ext (Subtype.ext
        (congrArg (fun z : ({Sum.inl (k - 1), Sum.inl (k + 1)} : Finset (ℕ ⊕ ℕ)) ↦
          (z : ℕ ⊕ ℕ)) h))
  | inr m =>
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨1, zero_lt_one, fun a ↦ ?_⟩)))
    have ha_eq : G.connectedComponentMk a.1 = C := by
      rw [← ConnectedComponent.mem_supp_iff]
      exact a.2
    have ha_reach : G.Reachable (Sum.inr m) a.1 :=
      (ConnectedComponent.exact (ha_eq.trans hr.symm)).symm
    have hisLeft : a.1.isLeft = false := (mixedDisjoint_isLeft_const ha_reach).symm
    cases ha : a.1 with
    | inl _ => simp [ha] at hisLeft
    | inr k => simp [μ]

/-- Sharpness / negative witness on $\mathbb{N}$: the star graph `starGeomWeight` with geometric
measure $\mu(n) = 4^{-n}$ fails all three hypotheses `(H1)`, `(H2)`, and `(H3)` simultaneously,
and with cubic filtration `pmeFiltration 3`, the vector $u(n) = 2^n \in \ell^1(\mathbb{N}, \mu)$
has $\Phi(u) \notin \ell^1(\mathbb{N}, \mu)$ and $u \notin \mathrm{dom}(\mathcal{L}_{\mathrm{id}})$
(failure of formal Laplacian domain). -/
theorem starGeom_fails_H1_H2_H3_witness :
    let μ : ℕ → ℝ := fun n ↦ (1 / 4 : ℝ) ^ n
    let hμ : ∀ n, 0 < μ n := fun n ↦ by positivity
    ¬ (∀ n, Finite ((supportGraph starGeomWeight isGraphWeight_starGeomWeight).neighborSet n)) ∧
    ¬ (∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ μ n) ∧
    ¬ BddAbove (Set.range fun n ↦ weightedDegree starGeomWeight n / μ n) ∧
    ∃ u : WeightedLp μ hμ 1,
      ¬ MemWeightedLp μ 1 (nemytskii (pmeFiltration 3) u) ∧
      ¬ InGpmeDomain starGeomWeight (fun _ ↦ 0) μ hμ id u := by
  let μ : ℕ → ℝ := fun n ↦ (1 / 4 : ℝ) ^ n
  have hμ : ∀ n, 0 < μ n := fun n ↦ by positivity
  have hnot_loc : ¬ (∀ n, Finite
      ((supportGraph starGeomWeight isGraphWeight_starGeomWeight).neighborSet n)) := by
    intro hloc
    have hinf :
        ((supportGraph starGeomWeight isGraphWeight_starGeomWeight).neighborSet 0).Infinite :=
      Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ n + 1)
        (fun _ _ h ↦ Nat.succ.inj h) fun n ↦ by
        rw [mem_neighborSet, supportGraph_adj]
        simp [starGeomWeight]
    exact hinf (Set.finite_coe_iff.mpr (hloc 0))
  have hnot_lb : ¬ (∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ μ n) := by
    rintro ⟨c, hc, hge⟩
    have htend : Filter.Tendsto μ Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hc)).exists
    linarith [hge n]
  have hnot_bdd : ¬ BddAbove (Set.range fun n ↦ weightedDegree starGeomWeight n / μ n) := by
    rintro ⟨B, hB⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max B 0)
    have hdeg : (1 / 2 : ℝ) ^ (n + 1) ≤ weightedDegree starGeomWeight (n + 1) := by
      rw [weightedDegree_def]
      have h0 : starGeomWeight (n + 1) 0 = (1 / 2 : ℝ) ^ (n + 1) := by
        simp [starGeomWeight]
      rw [← h0]
      exact (isGraphWeight_starGeomWeight.summable (n + 1)).le_tsum 0
        fun y _ ↦ isGraphWeight_starGeomWeight.nonneg _ y
    have hdiv : (2 : ℝ) ^ (n + 1) ≤ weightedDegree starGeomWeight (n + 1) / μ (n + 1) := by
      have hμeq : μ (n + 1) = (1 / 4 : ℝ) ^ (n + 1) := rfl
      rw [hμeq, one_div, inv_pow, div_inv_eq_mul]
      calc (2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ (n + 1) * (4 : ℝ) ^ (n + 1) := by
            rw [← mul_pow]; norm_num
        _ ≤ weightedDegree starGeomWeight (n + 1) * (4 : ℝ) ^ (n + 1) :=
            mul_le_mul_of_nonneg_right hdeg (by positivity)
    have hlt : (n : ℝ) < (2 : ℝ) ^ (n + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num)
        (Nat.lt_succ_self n)))
    have hleB := hB ⟨n + 1, rfl⟩
    linarith [le_max_left B 0]
  let uRaw : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
  have hu_mem : MemWeightedLp μ 1 uRaw := by
    rw [memWeightedLp_one_iff hμ]
    refine summable_geometric_two.congr fun n ↦ ?_
    dsimp only [uRaw, μ]
    rw [abs_of_nonneg (by positivity), ← mul_pow]
    norm_num
  let u : WeightedLp μ hμ 1 := WeightedLp.ofMem hμ uRaw hu_mem
  have hnot_phi : ¬ MemWeightedLp μ 1 (nemytskii (pmeFiltration 3) u) := by
    rw [memWeightedLp_one_iff hμ]
    intro hs
    have h0 := hs.tendsto_atTop_zero
    have hev : ∀ n : ℕ, |nemytskii (pmeFiltration 3) u n| * μ n = (2 : ℝ) ^ n := fun n ↦ by
      rw [nemytskii_apply, WeightedLp.coe_ofMem]
      dsimp only [uRaw, μ]
      rw [pmeFiltration_of_nonneg (by norm_num) (by positivity)]
      have hr : ((2 : ℝ) ^ n) ^ (3 : ℝ) = (8 : ℝ) ^ n := by
        calc ((2 : ℝ) ^ n) ^ (3 : ℝ) = ((2 : ℝ) ^ n) ^ ((3 : ℕ) : ℝ) := by norm_num
          _ = ((2 : ℝ) ^ n) ^ (3 : ℕ) := Real.rpow_natCast _ 3
          _ = (8 : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hr, abs_of_nonneg (by positivity), ← mul_pow]
      norm_num
    simp_rw [hev] at h0
    have hge : ∀ n : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ n := fun n ↦ one_le_pow₀ (by norm_num)
    have hlim_ge : (1 : ℝ) ≤ 0 := ge_of_tendsto h0 (Filter.Eventually.of_forall hge)
    linarith
  have hnot_dom : ¬ InGpmeDomain starGeomWeight (fun _ ↦ 0) μ hμ id u := by
    intro hdom
    have hsum0 : Summable fun y : ℕ ↦ starGeomWeight 0 y * |nemytskii id u y| :=
      (inFormalDomain_iff starGeomWeight _).mp hdom.1 0
    have hev : Filter.Tendsto (fun y : ℕ ↦ starGeomWeight 0 y * |nemytskii id u y|) Filter.atTop
        (nhds 0) := hsum0.tendsto_atTop_zero
    have hconst : ∀ᶠ y : ℕ in Filter.atTop,
        starGeomWeight 0 y * |nemytskii id u y| = 1 :=
      Filter.eventually_atTop.mpr ⟨1, fun y hy ↦ by
        have hy0 : 0 < y := by omega
        have hw0y : starGeomWeight 0 y = (1 / 2 : ℝ) ^ y := by
          simp [starGeomWeight, hy0]
        rw [hw0y, nemytskii_apply, id_eq, WeightedLp.coe_ofMem]
        dsimp only [uRaw]
        rw [abs_of_nonneg (by positivity), one_div, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero y two_ne_zero)]⟩
    exact one_ne_zero
      (tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm)) hev)
  exact ⟨hnot_loc, hnot_lb, hnot_bdd, u, hnot_phi, hnot_dom⟩

end Witnesses

end Papers.arxiv_2112_01733.GPME
