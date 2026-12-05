module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Löhne, Fangyuan Zhao, Lizhen Shao,
   "On the approximation error for approximating convex bodies using multiobjective
   optimization", arXiv:2103.06613, https://arxiv.org/abs/2103.06613, DOI:
   https://doi.org/10.23952/asvao.3.2021.3.08. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2103_06613.ProblemSetup

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Primal Benson-Type Algorithm and Hausdorff Error Bounds

Formalization of Section 3 (`sec:primal`) of Löhne–Zhao–Shao (`arXiv:2103.06613`):

- Inductive transition relation `PrimalStep` and terminal reachability predicate
  `IsPrimalBensonResult` modeling the simplified primal Benson-type algorithm (`alg:primal`).
- Outer inclusion invariant `upperImage_subset_of_isPrimalBensonResult`.
- Uniform shift inclusion `P_outer + {ε e} ⊆ P` (`remark_primal`) proved via the polyhedral
  Minkowski–Weyl vertex-plus-recession decomposition on the loop invariant.
- Upper-image Hausdorff bound `d_H(P_outer, P) ≤ ε √(q + 1)` (`prop_pouter`) and sharpness
  example (`ex_p1`).
- Projected convex-body Hausdorff bound `d_H(Y_outer, Y) ≤ ε √(q^2 + q - 1)` (`prop_primaldis`).

## Main declarations

- `Papers.arxiv_2103_06613.PrimalStep`
- `Papers.arxiv_2103_06613.IsPrimalBensonResult`
- `Papers.arxiv_2103_06613.upperImage_subset_of_isPrimalBensonResult`
- `Papers.arxiv_2103_06613.remark_primal`
- `Papers.arxiv_2103_06613.prop_pouter`
- `Papers.arxiv_2103_06613.ex_p1`
- `Papers.arxiv_2103_06613.prop_primaldis`

## Source correspondence

- `main.tex` §3 (``): ``,
  ``, ``, ``, ``.

## Formalization Notes

- In Example `` and Theorem ``, the paper implicitly
  assumes `1 ≤ q` (since `Y ⊆ ℝ^q` is a positive-dimensional convex body and `√(q^2 + q - 1)`
  requires `1 ≤ q`; moreover at `q = 0`, `P = {x | 0 ≤ x 0}` so `(P₁(e⁰))` initializes
  `P₀ = P ≠ upperImage {-allOnes 1}`). Accordingly `ex_p1` and `prop_primaldis` assume
  `1 ≤ q`.
-/

public section

namespace Papers.arxiv_2103_06613

open Set
open scoped BigOperators Pointwise RealInnerProductSpace

/-! ### Simplified primal Benson-type algorithm (`alg:primal`) -/

section PrimalAlgorithmDef

/-- One loop iteration of the simplified primal Benson-type algorithm (`alg:primal`) on `(Γ, g)`
with tolerance `ε`, transitioning `(P_outer, V)` by either cutting `P_outer` with the supporting
half-space `{y | 0 ≤ φ(y, D*(w))}` when `ε < z`, or recording `v` in `V` when `z ≤ ε`. -/
inductive PrimalStep {q n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin (q + 1))) × Set (EuclideanSpace ℝ (Fin (q + 1))) →
    Set (EuclideanSpace ℝ (Fin (q + 1))) × Set (EuclideanSpace ℝ (Fin (q + 1))) → Prop
  | cut (P_outer V : Set (EuclideanSpace ℝ (Fin (q + 1))))
      (v : EuclideanSpace ℝ (Fin (q + 1)))
      (hv : v ∈ P_outer.extremePoints ℝ \ V)
      (x : EuclideanSpace ℝ (Fin n)) (z : ℝ)
      (u : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin (q + 1)))
      (hP2 : IsOptimalP2 Γ g v x z) (hD2 : IsOptimalD2 Γ g v u w)
      (hgap : (z : EReal) = dualObj2 Γ g v u w) (hz : ε < z) :
      PrimalStep Γ g ε (P_outer, V)
        (P_outer ∩ {y | 0 ≤ coupling q y (dualObj (Γ '' cppFeasible g) w)}, V)
  | accept (P_outer V : Set (EuclideanSpace ℝ (Fin (q + 1))))
      (v : EuclideanSpace ℝ (Fin (q + 1)))
      (hv : v ∈ P_outer.extremePoints ℝ \ V)
      (x : EuclideanSpace ℝ (Fin n)) (z : ℝ)
      (u : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin (q + 1)))
      (hP2 : IsOptimalP2 Γ g v x z) (hD2 : IsOptimalD2 Γ g v u w)
      (hgap : (z : EReal) = dualObj2 Γ g v u w) (hz : z ≤ ε) :
      PrimalStep Γ g ε (P_outer, V) (P_outer, insert v V)

/-- Output predicate stating that `P_outer` is a terminal result of the simplified primal
Benson-type algorithm (`alg:primal`) applied to `(Γ, g)` with tolerance `ε`, initialized from
`P₀ = upperImage {y₀}` via optimal `(P₁(e^k))` solutions `xk`. -/
def IsPrimalBensonResult {q n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (ε : ℝ) (P_outer : Set (EuclideanSpace ℝ (Fin (q + 1)))) : Prop :=
  ∃ (xk : Fin (q + 1) → EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin (q + 1)))
    (V : Set (EuclideanSpace ℝ (Fin (q + 1)))),
    (∀ k, IsOptimalP1 Γ g (EuclideanSpace.single k 1) (xk k)) ∧
      (∀ k, y₀ k = Γ (xk k) k) ∧
      Relation.ReflTransGen (PrimalStep Γ g ε) (upperImage {y₀}, ∅) (P_outer, V) ∧
      P_outer.extremePoints ℝ ⊆ V

/-- Definitional equality for `IsPrimalBensonResult`. -/
theorem isPrimalBensonResult_def {q n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (ε : ℝ) (P_outer : Set (EuclideanSpace ℝ (Fin (q + 1)))) :
    IsPrimalBensonResult Γ g ε P_outer =
      (∃ (xk : Fin (q + 1) → EuclideanSpace ℝ (Fin n))
        (y₀ : EuclideanSpace ℝ (Fin (q + 1)))
        (V : Set (EuclideanSpace ℝ (Fin (q + 1)))),
        (∀ k, IsOptimalP1 Γ g (EuclideanSpace.single k 1) (xk k)) ∧
          (∀ k, y₀ k = Γ (xk k) k) ∧
          Relation.ReflTransGen (PrimalStep Γ g ε) (upperImage {y₀}, ∅) (P_outer, V) ∧
          P_outer.extremePoints ℝ ⊆ V) := by rfl

/-- Characterization of `IsPrimalBensonResult`. -/
@[simp, grind =]
theorem isPrimalBensonResult_iff {q n m : ℕ}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1))}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    {ε : ℝ} {P_outer : Set (EuclideanSpace ℝ (Fin (q + 1)))} :
    IsPrimalBensonResult Γ g ε P_outer ↔
      ∃ (xk : Fin (q + 1) → EuclideanSpace ℝ (Fin n))
        (y₀ : EuclideanSpace ℝ (Fin (q + 1)))
        (V : Set (EuclideanSpace ℝ (Fin (q + 1)))),
        (∀ k, IsOptimalP1 Γ g (EuclideanSpace.single k 1) (xk k)) ∧
          (∀ k, y₀ k = Γ (xk k) k) ∧
          Relation.ReflTransGen (PrimalStep Γ g ε) (upperImage {y₀}, ∅) (P_outer, V) ∧
          P_outer.extremePoints ℝ ⊆ V := by rfl

end PrimalAlgorithmDef

/-! ### Loop invariants, outer approximation, and uniform shift (`remark_primal`) -/

section InvariantsAndRemark

private lemma inner_single_one_eq_apply {d : ℕ} (k : Fin d)
    (z : EuclideanSpace ℝ (Fin d)) :
    ⟪EuclideanSpace.single k (1 : ℝ), z⟫ = z k := by
  simp [PiLp.inner_apply, RCLike.inner_apply, PiLp.single_apply]

private lemma upperImage_subset_init {q n m : ℕ}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1))}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    {xk : Fin (q + 1) → EuclideanSpace ℝ (Fin n)} {y₀ : EuclideanSpace ℝ (Fin (q + 1))}
    (hP1 : ∀ k, IsOptimalP1 Γ g (EuclideanSpace.single k 1) (xk k))
    (hy₀ : ∀ k, y₀ k = Γ (xk k) k) :
    upperImage (Γ '' cppFeasible g) ⊆ upperImage {y₀} := by
  intro y hy
  rw [mem_upperImage_iff] at hy ⊢
  obtain ⟨_, ⟨x, hx, rfl⟩, hle⟩ := hy
  refine ⟨y₀, Set.mem_singleton y₀, fun k ↦ ?_⟩
  have hopt := (isOptimalP1_iff.mp (hP1 k)).2 x hx
  rw [inner_single_one_eq_apply, inner_single_one_eq_apply, ← hy₀ k] at hopt
  exact hopt.trans (hle k)

private lemma upperImage_subset_cut_halfspace {q n m : ℕ}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1))}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    (hSne : (cppFeasible g).Nonempty) (hScomp : IsCompact (Γ '' cppFeasible g))
    {v : EuclideanSpace ℝ (Fin (q + 1))} {u : EuclideanSpace ℝ (Fin m)}
    {w : EuclideanSpace ℝ (Fin (q + 1))} (hD2 : IsOptimalD2 Γ g v u w) :
    upperImage (Γ '' cppFeasible g) ⊆
      {y | 0 ≤ coupling q y (dualObj (Γ '' cppFeasible g) w)} := by
  intro y hy
  let S := Γ '' cppFeasible g
  obtain ⟨_, hw_nn, hw_sum⟩ := isFeasibleD2_iff.mp (isOptimalD2_iff.mp hD2).1
  have hwT : w ∈ dualFeasibleRegion q := by
    rw [mem_dualFeasibleRegion_iff, dualWeight_eq_self_of_sum_eq_one hw_sum]
    exact hw_nn
  have hDmem : dualObj S w ∈ mocpLowerImage S := by
    rw [mocpLowerImage_def]
    refine ⟨dualObj S w, ⟨w, hwT, rfl⟩, 0, zero_mem_dualConeK q, ?_⟩
    simp
  exact weak_duality_upperImage_lowerImage (hSne.image Γ) hScomp hy hDmem

/-- Every terminal output `P_outer` of `alg:primal` contains the upper image `P` whenever the
feasible image `Γ[X]` is nonempty and compact. -/
theorem upperImage_subset_of_isPrimalBensonResult {q n m : ℕ}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1))}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    {ε : ℝ} {P_outer : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hSne : (cppFeasible g).Nonempty) (hScomp : IsCompact (Γ '' cppFeasible g))
    (hres : IsPrimalBensonResult Γ g ε P_outer) :
    upperImage (Γ '' cppFeasible g) ⊆ P_outer := by
  obtain ⟨xk, y₀, V, hP1, hy₀, hsteps, _⟩ := isPrimalBensonResult_iff.mp hres
  have hinit : upperImage (Γ '' cppFeasible g) ⊆ upperImage {y₀} :=
    upperImage_subset_init hP1 hy₀
  have hstep : ∀ st₁ st₂, PrimalStep Γ g ε st₁ st₂ →
      upperImage (Γ '' cppFeasible g) ⊆ st₁.1 →
      upperImage (Γ '' cppFeasible g) ⊆ st₂.1 := by
    intro st₁ st₂ hs hsub
    cases hs with
    | cut P' V' v hv x z u w hP2 hD2 hgap hz =>
      exact Set.subset_inter hsub (upperImage_subset_cut_halfspace hSne hScomp hD2)
    | accept => exact hsub
  have hgen : ∀ st, Relation.ReflTransGen (PrimalStep Γ g ε) (upperImage {y₀}, ∅) st →
      upperImage (Γ '' cppFeasible g) ⊆ st.1 := by
    intro st hrt
    induction hrt with
    | refl => exact hinit
    | tail _ hs ih => exact hstep _ _ hs ih
  exact hgen (P_outer, V) hsteps

private def PrimalLoopInv {q n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ) (ε : ℝ)
    (st : Set (EuclideanSpace ℝ (Fin (q + 1))) × Set (EuclideanSpace ℝ (Fin (q + 1)))) : Prop :=
  (∃ (ι : Type) (_ : Finite ι) (a : ι → EuclideanSpace ℝ (Fin (q + 1))) (c : ι → ℝ),
      st.1 = {y | ∀ i, c i ≤ ⟪a i, y⟫} ∧
      (∀ i k, 0 ≤ a i k) ∧
      (∀ k : Fin (q + 1), ∃ i, a i = EuclideanSpace.single k 1)) ∧
    (∀ v ∈ st.2, v + ε • allOnes (q + 1) ∈ upperImage (Γ '' cppFeasible g))

private lemma primalLoopInv_init {q n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ) (ε : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin (q + 1))) :
    PrimalLoopInv Γ g ε (upperImage {y₀}, ∅) := by
  refine ⟨⟨Fin (q + 1), inferInstance, fun k ↦ EuclideanSpace.single k 1, y₀, ?_, ?_, ?_⟩, ?_⟩
  · ext y
    simp only [mem_upperImage_iff, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq,
      inner_single_one_eq_apply]
  · intro i k
    simp only [PiLp.single_apply]
    split_ifs <;> norm_num
  · intro k
    exact ⟨k, rfl⟩
  · intro v hv
    exact False.elim (Set.notMem_empty v hv)

private lemma primalLoopInv_step {q n m : ℕ}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1))}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ} {ε : ℝ}
    {st₁ st₂ : Set (EuclideanSpace ℝ (Fin (q + 1))) × Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hinv : PrimalLoopInv Γ g ε st₁) (hstep : PrimalStep Γ g ε st₁ st₂) :
    PrimalLoopInv Γ g ε st₂ := by
  rcases hinv with ⟨⟨ι, hfin, a, c, hP, ha_nn, ha_basis⟩, hV⟩
  cases hstep with
  | cut P' V' v hv x z u w hP2 hD2 hgap hz =>
    let S := Γ '' cppFeasible g
    obtain ⟨_, hw_nn, hw_sum⟩ := isFeasibleD2_iff.mp (isOptimalD2_iff.mp hD2).1
    have hdw : dualWeight q (dualObj S w) = w := by
      rw [dualWeight_dualObj, dualWeight_eq_self_of_sum_eq_one hw_sum]
    refine ⟨⟨Option ι, inferInstance,
        (Option.elim · w a), (Option.elim · ((dualObj S w) (Fin.last q)) c), ?_, ?_, ?_⟩, hV⟩
    · ext y
      have hP' : P' = {y | ∀ i, c i ≤ ⟪a i, y⟫} := hP
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Option.forall, Option.elim_none,
        Option.elim_some, coupling_def, sub_nonneg]
      rw [hdw, hP']
      exact ⟨fun ⟨hy, hcut⟩ ↦ ⟨hcut, hy⟩, fun ⟨hcut, hy⟩ ↦ ⟨hy, hcut⟩⟩
    · rintro (_ | i) k
      · exact hw_nn k
      · exact ha_nn i k
    · intro k
      obtain ⟨i, hi⟩ := ha_basis k
      exact ⟨some i, hi⟩
  | accept P' V' v hv x z u w hP2 hD2 hgap hz =>
    refine ⟨⟨ι, hfin, a, c, hP, ha_nn, ha_basis⟩, ?_⟩
    intro v' hv'
    rcases Set.mem_insert_iff.mp hv' with rfl | hv_old
    · rw [isOptimalP2_def] at hP2
      rw [mem_upperImage_iff]
      obtain ⟨hx, hle⟩ := isFeasibleP2_iff.mp hP2.1
      refine ⟨Γ x, ⟨x, hx, rfl⟩, fun k ↦ ?_⟩
      have hk := hle k
      have hvk : (v' + ε • allOnes (q + 1)) k = v' k + ε := by simp
      linarith
    · exact hV v' hv_old

/-- Proposition `remark_primal`: for any MOCP with nonempty feasible set `X`, compact image
`Γ[X]`, and convex upper image `P`, any terminal result `P_outer` of `alg:primal` satisfies
`P_outer + {ε e} ⊆ P`. -/
theorem remark_primal {q n m : ℕ}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1))}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    {ε : ℝ} {P_outer : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hSne : (cppFeasible g).Nonempty) (hScomp : IsCompact (Γ '' cppFeasible g))
    (hPconv : Convex ℝ (upperImage (Γ '' cppFeasible g)))
    (hres : IsPrimalBensonResult Γ g ε P_outer) :
    (fun y ↦ y + ε • allOnes (q + 1)) '' P_outer ⊆ upperImage (Γ '' cppFeasible g) := by
  have hPsub : upperImage (Γ '' cppFeasible g) ⊆ P_outer :=
    upperImage_subset_of_isPrimalBensonResult hSne hScomp hres
  have hPne : P_outer.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hSne
    exact ⟨Γ x₀, hPsub (subset_upperImage _ ⟨x₀, hx₀, rfl⟩)⟩
  obtain ⟨xk, y₀, V, _, _, hsteps, hVsub⟩ := isPrimalBensonResult_iff.mp hres
  have hinv_end : PrimalLoopInv Γ g ε (P_outer, V) := by
    have hinv_gen : ∀ st,
        Relation.ReflTransGen (PrimalStep Γ g ε) (upperImage {y₀}, ∅) st →
        PrimalLoopInv Γ g ε st := by
      intro st hrt
      induction hrt with
      | refl => exact primalLoopInv_init Γ g ε y₀
      | tail _ hs ih => exact primalLoopInv_step ih hs
    exact hinv_gen (P_outer, V) hsteps
  rcases hinv_end with ⟨⟨ι, hfin, a, c, hP_eq, ha_nn, ha_basis⟩, hV_shift⟩
  let E := EuclideanSpace ℝ (Fin (q + 1))
  let Ppoly : Set E := {y | ∀ i, c i ≤ ⟪a i, y⟫}
  have hPpoly_eq : P_outer = Ppoly := hP_eq
  have hPpoly_ne : Ppoly.Nonempty := hPpoly_eq ▸ hPne
  have hrec_eq : (Set.recessionCone ℝ Ppoly : Set E) = nonnegOrthant (q + 1) := by
    let φ : ι → (E →ᵃ[ℝ] ℝ) := fun i ↦
      { toFun := fun y ↦ c i - ⟪a i, y⟫
        linear := -(innerSL ℝ (a i)).toLinearMap
        map_vadd' := fun y w ↦ by
          simp only [vadd_eq_add, inner_add_right, LinearMap.neg_apply,
            ContinuousLinearMap.coe_coe, innerSL_apply_apply]
          ring }
    have hPφ : Ppoly = {y : E | ∀ i, φ i y ≤ 0} := by
      ext y; simp [Ppoly, φ]
    have hneφ : {y : E | ∀ i, φ i y ≤ 0}.Nonempty := hPφ ▸ hPpoly_ne
    rw [hPφ, Set.recessionCone_setOf_forall_eq φ hneφ]
    ext v
    simp only [Set.mem_ofPred_eq, φ]
    rw [mem_nonnegOrthant_iff]
    constructor
    · intro hv k
      obtain ⟨i, hi⟩ := ha_basis k
      have hvi := hv i
      change -(innerSL ℝ (a i) v) ≤ 0 at hvi
      rw [innerSL_apply_apply, neg_nonpos, hi, inner_single_one_eq_apply] at hvi
      exact hvi
    · intro hv i
      change -(innerSL ℝ (a i) v) ≤ 0
      rw [innerSL_apply_apply, neg_nonpos, PiLp.inner_apply]
      exact Finset.sum_nonneg fun k _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial]
        exact mul_nonneg (hv k) (ha_nn i k)
  let f₀ : StrongDual ℝ E := innerSL ℝ (allOnes (q + 1))
  have hf₀_pos : ∀ v ∈ (Set.recessionCone ℝ Ppoly : Set E), v ≠ 0 → 0 < f₀ v := by
    intro v hv hv0
    rw [hrec_eq, mem_nonnegOrthant_iff] at hv
    have hne0 : ∃ k : Fin (q + 1), v k ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (by ext k; exact h k)
    obtain ⟨k₀, hk₀⟩ := hne0
    have hk₀_pos : 0 < v k₀ := lt_of_le_of_ne (hv k₀) hk₀.symm
    have hle_sum : v k₀ ≤ ∑ k : Fin (q + 1), v k :=
      Finset.single_le_sum (fun k _ ↦ hv k) (Finset.mem_univ k₀)
    change 0 < innerSL ℝ (allOnes (q + 1)) v
    rw [innerSL_apply_apply, inner_allOnes_left]
    linarith
  have hMW := polyhedron_eq_convexHull_extremePoints_add_recessionCone a c hPpoly_ne hf₀_pos
  have hMW_eq :
      Ppoly = convexHull ℝ (Ppoly.extremePoints ℝ) + (Set.recessionCone ℝ Ppoly : Set E) :=
    hMW.2.2
  have hdecomp : P_outer = convexHull ℝ (P_outer.extremePoints ℝ) + nonnegOrthant (q + 1) := by
    calc P_outer = Ppoly := hPpoly_eq
      _ = convexHull ℝ (Ppoly.extremePoints ℝ) + (Set.recessionCone ℝ Ppoly : Set E) := hMW_eq
      _ = convexHull ℝ (P_outer.extremePoints ℝ) + nonnegOrthant (q + 1) := by
            rw [hrec_eq, ← hPpoly_eq]
  rintro _ ⟨y, hy, rfl⟩
  rw [hdecomp, Set.mem_add] at hy
  obtain ⟨y_hull, hy_hull, r, hr, rfl⟩ := hy
  let Q : Set E := {z | z + ε • allOnes (q + 1) ∈ upperImage (Γ '' cppFeasible g)}
  have hQ_conv : Convex ℝ Q := by
    intro z₁ hz₁ z₂ hz₂ t₁ t₂ ht₁ ht₂ ht_sum
    change (t₁ • z₁ + t₂ • z₂) + ε • allOnes (q + 1) ∈ upperImage (Γ '' cppFeasible g)
    have hcomb : (t₁ • z₁ + t₂ • z₂) + ε • allOnes (q + 1) =
        t₁ • (z₁ + ε • allOnes (q + 1)) + t₂ • (z₂ + ε • allOnes (q + 1)) := by
      calc (t₁ • z₁ + t₂ • z₂) + ε • allOnes (q + 1)
          = (t₁ • z₁ + t₂ • z₂) + (t₁ + t₂) • (ε • allOnes (q + 1)) := by
              rw [ht_sum, one_smul]
        _ = t₁ • (z₁ + ε • allOnes (q + 1)) + t₂ • (z₂ + ε • allOnes (q + 1)) := by
            rw [add_smul, smul_add, smul_add]
            abel
    rw [hcomb]
    exact hPconv hz₁ hz₂ ht₁ ht₂ ht_sum
  have hext_Q : P_outer.extremePoints ℝ ⊆ Q := fun v hv ↦ hV_shift v (hVsub hv)
  have hy_hull_Q : y_hull ∈ Q := convexHull_min hext_Q hQ_conv hy_hull
  have hshift : (y_hull + r) + ε • allOnes (q + 1) = (y_hull + ε • allOnes (q + 1)) + r := by
    abel
  dsimp only
  rw [hshift, ← upperImage_add_nonnegOrthant (Γ '' cppFeasible g)]
  exact Set.mem_add.mpr ⟨y_hull + ε • allOnes (q + 1), hy_hull_Q, r, hr, rfl⟩

end InvariantsAndRemark

/-! ### Hausdorff bounds for `(MOCP)`, sharpness (`ex_p1`), and `(CPP)` (`prop:primaldis`) -/

section ErrorBoundsAndExample

/-- Proposition `prop:pouter`: for any MOCP with nonempty feasible set `X`, compact image `Γ[X]`,
convex upper image `P`, and tolerance `0 < ε`, any terminal output `P_outer` of `alg:primal`
satisfies `d_H(P_outer, P) ≤ ε √(q + 1)`. -/
theorem prop_pouter {q n m : ℕ}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1))}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    {ε : ℝ} {P_outer : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hSne : (cppFeasible g).Nonempty) (hScomp : IsCompact (Γ '' cppFeasible g))
    (hPconv : Convex ℝ (upperImage (Γ '' cppFeasible g)))
    (hε : 0 < ε) (hres : IsPrimalBensonResult Γ g ε P_outer) :
    Metric.hausdorffDist P_outer (upperImage (Γ '' cppFeasible g)) ≤ ε * √((q : ℝ) + 1) := by
  have hadd := remark_primal hSne hScomp hPconv hres
  have hsub := upperImage_subset_of_isPrimalBensonResult hSne hScomp hres
  have hd := hausdorffDist_le_of_add_subset (ε • allOnes (q + 1)) hadd hsub
  rw [Metric.hausdorffDist_comm] at hd
  have hnorm : ‖ε • allOnes (q + 1)‖ = ε * √((q : ℝ) + 1) := by
    rw [norm_smul, Real.norm_of_nonneg hε.le, norm_allOnes, Nat.cast_add, Nat.cast_one]
  exact hd.trans_eq hnorm

private lemma isExtendedConvex_indicator {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} [DecidablePred (· ∈ S)] (hS : Convex ℝ S) :
    IsExtendedConvex (fun x ↦ if x ∈ S then (0 : WithTop ℝ) else ⊤) := by
  rw [isExtendedConvex_iff]
  have hzero : (0 : WithTop ℝ).toEReal = 0 := by
    change ((0 : ℝ) : WithTop ℝ).toEReal = 0
    rw [WithTop.toEReal_coe]
    rfl
  intro x y a b ha hb hab
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · have hxy : a • x + b • y ∈ S := hS hx hy ha hb hab
    simp [hx, hy, hxy, hzero]
  · simp only [hy, ↓reduceIte, WithTop.toEReal_top]
    by_cases hb0 : b = 0
    · subst hb0
      have ha1 : a = 1 := by linarith
      subst ha1
      simp [hx]
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hterm1 : 0 ≤ (a : EReal) * ((if x ∈ S then (0 : WithTop ℝ) else ⊤).toEReal) := by
        by_cases hx' : x ∈ S
        · simp [hx', hzero]
        · simp [hx', mul_nonneg (EReal.coe_nonneg.mpr ha) le_top]
      have hterm2 : (b : EReal) * ⊤ = ⊤ := EReal.coe_mul_top_of_pos hb_pos
      rw [hterm2, EReal.add_top_of_ne_bot]
      · exact le_top
      · exact ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hterm1)
  · simp only [hx, ↓reduceIte, WithTop.toEReal_top]
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      simp [hy]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hterm2 : 0 ≤ (b : EReal) * ((if y ∈ S then (0 : WithTop ℝ) else ⊤).toEReal) := by
        by_cases hy' : y ∈ S
        · simp [hy', hzero]
        · simp [hy', mul_nonneg (EReal.coe_nonneg.mpr hb) le_top]
      have hterm1 : (a : EReal) * ⊤ = ⊤ := EReal.coe_mul_top_of_pos ha_pos
      rw [hterm1, EReal.top_add_of_ne_bot]
      · exact le_top
      · exact ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hterm2)
  · simp only [hx, hy, ↓reduceIte, WithTop.toEReal_top]
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      simp [hy]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hterm2 : 0 ≤ (b : EReal) * (⊤ : EReal) :=
        mul_nonneg (EReal.coe_nonneg.mpr hb) le_top
      rw [EReal.coe_mul_top_of_pos ha_pos, EReal.top_add_of_ne_bot]
      · exact le_top
      · exact ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hterm2)

/-- Exact Hausdorff distance calculation for Example `ex_p1` (valid for all `q : ℕ`). -/
theorem ex_p1_hausdorffDist (q : ℕ) :
    let ε : ℝ := 1 / ((q : ℝ) + 1)
    let P : Set (EuclideanSpace ℝ (Fin (q + 1))) :=
      {x | (∀ i, -(1 / ((q : ℝ) + 1)) ≤ x i) ∧ 1 ≤ ∑ i, (x i + 1 / ((q : ℝ) + 1))}
    let y₀ : EuclideanSpace ℝ (Fin (q + 1)) := -(1 / ((q : ℝ) + 1)) • allOnes (q + 1)
    let P_outer : Set (EuclideanSpace ℝ (Fin (q + 1))) := upperImage {y₀}
    Metric.hausdorffDist P_outer P = ε * √((q : ℝ) + 1) := by
  intro ε P y₀ P_outer
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hε_pos : 0 < ε := div_pos zero_lt_one hq1_pos
  have hy₀_apply : ∀ i, y₀ i = -ε := fun i ↦ by
    simp [y₀, ε]
  have hP_sub : P ⊆ P_outer := by
    intro x hx
    rw [mem_upperImage_iff]
    exact ⟨y₀, Set.mem_singleton y₀, fun i ↦ by rw [hy₀_apply i]; exact hx.1 i⟩
  have hadd : (fun y ↦ y + ε • allOnes (q + 1)) '' P_outer ⊆ P := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_upperImage_iff] at hy
    obtain ⟨_, rfl, hy_ge⟩ := hy
    constructor
    · intro i
      have hi := hy_ge i
      rw [hy₀_apply i] at hi
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, allOnes_apply, mul_one]
      linarith
    · have hsum_lb : ∑ i : Fin (q + 1), (0 : ℝ) ≤ ∑ i : Fin (q + 1), (y i + ε) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi := hy_ge i
        rw [hy₀_apply i] at hi
        linarith
      simp only [Finset.sum_const_zero] at hsum_lb
      have hsum_eq : ∑ i : Fin (q + 1), ((y + ε • allOnes (q + 1)) i + ε) =
          (∑ i : Fin (q + 1), (y i + ε)) + ∑ _ : Fin (q + 1), ε := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, allOnes_apply, mul_one]
      have hcard_eps : ∑ _ : Fin (q + 1), ε = 1 := by
        simp [ε, hq1_pos.ne']
      rw [hsum_eq, hcard_eps]
      linarith
  obtain ⟨hed_ne_top, hdist_le⟩ :=
    hausdorffEDist_ne_top_and_hausdorffDist_le_of_add_subset (ε • allOnes (q + 1)) hadd hP_sub
  rw [Metric.hausdorffDist_comm] at hdist_le
  rw [Metric.hausdorffEDist_comm] at hed_ne_top
  have hnorm_eq : ‖ε • allOnes (q + 1)‖ = ε * √((q : ℝ) + 1) := by
    rw [norm_smul, Real.norm_of_nonneg hε_pos.le, norm_allOnes, Nat.cast_add, Nat.cast_one]
  have hle : Metric.hausdorffDist P_outer P ≤ ε * √((q : ℝ) + 1) := hdist_le.trans_eq hnorm_eq
  have hP_ne : P.Nonempty := by
    refine ⟨0, fun i ↦ ?_, ?_⟩
    · simp only [PiLp.zero_apply]
      linarith
    · simp [hq1_pos.ne']
  have hy₀_mem : y₀ ∈ P_outer := subset_upperImage {y₀} (Set.mem_singleton y₀)
  have hge : ε * √((q : ℝ) + 1) ≤ Metric.hausdorffDist P_outer P := by
    refine le_hausdorffDist_of_mem_forall_le hy₀_mem hP_ne hed_ne_top fun x hx ↦ ?_
    have hcs : ⟪allOnes (q + 1), x - y₀⟫ ≤ ‖allOnes (q + 1)‖ * ‖x - y₀‖ :=
      (Real.le_norm_self _).trans (norm_inner_le_norm _ _)
    have hinner_ge : 1 ≤ ⟪allOnes (q + 1), x - y₀⟫ := by
      rw [inner_allOnes_left]
      have hsum_eq : ∑ i : Fin (q + 1), (x - y₀) i = ∑ i : Fin (q + 1), (x i + ε) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [hy₀_apply i, sub_neg_eq_add]
      rw [hsum_eq]
      exact hx.2
    have hsqrt_pos : 0 < √((q : ℝ) + 1) := Real.sqrt_pos.mpr hq1_pos
    have hnorm_all : ‖allOnes (q + 1)‖ = √((q : ℝ) + 1) := by
      rw [norm_allOnes, Nat.cast_add, Nat.cast_one]
    rw [hnorm_all] at hcs
    have hdist_eq : dist y₀ x = ‖x - y₀‖ := dist_eq_norm' y₀ x
    have hmul_le : 1 ≤ √((q : ℝ) + 1) * dist y₀ x := by
      rw [hdist_eq]
      exact hinner_ge.trans hcs
    have heps_eq : ε * √((q : ℝ) + 1) = 1 / √((q : ℝ) + 1) := by
      have hsq : √((q : ℝ) + 1) ^ 2 = (q : ℝ) + 1 := Real.sq_sqrt hq1_pos.le
      dsimp [ε]
      field_simp [hq1_pos.ne', hsqrt_pos.ne']
      exact hsq
    rw [heps_eq, div_le_iff₀' hsqrt_pos]
    exact hmul_le
  exact le_antisymm hle hge

/-- Example `ex_p1`: for `1 ≤ q` and `ε = 1 / (q + 1)`, the MOCP on
`P = {x ∈ ℝ^{q+1} | x + ε e ≥ 0, e^T (x + ε e) ≥ 1}` with `Γ = id` terminates in one `accept`
step at the initial outer approximation `P_outer = {-ε e} + ℝ^{q+1}_+`, attaining the exact
worst-case Hausdorff error `ε √(q + 1)`. -/
theorem ex_p1 {q : ℕ} (hq : 1 ≤ q) :
    let ε : ℝ := 1 / ((q : ℝ) + 1)
    let P : Set (EuclideanSpace ℝ (Fin (q + 1))) :=
      {x | (∀ i, -(1 / ((q : ℝ) + 1)) ≤ x i) ∧ 1 ≤ ∑ i, (x i + 1 / ((q : ℝ) + 1))}
    let g₀ : EuclideanSpace ℝ (Fin (q + 1)) → WithTop ℝ :=
      fun x ↦ if x ∈ P then (0 : WithTop ℝ) else ⊤
    let y₀ : EuclideanSpace ℝ (Fin (q + 1)) := -(1 / ((q : ℝ) + 1)) • allOnes (q + 1)
    let P_outer : Set (EuclideanSpace ℝ (Fin (q + 1))) := upperImage {y₀}
    IsExtendedConvex g₀ ∧ cppFeasible ![g₀] = P ∧ upperImage P = P ∧
      IsPrimalBensonResult id ![g₀] ε P_outer ∧
      Metric.hausdorffDist P_outer P = ε * √((q : ℝ) + 1) := by
  classical
  intro ε P g₀ y₀ P_outer
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hε_pos : 0 < ε := div_pos zero_lt_one hq1_pos
  have hy₀_apply : ∀ i, y₀ i = -ε := fun i ↦ by
    simp [y₀, ε]
  have hP_conv : Convex ℝ P := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    refine ⟨fun i ↦ ?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_left (hx₁.1 i) ha
      have h2 := mul_le_mul_of_nonneg_left (hx₂.1 i) hb
      have hcoord : (a • x₁ + b • x₂) i = a * x₁ i + b * x₂ i := by simp
      rw [hcoord]
      calc -(1 / ((q : ℝ) + 1))
          = a * -(1 / ((q : ℝ) + 1)) + b * -(1 / ((q : ℝ) + 1)) := by
              rw [← add_mul, hab, one_mul]
        _ ≤ a * x₁ i + b * x₂ i := add_le_add h1 h2
    · have h1 := mul_le_mul_of_nonneg_left hx₁.2 ha
      have h2 := mul_le_mul_of_nonneg_left hx₂.2 hb
      have hsum : ∑ i : Fin (q + 1), ((a • x₁ + b • x₂) i + ε) =
          a * (∑ i : Fin (q + 1), (x₁ i + ε)) + b * (∑ i : Fin (q + 1), (x₂ i + ε)) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        calc a * x₁ i + b * x₂ i + ε = a * x₁ i + b * x₂ i + (a + b) * ε := by
              rw [hab, one_mul]
          _ = a * (x₁ i + ε) + b * (x₂ i + ε) := by ring
      rw [hsum]
      linarith
  have hg₀_conv : IsExtendedConvex g₀ := by
    convert isExtendedConvex_indicator hP_conv
  have hfeas_eq : cppFeasible ![g₀] = P := by
    ext x
    simp only [mem_cppFeasible_iff, Fin.forall_fin_one, Matrix.cons_val_zero]
    by_cases hx : x ∈ P
    · simp [g₀, hx]
    · simp [g₀, hx]
  have hupper_eq : upperImage P = P := by
    apply Subset.antisymm
    · intro y hy
      rw [mem_upperImage_iff] at hy
      obtain ⟨s, hs, hle⟩ := hy
      refine ⟨fun i ↦ (hs.1 i).trans (hle i), ?_⟩
      exact hs.2.trans (Finset.sum_le_sum fun i _ ↦ by linarith [hle i])
    · exact subset_upperImage P
  have hres : IsPrimalBensonResult id ![g₀] ε P_outer := by
    have hne_one : (1 : Fin (q + 1)) ≠ 0 := by
      intro h
      have hval := congrArg Fin.val h
      have h1lt : 1 < q + 1 := Nat.succ_le_succ hq
      simp [Nat.mod_eq_of_lt h1lt] at hval
    let xk : Fin (q + 1) → EuclideanSpace ℝ (Fin (q + 1)) :=
      fun k ↦ y₀ + EuclideanSpace.single (k + 1) (1 : ℝ)
    have hxk_P : ∀ k, xk k ∈ P := by
      intro k
      constructor
      · intro i
        simp only [xk, PiLp.add_apply, hy₀_apply, PiLp.single_apply]
        dsimp [ε]
        split_ifs <;> linarith
      · have hsum : ∑ i : Fin (q + 1), (xk k i + ε) =
            ∑ i : Fin (q + 1), EuclideanSpace.single (k + 1) (1 : ℝ) i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [xk, hy₀_apply]
        rw [hsum, Finset.sum_eq_single (k + 1)]
        · simp
        · intro i _ hi
          simp [hi]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
    have hxk_k : ∀ k, (xk k) k = y₀ k := by
      intro k
      have hk_ne : k ≠ k + 1 := by
        intro heq
        exact hne_one (by simpa using (sub_eq_zero.mpr heq.symm))
      simp [xk, hk_ne]
    have hP1 : ∀ k, IsOptimalP1 id ![g₀] (EuclideanSpace.single k 1) (xk k) := by
      intro k
      refine isOptimalP1_iff.mpr ⟨hfeas_eq.symm ▸ hxk_P k, fun x' hx' ↦ ?_⟩
      rw [hfeas_eq] at hx'
      simp only [id_eq, inner_single_one_eq_apply, hxk_k k, hy₀_apply]
      exact hx'.1 k
    have hext_eq : P_outer.extremePoints ℝ = {y₀} := by
      ext y
      constructor
      · intro hy
        rw [Set.mem_singleton_iff]
        by_contra hne
        have hy_ge : ∀ i, y₀ i ≤ y i := by
          have hyP := hy.1
          rw [mem_upperImage_iff] at hyP
          obtain ⟨_, rfl, hle⟩ := hyP
          exact hle
        let r : EuclideanSpace ℝ (Fin (q + 1)) := y - y₀
        have hy0_mem : y₀ ∈ P_outer := subset_upperImage {y₀} (Set.mem_singleton y₀)
        have hy2_mem : y₀ + (2 : ℝ) • r ∈ P_outer := by
          rw [mem_upperImage_iff]
          refine ⟨y₀, Set.mem_singleton y₀, fun i ↦ ?_⟩
          have hr_nn : 0 ≤ r i := sub_nonneg.mpr (hy_ge i)
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linarith
        have hseg : y ∈ openSegment ℝ y₀ (y₀ + (2 : ℝ) • r) := by
          refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
          dsimp [r]
          module
        have heq := hy.2 hy0_mem hy2_mem hseg
        have h2r : (2 : ℝ) • r = 0 := by
          simpa using (congrArg (· - y₀) heq).symm
        have hr0 : r = 0 := (smul_eq_zero.mp h2r).resolve_left (by norm_num)
        exact hne (sub_eq_zero.mp hr0)
      · rintro rfl
        refine ⟨subset_upperImage {y₀} (Set.mem_singleton y₀), fun a ha b hb hab ↦ ?_⟩
        rw [mem_upperImage_iff] at ha hb
        obtain ⟨_, rfl, ha_ge⟩ := ha
        obtain ⟨_, rfl, hb_ge⟩ := hb
        rcases hab with ⟨t₁, t₂, ht₁, ht₂, ht_sum, hab_eq⟩
        ext i
        have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin (q + 1)) ↦ z i) hab_eq
        have hcomb : t₁ * (a i - y₀ i) + t₂ * (b i - y₀ i) = 0 := by
          calc t₁ * (a i - y₀ i) + t₂ * (b i - y₀ i)
              = (t₁ * a i + t₂ * b i) - (t₁ + t₂) * y₀ i := by ring
            _ = y₀ i - 1 * y₀ i := by
                have h' : t₁ * a i + t₂ * b i = y₀ i := by simpa using hcoord
                rw [h', ht_sum]
            _ = 0 := by ring
        have ha_nn : 0 ≤ t₁ * (a i - y₀ i) := mul_nonneg ht₁.le (sub_nonneg.mpr (ha_ge i))
        have hb_nn : 0 ≤ t₂ * (b i - y₀ i) := mul_nonneg ht₂.le (sub_nonneg.mpr (hb_ge i))
        have hzero : t₁ * (a i - y₀ i) = 0 := by linarith
        rcases mul_eq_zero.mp hzero with ht10 | hdiff0
        · exact False.elim (ht₁.ne' ht10)
        · exact sub_eq_zero.mp hdiff0
    have hP2 : IsOptimalP2 id ![g₀] y₀ 0 ε := by
      rw [isOptimalP2_def]
      refine ⟨isFeasibleP2_iff.mpr ⟨hfeas_eq.symm ▸ ⟨fun i ↦ ?_, ?_⟩, fun k ↦ ?_⟩,
        fun x' z' h' ↦ ?_⟩
      · simp only [PiLp.zero_apply]
        linarith
      · simp [hq1_pos.ne']
      · simp [hy₀_apply k]
      · obtain ⟨hx', hle'⟩ := isFeasibleP2_iff.mp h'
        rw [hfeas_eq] at hx'
        have hsum_le : ∑ k : Fin (q + 1), (x' k + ε) ≤ ∑ _ : Fin (q + 1), z' := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hk := hle' k
          simp only [id_eq, hy₀_apply k] at hk
          linarith
        have h1le : 1 ≤ ((q : ℝ) + 1) * z' := by
          have hsum_rhs : ∑ _ : Fin (q + 1), z' = ((q : ℝ) + 1) * z' := by
            simp
          exact hx'.2.trans (hsum_le.trans_eq hsum_rhs)
        rw [show ε = 1 / ((q : ℝ) + 1) from rfl, div_le_iff₀' hq1_pos]
        exact h1le
    let w : EuclideanSpace ℝ (Fin (q + 1)) := ε • allOnes (q + 1)
    let u : EuclideanSpace ℝ (Fin 1) := allOnes 1
    have hD2_feas : IsFeasibleD2 u w := by
      refine isFeasibleD2_iff.mpr ⟨fun _ ↦ by simp [u], fun k ↦ ?_, ?_⟩
      · simp [w, hε_pos.le]
      · simp [w, ε, hq1_pos.ne']
    have hzero_ereal : (0 : WithTop ℝ).toEReal = 0 := by
      change ((0 : ℝ) : WithTop ℝ).toEReal = 0
      rw [WithTop.toEReal_coe]
      rfl
    have hdual1 : dualObj1 id ![g₀] w u = (0 : EReal) := by
      rw [dualObj1_def]
      apply le_antisymm
      · refine (iInf_le (lagrangian id ![g₀] w u) 0).trans_eq ?_
        have h0P : (0 : EuclideanSpace ℝ (Fin (q + 1))) ∈ P := by
          refine ⟨fun i ↦ ?_, ?_⟩
          · simp only [PiLp.zero_apply]; linarith
          · simp [hq1_pos.ne']
        simp [lagrangian_def, g₀, h0P, hzero_ereal]
      · refine le_iInf fun x' ↦ ?_
        rw [lagrangian_def, Fin.sum_univ_one]
        simp only [Matrix.cons_val_zero, u, allOnes_apply, EReal.coe_one, one_mul, id_eq]
        by_cases hx' : x' ∈ P
        · simp only [g₀, hx', ↓reduceIte, hzero_ereal, add_zero, EReal.coe_nonneg]
          have hinner : ⟪w, x'⟫ = ε * ∑ k : Fin (q + 1), x' k := by
            simp [w, inner_smul_left, inner_allOnes_left]
          have hsum_nn : 0 ≤ ∑ k : Fin (q + 1), x' k := by
            have h2 := hx'.2
            have hsplit : ∑ k : Fin (q + 1), (x' k + ε) =
                (∑ k : Fin (q + 1), x' k) + ∑ _ : Fin (q + 1), ε := Finset.sum_add_distrib
            have hce : ∑ _ : Fin (q + 1), ε = 1 := by
              simp [ε, hq1_pos.ne']
            linarith
          rw [hinner]
          exact mul_nonneg hε_pos.le hsum_nn
        · simp only [g₀, hx', ↓reduceIte, WithTop.toEReal_top]
          rw [EReal.coe_add_top]
          exact le_top
    have hgap : (ε : EReal) = dualObj2 id ![g₀] y₀ u w := by
      rw [dualObj2_def, hdual1]
      have hinner : ⟪w, y₀⟫ = -ε := by
        rw [PiLp.inner_apply]
        have hterm : ∀ k : Fin (q + 1), ⟪w k, y₀ k⟫ = -(ε * ε) := fun k ↦ by
          simp [w, hy₀_apply k, RCLike.inner_apply]
        simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        push_cast
        have hqε : ((q : ℝ) + 1) * ε = 1 := by
          dsimp [ε]
          field_simp [hq1_pos.ne']
        calc ((q : ℝ) + 1) * -(ε * ε) = -(((q : ℝ) + 1) * ε * ε) := by ring
          _ = -(1 * ε) := by rw [hqε]
          _ = -ε := by ring
      rw [hinner, EReal.coe_neg, zero_sub, neg_neg]
    have hP2_feas : IsFeasibleP2 id ![g₀] y₀ 0 ε := ((isOptimalP2_def _ _ _ _ _).mp hP2).1
    have hD2 : IsOptimalD2 id ![g₀] y₀ u w :=
      isOptimalD2_iff.mpr
        ⟨hD2_feas, fun u' w' hD2' ↦ (weakDuality_P2_D2 id ![g₀] hP2_feas hD2').trans_eq hgap⟩
    have hstep : PrimalStep id ![g₀] ε (upperImage {y₀}, ∅) (P_outer, {y₀}) := by
      have hv_mem : y₀ ∈ P_outer.extremePoints ℝ \ ∅ := by
        rw [hext_eq]
        exact ⟨Set.mem_singleton y₀, Set.notMem_empty y₀⟩
      simpa using PrimalStep.accept P_outer ∅ y₀ hv_mem 0 ε u w hP2 hD2 hgap le_rfl
    refine ⟨xk, y₀, {y₀}, hP1, fun k ↦ (hxk_k k).symm,
      Relation.ReflTransGen.single hstep, ?_⟩
    rw [hext_eq]
  exact ⟨hg₀_conv, hfeas_eq, hupper_eq, hres, ex_p1_hausdorffDist q⟩

/-- Theorem `prop:primaldis`: for any `(CPP)` instance (`1 ≤ q`) whose feasible set `X` is a
convex body, applying `alg:primal` with tolerance `0 < ε` to the associated `(MOCP)` yields an
outer approximation `Y_outer = π[P_outer ∩ H] ⊇ Y` with
`d_H(Y_outer, Y) ≤ ε √(q^2 + q - 1)`. -/
theorem prop_primaldis {q n m : ℕ} (hq : 1 ≤ q)
    {G : Matrix (Fin q) (Fin n) ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    (hX : Convex.IsConvexBody (cppFeasible g))
    {ε : ℝ} (hε : 0 < ε)
    {P_outer : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hres : IsPrimalBensonResult (mocpLift G) g ε P_outer) :
    let Y_outer : Set (EuclideanSpace ℝ (Fin q)) :=
      dropLast q '' (P_outer ∩ zeroSumHyperplane q)
    cppImage G g ⊆ Y_outer ∧
      Metric.hausdorffDist Y_outer (cppImage G g) ≤ ε * √((q : ℝ) ^ 2 + q - 1) := by
  intro Y_outer
  have hSne : (cppFeasible g).Nonempty := hX.nonempty
  have hScomp : IsCompact (mocpLift G '' cppFeasible g) :=
    isCompact_mocpLift_image G hX.isCompact
  have hPconv : Convex ℝ (upperImage (mocpLift G '' cppFeasible g)) := by
    rw [← mocpUpperImage_def]
    exact convex_mocpUpperImage G hX.convex
  have hPouter_sub : mocpUpperImage G g ⊆ P_outer := by
    rw [mocpUpperImage_def]
    exact upperImage_subset_of_isPrimalBensonResult hSne hScomp hres
  have hYsub : cppImage G g ⊆ Y_outer := prop_appY_outer hPouter_sub
  refine ⟨hYsub, ?_⟩
  have hshift := remark_primal hSne hScomp hPconv hres
  have hr_nn : 0 ≤ ε * √((q : ℝ) ^ 2 + q - 1) := mul_nonneg hε.le (Real.sqrt_nonneg _)
  refine Metric.hausdorffDist_le_of_mem_dist hr_nn ?_ ?_
  · intro vBar hvBar
    have hv_P : liftToZeroSum q vBar ∈ P_outer :=
      mem_dropLast_inter_zeroSumHyperplane_iff.mp hvBar
    have hv_shift : liftToZeroSum q vBar + ε • allOnes (q + 1) ∈
        upperImage (mocpLift G '' cppFeasible g) :=
      hshift ⟨liftToZeroSum q vBar, hv_P, rfl⟩
    rw [mem_upperImage_iff] at hv_shift
    obtain ⟨_, ⟨x, hx, rfl⟩, hle⟩ := hv_shift
    let oBar : EuclideanSpace ℝ (Fin q) := Matrix.toEuclideanLin G x
    refine ⟨oBar, mem_cppImage_iff.mpr ⟨x, hx, rfl⟩, ?_⟩
    let t : EuclideanSpace ℝ (Fin q) := oBar - vBar
    have hcoord : ∀ i : Fin q, t i ≤ ε := by
      intro i
      have hi := hle i.castSucc
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, allOnes_apply, mul_one,
        liftToZeroSum_apply_castSucc, mocpLift_def] at hi
      have hti : t i = Matrix.toEuclideanLin G x i - vBar i := rfl
      rw [hti]
      linarith
    have hsum : -∑ i : Fin q, t i ≤ ε := by
      have hlast := hle (Fin.last q)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, allOnes_apply, mul_one,
        liftToZeroSum_apply_last, mocpLift_def] at hlast
      have hsum_t : ∑ i : Fin q, t i = (∑ i : Fin q, oBar i) - ∑ i : Fin q, vBar i := by
        simp [t, Finset.sum_sub_distrib]
      rw [hsum_t]
      linarith
    have hnorm := norm_le_of_neg_sum_le_and_coord_le hq hε.le hsum hcoord
    rw [dist_eq_norm]
    simpa [t, norm_sub_rev] using hnorm
  · intro b hb
    exact ⟨b, hYsub hb, by simp [hr_nn]⟩

end ErrorBoundsAndExample

end Papers.arxiv_2103_06613
