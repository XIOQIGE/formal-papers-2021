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
# Error Bounds for the Dual Benson-Type Algorithm

Formalization of Section 4 (`sec:dual`) of Löhne–Zhao–Shao (`arXiv:2103.06613`), excluding the
tightness examples (formalized separately):

- Initial dual outer approximation `initialDualOuter` (`D₀`) and its H-representation
  `mem_initialDualOuter_iff`.
- Transition relation `DualStep` modeling Algorithm `alg:dual` on `(Γ, g, ε)` and terminal
  predicate `IsDualBensonResult`, together with its inductive finite-cut invariant
  (`dualStep_reflTransGen_invariant`, `exists_finset_invariant_of_isDualBensonResult`) and
  dual-inclusion property (`lowerImage_subset_dualOuter_of_isDualBensonResult`).
- Shifting inclusion `dualOuter_sub_single_last_subset_lowerImage`, Proposition `prop:dual`
  (`prop_dual`), inner inclusion `pInner_subset_upperImage`, and Proposition `prop:douter`
  (`prop_douter`).
- Specialization to `(CPP)`: Proposition `prop:dual2` (`prop_dual2`) and Theorem `Huas:dual`
  (`hausdorffDist_dual_cpp`).

## Main declarations

- `Papers.arxiv_2103_06613.initialDualOuter`,
  `Papers.arxiv_2103_06613.mem_initialDualOuter_iff`
- `Papers.arxiv_2103_06613.DualStep`, `Papers.arxiv_2103_06613.IsDualBensonResult`
- `Papers.arxiv_2103_06613.dualStep_reflTransGen_invariant`,
  `Papers.arxiv_2103_06613.exists_finset_invariant_of_isDualBensonResult`,
  `Papers.arxiv_2103_06613.lowerImage_subset_dualOuter_of_isDualBensonResult`
- `Papers.arxiv_2103_06613.dualOuter_sub_single_last_subset_lowerImage`
- `Papers.arxiv_2103_06613.prop_dual`, `Papers.arxiv_2103_06613.pInner_subset_upperImage`,
  `Papers.arxiv_2103_06613.prop_douter`
- `Papers.arxiv_2103_06613.prop_dual2`, `Papers.arxiv_2103_06613.hausdorffDist_dual_cpp`

## Source correspondence

- `main.tex` §4 (``):
  ``, ``, ``, ``,
  ``, and ``. (In `hausdorffDist_dual_cpp`, redundant rank
  and `IsExtendedConvex` assumptions are omitted since `Convex.IsConvexBody` on `cppFeasible g`
  already provides nonemptiness, compactness, and convexity of `mocpLift G '' cppFeasible g`.)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_06613

open Set
open scoped BigOperators Pointwise RealInnerProductSpace

/-! ### Initial dual outer approximation and dual Benson algorithm -/

section DualBensonAlgorithm

/-- Initial outer polyhedral approximation
`D₀ = {y* ∈ ℝ^{q+1} | ∀ y ∈ {y₀} + ℝ^{q+1}_+, φ(y, y*) ≥ 0}` for the dual Benson algorithm. -/
noncomputable def initialDualOuter (q : ℕ) (y₀ : EuclideanSpace ℝ (Fin (q + 1))) :
    Set (EuclideanSpace ℝ (Fin (q + 1))) :=
  {yStar | ∀ y ∈ upperImage {y₀}, 0 ≤ coupling q y yStar}

/-- Definitional equality for `initialDualOuter`. -/
theorem initialDualOuter_def (q : ℕ) (y₀ : EuclideanSpace ℝ (Fin (q + 1))) :
    initialDualOuter q y₀ = {yStar | ∀ y ∈ upperImage {y₀}, 0 ≤ coupling q y yStar} := by rfl

/-- Membership in `initialDualOuter q y₀` holds iff `w(y*) ≥ 0` and `φ(y₀, y*) ≥ 0`. -/
@[simp, grind =]
theorem mem_initialDualOuter_iff {q : ℕ} {y₀ yStar : EuclideanSpace ℝ (Fin (q + 1))} :
    yStar ∈ initialDualOuter q y₀ ↔
      yStar ∈ dualFeasibleRegion q ∧ 0 ≤ coupling q y₀ yStar := by
  constructor
  · intro hy
    rw [initialDualOuter_def, Set.mem_ofPred_eq] at hy
    rw [mem_dualFeasibleRegion_iff]
    refine ⟨fun i ↦ ?_, hy y₀ (subset_upperImage {y₀} rfl)⟩
    by_contra hneg
    have hi_neg : dualWeight q yStar i < 0 := lt_of_not_ge hneg
    let t : ℝ := (|coupling q y₀ yStar| + 1) / (-dualWeight q yStar i)
    have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.mpr hi_neg)
    have hy_mem : y₀ + t • EuclideanSpace.single i (1 : ℝ) ∈ upperImage {y₀} := by
      rw [upperImage_def]
      refine Set.mem_add.mpr ⟨y₀, rfl, t • EuclideanSpace.single i (1 : ℝ), ?_, rfl⟩
      refine smul_mem_nonnegOrthant ht_pos.le (mem_nonnegOrthant_iff.mpr fun j ↦ ?_)
      simp [PiLp.single_apply]
      split_ifs <;> norm_num
    have hcoupl := hy _ hy_mem
    rw [coupling_add_vector_left, inner_smul_right] at hcoupl
    have hinner :
        ⟪dualWeight q yStar, EuclideanSpace.single i (1 : ℝ)⟫ = dualWeight q yStar i := by
      rw [PiLp.inner_apply]
      simp [PiLp.single_apply, RCLike.inner_apply]
    rw [hinner] at hcoupl
    have hmul : t * dualWeight q yStar i = -(|coupling q y₀ yStar| + 1) := by
      dsimp [t]
      field_simp [hi_neg.ne]
    linarith [le_abs_self (coupling q y₀ yStar)]
  · rintro ⟨hyT, hy₀⟩ y hy
    rw [mem_dualFeasibleRegion_iff] at hyT
    rw [upperImage_def, Set.mem_add] at hy
    obtain ⟨_, rfl, r, hr, rfl⟩ := hy
    rw [mem_nonnegOrthant_iff] at hr
    rw [coupling_add_vector_left]
    have hr_inner : 0 ≤ ⟪dualWeight q yStar, r⟫ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_nonneg fun i _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial]
        exact mul_nonneg (hr i) (hyT i)
    linarith

/-- Single iteration `(D_outer, T) → (D_outer', T')` of the dual Benson-type algorithm on
`(Γ, g, ε)`. -/
inductive DualStep {q n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin (q + 1))) × Set (EuclideanSpace ℝ (Fin (q + 1))) →
    Set (EuclideanSpace ℝ (Fin (q + 1))) × Set (EuclideanSpace ℝ (Fin (q + 1))) → Prop
  | cut {D_outer T : Set (EuclideanSpace ℝ (Fin (q + 1)))}
      {t : EuclideanSpace ℝ (Fin (q + 1))} {x : EuclideanSpace ℝ (Fin n)}
      (ht : t ∈ D_outer.extremePoints ℝ \ T)
      (hx : IsOptimalP1 Γ g (dualWeight q t) x)
      (hcut : coupling q (Γ x) t < -ε) :
      DualStep Γ g ε (D_outer, T)
        (D_outer ∩ {yStar | 0 ≤ coupling q (Γ x) yStar}, T)
  | accept {D_outer T : Set (EuclideanSpace ℝ (Fin (q + 1)))}
      {t : EuclideanSpace ℝ (Fin (q + 1))} {x : EuclideanSpace ℝ (Fin n)}
      (ht : t ∈ D_outer.extremePoints ℝ \ T)
      (hx : IsOptimalP1 Γ g (dualWeight q t) x)
      (hacc : -ε ≤ coupling q (Γ x) t) :
      DualStep Γ g ε (D_outer, T) (D_outer, insert t T)

/-- Terminal output condition for the dual Benson-type algorithm on `(Γ, g, ε)`: starting from
`(initialDualOuter q (Γ xBar), ∅)` for a positive-weight `(P₁(wBar))` solution `xBar`, a finite
sequence of `DualStep` transitions reaches `(D_outer, T)` with `D_outer.extremePoints ℝ ⊆ T` and
`P_inner = {y | ∀ yStar ∈ D_outer, 0 ≤ coupling q y yStar}`. -/
def IsDualBensonResult {q n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (ε : ℝ)
    (D_outer P_inner : Set (EuclideanSpace ℝ (Fin (q + 1)))) : Prop :=
  ∃ (wBar : EuclideanSpace ℝ (Fin (q + 1))) (xBar : EuclideanSpace ℝ (Fin n))
    (T : Set (EuclideanSpace ℝ (Fin (q + 1)))),
    (∀ k, 0 < wBar k) ∧ ∑ k, wBar k = 1 ∧ IsOptimalP1 Γ g wBar xBar ∧
      Relation.ReflTransGen (DualStep Γ g ε) (initialDualOuter q (Γ xBar), ∅) (D_outer, T) ∧
      D_outer.extremePoints ℝ ⊆ T ∧
      P_inner = {y | ∀ yStar ∈ D_outer, 0 ≤ coupling q y yStar}

/-- Definitional equality for `IsDualBensonResult`. -/
theorem isDualBensonResult_def {q n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (ε : ℝ)
    (D_outer P_inner : Set (EuclideanSpace ℝ (Fin (q + 1)))) :
    IsDualBensonResult Γ g ε D_outer P_inner =
      (∃ (wBar : EuclideanSpace ℝ (Fin (q + 1))) (xBar : EuclideanSpace ℝ (Fin n))
        (T : Set (EuclideanSpace ℝ (Fin (q + 1)))),
        (∀ k, 0 < wBar k) ∧ ∑ k, wBar k = 1 ∧ IsOptimalP1 Γ g wBar xBar ∧
          Relation.ReflTransGen (DualStep Γ g ε) (initialDualOuter q (Γ xBar), ∅) (D_outer, T) ∧
          D_outer.extremePoints ℝ ⊆ T ∧
          P_inner = {y | ∀ yStar ∈ D_outer, 0 ≤ coupling q y yStar}) := by rfl

/-- Characterization of `IsDualBensonResult`. -/
theorem isDualBensonResult_iff {q n m : ℕ}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1))}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    {ε : ℝ} {D_outer P_inner : Set (EuclideanSpace ℝ (Fin (q + 1)))} :
    IsDualBensonResult Γ g ε D_outer P_inner ↔
      ∃ (wBar : EuclideanSpace ℝ (Fin (q + 1))) (xBar : EuclideanSpace ℝ (Fin n))
        (T : Set (EuclideanSpace ℝ (Fin (q + 1)))),
        (∀ k, 0 < wBar k) ∧ ∑ k, wBar k = 1 ∧ IsOptimalP1 Γ g wBar xBar ∧
          Relation.ReflTransGen (DualStep Γ g ε) (initialDualOuter q (Γ xBar), ∅) (D_outer, T) ∧
          D_outer.extremePoints ℝ ⊆ T ∧
          P_inner = {y | ∀ yStar ∈ D_outer, 0 ≤ coupling q y yStar} := by rfl

private lemma dualStep_preserves_invariant {q n m : ℕ}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1))}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    {ε : ℝ}
    {p₁ p₂ : Set (EuclideanSpace ℝ (Fin (q + 1))) × Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hstep : DualStep Γ g ε p₁ p₂)
    (hinv : ∃ S_alg : Finset (EuclideanSpace ℝ (Fin (q + 1))),
      S_alg.Nonempty ∧ (S_alg : Set (EuclideanSpace ℝ (Fin (q + 1)))) ⊆ Γ '' cppFeasible g ∧
        p₁.1 = {yStar | yStar ∈ dualFeasibleRegion q ∧ ∀ s ∈ S_alg, 0 ≤ coupling q s yStar} ∧
        ∀ t ∈ p₁.2, ∃ x, IsOptimalP1 Γ g (dualWeight q t) x ∧ -ε ≤ coupling q (Γ x) t) :
    ∃ S_alg : Finset (EuclideanSpace ℝ (Fin (q + 1))),
      S_alg.Nonempty ∧ (S_alg : Set (EuclideanSpace ℝ (Fin (q + 1)))) ⊆ Γ '' cppFeasible g ∧
        p₂.1 = {yStar | yStar ∈ dualFeasibleRegion q ∧ ∀ s ∈ S_alg, 0 ≤ coupling q s yStar} ∧
        ∀ t ∈ p₂.2, ∃ x, IsOptimalP1 Γ g (dualWeight q t) x ∧ -ε ≤ coupling q (Γ x) t := by
  obtain ⟨S₁, hSne₁, hSsub₁, hD₁, hT₁⟩ := hinv
  match hstep with
  | DualStep.cut (t := t) (x := x) ht hx _ =>
    refine ⟨insert (Γ x) S₁, Finset.insert_nonempty (Γ x) S₁, ?_, ?_, hT₁⟩
    · rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨⟨x, (isOptimalP1_iff.mp hx).1, rfl⟩, hSsub₁⟩
    · ext yStar
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp]
      rw [hD₁]
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨hT, hS⟩, h0⟩ ↦ ⟨hT, h0, hS⟩, fun ⟨hT, h0, hS⟩ ↦ ⟨⟨hT, hS⟩, h0⟩⟩
  | DualStep.accept (t := t) (x := x) ht hx hacc =>
    refine ⟨S₁, hSne₁, hSsub₁, hD₁, fun t' ht' ↦ ?_⟩
    rcases Set.mem_insert_iff.mp ht' with rfl | ht₁
    · exact ⟨x, hx, hacc⟩
    · exact hT₁ t' ht₁

/-- Inductive loop invariant for `Relation.ReflTransGen (DualStep Γ g ε)`: every reachable
configuration `(D_outer, T)` has an H-representation generated by a nonempty finite subset
`S_alg ⊆ Γ '' cppFeasible g` and satisfies the `-ε` stopping bound on all `t ∈ T`. -/
theorem dualStep_reflTransGen_invariant {q n m : ℕ}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1))}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    {ε : ℝ} {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ cppFeasible g)
    {D_outer T : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hsteps : Relation.ReflTransGen (DualStep Γ g ε)
      (initialDualOuter q (Γ xBar), ∅) (D_outer, T)) :
    ∃ S_alg : Finset (EuclideanSpace ℝ (Fin (q + 1))),
      S_alg.Nonempty ∧ (S_alg : Set (EuclideanSpace ℝ (Fin (q + 1)))) ⊆ Γ '' cppFeasible g ∧
        D_outer = {yStar | yStar ∈ dualFeasibleRegion q ∧ ∀ s ∈ S_alg, 0 ≤ coupling q s yStar} ∧
        ∀ t ∈ T, ∃ x, IsOptimalP1 Γ g (dualWeight q t) x ∧ -ε ≤ coupling q (Γ x) t := by
  have hmain :
      ∀ p : Set (EuclideanSpace ℝ (Fin (q + 1))) × Set (EuclideanSpace ℝ (Fin (q + 1))),
        Relation.ReflTransGen (DualStep Γ g ε) (initialDualOuter q (Γ xBar), ∅) p →
        ∃ S_alg : Finset (EuclideanSpace ℝ (Fin (q + 1))),
          S_alg.Nonempty ∧ (S_alg : Set (EuclideanSpace ℝ (Fin (q + 1)))) ⊆ Γ '' cppFeasible g ∧
            p.1 = {yStar | yStar ∈ dualFeasibleRegion q ∧ ∀ s ∈ S_alg, 0 ≤ coupling q s yStar} ∧
            ∀ t ∈ p.2, ∃ x, IsOptimalP1 Γ g (dualWeight q t) x ∧ -ε ≤ coupling q (Γ x) t := by
    intro p hp
    induction hp with
    | refl =>
      refine ⟨{Γ xBar}, Finset.singleton_nonempty _, ?_, ?_,
        fun _ ht ↦ (Set.notMem_empty _ ht).elim⟩
      · simp only [Finset.coe_singleton, Set.singleton_subset_iff]
        exact ⟨xBar, hxBar, rfl⟩
      · ext yStar
        simp [mem_initialDualOuter_iff]
    | tail _ hstep ih => exact dualStep_preserves_invariant hstep ih
  exact hmain (D_outer, T) hsteps

/-- Finite-cut invariant extracted from `IsDualBensonResult`: exposes the nonempty finite subset
`S_alg ⊆ Γ '' cppFeasible g` cutting out `D_outer`, the polar characterization of `P_inner`, and
the `-ε` stopping condition at every extreme point of `D_outer`. -/
theorem exists_finset_invariant_of_isDualBensonResult {q n m : ℕ}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1))}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    {ε : ℝ} {D_outer P_inner : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hres : IsDualBensonResult Γ g ε D_outer P_inner) :
    ∃ S_alg : Finset (EuclideanSpace ℝ (Fin (q + 1))),
      S_alg.Nonempty ∧ (S_alg : Set (EuclideanSpace ℝ (Fin (q + 1)))) ⊆ Γ '' cppFeasible g ∧
        D_outer = {yStar | yStar ∈ dualFeasibleRegion q ∧ ∀ s ∈ S_alg, 0 ≤ coupling q s yStar} ∧
        P_inner = {y | ∀ yStar ∈ D_outer, 0 ≤ coupling q y yStar} ∧
        ∀ t ∈ D_outer.extremePoints ℝ,
          ∃ x, IsOptimalP1 Γ g (dualWeight q t) x ∧ -ε ≤ coupling q (Γ x) t := by
  obtain ⟨wBar, xBar, T, _, _, hxBar_opt, hsteps, hExt_sub, hP_eq⟩ := hres
  obtain ⟨S_alg, hS_ne, hS_sub, hD_eq, hT⟩ :=
    dualStep_reflTransGen_invariant (isOptimalP1_iff.mp hxBar_opt).1 hsteps
  exact ⟨S_alg, hS_ne, hS_sub, hD_eq, hP_eq, fun t ht ↦ hT t (hExt_sub ht)⟩

/-- Any terminal dual outer approximation `D_outer` contains the MOCP lower image `D`. -/
theorem lowerImage_subset_dualOuter_of_isDualBensonResult {q n m : ℕ}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1))}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    {ε : ℝ} {D_outer P_inner : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hSne : (Γ '' cppFeasible g).Nonempty)
    (hScomp : IsCompact (Γ '' cppFeasible g))
    (hres : IsDualBensonResult Γ g ε D_outer P_inner) :
    mocpLowerImage (Γ '' cppFeasible g) ⊆ D_outer := by
  obtain ⟨S_alg, _, hS_sub, hD_eq, _, _⟩ := exists_finset_invariant_of_isDualBensonResult hres
  intro yStar hyStar
  obtain ⟨hyT, hyS⟩ := (mem_mocpLowerImage_iff hSne hScomp).mp hyStar
  rw [hD_eq]
  exact ⟨hyT, fun s hs ↦ hyS s (hS_sub (Finset.mem_coe.mpr hs))⟩

end DualBensonAlgorithm

/-! ### Error bounds for MOCP (`prop:dual` and `prop:douter`) -/

section MOCPErrorBound

private lemma dualWeight_sub_single_last {q : ℕ}
    (yStar : EuclideanSpace ℝ (Fin (q + 1))) (r : ℝ) :
    dualWeight q (yStar - EuclideanSpace.single (Fin.last q) r) = dualWeight q yStar := by
  ext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp [dualWeight_apply_last, Fin.castSucc_ne_last]
  · simp [dualWeight_apply_castSucc, Fin.castSucc_ne_last]

private lemma nonneg_of_forall_nonneg_add_mul {a b : ℝ} (h : ∀ r : ℝ, 0 ≤ r → 0 ≤ a + r * b) :
    0 ≤ b := by
  by_contra hneg
  have hb : b < 0 := lt_of_not_ge hneg
  let r : ℝ := (|a| + 1) / (-b)
  have hr : 0 ≤ r := div_nonneg (by positivity) (neg_pos.mpr hb).le
  have h1 := h r hr
  have hmul : r * b = -(|a| + 1) := by
    dsimp [r]
    field_simp [hb.ne]
  linarith [le_abs_self a]

private lemma finset_dualOuter_decomp {q : ℕ}
    {S_alg : Finset (EuclideanSpace ℝ (Fin (q + 1)))} (hSne_alg : S_alg.Nonempty)
    {D : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hDne : D.Nonempty)
    (hD_eq : D = {yStar | yStar ∈ dualFeasibleRegion q ∧ ∀ s ∈ S_alg, 0 ≤ coupling q s yStar}) :
    D = convexHull ℝ (D.extremePoints ℝ) + (Set.recessionCone ℝ D : Set _) ∧
      ∀ v ∈ (Set.recessionCone ℝ D : Set (EuclideanSpace ℝ (Fin (q + 1)))),
        (∀ i : Fin q, v i.castSucc = 0) ∧ v (Fin.last q) ≤ 0 := by
  let ι := Fin (q + 1) ⊕ S_alg
  let a : ι → EuclideanSpace ℝ (Fin (q + 1)) := fun idx ↦ match idx with
    | Sum.inl k => Fin.lastCases
        (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin q ↦ (-1 : ℝ)) (0 : ℝ)))
        (fun i ↦ EuclideanSpace.single i.castSucc (1 : ℝ)) k
    | Sum.inr s => WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
        (fun i : Fin q ↦ s.1 i.castSucc - s.1 (Fin.last q)) (-1 : ℝ))
  let c : ι → ℝ := fun idx ↦ match idx with
    | Sum.inl k => Fin.lastCases (-1 : ℝ) (fun _ ↦ (0 : ℝ)) k
    | Sum.inr s => -s.1 (Fin.last q)
  have ha_last (yStar : EuclideanSpace ℝ (Fin (q + 1))) :
      ⟪a (Sum.inl (Fin.last q)), yStar⟫ = -∑ i : Fin q, yStar i.castSucc := by
    dsimp only [a]
    rw [Fin.lastCases_last, PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp [RCLike.inner_apply, Fin.snoc_castSucc, Fin.snoc_last]
  have ha_cast (i : Fin q) (yStar : EuclideanSpace ℝ (Fin (q + 1))) :
      ⟪a (Sum.inl i.castSucc), yStar⟫ = yStar i.castSucc := by
    dsimp only [a]
    rw [Fin.lastCases_castSucc, PiLp.inner_apply]
    simp [PiLp.single_apply, RCLike.inner_apply]
  have ha_inr (s : S_alg) (yStar : EuclideanSpace ℝ (Fin (q + 1))) :
      ⟪a (Sum.inr s), yStar⟫ = coupling q s.1 yStar - s.1 (Fin.last q) := by
    dsimp only [a]
    rw [coupling_eq_sum, PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp only [RCLike.inner_apply, conj_trivial, Fin.snoc_castSucc, Fin.snoc_last]
    have hsplit :
        ∑ x : Fin q, yStar x.castSucc * (s.1 x.castSucc - s.1 (Fin.last q)) =
          (∑ x : Fin q, s.1 x.castSucc * yStar x.castSucc) -
            s.1 (Fin.last q) * (∑ x : Fin q, yStar x.castSucc) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hsplit]
    ring
  have hD_H : D = {x : EuclideanSpace ℝ (Fin (q + 1)) | ∀ idx : ι, c idx ≤ ⟪a idx, x⟫} := by
    rw [hD_eq]
    ext yStar
    simp only [Set.mem_ofPred_eq, mem_dualFeasibleRegion_iff]
    constructor
    · rintro ⟨hyT, hyS⟩ (k | s)
      · refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · have hlast := hyT (Fin.last q)
          rw [dualWeight_apply_last] at hlast
          dsimp only [c]
          rw [Fin.lastCases_last, ha_last]
          linarith
        · have hi := hyT i.castSucc
          rw [dualWeight_apply_castSucc] at hi
          dsimp only [c]
          rw [Fin.lastCases_castSucc, ha_cast]
          exact hi
      · dsimp only [c]
        rw [ha_inr]
        linarith [hyS s.1 s.2]
    · intro h
      refine ⟨fun k ↦ ?_, fun s hs ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · have hlast := h (Sum.inl (Fin.last q))
          dsimp only [c] at hlast
          rw [Fin.lastCases_last, ha_last] at hlast
          rw [dualWeight_apply_last]
          linarith
        · have hi := h (Sum.inl i.castSucc)
          dsimp only [c] at hi
          rw [Fin.lastCases_castSucc, ha_cast] at hi
          rw [dualWeight_apply_castSucc]
          exact hi
      · have hs' := h (Sum.inr ⟨s, hs⟩)
        dsimp only [c] at hs'
        rw [ha_inr ⟨s, hs⟩] at hs'
        linarith
  have hrec : ∀ v ∈ (Set.recessionCone ℝ D : Set (EuclideanSpace ℝ (Fin (q + 1)))),
      (∀ i : Fin q, v i.castSucc = 0) ∧ v (Fin.last q) ≤ 0 := by
    intro v hv
    obtain ⟨y₀, hy₀⟩ := hDne
    have hray : ∀ r : ℝ, 0 ≤ r → y₀ + r • v ∈ D := fun r hr ↦
      Set.mem_recessionCone.mp hv y₀ hy₀ r hr
    have hv_nn : ∀ i : Fin q, 0 ≤ v i.castSucc := fun i ↦ by
      refine nonneg_of_forall_nonneg_add_mul (a := y₀ i.castSucc) fun r hr ↦ ?_
      have hmem := hray r hr
      rw [hD_eq] at hmem
      have hi := (mem_dualFeasibleRegion_iff.mp hmem.1) i.castSucc
      simpa [dualWeight_apply_castSucc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hi
    have hv_sum_le : ∑ i : Fin q, v i.castSucc ≤ 0 := by
      have hneg : 0 ≤ -∑ i : Fin q, v i.castSucc := by
        refine nonneg_of_forall_nonneg_add_mul (a := 1 - ∑ i : Fin q, y₀ i.castSucc)
          fun r hr ↦ ?_
        have hmem := hray r hr
        rw [hD_eq] at hmem
        have hlast := (mem_dualFeasibleRegion_iff.mp hmem.1) (Fin.last q)
        rw [dualWeight_apply_last] at hlast
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum] at hlast
        linarith
      linarith
    have hv_cast0 : ∀ i : Fin q, v i.castSucc = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hv_nn j)).mp
        (le_antisymm hv_sum_le (Finset.sum_nonneg fun j _ ↦ hv_nn j)) i (Finset.mem_univ i)
    obtain ⟨s₀, hs₀⟩ := hSne_alg
    have hv_last_le : v (Fin.last q) ≤ 0 := by
      have hneg : 0 ≤ -v (Fin.last q) := by
        refine nonneg_of_forall_nonneg_add_mul (a := coupling q s₀ y₀) fun r hr ↦ ?_
        have hmem := hray r hr
        rw [hD_eq] at hmem
        have hcoupl := hmem.2 s₀ hs₀
        rw [coupling_eq_sum] at hcoupl
        have hsum_eq : ∑ i : Fin q, s₀ i.castSucc * (y₀ + r • v) i.castSucc =
            ∑ i : Fin q, s₀ i.castSucc * y₀ i.castSucc := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [PiLp.add_apply, PiLp.smul_apply, hv_cast0 i]
        have hsum_eq2 : ∑ i : Fin q, (y₀ + r • v) i.castSucc =
            ∑ i : Fin q, y₀ i.castSucc := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [PiLp.add_apply, PiLp.smul_apply, hv_cast0 i]
        rw [hsum_eq, hsum_eq2] at hcoupl
        have hy₀_coupl : coupling q s₀ y₀ =
            (∑ i : Fin q, s₀ i.castSucc * y₀ i.castSucc) +
              s₀ (Fin.last q) * (1 - ∑ i : Fin q, y₀ i.castSucc) - y₀ (Fin.last q) :=
          coupling_eq_sum q s₀ y₀
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hcoupl
        linarith
      linarith
    exact ⟨hv_cast0, hv_last_le⟩
  let f₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin (q + 1))) :=
    -innerSL ℝ (EuclideanSpace.single (Fin.last q) (1 : ℝ))
  have hf₀ : ∀ v ∈ (Set.recessionCone ℝ
      {x : EuclideanSpace ℝ (Fin (q + 1)) | ∀ idx : ι, c idx ≤ ⟪a idx, x⟫} :
      Set (EuclideanSpace ℝ (Fin (q + 1)))), v ≠ 0 → 0 < f₀ v := by
    intro v hv hv0
    rw [← hD_H] at hv
    obtain ⟨hv_cast, hv_last⟩ := hrec v hv
    have hv_last_lt : v (Fin.last q) < 0 := by
      refine lt_of_le_of_ne hv_last fun heq ↦ hv0 ?_
      ext k
      refine Fin.lastCases heq (fun i ↦ hv_cast i) k
    have hf₀_val : f₀ v = -v (Fin.last q) := by
      dsimp only [f₀]
      rw [neg_apply, innerSL_apply_apply, PiLp.inner_apply]
      simp [PiLp.single_apply, RCLike.inner_apply]
    linarith
  have hPne : ({x : EuclideanSpace ℝ (Fin (q + 1)) | ∀ idx : ι, c idx ≤ ⟪a idx, x⟫}).Nonempty :=
    hD_H ▸ hDne
  obtain ⟨_, _, hdecomp⟩ :=
    polyhedron_eq_convexHull_extremePoints_add_recessionCone a c hPne hf₀
  rw [← hD_H] at hdecomp
  exact ⟨hdecomp, hrec⟩

/-- Equation `(3)` in `prop:dual`: shifting any terminal dual outer approximation `D_outer` by
`-ε e_{q+1}` lands inside the MOCP lower image `D`. -/
theorem dualOuter_sub_single_last_subset_lowerImage {q n m : ℕ}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1))}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    {ε : ℝ} {D_outer P_inner : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hSne : (Γ '' cppFeasible g).Nonempty)
    (hScomp : IsCompact (Γ '' cppFeasible g))
    (hres : IsDualBensonResult Γ g ε D_outer P_inner) :
    (fun yStar ↦ yStar - EuclideanSpace.single (Fin.last q) ε) '' D_outer ⊆
      mocpLowerImage (Γ '' cppFeasible g) := by
  obtain ⟨S_alg, hS_ne, hS_sub, hD_eq, _, hExt⟩ :=
    exists_finset_invariant_of_isDualBensonResult hres
  have hD_sup : mocpLowerImage (Γ '' cppFeasible g) ⊆ D_outer :=
    lowerImage_subset_dualOuter_of_isDualBensonResult hSne hScomp hres
  have hDne : D_outer.Nonempty := by
    have h0T : (0 : EuclideanSpace ℝ (Fin (q + 1))) ∈ dualFeasibleRegion q := by
      rw [mem_dualFeasibleRegion_iff]
      intro k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp [dualWeight_apply_last]
      · simp [dualWeight_apply_castSucc]
    have hmem : dualObj (Γ '' cppFeasible g) 0 - 0 ∈ mocpLowerImage (Γ '' cppFeasible g) := by
      rw [mocpLowerImage_def]
      exact Set.sub_mem_sub ⟨0, h0T, rfl⟩ (zero_mem_dualConeK q)
    exact ⟨_, hD_sup hmem⟩
  obtain ⟨hD_decomp, hrec⟩ := finset_dualOuter_decomp hS_ne hDne hD_eq
  let eLast : EuclideanSpace ℝ (Fin (q + 1)) := EuclideanSpace.single (Fin.last q) ε
  let K : Set (EuclideanSpace ℝ (Fin (q + 1))) :=
    {z | z - eLast ∈ mocpLowerImage (Γ '' cppFeasible g)}
  have hK_conv : Convex ℝ K := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    change (a • z₁ + b • z₂) - eLast ∈ mocpLowerImage (Γ '' cppFeasible g)
    have hcomb : (a • z₁ + b • z₂) - eLast = a • (z₁ - eLast) + b • (z₂ - eLast) := by
      calc (a • z₁ + b • z₂) - eLast
          = (a • z₁ + b • z₂) - (a + b) • eLast := by rw [hab, one_smul]
        _ = a • (z₁ - eLast) + b • (z₂ - eLast) := by
            rw [add_smul, smul_sub, smul_sub]
            abel
    rw [hcomb]
    exact convex_mocpLowerImage hSne hScomp hz₁ hz₂ ha hb hab
  have hExt_sub_K : D_outer.extremePoints ℝ ⊆ K := by
    intro v hv
    obtain ⟨x, hx, hacc⟩ := hExt v hv
    have hvD : v ∈ D_outer := extremePoints_subset hv
    rw [hD_eq] at hvD
    refine (mem_mocpLowerImage_iff hSne hScomp).mpr ⟨?_, ?_⟩
    · rw [mem_dualFeasibleRegion_iff]
      intro k
      rw [dualWeight_sub_single_last]
      exact (mem_dualFeasibleRegion_iff.mp hvD.1) k
    · rintro y ⟨x', hx', rfl⟩
      rw [coupling_sub_single_last_right]
      have hopt : ⟪dualWeight q v, Γ x⟫ ≤ ⟪dualWeight q v, Γ x'⟫ :=
        (isOptimalP1_iff.mp hx).2 x' hx'
      rw [coupling_def] at hacc ⊢
      linarith
  have hHull_sub_K : convexHull ℝ (D_outer.extremePoints ℝ) ⊆ K :=
    convexHull_min hExt_sub_K hK_conv
  rintro _ ⟨yStar, hyStar, rfl⟩
  rw [hD_decomp] at hyStar
  obtain ⟨k, hk, r, hr, rfl⟩ := Set.mem_add.mp hyStar
  have hk_lower : k - eLast ∈ mocpLowerImage (Γ '' cppFeasible g) := hHull_sub_K hk
  obtain ⟨hkT, hk_coupl⟩ := (mem_mocpLowerImage_iff hSne hScomp).mp hk_lower
  rw [mem_dualFeasibleRegion_iff] at hkT
  obtain ⟨hr_cast, hr_last⟩ := hrec r hr
  have hdw_eq : dualWeight q ((k + r) - eLast) = dualWeight q (k - eLast) := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [dualWeight_apply_last, PiLp.sub_apply, PiLp.add_apply]
      refine congrArg (1 - ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [hr_cast i, add_zero]
    · simp [dualWeight_apply_castSucc, PiLp.sub_apply, PiLp.add_apply, hr_cast i]
  refine (mem_mocpLowerImage_iff hSne hScomp).mpr ⟨?_, fun y hy ↦ ?_⟩
  · rw [mem_dualFeasibleRegion_iff]
    intro j
    rw [hdw_eq]
    exact hkT j
  · have hcoupl_eq :
        coupling q y ((k + r) - eLast) = coupling q y (k - eLast) - r (Fin.last q) := by
      rw [coupling_def, hdw_eq, coupling_def]
      simp only [PiLp.sub_apply, PiLp.add_apply]
      ring
    rw [hcoupl_eq]
    linarith [hk_coupl y hy]

/-- Proposition `prop:dual`: for any terminal output `(D_outer, P_inner)` of the dual Benson
algorithm, `P + ε {e} ⊆ P_inner`. -/
theorem prop_dual {q n m : ℕ}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1))}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    {ε : ℝ} {D_outer P_inner : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hSne : (Γ '' cppFeasible g).Nonempty)
    (hScomp : IsCompact (Γ '' cppFeasible g))
    (hres : IsDualBensonResult Γ g ε D_outer P_inner) :
    (fun y ↦ y + ε • allOnes (q + 1)) '' upperImage (Γ '' cppFeasible g) ⊆ P_inner := by
  have hsub := dualOuter_sub_single_last_subset_lowerImage hSne hScomp hres
  obtain ⟨_, _, _, _, _, _, _, _, hP_eq⟩ := hres
  rintro _ ⟨y, hy, rfl⟩
  rw [hP_eq]
  intro yStar hyStar
  have hyStar_D : yStar - EuclideanSpace.single (Fin.last q) ε ∈
      mocpLowerImage (Γ '' cppFeasible g) := hsub ⟨yStar, hyStar, rfl⟩
  have hweak := weak_duality_upperImage_lowerImage hSne hScomp hy hyStar_D
  rw [coupling_sub_single_last_right, ← coupling_add_allOnes_left] at hweak
  exact hweak

/-- Any terminal inner approximation `P_inner` from `IsDualBensonResult` is a subset of the
upper image `P = upperImage (Γ '' cppFeasible g)`. -/
theorem pInner_subset_upperImage {q n m : ℕ}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1))}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    {ε : ℝ} {D_outer P_inner : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hSne : (Γ '' cppFeasible g).Nonempty)
    (hScomp : IsCompact (Γ '' cppFeasible g))
    (hPconv : Convex ℝ (upperImage (Γ '' cppFeasible g)))
    (hres : IsDualBensonResult Γ g ε D_outer P_inner) :
    P_inner ⊆ upperImage (Γ '' cppFeasible g) := by
  have hD_sup := lowerImage_subset_dualOuter_of_isDualBensonResult hSne hScomp hres
  obtain ⟨_, _, _, _, _, _, _, _, hP_eq⟩ := hres
  intro y hy
  rw [hP_eq] at hy
  exact (mem_upperImage_iff_forall_mem_lowerImage hSne hScomp hPconv).mpr
    fun yStar hyStar ↦ hy yStar (hD_sup hyStar)

/-- Proposition `prop:douter`: the Hausdorff distance between `P_inner` and `P` is at most
`ε √(q + 1)`. -/
theorem prop_douter {q n m : ℕ}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1))}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    {ε : ℝ} {D_outer P_inner : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hSne : (Γ '' cppFeasible g).Nonempty)
    (hScomp : IsCompact (Γ '' cppFeasible g))
    (hPconv : Convex ℝ (upperImage (Γ '' cppFeasible g)))
    (hε : 0 < ε)
    (hres : IsDualBensonResult Γ g ε D_outer P_inner) :
    Metric.hausdorffDist P_inner (upperImage (Γ '' cppFeasible g)) ≤ ε * √((q : ℝ) + 1) := by
  have hadd := prop_dual hSne hScomp hres
  have hsub := pInner_subset_upperImage hSne hScomp hPconv hres
  have hdist := hausdorffDist_le_of_add_subset (ε • allOnes (q + 1)) hadd hsub
  have hnorm : ‖ε • allOnes (q + 1)‖ = ε * √((q : ℝ) + 1) := by
    rw [norm_smul, Real.norm_of_nonneg hε.le, norm_allOnes]
    push_cast
    rfl
  exact hnorm ▸ hdist

end MOCPErrorBound

/-! ### Specialization to (CPP): Proposition `prop:dual2` and Theorem `Huas:dual` -/

section CPPErrorBound

/-- Proposition `prop:dual2`: when the dual Benson algorithm is applied to the `(MOCP)`
associated with `(CPP)`, the resulting inner approximation satisfies
`P_inner = (P_inner ∩ H) + ℝ^{q+1}_+`. -/
theorem prop_dual2 {q n m : ℕ}
    {G : Matrix (Fin q) (Fin n) ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    {ε : ℝ} {D_outer P_inner : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hres : IsDualBensonResult (mocpLift G) g ε D_outer P_inner) :
    P_inner = (P_inner ∩ zeroSumHyperplane q) + nonnegOrthant (q + 1) := by
  obtain ⟨S_alg, hS_ne, hS_sub, hD_eq, hP_eq, _⟩ :=
    exists_finset_invariant_of_isDualBensonResult hres
  have hP_bipolar :
      P_inner = convexHull ℝ (S_alg : Set (EuclideanSpace ℝ (Fin (q + 1)))) +
        nonnegOrthant (q + 1) := by
    rw [hP_eq, hD_eq]
    have heq :
        {y : EuclideanSpace ℝ (Fin (q + 1)) |
          ∀ yStar ∈ {yStar | yStar ∈ dualFeasibleRegion q ∧ ∀ s ∈ S_alg, 0 ≤ coupling q s yStar},
            0 ≤ coupling q y yStar} =
          {y : EuclideanSpace ℝ (Fin (q + 1)) |
            ∀ yStar : EuclideanSpace ℝ (Fin (q + 1)),
              (∀ i, 0 ≤ dualWeight q yStar i) → (∀ s ∈ S_alg, 0 ≤ coupling q s yStar) →
                0 ≤ coupling q y yStar} := by
      ext y
      simp [mem_dualFeasibleRegion_iff]
    rw [heq]
    exact setOf_forall_coupling_nonneg_eq_convexHull_add_nonnegOrthant hS_ne
  have hHull_sub_P : convexHull ℝ (S_alg : Set (EuclideanSpace ℝ (Fin (q + 1)))) ⊆ P_inner := by
    intro k hk
    rw [hP_bipolar]
    exact ⟨k, hk, 0, zero_mem_nonnegOrthant (q + 1), add_zero k⟩
  have hHull_sub_H :
      convexHull ℝ (S_alg : Set (EuclideanSpace ℝ (Fin (q + 1)))) ⊆ zeroSumHyperplane q := by
    refine convexHull_min (fun s hs ↦ ?_) (convex_zeroSumHyperplane q)
    obtain ⟨x, _, rfl⟩ := hS_sub (Finset.mem_coe.mpr hs)
    exact mocpLift_mem_zeroSumHyperplane G x
  refine Subset.antisymm ?_ ?_
  · conv_lhs => rw [hP_bipolar]
    exact Set.add_subset_add_right (Set.subset_inter hHull_sub_P hHull_sub_H)
  · rintro _ ⟨p, hp, r, hr, rfl⟩
    rw [hP_bipolar] at hp
    rw [hP_bipolar]
    obtain ⟨k, hk, r₁, hr₁, rfl⟩ := Set.mem_add.mp hp.1
    exact ⟨k, hk, r₁ + r, add_mem_nonnegOrthant hr₁ hr, (add_assoc k r₁ r).symm⟩

/-- Theorem `Huas:dual`: for the `(MOCP)` associated with `(CPP)` (`q ≥ 1`), the projected inner
approximation `Y_inner = π[P_inner ∩ H]` satisfies `Y_inner ⊆ Y` and
`d_H(Y_inner, Y) ≤ ε √(q^2 + q - 1)`. -/
theorem hausdorffDist_dual_cpp {q n m : ℕ}
    {G : Matrix (Fin q) (Fin n) ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    {ε : ℝ} {D_outer P_inner : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hq : 1 ≤ q)
    (hX : Convex.IsConvexBody (cppFeasible g))
    (hε : 0 < ε)
    (hres : IsDualBensonResult (mocpLift G) g ε D_outer P_inner) :
    let Y_inner : Set (EuclideanSpace ℝ (Fin q)) :=
      dropLast q '' (P_inner ∩ zeroSumHyperplane q)
    Y_inner ⊆ cppImage G g ∧
      Metric.hausdorffDist Y_inner (cppImage G g) ≤ ε * √((q : ℝ) ^ 2 + q - 1) := by
  intro Y_inner
  have hSne : (mocpLift G '' cppFeasible g).Nonempty := hX.nonempty.image (mocpLift G)
  have hScomp : IsCompact (mocpLift G '' cppFeasible g) :=
    isCompact_mocpLift_image G hX.isCompact
  have hPconv : Convex ℝ (upperImage (mocpLift G '' cppFeasible g)) := by
    rw [← mocpUpperImage_def]
    exact convex_mocpUpperImage G hX.convex
  have hP_sub : P_inner ⊆ mocpUpperImage G g := by
    rw [mocpUpperImage_def]
    exact pInner_subset_upperImage hSne hScomp hPconv hres
  have hY_sub : Y_inner ⊆ cppImage G g := prop_appY_inner hP_sub
  refine ⟨hY_sub, ?_⟩
  have hrad_nn : 0 ≤ ε * √((q : ℝ) ^ 2 + q - 1) := mul_nonneg hε.le (Real.sqrt_nonneg _)
  refine Metric.hausdorffDist_le_of_mem_dist hrad_nn ?_ ?_
  · intro a ha
    exact ⟨a, hY_sub ha, by simp [hrad_nn]⟩
  · intro vBar hvBar
    have hv_mem : liftToZeroSum q vBar ∈ upperImage (mocpLift G '' cppFeasible g) := by
      rw [prop_mocp_snd, prop_mocp_fst] at hvBar
      rw [← mocpUpperImage_def]
      exact mem_dropLast_inter_zeroSumHyperplane_iff.mp hvBar
    have hv_shift : liftToZeroSum q vBar + ε • allOnes (q + 1) ∈ P_inner :=
      prop_dual hSne hScomp hres ⟨liftToZeroSum q vBar, hv_mem, rfl⟩
    rw [prop_dual2 hres] at hv_shift
    obtain ⟨o, ho, r, hr, heq⟩ := Set.mem_add.mp hv_shift
    rw [mem_nonnegOrthant_iff] at hr
    have ho_le : ∀ k : Fin (q + 1), o k ≤ liftToZeroSum q vBar k + ε := by
      intro k
      have hk := congrArg (fun z : EuclideanSpace ℝ (Fin (q + 1)) ↦ z k) heq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, allOnes_apply, mul_one] at hk
      linarith [hr k]
    let oBar : EuclideanSpace ℝ (Fin q) := dropLast q o
    have hoBar_mem : oBar ∈ Y_inner := ⟨o, ho, rfl⟩
    have ho_lift : o = liftToZeroSum q oBar :=
      eq_liftToZeroSum_dropLast_of_mem_zeroSumHyperplane ho.2
    have hsum : -∑ i : Fin q, (oBar - vBar) i ≤ ε := by
      have hlast := ho_le (Fin.last q)
      rw [ho_lift] at hlast
      simp only [liftToZeroSum_apply_last] at hlast
      simp only [PiLp.sub_apply, Finset.sum_sub_distrib]
      linarith
    have hcoord : ∀ i : Fin q, (oBar - vBar) i ≤ ε := fun i ↦ by
      have hi := ho_le i.castSucc
      simp only [PiLp.sub_apply, oBar, dropLast_apply, liftToZeroSum_apply_castSucc] at hi ⊢
      linarith
    have hnorm := norm_le_of_neg_sum_le_and_coord_le hq hε.le hsum hcoord
    refine ⟨oBar, hoBar_mem, ?_⟩
    rw [dist_eq_norm, ← neg_sub, norm_neg]
    exact hnorm

end CPPErrorBound

end Papers.arxiv_2103_06613
