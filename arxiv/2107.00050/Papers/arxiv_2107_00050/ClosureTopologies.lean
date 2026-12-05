module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manoranjan Singha, Sima Roy, "Compactness
   with ideals", arXiv:2107.00050, https://arxiv.org/abs/2107.00050. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactness.LimitPointCompact
public import Papers.arxiv_2107_00050.CompactnessDefs

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.Irrational

/-!
# Ideal Closure Topologies, Baire Non-Idempotence, and Strict Refinement

This module formalizes the closure-operator comparison, induced topology properties, Baire-class
non-idempotence example, and ordinal strict-refinement example from Section 2 of Manoranjan Singha
and Sima Roy, *Compactness with ideals* (`arXiv:2107.00050`,
`main.tex`, lines 120–157).

## Main declarations

- **Closure inclusions and first-countable equalities** (`Papers.arxiv_2107_00050`):
  `iStarClosure_subset_iClosure`, `iClosure_subset_closure`,
  `subset_iStarClosure_subset_iClosure_subset_closure`,
  `closure_eq_iStarClosure_of_firstCountable`, `closure_eq_iClosure_of_firstCountable`,
  `iClosure_eq_iStarClosure_of_firstCountable`.
- **Refinement, first-countable equality, and separation for $\tau_{\mathcal{I}}$ and
  $\tau_{\mathcal{I}^*}$**:
  `isClosed_iTopology_of_isClosed`, `isOpen_iTopology_of_isOpen`,
  `isClosed_iStarTopology_of_isClosed`, `isOpen_iStarTopology_of_isOpen`, `iTopology_le`,
  `iStarTopology_le_iTopology`, `iStarTopology_le`, `iTopology_eq_of_firstCountable`,
  `iStarTopology_eq_of_firstCountable`, `limitPointCompactSpace_iTopology_iff`,
  `limitPointCompactSpace_iff_exists_admissible_iTopology`, `t2Space_iTopology`,
  `t2Space_iStarTopology`.
- **Non-idempotence of `iClosure` on `ℝ → ℝ`**:
  `continuousRealFuns`, `continuousRealFuns_def`, `mem_continuousRealFuns_iff`,
  `ratIndicatorReal`, `ratIndicatorReal_def`, `ratIndicatorReal_of_mem_range_rat`,
  `ratIndicatorReal_of_notMem_range_rat`,
  `ratIndicatorReal_mem_iClosure_iClosure_continuousRealFuns`,
  `ratIndicatorReal_notMem_iClosure_continuousRealFuns`,
  `iClosure_cofinal_not_idempotent_realFuns`.
- **Strict refinement on `[1, ω₁]`**:
  `ClosedFirstUncountableInterval`, `instLinearOrderClosedFirstUncountableInterval`,
  `instBoundedOrderClosedFirstUncountableInterval`,
  `instNontrivialClosedFirstUncountableInterval`,
  `instTopologicalSpaceClosedFirstUncountableInterval`,
  `instOrderTopologyClosedFirstUncountableInterval`, `halfOpenFirstUncountableInterval`,
  `halfOpenFirstUncountableInterval_def`, `mem_halfOpenFirstUncountableInterval_iff`,
  `isClosed_iTopology_halfOpenFirstUncountableInterval`,
  `not_isClosed_halfOpenFirstUncountableInterval`, `iTopology_lt_closedFirstUncountableInterval`,
  `iStarTopology_lt_closedFirstUncountableInterval`.

## Source correspondence

- `main.tex` (Section 2, lines 120–157):
  - Note 2 (lines 120–122): `continuousRealFuns`, `ratIndicatorReal`,
    `ratIndicatorReal_mem_iClosure_iClosure_continuousRealFuns`,
    `ratIndicatorReal_notMem_iClosure_continuousRealFuns`,
    `iClosure_cofinal_not_idempotent_realFuns`.
  - Theorem (`\label{clequalityinfircou}`, lines 127–134): `iStarClosure_subset_iClosure`,
    `iClosure_subset_closure`, `subset_iStarClosure_subset_iClosure_subset_closure`,
    `closure_eq_iStarClosure_of_firstCountable`, `closure_eq_iClosure_of_firstCountable`,
    `iClosure_eq_iStarClosure_of_firstCountable`.
  - Theorem, Notes 3–5 (lines 136–152):
    `isClosed_iTopology_of_isClosed`, `isOpen_iTopology_of_isOpen`,
    `isClosed_iStarTopology_of_isClosed`, `isOpen_iStarTopology_of_isOpen`, `iTopology_le`,
    `iStarTopology_le_iTopology`, `iStarTopology_le`, `iTopology_eq_of_firstCountable`,
    `iStarTopology_eq_of_firstCountable`, `limitPointCompactSpace_iTopology_iff`,
    `limitPointCompactSpace_iff_exists_admissible_iTopology`, `t2Space_iTopology`,
    `t2Space_iStarTopology`.
  - Example 1 (lines 153–157): `ClosedFirstUncountableInterval`,
    `halfOpenFirstUncountableInterval`, `isClosed_iTopology_halfOpenFirstUncountableInterval`,
    `not_isClosed_halfOpenFirstUncountableInterval`,
    `iTopology_lt_closedFirstUncountableInterval`,
    `iStarTopology_lt_closedFirstUncountableInterval`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_00050

open Filter Set Topology

/-! ### Inclusion chain for ideal closures and equality in first-countable spaces -/

section ClosureChain

/-- For an admissible ideal `I` on `ℕ`, the `I`-star closure of any set `A` is contained in its
`I`-closure. -/
theorem iStarClosure_subset_iClosure {I : Order.Ideal (Set ℕ)} [IsAdmissible I]
    {X : Type*} [TopologicalSpace X] {A : Set X} : iStarClosure I A ⊆ iClosure I A := by
  intro x hx
  obtain ⟨L, hL, s, hs, hlim⟩ := mem_iStarClosure_iff.mp hx
  exact mem_iClosure_iff.mpr ⟨L, hL, s, hs, hlim.tendsto_toFilter_trace hL⟩

/-- For any order ideal `I` on `Set ℕ`, the `I`-closure of `A` is contained in `closure A`. -/
theorem iClosure_subset_closure {I : Order.Ideal (Set ℕ)} {X : Type*} [TopologicalSpace X]
    {A : Set X} : iClosure I A ⊆ closure A := fun _ hx ↦
  let ⟨_, hL, _, hs, hlim⟩ := mem_iClosure_iff.mp hx
  have := (Order.Ideal.isProper_trace_iff.mpr hL).neBot_toFilter
  mem_closure_of_tendsto hlim (Filter.Eventually.of_forall hs)

/-- For an admissible ideal `I` on `ℕ` and any subset `A` of a topological space `X`,
`A ⊆ iStarClosure I A ⊆ iClosure I A ⊆ closure A`. -/
theorem subset_iStarClosure_subset_iClosure_subset_closure {I : Order.Ideal (Set ℕ)}
    [IsAdmissible I] {X : Type*} [TopologicalSpace X] {A : Set X} :
    A ⊆ iStarClosure I A ∧ iStarClosure I A ⊆ iClosure I A ∧ iClosure I A ⊆ closure A :=
  ⟨subset_iStarClosure, iStarClosure_subset_iClosure, iClosure_subset_closure⟩

/-- In a first-countable space `X`, `closure A = iStarClosure I A` for every admissible ideal `I`
on `ℕ`. -/
theorem closure_eq_iStarClosure_of_firstCountable {I : Order.Ideal (Set ℕ)} [IsAdmissible I]
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {A : Set X} :
    closure A = iStarClosure I A :=
  Subset.antisymm
    (fun _ hx ↦ mem_iStarClosure_iff_exists_tendsto_atTop.mpr (mem_closure_iff_seq_limit.mp hx))
    (iStarClosure_subset_iClosure.trans iClosure_subset_closure)

/-- In a first-countable space `X`, `closure A = iClosure I A` for every admissible ideal `I` on
`ℕ`. -/
theorem closure_eq_iClosure_of_firstCountable {I : Order.Ideal (Set ℕ)} [IsAdmissible I]
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {A : Set X} :
    closure A = iClosure I A :=
  Subset.antisymm
    (closure_eq_iStarClosure_of_firstCountable.le.trans iStarClosure_subset_iClosure)
    iClosure_subset_closure

/-- In a first-countable space `X`, `iClosure I A = iStarClosure I A` for every admissible ideal
`I` on `ℕ`. -/
theorem iClosure_eq_iStarClosure_of_firstCountable {I : Order.Ideal (Set ℕ)} [IsAdmissible I]
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {A : Set X} :
    iClosure I A = iStarClosure I A :=
  closure_eq_iClosure_of_firstCountable.symm.trans closure_eq_iStarClosure_of_firstCountable

end ClosureChain

/-!
### Refinement, first-countable equality, and separation for $\tau_{\mathcal{I}}$ and
$\tau_{\mathcal{I}^*}$
-/

section InducedTopologyProperties

/-- Every closed set in `X` is closed in `iTopology I X` for any admissible ideal `I` on `ℕ`. -/
theorem isClosed_iTopology_of_isClosed {I : Order.Ideal (Set ℕ)} [IsAdmissible I]
    {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsClosed A) :
    @IsClosed X (iTopology I X) A :=
  isClosed_iTopology_iff.mpr <|
    Subset.antisymm (iClosure_subset_closure.trans hA.closure_eq.le) subset_iClosure

/-- Every open set in `X` is open in `iTopology I X` for any admissible ideal `I` on `ℕ`. -/
theorem isOpen_iTopology_of_isOpen {I : Order.Ideal (Set ℕ)} [IsAdmissible I]
    {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsOpen U) :
    @IsOpen X (iTopology I X) U :=
  isOpen_iTopology_iff.mpr
    (isClosed_iTopology_iff.mp (isClosed_iTopology_of_isClosed hU.isClosed_compl))

/-- Every closed set in `X` is closed in `iStarTopology I X` for any admissible ideal `I`
on `ℕ`. -/
theorem isClosed_iStarTopology_of_isClosed {I : Order.Ideal (Set ℕ)} [IsAdmissible I]
    {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsClosed A) :
    @IsClosed X (iStarTopology I X) A :=
  isClosed_iStarTopology_iff.mpr <|
    Subset.antisymm
      (iStarClosure_subset_iClosure.trans (iClosure_subset_closure.trans hA.closure_eq.le))
      subset_iStarClosure

/-- Every open set in `X` is open in `iStarTopology I X` for any admissible ideal `I` on `ℕ`. -/
theorem isOpen_iStarTopology_of_isOpen {I : Order.Ideal (Set ℕ)} [IsAdmissible I]
    {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsOpen U) :
    @IsOpen X (iStarTopology I X) U :=
  isOpen_iStarTopology_iff.mpr
    (isClosed_iStarTopology_iff.mp (isClosed_iStarTopology_of_isClosed hU.isClosed_compl))

/-- For an admissible ideal `I` on `ℕ`, `iTopology I X` is finer than the ambient topology. -/
theorem iTopology_le {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {X : Type*}
    [t : TopologicalSpace X] : iTopology I X ≤ t :=
  fun _ hU ↦ isOpen_iTopology_of_isOpen hU

/-- For an admissible ideal `I` on `ℕ`, `iStarTopology I X` is finer than `iTopology I X`. -/
theorem iStarTopology_le_iTopology {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {X : Type*}
    [TopologicalSpace X] : iStarTopology I X ≤ iTopology I X := fun _ hU ↦
  isOpen_iStarTopology_iff.mpr
    (Subset.antisymm (iStarClosure_subset_iClosure.trans (isOpen_iTopology_iff.mp hU).le)
      subset_iStarClosure)

/-- For an admissible ideal `I` on `ℕ`, `iStarTopology I X` is finer than the ambient topology. -/
theorem iStarTopology_le {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {X : Type*}
    [t : TopologicalSpace X] : iStarTopology I X ≤ t :=
  iStarTopology_le_iTopology.trans iTopology_le

/-- In a first-countable space `X`, `iTopology I X` coincides with the ambient topology for every
admissible ideal `I` on `ℕ`. -/
theorem iTopology_eq_of_firstCountable {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {X : Type*}
    [t : TopologicalSpace X] [FirstCountableTopology X] : iTopology I X = t := by
  refine le_antisymm iTopology_le fun U hU ↦ ?_
  rw [isOpen_iTopology_iff, ← closure_eq_iClosure_of_firstCountable] at hU
  exact isClosed_compl_iff.mp (closure_eq_iff_isClosed.mp hU)

/-- In a first-countable space `X`, `iStarTopology I X` coincides with the ambient topology for
every admissible ideal `I` on `ℕ`. -/
theorem iStarTopology_eq_of_firstCountable {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {X : Type*}
    [t : TopologicalSpace X] [FirstCountableTopology X] : iStarTopology I X = t := by
  refine le_antisymm iStarTopology_le fun U hU ↦ ?_
  rw [isOpen_iStarTopology_iff, ← closure_eq_iStarClosure_of_firstCountable] at hU
  exact isClosed_compl_iff.mp (closure_eq_iff_isClosed.mp hU)

/-- In a first-countable space `X`, limit point compactness with respect to `iTopology I X` is
equivalent to limit point compactness of `X` for any admissible ideal `I` on `ℕ`. -/
theorem limitPointCompactSpace_iTopology_iff {I : Order.Ideal (Set ℕ)} [IsAdmissible I]
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] :
    @LimitPointCompactSpace X (iTopology I X) ↔ LimitPointCompactSpace X := by
  rw [iTopology_eq_of_firstCountable]

/-- A first-countable space `X` is limit point compact if and only if there exists an admissible
ideal `I` on `ℕ` such that `(X, iTopology I X)` is limit point compact. -/
theorem limitPointCompactSpace_iff_exists_admissible_iTopology {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] :
    LimitPointCompactSpace X ↔
      ∃ (I : Order.Ideal (Set ℕ)) (_ : IsAdmissible I),
        @LimitPointCompactSpace X (iTopology I X) :=
  ⟨fun h ↦ ⟨Order.Ideal.cofinal ℕ, instIsAdmissibleCofinalNat,
      (limitPointCompactSpace_iTopology_iff (I := Order.Ideal.cofinal ℕ)).mpr h⟩,
   fun ⟨I, _, h⟩ ↦ (limitPointCompactSpace_iTopology_iff (I := I)).mp h⟩

private lemma t2Space_of_le {X : Type*} {t₁ t₂ : TopologicalSpace X} (hle : t₁ ≤ t₂)
    [hT2 : @T2Space X t₂] : @T2Space X t₁ :=
  @T2Space.mk X t₁ fun x y hxy ↦
    let ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩ := @t2_separation X t₂ hT2 x y hxy
    ⟨U, V, hle U hUo, hle V hVo, hxU, hyV, hdisj⟩

/-- If `X` is Hausdorff (`T2Space`), then `(X, iTopology I X)` is also Hausdorff for every
admissible ideal `I` on `ℕ`. -/
theorem t2Space_iTopology {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {X : Type*}
    [TopologicalSpace X] [T2Space X] : @T2Space X (iTopology I X) :=
  t2Space_of_le iTopology_le

/-- If `X` is Hausdorff (`T2Space`), then `(X, iStarTopology I X)` is also Hausdorff for every
admissible ideal `I` on `ℕ`. -/
theorem t2Space_iStarTopology {I : Order.Ideal (Set ℕ)} [IsAdmissible I] {X : Type*}
    [TopologicalSpace X] [T2Space X] : @T2Space X (iStarTopology I X) :=
  t2Space_of_le iStarTopology_le

end InducedTopologyProperties

/-! ### Non-idempotence of `iClosure` on `ℝ → ℝ` via Baire classes -/

section BaireNonIdempotence

/-- The subset of continuous functions in `ℝ → ℝ` equipped with the topology of pointwise
convergence. -/
def continuousRealFuns : Set (ℝ → ℝ) := {f : ℝ → ℝ | Continuous f}

/-- Definitional formula for `continuousRealFuns`. -/
theorem continuousRealFuns_def : continuousRealFuns = {f : ℝ → ℝ | Continuous f} := by rfl

/-- Membership in `continuousRealFuns` is equivalent to continuity. -/
@[simp, grind =]
theorem mem_continuousRealFuns_iff {f : ℝ → ℝ} : f ∈ continuousRealFuns ↔ Continuous f := Iff.rfl

/-- Dirichlet's rational indicator function on `ℝ`, equal to `1` on rational numbers and `0` on
irrational numbers. -/
noncomputable def ratIndicatorReal : ℝ → ℝ := Set.indicator (Set.range ((↑) : ℚ → ℝ)) 1

/-- Definitional formula for `ratIndicatorReal`. -/
theorem ratIndicatorReal_def :
    ratIndicatorReal = Set.indicator (Set.range ((↑) : ℚ → ℝ)) 1 := by
  rfl

/-- `ratIndicatorReal` takes the value `1` on rational inputs. -/
@[simp]
theorem ratIndicatorReal_of_mem_range_rat {x : ℝ} (hx : x ∈ Set.range ((↑) : ℚ → ℝ)) :
    ratIndicatorReal x = 1 :=
  Set.indicator_of_mem hx 1

/-- `ratIndicatorReal` takes the value `0` on irrational inputs. -/
@[simp]
theorem ratIndicatorReal_of_notMem_range_rat {x : ℝ} (hx : x ∉ Set.range ((↑) : ℚ → ℝ)) :
    ratIndicatorReal x = 0 :=
  Set.indicator_of_notMem hx 1

private lemma mem_iClosure_cofinal_iff {Y : Type*} [TopologicalSpace Y] {S : Set Y} {y : Y} :
    y ∈ iClosure (Order.Ideal.cofinal ℕ) S ↔
      ∃ u : ℕ → Y, (∀ n, u n ∈ S) ∧ Filter.Tendsto u Filter.atTop (𝓝 y) := by
  refine ⟨fun hy ↦ ?_, fun h ↦
    iStarClosure_subset_iClosure (mem_iStarClosure_iff_exists_tendsto_atTop.mpr h)⟩
  obtain ⟨L, hL, s, hs, hlim⟩ := mem_iClosure_iff.mp hy
  have hLcof : IsCofinal L := IsAdmissible.isCofinal_of_notMem hL
  let _ : Infinite L := (IsAdmissible.infinite_of_notMem hL).to_subtype
  let e : ℕ ≃o L := Nat.Subtype.orderIsoOfNat L
  rw [Order.Ideal.trace_cofinal_eq_cofinal hLcof, Order.Ideal.toFilter_cofinal] at hlim
  exact ⟨s ∘ e, fun n ↦ hs (e n), hlim.comp e.tendsto_atTop⟩

private def tentAt (a : ℝ) (k : ℕ) (x : ℝ) : ℝ := max 0 (1 - (k : ℝ) * |x - a|)

private lemma continuous_tentAt (a : ℝ) (k : ℕ) : Continuous (tentAt a k) :=
  continuous_const.max
    (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const).abs))

private lemma tendsto_tentAt (a x : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ tentAt a k x) Filter.atTop
      (𝓝 (Set.indicator ({a} : Set ℝ) 1 x)) := by
  by_cases hxa : x = a
  · subst hxa
    have heq : (fun k : ℕ ↦ tentAt x k x) = fun _ ↦ 1 := funext fun _ ↦ by simp [tentAt]
    rw [heq, Set.indicator_of_mem (Set.mem_singleton x)]
    exact tendsto_const_nhds
  · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxa)]
    have hpos : 0 < |x - a| := abs_pos.mpr (sub_ne_zero.mpr hxa)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / |x - a|)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
    have hk1 : 1 ≤ (k : ℝ) * |x - a| :=
      le_of_lt ((div_lt_iff₀ hpos).mp (hN.trans_le (Nat.cast_le.mpr hk)))
    exact max_eq_left (by linarith)

private def finiteTentSeq (e : ℕ → ℚ) : ℕ → ℕ → ℝ → ℝ
  | 0, k, x => tentAt (e 0 : ℝ) k x
  | n + 1, k, x => max (finiteTentSeq e n k x) (tentAt (e (n + 1) : ℝ) k x)

private lemma continuous_finiteTentSeq (e : ℕ → ℚ) (n k : ℕ) :
    Continuous (finiteTentSeq e n k) := by
  induction n with
  | zero => exact continuous_tentAt _ k
  | succ _ ih => exact ih.max (continuous_tentAt _ k)

private lemma indicator_one_union {A B : Set ℝ} (x : ℝ) :
    Set.indicator (A ∪ B) (1 : ℝ → ℝ) x =
      max (Set.indicator A (1 : ℝ → ℝ) x) (Set.indicator B (1 : ℝ → ℝ) x) := by
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]

private lemma tendsto_finiteTentSeq (e : ℕ → ℚ) (n : ℕ) (x : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ finiteTentSeq e n k x) Filter.atTop
      (𝓝 (Set.indicator ((fun i : ℕ ↦ (e i : ℝ)) '' Set.Iic n) 1 x)) := by
  induction n with
  | zero =>
    rw [show (Set.Iic 0 : Set ℕ) = {0} from Set.Iic_bot, Set.image_singleton]
    exact tendsto_tentAt (e 0 : ℝ) x
  | succ m ih =>
    have hset : ((fun i : ℕ ↦ (e i : ℝ)) '' Set.Iic (m + 1)) =
        ((fun i : ℕ ↦ (e i : ℝ)) '' Set.Iic m) ∪ {(e (m + 1) : ℝ)} := by
      ext y
      simp only [Set.mem_image, Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.of_le_succ hi with him | rfl
        · exact Or.inl ⟨i, him, rfl⟩
        · exact Or.inr rfl
      · rintro (⟨i, hi, rfl⟩ | rfl)
        · exact ⟨i, Nat.le_succ_of_le hi, rfl⟩
        · exact ⟨m + 1, le_rfl, rfl⟩
    rw [hset, indicator_one_union]
    exact ih.max (tendsto_tentAt (e (m + 1) : ℝ) x)

/-- Dirichlet's rational indicator `ratIndicatorReal` belongs to the iterated
`(cofinal ℕ)`-closure of `continuousRealFuns` in `ℝ → ℝ`. -/
theorem ratIndicatorReal_mem_iClosure_iClosure_continuousRealFuns :
    ratIndicatorReal ∈
      iClosure (Order.Ideal.cofinal ℕ) (iClosure (Order.Ideal.cofinal ℕ) continuousRealFuns) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  rw [mem_iClosure_cofinal_iff]
  refine ⟨fun n ↦ Set.indicator ((fun i : ℕ ↦ (e i : ℝ)) '' Set.Iic n) 1, fun n ↦ ?_, ?_⟩
  · exact mem_iClosure_cofinal_iff.mpr
      ⟨fun k ↦ finiteTentSeq e n k, fun k ↦ continuous_finiteTentSeq e n k,
       tendsto_pi_nhds.mpr fun x ↦ tendsto_finiteTentSeq e n x⟩
  · refine tendsto_pi_nhds.mpr fun x ↦ ?_
    by_cases hxq : x ∈ Set.range ((↑) : ℚ → ℝ)
    · rw [ratIndicatorReal_of_mem_range_rat hxq]
      obtain ⟨q, rfl⟩ := hxq
      obtain ⟨m, rfl⟩ := he q
      refine tendsto_atTop_of_eventually_const (i₀ := m) fun n hn ↦ ?_
      exact Set.indicator_of_mem (s := (fun i : ℕ ↦ (e i : ℝ)) '' Set.Iic n) ⟨m, hn, rfl⟩ 1
    · rw [ratIndicatorReal_of_notMem_range_rat hxq]
      refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
      exact Set.indicator_of_notMem (s := (fun i : ℕ ↦ (e i : ℝ)) '' Set.Iic n)
        (fun ⟨i, _, hix⟩ ↦ hxq ⟨e i, hix⟩) 1

/-- Dirichlet's rational indicator `ratIndicatorReal` does not belong to the single
`(cofinal ℕ)`-closure of `continuousRealFuns` in `ℝ → ℝ`. -/
theorem ratIndicatorReal_notMem_iClosure_continuousRealFuns :
    ratIndicatorReal ∉ iClosure (Order.Ideal.cofinal ℕ) continuousRealFuns := by
  intro hmem
  obtain ⟨g, hg_cont, hg_lim⟩ := mem_iClosure_cofinal_iff.mp hmem
  have hpt : ∀ x : ℝ, Filter.Tendsto (fun n ↦ g n x) Filter.atTop (𝓝 (ratIndicatorReal x)) :=
    tendsto_pi_nhds.mp hg_lim
  let E : ℕ → Set ℝ := fun N ↦
    ⋂ (m : ℕ) (_ : N ≤ m) (n : ℕ) (_ : N ≤ n), {x : ℝ | |g m x - g n x| ≤ 1 / 3}
  have hE_closed : ∀ N, IsClosed (E N) := fun N ↦
    isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
        isClosed_le ((hg_cont m).sub (hg_cont n)).abs continuous_const
  have hE_cov : (⋃ N, E N) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hpt x) (1 / 6) (by norm_num)
    refine Set.mem_iUnion.mpr ⟨N, Set.mem_iInter₂.mpr fun m hm ↦ ?_⟩
    refine Set.mem_iInter₂.mpr fun n hn ↦ ?_
    have hm' : |g m x - ratIndicatorReal x| < 1 / 6 := by simpa [Real.dist_eq] using hN m hm
    have hn' : |g n x - ratIndicatorReal x| < 1 / 6 := by simpa [Real.dist_eq] using hN n hn
    change |g m x - g n x| ≤ 1 / 3
    have htri : |g m x - g n x| ≤
        |g m x - ratIndicatorReal x| + |ratIndicatorReal x - g n x| := by
      simpa [sub_add_sub_cancel] using
        abs_add_le (g m x - ratIndicatorReal x) (ratIndicatorReal x - g n x)
    rw [abs_sub_comm (ratIndicatorReal x) (g n x)] at htri
    linarith
  obtain ⟨N, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed hE_closed hE_cov
  have hnhds : interior (E N) ∩ {x : ℝ | |g N x - g N x₀| < 1 / 6} ∈ 𝓝 x₀ :=
    Filter.inter_mem (isOpen_interior.mem_nhds hx₀)
      ((isOpen_lt ((hg_cont N).sub continuous_const).abs continuous_const).mem_nhds (by simp))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hbound : ∀ x ∈ Metric.ball x₀ δ, |ratIndicatorReal x - g N x₀| < 1 / 2 := by
    intro x hx
    obtain ⟨hxE, hxg⟩ := hball hx
    have hev : ∀ᶠ m in Filter.atTop, |g m x - g N x| ≤ 1 / 3 :=
      Filter.eventually_atTop.mpr ⟨N, fun m hm ↦
        Set.mem_iInter₂.mp (Set.mem_iInter₂.mp (interior_subset hxE) m hm) N le_rfl⟩
    have hle : |ratIndicatorReal x - g N x| ≤ 1 / 3 :=
      le_of_tendsto (((hpt x).sub tendsto_const_nhds).abs) hev
    have htri : |ratIndicatorReal x - g N x₀| ≤
        |ratIndicatorReal x - g N x| + |g N x - g N x₀| := by
      simpa [sub_add_sub_cancel] using
        abs_add_le (ratIndicatorReal x - g N x) (g N x - g N x₀)
    change |g N x - g N x₀| < 1 / 6 at hxg
    linarith
  obtain ⟨x₁, hx₁_ball, hx₁_rat⟩ :=
    Rat.denseRange_cast.inter_open_nonempty (Metric.ball x₀ δ) Metric.isOpen_ball
      (Metric.nonempty_ball.mpr hδ)
  obtain ⟨x₂, hx₂_ball, hx₂_irr⟩ :=
    dense_irrational.inter_open_nonempty (Metric.ball x₀ δ) Metric.isOpen_ball
      (Metric.nonempty_ball.mpr hδ)
  have hb₁ : |1 - g N x₀| < 1 / 2 := by
    simpa [ratIndicatorReal_of_mem_range_rat hx₁_rat] using hbound x₁ hx₁_ball
  have hx₂_not_rat : x₂ ∉ Set.range ((↑) : ℚ → ℝ) := hx₂_irr
  have hb₂ : |0 - g N x₀| < 1 / 2 := by
    simpa [ratIndicatorReal_of_notMem_range_rat hx₂_not_rat] using hbound x₂ hx₂_ball
  have h1 : 1 - g N x₀ < 1 / 2 := (abs_lt.mp hb₁).2
  have h2 : -(1 / 2) < -g N x₀ := by simpa using (abs_lt.mp hb₂).1
  linarith

/-- The `(cofinal ℕ)`-closure operator on `ℝ → ℝ` (with the topology of pointwise convergence) is
not idempotent, as witnessed by `continuousRealFuns`. -/
theorem iClosure_cofinal_not_idempotent_realFuns :
    iClosure (Order.Ideal.cofinal ℕ) (iClosure (Order.Ideal.cofinal ℕ) continuousRealFuns) ≠
      iClosure (Order.Ideal.cofinal ℕ) continuousRealFuns :=
  fun heq ↦ ratIndicatorReal_notMem_iClosure_continuousRealFuns
    (heq ▸ ratIndicatorReal_mem_iClosure_iClosure_continuousRealFuns)

end BaireNonIdempotence

/-!
### Strict refinement $\tau_{\mathcal{I}^*} \le \tau_{\mathcal{I}} < \tau$ on $[1, \omega_1]$
-/

section OrdinalIntervalExample

/-- The closed ordinal interval $[1, \omega_1]$ in `Ordinal.{0}`, where $\omega_1$ is the initial
ordinal of `Cardinal.aleph 1`. -/
@[expose]
def ClosedFirstUncountableInterval : Type 1 :=
  Set.Icc (1 : Ordinal.{0}) (Cardinal.aleph 1 : Cardinal.{0}).ord

private lemma one_lt_aleph_one_ord :
    (1 : Ordinal.{0}) < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
  rw [Cardinal.lt_ord, Ordinal.card_one]
  exact (Cardinal.natCast_lt_aleph0 (n := 1)).trans (by simp)

/-- Intrinsic linear order on `ClosedFirstUncountableInterval`. -/
noncomputable instance instLinearOrderClosedFirstUncountableInterval :
    LinearOrder ClosedFirstUncountableInterval := Subtype.instLinearOrder _

/-- Bounded order structure on `ClosedFirstUncountableInterval` with bottom `1` and top `ω₁`. -/
noncomputable instance instBoundedOrderClosedFirstUncountableInterval :
    BoundedOrder ClosedFirstUncountableInterval where
  top := ⟨(Cardinal.aleph 1 : Cardinal.{0}).ord,
    le_of_lt (Cardinal.lt_ord.mpr <| by
      rw [Ordinal.card_one]
      exact (Cardinal.natCast_lt_aleph0 (n := 1)).trans (by simp)), le_rfl⟩
  le_top x := x.2.2
  bot := ⟨1, le_rfl,
    le_of_lt (Cardinal.lt_ord.mpr <| by
      rw [Ordinal.card_one]
      exact (Cardinal.natCast_lt_aleph0 (n := 1)).trans (by simp))⟩
  bot_le x := x.2.1

/-- `ClosedFirstUncountableInterval` is nontrivial (`1 < ω₁`). -/
instance instNontrivialClosedFirstUncountableInterval :
    Nontrivial ClosedFirstUncountableInterval :=
  ⟨⊥, ⊤, fun h ↦ one_lt_aleph_one_ord.ne (congrArg Subtype.val h)⟩

/-- The intrinsic order topology on `ClosedFirstUncountableInterval`. -/
noncomputable instance instTopologicalSpaceClosedFirstUncountableInterval :
    TopologicalSpace ClosedFirstUncountableInterval :=
  Preorder.topology ClosedFirstUncountableInterval

/-- Witness that `ClosedFirstUncountableInterval` carries its order topology. -/
instance instOrderTopologyClosedFirstUncountableInterval :
    OrderTopology ClosedFirstUncountableInterval := ⟨rfl⟩

/-- The half-open ordinal interval $[1, \omega_1)$ inside `ClosedFirstUncountableInterval`. -/
def halfOpenFirstUncountableInterval : Set ClosedFirstUncountableInterval :=
  {x : ClosedFirstUncountableInterval | x.1 < (Cardinal.aleph 1 : Cardinal.{0}).ord}

/-- Definitional formula for `halfOpenFirstUncountableInterval`. -/
theorem halfOpenFirstUncountableInterval_def :
    halfOpenFirstUncountableInterval =
      {x : ClosedFirstUncountableInterval | x.1 < (Cardinal.aleph 1 : Cardinal.{0}).ord} := by
  rfl

/-- Membership in `halfOpenFirstUncountableInterval` means having ordinal value strictly below
`ω₁`. -/
@[simp, grind =]
theorem mem_halfOpenFirstUncountableInterval_iff {x : ClosedFirstUncountableInterval} :
    x ∈ halfOpenFirstUncountableInterval ↔ x.1 < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
  Iff.rfl

/-- For every admissible ideal `I` on `ℕ`, the half-open interval $[1, \omega_1)$ is closed in
`iTopology I ClosedFirstUncountableInterval`. -/
theorem isClosed_iTopology_halfOpenFirstUncountableInterval {I : Order.Ideal (Set ℕ)}
    [IsAdmissible I] :
    @IsClosed _ (iTopology I ClosedFirstUncountableInterval)
      halfOpenFirstUncountableInterval := by
  rw [isClosed_iTopology_iff]
  refine Subset.antisymm (fun x hx ↦ ?_) subset_iClosure
  by_contra hxnot
  rw [mem_halfOpenFirstUncountableInterval_iff, not_lt] at hxnot
  have hxtop : x = ⊤ := Subtype.ext (le_antisymm x.2.2 hxnot)
  subst hxtop
  obtain ⟨L, hL, s, hs, hlim⟩ := mem_iClosure_iff.mp hx
  let _ : Countable L := Set.countable_coe_iff.mpr (Set.to_countable L)
  let f : L → Ordinal.{0} := fun n ↦ (s n).1
  have hsup_omega : (⨆ n : L, f n) < Ordinal.omega 1 :=
    Ordinal.iSup_lt_omega_one fun n ↦ by
      have hsn : f n < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
        mem_halfOpenFirstUncountableInterval_iff.mp (hs n)
      rwa [Cardinal.ord_aleph] at hsn
  have hsup_lt : (⨆ n : L, f n) < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
    rwa [Cardinal.ord_aleph]
  let β : Ordinal.{0} := max 1 (⨆ n : L, f n)
  have hβ_lt : β < (Cardinal.aleph 1 : Cardinal.{0}).ord := max_lt one_lt_aleph_one_ord hsup_lt
  let b : ClosedFirstUncountableInterval := ⟨β, le_max_left _ _, le_of_lt hβ_lt⟩
  have hb_lt_top : b < ⊤ := hβ_lt
  have hbdd : BddAbove (Set.range f) :=
    ⟨(Cardinal.aleph 1 : Cardinal.{0}).ord, by rintro _ ⟨n, rfl⟩; exact (s n).2.2⟩
  have hs_le : ∀ n : L, s n ≤ b := fun n ↦ (le_ciSup hbdd n).trans (le_max_right 1 _)
  have hmem_trace : {n : L | s n ∉ Set.Ioi b} ∈ I.trace L :=
    Order.Ideal.tendsto_toFilter_iff.mp hlim (Set.Ioi b) (isOpen_Ioi.mem_nhds hb_lt_top)
  have huniv_eq : {n : L | s n ∉ Set.Ioi b} = Set.univ :=
    Set.eq_univ_of_forall fun n ↦ not_lt.mpr (hs_le n)
  rw [huniv_eq, Order.Ideal.mem_trace_iff, Set.image_univ, Subtype.range_coe] at hmem_trace
  exact hL hmem_trace

/-- The half-open interval $[1, \omega_1)$ is not closed in the order topology on
`ClosedFirstUncountableInterval`. -/
theorem not_isClosed_halfOpenFirstUncountableInterval :
    ¬ IsClosed halfOpenFirstUncountableInterval := by
  intro hclosed
  have hcompl_eq : halfOpenFirstUncountableIntervalᶜ =
      ({⊤} : Set ClosedFirstUncountableInterval) := by
    ext x
    simp only [Set.mem_compl_iff, mem_halfOpenFirstUncountableInterval_iff, not_lt,
      Set.mem_singleton_iff]
    exact ⟨fun h ↦ Subtype.ext (le_antisymm x.2.2 h), fun h ↦ h ▸ le_rfl⟩
  have hopen_top : IsOpen ({⊤} : Set ClosedFirstUncountableInterval) :=
    hcompl_eq ▸ hclosed.isOpen_compl
  obtain ⟨a, ha_lt, ha_sub⟩ := nhds_top_basis.mem_iff.mp
    (hopen_top.mem_nhds (Set.mem_singleton (⊤ : ClosedFirstUncountableInterval)))
  have hsucc_lt : Order.succ a.1 < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
    (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt ha_lt
  let c : ClosedFirstUncountableInterval :=
    ⟨Order.succ a.1, a.2.1.trans (Order.le_succ a.1), le_of_lt hsucc_lt⟩
  have hc_eq : c = ⊤ := Set.mem_singleton_iff.mp (ha_sub (Order.lt_succ a.1))
  exact hsucc_lt.ne (congrArg Subtype.val hc_eq)

/-- On `ClosedFirstUncountableInterval`, `iTopology I` is strictly finer than the order topology
for every admissible ideal `I` on `ℕ`. -/
theorem iTopology_lt_closedFirstUncountableInterval {I : Order.Ideal (Set ℕ)} [IsAdmissible I] :
    iTopology I ClosedFirstUncountableInterval <
      instTopologicalSpaceClosedFirstUncountableInterval := by
  refine lt_of_le_of_ne iTopology_le fun heq ↦ not_isClosed_halfOpenFirstUncountableInterval ?_
  have hcl := isClosed_iTopology_halfOpenFirstUncountableInterval (I := I)
  rwa [heq] at hcl

/-- On `ClosedFirstUncountableInterval`, `iStarTopology I` is strictly finer than the order
topology for every admissible ideal `I` on `ℕ`. -/
theorem iStarTopology_lt_closedFirstUncountableInterval {I : Order.Ideal (Set ℕ)}
    [IsAdmissible I] :
    iStarTopology I ClosedFirstUncountableInterval <
      instTopologicalSpaceClosedFirstUncountableInterval :=
  lt_of_le_of_lt iStarTopology_le_iTopology iTopology_lt_closedFirstUncountableInterval

end OrdinalIntervalExample

end Papers.arxiv_2107_00050
