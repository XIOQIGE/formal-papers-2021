module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyong Hu, Vijay K. Garg,
   "Characterization of Super-stable Matchings", arXiv:2105.09602,
   https://arxiv.org/abs/2105.09602. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09602.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Super-Stable Matching Polytope, Self-Duality, and Partial Order Preference Lists

This module formalizes Sections 5, 5.1, and 5.2 (`main.tex:324-436`) of Changyong Hu and
Vijay K. Garg, *Characterization of Super-stable Matchings* (`arXiv:2105.09602`), resolving the
open problem of Gusfield and Irving (1989):

* **Theorem (`thm:susm`, `main.tex:326-337`)**: The super-stable matching polytope `SUSM(G)` is
  described by the linear system (1a)–(1c), and every extreme point is the `{0, 1}` incidence vector
  of a super-stable matching (`extremePoints_fractionalSuperStable`,
  `fractionalSuperStable_eq_convexHull`).
* **Lemma (`lem:susm-equal`, `main.tex:343-345`)** and its partial-order generalization
  (`main.tex:424-426`): for every `u ∈ V⁺` and every maximal positive neighbor `v ∈ N*(u)`, `u` is
  the unique minimal positive neighbor of `v` and `∑_{j ∈ N(v)} x_{j,v} = 1`.
* **Corollaries (`main.tex:363-370`)**: bijections between `U ∩ V⁺` and `F_W(x)` (resp. `W ∩ V⁺`
  and `F_U(x)`) with unit degree sums on `V⁺`.
* **Self-Duality Lemma (`main.tex:395-400`)**: every `x ∈ FSUSM(G, P)` is optimal for `(LP)` and
  `(α, x)` with `α_v = ∑_{i ∈ N(v)} x_{v,i}` is optimal for `(DLP)`.
* **Partial Order Preference Lists (`main.tex:418-436`)**: the same linear system (1a)–(1c)
  characterizes the super-stable matching polytope when preference lists are arbitrary partial
  orders (`extremePoints_fractionalSuperStablePO`, `fractionalSuperStablePO_eq_convexHull`).

## Main definitions

* `Papers.arxiv_2105_09602.matchingVec`: `{0, 1}` incidence vector of a partial matching.
* `Papers.arxiv_2105_09602.SMPOInstance.IsFractionalSuperStable`,
  `Papers.arxiv_2105_09602.SMPOInstance.fractionalSuperStable`.
* `Papers.arxiv_2105_09602.SMTIInstance.IsFractionalSuperStable`,
  `Papers.arxiv_2105_09602.SMTIInstance.fractionalSuperStable`,
  `Papers.arxiv_2105_09602.SMTIInstance.IsDualFeasible`,
  `Papers.arxiv_2105_09602.SMTIInstance.primalObj`,
  `Papers.arxiv_2105_09602.SMTIInstance.dualObj`.

## Main results

* `Papers.arxiv_2105_09602.SMPOInstance.unique_minimal_and_sum_eq_one_po`,
  `Papers.arxiv_2105_09602.SMPOInstance.extremePoints_fractionalSuperStablePO`,
  `Papers.arxiv_2105_09602.SMPOInstance.fractionalSuperStablePO_eq_convexHull`.
* `Papers.arxiv_2105_09602.SMTIInstance.unique_minimal_and_sum_eq_one`,
  `Papers.arxiv_2105_09602.SMTIInstance.bijection_posMen_FW_and_sum_eq_one`,
  `Papers.arxiv_2105_09602.SMTIInstance.bijection_posWomen_FU_and_sum_eq_one`,
  `Papers.arxiv_2105_09602.SMTIInstance.extremePoints_fractionalSuperStable`,
  `Papers.arxiv_2105_09602.SMTIInstance.fractionalSuperStable_eq_convexHull`.
* `Papers.arxiv_2105_09602.SMTIInstance.weak_duality_superStable`,
  `Papers.arxiv_2105_09602.SMTIInstance.selfDuality_primal_optimal`,
  `Papers.arxiv_2105_09602.SMTIInstance.selfDuality_dual_optimal`.
-/

public section

namespace Papers.arxiv_2105_09602

/-- The `{0, 1}` incidence vector `χ^M : A × B → ℝ` of a partial matching `M : A ≃. B`. -/
@[expose] noncomputable def matchingVec {A B : Type*} (M : A ≃. B) (e : A × B) : ℝ := by
  classical
  exact if M e.1 = some e.2 then 1 else 0

/-- Evaluating `matchingVec M` as an `if`-expression under any decidable equality instance. -/
theorem matchingVec_eq_ite {A B : Type*} (M : A ≃. B) (e : A × B)
    [Decidable (M e.1 = some e.2)] :
    matchingVec M e = if M e.1 = some e.2 then 1 else 0 := by
  classical unfold matchingVec; congr 1

/-- `matchingVec` is injective on partial matchings. -/
theorem matchingVec_injective {A B : Type*} :
    Function.Injective (matchingVec (A := A) (B := B)) := by
  classical
  intro M N h
  refine PEquiv.ext fun m => ?_
  cases hMm : M m with
  | none =>
    cases hNm : N m with
    | none => rfl
    | some w =>
      have hv := congrFun h (m, w)
      simp [matchingVec, hMm, hNm] at hv
  | some w =>
    have hv := congrFun h (m, w)
    simp only [matchingVec, hMm, ↓reduceIte] at hv
    split_ifs at hv with hNm
    · exact hNm.symm
    · norm_num at hv

/-- Support men `U ∩ V⁺` covered by positive entries of `x`. -/
noncomputable def posMen {A B : Type*} [Fintype A] (x : A × B → ℝ) : Finset A := by
  classical
  exact Finset.univ.filter fun u => ∃ w : B, 0 < x (u, w)

/-- Support women `W ∩ V⁺` covered by positive entries of `x`. -/
noncomputable def posWomen {A B : Type*} [Fintype B] (x : A × B → ℝ) : Finset B := by
  classical
  exact Finset.univ.filter fun w => ∃ u : A, 0 < x (u, w)

/-- Membership characterization for `posMen`. -/
@[simp] theorem mem_posMen {A B : Type*} [Fintype A] {x : A × B → ℝ} {u : A} :
    u ∈ posMen x ↔ ∃ w : B, 0 < x (u, w) := by
  classical simp [posMen]

/-- Membership characterization for `posWomen`. -/
@[simp] theorem mem_posWomen {A B : Type*} [Fintype B] {x : A × B → ℝ} {w : B} :
    w ∈ posWomen x ↔ ∃ u : A, 0 < x (u, w) := by
  classical simp [posWomen]

/-- Filtered row sum of `matchingVec M` for man `u`. -/
theorem sum_filter_matchingVec_u {A B : Type*} [Fintype B] (M : A ≃. B) (u : A)
    (P : B → Prop) [DecidablePred P] :
    (∑ i ∈ Finset.univ.filter P, matchingVec M (u, i)) =
      match M u with | some w₀ => if P w₀ then 1 else 0 | none => 0 := by
  classical
  cases hMu : M u with
  | none => exact Finset.sum_eq_zero fun i _ => by simp [matchingVec, hMu]
  | some w₀ =>
    dsimp only
    by_cases hP : P w₀
    · rw [ite_eq_left hP, Finset.sum_eq_single w₀]
      · simp [matchingVec, hMu]
      · intro i _ hine; simp [matchingVec, hMu, hine.symm]
      · intro hnot; exact False.elim (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hP⟩))
    · rw [ite_eq_right hP]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hine : w₀ ≠ i := fun h => hP (h ▸ (Finset.mem_filter.1 hi).2)
      simp [matchingVec, hMu, hine]

/-- Filtered column sum of `matchingVec M` for woman `w`. -/
theorem sum_filter_matchingVec_w {A B : Type*} [Fintype A] (M : A ≃. B) (w : B)
    (P : A → Prop) [DecidablePred P] :
    (∑ j ∈ Finset.univ.filter P, matchingVec M (j, w)) =
      match M.symm w with | some u₀ => if P u₀ then 1 else 0 | none => 0 := by
  classical
  cases hMw : M.symm w with
  | none =>
    exact Finset.sum_eq_zero fun j _ => by
      unfold matchingVec
      rw [ite_eq_right fun h => by rw [M.eq_some_iff.2 h] at hMw; cases hMw]
  | some u₀ =>
    dsimp only
    by_cases hP : P u₀
    · rw [ite_eq_left hP, Finset.sum_eq_single u₀]
      · simp [matchingVec, M.eq_some_iff.1 hMw]
      · intro j _ hjne
        unfold matchingVec
        rw [ite_eq_right fun h => hjne (Option.some.inj ((M.eq_some_iff.2 h).symm.trans hMw))]
      · intro hnot; exact False.elim (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hP⟩))
    · rw [ite_eq_right hP]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjne : j ≠ u₀ := fun h => hP (h ▸ (Finset.mem_filter.1 hj).2)
      unfold matchingVec
      rw [ite_eq_right fun h => hjne (Option.some.inj ((M.eq_some_iff.2 h).symm.trans hMw))]

private theorem stabExpr_bounds {A B : Type*} [Fintype A] [Fintype B]
    (I : SMPOInstance A B) (M : A ≃. B) (u : A) (w : B)
    [DecidablePred fun i => I.manLt u i w] [DecidablePred fun j => I.womanLt w j u] :
    let c : ℝ :=
      (∑ i ∈ Finset.univ.filter fun i => I.manLt u i w, matchingVec M (u, i)) +
      (∑ j ∈ Finset.univ.filter fun j => I.womanLt w j u, matchingVec M (j, w)) +
      matchingVec M (u, w)
    0 ≤ c ∧ c ≤ 2 := by
  dsimp only
  rw [sum_filter_matchingVec_u, sum_filter_matchingVec_w]
  unfold matchingVec
  by_cases hMw_eq : M u = some w
  · rw [hMw_eq, ite_eq_left rfl]
    dsimp only
    rw [ite_eq_right ((I.manLt_strict u).irrefl w)]
    cases M.symm w <;> dsimp only <;> (try split_ifs) <;> norm_num
  · rw [ite_eq_right hMw_eq]
    cases M u <;> cases M.symm w <;> dsimp only <;> (try split_ifs) <;> norm_num

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

namespace SMPOInstance

variable {A B : Type*} [Fintype A] [Fintype B] (I : SMPOInstance A B)

/-- Dual partial-order instance obtained by exchanging `A` and `B`. -/
@[expose, simps]
def swap : SMPOInstance B A where
  adj w m := I.adj m w
  manLt := I.womanLt
  womanLt := I.manLt
  manLt_strict := I.womanLt_strict
  womanLt_strict := I.manLt_strict

/-- Linear system (1a)–(1c) for fractional super-stable matchings under partial-order preferences
(`main.tex:330-335`, `main.tex:419`): supported on edges of `I`, nonnegative, degree sums at most
`1`, and stability inequality `∑_{i >_u v} x_{u,i} + ∑_{j >_v u} x_{j,v} + x_{u,v} ≥ 1` on every
edge `(u, v) ∈ E`. -/
@[expose] def IsFractionalSuperStable (x : A × B → ℝ) : Prop := by
  classical
  exact (∀ u w, ¬ I.adj u w → x (u, w) = 0) ∧
    (∀ u w, 0 ≤ x (u, w)) ∧
    (∀ u : A, ∑ w : B, x (u, w) ≤ 1) ∧
    (∀ w : B, ∑ u : A, x (u, w) ≤ 1) ∧
    (∀ u w, I.adj u w →
      1 ≤ (∑ i ∈ Finset.univ.filter fun i => I.manLt u i w, x (u, i)) +
        (∑ j ∈ Finset.univ.filter fun j => I.womanLt w j u, x (j, w)) + x (u, w))

/-- The fractional super-stable matching polytope `FSUSM(G)` defined by (1a)–(1c). -/
@[expose] def fractionalSuperStable : Set (A × B → ℝ) :=
  {x | I.IsFractionalSuperStable x}

/-- Maximal elements `N*(u)` of `{w : x(u, w) > 0}` under `u`'s partial-order preference. -/
@[expose] noncomputable def maxManNeighbors (x : A × B → ℝ) (u : A) : Finset B := by
  classical
  exact Finset.univ.filter fun w => 0 < x (u, w) ∧ ∀ i : B, I.manLt u i w → x (u, i) ≤ 0

/-- Maximal elements `N*(w)` of `{u : x(u, w) > 0}` under `w`'s partial-order preference. -/
@[expose] noncomputable def maxWomanNeighbors (x : A × B → ℝ) (w : B) : Finset A := by
  classical
  exact Finset.univ.filter fun u => 0 < x (u, w) ∧ ∀ j : A, I.womanLt w j u → x (j, w) ≤ 0

/-- Image `F_W(x) = ⋃_{u ∈ U ∩ V⁺} N*(u)`. -/
@[expose] noncomputable def fwSet (x : A × B → ℝ) : Finset B := by
  classical
  exact Finset.univ.filter fun w => ∃ u ∈ posMen x, w ∈ I.maxManNeighbors x u

/-- Image `F_U(x) = ⋃_{w ∈ W ∩ V⁺} N*(w)`. -/
@[expose] noncomputable def fuSet (x : A × B → ℝ) : Finset A := by
  classical
  exact Finset.univ.filter fun u => ∃ w ∈ posWomen x, u ∈ I.maxWomanNeighbors x w

omit [Fintype A] in
/-- Membership in `maxManNeighbors`. -/
theorem mem_maxManNeighbors {x : A × B → ℝ} {u : A} {w : B} :
    w ∈ I.maxManNeighbors x u ↔ 0 < x (u, w) ∧ ∀ i : B, I.manLt u i w → x (u, i) ≤ 0 := by
  classical simp [maxManNeighbors]

omit [Fintype B] in
/-- Membership in `maxWomanNeighbors`. -/
theorem mem_maxWomanNeighbors {x : A × B → ℝ} {w : B} {u : A} :
    u ∈ I.maxWomanNeighbors x w ↔ 0 < x (u, w) ∧ ∀ j : A, I.womanLt w j u → x (j, w) ≤ 0 := by
  classical simp [maxWomanNeighbors]

/-- Membership in `fwSet`. -/
theorem mem_fwSet {x : A × B → ℝ} {w : B} :
    w ∈ I.fwSet x ↔ ∃ u ∈ posMen x, w ∈ I.maxManNeighbors x u := by classical simp [fwSet]

/-- Membership in `fuSet`. -/
theorem mem_fuSet {x : A × B → ℝ} {u : A} :
    u ∈ I.fuSet x ↔ ∃ w ∈ posWomen x, u ∈ I.maxWomanNeighbors x w := by classical simp [fuSet]

/-- Every entry of `x ∈ I.fractionalSuperStable` is at most `1`. -/
theorem entry_le_one_of_mem_fractionalSuperStable {x : A × B → ℝ}
    (hx : x ∈ I.fractionalSuperStable) (u : A) (w : B) : x (u, w) ≤ 1 := by
  calc x (u, w) ≤ ∑ w' : B, x (u, w') :=
      Finset.single_le_sum (fun w' _ => hx.2.1 u w') (Finset.mem_univ w)
    _ ≤ 1 := hx.2.2.1 u

/-- Swap symmetry of `IsFractionalSuperStable`. -/
theorem isFractionalSuperStable_swap {x : A × B → ℝ} (hx : I.IsFractionalSuperStable x) :
    I.swap.IsFractionalSuperStable (fun e => x (e.2, e.1)) := by
  classical
  rcases hx with ⟨hsupp, hnn, hrow, hcol, hstab⟩
  refine ⟨fun w u hna => hsupp u w hna, fun w u => hnn u w, hcol, hrow, fun w u hadj => ?_⟩
  have h := hstab u w hadj
  have h1 : (∑ i ∈ Finset.univ.filter (fun i => I.swap.manLt w i u), x (i, w)) =
      ∑ j ∈ Finset.univ.filter (fun j => I.womanLt w j u), x (j, w) := by
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; rw [Finset.mem_filter, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, swap]
  have h2 : (∑ j ∈ Finset.univ.filter (fun j => I.swap.womanLt u j w), x (u, j)) =
      ∑ i ∈ Finset.univ.filter (fun i => I.manLt u i w), x (u, i) := by
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; rw [Finset.mem_filter, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, swap]
  rw [h1, h2]
  linarith

/-- The fractional super-stable matching polytope is convex. -/
theorem convex_fractionalSuperStable : Convex ℝ I.fractionalSuperStable := by
  classical
  rintro x ⟨hxs, hxnn, hxrow, hxcol, hxstab⟩ y ⟨hys, hynn, hyrow, hycol, hystab⟩ a b ha hb hab
  refine ⟨fun u w hna => by simp [hxs u w hna, hys u w hna],
    fun u w => add_nonneg (mul_nonneg ha (hxnn u w)) (mul_nonneg hb (hynn u w)),
    fun u => ?_, fun w => ?_, fun u w hadj => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [hxrow u, hyrow u]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [hxcol w, hycol w]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [hxstab u w hadj, hystab u w hadj]

/-- The fractional super-stable matching polytope is compact. -/
private theorem isCompact_fractionalSuperStable : IsCompact I.fractionalSuperStable := by
  classical
  have hsub : I.fractionalSuperStable ⊆ Set.pi Set.univ fun _ : A × B => Set.Icc (0 : ℝ) 1 :=
    fun x hx e _ => ⟨hx.2.1 e.1 e.2, I.entry_le_one_of_mem_fractionalSuperStable hx e.1 e.2⟩
  refine (isCompact_univ_pi fun _ : A × B => isCompact_Icc).of_isClosed_subset ?_ hsub
  have h1 : IsClosed {x : A × B → ℝ | ∀ u w, ¬ I.adj u w → x (u, w) = 0} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun w => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply (u, w)) continuous_const
  have h2 : IsClosed {x : A × B → ℝ | ∀ u w, 0 ≤ x (u, w)} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun w =>
      isClosed_le continuous_const (continuous_apply (u, w))
  have h3 : IsClosed {x : A × B → ℝ | ∀ u : A, ∑ w : B, x (u, w) ≤ 1} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun u => isClosed_le
      (continuous_finset_sum_real Finset.univ (fun w (x : A × B → ℝ) => x (u, w))
        fun w _ => continuous_apply (u, w)) continuous_const
  have h4 : IsClosed {x : A × B → ℝ | ∀ w : B, ∑ u : A, x (u, w) ≤ 1} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun w => isClosed_le
      (continuous_finset_sum_real Finset.univ (fun u (x : A × B → ℝ) => x (u, w))
        fun u _ => continuous_apply (u, w)) continuous_const
  have h5 : IsClosed {x : A × B → ℝ | ∀ u w, I.adj u w →
      1 ≤ (∑ i ∈ Finset.univ.filter fun i => I.manLt u i w, x (u, i)) +
        (∑ j ∈ Finset.univ.filter fun j => I.womanLt w j u, x (j, w)) + x (u, w)} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun w => isClosed_iInter fun _ =>
      isClosed_le continuous_const
        (((continuous_finset_sum_real _ (fun i (x : A × B → ℝ) => x (u, i))
            fun i _ => continuous_apply (u, i)).add
          (continuous_finset_sum_real _ (fun j (x : A × B → ℝ) => x (j, w))
            fun j _ => continuous_apply (j, w))).add
          (continuous_apply (u, w)))
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-- The incidence vector `matchingVec M` lies in `I.fractionalSuperStable` iff `M` is
super-stable in `I`. -/
theorem matchingVec_mem_fractionalSuperStable_iff (M : A ≃. B) :
    matchingVec M ∈ I.fractionalSuperStable ↔ I.IsSuperStable M := by
  classical
  have hnn : ∀ u w, 0 ≤ matchingVec M (u, w) := fun u w => by
    unfold matchingVec; split_ifs <;> norm_num
  constructor
  · rintro ⟨hsupp, -, -, -, hstab⟩
    refine ⟨fun u w hMw => ?_, fun u w ⟨hadj, hne, hm, hw⟩ => ?_⟩
    · by_contra hna
      have h0 := hsupp u w hna
      simp [matchingVec, hMw] at h0
    · have h0 : matchingVec M (u, w) = 0 := by simp [matchingVec, hne]
      have hs1 : (∑ i ∈ Finset.univ.filter fun i => I.manLt u i w, matchingVec M (u, i)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hlt := (Finset.mem_filter.1 hi).2
        unfold matchingVec
        rw [ite_eq_right fun h => hm i h hlt]
      have hs2 :
          (∑ j ∈ Finset.univ.filter fun j => I.womanLt w j u, matchingVec M (j, w)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hlt := (Finset.mem_filter.1 hj).2
        unfold matchingVec
        rw [ite_eq_right fun h => hw j (M.eq_some_iff.2 h) hlt]
      linarith [hstab u w hadj]
  · intro ⟨hvalid, hnb⟩
    refine ⟨fun u w hna => by
        unfold matchingVec
        rw [ite_eq_right fun h => hna (hvalid u w h)],
      hnn, fun u => ?_, fun w => ?_, fun u w hadj => ?_⟩
    · have h := sum_filter_matchingVec_u M u (fun _ => True)
      simp only [Finset.filter_true, ↓reduceIte] at h; rw [h]; cases M u <;> norm_num
    · have h := sum_filter_matchingVec_w M w (fun _ => True)
      simp only [Finset.filter_true, ↓reduceIte] at h; rw [h]; cases M.symm w <;> norm_num
    · by_cases hMw : M u = some w
      · have h1 : matchingVec M (u, w) = 1 := by simp [matchingVec, hMw]
        have hs1 : 0 ≤ ∑ i ∈ Finset.univ.filter fun i => I.manLt u i w, matchingVec M (u, i) :=
          Finset.sum_nonneg fun i _ => hnn u i
        have hs2 : 0 ≤ ∑ j ∈ Finset.univ.filter fun j => I.womanLt w j u, matchingVec M (j, w) :=
          Finset.sum_nonneg fun j _ => hnn j w
        linarith
      · have hnotblk : ¬ I.IsSuperBlocking M u w := hnb u w
        rw [I.isSuperBlocking_iff] at hnotblk
        push Not at hnotblk
        obtain hpref := hnotblk hadj hMw
        by_cases hman : ∃ w', M u = some w' ∧ I.manLt u w' w
        · obtain ⟨w', hMu, hlt⟩ := hman
          have hs1 :
              1 ≤ ∑ i ∈ Finset.univ.filter fun i => I.manLt u i w, matchingVec M (u, i) := by
            calc (1 : ℝ) = matchingVec M (u, w') := by simp [matchingVec, hMu]
              _ ≤ _ := Finset.single_le_sum (fun i _ => hnn u i)
                (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
          have hs2 :
              0 ≤ ∑ j ∈ Finset.univ.filter fun j => I.womanLt w j u, matchingVec M (j, w) :=
            Finset.sum_nonneg fun j _ => hnn j w
          linarith [hnn u w]
        · push Not at hman
          obtain ⟨u', hMw', hlt⟩ := hpref hman
          have hMu' : M u' = some w := M.eq_some_iff.1 hMw'
          have hs2 :
              1 ≤ ∑ j ∈ Finset.univ.filter fun j => I.womanLt w j u, matchingVec M (j, w) := by
            calc (1 : ℝ) = matchingVec M (u', w) := by simp [matchingVec, hMu']
              _ ≤ _ := Finset.single_le_sum (fun j _ => hnn j w)
                (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
          have hs1 :
              0 ≤ ∑ i ∈ Finset.univ.filter fun i => I.manLt u i w, matchingVec M (u, i) :=
            Finset.sum_nonneg fun i _ => hnn u i
          linarith [hnn u w]

/-- **Section 5.2 Lemma (`main.tex:424-426`)** (Partial-order generalization of `lem:susm-equal`):
for every `x ∈ I.fractionalSuperStable`, every `u : A`, and every `v ∈ N*(u)`, `u` is the unique
minimal (in fact strict minimum) element of `{j : x(j, v) > 0}`, and `∑ j, x(j, v) = 1`. -/
theorem unique_minimal_and_sum_eq_one_po {x : A × B → ℝ} (hx : x ∈ I.fractionalSuperStable)
    {u : A} {v : B} (hv : v ∈ I.maxManNeighbors x u) :
    (∀ j : A, 0 < x (j, v) → j ≠ u → I.womanLt v j u) ∧ (∑ j : A, x (j, v) = 1) := by
  classical
  rcases hx with ⟨hsupp, hnn, -, hcol, hstab⟩
  obtain ⟨-, hpos, hmax⟩ := Finset.mem_filter.1 hv
  have hadj : I.adj u v := by
    by_contra hna
    linarith [hsupp u v hna]
  have hman_zero : (∑ i ∈ Finset.univ.filter fun i => I.manLt u i v, x (u, i)) = 0 :=
    Finset.sum_eq_zero fun i hi => le_antisymm (hmax i (Finset.mem_filter.1 hi).2) (hnn u i)
  have h1 : 1 ≤ (∑ j ∈ Finset.univ.filter fun j => I.womanLt v j u, x (j, v)) + x (u, v) := by
    linarith [hstab u v hadj]
  have hnot_lt_self : ¬ I.womanLt v u u := (I.womanLt_strict v).irrefl u
  let S_gt := Finset.univ.filter fun j => I.womanLt v j u
  have hu_notin : u ∉ S_gt := fun h => hnot_lt_self (Finset.mem_filter.1 h).2
  have hsub_sum : (∑ j ∈ insert u S_gt, x (j, v)) =
      (∑ j ∈ S_gt, x (j, v)) + x (u, v) := by
    rw [Finset.sum_insert hu_notin, add_comm]
  have hcomp_split : (∑ j : A, x (j, v)) =
      (∑ j ∈ insert u S_gt, x (j, v)) + (∑ j ∈ Finset.univ \ insert u S_gt, x (j, v)) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hrem_nn : 0 ≤ ∑ j ∈ Finset.univ \ insert u S_gt, x (j, v) :=
    Finset.sum_nonneg fun j _ => hnn j v
  have hcol_v := hcol v
  have hrem_zero : (∑ j ∈ Finset.univ \ insert u S_gt, x (j, v)) = 0 := by linarith
  have hsum_eq : (∑ j : A, x (j, v)) = 1 := by linarith
  refine ⟨fun j hjpos hjne => ?_, hsum_eq⟩
  by_contra hnotlt
  have hj_mem : j ∈ Finset.univ \ insert u S_gt := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
      not_or, S_gt]
    exact ⟨hjne, hnotlt⟩
  have hxj_zero : x (j, v) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnn k v).1 hrem_zero j hj_mem
  linarith

private theorem exists_maximal_in_finite_strictOrder {α : Type*}
    (lt : α → α → Prop) [IsStrictOrder α lt] (S : Finset α) (hSne : S.Nonempty) :
    ∃ a ∈ S, ∀ b ∈ S, ¬ lt b a := by
  classical
  -- Induct on the size of the strictly better set `{b ∈ S | lt b a}`.
  let better (a : α) : Finset α := S.filter fun b => lt b a
  obtain ⟨a, haS, hmin⟩ := Finset.exists_min_image S (fun x => (better x).card) hSne
  refine ⟨a, haS, fun b hbS hba => ?_⟩
  have hsub : better b ⊂ better a := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun c hc => ?_, fun heq => ?_⟩
    · obtain ⟨hcS, hcb⟩ := Finset.mem_filter.1 hc
      exact Finset.mem_filter.2 ⟨hcS, _root_.trans hcb hba⟩
    · have hb_in_a : b ∈ better a := Finset.mem_filter.2 ⟨hbS, hba⟩
      rw [← heq] at hb_in_a
      exact irrefl b (Finset.mem_filter.1 hb_in_a).2
  have hlt_card : (better b).card < (better a).card := Finset.card_lt_card hsub
  have hle_card : (better a).card ≤ (better b).card := hmin b hbS
  omega

/-- Every vertex in `U ∩ V⁺` has a nonempty maximal positive neighbor set `N*(u)`. -/
theorem maxManNeighbors_nonempty {x : A × B → ℝ}
    {u : A} (hu : u ∈ posMen x) : (I.maxManNeighbors x u).Nonempty := by
  classical
  let S : Finset B := Finset.univ.filter fun w => 0 < x (u, w)
  have hSne : S.Nonempty := by
    obtain ⟨w, hw⟩ := mem_posMen.1 hu
    exact ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, hw⟩⟩
  have : IsStrictOrder B (I.manLt u) := I.manLt_strict u
  obtain ⟨w, hwS, hwmax⟩ := exists_maximal_in_finite_strictOrder (I.manLt u) S hSne
  refine ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, (Finset.mem_filter.1 hwS).2, fun i hilt => ?_⟩⟩
  by_contra hpos
  push Not at hpos
  exact hwmax i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hpos⟩) hilt

/-- For any `v`, at most one `u` satisfies `v ∈ N*(u)` (`main.tex:355`). -/
theorem eq_of_mem_maxManNeighbors {x : A × B → ℝ} (hx : x ∈ I.fractionalSuperStable)
    {u₁ u₂ : A} {v : B} (h₁ : v ∈ I.maxManNeighbors x u₁) (h₂ : v ∈ I.maxManNeighbors x u₂) :
    u₁ = u₂ := by
  classical
  by_contra hne
  have hpos₁ : 0 < x (u₁, v) := (Finset.mem_filter.1 h₁).2.1
  have hpos₂ : 0 < x (u₂, v) := (Finset.mem_filter.1 h₂).2.1
  have hlt1 : I.womanLt v u₂ u₁ :=
    (I.unique_minimal_and_sum_eq_one_po hx h₁).1 u₂ hpos₂ (Ne.symm hne)
  have hlt2 : I.womanLt v u₁ u₂ := (I.unique_minimal_and_sum_eq_one_po hx h₂).1 u₁ hpos₁ hne
  exact (I.womanLt_strict v).irrefl u₁ ((I.womanLt_strict v).trans _ _ _ hlt2 hlt1)

/-- **Corollary (`main.tex:363-365`, partial-order generality)**: for every `x ∈ FSUSM`,
every `u ∈ U ∩ V⁺` has a unique maximal positive neighbor `x*(u)`, yielding a bijection between
`U ∩ V⁺` and `F_W(x)`, and `∑ w, x(u, w) = 1` for every `u ∈ U ∩ V⁺`. -/
theorem bijection_posMen_fwSet_and_sum_eq_one_po {x : A × B → ℝ}
    (hx : x ∈ I.fractionalSuperStable) :
    (∀ u ∈ posMen x, (I.maxManNeighbors x u).card = 1) ∧
    (I.fwSet x).card = (posMen x).card ∧
    (∀ u ∈ posMen x, ∑ w : B, x (u, w) = 1) := by
  classical
  have hdisj : Set.PairwiseDisjoint (posMen x : Set A) (I.maxManNeighbors x) := by
    intro u₁ _ u₂ _ hne
    refine Finset.disjoint_left.2 fun w hw₁ hw₂ => hne (I.eq_of_mem_maxManNeighbors hx hw₁ hw₂)
  have hfw_eq : I.fwSet x = (posMen x).biUnion (I.maxManNeighbors x) := by
    ext w
    simp [fwSet]
  have hcard_ge : (posMen x).card ≤ (I.fwSet x).card := by
    rw [hfw_eq, Finset.card_biUnion hdisj]
    calc (posMen x).card = ∑ _u ∈ posMen x, 1 := by simp
      _ ≤ ∑ u ∈ posMen x, (I.maxManNeighbors x u).card :=
        Finset.sum_le_sum fun u hu => Finset.card_pos.2 (I.maxManNeighbors_nonempty hu)
  have hfw_sum_one : ∀ w ∈ I.fwSet x, ∑ u : A, x (u, w) = 1 := by
    intro w hw
    obtain ⟨u, -, hwu⟩ := (Finset.mem_filter.1 hw).2
    exact (I.unique_minimal_and_sum_eq_one_po hx hwu).2
  have hsum_posMen : ∀ w : B, (∑ u : A, x (u, w)) = ∑ u ∈ posMen x, x (u, w) := by
    intro w
    refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu_not => ?_).symm
    have hnn := hx.2.1 u w
    have hle : x (u, w) ≤ 0 := by
      by_contra hpos
      push Not at hpos
      exact hu_not (mem_posMen.2 ⟨w, hpos⟩)
    linarith
  have hcalc : ((I.fwSet x).card : ℝ) ≤ (posMen x).card := by
    calc ((I.fwSet x).card : ℝ)
        = ∑ w ∈ I.fwSet x, (1 : ℝ) := by simp
      _ = ∑ w ∈ I.fwSet x, ∑ u : A, x (u, w) := by
          refine Finset.sum_congr rfl fun w hw => (hfw_sum_one w hw).symm
      _ = ∑ w ∈ I.fwSet x, ∑ u ∈ posMen x, x (u, w) := by
          refine Finset.sum_congr rfl fun w _ => hsum_posMen w
      _ = ∑ u ∈ posMen x, ∑ w ∈ I.fwSet x, x (u, w) := Finset.sum_comm
      _ ≤ ∑ u ∈ posMen x, ∑ w : B, x (u, w) :=
          Finset.sum_le_sum fun u _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun w _ _ => hx.2.1 u w)
      _ ≤ ∑ _u ∈ posMen x, (1 : ℝ) := Finset.sum_le_sum fun u _ => hx.2.2.1 u
      _ = ((posMen x).card : ℝ) := by simp
  have hcard_le : (I.fwSet x).card ≤ (posMen x).card := by exact_mod_cast hcalc
  have hcard_eq : (I.fwSet x).card = (posMen x).card := le_antisymm hcard_le hcard_ge
  have hcard_one : ∀ u ∈ posMen x, (I.maxManNeighbors x u).card = 1 := by
    have hsum_eq : ∑ u ∈ posMen x, (I.maxManNeighbors x u).card = ∑ _u ∈ posMen x, 1 := by
      rw [← Finset.card_biUnion hdisj, ← hfw_eq, hcard_eq]
      simp
    intro u hu
    have hge1 : ∀ a ∈ posMen x, 1 ≤ (I.maxManNeighbors x a).card := fun a ha =>
      Finset.card_pos.2 (I.maxManNeighbors_nonempty ha)
    by_contra hne1
    have hgt1 : 1 < (I.maxManNeighbors x u).card := lt_of_le_of_ne (hge1 u hu) (Ne.symm hne1)
    have hlt := Finset.sum_lt_sum hge1 ⟨u, hu, hgt1⟩
    omega
  have hrow_one : ∀ u ∈ posMen x, ∑ w : B, x (u, w) = 1 := by
    have hsum_row_ge : ((posMen x).card : ℝ) ≤ ∑ u ∈ posMen x, ∑ w : B, x (u, w) := by
      calc ((posMen x).card : ℝ)
          = ((I.fwSet x).card : ℝ) := by exact_mod_cast hcard_eq.symm
        _ = ∑ w ∈ I.fwSet x, (1 : ℝ) := by simp
        _ = ∑ w ∈ I.fwSet x, ∑ u : A, x (u, w) :=
            Finset.sum_congr rfl fun w hw => (hfw_sum_one w hw).symm
        _ = ∑ w ∈ I.fwSet x, ∑ u ∈ posMen x, x (u, w) :=
            Finset.sum_congr rfl fun w _ => hsum_posMen w
        _ = ∑ u ∈ posMen x, ∑ w ∈ I.fwSet x, x (u, w) := Finset.sum_comm
        _ ≤ ∑ u ∈ posMen x, ∑ w : B, x (u, w) :=
            Finset.sum_le_sum fun u _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun w _ _ => hx.2.1 u w)
    intro u hu
    by_contra hne1
    have hlt1 : ∑ w : B, x (u, w) < 1 := lt_of_le_of_ne (hx.2.2.1 u) hne1
    have hlt := Finset.sum_lt_sum (fun a _ => hx.2.2.1 a) ⟨u, hu, hlt1⟩
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hlt
    linarith
  exact ⟨hcard_one, hcard_eq, hrow_one⟩

/-- **Corollary (`main.tex:368-370`, partial-order generality)**: symmetric bijection between
`W ∩ V⁺` and `F_U(x)` with unit degree sums on `W ∩ V⁺`. -/
theorem bijection_posWomen_fuSet_and_sum_eq_one_po {x : A × B → ℝ}
    (hx : x ∈ I.fractionalSuperStable) :
    (∀ w ∈ posWomen x, (I.maxWomanNeighbors x w).card = 1) ∧
    (I.fuSet x).card = (posWomen x).card ∧
    (∀ w ∈ posWomen x, ∑ u : A, x (u, w) = 1) := by
  classical
  have hx' : (fun e => x (e.2, e.1)) ∈ I.swap.fractionalSuperStable :=
    I.isFractionalSuperStable_swap hx
  obtain ⟨h1, h2, h3⟩ := I.swap.bijection_posMen_fwSet_and_sum_eq_one_po hx'
  have hpos : posMen (fun e : B × A => x (e.2, e.1)) = posWomen x := by
    ext w; simp [mem_posMen, mem_posWomen]
  have hmax : ∀ w, I.swap.maxManNeighbors (fun e => x (e.2, e.1)) w = I.maxWomanNeighbors x w :=
    fun w => by
      ext u; unfold maxManNeighbors maxWomanNeighbors
      rw [Finset.mem_filter, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, swap]
  have hfu : I.swap.fwSet (fun e => x (e.2, e.1)) = I.fuSet x := by
    ext u; simp only [fwSet, fuSet, Finset.mem_filter, Finset.mem_univ, true_and, hpos, hmax]
  refine ⟨fun w hw => ?_, ?_, fun w hw => ?_⟩
  · rw [← hmax w]; exact h1 w (hpos.symm ▸ hw)
  · rw [← hfu, ← hpos]; exact h2
  · exact h3 w (hpos.symm ▸ hw)

private theorem unique_maximal_is_strict_top {α : Type*}
    (lt : α → α → Prop) [IsStrictOrder α lt] {S : Finset α} {a : α}
    (huniq : ∀ b ∈ S, (∀ c ∈ S, ¬ lt c b) → b = a) :
    ∀ b ∈ S, b ≠ a → lt a b := by
  classical
  -- Induct on the size of `{c ∈ S | lt c b}`.
  let better (x : α) : Finset α := S.filter fun c => lt c x
  suffices ∀ n b, b ∈ S → (better b).card = n → b ≠ a → lt a b by
    intro b hbS hne
    exact this (better b).card b hbS rfl hne
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro b hbS hcard hne
    have hnotmax : ¬ (∀ c ∈ S, ¬ lt c b) := fun hmax => hne (huniq b hbS hmax)
    push Not at hnotmax
    obtain ⟨c, hcS, hcb⟩ := hnotmax
    by_cases hca : c = a
    · exact hca ▸ hcb
    · have hsub : better c ⊂ better b := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun d hd => ?_, fun heq => ?_⟩
        · obtain ⟨hdS, hdc⟩ := Finset.mem_filter.1 hd
          exact Finset.mem_filter.2 ⟨hdS, _root_.trans hdc hcb⟩
        · have hc_in_b : c ∈ better b := Finset.mem_filter.2 ⟨hcS, hcb⟩
          rw [← heq] at hc_in_b
          exact irrefl c (Finset.mem_filter.1 hc_in_b).2
      have hlt_card : (better c).card < n := hcard ▸ Finset.card_lt_card hsub
      exact _root_.trans (ih (better c).card hlt_card c hcS rfl hca) hcb

/-- **Section 5.2 Theorem (Extreme Points, `main.tex:418-436`)**:
the extreme points of `I.fractionalSuperStable` are precisely the `{0, 1}` incidence vectors of
super-stable matchings of `I`. -/
theorem extremePoints_fractionalSuperStablePO :
    I.fractionalSuperStable.extremePoints ℝ = matchingVec '' {M : A ≃. B | I.IsSuperStable M} := by
  classical
  ext x
  constructor
  · intro ⟨hx, hext⟩
    obtain ⟨hcardM, hfw_card, hrow1⟩ := I.bijection_posMen_fwSet_and_sum_eq_one_po hx
    obtain ⟨hcardW, hfu_card, hcol1⟩ := I.bijection_posWomen_fuSet_and_sum_eq_one_po hx
    have hfw_sub : I.fwSet x ⊆ posWomen x := by
      intro w hw
      obtain ⟨u, -, hwu⟩ := (Finset.mem_filter.1 hw).2
      exact mem_posWomen.2 ⟨u, (Finset.mem_filter.1 hwu).2.1⟩
    have hfu_sub : I.fuSet x ⊆ posMen x := by
      intro u hu
      obtain ⟨w, -, huw⟩ := (Finset.mem_filter.1 hu).2
      exact mem_posMen.2 ⟨w, (Finset.mem_filter.1 huw).2.1⟩
    have hcard_le1 : (I.fwSet x).card ≤ (posWomen x).card := Finset.card_le_card hfw_sub
    have hcard_le2 : (I.fuSet x).card ≤ (posMen x).card := Finset.card_le_card hfu_sub
    have hfw_eq : I.fwSet x = posWomen x := Finset.eq_of_subset_of_card_le hfw_sub (by omega)
    have hfu_eq : I.fuSet x = posMen x := Finset.eq_of_subset_of_card_le hfu_sub (by omega)
    -- Construct the two perfect matchings `M` (man-best) and `N` (woman-best) on `(V⁺, E⁺)`.
    let fM : A → Option B := fun u =>
      if hu : u ∈ posMen x then some (I.maxManNeighbors_nonempty hu).choose else none
    have hfM_mem : ∀ u w, fM u = some w ↔ u ∈ posMen x ∧ w ∈ I.maxManNeighbors x u := by
      intro u w
      dsimp only [fM]
      constructor
      · intro h
        split_ifs at h with hu
        have hw := (I.maxManNeighbors_nonempty hu).choose_spec
        rw [← Option.some.inj h]
        exact ⟨hu, hw⟩
      · rintro ⟨hu, hw⟩
        simp only [dite_eq_left hu, Option.some.injEq]
        obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.1 (hcardM u hu)
        have h1 : (I.maxManNeighbors_nonempty hu).choose = w₀ := by
          simpa [hw₀_eq] using (I.maxManNeighbors_nonempty hu).choose_spec
        have h2 : w = w₀ := by simpa [hw₀_eq] using hw
        exact h1.trans h2.symm
    have hfM_inj : ∀ u₁ u₂ w, fM u₁ = some w → fM u₂ = some w → u₁ = u₂ := fun u₁ u₂ w h₁ h₂ =>
      I.eq_of_mem_maxManNeighbors hx ((hfM_mem u₁ w).1 h₁).2 ((hfM_mem u₂ w).1 h₂).2
    let M : A ≃. B := SMTIInstance.pequivOfInjOn fM hfM_inj
    have hM_iff : ∀ u w, M u = some w ↔ u ∈ posMen x ∧ w ∈ I.maxManNeighbors x u :=
      fun u w => (by rw [SMTIInstance.pequivOfInjOn_apply]; exact hfM_mem u w)
    have hM_symm : ∀ w ∈ posWomen x, ∃ u, M u = some w := by
      intro w hw
      rw [← hfw_eq] at hw
      obtain ⟨u, hu, hwu⟩ := (Finset.mem_filter.1 hw).2
      exact ⟨u, (hM_iff u w).2 ⟨hu, hwu⟩⟩
    -- Symmetrically define `N` via `I.swap`.
    have hmaxW_eq : ∀ w, I.swap.maxManNeighbors (fun e => x (e.2, e.1)) w =
        I.maxWomanNeighbors x w := fun w => by
      ext u; unfold maxManNeighbors maxWomanNeighbors
      rw [Finset.mem_filter, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, swap]
    have hmaxW_ne : ∀ w ∈ posWomen x, (I.maxWomanNeighbors x w).Nonempty := fun w hw => by
      rw [← hmaxW_eq w]
      exact I.swap.maxManNeighbors_nonempty (by simpa [mem_posMen, mem_posWomen] using hw)
    let gN : B → Option A := fun w =>
      if hw : w ∈ posWomen x then some (hmaxW_ne w hw).choose else none
    have hgN_mem : ∀ w u, gN w = some u ↔ w ∈ posWomen x ∧ u ∈ I.maxWomanNeighbors x w := by
      intro w u
      dsimp only [gN]
      constructor
      · intro h
        split_ifs at h with hw
        have hu := (hmaxW_ne w hw).choose_spec
        rw [← Option.some.inj h]
        exact ⟨hw, hu⟩
      · rintro ⟨hw, hu⟩
        simp only [dite_eq_left hw, Option.some.injEq]
        obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.1 (hcardW w hw)
        have h1 : (hmaxW_ne w hw).choose = u₀ := by
          simpa [hu₀_eq] using (hmaxW_ne w hw).choose_spec
        have h2 : u = u₀ := by simpa [hu₀_eq] using hu
        exact h1.trans h2.symm
    have hgN_inj : ∀ w₁ w₂ u, gN w₁ = some u → gN w₂ = some u → w₁ = w₂ := fun w₁ w₂ u h₁ h₂ =>
      I.swap.eq_of_mem_maxManNeighbors (I.isFractionalSuperStable_swap hx)
        (by rw [hmaxW_eq]; exact ((hgN_mem w₁ u).1 h₁).2)
        (by rw [hmaxW_eq]; exact ((hgN_mem w₂ u).1 h₂).2)
    let N : A ≃. B := (SMTIInstance.pequivOfInjOn gN hgN_inj).symm
    have hN_iff : ∀ u w, N u = some w ↔ w ∈ posWomen x ∧ u ∈ I.maxWomanNeighbors x w := by
      intro u w
      rw [← N.eq_some_iff]
      simp only [N, PEquiv.symm_symm, SMTIInstance.pequivOfInjOn_apply]
      exact hgN_mem w u
    have hN_man : ∀ u ∈ posMen x, ∃ w, N u = some w := by
      intro u hu
      rw [← hfu_eq] at hu
      obtain ⟨w, hw, huw⟩ := (Finset.mem_filter.1 hu).2
      exact ⟨w, (hN_iff u w).2 ⟨hw, huw⟩⟩
    -- Key strict-extremum properties of `M` and `N`:
    have hM_top : ∀ u w, M u = some w → ∀ i : B, 0 < x (u, i) → i ≠ w → I.manLt u w i := by
      intro u w hMu i hipos hine
      obtain ⟨hu, hwu⟩ := (hM_iff u w).1 hMu
      have : IsStrictOrder B (I.manLt u) := I.manLt_strict u
      let S : Finset B := Finset.univ.filter fun b => 0 < x (u, b)
      have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i, hipos⟩
      refine unique_maximal_is_strict_top (I.manLt u) ?_ i hiS hine
      intro b hbS hbmax
      have hbu : b ∈ I.maxManNeighbors x u := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ b, (Finset.mem_filter.1 hbS).2, fun c hcb => ?_⟩
        by_contra hcpos
        push Not at hcpos
        exact hbmax c (Finset.mem_filter.2 ⟨Finset.mem_univ c, hcpos⟩) hcb
      obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.1 (hcardM u hu)
      have h1 : b = w₀ := by simpa [hw₀] using hbu
      have h2 : w = w₀ := by simpa [hw₀] using hwu
      exact h1.trans h2.symm
    have hM_bot : ∀ u w, M u = some w → ∀ j : A, 0 < x (j, w) → j ≠ u → I.womanLt w j u := by
      intro u w hMu j hjpos hjne
      exact (I.unique_minimal_and_sum_eq_one_po hx ((hM_iff u w).1 hMu).2).1 j hjpos hjne
    have hN_top : ∀ u w, N u = some w → ∀ j : A, 0 < x (j, w) → j ≠ u → I.womanLt w u j := by
      intro u w hNu j hjpos hjne
      obtain ⟨hw, huw⟩ := (hN_iff u w).1 hNu
      have : IsStrictOrder A (I.womanLt w) := I.womanLt_strict w
      let S : Finset A := Finset.univ.filter fun a => 0 < x (a, w)
      have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ j, hjpos⟩
      refine unique_maximal_is_strict_top (I.womanLt w) ?_ j hjS hjne
      intro a haS hamax
      have haw : a ∈ I.maxWomanNeighbors x w := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ a, (Finset.mem_filter.1 haS).2, fun c hca => ?_⟩
        by_contra hcpos
        push Not at hcpos
        exact hamax c (Finset.mem_filter.2 ⟨Finset.mem_univ c, hcpos⟩) hca
      obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.1 (hcardW w hw)
      have h1 : a = u₀ := by simpa [hu₀] using haw
      have h2 : u = u₀ := by simpa [hu₀] using huw
      exact h1.trans h2.symm
    have hN_bot : ∀ u w, N u = some w → ∀ i : B, 0 < x (u, i) → i ≠ w → I.manLt u i w := by
      intro u w hNu i hipos hine
      exact (I.swap.unique_minimal_and_sum_eq_one_po (I.isFractionalSuperStable_swap hx)
        (by rw [hmaxW_eq]; exact ((hN_iff u w).1 hNu).2)).1 i hipos hine
    -- Perturbation: show `M = N` via `x ± ε (χ^M - χ^N) ∈ I.fractionalSuperStable`.
    let slack (u : A) (w : B) : ℝ :=
      (∑ i ∈ Finset.univ.filter fun i => I.manLt u i w, x (u, i)) +
      (∑ j ∈ Finset.univ.filter fun j => I.womanLt w j u, x (j, w)) + x (u, w) - 1
    have hex_pos_min : ∀ (S : Finset (A × B)) (f : A × B → ℝ), (∀ e ∈ S, 0 < f e) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ e ∈ S, δ ≤ f e := fun S f hf => by
      by_cases h : S.Nonempty
      · refine ⟨(S.image f).min' (h.image f), ?_, fun e he =>
          Finset.min'_le _ _ (Finset.mem_image.2 ⟨e, he, rfl⟩)⟩
        obtain ⟨e, he, heq⟩ := Finset.mem_image.1 (Finset.min'_mem _ (h.image f))
        exact heq ▸ hf e he
      · exact ⟨1, by norm_num, fun e he => False.elim (h ⟨e, he⟩)⟩
    obtain ⟨ε₁, hε₁_pos, hε₁_le⟩ := hex_pos_min (Finset.univ.filter fun e => 0 < x e) x
      (fun _ he => (Finset.mem_filter.1 he).2)
    obtain ⟨δ₂, hδ₂_pos, hδ₂_le⟩ := hex_pos_min
      (Finset.univ.filter fun e => I.adj e.1 e.2 ∧ 0 < slack e.1 e.2)
      (fun e => slack e.1 e.2) (fun _ he => (Finset.mem_filter.1 he).2.2)
    let ε : ℝ := min ε₁ (δ₂ / 2)
    have hε_pos : 0 < ε := lt_min hε₁_pos (by linarith)
    have hε_le_pos : ∀ u w, 0 < x (u, w) → ε ≤ x (u, w) := fun u w hpos =>
      (min_le_left _ _).trans (hε₁_le (u, w) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos⟩))
    have hε_le_slack : ∀ u w, I.adj u w → 0 < slack u w → 2 * ε ≤ slack u w := fun u w ha hp => by
      have := hδ₂_le (u, w) (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha, hp⟩)
      have := min_le_right ε₁ (δ₂ / 2)
      linarith
    -- Show `x + s • (χ^M - χ^N) ∈ I.fractionalSuperStable` for `|s| ≤ ε`.
    have hpert : ∀ s : ℝ, |s| ≤ ε →
        (fun e => x e + s * (matchingVec M e - matchingVec N e)) ∈ I.fractionalSuperStable := by
      intro s hs
      have hs_le : s ≤ ε := le_trans (le_abs_self s) hs
      have hns_le : -s ≤ ε := le_trans (neg_le_abs s) hs
      have hM_pos : ∀ u w, M u = some w → 0 < x (u, w) := fun u w h =>
        (Finset.mem_filter.1 ((hM_iff u w).1 h).2).2.1
      have hN_pos : ∀ u w, N u = some w → 0 < x (u, w) := fun u w h =>
        (Finset.mem_filter.1 ((hN_iff u w).1 h).2).2.1
      refine ⟨fun u w hna => ?_, fun u w => ?_, fun u => ?_, fun w => ?_, fun u w hadj => ?_⟩
      · have hx0 : x (u, w) = 0 := hx.1 u w hna
        have hM0 : matchingVec M (u, w) = 0 := by
          unfold matchingVec; rw [ite_eq_right fun h => by linarith [hM_pos u w h]]
        have hN0 : matchingVec N (u, w) = 0 := by
          unfold matchingVec; rw [ite_eq_right fun h => by linarith [hN_pos u w h]]
        simp [hx0, hM0, hN0]
      · by_cases hpos : 0 < x (u, w)
        · have hle := hε_le_pos u w hpos
          have hdiff_le : |matchingVec M (u, w) - matchingVec N (u, w)| ≤ 1 := by
            unfold matchingVec; split_ifs <;> norm_num
          have hmul : -(s * (matchingVec M (u, w) - matchingVec N (u, w))) ≤ ε := by
            calc -(s * (matchingVec M (u, w) - matchingVec N (u, w)))
                ≤ |s * (matchingVec M (u, w) - matchingVec N (u, w))| := neg_le_abs _
              _ = |s| * |matchingVec M (u, w) - matchingVec N (u, w)| := abs_mul _ _
              _ ≤ ε * 1 := mul_le_mul hs hdiff_le (abs_nonneg _) hε_pos.le
              _ = ε := mul_one _
          linarith
        · have hx0 : x (u, w) = 0 := le_antisymm (le_of_not_gt hpos) (hx.2.1 u w)
          have hM0 : matchingVec M (u, w) = 0 := by
            unfold matchingVec; rw [ite_eq_right fun h => by linarith [hM_pos u w h]]
          have hN0 : matchingVec N (u, w) = 0 := by
            unfold matchingVec; rw [ite_eq_right fun h => by linarith [hN_pos u w h]]
          simp [hx0, hM0, hN0]
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
        by_cases hu : u ∈ posMen x
        · obtain ⟨wM, hwM⟩ : ∃ w, M u = some w :=
            ⟨_, (hM_iff u _).2 ⟨hu, (I.maxManNeighbors_nonempty hu).choose_spec⟩⟩
          obtain ⟨wN, hwN⟩ := hN_man u hu
          have hsM : ∑ w : B, matchingVec M (u, w) = 1 := by
            simpa [hwM] using sum_filter_matchingVec_u M u (fun _ => True)
          have hsN : ∑ w : B, matchingVec N (u, w) = 1 := by
            simpa [hwN] using sum_filter_matchingVec_u N u (fun _ => True)
          rw [hsM, hsN, sub_self, mul_zero, add_zero]
          exact hx.2.2.1 u
        · have hsM : ∑ w : B, matchingVec M (u, w) = 0 := Finset.sum_eq_zero fun w _ => by
            unfold matchingVec; rw [ite_eq_right fun h => hu ((hM_iff u w).1 h).1]
          have hsN : ∑ w : B, matchingVec N (u, w) = 0 := Finset.sum_eq_zero fun w _ => by
            unfold matchingVec; rw [ite_eq_right fun h => hu (mem_posMen.2 ⟨w, hN_pos u w h⟩)]
          rw [hsM, hsN, sub_self, mul_zero, add_zero]
          exact hx.2.2.1 u
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
        by_cases hw : w ∈ posWomen x
        · obtain ⟨uM, huM⟩ := hM_symm w hw
          obtain ⟨uN, huN⟩ : ∃ u, N u = some w :=
            ⟨_, (hN_iff _ w).2 ⟨hw, (hmaxW_ne w hw).choose_spec⟩⟩
          have hsM : ∑ u : A, matchingVec M (u, w) = 1 := by
            simpa [M.eq_some_iff.2 huM] using sum_filter_matchingVec_w M w (fun _ => True)
          have hsN : ∑ u : A, matchingVec N (u, w) = 1 := by
            simpa [N.eq_some_iff.2 huN] using sum_filter_matchingVec_w N w (fun _ => True)
          rw [hsM, hsN, sub_self, mul_zero, add_zero]
          exact hx.2.2.2.1 w
        · have hsM : ∑ u : A, matchingVec M (u, w) = 0 := Finset.sum_eq_zero fun u _ => by
            unfold matchingVec; rw [ite_eq_right fun h => hw (mem_posWomen.2 ⟨u, hM_pos u w h⟩)]
          have hsN : ∑ u : A, matchingVec N (u, w) = 0 := Finset.sum_eq_zero fun u _ => by
            unfold matchingVec; rw [ite_eq_right fun h => hw ((hN_iff u w).1 h).1]
          rw [hsM, hsN, sub_self, mul_zero, add_zero]
          exact hx.2.2.2.1 w
      · -- Stability inequality (1b) at `(u, w)`.
        let cM : ℝ := (∑ i ∈ Finset.univ.filter fun i => I.manLt u i w, matchingVec M (u, i)) +
          (∑ j ∈ Finset.univ.filter fun j => I.womanLt w j u, matchingVec M (j, w)) +
          matchingVec M (u, w)
        let cN : ℝ := (∑ i ∈ Finset.univ.filter fun i => I.manLt u i w, matchingVec N (u, i)) +
          (∑ j ∈ Finset.univ.filter fun j => I.womanLt w j u, matchingVec N (j, w)) +
          matchingVec N (u, w)
        have hrew :
            (∑ i ∈ Finset.univ.filter fun i => I.manLt u i w,
              (x (u, i) + s * (matchingVec M (u, i) - matchingVec N (u, i)))) +
            (∑ j ∈ Finset.univ.filter fun j => I.womanLt w j u,
              (x (j, w) + s * (matchingVec M (j, w) - matchingVec N (j, w)))) +
            (x (u, w) + s * (matchingVec M (u, w) - matchingVec N (u, w))) =
            1 + slack u w + s * (cM - cN) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, slack,
            cM, cN]
          ring
        rw [hrew]
        have hslack_nn : 0 ≤ slack u w := sub_nonneg.2 (hx.2.2.2.2 u w hadj)
        by_cases hpos_sl : 0 < slack u w
        · -- Non-tight edge: `|cM - cN| ≤ 2` and `2 * ε ≤ slack u w`.
          have hcM_bound : 0 ≤ cM ∧ cM ≤ 2 := stabExpr_bounds I M u w
          have hcN_bound : 0 ≤ cN ∧ cN ≤ 2 := stabExpr_bounds I N u w
          have hdiff : |cM - cN| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
          have hbound : -(s * (cM - cN)) ≤ 2 * ε := by
            calc -(s * (cM - cN)) ≤ |s * (cM - cN)| := neg_le_abs _
              _ = |s| * |cM - cN| := abs_mul _ _
              _ ≤ ε * 2 := mul_le_mul hs hdiff (abs_nonneg _) hε_pos.le
              _ = 2 * ε := mul_comm _ _
          linarith [hε_le_slack u w hadj hpos_sl]
        · -- Tight edge (`slack u w = 0`): prove `cM = 1` and `cN = 1`!
          have hslack0 : slack u w = 0 := le_antisymm (le_of_not_gt hpos_sl) hslack_nn
          have hsum_A_B :
              (∑ i ∈ Finset.univ.filter fun i => I.manLt u i w, x (u, i)) +
              (∑ j ∈ Finset.univ.filter fun j => I.womanLt w j u, x (j, w)) + x (u, w) = 1 := by
            unfold slack at hslack0; linarith
          have hcM_eq_cN : cM = cN := by
            by_cases hpos_e : 0 < x (u, w)
            · -- `(u, w) ∈ E⁺`.
              have hu_pos : u ∈ posMen x := mem_posMen.2 ⟨w, hpos_e⟩
              have hw_pos : w ∈ posWomen x := mem_posWomen.2 ⟨u, hpos_e⟩
              obtain ⟨wM, hwM⟩ : ∃ b, M u = some b :=
                ⟨_, (hM_iff u _).2 ⟨hu_pos, (I.maxManNeighbors_nonempty hu_pos).choose_spec⟩⟩
              obtain ⟨wN, hwN⟩ := hN_man u hu_pos
              obtain ⟨uM, huM⟩ := hM_symm w hw_pos
              obtain ⟨uN, huN⟩ : ∃ a, N a = some w :=
                ⟨_, (hN_iff _ w).2 ⟨hw_pos, (hmaxW_ne w hw_pos).choose_spec⟩⟩
              have hMw : M.symm w = some uM := M.eq_some_iff.2 huM
              have hNw : N.symm w = some uN := N.eq_some_iff.2 huN
              dsimp only [cM, cN]
              rw [sum_filter_matchingVec_u, sum_filter_matchingVec_w, sum_filter_matchingVec_u,
                sum_filter_matchingVec_w, hwM, hMw, hwN, hNw]
              simp only [matchingVec, hwM, hwN, Option.some.injEq]
              have h1M : wM ≠ w → I.manLt u wM w := fun hne => hM_top u wM hwM w hpos_e hne.symm
              have h2M : ¬ I.womanLt w uM u := fun hlt => by
                have hne : u ≠ uM := fun h => (I.womanLt_strict w).irrefl u (h ▸ hlt)
                exact (I.womanLt_strict w).irrefl u
                  ((I.womanLt_strict w).trans _ _ _ (hM_bot uM w huM u hpos_e hne) hlt)
              have h1N : ¬ I.manLt u wN w := fun hlt => by
                have hne : w ≠ wN := fun h => (I.manLt_strict u).irrefl w (h ▸ hlt)
                exact (I.manLt_strict u).irrefl w
                  ((I.manLt_strict u).trans _ _ _ (hN_bot u wN hwN w hpos_e hne) hlt)
              have h2N : uN ≠ u → I.womanLt w uN u := fun hne => hN_top uN w huN u hpos_e hne.symm
              have hMu_eq : wM = w ↔ uM = u := by
                constructor
                · intro h; subst h; exact M.inj huM hwM
                · intro h; subst h; exact Option.some.inj (hwM.symm.trans huM)
              have hNu_eq : wN = w ↔ uN = u := by
                constructor
                · intro h; subst h; exact N.inj huN hwN
                · intro h; subst h; exact Option.some.inj (hwN.symm.trans huN)
              by_cases hMw_eq : wM = w <;> by_cases hNw_eq : wN = w
              · have huM_eq : uM = u := hMu_eq.1 hMw_eq
                have huN_eq : uN = u := hNu_eq.1 hNw_eq
                simp [hMw_eq, hNw_eq, huM_eq, huN_eq, (I.manLt_strict u).irrefl,
                  (I.womanLt_strict w).irrefl]
              · have huN_ne : uN ≠ u := fun h => hNw_eq (hNu_eq.2 h)
                simp [hMw_eq, hNw_eq, h2M, h1N, h2N huN_ne, (I.manLt_strict u).irrefl]
              · have huN_eq : uN = u := hNu_eq.1 hNw_eq
                simp [hMw_eq, hNw_eq, h1M hMw_eq, h2M, huN_eq, (I.manLt_strict u).irrefl,
                  (I.womanLt_strict w).irrefl]
              · have huN_ne : uN ≠ u := fun h => hNw_eq (hNu_eq.2 h)
                simp [hMw_eq, hNw_eq, h1M hMw_eq, h2M, h1N, h2N huN_ne]
            · -- `(u, w) ∉ E⁺`: so `x(u, w) = 0`, `A_u + B_w = 1`.
              have hx0 : x (u, w) = 0 := le_antisymm (le_of_not_gt hpos_e) (hx.2.1 u w)
              have hM0 : matchingVec M (u, w) = 0 := by
                unfold matchingVec; rw [ite_eq_right fun h => by linarith [hM_pos u w h]]
              have hN0 : matchingVec N (u, w) = 0 := by
                unfold matchingVec; rw [ite_eq_right fun h => by linarith [hN_pos u w h]]
              set Au := ∑ i ∈ Finset.univ.filter fun i => I.manLt u i w, x (u, i)
              set Bw := ∑ j ∈ Finset.univ.filter fun j => I.womanLt w j u, x (j, w)
              have hAB : Au + Bw = 1 := by linarith
              have hAu_nn : 0 ≤ Au := Finset.sum_nonneg fun i _ => hx.2.1 u i
              have hBw_nn : 0 ≤ Bw := Finset.sum_nonneg fun j _ => hx.2.1 j w
              have hAu_le : Au ≤ 1 :=
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  fun i _ _ => hx.2.1 u i).trans (hx.2.2.1 u)
              have hBw_le : Bw ≤ 1 :=
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  fun j _ _ => hx.2.1 j w).trans (hx.2.2.2.1 w)
              -- Evaluate `M` and `N` contributions on `u` and `w` via `Au` and `Bw`.
              dsimp only [cM, cN]
              rw [sum_filter_matchingVec_u, sum_filter_matchingVec_w, sum_filter_matchingVec_u,
                sum_filter_matchingVec_w, hM0, hN0]
              by_cases hAu0 : Au = 0
              · have hBw1 : Bw = 1 := by linarith
                have hno_u : ∀ i, 0 < x (u, i) → ¬ I.manLt u i w := fun i hipos hilt => by
                  have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hx.2.1 u k).1 hAu0 i
                    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hilt⟩)
                  linarith
                have hall_w : ∀ j, 0 < x (j, w) → I.womanLt w j u := fun j hjpos => by
                  by_contra hnot
                  have hsplit : ∑ k : A, x (k, w) = Bw +
                      ∑ k ∈ Finset.univ \ Finset.univ.filter (fun k => I.womanLt w k u),
                        x (k, w) := by
                    rw [← Finset.sum_union Finset.disjoint_sdiff,
                      Finset.union_sdiff_of_subset (Finset.subset_univ _)]
                  have hrem0 : ∑ k ∈ Finset.univ \ Finset.univ.filter (fun k => I.womanLt w k u),
                      x (k, w) = 0 := by
                    have hnn' : 0 ≤ ∑ k ∈ Finset.univ \
                        Finset.univ.filter (fun k => I.womanLt w k u), x (k, w) :=
                      Finset.sum_nonneg fun k _ => hx.2.1 k w
                    linarith [hx.2.2.2.1 w]
                  have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hx.2.1 k w).1 hrem0 j
                    (Finset.mem_sdiff.2 ⟨Finset.mem_univ j,
                      fun h => hnot (Finset.mem_filter.1 h).2⟩)
                  linarith
                have hw_pos : w ∈ posWomen x := by
                  have hne_sum :
                      ∃ j ∈ Finset.univ.filter (fun j => I.womanLt w j u), 0 < x (j, w) := by
                    by_contra hno
                    push Not at hno
                    have : Bw = 0 := Finset.sum_eq_zero fun j hj =>
                      le_antisymm (hno j hj) (hx.2.1 j w)
                    linarith
                  obtain ⟨j, -, hjpos⟩ := hne_sum
                  exact mem_posWomen.2 ⟨j, hjpos⟩
                obtain ⟨uM, huM⟩ := hM_symm w hw_pos
                obtain ⟨uN, huN⟩ : ∃ a, N a = some w :=
                  ⟨_, (hN_iff _ w).2 ⟨hw_pos, (hmaxW_ne w hw_pos).choose_spec⟩⟩
                have hM_u0 : (match M u with
                    | some w₀ => if I.manLt u w₀ w then (1 : ℝ) else 0 | none => 0) = 0 := by
                  cases hMu : M u with
                  | none => rfl
                  | some w₀ => dsimp only; rw [ite_eq_right (hno_u w₀ (hM_pos u w₀ hMu))]
                have hN_u0 : (match N u with
                    | some w₀ => if I.manLt u w₀ w then (1 : ℝ) else 0 | none => 0) = 0 := by
                  cases hNu : N u with
                  | none => rfl
                  | some w₀ => dsimp only; rw [ite_eq_right (hno_u w₀ (hN_pos u w₀ hNu))]
                rw [hM_u0, hN_u0, M.eq_some_iff.2 huM, N.eq_some_iff.2 huN]
                dsimp only
                rw [ite_eq_left (hall_w uM (hM_pos uM w huM)),
                  ite_eq_left (hall_w uN (hN_pos uN w huN))]
              · by_cases hBw0 : Bw = 0
                · have hAu1 : Au = 1 := by linarith
                  have hno_w : ∀ j, 0 < x (j, w) → ¬ I.womanLt w j u := fun j hjpos hjlt => by
                    have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hx.2.1 k w).1 hBw0 j
                      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hjlt⟩)
                    linarith
                  have hall_u : ∀ i, 0 < x (u, i) → I.manLt u i w := fun i hipos => by
                    by_contra hnot
                    have hsplit : ∑ k : B, x (u, k) = Au +
                        ∑ k ∈ Finset.univ \ Finset.univ.filter (fun k => I.manLt u k w),
                          x (u, k) := by
                      rw [← Finset.sum_union Finset.disjoint_sdiff,
                        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
                    have hrem0 : ∑ k ∈ Finset.univ \ Finset.univ.filter (fun k => I.manLt u k w),
                        x (u, k) = 0 := by
                      have hnn' : 0 ≤ ∑ k ∈ Finset.univ \
                          Finset.univ.filter (fun k => I.manLt u k w), x (u, k) :=
                        Finset.sum_nonneg fun k _ => hx.2.1 u k
                      linarith [hx.2.2.1 u]
                    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hx.2.1 u k).1 hrem0 i
                      (Finset.mem_sdiff.2
                        ⟨Finset.mem_univ i, fun h => hnot (Finset.mem_filter.1 h).2⟩)
                    linarith
                  have hu_pos : u ∈ posMen x := by
                    have hne_sum :
                        ∃ i ∈ Finset.univ.filter (fun i => I.manLt u i w), 0 < x (u, i) := by
                      by_contra hno
                      push Not at hno
                      have : Au = 0 := Finset.sum_eq_zero fun i hi =>
                        le_antisymm (hno i hi) (hx.2.1 u i)
                      linarith
                    obtain ⟨i, -, hipos⟩ := hne_sum
                    exact mem_posMen.2 ⟨i, hipos⟩
                  obtain ⟨wM, hwM⟩ : ∃ b, M u = some b :=
                    ⟨_, (hM_iff u _).2 ⟨hu_pos, (I.maxManNeighbors_nonempty hu_pos).choose_spec⟩⟩
                  obtain ⟨wN, hwN⟩ := hN_man u hu_pos
                  have hM_w0 : (match M.symm w with
                      | some u₀ => if I.womanLt w u₀ u then (1 : ℝ) else 0 | none => 0) = 0 := by
                    cases hMw : M.symm w with
                    | none => rfl
                    | some u₀ =>
                      dsimp only; rw [ite_eq_right (hno_w u₀ (hM_pos u₀ w (M.eq_some_iff.1 hMw)))]
                  have hN_w0 : (match N.symm w with
                      | some u₀ => if I.womanLt w u₀ u then (1 : ℝ) else 0 | none => 0) = 0 := by
                    cases hNw : N.symm w with
                    | none => rfl
                    | some u₀ =>
                      dsimp only; rw [ite_eq_right (hno_w u₀ (hN_pos u₀ w (N.eq_some_iff.1 hNw)))]
                  rw [hM_w0, hN_w0, hwM, hwN]
                  dsimp only
                  rw [ite_eq_left (hall_u wM (hM_pos u wM hwM)),
                    ite_eq_left (hall_u wN (hN_pos u wN hwN))]
                · -- Case 3: `0 < Au < 1` and `0 < Bw < 1`.
                  have hAu_pos : 0 < Au := lt_of_le_of_ne hAu_nn (Ne.symm hAu0)
                  have hBw_pos : 0 < Bw := lt_of_le_of_ne hBw_nn (Ne.symm hBw0)
                  have hAu_lt1 : Au < 1 := by linarith
                  have hBw_lt1 : Bw < 1 := by linarith
                  obtain ⟨i₀, hi₀, hi₀_pos⟩ : ∃ i, I.manLt u i w ∧ 0 < x (u, i) := by
                    by_contra hno; push Not at hno
                    have : Au = 0 := Finset.sum_eq_zero fun i hi =>
                      le_antisymm (hno i (Finset.mem_filter.1 hi).2) (hx.2.1 u i)
                    linarith
                  have hu_pos : u ∈ posMen x := mem_posMen.2 ⟨i₀, hi₀_pos⟩
                  obtain ⟨i₁, hi₁_not, hi₁_pos⟩ : ∃ i, ¬ I.manLt u i w ∧ 0 < x (u, i) := by
                    by_contra hno; push Not at hno
                    have hsplit : ∑ k : B, x (u, k) = Au +
                        ∑ k ∈ Finset.univ \ Finset.univ.filter (fun k => I.manLt u k w),
                          x (u, k) := by
                      rw [← Finset.sum_union Finset.disjoint_sdiff,
                        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
                    have hrem0 : ∑ k ∈ Finset.univ \ Finset.univ.filter (fun k => I.manLt u k w),
                        x (u, k) = 0 := Finset.sum_eq_zero fun k hk =>
                      le_antisymm (hno k fun h => (Finset.mem_sdiff.1 hk).2
                        (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) (hx.2.1 u k)
                    linarith [hrow1 u hu_pos]
                  obtain ⟨j₀, hj₀, hj₀_pos⟩ : ∃ j, I.womanLt w j u ∧ 0 < x (j, w) := by
                    by_contra hno; push Not at hno
                    have : Bw = 0 := Finset.sum_eq_zero fun j hj =>
                      le_antisymm (hno j (Finset.mem_filter.1 hj).2) (hx.2.1 j w)
                    linarith
                  have hw_pos : w ∈ posWomen x := mem_posWomen.2 ⟨j₀, hj₀_pos⟩
                  obtain ⟨j₁, hj₁_not, hj₁_pos⟩ : ∃ j, ¬ I.womanLt w j u ∧ 0 < x (j, w) := by
                    by_contra hno; push Not at hno
                    have hsplit : ∑ k : A, x (k, w) = Bw +
                        ∑ k ∈ Finset.univ \ Finset.univ.filter (fun k => I.womanLt w k u),
                          x (k, w) := by
                      rw [← Finset.sum_union Finset.disjoint_sdiff,
                        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
                    have hrem0 : ∑ k ∈ Finset.univ \ Finset.univ.filter (fun k => I.womanLt w k u),
                        x (k, w) = 0 := Finset.sum_eq_zero fun k hk =>
                      le_antisymm (hno k fun h => (Finset.mem_sdiff.1 hk).2
                        (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) (hx.2.1 k w)
                    linarith [hcol1 w hw_pos]
                  obtain ⟨wM, hwM⟩ : ∃ b, M u = some b :=
                    ⟨_, (hM_iff u _).2 ⟨hu_pos, (I.maxManNeighbors_nonempty hu_pos).choose_spec⟩⟩
                  obtain ⟨wN, hwN⟩ := hN_man u hu_pos
                  obtain ⟨uM, huM⟩ := hM_symm w hw_pos
                  obtain ⟨uN, huN⟩ : ∃ a, N a = some w :=
                    ⟨_, (hN_iff _ w).2 ⟨hw_pos, (hmaxW_ne w hw_pos).choose_spec⟩⟩
                  have hwM_gt : I.manLt u wM w := by
                    by_cases h : i₀ = wM
                    · exact h ▸ hi₀
                    · exact (I.manLt_strict u).trans _ _ _ (hM_top u wM hwM i₀ hi₀_pos h) hi₀
                  have hwN_ng : ¬ I.manLt u wN w := fun hlt => by
                    by_cases h : i₁ = wN
                    · exact hi₁_not (h ▸ hlt)
                    · exact hi₁_not
                        ((I.manLt_strict u).trans _ _ _ (hN_bot u wN hwN i₁ hi₁_pos h) hlt)
                  have huN_gt : I.womanLt w uN u := by
                    by_cases h : j₀ = uN
                    · exact h ▸ hj₀
                    · exact (I.womanLt_strict w).trans _ _ _ (hN_top uN w huN j₀ hj₀_pos h) hj₀
                  have huM_ng : ¬ I.womanLt w uM u := fun hlt => by
                    by_cases h : j₁ = uM
                    · exact hj₁_not (h ▸ hlt)
                    · exact hj₁_not
                        ((I.womanLt_strict w).trans _ _ _ (hM_bot uM w huM j₁ hj₁_pos h) hlt)
                  rw [hwM, hwN, M.eq_some_iff.2 huM, N.eq_some_iff.2 huN]
                  dsimp only
                  rw [ite_eq_left hwM_gt, ite_eq_right huM_ng, ite_eq_right hwN_ng,
                    ite_eq_left huN_gt]
                  ring
          rw [hslack0, hcM_eq_cN, sub_self, mul_zero, add_zero, add_zero]
    -- Apply extremality of `x` to `x + ε (χ^M - χ^N)` and `x - ε (χ^M - χ^N)`.
    let x₁ : A × B → ℝ := fun e => x e + ε * (matchingVec M e - matchingVec N e)
    let x₂ : A × B → ℝ := fun e => x e + (-ε) * (matchingVec M e - matchingVec N e)
    have hx₁ : x₁ ∈ I.fractionalSuperStable := hpert ε (by rw [abs_of_pos hε_pos])
    have hx₂ : x₂ ∈ I.fractionalSuperStable := hpert (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
    have hmid : x ∈ openSegment ℝ x₁ x₂ := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext e
      simp only [x₁, x₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hx₁_eq : x₁ = x := hext hx₁ hx₂ hmid
    have hMN_vec : matchingVec M = matchingVec N := by
      ext e
      have h := congrFun hx₁_eq e
      dsimp only [x₁] at h
      have hmul : ε * (matchingVec M e - matchingVec N e) = 0 := by linarith
      rcases mul_eq_zero.1 hmul with hε0 | hdiff0
      · linarith
      · linarith
    have hMN : M = N := matchingVec_injective hMN_vec
    -- Deduce `x = matchingVec M`.
    have hx_eq_M : x = matchingVec M := by
      ext ⟨u, w⟩
      by_cases hMu : M u = some w
      · simp only [matchingVec, hMu, ↓reduceIte]
        have hu_pos : u ∈ posMen x := ((hM_iff u w).1 hMu).1
        have hzero_other : ∀ i : B, i ≠ w → x (u, i) = 0 := fun i hine => by
          by_contra hne0
          have hipos : 0 < x (u, i) := lt_of_le_of_ne (hx.2.1 u i) (Ne.symm hne0)
          have h1 : I.manLt u w i := hM_top u w hMu i hipos hine
          have h2 : I.manLt u i w := hN_bot u w (hMN ▸ hMu) i hipos hine
          exact (I.manLt_strict u).irrefl w ((I.manLt_strict u).trans _ _ _ h1 h2)
        have hsum := hrow1 u hu_pos
        rw [Finset.sum_eq_single w (fun i _ hne => hzero_other i hne)
          (fun h => False.elim (h (Finset.mem_univ w)))] at hsum
        exact hsum
      · simp only [matchingVec, hMu, ↓reduceIte]
        by_contra hne0
        have hpos : 0 < x (u, w) := lt_of_le_of_ne (hx.2.1 u w) (Ne.symm hne0)
        have hu_pos : u ∈ posMen x := mem_posMen.2 ⟨w, hpos⟩
        obtain ⟨w₀, hw₀⟩ : ∃ b, M u = some b :=
          ⟨_, (hM_iff u _).2 ⟨hu_pos, (I.maxManNeighbors_nonempty hu_pos).choose_spec⟩⟩
        have hne_w : w ≠ w₀ := fun h => hMu (h ▸ hw₀)
        have h1 : I.manLt u w₀ w := hM_top u w₀ hw₀ w hpos hne_w
        have h2 : I.manLt u w w₀ := hN_bot u w₀ (hMN ▸ hw₀) w hpos hne_w
        exact (I.manLt_strict u).irrefl w₀ ((I.manLt_strict u).trans _ _ _ h1 h2)
    refine ⟨M, (I.matchingVec_mem_fractionalSuperStable_iff M).1 (hx_eq_M ▸ hx), hx_eq_M.symm⟩
  · rintro ⟨M, hM, rfl⟩
    refine ⟨(I.matchingVec_mem_fractionalSuperStable_iff M).2 hM, ?_⟩
    rintro x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hseg⟩
    ext ⟨u, w⟩
    have hval := congrFun hseg (u, w)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, matchingVec] at hval ⊢
    split_ifs at hval ⊢ <;> nlinarith [hx₁.2.1 u w, hx₂.2.1 u w,
      I.entry_le_one_of_mem_fractionalSuperStable hx₁ u w,
      I.entry_le_one_of_mem_fractionalSuperStable hx₂ u w]

/-- **Section 5.2 Theorem (Integrality, `main.tex:418-436`)**:
for any bipartite graph with partial-order preference lists, the linear system (1a)–(1c)
equals the convex hull of the `{0, 1}` incidence vectors of super-stable matchings. -/
theorem fractionalSuperStablePO_eq_convexHull :
    I.fractionalSuperStable =
      convexHull ℝ (matchingVec '' {M : A ≃. B | I.IsSuperStable M}) := by
  have hfin_pequiv : Finite (A ≃. B) :=
    Finite.of_injective (fun M : A ≃. B => (M : A → Option B))
      (fun _ _ h => PEquiv.ext fun a => congrFun h a)
  have hfin : (matchingVec '' {M : A ≃. B | I.IsSuperStable M}).Finite :=
    (Set.toFinite _).image matchingVec
  have hcl : IsClosed (convexHull ℝ (matchingVec '' {M : A ≃. B | I.IsSuperStable M})) :=
    (hfin.isCompact_convexHull ℝ).isClosed
  have hkm := closure_convexHull_extremePoints I.isCompact_fractionalSuperStable
    I.convex_fractionalSuperStable
  rw [I.extremePoints_fractionalSuperStablePO, hcl.closure_eq] at hkm
  exact hkm.symm

end SMPOInstance

/-! ### Section 5: Super-Stable Matching Polytope with Ties and Self-Duality -/

namespace SMTIInstance

variable {A B : Type*} [Fintype A] [Fintype B] (I : SMTIInstance A B)

/-- Linear system (1a)–(1c) for fractional super-stable matchings with ties (`main.tex:330-335`). -/
@[expose] def IsFractionalSuperStable (x : A × B → ℝ) : Prop :=
  I.toSMPO.IsFractionalSuperStable x

/-- The fractional super-stable matching polytope `FSUSM(G)` (`main.tex:326-337`). -/
@[expose] def fractionalSuperStable : Set (A × B → ℝ) :=
  I.toSMPO.fractionalSuperStable

/-- **Lemma (`lem:susm-equal`, `main.tex:343-345`)**: for each `x ∈ FSUSM(G)`, vertex `u`, and
maximal positive neighbor `v ∈ N*(u)`, `u` is the unique minimal element of `{j : x(j, v) > 0}`
and `∑ j, x(j, v) = 1`. -/
theorem unique_minimal_and_sum_eq_one {x : A × B → ℝ} (hx : x ∈ I.fractionalSuperStable)
    {u : A} {v : B} (hv : v ∈ I.toSMPO.maxManNeighbors x u) :
    (∀ j : A, 0 < x (j, v) → j ≠ u → I.WomanPref v j u) ∧ (∑ j : A, x (j, v) = 1) :=
  I.toSMPO.unique_minimal_and_sum_eq_one_po hx hv

/-- **Corollary (`main.tex:363-365`)**: bijection between `U ∩ V⁺` and `F_W(x)` with unit
degree sums for every `u ∈ U ∩ V⁺`. -/
theorem bijection_posMen_FW_and_sum_eq_one {x : A × B → ℝ} (hx : x ∈ I.fractionalSuperStable) :
    (∀ u ∈ posMen x, (I.toSMPO.maxManNeighbors x u).card = 1) ∧
    (I.toSMPO.fwSet x).card = (posMen x).card ∧
    (∀ u ∈ posMen x, ∑ w : B, x (u, w) = 1) :=
  I.toSMPO.bijection_posMen_fwSet_and_sum_eq_one_po hx

/-- **Corollary (`main.tex:368-370`)**: bijection between `W ∩ V⁺` and `F_U(x)` with unit
degree sums for every `w ∈ W ∩ V⁺`. -/
theorem bijection_posWomen_FU_and_sum_eq_one {x : A × B → ℝ} (hx : x ∈ I.fractionalSuperStable) :
    (∀ w ∈ posWomen x, (I.toSMPO.maxWomanNeighbors x w).card = 1) ∧
    (I.toSMPO.fuSet x).card = (posWomen x).card ∧
    (∀ w ∈ posWomen x, ∑ u : A, x (u, w) = 1) :=
  I.toSMPO.bijection_posWomen_fuSet_and_sum_eq_one_po hx

/-- **Theorem (`thm:susm`, extreme points, `main.tex:326-337`)**:
the extreme points of `FSUSM(G)` are precisely the `{0, 1}` incidence vectors of super-stable
matchings of `I`. -/
theorem extremePoints_fractionalSuperStable :
    I.fractionalSuperStable.extremePoints ℝ = matchingVec '' {M : A ≃. B | I.IsSuperStable M} := by
  have hset : {M : A ≃. B | I.toSMPO.IsSuperStable M} = {M : A ≃. B | I.IsSuperStable M} := by
    ext M; exact I.isSuperStable_toSMPO_iff M
  rw [fractionalSuperStable, I.toSMPO.extremePoints_fractionalSuperStablePO, hset]

/-- **Theorem (`thm:susm`, polytope description, `main.tex:326-337`)**:
the linear system (1a)–(1c) equals the convex hull of the `{0, 1}` incidence vectors of
super-stable matchings of `I`. -/
theorem fractionalSuperStable_eq_convexHull :
    I.fractionalSuperStable =
      convexHull ℝ (matchingVec '' {M : A ≃. B | I.IsSuperStable M}) := by
  have hset : {M : A ≃. B | I.toSMPO.IsSuperStable M} = {M : A ≃. B | I.IsSuperStable M} := by
    ext M; exact I.isSuperStable_toSMPO_iff M
  rw [fractionalSuperStable, I.toSMPO.fractionalSuperStablePO_eq_convexHull, hset]

/-! ### Section 5.1: Self-Duality (`main.tex:379-416`) -/

/-- Objective value `∑_{(u,v) ∈ E} x_{u,v}` of the primal linear program `(LP)` (`main.tex:382`). -/
@[expose] def primalObj (x : A × B → ℝ) : ℝ :=
  ∑ u : A, ∑ w : B, x (u, w)

/-- Objective value `∑_{v ∈ V} α_v - ∑_{(u,v) ∈ E} β_{u,v}` of the dual linear program `(DLP)`
(`main.tex:389`). -/
@[expose] def dualObj (αA : A → ℝ) (αB : B → ℝ) (β : A × B → ℝ) : ℝ :=
  (∑ u : A, αA u) + (∑ w : B, αB w) - ∑ u : A, ∑ w : B, β (u, w)

/-- Feasibility constraints of the dual linear program `(DLP)` (`main.tex:390-392`):
`α_u, α_v, β_{u,v} ≥ 0` (with `β` supported on edges of `I`), and for every `(u, v) ∈ E`,
`α_u + α_v - ∑_{i <_u v} β_{u,i} - ∑_{j <_v u} β_{j,v} - β_{u,v} ≥ 1`. -/
@[expose] def IsDualFeasible (αA : A → ℝ) (αB : B → ℝ) (β : A × B → ℝ) : Prop := by
  classical
  exact (∀ u, 0 ≤ αA u) ∧
    (∀ w, 0 ≤ αB w) ∧
    (∀ u w, ¬ I.adj u w → β (u, w) = 0) ∧
    (∀ u w, 0 ≤ β (u, w)) ∧
    (∀ u w, I.adj u w →
      1 ≤ αA u + αB w -
        (∑ i ∈ Finset.univ.filter fun i => I.ManPref u w i, β (u, i)) -
        (∑ j ∈ Finset.univ.filter fun j => I.WomanPref w u j, β (j, w)) - β (u, w))

/-- Weak linear programming duality between `(LP)` and `(DLP)` (`main.tex:415`). -/
theorem weak_duality_superStable {x : A × B → ℝ} (hx : x ∈ I.fractionalSuperStable)
    {αA : A → ℝ} {αB : B → ℝ} {β : A × B → ℝ} (hd : I.IsDualFeasible αA αB β) :
    primalObj x ≤ dualObj αA αB β := by
  classical
  rcases hx with ⟨hxsupp, hxnn, hxrow, hxcol, hxstab⟩
  rcases hd with ⟨hαA, hαB, hβsupp, hβnn, hdcon⟩
  have h1 : primalObj x ≤ ∑ u : A, ∑ w : B, x (u, w) *
      (αA u + αB w -
        (∑ i ∈ Finset.univ.filter fun i => I.ManPref u w i, β (u, i)) -
        (∑ j ∈ Finset.univ.filter fun j => I.WomanPref w u j, β (j, w)) - β (u, w)) := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => ?_
    by_cases hadj : I.adj u w
    · nlinarith [hxnn u w, hdcon u w hadj]
    · simp [hxsupp u w hadj]
  -- Swap the order of summation in the `β` bilinear terms.
  have hswapM : ∀ u : A,
      (∑ w : B, x (u, w) * ∑ i ∈ Finset.univ.filter fun i => I.ManPref u w i, β (u, i)) =
      ∑ i : B, β (u, i) * ∑ w ∈ Finset.univ.filter fun w => I.ManPref u w i, x (u, w) := by
    intro u
    simp_rw [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  have hswapW : ∀ w : B,
      (∑ u : A, x (u, w) * ∑ j ∈ Finset.univ.filter fun j => I.WomanPref w u j, β (j, w)) =
      ∑ j : A, β (j, w) * ∑ u ∈ Finset.univ.filter fun u => I.WomanPref w u j, x (u, w) := by
    intro w
    simp_rw [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  have hexpand :
      (∑ u : A, ∑ w : B, x (u, w) *
        (αA u + αB w -
          (∑ i ∈ Finset.univ.filter fun i => I.ManPref u w i, β (u, i)) -
          (∑ j ∈ Finset.univ.filter fun j => I.WomanPref w u j, β (j, w)) - β (u, w))) =
      (∑ u : A, αA u * ∑ w : B, x (u, w)) + (∑ w : B, αB w * ∑ u : A, x (u, w)) -
      (∑ u : A, ∑ w : B, β (u, w) *
        ((∑ i ∈ Finset.univ.filter fun i => I.ManPref u i w, x (u, i)) +
         (∑ j ∈ Finset.univ.filter fun j => I.WomanPref w j u, x (j, w)) + x (u, w))) := by
    have hA : (∑ u : A, ∑ w : B, x (u, w) * αA u) = ∑ u : A, αA u * ∑ w : B, x (u, w) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => mul_comm _ _
    have hB : (∑ u : A, ∑ w : B, x (u, w) * αB w) = ∑ w : B, αB w * ∑ u : A, x (u, w) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => mul_comm _ _
    have hMsum :
        (∑ u : A, ∑ w : B, x (u, w) *
          ∑ i ∈ Finset.univ.filter fun i => I.ManPref u w i, β (u, i)) =
        ∑ u : A, ∑ w : B, β (u, w) *
          ∑ i ∈ Finset.univ.filter fun i => I.ManPref u i w, x (u, i) :=
      Finset.sum_congr rfl fun u _ => hswapM u
    have hWsum :
        (∑ u : A, ∑ w : B, x (u, w) *
          ∑ j ∈ Finset.univ.filter fun j => I.WomanPref w u j, β (j, w)) =
        ∑ u : A, ∑ w : B, β (u, w) *
          ∑ j ∈ Finset.univ.filter fun j => I.WomanPref w j u, x (j, w) := by
      rw [Finset.sum_comm]
      calc (∑ w : B, ∑ u : A, x (u, w) *
              ∑ j ∈ Finset.univ.filter fun j => I.WomanPref w u j, β (j, w))
          = ∑ w : B, ∑ j : A, β (j, w) *
              ∑ u ∈ Finset.univ.filter fun u => I.WomanPref w u j, x (u, w) :=
            Finset.sum_congr rfl fun w _ => hswapW w
        _ = ∑ j : A, ∑ w : B, β (j, w) *
              ∑ u ∈ Finset.univ.filter fun u => I.WomanPref w u j, x (u, w) := Finset.sum_comm
    have hDsum : (∑ u : A, ∑ w : B, x (u, w) * β (u, w)) =
        ∑ u : A, ∑ w : B, β (u, w) * x (u, w) :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => mul_comm _ _
    have hsplit_lhs : ∀ u w, x (u, w) *
        (αA u + αB w -
          (∑ i ∈ Finset.univ.filter fun i => I.ManPref u w i, β (u, i)) -
          (∑ j ∈ Finset.univ.filter fun j => I.WomanPref w u j, β (j, w)) - β (u, w)) =
        x (u, w) * αA u + x (u, w) * αB w -
        x (u, w) * (∑ i ∈ Finset.univ.filter fun i => I.ManPref u w i, β (u, i)) -
        x (u, w) * (∑ j ∈ Finset.univ.filter fun j => I.WomanPref w u j, β (j, w)) -
        x (u, w) * β (u, w) := fun _ _ => by ring
    have hsplit_rhs : ∀ u w, β (u, w) *
        ((∑ i ∈ Finset.univ.filter fun i => I.ManPref u i w, x (u, i)) +
         (∑ j ∈ Finset.univ.filter fun j => I.WomanPref w j u, x (j, w)) + x (u, w)) =
        β (u, w) * (∑ i ∈ Finset.univ.filter fun i => I.ManPref u i w, x (u, i)) +
        β (u, w) * (∑ j ∈ Finset.univ.filter fun j => I.WomanPref w j u, x (j, w)) +
        β (u, w) * x (u, w) := fun _ _ => by ring
    simp_rw [hsplit_lhs, hsplit_rhs, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hA, hB, hMsum, hWsum, hDsum]
    ring
  have h2 : (∑ u : A, αA u * ∑ w : B, x (u, w)) ≤ ∑ u : A, αA u :=
    Finset.sum_le_sum fun u _ => by nlinarith [hαA u, hxrow u]
  have h3 : (∑ w : B, αB w * ∑ u : A, x (u, w)) ≤ ∑ w : B, αB w :=
    Finset.sum_le_sum fun w _ => by nlinarith [hαB w, hxcol w]
  have h4 : (∑ u : A, ∑ w : B, β (u, w)) ≤
      ∑ u : A, ∑ w : B, β (u, w) *
        ((∑ i ∈ Finset.univ.filter fun i => I.ManPref u i w, x (u, i)) +
         (∑ j ∈ Finset.univ.filter fun j => I.WomanPref w j u, x (j, w)) + x (u, w)) := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => ?_
    by_cases hadj : I.adj u w
    · have hs : 1 ≤ (∑ i ∈ Finset.univ.filter fun i => I.ManPref u i w, x (u, i)) +
          (∑ j ∈ Finset.univ.filter fun j => I.WomanPref w j u, x (j, w)) + x (u, w) := by
        simpa only [toSMPO_manLt, toSMPO_womanLt] using hxstab u w hadj
      nlinarith [hβnn u w, hs]
    · simp [hβsupp u w hadj]
  unfold dualObj
  linarith

/-- **Self-Duality Lemma (Dual Feasibility, `main.tex:395-400`)**: for `x ∈ FSUSM(G)`, setting
`α_v = ∑_{i ∈ N(v)} x_{v,i}` and `β = x` yields a feasible solution `(α, x)` of `(DLP)`. -/
theorem selfDuality_dualFeasible {x : A × B → ℝ} (hx : x ∈ I.fractionalSuperStable) :
    I.IsDualFeasible (fun u => ∑ w : B, x (u, w)) (fun w => ∑ u : A, x (u, w)) x := by
  classical
  rcases hx with ⟨hsupp, hnn, -, -, hstab⟩
  refine ⟨fun u => Finset.sum_nonneg fun w _ => hnn u w,
    fun w => Finset.sum_nonneg fun u _ => hnn u w, hsupp, hnn, fun u w hadj => ?_⟩
  have hpartM : (∑ i : B, x (u, i)) -
      (∑ i ∈ Finset.univ.filter fun i => I.ManPref u w i, x (u, i)) ≥
      (∑ i ∈ Finset.univ.filter fun i => I.ManPref u i w, x (u, i)) + x (u, w) := by
    let Slt := Finset.univ.filter fun i => I.ManPref u w i
    let Sgt := Finset.univ.filter fun i => I.ManPref u i w
    have hdisj1 : Disjoint Slt (insert w Sgt) := by
      refine Finset.disjoint_left.2 fun i hi₁ hi₂ => ?_
      have h1 : I.manRank u w < I.manRank u i := (Finset.mem_filter.1 hi₁).2
      rcases Finset.mem_insert.1 hi₂ with rfl | h2
      · exact Nat.lt_irrefl _ h1
      · have h2' : I.manRank u i < I.manRank u w := (Finset.mem_filter.1 h2).2
        omega
    have hw_notin : w ∉ Sgt := fun h => Nat.lt_irrefl _ (Finset.mem_filter.1 h).2
    have hle : ∑ i ∈ Slt ∪ insert w Sgt, x (u, i) ≤ ∑ i : B, x (u, i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hnn u i
    rw [Finset.sum_union hdisj1, Finset.sum_insert hw_notin] at hle
    linarith
  have hpartW : (∑ j : A, x (j, w)) -
      (∑ j ∈ Finset.univ.filter fun j => I.WomanPref w u j, x (j, w)) ≥
      (∑ j ∈ Finset.univ.filter fun j => I.WomanPref w j u, x (j, w)) + x (u, w) := by
    let Slt := Finset.univ.filter fun j => I.WomanPref w u j
    let Sgt := Finset.univ.filter fun j => I.WomanPref w j u
    have hdisj1 : Disjoint Slt (insert u Sgt) := by
      refine Finset.disjoint_left.2 fun j hj₁ hj₂ => ?_
      have h1 : I.womanRank w u < I.womanRank w j := (Finset.mem_filter.1 hj₁).2
      rcases Finset.mem_insert.1 hj₂ with rfl | h2
      · exact Nat.lt_irrefl _ h1
      · have h2' : I.womanRank w j < I.womanRank w u := (Finset.mem_filter.1 h2).2
        omega
    have hu_notin : u ∉ Sgt := fun h => Nat.lt_irrefl _ (Finset.mem_filter.1 h).2
    have hle : ∑ j ∈ Slt ∪ insert u Sgt, x (j, w) ≤ ∑ j : A, x (j, w) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hnn j w
    rw [Finset.sum_union hdisj1, Finset.sum_insert hu_notin] at hle
    linarith
  have hs : 1 ≤ (∑ i ∈ Finset.univ.filter fun i => I.ManPref u i w, x (u, i)) +
      (∑ j ∈ Finset.univ.filter fun j => I.WomanPref w j u, x (j, w)) + x (u, w) := by
    simpa only [toSMPO_manLt, toSMPO_womanLt] using hstab u w hadj
  dsimp only
  linarith

/-- **Self-Duality Lemma (Objective Equality, `main.tex:414`)**: the primal objective at `x`
equals the dual objective at `(α, x)`. -/
theorem selfDuality_obj_eq (x : A × B → ℝ) :
    dualObj (fun u => ∑ w : B, x (u, w)) (fun w => ∑ u : A, x (u, w)) x = primalObj x := by
  unfold dualObj primalObj
  rw [Finset.sum_comm (f := fun w u => x (u, w))]
  ring

/-- **Self-Duality Lemma (Primal Optimality, `main.tex:395-400`)**: every `x ∈ FSUSM(G)` is an
optimal solution of `(LP)`. -/
theorem selfDuality_primal_optimal {x : A × B → ℝ} (hx : x ∈ I.fractionalSuperStable) :
    ∀ y ∈ I.fractionalSuperStable, primalObj y ≤ primalObj x := by
  intro y hy
  rw [← selfDuality_obj_eq x]
  exact I.weak_duality_superStable hy (I.selfDuality_dualFeasible hx)

/-- **Self-Duality Lemma (Dual Optimality, `main.tex:395-400`)**: for every `x ∈ FSUSM(G)`,
`(α, x)` with `α_v = ∑_{i ∈ N(v)} x_{v,i}` is an optimal solution of `(DLP)`. -/
theorem selfDuality_dual_optimal {x : A × B → ℝ} (hx : x ∈ I.fractionalSuperStable) :
    ∀ αA αB β, I.IsDualFeasible αA αB β →
      dualObj (fun u => ∑ w : B, x (u, w)) (fun w => ∑ u : A, x (u, w)) x ≤
        dualObj αA αB β := by
  intro αA αB β hd
  rw [selfDuality_obj_eq]
  exact I.weak_duality_superStable hx hd

end SMTIInstance

end Papers.arxiv_2105_09602
