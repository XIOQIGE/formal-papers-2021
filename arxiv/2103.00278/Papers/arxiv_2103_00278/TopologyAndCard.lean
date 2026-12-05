module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili,
   "Right-cancellable protomodular algebras", arXiv:2103.00278 (v1),
   https://arxiv.org/abs/2103.00278. Original paper copyright (c) 2021 Dali Zangurashvili,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Separation.CompletelyRegular
public import Papers.arxiv_2103_00278.Defs
public import Papers.arxiv_2103_00278.Syntax
public import Papers.arxiv_2103_00278.GroupStructure

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.UniformSpace.Uniformizable
import Papers.arxiv_2103_00278.PointedEquiv
import TauCeti.Topology.Algebra.Group.Separation

/-!
# Arbitrary Cardinality Constructions, Proposition 5.8, and Topological Results

Formalization of the arbitrary-cardinality construction, Proposition 5.8, and topological
corollaries (CPS Problem IX.1.17) from Dali Zangurashvili, *Right-cancellable protomodular
algebras* (`arXiv:2103.00278v1`):

- **Arbitrary cardinality**: `exists_group_of_card_pos`, `exists_rightCancellable_of_card_pos`,
  `exists_strict_rightCancellable_leftSemiloop_of_card_pos`,
  `exists_strict_rightCancellable_not_group_of_card_ge_three`.
- **Proposition 5.8**: `card_image_thetaAt_lt_of_not_strict`, `not_groupTerm_of_finite_not_strict`,
  and the infinite boundary witness `exists_infinite_group_protomodular1_not_strict`.
- **Section 1 topology (CPS Problem IX.1.17)**: `ProtomodularAlgebra.isTopologicalGroup_groupAt`,
  `completelyRegularSpace_of_topological_isRightCancellable`,
  `t35Space_of_topological_isRightCancellable`, `isTopologicalGroup_groupAt_leftSemiloop`,
  `completelyRegularSpace_of_topological_leftSemiloop_isRightCancellable`,
  `t35Space_of_topological_leftSemiloop_isRightCancellable`, `semiloopOfHomeomorph`,
  `not_mul_assoc_semiloopOfHomeomorph_iff`, and `exists_topological_leftSemiloop_t35_not_group`.

## Source correspondence
`arXiv:2103.00278v1`: Section 1 (l. 106), Section 3 (l. 320), Section 5 (Proposition 5.8,
ll. 830–843).
-/

public section

namespace Papers.arxiv_2103_00278
open scoped Cardinal
attribute [local simp, local grind =] ProtomodularAlgebra.alpha_self
attribute [local simp] ProtomodularAlgebra.theta_alpha
attribute [local simp, local grind =] LeftSemiloop.div_self LeftSemiloop.div_mul_cancel
attribute [local simp, local grind =] RightSemiloop.ldiv_self RightSemiloop.mul_ldiv_cancel
attribute [local instance] YnObj.group
universe u v w

/-! ### 1. Arbitrary Cardinality Construction (`main.tex:320`, Section 5) -/
section ArbitraryCardinality

@[instance_reducible]
private def semiloopOfEquiv {G : Type u} [Group G] (σ : G ≃ G) : LeftSemiloop G where
  mul a b := σ a * b; div a b := σ.symm (a * b⁻¹); one := σ.symm 1
  div_self a := congrArg σ.symm (mul_inv_cancel a)
  div_mul_cancel a b := by
    change σ (σ.symm (a * b⁻¹)) * b = a; rw [σ.apply_symm_apply, inv_mul_cancel_right]
  mul_div_cancel a b := by
    change σ.symm ((σ a * b) * b⁻¹) = a; rw [mul_inv_cancel_right, σ.symm_apply_apply]

private theorem semiloopOfEquiv_mul {G : Type u} [Group G] (σ : G ≃ G) (a b : G) :
    @HMul.hMul G G G (@instHMul G (semiloopOfEquiv σ).toMul) a b = σ a * b := by rfl

private theorem semiloopOfEquiv_div {G : Type u} [Group G] (σ : G ≃ G) (a b : G) :
    @HDiv.hDiv G G G (@instHDiv G (semiloopOfEquiv σ).toDiv) a b = σ.symm (a * b⁻¹) := by rfl

private theorem isRightCancellable_semiloopOfEquiv {G : Type u} [Group G] (σ : G ≃ G) :
    @ProtomodularAlgebra.IsRightCancellable 1 G
      (@LeftSemiloop.toProtomodularAlgebra G (semiloopOfEquiv σ)) := by
  rw [@ProtomodularAlgebra.isRightCancellable_iff 1 G
    (@LeftSemiloop.toProtomodularAlgebra G (semiloopOfEquiv σ))]
  intro _ a a' b b'
  simp only [LeftSemiloop.toProtomodularAlgebra_alpha, LeftSemiloop.toProtomodularAlgebra_theta,
    semiloopOfEquiv_div, semiloopOfEquiv_mul, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

/-- Every positive cardinal `κ : Cardinal.{u}` is the cardinality of a `Group` in `Type u`. -/
theorem exists_group_of_card_pos {κ : Cardinal.{u}} (hκ : 0 < κ) :
    ∃ (A : Type u) (_ : Group A), #A = κ := by
  by_cases hfin : κ < ℵ₀
  · obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp hfin
    have hk0 : 0 < k := by
      by_contra h0; have hk' : k = 0 := by omega
      rw [hk', Nat.cast_zero] at hk; exact (hk ▸ hκ).false
    have : NeZero k := ⟨Nat.ne_of_gt hk0⟩
    refine ⟨ULift.{u, 0} (Multiplicative (ZMod k)), inferInstance, ?_⟩
    rw [Cardinal.mk_uLift, Cardinal.mk_congr Multiplicative.toAdd, Cardinal.mk_fintype,
      ZMod.card, Cardinal.lift_natCast, hk]
  · let α : Type u := κ.out; have hmk : #α = κ := Cardinal.mk_out κ
    have hinf : Infinite α := not_finite_iff_infinite.mp fun _ ↦
      not_le_of_gt ((Cardinal.lt_aleph0_iff_finite).mpr ‹Finite α›) (hmk.symm ▸ le_of_not_gt hfin)
    classical
    let instG : Group (Finset α) :=
      { mul := symmDiff, one := ∅, inv := id, mul_assoc := symmDiff_assoc,
        one_mul := bot_symmDiff, mul_one := symmDiff_bot, inv_mul_cancel := symmDiff_self }
    exact ⟨Finset α, instG, (Cardinal.mk_finset_of_infinite α).trans hmk⟩

/-- For every `n ≥ 1` and `κ > 0`, there is a right-cancellable `n`-ary protomodular algebra of
cardinality `κ`. -/
theorem exists_rightCancellable_of_card_pos {n : ℕ} (hn : 1 ≤ n) {κ : Cardinal.{u}}
    (hκ : 0 < κ) : ∃ (A : Type u) (inst : ProtomodularAlgebra n A),
      @ProtomodularAlgebra.IsRightCancellable n A inst ∧ #A = κ := by
  obtain ⟨A, instG, hcard⟩ := exists_group_of_card_pos hκ
  let Y : YnObj.{u} n := ⟨A, instG, fun a ↦ a ⟨0, hn⟩, fun a _ ↦ a, fun _ ↦ rfl⟩
  exact ⟨A, (ynToPointedObj Y).inst, (ynToPointedObj Y).isRightCancellable, hcard⟩

/-- For every `κ > 0`, there exists a strict right-cancellable `LeftSemiloop` of cardinality `κ`. -/
theorem exists_strict_rightCancellable_leftSemiloop_of_card_pos {κ : Cardinal.{u}}
    (hκ : 0 < κ) :
    ∃ (A : Type u) (_ : LeftSemiloop A), ProtomodularAlgebra.IsRightCancellable 1 A ∧ #A = κ := by
  obtain ⟨A, instG, hcard⟩ := exists_group_of_card_pos hκ
  exact ⟨A, semiloopOfEquiv (Equiv.refl A), isRightCancellable_semiloopOfEquiv (Equiv.refl A),
    hcard⟩

/-- For every cardinal `κ ≥ 3`, there exists a right-cancellable `LeftSemiloop` of cardinality
`κ` that is not a group (not associative). -/
theorem exists_strict_rightCancellable_not_group_of_card_ge_three {κ : Cardinal.{u}}
    (hκ : 3 ≤ κ) : ∃ (A : Type u) (_ : LeftSemiloop A), ProtomodularAlgebra.IsRightCancellable 1 A ∧
      (¬ ∀ a b c : A, (a * b) * c = a * (b * c)) ∧ #A = κ := by
  obtain ⟨A, instG, hcard⟩ := exists_group_of_card_pos (lt_of_lt_of_le (by norm_num) hκ)
  let e1 : A := @One.one A instG.toOne
  have hthree : ∃ x y : A, x ≠ e1 ∧ y ≠ e1 ∧ x ≠ y := by
    classical
    by_contra hall; push Not at hall
    let f : A → ULift.{u, 0} (Fin 2) := fun a ↦ ULift.up (if a = e1 then 0 else 1)
    have hinj : Function.Injective f := fun a b hab ↦ by
      have hab' := congrArg ULift.down hab; dsimp only [f] at hab'
      split_ifs at hab' with ha hb hb <;> first
        | exact ha.trans hb.symm | exact absurd hab' (by decide) | exact hall a b ha hb
    have hle : #A ≤ 2 := by simpa using Cardinal.mk_le_of_injective hinj
    exact not_le_of_gt (lt_of_lt_of_le (by norm_num : (2 : Cardinal.{u}) < 3) hκ) (hcard ▸ hle)
  obtain ⟨x, y, hx1, hy1, hxy⟩ := hthree
  classical
  let σ : Equiv.Perm A := Equiv.swap x y
  refine ⟨A, semiloopOfEquiv σ, isRightCancellable_semiloopOfEquiv σ, fun hassoc ↦ ?_, hcard⟩
  have ha := hassoc x e1 e1
  have hm1 : ∀ z : A, @HMul.hMul A A A (@instHMul A instG.toMul) z e1 = z :=
    fun z ↦ @mul_one A instG.toMulOneClass z
  simp only [semiloopOfEquiv_mul] at ha
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hx1.symm hy1.symm,
    hm1 y, hm1 e1, Equiv.swap_apply_right, hm1 x, hm1 y] at ha
  exact hxy ha

end ArbitraryCardinality

/-! ### 2. Proposition 5.8 (`main.tex:830–843`) and Infinite Boundary Witness -/
section Prop58

/-- **Proposition 5.8 (cardinality step)**: Whenever `alpha 0 (theta (fun _ ↦ a) b) b ≠ a`,
any finite subset `I` containing `a` and `alpha 0 (theta (fun _ ↦ a) b) b` has strictly smaller
image under `thetaAt b`. -/
theorem card_image_thetaAt_lt_of_not_strict {A : Type*} [ProtomodularAlgebra 1 A] [DecidableEq A]
    {a b : A} (hne : ProtomodularAlgebra.alpha (0 : Fin 1)
      (ProtomodularAlgebra.theta (n := 1) (fun _ ↦ a) b) b ≠ a) {I : Finset A} (ha : a ∈ I)
    (hα : ProtomodularAlgebra.alpha (0 : Fin 1)
      (ProtomodularAlgebra.theta (n := 1) (fun _ ↦ a) b) b ∈ I) :
    (I.image (fun x ↦ ProtomodularAlgebra.thetaAt (n := 1) b (fun _ ↦ x))).card < I.card := by
  let c := ProtomodularAlgebra.alpha (0 : Fin 1)
    (ProtomodularAlgebra.theta (n := 1) (fun _ ↦ a) b) b
  let f : A → A := fun x ↦ ProtomodularAlgebra.thetaAt (n := 1) b (fun _ ↦ x)
  have hfc : f c = f a := by
    change ProtomodularAlgebra.theta (n := 1) (fun _ ↦ c) b =
      ProtomodularAlgebra.theta (n := 1) (fun _ ↦ a) b
    rw [show (fun _ : Fin 1 ↦ c) = fun i : Fin 1 ↦ ProtomodularAlgebra.alpha i
        (ProtomodularAlgebra.theta (n := 1) (fun _ ↦ a) b) b from by funext i; fin_cases i; rfl,
      ProtomodularAlgebra.theta_alpha]
  have himg : I.image f = (I.erase c).image f := by
    ext y; simp only [Finset.mem_image, Finset.mem_erase]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun ⟨x, ⟨_, hx⟩, hxy⟩ ↦ ⟨x, hx, hxy⟩⟩
    by_cases hxc : x = c
    · exact ⟨a, ⟨hne.symm, ha⟩, by rw [← hxy, hxc, hfc]⟩
    · exact ⟨x, ⟨hxc, hx⟩, hxy⟩
  rw [himg]; exact lt_of_le_of_lt Finset.card_image_le (Finset.card_erase_lt_of_mem hα)

/-- **Proposition 5.8**: A finite algebra `M` with `1`-ary protomodular terms `pt` that is not
strict (not a left semi-loop) admits no group term operation on `M`. -/
theorem not_groupTerm_of_finite_not_strict {L : FirstOrder.Language.{u, v}} (M : Type w)
    [L.Structure M] [Finite M] (pt : ProtomodularTerms L) (harity : pt.arity = 1)
    (hpt : pt.HoldsIn M)
    (hnot : ¬ @ProtomodularAlgebra.IsStrict pt.arity M (pt.toProtomodularAlgebra M hpt)) :
    ¬ ∃ (t : L.Term (Fin 2)) (inst : Group M),
      ∀ x y : M, t.realize ![x, y] = @Mul.mul M inst.toMul x y := by
  rcases pt with ⟨n, c, α, θ⟩; dsimp only at harity; subst harity
  let _ : ProtomodularAlgebra 1 M := ProtomodularTerms.toProtomodularAlgebra ⟨1, c, α, θ⟩ M hpt
  classical
  let _ : Fintype M := Fintype.ofFinite M
  rw [ProtomodularAlgebra.isStrict_iff] at hnot; push Not at hnot
  obtain ⟨i, a, b, hne⟩ := hnot
  have hi : i = 0 := Subsingleton.elim i 0; subst hi
  rw [show a = fun _ ↦ a 0 from funext fun j ↦ congrArg a (Subsingleton.elim j 0)] at hne
  have hlt := card_image_thetaAt_lt_of_not_strict hne (Finset.mem_univ (a 0)) (Finset.mem_univ _)
  have himg : (Finset.univ : Finset M).image
      (fun x ↦ ProtomodularAlgebra.thetaAt (n := 1) b (fun _ ↦ x)) = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]; intro y
    obtain ⟨z, hz⟩ := ProtomodularAlgebra.surjective_thetaAt (n := 1) b y
    refine Finset.mem_image.mpr ⟨z 0, Finset.mem_univ _, ?_⟩
    rwa [show (fun _ : Fin 1 ↦ z 0) = z from funext fun j ↦ congrArg z (Subsingleton.elim 0 j)]
  rw [himg] at hlt; exact fun _ ↦ lt_irrefl _ hlt

/-- Infinite boundary witness for Proposition 5.8: finiteness is necessary, as an infinite
group (`Multiplicative (ℕ → ℤ)`) can carry a right-cancellable non-strict `1`-ary protomodular
algebra structure via shift maps `σ ∘ ρ = id`. -/
theorem exists_infinite_group_protomodular1_not_strict :
    ∃ (A : Type) (_ : Group A) (inst : ProtomodularAlgebra 1 A), Infinite A ∧
      @ProtomodularAlgebra.IsRightCancellable 1 A inst ∧
      ¬ @ProtomodularAlgebra.IsStrict 1 A inst := by
  let A := Multiplicative (ℕ → ℤ)
  let σ : A → A := fun x ↦ Multiplicative.ofAdd (fun k ↦ (Multiplicative.toAdd x) (k + 1))
  let ρ : A → A := fun x ↦ Multiplicative.ofAdd fun k ↦ match k with
    | 0 => 0 | m + 1 => (Multiplicative.toAdd x) m
  let Y : YnObj.{0} 1 := ⟨A, inferInstance, fun x ↦ σ (x 0), fun x _ ↦ ρ x, fun _ ↦ rfl⟩
  have hinf : Infinite A :=
    Infinite.of_injective (fun k : ℕ ↦ Multiplicative.ofAdd (fun _ ↦ (k : ℤ)))
      fun _ _ h ↦ Int.natCast_inj.mp (congrFun (Multiplicative.ofAdd.injective h) 0)
  refine ⟨A, inferInstance, (ynToPointedObj Y).inst, hinf,
    (ynToPointedObj Y).isRightCancellable, fun hs ↦ ?_⟩
  have h0 := congrArg (fun f : Fin 1 → A ↦ (Multiplicative.toAdd (f 0)) 0)
    ((isStrict_ynToPointed_iff_leftInverse Y).mp hs
      (fun _ ↦ Multiplicative.ofAdd (fun _ ↦ (1 : ℤ))))
  exact one_ne_zero h0.symm

end Prop58

/-! ### 3. Section 1 Topological Results (`main.tex:106`, CPS Problem IX.1.17) -/
section TopologySection1
open ProtomodularAlgebra

/-- Continuity of `theta` and `alpha i` makes `groupAt hrc u` a topological group on `A`. -/
theorem ProtomodularAlgebra.isTopologicalGroup_groupAt {n : ℕ} {A : Type*}
    [ProtomodularAlgebra n A] [TopologicalSpace A]
    (hθ : Continuous (fun p : (Fin n → A) × A ↦ theta p.1 p.2))
    (hα : ∀ i : Fin n, Continuous (fun p : A × A ↦ alpha i p.1 p.2))
    (hrc : IsRightCancellable n A) (u : A) : @IsTopologicalGroup A _ (groupAt hrc u) := by
  let _ : Group A := groupAt hrc u
  have hmul : (fun p : A × A ↦ p.1 * p.2) = fun p : A × A ↦ theta (fun i ↦ alpha i p.1 u) p.2 :=
    funext fun p ↦ (groupAt_mul hrc u p.1 p.2).trans (groupOpAt_apply u p.1 p.2)
  have hinv : (fun a : A ↦ a⁻¹) = fun a : A ↦ theta (fun i ↦ alpha i u a) u :=
    funext fun a ↦ groupAt_inv hrc u a
  refine { toContinuousMul := ⟨?_⟩, toContinuousInv := ⟨?_⟩ }
  · rw [hmul]; exact hθ.comp ((continuous_pi fun i ↦ (hα i).comp
      (continuous_fst.prodMk continuous_const)).prodMk continuous_snd)
  · rw [hinv]; exact hθ.comp ((continuous_pi fun i ↦ (hα i).comp
      (continuous_const.prodMk continuous_id)).prodMk continuous_const)

/-- **Section 1 topological corollary**: Every topological right-cancellable protomodular algebra
is completely regular. -/
theorem completelyRegularSpace_of_topological_isRightCancellable {n : ℕ} {A : Type*}
    [ProtomodularAlgebra n A] [TopologicalSpace A]
    (hθ : Continuous (fun p : (Fin n → A) × A ↦ ProtomodularAlgebra.theta p.1 p.2))
    (hα : ∀ i : Fin n, Continuous (fun p : A × A ↦ ProtomodularAlgebra.alpha i p.1 p.2))
    (hrc : ProtomodularAlgebra.IsRightCancellable n A) : CompletelyRegularSpace A := by
  rcases isEmpty_or_nonempty A with he | ⟨⟨u⟩⟩
  · exact CompletelyRegularSpace.of_exists_uniformSpace ⟨⊥, Subsingleton.elim _ _⟩
  · let _ : Group A := ProtomodularAlgebra.groupAt hrc u
    let _ : IsTopologicalGroup A := ProtomodularAlgebra.isTopologicalGroup_groupAt hθ hα hrc u
    exact inferInstance

/-- Every `T0` (in particular, Hausdorff) topological right-cancellable protomodular algebra is
`T35Space`. -/
theorem t35Space_of_topological_isRightCancellable {n : ℕ} {A : Type*}
    [ProtomodularAlgebra n A] [TopologicalSpace A] [T0Space A]
    (hθ : Continuous (fun p : (Fin n → A) × A ↦ ProtomodularAlgebra.theta p.1 p.2))
    (hα : ∀ i : Fin n, Continuous (fun p : A × A ↦ ProtomodularAlgebra.alpha i p.1 p.2))
    (hrc : ProtomodularAlgebra.IsRightCancellable n A) : T35Space A :=
  let _ := completelyRegularSpace_of_topological_isRightCancellable hθ hα hrc; ⟨⟩

/-- Specialization of `isTopologicalGroup_groupAt` to topological right-cancellable left
semi-loops. -/
theorem isTopologicalGroup_groupAt_leftSemiloop {A : Type*} [LeftSemiloop A]
    [TopologicalSpace A] [ContinuousMul A] (hdiv : Continuous (fun p : A × A ↦ p.1 / p.2))
    (hrc : ProtomodularAlgebra.IsRightCancellable 1 A) (u : A) :
    @IsTopologicalGroup A _ (ProtomodularAlgebra.groupAt hrc u) :=
  ProtomodularAlgebra.isTopologicalGroup_groupAt
    (continuous_mul.comp ((continuous_apply 0 |>.comp continuous_fst).prodMk continuous_snd))
    (fun _ ↦ hdiv) hrc u

/-- **Partial answer to CPS Problem IX.1.17**: Every topological right-cancellable left
semi-loop is completely regular. -/
theorem completelyRegularSpace_of_topological_leftSemiloop_isRightCancellable {A : Type*}
    [LeftSemiloop A] [TopologicalSpace A] [ContinuousMul A]
    (hdiv : Continuous (fun p : A × A ↦ p.1 / p.2))
    (hrc : ProtomodularAlgebra.IsRightCancellable 1 A) : CompletelyRegularSpace A :=
  completelyRegularSpace_of_topological_isRightCancellable
    (continuous_mul.comp ((continuous_apply 0 |>.comp continuous_fst).prodMk continuous_snd))
    (fun _ ↦ hdiv) hrc

/-- Every `T0` (in particular, Hausdorff) topological right-cancellable left semi-loop is
`T35Space`. -/
theorem t35Space_of_topological_leftSemiloop_isRightCancellable {A : Type*} [LeftSemiloop A]
    [TopologicalSpace A] [T0Space A] [ContinuousMul A]
    (hdiv : Continuous (fun p : A × A ↦ p.1 / p.2))
    (hrc : ProtomodularAlgebra.IsRightCancellable 1 A) : T35Space A :=
  let _ := completelyRegularSpace_of_topological_leftSemiloop_isRightCancellable hdiv hrc; ⟨⟩

/-- Left semi-loop structure induced on a topological group `G` by a homeomorphism `σ : G ≃ₜ G`
via `Q(G, fun a ↦ σ (a 0), fun a _ ↦ σ.symm a)`: `a *' b = σ a * b`, `a /' b = σ.symm (a * b⁻¹)`,
`1' = σ.symm 1`. -/
@[instance_reducible]
def semiloopOfHomeomorph {G : Type*} [Group G] [TopologicalSpace G] (σ : G ≃ₜ G) :
    LeftSemiloop G := semiloopOfEquiv σ.toEquiv

/-- Multiplication in `semiloopOfHomeomorph σ`. -/
@[simp] theorem semiloopOfHomeomorph_mul {G : Type*} [Group G] [TopologicalSpace G]
    (σ : G ≃ₜ G) (a b : G) :
    @HMul.hMul G G G (@instHMul G (semiloopOfHomeomorph σ).toMul) a b = σ a * b := by rfl

/-- Division in `semiloopOfHomeomorph σ`. -/
@[simp] theorem semiloopOfHomeomorph_div {G : Type*} [Group G] [TopologicalSpace G]
    (σ : G ≃ₜ G) (a b : G) :
    @HDiv.hDiv G G G (@instHDiv G (semiloopOfHomeomorph σ).toDiv) a b = σ.symm (a * b⁻¹) := by rfl

/-- Unit in `semiloopOfHomeomorph σ`. -/
@[simp] theorem semiloopOfHomeomorph_one {G : Type*} [Group G] [TopologicalSpace G]
    (σ : G ≃ₜ G) : @One.one G (semiloopOfHomeomorph σ).toOne = σ.symm 1 := by rfl

/-- Multiplication in `semiloopOfHomeomorph σ` is continuous. -/
theorem continuousMul_semiloopOfHomeomorph {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (σ : G ≃ₜ G) : @ContinuousMul G _ (semiloopOfHomeomorph σ).toMul :=
  @ContinuousMul.mk G _ (semiloopOfHomeomorph σ).toMul
    ((σ.continuous.comp continuous_fst).mul continuous_snd)

/-- Division in `semiloopOfHomeomorph σ` is continuous. -/
theorem continuousDiv_semiloopOfHomeomorph {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (σ : G ≃ₜ G) :
    Continuous (fun p : G × G ↦
      @HDiv.hDiv G G G (@instHDiv G (semiloopOfHomeomorph σ).toDiv) p.1 p.2) :=
  σ.continuous_invFun.comp (continuous_fst.mul continuous_snd.inv)

/-- `semiloopOfHomeomorph σ` is right-cancellable. -/
theorem isRightCancellable_semiloopOfHomeomorph {G : Type*} [Group G] [TopologicalSpace G]
    (σ : G ≃ₜ G) :
    @ProtomodularAlgebra.IsRightCancellable 1 G
      (@LeftSemiloop.toProtomodularAlgebra G (semiloopOfHomeomorph σ)) :=
  isRightCancellable_semiloopOfEquiv σ.toEquiv

/-- `G` equipped with `semiloopOfHomeomorph σ` is completely regular. -/
theorem completelyRegularSpace_semiloopOfHomeomorph {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (σ : G ≃ₜ G) : CompletelyRegularSpace G :=
  @completelyRegularSpace_of_topological_leftSemiloop_isRightCancellable G
    (semiloopOfHomeomorph σ) _ (continuousMul_semiloopOfHomeomorph σ)
    (continuousDiv_semiloopOfHomeomorph σ) (isRightCancellable_semiloopOfHomeomorph σ)

/-- `G` equipped with `semiloopOfHomeomorph σ` is `T35Space` whenever `[T0Space G]`. -/
theorem t35Space_semiloopOfHomeomorph {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T0Space G] (σ : G ≃ₜ G) : T35Space G :=
  let _ := completelyRegularSpace_semiloopOfHomeomorph σ; ⟨⟩

/-- Exact non-associativity criterion for `semiloopOfHomeomorph σ`: multiplication fails to be
associative iff `∃ a : G, σ a ≠ a * σ 1`. -/
theorem not_mul_assoc_semiloopOfHomeomorph_iff {G : Type*} [Group G] [TopologicalSpace G]
    (σ : G ≃ₜ G) : (¬ ∀ a b c : G,
      @HMul.hMul G G G (@instHMul G (semiloopOfHomeomorph σ).toMul)
        (@HMul.hMul G G G (@instHMul G (semiloopOfHomeomorph σ).toMul) a b) c =
      @HMul.hMul G G G (@instHMul G (semiloopOfHomeomorph σ).toMul) a
        (@HMul.hMul G G G (@instHMul G (semiloopOfHomeomorph σ).toMul) b c)) ↔
      ∃ a : G, σ a ≠ a * σ 1 := by
  have hiff : (∀ a b c : G,
      @HMul.hMul G G G (@instHMul G (semiloopOfHomeomorph σ).toMul)
        (@HMul.hMul G G G (@instHMul G (semiloopOfHomeomorph σ).toMul) a b) c =
      @HMul.hMul G G G (@instHMul G (semiloopOfHomeomorph σ).toMul) a
        (@HMul.hMul G G G (@instHMul G (semiloopOfHomeomorph σ).toMul) b c)) ↔
      ∀ a : G, σ a = a * σ 1 := by
    refine ⟨fun h a ↦ ?_, fun h a b c ↦ ?_⟩
    · have h1 := h (σ.symm a) 1 1
      simp only [semiloopOfHomeomorph_mul, σ.apply_symm_apply, mul_one] at h1; exact h1
    · simp only [semiloopOfHomeomorph_mul]
      rw [show σ (σ a * b) = ((a * σ 1) * b) * σ 1 from by rw [h (σ a * b), h a]]
      rw [show σ a = a * σ 1 from h a, show σ b = b * σ 1 from h b]; simp only [mul_assoc]
  refine (not_congr hiff).trans ?_; push Not; rfl

/-- Concrete Hausdorff (`T2Space`) `T35Space` right-cancellable topological left semi-loop that
is not a group, constructed on `Multiplicative ℝ` with `x ↦ 2 * x`. -/
theorem exists_topological_leftSemiloop_t35_not_group :
    ∃ (A : Type) (_ : LeftSemiloop A) (_ : TopologicalSpace A),
      ContinuousMul A ∧ Continuous (fun p : A × A ↦ p.1 / p.2) ∧
      ProtomodularAlgebra.IsRightCancellable 1 A ∧ T2Space A ∧ T35Space A ∧
      (¬ ∀ a b c : A, (a * b) * c = a * (b * c)) := by
  let σ : Multiplicative ℝ ≃ₜ Multiplicative ℝ :=
    { toFun := fun x ↦ Multiplicative.ofAdd (2 * Multiplicative.toAdd x)
      invFun := fun x ↦ Multiplicative.ofAdd (Multiplicative.toAdd x / 2)
      left_inv := fun x ↦ congrArg Multiplicative.ofAdd
        (mul_div_cancel_left₀ (Multiplicative.toAdd x) two_ne_zero)
      right_inv := fun x ↦ congrArg Multiplicative.ofAdd
        (mul_div_cancel₀ (Multiplicative.toAdd x) two_ne_zero)
      continuous_toFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)
      continuous_invFun := continuous_ofAdd.comp (continuous_toAdd.div_const 2) }
  refine ⟨Multiplicative ℝ, semiloopOfHomeomorph σ, inferInstance,
    continuousMul_semiloopOfHomeomorph σ, continuousDiv_semiloopOfHomeomorph σ,
    isRightCancellable_semiloopOfHomeomorph σ, inferInstance, t35Space_semiloopOfHomeomorph σ, ?_⟩
  rw [not_mul_assoc_semiloopOfHomeomorph_iff]
  refine ⟨Multiplicative.ofAdd (1 : ℝ), fun h ↦ ?_⟩
  have hval := congrArg Multiplicative.toAdd h
  change (2 : ℝ) * 1 = 1 + 2 * 0 at hval; norm_num at hval

end TopologySection1
end Papers.arxiv_2103_00278
