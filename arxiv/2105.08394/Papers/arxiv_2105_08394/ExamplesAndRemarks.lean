module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, "The slice rank of a direct
   sum", arXiv:2105.08394 (v2), https://arxiv.org/abs/2105.08394. Original paper copyright (c)
   2021 W. T. Gowers, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08394.Defs
public import PaperLib.Combinatorics.Additive.CapSet
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Levi-Civita Contraction Obstruction, Alternating Matrix Spaces, and Section 4 Results

Examples, counterexamples, and Section 4 covering bounds from W. T. Gowers, *The slice rank of a
direct sum* (`arXiv:2105.08394v2`): Section 1 Levi-Civita tensor and alternating matrix remark
(`main.tex:137-157`), Section 4 Kronecker non-multiplicativity (`main.tex:857`), and Section 4
partial/full block-slice covering bounds (`main.tex:863-870`).

## Source correspondence
`main.tex` (`arXiv:2105.08394v2`), lines 137–157 and 855–875.

## Formalization Notes
None.
-/

public section
open PiTensorProduct
open scoped Matrix
namespace Papers.arxiv_2105_08394

section CoordHelpers
private def extSlot {ι : Type*} [DecidableEq ι] {X : ι → Type*} (i : ι) (y : X i)
    (w : ∀ k : ({i}ᶜ : Set ι), X k.1) (m : ι) : X m := if h : m = i then h ▸ y else w ⟨m, h⟩
@[simp] private lemma extSlot_self {ι : Type*} [DecidableEq ι] {X : ι → Type*} (i : ι) (y : X i)
    (w : ∀ k : ({i}ᶜ : Set ι), X k.1) : extSlot i y w i = y := by simp [extSlot]
private lemma extSlot_ne {ι : Type*} [DecidableEq ι] {X : ι → Type*} (i : ι) (y : X i)
    (w : ∀ k : ({i}ᶜ : Set ι), X k.1) (k : ({i}ᶜ : Set ι)) : extSlot i y w k.1 = w k := by
  simp [extSlot, show k.1 ≠ i from k.2]
private lemma extSlot_eta {ι : Type*} [DecidableEq ι] {X : ι → Type*} (i : ι) (x : ∀ m, X m) :
    extSlot i (x i) (fun k : ({i}ᶜ : Set ι) ↦ x k.1) = x := funext fun m ↦ by
  by_cases hm : m = i
  · subst hm; simp [extSlot]
  · simp [extSlot, hm]
private lemma prod_compl_singleton' {α ι : Type*} [CommMonoid α] [Fintype ι] [DecidableEq ι]
    (g : ι → α) (i : ι) : (∏ m : ι, g m) = g i * ∏ k : ({i}ᶜ : Set ι), g k.1 :=
  (Fintype.prod_eq_mul_prod_subtype_ne g i).trans
    (congrArg (g i * ·) (Fintype.prod_equiv (Equiv.refl _) _ _ fun _ ↦ rfl))
private def splitSlotEquiv {ι : Type*} [DecidableEq ι] (X : ι → Type*) (i : ι) :
    (X i × ∀ k : ({i}ᶜ : Set ι), X k.1) ≃ ∀ m, X m :=
  ⟨fun yw ↦ extSlot i yw.1 yw.2, fun z ↦ (z i, fun k ↦ z k.1),
    fun yw ↦ Prod.ext (extSlot_self i yw.1 yw.2) (funext (extSlot_ne i yw.1 yw.2)), extSlot_eta i⟩
private lemma coordSliceRank_zeroExtend_eq {R ι : Type*} [CommSemiring R] {Y X : ι → Type*}
    (f : ∀ i, Y i → X i) (hf : ∀ i, Function.Injective (f i)) {T : (∀ i, X i) → R}
    {S : (∀ i, Y i) → R} (hval : ∀ y, T (fun i ↦ f i (y i)) = S y)
    (hzero : ∀ x, ¬ (∃ y : ∀ i, Y i, x = fun i ↦ f i (y i)) → T x = 0) :
    coordSliceRank R X T = coordSliceRank R Y S := by
  rw [coordSliceRank_def, coordSliceRank_def]; congr 1; ext r
  change HasCoordSliceRankAtMost R X r T ↔ HasCoordSliceRankAtMost R Y r S
  rw [hasCoordSliceRankAtMost_iff, hasCoordSliceRankAtMost_iff]
  refine ⟨fun ⟨idx, u, v, hT⟩ ↦ ⟨idx, fun a yi ↦ u a (f (idx a) yi),
    fun a w ↦ v a (fun j ↦ f j.1 (w j)), funext fun y ↦ by rw [← hval y, hT]⟩, ?_⟩
  rintro ⟨idx, u, v, hS⟩; classical
  let u' (a) (xi : X (idx a)) : R := if h : ∃ yi, f (idx a) yi = xi then u a h.choose else 0
  let v' (a) (w : ∀ j : ({idx a}ᶜ : Set ι), X j.1) : R :=
    if h : ∀ j, ∃ yj, f j.1 yj = w j then v a (fun j ↦ (h j).choose) else 0
  refine ⟨idx, u', v', funext fun x ↦ ?_⟩
  by_cases hx : ∃ y : ∀ i, Y i, x = fun i ↦ f i (y i)
  · rcases hx with ⟨y, rfl⟩; rw [hval y, hS]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hu : u' a (f (idx a) (y (idx a))) = u a (y (idx a)) := by
      dsimp only [u']; split_ifs with h
      · exact congrArg (u a) (hf (idx a) h.choose_spec)
      · exact absurd ⟨y (idx a), rfl⟩ h
    have hv : v' a (fun j ↦ f j.1 (y j.1)) = v a (fun j ↦ y j.1) := by
      dsimp only [v']; split_ifs with h
      · exact congrArg (v a) (funext fun j ↦ hf j.1 (h j).choose_spec)
      · exact absurd (fun j ↦ ⟨y j.1, rfl⟩) h
    rw [hu, hv]
  · rw [hzero x hx]; symm
    obtain ⟨i₀, hi₀⟩ : ∃ i, ¬ ∃ yi, f i yi = x i := by
      by_contra hall; push Not at hall
      exact hx ⟨fun i ↦ (hall i).choose, funext fun i ↦ (hall i).choose_spec.symm⟩
    refine Finset.sum_eq_zero fun a _ ↦ ?_; by_cases hia : i₀ = idx a
    · have hu0 : u' a (x (idx a)) = 0 := by
        dsimp only [u']; split_ifs with h
        · exact absurd (hia ▸ h) hi₀
        · rfl
      rw [hu0, zero_mul]
    · have hv0 : v' a (fun j ↦ x j.1) = 0 := by
        dsimp only [v']; split_ifs with h
        · exact absurd (h ⟨i₀, hia⟩) hi₀
        · rfl
      rw [hv0, mul_zero]
private lemma coordSliceRank_reindex {R ι : Type*} [CommSemiring R] {Y X : ι → Type*}
    (e : ∀ i, Y i ≃ X i) (T : (∀ i, X i) → R) :
    coordSliceRank R X T = coordSliceRank R Y (fun y ↦ T (fun i ↦ e i (y i))) :=
  coordSliceRank_zeroExtend_eq (fun i ↦ e i) (fun i ↦ (e i).injective) (fun _ ↦ rfl)
    fun x hx ↦ absurd ⟨fun i ↦ (e i).symm (x i), funext fun i ↦ ((e i).apply_symm_apply _).symm⟩ hx
private lemma coordSliceRank_mask_le {R ι : Type*} [CommSemiring R] [Fintype ι] [Nonempty ι]
    {X : ι → Type*} [∀ i, Finite (X i)] (mask : ∀ i, X i → R) (T : (∀ i, X i) → R) :
    coordSliceRank R X (fun x ↦ (∏ i : ι, mask i (x i)) * T x) ≤ coordSliceRank R X T := by
  classical
  rcases hasCoordSliceRankAtMost_iff.mp
    ((coordSliceRank_le_iff (R := R) (X := X) (T := T)).mp le_rfl) with ⟨idx, u, v, hTeq⟩
  refine coordSliceRank_le_iff.mpr (hasCoordSliceRankAtMost_iff.mpr
    ⟨idx, fun a xi ↦ mask (idx a) xi * u a xi,
      fun a w ↦ (∏ j : ({idx a}ᶜ : Set ι), mask j.1 (w j)) * v a w, funext fun x ↦ ?_⟩)
  rw [congrFun hTeq x, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hp : (∏ i : ι, mask i (x i)) =
      mask (idx a) (x (idx a)) * ∏ j : ({idx a}ᶜ : Set ι), mask j.1 (x j.1) :=
    (Fintype.prod_eq_mul_prod_subtype_ne (fun i ↦ mask i (x i)) (idx a)).trans
      (congrArg (mask (idx a) (x (idx a)) * ·)
        (Fintype.prod_equiv (Equiv.refl _) _ _ fun _ ↦ rfl))
  rw [hp]; ring
private lemma coordSliceRank_sum_le {R ι α : Type*} [CommSemiring R] [Finite ι] [Nonempty ι]
    {X : ι → Type*} [∀ i, Finite (X i)] (s : Finset α) (F : α → (∀ i, X i) → R) :
    coordSliceRank R X (∑ a ∈ s, F a) ≤ ∑ a ∈ s, coordSliceRank R X (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (coordSliceRank_add_le (F a) (∑ b ∈ s, F b)).trans (Nat.add_le_add_left ih _)
private lemma card_le_mul_coordSliceRank_of_isAntichain {K ι α : Type*} [Field K] [Finite ι]
    [Nonempty ι] {X : ι → Type*} [∀ i, Finite (X i)] [∀ i, LinearOrder (X i)]
    {T : (∀ i, X i) → K} (hanti : IsAntichain (· ≤ ·) (Function.support T)) (S : Finset α)
    (emb : α → ∀ i, X i) (hmem : ∀ s ∈ S, emb s ∈ Function.support T) (B : ℕ)
    (hB : ∀ (i : ι) (v : X i), (S.filter fun s ↦ emb s i = v).card ≤ B) :
    S.card ≤ B * coordSliceRank K X T := by
  classical
  cases nonempty_fintype ι; have : ∀ i, Fintype (X i) := fun i ↦ Fintype.ofFinite (X i)
  rcases hasCoordSliceRankAtMost_iff_sum_le.mp
    ((coordSliceRank_le_iff (R := K) (X := X) (T := T)).mp le_rfl) with ⟨cnt, hcnt, u, v, hT⟩
  let Φ (i) : (X i → K) →ₗ[K] (Fin (cnt i) → K) :=
    ⟨⟨fun f j ↦ ∑ y, f y * u i j y, fun _ _ ↦ by ext j; simp [add_mul, Finset.sum_add_distrib]⟩,
      fun _ _ ↦ by ext j; simp [mul_assoc, Finset.mul_sum]⟩
  let P (i) := Finset.univ.filter fun p ↦ ∃ f ∈ LinearMap.ker (Φ i), f p ≠ 0 ∧ ∀ y < p, f y = 0
  let Q (i) := Finset.univ \ P i
  have hQ_le (i : ι) : (Q i).card ≤ cnt i := by
    let res : LinearMap.ker (Φ i) →ₗ[K] (P i → K) :=
      ⟨⟨fun f p ↦ f.1 p.1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    have hinj : Function.Injective res := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro f hf; by_contra hf_ne
      obtain ⟨x, hx⟩ : ∃ x, f.1 x ≠ 0 := by
        by_contra hall; push Not at hall; exact hf_ne (Subtype.ext (funext hall))
      let Z := Finset.univ.filter fun z ↦ f.1 z ≠ 0
      let p₀ := Z.min' ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
      have hp₀ : f.1 p₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem Z _)).2
      exact hp₀ (congrFun (LinearMap.mem_ker.mp hf) ⟨p₀, Finset.mem_filter.mpr ⟨by simp, f.1,
        f.2, hp₀, fun y hy ↦ by by_contra h; exact not_le.mpr hy (Finset.min'_le Z y
          (Finset.mem_filter.mpr ⟨by simp, h⟩))⟩⟩)
    have hpiv : Module.finrank K (LinearMap.ker (Φ i)) ≤ (P i).card :=
      (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq
        (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe])
    have hrn := LinearMap.finrank_range_add_finrank_ker (Φ i); rw [Module.finrank_pi] at hrn
    have hran : Module.finrank K (LinearMap.range (Φ i)) ≤ cnt i :=
      (Submodule.finrank_le _).trans_eq
        (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    have hsdiff : (Q i).card + (P i).card = Fintype.card (X i) := by
      simpa [Q] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (P i))
    omega
  have hcov (x) (hx : x ∈ Function.support T) : ∃ i : ι, x i ∈ Q i := by
    by_contra hno; push Not at hno
    have hxP (i) : x i ∈ P i := by
      by_contra h; exact hno i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
    choose f hfU hf_ne hf_lt using fun i ↦ (Finset.mem_filter.mp (hxP i)).2
    have hzero : (∑ z : ∀ i, X i, T z * ∏ i : ι, f i (z i)) = 0 := by
      simp_rw [congrFun hT, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← (splitSlotEquiv X i).sum_comp, Fintype.sum_prod_type]
      have hker : ∑ y : X i, f i y * u i j y = 0 := congrFun (LinearMap.mem_ker.mp (hfU i)) j
      rw [← zero_mul (∑ w : ∀ k : ({i}ᶜ : Set ι), X k.1, v i j w * ∏ k, f k.1 (w k)), ← hker,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_; simp only [splitSlotEquiv, Equiv.coe_fn_mk]
      have hp : (∏ m : ι, f m (extSlot i y w m)) =
          f i y * ∏ k : ({i}ᶜ : Set ι), f k.1 (w k) := by
        rw [prod_compl_singleton' (fun m ↦ f m (extSlot i y w m)) i, extSlot_self]
        exact congrArg (f i y * ·) (Finset.prod_congr rfl fun k _ ↦ by rw [extSlot_ne])
      rw [extSlot_self, show (fun k : ({i}ᶜ : Set ι) ↦ extSlot i y w k.1) = w from
        funext (extSlot_ne i y w), hp]
      ring
    have hsingle : (∑ z : ∀ i, X i, T z * ∏ i : ι, f i (z i)) = T x * ∏ i : ι, f i (x i) := by
      refine Finset.sum_eq_single x (fun z _ hzx ↦ ?_) (by simp); by_contra hzne
      have hfz (i : ι) : f i (z i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hzne) i (Finset.mem_univ i)
      exact hanti hx (Function.mem_support.mpr (left_ne_zero_of_mul hzne)) hzx.symm fun i ↦
        le_of_not_gt fun hlt ↦ hfz i (hf_lt i (z i) hlt)
    exact mul_ne_zero (Function.mem_support.mp hx)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hf_ne i) (hsingle ▸ hzero)
  have hsub : S ⊆ Finset.univ.biUnion fun i : ι ↦
      (Q i).biUnion fun v ↦ S.filter fun s ↦ emb s i = v := fun s hs ↦
    let ⟨i, hi⟩ := hcov (emb s) (hmem s hs)
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_biUnion.mpr ⟨emb s i, hi, Finset.mem_filter.mpr ⟨hs, rfl⟩⟩⟩
  calc S.card ≤ ∑ i : ι, ((Q i).biUnion fun v ↦ S.filter fun s ↦ emb s i = v).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ i : ι, ∑ v ∈ Q i, (S.filter fun s ↦ emb s i = v).card :=
        Finset.sum_le_sum fun i _ ↦ Finset.card_biUnion_le
    _ ≤ ∑ i : ι, ∑ _v ∈ Q i, B := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun v _ ↦ hB i v
    _ = B * ∑ i : ι, (Q i).card := by simp [Finset.mul_sum, mul_comm]
    _ ≤ B * ∑ i : ι, cnt i := Nat.mul_le_mul_left B (Finset.sum_le_sum fun i _ ↦ hQ_le i)
    _ ≤ B * coordSliceRank K X T := Nat.mul_le_mul_left B hcnt
end CoordHelpers

/-! ### Section 1 Example: $3 \times 3 \times 3$ Levi-Civita tensor and contraction obstruction -/

section LeviCivita
/-- The $3 \times 3 \times 3$ Levi-Civita tensor $\epsilon : (\mathrm{Fin}\ 3 \to \mathrm{Fin}\ 3)
\to R$ (`main.tex:138`). -/
noncomputable def leviCivita3 (R : Type*) [Ring R] (x : Fin 3 → Fin 3) : R :=
  if hx : Function.Injective x then
    ((Equiv.Perm.sign (Equiv.ofBijective x (Finite.injective_iff_bijective.mp hx)) : ℤ) : R)
  else 0
theorem leviCivita3_def (R : Type*) [Ring R] : leviCivita3 R = fun x ↦
    if hx : Function.Injective x then
      ((Equiv.Perm.sign (Equiv.ofBijective x (Finite.injective_iff_bijective.mp hx)) : ℤ) : R)
    else 0 := by rfl
theorem leviCivita3_eq_intCast (R : Type*) [Ring R] (x : Fin 3 → Fin 3) :
    leviCivita3 R x = (leviCivita3 ℤ x : R) := by
  by_cases hx : Function.Injective x <;> simp [leviCivita3, hx]
private lemma leviCivita3_int_eq (x y z : Fin 3) : leviCivita3 ℤ ![x, y, z] =
    if (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 1 ∧ y = 2 ∧ z = 0) ∨ (x = 2 ∧ y = 0 ∧ z = 1) then 1
    else if (x = 0 ∧ y = 2 ∧ z = 1) ∨ (x = 2 ∧ y = 1 ∧ z = 0) ∨ (x = 1 ∧ y = 0 ∧ z = 2) then -1
    else 0 := by revert x y z; decide
private lemma leviCivita3_triple {R : Type*} [Ring R] (x y z : Fin 3) : leviCivita3 R ![x, y, z] =
    if (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 1 ∧ y = 2 ∧ z = 0) ∨ (x = 2 ∧ y = 0 ∧ z = 1) then 1
    else if (x = 0 ∧ y = 2 ∧ z = 1) ∨ (x = 2 ∧ y = 1 ∧ z = 0) ∨ (x = 1 ∧ y = 0 ∧ z = 2) then -1
    else 0 := by rw [leviCivita3_eq_intCast R ![x, y, z], leviCivita3_int_eq]; split_ifs <;> simp
@[simp] theorem leviCivita3_012 (R : Type*) [Ring R] : leviCivita3 R ![0, 1, 2] = 1 := by
  simp [leviCivita3_triple]
@[simp] theorem leviCivita3_120 (R : Type*) [Ring R] : leviCivita3 R ![1, 2, 0] = 1 := by
  simp [leviCivita3_triple]
@[simp] theorem leviCivita3_201 (R : Type*) [Ring R] : leviCivita3 R ![2, 0, 1] = 1 := by
  simp [leviCivita3_triple]
@[simp] theorem leviCivita3_021 (R : Type*) [Ring R] : leviCivita3 R ![0, 2, 1] = -1 := by
  simp [leviCivita3_triple]
@[simp] theorem leviCivita3_210 (R : Type*) [Ring R] : leviCivita3 R ![2, 1, 0] = -1 := by
  simp [leviCivita3_triple]
@[simp] theorem leviCivita3_102 (R : Type*) [Ring R] : leviCivita3 R ![1, 0, 2] = -1 := by
  simp [leviCivita3_triple]
theorem leviCivita3_of_not_injective {R : Type*} [Ring R] {x : Fin 3 → Fin 3}
    (hx : ¬ Function.Injective x) : leviCivita3 R x = 0 := by simp [leviCivita3, hx]
theorem leviCivita3_swap23 (R : Type*) [Ring R] (x y z : Fin 3) :
    leviCivita3 R ![x, z, y] = -leviCivita3 R ![x, y, z] := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [leviCivita3_triple]
@[simp] theorem support_leviCivita3 (R : Type*) [Ring R] [Nontrivial R] :
    Function.support (leviCivita3 R) = {x : Fin 3 → Fin 3 | Function.Injective x} := by
  ext x; change leviCivita3 R x ≠ 0 ↔ Function.Injective x
  by_cases hx : Function.Injective x
  · simp only [leviCivita3, hx, ↓reduceDIte, iff_true]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.ofBijective x
      (Finite.injective_iff_bijective.mp hx))) with h | h <;> simp [h, one_ne_zero]
  · simp [leviCivita3, hx]
/-- The support of `leviCivita3 K` is an antichain for the product order (`main.tex:138`). -/
theorem isAntichain_support_leviCivita3 (K : Type*) [Field K] :
    IsAntichain (· ≤ ·) (Function.support (leviCivita3 K)) := by
  rw [support_leviCivita3]
  have hs {x : Fin 3 → Fin 3} (hx : Function.Injective x) : (x 0 : ℕ) + x 1 + x 2 = 3 := by
    simpa [Fin.sum_univ_three, add_assoc] using
      (Equiv.ofBijective x (Finite.injective_iff_bijective.mp hx)).sum_comp fun i : Fin 3 ↦ (i : ℕ)
  intro x hx y hy hne hle; have := hs hx; have := hs hy
  have : (x 0 : ℕ) ≤ y 0 := hle 0; have : (x 1 : ℕ) ≤ y 1 := hle 1; have : (x 2 : ℕ) ≤ y 2 := hle 2
  exact hne (funext fun i ↦ Fin.ext (by fin_cases i <;> dsimp <;> omega))
/-- Over every field $K$, `leviCivita3 K` has slice rank $3$ (`main.tex:138`). -/
theorem coordSliceRank_leviCivita3 (K : Type*) [Field K] :
    coordSliceRank K (fun _ : Fin 3 ↦ Fin 3) (leviCivita3 K) = 3 := by
  refine le_antisymm ((coordSliceRank_le_card 0 (leviCivita3 K)).trans_eq (Fintype.card_fin 3)) ?_
  let P : Finset (Fin 3 → Fin 3) := Finset.univ.filter Function.Injective
  have hle := card_le_mul_coordSliceRank_of_isAntichain (isAntichain_support_leviCivita3 K) P id
    (fun x hx ↦ by rw [support_leviCivita3]; exact (Finset.mem_filter.mp hx).2) 2
    (by decide : ∀ (i v : Fin 3), (P.filter fun x ↦ x i = v).card ≤ 2)
  have hP : P.card = 6 := by decide
  omega
/-- Minimum coordinate-slice cover of `Function.support (leviCivita3 K)` is $3$. -/
theorem minCoordSliceCover_support_leviCivita3 (K : Type*) [Field K] :
    minCoordSliceCover (fun _ : Fin 3 ↦ Fin 3) (Function.support (leviCivita3 K)) = 3 :=
  (coordSliceRank_eq_minCoordSliceCover_of_isAntichain
    (isAntichain_support_leviCivita3 K)).symm.trans (coordSliceRank_leviCivita3 K)
/-- Single-variable contraction $M_h(y, z) = \sum_{x} h(x)\,\epsilon(x, y, z)$ (`main.tex:141`). -/
noncomputable def leviCivitaContract {R : Type*} [CommRing R] (h : Fin 3 → R) :
    Matrix (Fin 3) (Fin 3) R := Matrix.of fun y z ↦ ∑ x : Fin 3, h x * leviCivita3 R ![x, y, z]
theorem leviCivitaContract_apply {R : Type*} [CommRing R] (h : Fin 3 → R) (y z : Fin 3) :
    leviCivitaContract h y z = ∑ x : Fin 3, h x * leviCivita3 R ![x, y, z] := by rfl
/-- Linear map $h \mapsto M_h$ sending $h : \mathrm{Fin}\ 3 \to R$ to `leviCivitaContract h`. -/
noncomputable def leviCivitaContractLinear (R : Type*) [CommRing R] :
    (Fin 3 → R) →ₗ[R] Matrix (Fin 3) (Fin 3) R :=
  { toFun := leviCivitaContract
    map_add' := fun _ _ ↦ by ext; simp [leviCivitaContract_apply, add_mul, Finset.sum_add_distrib]
    map_smul' := fun _ _ ↦ by ext; simp [leviCivitaContract_apply, mul_assoc, Finset.mul_sum] }
@[simp] theorem leviCivitaContractLinear_apply {R : Type*} [CommRing R] (h : Fin 3 → R) :
    leviCivitaContractLinear R h = leviCivitaContract h := by rfl
/-- Skew-symmetry $M_h^\top = -M_h$ of `leviCivitaContract h` (`main.tex:142`). -/
theorem leviCivitaContract_transpose {R : Type*} [CommRing R] (h : Fin 3 → R) :
    (leviCivitaContract h)ᵀ = -leviCivitaContract h := by
  ext y z; simp only [Matrix.transpose_apply, Matrix.neg_apply, leviCivitaContract_apply,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [leviCivita3_swap23, mul_neg]
/-- Alternating diagonal property $M_h(y, y) = 0$ over every commutative ring. -/
@[simp] theorem leviCivitaContract_diag {R : Type*} [CommRing R] (h : Fin 3 → R) (y : Fin 3) :
    leviCivitaContract h y y = 0 := by
  rw [leviCivitaContract_apply]; exact Finset.sum_eq_zero fun x _ ↦ by
    rw [leviCivita3_of_not_injective (fun hi ↦ absurd (@hi 1 2 rfl) (by decide)), mul_zero]
private lemma leviCivitaContract_cyc {R : Type*} [CommRing R] (h : Fin 3 → R) (i : Fin 3) :
    leviCivitaContract h (i + 1) (i + 2) = h i ∧ leviCivitaContract h (i + 2) (i + 1) = -h i := by
  fin_cases i <;> refine ⟨?_, ?_⟩ <;>
    (rw [leviCivitaContract_apply, Fin.sum_univ_three]; simp [leviCivita3_triple])
/-- Every $h : \mathrm{Fin}\ 3 \to R$ lies in the kernel of `leviCivitaContract h`. -/
@[simp] theorem leviCivitaContract_mulVec_self {R : Type*} [CommRing R] (h : Fin 3 → R) :
    leviCivitaContract h *ᵥ h = 0 := by
  have c0 := leviCivitaContract_cyc h 0; have c1 := leviCivitaContract_cyc h 1
  have c2 := leviCivitaContract_cyc h 2; dsimp at c0 c1 c2; ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, c0.1, c0.2, c1.1, c1.2, c2.1, c2.2] <;>
    ring
@[simp] theorem leviCivitaContract_zero {R : Type*} [CommRing R] :
    leviCivitaContract (0 : Fin 3 → R) = 0 := map_zero (leviCivitaContractLinear R)
theorem leviCivitaContract_rank_of_eq_zero {K : Type*} [Field K] {h : Fin 3 → K} (hh : h = 0) :
    (leviCivitaContract h).rank = 0 := by subst hh; simp
/-- Over every field $K$, `leviCivitaContract h` has rank at most $2$ (`main.tex:142`). -/
theorem leviCivitaContract_rank_le_two {K : Type*} [Field K] (h : Fin 3 → K) :
    (leviCivitaContract h).rank ≤ 2 := by
  by_cases hh : h = 0
  · rw [leviCivitaContract_rank_of_eq_zero hh]; omega
  · rw [Matrix.rank]
    have hrn := LinearMap.finrank_range_add_finrank_ker (leviCivitaContract h).mulVecLin
    rw [Module.finrank_fin_fun] at hrn
    have hne : LinearMap.ker (leviCivitaContract h).mulVecLin ≠ ⊥ := fun hb ↦ hh <| by
      have hm : h ∈ LinearMap.ker (leviCivitaContract h).mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, leviCivitaContract_mulVec_self]
      rwa [hb, Submodule.mem_bot] at hm
    have := Submodule.finrank_eq_zero.not.mpr hne; omega
/-- Over every field $K$ (including $\mathrm{char}(K) = 2$), `leviCivitaContract h` has exact rank
$2$ whenever $h \ne 0$ (`main.tex:142, 150`). -/
theorem leviCivitaContract_rank_of_ne_zero {K : Type*} [Field K] {h : Fin 3 → K} (hh : h ≠ 0) :
    (leviCivitaContract h).rank = 2 := by
  refine le_antisymm (leviCivitaContract_rank_le_two h) ?_; rw [Matrix.rank]
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, h i ≠ 0 := by
    by_contra hall; push Not at hall; exact hh (funext hall)
  let A := leviCivitaContract h
  let u₁ : Fin 3 → K := Pi.single (i + 2) 1; let u₂ : Fin 3 → K := Pi.single (i + 1) 1
  let w : Fin 2 → LinearMap.range A.mulVecLin := ![⟨A *ᵥ u₁, u₁, rfl⟩, ⟨A *ᵥ u₂, u₂, rfl⟩]
  have hli : LinearIndependent K w := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    have hg' : g 0 • (A *ᵥ u₁) + g 1 • (A *ᵥ u₂) = 0 := by
      simpa [w, Fin.sum_univ_two] using congrArg Subtype.val hg
    have p := congrFun hg' (i + 1); have q := congrFun hg' (i + 2)
    have hp' : g 0 * leviCivitaContract h (i + 1) (i + 2) +
        g 1 * leviCivitaContract h (i + 1) (i + 1) = 0 := by
      simpa [A, u₁, u₂, Matrix.mulVec, dotProduct, Pi.single_apply] using p
    have hq' : g 0 * leviCivitaContract h (i + 2) (i + 2) +
        g 1 * leviCivitaContract h (i + 2) (i + 1) = 0 := by
      simpa [A, u₁, u₂, Matrix.mulVec, dotProduct, Pi.single_apply] using q
    rw [(leviCivitaContract_cyc h i).1, leviCivitaContract_diag, mul_zero, add_zero] at hp'
    rw [leviCivitaContract_diag, mul_zero, zero_add, (leviCivitaContract_cyc h i).2] at hq'
    intro j; fin_cases j
    · exact (mul_eq_zero.mp hp').resolve_right hi
    · exact (mul_eq_zero.mp hq').resolve_right (neg_ne_zero.mpr hi)
  simpa using hli.fintype_card_le_finrank
/-- Block equivalence $(\sum_{q : \mathrm{Fin}\ m} \mathrm{Fin}\ 3) \simeq \mathrm{Fin}\ (3m)$. -/
def finBlockEquiv (m : ℕ) : (Σ _ : Fin m, Fin 3) ≃ Fin (3 * m) :=
  (Equiv.sigmaEquivProd (Fin m) (Fin 3)).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm m 3)))
@[simp] theorem finBlockEquiv_val {m : ℕ} (q : Fin m) (c : Fin 3) :
    (finBlockEquiv m ⟨q, c⟩ : ℕ) = (c : ℕ) + 3 * (q : ℕ) := by rfl
/-- The $m$-fold direct sum $\epsilon^{\oplus m}$ on $\mathrm{Fin}\ (3m)$ (`main.tex:144`). -/
noncomputable def leviCivitaDirectSum (R : Type*) [Ring R] (m : ℕ)
    (x : Fin 3 → Fin (3 * m)) : R :=
  coordIndexedDirectSum (fun _ : Fin m ↦ leviCivita3 R) (fun i ↦ (finBlockEquiv m).symm (x i))
/-- Over every field $K$, the $m$-fold direct sum of `leviCivita3 K` has slice rank $3m$
(`main.tex:152`). -/
theorem coordSliceRank_coordIndexedDirectSum_leviCivita3 (K : Type*) [Field K] (m : ℕ) :
    coordSliceRank K (fun _ : Fin 3 ↦ Σ _ : Fin m, Fin 3)
      (coordIndexedDirectSum (fun _ : Fin m ↦ leviCivita3 K)) = 3 * m := by
  let e (i : Fin 3) : (Σ _ : Fin m, Fin 3) ≃ Fin (3 * m) :=
    (if i = 2 then ⟨fun s ↦ ⟨s.1.rev, s.2⟩, fun s ↦ ⟨s.1.rev, s.2⟩,
      fun s ↦ Sigma.ext (Fin.rev_rev s.1) (heq_of_eq rfl),
      fun s ↦ Sigma.ext (Fin.rev_rev s.1) (heq_of_eq rfl)⟩ else Equiv.refl _).trans
      (finBlockEquiv m)
  let T_ord : (Fin 3 → Fin (3 * m)) → K := fun z ↦
    coordIndexedDirectSum (fun _ : Fin m ↦ leviCivita3 K) (fun i ↦ (e i).symm (z i))
  rw [coordSliceRank_reindex (fun i ↦ (e i).symm)]
  change coordSliceRank K (fun _ : Fin 3 ↦ Fin (3 * m)) T_ord = 3 * m
  have hsupp {z : Fin 3 → Fin (3 * m)} (hne : z ∈ Function.support T_ord) :
      ∃ (q : Fin m) (x : Fin 3 → Fin 3), Function.Injective x ∧ z = fun i ↦ e i ⟨q, x i⟩ := by
    let s (i : Fin 3) := (e i).symm (z i)
    have hs01 : (s 0).1 = (s 1).1 := by
      by_contra h; exact hne (coordIndexedDirectSum_of_mixed _ (i₁ := 0) (i₂ := 1) h)
    have hs12 : (s 1).1 = (s 2).1 := by
      by_contra h; exact hne (coordIndexedDirectSum_of_mixed _ (i₁ := 1) (i₂ := 2) h)
    have hsq : (fun i ↦ (e i).symm (z i)) = fun i ↦ ⟨(s 0).1, (s i).2⟩ := funext fun i ↦ by
      fin_cases i <;> [rfl; exact Sigma.ext hs01.symm (heq_of_eq rfl);
        exact Sigma.ext (hs01.trans hs12).symm (heq_of_eq rfl)]
    have hm : (fun i ↦ (s i).2) ∈ Function.support (leviCivita3 K) :=
      Function.mem_support.mpr (by simpa [T_ord, hsq] using Function.mem_support.mp hne)
    rw [support_leviCivita3] at hm
    exact ⟨(s 0).1, fun i ↦ (s i).2, hm,
      funext fun i ↦ by rw [← (e i).apply_symm_apply (z i), congrFun hsq i]⟩
  have hanti : IsAntichain (· ≤ ·) (Function.support T_ord) := fun z₁ hz₁ z₂ hz₂ hne hle ↦ by
    rcases hsupp hz₁ with ⟨q₁, x₁, hx₁, rfl⟩; rcases hsupp hz₂ with ⟨q₂, x₂, hx₂, rfl⟩
    have h0 : (x₁ 0 : ℕ) + 3 * q₁ ≤ (x₂ 0 : ℕ) + 3 * q₂ := by
      simpa [e] using Fin.le_iff_val_le_val.mp (hle 0)
    have h1 : (x₁ 1 : ℕ) + 3 * q₁ ≤ (x₂ 1 : ℕ) + 3 * q₂ := by
      simpa [e] using Fin.le_iff_val_le_val.mp (hle 1)
    have h2 : (x₁ 2 : ℕ) + 3 * (m - (q₁ + 1)) ≤ (x₂ 2 : ℕ) + 3 * (m - (q₂ + 1)) := by
      simpa [e, Fin.val_rev] using Fin.le_iff_val_le_val.mp (hle 2)
    have := q₁.2; have := q₂.2; have := (x₁ 0).2; have := (x₂ 0).2
    have := (x₁ 1).2; have := (x₂ 1).2; have := (x₁ 2).2; have := (x₂ 2).2
    obtain rfl : q₁ = q₂ := Fin.ext (by omega)
    have hx_le (i : Fin 3) : x₁ i ≤ x₂ i :=
      Fin.le_iff_val_le_val.mpr (by fin_cases i <;> dsimp <;> omega)
    have hx_eq : x₁ = x₂ := by
      by_contra hnx; exact isAntichain_support_leviCivita3 K
        (by rwa [support_leviCivita3]) (by rwa [support_leviCivita3]) hnx hx_le
    subst hx_eq; exact hne rfl
  refine le_antisymm ((coordSliceRank_le_card 0 T_ord).trans_eq (Fintype.card_fin _)) ?_
  let P : Finset (Fin 3 → Fin 3) := Finset.univ.filter Function.Injective
  have hP : P.card = 6 := by decide
  have hsP : ∀ (i c : Fin 3), (P.filter fun x ↦ x i = c).card = 2 := by decide
  let S : Finset (Fin m × (Fin 3 → Fin 3)) := Finset.univ ×ˢ P
  have hle := card_le_mul_coordSliceRank_of_isAntichain hanti S (fun qx i ↦ e i ⟨qx.1, qx.2 i⟩)
    (fun qx hqx ↦ Function.mem_support.mpr (by
      simp only [T_ord, Equiv.symm_apply_apply, coordIndexedDirectSum_same]
      have hm : qx.2 ∈ Function.support (leviCivita3 K) := by
        rw [support_leviCivita3]; exact (Finset.mem_filter.mp (Finset.mem_product.mp hqx).2).2
      exact hm)) 2 fun ia v ↦ by
    let sc := (e ia).symm v
    have hsub : (S.filter fun qx ↦ e ia ⟨qx.1, qx.2 ia⟩ = v) ⊆
        ({sc.1} : Finset (Fin m)) ×ˢ (P.filter fun x ↦ x ia = sc.2) := fun qx hqx ↦ by
      rcases Finset.mem_filter.mp hqx with ⟨hqxS, hval⟩
      rcases Sigma.mk.inj_iff.mp ((Equiv.symm_apply_apply (e ia) _).symm.trans
        (congrArg (e ia).symm hval)) with ⟨h1, h2⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h1,
        Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hqxS).2, eq_of_heq h2⟩⟩
    exact (Finset.card_le_card hsub).trans_eq
      (by rw [Finset.card_product, Finset.card_singleton, one_mul, hsP])
  have hS : S.card = 6 * m := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, hP, mul_comm]
  omega
/-- Over every field $K$, `leviCivitaDirectSum K m` has slice rank $3m$ (`main.tex:152`). -/
theorem coordSliceRank_leviCivitaDirectSum (K : Type*) [Field K] (m : ℕ) :
    coordSliceRank K (fun _ : Fin 3 ↦ Fin (3 * m)) (leviCivitaDirectSum K m) = 3 * m :=
  ((coordSliceRank_reindex (fun _ ↦ finBlockEquiv m) (leviCivitaDirectSum K m)).trans
    (congrArg (coordSliceRank K _) (funext fun y ↦ by simp [leviCivitaDirectSum]))).trans
    (coordSliceRank_coordIndexedDirectSum_leviCivita3 K m)
/-- Single-variable contraction matrix $M_h(y, z) = \sum_x h(x)\,T(x, y, z)$ (`main.tex:147`). -/
noncomputable def leviCivitaDirectSumContract {K : Type*} [CommRing K] {m : ℕ}
    (h : Fin m × Fin 3 → K) : Matrix (Fin m × Fin 3) (Fin m × Fin 3) K :=
  Matrix.of fun y z ↦ ∑ x : Fin m × Fin 3,
    h x * coordIndexedDirectSum (fun _ : Fin m ↦ leviCivita3 K)
      (Fin.cases ⟨x.1, x.2⟩ (Fin.cases ⟨y.1, y.2⟩ (Fin.cases ⟨z.1, z.2⟩ finZeroElim)))
private lemma leviCivitaDirectSumContract_apply_block {K : Type*} [CommRing K] {m : ℕ}
    (h : Fin m × Fin 3 → K) (y z : Fin m × Fin 3) :
    leviCivitaDirectSumContract h y z =
      if y.1 = z.1 then leviCivitaContract (fun c ↦ h (y.1, c)) y.2 z.2 else 0 := by
  change (∑ x : Fin m × Fin 3, _) = _; split_ifs with hyz
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single y.1, leviCivitaContract_apply]
    · refine Finset.sum_congr rfl fun c _ ↦ congrArg (h (y.1, c) * ·) ?_
      have hpt : (Fin.cases (⟨y.1, c⟩ : Σ _ : Fin m, Fin 3)
          (Fin.cases ⟨y.1, y.2⟩ (Fin.cases ⟨z.1, z.2⟩ finZeroElim))) =
          fun i ↦ ⟨y.1, ![c, y.2, z.2] i⟩ :=
        funext fun i ↦ by fin_cases i <;> [rfl; rfl; exact Sigma.ext hyz.symm (heq_of_eq rfl)]
      rw [hpt, coordIndexedDirectSum_same]
    · intro q _ hqy; exact Finset.sum_eq_zero fun c _ ↦ by
        rw [coordIndexedDirectSum_of_mixed _ (i₁ := 0) (i₂ := 1) hqy, mul_zero]
    · intro habs; exact absurd (Finset.mem_univ y.1) habs
  · exact Finset.sum_eq_zero fun x _ ↦ by
      rw [coordIndexedDirectSum_of_mixed _ (i₁ := 1) (i₂ := 2) hyz, mul_zero]
/-- Contraction-rank formula (`main.tex:150`): rank equals twice the active-block count. -/
theorem leviCivitaDirectSumContract_rank {K : Type*} [Field K] [DecidableEq K] {m : ℕ}
    (h : Fin m × Fin 3 → K) :
    (leviCivitaDirectSumContract h).rank =
      2 * (Finset.univ.filter fun q : Fin m ↦ (fun c : Fin 3 ↦ h (q, c)) ≠ 0).card := by
  let M := leviCivitaDirectSumContract h
  let Mq (q : Fin m) := leviCivitaContract (fun c ↦ h (q, c))
  let cur : (Fin m × Fin 3 → K) ≃ₗ[K] (∀ q : Fin m, Fin 3 → K) :=
    { toFun := fun v q c ↦ v (q, c), invFun := fun f p ↦ f p.1 p.2, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hmul (v : Fin m × Fin 3 → K) (q : Fin m) : cur (M *ᵥ v) q = Mq q *ᵥ (cur v q) := by
    ext c₁; change (∑ p : Fin m × Fin 3, leviCivitaDirectSumContract h (q, c₁) p * v p) =
      ∑ c₂ : Fin 3, Mq q c₁ c₂ * v (q, c₂)
    simp_rw [leviCivitaDirectSumContract_apply_block]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single q]
    · exact Finset.sum_congr rfl fun c₂ _ ↦ by simp [Mq]
    · intro q' _ hq'; exact Finset.sum_eq_zero fun c₂ _ ↦ by simp [Ne.symm hq']
    · intro habs; exact absurd (Finset.mem_univ q) habs
  let iso : LinearMap.range M.mulVecLin ≃ₗ[K] ∀ q : Fin m, LinearMap.range (Mq q).mulVecLin :=
    { toFun := fun w q ↦ ⟨cur w.1 q, let ⟨v, hv⟩ := w.2; ⟨cur v q, hv ▸ (hmul v q).symm⟩⟩
      invFun := fun g ↦ ⟨cur.symm (fun q ↦ (g q).1), ⟨cur.symm (fun q ↦ (g q).2.choose),
        cur.injective <| funext fun q ↦ (hmul _ q).trans (g q).2.choose_spec⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun w ↦ Subtype.ext (cur.symm_apply_apply w.1)
      right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
  have hrk_sum : M.rank = ∑ q : Fin m, (Mq q).rank := by
    rw [Matrix.rank, iso.finrank_eq, Module.finrank_pi_fintype]; rfl
  have hterm (q : Fin m) : (Mq q).rank = if (fun c : Fin 3 ↦ h (q, c)) ≠ 0 then 2 else 0 := by
    by_cases hq : (fun c : Fin 3 ↦ h (q, c)) = 0 <;>
      simp [Mq, hq, leviCivitaContract_rank_of_ne_zero]
  rw [hrk_sum]; simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    smul_eq_mul, mul_comm]
/-- Standard basis vector $e_i$ (`i < r ≤ 3 * m`) on `Fin m × Fin 3` ordered block-by-block. -/
def blockStdBasis (K : Type*) [Semiring K] {m r : ℕ} (hr : r ≤ 3 * m) (i : Fin r) :
    Fin m × Fin 3 → K :=
  Pi.single ((Equiv.sigmaEquivProd (Fin m) (Fin 3))
    ((finBlockEquiv m).symm ⟨i.1, i.2.trans_le hr⟩)) 1
/-- Standard-basis contraction obstruction (`main.tex:150-151`). -/
theorem leviCivitaDirectSumContract_rank_le_of_ortho_stdBasis {K : Type*} [Field K] {m r : ℕ}
    (hr : r ≤ 3 * m) {h : Fin m × Fin 3 → K}
    (hortho : ∀ i : Fin r, ∑ x : Fin m × Fin 3, h x * blockStdBasis K hr i x = 0) :
    (leviCivitaDirectSumContract h).rank ≤ 2 * (m - r / 3) := by
  classical
  rw [leviCivitaDirectSumContract_rank]
  have hzero_first (q : Fin m) (hq : (q : ℕ) < r / 3) : (fun c : Fin 3 ↦ h (q, c)) = 0 := by
    ext c; have hc := c.2; let idx : Fin r := ⟨(c : ℕ) + 3 * (q : ℕ), by omega⟩
    have hpt : (Equiv.sigmaEquivProd (Fin m) (Fin 3))
        ((finBlockEquiv m).symm ⟨idx.1, idx.2.trans_le hr⟩) = (q, c) := by
      have hval : (⟨idx.1, idx.2.trans_le hr⟩ : Fin (3 * m)) = finBlockEquiv m ⟨q, c⟩ := rfl
      rw [hval, Equiv.symm_apply_apply]; rfl
    have ho := hortho idx; simp only [blockStdBasis, hpt, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at ho; exact ho
  have hsub : (Finset.univ.filter fun q : Fin m ↦ (fun c : Fin 3 ↦ h (q, c)) ≠ 0) ⊆
      (Finset.univ : Finset (Fin (m - r / 3))).image
        fun t ↦ ⟨t.1 + r / 3, by have := t.2; omega⟩ := fun q hq ↦ by
    rcases Finset.mem_filter.mp hq with ⟨_, hne⟩
    have hge : r / 3 ≤ (q : ℕ) := le_of_not_gt fun hlt ↦ hne (hzero_first q hlt)
    exact Finset.mem_image.mpr ⟨⟨(q : ℕ) - r / 3, by have := q.2; omega⟩, Finset.mem_univ _,
      Fin.ext (Nat.sub_add_cancel hge)⟩
  exact Nat.mul_le_mul_left 2
    ((Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Fintype.card_fin _)))
/-- Symmetric contraction bounds imply only $4(r + s + t) \ge 9m$ (`main.tex:150`). -/
theorem symmetric_contraction_bound_shortfall :
    (∀ m k : ℕ, 2 * ((3 * k) / 3) + 3 * k + 3 * k ≥ 2 * m → 4 * (3 * k + 3 * k + 3 * k) ≥ 9 * m) ∧
      (2 * ((3 : ℕ) / 3) + 3 + 3 ≥ 2 * 4 ∧ 3 + 3 + 3 < 3 * 4) :=
  ⟨fun _ _ _ ↦ by omega, by omega⟩
end LeviCivita

/-! ### Section 1 Remark: Non-triviality of the $3 \times 3$ alternating matrix space -/

section AlternatingMatrixSpace
/-- Submodule of $m \times n$ matrices whose rows all lie in $U \le (n \to R)$. -/
def matrixRowSubspace (R : Type*) [Semiring R] (m : Type*) {n : Type*}
    (U : Submodule R (n → R)) : Submodule R (Matrix m n R) :=
  ⟨⟨⟨{A | ∀ i : m, A i ∈ U}, fun hA hB i ↦ U.add_mem (hA i) (hB i)⟩, fun _ ↦ U.zero_mem⟩,
    fun c _ hA i ↦ U.smul_mem c (hA i)⟩
@[simp] theorem mem_matrixRowSubspace_iff {R : Type*} [Semiring R] {m n : Type*}
    {U : Submodule R (n → R)} {A : Matrix m n R} :
    A ∈ matrixRowSubspace R m U ↔ ∀ i : m, A i ∈ U := Iff.rfl
/-- Submodule of $m \times n$ matrices whose columns all lie in $V \le (m \to R)$. -/
def matrixColSubspace (R : Type*) [Semiring R] {m : Type*} (n : Type*)
    (V : Submodule R (m → R)) : Submodule R (Matrix m n R) :=
  ⟨⟨⟨{A | ∀ j : n, (fun i ↦ A i j) ∈ V}, fun hA hB j ↦ V.add_mem (hA j) (hB j)⟩,
    fun _ ↦ V.zero_mem⟩, fun c _ hA j ↦ V.smul_mem c (hA j)⟩
@[simp] theorem mem_matrixColSubspace_iff {R : Type*} [Semiring R] {m n : Type*}
    {V : Submodule R (m → R)} {A : Matrix m n R} :
    A ∈ matrixColSubspace R n V ↔ ∀ j : n, (fun i ↦ A i j) ∈ V := Iff.rfl
/-- Triviality predicate for rank-$\le r$ matrix subspaces (`main.tex:156`). -/
def IsTrivialLowRankMatrixSubspace (K : Type*) [Field K] {m n : Type*}
    (r : ℕ) (Z : Submodule K (Matrix m n K)) : Prop :=
  ∃ (U : Submodule K (n → K)) (V : Submodule K (m → K)),
    Module.Finite K U ∧ Module.Finite K V ∧ Module.finrank K U + Module.finrank K V ≤ r ∧
      Z ≤ matrixRowSubspace K m U ⊔ matrixColSubspace K n V
theorem isTrivialLowRankMatrixSubspace_def (K : Type*) [Field K] {m n : Type*}
    (r : ℕ) (Z : Submodule K (Matrix m n K)) :
    IsTrivialLowRankMatrixSubspace K r Z =
      (∃ (U : Submodule K (n → K)) (V : Submodule K (m → K)),
        Module.Finite K U ∧ Module.Finite K V ∧ Module.finrank K U + Module.finrank K V ≤ r ∧
          Z ≤ matrixRowSubspace K m U ⊔ matrixColSubspace K n V) := by rfl
@[grind =] theorem isTrivialLowRankMatrixSubspace_iff (K : Type*) [Field K] {m n : Type*}
    (r : ℕ) (Z : Submodule K (Matrix m n K)) :
    IsTrivialLowRankMatrixSubspace K r Z ↔
      ∃ (U : Submodule K (n → K)) (V : Submodule K (m → K)),
        Module.Finite K U ∧ Module.Finite K V ∧ Module.finrank K U + Module.finrank K V ≤ r ∧
          Z ≤ matrixRowSubspace K m U ⊔ matrixColSubspace K n V := by rfl
/-- The $3$-dimensional space of $3 \times 3$ alternating matrices over $K$ (`main.tex:156`). -/
noncomputable def leviCivitaMatrixSubspace (K : Type*) [Field K] :
    Submodule K (Matrix (Fin 3) (Fin 3) K) := LinearMap.range (leviCivitaContractLinear K)
theorem rank_le_two_of_mem_leviCivitaMatrixSubspace {K : Type*} [Field K]
    {A : Matrix (Fin 3) (Fin 3) K} (hA : A ∈ leviCivitaMatrixSubspace K) : A.rank ≤ 2 := by
  rcases hA with ⟨h, rfl⟩; exact leviCivitaContract_rank_le_two h
theorem finrank_leviCivitaMatrixSubspace (K : Type*) [Field K] :
    Module.finrank K (leviCivitaMatrixSubspace K) = 3 := by
  have hinj : Function.LeftInverse (fun M (i : Fin 3) ↦ M (i + 1) (i + 2))
      (leviCivitaContractLinear K) := fun h ↦ funext fun i ↦ (leviCivitaContract_cyc h i).1
  rw [leviCivitaMatrixSubspace, LinearMap.finrank_range_of_inj hinj.injective,
    Module.finrank_fin_fun]
private lemma exists_dotOrtho_subspace {K : Type*} [Field K] (U : Submodule K (Fin 3 → K)) :
    ∃ U' : Submodule K (Fin 3 → K), 3 ≤ Module.finrank K U + Module.finrank K U' ∧
      ∀ y ∈ U', ∀ u ∈ U, u ⬝ᵥ y = 0 := by
  let b := Module.finBasis K U
  let Φ : (Fin 3 → K) →ₗ[K] (Fin (Module.finrank K U) → K) :=
    ⟨⟨fun y a ↦ (b a).1 ⬝ᵥ y, fun _ _ ↦ by ext; simp [dotProduct_add]⟩,
      fun _ _ ↦ by ext; simp [dotProduct_smul]⟩
  refine ⟨LinearMap.ker Φ, ?_, fun y hy u hu ↦ ?_⟩
  · have hrn := LinearMap.finrank_range_add_finrank_ker Φ; rw [Module.finrank_fin_fun] at hrn
    have hran : Module.finrank K (LinearMap.range Φ) ≤ Module.finrank K U :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun K)
    omega
  · have hrepr : (↑(∑ a, b.repr ⟨u, hu⟩ a • b a) : Fin 3 → K) = u :=
      congrArg Subtype.val (b.sum_repr ⟨u, hu⟩)
    rw [← hrepr]
    simp only [Submodule.coe_sum]; rw [sum_dotProduct]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have h0 : (b a).1 ⬝ᵥ y = 0 := congrFun (LinearMap.mem_ker.mp hy) a
    change (b.repr ⟨u, hu⟩ a • (b a).1) ⬝ᵥ y = 0; rw [smul_dotProduct, h0, smul_zero]
private lemma exists_ne_zero_and_notMem_span {K : Type*} [Field K]
    {W₁ W₂ : Submodule K (Fin 3 → K)} (h₁ : 1 ≤ Module.finrank K W₁)
    (h₂ : 2 ≤ Module.finrank K W₂) : ∃ y ∈ W₁, y ≠ 0 ∧ ∃ x ∈ W₂, x ∉ K ∙ y := by
  obtain ⟨y, hyW, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot : W₁ = ⊥ ↦ by rw [hbot, finrank_bot] at h₁; omega)
  refine ⟨y, hyW, hy0, by
    by_contra hall; push Not at hall
    have hspan : Module.finrank K (K ∙ y) ≤ 1 := (finrank_span_singleton hy0).le
    have hmono := Submodule.finrank_mono (s := W₂) (t := K ∙ y) hall; omega⟩
/-- **Remark (`main.tex:155-157`)**: `leviCivitaMatrixSubspace K` is not trivial over any field. -/
theorem not_isTrivialLowRankMatrixSubspace_leviCivita (K : Type*) [Field K] :
    ¬ IsTrivialLowRankMatrixSubspace K 2 (leviCivitaMatrixSubspace K) := by
  rintro ⟨U, V, _, _, hdim, hsub⟩
  obtain ⟨U', hU', hoU⟩ := exists_dotOrtho_subspace U
  obtain ⟨V', hV', hoV⟩ := exists_dotOrtho_subspace V
  have hpair : ∃ x ∈ V', ∃ y ∈ U', y ≠ 0 ∧ x ∉ K ∙ y := by
    by_cases hV2 : 2 ≤ Module.finrank K V'
    · obtain ⟨y, hy, hy0, x, hx, hxny⟩ :=
        exists_ne_zero_and_notMem_span (W₁ := U') (W₂ := V') (by omega) hV2
      exact ⟨x, hx, y, hy, hy0, hxny⟩
    · obtain ⟨x, hx, hx0, y, hy, hynx⟩ :=
        exists_ne_zero_and_notMem_span (W₁ := V') (W₂ := U') (by omega) (by omega)
      refine ⟨x, hx, y, hy, fun hr ↦ hynx (hr ▸ Submodule.zero_mem _), fun hxy ↦ ?_⟩
      rcases Submodule.mem_span_singleton.mp hxy with ⟨c, rfl⟩
      have hc : c ≠ 0 := fun hc0 ↦ hx0 (by simp [hc0])
      exact hynx (Submodule.mem_span_singleton.mpr ⟨c⁻¹, inv_smul_smul₀ hc y⟩)
  rcases hpair with ⟨x, hxV, y, hyU, hy0, hxny⟩
  have hvanish (h : Fin 3 → K) : x ⬝ᵥ (leviCivitaContract h *ᵥ y) = 0 := by
    rcases Submodule.mem_sup.mp (hsub ⟨h, rfl⟩) with ⟨A, hA, B, hB, hAB⟩
    change A + B = leviCivitaContract h at hAB; rw [← hAB, Matrix.add_mulVec, dotProduct_add]
    have hAy : A *ᵥ y = 0 := funext fun i ↦ hoU y hyU (A i) (hA i)
    have hxB0 : x ᵥ* B = 0 := funext fun j ↦ by
      simpa [Matrix.vecMul, dotProduct_comm] using hoV x hxV (fun i ↦ B i j) (hB j)
    rw [hAy, dotProduct_zero, zero_add, Matrix.dotProduct_mulVec, hxB0, zero_dotProduct]
  have heval (h : Fin 3 → K) : h 2 * (x 0 * y 1 - x 1 * y 0) + h 1 * (x 2 * y 0 - x 0 * y 2) +
      h 0 * (x 1 * y 2 - x 2 * y 1) = 0 := by
    have hv := hvanish h; have c0 := leviCivitaContract_cyc h 0
    have c1 := leviCivitaContract_cyc h 1; have c2 := leviCivitaContract_cyc h 2; dsimp at c0 c1 c2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, leviCivitaContract_diag,
      c0.1, c0.2, c1.1, c1.2, c2.1, c2.2] at hv; linear_combination hv
  have heq0 : x 1 * y 2 = x 2 * y 1 := sub_eq_zero.mp (by simpa using heval ![1, 0, 0])
  have heq1 : x 0 * y 2 = x 2 * y 0 := (sub_eq_zero.mp (by simpa using heval ![0, 1, 0])).symm
  have heq2 : x 0 * y 1 = x 1 * y 0 := sub_eq_zero.mp (by simpa using heval ![0, 0, 1])
  obtain ⟨i₀, hyi₀⟩ : ∃ i₀ : Fin 3, y i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hy0 (funext hall)
  refine hxny (Submodule.mem_span_singleton.mpr ⟨x i₀ * (y i₀)⁻¹, funext fun j ↦ ?_⟩)
  have hcross : x j * y i₀ = x i₀ * y j := by
    fin_cases i₀ <;> fin_cases j
    · rfl
    · exact heq2.symm
    · exact heq1.symm
    · exact heq2
    · rfl
    · exact heq0.symm
    · exact heq1
    · exact heq0
    · rfl
  simp only [Pi.smul_apply, smul_eq_mul]
  calc x i₀ * (y i₀)⁻¹ * y j = x i₀ * y j * (y i₀)⁻¹ := by ring
    _ = x j * y i₀ * (y i₀)⁻¹ := by rw [← hcross]
    _ = x j := by rw [mul_assoc, mul_inv_cancel₀ hyi₀, mul_one]
theorem leviCivitaMatrixSubspace_ne_row_sup_col {K : Type*} [Field K]
    (U V : Submodule K (Fin 3 → K)) (hdim : Module.finrank K U + Module.finrank K V ≤ 2) :
    leviCivitaMatrixSubspace K ≠ matrixRowSubspace K (Fin 3) U ⊔ matrixColSubspace K (Fin 3) V :=
  fun heq ↦ not_isTrivialLowRankMatrixSubspace_leviCivita K
    ⟨U, V, inferInstance, inferInstance, hdim, le_of_eq heq⟩
end AlternatingMatrixSpace

/-! ### Section 4: Non-multiplicativity of slice rank under Kronecker product -/

section KroneckerNonMultiplicativity
private lemma coordSliceRank_diag3 (K : Type*) [Field K] (n : ℕ) :
    coordSliceRank K (fun _ : Fin 3 ↦ Fin n)
      (fun y ↦ if y 0 = y 1 ∧ y 1 = y 2 then 1 else 0) = n := by
  let D : (Fin 3 → Fin n) → K := fun y ↦ if y 0 = y 1 ∧ y 1 = (y 2).rev then 1 else 0
  let e (i : Fin 3) : Fin n ≃ Fin n :=
    if i = 2 then ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ else Equiv.refl _
  have hre := coordSliceRank_reindex e
    (fun y : Fin 3 → Fin n ↦ if y 0 = y 1 ∧ y 1 = y 2 then (1 : K) else 0)
  have hD : (fun y : Fin 3 → Fin n ↦
      if e 0 (y 0) = e 1 (y 1) ∧ e 1 (y 1) = e 2 (y 2) then (1 : K) else 0) = D :=
    funext fun y ↦ by simp [e, D]
  rw [hre, hD]; refine le_antisymm ((coordSliceRank_le_card 0 D).trans_eq (Fintype.card_fin n)) ?_
  have hanti : IsAntichain (· ≤ ·) (Function.support D) := fun x hx y hy hne hle ↦ by
    have hx' : x 0 = x 1 ∧ x 1 = (x 2).rev := by by_contra hc; exact hx (by simp [D, hc])
    have hy' : y 0 = y 1 ∧ y 1 = (y 2).rev := by by_contra hc; exact hy (by simp [D, hc])
    have h0 : (x 0 : ℕ) ≤ y 0 := hle 0
    have h2 : ((x 2).rev : ℕ) ≥ (y 2).rev := Fin.rev_le_rev.mpr (hle 2)
    have h0eq : x 0 = y 0 := Fin.ext (by
      have := congrArg Fin.val (hx'.1.trans hx'.2); have := congrArg Fin.val (hy'.1.trans hy'.2)
      dsimp at *; omega)
    have h1eq : x 1 = y 1 := hx'.1.symm.trans (h0eq.trans hy'.1)
    have h2eq : x 2 = y 2 := Fin.rev_inj.mp (hx'.2.symm.trans (h1eq.trans hy'.2))
    exact hne (funext fun i ↦ by fin_cases i <;> assumption)
  let emb (t : Fin n) : Fin 3 → Fin n := ![t, t, t.rev]
  have hle := card_le_mul_coordSliceRank_of_isAntichain hanti (Finset.univ : Finset (Fin n)) emb
    (fun t _ ↦ Function.mem_support.mpr (by simp [D, emb, Fin.rev_rev])) 1 fun ia v ↦ by
    have hs : (Finset.univ.filter fun t : Fin n ↦ emb t ia = v) ⊆
        {if ia = 2 then v.rev else v} := fun t ht ↦ Finset.mem_singleton.mpr <| by
      have hv := (Finset.mem_filter.mp ht).2
      fin_cases ia <;> dsimp [emb] at hv ⊢
      · exact hv
      · exact hv
      · rw [← hv, Fin.rev_rev]
    exact (Finset.card_le_card hs).trans (by simp)
  simpa using hle
/-- The $n \times n$ matrix multiplication tensor $\mathrm{MatMul}_n$ (`main.tex:857`). -/
def matMulTensor (K : Type*) [Semiring K] (n : ℕ) (p : Fin 3 → Fin n × Fin n) : K :=
  if (p 0).2 = (p 1).1 ∧ (p 1).2 = (p 2).1 ∧ (p 2).2 = (p 0).1 then 1 else 0
theorem matMulTensor_def (K : Type*) [Semiring K] (n : ℕ) : matMulTensor K n = fun p ↦
    if (p 0).2 = (p 1).1 ∧ (p 1).2 = (p 2).1 ∧ (p 2).2 = (p 0).1 then 1 else 0 := by rfl
@[simp] theorem matMulTensor_apply (K : Type*) [Semiring K] (n : ℕ) (p : Fin 3 → Fin n × Fin n) :
    matMulTensor K n p =
      if (p 0).2 = (p 1).1 ∧ (p 1).2 = (p 2).1 ∧ (p 2).2 = (p 0).1 then 1 else 0 := by rfl
private structure MatMulSlot (rev : Bool) (n : ℕ) where pair : Fin n × Fin n deriving DecidableEq
private instance instFiniteMatMulSlot (b : Bool) (n : ℕ) : Finite (MatMulSlot b n) :=
  Finite.of_equiv (Fin n × Fin n) ⟨MatMulSlot.mk, MatMulSlot.pair, fun _ ↦ rfl, fun _ ↦ rfl⟩
private def mmKey {b : Bool} {n : ℕ} (u : MatMulSlot b n) : ℤ ×ₗ ℤ :=
  toLex ((u.pair.1 : ℤ) - u.pair.2, if b then -(u.pair.1 : ℤ) else u.pair.1)
private instance instLinearOrderMatMulSlot (b : Bool) (n : ℕ) : LinearOrder (MatMulSlot b n) :=
  LinearOrder.lift' mmKey fun u v h ↦ by
    dsimp only [mmKey] at h
    rcases Prod.mk.inj (ofLex.injective h) with ⟨h1, h2⟩
    have hfst : u.pair.1 = v.pair.1 := by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2
      · exact Fin.ext (by omega)
      · exact Fin.ext (by omega)
    have hsnd : u.pair.2 = v.pair.2 := Fin.ext (by
      have h1' : (u.pair.1 : ℤ) - u.pair.2 = (v.pair.1 : ℤ) - v.pair.2 := h1
      have hfeq : (u.pair.1 : ℤ) = (v.pair.1 : ℤ) := congrArg (Nat.cast ∘ Fin.val) hfst
      omega)
    cases u; cases v; exact congrArg MatMulSlot.mk (Prod.ext hfst hsnd)
private abbrev mmSlotFam (n : ℕ) (i : Fin 3) : Type := MatMulSlot (decide (i = 2)) n
/-- Over every field $K$, `matMulTensor K n` has slice rank $n^2$ (`main.tex:857`). -/
theorem coordSliceRank_matMulTensor (K : Type*) [Field K] (n : ℕ) :
    coordSliceRank K (fun _ : Fin 3 ↦ Fin n × Fin n) (matMulTensor K n) = n ^ 2 := by
  have hub : coordSliceRank K (fun _ : Fin 3 ↦ Fin n × Fin n) (matMulTensor K n) ≤ n ^ 2 :=
    (coordSliceRank_le_card 0 (matMulTensor K n)).trans_eq (by simp [sq])
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.eq_zero_of_le_zero hub
  · refine le_antisymm hub ?_
    let e (i : Fin 3) : mmSlotFam n i ≃ Fin n × Fin n :=
      ⟨MatMulSlot.pair, MatMulSlot.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [coordSliceRank_reindex e]
    let T' : (∀ i : Fin 3, mmSlotFam n i) → K := fun y ↦ matMulTensor K n (fun i ↦ e i (y i))
    change n ^ 2 ≤ coordSliceRank K (mmSlotFam n) T'
    have hanti : IsAntichain (· ≤ ·) (Function.support T') := fun x hx y hy hne hle ↦ by
      have hx' : (x 0).pair.2 = (x 1).pair.1 ∧ (x 1).pair.2 = (x 2).pair.1 ∧
          (x 2).pair.2 = (x 0).pair.1 := by
        by_contra hc; exact hx (by simp [T', e, matMulTensor_apply, hc])
      have hy' : (y 0).pair.2 = (y 1).pair.1 ∧ (y 1).pair.2 = (y 2).pair.1 ∧
          (y 2).pair.2 = (y 0).pair.1 := by
        by_contra hc; exact hy (by simp [T', e, matMulTensor_apply, hc])
      have h0 : ((x 0).pair.1 : ℤ) - (x 0).pair.2 < (y 0).pair.1 - (y 0).pair.2 ∨
          ((x 0).pair.1 : ℤ) - (x 0).pair.2 = (y 0).pair.1 - (y 0).pair.2 ∧
            ((x 0).pair.1 : ℤ) ≤ (y 0).pair.1 := by
        simpa [mmKey] using Prod.Lex.toLex_le_toLex.mp (hle 0 : mmKey (x 0) ≤ mmKey (y 0))
      have h1 : ((x 1).pair.1 : ℤ) - (x 1).pair.2 < (y 1).pair.1 - (y 1).pair.2 ∨
          ((x 1).pair.1 : ℤ) - (x 1).pair.2 = (y 1).pair.1 - (y 1).pair.2 ∧
            ((x 1).pair.1 : ℤ) ≤ (y 1).pair.1 := by
        simpa [mmKey] using Prod.Lex.toLex_le_toLex.mp (hle 1 : mmKey (x 1) ≤ mmKey (y 1))
      have h2 : ((x 2).pair.1 : ℤ) - (x 2).pair.2 < (y 2).pair.1 - (y 2).pair.2 ∨
          ((x 2).pair.1 : ℤ) - (x 2).pair.2 = (y 2).pair.1 - (y 2).pair.2 ∧
            ((y 2).pair.1 : ℤ) ≤ (x 2).pair.1 := by
        simpa [mmKey] using Prod.Lex.toLex_le_toLex.mp (hle 2 : mmKey (x 2) ≤ mmKey (y 2))
      rw [hx'.1, hy'.1] at h0; rw [hx'.2.1, hy'.2.1] at h1; rw [hx'.2.2, hy'.2.2] at h2
      have hi : (x 0).pair.1 = (y 0).pair.1 := Fin.ext (by omega)
      have hj : (x 1).pair.1 = (y 1).pair.1 := Fin.ext (by omega)
      have hk : (x 2).pair.1 = (y 2).pair.1 := Fin.ext (by omega)
      refine hne (funext fun a ↦ (e a).injective ?_); fin_cases a
      · exact Prod.ext hi (hx'.1.trans (hj.trans hy'.1.symm))
      · exact Prod.ext hj (hx'.2.1.trans (hk.trans hy'.2.1.symm))
      · exact Prod.ext hk (hx'.2.2.trans (hi.trans hy'.2.2.symm))
    let S : Finset (Fin n × Fin n × Fin n) := Finset.univ
    let emb (t : Fin n × Fin n × Fin n) (i : Fin 3) : mmSlotFam n i :=
      ⟨match i with | 0 => (t.1, t.2.1) | 1 => (t.2.1, t.2.2) | 2 => (t.2.2, t.1)⟩
    have hle := card_le_mul_coordSliceRank_of_isAntichain hanti S emb
      (fun t _ ↦ Function.mem_support.mpr (by simp [T', e, emb, one_ne_zero])) n fun ia v ↦ by
      fin_cases ia
      · have hs : (S.filter fun t ↦ emb t ((fun i : Fin 3 ↦ i) ⟨0, by decide⟩) = v) ⊆
            (Finset.univ : Finset (Fin n)).image fun k ↦ (v.pair.1, v.pair.2, k) := fun t ht ↦ by
          have hv := congrArg MatMulSlot.pair (Finset.mem_filter.mp ht).2
          exact Finset.mem_image.mpr ⟨t.2.2, Finset.mem_univ _,
            Prod.ext (congrArg Prod.fst hv).symm (Prod.ext (congrArg Prod.snd hv).symm rfl)⟩
        simpa [Finset.card_univ, Fintype.card_fin] using
          (Finset.card_le_card hs).trans Finset.card_image_le
      · have hs : (S.filter fun t ↦ emb t ((fun i : Fin 3 ↦ i) ⟨1, by decide⟩) = v) ⊆
            (Finset.univ : Finset (Fin n)).image fun i ↦ (i, v.pair.1, v.pair.2) := fun t ht ↦ by
          have hv := congrArg MatMulSlot.pair (Finset.mem_filter.mp ht).2
          exact Finset.mem_image.mpr ⟨t.1, Finset.mem_univ _,
            Prod.ext rfl (Prod.ext (congrArg Prod.fst hv).symm (congrArg Prod.snd hv).symm)⟩
        simpa [Finset.card_univ, Fintype.card_fin] using
          (Finset.card_le_card hs).trans Finset.card_image_le
      · have hs : (S.filter fun t ↦ emb t ((fun i : Fin 3 ↦ i) ⟨2, by decide⟩) = v) ⊆
            (Finset.univ : Finset (Fin n)).image fun j ↦ (v.pair.2, j, v.pair.1) := fun t ht ↦ by
          have hv := congrArg MatMulSlot.pair (Finset.mem_filter.mp ht).2
          exact Finset.mem_image.mpr ⟨t.2.1, Finset.mem_univ _,
            Prod.ext (congrArg Prod.snd hv).symm (Prod.ext rfl (congrArg Prod.fst hv).symm)⟩
        simpa [Finset.card_univ, Fintype.card_fin] using
          (Finset.card_le_card hs).trans Finset.card_image_le
    have hScard : S.card = n * n ^ 2 := by simp [S, sq]
    rw [hScard] at hle; exact Nat.le_of_mul_le_mul_left hle hn
/-- Directional slice-rank-$1$ tensor $\delta_{x, 0}\,\delta_{y, z}$ (`main.tex:857`). -/
def dirSliceTensor0 (K : Type*) [Semiring K] (n : ℕ) (p : Fin 3 → Fin n) : K :=
  if (p 0 : ℕ) = 0 ∧ p 1 = p 2 then 1 else 0
/-- Directional slice-rank-$1$ tensor $\delta_{y, 0}\,\delta_{x, z}$ (`main.tex:857`). -/
def dirSliceTensor1 (K : Type*) [Semiring K] (n : ℕ) (p : Fin 3 → Fin n) : K :=
  if (p 1 : ℕ) = 0 ∧ p 0 = p 2 then 1 else 0
/-- Directional slice-rank-$1$ tensor $\delta_{z, 0}\,\delta_{x, y}$ (`main.tex:857`). -/
def dirSliceTensor2 (K : Type*) [Semiring K] (n : ℕ) (p : Fin 3 → Fin n) : K :=
  if (p 2 : ℕ) = 0 ∧ p 0 = p 1 then 1 else 0
theorem coordSliceRank_dirSliceTensor0 (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    coordSliceRank K (fun _ : Fin 3 ↦ Fin n) (dirSliceTensor0 K n) = 1 := by
  let z₀ : Fin n := ⟨0, hn⟩
  have h1 : HasCoordSliceRankAtMost K (fun _ : Fin 3 ↦ Fin n) 1 (dirSliceTensor0 K n) := by
    rw [hasCoordSliceRankAtMost_iff]
    refine ⟨fun _ ↦ 0, fun _ x ↦ if (x : ℕ) = 0 then 1 else 0,
      fun _ w ↦ if w ⟨1, by simp⟩ = w ⟨2, by simp⟩ then 1 else 0, funext fun p ↦ ?_⟩
    rw [Finset.univ_unique]; dsimp only [Fin.default_eq_zero]
    simp only [Finset.sum_singleton, dirSliceTensor0]; split_ifs <;> simp_all
  refine le_antisymm (coordSliceRank_le_iff.mpr h1)
    (Nat.pos_of_ne_zero (coordSliceRank_eq_zero_iff.not.mpr fun h ↦ ?_))
  have hz := congrFun h (fun _ : Fin 3 ↦ z₀)
  simp [dirSliceTensor0, z₀] at hz
theorem coordSliceRank_dirSliceTensor1 (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    coordSliceRank K (fun _ : Fin 3 ↦ Fin n) (dirSliceTensor1 K n) = 1 := by
  let z₀ : Fin n := ⟨0, hn⟩
  have h1 : HasCoordSliceRankAtMost K (fun _ : Fin 3 ↦ Fin n) 1 (dirSliceTensor1 K n) := by
    rw [hasCoordSliceRankAtMost_iff]
    refine ⟨fun _ ↦ 1, fun _ y ↦ if (y : ℕ) = 0 then 1 else 0,
      fun _ w ↦ if w ⟨0, by simp⟩ = w ⟨2, by simp⟩ then 1 else 0, funext fun p ↦ ?_⟩
    rw [Finset.univ_unique]; dsimp only [Fin.default_eq_zero]
    simp only [Finset.sum_singleton, dirSliceTensor1]; split_ifs <;> simp_all
  refine le_antisymm (coordSliceRank_le_iff.mpr h1)
    (Nat.pos_of_ne_zero (coordSliceRank_eq_zero_iff.not.mpr fun h ↦ ?_))
  have hz := congrFun h (fun _ : Fin 3 ↦ z₀)
  simp [dirSliceTensor1, z₀] at hz
theorem coordSliceRank_dirSliceTensor2 (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    coordSliceRank K (fun _ : Fin 3 ↦ Fin n) (dirSliceTensor2 K n) = 1 := by
  let z₀ : Fin n := ⟨0, hn⟩
  have h1 : HasCoordSliceRankAtMost K (fun _ : Fin 3 ↦ Fin n) 1 (dirSliceTensor2 K n) := by
    rw [hasCoordSliceRankAtMost_iff]
    refine ⟨fun _ ↦ 2, fun _ z ↦ if (z : ℕ) = 0 then 1 else 0,
      fun _ w ↦ if w ⟨0, by simp⟩ = w ⟨1, by simp⟩ then 1 else 0, funext fun p ↦ ?_⟩
    rw [Finset.univ_unique]; dsimp only [Fin.default_eq_zero]
    simp only [Finset.sum_singleton, dirSliceTensor2]; split_ifs <;> simp_all
  refine le_antisymm (coordSliceRank_le_iff.mpr h1)
    (Nat.pos_of_ne_zero (coordSliceRank_eq_zero_iff.not.mpr fun h ↦ ?_))
  have hz := congrFun h (fun _ : Fin 3 ↦ z₀)
  simp [dirSliceTensor2, z₀] at hz
/-- Three-fold Kronecker product of `dirSliceTensor0/1/2` has slice rank $n^2$ (`main.tex:857`). -/
theorem coordSliceRank_kronecker_three_dirSliceTensor (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    coordSliceRank K (fun _ : Fin 3 ↦ (Fin n × Fin n) × Fin n)
      (coordKronecker (coordKronecker (dirSliceTensor0 K n) (dirSliceTensor1 K n))
        (dirSliceTensor2 K n)) = n ^ 2 := by
  let z₀ : Fin n := ⟨0, hn⟩
  let f : Fin 3 → Fin n × Fin n → (Fin n × Fin n) × Fin n
    | 0 => fun ij ↦ ((z₀, ij.1), ij.2) | 1 => fun jk ↦ ((jk.2, z₀), jk.1)
    | 2 => fun ki ↦ ((ki.1, ki.2), z₀)
  have hf (a : Fin 3) : Function.Injective (f a) := fun u v h ↦ by
    fin_cases a <;> simp [f] at h <;> exact Prod.ext (by tauto) (by tauto)
  rw [coordSliceRank_zeroExtend_eq f hf (S := matMulTensor K n)]
  · exact coordSliceRank_matMulTensor K n
  · intro y; simp only [coordKronecker_apply, dirSliceTensor0, dirSliceTensor1, dirSliceTensor2,
      matMulTensor_apply, f, z₀]; split_ifs <;> simp_all [and_comm]
  · intro x hx; simp only [coordKronecker_apply, dirSliceTensor0, dirSliceTensor1, dirSliceTensor2]
    by_cases hc : ((x 0).1.1 : ℕ) = 0 ∧ ((x 1).1.2 : ℕ) = 0 ∧ ((x 2).2 : ℕ) = 0
    · refine absurd ⟨Fin.cases ((x 0).1.2, (x 0).2) (Fin.cases ((x 1).2, (x 1).1.1)
        (Fin.cases ((x 2).1.1, (x 2).1.2) finZeroElim)), funext fun a ↦ ?_⟩ hx
      fin_cases a
      · exact Prod.ext (Prod.ext (Fin.ext hc.1) rfl) rfl
      · exact Prod.ext (Prod.ext rfl (Fin.ext hc.2.1)) rfl
      · exact Prod.ext rfl (Fin.ext hc.2.2)
    · split_ifs <;> simp_all
/-- Pairwise Kronecker product `coordKronecker (dirSliceTensor0 K n) (dirSliceTensor1 K n)` has
slice rank $n$ for $1 \le n$ (`main.tex:857`). -/
theorem coordSliceRank_kronecker_dirSliceTensor01 (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    coordSliceRank K (fun _ : Fin 3 ↦ Fin n × Fin n)
      (coordKronecker (dirSliceTensor0 K n) (dirSliceTensor1 K n)) = n := by
  let T01 := coordKronecker (dirSliceTensor0 K n) (dirSliceTensor1 K n)
  refine le_antisymm ?_ ?_
  · refine coordSliceRank_le_iff.mpr (hasCoordSliceRankAtMost_iff.mpr
      ⟨fun _ ↦ 0, fun a x ↦ if (x.1 : ℕ) = 0 ∧ x.2 = a then 1 else 0, fun a w ↦
        if ((w ⟨1, by simp⟩).2 : ℕ) = 0 ∧ (w ⟨1, by simp⟩).1 = (w ⟨2, by simp⟩).1 ∧
          (w ⟨2, by simp⟩).2 = a then 1 else 0, funext fun p ↦ ?_⟩)
    rw [Finset.sum_eq_single (p 0).2]
    · simp only [coordKronecker_apply, dirSliceTensor0, dirSliceTensor1]; split_ifs <;> simp_all
    · intro a _ ha; simp [Ne.symm ha]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · let mask : Fin 3 → Fin n × Fin n → K
      | 0 => fun _ ↦ 1 | 1 => fun _ ↦ 1 | 2 => fun xy ↦ if xy.1 = xy.2 then 1 else 0
    let z₀ : Fin n := ⟨0, hn⟩
    let f : Fin 3 → Fin n → Fin n × Fin n
      | 0 => fun t ↦ (z₀, t) | 1 => fun t ↦ (t, z₀) | 2 => fun t ↦ (t, t)
    have hf (a : Fin 3) : Function.Injective (f a) := fun u v h ↦ by
      fin_cases a <;> [exact (Prod.mk.inj h).2; exact (Prod.mk.inj h).1; exact (Prod.mk.inj h).1]
    have heq := coordSliceRank_zeroExtend_eq f hf
      (T := fun p ↦ (∏ i : Fin 3, mask i (p i)) * T01 p)
      (S := fun y : Fin 3 → Fin n ↦ if y 0 = y 1 ∧ y 1 = y 2 then 1 else 0)
      (fun y ↦ by
        simp only [Fin.prod_univ_three, mask, T01, coordKronecker_apply, dirSliceTensor0,
          dirSliceTensor1, f, z₀]; split_ifs <;> simp_all)
      (fun x hx ↦ by
        simp only [Fin.prod_univ_three, mask, T01, coordKronecker_apply, dirSliceTensor0,
          dirSliceTensor1]
        by_cases hc : ((x 0).1 : ℕ) = 0 ∧ ((x 1).2 : ℕ) = 0 ∧ (x 2).1 = (x 2).2
        · refine absurd ⟨![(x 0).2, (x 1).1, (x 2).1], funext fun a ↦ ?_⟩ hx; fin_cases a
          · exact Prod.ext (Fin.ext hc.1) rfl
          · exact Prod.ext rfl (Fin.ext hc.2.1)
          · exact Prod.ext rfl hc.2.2.symm
        · by_cases h2 : (x 2).1 = (x 2).2
          · simp only [h2, ↓reduceIte, mul_one, one_mul]
            split_ifs with h0 h1
            · exact absurd ⟨h0.1, h1.1, h2⟩ hc
            · simp
            · simp
            · simp
          · simp [h2])
    exact (coordSliceRank_diag3 K n).symm.trans_le (heq ▸ coordSliceRank_mask_le mask T01)
/-- Super-multiplicativity witness (`main.tex:857`): for $2 \le n$, $\sigma(S \boxtimes T) > 1$. -/
theorem coordSliceRank_kronecker_dirSliceTensor01_gt (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    coordSliceRank K (fun _ : Fin 3 ↦ Fin n) (dirSliceTensor0 K n) *
      coordSliceRank K (fun _ : Fin 3 ↦ Fin n) (dirSliceTensor1 K n) <
    coordSliceRank K (fun _ : Fin 3 ↦ Fin n × Fin n)
      (coordKronecker (dirSliceTensor0 K n) (dirSliceTensor1 K n)) := by
  have hn1 : 1 ≤ n := by omega
  rw [coordSliceRank_dirSliceTensor0 K hn1, coordSliceRank_dirSliceTensor1 K hn1,
    coordSliceRank_kronecker_dirSliceTensor01 K hn1]; omega
/-- Characteristic function $\mathbf{1}_{x + y + z = 0}$ on $\mathbb{F}_3^3$ (`main.tex:857`). -/
def zeroSumIndicator3 (p : Fin 3 → ZMod 3) : ZMod 3 :=
  if p 0 + p 1 + p 2 = 0 then 1 else 0
/-- Over $\mathbb{F}_3$, `zeroSumIndicator3` has slice rank $3$ (`main.tex:857`). -/
theorem coordSliceRank_zeroSumIndicator3 :
    coordSliceRank (ZMod 3) (fun _ : Fin 3 ↦ ZMod 3) zeroSumIndicator3 = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine le_antisymm ((coordSliceRank_le_card 0 zeroSumIndicator3).trans_eq (ZMod.card 3)) ?_
  by_contra hlt; have hle2 : coordSliceRank (ZMod 3) _ zeroSumIndicator3 ≤ 2 := by omega
  rcases hasCoordSliceRankAtMost_iff_sum_le.mp (coordSliceRank_le_iff.mp hle2) with
    ⟨cnt, hcnt, u, v, hZ⟩
  rw [Fin.sum_univ_three] at hcnt
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, cnt i₀ = 0 := by
    by_contra hall; push Not at hall; have := hall 0; have := hall 1; have := hall 2; omega
  let i₁ := i₀ + 1; let i₂ := i₀ + 2
  have h12 : i₂ ≠ i₁ := by fin_cases i₀ <;> decide
  let pt (a b : ZMod 3) (k : Fin 3) : ZMod 3 := if k = i₁ then a else if k = i₂ then b else 0
  have hpt (c : Fin 3) (a b : ZMod 3) :
      zeroSumIndicator3 (fun k ↦ if k = c + 1 then a else if k = c + 2 then b else 0) =
        if a + b = 0 then 1 else 0 := by fin_cases c <;> fin_cases a <;> fin_cases b <;> rfl
  have hsum3 (f : Fin 3 → ZMod 3) : ∑ i : Fin 3, f i = f i₀ + f i₁ + f i₂ := by
    fin_cases i₀ <;> dsimp [i₁, i₂] <;> simp [Fin.sum_univ_three] <;> ring
  let P : Matrix (ZMod 3) (ZMod 3) (ZMod 3) := Matrix.of fun a b ↦ if a + b = 0 then 1 else 0
  have hPP : P * P = 1 := Matrix.ext fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl
  have hsurj : Function.Surjective P.mulVecLin := fun w ↦
    ⟨P *ᵥ w, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPP, Matrix.one_mulVec]⟩
  have hrk3 : P.rank = 3 := by
    rw [Matrix.rank, (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hsurj)).finrank_eq,
      Module.finrank_fintype_fun_eq_card, ZMod.card 3]
  let L : Matrix (ZMod 3) (Fin (cnt i₁) ⊕ Fin (cnt i₂)) (ZMod 3) := Matrix.of fun a s ↦
    Sum.elim (fun j ↦ u i₁ j a) (fun l ↦ v i₂ l (fun k ↦ if k.1 = i₁ then a else 0)) s
  let R : Matrix (Fin (cnt i₁) ⊕ Fin (cnt i₂)) (ZMod 3) (ZMod 3) := Matrix.of fun s b ↦
    Sum.elim (fun j ↦ v i₁ j (fun k ↦ if k.1 = i₂ then b else 0)) (fun l ↦ u i₂ l b) s
  have hPLR : P = L * R := Matrix.ext fun a b ↦ by
    have hz : zeroSumIndicator3 (pt a b) = _ := congrFun hZ (pt a b)
    have hz0 : ∑ j : Fin (cnt i₀), u i₀ j (pt a b i₀) * v i₀ j (fun k ↦ pt a b k.1) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Fin.elim0 (hi₀ ▸ j)
    rw [hpt i₀ a b, hsum3, hz0, zero_add] at hz
    change (if a + b = 0 then (1 : ZMod 3) else 0) = _
    rw [hz, Matrix.mul_apply, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      (Finset.sum_congr rfl fun l _ ↦ ?_)
    · simp only [L, R, Matrix.of_apply, Sum.elim_inl, pt, ↓reduceIte]
      have harg : (fun k : ({i₁}ᶜ : Set (Fin 3)) ↦ if k.1 = i₁ then a
          else if k.1 = i₂ then b else 0) = fun k ↦ if k.1 = i₂ then b else 0 :=
        funext fun k ↦ by simp [show k.1 ≠ i₁ from k.2]
      rw [harg]
    · simp only [L, R, Matrix.of_apply, Sum.elim_inr, pt, h12, ↓reduceIte]; rw [mul_comm]
      have harg : (fun k : ({i₂}ᶜ : Set (Fin 3)) ↦ if k.1 = i₁ then a
          else if k.1 = i₂ then b else 0) = fun k ↦ if k.1 = i₁ then a else 0 :=
        funext fun k ↦ by by_cases hk1 : k.1 = i₁ <;> simp [hk1, show k.1 ≠ i₂ from k.2]
      rw [harg]
  have hrk_le : P.rank ≤ cnt i₁ + cnt i₂ := by
    rw [hPLR, Matrix.rank, Matrix.mulVecLin_mul]
    exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans
      ((LinearMap.finrank_range_le L.mulVecLin).trans
        (by simp [Module.finrank_fintype_fun_eq_card]))
  have h12_le : cnt i₁ + cnt i₂ ≤ 2 := by fin_cases i₀ <;> dsimp [i₁, i₂] <;> omega
  omega
/-- The $n$-th Kronecker power of `zeroSumIndicator3` is $\mathbf{1}_{x + y + z = 0}$
(`main.tex:857`). -/
theorem coordKroneckerPow_zeroSumIndicator3_eq_ite (n : ℕ) (p : Fin 3 → Fin n → ZMod 3) :
    coordKroneckerPow n zeroSumIndicator3 p = if p 0 + p 1 + p 2 = 0 then 1 else 0 := by
  rw [coordKroneckerPow_apply]; split_ifs with h
  · exact Finset.prod_eq_one fun q _ ↦ by
      have hq : p 0 q + p 1 q + p 2 q = 0 := by simpa using congrFun h q
      simp [zeroSumIndicator3, hq]
  · obtain ⟨q, hq⟩ : ∃ q : Fin n, p 0 q + p 1 q + p 2 q ≠ 0 := by
      by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [zeroSumIndicator3, hq])
theorem coordKroneckerPow_zeroSumIndicator3_eq_prod_poly (n : ℕ) (p : Fin 3 → Fin n → ZMod 3) :
    coordKroneckerPow n zeroSumIndicator3 p =
      ∏ q : Fin n, ((1 : ZMod 3) - (p 0 q + p 1 q + p 2 q) ^ 2) := by
  rw [coordKroneckerPow_apply]; refine Finset.prod_congr rfl fun q _ ↦ ?_
  have h1 (u : ZMod 3) : (1 : ZMod 3) - u ^ 2 = if u = 0 then 1 else 0 := by fin_cases u <;> rfl
  rw [h1, zeroSumIndicator3]
private def polyDeg : Fin 3 → Fin 7 → Fin 3
  | 0 => ![0, 2, 0, 0, 1, 1, 0] | 1 => ![0, 0, 2, 0, 1, 0, 1] | 2 => ![0, 0, 0, 2, 0, 1, 1]
private def polyCoeff : Fin 7 → ZMod 3 := ![1, 2, 2, 2, 1, 1, 1]
/-- Polynomial-method upper bound (`main.tex:857`): $\sigma(T^{\boxtimes n}) \le 3 M_n$. -/
theorem coordSliceRank_coordKroneckerPow_zeroSumIndicator3_le (n : ℕ) :
    coordSliceRank (ZMod 3) (fun _ : Fin 3 ↦ Fin n → ZMod 3)
      (coordKroneckerPow n zeroSumIndicator3) ≤ 3 * capSetMonomialCount n := by
  classical
  have hexp (a b c : ZMod 3) : (1 : ZMod 3) - (a + b + c) ^ 2 =
      ∑ s : Fin 7, polyCoeff s * ∏ i : Fin 3, (![a, b, c] i) ^ (polyDeg i s : ℕ) := by
    have h3 : (3 : ZMod 3) = 0 := rfl
    have hring : (1 : ZMod 3) - (a + b + c) ^ 2 =
        1 + 2 * a ^ 2 + 2 * b ^ 2 + 2 * c ^ 2 + a * b + a * c + b * c :=
      sub_eq_zero.mp (by linear_combination -h3 * (a ^ 2 + b ^ 2 + c ^ 2 + a * b + a * c + b * c))
    rw [hring]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_three]
    dsimp [polyCoeff, polyDeg]; ring
  have hdeg_le : ∀ s : Fin 7, ∑ i : Fin 3, (polyDeg i s : ℕ) ≤ 2 := by decide
  let pr (i : Fin 3) (φ : Fin n → Fin 7) (q : Fin n) : Fin 3 := polyDeg i (φ q)
  let dSum (μ : Fin n → Fin 3) : ℕ := ∑ q : Fin n, (μ q : ℕ)
  let idxOf (φ : Fin n → Fin 7) : Fin 3 :=
    if dSum (pr 0 φ) ≤ 2 * n / 3 then 0 else if dSum (pr 1 φ) ≤ 2 * n / 3 then 1 else 2
  have hidx_le (φ : Fin n → Fin 7) : dSum (pr (idxOf φ) φ) ≤ 2 * n / 3 := by
    dsimp only [idxOf]; split_ifs with h0 h1
    · exact h0
    · exact h1
    · have htot : dSum (pr 0 φ) + dSum (pr 1 φ) + dSum (pr 2 φ) ≤ 2 * n := calc
        dSum (pr 0 φ) + dSum (pr 1 φ) + dSum (pr 2 φ) =
            ∑ q : Fin n, ∑ i : Fin 3, (polyDeg i (φ q) : ℕ) := by
          simp only [dSum, pr, Fin.sum_univ_three, ← Finset.sum_add_distrib]
        _ ≤ ∑ _q : Fin n, 2 := Finset.sum_le_sum fun q _ ↦ hdeg_le (φ q)
        _ = 2 * n := by simp [mul_comm]
      omega
  let Mlow : Finset (Fin n → Fin 3) := Finset.univ.filter fun μ ↦ dSum μ ≤ 2 * n / 3
  let eM : Fin (capSetMonomialCount n) ≃ {μ // μ ∈ Mlow} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, capSetMonomialCount_def])).symm
  let mon (μ : Fin n → Fin 3) (x : Fin n → ZMod 3) : ZMod 3 := ∏ q : Fin n, (x q) ^ (μ q : ℕ)
  let cP (φ : Fin n → Fin 7) : ZMod 3 := ∏ q : Fin n, polyCoeff (φ q)
  rw [coordSliceRank_le_iff, hasCoordSliceRankAtMost_iff_sum_le]
  refine ⟨fun _ ↦ capSetMonomialCount n, by simp [mul_comm], fun _ a x ↦ mon (eM a).1 x,
    fun i a w ↦ ∑ φ ∈ Finset.univ.filter (fun φ ↦ idxOf φ = i ∧ pr i φ = (eM a).1),
      cP φ * ∏ j : ({i}ᶜ : Set (Fin 3)), mon (pr j.1 φ) (w j), funext fun p ↦ ?_⟩
  rw [coordKroneckerPow_zeroSumIndicator3_eq_prod_poly]
  have hexp_p : (∏ q : Fin n, ((1 : ZMod 3) - (p 0 q + p 1 q + p 2 q) ^ 2)) =
      ∑ φ : Fin n → Fin 7, cP φ * ∏ i : Fin 3, mon (pr i φ) (p i) := by
    simp_rw [hexp]; rw [Fintype.prod_sum]; refine Finset.sum_congr rfl fun φ _ ↦ ?_
    dsimp only [cP, mon, pr]; rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q _ ↦ congrArg (polyCoeff (φ q) * ·)
      (Finset.prod_congr rfl fun i _ ↦ by fin_cases i <;> rfl)
  rw [hexp_p, ← Finset.sum_fiberwise (Finset.univ : Finset (Fin n → Fin 7)) idxOf]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let S := Finset.univ.filter fun φ : Fin n → Fin 7 ↦ idxOf φ = i
  have hpS : ∀ φ ∈ S, pr i φ ∈ Mlow := fun φ hφ ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hφ).2 ▸ hidx_le φ⟩
  have hsplit (φ : Fin n → Fin 7) : cP φ * (∏ k : Fin 3, mon (pr k φ) (p k)) =
      mon (pr i φ) (p i) * (cP φ * ∏ j : ({i}ᶜ : Set (Fin 3)), mon (pr j.1 φ) (p j.1)) := by
    have hpr : (∏ k : Fin 3, mon (pr k φ) (p k)) =
        mon (pr i φ) (p i) * ∏ j : ({i}ᶜ : Set (Fin 3)), mon (pr j.1 φ) (p j.1) :=
      (Fintype.prod_eq_mul_prod_subtype_ne _ i).trans (congrArg (mon (pr i φ) (p i) * ·)
        (Fintype.prod_equiv (Equiv.refl _) _ _ fun _ ↦ rfl))
    rw [hpr]; ring
  simp_rw [hsplit]; rw [← Finset.sum_fiberwise_of_maps_to hpS, ← Finset.sum_coe_sort Mlow,
    ← Equiv.sum_comp eM]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; simp only [S, Finset.filter_filter]
  exact Finset.sum_congr rfl fun φ hφ ↦ by rw [(Finset.mem_filter.mp hφ).2.2]
/-- Strict sub-multiplicativity at $n = 4$ (`main.tex:857`): $\sigma(T^{\boxtimes 4}) < 3^4$. -/
theorem coordSliceRank_coordKroneckerPow_four_lt :
    coordSliceRank (ZMod 3) (fun _ : Fin 3 ↦ Fin 4 → ZMod 3)
      (coordKroneckerPow 4 zeroSumIndicator3) <
    coordSliceRank (ZMod 3) (fun _ : Fin 3 ↦ ZMod 3) zeroSumIndicator3 ^ 4 := by
  have hm4 : capSetMonomialCount 4 = 15 := by rw [capSetMonomialCount_def]; decide
  have hle := coordSliceRank_coordKroneckerPow_zeroSumIndicator3_le 4
  rw [hm4] at hle; rw [coordSliceRank_zeroSumIndicator3]; omega
/-- Exponential decay (`main.tex:857`): $(\sigma(T^{\boxtimes n}) / 3^n)^{13} \le 3^{13}/3^n$. -/
theorem coordSliceRank_coordKroneckerPow_zeroSumIndicator3_decay (n : ℕ) :
    ((coordSliceRank (ZMod 3) (fun _ : Fin 3 ↦ Fin n → ZMod 3)
      (coordKroneckerPow n zeroSumIndicator3) : ℝ) / (3 : ℝ) ^ n) ^ 13 ≤
      (3 : ℝ) ^ 13 / (3 : ℝ) ^ n := by
  have hle : (coordSliceRank (ZMod 3) (fun _ : Fin 3 ↦ Fin n → ZMod 3)
      (coordKroneckerPow n zeroSumIndicator3) : ℝ) ≤ 3 * (capSetMonomialCount n : ℝ) := by
    exact_mod_cast coordSliceRank_coordKroneckerPow_zeroSumIndicator3_le n
  have hdiv : (coordSliceRank (ZMod 3) (fun _ : Fin 3 ↦ Fin n → ZMod 3)
      (coordKroneckerPow n zeroSumIndicator3) : ℝ) / (3 : ℝ) ^ n ≤
      3 * ((capSetMonomialCount n : ℝ) / (3 : ℝ) ^ n) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hle (by positivity)
  calc ((coordSliceRank (ZMod 3) _ (coordKroneckerPow n zeroSumIndicator3) : ℝ) / (3 : ℝ) ^ n) ^ 13
      ≤ (3 * ((capSetMonomialCount n : ℝ) / (3 : ℝ) ^ n)) ^ 13 :=
        pow_le_pow_left₀ (by positivity) hdiv 13
    _ = (3 : ℝ) ^ 13 * ((capSetMonomialCount n : ℝ) / (3 : ℝ) ^ n) ^ 13 := mul_pow _ _ _
    _ ≤ (3 : ℝ) ^ 13 * (1 / (3 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left (capSetMonomialCount_div_pow_thirteen_le n) (by positivity)
    _ = (3 : ℝ) ^ 13 / (3 : ℝ) ^ n := by ring
end KroneckerNonMultiplicativity

/-! ### Section 4: Block slices, partial block slices, and three-planes covering bounds -/

section BlockSliceCovers
private lemma blockRes_apply {R ι : Type*} [Zero R] {κ : ι → Type*} {X : ∀ i, κ i → Type*}
    (B : Set (∀ i, κ i)) [DecidablePred (· ∈ B)] (T : (∀ i, Σ b : κ i, X i b) → R)
    (x : ∀ i, Σ b : κ i, X i b) :
    coordBlockSubsetRestrict B T x = if (fun i ↦ (x i).1) ∈ B then T x else 0 := by
  by_cases h : (fun i ↦ (x i).1) ∈ B <;> simp [h]
/-- Subsets of partial block slice sets remain partial block slice sets (`main.tex:869`). -/
theorem IsPartialBlockSliceSet.mono {ι : Type*} {κ : ι → Type*} {B' B : Set (∀ i, κ i)}
    (hsub : B' ⊆ B) (hB : IsPartialBlockSliceSet B) : IsPartialBlockSliceSet B' := by
  rcases isPartialBlockSliceSet_iff.mp hB with ⟨h, b₀, hb⟩
  exact isPartialBlockSliceSet_iff.mpr ⟨h, b₀, fun b hb' ↦ hb b (hsub hb')⟩
/-- Sum decomposition across a pairwise-disjoint cover of `blockSupport T`. -/
theorem sum_coordBlockSubsetRestrict_of_disjoint_cover {R ι α : Type*} [AddCommMonoid R]
    [Fintype α] {κ : ι → Type*} {X : ∀ i, κ i → Type*} {B : α → Set (∀ i, κ i)}
    {T : (∀ i, Σ b : κ i, X i b) → R} (hcov : blockSupport T ⊆ ⋃ q, B q)
    (hdisj : Pairwise fun q₁ q₂ ↦ Disjoint (B q₁) (B q₂)) :
    ∑ q : α, coordBlockSubsetRestrict (B q) T = T := by
  classical
  ext x; rw [Finset.sum_apply]; simp_rw [blockRes_apply]
  by_cases hx : T x = 0
  · simp [hx]
  · obtain ⟨q₀, hq₀⟩ := Set.mem_iUnion.mp (hcov (mem_blockSupport_iff.mpr ⟨fun i ↦ (x i).2, hx⟩))
    rw [Finset.sum_eq_single q₀]
    · simp [hq₀]
    · intro q _ hne; simp [Set.disjoint_left.mp (hdisj hne.symm) hq₀]
    · intro habs; exact absurd (Finset.mem_univ q₀) habs
/-- Subadditivity of coordinate slice rank across a pairwise-disjoint block-subset cover. -/
theorem coordSliceRank_le_sum_of_disjoint_blockSubset_cover {R ι α : Type*} [CommSemiring R]
    [Finite ι] [Nonempty ι] [Fintype α] {κ : ι → Type*} [∀ i, Finite (κ i)]
    {X : ∀ i, κ i → Type*} [∀ i b, Finite (X i b)] {B : α → Set (∀ i, κ i)}
    {T : (∀ i, Σ b : κ i, X i b) → R} (hcov : blockSupport T ⊆ ⋃ q, B q)
    (hdisj : Pairwise fun q₁ q₂ ↦ Disjoint (B q₁) (B q₂)) :
    coordSliceRank R (fun i ↦ Σ b : κ i, X i b) T ≤
      ∑ q : α, coordSliceRank R (fun i ↦ Σ b : κ i, X i b) (coordBlockSubsetRestrict (B q) T) := by
  conv_lhs => rw [← sum_coordBlockSubsetRestrict_of_disjoint_cover hcov hdisj]
  exact coordSliceRank_sum_le (R := R) (X := fun i ↦ Σ b : κ i, X i b) Finset.univ
    (fun q ↦ coordBlockSubsetRestrict (B q) T)
/-- Disjointification $B'_q = B_q \setminus \bigcup_{q' < q} B_{q'}$ of a block-set family. -/
def disjointifyBlockCover {ι : Type*} {κ : ι → Type*} {m : ℕ}
    (B : Fin m → Set (∀ i, κ i)) (q : Fin m) : Set (∀ i, κ i) :=
  {b | b ∈ B q ∧ ∀ q' : Fin m, q' < q → b ∉ B q'}
theorem isPartialBlockSliceSet_disjointifyBlockCover {ι : Type*} {κ : ι → Type*} {m : ℕ}
    {B : Fin m → Set (∀ i, κ i)} (hB : ∀ q, IsPartialBlockSliceSet (B q)) (q : Fin m) :
    IsPartialBlockSliceSet (disjointifyBlockCover B q) := (hB q).mono fun _ hb ↦ hb.1
/-- Covering bound for partial block slices via disjointification (`main.tex:869-870`). -/
theorem coordSliceRank_le_sum_of_partialBlockSlice_cover {R ι : Type*} [CommSemiring R]
    [Finite ι] [Nonempty ι] {κ : ι → Type*} [∀ i, Finite (κ i)] {X : ∀ i, κ i → Type*}
    [∀ i b, Finite (X i b)] {m : ℕ} {B : Fin m → Set (∀ i, κ i)}
    {T : (∀ i, Σ b : κ i, X i b) → R} (hcov : blockSupport T ⊆ ⋃ q, B q) :
    coordSliceRank R (fun i ↦ Σ b : κ i, X i b) T ≤
      ∑ q : Fin m, coordSliceRank R (fun i ↦ Σ b : κ i, X i b)
        (coordBlockSubsetRestrict (disjointifyBlockCover B q) T) := by
  refine coordSliceRank_le_sum_of_disjoint_blockSubset_cover (fun b hb ↦ ?_) (fun q₁ q₂ hne ↦ ?_)
  · classical
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (hcov hb)
    let S : Finset (Fin m) := Finset.univ.filter fun q' ↦ b ∈ B q'
    let q₀ := S.min' ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩⟩
    exact Set.mem_iUnion.mpr ⟨q₀, (Finset.mem_filter.mp (Finset.min'_mem S _)).2, fun q' hlt hb' ↦
      not_le.mpr hlt (Finset.min'_le S q' (Finset.mem_filter.mpr ⟨Finset.mem_univ q', hb'⟩))⟩
  · refine Set.disjoint_left.mpr fun b hb₁ hb₂ ↦ ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hb₂.2 q₁ hlt hb₁.1
    · exact hb₁.2 q₂ hgt hb₂.1
private lemma coordBlockSubsetRestrict_sdiff_single_le {R ι α : Type*} [CommSemiring R]
    [Finite ι] [Nonempty ι] {κ : ι → Type*} [∀ i, Finite (κ i)] {X : ∀ i, κ i → Type*}
    [∀ i b, Finite (X i b)] (B : Set (∀ i, κ i)) (s : Finset α) (h : α → ι)
    (b₀ : ∀ a, κ (h a)) (T : (∀ i, Σ b : κ i, X i b) → R) :
    coordSliceRank R (fun i ↦ Σ b : κ i, X i b)
      (coordBlockSubsetRestrict {b | b ∈ B ∧ ∀ a ∈ s, b (h a) ≠ b₀ a} T) ≤
    coordSliceRank R (fun i ↦ Σ b : κ i, X i b) (coordBlockSubsetRestrict B T) := by
  classical
  cases nonempty_fintype ι
  let mask (i : ι) (xi : Σ b : κ i, X i b) : R :=
    if ∀ a ∈ s, ∀ ha : h a = i, ha ▸ b₀ a ≠ xi.1 then 1 else 0
  have heq : coordBlockSubsetRestrict {b | b ∈ B ∧ ∀ a ∈ s, b (h a) ≠ b₀ a} T =
      fun x ↦ (∏ i : ι, mask i (x i)) * coordBlockSubsetRestrict B T x := by
    ext x; simp only [blockRes_apply]
    by_cases hall : ∀ a ∈ s, (x (h a)).1 ≠ b₀ a
    · have hprod : (∏ i : ι, mask i (x i)) = 1 := Finset.prod_eq_one fun i _ ↦ by
        simp only [mask]; split_ifs with hi
        · rfl
        · exfalso; push Not at hi; rcases hi with ⟨a, has, rfl, he⟩; exact hall a has he.symm
      have hmiff : (fun i ↦ (x i).1) ∈ {b | b ∈ B ∧ ∀ a ∈ s, b (h a) ≠ b₀ a} ↔
          (fun i ↦ (x i).1) ∈ B := ⟨fun hm ↦ hm.1, fun hb ↦ ⟨hb, hall⟩⟩
      rw [hprod, one_mul]; simp only [hmiff]
    · push Not at hall; rcases hall with ⟨a₀, ha₀, heq₀⟩
      have hmask0 : mask (h a₀) (x (h a₀)) = 0 := by
        dsimp only [mask]; split_ifs with hi
        · exact False.elim (hi a₀ ha₀ rfl heq₀.symm)
        · rfl
      have hprod : (∏ i : ι, mask i (x i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (h a₀)) hmask0
      have hnm : (fun i ↦ (x i).1) ∉ {b | b ∈ B ∧ ∀ a ∈ s, b (h a) ≠ b₀ a} :=
        fun hm ↦ hm.2 a₀ ha₀ heq₀
      rw [hprod, zero_mul]; simp [hnm]
  rw [heq]; exact coordSliceRank_mask_le mask _
/-- Full-block-slice covering bound (`main.tex:867`). -/
theorem coordSliceRank_le_sum_of_blockSlice_cover {R ι : Type*} [CommSemiring R] [Finite ι]
    [Nonempty ι] {κ : ι → Type*} [∀ i, Finite (κ i)] {X : ∀ i, κ i → Type*}
    [∀ i b, Finite (X i b)] {m : ℕ} (h : Fin m → ι) (b₀ : ∀ q, κ (h q))
    {T : (∀ i, Σ b : κ i, X i b) → R}
    (hcov : blockSupport T ⊆ ⋃ q : Fin m, {b | b (h q) = b₀ q}) :
    coordSliceRank R (fun i ↦ Σ b : κ i, X i b) T ≤
      ∑ q : Fin m, coordSliceRank R _ (coordBlockSlice (h q) (b₀ q) T) := by
  refine (coordSliceRank_le_sum_of_partialBlockSlice_cover hcov).trans
    (Finset.sum_le_sum fun q _ ↦ ?_)
  rw [coordBlockSlice_def]
  have hd : disjointifyBlockCover (fun q' ↦ {b : ∀ i, κ i | b (h q') = b₀ q'}) q =
      {b | b ∈ {b : ∀ i, κ i | b (h q) = b₀ q} ∧
        ∀ q' ∈ Finset.univ.filter (· < q), b (h q') ≠ b₀ q'} := by
    ext b; simp [disjointifyBlockCover]
  rw [hd]; exact coordBlockSubsetRestrict_sdiff_single_le _ _ h b₀ T
/-- Three-planes intersection bound (`main.tex:867`). -/
theorem coordSliceRank_le_of_three_planes_cover {R : Type*} [CommSemiring R] {κ : Fin 3 → Type*}
    [∀ i, Finite (κ i)] {X : ∀ i, κ i → Type*} [∀ i b, Finite (X i b)] (c : ∀ i : Fin 3, κ i)
    {T : (∀ i : Fin 3, Σ b : κ i, X i b) → R}
    (hcov : blockSupport T ⊆ {b | b 0 = c 0} ∪ {b | b 1 = c 1} ∪ {b | b 2 = c 2}) :
    coordSliceRank R (fun i ↦ Σ b : κ i, X i b) T ≤
      coordSliceRank R _ (coordBlockSubsetRestrict {c} T) +
      coordSliceRank R _ (coordBlockSubsetRestrict {b | b 0 = c 0 ∧ b ≠ c} T) +
      coordSliceRank R _ (coordBlockSubsetRestrict {b | b 1 = c 1 ∧ b ≠ c} T) +
      coordSliceRank R _ (coordBlockSubsetRestrict {b | b 2 = c 2 ∧ b ≠ c} T) := by
  classical
  let B₀ : Set (∀ i : Fin 3, κ i) := {c}
  let B₁ : Set (∀ i : Fin 3, κ i) := {b | b 0 = c 0 ∧ b ≠ c}
  let B₂ : Set (∀ i : Fin 3, κ i) := {b | b ∈ {b' : ∀ i, κ i | b' 1 = c 1 ∧ b' ≠ c} ∧
    ∀ a ∈ ({(0 : Fin 3)} : Finset (Fin 3)), b a ≠ c a}
  let B₃ : Set (∀ i : Fin 3, κ i) := {b | b ∈ {b' : ∀ i, κ i | b' 2 = c 2 ∧ b' ≠ c} ∧
    ∀ a ∈ ({0, 1} : Finset (Fin 3)), b a ≠ c a}
  let B : Fin 4 → Set (∀ i : Fin 3, κ i) := ![B₀, B₁, B₂, B₃]
  have hcovB : blockSupport T ⊆ ⋃ q : Fin 4, B q := fun b hb ↦ by
    by_cases hbc : b = c
    · exact Set.mem_iUnion.mpr ⟨0, hbc⟩
    · by_cases hb0 : b 0 = c 0
      · exact Set.mem_iUnion.mpr ⟨1, hb0, hbc⟩
      · by_cases hb1 : b 1 = c 1
        · exact Set.mem_iUnion.mpr ⟨2, ⟨hb1, hbc⟩, fun a ha ↦ (Finset.mem_singleton.mp ha) ▸ hb0⟩
        · have hb2 : b 2 = c 2 := by
            rcases hcov hb with (h0 | h1) | h2
            · exact absurd h0 hb0
            · exact absurd h1 hb1
            · exact h2
          exact Set.mem_iUnion.mpr ⟨3, ⟨hb2, hbc⟩, fun a ha ↦ by
            rcases Finset.mem_insert.mp ha with rfl | ha1 <;>
              [exact hb0; exact (Finset.mem_singleton.mp ha1) ▸ hb1]⟩
  have hdisj : Pairwise fun q₁ q₂ ↦ Disjoint (B q₁) (B q₂) := fun q₁ q₂ hne ↦
    Set.disjoint_left.mpr fun b h₁ h₂ ↦ by
      fin_cases q₁ <;> fin_cases q₂ <;> simp_all [B, B₀, B₁, B₂, B₃]
  have hsum := coordSliceRank_le_sum_of_disjoint_blockSubset_cover hcovB hdisj
  rw [Fin.sum_univ_four] at hsum
  have hb0 : B 0 = {c} := rfl
  have hb1 : B 1 = {b | b 0 = c 0 ∧ b ≠ c} := rfl
  have h2 : coordSliceRank R _ (coordBlockSubsetRestrict (B 2) T) ≤
      coordSliceRank R _ (coordBlockSubsetRestrict {b | b 1 = c 1 ∧ b ≠ c} T) :=
    coordBlockSubsetRestrict_sdiff_single_le {b | b 1 = c 1 ∧ b ≠ c} {0} id c T
  have h3 : coordSliceRank R _ (coordBlockSubsetRestrict (B 3) T) ≤
      coordSliceRank R _ (coordBlockSubsetRestrict {b | b 2 = c 2 ∧ b ≠ c} T) :=
    coordBlockSubsetRestrict_sdiff_single_le {b | b 2 = c 2 ∧ b ≠ c} {0, 1} id c T
  rw [hb0, hb1] at hsum; omega
private def isPuncBlock {r₀ : ℕ} (b : Fin 3 → Fin (3 * r₀ + 1)) : Prop :=
  (b 0 = 0 ∧ b 1 ≠ 0 ∧ b 2 ≠ 0) ∨ (b 0 ≠ 0 ∧ b 1 = 0 ∧ b 2 ≠ 0) ∨ (b 0 ≠ 0 ∧ b 1 ≠ 0 ∧ b 2 = 0)
private lemma isPuncBlock_iff_of_zero {r₀ : ℕ} {b : Fin 3 → Fin (3 * r₀ + 1)} {i : Fin 3}
    (hi : b i = 0) : isPuncBlock b ↔ ∀ k : Fin 3, k ≠ i → b k ≠ 0 := by
  fin_cases i
  · refine ⟨fun h k hk ↦ by fin_cases k <;> simp_all [isPuncBlock],
      fun h ↦ Or.inl ⟨hi, h 1 (by decide), h 2 (by decide)⟩⟩
  · refine ⟨fun h k hk ↦ by fin_cases k <;> simp_all [isPuncBlock],
      fun h ↦ Or.inr (Or.inl ⟨h 0 (by decide), hi, h 2 (by decide)⟩)⟩
  · refine ⟨fun h k hk ↦ by fin_cases k <;> simp_all [isPuncBlock],
      fun h ↦ Or.inr (Or.inr ⟨h 0 (by decide), h 1 (by decide), hi⟩)⟩
/-- Partitioned $3$-tensor witnessing strict improvement of partial block slices
(`main.tex:867`). -/
noncomputable def threePlanesTensor (K : Type*) [Semiring K] (r₀ : ℕ)
    (x : Fin 3 → Σ _ : Fin (3 * r₀ + 1), Fin r₀) : K :=
  let _ := Classical.propDecidable
  if (∀ k : Fin 3, (x k).1 = 0) then
    if (x 0).2 = (x 1).2 ∧ (x 1).2 = (x 2).2 then 1 else 0
  else if isPuncBlock (fun k ↦ (x k).1) ∧ ∀ k : Fin 3, ((x k).2 : ℕ) = 0 then 1 else 0
/-- Strict improvement of partial block slices over full block slices (`main.tex:867`). -/
theorem threePlanesTensor_strict_improvement (K : Type*) [Field K] {r₀ : ℕ} (hr₀ : 2 ≤ r₀) :
    let T := threePlanesTensor K r₀
    let c : Fin 3 → Fin (3 * r₀ + 1) := fun _ ↦ 0
    blockSupport T ⊆ {b | b 0 = c 0} ∪ {b | b 1 = c 1} ∪ {b | b 2 = c 2} ∧
    c ∈ blockSupport T ∧
    coordSliceRank K _ (coordBlockSubsetRestrict {c} T) = r₀ ∧
    (∀ i : Fin 3, coordSliceRank K _ (coordBlockSubsetRestrict {b | b i = c i ∧ b ≠ c} T) = 1) ∧
    coordSliceRank K _ T ≤ r₀ + 3 ∧
    ∀ {m : ℕ} (h : Fin m → Fin 3) (b₀ : Fin m → Fin (3 * r₀ + 1)),
      blockSupport T ⊆ (⋃ q : Fin m, {b | b (h q) = b₀ q}) →
      r₀ + 3 < 3 * r₀ ∧
        3 * r₀ ≤ ∑ q : Fin m, coordSliceRank K _ (coordBlockSlice (h q) (b₀ q) T) := by
  classical
  intro T c; have hz0 : 0 < r₀ := by omega
  have hcov3 : blockSupport T ⊆ {b | b 0 = c 0} ∪ {b | b 1 = c 1} ∪ {b | b 2 = c 2} := by
    intro b hb; rcases mem_blockSupport_iff.mp hb with ⟨y, hne⟩
    by_contra hno; have hall : ∀ k : Fin 3, b k ≠ 0 := fun k hk ↦ by
      fin_cases k <;> [exact hno (Or.inl (Or.inl hk)); exact hno (Or.inl (Or.inr hk));
        exact hno (Or.inr hk)]
    have hna : ¬ ∀ k : Fin 3, b k = 0 := fun ha ↦ hall 0 (ha 0)
    exact hne (by simp [T, threePlanesTensor, isPuncBlock, hna, hall 0, hall 1, hall 2])
  have hc_mem : c ∈ blockSupport T :=
    mem_blockSupport_iff.mpr ⟨fun _ ↦ ⟨0, hz0⟩, by simp [T, c, threePlanesTensor]⟩
  have hrk_inter : coordSliceRank K _ (coordBlockSubsetRestrict {c} T) = r₀ := by
    let f (_ : Fin 3) (y : Fin r₀) : Σ _ : Fin (3 * r₀ + 1), Fin r₀ := ⟨0, y⟩
    have hf (i : Fin 3) : Function.Injective (f i) :=
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have heq := coordSliceRank_zeroExtend_eq f hf (T := coordBlockSubsetRestrict {c} T)
      (S := fun y : Fin 3 → Fin r₀ ↦ if y 0 = y 1 ∧ y 1 = y 2 then 1 else 0)
      (fun y ↦ by
        rw [blockRes_apply]
        have hc0 : (fun _ : Fin 3 ↦ (0 : Fin (3 * r₀ + 1))) ∈ ({c} : Set _) := rfl
        simp [hc0, f, T, threePlanesTensor])
      (fun x hx ↦ by
        rw [blockRes_apply]; split_ifs with hxc
        · exact absurd ⟨fun i ↦ (x i).2,
            funext fun i ↦ Sigma.ext (congrFun hxc i) (heq_of_eq rfl)⟩ hx
        · rfl)
    exact heq.trans (coordSliceRank_diag3 K r₀)
  have hrk_punc (i : Fin 3) :
      coordSliceRank K _ (coordBlockSubsetRestrict {b | b i = c i ∧ b ≠ c} T) = 1 := by
    let u0 (xi : Σ _ : Fin (3 * r₀ + 1), Fin r₀) : K := if xi.1 = 0 ∧ (xi.2 : ℕ) = 0 then 1 else 0
    let u1 (xi : Σ _ : Fin (3 * r₀ + 1), Fin r₀) : K := if xi.1 ≠ 0 ∧ (xi.2 : ℕ) = 0 then 1 else 0
    have hle1 : coordSliceRank K _ (coordBlockSubsetRestrict {b | b i = c i ∧ b ≠ c} T) ≤ 1 := by
      refine coordSliceRank_le_iff.mpr (hasCoordSliceRankAtMost_iff.mpr ⟨fun _ ↦ i, fun _ ↦ u0,
        fun _ w ↦ ∏ j : ({i}ᶜ : Set (Fin 3)), u1 (w j), funext fun x ↦ ?_⟩)
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, blockRes_apply]
      by_cases hxi : (x i).1 = 0
      · by_cases hall_ne : ∀ k : Fin 3, k ≠ i → (x k).1 ≠ 0
        · have hnec : (fun k ↦ (x k).1) ≠ c := fun he ↦
            hall_ne (i + 1) (by fin_cases i <;> decide) (congrFun he (i + 1))
          have hm : (fun k ↦ (x k).1) ∈ {b | b i = c i ∧ b ≠ c} := ⟨hxi, hnec⟩
          have hna : ¬ ∀ k : Fin 3, (x k).1 = 0 := fun ha ↦ hnec (funext ha)
          have hpunc : isPuncBlock (fun k ↦ (x k).1) := (isPuncBlock_iff_of_zero hxi).mpr hall_ne
          simp only [hm, T, threePlanesTensor, hna, hpunc, true_and, ↓reduceIte]
          by_cases hy0 : ∀ k : Fin 3, ((x k).2 : ℕ) = 0
          · have hpr1 : (∏ j : ({i}ᶜ : Set (Fin 3)), u1 (x j.1)) = 1 :=
              Finset.prod_eq_one fun j _ ↦ by simp [u1, hall_ne j.1 j.2, hy0 j.1]
            simp [hy0, u0, hxi, hpr1]
          · simp only [hy0, ↓reduceIte]; push Not at hy0; rcases hy0 with ⟨k₀, hk₀⟩
            by_cases hki : k₀ = i
            · subst hki; simp [u0, hk₀]
            · rw [Finset.prod_eq_zero (Finset.mem_univ (⟨k₀, hki⟩ : ({i}ᶜ : Set (Fin 3))))
                (by simp [u1, hk₀]), mul_zero]
        · push Not at hall_ne; rcases hall_ne with ⟨k₀, hk₀, hxk₀⟩
          have hp0 : (∏ j : ({i}ᶜ : Set (Fin 3)), u1 (x j.1)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ (⟨k₀, hk₀⟩ : ({i}ᶜ : Set (Fin 3))))
              (by simp [u1, hxk₀])
          rw [hp0, mul_zero]; split_ifs with hm
          · have hna : ¬ ∀ k : Fin 3, (x k).1 = 0 := fun ha ↦ hm.2 (funext ha)
            have hnp : ¬ isPuncBlock (fun k ↦ (x k).1) := fun hp ↦
              (isPuncBlock_iff_of_zero hxi).mp hp k₀ hk₀ hxk₀
            simp [T, threePlanesTensor, hna, hnp]
          · rfl
      · have hnm : (fun k ↦ (x k).1) ∉ {b | b i = c i ∧ b ≠ c} := fun hm ↦ hxi hm.1
        simp [hnm, u0, hxi]
    refine le_antisymm hle1 (Nat.pos_of_ne_zero (coordSliceRank_eq_zero_iff.not.mpr fun h0 ↦ ?_))
    let pt (k : Fin 3) : Σ _ : Fin (3 * r₀ + 1), Fin r₀ :=
      ⟨if k = i then 0 else ⟨1, by omega⟩, ⟨0, hz0⟩⟩
    have hp := congrFun h0 pt; rw [blockRes_apply] at hp
    have hm : (fun k ↦ (pt k).1) ∈ {b | b i = c i ∧ b ≠ c} := ⟨by simp [pt, c], fun he ↦ by
      have hk := congrFun he (i + 1); fin_cases i <;> simp [pt, c] at hk⟩
    have hna : ¬ ∀ k : Fin 3, (pt k).1 = 0 := fun ha ↦ hm.2 (funext ha)
    have hpunc : isPuncBlock (fun k ↦ (pt k).1) :=
      (isPuncBlock_iff_of_zero (i := i) (by simp [pt])).mpr fun k hk ↦ by simp [pt, hk]
    simp only [hm, Pi.zero_apply, ↓reduceIte] at hp
    simp [T, threePlanesTensor, hpunc, pt] at hp
  have hrk_T : coordSliceRank K _ T ≤ r₀ + 3 := by
    have hb := coordSliceRank_le_of_three_planes_cover c hcov3
    rw [hrk_inter, hrk_punc 0, hrk_punc 1, hrk_punc 2] at hb; omega
  refine ⟨hcov3, hc_mem, hrk_inter, hrk_punc, hrk_T, fun {m} h b₀ hcov ↦ ⟨by omega, ?_⟩⟩
  have hslice_zero (i : Fin 3) : r₀ ≤ coordSliceRank K _ (coordBlockSlice i 0 T) := by
    let mask (_ : Fin 3) (xj : Σ _ : Fin (3 * r₀ + 1), Fin r₀) : K := if xj.1 = 0 then 1 else 0
    have hm : (fun x ↦ (∏ j : Fin 3, mask j (x j)) * coordBlockSlice i 0 T x) =
        coordBlockSubsetRestrict {c} T := by
      ext x; rw [coordBlockSlice_def, blockRes_apply, blockRes_apply]
      by_cases hall : ∀ j : Fin 3, (x j).1 = 0
      · have hp : (∏ j : Fin 3, mask j (x j)) = 1 :=
          Finset.prod_eq_one fun j _ ↦ by simp [mask, hall j]
        have hm1 : (fun j ↦ (x j).1) ∈ {b : Fin 3 → Fin (3 * r₀ + 1) | b i = 0} := hall i
        have hm2 : (fun j ↦ (x j).1) ∈ ({c} : Set _) := funext hall
        rw [hp, one_mul]; simp [hm1, hm2]
      · push Not at hall; rcases hall with ⟨j₀, hj₀⟩
        have hp : (∏ j : Fin 3, mask j (x j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [mask, hj₀])
        have hnec : (fun j ↦ (x j).1) ∉ ({c} : Set _) := fun he ↦ hj₀ (congrFun he j₀)
        rw [hp, zero_mul]; simp [hnec]
    exact hrk_inter.symm.trans_le (hm ▸ coordSliceRank_mask_le mask _)
  by_cases hall3 : ∀ i : Fin 3, ∃ q : Fin m, h q = i ∧ b₀ q = 0
  · choose qf hqf using hall3
    have hinj : Function.Injective qf := fun i₁ i₂ he ↦ by rw [← (hqf i₁).1, ← (hqf i₂).1, he]
    calc 3 * r₀ = ∑ _i : Fin 3, r₀ := by simp
      _ ≤ ∑ i : Fin 3, coordSliceRank K _ (coordBlockSlice (h (qf i)) (b₀ (qf i)) T) :=
          Finset.sum_le_sum fun i _ ↦ by rw [(hqf i).1, (hqf i).2]; exact hslice_zero i
      _ = ∑ q ∈ Finset.univ.map ⟨qf, hinj⟩,
            coordSliceRank K _ (coordBlockSlice (h q) (b₀ q) T) := by simp
      _ ≤ ∑ q : Fin m, coordSliceRank K _ (coordBlockSlice (h q) (b₀ q) T) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  · push Not at hall3; rcases hall3 with ⟨i₀, hi₀⟩
    let diagPt (t : Fin (3 * r₀)) (j : Fin 3) : Σ _ : Fin (3 * r₀ + 1), Fin r₀ :=
      ⟨if j = i₀ then 0 else t.succ, ⟨0, hz0⟩⟩
    have hdiag_eval (t : Fin (3 * r₀)) : T (diagPt t) = 1 := by
      have hpunc : isPuncBlock (fun k ↦ (diagPt t k).1) :=
        (isPuncBlock_iff_of_zero (i := i₀) (by simp [diagPt])).mpr fun k hk ↦ by
          simp [diagPt, hk, Fin.succ_ne_zero]
      simp [T, threePlanesTensor, hpunc, diagPt]
    have hdiag_mem (t : Fin (3 * r₀)) : (fun j ↦ (diagPt t j).1) ∈ blockSupport T :=
      mem_blockSupport_iff.mpr ⟨fun j ↦ (diagPt t j).2, by rw [hdiag_eval t]; exact one_ne_zero⟩
    choose qt hqt using fun t ↦ Set.mem_iUnion.mp (hcov (hdiag_mem t))
    have hqt_succ (t : Fin (3 * r₀)) : b₀ (qt t) = t.succ := by
      have hne : h (qt t) ≠ i₀ :=
        fun he ↦ hi₀ (qt t) he (by simpa [diagPt, he] using (hqt t).symm)
      simpa [diagPt, hne] using (hqt t).symm
    have hqt_inj : Function.Injective qt := fun t₁ t₂ he ↦
      Fin.succ_injective _ ((hqt_succ t₁).symm.trans ((congrArg b₀ he).trans (hqt_succ t₂)))
    have hrk_pos (t : Fin (3 * r₀)) :
        1 ≤ coordSliceRank K _ (coordBlockSlice (h (qt t)) (b₀ (qt t)) T) :=
      Nat.pos_of_ne_zero (coordSliceRank_eq_zero_iff.not.mpr fun h0 ↦ by
        have hp := congrFun h0 (diagPt t); rw [coordBlockSlice_def, blockRes_apply] at hp
        have hm : (fun j ↦ (diagPt t j).1) ∈ {b | b (h (qt t)) = b₀ (qt t)} := hqt t
        simp only [hm, ↓reduceIte, Pi.zero_apply, hdiag_eval t] at hp; exact one_ne_zero hp)
    calc 3 * r₀ = ∑ _t : Fin (3 * r₀), 1 := by simp
      _ ≤ ∑ t : Fin (3 * r₀), coordSliceRank K _ (coordBlockSlice (h (qt t)) (b₀ (qt t)) T) :=
          Finset.sum_le_sum fun t _ ↦ hrk_pos t
      _ = ∑ q ∈ Finset.univ.map ⟨qt, hqt_inj⟩,
            coordSliceRank K _ (coordBlockSlice (h q) (b₀ q) T) := by simp
      _ ≤ ∑ q : Fin m, coordSliceRank K _ (coordBlockSlice (h q) (b₀ q) T) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
end BlockSliceCovers

end Papers.arxiv_2105_08394
