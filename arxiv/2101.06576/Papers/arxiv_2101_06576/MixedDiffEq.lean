module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshi Chen, Ruyong Feng, Ziming Li,
   Michael F. Singer, Stephen Watt, "Telescopers for differential forms with one parameter",
   arXiv:2101.06576, https://arxiv.org/abs/2101.06576. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06576.SemisplitRatFunc
public import Papers.arxiv_2101_06576.LinearDiffClosed
public import Papers.arxiv_2101_06576.Separability

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Mixed Differential Equation and Linear Disjointness over `k(x)`

This module formalizes the mixed differential equation `EQ:mixedequation` (`main.tex:661-665, 687`)
of `main.tex` (`arXiv:2101.06576`):
- Left `k(x₁, …, xₙ)`-action `xRatSmulOp` on `K⟨∂_t⟩` commuting with every operator in `K⟨∂_t⟩`.
- The `k(x₁, …, xₙ)`-vector space `MixedEqSolSpace k n P L` of bounded-order solutions of
  `P * z ≡ 0 (mod L)` and its semisplit subspace `mixedEqSemisplitSubmodule`.
- Linear disjointness of `K` and `C_t(U)` over `k(x)`
  (`linearIndependent_constT_over_xRatFunc_imp_over_paramRatFunc`,
  `linearIndependent_vec_over_constT`) and finite-dimensionality
  `mixedEqSolSpace_finiteDimensional` (`finrank ≤ ord(L) * ord(P)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06576

open TauCeti
open scoped Matrix

section MixedDiffEquation

variable (k : Type*) [Field k] [CharZero k] (n : ℕ)

/-- Left scalar action of `k(x₁, …, xₙ)` on `K⟨∂_t⟩` by `c ↦ C(xRatFuncToParam c) * Q`. -/
def xRatSmulOp (c : XRatFunc k n) (Q : DiffOpK k n) : DiffOpK k n :=
  OreExtension.C (xRatFuncToParam k n c) * Q

omit [CharZero k] in
theorem xRatSmulOp_coeff (c : XRatFunc k n) (Q : DiffOpK k n) (i : ℕ) :
    (xRatSmulOp k n c Q).coeff i = xRatFuncToParam k n c * Q.coeff i :=
  OreExtension.coeff_C_mul (xRatFuncToParam k n c) Q i

omit [CharZero k] in
/-- Elements of `k(x₁, …, xₙ)` commute with every operator in `K⟨∂_t⟩` because `∂_t(k(x)) = 0`. -/
theorem mul_xRatSmulOp (P Q : DiffOpK k n) (c : XRatFunc k n) :
    P * xRatSmulOp k n c Q = xRatSmulOp k n c (P * Q) := by
  have hcomm : ∀ A : DiffOpK k n,
      A * OreExtension.C (xRatFuncToParam k n c) = OreExtension.C (xRatFuncToParam k n c) * A := by
    intro A
    have hX : (OreExtension.X : DiffOpK k n) * OreExtension.C (xRatFuncToParam k n c) =
        OreExtension.C (xRatFuncToParam k n c) * OreExtension.X := by
      have h := OreExtension.X_mul_C (σ := AlgHom.id k (ParamRatFunc k n))
        (δ := derivToSigma k (ParamRatFunc k n) (derivT k n)) (xRatFuncToParam k n c)
      simpa [derivToSigma_apply, derivT_xRatFuncToParam] using h
    induction A using OreExtension.induction_on_mul with
    | C a => rw [← OreExtension.C_mul, ← OreExtension.C_mul, mul_comm]
    | X => exact hX
    | add A B hA hB => rw [add_mul, mul_add, hA, hB]
    | mul A B hA hB => rw [mul_assoc, hB, ← mul_assoc, hA, mul_assoc]
  unfold xRatSmulOp
  rw [← mul_assoc, hcomm P, mul_assoc]

omit [CharZero k] in
theorem xRatSmulOp_eq_zero_iff (c : XRatFunc k n) (Q : DiffOpK k n) :
    xRatSmulOp k n c Q = 0 ↔ c = 0 ∨ Q = 0 := by
  unfold xRatSmulOp
  have := uniDiffOp_noZeroDivisors k (ParamRatFunc k n) (δ := derivT k n)
  constructor
  · intro h0
    rcases mul_eq_zero.mp h0 with hC | hQ
    · left
      apply xRatFuncToParam_injective k n
      rw [map_zero]
      have hc := congrArg (fun T : DiffOpK k n ↦ T.coeff 0) hC
      simpa using hc
    · exact Or.inr hQ
  · rintro (rfl | rfl)
    · simp
    · simp

omit [CharZero k] in
theorem opDeg_xRatSmulOp_of_ne_zero {c : XRatFunc k n} {Q : DiffOpK k n}
    (hc : c ≠ 0) (hQ : Q ≠ 0) :
    opDeg k (ParamRatFunc k n) (xRatSmulOp k n c Q) = opDeg k (ParamRatFunc k n) Q := by
  unfold xRatSmulOp
  have hCne : (OreExtension.C (xRatFuncToParam k n c) : DiffOpK k n) ≠ 0 := by
    intro h0
    apply hc
    apply xRatFuncToParam_injective k n
    rw [map_zero]
    have h1 := congrArg (fun T : DiffOpK k n ↦ T.coeff 0) h0
    simpa using h1
  rw [opDeg_mul k _ hCne hQ, opDeg_C, zero_add]

/-- **Mixed differential equation `EQ:mixedequation`** (`main.tex:662-664`):
`Q ∈ K⟨∂_t⟩` is a solution of `P * z ≡ 0 (mod L)` iff `L` right-divides `P * Q`. -/
def IsMixedEqSol (P L Q : DiffOpK k n) : Prop :=
  RightDivides k (ParamRatFunc k n) L (P * Q)

omit [CharZero k] in
theorem isMixedEqSol_iff {P L Q : DiffOpK k n} :
    IsMixedEqSol k n P L Q ↔ RightDivides k (ParamRatFunc k n) L (P * Q) := Iff.rfl

/-- The `k(x₁, …, xₙ)`-vector space of solutions `Q ∈ K⟨∂_t⟩` of the mixed differential equation
`P * Q ≡ 0 (mod L)` with `Q = 0 ∨ ord(Q) < ord(L)` (`main.tex:665`). -/
@[ext]
structure MixedEqSolSpace (P L : DiffOpK k n) where
  /-- Underlying differential operator `Q ∈ K⟨∂_t⟩`. -/
  op : DiffOpK k n
  /-- Degree bound `Q = 0 ∨ ord(Q) < ord(L)`. -/
  deg_lt : op = 0 ∨ opDeg k (ParamRatFunc k n) op < opDeg k (ParamRatFunc k n) L
  /-- Mixed differential equation `L ∣_R (P * Q)`. -/
  isSol : IsMixedEqSol k n P L op

omit [CharZero k] in
theorem opDeg_add_lt_of_lt {A B : DiffOpK k n} {d : ℕ}
    (hA : A = 0 ∨ opDeg k (ParamRatFunc k n) A < d)
    (hB : B = 0 ∨ opDeg k (ParamRatFunc k n) B < d) :
    A + B = 0 ∨ opDeg k (ParamRatFunc k n) (A + B) < d := by
  rcases hA with rfl | hA'
  · simpa using hB
  · rcases hB with rfl | hB'
    · simpa using Or.inr hA'
    · right
      exact lt_of_le_of_lt (opDeg_add_le k _ A B) (max_lt hA' hB')

instance instZeroMixedEqSolSpace (P L : DiffOpK k n) : Zero (MixedEqSolSpace k n P L) :=
  ⟨⟨0, Or.inl rfl, by rw [isMixedEqSol_iff, mul_zero]; exact rightDivides_zero k _ L⟩⟩

instance instAddMixedEqSolSpace (P L : DiffOpK k n) : Add (MixedEqSolSpace k n P L) :=
  ⟨fun Q₁ Q₂ ↦
    ⟨Q₁.op + Q₂.op, opDeg_add_lt_of_lt k n Q₁.deg_lt Q₂.deg_lt, by
      rw [isMixedEqSol_iff, mul_add]
      exact rightDivides_add k _ Q₁.isSol Q₂.isSol⟩⟩

instance instNegMixedEqSolSpace (P L : DiffOpK k n) : Neg (MixedEqSolSpace k n P L) :=
  ⟨fun Q ↦
    ⟨-Q.op, by
      rcases Q.deg_lt with h0 | hlt
      · exact Or.inl (by rw [h0, neg_zero])
      · exact Or.inr (by rw [opDeg_neg]; exact hlt), by
      rw [isMixedEqSol_iff, mul_neg]
      rcases (rightDivides_iff k _).mp Q.isSol with ⟨R, hR⟩
      exact (rightDivides_iff k _).mpr ⟨-R, by rw [neg_mul, ← hR]⟩⟩⟩

instance instSubMixedEqSolSpace (P L : DiffOpK k n) : Sub (MixedEqSolSpace k n P L) :=
  ⟨fun Q₁ Q₂ ↦
    ⟨Q₁.op - Q₂.op, by
      rw [sub_eq_add_neg]
      refine opDeg_add_lt_of_lt k n Q₁.deg_lt ?_
      rcases Q₂.deg_lt with h0 | hlt
      · exact Or.inl (by rw [h0, neg_zero])
      · exact Or.inr (by rw [opDeg_neg]; exact hlt), by
      rw [isMixedEqSol_iff, mul_sub]
      exact rightDivides_sub k _ Q₁.isSol Q₂.isSol⟩⟩

instance instAddCommGroupMixedEqSolSpace (P L : DiffOpK k n) :
    AddCommGroup (MixedEqSolSpace k n P L) where
  add_assoc a b c := MixedEqSolSpace.ext (add_assoc a.op b.op c.op)
  zero_add a := MixedEqSolSpace.ext (zero_add a.op)
  add_zero a := MixedEqSolSpace.ext (add_zero a.op)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := MixedEqSolSpace.ext (neg_add_cancel a.op)
  add_comm a b := MixedEqSolSpace.ext (add_comm a.op b.op)
  sub_eq_add_neg a b := MixedEqSolSpace.ext (sub_eq_add_neg a.op b.op)

omit [CharZero k] in
@[simp]
theorem mixedEqSolSpace_zero_op (P L : DiffOpK k n) :
    (0 : MixedEqSolSpace k n P L).op = 0 := rfl

omit [CharZero k] in
@[simp]
theorem mixedEqSolSpace_add_op (P L : DiffOpK k n) (Q₁ Q₂ : MixedEqSolSpace k n P L) :
    (Q₁ + Q₂).op = Q₁.op + Q₂.op := rfl

omit [CharZero k] in
@[simp]
theorem mixedEqSolSpace_neg_op (P L : DiffOpK k n) (Q : MixedEqSolSpace k n P L) :
    (-Q).op = -Q.op := rfl

instance instModuleXRatFuncMixedEqSolSpace (P L : DiffOpK k n) :
    Module (XRatFunc k n) (MixedEqSolSpace k n P L) where
  smul c Q :=
    ⟨xRatSmulOp k n c Q.op, by
      by_cases hc : c = 0
      · exact Or.inl ((xRatSmulOp_eq_zero_iff k n c Q.op).mpr (Or.inl hc))
      · rcases Q.deg_lt with h0 | hlt
        · exact Or.inl ((xRatSmulOp_eq_zero_iff k n c Q.op).mpr (Or.inr h0))
        · by_cases hQ0 : Q.op = 0
          · exact Or.inl ((xRatSmulOp_eq_zero_iff k n c Q.op).mpr (Or.inr hQ0))
          · exact Or.inr (by rw [opDeg_xRatSmulOp_of_ne_zero k n hc hQ0]; exact hlt), by
      rw [isMixedEqSol_iff, mul_xRatSmulOp]
      rcases (rightDivides_iff k _).mp Q.isSol with ⟨R, hR⟩
      exact (rightDivides_iff k _).mpr
        ⟨OreExtension.C (xRatFuncToParam k n c) * R, by
          unfold xRatSmulOp; rw [hR, mul_assoc]⟩⟩
  one_smul Q := MixedEqSolSpace.ext (by
    change xRatSmulOp k n 1 Q.op = Q.op
    unfold xRatSmulOp
    rw [map_one, OreExtension.C_one, one_mul])
  mul_smul c₁ c₂ Q := MixedEqSolSpace.ext (by
    change xRatSmulOp k n (c₁ * c₂) Q.op = xRatSmulOp k n c₁ (xRatSmulOp k n c₂ Q.op)
    unfold xRatSmulOp
    rw [map_mul, OreExtension.C_mul, mul_assoc])
  smul_zero c := MixedEqSolSpace.ext (by
    change xRatSmulOp k n c 0 = 0
    exact (xRatSmulOp_eq_zero_iff k n c 0).mpr (Or.inr rfl))
  smul_add c Q₁ Q₂ := MixedEqSolSpace.ext (by
    change xRatSmulOp k n c (Q₁.op + Q₂.op) = xRatSmulOp k n c Q₁.op + xRatSmulOp k n c Q₂.op
    unfold xRatSmulOp; rw [mul_add])
  add_smul c₁ c₂ Q := MixedEqSolSpace.ext (by
    change xRatSmulOp k n (c₁ + c₂) Q.op = xRatSmulOp k n c₁ Q.op + xRatSmulOp k n c₂ Q.op
    unfold xRatSmulOp; rw [map_add, map_add, add_mul])
  zero_smul Q := MixedEqSolSpace.ext (by
    change xRatSmulOp k n 0 Q.op = 0
    exact (xRatSmulOp_eq_zero_iff k n 0 Q.op).mpr (Or.inl rfl))

omit [CharZero k] in
@[simp]
theorem mixedEqSolSpace_smul_op (P L : DiffOpK k n) (c : XRatFunc k n)
    (Q : MixedEqSolSpace k n P L) :
    (c • Q).op = xRatSmulOp k n c Q.op := rfl

omit [CharZero k] in
theorem mixedEqSolSpace_sum_op {ι : Type*} (P L : DiffOpK k n) (s : Finset ι)
    (f : ι → MixedEqSolSpace k n P L) :
    (∑ i ∈ s, f i).op = ∑ i ∈ s, (f i).op := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mixedEqSolSpace_add_op, ih]

/-- The `k(x₁, …, xₙ)`-subspace of `MixedEqSolSpace k n P L` consisting of operators with
semisplit coefficients (`main.tex:687`). -/
def mixedEqSemisplitSubmodule (P L : DiffOpK k n)
    (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
    [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U] :
    Submodule (XRatFunc k n) (MixedEqSolSpace k n P L) where
  carrier := { Q | HasSemisplitCoeffs k n U Q.op }
  zero_mem' := (hasSemisplitCoeffs_iff k n U).mpr fun i ↦ by
    rw [mixedEqSolSpace_zero_op, OreExtension.coeff_zero, map_zero]
    exact (mem_semisplitSubring_iff k n U 0).mp (semisplitSubring k n U).zero_mem
  add_mem' := fun {Q₁ Q₂} h₁ h₂ ↦ (hasSemisplitCoeffs_iff k n U).mpr fun i ↦ by
    rw [mixedEqSolSpace_add_op, OreExtension.coeff_add, map_add, ← mem_semisplitSubring_iff]
    exact (semisplitSubring k n U).add_mem
      ((mem_semisplitSubring_iff k n U _).mpr ((hasSemisplitCoeffs_iff k n U).mp h₁ i))
      ((mem_semisplitSubring_iff k n U _).mpr ((hasSemisplitCoeffs_iff k n U).mp h₂ i))
  smul_mem' := fun c {Q} hQ ↦ (hasSemisplitCoeffs_iff k n U).mpr fun i ↦ by
    rw [mixedEqSolSpace_smul_op, xRatSmulOp_coeff, map_mul, ← mem_semisplitSubring_iff]
    exact (semisplitSubring k n U).mul_mem
      ((mem_semisplitSubring_iff k n U _).mpr
        (isSemisplit_of_mem_constT k n U (xRatFuncToParam_mem_constT k n U c)))
      ((mem_semisplitSubring_iff k n U _).mpr ((hasSemisplitCoeffs_iff k n U).mp hQ i))

omit [CharZero k] in
theorem mem_mixedEqSemisplitSubmodule_iff (P L : DiffOpK k n)
    (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
    [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]
    (Q : MixedEqSolSpace k n P L) :
    Q ∈ mixedEqSemisplitSubmodule k n P L U ↔ HasSemisplitCoeffs k n U Q.op := Iff.rfl

/-- Canonical ring embedding `k(x₁, …, xₙ) ↪ C_t(U)`. -/
def xRatFuncToConstT (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
    [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U] :
    XRatFunc k n →+* constT k n U where
  toFun a := ⟨algebraMap (ParamRatFunc k n) U (xRatFuncToParam k n a),
    xRatFuncToParam_mem_constT k n U a⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

/-- **Linear disjointness of `K` and `C_t(U)` over `k(x)`**:
a family in `C_t(U)` that is `k(x)`-linearly independent remains `K`-linearly independent in `U`. -/
theorem linearIndependent_constT_over_xRatFunc_imp_over_paramRatFunc
    (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
    [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]
    {m : ℕ} {e : Fin m → constT k n U}
    (he : ∀ lam : Fin m → XRatFunc k n,
      (∑ j : Fin m, (xRatFuncToConstT k n U (lam j) : U) * (e j : U)) = 0 → ∀ j, lam j = 0) :
    ∀ a : Fin m → ParamRatFunc k n,
      (∑ j : Fin m, algebraMap (ParamRatFunc k n) U (a j) * (e j : U)) = 0 → ∀ j, a j = 0 := by
  classical
  suffices h : ∀ s : ℕ, ∀ a : Fin m → ParamRatFunc k n,
      (Finset.univ.filter fun j : Fin m ↦ a j ≠ 0).card ≤ s →
      (∑ j : Fin m, algebraMap (ParamRatFunc k n) U (a j) * (e j : U)) = 0 → ∀ j, a j = 0 by
    intro a ha; exact h m a (Finset.card_filter_le _ _ |>.trans (by simp)) ha
  intro s
  induction s with
  | zero =>
    intro a hcard _ j
    have hemp : Finset.univ.filter (fun i : Fin m ↦ a i ≠ 0) = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    by_contra hne
    have hmem : j ∈ Finset.univ.filter (fun i : Fin m ↦ a i ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty j hmem
  | succ s ih =>
    intro a hcard hsum
    by_cases hall0 : ∀ j, a j = 0
    · exact hall0
    · exfalso
      push Not at hall0
      obtain ⟨j₀, hj₀⟩ := hall0
      let b : Fin m → ParamRatFunc k n := fun j ↦ a j / a j₀
      have hbj₀ : b j₀ = 1 := div_self hj₀
      have hsum_b : ∑ j : Fin m, algebraMap (ParamRatFunc k n) U (b j) * (e j : U) = 0 := by
        have hmul : (algebraMap (ParamRatFunc k n) U (a j₀))⁻¹ *
            (∑ j : Fin m, algebraMap (ParamRatFunc k n) U (a j) * (e j : U)) = 0 := by
          rw [hsum, mul_zero]
        rw [Finset.mul_sum] at hmul
        rw [← hmul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [b]
        rw [map_div₀, div_eq_mul_inv]
        ring
      let b' : Fin m → ParamRatFunc k n := fun j ↦ derivT k n (b j)
      have hb'j₀ : b' j₀ = 0 := by dsimp only [b']; rw [hbj₀, Derivation.map_one_eq_zero]
      have hsum_b' : ∑ j : Fin m, algebraMap (ParamRatFunc k n) U (b' j) * (e j : U) = 0 := by
        have hd := congrArg (extDerivT k n U) hsum_b
        rw [map_sum, map_zero] at hd
        rw [← hd]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Derivation.leibniz, (mem_constT_iff k n U _).mp (e j).prop, smul_zero, zero_add,
          extDerivT_algebraMap, smul_eq_mul, mul_comm]
      have hsupp_sub : (Finset.univ.filter fun j : Fin m ↦ b' j ≠ 0) ⊆
          (Finset.univ.filter fun j : Fin m ↦ a j ≠ 0).erase j₀ := by
        intro j hj
        have hne : b' j ≠ 0 := (Finset.mem_filter.mp hj).2
        refine Finset.mem_erase.mpr ⟨fun hjj₀ ↦ hne (hjj₀ ▸ hb'j₀), Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, fun haj0 ↦ hne (by
            dsimp only [b', b]; rw [haj0, zero_div, map_zero])⟩⟩
      have hcard' : (Finset.univ.filter fun j : Fin m ↦ b' j ≠ 0).card ≤ s := by
        have hle := Finset.card_le_card hsupp_sub
        have hj₀_mem : j₀ ∈ Finset.univ.filter (fun j : Fin m ↦ a j ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩
        rw [Finset.card_erase_of_mem hj₀_mem] at hle
        omega
      have hb'_zero := ih b' hcard' hsum_b'
      have hb_mem : ∀ j, ∃ c : XRatFunc k n, xRatFuncToParam k n c = b j := fun j ↦
        (mem_range_xRatFuncToParam_iff_derivT_eq_zero k n (b j)).mpr (hb'_zero j)
      choose lam hlam using hb_mem
      have hsum_lam : ∑ j : Fin m, (xRatFuncToConstT k n U (lam j) : U) * (e j : U) = 0 := by
        rw [← hsum_b]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change algebraMap (ParamRatFunc k n) U (xRatFuncToParam k n (lam j)) * (e j : U) = _
        rw [hlam j]
      have hlam0 := he lam hsum_lam j₀
      have hb0 : b j₀ = 0 := by rw [← hlam j₀, hlam0, map_zero]
      exact one_ne_zero (hbj₀.symm.trans hb0)

/-- Any `k(x)`-linearly independent family of vectors in `K^d` remains `C_t(U)`-linearly
independent in `U^d`. -/
theorem linearIndependent_vec_over_constT
    (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
    [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]
    {m d : ℕ} {w : Fin m → Fin d → ParamRatFunc k n}
    (hw : ∀ a : Fin m → XRatFunc k n,
      (∀ i : Fin d, ∑ s : Fin m, xRatFuncToParam k n (a s) * w s i = 0) → ∀ s, a s = 0) :
    ∀ c : Fin m → constT k n U,
      (∀ i : Fin d, ∑ s : Fin m, (c s : U) * algebraMap (ParamRatFunc k n) U (w s i) = 0) →
      ∀ s, c s = 0 := by
  classical
  let : Algebra (XRatFunc k n) (constT k n U) := (xRatFuncToConstT k n U).toAlgebra
  intro c hc
  let W : Submodule (XRatFunc k n) (constT k n U) := Submodule.span (XRatFunc k n) (Set.range c)
  have hfinW : Module.Finite (XRatFunc k n) W :=
    Module.Finite.span_of_finite (XRatFunc k n) (Set.finite_range c)
  let B := Module.finBasis (XRatFunc k n) W
  let r := Module.finrank (XRatFunc k n) W
  let e : Fin r → constT k n U := fun p ↦ (B p).val
  have he_ind : ∀ lam : Fin r → XRatFunc k n,
      (∑ p : Fin r, (xRatFuncToConstT k n U (lam p) : U) * (e p : U)) = 0 → ∀ p, lam p = 0 := by
    intro lam hsum p
    have hsumW : (∑ q : Fin r, lam q • B q) = 0 := by
      apply Subtype.ext
      apply Subtype.ext
      have hcoe : ((∑ q : Fin r, lam q • B q : W).val : U) =
          ∑ q : Fin r, (xRatFuncToConstT k n U (lam q) : U) * (e q : U) := by
        have h1 : ∀ (S : Finset (Fin r)) (g : Fin r → W),
            ((∑ q ∈ S, g q : W).val : U) = ∑ q ∈ S, ((g q).val : U) := by
          intro S g
          induction S using Finset.induction with
          | empty => simp
          | insert a S ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, Subfield.coe_add, ih]
        rw [h1]
        refine Finset.sum_congr rfl fun q _ ↦ rfl
      rw [hcoe, hsum]
      rfl
    exact Fintype.linearIndependent_iff.mp B.linearIndependent lam hsumW p
  have hrep_c : ∀ s : Fin m, ∃ lam : Fin r → XRatFunc k n,
      (c s : U) = ∑ p : Fin r, (xRatFuncToConstT k n U (lam p) : U) * (e p : U) := by
    intro s
    let csW : W := ⟨c s, Submodule.subset_span ⟨s, rfl⟩⟩
    refine ⟨fun p ↦ B.repr csW p, ?_⟩
    have hsum : ∑ p : Fin r, B.repr csW p • B p = csW := B.sum_repr csW
    have h1 : ∀ (S : Finset (Fin r)) (g : Fin r → W),
        ((∑ q ∈ S, g q : W).val : U) = ∑ q ∈ S, ((g q).val : U) := by
      intro S g
      induction S using Finset.induction with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, Subfield.coe_add, ih]
    have hval := congrArg (fun x : W ↦ (x.val : U)) hsum.symm
    rw [h1] at hval
    exact hval
  choose lam hlam using hrep_c
  have hcoeff0 : ∀ (p : Fin r) (i : Fin d),
      ∑ s : Fin m, xRatFuncToParam k n (lam s p) * w s i = 0 := by
    intro p i
    have hsum_i : ∑ q : Fin r,
        algebraMap (ParamRatFunc k n) U (∑ s : Fin m, xRatFuncToParam k n (lam s q) * w s i) *
          (e q : U) = 0 := by
      calc ∑ q : Fin r,
            algebraMap (ParamRatFunc k n) U (∑ s : Fin m, xRatFuncToParam k n (lam s q) * w s i) *
              (e q : U)
          = ∑ q : Fin r, ∑ s : Fin m,
              (xRatFuncToConstT k n U (lam s q) : U) * (e q : U) *
                algebraMap (ParamRatFunc k n) U (w s i) := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [map_mul]
            change (xRatFuncToConstT k n U (lam s q) : U) *
              algebraMap (ParamRatFunc k n) U (w s i) * (e q : U) = _
            ring
        _ = ∑ s : Fin m, (∑ q : Fin r, (xRatFuncToConstT k n U (lam s q) : U) * (e q : U)) *
              algebraMap (ParamRatFunc k n) U (w s i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ s : Fin m, (c s : U) * algebraMap (ParamRatFunc k n) U (w s i) := by
            refine Finset.sum_congr rfl fun s _ ↦ by rw [← hlam s]
        _ = 0 := hc i
    exact linearIndependent_constT_over_xRatFunc_imp_over_paramRatFunc k n U he_ind
      (fun q ↦ ∑ s : Fin m, xRatFuncToParam k n (lam s q) * w s i) hsum_i p
  have hlam0 : ∀ p s, lam s p = 0 := fun p ↦ hw (fun s ↦ lam s p) (hcoeff0 p)
  intro s
  apply Subtype.ext
  rw [hlam s, ZeroMemClass.coe_zero]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [hlam0 p s, map_zero, ZeroMemClass.coe_zero, zero_mul]

/-- **Finite-dimensionality of `EQ:mixedequation`** (`main.tex:665`):
For nonzero `P, L ∈ K⟨∂_t⟩`, the solution space `MixedEqSolSpace k n P L` of `P * z ≡ 0 (mod L)`
with order `< ord(L)` is a finite-dimensional `k(x₁, …, xₙ)`-vector space of dimension at most
`ord(L) * ord(P)`. -/
theorem mixedEqSolSpace_finiteDimensional {P L : DiffOpK k n} (hP : P ≠ 0) (hL : L ≠ 0) :
    Module.Finite (XRatFunc k n) (MixedEqSolSpace k n P L) ∧
      Module.finrank (XRatFunc k n) (MixedEqSolSpace k n P L) ≤
        opDeg k (ParamRatFunc k n) L * opDeg k (ParamRatFunc k n) P := by
  classical
  let dL := opDeg k (ParamRatFunc k n) L
  let dP := opDeg k (ParamRatFunc k n) P
  let N := dL * dP
  have hnot_ind : ∀ v : Fin (N + 1) → MixedEqSolSpace k n P L,
      ¬ LinearIndependent (XRatFunc k n) v := by
    intro v hv
    let U := TaylorTower k n
    obtain ⟨α, hαsol, hαind, hαspan⟩ := exists_solSpace_basis k n U hL
    obtain ⟨β, hβsol, hβind, hβspan⟩ := exists_solSpace_basis k n U hP
    have hmap_sol : ∀ (s : Fin (N + 1)) (j : Fin dL),
        diffOpKApply k n U (v s).op (α j) ∈ solSpace k n U P := by
      intro s j
      rw [mem_solSpace_iff, ← diffOpKApply_mul]
      rcases (rightDivides_iff k _).mp (v s).isSol with ⟨R, hR⟩
      rw [hR, diffOpKApply_mul, (mem_solSpace_iff k n U L (α j)).mp (hαsol j),
        diffOpKApply_zero_right]
    have hrep : ∀ (s : Fin (N + 1)) (j : Fin dL), ∃ g : Fin dP → constT k n U,
        diffOpKApply k n U (v s).op (α j) = ∑ r : Fin dP, (g r : U) * β r :=
      fun s j ↦ hβspan _ (hmap_sol s j)
    choose M hM using hrep
    let Φ : (Fin (N + 1) → constT k n U) →ₗ[constT k n U] (Fin dL × Fin dP → constT k n U) :=
      { toFun := fun c p ↦ ∑ s : Fin (N + 1), c s * M s p.1 p.2
        map_add' := fun c₁ c₂ ↦ by
          funext p; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ by
          funext p
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
    have hlt : Module.finrank (constT k n U) (Fin dL × Fin dP → constT k n U) <
        Module.finrank (constT k n U) (Fin (N + 1) → constT k n U) := by
      rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin]
      exact Nat.lt_succ_self N
    have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
      intro hbot
      have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
      omega
    obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hsum_val : ∀ j : Fin dL,
        ∑ s : Fin (N + 1), (c s : U) * diffOpKApply k n U (v s).op (α j) = 0 := by
      intro j
      calc ∑ s : Fin (N + 1), (c s : U) * diffOpKApply k n U (v s).op (α j)
          = ∑ s : Fin (N + 1), ∑ r : Fin dP, ((c s * M s j r : constT k n U) : U) * β r := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [hM s j, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ by rw [Subfield.coe_mul, mul_assoc]
        _ = ∑ r : Fin dP, ((∑ s : Fin (N + 1), c s * M s j r : constT k n U) : U) * β r := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hcoe_sum : ∀ (S : Finset (Fin (N + 1))) (g : Fin (N + 1) → constT k n U),
                ((∑ s ∈ S, g s : constT k n U) : U) = ∑ s ∈ S, (g s : U) := by
              intro S g
              induction S using Finset.induction with
              | empty => simp
              | insert a S ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, Subfield.coe_add, ih]
            rw [hcoe_sum, Finset.sum_mul]
        _ = ∑ r : Fin dP, (0 : U) * β r := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have h0 : Φ c (j, r) = 0 := congrFun hc_ker (j, r)
            dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at h0
            rw [h0, ZeroMemClass.coe_zero]
        _ = 0 := by simp
    let W : Matrix (Fin dL) (Fin dL) U :=
      Matrix.of fun i j ↦ (extDerivT k n U : U → U)^[i.val] (α j)
    have hWdet : W.det ≠ 0 := by
      have hw := (extDerivTConst k n U).wronskian_ne_zero_of_linearIndependent
        (extDerivTConst_const k n U) hαind
      simpa only [Derivation.wronskian_def, extDerivTConst_iterate] using hw
    let Winv : Matrix (Fin dL) (Fin dL) U := W.det⁻¹ • W.adjugate
    have hW_mul_inv : W * Winv = 1 := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hWdet, one_smul]
    let w : Fin (N + 1) → Fin dL → ParamRatFunc k n := fun s i ↦ (v s).op.coeff i.val
    have hv_apply : ∀ (s : Fin (N + 1)) (j : Fin dL),
        diffOpKApply k n U (v s).op (α j) =
          ∑ i : Fin dL, algebraMap (ParamRatFunc k n) U (w s i) * W i j := by
      intro s j
      rcases (v s).deg_lt with h0 | hlt
      · simp [h0, w, diffOpKApply_zero_left]
      · rw [diffOpKApply_apply_eq_sum]
        have hsub : Finset.range (opDeg k (ParamRatFunc k n) (v s).op + 1) ⊆ Finset.range dL :=
          Finset.range_mono hlt
        rw [Finset.sum_subset hsub (fun i _ hnot ↦ by
          rw [coeff_eq_zero_of_opDeg_lt k _ (by rw [Finset.mem_range] at hnot; omega), map_zero,
            zero_mul]), ← Fin.sum_univ_eq_sum_range]
        rfl
    have hc_rel : ∀ i : Fin dL,
        ∑ s : Fin (N + 1), (c s : U) * algebraMap (ParamRatFunc k n) U (w s i) = 0 := by
      intro i
      have h0 : ∑ j : Fin dL,
          (∑ s : Fin (N + 1), (c s : U) * diffOpKApply k n U (v s).op (α j)) * Winv j i = 0 := by
        simp [hsum_val]
      rw [← h0]
      calc ∑ s : Fin (N + 1), (c s : U) * algebraMap (ParamRatFunc k n) U (w s i)
          = ∑ r : Fin dL, (∑ s : Fin (N + 1), (c s : U) *
              algebraMap (ParamRatFunc k n) U (w s r)) * (W * Winv) r i := by
            rw [hW_mul_inv]
            have ht : ∀ r : Fin dL,
                (∑ s : Fin (N + 1), (c s : U) * algebraMap (ParamRatFunc k n) U (w s r)) *
                  (1 : Matrix (Fin dL) (Fin dL) U) r i =
                if r = i then ∑ s : Fin (N + 1), (c s : U) * algebraMap (ParamRatFunc k n) U (w s i)
                else 0 := by
              intro r
              by_cases hri : r = i
              · subst hri; simp
              · simp [hri, Matrix.one_apply_ne hri]
            simp [ht]
        _ = ∑ j : Fin dL, (∑ s : Fin (N + 1), (c s : U) * diffOpKApply k n U (v s).op (α j)) *
              Winv j i := by
            simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, hv_apply, Finset.mul_sum,
              Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hw_ind : ∀ a : Fin (N + 1) → XRatFunc k n,
        (∀ i : Fin dL, ∑ s : Fin (N + 1), xRatFuncToParam k n (a s) * w s i = 0) →
        ∀ s, a s = 0 := by
      intro a ha
      have hsum_op : ∑ s : Fin (N + 1), a s • v s = 0 := by
        apply MixedEqSolSpace.ext
        rw [mixedEqSolSpace_sum_op, mixedEqSolSpace_zero_op]
        apply OreExtension.ext
        intro m
        rw [OreExtension.finsetSum_coeff, OreExtension.coeff_zero]
        by_cases hm : m < dL
        · have h1 : ∀ s : Fin (N + 1), (a s • v s).op.coeff m =
              xRatFuncToParam k n (a s) * w s ⟨m, hm⟩ := fun s ↦ by
            rw [mixedEqSolSpace_smul_op, xRatSmulOp_coeff]
          simp_rw [h1]
          exact ha ⟨m, hm⟩
        · refine Finset.sum_eq_zero fun s _ ↦ ?_
          rw [mixedEqSolSpace_smul_op, xRatSmulOp_coeff]
          rcases (v s).deg_lt with h0 | hlt
          · rw [h0, OreExtension.coeff_zero, mul_zero]
          · rw [coeff_eq_zero_of_opDeg_lt k _ (by omega), mul_zero]
      have hlin := Fintype.linearIndependent_iff.mp hv a hsum_op
      exact hlin
    have hc0 := linearIndependent_vec_over_constT k n U hw_ind c hc_rel
    exact hc_ne (funext hc0)
  let B := Module.Basis.ofVectorSpace (XRatFunc k n) (MixedEqSolSpace k n P L)
  let I := Module.Basis.ofVectorSpaceIndex (XRatFunc k n) (MixedEqSolSpace k n P L)
  have hfinI : Finite I := by
    by_contra hinf
    have : Infinite I := not_finite_iff_infinite.mp hinf
    let emb : Fin (N + 1) → I := fun j ↦ Infinite.natEmbedding I j.val
    have hemb_inj : Function.Injective emb := fun a b h ↦
      Fin.ext ((Infinite.natEmbedding I).injective h)
    exact hnot_ind (fun j ↦ B (emb j)) (B.linearIndependent.comp emb hemb_inj)
  have : Fintype I := Fintype.ofFinite I
  have hfin : Module.Finite (XRatFunc k n) (MixedEqSolSpace k n P L) :=
    Module.Finite.of_basis B
  refine ⟨hfin, ?_⟩
  rw [Module.finrank_eq_card_basis B]
  by_contra hgt
  change ¬ Fintype.card I ≤ N at hgt
  have hle : N + 1 ≤ Fintype.card I := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
  let e := (Fintype.equivFin I).symm
  let emb : Fin (N + 1) → I := fun j ↦ e ⟨j.val, lt_of_lt_of_le j.isLt hle⟩
  have hemb_inj : Function.Injective emb := by
    intro a b h
    have h1 := e.injective h
    exact Fin.ext (Fin.mk.inj h1)
  exact hnot_ind (fun j ↦ B (emb j)) (B.linearIndependent.comp emb hemb_inj)

end MixedDiffEquation

end Papers.arxiv_2101_06576
