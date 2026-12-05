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

public import Papers.arxiv_2101_06576.LinearDiffClosed
public import TauCeti.RingTheory.Derivation.Wronskian.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Solution Spaces, `LM:solutions`, and the Counterexample to Literal `COR:solutions`

This module formalizes the solution-space machinery and Lemma 5 / Corollary 6 (literal disproof)
from Section 4 of `main.tex` (`arXiv:2101.06576`):
- Solution spaces `solSpace k n U P` over `C_t`, Wronskian upper bound, exact dimension `ord(P)`
  (`main.tex:495`, Singer Corollary 1.2.12), divisibility characterization
  `solSpace P ≤ solSpace L ↔ P ∣_R L`, `solSpace (gcrd P Q) = solSpace P ⊓ solSpace Q`,
  `solSpace (lclm P Q) = solSpace P ⊔ solSpace Q`, and `isSeparableOp_lclm_iff`.
- **Lemma `LM:solutions`** (`solutions_lemma`, `main.tex:496-522`): every nonzero
  `L ∈ k(t)⟨∂_t⟩` has a `C_t`-basis of solutions lying in `C_x`.
- **Disproof of literal `COR:solutions`** (`cor_solutions_literal_counterexample`,
  `main.tex:524-542`, Case-1 source note): for `n = 2`, the `(x, t)`-separable operator
  `∂_t^2 - (2 x₂ / (x₁ + 2 x₂ t)) ∂_t` has solution `x₁ t + x₂ t^2` that is not a `C_t`-linear
  combination of elements of `C_x ∩ Sol_U(P)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06576

open TauCeti
open scoped Matrix

section SolutionSpace

variable (k : Type*) [Field k] (n : ℕ)
variable (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
  [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]

theorem extDerivT_iterate_constT_mul {c : U} (hc : c ∈ constT k n U) (m : ℕ) (u : U) :
    (extDerivT k n U : U → U)^[m] (c * u) = c * (extDerivT k n U : U → U)^[m] u := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      Derivation.leibniz, (mem_constT_iff k n U c).mp hc, smul_zero, add_zero, smul_eq_mul]

theorem diffOpKApply_constT_mul (P : DiffOpK k n) {c : U} (hc : c ∈ constT k n U) (u : U) :
    diffOpKApply k n U P (c * u) = c * diffOpKApply k n U P u := by
  rw [diffOpKApply_apply_eq_sum, diffOpKApply_apply_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [extDerivT_iterate_constT_mul k n U hc]
  ring

theorem diffOpKApply_sum_right {ι : Type*} (s : Finset ι) (P : DiffOpK k n) (f : ι → U) :
    diffOpKApply k n U P (∑ i ∈ s, f i) = ∑ i ∈ s, diffOpKApply k n U P (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [diffOpKApply_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, diffOpKApply_add_right, ih, Finset.sum_insert ha]

/-- The `C_t`-vector space of solutions of `P(y) = 0` in `U` (`main.tex:495`). -/
def solSpace (P : DiffOpK k n) : Submodule (constT k n U) U where
  carrier := { y : U | diffOpKApply k n U P y = 0 }
  add_mem' {a b} ha hb := by
    change diffOpKApply k n U P (a + b) = 0
    rw [diffOpKApply_add_right, ha, hb, add_zero]
  zero_mem' := diffOpKApply_zero_right k n U P
  smul_mem' c {x} hx := by
    change diffOpKApply k n U P ((c : U) * x) = 0
    rw [diffOpKApply_constT_mul k n U P c.prop, hx, mul_zero]

theorem mem_solSpace_iff (P : DiffOpK k n) (y : U) :
    y ∈ solSpace k n U P ↔ diffOpKApply k n U P y = 0 := by rfl

theorem solSpace_mono_of_rightDivides {P Q : DiffOpK k n}
    (h : RightDivides k (ParamRatFunc k n) P Q) :
    solSpace k n U P ≤ solSpace k n U Q := by
  intro y hy
  rcases (rightDivides_iff k _).mp h with ⟨A, rfl⟩
  rw [mem_solSpace_iff, diffOpKApply_mul, (mem_solSpace_iff k n U P y).mp hy,
    diffOpKApply_zero_right]

theorem solSpace_monicNormalize {P : DiffOpK k n} (hP : P ≠ 0) :
    solSpace k n U (monicNormalize k (ParamRatFunc k n) P) = solSpace k n U P := by
  apply le_antisymm
  · exact solSpace_mono_of_rightDivides k n U
      ((rightDivides_monicNormalize_iff k _ hP P).mpr (rightDivides_refl k _ P))
  · exact solSpace_mono_of_rightDivides k n U (rightDivides_monicNormalize k _ P)

theorem extDerivX_diffOpKApply_embedOpT (L : DiffOpT k) (l : Fin n) (u : U) :
    extDerivX k n U l (diffOpKApply k n U (embedOpT k n L) u) =
      diffOpKApply k n U (embedOpT k n L) (extDerivX k n U l u) := by
  have hcomm_iter : ∀ (r : ℕ) (v : U),
      extDerivX k n U l ((extDerivT k n U : U → U)^[r] v) =
        (extDerivT k n U : U → U)^[r] (extDerivX k n U l v) := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro v
      rw [Function.iterate_succ_apply', extDerivX_eq, extDerivT_eq, DiffExtension.deriv_comm,
        ← extDerivX_eq, ← extDerivT_eq, ih, Function.iterate_succ_apply']
  rw [diffOpKApply_apply_eq_sum, diffOpKApply_apply_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [embedOpT_coeff, Derivation.leibniz,
    (mem_constX_iff k n U _).mp (ratFuncToParam_mem_constX k n U (L.coeff i)) l,
    smul_zero, add_zero, smul_eq_mul, hcomm_iter]

/-- `∂_{x_l}` preserves the solution space of any `L ∈ k(t)⟨∂_t⟩` (`main.tex:502-504`). -/
theorem extDerivX_mem_solSpace_embedOpT (L : DiffOpT k) (l : Fin n) {y : U}
    (hy : y ∈ solSpace k n U (embedOpT k n L)) :
    extDerivX k n U l y ∈ solSpace k n U (embedOpT k n L) := by
  rw [mem_solSpace_iff, ← extDerivX_diffOpKApply_embedOpT, (mem_solSpace_iff k n U _ y).mp hy,
    map_zero]

/-- Any `ord(P) + 1` solutions of a nonzero `P ∈ K⟨∂_t⟩` have vanishing Wronskian. -/
theorem wronskian_eq_zero_of_solSpace_succ {P : DiffOpK k n} (hP : P ≠ 0)
    (v : Fin (opDeg k (ParamRatFunc k n) P + 1) → U)
    (hv : ∀ j, v j ∈ solSpace k n U P) :
    (extDerivTConst k n U).wronskian v = 0 := by
  let Pmon := monicNormalize k (ParamRatFunc k n) P
  have hPmon : IsMonicOp k (ParamRatFunc k n) Pmon := monicNormalize_isMonicOp k _ hP
  have hdeg : opDeg k (ParamRatFunc k n) Pmon = opDeg k (ParamRatFunc k n) P :=
    monicNormalize_opDeg k _ hP
  let d := opDeg k (ParamRatFunc k n) P
  rw [Derivation.wronskian_def]
  let W : Matrix (Fin (d + 1)) (Fin (d + 1)) U :=
    Matrix.of fun i j ↦ (extDerivTConst k n U : U → U)^[i.val] (v j)
  let w : Fin (d + 1) → U := fun r ↦ algebraMap (ParamRatFunc k n) U (Pmon.coeff r.val)
  have hw_ne : w ≠ 0 := by
    intro h0
    have hlast := congrFun h0 (Fin.last d)
    have h1 : w (Fin.last d) = 1 := by
      dsimp only [w, Fin.last, d]
      rw [← hdeg, ← opLC_eq, (isMonicOp_iff k _).mp hPmon, map_one]
    rw [h1] at hlast
    exact one_ne_zero hlast
  have hwW : w ᵥ* W = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, W, Matrix.of_apply, Pi.zero_apply, w,
      extDerivTConst_iterate]
    have hsol : diffOpKApply k n U Pmon (v j) = 0 := by
      have hmem : v j ∈ solSpace k n U Pmon := by
        rw [solSpace_monicNormalize k n U hP]; exact hv j
      exact (mem_solSpace_iff k n U Pmon (v j)).mp hmem
    rw [diffOpKApply_apply_eq_sum, hdeg, ← Fin.sum_univ_eq_sum_range] at hsol
    exact hsol
  exact Matrix.exists_vecMul_eq_zero_iff.mp ⟨w, hw_ne, hwW⟩

/-- No `ord(P) + 1` solutions of a nonzero `P ∈ K⟨∂_t⟩` can be `C_t`-linearly independent. -/
theorem not_linearIndependent_solSpace_succ {P : DiffOpK k n} (hP : P ≠ 0)
    (v : Fin (opDeg k (ParamRatFunc k n) P + 1) → U)
    (hv : ∀ j, v j ∈ solSpace k n U P) :
    ¬ LinearIndependent (constT k n U) v := fun hind ↦
  (extDerivTConst k n U).wronskian_ne_zero_of_linearIndependent
    (extDerivTConst_const k n U) hind (wronskian_eq_zero_of_solSpace_succ k n U hP v hv)

/-- Any `ord(P)` `C_t`-linearly independent solutions of `P ≠ 0` span `solSpace P` over `C_t`. -/
theorem solSpace_span_of_linearIndependent {P : DiffOpK k n} (hP : P ≠ 0)
    {v : Fin (opDeg k (ParamRatFunc k n) P) → U}
    (hv : ∀ i, v i ∈ solSpace k n U P) (hind : LinearIndependent (constT k n U) v)
    {y : U} (hy : y ∈ solSpace k n U P) :
    ∃ c : Fin (opDeg k (ParamRatFunc k n) P) → constT k n U, y = ∑ i, (c i : U) * v i := by
  let d := opDeg k (ParamRatFunc k n) P
  let w : Fin (d + 1) → U := Fin.snoc v y
  have hw_sol : ∀ j, w j ∈ solSpace k n U P := by
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa [w] using hy
    · simpa [w] using hv i
  have hnot := not_linearIndependent_solSpace_succ k n U hP w hw_sol
  rw [Fintype.linearIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨g, hsum, j₀, hj₀⟩ := hnot
  have hglast : g (Fin.last d) ≠ 0 := by
    intro h0
    rw [Fin.sum_univ_castSucc, h0, zero_smul, add_zero] at hsum
    have hall : ∀ i : Fin d, g i.castSucc = 0 :=
      Fintype.linearIndependent_iff.mp hind (fun i ↦ g i.castSucc) (by simpa [w, d] using hsum)
    refine Fin.lastCases (fun h ↦ h h0) (fun i h ↦ h (hall i)) j₀ hj₀
  rw [Fin.sum_univ_castSucc] at hsum
  refine ⟨fun i ↦ -(g i.castSucc / g (Fin.last d)), ?_⟩
  have heq : (g (Fin.last d) : U) * y = -(∑ i : Fin d, (g i.castSucc : U) * v i) := by
    have hsum' : ∑ i : Fin d, (g i.castSucc : U) * v i + (g (Fin.last d) : U) * y = 0 := by
      simpa [w, d, Subfield.smul_def] using hsum
    exact eq_neg_of_add_eq_zero_right hsum'
  have hglastU : (g (Fin.last d) : U) ≠ 0 := fun h ↦ hglast (Subtype.ext h)
  have hmul := congrArg (fun z : U ↦ (g (Fin.last d) : U)⁻¹ * z) heq
  rw [← mul_assoc, inv_mul_cancel₀ hglastU, one_mul, mul_neg, Finset.mul_sum,
    ← Finset.sum_neg_distrib] at hmul
  rw [hmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change _ = -((g i.castSucc : U) / (g (Fin.last d) : U)) * v i
  ring

/-- The intersection of solution spaces equals the solution space of the `gcrd`. -/
theorem solSpace_inf_eq_gcrd {P Q : DiffOpK k n} (h : P ≠ 0 ∨ Q ≠ 0) :
    solSpace k n U P ⊓ solSpace k n U Q = solSpace k n U (gcrd k (ParamRatFunc k n) P Q) := by
  have hG := (isGcrd_iff k _).mp (gcrd_spec k (ParamRatFunc k n) (P := P) (Q := Q) h)
  apply le_antisymm
  · intro y ⟨hyP, hyQ⟩
    obtain ⟨A, B, hAB⟩ := exists_bezout_gcrd k (ParamRatFunc k n) (P := P) (Q := Q) h
    rw [mem_solSpace_iff, hAB, diffOpKApply_add_left, diffOpKApply_mul, diffOpKApply_mul,
      (mem_solSpace_iff k n U P y).mp hyP, (mem_solSpace_iff k n U Q y).mp hyQ,
      diffOpKApply_zero_right, diffOpKApply_zero_right, add_zero]
  · exact le_inf (solSpace_mono_of_rightDivides k n U hG.2.1)
      (solSpace_mono_of_rightDivides k n U hG.2.2.1)

section LinearlyDiffClosedSpace

variable [CharZero k] [LinearlyDiffClosed k n U]

/-- Existence of a `C_t`-basis of `solSpace P` of cardinality `ord(P)` (`main.tex:495`). -/
theorem exists_solSpace_basis {P : DiffOpK k n} (hP : P ≠ 0) :
    ∃ v : Fin (opDeg k (ParamRatFunc k n) P) → U,
      (∀ i, v i ∈ solSpace k n U P) ∧
      LinearIndependent (constT k n U) v ∧
      (∀ y ∈ solSpace k n U P,
        ∃ c : Fin (opDeg k (ParamRatFunc k n) P) → constT k n U, y = ∑ i, (c i : U) * v i) := by
  obtain ⟨v, hsol, hind⟩ := LinearlyDiffClosed.exists_sol_basis (k := k) (n := n) (U := U) P hP
  exact ⟨v, fun i ↦ (mem_solSpace_iff k n U P (v i)).mpr (hsol i), hind,
    fun y hy ↦ solSpace_span_of_linearIndependent k n U hP
      (fun i ↦ (mem_solSpace_iff k n U P (v i)).mpr (hsol i)) hind hy⟩

/-- Exact dimension of the solution space over `C_t` (`main.tex:495`, Singer Cor. 1.2.12). -/
theorem solSpace_finrank {P : DiffOpK k n} (hP : P ≠ 0) :
    Module.Finite (constT k n U) (solSpace k n U P) ∧
      Module.finrank (constT k n U) (solSpace k n U P) = opDeg k (ParamRatFunc k n) P := by
  obtain ⟨v, hv, hind, hspan⟩ := exists_solSpace_basis k n U hP
  let vSub : Fin (opDeg k (ParamRatFunc k n) P) → solSpace k n U P := fun i ↦ ⟨v i, hv i⟩
  have hindSub : LinearIndependent (constT k n U) vSub := by
    rw [Fintype.linearIndependent_iff] at hind ⊢
    intro g hg
    have hval : ∑ i, g i • v i = 0 := by
      simpa [vSub, Subfield.smul_def] using congrArg Subtype.val hg
    exact hind g hval
  have hspanSub : ⊤ ≤ Submodule.span (constT k n U) (Set.range vSub) := by
    intro x _
    obtain ⟨c, hc⟩ := hspan x.val x.prop
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨c, Subtype.ext ?_⟩
    simpa [vSub, Subfield.smul_def] using hc.symm
  let b : Module.Basis (Fin (opDeg k (ParamRatFunc k n) P)) (constT k n U) (solSpace k n U P) :=
    Module.Basis.mk hindSub hspanSub
  exact ⟨Module.Finite.of_basis b, by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]⟩

/-- Inclusion of solution spaces characterizes right-divisibility in `K⟨∂_t⟩`. -/
theorem solSpace_le_iff_rightDivides {P L : DiffOpK k n} (hP : P ≠ 0) :
    solSpace k n U P ≤ solSpace k n U L ↔ RightDivides k (ParamRatFunc k n) P L := by
  constructor
  · intro hle
    have hdiv_eq := (rightDiv_add_rightMod k (ParamRatFunc k n) L hP).symm
    have hdiv_rem := rightMod_spec k (ParamRatFunc k n) L hP
    have hPR : solSpace k n U P ≤ solSpace k n U (rightMod k (ParamRatFunc k n) L P) := by
      intro y hy
      rw [mem_solSpace_iff]
      have h1 := congrArg (fun T ↦ diffOpKApply k n U T y) hdiv_eq
      rw [diffOpKApply_add_left, diffOpKApply_mul, (mem_solSpace_iff k n U P y).mp hy,
        diffOpKApply_zero_right, zero_add, (mem_solSpace_iff k n U L y).mp (hle hy)] at h1
      exact h1.symm
    by_cases hR0 : rightMod k (ParamRatFunc k n) L P = 0
    · refine (rightDivides_iff k _).mpr ⟨rightDiv k (ParamRatFunc k n) L P, ?_⟩
      rw [hR0, add_zero] at hdiv_eq
      exact hdiv_eq
    · exfalso
      have hRlt : opDeg k (ParamRatFunc k n) (rightMod k (ParamRatFunc k n) L P) <
          opDeg k (ParamRatFunc k n) P := hdiv_rem.resolve_left hR0
      have hfinP := solSpace_finrank k n U hP
      have hfinR := solSpace_finrank k n U hR0
      have : Module.Finite (constT k n U) (solSpace k n U (rightMod k (ParamRatFunc k n) L P)) :=
        hfinR.1
      have hle_fr : Module.finrank (constT k n U) (solSpace k n U P) ≤
          Module.finrank (constT k n U) (solSpace k n U (rightMod k (ParamRatFunc k n) L P)) :=
        Submodule.finrank_mono hPR
      rw [hfinP.2, hfinR.2] at hle_fr
      omega
  · exact solSpace_mono_of_rightDivides k n U

/-- The solution space of `lclm(P, Q)` is the sum of the solution spaces of `P` and `Q`
(`main.tex:750`). -/
theorem solSpace_lclm {P Q : DiffOpK k n} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    solSpace k n U (lclm k (ParamRatFunc k n) P Q) = solSpace k n U P ⊔ solSpace k n U Q := by
  have hM := (isLclm_iff k _).mp (lclm_spec k (ParamRatFunc k n) hP hQ)
  have hMne : lclm k (ParamRatFunc k n) P Q ≠ 0 := isMonicOp_ne_zero k _ hM.1
  have hG := (isGcrd_iff k _).mp (gcrd_spec k (ParamRatFunc k n) (P := P) (Q := Q) (Or.inl hP))
  have hGne : gcrd k (ParamRatFunc k n) P Q ≠ 0 := isMonicOp_ne_zero k _ hG.1
  have hle : solSpace k n U P ⊔ solSpace k n U Q ≤
      solSpace k n U (lclm k (ParamRatFunc k n) P Q) :=
    sup_le (solSpace_mono_of_rightDivides k n U hM.2.1)
      (solSpace_mono_of_rightDivides k n U hM.2.2.1)
  have hfinP := solSpace_finrank k n U hP
  have hfinQ := solSpace_finrank k n U hQ
  have hfinM := solSpace_finrank k n U hMne
  have hfinG := solSpace_finrank k n U hGne
  have : Module.Finite (constT k n U) (solSpace k n U P) := hfinP.1
  have : Module.Finite (constT k n U) (solSpace k n U Q) := hfinQ.1
  have : Module.Finite (constT k n U) (solSpace k n U (lclm k (ParamRatFunc k n) P Q)) := hfinM.1
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (solSpace k n U P) (solSpace k n U Q)
  rw [solSpace_inf_eq_gcrd k n U (Or.inl hP), hfinP.2, hfinQ.2, hfinG.2] at hgrass
  have hdeg := lclm_opDeg_add_gcrd_opDeg k (ParamRatFunc k n) hP hQ
  have hfr_eq : Module.finrank (constT k n U)
      (↥(solSpace k n U P ⊔ solSpace k n U Q)) =
      Module.finrank (constT k n U) (solSpace k n U (lclm k (ParamRatFunc k n) P Q)) := by
    rw [hfinM.2]; omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hfr_eq).symm

end LinearlyDiffClosedSpace

/-- `lclm(P₁, P₂)` is `(x, t)`-separable iff both `P₁` and `P₂` are (`main.tex:750`). -/
theorem isSeparableOp_lclm_iff {P₁ P₂ : DiffOpK k n} (hP₁ : P₁ ≠ 0) (hP₂ : P₂ ≠ 0) :
    IsSeparableOp k n (lclm k (ParamRatFunc k n) P₁ P₂) ↔
      IsSeparableOp k n P₁ ∧ IsSeparableOp k n P₂ := by
  have hM := (isLclm_iff k _).mp (lclm_spec k (ParamRatFunc k n) hP₁ hP₂)
  have hMne : lclm k (ParamRatFunc k n) P₁ P₂ ≠ 0 := isMonicOp_ne_zero k _ hM.1
  rw [isSeparableOp_iff, isSeparableOp_iff, isSeparableOp_iff]
  constructor
  · rintro ⟨_, L, hL, hML⟩
    exact ⟨⟨hP₁, L, hL, rightDivides_trans k _ hM.2.1 hML⟩,
      ⟨hP₂, L, hL, rightDivides_trans k _ hM.2.2.1 hML⟩⟩
  · rintro ⟨⟨_, L₁, hL₁, hP₁L₁⟩, ⟨_, L₂, hL₂, hP₂L₂⟩⟩
    let L := lclm k (RatFunc k) L₁ L₂
    have hLspec := (isLclm_iff k _).mp (lclm_spec k (RatFunc k) hL₁ hL₂)
    have hLne : L ≠ 0 := isMonicOp_ne_zero k _ hLspec.1
    refine ⟨hMne, L, hLne, hM.2.2.2 (embedOpT k n L) ?_ ?_⟩
    · rcases (rightDivides_iff k _).mp hLspec.2.1 with ⟨A, hA⟩
      exact rightDivides_trans k _ hP₁L₁
        ((rightDivides_iff k _).mpr ⟨embedOpT k n A, by rw [← map_mul, ← hA]⟩)
    · rcases (rightDivides_iff k _).mp hLspec.2.2.1 with ⟨B, hB⟩
      exact rightDivides_trans k _ hP₂L₂
        ((rightDivides_iff k _).mpr ⟨embedOpT k n B, by rw [← map_mul, ← hB]⟩)

end SolutionSpace

section LemmaSolutions

variable (k : Type*) [Field k] [CharZero k] (n : ℕ)
variable (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
  [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U] [LinearlyDiffClosed k n U]

/-- **Lemma `LM:solutions`** (`main.tex:496-522`):
If `L ∈ k(t)⟨∂_t⟩ \ {0}`, then the solution space of `L(y) = 0` in `U` has a `C_t`-basis
consisting of elements in `C_x`. -/
theorem solutions_lemma {L : DiffOpT k} (hL : L ≠ 0) :
    ∃ v : Fin (opDeg k (RatFunc k) L) → U,
      (∀ i, v i ∈ constX k n U) ∧
      (∀ i, v i ∈ solSpace k n U (embedOpT k n L)) ∧
      LinearIndependent (constT k n U) v ∧
      (∀ y ∈ solSpace k n U (embedOpT k n L),
        ∃ c : Fin (opDeg k (RatFunc k) L) → constT k n U, y = ∑ i, (c i : U) * v i) := by
  have hLemb : embedOpT k n L ≠ 0 := (embedOpT_eq_zero_iff k n L).not.mpr hL
  obtain ⟨v₀, hv₀, hind₀, hspan₀⟩ := exists_solSpace_basis k n U hLemb
  have hdeg : opDeg k (ParamRatFunc k n) (embedOpT k n L) = opDeg k (RatFunc k) L :=
    embedOpT_opDeg k n L
  let d := opDeg k (RatFunc k) L
  let v : Fin d → U := fun i ↦ v₀ (i.cast hdeg.symm)
  have hv_sol : ∀ i, v i ∈ solSpace k n U (embedOpT k n L) := fun i ↦ hv₀ _
  have hind : LinearIndependent (constT k n U) v :=
    hind₀.comp (Fin.cast hdeg.symm) (Fin.cast_injective hdeg.symm)
  have hspan : ∀ y ∈ solSpace k n U (embedOpT k n L),
      ∃ c : Fin d → constT k n U, y = ∑ i, (c i : U) * v i := by
    intro y hy
    obtain ⟨c₀, hc₀⟩ := hspan₀ y hy
    refine ⟨fun i ↦ c₀ (i.cast hdeg.symm), ?_⟩
    rw [hc₀]
    exact (Equiv.sum_comp (finCongr hdeg.symm)
      (fun j ↦ (c₀ j : U) * v₀ j)).symm
  have hcoeff_ex : ∀ (l : Fin n) (r : Fin d),
      ∃ c : Fin d → constT k n U, extDerivX k n U l (v r) = ∑ m : Fin d, (c m : U) * v m :=
    fun l r ↦ hspan _ (extDerivX_mem_solSpace_embedOpT k n U L l (hv_sol r))
  choose cA hcA using hcoeff_ex
  let A : Fin n → Matrix (Fin d) (Fin d) U := fun l ↦ Matrix.of fun r m ↦ (cA l r m : U)
  have hAt : ∀ (l : Fin n) (r c : Fin d), extDerivT k n U (A l r c) = 0 := fun l r c ↦
    (mem_constT_iff k n U _).mp (cA l r c).prop
  have hdx_v : ∀ (l : Fin n) (r : Fin d),
      extDerivX k n U l (v r) = ∑ m : Fin d, A l r m * v m := hcA
  have hAint : ∀ (i j : Fin n) (r c : Fin d),
      extDerivX k n U i (A j r c) - extDerivX k n U j (A i r c) =
        (A i * A j - A j * A i) r c := by
    intro i j r
    have hcomm : extDerivX k n U i (extDerivX k n U j (v r)) =
        extDerivX k n U j (extDerivX k n U i (v r)) := by
      rw [extDerivX_eq, extDerivX_eq, DiffExtension.deriv_comm]
    have hexpand : ∀ (a b : Fin n),
        extDerivX k n U a (extDerivX k n U b (v r)) =
          ∑ c : Fin d, (extDerivX k n U a (A b r c) + (A b * A a) r c) * v c := by
      intro a b
      rw [hdx_v b r, map_sum]
      have h1 : ∑ m : Fin d, extDerivX k n U a (A b r m * v m) =
          ∑ m : Fin d, extDerivX k n U a (A b r m) * v m +
            ∑ m : Fin d, ∑ c : Fin d, (A b r m * A a m c) * v c := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hdx_v a m, Finset.mul_sum, add_comm]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun c _ ↦ by ring
      rw [h1, Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Matrix.mul_apply, add_mul, Finset.sum_mul]
    rw [hexpand i j, hexpand j i] at hcomm
    have hzero : ∑ c : Fin d,
        (⟨(extDerivX k n U i (A j r c) + (A j * A i) r c) -
            (extDerivX k n U j (A i r c) + (A i * A j) r c), by
          have hmem : ∀ (a b : Fin n) (m : Fin d),
              extDerivX k n U a (A b r m) + (A b * A a) r m ∈ constT k n U := by
            intro a b m
            refine (constT k n U).add_mem
              (extDerivX_mem_constT k n U a (cA b r m).prop) ?_
            rw [Matrix.mul_apply]
            exact (constT k n U).sum_mem fun s _ ↦
              (constT k n U).mul_mem (cA b r s).prop (cA a s m).prop
          exact (constT k n U).sub_mem (hmem i j c) (hmem j i c)⟩ : constT k n U) • v c = 0 := by
      have hsub : ∑ c : Fin d, (extDerivX k n U i (A j r c) + (A j * A i) r c) * v c -
          ∑ c : Fin d, (extDerivX k n U j (A i r c) + (A i * A j) r c) * v c = 0 :=
        sub_eq_zero.mpr hcomm
      rw [← Finset.sum_sub_distrib] at hsub
      rw [← hsub]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      change _ * v c = _
      ring
    intro c
    have hc0 := congrArg Subtype.val (Fintype.linearIndependent_iff.mp hind _ hzero c)
    simp only [ZeroMemClass.coe_zero] at hc0
    rw [Matrix.sub_apply]
    linear_combination hc0
  obtain ⟨G, hGdet, hGt, hGx⟩ :=
    LinearlyDiffClosed.exists_integrable_matrix_sol (k := k) (n := n) (U := U) d A hAt hAint
  let Ginv : Matrix (Fin d) (Fin d) U := G.det⁻¹ • G.adjugate
  have hGmul : G * Ginv = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hGdet, one_smul]
  have hGinvMul : Ginv * G = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hGdet, one_smul]
  have hGinv_t : ∀ r c, extDerivT k n U (Ginv r c) = 0 := by
    have h1 : Ginv.map (extDerivT k n U) * G = 0 := by
      ext r c
      have h0 : extDerivT k n U ((Ginv * G) r c) = 0 := by
        rw [hGinvMul]
        by_cases hrc : r = c
        · subst hrc; simp
        · simp [Matrix.one_apply_ne hrc]
      rw [Matrix.mul_apply, map_sum] at h0
      rw [Matrix.mul_apply, Matrix.zero_apply, ← h0]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Derivation.leibniz, hGt m c, smul_zero, zero_add, smul_eq_mul, Matrix.map_apply,
        mul_comm]
    have h2 := congrArg (fun M ↦ M * Ginv) h1
    rw [Matrix.zero_mul, Matrix.mul_assoc, hGmul, Matrix.mul_one] at h2
    exact fun r c ↦ congrFun (congrFun h2 r) c
  have hGinv_x : ∀ (l : Fin n) (r c : Fin d),
      extDerivX k n U l (Ginv r c) = -(Ginv * A l) r c := by
    intro l
    have h1 : Ginv.map (extDerivX k n U l) * G + Ginv * (A l * G) = 0 := by
      ext r c
      have h0 : extDerivX k n U l ((Ginv * G) r c) = 0 := by
        rw [hGinvMul]
        by_cases hrc : r = c
        · subst hrc; simp
        · simp [Matrix.one_apply_ne hrc]
      rw [Matrix.mul_apply, map_sum] at h0
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply,
        ← Finset.sum_add_distrib, ← h0]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hGx l m c, Matrix.map_apply]
      ring
    have h2 : Ginv.map (extDerivX k n U l) * G = -(Ginv * A l) * G := by
      rw [Matrix.neg_mul, Matrix.mul_assoc]
      exact eq_neg_of_add_eq_zero_left h1
    have h3 := congrArg (fun M ↦ M * Ginv) h2
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hGmul, Matrix.mul_one, Matrix.mul_one] at h3
    intro r c
    have h4 := congrFun (congrFun h3 r) c
    simpa [Matrix.map_apply] using h4
  let vbar : Fin d → U := fun r ↦ ∑ m : Fin d, Ginv r m * v m
  have hvbar_x : ∀ r, vbar r ∈ constX k n U := by
    intro r
    rw [mem_constX_iff]
    intro l
    dsimp only [vbar]
    rw [map_sum]
    have hexp : ∑ m : Fin d, extDerivX k n U l (Ginv r m * v m) =
        ∑ m : Fin d, -(Ginv * A l) r m * v m +
          ∑ m : Fin d, ∑ j : Fin d, (Ginv r m * A l m j) * v j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hGinv_x l r m, hdx_v l m,
        Finset.mul_sum, add_comm]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp, Finset.sum_comm]
    have hneg : ∑ j : Fin d, ∑ m : Fin d, (Ginv r m * A l m j) * v j =
        ∑ j : Fin d, (Ginv * A l) r j * v j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, Matrix.mul_apply]
    rw [hneg, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ by ring
  have hvbar_sol : ∀ r, vbar r ∈ solSpace k n U (embedOpT k n L) := by
    intro r
    refine (solSpace k n U (embedOpT k n L)).sum_mem fun m _ ↦ ?_
    exact (solSpace k n U (embedOpT k n L)).smul_mem
      ⟨Ginv r m, (mem_constT_iff k n U _).mpr (hGinv_t r m)⟩ (hv_sol m)
  have hvbar_ind : LinearIndependent (constT k n U) vbar := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmem_m : ∀ m : Fin d, ∑ r : Fin d, (g r : U) * Ginv r m ∈ constT k n U := fun m ↦
      (constT k n U).sum_mem fun r _ ↦
        (constT k n U).mul_mem (g r).prop ((mem_constT_iff k n U _).mpr (hGinv_t r m))
    have hsum : ∑ m : Fin d,
        (⟨∑ r : Fin d, (g r : U) * Ginv r m, hmem_m m⟩ : constT k n U) • v m = 0 := by
      have h1 : ∑ m : Fin d, (∑ r : Fin d, (g r : U) * Ginv r m) * v m =
          ∑ r : Fin d, g r • vbar r := by
        simp only [Subfield.smul_def, smul_eq_mul, vbar, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
      change ∑ m : Fin d, (∑ r : Fin d, (g r : U) * Ginv r m) * v m = 0
      rw [h1, hg]
    have hvec : (fun r ↦ (g r : U)) ᵥ* Ginv = 0 := by
      ext m
      exact congrArg Subtype.val (Fintype.linearIndependent_iff.mp hind _ hsum m)
    have hgU : (fun r ↦ (g r : U)) = 0 := by
      have h1 := congrArg (fun u ↦ u ᵥ* G) hvec
      rw [Matrix.zero_vecMul, Matrix.vecMul_vecMul, hGinvMul, Matrix.vecMul_one] at h1
      exact h1
    intro r
    exact Subtype.ext (congrFun hgU r)
  refine ⟨vbar, hvbar_x, hvbar_sol, hvbar_ind, fun y hy ↦ ?_⟩
  have h1 := solSpace_span_of_linearIndependent k n U hLemb
    (v := fun i ↦ vbar (i.cast hdeg))
    (fun i ↦ hvbar_sol _)
    (hvbar_ind.comp (Fin.cast hdeg) (Fin.cast_injective hdeg)) hy
  obtain ⟨c₀, hc₀⟩ := h1
  refine ⟨fun i ↦ c₀ (i.cast hdeg.symm), ?_⟩
  rw [hc₀]
  exact (Equiv.sum_comp (finCongr hdeg.symm)
    (fun j ↦ (c₀ j : U) * vbar (j.cast hdeg))).symm

end LemmaSolutions

section LiteralCorSolutionsDisproof

variable (k : Type*) [Field k] [CharZero k]

/-- The explicit `(x, t)`-separable operator `P = ∂_t^2 - (2 x₂ / (x₁ + 2 x₂ t)) ∂_t` in
`K⟨∂_t⟩` (`n = 2`), witnessing the failure of the literal statement of `COR:solutions`
(`main.tex:524-542`). -/
def corSolutionsCounterexampleOp : DiffOpK k 2 :=
  let a : ParamRatFunc k 2 :=
    (2 * varX k 2 1) / (varX k 2 0 + 2 * varX k 2 1 * varT k 2)
  OreExtension.X ^ 2 - OreExtension.C a * OreExtension.X

/-- **Disproof of literal `COR:solutions`** (`main.tex:524-542`, Case-1 source note):
For `n = 2`, the operator `P = ∂_t^2 - (2 x₂ / (x₁ + 2 x₂ t)) ∂_t` is monic and `(x, t)`-separable
(it right-divides `∂_t^3 ∈ k(t)⟨∂_t⟩`), yet its solution `y = x₁ t + x₂ t^2 ∈ Sol_U(P)` cannot be
written as a `C_t`-linear combination of elements of `C_x ∩ Sol_U(P)` (since every
`h ∈ C_x ∩ Sol_U(P)` satisfies `∂_t(h) = 0`). -/
theorem cor_solutions_literal_counterexample (U : Type*) [Field U] [Algebra k U]
    [Algebra (ParamRatFunc k 2) U] [IsScalarTower k (ParamRatFunc k 2) U]
    [DiffExtension k 2 U] :
    IsMonicOp k (ParamRatFunc k 2) (corSolutionsCounterexampleOp k) ∧
      IsSeparableOp k 2 (corSolutionsCounterexampleOp k) ∧
      ∃ y ∈ solSpace k 2 U (corSolutionsCounterexampleOp k),
        ¬ ∃ (s : ℕ) (g h : Fin s → U),
            (∀ i, g i ∈ constT k 2 U) ∧
            (∀ i, h i ∈ constX k 2 U ∧ h i ∈ solSpace k 2 U (corSolutionsCounterexampleOp k)) ∧
            y = ∑ i, g i * h i := by
  let x₀ : ParamRatFunc k 2 := varX k 2 0
  let x₁ : ParamRatFunc k 2 := varX k 2 1
  let t : ParamRatFunc k 2 := varT k 2
  let denom : ParamRatFunc k 2 := x₀ + 2 * x₁ * t
  let a : ParamRatFunc k 2 := (2 * x₁) / denom
  have h2ne : (2 : ParamRatFunc k 2) ≠ 0 := by
    intro h0
    apply (two_ne_zero : (2 : k) ≠ 0)
    apply (algebraMap k (ParamRatFunc k 2)).injective
    simpa only [map_ofNat, map_zero] using h0
  have hx₁_ne : x₁ ≠ 0 := by
    intro h0
    have hd := congrArg (derivX k 2 1) h0
    simp only [x₁, derivX_varX_self, map_zero] at hd
    exact one_ne_zero hd
  have hdx0_2 : derivX k 2 0 (2 : ParamRatFunc k 2) = 0 := by
    rw [← map_ofNat (algebraMap k (ParamRatFunc k 2)) 2, Derivation.map_algebraMap]
  have hdx0_denom_K : derivX k 2 0 denom = 1 := by
    dsimp only [denom, x₀, x₁, t]
    rw [map_add, derivX_varX_self, Derivation.leibniz, derivX_varT, smul_zero, zero_add,
      Derivation.leibniz, derivX_varX_of_ne k 2 (by decide : (1 : Fin 2) ≠ 0), smul_zero,
      hdx0_2, smul_zero, add_zero, smul_zero, add_zero]
  have hdenom_ne : denom ≠ 0 := by
    intro h0
    have hd := congrArg (derivX k 2 0) h0
    rw [hdx0_denom_K, map_zero] at hd
    exact one_ne_zero hd
  have hdt_2 : derivT k 2 (2 : ParamRatFunc k 2) = 0 := by
    rw [← map_ofNat (algebraMap k (ParamRatFunc k 2)) 2, Derivation.map_algebraMap]
  have hdt_denom : derivT k 2 denom = 2 * x₁ := by
    dsimp only [denom, x₀, x₁, t]
    rw [map_add, derivT_varX, zero_add, Derivation.leibniz, derivT_varT, smul_eq_mul, mul_one,
      Derivation.leibniz, derivT_varX, smul_zero, hdt_2, smul_zero, add_zero, smul_zero, add_zero]
  have hdt_a : derivT k 2 a = -(a ^ 2) := by
    dsimp only [a]
    rw [derivation_div, hdt_denom]
    have hd2x1 : derivT k 2 (2 * x₁) = 0 := by
      rw [Derivation.leibniz, derivT_varX, smul_zero, hdt_2, smul_zero, add_zero]
    rw [hd2x1, mul_zero, zero_sub]
    field_simp [hdenom_ne]
  have hfactor : (OreExtension.X + OreExtension.C a) * corSolutionsCounterexampleOp k =
      embedOpT k 2 (OreExtension.X ^ 3) := by
    have hXmul : ∀ c : ParamRatFunc k 2,
        (OreExtension.X : DiffOpK k 2) * OreExtension.C c =
          OreExtension.C c * OreExtension.X + OreExtension.C (derivT k 2 c) := fun c ↦ by
      simpa [derivToSigma_apply] using
        (OreExtension.X_mul_C (σ := AlgHom.id k (ParamRatFunc k 2))
          (δ := derivToSigma k (ParamRatFunc k 2) (derivT k 2)) c)
    have hPdef : corSolutionsCounterexampleOp k =
        OreExtension.X ^ 2 - OreExtension.C a * OreExtension.X := rfl
    rw [hPdef, map_pow, embedOpT_X, add_mul, mul_sub, mul_sub,
      show (OreExtension.X : DiffOpK k 2) * OreExtension.X ^ 2 = OreExtension.X ^ 3 by
        rw [← pow_succ'],
      ← mul_assoc (OreExtension.X : DiffOpK k 2), hXmul a, add_mul,
      show (OreExtension.C a * OreExtension.X : DiffOpK k 2) * OreExtension.X =
        OreExtension.C a * OreExtension.X ^ 2 by rw [mul_assoc, sq],
      ← mul_assoc (OreExtension.C a), ← OreExtension.C_mul, hdt_a, map_neg, neg_mul, ← sq]
    abel
  have hmon : IsMonicOp k (ParamRatFunc k 2) (corSolutionsCounterexampleOp k) := by
    have hPdef : corSolutionsCounterexampleOp k =
        OreExtension.X ^ 2 + OreExtension.C (-a) * OreExtension.X := by
      dsimp only [corSolutionsCounterexampleOp]; rw [map_neg, neg_mul, sub_eq_add_neg]
    have hdeg2 : opDeg k (ParamRatFunc k 2) (OreExtension.X ^ 2 : DiffOpK k 2) = 2 := by
      rw [opDeg_X_pow]
    have hdeg1 : opDeg k (ParamRatFunc k 2)
        (OreExtension.C (-a) * OreExtension.X : DiffOpK k 2) ≤ 1 := by
      by_cases ha0 : -a = 0
      · rw [ha0, map_zero, zero_mul, opDeg_zero]; omega
      · have hCne : (OreExtension.C (-a) : DiffOpK k 2) ≠ 0 := by
          intro h
          have hc := congrArg (fun q : DiffOpK k 2 ↦ q.coeff 0) h
          simp only [OreExtension.coeff_C, ↓reduceIte, OreExtension.coeff_zero] at hc
          exact ha0 hc
        rw [opDeg_mul k _ hCne (isMonicOp_ne_zero k _ (isMonicOp_X k _)), opDeg_C, opDeg_X]
    have hX2coeff : (OreExtension.X ^ 2 : DiffOpK k 2).coeff 2 = 1 := by
      rw [← one_mul (OreExtension.X ^ 2), ← OreExtension.C_one,
        OreExtension.C_mul_X_pow_eq_monomial, OreExtension.coeff_monomial]
      simp
    have hcoeff1 : (OreExtension.C (-a) * OreExtension.X : DiffOpK k 2).coeff 2 = 0 :=
      coeff_eq_zero_of_opDeg_lt k _ (P := OreExtension.C (-a) * OreExtension.X) (by omega)
    have hdegP : opDeg k (ParamRatFunc k 2) (corSolutionsCounterexampleOp k) = 2 := by
      rw [hPdef]
      apply le_antisymm
      · exact le_trans (opDeg_add_le k _ _ _) (max_le (le_of_eq hdeg2) (by omega))
      · apply le_opDeg_of_ne_zero k _
        rw [OreExtension.coeff_add, hcoeff1, add_zero, hX2coeff]
        exact one_ne_zero
    rw [isMonicOp_iff, opLC_eq, hdegP, hPdef, OreExtension.coeff_add, hcoeff1, add_zero, hX2coeff]
  have hX3ne : (OreExtension.X ^ 3 : DiffOpT k) ≠ 0 :=
    isMonicOp_ne_zero k (RatFunc k) (isMonicOp_X_pow k (RatFunc k) 3)
  have hsep : IsSeparableOp k 2 (corSolutionsCounterexampleOp k) :=
    (isSeparableOp_iff k 2).mpr ⟨isMonicOp_ne_zero k _ hmon, OreExtension.X ^ 3, hX3ne,
      (rightDivides_iff k _).mpr ⟨OreExtension.X + OreExtension.C a, hfactor.symm⟩⟩
  refine ⟨hmon, hsep, ?_⟩
  let y₀ : ParamRatFunc k 2 := x₀ * t + x₁ * t ^ 2
  let y : U := algebraMap (ParamRatFunc k 2) U y₀
  have hdy₀ : derivT k 2 y₀ = denom := by
    dsimp only [y₀, denom, x₀, x₁, t]
    rw [map_add, Derivation.leibniz, derivT_varT, derivT_varX, smul_zero, add_zero,
      smul_eq_mul, mul_one, Derivation.leibniz, Derivation.leibniz_pow, derivT_varT,
      derivT_varX, smul_zero, add_zero, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, pow_one,
      smul_eq_mul, mul_one]
    ring
  have hdy : extDerivT k 2 U y = algebraMap (ParamRatFunc k 2) U denom := by
    dsimp only [y]
    rw [extDerivT_algebraMap, hdy₀]
  have hd2y : extDerivT k 2 U (extDerivT k 2 U y) = algebraMap (ParamRatFunc k 2) U (2 * x₁) := by
    rw [hdy, extDerivT_algebraMap, hdt_denom]
  have hPapply : ∀ u : U,
      diffOpKApply k 2 U (corSolutionsCounterexampleOp k) u =
        extDerivT k 2 U (extDerivT k 2 U u) -
          algebraMap (ParamRatFunc k 2) U a * extDerivT k 2 U u := by
    intro u
    change diffOpKApply k 2 U (OreExtension.X ^ 2 - OreExtension.C a * OreExtension.X) u = _
    rw [sub_eq_add_neg, diffOpKApply_add_left, sq, diffOpKApply_mul, diffOpKApply_X,
      diffOpKApply_X, show -(OreExtension.C a * OreExtension.X : DiffOpK k 2) =
        OreExtension.C (-a) * OreExtension.X by rw [map_neg, neg_mul],
      diffOpKApply_mul, diffOpKApply_C, diffOpKApply_X, map_neg, neg_mul, ← sub_eq_add_neg]
  have hy_sol : y ∈ solSpace k 2 U (corSolutionsCounterexampleOp k) := by
    rw [mem_solSpace_iff, hPapply, hd2y, hdy, ← map_mul]
    have hprod : a * denom = 2 * x₁ := div_mul_cancel₀ _ hdenom_ne
    rw [hprod, sub_self]
  refine ⟨y, hy_sol, ?_⟩
  rintro ⟨s, g, h, hg, hh, hy_eq⟩
  have hh_constT : ∀ i, h i ∈ constT k 2 U := by
    intro i
    have hsol_i := (mem_solSpace_iff k 2 U _ (h i)).mp (hh i).2
    rw [hPapply] at hsol_i
    have hmul_eq : algebraMap (ParamRatFunc k 2) U denom *
        extDerivT k 2 U (extDerivT k 2 U (h i)) =
        algebraMap (ParamRatFunc k 2) U (2 * x₁) * extDerivT k 2 U (h i) := by
      have h1 : extDerivT k 2 U (extDerivT k 2 U (h i)) =
          algebraMap (ParamRatFunc k 2) U a * extDerivT k 2 U (h i) := sub_eq_zero.mp hsol_i
      rw [h1, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hdenom_ne]
    have hdx0_hi : ∀ r : ℕ, extDerivX k 2 U 0 ((extDerivT k 2 U : U → U)^[r] (h i)) = 0 := by
      intro r
      induction r with
      | zero => exact (mem_constX_iff k 2 U (h i)).mp (hh i).1 0
      | succ r ih =>
        rw [Function.iterate_succ_apply', extDerivX_eq, extDerivT_eq, DiffExtension.deriv_comm,
          ← extDerivX_eq, ← extDerivT_eq, ih, map_zero]
    have hdx0_denom : extDerivX k 2 U 0 (algebraMap (ParamRatFunc k 2) U denom) = 1 := by
      rw [extDerivX_eq, DiffExtension.deriv_algebraMap, ← derivX_eq, hdx0_denom_K, map_one]
    have hdx0_2x1 : extDerivX k 2 U 0 (algebraMap (ParamRatFunc k 2) U (2 * x₁)) = 0 := by
      rw [extDerivX_eq, DiffExtension.deriv_algebraMap, ← derivX_eq]
      have h1 : derivX k 2 0 (2 * x₁) = 0 := by
        rw [Derivation.leibniz, derivX_varX_of_ne k 2 (by decide : (1 : Fin 2) ≠ 0), smul_zero,
          hdx0_2, smul_zero, add_zero]
      rw [h1, map_zero]
    have hdx0_1 : extDerivX k 2 U 0 (extDerivT k 2 U (h i)) = 0 := by
      simpa only [Function.iterate_one] using hdx0_hi 1
    have hdx0_2' : extDerivX k 2 U 0 (extDerivT k 2 U (extDerivT k 2 U (h i))) = 0 := by
      simpa only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] using hdx0_hi 2
    have hd_both := congrArg (extDerivX k 2 U 0) hmul_eq
    rw [Derivation.leibniz, Derivation.leibniz, hdx0_denom, hdx0_2x1,
      hdx0_2', hdx0_1, smul_zero, smul_zero, smul_zero, zero_add, add_zero,
      smul_eq_mul, mul_one] at hd_both
    rw [hd_both, mul_zero] at hmul_eq
    have h2x1_U : algebraMap (ParamRatFunc k 2) U (2 * x₁) ≠ 0 := by
      intro h0
      exact mul_ne_zero h2ne hx₁_ne
        ((algebraMap (ParamRatFunc k 2) U).injective (h0.trans (map_zero _).symm))
    exact (mem_constT_iff k 2 U (h i)).mpr
      ((mul_eq_zero.mp hmul_eq.symm).resolve_left h2x1_U)
  have hy_constT : y ∈ constT k 2 U := by
    rw [hy_eq]
    exact (constT k 2 U).sum_mem fun i _ ↦ (constT k 2 U).mul_mem (hg i) (hh_constT i)
  have hdy0 : extDerivT k 2 U y = 0 := (mem_constT_iff k 2 U y).mp hy_constT
  rw [hdy] at hdy0
  exact hdenom_ne ((algebraMap (ParamRatFunc k 2) U).injective (hdy0.trans (map_zero _).symm))

end LiteralCorSolutionsDisproof

end Papers.arxiv_2101_06576
