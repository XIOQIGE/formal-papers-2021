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

public import Papers.arxiv_2101_06576.MixedDiffEq

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Transformation Matrix and Separability Decision Algorithms

This module formalizes the transformation matrix and Section 4 decision algorithms
(`main.tex:689-786`) of `main.tex` (`arXiv:2101.06576`):
- The transformation matrix `EQ:transformation` (`transformMatrix`, `transformMatrix_mul_wronskian`,
  `gcrd_eq_one_iff_transformMatrix_det_ne_zero`, and specialization of the determinant to `k^ℓ`).
- **Algorithm `ALG:completelyreducible`** (`algCompletelyReducible`, `algCompletelyReducible_spec`)
  for monic completely reducible operators (`main.tex:715-730`).
- **Algorithm `ALG:generalcase`** (`algGeneralCase`, `algGeneralCase_spec`) deciding
  `(x, t)`-separability and computing a nonzero right multiple in `k(t)⟨∂_t⟩` for arbitrary monic
  operators `P ∈ K⟨∂_t⟩` (`main.tex:770-785`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06576

open TauCeti
open scoped Matrix

section TransformationMatrix

variable (k : Type*) [Field k] [CharZero k] (n : ℕ)

/-- **Transformation matrix `A`** (`EQ:transformation`, `main.tex:697-709`):
for `L, Q ∈ K⟨∂_t⟩` with `d = ord(L)`, the `(l, i)`-entry of `transformMatrix k n L Q` is the
coefficient of `∂_t^i` in `rightMod (∂_t^l * Q) L`. -/
def transformMatrix (L Q : DiffOpK k n) :
    Matrix (Fin (opDeg k (ParamRatFunc k n) L)) (Fin (opDeg k (ParamRatFunc k n) L))
      (ParamRatFunc k n) :=
  Matrix.of fun l i ↦
    (rightMod k (ParamRatFunc k n) ((OreExtension.X : DiffOpK k n) ^ l.val * Q) L).coeff i.val

omit [CharZero k] in
private lemma rightMod_unique_eq {A L R : DiffOpK k n} (hL : L ≠ 0)
    (hRdeg : R = 0 ∨ opDeg k (ParamRatFunc k n) R < opDeg k (ParamRatFunc k n) L)
    (hdvd : RightDivides k (ParamRatFunc k n) L (A - R)) :
    rightMod k (ParamRatFunc k n) A L = R := by
  have hdiff : rightMod k (ParamRatFunc k n) A L - R =
      (A - R) - rightDiv k (ParamRatFunc k n) A L * L := by
    have h := rightDiv_add_rightMod k (ParamRatFunc k n) A hL
    calc rightMod k (ParamRatFunc k n) A L - R
        = (rightDiv k (ParamRatFunc k n) A L * L + rightMod k (ParamRatFunc k n) A L) -
            R - rightDiv k (ParamRatFunc k n) A L * L := by abel
      _ = (A - R) - rightDiv k (ParamRatFunc k n) A L * L := by rw [h]
  have hdvd' : RightDivides k (ParamRatFunc k n) L (rightMod k (ParamRatFunc k n) A L - R) := by
    rw [hdiff]
    exact rightDivides_sub k _ hdvd (rightDivides_mul_left k _ L _)
  apply sub_eq_zero.mp
  by_contra hne
  have hle := opDeg_le_of_rightDivides k _ hne hdvd'
  have hlt : opDeg k (ParamRatFunc k n) (rightMod k (ParamRatFunc k n) A L - R) <
      opDeg k (ParamRatFunc k n) L := by
    rw [sub_eq_add_neg]
    have hneg : -R = 0 ∨ opDeg k (ParamRatFunc k n) (-R) < opDeg k (ParamRatFunc k n) L := by
      rcases hRdeg with rfl | hlt
      · exact Or.inl neg_zero
      · exact Or.inr (by rw [opDeg_neg]; exact hlt)
    rcases opDeg_add_lt_of_lt k n (rightMod_spec k _ A hL) hneg with h0 | hlt
    · exact (hne (by rwa [sub_eq_add_neg])).elim
    · exact hlt
  omega

omit [CharZero k] in
theorem transformMatrix_zero {L : DiffOpK k n} (hL : L ≠ 0) :
    transformMatrix k n L 0 = 0 := by
  ext l i
  dsimp only [transformMatrix, Matrix.of_apply, Matrix.zero_apply]
  rw [mul_zero,
    rightMod_unique_eq k n hL (Or.inl rfl) (by rw [sub_zero]; exact rightDivides_zero k _ L),
    OreExtension.coeff_zero]

omit [CharZero k] in
theorem transformMatrix_add {L : DiffOpK k n} (hL : L ≠ 0) (Q₁ Q₂ : DiffOpK k n) :
    transformMatrix k n L (Q₁ + Q₂) = transformMatrix k n L Q₁ + transformMatrix k n L Q₂ := by
  ext l i
  dsimp only [transformMatrix, Matrix.of_apply, Matrix.add_apply]
  have hmod : rightMod k (ParamRatFunc k n) ((OreExtension.X : DiffOpK k n) ^ l.val * (Q₁ + Q₂)) L =
      rightMod k (ParamRatFunc k n) ((OreExtension.X : DiffOpK k n) ^ l.val * Q₁) L +
        rightMod k (ParamRatFunc k n) ((OreExtension.X : DiffOpK k n) ^ l.val * Q₂) L := by
    refine rightMod_unique_eq k n hL
      (opDeg_add_lt_of_lt k n (rightMod_spec k _ _ hL) (rightMod_spec k _ _ hL)) ?_
    have h1 := rightDiv_add_rightMod k (ParamRatFunc k n)
      ((OreExtension.X : DiffOpK k n) ^ l.val * Q₁) hL
    have h2 := rightDiv_add_rightMod k (ParamRatFunc k n)
      ((OreExtension.X : DiffOpK k n) ^ l.val * Q₂) hL
    refine (rightDivides_iff k _).mpr
      ⟨rightDiv k _ ((OreExtension.X : DiffOpK k n) ^ l.val * Q₁) L +
        rightDiv k _ ((OreExtension.X : DiffOpK k n) ^ l.val * Q₂) L, ?_⟩
    rw [add_mul, mul_add]
    calc (OreExtension.X : DiffOpK k n) ^ l.val * Q₁ + (OreExtension.X : DiffOpK k n) ^ l.val * Q₂ -
          (rightMod k _ ((OreExtension.X : DiffOpK k n) ^ l.val * Q₁) L +
            rightMod k _ ((OreExtension.X : DiffOpK k n) ^ l.val * Q₂) L)
        = (rightDiv k _ ((OreExtension.X : DiffOpK k n) ^ l.val * Q₁) L * L +
            rightMod k _ ((OreExtension.X : DiffOpK k n) ^ l.val * Q₁) L) +
          (rightDiv k _ ((OreExtension.X : DiffOpK k n) ^ l.val * Q₂) L * L +
            rightMod k _ ((OreExtension.X : DiffOpK k n) ^ l.val * Q₂) L) -
          (rightMod k _ ((OreExtension.X : DiffOpK k n) ^ l.val * Q₁) L +
            rightMod k _ ((OreExtension.X : DiffOpK k n) ^ l.val * Q₂) L) := by rw [h1, h2]
      _ = rightDiv k _ ((OreExtension.X : DiffOpK k n) ^ l.val * Q₁) L * L +
            rightDiv k _ ((OreExtension.X : DiffOpK k n) ^ l.val * Q₂) L * L := by abel
  rw [hmod, OreExtension.coeff_add]

omit [CharZero k] in
theorem transformMatrix_xRatSmul {L : DiffOpK k n} (hL : L ≠ 0)
    (c : XRatFunc k n) (Q : DiffOpK k n) :
    transformMatrix k n L (xRatSmulOp k n c Q) =
      xRatFuncToParam k n c • transformMatrix k n L Q := by
  ext l i
  dsimp only [transformMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hmod : rightMod k (ParamRatFunc k n)
        ((OreExtension.X : DiffOpK k n) ^ l.val * xRatSmulOp k n c Q) L =
      xRatSmulOp k n c (rightMod k (ParamRatFunc k n)
        ((OreExtension.X : DiffOpK k n) ^ l.val * Q) L) := by
    refine rightMod_unique_eq k n hL ?_ ?_
    · by_cases hc : c = 0
      · exact Or.inl ((xRatSmulOp_eq_zero_iff k n c _).mpr (Or.inl hc))
      · rcases rightMod_spec k _ ((OreExtension.X : DiffOpK k n) ^ l.val * Q) hL with h0 | hlt
        · exact Or.inl ((xRatSmulOp_eq_zero_iff k n c _).mpr (Or.inr h0))
        · by_cases hR0 : rightMod k _ ((OreExtension.X : DiffOpK k n) ^ l.val * Q) L = 0
          · exact Or.inl ((xRatSmulOp_eq_zero_iff k n c _).mpr (Or.inr hR0))
          · exact Or.inr (by rw [opDeg_xRatSmulOp_of_ne_zero k n hc hR0]; exact hlt)
    · rw [mul_xRatSmulOp]
      have h1 := rightDiv_add_rightMod k (ParamRatFunc k n)
        ((OreExtension.X : DiffOpK k n) ^ l.val * Q) hL
      refine (rightDivides_iff k _).mpr
        ⟨xRatSmulOp k n c (rightDiv k _ ((OreExtension.X : DiffOpK k n) ^ l.val * Q) L), ?_⟩
      have hxC : ∀ A : DiffOpK k n,
          xRatSmulOp k n c A = OreExtension.C (xRatFuncToParam k n c) * A := fun A ↦
        OreExtension.ext fun j ↦ by rw [xRatSmulOp_coeff, OreExtension.coeff_C_mul]
      rw [hxC, hxC, hxC, ← mul_sub, mul_assoc]
      congr 1
      calc (OreExtension.X : DiffOpK k n) ^ l.val * Q -
            rightMod k _ ((OreExtension.X : DiffOpK k n) ^ l.val * Q) L
          = (rightDiv k _ ((OreExtension.X : DiffOpK k n) ^ l.val * Q) L * L +
              rightMod k _ ((OreExtension.X : DiffOpK k n) ^ l.val * Q) L) -
            rightMod k _ ((OreExtension.X : DiffOpK k n) ^ l.val * Q) L := by rw [h1]
        _ = rightDiv k _ ((OreExtension.X : DiffOpK k n) ^ l.val * Q) L * L := by abel
  rw [hmod, xRatSmulOp_coeff]

omit [CharZero k] in
theorem transformMatrix_sum {ι : Type*} {L : DiffOpK k n} (hL : L ≠ 0)
    (s : Finset ι) (f : ι → DiffOpK k n) :
    transformMatrix k n L (∑ i ∈ s, f i) = ∑ i ∈ s, transformMatrix k n L (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [transformMatrix_zero k n hL]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, transformMatrix_add k n hL, ih]

omit [CharZero k] in
/-- **Equation `EQ:transformation`** (`main.tex:698-709`):
for any solutions `α₁, …, α_d ∈ solSpace L` (`d = ord(L)`), multiplying the Wronskian matrix
`W(α)` on the left by `transformMatrix L Q` yields the Wronskian matrix `W(Q(α))`. -/
theorem transformMatrix_mul_wronskian
    (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
    [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]
    {L : DiffOpK k n} (hL : L ≠ 0) (Q : DiffOpK k n)
    (α : Fin (opDeg k (ParamRatFunc k n) L) → U)
    (hα : ∀ j, α j ∈ solSpace k n U L) :
    (transformMatrix k n L Q).map (algebraMap (ParamRatFunc k n) U) *
        (Matrix.of fun i j ↦ (extDerivT k n U : U → U)^[i.val] (α j)) =
      Matrix.of fun l j ↦ (extDerivT k n U : U → U)^[l.val] (diffOpKApply k n U Q (α j)) := by
  let d := opDeg k (ParamRatFunc k n) L
  ext l j
  rw [Matrix.mul_apply, Matrix.of_apply]
  let R := rightMod k (ParamRatFunc k n) ((OreExtension.X : DiffOpK k n) ^ l.val * Q) L
  have hXpow : ∀ (m : ℕ) (u : U),
      diffOpKApply k n U ((OreExtension.X : DiffOpK k n) ^ m) u =
        (extDerivT k n U : U → U)^[m] u := by
    intro m
    induction m with
    | zero => intro u; simp [diffOpKApply_one]
    | succ m ih =>
      intro u
      rw [pow_succ', diffOpKApply_mul, ih, diffOpKApply_X, Function.iterate_succ_apply']
  have hiter : (extDerivT k n U : U → U)^[l.val] (diffOpKApply k n U Q (α j)) =
      diffOpKApply k n U R (α j) := by
    have hX : diffOpKApply k n U ((OreExtension.X : DiffOpK k n) ^ l.val * Q) (α j) =
        (extDerivT k n U : U → U)^[l.val] (diffOpKApply k n U Q (α j)) := by
      rw [diffOpKApply_mul, hXpow]
    rw [← hX]
    have hdiv := rightDiv_add_rightMod k (ParamRatFunc k n)
      ((OreExtension.X : DiffOpK k n) ^ l.val * Q) hL
    conv_lhs => rw [← hdiv]
    rw [diffOpKApply_add_left, diffOpKApply_mul, (mem_solSpace_iff k n U L (α j)).mp (hα j),
      diffOpKApply_zero_right, zero_add]
  rw [hiter]
  rcases rightMod_spec k (ParamRatFunc k n)
      ((OreExtension.X : DiffOpK k n) ^ l.val * Q) hL with hR0 | hRlt
  · change ∑ i : Fin d, algebraMap (ParamRatFunc k n) U (R.coeff i.val) *
        (extDerivT k n U : U → U)^[i.val] (α j) = diffOpKApply k n U R (α j)
    dsimp only [R]
    rw [hR0]
    simp [diffOpKApply_zero_left]
  · rw [diffOpKApply_apply_eq_sum]
    have hsub : Finset.range (opDeg k (ParamRatFunc k n) R + 1) ⊆ Finset.range d :=
      Finset.range_mono hRlt
    rw [Finset.sum_subset hsub (fun i _ hnot ↦ by
      rw [coeff_eq_zero_of_opDeg_lt k _ (by rw [Finset.mem_range] at hnot; omega), map_zero,
        zero_mul]), ← Fin.sum_univ_eq_sum_range]
    rfl

/-- **Nonsingularity criterion** (`main.tex:710`):
for monic `L ∈ K⟨∂_t⟩` and any `Q ∈ K⟨∂_t⟩`, `gcrd(L, Q) = 1` if and only if
`det(transformMatrix k n L Q) ≠ 0`. -/
theorem gcrd_eq_one_iff_transformMatrix_det_ne_zero {L Q : DiffOpK k n}
    (hLmon : IsMonicOp k (ParamRatFunc k n) L) :
    gcrd k (ParamRatFunc k n) L Q = 1 ↔ (transformMatrix k n L Q).det ≠ 0 := by
  have hLne : L ≠ 0 := isMonicOp_ne_zero k _ hLmon
  let U := TaylorTower k n
  let d := opDeg k (ParamRatFunc k n) L
  obtain ⟨α, hαsol, hαind, hαspan⟩ := exists_solSpace_basis k n U hLne
  let W : Matrix (Fin d) (Fin d) U :=
    Matrix.of fun i j ↦ (extDerivT k n U : U → U)^[i.val] (α j)
  let WQ : Matrix (Fin d) (Fin d) U :=
    Matrix.of fun i j ↦ (extDerivT k n U : U → U)^[i.val] (diffOpKApply k n U Q (α j))
  have hWdet : W.det ≠ 0 := by
    have hw := (extDerivTConst k n U).wronskian_ne_zero_of_linearIndependent
      (extDerivTConst_const k n U) hαind
    simpa only [Derivation.wronskian_def, extDerivTConst_iterate] using hw
  have hprod : (transformMatrix k n L Q).map (algebraMap (ParamRatFunc k n) U) * W = WQ :=
    transformMatrix_mul_wronskian k n U hLne Q α hαsol
  have hdet_eq :
      algebraMap (ParamRatFunc k n) U (transformMatrix k n L Q).det * W.det = WQ.det := by
    have h := congrArg Matrix.det hprod
    rw [Matrix.det_mul] at h
    change ((algebraMap (ParamRatFunc k n) U).mapMatrix (transformMatrix k n L Q)).det * W.det =
      WQ.det at h
    rwa [← RingHom.map_det] at h
  have hdet_iff : (transformMatrix k n L Q).det ≠ 0 ↔ WQ.det ≠ 0 := by
    rw [← hdet_eq]
    constructor
    · intro hne
      refine mul_ne_zero (fun h0 ↦ hne ((algebraMap (ParamRatFunc k n) U).injective
        (h0.trans (map_zero _).symm))) hWdet
    · intro hne h0
      rw [h0, map_zero, zero_mul] at hne
      exact hne rfl
  rw [hdet_iff]
  have hwQ_iff : WQ.det ≠ 0 ↔
      LinearIndependent (constT k n U) (fun j : Fin d ↦ diffOpKApply k n U Q (α j)) := by
    constructor
    · intro hne
      exact (extDerivTConst k n U).linearIndependent_of_wronskian_ne_zero
        (by simpa only [Derivation.wronskian_def, extDerivTConst_iterate] using hne)
    · intro hind
      have hw := (extDerivTConst k n U).wronskian_ne_zero_of_linearIndependent
        (extDerivTConst_const k n U) hind
      simpa only [Derivation.wronskian_def, extDerivTConst_iterate] using hw
  rw [hwQ_iff]
  constructor
  · intro hg1
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmem : (∑ j : Fin d, (c j : U) * α j) ∈ solSpace k n U L ⊓ solSpace k n U Q := by
      refine ⟨(solSpace k n U L).sum_mem fun j _ ↦ (solSpace k n U L).smul_mem (c j) (hαsol j), ?_⟩
      change (∑ j : Fin d, (c j : U) * α j) ∈ solSpace k n U Q
      rw [mem_solSpace_iff, diffOpKApply_sum_right]
      have hterm : ∀ j : Fin d, diffOpKApply k n U Q ((c j : U) * α j) =
          (c j : U) * diffOpKApply k n U Q (α j) := fun j ↦
        diffOpKApply_constT_mul k n U Q (c j).prop (α j)
      simp_rw [hterm]
      exact hc
    rw [solSpace_inf_eq_gcrd k n U (Or.inl hLne), hg1] at hmem
    have hsum0 : ∑ j : Fin d, (c j : U) * α j = 0 := by
      have h1 := (mem_solSpace_iff k n U 1 _).mp hmem
      simpa [diffOpKApply_one] using h1
    exact Fintype.linearIndependent_iff.mp hαind c hsum0
  · intro hindQ
    have hG := (isGcrd_iff k _).mp (gcrd_spec k (ParamRatFunc k n) (P := L) (Q := Q) (Or.inl hLne))
    have hGne : gcrd k (ParamRatFunc k n) L Q ≠ 0 := isMonicOp_ne_zero k _ hG.1
    have hGdeg0 : opDeg k (ParamRatFunc k n) (gcrd k (ParamRatFunc k n) L Q) = 0 := by
      by_contra hpos
      have hfinG := solSpace_finrank k n U hGne
      have hposG : 0 < Module.finrank (constT k n U)
          (solSpace k n U (gcrd k (ParamRatFunc k n) L Q)) := by rw [hfinG.2]; omega
      have hne_bot : solSpace k n U (gcrd k (ParamRatFunc k n) L Q) ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hposG; omega
      obtain ⟨v, hvG, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      rw [← solSpace_inf_eq_gcrd k n U (Or.inl hLne)] at hvG
      obtain ⟨c, rfl⟩ := hαspan v hvG.1
      have hQv : ∑ j : Fin d, (c j : U) * diffOpKApply k n U Q (α j) = 0 := by
        have h1 := (mem_solSpace_iff k n U Q _).mp hvG.2
        rw [diffOpKApply_sum_right] at h1
        have hterm : ∀ j : Fin d, diffOpKApply k n U Q ((c j : U) * α j) =
            (c j : U) * diffOpKApply k n U Q (α j) := fun j ↦
          diffOpKApply_constT_mul k n U Q (c j).prop (α j)
        simpa only [hterm] using h1
      have hc0 := Fintype.linearIndependent_iff.mp hindQ c hQv
      apply hvne
      refine Finset.sum_eq_zero fun j _ ↦ by rw [hc0 j, ZeroMemClass.coe_zero, zero_mul]
    rw [uniDiffOp_eq_C_of_opDeg_eq_zero k _ hGdeg0]
    have hlc : (gcrd k (ParamRatFunc k n) L Q).coeff 0 = 1 := by
      have h1 := (isMonicOp_iff k _).mp hG.1
      rw [opLC_eq, hGdeg0] at h1
      exact h1
    rw [hlc, OreExtension.C_one]

/-- Over an infinite subfield `k ↪ F`, if a `F`-linear combination of matrices `∑ c_j M_j` is
nonsingular, then there already exists a scalar tuple `a : Fin ℓ → k` such that
`∑ (algebraMap k F (a j)) • M_j` is nonsingular (`ALG:completelyreducible` Step 5,
`main.tex:726`). -/
theorem exists_scalar_det_ne_zero_of_exists_det_ne_zero
    {F : Type*} [Field F] [Algebra k F] {d ℓ : ℕ}
    (M : Fin ℓ → Matrix (Fin d) (Fin d) F)
    (hex : ∃ c : Fin ℓ → F, (∑ j : Fin ℓ, c j • M j).det ≠ 0) :
    ∃ a : Fin ℓ → k, (∑ j : Fin ℓ, algebraMap k F (a j) • M j).det ≠ 0 := by
  classical
  let Ppoly : MvPolynomial (Fin ℓ) F :=
    (∑ j : Fin ℓ, (MvPolynomial.X j : MvPolynomial (Fin ℓ) F) • (M j).map MvPolynomial.C).det
  have heval_P : ∀ v : Fin ℓ → F, MvPolynomial.eval v Ppoly = (∑ j : Fin ℓ, v j • M j).det := by
    intro v
    dsimp only [Ppoly]
    rw [RingHom.map_det]
    congr 1
    ext r s
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
  obtain ⟨c, hc⟩ := hex
  have hPne : Ppoly ≠ 0 := by
    intro h0
    have := heval_P c
    rw [h0, map_zero] at this
    exact hc this.symm
  suffices hgen : ∀ (m : ℕ) (f : MvPolynomial (Fin m) F), f ≠ 0 →
      ∃ a : Fin m → k, MvPolynomial.eval (fun j ↦ algebraMap k F (a j)) f ≠ 0 by
    obtain ⟨a, ha⟩ := hgen ℓ Ppoly hPne
    exact ⟨a, by rwa [← heval_P]⟩
  intro m
  induction m with
  | zero =>
    intro f hf
    refine ⟨Fin.elim0, ?_⟩
    have h0 : ∀ g : MvPolynomial (Fin 0) F,
        MvPolynomial.isEmptyAlgEquiv F (Fin 0) g = MvPolynomial.eval Fin.elim0 g := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C x => simp
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | mul_X _ i _ => exact i.elim0
    intro hev
    apply hf
    apply (MvPolynomial.isEmptyAlgEquiv F (Fin 0)).injective
    have hfun : (fun j : Fin 0 ↦ algebraMap k F (Fin.elim0 j)) = Fin.elim0 := funext fun j ↦ j.elim0
    rw [hfun] at hev
    rw [h0 f, hev, map_zero]
  | succ m ih =>
    intro f hf
    let q : Polynomial (MvPolynomial (Fin m) F) := MvPolynomial.finSuccEquiv F m f
    have hq : q ≠ 0 := fun h0 ↦
      hf ((MvPolynomial.finSuccEquiv F m).injective (by simpa [q] using h0))
    have hlc : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
    obtain ⟨a', ha'⟩ := ih _ hlc
    let r : Polynomial F := q.map (MvPolynomial.eval (fun j ↦ algebraMap k F (a' j)))
    have hr : r ≠ 0 := by
      intro h0
      have h1 := congrArg (fun g : Polynomial F ↦ g.coeff q.natDegree) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
      exact ha' h1
    have hex_a0 : ∃ a₀ : k, r.eval (algebraMap k F a₀) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hinf : (Set.range (algebraMap k F)).Infinite :=
        Set.infinite_range_of_injective (algebraMap k F).injective
      have hsub : Set.range (algebraMap k F) ⊆ (r.roots.toFinset : Set F) := by
        rintro _ ⟨a₀, rfl⟩
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hr, Polynomial.IsRoot]
        exact hall a₀
      exact hinf ((Finset.finite_toSet _).subset hsub)
    obtain ⟨a₀, ha₀⟩ := hex_a0
    refine ⟨Fin.cons (α := fun _ ↦ k) a₀ a', ?_⟩
    have hfun : (fun j : Fin (m + 1) ↦ algebraMap k F (Fin.cons (α := fun _ ↦ k) a₀ a' j)) =
        Fin.cons (α := fun _ ↦ F) (algebraMap k F a₀) (fun j ↦ algebraMap k F (a' j)) := by
      ext j; refine Fin.cases ?_ ?_ j <;> simp
    rw [hfun]
    have heval : MvPolynomial.eval
        (Fin.cons (α := fun _ ↦ F) (algebraMap k F a₀) (fun j ↦ algebraMap k F (a' j))) f =
        r.eval (algebraMap k F a₀) := by
      simpa [r, q] using MvPolynomial.eval_eq_eval_mv_eval'
        (fun j ↦ algebraMap k F (a' j)) (algebraMap k F a₀) f
    rw [heval]
    exact ha₀

end TransformationMatrix

section Algorithms

variable (k : Type*) [Field k] [CharZero k] (n : ℕ)

/-- Iterated transformation by `∂_t` in `k(t)⟨∂_t⟩` (`main.tex:712`, Algorithm
`ALG:completelyreducible` Step 6): `L_0 = M`, `L_{i+1} = transformation(L_i, ∂_t)`. -/
def iterTransformX : ℕ → DiffOpT k → DiffOpT k
  | 0, M => M
  | i + 1, M => transformation k (RatFunc k) (iterTransformX i M) OreExtension.X

omit [CharZero k] in
theorem iterTransformX_ne_zero {M : DiffOpT k} (hM : M ≠ 0) :
    ∀ i : ℕ, iterTransformX k i M ≠ 0 := by
  intro i
  induction i with
  | zero => exact hM
  | succ i ih =>
    have hXne : (OreExtension.X : DiffOpT k) ≠ 0 := by
      intro h0
      have hc := congrArg (fun T : DiffOpT k ↦ T.coeff 1) h0
      simp at hc
    exact isMonicOp_ne_zero k _ ((isTransformation_iff k _).mp
      (transformation_spec k (RatFunc k) ih hXne)).1

omit [CharZero k] in
theorem iterTransformX_ann_iterate
    (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
    [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]
    {M : DiffOpT k} (hM : M ≠ 0) {α : U}
    (hα : α ∈ solSpace k n U (embedOpT k n M)) :
    ∀ i : ℕ, diffOpKApply k n U (embedOpT k n (iterTransformX k i M))
      ((extDerivT k n U : U → U)^[i] α) = 0 := by
  intro i
  induction i with
  | zero => exact (mem_solSpace_iff k n U _ α).mp hα
  | succ i ih =>
    have hXne : (OreExtension.X : DiffOpT k) ≠ 0 := by
      intro h0
      have hc := congrArg (fun T : DiffOpT k ↦ T.coeff 1) h0
      simp at hc
    have hi_ne : iterTransformX k i M ≠ 0 := iterTransformX_ne_zero k hM i
    obtain ⟨_, c, _, heq⟩ := (isTransformation_iff k _).mp
      (transformation_spec k (RatFunc k) hi_ne hXne)
    have hL_dvd : RightDivides k (RatFunc k) (iterTransformX k i M)
        (lclm k (RatFunc k) (iterTransformX k i M) OreExtension.X) :=
      ((isLclm_iff k _).mp (lclm_spec k (RatFunc k) hi_ne hXne)).2.1
    rcases (rightDivides_iff k _).mp hL_dvd with ⟨R, hR⟩
    have hprod : iterTransformX k (i + 1) M * OreExtension.X =
        (OreExtension.C c * R) * iterTransformX k i M := by
      change transformation k (RatFunc k) (iterTransformX k i M) OreExtension.X *
        OreExtension.X = _
      rw [heq, hR, mul_assoc]
    rw [Function.iterate_succ_apply', ← diffOpKApply_X, ← diffOpKApply_mul, ← embedOpT_X,
      ← map_mul, hprod, map_mul, diffOpKApply_mul, ih, diffOpKApply_zero_right]

/-- Step 6–7 construction of `L ∈ k(t)⟨∂_t⟩ \ {0}` from a semisplit similarity witness `Q`
between `P` and `L₀ = P_{x=c}` (`main.tex:712-714, 727-728`). -/
private def buildTelescopedOpFromSemisplit (L₀ : DiffOpT k) (Q : DiffOpK k n)
    (hQsemi : HasSemisplitCoeffs k n (TaylorTower k n) Q) : DiffOpT k :=
  let _ := Classical.decEq (DiffOpT k)
  let d := opDeg k (RatFunc k) L₀
  let decomp := fun i : Fin d ↦
    isSemisplit_paramRatFunc_split_decomp k n (TaylorTower k n)
      ((hasSemisplitCoeffs_iff k n (TaylorTower k n)).mp hQsemi i.val)
  let S : Finset (DiffOpT k) :=
    Finset.univ.biUnion fun i : Fin d ↦
      (Finset.univ : Finset (Fin (decomp i).choose)).image fun j ↦
        iterTransformX k i.val L₀ * OreExtension.C ((decomp i).choose_spec.choose_spec.choose j)⁻¹
  lclmFinset k (RatFunc k) S

private lemma buildTelescopedOpFromSemisplit_spec
    {P : DiffOpK k n} {L₀ : DiffOpT k} {Q : DiffOpK k n}
    (hPmon : IsMonicOp k (ParamRatFunc k n) P)
    (hL₀mon : IsMonicOp k (RatFunc k) L₀)
    (hQsim : IsSimilarBy k (ParamRatFunc k n) P (embedOpT k n L₀) Q)
    (hQlt : Q = 0 ∨ opDeg k (ParamRatFunc k n) Q < opDeg k (ParamRatFunc k n) (embedOpT k n L₀))
    (hQsemi : HasSemisplitCoeffs k n (TaylorTower k n) Q) :
    buildTelescopedOpFromSemisplit k n L₀ Q hQsemi ≠ 0 ∧
      RightDivides k (ParamRatFunc k n) P
        (embedOpT k n (buildTelescopedOpFromSemisplit k n L₀ Q hQsemi)) := by
  classical
  let U := TaylorTower k n
  have hL₀ne : L₀ ≠ 0 := isMonicOp_ne_zero k _ hL₀mon
  have hL₀emb_mon : IsMonicOp k (ParamRatFunc k n) (embedOpT k n L₀) :=
    (embedOpT_isMonicOp_iff k n L₀).mpr hL₀mon
  have hL₀emb_ne : embedOpT k n L₀ ≠ 0 := isMonicOp_ne_zero k _ hL₀emb_mon
  have hPne : P ≠ 0 := isMonicOp_ne_zero k _ hPmon
  let d := opDeg k (RatFunc k) L₀
  let decomp := fun i : Fin d ↦
    isSemisplit_paramRatFunc_split_decomp k n U
      ((hasSemisplitCoeffs_iff k n U).mp hQsemi i.val)
  let s : Fin d → ℕ := fun i ↦ (decomp i).choose
  let hfn : ∀ i : Fin d, Fin (s i) → XRatFunc k n := fun i ↦ (decomp i).choose_spec.choose
  let βfn : ∀ i : Fin d, Fin (s i) → RatFunc k := fun i ↦ (decomp i).choose_spec.choose_spec.choose
  have hβ_ne : ∀ (i : Fin d) (j : Fin (s i)), βfn i j ≠ 0 :=
    fun i ↦ (decomp i).choose_spec.choose_spec.choose_spec.1
  have hcoeff_eq : ∀ i : Fin d, Q.coeff i.val =
      ∑ j : Fin (s i), xRatFuncToParam k n (hfn i j) * ratFuncToParam k n (βfn i j) :=
    fun i ↦ (decomp i).choose_spec.choose_spec.choose_spec.2
  let S : Finset (DiffOpT k) :=
    Finset.univ.biUnion fun i : Fin d ↦
      (Finset.univ : Finset (Fin (s i))).image fun j ↦
        iterTransformX k i.val L₀ * OreExtension.C (βfn i j)⁻¹
  have hSne : ∀ T ∈ S, T ≠ 0 := by
    intro T hT
    rcases Finset.mem_biUnion.mp hT with ⟨i, _, hTi⟩
    rcases Finset.mem_image.mp hTi with ⟨j, _, rfl⟩
    refine uniDiffOp_mul_ne_zero k (RatFunc k) (iterTransformX_ne_zero k hL₀ne i.val) ?_
    intro h0
    have hc := congrArg (fun A : DiffOpT k ↦ A.coeff 0) h0
    simp only [OreExtension.coeff_C, ↓reduceIte, OreExtension.coeff_zero] at hc
    exact inv_ne_zero (hβ_ne i j) hc
  let L := lclmFinset k (RatFunc k) S
  have hL_eq : buildTelescopedOpFromSemisplit k n L₀ Q hQsemi = L := by
    unfold buildTelescopedOpFromSemisplit
    rfl
  rw [hL_eq]
  have hLne : L ≠ 0 := lclmFinset_ne_zero k (RatFunc k) hSne
  refine ⟨hLne, ?_⟩
  rw [← solSpace_le_iff_rightDivides k n U hPne]
  obtain ⟨α₀, hα₀sol, hα₀ind, _⟩ := exists_solSpace_basis k n U hL₀emb_ne
  have hdeg_eq : opDeg k (ParamRatFunc k n) (embedOpT k n L₀) = d := embedOpT_opDeg k n L₀
  have hbasis := isSimilarBy_maps_solSpace_basis k n U hL₀emb_mon hQsim hα₀sol hα₀ind
  intro y hy
  obtain ⟨g, rfl⟩ := hbasis.2.2 y hy
  refine (solSpace k n U (embedOpT k n L)).sum_mem fun r _ ↦
    (solSpace k n U (embedOpT k n L)).smul_mem (g r) ?_
  rw [mem_solSpace_iff]
  have hQα : diffOpKApply k n U Q (α₀ r) =
      ∑ i : Fin d, ∑ j : Fin (s i),
        algebraMap (ParamRatFunc k n) U (xRatFuncToParam k n (hfn i j)) *
          (algebraMap (ParamRatFunc k n) U (ratFuncToParam k n (βfn i j)) *
            (extDerivT k n U : U → U)^[i.val] (α₀ r)) := by
    rcases hQlt with h0 | hlt
    · exfalso; exact ((isSimilarBy_iff k _).mp hQsim).1 h0
    · rw [diffOpKApply_apply_eq_sum]
      have hsub : Finset.range (opDeg k (ParamRatFunc k n) Q + 1) ⊆ Finset.range d :=
        Finset.range_mono (hdeg_eq ▸ hlt)
      rw [Finset.sum_subset hsub (fun i _ hnot ↦ by
        rw [coeff_eq_zero_of_opDeg_lt k _ (by rw [Finset.mem_range] at hnot; omega), map_zero,
          zero_mul]), ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcoeff_eq i, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, mul_assoc]
  rw [hQα, diffOpKApply_sum_right]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [diffOpKApply_sum_right]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [diffOpKApply_constT_mul k n U _ (xRatFuncToParam_mem_constT k n U (hfn i j))]
  have hmemS : iterTransformX k i.val L₀ * OreExtension.C (βfn i j)⁻¹ ∈ S :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
  rcases (rightDivides_iff k _).mp (rightDivides_lclmFinset k (RatFunc k) hSne hmemS) with ⟨R, hR⟩
  have hkill : diffOpKApply k n U (embedOpT k n L)
      (algebraMap (ParamRatFunc k n) U (ratFuncToParam k n (βfn i j)) *
        (extDerivT k n U : U → U)^[i.val] (α₀ r)) = 0 := by
    dsimp only [L]
    rw [hR, map_mul, diffOpKApply_mul, map_mul, diffOpKApply_mul, embedOpT_C, diffOpKApply_C,
      ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ (hβ_ne i j), map_one, map_one, one_mul,
      iterTransformX_ann_iterate k n U hL₀ne (hα₀sol r) i.val, diffOpKApply_zero_right]
  rw [hkill, mul_zero]

/-- **Algorithm `ALG:completelyreducible`** (`main.tex:715-730`):
given a monic completely reducible `P ∈ K⟨∂_t⟩`, selects a regular specialization `L₀ = P_{x=c}`,
checks whether the semisplit subspace `V_semi ⊆ MixedEqSolSpace k n P (embedOpT L₀)` contains an
operator `Q` with `det(transformMatrix (embedOpT L₀) Q) ≠ 0`, and if so returns the `lclm`
of `L_i * (1 / β_j)`; otherwise returns `0`. -/
def algCompletelyReducible (P : DiffOpK k n) : DiffOpT k :=
  if _ : opDeg k (ParamRatFunc k n) P = 0 then
    @ite _ (P = 0) (Classical.propDecidable _) 0 1
  else
    let r := (exists_isLocOp k n P).choose
    let hr : r ≠ 0 := (exists_isLocOp k n P).choose_spec.1
    let c := (exists_evalPolyAtX_ne_zero k n hr).choose
    let L₀ := evalOpAtX k n c P
    let Vsemi := mixedEqSemisplitSubmodule k n P (embedOpT k n L₀) (TaylorTower k n)
    @dite _ (∃ Q : Vsemi, (transformMatrix k n (embedOpT k n L₀) Q.val.op).det ≠ 0)
      (Classical.propDecidable _)
      (fun hex ↦
        buildTelescopedOpFromSemisplit k n L₀ hex.choose.val.op
          ((mem_mixedEqSemisplitSubmodule_iff k n P (embedOpT k n L₀) (TaylorTower k n) _).mp
            hex.choose.prop))
      (fun _ ↦ 0)

/-- **Correctness of Algorithm `ALG:completelyreducible`** (`main.tex:715-730`):
for any monic completely reducible `P ∈ K⟨∂_t⟩`:
1. `algCompletelyReducible k n P ≠ 0 ↔ IsSeparableOp k n P`;
2. whenever `algCompletelyReducible k n P ≠ 0`, `P` right-divides
   `embedOpT k n (algCompletelyReducible k n P)`. -/
theorem algCompletelyReducible_spec {P : DiffOpK k n}
    (hPmon : IsMonicOp k (ParamRatFunc k n) P)
    (hPcr : IsCompletelyReducible k (ParamRatFunc k n) P) :
    (algCompletelyReducible k n P ≠ 0 ↔ IsSeparableOp k n P) ∧
      (algCompletelyReducible k n P ≠ 0 →
        RightDivides k (ParamRatFunc k n) P
          (embedOpT k n (algCompletelyReducible k n P))) := by
  have hPne : P ≠ 0 := isMonicOp_ne_zero k _ hPmon
  unfold algCompletelyReducible
  by_cases hP0 : opDeg k (ParamRatFunc k n) P = 0
  · simp only [hP0, ↓reduceDIte, hPne, ↓reduceIte]
    have hP1 : P = 1 := by
      rw [uniDiffOp_eq_C_of_opDeg_eq_zero k _ hP0]
      have hlc : P.coeff 0 = 1 := by
        have h1 := (isMonicOp_iff k _).mp hPmon; rwa [opLC_eq, hP0] at h1
      rw [hlc, OreExtension.C_one]
    refine ⟨⟨fun _ ↦ (isSeparableOp_iff k n).mpr
      ⟨hPne, 1, one_ne_zero, by rw [hP1, map_one]; exact rightDivides_refl k _ 1⟩,
      fun _ ↦ one_ne_zero⟩,
      fun _ ↦ by rw [hP1, map_one]; exact rightDivides_refl k _ 1⟩
  · simp only [hP0, ↓reduceDIte]
    set r := (exists_isLocOp k n P).choose
    have hr : r ≠ 0 := (exists_isLocOp k n P).choose_spec.1
    have hPloc : IsLocOp k n r P := (exists_isLocOp k n P).choose_spec.2
    set c := (exists_evalPolyAtX_ne_zero k n hr).choose
    have hrc : evalPolyAtX k n c r ≠ 0 := (exists_evalPolyAtX_ne_zero k n hr).choose_spec
    set L₀ := evalOpAtX k n c P
    have hPreg : IsRegularAtX k n c P := isRegularAtX_of_isLocOp k n hrc hPloc
    have hL₀mon : IsMonicOp k (RatFunc k) L₀ := evalOpAtX_isMonicOp k n c hPreg hPmon
    have hL₀emb_mon : IsMonicOp k (ParamRatFunc k n) (embedOpT k n L₀) :=
      (embedOpT_isMonicOp_iff k n L₀).mpr hL₀mon
    have hL₀emb_ne : embedOpT k n L₀ ≠ 0 := isMonicOp_ne_zero k _ hL₀emb_mon
    have hdeg_eq : opDeg k (ParamRatFunc k n) (embedOpT k n L₀) =
        opDeg k (ParamRatFunc k n) P := by
      rw [embedOpT_opDeg, evalOpAtX_opDeg_of_isMonicOp k n c hPreg hPmon]
    have hdeg_pos : 1 ≤ opDeg k (ParamRatFunc k n) (embedOpT k n L₀) := by omega
    set Vsemi := mixedEqSemisplitSubmodule k n P (embedOpT k n L₀) (TaylorTower k n)
    have hsim_of_det : ∀ (Q : Vsemi),
        (transformMatrix k n (embedOpT k n L₀) Q.val.op).det ≠ 0 →
        IsSimilarBy k (ParamRatFunc k n) P (embedOpT k n L₀) Q.val.op := by
      intro Q hdet
      have hQne : Q.val.op ≠ 0 := by
        intro h0
        rw [h0, transformMatrix_zero k n hL₀emb_ne] at hdet
        have : Nonempty (Fin (opDeg k (ParamRatFunc k n) (embedOpT k n L₀))) :=
          ⟨⟨0, by omega⟩⟩
        rw [Matrix.det_zero] at hdet
        exact hdet rfl
      have hg1 : gcrd k (ParamRatFunc k n) (embedOpT k n L₀) Q.val.op = 1 :=
        (gcrd_eq_one_iff_transformMatrix_det_ne_zero k n hL₀emb_mon).mpr hdet
      have hM := (isLclm_iff k _).mp (lclm_spec k (ParamRatFunc k n) hL₀emb_ne hQne)
      have hMdvd : RightDivides k (ParamRatFunc k n)
          (lclm k (ParamRatFunc k n) (embedOpT k n L₀) Q.val.op) (P * Q.val.op) :=
        hM.2.2.2 (P * Q.val.op)
          ((isMixedEqSol_iff k n).mp Q.val.isSol)
          (rightDivides_mul_left k _ Q.val.op P)
      have hPQ_ne : P * Q.val.op ≠ 0 := uniDiffOp_mul_ne_zero k _ hPne hQne
      have hMdeg : opDeg k (ParamRatFunc k n)
          (lclm k (ParamRatFunc k n) (embedOpT k n L₀) Q.val.op) =
          opDeg k (ParamRatFunc k n) (P * Q.val.op) := by
        have h1 := lclm_opDeg_add_gcrd_opDeg k (ParamRatFunc k n) hL₀emb_ne hQne
        rw [hg1, opDeg_one, add_zero, hdeg_eq, ← opDeg_mul k _ hPne hQne] at h1
        exact h1
      have hmon_eq : lclm k (ParamRatFunc k n) (embedOpT k n L₀) Q.val.op =
          monicNormalize k (ParamRatFunc k n) (P * Q.val.op) :=
        eq_of_isMonicOp_of_rightDivides_of_opDeg_le k _ hM.1
          (monicNormalize_isMonicOp k _ hPQ_ne)
          (rightDivides_trans k _ hMdvd (rightDivides_monicNormalize k _ _))
          (by rw [monicNormalize_opDeg k _ hPQ_ne, hMdeg])
      refine (isSimilarBy_iff k _).mpr ⟨hQne, hg1, (isTransformation_iff k _).mpr
        ⟨hPmon, opLC k (ParamRatFunc k n) (P * Q.val.op),
          (opLC_eq_zero_iff k _).not.mpr hPQ_ne, ?_⟩⟩
      rw [hmon_eq, C_opLC_mul_monicNormalize k _ hPQ_ne]
    split_ifs with hex
    · have hQsim := hsim_of_det hex.choose hex.choose_spec
      have hspec := buildTelescopedOpFromSemisplit_spec k n hPmon hL₀mon hQsim
        hex.choose.val.deg_lt
        ((mem_mixedEqSemisplitSubmodule_iff k n P (embedOpT k n L₀) (TaylorTower k n) _).mp
          hex.choose.prop)
      refine ⟨⟨fun _ ↦ (isSeparableOp_iff k n).mpr ⟨hPne, _, hspec.1, hspec.2⟩,
        fun _ ↦ hspec.1⟩, fun _ ↦ hspec.2⟩
    · refine ⟨⟨fun h ↦ (h rfl).elim, fun hsep ↦ ?_⟩, fun h ↦ (h rfl).elim⟩
      exfalso
      obtain ⟨_, hQsim, _⟩ :=
        (criterion_proposition k n (TaylorTower k n) hPmon hPcr hPloc hrc).mp hsep
      obtain ⟨Q', hQ'sim, hQ'lt⟩ := exists_isSimilarBy_lt_opDeg k _ hL₀emb_mon hdeg_pos hQsim
      have hQ'semi : HasSemisplitCoeffs k n (TaylorTower k n) Q' := by
        let U := TaylorTower k n
        obtain ⟨α₀, hα₀x, hα₀sol, hα₀ind, _⟩ := solutions_lemma k n U (isMonicOp_ne_zero k _ hL₀mon)
        let d := opDeg k (ParamRatFunc k n) (embedOpT k n L₀)
        have hdegT : opDeg k (RatFunc k) L₀ = d := (embedOpT_opDeg k n L₀).symm
        let α : Fin d → U := fun j ↦ α₀ (j.cast hdegT.symm)
        have hαx : ∀ j, α j ∈ constX k n U := fun j ↦ hα₀x _
        have hαsol : ∀ j, α j ∈ solSpace k n U (embedOpT k n L₀) := fun j ↦ hα₀sol _
        have hαind : LinearIndependent (constT k n U) α :=
          hα₀ind.comp (Fin.cast hdegT.symm) (Fin.cast_injective hdegT.symm)
        have hQ'maps := (isSimilarBy_maps_solSpace_basis k n U hL₀emb_mon hQ'sim hαsol hαind).1
        let W : Matrix (Fin d) (Fin d) U :=
          Matrix.of fun i j ↦ (extDerivT k n U : U → U)^[i.val] (α j)
        have hWdet : W.det ≠ 0 := by
          have hw := (extDerivTConst k n U).wronskian_ne_zero_of_linearIndependent
            (extDerivTConst_const k n U) hαind
          simpa only [Derivation.wronskian_def, extDerivTConst_iterate] using hw
        have hW_constX : ∀ i j, W i j ∈ constX k n U := fun i j ↦ by
          dsimp only [W]; rw [Matrix.of_apply]
          have hmem := hαx j
          clear * - hmem
          induction i.val with
          | zero => exact hmem
          | succ m ih => rw [Function.iterate_succ_apply']; exact extDerivT_mem_constX k n U ih
        let Winv : Matrix (Fin d) (Fin d) U := W.det⁻¹ • W.adjugate
        have hW_mul_inv : W * Winv = 1 := by
          rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hWdet, one_smul]
        have hWinv_constX : ∀ i j, Winv i j ∈ constX k n U := by
          let M : Matrix (Fin d) (Fin d) (constX k n U) :=
            Matrix.of fun i j ↦ ⟨W i j, hW_constX i j⟩
          have hM : M.map (constX k n U).subtype = W := by ext i j; rfl
          intro i j; dsimp only [Winv]
          rw [Matrix.smul_apply, smul_eq_mul,
            show W.det = ((constX k n U).subtype : constX k n U →+* U) M.det from by
              rw [← hM]; exact (RingHom.map_det (constX k n U).subtype M).symm,
            show W.adjugate = M.adjugate.map (constX k n U).subtype from by
              rw [← hM]; exact (RingHom.map_adjugate (constX k n U).subtype M).symm,
            Matrix.map_apply]
          exact (constX k n U).mul_mem ((constX k n U).inv_mem M.det.prop) (M.adjugate i j).prop
        have hQ'α_eq : ∀ j : Fin d,
            diffOpKApply k n U Q' (α j) =
              ∑ i : Fin d, algebraMap (ParamRatFunc k n) U (Q'.coeff i.val) * W i j := fun j ↦ by
          rw [diffOpKApply_apply_eq_sum]
          rw [Finset.sum_subset (Finset.range_mono hQ'lt) (fun i _ hnot ↦ by
            rw [coeff_eq_zero_of_opDeg_lt k _ (by rw [Finset.mem_range] at hnot; omega), map_zero,
              zero_mul]), ← Fin.sum_univ_eq_sum_range]
          rfl
        rw [hasSemisplitCoeffs_iff]
        intro m
        by_cases hm : m < d
        · let mFin : Fin d := ⟨m, hm⟩
          have hce : algebraMap (ParamRatFunc k n) U (Q'.coeff m) =
              ∑ j : Fin d, diffOpKApply k n U Q' (α j) * Winv j mFin := by
            have h1 : ∑ j : Fin d, diffOpKApply k n U Q' (α j) * Winv j mFin =
                ∑ i : Fin d, algebraMap (ParamRatFunc k n) U (Q'.coeff i.val) *
                  (W * Winv) i mFin := by
              simp_rw [hQ'α_eq, Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Matrix.mul_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
            rw [h1, hW_mul_inv]
            symm
            rw [Finset.sum_eq_single mFin]
            · simp [mFin]
            · intro i _ him; rw [Matrix.one_apply_ne him, mul_zero]
            · intro hnot; exact absurd (Finset.mem_univ mFin) hnot
          rw [hce, ← mem_semisplitSubring_iff]
          refine (semisplitSubring k n U).sum_mem fun j _ ↦
            (semisplitSubring k n U).mul_mem
              ((mem_semisplitSubring_iff k n U _).mpr
                ((cor_solutions k n U hPne).mp hsep _ (hQ'maps j)))
              ((mem_semisplitSubring_iff k n U _).mpr
                (isSemisplit_of_mem_constX k n U (hWinv_constX j mFin)))
        · rw [coeff_eq_zero_of_opDeg_lt k _ (by omega), map_zero]
          exact (mem_semisplitSubring_iff k n U 0).mp (semisplitSubring k n U).zero_mem
      have hQ'sol : IsMixedEqSol k n P (embedOpT k n L₀) Q' :=
        (isMixedEqSol_iff k n).mpr
          (rightDivides_of_isSimilarBy k _ hL₀emb_ne hQ'sim)
      let Q'mem : Vsemi := ⟨⟨Q', Or.inr hQ'lt, hQ'sol⟩,
        (mem_mixedEqSemisplitSubmodule_iff k n P (embedOpT k n L₀) (TaylorTower k n) _).mpr
          hQ'semi⟩
      have hdet : (transformMatrix k n (embedOpT k n L₀) Q'mem.val.op).det ≠ 0 :=
        (gcrd_eq_one_iff_transformMatrix_det_ne_zero k n hL₀emb_mon).mp
          ((isSimilarBy_iff k _).mp hQ'sim).2.1
      exact hex ⟨Q'mem, hdet⟩

/-- **Algorithm `ALG:generalcase`** (`main.tex:770-785`):
recursive algorithm deciding `(x, t)`-separability and computing a nonzero right multiple in
`k(t)⟨∂_t⟩` for an arbitrary monic operator `P ∈ K⟨∂_t⟩`.
1. If `ord(P) = 0` (`P = 1`), return `1`.
2. Compute a monic irreducible right-hand factor `P₀` of `P`.
3. Apply `algCompletelyReducible` to `P₀`, obtaining `L₀`.
4. If `L₀ = 0`, return `0`; otherwise let `L₀mon` be the monic normalization of `L₀` and let
   `P₁ = transformation(P, embedOpT L₀mon)` (which has `ord(P₁) < ord(P)`).
5. Recursively compute `L₁ = algGeneralCase P₁`.
6. Return `L₁ * L₀mon`. -/
def algGeneralCase (P : DiffOpK k n) : DiffOpT k :=
  if hP0 : opDeg k (ParamRatFunc k n) P = 0 then
    @ite _ (P = 0) (Classical.propDecidable _) 0 1
  else
    let hdeg1 : 1 ≤ opDeg k (ParamRatFunc k n) P := Nat.pos_of_ne_zero hP0
    let P₀ := (exists_irreducible_right_factor k (ParamRatFunc k n) hdeg1).choose
    let L₀ := algCompletelyReducible k n P₀
    @ite _ (L₀ = 0) (Classical.propDecidable _) 0
      (let L₀mon := monicNormalize k (RatFunc k) L₀
       let P₁ := transformation k (ParamRatFunc k n) P (embedOpT k n L₀mon)
       if _ : opDeg k (ParamRatFunc k n) P₁ < opDeg k (ParamRatFunc k n) P then
         algGeneralCase P₁ * L₀mon
       else 0)
termination_by opDeg k (ParamRatFunc k n) P
decreasing_by assumption

/-- **Correctness of Algorithm `ALG:generalcase`** (`main.tex:764-786`):
for every monic `P ∈ K⟨∂_t⟩`:
1. `algGeneralCase k n P ≠ 0 ↔ IsSeparableOp k n P`;
2. whenever `algGeneralCase k n P ≠ 0`, `P` right-divides
   `embedOpT k n (algGeneralCase k n P)`. -/
theorem algGeneralCase_spec {P : DiffOpK k n} (hPmon : IsMonicOp k (ParamRatFunc k n) P) :
    (algGeneralCase k n P ≠ 0 ↔ IsSeparableOp k n P) ∧
      (algGeneralCase k n P ≠ 0 →
        RightDivides k (ParamRatFunc k n) P (embedOpT k n (algGeneralCase k n P))) := by
  suffices h : ∀ d : ℕ, ∀ P : DiffOpK k n,
      IsMonicOp k (ParamRatFunc k n) P → opDeg k (ParamRatFunc k n) P ≤ d →
      (algGeneralCase k n P ≠ 0 ↔ IsSeparableOp k n P) ∧
        (algGeneralCase k n P ≠ 0 →
          RightDivides k (ParamRatFunc k n) P (embedOpT k n (algGeneralCase k n P))) from
    h (opDeg k (ParamRatFunc k n) P) P hPmon le_rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro P hPmon hPd
    have hPne : P ≠ 0 := isMonicOp_ne_zero k _ hPmon
    rw [algGeneralCase]
    by_cases hP0 : opDeg k (ParamRatFunc k n) P = 0
    · simp only [hP0, ↓reduceDIte, hPne, ↓reduceIte]
      have hP1 : P = 1 := by
        rw [uniDiffOp_eq_C_of_opDeg_eq_zero k _ hP0]
        have hlc : P.coeff 0 = 1 := by
          have h1 := (isMonicOp_iff k _).mp hPmon; rwa [opLC_eq, hP0] at h1
        rw [hlc, OreExtension.C_one]
      refine ⟨⟨fun _ ↦ (isSeparableOp_iff k n).mpr
        ⟨hPne, 1, one_ne_zero, by rw [hP1, map_one]; exact rightDivides_refl k _ 1⟩,
        fun _ ↦ one_ne_zero⟩,
        fun _ ↦ by rw [hP1, map_one]; exact rightDivides_refl k _ 1⟩
    · simp only [hP0, ↓reduceDIte]
      have hdeg1 : 1 ≤ opDeg k (ParamRatFunc k n) P := Nat.pos_of_ne_zero hP0
      set P₀ := (exists_irreducible_right_factor k (ParamRatFunc k n) hdeg1).choose
      have hP₀spec := (exists_irreducible_right_factor k (ParamRatFunc k n) hdeg1).choose_spec
      have hP₀mon : IsMonicOp k (ParamRatFunc k n) P₀ := hP₀spec.1
      have hP₀irr : IsIrreducibleOp k (ParamRatFunc k n) P₀ := hP₀spec.2.1
      have hP₀P : RightDivides k (ParamRatFunc k n) P₀ P := hP₀spec.2.2
      have hP₀cr : IsCompletelyReducible k (ParamRatFunc k n) P₀ := by
        have hsing : lclmFinset k (ParamRatFunc k n) ({P₀} : Finset (DiffOpK k n)) = P₀ := by
          have hSne : ∀ R ∈ ({P₀} : Finset (DiffOpK k n)), R ≠ 0 := fun R hR ↦ by
            rw [Finset.mem_singleton.mp hR]; exact isMonicOp_ne_zero k _ hP₀mon
          refine eq_of_isMonicOp_of_rightDivides_of_opDeg_le k _
            (lclmFinset_isMonicOp k _ hSne) hP₀mon
            (lclmFinset_rightDivides k _ hSne fun R hR ↦ by
              rw [Finset.mem_singleton.mp hR]; exact rightDivides_refl k _ P₀) ?_
          exact opDeg_le_of_rightDivides k _ (lclmFinset_ne_zero k _ hSne)
            (rightDivides_lclmFinset k _ hSne (Finset.mem_singleton_self P₀))
        rw [← hsing]
        exact isCompletelyReducible_of_monic_lclmFinset k _ fun R hR ↦ by
          rwa [Finset.mem_singleton.mp hR]
      have hcr_spec := algCompletelyReducible_spec k n hP₀mon hP₀cr
      set L₀ := algCompletelyReducible k n P₀
      by_cases hL₀ : L₀ = 0
      · simp only [hL₀, ↓reduceIte]
        refine ⟨⟨fun h ↦ (h rfl).elim, fun hsep ↦ ?_⟩, fun h ↦ (h rfl).elim⟩
        exfalso
        have hP₀sep : IsSeparableOp k n P₀ := by
          rcases (isSeparableOp_iff k n).mp hsep with ⟨_, L, hLne, hPL⟩
          exact (isSeparableOp_iff k n).mpr
            ⟨isMonicOp_ne_zero k _ hP₀mon, L, hLne, rightDivides_trans k _ hP₀P hPL⟩
        exact (hcr_spec.1.mpr hP₀sep) hL₀
      · simp only [hL₀, ↓reduceIte]
        set L₀mon := monicNormalize k (RatFunc k) L₀
        have hL₀mon_mon : IsMonicOp k (RatFunc k) L₀mon := monicNormalize_isMonicOp k _ hL₀
        have hL₀mon_ne : L₀mon ≠ 0 := isMonicOp_ne_zero k _ hL₀mon_mon
        have hL₀emb_ne : embedOpT k n L₀mon ≠ 0 :=
          (embedOpT_eq_zero_iff k n L₀mon).not.mpr hL₀mon_ne
        have hP₀_L₀mon : RightDivides k (ParamRatFunc k n) P₀ (embedOpT k n L₀mon) := by
          have hemb : embedOpT k n L₀mon =
              monicNormalize k (ParamRatFunc k n) (embedOpT k n L₀) := by
            dsimp only [L₀mon]
            rw [monicNormalize_eq, monicNormalize_eq, map_mul, embedOpT_C, embedOpT_opLC, map_inv₀]
          rw [hemb]
          exact rightDivides_trans k _ (hcr_spec.2 hL₀) (rightDivides_monicNormalize k _ _)
        set P₁ := transformation k (ParamRatFunc k n) P (embedOpT k n L₀mon)
        have hP₁tr : IsTransformation k (ParamRatFunc k n) P (embedOpT k n L₀mon) P₁ :=
          transformation_spec k (ParamRatFunc k n) hPne hL₀emb_ne
        have hP₁mon : IsMonicOp k (ParamRatFunc k n) P₁ := ((isTransformation_iff k _).mp hP₁tr).1
        have hP₁lt : opDeg k (ParamRatFunc k n) P₁ < opDeg k (ParamRatFunc k n) P := by
          have hsum := opDeg_transformation k (ParamRatFunc k n) hPne hL₀emb_ne
          have hG := (isGcrd_iff k _).mp
            (gcrd_spec k (ParamRatFunc k n) (P := P) (Q := embedOpT k n L₀mon) (Or.inl hPne))
          have hGne : gcrd k (ParamRatFunc k n) P (embedOpT k n L₀mon) ≠ 0 :=
            isMonicOp_ne_zero k _ hG.1
          have hP₀G : RightDivides k (ParamRatFunc k n) P₀
              (gcrd k (ParamRatFunc k n) P (embedOpT k n L₀mon)) := hG.2.2.2 P₀ hP₀P hP₀_L₀mon
          have hleG := opDeg_le_of_rightDivides k _ hGne hP₀G
          have hP₀1 : 1 ≤ opDeg k (ParamRatFunc k n) P₀ := ((isIrreducibleOp_iff k _).mp hP₀irr).1
          change opDeg k (ParamRatFunc k n) P₁ +
            opDeg k (ParamRatFunc k n) (gcrd k (ParamRatFunc k n) P (embedOpT k n L₀mon)) =
            opDeg k (ParamRatFunc k n) P at hsum
          omega
        simp only [hP₁lt, ↓reduceDIte]
        have hih := ih (opDeg k (ParamRatFunc k n) P₁) (lt_of_lt_of_le hP₁lt hPd) P₁ hP₁mon le_rfl
        have hcomp : IsSeparableOp k n P ↔ IsSeparableOp k n P₁ :=
          composition_lemma_two k n (TaylorTower k n) hPne hL₀mon_mon hP₁tr
        refine ⟨?_, ?_⟩
        · constructor
          · intro hmul
            have hL₁ne : algGeneralCase k n P₁ ≠ 0 := fun h0 ↦ hmul (by rw [h0, zero_mul])
            exact hcomp.mpr (hih.1.mp hL₁ne)
          · intro hsep
            have hL₁ne : algGeneralCase k n P₁ ≠ 0 := hih.1.mpr (hcomp.mp hsep)
            exact uniDiffOp_mul_ne_zero k (RatFunc k) hL₁ne hL₀mon_ne
        · intro hmul
          have hL₁ne : algGeneralCase k n P₁ ≠ 0 := fun h0 ↦ hmul (by rw [h0, zero_mul])
          rcases (rightDivides_iff k _).mp (hih.2 hL₁ne) with ⟨Q₁, hQ₁⟩
          rcases (isTransformation_iff k _).mp hP₁tr with ⟨_, c, _, htr_eq⟩
          rcases (rightDivides_iff k _).mp
            ((isLclm_iff k _).mp (lclm_spec k (ParamRatFunc k n) hPne hL₀emb_ne)).2.1 with
            ⟨Q₀, hQ₀⟩
          refine (rightDivides_iff k _).mpr ⟨Q₁ * OreExtension.C c * Q₀, ?_⟩
          rw [map_mul, hQ₁, mul_assoc Q₁ P₁ (embedOpT k n L₀mon), htr_eq, hQ₀]
          simp only [mul_assoc]

end Algorithms

end Papers.arxiv_2101_06576
