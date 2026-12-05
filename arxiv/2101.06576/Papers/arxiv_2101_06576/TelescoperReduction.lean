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

public import Papers.arxiv_2101_06576.Poincare
public import Papers.arxiv_2101_06576.SeparabilityAlg
public import Papers.arxiv_2101_06576.SeparabilityExamples

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# End-to-End Reduction of Telescoper Existence and Non-Vacuity Witnesses

This module connects the Parameterized Poincaré Lemma (`Poincare.lean`, Section 3) to the
separability decision algorithms (`SeparabilityAlg.lean`, Section 4) and establishes unconditional
non-degenerate witnesses across the main definitions and theorems of
`main.tex` (`arXiv:2101.06576`):
- Minimal monic `∂_t`-annihilating operator `minAnnDiffOpK` of any `D`-finite function `f ∈ U`.
- **Equivalence of Problem 1 (`prob1`) and Problem 2 (`prob2`)** (`main.tex:481-490`):
  `problem1_iff_problem2` and `problem1_iff_algGeneralCase_ne_zero`.
- **End-to-end telescoper existence criterion** (`main.tex:476-490, 770-785`):
  `has_telescoper_iff_all_extDeriv_coeffs_separable`, `has_telescoper_iff_algGeneralCase_ne_zero`.
- Unconditional non-degenerate joint-hypothesis witnesses (`witnessSeparableOp`,
  `witness_section4_nonvacuity`, `witness_calabiYau_nonvacuity`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06576

open TauCeti

section MinimalAnnihilatorAndProblems

variable (k : Type*) [Field k] [CharZero k] (n : ℕ)
variable (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
  [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]

/-- Every `D`-finite element `f ∈ U` is annihilated by some nonzero operator `P ∈ K⟨∂_t⟩`. -/
theorem exists_ann_diffOpK_of_isDFinite {f : U} (hf : IsDFinite k n U f) :
    ∃ P : DiffOpK k n, P ≠ 0 ∧ diffOpKApply k n U P f = 0 := by
  obtain ⟨c, hcne, hkill⟩ := (isDFinite_iff k n U f).mp hf none
  let P : DiffOpK k n := c.sum fun m a ↦ OreExtension.C a * OreExtension.X ^ m
  have hPne : P ≠ 0 := by
    intro h0
    apply hcne
    ext m
    rw [Finsupp.coe_zero, Pi.zero_apply]
    have hcoeff : P.coeff m = c m := by
      classical
      dsimp only [P]
      rw [Finsupp.sum, OreExtension.finsetSum_coeff]
      have hterm : ∀ j ∈ c.support,
          (OreExtension.C (c j) * (OreExtension.X : DiffOpK k n) ^ j).coeff m =
            if j = m then c j else 0 := by
        intro j _
        rw [OreExtension.C_mul_X_pow_eq_monomial, OreExtension.coeff_monomial]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs with hm
      · rfl
      · exact (Finsupp.notMem_support_iff.mp hm).symm
    rw [← hcoeff, h0, OreExtension.coeff_zero]
  have hring : diffOpKToRing k n P = c.sum fun m a ↦ opC k n a * opD k n none ^ m := by
    dsimp only [P]
    rw [Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, map_pow, diffOpKToRing_C, diffOpKToRing_X, opDT_eq]
  refine ⟨P, hPne, ?_⟩
  rw [← opApply_diffOpKToRing, hring]
  exact hkill

omit [CharZero k] in
/-- Existence and uniqueness of the minimal monic operator `P ∈ K⟨∂_t⟩` annihilating `f ∈ U`
(`main.tex:485`). -/
theorem exists_minAnnDiffOpK {f : U} (hf : ∃ P : DiffOpK k n, P ≠ 0 ∧ diffOpKApply k n U P f = 0) :
    ∃ P : DiffOpK k n, IsMonicOp k (ParamRatFunc k n) P ∧ diffOpKApply k n U P f = 0 ∧
      ∀ Q : DiffOpK k n, diffOpKApply k n U Q f = 0 ↔ RightDivides k (ParamRatFunc k n) P Q := by
  classical
  let S : Set ℕ := { d | ∃ P : DiffOpK k n, P ≠ 0 ∧ diffOpKApply k n U P f = 0 ∧
    opDeg k (ParamRatFunc k n) P = d }
  have hSne : S.Nonempty := by
    obtain ⟨P, hPne, hPf⟩ := hf
    exact ⟨opDeg k (ParamRatFunc k n) P, P, hPne, hPf, rfl⟩
  let dMin := Nat.find hSne
  obtain ⟨P₀, hP₀ne, hP₀f, hP₀deg⟩ := Nat.find_spec hSne
  let P := monicNormalize k (ParamRatFunc k n) P₀
  have hPmon : IsMonicOp k (ParamRatFunc k n) P := monicNormalize_isMonicOp k _ hP₀ne
  have hPne : P ≠ 0 := isMonicOp_ne_zero k _ hPmon
  have hPdeg : opDeg k (ParamRatFunc k n) P = dMin := (monicNormalize_opDeg k _ hP₀ne).trans hP₀deg
  have hPf : diffOpKApply k n U P f = 0 := by
    dsimp only [P]
    rw [monicNormalize_eq, diffOpKApply_mul, hP₀f, diffOpKApply_zero_right]
  refine ⟨P, hPmon, hPf, fun Q ↦ ?_⟩
  constructor
  · intro hQf
    rw [← rightMod_eq_zero_iff_rightDivides k _ Q hPne]
    by_contra hRne
    have hRlt : opDeg k (ParamRatFunc k n) (rightMod k (ParamRatFunc k n) Q P) < dMin := by
      rcases rightMod_spec k _ Q hPne with h0 | hlt
      · exact (hRne h0).elim
      · rwa [hPdeg] at hlt
    have hRf : diffOpKApply k n U (rightMod k (ParamRatFunc k n) Q P) f = 0 := by
      have hdiv := rightDiv_add_rightMod k (ParamRatFunc k n) Q hPne
      have h1 := congrArg (fun T ↦ diffOpKApply k n U T f) hdiv
      rw [diffOpKApply_add_left, diffOpKApply_mul, hPf, diffOpKApply_zero_right, zero_add,
        hQf] at h1
      exact h1
    exact Nat.find_min hSne hRlt ⟨rightMod k (ParamRatFunc k n) Q P, hRne, hRf, rfl⟩
  · intro hdvd
    rcases (rightDivides_iff k _).mp hdvd with ⟨A, rfl⟩
    rw [diffOpKApply_mul, hPf, diffOpKApply_zero_right]

/-- The unique minimal monic `∂_t`-annihilator `minAnnDiffOpK k n U f ∈ K⟨∂_t⟩` of a function
`f ∈ U` (for `D`-finite `f`, or any `f` annihilated by a nonzero operator in `K⟨∂_t⟩`). -/
def minAnnDiffOpK (f : U) : DiffOpK k n :=
  @dite _ (∃ P : DiffOpK k n, P ≠ 0 ∧ diffOpKApply k n U P f = 0) (Classical.propDecidable _)
    (fun h ↦ (exists_minAnnDiffOpK k n U h).choose) (fun _ ↦ 0)

theorem minAnnDiffOpK_isMonicOp {f : U} (hf : IsDFinite k n U f) :
    IsMonicOp k (ParamRatFunc k n) (minAnnDiffOpK k n U f) := by
  have hex := exists_ann_diffOpK_of_isDFinite k n U hf
  unfold minAnnDiffOpK
  simp only [hex, ↓reduceDIte]
  exact (exists_minAnnDiffOpK k n U hex).choose_spec.1

theorem minAnnDiffOpK_apply_eq_zero {f : U} (hf : IsDFinite k n U f) :
    diffOpKApply k n U (minAnnDiffOpK k n U f) f = 0 := by
  have hex := exists_ann_diffOpK_of_isDFinite k n U hf
  unfold minAnnDiffOpK
  simp only [hex, ↓reduceDIte]
  exact (exists_minAnnDiffOpK k n U hex).choose_spec.2.1

theorem diffOpKApply_eq_zero_iff_rightDivides_minAnnDiffOpK {f : U} (hf : IsDFinite k n U f)
    (Q : DiffOpK k n) :
    diffOpKApply k n U Q f = 0 ↔ RightDivides k (ParamRatFunc k n) (minAnnDiffOpK k n U f) Q := by
  have hex := exists_ann_diffOpK_of_isDFinite k n U hf
  unfold minAnnDiffOpK
  simp only [hex, ↓reduceDIte]
  exact (exists_minAnnDiffOpK k n U hex).choose_spec.2.2 Q

/-- Equivalence between annihilation by `k⟨t, ∂_t⟩ \ {0}` and annihilation by `k(t)⟨∂_t⟩ \ {0}`
(`main.tex:481-486`). -/
theorem exists_weylT_ann_iff_exists_diffOpT_ann (f : U) :
    (∃ L ∈ weylSubalg k n {Sum.inl none, Sum.inr none}, L ≠ 0 ∧ opApply k n U L f = 0) ↔
      ∃ L : DiffOpT k, L ≠ 0 ∧ diffOpKApply k n U (embedOpT k n L) f = 0 := by
  constructor
  · rintro ⟨L, hLmem, hLne, hLf⟩
    obtain ⟨L₀, rfl⟩ := exists_embedOpT_of_mem_diffOpTSubalg k n (weylT_le_diffOpTSubalg k n hLmem)
    have hL₀ne : L₀ ≠ 0 := fun h0 ↦ hLne (by rw [h0, map_zero, map_zero])
    exact ⟨L₀, hL₀ne, by rwa [← opApply_diffOpKToRing]⟩
  · rintro ⟨L₀, hL₀ne, hL₀f⟩
    let L := diffOpKToRing k n (embedOpT k n L₀)
    have hLmem : L ∈ diffOpTSubalg k n := diffOpKToRing_embedOpT_mem_diffOpTSubalg k n L₀
    have hLne : L ≠ 0 := fun h0 ↦
      hL₀ne (embedOpT_injective k n (diffOpKToRing_injective k n (by simpa [L] using h0)))
    obtain ⟨q, hq_ne, hqL_mem⟩ := exists_clear_denom_diffOpT k n hLmem
    let qOp : DiffOpRing k n :=
      opC k n (ratFuncToParam k n (algebraMap (Polynomial k) (RatFunc k) q))
    have hqOp_ne : qOp ≠ 0 := by
      intro h0
      have h1 : ratFuncToParam k n (algebraMap (Polynomial k) (RatFunc k) q) = 0 :=
        opC_injective k n (by simpa [qOp] using h0)
      have h2 : algebraMap (Polynomial k) (RatFunc k) q = 0 :=
        ratFuncToParam_injective k n (by simpa using h1)
      exact hq_ne (FaithfulSMul.algebraMap_injective (Polynomial k) (RatFunc k) (by simpa using h2))
    refine ⟨qOp * L, hqL_mem, mul_ne_zero hqOp_ne hLne, ?_⟩
    rw [opApply_mul, show opApply k n U L f = 0 from by
      dsimp only [L]; rw [opApply_diffOpKToRing]; exact hL₀f, opApply_zero_right]

/-- **Equivalence of Problem 1 (`prob1`) and Problem 2 (`prob2`)** (`main.tex:481-490`):
a `D`-finite function `f ∈ U` is annihilated by a nonzero operator in `k⟨t, ∂_t⟩` if and only if
its minimal monic annihilator `minAnnDiffOpK k n U f ∈ K⟨∂_t⟩` is `(x, t)`-separable. -/
theorem problem1_iff_problem2 {f : U} (hf : IsDFinite k n U f) :
    (∃ L ∈ weylSubalg k n {Sum.inl none, Sum.inr none}, L ≠ 0 ∧ opApply k n U L f = 0) ↔
      IsSeparableOp k n (minAnnDiffOpK k n U f) := by
  rw [exists_weylT_ann_iff_exists_diffOpT_ann, isSeparableOp_iff]
  have hPne : minAnnDiffOpK k n U f ≠ 0 :=
    isMonicOp_ne_zero k _ (minAnnDiffOpK_isMonicOp k n U hf)
  constructor
  · rintro ⟨L, hLne, hLf⟩
    exact ⟨hPne, L, hLne, (diffOpKApply_eq_zero_iff_rightDivides_minAnnDiffOpK k n U hf _).mp hLf⟩
  · rintro ⟨_, L, hLne, hdvd⟩
    exact ⟨L, hLne, (diffOpKApply_eq_zero_iff_rightDivides_minAnnDiffOpK k n U hf _).mpr hdvd⟩

/-- Algorithmic solution of Problem 1 (`prob1`) via Algorithm `ALG:generalcase`. -/
theorem problem1_iff_algGeneralCase_ne_zero {f : U} (hf : IsDFinite k n U f) :
    (∃ L ∈ weylSubalg k n {Sum.inl none, Sum.inr none}, L ≠ 0 ∧ opApply k n U L f = 0) ↔
      algGeneralCase k n (minAnnDiffOpK k n U f) ≠ 0 := by
  rw [problem1_iff_problem2 k n U hf,
    (algGeneralCase_spec k n (minAnnDiffOpK_isMonicOp k n U hf)).1]

/-- **End-to-end telescoper existence criterion** (`main.tex:476-490, 770-785`):
a homogeneous `p`-form `ω ∈ ⋀^p(ℳ)` has a telescoper in `k(t)⟨∂_t⟩ \ {0}` if and only if the
minimal monic `∂_t`-annihilator of every coefficient of `d(ω)` is `(x, t)`-separable. -/
theorem has_telescoper_iff_all_extDeriv_coeffs_separable {p : ℕ} {ω : DiffForm k n U}
    (hωp : ω ∈ pFormSubmodule k n U (p : ℤ)) :
    (∃ L : DiffOpRing k n, IsTelescoper k n U L ω) ↔
      ∀ s : Finset (Fin n),
        IsSeparableOp k n (minAnnDiffOpK k n U (formCoeff k n U (extDeriv k n U ω) s).val) := by
  classical
  rw [has_telescoper_iff_exists_ann_extDeriv k n U hωp]
  constructor
  · rintro ⟨L, hLmem, hLne, hkill⟩ s
    have hDF : IsDFinite k n U (formCoeff k n U (extDeriv k n U ω) s).val :=
      (mem_dfiniteSubalgebra_iff k n U _).mp (formCoeff k n U (extDeriv k n U ω) s).prop
    exact (problem1_iff_problem2 k n U hDF).mp ⟨L, hLmem, hLne, hkill s⟩
  · intro hall
    have hex_s : ∀ s : Finset (Fin n), ∃ L : DiffOpT k, L ≠ 0 ∧
        diffOpKApply k n U (embedOpT k n L) (formCoeff k n U (extDeriv k n U ω) s).val = 0 := by
      intro s
      have hDF : IsDFinite k n U (formCoeff k n U (extDeriv k n U ω) s).val :=
        (mem_dfiniteSubalgebra_iff k n U _).mp (formCoeff k n U (extDeriv k n U ω) s).prop
      exact (exists_weylT_ann_iff_exists_diffOpT_ann k n U _).mp
        ((problem1_iff_problem2 k n U hDF).mpr (hall s))
    choose Ls hLs_ne hLs_kill using hex_s
    let S : Finset (DiffOpT k) := Finset.univ.image Ls
    have hSne : ∀ T ∈ S, T ≠ 0 := by
      intro T hT
      rcases Finset.mem_image.mp hT with ⟨s, _, rfl⟩
      exact hLs_ne s
    let L₀ : DiffOpT k := lclmFinset k (RatFunc k) S
    have hL₀ne : L₀ ≠ 0 := lclmFinset_ne_zero k (RatFunc k) hSne
    let L := diffOpKToRing k n (embedOpT k n L₀)
    have hLmem : L ∈ diffOpTSubalg k n := diffOpKToRing_embedOpT_mem_diffOpTSubalg k n L₀
    have hLne : L ≠ 0 := fun h0 ↦
      hL₀ne (embedOpT_injective k n (diffOpKToRing_injective k n (by simpa [L] using h0)))
    obtain ⟨q, hq_ne, hqL_mem⟩ := exists_clear_denom_diffOpT k n hLmem
    let qOp : DiffOpRing k n :=
      opC k n (ratFuncToParam k n (algebraMap (Polynomial k) (RatFunc k) q))
    have hqOp_ne : qOp ≠ 0 := by
      intro h0
      have h1 : ratFuncToParam k n (algebraMap (Polynomial k) (RatFunc k) q) = 0 :=
        opC_injective k n (by simpa [qOp] using h0)
      have h2 : algebraMap (Polynomial k) (RatFunc k) q = 0 :=
        ratFuncToParam_injective k n (by simpa using h1)
      exact hq_ne (FaithfulSMul.algebraMap_injective (Polynomial k) (RatFunc k) (by simpa using h2))
    refine ⟨qOp * L, hqL_mem, mul_ne_zero hqOp_ne hLne, fun s ↦ ?_⟩
    have hdiv : RightDivides k (RatFunc k) (Ls s) L₀ :=
      rightDivides_lclmFinset k (RatFunc k) hSne (Finset.mem_image_of_mem Ls (Finset.mem_univ s))
    rcases (rightDivides_iff k _).mp hdiv with ⟨R, hR⟩
    have hkill_L : opApply k n U L (formCoeff k n U (extDeriv k n U ω) s).val = 0 := by
      dsimp only [L]
      rw [opApply_diffOpKToRing, hR, map_mul, diffOpKApply_mul, hLs_kill s, diffOpKApply_zero_right]
    rw [opApply_mul, hkill_L, opApply_zero_right]

/-- Algorithmic decision of telescoper existence for differential forms via `ALG:generalcase`. -/
theorem has_telescoper_iff_algGeneralCase_ne_zero {p : ℕ} {ω : DiffForm k n U}
    (hωp : ω ∈ pFormSubmodule k n U (p : ℤ)) :
    (∃ L : DiffOpRing k n, IsTelescoper k n U L ω) ↔
      ∀ s : Finset (Fin n),
        algGeneralCase k n
          (minAnnDiffOpK k n U (formCoeff k n U (extDeriv k n U ω) s).val) ≠ 0 := by
  rw [has_telescoper_iff_all_extDeriv_coeffs_separable k n U hωp]
  refine forall_congr' fun s ↦ ?_
  have hDF : IsDFinite k n U (formCoeff k n U (extDeriv k n U ω) s).val :=
    (mem_dfiniteSubalgebra_iff k n U _).mp (formCoeff k n U (extDeriv k n U ω) s).prop
  exact ((algGeneralCase_spec k n (minAnnDiffOpK_isMonicOp k n U hDF)).1).symm

end MinimalAnnihilatorAndProblems

section JointNonVacuityWitnesses

variable (k : Type*) [Field k] [CharZero k]

/-- Non-degenerate genuinely `(x, t)`-dependent separable operator
`P = ∂_t - 1 / (t + x₁) ∈ k(t, x₁)⟨∂_t⟩` right-dividing `∂_t^2`. -/
def witnessSeparableOp : DiffOpK k 1 :=
  OreExtension.X - OreExtension.C (1 / (varT k 1 + varX k 1 0))

/-- Unconditional non-degenerate joint-hypothesis witness for Section 4 (`LinearlyDiffClosed`,
`LM:solutions`, `COR:solutions`, `LM:gcrd`, `LM:similarity`, `PROP:criterion`, `LM:composition`,
`ALG:completelyreducible`, `ALG:generalcase`): the order-1 operator `P = ∂_t - 1 / (t + x₁)` is
monic, irreducible, completely reducible, genuinely `x`-dependent (`∉ k(t)⟨∂_t⟩`), localized at
`r = t + x₁` with `r(0, t) = t ≠ 0`, `(x, t)`-separable, accepted by `algCompletelyReducible`
and `algGeneralCase`, with nontrivial semisplit solution `t + x₁ ∈ TaylorTower k 1`. -/
theorem witness_section4_nonvacuity :
    let P := witnessSeparableOp k
    let c : Fin 1 → k := fun _ ↦ 0
    let U := TaylorTower k 1
    IsMonicOp k (ParamRatFunc k 1) P ∧
      opDeg k (ParamRatFunc k 1) P = 1 ∧
      IsIrreducibleOp k (ParamRatFunc k 1) P ∧
      IsCompletelyReducible k (ParamRatFunc k 1) P ∧
      IsRegularAtX k 1 c P ∧
      (∃ (r : ParamPoly k 1) (c' : Fin 1 → k), IsLocOp k 1 r P ∧ evalPolyAtX k 1 c' r ≠ 0) ∧
      IsSeparableOp k 1 P ∧
      (∀ L : DiffOpT k, embedOpT k 1 L ≠ P) ∧
      algCompletelyReducible k 1 P ≠ 0 ∧
      algGeneralCase k 1 P ≠ 0 ∧
      ∃ y : U, y ≠ 0 ∧ y ∈ solSpace k 1 U P ∧ IsSemisplit k 1 U y := by
  let P := witnessSeparableOp k
  let t : ParamRatFunc k 1 := varT k 1
  let x : ParamRatFunc k 1 := varX k 1 0
  let s : ParamRatFunc k 1 := t + x
  let r : ParamPoly k 1 := polyT k 1 + polyX k 1 0
  let c : Fin 1 → k := fun _ ↦ 0
  have hs_ne : s ≠ 0 := by
    intro h0
    have hd := congrArg (derivT k 1) h0
    simp only [s, t, x, map_add, derivT_varT, derivT_varX, add_zero, map_zero] at hd
    exact one_ne_zero hd
  have hdt_s : derivT k 1 s = 1 := by
    dsimp only [s, t, x]; rw [map_add, derivT_varT, derivT_varX, add_zero]
  have hPcoeff : ∀ i : ℕ, P.coeff i =
      (if i = 1 then 1 else 0) - (if i = 0 then 1 / s else 0) := fun i ↦ by
    dsimp only [P, witnessSeparableOp, s, t, x]
    rw [OreExtension.coeff_sub, OreExtension.coeff_X, OreExtension.coeff_C]
  have hPdeg : opDeg k (ParamRatFunc k 1) P = 1 := by
    apply le_antisymm
    · refine (opDeg_le_iff k _).mpr fun i hi ↦ ?_
      rw [hPcoeff i]; simp [show ¬(i = 1) by omega, show ¬(i = 0) by omega]
    · apply le_opDeg_of_ne_zero k _
      rw [hPcoeff 1]; simp
  have hPmon : IsMonicOp k (ParamRatFunc k 1) P := by
    rw [isMonicOp_iff, opLC_eq, hPdeg, hPcoeff 1]; simp
  have hPirr : IsIrreducibleOp k (ParamRatFunc k 1) P := by
    rw [isIrreducibleOp_iff]
    refine ⟨by omega, fun Q hQP ↦ ?_⟩
    by_cases hQ0 : Q = 0
    · left; rw [hQ0, opDeg_zero]
    · have hle := opDeg_le_of_rightDivides k _ (isMonicOp_ne_zero k _ hPmon) hQP
      omega
  have hPcr : IsCompletelyReducible k (ParamRatFunc k 1) P := by
    have hsing : lclmFinset k (ParamRatFunc k 1) ({P} : Finset (DiffOpK k 1)) = P := by
      have hSne : ∀ R ∈ ({P} : Finset (DiffOpK k 1)), R ≠ 0 := fun R hR ↦ by
        rw [Finset.mem_singleton.mp hR]; exact isMonicOp_ne_zero k _ hPmon
      refine eq_of_isMonicOp_of_rightDivides_of_opDeg_le k _
        (lclmFinset_isMonicOp k _ hSne) hPmon
        (lclmFinset_rightDivides k _ hSne fun R hR ↦ by
          rw [Finset.mem_singleton.mp hR]; exact rightDivides_refl k _ P) ?_
      exact opDeg_le_of_rightDivides k _ (lclmFinset_ne_zero k _ hSne)
        (rightDivides_lclmFinset k _ hSne (Finset.mem_singleton_self P))
    rw [← hsing]
    exact isCompletelyReducible_of_monic_lclmFinset k _ fun R hR ↦ by
      rwa [Finset.mem_singleton.mp hR]
  have hrc : evalPolyAtX k 1 c r ≠ 0 := by
    dsimp only [r, c]
    rw [map_add, evalPolyAtX_polyT, evalPolyAtX_polyX, map_zero, add_zero]
    exact Polynomial.X_ne_zero
  have hPreg : IsRegularAtX k 1 c P := by
    rw [isRegularAtX_iff]
    intro i
    rw [hPcoeff i]
    refine (evalAtXSubalgebra k 1 c).sub_mem ?_ ?_
    · split_ifs
      · exact (evalAtXSubalgebra k 1 c).one_mem
      · exact (evalAtXSubalgebra k 1 c).zero_mem
    · split_ifs
      · rw [mem_evalAtXSubalgebra_iff]
        refine ⟨1, r, hrc, ?_⟩
        dsimp only [s, r, t, x]
        rw [map_one, map_add, varT_eq, varX_eq]
      · exact (evalAtXSubalgebra k 1 c).zero_mem
  have hPloc_ex : ∃ (r' : ParamPoly k 1) (c' : Fin 1 → k),
      IsLocOp k 1 r' P ∧ evalPolyAtX k 1 c' r' ≠ 0 := by
    have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
    obtain ⟨r', hr'ne, hr'loc⟩ := exists_isLocOp k 1 P
    obtain ⟨c', hc'⟩ := exists_evalPolyAtX_ne_zero k 1 hr'ne
    exact ⟨r', c', hr'loc, hc'⟩
  have hPfac : (OreExtension.X + OreExtension.C (1 / s)) * P = OreExtension.X ^ 2 := by
    have hXmul : (OreExtension.X : DiffOpK k 1) * OreExtension.C (1 / s) =
        OreExtension.C (1 / s) * OreExtension.X + OreExtension.C (derivT k 1 (1 / s)) := by
      simpa [derivToSigma_apply] using
        (OreExtension.X_mul_C (σ := AlgHom.id k (ParamRatFunc k 1))
          (δ := derivToSigma k (ParamRatFunc k 1) (derivT k 1)) (1 / s))
    have hdt_inv : derivT k 1 (1 / s) = -(1 / s) ^ 2 := by
      rw [derivation_div, Derivation.map_one_eq_zero, hdt_s]
      field_simp [hs_ne]
      ring
    dsimp only [P, witnessSeparableOp, s, t, x]
    change (OreExtension.X + OreExtension.C (1 / s)) * (OreExtension.X - OreExtension.C (1 / s)) =
      OreExtension.X ^ 2
    rw [add_mul, mul_sub, mul_sub, ← sq, hXmul, hdt_inv, ← OreExtension.C_mul,
      show -(1 / s) ^ 2 = -((1 / s) * (1 / s)) by ring, map_neg]
    abel
  have hPsep : IsSeparableOp k 1 P := by
    refine (isSeparableOp_iff k 1).mpr ⟨isMonicOp_ne_zero k _ hPmon, OreExtension.X ^ 2, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun T : DiffOpT k ↦ T.coeff 2) h0
      rw [OreExtension.X_pow_eq_monomial, OreExtension.coeff_monomial,
        OreExtension.coeff_zero] at hc
      simp at hc
    · refine (rightDivides_iff k _).mpr ⟨OreExtension.X + OreExtension.C (1 / s), ?_⟩
      rw [map_pow, embedOpT_X, hPfac]
  have hnot_T : ∀ L : DiffOpT k, embedOpT k 1 L ≠ P := by
    intro L hL
    have hc := congrArg (fun T : DiffOpK k 1 ↦ T.coeff 0) hL
    rw [embedOpT_coeff, hPcoeff 0] at hc
    simp only [show ¬((0 : ℕ) = 1) by decide, ↓reduceIte, zero_sub] at hc
    have hdx := congrArg (derivX k 1 0) hc
    rw [derivX_ratFuncToParam, map_neg, derivation_div, Derivation.map_one_eq_zero,
      show derivX k 1 0 s = 1 from by
        dsimp only [s, t, x]; rw [map_add, derivX_varT, derivX_varX_self, zero_add],
      mul_zero, one_mul, zero_sub, neg_div, neg_neg] at hdx
    have h1 : (1 : ParamRatFunc k 1) / s ^ 2 = 0 := hdx.symm
    exact one_ne_zero ((div_eq_zero_iff.mp h1).resolve_right (pow_ne_zero 2 hs_ne))
  have hcr_ne : algCompletelyReducible k 1 P ≠ 0 :=
    (algCompletelyReducible_spec k 1 hPmon hPcr).1.mpr hPsep
  have hgen_ne : algGeneralCase k 1 P ≠ 0 :=
    (algGeneralCase_spec k 1 hPmon).1.mpr hPsep
  let U := TaylorTower k 1
  let y : U := algebraMap (ParamRatFunc k 1) U s
  have hy_ne : y ≠ 0 := fun h0 ↦
    hs_ne ((algebraMap (ParamRatFunc k 1) U).injective (h0.trans (map_zero _).symm))
  have hy_sol : y ∈ solSpace k 1 U P := by
    rw [mem_solSpace_iff]
    change diffOpKApply k 1 U (OreExtension.X - OreExtension.C (1 / s)) y = 0
    rw [sub_eq_add_neg, diffOpKApply_add_left, diffOpKApply_X,
      show -(OreExtension.C (1 / s) : DiffOpK k 1) = OreExtension.C (-(1 / s)) by rw [map_neg],
      diffOpKApply_C]
    dsimp only [y]
    rw [extDerivT_algebraMap, hdt_s, map_one, ← map_mul, neg_mul, one_div, inv_mul_cancel₀ hs_ne,
      map_neg, map_one, add_neg_cancel]
  have hy_semi : IsSemisplit k 1 U y := by
    dsimp only [y, s, t, x]
    rw [map_add, ← mem_semisplitSubring_iff]
    refine (semisplitSubring k 1 U).add_mem ?_ ?_
    · rw [mem_semisplitSubring_iff]
      have htX : algebraMap (ParamRatFunc k 1) U (varT k 1) ∈ constX k 1 U := by
        rw [← ratFuncToParam_algebraMap_X]
        exact ratFuncToParam_mem_constX k 1 U _
      exact isSemisplit_of_mem_constX k 1 U htX
    · rw [mem_semisplitSubring_iff]
      have hxT : algebraMap (ParamRatFunc k 1) U (varX k 1 0) ∈ constT k 1 U := by
        rw [← xRatFuncToParam_xVarX k 1 0]
        exact xRatFuncToParam_mem_constT k 1 U _
      exact isSemisplit_of_mem_constT k 1 U hxT
  exact ⟨hPmon, hPdeg, hPirr, hPcr, hPreg, hPloc_ex, hPsep, hnot_T, hcr_ne, hgen_ne,
    ⟨y, hy_ne, hy_sol, hy_semi⟩⟩

/-- Unconditional non-degenerate witness for Sections 1–3 (`THM:ppl`, `LM:ppl`, Example 1):
the Calabi–Yau 4-form `calabiYauForm k` is a nonzero closed 4-form in 5 variables admitting a
telescoper in `k(t)⟨∂_t⟩ \ {0}`. -/
theorem witness_calabiYau_nonvacuity :
    calabiYauForm k ≠ 0 ∧
      calabiYauForm k ∈ pFormSubmodule k 5 (ParamRatFunc k 5) 4 ∧
      IsClosedForm k 5 (ParamRatFunc k 5) (calabiYauForm k) ∧
      ∃ L : DiffOpRing k 5, IsTelescoper k 5 (ParamRatFunc k 5) L (calabiYauForm k) :=
  ⟨calabiYauForm_ne_zero k, calabiYauForm_mem_pForm k, calabiYauForm_closed k,
    calabiYauForm_has_telescoper k⟩

end JointNonVacuityWitnesses

end Papers.arxiv_2101_06576
