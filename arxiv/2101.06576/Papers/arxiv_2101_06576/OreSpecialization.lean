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

public import Papers.arxiv_2101_06576.DiffForms
public import Papers.arxiv_2101_06576.EvalAtX
public import Papers.arxiv_2101_06576.OreSimilarity

import Mathlib.Tactic.Ring

/-!
# Specialization, Semisplit Operators, and Similarity in `K⟨∂_t⟩`

This module formalizes the concrete operator rings and Section 4.1 theorems
(`main.tex:485, 543-649`) of `main.tex` (`arXiv:2101.06576`):
- Concrete operator rings `DiffOpK k n = K⟨∂_t⟩` and `DiffOpT k = k(t)⟨∂_t⟩`, the canonical
  embedding `embedOpT : k(t)⟨∂_t⟩ ↪ K⟨∂_t⟩`, the bridge `diffOpKToRing : K⟨∂_t⟩ ↪ DiffOpRing k n`,
  and evaluation `evalOpAtX c : P ↦ P_{x=c}`.
- **Lemma `LM:samecoefficients`** (`same_coefficients_lemma`) and **Corollary
  `cor:semisplitoperators`** (`semisplit_operators_corollary`).
- `(x, t)`-separability (`IsSeparableOp`), **Lemma `LM:gcrd`** (`gcrd_lemma_one`,
  `gcrd_lemma_two`), **Lemma `LM:mcrdecomposition`** (`mcr_decomposition_embedOpT`), and
  **Lemma `LM:similarity`** (`similarity_lemma`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06576

open TauCeti

section ConcreteOperators

variable (k : Type*) [Field k] (n : ℕ)

/-- Univariate differential operator ring `K⟨∂_t⟩` where `K = k(t, x₁, …, xₙ)`. -/
abbrev DiffOpK := UniDiffOp k (ParamRatFunc k n) (derivT k n)

/-- Univariate differential operator ring `k(t)⟨∂_t⟩` with constant coefficients in `x`. -/
abbrev DiffOpT := UniDiffOp k (RatFunc k) (ratFuncDerivT k)

/-- Canonical `k`-algebra embedding `k(t)⟨∂_t⟩ ↪ K⟨∂_t⟩`. -/
def embedOpT : DiffOpT k →ₐ[k] DiffOpK k n :=
  mapUniDiffOp k (RatFunc k) (ratFuncToParam k n) (fun a ↦ (derivT_ratFuncToParam k n a).symm)

theorem embedOpT_coeff (L : DiffOpT k) (i : ℕ) :
    (embedOpT k n L).coeff i = ratFuncToParam k n (L.coeff i) :=
  mapUniDiffOp_coeff k (RatFunc k) (ratFuncToParam k n) _ L i

theorem embedOpT_injective : Function.Injective (embedOpT k n) := by
  intro L₁ L₂ h
  apply OreExtension.ext
  intro i
  apply ratFuncToParam_injective k n
  rw [← embedOpT_coeff, ← embedOpT_coeff, h]

theorem embedOpT_eq_zero_iff (L : DiffOpT k) : embedOpT k n L = 0 ↔ L = 0 :=
  ⟨fun h ↦ embedOpT_injective k n (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩

theorem embedOpT_opDeg (L : DiffOpT k) :
    opDeg k (ParamRatFunc k n) (embedOpT k n L) = opDeg k (RatFunc k) L := by
  apply le_antisymm (mapUniDiffOp_opDeg_le k (RatFunc k) _ _ L)
  by_cases hL : L = 0
  · rw [hL, opDeg_zero]; exact Nat.zero_le _
  · apply le_opDeg_of_ne_zero k (ParamRatFunc k n)
    rw [mapUniDiffOp_coeff, ← opLC_eq]
    intro h0
    have hlc : opLC k (RatFunc k) L = 0 := ratFuncToParam_injective k n (h0.trans (map_zero _).symm)
    exact hL ((opLC_eq_zero_iff k (RatFunc k)).mp hlc)

theorem embedOpT_opLC (L : DiffOpT k) :
    opLC k (ParamRatFunc k n) (embedOpT k n L) = ratFuncToParam k n (opLC k (RatFunc k) L) := by
  rw [opLC_eq, embedOpT_opDeg, embedOpT_coeff, ← opLC_eq]

theorem embedOpT_isMonicOp_iff (L : DiffOpT k) :
    IsMonicOp k (ParamRatFunc k n) (embedOpT k n L) ↔ IsMonicOp k (RatFunc k) L := by
  rw [isMonicOp_iff, isMonicOp_iff, embedOpT_opLC]
  constructor
  · intro h
    exact ratFuncToParam_injective k n (h.trans (map_one _).symm)
  · intro h; rw [h, map_one]

theorem embedOpT_C (a : RatFunc k) :
    embedOpT k n (OreExtension.C a) = OreExtension.C (ratFuncToParam k n a) :=
  mapUniDiffOp_C k (RatFunc k) (ratFuncToParam k n) _ a

theorem embedOpT_X :
    embedOpT k n (OreExtension.X : DiffOpT k) = (OreExtension.X : DiffOpK k n) :=
  mapUniDiffOp_X k (RatFunc k) (ratFuncToParam k n) _

theorem extDerivT_algebraMap (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
    [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U] (a : ParamRatFunc k n) :
    extDerivT k n U (algebraMap (ParamRatFunc k n) U a) =
      algebraMap (ParamRatFunc k n) U (derivT k n a) := by
  rw [extDerivT_eq, DiffExtension.deriv_algebraMap, ← derivT_eq]

/-- Action of `P ∈ K⟨∂_t⟩` on any differential extension `U` of `K`. -/
def diffOpKApply (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
    [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]
    (P : DiffOpK k n) (u : U) : U :=
  uniOpEnd k (ParamRatFunc k n) U (extDerivT k n U) (extDerivT_algebraMap k n U) P u

theorem diffOpKApply_add_left (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
    [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]
    (P Q : DiffOpK k n) (u : U) :
    diffOpKApply k n U (P + Q) u = diffOpKApply k n U P u + diffOpKApply k n U Q u := by
  simp [diffOpKApply]

theorem diffOpKApply_add_right (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
    [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]
    (P : DiffOpK k n) (u v : U) :
    diffOpKApply k n U P (u + v) = diffOpKApply k n U P u + diffOpKApply k n U P v := by
  simp [diffOpKApply]

theorem diffOpKApply_mul (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
    [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]
    (P Q : DiffOpK k n) (u : U) :
    diffOpKApply k n U (P * Q) u = diffOpKApply k n U P (diffOpKApply k n U Q u) := by
  simp [diffOpKApply]

theorem diffOpKApply_C (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
    [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]
    (a : ParamRatFunc k n) (u : U) :
    diffOpKApply k n U (OreExtension.C a) u = algebraMap (ParamRatFunc k n) U a * u :=
  uniOpEnd_C k (ParamRatFunc k n) U _ _ a u

theorem diffOpKApply_X (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
    [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U] (u : U) :
    diffOpKApply k n U OreExtension.X u = extDerivT k n U u :=
  uniOpEnd_X k (ParamRatFunc k n) U _ _ u

theorem diffOpKApply_one (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
    [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U] (u : U) :
    diffOpKApply k n U 1 u = u := by
  simp [diffOpKApply]

theorem diffOpKApply_zero_left (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
    [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U] (u : U) :
    diffOpKApply k n U 0 u = 0 := by
  simp [diffOpKApply]

theorem diffOpKApply_zero_right (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
    [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U] (P : DiffOpK k n) :
    diffOpKApply k n U P 0 = 0 := by
  simp [diffOpKApply]

theorem diffOpKApply_apply_eq_sum (U : Type*) [Field U] [Algebra k U]
    [Algebra (ParamRatFunc k n) U] [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]
    (P : DiffOpK k n) (u : U) :
    diffOpKApply k n U P u =
      ∑ i ∈ Finset.range (opDeg k (ParamRatFunc k n) P + 1),
        algebraMap (ParamRatFunc k n) U (P.coeff i) * (extDerivT k n U : U → U)^[i] u :=
  uniOpEnd_apply_eq_sum k (ParamRatFunc k n) U _ _ P u

/-- Canonical embedding `K⟨∂_t⟩ ↪ 𝔇 = DiffOpRing k n` connecting Section 4 to Sections 1–3. -/
def diffOpKToRing : DiffOpK k n →ₐ[k] DiffOpRing k n :=
  OreExtension.liftAlgHom (opCAlgHom k n) (opDT k n) (fun a ↦ by
    rw [opCAlgHom_apply, opCAlgHom_apply, opCAlgHom_apply, opDT_eq, opD_mul_opC,
      AlgHom.id_apply, derivToSigma_apply, derivT_eq, add_comm])

theorem diffOpKToRing_C (a : ParamRatFunc k n) :
    diffOpKToRing k n (OreExtension.C a) = opC k n a := by
  unfold diffOpKToRing
  rw [OreExtension.liftAlgHom_C, opCAlgHom_apply]

theorem diffOpKToRing_X :
    diffOpKToRing k n (OreExtension.X : DiffOpK k n) = opDT k n := by
  unfold diffOpKToRing
  exact OreExtension.liftAlgHom_X _ _ _

theorem opApply_diffOpKToRing [CharZero k] (U : Type*) [Field U] [Algebra k U]
    [Algebra (ParamRatFunc k n) U] [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]
    (P : DiffOpK k n) (u : U) :
    opApply k n U (diffOpKToRing k n P) u = diffOpKApply k n U P u := by
  induction P using OreExtension.induction_on_mul generalizing u with
  | C a => rw [diffOpKToRing_C, opApply_opC, diffOpKApply_C]
  | X => rw [diffOpKToRing_X, opDT_eq, opApply_opD, ← extDerivT_eq, diffOpKApply_X]
  | add P Q hP hQ => rw [map_add, opApply_add_left, diffOpKApply_add_left, hP, hQ]
  | mul P Q hP hQ => rw [map_mul, opApply_mul, diffOpKApply_mul, hQ, hP]

theorem diffOpKToRing_embedOpT_mem_diffOpTSubalg (L : DiffOpT k) :
    diffOpKToRing k n (embedOpT k n L) ∈ diffOpTSubalg k n := by
  induction L using OreExtension.induction_on_mul with
  | C a =>
    rw [embedOpT_C, diffOpKToRing_C]
    exact opC_ratFuncToParam_mem_diffOpTSubalg k n a
  | X =>
    rw [embedOpT_X, diffOpKToRing_X]
    exact opDT_mem_diffOpTSubalg k n
  | add P Q hP hQ =>
    rw [map_add, map_add]
    exact (diffOpTSubalg k n).add_mem hP hQ
  | mul P Q hP hQ =>
    rw [map_mul, map_mul]
    exact (diffOpTSubalg k n).mul_mem hP hQ

theorem exists_embedOpT_of_mem_diffOpTSubalg {L : DiffOpRing k n} (hL : L ∈ diffOpTSubalg k n) :
    ∃ L₀ : DiffOpT k, diffOpKToRing k n (embedOpT k n L₀) = L := by
  obtain ⟨c, rfl⟩ := exists_diffOpT_normal_form k n hL
  refine ⟨c.sum fun m a ↦ OreExtension.C a * OreExtension.X ^ m, ?_⟩
  rw [Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_pow, embedOpT_C, embedOpT_X, diffOpKToRing_C, diffOpKToRing_X]

theorem diffOpKToRing_injective [CharZero k] : Function.Injective (diffOpKToRing k n) := by
  intro P₁ P₂ h
  suffices h0 : ∀ P : DiffOpK k n, diffOpKToRing k n P = 0 → P = 0 by
    exact sub_eq_zero.mp (h0 (P₁ - P₂) (by rw [map_sub, h, sub_self]))
  intro P hP
  apply OreExtension.ext
  intro m
  have heq : diffOpKToRing k n P =
      ∑ i ∈ P.toFinsupp.support, opC k n (P.coeff i) * opDPow k n (Finsupp.single none i) := by
    conv_lhs => rw [← OreExtension.sum_monomial_eq P, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← OreExtension.C_mul_X_pow_eq_monomial, map_mul, map_pow, diffOpKToRing_C,
      diffOpKToRing_X, opDT_eq, opDPow_single]
  have hlin : ∀ (s : Finset ℕ) (f : ℕ → DiffOpRing k n) (α : Option (Fin n) →₀ ℕ),
      opCoeff k n (∑ i ∈ s, f i) α = ∑ i ∈ s, opCoeff k n (f i) α := by
    intro s f α
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ihs => rw [Finset.sum_insert ha, opCoeff_add, ihs, Finset.sum_insert ha]
  have hc := congrArg (fun Q ↦ opCoeff k n Q (Finsupp.single none m)) (heq.symm.trans hP)
  rw [hlin, opCoeff_zero] at hc
  have hterm : ∀ i ∈ P.toFinsupp.support,
      opCoeff k n (opC k n (P.coeff i) * opDPow k n (Finsupp.single none i))
        (Finsupp.single none m) = if i = m then P.coeff m else 0 := by
    intro i _
    rw [opCoeff_opC_mul_opDPow]
    by_cases him : i = m
    · subst him; simp
    · have hne : Finsupp.single (none : Option (Fin n)) i ≠ Finsupp.single none m := by
        intro he
        have := congrArg (fun f : Option (Fin n) →₀ ℕ ↦ f none) he
        simp only [Finsupp.single_eq_same] at this
        exact him this
      simp [him, hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hc
  rw [OreExtension.coeff_zero]
  split_ifs at hc with hm
  · exact hc
  · rw [OreExtension.coeff_def]; exact Finsupp.notMem_support_iff.mp hm

/-- Restriction of `∂_t` to the regular subalgebra `evalAtXSubalgebra k n c`. -/
def evalAtXDerivT (c : Fin n → k) :
    Derivation k (evalAtXSubalgebra k n c) (evalAtXSubalgebra k n c) where
  toFun a := ⟨derivT k n a.val, derivT_mem_evalAtXSubalgebra k n c a.prop⟩
  map_add' a b := Subtype.ext (map_add (derivT k n) a.val b.val)
  map_smul' r a := Subtype.ext ((derivT k n).map_smul r a.val)
  map_one_eq_zero' := Subtype.ext (derivT k n).map_one_eq_zero
  leibniz' a b := Subtype.ext ((derivT k n).leibniz a.val b.val)

/-- Predicate that all coefficients of `P ∈ K⟨∂_t⟩` are regular at `x = c ∈ kⁿ`. -/
def IsRegularAtX (c : Fin n → k) (P : DiffOpK k n) : Prop :=
  ∀ i : ℕ, P.coeff i ∈ evalAtXSubalgebra k n c

theorem isRegularAtX_iff {c : Fin n → k} {P : DiffOpK k n} :
    IsRegularAtX k n c P ↔ ∀ i : ℕ, P.coeff i ∈ evalAtXSubalgebra k n c := by rfl

/-- Predicate that all coefficients of `P ∈ K⟨∂_t⟩` lie in `k(t)[x, 1/r]` (`main.tex:554`). -/
def IsLocOp (r : ParamPoly k n) (P : DiffOpK k n) : Prop :=
  ∀ i : ℕ, P.coeff i ∈ locSubalgebra k n r

theorem isLocOp_iff {r : ParamPoly k n} {P : DiffOpK k n} :
    IsLocOp k n r P ↔ ∀ i : ℕ, P.coeff i ∈ locSubalgebra k n r := by rfl

theorem isRegularAtX_of_isLocOp {r : ParamPoly k n} {c : Fin n → k}
    (hr : evalPolyAtX k n c r ≠ 0) {P : DiffOpK k n} (hP : IsLocOp k n r P) :
    IsRegularAtX k n c P :=
  fun i ↦ locSubalgebra_le_evalAtXSubalgebra k n r c hr (hP i)

theorem exists_isLocOp (P : DiffOpK k n) :
    ∃ r : ParamPoly k n, r ≠ 0 ∧ IsLocOp k n r P := by
  obtain ⟨r, hr, hmem⟩ := exists_locSubalgebra_mem k n P.toFinsupp.support (fun i ↦ P.coeff i)
  refine ⟨r, hr, fun i ↦ ?_⟩
  by_cases hi : i ∈ P.toFinsupp.support
  · exact hmem i hi
  · have h0 : P.coeff i = 0 := by
      rw [OreExtension.coeff_def]; exact Finsupp.notMem_support_iff.mp hi
    rw [h0]
    exact (locSubalgebra k n r).zero_mem

private lemma evalAtXAlgHom_evalAtXDerivT (c : Fin n → k) (a : evalAtXSubalgebra k n c) :
    evalAtXAlgHom k n c (evalAtXDerivT k n c a) = ratFuncDerivT k (evalAtXAlgHom k n c a) :=
  evalAtXAlgHom_derivT k n c a

/-- Evaluation homomorphism on operators with coefficients in `evalAtXSubalgebra k n c`. -/
def evalOpOfSub (c : Fin n → k) :
    UniDiffOp k (evalAtXSubalgebra k n c) (evalAtXDerivT k n c) →ₐ[k] DiffOpT k :=
  mapUniDiffOp k (evalAtXSubalgebra k n c) (evalAtXAlgHom k n c)
    (evalAtXAlgHom_evalAtXDerivT k n c)

private lemma evalOpOfSub_coeff (c : Fin n → k)
    (P : UniDiffOp k (evalAtXSubalgebra k n c) (evalAtXDerivT k n c)) (i : ℕ) :
    (evalOpOfSub k n c P).coeff i = evalAtXAlgHom k n c (P.coeff i) :=
  mapUniDiffOp_coeff k (evalAtXSubalgebra k n c) (evalAtXAlgHom k n c)
    (evalAtXAlgHom_evalAtXDerivT k n c) P i

private lemma evalAtXDerivT_val (c : Fin n → k) (a : evalAtXSubalgebra k n c) :
    (evalAtXSubalgebra k n c).val (evalAtXDerivT k n c a) =
      derivT k n ((evalAtXSubalgebra k n c).val a) := by
  rfl

/-- Inclusion of operators over `evalAtXSubalgebra k n c` into `DiffOpK k n`. -/
def liftOpFromSub (c : Fin n → k) :
    UniDiffOp k (evalAtXSubalgebra k n c) (evalAtXDerivT k n c) →ₐ[k] DiffOpK k n :=
  mapUniDiffOp k (evalAtXSubalgebra k n c) (evalAtXSubalgebra k n c).val (evalAtXDerivT_val k n c)

private lemma liftOpFromSub_coeff (c : Fin n → k)
    (P : UniDiffOp k (evalAtXSubalgebra k n c) (evalAtXDerivT k n c)) (i : ℕ) :
    (liftOpFromSub k n c P).coeff i = (evalAtXSubalgebra k n c).val (P.coeff i) :=
  mapUniDiffOp_coeff k (evalAtXSubalgebra k n c) (evalAtXSubalgebra k n c).val
    (evalAtXDerivT_val k n c) P i

private def liftBackOp (c : Fin n → k) (P : DiffOpK k n) (hP : IsRegularAtX k n c P) :
    UniDiffOp k (evalAtXSubalgebra k n c) (evalAtXDerivT k n c) :=
  ∑ i ∈ P.toFinsupp.support, OreExtension.monomial i ⟨P.coeff i, (isRegularAtX_iff k n).mp hP i⟩

private lemma liftBackOp_coeff (c : Fin n → k) (P : DiffOpK k n) (hP : IsRegularAtX k n c P)
    (i : ℕ) : (liftBackOp k n c P hP).coeff i = ⟨P.coeff i, (isRegularAtX_iff k n).mp hP i⟩ := by
  classical
  unfold liftBackOp
  rw [OreExtension.finsetSum_coeff]
  have hterm : ∀ m ∈ P.toFinsupp.support,
      (OreExtension.monomial (σ := AlgHom.id k (evalAtXSubalgebra k n c))
        (δ := derivToSigma k (evalAtXSubalgebra k n c) (evalAtXDerivT k n c))
        m ⟨P.coeff m, (isRegularAtX_iff k n).mp hP m⟩).coeff i =
          if m = i then ⟨P.coeff i, (isRegularAtX_iff k n).mp hP i⟩ else 0 := by
    intro m _
    rw [OreExtension.coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · apply Subtype.ext
    change (0 : ParamRatFunc k n) = P.coeff i
    rw [OreExtension.coeff_def]
    exact (Finsupp.notMem_support_iff.mp hi).symm

private lemma liftOpFromSub_liftBackOp (c : Fin n → k) (P : DiffOpK k n)
    (hP : IsRegularAtX k n c P) :
    liftOpFromSub k n c (liftBackOp k n c P hP) = P := by
  apply OreExtension.ext
  intro i
  rw [liftOpFromSub_coeff, liftBackOp_coeff]
  rfl

/-- Evaluation `P_{x=c} ∈ k(t)⟨∂_t⟩` of an operator `P ∈ K⟨∂_t⟩` regular at `x = c ∈ kⁿ`
(`main.tex:595`). -/
def evalOpAtX (c : Fin n → k) (P : DiffOpK k n) : DiffOpT k :=
  @dite _ (IsRegularAtX k n c P) (Classical.propDecidable _)
    (fun hP ↦ evalOpOfSub k n c (liftBackOp k n c P hP)) (fun _ ↦ 0)

theorem evalOpAtX_coeff (c : Fin n → k) {P : DiffOpK k n} (hP : IsRegularAtX k n c P) (i : ℕ) :
    (evalOpAtX k n c P).coeff i =
      evalAtXAlgHom k n c ⟨P.coeff i, (isRegularAtX_iff k n).mp hP i⟩ := by
  unfold evalOpAtX
  split_ifs
  rw [evalOpOfSub_coeff, liftBackOp_coeff]

theorem isRegularAtX_mul (c : Fin n → k) {P Q : DiffOpK k n}
    (hP : IsRegularAtX k n c P) (hQ : IsRegularAtX k n c Q) :
    IsRegularAtX k n c (P * Q) := by
  intro i
  have heq : P * Q = liftOpFromSub k n c (liftBackOp k n c P hP * liftBackOp k n c Q hQ) := by
    rw [map_mul, liftOpFromSub_liftBackOp, liftOpFromSub_liftBackOp]
  rw [heq, liftOpFromSub_coeff]
  exact ((liftBackOp k n c P hP * liftBackOp k n c Q hQ).coeff i).prop

theorem evalOpAtX_mul (c : Fin n → k) {P Q : DiffOpK k n}
    (hP : IsRegularAtX k n c P) (hQ : IsRegularAtX k n c Q) :
    evalOpAtX k n c (P * Q) = evalOpAtX k n c P * evalOpAtX k n c Q := by
  have hPQ := isRegularAtX_mul k n c hP hQ
  have hback : liftBackOp k n c (P * Q) hPQ = liftBackOp k n c P hP * liftBackOp k n c Q hQ := by
    apply OreExtension.ext
    intro i
    apply Subtype.ext
    have heq : P * Q = liftOpFromSub k n c (liftBackOp k n c P hP * liftBackOp k n c Q hQ) := by
      rw [map_mul, liftOpFromSub_liftBackOp, liftOpFromSub_liftBackOp]
    have hc := congrArg (fun R ↦ R.coeff i) heq
    rw [liftOpFromSub_coeff] at hc
    rw [liftBackOp_coeff]
    exact hc
  unfold evalOpAtX
  split_ifs
  rw [hback, map_mul]

theorem isRegularAtX_embedOpT (c : Fin n → k) (L : DiffOpT k) :
    IsRegularAtX k n c (embedOpT k n L) := fun i ↦ by
  rw [embedOpT_coeff]
  exact ratFuncToParam_mem_evalAtXSubalgebra k n c (L.coeff i)

theorem evalOpAtX_embedOpT (c : Fin n → k) (L : DiffOpT k) :
    evalOpAtX k n c (embedOpT k n L) = L := by
  apply OreExtension.ext
  intro i
  rw [evalOpAtX_coeff k n c (isRegularAtX_embedOpT k n c L) i]
  have hc : (⟨(embedOpT k n L).coeff i, isRegularAtX_embedOpT k n c L i⟩ :
      evalAtXSubalgebra k n c) =
      ⟨ratFuncToParam k n (L.coeff i), ratFuncToParam_mem_evalAtXSubalgebra k n c (L.coeff i)⟩ :=
    Subtype.ext (embedOpT_coeff k n L i)
  rw [hc, evalAtXAlgHom_ratFuncToParam]

theorem evalOpAtX_opDeg_le (c : Fin n → k) {P : DiffOpK k n} (hP : IsRegularAtX k n c P) :
    opDeg k (RatFunc k) (evalOpAtX k n c P) ≤ opDeg k (ParamRatFunc k n) P := by
  rw [opDeg_le_iff]
  intro i hi
  rw [evalOpAtX_coeff k n c hP i]
  have h0 : (⟨P.coeff i, hP i⟩ : evalAtXSubalgebra k n c) = 0 :=
    Subtype.ext (coeff_eq_zero_of_opDeg_lt k (ParamRatFunc k n) hi)
  rw [h0, map_zero]

theorem evalOpAtX_opDeg_of_isMonicOp (c : Fin n → k) {P : DiffOpK k n}
    (hP : IsRegularAtX k n c P) (hmon : IsMonicOp k (ParamRatFunc k n) P) :
    opDeg k (RatFunc k) (evalOpAtX k n c P) = opDeg k (ParamRatFunc k n) P := by
  apply le_antisymm (evalOpAtX_opDeg_le k n c hP)
  apply le_opDeg_of_ne_zero k (RatFunc k)
  rw [evalOpAtX_coeff k n c hP]
  have h1 : (⟨P.coeff (opDeg k (ParamRatFunc k n) P),
      (isRegularAtX_iff k n).mp hP (opDeg k (ParamRatFunc k n) P)⟩ :
        evalAtXSubalgebra k n c) = 1 :=
    Subtype.ext (show P.coeff (opDeg k (ParamRatFunc k n) P) = 1 by
      rw [← opLC_eq]; exact (isMonicOp_iff k _).mp hmon)
  rw [h1, map_one]
  exact one_ne_zero

theorem evalOpAtX_isMonicOp (c : Fin n → k) {P : DiffOpK k n}
    (hP : IsRegularAtX k n c P) (hmon : IsMonicOp k (ParamRatFunc k n) P) :
    IsMonicOp k (RatFunc k) (evalOpAtX k n c P) := by
  rw [isMonicOp_iff, opLC_eq, evalOpAtX_opDeg_of_isMonicOp k n c hP hmon, evalOpAtX_coeff k n c hP]
  have h1 : (⟨P.coeff (opDeg k (ParamRatFunc k n) P),
      (isRegularAtX_iff k n).mp hP (opDeg k (ParamRatFunc k n) P)⟩ :
        evalAtXSubalgebra k n c) = 1 :=
    Subtype.ext (show P.coeff (opDeg k (ParamRatFunc k n) P) = 1 by
      rw [← opLC_eq]; exact (isMonicOp_iff k _).mp hmon)
  rw [h1, map_one]

/-- **Lemma `LM:samecoefficients`** (`main.tex:552-558`):
If `P = Q₁ * Q₂` with `P, Q₁, Q₂ ∈ K⟨∂_t⟩` monic and `Q₂ ∈ k(t)[x, 1/r]⟨∂_t⟩`, then
`P ∈ k(t)[x, 1/r]⟨∂_t⟩` iff `Q₁ ∈ k(t)[x, 1/r]⟨∂_t⟩`. -/
theorem same_coefficients_lemma {P Q₁ Q₂ : DiffOpK k n} {r : ParamPoly k n}
    (hPQ : P = Q₁ * Q₂) (hQ₂ : IsMonicOp k (ParamRatFunc k n) Q₂)
    (hQ₂loc : IsLocOp k n r Q₂) :
    IsLocOp k n r P ↔ IsLocOp k n r Q₁ := by
  rw [hPQ]
  exact coeff_mem_of_mul_right_monic k (ParamRatFunc k n) (locSubalgebra k n r).toSubring
    (fun a ha ↦ derivT_mem_locSubalgebra k n r ha) hQ₂ hQ₂loc

/-- Predicate that every coefficient of `Q ∈ K⟨∂_t⟩` is semisplit in `U`. -/
def HasSemisplitCoeffs (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
    [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U] (Q : DiffOpK k n) : Prop :=
  ∀ i : ℕ, IsSemisplit k n U (algebraMap (ParamRatFunc k n) U (Q.coeff i))

theorem hasSemisplitCoeffs_iff (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
    [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U] {Q : DiffOpK k n} :
    HasSemisplitCoeffs k n U Q ↔
      ∀ i : ℕ, IsSemisplit k n U (algebraMap (ParamRatFunc k n) U (Q.coeff i)) := by rfl

/-- **Definition (2)** (`main.tex:548`): A nonzero operator `P ∈ K⟨∂_t⟩` is semisplit if it is
monic and all its coefficients are semisplit in `U`. -/
def IsSemisplitOp (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
    [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U] (P : DiffOpK k n) : Prop :=
  IsMonicOp k (ParamRatFunc k n) P ∧ HasSemisplitCoeffs k n U P

theorem isSemisplitOp_iff (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
    [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U] {P : DiffOpK k n} :
    IsSemisplitOp k n U P ↔
      IsMonicOp k (ParamRatFunc k n) P ∧ HasSemisplitCoeffs k n U P := by rfl

/-- **Corollary `cor:semisplitoperators`** (`main.tex:560-563`):
If `P = Q₁ * Q₂` with `P, Q₁, Q₂ ∈ K⟨∂_t⟩` monic and `Q₂` semisplit, then `P` is semisplit iff
`Q₁` is semisplit. -/
theorem semisplit_operators_corollary (U : Type*) [Field U] [Algebra k U]
    [Algebra (ParamRatFunc k n) U] [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]
    {P Q₁ Q₂ : DiffOpK k n} (hPQ : P = Q₁ * Q₂)
    (hPmon : IsMonicOp k (ParamRatFunc k n) P) (hQ₁mon : IsMonicOp k (ParamRatFunc k n) Q₁)
    (hQ₂ : IsSemisplitOp k n U Q₂) :
    IsSemisplitOp k n U P ↔ IsSemisplitOp k n U Q₁ := by
  let S : Subring (ParamRatFunc k n) :=
    (semisplitSubring k n U).comap (algebraMap (ParamRatFunc k n) U)
  have hS_mem : ∀ a : ParamRatFunc k n, a ∈ S ↔
      IsSemisplit k n U (algebraMap (ParamRatFunc k n) U a) := fun a ↦
    (Subring.mem_comap).trans (mem_semisplitSubring_iff k n U _)
  have hS_closed : ∀ a ∈ S, derivT k n a ∈ S := by
    intro a ha
    rw [hS_mem, ← extDerivT_algebraMap]
    exact extDerivT_isSemisplit k n U ((hS_mem a).mp ha)
  have hQ₂' := (isSemisplitOp_iff k n U).mp hQ₂
  have hQ₂S : ∀ i : ℕ, Q₂.coeff i ∈ S := fun i ↦
    (hS_mem _).mpr ((hasSemisplitCoeffs_iff k n U).mp hQ₂'.2 i)
  have hiff := coeff_mem_of_mul_right_monic k (ParamRatFunc k n) S hS_closed (Q₁ := Q₁) hQ₂'.1 hQ₂S
  rw [← hPQ] at hiff
  rw [isSemisplitOp_iff, isSemisplitOp_iff, hasSemisplitCoeffs_iff, hasSemisplitCoeffs_iff]
  constructor
  · rintro ⟨_, hP⟩
    exact ⟨hQ₁mon, fun i ↦ (hS_mem _).mp (hiff.mp (fun j ↦ (hS_mem _).mpr (hP j)) i)⟩
  · rintro ⟨_, hQ₁⟩
    exact ⟨hPmon, fun i ↦ (hS_mem _).mp (hiff.mpr (fun j ↦ (hS_mem _).mpr (hQ₁ j)) i)⟩

/-- **Definition** (`main.tex:485`): A nonzero operator `P ∈ K⟨∂_t⟩` is `(x, t)`-separable if it
is a right-hand factor of some nonzero operator `L ∈ k(t)⟨∂_t⟩`. -/
def IsSeparableOp (P : DiffOpK k n) : Prop :=
  P ≠ 0 ∧ ∃ L : DiffOpT k, L ≠ 0 ∧ RightDivides k (ParamRatFunc k n) P (embedOpT k n L)

theorem isSeparableOp_iff {P : DiffOpK k n} :
    IsSeparableOp k n P ↔
      P ≠ 0 ∧ ∃ L : DiffOpT k, L ≠ 0 ∧ RightDivides k (ParamRatFunc k n) P (embedOpT k n L) := by
  rfl

/-- **Lemma `LM:gcrd` (Part 1)** (`main.tex:596-601`):
If `P ∈ k(t)[x, 1/r]⟨∂_t⟩` and `L ∈ k(t)⟨∂_t⟩` are monic, `r(c) ≠ 0`, and `gcrd(P_{x=c}, L) = 1`,
then `gcrd(P, L) = 1`. -/
theorem gcrd_lemma_one {P : DiffOpK k n} {L : DiffOpT k} {r : ParamPoly k n} {c : Fin n → k}
    (hPmon : IsMonicOp k (ParamRatFunc k n) P) (hLmon : IsMonicOp k (RatFunc k) L)
    (hPloc : IsLocOp k n r P) (hrc : evalPolyAtX k n c r ≠ 0)
    (hg : gcrd k (RatFunc k) (evalOpAtX k n c P) L = 1) :
    gcrd k (ParamRatFunc k n) P (embedOpT k n L) = 1 := by
  have hPreg : IsRegularAtX k n c P := isRegularAtX_of_isLocOp k n hrc hPloc
  have hLreg : IsRegularAtX k n c (embedOpT k n L) := isRegularAtX_embedOpT k n c L
  have hPne : P ≠ 0 := isMonicOp_ne_zero k (ParamRatFunc k n) hPmon
  have hLne : L ≠ 0 := isMonicOp_ne_zero k (RatFunc k) hLmon
  have hLemb_ne : embedOpT k n L ≠ 0 := (embedOpT_eq_zero_iff k n L).not.mpr hLne
  have hPc_mon : IsMonicOp k (RatFunc k) (evalOpAtX k n c P) :=
    evalOpAtX_isMonicOp k n c hPreg hPmon
  have hPc_ne : evalOpAtX k n c P ≠ 0 := isMonicOp_ne_zero k (RatFunc k) hPc_mon
  have hPc_deg : opDeg k (RatFunc k) (evalOpAtX k n c P) = opDeg k (ParamRatFunc k n) P :=
    evalOpAtX_opDeg_of_isMonicOp k n c hPreg hPmon
  have hL_deg : opDeg k (ParamRatFunc k n) (embedOpT k n L) = opDeg k (RatFunc k) L :=
    embedOpT_opDeg k n L
  let Psub := liftBackOp k n c P hPreg
  let Lsub := liftBackOp k n c (embedOpT k n L) hLreg
  let dP := opDeg k (ParamRatFunc k n) P
  let dL := opDeg k (RatFunc k) L
  let Msub := sylvesterMatrix k (evalAtXSubalgebra k n c) Psub Lsub dP dL
  have hmap_K : Msub.map (evalAtXSubalgebra k n c).val =
      sylvesterMatrix k (ParamRatFunc k n) P (embedOpT k n L) dP dL := by
    have h1 := map_sylvesterMatrix k (evalAtXSubalgebra k n c) (evalAtXSubalgebra k n c).val
      (fun _ ↦ rfl) Psub Lsub dP dL
    change Msub.map (evalAtXSubalgebra k n c).val =
      sylvesterMatrix k (ParamRatFunc k n) (liftOpFromSub k n c Psub)
        (liftOpFromSub k n c Lsub) dP dL at h1
    rwa [liftOpFromSub_liftBackOp, liftOpFromSub_liftBackOp] at h1
  have hmap_T : Msub.map (evalAtXAlgHom k n c) =
      sylvesterMatrix k (RatFunc k) (evalOpAtX k n c P) L dP dL := by
    have h1 := map_sylvesterMatrix k (evalAtXSubalgebra k n c) (evalAtXAlgHom k n c)
      (fun a ↦ evalAtXAlgHom_derivT k n c a) Psub Lsub dP dL
    have hPc_eq : evalOpOfSub k n c Psub = evalOpAtX k n c P := by
      unfold evalOpAtX; split_ifs; rfl
    have hLc_eq : evalOpOfSub k n c Lsub = L := by
      have : evalOpOfSub k n c Lsub = evalOpAtX k n c (embedOpT k n L) := by
        unfold evalOpAtX; split_ifs; rfl
      rw [this, evalOpAtX_embedOpT]
    change Msub.map (evalAtXAlgHom k n c) =
      sylvesterMatrix k (RatFunc k) (evalOpOfSub k n c Psub) (evalOpOfSub k n c Lsub) dP dL at h1
    rwa [hPc_eq, hLc_eq] at h1
  have hdetT_ne : (sylvesterMatrix k (RatFunc k) (evalOpAtX k n c P) L dP dL).det ≠ 0 := by
    have hdet := (gcrd_eq_one_iff_sylvesterDet_ne_zero k (RatFunc k) hPc_ne hLne).mp hg
    rwa [hPc_deg] at hdet
  have hdetSub_ne : Msub.det ≠ 0 := by
    intro h0
    apply hdetT_ne
    rw [← hmap_T]
    change ((evalAtXAlgHom k n c).toRingHom.mapMatrix Msub).det = 0
    rw [← RingHom.map_det, h0, map_zero]
  have hdetK_ne : (sylvesterMatrix k (ParamRatFunc k n) P (embedOpT k n L)
      dP (opDeg k (ParamRatFunc k n) (embedOpT k n L))).det ≠ 0 := by
    rw [hL_deg, ← hmap_K]
    change ((evalAtXSubalgebra k n c).val.toRingHom.mapMatrix Msub).det ≠ 0
    rw [← RingHom.map_det]
    intro h0
    exact hdetSub_ne (Subtype.ext h0)
  exact (gcrd_eq_one_iff_sylvesterDet_ne_zero k (ParamRatFunc k n) hPne hLemb_ne).mpr hdetK_ne

/-- **Lemma `LM:gcrd` (Part 2)** (`main.tex:596-603`):
Over an infinite field `k` (e.g. `CharZero k`), if `P ∈ k(t)[x, 1/r]⟨∂_t⟩` (`r ≠ 0`) and
`L ∈ k(t)⟨∂_t⟩` are monic with `gcrd(P, L) = 1`, then there exists `a ∈ kⁿ` with `r(a) ≠ 0` and
`gcrd(P_{x=a}, L) = 1`. -/
theorem gcrd_lemma_two [Infinite k] {P : DiffOpK k n} {L : DiffOpT k} {r : ParamPoly k n}
    (hr : r ≠ 0) (hPmon : IsMonicOp k (ParamRatFunc k n) P) (_hLmon : IsMonicOp k (RatFunc k) L)
    (hPloc : IsLocOp k n r P)
    (hg : gcrd k (ParamRatFunc k n) P (embedOpT k n L) = 1) :
    ∃ a : Fin n → k, evalPolyAtX k n a r ≠ 0 ∧
      gcrd k (RatFunc k) (evalOpAtX k n a P) L = 1 := by
  have hPne : P ≠ 0 := isMonicOp_ne_zero k (ParamRatFunc k n) hPmon
  obtain ⟨M, N, hMN⟩ := (gcrd_eq_one_iff k (ParamRatFunc k n) (Or.inl hPne)).mp hg
  obtain ⟨rM, hrM, hMloc⟩ := exists_isLocOp k n M
  obtain ⟨rN, hrN, hNloc⟩ := exists_isLocOp k n N
  obtain ⟨a, ha⟩ := exists_evalPolyAtX_ne_zero k n (mul_ne_zero (mul_ne_zero hr hrM) hrN)
  simp only [map_mul] at ha
  have hra : evalPolyAtX k n a r ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul ha)
  have hrMa : evalPolyAtX k n a rM ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
  have hrNa : evalPolyAtX k n a rN ≠ 0 := right_ne_zero_of_mul ha
  have hPreg := isRegularAtX_of_isLocOp k n hra hPloc
  have hMreg := isRegularAtX_of_isLocOp k n hrMa hMloc
  have hNreg := isRegularAtX_of_isLocOp k n hrNa hNloc
  have hLreg := isRegularAtX_embedOpT k n a L
  have hPc_ne : evalOpAtX k n a P ≠ 0 :=
    isMonicOp_ne_zero k (RatFunc k) (evalOpAtX_isMonicOp k n a hPreg hPmon)
  refine ⟨a, hra, (gcrd_eq_one_iff k (RatFunc k) (Or.inl hPc_ne)).mpr
    ⟨evalOpAtX k n a M, evalOpAtX k n a N, ?_⟩⟩
  have heq : evalOpAtX k n a (M * P + N * embedOpT k n L) =
      evalOpAtX k n a M * evalOpAtX k n a P + evalOpAtX k n a N * L := by
    have h1 := isRegularAtX_mul k n a hMreg hPreg
    have h2 := isRegularAtX_mul k n a hNreg hLreg
    have hsum_reg : IsRegularAtX k n a (M * P + N * embedOpT k n L) := fun i ↦ by
      rw [OreExtension.coeff_add]
      exact (evalAtXSubalgebra k n a).add_mem (h1 i) (h2 i)
    rw [← evalOpAtX_mul k n a hMreg hPreg]
    conv_rhs => rw [← evalOpAtX_embedOpT k n a L]
    rw [← evalOpAtX_mul k n a hNreg hLreg]
    apply OreExtension.ext
    intro i
    rw [OreExtension.coeff_add, evalOpAtX_coeff k n a hsum_reg i,
      evalOpAtX_coeff k n a h1 i, evalOpAtX_coeff k n a h2 i, ← map_add]
    congr 1
    apply Subtype.ext
    exact OreExtension.coeff_add _ _ i
  have h1eq : evalOpAtX k n a 1 = 1 := by
    have h1 : (1 : DiffOpK k n) = embedOpT k n 1 := (map_one (embedOpT k n)).symm
    rw [h1, evalOpAtX_embedOpT]
  rw [← heq, hMN, h1eq]

/-- An irreducible operator in `k(t)⟨∂_t⟩` remains irreducible in `K⟨∂_t⟩` (`main.tex:620`). -/
theorem isIrreducibleOp_embedOpT [Infinite k] {P : DiffOpT k}
    (hP : IsIrreducibleOp k (RatFunc k) P) :
    IsIrreducibleOp k (ParamRatFunc k n) (embedOpT k n P) := by
  have hP' := (isIrreducibleOp_iff k (RatFunc k)).mp hP
  have hPne : P ≠ 0 := isIrreducibleOp_ne_zero k (RatFunc k) hP
  refine (isIrreducibleOp_iff k (ParamRatFunc k n)).mpr
    ⟨by rw [embedOpT_opDeg]; exact hP'.1, fun Q hQP ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  have hQne : Q ≠ 0 := by
    intro h0; rw [h0, opDeg_zero] at hnot; exact hnot.1 rfl
  let Q₁ := monicNormalize k (ParamRatFunc k n) Q
  have hQ₁mon : IsMonicOp k (ParamRatFunc k n) Q₁ := monicNormalize_isMonicOp k _ hQne
  have hQ₁deg : opDeg k (ParamRatFunc k n) Q₁ = opDeg k (ParamRatFunc k n) Q :=
    monicNormalize_opDeg k _ hQne
  have hP₁irr := (isIrreducibleOp_iff k (RatFunc k)).mp (isIrreducibleOp_monicNormalize k _ hP)
  have hP₁emb : embedOpT k n (monicNormalize k (RatFunc k) P) =
      monicNormalize k (ParamRatFunc k n) (embedOpT k n P) := by
    rw [monicNormalize_eq, monicNormalize_eq, map_mul, embedOpT_C, embedOpT_opLC, map_inv₀]
  have hQ₁P₁ : RightDivides k (ParamRatFunc k n) Q₁
      (embedOpT k n (monicNormalize k (RatFunc k) P)) := by
    rw [hP₁emb]
    exact rightDivides_trans k _ ((rightDivides_monicNormalize_iff k _ hQne _).mpr hQP)
      (rightDivides_monicNormalize k _ (embedOpT k n P))
  rcases (rightDivides_iff k _).mp hQ₁P₁ with ⟨Qtilde, hfact⟩
  obtain ⟨r, hr, hQ₁loc⟩ := exists_isLocOp k n Q₁
  have hP₁loc : IsLocOp k n r (embedOpT k n (monicNormalize k (RatFunc k) P)) := fun i ↦ by
    rw [embedOpT_coeff]
    exact ratFuncToParam_mem_locSubalgebra k n r _
  have hQtilde_loc : IsLocOp k n r Qtilde :=
    (same_coefficients_lemma k n hfact hQ₁mon hQ₁loc).mp hP₁loc
  obtain ⟨c, hc⟩ := exists_evalPolyAtX_ne_zero k n hr
  have hQ₁reg := isRegularAtX_of_isLocOp k n hc hQ₁loc
  have hQtreg := isRegularAtX_of_isLocOp k n hc hQtilde_loc
  have hev := congrArg (evalOpAtX k n c) hfact
  rw [evalOpAtX_embedOpT, evalOpAtX_mul k n c hQtreg hQ₁reg] at hev
  have hdvd : RightDivides k (RatFunc k) (evalOpAtX k n c Q₁)
      (monicNormalize k (RatFunc k) P) := (rightDivides_iff k _).mpr ⟨evalOpAtX k n c Qtilde, hev⟩
  have hdeg_eq : opDeg k (RatFunc k) (evalOpAtX k n c Q₁) = opDeg k (ParamRatFunc k n) Q := by
    rw [evalOpAtX_opDeg_of_isMonicOp k n c hQ₁reg hQ₁mon, hQ₁deg]
  rcases hP₁irr.2 _ hdvd with h0 | hfull
  · rw [hdeg_eq] at h0; exact hnot.1 h0
  · rw [hdeg_eq, monicNormalize_opDeg k _ hPne, ← embedOpT_opDeg k n P] at hfull
    exact hnot.2 hfull

/-- The maximal completely reducible right-hand factor commutes with `embedOpT` (`main.tex:621`). -/
theorem mcrRightFactor_embedOpT [Infinite k] {L : DiffOpT k} (hL : L ≠ 0) :
    mcrRightFactor k (ParamRatFunc k n) (embedOpT k n L) =
      embedOpT k n (mcrRightFactor k (RatFunc k) L) := by
  classical
  let H₁ := mcrRightFactor k (RatFunc k) L
  have hH₁ := (isMaxCompletelyReducibleRightFactor_iff k (RatFunc k)).mp
    (mcrRightFactor_spec k (RatFunc k) hL)
  have hLemb_ne : embedOpT k n L ≠ 0 := (embedOpT_eq_zero_iff k n L).not.mpr hL
  refine mcrRightFactor_eq_of_spec k (ParamRatFunc k n) hLemb_ne
    ((isMaxCompletelyReducibleRightFactor_iff k (ParamRatFunc k n)).mpr ⟨?_, ?_, ?_, ?_⟩)
  · exact (embedOpT_isMonicOp_iff k n H₁).mpr hH₁.1
  · rcases (isCompletelyReducible_iff k (RatFunc k)).mp hH₁.2.1 with ⟨_, S, hSirr, hH₁eq⟩
    have hSne : ∀ R ∈ S, R ≠ 0 := fun R hR ↦ isIrreducibleOp_ne_zero k (RatFunc k) (hSirr R hR)
    let S' : Finset (DiffOpK k n) := S.image (embedOpT k n)
    have hS'irr : ∀ R' ∈ S', IsIrreducibleOp k (ParamRatFunc k n) R' := by
      intro R' hR'
      obtain ⟨R, hRS, rfl⟩ := Finset.mem_image.mp hR'
      exact isIrreducibleOp_embedOpT k n (hSirr R hRS)
    have hS'ne : ∀ R' ∈ S', R' ≠ 0 := fun R' hR' ↦
      isIrreducibleOp_ne_zero k (ParamRatFunc k n) (hS'irr R' hR')
    have hH₁_eq_S : H₁ = lclmFinset k (RatFunc k) S := by
      change mcrRightFactor k (RatFunc k) L = lclmFinset k (RatFunc k) S
      rw [hH₁eq, (isMonicOp_iff k _).mp hH₁.1, OreExtension.C_one, one_mul]
    have hS'_dvd_H₁ : RightDivides k (ParamRatFunc k n) (lclmFinset k (ParamRatFunc k n) S')
        (embedOpT k n H₁) := by
      refine lclmFinset_rightDivides k (ParamRatFunc k n) hS'ne fun R' hR' ↦ ?_
      obtain ⟨R, hRS, rfl⟩ := Finset.mem_image.mp hR'
      rw [hH₁_eq_S]
      rcases (rightDivides_iff k _).mp (rightDivides_lclmFinset k (RatFunc k) hSne hRS) with ⟨A, hA⟩
      exact (rightDivides_iff k _).mpr ⟨embedOpT k n A, by rw [hA, map_mul]⟩
    have hH₁_emb_mon : IsMonicOp k (ParamRatFunc k n) (embedOpT k n H₁) :=
      (embedOpT_isMonicOp_iff k n H₁).mpr hH₁.1
    have hdeg_le : opDeg k (ParamRatFunc k n) (embedOpT k n H₁) ≤
        opDeg k (ParamRatFunc k n) (lclmFinset k (ParamRatFunc k n) S') := by
      obtain ⟨r, hr, hloc⟩ := exists_isLocOp k n (lclmFinset k (ParamRatFunc k n) S')
      have hMmon := lclmFinset_isMonicOp k (ParamRatFunc k n) hS'ne
      obtain ⟨c, hc⟩ := exists_evalPolyAtX_ne_zero k n hr
      have hMreg := isRegularAtX_of_isLocOp k n hc hloc
      have hS_dvd_Mc : ∀ R ∈ S,
          RightDivides k (RatFunc k) R (evalOpAtX k n c (lclmFinset k (ParamRatFunc k n) S')) := by
        intro R hR
        rcases (rightDivides_iff k _).mp (rightDivides_lclmFinset k (ParamRatFunc k n) hS'ne
          (Finset.mem_image_of_mem _ hR)) with ⟨A, hA⟩
        have hRmon := monicNormalize_isMonicOp k (RatFunc k) (hSne R hR)
        have hA' : lclmFinset k (ParamRatFunc k n) S' =
            (A * OreExtension.C (ratFuncToParam k n (opLC k (RatFunc k) R))) *
              embedOpT k n (monicNormalize k (RatFunc k) R) := by
          rw [mul_assoc, ← embedOpT_C, ← map_mul,
            C_opLC_mul_monicNormalize k (RatFunc k) (hSne R hR)]
          exact hA
        have hRmon_loc : IsLocOp k n r (embedOpT k n (monicNormalize k (RatFunc k) R)) :=
          fun i ↦ by rw [embedOpT_coeff]; exact ratFuncToParam_mem_locSubalgebra k n r _
        have hA'_loc := (same_coefficients_lemma k n hA'
          ((embedOpT_isMonicOp_iff k n _).mpr hRmon) hRmon_loc).mp hloc
        have hev := congrArg (evalOpAtX k n c) hA'
        rw [evalOpAtX_mul k n c (isRegularAtX_of_isLocOp k n hc hA'_loc)
          (isRegularAtX_embedOpT k n c _), evalOpAtX_embedOpT] at hev
        exact (rightDivides_monicNormalize_iff k (RatFunc k) (hSne R hR) _).mp
          ((rightDivides_iff k _).mpr ⟨_, hev⟩)
      have hH₁_dvd_Mc : RightDivides k (RatFunc k) H₁
          (evalOpAtX k n c (lclmFinset k (ParamRatFunc k n) S')) := by
        rw [hH₁_eq_S]
        exact lclmFinset_rightDivides k (RatFunc k) hSne hS_dvd_Mc
      have hMc_ne : evalOpAtX k n c (lclmFinset k (ParamRatFunc k n) S') ≠ 0 :=
        isMonicOp_ne_zero k (RatFunc k) (evalOpAtX_isMonicOp k n c hMreg hMmon)
      have hle := opDeg_le_of_rightDivides k (RatFunc k) hMc_ne hH₁_dvd_Mc
      rwa [evalOpAtX_opDeg_of_isMonicOp k n c hMreg hMmon, ← embedOpT_opDeg k n H₁] at hle
    have heq_lclm : lclmFinset k (ParamRatFunc k n) S' = embedOpT k n H₁ :=
      eq_of_isMonicOp_of_rightDivides_of_opDeg_le k (ParamRatFunc k n)
        (lclmFinset_isMonicOp k (ParamRatFunc k n) hS'ne) hH₁_emb_mon hS'_dvd_H₁ hdeg_le
    rw [← heq_lclm]
    exact isCompletelyReducible_of_monic_lclmFinset k (ParamRatFunc k n) hS'irr
  · rcases (rightDivides_iff k _).mp hH₁.2.2.1 with ⟨Q, hQ⟩
    exact (rightDivides_iff k _).mpr ⟨embedOpT k n Q, by conv_lhs => rw [hQ, map_mul]⟩
  · intro M hMirr hML
    have hMne := isIrreducibleOp_ne_zero k (ParamRatFunc k n) hMirr
    let M₁ := monicNormalize k (ParamRatFunc k n) M
    have hM₁mon : IsMonicOp k (ParamRatFunc k n) M₁ := monicNormalize_isMonicOp k _ hMne
    have hM₁irr := (isIrreducibleOp_iff k (ParamRatFunc k n)).mp
      (isIrreducibleOp_monicNormalize k _ hMirr)
    have hM₁L : RightDivides k (ParamRatFunc k n) M₁ (embedOpT k n L) :=
      (rightDivides_monicNormalize_iff k _ hMne _).mpr hML
    suffices hdvd : RightDivides k (ParamRatFunc k n) M₁ (embedOpT k n H₁) from
      (rightDivides_monicNormalize_iff k _ hMne _).mp hdvd
    by_contra hnot
    have hg1 : gcrd k (ParamRatFunc k n) M₁ (embedOpT k n H₁) = 1 := by
      have hG := (isGcrd_iff k _).mp
        (gcrd_spec k (ParamRatFunc k n) (P := M₁) (Q := embedOpT k n H₁)
          (Or.inl (isMonicOp_ne_zero k _ hM₁mon)))
      rcases hM₁irr.2 _ hG.2.1 with h0 | hfull
      · rw [uniDiffOp_eq_C_of_opDeg_eq_zero k _ h0]
        have hlc : (gcrd k (ParamRatFunc k n) M₁ (embedOpT k n H₁)).coeff 0 = 1 := by
          have := (isMonicOp_iff k _).mp hG.1; rw [opLC_eq, h0] at this; exact this
        rw [hlc, OreExtension.C_one]
      · have hMeq : M₁ = gcrd k (ParamRatFunc k n) M₁ (embedOpT k n H₁) :=
          (eq_of_isMonicOp_of_rightDivides_of_opDeg_le k _ hG.1 hM₁mon hG.2.1
            (le_of_eq hfull.symm)).symm
        rw [hMeq] at hnot
        exact (hnot hG.2.2.1).elim
    obtain ⟨r, hr, hM₁loc⟩ := exists_isLocOp k n M₁
    obtain ⟨a, hra, hga⟩ := gcrd_lemma_two k n hr hM₁mon hH₁.1 hM₁loc hg1
    rcases (rightDivides_iff k _).mp hM₁L with ⟨Q, hQ⟩
    have hL₁_eq : embedOpT k n (monicNormalize k (RatFunc k) L) =
        (OreExtension.C (ratFuncToParam k n (opLC k (RatFunc k) L)⁻¹) * Q) * M₁ := by
      rw [monicNormalize_eq, map_mul, embedOpT_C, hQ, mul_assoc]
    have hL₁_loc : IsLocOp k n r (embedOpT k n (monicNormalize k (RatFunc k) L)) := fun i ↦ by
      rw [embedOpT_coeff]; exact ratFuncToParam_mem_locSubalgebra k n r _
    have hQ'_loc := (same_coefficients_lemma k n hL₁_eq hM₁mon hM₁loc).mp hL₁_loc
    have hM₁reg := isRegularAtX_of_isLocOp k n hra hM₁loc
    have hev := congrArg (evalOpAtX k n a) hL₁_eq
    rw [evalOpAtX_embedOpT, evalOpAtX_mul k n a (isRegularAtX_of_isLocOp k n hra hQ'_loc) hM₁reg]
      at hev
    have hMa_L : RightDivides k (RatFunc k) (evalOpAtX k n a M₁) L := by
      rw [← C_opLC_mul_monicNormalize k (RatFunc k) hL, hev]
      exact rightDivides_trans k _ (rightDivides_mul_left k _ _ _) (rightDivides_mul_left k _ _ _)
    have hMa_deg : 1 ≤ opDeg k (RatFunc k) (evalOpAtX k n a M₁) := by
      rw [evalOpAtX_opDeg_of_isMonicOp k n a hM₁reg hM₁mon]
      exact hM₁irr.1
    obtain ⟨R, _, hRirr, hR_Ma⟩ := exists_irreducible_right_factor k (RatFunc k) hMa_deg
    have hR_H₁ : RightDivides k (RatFunc k) R H₁ :=
      hH₁.2.2.2 R hRirr (rightDivides_trans k _ hR_Ma hMa_L)
    have hR_gcrd : RightDivides k (RatFunc k) R (gcrd k (RatFunc k) (evalOpAtX k n a M₁) H₁) :=
      ((isGcrd_iff k _).mp
        (gcrd_spec k (RatFunc k) (P := evalOpAtX k n a M₁) (Q := H₁)
          (Or.inr (isMonicOp_ne_zero k _ hH₁.1)))).2.2.2 R hR_Ma hR_H₁
    rw [hga] at hR_gcrd
    have hle := opDeg_le_of_rightDivides k (RatFunc k) one_ne_zero hR_gcrd
    rw [opDeg_one] at hle
    have := ((isIrreducibleOp_iff k _).mp hRirr).1
    omega

/-- **Lemma `LM:mcrdecomposition`** (`main.tex:615-622`):
For any nonzero `L ∈ k(t)⟨∂_t⟩`, the m.c.r. decomposition of `L` over `k(t)` and the m.c.r.
decomposition of `L` over `K = k(t, x₁, …, xₙ)` coincide. -/
theorem mcr_decomposition_embedOpT [Infinite k] {L : DiffOpT k} {hs : List (DiffOpT k)} :
    IsMcrDecomposition k (RatFunc k) L hs ↔
      IsMcrDecomposition k (ParamRatFunc k n) (embedOpT k n L) (hs.map (embedOpT k n)) := by
  have hlist : ∀ (l : List (DiffOpT k)) (M : DiffOpT k),
      IsMcrList k (RatFunc k) l M →
        IsMcrList k (ParamRatFunc k n) (l.map (embedOpT k n)) (embedOpT k n M) := by
    intro l M hM
    induction hM with
    | nil => simp [IsMcrList.nil]
    | @snoc hs' Q H hQ hH1 hH ih =>
      rw [List.map_append, List.map_singleton, map_mul]
      have hH' := (isMaxCompletelyReducibleRightFactor_iff k (RatFunc k)).mp hH
      have hQHne : Q * H ≠ 0 :=
        uniDiffOp_mul_ne_zero k _ (isMonicOp_ne_zero k _ (isMcrList_monic k _ hQ))
          (isMonicOp_ne_zero k _ hH'.1)
      have hHeq : H = mcrRightFactor k (RatFunc k) (Q * H) :=
        (mcrRightFactor_eq_of_spec k (RatFunc k) hQHne hH).symm
      have hHemb : IsMaxCompletelyReducibleRightFactor k (ParamRatFunc k n)
          (embedOpT k n Q * embedOpT k n H) (embedOpT k n H) := by
        rw [← map_mul]
        conv_rhs => rw [hHeq]
        rw [← mcrRightFactor_embedOpT k n hQHne]
        exact mcrRightFactor_spec k (ParamRatFunc k n) ((embedOpT_eq_zero_iff k n _).not.mpr hQHne)
      exact IsMcrList.snoc ih (by rw [embedOpT_opDeg]; exact hH1) hHemb
  rw [isMcrDecomposition_iff, isMcrDecomposition_iff]
  constructor
  · rintro ⟨hL, hM⟩
    have hLemb : embedOpT k n L ≠ 0 := (embedOpT_eq_zero_iff k n L).not.mpr hL
    have hmon : embedOpT k n (monicNormalize k (RatFunc k) L) =
        monicNormalize k (ParamRatFunc k n) (embedOpT k n L) := by
      rw [monicNormalize_eq, monicNormalize_eq, map_mul, embedOpT_C, embedOpT_opLC, map_inv₀]
    exact ⟨hLemb, hmon ▸ hlist hs _ hM⟩
  · rintro ⟨hLemb, hM⟩
    have hL : L ≠ 0 := (embedOpT_eq_zero_iff k n L).not.mp hLemb
    obtain ⟨hs₀, hhs₀⟩ := exists_mcr_decomposition k (RatFunc k) hL
    have hM₀ : IsMcrDecomposition k (ParamRatFunc k n) (embedOpT k n L)
        (hs₀.map (embedOpT k n)) := by
      have hmon : embedOpT k n (monicNormalize k (RatFunc k) L) =
          monicNormalize k (ParamRatFunc k n) (embedOpT k n L) := by
        rw [monicNormalize_eq, monicNormalize_eq, map_mul, embedOpT_C, embedOpT_opLC, map_inv₀]
      exact (isMcrDecomposition_iff k _).mpr
        ⟨hLemb, hmon ▸ hlist hs₀ _ ((isMcrDecomposition_iff k _).mp hhs₀).2⟩
    have heq_map : hs.map (embedOpT k n) = hs₀.map (embedOpT k n) :=
      mcr_decomposition_unique k (ParamRatFunc k n) ((isMcrDecomposition_iff k _).mpr ⟨hLemb, hM⟩)
        hM₀
    have heq : hs = hs₀ := List.map_injective_iff.mpr (embedOpT_injective k n) heq_map
    rw [heq]
    exact (isMcrDecomposition_iff k _).mp hhs₀

/-- Complement lemma for completely reducible operators (`main.tex:628-645`):
if `Ltilde` is monic and completely reducible, and `T` is a right-hand factor of `Ltilde`, then
there exists a monic right-hand factor `L` of `Ltilde` with `gcrd(T, L) = 1` and
`lclm(T, L) = Ltilde`. -/
private lemma exists_cr_complement {Ltilde T : DiffOpT k}
    (hLmon : IsMonicOp k (RatFunc k) Ltilde) (hLcr : IsCompletelyReducible k (RatFunc k) Ltilde)
    (hTne : T ≠ 0) (hTL : RightDivides k (RatFunc k) T Ltilde) :
    ∃ L : DiffOpT k, IsMonicOp k (RatFunc k) L ∧ RightDivides k (RatFunc k) L Ltilde ∧
      gcrd k (RatFunc k) T L = 1 ∧ lclm k (RatFunc k) T L = Ltilde := by
  have hLne : Ltilde ≠ 0 := isMonicOp_ne_zero k _ hLmon
  suffices h : ∀ s : ℕ, ∀ T : DiffOpT k, T ≠ 0 → RightDivides k (RatFunc k) T Ltilde →
      opDeg k (RatFunc k) Ltilde - opDeg k (RatFunc k) T = s →
      ∃ L : DiffOpT k, IsMonicOp k (RatFunc k) L ∧ RightDivides k (RatFunc k) L Ltilde ∧
        gcrd k (RatFunc k) T L = 1 ∧ lclm k (RatFunc k) T L = Ltilde from
    h (opDeg k (RatFunc k) Ltilde - opDeg k (RatFunc k) T) T hTne hTL rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro T hTne hTL hs
    by_cases hs0 : s = 0
    · refine ⟨1, isMonicOp_one k _, rightDivides_one k _ Ltilde, gcrd_one_right k _ T, ?_⟩
      rw [lclm_one_right k _ hTne]
      have hTle := opDeg_le_of_rightDivides k _ hLne hTL
      exact eq_of_isMonicOp_of_rightDivides_of_opDeg_le k _ (monicNormalize_isMonicOp k _ hTne)
        hLmon ((rightDivides_monicNormalize_iff k _ hTne Ltilde).mpr hTL)
        (by rw [monicNormalize_opDeg k _ hTne]; omega)
    · rcases (isCompletelyReducible_iff k (RatFunc k)).mp hLcr with ⟨_, S, hSirr, hLeq⟩
      have hSne : ∀ R ∈ S, R ≠ 0 := fun R hR ↦ isIrreducibleOp_ne_zero k _ (hSirr R hR)
      have hL_eq_S : Ltilde = lclmFinset k (RatFunc k) S := by
        rw [hLeq, (isMonicOp_iff k _).mp hLmon, OreExtension.C_one, one_mul]
      have hex_irr : ∃ L₁ ∈ S, gcrd k (RatFunc k) T L₁ = 1 := by
        by_contra hall
        push Not at hall
        have hS_dvd_T : ∀ R ∈ S, RightDivides k (RatFunc k) R T := by
          intro R hR
          have hG := (isGcrd_iff k _).mp (gcrd_spec k (RatFunc k) (P := T) (Q := R) (Or.inl hTne))
          rcases ((isIrreducibleOp_iff k _).mp (hSirr R hR)).2 _ hG.2.2.1 with h0 | hfull
          · exfalso; apply hall R hR
            rw [uniDiffOp_eq_C_of_opDeg_eq_zero k _ h0]
            have hlc : (gcrd k (RatFunc k) T R).coeff 0 = 1 := by
              have := (isMonicOp_iff k _).mp hG.1; rw [opLC_eq, h0] at this; exact this
            rw [hlc, OreExtension.C_one]
          · have hReq : monicNormalize k (RatFunc k) R = gcrd k (RatFunc k) T R :=
              (eq_of_isMonicOp_of_rightDivides_of_opDeg_le k _ hG.1
                (monicNormalize_isMonicOp k _ (hSne R hR))
                (rightDivides_trans k _ hG.2.2.1 (rightDivides_monicNormalize k _ R))
                (by rw [monicNormalize_opDeg k _ (hSne R hR), hfull])).symm
            rw [← rightDivides_monicNormalize_iff k _ (hSne R hR) T, hReq]
            exact hG.2.1
        have hL_T : RightDivides k (RatFunc k) Ltilde T := by
          rw [hL_eq_S]; exact lclmFinset_rightDivides k _ hSne hS_dvd_T
        have hle1 := opDeg_le_of_rightDivides k _ hTne hL_T
        omega
      obtain ⟨L₁, hL₁S, hgTL₁⟩ := hex_irr
      have hL₁ne : L₁ ≠ 0 := hSne L₁ hL₁S
      have hL₁irr := (isIrreducibleOp_iff k _).mp (hSirr L₁ hL₁S)
      have hL₁L : RightDivides k (RatFunc k) L₁ Ltilde := by
        rw [hL_eq_S]; exact rightDivides_lclmFinset k _ hSne hL₁S
      let N := lclm k (RatFunc k) T L₁
      have hN := (isLclm_iff k _).mp (lclm_spec k (RatFunc k) hTne hL₁ne)
      have hNne : N ≠ 0 := isMonicOp_ne_zero k _ hN.1
      have hNL : RightDivides k (RatFunc k) N Ltilde := hN.2.2.2 Ltilde hTL hL₁L
      have hNdeg : opDeg k (RatFunc k) N = opDeg k (RatFunc k) T + opDeg k (RatFunc k) L₁ := by
        have := lclm_opDeg_add_gcrd_opDeg k (RatFunc k) hTne hL₁ne
        rw [hgTL₁, opDeg_one, add_zero] at this
        exact this
      have hs'lt : opDeg k (RatFunc k) Ltilde - opDeg k (RatFunc k) N < s := by
        have h1 := hL₁irr.1
        have h2 := opDeg_le_of_rightDivides k _ hLne hNL
        omega
      obtain ⟨L₂, hL₂mon, hL₂L, hgNL₂, hlclmNL₂⟩ := ih _ hs'lt N hNne hNL rfl
      have hL₂ne : L₂ ≠ 0 := isMonicOp_ne_zero k _ hL₂mon
      let L := lclm k (RatFunc k) L₁ L₂
      have hLspec := (isLclm_iff k _).mp (lclm_spec k (RatFunc k) hL₁ne hL₂ne)
      have hLne' : L ≠ 0 := isMonicOp_ne_zero k _ hLspec.1
      have hlclmTL : lclm k (RatFunc k) T L = Ltilde := by
        rw [← lclm_assoc k (RatFunc k) hTne hL₁ne hL₂ne]
        exact hlclmNL₂
      have hdeg_L : opDeg k (RatFunc k) L ≤ opDeg k (RatFunc k) L₁ + opDeg k (RatFunc k) L₂ := by
        have := lclm_opDeg_add_gcrd_opDeg k (RatFunc k) hL₁ne hL₂ne
        change opDeg k (RatFunc k) L + opDeg k (RatFunc k) (gcrd k (RatFunc k) L₁ L₂) =
          opDeg k (RatFunc k) L₁ + opDeg k (RatFunc k) L₂ at this
        omega
      have hdeg_TL : opDeg k (RatFunc k) (lclm k (RatFunc k) T L) =
          opDeg k (RatFunc k) T + opDeg k (RatFunc k) L₁ + opDeg k (RatFunc k) L₂ := by
        rw [hlclmTL, ← hlclmNL₂]
        have := lclm_opDeg_add_gcrd_opDeg k (RatFunc k) hNne hL₂ne
        rw [hgNL₂, opDeg_one, add_zero, hNdeg] at this
        exact this
      have hsum_TL := lclm_opDeg_add_gcrd_opDeg k (RatFunc k) hTne hLne'
      have hgTL_deg0 : opDeg k (RatFunc k) (gcrd k (RatFunc k) T L) = 0 := by omega
      have hgTL : gcrd k (RatFunc k) T L = 1 := by
        rw [uniDiffOp_eq_C_of_opDeg_eq_zero k _ hgTL_deg0]
        have hlc : (gcrd k (RatFunc k) T L).coeff 0 = 1 := by
          have := (isMonicOp_iff k _).mp
            ((isGcrd_iff k _).mp (gcrd_spec k (RatFunc k) (P := T) (Q := L) (Or.inl hTne))).1
          rw [opLC_eq, hgTL_deg0] at this
          exact this
        rw [hlc, OreExtension.C_one]
      exact ⟨L, hLspec.1, hLspec.2.2.2 Ltilde hL₁L hL₂L, hgTL, hlclmTL⟩

/-- **Lemma `LM:similarity`** (`main.tex:623-648`):
Assume `P ∈ K⟨∂_t⟩` is monic, `(x, t)`-separable, completely reducible, and in
`k(t)[x, 1/r]⟨∂_t⟩` with `r(c) ≠ 0`. Then `P_{x=c}` is similar to `P` (and equivalently `P` is
similar to `P_{x=c}`). -/
theorem similarity_lemma [Infinite k] {P : DiffOpK k n} {r : ParamPoly k n} {c : Fin n → k}
    (hPmon : IsMonicOp k (ParamRatFunc k n) P)
    (hPsep : IsSeparableOp k n P)
    (hPcr : IsCompletelyReducible k (ParamRatFunc k n) P)
    (hPloc : IsLocOp k n r P) (hrc : evalPolyAtX k n c r ≠ 0) :
    IsSimilar k (ParamRatFunc k n) (embedOpT k n (evalOpAtX k n c P)) P := by
  have hPne : P ≠ 0 := isMonicOp_ne_zero k _ hPmon
  obtain ⟨_, L₀, hL₀ne, hPL₀⟩ := hPsep
  let Ltilde := mcrRightFactor k (RatFunc k) L₀
  have hLt_spec := (isMaxCompletelyReducibleRightFactor_iff k (RatFunc k)).mp
    (mcrRightFactor_spec k (RatFunc k) hL₀ne)
  have hLt_mon : IsMonicOp k (RatFunc k) Ltilde := hLt_spec.1
  have hLt_cr : IsCompletelyReducible k (RatFunc k) Ltilde := hLt_spec.2.1
  have hLemb_ne : embedOpT k n L₀ ≠ 0 := (embedOpT_eq_zero_iff k n L₀).not.mpr hL₀ne
  have hP_Lt : RightDivides k (ParamRatFunc k n) P (embedOpT k n Ltilde) := by
    have hmcr_eq : embedOpT k n Ltilde = mcrRightFactor k (ParamRatFunc k n) (embedOpT k n L₀) :=
      (mcrRightFactor_embedOpT k n hL₀ne).symm
    rw [hmcr_eq]
    exact rightDivides_mcr_of_isCompletelyReducible k _
      (mcrRightFactor_spec k _ hLemb_ne) hPcr hPL₀
  rcases (rightDivides_iff k _).mp hP_Lt with ⟨Q, hQ⟩
  have hLt_loc : IsLocOp k n r (embedOpT k n Ltilde) := fun i ↦ by
    rw [embedOpT_coeff]; exact ratFuncToParam_mem_locSubalgebra k n r _
  have hQloc : IsLocOp k n r Q := (same_coefficients_lemma k n hQ hPmon hPloc).mp hLt_loc
  have hPreg := isRegularAtX_of_isLocOp k n hrc hPloc
  have hQreg := isRegularAtX_of_isLocOp k n hrc hQloc
  have hev := congrArg (evalOpAtX k n c) hQ
  rw [evalOpAtX_embedOpT, evalOpAtX_mul k n c hQreg hPreg] at hev
  have hPc_mon : IsMonicOp k (RatFunc k) (evalOpAtX k n c P) :=
    evalOpAtX_isMonicOp k n c hPreg hPmon
  have hPc_ne : evalOpAtX k n c P ≠ 0 := isMonicOp_ne_zero k _ hPc_mon
  have hPc_Lt : RightDivides k (RatFunc k) (evalOpAtX k n c P) Ltilde :=
    (rightDivides_iff k _).mpr ⟨evalOpAtX k n c Q, hev⟩
  obtain ⟨Lc, hLc_mon, hLc_Lt, hgPcLc, hlclmPcLc⟩ :=
    exists_cr_complement k hLt_mon hLt_cr hPc_ne hPc_Lt
  have hLc_ne : Lc ≠ 0 := isMonicOp_ne_zero k _ hLc_mon
  rcases (rightDivides_iff k _).mp hLc_Lt with ⟨M, hM⟩
  have hMmon : IsMonicOp k (RatFunc k) M := by
    rw [isMonicOp_iff]
    have hlc := congrArg (opLC k (RatFunc k)) hM
    rw [(isMonicOp_iff k _).mp hLt_mon, opLC_mul, (isMonicOp_iff k _).mp hLc_mon, mul_one] at hlc
    exact hlc.symm
  have hLc_emb_ne : embedOpT k n Lc ≠ 0 := (embedOpT_eq_zero_iff k n Lc).not.mpr hLc_ne
  have hM_emb_mon : IsMonicOp k (ParamRatFunc k n) (embedOpT k n M) :=
    (embedOpT_isMonicOp_iff k n M).mpr hMmon
  have hPc_emb_mon : IsMonicOp k (ParamRatFunc k n) (embedOpT k n (evalOpAtX k n c P)) :=
    (embedOpT_isMonicOp_iff k n _).mpr hPc_mon
  -- Show `M` is similar to `P_{x=c}` (over `K`) via `Lc`:
  have hgPcLc_K : gcrd k (ParamRatFunc k n) (embedOpT k n (evalOpAtX k n c P))
      (embedOpT k n Lc) = 1 := by
    obtain ⟨A, B, hAB⟩ := (gcrd_eq_one_iff k (RatFunc k) (Or.inl hPc_ne)).mp hgPcLc
    refine (gcrd_eq_one_iff k (ParamRatFunc k n) (Or.inl (isMonicOp_ne_zero k _ hPc_emb_mon))).mpr
      ⟨embedOpT k n A, embedOpT k n B, ?_⟩
    rw [← map_mul, ← map_mul, ← map_add, hAB, map_one]
  have hlclm_Pc_K : lclm k (ParamRatFunc k n) (embedOpT k n (evalOpAtX k n c P))
      (embedOpT k n Lc) = embedOpT k n Ltilde := by
    have hspec := (isLclm_iff k _).mp
      (lclm_spec k (ParamRatFunc k n) (isMonicOp_ne_zero k _ hPc_emb_mon) hLc_emb_ne)
    have hdvd : RightDivides k (ParamRatFunc k n)
        (lclm k (ParamRatFunc k n) (embedOpT k n (evalOpAtX k n c P)) (embedOpT k n Lc))
        (embedOpT k n Ltilde) :=
      hspec.2.2.2 _
        ((rightDivides_iff k _).mpr ⟨embedOpT k n (evalOpAtX k n c Q), by rw [← map_mul, ← hev]⟩)
        ((rightDivides_iff k _).mpr ⟨embedOpT k n M, by rw [← map_mul, ← hM]⟩)
    have hdeg_lclm : opDeg k (ParamRatFunc k n)
        (lclm k (ParamRatFunc k n) (embedOpT k n (evalOpAtX k n c P)) (embedOpT k n Lc)) =
        opDeg k (ParamRatFunc k n) (embedOpT k n Ltilde) := by
      have h1 := lclm_opDeg_add_gcrd_opDeg k (ParamRatFunc k n)
        (isMonicOp_ne_zero k _ hPc_emb_mon) hLc_emb_ne
      rw [hgPcLc_K, opDeg_one, add_zero, embedOpT_opDeg, embedOpT_opDeg] at h1
      have h2 := lclm_opDeg_add_gcrd_opDeg k (RatFunc k) hPc_ne hLc_ne
      rw [hgPcLc, opDeg_one, add_zero, hlclmPcLc] at h2
      rw [h1, ← h2, embedOpT_opDeg]
    exact eq_of_isMonicOp_of_rightDivides_of_opDeg_le k _ hspec.1
      ((embedOpT_isMonicOp_iff k n Ltilde).mpr hLt_mon) hdvd (le_of_eq hdeg_lclm.symm)
  have hsim_M_Pc : IsSimilar k (ParamRatFunc k n) (embedOpT k n M)
      (embedOpT k n (evalOpAtX k n c P)) :=
    (isSimilar_iff k _).mpr ⟨embedOpT k n Lc, (isSimilarBy_iff k _).mpr
      ⟨hLc_emb_ne, hgPcLc_K, (isTransformation_iff k _).mpr ⟨hM_emb_mon, 1, one_ne_zero, by
        rw [hlclm_Pc_K, OreExtension.C_one, one_mul, ← map_mul, ← hM]⟩⟩⟩
  -- Show `M` is similar to `P` via `Lc`, using `LM:gcrd` part 1:
  have hgPLc : gcrd k (ParamRatFunc k n) P (embedOpT k n Lc) = 1 :=
    gcrd_lemma_one k n hPmon hLc_mon hPloc hrc hgPcLc
  have hlclm_P_K : lclm k (ParamRatFunc k n) P (embedOpT k n Lc) = embedOpT k n Ltilde := by
    have hspec := (isLclm_iff k _).mp (lclm_spec k (ParamRatFunc k n) hPne hLc_emb_ne)
    have hdvd : RightDivides k (ParamRatFunc k n)
        (lclm k (ParamRatFunc k n) P (embedOpT k n Lc)) (embedOpT k n Ltilde) :=
      hspec.2.2.2 _ ((rightDivides_iff k _).mpr ⟨Q, hQ⟩)
        ((rightDivides_iff k _).mpr ⟨embedOpT k n M, by rw [← map_mul, ← hM]⟩)
    have hdeg_lclm : opDeg k (ParamRatFunc k n) (lclm k (ParamRatFunc k n) P (embedOpT k n Lc)) =
        opDeg k (ParamRatFunc k n) (embedOpT k n Ltilde) := by
      have h1 := lclm_opDeg_add_gcrd_opDeg k (ParamRatFunc k n) hPne hLc_emb_ne
      rw [hgPLc, opDeg_one, add_zero, embedOpT_opDeg] at h1
      have h2 := lclm_opDeg_add_gcrd_opDeg k (RatFunc k) hPc_ne hLc_ne
      rw [hgPcLc, opDeg_one, add_zero, hlclmPcLc,
        evalOpAtX_opDeg_of_isMonicOp k n c hPreg hPmon] at h2
      rw [h1, ← h2, embedOpT_opDeg]
    exact eq_of_isMonicOp_of_rightDivides_of_opDeg_le k _ hspec.1
      ((embedOpT_isMonicOp_iff k n Ltilde).mpr hLt_mon) hdvd (le_of_eq hdeg_lclm.symm)
  have hsim_M_P : IsSimilar k (ParamRatFunc k n) (embedOpT k n M) P :=
    (isSimilar_iff k _).mpr ⟨embedOpT k n Lc, (isSimilarBy_iff k _).mpr
      ⟨hLc_emb_ne, hgPLc, (isTransformation_iff k _).mpr ⟨hM_emb_mon, 1, one_ne_zero, by
        rw [hlclm_P_K, OreExtension.C_one, one_mul, ← map_mul, ← hM]⟩⟩⟩
  exact isSimilar_trans k (ParamRatFunc k n) hPc_emb_mon hM_emb_mon hPmon
    (isSimilar_symm k (ParamRatFunc k n) hM_emb_mon hPc_emb_mon hsim_M_Pc) hsim_M_P

end ConcreteOperators

end Papers.arxiv_2101_06576
