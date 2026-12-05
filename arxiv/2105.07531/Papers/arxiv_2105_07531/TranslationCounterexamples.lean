module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Part, Neil Thapen, Iddo Tzameret,
   "First-Order Reasoning and Efficient Semi-Algebraic Proofs", arXiv:2105.07531,
   https://arxiv.org/abs/2105.07531, DOI: https://doi.org/10.1016/j.apal.2024.103496. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2105_07531.FirstOrderDeduction
public import Papers.arxiv_2105_07531.SequentTranslation

import Mathlib.Algebra.Field.ZMod

/-!
# Sharpness Counterexamples for First-Order Propositional Translation (§6.2 of `arXiv:2105.07531`)

This module proves three sharpness counterexamples for Theorems `thm:transLKR` and `thm:transTPC`
(`BA-SoS-full-version.tex:2189-2204`, `2607-2620`):
1. `not_transTPC_int_noRingQ`: over `R = ℤ` (a commutative integral domain that is not a field),
   even **without** ring quantifiers, `TPCNoRingQProvable ℤ` refutes `(2 = X(0)) ∧ (X(0) = 0)`,
   whereas `transFormula α φ = {2 - X 0, X 0}` is not refutable in `PCRad ℤ` in any degree `d`.
2. `not_transLKR_zmod2_forallRing` and `not_transTPC_zmod2_forallRing`: over the finite field
   `R = ZMod 2`, `LKR (ZMod 2)` derives `[∀ y, y * y = y] ⟶ [X(0) * X(0) = X(0)]` and
   `TPCProvable (ZMod 2)` refutes `(∀ y, y * y = y) ∧ (X(0) * X(0) = X(0) + 1)`, whereas the
   universal ring quantifier translates to `{0}` so neither translation holds in `PCRad (ZMod 2)`.

All results are proved under standard Lean axioms.

## Main results

* `Papers.arxiv_2105_07531.not_transTPC_int_noRingQ`: non-field counterexample over `ℤ`.
* `Papers.arxiv_2105_07531.not_transLKR_zmod2_forallRing`: finite-field sequent counterexample
  over `ZMod 2`.
* `Papers.arxiv_2105_07531.not_transTPC_zmod2_forallRing`: finite-field `TPC` counterexample over
  `ZMod 2`.
-/

public section

namespace Papers.arxiv_2105_07531

open MvPolynomial

private theorem eval_eq_zero_of_pcradProof {σ R S : Type*} [CommRing R] [CommRing S]
    (ev : MvPolynomial σ R →+* S) (hred : ∀ u : S, u * u = 0 → u = 0)
    {P : Set (MvPolynomial σ R)} (hP : ∀ p ∈ P, ev p = 0)
    {ls : List (MvPolynomial σ R)} (hls : PCRadProof P ls) :
    ∀ r ∈ ls, ev r = 0 := by
  induction hls with
  | nil => simp
  | zero _ ih => exact List.forall_mem_cons.mpr ⟨map_zero ev, ih⟩
  | @ax _ p _ hp ih => exact List.forall_mem_cons.mpr ⟨hP p hp, ih⟩
  | add a b _ hp₁ hp₂ ih =>
    refine List.forall_mem_cons.mpr ⟨?_, ih⟩
    simp [map_add, map_mul, ih _ hp₁, ih _ hp₂]
  | mulVar v _ hp₁ ih =>
    refine List.forall_mem_cons.mpr ⟨?_, ih⟩
    simp [map_mul, ih _ hp₁]
  | @rad _ p _ hp2 ih =>
    refine List.forall_mem_cons.mpr ⟨?_, ih⟩
    have hsq : ev p * ev p = 0 := by rw [← sq, ← map_pow]; exact ih _ hp2
    exact hred (ev p) hsq

private theorem zmod2_eq_zero_of_mul_self (u : ZMod 2) (hu : u * u = 0) : u = 0 := by
  revert u hu; decide

private theorem zmod2_mul_self (a : ZMod 2) : a * a = a := by
  revert a; decide

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

/-- **Counterexample to Non-Field Translation (`R = ℤ`, Zero Ring Quantifiers)**:
there exists a closed, ring-quantifier-free formula `φ ∈ Φ_=^ℤ` (`(2 = X(0)) ∧ (X(0) = 0)`) such
that `TPCNoRingQProvable ℤ φ.not`, yet `transFormula α φ = {2 - X 0, X 0}` is **not** refutable in
`PCRad ℤ` in **any** degree `d`. -/
theorem not_transTPC_int_noRingQ :
    ∃ φ : Formula ℤ, φ.IsLC ∧ φ.IsIndPC ∧ φ.NoRingQuantifiers ∧
      TPCNoRingQProvable ℤ φ.not ∧
      ∀ (α : Assignment ℤ) (d : ℕ), ¬ PCRadRefutable (transFormula α φ) d := by
  let e₁ : Formula ℤ := .eqRing (.const 2) (.oracle .zero)
  let e₂ : Formula ℤ := .eqRing (.oracle .zero) (.zero ℤ)
  let φ : Formula ℤ := e₁.and e₂
  have hLC₁ : e₁.IsLC := ⟨RingTerm.const_isLC 2, IndTerm.zero_isLC⟩
  have hLC₂ : e₂.IsLC := ⟨IndTerm.zero_isLC, RingTerm.zero_isLC ℤ⟩
  have hLC : φ.IsLC := ⟨hLC₁, hLC₂⟩
  have hInd : φ.IsIndPC := .and (.eqRing _ _) (.eqRing _ _)
  have hNRQ : φ.NoRingQuantifiers := ⟨trivial, trivial⟩
  refine ⟨φ, hLC, hInd, hNRQ, ?_, ?_⟩
  · have hAx_lc : ∀ χ : Formula ℤ, TPCAxiomNoRingQ ℤ χ → χ.IsLC := fun _ h ↦ h.isLC
    have hΓ : ∀ ψ ∈ [φ], ψ.IsLC := List.forall_mem_singleton.mpr hLC
    have hctx_φ : TPCCtx ℤ [φ] φ := CtxNoRingQ.hyp hΓ List.mem_cons_self
    have hc₁ := CtxNoRingQ.and_left hAx_lc hctx_φ
    have hc₂ := CtxNoRingQ.and_right hAx_lc hctx_φ
    have hc20 : TPCCtx ℤ [φ] (.eqRing (.const 2) (.zero ℤ)) := tpc_eqRing_trans hc₁ hc₂
    have h20_lc : (Formula.eqRing (.const (2 : ℤ)) (.zero ℤ)).IsLC :=
      ⟨RingTerm.const_isLC 2, RingTerm.zero_isLC ℤ⟩
    have hc_not20 : TPCCtx ℤ [φ] (Formula.not (.eqRing (.const (2 : ℤ)) (.zero ℤ))) :=
      tpcCtx_of_pureIndex_valid hΓ h20_lc rfl rfl fun _ _ ↦ by
        simp [satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqRing,
          satisfiesAlgAt_not, evalAlgRingAt_app, RingTerm.const_eq_app, RingTerm.zero_eq_const]
    have hc_bot : TPCCtx ℤ [φ] φ.not :=
      CtxNoRingQ.mp hAx_lc
        (CtxNoRingQ.mp hAx_lc (CtxNoRingQ.ofFOL hAx_lc hΓ (.absurd_imp h20_lc hLC)) hc20)
        hc_not20
    have himp_not : FOLProvableNoRingQ (TPCAxiomNoRingQ ℤ) (φ.imp φ.not) :=
      CtxNoRingQ.toFOL (CtxNoRingQ.imp_intro hc_bot)
    exact .mp (.or_elim (.lem (φ := φ.not) hLC) himp_not) (.lem (φ := φ) hLC)
  · intro α d ⟨ls, hls, h1_mem, _⟩
    let ev : MvPolynomial ℕ ℤ →+* ZMod 2 :=
      MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 2)) (fun _ ↦ 0)
    have hall0 := eval_eq_zero_of_pcradProof ev zmod2_eq_zero_of_mul_self (fun p hp ↦ by
      have hnp : ¬ φ.isPureIndex = true := by
        simp [φ, e₁, e₂, Formula.isPureIndex_eqRing, Formula.isPureIndex_and,
          RingTerm.isPureIndex_oracle]
      rw [transFormula_and_of_not_isPureIndex α hnp] at hp
      rcases hp with hp₁ | hp₂
      · have hnp₁ : ¬ e₁.isPureIndex = true := by
          simp [e₁, Formula.isPureIndex_eqRing, RingTerm.isPureIndex_oracle]
        rw [transFormula_eqRing_of_not_isPureIndex α hnp₁, Set.mem_singleton_iff] at hp₁
        rw [hp₁]
        change ev (C (2 : ℤ) - X 0) = 0
        simp only [ev, map_sub, eval₂Hom_C, eval₂Hom_X', sub_zero]
        rfl
      · have hnp₂ : ¬ e₂.isPureIndex = true := by
          simp [e₂, Formula.isPureIndex_eqRing, RingTerm.isPureIndex_oracle]
        rw [transFormula_eqRing_of_not_isPureIndex α hnp₂, Set.mem_singleton_iff] at hp₂
        rw [hp₂]
        change ev (X 0 - C (0 : ℤ)) = 0
        simp [ev]) hls
    have h1_ev := hall0 1 h1_mem
    rw [map_one] at h1_ev
    exact one_ne_zero h1_ev

/-- Explicit 4-element field $\mathbb{F}_4 = \mathbb{F}_2[\omega]/(\omega^2 + \omega + 1)$. -/
@[ext]
private structure F4Carrier where
  c0 : ZMod 2
  c1 : ZMod 2
  deriving DecidableEq

private def f4Add (x y : F4Carrier) : F4Carrier := ⟨x.c0 + y.c0, x.c1 + y.c1⟩
private def f4Zero : F4Carrier := ⟨0, 0⟩
private def f4One : F4Carrier := ⟨1, 0⟩
private def f4Neg (x : F4Carrier) : F4Carrier := ⟨-x.c0, -x.c1⟩
private def f4Sub (x y : F4Carrier) : F4Carrier := f4Add x (f4Neg y)
private def f4Mul (x y : F4Carrier) : F4Carrier :=
  ⟨x.c0 * y.c0 + x.c1 * y.c1, x.c0 * y.c1 + x.c1 * y.c0 + x.c1 * y.c1⟩

private local instance instZeroF4 : Zero F4Carrier := ⟨f4Zero⟩
private local instance instOneF4 : One F4Carrier := ⟨f4One⟩
private local instance instAddF4 : Add F4Carrier := ⟨f4Add⟩
private local instance instNegF4 : Neg F4Carrier := ⟨f4Neg⟩
private local instance instSubF4 : Sub F4Carrier := ⟨f4Sub⟩
private local instance instMulF4 : Mul F4Carrier := ⟨f4Mul⟩

@[simp] private theorem f4_zero_c0 : (0 : F4Carrier).c0 = 0 := rfl
@[simp] private theorem f4_zero_c1 : (0 : F4Carrier).c1 = 0 := rfl
@[simp] private theorem f4_one_c0 : (1 : F4Carrier).c0 = 1 := rfl
@[simp] private theorem f4_one_c1 : (1 : F4Carrier).c1 = 0 := rfl
@[simp] private theorem f4_add_c0 (x y : F4Carrier) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] private theorem f4_add_c1 (x y : F4Carrier) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] private theorem f4_neg_c0 (x : F4Carrier) : (-x).c0 = -x.c0 := rfl
@[simp] private theorem f4_neg_c1 (x : F4Carrier) : (-x).c1 = -x.c1 := rfl
@[simp] private theorem f4_sub_c0 (x y : F4Carrier) : (x - y).c0 = x.c0 + -y.c0 := rfl
@[simp] private theorem f4_sub_c1 (x y : F4Carrier) : (x - y).c1 = x.c1 + -y.c1 := rfl
@[simp] private theorem f4_mul_c0 (x y : F4Carrier) :
    (x * y).c0 = x.c0 * y.c0 + x.c1 * y.c1 := rfl
@[simp] private theorem f4_mul_c1 (x y : F4Carrier) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 + x.c1 * y.c1 := rfl

private local instance instCommRingF4 : CommRing F4Carrier where
  add_assoc _ _ _ := by ext <;> simp <;> ring
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  sub_eq_add_neg _ _ := rfl
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp [zmod2_add_self]
  add_comm _ _ := by ext <;> simp <;> ring
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring

private theorem f4_mul_self_eq_zero (u : F4Carrier) (hu : u * u = 0) : u = 0 := by
  rcases u with ⟨a, b⟩
  have h0 : a * a + b * b = 0 := congrArg F4Carrier.c0 hu
  have h1 : a * b + b * a + b * b = 0 := congrArg F4Carrier.c1 hu
  have hb : b = 0 := by revert a b h0 h1; decide
  have ha : a = 0 := by subst hb; revert a h0; decide
  subst ha hb; rfl

private def zmod2ToF4 : ZMod 2 →+* F4Carrier where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

private def f4Omega : F4Carrier := ⟨0, 1⟩

private theorem f4Omega_sq_sub_ne_zero : f4Omega * f4Omega - f4Omega ≠ 0 := by
  intro h
  have hc0 : (1 : ZMod 2) = 0 := by simpa [f4Omega] using congrArg F4Carrier.c0 h
  exact one_ne_zero hc0

private theorem f4Omega_trinomial_eq_zero :
    f4Omega * f4Omega - (f4Omega + zmod2ToF4 1) = 0 := by
  decide

private theorem f4_one_ne_zero : (1 : F4Carrier) ≠ 0 := by
  intro h
  have hc0 : (1 : ZMod 2) = 0 := congrArg F4Carrier.c0 h
  exact one_ne_zero hc0

/-- **Counterexample to Finite-Field Sequent Translation (`R = ZMod 2`, Ring $\forall$)**:
over $\mathbb{F}_2$, `LKR (ZMod 2)` derives `[∀ y, y * y = y] ⟶ [X(0) * X(0) = X(0)]`, yet
$\langle \forall y,\, y \cdot y = y \rangle_\alpha = \{0\}$ cannot derive $x_0^2 - x_0$ in
`PCRad (ZMod 2)` in any degree `d`. -/
theorem not_transLKR_zmod2_forallRing :
    ∃ (Γ Δ : List (Formula (ZMod 2))),
      (∀ φ ∈ Γ, φ.IsLC ∧ φ.IsIndPC) ∧ (∀ ψ ∈ Δ, ψ.IsLC ∧ ψ.IsIndPC) ∧
      LKRDerivable (ZMod 2) Γ Δ ∧
      ∀ (α : Assignment (ZMod 2)) (d : ℕ),
        ¬ ∀ q ∈ transSuccedent α Δ, PCRadDerivable (transAntecedent α Γ) q d := by
  let body : Formula (ZMod 2) := .eqRing (.mul (.bvar 0) (.bvar 0)) (.bvar 0)
  let φ_all : Formula (ZMod 2) := .forallRing 0 body
  let ψ_inst : Formula (ZMod 2) := .eqRing (.mul (.oracle .zero) (.oracle .zero)) (.oracle .zero)
  have hb_lc : body.IsLCAt 0 1 := ⟨⟨Nat.zero_lt_one, Nat.zero_lt_one⟩, Nat.zero_lt_one⟩
  have hψ_lc : ψ_inst.IsLC := ⟨⟨IndTerm.zero_isLC, IndTerm.zero_isLC⟩, IndTerm.zero_isLC⟩
  refine ⟨[φ_all], [ψ_inst],
    List.forall_mem_singleton.mpr ⟨hb_lc, .forallRing 0 (.eqRing _ _)⟩,
    List.forall_mem_singleton.mpr ⟨hψ_lc, .eqRing _ _⟩,
    ⟨1, 1, .forallRing_left 0 trivial (t := .oracle .zero) IndTerm.zero_isLC hb_lc (.id hψ_lc)⟩,
    ?_⟩
  intro α d hall
  have hnp_ψ : ¬ ψ_inst.isPureIndex = true := by
    simp [ψ_inst, Formula.isPureIndex_eqRing, RingTerm.isPureIndex_oracle,
      RingTerm.isPureIndex_mul]
  have hq_mem : X 0 * X 0 - X 0 ∈ transSuccedent α [ψ_inst] := by
    rw [transSuccedent_singleton, transFormula_eqRing_of_not_isPureIndex α hnp_ψ]
    exact Set.mem_singleton _
  obtain ⟨ls, hls, hm, _⟩ := hall _ hq_mem
  have hante_zero : ∀ p ∈ transAntecedent α [φ_all], p = 0 := by
    intro p hp
    rw [transAntecedent_singleton, transFormula_forallRing α 0 (y' := 0) (by simp [body,
      Formula.freeRingVars_eqRing, RingTerm.freeRingVars_bvar,
      RingTerm.freeRingVars_mul])] at hp
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hp
    have hnp_b : ¬ (body.openRing 0 (.fvar 0)).isPureIndex = true := by
      simp [body, Formula.openRing_eqRing, RingTerm.openRing_bvar, RingTerm.openRing_mul,
        Formula.isPureIndex_eqRing, RingTerm.isPureIndex_fvar, RingTerm.isPureIndex_mul]
    rw [Formula.openRing_eqRing, transFormula_eqRing_of_not_isPureIndex _ hnp_b,
      Set.mem_singleton_iff] at ha
    rw [ha]
    change C ((α.updateRing 0 a).ring 0) * C ((α.updateRing 0 a).ring 0) -
        C ((α.updateRing 0 a).ring 0) = 0
    simp [Assignment.updateRing_eq_mk, ← map_mul, zmod2_mul_self a]
  let ev : MvPolynomial ℕ (ZMod 2) →+* F4Carrier :=
    MvPolynomial.eval₂Hom zmod2ToF4 (fun _ ↦ f4Omega)
  have hall0 := eval_eq_zero_of_pcradProof ev f4_mul_self_eq_zero
    (fun p hp ↦ by rw [hante_zero p hp, map_zero]) hls
  have hev_q := hall0 _ hm
  simp only [ev, map_sub, map_mul, eval₂Hom_X'] at hev_q
  exact f4Omega_sq_sub_ne_zero hev_q

/-- **Counterexample to Finite-Field `TPC` Translation (`R = ZMod 2`, Ring $\forall$)**:
there exists a closed sentence `φ ∈ Φ_=^{ZMod 2}` (`(∀ y, y * y = y) ∧ (X(0) * X(0) = X(0) + 1)`)
such that `TPCProvable (ZMod 2) φ.not`, yet `transFormula α φ` is **not** refutable in
`PCRad (ZMod 2)` in any degree `d`. -/
theorem not_transTPC_zmod2_forallRing :
    ∃ φ : Formula (ZMod 2), φ.IsLC ∧ φ.IsIndPC ∧
      TPCProvable (ZMod 2) φ.not ∧
      ∀ (α : Assignment (ZMod 2)) (d : ℕ), ¬ PCRadRefutable (transFormula α φ) d := by
  let body : Formula (ZMod 2) := .eqRing (.mul (.bvar 0) (.bvar 0)) (.bvar 0)
  let φ₁ : Formula (ZMod 2) := .forallRing 0 body
  let x₀ : RingTerm (ZMod 2) := .oracle .zero
  let φ₂ : Formula (ZMod 2) := .eqRing (.mul x₀ x₀) (.add x₀ (.one (ZMod 2)))
  let φ : Formula (ZMod 2) := φ₁.and φ₂
  have hx₀ : x₀.IsLC := IndTerm.zero_isLC
  have hneg_lc : (RingTerm.neg x₀).IsLC := hx₀
  have hmul_lc : (RingTerm.mul x₀ x₀).IsLC := ⟨hx₀, hx₀⟩
  have h1_lc : (RingTerm.one (ZMod 2)).IsLC := RingTerm.one_isLC (ZMod 2)
  have h0_lc : (RingTerm.zero (ZMod 2)).IsLC := RingTerm.zero_isLC (ZMod 2)
  have hadd_lc : (RingTerm.add x₀ (.one (ZMod 2))).IsLC := ⟨hx₀, h1_lc⟩
  have hb_lc : body.IsLCAt 0 1 := ⟨⟨Nat.zero_lt_one, Nat.zero_lt_one⟩, Nat.zero_lt_one⟩
  have hφ₁_lc : φ₁.IsLC := hb_lc
  have hφ₂_lc : φ₂.IsLC := ⟨hmul_lc, hadd_lc⟩
  have hφ_lc : φ.IsLC := ⟨hφ₁_lc, hφ₂_lc⟩
  have hφ_ind : φ.IsIndPC := .and (.forallRing 0 (.eqRing _ _)) (.eqRing _ _)
  refine ⟨φ, hφ_lc, hφ_ind, ?_, ?_⟩
  · have hAx_lc : ∀ χ : Formula (ZMod 2), TPCAxiom (ZMod 2) χ → χ.IsLC := fun _ h ↦ h.isLC
    have hΓ : ∀ ψ ∈ [φ], ψ.IsLC := List.forall_mem_singleton.mpr hφ_lc
    have hctx : CtxProvable (TPCAxiom (ZMod 2)) [φ] φ :=
      CtxProvable.hyp hΓ List.mem_cons_self
    have hc₁ := CtxProvable.and_left hAx_lc hctx
    have hc₂ := CtxProvable.and_right hAx_lc hctx
    have hc_inst : CtxProvable (TPCAxiom (ZMod 2)) [φ] (.eqRing (.mul x₀ x₀) x₀) :=
      CtxProvable.mp hAx_lc (CtxProvable.ofFOL hAx_lc hΓ (.forallRing_elim 0 hx₀ hb_lc)) hc₁
    have hc_sym := CtxProvable.mp hAx_lc
      (CtxProvable.ofFOL hAx_lc hΓ (.eqRing_symm hmul_lc hx₀)) hc_inst
    have hc_eq : CtxProvable (TPCAxiom (ZMod 2)) [φ] (.eqRing x₀ (.add x₀ (.one (ZMod 2)))) :=
      CtxProvable.mp hAx_lc (CtxProvable.ofFOL hAx_lc hΓ (.eqRing_trans hx₀ hmul_lc hadd_lc))
        (CtxProvable.and_intro hAx_lc hc_sym hc₂)
    have hc_neg_refl : CtxProvable (TPCAxiom (ZMod 2)) [φ] (.eqRing (.neg x₀) (.neg x₀)) :=
      CtxProvable.ofFOL hAx_lc hΓ (.eqRing_refl hneg_lc)
    have hc_add := CtxProvable.mp hAx_lc
      (CtxProvable.ofFOL hAx_lc hΓ (.congr_add hx₀ hadd_lc hneg_lc hneg_lc))
      (CtxProvable.and_intro hAx_lc hc_eq hc_neg_refl)
    have hc_xneg : CtxProvable (TPCAxiom (ZMod 2)) [φ]
        (.eqRing (.add x₀ (.neg x₀)) (.zero (ZMod 2))) :=
      CtxProvable.ofFOL hAx_lc hΓ (.ax (.basic (.add_neg hx₀)))
    have hc_0_lhs : CtxProvable (TPCAxiom (ZMod 2)) [φ]
        (.eqRing (.zero (ZMod 2)) (.add x₀ (.neg x₀))) :=
      CtxProvable.mp hAx_lc
        (CtxProvable.ofFOL hAx_lc hΓ
          (.eqRing_symm (show (x₀.add x₀.neg).IsLC from ⟨hx₀, hneg_lc⟩) h0_lc))
        hc_xneg
    have hc_c1 : CtxProvable (TPCAxiom (ZMod 2)) [φ]
        (.eqRing (.add (.add x₀ (.one (ZMod 2))) (.neg x₀))
          (.add (.add (.one (ZMod 2)) x₀) (.neg x₀))) :=
      CtxProvable.mp hAx_lc
        (CtxProvable.ofFOL hAx_lc hΓ
          (.congr_add hadd_lc (show ((RingTerm.one (ZMod 2)).add x₀).IsLC from ⟨h1_lc, hx₀⟩)
            hneg_lc hneg_lc))
        (CtxProvable.and_intro hAx_lc
          (CtxProvable.ofFOL hAx_lc hΓ (.ax (.basic (.add_comm hx₀ h1_lc)))) hc_neg_refl)
    have hc_c2 : CtxProvable (TPCAxiom (ZMod 2)) [φ]
        (.eqRing (.add (.add (.one (ZMod 2)) x₀) (.neg x₀))
          (.add (.one (ZMod 2)) (.add x₀ (.neg x₀)))) :=
      CtxProvable.ofFOL hAx_lc hΓ (.ax (.basic (.add_assoc h1_lc hx₀ hneg_lc)))
    have hc_c3 : CtxProvable (TPCAxiom (ZMod 2)) [φ]
        (.eqRing (.add (.one (ZMod 2)) (.add x₀ (.neg x₀)))
          (.add (.one (ZMod 2)) (.zero (ZMod 2)))) :=
      CtxProvable.mp hAx_lc
        (CtxProvable.ofFOL hAx_lc hΓ
          (.congr_add h1_lc h1_lc (show (x₀.add x₀.neg).IsLC from ⟨hx₀, hneg_lc⟩) h0_lc))
        (CtxProvable.and_intro hAx_lc
          (CtxProvable.ofFOL hAx_lc hΓ (.eqRing_refl h1_lc)) hc_xneg)
    have hc_c4 : CtxProvable (TPCAxiom (ZMod 2)) [φ]
        (.eqRing (.add (.one (ZMod 2)) (.zero (ZMod 2))) (.one (ZMod 2))) :=
      CtxProvable.ofFOL hAx_lc hΓ (.ax (.basic (.add_zero h1_lc)))
    have htr := fun {a b c : RingTerm (ZMod 2)}
        (h₁ : CtxProvable (TPCAxiom (ZMod 2)) [φ] (.eqRing a b))
        (h₂ : CtxProvable (TPCAxiom (ZMod 2)) [φ] (.eqRing b c)) ↦
      CtxProvable.mp hAx_lc
        (CtxProvable.ofFOL hAx_lc hΓ (.eqRing_trans h₁.2.1.1 h₁.2.1.2 h₂.2.1.2))
        (CtxProvable.and_intro hAx_lc h₁ h₂)
    have hc_01 : CtxProvable (TPCAxiom (ZMod 2)) [φ]
        (.eqRing (.zero (ZMod 2)) (.one (ZMod 2))) :=
      htr (htr hc_0_lhs hc_add) (htr hc_c1 (htr hc_c2 (htr hc_c3 hc_c4)))
    have h01_bg : TrueInBackground
        (Formula.not (.eqRing (.zero (ZMod 2)) (.one (ZMod 2)))) :=
      ⟨⟨h0_lc, h1_lc⟩, rfl, rfl, rfl, fun _ _ ↦ by
        simp [satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqRing,
          satisfiesAlgAt_not, evalAlgRingAt_app, RingTerm.zero_eq_const,
          RingTerm.one_eq_const, RingTerm.const_eq_app]⟩
    have hc_not01 : CtxProvable (TPCAxiom (ZMod 2)) [φ]
        (Formula.not (.eqRing (.zero (ZMod 2)) (.one (ZMod 2)))) :=
      CtxProvable.ofFOL hAx_lc hΓ (.ax (.basic (.background h01_bg)))
    have hex_imp := FOLProvable.exfalso_imp (Ax := TPCAxiom (ZMod 2))
      (φ := .eqRing (.zero (ZMod 2)) (.one (ZMod 2))) (ψ := φ.not) ⟨h0_lc, h1_lc⟩ hφ_lc
    have hc_bot := CtxProvable.mp hAx_lc
      (CtxProvable.mp hAx_lc (CtxProvable.ofFOL hAx_lc hΓ hex_imp) hc_not01) hc_01
    have himp_not : FOLProvable (TPCAxiom (ZMod 2)) (φ.imp φ.not) :=
      CtxProvable.toFOL (CtxProvable.imp_intro hc_bot)
    exact .mp (.or_elim (.lem (φ := φ.not) hφ_lc) himp_not) (.lem (φ := φ) hφ_lc)
  · intro α d ⟨ls, hls, h1_mem, _⟩
    let ev : MvPolynomial ℕ (ZMod 2) →+* F4Carrier :=
      MvPolynomial.eval₂Hom zmod2ToF4 (fun _ ↦ f4Omega)
    have hall0 := eval_eq_zero_of_pcradProof ev f4_mul_self_eq_zero (fun p hp ↦ by
      have hnp : ¬ φ.isPureIndex = true := by
        simp [φ, φ₁, Formula.isPureIndex_and, Formula.isPureIndex_forallRing]
      rw [transFormula_and_of_not_isPureIndex α hnp] at hp
      rcases hp with hp₁ | hp₂
      · rw [transFormula_forallRing α 0 (y' :=
        0) (by simp [body, Formula.freeRingVars_eqRing, RingTerm.freeRingVars_bvar,
          RingTerm.freeRingVars_mul])] at hp₁
        obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hp₁
        have hnp_b : ¬ (body.openRing 0 (.fvar 0)).isPureIndex = true := by
          simp [body, Formula.openRing_eqRing, RingTerm.openRing_bvar, RingTerm.openRing_mul,
            Formula.isPureIndex_eqRing, RingTerm.isPureIndex_fvar, RingTerm.isPureIndex_mul]
        rw [Formula.openRing_eqRing, transFormula_eqRing_of_not_isPureIndex _ hnp_b,
          Set.mem_singleton_iff] at ha
        rw [ha]
        have hzero : C ((α.updateRing 0 a).ring 0) * C ((α.updateRing 0 a).ring 0) -
            C ((α.updateRing 0 a).ring 0) = (0 : MvPolynomial ℕ (ZMod 2)) := by
          simp [Assignment.updateRing_eq_mk, ← map_mul, zmod2_mul_self a]
        change ev (C ((α.updateRing 0 a).ring 0) * C ((α.updateRing 0 a).ring 0) -
          C ((α.updateRing 0 a).ring 0)) = 0
        rw [hzero, map_zero]
      · have hnp₂ : ¬ φ₂.isPureIndex = true := by
          simp [φ₂, x₀, Formula.isPureIndex_eqRing, RingTerm.isPureIndex_oracle,
            RingTerm.isPureIndex_add, RingTerm.isPureIndex_mul]
        rw [transFormula_eqRing_of_not_isPureIndex α hnp₂, Set.mem_singleton_iff] at hp₂
        rw [hp₂]
        change ev (X 0 * X 0 - (X 0 + C 1)) = 0
        simp only [ev, map_sub, map_add, map_mul, eval₂Hom_X', eval₂Hom_C]
        exact f4Omega_trinomial_eq_zero) hls
    have h1_ev := hall0 1 h1_mem
    rw [map_one] at h1_ev
    exact f4_one_ne_zero h1_ev

end Papers.arxiv_2105_07531
