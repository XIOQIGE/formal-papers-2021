module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili, "Ideals in BIT speciale
   varieties", arXiv:2103.01561, https://arxiv.org/abs/2103.01561. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01561.IdealTermSets
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Group, Ring, and `Ω`-Group Ideal-Determining Term Sets

Complete formalization of the first part of Section 3 (lines 429–459) of Dali Zangurashvili,
*Ideals in BIT speciale varieties* (`arXiv:2103.01561`), under standard Lean axioms:

- **Right-division BIT speciale terms `(3.1)`** (lines 430–434): general arity-`1` Ursini-term
  constructor `ofRightDivUrsiniTerms` with `0 = e`, `θ(x, y) = x * y`, and `α(x, y) = x / y`,
  together with `satisfiesUrsiniTerms_of_rightDivTerms`.
- **Variety of groups and term set `(3.2)`** (lines 437–442): explicit evaluation of Theorem 2.6
  `(iv)` in any group `G`, showing that `groupIdealTermSet32` (`{y₁ * y₂, x * y * x⁻¹,
  x⁻¹ * y⁻¹ * x}`, omitting the redundant identity term `y`) determines ideals in `groupVariety`
  (`determinesIdeals_groupIdealTermSet32`), and characterizing `0`-ideals as normal subgroups
  `N : Subgroup G` (`isZeroIdeal_groupVariety_iff_exists_normal_subgroup`).
- **Variety of rings** (line 444): explicit evaluation of Theorem 2.6 `(iv)` in any associative
  unital ring `R`, showing that `ringIdealTermSet` (`{y₁ + y₂, -y, x * y, y * x}`) determines
  ideals in `ringVariety` (`determinesIdeals_ringIdealTermSet`), and characterizing `0`-ideals as
  two-sided ideals `I : TwoSidedIdeal R` (`isZeroIdeal_ringVariety_iff_exists_twoSidedIdeal`).
- **Variety `Ω-Grp` of groups with multiple operators** (lines 447–459): `omegaGroupVariety Ω`,
  ideal-determining sets `(3.3)` (`determinesIdeals_omegaGroupTermSet33`, via Corollary 2.9(b))
  and Higgins's permuted set `(3.4)` (`determinesIdeals_omegaGroupHigginsTermSet34`), normal
  `Ω`-subgroup characterization, and the unary distributive specialization reducing `(3.3)` to
  `ω(y)` (`eval_omegaGroupOpTerm33_unary_distrib`).

## Main declarations

- `Papers.«arxiv-2103.01561».ofRightDivUrsiniTerms`,
  `Papers.«arxiv-2103.01561».satisfiesUrsiniTerms_of_rightDivTerms`.
- `Papers.«arxiv-2103.01561».groupIdealTermSet32`,
  `Papers.«arxiv-2103.01561».determinesIdeals_groupIdealTermSet32`,
  `Papers.«arxiv-2103.01561».isZeroIdeal_groupVariety_iff_exists_normal_subgroup`.
- `Papers.«arxiv-2103.01561».ringIdealTermSet`,
  `Papers.«arxiv-2103.01561».determinesIdeals_ringIdealTermSet`,
  `Papers.«arxiv-2103.01561».isZeroIdeal_ringVariety_iff_exists_twoSidedIdeal`.
- `Papers.«arxiv-2103.01561».omegaGroupVariety`,
  `Papers.«arxiv-2103.01561».omegaGroupTermSet33`,
  `Papers.«arxiv-2103.01561».determinesIdeals_omegaGroupTermSet33`,
  `Papers.«arxiv-2103.01561».omegaGroupHigginsTermSet34`,
  `Papers.«arxiv-2103.01561».determinesIdeals_omegaGroupHigginsTermSet34`,
  `Papers.«arxiv-2103.01561».eval_omegaGroupOpTerm33_unary_distrib`.

## Source correspondence

- `main.tex` (`arXiv:2103.01561`), Section 3:
  - Right-division BIT speciale terms `(3.1)` (lines 430–434): `ofRightDivUrsiniTerms`,
    `satisfiesUrsiniTerms_of_rightDivTerms`.
  - Group ideal-determining terms `(3.2)` (lines 437–442): `groupIdealTermSet32`,
    `determinesIdeals_groupIdealTermSet32`,
    `isZeroIdeal_groupVariety_iff_exists_normal_subgroup`.
  - Ring ideal-determining terms (line 444): `ringIdealTermSet`,
    `determinesIdeals_ringIdealTermSet`, `isZeroIdeal_ringVariety_iff_exists_twoSidedIdeal`.
  - `Ω-Grp` ideal-determining terms `(3.3)`–`(3.4)` and unary distributive specialization
    (lines 447–459): `omegaGroupTermSet33`, `determinesIdeals_omegaGroupTermSet33`,
    `omegaGroupHigginsTermSet34`, `determinesIdeals_omegaGroupHigginsTermSet34`,
    `eval_omegaGroupOpTerm33_unary_distrib`.
-/

public section

universe u v w

namespace Papers.arxiv_2103_01561

open FirstOrder FirstOrder.Language

/-! ### 1. Right-Division BIT Speciale Terms `(3.1)` (Lines 430–434) -/

section RightDivUrsiniTerms
variable {L : Language.{u, v}}

/-- Arity-`1` syntactic Ursini terms `(3.1)` built from a closed constant `e`, a binary
multiplication term `mul`, and a binary right-division term `rdiv`: `0 = e`, `θ(x, y) = mul(x, y)`,
and `α₁(x, y) = rdiv(x, y)`. -/
@[expose] def ofRightDivUrsiniTerms (e : L.Term Empty) (mul rdiv : L.Term (Fin 2)) :
    L.UrsiniTerms := ⟨1, e, fun _ ↦ rdiv, mul⟩
theorem ofRightDivUrsiniTerms_def (e : L.Term Empty) (mul rdiv : L.Term (Fin 2)) :
    ofRightDivUrsiniTerms e mul rdiv = ⟨1, e, fun _ ↦ rdiv, mul⟩ := rfl
@[simp, grind =] theorem ofRightDivUrsiniTerms_arity (e : L.Term Empty)
    (mul rdiv : L.Term (Fin 2)) : (ofRightDivUrsiniTerms e mul rdiv).arity = 1 := rfl
@[simp, grind =] theorem ofRightDivUrsiniTerms_zero (e : L.Term Empty)
    (mul rdiv : L.Term (Fin 2)) : (ofRightDivUrsiniTerms e mul rdiv).zero = e := rfl

/-- Canonical index `0 : Fin (ofRightDivUrsiniTerms e mul rdiv).arity`. -/
def ofRightDivUrsiniIdx (e : L.Term Empty) (mul rdiv : L.Term (Fin 2)) :
    Fin (ofRightDivUrsiniTerms e mul rdiv).arity :=
  ⟨0, by rw [ofRightDivUrsiniTerms_arity]; exact Nat.zero_lt_one⟩

@[simp] theorem evalZero_ofRightDivUrsiniTerms {M : Type w} [L.Structure M]
    (e : L.Term Empty) (mul rdiv : L.Term (Fin 2)) :
    (ofRightDivUrsiniTerms e mul rdiv).evalZero M = closedEval e M := rfl

@[simp] theorem evalAlpha_ofRightDivUrsiniTerms {M : Type w} [L.Structure M]
    (e : L.Term Empty) (mul rdiv : L.Term (Fin 2))
    (i : Fin (ofRightDivUrsiniTerms e mul rdiv).arity) (x y : M) :
    (ofRightDivUrsiniTerms e mul rdiv).evalAlpha i x y = rdiv.realize ![x, y] := rfl

@[simp] theorem evalTheta_ofRightDivUrsiniTerms {M : Type w} [L.Structure M]
    (e : L.Term Empty) (mul rdiv : L.Term (Fin 2))
    (h : Fin (ofRightDivUrsiniTerms e mul rdiv).arity → M) (b : M) :
    (ofRightDivUrsiniTerms e mul rdiv).evalTheta h b =
      mul.realize ![h (ofRightDivUrsiniIdx e mul rdiv), b] := by
  change mul.realize (Fin.snoc h b) = mul.realize ![h (ofRightDivUrsiniIdx e mul rdiv), b]
  congr 1; funext j; fin_cases j <;> simp [Fin.snoc, ofRightDivUrsiniIdx]

theorem holdsIn_ofRightDivUrsiniTerms_iff {M : Type w} [L.Structure M]
    (e : L.Term Empty) (mul rdiv : L.Term (Fin 2)) :
    (ofRightDivUrsiniTerms e mul rdiv).HoldsIn M ↔
      (∀ x : M, rdiv.realize ![x, x] = closedEval e M) ∧
        ∀ x y : M, mul.realize ![rdiv.realize ![x, y], y] = x := by
  rw [UrsiniTerms.holdsIn_iff]
  refine ⟨fun ⟨hd, hr⟩ ↦ ⟨fun x ↦ ?_, fun x y ↦ ?_⟩,
    fun ⟨hd, hr⟩ ↦ ⟨fun i x ↦ ?_, fun x y ↦ ?_⟩⟩
  · exact (evalAlpha_ofRightDivUrsiniTerms e mul rdiv
      (ofRightDivUrsiniIdx e mul rdiv) x x).symm.trans
      ((hd (ofRightDivUrsiniIdx e mul rdiv) x).trans (evalZero_ofRightDivUrsiniTerms e mul rdiv))
  · exact (evalTheta_ofRightDivUrsiniTerms e mul rdiv
      (fun i ↦ (ofRightDivUrsiniTerms e mul rdiv).evalAlpha i x y) y).symm.trans (hr x y)
  · exact (evalAlpha_ofRightDivUrsiniTerms e mul rdiv i x x).trans
      ((hd x).trans (evalZero_ofRightDivUrsiniTerms e mul rdiv).symm)
  · exact (evalTheta_ofRightDivUrsiniTerms e mul rdiv
      (fun i ↦ (ofRightDivUrsiniTerms e mul rdiv).evalAlpha i x y) y).trans (hr x y)

/-- Any variety `V` whose models satisfy `rdiv(x, x) = e` and `mul(rdiv(x, y), y) = x` is BIT
speciale via `ofRightDivUrsiniTerms e mul rdiv`. -/
theorem satisfiesUrsiniTerms_of_rightDivTerms {V : L.Variety}
    (e : L.Term Empty) (mul rdiv : L.Term (Fin 2))
    (hDivSelf : ∀ (A : Type u) [L.Structure A], V.Models A → ∀ x : A,
      rdiv.realize ![x, x] = closedEval e A)
    (hDivMulCancel : ∀ (A : Type u) [L.Structure A], V.Models A → ∀ x y : A,
      mul.realize ![rdiv.realize ![x, y], y] = x) :
    SatisfiesUrsiniTerms V (ofRightDivUrsiniTerms e mul rdiv) :=
  (satisfiesUrsiniTerms_iff V _).mpr fun A _ hA ↦
    (holdsIn_ofRightDivUrsiniTerms_iff e mul rdiv).mpr ⟨hDivSelf A hA, hDivMulCancel A hA⟩

/-- `UrsiniTerms.ofGroupTerms e inv mul` is the specialization of `ofRightDivUrsiniTerms` with
`rdiv(x, y) = mul(x, inv(y))`. -/
theorem ofRightDivUrsiniTerms_mul_inv (e : L.Term Empty) (inv : L.Term (Fin 1))
    (mul : L.Term (Fin 2)) :
    ofRightDivUrsiniTerms e mul (mul.subst ![Term.var 0, inv.relabel (fun _ ↦ 1)]) =
      UrsiniTerms.ofGroupTerms e inv mul := rfl

end RightDivUrsiniTerms

/-! ### 2. Variety of Groups and Ideal-Determining Set `(3.2)` (Lines 437–442) -/

private theorem groupUrsiniIdx_val : groupUrsiniIdx.1 = 0 :=
  Nat.lt_one_iff.mp groupUrsiniIdx.2

private theorem apply_groupUrsiniIdx {α : Type*} (y : Fin 1 → α) : y groupUrsiniIdx = y 0 :=
  congrArg y (Fin.ext groupUrsiniIdx_val)

section GroupExamples

/-- Pure-ideal group multiplication split term `y₁ * y₂` in `(3.2)`. -/
@[expose] def groupMulIdealTerm : Language.group.SplitTerm :=
  ⟨0, 2, Term.var (Sum.inr 0) * Term.var (Sum.inr 1)⟩
theorem groupMulIdealTerm_def :
    groupMulIdealTerm = ⟨0, 2, Term.var (Sum.inr 0) * Term.var (Sum.inr 1)⟩ := rfl
@[simp, grind =] theorem groupMulIdealTerm_paramArity : groupMulIdealTerm.paramArity = 0 := rfl
@[simp, grind =] theorem groupMulIdealTerm_idealArity : groupMulIdealTerm.idealArity = 2 := rfl
@[simp] theorem eval_groupMulIdealTerm (G : Type w) [Group G] (x : Fin 0 → G) (y : Fin 2 → G) :
    @SplitTerm.eval Language.group G (TauCeti.Group.structureOfGroup G)
      groupMulIdealTerm x y = y 0 * y 1 := by
  let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  refine (SplitTerm.eval_def groupMulIdealTerm x y).trans ?_
  change (Term.var (Sum.inr 0) * Term.var (Sum.inr 1) :
    Language.group.Term (Fin 0 ⊕ Fin 2)).realize (Sum.elim x y) = y 0 * y 1
  simp only [TauCeti.Group.realize_mul, Term.realize_var, Sum.elim_inr]

@[simp] theorem closedSet_groupMulIdealTerm_iff (G : Type w) [Group G] (H : Set G) :
    @SplitTerm.ClosedSet Language.group G (TauCeti.Group.structureOfGroup G)
      groupMulIdealTerm H ↔ ∀ ⦃a b : G⦄, a ∈ H → b ∈ H → a * b ∈ H := by
  let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc a b ha hb ↦ (eval_groupMulIdealTerm G Fin.elim0 ![a, b]) ▸
      hc Fin.elim0 ![a, b] (fun j : Fin 2 ↦ by fin_cases j <;> assumption),
    fun hmul (x : Fin 0 → G) (y : Fin 2 → G) hy ↦
      (eval_groupMulIdealTerm G x y).symm ▸ hmul (hy (0 : Fin 2)) (hy (1 : Fin 2))⟩

/-- Group conjugation split term `x * y * x⁻¹` in `(3.2)`. -/
@[expose] def groupConjIdealTerm : Language.group.SplitTerm :=
  ⟨1, 1, Term.var (Sum.inl 0) * Term.var (Sum.inr 0) * (Term.var (Sum.inl 0))⁻¹⟩
theorem groupConjIdealTerm_def : groupConjIdealTerm =
    ⟨1, 1, Term.var (Sum.inl 0) * Term.var (Sum.inr 0) * (Term.var (Sum.inl 0))⁻¹⟩ := rfl
@[simp, grind =] theorem groupConjIdealTerm_paramArity : groupConjIdealTerm.paramArity = 1 := rfl
@[simp, grind =] theorem groupConjIdealTerm_idealArity : groupConjIdealTerm.idealArity = 1 := rfl
@[simp] theorem eval_groupConjIdealTerm (G : Type w) [Group G] (x : Fin 1 → G) (y : Fin 1 → G) :
    @SplitTerm.eval Language.group G (TauCeti.Group.structureOfGroup G)
      groupConjIdealTerm x y = x 0 * y 0 * (x 0)⁻¹ := by
  let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  refine (SplitTerm.eval_def groupConjIdealTerm x y).trans ?_
  change (Term.var (Sum.inl 0) * Term.var (Sum.inr 0) * (Term.var (Sum.inl 0))⁻¹ :
    Language.group.Term (Fin 1 ⊕ Fin 1)).realize (Sum.elim x y) = x 0 * y 0 * (x 0)⁻¹
  simp only [TauCeti.Group.realize_mul, TauCeti.Group.realize_inv, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr]

@[simp] theorem closedSet_groupConjIdealTerm_iff (G : Type w) [Group G] (H : Set G) :
    @SplitTerm.ClosedSet Language.group G (TauCeti.Group.structureOfGroup G)
      groupConjIdealTerm H ↔ ∀ (g : G) ⦃a : G⦄, a ∈ H → g * a * g⁻¹ ∈ H := by
  let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc g a ha ↦ (eval_groupConjIdealTerm G ![g] ![a]) ▸
      hc ![g] ![a] (fun j : Fin 1 ↦ by fin_cases j; exact ha),
    fun hconj (x : Fin 1 → G) (y : Fin 1 → G) hy ↦
      (eval_groupConjIdealTerm G x y).symm ▸ hconj (x 0) (hy (0 : Fin 1))⟩

/-- Inverse-conjugation split term `x⁻¹ * y⁻¹ * x` in `(3.2)` (arising from `.inv` in Theorem 2.6
`(iv)`). -/
@[expose] def groupInvConjIdealTerm : Language.group.SplitTerm :=
  ⟨1, 1, (Term.var (Sum.inl 0))⁻¹ * (Term.var (Sum.inr 0))⁻¹ * Term.var (Sum.inl 0)⟩
theorem groupInvConjIdealTerm_def : groupInvConjIdealTerm =
    ⟨1, 1, (Term.var (Sum.inl 0))⁻¹ * (Term.var (Sum.inr 0))⁻¹ * Term.var (Sum.inl 0)⟩ := rfl
@[simp, grind =] theorem groupInvConjIdealTerm_paramArity :
    groupInvConjIdealTerm.paramArity = 1 := rfl
@[simp, grind =] theorem groupInvConjIdealTerm_idealArity :
    groupInvConjIdealTerm.idealArity = 1 := rfl
@[simp] theorem eval_groupInvConjIdealTerm (G : Type w) [Group G] (x : Fin 1 → G) (y : Fin 1 → G) :
    @SplitTerm.eval Language.group G (TauCeti.Group.structureOfGroup G)
      groupInvConjIdealTerm x y = (x 0)⁻¹ * (y 0)⁻¹ * x 0 := by
  let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  refine (SplitTerm.eval_def groupInvConjIdealTerm x y).trans ?_
  change ((Term.var (Sum.inl 0))⁻¹ * (Term.var (Sum.inr 0))⁻¹ * Term.var (Sum.inl 0) :
    Language.group.Term (Fin 1 ⊕ Fin 1)).realize (Sum.elim x y) = (x 0)⁻¹ * (y 0)⁻¹ * x 0
  simp only [TauCeti.Group.realize_mul, TauCeti.Group.realize_inv, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr]

@[simp] theorem closedSet_groupInvConjIdealTerm_iff (G : Type w) [Group G] (H : Set G) :
    @SplitTerm.ClosedSet Language.group G (TauCeti.Group.structureOfGroup G)
      groupInvConjIdealTerm H ↔ ∀ (g : G) ⦃a : G⦄, a ∈ H → g⁻¹ * a⁻¹ * g ∈ H := by
  let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc g a ha ↦ (eval_groupInvConjIdealTerm G ![g] ![a]) ▸
      hc ![g] ![a] (fun j : Fin 1 ↦ by fin_cases j; exact ha),
    fun hconj (x : Fin 1 → G) (y : Fin 1 → G) hy ↦
      (eval_groupInvConjIdealTerm G x y).symm ▸ hconj (x 0) (hy (0 : Fin 1))⟩

/-- The three-element group ideal-determining term set `(3.2)`:
`{y₁ * y₂, x * y * x⁻¹, x⁻¹ * y⁻¹ * x}` (with the identity term `y` omitted). -/
def groupIdealTermSet32 : Set Language.group.SplitTerm :=
  {groupMulIdealTerm, groupConjIdealTerm, groupInvConjIdealTerm}
theorem groupIdealTermSet32_def :
    groupIdealTermSet32 = {groupMulIdealTerm, groupConjIdealTerm, groupInvConjIdealTerm} := by rfl
@[simp, grind =] theorem mem_groupIdealTermSet32_iff {t : Language.group.SplitTerm} :
    t ∈ groupIdealTermSet32 ↔
      t = groupMulIdealTerm ∨ t = groupConjIdealTerm ∨ t = groupInvConjIdealTerm := by
  rw [groupIdealTermSet32_def]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- In any group `G`, `thetaIdealSplitTerm groupUrsiniTerms` evaluates to `y₀ * y₁`. -/
theorem group_eval_thetaIdealSplitTerm (G : Type w) [Group G] (x : Fin 0 → G) (y : Fin 2 → G) :
    @SplitTerm.eval Language.group G (TauCeti.Group.structureOfGroup G)
      (thetaIdealSplitTerm groupUrsiniTerms) x y = y 0 * y 1 := by
  let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  refine (eval_thetaIdealSplitTerm groupUrsiniTerms x y).trans
    ((groupUrsiniTerms_evalTheta G (Fin.init y) (y (Fin.last groupUrsiniTerms.arity))).trans ?_)
  exact congrArg₂ (· * ·)
    ((congrFun Fin.init_def groupUrsiniIdx).trans (congrArg y (Fin.ext groupUrsiniIdx_val)))
    (congrArg y (Fin.ext rfl))

/-- In any group `G`, `alphaZeroSplitTerm groupUrsiniTerms i` evaluates to `y₀ * 1⁻¹ = y₀`
(the ignored identity term `y` of line 441). -/
theorem group_eval_alphaZeroSplitTerm (G : Type w) [Group G]
    (i : Fin groupUrsiniTerms.arity) (x : Fin 0 → G) (y : Fin 1 → G) :
    @SplitTerm.eval Language.group G (TauCeti.Group.structureOfGroup G)
      (alphaZeroSplitTerm groupUrsiniTerms i) x y = y 0 := by
  let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  refine (eval_alphaZeroSplitTerm groupUrsiniTerms i x y).trans ?_
  rw [groupUrsiniTerms_evalZero, groupUrsiniTerms_evalAlpha, inv_one, mul_one]

/-- In any group `G`, `alphaDiagThetaSplitTerm groupUrsiniTerms i` evaluates to
`(y₀ * x₀) * (y₁ * x₀)⁻¹ = y₀ * y₁⁻¹`. -/
theorem group_eval_alphaDiagThetaSplitTerm (G : Type w) [Group G]
    (i : Fin groupUrsiniTerms.arity) (x : Fin 1 → G) (y : Fin 2 → G) :
    @SplitTerm.eval Language.group G (TauCeti.Group.structureOfGroup G)
      (alphaDiagThetaSplitTerm groupUrsiniTerms i) x y = y 0 * (y 1)⁻¹ := by
  let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  refine (eval_alphaDiagThetaSplitTerm groupUrsiniTerms i x y).trans ?_
  rw [groupUrsiniTerms_evalTheta, groupUrsiniTerms_evalTheta, groupUrsiniTerms_evalAlpha]
  have hinl : y (finSumFinEquiv (m := groupUrsiniTerms.arity) (n := groupUrsiniTerms.arity)
      (Sum.inl groupUrsiniIdx)) = y 0 :=
    congrArg y ((finSumFinEquiv_apply_left groupUrsiniIdx).trans (Fin.ext groupUrsiniIdx_val))
  have hinr : y (finSumFinEquiv (m := groupUrsiniTerms.arity) (n := groupUrsiniTerms.arity)
      (Sum.inr groupUrsiniIdx)) = y 1 :=
    congrArg y ((finSumFinEquiv_apply_right groupUrsiniIdx).trans
      (Fin.ext (by simp [Fin.natAdd, groupUrsiniIdx_val])))
  refine (congrArg₂ (fun a b ↦ (a * x 0) * (b * x 0)⁻¹) hinl hinr).trans ?_
  group

/-- In any group `G`, `alphaFunSingleThetaSplitTerm` for `.mul` at coordinate `0` evaluates to
`((y₀ * x₀) * x₁) * (x₀ * x₁)⁻¹ = y₀` (again the identity term `y`). -/
theorem group_eval_alphaFunSingleThetaSplitTerm_mul_zero (G : Type w) [Group G]
    (i : Fin groupUrsiniTerms.arity) (x : Fin 2 → G) (y : Fin 1 → G) :
    @SplitTerm.eval Language.group G (TauCeti.Group.structureOfGroup G)
      (alphaFunSingleThetaSplitTerm groupUrsiniTerms TauCeti.Group.mulFunc i 0) x y = y 0 := by
  let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  have hθ : groupUrsiniTerms.evalTheta y (x 0) = y 0 * x 0 :=
    (groupUrsiniTerms_evalTheta G y (x 0)).trans (congrArg (· * x 0) (apply_groupUrsiniIdx y))
  refine (eval_alphaFunSingleThetaSplitTerm groupUrsiniTerms TauCeti.Group.mulFunc i 0 x y).trans ?_
  refine (congrArg (fun z ↦ groupUrsiniTerms.evalAlpha i
    (Structure.funMap TauCeti.Group.mulFunc (Function.update x 0 z))
    (Structure.funMap TauCeti.Group.mulFunc x)) hθ).trans ?_
  rw [groupUrsiniTerms_evalAlpha, TauCeti.Group.funMap_mul, TauCeti.Group.funMap_mul,
    Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  group

/-- In any group `G`, `alphaFunSingleThetaSplitTerm` for `.mul` at coordinate `1` evaluates to
`(x₀ * (y₀ * x₁)) * (x₀ * x₁)⁻¹ = x₀ * y₀ * x₀⁻¹`. -/
theorem group_eval_alphaFunSingleThetaSplitTerm_mul_one (G : Type w) [Group G]
    (i : Fin groupUrsiniTerms.arity) (x : Fin 2 → G) (y : Fin 1 → G) :
    @SplitTerm.eval Language.group G (TauCeti.Group.structureOfGroup G)
      (alphaFunSingleThetaSplitTerm groupUrsiniTerms TauCeti.Group.mulFunc i 1) x y =
      x 0 * y 0 * (x 0)⁻¹ := by
  let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  have hθ : groupUrsiniTerms.evalTheta y (x 1) = y 0 * x 1 :=
    (groupUrsiniTerms_evalTheta G y (x 1)).trans (congrArg (· * x 1) (apply_groupUrsiniIdx y))
  refine (eval_alphaFunSingleThetaSplitTerm groupUrsiniTerms TauCeti.Group.mulFunc i 1 x y).trans ?_
  refine (congrArg (fun z ↦ groupUrsiniTerms.evalAlpha i
    (Structure.funMap TauCeti.Group.mulFunc (Function.update x 1 z))
    (Structure.funMap TauCeti.Group.mulFunc x)) hθ).trans ?_
  rw [groupUrsiniTerms_evalAlpha, TauCeti.Group.funMap_mul, TauCeti.Group.funMap_mul,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self]
  group

/-- In any group `G`, `alphaFunSingleThetaSplitTerm` for `.inv` at coordinate `0` evaluates to
`(y₀ * x₀)⁻¹ * ((x₀)⁻¹)⁻¹ = x₀⁻¹ * y₀⁻¹ * x₀`. -/
theorem group_eval_alphaFunSingleThetaSplitTerm_inv (G : Type w) [Group G]
    (i : Fin groupUrsiniTerms.arity) (x : Fin 1 → G) (y : Fin 1 → G) :
    @SplitTerm.eval Language.group G (TauCeti.Group.structureOfGroup G)
      (alphaFunSingleThetaSplitTerm groupUrsiniTerms TauCeti.Group.invFunc i 0) x y =
      (x 0)⁻¹ * (y 0)⁻¹ * x 0 := by
  let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  have hθ : groupUrsiniTerms.evalTheta y (x 0) = y 0 * x 0 :=
    (groupUrsiniTerms_evalTheta G y (x 0)).trans (congrArg (· * x 0) (apply_groupUrsiniIdx y))
  refine (eval_alphaFunSingleThetaSplitTerm groupUrsiniTerms TauCeti.Group.invFunc i 0 x y).trans ?_
  refine (congrArg (fun z ↦ groupUrsiniTerms.evalAlpha i
    (Structure.funMap TauCeti.Group.invFunc (Function.update x 0 z))
    (Structure.funMap TauCeti.Group.invFunc x)) hθ).trans ?_
  rw [groupUrsiniTerms_evalAlpha, TauCeti.Group.funMap_inv, TauCeti.Group.funMap_inv,
    Function.update_self]
  group

/-- Every member of `groupIdealTermSet32` is a `1`-ideal term of `groupVariety`. -/
theorem isIdealTerm_of_mem_groupIdealTermSet32 {t : Language.group.SplitTerm}
    (ht : t ∈ groupIdealTermSet32) : groupVariety.IsIdealTerm groupUrsiniTerms.zero t := by
  rw [Variety.isIdealTerm_iff]
  intro A _ hA
  obtain ⟨inst, hstr⟩ := exists_group_of_models_groupVariety hA
  subst hstr; let _ : Group A := inst
  let _ : Language.group.Structure A := TauCeti.Group.structureOfGroup A
  have hc : closedEval groupUrsiniTerms.zero A = 1 := by
    rw [← UrsiniTerms.evalZero_def, groupUrsiniTerms_evalZero]
  rcases mem_groupIdealTermSet32_iff.mp ht with rfl | rfl | rfl
  · exact (SplitTerm.isIdealTermIn_iff _ _ A).mpr fun (x : Fin 0 → A) ↦
      (eval_groupMulIdealTerm A x _).trans (by rw [hc, mul_one])
  · exact (SplitTerm.isIdealTermIn_iff _ _ A).mpr fun (x : Fin 1 → A) ↦
      (eval_groupConjIdealTerm A x _).trans (by rw [hc]; group)
  · exact (SplitTerm.isIdealTermIn_iff _ _ A).mpr fun (x : Fin 1 → A) ↦
      (eval_groupInvConjIdealTerm A x _).trans (by rw [hc]; group)

/-- **Group Ideal-Determining Term Set `(3.2)`** (lines 437–441): `{y₁ * y₂, x * y * x⁻¹,
x⁻¹ * y⁻¹ * x}` determines `1`-ideals in `groupVariety`. -/
theorem determinesIdeals_groupIdealTermSet32 :
    Variety.DeterminesIdeals.{0, 0, w} groupVariety groupUrsiniTerms.zero groupIdealTermSet32 := by
  rw [Variety.determinesIdeals_iff]
  refine ⟨fun _ ht ↦ isIdealTerm_of_mem_groupIdealTermSet32 ht, fun A _ hA H hne ↦
    ⟨fun h32 ↦ ?_, fun hH _ ht ↦ hH.closed (isIdealTerm_of_mem_groupIdealTermSet32 ht)⟩⟩
  rw [(determinesIdeals_idealTermSetIV groupVariety_satisfiesUrsiniTerms).isZeroIdeal_iff hA hne]
  obtain ⟨inst, hstr⟩ := exists_group_of_models_groupVariety hA
  subst hstr; let _ : Group A := inst
  let _ : Language.group.Structure A := TauCeti.Group.structureOfGroup A
  have hmul := (closedSet_groupMulIdealTerm_iff A H).mp
    (h32 _ (mem_groupIdealTermSet32_iff.mpr (Or.inl rfl)))
  have hconj := (closedSet_groupConjIdealTerm_iff A H).mp
    (h32 _ (mem_groupIdealTermSet32_iff.mpr (Or.inr (Or.inl rfl))))
  have hinvconj := (closedSet_groupInvConjIdealTerm_iff A H).mp
    (h32 _ (mem_groupIdealTermSet32_iff.mpr (Or.inr (Or.inr rfl))))
  have hinv : ∀ ⦃a : A⦄, a ∈ H → a⁻¹ ∈ H := fun a ha ↦ by simpa using hinvconj 1 ha
  intro t ht
  rcases mem_idealTermSetIV_iff.mp ht with (((rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨_, f, i, j, rfl⟩)
  · exact (SplitTerm.closedSet_iff _ H).mpr fun (x : Fin 0 → A) (y : Fin 2 → A) hy ↦
      (group_eval_thetaIdealSplitTerm A x y).symm ▸ hmul (hy (0 : Fin 2)) (hy (1 : Fin 2))
  · exact (SplitTerm.closedSet_iff _ H).mpr fun (x : Fin 0 → A) (y : Fin 1 → A) hy ↦
      (group_eval_alphaZeroSplitTerm A i x y).symm ▸ hy (0 : Fin 1)
  · exact (SplitTerm.closedSet_iff _ H).mpr fun (x : Fin 1 → A) (y : Fin 2 → A) hy ↦
      (group_eval_alphaDiagThetaSplitTerm A i x y).symm ▸
        hmul (hy (0 : Fin 2)) (hinv (hy (1 : Fin 2)))
  · cases f with
    | one => exact j.elim0
    | inv =>
        fin_cases j
        exact (SplitTerm.closedSet_iff _ H).mpr fun (x : Fin 1 → A) (y : Fin 1 → A) hy ↦
          (group_eval_alphaFunSingleThetaSplitTerm_inv A i x y).symm ▸
            hinvconj (x 0) (hy (0 : Fin 1))
    | mul =>
        fin_cases j
        · exact (SplitTerm.closedSet_iff _ H).mpr fun (x : Fin 2 → A) (y : Fin 1 → A) hy ↦
            (group_eval_alphaFunSingleThetaSplitTerm_mul_zero A i x y).symm ▸ hy (0 : Fin 1)
        · exact (SplitTerm.closedSet_iff _ H).mpr fun (x : Fin 2 → A) (y : Fin 1 → A) hy ↦
            (group_eval_alphaFunSingleThetaSplitTerm_mul_one A i x y).symm ▸
              hconj (x 0) (hy (0 : Fin 1))

/-- In any group `G`, a subset `H : Set G` is a `1`-ideal in `groupVariety` if and only if `H` is
the carrier of a normal subgroup `N : Subgroup G`. -/
theorem isZeroIdeal_groupVariety_iff_exists_normal_subgroup (G : Type w) [Group G] (H : Set G) :
    @Variety.IsZeroIdeal Language.group G (TauCeti.Group.structureOfGroup G) groupVariety
      groupUrsiniTerms.zero H ↔ ∃ N : Subgroup G, N.Normal ∧ (N : Set G) = H := by
  let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  refine ⟨fun hH ↦ ?_, fun ⟨N, hN, hset⟩ ↦ ?_⟩
  · obtain ⟨h₀, hh₀⟩ := hH.nonempty
    have h32 := (determinesIdeals_groupIdealTermSet32.isZeroIdeal_iff
      (models_groupVariety_of_group G) hH.nonempty).mp hH
    have hmul := (closedSet_groupMulIdealTerm_iff G H).mp
      (h32 _ (mem_groupIdealTermSet32_iff.mpr (Or.inl rfl)))
    have hconj := (closedSet_groupConjIdealTerm_iff G H).mp
      (h32 _ (mem_groupIdealTermSet32_iff.mpr (Or.inr (Or.inl rfl))))
    have hinvconj := (closedSet_groupInvConjIdealTerm_iff G H).mp
      (h32 _ (mem_groupIdealTermSet32_iff.mpr (Or.inr (Or.inr rfl))))
    have hinv : ∀ ⦃a : G⦄, a ∈ H → a⁻¹ ∈ H := fun a ha ↦ by simpa using hinvconj 1 ha
    have hone : (1 : G) ∈ H := by simpa using hmul hh₀ (hinv hh₀)
    let N : Subgroup G :=
      { carrier := H
        mul_mem' := fun ha hb ↦ hmul ha hb
        one_mem' := hone
        inv_mem' := fun ha ↦ hinv ha }
    exact ⟨N, ⟨fun _ hn g ↦ hconj g hn⟩, rfl⟩
  · subst hset
    refine (determinesIdeals_groupIdealTermSet32.isZeroIdeal_iff
      (models_groupVariety_of_group G) ⟨1, N.one_mem⟩).mpr fun t ht ↦ ?_
    rcases mem_groupIdealTermSet32_iff.mp ht with rfl | rfl | rfl
    · exact (closedSet_groupMulIdealTerm_iff G N).mpr fun _ _ ha hb ↦ N.mul_mem ha hb
    · exact (closedSet_groupConjIdealTerm_iff G N).mpr fun g a ha ↦ hN.conj_mem a ha g
    · exact (closedSet_groupInvConjIdealTerm_iff G N).mpr fun g a ha ↦
        hN.conj_mem' a⁻¹ (N.inv_mem ha) g

end GroupExamples

/-! ### 3. Variety of Rings (Line 444) -/

section RingExamples

/-- Canonical index `0 : Fin ringUrsiniTerms.arity`. -/
def ringUrsiniIdx : Fin ringUrsiniTerms.arity :=
  ⟨0, by rw [ringUrsiniTerms_arity]; exact Nat.zero_lt_one⟩

/-- Every associative unital ring `R` models `ringVariety` under `ringStructureOfRing R`. -/
theorem models_ringVariety_of_ring (R : Type w) [Ring R] :
    @Variety.Models Language.ring ringVariety R (ringStructureOfRing R) := by
  let _ : Language.ring.Structure R := ringStructureOfRing R
  have hmem : CategoryTheory.Bundled.mk R (ringStructureOfRing R) ∈ ringClass.{w} :=
    mem_ringClass_iff.mpr ⟨(inferInstance : Ring R), (ringStructureOfRing_def R).symm⟩
  rw [ringVariety_def]
  refine (Variety.models_iff_mem_modelsFinEquations ⟨ringFinEquations⟩ R).mpr ?_
  rwa [← ringClass_def]

/-- Every model of `ringVariety` arises from an associative unital `Ring` instance via
`ringStructureOfRing`. -/
theorem exists_ring_of_models_ringVariety {R : Type w} [str : Language.ring.Structure R]
    (hR : ringVariety.Models R) : ∃ inst : Ring R, @ringStructureOfRing R inst = str := by
  have hmem : CategoryTheory.Bundled.mk R str ∈ ringClass.{w} := by
    rw [ringClass_def]
    have h0 := (ringVariety.models_iff_mem_modelsFinEquations R).mp hR
    rwa [ringVariety_def] at h0
  rcases mem_ringClass_iff.mp hmem with ⟨inst, hstr⟩
  exact ⟨inst, (ringStructureOfRing_def R).trans hstr⟩

theorem models_ringVariety_iff (R : Type w) [str : Language.ring.Structure R] :
    ringVariety.Models R ↔ ∃ inst : Ring R, @ringStructureOfRing R inst = str :=
  ⟨exists_ring_of_models_ringVariety, fun ⟨inst, hstr⟩ ↦ by
    subst hstr; exact @models_ringVariety_of_ring R inst⟩

@[simp] theorem ringUrsiniTerms_evalZero (R : Type w) [Ring R] :
    @UrsiniTerms.evalZero Language.ring ringUrsiniTerms R (ringStructureOfRing R) = 0 := by
  let _ : Language.ring.Structure R := ringStructureOfRing R
  let _ : FirstOrder.Ring.CompatibleRing R := FirstOrder.Ring.compatibleRingOfRing R
  rw [UrsiniTerms.evalZero_def, ringUrsiniTerms_zero, closedEval_def, FirstOrder.Ring.realize_zero]

@[simp] theorem ringUrsiniTerms_evalAlpha (R : Type w) [Ring R]
    (i : Fin ringUrsiniTerms.arity) (x y : R) :
    @UrsiniTerms.evalAlpha Language.ring R (ringStructureOfRing R) ringUrsiniTerms i x y =
      x + -y := by
  let _ : Language.ring.Structure R := ringStructureOfRing R
  let _ : FirstOrder.Ring.CompatibleRing R := FirstOrder.Ring.compatibleRingOfRing R
  exact (evalAlpha_ofGroupTerms (0 : Language.ring.Term Empty) (-Term.var 0)
    (Term.var 0 + Term.var 1) i x y).trans (by
      simp only [FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_neg, Term.realize_var,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one])

@[simp] theorem ringUrsiniTerms_evalTheta (R : Type w) [Ring R]
    (h : Fin ringUrsiniTerms.arity → R) (b : R) :
    @UrsiniTerms.evalTheta Language.ring R (ringStructureOfRing R) ringUrsiniTerms h b =
      h ringUrsiniIdx + b := by
  let _ : Language.ring.Structure R := ringStructureOfRing R
  let _ : FirstOrder.Ring.CompatibleRing R := FirstOrder.Ring.compatibleRingOfRing R
  exact (evalTheta_ofGroupTerms (0 : Language.ring.Term Empty) (-Term.var 0)
    (Term.var 0 + Term.var 1) h b).trans (by
      simp only [FirstOrder.Ring.realize_add, Term.realize_var, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; rfl)

/-- Pure-ideal ring addition split term `y₁ + y₂`. -/
@[expose] def ringAddIdealTerm : Language.ring.SplitTerm :=
  ⟨0, 2, Term.var (Sum.inr 0) + Term.var (Sum.inr 1)⟩
theorem ringAddIdealTerm_def :
    ringAddIdealTerm = ⟨0, 2, Term.var (Sum.inr 0) + Term.var (Sum.inr 1)⟩ := rfl
@[simp, grind =] theorem ringAddIdealTerm_paramArity : ringAddIdealTerm.paramArity = 0 := rfl
@[simp, grind =] theorem ringAddIdealTerm_idealArity : ringAddIdealTerm.idealArity = 2 := rfl
@[simp] theorem eval_ringAddIdealTerm (R : Type w) [Ring R] (x : Fin 0 → R) (y : Fin 2 → R) :
    @SplitTerm.eval Language.ring R (ringStructureOfRing R) ringAddIdealTerm x y = y 0 + y 1 := by
  let _ : Language.ring.Structure R := ringStructureOfRing R
  let _ : FirstOrder.Ring.CompatibleRing R := FirstOrder.Ring.compatibleRingOfRing R
  refine (SplitTerm.eval_def ringAddIdealTerm x y).trans ?_
  change (Term.var (Sum.inr 0) + Term.var (Sum.inr 1) :
    Language.ring.Term (Fin 0 ⊕ Fin 2)).realize (Sum.elim x y) = y 0 + y 1
  simp only [FirstOrder.Ring.realize_add, Term.realize_var, Sum.elim_inr]

@[simp] theorem closedSet_ringAddIdealTerm_iff (R : Type w) [Ring R] (H : Set R) :
    @SplitTerm.ClosedSet Language.ring R (ringStructureOfRing R) ringAddIdealTerm H ↔
      ∀ ⦃a b : R⦄, a ∈ H → b ∈ H → a + b ∈ H := by
  let _ : Language.ring.Structure R := ringStructureOfRing R
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc a b ha hb ↦ (eval_ringAddIdealTerm R Fin.elim0 ![a, b]) ▸
      hc Fin.elim0 ![a, b] (fun j : Fin 2 ↦ by fin_cases j <;> assumption),
    fun hadd (x : Fin 0 → R) (y : Fin 2 → R) hy ↦
      (eval_ringAddIdealTerm R x y).symm ▸ hadd (hy (0 : Fin 2)) (hy (1 : Fin 2))⟩

/-- Pure-ideal ring negation split term `-y`. -/
@[expose] def ringNegIdealTerm : Language.ring.SplitTerm :=
  ⟨0, 1, -Term.var (Sum.inr 0)⟩
theorem ringNegIdealTerm_def : ringNegIdealTerm = ⟨0, 1, -Term.var (Sum.inr 0)⟩ := rfl
@[simp, grind =] theorem ringNegIdealTerm_paramArity : ringNegIdealTerm.paramArity = 0 := rfl
@[simp, grind =] theorem ringNegIdealTerm_idealArity : ringNegIdealTerm.idealArity = 1 := rfl
@[simp] theorem eval_ringNegIdealTerm (R : Type w) [Ring R] (x : Fin 0 → R) (y : Fin 1 → R) :
    @SplitTerm.eval Language.ring R (ringStructureOfRing R) ringNegIdealTerm x y = -y 0 := by
  let _ : Language.ring.Structure R := ringStructureOfRing R
  let _ : FirstOrder.Ring.CompatibleRing R := FirstOrder.Ring.compatibleRingOfRing R
  refine (SplitTerm.eval_def ringNegIdealTerm x y).trans ?_
  change (-Term.var (Sum.inr 0) : Language.ring.Term (Fin 0 ⊕ Fin 1)).realize (Sum.elim x y) = -y 0
  simp only [FirstOrder.Ring.realize_neg, Term.realize_var, Sum.elim_inr]

@[simp] theorem closedSet_ringNegIdealTerm_iff (R : Type w) [Ring R] (H : Set R) :
    @SplitTerm.ClosedSet Language.ring R (ringStructureOfRing R) ringNegIdealTerm H ↔
      ∀ ⦃a : R⦄, a ∈ H → -a ∈ H := by
  let _ : Language.ring.Structure R := ringStructureOfRing R
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc a ha ↦ (eval_ringNegIdealTerm R Fin.elim0 ![a]) ▸
      hc Fin.elim0 ![a] (fun j : Fin 1 ↦ by fin_cases j; exact ha),
    fun hneg (x : Fin 0 → R) (y : Fin 1 → R) hy ↦
      (eval_ringNegIdealTerm R x y).symm ▸ hneg (hy (0 : Fin 1))⟩

/-- Ring left-multiplication split term `x * y`. -/
@[expose] def ringLeftMulIdealTerm : Language.ring.SplitTerm :=
  ⟨1, 1, Term.var (Sum.inl 0) * Term.var (Sum.inr 0)⟩
theorem ringLeftMulIdealTerm_def :
    ringLeftMulIdealTerm = ⟨1, 1, Term.var (Sum.inl 0) * Term.var (Sum.inr 0)⟩ := rfl
@[simp, grind =] theorem ringLeftMulIdealTerm_paramArity :
    ringLeftMulIdealTerm.paramArity = 1 := rfl
@[simp, grind =] theorem ringLeftMulIdealTerm_idealArity :
    ringLeftMulIdealTerm.idealArity = 1 := rfl
@[simp] theorem eval_ringLeftMulIdealTerm (R : Type w) [Ring R] (x : Fin 1 → R) (y : Fin 1 → R) :
    @SplitTerm.eval Language.ring R (ringStructureOfRing R) ringLeftMulIdealTerm x y =
      x 0 * y 0 := by
  let _ : Language.ring.Structure R := ringStructureOfRing R
  let _ : FirstOrder.Ring.CompatibleRing R := FirstOrder.Ring.compatibleRingOfRing R
  refine (SplitTerm.eval_def ringLeftMulIdealTerm x y).trans ?_
  change (Term.var (Sum.inl 0) * Term.var (Sum.inr 0) :
    Language.ring.Term (Fin 1 ⊕ Fin 1)).realize (Sum.elim x y) = x 0 * y 0
  simp only [FirstOrder.Ring.realize_mul, Term.realize_var, Sum.elim_inl, Sum.elim_inr]

@[simp] theorem closedSet_ringLeftMulIdealTerm_iff (R : Type w) [Ring R] (H : Set R) :
    @SplitTerm.ClosedSet Language.ring R (ringStructureOfRing R) ringLeftMulIdealTerm H ↔
      ∀ (r : R) ⦃a : R⦄, a ∈ H → r * a ∈ H := by
  let _ : Language.ring.Structure R := ringStructureOfRing R
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc r a ha ↦ (eval_ringLeftMulIdealTerm R ![r] ![a]) ▸
      hc ![r] ![a] (fun j : Fin 1 ↦ by fin_cases j; exact ha),
    fun hmul (x : Fin 1 → R) (y : Fin 1 → R) hy ↦
      (eval_ringLeftMulIdealTerm R x y).symm ▸ hmul (x 0) (hy (0 : Fin 1))⟩

/-- Ring right-multiplication split term `y * x`. -/
@[expose] def ringRightMulIdealTerm : Language.ring.SplitTerm :=
  ⟨1, 1, Term.var (Sum.inr 0) * Term.var (Sum.inl 0)⟩
theorem ringRightMulIdealTerm_def :
    ringRightMulIdealTerm = ⟨1, 1, Term.var (Sum.inr 0) * Term.var (Sum.inl 0)⟩ := rfl
@[simp, grind =] theorem ringRightMulIdealTerm_paramArity :
    ringRightMulIdealTerm.paramArity = 1 := rfl
@[simp, grind =] theorem ringRightMulIdealTerm_idealArity :
    ringRightMulIdealTerm.idealArity = 1 := rfl
@[simp] theorem eval_ringRightMulIdealTerm (R : Type w) [Ring R] (x : Fin 1 → R) (y : Fin 1 → R) :
    @SplitTerm.eval Language.ring R (ringStructureOfRing R) ringRightMulIdealTerm x y =
      y 0 * x 0 := by
  let _ : Language.ring.Structure R := ringStructureOfRing R
  let _ : FirstOrder.Ring.CompatibleRing R := FirstOrder.Ring.compatibleRingOfRing R
  refine (SplitTerm.eval_def ringRightMulIdealTerm x y).trans ?_
  change (Term.var (Sum.inr 0) * Term.var (Sum.inl 0) :
    Language.ring.Term (Fin 1 ⊕ Fin 1)).realize (Sum.elim x y) = y 0 * x 0
  simp only [FirstOrder.Ring.realize_mul, Term.realize_var, Sum.elim_inl, Sum.elim_inr]

@[simp] theorem closedSet_ringRightMulIdealTerm_iff (R : Type w) [Ring R] (H : Set R) :
    @SplitTerm.ClosedSet Language.ring R (ringStructureOfRing R) ringRightMulIdealTerm H ↔
      ∀ (r : R) ⦃a : R⦄, a ∈ H → a * r ∈ H := by
  let _ : Language.ring.Structure R := ringStructureOfRing R
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc r a ha ↦ (eval_ringRightMulIdealTerm R ![r] ![a]) ▸
      hc ![r] ![a] (fun j : Fin 1 ↦ by fin_cases j; exact ha),
    fun hmul (x : Fin 1 → R) (y : Fin 1 → R) hy ↦
      (eval_ringRightMulIdealTerm R x y).symm ▸ hmul (x 0) (hy (0 : Fin 1))⟩

/-- The four-element ring ideal-determining term set of line 444:
`{y₁ + y₂, -y, x * y, y * x}`. -/
def ringIdealTermSet : Set Language.ring.SplitTerm :=
  {ringAddIdealTerm, ringNegIdealTerm, ringLeftMulIdealTerm, ringRightMulIdealTerm}
theorem ringIdealTermSet_def : ringIdealTermSet =
    {ringAddIdealTerm, ringNegIdealTerm, ringLeftMulIdealTerm, ringRightMulIdealTerm} := by rfl
@[simp, grind =] theorem mem_ringIdealTermSet_iff {t : Language.ring.SplitTerm} :
    t ∈ ringIdealTermSet ↔
      t = ringAddIdealTerm ∨ t = ringNegIdealTerm ∨
        t = ringLeftMulIdealTerm ∨ t = ringRightMulIdealTerm := by
  rw [ringIdealTermSet_def]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- In any ring `R`, `thetaIdealSplitTerm ringUrsiniTerms` evaluates to `y₀ + y₁`. -/
theorem ring_eval_thetaIdealSplitTerm (R : Type w) [Ring R] (x : Fin 0 → R) (y : Fin 2 → R) :
    @SplitTerm.eval Language.ring R (ringStructureOfRing R)
      (thetaIdealSplitTerm ringUrsiniTerms) x y = y 0 + y 1 := by
  let _ : Language.ring.Structure R := ringStructureOfRing R
  refine (eval_thetaIdealSplitTerm ringUrsiniTerms x y).trans
    ((ringUrsiniTerms_evalTheta R (Fin.init y) (y (Fin.last ringUrsiniTerms.arity))).trans ?_)
  exact congrArg₂ (· + ·)
    ((congrFun Fin.init_def ringUrsiniIdx).trans (congrArg y (Fin.ext rfl)))
    (congrArg y (Fin.ext rfl))

/-- In any ring `R`, `alphaZeroSplitTerm ringUrsiniTerms i` evaluates to `y₀ + -0 = y₀`. -/
theorem ring_eval_alphaZeroSplitTerm (R : Type w) [Ring R]
    (i : Fin ringUrsiniTerms.arity) (x : Fin 0 → R) (y : Fin 1 → R) :
    @SplitTerm.eval Language.ring R (ringStructureOfRing R)
      (alphaZeroSplitTerm ringUrsiniTerms i) x y = y 0 := by
  let _ : Language.ring.Structure R := ringStructureOfRing R
  refine (eval_alphaZeroSplitTerm ringUrsiniTerms i x y).trans ?_
  rw [ringUrsiniTerms_evalZero, ringUrsiniTerms_evalAlpha, neg_zero, add_zero]

/-- In any ring `R`, `alphaDiagThetaSplitTerm ringUrsiniTerms i` evaluates to
`(y₀ + x₀) + -(y₁ + x₀) = y₀ + -y₁`. -/
theorem ring_eval_alphaDiagThetaSplitTerm (R : Type w) [Ring R]
    (i : Fin ringUrsiniTerms.arity) (x : Fin 1 → R) (y : Fin 2 → R) :
    @SplitTerm.eval Language.ring R (ringStructureOfRing R)
      (alphaDiagThetaSplitTerm ringUrsiniTerms i) x y = y 0 + -y 1 := by
  let _ : Language.ring.Structure R := ringStructureOfRing R
  refine (eval_alphaDiagThetaSplitTerm ringUrsiniTerms i x y).trans ?_
  rw [ringUrsiniTerms_evalTheta, ringUrsiniTerms_evalTheta, ringUrsiniTerms_evalAlpha]
  have hinl : y (finSumFinEquiv (m := ringUrsiniTerms.arity) (n := ringUrsiniTerms.arity)
      (Sum.inl ringUrsiniIdx)) = y 0 :=
    congrArg y ((finSumFinEquiv_apply_left ringUrsiniIdx).trans (Fin.ext rfl))
  have hinr : y (finSumFinEquiv (m := ringUrsiniTerms.arity) (n := ringUrsiniTerms.arity)
      (Sum.inr ringUrsiniIdx)) = y 1 :=
    congrArg y ((finSumFinEquiv_apply_right ringUrsiniIdx).trans (Fin.ext rfl))
  refine (congrArg₂ (fun a b ↦ (a + x 0) + -(b + x 0)) hinl hinr).trans ?_
  abel

/-- In any ring `R`, `alphaFunSingleThetaSplitTerm` for `.neg` evaluates to `-y₀`. -/
theorem ring_eval_alphaFunSingleThetaSplitTerm_neg (R : Type w) [Ring R]
    (i : Fin ringUrsiniTerms.arity) (x : Fin 1 → R) (y : Fin 1 → R) :
    @SplitTerm.eval Language.ring R (ringStructureOfRing R)
      (alphaFunSingleThetaSplitTerm ringUrsiniTerms FirstOrder.Ring.negFunc i 0) x y = -y 0 := by
  let _ : Language.ring.Structure R := ringStructureOfRing R
  let _ : FirstOrder.Ring.CompatibleRing R := FirstOrder.Ring.compatibleRingOfRing R
  have hθ : ringUrsiniTerms.evalTheta y (x 0) = y 0 + x 0 := ringUrsiniTerms_evalTheta R y (x 0)
  refine (eval_alphaFunSingleThetaSplitTerm ringUrsiniTerms
    FirstOrder.Ring.negFunc i 0 x y).trans ?_
  refine (congrArg (fun z ↦ ringUrsiniTerms.evalAlpha i
    (Structure.funMap FirstOrder.Ring.negFunc (Function.update x 0 z))
    (Structure.funMap FirstOrder.Ring.negFunc x)) hθ).trans ?_
  rw [ringUrsiniTerms_evalAlpha, FirstOrder.Ring.CompatibleRing.funMap_neg,
    FirstOrder.Ring.CompatibleRing.funMap_neg, Function.update_self]
  abel

/-- In any ring `R`, `alphaFunSingleThetaSplitTerm` for `.add` at coordinate `0` evaluates to
`y₀`. -/
theorem ring_eval_alphaFunSingleThetaSplitTerm_add_zero (R : Type w) [Ring R]
    (i : Fin ringUrsiniTerms.arity) (x : Fin 2 → R) (y : Fin 1 → R) :
    @SplitTerm.eval Language.ring R (ringStructureOfRing R)
      (alphaFunSingleThetaSplitTerm ringUrsiniTerms FirstOrder.Ring.addFunc i 0) x y = y 0 := by
  let _ : Language.ring.Structure R := ringStructureOfRing R
  let _ : FirstOrder.Ring.CompatibleRing R := FirstOrder.Ring.compatibleRingOfRing R
  have hθ : ringUrsiniTerms.evalTheta y (x 0) = y 0 + x 0 := ringUrsiniTerms_evalTheta R y (x 0)
  refine (eval_alphaFunSingleThetaSplitTerm ringUrsiniTerms
    FirstOrder.Ring.addFunc i 0 x y).trans ?_
  refine (congrArg (fun z ↦ ringUrsiniTerms.evalAlpha i
    (Structure.funMap FirstOrder.Ring.addFunc (Function.update x 0 z))
    (Structure.funMap FirstOrder.Ring.addFunc x)) hθ).trans ?_
  rw [ringUrsiniTerms_evalAlpha, FirstOrder.Ring.CompatibleRing.funMap_add,
    FirstOrder.Ring.CompatibleRing.funMap_add, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  abel

/-- In any ring `R`, `alphaFunSingleThetaSplitTerm` for `.add` at coordinate `1` evaluates to
`y₀`. -/
theorem ring_eval_alphaFunSingleThetaSplitTerm_add_one (R : Type w) [Ring R]
    (i : Fin ringUrsiniTerms.arity) (x : Fin 2 → R) (y : Fin 1 → R) :
    @SplitTerm.eval Language.ring R (ringStructureOfRing R)
      (alphaFunSingleThetaSplitTerm ringUrsiniTerms FirstOrder.Ring.addFunc i 1) x y = y 0 := by
  let _ : Language.ring.Structure R := ringStructureOfRing R
  let _ : FirstOrder.Ring.CompatibleRing R := FirstOrder.Ring.compatibleRingOfRing R
  have hθ : ringUrsiniTerms.evalTheta y (x 1) = y 0 + x 1 := ringUrsiniTerms_evalTheta R y (x 1)
  refine (eval_alphaFunSingleThetaSplitTerm ringUrsiniTerms
    FirstOrder.Ring.addFunc i 1 x y).trans ?_
  refine (congrArg (fun z ↦ ringUrsiniTerms.evalAlpha i
    (Structure.funMap FirstOrder.Ring.addFunc (Function.update x 1 z))
    (Structure.funMap FirstOrder.Ring.addFunc x)) hθ).trans ?_
  rw [ringUrsiniTerms_evalAlpha, FirstOrder.Ring.CompatibleRing.funMap_add,
    FirstOrder.Ring.CompatibleRing.funMap_add,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self]
  abel

/-- In any ring `R`, `alphaFunSingleThetaSplitTerm` for `.mul` at coordinate `0` evaluates to
`((y₀ + x₀) * x₁) + -(x₀ * x₁) = y₀ * x₁`. -/
theorem ring_eval_alphaFunSingleThetaSplitTerm_mul_zero (R : Type w) [Ring R]
    (i : Fin ringUrsiniTerms.arity) (x : Fin 2 → R) (y : Fin 1 → R) :
    @SplitTerm.eval Language.ring R (ringStructureOfRing R)
      (alphaFunSingleThetaSplitTerm ringUrsiniTerms FirstOrder.Ring.mulFunc i 0) x y =
      y 0 * x 1 := by
  let _ : Language.ring.Structure R := ringStructureOfRing R
  let _ : FirstOrder.Ring.CompatibleRing R := FirstOrder.Ring.compatibleRingOfRing R
  have hθ : ringUrsiniTerms.evalTheta y (x 0) = y 0 + x 0 := ringUrsiniTerms_evalTheta R y (x 0)
  refine (eval_alphaFunSingleThetaSplitTerm ringUrsiniTerms
    FirstOrder.Ring.mulFunc i 0 x y).trans ?_
  refine (congrArg (fun z ↦ ringUrsiniTerms.evalAlpha i
    (Structure.funMap FirstOrder.Ring.mulFunc (Function.update x 0 z))
    (Structure.funMap FirstOrder.Ring.mulFunc x)) hθ).trans ?_
  rw [ringUrsiniTerms_evalAlpha, FirstOrder.Ring.CompatibleRing.funMap_mul,
    FirstOrder.Ring.CompatibleRing.funMap_mul, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), add_mul]
  abel

/-- In any ring `R`, `alphaFunSingleThetaSplitTerm` for `.mul` at coordinate `1` evaluates to
`(x₀ * (y₀ + x₁)) + -(x₀ * x₁) = x₀ * y₀`. -/
theorem ring_eval_alphaFunSingleThetaSplitTerm_mul_one (R : Type w) [Ring R]
    (i : Fin ringUrsiniTerms.arity) (x : Fin 2 → R) (y : Fin 1 → R) :
    @SplitTerm.eval Language.ring R (ringStructureOfRing R)
      (alphaFunSingleThetaSplitTerm ringUrsiniTerms FirstOrder.Ring.mulFunc i 1) x y =
      x 0 * y 0 := by
  let _ : Language.ring.Structure R := ringStructureOfRing R
  let _ : FirstOrder.Ring.CompatibleRing R := FirstOrder.Ring.compatibleRingOfRing R
  have hθ : ringUrsiniTerms.evalTheta y (x 1) = y 0 + x 1 := ringUrsiniTerms_evalTheta R y (x 1)
  refine (eval_alphaFunSingleThetaSplitTerm ringUrsiniTerms
    FirstOrder.Ring.mulFunc i 1 x y).trans ?_
  refine (congrArg (fun z ↦ ringUrsiniTerms.evalAlpha i
    (Structure.funMap FirstOrder.Ring.mulFunc (Function.update x 1 z))
    (Structure.funMap FirstOrder.Ring.mulFunc x)) hθ).trans ?_
  rw [ringUrsiniTerms_evalAlpha, FirstOrder.Ring.CompatibleRing.funMap_mul,
    FirstOrder.Ring.CompatibleRing.funMap_mul,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self, mul_add]
  abel

/-- Every member of `ringIdealTermSet` is a `0`-ideal term of `ringVariety`. -/
theorem isIdealTerm_of_mem_ringIdealTermSet {t : Language.ring.SplitTerm}
    (ht : t ∈ ringIdealTermSet) : ringVariety.IsIdealTerm ringUrsiniTerms.zero t := by
  rw [Variety.isIdealTerm_iff]
  intro A _ hA
  obtain ⟨inst, hstr⟩ := exists_ring_of_models_ringVariety hA
  subst hstr; let _ : Ring A := inst
  let _ : Language.ring.Structure A := ringStructureOfRing A
  have hc : closedEval ringUrsiniTerms.zero A = 0 := by
    rw [← UrsiniTerms.evalZero_def, ringUrsiniTerms_evalZero]
  rcases mem_ringIdealTermSet_iff.mp ht with rfl | rfl | rfl | rfl
  · exact (SplitTerm.isIdealTermIn_iff _ _ A).mpr fun (x : Fin 0 → A) ↦
      (eval_ringAddIdealTerm A x _).trans (by rw [hc, add_zero])
  · exact (SplitTerm.isIdealTermIn_iff _ _ A).mpr fun (x : Fin 0 → A) ↦
      (eval_ringNegIdealTerm A x _).trans (by rw [hc, neg_zero])
  · exact (SplitTerm.isIdealTermIn_iff _ _ A).mpr fun (x : Fin 1 → A) ↦
      (eval_ringLeftMulIdealTerm A x _).trans (by rw [hc, mul_zero])
  · exact (SplitTerm.isIdealTermIn_iff _ _ A).mpr fun (x : Fin 1 → A) ↦
      (eval_ringRightMulIdealTerm A x _).trans (by rw [hc, zero_mul])

/-- **Ring Ideal-Determining Term Set** (line 444): `{y₁ + y₂, -y, x * y, y * x}` determines
`0`-ideals in `ringVariety`. -/
theorem determinesIdeals_ringIdealTermSet :
    Variety.DeterminesIdeals.{0, 0, w} ringVariety ringUrsiniTerms.zero ringIdealTermSet := by
  rw [Variety.determinesIdeals_iff]
  refine ⟨fun _ ht ↦ isIdealTerm_of_mem_ringIdealTermSet ht, fun A _ hA H hne ↦
    ⟨fun hring ↦ ?_, fun hH _ ht ↦ hH.closed (isIdealTerm_of_mem_ringIdealTermSet ht)⟩⟩
  rw [(determinesIdeals_idealTermSetIV ringVariety_satisfiesUrsiniTerms).isZeroIdeal_iff hA hne]
  obtain ⟨inst, hstr⟩ := exists_ring_of_models_ringVariety hA
  subst hstr; let _ : Ring A := inst
  let _ : Language.ring.Structure A := ringStructureOfRing A
  have hadd := (closedSet_ringAddIdealTerm_iff A H).mp
    (hring _ (mem_ringIdealTermSet_iff.mpr (Or.inl rfl)))
  have hneg := (closedSet_ringNegIdealTerm_iff A H).mp
    (hring _ (mem_ringIdealTermSet_iff.mpr (Or.inr (Or.inl rfl))))
  have hlmul := (closedSet_ringLeftMulIdealTerm_iff A H).mp
    (hring _ (mem_ringIdealTermSet_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))))
  have hrmul := (closedSet_ringRightMulIdealTerm_iff A H).mp
    (hring _ (mem_ringIdealTermSet_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))))
  intro t ht
  rcases mem_idealTermSetIV_iff.mp ht with (((rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨_, f, i, j, rfl⟩)
  · exact (SplitTerm.closedSet_iff _ H).mpr fun (x : Fin 0 → A) (y : Fin 2 → A) hy ↦
      (ring_eval_thetaIdealSplitTerm A x y).symm ▸ hadd (hy (0 : Fin 2)) (hy (1 : Fin 2))
  · exact (SplitTerm.closedSet_iff _ H).mpr fun (x : Fin 0 → A) (y : Fin 1 → A) hy ↦
      (ring_eval_alphaZeroSplitTerm A i x y).symm ▸ hy (0 : Fin 1)
  · exact (SplitTerm.closedSet_iff _ H).mpr fun (x : Fin 1 → A) (y : Fin 2 → A) hy ↦
      (ring_eval_alphaDiagThetaSplitTerm A i x y).symm ▸
        hadd (hy (0 : Fin 2)) (hneg (hy (1 : Fin 2)))
  · cases f with
    | zero => exact j.elim0
    | one => exact j.elim0
    | neg =>
        fin_cases j
        exact (SplitTerm.closedSet_iff _ H).mpr fun (x : Fin 1 → A) (y : Fin 1 → A) hy ↦
          (ring_eval_alphaFunSingleThetaSplitTerm_neg A i x y).symm ▸ hneg (hy (0 : Fin 1))
    | add =>
        fin_cases j
        · exact (SplitTerm.closedSet_iff _ H).mpr fun (x : Fin 2 → A) (y : Fin 1 → A) hy ↦
            (ring_eval_alphaFunSingleThetaSplitTerm_add_zero A i x y).symm ▸ hy (0 : Fin 1)
        · exact (SplitTerm.closedSet_iff _ H).mpr fun (x : Fin 2 → A) (y : Fin 1 → A) hy ↦
            (ring_eval_alphaFunSingleThetaSplitTerm_add_one A i x y).symm ▸ hy (0 : Fin 1)
    | mul =>
        fin_cases j
        · exact (SplitTerm.closedSet_iff _ H).mpr fun (x : Fin 2 → A) (y : Fin 1 → A) hy ↦
            (ring_eval_alphaFunSingleThetaSplitTerm_mul_zero A i x y).symm ▸
              hrmul (x 1) (hy (0 : Fin 1))
        · exact (SplitTerm.closedSet_iff _ H).mpr fun (x : Fin 2 → A) (y : Fin 1 → A) hy ↦
            (ring_eval_alphaFunSingleThetaSplitTerm_mul_one A i x y).symm ▸
              hlmul (x 0) (hy (0 : Fin 1))

/-- In any associative unital ring `R`, a subset `H : Set R` is a `0`-ideal in `ringVariety` if and
only if `H` is the carrier of a two-sided ideal `I : TwoSidedIdeal R`. -/
theorem isZeroIdeal_ringVariety_iff_exists_twoSidedIdeal (R : Type w) [Ring R] (H : Set R) :
    @Variety.IsZeroIdeal Language.ring R (ringStructureOfRing R) ringVariety
      ringUrsiniTerms.zero H ↔ ∃ I : TwoSidedIdeal R, (I : Set R) = H := by
  let _ : Language.ring.Structure R := ringStructureOfRing R
  refine ⟨fun hH ↦ ?_, fun ⟨I, hset⟩ ↦ ?_⟩
  · obtain ⟨h₀, hh₀⟩ := hH.nonempty
    have hring := (determinesIdeals_ringIdealTermSet.isZeroIdeal_iff
      (models_ringVariety_of_ring R) hH.nonempty).mp hH
    have hadd := (closedSet_ringAddIdealTerm_iff R H).mp
      (hring _ (mem_ringIdealTermSet_iff.mpr (Or.inl rfl)))
    have hneg := (closedSet_ringNegIdealTerm_iff R H).mp
      (hring _ (mem_ringIdealTermSet_iff.mpr (Or.inr (Or.inl rfl))))
    have hlmul := (closedSet_ringLeftMulIdealTerm_iff R H).mp
      (hring _ (mem_ringIdealTermSet_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))))
    have hrmul := (closedSet_ringRightMulIdealTerm_iff R H).mp
      (hring _ (mem_ringIdealTermSet_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))))
    have hzero : (0 : R) ∈ H := by simpa using hadd hh₀ (hneg hh₀)
    exact ⟨TwoSidedIdeal.mk' H hzero (fun hx hy ↦ hadd hx hy) (fun hx ↦ hneg hx)
      (fun {x y} hy ↦ hlmul x hy) (fun {x y} hx ↦ hrmul y hx), TwoSidedIdeal.coe_mk' _ _ _ _ _ _⟩
  · subst hset
    refine (determinesIdeals_ringIdealTermSet.isZeroIdeal_iff
      (models_ringVariety_of_ring R) ⟨0, I.zero_mem⟩).mpr fun t ht ↦ ?_
    rcases mem_ringIdealTermSet_iff.mp ht with rfl | rfl | rfl | rfl
    · exact (closedSet_ringAddIdealTerm_iff R I).mpr fun _ _ ha hb ↦ I.add_mem ha hb
    · exact (closedSet_ringNegIdealTerm_iff R I).mpr fun _ ha ↦ I.neg_mem ha
    · exact (closedSet_ringLeftMulIdealTerm_iff R I).mpr fun r a ha ↦ I.mul_mem_left r a ha
    · exact (closedSet_ringRightMulIdealTerm_iff R I).mpr fun r a ha ↦ I.mul_mem_right a r ha

end RingExamples

/-! ### 4. Variety `Ω-Grp` of Groups with Multiple Operators (Lines 447–459) -/

section OmegaGroupExamples

/-- Signature `Language.group.sum Ω` for groups equipped with operator symbols from `Ω`. -/
abbrev omegaGroupLang (Ω : Language.{0, 0}) : Language.{0, 0} := Language.group.sum Ω

/-- Variety `Ω-Grp` of groups with operators from `Ω`, defined by the group identities pushed
forward along `LHom.sumInl`. -/
def omegaGroupVariety (Ω : Language.{0, 0}) : (omegaGroupLang Ω).Variety :=
  ⟨mapFinEquation (LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω) '' groupVariety.equations⟩
theorem omegaGroupVariety_def (Ω : Language.{0, 0}) :
    omegaGroupVariety Ω = ⟨mapFinEquation
      (LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω) '' groupVariety.equations⟩ := by rfl

/-- Canonical Ursini terms `(1, x * y⁻¹, z * y)` for `omegaGroupVariety Ω`. -/
abbrev omegaGroupUrsiniTerms (Ω : Language.{0, 0}) : (omegaGroupLang Ω).UrsiniTerms :=
  mapUrsiniTerms (LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω) groupUrsiniTerms

/-- Canonical index `0 : Fin (omegaGroupUrsiniTerms Ω).arity`. -/
def omegaGroupUrsiniIdx (Ω : Language.{0, 0}) : Fin (omegaGroupUrsiniTerms Ω).arity :=
  ⟨0, by rw [mapUrsiniTerms_arity, groupUrsiniTerms_arity]; exact Nat.zero_lt_one⟩

private theorem eq_omegaGroupUrsiniIdx {Ω : Language.{0, 0}}
    (i : Fin (omegaGroupUrsiniTerms Ω).arity) : i = omegaGroupUrsiniIdx Ω :=
  Fin.ext (Nat.lt_one_iff.mp (by simpa [mapUrsiniTerms_arity, groupUrsiniTerms_arity] using i.2))

theorem isVarietyExtension_omegaGroupVariety (Ω : Language.{0, 0}) :
    IsVarietyExtension (LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω)
      groupVariety (omegaGroupVariety Ω) :=
  (isVarietyExtension_iff _ _ _).mpr fun e he ↦ by rw [omegaGroupVariety_def]; exact ⟨e, he, rfl⟩

theorem omegaGroupVariety_satisfiesUrsiniTerms (Ω : Language.{0, 0}) :
    SatisfiesUrsiniTerms (omegaGroupVariety Ω) (omegaGroupUrsiniTerms Ω) :=
  (isVarietyExtension_omegaGroupVariety Ω).satisfiesUrsiniTerms groupVariety_satisfiesUrsiniTerms

theorem omegaGroupVariety_isIdealDetermined (Ω : Language.{0, 0}) :
    Variety.IsIdealDetermined.{0, 0, w} (omegaGroupVariety Ω) (omegaGroupUrsiniTerms Ω).zero :=
  (omegaGroupVariety_satisfiesUrsiniTerms Ω).isIdealDetermined

/-- Canonical `omegaGroupLang Ω`-structure on a group `G` equipped with an `Ω`-structure. -/
@[instance_reducible] def omegaGroupStructureOfGroup (Ω : Language.{0, 0}) (G : Type w)
    [Group G] [Ω.Structure G] : (omegaGroupLang Ω).Structure G where
  funMap {_}
    | Sum.inl f, xs => @Structure.funMap Language.group G (TauCeti.Group.structureOfGroup G) _ f xs
    | Sum.inr ω, xs => Structure.funMap (L := Ω) ω xs
  RelMap {_}
    | Sum.inl r, _ => r.elim
    | Sum.inr r, xs => Structure.RelMap (L := Ω) r xs

theorem omegaGroupStructureOfGroup_funMap_inl (Ω : Language.{0, 0}) (G : Type w)
    [Group G] [Ω.Structure G] {k : ℕ} (f : Language.group.Functions k) (xs : Fin k → G) :
    @Structure.funMap (omegaGroupLang Ω) G (omegaGroupStructureOfGroup Ω G) k
      ((LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω).onFunction f) xs =
      @Structure.funMap Language.group G (TauCeti.Group.structureOfGroup G) k f xs := by rfl

theorem omegaGroupStructureOfGroup_funMap_inr (Ω : Language.{0, 0}) (G : Type w)
    [Group G] [Ω.Structure G] {k : ℕ} (ω : Ω.Functions k) (xs : Fin k → G) :
    @Structure.funMap (omegaGroupLang Ω) G (omegaGroupStructureOfGroup Ω G) k
      ((LHom.sumInr : Ω →ᴸ omegaGroupLang Ω).onFunction ω) xs =
      Structure.funMap (L := Ω) ω xs := by rfl

theorem omegaGroupStructureOfGroup_reduct_inl (Ω : Language.{0, 0}) (G : Type w)
    [Group G] [Ω.Structure G] :
    @LHom.reduct Language.group (omegaGroupLang Ω) LHom.sumInl G
      (omegaGroupStructureOfGroup Ω G) = TauCeti.Group.structureOfGroup G := by
  apply Language.Structure.ext
  · funext _ _ _; rfl
  · funext _ r; exact Empty.elim r

private theorem realize_sumInl_reduct {Ω : Language.{0, 0}} {M : Type w}
    [(omegaGroupLang Ω).Structure M] {α : Type*} (t : Language.group.Term α) (v : α → M) :
    @Term.realize Language.group M
      ((LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω).reduct M) α v t =
      ((LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω).onTerm t).realize v := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp only [LHom.onTerm, Term.realize_func, ← ih]; rfl

/-- Every group `G` equipped with an `Ω`-structure models `omegaGroupVariety Ω`. -/
theorem models_omegaGroupVariety_of_group (Ω : Language.{0, 0}) (G : Type w)
    [Group G] [Ω.Structure G] :
    @Variety.Models (omegaGroupLang Ω) (omegaGroupVariety Ω) G
      (omegaGroupStructureOfGroup Ω G) := by
  let _ : (omegaGroupLang Ω).Structure G := omegaGroupStructureOfGroup Ω G
  have hRed : @Variety.Models Language.group groupVariety G
      ((LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω).reduct G) := by
    rw [omegaGroupStructureOfGroup_reduct_inl]; exact models_groupVariety_of_group G
  rw [Variety.models_iff, omegaGroupVariety_def]
  rintro _ ⟨⟨m, t₁, t₂⟩, he, rfl⟩
  rw [mapFinEquation_def, satisfiesEquation_iff]
  intro v
  change ((LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω).onTerm t₁).realize v =
    ((LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω).onTerm t₂).realize v
  rw [← realize_sumInl_reduct, ← realize_sumInl_reduct]
  exact (@satisfiesEquation_iff Language.group G
    ((LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω).reduct G) _ _ _).mp
    ((@Variety.models_iff Language.group groupVariety G
      ((LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω).reduct G)).mp hRed _ he) v

/-- Every model `M` of `omegaGroupVariety Ω` arises from a `Group M` instance and an
`Ω.Structure M` instance via `omegaGroupStructureOfGroup`. -/
theorem exists_group_of_models_omegaGroupVariety {Ω : Language.{0, 0}} {M : Type w}
    [str : (omegaGroupLang Ω).Structure M] (hM : (omegaGroupVariety Ω).Models M) :
    ∃ (inst : Group M) (instΩ : Ω.Structure M),
      @omegaGroupStructureOfGroup Ω M inst instΩ = str := by
  obtain ⟨inst, hstrG⟩ := @exists_group_of_models_groupVariety M
    ((LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω).reduct M)
    ((isVarietyExtension_omegaGroupVariety Ω).models_reduct hM)
  refine ⟨inst, (LHom.sumInr : Ω →ᴸ omegaGroupLang Ω).reduct M, ?_⟩
  apply Language.Structure.ext
  · funext k f xs; cases f with
    | inl fg =>
        change @Structure.funMap Language.group M
          (@TauCeti.Group.structureOfGroup M inst.toOne inst.toInv inst.toMul) k fg xs = _
        rw [hstrG]; rfl
    | inr _ => rfl
  · funext _ r _; cases r with | inl rg => exact rg.elim | inr _ => rfl

@[simp] theorem omegaGroupUrsiniTerms_evalZero (Ω : Language.{0, 0}) (G : Type w)
    [Group G] [Ω.Structure G] :
    @UrsiniTerms.evalZero (omegaGroupLang Ω) (omegaGroupUrsiniTerms Ω) G
      (omegaGroupStructureOfGroup Ω G) = 1 := by
  let _ : (omegaGroupLang Ω).Structure G := omegaGroupStructureOfGroup Ω G
  rw [evalZero_mapUrsiniTerms, omegaGroupStructureOfGroup_reduct_inl, groupUrsiniTerms_evalZero]

@[simp] theorem omegaGroupUrsiniTerms_evalAlpha (Ω : Language.{0, 0}) (G : Type w)
    [Group G] [Ω.Structure G] (i : Fin (omegaGroupUrsiniTerms Ω).arity) (x y : G) :
    @UrsiniTerms.evalAlpha (omegaGroupLang Ω) G (omegaGroupStructureOfGroup Ω G)
      (omegaGroupUrsiniTerms Ω) i x y = x * y⁻¹ := by
  let _ : (omegaGroupLang Ω).Structure G := omegaGroupStructureOfGroup Ω G
  refine (evalAlpha_mapUrsiniTerms (LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω)
    groupUrsiniTerms i x y).trans ?_
  rw [omegaGroupStructureOfGroup_reduct_inl]
  exact groupUrsiniTerms_evalAlpha G i x y

@[simp] theorem omegaGroupUrsiniTerms_evalTheta (Ω : Language.{0, 0}) (G : Type w)
    [Group G] [Ω.Structure G] (h : Fin (omegaGroupUrsiniTerms Ω).arity → G) (b : G) :
    @UrsiniTerms.evalTheta (omegaGroupLang Ω) G (omegaGroupStructureOfGroup Ω G)
      (omegaGroupUrsiniTerms Ω) h b = h (omegaGroupUrsiniIdx Ω) * b := by
  let _ : (omegaGroupLang Ω).Structure G := omegaGroupStructureOfGroup Ω G
  refine (evalTheta_mapUrsiniTerms (LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω)
    groupUrsiniTerms h b).trans ?_
  rw [omegaGroupStructureOfGroup_reduct_inl]
  exact (groupUrsiniTerms_evalTheta G h b).trans
    (congrArg (· * b) (congrArg h (Fin.ext groupUrsiniIdx_val)))

/-- Single-coordinate operator coset split term `(3.3)` for `ω : Ω.Functions k` at coordinate `j`:
`ω(x₁, …, y₀ * xⱼ, …, xₖ) * (ω(x₁, …, xₖ))⁻¹`. -/
@[expose] def omegaGroupOpTerm33 (Ω : Language.{0, 0}) {k : ℕ} (ω : Ω.Functions k) (j : Fin k) :
    (omegaGroupLang Ω).SplitTerm :=
  alphaFunSingleThetaSplitTerm (omegaGroupUrsiniTerms Ω)
    ((LHom.sumInr : Ω →ᴸ omegaGroupLang Ω).onFunction ω) (omegaGroupUrsiniIdx Ω) j
theorem omegaGroupOpTerm33_def (Ω : Language.{0, 0}) {k : ℕ} (ω : Ω.Functions k) (j : Fin k) :
    omegaGroupOpTerm33 Ω ω j = alphaFunSingleThetaSplitTerm (omegaGroupUrsiniTerms Ω)
      ((LHom.sumInr : Ω →ᴸ omegaGroupLang Ω).onFunction ω) (omegaGroupUrsiniIdx Ω) j := rfl
@[simp, grind =] theorem omegaGroupOpTerm33_paramArity (Ω : Language.{0, 0}) {k : ℕ}
    (ω : Ω.Functions k) (j : Fin k) : (omegaGroupOpTerm33 Ω ω j).paramArity = k := rfl
@[simp, grind =] theorem omegaGroupOpTerm33_idealArity (Ω : Language.{0, 0}) {k : ℕ}
    (ω : Ω.Functions k) (j : Fin k) : (omegaGroupOpTerm33 Ω ω j).idealArity = 1 := rfl

@[simp] theorem eval_omegaGroupOpTerm33 (Ω : Language.{0, 0}) (G : Type w)
    [Group G] [Ω.Structure G] {k : ℕ} (ω : Ω.Functions k) (j : Fin k)
    (x : Fin k → G) (y : Fin 1 → G) :
    @SplitTerm.eval (omegaGroupLang Ω) G (omegaGroupStructureOfGroup Ω G)
      (omegaGroupOpTerm33 Ω ω j) x y =
      Structure.funMap (L := Ω) ω (Function.update x j (y 0 * x j)) *
        (Structure.funMap (L := Ω) ω x)⁻¹ := by
  let _ : (omegaGroupLang Ω).Structure G := omegaGroupStructureOfGroup Ω G
  have hθ : (omegaGroupUrsiniTerms Ω).evalTheta y (x j) = y 0 * x j :=
    omegaGroupUrsiniTerms_evalTheta Ω G y (x j)
  refine (eval_alphaFunSingleThetaSplitTerm (omegaGroupUrsiniTerms Ω)
    ((LHom.sumInr : Ω →ᴸ omegaGroupLang Ω).onFunction ω) (omegaGroupUrsiniIdx Ω) j x y).trans ?_
  refine (congrArg (fun z ↦ (omegaGroupUrsiniTerms Ω).evalAlpha (omegaGroupUrsiniIdx Ω)
    (Structure.funMap ((LHom.sumInr : Ω →ᴸ omegaGroupLang Ω).onFunction ω)
      (Function.update x j z))
    (Structure.funMap ((LHom.sumInr : Ω →ᴸ omegaGroupLang Ω).onFunction ω) x)) hθ).trans ?_
  rw [omegaGroupUrsiniTerms_evalAlpha, omegaGroupStructureOfGroup_funMap_inr,
    omegaGroupStructureOfGroup_funMap_inr]

@[simp] theorem closedSet_omegaGroupOpTerm33_iff (Ω : Language.{0, 0}) (G : Type w)
    [Group G] [Ω.Structure G] {k : ℕ} (ω : Ω.Functions k) (j : Fin k) (H : Set G) :
    @SplitTerm.ClosedSet (omegaGroupLang Ω) G (omegaGroupStructureOfGroup Ω G)
      (omegaGroupOpTerm33 Ω ω j) H ↔
      ∀ (x : Fin k → G) ⦃a : G⦄, a ∈ H →
        Structure.funMap (L := Ω) ω (Function.update x j (a * x j)) *
          (Structure.funMap (L := Ω) ω x)⁻¹ ∈ H := by
  let _ : (omegaGroupLang Ω).Structure G := omegaGroupStructureOfGroup Ω G
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc x a ha ↦ (eval_omegaGroupOpTerm33 Ω G ω j x ![a]) ▸
      hc x ![a] (fun r : Fin 1 ↦ by fin_cases r; exact ha),
    fun hop (x : Fin k → G) (y : Fin 1 → G) hy ↦
      (eval_omegaGroupOpTerm33 Ω G ω j x y).symm ▸ hop x (hy (0 : Fin 1))⟩

/-- Ideal-determining term set `(3.2) ∪ (3.3)` for `Ω-Grp` (lines 447–451). -/
def omegaGroupTermSet33 (Ω : Language.{0, 0}) : Set (omegaGroupLang Ω).SplitTerm :=
  (mapSplitTerm (LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω) '' groupIdealTermSet32) ∪
    {t | ∃ (k : ℕ) (ω : Ω.Functions k) (j : Fin k), t = omegaGroupOpTerm33 Ω ω j}
theorem omegaGroupTermSet33_def (Ω : Language.{0, 0}) :
    omegaGroupTermSet33 Ω =
      (mapSplitTerm (LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω) '' groupIdealTermSet32) ∪
        {t | ∃ (k : ℕ) (ω : Ω.Functions k) (j : Fin k), t = omegaGroupOpTerm33 Ω ω j} := by rfl
@[simp, grind =] theorem mem_omegaGroupTermSet33_iff {Ω : Language.{0, 0}}
    {t : (omegaGroupLang Ω).SplitTerm} :
    t ∈ omegaGroupTermSet33 Ω ↔
      t ∈ mapSplitTerm (LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω) '' groupIdealTermSet32 ∨
        ∃ (k : ℕ) (ω : Ω.Functions k) (j : Fin k), t = omegaGroupOpTerm33 Ω ω j := Iff.rfl

theorem omegaGroupTermSet33_eq_union_extSingleThetaTerms (Ω : Language.{0, 0}) :
    omegaGroupTermSet33 Ω =
      (mapSplitTerm (LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω) '' groupIdealTermSet32) ∪
        extSingleThetaTerms (LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω)
          groupUrsiniTerms := by
  rw [omegaGroupTermSet33_def]; congr 1; ext t; rw [mem_extSingleThetaTerms_iff]
  refine ⟨fun ⟨k, ω, j, ht⟩ ↦ ⟨k, (LHom.sumInr : Ω →ᴸ omegaGroupLang Ω).onFunction ω,
      fun ⟨_, h⟩ ↦ Sum.inl_ne_inr h, omegaGroupUrsiniIdx Ω, j, ht⟩,
    fun ⟨k, f', hf', i, j, ht⟩ ↦ ?_⟩
  cases f' with
  | inl f => exact False.elim (hf' ⟨f, rfl⟩)
  | inr ω => rw [eq_omegaGroupUrsiniIdx i] at ht; exact ⟨k, ω, j, ht⟩

/-- **Ideal-Determining Term Set `(3.2) ∪ (3.3)` for `Ω-Grp`** (lines 447–451), proved directly via
Corollary 2.9(b) (`determinesIdeals_extension_singleTheta`). -/
theorem determinesIdeals_omegaGroupTermSet33 (Ω : Language.{0, 0}) :
    Variety.DeterminesIdeals.{0, 0, w} (omegaGroupVariety Ω) (omegaGroupUrsiniTerms Ω).zero
      (omegaGroupTermSet33 Ω) := by
  rw [omegaGroupTermSet33_eq_union_extSingleThetaTerms]
  exact determinesIdeals_extension_singleTheta (isVarietyExtension_omegaGroupVariety Ω)
    groupVariety_satisfiesUrsiniTerms determinesIdeals_groupIdealTermSet32

/-- Higgins's permuted operator split term `(3.4)` (Higgins 1956, line 453):
`(ω(x₁, …, xₖ))⁻¹ * ω(x₁, …, y₀ * xⱼ, …, xₖ)`. -/
@[expose] def omegaGroupHigginsTerm34 (Ω : Language.{0, 0}) {k : ℕ} (ω : Ω.Functions k)
    (j : Fin k) : (omegaGroupLang Ω).SplitTerm :=
  let mulSym := (LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω).onFunction
    TauCeti.Group.mulFunc
  let invSym := (LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω).onFunction
    TauCeti.Group.invFunc
  let ωSym := (LHom.sumInr : Ω →ᴸ omegaGroupLang Ω).onFunction ω
  ⟨k, 1, Term.func mulSym
    ![Term.func invSym ![Term.func ωSym (fun r ↦ Term.var (Sum.inl r))],
      Term.func ωSym (Function.update (fun r : Fin k ↦ Term.var (Sum.inl r)) j
        (Term.func mulSym ![Term.var (Sum.inr 0), Term.var (Sum.inl j)]))]⟩
theorem omegaGroupHigginsTerm34_def (Ω : Language.{0, 0}) {k : ℕ} (ω : Ω.Functions k)
    (j : Fin k) : omegaGroupHigginsTerm34 Ω ω j =
      ⟨k, 1, Term.func ((LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω).onFunction
          TauCeti.Group.mulFunc)
        ![Term.func ((LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω).onFunction
              TauCeti.Group.invFunc)
            ![Term.func ((LHom.sumInr : Ω →ᴸ omegaGroupLang Ω).onFunction ω)
                (fun r ↦ Term.var (Sum.inl r))],
          Term.func ((LHom.sumInr : Ω →ᴸ omegaGroupLang Ω).onFunction ω)
            (Function.update (fun r : Fin k ↦ Term.var (Sum.inl r)) j
              (Term.func ((LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω).onFunction
                  TauCeti.Group.mulFunc)
                ![Term.var (Sum.inr 0), Term.var (Sum.inl j)]))]⟩ := rfl
@[simp, grind =] theorem omegaGroupHigginsTerm34_paramArity (Ω : Language.{0, 0}) {k : ℕ}
    (ω : Ω.Functions k) (j : Fin k) : (omegaGroupHigginsTerm34 Ω ω j).paramArity = k := rfl
@[simp, grind =] theorem omegaGroupHigginsTerm34_idealArity (Ω : Language.{0, 0}) {k : ℕ}
    (ω : Ω.Functions k) (j : Fin k) : (omegaGroupHigginsTerm34 Ω ω j).idealArity = 1 := rfl

@[simp] theorem eval_omegaGroupHigginsTerm34 (Ω : Language.{0, 0}) (G : Type w)
    [Group G] [Ω.Structure G] {k : ℕ} (ω : Ω.Functions k) (j : Fin k)
    (x : Fin k → G) (y : Fin 1 → G) :
    @SplitTerm.eval (omegaGroupLang Ω) G (omegaGroupStructureOfGroup Ω G)
      (omegaGroupHigginsTerm34 Ω ω j) x y =
      (Structure.funMap (L := Ω) ω x)⁻¹ *
        Structure.funMap (L := Ω) ω (Function.update x j (y 0 * x j)) := by
  let _ : (omegaGroupLang Ω).Structure G := omegaGroupStructureOfGroup Ω G
  let mulSym := (LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω).onFunction
    TauCeti.Group.mulFunc
  let invSym := (LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω).onFunction
    TauCeti.Group.invFunc
  let ωSym := (LHom.sumInr : Ω →ᴸ omegaGroupLang Ω).onFunction ω
  refine (SplitTerm.eval_def (omegaGroupHigginsTerm34 Ω ω j) x y).trans ?_
  change (Term.func mulSym
    ![Term.func invSym ![Term.func ωSym (fun r ↦ Term.var (Sum.inl r))],
      Term.func ωSym (Function.update (fun r : Fin k ↦ Term.var (Sum.inl r)) j
        (Term.func mulSym ![Term.var (Sum.inr 0), Term.var (Sum.inl j)]))] :
    (omegaGroupLang Ω).Term (Fin k ⊕ Fin 1)).realize (Sum.elim x y) = _
  simp only [Term.realize_func, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mulSym, invSym, ωSym, omegaGroupStructureOfGroup_funMap_inl,
    omegaGroupStructureOfGroup_funMap_inr, TauCeti.Group.funMap_mul, TauCeti.Group.funMap_inv,
    Term.realize_var, Sum.elim_inl]
  congr 2; funext r; by_cases hr : r = j
  · subst hr
    simp only [Function.update_self, Term.realize_func, omegaGroupStructureOfGroup_funMap_inl,
      TauCeti.Group.funMap_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Term.realize_var, Sum.elim_inr, Sum.elim_inl]
  · simp only [Function.update_of_ne hr, Term.realize_var, Sum.elim_inl]

@[simp] theorem closedSet_omegaGroupHigginsTerm34_iff (Ω : Language.{0, 0}) (G : Type w)
    [Group G] [Ω.Structure G] {k : ℕ} (ω : Ω.Functions k) (j : Fin k) (H : Set G) :
    @SplitTerm.ClosedSet (omegaGroupLang Ω) G (omegaGroupStructureOfGroup Ω G)
      (omegaGroupHigginsTerm34 Ω ω j) H ↔
      ∀ (x : Fin k → G) ⦃a : G⦄, a ∈ H →
        (Structure.funMap (L := Ω) ω x)⁻¹ *
          Structure.funMap (L := Ω) ω (Function.update x j (a * x j)) ∈ H := by
  let _ : (omegaGroupLang Ω).Structure G := omegaGroupStructureOfGroup Ω G
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc x a ha ↦ (eval_omegaGroupHigginsTerm34 Ω G ω j x ![a]) ▸
      hc x ![a] (fun r : Fin 1 ↦ by fin_cases r; exact ha),
    fun hop (x : Fin k → G) (y : Fin 1 → G) hy ↦
      (eval_omegaGroupHigginsTerm34 Ω G ω j x y).symm ▸ hop x (hy (0 : Fin 1))⟩

/-- Higgins's ideal-determining term set `(3.2) ∪ (3.4)` for `Ω-Grp` (lines 451–454). -/
def omegaGroupHigginsTermSet34 (Ω : Language.{0, 0}) : Set (omegaGroupLang Ω).SplitTerm :=
  (mapSplitTerm (LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω) '' groupIdealTermSet32) ∪
    {t | ∃ (k : ℕ) (ω : Ω.Functions k) (j : Fin k), t = omegaGroupHigginsTerm34 Ω ω j}
theorem omegaGroupHigginsTermSet34_def (Ω : Language.{0, 0}) :
    omegaGroupHigginsTermSet34 Ω =
      (mapSplitTerm (LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω) '' groupIdealTermSet32) ∪
        {t | ∃ (k : ℕ) (ω : Ω.Functions k) (j : Fin k), t = omegaGroupHigginsTerm34 Ω ω j} := by
  rfl
@[simp, grind =] theorem mem_omegaGroupHigginsTermSet34_iff {Ω : Language.{0, 0}}
    {t : (omegaGroupLang Ω).SplitTerm} :
    t ∈ omegaGroupHigginsTermSet34 Ω ↔
      t ∈ mapSplitTerm (LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω) '' groupIdealTermSet32 ∨
        ∃ (k : ℕ) (ω : Ω.Functions k) (j : Fin k), t = omegaGroupHigginsTerm34 Ω ω j := Iff.rfl

/-- Every Higgins permuted operator term `(3.4)` is a `1`-ideal term of `omegaGroupVariety Ω`. -/
theorem isIdealTerm_omegaGroupHigginsTerm34 (Ω : Language.{0, 0}) {k : ℕ} (ω : Ω.Functions k)
    (j : Fin k) :
    (omegaGroupVariety Ω).IsIdealTerm (omegaGroupUrsiniTerms Ω).zero
      (omegaGroupHigginsTerm34 Ω ω j) := by
  rw [Variety.isIdealTerm_iff]
  intro A _ hA
  obtain ⟨inst, instΩ, hstr⟩ := exists_group_of_models_omegaGroupVariety hA
  subst hstr; let _ : Group A := inst; let _ : Ω.Structure A := instΩ
  let _ : (omegaGroupLang Ω).Structure A := omegaGroupStructureOfGroup Ω A
  have hc : closedEval (omegaGroupUrsiniTerms Ω).zero A = 1 := by
    rw [← UrsiniTerms.evalZero_def, omegaGroupUrsiniTerms_evalZero]
  refine (SplitTerm.isIdealTermIn_iff _ _ A).mpr fun (x : Fin k → A) ↦
    (eval_omegaGroupHigginsTerm34 Ω A ω j x _).trans ?_
  rw [hc, one_mul, Function.update_eq_self, inv_mul_cancel]

/-- **Higgins's Ideal-Determining Term Set `(3.2) ∪ (3.4)` for `Ω-Grp`** (lines 451–454). -/
theorem determinesIdeals_omegaGroupHigginsTermSet34 (Ω : Language.{0, 0}) :
    Variety.DeterminesIdeals.{0, 0, w} (omegaGroupVariety Ω) (omegaGroupUrsiniTerms Ω).zero
      (omegaGroupHigginsTermSet34 Ω) := by
  have hIdeal : ∀ t ∈ omegaGroupHigginsTermSet34 Ω,
      (omegaGroupVariety Ω).IsIdealTerm (omegaGroupUrsiniTerms Ω).zero t := by
    rintro _ (⟨t₀, ht₀, rfl⟩ | ⟨_, ω, j, rfl⟩)
    · exact (isVarietyExtension_omegaGroupVariety Ω).isIdealTerm_mapSplitTerm
        (isIdealTerm_of_mem_groupIdealTermSet32 ht₀)
    · exact isIdealTerm_omegaGroupHigginsTerm34 Ω ω j
  rw [Variety.determinesIdeals_iff]
  refine ⟨hIdeal, fun A _ hA H hne ↦
    ⟨fun h34 ↦ ?_, fun hH _ ht ↦ hH.closed (hIdeal _ ht)⟩⟩
  rw [(determinesIdeals_omegaGroupTermSet33 Ω).isZeroIdeal_iff hA hne]
  obtain ⟨inst, instΩ, hstr⟩ := exists_group_of_models_omegaGroupVariety hA
  subst hstr; let _ : Group A := inst; let _ : Ω.Structure A := instΩ
  let _ : (omegaGroupLang Ω).Structure A := omegaGroupStructureOfGroup Ω A
  have hconj_closed : (mapSplitTerm (LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω)
      groupConjIdealTerm).ClosedSet H :=
    h34 _ (Or.inl ⟨groupConjIdealTerm,
      mem_groupIdealTermSet32_iff.mpr (Or.inr (Or.inl rfl)), rfl⟩)
  rw [closedSet_mapSplitTerm_iff, omegaGroupStructureOfGroup_reduct_inl,
    closedSet_groupConjIdealTerm_iff] at hconj_closed
  rintro _ (⟨t₀, ht₀, rfl⟩ | ⟨k, ω, j, rfl⟩)
  · exact h34 _ (Or.inl ⟨t₀, ht₀, rfl⟩)
  · rw [closedSet_omegaGroupOpTerm33_iff]
    intro x a ha
    have hhig := (closedSet_omegaGroupHigginsTerm34_iff Ω A ω j H).mp
      (h34 _ (Or.inr ⟨k, ω, j, rfl⟩)) x ha
    have hconj := hconj_closed (Structure.funMap (L := Ω) ω x) hhig
    have heq : Structure.funMap (L := Ω) ω x *
        ((Structure.funMap (L := Ω) ω x)⁻¹ *
          Structure.funMap (L := Ω) ω (Function.update x j (a * x j))) *
        (Structure.funMap (L := Ω) ω x)⁻¹ =
        Structure.funMap (L := Ω) ω (Function.update x j (a * x j)) *
          (Structure.funMap (L := Ω) ω x)⁻¹ := by group
    rwa [heq] at hconj

/-- In any `Ω`-group `G`, `H : Set G` is a `1`-ideal in `omegaGroupVariety Ω` iff `H` is the
carrier of a normal subgroup `N : Subgroup G` satisfying operator coset stability `(3.3)`. -/
theorem isZeroIdeal_omegaGroupVariety_iff_exists_normal_subgroup (Ω : Language.{0, 0})
    (G : Type w) [Group G] [Ω.Structure G] (H : Set G) :
    @Variety.IsZeroIdeal (omegaGroupLang Ω) G (omegaGroupStructureOfGroup Ω G)
      (omegaGroupVariety Ω) (omegaGroupUrsiniTerms Ω).zero H ↔
      ∃ N : Subgroup G, N.Normal ∧ (N : Set G) = H ∧
        ∀ ⦃k : ℕ⦄ (ω : Ω.Functions k) (j : Fin k) (x : Fin k → G) ⦃a : G⦄, a ∈ N →
          Structure.funMap (L := Ω) ω (Function.update x j (a * x j)) *
            (Structure.funMap (L := Ω) ω x)⁻¹ ∈ N := by
  let _ : (omegaGroupLang Ω).Structure G := omegaGroupStructureOfGroup Ω G
  have h13 : (omegaGroupVariety Ω).IsZeroIdeal (omegaGroupUrsiniTerms Ω).zero H ↔
      @Variety.IsZeroIdeal Language.group G
        ((LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω).reduct G)
        groupVariety groupUrsiniTerms.zero H ∧
        ∀ ⦃k : ℕ⦄ (f' : (omegaGroupLang Ω).Functions k),
          f' ∉ Set.range (@LHom.onFunction Language.group (omegaGroupLang Ω) LHom.sumInl k) →
            AlphaOpSingleThetaSub (omegaGroupUrsiniTerms Ω) (Structure.funMap f') H :=
    (isZeroIdeal_extension_tfae (isVarietyExtension_omegaGroupVariety Ω)
      groupVariety_satisfiesUrsiniTerms (models_omegaGroupVariety_of_group Ω G) H).out 1 3
  rw [h13, omegaGroupStructureOfGroup_reduct_inl,
    isZeroIdeal_groupVariety_iff_exists_normal_subgroup]
  refine ⟨fun ⟨⟨N, hN, hset⟩, hop⟩ ↦ ⟨N, hN, hset, fun k ω j x a ha ↦ ?_⟩,
    fun ⟨N, hN, hset, hop⟩ ↦ ⟨⟨N, hN, hset⟩, fun k f' hf' ↦ ?_⟩⟩
  · subst hset
    let ωSym := (LHom.sumInr : Ω →ᴸ omegaGroupLang Ω).onFunction ω
    have hnot : ωSym ∉
        Set.range (@LHom.onFunction Language.group (omegaGroupLang Ω) LHom.sumInl k) :=
      fun ⟨_, h⟩ ↦ Sum.inl_ne_inr h
    have hc := (forall_closedSet_alphaFunSingleThetaSplitTerm_iff (omegaGroupUrsiniTerms Ω)
      ωSym (N : Set G)).mpr (hop ωSym hnot) (omegaGroupUrsiniIdx Ω) j
    exact (closedSet_omegaGroupOpTerm33_iff Ω G ω j (N : Set G)).mp hc x ha
  · subst hset
    cases f' with
    | inl f => exact False.elim (hf' ⟨f, rfl⟩)
    | inr ω =>
        refine (forall_closedSet_alphaFunSingleThetaSplitTerm_iff (omegaGroupUrsiniTerms Ω)
          ((LHom.sumInr : Ω →ᴸ omegaGroupLang Ω).onFunction ω) (N : Set G)).mp fun i j ↦ ?_
        rw [eq_omegaGroupUrsiniIdx i]
        exact (closedSet_omegaGroupOpTerm33_iff Ω G ω j (N : Set G)).mpr (hop ω j)

/-- General unary distributive term specialization (lines 456–458): for any unary term
`τ : (omegaGroupLang Ω).Term (Fin 1)` distributing over group multiplication in `G`, the
single-coordinate coset split term of `τ` evaluates to `τ(y₀)`. -/
theorem eval_omegaGroupSingleTheta_unary_distrib (Ω : Language.{0, 0}) (G : Type w)
    [Group G] [Ω.Structure G] (τ : (omegaGroupLang Ω).Term (Fin 1))
    (hdist : ∀ a b : G,
      @Term.realize (omegaGroupLang Ω) G (omegaGroupStructureOfGroup Ω G) _ ![a * b] τ =
        @Term.realize (omegaGroupLang Ω) G (omegaGroupStructureOfGroup Ω G) _ ![a] τ *
          @Term.realize (omegaGroupLang Ω) G (omegaGroupStructureOfGroup Ω G) _ ![b] τ)
    (x : Fin 1 → G) (y : Fin 1 → G) :
    @SplitTerm.eval (omegaGroupLang Ω) G (omegaGroupStructureOfGroup Ω G)
      (alphaTermSingleThetaSplitTerm (omegaGroupUrsiniTerms Ω) τ (omegaGroupUrsiniIdx Ω) 0) x y =
      @Term.realize (omegaGroupLang Ω) G (omegaGroupStructureOfGroup Ω G) _ ![y 0] τ := by
  let _ : (omegaGroupLang Ω).Structure G := omegaGroupStructureOfGroup Ω G
  have hθ : (omegaGroupUrsiniTerms Ω).evalTheta y (x 0) = y 0 * x 0 :=
    omegaGroupUrsiniTerms_evalTheta Ω G y (x 0)
  refine (eval_alphaTermSingleThetaSplitTerm (omegaGroupUrsiniTerms Ω)
    τ (omegaGroupUrsiniIdx Ω) 0 x y).trans ?_
  refine (congrArg (fun z ↦ (omegaGroupUrsiniTerms Ω).evalAlpha (omegaGroupUrsiniIdx Ω)
    (τ.realize (Function.update x 0 z)) (τ.realize x)) hθ).trans ?_
  rw [omegaGroupUrsiniTerms_evalAlpha]
  have hupd : Function.update x 0 (y 0 * x 0) = ![y 0 * x 0] := by funext r; fin_cases r; rfl
  have hx : x = ![x 0] := by funext r; fin_cases r; rfl
  rw [hupd, hdist (y 0) (x 0)]; nth_rw 2 [hx]; exact mul_inv_cancel_right _ _

/-- **Unary Distributive Operator Specialization of `(3.3)`** (lines 456–458): when a unary
operator `ω : Ω.Functions 1` distributes over group multiplication (`ω(a * b) = ω(a) * ω(b)`),
term `(3.3)` evaluates to `ω(y₀)`. -/
theorem eval_omegaGroupOpTerm33_unary_distrib (Ω : Language.{0, 0}) (G : Type w)
    [Group G] [Ω.Structure G] (ω : Ω.Functions 1)
    (hdist : ∀ a b : G,
      Structure.funMap (L := Ω) ω ![a * b] =
        Structure.funMap (L := Ω) ω ![a] * Structure.funMap (L := Ω) ω ![b])
    (x : Fin 1 → G) (y : Fin 1 → G) :
    @SplitTerm.eval (omegaGroupLang Ω) G (omegaGroupStructureOfGroup Ω G)
      (omegaGroupOpTerm33 Ω ω 0) x y = Structure.funMap (L := Ω) ω ![y 0] := by
  refine (eval_omegaGroupOpTerm33 Ω G ω 0 x y).trans ?_
  have hupd : Function.update x 0 (y 0 * x 0) = ![y 0 * x 0] := by funext r; fin_cases r; rfl
  have hx : x = ![x 0] := by funext r; fin_cases r; rfl
  rw [hupd, hdist (y 0) (x 0)]; nth_rw 2 [hx]; exact mul_inv_cancel_right _ _

/-- Reduct-form unary distributive operator specialization of `(3.3)` on any `omegaGroupLang Ω`
structure whose `Language.group`-reduct is `TauCeti.Group.structureOfGroup M`. -/
theorem eval_omegaGroupOpTerm33_unary_distrib_of_reduct (Ω : Language.{0, 0}) (M : Type w)
    [Group M] [(omegaGroupLang Ω).Structure M]
    (hred : (LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω).reduct M =
      TauCeti.Group.structureOfGroup M)
    (ω : Ω.Functions 1)
    (hdist : ∀ a b : M,
      Structure.funMap ((LHom.sumInr : Ω →ᴸ omegaGroupLang Ω).onFunction ω) ![a * b] =
        Structure.funMap ((LHom.sumInr : Ω →ᴸ omegaGroupLang Ω).onFunction ω) ![a] *
          Structure.funMap ((LHom.sumInr : Ω →ᴸ omegaGroupLang Ω).onFunction ω) ![b])
    (x : Fin 1 → M) (y : Fin 1 → M) :
    (omegaGroupOpTerm33 Ω ω 0).eval x y =
      Structure.funMap ((LHom.sumInr : Ω →ᴸ omegaGroupLang Ω).onFunction ω) ![y 0] := by
  let ωSym := (LHom.sumInr : Ω →ᴸ omegaGroupLang Ω).onFunction ω
  have hθ : (omegaGroupUrsiniTerms Ω).evalTheta y (x 0) = y 0 * x 0 := by
    refine (evalTheta_mapUrsiniTerms (LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω)
      groupUrsiniTerms y (x 0)).trans ?_
    rw [hred]
    exact (groupUrsiniTerms_evalTheta M y (x 0)).trans (congrArg (· * x 0) (apply_groupUrsiniIdx y))
  have hα (a b : M) : (omegaGroupUrsiniTerms Ω).evalAlpha (omegaGroupUrsiniIdx Ω) a b =
      a * b⁻¹ := by
    refine (evalAlpha_mapUrsiniTerms (LHom.sumInl : Language.group →ᴸ omegaGroupLang Ω)
      groupUrsiniTerms (omegaGroupUrsiniIdx Ω) a b).trans ?_
    rw [hred]; exact groupUrsiniTerms_evalAlpha M (omegaGroupUrsiniIdx Ω) a b
  refine (eval_alphaFunSingleThetaSplitTerm (omegaGroupUrsiniTerms Ω)
    ωSym (omegaGroupUrsiniIdx Ω) 0 x y).trans ?_
  refine (congrArg (fun z ↦ (omegaGroupUrsiniTerms Ω).evalAlpha (omegaGroupUrsiniIdx Ω)
    (Structure.funMap ωSym (Function.update x 0 z)) (Structure.funMap ωSym x)) hθ).trans
    ((hα _ _).trans ?_)
  have hupd : Function.update x 0 (y 0 * x 0) = ![y 0 * x 0] := by funext r; fin_cases r; rfl
  have hx : x = ![x 0] := by funext r; fin_cases r; rfl
  rw [hupd, hdist (y 0) (x 0)]; nth_rw 2 [hx]; exact mul_inv_cancel_right _ _

/-- For a unary distributive operator `ω : Ω.Functions 1`, closure of `H : Set G` under `(3.3)` is
equivalent to closure of `H` under `ω(y)`. -/
theorem closedSet_omegaGroupOpTerm33_unary_distrib_iff (Ω : Language.{0, 0}) (G : Type w)
    [Group G] [Ω.Structure G] (ω : Ω.Functions 1)
    (hdist : ∀ a b : G,
      Structure.funMap (L := Ω) ω ![a * b] =
        Structure.funMap (L := Ω) ω ![a] * Structure.funMap (L := Ω) ω ![b])
    (H : Set G) :
    @SplitTerm.ClosedSet (omegaGroupLang Ω) G (omegaGroupStructureOfGroup Ω G)
      (omegaGroupOpTerm33 Ω ω 0) H ↔
      ∀ ⦃a : G⦄, a ∈ H → Structure.funMap (L := Ω) ω ![a] ∈ H := by
  let _ : (omegaGroupLang Ω).Structure G := omegaGroupStructureOfGroup Ω G
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc a ha ↦ (eval_omegaGroupOpTerm33_unary_distrib Ω G ω hdist ![1] ![a]) ▸
      hc ![1] ![a] (fun r : Fin 1 ↦ by fin_cases r; exact ha),
    fun hω (x : Fin 1 → G) (y : Fin 1 → G) hy ↦
      (eval_omegaGroupOpTerm33_unary_distrib Ω G ω hdist x y).symm ▸ hω (hy (0 : Fin 1))⟩

end OmegaGroupExamples

end Papers.arxiv_2103_01561
