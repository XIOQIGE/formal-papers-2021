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

public import Papers.arxiv_2101_06576.OreSpecialization
public import Papers.arxiv_2101_06576.PowerSeriesODE

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Derivation.Wronskian.Basic

/-!
# Linearly Differentially Closed Extensions and the Taylor Tower Model

This module introduces the differential-closure class `LinearlyDiffClosed k n U` capturing the
three universal differential extension properties used in Section 4 of
`main.tex` (`arXiv:2101.06576`):
- **(U1)** Every nonzero operator `P ∈ K⟨∂_t⟩` has `ord(P)` `C_t`-linearly independent solutions
  in `U` (`main.tex:495`, Singer Corollary 1.2.12).
- **(U2)** Every integrable first-order linear system `∂_{x_l}(Y) = A_l Y`, `∂_t(Y) = 0` with
  `A_l ∈ Mat_d(C_t)` has an invertible solution matrix `G ∈ GL_d(U)` (`main.tex:515-517`).
- **(U3)** Every nonzero operator `Q ∈ K⟨∂_t⟩` acts surjectively on `U` (`main.tex:753`).

We prove unconditionally (using only standard Lean axioms) that for every characteristic-zero
field `k` and every `n : ℕ`, the iterated formal power-series colimit `TaylorTower k n` is a
differential extension of `K = k(t, x₁, …, xₙ)` satisfying `LinearlyDiffClosed k n`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06576

open TauCeti

section LinearlyDiffClosedClass

/-- The derivation `∂_t` on `U` viewed as a `C_t`-derivation, for Wronskian criteria over `C_t`. -/
def extDerivTConst (k : Type*) [Field k] (n : ℕ) (U : Type*) [Field U] [Algebra k U]
    [Algebra (ParamRatFunc k n) U] [IsScalarTower k (ParamRatFunc k n) U]
    [DiffExtension k n U] : Derivation (constT k n U) U U where
  toFun := extDerivT k n U
  map_add' := map_add _
  map_smul' c x := by
    change extDerivT k n U ((c : U) * x) = (c : U) * extDerivT k n U x
    rw [Derivation.leibniz, (mem_constT_iff k n U _).mp c.prop, smul_zero, add_zero, smul_eq_mul]
  map_one_eq_zero' := Derivation.map_one_eq_zero _
  leibniz' := (extDerivT k n U).leibniz

theorem extDerivTConst_apply (k : Type*) [Field k] (n : ℕ) (U : Type*) [Field U] [Algebra k U]
    [Algebra (ParamRatFunc k n) U] [IsScalarTower k (ParamRatFunc k n) U]
    [DiffExtension k n U] (u : U) :
    extDerivTConst k n U u = extDerivT k n U u := by rfl

theorem extDerivTConst_iterate (k : Type*) [Field k] (n : ℕ) (U : Type*) [Field U] [Algebra k U]
    [Algebra (ParamRatFunc k n) U] [IsScalarTower k (ParamRatFunc k n) U]
    [DiffExtension k n U] (m : ℕ) (u : U) :
    (extDerivTConst k n U : U → U)^[m] u = (extDerivT k n U : U → U)^[m] u := by rfl

theorem extDerivTConst_const (k : Type*) [Field k] (n : ℕ) (U : Type*) [Field U] [Algebra k U]
    [Algebra (ParamRatFunc k n) U] [IsScalarTower k (ParamRatFunc k n) U]
    [DiffExtension k n U] (y : U) (hy : extDerivTConst k n U y = 0) :
    ∃ a : constT k n U, algebraMap (constT k n U) U a = y :=
  ⟨⟨y, (mem_constT_iff k n U y).mpr (by rw [← extDerivTConst_apply]; exact hy)⟩, rfl⟩

/-- A differential extension `U` of `K = k(t, x₁, …, xₙ)` satisfying the three linear
differential-closure axioms `(U1)`–`(U3)` used throughout Section 4 of `arXiv:2101.06576`. -/
class LinearlyDiffClosed (k : Type*) [Field k] [CharZero k] (n : ℕ)
    (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
    [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U] : Prop where
  /-- **(U1)**: Every nonzero `P ∈ K⟨∂_t⟩` has `ord(P)` `C_t`-linearly independent solutions. -/
  exists_sol_basis :
    ∀ (P : DiffOpK k n), P ≠ 0 →
      ∃ v : Fin (opDeg k (ParamRatFunc k n) P) → U,
        (∀ i, diffOpKApply k n U P (v i) = 0) ∧ LinearIndependent (constT k n U) v
  /-- **(U2)**: Every integrable first-order linear matrix system `∂_{x_l}(Y) = A_l Y`,
  `∂_t(Y) = 0` with `A_l ∈ Mat_d(C_t)` has an invertible solution `G ∈ GL_d(U)`. -/
  exists_integrable_matrix_sol :
    ∀ (d : ℕ) (A : Fin n → Matrix (Fin d) (Fin d) U),
      (∀ (l : Fin n) (r c : Fin d), extDerivT k n U (A l r c) = 0) →
      (∀ (i j : Fin n) (r c : Fin d),
        extDerivX k n U i (A j r c) - extDerivX k n U j (A i r c) =
          (A i * A j - A j * A i) r c) →
      ∃ G : Matrix (Fin d) (Fin d) U,
        G.det ≠ 0 ∧
        (∀ r c : Fin d, extDerivT k n U (G r c) = 0) ∧
        (∀ (l : Fin n) (r c : Fin d), extDerivX k n U l (G r c) = (A l * G) r c)
  /-- **(U3)**: Every nonzero `Q ∈ K⟨∂_t⟩` acts surjectively on `U`. -/
  surjective_diffOpKApply :
    ∀ (Q : DiffOpK k n), Q ≠ 0 → ∀ g : U, ∃ f : U, diffOpKApply k n U Q f = g

end LinearlyDiffClosedClass

section StagePkgDef

universe u

/-- Cyclic schedule of variables `none, some 0, …, some (n - 1)` of period `n + 1`. -/
@[expose] def varOfStep (n m : ℕ) : Option (Fin n) :=
  let r := m % (n + 1)
  have hlt : r < n + 1 := Nat.mod_lt m (Nat.succ_pos n)
  if h : r = 0 then none else some ⟨r - 1, by omega⟩

private lemma varOfStep_mul (n q : ℕ) : varOfStep n ((n + 1) * q) = none := by
  unfold varOfStep
  simp [Nat.mul_mod_right]

private lemma varOfStep_mul_add_succ (n q s : ℕ) (hs : s < n) :
    varOfStep n ((n + 1) * q + 1 + s) = some ⟨s, hs⟩ := by
  unfold varOfStep
  have hmod : ((n + 1) * q + 1 + s) % (n + 1) = s + 1 := by
    have h1 : (n + 1) * q + 1 + s = (s + 1) + (n + 1) * q := by omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hne : ((n + 1) * q + 1 + s) % (n + 1) ≠ 0 := by omega
  simp only [hne, ↓reduceDIte]
  congr 1
  apply Fin.ext
  dsimp only
  omega

/-- Bundled stage of the differential tower, keeping the carrier in the same universe as `k`. -/
structure StagePkg (k : Type u) [Field k] (n : ℕ) where
  /-- Underlying field carrier of the stage. -/
  carrier : Type u
  /-- Field structure on the stage carrier. -/
  field : Field carrier
  /-- `k`-algebra structure on the stage carrier. -/
  alg : Algebra k carrier
  /-- Family of derivations `∂_t, ∂_{x₁}, …, ∂_{xₙ}` on the stage carrier. -/
  deriv : Option (Fin n) → Derivation k carrier carrier
  /-- Pairwise commutativity of the stage derivations. -/
  comm : ∀ u w a, deriv u (deriv w a) = deriv w (deriv u a)

/-- One extension step of the differential tower, adjoining formal Laurent series in `v`. -/
@[expose] def stepStagePkg {k : Type u} [Field k] {n : ℕ} (S : StagePkg k n)
    (v : Option (Fin n)) : StagePkg k n :=
  let _ := S.field
  let _ := S.alg
  { carrier := FractionRing (PowerSeries S.carrier)
    field := inferInstance
    alg := inferInstance
    deriv := fracDeriv S.deriv v
    comm := fracDeriv_comm S.deriv S.comm v }

/-- The `m`-th bundled stage of the iterated formal power-series differential tower over `K`. -/
@[expose] def stagePkg (k : Type u) [Field k] (n : ℕ) : ℕ → StagePkg k n
  | 0 =>
    { carrier := ParamRatFunc k n
      field := inferInstance
      alg := inferInstance
      deriv := paramDeriv k n
      comm := paramDeriv_comm k n }
  | m + 1 => stepStagePkg (stagePkg k n m) (varOfStep n m)

end StagePkgDef

section TaylorTowerDef

universe u

variable (k : Type u) [Field k] [CharZero k] (n : ℕ)

/-- Stage `m` of the iterated formal power-series tower over `K = k(t, x₁, …, xₙ)`. -/
abbrev StageType (m : ℕ) := (stagePkg k n m).carrier

instance instFieldStageType (m : ℕ) : Field (StageType k n m) :=
  (stagePkg k n m).field

instance instAlgebraStageType (m : ℕ) : Algebra k (StageType k n m) :=
  (stagePkg k n m).alg

/-- Commuting `k`-derivations on `StageType k n m`. -/
def stageDeriv (m : ℕ) :
    Option (Fin n) → Derivation k (StageType k n m) (StageType k n m) :=
  (stagePkg k n m).deriv

omit [CharZero k] in
private lemma stageDeriv_comm (m : ℕ) (u w : Option (Fin n)) (a : StageType k n m) :
    stageDeriv k n m u (stageDeriv k n m w a) = stageDeriv k n m w (stageDeriv k n m u a) :=
  (stagePkg k n m).comm u w a

/-- Canonical `k`-algebra inclusion `PowerSeries (StageType m) ↪ StageType (m + 1)`. -/
def psToNext (m : ℕ) : PowerSeries (StageType k n m) →ₐ[k] StageType k n (m + 1) :=
  IsScalarTower.toAlgHom k (PowerSeries (StageType k n m))
    (FractionRing (PowerSeries (StageType k n m)))

omit [CharZero k] in
private lemma psToNext_injective (m : ℕ) : Function.Injective (psToNext k n m) :=
  FaithfulSMul.algebraMap_injective (PowerSeries (StageType k n m))
    (FractionRing (PowerSeries (StageType k n m)))

omit [CharZero k] in
private lemma stageDeriv_succ_psToNext (m : ℕ) (w : Option (Fin n))
    (f : PowerSeries (StageType k n m)) :
    stageDeriv k n (m + 1) w (psToNext k n m f) =
      psToNext k n m (psDeriv (stageDeriv k n m) (varOfStep n m) w f) :=
  fracDeriv_algebraMap (stageDeriv k n m) (varOfStep n m) w f

/-- One-step `k`-algebra embedding `StageType m ↪ StageType (m + 1)`. -/
def stageStepEmb (m : ℕ) : StageType k n m →ₐ[k] StageType k n (m + 1) :=
  fracEmb (stageDeriv k n m) (varOfStep n m)

private lemma stageStepEmb_eq (m : ℕ) (a : StageType k n m) :
    stageStepEmb k n m a = psToNext k n m (taylorMap (stageDeriv k n m (varOfStep n m)) a) :=
  fracEmb_apply (stageDeriv k n m) (varOfStep n m) a

private lemma stageStepEmb_deriv (m : ℕ) (w : Option (Fin n)) (a : StageType k n m) :
    stageDeriv k n (m + 1) w (stageStepEmb k n m a) =
      stageStepEmb k n m (stageDeriv k n m w a) :=
  fracDeriv_fracEmb (stageDeriv k n m) (stageDeriv_comm k n m) (varOfStep n m) w a

/-- Transition `k`-algebra embedding `StageType m₁ ↪ StageType m₂` for `m₁ ≤ m₂`. -/
def stageEmb : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → StageType k n m₁ →ₐ[k] StageType k n m₂
  | m₁, 0, h => by
    have hm : m₁ = 0 := Nat.eq_zero_of_le_zero h
    subst hm
    exact AlgHom.id k (StageType k n 0)
  | m₁, m₂ + 1, h =>
    if heq : m₁ = m₂ + 1 then
      heq ▸ AlgHom.id k (StageType k n (m₂ + 1))
    else
      (stageStepEmb k n m₂).comp (stageEmb (by omega : m₁ ≤ m₂))

private lemma stageEmb_refl (m : ℕ) (a : StageType k n m) :
    stageEmb k n (le_refl m) a = a := by
  cases m with
  | zero => rfl
  | succ m =>
    unfold stageEmb
    simp

private lemma stageEmb_succ {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (a : StageType k n m₁) :
    stageEmb k n (Nat.le_succ_of_le h) a = stageStepEmb k n m₂ (stageEmb k n h a) := by
  have hne : m₁ ≠ m₂ + 1 := by omega
  conv_lhs => unfold stageEmb
  simp [hne]

private lemma stageEmb_trans {m₁ m₂ m₃ : ℕ} (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃)
    (a : StageType k n m₁) :
    stageEmb k n h₂₃ (stageEmb k n h₁₂ a) = stageEmb k n (le_trans h₁₂ h₂₃) a := by
  induction m₃ with
  | zero =>
    have hm2 : m₂ = 0 := Nat.eq_zero_of_le_zero h₂₃
    have hm1 : m₁ = 0 := Nat.eq_zero_of_le_zero (le_trans h₁₂ h₂₃)
    subst hm1 hm2
    simp [stageEmb_refl]
  | succ m₃ ih =>
    by_cases h2 : m₂ = m₃ + 1
    · subst h2
      rw [stageEmb_refl]
    · have h2le : m₂ ≤ m₃ := by omega
      rw [stageEmb_succ k n h2le, stageEmb_succ k n (le_trans h₁₂ h2le), ih h2le]

private lemma stageEmb_injective {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    Function.Injective (stageEmb k n h) :=
  (stageEmb k n h).toRingHom.injective

private lemma stageEmb_deriv {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (w : Option (Fin n))
    (a : StageType k n m₁) :
    stageDeriv k n m₂ w (stageEmb k n h a) = stageEmb k n h (stageDeriv k n m₁ w a) := by
  induction m₂ with
  | zero =>
    have hm1 : m₁ = 0 := Nat.eq_zero_of_le_zero h
    subst hm1
    simp [stageEmb_refl]
  | succ m₂ ih =>
    by_cases h1 : m₁ = m₂ + 1
    · subst h1
      simp [stageEmb_refl]
    · have hle : m₁ ≤ m₂ := by omega
      have hh : h = Nat.le_succ_of_le hle := rfl
      rw [hh, stageEmb_succ k n hle, stageEmb_succ k n hle, stageStepEmb_deriv, ih hle]

/-- Equivalence relation on `Σ m, StageType k n m` defining the sequential colimit. -/
def towerRel (x y : Σ m : ℕ, StageType k n m) : Prop :=
  stageEmb k n (le_max_left x.1 y.1) x.2 = stageEmb k n (le_max_right x.1 y.1) y.2

private lemma towerRel_iff_exists {x y : Σ m : ℕ, StageType k n m} :
    towerRel k n x y ↔
      ∃ (M : ℕ) (h₁ : x.1 ≤ M) (h₂ : y.1 ≤ M),
        stageEmb k n h₁ x.2 = stageEmb k n h₂ y.2 := by
  constructor
  · intro h
    exact ⟨max x.1 y.1, le_max_left _ _, le_max_right _ _, h⟩
  · rintro ⟨M, h₁, h₂, heq⟩
    have hle : max x.1 y.1 ≤ M := max_le h₁ h₂
    apply stageEmb_injective k n hle
    rw [stageEmb_trans, stageEmb_trans]
    exact heq

/-- Setoid defining the directed colimit `TaylorTower k n` across all tower stages. -/
def towerSetoid : Setoid (Σ m : ℕ, StageType k n m) where
  r := towerRel k n
  iseqv :=
    { refl := fun x ↦ by
        rw [towerRel_iff_exists]
        exact ⟨x.1, le_refl _, le_refl _, rfl⟩
      symm := fun h ↦ by
        rw [towerRel_iff_exists] at h ⊢
        rcases h with ⟨M, h₁, h₂, heq⟩
        exact ⟨M, h₂, h₁, heq.symm⟩
      trans := fun {x y z} hxy hyz ↦ by
        rw [towerRel_iff_exists] at hxy hyz ⊢
        rcases hxy with ⟨M₁, hx₁, hy₁, h₁⟩
        rcases hyz with ⟨M₂, hy₂, hz₂, h₂⟩
        let M := max M₁ M₂
        refine ⟨M, le_trans hx₁ (le_max_left _ _), le_trans hz₂ (le_max_right _ _), ?_⟩
        rw [← stageEmb_trans k n hx₁ (le_max_left M₁ M₂), h₁,
          stageEmb_trans k n hy₁ (le_max_left M₁ M₂),
          ← stageEmb_trans k n hy₂ (le_max_right M₁ M₂), h₂,
          stageEmb_trans k n hz₂ (le_max_right M₁ M₂)] }

/-- The sequential formal power-series colimit `TaylorTower k n`, an explicit unconditional model
of a linearly differentially closed extension of `K = k(t, x₁, …, xₙ)`. -/
def TaylorTower : Type u := Quotient (towerSetoid k n)

/-- Canonical inclusion of stage `m` into `TaylorTower k n`. -/
def toTower (m : ℕ) (a : StageType k n m) : TaylorTower k n :=
  Quotient.mk (towerSetoid k n) ⟨m, a⟩

private lemma toTower_eq_iff {m₁ m₂ : ℕ} {a₁ : StageType k n m₁} {a₂ : StageType k n m₂} :
    toTower k n m₁ a₁ = toTower k n m₂ a₂ ↔
      ∃ (M : ℕ) (h₁ : m₁ ≤ M) (h₂ : m₂ ≤ M),
        stageEmb k n h₁ a₁ = stageEmb k n h₂ a₂ := by
  change Quotient.mk (towerSetoid k n) ⟨m₁, a₁⟩ = Quotient.mk (towerSetoid k n) ⟨m₂, a₂⟩ ↔ _
  rw [Quotient.eq]
  exact towerRel_iff_exists k n

private lemma toTower_stageEmb {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (a : StageType k n m₁) :
    toTower k n m₂ (stageEmb k n h a) = toTower k n m₁ a := by
  rw [toTower_eq_iff]
  exact ⟨m₂, le_refl _, h, stageEmb_refl k n m₂ _⟩

theorem toTower_injective (m : ℕ) : Function.Injective (toTower k n m) := by
  intro a b h
  obtain ⟨M, h₁, h₂, heq⟩ := (toTower_eq_iff k n).mp h
  exact stageEmb_injective k n h₁ heq

/-- Addition on `TaylorTower k n` lifted from stagewise addition. -/
def towerAdd : TaylorTower k n → TaylorTower k n → TaylorTower k n :=
  Quotient.lift₂
    (fun x y ↦ toTower k n (max x.1 y.1)
      (stageEmb k n (le_max_left x.1 y.1) x.2 + stageEmb k n (le_max_right x.1 y.1) y.2))
    (fun x₁ y₁ x₂ y₂ hx hy ↦ by
      obtain ⟨Mx, hx₁, hx₂, heqx⟩ := (towerRel_iff_exists k n).mp hx
      obtain ⟨My, hy₁, hy₂, heqy⟩ := (towerRel_iff_exists k n).mp hy
      let M := max Mx My
      rw [toTower_eq_iff]
      refine ⟨M, max_le (le_trans hx₁ (le_max_left _ _)) (le_trans hy₁ (le_max_right _ _)),
        max_le (le_trans hx₂ (le_max_left _ _)) (le_trans hy₂ (le_max_right _ _)), ?_⟩
      simp only [map_add, stageEmb_trans]
      rw [← stageEmb_trans k n hx₁ (le_max_left Mx My), heqx, stageEmb_trans,
        ← stageEmb_trans k n hy₁ (le_max_right Mx My), heqy, stageEmb_trans])

/-- Multiplication on `TaylorTower k n` lifted from stagewise multiplication. -/
def towerMul : TaylorTower k n → TaylorTower k n → TaylorTower k n :=
  Quotient.lift₂
    (fun x y ↦ toTower k n (max x.1 y.1)
      (stageEmb k n (le_max_left x.1 y.1) x.2 * stageEmb k n (le_max_right x.1 y.1) y.2))
    (fun x₁ y₁ x₂ y₂ hx hy ↦ by
      obtain ⟨Mx, hx₁, hx₂, heqx⟩ := (towerRel_iff_exists k n).mp hx
      obtain ⟨My, hy₁, hy₂, heqy⟩ := (towerRel_iff_exists k n).mp hy
      let M := max Mx My
      rw [toTower_eq_iff]
      refine ⟨M, max_le (le_trans hx₁ (le_max_left _ _)) (le_trans hy₁ (le_max_right _ _)),
        max_le (le_trans hx₂ (le_max_left _ _)) (le_trans hy₂ (le_max_right _ _)), ?_⟩
      simp only [map_mul, stageEmb_trans]
      rw [← stageEmb_trans k n hx₁ (le_max_left Mx My), heqx, stageEmb_trans,
        ← stageEmb_trans k n hy₁ (le_max_right Mx My), heqy, stageEmb_trans])

/-- Negation on `TaylorTower k n` lifted from stagewise negation. -/
def towerNeg : TaylorTower k n → TaylorTower k n :=
  Quotient.lift (fun x ↦ toTower k n x.1 (-x.2)) (fun x y h ↦ by
    obtain ⟨M, hx, hy, heq⟩ := (towerRel_iff_exists k n).mp h
    rw [toTower_eq_iff]
    exact ⟨M, hx, hy, by rw [map_neg, map_neg, heq]⟩)

/-- Multiplicative inverse on `TaylorTower k n` lifted from stagewise inversion. -/
def towerInv : TaylorTower k n → TaylorTower k n :=
  Quotient.lift (fun x ↦ toTower k n x.1 x.2⁻¹) (fun x y h ↦ by
    obtain ⟨M, hx, hy, heq⟩ := (towerRel_iff_exists k n).mp h
    rw [toTower_eq_iff]
    exact ⟨M, hx, hy, by rw [map_inv₀, map_inv₀, heq]⟩)

private lemma toTower_add (m : ℕ) (a b : StageType k n m) :
    towerAdd k n (toTower k n m a) (toTower k n m b) = toTower k n m (a + b) := by
  change toTower k n (max m m) (stageEmb k n _ a + stageEmb k n _ b) = toTower k n m (a + b)
  rw [toTower_eq_iff]
  exact ⟨m, max_le (le_refl _) (le_refl _), le_refl _, by
    rw [map_add, stageEmb_trans, stageEmb_trans, stageEmb_refl, stageEmb_refl, stageEmb_refl]⟩

private lemma toTower_mul (m : ℕ) (a b : StageType k n m) :
    towerMul k n (toTower k n m a) (toTower k n m b) = toTower k n m (a * b) := by
  change toTower k n (max m m) (stageEmb k n _ a * stageEmb k n _ b) = toTower k n m (a * b)
  rw [toTower_eq_iff]
  exact ⟨m, max_le (le_refl _) (le_refl _), le_refl _, by
    rw [map_mul, stageEmb_trans, stageEmb_trans, stageEmb_refl, stageEmb_refl, stageEmb_refl]⟩

private lemma toTower_zero_eq (m : ℕ) :
    toTower k n m 0 = toTower k n 0 0 := by
  rw [toTower_eq_iff]
  exact ⟨m, le_refl _, Nat.zero_le m, by rw [stageEmb_refl, map_zero]⟩

private lemma toTower_one_eq (m : ℕ) :
    toTower k n m 1 = toTower k n 0 1 := by
  rw [toTower_eq_iff]
  exact ⟨m, le_refl _, Nat.zero_le m, by rw [stageEmb_refl, map_one]⟩

/-- Common-stage lifting for any finite family of elements in `TaylorTower k n`. -/
private lemma exists_common_stage {ι : Type*} [Finite ι] (f : ι → TaylorTower k n) :
    ∃ (m : ℕ) (g : ι → StageType k n m), ∀ i, toTower k n m (g i) = f i := by
  classical
  have := Fintype.ofFinite ι
  have hrep : ∀ i : ι, ∃ p : Σ m : ℕ, StageType k n m, toTower k n p.1 p.2 = f i := fun i ↦
    Quotient.exists_rep (f i)
  choose p hp using hrep
  let M : ℕ := Finset.univ.sup fun i ↦ (p i).1
  refine ⟨M, fun i ↦ stageEmb k n (Finset.le_sup (f := fun j ↦ (p j).1) (Finset.mem_univ i))
    (p i).2, fun i ↦ ?_⟩
  rw [toTower_stageEmb, hp i]

private lemma exists_common_stage2 (x y : TaylorTower k n) :
    ∃ (m : ℕ) (a b : StageType k n m), toTower k n m a = x ∧ toTower k n m b = y := by
  obtain ⟨⟨m₁, a₁⟩, rfl⟩ := Quotient.exists_rep x
  obtain ⟨⟨m₂, a₂⟩, rfl⟩ := Quotient.exists_rep y
  exact ⟨max m₁ m₂, stageEmb k n (le_max_left _ _) a₁, stageEmb k n (le_max_right _ _) a₂,
    toTower_stageEmb k n _ _, toTower_stageEmb k n _ _⟩

private lemma exists_common_stage3 (x y z : TaylorTower k n) :
    ∃ (m : ℕ) (a b c : StageType k n m),
      toTower k n m a = x ∧ toTower k n m b = y ∧ toTower k n m c = z := by
  obtain ⟨m₁, a, b, ha, hb⟩ := exists_common_stage2 k n x y
  obtain ⟨⟨m₂, c₀⟩, rfl⟩ := Quotient.exists_rep z
  refine ⟨max m₁ m₂, stageEmb k n (le_max_left _ _) a, stageEmb k n (le_max_left _ _) b,
    stageEmb k n (le_max_right _ _) c₀, ?_, ?_, ?_⟩
  · rw [toTower_stageEmb, ha]
  · rw [toTower_stageEmb, hb]
  · exact toTower_stageEmb k n _ _

instance instFieldTaylorTower : Field (TaylorTower k n) :=
  let _ : Zero (TaylorTower k n) := ⟨toTower k n 0 0⟩
  let _ : One (TaylorTower k n) := ⟨toTower k n 0 1⟩
  let _ : Add (TaylorTower k n) := ⟨towerAdd k n⟩
  let _ : Mul (TaylorTower k n) := ⟨towerMul k n⟩
  let _ : Neg (TaylorTower k n) := ⟨towerNeg k n⟩
  let ringInst : CommRing (TaylorTower k n) :=
    { add := towerAdd k n
      zero := toTower k n 0 0
      neg := towerNeg k n
      mul := towerMul k n
      one := toTower k n 0 1
      nsmul := nsmulRec
      zsmul := zsmulRec
      add_assoc := fun x y z ↦ by
        obtain ⟨m, a, b, c, rfl, rfl, rfl⟩ := exists_common_stage3 k n x y z
        change towerAdd k n (towerAdd k n _ _) _ = towerAdd k n _ (towerAdd k n _ _)
        simp only [toTower_add, add_assoc]
      zero_add := fun x ↦ by
        obtain ⟨⟨m, a⟩, rfl⟩ := Quotient.exists_rep x
        change towerAdd k n (toTower k n 0 0) (toTower k n m a) = toTower k n m a
        rw [← toTower_zero_eq k n m, toTower_add, zero_add]
      add_zero := fun x ↦ by
        obtain ⟨⟨m, a⟩, rfl⟩ := Quotient.exists_rep x
        change towerAdd k n (toTower k n m a) (toTower k n 0 0) = toTower k n m a
        rw [← toTower_zero_eq k n m, toTower_add, add_zero]
      neg_add_cancel := fun x ↦ by
        obtain ⟨⟨m, a⟩, rfl⟩ := Quotient.exists_rep x
        change towerAdd k n (toTower k n m (-a)) (toTower k n m a) = toTower k n 0 0
        rw [toTower_add, neg_add_cancel, toTower_zero_eq]
      add_comm := fun x y ↦ by
        obtain ⟨m, a, b, rfl, rfl⟩ := exists_common_stage2 k n x y
        change towerAdd k n _ _ = towerAdd k n _ _
        simp only [toTower_add, add_comm]
      mul_assoc := fun x y z ↦ by
        obtain ⟨m, a, b, c, rfl, rfl, rfl⟩ := exists_common_stage3 k n x y z
        change towerMul k n (towerMul k n _ _) _ = towerMul k n _ (towerMul k n _ _)
        simp only [toTower_mul, mul_assoc]
      one_mul := fun x ↦ by
        obtain ⟨⟨m, a⟩, rfl⟩ := Quotient.exists_rep x
        change towerMul k n (toTower k n 0 1) (toTower k n m a) = toTower k n m a
        rw [← toTower_one_eq k n m, toTower_mul, one_mul]
      mul_one := fun x ↦ by
        obtain ⟨⟨m, a⟩, rfl⟩ := Quotient.exists_rep x
        change towerMul k n (toTower k n m a) (toTower k n 0 1) = toTower k n m a
        rw [← toTower_one_eq k n m, toTower_mul, mul_one]
      mul_comm := fun x y ↦ by
        obtain ⟨m, a, b, rfl, rfl⟩ := exists_common_stage2 k n x y
        change towerMul k n _ _ = towerMul k n _ _
        simp only [toTower_mul, mul_comm]
      left_distrib := fun x y z ↦ by
        obtain ⟨m, a, b, c, rfl, rfl, rfl⟩ := exists_common_stage3 k n x y z
        change towerMul k n _ (towerAdd k n _ _) =
          towerAdd k n (towerMul k n _ _) (towerMul k n _ _)
        simp only [toTower_add, toTower_mul, left_distrib]
      right_distrib := fun x y z ↦ by
        obtain ⟨m, a, b, c, rfl, rfl, rfl⟩ := exists_common_stage3 k n x y z
        change towerMul k n (towerAdd k n _ _) _ =
          towerAdd k n (towerMul k n _ _) (towerMul k n _ _)
        simp only [toTower_add, toTower_mul, right_distrib]
      zero_mul := fun x ↦ by
        obtain ⟨⟨m, a⟩, rfl⟩ := Quotient.exists_rep x
        change towerMul k n (toTower k n 0 0) (toTower k n m a) = toTower k n 0 0
        rw [← toTower_zero_eq k n m, toTower_mul, zero_mul, toTower_zero_eq]
      mul_zero := fun x ↦ by
        obtain ⟨⟨m, a⟩, rfl⟩ := Quotient.exists_rep x
        change towerMul k n (toTower k n m a) (toTower k n 0 0) = toTower k n 0 0
        rw [← toTower_zero_eq k n m, toTower_mul, mul_zero, toTower_zero_eq] }
  { ringInst with
    inv := towerInv k n
    exists_pair_ne := ⟨toTower k n 0 0, toTower k n 0 1, fun h ↦
      zero_ne_one (toTower_injective k n 0 h)⟩
    mul_inv_cancel := fun x hx ↦ by
      obtain ⟨⟨m, a⟩, rfl⟩ := Quotient.exists_rep x
      have ha : a ≠ 0 := by
        intro h0
        apply hx
        rw [h0]
        exact toTower_zero_eq k n m
      change towerMul k n (toTower k n m a) (toTower k n m a⁻¹) = toTower k n 0 1
      rw [toTower_mul, mul_inv_cancel₀ ha, toTower_one_eq]
    inv_zero := by
      change toTower k n 0 (0 : StageType k n 0)⁻¹ = toTower k n 0 0
      rw [inv_zero]
    nnqsmul := _
    qsmul := _ }

/-- Ring homomorphism `StageType k n m →+* TaylorTower k n`. -/
def toTowerRingHom (m : ℕ) : StageType k n m →+* TaylorTower k n where
  toFun := toTower k n m
  map_one' := by exact toTower_one_eq k n m
  map_mul' := fun a b ↦ by exact (toTower_mul k n m a b).symm
  map_zero' := by exact toTower_zero_eq k n m
  map_add' := fun a b ↦ by exact (toTower_add k n m a b).symm

instance instAlgebraParamRatFuncTaylorTower : Algebra (ParamRatFunc k n) (TaylorTower k n) :=
  (toTowerRingHom k n 0).toAlgebra

instance instAlgebraKTaylorTower : Algebra k (TaylorTower k n) :=
  ((toTowerRingHom k n 0).comp (algebraMap k (ParamRatFunc k n))).toAlgebra

instance instIsScalarTowerKTaylorTower :
    IsScalarTower k (ParamRatFunc k n) (TaylorTower k n) :=
  IsScalarTower.of_algebraMap_eq (fun _ ↦ by rfl)

private lemma toTower_zero (m : ℕ) : toTower k n m 0 = 0 :=
  (toTowerRingHom k n m).map_zero

private lemma toTower_add_eq (m : ℕ) (a b : StageType k n m) :
    toTower k n m (a + b) = toTower k n m a + toTower k n m b :=
  (toTowerRingHom k n m).map_add a b

private lemma toTower_mul_eq (m : ℕ) (a b : StageType k n m) :
    toTower k n m (a * b) = toTower k n m a * toTower k n m b :=
  (toTowerRingHom k n m).map_mul a b

private lemma algebraMap_paramRatFunc_toTower (c : ParamRatFunc k n) :
    algebraMap (ParamRatFunc k n) (TaylorTower k n) c = toTower k n 0 c := by rfl

private lemma toTower_algebraMap_k (m : ℕ) (c : k) :
    toTower k n m (algebraMap k (StageType k n m) c) = algebraMap k (TaylorTower k n) c := by
  have hrhs : algebraMap k (TaylorTower k n) c =
      toTower k n 0 (algebraMap k (StageType k n 0) c) := by rfl
  rw [hrhs, toTower_eq_iff]
  exact ⟨m, le_refl _, Nat.zero_le m, by
    rw [stageEmb_refl, AlgHom.commutes]⟩

/-- Commuting `k`-derivations on `TaylorTower k n`. -/
def towerDeriv (w : Option (Fin n)) : Derivation k (TaylorTower k n) (TaylorTower k n) :=
  let f : TaylorTower k n → TaylorTower k n :=
    Quotient.lift (fun x ↦ toTower k n x.1 (stageDeriv k n x.1 w x.2)) (fun x y h ↦ by
      obtain ⟨M, hx, hy, heq⟩ := (towerRel_iff_exists k n).mp h
      rw [toTower_eq_iff]
      exact ⟨M, hx, hy, by rw [← stageEmb_deriv, ← stageEmb_deriv, heq]⟩)
  { toFun := f
    map_add' := fun x y ↦ by
      obtain ⟨m, a, b, rfl, rfl⟩ := exists_common_stage2 k n x y
      rw [← toTower_add_eq k n m a b]
      change toTower k n m (stageDeriv k n m w (a + b)) =
        toTower k n m (stageDeriv k n m w a) + toTower k n m (stageDeriv k n m w b)
      rw [map_add, toTower_add_eq]
    map_smul' := fun c x ↦ by
      obtain ⟨⟨m, a⟩, rfl⟩ := Quotient.exists_rep x
      change f (algebraMap k (TaylorTower k n) c * toTower k n m a) =
        algebraMap k (TaylorTower k n) c * f (toTower k n m a)
      rw [← toTower_algebraMap_k k n m c, ← toTower_mul_eq k n m]
      change toTower k n m (stageDeriv k n m w (algebraMap k _ c * a)) =
        toTower k n m (algebraMap k _ c) * toTower k n m (stageDeriv k n m w a)
      rw [← toTower_mul_eq k n m, ← Algebra.smul_def, (stageDeriv k n m w).map_smul,
        Algebra.smul_def]
    map_one_eq_zero' := by
      change toTower k n 0 (paramDeriv k n w 1 : StageType k n 0) = 0
      rw [Derivation.map_one_eq_zero]
      exact toTower_zero k n 0
    leibniz' := fun x y ↦ by
      obtain ⟨m, a, b, rfl, rfl⟩ := exists_common_stage2 k n x y
      rw [← toTower_mul_eq k n m a b]
      change toTower k n m (stageDeriv k n m w (a * b)) =
        toTower k n m a * toTower k n m (stageDeriv k n m w b) +
          toTower k n m b * toTower k n m (stageDeriv k n m w a)
      rw [← toTower_mul_eq k n m, ← toTower_mul_eq k n m, ← toTower_add_eq k n m,
        (stageDeriv k n m w).leibniz, smul_eq_mul, smul_eq_mul] }

instance instDiffExtensionTaylorTower : DiffExtension k n (TaylorTower k n) where
  deriv := towerDeriv k n
  deriv_comm := fun u w x ↦ by
    obtain ⟨⟨m, a⟩, rfl⟩ := Quotient.exists_rep x
    change toTower k n m (stageDeriv k n m u (stageDeriv k n m w a)) =
      toTower k n m (stageDeriv k n m w (stageDeriv k n m u a))
    rw [stageDeriv_comm]
  deriv_algebraMap := fun w a ↦ by
    rw [algebraMap_paramRatFunc_toTower, algebraMap_paramRatFunc_toTower]
    rfl

private lemma towerDeriv_toTower (m : ℕ) (w : Option (Fin n)) (a : StageType k n m) :
    DiffExtension.deriv (k := k) (n := n) (U := TaylorTower k n) w (toTower k n m a) =
      toTower k n m (stageDeriv k n m w a) := by rfl

private lemma extDerivT_toTower (m : ℕ) (a : StageType k n m) :
    extDerivT k n (TaylorTower k n) (toTower k n m a) =
      toTower k n m (stageDeriv k n m none a) := by
  rw [extDerivT_eq]
  exact towerDeriv_toTower k n m none a

private lemma extDerivX_toTower (m : ℕ) (l : Fin n) (a : StageType k n m) :
    extDerivX k n (TaylorTower k n) l (toTower k n m a) =
      toTower k n m (stageDeriv k n m (some l) a) := by
  rw [extDerivX_eq]
  exact towerDeriv_toTower k n m (some l) a

private lemma extDerivT_iterate_toTower (m r : ℕ) (a : StageType k n m) :
    (extDerivT k n (TaylorTower k n) : TaylorTower k n → TaylorTower k n)^[r] (toTower k n m a) =
      toTower k n m ((stageDeriv k n m none : StageType k n m → StageType k n m)^[r] a) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, extDerivT_toTower, Function.iterate_succ_apply']

/-- Lifting a scalar power-series ODE solution from stage `M` (with `varOfStep M = none`) into
`TaylorTower k n`. -/
private lemma diffOpKApply_toTower_of_scalarODE {P : DiffOpK k n} (hPmon : IsMonicOp k _ P)
    (q : ℕ) (b₀ : StageType k n ((n + 1) * q))
    (init : Fin (opDeg k (ParamRatFunc k n) P) → StageType k n ((n + 1) * q)) :
    let M := (n + 1) * q
    let d := opDeg k (ParamRatFunc k n) P
    let emb0 : ParamRatFunc k n →ₐ[k] StageType k n M := stageEmb k n (Nat.zero_le M)
    let a : Fin d → PowerSeries (StageType k n M) :=
      fun j ↦ taylorMap (stageDeriv k n M none) (emb0 (P.coeff j.val))
    let b : PowerSeries (StageType k n M) := taylorMap (stageDeriv k n M none) b₀
    let y : PowerSeries (StageType k n M) := scalarODESol d a b init
    let u : TaylorTower k n := toTower k n (M + 1) (psToNext k n M y)
    diffOpKApply k n (TaylorTower k n) P u = toTower k n M b₀ ∧
      ∀ j : Fin d,
        (extDerivT k n (TaylorTower k n) : TaylorTower k n → TaylorTower k n)^[j.val] u =
          toTower k n (M + 1) (psToNext k n M
            ((PowerSeries.derivative : PowerSeries (StageType k n M) →
              PowerSeries (StageType k n M))^[j.val] y)) := by
  intro M d emb0 a b y u
  have hv : varOfStep n M = none := varOfStep_mul n q
  have hiter_ps : ∀ (r : ℕ) (f : PowerSeries (StageType k n M)),
      (stageDeriv k n (M + 1) none : StageType k n (M + 1) → StageType k n (M + 1))^[r]
        (psToNext k n M f) =
      psToNext k n M
        ((PowerSeries.derivative : PowerSeries (StageType k n M) →
          PowerSeries (StageType k n M))^[r] f) := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro f
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
        stageDeriv_succ_psToNext, hv, psDeriv_eq_self, psDerivSelf_apply]
  have hjet : ∀ r : ℕ,
      (extDerivT k n (TaylorTower k n) : TaylorTower k n → TaylorTower k n)^[r] u =
        toTower k n (M + 1) (psToNext k n M
          ((PowerSeries.derivative : PowerSeries (StageType k n M) →
            PowerSeries (StageType k n M))^[r] y)) := by
    intro r
    change (extDerivT k n (TaylorTower k n) : TaylorTower k n → TaylorTower k n)^[r]
      (toTower k n (M + 1) (psToNext k n M y)) = _
    rw [extDerivT_iterate_toTower, hiter_ps]
  refine ⟨?_, fun j ↦ hjet j.val⟩
  rw [diffOpKApply_apply_eq_sum]
  change ∑ i ∈ Finset.range (d + 1),
    algebraMap (ParamRatFunc k n) (TaylorTower k n) (P.coeff i) *
      (extDerivT k n (TaylorTower k n) : TaylorTower k n → TaylorTower k n)^[i] u =
    toTower k n M b₀
  rw [Finset.sum_range_succ, ← opLC_eq, (isMonicOp_iff k _).mp hPmon, map_one, one_mul,
    add_comm]
  have hcoeff_lift : ∀ c : ParamRatFunc k n,
      algebraMap (ParamRatFunc k n) (TaylorTower k n) c =
        toTower k n (M + 1) (psToNext k n M
          (taylorMap (stageDeriv k n M none) (emb0 c))) := by
    intro c
    let c₀ : StageType k n 0 := c
    have h0 : algebraMap (ParamRatFunc k n) (TaylorTower k n) c = toTower k n 0 c₀ :=
      algebraMap_paramRatFunc_toTower k n c
    have h1 : toTower k n 0 c₀ = toTower k n (M + 1) (stageEmb k n (Nat.zero_le (M + 1)) c₀) :=
      (toTower_stageEmb k n (Nat.zero_le (M + 1)) c₀).symm
    rw [h0, h1, stageEmb_succ k n (Nat.zero_le M), stageStepEmb_eq, hv]
    rfl
  have hsum_eq : ∑ i ∈ Finset.range d,
      algebraMap (ParamRatFunc k n) (TaylorTower k n) (P.coeff i) *
        (extDerivT k n (TaylorTower k n) : TaylorTower k n → TaylorTower k n)^[i] u =
      toTower k n (M + 1) (psToNext k n M
        (∑ j : Fin d, a j *
          (PowerSeries.derivative : PowerSeries (StageType k n M) →
            PowerSeries (StageType k n M))^[j.val] y)) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun i ↦ algebraMap (ParamRatFunc k n) (TaylorTower k n) (P.coeff i) *
        (extDerivT k n (TaylorTower k n) : TaylorTower k n → TaylorTower k n)^[i] u) d]
    change _ = toTowerRingHom k n (M + 1) (psToNext k n M _)
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcoeff_lift (P.coeff j.val), hjet j.val, map_mul, map_mul]
    rfl
  rw [hjet d, hsum_eq]
  change toTowerRingHom k n (M + 1) (psToNext k n M _) +
    toTowerRingHom k n (M + 1) (psToNext k n M _) = _
  rw [← map_add (toTowerRingHom k n (M + 1)), ← map_add (psToNext k n M),
    scalarODESol_eq (k := k) d a b init]
  have hb_eq : toTower k n M b₀ =
      toTower k n (M + 1) (stageStepEmb k n M b₀) := by
    have h1 : stageEmb k n (Nat.le_succ M) b₀ = stageStepEmb k n M b₀ := by
      rw [stageEmb_succ k n (le_refl M), stageEmb_refl]
    rw [← h1, toTower_stageEmb]
  rw [hb_eq, stageStepEmb_eq, hv]
  rfl

omit [CharZero k] in
/-- Matrix-calculus helper: if `δ` is a derivation on a field `F`, `δ` applied entrywise to a
product `A * B` obeys the matrix Leibniz rule. -/
private lemma matrix_deriv_mul {F : Type*} [Field F] [Algebra k F] {d : ℕ}
    (δ : Derivation k F F) (A B : Matrix (Fin d) (Fin d) F) (r c : Fin d) :
    δ ((A * B) r c) = (A.map δ * B + A * B.map δ) r c := by
  rw [Matrix.mul_apply, map_sum, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Matrix.map_apply, Matrix.map_apply]
  ring

omit [CharZero k] in
/-- Matrix-calculus helper: if `Ginv * G = 1`, `G * Ginv = 1`, and `δ(G) = 0`, then
`δ(Ginv) = 0`. -/
private lemma matrix_deriv_inv_eq_zero {F : Type*} [Field F] [Algebra k F] {d : ℕ}
    (δ : Derivation k F F) {G Ginv : Matrix (Fin d) (Fin d) F}
    (hGinv : Ginv * G = 1) (hGGinv : G * Ginv = 1) (hG0 : ∀ r c, δ (G r c) = 0) (r c : Fin d) :
    δ (Ginv r c) = 0 := by
  have h1 : Ginv.map δ * G = 0 := by
    ext i j
    have h0 : δ ((Ginv * G) i j) = 0 := by
      rw [hGinv]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij]
    rw [matrix_deriv_mul, Matrix.add_apply] at h0
    have hGmap : G.map δ = 0 := by ext a b; exact hG0 a b
    rw [hGmap, Matrix.mul_zero, Matrix.zero_apply, add_zero] at h0
    exact h0
  have h2 := congrArg (fun M ↦ M * Ginv) h1
  rw [Matrix.zero_mul, Matrix.mul_assoc, hGGinv, Matrix.mul_one] at h2
  exact congrFun (congrFun h2 r) c

/-- Induction step solving an integrable system `∂_{x_l}(Y) = A_l Y` (`l < s`), `∂_t(Y) = 0`
across stages `M₀ + 1, …, M₀ + 1 + s` where `M₀ = (n + 1) * q`. -/
private lemma exists_partial_integrable_sol (q : ℕ) (d : ℕ)
    (A : Fin n → Matrix (Fin d) (Fin d) (StageType k n ((n + 1) * q + 1)))
    (hAt : ∀ l r c, stageDeriv k n ((n + 1) * q + 1) none (A l r c) = 0)
    (hAint : ∀ i j r c,
      stageDeriv k n ((n + 1) * q + 1) (some i) (A j r c) -
        stageDeriv k n ((n + 1) * q + 1) (some j) (A i r c) =
      (A i * A j - A j * A i) r c) :
    ∀ s : ℕ, (hs : s ≤ n) →
      ∃ G : Matrix (Fin d) (Fin d) (StageType k n ((n + 1) * q + 1 + s)),
        G.det ≠ 0 ∧
        (∀ r c, stageDeriv k n ((n + 1) * q + 1 + s) none (G r c) = 0) ∧
        (∀ (l : Fin n), l.val < s → ∀ r c,
          stageDeriv k n ((n + 1) * q + 1 + s) (some l) (G r c) =
            ((A l).map (stageEmb k n (Nat.le_add_right _ s)) * G) r c) := by
  let M₁ := (n + 1) * q + 1
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨1, by rw [Matrix.det_one]; exact one_ne_zero, fun r c ↦ ?_, fun l hl ↦ by omega⟩
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [Matrix.one_apply_ne hrc]
  | succ s ih =>
    intro hs
    obtain ⟨Gs, hGs_det, hGs_t, hGs_x⟩ := ih (Nat.le_of_succ_le hs)
    let E := StageType k n (M₁ + s)
    let E' := StageType k n (M₁ + s + 1)
    let emb : M₁ ≤ M₁ + s := Nat.le_add_right M₁ s
    let As : Fin n → Matrix (Fin d) (Fin d) E := fun l ↦ (A l).map (stageEmb k n emb)
    have hAs_t : ∀ l r c, stageDeriv k n (M₁ + s) none (As l r c) = 0 := by
      intro l r c
      change stageDeriv k n (M₁ + s) none (stageEmb k n emb (A l r c)) = 0
      rw [stageEmb_deriv, hAt l r c, map_zero]
    have hAs_int : ∀ i j r c,
        stageDeriv k n (M₁ + s) (some i) (As j r c) -
          stageDeriv k n (M₁ + s) (some j) (As i r c) =
        (As i * As j - As j * As i) r c := by
      intro i j r c
      change stageDeriv k n (M₁ + s) (some i) (stageEmb k n emb (A j r c)) -
        stageDeriv k n (M₁ + s) (some j) (stageEmb k n emb (A i r c)) = _
      rw [stageEmb_deriv, stageEmb_deriv, ← map_sub, hAint i j r c]
      simp only [As, Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum, map_mul,
        Matrix.map_apply]
    let sFin : Fin n := ⟨s, hs⟩
    let GsInv : Matrix (Fin d) (Fin d) E := Gs.det⁻¹ • Gs.adjugate
    have hGs_mul_inv : Gs * GsInv = 1 := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hGs_det, one_smul]
    have hGs_inv_mul : GsInv * Gs = 1 := by
      rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hGs_det, one_smul]
    let B : Matrix (Fin d) (Fin d) E :=
      GsInv * (As sFin * Gs - Gs.map (stageDeriv k n (M₁ + s) (some sFin)))
    have hGsB : Gs * B = As sFin * Gs - Gs.map (stageDeriv k n (M₁ + s) (some sFin)) := by
      dsimp only [B]
      rw [← Matrix.mul_assoc, hGs_mul_inv, Matrix.one_mul]
    have hB_t : ∀ r c, stageDeriv k n (M₁ + s) none (B r c) = 0 := by
      have hGsInv_t : ∀ r c, stageDeriv k n (M₁ + s) none (GsInv r c) = 0 :=
        matrix_deriv_inv_eq_zero (k := k) (stageDeriv k n (M₁ + s) none) hGs_inv_mul hGs_mul_inv
          hGs_t
      have hRHS_t : ∀ r c, stageDeriv k n (M₁ + s) none
          ((As sFin * Gs - Gs.map (stageDeriv k n (M₁ + s) (some sFin))) r c) = 0 := by
        intro r c
        rw [Matrix.sub_apply, map_sub, matrix_deriv_mul, Matrix.add_apply, Matrix.map_apply,
          stageDeriv_comm, hGs_t r c, map_zero, sub_zero]
        have h1 : (As sFin).map (stageDeriv k n (M₁ + s) none) = 0 := by
          ext a b; exact hAs_t sFin a b
        have h2 : Gs.map (stageDeriv k n (M₁ + s) none) = 0 := by
          ext a b; exact hGs_t a b
        rw [h1, h2, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_apply, add_zero]
      intro r c
      dsimp only [B]
      rw [matrix_deriv_mul, Matrix.add_apply]
      have h1 : GsInv.map (stageDeriv k n (M₁ + s) none) = 0 := by ext a b; exact hGsInv_t a b
      have h2 : (As sFin * Gs - Gs.map (stageDeriv k n (M₁ + s) (some sFin))).map
          (stageDeriv k n (M₁ + s) none) = 0 := by ext a b; exact hRHS_t a b
      rw [h1, h2, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_apply, add_zero]
    have hB_x : ∀ l : Fin n, l.val < s → ∀ r c,
        stageDeriv k n (M₁ + s) (some l) (B r c) = 0 := by
      intro l hl
      have hGs_l : Gs.map (stageDeriv k n (M₁ + s) (some l)) = As l * Gs := by
        ext r c; exact hGs_x l hl r c
      have hprod : Gs * B.map (stageDeriv k n (M₁ + s) (some l)) = 0 := by
        ext r c
        have hderiv := congrArg (stageDeriv k n (M₁ + s) (some l)) (congrFun (congrFun hGsB r) c)
        rw [matrix_deriv_mul, hGs_l, Matrix.add_apply, Matrix.mul_assoc, hGsB] at hderiv
        rw [Matrix.sub_apply, map_sub, matrix_deriv_mul, Matrix.add_apply, hGs_l,
          Matrix.map_apply, stageDeriv_comm] at hderiv
        have hds_l : stageDeriv k n (M₁ + s) (some sFin)
            (stageDeriv k n (M₁ + s) (some l) (Gs r c)) =
            ((As l).map (stageDeriv k n (M₁ + s) (some sFin)) * Gs +
              As l * Gs.map (stageDeriv k n (M₁ + s) (some sFin))) r c := by
          rw [hGs_x l hl r c, matrix_deriv_mul]
        rw [hds_l] at hderiv
        have hint_mat : ((As sFin).map (stageDeriv k n (M₁ + s) (some l)) -
            (As l).map (stageDeriv k n (M₁ + s) (some sFin))) =
            As l * As sFin - As sFin * As l := by
          ext a b
          exact hAs_int l sFin a b
        have hdiff :
            (As l * (As sFin * Gs - Gs.map (stageDeriv k n (M₁ + s) (some sFin)))) r c =
            (((As sFin).map (stageDeriv k n (M₁ + s) (some l)) * Gs) r c +
              (As sFin * (As l * Gs)) r c -
              ((As l).map (stageDeriv k n (M₁ + s) (some sFin)) * Gs +
                As l * Gs.map (stageDeriv k n (M₁ + s) (some sFin))) r c) := by
          have hmat : As l * (As sFin * Gs - Gs.map (stageDeriv k n (M₁ + s) (some sFin))) =
              ((As sFin).map (stageDeriv k n (M₁ + s) (some l)) * Gs + As sFin * (As l * Gs)) -
              ((As l).map (stageDeriv k n (M₁ + s) (some sFin)) * Gs +
                As l * Gs.map (stageDeriv k n (M₁ + s) (some sFin))) := by
            have h1 : (As sFin).map (stageDeriv k n (M₁ + s) (some l)) * Gs -
                (As l).map (stageDeriv k n (M₁ + s) (some sFin)) * Gs =
                (As l * As sFin - As sFin * As l) * Gs := by
              rw [← Matrix.sub_mul, hint_mat]
            rw [Matrix.sub_mul] at h1
            have h2 : As l * As sFin * Gs =
                (As sFin).map (stageDeriv k n (M₁ + s) (some l)) * Gs -
                  (As l).map (stageDeriv k n (M₁ + s) (some sFin)) * Gs +
                    As sFin * As l * Gs := by
              rw [h1, sub_add_cancel]
            rw [Matrix.mul_sub, ← Matrix.mul_assoc, h2, ← Matrix.mul_assoc]
            abel
          have hentry := congrFun (congrFun hmat r) c
          simpa only [Matrix.sub_apply, Matrix.add_apply] using hentry
        rw [← hdiff] at hderiv
        have : (Gs * B.map (stageDeriv k n (M₁ + s) (some l))) r c = 0 := by
          have h' := eq_sub_of_add_eq' hderiv
          rw [sub_self] at h'
          exact h'
        exact this
      have hzero := congrArg (fun M ↦ GsInv * M) hprod
      rw [Matrix.mul_zero, ← Matrix.mul_assoc, hGs_inv_mul, Matrix.one_mul] at hzero
      intro r c
      exact congrFun (congrFun hzero r) c
    have hv : varOfStep n (M₁ + s) = some sFin := varOfStep_mul_add_succ n q s hs
    let M : Matrix (Fin d) (Fin d) (PowerSeries E) :=
      B.map (taylorMap (stageDeriv k n (M₁ + s) (some sFin)))
    let Hps : Matrix (Fin d) (Fin d) (PowerSeries E) := matODESol d M
    let H : Matrix (Fin d) (Fin d) E' :=
      Hps.map (psToNext k n (M₁ + s))
    let Gs' : Matrix (Fin d) (Fin d) E' := Gs.map (stageStepEmb k n (M₁ + s))
    let Gnext : Matrix (Fin d) (Fin d) E' := Gs' * H
    have hH_det : H.det ≠ 0 := by
      change ((psToNext k n (M₁ + s)).toRingHom.mapMatrix Hps).det ≠ 0
      rw [← RingHom.map_det]
      intro h0
      exact matODESol_det_ne_zero d M (psToNext_injective k n (M₁ + s)
        (h0.trans (map_zero _).symm))
    have hGs'_det : Gs'.det ≠ 0 := by
      change ((stageStepEmb k n (M₁ + s)).toRingHom.mapMatrix Gs).det ≠ 0
      rw [← RingHom.map_det]
      intro h0
      exact hGs_det ((stageStepEmb k n (M₁ + s)).toRingHom.injective (by simpa using h0))
    have hH_kill : ∀ w : Option (Fin n), w ≠ some sFin →
        (∀ r c, stageDeriv k n (M₁ + s) w (B r c) = 0) →
        ∀ r c, stageDeriv k n (M₁ + s + 1) w (H r c) = 0 := by
      intro w hw hBw r c
      change stageDeriv k n (M₁ + s + 1) w (psToNext k n (M₁ + s) (Hps r c)) = 0
      rw [stageDeriv_succ_psToNext, hv, psDeriv_eq_of_ne _ hw]
      suffices hps0 : psDerivCoeff (stageDeriv k n (M₁ + s) w) (Hps r c) = 0 by
        rw [hps0, map_zero]
      ext m
      rw [psDerivCoeff_coeff, map_zero, matODESol_coeff]
      refine matODESol_coeff_const (k := k) d M (stageDeriv k n (M₁ + s) w) ?_ m r c
      intro a b m'
      change stageDeriv k n (M₁ + s) w ((taylorMap (stageDeriv k n (M₁ + s) (some sFin))
        (B a b)).coeff m') = 0
      rw [taylorMap_coeff, deriv_rat_smul,
        deriv_iterate_comm _ _ (stageDeriv_comm k n (M₁ + s) w (some sFin)),
        hBw a b, deriv_iterate_zero, smul_zero]
    have hH_t : ∀ r c, stageDeriv k n (M₁ + s + 1) none (H r c) = 0 :=
      hH_kill none (by simp) hB_t
    have hH_x_lt : ∀ l : Fin n, l.val < s → ∀ r c,
        stageDeriv k n (M₁ + s + 1) (some l) (H r c) = 0 :=
      fun l hl ↦ hH_kill (some l) (fun h ↦ by
        have := Option.some.inj h; have := congrArg Fin.val this; dsimp only [sFin] at this; omega)
        (hB_x l hl)
    have hH_xs : ∀ r c, stageDeriv k n (M₁ + s + 1) (some sFin) (H r c) =
        (B.map (stageStepEmb k n (M₁ + s)) * H) r c := by
      intro r c
      change stageDeriv k n (M₁ + s + 1) (some sFin) (psToNext k n (M₁ + s) (Hps r c)) = _
      rw [stageDeriv_succ_psToNext, hv, psDeriv_eq_self, psDerivSelf_apply,
        matODESol_deriv (k := k) d M r c, Matrix.mul_apply, map_sum, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, Matrix.map_apply]
      change psToNext k n (M₁ + s) (taylorMap (stageDeriv k n (M₁ + s) (some sFin)) (B r j)) * _ =
        stageStepEmb k n (M₁ + s) (B r j) * _
      rw [stageStepEmb_eq, hv]
      rfl
    have hmap_comp : ∀ l : Fin n,
        (A l).map (stageEmb k n (Nat.le_add_right M₁ (s + 1))) =
          (As l).map (stageStepEmb k n (M₁ + s)) := by
      intro l
      ext r c
      simp only [As, Matrix.map_apply]
      exact stageEmb_succ k n emb (A l r c)
    refine ⟨Gnext, by rw [Matrix.det_mul]; exact mul_ne_zero hGs'_det hH_det, ?_, ?_⟩
    · intro r c
      dsimp only [Gnext]
      rw [matrix_deriv_mul, Matrix.add_apply]
      have h1 : Gs'.map (stageDeriv k n (M₁ + s + 1) none) = 0 := by
        ext a b
        change stageDeriv k n (M₁ + s + 1) none (stageStepEmb k n (M₁ + s) (Gs a b)) = 0
        rw [stageStepEmb_deriv, hGs_t a b, map_zero]
      have h2 : H.map (stageDeriv k n (M₁ + s + 1) none) = 0 := by ext a b; exact hH_t a b
      change (Gs'.map (stageDeriv k n (M₁ + s + 1) none) * H) r c +
        (Gs' * H.map (stageDeriv k n (M₁ + s + 1) none)) r c = 0
      rw [h1, h2, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_apply, add_zero]
    · intro l hl r c
      rw [hmap_comp l]
      dsimp only [Gnext]
      rw [matrix_deriv_mul, Matrix.add_apply]
      by_cases hls : l.val < s
      · have h1 : Gs'.map (stageDeriv k n (M₁ + s + 1) (some l)) =
            (As l).map (stageStepEmb k n (M₁ + s)) * Gs' := by
          ext a b
          change stageDeriv k n (M₁ + s + 1) (some l) (stageStepEmb k n (M₁ + s) (Gs a b)) = _
          rw [stageStepEmb_deriv, hGs_x l hls a b, Matrix.mul_apply, map_sum, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_mul, Matrix.map_apply, Matrix.map_apply]
          rfl
        have h2 : H.map (stageDeriv k n (M₁ + s + 1) (some l)) = 0 := by
          ext a b; exact hH_x_lt l hls a b
        change (Gs'.map (stageDeriv k n (M₁ + s + 1) (some l)) * H) r c +
            (Gs' * H.map (stageDeriv k n (M₁ + s + 1) (some l))) r c = _
        rw [h1, h2, Matrix.mul_zero, Matrix.zero_apply, add_zero, Matrix.mul_assoc]
      · have hleq : l = sFin := Fin.ext (by dsimp only [sFin]; omega)
        subst hleq
        have hHmat : H.map (stageDeriv k n (M₁ + s + 1) (some sFin)) =
            B.map (stageStepEmb k n (M₁ + s)) * H := by
          ext a b; exact hH_xs a b
        have hGmat : Gs'.map (stageDeriv k n (M₁ + s + 1) (some sFin)) +
            Gs' * B.map (stageStepEmb k n (M₁ + s)) =
            (As sFin).map (stageStepEmb k n (M₁ + s)) * Gs' := by
          ext a b
          rw [Matrix.add_apply, Matrix.map_apply]
          change stageDeriv k n (M₁ + s + 1) (some sFin) (stageStepEmb k n (M₁ + s) (Gs a b)) +
            (Gs' * B.map (stageStepEmb k n (M₁ + s))) a b = _
          rw [stageStepEmb_deriv]
          have hGsB' := congrArg (stageStepEmb k n (M₁ + s)) (congrFun (congrFun hGsB a) b)
          have hLHS : stageStepEmb k n (M₁ + s) ((Gs * B) a b) =
              (Gs' * B.map (stageStepEmb k n (M₁ + s))) a b := by
            rw [Matrix.mul_apply, map_sum, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]; rfl
          have hRHS : stageStepEmb k n (M₁ + s) ((As sFin * Gs) a b) =
              ((As sFin).map (stageStepEmb k n (M₁ + s)) * Gs') a b := by
            rw [Matrix.mul_apply, map_sum, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]; rfl
          rw [hLHS, Matrix.sub_apply, map_sub, hRHS, Matrix.map_apply] at hGsB'
          rw [hGsB']
          ring
        change (Gs'.map (stageDeriv k n (M₁ + s + 1) (some sFin)) * H) r c +
            (Gs' * H.map (stageDeriv k n (M₁ + s + 1) (some sFin))) r c = _
        rw [hHmat, ← Matrix.mul_assoc, ← Matrix.add_apply, ← Matrix.add_mul, hGmat,
          Matrix.mul_assoc]

/-- `TaylorTower k n` is unconditionally linearly differentially closed (using only standard Lean
axioms). -/
instance instLinearlyDiffClosedTaylorTower : LinearlyDiffClosed k n (TaylorTower k n) where
  exists_sol_basis := fun P hP ↦ by
    let Pmon := monicNormalize k (ParamRatFunc k n) P
    have hPmon : IsMonicOp k (ParamRatFunc k n) Pmon := monicNormalize_isMonicOp k _ hP
    have hdeg : opDeg k (ParamRatFunc k n) Pmon = opDeg k (ParamRatFunc k n) P :=
      monicNormalize_opDeg k _ hP
    let d := opDeg k (ParamRatFunc k n) Pmon
    let emb0 : ParamRatFunc k n →ₐ[k] StageType k n 0 := stageEmb k n (le_refl 0)
    let a : Fin d → PowerSeries (StageType k n 0) :=
      fun j ↦ taylorMap (stageDeriv k n 0 none) (emb0 (Pmon.coeff j.val))
    let init : Fin d → Fin d → StageType k n 0 := fun r j ↦
      if j = r then ((r.val.factorial : StageType k n 0)⁻¹) else 0
    let y : Fin d → PowerSeries (StageType k n 0) := fun r ↦ scalarODESol d a 0 (init r)
    let v : Fin d → TaylorTower k n :=
      fun r ↦ toTower k n 1 (psToNext k n 0 (y r))
    have hsol_mon : ∀ r : Fin d, diffOpKApply k n (TaylorTower k n) Pmon (v r) = 0 := by
      intro r
      have h := (diffOpKApply_toTower_of_scalarODE k n hPmon 0 0 (init r)).1
      simpa [d, emb0, a, y, v, toTower_zero] using h
    have hsol : ∀ r : Fin d, diffOpKApply k n (TaylorTower k n) P (v r) = 0 := by
      intro r
      rw [← C_opLC_mul_monicNormalize k _ hP, diffOpKApply_mul, hsol_mon r,
        diffOpKApply_zero_right]
    have hjet : ∀ (r j : Fin d),
        (extDerivT k n (TaylorTower k n) : TaylorTower k n → TaylorTower k n)^[j.val] (v r) =
          toTower k n 1 (psToNext k n 0
            ((PowerSeries.derivative : PowerSeries (StageType k n 0) →
              PowerSeries (StageType k n 0))^[j.val] (y r))) := by
      intro r j
      have h := (diffOpKApply_toTower_of_scalarODE k n hPmon 0 0 (init r)).2 j
      simpa [d, emb0, a, y, v] using h
    have hw_ne : (extDerivTConst k n (TaylorTower k n)).wronskian v ≠ 0 := by
      rw [Derivation.wronskian_def]
      let Wps : Matrix (Fin d) (Fin d) (PowerSeries (StageType k n 0)) :=
        Matrix.of fun i j ↦
          (PowerSeries.derivative : PowerSeries (StageType k n 0) →
            PowerSeries (StageType k n 0))^[i.val] (y j)
      let φ : PowerSeries (StageType k n 0) →+* TaylorTower k n :=
        (toTowerRingHom k n 1).comp (psToNext k n 0).toRingHom
      have hW_eq : (Matrix.of fun i j : Fin d ↦
          (extDerivTConst k n (TaylorTower k n) : TaylorTower k n → TaylorTower k n)^[i.val]
            (v j)) = φ.mapMatrix Wps := by
        ext i j
        simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
          extDerivTConst_iterate]
        exact hjet j i
      rw [hW_eq, ← RingHom.map_det]
      have hWps_det : Wps.det ≠ 0 := by
        intro h0
        have hc := congrArg (PowerSeries.constantCoeff (R := StageType k n 0)) h0
        rw [map_zero, RingHom.map_det] at hc
        have : CharZero (StageType k n 0) := charZero_of_algebraMap (k := k)
        have hI : PowerSeries.constantCoeff.mapMatrix Wps = 1 := by
          ext i j
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Wps, Matrix.of_apply,
            PowerSeries.constantCoeff_iterate_derivative, y, scalarODESol_coeff_lt, init]
          by_cases hij : i = j
          · subst hij
            have hfac : (i.val.factorial : StageType k n 0) ≠ 0 := by
              exact_mod_cast Nat.factorial_ne_zero i.val
            simp [mul_inv_cancel₀ hfac]
          · simp [hij, Matrix.one_apply_ne hij]
        rw [hI, Matrix.det_one] at hc
        exact one_ne_zero hc
      intro h0
      have hφ_inj : Function.Injective φ :=
        (toTower_injective k n 1).comp (psToNext_injective k n 0)
      exact hWps_det (hφ_inj (h0.trans (map_zero φ).symm))
    have hind : LinearIndependent (constT k n (TaylorTower k n)) v :=
      (extDerivTConst k n (TaylorTower k n)).linearIndependent_of_wronskian_ne_zero hw_ne
    refine ⟨fun i ↦ v (i.cast hdeg.symm), fun i ↦ hsol _, ?_⟩
    exact hind.comp (Fin.cast hdeg.symm) (Fin.cast_injective hdeg.symm)
  exists_integrable_matrix_sol := fun d A hAt hAint ↦ by
    obtain ⟨m₀, A₀, hA₀⟩ := exists_common_stage k n
      (fun idx : Fin n × Fin d × Fin d ↦ A idx.1 idx.2.1 idx.2.2)
    let q := m₀ / (n + 1) + 1
    let M₁ := (n + 1) * q + 1
    have hm₀le : m₀ ≤ M₁ := by
      have := Nat.lt_mul_div_succ m₀ (Nat.succ_pos n)
      dsimp only [M₁, q]
      nlinarith
    let A₁ : Fin n → Matrix (Fin d) (Fin d) (StageType k n M₁) :=
      fun l ↦ Matrix.of fun r c ↦ stageEmb k n hm₀le (A₀ (l, r, c))
    have hA₁_eq : ∀ l r c, toTower k n M₁ (A₁ l r c) = A l r c := by
      intro l r c
      dsimp only [A₁]
      rw [Matrix.of_apply, toTower_stageEmb, hA₀ (l, r, c)]
    have hA₁_t : ∀ l r c, stageDeriv k n M₁ none (A₁ l r c) = 0 := by
      intro l r c
      apply toTower_injective k n M₁
      rw [← extDerivT_toTower, hA₁_eq, hAt l r c, toTower_zero]
    have hA₁_int : ∀ i j r c,
        stageDeriv k n M₁ (some i) (A₁ j r c) - stageDeriv k n M₁ (some j) (A₁ i r c) =
          (A₁ i * A₁ j - A₁ j * A₁ i) r c := by
      intro i j r c
      apply toTower_injective k n M₁
      change toTowerRingHom k n M₁ _ = toTowerRingHom k n M₁ _
      simp only [map_sub, Matrix.sub_apply, Matrix.mul_apply, map_sum, map_mul]
      change toTower k n M₁ (stageDeriv k n M₁ (some i) (A₁ j r c)) -
        toTower k n M₁ (stageDeriv k n M₁ (some j) (A₁ i r c)) = _
      rw [← extDerivX_toTower, ← extDerivX_toTower, hA₁_eq, hA₁_eq]
      have hmul : ∀ u v, (∑ m : Fin d, toTowerRingHom k n M₁ (A₁ u r m) *
          toTowerRingHom k n M₁ (A₁ v m c)) = (A u * A v) r c := by
        intro u v
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        change toTower k n M₁ (A₁ u r m) * toTower k n M₁ (A₁ v m c) = _
        rw [hA₁_eq, hA₁_eq]
      rw [hmul i j, hmul j i]
      exact hAint i j r c
    obtain ⟨G₁, hG₁_det, hG₁_t, hG₁_x⟩ :=
      exists_partial_integrable_sol k n q d A₁ hA₁_t hA₁_int n (le_refl n)
    let M₂ := M₁ + n
    let G : Matrix (Fin d) (Fin d) (TaylorTower k n) := G₁.map (toTowerRingHom k n M₂)
    refine ⟨G, ?_, ?_, ?_⟩
    · change ((toTowerRingHom k n M₂).mapMatrix G₁).det ≠ 0
      rw [← RingHom.map_det]
      intro h0
      exact hG₁_det ((toTowerRingHom k n M₂).injective (h0.trans (map_zero _).symm))
    · intro r c
      change extDerivT k n (TaylorTower k n) (toTower k n M₂ (G₁ r c)) = 0
      rw [extDerivT_toTower, hG₁_t r c, toTower_zero]
    · intro l r c
      change extDerivX k n (TaylorTower k n) l (toTower k n M₂ (G₁ r c)) = _
      rw [extDerivX_toTower, hG₁_x l l.isLt r c]
      change toTowerRingHom k n M₂ _ = _
      rw [Matrix.mul_apply, map_sum, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_mul, Matrix.map_apply]
      congr 1
      change toTower k n M₂ (stageEmb k n (Nat.le_add_right M₁ n) (A₁ l r m)) = A l r m
      rw [toTower_stageEmb, hA₁_eq]
  surjective_diffOpKApply := fun Q hQ g ↦ by
    obtain ⟨⟨m₀, g₀⟩, rfl⟩ := Quotient.exists_rep g
    let Qmon := monicNormalize k (ParamRatFunc k n) Q
    have hQmon : IsMonicOp k (ParamRatFunc k n) Qmon := monicNormalize_isMonicOp k _ hQ
    let lc : ParamRatFunc k n := opLC k (ParamRatFunc k n) Q
    have hlc : lc ≠ 0 := (opLC_eq_zero_iff k _).not.mpr hQ
    let q := m₀ / (n + 1) + 1
    let M := (n + 1) * q
    have hm₀le : m₀ ≤ M := by
      have := Nat.lt_mul_div_succ m₀ (Nat.succ_pos n)
      dsimp only [M, q]
      nlinarith
    let b₀ : StageType k n M := stageEmb k n (Nat.zero_le M) lc⁻¹ * stageEmb k n hm₀le g₀
    obtain ⟨u, hu⟩ : ∃ u : TaylorTower k n,
        diffOpKApply k n (TaylorTower k n) Qmon u = toTower k n M b₀ :=
      ⟨_, (diffOpKApply_toTower_of_scalarODE k n hQmon q b₀ (fun _ ↦ 0)).1⟩
    refine ⟨u, ?_⟩
    rw [← C_opLC_mul_monicNormalize k _ hQ, diffOpKApply_mul, hu, diffOpKApply_C]
    change algebraMap (ParamRatFunc k n) (TaylorTower k n) lc *
      toTowerRingHom k n M (stageEmb k n (Nat.zero_le M) lc⁻¹ * stageEmb k n hm₀le g₀) =
      toTower k n m₀ g₀
    rw [map_mul]
    have hlc_eq : toTowerRingHom k n M (stageEmb k n (Nat.zero_le M) lc⁻¹) =
        algebraMap (ParamRatFunc k n) (TaylorTower k n) lc⁻¹ := by
      rw [algebraMap_paramRatFunc_toTower]
      exact toTower_stageEmb k n (Nat.zero_le M) lc⁻¹
    have hg_eq : toTowerRingHom k n M (stageEmb k n hm₀le g₀) = toTower k n m₀ g₀ :=
      toTower_stageEmb k n hm₀le g₀
    rw [hlc_eq, hg_eq, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc, map_one, one_mul]

end TaylorTowerDef

end Papers.arxiv_2101_06576
