module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasyli A. Chupordia, Leonid A. Kurdachenko,
   Igor Ya. Subbotin, "On Leibniz algebras with maximal cyclic subalgebras", arXiv:2104.03371v1,
   https://arxiv.org/abs/2104.03371. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03371.MaximalCyclicNilpotent

/-!
# Concrete Witnesses and Errata Counterexamples for Theorem 1 (Theorem A)

This module provides concrete finite-dimensional nilpotent left Leibniz algebra models witnessing
joint non-vacuity of Theorem 1 (``, `main.tex`, lines 80–98 and 460–539) of
Vasyli A. Chupordia, Leonid A. Kurdachenko, and Igor Ya. Subbotin,
*"On Leibniz algebras with maximal cyclic subalgebras"* (`arXiv:2104.03371v1`), together with
compiling counterexamples to the two discrepancies in printed Theorem 1(iii) documented in
`README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2104_03371.IsTheoremATypeIIIPrinted`: the verbatim printed Type (iii) clause of
  Theorem 1 (`main.tex`, lines 87–97), asserting unconditional `[s, s] = 0`,
  `L = K ⊕ \langle s \rangle`, and `[a_1, s] = \tau a_{n - t}`.
- `Papers.arxiv_2104_03371.errata_theoremA_typeIII_printed_not_leibniz`: direct disproof of the
  left Leibniz identity on `(a_1, s, s)` under the printed bracket rule `[a_1, s] = a_{n - t}`
  (`n = 4, t = 2, \tau = 1`).
- `Papers.arxiv_2104_03371.TheoremATypeIIIModel`,
  `Papers.arxiv_2104_03371.TheoremATypeIIIModel.joint_nonvacuity_theoremA`,
  `Papers.arxiv_2104_03371.TheoremATypeIIIModel.refutes_printed_theoremA`: `5`-dimensional
  nilpotent left Leibniz algebra (`n = 4, t = 2, \tau = 1`) with the repaired relation
  `[a_1, s] = a_{n - t + 2} = a_4`, satisfying all hypotheses of Theorem 1 while refuting
  `IsTheoremATypeI ∨ IsTheoremATypeII ∨ IsTheoremATypeIIIPrinted`.
- `Papers.arxiv_2104_03371.TheoremATypeIIITeqNModel`,
  `Papers.arxiv_2104_03371.TheoremATypeIIITeqNModel.joint_nonvacuity_theoremA_teqN`,
  `Papers.arxiv_2104_03371.TheoremATypeIIITeqNModel.refutes_printed_theoremA_teqN`:
  `4`-dimensional nilpotent left Leibniz algebra (`n = 3, t = 3`) with `[a_1, a_1] = a_2`,
  `[a_1, a_2] = a_3`, `[d, a_1] = a_3`, `[d, d] = a_3` satisfying all hypotheses of Theorem 1 while
  refuting Type (i), Type (ii), and every complement `s ∉ K` with `[s, s] = 0` (and hence
  `IsTheoremATypeIIIPrinted`, documenting the `t = n` case on `main.tex`, lines 87 and 519–532).
-/

@[expose] public section

namespace Papers.arxiv_2104_03371

open scoped BigOperators
open LeftLeibnizAlgebra
universe u v

/-! ### Printed Theorem 1(iii) Statement (`main.tex`, lines 87–97) -/

section PrintedTheoremA

variable (F : Type u) (L : Type v) [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]

/-- The verbatim printed Type (iii) clause of Theorem 1 (``, `main.tex`,
lines 87–97), asserting unconditional `[s, s] = 0`, `L = K ⊕ \langle s \rangle`, and
`[a_1, s] = \tau a_{n - t}`. -/
def IsTheoremATypeIIIPrinted (K : LeftLeibnizSubalgebra F L) (n : ℕ) : Prop :=
  ∃ (b : CyclicNilpotentBasis F ↥K n) (s : L) (t : ℕ) (γ : ℕ → F) (τ : F),
    2 ≤ t ∧ t ≤ n ∧ γ t = 1 ∧
    K.toSubmodule ⊔ (cyclicSubalgebra F s).toSubmodule = ⊤ ∧
    K.toSubmodule ⊓ (cyclicSubalgebra F s).toSubmodule = ⊥ ∧
    ⁅s, s⁆ = 0 ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ n - t + 1 →
      ⁅s, (b.elem k : L)⁆ = (b.elem (t + k - 1) : L) +
        ∑ j ∈ Finset.Icc (t + k) n, γ (j - k + 1) • (b.elem j : L)) ∧
    (∀ j : ℕ, n - t + 1 < j → j ≤ n → ⁅s, (b.elem j : L)⁆ = 0) ∧
    ⁅(b.elem 1 : L), s⁆ = τ • (b.elem (n - t) : L) ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ n → ⁅(b.elem j : L), s⁆ = 0)

end PrintedTheoremA

/-! ### Erratum 1: Index Shift `[a_1, s] = \tau a_{n - t}` vs `\tau a_{n - t + 2}` -/

section Erratum1IndexShift

/-- Concrete `5`-dimensional space `F^5` with coordinates `(a₁, a₂, a₃, a₄, s)` for the
`n = 4, t = 2` Theorem 1(iii) model (`main.tex`, lines 87–96, 528). -/
@[ext] structure TheoremATypeIIICarrier (F : Type u) where
  /-- Coordinate along `a_1`. -/ a₁ : F
  /-- Coordinate along `a_2`. -/ a₂ : F
  /-- Coordinate along `a_3`. -/ a₃ : F
  /-- Coordinate along `a_4`. -/ a₄ : F
  /-- Coordinate along `s`. -/ s : F

namespace TheoremATypeIIICarrier
variable {F : Type u} [CommRing F]

instance instZero : Zero (TheoremATypeIIICarrier F) := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance instAdd : Add (TheoremATypeIIICarrier F) :=
  ⟨fun u v ↦ ⟨u.a₁ + v.a₁, u.a₂ + v.a₂, u.a₃ + v.a₃, u.a₄ + v.a₄, u.s + v.s⟩⟩
instance instNeg : Neg (TheoremATypeIIICarrier F) :=
  ⟨fun u ↦ ⟨-u.a₁, -u.a₂, -u.a₃, -u.a₄, -u.s⟩⟩
instance instSub : Sub (TheoremATypeIIICarrier F) :=
  ⟨fun u v ↦ ⟨u.a₁ - v.a₁, u.a₂ - v.a₂, u.a₃ - v.a₃, u.a₄ - v.a₄, u.s - v.s⟩⟩
instance instSMul {R : Type*} [SMul R F] : SMul R (TheoremATypeIIICarrier F) :=
  ⟨fun r u ↦ ⟨r • u.a₁, r • u.a₂, r • u.a₃, r • u.a₄, r • u.s⟩⟩

@[simp] theorem zero_coords : (0 : TheoremATypeIIICarrier F).a₁ = 0 ∧
    (0 : TheoremATypeIIICarrier F).a₂ = 0 ∧ (0 : TheoremATypeIIICarrier F).a₃ = 0 ∧
    (0 : TheoremATypeIIICarrier F).a₄ = 0 ∧ (0 : TheoremATypeIIICarrier F).s = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

@[simp] theorem add_coords (u v : TheoremATypeIIICarrier F) :
    (u + v).a₁ = u.a₁ + v.a₁ ∧ (u + v).a₂ = u.a₂ + v.a₂ ∧ (u + v).a₃ = u.a₃ + v.a₃ ∧
    (u + v).a₄ = u.a₄ + v.a₄ ∧ (u + v).s = u.s + v.s := ⟨rfl, rfl, rfl, rfl, rfl⟩

@[simp] theorem smul_coords (r : F) (u : TheoremATypeIIICarrier F) :
    (r • u).a₁ = r * u.a₁ ∧ (r • u).a₂ = r * u.a₂ ∧ (r • u).a₃ = r * u.a₃ ∧
    (r • u).a₄ = r * u.a₄ ∧ (r • u).s = r * u.s := ⟨rfl, rfl, rfl, rfl, rfl⟩

instance instAddCommGroup : AddCommGroup (TheoremATypeIIICarrier F) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  add_comm _ _ := by ext <;> exact add_comm _ _

instance instModule : Module F (TheoremATypeIIICarrier F) where
  one_smul _ := by ext <;> exact one_smul F _
  mul_smul _ _ _ := by ext <;> exact mul_smul _ _ _
  smul_zero _ := by ext <;> exact smul_zero _
  smul_add _ _ _ := by ext <;> exact smul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_smul _ _ _
  zero_smul _ := by ext <;> exact zero_smul F _

end TheoremATypeIIICarrier

/-- Bilinear bracket on `TheoremATypeIIICarrier F` for `n = 4, t = 2, \gamma_3 = \gamma_4 = 0,
\tau = 1`:
- `usePrinted = true` sets `[a_1, s] = a_{n - t} = a_2` (printed on `main.tex`, lines 96, 528);
- `usePrinted = false` sets `[a_1, s] = a_{n - t + 2} = a_4` (repaired from
  `-[a_1, \delta_n a_{n - t + 1}] = -\delta_n a_{n - t + 2}`). -/
def theoremATypeIIIBracket {F : Type u} [CommRing F] (usePrinted : Bool)
    (u v : TheoremATypeIIICarrier F) : TheoremATypeIIICarrier F where
  a₁ := 0
  a₂ := u.a₁ * v.a₁ + u.s * v.a₁ + (if usePrinted then u.a₁ * v.s else 0)
  a₃ := u.a₁ * v.a₂ + u.s * v.a₂
  a₄ := u.a₁ * v.a₃ + u.s * v.a₃ + (if usePrinted then 0 else u.a₁ * v.s)
  s := 0

/-- Basis element `a_1 = (1, 0, 0, 0, 0)` in `TheoremATypeIIICarrier F`. -/
def typeIIIA1 (F : Type u) [CommRing F] : TheoremATypeIIICarrier F := ⟨1, 0, 0, 0, 0⟩
/-- Complement element `s = (0, 0, 0, 0, 1)` in `TheoremATypeIIICarrier F`. -/
def typeIIIS (F : Type u) [CommRing F] : TheoremATypeIIICarrier F := ⟨0, 0, 0, 0, 1⟩

/-- **Erratum 1 bracket-level disproof** (`main.tex`, lines 96 and 528):
With `n = 4, t = 2, \tau = 1, \gamma_3 = \gamma_4 = 0`, the printed bracket rule
`[a_1, s] = \tau a_{n - t} = a_2` (`usePrinted = true`) violates the left Leibniz identity on
`(a_1, s, s)` over any nontrivial commutative ring `F`, because `[a_1, [s, s]] = 0` whereas
`[[a_1, s], s] + [s, [a_1, s]] = [a_2, s] + [s, a_2] = a_3 ≠ 0`. -/
theorem errata_theoremA_typeIII_printed_not_leibniz (F : Type u) [CommRing F] [Nontrivial F] :
    let B := theoremATypeIIIBracket (F := F) true
    let e₁ := typeIIIA1 F
    let eS := typeIIIS F
    B e₁ (B eS eS) ≠ B (B e₁ eS) eS + B eS (B e₁ eS) := by
  intro B e₁ eS h
  have h3 : (0 : F) = 1 := by
    simpa [B, e₁, eS, theoremATypeIIIBracket, typeIIIA1, typeIIIS] using
      congrArg TheoremATypeIIICarrier.a₃ h
  exact zero_ne_one h3

/-- The `5`-dimensional space equipped with the repaired Theorem 1(iii) bracket
`[a_1, s] = \tau a_{n - t + 2} = a_4` (`usePrinted = false`, `n = 4, t = 2`). -/
def TheoremATypeIIIModel (F : Type u) : Type u := TheoremATypeIIICarrier F

namespace TheoremATypeIIIModel
variable {F : Type u}

/-- Constructor for `TheoremATypeIIIModel F`. -/
def mk (a₁ a₂ a₃ a₄ s : F) : TheoremATypeIIIModel F := ⟨a₁, a₂, a₃, a₄, s⟩
/-- Coordinate projections on `TheoremATypeIIIModel F`. -/
def ca₁ (u : TheoremATypeIIIModel F) : F := u.a₁
/-- Coordinate along `a_2`. -/ def ca₂ (u : TheoremATypeIIIModel F) : F := u.a₂
/-- Coordinate along `a_3`. -/ def ca₃ (u : TheoremATypeIIIModel F) : F := u.a₃
/-- Coordinate along `a_4`. -/ def ca₄ (u : TheoremATypeIIIModel F) : F := u.a₄
/-- Coordinate along `s`. -/ def cs (u : TheoremATypeIIIModel F) : F := u.s

@[ext] theorem ext {u v : TheoremATypeIIIModel F} (h₁ : u.ca₁ = v.ca₁) (h₂ : u.ca₂ = v.ca₂)
    (h₃ : u.ca₃ = v.ca₃) (h₄ : u.ca₄ = v.ca₄) (hs : u.cs = v.cs) : u = v :=
  TheoremATypeIIICarrier.ext h₁ h₂ h₃ h₄ hs

@[simp] theorem ca₁_mk (a₁ a₂ a₃ a₄ s : F) : (mk a₁ a₂ a₃ a₄ s).ca₁ = a₁ := rfl
@[simp] theorem ca₂_mk (a₁ a₂ a₃ a₄ s : F) : (mk a₁ a₂ a₃ a₄ s).ca₂ = a₂ := rfl
@[simp] theorem ca₃_mk (a₁ a₂ a₃ a₄ s : F) : (mk a₁ a₂ a₃ a₄ s).ca₃ = a₃ := rfl
@[simp] theorem ca₄_mk (a₁ a₂ a₃ a₄ s : F) : (mk a₁ a₂ a₃ a₄ s).ca₄ = a₄ := rfl
@[simp] theorem cs_mk (a₁ a₂ a₃ a₄ s : F) : (mk a₁ a₂ a₃ a₄ s).cs = s := rfl

variable [CommRing F]

instance instAddCommGroup : AddCommGroup (TheoremATypeIIIModel F) :=
  inferInstanceAs (AddCommGroup (TheoremATypeIIICarrier F))

instance instModule : Module F (TheoremATypeIIIModel F) :=
  inferInstanceAs (Module F (TheoremATypeIIICarrier F))

@[simp] theorem ca₁_zero : (0 : TheoremATypeIIIModel F).ca₁ = 0 := rfl
@[simp] theorem ca₂_zero : (0 : TheoremATypeIIIModel F).ca₂ = 0 := rfl
@[simp] theorem ca₃_zero : (0 : TheoremATypeIIIModel F).ca₃ = 0 := rfl
@[simp] theorem ca₄_zero : (0 : TheoremATypeIIIModel F).ca₄ = 0 := rfl
@[simp] theorem cs_zero : (0 : TheoremATypeIIIModel F).cs = 0 := rfl
@[simp] theorem ca₁_add (u v : TheoremATypeIIIModel F) : (u + v).ca₁ = u.ca₁ + v.ca₁ := rfl
@[simp] theorem ca₂_add (u v : TheoremATypeIIIModel F) : (u + v).ca₂ = u.ca₂ + v.ca₂ := rfl
@[simp] theorem ca₃_add (u v : TheoremATypeIIIModel F) : (u + v).ca₃ = u.ca₃ + v.ca₃ := rfl
@[simp] theorem ca₄_add (u v : TheoremATypeIIIModel F) : (u + v).ca₄ = u.ca₄ + v.ca₄ := rfl
@[simp] theorem cs_add (u v : TheoremATypeIIIModel F) : (u + v).cs = u.cs + v.cs := rfl
@[simp] theorem ca₁_smul (r : F) (u : TheoremATypeIIIModel F) : (r • u).ca₁ = r * u.ca₁ := rfl
@[simp] theorem ca₂_smul (r : F) (u : TheoremATypeIIIModel F) : (r • u).ca₂ = r * u.ca₂ := rfl
@[simp] theorem ca₃_smul (r : F) (u : TheoremATypeIIIModel F) : (r • u).ca₃ = r * u.ca₃ := rfl
@[simp] theorem ca₄_smul (r : F) (u : TheoremATypeIIIModel F) : (r • u).ca₄ = r * u.ca₄ := rfl
@[simp] theorem cs_smul (r : F) (u : TheoremATypeIIIModel F) : (r • u).cs = r * u.cs := rfl

instance instBracket : Bracket (TheoremATypeIIIModel F) (TheoremATypeIIIModel F) where
  bracket u v := theoremATypeIIIBracket false u v

@[simp] theorem ca₁_bracket (u v : TheoremATypeIIIModel F) :
    (⁅u, v⁆ : TheoremATypeIIIModel F).ca₁ = 0 := rfl
@[simp] theorem ca₂_bracket (u v : TheoremATypeIIIModel F) :
    (⁅u, v⁆ : TheoremATypeIIIModel F).ca₂ = u.ca₁ * v.ca₁ + u.cs * v.ca₁ + 0 := rfl
@[simp] theorem ca₃_bracket (u v : TheoremATypeIIIModel F) :
    (⁅u, v⁆ : TheoremATypeIIIModel F).ca₃ = u.ca₁ * v.ca₂ + u.cs * v.ca₂ := rfl
@[simp] theorem ca₄_bracket (u v : TheoremATypeIIIModel F) :
    (⁅u, v⁆ : TheoremATypeIIIModel F).ca₄ = u.ca₁ * v.ca₃ + u.cs * v.ca₃ + u.ca₁ * v.cs := rfl
@[simp] theorem cs_bracket (u v : TheoremATypeIIIModel F) :
    (⁅u, v⁆ : TheoremATypeIIIModel F).cs = 0 := rfl

/-- With the repaired rule `[a_1, s] = \tau a_{n - t + 2} = a_4` (`usePrinted = false`),
`TheoremATypeIIIModel F` satisfies the left Leibniz identity and forms a `LeftLeibnizRing`. -/
instance instLeftLeibnizRing : LeftLeibnizRing (TheoremATypeIIIModel F) where
  add_lie _ _ _ := by ext <;> simp <;> ring
  lie_add _ _ _ := by ext <;> simp <;> ring
  leibniz_lie _ _ _ := by ext <;> simp <;> ring

instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra F (TheoremATypeIIIModel F) where
  smul_lie _ _ _ := by ext <;> simp <;> ring
  lie_smul _ _ _ := by ext <;> simp <;> ring

variable (F) in
/-- Basis element `a_1 = (1, 0, 0, 0, 0)` of `TheoremATypeIIIModel F`. -/
def e₁ : TheoremATypeIIIModel F := mk 1 0 0 0 0
variable (F) in
/-- Complement element `s = (0, 0, 0, 0, 1)` of `TheoremATypeIIIModel F`. -/
def eS : TheoremATypeIIIModel F := mk 0 0 0 0 1

/-- On `TheoremATypeIIIModel F`, the left Leibniz identity holds on `(a_1, s, s)` with both sides
equal to `0` (`[a_1, s] = a_4` and `[s, a_4] = 0`). -/
theorem leibniz_on_a1_s_s :
    ⁅e₁ F, ⁅eS F, eS F⁆⁆ = 0 ∧ ⁅⁅e₁ F, eS F⁆, eS F⁆ + ⁅eS F, ⁅e₁ F, eS F⁆⁆ = 0 := by
  refine ⟨?_, ?_⟩ <;> ext <;> simp [e₁, eS]

/-- `TheoremATypeIIIModel F` is nilpotent (`\gamma_5 = ⊥`). -/
theorem isNilpotent : IsNilpotent F (TheoremATypeIIIModel F) := by
  have h2 : ∀ v ∈ LeftLeibnizAlgebra.lowerCentralSeries F (TheoremATypeIIIModel F)
      ((2 : ℕ) : Ordinal.{u}), v.ca₁ = 0 ∧ v.cs = 0 := by
    intro v hv
    rw [Nat.cast_two, LeftLeibnizAlgebra.lowerCentralSeries_two,
      LeftLeibnizAlgebra.derivedIdeal_toSubmodule] at hv
    induction hv using Submodule.span_induction with
    | mem _ h => obtain ⟨_, _, _, _, rfl⟩ := h; exact ⟨rfl, rfl⟩
    | zero => exact ⟨rfl, rfl⟩
    | add _ _ _ _ ha hb => exact ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
    | smul r _ _ ha => exact ⟨by simp [ha.1], by simp [ha.2]⟩
  have h3 : ∀ v ∈ LeftLeibnizAlgebra.lowerCentralSeries F (TheoremATypeIIIModel F)
      ((3 : ℕ) : Ordinal.{u}), v.ca₁ = 0 ∧ v.cs = 0 ∧ v.ca₂ = 0 := by
    intro v hv
    have hord : (1 : Ordinal.{u}) ≤ ((2 : ℕ) : Ordinal.{u}) := by exact_mod_cast (by decide : 1 ≤ 2)
    rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.cast_add_one 2,
      LeftLeibnizAlgebra.lowerCentralSeries_add_one hord] at hv
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨u, _, w, hw, rfl⟩ := h
      obtain ⟨hwa1, _⟩ := h2 w hw
      exact ⟨rfl, rfl, by simp [hwa1]⟩
    | zero => exact ⟨rfl, rfl, rfl⟩
    | add _ _ _ _ ha hb =>
      exact ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
    | smul r _ _ ha => exact ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2]⟩
  have h4 : ∀ v ∈ LeftLeibnizAlgebra.lowerCentralSeries F (TheoremATypeIIIModel F)
      ((4 : ℕ) : Ordinal.{u}), v.ca₁ = 0 ∧ v.cs = 0 ∧ v.ca₂ = 0 ∧ v.ca₃ = 0 := by
    intro v hv
    have hord : (1 : Ordinal.{u}) ≤ ((3 : ℕ) : Ordinal.{u}) := by exact_mod_cast (by decide : 1 ≤ 3)
    rw [show (4 : ℕ) = 3 + 1 from rfl, Nat.cast_add_one 3,
      LeftLeibnizAlgebra.lowerCentralSeries_add_one hord] at hv
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨u, _, w, hw, rfl⟩ := h
      obtain ⟨hwa1, _, hwa2⟩ := h3 w hw
      exact ⟨rfl, rfl, by simp [hwa1], by simp [hwa2]⟩
    | zero => exact ⟨rfl, rfl, rfl, rfl⟩
    | add _ _ _ _ ha hb =>
      exact ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1],
             by simp [ha.2.2.1, hb.2.2.1], by simp [ha.2.2.2, hb.2.2.2]⟩
    | smul r _ _ ha =>
      exact ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2.1], by simp [ha.2.2.2]⟩
  refine ⟨4, eq_bot_iff.mpr ?_⟩
  have hord : (1 : Ordinal.{u}) ≤ ((4 : ℕ) : Ordinal.{u}) := by exact_mod_cast (by decide : 1 ≤ 4)
  rw [Nat.cast_add_one 4, LeftLeibnizAlgebra.lowerCentralSeries_add_one hord,
    LeftLeibnizAlgebra.bracketSubmodule_le_iff]
  intro u _ v hv
  obtain ⟨hva1, hvs, hva2, hva3⟩ := h4 v hv
  rw [Submodule.mem_bot]
  ext <;> simp [hva1, hvs, hva2, hva3]

variable (F) in
/-- Linear equivalence `TheoremATypeIIIModel F ≃ₗ[F] ((F × F) × (F × F)) × F`. -/
def linearEquivProd5 : TheoremATypeIIIModel F ≃ₗ[F] ((F × F) × (F × F)) × F where
  toFun u := (((u.ca₁, u.ca₂), (u.ca₃, u.ca₄)), u.cs)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := mk p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem finrank_eq {K₀ : Type u} [Field K₀] :
    Module.finrank K₀ (TheoremATypeIIIModel K₀) = 4 + 1 := by
  simp only [(linearEquivProd5 K₀).finrank_eq, Module.finrank_prod, Module.finrank_self]

variable (F) in
/-- The `4`-dimensional cyclic subalgebra `K = {u | u.cs = 0}` of `TheoremATypeIIIModel F`. -/
def KSubalgebra : LeftLeibnizSubalgebra F (TheoremATypeIIIModel F) where
  carrier := {u | u.cs = 0}
  add_mem' {u v} hu hv := by change u.cs + v.cs = 0; rw [hu, hv, add_zero]
  zero_mem' := rfl
  smul_mem' r {u} hu := by change r * u.cs = 0; rw [hu, mul_zero]
  lie_mem' {u v} _ _ := rfl

theorem kSubalgebra_eq_cyclicSubalgebra :
    KSubalgebra F = cyclicSubalgebra F (e₁ F) := by
  refine le_antisymm ?_ ?_
  · intro u hu
    change u.cs = 0 at hu
    have hln1 : ln 1 (e₁ F) = mk 1 0 0 0 0 := rfl
    have hln2 : ln 2 (e₁ F) = mk 0 1 0 0 0 := by ext <;> simp [e₁]
    have hln3 : ln 3 (e₁ F) = mk 0 0 1 0 0 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, ln_succ_of_pos (by decide : 1 ≤ 2), hln2]
      ext <;> simp [e₁]
    have hln4 : ln 4 (e₁ F) = mk 0 0 0 1 0 := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, ln_succ_of_pos (by decide : 1 ≤ 3), hln3]
      ext <;> simp [e₁]
    have hu_eq : u = u.ca₁ • ln 1 (e₁ F) + u.ca₂ • ln 2 (e₁ F) +
        u.ca₃ • ln 3 (e₁ F) + u.ca₄ • ln 4 (e₁ F) := by
      rw [hln1, hln2, hln3, hln4]; ext <;> simp [hu]
    rw [hu_eq]
    refine Submodule.add_mem (cyclicSubalgebra F (e₁ F)).toSubmodule
      (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (ln_mem_cyclicSubalgebra _ 1)
    · exact Submodule.smul_mem _ _ (ln_mem_cyclicSubalgebra _ 2)
    · exact Submodule.smul_mem _ _ (ln_mem_cyclicSubalgebra _ 3)
    · exact Submodule.smul_mem _ _ (ln_mem_cyclicSubalgebra _ 4)
  · rw [cyclicSubalgebra_le_iff]; rfl

theorem isCyclicSubalgebra_kSubalgebra :
    IsCyclicSubalgebra F (KSubalgebra F) :=
  ⟨e₁ F, kSubalgebra_eq_cyclicSubalgebra⟩

theorem isMaximalSubalgebra_kSubalgebra {K₀ : Type u} [Field K₀] :
    IsMaximalSubalgebra (KSubalgebra K₀) := by
  refine ⟨lt_of_le_of_ne le_top fun htop ↦ ?_, fun M hlt ↦ ?_⟩
  · have hs : eS K₀ ∈ KSubalgebra K₀ := by rw [htop]; trivial
    exact one_ne_zero hs
  · obtain ⟨hKM, hnot⟩ := lt_iff_le_not_ge.mp hlt
    obtain ⟨m, hmM, hmK⟩ := Set.not_subset.mp hnot
    have hms : m.cs ≠ 0 := hmK
    let m₀ : TheoremATypeIIIModel K₀ := mk m.ca₁ m.ca₂ m.ca₃ m.ca₄ 0
    have hm₀K : m₀ ∈ KSubalgebra K₀ := rfl
    have hsubM : m - m₀ ∈ M := Submodule.sub_mem M.toSubmodule hmM (hKM hm₀K)
    have hsub_eq : m.cs • eS K₀ = m - m₀ :=
      eq_sub_iff_add_eq'.mpr (by ext <;> simp [m₀, eS])
    rw [← hsub_eq] at hsubM
    have hsM : eS K₀ ∈ M := by
      simpa [smul_smul, inv_mul_cancel₀ hms] using Submodule.smul_mem M.toSubmodule (m.cs)⁻¹ hsubM
    rw [eq_top_iff]
    intro u _
    let u₀ : TheoremATypeIIIModel K₀ := mk u.ca₁ u.ca₂ u.ca₃ u.ca₄ 0
    have hu₀K : u₀ ∈ KSubalgebra K₀ := rfl
    have hu_eq : u = u₀ + u.cs • eS K₀ := by ext <;> simp [u₀, eS]
    rw [hu_eq]
    exact Submodule.add_mem M.toSubmodule (hKM hu₀K) (Submodule.smul_mem M.toSubmodule u.cs hsM)

/-- Joint non-vacuity of all hypotheses of Theorem 1 (`theoremA`) on `TheoremATypeIIIModel F`
(`n = 4 ≥ 2`). -/
theorem joint_nonvacuity_theoremA {K₀ : Type u} [Field K₀] :
    IsNilpotent K₀ (TheoremATypeIIIModel K₀) ∧
    Module.finrank K₀ (TheoremATypeIIIModel K₀) = 4 + 1 ∧
    (2 ≤ 4) ∧
    IsMaximalSubalgebra (KSubalgebra K₀) ∧
    IsCyclicSubalgebra K₀ (KSubalgebra K₀) :=
  ⟨isNilpotent, finrank_eq, by decide, isMaximalSubalgebra_kSubalgebra,
   isCyclicSubalgebra_kSubalgebra⟩

/-- No complement `d ∉ KSubalgebra K₀` centralizes `e₁ K₀`. -/
theorem no_central_complement {K₀ : Type u} [Field K₀] {d : TheoremATypeIIIModel K₀}
    (hd : d ∉ KSubalgebra K₀) (h1 : ⁅e₁ K₀, d⁆ = 0) (h2 : ⁅d, e₁ K₀⁆ = 0) : False := by
  have hds : d.cs ≠ 0 := hd
  have ha1 : d.ca₁ = 0 := by simpa [e₁] using congrArg ca₂ h1
  have hsum : d.ca₁ + d.cs = 0 := by simpa [e₁] using congrArg ca₂ h2
  rw [ha1, zero_add] at hsum
  exact hds hsum

theorem not_isTheoremATypeI {K₀ : Type u} [Field K₀] :
    ¬ IsTheoremATypeI K₀ (TheoremATypeIIIModel K₀) (KSubalgebra K₀) 4 := by
  rintro ⟨_, d, hsup, _, _, _, _, hcent⟩
  have hd : d ∉ KSubalgebra K₀ := fun hdK ↦ by
    have hle : (KSubalgebra K₀).toSubmodule ⊔ Submodule.span K₀ {d} ≤
        (KSubalgebra K₀).toSubmodule :=
      sup_le le_rfl ((Submodule.span_singleton_le_iff_mem _ _).mpr hdK)
    have hs : eS K₀ ∈ KSubalgebra K₀ := hle (by rw [hsup]; trivial)
    exact one_ne_zero hs
  obtain ⟨h1, h2⟩ := hcent (e₁ K₀) rfl
  exact no_central_complement hd h1 h2

theorem not_isTheoremATypeII {K₀ : Type u} [Field K₀] :
    ¬ IsTheoremATypeII K₀ (TheoremATypeIIIModel K₀) (KSubalgebra K₀) 4 := by
  rintro ⟨_, d, _, _, hsup, _, _, _, _, _, _, _, hcent⟩
  have hd : d ∉ KSubalgebra K₀ := fun hdK ↦ by
    have hle : (KSubalgebra K₀).toSubmodule ⊔ Submodule.span K₀ {d} ≤
        (KSubalgebra K₀).toSubmodule :=
      sup_le le_rfl ((Submodule.span_singleton_le_iff_mem _ _).mpr hdK)
    have hs : eS K₀ ∈ KSubalgebra K₀ := hle (by rw [hsup]; trivial)
    exact one_ne_zero hs
  obtain ⟨h1, h2⟩ := hcent (e₁ K₀) rfl d (self_mem_cyclicSubalgebra d)
  exact no_central_complement hd h1 h2

theorem ca₂_sum {ι : Type*} (t : Finset ι) (f : ι → TheoremATypeIIIModel F) :
    (∑ i ∈ t, f i).ca₂ = ∑ i ∈ t, (f i).ca₂ := by
  classical
  induction t using Finset.induction with
  | empty => rfl
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ca₂_add, ih]

/-- **Erratum 1 classification-level disproof** (`main.tex`, lines 80–98 and 528):
Over any field `K₀`, the `5`-dimensional nilpotent left Leibniz algebra `TheoremATypeIIIModel K₀`
satisfies all hypotheses of Theorem 1 (`joint_nonvacuity_theoremA`), yet fails the printed
classification `IsTheoremATypeI ∨ IsTheoremATypeII ∨ IsTheoremATypeIIIPrinted` (where Type (iii)
specifies `[a_1, s] = \tau a_{n - t}`). -/
theorem refutes_printed_theoremA {K₀ : Type u} [Field K₀] :
    ¬ (IsTheoremATypeI K₀ (TheoremATypeIIIModel K₀) (KSubalgebra K₀) 4 ∨
       IsTheoremATypeII K₀ (TheoremATypeIIIModel K₀) (KSubalgebra K₀) 4 ∨
       IsTheoremATypeIIIPrinted K₀ (TheoremATypeIIIModel K₀) (KSubalgebra K₀) 4) := by
  rintro (hI | hII | hIII)
  · exact not_isTheoremATypeI hI
  · exact not_isTheoremATypeII hII
  · obtain ⟨b, s', t, γ, τ, ht2, ht4, _, hsup_cyc, _, hss', hs'_le, _, ha1_s', _⟩ := hIII
    have hs'_s : s'.cs ≠ 0 := fun hs0 ↦ by
      have hsK : s' ∈ KSubalgebra K₀ := hs0
      have hcyc_le : (cyclicSubalgebra K₀ s').toSubmodule ≤ (KSubalgebra K₀).toSubmodule :=
        (cyclicSubalgebra_le_iff.mpr hsK)
      have hle : (KSubalgebra K₀).toSubmodule ⊔ (cyclicSubalgebra K₀ s').toSubmodule ≤
          (KSubalgebra K₀).toSubmodule := sup_le le_rfl hcyc_le
      have heS : eS K₀ ∈ KSubalgebra K₀ := hle (by rw [hsup_cyc]; trivial)
      exact one_ne_zero heS
    have hs'_a1 : s'.ca₁ = 0 := by
      have h2 := congrArg ca₂ hss'
      simp only [ca₂_bracket, ca₂_zero, add_zero] at h2
      have hfac : (s'.ca₁ + s'.cs) * s'.ca₁ = 0 := by rw [add_mul]; exact h2
      rcases mul_eq_zero.mp hfac with hsum | hzero
      · have h4 := congrArg ca₄ hss'
        simp only [ca₄_bracket, ca₄_zero] at h4
        have hsum' : s'.ca₁ = -s'.cs := eq_neg_of_add_eq_zero_left hsum
        rw [hsum'] at h4
        have hsq : -(s'.cs * s'.cs) = 0 := by rw [← h4]; ring
        exact False.elim (hs'_s (mul_self_eq_zero.mp (neg_eq_zero.mp hsq)))
      · exact hzero
    have hs'_a2 : s'.ca₂ = 0 := by
      have h3 := congrArg ca₃ hss'
      simp only [ca₃_bracket, ca₃_zero, hs'_a1, zero_mul, zero_add] at h3
      exact (mul_eq_zero.mp h3).resolve_left hs'_s
    have hs'_a3 : s'.ca₃ = 0 := by
      have h4 := congrArg ca₄ hss'
      simp only [ca₄_bracket, ca₄_zero, hs'_a1, zero_mul, zero_add, add_zero] at h4
      exact (mul_eq_zero.mp h4).resolve_left hs'_s
    let x₁ : TheoremATypeIIIModel K₀ := (b.elem 1 : TheoremATypeIIIModel K₀)
    have hx₁_s : x₁.cs = 0 := (b.elem 1).2
    have hstep12 : ⁅x₁, x₁⁆ = (b.elem 2 : TheoremATypeIIIModel K₀) :=
      congrArg Subtype.val (b.lie_elem_one_of_lt le_rfl (by decide : 1 < 4))
    have hstep13 : ⁅x₁, (b.elem 2 : TheoremATypeIIIModel K₀)⁆ =
        (b.elem 3 : TheoremATypeIIIModel K₀) :=
      congrArg Subtype.val (b.lie_elem_one_of_lt (by decide : 1 ≤ 2) (by decide : 2 < 4))
    have hstep14 : ⁅x₁, (b.elem 3 : TheoremATypeIIIModel K₀)⁆ =
        (b.elem 4 : TheoremATypeIIIModel K₀) :=
      congrArg Subtype.val (b.lie_elem_one_of_lt (by decide : 1 ≤ 3) (by decide : 3 < 4))
    have hx₁_a1 : x₁.ca₁ ≠ 0 := fun h0 ↦ by
      have hb2_zero : (b.elem 2 : TheoremATypeIIIModel K₀) = 0 := by
        rw [← hstep12]; ext <;> simp [h0, hx₁_s]
      have hb2_ne : b.elem 2 ≠ 0 := by
        rw [b.elem_of_mem (by decide) (by decide)]; exact b.basis.ne_zero ⟨1, by decide⟩
      exact hb2_ne (Subtype.ext hb2_zero)
    have hx₂_a1 : (b.elem 2 : TheoremATypeIIIModel K₀).ca₁ = 0 := by
      rw [← hstep12]; exact ca₁_bracket x₁ x₁
    have hx₂_a2 : (b.elem 2 : TheoremATypeIIIModel K₀).ca₂ = x₁.ca₁ * x₁.ca₁ := by
      rw [← hstep12]; simp [hx₁_s]
    have hx₃_a1 : (b.elem 3 : TheoremATypeIIIModel K₀).ca₁ = 0 := by
      rw [← hstep13]; exact ca₁_bracket x₁ _
    have hx₃_a2 : (b.elem 3 : TheoremATypeIIIModel K₀).ca₂ = 0 := by
      rw [← hstep13]; simp [hx₂_a1]
    have hx₄_a2 : (b.elem 4 : TheoremATypeIIIModel K₀).ca₂ = 0 := by
      rw [← hstep14]; simp [hx₃_a1]
    have ht_eq2 : t = 2 := by
      by_contra hne
      have ht3 : 3 ≤ t := by omega
      have hrel := hs'_le 1 le_rfl (by omega)
      have hca2 := congrArg ca₂ hrel
      rw [ca₂_bracket, hs'_a1, zero_mul, zero_add, add_zero, ca₂_add, ca₂_sum] at hca2
      have hterm0 : ∀ j : ℕ, 3 ≤ j → j ≤ 4 →
          (b.elem j : TheoremATypeIIIModel K₀).ca₂ = 0 := fun j hj3 hj4 ↦ by
        interval_cases j
        · exact hx₃_a2
        · exact hx₄_a2
      have hhead : (b.elem (t + 1 - 1) : TheoremATypeIIIModel K₀).ca₂ = 0 :=
        hterm0 (t + 1 - 1) (by omega) (by omega)
      have htail : ∑ j ∈ Finset.Icc (t + 1) 4,
          (γ (j - 1 + 1) • (b.elem j : TheoremATypeIIIModel K₀)).ca₂ = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
          rw [ca₂_smul, hterm0 j (by omega) hj2, mul_zero]
      rw [hhead, htail, add_zero] at hca2
      exact mul_ne_zero hs'_s hx₁_a1 hca2
    rw [ht_eq2] at ha1_s'
    have hca2 := congrArg ca₂ ha1_s'
    simp only [ca₂_bracket, hs'_a1, mul_zero, add_zero, ca₂_smul, hx₂_a2] at hca2
    have hτ : τ = 0 :=
      (mul_eq_zero.mp hca2.symm).resolve_right (mul_ne_zero hx₁_a1 hx₁_a1)
    rw [hτ, zero_smul] at ha1_s'
    have hca4 := congrArg ca₄ ha1_s'
    simp only [ca₄_bracket, hs'_a3, mul_zero, zero_add, ca₄_zero] at hca4
    exact mul_ne_zero hx₁_a1 hs'_s hca4

end TheoremATypeIIIModel
end Erratum1IndexShift

/-! ### Erratum 2: Boundary Case `t = n` Where `[s, s] = 0` Fails (`main.tex`, lines 87, 519–532) -/

section Erratum2BoundaryTeqN

/-- Concrete `4`-dimensional nilpotent left Leibniz algebra `L = span_F {a_1, a_2, a_3, d}`
(`n = 3, t = 3`) with `[a_1, a_1] = a_2`, `[a_1, a_2] = a_3`, `[d, a_1] = a_3`, `[d, d] = a_3`
(all other basis brackets `0`). Realizes the `t = n` boundary case of Theorem 1(iii) (`main.tex`,
lines 87, 519–532) where no complement `s ∉ K` satisfies `[s, s] = 0`. -/
@[ext] structure TheoremATypeIIITeqNModel (F : Type u) where
  /-- Coordinate along `a_1`. -/ a₁ : F
  /-- Coordinate along `a_2`. -/ a₂ : F
  /-- Coordinate along `a_3`. -/ a₃ : F
  /-- Coordinate along `d`. -/ d : F

namespace TheoremATypeIIITeqNModel
variable {F : Type u} [CommRing F]

instance instZero : Zero (TheoremATypeIIITeqNModel F) := ⟨⟨0, 0, 0, 0⟩⟩
instance instAdd : Add (TheoremATypeIIITeqNModel F) :=
  ⟨fun u v ↦ ⟨u.a₁ + v.a₁, u.a₂ + v.a₂, u.a₃ + v.a₃, u.d + v.d⟩⟩
instance instNeg : Neg (TheoremATypeIIITeqNModel F) :=
  ⟨fun u ↦ ⟨-u.a₁, -u.a₂, -u.a₃, -u.d⟩⟩
instance instSub : Sub (TheoremATypeIIITeqNModel F) :=
  ⟨fun u v ↦ ⟨u.a₁ - v.a₁, u.a₂ - v.a₂, u.a₃ - v.a₃, u.d - v.d⟩⟩
instance instSMul {R : Type*} [SMul R F] : SMul R (TheoremATypeIIITeqNModel F) :=
  ⟨fun r u ↦ ⟨r • u.a₁, r • u.a₂, r • u.a₃, r • u.d⟩⟩

@[simp] theorem a₁_zero : (0 : TheoremATypeIIITeqNModel F).a₁ = 0 := rfl
@[simp] theorem a₂_zero : (0 : TheoremATypeIIITeqNModel F).a₂ = 0 := rfl
@[simp] theorem a₃_zero : (0 : TheoremATypeIIITeqNModel F).a₃ = 0 := rfl
@[simp] theorem d_zero : (0 : TheoremATypeIIITeqNModel F).d = 0 := rfl
@[simp] theorem a₁_add (u v : TheoremATypeIIITeqNModel F) : (u + v).a₁ = u.a₁ + v.a₁ := rfl
@[simp] theorem a₂_add (u v : TheoremATypeIIITeqNModel F) : (u + v).a₂ = u.a₂ + v.a₂ := rfl
@[simp] theorem a₃_add (u v : TheoremATypeIIITeqNModel F) : (u + v).a₃ = u.a₃ + v.a₃ := rfl
@[simp] theorem d_add (u v : TheoremATypeIIITeqNModel F) : (u + v).d = u.d + v.d := rfl
@[simp] theorem a₁_smul (r : F) (u : TheoremATypeIIITeqNModel F) : (r • u).a₁ = r * u.a₁ := rfl
@[simp] theorem a₂_smul (r : F) (u : TheoremATypeIIITeqNModel F) : (r • u).a₂ = r * u.a₂ := rfl
@[simp] theorem a₃_smul (r : F) (u : TheoremATypeIIITeqNModel F) : (r • u).a₃ = r * u.a₃ := rfl
@[simp] theorem d_smul (r : F) (u : TheoremATypeIIITeqNModel F) : (r • u).d = r * u.d := rfl

instance instAddCommGroup : AddCommGroup (TheoremATypeIIITeqNModel F) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  add_comm _ _ := by ext <;> exact add_comm _ _

instance instModule : Module F (TheoremATypeIIITeqNModel F) where
  one_smul _ := by ext <;> exact one_smul F _
  mul_smul _ _ _ := by ext <;> exact mul_smul _ _ _
  smul_zero _ := by ext <;> exact smul_zero _
  smul_add _ _ _ := by ext <;> exact smul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_smul _ _ _
  zero_smul _ := by ext <;> exact zero_smul F _

instance instBracket : Bracket (TheoremATypeIIITeqNModel F) (TheoremATypeIIITeqNModel F) where
  bracket u v := ⟨0, u.a₁ * v.a₁, u.a₁ * v.a₂ + u.d * v.a₁ + u.d * v.d, 0⟩

@[simp] theorem a₁_bracket (u v : TheoremATypeIIITeqNModel F) :
    (⁅u, v⁆ : TheoremATypeIIITeqNModel F).a₁ = 0 := rfl
@[simp] theorem a₂_bracket (u v : TheoremATypeIIITeqNModel F) :
    (⁅u, v⁆ : TheoremATypeIIITeqNModel F).a₂ = u.a₁ * v.a₁ := rfl
@[simp] theorem a₃_bracket (u v : TheoremATypeIIITeqNModel F) :
    (⁅u, v⁆ : TheoremATypeIIITeqNModel F).a₃ = u.a₁ * v.a₂ + u.d * v.a₁ + u.d * v.d := rfl
@[simp] theorem d_bracket (u v : TheoremATypeIIITeqNModel F) :
    (⁅u, v⁆ : TheoremATypeIIITeqNModel F).d = 0 := rfl

instance instLeftLeibnizRing : LeftLeibnizRing (TheoremATypeIIITeqNModel F) where
  add_lie _ _ _ := by ext <;> simp <;> ring
  lie_add _ _ _ := by ext <;> simp <;> ring
  leibniz_lie _ _ _ := by ext <;> simp; ring

instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra F (TheoremATypeIIITeqNModel F) where
  smul_lie _ _ _ := by ext <;> simp <;> ring
  lie_smul _ _ _ := by ext <;> simp <;> ring

variable (F) in
/-- Basis element `a_1 = (1, 0, 0, 0)` of `TheoremATypeIIITeqNModel F`. -/
def e₁ : TheoremATypeIIITeqNModel F := ⟨1, 0, 0, 0⟩
variable (F) in
/-- Complement element `d = (0, 0, 0, 1)` of `TheoremATypeIIITeqNModel F`. -/
def eD : TheoremATypeIIITeqNModel F := ⟨0, 0, 0, 1⟩

/-- `TheoremATypeIIITeqNModel F` is nilpotent (`\gamma_4 = ⊥`). -/
theorem isNilpotent : IsNilpotent F (TheoremATypeIIITeqNModel F) := by
  have h2 : ∀ v ∈ LeftLeibnizAlgebra.lowerCentralSeries F (TheoremATypeIIITeqNModel F)
      ((2 : ℕ) : Ordinal.{u}), v.a₁ = 0 ∧ v.d = 0 := by
    intro v hv
    rw [Nat.cast_two, LeftLeibnizAlgebra.lowerCentralSeries_two,
      LeftLeibnizAlgebra.derivedIdeal_toSubmodule] at hv
    induction hv using Submodule.span_induction with
    | mem _ h => obtain ⟨_, _, _, _, rfl⟩ := h; exact ⟨rfl, rfl⟩
    | zero => exact ⟨rfl, rfl⟩
    | add _ _ _ _ ha hb => exact ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
    | smul r _ _ ha => exact ⟨by simp [ha.1], by simp [ha.2]⟩
  have h3 : ∀ v ∈ LeftLeibnizAlgebra.lowerCentralSeries F (TheoremATypeIIITeqNModel F)
      ((3 : ℕ) : Ordinal.{u}), v.a₁ = 0 ∧ v.d = 0 ∧ v.a₂ = 0 := by
    intro v hv
    have hord : (1 : Ordinal.{u}) ≤ ((2 : ℕ) : Ordinal.{u}) := by exact_mod_cast (by decide : 1 ≤ 2)
    rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.cast_add_one 2,
      LeftLeibnizAlgebra.lowerCentralSeries_add_one hord] at hv
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨_, _, w, hw, rfl⟩ := h
      obtain ⟨hwa1, _⟩ := h2 w hw
      exact ⟨rfl, rfl, by simp [hwa1]⟩
    | zero => exact ⟨rfl, rfl, rfl⟩
    | add _ _ _ _ ha hb =>
      exact ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
    | smul r _ _ ha => exact ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2]⟩
  refine ⟨3, eq_bot_iff.mpr ?_⟩
  have hord : (1 : Ordinal.{u}) ≤ ((3 : ℕ) : Ordinal.{u}) := by exact_mod_cast (by decide : 1 ≤ 3)
  rw [Nat.cast_add_one 3, LeftLeibnizAlgebra.lowerCentralSeries_add_one hord,
    LeftLeibnizAlgebra.bracketSubmodule_le_iff]
  intro u _ v hv
  obtain ⟨hva1, hvd, hva2⟩ := h3 v hv
  rw [Submodule.mem_bot]
  ext <;> simp [hva1, hvd, hva2]

variable (F) in
/-- Linear equivalence `TheoremATypeIIITeqNModel F ≃ₗ[F] (F × F) × (F × F)`. -/
def linearEquivProd4 : TheoremATypeIIITeqNModel F ≃ₗ[F] (F × F) × (F × F) where
  toFun u := ((u.a₁, u.a₂), (u.a₃, u.d))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem finrank_eq {K₀ : Type u} [Field K₀] :
    Module.finrank K₀ (TheoremATypeIIITeqNModel K₀) = 3 + 1 := by
  simp only [(linearEquivProd4 K₀).finrank_eq, Module.finrank_prod, Module.finrank_self]

variable (F) in
/-- The `3`-dimensional cyclic subalgebra `K = {u | u.d = 0}` of `TheoremATypeIIITeqNModel F`. -/
def KSubalgebra : LeftLeibnizSubalgebra F (TheoremATypeIIITeqNModel F) where
  carrier := {u | u.d = 0}
  add_mem' {u v} hu hv := by change u.d + v.d = 0; rw [hu, hv, add_zero]
  zero_mem' := rfl
  smul_mem' r {u} hu := by change r * u.d = 0; rw [hu, mul_zero]
  lie_mem' {u v} _ _ := rfl

theorem kSubalgebra_eq_cyclicSubalgebra :
    KSubalgebra F = cyclicSubalgebra F (e₁ F) := by
  refine le_antisymm ?_ ?_
  · intro u hu
    change u.d = 0 at hu
    have hln1 : ln 1 (e₁ F) = ⟨1, 0, 0, 0⟩ := rfl
    have hln2 : ln 2 (e₁ F) = ⟨0, 1, 0, 0⟩ := by ext <;> simp [e₁]
    have hln3 : ln 3 (e₁ F) = ⟨0, 0, 1, 0⟩ := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, ln_succ_of_pos (by decide : 1 ≤ 2), hln2]
      ext <;> simp [e₁]
    have hu_eq : u = u.a₁ • ln 1 (e₁ F) + u.a₂ • ln 2 (e₁ F) + u.a₃ • ln 3 (e₁ F) := by
      rw [hln1, hln2, hln3]; ext <;> simp [hu]
    rw [hu_eq]
    refine Submodule.add_mem (cyclicSubalgebra F (e₁ F)).toSubmodule
      (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (ln_mem_cyclicSubalgebra _ 1)
    · exact Submodule.smul_mem _ _ (ln_mem_cyclicSubalgebra _ 2)
    · exact Submodule.smul_mem _ _ (ln_mem_cyclicSubalgebra _ 3)
  · rw [cyclicSubalgebra_le_iff]; rfl

theorem isCyclicSubalgebra_kSubalgebra :
    IsCyclicSubalgebra F (KSubalgebra F) :=
  ⟨e₁ F, kSubalgebra_eq_cyclicSubalgebra⟩

theorem isMaximalSubalgebra_kSubalgebra {K₀ : Type u} [Field K₀] :
    IsMaximalSubalgebra (KSubalgebra K₀) := by
  refine ⟨lt_of_le_of_ne le_top fun htop ↦ ?_, fun M hlt ↦ ?_⟩
  · have hd : eD K₀ ∈ KSubalgebra K₀ := by rw [htop]; trivial
    exact one_ne_zero hd
  · obtain ⟨hKM, hnot⟩ := lt_iff_le_not_ge.mp hlt
    obtain ⟨m, hmM, hmK⟩ := Set.not_subset.mp hnot
    have hmd : m.d ≠ 0 := hmK
    let m₀ : TheoremATypeIIITeqNModel K₀ := ⟨m.a₁, m.a₂, m.a₃, 0⟩
    have hm₀K : m₀ ∈ KSubalgebra K₀ := rfl
    have hsubM : m - m₀ ∈ M := Submodule.sub_mem M.toSubmodule hmM (hKM hm₀K)
    have hsub_eq : m.d • eD K₀ = m - m₀ :=
      eq_sub_iff_add_eq'.mpr (by ext <;> simp [m₀, eD])
    rw [← hsub_eq] at hsubM
    have hdM : eD K₀ ∈ M := by
      simpa [smul_smul, inv_mul_cancel₀ hmd] using Submodule.smul_mem M.toSubmodule (m.d)⁻¹ hsubM
    rw [eq_top_iff]
    intro u _
    let u₀ : TheoremATypeIIITeqNModel K₀ := ⟨u.a₁, u.a₂, u.a₃, 0⟩
    have hu₀K : u₀ ∈ KSubalgebra K₀ := rfl
    have hu_eq : u = u₀ + u.d • eD K₀ := by ext <;> simp [u₀, eD]
    rw [hu_eq]
    exact Submodule.add_mem M.toSubmodule (hKM hu₀K) (Submodule.smul_mem M.toSubmodule u.d hdM)

/-- Every element `s ∉ KSubalgebra K₀` satisfies `⁅s, s⁆ ≠ 0`. -/
theorem lie_self_ne_zero_of_notMem {K₀ : Type u} [Field K₀]
    {s : TheoremATypeIIITeqNModel K₀} (hs : s ∉ KSubalgebra K₀) :
    ⁅s, s⁆ ≠ 0 := by
  intro hss
  have hsd : s.d ≠ 0 := hs
  have ha1 : s.a₁ = 0 := mul_self_eq_zero.mp (by simpa using congrArg a₂ hss)
  have hd2 : s.d * s.d = 0 := by simpa [ha1] using congrArg a₃ hss
  exact hsd (mul_self_eq_zero.mp hd2)

/-- Joint non-vacuity of all hypotheses of Theorem 1 (`theoremA`) on `TheoremATypeIIITeqNModel K₀`
(`n = 3 ≥ 2`). -/
theorem joint_nonvacuity_theoremA_teqN {K₀ : Type u} [Field K₀] :
    IsNilpotent K₀ (TheoremATypeIIITeqNModel K₀) ∧
    Module.finrank K₀ (TheoremATypeIIITeqNModel K₀) = 3 + 1 ∧
    (2 ≤ 3) ∧
    IsMaximalSubalgebra (KSubalgebra K₀) ∧
    IsCyclicSubalgebra K₀ (KSubalgebra K₀) :=
  ⟨isNilpotent, finrank_eq, by decide, isMaximalSubalgebra_kSubalgebra,
   isCyclicSubalgebra_kSubalgebra⟩

/-- **Erratum 2 counterexample** (`main.tex`, lines 87 and 519–532):
Over any field `K₀`, `TheoremATypeIIITeqNModel K₀` satisfies every hypothesis of Theorem 1
(`joint_nonvacuity_theoremA_teqN`), is neither Type (i) nor Type (ii), admits no complement
`s ∉ K` with `[s, s] = 0`, and therefore fails `IsTheoremATypeIIIPrinted`. -/
theorem refutes_printed_theoremA_teqN {K₀ : Type u} [Field K₀] :
    ¬ IsTheoremATypeI K₀ (TheoremATypeIIITeqNModel K₀) (KSubalgebra K₀) 3 ∧
    ¬ IsTheoremATypeII K₀ (TheoremATypeIIITeqNModel K₀) (KSubalgebra K₀) 3 ∧
    (∀ s : TheoremATypeIIITeqNModel K₀, s ∉ KSubalgebra K₀ → ⁅s, s⁆ ≠ 0) ∧
    ¬ IsTheoremATypeIIIPrinted K₀ (TheoremATypeIIITeqNModel K₀) (KSubalgebra K₀) 3 := by
  refine ⟨?_, ?_, fun _ hs ↦ lie_self_ne_zero_of_notMem hs, ?_⟩
  · rintro ⟨_, d, hsup, _, hdd, _, _, _⟩
    have hd : d ∉ KSubalgebra K₀ := fun hdK ↦ by
      have hle : (KSubalgebra K₀).toSubmodule ⊔ Submodule.span K₀ {d} ≤
          (KSubalgebra K₀).toSubmodule :=
        sup_le le_rfl ((Submodule.span_singleton_le_iff_mem _ _).mpr hdK)
      have heD : eD K₀ ∈ KSubalgebra K₀ := hle (by rw [hsup]; trivial)
      exact one_ne_zero heD
    exact lie_self_ne_zero_of_notMem hd hdd
  · rintro ⟨_, d, _, _, hsup, _, _, _, _, _, _, _, hcent⟩
    have hd : d ∉ KSubalgebra K₀ := fun hdK ↦ by
      have hle : (KSubalgebra K₀).toSubmodule ⊔ Submodule.span K₀ {d} ≤
          (KSubalgebra K₀).toSubmodule :=
        sup_le le_rfl ((Submodule.span_singleton_le_iff_mem _ _).mpr hdK)
      have heD : eD K₀ ∈ KSubalgebra K₀ := hle (by rw [hsup]; trivial)
      exact one_ne_zero heD
    obtain ⟨h1, h2⟩ := hcent (e₁ K₀) rfl d (self_mem_cyclicSubalgebra d)
    have ha1 : d.a₁ = 0 := by simpa [e₁] using congrArg a₂ h1
    have hd0 : d.d = 0 := by simpa [e₁, ha1] using congrArg a₃ h2
    exact hd hd0
  · rintro ⟨_, s, _, _, _, _, _, _, hsup_cyc, _, hss, _, _, _, _⟩
    have hs : s ∉ KSubalgebra K₀ := fun hsK ↦ by
      have hle : (KSubalgebra K₀).toSubmodule ⊔ (cyclicSubalgebra K₀ s).toSubmodule ≤
          (KSubalgebra K₀).toSubmodule :=
        sup_le le_rfl (cyclicSubalgebra_le_iff.mpr hsK)
      have heD : eD K₀ ∈ KSubalgebra K₀ := hle (by rw [hsup_cyc]; trivial)
      exact one_ne_zero heD
    exact lie_self_ne_zero_of_notMem hs hss

end TheoremATypeIIITeqNModel
end Erratum2BoundaryTeqN

end Papers.arxiv_2104_03371
