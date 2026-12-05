module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Grätzer, "Atom-generated planar
   lattices", arXiv:2104.13532, https://arxiv.org/abs/2104.13532. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Atoms
public import Mathlib.Order.Sublattice
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Large Atom-Generated Planar Lattice Orders (`K_{m+2}` with Extra Atoms)

Formalizes the `(m + 1)`-shell 4-atom AGP lattices `K_{m+2}` with exact 6-element shells
`(alpha, beta, gamma, delta, eps, phi)` adjoined with `extra` outer atoms from Section 4
(``, ``) of G. Grätzer, *Atom-generated planar lattices*
(`arXiv:2104.13532v1`, `atomgen.tex`), under standard Lean axioms.

## Main declarations

- `AGPElem`, `fintypeCard_agpElem`, `natCard_agpElem`: 6-element-shell carrier of size
  `6 * m + 17 + extra`.
- `mirror`, `agpL1`, `agpL2`, `agpL1_inj`, `agpL2_inj`, `instPartialOrderAGPElem`: mirror
  involution, injective 2-realizer, and partial order.
- `agpSup`, `agpInf`, `instLatticeAGPElem`, `instBoundedOrderAGPElem`: explicit join, meet, and
  bounded lattice.
- `isAtom_agpElem_iff`, `card_atoms_agpElem`, `sublattice_closure_atoms_eq_top`: atom count
  `4 + extra`, shell order/join/meet identities, and atom-generation.
- `four_atom_nonjoin_min_card`, `phi_ne_gamma_inf_d1`, `top_ne_meet_of_lt_top`,
  `not_atomGenerated_of_delta_lt_phi`: Section 4 source discrepancies theorems.

## Source correspondence & errata

`atomgen.tex`: Section 4 (``, lines 328–387),
Figures ``–``, and ``–``,
repairing four prose/display slips (`atomgen.tex:331, 358, 362–363`).
-/

public section

namespace Papers.arxiv_2104_13532

/-! ### 1. Element Carrier and Cardinality -/

/-- Elements of the `(m + 1)`-shell 4-atom lattice `K_{m+2}` with 6-element shells adjoined with
`extra` outer atoms. -/
inductive AGPElem (m extra : ℕ) : Type
  | bot | a1 | a2 | a3 | a4 | b1 | b2 | c | d1 | d2
  | alpha (j : Fin (m + 1)) | beta (j : Fin (m + 1)) | gamma (j : Fin (m + 1))
  | delta (j : Fin (m + 1)) | eps (j : Fin (m + 1)) | phi (j : Fin (m + 1))
  | top | extra (r : Fin extra)
  deriving DecidableEq

/-- Explicit equivalence enumerating `AGPElem m extra` via `Fin 11`, `Fin 6 × Fin (m + 1)`, and
`Fin extra`. -/
def agpEquivSum (m extra : ℕ) :
    AGPElem m extra ≃ Fin 11 ⊕ (Fin 6 × Fin (m + 1) ⊕ Fin extra) where
  toFun
    | .bot => .inl 0 | .a1 => .inl 1 | .a2 => .inl 2 | .a3 => .inl 3 | .a4 => .inl 4
    | .b1 => .inl 5 | .b2 => .inl 6 | .c => .inl 7 | .d1 => .inl 8 | .d2 => .inl 9
    | .top => .inl 10 | .alpha j => .inr (.inl (0, j)) | .beta j => .inr (.inl (1, j))
    | .gamma j => .inr (.inl (2, j)) | .delta j => .inr (.inl (3, j))
    | .eps j => .inr (.inl (4, j)) | .phi j => .inr (.inl (5, j)) | .extra r => .inr (.inr r)
  invFun
    | .inl k => match k.1 with
      | 0 => .bot | 1 => .a1 | 2 => .a2 | 3 => .a3 | 4 => .a4
      | 5 => .b1 | 6 => .b2 | 7 => .c | 8 => .d1 | 9 => .d2 | _ => .top
    | .inr (.inl (k, j)) => match k.1 with
      | 0 => .alpha j | 1 => .beta j | 2 => .gamma j | 3 => .delta j | 4 => .eps j | _ => .phi j
    | .inr (.inr r) => .extra r
  left_inv x := by cases x <;> rfl
  right_inv := by
    rintro (⟨k, hk⟩ | ⟨⟨⟨k, hk⟩, j⟩⟩ | r)
    · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | rfl | omega
    · rcases k with _ | _ | _ | _ | _ | _ | k <;> first | rfl | omega
    · rfl

/-- Finite enumeration of `AGPElem m extra`. -/
instance instFintypeAGPElem (m extra : ℕ) : Fintype (AGPElem m extra) :=
  Fintype.ofEquiv _ (agpEquivSum m extra).symm

/-- `AGPElem m extra` has `Fintype.card` equal to `6 * m + 17 + extra`. -/
theorem fintypeCard_agpElem (m extra : ℕ) :
    Fintype.card (AGPElem m extra) = 6 * m + 17 + extra := by
  rw [Fintype.card_congr (agpEquivSum m extra)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega

/-- `AGPElem m extra` has `Nat.card` equal to `6 * m + 17 + extra`. -/
theorem natCard_agpElem (m extra : ℕ) :
    Nat.card (AGPElem m extra) = 6 * m + 17 + extra := by
  rw [Nat.card_eq_fintype_card, fintypeCard_agpElem]

/-! ### 2. Mirror Involution, Linear Extensions, and Partial Order -/

/-- Left-right symmetry involution on `AGPElem m extra`. -/
def mirror (m extra : ℕ) : AGPElem m extra → AGPElem m extra
  | .bot => .bot | .a1 => .a4 | .a4 => .a1 | .a2 => .a3 | .a3 => .a2
  | .b1 => .b2 | .b2 => .b1 | .c => .c | .d1 => .d2 | .d2 => .d1
  | .alpha j => .beta j | .beta j => .alpha j | .gamma j => .gamma j
  | .delta j => .delta j | .eps j => .phi j | .phi j => .eps j
  | .top => .top | .extra r => .extra r.rev

@[simp] theorem mirror_bot (m extra : ℕ) : mirror m extra .bot = .bot := by rfl
@[simp] theorem mirror_a1 (m extra : ℕ) : mirror m extra .a1 = .a4 := by rfl
@[simp] theorem mirror_a2 (m extra : ℕ) : mirror m extra .a2 = .a3 := by rfl
@[simp] theorem mirror_a3 (m extra : ℕ) : mirror m extra .a3 = .a2 := by rfl
@[simp] theorem mirror_a4 (m extra : ℕ) : mirror m extra .a4 = .a1 := by rfl
@[simp] theorem mirror_b1 (m extra : ℕ) : mirror m extra .b1 = .b2 := by rfl
@[simp] theorem mirror_b2 (m extra : ℕ) : mirror m extra .b2 = .b1 := by rfl
@[simp] theorem mirror_c (m extra : ℕ) : mirror m extra .c = .c := by rfl
@[simp] theorem mirror_d1 (m extra : ℕ) : mirror m extra .d1 = .d2 := by rfl
@[simp] theorem mirror_d2 (m extra : ℕ) : mirror m extra .d2 = .d1 := by rfl
@[simp] theorem mirror_alpha (m extra : ℕ) (j : Fin (m + 1)) :
    mirror m extra (.alpha j) = .beta j := by rfl
@[simp] theorem mirror_beta (m extra : ℕ) (j : Fin (m + 1)) :
    mirror m extra (.beta j) = .alpha j := by rfl
@[simp] theorem mirror_gamma (m extra : ℕ) (j : Fin (m + 1)) :
    mirror m extra (.gamma j) = .gamma j := by rfl
@[simp] theorem mirror_delta (m extra : ℕ) (j : Fin (m + 1)) :
    mirror m extra (.delta j) = .delta j := by rfl
@[simp] theorem mirror_eps (m extra : ℕ) (j : Fin (m + 1)) :
    mirror m extra (.eps j) = .phi j := by rfl
@[simp] theorem mirror_phi (m extra : ℕ) (j : Fin (m + 1)) :
    mirror m extra (.phi j) = .eps j := by rfl
@[simp] theorem mirror_top (m extra : ℕ) : mirror m extra .top = .top := by rfl
@[simp] theorem mirror_extra (m extra : ℕ) (r : Fin extra) :
    mirror m extra (.extra r) = .extra r.rev := by rfl

/-- `mirror m extra` is an involution on `AGPElem m extra`. -/
@[simp] theorem mirror_mirror (m extra : ℕ) (x : AGPElem m extra) :
    mirror m extra (mirror m extra x) = x := by cases x <;> simp

/-- First linear-extension coordinate `L₁` on `AGPElem m extra`. -/
def agpL1 (m extra : ℕ) : AGPElem m extra → ℕ
  | .bot => 0 | .a1 => 1 | .a2 => 2 | .b1 => 3 | .eps j => 4 + j.1
  | .d1 => m + 5 | .a3 => m + 6 | .b2 => m + 7 | .c => m + 8
  | .phi j => if j.1 = 0 then m + 9 else m + 8 + 5 * j.1
  | .beta j => if j.1 < m then m + 14 + 5 * j.1 else 6 * m + 15
  | .delta j => m + 10 + 5 * j.1
  | .gamma j => m + 11 + 5 * j.1
  | .alpha j => m + 12 + 5 * j.1
  | .a4 => 6 * m + 13 | .d2 => 6 * m + 14
  | .extra r => 6 * m + 16 + r.1 | .top => 6 * m + 16 + extra

@[simp] theorem agpL1_bot (m extra : ℕ) : agpL1 m extra .bot = 0 := by rfl
@[simp] theorem agpL1_a1 (m extra : ℕ) : agpL1 m extra .a1 = 1 := by rfl
@[simp] theorem agpL1_a2 (m extra : ℕ) : agpL1 m extra .a2 = 2 := by rfl
@[simp] theorem agpL1_b1 (m extra : ℕ) : agpL1 m extra .b1 = 3 := by rfl
@[simp] theorem agpL1_eps (m extra : ℕ) (j : Fin (m + 1)) :
    agpL1 m extra (.eps j) = 4 + j.1 := by rfl
@[simp] theorem agpL1_d1 (m extra : ℕ) : agpL1 m extra .d1 = m + 5 := by rfl
@[simp] theorem agpL1_a3 (m extra : ℕ) : agpL1 m extra .a3 = m + 6 := by rfl
@[simp] theorem agpL1_b2 (m extra : ℕ) : agpL1 m extra .b2 = m + 7 := by rfl
@[simp] theorem agpL1_c (m extra : ℕ) : agpL1 m extra .c = m + 8 := by rfl
/-- Definitional equation for `agpL1` at `.phi j`. -/
theorem agpL1_phi_def (m extra : ℕ) (j : Fin (m + 1)) :
    agpL1 m extra (.phi j) = if j.1 = 0 then m + 9 else m + 8 + 5 * j.1 := by rfl
@[simp] theorem agpL1_phi_of_zero {m extra : ℕ} {j : Fin (m + 1)} (hj : j.1 = 0) :
    agpL1 m extra (.phi j) = m + 9 := by simp [agpL1_phi_def, hj]
@[simp] theorem agpL1_phi_of_ne_zero {m extra : ℕ} {j : Fin (m + 1)} (hj : j.1 ≠ 0) :
    agpL1 m extra (.phi j) = m + 8 + 5 * j.1 := by simp [agpL1_phi_def, hj]
@[simp] theorem agpL1_delta (m extra : ℕ) (j : Fin (m + 1)) :
    agpL1 m extra (.delta j) = m + 10 + 5 * j.1 := by rfl
@[simp] theorem agpL1_gamma (m extra : ℕ) (j : Fin (m + 1)) :
    agpL1 m extra (.gamma j) = m + 11 + 5 * j.1 := by rfl
@[simp] theorem agpL1_alpha (m extra : ℕ) (j : Fin (m + 1)) :
    agpL1 m extra (.alpha j) = m + 12 + 5 * j.1 := by rfl
@[simp] theorem agpL1_a4 (m extra : ℕ) : agpL1 m extra .a4 = 6 * m + 13 := by rfl
@[simp] theorem agpL1_d2 (m extra : ℕ) : agpL1 m extra .d2 = 6 * m + 14 := by rfl
@[simp] theorem agpL1_extra (m extra : ℕ) (r : Fin extra) :
    agpL1 m extra (.extra r) = 6 * m + 16 + r.1 := by rfl
@[simp] theorem agpL1_top (m extra : ℕ) : agpL1 m extra .top = 6 * m + 16 + extra := by rfl
/-- Definitional equation for `agpL1` at `.beta j`. -/
theorem agpL1_beta_def (m extra : ℕ) (j : Fin (m + 1)) :
    agpL1 m extra (.beta j) = if j.1 < m then m + 14 + 5 * j.1 else 6 * m + 15 := by rfl
@[simp] theorem agpL1_beta_of_lt {m extra : ℕ} {j : Fin (m + 1)} (hj : j.1 < m) :
    agpL1 m extra (.beta j) = m + 14 + 5 * j.1 := by simp [agpL1_beta_def, hj]
@[simp] theorem agpL1_beta_of_eq {m extra : ℕ} {j : Fin (m + 1)} (hj : j.1 = m) :
    agpL1 m extra (.beta j) = 6 * m + 15 := by simp [agpL1_beta_def, hj]

/-- Second linear-extension coordinate `L₂` on `AGPElem m extra`, defined via `mirror`. -/
def agpL2 (m extra : ℕ) : AGPElem m extra → ℕ
  | .bot => 0 | .top => 6 * m + 16 + extra | .extra r => extra - r.1
  | x => extra + agpL1 m extra (mirror m extra x)

@[simp] theorem agpL2_bot (m extra : ℕ) : agpL2 m extra .bot = 0 := by rfl
@[simp] theorem agpL2_top (m extra : ℕ) : agpL2 m extra .top = 6 * m + 16 + extra := by rfl
@[simp] theorem agpL2_extra (m extra : ℕ) (r : Fin extra) :
    agpL2 m extra (.extra r) = extra - r.1 := by rfl
@[simp] theorem agpL2_a1 (m extra : ℕ) : agpL2 m extra .a1 = extra + (6 * m + 13) := by rfl
@[simp] theorem agpL2_a2 (m extra : ℕ) : agpL2 m extra .a2 = extra + (m + 6) := by rfl
@[simp] theorem agpL2_a3 (m extra : ℕ) : agpL2 m extra .a3 = extra + 2 := by rfl
@[simp] theorem agpL2_a4 (m extra : ℕ) : agpL2 m extra .a4 = extra + 1 := by rfl
@[simp] theorem agpL2_b1 (m extra : ℕ) : agpL2 m extra .b1 = extra + (m + 7) := by rfl
@[simp] theorem agpL2_b2 (m extra : ℕ) : agpL2 m extra .b2 = extra + 3 := by rfl
@[simp] theorem agpL2_c (m extra : ℕ) : agpL2 m extra .c = extra + (m + 8) := by rfl
@[simp] theorem agpL2_d1 (m extra : ℕ) : agpL2 m extra .d1 = extra + (6 * m + 14) := by rfl
@[simp] theorem agpL2_d2 (m extra : ℕ) : agpL2 m extra .d2 = extra + (m + 5) := by rfl
/-- Definitional equation for `agpL2` at `.eps j`. -/
theorem agpL2_eps_def (m extra : ℕ) (j : Fin (m + 1)) :
    agpL2 m extra (.eps j) = extra + if j.1 = 0 then m + 9 else m + 8 + 5 * j.1 := by rfl
@[simp] theorem agpL2_eps_of_zero {m extra : ℕ} {j : Fin (m + 1)} (hj : j.1 = 0) :
    agpL2 m extra (.eps j) = extra + (m + 9) := by simp [agpL2_eps_def, hj]
@[simp] theorem agpL2_eps_of_ne_zero {m extra : ℕ} {j : Fin (m + 1)} (hj : j.1 ≠ 0) :
    agpL2 m extra (.eps j) = extra + (m + 8 + 5 * j.1) := by simp [agpL2_eps_def, hj]
@[simp] theorem agpL2_phi (m extra : ℕ) (j : Fin (m + 1)) :
    agpL2 m extra (.phi j) = extra + (4 + j.1) := by rfl
@[simp] theorem agpL2_delta (m extra : ℕ) (j : Fin (m + 1)) :
    agpL2 m extra (.delta j) = extra + (m + 10 + 5 * j.1) := by rfl
@[simp] theorem agpL2_gamma (m extra : ℕ) (j : Fin (m + 1)) :
    agpL2 m extra (.gamma j) = extra + (m + 11 + 5 * j.1) := by rfl
@[simp] theorem agpL2_beta (m extra : ℕ) (j : Fin (m + 1)) :
    agpL2 m extra (.beta j) = extra + (m + 12 + 5 * j.1) := by rfl
/-- Definitional equation for `agpL2` at `.alpha j`. -/
theorem agpL2_alpha_def (m extra : ℕ) (j : Fin (m + 1)) :
    agpL2 m extra (.alpha j) = extra + if j.1 < m then m + 14 + 5 * j.1 else 6 * m + 15 := by rfl
@[simp] theorem agpL2_alpha_of_lt {m extra : ℕ} {j : Fin (m + 1)} (hj : j.1 < m) :
    agpL2 m extra (.alpha j) = extra + (m + 14 + 5 * j.1) := by simp [agpL2_alpha_def, hj]
@[simp] theorem agpL2_alpha_of_eq {m extra : ℕ} {j : Fin (m + 1)} (hj : j.1 = m) :
    agpL2 m extra (.alpha j) = extra + (6 * m + 15) := by simp [agpL2_alpha_def, hj]

/-- The first linear-extension coordinate `agpL1 m extra` is injective. -/
theorem agpL1_inj (m extra : ℕ) : Function.Injective (agpL1 m extra) := by
  intro x y h; cases x <;> cases y <;> simp only [agpL1] at h <;> try (split_ifs at h)
  all_goals first | rfl | (congr 1; exact Fin.ext (by omega)) | omega

private lemma agpL2_core_bounds {m extra : ℕ} {x : AGPElem m extra}
    (hb : x ≠ .bot) (ht : x ≠ .top) (he : ∀ r, x ≠ .extra r) :
    agpL2 m extra x = extra + agpL1 m extra (mirror m extra x) ∧
      extra + 1 ≤ agpL2 m extra x ∧ agpL2 m extra x ≤ 6 * m + 15 + extra := by
  cases x <;> try (simp at hb ht he; done)
  all_goals
    refine ⟨rfl, ?_, ?_⟩ <;> simp only [agpL2, mirror, agpL1] <;>
      first | omega | (split_ifs <;> omega)

/-- Mirror-formula characterization of `agpL2` on core (non-bound, non-`extra`) elements. -/
theorem agpL2_eq_add_agpL1_mirror {m extra : ℕ} {x : AGPElem m extra}
    (hb : x ≠ .bot) (ht : x ≠ .top) (he : ∀ r, x ≠ .extra r) :
    agpL2 m extra x = extra + agpL1 m extra (mirror m extra x) :=
  (agpL2_core_bounds hb ht he).1

/-- The second linear-extension coordinate `agpL2 m extra` is injective. -/
theorem agpL2_inj (m extra : ℕ) : Function.Injective (agpL2 m extra) := by
  have split_z : ∀ z : AGPElem m extra,
      z = .bot ∨ z = .top ∨ (∃ r, z = .extra r) ∨
        (z ≠ .bot ∧ z ≠ .top ∧ ∀ r, z ≠ .extra r) := fun z ↦ by cases z <;> simp
  intro x y h
  rcases split_z x with rfl | rfl | ⟨r, rfl⟩ | ⟨hxb, hxt, hxe⟩ <;>
    rcases split_z y with rfl | rfl | ⟨s, rfl⟩ | ⟨hyb, hyt, hye⟩
  all_goals first
    | rfl | (simp only [agpL2_bot, agpL2_top, agpL2_extra] at h; omega)
    | (simp only [agpL2_extra] at h; congr 1; exact Fin.ext (by omega))
    | (have := (agpL2_core_bounds hyb hyt hye).2
       simp only [agpL2_bot, agpL2_top, agpL2_extra] at h; omega)
    | (have := (agpL2_core_bounds hxb hxt hxe).2
       simp only [agpL2_bot, agpL2_top, agpL2_extra] at h; omega)
    | (rw [(agpL2_core_bounds hxb hxt hxe).1, (agpL2_core_bounds hyb hyt hye).1] at h
       simpa using congrArg (mirror m extra) (agpL1_inj m extra (Nat.add_left_cancel h)))

/-- The coordinate pair `(agpL1 m extra, agpL2 m extra)` is injective. -/
theorem agpL1_agpL2_inj (m extra : ℕ) :
    Function.Injective (fun x ↦ (agpL1 m extra x, agpL2 m extra x)) :=
  fun _ _ h ↦ agpL1_inj m extra (Prod.ext_iff.mp h).1

/-- Partial order on `AGPElem m extra` induced by `(agpL1, agpL2)`. -/
instance instPartialOrderAGPElem (m extra : ℕ) : PartialOrder (AGPElem m extra) :=
  PartialOrder.lift (fun x ↦ (agpL1 m extra x, agpL2 m extra x)) (agpL1_agpL2_inj m extra)

/-- Definitional characterization of `≤` on `AGPElem m extra`. -/
theorem le_def {m extra : ℕ} {x y : AGPElem m extra} :
    x ≤ y ↔ agpL1 m extra x ≤ agpL1 m extra y ∧ agpL2 m extra x ≤ agpL2 m extra y := Iff.rfl

/-- Strict order characterization on `AGPElem m extra` using `agpL1` strict inequality. -/
theorem lt_iff_agpL {m extra : ℕ} {x y : AGPElem m extra} :
    x < y ↔ agpL1 m extra x < agpL1 m extra y ∧ agpL2 m extra x ≤ agpL2 m extra y := by
  rw [lt_iff_le_and_ne, le_def]
  exact ⟨fun ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨lt_of_le_of_ne h1 fun he ↦ hne (agpL1_inj m extra he), h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, fun he ↦ h1.ne (congrArg (agpL1 m extra) he)⟩⟩

/-- Both coordinates `agpL1` and `agpL2` are strictly monotone with respect to `<`. -/
theorem lt_iff_agpL1_lt_and_agpL2_lt {m extra : ℕ} {x y : AGPElem m extra} :
    x < y ↔ agpL1 m extra x < agpL1 m extra y ∧ agpL2 m extra x < agpL2 m extra y := by
  rw [lt_iff_agpL]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_le_of_ne h2 fun he ↦ h1.ne ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩⟩
  exact congrArg (agpL1 m extra) (agpL2_inj m extra he)

/-- Decidable order relation on `AGPElem m extra`. -/
instance instDecidableLEAGPElem (m extra : ℕ) : DecidableRel (α := AGPElem m extra) (· ≤ ·) :=
  fun x y ↦ decidable_of_iff
    (agpL1 m extra x ≤ agpL1 m extra y ∧ agpL2 m extra x ≤ agpL2 m extra y) le_def.symm

/-! ### 3. Explicit Join, Meet, Lattice, and Bounded Order Instances -/

private def incompSup {m extra : ℕ} (x y : AGPElem m extra) : AGPElem m extra :=
  match y with
  | .extra _ => .top
  | _ => match x with
    | .a1 => match y with
      | .a2 | .b1 | .eps _ => .d1 | .a4 | .d2 => .top
      | .beta j => if j.1 = m then .top else .alpha ⟨m, Nat.lt_succ_self m⟩
      | _ => .alpha ⟨m, Nat.lt_succ_self m⟩
    | .d1 => match y with
      | .a4 | .d2 => .top
      | .beta j => if j.1 = m then .top else .alpha ⟨m, Nat.lt_succ_self m⟩
      | _ => .alpha ⟨m, Nat.lt_succ_self m⟩
    | .a2 | .b1 => match y with
      | .a3 | .b2 => .c
      | .phi j => if j.1 = 0 then .delta ⟨0, Nat.zero_lt_succ m⟩ else .beta ⟨j.1 - 1, by omega⟩
      | _ => .beta ⟨m, Nat.lt_succ_self m⟩
    | .eps i => match y with
      | .a3 | .b2 | .c =>
        if i.1 = 0 then .delta ⟨0, Nat.zero_lt_succ m⟩ else .alpha ⟨i.1 - 1, by omega⟩
      | .phi j =>
        if i.1 < j.1 then .beta ⟨j.1 - 1, by omega⟩
        else if i.1 = j.1 then .delta i else .alpha ⟨i.1 - 1, by omega⟩
      | .delta _ | .gamma _ | .alpha _ => .alpha ⟨i.1 - 1, by omega⟩
      | .beta j => if j.1 + 1 = i.1 then .delta i else .alpha ⟨i.1 - 1, by omega⟩
      | _ => .beta ⟨m, Nat.lt_succ_self m⟩
    | .a3 | .b2 | .phi _ => .d2
    | .c => match y with
      | .phi j => if j.1 = 0 then .delta ⟨0, Nat.zero_lt_succ m⟩ else .beta ⟨j.1 - 1, by omega⟩
      | _ => .beta ⟨m, Nat.lt_succ_self m⟩
    | .delta _ | .gamma _ => match y with
      | .phi j => .beta ⟨j.1 - 1, by omega⟩ | _ => .beta ⟨m, Nat.lt_succ_self m⟩
    | .alpha i => match y with
      | .phi j => if j.1 = i.1 + 1 then .delta j else .beta ⟨j.1 - 1, by omega⟩
      | .beta _ => if _ : i.1 = m then .top else .delta ⟨i.1 + 1, by omega⟩
      | _ => if i.1 = m then .top else .beta ⟨m, Nat.lt_succ_self m⟩
    | .beta _ => match y with
      | .phi j => .beta ⟨j.1 - 1, by omega⟩ | _ => .beta ⟨m, Nat.lt_succ_self m⟩
    | _ => .top

private def incompInf {m extra : ℕ} (x y : AGPElem m extra) : AGPElem m extra :=
  match y with
  | .extra _ => .bot
  | _ => match x with
    | .d1 | .eps _ => match y with
      | .c => .b1 | .delta j | .gamma j | .beta j => .eps j
      | .alpha j => if _ : j.1 < m then .eps ⟨j.1 + 1, by omega⟩ else .bot | _ => .bot
    | .c => match y with | .a4 => .bot | _ => .b2
    | .delta i | .gamma i => match y with | .a4 => .bot | _ => .phi i
    | .alpha i => match y with | .beta _ => .gamma i | .a4 => .bot | _ => .phi i
    | .beta i => match y with
      | .a4 => .bot | _ => if _ : i.1 < m then .phi ⟨i.1 + 1, by omega⟩ else .bot
    | _ => .bot

/-- Explicit join operation on `AGPElem m extra`. -/
def agpSup {m extra : ℕ} (x y : AGPElem m extra) : AGPElem m extra :=
  if x ≤ y then y else if y ≤ x then x
  else if agpL1 m extra x ≤ agpL1 m extra y then incompSup x y else incompSup y x

/-- Explicit meet operation on `AGPElem m extra`. -/
def agpInf {m extra : ℕ} (x y : AGPElem m extra) : AGPElem m extra :=
  if x ≤ y then x else if y ≤ x then y
  else if agpL1 m extra x ≤ agpL1 m extra y then incompInf x y else incompInf y x

/-- `agpSup` is commutative. -/
theorem agpSup_comm {m extra : ℕ} (x y : AGPElem m extra) : agpSup x y = agpSup y x := by
  have hne : ¬ x ≤ y → agpL1 m extra x ≠ agpL1 m extra y :=
    fun h he ↦ h (le_of_eq (agpL1_inj m extra he))
  unfold agpSup; split_ifs with hxy hyx <;> first
    | rfl | exact le_antisymm hyx hxy | exact absurd (by omega) (hne hxy)

/-- `agpInf` is commutative. -/
theorem agpInf_comm {m extra : ℕ} (x y : AGPElem m extra) : agpInf x y = agpInf y x := by
  have hne : ¬ x ≤ y → agpL1 m extra x ≠ agpL1 m extra y :=
    fun h he ↦ h (le_of_eq (agpL1_inj m extra he))
  unfold agpInf; split_ifs with hxy hyx <;> first
    | rfl | exact le_antisymm hxy hyx | exact absurd (by omega) (hne hxy)

private lemma incompSup_bounds {m extra : ℕ} {x y : AGPElem m extra}
    (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x) (hl1 : agpL1 m extra x ≤ agpL1 m extra y) :
    x ≤ incompSup x y ∧ y ≤ incompSup x y := by
  simp only [le_def] at hxy hyx ⊢
  cases x <;> cases y <;> simp only [agpL1, agpL2, mirror] at hxy hyx hl1
  all_goals first
    | (exfalso; omega) | (exfalso; split_ifs at hxy hyx hl1 <;> omega)
    | (dsimp only [incompSup]; (try split_ifs at *) <;> dsimp only [agpL1, agpL2, mirror] <;>
        first | exact ⟨by omega, by omega⟩ | (split_ifs at * <;> exact ⟨by omega, by omega⟩))

private lemma incompInf_bounds {m extra : ℕ} {x y : AGPElem m extra}
    (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x) (hl1 : agpL1 m extra x ≤ agpL1 m extra y) :
    incompInf x y ≤ x ∧ incompInf x y ≤ y := by
  simp only [le_def] at hxy hyx ⊢
  cases x <;> cases y <;> simp only [agpL1, agpL2, mirror] at hxy hyx hl1
  all_goals first
    | (exfalso; omega) | (exfalso; split_ifs at hxy hyx hl1 <;> omega)
    | (dsimp only [incompInf]; (try split_ifs) <;> dsimp only [agpL1, agpL2, mirror] <;>
        first | exact ⟨by omega, by omega⟩ | (split_ifs at * <;> exact ⟨by omega, by omega⟩))

private lemma top_le_of_agpL {m extra : ℕ} {z : AGPElem m extra}
    (h1 : 6 * m + 16 ≤ agpL1 m extra z) (h2 : extra + 1 ≤ agpL2 m extra z) : .top ≤ z := by
  rw [le_def] at *; cases z <;> simp only [agpL1, agpL2, mirror] at * <;>
    first | omega | (split_ifs at * <;> omega)
private lemma top_le_of_agpL_alpha {m extra : ℕ} {z : AGPElem m extra}
    (h1 : 6 * m + 13 ≤ agpL1 m extra z) (h2 : extra + (6 * m + 13) ≤ agpL2 m extra z) :
    .top ≤ z := by rw [le_def]; cases z <;> simp only [agpL1, agpL2, mirror] at h1 h2 ⊢ <;> omega
private lemma d1_le_of_agpL {m extra : ℕ} {z : AGPElem m extra} (h1 : 2 ≤ agpL1 m extra z)
    (h2 : extra + (6 * m + 13) ≤ agpL2 m extra z) : .d1 ≤ z := by
  rw [le_def] at *; cases z <;> simp only [agpL1, agpL2, mirror] at * <;>
    first | omega | (split_ifs at * <;> omega)
private lemma d2_le_of_agpL {m extra : ℕ} {z : AGPElem m extra}
    (h1 : 6 * m + 13 ≤ agpL1 m extra z) (h2 : extra + 2 ≤ agpL2 m extra z) : .d2 ≤ z := by
  rw [le_def] at *; cases z <;> simp only [agpL1, agpL2, mirror] at * <;>
    first | omega | (split_ifs at * <;> omega)
private lemma c_le_of_agpL {m extra : ℕ} {z : AGPElem m extra} (h1 : m + 6 ≤ agpL1 m extra z)
    (h2 : extra + (m + 6) ≤ agpL2 m extra z) : .c ≤ z := by
  rw [le_def] at *; cases z <;> simp only [agpL1, agpL2, mirror] at * <;>
    first | omega | (split_ifs at * <;> omega)
private lemma delta0_le_of_agpL_l {m extra : ℕ} {z : AGPElem m extra}
    (h1 : m + 9 ≤ agpL1 m extra z) (h2 : extra + (m + 6) ≤ agpL2 m extra z) :
    .delta ⟨0, Nat.zero_lt_succ m⟩ ≤ z := by
  rw [le_def] at *; cases z <;> simp only [agpL1, agpL2, mirror] at * <;>
    first | omega | (split_ifs at * <;> omega)
private lemma delta0_le_of_agpL_r {m extra : ℕ} {z : AGPElem m extra}
    (h1 : m + 6 ≤ agpL1 m extra z) (h2 : extra + (m + 9) ≤ agpL2 m extra z) :
    .delta ⟨0, Nat.zero_lt_succ m⟩ ≤ z := by
  rw [le_def] at *; cases z <;> simp only [agpL1, agpL2, mirror] at * <;>
    first | omega | (split_ifs at * <;> omega)
private lemma delta_le_of_agpL {m extra : ℕ} {k : Fin (m + 1)} {z : AGPElem m extra}
    (h1a : m + 9 ≤ agpL1 m extra z) (h1b : m + 8 + 5 * k.1 ≤ agpL1 m extra z)
    (h2a : extra + (m + 9) ≤ agpL2 m extra z) (h2b : extra + (m + 8 + 5 * k.1) ≤ agpL2 m extra z) :
    .delta k ≤ z := by
  rw [le_def] at *; cases z <;> simp only [agpL1, agpL2, mirror] at * <;>
    first | omega | (split_ifs at * <;> omega)
private lemma alpha_le_of_agpL {m extra : ℕ} {k : Fin (m + 1)} {z : AGPElem m extra}
    (h1 : m + 6 ≤ agpL1 m extra z) (h2 : extra + (m + 13 + 5 * k.1) ≤ agpL2 m extra z) :
    .alpha k ≤ z := by
  rw [le_def] at *; cases z <;> simp only [agpL1, agpL2, mirror] at * <;>
    first | omega | (split_ifs at * <;> omega)
private lemma beta_le_of_agpL {m extra : ℕ} {k : Fin (m + 1)} {z : AGPElem m extra}
    (h1 : m + 13 + 5 * k.1 ≤ agpL1 m extra z) (h2 : extra + (m + 6) ≤ agpL2 m extra z) :
    .beta k ≤ z := by
  rw [le_def] at *; cases z <;> simp only [agpL1, agpL2, mirror] at * <;>
    first | omega | (split_ifs at * <;> omega)
private lemma top_le_of_extra_ne {m extra : ℕ} {r s : Fin extra} (hrs : r ≠ s)
    {z : AGPElem m extra} (hr : .extra r ≤ z) (hs : .extra s ≤ z) : .top ≤ z := by
  rw [le_def] at *; cases z <;> simp only [agpL1, agpL2, mirror] at * <;>
    first | omega | (split_ifs at * <;> omega)
private lemma le_bot_of_extra_ne {m extra : ℕ} {r s : Fin extra} (hrs : r ≠ s)
    {z : AGPElem m extra} (hr : z ≤ .extra r) (hs : z ≤ .extra s) : z ≤ .bot := by
  rw [le_def] at hr hs ⊢; cases z <;> simp only [agpL1, agpL2, mirror] at hr hs ⊢ <;> omega
private lemma le_bot_of_agpL_lr {m extra : ℕ} {z : AGPElem m extra} (h1 : agpL1 m extra z ≤ m + 5)
    (h2 : agpL2 m extra z ≤ extra + (m + 5)) : z ≤ .bot := by
  rw [le_def] at *; cases z <;> simp only [agpL1, agpL2, mirror] at * <;>
    first | omega | (split_ifs at * <;> omega)
private lemma le_bot_of_agpL_a1 {m extra : ℕ} {z : AGPElem m extra} (h1 : agpL1 m extra z ≤ 1)
    (h2 : agpL2 m extra z ≤ extra + (6 * m + 12)) : z ≤ .bot := by
  rw [le_def] at *; cases z <;> simp only [agpL1, agpL2, mirror] at * <;>
    first | omega | (split_ifs at * <;> omega)
private lemma le_bot_of_agpL_a4 {m extra : ℕ} {z : AGPElem m extra}
    (h1 : agpL1 m extra z ≤ 6 * m + 12) (h2 : agpL2 m extra z ≤ extra + 1) : z ≤ .bot := by
  rw [le_def] at *; cases z <;> simp only [agpL1, agpL2, mirror] at * <;>
    first | omega | (split_ifs at * <;> omega)
private lemma le_bot_of_agpL_extra {m extra : ℕ} {z : AGPElem m extra}
    (h1 : agpL1 m extra z ≤ 6 * m + 15) (h2 : agpL2 m extra z ≤ extra) : z ≤ .bot := by
  rw [le_def] at *; cases z <;> simp only [agpL1, agpL2, mirror] at * <;>
    first | omega | (split_ifs at * <;> omega)
private lemma le_b1_of_agpL {m extra : ℕ} {z : AGPElem m extra} (h1 : agpL1 m extra z ≤ m + 5)
    (h2 : agpL2 m extra z ≤ extra + (m + 8)) : z ≤ .b1 := by
  rw [le_def] at *; cases z <;> simp only [agpL1, agpL2, mirror] at * <;>
    first | omega | (split_ifs at * <;> omega)
private lemma le_b2_of_agpL {m extra : ℕ} {z : AGPElem m extra} (h1 : agpL1 m extra z ≤ m + 8)
    (h2 : agpL2 m extra z ≤ extra + (m + 5)) : z ≤ .b2 := by
  rw [le_def] at *; cases z <;> simp only [agpL1, agpL2, mirror] at * <;>
    first | omega | (split_ifs at * <;> omega)
private lemma le_eps_of_agpL {m extra : ℕ} {k : Fin (m + 1)} {z : AGPElem m extra}
    (h1 : agpL1 m extra z ≤ m + 5) (h2 : agpL2 m extra z ≤ extra + (m + 12 + 5 * k.1)) :
    z ≤ .eps k := by
  rw [le_def] at *; cases z <;> simp only [agpL1, agpL2, mirror] at * <;>
    first | omega | (split_ifs at * <;> omega)
private lemma le_phi_of_agpL {m extra : ℕ} {k : Fin (m + 1)} {z : AGPElem m extra}
    (h1 : agpL1 m extra z ≤ m + 12 + 5 * k.1) (h2 : agpL2 m extra z ≤ extra + (m + 5)) :
    z ≤ .phi k := by
  rw [le_def] at *; cases z <;> simp only [agpL1, agpL2, mirror] at * <;>
    first | omega | (split_ifs at * <;> omega)
private lemma le_gamma_of_agpL {m extra : ℕ} {k : Fin (m + 1)} {z : AGPElem m extra}
    (h1 : agpL1 m extra z ≤ m + 12 + 5 * k.1)
    (h2 : agpL2 m extra z ≤ extra + (m + 12 + 5 * k.1)) : z ≤ .gamma k := by
  rw [le_def] at *; cases z <;> simp only [agpL1, agpL2, mirror] at * <;>
    first | omega | (split_ifs at * <;> omega)

private lemma incompSup_le_lo {m extra : ℕ} {x y z : AGPElem m extra}
    (hx : x = .bot ∨ x = .a1 ∨ x = .a2 ∨ x = .b1 ∨ (∃ i, x = .eps i) ∨ x = .d1)
    (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x) (hl1 : agpL1 m extra x ≤ agpL1 m extra y)
    (hxz : x ≤ z) (hyz : y ≤ z) : incompSup x y ≤ z := by
  obtain ⟨z1, hz1⟩ : ∃ n, agpL1 m extra z = n := ⟨_, rfl⟩
  obtain ⟨z2, hz2⟩ : ∃ n, agpL2 m extra z = n := ⟨_, rfl⟩
  rw [le_def] at hxy hyx hxz hyz; rw [hz1, hz2] at hxz hyz
  rcases hx with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | rfl
  all_goals cases y <;> simp only [agpL1, agpL2, mirror] at hxy hyx hl1 hxz hyz
  all_goals first
    | (exfalso; omega) | (exfalso; split_ifs at hxy hyx hl1 hxz hyz <;> omega)
    | (simp only [incompSup]; (try split_ifs at *) <;> first
        | (apply top_le_of_agpL <;> simp only [hz1, hz2] <;> omega)
        | (apply top_le_of_agpL_alpha <;> simp only [hz1, hz2] <;> omega)
        | (apply d1_le_of_agpL <;> simp only [hz1, hz2] <;> omega)
        | (apply c_le_of_agpL <;> simp only [hz1, hz2] <;> omega)
        | (apply delta0_le_of_agpL_l <;> simp only [hz1, hz2] <;> omega)
        | (apply delta0_le_of_agpL_r <;> simp only [hz1, hz2] <;> omega)
        | (apply delta_le_of_agpL <;> simp only [hz1, hz2] <;> omega)
        | (apply alpha_le_of_agpL <;> simp only [hz1, hz2] <;> omega)
        | (apply beta_le_of_agpL <;> simp only [hz1, hz2] <;> omega))

private lemma incompSup_le_hi {m extra : ℕ} {x y z : AGPElem m extra}
    (hx : x ≠ .bot ∧ x ≠ .a1 ∧ x ≠ .a2 ∧ x ≠ .b1 ∧ (∀ i, x ≠ .eps i) ∧ x ≠ .d1)
    (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x) (hl1 : agpL1 m extra x ≤ agpL1 m extra y)
    (hxz : x ≤ z) (hyz : y ≤ z) : incompSup x y ≤ z := by
  obtain ⟨z1, hz1⟩ : ∃ n, agpL1 m extra z = n := ⟨_, rfl⟩
  obtain ⟨z2, hz2⟩ : ∃ n, agpL2 m extra z = n := ⟨_, rfl⟩
  have hxz' := hxz; have hyz' := hyz; rw [le_def] at hxy hyx hxz hyz; rw [hz1, hz2] at hxz hyz
  cases x <;> try (simp at hx; done)
  all_goals cases y <;> simp only [agpL1, agpL2, mirror] at hxy hyx hl1 hxz hyz
  all_goals first
    | (exfalso; omega) | (exfalso; split_ifs at hxy hyx hl1 hxz hyz <;> omega)
    | (simp only [incompSup]; (try split_ifs at *) <;> first
        | exact top_le_of_extra_ne (by intro h; subst h; omega) hxz' hyz'
        | (apply top_le_of_agpL <;> simp only [hz1, hz2] <;> omega)
        | (apply top_le_of_agpL_alpha <;> simp only [hz1, hz2] <;> omega)
        | (apply d2_le_of_agpL <;> simp only [hz1, hz2] <;> omega)
        | (apply delta0_le_of_agpL_l <;> simp only [hz1, hz2] <;> omega)
        | (apply delta_le_of_agpL <;> simp only [hz1, hz2] <;> omega)
        | (apply beta_le_of_agpL <;> simp only [hz1, hz2] <;> omega))

private lemma le_incompInf {m extra : ℕ} {x y z : AGPElem m extra}
    (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x) (hl1 : agpL1 m extra x ≤ agpL1 m extra y)
    (hzx : z ≤ x) (hzy : z ≤ y) : z ≤ incompInf x y := by
  obtain ⟨z1, hz1⟩ : ∃ n, agpL1 m extra z = n := ⟨_, rfl⟩
  obtain ⟨z2, hz2⟩ : ∃ n, agpL2 m extra z = n := ⟨_, rfl⟩
  have hzx' := hzx; have hzy' := hzy; rw [le_def] at hxy hyx hzx hzy; rw [hz1, hz2] at hzx hzy
  cases x <;> cases y <;> simp only [agpL1, agpL2, mirror] at hxy hyx hl1 hzx hzy
  all_goals first
    | (exfalso; omega) | (exfalso; split_ifs at hxy hyx hl1 hzx hzy <;> omega)
    | (simp only [incompInf]; (try split_ifs at *) <;> first
        | exact le_bot_of_extra_ne (by intro h; subst h; omega) hzx' hzy'
        | (apply le_bot_of_agpL_lr <;> simp only [hz1, hz2] <;> omega)
        | (apply le_bot_of_agpL_a1 <;> simp only [hz1, hz2] <;> omega)
        | (apply le_bot_of_agpL_a4 <;> simp only [hz1, hz2] <;> omega)
        | (apply le_bot_of_agpL_extra <;> simp only [hz1, hz2] <;> omega)
        | (apply le_b1_of_agpL <;> simp only [hz1, hz2] <;> omega)
        | (apply le_b2_of_agpL <;> simp only [hz1, hz2] <;> omega)
        | (apply le_eps_of_agpL <;> simp only [hz1, hz2] <;> omega)
        | (apply le_phi_of_agpL <;> simp only [hz1, hz2] <;> omega)
        | (apply le_gamma_of_agpL <;> simp only [hz1, hz2] <;> omega))

private lemma agp_split_x {m extra : ℕ} (x : AGPElem m extra) :
    (x = .bot ∨ x = .a1 ∨ x = .a2 ∨ x = .b1 ∨ (∃ i, x = .eps i) ∨ x = .d1) ∨
    (x ≠ .bot ∧ x ≠ .a1 ∧ x ≠ .a2 ∧ x ≠ .b1 ∧ (∀ i, x ≠ .eps i) ∧ x ≠ .d1) := by cases x <;> simp

private lemma agpSup_le_left {m extra : ℕ} (x y : AGPElem m extra) : x ≤ agpSup x y := by
  unfold agpSup; split_ifs with hxy hyx hl1 <;> first
    | exact hxy | exact le_refl x | exact (incompSup_bounds hxy hyx hl1).1
    | exact (incompSup_bounds hyx hxy (Nat.le_of_not_le hl1)).2

private lemma agpInf_le_left {m extra : ℕ} (x y : AGPElem m extra) : agpInf x y ≤ x := by
  unfold agpInf; split_ifs with hxy hyx hl1 <;> first
    | exact le_refl x | exact hyx | exact (incompInf_bounds hxy hyx hl1).1
    | exact (incompInf_bounds hyx hxy (Nat.le_of_not_le hl1)).2

/-- Lattice structure on `AGPElem m extra` with join `agpSup` and meet `agpInf`. -/
instance instLatticeAGPElem (m extra : ℕ) : Lattice (AGPElem m extra) where
  sup := agpSup
  inf := agpInf
  le_sup_left x y := by exact agpSup_le_left x y
  le_sup_right x y := by rw [agpSup_comm]; exact agpSup_le_left y x
  sup_le x y z hxz hyz := by
    unfold agpSup; split_ifs with hxy hyx hl1 <;> first
      | exact hyz | exact hxz
      | exact (agp_split_x x).elim (fun h ↦ incompSup_le_lo h hxy hyx hl1 hxz hyz)
          fun h ↦ incompSup_le_hi h hxy hyx hl1 hxz hyz
      | exact (agp_split_x y).elim
          (fun h ↦ incompSup_le_lo h hyx hxy (Nat.le_of_not_le hl1) hyz hxz)
          fun h ↦ incompSup_le_hi h hyx hxy (Nat.le_of_not_le hl1) hyz hxz
  inf_le_left x y := by exact agpInf_le_left x y
  inf_le_right x y := by rw [agpInf_comm]; exact agpInf_le_left y x
  le_inf x y z hxy hxz := by
    unfold agpInf; split_ifs with hyz hzy hl1 <;> first
      | exact hxy | exact hxz | exact le_incompInf hyz hzy hl1 hxy hxz
      | exact le_incompInf hzy hyz (Nat.le_of_not_le hl1) hxz hxy

/-- Bounded order on `AGPElem m extra` with `⊥ = AGPElem.bot` and `⊤ = AGPElem.top`. -/
instance instBoundedOrderAGPElem (m extra : ℕ) : BoundedOrder (AGPElem m extra) where
  bot := .bot
  top := .top
  bot_le _ := by rw [le_def]; simp
  le_top x := by
    rw [le_def]; cases x <;> simp only [agpL1, agpL2, mirror] <;>
      first | omega | (split_ifs <;> omega)

@[simp] theorem bot_eq (m extra : ℕ) : (⊥ : AGPElem m extra) = .bot := by rfl
@[simp] theorem top_eq (m extra : ℕ) : (⊤ : AGPElem m extra) = .top := by rfl
/-- Definitional equation for `⊔` on `AGPElem m extra`. -/
theorem sup_def {m extra : ℕ} (x y : AGPElem m extra) : x ⊔ y = agpSup x y := by rfl
/-- Definitional equation for `⊓` on `AGPElem m extra`. -/
theorem inf_def {m extra : ℕ} (x y : AGPElem m extra) : x ⊓ y = agpInf x y := by rfl

/-! ### 4. Atom Characterization and Atom Cardinality -/

private lemma not_isAtom_of_lt {m extra : ℕ} {a b : AGPElem m extra}
    (ha : a ≠ .bot) (hab : a < b) : ¬ IsAtom b :=
  fun hb ↦ ha (by simpa [bot_eq] using hb.2 a hab)

/-- Exact characterization of the atoms of `AGPElem m extra`. -/
theorem isAtom_agpElem_iff {m extra : ℕ} (x : AGPElem m extra) :
    IsAtom x ↔ x = .a1 ∨ x = .a2 ∨ x = .a3 ∨ x = .a4 ∨ ∃ r, x = .extra r := by
  constructor
  · intro hx; cases x with
    | bot => exact (hx.1 rfl).elim
    | a1 => exact Or.inl rfl | a2 => exact Or.inr (Or.inl rfl)
    | a3 => exact Or.inr (Or.inr (Or.inl rfl))
    | a4 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | extra r => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, rfl⟩)))
    | b1 | c | eps _ | delta _ | gamma _ | alpha _ | d1 | top =>
      exact absurd hx (not_isAtom_of_lt (a := .a2) (by simp)
        (lt_iff_agpL.mpr (by
          simp only [agpL1, agpL2, mirror]; first | omega | (split_ifs <;> omega))))
    | b2 | phi _ | beta _ | d2 =>
      exact absurd hx (not_isAtom_of_lt (a := .a3) (by simp)
        (lt_iff_agpL.mpr (by
          simp only [agpL1, agpL2, mirror]; first | omega | (split_ifs <;> omega))))
  · rintro (rfl | rfl | rfl | rfl | ⟨r, rfl⟩)
    all_goals
      refine ⟨by simp [bot_eq], fun b hb ↦ ?_⟩; rw [lt_iff_agpL] at hb
      cases b <;> simp only [agpL1, agpL2, mirror] at hb <;>
        first | rfl | omega | (split_ifs at hb <;> omega)

private def atomsEquivSum (m extra : ℕ) :
    {x : AGPElem m extra // IsAtom x} ≃ Fin 4 ⊕ Fin extra where
  toFun a := match a.1 with
    | .a1 => .inl 0 | .a2 => .inl 1 | .a3 => .inl 2 | .a4 => .inl 3
    | .extra r => .inr r | _ => .inl 0
  invFun
    | .inl k => match k.1 with
      | 0 => ⟨.a1, (isAtom_agpElem_iff .a1).mpr (by simp)⟩
      | 1 => ⟨.a2, (isAtom_agpElem_iff .a2).mpr (by simp)⟩
      | 2 => ⟨.a3, (isAtom_agpElem_iff .a3).mpr (by simp)⟩
      | _ => ⟨.a4, (isAtom_agpElem_iff .a4).mpr (by simp)⟩
    | .inr r => ⟨.extra r, (isAtom_agpElem_iff (.extra r)).mpr (by simp)⟩
  left_inv := fun ⟨x, hx⟩ ↦ by
    rcases (isAtom_agpElem_iff x).mp hx with rfl | rfl | rfl | rfl | ⟨r, rfl⟩ <;> rfl
  right_inv := by
    rintro (⟨k, hk⟩ | r); · rcases k with _ | _ | _ | _ | k <;> first | rfl | omega
    · rfl

/-- The number of atoms in `AGPElem m extra` is `4 + extra`. -/
theorem card_atoms_agpElem (m extra : ℕ) :
    Nat.card {x : AGPElem m extra // IsAtom x} = 4 + extra := by
  rw [Nat.card_congr (atomsEquivSum m extra), Nat.card_sum, Nat.card_fin, Nat.card_fin]

/-! ### 5. Shell Order Relations, Join/Meet Identities, and Atom Generation -/

/-- Each `eps j` lies strictly between `b1` and `d1`. -/
theorem b1_lt_eps_lt_d1 (m extra : ℕ) (j : Fin (m + 1)) :
    (AGPElem.b1 : AGPElem m extra) < .eps j ∧ (.eps j : AGPElem m extra) < .d1 := by
  simp only [lt_iff_agpL, agpL1_b1, agpL1_eps, agpL1_d1, agpL2_b1, agpL2_eps_def, agpL2_d1]
  split_ifs <;> omega

/-- Each `phi j` lies strictly between `b2` and `d2`. -/
theorem b2_lt_phi_lt_d2 (m extra : ℕ) (j : Fin (m + 1)) :
    (AGPElem.b2 : AGPElem m extra) < .phi j ∧ (.phi j : AGPElem m extra) < .d2 := by
  simp only [lt_iff_agpL, agpL1_b2, agpL1_phi_def, agpL1_d2, agpL2_b2, agpL2_phi, agpL2_d2]
  split_ifs <;> omega

/-- Outermost `alpha ⟨m, _⟩` lies strictly between `d1` and `top`. -/
theorem d1_lt_alpha_lt_top (m extra : ℕ) :
    (AGPElem.d1 : AGPElem m extra) < .alpha ⟨m, Nat.lt_succ_self m⟩ ∧
      (.alpha ⟨m, Nat.lt_succ_self m⟩ : AGPElem m extra) < .top := by
  simp only [lt_iff_agpL, agpL1_d1, agpL1_alpha, agpL1_top, agpL2_d1, agpL2_alpha_of_eq,
    agpL2_top]; omega

/-- Outermost `beta ⟨m, _⟩` lies strictly between `d2` and `top`. -/
theorem d2_lt_beta_lt_top (m extra : ℕ) :
    (AGPElem.d2 : AGPElem m extra) < .beta ⟨m, Nat.lt_succ_self m⟩ ∧
      (.beta ⟨m, Nat.lt_succ_self m⟩ : AGPElem m extra) < .top := by
  simp only [lt_iff_agpL, agpL1_d2, agpL1_beta_of_eq, agpL1_top, agpL2_d2, agpL2_beta,
    agpL2_top]; omega

/-- Inner shell `alpha k` lies strictly between `eps (k + 1)` and `delta (k + 1)`. -/
theorem eps_lt_alpha_lt_delta {m extra k : ℕ} (hk : k < m) :
    (AGPElem.eps ⟨k + 1, by omega⟩ : AGPElem m extra) < .alpha ⟨k, by omega⟩ ∧
      (.alpha ⟨k, by omega⟩ : AGPElem m extra) < .delta ⟨k + 1, by omega⟩ := by
  simp only [lt_iff_agpL, agpL1_eps, agpL1_alpha, agpL1_delta, agpL2_eps_def,
    agpL2_alpha_def, agpL2_delta]; split_ifs <;> omega

/-- Inner shell `beta k` lies strictly between `phi (k + 1)` and `delta (k + 1)`. -/
theorem phi_lt_beta_lt_delta {m extra k : ℕ} (hk : k < m) :
    (AGPElem.phi ⟨k + 1, by omega⟩ : AGPElem m extra) < .beta ⟨k, by omega⟩ ∧
      (.beta ⟨k, by omega⟩ : AGPElem m extra) < .delta ⟨k + 1, by omega⟩ := by
  simp only [lt_iff_agpL, agpL1_phi_def, agpL1_beta_def, agpL1_delta, agpL2_phi,
    agpL2_beta, agpL2_delta]; split_ifs <;> omega

/-- Each `delta j` lies strictly between `c` and `gamma j`. -/
theorem c_lt_delta_lt_gamma (m extra : ℕ) (j : Fin (m + 1)) :
    (AGPElem.c : AGPElem m extra) < .delta j ∧ (.delta j : AGPElem m extra) < .gamma j := by
  simp only [lt_iff_agpL, agpL1_c, agpL1_delta, agpL1_gamma, agpL2_c, agpL2_delta, agpL2_gamma]
  omega

/-- Both `eps j` and `phi j` lie strictly below `delta j`. -/
theorem eps_lt_delta_and_phi_lt_delta (m extra : ℕ) (j : Fin (m + 1)) :
    (AGPElem.eps j : AGPElem m extra) < .delta j ∧ (.phi j : AGPElem m extra) < .delta j := by
  simp only [lt_iff_agpL, agpL1_eps, agpL1_phi_def, agpL1_delta, agpL2_eps_def, agpL2_phi,
    agpL2_delta]; split_ifs <;> omega

private lemma agpSup_incomp {m extra : ℕ} {x y : AGPElem m extra}
    (h1 : agpL1 m extra x < agpL1 m extra y) (h2 : agpL2 m extra y < agpL2 m extra x) :
    x ⊔ y = incompSup x y := by
  have hxy : ¬ x ≤ y := fun h ↦ by have := (le_def.mp h).2; omega
  have hyx : ¬ y ≤ x := fun h ↦ by have := (le_def.mp h).1; omega
  change agpSup x y = _; simp only [agpSup, hxy, hyx, h1.le, ↓reduceIte]

private lemma agpInf_incomp {m extra : ℕ} {x y : AGPElem m extra}
    (h1 : agpL1 m extra x < agpL1 m extra y) (h2 : agpL2 m extra y < agpL2 m extra x) :
    x ⊓ y = incompInf x y := by
  have hxy : ¬ x ≤ y := fun h ↦ by have := (le_def.mp h).2; omega
  have hyx : ¬ y ≤ x := fun h ↦ by have := (le_def.mp h).1; omega
  change agpInf x y = _; simp only [agpInf, hxy, hyx, h1.le, ↓reduceIte]

/-- `d1` is the join of atoms `a1` and `a2`. -/
theorem d1_eq_a1_sup_a2 (m extra : ℕ) : (AGPElem.d1 : AGPElem m extra) = .a1 ⊔ .a2 := by
  symm; rw [agpSup_incomp (by simp) (by simp; omega)]; rfl
/-- `c` is the join of atoms `a2` and `a3`. -/
theorem c_eq_a2_sup_a3 (m extra : ℕ) : (AGPElem.c : AGPElem m extra) = .a2 ⊔ .a3 := by
  symm; rw [agpSup_incomp (by simp) (by simp)]; rfl
/-- `d2` is the join of atoms `a3` and `a4`. -/
theorem d2_eq_a3_sup_a4 (m extra : ℕ) : (AGPElem.d2 : AGPElem m extra) = .a3 ⊔ .a4 := by
  symm; rw [agpSup_incomp (by simp; omega) (by simp)]; rfl
/-- `b1` is the meet of `d1` and `c`. -/
theorem b1_eq_d1_inf_c (m extra : ℕ) : (AGPElem.b1 : AGPElem m extra) = .d1 ⊓ .c := by
  symm; rw [agpInf_incomp (by simp) (by simp; omega)]; rfl
/-- `b2` is the meet of `c` and `d2`. -/
theorem b2_eq_c_inf_d2 (m extra : ℕ) : (AGPElem.b2 : AGPElem m extra) = .c ⊓ .d2 := by
  symm; rw [agpInf_incomp (by simp; omega) (by simp)]; rfl
/-- `bot` is the meet of `a1` and `a4`. -/
theorem bot_eq_a1_inf_a4 (m extra : ℕ) : (AGPElem.bot : AGPElem m extra) = .a1 ⊓ .a4 := by
  symm; rw [agpInf_incomp (by simp) (by simp)]; rfl
/-- `top` is the join of `a1` and `a4`. -/
theorem top_eq_a1_sup_a4 (m extra : ℕ) : (AGPElem.top : AGPElem m extra) = .a1 ⊔ .a4 := by
  symm; rw [agpSup_incomp (by simp) (by simp)]; rfl
/-- Outermost `alpha ⟨m, _⟩` is `d1 ⊔ c`. -/
theorem alpha_last_eq_d1_sup_c (m extra : ℕ) :
    (AGPElem.alpha ⟨m, Nat.lt_succ_self m⟩ : AGPElem m extra) = .d1 ⊔ .c := by
  symm; rw [agpSup_incomp (by simp) (by simp; omega)]; rfl
/-- Outermost `beta ⟨m, _⟩` is `d2 ⊔ c`. -/
theorem beta_last_eq_d2_sup_c (m extra : ℕ) :
    (AGPElem.beta ⟨m, Nat.lt_succ_self m⟩ : AGPElem m extra) = .d2 ⊔ .c := by
  symm; rw [sup_comm, agpSup_incomp (by simp; omega) (by simp)]; rfl
/-- Joining `a1` with `c` yields outermost `alpha ⟨m, _⟩`. -/
theorem a1_sup_c_eq_alpha_last (m extra : ℕ) :
    (AGPElem.a1 : AGPElem m extra) ⊔ .c = .alpha ⟨m, Nat.lt_succ_self m⟩ := by
  rw [agpSup_incomp (by simp) (by simp; omega)]; rfl
/-- Joining `a4` with `c` yields outermost `beta ⟨m, _⟩`. -/
theorem a4_sup_c_eq_beta_last (m extra : ℕ) :
    (AGPElem.a4 : AGPElem m extra) ⊔ .c = .beta ⟨m, Nat.lt_succ_self m⟩ := by
  rw [sup_comm, agpSup_incomp (by simp; omega) (by simp)]; rfl
/-- Each `gamma j` is `alpha j ⊓ beta j`. -/
theorem gamma_eq_alpha_inf_beta (m extra : ℕ) (j : Fin (m + 1)) :
    (AGPElem.gamma j : AGPElem m extra) = .alpha j ⊓ .beta j := by
  symm; rw [agpInf_incomp (by simp only [agpL1_alpha, agpL1_beta_def]; split_ifs <;> omega)
    (by simp only [agpL2_beta, agpL2_alpha_def]; split_ifs <;> omega)]; rfl
/-- Each `delta j` is `eps j ⊔ phi j`. -/
theorem delta_eq_eps_sup_phi (m extra : ℕ) (j : Fin (m + 1)) :
    (AGPElem.delta j : AGPElem m extra) = .eps j ⊔ .phi j := by
  symm; rw [agpSup_incomp (by simp only [agpL1_eps, agpL1_phi_def]; split_ifs <;> omega)
    (by simp only [agpL2_phi, agpL2_eps_def]; split_ifs <;> omega)]; simp [incompSup]
/-- Outermost `eps ⟨m, _⟩` is `d1 ⊓ gamma ⟨m, _⟩`. -/
theorem eps_last_eq_d1_inf_gamma (m extra : ℕ) :
    (AGPElem.eps ⟨m, Nat.lt_succ_self m⟩ : AGPElem m extra) =
      .d1 ⊓ .gamma ⟨m, Nat.lt_succ_self m⟩ := by
  symm; rw [agpInf_incomp (by simp; omega) (by simp; omega)]; rfl
/-- Outermost `phi ⟨m, _⟩` is `gamma ⟨m, _⟩ ⊓ d2`. -/
theorem phi_last_eq_gamma_inf_d2 (m extra : ℕ) :
    (AGPElem.phi ⟨m, Nat.lt_succ_self m⟩ : AGPElem m extra) =
      .gamma ⟨m, Nat.lt_succ_self m⟩ ⊓ .d2 := by
  symm; rw [agpInf_incomp (by simp; omega) (by simp; omega)]; rfl
/-- Each `eps j` and `phi j` meet at `bot`. -/
theorem eps_inf_phi_eq_bot (m extra : ℕ) (j : Fin (m + 1)) :
    (AGPElem.eps j : AGPElem m extra) ⊓ .phi j = .bot := by
  rw [agpInf_incomp (by simp only [agpL1_eps, agpL1_phi_def]; split_ifs <;> omega)
    (by simp only [agpL2_phi, agpL2_eps_def]; split_ifs <;> omega)]; rfl
/-- Outermost `alpha ⟨m, _⟩` and `beta ⟨m, _⟩` join to `top`. -/
theorem alpha_last_sup_beta_last_eq_top (m extra : ℕ) :
    (AGPElem.alpha ⟨m, Nat.lt_succ_self m⟩ : AGPElem m extra) ⊔
      .beta ⟨m, Nat.lt_succ_self m⟩ = .top := by
  rw [agpSup_incomp (by simp; omega) (by simp; omega)]; simp [incompSup]
/-- Inner shell `alpha k` is `eps (k + 1) ⊔ c`. -/
theorem alpha_eq_eps_sup_c {m extra k : ℕ} (hk : k < m) :
    (AGPElem.alpha ⟨k, by omega⟩ : AGPElem m extra) = .eps ⟨k + 1, by omega⟩ ⊔ .c := by
  symm; rw [agpSup_incomp (by simp; omega) (by simp)]; simp [incompSup]
/-- Inner shell `beta k` is `phi (k + 1) ⊔ c`. -/
theorem beta_eq_phi_sup_c {m extra k : ℕ} (hk : k < m) :
    (AGPElem.beta ⟨k, by omega⟩ : AGPElem m extra) = .phi ⟨k + 1, by omega⟩ ⊔ .c := by
  symm; rw [sup_comm, agpSup_incomp (by simp) (by simp; omega)]; simp [incompSup]
/-- Inner shell `eps k` is `eps (k + 1) ⊓ gamma k`. -/
theorem eps_eq_eps_inf_gamma {m extra k : ℕ} (hk : k < m) :
    (AGPElem.eps ⟨k, by omega⟩ : AGPElem m extra) =
      .eps ⟨k + 1, by omega⟩ ⊓ .gamma ⟨k, by omega⟩ := by
  symm; rw [agpInf_incomp (by simp; omega) (by simp; omega)]; rfl
/-- Inner shell `phi k` is `gamma k ⊓ phi (k + 1)`. -/
theorem phi_eq_gamma_inf_phi {m extra k : ℕ} (hk : k < m) :
    (AGPElem.phi ⟨k, by omega⟩ : AGPElem m extra) =
      .gamma ⟨k, by omega⟩ ⊓ .phi ⟨k + 1, by omega⟩ := by
  symm; rw [agpInf_incomp (by simp; omega) (by simp; omega)]; rfl
/-- Inner shell `alpha k` and `beta k` join to `delta (k + 1)`. -/
theorem alpha_sup_beta_eq_delta_succ {m extra k : ℕ} (hk : k < m) :
    (AGPElem.alpha ⟨k, by omega⟩ : AGPElem m extra) ⊔ .beta ⟨k, by omega⟩ =
      .delta ⟨k + 1, by omega⟩ := by
  rw [agpSup_incomp (by simp [hk]) (by simp [hk])]; simp [incompSup, hk.ne]

/-- `AGPElem m extra` is generated as a lattice by its atoms. -/
theorem sublattice_closure_atoms_eq_top (m extra : ℕ) :
    sInf {M : Sublattice (AGPElem m extra) |
      {x | IsAtom x} ⊆ (M : Set (AGPElem m extra))} = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ Sublattice.mem_sInf.mpr fun M hM ↦ ?_
  have ha1 : (.a1 : AGPElem m extra) ∈ M := hM ((isAtom_agpElem_iff .a1).mpr (by simp))
  have ha2 : (.a2 : AGPElem m extra) ∈ M := hM ((isAtom_agpElem_iff .a2).mpr (by simp))
  have ha3 : (.a3 : AGPElem m extra) ∈ M := hM ((isAtom_agpElem_iff .a3).mpr (by simp))
  have ha4 : (.a4 : AGPElem m extra) ∈ M := hM ((isAtom_agpElem_iff .a4).mpr (by simp))
  have hex : ∀ r : Fin extra, (.extra r : AGPElem m extra) ∈ M := fun r ↦
    hM ((isAtom_agpElem_iff (.extra r)).mpr (by simp))
  have hd1 : (.d1 : AGPElem m extra) ∈ M := d1_eq_a1_sup_a2 m extra ▸ M.sup_mem ha1 ha2
  have hc : (.c : AGPElem m extra) ∈ M := c_eq_a2_sup_a3 m extra ▸ M.sup_mem ha2 ha3
  have hd2 : (.d2 : AGPElem m extra) ∈ M := d2_eq_a3_sup_a4 m extra ▸ M.sup_mem ha3 ha4
  have hshell : ∀ d ≤ m, (.alpha ⟨m - d, by omega⟩ : AGPElem m extra) ∈ M ∧
      (.beta ⟨m - d, by omega⟩ : AGPElem m extra) ∈ M ∧
      (.gamma ⟨m - d, by omega⟩ : AGPElem m extra) ∈ M ∧
      (.eps ⟨m - d, by omega⟩ : AGPElem m extra) ∈ M ∧
      (.phi ⟨m - d, by omega⟩ : AGPElem m extra) ∈ M := fun d hd ↦ by
    induction d with
    | zero =>
      have ha := alpha_last_eq_d1_sup_c m extra ▸ M.sup_mem hd1 hc
      have hb := beta_last_eq_d2_sup_c m extra ▸ M.sup_mem hd2 hc
      have hg := gamma_eq_alpha_inf_beta m extra ⟨m, Nat.lt_succ_self m⟩ ▸ M.inf_mem ha hb
      simpa using ⟨ha, hb, hg, eps_last_eq_d1_inf_gamma m extra ▸ M.inf_mem hd1 hg,
        phi_last_eq_gamma_inf_d2 m extra ▸ M.inf_mem hg hd2⟩
    | succ d ih =>
      obtain ⟨_, _, _, he_prev, hp_prev⟩ := ih (by omega)
      have hk : m - (d + 1) < m := by omega
      have hsucc : m - (d + 1) + 1 = m - d := by omega
      have he_p : (.eps ⟨m - (d + 1) + 1, by omega⟩ : AGPElem m extra) ∈ M := by
        simpa only [hsucc] using he_prev
      have hp_p : (.phi ⟨m - (d + 1) + 1, by omega⟩ : AGPElem m extra) ∈ M := by
        simpa only [hsucc] using hp_prev
      have ha := alpha_eq_eps_sup_c hk ▸ M.sup_mem he_p hc
      have hb := beta_eq_phi_sup_c hk ▸ M.sup_mem hp_p hc
      have hg := gamma_eq_alpha_inf_beta m extra ⟨m - (d + 1), by omega⟩ ▸ M.inf_mem ha hb
      exact ⟨ha, hb, hg, eps_eq_eps_inf_gamma hk ▸ M.inf_mem he_p hg,
        phi_eq_gamma_inf_phi hk ▸ M.inf_mem hg hp_p⟩
  have hfin : ∀ j : Fin (m + 1),
      (.alpha j : AGPElem m extra) ∈ M ∧ (.beta j : AGPElem m extra) ∈ M ∧
      (.gamma j : AGPElem m extra) ∈ M ∧ (.eps j : AGPElem m extra) ∈ M ∧
      (.phi j : AGPElem m extra) ∈ M := fun j ↦ by
    have hj : m - (m - j.1) = j.1 := by omega
    simpa [Fin.ext_iff, hj] using hshell (m - j.1) (Nat.sub_le m j.1)
  cases x with
  | bot => exact bot_eq_a1_inf_a4 m extra ▸ M.inf_mem ha1 ha4
  | a1 => exact ha1 | a2 => exact ha2 | a3 => exact ha3 | a4 => exact ha4
  | b1 => exact b1_eq_d1_inf_c m extra ▸ M.inf_mem hd1 hc
  | b2 => exact b2_eq_c_inf_d2 m extra ▸ M.inf_mem hc hd2
  | c => exact hc | d1 => exact hd1 | d2 => exact hd2
  | alpha j => exact (hfin j).1 | beta j => exact (hfin j).2.1 | gamma j => exact (hfin j).2.2.1
  | delta j => exact delta_eq_eps_sup_phi m extra j ▸ M.sup_mem (hfin j).2.2.2.1 (hfin j).2.2.2.2
  | eps j => exact (hfin j).2.2.2.1 | phi j => exact (hfin j).2.2.2.2
  | top => exact top_eq_a1_sup_a4 m extra ▸ M.sup_mem ha1 ha4 | extra r => exact hex r

/-! ### 6. Source Discrepancy Counterexample and Impossibility Theorems -/

private lemma atom_ne_sup {L : Type*} [Lattice L] [OrderBot L] {x y z : L}
    (hx : IsAtom x) (hz : IsAtom z) (hxz : x ≠ z) : x ⊔ y ≠ z :=
  fun h ↦ hxz (hz.le_iff_eq hx.ne_bot |>.mp (h ▸ le_sup_left))
private lemma atom_ne_sup' {L : Type*} [Lattice L] [OrderBot L] {x y z : L}
    (hy : IsAtom y) (hz : IsAtom z) (hyz : y ≠ z) : x ⊔ y ≠ z :=
  fun h ↦ hyz (hz.le_iff_eq hy.ne_bot |>.mp (h ▸ le_sup_right))
private lemma sup_ne_bot {L : Type*} [Lattice L] [OrderBot L] {x y : L} (hx : IsAtom x) :
    x ⊔ y ≠ ⊥ := fun h ↦ hx.ne_bot (le_bot_iff.mp (h ▸ le_sup_left))
private lemma nonjoin_ne_eight {L : Type*} [Lattice L] [BoundedOrder L] {a₁ a₂ a₃ a₄ b : L}
    (htop : ⊤ = a₁ ⊔ a₂ ⊔ a₃ ⊔ a₄)
    (hb : ∀ s : Finset L, s.Nonempty → (∀ x ∈ s, x = a₁ ∨ x = a₂ ∨ x = a₃ ∨ x = a₄) →
      b ≠ s.sup id) :
    b ≠ a₁ ∧ b ≠ a₂ ∧ b ≠ a₃ ∧ b ≠ a₄ ∧ b ≠ a₁ ⊔ a₂ ∧ b ≠ a₂ ⊔ a₃ ∧ b ≠ a₃ ⊔ a₄ ∧ b ≠ ⊤ := by
  classical
  have htop_eq : (⊤ : L) = ({a₁, a₂, a₃, a₄} : Finset L).sup id := by
    rw [htop]; simp only [Finset.sup_insert, Finset.sup_singleton, id_eq, sup_assoc]
  exact ⟨by simpa using hb {a₁} (by simp) (by simp), by simpa using hb {a₂} (by simp) (by simp),
    by simpa using hb {a₃} (by simp) (by simp), by simpa using hb {a₄} (by simp) (by simp),
    by simpa [Finset.sup_insert, Finset.sup_singleton] using hb {a₁, a₂} (by simp) (by simp),
    by simpa [Finset.sup_insert, Finset.sup_singleton] using hb {a₂, a₃} (by simp) (by simp),
    by simpa [Finset.sup_insert, Finset.sup_singleton] using hb {a₃, a₄} (by simp) (by simp),
    htop_eq ▸ hb {a₁, a₂, a₃, a₄} (by simp) (by simp)⟩

/-- Any finite bounded lattice with 4 distinct atoms `a₁, a₂, a₃, a₄` generating
`⊤ = a₁ ⊔ a₂ ⊔ a₃ ⊔ a₄` in which `(a₁ ⊔ a₂) ⊓ (a₂ ⊔ a₃)` and `(a₂ ⊔ a₃) ⊓ (a₃ ⊔ a₄)`
are not joins of nonempty subsets of `{a₁, a₂, a₃, a₄}` has at least `11` elements. -/
theorem four_atom_nonjoin_min_card {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {a₁ a₂ a₃ a₄ : L} (ha₁ : IsAtom a₁) (ha₂ : IsAtom a₂) (ha₃ : IsAtom a₃) (ha₄ : IsAtom a₄)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h14 : a₁ ≠ a₄)
    (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄) (h34 : a₃ ≠ a₄)
    (htop : ⊤ = a₁ ⊔ a₂ ⊔ a₃ ⊔ a₄)
    (hb₁ : ∀ s : Finset L, s.Nonempty → (∀ x ∈ s, x = a₁ ∨ x = a₂ ∨ x = a₃ ∨ x = a₄) →
      (a₁ ⊔ a₂) ⊓ (a₂ ⊔ a₃) ≠ s.sup id)
    (hb₂ : ∀ s : Finset L, s.Nonempty → (∀ x ∈ s, x = a₁ ∨ x = a₂ ∨ x = a₃ ∨ x = a₄) →
      (a₂ ⊔ a₃) ⊓ (a₃ ⊔ a₄) ≠ s.sup id) :
    11 ≤ Nat.card L := by
  classical
  have nb1_bot : (a₁ ⊔ a₂) ⊓ (a₂ ⊔ a₃) ≠ ⊥ := fun h ↦
    ha₂.ne_bot (le_bot_iff.mp (h ▸ le_inf le_sup_right le_sup_left))
  have nb2_bot : (a₂ ⊔ a₃) ⊓ (a₃ ⊔ a₄) ≠ ⊥ := fun h ↦
    ha₃.ne_bot (le_bot_iff.mp (h ▸ le_inf le_sup_right le_sup_left))
  obtain ⟨nb1_a1, nb1_a2, nb1_a3, nb1_a4, nb1_d1, nb1_c, nb1_d2, nb1_top⟩ :=
    nonjoin_ne_eight htop hb₁
  obtain ⟨nb2_a1, nb2_a2, nb2_a3, nb2_a4, nb2_d1, nb2_c, nb2_d2, nb2_top⟩ :=
    nonjoin_ne_eight htop hb₂
  have hb12 : (a₁ ⊔ a₂) ⊓ (a₂ ⊔ a₃) ≠ (a₂ ⊔ a₃) ⊓ (a₃ ⊔ a₄) := fun h ↦ nb1_c <|
    le_antisymm inf_le_right
      (sup_le (le_inf le_sup_right le_sup_left) (h ▸ le_inf le_sup_right le_sup_left))
  have hd1_c : a₁ ⊔ a₂ ≠ a₂ ⊔ a₃ := fun h ↦ nb1_d1 (by simp [h])
  have hc_d2 : a₂ ⊔ a₃ ≠ a₃ ⊔ a₄ := fun h ↦ nb2_c (by simp [h])
  have hd1_d2 : a₁ ⊔ a₂ ≠ a₃ ⊔ a₄ := fun h ↦ nb1_c <| by
    have htop1 : a₁ ⊔ a₂ = ⊤ := le_antisymm le_top <| by
      rw [htop]; exact sup_le (sup_le (sup_le le_sup_left le_sup_right) (h ▸ le_sup_left))
        (h ▸ le_sup_right)
    simp [htop1]
  have hd1_top : a₁ ⊔ a₂ ≠ ⊤ := fun h ↦ nb1_c (by simp [h])
  have hc_top : a₂ ⊔ a₃ ≠ ⊤ := fun h ↦ nb1_d1 (by simp [h])
  have hd2_top : a₃ ⊔ a₄ ≠ ⊤ := fun h ↦ nb2_c (by simp [h])
  have htop_bot : (⊤ : L) ≠ ⊥ := fun h ↦ ha₁.ne_bot (le_bot_iff.mp (h ▸ le_top))
  have htop_a1 : (⊤ : L) ≠ a₁ := fun h ↦ h12 (ha₁.le_iff_eq ha₂.ne_bot |>.mp (h ▸ le_top)).symm
  have htop_a2 : (⊤ : L) ≠ a₂ := fun h ↦ h12 (ha₂.le_iff_eq ha₁.ne_bot |>.mp (h ▸ le_top))
  have htop_a3 : (⊤ : L) ≠ a₃ := fun h ↦ h13 (ha₃.le_iff_eq ha₁.ne_bot |>.mp (h ▸ le_top))
  have htop_a4 : (⊤ : L) ≠ a₄ := fun h ↦ h14 (ha₄.le_iff_eq ha₁.ne_bot |>.mp (h ▸ le_top))
  let l : List L := [⊥, a₁, a₂, a₃, a₄, a₁ ⊔ a₂, a₂ ⊔ a₃, a₃ ⊔ a₄,
    (a₁ ⊔ a₂) ⊓ (a₂ ⊔ a₃), (a₂ ⊔ a₃) ⊓ (a₃ ⊔ a₄), ⊤]
  have hnd : l.Nodup := by
    simp only [l, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨ha₁.ne_bot.symm, ha₂.ne_bot.symm, ha₃.ne_bot.symm, ha₄.ne_bot.symm,
        (sup_ne_bot ha₁).symm, (sup_ne_bot ha₂).symm, (sup_ne_bot ha₃).symm,
        nb1_bot.symm, nb2_bot.symm, htop_bot.symm⟩,
      ⟨h12, h13, h14, (atom_ne_sup' ha₂ ha₁ h12.symm).symm, (atom_ne_sup ha₂ ha₁ h12.symm).symm,
        (atom_ne_sup ha₃ ha₁ h13.symm).symm, nb1_a1.symm, nb2_a1.symm, htop_a1.symm⟩,
      ⟨h23, h24, (atom_ne_sup ha₁ ha₂ h12).symm, (atom_ne_sup' ha₃ ha₂ h23.symm).symm,
        (atom_ne_sup ha₃ ha₂ h23.symm).symm, nb1_a2.symm, nb2_a2.symm, htop_a2.symm⟩,
      ⟨h34, (atom_ne_sup ha₁ ha₃ h13).symm, (atom_ne_sup ha₂ ha₃ h23).symm,
        (atom_ne_sup' ha₄ ha₃ h34.symm).symm, nb1_a3.symm, nb2_a3.symm, htop_a3.symm⟩,
      ⟨(atom_ne_sup ha₁ ha₄ h14).symm, (atom_ne_sup ha₂ ha₄ h24).symm,
        (atom_ne_sup ha₃ ha₄ h34).symm, nb1_a4.symm, nb2_a4.symm, htop_a4.symm⟩,
      ⟨hd1_c, hd1_d2, nb1_d1.symm, nb2_d1.symm, hd1_top⟩,
      ⟨hc_d2, nb1_c.symm, nb2_c.symm, hc_top⟩,
      ⟨nb1_d2.symm, nb2_d2.symm, hd2_top⟩, ⟨hb12, nb1_top⟩, nb2_top⟩
  have hF : Fintype L := Fintype.ofFinite L
  have hlen : l.length = 11 := rfl
  rw [Nat.card_eq_fintype_card, ← hlen, ← List.toFinset_card_of_nodup hnd]
  exact Finset.card_le_univ l.toFinset

/-- In any lattice with `a₃ ≤ b₂ < φ₁` and `¬ a₃ ≤ d₁`, the element `φ₁` cannot equal `γ₁ ⊓ d₁`. -/
theorem phi_ne_gamma_inf_d1 {L : Type*} [Lattice L] {a₃ b₂ φ₁ γ₁ d₁ : L}
    (ha₃ : a₃ ≤ b₂) (hb₂ : b₂ < φ₁) (hnd₁ : ¬ a₃ ≤ d₁) : φ₁ ≠ γ₁ ⊓ d₁ :=
  fun h ↦ hnd₁ ((ha₃.trans hb₂.le).trans (h ▸ inf_le_right))
/-- On `AGPElem m extra`, no shell element `phi j` equals `gamma j ⊓ d1`. -/
theorem phi_ne_gamma_inf_d1_agpElem (m extra : ℕ) (j : Fin (m + 1)) :
    (AGPElem.phi j : AGPElem m extra) ≠ .gamma j ⊓ .d1 :=
  phi_ne_gamma_inf_d1 (a₃ := .a3) (b₂ := .b2) (le_def.mpr ⟨by simp, by simp⟩)
    (b2_lt_phi_lt_d2 m extra j).1 (by simp [le_def])
/-- In any bounded lattice with `ε < d < α < ⊤`, the top element cannot equal `ε ⊓ φ`. -/
theorem top_ne_meet_of_lt_top {L : Type*} [Lattice L] [BoundedOrder L]
    {ε d α φ : L} (hεd : ε < d) (hdα : d < α) (hαtop : α < ⊤) : ⊤ ≠ ε ⊓ φ :=
  (lt_of_le_of_lt inf_le_left (hεd.trans (hdα.trans hαtop))).ne'
/-- On `AGPElem m extra`, `⊤` never equals `eps j ⊓ phi j`. -/
theorem top_ne_eps_inf_phi_agpElem (m extra : ℕ) (j : Fin (m + 1)) :
    (⊤ : AGPElem m extra) ≠ .eps j ⊓ .phi j := by rw [eps_inf_phi_eq_bot, top_eq]; simp

private lemma mem_sixteen_lt_phi_cases {L : Type*} [Lattice L] [BoundedOrder L]
    {a₁ a₂ a₃ a₄ b₁ b₂ d₁ c d₂ α₁ β₁ γ₁ ε₁ φ₁ : L}
    (hd₁ : d₁ = a₁ ⊔ a₂) (hc : c = a₂ ⊔ a₃) (hb₁ : b₁ = d₁ ⊓ c)
    (hα₁ : α₁ = d₁ ⊔ c) (hβ₁ : β₁ = d₂ ⊔ c) (hφ₁ : φ₁ = γ₁ ⊓ d₂)
    (hna₁d₂ : ¬ a₁ ≤ d₂) (hna₂d₂ : ¬ a₂ ≤ d₂) (hna₄γ₁ : ¬ a₄ ≤ γ₁) (hb₁ε₁ : b₁ < ε₁) {z : L}
    (hz : z ∈ ({⊥, a₁, a₂, a₃, a₄, b₁, b₂, d₁, c, d₂, α₁, β₁, γ₁, ε₁, φ₁, ⊤} : Set L))
    (hzφ : z < φ₁) : z = ⊥ ∨ z = a₃ ∨ z = b₂ := by
  have hφγ : φ₁ ≤ γ₁ := hφ₁ ▸ inf_le_left; have hφd₂ : φ₁ ≤ d₂ := hφ₁ ▸ inf_le_right
  have ha₁d₁ : a₁ ≤ d₁ := hd₁ ▸ le_sup_left; have ha₂c : a₂ ≤ c := hc ▸ le_sup_left
  have ha₂b₁ : a₂ ≤ b₁ := hb₁ ▸ le_inf (hd₁ ▸ le_sup_right) ha₂c
  have ha₁α₁ : a₁ ≤ α₁ := ha₁d₁.trans (hα₁ ▸ le_sup_left)
  have hφβ₁ : φ₁ ≤ β₁ := hφd₂.trans (hβ₁ ▸ le_sup_left)
  have ha₂ε₁ : a₂ ≤ ε₁ := ha₂b₁.trans hb₁ε₁.le
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | simp | exact (lt_irrefl _ hzφ).elim | exact (not_lt_of_ge le_top hzφ).elim
    | exact (not_lt_of_ge hφd₂ hzφ).elim | exact (not_lt_of_ge hφγ hzφ).elim
    | exact (not_lt_of_ge hφβ₁ hzφ).elim | exact (hna₁d₂ (hzφ.le.trans hφd₂)).elim
    | exact (hna₂d₂ (hzφ.le.trans hφd₂)).elim | exact (hna₄γ₁ (hzφ.le.trans hφγ)).elim
    | exact (hna₂d₂ (ha₂b₁.trans (hzφ.le.trans hφd₂))).elim
    | exact (hna₁d₂ (ha₁d₁.trans (hzφ.le.trans hφd₂))).elim
    | exact (hna₂d₂ (ha₂c.trans (hzφ.le.trans hφd₂))).elim
    | exact (hna₁d₂ (ha₁α₁.trans (hzφ.le.trans hφd₂))).elim
    | exact (hna₂d₂ (ha₂ε₁.trans (hzφ.le.trans hφd₂))).elim

private lemma mem_sixteen_gt_a3_cases {L : Type*} [Lattice L] [BoundedOrder L]
    {a₁ a₂ a₃ a₄ b₁ b₂ d₁ c d₂ α₁ β₁ γ₁ ε₁ φ₁ : L}
    (ha₁ : IsAtom a₁) (ha₂ : IsAtom a₂) (ha₃ : IsAtom a₃) (ha₄ : IsAtom a₄)
    (hb₁ : b₁ = d₁ ⊓ c) (hε₁ : ε₁ = d₁ ⊓ γ₁) (hna₃d₁ : ¬ a₃ ≤ d₁) {z : L}
    (hz : z ∈ ({⊥, a₁, a₂, a₃, a₄, b₁, b₂, d₁, c, d₂, α₁, β₁, γ₁, ε₁, φ₁, ⊤} : Set L))
    (ha₃z : a₃ < z) :
    z = b₂ ∨ z = c ∨ z = φ₁ ∨ z = d₂ ∨ z = γ₁ ∨ z = α₁ ∨ z = β₁ ∨ z = ⊤ := by
  have hb₁d₁ : b₁ ≤ d₁ := hb₁ ▸ inf_le_left; have hε₁d₁ : ε₁ ≤ d₁ := hε₁ ▸ inf_le_left
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | simp | exact (not_lt_bot ha₃z).elim | exact (lt_irrefl _ ha₃z).elim
    | exact (ha₃.ne_bot (ha₁.2 _ ha₃z)).elim | exact (ha₃.ne_bot (ha₂.2 _ ha₃z)).elim
    | exact (ha₃.ne_bot (ha₄.2 _ ha₃z)).elim | exact (hna₃d₁ ha₃z.le).elim
    | exact (hna₃d₁ (ha₃z.le.trans hb₁d₁)).elim | exact (hna₃d₁ (ha₃z.le.trans hε₁d₁)).elim

/-- If a bounded lattice `L` consists of the 16 elements
`S = {⊥, a₁, a₂, a₃, a₄, b₁, b₂, d₁, c, d₂, α₁, β₁, γ₁, ε₁, φ₁, ⊤}` together with a distinct
element `δ₁ ∉ S` satisfying `δ₁ < φ₁`, then `S` forms a proper sublattice of `L` containing all
atoms of `L`, so `δ₁` does not lie in the sublattice generated by the atoms. -/
theorem not_atomGenerated_of_delta_lt_phi {L : Type*} [Lattice L] [BoundedOrder L]
    {a₁ a₂ a₃ a₄ b₁ b₂ d₁ c d₂ α₁ β₁ γ₁ δ₁ ε₁ φ₁ : L}
    (hatoms : {a : L | IsAtom a} = {a₁, a₂, a₃, a₄})
    (hd₁ : d₁ = a₁ ⊔ a₂) (hc : c = a₂ ⊔ a₃) (hd₂ : d₂ = a₃ ⊔ a₄)
    (hb₁ : b₁ = d₁ ⊓ c) (hb₂ : b₂ = c ⊓ d₂)
    (hα₁ : α₁ = d₁ ⊔ c) (hβ₁ : β₁ = d₂ ⊔ c) (hγ₁ : γ₁ = α₁ ⊓ β₁)
    (hε₁ : ε₁ = d₁ ⊓ γ₁) (hφ₁ : φ₁ = γ₁ ⊓ d₂)
    (hna₃d₁ : ¬ a₃ ≤ d₁) (hna₁d₂ : ¬ a₁ ≤ d₂) (hna₂d₂ : ¬ a₂ ≤ d₂) (hna₄γ₁ : ¬ a₄ ≤ γ₁)
    (hb₁ε₁ : b₁ < ε₁) (hb₂φ₁ : b₂ < φ₁) (hδφ : δ₁ < φ₁)
    (hδS : δ₁ ∉ ({⊥, a₁, a₂, a₃, a₄, b₁, b₂, d₁, c, d₂, α₁, β₁, γ₁, ε₁, φ₁, ⊤} : Set L))
    (huniv : ({⊥, a₁, a₂, a₃, a₄, b₁, b₂, d₁, c, d₂, α₁, β₁, γ₁, ε₁, φ₁, ⊤} : Set L) ∪ {δ₁} =
      Set.univ) :
    δ₁ ∉ sInf {M : Sublattice L | {a | IsAtom a} ⊆ (M : Set L)} ∧
      sInf {M : Sublattice L | {a | IsAtom a} ⊆ (M : Set L)} ≠ ⊤ := by
  set S : Set L := {⊥, a₁, a₂, a₃, a₄, b₁, b₂, d₁, c, d₂, α₁, β₁, γ₁, ε₁, φ₁, ⊤}
  have mem_or_eq : ∀ z : L, z ∈ S ∨ z = δ₁ := fun z ↦
    ((Set.ext_iff.mp huniv z).mpr trivial).elim Or.inl (Or.inr ∘ Set.mem_singleton_iff.mp)
  have ha₁ : IsAtom a₁ := (Set.ext_iff.mp hatoms a₁).mpr (by simp)
  have ha₂ : IsAtom a₂ := (Set.ext_iff.mp hatoms a₂).mpr (by simp)
  have ha₃ : IsAtom a₃ := (Set.ext_iff.mp hatoms a₃).mpr (by simp)
  have ha₄ : IsAtom a₄ := (Set.ext_iff.mp hatoms a₄).mpr (by simp)
  have ha₃b₂ : a₃ ≤ b₂ := hb₂ ▸ le_inf (hc ▸ le_sup_right) (hd₂ ▸ le_sup_left)
  have hb₂_mem : b₂ ∈ S := by simp [S]
  have hc_mem : c ∈ S := by simp [S]
  have hsup : ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → x ⊔ y ∈ S := fun x hx y hy ↦
    (mem_or_eq (x ⊔ y)).elim id fun hxy ↦ False.elim <| by
      have hxφ := (lt_of_le_of_ne (hxy ▸ le_sup_left) fun e ↦ hδS (by rwa [← e])).trans hδφ
      have hyφ := (lt_of_le_of_ne (hxy ▸ le_sup_right) fun e ↦ hδS (by rwa [← e])).trans hδφ
      have hx3 := mem_sixteen_lt_phi_cases hd₁ hc hb₁ hα₁ hβ₁ hφ₁ hna₁d₂ hna₂d₂ hna₄γ₁ hb₁ε₁ hx hxφ
      have hy3 := mem_sixteen_lt_phi_cases hd₁ hc hb₁ hα₁ hβ₁ hφ₁ hna₁d₂ hna₂d₂ hna₄γ₁ hb₁ε₁ hy hyφ
      have hcmp : x ≤ y ∨ y ≤ x := by
        rcases hx3 with rfl | rfl | rfl <;> rcases hy3 with rfl | rfl | rfl <;> simp [ha₃b₂]
      exact hcmp.elim (fun hle ↦ by rw [sup_eq_right.mpr hle] at hxy; exact hδS (hxy ▸ hy))
        (fun hle ↦ by rw [sup_eq_left.mpr hle] at hxy; exact hδS (hxy ▸ hx))
  have ha₃δ : a₃ < δ₁ := by
    by_cases hex : ∃ z, ⊥ < z ∧ z < δ₁
    · obtain ⟨z, hbz, hzδ⟩ := hex
      rcases mem_sixteen_lt_phi_cases hd₁ hc hb₁ hα₁ hβ₁ hφ₁ hna₁d₂ hna₂d₂ hna₄γ₁ hb₁ε₁
          ((mem_or_eq z).resolve_right hzδ.ne) (hzδ.trans hδφ) with rfl | rfl | rfl
      · exact (lt_irrefl ⊥ hbz).elim
      · exact hzδ
      · exact lt_of_le_of_lt ha₃b₂ hzδ
    · exfalso; have hbot_mem : (⊥ : L) ∈ S := by simp [S]
      have hδ_atom : IsAtom δ₁ := ⟨fun e ↦ hδS (by rwa [e]), fun z hz ↦ by
        by_contra hne; exact hex ⟨z, bot_lt_iff_ne_bot.mpr hne, hz⟩⟩
      have hδ4 : δ₁ = a₁ ∨ δ₁ = a₂ ∨ δ₁ = a₃ ∨ δ₁ = a₄ := by
        simpa using (Set.ext_iff.mp hatoms δ₁).mp hδ_atom
      rcases hδ4 with rfl | rfl | rfl | rfl <;> exact hδS (by simp [S])
  have hφ_le : ∀ {w : L},
      w = φ₁ ∨ w = d₂ ∨ w = γ₁ ∨ w = α₁ ∨ w = β₁ ∨ w = ⊤ → φ₁ ≤ w := by
    have hφd₂ : φ₁ ≤ d₂ := hφ₁ ▸ inf_le_right; have hφγ : φ₁ ≤ γ₁ := hφ₁ ▸ inf_le_left
    have hφα : φ₁ ≤ α₁ := hφγ.trans (hγ₁ ▸ inf_le_left)
    have hφβ : φ₁ ≤ β₁ := hφγ.trans (hγ₁ ▸ inf_le_right)
    rintro w (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      first | exact le_rfl | exact le_top | assumption
  have hb₂_le : ∀ {w : L},
      w = b₂ ∨ w = c ∨ w = φ₁ ∨ w = d₂ ∨ w = γ₁ ∨ w = α₁ ∨ w = β₁ ∨ w = ⊤ → b₂ ≤ w := by
    rintro w (rfl | rfl | hw)
    · exact le_rfl
    · exact hb₂ ▸ inf_le_left
    · exact hb₂φ₁.le.trans (hφ_le hw)
  have hc_inf_mem : ∀ {w : L},
      w = c ∨ w = φ₁ ∨ w = d₂ ∨ w = γ₁ ∨ w = α₁ ∨ w = β₁ ∨ w = ⊤ → c ⊓ w ∈ S := by
    have hcwφ : c ⊓ φ₁ = b₂ := le_antisymm
      (hb₂ ▸ inf_le_inf_left c (hφ₁ ▸ inf_le_right)) (le_inf (hb₂ ▸ inf_le_left) hb₂φ₁.le)
    have hcwd₂ : c ⊓ d₂ = b₂ := hb₂.symm
    have hcwγ : c ⊓ γ₁ = c :=
      inf_eq_left.mpr (hγ₁ ▸ le_inf (hα₁ ▸ le_sup_right) (hβ₁ ▸ le_sup_right))
    have hcwα : c ⊓ α₁ = c := inf_eq_left.mpr (hα₁ ▸ le_sup_right)
    have hcwβ : c ⊓ β₁ = c := inf_eq_left.mpr (hβ₁ ▸ le_sup_right)
    rintro w (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      first | simpa using hc_mem | rwa [hcwφ] | rwa [hcwd₂] | rwa [hcwγ] | rwa [hcwα] | rwa [hcwβ]
  have hinf : ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → x ⊓ y ∈ S := by
    intro x hx y hy; rcases mem_or_eq (x ⊓ y) with hmem | hxy; · exact hmem
    exfalso
    have hxU := mem_sixteen_gt_a3_cases ha₁ ha₂ ha₃ ha₄ hb₁ hε₁ hna₃d₁ hx
      (ha₃δ.trans (lt_of_le_of_ne (hxy ▸ inf_le_left) fun e ↦ hδS (by rwa [e])))
    have hyU := mem_sixteen_gt_a3_cases ha₁ ha₂ ha₃ ha₄ hb₁ hε₁ hna₃d₁ hy
      (ha₃δ.trans (lt_of_le_of_ne (hxy ▸ inf_le_right) fun e ↦ hδS (by rwa [e])))
    rcases hxU with rfl | rfl | hxφU
    · rw [inf_eq_left.mpr (hb₂_le hyU)] at hxy; exact hδS (hxy ▸ hb₂_mem)
    · rcases hyU with rfl | hycU
      · rw [inf_eq_right.mpr (hb₂ ▸ inf_le_left)] at hxy; exact hδS (hxy ▸ hb₂_mem)
      · exact hδS (hxy ▸ hc_inf_mem hycU)
    · rcases hyU with rfl | rfl | hyφU
      · rw [inf_eq_right.mpr (hb₂_le (Or.inr (Or.inr hxφU)))] at hxy; exact hδS (hxy ▸ hb₂_mem)
      · rw [inf_comm] at hxy; exact hδS (hxy ▸ hc_inf_mem (Or.inr hxφU))
      · exact not_le_of_gt hδφ (hxy ▸ le_inf (hφ_le hxφU) (hφ_le hyφU))
  let M₀ : Sublattice L := ⟨S, hsup, hinf⟩
  have hatoms_sub : {a : L | IsAtom a} ⊆ (M₀ : Set L) := fun a ha ↦ by
    have ha4 : a = a₁ ∨ a = a₂ ∨ a = a₃ ∨ a = a₄ := by simpa using (Set.ext_iff.mp hatoms a).mp ha
    change a ∈ S; rcases ha4 with rfl | rfl | rfl | rfl <;> simp [S]
  have hδ_not_mem : δ₁ ∉ sInf {M : Sublattice L | {a | IsAtom a} ⊆ (M : Set L)} :=
    fun hmem ↦ hδS (Sublattice.mem_sInf.mp hmem M₀ hatoms_sub)
  exact ⟨hδ_not_mem, fun htop ↦ hδ_not_mem (htop ▸ Sublattice.mem_top δ₁)⟩

end Papers.arxiv_2104_13532
