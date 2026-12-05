module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilchand Mahto, Jagmohan Tanti, "Invariant
   bilinear forms under the rigid motions of a regular polygon", arXiv:2103.01517 (v1),
   https://arxiv.org/abs/2103.01517. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2103_01517.Defs
public import Papers.arxiv_2103_01517.ExplicitIrreps
public import Papers.arxiv_2103_01517.Irreps

import all Papers.arxiv_2103_01517.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting Equivalence Classes of Degree-`n` Representations of `DihedralGroup m`

This module formalizes Theorem 1.1 (``) of `arXiv:2103.01517v1`, establishing the
exact count of isomorphism classes of complex `n`-degree representations of the dihedral group
`DihedralGroup m` (`m ≥ 3`) under standard Lean axioms.

## Main declarations

- `card_tuples_sum_eq`: stars-and-bars count
  `Nat.card { f : Fin (k + 1) → ℕ // ∑ i, f i = N } = Nat.choose (N + k) k`.
- `repClassEquivMultiplicity`: canonical bijection between `RepClass ℂ (DihedralGroup m) n` and
  multiplicity tuples `{ k : IrrepIdx m → ℕ // ∑ i, irrepDeg i * k i = n }` (`m ≥ 1`).
- `card_repClass_dihedral`, `card_repClass_dihedral_Icc`: representation-class counting formula
  over `Finset.range (n / 2 + 1)` and `Finset.Icc 0 (n / 2)`.
- `card_repClass_dihedral_odd`, `card_repClass_dihedral_even`: explicit odd and even
  specializations.
- `card_repClass_dihedral_three_two`, `card_repClass_dihedral_four_two`: concrete sanity evaluations
  at `(m, n) = (3, 2)` (`4`) and `(m, n) = (4, 2)` (`11`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2103.01517v1`):
- Section 1, Theorem 1.1 (``, `main.tex:146-149`).
- Section 6, Proof of Theorem 1.1 (`main.tex:564-593`).

## Formalization Notes

None in Theorem 1.1 or its proof.
-/

public section

namespace Papers.arxiv_2103_01517

section StarsAndBars

private theorem finite_tuples_sum_eq (r N : ℕ) :
    Finite { f : Fin r → ℕ // ∑ i, f i = N } := by
  refine Finite.of_injective
    (f := fun x : { f : Fin r → ℕ // ∑ i, f i = N } ↦
      fun i : Fin r ↦ (⟨x.1 i, by
        have hle : x.1 i ≤ ∑ j : Fin r, x.1 j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega⟩ : Fin (N + 1))) ?_
  intro x y hxy
  ext i
  exact congrArg Fin.val (congrFun hxy i)

private def tupleSuccEquivSigma (k N : ℕ) :
    { f : Fin (k + 2) → ℕ // ∑ i, f i = N } ≃
      Σ r : Fin (N + 1), { g : Fin (k + 1) → ℕ // ∑ i, g i = r.val } where
  toFun x :=
    ⟨⟨∑ i : Fin (k + 1), x.1 i.succ, by
        have h := x.2
        rw [Fin.sum_univ_succ] at h
        omega⟩,
      ⟨fun i ↦ x.1 i.succ, rfl⟩⟩
  invFun y :=
    ⟨Fin.cons (N - y.1.val) y.2.1, by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, y.2.2]
      have hlt := y.1.isLt
      omega⟩
  left_inv x := by
    ext i
    refine Fin.cases ?_ (fun j ↦ by simp) i
    simp only [Fin.cons_zero]
    have h := x.2
    rw [Fin.sum_univ_succ] at h
    omega
  right_inv y := by
    rcases y with ⟨⟨r, hr_lt⟩, ⟨g, hg⟩⟩
    dsimp only at hg
    subst hg
    rfl

/-- Stars-and-bars identity: the number of `(k + 1)`-tuples of natural numbers summing to `N` is
`Nat.choose (N + k) k`. -/
theorem card_tuples_sum_eq (k N : ℕ) :
    Nat.card { f : Fin (k + 1) → ℕ // ∑ i, f i = N } = Nat.choose (N + k) k := by
  induction k generalizing N with
  | zero =>
    have e : { f : Fin 1 → ℕ // ∑ i, f i = N } ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨fun _ ↦ N, by simp⟩
        left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| by
          ext i
          fin_cases i
          simpa using hf.symm
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_unique, Nat.add_zero, Nat.choose_zero_right]
  | succ k ih =>
    have : ∀ r : Fin (N + 1), Finite { g : Fin (k + 1) → ℕ // ∑ i, g i = r.val } :=
      fun r ↦ finite_tuples_sum_eq (k + 1) r.val
    rw [Nat.card_congr (tupleSuccEquivSigma k N), Nat.card_sigma]
    simp_rw [ih]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ Nat.choose (r + k) k) (N + 1)]
    exact Nat.sum_range_add_choose N k

private theorem card_tuples_sum_eq_of_eq {r k N : ℕ} (hr : r = k + 1) :
    Nat.card { f : Fin r → ℕ // ∑ i, f i = N } = Nat.choose (N + k) k := by
  subst hr
  exact card_tuples_sum_eq k N

end StarsAndBars

section RepClassBijection

private noncomputable def transportRep {F G V W : Type*} [Field F] [Monoid G]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (ρ : Representation F G V) (e : V ≃ₗ[F] W) : Representation F G W where
  toFun g := (e.toLinearMap.comp (ρ g)).comp e.symm.toLinearMap
  map_one' := by
    ext w
    simp
  map_mul' g h := by
    ext w
    simp

private noncomputable def transportRepEquiv {F G V W : Type*} [Field F] [Monoid G]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (ρ : Representation F G V) (e : V ≃ₗ[F] W) : ρ.Equiv (transportRep ρ e) where
  toLinearEquiv := e
  isIntertwining' g := by
    ext v
    simp [transportRep]

private noncomputable def modelRepLinearEquiv {m n : ℕ} (k : IrrepIdx m → ℕ)
    (hk : ∑ i, irrepDeg i * k i = n) :
    ModelSpace m k ≃ₗ[ℂ] (Fin n → ℂ) :=
  have : Module.Finite ℂ (ModelSpace m k) := Module.Finite.of_basis (modelBasis m k)
  LinearEquiv.ofFinrankEq (ModelSpace m k) (Fin n → ℂ) (by
    rw [finrank_modelSpace, hk, Module.finrank_fin_fun])

private noncomputable def modelRepOnFin {m n : ℕ} (hm : 1 ≤ m) (k : IrrepIdx m → ℕ)
    (hk : ∑ i, irrepDeg i * k i = n) :
    Representation ℂ (DihedralGroup m) (Fin n → ℂ) :=
  transportRep (modelRep m hm k) (modelRepLinearEquiv k hk)

private theorem equiv_modelRepOnFin {m n : ℕ} (hm : 1 ≤ m) (k : IrrepIdx m → ℕ)
    (hk : ∑ i, irrepDeg i * k i = n) :
    Nonempty ((modelRep m hm k).Equiv (modelRepOnFin hm k hk)) :=
  ⟨transportRepEquiv (modelRep m hm k) (modelRepLinearEquiv k hk)⟩

/-- Canonical bijection between isomorphism classes of complex `n`-degree representations of
`DihedralGroup m` (`m ≥ 1`) and multiplicity tuples `k : IrrepIdx m → ℕ` satisfying
`∑ i, irrepDeg i * k i = n`. -/
noncomputable def repClassEquivMultiplicity {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    RepClass ℂ (DihedralGroup m) n ≃ { k : IrrepIdx m → ℕ // ∑ i, irrepDeg i * k i = n } where
  toFun :=
    Quotient.lift
      (fun ρ : Representation ℂ (DihedralGroup m) (Fin n → ℂ) ↦
        (⟨multiplicity hm ρ, by
          rw [sum_irrepDeg_mul_multiplicity hm ρ, Module.finrank_fin_fun]⟩ :
          { k : IrrepIdx m → ℕ // ∑ i, irrepDeg i * k i = n }))
      (fun ρ σ h ↦ Subtype.ext ((nonempty_equiv_iff_multiplicity_eq hm ρ σ).mp h))
  invFun k := RepClass.mk (modelRepOnFin hm k.1 k.2)
  left_inv c := by
    induction c using Quotient.inductionOn with
    | h ρ =>
      change RepClass.mk (modelRepOnFin hm (multiplicity hm ρ) _) = RepClass.mk ρ
      rw [RepClass.mk_eq_mk_iff]
      obtain ⟨e₁⟩ := equiv_modelRep hm ρ
      obtain ⟨e₂⟩ := equiv_modelRepOnFin hm (multiplicity hm ρ)
        (by rw [sum_irrepDeg_mul_multiplicity hm ρ, Module.finrank_fin_fun])
      exact ⟨e₂.symm.trans e₁.symm⟩
  right_inv k := by
    ext i
    change multiplicity hm (modelRepOnFin hm k.1 k.2) i = k.1 i
    have hmult := (nonempty_equiv_iff_multiplicity_eq hm _ _).mp (equiv_modelRepOnFin hm k.1 k.2)
    rw [← congrFun hmult i, multiplicity_modelRep]

@[simp]
theorem repClassEquivMultiplicity_mk {m : ℕ} (hm : 1 ≤ m) {n : ℕ}
    (ρ : Representation ℂ (DihedralGroup m) (Fin n → ℂ)) :
    (repClassEquivMultiplicity hm n (RepClass.mk ρ)).1 = multiplicity hm ρ := by
  rfl

end RepClassBijection

section CountingDihedral

private def irrepIdxSumEquiv (m : ℕ) :
    IrrepIdx m ≃ Fin (if Even m then 4 else 2) ⊕ Fin ((m - 1) / 2) where
  toFun
    | .degOne i => Sum.inl i
    | .degTwo t => Sum.inr t
  invFun
    | Sum.inl i => .degOne i
    | Sum.inr t => .degTwo t
  left_inv
    | .degOne _ => rfl
    | .degTwo _ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl

private def multiplicityEquivSigma (m n : ℕ) :
    { k : IrrepIdx m → ℕ // ∑ i, irrepDeg i * k i = n } ≃
      Σ s : Fin (n / 2 + 1),
        { b : Fin ((m - 1) / 2) → ℕ // ∑ t, b t = s.val } ×
          { a : Fin (if Even m then 4 else 2) → ℕ // ∑ j, a j = n - 2 * s.val } where
  toFun k :=
    have hsplit : ∑ j : Fin (if Even m then 4 else 2), k.1 (.degOne j) +
        2 * ∑ t : Fin ((m - 1) / 2), k.1 (.degTwo t) = n := by
      have h := k.2
      rw [← Equiv.sum_comp (irrepIdxSumEquiv m).symm, Fintype.sum_sum_type] at h
      simp only [irrepIdxSumEquiv, Equiv.coe_fn_symm_mk, irrepDeg_degOne, irrepDeg_degTwo,
        one_mul] at h
      rw [← Finset.mul_sum] at h
      exact h
    ⟨⟨∑ t : Fin ((m - 1) / 2), k.1 (.degTwo t), by omega⟩,
      (⟨fun t ↦ k.1 (.degTwo t), rfl⟩,
        ⟨fun j ↦ k.1 (.degOne j), by dsimp only; omega⟩)⟩
  invFun y :=
    ⟨fun i ↦
      match i with
      | .degOne j => y.2.2.1 j
      | .degTwo t => y.2.1.1 t, by
      rw [← Equiv.sum_comp (irrepIdxSumEquiv m).symm, Fintype.sum_sum_type]
      simp only [irrepIdxSumEquiv, Equiv.coe_fn_symm_mk, irrepDeg_degOne, irrepDeg_degTwo,
        one_mul, ← Finset.mul_sum, y.2.1.2, y.2.2.2]
      have hlt := y.1.isLt
      omega⟩
  left_inv k := by
    ext i
    cases i with
    | degOne j => rfl
    | degTwo t => rfl
  right_inv y := by
    rcases y with ⟨⟨s, hs_lt⟩, ⟨b, hb⟩, ⟨a, ha⟩⟩
    dsimp only at hb
    subst hb
    rfl

/-- The number of isomorphism classes of complex `n`-degree representations of `DihedralGroup m`
(`m ≥ 3`) is `∑ s ∈ Finset.range (n / 2 + 1), C(s + ⌊(m - 3) / 2⌋, ⌊(m - 3) / 2⌋) *`
`C(n - 2 * s + 2 * |Z(D_m)| - 1, 2 * |Z(D_m)| - 1)`. -/
theorem card_repClass_dihedral {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    Nat.card (RepClass ℂ (DihedralGroup m) n) =
      ∑ s ∈ Finset.range (n / 2 + 1),
        Nat.choose (s + (m - 3) / 2) ((m - 3) / 2) *
          Nat.choose
            (n - 2 * s + 2 * Nat.card (Subgroup.center (DihedralGroup m)) - 1)
            (2 * Nat.card (Subgroup.center (DihedralGroup m)) - 1) := by
  have hm1 : 1 ≤ m := by omega
  have hfin : ∀ s : Fin (n / 2 + 1),
      Finite ({ b : Fin ((m - 1) / 2) → ℕ // ∑ t, b t = s.val } ×
        { a : Fin (if Even m then 4 else 2) → ℕ // ∑ j, a j = n - 2 * s.val }) := by
    intro s
    have := finite_tuples_sum_eq ((m - 1) / 2) s.val
    have := finite_tuples_sum_eq (if Even m then 4 else 2) (n - 2 * s.val)
    infer_instance
  rw [Nat.card_congr (repClassEquivMultiplicity hm1 n),
    Nat.card_congr (multiplicityEquivSigma m n), Nat.card_sigma]
  rw [Fin.sum_univ_eq_sum_range
    (fun s ↦ Nat.card ({ b : Fin ((m - 1) / 2) → ℕ // ∑ t, b t = s } ×
      { a : Fin (if Even m then 4 else 2) → ℕ // ∑ j, a j = n - 2 * s }))
    (n / 2 + 1)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Nat.card_prod]
  have hd : (m - 1) / 2 = (m - 3) / 2 + 1 := by omega
  have hc_eq : (if Even m then 4 else 2) = 2 * Nat.card (Subgroup.center (DihedralGroup m)) := by
    rw [card_center_dihedral hm]
    split_ifs <;> omega
  have hc_pos : 1 ≤ 2 * Nat.card (Subgroup.center (DihedralGroup m)) := by
    rw [← hc_eq]
    split_ifs <;> omega
  have hc : (if Even m then 4 else 2) =
      (2 * Nat.card (Subgroup.center (DihedralGroup m)) - 1) + 1 := by omega
  rw [card_tuples_sum_eq_of_eq hd, card_tuples_sum_eq_of_eq hc]
  have hsub : n - 2 * s + (2 * Nat.card (Subgroup.center (DihedralGroup m)) - 1) =
      n - 2 * s + 2 * Nat.card (Subgroup.center (DihedralGroup m)) - 1 := by omega
  rw [hsub]

/-- Count of isomorphism classes of complex `n`-degree representations of `DihedralGroup m`
(`m ≥ 3`), stated over `Finset.Icc 0 (n / 2)`. -/
theorem card_repClass_dihedral_Icc {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    Nat.card (RepClass ℂ (DihedralGroup m) n) =
      ∑ s ∈ Finset.Icc 0 (n / 2),
        Nat.choose (s + (m - 3) / 2) ((m - 3) / 2) *
          Nat.choose
            (n - 2 * s + 2 * Nat.card (Subgroup.center (DihedralGroup m)) - 1)
            (2 * Nat.card (Subgroup.center (DihedralGroup m)) - 1) := by
  rw [card_repClass_dihedral hm n, Nat.range_succ_eq_Icc_zero]

/-- Explicit odd-`m` specialization of `card_repClass_dihedral` (`|Z(D_m)| = 1`). -/
theorem card_repClass_dihedral_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (n : ℕ) :
    Nat.card (RepClass ℂ (DihedralGroup m) n) =
      ∑ s ∈ Finset.range (n / 2 + 1),
        Nat.choose (s + (m - 3) / 2) ((m - 3) / 2) * (n - 2 * s + 1) := by
  rw [card_repClass_dihedral hm n, card_center_dihedral_odd hm hodd]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h1 : n - 2 * s + 2 * 1 - 1 = n - 2 * s + 1 := by omega
  rw [h1]
  simp

/-- Explicit even-`m` specialization of `card_repClass_dihedral` (`|Z(D_m)| = 2`). -/
theorem card_repClass_dihedral_even {m : ℕ} (hm : 3 ≤ m) (heven : Even m) (n : ℕ) :
    Nat.card (RepClass ℂ (DihedralGroup m) n) =
      ∑ s ∈ Finset.range (n / 2 + 1),
        Nat.choose (s + (m - 3) / 2) ((m - 3) / 2) * Nat.choose (n - 2 * s + 3) 3 := by
  rw [card_repClass_dihedral hm n, card_center_dihedral_even hm heven]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h3 : n - 2 * s + 2 * 2 - 1 = n - 2 * s + 3 := by omega
  rw [h3]

/-- Concrete sanity check for `D_3` at degree `2`: there are `4` isomorphism classes of complex
degree-`2` representations (`2ρ₁`, `ρ₁ ⊕ ρ₂`, `2ρ₂`, and `ρ₃`). -/
theorem card_repClass_dihedral_three_two :
    Nat.card (RepClass ℂ (DihedralGroup 3) 2) = 4 := by
  rw [card_repClass_dihedral_odd (by omega) (by decide) 2]
  decide

/-- Concrete sanity check for `D_4` at degree `2`: there are `11` isomorphism classes of complex
degree-`2` representations (`10` sums of two degree-`1` irreps plus the unique degree-`2` irrep). -/
theorem card_repClass_dihedral_four_two :
    Nat.card (RepClass ℂ (DihedralGroup 4) 2) = 11 := by
  rw [card_repClass_dihedral_even (by omega) (by decide) 2]
  decide

end CountingDihedral

end Papers.arxiv_2103_01517
