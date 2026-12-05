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

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Papers.arxiv_2101_06576.BaseCase

import Mathlib.Tactic.Ring

/-!
# Differential Forms, Parameterized Poincaré Lemma, and Telescopers

This module formalizes differential forms over the ring `R = dfiniteSubalgebra k n U` of
`D`-finite elements (`main.tex:235-264`), the partial exterior derivatives `d_s` (`0 ≤ s ≤ n`),
Definitions 2–3 (`IsClosedForm`, `IsExactForm`, `IsDtClosed`, `IsDtExact`, `IsTelescoper`),
the main **Theorem `THM:ppl`** (`parameterized_poincare_theorem`, `main.tex:336-426`),
**Remark `rem:form`** (`main.tex:343-349`), the **Parameterized Poincaré Lemma `LM:ppl`**
(`parameterized_poincare_lemma`, `main.tex:268-271`), the **Reduction to Problem 1**
(`main.tex:476-486`), and **Example 1 (`EX:calabi-yau`, `main.tex:188-207`)**.

Corresponds to Section 1 (`main.tex:188-207`), Section 2 (`main.tex:235-264`), Section 3
(`main.tex:265-466`), and Section 4 (`main.tex:474-486`) of
`main.tex` (`arXiv:2101.06576`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06576

section DiffFormDef

variable (k : Type*) [Field k] [CharZero k] (n : ℕ)
variable (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
  [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]

/-- The exterior algebra `⋀(ℳ)` of differential forms over the ring `R` of `D`-finite elements,
where `ℳ = R^n` is the free `R`-module with basis `{dx₁, …, dxₙ}` (`main.tex:235-242`). -/
abbrev DiffForm :=
  ExteriorAlgebra (dfiniteSubalgebra k n U) (Fin n → dfiniteSubalgebra k n U)

/-- Standard basis `{dx₁, …, dxₙ}` of the free `R`-module `ℳ = R^n`. -/
def formBasisVec : Module.Basis (Fin n) (dfiniteSubalgebra k n U)
    (Fin n → dfiniteSubalgebra k n U) :=
  Pi.basisFun (dfiniteSubalgebra k n U) (Fin n)

/-- Basis 1-form `dx_i` in `DiffForm k n U`. -/
def dx (i : Fin n) : DiffForm k n U :=
  ExteriorAlgebra.ι (dfiniteSubalgebra k n U) (formBasisVec k n U i)

/-- Standard monomial basis `{dx_{i_1} ∧ ⋯ ∧ dx_{i_p}}` of `DiffForm k n U` indexed by
`Finset (Fin n)`. -/
def formBasis : Module.Basis (Finset (Fin n)) (dfiniteSubalgebra k n U) (DiffForm k n U) :=
  (formBasisVec k n U).ExteriorAlgebra

/-- Coefficient of the basis monomial `formBasis s` in `ω ∈ DiffForm k n U`. -/
def formCoeff (ω : DiffForm k n U) (s : Finset (Fin n)) : dfiniteSubalgebra k n U :=
  (formBasis k n U).repr ω s

theorem form_eq_sum_formCoeff (ω : DiffForm k n U) :
    ω = ∑ s : Finset (Fin n), formCoeff k n U ω s • formBasis k n U s := by
  exact ((formBasis k n U).sum_repr ω).symm

@[ext]
theorem diffForm_ext {ω₁ ω₂ : DiffForm k n U}
    (h : ∀ s : Finset (Fin n), formCoeff k n U ω₁ s = formCoeff k n U ω₂ s) : ω₁ = ω₂ := by
  rw [form_eq_sum_formCoeff k n U ω₁, form_eq_sum_formCoeff k n U ω₂]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [h s]

@[simp]
theorem formCoeff_zero (s : Finset (Fin n)) : formCoeff k n U 0 s = 0 := by
  simp [formCoeff]

@[simp]
theorem formCoeff_add (ω₁ ω₂ : DiffForm k n U) (s : Finset (Fin n)) :
    formCoeff k n U (ω₁ + ω₂) s = formCoeff k n U ω₁ s + formCoeff k n U ω₂ s := by
  simp [formCoeff]

@[simp]
theorem formCoeff_sub (ω₁ ω₂ : DiffForm k n U) (s : Finset (Fin n)) :
    formCoeff k n U (ω₁ - ω₂) s = formCoeff k n U ω₁ s - formCoeff k n U ω₂ s := by
  simp [formCoeff]

@[simp]
theorem formCoeff_neg (ω : DiffForm k n U) (s : Finset (Fin n)) :
    formCoeff k n U (-ω) s = -formCoeff k n U ω s := by
  simp [formCoeff]

@[simp]
theorem formCoeff_smul (r : dfiniteSubalgebra k n U) (ω : DiffForm k n U) (s : Finset (Fin n)) :
    formCoeff k n U (r • ω) s = r * formCoeff k n U ω s := by
  simp [formCoeff]

theorem formCoeff_zsmul (m : ℤ) (ω : DiffForm k n U) (s : Finset (Fin n)) :
    formCoeff k n U (m • ω) s = m • formCoeff k n U ω s := by
  change ((formBasis k n U).repr (m • ω)) s = m • ((formBasis k n U).repr ω) s
  rw [map_zsmul]
  rfl

@[simp]
theorem formCoeff_formBasis (s t : Finset (Fin n)) :
    formCoeff k n U (formBasis k n U s) t = if s = t then 1 else 0 := by
  simp [formCoeff, Finsupp.single_apply]

theorem formCoeff_sum {ι : Type*} (S : Finset ι) (f : ι → DiffForm k n U) (s : Finset (Fin n)) :
    formCoeff k n U (∑ i ∈ S, f i) s = ∑ i ∈ S, formCoeff k n U (f i) s := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, formCoeff_add, ih, Finset.sum_insert ha]

/-- The `R`-submodule of homogeneous `p`-forms `⋀^p(ℳ)` for `p : ℤ` (vanishing for `p < 0`). -/
def pFormSubmodule (p : ℤ) : Submodule (dfiniteSubalgebra k n U) (DiffForm k n U) :=
  if 0 ≤ p then ⋀[dfiniteSubalgebra k n U]^p.toNat (Fin n → dfiniteSubalgebra k n U) else ⊥

theorem formBasis_mem_exteriorPower (s : Finset (Fin n)) :
    formBasis k n U s ∈ ⋀[dfiniteSubalgebra k n U]^s.card (Fin n → dfiniteSubalgebra k n U) := by
  unfold formBasis
  have h := ExteriorAlgebra.basis_eq_coe_basis (b := formBasisVec k n U)
    (⟨s, rfl⟩ : Set.powersetCard (Fin n) s.card)
  rw [h]
  exact ((formBasisVec k n U).exteriorPower s.card ⟨s, rfl⟩).prop

theorem formBasis_mem_pForm (s : Finset (Fin n)) :
    formBasis k n U s ∈ pFormSubmodule k n U (s.card : ℤ) := by
  unfold pFormSubmodule
  simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
  exact formBasis_mem_exteriorPower k n U s

/-- A differential form `ω` lies in `pFormSubmodule p` iff every nonzero basis coefficient
occurs at a monomial of cardinality `p`. -/
theorem mem_pFormSubmodule_iff (p : ℤ) (ω : DiffForm k n U) :
    ω ∈ pFormSubmodule k n U p ↔
      ∀ s : Finset (Fin n), formCoeff k n U ω s ≠ 0 → (s.card : ℤ) = p := by
  unfold pFormSubmodule
  by_cases hp : 0 ≤ p
  · simp only [hp, ↓reduceIte]
    constructor
    · intro hω s hs
      let bP := (formBasisVec k n U).exteriorPower p.toNat
      have hω_span : ω ∈ Submodule.span (dfiniteSubalgebra k n U)
          (Set.range fun t : Set.powersetCard (Fin n) p.toNat ↦ formBasis k n U t.val) := by
        have h1 := congrArg Subtype.val (bP.sum_repr ⟨ω, hω⟩)
        rw [Submodule.coe_sum] at h1
        dsimp only at h1
        rw [← h1]
        refine Submodule.sum_mem _ fun t _ ↦ ?_
        change bP.repr ⟨ω, hω⟩ t • (bP t : DiffForm k n U) ∈ _
        have ht : (bP t : DiffForm k n U) = formBasis k n U t.val :=
          (ExteriorAlgebra.basis_eq_coe_basis (b := formBasisVec k n U) t).symm
        rw [ht]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hω_span hs
      · rintro _ ⟨t, rfl⟩ hts
        rw [formCoeff_formBasis] at hts
        by_cases heq : t.val = s
        · rw [← heq]
          have hc : t.val.card = p.toNat := t.prop
          omega
        · simp [heq] at hts
      · intro h0; rw [formCoeff_zero] at h0; exact (h0 rfl).elim
      · intro x y _ _ ihx ihy hxy
        rw [formCoeff_add] at hxy
        by_cases hx : formCoeff k n U x s = 0
        · rw [hx, zero_add] at hxy; exact ihy hxy
        · exact ihx hx
      · intro r x _ ihx hrx
        rw [formCoeff_smul] at hrx
        exact ihx (right_ne_zero_of_mul hrx)
    · intro hcoeff
      rw [form_eq_sum_formCoeff k n U ω]
      refine Submodule.sum_mem _ fun s _ ↦ ?_
      by_cases hs : formCoeff k n U ω s = 0
      · rw [hs, zero_smul]; exact Submodule.zero_mem _
      · have hcard : s.card = p.toNat := by
          have := hcoeff s hs; omega
        rw [← hcard]
        exact Submodule.smul_mem _ _ (formBasis_mem_exteriorPower k n U s)
  · simp only [hp, ↓reduceIte, Submodule.mem_bot]
    constructor
    · rintro rfl s hs; simp at hs
    · intro h
      apply diffForm_ext k n U
      intro s
      rw [formCoeff_zero]
      by_contra hs
      have := h s hs
      omega

theorem formBasis_singleton (j : Fin n) : formBasis k n U {j} = dx k n U j := by
  unfold formBasis dx
  have h1 := ExteriorAlgebra.basis_apply_ofCard (b := formBasisVec k n U) (s := {j})
    (n := 1) (Finset.card_singleton j)
  rw [h1]
  change ExteriorAlgebra.ιMulti (dfiniteSubalgebra k n U) 1 _ = _
  rw [ExteriorAlgebra.ιMulti_apply]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  have h0 : (Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofCard (Finset.card_singleton j)) 0) = j :=
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem {j} (Finset.card_singleton j) 0)
  simp only [Function.comp_apply, h0]

theorem formBasis_empty : formBasis k n U ∅ = 1 := by
  unfold formBasis
  have h0 := ExteriorAlgebra.basis_apply_ofCard (b := formBasisVec k n U) (s := ∅)
    (n := 0) Finset.card_empty
  rw [h0]
  change ExteriorAlgebra.ιMulti (dfiniteSubalgebra k n U) 0 _ = 1
  rw [ExteriorAlgebra.ιMulti_apply]
  simp

theorem dx_mul_dx_self (j : Fin n) : dx k n U j * dx k n U j = 0 :=
  ExteriorAlgebra.ι_sq_zero _

theorem dx_mul_dx_anticomm (i j : Fin n) :
    dx k n U i * dx k n U j = -(dx k n U j * dx k n U i) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

theorem dx_mul_formBasis_anticomm (j : Fin n) (s : Finset (Fin n)) :
    dx k n U j * formBasis k n U s = (-1 : ℤ) ^ s.card • (formBasis k n U s * dx k n U j) := by
  unfold formBasis dx
  rw [ExteriorAlgebra.basis_apply_ofCard (s_card := rfl)]
  change ExteriorAlgebra.ι (dfiniteSubalgebra k n U) (formBasisVec k n U j) *
      ExteriorAlgebra.ιMulti (dfiniteSubalgebra k n U) s.card
        ((formBasisVec k n U) ∘
          Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard (rfl : s.card = s.card))) =
    (-1 : ℤ) ^ s.card •
      (ExteriorAlgebra.ιMulti (dfiniteSubalgebra k n U) s.card
        ((formBasisVec k n U) ∘
          Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard (rfl : s.card = s.card))) *
        ExteriorAlgebra.ι (dfiniteSubalgebra k n U) (formBasisVec k n U j))
  rw [ExteriorAlgebra.ι_mul_ιMulti_anticomm]
  simp only [Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

theorem dx_mul_of_mem_pForm {p : ℕ} (j : Fin n) {ω : DiffForm k n U}
    (hω : ω ∈ pFormSubmodule k n U (p : ℤ)) :
    dx k n U j * ω = (-1 : ℤ) ^ p • (ω * dx k n U j) := by
  have hcoeff := (mem_pFormSubmodule_iff k n U (p : ℤ) ω).mp hω
  rw [form_eq_sum_formCoeff k n U ω, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : formCoeff k n U ω s = 0
  · simp [hs]
  · have hcard : s.card = p := Int.ofNat.inj (hcoeff s hs)
    rw [mul_smul_comm, smul_mul_assoc, dx_mul_formBasis_anticomm, hcard, smul_comm]

theorem formBasis_mul_dx_of_mem {j : Fin n} {s : Finset (Fin n)} (hj : j ∈ s) :
    formBasis k n U s * dx k n U j = 0 := by
  rw [← formBasis_singleton]
  have hnd : ¬ Disjoint s ({j} : Finset (Fin n)) := by
    rw [Finset.disjoint_singleton_right]; exact not_not.mpr hj
  exact ExteriorAlgebra.basis_mul_of_not_disjoint (b := formBasisVec k n U)
    (⟨s, rfl⟩ : Set.powersetCard (Fin n) s.card)
    (⟨{j}, Finset.card_singleton j⟩ : Set.powersetCard (Fin n) 1) hnd

theorem dx_mul_formBasis_of_mem {j : Fin n} {s : Finset (Fin n)} (hj : j ∈ s) :
    dx k n U j * formBasis k n U s = 0 := by
  rw [dx_mul_formBasis_anticomm, formBasis_mul_dx_of_mem k n U hj, smul_zero]

theorem dx_mul_mul_dx (j : Fin n) (ω : DiffForm k n U) :
    dx k n U j * (ω * dx k n U j) = 0 := by
  rw [form_eq_sum_formCoeff k n U ω, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, dx_mul_formBasis_anticomm, smul_mul_assoc,
    mul_assoc, dx_mul_dx_self, mul_zero, smul_zero, smul_zero]

theorem formBasis_mul_dx_of_notMem {j : Fin n} {s : Finset (Fin n)} (hj : j ∉ s) :
    ∃ ε : ℤˣ, formBasis k n U s * dx k n U j = (ε : ℤ) • formBasis k n U (insert j s) := by
  rw [← formBasis_singleton]
  let s' : Set.powersetCard (Fin n) s.card := ⟨s, rfl⟩
  let t' : Set.powersetCard (Fin n) 1 := ⟨{j}, Finset.card_singleton j⟩
  have hd : Disjoint s'.val t'.val := Finset.disjoint_singleton_right.mpr hj
  have hmul := ExteriorAlgebra.basis_mul_of_disjoint (b := formBasisVec k n U) s' t' hd
  refine ⟨(Set.powersetCard.permOfDisjoint hd).sign, ?_⟩
  have hval : (Set.powersetCard.disjUnion hd).val = insert j s := by
    ext x; simp [Set.powersetCard.disjUnion, s', t']
  unfold formBasis
  rw [hmul, hval]
  rfl

theorem mul_dx_mem_pForm {p : ℤ} {ω : DiffForm k n U} (j : Fin n)
    (hω : ω ∈ pFormSubmodule k n U p) :
    ω * dx k n U j ∈ pFormSubmodule k n U (p + 1) := by
  rw [mem_pFormSubmodule_iff] at hω ⊢
  intro t ht
  rw [form_eq_sum_formCoeff k n U ω, Finset.sum_mul, formCoeff_sum] at ht
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  rw [smul_mul_assoc, formCoeff_smul] at hs
  have hcs : formCoeff k n U ω s ≠ 0 := left_ne_zero_of_mul hs
  by_cases hjs : j ∈ s
  · rw [formBasis_mul_dx_of_mem k n U hjs, formCoeff_zero, mul_zero] at hs
    exact (hs rfl).elim
  · obtain ⟨ε, hε⟩ := formBasis_mul_dx_of_notMem k n U hjs
    rw [hε, formCoeff_zsmul, formCoeff_formBasis] at hs
    by_cases heq : insert j s = t
    · rw [← heq, Finset.card_insert_of_notMem hjs, Nat.cast_add, Nat.cast_one, hω s hcs]
    · simp [heq] at hs

theorem dx_mul_mem_pForm {p : ℤ} {ω : DiffForm k n U} (j : Fin n)
    (hω : ω ∈ pFormSubmodule k n U p) :
    dx k n U j * ω ∈ pFormSubmodule k n U (p + 1) := by
  by_cases hp : 0 ≤ p
  · lift p to ℕ using hp
    rw [dx_mul_of_mem_pForm k n U j hω]
    exact (pFormSubmodule k n U ((p : ℤ) + 1)).smul_mem _ (mul_dx_mem_pForm k n U j hω)
  · have hω0 : ω = 0 := by
      unfold pFormSubmodule at hω
      simp only [hp, ↓reduceIte, Submodule.mem_bot] at hω
      exact hω
    rw [hω0, mul_zero]
    exact (pFormSubmodule k n U (p + 1)).zero_mem

/-- Coefficientwise left `𝔇`-module action on differential forms (`main.tex:236-242`). -/
def formOpApply (P : DiffOpRing k n) (ω : DiffForm k n U) : DiffForm k n U :=
  ∑ s : Finset (Fin n), dfiniteOpApply k n U P (formCoeff k n U ω s) • formBasis k n U s

@[simp]
theorem formCoeff_formOpApply (P : DiffOpRing k n) (ω : DiffForm k n U) (s : Finset (Fin n)) :
    formCoeff k n U (formOpApply k n U P ω) s = dfiniteOpApply k n U P (formCoeff k n U ω s) := by
  unfold formOpApply
  rw [formCoeff_sum]
  have hterm : ∀ t ∈ (Finset.univ : Finset (Finset (Fin n))),
      formCoeff k n U (dfiniteOpApply k n U P (formCoeff k n U ω t) • formBasis k n U t) s =
        if t = s then dfiniteOpApply k n U P (formCoeff k n U ω s) else 0 := by
    intro t _
    rw [formCoeff_smul, formCoeff_formBasis]
    split_ifs with h
    · subst h; rw [mul_one]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm]
  simp

theorem formOpApply_zero_left (ω : DiffForm k n U) : formOpApply k n U 0 ω = 0 := by
  apply diffForm_ext k n U; intro s; apply Subtype.ext; simp

theorem formOpApply_one (ω : DiffForm k n U) : formOpApply k n U 1 ω = ω := by
  apply diffForm_ext k n U; intro s; apply Subtype.ext; simp

theorem formOpApply_zero_right (P : DiffOpRing k n) : formOpApply k n U P 0 = 0 := by
  apply diffForm_ext k n U; intro s; apply Subtype.ext; simp [opApply_zero_right]

theorem formOpApply_add_left (P Q : DiffOpRing k n) (ω : DiffForm k n U) :
    formOpApply k n U (P + Q) ω = formOpApply k n U P ω + formOpApply k n U Q ω := by
  apply diffForm_ext k n U; intro s; apply Subtype.ext; simp [opApply_add_left]

theorem formOpApply_sub_left (P Q : DiffOpRing k n) (ω : DiffForm k n U) :
    formOpApply k n U (P - Q) ω = formOpApply k n U P ω - formOpApply k n U Q ω := by
  apply diffForm_ext k n U; intro s; apply Subtype.ext; simp [opApply_sub_left]

theorem formOpApply_add_right (P : DiffOpRing k n) (ω₁ ω₂ : DiffForm k n U) :
    formOpApply k n U P (ω₁ + ω₂) = formOpApply k n U P ω₁ + formOpApply k n U P ω₂ := by
  apply diffForm_ext k n U; intro s; apply Subtype.ext; simp [opApply_add_right]

theorem formOpApply_sub_right (P : DiffOpRing k n) (ω₁ ω₂ : DiffForm k n U) :
    formOpApply k n U P (ω₁ - ω₂) = formOpApply k n U P ω₁ - formOpApply k n U P ω₂ := by
  apply diffForm_ext k n U; intro s; apply Subtype.ext; simp [opApply_sub_right]

theorem formOpApply_neg_right (P : DiffOpRing k n) (ω : DiffForm k n U) :
    formOpApply k n U P (-ω) = -formOpApply k n U P ω := by
  apply diffForm_ext k n U; intro s; apply Subtype.ext; simp [opApply_neg_right]

theorem formOpApply_mul (P Q : DiffOpRing k n) (ω : DiffForm k n U) :
    formOpApply k n U (P * Q) ω = formOpApply k n U P (formOpApply k n U Q ω) := by
  apply diffForm_ext k n U; intro s; apply Subtype.ext; simp [opApply_mul]

theorem formOpApply_smul_left (c : k) (P : DiffOpRing k n) (ω : DiffForm k n U) :
    formOpApply k n U (c • P) ω =
      (algebraMap k (dfiniteSubalgebra k n U) c) • formOpApply k n U P ω := by
  apply diffForm_ext k n U
  intro s
  apply Subtype.ext
  rw [formCoeff_formOpApply, formCoeff_smul, formCoeff_formOpApply, dfiniteOpApply_val,
    Subalgebra.coe_mul, dfiniteOpApply_val, opApply_smul_left]
  rfl

theorem formOpApply_smul_right (c : k) (P : DiffOpRing k n) (ω : DiffForm k n U) :
    formOpApply k n U P ((algebraMap k (dfiniteSubalgebra k n U) c) • ω) =
      (algebraMap k (dfiniteSubalgebra k n U) c) • formOpApply k n U P ω := by
  have h1 : (algebraMap k (dfiniteSubalgebra k n U) c) • ω =
      formOpApply k n U (c • (1 : DiffOpRing k n)) ω := by
    rw [formOpApply_smul_left, formOpApply_one]
  conv_lhs => rw [h1]
  rw [← formOpApply_mul, mul_smul_comm, mul_one, formOpApply_smul_left]

theorem formOpApply_zsmul_right (m : ℤ) (P : DiffOpRing k n) (ω : DiffForm k n U) :
    formOpApply k n U P (m • ω) = m • formOpApply k n U P ω := by
  have h1 : m • ω = (algebraMap k (dfiniteSubalgebra k n U) (m : k)) • ω := by
    rw [map_intCast, Int.cast_smul_eq_zsmul]
  have h2 : m • formOpApply k n U P ω =
      (algebraMap k (dfiniteSubalgebra k n U) (m : k)) • formOpApply k n U P ω := by
    rw [map_intCast, Int.cast_smul_eq_zsmul]
  rw [h1, h2, formOpApply_smul_right]

theorem formOpApply_sum_left {ι : Type*} (S : Finset ι) (P : ι → DiffOpRing k n)
    (ω : DiffForm k n U) :
    formOpApply k n U (∑ i ∈ S, P i) ω = ∑ i ∈ S, formOpApply k n U (P i) ω := by
  classical
  induction S using Finset.induction with
  | empty => simp [formOpApply_zero_left]
  | insert a S ha ih => rw [Finset.sum_insert ha, formOpApply_add_left, ih, Finset.sum_insert ha]

theorem formOpApply_sum_right {ι : Type*} (S : Finset ι) (P : DiffOpRing k n)
    (ω : ι → DiffForm k n U) :
    formOpApply k n U P (∑ i ∈ S, ω i) = ∑ i ∈ S, formOpApply k n U P (ω i) := by
  classical
  induction S using Finset.induction with
  | empty => simp [formOpApply_zero_right]
  | insert a S ha ih => rw [Finset.sum_insert ha, formOpApply_add_right, ih, Finset.sum_insert ha]

theorem formOpApply_mem_pForm {p : ℤ} (P : DiffOpRing k n) {ω : DiffForm k n U}
    (hω : ω ∈ pFormSubmodule k n U p) :
    formOpApply k n U P ω ∈ pFormSubmodule k n U p := by
  rw [mem_pFormSubmodule_iff] at hω ⊢
  intro s hs
  rw [formCoeff_formOpApply] at hs
  refine hω s fun h0 ↦ hs ?_
  apply Subtype.ext
  simp [h0, opApply_zero_right]

theorem formOpApply_smul_formBasis (P : DiffOpRing k n) (f : dfiniteSubalgebra k n U)
    (s : Finset (Fin n)) :
    formOpApply k n U P (f • formBasis k n U s) =
      dfiniteOpApply k n U P f • formBasis k n U s := by
  apply diffForm_ext k n U
  intro t
  rw [formCoeff_formOpApply, formCoeff_smul, formCoeff_smul, formCoeff_formBasis]
  split_ifs with h
  · rw [mul_one, mul_one]
  · rw [mul_zero, mul_zero]
    apply Subtype.ext
    simp [opApply_zero_right]

theorem formOpApply_mul_dx (P : DiffOpRing k n) (ω : DiffForm k n U) (j : Fin n) :
    formOpApply k n U P (ω * dx k n U j) = formOpApply k n U P ω * dx k n U j := by
  conv_lhs => rw [form_eq_sum_formCoeff k n U ω, Finset.sum_mul, formOpApply_sum_right]
  conv_rhs => rw [form_eq_sum_formCoeff k n U ω, formOpApply_sum_right, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_mul_assoc, formOpApply_smul_formBasis, smul_mul_assoc]
  by_cases hjs : j ∈ s
  · rw [formBasis_mul_dx_of_mem k n U hjs, smul_zero, formOpApply_zero_right, smul_zero]
  · obtain ⟨ε, hε⟩ := formBasis_mul_dx_of_notMem k n U hjs
    rw [hε, ← smul_comm, formOpApply_zsmul_right, formOpApply_smul_formBasis, smul_comm]

theorem formOpApply_dx_mul (P : DiffOpRing k n) (j : Fin n) (ω : DiffForm k n U) :
    formOpApply k n U P (dx k n U j * ω) = dx k n U j * formOpApply k n U P ω := by
  conv_lhs => rw [form_eq_sum_formCoeff k n U ω, Finset.mul_sum, formOpApply_sum_right]
  conv_rhs => rw [form_eq_sum_formCoeff k n U ω, formOpApply_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_smul_comm, dx_mul_formBasis_anticomm, ← smul_comm, formOpApply_zsmul_right,
    ← smul_mul_assoc, formOpApply_mul_dx, formOpApply_smul_formBasis, smul_mul_assoc,
    mul_smul_comm, dx_mul_formBasis_anticomm, smul_comm]

private lemma formOpApply_opDX_smul_mul_smul (j : Fin n) (a b : dfiniteSubalgebra k n U)
    (s t : Finset (Fin n)) :
    formOpApply k n U (opDX k n j) ((a • formBasis k n U s) * (b • formBasis k n U t)) =
      formOpApply k n U (opDX k n j) (a • formBasis k n U s) * (b • formBasis k n U t) +
        (a • formBasis k n U s) * formOpApply k n U (opDX k n j) (b • formBasis k n U t) := by
  rw [formOpApply_smul_formBasis, formOpApply_smul_formBasis, smul_mul_smul_comm,
    smul_mul_smul_comm, smul_mul_smul_comm]
  have hleib : dfiniteOpApply k n U (opDX k n j) (a * b) =
      dfiniteOpApply k n U (opDX k n j) a * b + a * dfiniteOpApply k n U (opDX k n j) b := by
    apply Subtype.ext
    simp only [dfiniteOpApply_val, opDX_eq, opApply_opD, Subalgebra.coe_mul, Subalgebra.coe_add,
      Derivation.leibniz, smul_eq_mul]
    ring
  by_cases hd : Disjoint s t
  · let s' : Set.powersetCard (Fin n) s.card := ⟨s, rfl⟩
    let t' : Set.powersetCard (Fin n) t.card := ⟨t, rfl⟩
    have hd' : Disjoint s'.val t'.val := hd
    have hm : formBasis k n U s * formBasis k n U t =
        ((Set.powersetCard.permOfDisjoint hd').sign : ℤ) • formBasis k n U (s ∪ t) := by
      have h1 := ExteriorAlgebra.basis_mul_of_disjoint (b := formBasisVec k n U) s' t' hd'
      have hv : (Set.powersetCard.disjUnion hd').val = s ∪ t := by
        ext x; simp [Set.powersetCard.disjUnion, s', t']
      unfold formBasis
      rw [h1, hv]
      rfl
    rw [hm, smul_comm (a * b), formOpApply_zsmul_right, formOpApply_smul_formBasis, hleib,
      add_smul, smul_add, smul_comm _ (dfiniteOpApply k n U (opDX k n j) a * b),
      smul_comm _ (a * dfiniteOpApply k n U (opDX k n j) b)]
  · have hm : formBasis k n U s * formBasis k n U t = 0 :=
      ExteriorAlgebra.basis_mul_of_not_disjoint (b := formBasisVec k n U)
        (⟨s, rfl⟩ : Set.powersetCard (Fin n) s.card)
        (⟨t, rfl⟩ : Set.powersetCard (Fin n) t.card) hd
    rw [hm, smul_zero, smul_zero, smul_zero, formOpApply_zero_right, add_zero]

/-- Partial derivation `∂_{x_j}` acts as a derivation on products of differential forms. -/
theorem formOpApply_opDX_mul (j : Fin n) (ω₁ ω₂ : DiffForm k n U) :
    formOpApply k n U (opDX k n j) (ω₁ * ω₂) =
      formOpApply k n U (opDX k n j) ω₁ * ω₂ + ω₁ * formOpApply k n U (opDX k n j) ω₂ := by
  conv_lhs => rw [form_eq_sum_formCoeff k n U ω₁, form_eq_sum_formCoeff k n U ω₂]
  conv_rhs => rw [form_eq_sum_formCoeff k n U ω₁, form_eq_sum_formCoeff k n U ω₂]
  rw [Finset.sum_mul, formOpApply_sum_right, formOpApply_sum_right, formOpApply_sum_right,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum, formOpApply_sum_right, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦
    formOpApply_opDX_smul_mul_smul k n U j (formCoeff k n U ω₁ s) (formCoeff k n U ω₂ t) s t

theorem formBasis_apply_ofCard {m : ℕ} {s : Finset (Fin n)} (hs : s.card = m) :
    formBasis k n U s =
      (List.ofFn fun i : Fin m ↦
        dx k n U (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard hs) i)).prod := by
  unfold formBasis dx
  rw [ExteriorAlgebra.basis_apply_ofCard (s_card := hs)]
  change ExteriorAlgebra.ιMulti (dfiniteSubalgebra k n U) m _ = _
  rw [ExteriorAlgebra.ιMulti_apply]
  rfl

end DiffFormDef

section ExteriorDerivative

variable (k : Type*) [Field k] [CharZero k] (n : ℕ)
variable (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
  [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]

/-- Partial exterior derivative `d_s(ω) = ∑_{j < s} dx_j ∧ ∂_{x_j}(ω)` for `0 ≤ s ≤ n`
(`main.tex:325-333`). -/
def partialExtDeriv (s : ℕ) (ω : DiffForm k n U) : DiffForm k n U :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < s),
    dx k n U j * formOpApply k n U (opDX k n j) ω

theorem partialExtDeriv_eq (s : ℕ) (ω : DiffForm k n U) :
    partialExtDeriv k n U s ω =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < s),
        dx k n U j * formOpApply k n U (opDX k n j) ω := by rfl

/-- The exterior derivative `d = d_n` on `DiffForm k n U` (`main.tex:243-251`). -/
def extDeriv (ω : DiffForm k n U) : DiffForm k n U :=
  partialExtDeriv k n U n ω

theorem extDeriv_eq (ω : DiffForm k n U) :
    extDeriv k n U ω = partialExtDeriv k n U n ω := by rfl

@[simp]
theorem partialExtDeriv_zero (ω : DiffForm k n U) : partialExtDeriv k n U 0 ω = 0 := by
  unfold partialExtDeriv
  have h : Finset.univ.filter (fun j : Fin n ↦ j.val < 0) = ∅ := by ext j; simp
  rw [h, Finset.sum_empty]

theorem partialExtDeriv_zero_arg (s : ℕ) : partialExtDeriv k n U s 0 = 0 := by
  unfold partialExtDeriv
  refine Finset.sum_eq_zero fun j _ ↦ by rw [formOpApply_zero_right, mul_zero]

theorem partialExtDeriv_add (s : ℕ) (ω₁ ω₂ : DiffForm k n U) :
    partialExtDeriv k n U s (ω₁ + ω₂) =
      partialExtDeriv k n U s ω₁ + partialExtDeriv k n U s ω₂ := by
  unfold partialExtDeriv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [formOpApply_add_right, mul_add]

theorem partialExtDeriv_sub (s : ℕ) (ω₁ ω₂ : DiffForm k n U) :
    partialExtDeriv k n U s (ω₁ - ω₂) =
      partialExtDeriv k n U s ω₁ - partialExtDeriv k n U s ω₂ := by
  unfold partialExtDeriv
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [formOpApply_sub_right, mul_sub]

theorem partialExtDeriv_smul (s : ℕ) (c : k) (ω : DiffForm k n U) :
    partialExtDeriv k n U s ((algebraMap k (dfiniteSubalgebra k n U) c) • ω) =
      (algebraMap k (dfiniteSubalgebra k n U) c) • partialExtDeriv k n U s ω := by
  unfold partialExtDeriv
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [formOpApply_smul_right, mul_smul_comm]

theorem partialExtDeriv_zsmul (s : ℕ) (m : ℤ) (ω : DiffForm k n U) :
    partialExtDeriv k n U s (m • ω) = m • partialExtDeriv k n U s ω := by
  unfold partialExtDeriv
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [formOpApply_zsmul_right, mul_smul_comm]

/-- Recursion identity `d_{s+1}(ω) = d_s(ω) + dx_s ∧ ∂_{x_s}(ω)` (`main.tex:335`). -/
theorem partialExtDeriv_succ {s : ℕ} (hs : s < n) (ω : DiffForm k n U) :
    partialExtDeriv k n U (s + 1) ω =
      partialExtDeriv k n U s ω + dx k n U ⟨s, hs⟩ * formOpApply k n U (opDX k n ⟨s, hs⟩) ω := by
  unfold partialExtDeriv
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.val < s + 1) =
      insert ⟨s, hs⟩ (Finset.univ.filter (fun j : Fin n ↦ j.val < s)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hni : (⟨s, hs⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n ↦ j.val < s) := by simp
  rw [hfilt, Finset.sum_insert hni, add_comm]

/-- Wedge identity `d_{s+1}(u ∧ dx_s) = d_s(u) ∧ dx_s` (`main.tex:335`). -/
theorem partialExtDeriv_mul_dx {s : ℕ} (hs : s < n) (u : DiffForm k n U) :
    partialExtDeriv k n U (s + 1) (u * dx k n U ⟨s, hs⟩) =
      partialExtDeriv k n U s u * dx k n U ⟨s, hs⟩ := by
  rw [partialExtDeriv_succ k n U hs, formOpApply_mul_dx, dx_mul_mul_dx, add_zero]
  unfold partialExtDeriv
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [formOpApply_mul_dx, mul_assoc]

/-- **Graded Leibniz Rule** for `d_s` (exact sign `(-1)^p`, repairing the `(-1)^{i-1}` typo at
`main.tex:249`). -/
theorem partialExtDeriv_mul {p : ℕ} (s : ℕ) {ω₁ : DiffForm k n U}
    (hω₁ : ω₁ ∈ pFormSubmodule k n U (p : ℤ)) (ω₂ : DiffForm k n U) :
    partialExtDeriv k n U s (ω₁ * ω₂) =
      partialExtDeriv k n U s ω₁ * ω₂ + (-1 : ℤ) ^ p • (ω₁ * partialExtDeriv k n U s ω₂) := by
  unfold partialExtDeriv
  rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [formOpApply_opDX_mul, mul_add, ← mul_assoc, ← mul_assoc,
    dx_mul_of_mem_pForm k n U j hω₁, smul_mul_assoc, mul_assoc, mul_assoc]

/-- Nilpotency `d_s(d_s(ω)) = 0` (`d^2 = 0`). -/
theorem partialExtDeriv_comp_self (s : ℕ) (ω : DiffForm k n U) :
    partialExtDeriv k n U s (partialExtDeriv k n U s ω) = 0 := by
  let S := Finset.univ.filter (fun j : Fin n ↦ j.val < s)
  unfold partialExtDeriv
  have hexp : ∑ i ∈ S, dx k n U i * formOpApply k n U (opDX k n i)
      (∑ j ∈ S, dx k n U j * formOpApply k n U (opDX k n j) ω) =
      ∑ i ∈ S, ∑ j ∈ S, (dx k n U i * dx k n U j) *
        formOpApply k n U (opDX k n i * opDX k n j) ω := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [formOpApply_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [formOpApply_dx_mul, ← mul_assoc, formOpApply_mul]
  change ∑ i ∈ S, dx k n U i * formOpApply k n U (opDX k n i) _ = 0
  rw [hexp]
  have hanti : ∑ i ∈ S, ∑ j ∈ S, (dx k n U i * dx k n U j) *
        formOpApply k n U (opDX k n i * opDX k n j) ω =
      -(∑ i ∈ S, ∑ j ∈ S, (dx k n U i * dx k n U j) *
        formOpApply k n U (opDX k n i * opDX k n j) ω) := by
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_rhs => rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcomm : opDX k n j * opDX k n i = opDX k n i * opDX k n j := by
      rw [opDX_eq, opDX_eq, opD_comm]
    rw [dx_mul_dx_anticomm k n U j i, neg_mul, hcomm]
  have h2 : (2 : ℤ) • (∑ i ∈ S, ∑ j ∈ S, (dx k n U i * dx k n U j) *
      formOpApply k n U (opDX k n i * opDX k n j) ω) = 0 := by
    rw [two_zsmul]
    exact add_eq_zero_iff_eq_neg.mpr hanti
  apply diffForm_ext k n U
  intro t
  have hc := congrArg (fun η ↦ (formCoeff k n U η t).val) h2
  rw [formCoeff_zsmul, formCoeff_zero] at hc
  change (2 : ℤ) • (formCoeff k n U _ t).val = 0 at hc
  rw [zsmul_eq_mul, Int.cast_ofNat] at hc
  have h2ne : (2 : U) ≠ 0 := by
    intro h0
    have hk : ((2 : ℕ) : k) = 0 :=
      (algebraMap k U).injective (by rw [map_natCast, map_zero]; exact h0)
    exact (by norm_num : (2 : ℕ) ≠ 0) (Nat.cast_eq_zero.mp hk)
  apply Subtype.ext
  rw [formCoeff_zero, ZeroMemClass.coe_zero]
  exact (mul_eq_zero.mp hc).resolve_left h2ne

theorem extDeriv_comp_self (ω : DiffForm k n U) :
    extDeriv k n U (extDeriv k n U ω) = 0 :=
  partialExtDeriv_comp_self k n U n ω

theorem partialExtDeriv_mem_pForm {p : ℤ} (s : ℕ) {ω : DiffForm k n U}
    (hω : ω ∈ pFormSubmodule k n U p) :
    partialExtDeriv k n U s ω ∈ pFormSubmodule k n U (p + 1) := by
  unfold partialExtDeriv
  refine (pFormSubmodule k n U (p + 1)).sum_mem fun j _ ↦ ?_
  exact dx_mul_mem_pForm k n U j (formOpApply_mem_pForm k n U (opDX k n j) hω)

/-- Any operator `P ∈ k⟨S⟩` free of `x_0, …, x_{s-1}` commutes with `d_s`. -/
theorem formOpApply_partialExtDeriv_comm {S : Set (WeylGen n)} (s : ℕ)
    (hfree : ∀ j : Fin n, j.val < s → Sum.inl (some j) ∉ S)
    {P : DiffOpRing k n} (hP : P ∈ weylSubalg k n S) (ω : DiffForm k n U) :
    formOpApply k n U P (partialExtDeriv k n U s ω) =
      partialExtDeriv k n U s (formOpApply k n U P ω) := by
  unfold partialExtDeriv
  rw [formOpApply_sum_right]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : j.val < s := (Finset.mem_filter.mp hj).2
  have hcomm : P * opDX k n j = opDX k n j * P := by
    rw [opDX_eq]
    exact (commute_opD_of_mem_weylSubalg k n (hfree j hjlt) hP).symm
  rw [formOpApply_dx_mul, ← formOpApply_mul, hcomm, formOpApply_mul]

/-- A differential form `ω` does not involve `dx_{j₀}` iff every basis monomial containing `j₀`
has zero coefficient. -/
def IsFreeOfDx (j₀ : Fin n) (ω : DiffForm k n U) : Prop :=
  ∀ t : Finset (Fin n), j₀ ∈ t → formCoeff k n U ω t = 0

theorem isFreeOfDx_zero (j₀ : Fin n) : IsFreeOfDx k n U j₀ 0 := fun _ _ ↦ formCoeff_zero k n U _

theorem isFreeOfDx_add {j₀ : Fin n} {ω₁ ω₂ : DiffForm k n U}
    (h₁ : IsFreeOfDx k n U j₀ ω₁) (h₂ : IsFreeOfDx k n U j₀ ω₂) :
    IsFreeOfDx k n U j₀ (ω₁ + ω₂) := fun t ht ↦ by rw [formCoeff_add, h₁ t ht, h₂ t ht, add_zero]

theorem isFreeOfDx_sub {j₀ : Fin n} {ω₁ ω₂ : DiffForm k n U}
    (h₁ : IsFreeOfDx k n U j₀ ω₁) (h₂ : IsFreeOfDx k n U j₀ ω₂) :
    IsFreeOfDx k n U j₀ (ω₁ - ω₂) := fun t ht ↦ by rw [formCoeff_sub, h₁ t ht, h₂ t ht, sub_zero]

theorem isFreeOfDx_zsmul {j₀ : Fin n} (m : ℤ) {ω : DiffForm k n U}
    (h : IsFreeOfDx k n U j₀ ω) : IsFreeOfDx k n U j₀ (m • ω) :=
  fun t ht ↦ by rw [formCoeff_zsmul, h t ht, smul_zero]

theorem isFreeOfDx_formOpApply {j₀ : Fin n} (P : DiffOpRing k n) {ω : DiffForm k n U}
    (h : IsFreeOfDx k n U j₀ ω) : IsFreeOfDx k n U j₀ (formOpApply k n U P ω) := by
  intro t ht
  rw [formCoeff_formOpApply, h t ht]
  apply Subtype.ext; simp [opApply_zero_right]

theorem isFreeOfDx_partialExtDeriv {s : ℕ} {j₀ : Fin n} (hs : s ≤ j₀.val) {ω : DiffForm k n U}
    (h : IsFreeOfDx k n U j₀ ω) : IsFreeOfDx k n U j₀ (partialExtDeriv k n U s ω) := by
  intro t ht
  unfold partialExtDeriv
  rw [formCoeff_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjlt : j.val < s := (Finset.mem_filter.mp hj).2
  have hne : j ≠ j₀ := fun h ↦ by subst h; omega
  have hfree := isFreeOfDx_formOpApply k n U (opDX k n j) h
  rw [form_eq_sum_formCoeff k n U (formOpApply k n U (opDX k n j) ω), Finset.mul_sum,
    formCoeff_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [mul_smul_comm, formCoeff_smul]
  by_cases hj₀r : j₀ ∈ r
  · rw [hfree r hj₀r, zero_mul]
  · by_cases hjr : j ∈ r
    · rw [dx_mul_formBasis_of_mem k n U hjr, formCoeff_zero, mul_zero]
    · obtain ⟨ε, hε⟩ := formBasis_mul_dx_of_notMem k n U hjr
      rw [dx_mul_formBasis_anticomm, hε, smul_smul, formCoeff_zsmul, formCoeff_formBasis]
      have hne_rt : insert j r ≠ t := by
        intro heq
        have : j₀ ∈ insert j r := heq ▸ ht
        rcases Finset.mem_insert.mp this with h1 | h2
        · exact hne h1.symm
        · exact hj₀r h2
      simp [hne_rt]

/-- Decomposition of a `p`-form along `dx_{j₀}`: `ω = u ∧ dx_{j₀} + v` with `u, v` free of
`dx_{j₀}`, `u ∈ ⋀^{p-1}(ℳ)`, and `v ∈ ⋀^p(ℳ)` (`main.tex:365`). -/
theorem exists_decomp_dx {p : ℤ} (j₀ : Fin n) {ω : DiffForm k n U}
    (hω : ω ∈ pFormSubmodule k n U p) :
    ∃ u v : DiffForm k n U,
      IsFreeOfDx k n U j₀ u ∧ IsFreeOfDx k n U j₀ v ∧
      u ∈ pFormSubmodule k n U (p - 1) ∧ v ∈ pFormSubmodule k n U p ∧
      ω = u * dx k n U j₀ + v := by
  classical
  let freeSets := Finset.univ.filter (fun t : Finset (Fin n) ↦ j₀ ∉ t)
  have hsign : ∀ t : Finset (Fin n), j₀ ∉ t →
      ∃ ε : ℤˣ, formBasis k n U t * dx k n U j₀ = (ε : ℤ) • formBasis k n U (insert j₀ t) :=
    fun t ht ↦ formBasis_mul_dx_of_notMem k n U ht
  let εOf : ∀ t : Finset (Fin n), ℤ := fun t ↦
    if ht : j₀ ∉ t then ((hsign t ht).choose : ℤ) else 1
  have hε_mul : ∀ t : Finset (Fin n), j₀ ∉ t →
      εOf t • (formBasis k n U t * dx k n U j₀) = formBasis k n U (insert j₀ t) := by
    intro t ht
    let ε : ℤˣ := (hsign t ht).choose
    have hspec : formBasis k n U t * dx k n U j₀ = (ε : ℤ) • formBasis k n U (insert j₀ t) :=
      (hsign t ht).choose_spec
    have hε : εOf t = (ε : ℤ) := by
      dsimp only [εOf]
      split_ifs
      rfl
    rw [hε, hspec, smul_smul]
    have hsq : (ε : ℤ) * (ε : ℤ) = 1 := by
      rcases Int.units_eq_one_or ε with h | h <;> rw [h] <;> norm_num
    rw [hsq, one_zsmul]
  let u : DiffForm k n U :=
    ∑ t ∈ freeSets, εOf t • (formCoeff k n U ω (insert j₀ t) • formBasis k n U t)
  let v : DiffForm k n U :=
    ∑ t ∈ freeSets, formCoeff k n U ω t • formBasis k n U t
  have hu_free : IsFreeOfDx k n U j₀ u := by
    intro r hr
    unfold u
    rw [formCoeff_sum]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hnt : j₀ ∉ t := (Finset.mem_filter.mp ht).2
    have hne : t ≠ r := fun h ↦ hnt (h ▸ hr)
    rw [formCoeff_zsmul, formCoeff_smul, formCoeff_formBasis]
    simp [hne]
  have hv_free : IsFreeOfDx k n U j₀ v := by
    intro r hr
    unfold v
    rw [formCoeff_sum]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hnt : j₀ ∉ t := (Finset.mem_filter.mp ht).2
    have hne : t ≠ r := fun h ↦ hnt (h ▸ hr)
    rw [formCoeff_smul, formCoeff_formBasis]
    simp [hne]
  have hωc := (mem_pFormSubmodule_iff k n U p ω).mp hω
  have hu_p : u ∈ pFormSubmodule k n U (p - 1) := by
    rw [mem_pFormSubmodule_iff]
    intro r hr
    unfold u at hr
    rw [formCoeff_sum] at hr
    obtain ⟨t, ht, htr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
    have hnt : j₀ ∉ t := (Finset.mem_filter.mp ht).2
    rw [formCoeff_zsmul, formCoeff_smul, formCoeff_formBasis] at htr
    by_cases hteq : t = r
    · subst hteq
      have hc_ne : formCoeff k n U ω (insert j₀ t) ≠ 0 := by
        intro h0; simp [h0] at htr
      have hcard := hωc (insert j₀ t) hc_ne
      rw [Finset.card_insert_of_notMem hnt, Nat.cast_add, Nat.cast_one] at hcard
      omega
    · simp [hteq] at htr
  have hv_p : v ∈ pFormSubmodule k n U p := by
    rw [mem_pFormSubmodule_iff]
    intro r hr
    unfold v at hr
    rw [formCoeff_sum] at hr
    obtain ⟨t, _, htr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
    rw [formCoeff_smul, formCoeff_formBasis] at htr
    by_cases hteq : t = r
    · subst hteq
      have hc_ne : formCoeff k n U ω t ≠ 0 := by intro h0; simp [h0] at htr
      exact hωc t hc_ne
    · simp [hteq] at htr
  refine ⟨u, v, hu_free, hv_free, hu_p, hv_p, ?_⟩
  have hu_mul : u * dx k n U j₀ =
      ∑ t ∈ Finset.univ.filter (fun t : Finset (Fin n) ↦ j₀ ∈ t),
        formCoeff k n U ω t • formBasis k n U t := by
    unfold u
    rw [Finset.sum_mul]
    have h1 : ∑ t ∈ freeSets,
        (εOf t • (formCoeff k n U ω (insert j₀ t) • formBasis k n U t)) * dx k n U j₀ =
        ∑ t ∈ freeSets, formCoeff k n U ω (insert j₀ t) • formBasis k n U (insert j₀ t) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hnt : j₀ ∉ t := (Finset.mem_filter.mp ht).2
      rw [smul_mul_assoc, smul_mul_assoc, smul_comm, hε_mul t hnt]
    rw [h1]
    refine Finset.sum_bij (fun t _ ↦ insert j₀ t) ?_ ?_ ?_ ?_
    · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j₀ t⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1' : j₀ ∉ t₁ := (Finset.mem_filter.mp ht₁).2
      have h2' : j₀ ∉ t₂ := (Finset.mem_filter.mp ht₂).2
      have := congrArg (fun s : Finset (Fin n) ↦ s.erase j₀) heq
      simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using this
    · intro s hs
      have hjs : j₀ ∈ s := (Finset.mem_filter.mp hs).2
      refine ⟨s.erase j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase j₀ s⟩,
        Finset.insert_erase hjs⟩
    · intro _ _; rfl
  rw [hu_mul]
  conv_lhs => rw [form_eq_sum_formCoeff k n U ω]
  unfold v freeSets
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Finset (Fin n) ↦ j₀ ∈ t)
    (fun t ↦ formCoeff k n U ω t • formBasis k n U t)).symm

/-- Uniqueness of decomposition along `dx_{j₀}`: if `u, v` are free of `dx_{j₀}` and
`u ∧ dx_{j₀} + v = 0`, then `u = 0` and `v = 0`. -/
theorem eq_zero_of_mul_dx_add_eq_zero {j₀ : Fin n} {u v : DiffForm k n U}
    (hu : IsFreeOfDx k n U j₀ u) (hv : IsFreeOfDx k n U j₀ v)
    (hsum : u * dx k n U j₀ + v = 0) : u = 0 ∧ v = 0 := by
  have hcoeff_udx : ∀ t : Finset (Fin n), j₀ ∉ t →
      formCoeff k n U (u * dx k n U j₀) t = 0 := by
    intro t ht
    rw [form_eq_sum_formCoeff k n U u, Finset.sum_mul, formCoeff_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [smul_mul_assoc, formCoeff_smul]
    by_cases hjr : j₀ ∈ r
    · rw [formBasis_mul_dx_of_mem k n U hjr, formCoeff_zero, mul_zero]
    · obtain ⟨ε, hε⟩ := formBasis_mul_dx_of_notMem k n U hjr
      rw [hε, formCoeff_zsmul, formCoeff_formBasis]
      have hne : insert j₀ r ≠ t := fun h ↦ ht (h ▸ Finset.mem_insert_self j₀ r)
      simp [hne]
  have hv0 : v = 0 := by
    apply diffForm_ext k n U
    intro t
    rw [formCoeff_zero]
    by_cases ht : j₀ ∈ t
    · exact hv t ht
    · have hc := congrArg (fun η ↦ formCoeff k n U η t) hsum
      rw [formCoeff_add, formCoeff_zero, hcoeff_udx t ht, zero_add] at hc
      exact hc
  rw [hv0, add_zero] at hsum
  have hu0 : u = 0 := by
    apply diffForm_ext k n U
    intro t
    rw [formCoeff_zero]
    by_cases ht : j₀ ∈ t
    · exact hu t ht
    · obtain ⟨ε, hε⟩ := formBasis_mul_dx_of_notMem k n U ht
      have hc := congrArg (fun η ↦ formCoeff k n U η (insert j₀ t)) hsum
      rw [formCoeff_zero, form_eq_sum_formCoeff k n U u, Finset.sum_mul, formCoeff_sum] at hc
      have hterm : ∀ r ∈ (Finset.univ : Finset (Finset (Fin n))),
          formCoeff k n U ((formCoeff k n U u r • formBasis k n U r) * dx k n U j₀)
            (insert j₀ t) =
            if r = t then (ε : ℤ) • formCoeff k n U u t else 0 := by
        intro r _
        rw [smul_mul_assoc, formCoeff_smul]
        by_cases hjr : j₀ ∈ r
        · have hrt : r ≠ t := fun h ↦ ht (h ▸ hjr)
          rw [formBasis_mul_dx_of_mem k n U hjr, formCoeff_zero, mul_zero]
          simp [hrt]
        · by_cases hrt : r = t
          · subst hrt
            rw [hε, formCoeff_zsmul, formCoeff_formBasis]
            simp only [↓reduceIte, mul_smul_comm, mul_one]
          · obtain ⟨ε', hε'⟩ := formBasis_mul_dx_of_notMem k n U hjr
            rw [hε', formCoeff_zsmul, formCoeff_formBasis]
            have hne : insert j₀ r ≠ insert j₀ t := by
              intro h
              apply hrt
              have := congrArg (fun s : Finset (Fin n) ↦ s.erase j₀) h
              simpa [Finset.erase_insert hjr, Finset.erase_insert ht] using this
            simp [hrt, hne]
      rw [Finset.sum_congr rfl hterm] at hc
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hc
      rcases Int.units_eq_one_or ε with h1 | h2
      · simpa [h1] using hc
      · simpa [h2] using hc
  exact ⟨hu0, hv0⟩

end ExteriorDerivative

section TelescoperDefs

variable (k : Type*) [Field k] [CharZero k] (n : ℕ)
variable (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
  [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]

/-- The univariate subalgebra `k(t)⟨∂_t⟩ ⊆ 𝔇` (`main.tex:258, 263`). -/
def diffOpTSubalg : Subalgebra k (DiffOpRing k n) :=
  Algebra.adjoin k
    (Set.range (fun a : RatFunc k ↦ opC k n (ratFuncToParam k n a)) ∪ {opDT k n})

omit [CharZero k] in
theorem opC_ratFuncToParam_mem_diffOpTSubalg (a : RatFunc k) :
    opC k n (ratFuncToParam k n a) ∈ diffOpTSubalg k n :=
  Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)

omit [CharZero k] in
theorem opDT_mem_diffOpTSubalg : opDT k n ∈ diffOpTSubalg k n :=
  Algebra.subset_adjoin (Or.inr rfl)

omit [CharZero k] in
theorem weylT_le_diffOpTSubalg :
    weylSubalg k n {Sum.inl none, Sum.inr none} ≤ diffOpTSubalg k n := by
  refine weylSubalg_le k n ?_
  rintro g (rfl | rfl)
  · refine Algebra.subset_adjoin (Or.inl ⟨algebraMap (Polynomial k) (RatFunc k) Polynomial.X, ?_⟩)
    dsimp only
    rw [weylGenOp_inl, opVar_none, opT_eq, ratFuncToParam_algebraMap_X]
  · rw [weylGenOp_inr, ← opDT_eq]
    exact Algebra.subset_adjoin (Or.inr rfl)

/-- **Definition 2 (1)** (`main.tex:253-256`): A form `ω` is closed if `d(ω) = 0`. -/
def IsClosedForm (ω : DiffForm k n U) : Prop :=
  extDeriv k n U ω = 0

theorem isClosedForm_iff (ω : DiffForm k n U) :
    IsClosedForm k n U ω ↔ extDeriv k n U ω = 0 := by rfl

/-- **Definition 2 (1)** (`main.tex:253-256`): A form `ω` is exact if `ω = d(η)` for some `η`. -/
def IsExactForm (ω : DiffForm k n U) : Prop :=
  ∃ η : DiffForm k n U, ω = extDeriv k n U η

theorem isExactForm_iff (ω : DiffForm k n U) :
    IsExactForm k n U ω ↔ ∃ η : DiffForm k n U, ω = extDeriv k n U η := by rfl

/-- **Definition 2 (2)** (`main.tex:257-259`): A form `ω` is `∂_t`-closed if there is a nonzero
operator `L ∈ k(t)⟨∂_t⟩` such that `L(ω)` is closed. -/
def IsDtClosed (ω : DiffForm k n U) : Prop :=
  ∃ L ∈ diffOpTSubalg k n, L ≠ 0 ∧ IsClosedForm k n U (formOpApply k n U L ω)

theorem isDtClosed_iff (ω : DiffForm k n U) :
    IsDtClosed k n U ω ↔
      ∃ L ∈ diffOpTSubalg k n, L ≠ 0 ∧ IsClosedForm k n U (formOpApply k n U L ω) := by rfl

/-- **Definition 2 (2)** (`main.tex:257-259`): A form `ω` is `∂_t`-exact if there is a nonzero
operator `L ∈ k(t)⟨∂_t⟩` such that `L(ω)` is exact. -/
def IsDtExact (ω : DiffForm k n U) : Prop :=
  ∃ L ∈ diffOpTSubalg k n, L ≠ 0 ∧ IsExactForm k n U (formOpApply k n U L ω)

theorem isDtExact_iff (ω : DiffForm k n U) :
    IsDtExact k n U ω ↔
      ∃ L ∈ diffOpTSubalg k n, L ≠ 0 ∧ IsExactForm k n U (formOpApply k n U L ω) := by rfl

/-- **Definition 3 (`DEF:telescopers`, `main.tex:261-264`)**: A nonzero operator
`L ∈ k(t)⟨∂_t⟩` is a telescoper for `ω` if `L(ω)` is exact. -/
def IsTelescoper (L : DiffOpRing k n) (ω : DiffForm k n U) : Prop :=
  L ∈ diffOpTSubalg k n ∧ L ≠ 0 ∧ IsExactForm k n U (formOpApply k n U L ω)

theorem isTelescoper_iff (L : DiffOpRing k n) (ω : DiffForm k n U) :
    IsTelescoper k n U L ω ↔
      L ∈ diffOpTSubalg k n ∧ L ≠ 0 ∧ IsExactForm k n U (formOpApply k n U L ω) := by rfl

theorem isDtExact_iff_exists_telescoper (ω : DiffForm k n U) :
    IsDtExact k n U ω ↔ ∃ L : DiffOpRing k n, IsTelescoper k n U L ω := Iff.rfl

/-- Every `∂_t`-exact form is `∂_t`-closed (`main.tex:476`). -/
theorem isDtClosed_of_isDtExact {ω : DiffForm k n U} (h : IsDtExact k n U ω) :
    IsDtClosed k n U ω := by
  obtain ⟨L, hL, hLne, η, hη⟩ := h
  refine ⟨L, hL, hLne, ?_⟩
  rw [IsClosedForm, hη, extDeriv_comp_self]

/-- Every element of `k(t)⟨∂_t⟩` commutes with `extDeriv`. -/
theorem formOpApply_extDeriv_comm_of_mem_diffOpT {L : DiffOpRing k n}
    (hL : L ∈ diffOpTSubalg k n) (ω : DiffForm k n U) :
    formOpApply k n U L (extDeriv k n U ω) = extDeriv k n U (formOpApply k n U L ω) := by
  have hcomm : ∀ j : Fin n, L * opDX k n j = opDX k n j * L := by
    intro j
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hL
    · rintro _ (⟨a, rfl⟩ | rfl)
      · rw [opDX_eq, opD_mul_opC]
        have hda : paramDeriv k n (some j) (ratFuncToParam k n a) = 0 := by
          have := (mem_range_ratFuncToParam_iff_derivX_eq_zero k n
            (ratFuncToParam k n a)).mp ⟨a, rfl⟩
          simpa [derivX_eq] using this j
        rw [hda, opC_zero, add_zero]
      · rw [opDT_eq, opDX_eq, opD_comm]
    · intro c
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    · intro x y _ _ hx hy; rw [add_mul, mul_add, hx, hy]
    · intro x y _ _ hx hy; rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  unfold extDeriv partialExtDeriv
  rw [formOpApply_sum_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [formOpApply_dx_mul, ← formOpApply_mul, hcomm j, formOpApply_mul]

omit [CharZero k] in
/-- Normal form for `k(t)⟨∂_t⟩`: every element of `diffOpTSubalg k n` is a finite left-linear
combination `∑ m, opC (ratFuncToParam (c m)) * ∂_t^m`. -/
theorem exists_diffOpT_normal_form {L : DiffOpRing k n} (hL : L ∈ diffOpTSubalg k n) :
    ∃ c : ℕ →₀ RatFunc k,
      L = c.sum fun m a ↦ opC k n (ratFuncToParam k n a) * opDT k n ^ m := by
  classical
  have hsum_add : ∀ c₁ c₂ : ℕ →₀ RatFunc k,
      ((c₁ + c₂).sum fun m a ↦ opC k n (ratFuncToParam k n a) * opDT k n ^ m) =
        (c₁.sum fun m a ↦ opC k n (ratFuncToParam k n a) * opDT k n ^ m) +
          (c₂.sum fun m a ↦ opC k n (ratFuncToParam k n a) * opDT k n ^ m) :=
    fun c₁ c₂ ↦ Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul])
  have hdt_mul : ∀ c : ℕ →₀ RatFunc k,
      ∃ c' : ℕ →₀ RatFunc k,
        opDT k n * (c.sum fun m a ↦ opC k n (ratFuncToParam k n a) * opDT k n ^ m) =
          c'.sum fun m a ↦ opC k n (ratFuncToParam k n a) * opDT k n ^ m := by
    intro c
    induction c using Finsupp.induction with
    | zero => exact ⟨0, by simp⟩
    | single_add m a c hm ha ih =>
      obtain ⟨c₁, hc₁⟩ := ih
      rw [hsum_add, Finsupp.sum_single_index (by simp), mul_add, hc₁]
      refine ⟨Finsupp.single (m + 1) a + Finsupp.single m (ratFuncDerivT k a) + c₁, ?_⟩
      rw [hsum_add, hsum_add, Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp), ← mul_assoc, opDT_eq, opD_mul_opC, add_mul,
        ← opDT_eq, mul_assoc, ← pow_succ', ← derivT_eq, derivT_ratFuncToParam]
  have hdt_pow_mul : ∀ (r : ℕ) (c : ℕ →₀ RatFunc k),
      ∃ c' : ℕ →₀ RatFunc k,
        opDT k n ^ r * (c.sum fun m a ↦ opC k n (ratFuncToParam k n a) * opDT k n ^ m) =
          c'.sum fun m a ↦ opC k n (ratFuncToParam k n a) * opDT k n ^ m := by
    intro r
    induction r with
    | zero => intro c; exact ⟨c, by simp⟩
    | succ r ihr =>
      intro c
      obtain ⟨c₁, hc₁⟩ := ihr c
      obtain ⟨c₂, hc₂⟩ := hdt_mul c₁
      exact ⟨c₂, by rw [pow_succ', mul_assoc, hc₁, hc₂]⟩
  let Sub : Subalgebra k (DiffOpRing k n) :=
    { carrier := { P | ∃ c : ℕ →₀ RatFunc k,
        P = c.sum fun m a ↦ opC k n (ratFuncToParam k n a) * opDT k n ^ m }
      zero_mem' := ⟨0, by simp⟩
      one_mem' := ⟨Finsupp.single 0 1, by simp⟩
      add_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        exact ⟨c₁ + c₂, (hsum_add c₁ c₂).symm⟩
      mul_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        induction c₁ using Finsupp.induction with
        | zero => exact ⟨0, by simp⟩
        | single_add r a c₁ hr ha ih =>
          obtain ⟨c₃, hc₃⟩ := ih
          obtain ⟨c₄, hc₄⟩ := hdt_pow_mul r c₂
          refine ⟨a • c₄ + c₃, ?_⟩
          rw [hsum_add, Finsupp.sum_single_index (by simp), add_mul, mul_assoc, hc₄, hc₃, hsum_add]
          congr 1
          rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
          simp only [Finsupp.sum, Finset.mul_sum, smul_eq_mul, map_mul, opC_mul, mul_assoc]
      algebraMap_mem' := fun x ↦ ⟨Finsupp.single 0 (algebraMap k (RatFunc k) x), by
        rw [Finsupp.sum_single_index (by simp), pow_zero, mul_one, AlgHom.commutes,
          ← opCAlgHom_apply, AlgHom.commutes]⟩ }
  have hle : diffOpTSubalg k n ≤ Sub := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨a, rfl⟩ | rfl)
    · exact ⟨Finsupp.single 0 a, by simp⟩
    · exact ⟨Finsupp.single 1 1, by simp⟩
  exact hle hL

omit [CharZero k] in
/-- Clearing `k[t]`-denominators: for any `L ∈ k(t)⟨∂_t⟩`, there exists a nonzero polynomial
`a ∈ k[t]` such that `a(t) * L ∈ k⟨t, ∂_t⟩`. -/
theorem exists_clear_denom_diffOpT {L : DiffOpRing k n} (hL : L ∈ diffOpTSubalg k n) :
    ∃ a : Polynomial k, a ≠ 0 ∧
      opC k n (ratFuncToParam k n (algebraMap (Polynomial k) (RatFunc k) a)) * L ∈
        weylSubalg k n {Sum.inl none, Sum.inr none} := by
  classical
  let W_t := weylSubalg k n {Sum.inl none, Sum.inr none}
  have hpoly_mem : ∀ p : Polynomial k,
      opC k n (ratFuncToParam k n (algebraMap (Polynomial k) (RatFunc k) p)) ∈ W_t := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, map_add, opC_add]
      exact W_t.add_mem hp hq
    | monomial m c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, opC_mul,
        opC_pow, ratFuncToParam_algebraMap_X, ← opT_eq, ← opVar_none, ← weylGenOp_inl]
      have hC : opC k n (ratFuncToParam k n
          (algebraMap (Polynomial k) (RatFunc k) (Polynomial.C c))) =
          algebraMap k (DiffOpRing k n) c := by
        rw [← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k),
          AlgHom.commutes, ← opCAlgHom_apply, AlgHom.commutes]
      rw [hC]
      exact W_t.mul_mem (W_t.algebraMap_mem c)
        (W_t.pow_mem (weylGenOp_mem_weylSubalg k n (Set.mem_insert _ _)) m)
  obtain ⟨c, rfl⟩ := exists_diffOpT_normal_form k n hL
  have hfrac : ∀ m : ℕ, ∃ (p q : Polynomial k), q ≠ 0 ∧
      algebraMap (Polynomial k) (RatFunc k) p / algebraMap (Polynomial k) (RatFunc k) q = c m := by
    intro m
    obtain ⟨p, q, hq, heq⟩ := IsFractionRing.div_surjective (A := Polynomial k) (c m)
    exact ⟨p, q, nonZeroDivisors.ne_zero hq, heq⟩
  choose p q hq_ne hfrac_eq using hfrac
  let Q : Polynomial k := ∏ m ∈ c.support, q m
  have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hq_ne m
  have hdt_mem : opDT k n ∈ W_t := by
    rw [opDT_eq, ← weylGenOp_inr]
    exact weylGenOp_mem_weylSubalg k n (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  refine ⟨Q, hQ_ne, ?_⟩
  rw [Finsupp.sum, Finset.mul_sum]
  refine W_t.sum_mem fun m hm ↦ ?_
  obtain ⟨qm, hqm⟩ := Finset.dvd_prod_of_mem q hm
  have hq_rat_ne : algebraMap (Polynomial k) (RatFunc k) (q m) ≠ 0 := fun h ↦
    hq_ne m (FaithfulSMul.algebraMap_injective (Polynomial k) (RatFunc k) (by simpa using h))
  have hmul_poly : algebraMap (Polynomial k) (RatFunc k) Q * c m =
      algebraMap (Polynomial k) (RatFunc k) (p m * qm) := by
    dsimp only [Q]
    rw [hqm, ← hfrac_eq m, map_mul, map_mul]
    field_simp [hq_rat_ne]
  rw [← mul_assoc, ← opC_mul, ← map_mul, hmul_poly]
  exact W_t.mul_mem (hpoly_mem (p m * qm)) (W_t.pow_mem hdt_mem m)

end TelescoperDefs

end Papers.arxiv_2101_06576
