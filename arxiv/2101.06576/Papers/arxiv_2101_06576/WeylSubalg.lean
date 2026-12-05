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

public import Papers.arxiv_2101_06576.WeylOp

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Ring

/-!
# Weyl Subalgebras, Commutation Formulas, and Normal-Form Expansions

This module defines the Weyl subalgebras `k⟨S⟩` (`weylSubalg`) and the full Weyl algebra
`𝔚 = k⟨t, x₁, …, xₙ, ∂_t, ∂_{x_1}, …, ∂_{x_n}⟩` (`weylAlg`) inside `DiffOpRing k n`, proves
`k`-linear independence of normal-ordered Weyl monomials `y^α ∂^β`, establishes the commutation
identities (1)–(2) (`EQ:formula1`, `EQ:formula2`), and proves single- and multi-variable
expansions in commuting generators used in Lemma `LM:basecase` and Theorem `THM:ppl`.

Corresponds to Section 1 (`main.tex:221-227`) and Section 2–3 (`main.tex:230, 295-317, 378-415`)
of `main.tex` (`arXiv:2101.06576`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06576

open MvPolynomial

section WeylAlgebra

variable (k : Type*) [Field k] (n : ℕ)

/-- Alphabet of the Weyl algebra `𝔚 = k⟨t, x₁, …, xₙ, ∂_t, ∂_{x_1}, …, ∂_{x_n}⟩`:
`Sum.inl v` denotes the coordinate variable (`none = t`, `some i = x_i`) and `Sum.inr v`
denotes the corresponding partial derivative (`none = ∂_t`, `some i = ∂_{x_i}`). -/
abbrev WeylGen (n : ℕ) := Option (Fin n) ⊕ Option (Fin n)

/-- The operator in `𝔇` corresponding to a Weyl generator. -/
def weylGenOp (g : WeylGen n) : DiffOpRing k n :=
  match g with
  | Sum.inl none => opT k n
  | Sum.inl (some i) => opX k n i
  | Sum.inr v => opD k n v

/-- Coordinate variable operator `v` in `DiffOpRing k n` (`t` for `none`, `x_i` for `some i`). -/
def opVar (v : Option (Fin n)) : DiffOpRing k n :=
  weylGenOp k n (Sum.inl v)

@[simp]
theorem weylGenOp_inl (v : Option (Fin n)) : weylGenOp k n (Sum.inl v) = opVar k n v := by rfl

@[simp]
theorem weylGenOp_inr (v : Option (Fin n)) : weylGenOp k n (Sum.inr v) = opD k n v := by rfl

@[simp]
theorem opVar_none : opVar k n none = opT k n := by rfl

@[simp]
theorem opVar_some (i : Fin n) : opVar k n (some i) = opX k n i := by rfl

theorem opVar_eq_opC (v : Option (Fin n)) :
    opVar k n v = opC k n (algebraMap (ParamPoly k n) (ParamRatFunc k n) (MvPolynomial.X v)) := by
  cases v with
  | none => rw [opVar_none, opT_eq, varT_eq, polyT_eq]
  | some i => rw [opVar_some, opX_eq, varX_eq, polyX_eq]

/-- The subalgebra `k⟨S⟩ ⊆ 𝔇` generated over `k` by a subset `S ⊆ {t, x, ∂_t, ∂_x}`
(`main.tex:230`). -/
def weylSubalg (S : Set (WeylGen n)) : Subalgebra k (DiffOpRing k n) :=
  Algebra.adjoin k (weylGenOp k n '' S)

/-- The full Weyl algebra `𝔚 = k⟨t, x, ∂_t, ∂_x⟩ ⊆ 𝔇` (`main.tex:230`). -/
def weylAlg : Subalgebra k (DiffOpRing k n) :=
  weylSubalg k n Set.univ

theorem weylAlg_eq : weylAlg k n = weylSubalg k n Set.univ := by rfl

theorem weylSubalg_le_weylAlg (S : Set (WeylGen n)) : weylSubalg k n S ≤ weylAlg k n := by
  rw [weylAlg_eq]
  exact Algebra.adjoin_mono (Set.image_mono (Set.subset_univ S))

theorem weylGenOp_mem_weylSubalg {S : Set (WeylGen n)} {g : WeylGen n} (hg : g ∈ S) :
    weylGenOp k n g ∈ weylSubalg k n S :=
  Algebra.subset_adjoin ⟨g, hg, rfl⟩

theorem weylSubalg_mono {S₁ S₂ : Set (WeylGen n)} (h : S₁ ⊆ S₂) :
    weylSubalg k n S₁ ≤ weylSubalg k n S₂ :=
  Algebra.adjoin_mono (Set.image_mono h)

theorem weylSubalg_le {S : Set (WeylGen n)} {A : Subalgebra k (DiffOpRing k n)}
    (h : ∀ g ∈ S, weylGenOp k n g ∈ A) : weylSubalg k n S ≤ A :=
  Algebra.adjoin_le (Set.image_subset_iff.mpr h)

theorem list_prod_mem_subalg {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (S : Subalgebra R A) (l : List A) (hl : ∀ x ∈ l, x ∈ S) : l.prod ∈ S := by
  induction l with
  | nil => exact S.one_mem
  | cons a l ih =>
    rw [List.prod_cons]
    exact S.mul_mem (hl a (List.mem_cons_self ..)) (ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx))

/-- Canonical Weyl monomial `y^α ∂^β` in `DiffOpRing k n`. -/
def weylMonomial (α β : Option (Fin n) →₀ ℕ) : DiffOpRing k n :=
  opC k n (algebraMap (ParamPoly k n) (ParamRatFunc k n) (MvPolynomial.monomial α 1)) *
    opDPow k n β

theorem weylMonomial_eq (α β : Option (Fin n) →₀ ℕ) :
    weylMonomial k n α β =
      opC k n (algebraMap (ParamPoly k n) (ParamRatFunc k n) (MvPolynomial.monomial α 1)) *
        opDPow k n β := by rfl

/-- A Weyl monomial `y^α ∂^β` belongs to `k⟨S⟩` if its active variables and derivations
lie in `S`. -/
theorem weylMonomial_mem_weylSubalg (S : Set (WeylGen n)) (α β : Option (Fin n) →₀ ℕ)
    (hα : ∀ v, α v ≠ 0 → Sum.inl v ∈ S) (hβ : ∀ v, β v ≠ 0 → Sum.inr v ∈ S) :
    weylMonomial k n α β ∈ weylSubalg k n S := by
  have h1 : opC k n (algebraMap (ParamPoly k n) (ParamRatFunc k n) (MvPolynomial.monomial α 1)) ∈
      weylSubalg k n S := by
    have hmon : MvPolynomial.monomial α (1 : k) =
        ((allVarList n).map fun v ↦ (MvPolynomial.X v : ParamPoly k n) ^ α v).prod := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
      have hfin := List.prod_toFinset (fun v ↦ (MvPolynomial.X v : ParamPoly k n) ^ α v)
        (allVarList_nodup n)
      have hto : (allVarList n).toFinset = Finset.univ := by
        ext v; simp [mem_allVarList]
      rw [← hfin, hto]
    rw [hmon, map_list_prod, ← opCAlgHom_apply, map_list_prod]
    refine list_prod_mem_subalg (weylSubalg k n S) _ ?_
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [List.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [List.mem_map] at hz
    obtain ⟨v, _, rfl⟩ := hz
    rw [map_pow, map_pow, opCAlgHom_apply, ← opVar_eq_opC]
    by_cases hv : α v = 0
    · rw [hv, pow_zero]; exact (weylSubalg k n S).one_mem
    · exact (weylSubalg k n S).pow_mem (weylGenOp_mem_weylSubalg k n (hα v hv)) _
  have h2 : opDPow k n β ∈ weylSubalg k n S := by
    induction β using Finsupp.induction with
    | zero => rw [opDPow_zero]; exact (weylSubalg k n S).one_mem
    | single_add v m γ hv hm ih =>
      rw [opDPow_add, opDPow_single]
      have hvm : (Finsupp.single v m + γ) v ≠ 0 := by
        rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hv, add_zero]
        exact hm
      have hγ : ∀ u, γ u ≠ 0 → Sum.inr u ∈ S := by
        intro u hu
        refine hβ u ?_
        rw [Finsupp.add_apply]
        by_cases huv : u = v
        · subst huv; exact (hv (Finsupp.mem_support_iff.mpr hu)).elim
        · simp [Ne.symm huv, hu]
      exact (weylSubalg k n S).mul_mem
        ((weylSubalg k n S).pow_mem
          (by simpa only [weylGenOp_inr] using weylGenOp_mem_weylSubalg k n (hβ v hvm)) m)
        (ih hγ)
  exact (weylSubalg k n S).mul_mem h1 h2

/-- Normal-ordered Weyl monomials `{ y^α ∂^β }` are linearly independent over `k` (char 0). -/
theorem linearIndependent_weylMonomial [CharZero k] :
    LinearIndependent k (fun p : (Option (Fin n) →₀ ℕ) × (Option (Fin n) →₀ ℕ) ↦
      weylMonomial k n p.1 p.2) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum p hp
  have hβ := congrArg (fun P ↦ opCoeff k n P p.2) hsum
  rw [opCoeff_zero] at hβ
  have hlin : ∀ (t : Finset ((Option (Fin n) →₀ ℕ) × (Option (Fin n) →₀ ℕ)))
      (f : (Option (Fin n) →₀ ℕ) × (Option (Fin n) →₀ ℕ) → DiffOpRing k n),
      opCoeff k n (∑ q ∈ t, f q) p.2 = ∑ q ∈ t, opCoeff k n (f q) p.2 := by
    intro t f
    induction t using Finset.induction with
    | empty => simp
    | insert x t hx iht => rw [Finset.sum_insert hx, opCoeff_add, iht, Finset.sum_insert hx]
  rw [hlin] at hβ
  have hpoly : algebraMap (ParamPoly k n) (ParamRatFunc k n)
      (∑ q ∈ s.filter (fun q ↦ q.2 = p.2), MvPolynomial.monomial q.1 (c q)) = 0 := by
    rw [map_sum, ← hβ, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [opCoeff_smul, weylMonomial, opCoeff_opC_mul_opDPow]
    split_ifs with hq
    · have hsmul : MvPolynomial.monomial q.1 (c q) = c q • MvPolynomial.monomial q.1 (1 : k) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hsmul, Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply k (ParamPoly k n) (ParamRatFunc k n), ← Algebra.smul_def]
    · simp
  have hpoly0 : (∑ q ∈ s.filter (fun q ↦ q.2 = p.2), MvPolynomial.monomial q.1 (c q)) = 0 :=
    FaithfulSMul.algebraMap_injective (ParamPoly k n) (ParamRatFunc k n) (by simpa using hpoly)
  have hcoeff := congrArg (fun f : ParamPoly k n ↦ f.coeff p.1) hpoly0
  rw [MvPolynomial.coeff_sum] at hcoeff
  simp only [AddMonoidAlgebra.coeff_zero] at hcoeff
  have hterm : ∀ q ∈ s.filter (fun q ↦ q.2 = p.2),
      (MvPolynomial.monomial q.1 (c q)).coeff p.1 = if q = p then c p else 0 := by
    intro q hq
    have hq2 : q.2 = p.2 := (Finset.mem_filter.mp hq).2
    rw [MvPolynomial.coeff_monomial]
    by_cases h1 : q.1 = p.1
    · have hqp : q = p := Prod.ext h1 hq2
      subst hqp
      simp only [↓reduceIte]
    · have hqp : q ≠ p := fun h ↦ h1 (congrArg Prod.fst h)
      simp only [h1, hqp, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ p] at hcoeff
  have hp_mem : p ∈ s.filter (fun q ↦ q.2 = p.2) := Finset.mem_filter.mpr ⟨hp, rfl⟩
  simp only [hp_mem, ↓reduceIte] at hcoeff
  exact hcoeff

/-- Fundamental Weyl commutator `[∂_v, y_v] = 1`. -/
theorem opD_mul_opVar_self (v : Option (Fin n)) :
    opD k n v * opVar k n v = opVar k n v * opD k n v + 1 := by
  rw [opVar_eq_opC, opD_mul_opC, paramDeriv_algebraMap, MvPolynomial.pderiv_X_self, map_one,
    opC_one]

/-- Distinct coordinate variable and derivation commute: `∂_u * y_v = y_v * ∂_u` for `u ≠ v`. -/
theorem opD_mul_opVar_ne {u v : Option (Fin n)} (h : v ≠ u) :
    opD k n u * opVar k n v = opVar k n v * opD k n u := by
  rw [opVar_eq_opC, opD_mul_opC, paramDeriv_algebraMap, MvPolynomial.pderiv_X_of_ne h,
    map_zero, opC_zero, add_zero]

/-- Coordinate variables commute pairwise: `y_u * y_v = y_v * y_u`. -/
theorem opVar_comm (u v : Option (Fin n)) :
    opVar k n u * opVar k n v = opVar k n v * opVar k n u := by
  rw [opVar_eq_opC, opVar_eq_opC, ← opC_mul, ← opC_mul, mul_comm]

/-- Single step `∂_v * y_v^ν = ν • y_v^{ν - 1} + y_v^ν * ∂_v`. -/
theorem opD_mul_opVar_pow (v : Option (Fin n)) (ν : ℕ) :
    opD k n v * opVar k n v ^ ν =
      (ν : k) • opVar k n v ^ (ν - 1) + opVar k n v ^ ν * opD k n v := by
  induction ν with
  | zero => simp
  | succ ν ih =>
    rw [pow_succ', ← mul_assoc, opD_mul_opVar_self, add_mul, one_mul, mul_assoc, ih,
      mul_add, ← mul_assoc]
    cases ν with
    | zero => simp [add_comm]
    | succ ν =>
      simp only [Nat.add_sub_cancel]
      have h1 : opVar k n v * (((ν + 1 : ℕ) : k) • opVar k n v ^ ν) =
          ((ν + 1 : ℕ) : k) • (opVar k n v ^ (ν + 1)) := by
        rw [mul_smul_comm, ← pow_succ']
      have h2 : ((ν + 1 + 1 : ℕ) : k) = ((ν + 1 : ℕ) : k) + 1 := Nat.cast_succ (ν + 1)
      rw [h1, h2, add_smul, one_smul]
      abel

/-- Single step `y_v^μ * ∂_v = -(μ • y_v^{μ - 1}) + ∂_v * y_v^μ`. -/
theorem opVar_pow_mul_opD (v : Option (Fin n)) (μ : ℕ) :
    opVar k n v ^ μ * opD k n v =
      -((μ : k) • opVar k n v ^ (μ - 1)) + opD k n v * opVar k n v ^ μ := by
  have h := opD_mul_opVar_pow k n v μ
  rw [h]; abel

private lemma mul_descFactorial_pred (r t : ℕ) :
    r * (r - 1).descFactorial t = r.descFactorial (t + 1) := by
  induction t with
  | zero => simp
  | succ t iht =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, ← iht]
    have hsub : r - 1 - t = r - (t + 1) := by omega
    rw [hsub]
    ring

private lemma finsupp_finset_sum_apply {α β ι : Type*} [AddCommMonoid β]
    (s : Finset ι) (f : ι → α →₀ β) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finsupp.add_apply, ih, Finset.sum_insert hx]

/-- **Formula (1)** (`EQ:formula1`, `main.tex:222-223`):
`∂_v^μ y_v^ν = ν(ν-1)⋯(ν-μ+1) y_v^{ν-μ} + R * ∂_v` when `μ ≤ ν`, and `R * ∂_v` when `ν < μ`,
with `R ∈ k⟨y_v, ∂_v⟩`. -/
theorem weyl_formula1 (v : Option (Fin n)) (μ ν : ℕ) :
    ∃ R ∈ weylSubalg k n {Sum.inl v, Sum.inr v},
      opD k n v ^ μ * opVar k n v ^ ν =
        (if μ ≤ ν then (Nat.descFactorial ν μ : k) • opVar k n v ^ (ν - μ) else 0) +
          R * opD k n v := by
  have hx : opVar k n v ∈ weylSubalg k n {Sum.inl v, Sum.inr v} :=
    weylGenOp_mem_weylSubalg k n (Set.mem_insert _ _)
  have hd : opD k n v ∈ weylSubalg k n {Sum.inl v, Sum.inr v} := by
    rw [← weylGenOp_inr]
    exact weylGenOp_mem_weylSubalg k n (Set.mem_insert_of_mem (Sum.inl v) (Set.mem_singleton _))
  induction μ generalizing ν with
  | zero =>
    exact ⟨0, (weylSubalg k n _).zero_mem, by simp⟩
  | succ μ ih =>
    obtain ⟨R₁, hR₁, h1⟩ := ih (ν - 1)
    have hR₂ : opD k n v ^ μ * opVar k n v ^ ν ∈ weylSubalg k n {Sum.inl v, Sum.inr v} :=
      (weylSubalg k n _).mul_mem ((weylSubalg k n _).pow_mem hd μ) ((weylSubalg k n _).pow_mem hx ν)
    refine ⟨(ν : k) • R₁ + opD k n v ^ μ * opVar k n v ^ ν,
      (weylSubalg k n _).add_mem ((weylSubalg k n _).smul_mem hR₁ (ν : k)) hR₂, ?_⟩
    rw [pow_succ, mul_assoc, opD_mul_opVar_pow, mul_add, mul_smul_comm, h1, smul_add, add_mul,
      smul_mul_assoc, ← mul_assoc (opD k n v ^ μ), add_assoc]
    congr 1
    by_cases hle : μ + 1 ≤ ν
    · have hle' : μ ≤ ν - 1 := by omega
      simp only [hle, hle', ↓reduceIte]
      rw [smul_smul, ← Nat.cast_mul, mul_descFactorial_pred ν μ,
        Nat.sub_sub, Nat.add_comm 1 μ]
    · cases ν with
      | zero => simp
      | succ ν =>
        have hle' : ¬ μ ≤ ν := by omega
        simp [hle, hle']

/-- **Formula (2)** (`EQ:formula2`, `main.tex:224-225`):
`y_v^μ ∂_v^ν = (-1)^ν μ(μ-1)⋯(μ-ν+1) y_v^{μ-ν} + ∂_v * R` when `ν ≤ μ`, and `∂_v * R` when
`μ < ν`, with `R ∈ k⟨y_v, ∂_v⟩`. -/
theorem weyl_formula2 (v : Option (Fin n)) (μ ν : ℕ) :
    ∃ R ∈ weylSubalg k n {Sum.inl v, Sum.inr v},
      opVar k n v ^ μ * opD k n v ^ ν =
        (if ν ≤ μ then ((-1 : k) ^ ν * (Nat.descFactorial μ ν : k)) • opVar k n v ^ (μ - ν)
          else 0) +
          opD k n v * R := by
  have hx : opVar k n v ∈ weylSubalg k n {Sum.inl v, Sum.inr v} :=
    weylGenOp_mem_weylSubalg k n (Set.mem_insert _ _)
  have hd : opD k n v ∈ weylSubalg k n {Sum.inl v, Sum.inr v} := by
    rw [← weylGenOp_inr]
    exact weylGenOp_mem_weylSubalg k n (Set.mem_insert_of_mem (Sum.inl v) (Set.mem_singleton _))
  induction ν generalizing μ with
  | zero =>
    exact ⟨0, (weylSubalg k n _).zero_mem, by simp⟩
  | succ ν ih =>
    obtain ⟨R₁, hR₁, h1⟩ := ih (μ - 1)
    have hR₂ : opVar k n v ^ μ * opD k n v ^ ν ∈ weylSubalg k n {Sum.inl v, Sum.inr v} :=
      (weylSubalg k n _).mul_mem ((weylSubalg k n _).pow_mem hx μ) ((weylSubalg k n _).pow_mem hd ν)
    refine ⟨-((μ : k) • R₁) + opVar k n v ^ μ * opD k n v ^ ν,
      (weylSubalg k n _).add_mem
        ((weylSubalg k n _).neg_mem ((weylSubalg k n _).smul_mem hR₁ (μ : k))) hR₂, ?_⟩
    rw [pow_succ', ← mul_assoc, opVar_pow_mul_opD, add_mul, neg_mul, smul_mul_assoc, h1, smul_add,
      neg_add, mul_add, mul_neg, mul_smul_comm, mul_assoc (opD k n v), add_assoc]
    congr 1
    by_cases hle : ν + 1 ≤ μ
    · have hle' : ν ≤ μ - 1 := by omega
      simp only [hle, hle', ↓reduceIte]
      rw [smul_smul, ← neg_smul, Nat.sub_sub, Nat.add_comm 1 ν]
      congr 1
      rw [pow_succ', ← mul_descFactorial_pred μ ν, Nat.cast_mul]
      ring
    · cases μ with
      | zero => simp
      | succ μ =>
        have hle' : ¬ ν ≤ μ := by omega
        simp [hle, hle']

/-- Commutativity of an operator in `k⟨S⟩` with `∂_v` when `y_v ∉ S`. -/
theorem commute_opD_of_mem_weylSubalg {S : Set (WeylGen n)} {v : Option (Fin n)}
    (hv : Sum.inl v ∉ S) {P : DiffOpRing k n} (hP : P ∈ weylSubalg k n S) :
    opD k n v * P = P * opD k n v := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨g, hg, rfl⟩
    cases g with
    | inl u =>
      have huv : u ≠ v := fun h ↦ hv (h ▸ hg)
      exact opD_mul_opVar_ne k n huv
    | inr u =>
      exact opD_comm k n v u
  · intro c
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  · intro x y _ _ hx hy
    rw [mul_add, add_mul, hx, hy]
  · intro x y _ _ hx hy
    rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]

/-- Commutativity of an operator in `k⟨S⟩` with `y_v` when `∂_v ∉ S`. -/
theorem commute_opVar_of_mem_weylSubalg {S : Set (WeylGen n)} {v : Option (Fin n)}
    (hv : Sum.inr v ∉ S) {P : DiffOpRing k n} (hP : P ∈ weylSubalg k n S) :
    opVar k n v * P = P * opVar k n v := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨g, hg, rfl⟩
    cases g with
    | inl u =>
      exact opVar_comm k n v u
    | inr u =>
      have huv : v ≠ u := fun h ↦ hv (h ▸ hg)
      exact (opD_mul_opVar_ne k n huv).symm
  · intro c
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  · intro x y _ _ hx hy
    rw [mul_add, add_mul, hx, hy]
  · intro x y _ _ hx hy
    rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]

/-- Ordered product `∏_{i} ∂_{x_i}^{d i}` in `DiffOpRing k n`. -/
def opDXProd (d : Fin n →₀ ℕ) : DiffOpRing k n :=
  ((List.finRange n).map fun i ↦ opDX k n i ^ d i).prod

/-- Ordered product `∏_{i} x_i^{e i}` in `DiffOpRing k n`. -/
def opXProd (e : Fin n →₀ ℕ) : DiffOpRing k n :=
  ((List.finRange n).map fun i ↦ opX k n i ^ e i).prod

theorem opDXProd_eq (d : Fin n →₀ ℕ) :
    opDXProd k n d = ((List.finRange n).map fun i ↦ opDX k n i ^ d i).prod := by rfl

theorem opXProd_eq (e : Fin n →₀ ℕ) :
    opXProd k n e = ((List.finRange n).map fun i ↦ opX k n i ^ e i).prod := by rfl

@[simp]
theorem opDXProd_zero : opDXProd k n 0 = 1 := by
  unfold opDXProd
  simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero]
  have h : ∀ l : List (Fin n), (l.map fun _ ↦ (1 : DiffOpRing k n)).prod = 1 := by
    intro l; induction l with
    | nil => rfl
    | cons _ l ih => simp only [List.map_cons, List.prod_cons, one_mul, ih]
  exact h (List.finRange n)

@[simp]
theorem opXProd_zero : opXProd k n 0 = 1 := by
  unfold opXProd
  simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero]
  have h : ∀ l : List (Fin n), (l.map fun _ ↦ (1 : DiffOpRing k n)).prod = 1 := by
    intro l; induction l with
    | nil => rfl
    | cons _ l ih => simp only [List.map_cons, List.prod_cons, one_mul, ih]
  exact h (List.finRange n)

@[simp]
theorem opDXProd_single (i : Fin n) (m : ℕ) :
    opDXProd k n (Finsupp.single i m) = opDX k n i ^ m := by
  classical
  unfold opDXProd
  have hfun : (fun j : Fin n ↦ opDX k n j ^ (Finsupp.single i m) j) =
      (fun j ↦ opDX k n j ^ (if j = i then m else 0)) := by
    funext j; rw [Finsupp.single_apply]; by_cases h : j = i <;> simp [h, Ne.symm]
  rw [hfun]
  exact list_prod_map_pow_single (List.finRange n) (List.nodup_finRange n) (opDX k n) i
    (List.mem_finRange i) m

@[simp]
theorem opXProd_single (i : Fin n) (m : ℕ) :
    opXProd k n (Finsupp.single i m) = opX k n i ^ m := by
  classical
  unfold opXProd
  have hfun : (fun j : Fin n ↦ opX k n j ^ (Finsupp.single i m) j) =
      (fun j ↦ opX k n j ^ (if j = i then m else 0)) := by
    funext j; rw [Finsupp.single_apply]; by_cases h : j = i <;> simp [h, Ne.symm]
  rw [hfun]
  exact list_prod_map_pow_single (List.finRange n) (List.nodup_finRange n) (opX k n) i
    (List.mem_finRange i) m

theorem opDXProd_add (d₁ d₂ : Fin n →₀ ℕ) :
    opDXProd k n (d₁ + d₂) = opDXProd k n d₁ * opDXProd k n d₂ := by
  unfold opDXProd
  simpa only [Finsupp.add_apply] using
    list_prod_map_pow_add (List.finRange n) (opDX k n)
      (fun i j ↦ by
        change opDX k n i * opDX k n j = opDX k n j * opDX k n i
        rw [opDX_eq, opDX_eq, opD_comm]) d₁ d₂

theorem opXProd_add (e₁ e₂ : Fin n →₀ ℕ) :
    opXProd k n (e₁ + e₂) = opXProd k n e₁ * opXProd k n e₂ := by
  unfold opXProd
  simpa only [Finsupp.add_apply] using
    list_prod_map_pow_add (List.finRange n) (opX k n)
      (fun i j ↦ by
        change opX k n i * opX k n j = opX k n j * opX k n i
        rw [← opVar_some, ← opVar_some, opVar_comm]) e₁ e₂

/-- Normal-form expansion in `k⟨S ∪ {g}⟩` isolating a single commuting generator `g`. -/
theorem exists_poly_in_comm_gen {S : Set (WeylGen n)} {g : WeylGen n}
    (hcomm : ∀ P ∈ weylSubalg k n S, weylGenOp k n g * P = P * weylGenOp k n g)
    {T : DiffOpRing k n} (hT : T ∈ weylSubalg k n (insert g S)) :
    ∃ c : ℕ →₀ DiffOpRing k n, (∀ d, c d ∈ weylSubalg k n S) ∧
      T = c.sum fun d a ↦ weylGenOp k n g ^ d * a := by
  classical
  have hsum_add : ∀ (a b : ℕ →₀ DiffOpRing k n),
      (a + b).sum (fun d x ↦ weylGenOp k n g ^ d * x) =
        (a.sum fun d x ↦ weylGenOp k n g ^ d * x) + (b.sum fun d x ↦ weylGenOp k n g ^ d * x) :=
    fun a b ↦ Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [mul_add])
  let Sub : Subalgebra k (DiffOpRing k n) :=
    { carrier := { P | ∃ c : ℕ →₀ DiffOpRing k n, (∀ d, c d ∈ weylSubalg k n S) ∧
        P = c.sum fun d a ↦ weylGenOp k n g ^ d * a }
      zero_mem' := ⟨0, fun _ ↦ (weylSubalg k n S).zero_mem, by simp⟩
      one_mem' := ⟨Finsupp.single 0 1, fun d ↦ by
        rw [Finsupp.single_apply]
        split_ifs
        · exact (weylSubalg k n S).one_mem
        · exact (weylSubalg k n S).zero_mem, by simp⟩
      add_mem' := by
        rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
        exact ⟨c₁ + c₂, fun d ↦ (weylSubalg k n S).add_mem (hc₁ d) (hc₂ d), (hsum_add c₁ c₂).symm⟩
      mul_mem' := by
        rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
        have hterm : ∀ (d₁ d₂ : ℕ) (a₁ a₂ : DiffOpRing k n),
            a₁ ∈ weylSubalg k n S → a₂ ∈ weylSubalg k n S →
            (weylGenOp k n g ^ d₁ * a₁) * (weylGenOp k n g ^ d₂ * a₂) =
              weylGenOp k n g ^ (d₁ + d₂) * (a₁ * a₂) := by
          intro d₁ d₂ a₁ a₂ ha₁ _
          have hc : a₁ * weylGenOp k n g ^ d₂ = weylGenOp k n g ^ d₂ * a₁ := by
            induction d₂ with
            | zero => simp
            | succ d₂ ih =>
              rw [pow_succ', ← mul_assoc, ← hcomm a₁ ha₁, mul_assoc, ih, ← mul_assoc]
          rw [mul_assoc, ← mul_assoc a₁, hc, pow_add]
          simp only [mul_assoc]
        induction c₁ using Finsupp.induction with
        | zero => exact ⟨0, fun _ ↦ (weylSubalg k n S).zero_mem, by simp⟩
        | single_add d₁ a₁ c₁ hd₁ ha₁ ih =>
          have ha₁S : a₁ ∈ weylSubalg k n S := by
            have := hc₁ d₁
            simpa [Finsupp.add_apply, Finsupp.notMem_support_iff.mp hd₁] using this
          have hc₁S : ∀ d, c₁ d ∈ weylSubalg k n S := by
            intro d
            by_cases h : d = d₁
            · subst h; rw [Finsupp.notMem_support_iff.mp hd₁]; exact (weylSubalg k n S).zero_mem
            · have := hc₁ d
              simpa [Finsupp.add_apply, Finsupp.single_apply, Ne.symm h] using this
          obtain ⟨c₃, hc₃S, hc₃⟩ := ih hc₁S
          let c₄ : ℕ →₀ DiffOpRing k n :=
            c₂.sum fun d₂ a₂ ↦ Finsupp.single (d₁ + d₂) (a₁ * a₂)
          have hc₄S : ∀ d, c₄ d ∈ weylSubalg k n S := by
            intro d
            unfold c₄
            rw [Finsupp.sum, finsupp_finset_sum_apply]
            refine (weylSubalg k n S).sum_mem fun d₂ _ ↦ ?_
            rw [Finsupp.single_apply]
            split_ifs
            · exact (weylSubalg k n S).mul_mem ha₁S (hc₂ d₂)
            · exact (weylSubalg k n S).zero_mem
          have hsing : ∀ (d : ℕ) (a : DiffOpRing k n),
              (Finsupp.single d a).sum (fun d a ↦ weylGenOp k n g ^ d * a) =
                weylGenOp k n g ^ d * a := fun d a ↦ Finsupp.sum_single_index (by simp)
          have hc₄ : (weylGenOp k n g ^ d₁ * a₁) *
              (c₂.sum fun d₂ a₂ ↦ weylGenOp k n g ^ d₂ * a₂) =
              c₄.sum fun d a ↦ weylGenOp k n g ^ d * a := by
            have hlin : ∀ (s : Finset ℕ) (f : ℕ → (ℕ →₀ DiffOpRing k n)),
                (∑ i ∈ s, f i).sum (fun d a ↦ weylGenOp k n g ^ d * a) =
                  ∑ i ∈ s, (f i).sum (fun d a ↦ weylGenOp k n g ^ d * a) := by
              intro s f
              induction s using Finset.induction with
              | empty => simp
              | insert x s hx ihs => rw [Finset.sum_insert hx, hsum_add, ihs, Finset.sum_insert hx]
            have hc₄_def : c₄ = ∑ d₂ ∈ c₂.support, Finsupp.single (d₁ + d₂) (a₁ * c₂ d₂) := rfl
            rw [hc₄_def, hlin, Finsupp.sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
            rw [hsing, hterm d₁ d₂ a₁ (c₂ d₂) ha₁S (hc₂ d₂)]
          refine ⟨c₄ + c₃, fun d ↦ (weylSubalg k n S).add_mem (hc₄S d) (hc₃S d), ?_⟩
          rw [hsum_add, hsing, add_mul, hc₄, hc₃, hsum_add]
      algebraMap_mem' := fun r ↦
        ⟨Finsupp.single 0 (algebraMap k _ r), fun d ↦ by
          rw [Finsupp.single_apply]
          split_ifs
          · exact (weylSubalg k n S).algebraMap_mem r
          · exact (weylSubalg k n S).zero_mem, by simp⟩ }
  have hle : weylSubalg k n (insert g S) ≤ Sub := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨h, hh, rfl⟩
    rcases Set.mem_insert_iff.mp hh with rfl | hS
    · refine ⟨Finsupp.single 1 1, fun d ↦ ?_, by simp⟩
      rw [Finsupp.single_apply]
      split_ifs
      · exact (weylSubalg k n S).one_mem
      · exact (weylSubalg k n S).zero_mem
    · refine ⟨Finsupp.single 0 (weylGenOp k n h), fun d ↦ ?_, by simp⟩
      rw [Finsupp.single_apply]
      split_ifs
      · exact weylGenOp_mem_weylSubalg k n hS
      · exact (weylSubalg k n S).zero_mem
  exact hle hT

/-- Any element of `k⟨S ∪ {∂_{x_i} | i ∈ I}⟩` (where `x_i ∉ S` for `i ∈ I`) expands as a
finite sum `∑ d, opDXProd d * T_d` with `T_d ∈ k⟨S⟩` and `d` supported on `I`
(used in `LM:basecase`). -/
theorem exists_expand_deriv_set {S : Set (WeylGen n)} (I : Finset (Fin n))
    (hdisj : ∀ i ∈ I, Sum.inl (some i) ∉ S)
    {T : DiffOpRing k n}
    (hT : T ∈ weylSubalg k n (S ∪ (fun i ↦ Sum.inr (some i)) '' (I : Set (Fin n)))) :
    ∃ c : (Fin n →₀ ℕ) →₀ DiffOpRing k n,
      (∀ d, c d ∈ weylSubalg k n S) ∧
      (∀ d ∈ c.support, ∀ i, i ∉ I → d i = 0) ∧
      T = c.sum fun d a ↦ opDXProd k n d * a := by
  classical
  induction I using Finset.induction generalizing T with
  | empty =>
    have hT' : T ∈ weylSubalg k n S := by simpa using hT
    refine ⟨Finsupp.single 0 T, fun d ↦ ?_, fun d hd i _ ↦ ?_, by simp⟩
    · rw [Finsupp.single_apply]
      split_ifs
      · exact hT'
      · exact (weylSubalg k n S).zero_mem
    · have h0 : d = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hd)
      simp [h0]
  | @insert j I hj ih =>
    have hdisjI : ∀ i ∈ I, Sum.inl (some i) ∉ S :=
      fun i hi ↦ hdisj i (Finset.mem_insert_of_mem hi)
    have hS_eq : S ∪ (fun i ↦ Sum.inr (some i)) '' ((insert j I : Finset (Fin n)) : Set (Fin n)) =
        insert (Sum.inr (some j)) (S ∪ (fun i ↦ Sum.inr (some i)) '' (I : Set (Fin n))) := by
      ext g
      simp only [Set.mem_union, Set.mem_image, Finset.mem_coe, Finset.mem_insert,
        Set.mem_insert_iff]
      constructor
      · rintro (h | ⟨x, rfl | hx, rfl⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨x, hx, rfl⟩)
      · rintro (rfl | h | ⟨x, hx, rfl⟩)
        · exact Or.inr ⟨j, Or.inl rfl, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, Or.inr hx, rfl⟩
    rw [hS_eq] at hT
    have hcomm : ∀ P ∈ weylSubalg k n (S ∪ (fun i ↦ Sum.inr (some i)) '' (I : Set (Fin n))),
        weylGenOp k n (Sum.inr (some j)) * P = P * weylGenOp k n (Sum.inr (some j)) := by
      intro P hP
      refine commute_opD_of_mem_weylSubalg k n ?_ hP
      rintro (h1 | ⟨i, _, h2⟩)
      · exact hdisj j (Finset.mem_insert_self j I) h1
      · exact Sum.inr_ne_inl h2
    obtain ⟨p, hpS, hp_eq⟩ := exists_poly_in_comm_gen k n hcomm hT
    choose ce hceS hce_supp hce_eq using fun e ↦ ih hdisjI (hpS e)
    let C : (Fin n →₀ ℕ) →₀ DiffOpRing k n :=
      ∑ e ∈ p.support, (ce e).sum fun d a ↦ Finsupp.single (Finsupp.single j e + d) a
    have hC_mem : ∀ d', C d' ∈ weylSubalg k n S := by
      intro d'
      unfold C
      rw [finsupp_finset_sum_apply]
      refine (weylSubalg k n S).sum_mem fun e _ ↦ ?_
      rw [Finsupp.sum, finsupp_finset_sum_apply]
      refine (weylSubalg k n S).sum_mem fun d _ ↦ ?_
      rw [Finsupp.single_apply]
      split_ifs
      · exact hceS e d
      · exact (weylSubalg k n S).zero_mem
    have hC_supp : ∀ d' ∈ C.support, ∀ i, i ∉ insert j I → d' i = 0 := by
      intro d' hd' i hi
      rw [Finsupp.mem_support_iff] at hd'
      unfold C at hd'
      rw [finsupp_finset_sum_apply] at hd'
      obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd'
      rw [Finsupp.sum, finsupp_finset_sum_apply] at he
      obtain ⟨d, hd, hde⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
      rw [Finsupp.single_apply] at hde
      by_cases heq : Finsupp.single j e + d = d'
      · have hji : j ≠ i := fun h ↦ hi (h ▸ Finset.mem_insert_self j I)
        rw [← heq, Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hji),
          hce_supp e d hd i (fun h ↦ hi (Finset.mem_insert_of_mem h)), zero_add]
      · simp [heq] at hde
    have hsum_add_dx : ∀ (a b : (Fin n →₀ ℕ) →₀ DiffOpRing k n),
        (a + b).sum (fun d x ↦ opDXProd k n d * x) =
          (a.sum fun d x ↦ opDXProd k n d * x) + (b.sum fun d x ↦ opDXProd k n d * x) :=
      fun a b ↦ Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [mul_add])
    have hsum_lin_nat : ∀ (s : Finset ℕ) (f : ℕ → ((Fin n →₀ ℕ) →₀ DiffOpRing k n)),
        (∑ x ∈ s, f x).sum (fun d a ↦ opDXProd k n d * a) =
          ∑ x ∈ s, (f x).sum (fun d a ↦ opDXProd k n d * a) := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | insert x s hx ihs => rw [Finset.sum_insert hx, hsum_add_dx, ihs, Finset.sum_insert hx]
    have hsum_lin_fin : ∀ (s : Finset (Fin n →₀ ℕ))
        (f : (Fin n →₀ ℕ) → ((Fin n →₀ ℕ) →₀ DiffOpRing k n)),
        (∑ x ∈ s, f x).sum (fun d a ↦ opDXProd k n d * a) =
          ∑ x ∈ s, (f x).sum (fun d a ↦ opDXProd k n d * a) := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | insert x s hx ihs => rw [Finset.sum_insert hx, hsum_add_dx, ihs, Finset.sum_insert hx]
    refine ⟨C, hC_mem, hC_supp, ?_⟩
    rw [hp_eq]
    unfold C
    rw [hsum_lin_nat, Finsupp.sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hinner : ((ce e).sum fun d a ↦ Finsupp.single (Finsupp.single j e + d) a) =
        ∑ d ∈ (ce e).support, Finsupp.single (Finsupp.single j e + d) (ce e d) := rfl
    rw [hce_eq e, hinner, hsum_lin_fin, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finsupp.sum_single_index (by simp), opDXProd_add, opDXProd_single, mul_assoc,
      weylGenOp_inr, opDX_eq]

/-- Any element of `k⟨S ∪ {x_j | j ∈ J}⟩` (where `∂_{x_j} ∉ S` for `j ∈ J`) expands as a
finite sum `∑ e, L_e * opXProd e` with `L_e ∈ k⟨S⟩` and `e` supported on `J`
(used in `LM:basecase`). -/
theorem exists_expand_var_set {S : Set (WeylGen n)} (J : Finset (Fin n))
    (hdisj : ∀ j ∈ J, Sum.inr (some j) ∉ S)
    {T : DiffOpRing k n}
    (hT : T ∈ weylSubalg k n (S ∪ (fun j ↦ Sum.inl (some j)) '' (J : Set (Fin n)))) :
    ∃ c : (Fin n →₀ ℕ) →₀ DiffOpRing k n,
      (∀ e, c e ∈ weylSubalg k n S) ∧
      (∀ e ∈ c.support, ∀ j, j ∉ J → e j = 0) ∧
      T = c.sum fun e a ↦ a * opXProd k n e := by
  classical
  induction J using Finset.induction generalizing T with
  | empty =>
    have hT' : T ∈ weylSubalg k n S := by simpa using hT
    refine ⟨Finsupp.single 0 T, fun e ↦ ?_, fun e he j _ ↦ ?_, by simp⟩
    · rw [Finsupp.single_apply]
      split_ifs
      · exact hT'
      · exact (weylSubalg k n S).zero_mem
    · have h0 : e = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset he)
      simp [h0]
  | @insert j J hj ih =>
    have hdisjJ : ∀ i ∈ J, Sum.inr (some i) ∉ S :=
      fun i hi ↦ hdisj i (Finset.mem_insert_of_mem hi)
    have hS_eq : S ∪ (fun i ↦ Sum.inl (some i)) '' ((insert j J : Finset (Fin n)) : Set (Fin n)) =
        insert (Sum.inl (some j)) (S ∪ (fun i ↦ Sum.inl (some i)) '' (J : Set (Fin n))) := by
      ext g
      simp only [Set.mem_union, Set.mem_image, Finset.mem_coe, Finset.mem_insert,
        Set.mem_insert_iff]
      constructor
      · rintro (h | ⟨x, rfl | hx, rfl⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨x, hx, rfl⟩)
      · rintro (rfl | h | ⟨x, hx, rfl⟩)
        · exact Or.inr ⟨j, Or.inl rfl, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, Or.inr hx, rfl⟩
    rw [hS_eq] at hT
    have hcomm : ∀ P ∈ weylSubalg k n (S ∪ (fun i ↦ Sum.inl (some i)) '' (J : Set (Fin n))),
        weylGenOp k n (Sum.inl (some j)) * P = P * weylGenOp k n (Sum.inl (some j)) := by
      intro P hP
      refine commute_opVar_of_mem_weylSubalg k n ?_ hP
      rintro (h1 | ⟨i, _, h2⟩)
      · exact hdisj j (Finset.mem_insert_self j J) h1
      · exact Sum.inl_ne_inr h2
    obtain ⟨p, hpS, hp_eq⟩ := exists_poly_in_comm_gen k n hcomm hT
    choose ce hceS hce_supp hce_eq using fun m ↦ ih hdisjJ (hpS m)
    let C : (Fin n →₀ ℕ) →₀ DiffOpRing k n :=
      ∑ m ∈ p.support, (ce m).sum fun e a ↦ Finsupp.single (Finsupp.single j m + e) a
    have hC_mem : ∀ e', C e' ∈ weylSubalg k n S := by
      intro e'
      unfold C
      rw [finsupp_finset_sum_apply]
      refine (weylSubalg k n S).sum_mem fun m _ ↦ ?_
      rw [Finsupp.sum, finsupp_finset_sum_apply]
      refine (weylSubalg k n S).sum_mem fun e _ ↦ ?_
      rw [Finsupp.single_apply]
      split_ifs
      · exact hceS m e
      · exact (weylSubalg k n S).zero_mem
    have hC_supp : ∀ e' ∈ C.support, ∀ i, i ∉ insert j J → e' i = 0 := by
      intro e' he' i hi
      rw [Finsupp.mem_support_iff] at he'
      unfold C at he'
      rw [finsupp_finset_sum_apply] at he'
      obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero he'
      rw [Finsupp.sum, finsupp_finset_sum_apply] at hm
      obtain ⟨e, he, hme⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      rw [Finsupp.single_apply] at hme
      by_cases heq : Finsupp.single j m + e = e'
      · have hji : j ≠ i := fun h ↦ hi (h ▸ Finset.mem_insert_self j J)
        rw [← heq, Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hji),
          hce_supp m e he i (fun h ↦ hi (Finset.mem_insert_of_mem h)), zero_add]
      · simp [heq] at hme
    have hsum_add_x : ∀ (a b : (Fin n →₀ ℕ) →₀ DiffOpRing k n),
        (a + b).sum (fun e x ↦ x * opXProd k n e) =
          (a.sum fun e x ↦ x * opXProd k n e) + (b.sum fun e x ↦ x * opXProd k n e) :=
      fun a b ↦ Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [add_mul])
    have hsum_lin_nat : ∀ (s : Finset ℕ) (f : ℕ → ((Fin n →₀ ℕ) →₀ DiffOpRing k n)),
        (∑ x ∈ s, f x).sum (fun e a ↦ a * opXProd k n e) =
          ∑ x ∈ s, (f x).sum (fun e a ↦ a * opXProd k n e) := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | insert x s hx ihs => rw [Finset.sum_insert hx, hsum_add_x, ihs, Finset.sum_insert hx]
    have hsum_lin_fin : ∀ (s : Finset (Fin n →₀ ℕ))
        (f : (Fin n →₀ ℕ) → ((Fin n →₀ ℕ) →₀ DiffOpRing k n)),
        (∑ x ∈ s, f x).sum (fun e a ↦ a * opXProd k n e) =
          ∑ x ∈ s, (f x).sum (fun e a ↦ a * opXProd k n e) := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | insert x s hx ihs => rw [Finset.sum_insert hx, hsum_add_x, ihs, Finset.sum_insert hx]
    refine ⟨C, hC_mem, hC_supp, ?_⟩
    rw [hp_eq]
    unfold C
    rw [hsum_lin_nat, Finsupp.sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hinner : ((ce m).sum fun e a ↦ Finsupp.single (Finsupp.single j m + e) a) =
        ∑ e ∈ (ce m).support, Finsupp.single (Finsupp.single j m + e) (ce m e) := rfl
    rw [hce_eq m, hinner, hsum_lin_fin, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finsupp.sum_single_index (by simp), opXProd_add, opXProd_single]
    have hcomm_pow : weylGenOp k n (Sum.inl (some j)) ^ m * ce m e =
        ce m e * weylGenOp k n (Sum.inl (some j)) ^ m := by
      have hc1 : Commute (weylGenOp k n (Sum.inl (some j))) (ce m e) :=
        hcomm (ce m e) (weylSubalg_mono k n Set.subset_union_left (hceS m e))
      exact hc1.pow_left m
    rw [← mul_assoc, hcomm_pow, mul_assoc, weylGenOp_inl, opVar_some]

end WeylAlgebra

end Papers.arxiv_2101_06576
