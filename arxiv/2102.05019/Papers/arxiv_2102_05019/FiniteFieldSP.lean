module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Fleming, Mika Göös, Russell
   Impagliazzo, Toniann Pitassi, Robert Robere, Li-Yang Tan, Avi Wigderson, "On the Power and
   Limitations of Branch and Cut", arXiv:2102.05019, https://arxiv.org/abs/2102.05019. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05019.StabbingToCP
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quasipolynomial Facelike SP and Cutting Planes Upper Bounds for Finite-Field Linear Systems

This module formalizes Section 4 (`SPUpperBound.tex`) and Theorem 2 (`thm:linear-equations`,
`intro.tex:157-159`) of `arXiv:2102.05019` for linear systems over an arbitrary finite field `F`
of cardinality `q = Fintype.card F` (covering both prime fields `𝔽_p` and prime-power fields
`𝔽_{p^r}`).

## Main definitions

* `LinEq`, `LinEq.width`, `LinEq.Holds`, `LinEqSystem`, `LinEqSystem.Satisfiable`: linear
  equations and systems over a finite field `F`.
* `linEqSystemCNF`: width-preserving one-hot CNF encoding of a finite-field linear system on
  `n * q` Boolean variables (`SPUpperBound.tex:5-7`).

## Main results

* `not_satisfiable_linEqSystemCNF`: unsatisfiability of `S` transfers to `linEqSystemCNF S`.
* `facelikeSP_finite_field_linear_system`: **Theorem `thm:SP_gaussian_elim`
  (`SPUpperBound.tex:9-12`)** — every unsatisfiable width-`d` system of `m` linear equations over
  `F` (`q = |F|`) admits a Facelike Stabbing Planes refutation of leaf count at most
  `2 * (m * d * q^2 + 1) ^ (2 * (Nat.log 2 m + 1) + 1) * q ^ d`.
* `cp_refutation_finite_field_linear_system`: **Theorem 2 (`thm:linear-equations`,
  `intro.tex:157-159`, `SPUpperBound.tex:67-71`)** — combining
  `facelikeSP_finite_field_linear_system` with `cp_equiv_facelikeSP_cnf` yields a quasipolynomial
  Cutting Planes refutation.
-/

public section

namespace Papers.arxiv_2102_05019

open Cslib Cslib.Logic.PL Finset

/-! ### Finite-Field Linear Equations and One-Hot CNF Encoding -/

/-- A linear equation `∑ j, coeff j * z j = rhs` in `n` variables over a field `F`. -/
@[ext]
structure LinEq (F : Type*) (n : ℕ) where
  /-- Coefficient vector `a ∈ F^n`. -/
  coeff : Fin n → F
  /-- Right-hand side `b ∈ F`. -/
  rhs : F

namespace LinEq

/-- Support (set of variables with nonzero coefficient) of a linear equation. -/
@[expose] def support {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (e : LinEq F n) :
    Finset (Fin n) :=
  Finset.univ.filter fun j => e.coeff j ≠ 0

/-- Width of a linear equation (`SPUpperBound.tex:5`): number of variables with nonzero
coefficient. -/
@[expose] def width {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (e : LinEq F n) : ℕ :=
  e.support.card

/-- Satisfaction of a linear equation by an assignment `z : Fin n → F`. -/
@[expose] def Holds {F : Type*} [Semiring F] {n : ℕ} (e : LinEq F n) (z : Fin n → F) : Prop :=
  (∑ j : Fin n, e.coeff j * z j) = e.rhs

end LinEq

/-- A finite system of linear equations in `n` variables over `F`. -/
abbrev LinEqSystem (F : Type*) (n : ℕ) := List (LinEq F n)

/-- Satisfiability of a finite-field linear system over `F`. -/
@[expose] def LinEqSystem.Satisfiable {F : Type*} [Semiring F] {n : ℕ}
    (S : LinEqSystem F n) : Prop :=
  ∃ z : Fin n → F, ∀ e ∈ S, e.Holds z

/-- Canonical variable bijection `Fin n × F ≃ Fin (n * Fintype.card F)`. -/
noncomputable def oneHotEquiv (F : Type*) [Fintype F] (n : ℕ) :
    Fin n × F ≃ Fin (n * Fintype.card F) :=
  (Equiv.prodCongr (Equiv.refl (Fin n)) (Fintype.equivFin F)).trans finProdFinEquiv

/-- One-hot "at least one value" clause `⋁_{a ∈ F} x_{j, a}` for variable `j`. -/
noncomputable def oneHotSomeClause (F : Type*) [Fintype F] {n : ℕ} (j : Fin n) :
    Clause (Fin (n * Fintype.card F)) :=
  (Finset.univ : Finset F).toList.map fun a => (oneHotEquiv F n (j, a), true)

/-- One-hot "at most one value" clause `¬x_{j, a} ∨ ¬x_{j, b}` for `a ≠ b`. -/
noncomputable def oneHotUniqueClause (F : Type*) [Fintype F] {n : ℕ} (j : Fin n) (a b : F) :
    Clause (Fin (n * Fintype.card F)) :=
  [(oneHotEquiv F n (j, a), false), (oneHotEquiv F n (j, b), false)]

section FiniteFieldEncoding

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Falsifying-assignment clauses for a single linear equation `e`: for each assignment
`v : e.support → F` failing `∑ j ∈ e.support, e.coeff j * v j = e.rhs`, include the width-`≤ d`
clause `⋁_{j ∈ e.support} ¬x_{j, v j}`. -/
noncomputable def linEqClauses {n : ℕ} (e : LinEq F n) : CNF (Fin (n * Fintype.card F)) :=
  let bad : Finset (e.support → F) :=
    Finset.univ.filter fun v => (∑ j : e.support, e.coeff j.1 * v j) ≠ e.rhs
  bad.toList.map fun v =>
    e.support.attach.toList.map fun j => (oneHotEquiv F n (j.1, v j), false)

/-- One-hot CNF encoding of a finite-field linear system `S` (`SPUpperBound.tex:5-7`): one-hot
domain clauses for every variable together with the falsifying-tuple clauses for every equation. -/
noncomputable def linEqSystemCNF {n : ℕ} (S : LinEqSystem F n) :
    CNF (Fin (n * Fintype.card F)) :=
  ((List.finRange n).map (oneHotSomeClause F)) ++
  ((List.finRange n).flatMap fun j =>
    (Finset.univ : Finset F).toList.flatMap fun a =>
      ((Finset.univ : Finset F).toList.filter (· ≠ a)).map fun b =>
        oneHotUniqueClause F j a b) ++
  S.flatMap linEqClauses

/-- Every unsatisfiable finite-field linear system produces an unsatisfiable one-hot CNF. -/
theorem not_satisfiable_linEqSystemCNF {n : ℕ} {S : LinEqSystem F n}
    (hunsat : ¬ S.Satisfiable) : ¬ (linEqSystemCNF S).Satisfiable := by
  rintro ⟨σ, hσ⟩
  have hall := (CNF.eval_eq_true_iff _ _).1 hσ
  have hsome : ∀ j : Fin n, ∃ a : F, σ (oneHotEquiv F n (j, a)) = true := by
    intro j
    have hc : oneHotSomeClause F j ∈ linEqSystemCNF S :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange j)))
    obtain ⟨l, hl, hlt⟩ := (Clause.eval_eq_true_iff _ _).1 (hall _ hc)
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hl
    exact ⟨a, by simpa [Literal.eval] using hlt⟩
  choose z hz using hsome
  have huniq : ∀ j : Fin n, ∀ a : F, σ (oneHotEquiv F n (j, a)) = true → a = z j := by
    intro j a ha
    by_contra hne
    have hc : oneHotUniqueClause F j (z j) a ∈ linEqSystemCNF S := by
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      rw [List.mem_flatMap]
      refine ⟨j, List.mem_finRange j, List.mem_flatMap.2
        ⟨z j, Finset.mem_toList.2 (Finset.mem_univ _), ?_⟩⟩
      refine List.mem_map.2 ⟨a, List.mem_filter.2
        ⟨Finset.mem_toList.2 (Finset.mem_univ _), by simp [hne]⟩, rfl⟩
    have hev := hall _ hc
    simp [oneHotUniqueClause, hz j, ha] at hev
  apply hunsat
  refine ⟨z, fun e he => ?_⟩
  rw [LinEq.Holds]
  by_contra hne
  let v : e.support → F := fun j => z j.1
  have hv_bad : (∑ j : e.support, e.coeff j.1 * v j) ≠ e.rhs := by
    intro heq
    apply hne
    rw [← heq]
    calc ∑ j : Fin n, e.coeff j * z j
        = ∑ j ∈ e.support, e.coeff j * z j := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
          have h0 : e.coeff j = 0 := by simpa [LinEq.support] using hj
          simp [h0]
      _ = ∑ j : e.support, e.coeff j.1 * v j := (Finset.sum_attach e.support _).symm
  have hc : (e.support.attach.toList.map fun j => (oneHotEquiv F n (j.1, v j), false)) ∈
      linEqSystemCNF S := by
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, ?_⟩)
    rw [linEqClauses, List.mem_map]
    exact ⟨v, Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv_bad⟩), rfl⟩
  obtain ⟨l, hl, hlt⟩ := (Clause.eval_eq_true_iff _ _).1 (hall _ hc)
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hl
  have := hz j.1
  simp [v, this] at hlt

/-! ### Dual Witness Extraction Over `F` and Prime-Field Projection to `ZMod (ringChar F)` -/

omit [Fintype F] [DecidableEq F] in
/-- Unsatisfiability of a linear system over a field `F` is witnessed by multipliers
`α : Fin S.length → F` such that `∑ i, α i * S[i].coeff j = 0` for all `j` and
`∑ i, α i * S[i].rhs ≠ 0`. -/
private theorem exists_dual_witness_field {n : ℕ} {S : LinEqSystem F n}
    (hunsat : ¬ S.Satisfiable) :
    ∃ α : Fin S.length → F,
      (∀ j : Fin n, ∑ i : Fin S.length, α i * S[i].coeff j = 0) ∧
      ∑ i : Fin S.length, α i * S[i].rhs ≠ 0 := by
  classical
  let A : (Fin n → F) →ₗ[F] (Fin S.length → F) :=
    { toFun := fun z i => ∑ j : Fin n, S[i].coeff j * z j
      map_add' := fun z₁ z₂ => by
        funext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c z => by
        funext i; simp [Finset.mul_sum, mul_left_comm] }
  let b : Fin S.length → F := fun i => S[i].rhs
  have hb_notMem : b ∉ LinearMap.range A := by
    rintro ⟨z, hz⟩
    apply hunsat
    refine ⟨z, fun e he => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact congr_fun hz ⟨i, hi⟩
  -- Build a linear functional `φ : (Fin S.length → F) →ₗ[F] F` vanishing on `range A`, `φ b ≠ 0`.
  obtain ⟨φ, hφ_ker, hφ_b⟩ :
      ∃ φ : (Fin S.length → F) →ₗ[F] F,
        (∀ x ∈ LinearMap.range A, φ x = 0) ∧ φ b ≠ 0 := by
    have hq_ne : Submodule.Quotient.mk (p := LinearMap.range A) b ≠ 0 := by
      rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual F ((Fin S.length → F) ⧸ LinearMap.range A),
        ψ (Submodule.Quotient.mk b) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hq_ne (LinearMap.SeparatingLeft.eval (R := F) _ hall)
    refine ⟨ψ.comp (LinearMap.range A).mkQ, fun x hx => ?_, hψ⟩
    simp [(Submodule.Quotient.mk_eq_zero _).2 hx]
  let α : Fin S.length → F := fun i => φ (Pi.single i 1)
  have hφ_eq : ∀ v : Fin S.length → F, φ v = ∑ i : Fin S.length, α i * v i := by
    intro v
    have hv : v = ∑ i : Fin S.length, v i • Pi.single i (1 : F) := by
      funext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨α, fun j => ?_, ?_⟩
  · have h0 := hφ_ker (A (Pi.single j 1)) ⟨Pi.single j 1, rfl⟩
    rw [hφ_eq] at h0
    convert h0 using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp [A, Pi.single_apply]
  · rw [← hφ_eq b]
    exact hφ_b

end FiniteFieldEncoding

@[instance_reducible]
private noncomputable def zmodAlg (F : Type*) [Field F] :
    Algebra (ZMod (ringChar F)) F :=
  RingHom.toAlgebra (ZMod.castHom (dvd_refl (ringChar F)) F)

/-- Every nonzero element `δ` of a finite field `F` of characteristic `p = ringChar F` admits an
`𝔽_p`-linear functional `μ : F →ₗ[ZMod p] ZMod p` with `μ δ ≠ 0`. -/
private theorem exists_primeField_functional (F : Type*) [Field F] [Finite F]
    {δ : F} (hδ : δ ≠ 0) :
    ∃ μ : F →+ ZMod (ringChar F), μ δ ≠ 0 := by
  let p := ringChar F
  have _ : Fintype F := Fintype.ofFinite F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let _ : Algebra (ZMod p) F := zmodAlg F
  have hex : ∃ μ : F →ₗ[ZMod p] ZMod p, μ δ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hδ (LinearMap.SeparatingLeft.eval (R := ZMod p) (M := F) δ hall)
  obtain ⟨μ, hμ⟩ := hex
  exact ⟨μ.toAddMonoidHom, hμ⟩

section FiniteFieldSPProof

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ### Facelike SP Primitives: Value Queries, One-Hot Branching, and Recursion -/

/-- Any linear form `I` with `0 ≤ evalReal I x ≤ U` on `polyOfSystem Γ` can be branched on all
integer values `0, 1, ..., U` using `U + 1` leaves via facelike queries, so that at leaf `k`,
`evalReal I x = k` holds on the leaf polytope. -/
private theorem facelike_branch_range {N : ℕ} (a : Fin N →₀ ℤ) :
    ∀ (U : ℕ) (b₀ : ℤ) (Γ : List (Ineq (Fin N))) (B : ℕ),
      (∀ x ∈ polyOfSystem Γ,
        (b₀ : ℝ) ≤ evalReal ⟨a, 0⟩ x ∧ evalReal ⟨a, 0⟩ x ≤ (b₀ : ℝ) + (U : ℝ)) →
      (∀ (k : ℕ), k ≤ U → ∀ Δ : List (Ineq (Fin N)),
        polyOfSystem Δ ⊆ polyOfSystem Γ →
        (∀ x ∈ polyOfSystem Δ, evalReal ⟨a, 0⟩ x = (b₀ : ℝ) + (k : ℝ)) →
        ∃ T_k : SPTree N, T_k.IsRefutation Δ ∧ T_k.IsFacelike Δ ∧ T_k.leafCount ≤ B) →
      ∃ T : SPTree N, T.IsRefutation Γ ∧ T.IsFacelike Γ ∧ T.leafCount ≤ (U + 1) * B := by
  intro U
  induction U with
  | zero =>
    intro b₀ Γ B hbounds hleaf
    obtain ⟨T₀, hT₀ref, hT₀face, hT₀len⟩ := hleaf 0 le_rfl Γ (Set.Subset.refl _) fun x hx => by
      have h := hbounds x hx
      simp only [Nat.cast_zero, add_zero] at h ⊢
      exact le_antisymm h.2 h.1
    exact ⟨T₀, hT₀ref, hT₀face, by simpa using hT₀len⟩
  | succ U ih =>
    intro b₀ Γ B hbounds hleaf
    let q : Ineq (Fin N) := ⟨a, b₀ + 1⟩
    have hface_q : SPTree.IsFacelikeQuery (polyOfSystem Γ) q := by
      left; right
      refine ⟨fun i => (a i : ℝ), (b₀ : ℝ), fun x hx => (hbounds x hx).1, ?_⟩
      ext x
      simp only [Set.mem_inter_iff, mem_halfspaceOfIneq, holdsReal_intNeg_iff,
        Set.mem_ofPred_eq, q, evalReal_eq_sum, Int.cast_add, Int.cast_one]
      refine and_congr_right fun hx => ?_
      have hlo := (hbounds x hx).1
      simp only [evalReal_eq_sum] at hlo
      constructor <;> intro h <;> linarith
    obtain ⟨T₀, hT₀ref, hT₀face, hT₀len⟩ := hleaf 0 (Nat.zero_le _) (intNeg q :: Γ)
      (by rw [polyOfSystem_cons]; exact Set.inter_subset_left) fun x hx => by
        rw [polyOfSystem_cons] at hx
        have hlo := (hbounds x hx.1).1
        have hhi := (holdsReal_intNeg_iff q x).1 hx.2
        simp only [q, evalReal_eq_sum, Int.cast_add, Int.cast_one, Nat.cast_zero,
          add_zero] at hlo hhi ⊢
        linarith
    have hbounds' : ∀ x ∈ polyOfSystem (q :: Γ),
        ((b₀ + 1 : ℤ) : ℝ) ≤ evalReal ⟨a, 0⟩ x ∧
        evalReal ⟨a, 0⟩ x ≤ ((b₀ + 1 : ℤ) : ℝ) + (U : ℝ) := by
      intro x hx
      rw [polyOfSystem_cons] at hx
      have h1 := (hbounds x hx.1).2
      have h2 : ((b₀ + 1 : ℤ) : ℝ) ≤ evalReal ⟨a, 0⟩ x := by
        simpa [mem_halfspaceOfIneq, holdsReal_iff, evalReal_eq_sum, q] using hx.2
      push_cast at h1 h2 ⊢
      exact ⟨h2, by linarith⟩
    have hleaf' : ∀ k ≤ U, ∀ Δ : List (Ineq (Fin N)),
        polyOfSystem Δ ⊆ polyOfSystem (q :: Γ) →
        (∀ x ∈ polyOfSystem Δ, evalReal ⟨a, 0⟩ x = ((b₀ + 1 : ℤ) : ℝ) + (k : ℝ)) →
        ∃ T_k : SPTree N, T_k.IsRefutation Δ ∧ T_k.IsFacelike Δ ∧ T_k.leafCount ≤ B := by
      intro k hk Δ hΔsub hΔeq
      refine hleaf (k + 1) (Nat.succ_le_succ hk) Δ
        (hΔsub.trans (by rw [polyOfSystem_cons]; exact Set.inter_subset_left)) fun x hx => ?_
      have h := hΔeq x hx
      push_cast at h ⊢
      linarith
    obtain ⟨T_rest, hrest_ref, hrest_face, hrest_len⟩ := ih (b₀ + 1) (q :: Γ) B hbounds' hleaf'
    refine ⟨.branch q T₀ T_rest, ⟨hT₀ref, hrest_ref⟩, ⟨hface_q, hT₀face, hrest_face⟩, ?_⟩
    simp only [SPTree.leafCount_branch]
    calc T₀.leafCount + T_rest.leafCount ≤ B + (U + 1) * B := Nat.add_le_add hT₀len hrest_len
      _ = (U + 2) * B := by ring

omit [Field F] in
/-- Facelike branching on the one-hot value of a single field variable `j : Fin n` over a finite
list `vals : List F` (given that `x_{j, a} = 0` for all `a ∉ vals`, `0 ≤ x_{j, a} ≤ 1`,
`∑_{a ∈ vals} x_{j, a} ≥ 1`, and `x_{j, a} + x_{j, b} ≤ 1` for `a ≠ b`), taking at most
`vals.length` leaves (each leaf fixing `x_{j, a} = 1` for a single `a ∈ vals` and `x_{j, b} = 0`
for all `b ≠ a`). -/
private theorem facelike_branch_oneHot {n : ℕ} (j : Fin n) :
    ∀ (vals : List F), vals ≠ [] → vals.Nodup →
      ∀ (Γ : List (Ineq (Fin (n * Fintype.card F)))) (B : ℕ),
      (∀ x ∈ polyOfSystem Γ,
        (∀ a : F, 0 ≤ x (oneHotEquiv F n (j, a)) ∧ x (oneHotEquiv F n (j, a)) ≤ 1) ∧
        (∀ a : F, a ∉ vals → x (oneHotEquiv F n (j, a)) = 0) ∧
        (1 ≤ ∑ a ∈ vals.toFinset, x (oneHotEquiv F n (j, a))) ∧
        (∀ a b : F, a ≠ b → x (oneHotEquiv F n (j, a)) + x (oneHotEquiv F n (j, b)) ≤ 1)) →
      (∀ a ∈ vals, ∀ Δ : List (Ineq (Fin (n * Fintype.card F))),
        polyOfSystem Δ ⊆ polyOfSystem Γ →
        (∀ x ∈ polyOfSystem Δ,
          x (oneHotEquiv F n (j, a)) = 1 ∧
          ∀ b : F, b ≠ a → x (oneHotEquiv F n (j, b)) = 0) →
        ∃ T_a : SPTree (n * Fintype.card F),
          T_a.IsRefutation Δ ∧ T_a.IsFacelike Δ ∧ T_a.leafCount ≤ B) →
      ∃ T : SPTree (n * Fintype.card F),
        T.IsRefutation Γ ∧ T.IsFacelike Γ ∧ T.leafCount ≤ vals.length * B := by
  intro vals
  induction vals with
  | nil => intro hne; exact absurd rfl hne
  | cons a rest ih =>
    intro _ hnodup Γ B hinv hleaf
    have ha_notMem : a ∉ rest := (List.nodup_cons.1 hnodup).1
    have hrest_nodup : rest.Nodup := (List.nodup_cons.1 hnodup).2
    cases rest with
    | nil =>
      obtain ⟨T_a, hTaref, hTaface, hTalen⟩ := hleaf a List.mem_cons_self Γ (Set.Subset.refl _)
        fun x hx => by
          obtain ⟨hbox, hout, hsum, -⟩ := hinv x hx
          simp only [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert
            (Finset.notMem_empty _), Finset.sum_empty, add_zero] at hsum
          have ha1 : x (oneHotEquiv F n (j, a)) = 1 := le_antisymm (hbox a).2 hsum
          refine ⟨ha1, fun b hb => hout b (by simp [hb])⟩
      exact ⟨T_a, hTaref, hTaface, by simpa using hTalen⟩
    | cons a₂ rest' =>
      let q : Ineq (Fin (n * Fintype.card F)) := ⟨Finsupp.single (oneHotEquiv F n (j, a)) 1, 1⟩
      -- `x_{j,a} ≤ 0` cuts out the face `x_{j,a} = 0` since `x_{j,a} ≥ 0` on `polyOfSystem Γ`.
      have hface_q : SPTree.IsFacelikeQuery (polyOfSystem Γ) q := by
        left; right
        refine ⟨fun v => (q.coeff v : ℝ), 0, fun x hx => ?_, ?_⟩
        · have h0 := ((hinv x hx).1 a).1
          simp only [q, Finsupp.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero]
          rw [Finset.sum_eq_single (oneHotEquiv F n (j, a))]
          · simpa using h0
          · intro v _ hv; simp [hv.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · ext x
          simp only [Set.mem_inter_iff, mem_halfspaceOfIneq, holdsReal_intNeg_iff,
            Set.mem_ofPred_eq, evalReal_eq_sum, q, Int.cast_one, sub_self, Finsupp.single_apply]
          refine and_congr_right fun hx => ?_
          have h0 := ((hinv x hx).1 a).1
          have hsum : ∑ v : Fin (n * Fintype.card F),
              ((if oneHotEquiv F n (j, a) = v then (1 : ℤ) else 0) : ℝ) * x v =
              x (oneHotEquiv F n (j, a)) := by
            rw [Finset.sum_eq_single (oneHotEquiv F n (j, a))]
            · simp
            · intro v _ hv; simp [hv.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          simp only [Int.cast_ite, Int.cast_one, Int.cast_zero] at hsum ⊢
          rw [hsum]
          constructor <;> intro h <;> linarith
      -- Right branch (`x_{j,a} ≥ 1`): forces `x_{j,a} = 1` and `x_{j,b} = 0` for all `b ≠ a`.
      obtain ⟨T_a, hTaref, hTaface, hTalen⟩ := hleaf a List.mem_cons_self (q :: Γ)
        (by rw [polyOfSystem_cons]; exact Set.inter_subset_left) fun x hx => by
          rw [polyOfSystem_cons] at hx
          obtain ⟨hbox, -, -, hpair⟩ := hinv x hx.1
          have hge1 : 1 ≤ x (oneHotEquiv F n (j, a)) := by
            have hq := hx.2
            simp only [mem_halfspaceOfIneq, holdsReal_iff, evalReal_eq_sum, q, Int.cast_one,
              Finsupp.single_apply] at hq
            rw [Finset.sum_eq_single (oneHotEquiv F n (j, a))] at hq
            · simpa using hq
            · intro v _ hv; simp [hv.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          have ha1 : x (oneHotEquiv F n (j, a)) = 1 := le_antisymm (hbox a).2 hge1
          refine ⟨ha1, fun b hb => ?_⟩
          have hle := hpair a b hb.symm
          have hb0 := (hbox b).1
          linarith
      -- Left branch (`x_{j,a} ≤ 0`): forces `x_{j,a} = 0`, recurse on `a₂ :: rest'`.
      have hinv_rest : ∀ x ∈ polyOfSystem (intNeg q :: Γ),
          (∀ b : F, 0 ≤ x (oneHotEquiv F n (j, b)) ∧ x (oneHotEquiv F n (j, b)) ≤ 1) ∧
          (∀ b : F, b ∉ (a₂ :: rest') → x (oneHotEquiv F n (j, b)) = 0) ∧
          (1 ≤ ∑ b ∈ (a₂ :: rest').toFinset, x (oneHotEquiv F n (j, b))) ∧
          (∀ b c : F, b ≠ c →
            x (oneHotEquiv F n (j, b)) + x (oneHotEquiv F n (j, c)) ≤ 1) := by
        intro x hx
        rw [polyOfSystem_cons] at hx
        obtain ⟨hbox, hout, hsum, hpair⟩ := hinv x hx.1
        have ha0 : x (oneHotEquiv F n (j, a)) = 0 := by
          have hle0 := (holdsReal_intNeg_iff q x).1 hx.2
          simp only [evalReal_eq_sum, q, Int.cast_one, sub_self, Finsupp.single_apply] at hle0
          rw [Finset.sum_eq_single (oneHotEquiv F n (j, a))] at hle0
          · have h0 := (hbox a).1; simp only [↓reduceIte, Int.cast_one, one_mul] at hle0; linarith
          · intro v _ hv; simp [hv.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        refine ⟨hbox, fun b hb => ?_, ?_, hpair⟩
        · by_cases hba : b = a
          · subst hba; exact ha0
          · exact hout b (by simp [hba, hb])
        · rw [List.toFinset_cons, Finset.sum_insert (by simpa using ha_notMem), ha0, zero_add]
            at hsum
          exact hsum
      obtain ⟨T_rest, hrest_ref, hrest_face, hrest_len⟩ :=
        ih (List.cons_ne_nil a₂ rest') hrest_nodup (intNeg q :: Γ) B hinv_rest
          (fun b hb Δ hΔsub hΔeq => hleaf b (List.mem_cons_of_mem a hb) Δ
            (hΔsub.trans (by rw [polyOfSystem_cons]; exact Set.inter_subset_left)) hΔeq)
      refine ⟨.branch q T_rest T_a, ⟨hrest_ref, hTaref⟩, ⟨hface_q, hrest_face, hTaface⟩, ?_⟩
      simp only [SPTree.leafCount_branch, List.length_cons] at hrest_len ⊢
      calc T_rest.leafCount + T_a.leafCount ≤ (rest'.length + 1) * B + B :=
            Nat.add_le_add hrest_len hTalen
        _ = (rest'.length + 2) * B := by ring

/-- A clause consisting strictly of negative literals `(u, false)` for `u ∈ s` is falsified by any
vector `x` with `x u = 1` for all `u ∈ s`. -/
private theorem not_holdsReal_negClause {N : ℕ} {s : Finset (Fin N)}
    {c : Clause (Fin N)} {x : Fin N → ℝ}
    (hc : c.toFinset = s.image fun u => (u, false))
    (hx : ∀ u ∈ s, x u = 1) :
    ¬ HoldsReal c.toIneq x := by
  have hinj : Set.InjOn (fun u : Fin N => (u, false)) (s : Set (Fin N)) :=
    fun _ _ _ _ h => (Prod.mk.inj h).1
  have heval : evalReal c.toIneq x = -(s.card : ℝ) := by
    rw [Clause.toIneq, evalReal_add, evalReal_contra, zero_add, hc, Finset.sum_image hinj]
    have haux : ∀ t : Finset (Fin N), t ⊆ s →
        evalReal (∑ u ∈ t, Literal.toIneq (u, false)) x = -(t.card : ℝ) := by
      intro t ht
      induction t using Finset.induction_on with
      | empty => simp
      | insert a r ha ihr =>
        rw [Finset.sum_insert ha, evalReal_add, ihr (fun z hz => ht (Finset.mem_insert_of_mem hz)),
          Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
        have hev_a : evalReal (Literal.toIneq (a, false)) x = -1 := by
          simp only [Literal.toIneq_false, evalReal_eq_sum, Ineq.leOne, Finsupp.single_apply]
          rw [Finset.sum_eq_single a]
          · rw [hx a (ht (Finset.mem_insert_self _ _))]; simp
          · intro u _ hu; simp [hu.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hev_a]; ring
    exact haux s (Finset.Subset.refl _)
  have hbd : (c.toIneq.bound : ℝ) = 1 - (s.card : ℝ) := by
    have hsum : ∑ u ∈ s, (Literal.toIneq (u, false)).bound = -(s.card : ℤ) := by
      have heach : ∀ u ∈ s, (Literal.toIneq (u, false)).bound = -1 := fun _ _ => by
        rw [Literal.toIneq_false, Ineq.bound_leOne]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one]
    rw [Clause.toIneq, Ineq.bound_add, Ineq.bound_contra, Ineq.bound_sum, hc,
      Finset.sum_image hinj, hsum]
    push_cast; ring
  intro hholds
  rw [holdsReal_iff, heval, hbd] at hholds
  linarith

omit [DecidableEq F] in
/-- Facelike branching on a finite set `vs : Finset (Fin n)` of field variables, producing at most
`q ^ vs.card` leaves, where each leaf fixes a complete assignment `v : Fin n → F` on `vs`. -/
private theorem facelike_branch_vars {n : ℕ}
    (Γ₀ : List (Ineq (Fin (n * Fintype.card F))))
    (hΓ₀ : ∀ x ∈ polyOfSystem Γ₀, ∀ j : Fin n,
      (∀ a : F, 0 ≤ x (oneHotEquiv F n (j, a)) ∧ x (oneHotEquiv F n (j, a)) ≤ 1) ∧
      (1 ≤ ∑ a : F, x (oneHotEquiv F n (j, a))) ∧
      (∀ a b : F, a ≠ b → x (oneHotEquiv F n (j, a)) + x (oneHotEquiv F n (j, b)) ≤ 1)) :
    ∀ (vs : Finset (Fin n)) (Γ : List (Ineq (Fin (n * Fintype.card F)))),
      polyOfSystem Γ ⊆ polyOfSystem Γ₀ →
      (∀ (v : Fin n → F) (Δ : List (Ineq (Fin (n * Fintype.card F)))),
        polyOfSystem Δ ⊆ polyOfSystem Γ →
        (∀ x ∈ polyOfSystem Δ, ∀ j ∈ vs,
          x (oneHotEquiv F n (j, v j)) = 1 ∧
          ∀ b : F, b ≠ v j → x (oneHotEquiv F n (j, b)) = 0) →
        IsFarkasRefutation Δ) →
      ∃ T : SPTree (n * Fintype.card F),
        T.IsRefutation Γ ∧ T.IsFacelike Γ ∧ T.leafCount ≤ Fintype.card F ^ vs.card := by
  classical
  intro vs
  induction vs using Finset.induction_on with
  | empty =>
    intro Γ _ hleaf
    exact ⟨.leaf, hleaf (fun _ => 0) Γ (Set.Subset.refl _) (by simp), trivial, by simp⟩
  | @insert j vs hj ih =>
    intro Γ hΓsub hleaf
    let vals : List F := (Finset.univ : Finset F).toList
    have hvals_ne : vals ≠ [] := by
      intro hemp
      have : (0 : F) ∈ vals := Finset.mem_toList.2 (Finset.mem_univ 0)
      rw [hemp] at this; exact List.not_mem_nil this
    have hvals_nodup : vals.Nodup := Finset.nodup_toList _
    have hvals_len : vals.length = Fintype.card F := by
      simp [vals, Finset.length_toList]
    have hinv : ∀ x ∈ polyOfSystem Γ,
        (∀ a : F, 0 ≤ x (oneHotEquiv F n (j, a)) ∧ x (oneHotEquiv F n (j, a)) ≤ 1) ∧
        (∀ a : F, a ∉ vals → x (oneHotEquiv F n (j, a)) = 0) ∧
        (1 ≤ ∑ a ∈ vals.toFinset, x (oneHotEquiv F n (j, a))) ∧
        (∀ a b : F, a ≠ b → x (oneHotEquiv F n (j, a)) + x (oneHotEquiv F n (j, b)) ≤ 1) := by
      intro x hx
      obtain ⟨hbox, hsum, hpair⟩ := hΓ₀ x (hΓsub hx) j
      refine ⟨hbox, fun a ha => absurd (Finset.mem_toList.2 (Finset.mem_univ a)) ha, ?_, hpair⟩
      simpa [vals] using hsum
    obtain ⟨T, hTref, hTface, hTlen⟩ :=
      facelike_branch_oneHot j vals hvals_ne hvals_nodup Γ (Fintype.card F ^ vs.card) hinv
        fun a _ Δ hΔsub hΔj => by
          refine ih Δ (hΔsub.trans hΓsub) fun v Δ' hΔ'sub hΔ'vs => ?_
          refine hleaf (Function.update v j a) Δ' (hΔ'sub.trans hΔsub) fun x hx j' hj' => ?_
          rcases Finset.mem_insert.1 hj' with rfl | hj'vs
          · simpa using hΔj x (hΔ'sub hx)
          · have hne : j' ≠ j := fun heq => hj (heq ▸ hj'vs)
            simpa [Function.update, hne] using hΔ'vs x hx j' hj'vs
    refine ⟨T, hTref, hTface, ?_⟩
    rw [Finset.card_insert_of_notMem hj, pow_succ']
    rwa [hvals_len] at hTlen

/-- **Theorem `thm:SP_gaussian_elim` (`SPUpperBound.tex:9-12`)**: every unsatisfiable system `S`
of `m` linear equations of width at most `d` over an arbitrary finite field `F` of size
`q = Fintype.card F` has a **Facelike** Stabbing Planes refutation of `cnfSystem (linEqSystemCNF S)`
with at most `2 * (m * d * q^2 + 1) ^ (2 * (Nat.log 2 m + 1) + 1) * q ^ d` leaves. -/
theorem facelikeSP_finite_field_linear_system {n d : ℕ} (S : LinEqSystem F n)
    (hwidth : ∀ e ∈ S, e.width ≤ d) (hunsat : ¬ S.Satisfiable) :
    let m := S.length
    let q := Fintype.card F
    ∃ T : SPTree (n * q),
      T.IsRefutation (cnfSystem (linEqSystemCNF S)) ∧
      T.IsFacelike (cnfSystem (linEqSystemCNF S)) ∧
      T.leafCount ≤ 2 * (m * d * q ^ 2 + 1) ^ (2 * (Nat.log 2 m + 1) + 1) * q ^ d := by
  classical
  set m := S.length
  set q := Fintype.card F
  set N := n * q
  set Γ₀ := cnfSystem (linEqSystemCNF S)
  set p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hne0 : NeZero p := ⟨hp.out.ne_zero⟩
  let _ : Algebra (ZMod p) F := zmodAlg F
  have hp_pos : 0 < p := hp.out.pos
  have hp_le_q : p ≤ q := by
    have hinj : Function.Injective (algebraMap (ZMod p) F) := RingHom.injective _
    have hcard := Fintype.card_le_of_injective _ hinj
    simpa [ZMod.card] using hcard
  -- Step 1: Extract dual witness `α : Fin m → F` and `𝔽_p`-linear functional
  -- `μ : F →ₗ[ZMod p] ZMod p`.
  obtain ⟨α, hα_zero, hα_rhs⟩ := exists_dual_witness_field hunsat
  obtain ⟨μ, hμ_ne⟩ := exists_primeField_functional F hα_rhs
  let w : Fin m → Fin n → F → ℕ := fun i j a => (μ (α i * S[i].coeff j * a)).val
  let rhsMod : Fin m → ZMod p := fun i => μ (α i * S[i].rhs)
  have hw_lt : ∀ i j a, w i j a < p := fun i j a => ZMod.val_lt _
  have hw_zero_off : ∀ i j a, S[i].coeff j = 0 → w i j a = 0 := fun i j a h0 => by
    simp only [w]
    rw [h0]
    simp
  have hw_sum_dvd : ∀ j a, p ∣ ∑ i : Fin m, w i j a := by
    intro j a
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
    have hcast : ∀ i : Fin m, (w i j a : ZMod p) = μ (α i * S[i].coeff j * a) := fun i =>
      ZMod.natCast_zmod_val _
    have hsum0 : ∑ i : Fin m, α i * S[i].coeff j * a = 0 := by
      rw [← Finset.sum_mul, hα_zero j, zero_mul]
    simp_rw [hcast]
    rw [← map_sum, hsum0, map_zero]
  have hrhs_sum_ne : ∑ i : Fin m, rhsMod i ≠ 0 := by
    simp only [rhsMod, ← map_sum]
    exact hμ_ne
  -- Step 2: Integer linear form `coeffOf I` for any subset `I : Finset (Fin m)`.
  let coeffOf (I : Finset (Fin m)) : Fin N →₀ ℤ :=
    Finsupp.equivFunOnFinite.symm fun v =>
      let ja := (oneHotEquiv F n).symm v
      ∑ i ∈ I, (w i ja.1 ja.2 : ℤ)
  have hcoeffOf_apply : ∀ I j a,
      coeffOf I (oneHotEquiv F n (j, a)) = ∑ i ∈ I, (w i j a : ℤ) := fun I j a => by
    simp [coeffOf]
  have hcoeffOf_val : ∀ I v,
      coeffOf I v = ∑ i ∈ I, (w i ((oneHotEquiv F n).symm v).1 ((oneHotEquiv F n).symm v).2 : ℤ) :=
    fun _ _ => rfl
  have hcoeffOf_add : ∀ {I₁ I₂ : Finset (Fin m)}, Disjoint I₁ I₂ →
      coeffOf (I₁ ∪ I₂) = coeffOf I₁ + coeffOf I₂ := by
    intro I₁ I₂ hdisj
    ext v
    rw [Finsupp.add_apply, hcoeffOf_val, hcoeffOf_val, hcoeffOf_val]
    exact Finset.sum_union hdisj
  -- Bounds `0 ≤ evalReal ⟨coeffOf I, 0⟩ x ≤ U` on `polyOfSystem Γ₀` where `U = m * d * q^2`.
  set U := m * d * q ^ 2
  have hbox_Γ₀ : ∀ x ∈ polyOfSystem Γ₀, ∀ v : Fin N, 0 ≤ x v ∧ x v ≤ 1 := fun x hx =>
    (mem_polyOfSystem_cnfSystem_iff.1 hx).1
  have hbounds_I : ∀ (I : Finset (Fin m)) (x : Fin N → ℝ), x ∈ polyOfSystem Γ₀ →
      0 ≤ evalReal ⟨coeffOf I, 0⟩ x ∧ evalReal ⟨coeffOf I, 0⟩ x ≤ (U : ℝ) := by
    intro I x hx
    have hbox := hbox_Γ₀ x hx
    have hsum_eq : evalReal ⟨coeffOf I, 0⟩ x =
        ∑ i ∈ I, ∑ j ∈ S[i].support, ∑ a : F,
          (w i j a : ℝ) * x (oneHotEquiv F n (j, a)) := by
      rw [evalReal_eq_sum]
      have heq1 : ∑ v : Fin N, (coeffOf I v : ℝ) * x v =
          ∑ p_ja : Fin n × F, (∑ i ∈ I, (w i p_ja.1 p_ja.2 : ℝ)) * x (oneHotEquiv F n p_ja) := by
        refine Fintype.sum_equiv (oneHotEquiv F n).symm _ _ fun v => ?_
        rw [hcoeffOf_val, Int.cast_sum, Equiv.apply_symm_apply]
        simp only [Int.cast_natCast]
      rw [heq1, Fintype.sum_prod_type]
      simp_rw [Finset.sum_mul]
      have hswap : ∀ j : Fin n,
          ∑ a : F, ∑ i ∈ I, (w i j a : ℝ) * x (oneHotEquiv F n (j, a)) =
          ∑ i ∈ I, ∑ a : F, (w i j a : ℝ) * x (oneHotEquiv F n (j, a)) :=
        fun _ => Finset.sum_comm
      simp_rw [hswap]
      calc ∑ j : Fin n, ∑ i ∈ I, ∑ a : F, (w i j a : ℝ) * x (oneHotEquiv F n (j, a))
          = ∑ i ∈ I, ∑ j : Fin n, ∑ a : F, (w i j a : ℝ) * x (oneHotEquiv F n (j, a)) :=
            Finset.sum_comm
        _ = ∑ i ∈ I, ∑ j ∈ S[i].support, ∑ a : F, (w i j a : ℝ) * x (oneHotEquiv F n (j, a)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
            have h0 : S[i].coeff j = 0 := by simpa [LinEq.support] using hj
            simp [hw_zero_off i j _ h0]
    rw [hsum_eq]
    constructor
    · refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun a _ =>
        mul_nonneg (Nat.cast_nonneg _) (hbox _).1
    · have hle_nat : ∑ i ∈ I, ∑ j ∈ S[i].support, ∑ a : F,
          (w i j a : ℝ) * x (oneHotEquiv F n (j, a)) ≤
          ∑ _i ∈ I, ∑ _j ∈ S[_i].support, ∑ _a : F, (q : ℝ) := by
        refine Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => ?_
        have h1 : (w i j a : ℝ) ≤ (q : ℝ) := by
          exact_mod_cast (hw_lt i j a).le.trans hp_le_q
        have h2 := (hbox (oneHotEquiv F n (j, a))).2
        have h3 := (hbox (oneHotEquiv F n (j, a))).1
        nlinarith
      have hcard_I : I.card ≤ m := (Finset.card_le_univ I).trans (by simp)
      refine hle_nat.trans ?_
      have hinner : ∀ i ∈ I, ∑ _j ∈ S[i].support, ∑ _a : F, (q : ℝ) ≤ (d : ℝ) * (q : ℝ) ^ 2 := by
        intro i _
        have hw_i : S[i].support.card ≤ d := hwidth S[i] (List.getElem_mem i.isLt)
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have h1 : (S[i].support.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.2 hw_i
        have h2 : (Fintype.card F : ℝ) = (q : ℝ) := rfl
        rw [h2]
        nlinarith
      calc ∑ i ∈ I, ∑ _j ∈ S[i].support, ∑ _a : F, (q : ℝ)
          ≤ ∑ _i ∈ I, (d : ℝ) * (q : ℝ) ^ 2 := Finset.sum_le_sum hinner
        _ = (I.card : ℝ) * ((d : ℝ) * (q : ℝ) ^ 2) := by simp
        _ ≤ (m : ℝ) * ((d : ℝ) * (q : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard_I) (by positivity)
        _ = (U : ℝ) := by dsimp only [U]; push_cast; ring
  -- Step 3: Verify the one-hot properties on `polyOfSystem Γ₀`.
  have honeHot_Γ₀ : ∀ x ∈ polyOfSystem Γ₀, ∀ j : Fin n,
      (∀ a : F, 0 ≤ x (oneHotEquiv F n (j, a)) ∧ x (oneHotEquiv F n (j, a)) ≤ 1) ∧
      (1 ≤ ∑ a : F, x (oneHotEquiv F n (j, a))) ∧
      (∀ a b : F, a ≠ b → x (oneHotEquiv F n (j, a)) + x (oneHotEquiv F n (j, b)) ≤ 1) := by
    intro x hx j
    obtain ⟨hbox, hcl⟩ := mem_polyOfSystem_cnfSystem_iff.1 hx
    refine ⟨fun a => hbox _, ?_, fun a b hab => ?_⟩
    · have hmem : oneHotSomeClause F j ∈ linEqSystemCNF S :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange j)))
      have hI := hcl _ hmem
      have hfin : (oneHotSomeClause F j).toFinset =
          Finset.univ.image fun a : F => (oneHotEquiv F n (j, a), true) := by
        ext l; simp [oneHotSomeClause]
      have hinj : Function.Injective (fun a : F => (oneHotEquiv F n (j, a), true)) :=
        fun _ _ h => (Prod.mk.inj ((oneHotEquiv F n).injective (Prod.mk.inj h).1)).2
      have hsum_eval : evalReal (oneHotSomeClause F j).toIneq x =
          ∑ a : F, x (oneHotEquiv F n (j, a)) := by
        rw [Clause.toIneq, evalReal_add, evalReal_contra, zero_add, hfin]
        have hsum_I : ∀ s : Finset F,
            evalReal (∑ a ∈ s, Literal.toIneq (oneHotEquiv F n (j, a), true)) x =
            ∑ a ∈ s, x (oneHotEquiv F n (j, a)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a t ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, evalReal_add, ih]
            congr 1
            simp only [Literal.toIneq_true, evalReal_eq_sum, Ineq.nonneg, Finsupp.single_apply]
            rw [Finset.sum_eq_single (oneHotEquiv F n (j, a))]
            · simp
            · intro v _ hv; simp [hv.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
        rw [Finset.sum_image (fun _ _ _ _ h => hinj h), hsum_I]
      have hbd : (oneHotSomeClause F j).toIneq.bound = 1 := by
        rw [Clause.toIneq, Ineq.bound_add, Ineq.bound_contra, Ineq.bound_sum, hfin,
          Finset.sum_image (fun _ _ _ _ h => hinj h)]
        simp [Literal.toIneq_true, Ineq.bound_nonneg]
      rw [holdsReal_iff, hsum_eval, hbd, Int.cast_one] at hI
      exact hI
    · have hmem : oneHotUniqueClause F j a b ∈ linEqSystemCNF S := by
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        rw [List.mem_flatMap]
        refine ⟨j, List.mem_finRange j, List.mem_flatMap.2
          ⟨a, Finset.mem_toList.2 (Finset.mem_univ _), ?_⟩⟩
        refine List.mem_map.2 ⟨b, List.mem_filter.2 ⟨Finset.mem_toList.2 (Finset.mem_univ _),
          by simp [hab.symm]⟩, rfl⟩
      have hI := hcl _ hmem
      have hne_lit : (oneHotEquiv F n (j, a), false) ≠ (oneHotEquiv F n (j, b), false) := by
        intro h; exact hab (Prod.mk.inj ((oneHotEquiv F n).injective (Prod.mk.inj h).1)).2
      rw [holdsReal_iff, Clause.toIneq, oneHotUniqueClause] at hI
      have hnotMem : (oneHotEquiv F n (j, a), false) ∉
          ({(oneHotEquiv F n (j, b), false)} : Finset (Literal (Fin (n * Fintype.card F)))) := by
        simpa using hne_lit
      have hpair : ([ (oneHotEquiv F n (j, a), false), (oneHotEquiv F n (j, b), false) ] :
          List (Literal (Fin (n * Fintype.card F)))).toFinset =
          insert (oneHotEquiv F n (j, a), false) {(oneHotEquiv F n (j, b), false)} := by
        ext l; simp
      rw [hpair, Finset.sum_insert hnotMem, Finset.sum_singleton] at hI
      simp only [Literal.toIneq_false, evalReal_add, evalReal_contra, zero_add,
        Ineq.bound_add, Ineq.bound_contra, Ineq.bound_leOne, Int.cast_add, Int.cast_one,
        Int.cast_neg] at hI
      have hev : ∀ c : F, evalReal (Ineq.leOne (oneHotEquiv F n (j, c))) x =
          -x (oneHotEquiv F n (j, c)) := fun c => by
        simp only [evalReal_eq_sum, Ineq.leOne, Finsupp.single_apply]
        rw [Finset.sum_eq_single (oneHotEquiv F n (j, c))]
        · simp
        · intro v _ hv; simp [hv.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hev a, hev b] at hI
      linarith
  -- Step 4: Balanced binary search recursion on `I : Finset (Fin m)` of size `1 ≤ |I| ≤ 2^h`.
  have hrec : ∀ (h : ℕ) (I : Finset (Fin m)) (k : ℕ) (Δ : List (Ineq (Fin N))),
      1 ≤ I.card → I.card ≤ 2 ^ h →
      polyOfSystem Δ ⊆ polyOfSystem Γ₀ →
      (∀ x ∈ polyOfSystem Δ, evalReal ⟨coeffOf I, 0⟩ x = (k : ℝ)) →
      (k : ZMod p) ≠ ∑ i ∈ I, rhsMod i →
      ∃ T : SPTree N, T.IsRefutation Δ ∧ T.IsFacelike Δ ∧
        T.leafCount ≤ (U + 1) ^ (2 * h) * q ^ d := by
    intro h
    induction h with
    | zero =>
      intro I k Δ hI1 hIle hΔsub hΔeq hkne
      have hIeq1 : I.card = 1 := by simp at hIle; omega
      obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.1 hIeq1
      have hw_i₀ : S[i₀].support.card ≤ d := hwidth S[i₀] (List.getElem_mem i₀.isLt)
      obtain ⟨T, hTref, hTface, hTlen⟩ :=
        facelike_branch_vars Γ₀ honeHot_Γ₀ S[i₀].support Δ hΔsub fun v Δ' hΔ'sub hΔ'v => by
          rw [isFarkasRefutation_iff_polyOfSystem_eq_empty]
          ext x
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hx
          have hxΓ₀ := hΔsub (hΔ'sub hx)
          by_cases hsat_i₀ : (∑ j : S[i₀].support, S[i₀].coeff j.1 * v j.1) = S[i₀].rhs
          · -- Contradiction with `evalReal ⟨coeffOf {i₀}, 0⟩ x = k` modulo `p`!
            have heval_k := hΔeq x (hΔ'sub hx)
            have heval_v : evalReal ⟨coeffOf {i₀}, 0⟩ x =
                ((∑ j ∈ S[i₀].support, w i₀ j (v j) : ℕ) : ℝ) := by
              rw [evalReal_eq_sum]
              have h1 : ∑ t : Fin N, (coeffOf {i₀} t : ℝ) * x t =
                  ∑ p_ja : Fin n × F, (w i₀ p_ja.1 p_ja.2 : ℝ) * x (oneHotEquiv F n p_ja) := by
                refine Fintype.sum_equiv (oneHotEquiv F n).symm _ _ fun t => ?_
                simp [coeffOf]
              rw [h1, Fintype.sum_prod_type]
              have h2 : ∑ j : Fin n, ∑ a : F, (w i₀ j a : ℝ) * x (oneHotEquiv F n (j, a)) =
                  ∑ j ∈ S[i₀].support, ∑ a : F, (w i₀ j a : ℝ) * x (oneHotEquiv F n (j, a)) := by
                refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
                have h0 : S[i₀].coeff j = 0 := by simpa [LinEq.support] using hj
                simp [hw_zero_off i₀ j _ h0]
              rw [h2, Nat.cast_sum]
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [Finset.sum_eq_single (v j)]
              · rw [(hΔ'v x hx j hj).1, mul_one]
              · intro b _ hb; rw [(hΔ'v x hx j hj).2 b hb, mul_zero]
              · intro h; exact (h (Finset.mem_univ _)).elim
            have hk_nat : k = ∑ j ∈ S[i₀].support, w i₀ j (v j) := by
              exact_mod_cast (heval_k.symm.trans heval_v)
            apply hkne
            rw [Finset.sum_singleton, hk_nat, Nat.cast_sum]
            have hcast : ∀ j ∈ S[i₀].support,
                (w i₀ j (v j) : ZMod p) = μ (α i₀ * S[i₀].coeff j * v j) := fun j _ =>
              ZMod.natCast_zmod_val _
            rw [Finset.sum_congr rfl hcast, ← map_sum]
            have hmul : ∑ j ∈ S[i₀].support, α i₀ * S[i₀].coeff j * v j =
                α i₀ * ∑ j : S[i₀].support, S[i₀].coeff j.1 * v j.1 := by
              rw [Finset.mul_sum, ← Finset.sum_attach S[i₀].support]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [hmul, hsat_i₀]
          · -- Contradiction with the falsifying clause in `linEqClauses S[i₀]`!
            let v_sub : S[i₀].support → F := fun j => v j.1
            have hc_mem : (S[i₀].support.attach.toList.map fun j =>
                (oneHotEquiv F n (j.1, v_sub j), false)) ∈ linEqSystemCNF S := by
              refine List.mem_append_right _
                (List.mem_flatMap.2 ⟨S[i₀], List.getElem_mem i₀.isLt, ?_⟩)
              rw [linEqClauses, List.mem_map]
              exact ⟨v_sub,
                Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hsat_i₀⟩), rfl⟩
            have hcl_holds := (mem_polyOfSystem_cnfSystem_iff.1 hxΓ₀).2 _ hc_mem
            refine not_holdsReal_negClause
              (s := S[i₀].support.image fun j => oneHotEquiv F n (j, v j)) ?_ ?_ hcl_holds
            · ext l
              simp only [List.mem_toFinset, List.mem_map, Finset.mem_toList, Finset.mem_attach,
                true_and, Subtype.exists, Finset.mem_image, v_sub]
              constructor
              · rintro ⟨j, hj, rfl⟩
                exact ⟨oneHotEquiv F n (j, v j), ⟨j, hj, rfl⟩, rfl⟩
              · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
                exact ⟨j, hj, rfl⟩
            · intro u hu
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hu
              exact (hΔ'v x hx j hj).1
      exact ⟨T, hTref, hTface, hTlen.trans (by
        simp only [mul_zero, pow_zero, one_mul]
        exact Nat.pow_le_pow_right Fintype.card_pos hw_i₀)⟩
    | succ h ih =>
      intro I k Δ hI1 hIle hΔsub hΔeq hkne
      by_cases hle_half : I.card ≤ 2 ^ h
      · obtain ⟨T, hTref, hTface, hTlen⟩ := ih I k Δ hI1 hle_half hΔsub hΔeq hkne
        refine ⟨T, hTref, hTface, hTlen.trans ?_⟩
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos U) (by omega))
      · -- Split `I = I₁ ∪ I₂` disjointly with `1 ≤ |I₁|, |I₂| ≤ 2 ^ h`.
        obtain ⟨I₁, hI₁sub, hI₁card⟩ :=
          Finset.exists_subset_card_eq (show I.card / 2 ≤ I.card by omega)
        set I₂ := I \ I₁
        have hdisj : Disjoint I₁ I₂ := disjoint_sdiff_self_right
        have hunion : I₁ ∪ I₂ = I := Finset.union_sdiff_of_subset hI₁sub
        have hI₁_pos : 1 ≤ I₁.card := by omega
        have hI₁_le : I₁.card ≤ 2 ^ h := by
          have : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ']
          omega
        have hI₂_card : I₂.card = I.card - I₁.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.2 hI₁sub]
        have hI₂_pos : 1 ≤ I₂.card := by omega
        have hI₂_le : I₂.card ≤ 2 ^ h := by
          have : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ']
          omega
        -- Branch on `L_{I₁} = a` (`U + 1` leaves), then on `L_{I₂} = b` (`U + 1` leaves).
        have hbounds₁ : ∀ x ∈ polyOfSystem Δ,
            ((0 : ℤ) : ℝ) ≤ evalReal ⟨coeffOf I₁, 0⟩ x ∧
            evalReal ⟨coeffOf I₁, 0⟩ x ≤ ((0 : ℤ) : ℝ) + (U : ℝ) := fun x hx => by
          simpa using hbounds_I I₁ x (hΔsub hx)
        obtain ⟨T, hTref, hTface, hTlen⟩ := facelike_branch_range (coeffOf I₁) U 0 Δ
            ((U + 1) * ((U + 1) ^ (2 * h) * q ^ d)) hbounds₁
            fun a _ Δ₁ hΔ₁sub hΔ₁eq => by
              have hbounds₂ : ∀ x ∈ polyOfSystem Δ₁,
                  ((0 : ℤ) : ℝ) ≤ evalReal ⟨coeffOf I₂, 0⟩ x ∧
                  evalReal ⟨coeffOf I₂, 0⟩ x ≤ ((0 : ℤ) : ℝ) + (U : ℝ) := fun x hx => by
                simpa using hbounds_I I₂ x (hΔsub (hΔ₁sub hx))
              refine facelike_branch_range (coeffOf I₂) U 0 Δ₁ ((U + 1) ^ (2 * h) * q ^ d)
                hbounds₂ fun b _ Δ₂ hΔ₂sub hΔ₂eq => ?_
              by_cases ha : (a : ZMod p) ≠ ∑ i ∈ I₁, rhsMod i
              · exact ih I₁ a Δ₂ hI₁_pos hI₁_le (hΔ₂sub.trans (hΔ₁sub.trans hΔsub))
                  (fun x hx => by simpa using hΔ₁eq x (hΔ₂sub hx)) ha
              · by_cases hb : (b : ZMod p) ≠ ∑ i ∈ I₂, rhsMod i
                · exact ih I₂ b Δ₂ hI₂_pos hI₂_le (hΔ₂sub.trans (hΔ₁sub.trans hΔsub))
                    (fun x hx => by simpa using hΔ₂eq x hx) hb
                · push Not at ha hb
                  have hfar : IsFarkasRefutation Δ₂ := by
                    rw [isFarkasRefutation_iff_polyOfSystem_eq_empty]
                    ext x
                    simp only [Set.mem_empty_iff_false, iff_false]
                    intro hx
                    have h1 : evalReal ⟨coeffOf I₁, 0⟩ x = (a : ℝ) := by
                      simpa using hΔ₁eq x (hΔ₂sub hx)
                    have h2 : evalReal ⟨coeffOf I₂, 0⟩ x = (b : ℝ) := by
                      simpa using hΔ₂eq x hx
                    have h3 : evalReal ⟨coeffOf I, 0⟩ x = (k : ℝ) := hΔeq x (hΔ₁sub (hΔ₂sub hx))
                    have hsum_ev : evalReal ⟨coeffOf I, 0⟩ x =
                        evalReal ⟨coeffOf I₁, 0⟩ x + evalReal ⟨coeffOf I₂, 0⟩ x := by
                      have hadd : (⟨coeffOf I, 0⟩ : Ineq (Fin N)) =
                          ⟨coeffOf I₁, 0⟩ + ⟨coeffOf I₂, 0⟩ := by
                        ext v
                        · rw [← hunion, hcoeffOf_add hdisj]; rfl
                        · simp
                      rw [hadd, evalReal_add]
                    have hkab : k = a + b := by
                      have : (k : ℝ) = (a : ℝ) + (b : ℝ) := by linarith
                      exact_mod_cast this
                    apply hkne
                    rw [← hunion, Finset.sum_union hdisj, hkab, Nat.cast_add, ha, hb]
                  exact ⟨.leaf, hfar, trivial, Nat.one_le_iff_ne_zero.2 (by positivity)⟩
        refine ⟨T, hTref, hTface, hTlen.trans_eq ?_⟩
        rw [show 2 * (h + 1) = 2 * h + 2 by omega, pow_add, pow_two]
        ring
  -- Step 5: Root query on `L_univ` (`U + 1` leaves), dividing by `p` when `k ≢ 0 (mod p)`.
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have h0 : S = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact hunsat ⟨fun _ => 0, by simp [h0]⟩
  have hm_le : (Finset.univ : Finset (Fin m)).card ≤ 2 ^ (Nat.log 2 m + 1) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Nat.lt_pow_succ_log_self (by norm_num) m).le
  have hbounds_root : ∀ x ∈ polyOfSystem Γ₀,
      ((0 : ℤ) : ℝ) ≤ evalReal ⟨coeffOf Finset.univ, 0⟩ x ∧
      evalReal ⟨coeffOf Finset.univ, 0⟩ x ≤ ((0 : ℤ) : ℝ) + (U : ℝ) := fun x hx => by
    simpa using hbounds_I Finset.univ x hx
  set B_root := 2 * (U + 1) ^ (2 * (Nat.log 2 m + 1)) * q ^ d
  obtain ⟨T, hTref, hTface, hTlen⟩ :=
    facelike_branch_range (coeffOf Finset.univ) U 0 Γ₀ B_root hbounds_root
      fun k _ Δ hΔsub hΔeq => by
        by_cases hk0 : (k : ZMod p) = 0
        · have hkne : (k : ZMod p) ≠ ∑ i : Fin m, rhsMod i := by
            rw [hk0]; exact hrhs_sum_ne.symm
          obtain ⟨Tk, hTkref, hTkface, hTklen⟩ :=
            hrec (Nat.log 2 m + 1) Finset.univ k Δ (by simpa using hm_pos) hm_le hΔsub
              (fun x hx => by simpa using hΔeq x hx) hkne
          exact ⟨Tk, hTkref, hTkface, hTklen.trans (by dsimp [B_root]; nlinarith)⟩
        · -- `p ∤ k`, while `p ∣ coeffOf univ v` for all `v`: 1 pathlike query refutes `Δ`.
          let quotCoeff : Fin N →₀ ℤ :=
            (coeffOf Finset.univ).mapRange (· / (p : ℤ)) (Int.zero_ediv _)
          let q_div : Ineq (Fin N) := ⟨quotCoeff, (k / p : ℕ) + 1⟩
          have hdvd_v : ∀ v : Fin N, (p : ℤ) ∣ coeffOf Finset.univ v := fun v => by
            let ja := (oneHotEquiv F n).symm v
            have h1 : coeffOf Finset.univ v = ((∑ i : Fin m, w i ja.1 ja.2 : ℕ) : ℤ) := by
              simp [coeffOf, ja]
            rw [h1]
            exact Int.ofNat_dvd.2 (hw_sum_dvd ja.1 ja.2)
          have heval_div : ∀ x ∈ polyOfSystem Δ,
              (p : ℝ) * evalReal q_div x = (k : ℝ) := by
            intro x hx
            have hk_eq : evalReal ⟨coeffOf Finset.univ, 0⟩ x = (k : ℝ) := by
              simpa using hΔeq x hx
            rw [← hk_eq, evalReal_eq_sum, evalReal_eq_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← mul_assoc]
            congr 1
            have h := Int.mul_ediv_cancel' (hdvd_v v)
            exact_mod_cast h
          have hk_mod_pos : 0 < k % p := by
            by_contra h0
            have hd : p ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
            exact hk0 ((ZMod.natCast_eq_zero_iff k p).2 hd)
          have hL_empty : polyOfSystem Δ ∩ halfspaceOfIneq (intNeg q_div) = ∅ := by
            ext x
            simp only [Set.mem_inter_iff, mem_halfspaceOfIneq, holdsReal_intNeg_iff,
              Set.mem_empty_iff_false, iff_false, not_and]
            intro hx hle
            have hm := heval_div x hx
            have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp_pos
            have hmul : (p : ℝ) * evalReal q_div x ≤ (p : ℝ) * ((q_div.bound : ℝ) - 1) :=
              mul_le_mul_of_nonneg_left hle hpR.le
            have hdiv : p * (k / p) < k := by
              have := Nat.div_add_mod k p
              omega
            have hdivR : (p : ℝ) * ((k / p : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast hdiv
            simp only [q_div, Int.cast_add, Int.cast_natCast, Int.cast_one] at hmul
            linarith
          have hR_empty : polyOfSystem Δ ∩ halfspaceOfIneq q_div = ∅ := by
            ext x
            simp only [Set.mem_inter_iff, mem_halfspaceOfIneq, holdsReal_iff,
              Set.mem_empty_iff_false, iff_false, not_and]
            intro hx hge
            have hm := heval_div x hx
            have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp_pos
            have hmul : (p : ℝ) * (q_div.bound : ℝ) ≤ (p : ℝ) * evalReal q_div x :=
              mul_le_mul_of_nonneg_left hge hpR.le
            have hdiv : k < p * (k / p + 1) := by
              have h1 := Nat.div_add_mod k p
              have h2 := Nat.mod_lt k hp_pos
              nlinarith
            have hdivR : (k : ℝ) < (p : ℝ) * (((k / p : ℕ) : ℝ) + 1) := by exact_mod_cast hdiv
            simp only [q_div, Int.cast_add, Int.cast_natCast, Int.cast_one] at hmul
            linarith
          have hfarL : IsFarkasRefutation (intNeg q_div :: Δ) := by
            rw [isFarkasRefutation_iff_polyOfSystem_eq_empty, polyOfSystem_cons]; exact hL_empty
          have hfarR : IsFarkasRefutation (q_div :: Δ) := by
            rw [isFarkasRefutation_iff_polyOfSystem_eq_empty, polyOfSystem_cons]; exact hR_empty
          refine ⟨.branch q_div .leaf .leaf, ⟨hfarL, hfarR⟩,
            ⟨Or.inl (Or.inl hL_empty), trivial, trivial⟩, ?_⟩
          simp only [SPTree.leafCount_leaf, SPTree.leafCount_branch]
          have hpos1 : 1 ≤ (U + 1) ^ (2 * (Nat.log 2 m + 1)) * q ^ d :=
            Nat.one_le_iff_ne_zero.2 (by positivity)
          dsimp only [B_root]
          nlinarith
  refine ⟨T, hTref, hTface, hTlen.trans_eq ?_⟩
  dsimp only [B_root]
  rw [pow_succ]
  ring

/-- **Theorem 2 (`thm:linear-equations`, `intro.tex:157-159`, `SPUpperBound.tex:67-71`)**:
every unsatisfiable width-`d` system of `m` linear equations over an arbitrary finite field `F`
(`q = Fintype.card F`) admits a Cutting Planes refutation of its one-hot CNF encoding of
quasipolynomial size at most
`(3 * (n * q) + 4) * (2 * (m * d * q^2 + 1) ^ (2 * (Nat.log 2 m + 1) + 1) * q ^ d)`. -/
theorem cp_refutation_finite_field_linear_system {n d : ℕ} (S : LinEqSystem F n)
    (hwidth : ∀ e ∈ S, e.width ≤ d) (hunsat : ¬ S.Satisfiable) :
    let m := S.length
    let q := Fintype.card F
    CuttingPlanes.RefutableInSize (linEqSystemCNF S).toIneqs
      ((3 * (n * q) + 4) * (2 * (m * d * q ^ 2 + 1) ^ (2 * (Nat.log 2 m + 1) + 1) * q ^ d)) := by
  obtain ⟨T, hTref, hTface, hTlen⟩ := facelikeSP_finite_field_linear_system S hwidth hunsat
  exact ((cp_equiv_facelikeSP_cnf (linEqSystemCNF S)).2 T hTref hTface).mono
    (Nat.mul_le_mul_left _ hTlen)

end FiniteFieldSPProof

end Papers.arxiv_2102_05019
