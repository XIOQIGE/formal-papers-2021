module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bolten, Marco Donatelli, Paola
   Ferrari, Isabella Furci, "A Symbol-Based Analysis for Multigrid Methods for Block-Circulant
   and Block-Toeplitz Systems", arXiv:2101.06434, https://arxiv.org/abs/2101.06434, DOI:
   https://doi.org/10.1137/21m1390554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.ContinuousMap.Algebra
public import Papers.arxiv_2101_06434.BlockToeplitz

import Mathlib.Topology.Algebra.Polynomial

/-!
# 1D $\mathbb{Q}_r$ Lagrangian Finite Element Spaces, Uniform Knots, and Nodal Basis

Formalization of the continuous piecewise-polynomial spaces $V_n^{(r)}$ and $W_n^{(r)}$, uniform
knot sequence $\xi_i = i / (nr)$, degree-$r$ reference Lagrange polynomials, global Lagrangian
nodal basis $\{\phi_j^{n, r}\}_{j = 0}^{nr}$, and interior basis dimension
$\dim_{\mathbb{R}} W_n^{(r)} = nr - 1$ of Section 5.1 (`\label{sub:stiff_matrices}`) of Bolten,
Donatelli, Ferrari, and Furci (`arXiv:2101.06434v2`), under standard Lean axioms.

## Main declarations

* `femKnot`, `refLagrangePoly`: uniform knots $\xi_i = i / (nr)$ (`\label{eq:knot_seq}`) and degree
  $r$ reference Lagrange basis polynomials on $[0, 1]$ with cardinal node evaluation, degree bound,
  Lagrange expansion, linear independence, and partition of unity.
* `femSpaceV`, `femSpaceW`, `elemPoly`: continuous piecewise-polynomial FEM space $V_n^{(r)}$ on
  $[0, 1]$, homogeneous-boundary subspace $W_n^{(r)}$, and unique local element polynomial
  extraction `elemPoly`.
* `femNodalBasis`, `femInteriorBasis`, `femNodalBasisV`, `femInteriorBasisW`,
  `finrank_femSpaceV`, `finrank_femSpaceW`: global Lagrangian nodal basis functions
  $\phi_j^{n, r} \in V_n^{(r)}$, cardinal interpolation, partition of unity, nodal interpolation
  identities, interior basis of $W_n^{(r)}$, and exact dimension
  $\dim_{\mathbb{R}} W_n^{(r)} = nr - 1$.

## Source correspondence

`file.tex` (`arXiv:2101.06434v2`), `\label{sub:stiff_matrices}`
(lines 1306–1331):
* Lines 1306–1313: `femSpaceV`, `femSpaceW`, `elemPoly`, `finrank_femSpaceV`, `finrank_femSpaceW`.
* Lines 1320–1331 (`\label{eq:knot_seq}`): `femKnot`, `refLagrangePoly`, `femNodalBasis`,
  `femNodalBasis_femKnot`, `sum_femNodalBasis`, `eq_sum_femKnot_smul_femNodalBasis`,
  `femInteriorBasis`, `eq_sum_femInteriorBasis`, `femInteriorBasisW`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2101_06434

open Matrix

/-! ### 1. Uniform Knot Sequence and Reference Lagrange Basis Polynomials -/

section KnotsAndRefBasis

/-- Uniform 1D $\mathbb{Q}_r$ knot sequence $\xi_i = i / (nr)$ for $i = 0, \dots, nr$. -/
noncomputable def femKnot (n r : ℕ) (i : Fin (n * r + 1)) : ℝ := (i.val : ℝ) / ((n * r : ℕ) : ℝ)
/-- Unfolded function definition of `femKnot`. -/
theorem femKnot_def (n r : ℕ) :
    femKnot n r = fun i : Fin (n * r + 1) ↦ (i.val : ℝ) / ((n * r : ℕ) : ℝ) := by rfl
/-- Pointwise evaluation formula for `femKnot`. -/
theorem femKnot_apply (n r : ℕ) (i : Fin (n * r + 1)) :
    femKnot n r i = (i.val : ℝ) / ((n * r : ℕ) : ℝ) := by rfl
/-- The initial knot $\xi_0$ is `0`. -/
@[simp] theorem femKnot_zero (n r : ℕ) : femKnot n r 0 = 0 := by simp [femKnot_apply]

/-- For `n, r ≥ 1`, the final knot $\xi_{nr}$ is `1`. -/
@[simp] theorem femKnot_last (n r : ℕ) [NeZero n] [NeZero r] :
    femKnot n r (Fin.last (n * r)) = 1 := by
  have hnr : ((n * r : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne n) (NeZero.ne r))
  rw [femKnot_apply, Fin.val_last, div_self hnr]

/-- Every uniform knot $\xi_i$ lies in `[0, 1]`. -/
theorem femKnot_mem_Icc (n r : ℕ) (i : Fin (n * r + 1)) :
    femKnot n r i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [femKnot_apply, Set.mem_Icc]; refine ⟨by positivity, ?_⟩
  rcases eq_or_ne (n * r) 0 with h0 | hne
  · simp [h0]
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))).mpr
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt))

/-- For `n, r ≥ 1`, `femKnot n r` is strictly increasing. -/
theorem strictMono_femKnot (n r : ℕ) [NeZero n] [NeZero r] : StrictMono (femKnot n r) :=
  fun _ _ hij ↦ div_lt_div_of_pos_right (Nat.cast_lt.mpr hij)
    (Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos n) (NeZero.pos r)))

/-- For `n, r ≥ 1`, `femKnot n r` is injective. -/
theorem injective_femKnot (n r : ℕ) [NeZero n] [NeZero r] :
    Function.Injective (femKnot n r) := (strictMono_femKnot n r).injective

/-- Dyadic coarse-to-fine knot nesting $\xi_{2i}^{2n, r} = \xi_i^{n, r}$. -/
theorem femKnot_two_mul (n r : ℕ) (i : Fin (n * r + 1)) :
    femKnot (2 * n) r ⟨2 * i.val, by have := i.isLt; nlinarith⟩ = femKnot n r i := by
  simp only [femKnot_apply, Nat.cast_mul, Nat.cast_ofNat]
  rw [show (2 : ℝ) * (n : ℝ) * (r : ℝ) = 2 * ((n : ℝ) * (r : ℝ)) by ring,
    mul_div_mul_left _ _ two_ne_zero]

private lemma injOn_refNodes (r : ℕ) :
    Set.InjOn (fun m : Fin (r + 1) ↦ (m.val : ℝ) / (r : ℝ))
      (Finset.univ : Finset (Fin (r + 1))) := fun m₁ _ m₂ _ heq ↦ by
  rcases eq_or_ne r 0 with rfl | hr
  · exact Fin.ext (by omega)
  · exact Fin.ext (Nat.cast_inj.mp ((div_left_inj₀ (Nat.cast_ne_zero.mpr hr)).mp heq))

/-- Reference degree-`r` Lagrange basis polynomial $\ell_k^{(r)}$ on `[0, 1]` associated with the
equispaced reference nodes $m / r$ ($m = 0, \dots, r$). -/
noncomputable def refLagrangePoly (r : ℕ) (k : Fin (r + 1)) : Polynomial ℝ :=
  Lagrange.basis Finset.univ (fun m : Fin (r + 1) ↦ (m.val : ℝ) / (r : ℝ)) k
/-- Unfolded function definition of `refLagrangePoly`. -/
theorem refLagrangePoly_def (r : ℕ) :
    refLagrangePoly r = fun k : Fin (r + 1) ↦
      Lagrange.basis Finset.univ (fun m : Fin (r + 1) ↦ (m.val : ℝ) / (r : ℝ)) k := by rfl
/-- Pointwise formula for `refLagrangePoly`. -/
theorem refLagrangePoly_apply (r : ℕ) (k : Fin (r + 1)) :
    refLagrangePoly r k =
      Lagrange.basis Finset.univ (fun m : Fin (r + 1) ↦ (m.val : ℝ) / (r : ℝ)) k := by rfl

/-- Cardinal node evaluation `(refLagrangePoly r k).eval (m / r) = δ_{k, m}`. -/
theorem refLagrangePoly_eval_node (r : ℕ) (k m : Fin (r + 1)) :
    (refLagrangePoly r k).eval ((m.val : ℝ) / (r : ℝ)) = if k = m then 1 else 0 := by
  rw [refLagrangePoly_apply]; split_ifs with hkm
  · subst hkm; exact Lagrange.eval_basis_self (injOn_refNodes r) (Finset.mem_univ k)
  · exact Lagrange.eval_basis_of_ne (v := fun m : Fin (r + 1) ↦ (m.val : ℝ) / (r : ℝ))
      hkm (Finset.mem_univ m)

/-- Evaluation of `refLagrangePoly r k` at `0`. -/
@[simp] theorem refLagrangePoly_eval_zero (r : ℕ) (k : Fin (r + 1)) :
    (refLagrangePoly r k).eval 0 = if k = 0 then 1 else 0 := by
  simpa using refLagrangePoly_eval_node r k 0

/-- For `r ≥ 1`, evaluation of `refLagrangePoly r k` at `1`. -/
@[simp] theorem refLagrangePoly_eval_one (r : ℕ) [NeZero r] (k : Fin (r + 1)) :
    (refLagrangePoly r k).eval 1 = if k = Fin.last r then 1 else 0 := by
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  conv_lhs => rw [show (1 : ℝ) = ((Fin.last r).val : ℝ) / (r : ℝ) by rw [Fin.val_last, div_self hr]]
  exact refLagrangePoly_eval_node r k (Fin.last r)

/-- Exact degree `(refLagrangePoly r k).natDegree = r`. -/
@[simp] theorem natDegree_refLagrangePoly (r : ℕ) (k : Fin (r + 1)) :
    (refLagrangePoly r k).natDegree = r := by
  rw [refLagrangePoly_apply, Lagrange.natDegree_basis (injOn_refNodes r) (Finset.mem_univ k),
    Finset.card_univ, Fintype.card_fin]; omega

/-- Degree bound `(refLagrangePoly r k).natDegree ≤ r`. -/
theorem natDegree_refLagrangePoly_le (r : ℕ) (k : Fin (r + 1)) :
    (refLagrangePoly r k).natDegree ≤ r := (natDegree_refLagrangePoly r k).le

/-- Partition of unity $\sum_{k = 0}^r \ell_k^{(r)} = 1$ for `refLagrangePoly`. -/
theorem sum_refLagrangePoly (r : ℕ) : ∑ k : Fin (r + 1), refLagrangePoly r k = 1 :=
  Lagrange.sum_basis (injOn_refNodes r) Finset.univ_nonempty

private lemma degree_lt_card_ref (r : ℕ) {p : Polynomial ℝ} (hp : p.natDegree ≤ r) :
    p.degree < ((Finset.univ : Finset (Fin (r + 1))).card : WithBot ℕ) := by
  rw [Finset.card_univ, Fintype.card_fin]
  exact (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hp)).trans_lt
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self r))

/-- Every polynomial `p : Polynomial ℝ` of degree at most `r` equals its expansion in
`refLagrangePoly r`. -/
theorem eq_sum_eval_mul_refLagrangePoly {r : ℕ} {p : Polynomial ℝ} (hp : p.natDegree ≤ r) :
    p = ∑ k : Fin (r + 1),
      Polynomial.C (p.eval ((k.val : ℝ) / (r : ℝ))) * refLagrangePoly r k := by
  simpa [Lagrange.interpolate_apply, refLagrangePoly_apply] using
    Lagrange.eq_interpolate (injOn_refNodes r) (degree_lt_card_ref r hp)

/-- The family `refLagrangePoly r` is linearly independent over `ℝ`. -/
theorem linearIndependent_refLagrangePoly (r : ℕ) : LinearIndependent ℝ (refLagrangePoly r) := by
  rw [Fintype.linearIndependent_iff]; intro c hc k
  have hev := congrArg (Polynomial.eval ((k.val : ℝ) / (r : ℝ))) hc
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul,
    refLagrangePoly_eval_node, Polynomial.eval_zero] at hev
  rw [Finset.sum_eq_single k] at hev
  · simpa using hev
  · intro m _ hmk; simp [hmk]
  · intro habs; exact absurd (Finset.mem_univ k) habs

end KnotsAndRefBasis

/-! ### 2. Continuous Piecewise-Polynomial Spaces $V_n^{(r)}$ and $W_n^{(r)}$ -/

section SpacesAndElemPoly

/-- The continuous piecewise-polynomial finite element space
$V_n^{(r)} \subseteq C([0, 1], \mathbb{R})$ consisting of continuous functions whose restriction to
each mesh element $[m / n, (m + 1) / n]$ agrees with a polynomial of degree at most $r$. -/
def femSpaceV (n r : ℕ) : Submodule ℝ C(Set.Icc (0 : ℝ) 1, ℝ) where
  carrier := {σ | ∀ m : Fin n, ∃ p : Polynomial ℝ, p.natDegree ≤ r ∧
    ∀ x : Set.Icc (0 : ℝ) 1,
      (x : ℝ) ∈ Set.Icc ((m.val : ℝ) / (n : ℝ)) (((m.val : ℝ) + 1) / (n : ℝ)) →
      σ x = p.eval (x : ℝ)}
  zero_mem' _ := ⟨0, by simp, fun _ _ ↦ by simp⟩
  add_mem' h₁ h₂ m := by
    rcases h₁ m with ⟨p₁, hp₁, heq₁⟩; rcases h₂ m with ⟨p₂, hp₂, heq₂⟩
    exact ⟨p₁ + p₂, (Polynomial.natDegree_add_le p₁ p₂).trans (max_le hp₁ hp₂),
      fun x hx ↦ by simp [heq₁ x hx, heq₂ x hx]⟩
  smul_mem' c _ h m := by
    rcases h m with ⟨p, hp, heq⟩
    exact ⟨c • p, (Polynomial.natDegree_smul_le c p).trans hp, fun x hx ↦ by simp [heq x hx]⟩

/-- Definitional carrier characterization of `femSpaceV`. -/
theorem femSpaceV_def (n r : ℕ) :
    (femSpaceV n r : Set C(Set.Icc (0 : ℝ) 1, ℝ)) =
      {σ | ∀ m : Fin n, ∃ p : Polynomial ℝ, p.natDegree ≤ r ∧ ∀ x : Set.Icc (0 : ℝ) 1,
        (x : ℝ) ∈ Set.Icc ((m.val : ℝ) / (n : ℝ)) (((m.val : ℝ) + 1) / (n : ℝ)) →
        σ x = p.eval (x : ℝ)} := by rfl

/-- Membership characterization for `femSpaceV n r`. -/
@[simp, grind =] theorem mem_femSpaceV_iff {n r : ℕ} {σ : C(Set.Icc (0 : ℝ) 1, ℝ)} :
    σ ∈ femSpaceV n r ↔ ∀ m : Fin n, ∃ p : Polynomial ℝ, p.natDegree ≤ r ∧
      ∀ x : Set.Icc (0 : ℝ) 1,
        (x : ℝ) ∈ Set.Icc ((m.val : ℝ) / (n : ℝ)) (((m.val : ℝ) + 1) / (n : ℝ)) →
        σ x = p.eval (x : ℝ) := by rfl

/-- Homogeneous-Dirichlet finite element subspace
$W_n^{(r)} = \{\sigma \in V_n^{(r)} \mid \sigma(0) = 0 \text{ and } \sigma(1) = 0\}$. -/
def femSpaceW (n r : ℕ) : Submodule ℝ C(Set.Icc (0 : ℝ) 1, ℝ) where
  carrier := {σ | σ ∈ femSpaceV n r ∧
    σ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 ∧ σ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 0}
  zero_mem' := ⟨(femSpaceV n r).zero_mem, rfl, rfl⟩
  add_mem' h₁ h₂ := ⟨(femSpaceV n r).add_mem h₁.1 h₂.1,
    by simp only [ContinuousMap.add_apply, h₁.2.1, h₂.2.1, add_zero],
    by simp only [ContinuousMap.add_apply, h₁.2.2, h₂.2.2, add_zero]⟩
  smul_mem' c _ h := ⟨(femSpaceV n r).smul_mem c h.1,
    by simp only [ContinuousMap.smul_apply, smul_eq_mul, h.2.1, mul_zero],
    by simp only [ContinuousMap.smul_apply, smul_eq_mul, h.2.2, mul_zero]⟩

/-- Definitional carrier characterization of `femSpaceW`. -/
theorem femSpaceW_def (n r : ℕ) :
    (femSpaceW n r : Set C(Set.Icc (0 : ℝ) 1, ℝ)) =
      {σ | σ ∈ femSpaceV n r ∧ σ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 ∧
        σ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 0} := by rfl

/-- Membership characterization for `femSpaceW n r`. -/
@[simp, grind =] theorem mem_femSpaceW_iff {n r : ℕ} {σ : C(Set.Icc (0 : ℝ) 1, ℝ)} :
    σ ∈ femSpaceW n r ↔ σ ∈ femSpaceV n r ∧ σ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 ∧
      σ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 0 := by rfl

/-- `femSpaceW n r` is a submodule of `femSpaceV n r`. -/
theorem femSpaceW_le_femSpaceV (n r : ℕ) : femSpaceW n r ≤ femSpaceV n r := fun _ h ↦ h.1

/-- Every element subinterval `[m / n, (m + 1) / n]` lies inside `[0, 1]`. -/
theorem elem_sub_Icc {n : ℕ} [NeZero n] (m : Fin n) :
    Set.Icc ((m.val : ℝ) / (n : ℝ)) (((m.val : ℝ) + 1) / (n : ℝ)) ⊆ Set.Icc (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  exact fun _ hx ↦ ⟨le_trans (by positivity) hx.1,
    hx.2.trans ((div_le_one hn).mpr (by exact_mod_cast Nat.succ_le_of_lt m.isLt))⟩

private lemma poly_eq_of_eval_eq_on_Icc {a b : ℝ} (hab : a < b) {p q : Polynomial ℝ}
    (heq : ∀ x ∈ Set.Icc a b, p.eval x = q.eval x) : p = q := by
  classical
  by_contra hne
  have hsub : Set.Icc a b ⊆ ((p - q).roots.toFinset : Set ℝ) := fun x hx ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne),
      Polynomial.IsRoot.def, Polynomial.eval_sub, heq x hx, sub_self]
  exact Set.Icc_infinite hab ((Finset.finite_toSet _).subset hsub)

/-- Linear map extracting the unique polynomial of degree at most `r` representing
`u ∈ femSpaceV n r` on element `[m / n, (m + 1) / n]`. -/
noncomputable def elemPoly (n r : ℕ) [NeZero n] (m : Fin n) : femSpaceV n r →ₗ[ℝ] Polynomial ℝ where
  toFun u := (u.2 m).choose
  map_add' u v := by
    refine poly_eq_of_eval_eq_on_Icc
      (div_lt_div_of_pos_right (lt_add_one (m.val : ℝ)) (Nat.cast_pos.mpr (NeZero.pos n)))
      fun x hx ↦ ?_
    have hx01 := elem_sub_Icc m hx
    simpa [Polynomial.eval_add, (u.2 m).choose_spec.2 ⟨x, hx01⟩ hx,
      (v.2 m).choose_spec.2 ⟨x, hx01⟩ hx] using (((u + v).2 m).choose_spec.2 ⟨x, hx01⟩ hx).symm
  map_smul' c u := by
    refine poly_eq_of_eval_eq_on_Icc
      (div_lt_div_of_pos_right (lt_add_one (m.val : ℝ)) (Nat.cast_pos.mpr (NeZero.pos n)))
      fun x hx ↦ ?_
    have hx01 := elem_sub_Icc m hx
    simpa [Polynomial.eval_smul, smul_eq_mul, (u.2 m).choose_spec.2 ⟨x, hx01⟩ hx] using
      (((c • u).2 m).choose_spec.2 ⟨x, hx01⟩ hx).symm

/-- Degree bound `(elemPoly n r m u).natDegree ≤ r`. -/
theorem elemPoly_natDegree_le (n r : ℕ) [NeZero n] (m : Fin n) (u : femSpaceV n r) :
    (elemPoly n r m u).natDegree ≤ r := (u.2 m).choose_spec.1

/-- `elemPoly n r m u` agrees with `u` on element `[m / n, (m + 1) / n]`. -/
theorem elemPoly_eval_of_mem (n r : ℕ) [NeZero n] (m : Fin n) (u : femSpaceV n r)
    (x : Set.Icc (0 : ℝ) 1)
    (hx : (x : ℝ) ∈ Set.Icc ((m.val : ℝ) / (n : ℝ)) (((m.val : ℝ) + 1) / (n : ℝ))) :
    (elemPoly n r m u).eval (x : ℝ) = u.1 x := ((u.2 m).choose_spec.2 x hx).symm

/-- Uniqueness of `elemPoly`: any polynomial agreeing with `u` on `[m / n, (m + 1) / n]` equals
`elemPoly n r m u`. -/
theorem elemPoly_eq_of_eval_eq (n r : ℕ) [NeZero n] (m : Fin n) (u : femSpaceV n r)
    {p : Polynomial ℝ}
    (hp : ∀ x : Set.Icc (0 : ℝ) 1,
      (x : ℝ) ∈ Set.Icc ((m.val : ℝ) / (n : ℝ)) (((m.val : ℝ) + 1) / (n : ℝ)) →
      u.1 x = p.eval (x : ℝ)) : elemPoly n r m u = p :=
  poly_eq_of_eval_eq_on_Icc
    (div_lt_div_of_pos_right (lt_add_one (m.val : ℝ)) (Nat.cast_pos.mpr (NeZero.pos n))) fun x hx ↦
      (elemPoly_eval_of_mem n r m u ⟨x, elem_sub_Icc m hx⟩ hx).trans (hp ⟨x, elem_sub_Icc m hx⟩ hx)

private noncomputable def elemIndex (n : ℕ) [NeZero n] (x : Set.Icc (0 : ℝ) 1) : Fin n :=
  ⟨min ⌊(n : ℝ) * (x : ℝ)⌋₊ (n - 1), by have := NeZero.pos n; omega⟩

private lemma mem_elem_elemIndex (n : ℕ) [NeZero n] (x : Set.Icc (0 : ℝ) 1) :
    (x : ℝ) ∈ Set.Icc (((elemIndex n x).val : ℝ) / (n : ℝ))
      ((((elemIndex n x).val : ℝ) + 1) / (n : ℝ)) := by
  have hn_pos : 0 < n := NeZero.pos n
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hx0 : 0 ≤ (n : ℝ) * (x : ℝ) := mul_nonneg hn.le x.2.1
  have hx1 : (n : ℝ) * (x : ℝ) ≤ (n : ℝ) := by nlinarith [x.2.2]
  dsimp only [elemIndex]
  by_cases hfl : ⌊(n : ℝ) * (x : ℝ)⌋₊ ≤ n - 1
  · rw [min_eq_left hfl]
    exact ⟨(div_le_iff₀ hn).mpr (by linarith [Nat.floor_le hx0]),
      (le_div_iff₀ hn).mpr (by linarith [Nat.lt_floor_add_one ((n : ℝ) * (x : ℝ))])⟩
  · rw [min_eq_right (by omega)]
    have hnx_eq : (n : ℝ) * (x : ℝ) = (n : ℝ) := le_antisymm hx1
      (le_trans (Nat.cast_le.mpr (by omega : n ≤ _)) (Nat.floor_le hx0))
    have hm1 : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn_pos
    have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    exact ⟨(div_le_iff₀ hn).mpr (by linarith), (le_div_iff₀ hn).mpr (by linarith)⟩

private lemma eval_eq_of_mem_both_elems {n : ℕ} [NeZero n] (P : Fin n → Polynomial ℝ)
    (hcompat : ∀ (m : Fin n) (hm : m.val + 1 < n),
      (P m).eval (((m.val : ℝ) + 1) / (n : ℝ)) =
        (P ⟨m.val + 1, hm⟩).eval (((m.val : ℝ) + 1) / (n : ℝ)))
    (m₁ m₂ : Fin n) {y : ℝ}
    (hy₁ : y ∈ Set.Icc ((m₁.val : ℝ) / (n : ℝ)) (((m₁.val : ℝ) + 1) / (n : ℝ)))
    (hy₂ : y ∈ Set.Icc ((m₂.val : ℝ) / (n : ℝ)) (((m₂.val : ℝ) + 1) / (n : ℝ))) :
    (P m₁).eval y = (P m₂).eval y := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hm12 : m₁.val ≤ m₂.val + 1 := by
    exact_mod_cast (div_le_div_iff_of_pos_right hn).mp (hy₁.1.trans hy₂.2)
  have hm21 : m₂.val ≤ m₁.val + 1 := by
    exact_mod_cast (div_le_div_iff_of_pos_right hn).mp (hy₂.1.trans hy₁.2)
  rcases lt_trichotomy m₁.val m₂.val with hlt | heq | hgt
  · have hm : m₁.val + 1 < n := by have := m₂.isLt; omega
    have hm₂_eq : m₂ = ⟨m₁.val + 1, hm⟩ := Fin.ext (by dsimp; omega)
    have hm₂_val : (m₂.val : ℝ) = (m₁.val : ℝ) + 1 := by
      rw [hm₂_eq]; exact_mod_cast rfl
    rw [hm₂_eq, show y = ((m₁.val : ℝ) + 1) / (n : ℝ) by
      linarith [hy₁.2, hy₂.1, congrArg (· / (n : ℝ)) hm₂_val]]
    exact hcompat m₁ hm
  · rw [Fin.ext heq]
  · have hm : m₂.val + 1 < n := by have := m₁.isLt; omega
    have hm₁_eq : m₁ = ⟨m₂.val + 1, hm⟩ := Fin.ext (by dsimp; omega)
    have hm₁_val : (m₁.val : ℝ) = (m₂.val : ℝ) + 1 := by
      rw [hm₁_eq]; exact_mod_cast rfl
    rw [hm₁_eq, show y = ((m₂.val : ℝ) + 1) / (n : ℝ) by
      linarith [hy₂.2, hy₁.1, congrArg (· / (n : ℝ)) hm₁_val]]
    exact (hcompat m₂ hm).symm

private noncomputable def mkPiecewisePoly (n : ℕ) [NeZero n] (P : Fin n → Polynomial ℝ)
    (hcompat : ∀ (m : Fin n) (hm : m.val + 1 < n),
      (P m).eval (((m.val : ℝ) + 1) / (n : ℝ)) =
        (P ⟨m.val + 1, hm⟩).eval (((m.val : ℝ) + 1) / (n : ℝ))) :
    C(Set.Icc (0 : ℝ) 1, ℝ) := by
  let f : Set.Icc (0 : ℝ) 1 → ℝ := fun x ↦ (P (elemIndex n x)).eval (x : ℝ)
  refine ⟨f, continuous_iff_isClosed.mpr fun F hF ↦ ?_⟩
  let S : Fin n → Set (Set.Icc (0 : ℝ) 1) := fun m ↦
    Subtype.val ⁻¹' Set.Icc ((m.val : ℝ) / (n : ℝ)) (((m.val : ℝ) + 1) / (n : ℝ))
  have hcov : f ⁻¹' F =
      ⋃ m : Fin n, S m ∩ (fun x : Set.Icc (0 : ℝ) 1 ↦ (P m).eval (x : ℝ)) ⁻¹' F := by
    ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, S]
    refine ⟨fun hxF ↦ ⟨elemIndex n x, mem_elem_elemIndex n x, hxF⟩, fun ⟨m, hxm, hxF⟩ ↦ ?_⟩
    change (P (elemIndex n x)).eval (x : ℝ) ∈ F
    rwa [eval_eq_of_mem_both_elems P hcompat (elemIndex n x) m (mem_elem_elemIndex n x) hxm]
  rw [hcov]
  exact isClosed_iUnion_of_finite fun m ↦
    (isClosed_Icc.preimage continuous_subtype_val).inter
      (hF.preimage ((P m).continuous.comp continuous_subtype_val))

private lemma mkPiecewisePoly_apply_of_mem (n : ℕ) [NeZero n] (P : Fin n → Polynomial ℝ)
    (hcompat : ∀ (m : Fin n) (hm : m.val + 1 < n),
      (P m).eval (((m.val : ℝ) + 1) / (n : ℝ)) =
        (P ⟨m.val + 1, hm⟩).eval (((m.val : ℝ) + 1) / (n : ℝ)))
    (m : Fin n) (x : Set.Icc (0 : ℝ) 1)
    (hx : (x : ℝ) ∈ Set.Icc ((m.val : ℝ) / (n : ℝ)) (((m.val : ℝ) + 1) / (n : ℝ))) :
    mkPiecewisePoly n P hcompat x = (P m).eval (x : ℝ) :=
  eval_eq_of_mem_both_elems P hcompat (elemIndex n x) m (mem_elem_elemIndex n x) hx

end SpacesAndElemPoly

/-! ### 3. Global Nodal Basis $\phi_j^{n, r}$ and Interior Basis of $W_n^{(r)}$ -/

section NodalBasis

/-- Local polynomial restriction of the $j$-th global nodal basis function $\phi_j^{n, r}$ to
element $m \in \{0, \dots, n - 1\}$. -/
noncomputable def femNodalElemPoly (n r : ℕ) (j : Fin (n * r + 1)) (m : Fin n) : Polynomial ℝ :=
  if h : m.val * r ≤ j.val ∧ j.val ≤ m.val * r + r then
    (refLagrangePoly r ⟨j.val - m.val * r, by omega⟩).comp
      (Polynomial.C (n : ℝ) * Polynomial.X - Polynomial.C (m.val : ℝ))
  else 0
/-- Unfolded definition of `femNodalElemPoly`. -/
theorem femNodalElemPoly_def (n r : ℕ) (j : Fin (n * r + 1)) (m : Fin n) :
    femNodalElemPoly n r j m =
      if h : m.val * r ≤ j.val ∧ j.val ≤ m.val * r + r then
        (refLagrangePoly r ⟨j.val - m.val * r, by omega⟩).comp
          (Polynomial.C (n : ℝ) * Polynomial.X - Polynomial.C (m.val : ℝ))
      else 0 := by rfl

private lemma natDegree_femNodalElemPoly_le (n r : ℕ) (j : Fin (n * r + 1)) (m : Fin n) :
    (femNodalElemPoly n r j m).natDegree ≤ r := by
  rw [femNodalElemPoly_def]; split_ifs with h
  · have hlin :
        (Polynomial.C (n : ℝ) * Polynomial.X - Polynomial.C (m.val : ℝ)).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
    exact (Polynomial.natDegree_comp.trans_le (Nat.mul_le_mul_left _ hlin)).trans
      (by simp [natDegree_refLagrangePoly])
  · simp

private lemma femKnot_mem_elem (n r : ℕ) [NeZero n] [NeZero r] (m : Fin n) (l : Fin (r + 1)) :
    femKnot n r ⟨m.val * r + l.val, by have := m.isLt; have := l.isLt; nlinarith⟩ ∈
      Set.Icc ((m.val : ℝ) / (n : ℝ)) (((m.val : ℝ) + 1) / (n : ℝ)) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hnr : (0 : ℝ) < ((n * r : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos n) (NeZero.pos r))
  have hl : (l.val : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp l.isLt
  rw [femKnot_apply, Set.mem_Icc]
  exact ⟨(div_le_div_iff₀ hn hnr).mpr (by push_cast; nlinarith),
    (div_le_div_iff₀ hnr hn).mpr (by push_cast; nlinarith)⟩

private lemma eval_femNodalElemPoly_at_knot (n r : ℕ) [NeZero n] [NeZero r]
    (j : Fin (n * r + 1)) (m : Fin n) (l : Fin (r + 1)) :
    (femNodalElemPoly n r j m).eval
        (femKnot n r ⟨m.val * r + l.val, by have := m.isLt; have := l.isLt; nlinarith⟩) =
      if m.val * r + l.val = j.val then 1 else 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hmap : (n : ℝ) *
      femKnot n r ⟨m.val * r + l.val, by have := m.isLt; have := l.isLt; nlinarith⟩ -
      (m.val : ℝ) = (l.val : ℝ) / (r : ℝ) := by
    rw [femKnot_apply]; push_cast; field_simp [hn, hr]; ring
  rw [femNodalElemPoly_def]; split_ifs with h hjl
  · simp [Polynomial.eval_comp, hmap, refLagrangePoly_eval_node,
      show (⟨j.val - m.val * r, by omega⟩ : Fin (r + 1)) = l from Fin.ext (by dsimp; omega)]
  · have hkl : (⟨j.val - m.val * r, by omega⟩ : Fin (r + 1)) ≠ l :=
      fun heq ↦ hjl (by have hv := congrArg Fin.val heq; dsimp at hv; omega)
    simp [Polynomial.eval_comp, hmap, refLagrangePoly_eval_node, hkl]
  · exfalso; have := l.isLt; omega
  · simp

private lemma femNodalElemPoly_interface_compat (n r : ℕ) [NeZero n] [NeZero r]
    (j : Fin (n * r + 1)) (m : Fin n) (hm : m.val + 1 < n) :
    (femNodalElemPoly n r j m).eval (((m.val : ℝ) + 1) / (n : ℝ)) =
      (femNodalElemPoly n r j ⟨m.val + 1, hm⟩).eval (((m.val : ℝ) + 1) / (n : ℝ)) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  let m' : Fin n := ⟨m.val + 1, hm⟩
  have hkL : ((m.val : ℝ) + 1) / (n : ℝ) = femKnot n r
      ⟨m.val * r + (Fin.last r).val, by have := m.isLt; dsimp [Fin.val_last]; nlinarith⟩ := by
    rw [femKnot_apply]; dsimp [Fin.val_last]; push_cast; field_simp [hn, hr]
  have hkR : ((m.val : ℝ) + 1) / (n : ℝ) = femKnot n r
      ⟨m'.val * r + (0 : Fin (r + 1)).val, by have := m'.isLt; dsimp; nlinarith⟩ := by
    rw [femKnot_apply]; dsimp [m']; push_cast; field_simp [hn, hr]
  conv_lhs => rw [hkL, eval_femNodalElemPoly_at_knot n r j m (Fin.last r)]
  conv_rhs => rw [hkR, eval_femNodalElemPoly_at_knot n r j m' 0]
  have hmr : m.val * r + (Fin.last r).val = m'.val * r + (0 : Fin (r + 1)).val := by
    dsimp [m', Fin.val_last]; ring
  exact if_congr (by rw [hmr]) rfl rfl

/-- Global 1D $\mathbb{Q}_r$ Lagrangian nodal basis function
$\phi_j^{n, r} \in C([0, 1], \mathbb{R})$ for $j \in \{0, \dots, nr\}$. -/
noncomputable def femNodalBasis (n r : ℕ) [NeZero n] [NeZero r] (j : Fin (n * r + 1)) :
    C(Set.Icc (0 : ℝ) 1, ℝ) :=
  mkPiecewisePoly n (femNodalElemPoly n r j) (femNodalElemPoly_interface_compat n r j)

/-- Elementwise polynomial characterization of `femNodalBasis` on `[m / n, (m + 1) / n]`. -/
theorem femNodalBasis_def (n r : ℕ) [NeZero n] [NeZero r] (j : Fin (n * r + 1))
    (m : Fin n) (x : Set.Icc (0 : ℝ) 1)
    (hx : (x : ℝ) ∈ Set.Icc ((m.val : ℝ) / (n : ℝ)) (((m.val : ℝ) + 1) / (n : ℝ))) :
    femNodalBasis n r j x = (femNodalElemPoly n r j m).eval (x : ℝ) :=
  mkPiecewisePoly_apply_of_mem n (femNodalElemPoly n r j)
    (femNodalElemPoly_interface_compat n r j) m x hx

/-- Explicit piecewise evaluation of `femNodalBasis n r j` on element `[m / n, (m + 1) / n]`. -/
theorem femNodalBasis_apply_of_mem_elem (n r : ℕ) [NeZero n] [NeZero r]
    (j : Fin (n * r + 1)) (m : Fin n) (x : Set.Icc (0 : ℝ) 1)
    (hx : (x : ℝ) ∈ Set.Icc ((m.val : ℝ) / (n : ℝ)) (((m.val : ℝ) + 1) / (n : ℝ))) :
    femNodalBasis n r j x =
      if h : m.val * r ≤ j.val ∧ j.val ≤ m.val * r + r then
        (refLagrangePoly r ⟨j.val - m.val * r, by omega⟩).eval ((n : ℝ) * (x : ℝ) - (m.val : ℝ))
      else 0 := by
  rw [femNodalBasis_def n r j m x hx, femNodalElemPoly_def]
  split_ifs with h <;> simp [Polynomial.eval_comp]

/-- Every global nodal basis function `femNodalBasis n r j` belongs to `femSpaceV n r`. -/
theorem femNodalBasis_mem_femSpaceV (n r : ℕ) [NeZero n] [NeZero r] (j : Fin (n * r + 1)) :
    femNodalBasis n r j ∈ femSpaceV n r := fun m ↦
  ⟨femNodalElemPoly n r j m, natDegree_femNodalElemPoly_le n r j m,
    fun x hx ↦ femNodalBasis_def n r j m x hx⟩

/-- Local polynomial identity
`elemPoly n r m ⟨femNodalBasis n r j, ...⟩ = femNodalElemPoly n r j m`. -/
theorem elemPoly_femNodalBasis (n r : ℕ) [NeZero n] [NeZero r] (j : Fin (n * r + 1)) (m : Fin n) :
    elemPoly n r m ⟨femNodalBasis n r j, femNodalBasis_mem_femSpaceV n r j⟩ =
      femNodalElemPoly n r j m :=
  elemPoly_eq_of_eval_eq n r m _ fun x hx ↦ femNodalBasis_def n r j m x hx

/-- Cardinal Kronecker-delta property $\phi_j^{n, r}(\xi_i) = \delta_{i, j}$ at uniform knots. -/
theorem femNodalBasis_femKnot (n r : ℕ) [NeZero n] [NeZero r] (i j : Fin (n * r + 1)) :
    femNodalBasis n r j ⟨femKnot n r i, femKnot_mem_Icc n r i⟩ = if i = j then 1 else 0 := by
  have hn_pos : 0 < n := NeZero.pos n
  have hr_pos : 0 < r := NeZero.pos r
  have hex : ∃ (m : Fin n) (l : Fin (r + 1)), m.val * r + l.val = i.val := by
    by_cases hi : i.val < n * r
    · exact ⟨⟨i.val / r, (Nat.div_lt_iff_lt_mul hr_pos).mpr hi⟩,
        ⟨i.val % r, (Nat.mod_lt _ hr_pos).trans (Nat.lt_succ_self r)⟩,
        by dsimp only; rw [Nat.mul_comm, Nat.div_add_mod]⟩
    · have hi_eq : i.val = n * r := by have := i.isLt; omega
      exact ⟨⟨n - 1, by omega⟩, Fin.last r, by
        dsimp only [Fin.val_last]
        rw [hi_eq, Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left r hn_pos)]⟩
  rcases hex with ⟨m, l, hml⟩
  let i' : Fin (n * r + 1) := ⟨m.val * r + l.val, by have := m.isLt; have := l.isLt; nlinarith⟩
  rw [show i = i' from Fin.ext hml.symm, femNodalBasis_def n r j m _ (femKnot_mem_elem n r m l),
    eval_femNodalElemPoly_at_knot n r j m l]
  exact if_congr (by simp [i', Fin.ext_iff]) rfl rfl

/-- Boundary evaluation of `femNodalBasis n r j` at `0`. -/
theorem femNodalBasis_zero_left (n r : ℕ) [NeZero n] [NeZero r] (j : Fin (n * r + 1)) :
    femNodalBasis n r j ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = if 0 = j then 1 else 0 := by
  rw [show (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1) =
    ⟨femKnot n r 0, femKnot_mem_Icc n r 0⟩ from Subtype.ext (femKnot_zero n r).symm,
    femNodalBasis_femKnot]

/-- Boundary evaluation of `femNodalBasis n r j` at `1`. -/
theorem femNodalBasis_one_left (n r : ℕ) [NeZero n] [NeZero r] (j : Fin (n * r + 1)) :
    femNodalBasis n r j ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ =
      if Fin.last (n * r) = j then 1 else 0 := by
  rw [show (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1) =
    ⟨femKnot n r (Fin.last (n * r)), femKnot_mem_Icc n r (Fin.last (n * r))⟩ from
      Subtype.ext (femKnot_last n r).symm, femNodalBasis_femKnot]

/-- Partition of unity $\sum_{j = 0}^{nr} \phi_j^{n, r}(x) = 1$ on `[0, 1]`. -/
theorem sum_femNodalBasis (n r : ℕ) [NeZero n] [NeZero r] (x : Set.Icc (0 : ℝ) 1) :
    ∑ j : Fin (n * r + 1), femNodalBasis n r j x = 1 := by
  let m := elemIndex n x
  have hx := mem_elem_elemIndex n x
  let emb : Fin (r + 1) → Fin (n * r + 1) :=
    fun k ↦ ⟨m.val * r + k.val, by have := m.isLt; have := k.isLt; nlinarith⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image fun k₁ _ k₂ _ h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)]
    have hterm : ∀ k : Fin (r + 1), femNodalBasis n r (emb k) x =
        (refLagrangePoly r k).eval ((n : ℝ) * (x : ℝ) - (m.val : ℝ)) := fun k ↦ by
      rw [femNodalBasis_apply_of_mem_elem n r (emb k) m x hx]
      have hk : (emb k).val = m.val * r + k.val := rfl
      split_ifs with h
      · rw [show (⟨(emb k).val - m.val * r, by omega⟩ : Fin (r + 1)) = k from
          Fin.ext (by dsimp; rw [hk]; omega)]
      · exfalso; rw [hk] at h; have := k.isLt; omega
    simp_rw [hterm, ← Polynomial.eval_finsetSum, sum_refLagrangePoly, Polynomial.eval_one]
  · intro j _ hj
    rw [femNodalBasis_apply_of_mem_elem n r j m x hx]; split_ifs with h
    · exact absurd (Finset.mem_image.mpr ⟨⟨j.val - m.val * r, by omega⟩, Finset.mem_univ _,
        Fin.ext (by dsimp [emb]; omega)⟩) hj
    · rfl

/-- Nodal interpolation identity on `femSpaceV n r`: every $\sigma \in V_n^{(r)}$ equals
$\sum_{j = 0}^{nr} \sigma(\xi_j) \phi_j^{n, r}$. -/
theorem eq_sum_femKnot_smul_femNodalBasis (n r : ℕ) [NeZero n] [NeZero r]
    {σ : C(Set.Icc (0 : ℝ) 1, ℝ)} (hσ : σ ∈ femSpaceV n r) :
    σ = ∑ j : Fin (n * r + 1),
      σ ⟨femKnot n r j, femKnot_mem_Icc n r j⟩ • femNodalBasis n r j := by
  let g : C(Set.Icc (0 : ℝ) 1, ℝ) := ∑ j : Fin (n * r + 1),
    σ ⟨femKnot n r j, femKnot_mem_Icc n r j⟩ • femNodalBasis n r j
  have hg : g ∈ femSpaceV n r := Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (femNodalBasis_mem_femSpaceV n r j)
  have hknot : ∀ i : Fin (n * r + 1),
      (σ - g) ⟨femKnot n r i, femKnot_mem_Icc n r i⟩ = 0 := fun i ↦ by
    simp only [ContinuousMap.sub_apply, g, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, femNodalBasis_femKnot]
    rw [Finset.sum_eq_single i]; · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro habs; exact absurd (Finset.mem_univ i) habs
  ext x; rw [← sub_eq_zero]; change (σ - g) x = 0
  let d : femSpaceV n r := ⟨σ - g, (femSpaceV n r).sub_mem hσ hg⟩
  let m := elemIndex n x
  let locNode : Fin (r + 1) → ℝ := fun l ↦
    femKnot n r ⟨m.val * r + l.val, by have := m.isLt; have := l.isLt; nlinarith⟩
  have hinj : Set.InjOn locNode (Finset.univ : Finset (Fin (r + 1))) := fun l₁ _ l₂ _ heq ↦
    Fin.ext (by have := congrArg Fin.val (injective_femKnot n r heq); dsimp at this; omega)
  have hp0 : elemPoly n r m d = 0 := by
    rw [Lagrange.eq_interpolate hinj (degree_lt_card_ref r (elemPoly_natDegree_le n r m d))]
    have hvals : (fun l : Fin (r + 1) ↦ (elemPoly n r m d).eval (locNode l)) = 0 := funext fun l ↦
      (elemPoly_eval_of_mem n r m d ⟨locNode l, femKnot_mem_Icc n r _⟩
        (femKnot_mem_elem n r m l)).trans (hknot _)
    rw [hvals, map_zero]
  change d.1 x = 0
  rw [← elemPoly_eval_of_mem n r m d x (mem_elem_elemIndex n x), hp0, Polynomial.eval_zero]

/-- Linear independence of `femNodalBasis n r` over `ℝ`. -/
theorem linearIndependent_femNodalBasis (n r : ℕ) [NeZero n] [NeZero r] :
    LinearIndependent ℝ (femNodalBasis n r) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hev := congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦
    f ⟨femKnot n r i, femKnot_mem_Icc n r i⟩) hc
  simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    femNodalBasis_femKnot, ContinuousMap.zero_apply] at hev
  rw [Finset.sum_eq_single i] at hev
  · simpa using hev
  · intro j _ hji; simp [Ne.symm hji]
  · intro habs; exact absurd (Finset.mem_univ i) habs

/-- Global nodal `ℝ`-basis of `femSpaceV n r`. -/
noncomputable def femNodalBasisV (n r : ℕ) [NeZero n] [NeZero r] :
    Module.Basis (Fin (n * r + 1)) ℝ (femSpaceV n r) :=
  Module.Basis.mk (v := fun j ↦ ⟨femNodalBasis n r j, femNodalBasis_mem_femSpaceV n r j⟩)
    (Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      have hc' := congrArg (femSpaceV n r).subtype hc
      rw [map_sum, map_zero] at hc'; simp only [map_smul, Submodule.subtype_apply] at hc'
      exact Fintype.linearIndependent_iff.mp (linearIndependent_femNodalBasis n r) c hc' i)
    fun ⟨σ, hσ⟩ _ ↦ by
      rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨fun j ↦ σ ⟨femKnot n r j, femKnot_mem_Icc n r j⟩,
        (femSpaceV n r).subtype_injective <| by
          rw [map_sum]; simp only [map_smul, Submodule.subtype_apply]
          exact (eq_sum_femKnot_smul_femNodalBasis n r hσ).symm⟩

/-- Underlying continuous function of `femNodalBasisV n r j`. -/
@[simp] theorem coe_femNodalBasisV (n r : ℕ) [NeZero n] [NeZero r] (j : Fin (n * r + 1)) :
    ((femNodalBasisV n r j : femSpaceV n r) : C(Set.Icc (0 : ℝ) 1, ℝ)) = femNodalBasis n r j := by
  simp [femNodalBasisV]

/-- Exact dimension $\dim_{\mathbb{R}} V_n^{(r)} = nr + 1$. -/
theorem finrank_femSpaceV (n r : ℕ) [NeZero n] [NeZero r] :
    Module.finrank ℝ (femSpaceV n r) = n * r + 1 := by
  rw [Module.finrank_eq_card_basis (femNodalBasisV n r), Fintype.card_fin]

/-- Embedding of interior DOF indices `0, ..., nr - 2` into global knot indices `1, ..., nr - 1`. -/
def femInteriorIndex {n r : ℕ} (i : Fin (n * r - 1)) : Fin (n * r + 1) := ⟨i.val + 1, by omega⟩
/-- Unfolded definition of `femInteriorIndex`. -/
theorem femInteriorIndex_def {n r : ℕ} (i : Fin (n * r - 1)) :
    femInteriorIndex i = ⟨i.val + 1, by omega⟩ := by rfl
/-- Underlying natural-number value of `femInteriorIndex i`. -/
@[simp] theorem femInteriorIndex_val {n r : ℕ} (i : Fin (n * r - 1)) :
    (femInteriorIndex i).val = i.val + 1 := by rfl
/-- `femInteriorIndex i` is never `0`. -/
theorem femInteriorIndex_ne_zero {n r : ℕ} (i : Fin (n * r - 1)) : femInteriorIndex i ≠ 0 :=
  fun h ↦ by have := congrArg Fin.val h; simp at this
/-- `femInteriorIndex i` is never `Fin.last (n * r)`. -/
theorem femInteriorIndex_ne_last {n r : ℕ} (i : Fin (n * r - 1)) :
    femInteriorIndex i ≠ Fin.last (n * r) := fun h ↦ by
  have hv := congrArg Fin.val h; rw [femInteriorIndex_val, Fin.val_last] at hv
  have := i.isLt; omega

/-- Interior nodal basis functions $\phi_1^{n, r}, \dots, \phi_{nr - 1}^{n, r}$ of $W_n^{(r)}$. -/
noncomputable def femInteriorBasis (n r : ℕ) [NeZero n] [NeZero r]
    (i : Fin (n * r - 1)) : C(Set.Icc (0 : ℝ) 1, ℝ) := femNodalBasis n r (femInteriorIndex i)
/-- Unfolded function definition of `femInteriorBasis`. -/
theorem femInteriorBasis_def (n r : ℕ) [NeZero n] [NeZero r] :
    femInteriorBasis n r = fun i ↦ femNodalBasis n r (femInteriorIndex i) := by rfl
/-- Pointwise evaluation of `femInteriorBasis`. -/
theorem femInteriorBasis_eq (n r : ℕ) [NeZero n] [NeZero r] (i : Fin (n * r - 1)) :
    femInteriorBasis n r i = femNodalBasis n r (femInteriorIndex i) := by rfl
/-- Pointwise evaluation of `femInteriorBasis` at `x ∈ [0, 1]`. -/
@[simp] theorem femInteriorBasis_apply (n r : ℕ) [NeZero n] [NeZero r]
    (i : Fin (n * r - 1)) (x : Set.Icc (0 : ℝ) 1) :
    femInteriorBasis n r i x = femNodalBasis n r (femInteriorIndex i) x := by rfl

/-- Every interior nodal basis function belongs to `femSpaceV n r`. -/
theorem femInteriorBasis_mem_femSpaceV (n r : ℕ) [NeZero n] [NeZero r] (i : Fin (n * r - 1)) :
    femInteriorBasis n r i ∈ femSpaceV n r := by
  rw [femInteriorBasis_eq]; exact femNodalBasis_mem_femSpaceV n r (femInteriorIndex i)

/-- Every interior nodal basis function belongs to `femSpaceW n r`. -/
theorem femInteriorBasis_mem_femSpaceW (n r : ℕ) [NeZero n] [NeZero r] (i : Fin (n * r - 1)) :
    femInteriorBasis n r i ∈ femSpaceW n r :=
  ⟨femInteriorBasis_mem_femSpaceV n r i,
    by rw [femInteriorBasis_apply, femNodalBasis_zero_left]
       exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm (femInteriorIndex_ne_zero i),
    by rw [femInteriorBasis_apply, femNodalBasis_one_left]
       exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm (femInteriorIndex_ne_last i)⟩

/-- Nodal expansion of every $\sigma \in W_n^{(r)}$ in `femInteriorBasis n r`. -/
theorem eq_sum_femInteriorBasis (n r : ℕ) [NeZero n] [NeZero r]
    {σ : C(Set.Icc (0 : ℝ) 1, ℝ)} (hσ : σ ∈ femSpaceW n r) :
    σ = ∑ i : Fin (n * r - 1),
      σ ⟨femKnot n r (femInteriorIndex i), femKnot_mem_Icc n r (femInteriorIndex i)⟩ •
        femInteriorBasis n r i := by
  conv_lhs => rw [eq_sum_femKnot_smul_femNodalBasis n r hσ.1]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image femInteriorIndex))]
  · rw [Finset.sum_image fun i₁ _ i₂ _ h ↦
        Fin.ext (by have := congrArg Fin.val h; simp at this; omega)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← femInteriorBasis_eq]
  · intro j _ hj
    by_cases hj0 : j = 0
    · subst hj0
      have hk0 : (⟨femKnot n r 0, femKnot_mem_Icc n r 0⟩ : Set.Icc (0 : ℝ) 1) =
          ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext (femKnot_zero n r)
      rw [hk0, hσ.2.1, zero_smul]
    · by_cases hjl : j = Fin.last (n * r)
      · subst hjl
        have hkl : (⟨femKnot n r (Fin.last (n * r)), femKnot_mem_Icc n r _⟩ : Set.Icc (0 : ℝ) 1) =
            ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext (femKnot_last n r)
        rw [hkl, hσ.2.2, zero_smul]
      · exfalso
        have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
        have hj_lt : j.val < n * r :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) fun h ↦ hjl (Fin.ext h)
        exact hj (Finset.mem_image.mpr ⟨⟨j.val - 1, by omega⟩, Finset.mem_univ _,
          Fin.ext (by rw [femInteriorIndex_val]; dsimp; omega)⟩)

/-- Linear independence of `femInteriorBasis n r` over `ℝ`. -/
theorem linearIndependent_femInteriorBasis (n r : ℕ) [NeZero n] [NeZero r] :
    LinearIndependent ℝ (femInteriorBasis n r) := by
  rw [femInteriorBasis_def]
  exact (linearIndependent_femNodalBasis n r).comp femInteriorIndex
    fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

/-- Interior nodal `ℝ`-basis of `femSpaceW n r`. -/
noncomputable def femInteriorBasisW (n r : ℕ) [NeZero n] [NeZero r] :
    Module.Basis (Fin (n * r - 1)) ℝ (femSpaceW n r) :=
  Module.Basis.mk (v := fun i ↦ ⟨femInteriorBasis n r i, femInteriorBasis_mem_femSpaceW n r i⟩)
    (Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      have hc' := congrArg (femSpaceW n r).subtype hc
      rw [map_sum, map_zero] at hc'; simp only [map_smul, Submodule.subtype_apply] at hc'
      exact Fintype.linearIndependent_iff.mp (linearIndependent_femInteriorBasis n r) c hc' i)
    fun ⟨σ, hσ⟩ _ ↦ by
      rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨fun i ↦ σ ⟨femKnot n r (femInteriorIndex i), femKnot_mem_Icc n r _⟩,
        (femSpaceW n r).subtype_injective <| by
          rw [map_sum]; simp only [map_smul, Submodule.subtype_apply]
          exact (eq_sum_femInteriorBasis n r hσ).symm⟩

/-- Underlying continuous function of `femInteriorBasisW n r i`. -/
@[simp] theorem coe_femInteriorBasisW (n r : ℕ) [NeZero n] [NeZero r] (i : Fin (n * r - 1)) :
    ((femInteriorBasisW n r i : femSpaceW n r) : C(Set.Icc (0 : ℝ) 1, ℝ)) =
      femInteriorBasis n r i := by simp [femInteriorBasisW]

/-- Exact dimension $\dim_{\mathbb{R}} W_n^{(r)} = nr - 1$. -/
theorem finrank_femSpaceW (n r : ℕ) [NeZero n] [NeZero r] :
    Module.finrank ℝ (femSpaceW n r) = n * r - 1 := by
  rw [Module.finrank_eq_card_basis (femInteriorBasisW n r), Fintype.card_fin]

end NodalBasis

end Papers.arxiv_2101_06434
