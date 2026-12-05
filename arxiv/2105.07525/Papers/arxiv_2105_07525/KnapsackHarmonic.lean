module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Hakoniemi, "Monomial-size vs.
   Bit-complexity in Sums-of-Squares and Polynomial Calculus", arXiv:2105.07525,
   https://arxiv.org/abs/2105.07525. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07525.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Knapsack Pseudo-Expectation and Harmonic Decomposition

This module builds Grigoriev's (2001a) symmetric moment functional `grigEval`, the induced
bilinear form `grigBilin` on subset functions `Finset (Fin N) → ℝ`, the Boolean Johnson-scheme
raising and lowering operators `upOp` and `downOp`, and the harmonic decomposition
`exists_harmonic_decomp` together with the eigenvalue action `grigBilin_upOp_iter_left`.

These results are consumed by `Papers.arxiv_2105_07525.KnapsackLowerBound` to prove the
unconditional linear SOS degree lower bound for `KNAPSACK(2n, n + ε)` under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2105_07525.grigE`: recursive symmetric moment sequence `k^{↓t} / N^{↓t}`.
* `Papers.arxiv_2105_07525.grigEval`: symmetric linear functional on `MvPolynomial (Fin N) ℝ`.
* `Papers.arxiv_2105_07525.grigBilin`: induced bilinear form on `Finset (Fin N) → ℝ`.
* `Papers.arxiv_2105_07525.downOp`, `Papers.arxiv_2105_07525.upOp`: lowering and raising
  operators on the Boolean lattice `Finset (Fin N)`.

## Main results

* `Papers.arxiv_2105_07525.grigEval_mul_knapsack`: `grigEval` annihilates low-degree multiples
  of `∑ X_j - k`.
* `Papers.arxiv_2105_07525.exists_harmonic_decomp`: harmonic decomposition of homogeneous
  degree-`t` subset functions for `2 * t ≤ N`.
* `Papers.arxiv_2105_07525.grigBilin_upOp_iter_left`: iterated action of `upOp` inside
  `grigBilin`.
-/

public section

namespace Papers.arxiv_2105_07525

open MvPolynomial

/-- Recursive symmetric moment sequence `e_t = k^{↓t} / N^{↓t}` for `t ≤ N`. -/
noncomputable def grigE (N : ℕ) (k : ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => if t < N then ((k - (t : ℝ)) / ((N : ℝ) - (t : ℝ))) * grigE N k t else 0

theorem grigE_zero (N : ℕ) (k : ℝ) : grigE N k 0 = 1 := by rfl

theorem grigE_succ_of_lt {N : ℕ} {k : ℝ} {t : ℕ} (ht : t < N) :
    grigE N k (t + 1) = ((k - (t : ℝ)) / ((N : ℝ) - (t : ℝ))) * grigE N k t := by
  simp [grigE, ht]

theorem grigE_closed_form {N : ℕ} {k : ℝ} :
    ∀ t ≤ N,
      grigE N k t =
        (∏ j ∈ Finset.range t, (k - (j : ℝ))) /
        (∏ j ∈ Finset.range t, ((N : ℝ) - (j : ℝ))) := by
  intro t
  induction t with
  | zero => intro _; simp [grigE]
  | succ t ih =>
    intro ht
    rw [grigE_succ_of_lt (Nat.lt_of_succ_le ht), ih (Nat.le_of_succ_le ht),
      Finset.prod_range_succ, Finset.prod_range_succ, div_mul_div_comm]
    congr 1 <;> ring

theorem grigE_knapsack_step {N : ℕ} {k : ℝ} {t : ℕ} (ht : t < N) :
    (t : ℝ) * grigE N k t + ((N : ℝ) - (t : ℝ)) * grigE N k (t + 1) = k * grigE N k t := by
  rw [grigE_succ_of_lt ht]
  have hne : ((N : ℝ) - (t : ℝ)) ≠ 0 := by
    have : (t : ℝ) < (N : ℝ) := by exact_mod_cast ht
    linarith
  field_simp
  ring

private theorem card_filter_not_fin {N : ℕ} (A : Finset (Fin N)) :
    ((Finset.univ.filter fun j : Fin N => j ∉ A).card : ℝ) = (N : ℝ) - (A.card : ℝ) := by
  have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
    (fun j => j ∈ A) (f := fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at hsum
  have hf : (Finset.univ.filter fun j : Fin N => j ∈ A).card = A.card := by
    congr 1; ext j; simp
  have hR : (A.card : ℝ) + ((Finset.univ.filter fun j : Fin N => j ∉ A).card : ℝ) = (N : ℝ) := by
    exact_mod_cast (by omega : A.card + (Finset.univ.filter fun j : Fin N => j ∉ A).card = N)
  linarith

/-- The symmetric linear functional `E(monomial m c) = c * grigE N k m.support.card`. -/
noncomputable def grigEval (N : ℕ) (k : ℝ) : MvPolynomial (Fin N) ℝ →ₗ[ℝ] ℝ where
  toFun p := ∑ m ∈ p.support, p.coeff m * grigE N k m.support.card
  map_add' p q := by
    classical
    have hsub1 : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
    have hsub2 : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
    have hsub3 : (p + q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
    rw [Finset.sum_subset hsub3 (fun m _ hm => by
          rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul]),
        Finset.sum_subset hsub1 (fun m _ hm => by
          rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul]),
        Finset.sum_subset hsub2 (fun m _ hm => by
          rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul]),
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]
  map_smul' c p := by
    classical
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    have hsub : (c • p).support ⊆ p.support := by
      intro m hm
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro h0
      apply hm
      rw [MvPolynomial.coeff_smul, smul_eq_mul, h0, mul_zero]
    rw [Finset.sum_subset hsub (fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul])]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

theorem grigEval_monomial {N : ℕ} {k : ℝ} (m : Monomial (Fin N)) (c : ℝ) :
    grigEval N k (monomial m c) = c * grigE N k m.support.card := by
  classical
  change ∑ s ∈ (monomial m c).support, (monomial m c).coeff s * grigE N k s.support.card = _
  by_cases hc : c = 0
  · simp [hc]
  · rw [MvPolynomial.support_monomial, ite_eq_right hc, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, ite_eq_left rfl]

theorem grigEval_one {N : ℕ} {k : ℝ} : grigEval N k 1 = 1 := by
  rw [← MvPolynomial.C_1, ← MvPolynomial.monomial_zero', grigEval_monomial]
  simp [grigE]

theorem grigEval_mul_bool {N : ℕ} {k : ℝ} (p : MvPolynomial (Fin N) ℝ) (j : Fin N) :
    grigEval N k (p * (X j ^ 2 - X j)) = 0 := by
  conv_lhs => rw [p.as_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [mul_sub, map_sub]
  have h2 : monomial m (p.coeff m) * X j ^ 2 =
      monomial (m + Finsupp.single j 2) (p.coeff m) := by
    rw [sq, X, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
      mul_one, ← Finsupp.single_add]
  have h1 : monomial m (p.coeff m) * X j =
      monomial (m + Finsupp.single j 1) (p.coeff m) := by
    rw [X, MvPolynomial.monomial_mul_monomial, mul_one]
  have hsupp : (m + Finsupp.single j 2).support = (m + Finsupp.single j 1).support := by
    ext v
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply]
    by_cases hv : j = v <;> simp [hv]
  rw [h2, h1, grigEval_monomial, grigEval_monomial, hsupp, sub_self]

theorem grigEval_mul_knapsack {N : ℕ} {k : ℝ} {p : MvPolynomial (Fin N) ℝ}
    (hp : p.totalDegree < N) :
    grigEval N k (p * (∑ j : Fin N, X j - C k)) = 0 := by
  conv_lhs => rw [p.as_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hmd : m.degree < N :=
    lt_of_le_of_lt
      ((Finsupp.degree_apply m).trans_le
        (Finset.le_sup (f := fun s : Monomial (Fin N) => s.sum fun _ e => e) hm)) hp
  have hcard_lt : m.support.card < N := by
    have hle : m.support.card ≤ m.degree := by
      rw [Finsupp.degree_apply]
      calc m.support.card = ∑ _v ∈ m.support, 1 := by simp
        _ ≤ ∑ v ∈ m.support, m v :=
          Finset.sum_le_sum fun v hv => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv)
    omega
  rw [mul_sub, Finset.mul_sum, map_sub, map_sum]
  have hterm : ∀ j : Fin N,
      grigEval N k (monomial m (p.coeff m) * X j) =
        p.coeff m * grigE N k (insert j m.support).card := fun j => by
    rw [X, MvPolynomial.monomial_mul_monomial, mul_one, grigEval_monomial]
    have hsupp : (m + Finsupp.single j 1).support = insert j m.support := by
      ext v
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
        Finset.mem_insert]
      by_cases hv : j = v
      · subst hv; simp
      · simp [hv, Ne.symm hv]
    rw [hsupp]
  have hC : grigEval N k (monomial m (p.coeff m) * C k) =
      p.coeff m * k * grigE N k m.support.card := by
    rw [mul_comm, C_mul_monomial, grigEval_monomial]
    ring
  simp only [hterm, hC, ← Finset.mul_sum]
  have hsplit : ∑ j : Fin N, grigE N k (insert j m.support).card =
      (m.support.card : ℝ) * grigE N k m.support.card +
      ((N : ℝ) - (m.support.card : ℝ)) * grigE N k (m.support.card + 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N => j ∈ m.support)]
    have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ∈ m.support),
        grigE N k (insert j m.support).card =
        (m.support.card : ℝ) * grigE N k m.support.card := by
      have hf : Finset.univ.filter (fun j : Fin N => j ∈ m.support) = m.support := by
        ext j; simp
      rw [hf]
      calc ∑ j ∈ m.support, grigE N k (insert j m.support).card
          = ∑ _j ∈ m.support, grigE N k m.support.card :=
            Finset.sum_congr rfl fun j hj => by rw [Finset.insert_eq_of_mem hj]
        _ = (m.support.card : ℝ) * grigE N k m.support.card := by simp
    have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ∉ m.support),
        grigE N k (insert j m.support).card =
        ((N : ℝ) - (m.support.card : ℝ)) * grigE N k (m.support.card + 1) := by
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ∉ m.support),
            grigE N k (insert j m.support).card
          = ∑ _j ∈ Finset.univ.filter (fun j : Fin N => j ∉ m.support),
              grigE N k (m.support.card + 1) :=
            Finset.sum_congr rfl fun j hj => by
              rw [Finset.card_insert_of_notMem (Finset.mem_filter.1 hj).2]
        _ = ((Finset.univ.filter (fun j : Fin N => j ∉ m.support)).card : ℝ) *
              grigE N k (m.support.card + 1) := by simp
        _ = ((N : ℝ) - (m.support.card : ℝ)) * grigE N k (m.support.card + 1) := by
            rw [card_filter_not_fin]
    rw [h1, h2]
  rw [hsplit, grigE_knapsack_step hcard_lt]
  ring

/-! ### Multilinear Bilinear Form, Up/Down Operators, and Harmonic Decomposition -/

/-- Multilinear collapse of a polynomial onto `Finset (Fin N) → ℝ`. -/
noncomputable def mlinCoeff {N : ℕ} (p : MvPolynomial (Fin N) ℝ) (A : Finset (Fin N)) : ℝ :=
  ∑ m ∈ p.support.filter (fun m => m.support = A), p.coeff m

theorem mlinCoeff_eq {N : ℕ} (p : MvPolynomial (Fin N) ℝ) (A : Finset (Fin N)) :
    mlinCoeff p A = ∑ m ∈ p.support.filter (fun m => m.support = A), p.coeff m := by rfl

/-- Symmetric bilinear form on subset functions induced by `grigE N k`. -/
noncomputable def grigBilin (N : ℕ) (k : ℝ) (f g : Finset (Fin N) → ℝ) : ℝ :=
  ∑ A : Finset (Fin N), ∑ B : Finset (Fin N), f A * g B * grigE N k (A ∪ B).card

theorem grigBilin_eq (N : ℕ) (k : ℝ) (f g : Finset (Fin N) → ℝ) :
    grigBilin N k f g =
      ∑ A : Finset (Fin N), ∑ B : Finset (Fin N), f A * g B * grigE N k (A ∪ B).card := by rfl

theorem grigEval_sq_eq_grigBilin {N : ℕ} {k : ℝ} (p : MvPolynomial (Fin N) ℝ) :
    grigEval N k (p ^ 2) = grigBilin N k (mlinCoeff p) (mlinCoeff p) := by
  classical
  have hsq : p ^ 2 = ∑ m₁ ∈ p.support, ∑ m₂ ∈ p.support,
      monomial (m₁ + m₂) (p.coeff m₁ * p.coeff m₂) := by
    rw [sq]
    conv_lhs => arg 1; rw [p.as_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    conv_lhs => arg 2; rw [p.as_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [MvPolynomial.monomial_mul_monomial]
  rw [hsq, map_sum]
  have hinner : ∀ m₁ ∈ p.support,
      grigEval N k (∑ m₂ ∈ p.support, monomial (m₁ + m₂) (p.coeff m₁ * p.coeff m₂)) =
        ∑ m₂ ∈ p.support, p.coeff m₁ * p.coeff m₂ * grigE N k (m₁.support ∪ m₂.support).card := by
    intro m₁ _
    rw [map_sum]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [grigEval_monomial]
    have hsupp : (m₁ + m₂).support = m₁.support ∪ m₂.support := by
      ext v
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_union]
      omega
    rw [hsupp]
  rw [Finset.sum_congr rfl hinner]
  have hgroup : ∀ (F : Finset (Fin N) → ℝ),
      ∑ m ∈ p.support, p.coeff m * F m.support =
        ∑ A : Finset (Fin N), mlinCoeff p A * F A := by
    intro F
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun m : Monomial (Fin N) => m.support)
      (t := (Finset.univ : Finset (Finset (Fin N)))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [mlinCoeff, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.1 hm).2]
  calc ∑ m₁ ∈ p.support, ∑ m₂ ∈ p.support,
          p.coeff m₁ * p.coeff m₂ * grigE N k (m₁.support ∪ m₂.support).card
      = ∑ m₁ ∈ p.support, p.coeff m₁ *
          (∑ m₂ ∈ p.support, p.coeff m₂ * grigE N k (m₁.support ∪ m₂.support).card) :=
        Finset.sum_congr rfl fun m₁ _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m₂ _ => by ring
    _ = ∑ A : Finset (Fin N), mlinCoeff p A *
          (∑ m₂ ∈ p.support, p.coeff m₂ * grigE N k (A ∪ m₂.support).card) :=
        hgroup (fun A => ∑ m₂ ∈ p.support, p.coeff m₂ * grigE N k (A ∪ m₂.support).card)
    _ = ∑ A : Finset (Fin N), mlinCoeff p A *
          (∑ B : Finset (Fin N), mlinCoeff p B * grigE N k (A ∪ B).card) :=
        Finset.sum_congr rfl fun A _ => by rw [hgroup (fun B => grigE N k (A ∪ B).card)]
    _ = grigBilin N k (mlinCoeff p) (mlinCoeff p) := by
        unfold grigBilin
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun B _ => by ring

theorem grigBilin_symm {N : ℕ} {k : ℝ} (f g : Finset (Fin N) → ℝ) :
    grigBilin N k f g = grigBilin N k g f := by
  unfold grigBilin
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.union_comm]; ring

theorem grigBilin_zero_left {N : ℕ} {k : ℝ} (g : Finset (Fin N) → ℝ) :
    grigBilin N k 0 g = 0 := by
  simp [grigBilin]

theorem grigBilin_zero_right {N : ℕ} {k : ℝ} (f : Finset (Fin N) → ℝ) :
    grigBilin N k f 0 = 0 := by
  simp [grigBilin]

theorem grigBilin_add_left {N : ℕ} {k : ℝ} (f₁ f₂ g : Finset (Fin N) → ℝ) :
    grigBilin N k (f₁ + f₂) g = grigBilin N k f₁ g + grigBilin N k f₂ g := by
  unfold grigBilin
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem grigBilin_add_right {N : ℕ} {k : ℝ} (f g₁ g₂ : Finset (Fin N) → ℝ) :
    grigBilin N k f (g₁ + g₂) = grigBilin N k f g₁ + grigBilin N k f g₂ := by
  rw [grigBilin_symm, grigBilin_add_left, grigBilin_symm, grigBilin_symm g₂]

theorem grigBilin_smul_left {N : ℕ} {k : ℝ} (c : ℝ) (f g : Finset (Fin N) → ℝ) :
    grigBilin N k (c • f) g = c * grigBilin N k f g := by
  unfold grigBilin
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem grigBilin_smul_right {N : ℕ} {k : ℝ} (c : ℝ) (f g : Finset (Fin N) → ℝ) :
    grigBilin N k f (c • g) = c * grigBilin N k f g := by
  rw [grigBilin_symm, grigBilin_smul_left, grigBilin_symm]

theorem grigBilin_sum_left {α : Type*} {N : ℕ} {k : ℝ} (s : Finset α)
    (F : α → Finset (Fin N) → ℝ) (g : Finset (Fin N) → ℝ) :
    grigBilin N k (∑ a ∈ s, F a) g = ∑ a ∈ s, grigBilin N k (F a) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [grigBilin]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, grigBilin_add_left, ih]

theorem grigBilin_sum_right {α : Type*} {N : ℕ} {k : ℝ} (s : Finset α)
    (f : Finset (Fin N) → ℝ) (G : α → Finset (Fin N) → ℝ) :
    grigBilin N k f (∑ a ∈ s, G a) = ∑ a ∈ s, grigBilin N k f (G a) := by
  rw [grigBilin_symm, grigBilin_sum_left]
  exact Finset.sum_congr rfl fun a _ => grigBilin_symm _ _

/-- Down operator on subset functions: `(downOp f) A = ∑_{j ∉ A} f (insert j A)`. -/
def downOp {N : ℕ} (f : Finset (Fin N) → ℝ) : Finset (Fin N) → ℝ :=
  fun A => ∑ j ∈ Finset.univ.filter (fun j => j ∉ A), f (insert j A)

theorem downOp_apply {N : ℕ} (f : Finset (Fin N) → ℝ) (A : Finset (Fin N)) :
    downOp f A = ∑ j ∈ Finset.univ.filter (fun j => j ∉ A), f (insert j A) := by rfl

/-- Up operator on subset functions: `(upOp f) B = ∑_{j ∈ B} f (B.erase j)`. -/
def upOp {N : ℕ} (f : Finset (Fin N) → ℝ) : Finset (Fin N) → ℝ :=
  fun B => ∑ j ∈ B, f (B.erase j)

/-- A subset function `f` is homogeneous of degree `t` when it vanishes outside sets of size `t`. -/
def IsHomog {N : ℕ} (t : ℕ) (f : Finset (Fin N) → ℝ) : Prop :=
  ∀ A : Finset (Fin N), A.card ≠ t → f A = 0

theorem isHomog_iff {N t : ℕ} {f : Finset (Fin N) → ℝ} :
    IsHomog t f ↔ ∀ A : Finset (Fin N), A.card ≠ t → f A = 0 := by rfl

theorem downOp_zero {N : ℕ} : downOp (0 : Finset (Fin N) → ℝ) = 0 := by
  ext A; simp [downOp]

theorem downOp_add {N : ℕ} (f g : Finset (Fin N) → ℝ) :
    downOp (f + g) = downOp f + downOp g := by
  ext A; simp [downOp, Finset.sum_add_distrib]

theorem downOp_sub {N : ℕ} (f g : Finset (Fin N) → ℝ) :
    downOp (f - g) = downOp f - downOp g := by
  ext A; simp [downOp, Finset.sum_sub_distrib]

theorem downOp_smul {N : ℕ} (c : ℝ) (f : Finset (Fin N) → ℝ) :
    downOp (c • f) = c • downOp f := by
  ext A; simp [downOp, Finset.mul_sum]

theorem upOp_add {N : ℕ} (f g : Finset (Fin N) → ℝ) :
    upOp (f + g) = upOp f + upOp g := by
  ext B; simp [upOp, Finset.sum_add_distrib]

theorem upOp_smul {N : ℕ} (c : ℝ) (f : Finset (Fin N) → ℝ) :
    upOp (c • f) = c • upOp f := by
  ext B; simp [upOp, Finset.mul_sum]

theorem isHomog_upOp {N t : ℕ} {f : Finset (Fin N) → ℝ} (hf : IsHomog t f) :
    IsHomog (t + 1) (upOp f) := by
  intro B hB
  refine Finset.sum_eq_zero fun j hj => hf (B.erase j) ?_
  have := Finset.card_erase_add_one hj
  omega

theorem isHomog_upOp_iter {N t : ℕ} :
    ∀ (a : ℕ) {f : Finset (Fin N) → ℝ}, IsHomog t f → IsHomog (t + a) (upOp^[a] f) := by
  intro a
  induction a with
  | zero => intro f hf; simpa using hf
  | succ a ih =>
    intro f hf
    rw [Function.iterate_succ_apply']
    have h1 := isHomog_upOp (ih hf)
    simpa [Nat.add_assoc] using h1

theorem isHomog_downOp {N t : ℕ} {f : Finset (Fin N) → ℝ} (hf : IsHomog (t + 1) f) :
    IsHomog t (downOp f) := by
  intro A hA
  refine Finset.sum_eq_zero fun j hj => hf (insert j A) ?_
  rw [Finset.card_insert_of_notMem (Finset.mem_filter.1 hj).2]
  omega

/-- Adjointness `∑ B, (upOp f) B * g B = ∑ A, f A * (downOp g) A`. -/
theorem sum_upOp_mul {N : ℕ} (f g : Finset (Fin N) → ℝ) :
    ∑ B : Finset (Fin N), upOp f B * g B = ∑ A : Finset (Fin N), f A * downOp g A := by
  have hL : ∑ B : Finset (Fin N), upOp f B * g B =
      ∑ j : Fin N, ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin N) => j ∈ B),
        f (B.erase j) * g B := by
    calc ∑ B : Finset (Fin N), (∑ j ∈ B, f (B.erase j)) * g B
        = ∑ B : Finset (Fin N), ∑ j : Fin N, if j ∈ B then f (B.erase j) * g B else 0 :=
          Finset.sum_congr rfl fun B _ => by
            rw [Finset.sum_mul, ← Finset.sum_filter]
            congr 1; ext j; simp
      _ = ∑ j : Fin N, ∑ B : Finset (Fin N), if j ∈ B then f (B.erase j) * g B else 0 :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_filter]
  have hR : ∑ A : Finset (Fin N), f A * downOp g A =
      ∑ j : Fin N, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin N) => j ∉ A),
        f A * g (insert j A) := by
    calc ∑ A : Finset (Fin N), f A * (∑ j ∈ Finset.univ.filter (fun j => j ∉ A), g (insert j A))
        = ∑ A : Finset (Fin N), ∑ j : Fin N, if j ∉ A then f A * g (insert j A) else 0 :=
          Finset.sum_congr rfl fun A _ => by
            rw [Finset.mul_sum, Finset.sum_filter]
      _ = ∑ j : Fin N, ∑ A : Finset (Fin N), if j ∉ A then f A * g (insert j A) else 0 :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_filter]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_nbij' (fun B => B.erase j) (fun A => insert j A) ?_ ?_ ?_ ?_ ?_
  · intro B hB; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.notMem_erase j B⟩
  · intro A hA; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_insert_self j A⟩
  · intro B hB; exact Finset.insert_erase (Finset.mem_filter.1 hB).2
  · intro A hA; exact Finset.erase_insert (Finset.mem_filter.1 hA).2
  · intro B hB; rw [Finset.insert_erase (Finset.mem_filter.1 hB).2]

/-- Commutator identity: `(downOp (upOp f)) A - (upOp (downOp f)) A = (N - 2 * A.card) * f A`. -/
theorem downOp_upOp_sub_upOp_downOp {N : ℕ} (f : Finset (Fin N) → ℝ) (A : Finset (Fin N)) :
    downOp (upOp f) A - upOp (downOp f) A = ((N : ℝ) - 2 * (A.card : ℝ)) * f A := by
  let Ac := Finset.univ.filter fun j : Fin N => j ∉ A
  have h1 : downOp (upOp f) A =
      (Ac.card : ℝ) * f A + ∑ j ∈ Ac, ∑ i ∈ A, f (insert j (A.erase i)) := by
    change ∑ j ∈ Ac, ∑ i ∈ insert j A, f ((insert j A).erase i) = _
    have hsplit : ∀ j ∈ Ac, ∑ i ∈ insert j A, f ((insert j A).erase i) =
        f A + ∑ i ∈ A, f (insert j (A.erase i)) := by
      intro j hj
      have hjA : j ∉ A := (Finset.mem_filter.1 hj).2
      rw [Finset.sum_insert hjA, Finset.erase_insert hjA]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : j ≠ i := fun h => hjA (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    simp
  have h2 : upOp (downOp f) A =
      (A.card : ℝ) * f A + ∑ i ∈ A, ∑ j ∈ Ac, f (insert j (A.erase i)) := by
    change ∑ i ∈ A, ∑ j ∈ Finset.univ.filter (fun j => j ∉ A.erase i),
      f (insert j (A.erase i)) = _
    have hsplit : ∀ i ∈ A,
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ A.erase i), f (insert j (A.erase i)) =
          f A + ∑ j ∈ Ac, f (insert j (A.erase i)) := by
      intro i hi
      have hfilt : Finset.univ.filter (fun j => j ∉ A.erase i) = insert i Ac := by
        ext j
        simp only [Ac, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and,
          Finset.mem_erase, not_and_or, not_not]
      have hiAc : i ∉ Ac := fun h => (Finset.mem_filter.1 h).2 hi
      rw [hfilt, Finset.sum_insert hiAc, Finset.insert_erase hi]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    simp
  have hAc_card : (Ac.card : ℝ) = (N : ℝ) - (A.card : ℝ) := card_filter_not_fin A
  rw [h1, h2, Finset.sum_comm (s := A) (t := Ac), hAc_card]
  ring

/-- Surjectivity of `downOp ∘ upOp` on `IsHomog t` whenever `2 * t < N`. -/
theorem exists_homog_downOp_upOp_eq {N t : ℕ} (ht : 2 * t < N)
    {b : Finset (Fin N) → ℝ} (hb : IsHomog t b) :
    ∃ g : Finset (Fin N) → ℝ, IsHomog t g ∧ downOp (upOp g) = b := by
  let V : Submodule ℝ (Finset (Fin N) → ℝ) :=
    { carrier := {f | IsHomog t f}
      add_mem' := fun ha hb A hA => by simp [ha A hA, hb A hA]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c _ hf A hA => by simp [hf A hA] }
  let L : V →ₗ[ℝ] V :=
    { toFun := fun g => ⟨downOp (upOp g.1), isHomog_downOp (isHomog_upOp g.2)⟩
      map_add' := fun g₁ g₂ => by ext A; simp [upOp_add, downOp_add]
      map_smul' := fun c g => by ext A; simp [upOp_smul, downOp_smul] }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    have h0 : downOp (upOp g.1) = 0 := congrArg Subtype.val hg
    have hquad : ∑ A : Finset (Fin N), g.1 A * downOp (upOp g.1) A = 0 := by
      simp [h0]
    have hcomm : ∑ A : Finset (Fin N), g.1 A * downOp (upOp g.1) A =
        (∑ A : Finset (Fin N), (downOp g.1 A) ^ 2) +
        ((N : ℝ) - 2 * (t : ℝ)) * ∑ A : Finset (Fin N), (g.1 A) ^ 2 := by
      have hsub : ∑ A : Finset (Fin N), g.1 A * downOp (upOp g.1) A -
          ∑ A : Finset (Fin N), g.1 A * upOp (downOp g.1) A =
          ((N : ℝ) - 2 * (t : ℝ)) * ∑ A : Finset (Fin N), (g.1 A) ^ 2 := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        by_cases hA : A.card = t
        · have h := downOp_upOp_sub_upOp_downOp g.1 A
          rw [hA] at h
          linear_combination g.1 A * h
        · have hg0 : g.1 A = 0 := g.2 A hA
          simp [hg0]
      have hadj : ∑ A : Finset (Fin N), g.1 A * upOp (downOp g.1) A =
          ∑ A : Finset (Fin N), (downOp g.1 A) ^ 2 := by
        calc ∑ A : Finset (Fin N), g.1 A * upOp (downOp g.1) A
            = ∑ A : Finset (Fin N), upOp (downOp g.1) A * g.1 A :=
              Finset.sum_congr rfl fun _ _ => mul_comm _ _
          _ = ∑ A : Finset (Fin N), downOp g.1 A * downOp g.1 A := sum_upOp_mul _ _
          _ = ∑ A : Finset (Fin N), (downOp g.1 A) ^ 2 :=
              Finset.sum_congr rfl fun _ _ => (sq _).symm
      linarith
    have hcoeff_pos : (0 : ℝ) < (N : ℝ) - 2 * (t : ℝ) := by
      have : 2 * (t : ℝ) < (N : ℝ) := by exact_mod_cast ht
      linarith
    have hsum1_nn : 0 ≤ ∑ A : Finset (Fin N), (downOp g.1 A) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum2_nn : 0 ≤ ∑ A : Finset (Fin N), (g.1 A) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum2_zero : ∑ A : Finset (Fin N), (g.1 A) ^ 2 = 0 := by nlinarith
    ext A
    have hsq0 : (g.1 A) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hsum2_zero A (Finset.mem_univ A)
    exact sq_eq_zero_iff.1 hsq0
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.1 hinj
  obtain ⟨⟨g, hg⟩, hLg⟩ := hsurj ⟨b, hb⟩
  exact ⟨g, hg, congrArg Subtype.val hLg⟩

/-- Harmonic decomposition: every homogeneous function of degree `t` with `2 * t ≤ N` decomposes
as `∑ r ∈ range (t + 1), upOp^[t - r] (h r)` with each `h r` homogeneous of degree `r` and in
`ker downOp`. -/
theorem exists_harmonic_decomp {N : ℕ} :
    ∀ t : ℕ, 2 * t ≤ N → ∀ f : Finset (Fin N) → ℝ, IsHomog t f →
      ∃ h : ℕ → (Finset (Fin N) → ℝ),
        (∀ r ≤ t, IsHomog r (h r) ∧ downOp (h r) = 0) ∧
        f = ∑ r ∈ Finset.range (t + 1), upOp^[t - r] (h r) := by
  intro t
  induction t with
  | zero =>
    intro _ f hf
    refine ⟨fun _ => f, fun r hr => ?_, by simp⟩
    have hr0 : r = 0 := by omega
    subst hr0
    refine ⟨hf, ?_⟩
    ext A
    refine Finset.sum_eq_zero fun j hj => hf (insert j A) ?_
    rw [Finset.card_insert_of_notMem (Finset.mem_filter.1 hj).2]
    omega
  | succ t ih =>
    intro ht f hf
    have hDt : IsHomog t (downOp f) := isHomog_downOp hf
    obtain ⟨g, hg, hDUg⟩ := exists_homog_downOp_upOp_eq (by omega : 2 * t < N) hDt
    obtain ⟨h₀, hh₀, hg_eq⟩ := ih (by omega) g hg
    let h_top : Finset (Fin N) → ℝ := f - upOp g
    have hh_top_hom : IsHomog (t + 1) h_top := fun A hA => by
      simp [h_top, hf A hA, isHomog_upOp hg A hA]
    have hh_top_ker : downOp h_top = 0 := by
      simp [h_top, downOp_sub, hDUg]
    refine ⟨fun r => if r = t + 1 then h_top else h₀ r, fun r hr => ?_, ?_⟩
    · by_cases hrt : r = t + 1
      · subst hrt; simp [hh_top_hom, hh_top_ker]
      · simp only [ite_eq_right hrt]; exact hh₀ r (by omega)
    · rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Function.iterate_zero_apply, ↓reduceIte]
      have hup_sum : upOp g = ∑ r ∈ Finset.range (t + 1),
          upOp^[t + 1 - r] (if r = t + 1 then h_top else h₀ r) := by
        rw [hg_eq]
        have hup_finset : ∀ (s : Finset ℕ) (F : ℕ → Finset (Fin N) → ℝ),
            upOp (∑ r ∈ s, F r) = ∑ r ∈ s, upOp (F r) := by
          intro s F
          induction s using Finset.induction_on with
          | empty => ext B; simp [upOp]
          | insert a s' ha ihs =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, upOp_add, ihs]
        rw [hup_finset]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hlt : r < t + 1 := Finset.mem_range.1 hr
        rw [ite_eq_right (by omega), show t + 1 - r = (t - r) + 1 by omega,
          Function.iterate_succ_apply']
      rw [← hup_sum]
      simp [h_top]

/-- `upOp` acts as multiplication by `k - t` inside `grigBilin` when `t + s < N`. -/
theorem grigBilin_upOp_left {N t s : ℕ} {k : ℝ} (hts : t + s < N)
    {f g : Finset (Fin N) → ℝ} (hf : IsHomog t f) (hg : IsHomog s g) :
    grigBilin N k (upOp f) g = (k - (t : ℝ)) * grigBilin N k f g := by
  have h1 : grigBilin N k (upOp f) g =
      ∑ A : Finset (Fin N), ∑ C : Finset (Fin N), f A * g C *
        (∑ j ∈ Finset.univ.filter (fun j => j ∉ A), grigE N k (insert j (A ∪ C)).card) := by
    unfold grigBilin
    calc ∑ B : Finset (Fin N), ∑ C : Finset (Fin N), upOp f B * g C * grigE N k (B ∪ C).card
        = ∑ C : Finset (Fin N), ∑ B : Finset (Fin N), upOp f B * (g C * grigE N k (B ∪ C).card) :=
          by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ C : Finset (Fin N), ∑ A : Finset (Fin N),
            f A * downOp (fun B => g C * grigE N k (B ∪ C).card) A :=
          Finset.sum_congr rfl fun C _ => sum_upOp_mul f (fun B => g C * grigE N k (B ∪ C).card)
      _ = ∑ A : Finset (Fin N), ∑ C : Finset (Fin N),
            f A * ∑ j ∈ Finset.univ.filter (fun j => j ∉ A),
              g C * grigE N k (insert j A ∪ C).card := by
            simp only [downOp]; rw [Finset.sum_comm]
      _ = _ := Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun C _ => by
            rw [← Finset.mul_sum]; simp only [Finset.insert_union]; ring
  rw [h1]
  unfold grigBilin
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  by_cases hA : A.card = t
  · by_cases hC : C.card = s
    · let W := A ∪ C
      have hW_lt : W.card < N := by
        dsimp only [W]
        have hle := Finset.card_union_le A C
        omega
      have hfull : ∑ j : Fin N, grigE N k (insert j W).card = k * grigE N k W.card := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N => j ∈ W)]
        have hW1 : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ∈ W),
            grigE N k (insert j W).card = (W.card : ℝ) * grigE N k W.card := by
          have hfW : Finset.univ.filter (fun j : Fin N => j ∈ W) = W := by ext j; simp
          rw [hfW]
          calc ∑ j ∈ W, grigE N k (insert j W).card
              = ∑ _j ∈ W, grigE N k W.card :=
                Finset.sum_congr rfl fun j hj => by rw [Finset.insert_eq_of_mem hj]
            _ = (W.card : ℝ) * grigE N k W.card := by simp
        have hW2 : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ∉ W),
            grigE N k (insert j W).card =
            ((N : ℝ) - (W.card : ℝ)) * grigE N k (W.card + 1) := by
          calc ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ∉ W),
                grigE N k (insert j W).card
              = ∑ _j ∈ Finset.univ.filter (fun j : Fin N => j ∉ W), grigE N k (W.card + 1) :=
                Finset.sum_congr rfl fun j hj => by
                  rw [Finset.card_insert_of_notMem (Finset.mem_filter.1 hj).2]
            _ = ((Finset.univ.filter (fun j : Fin N => j ∉ W)).card : ℝ) *
                  grigE N k (W.card + 1) := by simp
            _ = ((N : ℝ) - (W.card : ℝ)) * grigE N k (W.card + 1) := by
                rw [card_filter_not_fin]
        rw [hW1, hW2, grigE_knapsack_step hW_lt]
      have hA_part : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ∈ A),
          grigE N k (insert j W).card = (t : ℝ) * grigE N k W.card := by
        have hfA : Finset.univ.filter (fun j : Fin N => j ∈ A) = A := by ext j; simp
        rw [hfA]
        calc ∑ j ∈ A, grigE N k (insert j W).card
            = ∑ _j ∈ A, grigE N k W.card :=
              Finset.sum_congr rfl fun j hj => by
                rw [Finset.insert_eq_of_mem (Finset.mem_union_left C hj)]
          _ = (t : ℝ) * grigE N k W.card := by simp [hA]
      have hsplitA := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
        (fun j => j ∈ A) (f := fun j => grigE N k (insert j W).card)
      have hAc_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ∉ A),
          grigE N k (insert j W).card = (k - (t : ℝ)) * grigE N k W.card := by
        linarith
      rw [show (∑ j ∈ Finset.univ.filter (fun j => j ∉ A), grigE N k (insert j (A ∪ C)).card) =
          (k - (t : ℝ)) * grigE N k (A ∪ C).card from hAc_sum]
      ring
    · rw [hg C hC]; ring
  · rw [hf A hA]; ring

theorem grigBilin_upOp_iter_left {N r s : ℕ} {k : ℝ} :
    ∀ (a : ℕ), r + a + s ≤ N → ∀ {f g : Finset (Fin N) → ℝ},
      IsHomog r f → IsHomog s g →
      grigBilin N k (upOp^[a] f) g =
        (∏ j ∈ Finset.range a, (k - ((r + j : ℕ) : ℝ))) * grigBilin N k f g := by
  intro a
  induction a with
  | zero => intro _ f g _ _; simp
  | succ a ih =>
    intro hle f g hf hg
    rw [Function.iterate_succ_apply',
      grigBilin_upOp_left (t := r + a) (s := s) (by omega) (isHomog_upOp_iter a hf) hg,
      ih (by omega) hf hg, Finset.prod_range_succ]
    ring

end Papers.arxiv_2105_07525
