module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jahfar TK, Chithra AV, "Orderenergetic,
   hypoenergetic and equienergetic graphs resulting from some graph operations",
   arXiv:2104.12082, https://arxiv.org/abs/2104.12082. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12082.Hypoenergetic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Constructions of Orderenergetic Graphs via Disjoint Unions, Shadow, Splitting, and Joins

Formalization of Section 3 (through Theorem 3.3) of Jahfar T K and Chithra A V (`arXiv:2104.12082`):
constructions of orderenergetic graphs via disjoint unions, `m`-shadow graphs, joins
`G ∨ \overline{K_n}`, and `2`-splitting graphs.

## Main declarations

- **Disjoint unions and shadow/splitting operations**: `IsOrderenergetic.sum`,
  `iteratedMatchingGraph`, `isOrderenergetic_iteratedMatchingGraph`,
  `isOrderenergetic_completeBipartite_sum_iteratedMatching`,
  `not_connected_completeBipartite_sum_iteratedMatching`,
  `connected_and_isOrderenergetic_shadowGraph`,
  `isOrderenergetic_shadowGraph_bipartiteDoubleCover`,
  `IsOrderenergetic.multiSplittingGraph_two`.
- **Joins `G ∨ \overline{K_n}`**: `charpoly_adjMatrix_join_bot_of_regular`,
  `isOrderenergetic_join_bot_iff`,
  `charpoly_adjMatrix_cycleGraph_four`, `isOrderenergetic_cycleGraph_four`,
  `charpoly_adjMatrix_cycleGraph_four_join_bot_twelve`,
  `isOrderenergetic_cycleGraph_four_join_bot_twelve`,
  `charpoly_adjMatrix_top_two_join_bot_six`, `isOrderenergetic_top_two_join_bot_six`.

## Source correspondence

Corresponds to `order_and_hypo_modified.tex`, Section 3
(Construction of orderenergetic graphs):
- Disjoint union remark: `IsOrderenergetic.sum`,
  `isOrderenergetic_completeBipartite_sum_iteratedMatching`,
  `not_connected_completeBipartite_sum_iteratedMatching`.
- Theorem 3.1: `connected_and_isOrderenergetic_shadowGraph`.
- Remark 3.1: `isOrderenergetic_shadowGraph_bipartiteDoubleCover`.
- Theorem 3.2: `isOrderenergetic_join_bot_iff`.
- Example 3.1: `isOrderenergetic_cycleGraph_four_join_bot_twelve`.
- Example 3.2: `isOrderenergetic_top_two_join_bot_six`.
- Theorem 3.3: `IsOrderenergetic.multiSplittingGraph_two`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section 3 Observation 1 and
Observation 2 (formalized in `Papers.arxiv_2104_12082.Counterexamples`).
-/

public section

namespace Papers.arxiv_2104_12082

open scoped Matrix Polynomial Kronecker Papers.arxiv_2104_12082

/-! ### 1. Disjoint Unions, Shadow Graphs, and 2-Splitting Graphs -/

section BasicConstructions

/-- The disjoint union `G₁ ⊕g G₂` of two orderenergetic graphs is orderenergetic. -/
theorem IsOrderenergetic.sum {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h₁ : IsOrderenergetic G₁) (h₂ : IsOrderenergetic G₂) :
    IsOrderenergetic (G₁ ⊕g G₂) := by
  rw [isOrderenergetic_def, energy_sum, Fintype.card_sum, Nat.cast_add]
  rw [isOrderenergetic_def] at h₁ h₂
  rw [h₁, h₂]

/-- Disjoint union `m K_2` of `m` independent edges on `Fin m × Fin 2`. -/
def iteratedMatchingGraph (m : ℕ) : SimpleGraph (Fin m × Fin 2) where
  Adj a b := a.1 = b.1 ∧ a.2 ≠ b.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Definitional unfolding of adjacency in `iteratedMatchingGraph`. -/
theorem iteratedMatchingGraph_def (m : ℕ) :
    (iteratedMatchingGraph m).Adj = fun a b ↦ a.1 = b.1 ∧ a.2 ≠ b.2 := by
  rfl

@[simp, grind =]
theorem iteratedMatchingGraph_adj (m : ℕ) (a b : Fin m × Fin 2) :
    (iteratedMatchingGraph m).Adj a b ↔ a.1 = b.1 ∧ a.2 ≠ b.2 := by
  rfl

/-- Decidable adjacency for `iteratedMatchingGraph m`. -/
instance instDecidableRelIteratedMatchingGraphAdj (m : ℕ) :
    DecidableRel (iteratedMatchingGraph m).Adj :=
  fun a b ↦ decidable_of_iff (a.1 = b.1 ∧ a.2 ≠ b.2) (iteratedMatchingGraph_adj m a b).symm

/-- The matching graph `m K_2` is orderenergetic (`ε(m K_2) = 2m`). -/
theorem isOrderenergetic_iteratedMatchingGraph (m : ℕ) :
    IsOrderenergetic (iteratedMatchingGraph m) := by
  rw [isOrderenergetic_def, SimpleGraph.energy_eq_charpolyEnergy]
  have hadj :
      (iteratedMatchingGraph m).adjMatrix ℝ =
        (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ := by
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases a <;> fin_cases b <;> by_cases hij : i = j <;>
      simp [SimpleGraph.adjMatrix_apply, hij]
  rw [hadj,
    charpolyEnergy_kronecker_of_isHermitian Matrix.isHermitian_one
      (⊤ : SimpleGraph (Fin 2)).isHermitian_adjMatrix_real]
  have h1 : (1 : Matrix (Fin m) (Fin m) ℝ).charpolyEnergy = (m : ℝ) := by
    rw [Matrix.charpolyEnergy_def, Matrix.charpoly_one, ← map_one Polynomial.C,
      Polynomial.roots_pow, Polynomial.roots_X_sub_C]
    simp [Multiset.map_nsmul, Multiset.sum_nsmul]
  have h2 : ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ).charpolyEnergy = 2 := by
    rw [← SimpleGraph.energy_eq_charpolyEnergy]
    exact SimpleGraph.energy_top_fin_two
  rw [h1, h2]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]

/-- `K_{p,p} ⊕g m K_2` is orderenergetic for every `1 ≤ p` and `m : ℕ`. -/
theorem isOrderenergetic_completeBipartite_sum_iteratedMatching {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    IsOrderenergetic ((completeBipartiteGraph (Fin p) (Fin p)) ⊕g (iteratedMatchingGraph m)) :=
  (isOrderenergetic_completeBipartiteGraph_self hp).sum (isOrderenergetic_iteratedMatchingGraph m)

private lemma not_reachable_sum_inl_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (a : V₁) (b : V₂) : ¬ (G₁ ⊕g G₂).Reachable (.inl a) (.inr b) := by
  rintro ⟨w⟩
  have hmem : ∀ {x y : V₁ ⊕ V₂}, (G₁ ⊕g G₂).Walk x y → (∃ u, x = .inl u) → ∃ v, y = .inl v := by
    intro x y p
    induction p with
    | nil => exact id
    | @cons x y z h _ ih =>
      rintro ⟨u, rfl⟩
      rcases y with y | y
      · exact ih ⟨y, rfl⟩
      · simp at h
  exact absurd (hmem w ⟨a, rfl⟩) (by rintro ⟨_, h⟩; cases h)

/-- `K_{p,p} ⊕g m K_2` is not connected whenever `1 ≤ p` and `1 ≤ m`. -/
theorem not_connected_completeBipartite_sum_iteratedMatching {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) :
    ¬ ((completeBipartiteGraph (Fin p) (Fin p)) ⊕g (iteratedMatchingGraph m)).Connected := by
  intro hconn
  have hw := hconn.preconnected (.inl (.inl ⟨0, hp⟩)) (.inr (⟨0, hm⟩, 0))
  exact not_reachable_sum_inl_inr _ _ _ _ hw

/-- Let `G` be a connected orderenergetic graph and `1 ≤ m`. Then the `m`-shadow graph
`G.shadowGraph m` is connected and orderenergetic. -/
theorem connected_and_isOrderenergetic_shadowGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hord : IsOrderenergetic G) {m : ℕ} (hm : 1 ≤ m) :
    (G.shadowGraph m).Connected ∧ IsOrderenergetic (G.shadowGraph m) := by
  have : Nonempty V := hconn.nonempty
  have : Nontrivial V := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have hbot : G = ⊥ := Subsingleton.elim _ _
    subst hbot
    rw [isOrderenergetic_def, SimpleGraph.energy_bot] at hord
    have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    linarith
  refine ⟨connected_shadowGraph hconn hm, ?_⟩
  rw [isOrderenergetic_def, energy_shadowGraph, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [isOrderenergetic_def] at hord
  rw [hord]

/-- If `G` is orderenergetic, then `D_m(D(G))` is orderenergetic for every `m`. -/
theorem isOrderenergetic_shadowGraph_bipartiteDoubleCover {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hord : IsOrderenergetic G) (m : ℕ) :
    IsOrderenergetic (G.bipartiteDoubleCover.shadowGraph m) := by
  rw [isOrderenergetic_def, energy_shadowGraph, energy_bipartiteDoubleCover,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Nat.cast_mul, Nat.cast_add]
  rw [isOrderenergetic_def] at hord
  rw [hord]
  ring

/-- If `G` is orderenergetic, then its `2`-splitting graph `G.multiSplittingGraph 2` is
orderenergetic. -/
theorem IsOrderenergetic.multiSplittingGraph_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hord : IsOrderenergetic G) :
    IsOrderenergetic (G.multiSplittingGraph 2) := by
  rw [isOrderenergetic_def, energy_multiSplittingGraph, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_add, Nat.cast_mul]
  rw [isOrderenergetic_def] at hord
  have h9 : Real.sqrt (1 + 4 * ((2 : ℕ) : ℝ)) = 3 := by
    rw [show 1 + 4 * ((2 : ℕ) : ℝ) = 3 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h9, hord]
  push_cast
  ring

end BasicConstructions

/-! ### 2. Joins `G ∨ \overline{K_n}` of Regular Orderenergetic Graphs (Theorem 3.2 & Examples) -/

section JoinOrderenergetic

private lemma isRoot_charpoly_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) :
    (G.adjMatrix ℝ).charpoly.IsRoot (r : ℝ) := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun _ ↦ 1, ?_, ?_⟩
  · intro h
    exact one_ne_zero (congrFun h (Classical.arbitrary V))
  · ext v
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply]
    have hdiag : ((Matrix.diagonal (fun _ : V ↦ (r : ℝ))) *ᵥ (fun _ : V ↦ (1 : ℝ))) v =
        (r : ℝ) := by
      simp
    have hrow : (G.adjMatrix ℝ *ᵥ (fun _ : V ↦ (1 : ℝ))) v = (r : ℝ) := by
      have hdeg : (Finset.univ.filter (G.Adj v)).card = r := by
        rw [← hreg v, ← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1
        ext w
        simp [SimpleGraph.mem_neighborFinset]
      calc
        (G.adjMatrix ℝ *ᵥ (fun _ : V ↦ (1 : ℝ))) v
            = ∑ w : V, G.adjMatrix ℝ v w := by simp [Matrix.mulVec, dotProduct]
        _ = ∑ _w ∈ Finset.univ.filter (G.Adj v), (1 : ℝ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            by_cases hadj : G.Adj v w <;> simp [SimpleGraph.adjMatrix_apply, hadj]
        _ = (r : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hdeg]
    dsimp only [Pi.zero_apply]
    rw [hdiag, hrow, sub_self]

/-- Factorization of the characteristic polynomial of `G ∨ \overline{K_n}` (`1 ≤ n`) for an
`r`-regular graph `G` with `(G.adjMatrix ℝ).charpoly = (X - C r) * q`. -/
theorem charpoly_adjMatrix_join_bot_of_regular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    {n : ℕ} (hn : 1 ≤ n) {q : ℝ[X]}
    (hq : (G.adjMatrix ℝ).charpoly = (Polynomial.X - Polynomial.C (r : ℝ)) * q) :
    ((G.join (⊥ : SimpleGraph (Fin n))).adjMatrix ℝ).charpoly =
      q * Polynomial.X ^ (n - 1) *
        (Polynomial.X ^ 2 - Polynomial.C (r : ℝ) * Polynomial.X -
          Polynomial.C ((Fintype.card V : ℝ) * (n : ℝ))) := by
  have hbot : (⊥ : SimpleGraph (Fin n)).IsRegularOfDegree 0 := by
    intro v
    simp
  have hjoin := charpoly_adjMatrix_join_of_regular hreg hbot ℝ
  rw [hq, SimpleGraph.charpoly_adjMatrix_bot ℝ, Fintype.card_fin] at hjoin
  have hpow : (Polynomial.X : ℝ[X]) ^ n = Polynomial.X * Polynomial.X ^ (n - 1) := by
    conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
  rw [hpow] at hjoin
  have hne : (Polynomial.X - Polynomial.C (r : ℝ)) * Polynomial.X ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) Polynomial.X_ne_zero
  apply mul_left_cancel₀ hne
  calc
    ((Polynomial.X - Polynomial.C (r : ℝ)) * Polynomial.X) *
        ((G.join (⊥ : SimpleGraph (Fin n))).adjMatrix ℝ).charpoly
        = (Polynomial.X - ((r : ℕ) : ℝ[X])) * (Polynomial.X - ((0 : ℕ) : ℝ[X])) *
            ((G.join (⊥ : SimpleGraph (Fin n))).adjMatrix ℝ).charpoly := by
          simp
    _ = ((Polynomial.X - Polynomial.C (r : ℝ)) * q) * (Polynomial.X * Polynomial.X ^ (n - 1)) *
          ((Polynomial.X - ((r : ℕ) : ℝ[X])) * (Polynomial.X - ((0 : ℕ) : ℝ[X])) -
            (Fintype.card V : ℝ[X]) * (n : ℝ[X])) := hjoin
    _ = ((Polynomial.X - Polynomial.C (r : ℝ)) * Polynomial.X) *
          (q * Polynomial.X ^ (n - 1) *
            (Polynomial.X ^ 2 - Polynomial.C (r : ℝ) * Polynomial.X -
              Polynomial.C ((Fintype.card V : ℝ) * (n : ℝ)))) := by
          simp only [Nat.cast_zero, sub_zero, map_natCast, map_mul]
          ring

/-- Let `G` be a nonempty `r`-regular orderenergetic graph of order `p = Fintype.card V`, and let
`1 ≤ n`. Then `G ∨ \overline{K_n}` is orderenergetic if and only if `n = 4 * p - 2 * r`. -/
theorem isOrderenergetic_join_bot_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hord : IsOrderenergetic G) {n : ℕ} (hn : 1 ≤ n) :
    IsOrderenergetic (G.join (⊥ : SimpleGraph (Fin n))) ↔ n = 4 * Fintype.card V - 2 * r := by
  have hdvd : (Polynomial.X - Polynomial.C (r : ℝ)) ∣ (G.adjMatrix ℝ).charpoly :=
    Polynomial.dvd_iff_isRoot.mpr (isRoot_charpoly_of_isRegularOfDegree hreg)
  obtain ⟨q, hq⟩ := hdvd
  have hq_ne : q ≠ 0 := by
    intro h0
    have hmon := (G.adjMatrix ℝ).charpoly_monic
    rw [hq, h0, mul_zero] at hmon
    exact one_ne_zero hmon.leadingCoeff.symm
  have hq_sum : (q.roots.map abs).sum = (Fintype.card V : ℝ) - (r : ℝ) := by
    have hG := hord
    rw [isOrderenergetic_def, SimpleGraph.energy_eq_charpolyEnergy, Matrix.charpolyEnergy_def, hq,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hq_ne),
      Polynomial.roots_X_sub_C, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
      Multiset.sum_singleton, abs_of_nonneg (Nat.cast_nonneg r)] at hG
    linarith
  set pR : ℝ := (Fintype.card V : ℝ)
  set rR : ℝ := (r : ℝ)
  set nR : ℝ := (n : ℝ)
  set d : ℝ := Real.sqrt (rR ^ 2 + 4 * (pR * nR))
  set α : ℝ := (rR + d) / 2
  set β : ℝ := (rR - d) / 2
  have hp_pos : 0 < pR := Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : 0 < nR := Nat.cast_pos.mpr hn
  have hr_nn : 0 ≤ rR := Nat.cast_nonneg r
  have hd_sq : d ^ 2 = rR ^ 2 + 4 * (pR * nR) := Real.sq_sqrt (by positivity)
  have hd_gt : rR < d := by
    have hsq : rR ^ 2 < d ^ 2 := by nlinarith
    nlinarith [Real.sqrt_nonneg (rR ^ 2 + 4 * (pR * nR))]
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hβ_neg : β < 0 := by dsimp [β]; linarith
  have hsum : α + β = rR := by dsimp [α, β]; ring
  have hprod : α * β = -(pR * nR) := by
    dsimp [α, β]
    nlinarith [hd_sq]
  have hquad :
      Polynomial.X ^ 2 - Polynomial.C rR * Polynomial.X - Polynomial.C (pR * nR) =
        (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) := by
    calc
      Polynomial.X ^ 2 - Polynomial.C rR * Polynomial.X - Polynomial.C (pR * nR)
          = Polynomial.X ^ 2 - Polynomial.C (α + β) * Polynomial.X + Polynomial.C (α * β) := by
        rw [hsum, hprod, map_neg]
        ring
      _ = (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) := by
        rw [map_add, map_mul]
        ring
  have hcp := charpoly_adjMatrix_join_bot_of_regular hreg hn hq
  have he_join :
      (G.join (⊥ : SimpleGraph (Fin n))).energy = pR - rR + d := by
    rw [SimpleGraph.energy_eq_charpolyEnergy, Matrix.charpolyEnergy_def, hcp, hquad]
    have hne1 : q * Polynomial.X ^ (n - 1) ≠ 0 :=
      mul_ne_zero hq_ne (pow_ne_zero _ Polynomial.X_ne_zero)
    have hne2 : (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    rw [Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_mul hne1,
      Polynomial.roots_mul hne2, Polynomial.roots_pow, Polynomial.roots_X,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp only [Multiset.nsmul_singleton, Multiset.map_add, Multiset.map_replicate,
      Multiset.map_singleton, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_singleton,
      nsmul_eq_mul, abs_zero, mul_zero, add_zero]
    rw [hq_sum, abs_of_pos hα_pos, abs_of_neg hβ_neg]
    dsimp [α, β]
    ring
  have hr_lt : r < Fintype.card V := by
    have hv := Classical.arbitrary V
    rw [← hreg hv]
    exact G.degree_lt_card_verts hv
  rw [isOrderenergetic_def, he_join, Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  change pR - rR + d = pR + nR ↔ n = 4 * Fintype.card V - 2 * r
  constructor
  · intro h
    have hd_eq : d = nR + rR := by linarith
    have hd_sq' : d ^ 2 = (nR + rR) ^ 2 := by rw [hd_eq]
    have hn_eq : nR = 4 * pR - 2 * rR := by
      have hmul : nR * (nR - (4 * pR - 2 * rR)) = 0 := by nlinarith [hd_sq, hd_sq']
      rcases mul_eq_zero.mp hmul with h0 | hdiff
      · linarith
      · exact sub_eq_zero.mp hdiff
    have hn_nat : (n : ℝ) = ((4 * Fintype.card V - 2 * r : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
      exact hn_eq
    exact_mod_cast hn_nat
  · intro hn_eq
    have hn_real : nR = 4 * pR - 2 * rR := by
      have : (n : ℝ) = ((4 * Fintype.card V - 2 * r : ℕ) : ℝ) := by rw [hn_eq]
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
        at this
      exact this
    have hd_sq' : d ^ 2 = (nR + rR) ^ 2 := by
      nlinarith [hd_sq, hn_real]
    have hd_eq : d = nR + rR := by
      nlinarith [Real.sqrt_nonneg (rR ^ 2 + 4 * (pR * nR)), hn_pos, hr_nn]
    linarith

private def cycleGraphFourIsoCompleteBipartiteTwo :
    SimpleGraph.cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toEquiv :=
    { toFun
        | 0 => .inl 0
        | 1 => .inr 0
        | 2 => .inl 1
        | 3 => .inr 1
      invFun
        | .inl 0 => 0
        | .inr 0 => 1
        | .inl 1 => 2
        | .inr 1 => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by rcases x with i | i <;> fin_cases i <;> rfl }
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide

/-- The cycle graph `C_4` has characteristic polynomial `X ^ 2 * (X - 2) * (X + 2)`. -/
theorem charpoly_adjMatrix_cycleGraph_four (R : Type*) [CommRing R] :
    ((SimpleGraph.cycleGraph 4).adjMatrix R).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X - 2) * (Polynomial.X + 2) := by
  rw [cycleGraphFourIsoCompleteBipartiteTwo.charpoly_adjMatrix_eq R,
    charpoly_adjMatrix_completeBipartiteGraph_self (p := 2) (by decide) R]
  norm_num

/-- The cycle graph `C_4` is orderenergetic (`ε(C_4) = 4`). -/
theorem isOrderenergetic_cycleGraph_four : IsOrderenergetic (SimpleGraph.cycleGraph 4) :=
  (isOrderenergetic_iff_of_iso cycleGraphFourIsoCompleteBipartiteTwo).mpr
    (isOrderenergetic_completeBipartiteGraph_self (by decide))

/-- Characteristic polynomial of `C_4 ∨ \overline{K_{12}}`:
`X^13 * (X - 8) * (X + 6) * (X + 2)`. -/
theorem charpoly_adjMatrix_cycleGraph_four_join_bot_twelve :
    (((SimpleGraph.cycleGraph 4).join (⊥ : SimpleGraph (Fin 12))).adjMatrix ℝ).charpoly =
      Polynomial.X ^ 13 * (Polynomial.X - 8) * (Polynomial.X + 6) * (Polynomial.X + 2) := by
  have hreg : (SimpleGraph.cycleGraph 4).IsRegularOfDegree 2 :=
    SimpleGraph.isRegularOfDegree_cycleGraph (by decide)
  have hq : ((SimpleGraph.cycleGraph 4).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((2 : ℕ) : ℝ)) * (Polynomial.X ^ 2 * (Polynomial.X + 2)) := by
    rw [charpoly_adjMatrix_cycleGraph_four]
    simp only [Nat.cast_ofNat, map_ofNat]
    ring
  rw [charpoly_adjMatrix_join_bot_of_regular hreg (by decide : 1 ≤ 12) hq]
  simp only [Fintype.card_fin, Nat.cast_ofNat, map_ofNat]
  rw [show (4 : ℝ) * 12 = (48 : ℝ) by norm_num, map_ofNat]
  ring

/-- The join `C_4 ∨ \overline{K_{12}}` is orderenergetic (`|V| = 16`, `ε = 16`). -/
theorem isOrderenergetic_cycleGraph_four_join_bot_twelve :
    IsOrderenergetic ((SimpleGraph.cycleGraph 4).join (⊥ : SimpleGraph (Fin 12))) := by
  have hreg : (SimpleGraph.cycleGraph 4).IsRegularOfDegree 2 :=
    SimpleGraph.isRegularOfDegree_cycleGraph (by decide)
  rw [isOrderenergetic_join_bot_iff hreg isOrderenergetic_cycleGraph_four (by decide)]
  simp

/-- Characteristic polynomial of `K_2 ∨ \overline{K_6}`:
`X^5 * (X - 4) * (X + 3) * (X + 1)`. -/
theorem charpoly_adjMatrix_top_two_join_bot_six :
    (((⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 6))).adjMatrix ℝ).charpoly =
      Polynomial.X ^ 5 * (Polynomial.X - 4) * (Polynomial.X + 3) * (Polynomial.X + 1) := by
  have hreg : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 := by
    intro v
    simp
  have hq : ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((1 : ℕ) : ℝ)) * (Polynomial.X + 1) := by
    rw [SimpleGraph.charpoly_adjMatrix_top (V := Fin 2) ℝ]
    simp
  rw [charpoly_adjMatrix_join_bot_of_regular hreg (by decide : 1 ≤ 6) hq]
  simp only [Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat, map_one]
  rw [show Polynomial.C ((2 : ℝ) * 6) = (12 : ℝ[X]) by
    rw [show (2 : ℝ) * 6 = 12 by norm_num, map_ofNat]]
  ring

/-- The join `K_2 ∨ \overline{K_6}` is orderenergetic (`|V| = 8`, `ε = 8`). -/
theorem isOrderenergetic_top_two_join_bot_six :
    IsOrderenergetic ((⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 6))) := by
  have hreg : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 := by
    intro v
    simp
  have hord : IsOrderenergetic (⊤ : SimpleGraph (Fin 2)) := by
    rw [isOrderenergetic_def, SimpleGraph.energy_top_fin_two, Fintype.card_fin]
    norm_num
  rw [isOrderenergetic_join_bot_iff hreg hord (by decide)]
  simp

end JoinOrderenergetic

end Papers.arxiv_2104_12082
