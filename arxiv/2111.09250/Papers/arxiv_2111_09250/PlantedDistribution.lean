module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.StatisticalDistance
public import Papers.arxiv_2111_09250.PBiasedFourier

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Naïve Planted Distribution and Disproof of Proposition 4.1 at `d = √n`

First half of Section 4 (`pseudocalibration.tex:35-85`) of `arXiv:2111.09250`:

- `edgeFinsetVerts`, `edgesInside`, `plantedGraphOf`, `boolToFinset`, `subsetBoolPMF`,
  `edgeVecPMF`, `plantedGraphPMF`: the naïve planted distribution `𝒟_pl`
  (`pseudocalibration.tex:35-39`).
- `planted_fourier_coeff`: exact Fourier coefficients
  `E[(1_{T ⊆ S} · χ_H(G̃))] = q^|V(H)∪T| (p/(1-p))^{|H|/2}` (`pseudocalibration.tex:73-83`).
- `naive_planted_indistinguishable_sqrt_n`: rigorous disproof of Proposition 4.1
  (`pseudocalibration.tex:41-57`) at `d = √n, k = C√n`, showing `dist(𝒟_pl, G(n,p)) → 0` via the
  truncated second moment method (the sharp repaired edge-count distinguishability theorem lives
  in `PlantedEdgeTest.lean`).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset Real
open scoped BigOperators NNReal Cslib.Probability.PMF

/-! ### Naïve planted distribution `𝒟_pl` and its Fourier coefficients -/

/-- Vertices of `Fin n` incident to at least one edge in `H : Finset (NonDiagEdge n)`. -/
def edgeFinsetVerts {n : ℕ} (H : Finset (NonDiagEdge n)) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ ∃ e ∈ H, v ∈ e.1

/-- Membership characterization for `edgeFinsetVerts`. -/
@[simp]
theorem mem_edgeFinsetVerts {n : ℕ} {H : Finset (NonDiagEdge n)} {v : Fin n} :
    v ∈ edgeFinsetVerts H ↔ ∃ e ∈ H, v ∈ e.1 := by
  simp [edgeFinsetVerts]

/-- Remove all edges with both endpoints inside `S` from Boolean edge vector `ω`. -/
def plantedGraphOf {n : ℕ} (S : Finset (Fin n)) (ω : NonDiagEdge n → Bool) :
    NonDiagEdge n → Bool :=
  fun e ↦ if ∀ v ∈ e.1, v ∈ S then false else ω e

/-- Evaluation formula for `plantedGraphOf`. -/
@[simp]
theorem plantedGraphOf_apply {n : ℕ} (S : Finset (Fin n)) (ω : NonDiagEdge n → Bool)
    (e : NonDiagEdge n) :
    plantedGraphOf S ω e = if ∀ v ∈ e.1, v ∈ S then false else ω e := by
  simp [plantedGraphOf]

/-- Subset of `Fin n` determined by a Boolean indicator vector `s : Fin n → Bool`. -/
def boolToFinset {n : ℕ} (s : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ s v = true

/-- Product Bernoulli `PMF` for sampling a vertex subset `s : Fin n → Bool` with rate `q`. -/
noncomputable def subsetBoolPMF (n : ℕ) (q : ℝ≥0) (hq : q ≤ 1) : PMF (Fin n → Bool) :=
  Cslib.Probability.PMF.pi (fun _ : Fin n ↦ boolBernoulliPMF q hq)

/-- Product Bernoulli `PMF` for sampling edge vector `ω : NonDiagEdge n → Bool` with rate `p`. -/
noncomputable def edgeVecPMF (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) : PMF (NonDiagEdge n → Bool) :=
  Cslib.Probability.PMF.pi (fun _ : NonDiagEdge n ↦ boolBernoulliPMF p hp)

/-- The naïve planted graph distribution `𝒟_pl` (`pseudocalibration.tex:35-39`): sample `S` with
each vertex independently w.p. `q` and `G ~ G(n, p)`, remove all edges inside `S`, output `G̃`. -/
noncomputable def plantedGraphPMF (n : ℕ) (p q : ℝ≥0) (hp : p ≤ 1) (hq : q ≤ 1) :
    PMF (SimpleGraph (Fin n)) :=
  (subsetBoolPMF n q hq).bind fun s ↦
    (edgeVecPMF n p hp).map fun ω ↦ edgeBoolEquiv n (plantedGraphOf (boolToFinset s) ω)

/-- Pointwise formula for `plantedGraphPMF`. -/
theorem plantedGraphPMF_apply (n : ℕ) (p q : ℝ≥0) (hp : p ≤ 1) (hq : q ≤ 1)
    (G : SimpleGraph (Fin n)) :
    plantedGraphPMF n p q hp hq G =
      ∑' s : Fin n → Bool, subsetBoolPMF n q hq s *
        ((edgeVecPMF n p hp).map
          fun ω ↦ edgeBoolEquiv n (plantedGraphOf (boolToFinset s) ω)) G := by
  simp [plantedGraphPMF, PMF.bind_apply]

/-- Expectation under `subsetBoolPMF n q hq` equals `Cslib.BitString.bernoulliAverage`. -/
theorem subsetBoolPMF_apply_toReal (n : ℕ) (q : ℝ≥0) (hq : q ≤ 1) (s : Fin n → Bool) :
    (subsetBoolPMF n q hq s).toReal = Cslib.BitString.bernoulliWeight (q : ℝ) s := by
  rw [subsetBoolPMF, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  unfold Cslib.BitString.bernoulliWeight
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  cases h : s v
  · simp [boolBernoulliPMF_false_toReal]
  · simp [boolBernoulliPMF_true_toReal]

/-- Expectation under `edgeVecPMF n p hp` equals `Cslib.BitString.bernoulliAverage`. -/
theorem edgeVecPMF_apply_toReal (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (ω : NonDiagEdge n → Bool) :
    (edgeVecPMF n p hp ω).toReal = Cslib.BitString.bernoulliWeight (p : ℝ) ω := by
  rw [edgeVecPMF, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  unfold Cslib.BitString.bernoulliWeight
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  cases h : ω e
  · simp [boolBernoulliPMF_false_toReal]
  · simp [boolBernoulliPMF_true_toReal]

/-- Expectation of `1_{I ⊆ boolToFinset s}` under `Bin(n, q)` equals `q ^ I.card`. -/
theorem bernoulliAverage_subset_ind {n : ℕ} (q : ℝ) (I : Finset (Fin n)) :
    Cslib.BitString.bernoulliAverage q (fun s : Fin n → Bool ↦
      if I ⊆ boolToFinset s then (1 : ℝ) else 0) = q ^ I.card := by
  have hprod : ∀ s : Fin n → Bool,
      (if I ⊆ boolToFinset s then (1 : ℝ) else 0) =
        ∏ v : Fin n, if v ∈ I then (if s v then (1 : ℝ) else 0) else 1 := fun s ↦ by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
    by_cases hI : I ⊆ boolToFinset s
    · rw [ite_eq_left hI]
      exact (Finset.prod_eq_one fun v hv ↦ by simp [(Finset.mem_filter.mp (hI hv)).2]).symm
    · rw [ite_eq_right hI]
      rw [Finset.not_subset] at hI
      obtain ⟨v, hvI, hvnot⟩ := hI
      refine (Finset.prod_eq_zero hvI ?_).symm
      have hsv : s v = false := by
        simp only [boolToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hvnot
        exact Bool.eq_false_iff.mpr hvnot
      simp [hsv]
  simp_rw [hprod]
  rw [Cslib.BitString.bernoulliAverage_prod
    (g := fun v b ↦ if v ∈ I then (if b then (1 : ℝ) else 0) else 1)]
  have hterm : ∀ v : Fin n,
      (1 - q) * (if v ∈ I then (if false then (1 : ℝ) else 0) else 1) +
        q * (if v ∈ I then (if true then (1 : ℝ) else 0) else 1) =
      if v ∈ I then q else 1 := fun v ↦ by
    by_cases hv : v ∈ I
    · simp only [hv, ↓reduceIte, Bool.false_eq_true, mul_zero, mul_one, zero_add]
    · simp only [hv, ↓reduceIte]; ring
  rw [Finset.prod_congr rfl fun v _ ↦ hterm v, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]

/-- **Lemma (`pseudocalibration.tex:73-83`)**:
exact Fourier coefficients of the naïve planted distribution `𝒟_pl`:
`E_{(S, G̃)}[1_{T ⊆ S} · χ_H(G̃)] = q^|V(H) ∪ T| · (√(p / (1 - p)))^|H|`. -/
theorem planted_fourier_coeff {n : ℕ} {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (T : Finset (Fin n)) (H : Finset (NonDiagEdge n)) :
    Cslib.BitString.bernoulliAverage q (fun s : Fin n → Bool ↦
      (if T ⊆ boolToFinset s then (1 : ℝ) else 0) *
        Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
          pBiasedCharSet p H (plantedGraphOf (boolToFinset s) ω))) =
      q ^ (edgeFinsetVerts H ∪ T).card * (Real.sqrt (p / (1 - p))) ^ H.card := by
  have hinner : ∀ s : Fin n → Bool,
      Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
        pBiasedCharSet p H (plantedGraphOf (boolToFinset s) ω)) =
      if edgeFinsetVerts H ⊆ boolToFinset s then (Real.sqrt (p / (1 - p))) ^ H.card else 0 := by
    intro s
    have hprod : ∀ ω : NonDiagEdge n → Bool,
        pBiasedCharSet p H (plantedGraphOf (boolToFinset s) ω) =
          ∏ e : NonDiagEdge n,
            if e ∈ H then
              pBiasedChar p (if ∀ v ∈ e.1, v ∈ boolToFinset s then false else ω e)
            else 1 := fun ω ↦ by
      rw [pBiasedCharSet_eq_prod, Finset.prod_ite_mem, Finset.univ_inter]
      rfl
    simp_rw [hprod]
    rw [Cslib.BitString.bernoulliAverage_prod
      (g := fun e b ↦ if e ∈ H then
        pBiasedChar p (if ∀ v ∈ e.1, v ∈ boolToFinset s then false else b) else 1)]
    by_cases hsub : edgeFinsetVerts H ⊆ boolToFinset s
    · rw [ite_eq_left hsub]
      have hterm : ∀ e : NonDiagEdge n,
          (1 - p) * (if e ∈ H then
            pBiasedChar p (if ∀ v ∈ e.1, v ∈ boolToFinset s then false else false) else 1) +
          p * (if e ∈ H then
            pBiasedChar p (if ∀ v ∈ e.1, v ∈ boolToFinset s then false else true) else 1) =
          if e ∈ H then Real.sqrt (p / (1 - p)) else 1 := fun e ↦ by
        by_cases he : e ∈ H
        · have hall : ∀ v ∈ e.1, v ∈ boolToFinset s := fun v hv ↦
            hsub (mem_edgeFinsetVerts.mpr ⟨e, he, hv⟩)
          rw [ite_eq_left he, ite_eq_left hall, ite_eq_left he, ite_eq_left hall,
            ite_eq_left he, pBiasedChar_false]
          ring
        · simp only [he, ↓reduceIte]; ring
      rw [Finset.prod_congr rfl fun e _ ↦ hterm e, Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_const]
    · rw [ite_eq_right hsub]
      rw [Finset.not_subset] at hsub
      obtain ⟨v, hvH, hvnotS⟩ := hsub
      obtain ⟨e, heH, hve⟩ := mem_edgeFinsetVerts.mp hvH
      refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
      have hnotall : ¬ ∀ u ∈ e.1, u ∈ boolToFinset s := fun h ↦ hvnotS (h v hve)
      simp only [heH, hnotall, ↓reduceIte]
      exact pBiasedChar_expect_zero hp0 hp1
  simp_rw [hinner]
  have hcomb : ∀ s : Fin n → Bool,
      (if T ⊆ boolToFinset s then (1 : ℝ) else 0) *
        (if edgeFinsetVerts H ⊆ boolToFinset s then (Real.sqrt (p / (1 - p))) ^ H.card else 0) =
      (Real.sqrt (p / (1 - p))) ^ H.card *
        (if edgeFinsetVerts H ∪ T ⊆ boolToFinset s then (1 : ℝ) else 0) := fun s ↦ by
    by_cases hT : T ⊆ boolToFinset s <;> by_cases hH : edgeFinsetVerts H ⊆ boolToFinset s
    · have hU : edgeFinsetVerts H ∪ T ⊆ boolToFinset s := Finset.union_subset hH hT
      simp [hT, hH, hU]
    · have hU : ¬ edgeFinsetVerts H ∪ T ⊆ boolToFinset s :=
        fun h ↦ hH ((Finset.union_subset_iff.mp h).1)
      simp [hT, hH, hU]
    · have hU : ¬ edgeFinsetVerts H ∪ T ⊆ boolToFinset s :=
        fun h ↦ hT ((Finset.union_subset_iff.mp h).2)
      simp [hT, hH, hU]
    · have hU : ¬ edgeFinsetVerts H ∪ T ⊆ boolToFinset s :=
        fun h ↦ hT ((Finset.union_subset_iff.mp h).2)
      simp [hT, hH, hU]
  simp_rw [hcomb]
  rw [Cslib.BitString.bernoulliAverage_const_mul, bernoulliAverage_subset_ind]
  ring

/-! ### Edges inside a vertex set and conditional likelihood ratios -/

/-- Edges with both endpoints inside `S`. -/
def edgesInside {n : ℕ} (S : Finset (Fin n)) : Finset (NonDiagEdge n) :=
  Finset.univ.filter fun e ↦ ∀ v ∈ e.1, v ∈ S

/-- Cardinality of `edgesInside S` is `S.card.choose 2`. -/
theorem card_edgesInside {n : ℕ} (S : Finset (Fin n)) :
    (edgesInside S).card = S.card.choose 2 := by
  have hbij : (edgesInside S).card = (S.powersetCard 2).card := by
    refine Finset.card_bij (fun e _ ↦ S.filter fun v ↦ v ∈ e.1) ?_ ?_ ?_
    · intro ⟨e, he⟩ hm
      simp only [edgesInside, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
        have huS : u ∈ S := hm u (Sym2.mem_mk_left u v)
        have hvS : v ∈ S := hm v (Sym2.mem_mk_right u v)
        have hEq : S.filter (fun w ↦ w ∈ s(u, v)) = {u, v} := by
          ext w
          simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
        rw [hEq, Finset.card_pair huv]
    · rintro ⟨e₁, he₁⟩ hm₁ ⟨e₂, he₂⟩ hm₂ hEq
      simp only [edgesInside, Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
      apply Subtype.ext
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have h1 : S.filter (fun w ↦ w ∈ s(u₁, v₁)) = {u₁, v₁} := by
            ext w
            simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
            rcases h with rfl | rfl
            · exact hm₁ _ (Sym2.mem_mk_left _ _)
            · exact hm₁ _ (Sym2.mem_mk_right _ _)
          have h2 : S.filter (fun w ↦ w ∈ s(u₂, v₂)) = {u₂, v₂} := by
            ext w
            simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
            rcases h with rfl | rfl
            · exact hm₂ _ (Sym2.mem_mk_left _ _)
            · exact hm₂ _ (Sym2.mem_mk_right _ _)
          rw [h1, h2] at hEq
          have hu : u₁ = u₂ ∨ u₁ = v₂ := by
            simpa only [Finset.mem_insert, Finset.mem_singleton, true_or, true_iff] using
              Finset.ext_iff.mp hEq u₁
          have hv : v₁ = u₂ ∨ v₁ = v₂ := by
            simpa only [Finset.mem_insert, Finset.mem_singleton, or_true, true_iff] using
              Finset.ext_iff.mp hEq v₁
          have hne1 : u₁ ≠ v₁ := Sym2.mk_isDiag_iff.not.mp he₁
          rcases hu with rfl | rfl <;> rcases hv with h | h
          · exact (hne1 h.symm).elim
          · subst h; rfl
          · subst h; exact Sym2.eq_swap
          · exact (hne1 h.symm).elim
    · intro P hP
      rw [Finset.mem_powersetCard] at hP
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hP.2
      refine ⟨⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩, ?_, ?_⟩
      · simp only [edgesInside, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff]
        rintro w (rfl | rfl)
        · exact hP.1 (Finset.mem_insert_self _ _)
        · exact hP.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · ext w
        simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
        rcases h with rfl | rfl
        · exact hP.1 (Finset.mem_insert_self _ _)
        · exact hP.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [hbij, Finset.card_powersetCard]

/-- Membership characterization for `edgesInside`. -/
@[simp]
theorem mem_edgesInside {n : ℕ} {S : Finset (Fin n)} {e : NonDiagEdge n} :
    e ∈ edgesInside S ↔ ∀ v ∈ e.1, v ∈ S := by
  simp [edgesInside]

/-- `Fintype.card (NonDiagEdge n) = n.choose 2`. -/
theorem card_nonDiagEdge (n : ℕ) : Fintype.card (NonDiagEdge n) = n.choose 2 := by
  have h1 : (edgesInside (Finset.univ : Finset (Fin n))).card = n.choose 2 := by
    simpa using card_edgesInside (Finset.univ : Finset (Fin n))
  have h2 : edgesInside (Finset.univ : Finset (Fin n)) = Finset.univ := by
    ext e; simp [edgesInside]
  rw [h2, Finset.card_univ] at h1
  exact h1

/-- `edgesInside S₁ ∩ edgesInside S₂ = edgesInside (S₁ ∩ S₂)`. -/
theorem edgesInside_inter {n : ℕ} (S₁ S₂ : Finset (Fin n)) :
    edgesInside S₁ ∩ edgesInside S₂ = edgesInside (S₁ ∩ S₂) := by
  ext e
  simp only [edgesInside, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨h1, h2⟩ v hv ↦ ⟨h1 v hv, h2 v hv⟩,
    fun h ↦ ⟨fun v hv ↦ (h v hv).1, fun v hv ↦ (h v hv).2⟩⟩

/-- Exact likelihood ratio of `plantedGraphOf S ω` against `G(n, p)` for a fixed subset `S`. -/
theorem planted_cond_likelihood_ratio {n : ℕ} {p : ℝ} (_hp0 : 0 < p) (hp1 : p < 1)
    (S : Finset (Fin n)) (ω₀ : NonDiagEdge n → Bool) :
    (∑ ω : NonDiagEdge n → Bool,
      if plantedGraphOf S ω = ω₀ then Cslib.BitString.bernoulliWeight p ω else 0) =
      Cslib.BitString.bernoulliWeight p ω₀ *
        ((1 - p) ^ (S.card.choose 2))⁻¹ * indSetIndicator (edgesInside S) ω₀ := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  by_cases hind : ∀ e ∈ edgesInside S, ω₀ e = false
  · have hfilt : ∀ ω : NonDiagEdge n → Bool,
        plantedGraphOf S ω = ω₀ ↔ ∀ e : NonDiagEdge n, e ∉ edgesInside S → ω e = ω₀ e := by
      intro ω
      constructor
      · intro h e he
        have hnot : ¬ ∀ v ∈ e.1, v ∈ S := by simpa [edgesInside] using he
        simpa [plantedGraphOf, hnot] using congrFun h e
      · intro h
        funext e
        by_cases he : e ∈ edgesInside S
        · rw [plantedGraphOf, ite_eq_left (Finset.mem_filter.mp he).2, hind e he]
        · have hnot : ¬ ∀ v ∈ e.1, v ∈ S := by simpa [edgesInside] using he
          rw [plantedGraphOf, ite_eq_right hnot, h e he]
    have hprod : (∑ ω : NonDiagEdge n → Bool,
        if plantedGraphOf S ω = ω₀ then Cslib.BitString.bernoulliWeight p ω else 0) =
        ∏ e : NonDiagEdge n,
          if e ∈ edgesInside S then 1 else (if ω₀ e then p else 1 - p) := by
      have hterm : ∀ ω : NonDiagEdge n → Bool,
          (if plantedGraphOf S ω = ω₀ then Cslib.BitString.bernoulliWeight p ω else 0) =
          Cslib.BitString.bernoulliWeight p ω *
            ∏ e : NonDiagEdge n,
              if e ∈ edgesInside S then (1 : ℝ) else (if ω e = ω₀ e then 1 else 0) := fun ω ↦ by
        have h1 : (∏ e : NonDiagEdge n,
            if e ∈ edgesInside S then (1 : ℝ) else (if ω e = ω₀ e then 1 else 0)) =
            if ∀ e : NonDiagEdge n, e ∉ edgesInside S → ω e = ω₀ e then 1 else 0 := by
          by_cases h : ∀ e : NonDiagEdge n, e ∉ edgesInside S → ω e = ω₀ e
          · rw [ite_eq_left h]
            refine Finset.prod_eq_one fun e _ ↦ ?_
            by_cases he : e ∈ edgesInside S
            · simp [he]
            · simp [he, h e he]
          · rw [ite_eq_right h]
            push Not at h
            obtain ⟨e, he, hne⟩ := h
            exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he, hne])
        rw [h1]
        by_cases h : plantedGraphOf S ω = ω₀
        · rw [ite_eq_left h, ite_eq_left ((hfilt ω).mp h), mul_one]
        · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h ((hfilt ω).mpr h')), mul_zero]
      simp_rw [hterm]
      change Cslib.BitString.bernoulliAverage p (fun ω ↦
        ∏ e : NonDiagEdge n,
          if e ∈ edgesInside S then (1 : ℝ) else (if ω e = ω₀ e then 1 else 0)) = _
      rw [Cslib.BitString.bernoulliAverage_prod
        (g := fun e b ↦ if e ∈ edgesInside S then (1 : ℝ) else (if b = ω₀ e then 1 else 0))]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      by_cases he : e ∈ edgesInside S
      · simp only [he, ↓reduceIte]; ring
      · cases ω₀ e <;> simp [he]
    rw [hprod, indSetIndicator_eq_ite, ite_eq_left hind, mul_one, ← card_edgesInside S]
    unfold Cslib.BitString.bernoulliWeight
    have hsplit : (∏ e : NonDiagEdge n, if ω₀ e then p else 1 - p) =
        (∏ e ∈ edgesInside S, if ω₀ e then p else 1 - p) *
          (∏ e ∈ Finset.univ \ edgesInside S, if ω₀ e then p else 1 - p) := by
      rw [← Finset.prod_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have hsplit2 : (∏ e : NonDiagEdge n,
        if e ∈ edgesInside S then (1 : ℝ) else if ω₀ e then p else 1 - p) =
        ∏ e ∈ Finset.univ \ edgesInside S, if ω₀ e then p else 1 - p := by
      conv_lhs => rw [← Finset.union_sdiff_of_subset (Finset.subset_univ (edgesInside S))]
      rw [Finset.prod_union Finset.disjoint_sdiff]
      have h1 : ∏ e ∈ edgesInside S,
          (if e ∈ edgesInside S then (1 : ℝ) else if ω₀ e then p else 1 - p) = 1 :=
        Finset.prod_eq_one fun e he ↦ by simp [he]
      rw [h1, one_mul]
      exact Finset.prod_congr rfl fun e he ↦ by simp [(Finset.mem_sdiff.mp he).2]
    have hin : (∏ e ∈ edgesInside S, if ω₀ e then p else 1 - p) =
      (1 - p) ^ (edgesInside S).card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun e he ↦ by simp [hind e he]
    rw [hsplit, hsplit2, hin]
    have hne : (1 - p) ^ (edgesInside S).card ≠ 0 := (pow_pos h1p _).ne'
    field_simp [hne]
  · rw [indSetIndicator_eq_ite, ite_eq_right hind, mul_zero]
    refine Finset.sum_eq_zero fun ω _ ↦ ?_
    have hne : plantedGraphOf S ω ≠ ω₀ := by
      intro hEq
      apply hind
      intro e he
      have hall : ∀ v ∈ e.1, v ∈ S := (Finset.mem_filter.mp he).2
      have hval := congrFun hEq e
      rw [plantedGraphOf, ite_eq_left hall] at hval
      exact hval.symm
    simp [hne]

/-- Exact second moment of the conditional likelihood ratios for two planted sets `S₁, S₂`:
`E_{ω ~ G(n,p)}[L(S₁, ω) L(S₂, ω)] = (1 - p)^(-((S₁ ∩ S₂).card.choose 2))`. -/
theorem bernoulliAverage_planted_likelihood_mul {n : ℕ} {p : ℝ} (_hp0 : 0 < p) (hp1 : p < 1)
    (S₁ S₂ : Finset (Fin n)) :
    Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
      (((1 - p) ^ (S₁.card.choose 2))⁻¹ * indSetIndicator (edgesInside S₁) ω) *
        (((1 - p) ^ (S₂.card.choose 2))⁻¹ * indSetIndicator (edgesInside S₂) ω)) =
      ((1 - p) ^ ((S₁ ∩ S₂).card.choose 2))⁻¹ := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hmul : ∀ ω : NonDiagEdge n → Bool,
      indSetIndicator (edgesInside S₁) ω * indSetIndicator (edgesInside S₂) ω =
        indSetIndicator (edgesInside S₁ ∪ edgesInside S₂) ω := fun ω ↦ by
    rw [indSetIndicator_eq_ite, indSetIndicator_eq_ite, indSetIndicator_eq_ite]
    by_cases h1 : ∀ e ∈ edgesInside S₁, ω e = false <;>
      by_cases h2 : ∀ e ∈ edgesInside S₂, ω e = false
    · have h12 : ∀ e ∈ edgesInside S₁ ∪ edgesInside S₂, ω e = false := by
        intro e he
        rcases Finset.mem_union.mp he with h | h
        · exact h1 e h
        · exact h2 e h
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h12, mul_one]
    · have hnot : ¬ ∀ e ∈ edgesInside S₁ ∪ edgesInside S₂, ω e = false :=
        fun hall ↦ h2 fun e he ↦ hall e (Finset.mem_union_right _ he)
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hnot, mul_zero]
    · have hnot : ¬ ∀ e ∈ edgesInside S₁ ∪ edgesInside S₂, ω e = false :=
        fun hall ↦ h1 fun e he ↦ hall e (Finset.mem_union_left _ he)
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right hnot, zero_mul]
    · have hnot : ¬ ∀ e ∈ edgesInside S₁ ∪ edgesInside S₂, ω e = false :=
        fun hall ↦ h1 fun e he ↦ hall e (Finset.mem_union_left _ he)
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hnot, zero_mul]
  have havg_ind : ∀ E : Finset (NonDiagEdge n),
      Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦ indSetIndicator E ω) =
        (1 - p) ^ E.card := fun E ↦ by
    have hprod : ∀ ω : NonDiagEdge n → Bool,
        indSetIndicator E ω = ∏ e : NonDiagEdge n, if e ∈ E then (if ω e then 0 else 1) else 1 :=
      fun ω ↦ by rw [indSetIndicator_eq_prod, Finset.prod_ite_mem, Finset.univ_inter]
    simp_rw [hprod]
    rw [Cslib.BitString.bernoulliAverage_prod
      (g := fun e b ↦ if e ∈ E then (if b then (0 : ℝ) else 1) else 1)]
    have hterm : ∀ e : NonDiagEdge n,
        (1 - p) * (if e ∈ E then (if false then (0 : ℝ) else 1) else 1) +
          p * (if e ∈ E then (if true then (0 : ℝ) else 1) else 1) =
        if e ∈ E then 1 - p else 1 := fun e ↦ by
      by_cases he : e ∈ E
      · simp only [he, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero]
      · simp only [he, ↓reduceIte]; ring
    rw [Finset.prod_congr rfl fun e _ ↦ hterm e, Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_const]
  have hrew : ∀ ω : NonDiagEdge n → Bool,
      (((1 - p) ^ (S₁.card.choose 2))⁻¹ * indSetIndicator (edgesInside S₁) ω) *
        (((1 - p) ^ (S₂.card.choose 2))⁻¹ * indSetIndicator (edgesInside S₂) ω) =
      (((1 - p) ^ (S₁.card.choose 2))⁻¹ * ((1 - p) ^ (S₂.card.choose 2))⁻¹) *
        indSetIndicator (edgesInside S₁ ∪ edgesInside S₂) ω := fun ω ↦ by
    rw [← hmul ω]; ring
  simp_rw [hrew]
  rw [Cslib.BitString.bernoulliAverage_const_mul, havg_ind]
  have hcard : (edgesInside S₁ ∪ edgesInside S₂).card + (edgesInside S₁ ∩ edgesInside S₂).card =
      (edgesInside S₁).card + (edgesInside S₂).card := Finset.card_union_add_card_inter _ _
  rw [edgesInside_inter, card_edgesInside, card_edgesInside, card_edgesInside] at hcard
  have hpow : (1 - p) ^ (edgesInside S₁ ∪ edgesInside S₂).card *
      (1 - p) ^ ((S₁ ∩ S₂).card.choose 2) =
      (1 - p) ^ (S₁.card.choose 2) * (1 - p) ^ (S₂.card.choose 2) := by
    rw [← pow_add, ← pow_add, hcard]
  have h1 : (1 - p) ^ (S₁.card.choose 2) ≠ 0 := (pow_pos h1p _).ne'
  have h2 : (1 - p) ^ (S₂.card.choose 2) ≠ 0 := (pow_pos h1p _).ne'
  have h3 : (1 - p) ^ ((S₁ ∩ S₂).card.choose 2) ≠ 0 := (pow_pos h1p _).ne'
  field_simp [h1, h2, h3]
  linarith [hpow]

/-! ### Disproof of Proposition 4.1 (`pseudocalibration.tex:41-57`) at `d = √n, k = C√n` -/

/-- Elementary inequality: for `0 ≤ p ≤ 1/2` and `m : ℕ`, `((1 - p)^m)⁻¹ ≤ exp (2 * p * m)`. -/
private lemma inv_one_sub_pow_le_exp {p : ℝ} (hp0 : 0 ≤ p) (hp12 : p ≤ 1 / 2) (m : ℕ) :
    ((1 - p) ^ m)⁻¹ ≤ Real.exp (2 * p * m) := by
  have h1p : 0 < 1 - p := by linarith
  have hbase : (1 - p)⁻¹ ≤ Real.exp (2 * p) := by
    have h1 : (1 - p)⁻¹ ≤ 2 * p + 1 := by
      rw [inv_le_iff_one_le_mul₀ h1p]; nlinarith
    exact h1.trans (Real.add_one_le_exp (2 * p))
  calc ((1 - p) ^ m)⁻¹ = ((1 - p)⁻¹) ^ m := (inv_pow _ m).symm
    _ ≤ (Real.exp (2 * p)) ^ m := pow_le_pow_left₀ (by positivity) hbase m
    _ = Real.exp (2 * p * m) := by rw [← Real.exp_nat_mul]; ring_nf

/-- Elementary inequality: for `0 ≤ x`, `Real.exp x - 1 ≤ x * Real.exp x`. -/
private lemma exp_sub_one_le_mul_exp {x : ℝ} (_hx : 0 ≤ x) :
    Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have hmul : (-x + 1) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
    mul_le_mul_of_nonneg_right h hpos.le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  linarith

/-- Second-moment upper bound for the truncated `Bin(n, q)` overlap. -/
private lemma overlap_second_moment_excess_le {n M : ℕ} {p q : ℝ}
    (hp0 : 0 ≤ p) (hp12 : p ≤ 1 / 2) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Cslib.BitString.bernoulliAverage q (fun s₁ : Fin n → Bool ↦
      Cslib.BitString.bernoulliAverage q (fun s₂ : Fin n → Bool ↦
        if (boolToFinset s₁).card ≤ M ∧ (boolToFinset s₂).card ≤ M then
          ((1 - p) ^ (((boolToFinset s₁ ∩ boolToFinset s₂).card).choose 2))⁻¹ - 1
        else 0)) ≤
      2 * p * ((n : ℝ) * q ^ 2 * Real.exp (p * M)) ^ 2 *
        Real.exp ((n : ℝ) * q ^ 2 * Real.exp (p * M)) := by
  have hterm_le : ∀ s₁ s₂ : Fin n → Bool,
      (if (boolToFinset s₁).card ≤ M ∧ (boolToFinset s₂).card ≤ M then
        ((1 - p) ^ (((boolToFinset s₁ ∩ boolToFinset s₂).card).choose 2))⁻¹ - 1
      else 0) ≤
      if 2 ≤ (boolToFinset s₁ ∩ boolToFinset s₂).card ∧
          (boolToFinset s₁ ∩ boolToFinset s₂).card ≤ M then
        p * ((boolToFinset s₁ ∩ boolToFinset s₂).card : ℝ) ^ 2 *
          Real.exp (p * M * ((boolToFinset s₁ ∩ boolToFinset s₂).card : ℝ))
      else 0 := by
    intro s₁ s₂
    set t := (boolToFinset s₁ ∩ boolToFinset s₂).card
    by_cases hM : (boolToFinset s₁).card ≤ M ∧ (boolToFinset s₂).card ≤ M
    · rw [ite_eq_left hM]
      have htM : t ≤ M := (Finset.card_le_card Finset.inter_subset_left).trans hM.1
      by_cases ht2 : 2 ≤ t
      · rw [ite_eq_left ⟨ht2, htM⟩]
        have hch : (t.choose 2 : ℝ) ≤ (t : ℝ) ^ 2 / 2 := by
          rw [Nat.choose_two_right]
          have hle : t * (t - 1) / 2 * 2 ≤ t * (t - 1) := Nat.div_mul_le_self _ 2
          have hleR : ((t * (t - 1) / 2 : ℕ) : ℝ) * 2 ≤ (t : ℝ) * ((t - 1 : ℕ) : ℝ) := by
            exact_mod_cast hle
          have hsub : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t 1
          nlinarith
        have hx : 2 * p * (t.choose 2 : ℝ) ≤ p * (t : ℝ) ^ 2 := by nlinarith
        have hxM : 2 * p * (t.choose 2 : ℝ) ≤ p * M * (t : ℝ) := by
          have htMR : (t : ℝ) ≤ M := by exact_mod_cast htM
          nlinarith [mul_le_mul_of_nonneg_left htMR hp0]
        calc ((1 - p) ^ (t.choose 2))⁻¹ - 1
            ≤ Real.exp (2 * p * (t.choose 2 : ℝ)) - 1 := by
              linarith [inv_one_sub_pow_le_exp hp0 hp12 (t.choose 2)]
          _ ≤ (2 * p * (t.choose 2 : ℝ)) * Real.exp (2 * p * (t.choose 2 : ℝ)) :=
              exp_sub_one_le_mul_exp (by positivity)
          _ ≤ (p * (t : ℝ) ^ 2) * Real.exp (p * M * (t : ℝ)) :=
              mul_le_mul hx (Real.exp_le_exp.mpr hxM) (by positivity) (by positivity)
      · have hch0 : t.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hch0, pow_zero, inv_one, sub_self]
        split_ifs <;> positivity
    · rw [ite_eq_right hM]
      split_ifs <;> positivity
  have hmono := Cslib.BitString.bernoulliAverage_mono hq0 hq1 fun s₁ ↦
    Cslib.BitString.bernoulliAverage_mono hq0 hq1 fun s₂ ↦ hterm_le s₁ s₂
  refine hmono.trans ?_
  have hgroup : Cslib.BitString.bernoulliAverage q (fun s₁ : Fin n → Bool ↦
      Cslib.BitString.bernoulliAverage q (fun s₂ : Fin n → Bool ↦
        if 2 ≤ (boolToFinset s₁ ∩ boolToFinset s₂).card ∧
            (boolToFinset s₁ ∩ boolToFinset s₂).card ≤ M then
          p * ((boolToFinset s₁ ∩ boolToFinset s₂).card : ℝ) ^ 2 *
            Real.exp (p * M * ((boolToFinset s₁ ∩ boolToFinset s₂).card : ℝ))
        else 0)) ≤
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ 2 ≤ I.card),
        (q ^ 2) ^ I.card * (p * (I.card : ℝ) ^ 2 * Real.exp (p * M * (I.card : ℝ))) := by
    have hpt : ∀ s₁ s₂ : Fin n → Bool,
        (if 2 ≤ (boolToFinset s₁ ∩ boolToFinset s₂).card ∧
            (boolToFinset s₁ ∩ boolToFinset s₂).card ≤ M then
          p * ((boolToFinset s₁ ∩ boolToFinset s₂).card : ℝ) ^ 2 *
            Real.exp (p * M * ((boolToFinset s₁ ∩ boolToFinset s₂).card : ℝ))
        else 0) ≤
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ 2 ≤ I.card),
          (if I ⊆ boolToFinset s₁ ∧ I ⊆ boolToFinset s₂ then (1 : ℝ) else 0) *
            (p * (I.card : ℝ) ^ 2 * Real.exp (p * M * (I.card : ℝ))) := by
      intro s₁ s₂
      set K := boolToFinset s₁ ∩ boolToFinset s₂
      by_cases hK : 2 ≤ K.card ∧ K.card ≤ M
      · rw [ite_eq_left hK]
        have hKmem : K ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ 2 ≤ I.card) := by
          simp [hK.1]
        have hle := Finset.single_le_sum
          (f := fun I : Finset (Fin n) ↦
            (if I ⊆ boolToFinset s₁ ∧ I ⊆ boolToFinset s₂ then (1 : ℝ) else 0) *
              (p * (I.card : ℝ) ^ 2 * Real.exp (p * M * (I.card : ℝ))))
          (fun I _ ↦ by positivity) hKmem
        simpa [K, Finset.inter_subset_left, Finset.inter_subset_right] using hle
      · rw [ite_eq_right hK]
        exact Finset.sum_nonneg fun I _ ↦ by positivity
    have h1 := Cslib.BitString.bernoulliAverage_mono hq0 hq1 fun s₁ ↦
      Cslib.BitString.bernoulliAverage_mono hq0 hq1 fun s₂ ↦ hpt s₁ s₂
    refine h1.trans_eq ?_
    have hsum_comm : ∀ s₁ : Fin n → Bool,
        Cslib.BitString.bernoulliAverage q (fun s₂ : Fin n → Bool ↦
          ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ 2 ≤ I.card),
            (if I ⊆ boolToFinset s₁ ∧ I ⊆ boolToFinset s₂ then (1 : ℝ) else 0) *
              (p * (I.card : ℝ) ^ 2 * Real.exp (p * M * (I.card : ℝ)))) =
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ 2 ≤ I.card),
          (if I ⊆ boolToFinset s₁ then (1 : ℝ) else 0) * q ^ I.card *
            (p * (I.card : ℝ) ^ 2 * Real.exp (p * M * (I.card : ℝ))) := by
      intro s₁
      rw [Cslib.BitString.bernoulliAverage_sum]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      have hfac : ∀ s₂ : Fin n → Bool,
          (if I ⊆ boolToFinset s₁ ∧ I ⊆ boolToFinset s₂ then (1 : ℝ) else 0) *
            (p * (I.card : ℝ) ^ 2 * Real.exp (p * M * (I.card : ℝ))) =
          ((if I ⊆ boolToFinset s₁ then (1 : ℝ) else 0) *
              (p * (I.card : ℝ) ^ 2 * Real.exp (p * M * (I.card : ℝ)))) *
            (if I ⊆ boolToFinset s₂ then (1 : ℝ) else 0) := fun s₂ ↦ by
        by_cases h1 : I ⊆ boolToFinset s₁ <;> by_cases h2 : I ⊆ boolToFinset s₂ <;> simp [h1, h2]
      simp_rw [hfac]
      rw [Cslib.BitString.bernoulliAverage_const_mul, bernoulliAverage_subset_ind]
      ring
    simp_rw [hsum_comm]
    rw [Cslib.BitString.bernoulliAverage_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hfac : ∀ s₁ : Fin n → Bool,
        (if I ⊆ boolToFinset s₁ then (1 : ℝ) else 0) * q ^ I.card *
          (p * (I.card : ℝ) ^ 2 * Real.exp (p * M * (I.card : ℝ))) =
        (q ^ I.card * (p * (I.card : ℝ) ^ 2 * Real.exp (p * M * (I.card : ℝ)))) *
          (if I ⊆ boolToFinset s₁ then (1 : ℝ) else 0) := fun s₁ ↦ by ring
    simp_rw [hfac]
    rw [Cslib.BitString.bernoulliAverage_const_mul, bernoulliAverage_subset_ind]
    have hq2 : q ^ I.card * q ^ I.card = (q ^ 2) ^ I.card := by
      rw [← mul_pow, sq]
    linear_combination (p * (I.card : ℝ) ^ 2 * Real.exp (p * M * (I.card : ℝ))) * hq2
  refine hgroup.trans ?_
  set A : ℝ := (n : ℝ) * q ^ 2 * Real.exp (p * M)
  have hA0 : 0 ≤ A := by positivity
  have hfib : ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ 2 ≤ I.card),
      (q ^ 2) ^ I.card * (p * (I.card : ℝ) ^ 2 * Real.exp (p * M * (I.card : ℝ))) =
      ∑ t ∈ Finset.Icc 2 n,
        (n.choose t : ℝ) * ((q ^ 2) ^ t * (p * (t : ℝ) ^ 2 * Real.exp (p * M * (t : ℝ)))) := by
    have h1 := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ 2 ≤ I.card))
      (t := Finset.Icc 2 n) (g := Finset.card)
      (fun I hI ↦ by
        rw [Finset.mem_filter] at hI; rw [Finset.mem_Icc]
        exact ⟨hI.2, by simpa using Finset.card_le_univ I⟩)
      (fun I ↦ (q ^ 2) ^ I.card * (p * (I.card : ℝ) ^ 2 * Real.exp (p * M * (I.card : ℝ))))
    rw [← h1]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hfilt : ((Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ 2 ≤ I.card)).filter
        (fun I ↦ I.card = t) = (Finset.univ : Finset (Fin n)).powersetCard t := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ (Finset.mem_Icc.mp ht).1, h⟩⟩
    rw [hfilt]
    have hcong : ∀ I ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
        (q ^ 2) ^ I.card * (p * (I.card : ℝ) ^ 2 * Real.exp (p * M * (I.card : ℝ))) =
        (q ^ 2) ^ t * (p * (t : ℝ) ^ 2 * Real.exp (p * M * (t : ℝ))) := fun I hI ↦ by
      rw [(Finset.mem_powersetCard.mp hI).2]
    rw [Finset.sum_congr rfl hcong, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hfib]
  have hterm_t : ∀ t ∈ Finset.Icc 2 n,
      (n.choose t : ℝ) * ((q ^ 2) ^ t * (p * (t : ℝ) ^ 2 * Real.exp (p * M * (t : ℝ)))) ≤
      2 * p * A ^ 2 * (A ^ (t - 2) / ((t - 2).factorial : ℝ)) := by
    intro t ht
    have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
    have hch : (n.choose t : ℝ) ≤ (n : ℝ) ^ t / (t.factorial : ℝ) := by
      have h1 : n.choose t * t.factorial ≤ n ^ t := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow n t
      rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos t))]
      exact_mod_cast h1
    have hsq_fact : (t : ℝ) ^ 2 / (t.factorial : ℝ) ≤ 2 / ((t - 2).factorial : ℝ) := by
      set j := t - 2
      have htj : t = j + 2 := (Nat.sub_add_cancel ht2).symm
      rw [htj]
      have hfact : ((j + 2).factorial : ℝ) = (j + 2 : ℝ) * (j + 1 : ℝ) * (j.factorial : ℝ) := by
        have h1 : (j + 2).factorial = (j + 2) * (j + 1) * j.factorial := by
          simp [Nat.factorial_succ, mul_assoc]
        exact_mod_cast h1
      rw [hfact]
      have hfp : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
      rw [div_le_div_iff₀ (by positivity) hfp]
      push_cast; nlinarith
    have hAt : (n : ℝ) ^ t * (q ^ 2) ^ t * Real.exp (p * M * (t : ℝ)) = A ^ t := by
      rw [show A ^ t = (n : ℝ) ^ t * (q ^ 2) ^ t * (Real.exp (p * M)) ^ t by
        simp only [A, mul_pow]]
      congr 1; rw [← Real.exp_nat_mul]; ring_nf
    have hAsplit : A ^ t = A ^ 2 * A ^ (t - 2) := by rw [← pow_add, Nat.add_sub_of_le ht2]
    calc (n.choose t : ℝ) * ((q ^ 2) ^ t * (p * (t : ℝ) ^ 2 * Real.exp (p * M * (t : ℝ))))
        ≤ ((n : ℝ) ^ t / (t.factorial : ℝ)) *
            ((q ^ 2) ^ t * (p * (t : ℝ) ^ 2 * Real.exp (p * M * (t : ℝ)))) :=
          mul_le_mul_of_nonneg_right hch (by positivity)
      _ = p * ((n : ℝ) ^ t * (q ^ 2) ^ t * Real.exp (p * M * (t : ℝ))) *
            ((t : ℝ) ^ 2 / (t.factorial : ℝ)) := by ring
      _ = p * A ^ t * ((t : ℝ) ^ 2 / (t.factorial : ℝ)) := by rw [hAt]
      _ ≤ p * A ^ t * (2 / ((t - 2).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq_fact (by positivity)
      _ = 2 * p * A ^ 2 * (A ^ (t - 2) / ((t - 2).factorial : ℝ)) := by rw [hAsplit]; ring
  calc ∑ t ∈ Finset.Icc 2 n,
        (n.choose t : ℝ) * ((q ^ 2) ^ t * (p * (t : ℝ) ^ 2 * Real.exp (p * M * (t : ℝ))))
      ≤ ∑ t ∈ Finset.Icc 2 n, 2 * p * A ^ 2 * (A ^ (t - 2) / ((t - 2).factorial : ℝ)) :=
        Finset.sum_le_sum hterm_t
    _ = 2 * p * A ^ 2 * ∑ t ∈ Finset.Icc 2 n, A ^ (t - 2) / ((t - 2).factorial : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * p * A ^ 2 * ∑ j ∈ Finset.range (n + 1), A ^ j / (j.factorial : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hinj : ∑ t ∈ Finset.Icc 2 n, A ^ (t - 2) / ((t - 2).factorial : ℝ) =
            ∑ j ∈ (Finset.Icc 2 n).image (fun t ↦ t - 2), A ^ j / (j.factorial : ℝ) := by
          symm
          refine Finset.sum_image fun a ha b hb hEq ↦ ?_
          have ha2 : 2 ≤ a := (Finset.mem_Icc.mp ha).1
          have hb2 : 2 ≤ b := (Finset.mem_Icc.mp hb).1
          omega
        rw [hinj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
        intro j hj
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
        rw [Finset.mem_range]
        have htn : t ≤ n := (Finset.mem_Icc.mp ht).2
        omega
    _ ≤ 2 * p * A ^ 2 * Real.exp A :=
        mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hA0 (n + 1)) (by positivity)

/-- **Disproof of Proposition 4.1 (`pseudocalibration.tex:41-57`) at `d = √n, k = C√n`**:
for every constant `C > 0` and every `ε > 0`, for all sufficiently large `n`, taking `p = 1/√n`
(average degree `d = n p = √n`) and `q = C/√n` (planted size `k = n q = C√n`), the total
variation distance between the naïve planted distribution `𝒟_pl` and `G(n, p)` is `< ε`,
refuting the claim that `𝒟_pl` is distinguishable with `Ω(1)` probability for all `d = O(√n)`
and `k = Ω(n/d)`. -/
theorem naive_planted_indistinguishable_sqrt_n {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      ∃ (p q : ℝ≥0) (hp : p ≤ 1) (hq : q ≤ 1),
        (p : ℝ) = 1 / Real.sqrt n ∧ (q : ℝ) = C / Real.sqrt n ∧
          dist (plantedGraphPMF n p q hp hq) (erdosRenyiPMF n p hp) < ε := by
  classical
  set B : ℝ := 2 * (C ^ 2 * Real.exp (2 * C)) ^ 2 * Real.exp (C ^ 2 * Real.exp (2 * C))
  have hB0 : 0 ≤ B := by positivity
  set K : ℝ := max (max 4 (C ^ 2)) (max (max (4 / C ^ 2) (81 / (C ^ 2 * ε ^ 4)))
    (81 * B ^ 2 / ε ^ 4 + 1))
  refine ⟨Nat.ceil K + 1, fun n hn ↦ ?_⟩
  have hnK : K < (n : ℝ) :=
    (Nat.le_ceil K).trans_lt (by exact_mod_cast (show Nat.ceil K < n by omega))
  have hn4 : (4 : ℝ) < n := (le_max_left _ _ |>.trans (le_max_left _ _)).trans_lt hnK
  have hnpos : (0 : ℝ) < n := by linarith
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hsqn_ge2 : (2 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hnpos.le]; linarith
  have hCsqn : C ≤ Real.sqrt n := by
    rw [Real.le_sqrt hC.le hnpos.le]
    exact ((le_max_right _ _ |>.trans (le_max_left _ _)).trans_lt hnK).le
  let p : ℝ≥0 := ⟨1 / Real.sqrt n, by positivity⟩
  let q : ℝ≥0 := ⟨C / Real.sqrt n, by positivity⟩
  have hp12 : (p : ℝ) ≤ 1 / 2 := by
    change 1 / Real.sqrt n ≤ 1 / 2
    rw [div_le_div_iff₀ hsqn_pos (by norm_num)]; linarith
  have hp : p ≤ 1 := by change (p : ℝ) ≤ 1; linarith
  have hq : q ≤ 1 := by change C / Real.sqrt n ≤ 1; rwa [div_le_one hsqn_pos]
  have hp0 : (0 : ℝ) < p := by change 0 < 1 / Real.sqrt n; positivity
  have hp1 : (p : ℝ) < 1 := by linarith
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hq1 : (q : ℝ) ≤ 1 := by exact_mod_cast hq
  refine ⟨p, q, hp, hq, rfl, rfl, ?_⟩
  set M : ℕ := Nat.floor (2 * C * Real.sqrt n)
  have hM_le : (M : ℝ) ≤ 2 * C * Real.sqrt n := Nat.floor_le (by positivity)
  have hpM_le : (p : ℝ) * M ≤ 2 * C := by
    calc (p : ℝ) * M ≤ (1 / Real.sqrt n) * (2 * C * Real.sqrt n) :=
          mul_le_mul_of_nonneg_left hM_le hp0.le
      _ = 2 * C := by field_simp [hsqn_pos.ne']
  have htail : Cslib.BitString.bernoulliAverage (q : ℝ) (fun s : Fin n → Bool ↦
      if (boolToFinset s).card ≤ M then (0 : ℝ) else 1) ≤ 1 / (C * Real.sqrt n) := by
    have hmean : (n : ℝ) * q = C * Real.sqrt n := by
      change (n : ℝ) * (C / Real.sqrt n) = C * Real.sqrt n
      have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnpos.le
      field_simp [hsqn_pos.ne']; linarith
    have hM_gt : 2 * ((n : ℝ) * q) - 1 < M := by
      rw [hmean]; linarith [Nat.lt_floor_add_one (2 * C * Real.sqrt n)]
    have hcheb_pt : ∀ s : Fin n → Bool,
        (if (boolToFinset s).card ≤ M then (0 : ℝ) else 1) ≤
          (((boolToFinset s).card : ℝ) - (n : ℝ) * q) ^ 2 / ((n : ℝ) * q) ^ 2 := by
      intro s
      by_cases hle : (boolToFinset s).card ≤ M
      · rw [ite_eq_left hle]; positivity
      · rw [ite_eq_right hle]
        have hgt : (M + 1 : ℕ) ≤ (boolToFinset s).card := by omega
        have hgtR : 2 * ((n : ℝ) * q) ≤ ((boolToFinset s).card : ℝ) := by
          have : (M : ℝ) + 1 ≤ ((boolToFinset s).card : ℝ) := by exact_mod_cast hgt
          linarith
        have hdiff : (n : ℝ) * q ≤ ((boolToFinset s).card : ℝ) - (n : ℝ) * q := by linarith
        have hpos : 0 < (n : ℝ) * q := by rw [hmean]; positivity
        rw [le_div_iff₀ (sq_pos_of_pos hpos), one_mul]
        exact pow_le_pow_left₀ hpos.le hdiff 2
    have hvar : Cslib.BitString.bernoulliAverage (q : ℝ) (fun s : Fin n → Bool ↦
        (((boolToFinset s).card : ℝ) - (n : ℝ) * q) ^ 2) = (n : ℝ) * q * (1 - q) := by
      have hcard_sum : ∀ s : Fin n → Bool,
          ((boolToFinset s).card : ℝ) - (n : ℝ) * q =
            ∑ v : Fin n, ((if s v then (1 : ℝ) else 0) - q) := fun s ↦ by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        congr 1; simp [boolToFinset, Finset.sum_boole]
      simp_rw [hcard_sum, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Cslib.BitString.bernoulliAverage_sum]
      have hinner : ∀ u : Fin n,
          Cslib.BitString.bernoulliAverage (q : ℝ) (fun s : Fin n → Bool ↦
            ∑ v : Fin n, ((if s u then (1 : ℝ) else 0) - q) *
              ((if s v then (1 : ℝ) else 0) - q)) = (q : ℝ) * (1 - q) := by
        intro u
        rw [Cslib.BitString.bernoulliAverage_sum, Finset.sum_eq_single u]
        · have hprod : ∀ s : Fin n → Bool,
              ((if s u then (1 : ℝ) else 0) - q) * ((if s u then (1 : ℝ) else 0) - q) =
                ∏ w : Fin n, if w = u then ((if s w then (1 : ℝ) else 0) - q) ^ 2 else 1 :=
            fun s ↦ by simp [sq]
          simp_rw [hprod]
          rw [Cslib.BitString.bernoulliAverage_prod
            (g := fun w b ↦ if w = u then ((if b then (1 : ℝ) else 0) - q) ^ 2 else 1),
            Finset.prod_eq_single u]
          · simp only [↓reduceIte, Bool.false_eq_true]; ring
          · intro w _ hwu; simp only [hwu, ↓reduceIte]; ring
          · intro h; exact (h (Finset.mem_univ u)).elim
        · intro v _ hvu
          have hprod : ∀ s : Fin n → Bool,
              ((if s u then (1 : ℝ) else 0) - q) * ((if s v then (1 : ℝ) else 0) - q) =
                ∏ w : Fin n, if w = u then ((if s w then (1 : ℝ) else 0) - q)
                  else if w = v then ((if s w then (1 : ℝ) else 0) - q) else 1 := fun s ↦ by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
              ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩)]
            have hrest : ∏ w ∈ (Finset.univ.erase u).erase v,
                (if w = u then ((if s w then (1 : ℝ) else 0) - q)
                  else if w = v then ((if s w then (1 : ℝ) else 0) - q) else 1) = 1 :=
              Finset.prod_eq_one fun w hw ↦ by
                have h1 : w ≠ v := (Finset.mem_erase.mp hw).1
                have h2 : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
                simp [h1, h2]
            simp [hvu, hrest]
          simp_rw [hprod]
          rw [Cslib.BitString.bernoulliAverage_prod
            (g := fun w b ↦ if w = u then ((if b then (1 : ℝ) else 0) - q)
              else if w = v then ((if b then (1 : ℝ) else 0) - q) else 1)]
          refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
          simp only [↓reduceIte, Bool.false_eq_true]; ring
        · intro h; exact (h (Finset.mem_univ u)).elim
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    calc Cslib.BitString.bernoulliAverage (q : ℝ) (fun s : Fin n → Bool ↦
          if (boolToFinset s).card ≤ M then (0 : ℝ) else 1)
        ≤ Cslib.BitString.bernoulliAverage (q : ℝ) (fun s : Fin n → Bool ↦
            (((boolToFinset s).card : ℝ) - (n : ℝ) * q) ^ 2 / ((n : ℝ) * q) ^ 2) :=
          Cslib.BitString.bernoulliAverage_mono hq0 hq1 hcheb_pt
      _ = (Cslib.BitString.bernoulliAverage (q : ℝ) (fun s : Fin n → Bool ↦
            (((boolToFinset s).card : ℝ) - (n : ℝ) * q) ^ 2)) / ((n : ℝ) * q) ^ 2 := by
          simp_rw [div_eq_inv_mul]; rw [Cslib.BitString.bernoulliAverage_const_mul]
      _ = ((n : ℝ) * q * (1 - q)) / ((n : ℝ) * q) ^ 2 := by rw [hvar]
      _ ≤ ((n : ℝ) * q) / ((n : ℝ) * q) ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          nlinarith [mul_nonneg hnpos.le hq0]
      _ = 1 / (C * Real.sqrt n) := by
          rw [hmean]; field_simp [(mul_pos hC hsqn_pos).ne']
  have hdist_eq : dist (plantedGraphPMF n p q hp hq) (erdosRenyiPMF n p hp) =
      (∑ ω₀ : NonDiagEdge n → Bool,
        |Cslib.BitString.bernoulliAverage (q : ℝ) (fun s : Fin n → Bool ↦
            Cslib.BitString.bernoulliWeight (p : ℝ) ω₀ *
              (((1 - (p : ℝ)) ^ ((boolToFinset s).card.choose 2))⁻¹ *
                indSetIndicator (edgesInside (boolToFinset s)) ω₀)) -
          Cslib.BitString.bernoulliWeight (p : ℝ) ω₀|) / 2 := by
    rw [Cslib.Probability.PMF.dist_eq, ← (edgeBoolEquiv n).sum_comp]
    congr 1
    refine Finset.sum_congr rfl fun ω₀ _ ↦ ?_
    rw [erdosRenyiPMF_apply_toReal]
    congr 1
    congr 1
    rw [plantedGraphPMF, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun s _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
    unfold Cslib.BitString.bernoulliAverage
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [ENNReal.toReal_mul, subsetBoolPMF_apply_toReal]
    congr 1
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun ω _ ↦ by
      split_ifs <;> simp [PMF.apply_ne_top])]
    have hsum : ∑ ω : NonDiagEdge n → Bool,
        (if edgeBoolEquiv n ω₀ = edgeBoolEquiv n (plantedGraphOf (boolToFinset s) ω) then
          edgeVecPMF n p hp ω else 0).toReal =
        ∑ ω : NonDiagEdge n → Bool,
          if plantedGraphOf (boolToFinset s) ω = ω₀ then
            Cslib.BitString.bernoulliWeight (p : ℝ) ω else 0 := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      have hiff : edgeBoolEquiv n ω₀ = edgeBoolEquiv n (plantedGraphOf (boolToFinset s) ω) ↔
          plantedGraphOf (boolToFinset s) ω = ω₀ := by
        rw [(edgeBoolEquiv n).injective.eq_iff, eq_comm]
      by_cases h : plantedGraphOf (boolToFinset s) ω = ω₀
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, edgeVecPMF_apply_toReal]
      · rw [ite_eq_right (fun h' ↦ h (hiff.mp h')), ite_eq_right h, ENNReal.toReal_zero]
    rw [hsum, planted_cond_likelihood_ratio hp0 hp1 (boolToFinset s) ω₀]
    ring
  rw [hdist_eq]
  let L : (Fin n → Bool) → (NonDiagEdge n → Bool) → ℝ := fun s ω₀ ↦
    ((1 - (p : ℝ)) ^ ((boolToFinset s).card.choose 2))⁻¹ *
      indSetIndicator (edgesInside (boolToFinset s)) ω₀
  let Lgood : (NonDiagEdge n → Bool) → ℝ := fun ω₀ ↦
    Cslib.BitString.bernoulliAverage (q : ℝ) fun s ↦
      if (boolToFinset s).card ≤ M then L s ω₀ else 0
  let Lbad : (NonDiagEdge n → Bool) → ℝ := fun ω₀ ↦
    Cslib.BitString.bernoulliAverage (q : ℝ) fun s ↦
      if (boolToFinset s).card ≤ M then 0 else L s ω₀
  have hL_nn : ∀ s ω₀, 0 ≤ L s ω₀ := fun s ω₀ ↦
    mul_nonneg (inv_nonneg.mpr (pow_nonneg (sub_pos.mpr hp1).le _)) (indSetIndicator_nonneg _ _)
  have hw_nn : ∀ ω₀ : NonDiagEdge n → Bool, 0 ≤ Cslib.BitString.bernoulliWeight (p : ℝ) ω₀ :=
    fun ω₀ ↦ by
      unfold Cslib.BitString.bernoulliWeight
      refine Finset.prod_nonneg fun e _ ↦ ?_
      cases ω₀ e
      · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
      · simp only [↓reduceIte]; linarith
  have hsplit_L : ∀ ω₀,
      Cslib.BitString.bernoulliAverage (q : ℝ) (fun s ↦
        Cslib.BitString.bernoulliWeight (p : ℝ) ω₀ * L s ω₀) -
        Cslib.BitString.bernoulliWeight (p : ℝ) ω₀ =
      Cslib.BitString.bernoulliWeight (p : ℝ) ω₀ * ((Lgood ω₀ - 1) + Lbad ω₀) := fun ω₀ ↦ by
    rw [Cslib.BitString.bernoulliAverage_const_mul]
    have hadd : Cslib.BitString.bernoulliAverage (q : ℝ) (fun s ↦ L s ω₀) =
        Lgood ω₀ + Lbad ω₀ := by
      rw [← Cslib.BitString.bernoulliAverage_add]
      congr 1; funext s; by_cases h : (boolToFinset s).card ≤ M <;> simp [h]
    rw [hadd]; ring
  have htri : ∑ ω₀ : NonDiagEdge n → Bool,
      |Cslib.BitString.bernoulliAverage (q : ℝ) (fun s ↦
          Cslib.BitString.bernoulliWeight (p : ℝ) ω₀ * L s ω₀) -
        Cslib.BitString.bernoulliWeight (p : ℝ) ω₀| ≤
      (∑ ω₀ : NonDiagEdge n → Bool,
        Cslib.BitString.bernoulliWeight (p : ℝ) ω₀ * |Lgood ω₀ - 1|) +
      (∑ ω₀ : NonDiagEdge n → Bool,
        Cslib.BitString.bernoulliWeight (p : ℝ) ω₀ * Lbad ω₀) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω₀ _ ↦ ?_
    rw [hsplit_L ω₀, abs_mul, abs_of_nonneg (hw_nn ω₀), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hw_nn ω₀)
    have hLbad_nn : 0 ≤ Lbad ω₀ := by
      have h0 := Cslib.BitString.bernoulliAverage_mono hq0 hq1 (f := fun _ ↦ (0 : ℝ))
        (g := fun s ↦ if (boolToFinset s).card ≤ M then 0 else L s ω₀) (fun s ↦ by
          split_ifs
          · exact le_rfl
          · exact hL_nn s ω₀)
      simpa [Cslib.BitString.bernoulliAverage_const] using h0
    calc |(Lgood ω₀ - 1) + Lbad ω₀| ≤ |Lgood ω₀ - 1| + |Lbad ω₀| := abs_add_le _ _
      _ = |Lgood ω₀ - 1| + Lbad ω₀ := by rw [abs_of_nonneg hLbad_nn]
  have hEL : ∀ s : Fin n → Bool,
      Cslib.BitString.bernoulliAverage (p : ℝ) (fun ω₀ ↦ L s ω₀) = 1 := fun s ↦ by
    have h := bernoulliAverage_planted_likelihood_mul hp0 hp1 (boolToFinset s) ∅
    have h0 : edgesInside (∅ : Finset (Fin n)) = ∅ := by
      ext ⟨e, he⟩
      simp only [edgesInside, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_forall]
      induction e using Sym2.ind with
      | _ u v => exact ⟨u, Sym2.mem_mk_left u v, not_false⟩
    simpa [L, h0, indSetIndicator_eq_prod] using h
  have hELbad : (∑ ω₀ : NonDiagEdge n → Bool,
      Cslib.BitString.bernoulliWeight (p : ℝ) ω₀ * Lbad ω₀) =
      Cslib.BitString.bernoulliAverage (q : ℝ) (fun s : Fin n → Bool ↦
        if (boolToFinset s).card ≤ M then (0 : ℝ) else 1) := by
    change Cslib.BitString.bernoulliAverage (p : ℝ) Lbad = _
    unfold Lbad Cslib.BitString.bernoulliAverage
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have : ∑ ω₀ : NonDiagEdge n → Bool,
        Cslib.BitString.bernoulliWeight (p : ℝ) ω₀ *
          (Cslib.BitString.bernoulliWeight (q : ℝ) s *
            if (boolToFinset s).card ≤ M then 0 else L s ω₀) =
        Cslib.BitString.bernoulliWeight (q : ℝ) s *
          if (boolToFinset s).card ≤ M then 0 else
            Cslib.BitString.bernoulliAverage (p : ℝ) (fun ω₀ ↦ L s ω₀) := by
      by_cases h : (boolToFinset s).card ≤ M
      · simp [h]
      · simp only [h, ↓reduceIte, Cslib.BitString.bernoulliAverage, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω₀ _ ↦ by ring
    rw [this, hEL s]
  have hELgood : Cslib.BitString.bernoulliAverage (p : ℝ) Lgood =
      1 - Cslib.BitString.bernoulliAverage (q : ℝ) (fun s : Fin n → Bool ↦
        if (boolToFinset s).card ≤ M then (0 : ℝ) else 1) := by
    have hsum1 : Cslib.BitString.bernoulliAverage (p : ℝ) Lgood +
        Cslib.BitString.bernoulliAverage (p : ℝ) Lbad = 1 := by
      rw [← Cslib.BitString.bernoulliAverage_add]
      have hEq : (fun ω₀ ↦ Lgood ω₀ + Lbad ω₀) =
          fun ω₀ ↦ Cslib.BitString.bernoulliAverage (q : ℝ) (fun s ↦ L s ω₀) := by
        funext ω₀; rw [← Cslib.BitString.bernoulliAverage_add]
        congr 1; funext s; by_cases h : (boolToFinset s).card ≤ M <;> simp [h]
      rw [hEq]
      unfold Cslib.BitString.bernoulliAverage
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have hinner : ∀ s : Fin n → Bool,
          ∑ ω₀ : NonDiagEdge n → Bool,
            Cslib.BitString.bernoulliWeight (p : ℝ) ω₀ *
              (Cslib.BitString.bernoulliWeight (q : ℝ) s * L s ω₀) =
          Cslib.BitString.bernoulliWeight (q : ℝ) s := fun s ↦ by
        have : ∑ ω₀ : NonDiagEdge n → Bool,
            Cslib.BitString.bernoulliWeight (p : ℝ) ω₀ *
              (Cslib.BitString.bernoulliWeight (q : ℝ) s * L s ω₀) =
            Cslib.BitString.bernoulliWeight (q : ℝ) s *
              Cslib.BitString.bernoulliAverage (p : ℝ) (fun ω₀ ↦ L s ω₀) := by
          unfold Cslib.BitString.bernoulliAverage
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω₀ _ ↦ by ring
        rw [this, hEL s, mul_one]
      simp_rw [hinner]
      simpa [Cslib.BitString.bernoulliAverage] using
        Cslib.BitString.bernoulliAverage_const (ι := Fin n) (p := (q : ℝ)) (1 : ℝ)
    change Cslib.BitString.bernoulliAverage (p : ℝ) Lbad = _ at hELbad
    linarith
  have hCS : (∑ ω₀ : NonDiagEdge n → Bool,
      Cslib.BitString.bernoulliWeight (p : ℝ) ω₀ * |Lgood ω₀ - 1|) ^ 2 ≤
      Cslib.BitString.bernoulliAverage (p : ℝ) (fun ω₀ ↦ (Lgood ω₀ - 1) ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (NonDiagEdge n → Bool))
      (fun ω₀ ↦ Real.sqrt (Cslib.BitString.bernoulliWeight (p : ℝ) ω₀))
      (fun ω₀ ↦ Real.sqrt (Cslib.BitString.bernoulliWeight (p : ℝ) ω₀) * |Lgood ω₀ - 1|)
    have hl : ∑ ω₀, Real.sqrt (Cslib.BitString.bernoulliWeight (p : ℝ) ω₀) *
        (Real.sqrt (Cslib.BitString.bernoulliWeight (p : ℝ) ω₀) * |Lgood ω₀ - 1|) =
        ∑ ω₀, Cslib.BitString.bernoulliWeight (p : ℝ) ω₀ * |Lgood ω₀ - 1| :=
      Finset.sum_congr rfl fun ω₀ _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hw_nn ω₀)]
    have hr1 : ∑ ω₀ : NonDiagEdge n → Bool,
        Real.sqrt (Cslib.BitString.bernoulliWeight (p : ℝ) ω₀) ^ 2 = 1 := by
      have : ∑ ω₀ : NonDiagEdge n → Bool,
          Real.sqrt (Cslib.BitString.bernoulliWeight (p : ℝ) ω₀) ^ 2 =
          Cslib.BitString.bernoulliAverage (p : ℝ) (fun _ : NonDiagEdge n → Bool ↦ (1 : ℝ)) := by
        unfold Cslib.BitString.bernoulliAverage
        exact Finset.sum_congr rfl fun ω₀ _ ↦ by rw [Real.sq_sqrt (hw_nn ω₀), mul_one]
      rw [this, Cslib.BitString.bernoulliAverage_const]
    have hr2 : ∑ ω₀, (Real.sqrt (Cslib.BitString.bernoulliWeight (p : ℝ) ω₀) *
        |Lgood ω₀ - 1|) ^ 2 =
        Cslib.BitString.bernoulliAverage (p : ℝ) (fun ω₀ ↦ (Lgood ω₀ - 1) ^ 2) := by
      unfold Cslib.BitString.bernoulliAverage
      exact Finset.sum_congr rfl fun ω₀ _ ↦ by rw [mul_pow, Real.sq_sqrt (hw_nn ω₀), sq_abs]
    rw [hl, hr1, hr2, one_mul] at hsq
    exact hsq
  have hELgood_sq : Cslib.BitString.bernoulliAverage (p : ℝ) (fun ω₀ ↦ (Lgood ω₀ - 1) ^ 2) ≤
      B / Real.sqrt n + 2 / (C * Real.sqrt n) := by
    have hexp : Cslib.BitString.bernoulliAverage (p : ℝ) (fun ω₀ ↦ (Lgood ω₀ - 1) ^ 2) =
        Cslib.BitString.bernoulliAverage (p : ℝ) (fun ω₀ ↦ Lgood ω₀ ^ 2) -
          2 * Cslib.BitString.bernoulliAverage (p : ℝ) Lgood + 1 := by
      have h1 : ∀ ω₀, (Lgood ω₀ - 1) ^ 2 = Lgood ω₀ ^ 2 + (-2) * Lgood ω₀ + 1 := fun _ ↦ by ring
      simp_rw [h1]
      rw [Cslib.BitString.bernoulliAverage_add, Cslib.BitString.bernoulliAverage_add,
        Cslib.BitString.bernoulliAverage_const_mul, Cslib.BitString.bernoulliAverage_const]
      ring
    have hL2 : Cslib.BitString.bernoulliAverage (p : ℝ) (fun ω₀ ↦ Lgood ω₀ ^ 2) =
        Cslib.BitString.bernoulliAverage (q : ℝ) (fun s₁ : Fin n → Bool ↦
          Cslib.BitString.bernoulliAverage (q : ℝ) (fun s₂ : Fin n → Bool ↦
            if (boolToFinset s₁).card ≤ M ∧ (boolToFinset s₂).card ≤ M then
              ((1 - (p : ℝ)) ^ (((boolToFinset s₁ ∩ boolToFinset s₂).card).choose 2))⁻¹
            else 0)) := by
      have hsq : ∀ ω₀, Lgood ω₀ ^ 2 =
          ∑ s₁ : Fin n → Bool, ∑ s₂ : Fin n → Bool,
            Cslib.BitString.bernoulliWeight (q : ℝ) s₁ *
              Cslib.BitString.bernoulliWeight (q : ℝ) s₂ *
              if (boolToFinset s₁).card ≤ M ∧ (boolToFinset s₂).card ≤ M then
                L s₁ ω₀ * L s₂ ω₀
              else 0 := fun ω₀ ↦ by
        unfold Lgood Cslib.BitString.bernoulliAverage
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
        by_cases h1 : (boolToFinset s₁).card ≤ M
        · by_cases h2 : (boolToFinset s₂).card ≤ M
          · simp only [h1, h2, and_self, ↓reduceIte]; ring
          · simp [h1, h2]
        · simp [h1]
      simp_rw [hsq]
      rw [Cslib.BitString.bernoulliAverage_sum]
      simp_rw [Cslib.BitString.bernoulliAverage_sum]
      unfold Cslib.BitString.bernoulliAverage
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
      have hfact : ∑ ω₀ : NonDiagEdge n → Bool,
          Cslib.BitString.bernoulliWeight (p : ℝ) ω₀ *
            (Cslib.BitString.bernoulliWeight (q : ℝ) s₁ *
              Cslib.BitString.bernoulliWeight (q : ℝ) s₂ *
              if (boolToFinset s₁).card ≤ M ∧ (boolToFinset s₂).card ≤ M then
                L s₁ ω₀ * L s₂ ω₀
              else 0) =
          Cslib.BitString.bernoulliWeight (q : ℝ) s₁ *
            (Cslib.BitString.bernoulliWeight (q : ℝ) s₂ *
              if (boolToFinset s₁).card ≤ M ∧ (boolToFinset s₂).card ≤ M then
                Cslib.BitString.bernoulliAverage (p : ℝ) (fun ω₀ ↦ L s₁ ω₀ * L s₂ ω₀)
              else 0) := by
        by_cases h12 : (boolToFinset s₁).card ≤ M ∧ (boolToFinset s₂).card ≤ M
        · simp only [h12, and_self, ↓reduceIte, Cslib.BitString.bernoulliAverage, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω₀ _ ↦ by ring
        · simp [h12]
      rw [hfact]
      by_cases h12 : (boolToFinset s₁).card ≤ M ∧ (boolToFinset s₂).card ≤ M
      · simp only [h12, and_self, ↓reduceIte]
        rw [bernoulliAverage_planted_likelihood_mul hp0 hp1 (boolToFinset s₁) (boolToFinset s₂)]
      · simp [h12]
    have hL2_le : Cslib.BitString.bernoulliAverage (p : ℝ) (fun ω₀ ↦ Lgood ω₀ ^ 2) - 1 ≤
        B / Real.sqrt n := by
      rw [hL2]
      have h1 : Cslib.BitString.bernoulliAverage (q : ℝ) (fun s₁ : Fin n → Bool ↦
          Cslib.BitString.bernoulliAverage (q : ℝ) (fun s₂ : Fin n → Bool ↦
            if (boolToFinset s₁).card ≤ M ∧ (boolToFinset s₂).card ≤ M then
              ((1 - (p : ℝ)) ^ (((boolToFinset s₁ ∩ boolToFinset s₂).card).choose 2))⁻¹
            else 0)) - 1 ≤
          Cslib.BitString.bernoulliAverage (q : ℝ) (fun s₁ : Fin n → Bool ↦
            Cslib.BitString.bernoulliAverage (q : ℝ) (fun s₂ : Fin n → Bool ↦
              if (boolToFinset s₁).card ≤ M ∧ (boolToFinset s₂).card ≤ M then
                ((1 - (p : ℝ)) ^ (((boolToFinset s₁ ∩ boolToFinset s₂).card).choose 2))⁻¹ - 1
              else 0)) := by
        have hconst : (1 : ℝ) = Cslib.BitString.bernoulliAverage (q : ℝ) (fun _ : Fin n → Bool ↦
            Cslib.BitString.bernoulliAverage (q : ℝ) (fun _ : Fin n → Bool ↦ (1 : ℝ))) := by
          simp [Cslib.BitString.bernoulliAverage_const]
        have hsub : Cslib.BitString.bernoulliAverage (q : ℝ) (fun s₁ : Fin n → Bool ↦
            Cslib.BitString.bernoulliAverage (q : ℝ) (fun s₂ : Fin n → Bool ↦
              if (boolToFinset s₁).card ≤ M ∧ (boolToFinset s₂).card ≤ M then
                ((1 - (p : ℝ)) ^ (((boolToFinset s₁ ∩ boolToFinset s₂).card).choose 2))⁻¹
              else 0)) - 1 =
            Cslib.BitString.bernoulliAverage (q : ℝ) (fun s₁ : Fin n → Bool ↦
              Cslib.BitString.bernoulliAverage (q : ℝ) (fun s₂ : Fin n → Bool ↦
                (if (boolToFinset s₁).card ≤ M ∧ (boolToFinset s₂).card ≤ M then
                  ((1 - (p : ℝ)) ^ (((boolToFinset s₁ ∩ boolToFinset s₂).card).choose 2))⁻¹
                else 0) - 1)) := by
          conv_lhs => arg 2; rw [hconst]
          rw [← Cslib.BitString.bernoulliAverage_sub]
          congr 1; funext s₁; rw [← Cslib.BitString.bernoulliAverage_sub]
        rw [hsub]
        refine Cslib.BitString.bernoulliAverage_mono hq0 hq1 fun s₁ ↦
          Cslib.BitString.bernoulliAverage_mono hq0 hq1 fun s₂ ↦ ?_
        split_ifs <;> linarith
      refine h1.trans ((overlap_second_moment_excess_le hp0.le hp12 hq0 hq1).trans ?_)
      have hnq2 : (n : ℝ) * (q : ℝ) ^ 2 = C ^ 2 := by
        change (n : ℝ) * (C / Real.sqrt n) ^ 2 = C ^ 2
        rw [div_pow, Real.sq_sqrt hnpos.le]; field_simp [hnpos.ne']
      rw [hnq2]
      have hA_le : C ^ 2 * Real.exp ((p : ℝ) * M) ≤ C ^ 2 * Real.exp (2 * C) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpM_le) (sq_nonneg C)
      have hpow_le : (C ^ 2 * Real.exp ((p : ℝ) * M)) ^ 2 ≤ (C ^ 2 * Real.exp (2 * C)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hA_le 2
      have hexp_le : Real.exp (C ^ 2 * Real.exp ((p : ℝ) * M)) ≤
          Real.exp (C ^ 2 * Real.exp (2 * C)) := Real.exp_le_exp.mpr hA_le
      calc 2 * (p : ℝ) * (C ^ 2 * Real.exp ((p : ℝ) * M)) ^ 2 *
            Real.exp (C ^ 2 * Real.exp ((p : ℝ) * M))
          ≤ 2 * (p : ℝ) * (C ^ 2 * Real.exp (2 * C)) ^ 2 *
              Real.exp (C ^ 2 * Real.exp (2 * C)) := by
            have h1 := mul_le_mul hpow_le hexp_le (by positivity) (by positivity)
            have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (p : ℝ) by positivity)
            linarith
        _ = B / Real.sqrt n := by
            change 2 * (1 / Real.sqrt n) * _ * _ = _; simp only [B]; ring
    have h2tail : 2 * (1 / (C * Real.sqrt n)) = 2 / (C * Real.sqrt n) := by ring
    rw [hexp, hELgood]; linarith [hL2_le, htail, h2tail]
  by_cases hε1 : 1 < ε
  · rw [← hdist_eq]
    exact (Cslib.Probability.PMF.dist_le_one _ _).trans_lt hε1
  · have hε_le : ε ≤ 1 := not_lt.mp hε1
    have htail_small_sq : 1 / (C * Real.sqrt n) < ε ^ 2 / 9 := by
      have hK2 : 81 / (C ^ 2 * ε ^ 4) < (n : ℝ) :=
        ((le_max_right _ _ |>.trans (le_max_left _ _ |>.trans (le_max_right _ _))).trans_lt hnK)
      have h1 : 81 < (n : ℝ) * (C ^ 2 * ε ^ 4) := by rwa [div_lt_iff₀ (by positivity)] at hK2
      have h2 : 9 < C * Real.sqrt n * ε ^ 2 := by
        have hsq : (9 : ℝ) ^ 2 < (C * Real.sqrt n * ε ^ 2) ^ 2 := by
          calc (9 : ℝ) ^ 2 = 81 := by norm_num
            _ < (n : ℝ) * (C ^ 2 * ε ^ 4) := h1
            _ = (C * Real.sqrt n * ε ^ 2) ^ 2 := by
                rw [mul_pow, mul_pow, Real.sq_sqrt hnpos.le]; ring
        nlinarith [mul_pos (mul_pos hC hsqn_pos) (sq_pos_of_pos hε)]
      rw [div_lt_div_iff₀ (mul_pos hC hsqn_pos) (by norm_num)]; linarith
    have htail_small : 1 / (C * Real.sqrt n) < ε / 3 := by
      have hsq_le : ε ^ 2 ≤ ε := by nlinarith
      linarith
    have hB_small : B / Real.sqrt n < ε ^ 2 / 9 := by
      have hK3 : 81 * B ^ 2 / ε ^ 4 + 1 < (n : ℝ) :=
        ((le_max_right _ _ |>.trans (le_max_right _ _)).trans_lt hnK)
      have h1 : 81 * B ^ 2 < (n : ℝ) * ε ^ 4 := by
        have : 81 * B ^ 2 / ε ^ 4 < (n : ℝ) := by linarith
        rwa [div_lt_iff₀ (by positivity)] at this
      have h3 : (9 * B) ^ 2 < (Real.sqrt n * ε ^ 2) ^ 2 := by
        calc (9 * B) ^ 2 = 81 * B ^ 2 := by ring
          _ < (n : ℝ) * ε ^ 4 := h1
          _ = (Real.sqrt n * ε ^ 2) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hnpos.le]; ring
      have h4 : 9 * B < Real.sqrt n * ε ^ 2 := by
        nlinarith [mul_pos hsqn_pos (sq_pos_of_pos hε)]
      rw [div_lt_div_iff₀ hsqn_pos (by norm_num)]; linarith
    have hCS_val : ∑ ω₀ : NonDiagEdge n → Bool,
        Cslib.BitString.bernoulliWeight (p : ℝ) ω₀ * |Lgood ω₀ - 1| ≤
        Real.sqrt (B / Real.sqrt n + 2 / (C * Real.sqrt n)) := by
      have hnn : 0 ≤ ∑ ω₀ : NonDiagEdge n → Bool,
          Cslib.BitString.bernoulliWeight (p : ℝ) ω₀ * |Lgood ω₀ - 1| :=
        Finset.sum_nonneg fun ω₀ _ ↦ mul_nonneg (hw_nn ω₀) (abs_nonneg _)
      exact (Real.le_sqrt hnn (by positivity)).mpr (hCS.trans hELgood_sq)
    have hsqrt_lt : Real.sqrt (B / Real.sqrt n + 2 / (C * Real.sqrt n)) < ε := by
      rw [Real.sqrt_lt' hε]
      have h2t : 2 / (C * Real.sqrt n) = 2 * (1 / (C * Real.sqrt n)) := by ring
      linarith [sq_pos_of_pos hε]
    have hsum_lt : (∑ ω₀ : NonDiagEdge n → Bool,
        |Cslib.BitString.bernoulliAverage (q : ℝ) (fun s : Fin n → Bool ↦
            Cslib.BitString.bernoulliWeight (p : ℝ) ω₀ * L s ω₀) -
          Cslib.BitString.bernoulliWeight (p : ℝ) ω₀|) < 2 * ε := by
      calc _ ≤ (∑ ω₀ : NonDiagEdge n → Bool,
              Cslib.BitString.bernoulliWeight (p : ℝ) ω₀ * |Lgood ω₀ - 1|) +
            (∑ ω₀ : NonDiagEdge n → Bool,
              Cslib.BitString.bernoulliWeight (p : ℝ) ω₀ * Lbad ω₀) := htri
        _ ≤ Real.sqrt (B / Real.sqrt n + 2 / (C * Real.sqrt n)) + 1 / (C * Real.sqrt n) := by
            rw [hELbad]; exact add_le_add hCS_val htail
        _ < ε + ε / 3 := add_lt_add hsqrt_lt htail_small
        _ < 2 * ε := by linarith
    have : (∑ ω₀ : NonDiagEdge n → Bool,
        |Cslib.BitString.bernoulliAverage (q : ℝ) (fun s : Fin n → Bool ↦
            Cslib.BitString.bernoulliWeight (p : ℝ) ω₀ * L s ω₀) -
          Cslib.BitString.bernoulliWeight (p : ℝ) ω₀|) / 2 < ε := by linarith
    simpa only [L] using this

end Papers.arxiv_2111_09250
