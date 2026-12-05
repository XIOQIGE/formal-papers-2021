module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Mickelin, Sertac Karaman, "Recovering
   orthogonal tensors under arbitrarily strong, but locally correlated, noise",
   arXiv:2102.09661, https://arxiv.org/abs/2102.09661. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.CayleyTransform
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Instances.Matrix

import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Three-Factor Real Cayley Surjectivity onto `SO(n)`

This module establishes the surjective rational parameterization of `Matrix.specialOrthogonalGroup
(Fin n) ℝ` by three factors of `Matrix.orthCayley` on `skewAdjoint (Matrix (Fin n) (Fin n) ℝ)`:

* `diagSign s`: diagonal sign matrices in `SO(n)` (`Even s.card`).
* `exists_even_finset_det_add_diagSign_ne_zero`: every `Q ∈ SO(n)` satisfies
  `det (Q + diagSign s) ≠ 0` for at least one even-parity subset `s : Finset (Fin n)`.
* `exists_skewAdjoint_orthCayley_sq_eq_diagSign`: every even-parity `diagSign s` is the square
  `(Matrix.orthCayley S) * (Matrix.orthCayley S)` of a real Cayley rotation via disjoint `2 × 2`
  quarter-turns.
* `cayley3`, `cayley3_mem_specialOrthogonalGroup`, `cayley3_surjective`,
  `orthCayley_eq_inv_det_smul`, `cayley3_eq_inv_det_smul`, `continuous_orthCayley`,
  `continuous_cayley3`: global surjectivity, adjugate-denominator formula, and continuity of
  `(S₁, S₂, S₃) ↦ cayley3 S₁ S₂ S₃` on `SO(n)`.
-/

public section

namespace Papers.arxiv_2102_09661

open scoped BigOperators Matrix

section CayleySurjectivity

/-- Diagonal sign matrix `diagSign s` with `-1` on `s` and `+1` outside `s`. -/
def diagSign {n : ℕ} (s : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ if i ∈ s then (-1 : ℝ) else 1

@[simp, grind =] theorem diagSign_apply {n : ℕ} (s : Finset (Fin n)) (i j : Fin n) :
    diagSign s i j = if i = j then (if i ∈ s then (-1 : ℝ) else 1) else 0 := by
  simp [diagSign, Matrix.diagonal_apply]

theorem diagSign_mul_self {n : ℕ} (s : Finset (Fin n)) : diagSign s * diagSign s = 1 := by
  ext i j
  rw [diagSign, Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij; by_cases hi : i ∈ s <;> simp [hi]
  · simp [hij]

theorem det_diagSign {n : ℕ} (s : Finset (Fin n)) :
    (diagSign s).det = if Even s.card then 1 else -1 := by
  rw [diagSign, Matrix.det_diagonal]
  have hprod : (∏ i : Fin n, if i ∈ s then (-1 : ℝ) else 1) = (-1 : ℝ) ^ s.card := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ i ∈ s)]
    have h1 : (Finset.univ.filter fun i : Fin n ↦ i ∈ s) = s := by ext i; simp
    rw [h1]
    have hp1 : (∏ i ∈ s, if i ∈ s then (-1 : ℝ) else 1) = (-1 : ℝ) ^ s.card := by
      calc (∏ i ∈ s, if i ∈ s then (-1 : ℝ) else 1) = ∏ _i ∈ s, (-1 : ℝ) :=
            Finset.prod_congr rfl fun i hi ↦ by simp [hi]
        _ = (-1 : ℝ) ^ s.card := Finset.prod_const _
    have hp2 : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ s),
        if i ∈ s then (-1 : ℝ) else 1) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [hi]
    rw [hp1, hp2, mul_one]
  rw [hprod]
  rcases Nat.even_or_odd s.card with he | ho
  · simp [he, he.neg_one_pow]
  · have hne : ¬ Even s.card := Nat.not_even_iff_odd.mpr ho
    simp [hne, ho.neg_one_pow]

theorem diagSign_mem_specialOrthogonalGroup {n : ℕ} {s : Finset (Fin n)} (hs : Even s.card) :
    diagSign s ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  refine ⟨?_, by simp [det_diagSign, hs]⟩
  calc (diagSign s)ᵀ * diagSign s = diagSign s * diagSign s := by
        rw [diagSign, Matrix.diagonal_transpose]
    _ = 1 := diagSign_mul_self s

private lemma even_card_symmDiff_pair {n : ℕ} {a b : Fin n} (hab : a ≠ b) (s : Finset (Fin n)) :
    Even (symmDiff s {a, b}).card ↔ Even s.card := by
  have hparity : ∀ (x : Fin n) (t : Finset (Fin n)),
      (Even (symmDiff t {x}).card ↔ ¬ Even t.card) := by
    intro x t
    by_cases hx : x ∈ t
    · have hsd : symmDiff t {x} = t.erase x := by
        ext y; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
        constructor
        · rintro (⟨hy, hne⟩ | ⟨rfl, hnt⟩)
          · exact ⟨hne, hy⟩
          · exact False.elim (hnt hx)
        · rintro ⟨hne, hy⟩; exact Or.inl ⟨hy, hne⟩
      rw [hsd, Finset.card_erase_of_mem hx]
      have hpos : 0 < t.card := Finset.card_pos.mpr ⟨x, hx⟩
      rw [← Nat.not_odd_iff_even, ← Nat.not_odd_iff_even]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      simp [hk, Nat.odd_iff, Nat.succ_eq_add_one]; omega
    · have hsd : symmDiff t {x} = insert x t := by
        ext y; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (⟨hy, _⟩ | ⟨rfl, _⟩)
          · exact Or.inr hy
          · exact Or.inl rfl
        · rintro (rfl | hy)
          · exact Or.inr ⟨rfl, hx⟩
          · exact Or.inl ⟨hy, fun h ↦ hx (h ▸ hy)⟩
      rw [hsd, Finset.card_insert_of_notMem hx, Nat.even_add_one]
  have hpair : symmDiff s {a, b} = symmDiff (symmDiff s {a}) {b} := by
    ext y
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    by_cases ha' : y = a
    · rw [ha']; by_cases has : a ∈ s <;> simp [hab, has]
    · by_cases hb' : y = b
      · rw [hb']; by_cases hbs : b ∈ s <;> simp [hab.symm, hbs]
      · simp [ha', hb']
  rw [hpair, hparity b _, hparity a _, not_not]

private lemma prod_diagSign_symmDiff_pair {n : ℕ} {a b : Fin n} (_hab : a ≠ b)
    (t s : Finset (Fin n)) (ha : a ∈ t) (hb : b ∉ t) :
    (∏ i ∈ t, (if i ∈ symmDiff s {a, b} then (-1 : ℝ) else 1)) =
      - ∏ i ∈ t, (if i ∈ s then (-1 : ℝ) else 1) := by
  have ha_sd : a ∈ symmDiff s {a, b} ↔ a ∉ s := by simp [Finset.mem_symmDiff]
  have hother : ∀ i ∈ t.erase a,
      (if i ∈ symmDiff s {a, b} then (-1 : ℝ) else 1) = (if i ∈ s then (-1 : ℝ) else 1) := by
    intro i hi
    have hia : i ≠ a := Finset.ne_of_mem_erase hi
    have hit : i ∈ t := Finset.mem_of_mem_erase hi
    have hib : i ≠ b := fun h ↦ hb (h ▸ hit)
    have hmem : i ∈ symmDiff s {a, b} ↔ i ∈ s := by simp [Finset.mem_symmDiff, hia, hib]
    simp [hmem]
  rw [← Finset.mul_prod_erase t _ ha, ← Finset.mul_prod_erase t _ ha]
  rw [Finset.prod_congr rfl hother]
  by_cases has : a ∈ s
  · have hn : a ∉ symmDiff s {a, b} := by simp [ha_sd, has]
    simp [has, hn]
  · have hy : a ∈ symmDiff s {a, b} := ha_sd.mpr has
    simp [has, hy]

/-- For every `Q ∈ SO(n)`, there exists an even-parity sign subset `s` such that
`det (Q + diagSign s) ≠ 0`. -/
theorem exists_even_finset_det_add_diagSign_ne_zero {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.det = 1) :
    ∃ s : Finset (Fin n), Even s.card ∧ (Q + diagSign s).det ≠ 0 := by
  classical
  rcases lt_trichotomy n 1 with hn0 | hn1 | hn2
  · have hn : n = 0 := by omega
    subst hn
    refine ⟨∅, by simp, ?_⟩
    rw [Matrix.det_isEmpty]
    norm_num
  · subst hn1
    refine ⟨∅, by simp, ?_⟩
    rw [Matrix.det_fin_one]
    have hQ0 : Q 0 0 = 1 := by simpa [Matrix.det_fin_one] using hQ
    simp [hQ0]
  · let evenSubs : Finset (Finset (Fin n)) :=
      Finset.univ.powerset.filter fun s ↦ Even s.card
    have hne_empty : evenSubs.Nonempty := ⟨∅, by simp [evenSubs]⟩
    let d : Finset (Fin n) → Fin n → ℝ := fun s i ↦ if i ∈ s then (-1 : ℝ) else 1
    have hsum_eq : ∑ s ∈ evenSubs, (Q + diagSign s).det = (evenSubs.card : ℝ) * 2 := by
      have hdet : ∀ s : Finset (Fin n), (Q + diagSign s).det =
          ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
            ∑ t : Finset (Fin n),
              (∏ i ∈ t, (if σ i = i then d s i else 0)) *
              (∏ i ∈ Finset.univ \ t, Q (σ i) i) := by
        intro s
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        congr 1
        have hrow : ∀ i ∈ (Finset.univ : Finset (Fin n)),
            (Q + diagSign s) (σ i) i =
              (if σ i = i then d s i else 0) + Q (σ i) i := by
          intro i _
          simp only [Matrix.add_apply, diagSign_apply, d]
          by_cases hsi : σ i = i
          · simp [hsi]; ring
          · simp [hsi]
        rw [Finset.prod_congr rfl hrow, Finset.prod_add]
        refine Finset.sum_congr (by ext t; simp) fun t _ ↦ ?_
        rfl
      have hterm : ∀ t : Finset (Fin n), t ≠ ∅ → t ≠ Finset.univ →
          ∑ s ∈ evenSubs, (∏ i ∈ t, d s i) = 0 := by
        intro t htne htuniv
        obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr htne
        have hb_ex : ∃ b : Fin n, b ∉ t := by
          by_contra hall
          push Not at hall
          exact htuniv (Finset.eq_univ_iff_forall.mpr hall)
        obtain ⟨b, hb⟩ := hb_ex
        have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
        refine Finset.sum_involution (fun s _ ↦ symmDiff s {a, b}) ?_ ?_ ?_ ?_
        · intro s _
          have hs' := prod_diagSign_symmDiff_pair hab t s ha hb
          change (∏ i ∈ t, d s i) + ∏ i ∈ t, d (symmDiff s {a, b}) i = 0
          dsimp only [d]
          rw [hs', add_neg_cancel]
        · intro s _ _
          have hmem : a ∈ symmDiff s {a, b} ↔ a ∉ s := by simp [Finset.mem_symmDiff]
          intro heq
          rw [heq] at hmem
          tauto
        · intro s hs
          simp only [evenSubs, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
            true_and] at hs ⊢
          exact (even_card_symmDiff_pair hab s).mpr hs
        · intro s _
          ext y
          simp only [Finset.mem_symmDiff]
          tauto
      have hswap : (∑ s ∈ evenSubs, (Q + diagSign s).det) =
          ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
            ∑ t : Finset (Fin n),
              ((if ∀ i ∈ t, σ i = i then (1 : ℝ) else 0) *
                (∏ i ∈ Finset.univ \ t, Q (σ i) i)) *
                ∑ s ∈ evenSubs, ∏ i ∈ t, d s i := by
        simp_rw [hdet]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [← Finset.smul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hfac : ∀ s : Finset (Fin n),
            (∏ i ∈ t, (if σ i = i then d s i else 0)) *
              (∏ i ∈ Finset.univ \ t, Q (σ i) i) =
            ((if ∀ i ∈ t, σ i = i then (1 : ℝ) else 0) *
              (∏ i ∈ Finset.univ \ t, Q (σ i) i)) *
              ∏ i ∈ t, d s i := by
          intro s
          by_cases hfix : ∀ i ∈ t, σ i = i
          · have hp : (∏ i ∈ t, if σ i = i then d s i else 0) = ∏ i ∈ t, d s i :=
              Finset.prod_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hfix i hi) h
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hfix h, one_mul, hp, mul_comm]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfix, zero_mul]
            push Not at hfix
            obtain ⟨i₀, hi₀, hne⟩ := hfix
            have hp0 : (∏ i ∈ t, if σ i = i then d s i else 0) = 0 :=
              Finset.prod_eq_zero hi₀ (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
            rw [hp0, zero_mul, zero_mul]
        simp_rw [hfac, ← Finset.mul_sum]
      rw [hswap]
      have hred : ∀ σ : Equiv.Perm (Fin n),
          (∑ t : Finset (Fin n),
            ((if ∀ i ∈ t, σ i = i then (1 : ℝ) else 0) *
              (∏ i ∈ Finset.univ \ t, Q (σ i) i)) *
              ∑ s ∈ evenSubs, ∏ i ∈ t, d s i) =
          (evenSubs.card : ℝ) * ((∏ i : Fin n, Q (σ i) i) + if σ = 1 then 1 else 0) := by
        intro σ
        have hsum_t : (∑ t : Finset (Fin n),
            ((if ∀ i ∈ t, σ i = i then (1 : ℝ) else 0) *
              (∏ i ∈ Finset.univ \ t, Q (σ i) i)) *
              ∑ s ∈ evenSubs, ∏ i ∈ t, d s i) =
            (∑ t ∈ ({∅, Finset.univ} : Finset (Finset (Fin n))),
              ((if ∀ i ∈ t, σ i = i then (1 : ℝ) else 0) *
                (∏ i ∈ Finset.univ \ t, Q (σ i) i)) *
                ∑ s ∈ evenSubs, ∏ i ∈ t, d s i) := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
          rw [hterm t ht.1 ht.2, mul_zero]
        rw [hsum_t]
        have hne_eu : (∅ : Finset (Fin n)) ≠ Finset.univ := by
          intro h
          have : (⟨0, by omega⟩ : Fin n) ∈ (∅ : Finset (Fin n)) := by
            rw [h]; exact Finset.mem_univ _
          simp at this
        rw [Finset.sum_pair hne_eu]
        have h0_prod : ∑ s ∈ evenSubs, ∏ i ∈ (∅ : Finset (Fin n)), d s i = evenSubs.card := by
          simp
        have h0_ite : (if ∀ i ∈ (∅ : Finset (Fin n)), σ i = i then (1 : ℝ) else 0) = 1 := by
          simp
        have huniv : ∑ s ∈ evenSubs, ∏ i ∈ (Finset.univ : Finset (Fin n)), d s i =
            evenSubs.card := by
          calc ∑ s ∈ evenSubs, ∏ i : Fin n, d s i
              = ∑ s ∈ evenSubs, (diagSign s).det := by
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                rw [diagSign, Matrix.det_diagonal]
            _ = ∑ _s ∈ evenSubs, (1 : ℝ) := by
                refine Finset.sum_congr rfl fun s hs ↦ ?_
                simp only [evenSubs, Finset.mem_filter] at hs
                rw [det_diagSign, ite_eq_left_iff.mpr (fun h ↦ absurd hs.2 h)]
            _ = evenSubs.card := by simp
        have hσ1 : (∀ i ∈ (Finset.univ : Finset (Fin n)), σ i = i) ↔ σ = 1 := by
          rw [Equiv.Perm.ext_iff]; simp
        rw [h0_ite, one_mul, Finset.sdiff_empty, h0_prod, Finset.sdiff_self, Finset.prod_empty,
          mul_one, huniv]
        simp only [hσ1]
        by_cases h1 : σ = 1
        · simp [h1]; ring
        · simp [h1]; ring
      simp_rw [hred]
      have hsplit : (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
          ((evenSubs.card : ℝ) * ((∏ i : Fin n, Q (σ i) i) + if σ = 1 then 1 else 0))) =
          (evenSubs.card : ℝ) * ((∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
            ∏ i : Fin n, Q (σ i) i) + 1) := by
        have hsmul : ∀ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
            ((evenSubs.card : ℝ) * ((∏ i : Fin n, Q (σ i) i) + if σ = 1 then 1 else 0)) =
            (evenSubs.card : ℝ) * ((Equiv.Perm.sign σ • ∏ i : Fin n, Q (σ i) i) +
              (if σ = 1 then (1 : ℝ) else 0)) := by
          intro σ
          by_cases h1 : σ = 1
          · subst h1; simp
          · simp [h1, Units.smul_def]; ring
        simp_rw [hsmul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [hsplit, ← Matrix.det_apply, hQ]
      ring
    have hpos : (0 : ℝ) < ∑ s ∈ evenSubs, (Q + diagSign s).det := by
      rw [hsum_eq]
      have hc : (0 : ℝ) < evenSubs.card := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hne_empty)
      linarith
    by_contra hall
    push Not at hall
    have hzero : ∑ s ∈ evenSubs, (Q + diagSign s).det = 0 := Finset.sum_eq_zero fun s hs ↦ by
      simp only [evenSubs, Finset.mem_filter] at hs
      exact hall s hs.2
    linarith

private def pairSkew {n : ℕ} (a b : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = a ∧ j = b then 1 else if i = b ∧ j = a then -1 else 0

private lemma pairSkew_mem_skewAdjoint {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    pairSkew a b ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℝ) := by
  rw [Matrix.mem_skewAdjoint_matrix_iff]
  ext i j
  simp only [pairSkew, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
  by_cases hia : i = a <;> by_cases hib : i = b <;> by_cases hja : j = a <;>
    by_cases hjb : j = b
  all_goals
    (first
      | exact absurd (hia.symm.trans hib) hab
      | exact absurd (hja.symm.trans hjb) hab
      | (try rw [hia]) ; (try rw [hib]) ; (try rw [hja]) ; (try rw [hjb]) ;
        simp [hab, hab.symm, hia, hib, hja, hjb])

private lemma pairSkew_apply_of_notMem {n : ℕ} {a b i j : Fin n}
    (hi : i ≠ a ∧ i ≠ b) : pairSkew a b i j = 0 := by
  simp [pairSkew, hi.1, hi.2]

private def pairRot {n : ℕ} (a b : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = a ∧ j = b then -1
    else if i = b ∧ j = a then 1
    else if i = j ∧ i ≠ a ∧ i ≠ b then 1 else 0

private lemma pairRot_mul_one_add_pairSkew {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    pairRot a b * (1 + pairSkew a b) = 1 - pairSkew a b := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.add_apply, pairSkew, pairRot,
    Matrix.of_apply]
  by_cases hia : i = a
  · rw [hia, Finset.sum_eq_single b]
    · by_cases hja : j = a <;> by_cases hjb : j = b
      · exact absurd (hja.symm.trans hjb) hab
      · rw [hja]; simp [hab, hab.symm]
      · rw [hjb]; simp [hab, hab.symm]
      · have hja' : a ≠ j := Ne.symm hja
        have hjb' : b ≠ j := Ne.symm hjb
        simp [hja, hjb, hja', hjb', hab, hab.symm]
    · intro k _ hkb
      by_cases hka : k = a
      · rw [hka]; simp [hab]
      · simp [hka, hkb]
    · intro h; exact (h (Finset.mem_univ b)).elim
  · by_cases hib : i = b
    · rw [hib, Finset.sum_eq_single a]
      · by_cases hja : j = a <;> by_cases hjb : j = b
        · exact absurd (hja.symm.trans hjb) hab
        · rw [hja]; simp [hab, hab.symm]
        · rw [hjb]; simp [hab, hab.symm]
        · have hja' : a ≠ j := Ne.symm hja
          have hjb' : b ≠ j := Ne.symm hjb
          simp [hja, hjb, hja', hjb', hab, hab.symm]
      · intro k _ hka
        by_cases hkb : k = b
        · rw [hkb]; simp [hab.symm]
        · simp [hka, hkb]
      · intro h; exact (h (Finset.mem_univ a)).elim
    · rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · rw [hij]
          have hja : j ≠ a := hij ▸ hia
          have hjb : j ≠ b := hij ▸ hib
          simp [hja, hjb]
        · by_cases hja : j = a <;> by_cases hjb : j = b
          · exact absurd (hja.symm.trans hjb) hab
          · rw [hja]; simp [hia, hib]
          · rw [hjb]; simp [hia, hib]
          · simp [hia, hib, hij, hja, hjb]
      · intro k _ hki
        have hki' : i ≠ k := Ne.symm hki
        simp [hia, hib, hki']
      · intro h; exact (h (Finset.mem_univ i)).elim

private lemma pairRot_mul_pairRot {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    pairRot a b * pairRot a b = diagSign {a, b} := by
  ext i j
  rw [Matrix.mul_apply, diagSign_apply]
  by_cases hia : i = a
  · rw [hia, Finset.sum_eq_single b]
    · by_cases hja : j = a <;> by_cases hjb : j = b
      · exact absurd (hja.symm.trans hjb) hab
      · rw [hja]; simp [pairRot, hab, hab.symm]
      · rw [hjb]; simp [pairRot, hab, hab.symm]
      · have hja' : a ≠ j := Ne.symm hja
        simp [pairRot, hja, hja', hjb, hab.symm]
    · intro k _ hkb
      by_cases hka : k = a
      · rw [hka]; simp [pairRot, hab]
      · simp [pairRot, hka, hkb]
    · intro h; exact (h (Finset.mem_univ b)).elim
  · by_cases hib : i = b
    · rw [hib, Finset.sum_eq_single a]
      · by_cases hja : j = a <;> by_cases hjb : j = b
        · exact absurd (hja.symm.trans hjb) hab
        · rw [hja]; simp [pairRot, hab, hab.symm]
        · rw [hjb]; simp [pairRot, hab, hab.symm]
        · have hjb' : b ≠ j := Ne.symm hjb
          simp [pairRot, hja, hjb, hjb', hab, hab.symm]
      · intro k _ hka
        by_cases hkb : k = b
        · rw [hkb]; simp [pairRot, hab.symm]
        · simp [pairRot, hka, hkb]
      · intro h; exact (h (Finset.mem_univ a)).elim
    · rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · rw [hij]
          have hja : j ≠ a := hij ▸ hia
          have hjb : j ≠ b := hij ▸ hib
          simp [pairRot, hja, hjb]
        · simp [pairRot, hia, hib, hij]
      · intro k _ hki
        simp [pairRot, hia, hib, Ne.symm hki]
      · intro h; exact (h (Finset.mem_univ i)).elim

private lemma orthCayley_pairSkew_sq {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    Matrix.orthCayley (pairSkew a b) * Matrix.orthCayley (pairSkew a b) = diagSign {a, b} := by
  have hu : IsUnit (1 + pairSkew a b).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.isUnit_one_add_of_mem_skewAdjoint (pairSkew_mem_skewAdjoint hab))
  have hcay : Matrix.orthCayley (pairSkew a b) = pairRot a b := by
    rw [Matrix.orthCayley_def, ← pairRot_mul_one_add_pairSkew hab, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  rw [hcay, pairRot_mul_pairRot hab]

private lemma commute_orthCayley_skew_disjoint {n : ℕ} {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℝ))
    (hT : T ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℝ))
    (hST : S * T = 0) (hTS : T * S = 0) :
    Matrix.orthCayley (S + T) = Matrix.orthCayley S * Matrix.orthCayley T := by
  have huS : IsUnit (1 + S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_one_add_of_mem_skewAdjoint hS)
  have huT : IsUnit (1 + T).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_one_add_of_mem_skewAdjoint hT)
  have huST : IsUnit (1 + (S + T)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_one_add_of_mem_skewAdjoint (add_mem hS hT))
  have hcS : Matrix.orthCayley S * (1 + S) = 1 - S := by
    rw [Matrix.orthCayley_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huS, Matrix.mul_one]
  have hcT : Matrix.orthCayley T * (1 + T) = 1 - T := by
    rw [Matrix.orthCayley_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huT, Matrix.mul_one]
  have h1TS : (1 + T) * (1 + S) = 1 + (S + T) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hTS, add_zero]
    abel
  have hcomm : (1 - T) * (1 + S) = (1 + S) * (1 - T) := by
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hTS, hST, add_zero, sub_zero]
    abel
  have hSub : (1 - S) * (1 - T) = 1 - (S + T) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hST, sub_zero]
    abel
  have hmul : (Matrix.orthCayley S * Matrix.orthCayley T) * (1 + (S + T)) = 1 - (S + T) := by
    calc (Matrix.orthCayley S * Matrix.orthCayley T) * (1 + (S + T))
        = Matrix.orthCayley S * ((Matrix.orthCayley T * (1 + T)) * (1 + S)) := by
            rw [← h1TS]; simp only [Matrix.mul_assoc]
      _ = Matrix.orthCayley S * ((1 - T) * (1 + S)) := by rw [hcT]
      _ = (Matrix.orthCayley S * (1 + S)) * (1 - T) := by rw [hcomm, Matrix.mul_assoc]
      _ = (1 - S) * (1 - T) := by rw [hcS]
      _ = 1 - (S + T) := hSub
  rw [Matrix.orthCayley_def, ← hmul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huST,
    Matrix.mul_one]

private lemma exists_skewAdjoint_orthCayley_sq_eq_diagSign_aux {n : ℕ} :
    ∀ (k : ℕ) (s : Finset (Fin n)), s.card = 2 * k →
      ∃ S : Matrix (Fin n) (Fin n) ℝ, S ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℝ) ∧
        (∀ i j : Fin n, (i ∉ s ∨ j ∉ s) → S i j = 0) ∧
        Matrix.orthCayley S * Matrix.orthCayley S = diagSign s
  | 0, s, hs => by
    have h0 : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst h0
    refine ⟨0, zero_mem _, fun _ _ _ ↦ rfl, ?_⟩
    ext i j; simp [Matrix.orthCayley_zero, diagSign_apply, Matrix.one_apply]
  | k + 1, s, hs => by
    have hs_pos : 0 < s.card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hs_pos
    have her_pos : 0 < (s.erase a).card := by
      rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb_er⟩ := Finset.card_pos.mp her_pos
    have hba : b ≠ a := Finset.ne_of_mem_erase hb_er
    have hab : a ≠ b := hba.symm
    have hb : b ∈ s := Finset.mem_of_mem_erase hb_er
    let s' := (s.erase a).erase b
    have hs'_card : s'.card = 2 * k := by
      rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem ha]; omega
    obtain ⟨S', hS'_mem, hS'_supp, hS'_sq⟩ :=
      exists_skewAdjoint_orthCayley_sq_eq_diagSign_aux k s' hs'_card
    let P := pairSkew a b
    have hP_mem : P ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℝ) := pairSkew_mem_skewAdjoint hab
    have hnot_a : a ∉ s' := fun h ↦ Finset.notMem_erase a s (Finset.mem_of_mem_erase h)
    have hnot_b : b ∉ s' := Finset.notMem_erase b (s.erase a)
    have hS'P : S' * P = 0 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hma : m = a
      · rw [hma, hS'_supp i a (Or.inr hnot_a), zero_mul]
      · by_cases hmb : m = b
        · rw [hmb, hS'_supp i b (Or.inr hnot_b), zero_mul]
        · dsimp only [P]
          rw [pairSkew_apply_of_notMem ⟨hma, hmb⟩, mul_zero]
    have hPS' : P * S' = 0 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hma : m = a
      · rw [hma, hS'_supp a j (Or.inl hnot_a), mul_zero]
      · by_cases hmb : m = b
        · rw [hmb, hS'_supp b j (Or.inl hnot_b), mul_zero]
        · have hP0 : P i m = 0 := by
            simp only [P, pairSkew, Matrix.of_apply]
            split_ifs with h1 h2
            · exact False.elim (hmb h1.2)
            · exact False.elim (hma h2.2)
            · rfl
          rw [hP0, zero_mul]
    have hc1 : Matrix.orthCayley (S' + P) = Matrix.orthCayley S' * Matrix.orthCayley P :=
      commute_orthCayley_skew_disjoint hS'_mem hP_mem hS'P hPS'
    have hc2 : Matrix.orthCayley (P + S') = Matrix.orthCayley P * Matrix.orthCayley S' :=
      commute_orthCayley_skew_disjoint hP_mem hS'_mem hPS' hS'P
    have hcomm : Matrix.orthCayley P * Matrix.orthCayley S' =
        Matrix.orthCayley S' * Matrix.orthCayley P := by
      rw [← hc2, add_comm P S', hc1]
    refine ⟨S' + P, add_mem hS'_mem hP_mem, ?_, ?_⟩
    · intro i j hij
      have hsub : s' ⊆ s := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hS'0 : S' i j = 0 := by
        rcases hij with hi | hj
        · exact hS'_supp i j (Or.inl fun h ↦ hi (hsub h))
        · exact hS'_supp i j (Or.inr fun h ↦ hj (hsub h))
      have hP0 : P i j = 0 := by
        simp only [P, pairSkew, Matrix.of_apply]
        split_ifs with h1 h2
        · rcases hij with hi | hj
          · exact False.elim (hi (h1.1 ▸ ha))
          · exact False.elim (hj (h1.2 ▸ hb))
        · rcases hij with hi | hj
          · exact False.elim (hi (h2.1 ▸ hb))
          · exact False.elim (hj (h2.2 ▸ ha))
        · rfl
      simp [hS'0, hP0]
    · calc Matrix.orthCayley (S' + P) * Matrix.orthCayley (S' + P)
          = (Matrix.orthCayley S' * Matrix.orthCayley P) *
              (Matrix.orthCayley S' * Matrix.orthCayley P) := by rw [hc1]
        _ = Matrix.orthCayley S' * ((Matrix.orthCayley P * Matrix.orthCayley S') *
              Matrix.orthCayley P) := by simp only [Matrix.mul_assoc]
        _ = (Matrix.orthCayley S' * Matrix.orthCayley S') *
              (Matrix.orthCayley P * Matrix.orthCayley P) := by
            rw [hcomm]; simp only [Matrix.mul_assoc]
        _ = diagSign s' * diagSign {a, b} := by rw [hS'_sq, orthCayley_pairSkew_sq hab]
        _ = diagSign s := by
            ext i j
            rw [diagSign, diagSign, Matrix.diagonal_mul_diagonal, diagSign_apply]
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.diagonal_apply, ↓reduceIte]
              by_cases hia : i = a
              · subst hia
                simp [hnot_a, ha]
              · by_cases hib : i = b
                · subst hib
                  simp [hnot_b, hb]
                · have hm : i ∈ s' ↔ i ∈ s := by
                    simp [s', hia, hib]
                  simp [hm, hia, hib]
            · simp [hij]

/-- Every even-cardinality diagonal sign matrix `diagSign s` is `orthCayley S * orthCayley S` for
some skew-adjoint matrix `S`. -/
theorem exists_skewAdjoint_orthCayley_sq_eq_diagSign {n : ℕ} {s : Finset (Fin n)}
    (hs : Even s.card) :
    ∃ S : skewAdjoint (Matrix (Fin n) (Fin n) ℝ),
      Matrix.orthCayley S.1 * Matrix.orthCayley S.1 = diagSign s := by
  obtain ⟨k, hk⟩ := even_iff_exists_two_mul.mp hs
  obtain ⟨S, hS_mem, _, hS_sq⟩ := exists_skewAdjoint_orthCayley_sq_eq_diagSign_aux k s hk
  exact ⟨⟨S, hS_mem⟩, hS_sq⟩

/-- Three-factor orthogonal Cayley map `cayley3 : (so(n))³ → SO(n)`. -/
noncomputable def cayley3 {n : ℕ}
    (S₁ S₂ S₃ : skewAdjoint (Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.orthCayley S₁.1 * Matrix.orthCayley S₂.1 * Matrix.orthCayley S₃.1

theorem cayley3_mem_specialOrthogonalGroup {n : ℕ}
    (S₁ S₂ S₃ : skewAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    cayley3 S₁ S₂ S₃ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  refine mul_mem (mul_mem ?_ ?_) ?_
  · exact Matrix.orthCayley_mem_specialOrthogonalGroup S₁.2
  · exact Matrix.orthCayley_mem_specialOrthogonalGroup S₂.2
  · exact Matrix.orthCayley_mem_specialOrthogonalGroup S₃.2

theorem cayley3_surjective (n : ℕ) :
    ∀ Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ∃ S₁ S₂ S₃ : skewAdjoint (Matrix (Fin n) (Fin n) ℝ), cayley3 S₁ S₂ S₃ = Q := by
  intro Q hQ
  have hQdet : Q.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).2
  obtain ⟨s, hs, hdet⟩ := exists_even_finset_det_add_diagSign_ne_zero hQdet
  let Q₁ := diagSign s * Q
  have hQ₁ : Q₁ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
    mul_mem (diagSign_mem_specialOrthogonalGroup hs) hQ
  have hu : IsUnit (1 + Q₁) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have heq : 1 + Q₁ = diagSign s * (diagSign s + Q) := by
      rw [Matrix.mul_add, diagSign_mul_self]
    rw [heq, Matrix.det_mul, det_diagSign, ite_eq_left_iff.mpr fun h ↦ absurd hs h,
      one_mul, add_comm]
    exact isUnit_iff_ne_zero.mpr hdet
  let S₃ : skewAdjoint (Matrix (Fin n) (Fin n) ℝ) :=
    ⟨Matrix.orthCayleyInv Q₁,
      Matrix.orthCayleyInv_mem_skewAdjoint (Matrix.mem_specialOrthogonalGroup_iff.mp hQ₁).1 hu⟩
  obtain ⟨S₀, hS₀⟩ := exists_skewAdjoint_orthCayley_sq_eq_diagSign hs
  refine ⟨S₀, S₀, S₃, ?_⟩
  rw [cayley3, hS₀, Matrix.orthCayley_orthCayleyInv hu, ← Matrix.mul_assoc,
    diagSign_mul_self, Matrix.one_mul]

theorem orthCayley_eq_inv_det_smul {n : ℕ}
    (S : skewAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    Matrix.orthCayley S.1 =
      ((1 + S.1).det)⁻¹ • ((1 - S.1) * (1 + S.1).adjugate) := by
  rw [Matrix.orthCayley_def, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul]

theorem cayley3_eq_inv_det_smul {n : ℕ}
    (S₁ S₂ S₃ : skewAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    cayley3 S₁ S₂ S₃ =
      ((1 + S₁.1).det * (1 + S₂.1).det * (1 + S₃.1).det)⁻¹ •
        (((1 - S₁.1) * (1 + S₁.1).adjugate) *
          ((1 - S₂.1) * (1 + S₂.1).adjugate) *
          ((1 - S₃.1) * (1 + S₃.1).adjugate)) := by
  simp only [cayley3, orthCayley_eq_inv_det_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_inv_rev]

theorem continuous_orthCayley {n : ℕ} :
    Continuous fun S : skewAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦ Matrix.orthCayley S.1 := by
  have hcoe : Continuous fun S : skewAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦
      (S.1 : Matrix (Fin n) (Fin n) ℝ) := continuous_subtype_val
  have h1sub : Continuous fun S : skewAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦ 1 - S.1 :=
    continuous_const.sub hcoe
  have h1add : Continuous fun S : skewAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦ 1 + S.1 :=
    continuous_const.add hcoe
  have hinv_det : Continuous fun S : skewAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦
      ((1 + S.1).det)⁻¹ :=
    h1add.matrix_det.inv₀ fun S ↦ Matrix.det_one_add_ne_zero_of_mem_skewAdjoint S.2
  have hnum : Continuous fun S : skewAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦
      (1 - S.1) * (1 + S.1).adjugate :=
    h1sub.mul h1add.matrix_adjugate
  have hfn : (fun S : skewAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦ Matrix.orthCayley S.1) =
      fun S ↦ ((1 + S.1).det)⁻¹ • ((1 - S.1) * (1 + S.1).adjugate) :=
    funext orthCayley_eq_inv_det_smul
  rw [hfn]
  exact hinv_det.smul hnum

theorem continuous_cayley3 {n : ℕ} :
    Continuous fun x : skewAdjoint (Matrix (Fin n) (Fin n) ℝ) ×
        skewAdjoint (Matrix (Fin n) (Fin n) ℝ) ×
        skewAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦
      cayley3 x.1 x.2.1 x.2.2 :=
  ((continuous_orthCayley.comp continuous_fst).mul
    (continuous_orthCayley.comp (continuous_fst.comp continuous_snd))).mul
    (continuous_orthCayley.comp (continuous_snd.comp continuous_snd))

end CayleySurjectivity

end Papers.arxiv_2102_09661
