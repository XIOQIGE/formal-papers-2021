module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lizhong Chu, Dancheng Lu, "The
   $a_0$-invariants of powers of a two-dimensional squarefree monomial ideal", arXiv:2112.04844,
   https://arxiv.org/abs/2112.04844, DOI: https://doi.org/10.1142/s0219498824500518. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04844.ConcreteGraphs
public import Papers.arxiv_2112_04844.OneDimPowerIdeal

import Mathlib.Tactic.FinCases

/-!
# Vanishing Critical Exponents for `\mathbb{G}_1` and `\mathbb{E}_k`

Formalizes Examples 3.3 (`\label{G_1}`) and 3.4 (`\label{G_2}`) of Chu–Lu (`arXiv:2112.04844`),
showing that powers of the one-dimensional Stanley–Reisner ideals of `\mathbb{G}_1` and
`\mathbb{E}_k` admit no `0`-th critical exponents, together with isomorphism-transport corollaries.

## Main declarations

* `Papers.«arxiv-2112.04844».minimalMonomialExponents_graphG1`,
  `Papers.«arxiv-2112.04844».monomialOrder_graphG1_eq`,
  `Papers.«arxiv-2112.04844».not_isZeroCriticalExponent_graphG1_pow`,
  `Papers.«arxiv-2112.04844».not_isZeroCriticalExponent_of_iso_graphG1`: minimal generators,
  exact piecewise `monomialOrder` formula, and absence of `0`-th critical exponents for
  `\mathbb{G}_1`.
* `Papers.«arxiv-2112.04844».minimalMonomialExponents_graphEk`,
  `Papers.«arxiv-2112.04844».monomialOrder_graphEk_add_single_eq`,
  `Papers.«arxiv-2112.04844».not_isZeroCriticalExponent_graphEk_pow`,
  `Papers.«arxiv-2112.04844».not_isZeroCriticalExponent_of_iso_graphEk`: minimal generators,
  order stability, and absence of `0`-th critical exponents for `\mathbb{E}_k`.

## Source correspondence

`main.tex` (`arXiv:2112.04844`, lines 664–681):
* Example 3.3 (`\label{G_1}`): `minimalMonomialExponents_graphG1`, `monomialOrder_graphG1_eq`,
  `not_isZeroCriticalExponent_graphG1_pow`, `not_isZeroCriticalExponent_of_iso_graphG1`.
* Example 3.4 (`\label{G_2}`): `minimalMonomialExponents_graphEk`,
  `monomialOrder_graphEk_add_single_eq`, `not_isZeroCriticalExponent_graphEk_pow`,
  `not_isZeroCriticalExponent_of_iso_graphEk`.
-/

@[expose] public section

namespace Papers.arxiv_2112_04844

open MvPolynomial SimpleGraph

section ExampleG1

/-- The minimal monomial generators of `graphG1.oneDimComplex.stanleyReisnerIdeal K` are
`x_0 x_1 x_2`, `x_0 x_3`, and `x_1 x_3`. -/
theorem minimalMonomialExponents_graphG1 {K : Type*} [CommSemiring K] [Nontrivial K] :
    minimalMonomialExponents (graphG1.oneDimComplex.stanleyReisnerIdeal K) =
      {Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1 + Finsupp.single 2 1,
       Finsupp.single (0 : Fin 4) 1 + Finsupp.single 3 1,
       Finsupp.single (1 : Fin 4) 1 + Finsupp.single 3 1} := by
  ext m
  rw [mem_minimalMonomialExponents_oneDim_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨u, v, huv, hnadj, rfl⟩ | ⟨u, v, w, huv, hvw, huw, rfl⟩)
    · have hpair : (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by
        revert u v huv hnadj; decide
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl (add_comm _ _))
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inr (add_comm _ _))
    · have htri : (u = 0 ∧ v = 1 ∧ w = 2) ∨ (u = 0 ∧ v = 2 ∧ w = 1) ∨
          (u = 1 ∧ v = 0 ∧ w = 2) ∨ (u = 1 ∧ v = 2 ∧ w = 0) ∨
          (u = 2 ∧ v = 0 ∧ w = 1) ∨ (u = 2 ∧ v = 1 ∧ w = 0) := by
        revert u v w huv hvw huw; decide
      rcases htri with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact Or.inl (by ac_rfl)
  · rintro (rfl | rfl | rfl)
    · exact Or.inr ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩
    · exact Or.inl ⟨0, 3, by decide, by decide, rfl⟩
    · exact Or.inl ⟨1, 3, by decide, by decide, rfl⟩

private lemma monomial_mem_graphG1_pow_iff {K : Type*} [CommSemiring K] [Nontrivial K]
    {a : Fin 4 →₀ ℕ} {n : ℕ} :
    monomial a (1 : K) ∈ (graphG1.oneDimComplex.stanleyReisnerIdeal K) ^ n ↔
      ∃ p q r : ℕ, p + q + r = n ∧ p + q ≤ a 0 ∧ p + r ≤ a 1 ∧ p ≤ a 2 ∧ q + r ≤ a 3 := by
  rw [monomial_mem_pow_iff_exists_list_minimal (isMonomialIdeal_oneDim graphG1)]
  constructor
  · rintro ⟨l, hlen, hmin, hle⟩
    have hcount : ∀ xs : List (Fin 4 →₀ ℕ),
        (∀ m ∈ xs, m ∈ minimalMonomialExponents (graphG1.oneDimComplex.stanleyReisnerIdeal K)) →
        ∃ p q r : ℕ, p + q + r = xs.length ∧ xs.sum 0 = p + q ∧ xs.sum 1 = p + r ∧
          xs.sum 2 = p ∧ xs.sum 3 = q + r := by
      intro xs; induction xs with
      | nil => intro _; exact ⟨0, 0, 0, rfl, rfl, rfl, rfl, rfl⟩
      | cons x xs ih =>
        intro hxs
        obtain ⟨p, q, r, h1, h2, h3, h4, h5⟩ := ih fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy)
        have hx := hxs x List.mem_cons_self
        rw [minimalMonomialExponents_graphG1] at hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · refine ⟨p + 1, q, r, by simp [← h1]; omega, ?_, ?_, ?_, ?_⟩
          all_goals
            rw [List.sum_cons, Finsupp.add_apply]
            simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false,
              h2, h3, h4, h5]
            omega
        · refine ⟨p, q + 1, r, by simp [← h1]; omega, ?_, ?_, ?_, ?_⟩
          all_goals
            rw [List.sum_cons, Finsupp.add_apply]
            simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false,
              h2, h3, h4, h5]
            omega
        · refine ⟨p, q, r + 1, by simp [← h1]; omega, ?_, ?_, ?_, ?_⟩
          all_goals
            rw [List.sum_cons, Finsupp.add_apply]
            simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false,
              h2, h3, h4, h5]
            omega
    obtain ⟨p, q, r, h1, h2, h3, h4, h5⟩ := hcount l hmin
    exact ⟨p, q, r, h1.trans hlen, h2 ▸ hle 0, h3 ▸ hle 1, h4 ▸ hle 2, h5 ▸ hle 3⟩
  · rintro ⟨p, q, r, rfl, h0, h1, h2, h3⟩
    let g1 : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
    let g2 : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 3 1
    let g3 : Fin 4 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 3 1
    refine ⟨List.replicate p g1 ++ List.replicate q g2 ++ List.replicate r g3,
      by simp [add_assoc], fun m hm ↦ ?_, fun z ↦ ?_⟩
    · rw [minimalMonomialExponents_graphG1]
      simp only [List.mem_append, List.mem_replicate] at hm
      rcases hm with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> simp [g1, g2, g3]
    · simp only [List.sum_append, Finsupp.add_apply, list_sum_replicate_apply]
      fin_cases z <;> simp [g1, g2, g3] <;> omega

/-- Exact piecewise formula for `monomialOrder` on `graphG1` when `a 0 ≤ a 1` (Example 3.3). -/
theorem monomialOrder_graphG1_eq {K : Type*} [CommSemiring K] [Nontrivial K]
    {a : Fin 4 →₀ ℕ} (h01 : a 0 ≤ a 1) :
    monomialOrder (graphG1.oneDimComplex.stanleyReisnerIdeal K) a =
      if a 0 + a 1 ≤ a 3 then a 0 + a 1
      else if a 3 ≤ a 1 - a 0 then a 3 + min (a 0) (a 2)
      else if (a 3 - (a 1 - a 0)) % 2 = 0 then
        a 3 + min (a 0 - (a 3 - (a 1 - a 0)) / 2) (a 2)
      else
        a 3 + min (a 0 - (a 3 - (a 1 - a 0)) / 2 - 1) (a 2) := by
  have hI_le := oneDim_stanleyReisnerIdeal_le_idealOfVars (R := K) graphG1
  set M := if a 0 + a 1 ≤ a 3 then a 0 + a 1
    else if a 3 ≤ a 1 - a 0 then a 3 + min (a 0) (a 2)
    else if (a 3 - (a 1 - a 0)) % 2 = 0 then
      a 3 + min (a 0 - (a 3 - (a 1 - a 0)) / 2) (a 2)
    else
      a 3 + min (a 0 - (a 3 - (a 1 - a 0)) / 2 - 1) (a 2)
  refine le_antisymm ?_ ?_
  · have hmem := (monomial_mem_pow_iff_le_monomialOrder hI_le).mpr
      (le_refl (monomialOrder (graphG1.oneDimComplex.stanleyReisnerIdeal K) a))
    obtain ⟨p, q, r, hpqr, h0, h1, h2, h3⟩ := monomial_mem_graphG1_pow_iff.mp hmem
    dsimp only [M]; split_ifs <;> omega
  · rw [← monomial_mem_pow_iff_le_monomialOrder hI_le, monomial_mem_graphG1_pow_iff]
    dsimp only [M]
    split_ifs with hc1 hc2 hc3
    · exact ⟨0, a 0, a 1, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨min (a 0) (a 2), 0, a 3, by omega, by omega, by omega, by omega, by omega⟩
    · set k := (a 3 - (a 1 - a 0)) / 2
      exact ⟨min (a 0 - k) (a 2), k, a 3 - k, by omega, by omega, by omega, by omega, by omega⟩
    · set k := (a 3 - (a 1 - a 0)) / 2
      exact ⟨min (a 0 - k - 1) (a 2), k + 1, a 3 - (k + 1),
        by omega, by omega, by omega, by omega, by omega⟩

private def graphG1Swap01 : graphG1 ≃g graphG1 where
  toFun | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3
  invFun | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' {a b} := by fin_cases a <;> fin_cases b <;> decide

private lemma not_isZeroCriticalExponent_graphG1_pow_of_le {K : Type*} [CommRing K] [IsReduced K]
    [Nontrivial K] {n : ℕ} {a : Fin 4 →₀ ℕ} (h01 : a 0 ≤ a 1) :
    ¬ IsZeroCriticalExponent ((graphG1.oneDimComplex.stanleyReisnerIdeal K) ^ n) a := by
  intro ha
  have hI_mon := isMonomialIdeal_oneDim (R := K) graphG1
  have hI_le := oneDim_stanleyReisnerIdeal_le_idealOfVars (R := K) graphG1
  have hlt := monomialOrder_lt_of_isZeroCriticalExponent hI_mon hI_le ha
  obtain ⟨_, hall⟩ := (isZeroCriticalExponent_iff (hI_mon.pow n)).mp ha
  have hcontra : ∀ v : Fin 4,
      (∀ t : ℕ, monomialOrder (graphG1.oneDimComplex.stanleyReisnerIdeal K)
          (a + Finsupp.single v t) =
        monomialOrder (graphG1.oneDimComplex.stanleyReisnerIdeal K) a) → False := fun v hv ↦ by
    obtain ⟨t, ht⟩ := hall v
    have hle := (monomial_mem_pow_iff_le_monomialOrder hI_le).mp ht
    rw [hv t] at hle; omega
  by_cases hc1 : a 0 + a 1 ≤ a 3
  · have hval : monomialOrder (graphG1.oneDimComplex.stanleyReisnerIdeal K) a = a 0 + a 1 := by
      rw [monomialOrder_graphG1_eq h01, ite_eq_left_iff.mpr fun h ↦ (h hc1).elim]
    refine hcontra 3 fun t ↦ ?_
    rw [hval, monomialOrder_graphG1_eq (by simp [h01])]
    simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
  · by_cases hc2 : a 3 ≤ a 1 - a 0
    · have hval : monomialOrder (graphG1.oneDimComplex.stanleyReisnerIdeal K) a =
          a 3 + min (a 0) (a 2) := by
        rw [monomialOrder_graphG1_eq h01, ite_eq_right_iff.mpr fun h ↦ (hc1 h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hc2).elim]
      refine hcontra 1 fun t ↦ ?_
      rw [hval, monomialOrder_graphG1_eq (by simp; omega)]
      simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
    · by_cases hc3 : (a 3 - (a 1 - a 0)) % 2 = 0
      · set k := (a 3 - (a 1 - a 0)) / 2
        have hval : monomialOrder (graphG1.oneDimComplex.stanleyReisnerIdeal K) a =
            a 3 + min (a 0 - k) (a 2) := by
          rw [monomialOrder_graphG1_eq h01, ite_eq_right_iff.mpr fun h ↦ (hc1 h).elim,
            ite_eq_right_iff.mpr fun h ↦ (hc2 h).elim, ite_eq_left_iff.mpr fun h ↦ (h hc3).elim]
        by_cases hcmp : a 0 - k ≤ a 2
        · refine hcontra 2 fun t ↦ ?_
          rw [hval, monomialOrder_graphG1_eq (by simp [h01])]
          simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
        · refine hcontra 1 fun t ↦ ?_
          rw [hval, monomialOrder_graphG1_eq (by simp; omega)]
          simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
      · set k := (a 3 - (a 1 - a 0)) / 2
        have hval : monomialOrder (graphG1.oneDimComplex.stanleyReisnerIdeal K) a =
            a 3 + min (a 0 - k - 1) (a 2) := by
          rw [monomialOrder_graphG1_eq h01, ite_eq_right_iff.mpr fun h ↦ (hc1 h).elim,
            ite_eq_right_iff.mpr fun h ↦ (hc2 h).elim, ite_eq_right_iff.mpr fun h ↦ (hc3 h).elim]
        by_cases hcmp : a 0 - k - 1 ≤ a 2
        · refine hcontra 2 fun t ↦ ?_
          rw [hval, monomialOrder_graphG1_eq (by simp [h01])]
          simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
        · refine hcontra 1 fun t ↦ ?_
          rw [hval, monomialOrder_graphG1_eq (by simp; omega)]
          simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega

/-- **Example 3.3**: `(graphG1.oneDimComplex.stanleyReisnerIdeal K) ^ n` has no `0`-th critical
exponents for any `n`. -/
theorem not_isZeroCriticalExponent_graphG1_pow {K : Type*} [CommRing K] [IsReduced K]
    [Nontrivial K] (n : ℕ) (a : Fin 4 →₀ ℕ) :
    ¬ IsZeroCriticalExponent ((graphG1.oneDimComplex.stanleyReisnerIdeal K) ^ n) a := by
  by_cases h01 : a 0 ≤ a 1
  · exact not_isZeroCriticalExponent_graphG1_pow_of_le h01
  · intro ha
    have ha' := isZeroCriticalExponent_oneDimComplex_pow_of_iso graphG1Swap01 ha
    have h01' : (a.mapDomain graphG1Swap01) 0 ≤ (a.mapDomain graphG1Swap01) 1 := by
      have h0 : (a.mapDomain graphG1Swap01) 0 = a 1 := by
        simpa [graphG1Swap01] using
          Finsupp.mapDomain_apply_of_injective graphG1Swap01.injective a (1 : Fin 4)
      have h1 : (a.mapDomain graphG1Swap01) 1 = a 0 := by
        simpa [graphG1Swap01] using
          Finsupp.mapDomain_apply_of_injective graphG1Swap01.injective a (0 : Fin 4)
      omega
    exact not_isZeroCriticalExponent_graphG1_pow_of_le h01' ha'

/-- No graph isomorphic to `graphG1` admits a `0`-th critical exponent for any power of its
one-dimensional Stanley–Reisner ideal. -/
theorem not_isZeroCriticalExponent_of_iso_graphG1 {V K : Type*} [CommRing K] [IsReduced K]
    [Nontrivial K] {Δ : SimpleGraph V} (e : Δ ≃g graphG1) (n : ℕ) (a : V →₀ ℕ) :
    ¬ IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) a := fun ha ↦
  not_isZeroCriticalExponent_graphG1_pow n (a.mapDomain e)
    (isZeroCriticalExponent_oneDimComplex_pow_of_iso e ha)

end ExampleG1

section ExampleEk

/-- The minimal monomial generators of `(graphEk k).oneDimComplex.stanleyReisnerIdeal K` are
`x_k x_{k+1} x_i` (`i < k`) and `x_i x_j` (`i < j < k`). -/
theorem minimalMonomialExponents_graphEk {K : Type*} [CommSemiring K] [Nontrivial K] (k : ℕ) :
    minimalMonomialExponents ((graphEk k).oneDimComplex.stanleyReisnerIdeal K) =
      {m | (∃ i : Fin (k + 2), i.val < k ∧
          m = Finsupp.single ⟨k, by omega⟩ 1 + Finsupp.single ⟨k + 1, by omega⟩ 1 +
            Finsupp.single i 1) ∨
        (∃ i j : Fin (k + 2), i.val < j.val ∧ j.val < k ∧
          m = Finsupp.single i 1 + Finsupp.single j 1)} := by
  ext m
  rw [mem_minimalMonomialExponents_oneDim_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨u, v, huv, hnadj, rfl⟩ | ⟨u, v, w, huv, hvw, huw, rfl⟩)
    · simp only [graphEk_adj, not_and, not_or, not_le] at hnadj
      obtain ⟨huk, hvk⟩ := hnadj huv
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hlt
      · exact Or.inr ⟨u, v, hlt, hvk, rfl⟩
      · exact Or.inr ⟨v, u, hlt, huk, add_comm _ _⟩
    · simp only [graphEk_adj] at huv hvw huw
      have htri : ∀ x y z : Fin (k + 2), x ≠ y → y ≠ z → x ≠ z →
          (k ≤ x.val ∨ k ≤ y.val) → (k ≤ y.val ∨ k ≤ z.val) → (k ≤ x.val ∨ k ≤ z.val) →
          ∃ i : Fin (k + 2), i.val < k ∧
            Finsupp.single x 1 + Finsupp.single y 1 + Finsupp.single z 1 =
              Finsupp.single ⟨k, by omega⟩ 1 + Finsupp.single ⟨k + 1, by omega⟩ 1 +
                Finsupp.single i 1 := by
        intro x y z hxy hyz hxz h1 h2 h3
        have hval : (x.val < k ∧ (y.val = k ∧ z.val = k + 1 ∨ y.val = k + 1 ∧ z.val = k)) ∨
            (y.val < k ∧ (x.val = k ∧ z.val = k + 1 ∨ x.val = k + 1 ∧ z.val = k)) ∨
            (z.val < k ∧ (x.val = k ∧ y.val = k + 1 ∨ x.val = k + 1 ∧ y.val = k)) := by
          have := Fin.val_ne_of_ne hxy; have := Fin.val_ne_of_ne hyz; have := Fin.val_ne_of_ne hxz
          omega
        rcases hval with ⟨hx, ⟨hy, hz⟩ | ⟨hy, hz⟩⟩ | ⟨hy, ⟨hx, hz⟩ | ⟨hx, hz⟩⟩ |
            ⟨hz, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
        · exact ⟨x, hx, by rw [show y = ⟨k, by omega⟩ from Fin.ext hy,
            show z = ⟨k + 1, by omega⟩ from Fin.ext hz]; ac_rfl⟩
        · exact ⟨x, hx, by rw [show y = ⟨k + 1, by omega⟩ from Fin.ext hy,
            show z = ⟨k, by omega⟩ from Fin.ext hz]; ac_rfl⟩
        · exact ⟨y, hy, by rw [show x = ⟨k, by omega⟩ from Fin.ext hx,
            show z = ⟨k + 1, by omega⟩ from Fin.ext hz]; ac_rfl⟩
        · exact ⟨y, hy, by rw [show x = ⟨k + 1, by omega⟩ from Fin.ext hx,
            show z = ⟨k, by omega⟩ from Fin.ext hz]; ac_rfl⟩
        · exact ⟨z, hz, by rw [show x = ⟨k, by omega⟩ from Fin.ext hx,
            show y = ⟨k + 1, by omega⟩ from Fin.ext hy]⟩
        · exact ⟨z, hz, by rw [show x = ⟨k + 1, by omega⟩ from Fin.ext hx,
            show y = ⟨k, by omega⟩ from Fin.ext hy]; ac_rfl⟩
      exact Or.inl (htri u v w huv.1 hvw.1 huw.1 huv.2 hvw.2 huw.2)
  · rintro (⟨i, hik, rfl⟩ | ⟨i, j, hij, hjk, rfl⟩)
    · refine Or.inr ⟨⟨k, by omega⟩, ⟨k + 1, by omega⟩, i, ?_, ?_, ?_, rfl⟩ <;>
        (simp only [graphEk_adj, ne_eq, Fin.ext_iff]; omega)
    · refine Or.inl ⟨i, j, fun h ↦ by omega, ?_, rfl⟩
      simp only [graphEk_adj, not_and, not_or, not_le]; intro _; omega

/-- **Example 3.4**: In `(graphEk k).oneDimComplex.stanleyReisnerIdeal K`, increasing the larger
of the exponents at vertices `k` and `k + 1` leaves `monomialOrder` unchanged. -/
theorem monomialOrder_graphEk_add_single_eq {K : Type*} [CommSemiring K] [Nontrivial K] (k : ℕ)
    (a : Fin (k + 2) →₀ ℕ) :
    (∀ t : ℕ, monomialOrder ((graphEk k).oneDimComplex.stanleyReisnerIdeal K)
        (a + Finsupp.single ⟨k, by omega⟩ t) =
      monomialOrder ((graphEk k).oneDimComplex.stanleyReisnerIdeal K) a) ∨
    (∀ t : ℕ, monomialOrder ((graphEk k).oneDimComplex.stanleyReisnerIdeal K)
        (a + Finsupp.single ⟨k + 1, by omega⟩ t) =
      monomialOrder ((graphEk k).oneDimComplex.stanleyReisnerIdeal K) a) := by
  let u₀ : Fin (k + 2) := ⟨k, by omega⟩
  let u₁ : Fin (k + 2) := ⟨k + 1, by omega⟩
  have hu01 : u₀ ≠ u₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [u₀, u₁] at this; omega
  have hgen_eq : ∀ m ∈ minimalMonomialExponents
      ((graphEk k).oneDimComplex.stanleyReisnerIdeal K), m u₀ = m u₁ := fun m hm ↦ by
    rw [minimalMonomialExponents_graphEk] at hm
    rcases hm with ⟨i, hik, rfl⟩ | ⟨i, j, hij, hjk, rfl⟩
    · simp only [Finsupp.add_apply, Finsupp.single_apply, u₀, u₁, Fin.ext_iff]; split_ifs <;> omega
    · simp only [Finsupp.add_apply, Finsupp.single_apply, u₀, u₁, Fin.ext_iff]; split_ifs <;> omega
  have hlist_eq : ∀ l : List (Fin (k + 2) →₀ ℕ),
      (∀ m ∈ l, m ∈ minimalMonomialExponents
        ((graphEk k).oneDimComplex.stanleyReisnerIdeal K)) →
      l.sum u₀ = l.sum u₁ := fun l hl ↦ by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.sum_cons, Finsupp.add_apply, Finsupp.add_apply,
        hgen_eq x (hl x List.mem_cons_self), ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)]
  have hI_mon := isMonomialIdeal_oneDim (R := K) (graphEk k)
  have hI_le := oneDim_stanleyReisnerIdeal_le_idealOfVars (R := K) (graphEk k)
  have hstep : ∀ {p q : Fin (k + 2)}, p ≠ q → a q ≤ a p →
      (∀ l : List (Fin (k + 2) →₀ ℕ),
        (∀ m ∈ l, m ∈ minimalMonomialExponents
          ((graphEk k).oneDimComplex.stanleyReisnerIdeal K)) → l.sum p = l.sum q) →
      ∀ t : ℕ, monomialOrder ((graphEk k).oneDimComplex.stanleyReisnerIdeal K)
          (a + Finsupp.single p t) =
        monomialOrder ((graphEk k).oneDimComplex.stanleyReisnerIdeal K) a := by
    intro p q hpq hqp hbal t
    refine le_antisymm ?_ ?_
    · rw [← monomial_mem_pow_iff_le_monomialOrder hI_le]
      have hmem := (monomial_mem_pow_iff_le_monomialOrder hI_le).mpr
        (le_refl (monomialOrder ((graphEk k).oneDimComplex.stanleyReisnerIdeal K)
          (a + Finsupp.single p t)))
      obtain ⟨l, hlen, hmin, hle⟩ := (monomial_mem_pow_iff_exists_list_minimal hI_mon).mp hmem
      refine (monomial_mem_pow_iff_exists_list_minimal hI_mon).mpr ⟨l, hlen, hmin, fun z ↦ ?_⟩
      by_cases hzp : z = p
      · subst hzp
        have hq := hle q
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hpq.symm, add_zero] at hq
        rw [hbal l hmin]; exact hq.trans hqp
      · have hz := hle z
        rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hzp, add_zero] at hz
    · exact (Nat.le_add_right _ _).trans (monomialOrder_add_ge hI_le a (Finsupp.single p t))
  rcases le_total (a u₁) (a u₀) with hle | hle
  · exact Or.inl (hstep hu01 hle hlist_eq)
  · exact Or.inr (hstep hu01.symm hle fun l hl ↦ (hlist_eq l hl).symm)

/-- **Example 3.4**: `((graphEk k).oneDimComplex.stanleyReisnerIdeal K) ^ n` has no `0`-th critical
exponents for any `k` and `n`. -/
theorem not_isZeroCriticalExponent_graphEk_pow {K : Type*} [CommRing K] [IsReduced K]
    [Nontrivial K] (k n : ℕ) (a : Fin (k + 2) →₀ ℕ) :
    ¬ IsZeroCriticalExponent (((graphEk k).oneDimComplex.stanleyReisnerIdeal K) ^ n) a := by
  intro ha
  have hI_mon := isMonomialIdeal_oneDim (R := K) (graphEk k)
  have hI_le := oneDim_stanleyReisnerIdeal_le_idealOfVars (R := K) (graphEk k)
  have hlt := monomialOrder_lt_of_isZeroCriticalExponent hI_mon hI_le ha
  obtain ⟨_, hall⟩ := (isZeroCriticalExponent_iff (hI_mon.pow n)).mp ha
  rcases monomialOrder_graphEk_add_single_eq (K := K) k a with h | h
  · obtain ⟨t, ht⟩ := hall ⟨k, by omega⟩
    have hle := (monomial_mem_pow_iff_le_monomialOrder hI_le).mp ht
    rw [h t] at hle; omega
  · obtain ⟨t, ht⟩ := hall ⟨k + 1, by omega⟩
    have hle := (monomial_mem_pow_iff_le_monomialOrder hI_le).mp ht
    rw [h t] at hle; omega

/-- No graph isomorphic to `graphEk k` admits a `0`-th critical exponent for any power of its
one-dimensional Stanley–Reisner ideal. -/
theorem not_isZeroCriticalExponent_of_iso_graphEk {V K : Type*} [CommRing K] [IsReduced K]
    [Nontrivial K] {Δ : SimpleGraph V} {k : ℕ} (e : Δ ≃g graphEk k) (n : ℕ) (a : V →₀ ℕ) :
    ¬ IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) a := fun ha ↦
  not_isZeroCriticalExponent_graphEk_pow k n (a.mapDomain e)
    (isZeroCriticalExponent_oneDimComplex_pow_of_iso e ha)

end ExampleEk

end Papers.arxiv_2112_04844
