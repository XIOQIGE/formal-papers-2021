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

public import Papers.arxiv_2112_04844.Section2Bounds

import Mathlib.Tactic.FinCases

/-!
# Section 2 Critical-Exponent Dichotomies and Theorem 2.12 Bridge

Formalizes the remaining results of Section 2 of Chu–Lu (`arXiv:2112.04844`,
`main.tex` lines 420–627) under standard Lean axioms:
Example 2.4 (`\label{disconnected}`), Example 2.6, Proposition 2.7, and the critical-exponent
bridge for Theorem 2.12.

## Main declarations

* `Papers.«arxiv-2112.04844».not_isZeroCriticalExponent_sum_top_of_le_two`,
  `Papers.«arxiv-2112.04844».not_isZeroCriticalExponent_sum_top_one_or_two`,
  `Papers.«arxiv-2112.04844».exists_isZeroCriticalExponent_sum_top_two_mul`,
  `Papers.«arxiv-2112.04844».disconnected_indepNum_eq_two_critical_dichotomy`: Example 2.4.
* `Papers.«arxiv-2112.04844».exists_isZeroCriticalExponent_C5_pow`,
  `Papers.«arxiv-2112.04844».not_isZeroCriticalExponent_C5_sq`,
  `Papers.«arxiv-2112.04844».exists_isZeroCriticalExponent_pawTail_pow`,
  `Papers.«arxiv-2112.04844».not_isZeroCriticalExponent_pawTail_sq`,
  `Papers.«arxiv-2112.04844».not_isZeroCriticalExponent_C4_or_P3_pow`,
  `Papers.«arxiv-2112.04844».not_hasNonAdjacentOddCycles_of_card_le_five`,
  `Papers.«arxiv-2112.04844».card_four_or_five_connected_indepNum_eq_two_critical_dichotomy`:
  Example 2.6.
* `Papers.«arxiv-2112.04844».exists_isZeroCriticalExponent_of_six_le_card`,
  `Papers.«arxiv-2112.04844».exists_isZeroCriticalExponent_sq_iff_hasDominatingTriangle`:
  Proposition 2.7.
* `Papers.«arxiv-2112.04844».indepNum_compl_le_two_of_four_le_egirth`,
  `Papers.«arxiv-2112.04844».sum_le_two_mul_of_isZeroCriticalExponent_oneDim_pow`,
  `Papers.«arxiv-2112.04844».theorem212_sq_critical_iff`,
  `Papers.«arxiv-2112.04844».theorem212_two_mul_tfae`,
  `Papers.«arxiv-2112.04844».sum_le_two_mul_sub_one_of_not_hasNonAdjacentOddCycles`,
  `Papers.«arxiv-2112.04844».theorem212_two_mul_sub_one_of_five_le_card`,
  `Papers.«arxiv-2112.04844».theorem212_two_mul_sub_one_of_not_bipartite`: Theorem 2.12
  critical-exponent bridge, plus 4-vertex counterexamples for `graphP3` and `(cycleGraph 4)ᶜ`.

## Formalization notes

* Example 2.4 (`\label{disconnected}`) omits `s = 1` or `t = 1` (`K_1 ⊕g K_t` has an isolated
  vertex, so all powers have no `0`-th critical exponents).
* Theorem 2.12(3) overlooks the `4`-vertex graphs `\Delta = \mathbb{P}_3` (`G \simeq_g
  \mathbb{P}_3`) and `\Delta = C_4ᶜ` (`G = C_4`), where `I_\Delta^n` has no `0`-th critical
  exponents; adding `5 ≤ |V|` or `¬ G.IsBipartite` repairs Theorem 2.12(3).
-/

public section

namespace Papers.arxiv_2112_04844

open MvPolynomial SimpleGraph

section Example24

private lemma deg_add {V : Type*} (a b : V →₀ ℕ) :
    (a + b).sum (fun _ c ↦ c) = a.sum (fun _ c ↦ c) + b.sum (fun _ c ↦ c) :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma deg_mono {V : Type*} {a b : V →₀ ℕ} (h : a ≤ b) :
    a.sum (fun _ c ↦ c) ≤ b.sum (fun _ c ↦ c) :=
  let ⟨_, hd⟩ := exists_add_of_le h; hd ▸ (deg_add _ _ ▸ Nat.le_add_right _ _)

private lemma deg_mapDomain {V₁ V₂ : Type*} (f : V₁ → V₂) (a : V₁ →₀ ℕ) :
    (a.mapDomain f).sum (fun _ c ↦ c) = a.sum (fun _ c ↦ c) :=
  Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma not_isZeroCriticalExponent_sum_top_left_le_two {K : Type*} [CommRing K] [IsReduced K]
    [Nontrivial K] {s t : ℕ} (hs : 1 ≤ s) (hle : s ≤ 2) (n : ℕ) (a : Fin s ⊕ Fin t →₀ ℕ) :
    ¬ IsZeroCriticalExponent
        ((((⊤ : SimpleGraph (Fin s)) ⊕g (⊤ : SimpleGraph (Fin t))).edgeIdeal K) ^ n) a := by
  let G := (⊤ : SimpleGraph (Fin s)) ⊕g (⊤ : SimpleGraph (Fin t))
  intro ha
  obtain ⟨hna, hall⟩ :=
    (isZeroCriticalExponent_iff ((G.edgeIdeal_isMonomialIdeal (R := K)).pow n)).mp ha
  have hs_cases : s = 1 ∨ s = 2 := by omega
  rcases hs_cases with rfl | rfl
  · let u₀ : Fin 1 ⊕ Fin t := Sum.inl 0
    obtain ⟨k, hk⟩ := hall u₀
    obtain ⟨es, hcard, hes, hle'⟩ := (monomial_mem_edgeIdeal_pow_iff (R := K)).mp hk
    have hzero : ∀ ms : Multiset (Sym2 (Fin 1 ⊕ Fin t)),
        (∀ e ∈ ms, e ∈ G.edgeSet) → edgeMultisetExponent ms u₀ = 0 := by
      intro ms hms
      induction ms using Multiset.induction_on with
      | empty => simp
      | cons e ms ih =>
        rw [edgeMultisetExponent_cons, Finsupp.add_apply,
          ih fun x hx ↦ hms x (Multiset.mem_cons_of_mem hx)]
        have he0 : edgeSym2Exponent e u₀ = 0 := by
          refine Sym2.ind (fun x y hxy ↦ ?_) e (hms e (Multiset.mem_cons_self _ _))
          rcases x with x | x <;> rcases y with y | y
          · simp only [G, mem_edgeSet, sum_adj_inl, top_adj] at hxy
            exact (hxy (Fin.ext (by omega))).elim
          · simp [G] at hxy
          · simp [G] at hxy
          · simp [edgeSym2Exponent_mk, u₀]
        omega
    have hle_a : edgeMultisetExponent es ≤ a := fun z ↦ by
      by_cases hz : z = u₀
      · subst hz; rw [hzero es hes]; exact Nat.zero_le _
      · have := hle' z; rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hz, add_zero] at this
    exact hna ((monomial_mem_edgeIdeal_pow_iff (R := K)).mpr ⟨es, hcard, hes, hle_a⟩)
  · let u₀ : Fin 2 ⊕ Fin t := Sum.inl 0
    let u₁ : Fin 2 ⊕ Fin t := Sum.inl 1
    have hu01 : u₀ ≠ u₁ := Sum.inl_injective.ne (by decide)
    have hbal : ∀ ms : Multiset (Sym2 (Fin 2 ⊕ Fin t)), (∀ e ∈ ms, e ∈ G.edgeSet) →
        edgeMultisetExponent ms u₀ = edgeMultisetExponent ms u₁ := by
      intro ms hms
      induction ms using Multiset.induction_on with
      | empty => simp
      | cons e ms ih =>
        rw [edgeMultisetExponent_cons, Finsupp.add_apply, Finsupp.add_apply,
          ih fun x hx ↦ hms x (Multiset.mem_cons_of_mem hx)]
        congr 1
        refine Sym2.ind (fun x y hxy ↦ ?_) e (hms e (Multiset.mem_cons_self _ _))
        rcases x with x | x <;> rcases y with y | y
        · fin_cases x <;> fin_cases y
          · simp [G] at hxy
          · simp [u₀, u₁, edgeSym2Exponent_mk]
          · simp [u₀, u₁, edgeSym2Exponent_mk]
          · simp [G] at hxy
        · simp [G] at hxy
        · simp [G] at hxy
        · simp [edgeSym2Exponent_mk, u₀, u₁]
    have hstep : ∀ {p q : Fin 2 ⊕ Fin t}, p ≠ q → a q ≤ a p →
        (∀ ms : Multiset (Sym2 (Fin 2 ⊕ Fin t)), (∀ e ∈ ms, e ∈ G.edgeSet) →
          edgeMultisetExponent ms p = edgeMultisetExponent ms q) → False := by
      intro p q hpq hqp hbal'
      obtain ⟨k, hk⟩ := hall p
      obtain ⟨es, hcard, hes, hle'⟩ := (monomial_mem_edgeIdeal_pow_iff (R := K)).mp hk
      have hle_a : edgeMultisetExponent es ≤ a := fun z ↦ by
        by_cases hzp : z = p
        · subst hzp
          have hq := hle' q
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hpq.symm, add_zero] at hq
          rw [hbal' es hes]; exact hq.trans hqp
        · have hz := hle' z
          rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hzp, add_zero] at hz
      exact hna ((monomial_mem_edgeIdeal_pow_iff (R := K)).mpr ⟨es, hcard, hes, hle_a⟩)
    rcases le_total (a u₁) (a u₀) with h01 | h10
    · exact hstep hu01 h01 hbal
    · exact hstep hu01.symm h10 fun ms hms ↦ (hbal ms hms).symm

/-- **Example 2.4 (small component)**: if `1 ≤ s`, `1 ≤ t`, and `s ≤ 2 ∨ t ≤ 2`, then
`((K_s ⊕g K_t).edgeIdeal K) ^ n` has no `0`-th critical exponents for any `n`. -/
theorem not_isZeroCriticalExponent_sum_top_of_le_two {K : Type*} [CommRing K] [IsReduced K]
    [Nontrivial K] {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hle : s ≤ 2 ∨ t ≤ 2)
    (n : ℕ) (a : Fin s ⊕ Fin t →₀ ℕ) :
    ¬ IsZeroCriticalExponent
        ((((⊤ : SimpleGraph (Fin s)) ⊕g (⊤ : SimpleGraph (Fin t))).edgeIdeal K) ^ n) a := by
  rcases hle with hs2 | ht2
  · exact not_isZeroCriticalExponent_sum_top_left_le_two hs hs2 n a
  · let e : ((⊤ : SimpleGraph (Fin s)) ⊕g (⊤ : SimpleGraph (Fin t))) ≃g
        ((⊤ : SimpleGraph (Fin t)) ⊕g (⊤ : SimpleGraph (Fin s))) :=
      ⟨Equiv.sumComm _ _, fun {x y} ↦ by rcases x with x | x <;> rcases y with y | y <;> simp⟩
    intro ha
    exact not_isZeroCriticalExponent_sum_top_left_le_two ht ht2 n (a.mapDomain e)
      ((isZeroCriticalExponent_edgeIdeal_pow_of_iso e n a).mp ha)

/-- **Example 2.4 (low powers)**: if `1 ≤ s`, `1 ≤ t`, and `n ≤ 2`, then
`((K_s ⊕g K_t).edgeIdeal K) ^ n` has no `0`-th critical exponents. -/
theorem not_isZeroCriticalExponent_sum_top_one_or_two {K : Type*} [CommRing K] [IsReduced K]
    [Nontrivial K] {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) {n : ℕ} (hn : n ≤ 2)
    (a : Fin s ⊕ Fin t →₀ ℕ) :
    ¬ IsZeroCriticalExponent
        ((((⊤ : SimpleGraph (Fin s)) ⊕g (⊤ : SimpleGraph (Fin t))).edgeIdeal K) ^ n) a := by
  let G := (⊤ : SimpleGraph (Fin s)) ⊕g (⊤ : SimpleGraph (Fin t))
  have : Nonempty (Fin s ⊕ Fin t) := ⟨Sum.inl ⟨0, by omega⟩⟩
  by_cases hn1 : n ≤ 1
  · exact not_isZeroCriticalExponent_edgeIdeal_pow_of_le_one G hn1 a
  · have hn2 : n = 2 := by omega
    subst hn2; intro ha
    have hdom : G.HasDominatingTriangle :=
      (exists_isZeroCriticalExponent_edgeIdeal_sq_iff_hasDominatingTriangle (K := K)).mp ⟨a, ha⟩
    obtain ⟨u, v, w, huv, hvw, huw, hdom'⟩ := hdom
    rcases u with u | u <;> rcases v with v | v <;> rcases w with w | w
    · obtain h | h | h := hdom' (Sum.inr ⟨0, by omega⟩) <;> simp [G] at h
    · simp [G] at huw
    · simp [G] at huv
    · simp [G] at huv
    · simp [G] at huv
    · simp [G] at huv
    · simp [G] at huw
    · obtain h | h | h := hdom' (Sum.inl ⟨0, by omega⟩) <;> simp [G] at h

private lemma indepNum_sum_top_le_two (s t : ℕ) :
    ((⊤ : SimpleGraph (Fin s)) ⊕g (⊤ : SimpleGraph (Fin t))).indepNum ≤ 2 := by
  rw [← cliqueNum_compl]
  refine cliqueNum_le_of_cliqueFree <| cliqueFree_three_of_forall fun a b c ⟨hab, hac, hbc⟩ ↦ ?_
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
  · exact hab.2 (sum_adj_inl.mpr (by simpa using hab.1))
  · exact hab.2 (sum_adj_inl.mpr (by simpa using hab.1))
  · exact hac.2 (sum_adj_inl.mpr (by simpa using hac.1))
  · exact hbc.2 (sum_adj_inr.mpr (by simpa using hbc.1))
  · exact hbc.2 (sum_adj_inl.mpr (by simpa using hbc.1))
  · exact hac.2 (sum_adj_inr.mpr (by simpa using hac.1))
  · exact hab.2 (sum_adj_inr.mpr (by simpa using hab.1))
  · exact hab.2 (sum_adj_inr.mpr (by simpa using hab.1))

private lemma triangle_walk_isCycle_local {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    (Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))).IsCycle :=
  ⟨⟨by simp [hab.ne, hbc.ne, hca.ne, hab.ne.symm, hca.ne.symm], by simp⟩,
    by simp [hbc.ne, hca.ne, hab.ne.symm]⟩

private lemma hasNonAdjacentOddCycles_sum_top {s t : ℕ} (hs : 3 ≤ s) (ht : 3 ≤ t) :
    HasNonAdjacentOddCycles ((⊤ : SimpleGraph (Fin s)) ⊕g (⊤ : SimpleGraph (Fin t))) := by
  let G := (⊤ : SimpleGraph (Fin s)) ⊕g (⊤ : SimpleGraph (Fin t))
  let x₀ : Fin s ⊕ Fin t := Sum.inl ⟨0, by omega⟩
  let x₁ : Fin s ⊕ Fin t := Sum.inl ⟨1, by omega⟩
  let x₂ : Fin s ⊕ Fin t := Sum.inl ⟨2, by omega⟩
  let y₀ : Fin s ⊕ Fin t := Sum.inr ⟨0, by omega⟩
  let y₁ : Fin s ⊕ Fin t := Sum.inr ⟨1, by omega⟩
  let y₂ : Fin s ⊕ Fin t := Sum.inr ⟨2, by omega⟩
  have hx01 : G.Adj x₀ x₁ := sum_adj_inl.mpr (by simp [Fin.ext_iff])
  have hx12 : G.Adj x₁ x₂ := sum_adj_inl.mpr (by simp [Fin.ext_iff])
  have hx20 : G.Adj x₂ x₀ := sum_adj_inl.mpr (by simp [Fin.ext_iff])
  have hy01 : G.Adj y₀ y₁ := sum_adj_inr.mpr (by simp [Fin.ext_iff])
  have hy12 : G.Adj y₁ y₂ := sum_adj_inr.mpr (by simp [Fin.ext_iff])
  have hy20 : G.Adj y₂ y₀ := sum_adj_inr.mpr (by simp [Fin.ext_iff])
  refine ⟨x₀, Walk.cons hx01 (Walk.cons hx12 (Walk.cons hx20 .nil)),
    y₀, Walk.cons hy01 (Walk.cons hy12 (Walk.cons hy20 .nil)),
    triangle_walk_isCycle_local hx01 hx12 hx20, ⟨1, rfl⟩,
    triangle_walk_isCycle_local hy01 hy12 hy20, ⟨1, rfl⟩, ?_⟩
  rintro ⟨v, hv, w, hw, hvw⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
    at hv hw
  rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
    rcases hvw with h | h
  all_goals simp [x₀, x₁, x₂, y₀, y₁, y₂] at h

/-- **Example 2.4 (`s ≥ 3, t ≥ 3, n ≥ 3`)**: `((K_s ⊕g K_t).edgeIdeal K) ^ n` admits a `0`-th
critical exponent of degree `2 * n`. -/
theorem exists_isZeroCriticalExponent_sum_top_two_mul {K : Type*} [CommRing K] [IsReduced K]
    [Nontrivial K] {s t : ℕ} (hs : 3 ≤ s) (ht : 3 ≤ t) {n : ℕ} (hn : 3 ≤ n) :
    ∃ a : Fin s ⊕ Fin t →₀ ℕ,
      IsZeroCriticalExponent
        ((((⊤ : SimpleGraph (Fin s)) ⊕g (⊤ : SimpleGraph (Fin t))).edgeIdeal K) ^ n) a ∧
        a.sum (fun _ c ↦ c) = 2 * n :=
  exists_isZeroCriticalExponent_two_mul_of_hasNonAdjacentOddCycles
    (indepNum_sum_top_le_two s t) (hasNonAdjacentOddCycles_sum_top hs ht) hn

/-- **Example 2.4 (complete disconnected `α(G) = 2` characterization)**: every disconnected finite
graph `G` with `G.indepNum = 2` is isomorphic to `K_s ⊕g K_t` (`s, t ≥ 1`), with vanishing iff
`s ≤ 2 ∨ t ≤ 2` or `n ≤ 2`, and extremal degree `2 * n` when `s, t, n ≥ 3`. -/
theorem disconnected_indepNum_eq_two_critical_dichotomy {V K : Type*} [Finite V] [CommRing K]
    [IsReduced K] [Nontrivial K] {G : SimpleGraph V}
    (hdisc : ¬ G.Connected) (hα : G.indepNum = 2) :
    ∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin s)) ⊕g (⊤ : SimpleGraph (Fin t))) ∧
      (s ≤ 2 ∨ t ≤ 2 → ∀ n a, ¬ IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) a) ∧
      (3 ≤ s → 3 ≤ t → ∀ n,
        (n ≤ 2 → ∀ a, ¬ IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) a) ∧
        (3 ≤ n → (∃ a, IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) a ∧
          a.sum (fun _ c ↦ c) = 2 * n) ∧
          ∀ b, IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) b →
            b.sum (fun _ c ↦ c) ≤ 2 * n)) := by
  obtain ⟨s, t, hs, ht, ⟨e⟩⟩ := exists_iso_sum_top_of_not_connected_indepNum_eq_two hdisc hα
  refine ⟨s, t, hs, ht, ⟨e⟩, ?_, ?_⟩
  · intro hle n a ha
    exact not_isZeroCriticalExponent_sum_top_of_le_two hs ht hle n (a.mapDomain e)
      ((isZeroCriticalExponent_edgeIdeal_pow_of_iso e n a).mp ha)
  · intro hs3 ht3 n
    refine ⟨fun hn2 a ha ↦ not_isZeroCriticalExponent_sum_top_one_or_two hs ht hn2 (a.mapDomain e)
      ((isZeroCriticalExponent_edgeIdeal_pow_of_iso e n a).mp ha), fun hn3 ↦ ⟨?_, ?_⟩⟩
    · obtain ⟨a, ha, hadeg⟩ := exists_isZeroCriticalExponent_sum_top_two_mul (K := K) hs3 ht3 hn3
      refine ⟨a.mapDomain e.symm,
        (isZeroCriticalExponent_edgeIdeal_pow_of_iso e.symm n a).mp ha, ?_⟩
      rw [deg_mapDomain]; exact hadeg
    · exact fun b hb ↦ sum_le_two_mul_of_isZeroCriticalExponent_edgeIdeal_pow hα.le hb

end Example24

section Example26

/-- **Example 2.6 (`C_5`, `n ≥ 3`)**: `((cycleGraph 5).edgeIdeal K) ^ n` admits a `0`-th critical
exponent of degree `2 * n - 1` (`(n-2) e_0 + (n-2) e_1 + e_2 + e_3 + e_4`). -/
theorem exists_isZeroCriticalExponent_C5_pow {K : Type*} [CommRing K] [IsReduced K] [Nontrivial K]
    {n : ℕ} (hn : 3 ≤ n) :
    ∃ a : Fin 5 →₀ ℕ,
      IsZeroCriticalExponent (((cycleGraph 5).edgeIdeal K) ^ n) a ∧
        a.sum (fun _ c ↦ c) = 2 * n - 1 := by
  let a : Fin 5 →₀ ℕ := Finsupp.single 0 (n - 2) + Finsupp.single 1 (n - 2) +
    Finsupp.single 2 1 + Finsupp.single 3 1 + Finsupp.single 4 1
  have hadeg : a.sum (fun _ c ↦ c) = 2 * n - 1 := by
    simp only [a, deg_add, Finsupp.sum_single_index]; omega
  refine ⟨a, (isZeroCriticalExponent_iff
    (((cycleGraph 5).edgeIdeal_isMonomialIdeal (R := K)).pow n)).mpr
      ⟨fun hmem ↦ ?_, fun i ↦ ⟨1, ?_⟩⟩, hadeg⟩
  · obtain ⟨es, hcard, _, hle⟩ := (monomial_mem_edgeIdeal_pow_iff (R := K)).mp hmem
    have := deg_mono hle; rw [edgeMultisetExponent_sum_deg, hcard, hadeg] at this; omega
  · have hs_add (x : Fin 5) : Finsupp.single x 1 + Finsupp.single x (n - 3) =
        Finsupp.single x (n - 2) := by
      rw [← Finsupp.single_add]; congr 1; omega
    have h01 : (cycleGraph 5).Adj 0 1 := by decide
    have h04 : (cycleGraph 5).Adj 0 4 := by decide
    have h12 : (cycleGraph 5).Adj 1 2 := by decide
    have h23 : (cycleGraph 5).Adj 2 3 := by decide
    have h34 : (cycleGraph 5).Adj 3 4 := by decide
    obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
      fin_cases i <;> decide
    · refine monomial_mem_edgeIdeal_pow_of_two_add_rep h01 h04 h23 (k := n - 2) (by omega) ?_
      rw [smul_edgeSym2Exponent, edgeSym2Exponent_mk, edgeSym2Exponent_mk]
      exact le_of_eq (by dsimp [a]; ac_rfl)
    · refine monomial_mem_edgeIdeal_pow_of_two_add_rep h01 h12 h34 (k := n - 2) (by omega) ?_
      rw [smul_edgeSym2Exponent, edgeSym2Exponent_mk, edgeSym2Exponent_mk]
      exact le_of_eq (by dsimp [a]; ac_rfl)
    · refine monomial_mem_edgeIdeal_pow_of_three_add_rep h01 h04 h12 h23 (k := n - 3)
        (by omega) ?_
      rw [smul_edgeSym2Exponent, edgeSym2Exponent_mk, edgeSym2Exponent_mk, edgeSym2Exponent_mk]
      exact le_of_eq (by dsimp [a]; rw [← hs_add 0, ← hs_add 1]; ac_rfl)
    · refine monomial_mem_edgeIdeal_pow_of_two_add_rep h01 h23 h34 (k := n - 2) (by omega) ?_
      rw [smul_edgeSym2Exponent, edgeSym2Exponent_mk, edgeSym2Exponent_mk]
      exact le_of_eq (by dsimp [a]; ac_rfl)
    · refine monomial_mem_edgeIdeal_pow_of_three_add_rep h01 h04 h12 h34 (k := n - 3)
        (by omega) ?_
      rw [smul_edgeSym2Exponent, edgeSym2Exponent_mk, edgeSym2Exponent_mk, edgeSym2Exponent_mk]
      exact le_of_eq (by dsimp [a]; rw [← hs_add 0, ← hs_add 1]; ac_rfl)

private lemma not_hasDominatingTriangle_cycleGraph_five :
    ¬ (cycleGraph 5).HasDominatingTriangle := by
  rintro ⟨a, b, c, hab, hbc, hac, -⟩; revert a b c; decide

/-- **Example 2.6 (`C_5`, `n ≤ 2`)**: `((cycleGraph 5).edgeIdeal K) ^ n` has no `0`-th critical
exponents for `n ≤ 2`. -/
theorem not_isZeroCriticalExponent_C5_sq {K : Type*} [CommRing K] [IsReduced K] [Nontrivial K]
    {n : ℕ} (hn : n ≤ 2) (a : Fin 5 →₀ ℕ) :
    ¬ IsZeroCriticalExponent (((cycleGraph 5).edgeIdeal K) ^ n) a := by
  by_cases hn1 : n ≤ 1
  · exact not_isZeroCriticalExponent_edgeIdeal_pow_of_le_one (cycleGraph 5) hn1 a
  · have hn2 : n = 2 := by omega
    subst hn2; intro ha
    exact not_hasDominatingTriangle_cycleGraph_five
      ((exists_isZeroCriticalExponent_edgeIdeal_sq_iff_hasDominatingTriangle (K := K)).mp ⟨a, ha⟩)

private def graphG1EmbeddingPawTail : graphG1 ↪g graphPawTail where
  toFun | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3
  inj' a b h := by fin_cases a <;> fin_cases b <;> simp_all
  map_rel_iff' {a b} := by fin_cases a <;> fin_cases b <;> decide

/-- **Example 2.6 (`graphPawTail`, `n ≥ 3`)**: `(graphPawTail.edgeIdeal K) ^ n` admits a `0`-th
critical exponent of degree `2 * n - 1`. -/
theorem exists_isZeroCriticalExponent_pawTail_pow {K : Type*} [CommRing K] [IsReduced K]
    [Nontrivial K] {n : ℕ} (hn : 3 ≤ n) :
    ∃ a : Fin 5 →₀ ℕ,
      IsZeroCriticalExponent ((graphPawTail.edgeIdeal K) ^ n) a ∧
        a.sum (fun _ c ↦ c) = 2 * n - 1 :=
  exists_isZeroCriticalExponent_of_embedding_G1_or_G2 graphPawTail_indepNum.le hn
    (.inl ⟨graphG1EmbeddingPawTail⟩)

/-- **Example 2.6 (`graphPawTail`, `n ≤ 2`)**: `(graphPawTail.edgeIdeal K) ^ n` has no `0`-th
critical exponents for `n ≤ 2`. -/
theorem not_isZeroCriticalExponent_pawTail_sq {K : Type*} [CommRing K] [IsReduced K] [Nontrivial K]
    {n : ℕ} (hn : n ≤ 2) (a : Fin 5 →₀ ℕ) :
    ¬ IsZeroCriticalExponent ((graphPawTail.edgeIdeal K) ^ n) a := by
  by_cases hn1 : n ≤ 1
  · exact not_isZeroCriticalExponent_edgeIdeal_pow_of_le_one graphPawTail hn1 a
  · have hn2 : n = 2 := by omega
    subst hn2; intro ha
    exact not_hasDominatingTriangle_graphPawTail
      ((exists_isZeroCriticalExponent_edgeIdeal_sq_iff_hasDominatingTriangle (K := K)).mp ⟨a, ha⟩)

private lemma isBipartite_cycleGraph_four : (cycleGraph 4).IsBipartite :=
  ⟨Coloring.mk (fun i : Fin 4 ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩)
    fun {u v} h ↦ by revert u v h; decide⟩

private lemma isBipartite_graphP3 : graphP3.IsBipartite :=
  ⟨Coloring.mk (fun i : Fin 4 ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩)
    fun {u v} h ↦ by revert u v h; decide⟩

/-- **Example 2.6 (`C_4` and `\mathbb{P}_3`)**: neither `((cycleGraph 4).edgeIdeal K) ^ n` nor
`(graphP3.edgeIdeal K) ^ n` has any `0`-th critical exponents for any `n`. -/
theorem not_isZeroCriticalExponent_C4_or_P3_pow {K : Type*} [CommRing K] [IsReduced K]
    [Nontrivial K] (n : ℕ) :
    (∀ a : Fin 4 →₀ ℕ, ¬ IsZeroCriticalExponent (((cycleGraph 4).edgeIdeal K) ^ n) a) ∧
      (∀ a : Fin 4 →₀ ℕ, ¬ IsZeroCriticalExponent ((graphP3.edgeIdeal K) ^ n) a) :=
  ⟨not_isZeroCriticalExponent_edgeIdeal_pow_of_isBipartite isBipartite_cycleGraph_four,
    not_isZeroCriticalExponent_edgeIdeal_pow_of_isBipartite isBipartite_graphP3⟩

private lemma forall_areAdjacentCycles_of_card_le_five {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V ≤ 5) :
    ∀ (u₁ : V) (c₁ : G.Walk u₁ u₁) (u₂ : V) (c₂ : G.Walk u₂ u₂),
      c₁.IsCycle → Odd c₁.length → c₂.IsCycle → Odd c₂.length → AreAdjacentCycles c₁ c₂ := by
  classical
  intro u₁ c₁ u₂ c₂ hc₁ _ hc₂ _
  by_contra hnadj
  have hdisj : Disjoint c₁.support.tail.toFinset c₂.support.tail.toFinset := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hnadj ⟨v, List.mem_of_mem_tail (List.mem_toFinset.mp hv₁), v,
      List.mem_of_mem_tail (List.mem_toFinset.mp hv₂), Or.inl rfl⟩
  have hlen_tail : ∀ {u : V} {c : G.Walk u u}, c.IsCycle →
      3 ≤ c.support.tail.toFinset.card := fun {u} {c} hc ↦ by
    rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, c.length_support]
    have := hc.three_le_length; omega
  have hsub := Finset.card_le_univ (c₁.support.tail.toFinset ∪ c₂.support.tail.toFinset)
  rw [Finset.card_union_of_disjoint hdisj] at hsub
  have := hlen_tail hc₁; have := hlen_tail hc₂; omega

/-- On at most `5` vertices, a finite graph cannot contain two non-adjacent odd cycles. -/
theorem not_hasNonAdjacentOddCycles_of_card_le_five {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V ≤ 5) : ¬ HasNonAdjacentOddCycles G := by
  rintro ⟨u₁, c₁, u₂, c₂, hc₁, ho₁, hc₂, ho₂, hnadj⟩
  exact hnadj (forall_areAdjacentCycles_of_card_le_five hcard u₁ c₁ u₂ c₂ hc₁ ho₁ hc₂ ho₂)

private lemma hasDominatingTriangle_of_top_three_le_card {V : Type*} [Fintype V]
    (hcard : 3 ≤ Fintype.card V) : (⊤ : SimpleGraph V).HasDominatingTriangle := by
  classical
  obtain ⟨s, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (n := 3)
    ((Finset.card_univ (α := V)).symm ▸ hcard)
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := Finset.card_eq_three.mp hs.2
  refine ⟨a, b, c, hab, hbc, hac, fun v ↦ ?_⟩
  by_cases hva : v = a
  · exact .inr (.inl (hva ▸ hab))
  · exact .inl hva

private lemma not_isBipartite_of_hasDominatingTriangle {V : Type*} {G : SimpleGraph V}
    (htri : G.HasDominatingTriangle) : ¬ G.IsBipartite := by
  obtain ⟨a, b, c, hab, hbc, hac, -⟩ := htri
  intro hbip
  have := isBipartite_iff_forall_walk_even.mp hbip a
    (Walk.cons hab (Walk.cons hbc (Walk.cons hac.symm .nil)))
  exact (by decide : ¬ Even 3) this

private lemma not_isBipartite_cycleGraph_five : ¬ (cycleGraph 5).IsBipartite := by
  intro hbip
  let w : (cycleGraph 5).Walk 0 0 :=
    Walk.cons (v := 1) (by decide) (Walk.cons (v := 2) (by decide)
      (Walk.cons (v := 3) (by decide) (Walk.cons (v := 4) (by decide)
        (Walk.cons (by decide) .nil))))
  exact (by decide : ¬ Even 5) (isBipartite_iff_forall_walk_even.mp hbip 0 w)

private lemma not_isBipartite_graphPawTail : ¬ graphPawTail.IsBipartite := by
  intro hbip
  let w : graphPawTail.Walk 0 0 :=
    Walk.cons (v := 1) (by decide) (Walk.cons (v := 2) (by decide) (Walk.cons (by decide) .nil))
  exact (by decide : ¬ Even 3) (isBipartite_iff_forall_walk_even.mp hbip 0 w)

private lemma isBipartite_iff_iso_P3_or_C4_of_card_four_or_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hα : G.indepNum = 2)
    (h4 : 4 ≤ Fintype.card V) (h5 : Fintype.card V ≤ 5) :
    G.IsBipartite ↔ Nonempty (G ≃g graphP3) ∨ Nonempty (G ≃g cycleGraph 4) := by
  refine ⟨fun hbip ↦ ?_, ?_⟩
  · have hcases : Fintype.card V = 4 ∨ Fintype.card V = 5 := by omega
    rcases hcases with hcard4 | hcard5
    · by_cases htop : G = ⊤
      · subst htop
        exact (not_isBipartite_of_hasDominatingTriangle
          (hasDominatingTriangle_of_top_three_le_card (by omega)) hbip).elim
      · rcases card_eq_four_indepNum_two_classification hcard4 hconn htop hα with
            h | h | hP | hC
        · obtain ⟨e⟩ := h
          exact (not_isBipartite_of_hasDominatingTriangle
            ((hasDominatingTriangle_of_iso e).mpr graphG1_hasDominatingTriangle) hbip).elim
        · obtain ⟨e⟩ := h
          exact (not_isBipartite_of_hasDominatingTriangle
            ((hasDominatingTriangle_of_iso e).mpr graphG2_hasDominatingTriangle) hbip).elim
        · exact .inl hP
        · exact .inr hC
    · rcases card_eq_five_indepNum_two_classification hcard5 hconn hα with h | hdom | h
      · obtain ⟨e⟩ := h
        exact (not_isBipartite_cycleGraph_five ((isBipartite_of_iso e).mp hbip)).elim
      · exact (not_isBipartite_of_hasDominatingTriangle hdom hbip).elim
      · obtain ⟨e⟩ := h
        exact (not_isBipartite_graphPawTail ((isBipartite_of_iso e).mp hbip)).elim
  · rintro (h | h)
    · obtain ⟨e⟩ := h; exact (isBipartite_of_iso e).mpr isBipartite_graphP3
    · obtain ⟨e⟩ := h; exact (isBipartite_of_iso e).mpr isBipartite_cycleGraph_four

private lemma exists_isZeroCriticalExponent_of_card_four_or_five_not_bipartite
    {V K : Type*} [Fintype V] [CommRing K] [IsReduced K] [Nontrivial K] {G : SimpleGraph V}
    (hconn : G.Connected) (hα : G.indepNum = 2) (h4 : 4 ≤ Fintype.card V)
    (h5 : Fintype.card V ≤ 5) (hnbip : ¬ G.IsBipartite) {n : ℕ} (hn : 3 ≤ n) :
    ∃ a : V →₀ ℕ,
      IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) a ∧ a.sum (fun _ c ↦ c) = 2 * n - 1 := by
  have hcases : Fintype.card V = 4 ∨ Fintype.card V = 5 := by omega
  rcases hcases with hcard4 | hcard5
  · by_cases htop : G = ⊤
    · subst htop
      exact exists_isZeroCriticalExponent_edgeIdeal_pow_of_hasDominatingTriangle
        (hasDominatingTriangle_of_top_three_le_card (by omega)) (by omega)
    · rcases card_eq_four_indepNum_two_classification hcard4 hconn htop hα with
          h | h | h | h
      · obtain ⟨e⟩ := h
        exact exists_isZeroCriticalExponent_edgeIdeal_pow_of_hasDominatingTriangle
          ((hasDominatingTriangle_of_iso e).mpr graphG1_hasDominatingTriangle) (by omega)
      · obtain ⟨e⟩ := h
        exact exists_isZeroCriticalExponent_edgeIdeal_pow_of_hasDominatingTriangle
          ((hasDominatingTriangle_of_iso e).mpr graphG2_hasDominatingTriangle) (by omega)
      · obtain ⟨e⟩ := h; exact (hnbip ((isBipartite_of_iso e).mpr isBipartite_graphP3)).elim
      · obtain ⟨e⟩ := h
        exact (hnbip ((isBipartite_of_iso e).mpr isBipartite_cycleGraph_four)).elim
  · rcases card_eq_five_indepNum_two_classification hcard5 hconn hα with h | hdom | h
    · obtain ⟨e⟩ := h
      obtain ⟨a, ha, hadeg⟩ := exists_isZeroCriticalExponent_C5_pow (K := K) hn
      exact ⟨a.mapDomain e.symm, (isZeroCriticalExponent_edgeIdeal_pow_of_iso e.symm n a).mp ha,
        by rw [deg_mapDomain]; exact hadeg⟩
    · exact exists_isZeroCriticalExponent_edgeIdeal_pow_of_hasDominatingTriangle hdom (by omega)
    · obtain ⟨e⟩ := h
      obtain ⟨a, ha, hadeg⟩ := exists_isZeroCriticalExponent_pawTail_pow (K := K) hn
      exact ⟨a.mapDomain e.symm, (isZeroCriticalExponent_edgeIdeal_pow_of_iso e.symm n a).mp ha,
        by rw [deg_mapDomain]; exact hadeg⟩

/-- **Example 2.6 (connected graphs on `4` or `5` vertices with `α(G) = 2`)**: every `0`-th
critical exponent has degree at most `2 * n - 1`; for `n = 2` existence is equivalent to having a
dominating triangle (with degree `3`), and for `n ≥ 3` existence is equivalent to not being
isomorphic to `\mathbb{P}_3` or `C_4` (equivalently `¬ G.IsBipartite`), yielding degree
`2 * n - 1`. -/
theorem card_four_or_five_connected_indepNum_eq_two_critical_dichotomy {V K : Type*} [Fintype V]
    [CommRing K] [IsReduced K] [Nontrivial K] {G : SimpleGraph V} (hconn : G.Connected)
    (hα : G.indepNum = 2) (h4 : 4 ≤ Fintype.card V) (h5 : Fintype.card V ≤ 5) :
    (∀ n a, IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) a →
      a.sum (fun _ c ↦ c) ≤ 2 * n - 1) ∧
    (∀ a, IsZeroCriticalExponent ((G.edgeIdeal K) ^ 2) a → a.sum (fun _ c ↦ c) = 3) ∧
    ((∃ a, IsZeroCriticalExponent ((G.edgeIdeal K) ^ 2) a) ↔ G.HasDominatingTriangle) ∧
    (∀ n, 3 ≤ n →
      ((∃ a, IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) a) ↔
        ¬ (Nonempty (G ≃g graphP3) ∨ Nonempty (G ≃g cycleGraph 4))) ∧
      ((∃ a, IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) a) ↔ ¬ G.IsBipartite) ∧
      (¬ G.IsBipartite → ∃ a, IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) a ∧
        a.sum (fun _ c ↦ c) = 2 * n - 1)) := by
  have : Nonempty V := hconn.nonempty
  have hle_all : ∀ n a, IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) a →
      a.sum (fun _ c ↦ c) ≤ 2 * n - 1 := fun n a ha ↦
    sum_le_two_mul_sub_one_of_forall_areAdjacentCycles
      (fun u₁ c₁ u₂ c₂ hc₁ ho₁ hc₂ ho₂ _ ↦
        forall_areAdjacentCycles_of_card_le_five h5 u₁ c₁ u₂ c₂ hc₁ ho₁ hc₂ ho₂) ha
  have hdeg2 : ∀ a, IsZeroCriticalExponent ((G.edgeIdeal K) ^ 2) a →
      a.sum (fun _ c ↦ c) = 3 := fun a ha ↦
    le_antisymm (hle_all 2 a ha) (three_le_sum_of_isZeroCriticalExponent_edgeIdeal_sq ha)
  have hbip_iff := isBipartite_iff_iso_P3_or_C4_of_card_four_or_five hconn hα h4 h5
  refine ⟨hle_all, hdeg2, exists_isZeroCriticalExponent_edgeIdeal_sq_iff_hasDominatingTriangle,
    fun n hn ↦ ?_⟩
  have hmain : (∃ a, IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) a) ↔ ¬ G.IsBipartite :=
    ⟨fun ⟨a, ha⟩ hbip ↦
        not_isZeroCriticalExponent_edgeIdeal_pow_of_isBipartite hbip a ha,
      fun hnbip ↦ let ⟨a, ha, _⟩ :=
        exists_isZeroCriticalExponent_of_card_four_or_five_not_bipartite hconn hα h4 h5 hnbip hn
        ⟨a, ha⟩⟩
  exact ⟨hmain.trans (not_congr hbip_iff), hmain, fun hnbip ↦
    exists_isZeroCriticalExponent_of_card_four_or_five_not_bipartite hconn hα h4 h5 hnbip hn⟩

end Example26

section Proposition27

/-- **Proposition 2.7(1)**: if `G` is connected on at least `6` vertices with `G.indepNum = 2`,
then for every `n ≥ 3`, `(G.edgeIdeal K) ^ n` admits a `0`-th critical exponent. -/
theorem exists_isZeroCriticalExponent_of_six_le_card {V K : Type*} [Fintype V] [CommRing K]
    [IsReduced K] [Nontrivial K] {G : SimpleGraph V} (hconn : G.Connected) (hα : G.indepNum = 2)
    (hcard : 6 ≤ Fintype.card V) {n : ℕ} (hn : 3 ≤ n) :
    ∃ a : V →₀ ℕ, IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) a := by
  by_cases htop : G = ⊤
  · subst htop
    obtain ⟨a, ha, _⟩ := exists_isZeroCriticalExponent_edgeIdeal_pow_of_hasDominatingTriangle
      (K := K) (hasDominatingTriangle_of_top_three_le_card (V := V) (by omega)) (n := n) (by omega)
    exact ⟨a, ha⟩
  · obtain ⟨a, ha, _⟩ := exists_isZeroCriticalExponent_of_embedding_G1_or_G2 (K := K) hα.le hn
      (exists_embedding_G1_or_G2_of_triangle hconn htop
        (exists_triangle_of_indepNum_le_two_of_six_le_card hα.le hcard))
    exact ⟨a, ha⟩

/-- **Proposition 2.7(2)**: `(G.edgeIdeal K) ^ 2` admits a `0`-th critical exponent if and only
if `G` has a dominating triangle. -/
theorem exists_isZeroCriticalExponent_sq_iff_hasDominatingTriangle {V K : Type*} [Nonempty V]
    [CommRing K] [IsReduced K] [Nontrivial K] (G : SimpleGraph V) :
    (∃ a : V →₀ ℕ, IsZeroCriticalExponent ((G.edgeIdeal K) ^ 2) a) ↔ G.HasDominatingTriangle :=
  exists_isZeroCriticalExponent_edgeIdeal_sq_iff_hasDominatingTriangle

end Proposition27

section Theorem212Bridge

/-- If `4 ≤ Δ.egirth`, then `Δᶜ.indepNum ≤ 2`. -/
theorem indepNum_compl_le_two_of_four_le_egirth {V : Type*} {Δ : SimpleGraph V}
    (hg : 4 ≤ Δ.egirth) : Δᶜ.indepNum ≤ 2 := by
  rw [indepNum_compl]
  refine cliqueNum_le_of_cliqueFree fun s hs ↦ ?_
  obtain ⟨_, w, hw, hlen⟩ := is3Clique_iff_exists_cycle_length_three.mp ⟨s, hs⟩
  have hle : Δ.egirth ≤ 3 := by simpa [hlen] using hw.egirth_le_length
  exact absurd (ENat.natCast_le_natCast.mp (hg.trans hle)) (by decide)

/-- Every `0`-th critical exponent `a` of `(Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n` when
`4 ≤ Δ.egirth` has degree at most `2 * n`. -/
theorem sum_le_two_mul_of_isZeroCriticalExponent_oneDim_pow {V K : Type*} [Finite V] [CommRing K]
    [IsReduced K] [Nontrivial K] {Δ : SimpleGraph V} (hg : 4 ≤ Δ.egirth) {n : ℕ} {a : V →₀ ℕ}
    (ha : IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) a) :
    a.sum (fun _ c ↦ c) ≤ 2 * n := by
  rw [stanleyReisnerIdeal_oneDimComplex_eq_edgeIdeal_compl_of_four_le_egirth K hg] at ha
  exact sum_le_two_mul_of_isZeroCriticalExponent_edgeIdeal_pow
    (indepNum_compl_le_two_of_four_le_egirth hg) ha

/-- **Theorem 2.12(1) critical-exponent bridge**: when `4 ≤ Δ.egirth`, `(I_Δ)^2` admits a `0`-th
critical exponent iff `Δᶜ.HasDominatingTriangle`, and every `0`-th critical exponent at `n = 2`
has degree `3`. -/
theorem theorem212_sq_critical_iff {V K : Type*} [Nonempty V] [CommRing K]
    [IsReduced K] [Nontrivial K] {Δ : SimpleGraph V} (hg : 4 ≤ Δ.egirth) :
    ((∃ a : V →₀ ℕ, IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) a) ↔
      Δᶜ.HasDominatingTriangle) ∧
    (Δᶜ.HasDominatingTriangle → ∃ a : V →₀ ℕ,
      IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) a ∧
        a.sum (fun _ c ↦ c) = 3) ∧
    (∀ a : V →₀ ℕ, IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) a →
      a.sum (fun _ c ↦ c) = 3) := by
  rw [stanleyReisnerIdeal_oneDimComplex_eq_edgeIdeal_compl_of_four_le_egirth K hg]
  have hle : ∀ a : V →₀ ℕ, IsZeroCriticalExponent ((Δᶜ.edgeIdeal K) ^ 2) a →
      a.sum (fun _ c ↦ c) ≤ 3 := fun a ha ↦
    sum_le_two_mul_sub_one_of_forall_areAdjacentCycles
      (fun _ c₁ _ c₂ hc₁ _ hc₂ _ hlen ↦ by
        have := hc₁.three_le_length; have := hc₂.three_le_length; omega) ha
  refine ⟨exists_isZeroCriticalExponent_edgeIdeal_sq_iff_hasDominatingTriangle, fun hdom ↦ ?_,
    fun a ha ↦ le_antisymm (hle a ha) (three_le_sum_of_isZeroCriticalExponent_edgeIdeal_sq ha)⟩
  exact exists_isZeroCriticalExponent_edgeIdeal_pow_of_hasDominatingTriangle (K := K)
    hdom (le_refl 2)

/-- **Theorem 2.12(2) critical-exponent bridge**: when `4 ≤ Δ.egirth`, `Δᶜ.Connected`, and
`3 ≤ n`, having a `0`-th critical exponent of `(I_Δ)^n` of degree `2 * n` is equivalent to
`HasNonAdjacentOddCycles Δᶜ`, and equivalent to containing an induced `\mathbb{G}_3`,
`\mathbb{G}_4`, or `\mathbb{G}_5` in `Δᶜ`. -/
theorem theorem212_two_mul_tfae {V K : Type*} [Finite V] [CommRing K] [IsReduced K]
    [Nontrivial K] {Δ : SimpleGraph V} (hg : 4 ≤ Δ.egirth) (hconn : Δᶜ.Connected) {n : ℕ}
    (hn : 3 ≤ n) :
    [∃ a : V →₀ ℕ,
        IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) a ∧
          a.sum (fun _ c ↦ c) = 2 * n,
      HasNonAdjacentOddCycles Δᶜ,
      Nonempty (graphG3 ↪g Δᶜ) ∨ Nonempty (graphG4 ↪g Δᶜ) ∨ Nonempty (graphG5 ↪g Δᶜ)].TFAE := by
  have hα := indepNum_compl_le_two_of_four_le_egirth hg
  rw [stanleyReisnerIdeal_oneDimComplex_eq_edgeIdeal_compl_of_four_le_egirth K hg]
  tfae_have 1 → 2 := by
    rintro ⟨a, ha, hadeg⟩
    by_contra hnot
    have hle := sum_le_two_mul_sub_one_of_forall_areAdjacentCycles
      (fun u₁ c₁ u₂ c₂ hc₁ ho₁ hc₂ ho₂ _ ↦ by
        by_contra hnadj; exact hnot ⟨u₁, c₁, u₂, c₂, hc₁, ho₁, hc₂, ho₂, hnadj⟩) ha
    omega
  tfae_have 2 → 1 := fun hnc ↦
    exists_isZeroCriticalExponent_two_mul_of_hasNonAdjacentOddCycles hα hnc hn
  tfae_have 2 ↔ 3 := hasNonAdjacentOddCycles_iff_exists_embedding_G3_G4_G5 hconn hα
  tfae_finish

/-- When `4 ≤ Δ.egirth` and `¬ HasNonAdjacentOddCycles Δᶜ`, every `0`-th critical exponent of
`(I_Δ)^n` has degree at most `2 * n - 1`. -/
theorem sum_le_two_mul_sub_one_of_not_hasNonAdjacentOddCycles {V K : Type*} [CommRing K]
    [IsReduced K] [Nontrivial K] {Δ : SimpleGraph V} (hg : 4 ≤ Δ.egirth)
    (hnot : ¬ HasNonAdjacentOddCycles Δᶜ) {n : ℕ} {a : V →₀ ℕ}
    (ha : IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) a) :
    a.sum (fun _ c ↦ c) ≤ 2 * n - 1 := by
  rw [stanleyReisnerIdeal_oneDimComplex_eq_edgeIdeal_compl_of_four_le_egirth K hg] at ha
  exact sum_le_two_mul_sub_one_of_forall_areAdjacentCycles
    (fun u₁ c₁ u₂ c₂ hc₁ ho₁ hc₂ ho₂ _ ↦ by
      by_contra hnadj; exact hnot ⟨u₁, c₁, u₂, c₂, hc₁, ho₁, hc₂, ho₂, hnadj⟩) ha

private lemma isBipartite_of_card_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V ≤ 2) : G.IsBipartite :=
  ⟨Coloring.mk (fun v ↦ (Fintype.equivFin V v).castLE hcard) fun h heq ↦
    G.ne_of_adj h
      ((Fintype.equivFin V).injective (Fin.ext (by simpa using congrArg Fin.val heq)))⟩

private lemma hasDominatingTriangle_of_card_le_four_not_isBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcard : Fintype.card V ≤ 4) (hconn : G.Connected)
    (hnbip : ¬ G.IsBipartite) : G.HasDominatingTriangle := by
  classical
  obtain ⟨u, w, hwc, hwodd⟩ : ∃ u : V, ∃ w : G.Walk u u, w.IsCycle ∧ Odd w.length := by
    by_contra hnone
    refine hnbip (isBipartite_iff_forall_walk_even.mpr fun u p ↦ ?_)
    by_contra hodd
    obtain ⟨v, c, hc, hco, _, _⟩ := p.exists_isCycle_odd_length_le (Nat.not_even_iff_odd.mp hodd)
    exact hnone ⟨v, c, hc, hco⟩
  have hlen3 : w.length = 3 := by
    have hcard_tail : w.support.tail.toFinset.card = w.length := by
      rw [List.toFinset_card_of_nodup hwc.support_nodup, List.length_tail, w.length_support]; omega
    have hle_card : w.length ≤ 4 := hcard_tail ▸ (Finset.card_le_univ _).trans hcard
    have h3 : 3 ≤ w.length := hwc.three_le_length
    obtain ⟨k, hk⟩ := hwodd; omega
  cases w with
  | nil => simp at hlen3
  | @cons _ b _ hab w₁ =>
    cases w₁ with
    | nil => simp at hlen3
    | @cons _ c _ hbc w₂ =>
      cases w₂ with
      | nil => simp at hlen3
      | cons hca w₃ =>
        cases w₃ with
        | cons _ _ => simp at hlen3
        | nil =>
          refine ⟨u, b, c, hab, hbc, hca.symm, fun v ↦ ?_⟩
          by_cases hva : v = u
          · exact .inr (.inl (hva ▸ hab))
          · by_cases hvb : v = b
            · exact .inl (hvb ▸ hab.symm)
            · by_cases hvc : v = c
              · exact .inl (hvc ▸ hca)
              · have hcard4 : ({u, b, c, v} : Finset V).card = 4 := by
                  rw [Finset.card_insert_of_notMem
                      (by simp [hab.ne, hca.ne.symm, Ne.symm hva]),
                    Finset.card_insert_of_notMem (by simp [hbc.ne, Ne.symm hvb]),
                    Finset.card_pair (Ne.symm hvc)]
                have hle4 : ({u, b, c, v} : Finset V).card ≤ Fintype.card V :=
                  Finset.card_le_univ _
                have huniv : ({u, b, c, v} : Finset V) = Finset.univ :=
                  Finset.eq_univ_of_card _ (by omega)
                obtain ⟨z, hz⟩ := (hconn u v).nonempty_neighborSet_right (Ne.symm hva)
                have hmem : z ∈ ({u, b, c, v} : Finset V) := huniv ▸ Finset.mem_univ z
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with rfl | rfl | rfl | rfl
                · exact .inl hz
                · exact .inr (.inl hz)
                · exact .inr (.inr hz)
                · exact (G.ne_of_adj hz rfl).elim

/-- **Theorem 2.12(3) critical-exponent bridge (sharp repaired version, `¬ Δᶜ.IsBipartite`)**:
if `4 ≤ Δ.egirth`, `Δᶜ.Connected`, `¬ Δᶜ.IsBipartite`, `¬ HasNonAdjacentOddCycles Δᶜ`, and
`3 ≤ n`, then `(I_Δ)^n` has a `0`-th critical exponent of degree `2 * n - 1`, and all `0`-th
critical exponents have degree at most `2 * n - 1`. -/
theorem theorem212_two_mul_sub_one_of_not_bipartite {V K : Type*} [Finite V] [CommRing K]
    [IsReduced K] [Nontrivial K] {Δ : SimpleGraph V} (hg : 4 ≤ Δ.egirth)
    (hconn : Δᶜ.Connected) (hnbip : ¬ Δᶜ.IsBipartite) (hnot : ¬ HasNonAdjacentOddCycles Δᶜ)
    {n : ℕ} (hn : 3 ≤ n) :
    (∃ a : V →₀ ℕ,
      IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) a ∧
        a.sum (fun _ c ↦ c) = 2 * n - 1) ∧
    (∀ b : V →₀ ℕ, IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) b →
      b.sum (fun _ c ↦ c) ≤ 2 * n - 1) := by
  have : Fintype V := Fintype.ofFinite V
  have : Nonempty V := hconn.nonempty
  refine ⟨?_, fun b hb ↦ sum_le_two_mul_sub_one_of_not_hasNonAdjacentOddCycles hg hnot hb⟩
  rw [stanleyReisnerIdeal_oneDimComplex_eq_edgeIdeal_compl_of_four_le_egirth K hg]
  by_cases htop : Δᶜ = ⊤
  · have h3 : 3 ≤ Fintype.card V := by
      by_contra hlt
      exact hnbip (isBipartite_of_card_le_two (by omega))
    exact exists_isZeroCriticalExponent_edgeIdeal_pow_of_hasDominatingTriangle
      (htop ▸ hasDominatingTriangle_of_top_three_le_card h3) (by omega)
  · have hex : ∃ u v : V, u ≠ v ∧ ¬ Δᶜ.Adj u v := by
      by_contra h; push Not at h
      exact htop (by ext a b; exact ⟨fun hab ↦ hab.ne, fun hab ↦ h a b hab⟩)
    obtain ⟨u, v, huv, hnuv⟩ := hex
    have hα : Δᶜ.indepNum = 2 :=
      le_antisymm (indepNum_compl_le_two_of_four_le_egirth hg) (two_le_indepNum_of_not_adj huv hnuv)
    by_cases hcard4 : Fintype.card V ≤ 4
    · exact exists_isZeroCriticalExponent_edgeIdeal_pow_of_hasDominatingTriangle
        (hasDominatingTriangle_of_card_le_four_not_isBipartite hcard4 hconn hnbip) (by omega)
    · by_cases hcard5 : Fintype.card V = 5
      · exact exists_isZeroCriticalExponent_of_card_four_or_five_not_bipartite hconn hα
          (by omega) (by omega) hnbip hn
      · obtain ⟨a, ha⟩ := exists_isZeroCriticalExponent_of_six_le_card (K := K) hconn hα
          (by omega) hn
        have hfin := MvPolynomial.finite_isZeroCriticalExponent
          ((Δᶜ.edgeIdeal_isMonomialIdeal (R := K)).pow n)
        obtain ⟨amax, hamax, hmax⟩ := Finset.exists_max_image hfin.toFinset
          (fun a ↦ a.sum (fun _ c ↦ c)) (hfin.toFinset_nonempty.mpr ⟨a, ha⟩)
        rw [Set.Finite.mem_toFinset] at hamax
        have hext := extremal_sum_eq_two_mul_sub_one_or_two_mul hα.le hamax
          fun b hb ↦ hmax b (hfin.mem_toFinset.mpr hb)
        have hle := sum_le_two_mul_sub_one_of_not_hasNonAdjacentOddCycles hg hnot
          (stanleyReisnerIdeal_oneDimComplex_eq_edgeIdeal_compl_of_four_le_egirth K hg ▸ hamax)
        refine ⟨amax, hamax, ?_⟩
        rcases hext with h | h <;> omega

/-- **Theorem 2.12(3) critical-exponent bridge (sharp repaired version, `5 ≤ |V|`)**: if
`4 ≤ Δ.egirth`, `Δᶜ.Connected`, `5 ≤ Fintype.card V`, `¬ HasNonAdjacentOddCycles Δᶜ`, and
`3 ≤ n`, then `(I_Δ)^n` admits a `0`-th critical exponent of degree `2 * n - 1` and none of
larger degree. -/
theorem theorem212_two_mul_sub_one_of_five_le_card {V K : Type*} [Fintype V] [CommRing K]
    [IsReduced K] [Nontrivial K] {Δ : SimpleGraph V} (hg : 4 ≤ Δ.egirth)
    (hconn : Δᶜ.Connected) (hcard : 5 ≤ Fintype.card V)
    (hnot : ¬ HasNonAdjacentOddCycles Δᶜ) {n : ℕ} (hn : 3 ≤ n) :
    (∃ a : V →₀ ℕ,
      IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) a ∧
        a.sum (fun _ c ↦ c) = 2 * n - 1) ∧
    (∀ b : V →₀ ℕ, IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) b →
      b.sum (fun _ c ↦ c) ≤ 2 * n - 1) := by
  have hnbip : ¬ Δᶜ.IsBipartite := by
    by_cases htop : Δᶜ = ⊤
    · exact not_isBipartite_of_hasDominatingTriangle
        (htop ▸ hasDominatingTriangle_of_top_three_le_card (by omega))
    · have hex : ∃ u v : V, u ≠ v ∧ ¬ Δᶜ.Adj u v := by
        by_contra h; push Not at h
        exact htop (by ext a b; exact ⟨fun hab ↦ hab.ne, fun hab ↦ h a b hab⟩)
      obtain ⟨u, v, huv, hnuv⟩ := hex
      have hα : Δᶜ.indepNum = 2 :=
        le_antisymm (indepNum_compl_le_two_of_four_le_egirth hg)
          (two_le_indepNum_of_not_adj huv hnuv)
      by_cases h5 : Fintype.card V = 5
      · rcases card_eq_five_indepNum_two_classification h5 hconn hα with h | hdom | h
        · obtain ⟨e⟩ := h
          exact fun hb ↦ not_isBipartite_cycleGraph_five ((isBipartite_of_iso e).mp hb)
        · exact not_isBipartite_of_hasDominatingTriangle hdom
        · obtain ⟨e⟩ := h
          exact fun hb ↦ not_isBipartite_graphPawTail ((isBipartite_of_iso e).mp hb)
      · obtain ⟨a, b, c, hab, hbc, hac⟩ :=
          exists_triangle_of_indepNum_le_two_of_six_le_card hα.le (by omega)
        exact fun hb ↦ (by decide : ¬ Even 3)
          (isBipartite_iff_forall_walk_even.mp hb a
            (Walk.cons hab (Walk.cons hbc (Walk.cons hac.symm .nil))))
  exact theorem212_two_mul_sub_one_of_not_bipartite hg hconn hnbip hnot hn

private def graphP3IsoCompl : graphP3 ≃g graphP3ᶜ where
  toFun | 0 => 2 | 1 => 0 | 2 => 3 | 3 => 1
  invFun | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' {a b} := by fin_cases a <;> fin_cases b <;> decide

/-- **Erratum witness 1 for Theorem 2.12(3)**: `Δ = graphP3` has no isolated vertices,
`4 ≤ Δ.egirth`, `Δᶜ.Connected`, `¬ HasNonAdjacentOddCycles Δᶜ`, yet `(I_Δ)^n` admits no `0`-th
critical exponents for any `n`. -/
theorem theorem212_counterexample_graphP3 {K : Type*} [CommRing K] [IsReduced K] [Nontrivial K] :
    (∀ v : Fin 4, ∃ w, graphP3.Adj v w) ∧ 4 ≤ graphP3.egirth ∧ graphP3ᶜ.Connected ∧
      ¬ HasNonAdjacentOddCycles graphP3ᶜ ∧
      ∀ n a, ¬ IsZeroCriticalExponent ((graphP3.oneDimComplex.stanleyReisnerIdeal K) ^ n) a := by
  have hg : 4 ≤ graphP3.egirth := by rw [graphP3_egirth]; exact le_top
  refine ⟨by decide, hg, ?_, not_hasNonAdjacentOddCycles_of_card_le_five (by simp), fun n a ha ↦ ?_⟩
  · refine ⟨fun u v ↦ ?_⟩
    obtain ⟨p⟩ := graphP3_connected (graphP3IsoCompl.symm u) (graphP3IsoCompl.symm v)
    exact ⟨(p.map graphP3IsoCompl.toEmbedding).copy (graphP3IsoCompl.apply_symm_apply u)
      (graphP3IsoCompl.apply_symm_apply v)⟩
  · rw [stanleyReisnerIdeal_oneDimComplex_eq_edgeIdeal_compl_of_four_le_egirth K hg] at ha
    exact (not_isZeroCriticalExponent_C4_or_P3_pow (K := K) n).2 (a.mapDomain graphP3IsoCompl.symm)
      ((isZeroCriticalExponent_edgeIdeal_pow_of_iso graphP3IsoCompl.symm n a).mp ha)

/-- **Erratum witness 2 for Theorem 2.12(3)**: `Δ = (cycleGraph 4)ᶜ` has no isolated vertices,
`4 ≤ Δ.egirth`, `Δᶜ.Connected`, `¬ HasNonAdjacentOddCycles Δᶜ`, yet `(I_Δ)^n` admits no `0`-th
critical exponents for any `n`. -/
theorem theorem212_counterexample_compl_C4 {K : Type*} [CommRing K] [IsReduced K] [Nontrivial K] :
    (∀ v : Fin 4, ∃ w, (cycleGraph 4)ᶜ.Adj v w) ∧ 4 ≤ (cycleGraph 4)ᶜ.egirth ∧
      ((cycleGraph 4)ᶜ)ᶜ.Connected ∧ ¬ HasNonAdjacentOddCycles ((cycleGraph 4)ᶜ)ᶜ ∧
      ∀ n a, ¬ IsZeroCriticalExponent
        (((cycleGraph 4)ᶜ.oneDimComplex.stanleyReisnerIdeal K) ^ n) a := by
  have hg : 4 ≤ (cycleGraph 4)ᶜ.egirth :=
    four_le_egirth_of_cliqueFree_three (cliqueFree_three_of_forall <| by decide)
  have hcc : ((cycleGraph 4)ᶜ)ᶜ = cycleGraph 4 := compl_compl _
  have hconn4 : (cycleGraph 4).Connected := connected_of_base_reach 0 fun v ↦ by
    fin_cases v <;> first
      | exact Reachable.rfl
      | exact Adj.reachable (by decide)
      | exact (Adj.reachable (v := (1 : Fin 4)) (by decide)).trans (Adj.reachable (by decide))
  refine ⟨by decide, hg, hcc.symm ▸ hconn4, not_hasNonAdjacentOddCycles_of_card_le_five (by simp),
    fun n a ha ↦ ?_⟩
  rw [stanleyReisnerIdeal_oneDimComplex_eq_edgeIdeal_compl_of_four_le_egirth K hg, hcc] at ha
  exact (not_isZeroCriticalExponent_C4_or_P3_pow (K := K) n).1 a ha

end Theorem212Bridge

end Papers.arxiv_2112_04844
