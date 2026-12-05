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

public import Papers.arxiv_2112_04844.LocalCohomology
public import Papers.arxiv_2112_04844.Section2Bounds
public import Papers.arxiv_2112_04844.Section2Critical
import Papers.arxiv_2112_04844.OneDimPowerIdeal

/-!
# Section 2 Main Theorems: $a_0$-Invariants When $\mathrm{girth}(\Delta) \ge 4$

Formalizes every Section 2 result and the girth-$\ge 4$ cases (3)–(4) of the Introduction
Proposition of Chu–Lu (`arXiv:2112.04844`, `main.tex` lines
305–318 and 395–627) under standard Lean axioms, stating both `aZeroInvariant` and
`(MvPolynomial.idealOfVars V K).depth` characterizations:

* Lemma 2.1 (`\label{connectedness}`): `lemma_2_1_odd_walk`.
* Proposition 2.2 (`\label{squarefree}`): `prop_2_2_monomialOrder_lt`,
  `prop_2_2_goodDecomposition_squarefree`.
* Proposition 2.3 (`\label{three}`): `prop_2_3_aZeroInvariant_le_one`,
  `prop_2_3_aZeroInvariant_mem_of_indepNum_le_two`, `prop_2_3_aZeroInvariant_mem`,
  `prop_2_3_aZeroInvariant_sq`.
* Example 2.4 (`\label{disconnected}`): `example_2_4_disconnected`.
* Lemma 2.5 (`\label{G1G2}`): `lemma_2_5_depth_eq_zero`.
* Example 2.6: `example_2_6_card_four_or_five`.
* Proposition 2.7: `prop_2_7_one`, `prop_2_7_two`.
* Repaired Proposition 2.8 (`\label{cycle}`) & Corollary 2.9: `prop_2_8_repaired`,
  `cor_2_9_repaired`, `cor_2_9_repaired_dichotomy`.
* Proposition 2.10 (`\label{2n}`) & Example 2.11 (`\label{G3G4G5}`):
  `example_2_11_hasNonAdjacentOddCycles_iff`, `example_2_11_graphG3_hasNonAdjacentOddCycles`,
  `prop_2_10_aZeroInvariant_eq_two_mul`.
* Theorem 2.12 (1), (2), repaired (3) & repaired Intro Prop (3)–(4): `theorem_2_12_one`,
  `theorem_2_12_two_tfae`, `theorem_2_12_two_iff`, `intro_prop_3_repaired`,
  `theorem_2_12_three_repaired_not_bipartite`, `theorem_2_12_three_repaired_five_le_card`,
  `intro_prop_4_repaired_not_bipartite`, `intro_prop_4_repaired_five_le_card`.
-/

public section

namespace Papers.arxiv_2112_04844

open MvPolynomial SimpleGraph

section Helpers

private lemma isMonomialIdeal_edgeIdeal_pow {V R : Type*} [CommSemiring R]
    (G : SimpleGraph V) (n : ℕ) : MvPolynomial.IsMonomialIdeal ((G.edgeIdeal R) ^ n) :=
  (G.edgeIdeal_isMonomialIdeal (R := R)).pow n

private lemma isMonomialIdeal_oneDim_pow {V R : Type*} [CommSemiring R]
    (Δ : SimpleGraph V) (n : ℕ) :
    MvPolynomial.IsMonomialIdeal ((Δ.oneDimComplex.stanleyReisnerIdeal R) ^ n) :=
  (isMonomialIdeal_oneDim (R := R) Δ).pow n

private lemma sum_cast_eq {V : Type*} (a : V →₀ ℕ) :
    (a.sum fun _ k ↦ (k : ℤ)) = ((a.sum fun _ k ↦ k : ℕ) : ℤ) := by
  simp [Finsupp.sum, Nat.cast_sum]

private lemma aZeroInvariant_eq_coe_nat_of {V K : Type*} [Fintype V] [Field K]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) {d : ℕ}
    (hex : ∃ a : V →₀ ℕ, IsZeroCriticalExponent I a ∧ a.sum (fun _ c ↦ c) = d)
    (hle : ∀ b : V →₀ ℕ, IsZeroCriticalExponent I b → b.sum (fun _ c ↦ c) ≤ d) :
    aZeroInvariant K I = ((d : ℤ) : WithBot ℤ) := by
  refine (aZeroInvariant_eq_coe_iff hI (d : ℤ)).mpr ⟨?_, fun b hb ↦ ?_⟩
  · obtain ⟨a, ha, had⟩ := hex
    refine ⟨a, ha, ?_⟩
    rw [sum_cast_eq]
    exact congrArg Nat.cast had
  · rw [sum_cast_eq]
    exact Nat.cast_le.mpr (hle b hb)

private def complEmbedding {V₁ V₂ : Type*} {H : SimpleGraph V₁} {G : SimpleGraph V₂}
    (e : H ↪g G) : Hᶜ ↪g Gᶜ where
  toFun := e
  inj' := e.injective
  map_rel_iff' := by
    intro a b
    simp [SimpleGraph.compl_adj, e.map_rel_iff, e.injective.eq_iff]

private lemma nonempty_embedding_compl_iff {V₁ V₂ : Type*} (H : SimpleGraph V₁)
    (G : SimpleGraph V₂) : Nonempty (H ↪g Gᶜ) ↔ Nonempty (Hᶜ ↪g G) :=
  ⟨fun ⟨e⟩ ↦ ⟨by simpa only [compl_compl] using complEmbedding e⟩,
    fun ⟨e⟩ ↦ ⟨by simpa only [compl_compl] using complEmbedding e⟩⟩

private lemma not_embedding_triangle_of_four_le_egirth {V : Type*} {Δ : SimpleGraph V}
    (hg : 4 ≤ Δ.egirth) : ¬ Nonempty ((⊤ : SimpleGraph (Fin 3)) ↪g Δ) := by
  rintro ⟨e⟩
  have h01 : Δ.Adj (e 0) (e 1) := e.map_rel_iff.mpr (by decide)
  have h12 : Δ.Adj (e 1) (e 2) := e.map_rel_iff.mpr (by decide)
  have h20 : Δ.Adj (e 2) (e 0) := e.map_rel_iff.mpr (by decide)
  have hc : (Walk.cons h01 (Walk.cons h12 (Walk.cons h20 .nil))).IsCycle :=
    ⟨⟨by simp [h01.ne, h12.ne, h20.ne, h01.ne.symm, h20.ne.symm], by simp⟩,
      by simp [h12.ne, h20.ne, h01.ne.symm]⟩
  have hle : Δ.egirth ≤ 3 := by simpa using hc.egirth_le_length
  exact absurd (le_trans hg hle) (by decide)

end Helpers

section Lemma21AndProp22

-- Lemma 2.1 (`\label{connectedness}`).
/-- If a product of edges and another monomial `v` lies in `I(G) ^ (es.card + 1)`, there is an
odd walk in `G` whose endpoints' product divides `v` and whose even-indexed edges lie in `es`. -/
theorem lemma_2_1_odd_walk {V K : Type*} [Field K] {G : SimpleGraph V}
    {es : Multiset (Sym2 V)} (hes : ∀ e ∈ es, e ∈ G.edgeSet) {v : V →₀ ℕ}
    (hmem : MvPolynomial.monomial (SimpleGraph.edgeMultisetExponent es + v) (1 : K) ∈
      (G.edgeIdeal K) ^ (es.card + 1)) :
    ∃ (w y : V) (p : G.Walk w y),
      Finsupp.single w 1 + Finsupp.single y 1 ≤ v ∧ Odd p.length ∧ p.evenEdges ≤ es :=
  SimpleGraph.exists_odd_walk_of_edge_mul_mem_edgeIdeal_pow hes hmem

-- Proposition 2.2 (`\label{squarefree}`), order bound.
/-- Any `0`-th critical exponent of `I(G) ^ n` has `I(G)`-monomial order strictly less than `n`. -/
theorem prop_2_2_monomialOrder_lt {V K : Type*} [Field K] {G : SimpleGraph V} {n : ℕ}
    {a : V →₀ ℕ} (ha : MvPolynomial.IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) a) :
    MvPolynomial.monomialOrder (G.edgeIdeal K) a < n :=
  MvPolynomial.monomialOrder_lt_of_isZeroCriticalExponent
    (G.edgeIdeal_isMonomialIdeal (R := K)) (G.edgeIdeal_le_idealOfVars_self (R := K)) ha

-- Proposition 2.2 (`\label{squarefree}`), squarefree remainder.
/-- In any good decomposition `a = b + c` of a `0`-th critical exponent `a` of `I(G) ^ n` with
respect to `I(G)`, the monomial order is `< n`, `c` is squarefree, and `c.support` is an
independent set of `G`. -/
theorem prop_2_2_goodDecomposition_squarefree {V K : Type*} [Field K] {G : SimpleGraph V}
    {n : ℕ} {a b c : V →₀ ℕ} (ha : MvPolynomial.IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) a)
    (hgood : MvPolynomial.IsGoodDecomposition (G.edgeIdeal K) a b c) :
    MvPolynomial.monomialOrder (G.edgeIdeal K) a < n ∧
      (∀ v : V, c v ≤ 1) ∧ G.IsIndepSet (c.support : Set V) :=
  SimpleGraph.isSquarefree_of_isGoodDecomposition_isZeroCriticalExponent ha hgood

end Lemma21AndProp22

section Prop23

-- Proposition 2.3 (`\label{three}`), low powers `n ≤ 1`.
/-- For `n ≤ 1` and `[Nonempty V]`, `(I_Δ) ^ n` has `aZeroInvariant = ⊥` and positive depth. -/
theorem prop_2_3_aZeroInvariant_le_one {V K : Type*} [Fintype V] [Nonempty V] [Field K]
    {Δ : SimpleGraph V} (hg : 4 ≤ Δ.egirth) {n : ℕ} (hn : n ≤ 1) :
    aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) = ⊥ ∧
      (0 : ℕ∞) < (MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K)
          (MvPolynomial V K ⧸ (Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n)) := by
  have hbot : aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) = ⊥ := by
    rw [aZeroInvariant_eq_bot_iff (isMonomialIdeal_oneDim_pow Δ n),
      stanleyReisnerIdeal_oneDimComplex_eq_edgeIdeal_compl_of_four_le_egirth K hg]
    exact fun a ↦ not_isZeroCriticalExponent_edgeIdeal_pow_of_le_one Δᶜ hn a
  exact ⟨hbot, (aZeroInvariant_eq_bot_iff_zero_lt_depth (isMonomialIdeal_oneDim_pow Δ n)).mp hbot⟩

-- Proposition 2.3 (`\label{three}`), edge-ideal formulation for `G.indepNum ≤ 2`.
/-- If `G.indepNum ≤ 2` on a nonempty finite vertex set, then
`aZeroInvariant K ((G.edgeIdeal K) ^ n)` belongs to `{⊥, 2 * n - 1, 2 * n}`. -/
theorem prop_2_3_aZeroInvariant_mem_of_indepNum_le_two {V K : Type*} [Fintype V] [Nonempty V]
    [Field K] {G : SimpleGraph V} (hα : G.indepNum ≤ 2) (n : ℕ) :
    aZeroInvariant K ((G.edgeIdeal K) ^ n) = ⊥ ∨
      aZeroInvariant K ((G.edgeIdeal K) ^ n) = ((2 * (n : ℤ) - 1 : ℤ) : WithBot ℤ) ∨
      aZeroInvariant K ((G.edgeIdeal K) ^ n) = ((2 * (n : ℤ) : ℤ) : WithBot ℤ) := by
  by_cases hbot : aZeroInvariant K ((G.edgeIdeal K) ^ n) = ⊥
  · exact Or.inl hbot
  · obtain ⟨a, ha, ha_eq⟩ :=
      exists_isExtremalZeroCriticalExponent_of_ne_bot (isMonomialIdeal_edgeIdeal_pow G n) hbot
    rw [isExtremalZeroCriticalExponent_def] at ha
    have hn_ge2 : 2 ≤ n := by
      by_contra hlt
      exact not_isZeroCriticalExponent_edgeIdeal_pow_of_le_one G (by omega) a ha.1
    rcases extremal_sum_eq_two_mul_sub_one_or_two_mul (K := K) (n := n) hα ha.1 ha.2 with
        h1 | h2
    · refine Or.inr (Or.inl ?_)
      rw [ha_eq, sum_cast_eq, h1]
      congr 1; omega
    · refine Or.inr (Or.inr ?_)
      rw [ha_eq, sum_cast_eq, h2]
      push_cast; rfl

-- Proposition 2.3 (`\label{three}`).
/-- If `4 ≤ Δ.egirth` on a nonempty finite vertex set, then
`aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n)` belongs to
`{⊥, 2 * n - 1, 2 * n}`. -/
theorem prop_2_3_aZeroInvariant_mem {V K : Type*} [Fintype V] [Nonempty V] [Field K]
    {Δ : SimpleGraph V} (hg : 4 ≤ Δ.egirth) (n : ℕ) :
    aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) = ⊥ ∨
      aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) =
        ((2 * (n : ℤ) - 1 : ℤ) : WithBot ℤ) ∨
      aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) =
        ((2 * (n : ℤ) : ℤ) : WithBot ℤ) := by
  rw [stanleyReisnerIdeal_oneDimComplex_eq_edgeIdeal_compl_of_four_le_egirth K hg]
  exact prop_2_3_aZeroInvariant_mem_of_indepNum_le_two
    (indepNum_compl_le_two_of_four_le_egirth hg) n

-- Proposition 2.3 (`\label{three}`), sharper `n = 2` case.
/-- When `4 ≤ Δ.egirth` on a nonempty finite vertex set, at `n = 2` we have
`aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) ∈ {⊥, 3}` and `≤ 4`. -/
theorem prop_2_3_aZeroInvariant_sq {V K : Type*} [Fintype V] [Nonempty V] [Field K]
    {Δ : SimpleGraph V} (hg : 4 ≤ Δ.egirth) :
    (aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) = ⊥ ∨
      aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) = (3 : WithBot ℤ)) ∧
      aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) ≤ (4 : WithBot ℤ) := by
  have hmem := prop_2_3_aZeroInvariant_mem (K := K) hg 2
  have hle4 :
      aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) ≤ (4 : WithBot ℤ) := by
    rcases hmem with h | h | h
    · simp [h]
    · rw [h]; exact WithBot.coe_le_coe.mpr (by decide)
    · rw [h]; exact WithBot.coe_le_coe.mpr (by decide)
  refine ⟨?_, hle4⟩
  by_cases hbot : aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) = ⊥
  · exact Or.inl hbot
  · obtain ⟨a, ha⟩ := (aZeroInvariant_ne_bot_iff (isMonomialIdeal_oneDim_pow Δ 2)).mp hbot
    have hsq := theorem212_sq_critical_iff (K := K) hg
    have hdeg3 : ∀ b : V →₀ ℕ,
        IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) b →
          b.sum (fun _ c ↦ c) = 3 := hsq.2.2
    exact Or.inr (aZeroInvariant_eq_coe_nat_of (isMonomialIdeal_oneDim_pow Δ 2)
      ⟨a, ha, hdeg3 a ha⟩ (fun b hb ↦ (hdeg3 b hb).le))

end Prop23

section Example24

-- Example 2.4 (`\label{disconnected}`).
/-- A disconnected graph `G` with `G.indepNum = 2` is isomorphic to `K_s ⊕g K_t` (`1 ≤ s, t`):
when `s ≤ 2 ∨ t ≤ 2`, `aZeroInvariant = ⊥` and depth is positive for all `n`; when `3 ≤ s` and
`3 ≤ t`, `aZeroInvariant = ⊥` (positive depth) for `n ≤ 2` and `aZeroInvariant = 2 * n` (depth `0`)
for `3 ≤ n`. -/
theorem example_2_4_disconnected {V K : Type*} [Fintype V] [Field K] {G : SimpleGraph V}
    (hdisc : ¬ G.Connected) (hα : G.indepNum = 2) :
    ∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin s)) ⊕g (⊤ : SimpleGraph (Fin t))) ∧
      (s ≤ 2 ∨ t ≤ 2 → ∀ n : ℕ,
        aZeroInvariant K ((G.edgeIdeal K) ^ n) = ⊥ ∧
          (0 : ℕ∞) < (MvPolynomial.idealOfVars V K).depth
            (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ (G.edgeIdeal K) ^ n))) ∧
      (3 ≤ s → 3 ≤ t → ∀ n : ℕ,
        (n ≤ 2 →
          aZeroInvariant K ((G.edgeIdeal K) ^ n) = ⊥ ∧
            (0 : ℕ∞) < (MvPolynomial.idealOfVars V K).depth
              (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ (G.edgeIdeal K) ^ n))) ∧
        (3 ≤ n →
          aZeroInvariant K ((G.edgeIdeal K) ^ n) = ((2 * (n : ℤ) : ℤ) : WithBot ℤ) ∧
            (MvPolynomial.idealOfVars V K).depth
              (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ (G.edgeIdeal K) ^ n)) = 0)) := by
  obtain ⟨s, t, hs, ht, he, hle2, hge3⟩ :=
    disconnected_indepNum_eq_two_critical_dichotomy (K := K) hdisc hα
  refine ⟨s, t, hs, ht, he, fun hst n ↦ ?_, fun hs3 ht3 n ↦ ⟨fun hn2 ↦ ?_, fun hn3 ↦ ?_⟩⟩
  · have hbot : aZeroInvariant K ((G.edgeIdeal K) ^ n) = ⊥ :=
      (aZeroInvariant_eq_bot_iff (isMonomialIdeal_edgeIdeal_pow G n)).mpr (hle2 hst n)
    exact ⟨hbot, (aZeroInvariant_eq_bot_iff_zero_lt_depth
      (isMonomialIdeal_edgeIdeal_pow G n)).mp hbot⟩
  · have hbot : aZeroInvariant K ((G.edgeIdeal K) ^ n) = ⊥ :=
      (aZeroInvariant_eq_bot_iff (isMonomialIdeal_edgeIdeal_pow G n)).mpr ((hge3 hs3 ht3 n).1 hn2)
    exact ⟨hbot, (aZeroInvariant_eq_bot_iff_zero_lt_depth
      (isMonomialIdeal_edgeIdeal_pow G n)).mp hbot⟩
  · obtain ⟨hex, hup⟩ := (hge3 hs3 ht3 n).2 hn3
    have ha : aZeroInvariant K ((G.edgeIdeal K) ^ n) = ((2 * (n : ℤ) : ℤ) : WithBot ℤ) := by
      simpa using aZeroInvariant_eq_coe_nat_of (isMonomialIdeal_edgeIdeal_pow G n) hex hup
    have hne : aZeroInvariant K ((G.edgeIdeal K) ^ n) ≠ ⊥ := by
      rw [ha]; exact WithBot.coe_ne_bot
    exact ⟨ha, (aZeroInvariant_ne_bot_iff_depth_eq_zero
      (isMonomialIdeal_edgeIdeal_pow G n)).mp hne⟩

end Example24

section Lemma25AndExample26AndProp27

-- Lemma 2.5 (`\label{G1G2}`).
/-- If `G.indepNum ≤ 2` and `G` contains an induced `\mathbb{G}_1` or `\mathbb{G}_2`, then for
`3 ≤ n`, `depth(S / I(G) ^ n) = 0` and `aZeroInvariant ≠ ⊥`. -/
theorem lemma_2_5_depth_eq_zero {V K : Type*} [Fintype V] [Field K] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 2)
    (hemb : Nonempty (graphG1 ↪g G) ∨ Nonempty (graphG2 ↪g G)) {n : ℕ} (hn : 3 ≤ n) :
    (MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ (G.edgeIdeal K) ^ n)) = 0 ∧
      aZeroInvariant K ((G.edgeIdeal K) ^ n) ≠ ⊥ := by
  obtain ⟨a, ha, _⟩ := exists_isZeroCriticalExponent_of_embedding_G1_or_G2 (K := K) hα hn hemb
  have hne : aZeroInvariant K ((G.edgeIdeal K) ^ n) ≠ ⊥ :=
    (aZeroInvariant_ne_bot_iff (isMonomialIdeal_edgeIdeal_pow G n)).mpr ⟨a, ha⟩
  exact ⟨(aZeroInvariant_ne_bot_iff_depth_eq_zero (isMonomialIdeal_edgeIdeal_pow G n)).mp hne, hne⟩

-- Example 2.6.
/-- Dichotomy for connected `G` with `G.indepNum = 2` and `|V| ∈ {4, 5}`: `aZeroInvariant ≤ 2n - 1`,
at `n = 2` vanishing is governed by `HasDominatingTriangle`, and for `3 ≤ n` vanishing is
equivalent to `IsBipartite` (equivalently `G ≃g P_3` or `G ≃g C_4`). -/
theorem example_2_6_card_four_or_five {V K : Type*} [Fintype V] [Field K] {G : SimpleGraph V}
    (hcard : Fintype.card V = 4 ∨ Fintype.card V = 5) (hconn : G.Connected)
    (hα : G.indepNum = 2) :
    (∀ n : ℕ, 1 ≤ n →
      aZeroInvariant K ((G.edgeIdeal K) ^ n) ≤ ((2 * (n : ℤ) - 1 : ℤ) : WithBot ℤ)) ∧
    (∀ n : ℕ, n ≤ 1 →
      aZeroInvariant K ((G.edgeIdeal K) ^ n) = ⊥ ∧
        (0 : ℕ∞) < (MvPolynomial.idealOfVars V K).depth
          (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ (G.edgeIdeal K) ^ n))) ∧
    (((MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ (G.edgeIdeal K) ^ 2)) = 0 ↔
      aZeroInvariant K ((G.edgeIdeal K) ^ 2) = (3 : WithBot ℤ)) ∧
      (aZeroInvariant K ((G.edgeIdeal K) ^ 2) = (3 : WithBot ℤ) ↔ G.HasDominatingTriangle) ∧
      ((0 : ℕ∞) < (MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ (G.edgeIdeal K) ^ 2)) ↔
        aZeroInvariant K ((G.edgeIdeal K) ^ 2) = ⊥) ∧
      (aZeroInvariant K ((G.edgeIdeal K) ^ 2) = ⊥ ↔ ¬ G.HasDominatingTriangle)) ∧
    (∀ n : ℕ, 3 ≤ n →
      ((MvPolynomial.idealOfVars V K).depth
          (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ (G.edgeIdeal K) ^ n)) = 0 ↔
        aZeroInvariant K ((G.edgeIdeal K) ^ n) = ((2 * (n : ℤ) - 1 : ℤ) : WithBot ℤ)) ∧
      (aZeroInvariant K ((G.edgeIdeal K) ^ n) = ((2 * (n : ℤ) - 1 : ℤ) : WithBot ℤ) ↔
        ¬ (Nonempty (G ≃g graphP3) ∨ Nonempty (G ≃g cycleGraph 4))) ∧
      (aZeroInvariant K ((G.edgeIdeal K) ^ n) = ((2 * (n : ℤ) - 1 : ℤ) : WithBot ℤ) ↔
        ¬ G.IsBipartite) ∧
      ((0 : ℕ∞) < (MvPolynomial.idealOfVars V K).depth
          (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ (G.edgeIdeal K) ^ n)) ↔
        aZeroInvariant K ((G.edgeIdeal K) ^ n) = ⊥) ∧
      (aZeroInvariant K ((G.edgeIdeal K) ^ n) = ⊥ ↔ G.IsBipartite)) := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨hle_all, hdeg2, hsq_dom, hge3⟩ :=
    card_four_or_five_connected_indepNum_eq_two_critical_dichotomy (K := K)
      hconn hα (by omega) (by omega)
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, ?_, fun n hn ↦ ?_⟩
  · refine aZeroInvariant_le_of_forall (isMonomialIdeal_edgeIdeal_pow G n) _ fun b hb ↦ ?_
    have hnat := hle_all n b hb
    rw [sum_cast_eq]
    omega
  · have hbot : aZeroInvariant K ((G.edgeIdeal K) ^ n) = ⊥ :=
      (aZeroInvariant_eq_bot_iff (isMonomialIdeal_edgeIdeal_pow G n)).mpr
        (not_isZeroCriticalExponent_edgeIdeal_pow_of_le_one G hn)
    exact ⟨hbot, (aZeroInvariant_eq_bot_iff_zero_lt_depth
      (isMonomialIdeal_edgeIdeal_pow G n)).mp hbot⟩
  · have hd0 : (MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ (G.edgeIdeal K) ^ 2)) = 0 ↔
        G.HasDominatingTriangle := by
      rw [← aZeroInvariant_ne_bot_iff_depth_eq_zero (isMonomialIdeal_edgeIdeal_pow G 2),
        aZeroInvariant_ne_bot_iff (isMonomialIdeal_edgeIdeal_pow G 2), hsq_dom]
    have ha3 : aZeroInvariant K ((G.edgeIdeal K) ^ 2) = (3 : WithBot ℤ) ↔
        G.HasDominatingTriangle := by
      constructor
      · intro heq
        have hne : aZeroInvariant K ((G.edgeIdeal K) ^ 2) ≠ ⊥ := by
          rw [heq]; exact WithBot.coe_ne_bot
        exact hsq_dom.mp ((aZeroInvariant_ne_bot_iff (isMonomialIdeal_edgeIdeal_pow G 2)).mp hne)
      · intro hdom
        obtain ⟨a, ha⟩ := hsq_dom.mpr hdom
        exact aZeroInvariant_eq_coe_nat_of (isMonomialIdeal_edgeIdeal_pow G 2)
          ⟨a, ha, hdeg2 a ha⟩ (fun b hb ↦ (hdeg2 b hb).le)
    have hpos : (0 : ℕ∞) < (MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ (G.edgeIdeal K) ^ 2)) ↔
        aZeroInvariant K ((G.edgeIdeal K) ^ 2) = ⊥ :=
      (aZeroInvariant_eq_bot_iff_zero_lt_depth (isMonomialIdeal_edgeIdeal_pow G 2)).symm
    have hbot : aZeroInvariant K ((G.edgeIdeal K) ^ 2) = ⊥ ↔ ¬ G.HasDominatingTriangle := by
      rw [aZeroInvariant_eq_bot_iff (isMonomialIdeal_edgeIdeal_pow G 2), ← not_exists, hsq_dom]
    exact ⟨hd0.trans ha3.symm, ha3, hpos, hbot⟩
  · obtain ⟨hiso, hbip, hex_nbip⟩ := hge3 n hn
    have h_eq : aZeroInvariant K ((G.edgeIdeal K) ^ n) = ((2 * (n : ℤ) - 1 : ℤ) : WithBot ℤ) ↔
        ¬ G.IsBipartite := by
      constructor
      · intro heq
        have hne : aZeroInvariant K ((G.edgeIdeal K) ^ n) ≠ ⊥ := by
          rw [heq]; exact WithBot.coe_ne_bot
        exact hbip.mp ((aZeroInvariant_ne_bot_iff (isMonomialIdeal_edgeIdeal_pow G n)).mp hne)
      · intro hnb
        obtain ⟨a, ha, hadeg⟩ := hex_nbip hnb
        have hcast : (((2 * n - 1 : ℕ) : ℤ) : WithBot ℤ) =
            ((2 * (n : ℤ) - 1 : ℤ) : WithBot ℤ) := by
          congr 1; omega
        rw [← hcast]
        exact aZeroInvariant_eq_coe_nat_of (isMonomialIdeal_edgeIdeal_pow G n)
          ⟨a, ha, hadeg⟩ (hle_all n)
    have hd0 : (MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ (G.edgeIdeal K) ^ n)) = 0 ↔
        ¬ G.IsBipartite := by
      rw [← aZeroInvariant_ne_bot_iff_depth_eq_zero (isMonomialIdeal_edgeIdeal_pow G n),
        aZeroInvariant_ne_bot_iff (isMonomialIdeal_edgeIdeal_pow G n), hbip]
    have hpos : (0 : ℕ∞) < (MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ (G.edgeIdeal K) ^ n)) ↔
        aZeroInvariant K ((G.edgeIdeal K) ^ n) = ⊥ :=
      (aZeroInvariant_eq_bot_iff_zero_lt_depth (isMonomialIdeal_edgeIdeal_pow G n)).symm
    have hbot : aZeroInvariant K ((G.edgeIdeal K) ^ n) = ⊥ ↔ G.IsBipartite := by
      rw [aZeroInvariant_eq_bot_iff (isMonomialIdeal_edgeIdeal_pow G n), ← not_exists, hbip,
        not_not]
    exact ⟨hd0.trans h_eq.symm, h_eq.trans (hbip.symm.trans hiso), h_eq, hpos, hbot⟩

-- Proposition 2.7(1).
/-- If `G` is connected with `G.indepNum = 2` and `6 ≤ |V|`, then for `3 ≤ n`,
`depth(S / I(G) ^ n) = 0` and `aZeroInvariant ≠ ⊥`. -/
theorem prop_2_7_one {V K : Type*} [Fintype V] [Field K] {G : SimpleGraph V}
    (hconn : G.Connected) (hα : G.indepNum = 2) (hcard : 6 ≤ Fintype.card V) {n : ℕ}
    (hn : 3 ≤ n) :
    (MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ (G.edgeIdeal K) ^ n)) = 0 ∧
      aZeroInvariant K ((G.edgeIdeal K) ^ n) ≠ ⊥ := by
  obtain ⟨a, ha⟩ := exists_isZeroCriticalExponent_of_six_le_card (K := K) hconn hα hcard hn
  have hne : aZeroInvariant K ((G.edgeIdeal K) ^ n) ≠ ⊥ :=
    (aZeroInvariant_ne_bot_iff (isMonomialIdeal_edgeIdeal_pow G n)).mpr ⟨a, ha⟩
  exact ⟨(aZeroInvariant_ne_bot_iff_depth_eq_zero (isMonomialIdeal_edgeIdeal_pow G n)).mp hne, hne⟩

-- Proposition 2.7(2).
/-- For any graph `G` on a nonempty finite vertex set at `n = 2`, `depth(S / I(G) ^ 2) = 0`,
`aZeroInvariant ≠ ⊥`, and `G.HasDominatingTriangle` are equivalent. -/
theorem prop_2_7_two {V K : Type*} [Fintype V] [Nonempty V] [Field K] (G : SimpleGraph V) :
    ((MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ (G.edgeIdeal K) ^ 2)) = 0 ↔
      aZeroInvariant K ((G.edgeIdeal K) ^ 2) ≠ ⊥) ∧
    (aZeroInvariant K ((G.edgeIdeal K) ^ 2) ≠ ⊥ ↔ G.HasDominatingTriangle) := by
  have h1 :=
    (aZeroInvariant_ne_bot_iff_depth_eq_zero (isMonomialIdeal_edgeIdeal_pow (R := K) G 2)).symm
  have h2 : aZeroInvariant K ((G.edgeIdeal K) ^ 2) ≠ ⊥ ↔ G.HasDominatingTriangle := by
    rw [aZeroInvariant_ne_bot_iff (isMonomialIdeal_edgeIdeal_pow G 2)]
    exact exists_isZeroCriticalExponent_sq_iff_hasDominatingTriangle (K := K) G
  exact ⟨h1, h2⟩

end Lemma25AndExample26AndProp27

section RepairedProp28AndCor29

-- Repaired Proposition 2.8 (`\label{cycle}`).
/-- Sharp repaired odd-cycle adjacency bound: if every pair of odd cycles `c₁, c₂` in `G` with
`c₁.length + c₂.length ≤ 2 * n` are adjacent, then in any good decomposition `a = m + r` of a
`0`-th critical exponent `a` of `I(G) ^ n`, `|r| ≤ 1` and `|a| ≤ 2 * n - 1`. -/
theorem prop_2_8_repaired {V K : Type*} [Field K] {G : SimpleGraph V} {n : ℕ}
    (hcyc : ∀ (u₁ : V) (c₁ : G.Walk u₁ u₁) (u₂ : V) (c₂ : G.Walk u₂ u₂),
      c₁.IsCycle → Odd c₁.length → c₂.IsCycle → Odd c₂.length →
        c₁.length + c₂.length ≤ 2 * n → AreAdjacentCycles c₁ c₂)
    {a m r : V →₀ ℕ} (ha : MvPolynomial.IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) a)
    (hgood : MvPolynomial.IsGoodDecomposition (G.edgeIdeal K) a m r) :
    r.sum (fun _ c ↦ c) ≤ 1 ∧ a.sum (fun _ c ↦ c) ≤ 2 * n - 1 :=
  ⟨sum_rem_le_one_of_forall_areAdjacentCycles hcyc ha hgood,
    sum_le_two_mul_sub_one_of_forall_areAdjacentCycles hcyc ha⟩

-- Repaired Corollary 2.9.
/-- Under the repaired cycle-adjacency hypothesis (`c₁.length + c₂.length ≤ 2 * n`),
`aZeroInvariant K ((G.edgeIdeal K) ^ n) ≤ 2 * n - 1` for `1 ≤ n`. -/
theorem cor_2_9_repaired {V K : Type*} [Fintype V] [Field K] {G : SimpleGraph V} {n : ℕ}
    (hn : 1 ≤ n)
    (hcyc : ∀ (u₁ : V) (c₁ : G.Walk u₁ u₁) (u₂ : V) (c₂ : G.Walk u₂ u₂),
      c₁.IsCycle → Odd c₁.length → c₂.IsCycle → Odd c₂.length →
        c₁.length + c₂.length ≤ 2 * n → AreAdjacentCycles c₁ c₂) :
    aZeroInvariant K ((G.edgeIdeal K) ^ n) ≤ ((2 * (n : ℤ) - 1 : ℤ) : WithBot ℤ) := by
  refine aZeroInvariant_le_of_forall (isMonomialIdeal_edgeIdeal_pow G n) _ fun a ha ↦ ?_
  have hle := sum_le_two_mul_sub_one_of_forall_areAdjacentCycles hcyc ha
  rw [sum_cast_eq]
  omega

/-- When additionally `[Nonempty V]` and `G.indepNum = 2`, the repaired cycle-adjacency condition
forces `aZeroInvariant K ((G.edgeIdeal K) ^ n) ∈ {⊥, 2 * n - 1}`. -/
theorem cor_2_9_repaired_dichotomy {V K : Type*} [Fintype V] [Nonempty V] [Field K]
    {G : SimpleGraph V} (hα : G.indepNum = 2) {n : ℕ} (hn : 1 ≤ n)
    (hcyc : ∀ (u₁ : V) (c₁ : G.Walk u₁ u₁) (u₂ : V) (c₂ : G.Walk u₂ u₂),
      c₁.IsCycle → Odd c₁.length → c₂.IsCycle → Odd c₂.length →
        c₁.length + c₂.length ≤ 2 * n → AreAdjacentCycles c₁ c₂) :
    aZeroInvariant K ((G.edgeIdeal K) ^ n) = ⊥ ∨
      aZeroInvariant K ((G.edgeIdeal K) ^ n) = ((2 * (n : ℤ) - 1 : ℤ) : WithBot ℤ) := by
  have hle := cor_2_9_repaired (K := K) hn hcyc
  rcases prop_2_3_aZeroInvariant_mem_of_indepNum_le_two (K := K) hα.le n with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    rw [h] at hle
    have hlt : (2 * (n : ℤ) - 1 : ℤ) < 2 * (n : ℤ) := by omega
    exact absurd hle (not_le.mpr (WithBot.coe_lt_coe.mpr hlt))

end RepairedProp28AndCor29

section Prop210AndExample211

-- Example 2.11 (`\label{G3G4G5}`).
/-- A connected graph `G` with `G.indepNum ≤ 2` contains two non-adjacent odd cycles if and only
if it contains an induced subgraph isomorphic to `\mathbb{G}_3`, `\mathbb{G}_4`, or
`\mathbb{G}_5`. -/
theorem example_2_11_hasNonAdjacentOddCycles_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hα : G.indepNum ≤ 2) :
    HasNonAdjacentOddCycles G ↔
      Nonempty (graphG3 ↪g G) ∨ Nonempty (graphG4 ↪g G) ∨ Nonempty (graphG5 ↪g G) :=
  hasNonAdjacentOddCycles_iff_exists_embedding_G3_G4_G5 hconn hα

/-- The concrete graph `\mathbb{G}_3` has non-adjacent odd cycles. -/
theorem example_2_11_graphG3_hasNonAdjacentOddCycles : HasNonAdjacentOddCycles graphG3 :=
  (hasNonAdjacentOddCycles_iff_exists_embedding_G3_G4_G5 graphG3_connected
    graphG3_indepNum.le).mpr (Or.inl ⟨SimpleGraph.Embedding.refl⟩)

-- Proposition 2.10 (`\label{2n}`).
/-- If `G.indepNum ≤ 2` and `G` has two non-adjacent odd cycles, then for `3 ≤ n`,
`aZeroInvariant K ((G.edgeIdeal K) ^ n) = 2 * n` and `depth(S / I(G) ^ n) = 0`. -/
theorem prop_2_10_aZeroInvariant_eq_two_mul {V K : Type*} [Fintype V] [Field K]
    {G : SimpleGraph V} (hα : G.indepNum ≤ 2) (hnc : HasNonAdjacentOddCycles G) {n : ℕ}
    (hn : 3 ≤ n) :
    aZeroInvariant K ((G.edgeIdeal K) ^ n) = ((2 * (n : ℤ) : ℤ) : WithBot ℤ) ∧
      (MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ (G.edgeIdeal K) ^ n)) = 0 := by
  obtain ⟨a, ha, hadeg⟩ := exists_isZeroCriticalExponent_two_mul_of_hasNonAdjacentOddCycles
    (K := K) hα hnc hn
  have heq : aZeroInvariant K ((G.edgeIdeal K) ^ n) = ((2 * (n : ℤ) : ℤ) : WithBot ℤ) := by
    simpa using aZeroInvariant_eq_coe_nat_of (isMonomialIdeal_edgeIdeal_pow G n)
      ⟨a, ha, hadeg⟩ (fun b hb ↦ sum_le_two_mul_of_isZeroCriticalExponent_edgeIdeal_pow hα hb)
  have hne : aZeroInvariant K ((G.edgeIdeal K) ^ n) ≠ ⊥ := by
    rw [heq]; exact WithBot.coe_ne_bot
  exact ⟨heq, (aZeroInvariant_ne_bot_iff_depth_eq_zero
    (isMonomialIdeal_edgeIdeal_pow G n)).mp hne⟩

end Prop210AndExample211

section Theorem212AndIntroProp34

-- Theorem 2.12(1).
/-- When `4 ≤ Δ.egirth` on a nonempty finite vertex set and `n = 2`,
`aZeroInvariant = 3` (equivalently `depth = 0`) if and only if `Δᶜ` has a dominating triangle,
and `aZeroInvariant = ⊥` (equivalently `0 < depth`) otherwise. -/
theorem theorem_2_12_one {V K : Type*} [Fintype V] [Nonempty V] [Field K] {Δ : SimpleGraph V}
    (hg : 4 ≤ Δ.egirth) :
    (((MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K)
          (MvPolynomial V K ⧸ (Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2)) = 0 ↔
      aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) = (3 : WithBot ℤ)) ∧
      (aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) = (3 : WithBot ℤ) ↔
        Δᶜ.HasDominatingTriangle) ∧
      ((MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K)
          (MvPolynomial V K ⧸ (Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2)) = 0 ↔
        aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) ≠ ⊥) ∧
      (aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) ≠ ⊥ ↔
        Δᶜ.HasDominatingTriangle)) ∧
    (((0 : ℕ∞) < (MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K)
          (MvPolynomial V K ⧸ (Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2)) ↔
      aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) = ⊥) ∧
      (aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) = ⊥ ↔
        ¬ Δᶜ.HasDominatingTriangle)) := by
  obtain ⟨hcrit, hdom, hdeg3⟩ := theorem212_sq_critical_iff (K := K) hg
  have h_eq : aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) = (3 : WithBot ℤ) ↔
      Δᶜ.HasDominatingTriangle := by
    constructor
    · intro heq
      have hne : aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) ≠ ⊥ := by
        rw [heq]; exact WithBot.coe_ne_bot
      exact hcrit.mp ((aZeroInvariant_ne_bot_iff (isMonomialIdeal_oneDim_pow Δ 2)).mp hne)
    · intro hd
      obtain ⟨a, ha, hadeg⟩ := hdom hd
      exact aZeroInvariant_eq_coe_nat_of (isMonomialIdeal_oneDim_pow Δ 2)
        ⟨a, ha, hadeg⟩ (fun b hb ↦ (hdeg3 b hb).le)
  have hne_dom : aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) ≠ ⊥ ↔
      Δᶜ.HasDominatingTriangle := by
    rw [aZeroInvariant_ne_bot_iff (isMonomialIdeal_oneDim_pow Δ 2), hcrit]
  have hne_d0 : (MvPolynomial.idealOfVars V K).depth
      (ModuleCat.of (MvPolynomial V K)
        (MvPolynomial V K ⧸ (Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2)) = 0 ↔
      aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) ≠ ⊥ :=
    (aZeroInvariant_ne_bot_iff_depth_eq_zero (isMonomialIdeal_oneDim_pow Δ 2)).symm
  have hpos : (0 : ℕ∞) < (MvPolynomial.idealOfVars V K).depth
      (ModuleCat.of (MvPolynomial V K)
        (MvPolynomial V K ⧸ (Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2)) ↔
      aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) = ⊥ :=
    (aZeroInvariant_eq_bot_iff_zero_lt_depth (isMonomialIdeal_oneDim_pow Δ 2)).symm
  have hbot : aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) = ⊥ ↔
      ¬ Δᶜ.HasDominatingTriangle := by
    rw [aZeroInvariant_eq_bot_iff (isMonomialIdeal_oneDim_pow Δ 2), ← not_exists, hcrit]
  exact ⟨⟨hne_d0.trans (hne_dom.trans h_eq.symm), h_eq, hne_d0, hne_dom⟩, ⟨hpos, hbot⟩⟩

-- Theorem 2.12(2).
/-- When `4 ≤ Δ.egirth`, `Δᶜ.Connected`, and `3 ≤ n`, the equality
`aZeroInvariant K ((I_Δ) ^ n) = 2 * n`, the existence of two non-adjacent odd cycles in `Δᶜ`,
and containing an induced `\mathbb{G}_3`, `\mathbb{G}_4`, or `\mathbb{G}_5` in `Δᶜ` are
equivalent. -/
theorem theorem_2_12_two_tfae {V K : Type*} [Fintype V] [Field K] {Δ : SimpleGraph V}
    (hg : 4 ≤ Δ.egirth) (hconn : Δᶜ.Connected) {n : ℕ} (hn : 3 ≤ n) :
    [aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) =
        ((2 * (n : ℤ) : ℤ) : WithBot ℤ),
      HasNonAdjacentOddCycles Δᶜ,
      Nonempty (graphG3 ↪g Δᶜ) ∨ Nonempty (graphG4 ↪g Δᶜ) ∨ Nonempty (graphG5 ↪g Δᶜ)].TFAE := by
  have ht := theorem212_two_mul_tfae (K := K) hg hconn hn
  have h_eq : aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) =
        ((2 * (n : ℤ) : ℤ) : WithBot ℤ) ↔
      ∃ a : V →₀ ℕ, IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) a ∧
        a.sum (fun _ c ↦ c) = 2 * n := by
    constructor
    · intro heq
      obtain ⟨⟨a, ha, hadeg⟩, _⟩ := (aZeroInvariant_eq_coe_iff
        (isMonomialIdeal_oneDim_pow Δ n) (2 * (n : ℤ))).mp heq
      rw [sum_cast_eq] at hadeg
      exact ⟨a, ha, by omega⟩
    · intro hex
      simpa using aZeroInvariant_eq_coe_nat_of (isMonomialIdeal_oneDim_pow Δ n) hex
        (fun b hb ↦ sum_le_two_mul_of_isZeroCriticalExponent_oneDim_pow hg hb)
  tfae_have 1 ↔ 2 := h_eq.trans (ht.out 1 2)
  tfae_have 2 ↔ 3 := ht.out 2 3
  tfae_finish

-- Theorem 2.12(2), general form including disconnected `Δᶜ` (Example 2.4 + Theorem 2.12(2)).
/-- General `aZeroInvariant = 2 * n` characterization when `4 ≤ Δ.egirth` and `3 ≤ n` without
assuming `Δᶜ.Connected`. -/
theorem theorem_2_12_two_iff {V K : Type*} [Fintype V] [Nonempty V] [Field K]
    {Δ : SimpleGraph V} (hg : 4 ≤ Δ.egirth) {n : ℕ} (hn : 3 ≤ n) :
    aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) =
        ((2 * (n : ℤ) : ℤ) : WithBot ℤ) ↔
      HasNonAdjacentOddCycles Δᶜ ∨
        (¬ Δᶜ.Connected ∧ ∃ s t : ℕ, 3 ≤ s ∧ 3 ≤ t ∧
          Nonempty (Δᶜ ≃g (⊤ : SimpleGraph (Fin s)) ⊕g (⊤ : SimpleGraph (Fin t)))) := by
  have hα : Δᶜ.indepNum ≤ 2 := indepNum_compl_le_two_of_four_le_egirth hg
  constructor
  · intro heq
    by_cases hconn : Δᶜ.Connected
    · exact Or.inl (((theorem_2_12_two_tfae (K := K) hg hconn hn).out 1 2).mp heq)
    · refine Or.inr ⟨hconn, ?_⟩
      have hex_nonadj : ∃ u v : V, u ≠ v ∧ ¬ Δᶜ.Adj u v := by
        by_contra hall; push Not at hall
        exact hconn (connected_of_base_reach (Classical.arbitrary V) fun v ↦ by
          by_cases hv : Classical.arbitrary V = v
          · subst hv; exact Reachable.refl _
          · exact (hall _ _ hv).reachable)
      obtain ⟨u, v, huv, hnuv⟩ := hex_nonadj
      have hα2 : Δᶜ.indepNum = 2 := le_antisymm hα (two_le_indepNum_of_not_adj huv hnuv)
      obtain ⟨s, t, _, _, he, hle2, _⟩ :=
        disconnected_indepNum_eq_two_critical_dichotomy (K := K) hconn hα2
      have hne : aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) ≠ ⊥ := by
        rw [heq]; exact WithBot.coe_ne_bot
      obtain ⟨a, ha⟩ := (aZeroInvariant_ne_bot_iff (isMonomialIdeal_oneDim_pow Δ n)).mp hne
      rw [stanleyReisnerIdeal_oneDimComplex_eq_edgeIdeal_compl_of_four_le_egirth K hg] at ha
      have hnot_le2 : ¬ (s ≤ 2 ∨ t ≤ 2) := fun hst ↦ hle2 hst n a ha
      exact ⟨s, t, by omega, by omega, he⟩
  · rintro (hnc | ⟨_, s, t, hs3, ht3, ⟨e⟩⟩)
    · rw [stanleyReisnerIdeal_oneDimComplex_eq_edgeIdeal_compl_of_four_le_egirth K hg]
      exact (prop_2_10_aZeroInvariant_eq_two_mul hα hnc hn).1
    · obtain ⟨a, ha, hadeg⟩ := exists_isZeroCriticalExponent_sum_top_two_mul (K := K) hs3 ht3 hn
      have ha' : IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n)
          (a.mapDomain e.symm) := by
        rw [stanleyReisnerIdeal_oneDimComplex_eq_edgeIdeal_compl_of_four_le_egirth K hg]
        exact (isZeroCriticalExponent_edgeIdeal_pow_of_iso e.symm n a).mp ha
      have hdeg' : (a.mapDomain e.symm).sum (fun _ c ↦ c) = 2 * n := by
        rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        exact hadeg
      simpa using aZeroInvariant_eq_coe_nat_of (isMonomialIdeal_oneDim_pow Δ n)
        ⟨a.mapDomain e.symm, ha', hdeg'⟩
        (fun b hb ↦ sum_le_two_mul_of_isZeroCriticalExponent_oneDim_pow hg hb)

-- Repaired Introduction Proposition (3).
/-- Sharp repaired characterization for `2 * n` when `4 ≤ Δ.egirth`, `Δᶜ.Connected`, and `3 ≤ n`:
`aZeroInvariant = 2 * n` iff `Δ` contains an induced `\overline{\mathbb{G}_3}`,
`\overline{\mathbb{G}_4}`, or `\overline{\mathbb{G}_5}` and no `\mathbb{K}_3`. -/
theorem intro_prop_3_repaired {V K : Type*} [Fintype V] [Field K] {Δ : SimpleGraph V}
    (hg : 4 ≤ Δ.egirth) (hconn : Δᶜ.Connected) {n : ℕ} (hn : 3 ≤ n) :
    aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) =
        ((2 * (n : ℤ) : ℤ) : WithBot ℤ) ↔
      (Nonempty (graphG3ᶜ ↪g Δ) ∨ Nonempty (graphG4ᶜ ↪g Δ) ∨ Nonempty (graphG5ᶜ ↪g Δ)) ∧
        ¬ Nonempty ((⊤ : SimpleGraph (Fin 3)) ↪g Δ) := by
  have ht := (theorem_2_12_two_tfae (K := K) hg hconn hn).out 1 3
  rw [nonempty_embedding_compl_iff graphG3 Δ, nonempty_embedding_compl_iff graphG4 Δ,
    nonempty_embedding_compl_iff graphG5 Δ] at ht
  have hnok3 : ¬ Nonempty ((⊤ : SimpleGraph (Fin 3)) ↪g Δ) :=
    not_embedding_triangle_of_four_le_egirth hg
  exact ht.trans ⟨fun h ↦ ⟨h, hnok3⟩, fun h ↦ h.1⟩

-- Repaired Theorem 2.12(3), non-bipartite `Δᶜ` hypothesis.
/-- Sharp repaired characterization for `2 * n - 1` under `¬ Δᶜ.IsBipartite` (plus `4 ≤ Δ.egirth`,
`Δᶜ.Connected`, `3 ≤ n`): `aZeroInvariant = 2 * n - 1` iff `¬ HasNonAdjacentOddCycles Δᶜ`. -/
theorem theorem_2_12_three_repaired_not_bipartite {V K : Type*} [Fintype V] [Field K]
    {Δ : SimpleGraph V} (hg : 4 ≤ Δ.egirth) (hconn : Δᶜ.Connected) (hnbip : ¬ Δᶜ.IsBipartite)
    {n : ℕ} (hn : 3 ≤ n) :
    aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) =
        ((2 * (n : ℤ) - 1 : ℤ) : WithBot ℤ) ↔
      ¬ HasNonAdjacentOddCycles Δᶜ := by
  constructor
  · intro heq hnc
    have h2n := ((theorem_2_12_two_tfae (K := K) hg hconn hn).out 1 2).mpr hnc
    rw [heq] at h2n
    have := WithBot.coe_inj.mp h2n
    omega
  · intro hnot
    obtain ⟨hex, hup⟩ := theorem212_two_mul_sub_one_of_not_bipartite (K := K) hg hconn hnbip hnot hn
    have hcast : (((2 * n - 1 : ℕ) : ℤ) : WithBot ℤ) =
        ((2 * (n : ℤ) - 1 : ℤ) : WithBot ℤ) := by
      congr 1; omega
    rw [← hcast]
    exact aZeroInvariant_eq_coe_nat_of (isMonomialIdeal_oneDim_pow Δ n) hex hup

-- Repaired Theorem 2.12(3), `5 ≤ |V|` hypothesis.
/-- Sharp repaired characterization for `2 * n - 1` under `5 ≤ Fintype.card V` (plus
`4 ≤ Δ.egirth`, `Δᶜ.Connected`, `3 ≤ n`): `aZeroInvariant = 2 * n - 1` iff
`¬ HasNonAdjacentOddCycles Δᶜ`. -/
theorem theorem_2_12_three_repaired_five_le_card {V K : Type*} [Fintype V] [Field K]
    {Δ : SimpleGraph V} (hg : 4 ≤ Δ.egirth) (hconn : Δᶜ.Connected)
    (hcard : 5 ≤ Fintype.card V) {n : ℕ} (hn : 3 ≤ n) :
    aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) =
        ((2 * (n : ℤ) - 1 : ℤ) : WithBot ℤ) ↔
      ¬ HasNonAdjacentOddCycles Δᶜ := by
  constructor
  · intro heq hnc
    have h2n := ((theorem_2_12_two_tfae (K := K) hg hconn hn).out 1 2).mpr hnc
    rw [heq] at h2n
    have := WithBot.coe_inj.mp h2n
    omega
  · intro hnot
    obtain ⟨hex, hup⟩ := theorem212_two_mul_sub_one_of_five_le_card (K := K) hg hconn hcard hnot hn
    have hcast : (((2 * n - 1 : ℕ) : ℤ) : WithBot ℤ) =
        ((2 * (n : ℤ) - 1 : ℤ) : WithBot ℤ) := by
      congr 1; omega
    rw [← hcast]
    exact aZeroInvariant_eq_coe_nat_of (isMonomialIdeal_oneDim_pow Δ n) hex hup

-- Repaired Introduction Proposition (4), under `¬ Δᶜ.IsBipartite`.
/-- Sharp repaired characterization for `2 * n - 1` in terms of forbidden induced subgraphs
`\overline{\mathbb{G}_3}`, `\overline{\mathbb{G}_4}`, `\overline{\mathbb{G}_5}`, and
`\mathbb{K}_3`, assuming `4 ≤ Δ.egirth`, `Δᶜ.Connected`, `¬ Δᶜ.IsBipartite`, and `3 ≤ n`. -/
theorem intro_prop_4_repaired_not_bipartite {V K : Type*} [Fintype V] [Field K]
    {Δ : SimpleGraph V} (hg : 4 ≤ Δ.egirth) (hconn : Δᶜ.Connected) (hnbip : ¬ Δᶜ.IsBipartite)
    {n : ℕ} (hn : 3 ≤ n) :
    aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) =
        ((2 * (n : ℤ) - 1 : ℤ) : WithBot ℤ) ↔
      ¬ (Nonempty (graphG3ᶜ ↪g Δ) ∨ Nonempty (graphG4ᶜ ↪g Δ) ∨ Nonempty (graphG5ᶜ ↪g Δ)) ∧
        ¬ Nonempty ((⊤ : SimpleGraph (Fin 3)) ↪g Δ) := by
  have h1 := theorem_2_12_three_repaired_not_bipartite (K := K) hg hconn hnbip hn
  have h2 := ((theorem_2_12_two_tfae (K := K) hg hconn hn).out 2 3)
  rw [nonempty_embedding_compl_iff graphG3 Δ, nonempty_embedding_compl_iff graphG4 Δ,
    nonempty_embedding_compl_iff graphG5 Δ] at h2
  have hnok3 : ¬ Nonempty ((⊤ : SimpleGraph (Fin 3)) ↪g Δ) :=
    not_embedding_triangle_of_four_le_egirth hg
  exact h1.trans ((not_congr h2).trans ⟨fun h ↦ ⟨h, hnok3⟩, fun h ↦ h.1⟩)

-- Repaired Introduction Proposition (4), under `5 ≤ Fintype.card V`.
/-- Sharp repaired characterization for `2 * n - 1` in terms of forbidden induced subgraphs
`\overline{\mathbb{G}_3}`, `\overline{\mathbb{G}_4}`, `\overline{\mathbb{G}_5}`, and
`\mathbb{K}_3`, assuming `4 ≤ Δ.egirth`, `Δᶜ.Connected`, `5 ≤ Fintype.card V`, and `3 ≤ n`. -/
theorem intro_prop_4_repaired_five_le_card {V K : Type*} [Fintype V] [Field K]
    {Δ : SimpleGraph V} (hg : 4 ≤ Δ.egirth) (hconn : Δᶜ.Connected)
    (hcard : 5 ≤ Fintype.card V) {n : ℕ} (hn : 3 ≤ n) :
    aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) =
        ((2 * (n : ℤ) - 1 : ℤ) : WithBot ℤ) ↔
      ¬ (Nonempty (graphG3ᶜ ↪g Δ) ∨ Nonempty (graphG4ᶜ ↪g Δ) ∨ Nonempty (graphG5ᶜ ↪g Δ)) ∧
        ¬ Nonempty ((⊤ : SimpleGraph (Fin 3)) ↪g Δ) := by
  have h1 := theorem_2_12_three_repaired_five_le_card (K := K) hg hconn hcard hn
  have h2 := ((theorem_2_12_two_tfae (K := K) hg hconn hn).out 2 3)
  rw [nonempty_embedding_compl_iff graphG3 Δ, nonempty_embedding_compl_iff graphG4 Δ,
    nonempty_embedding_compl_iff graphG5 Δ] at h2
  have hnok3 : ¬ Nonempty ((⊤ : SimpleGraph (Fin 3)) ↪g Δ) :=
    not_embedding_triangle_of_four_le_egirth hg
  exact h1.trans ((not_congr h2).trans ⟨fun h ↦ ⟨h, hnok3⟩, fun h ↦ h.1⟩)

end Theorem212AndIntroProp34

end Papers.arxiv_2112_04844
