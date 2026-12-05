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
public import Papers.arxiv_2112_04844.Section2Critical
public import Papers.arxiv_2112_04844.Section3Critical
import Mathlib.Tactic.FinCases

/-!
# Concrete Counterexamples to Source Discrepancies

Formalizes concrete, zero-`sorry`, standard-Lean-axiom counterexamples witnessing source
discrepancies in Chu–Lu (`arXiv:2112.04844`, `main.tex`):

1. Lemma 1.1 (`main.tex:361-363`): `erratum_lemma_1_1`.
2. Example 2.4 (`main.tex:431`): `erratum_example_2_4`.
3. Proposition 2.8 & Corollary 2.9 (`main.tex:527, 552`): `erratum_prop_2_8_and_cor_2_9`.
4. Theorem 2.12(3) (`main.tex:624`): `erratum_theorem_2_12_three_graphP3`,
   `erratum_theorem_2_12_three_compl_C4`.
5. Proposition 3.2(2) & Intro Prop (1) (`main.tex:310, 645`):
   `erratum_prop_3_2_two_and_intro_prop_1`.
6. Proposition 3.8 (`main.tex:725`): `graphG6PlusTail`, `erratum_prop_3_8`.
7. Intro Proposition (2)–(4) (`main.tex:305, 312-318`): `graphK4PlusPendant`,
   `erratum_intro_prop_2_n2`, `erratum_intro_prop_3_n2`, `erratum_intro_prop_3_K33`,
   `erratum_intro_prop_4`.
-/

public section

namespace Papers.arxiv_2112_04844

open MvPolynomial SimpleGraph

section Helpers

private lemma isMonomialIdeal_edgeIdeal_pow_e {V R : Type*} [CommSemiring R]
    (G : SimpleGraph V) (n : ℕ) : MvPolynomial.IsMonomialIdeal ((G.edgeIdeal R) ^ n) :=
  (G.edgeIdeal_isMonomialIdeal (R := R)).pow n

private lemma isMonomialIdeal_oneDim_pow_e {V R : Type*} [CommSemiring R]
    (Δ : SimpleGraph V) (n : ℕ) :
    MvPolynomial.IsMonomialIdeal ((Δ.oneDimComplex.stanleyReisnerIdeal R) ^ n) :=
  (isMonomialIdeal_oneDim (R := R) Δ).pow n

private lemma sum_cast_eq_e {V : Type*} (a : V →₀ ℕ) :
    (a.sum fun _ k ↦ (k : ℤ)) = ((a.sum fun _ k ↦ k : ℕ) : ℤ) := by
  simp [Finsupp.sum, Nat.cast_sum]

private lemma aZeroInvariant_eq_coe_nat_e {V K : Type*} [Fintype V] [Field K]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) {d : ℕ}
    (hex : ∃ a : V →₀ ℕ, IsZeroCriticalExponent I a ∧ a.sum (fun _ c ↦ c) = d)
    (hle : ∀ b : V →₀ ℕ, IsZeroCriticalExponent I b → b.sum (fun _ c ↦ c) ≤ d) :
    aZeroInvariant K I = ((d : ℤ) : WithBot ℤ) := by
  refine (aZeroInvariant_eq_coe_iff hI (d : ℤ)).mpr ⟨?_, fun b hb ↦ ?_⟩
  · obtain ⟨a, ha, had⟩ := hex
    refine ⟨a, ha, ?_⟩
    rw [sum_cast_eq_e]
    exact congrArg Nat.cast had
  · rw [sum_cast_eq_e]
    exact Nat.cast_le.mpr (hle b hb)

private lemma not_embedding_triangle_of_four_le_egirth_e {V : Type*} {Δ : SimpleGraph V}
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

section ErratumLemma11

-- Counterexample to Lemma 1.1 (`main.tex:361-363`).
/-- Concrete counterexample on `Fin 1` over `ℚ` with `I = ⊥`, `i = 1`, `a = 0`, and
`F = Finset.univ`: the Takayama-link reduced homology is nontrivial at `F`, yet the degree-`0`
graded piece of `H^1_m(S / ⊥)` is subsingleton (while degree `-1` is nontrivial). -/
theorem erratum_lemma_1_1 :
    let I : Ideal (MvPolynomial (Fin 1) ℚ) := ⊥
    let F : Finset (Fin 1) := Finset.univ
    let a : Fin 1 →₀ ℕ := 0
    (F : Set (Fin 1)) ∈ MvPolynomial.degreeComplex I a ∧
      Disjoint (F : Set (Fin 1)) (a.support : Set (Fin 1)) ∧
      Nontrivial (((MvPolynomial.degreeComplex I a).link (F : Set (Fin 1))).AugChainHomology
        ℚ (1 - F.card)) ∧
      Subsingleton (localCohomology.takayamaGradedPiece
        (MvPolynomial.isMonomialIdeal_bot (ι := Fin 1) (R := ℚ)) 1 (fun _ ↦ (0 : ℤ))) ∧
      Nontrivial (localCohomology.takayamaGradedPiece
        (MvPolynomial.isMonomialIdeal_bot (ι := Fin 1) (R := ℚ)) 1 (fun _ ↦ (-1 : ℤ))) := by
  intro I F a
  have hmem : ∀ (b : Fin 1 →₀ ℕ) (S : Set (Fin 1)), S ∈ MvPolynomial.degreeComplex I b := by
    intro b S
    rw [MvPolynomial.mem_degreeComplex_iff]
    intro m hm
    exfalso
    have hmin : monomial m (1 : ℚ) ∈ I :=
      (MvPolynomial.mem_minimalMonomialExponents_iff.mp hm).1
    have h0 : monomial m (1 : ℚ) = 0 := Ideal.mem_bot.mp hmin
    exact one_ne_zero (MvPolynomial.monomial_eq_zero.mp h0)
  have hF_mem : (F : Set (Fin 1)) ∈ MvPolynomial.degreeComplex I a := hmem a F
  have hdisj : Disjoint (F : Set (Fin 1)) (a.support : Set (Fin 1)) := by
    simp [a]
  have hlink_univ : (((MvPolynomial.degreeComplex I a).link (F : Set (Fin 1))) :
      Set (Set (Fin 1))) = {∅} := by
    ext S
    rw [SetLike.mem_coe, LowerSet.mem_link_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hdis, _⟩
      have hFu : (F : Set (Fin 1)) = Set.univ := by ext x; simp [F, Fin.eq_zero]
      rw [hFu, Set.disjoint_iff] at hdis
      ext x
      exact ⟨fun hx ↦ hdis ⟨hx, trivial⟩, False.elim⟩
    · rintro rfl
      exact ⟨Set.disjoint_left.mpr fun _ h ↦ False.elim h, hmem a _⟩
  have hlink_nt : Nontrivial
      (((MvPolynomial.degreeComplex I a).link (F : Set (Fin 1))).AugChainHomology
        ℚ (1 - F.card)) := by
    have hcard : F.card = 1 := by simp [F]
    rw [hcard, Nat.sub_self, LowerSet.nontrivial_augChainHomology_zero_iff]
    exact hlink_univ
  have hsub0 : Subsingleton (localCohomology.takayamaGradedPiece
      (MvPolynomial.isMonomialIdeal_bot (ι := Fin 1) (R := ℚ)) 1 (fun _ ↦ (0 : ℤ))) := by
    rw [← not_nontrivial_iff_subsingleton, localCohomology.nontrivial_takayamaGradedPiece_iff]
    rintro ⟨_, hnt⟩
    have hapex : ∀ S : Set (Fin 1),
        S ∈ (MvPolynomial.degreeComplex I (MvPolynomial.intPosPart (fun _ ↦ (0 : ℤ)))).link
          (MvPolynomial.negSupp (fun _ ↦ (0 : ℤ))) →
        insert (0 : Fin 1) S ∈
          (MvPolynomial.degreeComplex I (MvPolynomial.intPosPart (fun _ ↦ (0 : ℤ)))).link
            (MvPolynomial.negSupp (fun _ ↦ (0 : ℤ))) := by
      intro S _
      rw [LowerSet.mem_link_iff]
      have hneg_e : MvPolynomial.negSupp (fun _ : Fin 1 ↦ (0 : ℤ)) = ∅ := by
        ext v; simp [MvPolynomial.mem_negSupp_iff]
      exact ⟨by rw [hneg_e]; exact Set.disjoint_right.mpr fun _ h ↦ False.elim h, hmem _ _⟩
    exact (not_nontrivial_iff_subsingleton.mpr
      (LowerSet.subsingleton_augCochainHomology_of_coneApex hapex ℚ _)) hnt
  have hnt1 : Nontrivial (localCohomology.takayamaGradedPiece
      (MvPolynomial.isMonomialIdeal_bot (ι := Fin 1) (R := ℚ)) 1 (fun _ ↦ (-1 : ℤ))) := by
    rw [localCohomology.nontrivial_takayamaGradedPiece_iff]
    have hneg_fin : MvPolynomial.negSuppFinset (fun _ : Fin 1 ↦ (-1 : ℤ)) = Finset.univ := by
      ext v; simp [MvPolynomial.mem_negSuppFinset_iff, Fin.eq_zero]
    have hneg_set : MvPolynomial.negSupp (fun _ : Fin 1 ↦ (-1 : ℤ)) = Set.univ := by
      ext v; simp [MvPolynomial.mem_negSupp_iff]
    have hcard : (MvPolynomial.negSuppFinset (fun _ : Fin 1 ↦ (-1 : ℤ))).card = 1 := by
      rw [hneg_fin]; simp
    refine ⟨by omega, ?_⟩
    rw [hcard, Nat.sub_self, LowerSet.nontrivial_augCochainHomology_iff_nontrivial_augChainHomology,
      LowerSet.nontrivial_augChainHomology_zero_iff]
    ext S
    rw [SetLike.mem_coe, LowerSet.mem_link_iff, hneg_set, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hdis, _⟩
      rw [Set.disjoint_iff] at hdis
      ext x
      exact ⟨fun hx ↦ hdis ⟨hx, trivial⟩, False.elim⟩
    · rintro rfl; exact ⟨Set.disjoint_left.mpr fun _ h ↦ False.elim h, hmem _ _⟩
  exact ⟨hF_mem, hdisj, hlink_nt, hsub0, hnt1⟩

end ErratumLemma11

section ErratumExample24

-- Counterexample to Example 2.4 (`main.tex:431`) when `s = 1, t = 3`.
/-- The star `K_{1,3}` (`Δ = (K_1 ⊕g K_3)ᶜ`) is connected with no isolated vertices and
`4 ≤ Δ.egirth`, its complement `G = K_1 ⊕g K_3` is disconnected with `G.indepNum = 2`, yet
`aZeroInvariant = ⊥` for all powers `n`. -/
theorem erratum_example_2_4 {K : Type*} [Field K] :
    let G : SimpleGraph (Fin 1 ⊕ Fin 3) := (⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 3))
    let Δ : SimpleGraph (Fin 1 ⊕ Fin 3) := Gᶜ
    Δ.Connected ∧ (∀ v : Fin 1 ⊕ Fin 3, ∃ w, Δ.Adj v w) ∧ 4 ≤ Δ.egirth ∧
      ¬ G.Connected ∧ G.indepNum = 2 ∧
      (∀ n : ℕ, aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) = ⊥) ∧
      (∀ n : ℕ, aZeroInvariant K ((G.edgeIdeal K) ^ n) = ⊥) := by
  intro G Δ
  have hnoiso : ∀ v : Fin 1 ⊕ Fin 3, ∃ w, Δ.Adj v w := by
    intro v
    rcases v with x | y
    · exact ⟨Sum.inr 0, by simp [Δ, G]⟩
    · exact ⟨Sum.inl 0, by simp [Δ, G]⟩
  have hcf : Δ.CliqueFree 3 := by
    refine cliqueFree_three_of_forall fun a b c ⟨hab, hac, hbc⟩ ↦ ?_
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
      simp [Δ, G] at hab hac hbc
  have hg : 4 ≤ Δ.egirth := four_le_egirth_of_cliqueFree_three hcf
  have hconn_Δ : Δ.Connected := by
    refine connected_of_base_reach (Sum.inl 0) fun v ↦ ?_
    rcases v with x | y
    · fin_cases x; exact Reachable.refl _
    · have hxy : Δ.Adj (Sum.inl 0) (Sum.inr y) := by
        simp [Δ, G, SimpleGraph.compl_adj]
      exact hxy.reachable
  have hdisc : ¬ G.Connected := fun h ↦ by
    obtain ⟨w⟩ := h (Sum.inl 0) (Sum.inr 0)
    let f : Fin 1 ⊕ Fin 3 → Bool := Sum.elim (fun _ ↦ true) (fun _ ↦ false)
    have hconst : ∀ {u v : Fin 1 ⊕ Fin 3}, G.Walk u v → f u = f v := by
      intro u v p
      induction p with
      | nil => rfl
      | @cons a b _ hab _ ih =>
        have hfab : f a = f b := by
          rcases a with x | x <;> rcases b with y | y <;> simp_all [G, f]
        exact hfab.trans ih
    have hcontra := hconst w
    simp [f] at hcontra
  have hα : G.indepNum = 2 := by
    refine le_antisymm ?_ (two_le_indepNum_of_not_adj (u := Sum.inl 0) (v := Sum.inr 0)
      (by simp) (by simp [G]))
    rw [show G = Δᶜ from (compl_compl G).symm, indepNum_compl]
    exact cliqueNum_le_of_cliqueFree hcf
  have hbotG : ∀ n : ℕ, aZeroInvariant K ((G.edgeIdeal K) ^ n) = ⊥ := fun n ↦
    (aZeroInvariant_eq_bot_iff (isMonomialIdeal_edgeIdeal_pow_e G n)).mpr
      (not_isZeroCriticalExponent_sum_top_of_le_two (le_refl 1) (by decide) (Or.inl (by decide)) n)
  have hbotΔ : ∀ n : ℕ, aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) = ⊥ := by
    intro n
    rw [stanleyReisnerIdeal_oneDimComplex_eq_edgeIdeal_compl_of_four_le_egirth K hg, compl_compl]
    exact hbotG n
  exact ⟨hconn_Δ, hnoiso, hg, hdisc, hα, hbotΔ, hbotG⟩

end ErratumExample24

section ErratumProp28And29

-- Counterexample to literal Proposition 2.8 & Corollary 2.9 (`main.tex:527, 552`).
/-- On `graphG3` at `n = 3`, all odd cycles with `ℓ(C₁) + ℓ(C₂) ≤ 3` vacuously satisfy
`AreAdjacentCycles`, `graphG3ᶜ` has no isolated vertices and `4 ≤ graphG3ᶜ.egirth`, yet
`aZeroInvariant K ((graphG3.edgeIdeal K) ^ 3) = 6` (not `≤ 5`) and a critical exponent admits
a good decomposition with remainder degree `2`. -/
theorem erratum_prop_2_8_and_cor_2_9 {K : Type*} [Field K] :
    (∀ v : Fin 7, ∃ w, graphG3ᶜ.Adj v w) ∧ 4 ≤ graphG3ᶜ.egirth ∧
      graphG3.Connected ∧ graphG3.indepNum = 2 ∧
      (∀ (u₁ : Fin 7) (c₁ : graphG3.Walk u₁ u₁) (u₂ : Fin 7) (c₂ : graphG3.Walk u₂ u₂),
        c₁.IsCycle → Odd c₁.length → c₂.IsCycle → Odd c₂.length →
          c₁.length + c₂.length ≤ 3 → AreAdjacentCycles c₁ c₂) ∧
      (∃ a m r : Fin 7 →₀ ℕ,
        IsZeroCriticalExponent ((graphG3.edgeIdeal K) ^ 3) a ∧
          IsGoodDecomposition (graphG3.edgeIdeal K) a m r ∧ r.sum (fun _ c ↦ c) = 2) ∧
      aZeroInvariant K ((graphG3.edgeIdeal K) ^ 3) = (6 : WithBot ℤ) ∧
      ¬ (aZeroInvariant K ((graphG3.edgeIdeal K) ^ 3) ≤ (5 : WithBot ℤ)) ∧
      aZeroInvariant K ((graphG3ᶜ.oneDimComplex.stanleyReisnerIdeal K) ^ 3) = (6 : WithBot ℤ) := by
  obtain ⟨a, m, r, ha, hgood, hr, hadeg⟩ := exists_isZeroCriticalExponent_graphG3_cube (K := K)
  have ha0 : aZeroInvariant K ((graphG3.edgeIdeal K) ^ 3) = (6 : WithBot ℤ) :=
    aZeroInvariant_eq_coe_nat_e (isMonomialIdeal_edgeIdeal_pow_e graphG3 3) ⟨a, ha, hadeg⟩
      (fun b hb ↦ sum_le_two_mul_of_isZeroCriticalExponent_edgeIdeal_pow graphG3_indepNum.le hb)
  have ha0_compl : aZeroInvariant K ((graphG3ᶜ.oneDimComplex.stanleyReisnerIdeal K) ^ 3) =
      (6 : WithBot ℤ) := by
    rw [stanleyReisnerIdeal_oneDimComplex_eq_edgeIdeal_compl_of_four_le_egirth K
      four_le_egirth_compl_graphG3, compl_compl]
    exact ha0
  refine ⟨exists_adj_compl_graphG3, four_le_egirth_compl_graphG3, graphG3_connected,
    graphG3_indepNum, graphG3_odd_cycles_le_three_areAdjacentCycles, ⟨a, m, r, ha, hgood, hr⟩,
    ha0, ?_, ha0_compl⟩
  rw [ha0]
  exact not_le.mpr (WithBot.coe_lt_coe.mpr (by decide))

end ErratumProp28And29

section ErratumTheorem212Three

-- Counterexample 1 to literal Theorem 2.12(3) (`main.tex:624`): `graphP3`.
/-- `graphP3` has no isolated vertices, `4 ≤ graphP3.egirth`, `graphP3ᶜ.Connected`, and
`¬ HasNonAdjacentOddCycles graphP3ᶜ`, yet `aZeroInvariant = ⊥ ≠ 2 * n - 1` for all `3 ≤ n`. -/
theorem erratum_theorem_2_12_three_graphP3 {K : Type*} [Field K] :
    (∀ v : Fin 4, ∃ w, graphP3.Adj v w) ∧ 4 ≤ graphP3.egirth ∧ graphP3ᶜ.Connected ∧
      ¬ HasNonAdjacentOddCycles graphP3ᶜ ∧
      ∀ n : ℕ, 3 ≤ n →
        aZeroInvariant K ((graphP3.oneDimComplex.stanleyReisnerIdeal K) ^ n) = ⊥ ∧
          aZeroInvariant K ((graphP3.oneDimComplex.stanleyReisnerIdeal K) ^ n) ≠
            ((2 * (n : ℤ) - 1 : ℤ) : WithBot ℤ) := by
  obtain ⟨hnoiso, hg, hconn, hnot, hnocrit⟩ := theorem212_counterexample_graphP3 (K := K)
  refine ⟨hnoiso, hg, hconn, hnot, fun n _ ↦ ?_⟩
  have hbot : aZeroInvariant K ((graphP3.oneDimComplex.stanleyReisnerIdeal K) ^ n) = ⊥ :=
    (aZeroInvariant_eq_bot_iff (isMonomialIdeal_oneDim_pow_e graphP3 n)).mpr (hnocrit n)
  exact ⟨hbot, by rw [hbot]; exact WithBot.coe_ne_bot.symm⟩

-- Counterexample 2 to literal Theorem 2.12(3) (`main.tex:624`): `(cycleGraph 4)ᶜ`.
/-- `(cycleGraph 4)ᶜ` has no isolated vertices, `4 ≤ (cycleGraph 4)ᶜ.egirth`, connected
complement `C_4`, and no non-adjacent odd cycles, yet `aZeroInvariant = ⊥ ≠ 2 * n - 1` for all
`3 ≤ n`. -/
theorem erratum_theorem_2_12_three_compl_C4 {K : Type*} [Field K] :
    (∀ v : Fin 4, ∃ w, (cycleGraph 4)ᶜ.Adj v w) ∧ 4 ≤ (cycleGraph 4)ᶜ.egirth ∧
      ((cycleGraph 4)ᶜ)ᶜ.Connected ∧ ¬ HasNonAdjacentOddCycles ((cycleGraph 4)ᶜ)ᶜ ∧
      ∀ n : ℕ, 3 ≤ n →
        aZeroInvariant K (((cycleGraph 4)ᶜ.oneDimComplex.stanleyReisnerIdeal K) ^ n) = ⊥ ∧
          aZeroInvariant K (((cycleGraph 4)ᶜ.oneDimComplex.stanleyReisnerIdeal K) ^ n) ≠
            ((2 * (n : ℤ) - 1 : ℤ) : WithBot ℤ) := by
  obtain ⟨hnoiso, hg, hconn, hnot, hnocrit⟩ := theorem212_counterexample_compl_C4 (K := K)
  refine ⟨hnoiso, hg, hconn, hnot, fun n _ ↦ ?_⟩
  have hbot :
      aZeroInvariant K (((cycleGraph 4)ᶜ.oneDimComplex.stanleyReisnerIdeal K) ^ n) = ⊥ :=
    (aZeroInvariant_eq_bot_iff (isMonomialIdeal_oneDim_pow_e (cycleGraph 4)ᶜ n)).mpr (hnocrit n)
  exact ⟨hbot, by rw [hbot]; exact WithBot.coe_ne_bot.symm⟩

end ErratumTheorem212Three

section ErratumProp32AndIntroProp1

-- Counterexample to literal Proposition 3.2(2) (`main.tex:645`) and Intro Prop (1)
-- (`main.tex:310`).
/-- At `n = 2`, the complete graph `K_4` has no isolated vertices, `egirth = 3`, `4 ≤ cliqueNum`,
and contains `K_4`, yet `aZeroInvariant K ((I_{K_4}) ^ 2) = ⊥ ≠ 5`. -/
theorem erratum_prop_3_2_two_and_intro_prop_1 {K : Type*} [Field K] :
    let Δ : SimpleGraph (Fin 4) := ⊤
    (∀ v : Fin 4, ∃ w, Δ.Adj v w) ∧ Δ.egirth = 3 ∧ 4 ≤ Δ.cliqueNum ∧
      Nonempty ((⊤ : SimpleGraph (Fin 4)) ↪g Δ) ∧
      aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) = ⊥ ∧
      aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) ≠ (5 : WithBot ℤ) := by
  intro Δ
  have hnoiso : ∀ v : Fin 4, ∃ w, Δ.Adj v w := fun v ↦ by
    fin_cases v
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  have hg : Δ.egirth = 3 :=
    egirth_eq_three_of_triangle (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have hcl : 4 ≤ Δ.cliqueNum := by
    have h4 : Δ.IsNClique 4 Finset.univ := ⟨fun u _ v _ huv ↦ huv, by simp⟩
    simpa using h4.1.card_le_cliqueNum
  have hbot : aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) = ⊥ :=
    (aZeroInvariant_eq_bot_iff (isMonomialIdeal_oneDim_pow_e Δ 2)).mpr
      (not_isZeroCriticalExponent_top_fin_four_sq (K := K))
  exact ⟨hnoiso, hg, hcl, ⟨SimpleGraph.Embedding.refl⟩, hbot,
    by rw [hbot]; exact WithBot.coe_ne_bot.symm⟩

end ErratumProp32AndIntroProp1

section ErratumProp38

/-- Concrete graph on `Fin 6` extending `\mathbb{G}_6` (`0..4`) with a pendant tail edge `{3, 5}`:
it contains induced `\mathbb{G}_6` and `\mathbb{G}_1'`, has `egirth = 3`, `cliqueNum = 3`, and
`aZeroInvariant = 3 * n - 2` (rather than `3 * n - 3`) for all `3 ≤ n`. -/
@[expose] def graphG6PlusTail : SimpleGraph (Fin 6) :=
  fromEdgeSet {s(0, 1), s(1, 2), s(2, 0), s(2, 3), s(0, 4), s(3, 5)}

/-- Definitional expansion of `graphG6PlusTail`. -/
lemma graphG6PlusTail_def :
    graphG6PlusTail = fromEdgeSet {s(0, 1), s(1, 2), s(2, 0), s(2, 3), s(0, 4), s(3, 5)} := rfl

/-- Adjacency characterization for `graphG6PlusTail`. -/
@[simp, grind =] lemma graphG6PlusTail_adj {u v : Fin 6} : graphG6PlusTail.Adj u v ↔
    u ≠ v ∧ (s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 0) ∨
      s(u, v) = s(2, 3) ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(3, 5)) := by
  simp [graphG6PlusTail, and_comm]

instance instDecidableRelGraphG6PlusTailAdj : DecidableRel graphG6PlusTail.Adj :=
  fun _ _ ↦ decidable_of_iff' _ graphG6PlusTail_adj

-- Counterexample to literal Proposition 3.8 (`main.tex:725`).
/-- `graphG6PlusTail` has no isolated vertices, `egirth = 3`, `cliqueNum = 3`, and contains
induced `\mathbb{G}_6` and `\mathbb{G}_1'`, yet `aZeroInvariant = 3 * n - 2 ≠ 3 * n - 3` for all
`3 ≤ n`. -/
theorem erratum_prop_3_8 {K : Type*} [Field K] :
    (∀ v : Fin 6, ∃ w, graphG6PlusTail.Adj v w) ∧ graphG6PlusTail.egirth = 3 ∧
      graphG6PlusTail.cliqueNum = 3 ∧
      Nonempty (graphG6 ↪g graphG6PlusTail) ∧ Nonempty (graphG1Prime ↪g graphG6PlusTail) ∧
      ∀ n : ℕ, 3 ≤ n →
        aZeroInvariant K ((graphG6PlusTail.oneDimComplex.stanleyReisnerIdeal K) ^ n) =
            ((3 * (n : ℤ) - 2 : ℤ) : WithBot ℤ) ∧
          aZeroInvariant K ((graphG6PlusTail.oneDimComplex.stanleyReisnerIdeal K) ^ n) ≠
            ((3 * (n : ℤ) - 3 : ℤ) : WithBot ℤ) := by
  have hnoiso : ∀ v : Fin 6, ∃ w, graphG6PlusTail.Adj v w := by decide
  have hg : graphG6PlusTail.egirth = 3 :=
    egirth_eq_three_of_triangle (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have hcf4 : graphG6PlusTail.CliqueFree 4 := by
    refine cliqueFree_four_of_forall fun a b c d ⟨hab, hac, had, hbc, hbd, hcd⟩ ↦ ?_
    revert a b c d hab hac had hbc hbd hcd; decide
  have hcl : graphG6PlusTail.cliqueNum = 3 :=
    cliqueNum_eq_three_of_witness hcf4 (a := 0) (b := 1) (c := 2)
      (by decide) (by decide) (by decide)
  have hemb_G6 : Nonempty (graphG6 ↪g graphG6PlusTail) := by
    refine ⟨{ toFun := Fin.castSucc, inj' := Fin.castSucc_injective _, map_rel_iff' := ?_ }⟩
    intro u v
    fin_cases u <;> fin_cases v <;> decide
  have hemb_G1p : Nonempty (graphG1Prime ↪g graphG6PlusTail) := by
    let f : Fin 4 → Fin 6 := fun i ↦ match i with
      | 0 => 0
      | 1 => 1
      | 2 => 2
      | 3 => 5
    refine ⟨{ toFun := f, inj' := ?_, map_rel_iff' := ?_ }⟩
    · intro u v huv
      fin_cases u <;> fin_cases v <;> simp_all [f]
    · intro u v
      fin_cases u <;> fin_cases v <;> decide
  refine ⟨hnoiso, hg, hcl, hemb_G6, hemb_G1p, fun n hn ↦ ?_⟩
  have hiff := (exists_isZeroCriticalExponent_three_mul_sub_two_iff (K := K) hg hn).mpr
    ⟨hcl, Or.inl hemb_G1p⟩
  have ha : aZeroInvariant K ((graphG6PlusTail.oneDimComplex.stanleyReisnerIdeal K) ^ n) =
      ((3 * (n : ℤ) - 2 : ℤ) : WithBot ℤ) := by
    have hcast : (((3 * n - 2 : ℕ) : ℤ) : WithBot ℤ) =
        ((3 * (n : ℤ) - 2 : ℤ) : WithBot ℤ) := by
      congr 1; omega
    rw [← hcast]
    exact aZeroInvariant_eq_coe_nat_e (isMonomialIdeal_oneDim_pow_e graphG6PlusTail n)
      hiff.1 hiff.2
  refine ⟨ha, ?_⟩
  rw [ha]
  intro hbad
  have := WithBot.coe_inj.mp hbad
  omega

end ErratumProp38

section ErratumIntroProp2

/-- Concrete connected graph on `Fin 5` formed by `K_4` on `{0, 1, 2, 3}` together with a pendant
edge `{3, 4}`: it has no isolated vertices, `egirth = 3`, `cliqueNum = 4`, contains an induced
`K_4`, and satisfies `aZeroInvariant = 4 = 3 * 2 - 2` at `n = 2`. -/
@[expose] def graphK4PlusPendant : SimpleGraph (Fin 5) :=
  fromEdgeSet {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3), s(3, 4)}

/-- Definitional expansion of `graphK4PlusPendant`. -/
lemma graphK4PlusPendant_def :
    graphK4PlusPendant =
      fromEdgeSet {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3), s(3, 4)} := rfl

/-- Adjacency characterization for `graphK4PlusPendant`. -/
@[simp, grind =] lemma graphK4PlusPendant_adj {u v : Fin 5} : graphK4PlusPendant.Adj u v ↔
    u ≠ v ∧ (s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(0, 3) ∨
      s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 4)) := by
  simp [graphK4PlusPendant, and_comm]

instance instDecidableRelGraphK4PlusPendantAdj : DecidableRel graphK4PlusPendant.Adj :=
  fun _ _ ↦ decidable_of_iff' _ graphK4PlusPendant_adj

-- Counterexample to literal Intro Prop (2) (`main.tex:305, 312`) at `n = 2`.
/-- At `n = 2`, `graphK4PlusPendant` is connected, has no isolated vertices, `egirth = 3`, and
contains an induced `K_4` (violating `B_{3n-2} = {K_4}`), yet
`aZeroInvariant K (I_Δ ^ 2) = 4 = 3 * 2 - 2`. -/
theorem erratum_intro_prop_2_n2 {K : Type*} [Field K] :
    (∀ v : Fin 5, ∃ w, graphK4PlusPendant.Adj v w) ∧ graphK4PlusPendant.Connected ∧
      graphK4PlusPendant.egirth = 3 ∧
      Nonempty ((⊤ : SimpleGraph (Fin 4)) ↪g graphK4PlusPendant) ∧
      aZeroInvariant K ((graphK4PlusPendant.oneDimComplex.stanleyReisnerIdeal K) ^ 2) =
        (4 : WithBot ℤ) := by
  let Δ : SimpleGraph (Fin 5) := graphK4PlusPendant
  have hnoiso : ∀ v : Fin 5, ∃ w, Δ.Adj v w := by decide
  have hconn : Δ.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hreach3 : ∀ w : Fin 5, Δ.Reachable w 3 := fun w ↦ by
      fin_cases w
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Reachable.refl 3
      · exact SimpleGraph.Adj.reachable (by decide)
    exact (hreach3 u).trans (hreach3 v).symm
  have hg : Δ.egirth = 3 :=
    egirth_eq_three_of_triangle (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have hemb : Nonempty ((⊤ : SimpleGraph (Fin 4)) ↪g Δ) := by
    refine ⟨{ toFun := Fin.castSucc, inj' := Fin.castSucc_injective _, map_rel_iff' := ?_ }⟩
    intro u v
    fin_cases u <;> fin_cases v <;> decide
  have hcf5 : Δ.CliqueFree 5 := by
    intro s hs
    have hsub : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hs.2)
    have h04 : Δ.Adj 0 4 := hs.1 (by simp [hsub]) (by simp [hsub]) (by decide)
    exact absurd h04 (by decide)
  have hcllt : Δ.cliqueNum < 5 := by
    by_contra hlt
    have hge : 5 ≤ Δ.cliqueNum := le_of_not_gt hlt
    obtain ⟨s, hs⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := Δ)
    obtain ⟨t, hts, ht5⟩ := Finset.exists_subset_card_eq (hs.2.symm ▸ hge)
    exact hcf5 t ⟨hs.1.subset (by exact_mod_cast hts), ht5⟩
  let a : Fin 5 →₀ ℕ :=
    Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 4 1
  have ha_not_mem : monomial a (1 : K) ∉ (Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2 := by
    intro hmem
    rw [monomial_mem_pow_iff_exists_list_minimal (isMonomialIdeal_oneDim Δ)] at hmem
    obtain ⟨l, hlen, hmin, hle⟩ := hmem
    match l, hlen with
    | [m₁, m₂], _ =>
      have hdeg_le : m₁.sum (fun _ c ↦ c) + m₂.sum (fun _ c ↦ c) ≤ 4 := by
        have hsum_le : (m₁ + m₂).sum (fun _ c ↦ c) ≤ a.sum (fun _ c ↦ c) := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          exact Finset.sum_le_sum fun i _ ↦ by
            have := hle i
            simpa using this
        have ha_sum : a.sum (fun _ c ↦ c) = 4 := by
          simp [a, Finsupp.sum_fintype, Fin.sum_univ_five]
        have hadd : (m₁ + m₂).sum (fun _ c ↦ c) =
            m₁.sum (fun _ c ↦ c) + m₂.sum (fun _ c ↦ c) :=
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
        omega
      have hm_deg : ∀ m, m ∈ minimalMonomialExponents (Δ.oneDimComplex.stanleyReisnerIdeal K) →
          (m.sum (fun _ c ↦ c) = 2 ∧ 1 ≤ m 4) ∨ m.sum (fun _ c ↦ c) = 3 := by
        intro m hm
        rcases mem_minimalMonomialExponents_oneDim_iff.mp hm with
          ⟨u, v, huv, hnadj, rfl⟩ | ⟨u, v, w, huv, hvw, huw, rfl⟩
        · left
          refine ⟨by simp [Finsupp.sum_add_index', Finsupp.sum_single_index], ?_⟩
          have h4 : u = 4 ∨ v = 4 := by
            fin_cases u <;> fin_cases v <;> simp_all [Δ]
          rcases h4 with rfl | rfl <;> simp
        · right
          simp [Finsupp.sum_add_index', Finsupp.sum_single_index]
      have h1 := hm_deg m₁ (hmin m₁ (by simp))
      have h2 := hm_deg m₂ (hmin m₂ (by simp))
      rcases h1 with ⟨_, h14⟩ | h13
      · rcases h2 with ⟨_, h24⟩ | h23
        · have hle4 := hle 4
          simp [a] at hle4
          omega
        · omega
      · rcases h2 with ⟨h22, _⟩ | h23 <;> omega
  have ha_crit : IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) a := by
    rw [isZeroCriticalExponent_iff (isMonomialIdeal_oneDim_pow_e Δ 2)]
    refine ⟨ha_not_mem, fun v ↦ ⟨1, ?_⟩⟩
    have pair_mem : ∀ u w : Fin 5, u ≠ w → ¬ Δ.Adj u w →
        monomial (Finsupp.single u 1 + Finsupp.single w 1) (1 : K) ∈
          Δ.oneDimComplex.stanleyReisnerIdeal K :=
      fun u w hne hn ↦ monomial_single_add_single_mem_oneDim hne hn
    have tri_mem : ∀ u w z : Fin 5, u ≠ w → u ≠ z → w ≠ z →
        monomial (Finsupp.single u 1 + Finsupp.single w 1 + Finsupp.single z 1) (1 : K) ∈
          Δ.oneDimComplex.stanleyReisnerIdeal K :=
      fun u w z h1 h2 h3 ↦ monomial_triple_mem_oneDim Δ h1 h2 h3
    have mul_mem_sq : ∀ {m₁ m₂ : Fin 5 →₀ ℕ} {v : Fin 5}, m₁ + m₂ ≤ a + Finsupp.single v 1 →
        monomial m₁ (1 : K) ∈ Δ.oneDimComplex.stanleyReisnerIdeal K →
        monomial m₂ (1 : K) ∈ Δ.oneDimComplex.stanleyReisnerIdeal K →
        monomial (a + Finsupp.single v 1) (1 : K) ∈
          (Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2 := by
      intro m₁ m₂ v hle hm₁ hm₂
      refine monomial_one_mem_of_le (α := m₁ + m₂) hle ?_
      rw [pow_two, show monomial (m₁ + m₂) (1 : K) = monomial m₁ 1 * monomial m₂ 1 by
        rw [monomial_mul_monomial, mul_one]]
      exact Ideal.mul_mem_mul hm₁ hm₂
    fin_cases v
    · exact mul_mem_sq (by intro i; fin_cases i <;> simp [a])
        (tri_mem 0 1 2 (by decide) (by decide) (by decide))
        (pair_mem 0 4 (by decide) (by decide))
    · exact mul_mem_sq (by intro i; fin_cases i <;> simp [a])
        (tri_mem 0 1 2 (by decide) (by decide) (by decide))
        (pair_mem 1 4 (by decide) (by decide))
    · exact mul_mem_sq (by intro i; fin_cases i <;> simp [a])
        (tri_mem 0 1 2 (by decide) (by decide) (by decide))
        (pair_mem 2 4 (by decide) (by decide))
    · exact mul_mem_sq (by intro i; fin_cases i <;> simp [a])
        (tri_mem 0 1 3 (by decide) (by decide) (by decide))
        (pair_mem 2 4 (by decide) (by decide))
    · exact mul_mem_sq (by intro i; fin_cases i <;> simp [a])
        (pair_mem 0 4 (by decide) (by decide))
        (pair_mem 1 4 (by decide) (by decide))
  have ha_deg : a.sum (fun _ c ↦ c) = 4 := by
    simp [a, Finsupp.sum_fintype, Fin.sum_univ_five]
  have hup : ∀ b : Fin 5 →₀ ℕ,
      IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) b →
        b.sum (fun _ c ↦ c) ≤ 4 := by
    intro b hb
    have hle5 := sum_le_three_mul_sub_one_of_isZeroCriticalExponent hb
    by_contra hgt
    have hb5 : b.sum (fun _ c ↦ c) = 5 := by omega
    have := five_le_cliqueNum_of_isZeroCriticalExponent_five hb hb5
    omega
  refine ⟨hnoiso, hconn, hg, hemb, ?_⟩
  simpa using aZeroInvariant_eq_coe_nat_e (isMonomialIdeal_oneDim_pow_e Δ 2)
    ⟨a, ha_crit, ha_deg⟩ hup

end ErratumIntroProp2

section ErratumIntroProp34

-- Counterexample (a) to literal Intro Prop (3) (`main.tex:316`): `graphG3ᶜ` at `n = 2`.
/-- At `n = 2`, `graphG3ᶜ` has no isolated vertices, `4 ≤ egirth`, connected complement `graphG3`,
contains induced `graphG3ᶜ` and no `K_3`, yet `aZeroInvariant = ⊥ ≠ 4`. -/
theorem erratum_intro_prop_3_n2 {K : Type*} [Field K] :
    (∀ v : Fin 7, ∃ w, graphG3ᶜ.Adj v w) ∧ 4 ≤ graphG3ᶜ.egirth ∧ (graphG3ᶜ)ᶜ.Connected ∧
      Nonempty (graphG3ᶜ ↪g graphG3ᶜ) ∧ ¬ Nonempty ((⊤ : SimpleGraph (Fin 3)) ↪g graphG3ᶜ) ∧
      aZeroInvariant K ((graphG3ᶜ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) = ⊥ ∧
      aZeroInvariant K ((graphG3ᶜ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) ≠ (4 : WithBot ℤ) := by
  have hnodom : ¬ (graphG3ᶜ)ᶜ.HasDominatingTriangle := by
    rw [compl_compl, SimpleGraph.hasDominatingTriangle_iff]
    decide
  have hbot : aZeroInvariant K ((graphG3ᶜ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) = ⊥ := by
    rw [aZeroInvariant_eq_bot_iff (isMonomialIdeal_oneDim_pow_e graphG3ᶜ 2), ← not_exists,
      (theorem212_sq_critical_iff (K := K) four_le_egirth_compl_graphG3).1]
    exact hnodom
  refine ⟨exists_adj_compl_graphG3, four_le_egirth_compl_graphG3,
    (compl_compl graphG3).symm ▸ graphG3_connected, ⟨SimpleGraph.Embedding.refl⟩,
    not_embedding_triangle_of_four_le_egirth_e four_le_egirth_compl_graphG3, hbot,
    by rw [hbot]; exact WithBot.coe_ne_bot.symm⟩

-- Counterexample (b) to literal Intro Prop (3) (`main.tex:316`): `K_{3,3}` for `3 ≤ n`.
/-- For `3 ≤ n`, `K_{3,3} = ((⊤ : Fin 3) ⊕g (⊤ : Fin 3))ᶜ` has no isolated vertices, `4 ≤ egirth`,
and contains no induced `graphG3ᶜ`, `graphG4ᶜ`, `graphG5ᶜ`, or `K_3`, yet
`aZeroInvariant = 2 * n`. -/
theorem erratum_intro_prop_3_K33 {K : Type*} [Field K] :
    let Δ : SimpleGraph (Fin 3 ⊕ Fin 3) :=
      ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3)))ᶜ
    (∀ v, ∃ w, Δ.Adj v w) ∧ 4 ≤ Δ.egirth ∧
      ¬ Nonempty (graphG3ᶜ ↪g Δ) ∧ ¬ Nonempty (graphG4ᶜ ↪g Δ) ∧ ¬ Nonempty (graphG5ᶜ ↪g Δ) ∧
      ¬ Nonempty ((⊤ : SimpleGraph (Fin 3)) ↪g Δ) ∧
      ∀ n : ℕ, 3 ≤ n →
        aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) =
          ((2 * (n : ℤ) : ℤ) : WithBot ℤ) := by
  intro Δ
  have hnoiso : ∀ v, ∃ w, Δ.Adj v w := by
    intro v
    rcases v with x | y
    · exact ⟨Sum.inr 0, by simp [Δ]⟩
    · exact ⟨Sum.inl 0, by simp [Δ]⟩
  have hcf : Δ.CliqueFree 3 := by
    refine cliqueFree_three_of_forall fun a b c ⟨hab, hac, hbc⟩ ↦ ?_
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> simp [Δ] at hab hac hbc
  have hg : 4 ≤ Δ.egirth := four_le_egirth_of_cliqueFree_three hcf
  have hno3 : ¬ Nonempty (graphG3ᶜ ↪g Δ) := fun ⟨e⟩ ↦ by
    have := Fintype.card_le_of_injective e e.injective
    simp at this
  have hno4 : ¬ Nonempty (graphG4ᶜ ↪g Δ) := fun ⟨e⟩ ↦ by
    have := Fintype.card_le_of_injective e e.injective
    simp at this
  have hno5 : ¬ Nonempty (graphG5ᶜ ↪g Δ) := fun ⟨e⟩ ↦ by
    have := Fintype.card_le_of_injective e e.injective
    simp at this
  have hnok3 : ¬ Nonempty ((⊤ : SimpleGraph (Fin 3)) ↪g Δ) :=
    not_embedding_triangle_of_four_le_egirth_e hg
  refine ⟨hnoiso, hg, hno3, hno4, hno5, hnok3, fun n hn ↦ ?_⟩
  obtain ⟨a, ha, hadeg⟩ := exists_isZeroCriticalExponent_sum_top_two_mul (K := K)
    (s := 3) (t := 3) (le_refl 3) (le_refl 3) hn
  have hα : Δᶜ.indepNum ≤ 2 := indepNum_compl_le_two_of_four_le_egirth hg
  rw [stanleyReisnerIdeal_oneDimComplex_eq_edgeIdeal_compl_of_four_le_egirth K hg]
  have ha' : IsZeroCriticalExponent ((Δᶜ.edgeIdeal K) ^ n) a := by
    simpa [Δ, compl_compl] using ha
  have hup : ∀ b : Fin 3 ⊕ Fin 3 →₀ ℕ,
      IsZeroCriticalExponent ((Δᶜ.edgeIdeal K) ^ n) b → b.sum (fun _ c ↦ c) ≤ 2 * n :=
    fun b hb ↦ sum_le_two_mul_of_isZeroCriticalExponent_edgeIdeal_pow hα hb
  simpa using aZeroInvariant_eq_coe_nat_e (isMonomialIdeal_edgeIdeal_pow_e Δᶜ n)
    ⟨a, ha', hadeg⟩ hup

-- Counterexample to literal Intro Prop (4) (`main.tex:318`): `graphP3` and `(cycleGraph 4)ᶜ`.
/-- Both `graphP3` and `(cycleGraph 4)ᶜ` have no isolated vertices, `4 ≤ egirth`, connected
complements, and contain none of `graphG3ᶜ`, `graphG4ᶜ`, `graphG5ᶜ`, or `K_3`, yet for all
`3 ≤ n`, `aZeroInvariant = ⊥ ≠ 2 * n - 1`. -/
theorem erratum_intro_prop_4 {K : Type*} [Field K] :
    ((∀ v : Fin 4, ∃ w, graphP3.Adj v w) ∧ 4 ≤ graphP3.egirth ∧ graphP3ᶜ.Connected ∧
      ¬ Nonempty (graphG3ᶜ ↪g graphP3) ∧ ¬ Nonempty (graphG4ᶜ ↪g graphP3) ∧
      ¬ Nonempty (graphG5ᶜ ↪g graphP3) ∧ ¬ Nonempty ((⊤ : SimpleGraph (Fin 3)) ↪g graphP3) ∧
      ∀ n : ℕ, 3 ≤ n →
        aZeroInvariant K ((graphP3.oneDimComplex.stanleyReisnerIdeal K) ^ n) = ⊥ ∧
          aZeroInvariant K ((graphP3.oneDimComplex.stanleyReisnerIdeal K) ^ n) ≠
            ((2 * (n : ℤ) - 1 : ℤ) : WithBot ℤ)) ∧
    ((∀ v : Fin 4, ∃ w, (cycleGraph 4)ᶜ.Adj v w) ∧ 4 ≤ (cycleGraph 4)ᶜ.egirth ∧
      ((cycleGraph 4)ᶜ)ᶜ.Connected ∧
      ¬ Nonempty (graphG3ᶜ ↪g (cycleGraph 4)ᶜ) ∧ ¬ Nonempty (graphG4ᶜ ↪g (cycleGraph 4)ᶜ) ∧
      ¬ Nonempty (graphG5ᶜ ↪g (cycleGraph 4)ᶜ) ∧
      ¬ Nonempty ((⊤ : SimpleGraph (Fin 3)) ↪g (cycleGraph 4)ᶜ) ∧
      ∀ n : ℕ, 3 ≤ n →
        aZeroInvariant K (((cycleGraph 4)ᶜ.oneDimComplex.stanleyReisnerIdeal K) ^ n) = ⊥ ∧
          aZeroInvariant K (((cycleGraph 4)ᶜ.oneDimComplex.stanleyReisnerIdeal K) ^ n) ≠
            ((2 * (n : ℤ) - 1 : ℤ) : WithBot ℤ)) := by
  obtain ⟨hP1, hP2, hP3, _, hP5⟩ := erratum_theorem_2_12_three_graphP3 (K := K)
  obtain ⟨hC1, hC2, hC3, _, hC5⟩ := erratum_theorem_2_12_three_compl_C4 (K := K)
  have no7 : ∀ {G : SimpleGraph (Fin 4)} {V₀ : Type} [Fintype V₀] (H : SimpleGraph V₀),
      4 < Fintype.card V₀ → ¬ Nonempty (H ↪g G) := fun H hlt ⟨e⟩ ↦ by
    have := Fintype.card_le_of_injective e e.injective
    simp at this
    omega
  refine ⟨⟨hP1, hP2, hP3, no7 graphG3ᶜ (by simp), no7 graphG4ᶜ (by simp),
    no7 graphG5ᶜ (by simp), not_embedding_triangle_of_four_le_egirth_e hP2, hP5⟩,
    ⟨hC1, hC2, hC3, no7 graphG3ᶜ (by simp), no7 graphG4ᶜ (by simp),
    no7 graphG5ᶜ (by simp), not_embedding_triangle_of_four_le_egirth_e hC2, hC5⟩⟩

end ErratumIntroProp34

end Papers.arxiv_2112_04844
