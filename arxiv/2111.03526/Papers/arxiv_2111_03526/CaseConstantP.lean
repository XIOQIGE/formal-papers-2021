module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juanjo Rué, Maximilian Wötzel, "Normal
   limiting distributions for systems of linear equations in random sets", arXiv:2111.03526,
   https://arxiv.org/abs/2111.03526, DOI: https://doi.org/10.1016/j.laa.2022.05.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03526.PairDecomposition

import Papers.arxiv_2111_03526.BlockDiag

/-!
# Case 1: Asymptotic Normality for Constant Limit Probability `0 < a < 1`

Formalizes Case 1 (`\label{proof: case0<a<1}`) of Section 3 (`\label{sec:mainProofIf}`) of
`solutions-systems-draft_06.tex`: along any subsequence `(ψ k)`
where the inclusion probabilities `(p (ψ k) : ℝ)` converge to a constant `a ∈ (0, 1)`, the
standardized type-`Pset` solution count `stdRV (typeSolCount A Pset b (ψ k))` converges in
distribution to the standard Gaussian law `gaussianReal 0 1`.

## Main declarations

* `tendstoInDistribution_stdRV_typeSolCount_of_tendsto_Ioo`: Case 1 Gaussian
  limit along subsequences `p (ψ k) → a ∈ (0, 1)`.

## Source correspondence

Corresponds to `solutions-systems-draft_06.tex`:
* `\label{proof: case0<a<1}`:
  `tendstoInDistribution_stdRV_typeSolCount_of_tendsto_Ioo`.

## Source notes

No source divergences.
-/

@[expose] public section

namespace Papers.arxiv_2111_03526

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Finset Nat ProbabilityTheory Topology

/-! ### 1. Restriction to nonempty contracted proper solution sets -/

private noncomputable def filterNonemptyPartSet {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) :
    Finset (Finpartition (Finset.univ : Finset (Fin m))) :=
  @Finset.filter _ (fun P ↦ (properSolSet (contractedMatrix A P) b).Nonempty)
    (Classical.decPred _) Pset

private lemma filterNonemptyPartSet_def {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) :
    filterNonemptyPartSet A Pset b =
      @Finset.filter _ (fun P ↦ (properSolSet (contractedMatrix A P) b).Nonempty)
        (Classical.decPred _) Pset := rfl

private lemma mem_filterNonemptyPartSet {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    {P : Finpartition (Finset.univ : Finset (Fin m))} :
    P ∈ filterNonemptyPartSet A Pset b ↔
      P ∈ Pset ∧ (properSolSet (contractedMatrix A P) b).Nonempty := by
  rw [filterNonemptyPartSet_def, @Finset.mem_filter _ _ (Classical.decPred _)]

private lemma typeSolFinset_filterNonemptyPartSet {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n : ℕ) :
    typeSolFinset A Pset b n = typeSolFinset A (filterNonemptyPartSet A Pset b) b n := by
  ext x
  simp only [mem_typeSolFinset, mem_filterNonemptyPartSet]
  refine ⟨fun ⟨hx0, hxP, hxI⟩ ↦ ⟨hx0, ⟨hxP, ?_⟩, hxI⟩, fun ⟨hx0, hxP, hxI⟩ ↦ ⟨hx0, hxP.1, hxI⟩⟩
  rw [← nonempty_typeSolSet_singleton_iff_nonempty_properSolSet_contractedMatrix]
  exact ⟨x, mem_typeSolSet.mpr ⟨hx0, Finset.mem_singleton.mpr rfl⟩⟩

private lemma typeSolCount_filterNonemptyPartSet {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n : ℕ) :
    typeSolCount A Pset b n = typeSolCount A (filterNonemptyPartSet A Pset b) b n := by
  ext S
  rw [typeSolCount_def, typeSolCount_def, typeSolFinset_filterNonemptyPartSet]

private lemma bot_mem_filterNonemptyPartSet {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    (hA : IsPositive A) (hb : (solSet A b).Nonempty)
    (hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin m))) ∈ Pset) :
    (⊥ : Finpartition (Finset.univ : Finset (Fin m))) ∈ filterNonemptyPartSet A Pset b := by
  refine mem_filterNonemptyPartSet.mpr ⟨hbot, ?_⟩
  rw [← nonempty_typeSolSet_singleton_iff_nonempty_properSolSet_contractedMatrix,
    typeSolSet_singleton_bot]
  obtain ⟨c, hc0, N₀, hN₀⟩ := exists_pos_mul_pow_le_card_properSolFinset hA hb
  let n : ℕ := max N₀ 1
  have hn1 : 1 ≤ n := le_max_right N₀ 1
  have hpos_real : (0 : ℝ) < (#(properSolFinset A b n) : ℝ) := by
    have hpow : (0 : ℝ) < c * (n : ℝ) ^ (Fintype.card (Fin m) - intRank A) :=
      mul_pos hc0 (pow_pos (Nat.cast_pos.mpr hn1) _)
    exact hpow.trans_le (hN₀ n (le_max_left N₀ 1))
  have hcard_pos : 0 < #(properSolFinset A b n) := by exact_mod_cast hpos_real
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard_pos
  exact ⟨x, mem_properSolSet.mpr ⟨(mem_properSolFinset.mp hx).1, (mem_properSolFinset.mp hx).2.1⟩⟩

/-! ### 2. Variance vs `#𝔖_2` comparison and `#𝔖_2` lower bound -/

private lemma mul_card_goodTupleFinset_le_variance_typeSolCount {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n : ℕ)
    (q : unitInterval) :
    (q : ℝ) ^ (2 * m) * (1 - (q : ℝ)) * (#(goodTupleFinset A Pset b n 2) : ℝ) ≤
      Var[typeSolCount A Pset b n; randIntSet n q] := by
  rw [variance_typeSolCount_eq_sum_goodTupleFinset_two]
  calc (q : ℝ) ^ (2 * m) * (1 - (q : ℝ)) * (#(goodTupleFinset A Pset b n 2) : ℝ)
      = ∑ _χ ∈ goodTupleFinset A Pset b n 2, (q : ℝ) ^ (2 * m) * (1 - (q : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ χ ∈ goodTupleFinset A Pset b n 2, pairCov q (solImg (χ 0)) (solImg (χ 1)) := by
        refine Finset.sum_le_sum fun χ hχ ↦ ?_
        obtain ⟨j, hj0, hdj⟩ := (mem_goodTupleFinset.mp hχ).2 0
        have hj1 : j = 1 := by fin_cases j <;> simp_all
        subst hj1
        have hcov := pow_mul_one_sub_le_pairCov q hdj
        have hcard : #(solImg (χ 0)) + #(solImg (χ 1)) - 1 ≤ 2 * m := by
          have h0 : #(solImg (χ 0)) ≤ m := by
            simpa [Fintype.card_fin] using card_solImg_le (χ 0)
          have h1 : #(solImg (χ 1)) ≤ m := by
            simpa [Fintype.card_fin] using card_solImg_le (χ 1)
          omega
        have hpow : (q : ℝ) ^ (2 * m) ≤ (q : ℝ) ^ (#(solImg (χ 0)) + #(solImg (χ 1)) - 1) :=
          pow_le_pow_of_le_one q.2.1 q.2.2 hcard
        exact (mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr q.2.2)).trans hcov

private lemma intRank_add_two_le_of_isAbundant {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    (hAb : IsAbundant A) : intRank A + 2 ≤ m := by
  have hm3 : 3 ≤ m := hAb.three_le_cols
  have hle := hAb.intRank_le_compl_add_sub_two (Q := Finset.univ)
    (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  rw [Finset.compl_univ, intRank_colSubmatrix_empty, Finset.card_univ, Fintype.card_fin,
    zero_add] at hle
  omega

private lemma exists_pos_mul_pow_le_card_goodTupleFinset_two {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ} {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))}
    {b : Fin r → ℤ} (hA : IsPositive A) (hAb : IsAbundant A) (hb : (solSet A b).Nonempty)
    (hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin m))) ∈ Pset) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      c * (n : ℝ) ^ (2 * (m - intRank A - 1) + 1) ≤ (#(goodTupleFinset A Pset b n 2) : ℝ) := by
  have hm3 : 3 ≤ m := hAb.three_le_cols
  have hrk2 : intRank A + 2 ≤ m := intRank_add_two_le_of_isAbundant hAb
  let q₀ : Fin m := ⟨0, by omega⟩
  let Q : Finset (Fin m) := {q₀}
  have hQ1 : #Q = 1 := Finset.card_singleton q₀
  have hcomp_pos : IsPositive (compoundedSelf A Q) :=
    isPositive_compoundedSelf_of_isAbundant_card_eq_one hA hAb hQ1
  have hcomp_ne : (solSet (compoundedSelf A Q) (Fin.append b b)).Nonempty :=
    nonempty_solSet_compoundedSelf hb Q
  obtain ⟨c, hc0, N₀, hN₀⟩ := exists_pos_mul_pow_le_card_properSolFinset hcomp_pos hcomp_ne
  have hrk_compl : intRank (colSubmatrix A Qᶜ) = intRank A := by
    have hcompl : Qᶜ = Finset.univ.erase q₀ := by ext j; simp [Q]
    rw [hcompl, hA.intRank_erase_eq q₀]
  have hrk_comp : intRank (compoundedSelf A Q) = 2 * intRank A := by
    rw [intRank_compoundedSelf, hrk_compl]; ring
  have hexp : Fintype.card (Fin (m + m - #Q)) - intRank (compoundedSelf A Q) =
      2 * (m - intRank A - 1) + 1 := by
    calc Fintype.card (Fin (m + m - #Q)) - intRank (compoundedSelf A Q)
        = (m + m - #Q) - 2 * intRank A := by rw [Fintype.card_fin, hrk_comp]
      _ = 2 * (m - intRank A - 1) + 1 := by rw [hQ1]; omega
  rw [hexp] at hN₀
  refine ⟨c, hc0, N₀, fun n hn ↦ (hN₀ n hn).trans ?_⟩
  let idQ : ↥Q ↪ Fin m := Function.Embedding.subtype _
  let e := compoundedProperSolEquiv A A Q idQ b b (intInterval n : Set ℤ)
  let toPair : (Fin (m + m - #Q) → ℤ) → (Fin 2 → Fin m → ℤ) := fun z i ↦
    if i = 0 then z ∘ compLeftEmb Q idQ else z ∘ compRightEmb Q idQ
  have hmaps : Set.MapsTo toPair (properSolFinset (compoundedSelf A Q) (Fin.append b b) n)
      (goodTupleFinset A Pset b n 2) := by
    intro z hz
    rw [Finset.mem_coe, mem_properSolFinset] at hz
    have hz_prop : z ∈ properSolSet (compounded A A Q idQ) (Fin.append b b) := by
      rw [← compoundedSelf_def]; exact mem_properSolSet.mpr ⟨hz.1, hz.2.1⟩
    have hz_int : ∀ k, z k ∈ (intInterval n : Set ℤ) := fun k ↦
      Finset.mem_coe.mpr (mem_intInterval.mpr (hz.2.2 k))
    let pxy := e ⟨z, hz_prop, hz_int⟩
    have hpxy_eq : pxy.1 = (z ∘ compLeftEmb Q idQ, z ∘ compRightEmb Q idQ) := by simp [pxy, e]
    have hx_prop : (z ∘ compLeftEmb Q idQ) ∈ properSolSet A b := by
      have h := pxy.2.1; rwa [hpxy_eq] at h
    have hy_prop : (z ∘ compRightEmb Q idQ) ∈ properSolSet A b := by
      have h := pxy.2.2.1; rwa [hpxy_eq] at h
    have hx_int : ∀ j, (z ∘ compLeftEmb Q idQ) j ∈ (intInterval n : Set ℤ) := by
      have h := pxy.2.2.2.1; rwa [hpxy_eq] at h
    have hy_int : ∀ j, (z ∘ compRightEmb Q idQ) j ∈ (intInterval n : Set ℤ) := by
      have h := pxy.2.2.2.2.1; rwa [hpxy_eq] at h
    have hovl : ¬ Disjoint (solImg (z ∘ compLeftEmb Q idQ)) (solImg (z ∘ compRightEmb Q idQ)) := by
      have hmatch := pxy.2.2.2.2.2
      rw [hpxy_eq] at hmatch
      have heq_q0 : (z ∘ compLeftEmb Q idQ) q₀ = (z ∘ compRightEmb Q idQ) q₀ :=
        (hmatch q₀ q₀).mpr ⟨Finset.mem_singleton_self q₀, rfl⟩
      exact Finset.not_disjoint_iff.mpr ⟨(z ∘ compLeftEmb Q idQ) q₀,
        mem_solImg.mpr ⟨q₀, rfl⟩, mem_solImg.mpr ⟨q₀, heq_q0.symm⟩⟩
    rw [Finset.mem_coe, mem_goodTupleFinset]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · simp only [toPair, mem_typeSolFinset]
        exact ⟨hx_prop.1, (solFinpartition_eq_bot_iff_injective.mpr hx_prop.2).symm ▸ hbot,
          fun j ↦ mem_intInterval.mp (Finset.mem_coe.mp (hx_int j))⟩
      · simp only [toPair, mem_typeSolFinset]
        exact ⟨hy_prop.1, (solFinpartition_eq_bot_iff_injective.mpr hy_prop.2).symm ▸ hbot,
          fun j ↦ mem_intInterval.mp (Finset.mem_coe.mp (hy_int j))⟩
    · fin_cases i
      · exact ⟨1, by decide, by simpa [toPair] using hovl⟩
      · exact ⟨0, by decide, by simpa [toPair] using fun h ↦ hovl h.symm⟩
  have hinj : Set.InjOn toPair (properSolFinset (compoundedSelf A Q) (Fin.append b b) n) := by
    intro z₁ hz₁ z₂ hz₂ hpair
    rw [Finset.mem_coe, mem_properSolFinset] at hz₁ hz₂
    have hz₁_prop : z₁ ∈ properSolSet (compounded A A Q idQ) (Fin.append b b) := by
      rw [← compoundedSelf_def]; exact mem_properSolSet.mpr ⟨hz₁.1, hz₁.2.1⟩
    have hz₂_prop : z₂ ∈ properSolSet (compounded A A Q idQ) (Fin.append b b) := by
      rw [← compoundedSelf_def]; exact mem_properSolSet.mpr ⟨hz₂.1, hz₂.2.1⟩
    have hL : z₁ ∘ compLeftEmb Q idQ = z₂ ∘ compLeftEmb Q idQ := by
      simpa [toPair] using congrFun hpair 0
    have hR : z₁ ∘ compRightEmb Q idQ = z₂ ∘ compRightEmb Q idQ := by
      simpa [toPair] using congrFun hpair 1
    have he_eq : e ⟨z₁, hz₁_prop, fun k ↦ Finset.mem_coe.mpr (mem_intInterval.mpr (hz₁.2.2 k))⟩ =
        e ⟨z₂, hz₂_prop, fun k ↦ Finset.mem_coe.mpr (mem_intInterval.mpr (hz₂.2.2 k))⟩ := by
      apply Subtype.ext; simp only [e, compoundedProperSolEquiv_apply, hL, hR]
    exact congrArg Subtype.val (e.injective he_eq)
  exact_mod_cast Finset.card_le_card_of_injOn toPair hmaps hinj

/-! ### 3. Graph deletion lemma and fiber-induction bounds on `#𝔖_k` and `#(𝔖_k \ 𝔖'_k)` -/

private lemma exists_succAbove_mem_goodTupleFinset {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))}
    {b : Fin r → ℤ} {n k : ℕ} {χ : Fin (k + 1) → Fin m → ℤ}
    (hgood : χ ∈ goodTupleFinset A Pset b n (k + 1))
    (hnot : χ ∉ pairedTupleFinset A Pset b n (k + 1)) :
    ∃ i : Fin (k + 1), (fun j : Fin k ↦ χ (i.succAbove j)) ∈ goodTupleFinset A Pset b n k := by
  rw [mem_goodTupleFinset] at hgood
  by_contra hnone
  push Not at hnone
  have hhas (i : Fin (k + 1)) :
      ∃ j₀ : Fin k, ∀ j : Fin k, j ≠ j₀ →
        Disjoint (solImg (χ (i.succAbove j₀))) (solImg (χ (i.succAbove j))) := by
    have hi := hnone i
    rw [mem_goodTupleFinset] at hi
    push Not at hi
    exact hi (fun j ↦ hgood.1 (i.succAbove j))
  choose j₀ hj₀ using hhas
  let f : Fin (k + 1) → Fin (k + 1) := fun i ↦ i.succAbove (j₀ i)
  have hf_ne (i : Fin (k + 1)) : f i ≠ i := Fin.succAbove_ne i (j₀ i)
  have hf_disj (i a : Fin (k + 1)) (hai : a ≠ i) (haf : a ≠ f i) :
      Disjoint (solImg (χ (f i))) (solImg (χ a)) := by
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hai
    exact hj₀ i j fun h ↦ haf (congrArg i.succAbove h)
  have hf_ovl (i : Fin (k + 1)) : ¬ Disjoint (solImg (χ (f i))) (solImg (χ i)) := by
    obtain ⟨a, ha_ne, ha_ovl⟩ := hgood.2 (f i)
    by_cases hai : a = i
    · rw [hai] at ha_ovl; exact ha_ovl
    · exact absurd (hf_disj i a hai ha_ne) ha_ovl
  have hf_uniq (i : Fin (k + 1)) :
      ∃! a : Fin (k + 1), a ≠ f i ∧ ¬ Disjoint (solImg (χ (f i))) (solImg (χ a)) := by
    refine ⟨i, ⟨(hf_ne i).symm, hf_ovl i⟩, fun a ⟨haf, ha_ovl⟩ ↦ ?_⟩
    by_contra hai
    exact ha_ovl (hf_disj i a hai haf)
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    have h1 : i₁ ≠ f i₁ ∧ ¬ Disjoint (solImg (χ (f i₁))) (solImg (χ i₁)) :=
      ⟨(hf_ne i₁).symm, hf_ovl i₁⟩
    have h2 : i₂ ≠ f i₁ ∧ ¬ Disjoint (solImg (χ (f i₁))) (solImg (χ i₂)) := by
      rw [heq]; exact ⟨(hf_ne i₂).symm, hf_ovl i₂⟩
    exact (hf_uniq i₁).unique h1 h2
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
  apply hnot
  rw [mem_pairedTupleFinset]
  refine ⟨hgood.1, fun v ↦ ?_⟩
  obtain ⟨i, rfl⟩ := hf_surj v
  exact hf_uniq i

private lemma card_goodTuple_sdiff_paired_le {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))}
    (hP : Pset ⊆ posPartSet A) (b : Fin r → ℤ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (#(goodTupleFinset A Pset b n (k + 1) \ pairedTupleFinset A Pset b n (k + 1)) : ℝ) ≤
        C * (n : ℝ) ^ (m - intRank A - 1) * (#(goodTupleFinset A Pset b n k) : ℝ) := by
  classical
  obtain ⟨C₀, hC₀, hbound⟩ := exists_card_filter_typeSolFinset_inter_nonempty_le hP b (k * m)
  refine ⟨((k + 1 : ℕ) : ℝ) * C₀, by positivity, fun n ↦ ?_⟩
  let S := goodTupleFinset A Pset b n (k + 1) \ pairedTupleFinset A Pset b n (k + 1)
  let Z (υ : Fin k → Fin m → ℤ) : Finset ℤ := Finset.univ.biUnion fun j : Fin k ↦ solImg (υ j)
  let extAt (i : Fin (k + 1)) (υ : Fin k → Fin m → ℤ) : Finset (Fin (k + 1) → Fin m → ℤ) :=
    ((typeSolFinset A Pset b n).filter fun x ↦ ∃ c : Fin m, x c ∈ Z υ).image
      (Fin.insertNth i · υ)
  have hsub : S ⊆ (Finset.univ : Finset (Fin (k + 1))).biUnion fun i ↦
      (goodTupleFinset A Pset b n k).biUnion (extAt i) := by
    intro χ hχ
    rw [Finset.mem_sdiff] at hχ
    obtain ⟨i, hi⟩ := exists_succAbove_mem_goodTupleFinset hχ.1 hχ.2
    let υ : Fin k → Fin m → ℤ := fun j ↦ χ (i.succAbove j)
    obtain ⟨j', hj'i, hdj⟩ := (mem_goodTupleFinset.mp hχ.1).2 i
    obtain ⟨j₀, rfl⟩ := Fin.exists_succAbove_eq hj'i
    obtain ⟨z, hzi, hzj₀⟩ := Finset.not_disjoint_iff.mp hdj
    obtain ⟨c, rfl⟩ := mem_solImg.mp hzi
    have hcZ : χ i c ∈ Z υ := Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _, hzj₀⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨υ, hi, ?_⟩⟩
    refine Finset.mem_image.mpr ⟨χ i, Finset.mem_filter.mpr
      ⟨(mem_goodTupleFinset.mp hχ.1).1 i, c, hcZ⟩, ?_⟩
    exact Fin.insertNth_eq_iff.mpr ⟨rfl, rfl⟩
  have hZ_card (υ : Fin k → Fin m → ℤ) : #(Z υ) ≤ k * m := by
    calc #(Z υ) ≤ ∑ j : Fin k, #(solImg (υ j)) := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin k, m := Finset.sum_le_sum fun j _ ↦ by
          simpa [Fintype.card_fin] using card_solImg_le (υ j)
      _ = k * m := by simp
  have hcard_real : (#S : ℝ) ≤ ∑ _i : Fin (k + 1), ∑ υ ∈ goodTupleFinset A Pset b n k,
      C₀ * (n : ℝ) ^ (m - intRank A - 1) := by
    have hnat : #S ≤ ∑ i : Fin (k + 1), ∑ υ ∈ goodTupleFinset A Pset b n k,
        #((typeSolFinset A Pset b n).filter fun x ↦ ∃ c : Fin m, x c ∈ Z υ) := by
      calc #S ≤ #((Finset.univ : Finset (Fin (k + 1))).biUnion fun i ↦
              (goodTupleFinset A Pset b n k).biUnion (extAt i)) := Finset.card_le_card hsub
        _ ≤ ∑ i : Fin (k + 1), #((goodTupleFinset A Pset b n k).biUnion (extAt i)) :=
            Finset.card_biUnion_le
        _ ≤ ∑ i : Fin (k + 1), ∑ υ ∈ goodTupleFinset A Pset b n k, #(extAt i υ) :=
            Finset.sum_le_sum fun i _ ↦ Finset.card_biUnion_le
        _ ≤ ∑ i : Fin (k + 1), ∑ υ ∈ goodTupleFinset A Pset b n k,
              #((typeSolFinset A Pset b n).filter fun x ↦ ∃ c : Fin m, x c ∈ Z υ) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun υ _ ↦ Finset.card_image_le
    refine (Nat.cast_le (α := ℝ)).mpr hnat |>.trans ?_
    push_cast
    refine Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun υ _ ↦ ?_
    exact hbound n (Z υ) (hZ_card υ)
  calc (#S : ℝ)
      ≤ ∑ _i : Fin (k + 1), ∑ _υ ∈ goodTupleFinset A Pset b n k,
          C₀ * (n : ℝ) ^ (m - intRank A - 1) := hcard_real
    _ = ((k + 1 : ℕ) : ℝ) * C₀ * (n : ℝ) ^ (m - intRank A - 1) *
          (#(goodTupleFinset A Pset b n k) : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma pairedTupleFinset_odd {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n t : ℕ) :
    pairedTupleFinset A Pset b n (2 * t + 1) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro χ hχ
  obtain ⟨σ, hσ, -⟩ := existsUnique_fpfInvolution_of_mem_pairedTupleFinset hχ
  rw [fpfInvolutionFinset_odd] at hσ
  exact Finset.notMem_empty σ hσ.1

private lemma card_pairedTupleFinset_two_mul_le {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n t : ℕ) :
    #(pairedTupleFinset A Pset b n (2 * t)) ≤
      #(fpfInvolutionFinset (2 * t)) * (#(goodTupleFinset A Pset b n 2)) ^ t := by
  classical
  have hsub : pairedTupleFinset A Pset b n (2 * t) ⊆
      (fpfInvolutionFinset (2 * t)).biUnion fun σ ↦
        (pairedTupleFinset A Pset b n (2 * t)).filter
          (fun χ ↦ ∀ i, ¬ Disjoint (solImg (χ i)) (solImg (χ (σ i)))) := by
    intro χ hχ
    obtain ⟨σ, ⟨hσ, hdj⟩, _⟩ := existsUnique_fpfInvolution_of_mem_pairedTupleFinset hχ
    exact Finset.mem_biUnion.mpr ⟨σ, hσ, Finset.mem_filter.mpr ⟨hχ, hdj⟩⟩
  have hcard_per_sigma (σ : Equiv.Perm (Fin (2 * t))) (hσ : σ ∈ fpfInvolutionFinset (2 * t)) :
      #((pairedTupleFinset A Pset b n (2 * t)).filter
        (fun χ ↦ ∀ i, ¬ Disjoint (solImg (χ i)) (solImg (χ (σ i))))) ≤
        (#(goodTupleFinset A Pset b n 2)) ^ t := by
    have hσp := mem_fpfInvolutionFinset.mp hσ
    let R : Finset (Fin (2 * t)) := Finset.univ.filter fun i ↦ i < σ i
    let R' : Finset (Fin (2 * t)) := Finset.univ.filter fun i ↦ σ i < i
    have hdj_RR' : Disjoint R R' := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, R'] at h1 h2
      omega
    have hun_RR' : R ∪ R' = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, R, R']
      exact lt_or_gt_of_ne (hσp i).2.symm
    have hcard_RR' : #R = #R' := by
      refine Finset.card_bij (fun i _ ↦ σ i)
        (fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, R'] at hi ⊢
          rw [(hσp i).1]; exact hi)
        (fun _ _ _ _ h ↦ σ.injective h)
        (fun j hj ↦ ⟨σ j, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, R'] at hj ⊢
          rw [(hσp j).1]; exact hj, (hσp j).1⟩)
    have hR_card : #R = t := by
      have hsum : #R + #R' = 2 * t := by
        rw [← Finset.card_union_of_disjoint hdj_RR', hun_RR', Finset.card_univ, Fintype.card_fin]
      omega
    let projPair (χ : Fin (2 * t) → Fin m → ℤ) (i : ↥R) (b : Fin 2) : Fin m → ℤ :=
      if b = 0 then χ i.1 else χ (σ i.1)
    have hmaps : Set.MapsTo projPair
        ((pairedTupleFinset A Pset b n (2 * t)).filter
          (fun χ ↦ ∀ i, ¬ Disjoint (solImg (χ i)) (solImg (χ (σ i)))))
        (Fintype.piFinset fun _ : ↥R ↦ goodTupleFinset A Pset b n 2) := by
      intro χ hχ
      rw [Finset.mem_coe, Finset.mem_filter, mem_pairedTupleFinset] at hχ
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      rw [mem_goodTupleFinset]
      refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
      · fin_cases c <;> simp [projPair, hχ.1.1]
      · fin_cases c
        · exact ⟨1, by decide, by simpa [projPair] using hχ.2 i.1⟩
        · exact ⟨0, by decide, by simpa [projPair] using fun h ↦ hχ.2 i.1 h.symm⟩
    have hinj : Set.InjOn projPair
        ((pairedTupleFinset A Pset b n (2 * t)).filter
          (fun χ ↦ ∀ i, ¬ Disjoint (solImg (χ i)) (solImg (χ (σ i))))) := by
      intro χ₁ _ χ₂ _ hpair
      ext j c
      rcases lt_or_gt_of_ne (hσp j).2.symm with hj | hj
      · have hjR : j ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        have h := congrFun (congrFun hpair ⟨j, hjR⟩) 0
        simpa [projPair] using congrFun h c
      · have hsjR : σ j ∈ R := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hσp j).1, R]
          exact hj
        have h := congrFun (congrFun hpair ⟨σ j, hsjR⟩) 1
        simpa [projPair, (hσp j).1] using congrFun h c
    calc #((pairedTupleFinset A Pset b n (2 * t)).filter
            (fun χ ↦ ∀ i, ¬ Disjoint (solImg (χ i)) (solImg (χ (σ i)))))
        ≤ #(Fintype.piFinset fun _ : ↥R ↦ goodTupleFinset A Pset b n 2) :=
          Finset.card_le_card_of_injOn projPair hmaps hinj
      _ = (#(goodTupleFinset A Pset b n 2)) ^ t := by
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
            hR_card]
  calc #(pairedTupleFinset A Pset b n (2 * t))
      ≤ #((fpfInvolutionFinset (2 * t)).biUnion fun σ ↦
          (pairedTupleFinset A Pset b n (2 * t)).filter
            (fun χ ↦ ∀ i, ¬ Disjoint (solImg (χ i)) (solImg (χ (σ i))))) :=
          Finset.card_le_card hsub
    _ ≤ ∑ σ ∈ fpfInvolutionFinset (2 * t),
          #((pairedTupleFinset A Pset b n (2 * t)).filter
            (fun χ ↦ ∀ i, ¬ Disjoint (solImg (χ i)) (solImg (χ (σ i))))) :=
          Finset.card_biUnion_le
    _ ≤ ∑ _σ ∈ fpfInvolutionFinset (2 * t), (#(goodTupleFinset A Pset b n 2)) ^ t :=
          Finset.sum_le_sum fun σ hσ ↦ hcard_per_sigma σ hσ
    _ = #(fpfInvolutionFinset (2 * t)) * (#(goodTupleFinset A Pset b n 2)) ^ t := by
          rw [Finset.sum_const, smul_eq_mul]

private lemma tendsto_pow_div_sqrt_card_goodTupleFinset_zero {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ} {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))}
    {b : Fin r → ℤ} (hA : IsPositive A) (hAb : IsAbundant A) (hb : (solSet A b).Nonempty)
    (hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin m))) ∈ Pset) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (m - intRank A - 1) / Real.sqrt (#(goodTupleFinset A Pset b n 2) : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨c_lb, hc_lb, N₀, hN₀⟩ :=
    exists_pos_mul_pow_le_card_goodTupleFinset_two hA hAb hb hbot
  let d : ℕ := m - intRank A - 1
  have hsqrt_inv :
      Tendsto (fun n : ℕ ↦ (Real.sqrt c_lb)⁻¹ * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa only [mul_zero] using h1.const_mul (Real.sqrt c_lb)⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_inv
    (Eventually.of_forall fun n ↦
      div_nonneg (pow_nonneg (Nat.cast_nonneg n) _) (Real.sqrt_nonneg _))
    ?_
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hcard := hN₀ n ((le_max_left N₀ 1).trans hn)
  have hsqrt_pow : Real.sqrt (c_lb * (n : ℝ) ^ (2 * d + 1)) =
      Real.sqrt c_lb * ((n : ℝ) ^ d * Real.sqrt (n : ℝ)) := by
    rw [Real.sqrt_mul hc_lb.le, pow_succ, mul_comm 2 d, pow_mul,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hn_pos.le _)]
  have hsqrt_le : Real.sqrt c_lb * ((n : ℝ) ^ d * Real.sqrt (n : ℝ)) ≤
      Real.sqrt (#(goodTupleFinset A Pset b n 2) : ℝ) := by
    rw [← hsqrt_pow]
    exact Real.sqrt_le_sqrt hcard
  have hden_pos : 0 < Real.sqrt c_lb * ((n : ℝ) ^ d * Real.sqrt (n : ℝ)) :=
    mul_pos (Real.sqrt_pos.mpr hc_lb) (mul_pos (pow_pos hn_pos d) (Real.sqrt_pos.mpr hn_pos))
  calc (n : ℝ) ^ d / Real.sqrt (#(goodTupleFinset A Pset b n 2) : ℝ)
      ≤ (n : ℝ) ^ d / (Real.sqrt c_lb * ((n : ℝ) ^ d * Real.sqrt (n : ℝ))) :=
        div_le_div_of_nonneg_left (pow_nonneg hn_pos.le d) hden_pos hsqrt_le
    _ = (Real.sqrt c_lb)⁻¹ * (Real.sqrt (n : ℝ))⁻¹ := by
        have hnd : (n : ℝ) ^ d ≠ 0 := (pow_pos hn_pos d).ne'
        have hsc : Real.sqrt c_lb ≠ 0 := (Real.sqrt_pos.mpr hc_lb).ne'
        have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        field_simp [hnd, hsc, hsn]

private lemma goodTupleFinset_bound_and_sdiff_tendsto {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ} {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))}
    {b : Fin r → ℤ} (hA : IsPositive A) (hAb : IsAbundant A) (hb : (solSet A b).Nonempty)
    (hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin m))) ∈ Pset) (hP : Pset ⊆ posPartSet A) :
    ∀ k : ℕ,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
        (#(goodTupleFinset A Pset b n k) : ℝ) ≤
          C * (#(goodTupleFinset A Pset b n 2) : ℝ) ^ ((k : ℝ) / 2)) ∧
      Tendsto (fun n : ℕ ↦
        (#(goodTupleFinset A Pset b n k \ pairedTupleFinset A Pset b n k) : ℝ) /
          (#(goodTupleFinset A Pset b n 2) : ℝ) ^ ((k : ℝ) / 2)) atTop (𝓝 0) := by
  obtain ⟨c_lb, hc_lb, N₀, hN₀⟩ :=
    exists_pos_mul_pow_le_card_goodTupleFinset_two hA hAb hb hbot
  have hs₂_pos : ∀ᶠ n in atTop, (0 : ℝ) < (#(goodTupleFinset A Pset b n 2) : ℝ) := by
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
    have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
    have hpow : (0 : ℝ) < c_lb * (n : ℝ) ^ (2 * (m - intRank A - 1) + 1) :=
      mul_pos hc_lb (pow_pos (Nat.cast_pos.mpr hn1) _)
    exact hpow.trans_le (hN₀ n ((le_max_left N₀ 1).trans hn))
  intro k
  induction k with
  | zero =>
    refine ⟨⟨1, zero_le_one, Eventually.of_forall fun n ↦ ?_⟩, ?_⟩
    · have hcard0 : #(goodTupleFinset A Pset b n 0) ≤ 1 := by
        calc #(goodTupleFinset A Pset b n 0)
            ≤ #(Finset.univ : Finset (Fin 0 → Fin m → ℤ)) := Finset.card_le_univ _
          _ = 1 := by simp
      have hcast : (#(goodTupleFinset A Pset b n 0) : ℝ) ≤ 1 := by exact_mod_cast hcard0
      simpa using hcast
    · have hemp (n : ℕ) :
          goodTupleFinset A Pset b n 0 \ pairedTupleFinset A Pset b n 0 = ∅ := by
        rw [Finset.sdiff_eq_empty_iff_subset]
        intro χ hχ
        rw [mem_pairedTupleFinset]
        exact ⟨(mem_goodTupleFinset.mp hχ).1, fun i ↦ i.elim0⟩
      simp_rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
      exact tendsto_const_nhds
  | succ k ih =>
    obtain ⟨C_k, hC_k, hbound_k⟩ := ih.1
    obtain ⟨C_fib, hC_fib, hfib⟩ := card_goodTuple_sdiff_paired_le hP b k
    have hsdiff_tend : Tendsto (fun n : ℕ ↦
        (#(goodTupleFinset A Pset b n (k + 1) \ pairedTupleFinset A Pset b n (k + 1)) : ℝ) /
          (#(goodTupleFinset A Pset b n 2) : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) atTop (𝓝 0) := by
      have hratio : Tendsto (fun n : ℕ ↦ (C_fib * C_k) *
          ((n : ℝ) ^ (m - intRank A - 1) / Real.sqrt (#(goodTupleFinset A Pset b n 2) : ℝ)))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_div_sqrt_card_goodTupleFinset_zero hA hAb hb hbot).const_mul (C_fib * C_k)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hratio
        (Eventually.of_forall fun n ↦
          div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        ?_
      filter_upwards [hs₂_pos, hbound_k] with n hpos hbk
      have hden_split : (#(goodTupleFinset A Pset b n 2) : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) =
          (#(goodTupleFinset A Pset b n 2) : ℝ) ^ ((k : ℝ) / 2) *
            Real.sqrt (#(goodTupleFinset A Pset b n 2) : ℝ) := by
        have hexp : ((k + 1 : ℕ) : ℝ) / 2 = (k : ℝ) / 2 + 1 / 2 := by push_cast; ring
        rw [hexp, Real.rpow_add hpos, Real.sqrt_eq_rpow]
      have hden_pos : 0 < (#(goodTupleFinset A Pset b n 2) : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) :=
        Real.rpow_pos_of_pos hpos _
      have hnum : (#(goodTupleFinset A Pset b n (k + 1) \
          pairedTupleFinset A Pset b n (k + 1)) : ℝ) ≤
          C_fib * C_k * (n : ℝ) ^ (m - intRank A - 1) *
            (#(goodTupleFinset A Pset b n 2) : ℝ) ^ ((k : ℝ) / 2) := by
        calc (#(goodTupleFinset A Pset b n (k + 1) \
              pairedTupleFinset A Pset b n (k + 1)) : ℝ)
            ≤ C_fib * (n : ℝ) ^ (m - intRank A - 1) * (#(goodTupleFinset A Pset b n k) : ℝ) :=
              hfib n
          _ ≤ C_fib * (n : ℝ) ^ (m - intRank A - 1) *
                (C_k * (#(goodTupleFinset A Pset b n 2) : ℝ) ^ ((k : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left hbk (mul_nonneg hC_fib (pow_nonneg (Nat.cast_nonneg n) _))
          _ = C_fib * C_k * (n : ℝ) ^ (m - intRank A - 1) *
                (#(goodTupleFinset A Pset b n 2) : ℝ) ^ ((k : ℝ) / 2) := by ring
      calc (#(goodTupleFinset A Pset b n (k + 1) \
            pairedTupleFinset A Pset b n (k + 1)) : ℝ) /
            (#(goodTupleFinset A Pset b n 2) : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)
          ≤ (C_fib * C_k * (n : ℝ) ^ (m - intRank A - 1) *
              (#(goodTupleFinset A Pset b n 2) : ℝ) ^ ((k : ℝ) / 2)) /
              (#(goodTupleFinset A Pset b n 2) : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
        _ = (C_fib * C_k) * ((n : ℝ) ^ (m - intRank A - 1) /
              Real.sqrt (#(goodTupleFinset A Pset b n 2) : ℝ)) := by
            rw [hden_split]
            have hk_ne : (#(goodTupleFinset A Pset b n 2) : ℝ) ^ ((k : ℝ) / 2) ≠ 0 :=
              (Real.rpow_pos_of_pos hpos _).ne'
            field_simp [hk_ne]
    refine ⟨?_, hsdiff_tend⟩
    have hev_one : ∀ᶠ n in atTop,
        (#(goodTupleFinset A Pset b n (k + 1) \ pairedTupleFinset A Pset b n (k + 1)) : ℝ) ≤
          (#(goodTupleFinset A Pset b n 2) : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) := by
      filter_upwards [hs₂_pos, hsdiff_tend.eventually (gt_mem_nhds zero_lt_one)] with n hpos hlt
      have hden_pos : 0 < (#(goodTupleFinset A Pset b n 2) : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) :=
        Real.rpow_pos_of_pos hpos _
      exact (div_lt_one hden_pos).mp hlt |>.le
    rcases Nat.even_or_odd' (k + 1) with ⟨t, ht | ht⟩
    · refine ⟨1 + (#(fpfInvolutionFinset (2 * t)) : ℝ), by positivity, ?_⟩
      filter_upwards [hev_one] with n hn_one
      have hsplit : #(goodTupleFinset A Pset b n (k + 1)) =
          #(goodTupleFinset A Pset b n (k + 1) \ pairedTupleFinset A Pset b n (k + 1)) +
            #(pairedTupleFinset A Pset b n (k + 1)) := by
        have h := Finset.card_sdiff_add_card_eq_card
          (pairedTupleFinset_subset_goodTupleFinset A Pset b n (k + 1))
        exact h.symm
      have hpair : (#(pairedTupleFinset A Pset b n (k + 1)) : ℝ) ≤
          (#(fpfInvolutionFinset (2 * t)) : ℝ) *
            (#(goodTupleFinset A Pset b n 2) : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) := by
        rw [ht]
        have hnat : (#(pairedTupleFinset A Pset b n (2 * t)) : ℝ) ≤
            (#(fpfInvolutionFinset (2 * t)) : ℝ) * (#(goodTupleFinset A Pset b n 2) : ℝ) ^ t := by
          exact_mod_cast card_pairedTupleFinset_two_mul_le A Pset b n t
        have hrpow : ((#(goodTupleFinset A Pset b n 2) : ℝ) ^ (((2 * t : ℕ) : ℝ) / 2)) =
            (#(goodTupleFinset A Pset b n 2) : ℝ) ^ t := by
          have hexp : ((2 * t : ℕ) : ℝ) / 2 = (t : ℝ) := by push_cast; ring
          rw [hexp, Real.rpow_natCast]
        rwa [hrpow]
      have hcast : (#(goodTupleFinset A Pset b n (k + 1)) : ℝ) =
          (#(goodTupleFinset A Pset b n (k + 1) \ pairedTupleFinset A Pset b n (k + 1)) : ℝ) +
            (#(pairedTupleFinset A Pset b n (k + 1)) : ℝ) := by exact_mod_cast hsplit
      rw [hcast]
      calc (#(goodTupleFinset A Pset b n (k + 1) \
              pairedTupleFinset A Pset b n (k + 1)) : ℝ) +
            (#(pairedTupleFinset A Pset b n (k + 1)) : ℝ)
          ≤ (#(goodTupleFinset A Pset b n 2) : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) +
              (#(fpfInvolutionFinset (2 * t)) : ℝ) *
                (#(goodTupleFinset A Pset b n 2) : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) :=
            add_le_add hn_one hpair
        _ = (1 + (#(fpfInvolutionFinset (2 * t)) : ℝ)) *
              (#(goodTupleFinset A Pset b n 2) : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) := by ring
    · refine ⟨1, zero_le_one, ?_⟩
      filter_upwards [hev_one] with n hn_one
      rw [ht] at hn_one ⊢
      have hsplit : #(goodTupleFinset A Pset b n (2 * t + 1)) =
          #(goodTupleFinset A Pset b n (2 * t + 1) \
              pairedTupleFinset A Pset b n (2 * t + 1)) := by
        rw [pairedTupleFinset_odd, Finset.sdiff_empty]
      rw [hsplit, one_mul]
      exact hn_one

/-! ### 4. Central-moment remainder and disjoint-pair overlap bounds -/

private lemma abs_integral_prod_solSetCentered_le_one {k m : ℕ} {n : ℕ} (p : unitInterval)
    (χ : Fin k → Fin m → ℤ) :
    |∫ S, (∏ i : Fin k, solSetCentered p (χ i) S) ∂randIntSet n p| ≤ 1 := by
  have hint : Integrable (fun S ↦ ∏ i : Fin k, solSetCentered p (χ i) S) (randIntSet n p) :=
    (memLp_prod_solSetCentered p Finset.univ χ 1).integrable le_rfl
  calc |∫ S, (∏ i : Fin k, solSetCentered p (χ i) S) ∂randIntSet n p|
      ≤ ∫ S, |∏ i : Fin k, solSetCentered p (χ i) S| ∂randIntSet n p := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (fun S ↦ ∏ i : Fin k, solSetCentered p (χ i) S) (μ := randIntSet n p)
    _ ≤ ∫ _S, (1 : ℝ) ∂randIntSet n p := by
        refine integral_mono hint.abs (integrable_const 1) fun S ↦ ?_
        rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
          fun i _ ↦ abs_solSetCentered_le_one p (χ i) S
    _ = 1 := by simp

private lemma abs_centralMoment_sub_paired_le {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n k : ℕ)
    (p : unitInterval) :
    |centralMoment (typeSolCount A Pset b n) k (randIntSet n p) -
        ∑ χ ∈ pairedTupleFinset A Pset b n k,
          ∫ S, (∏ i : Fin k, solSetCentered p (χ i) S) ∂randIntSet n p| ≤
      (#(goodTupleFinset A Pset b n k \ pairedTupleFinset A Pset b n k) : ℝ) := by
  rw [centralMoment_typeSolCount_eq_sum_goodTupleFinset]
  have hdiff :
      (∑ χ ∈ goodTupleFinset A Pset b n k,
          ∫ S, (∏ i : Fin k, solSetCentered p (χ i) S) ∂randIntSet n p) -
        (∑ χ ∈ pairedTupleFinset A Pset b n k,
          ∫ S, (∏ i : Fin k, solSetCentered p (χ i) S) ∂randIntSet n p) =
        ∑ χ ∈ goodTupleFinset A Pset b n k \ pairedTupleFinset A Pset b n k,
          ∫ S, (∏ i : Fin k, solSetCentered p (χ i) S) ∂randIntSet n p := by
    rw [← Finset.sum_sdiff (pairedTupleFinset_subset_goodTupleFinset A Pset b n k)]
    ring
  rw [hdiff]
  calc |∑ χ ∈ goodTupleFinset A Pset b n k \ pairedTupleFinset A Pset b n k,
          ∫ S, (∏ i : Fin k, solSetCentered p (χ i) S) ∂randIntSet n p|
      ≤ ∑ χ ∈ goodTupleFinset A Pset b n k \ pairedTupleFinset A Pset b n k,
          |∫ S, (∏ i : Fin k, solSetCentered p (χ i) S) ∂randIntSet n p| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _χ ∈ goodTupleFinset A Pset b n k \ pairedTupleFinset A Pset b n k, (1 : ℝ) :=
        Finset.sum_le_sum fun χ _ ↦ abs_integral_prod_solSetCentered_le_one p χ
    _ = (#(goodTupleFinset A Pset b n k \ pairedTupleFinset A Pset b n k) : ℝ) := by simp

private lemma sum_overlap_pairCov_le {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))}
    (hP : Pset ⊆ posPartSet A) (b : Fin r → ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ q : unitInterval,
      (∑ y₁ ∈ goodTupleFinset A Pset b n 2, ∑ y₂ ∈ goodTupleFinset A Pset b n 2,
        (if Disjoint (solImg (y₁ 0) ∪ solImg (y₁ 1)) (solImg (y₂ 0) ∪ solImg (y₂ 1))
          then (0 : ℝ)
          else pairCov q (solImg (y₁ 0)) (solImg (y₁ 1)) *
            pairCov q (solImg (y₂ 0)) (solImg (y₂ 1)))) ≤
        C * (#(goodTupleFinset A Pset b n 2) : ℝ) * (n : ℝ) ^ (2 * (m - intRank A - 1)) := by
  classical
  obtain ⟨C₁, hC₁, hbound₁⟩ := exists_card_filter_typeSolFinset_inter_nonempty_le hP b (2 * m)
  obtain ⟨C₂, hC₂, hbound₂⟩ := exists_card_filter_typeSolFinset_inter_nonempty_le hP b m
  refine ⟨2 * C₁ * C₂, by positivity, fun n q ↦ ?_⟩
  let S₂ := goodTupleFinset A Pset b n 2
  let V (y : Fin 2 → Fin m → ℤ) : Finset ℤ := solImg (y 0) ∪ solImg (y 1)
  have hinner (y₁ : Fin 2 → Fin m → ℤ) :
      (∑ y₂ ∈ S₂,
        (if Disjoint (V y₁) (V y₂) then (0 : ℝ)
          else pairCov q (solImg (y₁ 0)) (solImg (y₁ 1)) *
            pairCov q (solImg (y₂ 0)) (solImg (y₂ 1)))) ≤
        2 * C₁ * C₂ * (n : ℝ) ^ (2 * (m - intRank A - 1)) := by
    have hstep1 : (∑ y₂ ∈ S₂,
        (if Disjoint (V y₁) (V y₂) then (0 : ℝ)
          else pairCov q (solImg (y₁ 0)) (solImg (y₁ 1)) *
            pairCov q (solImg (y₂ 0)) (solImg (y₂ 1)))) ≤
        (#(S₂.filter fun y₂ ↦ ¬ Disjoint (V y₁) (V y₂)) : ℝ) := by
      calc (∑ y₂ ∈ S₂,
            (if Disjoint (V y₁) (V y₂) then (0 : ℝ)
              else pairCov q (solImg (y₁ 0)) (solImg (y₁ 1)) *
                pairCov q (solImg (y₂ 0)) (solImg (y₂ 1))))
          ≤ ∑ y₂ ∈ S₂, (if Disjoint (V y₁) (V y₂) then (0 : ℝ) else 1) := by
            refine Finset.sum_le_sum fun y₂ _ ↦ ?_
            split_ifs
            · exact le_rfl
            · exact (mul_le_of_le_one_right (pairCov_nonneg q _ _)
                (pairCov_le_one q _ _)).trans (pairCov_le_one q _ _)
        _ = (#(S₂.filter fun y₂ ↦ ¬ Disjoint (V y₁) (V y₂)) : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
            split_ifs <;> simp
    let Z₁ : Finset ℤ := V y₁
    let T₁ : Finset (Fin m → ℤ) :=
      (typeSolFinset A Pset b n).filter fun x ↦ ∃ c : Fin m, x c ∈ Z₁
    let T₂ (x : Fin m → ℤ) : Finset (Fin m → ℤ) :=
      (typeSolFinset A Pset b n).filter fun z ↦ ∃ c : Fin m, z c ∈ solImg x
    let U := T₁.sigma T₂
    have hZ₁ : #Z₁ ≤ 2 * m := by
      have h0 : #(solImg (y₁ 0)) ≤ m := by
        simpa [Fintype.card_fin] using card_solImg_le (y₁ 0)
      have h1 : #(solImg (y₁ 1)) ≤ m := by
        simpa [Fintype.card_fin] using card_solImg_le (y₁ 1)
      calc #Z₁ ≤ #(solImg (y₁ 0)) + #(solImg (y₁ 1)) := Finset.card_union_le _ _
        _ ≤ m + m := add_le_add h0 h1
        _ = 2 * m := by ring
    have hsub : S₂.filter (fun y₂ ↦ ¬ Disjoint Z₁ (V y₂)) ⊆
        U.image (fun p ↦ ![p.1, p.2]) ∪ U.image (fun p ↦ ![p.2, p.1]) := by
      intro y₂ hy₂
      rw [Finset.mem_filter, mem_goodTupleFinset] at hy₂
      have hcov : ¬ Disjoint (solImg (y₂ 0)) (solImg (y₂ 1)) := by
        obtain ⟨j, hj, hdj⟩ := hy₂.1.2 0
        have hj1 : j = 1 := by fin_cases j <;> simp_all
        rwa [hj1] at hdj
      have hnot : ¬ Disjoint Z₁ (solImg (y₂ 0)) ∨ ¬ Disjoint Z₁ (solImg (y₂ 1)) := by
        by_contra h
        push Not at h
        exact hy₂.2 (Finset.disjoint_union_right.mpr h)
      rw [Finset.mem_union]
      rcases hnot with h0 | h1
      · left
        obtain ⟨z, hzZ, hz0⟩ := Finset.not_disjoint_iff.mp h0
        obtain ⟨c₀, rfl⟩ := mem_solImg.mp hz0
        obtain ⟨w, hw0, hw1⟩ := Finset.not_disjoint_iff.mp hcov
        obtain ⟨c₁, rfl⟩ := mem_solImg.mp hw1
        have hmemT₁ : y₂ 0 ∈ T₁ := Finset.mem_filter.mpr ⟨hy₂.1.1 0, c₀, hzZ⟩
        have hmemT₂ : y₂ 1 ∈ T₂ (y₂ 0) := Finset.mem_filter.mpr ⟨hy₂.1.1 1, c₁, hw0⟩
        refine Finset.mem_image.mpr ⟨⟨y₂ 0, y₂ 1⟩, Finset.mem_sigma.mpr ⟨hmemT₁, hmemT₂⟩, ?_⟩
        ext i; fin_cases i <;> rfl
      · right
        obtain ⟨z, hzZ, hz1⟩ := Finset.not_disjoint_iff.mp h1
        obtain ⟨c₁, rfl⟩ := mem_solImg.mp hz1
        obtain ⟨w, hw0, hw1⟩ := Finset.not_disjoint_iff.mp hcov
        obtain ⟨c₀, rfl⟩ := mem_solImg.mp hw0
        have hmemT₁ : y₂ 1 ∈ T₁ := Finset.mem_filter.mpr ⟨hy₂.1.1 1, c₁, hzZ⟩
        have hmemT₂ : y₂ 0 ∈ T₂ (y₂ 1) := Finset.mem_filter.mpr ⟨hy₂.1.1 0, c₀, hw1⟩
        refine Finset.mem_image.mpr ⟨⟨y₂ 1, y₂ 0⟩, Finset.mem_sigma.mpr ⟨hmemT₁, hmemT₂⟩, ?_⟩
        ext i; fin_cases i <;> rfl
    have hcard_filt : #(S₂.filter (fun y₂ ↦ ¬ Disjoint Z₁ (V y₂))) ≤ 2 * #U := by
      calc #(S₂.filter (fun y₂ ↦ ¬ Disjoint Z₁ (V y₂)))
          ≤ #(U.image (fun p ↦ ![p.1, p.2]) ∪ U.image (fun p ↦ ![p.2, p.1])) :=
            Finset.card_le_card hsub
        _ ≤ #(U.image (fun p ↦ ![p.1, p.2])) + #(U.image (fun p ↦ ![p.2, p.1])) :=
            Finset.card_union_le _ _
        _ ≤ #U + #U := add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * #U := by ring
    have hU_real : (#U : ℝ) ≤ C₁ * C₂ * (n : ℝ) ^ (2 * (m - intRank A - 1)) := by
      have hU_eq : (#U : ℝ) = ∑ x ∈ T₁, (#(T₂ x) : ℝ) := by
        rw [Finset.card_sigma, Nat.cast_sum]
      rw [hU_eq]
      calc ∑ x ∈ T₁, (#(T₂ x) : ℝ)
          ≤ ∑ _x ∈ T₁, C₂ * (n : ℝ) ^ (m - intRank A - 1) := by
            refine Finset.sum_le_sum fun x _ ↦ hbound₂ n (solImg x) ?_
            simpa [Fintype.card_fin] using card_solImg_le x
        _ = (#T₁ : ℝ) * (C₂ * (n : ℝ) ^ (m - intRank A - 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C₁ * (n : ℝ) ^ (m - intRank A - 1)) * (C₂ * (n : ℝ) ^ (m - intRank A - 1)) :=
            mul_le_mul_of_nonneg_right (hbound₁ n Z₁ hZ₁)
              (mul_nonneg hC₂ (pow_nonneg (Nat.cast_nonneg n) _))
        _ = C₁ * C₂ * ((n : ℝ) ^ (m - intRank A - 1) * (n : ℝ) ^ (m - intRank A - 1)) := by ring
        _ = C₁ * C₂ * (n : ℝ) ^ (2 * (m - intRank A - 1)) := by
            rw [← pow_add, ← two_mul]
    calc (∑ y₂ ∈ S₂,
            (if Disjoint (V y₁) (V y₂) then (0 : ℝ)
              else pairCov q (solImg (y₁ 0)) (solImg (y₁ 1)) *
                pairCov q (solImg (y₂ 0)) (solImg (y₂ 1))))
        ≤ (#(S₂.filter fun y₂ ↦ ¬ Disjoint (V y₁) (V y₂)) : ℝ) := hstep1
      _ ≤ 2 * (#U : ℝ) := by exact_mod_cast hcard_filt
      _ ≤ 2 * (C₁ * C₂ * (n : ℝ) ^ (2 * (m - intRank A - 1))) := by gcongr
      _ = 2 * C₁ * C₂ * (n : ℝ) ^ (2 * (m - intRank A - 1)) := by ring
  calc (∑ y₁ ∈ S₂, ∑ y₂ ∈ S₂,
          (if Disjoint (V y₁) (V y₂) then (0 : ℝ)
            else pairCov q (solImg (y₁ 0)) (solImg (y₁ 1)) *
              pairCov q (solImg (y₂ 0)) (solImg (y₂ 1))))
      ≤ ∑ _y₁ ∈ S₂, 2 * C₁ * C₂ * (n : ℝ) ^ (2 * (m - intRank A - 1)) :=
        Finset.sum_le_sum fun y₁ _ ↦ hinner y₁
    _ = 2 * C₁ * C₂ * (#S₂ : ℝ) * (n : ℝ) ^ (2 * (m - intRank A - 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-! ### 5. Even/odd moment limits and main Case 1 theorem (`\label{proof: case0<a<1}`) -/

private lemma tendsto_disjointPairProdSum_div_variance {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    (p : ℕ → unitInterval) {ψ : ℕ → ℕ} {c_pair c_lb : ℝ} (hP : Pset ⊆ posPartSet A)
    (hψ : StrictMono ψ) (hc_pair_pos : 0 < c_pair) (hc_lb : 0 < c_lb)
    (hS₂_lb : ∀ᶠ k in atTop,
      c_lb * (ψ k : ℝ) ^ (2 * (m - intRank A - 1) + 1) ≤
        (#(goodTupleFinset A Pset b (ψ k) 2) : ℝ))
    (hVar_cmp : ∀ᶠ k in atTop,
      c_pair * (#(goodTupleFinset A Pset b (ψ k) 2) : ℝ) ≤
        Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]) (t : ℕ) :
    Tendsto (fun k ↦ disjointPairProdSum (goodTupleFinset A Pset b (ψ k) 2)
        (fun y ↦ solImg (y 0) ∪ solImg (y 1))
        (fun y ↦ pairCov (p (ψ k)) (solImg (y 0)) (solImg (y 1))) (t + 2) /
      Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))] ^ (t + 2)) atTop (𝓝 1) := by
  let t' : ℕ := t + 2
  let S₂ (k : ℕ) := goodTupleFinset A Pset b (ψ k) 2
  let V_sup (y : Fin 2 → Fin m → ℤ) : Finset ℤ := solImg (y 0) ∪ solImg (y 1)
  let w (k : ℕ) (y : Fin 2 → Fin m → ℤ) : ℝ := pairCov (p (ψ k)) (solImg (y 0)) (solImg (y 1))
  let V (k : ℕ) : ℝ := Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]
  let D (k : ℕ) : ℝ := disjointPairProdSum (S₂ k) V_sup (w k) t'
  have hS₂_pos : ∀ᶠ k in atTop, (0 : ℝ) < (#(S₂ k) : ℝ) := by
    filter_upwards [hS₂_lb, hψ.tendsto_atTop.eventually (eventually_ge_atTop 1)] with k hlb hk1
    exact (mul_pos hc_lb (pow_pos (Nat.cast_pos.mpr hk1) _)).trans_le hlb
  have hVar_pos : ∀ᶠ k in atTop, 0 < V k := by
    filter_upwards [hVar_cmp, hS₂_pos] with k hlo hpos
    exact (mul_pos hc_pair_pos hpos).trans_le hlo
  obtain ⟨C_ovl, _, hovl_bound⟩ := sum_overlap_pairCov_le hP b
  have hdiff_tend : Tendsto (fun k ↦ 1 - D k / V k ^ t') atTop (𝓝 0) := by
    have hinv : Tendsto (fun k ↦ ((t' : ℝ) ^ 2 * (C_ovl / (c_pair ^ 2 * c_lb))) *
        ((ψ k : ℝ)⁻¹)) atTop (𝓝 0) := by
      have hψ_inv : Tendsto (fun k ↦ (ψ k : ℝ)⁻¹) atTop (𝓝 0) :=
        (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop).inv_tendsto_atTop
      simpa only [mul_zero] using hψ_inv.const_mul _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
    · filter_upwards [hVar_pos] with k hkV
      have hV_eq : V k = ∑ y ∈ S₂ k, w k y :=
        variance_typeSolCount_eq_sum_goodTupleFinset_two A Pset b (ψ k) (p (ψ k))
      have hD_le : D k ≤ V k ^ t' := by
        rw [hV_eq]
        exact disjointPairProdSum_le_pow (S₂ k) V_sup (fun _ _ ↦ pairCov_nonneg _ _ _) t'
      linarith [(div_le_one (pow_pos hkV t')).mpr hD_le]
    · filter_upwards [hVar_pos, hVar_cmp, hS₂_lb, hS₂_pos,
        hψ.tendsto_atTop.eventually (eventually_ge_atTop 1)] with k hkV hlo hS₂_k hpos hk1
      have hψ_pos : (0 : ℝ) < (ψ k : ℝ) := Nat.cast_pos.mpr hk1
      have hV_eq : V k = ∑ y ∈ S₂ k, w k y :=
        variance_typeSolCount_eq_sum_goodTupleFinset_two A Pset b (ψ k) (p (ψ k))
      have hsub_le := pow_sub_disjointPairProdSum_le (S₂ k) V_sup
        (w := w k) (fun _ _ ↦ pairCov_nonneg _ _ _) t'
      rw [← hV_eq] at hsub_le
      have hV_split : V k ^ t' = V k ^ (t' - 2) * V k ^ 2 := by
        rw [← pow_add, show t' - 2 + 2 = t' by omega]
      have hV_t_pos : 0 < V k ^ t' := pow_pos hkV t'
      let ovl : ℝ := ∑ y₁ ∈ S₂ k, ∑ y₂ ∈ S₂ k,
        if Disjoint (V_sup y₁) (V_sup y₂) then (0 : ℝ) else w k y₁ * w k y₂
      have h1 : 1 - D k / V k ^ t' ≤ (t' : ℝ) ^ 2 * (ovl / V k ^ 2) := by
        rw [sub_div' hV_t_pos.ne', one_mul, div_le_iff₀ hV_t_pos]
        calc V k ^ t' - D k ≤ (t' : ℝ) ^ 2 * V k ^ (t' - 2) * ovl := hsub_le
          _ = (t' : ℝ) ^ 2 * V k ^ (t' - 2) * (ovl / V k ^ 2 * V k ^ 2) := by
              rw [div_mul_cancel₀ _ (pow_pos hkV 2).ne']
          _ = (t' : ℝ) ^ 2 * (ovl / V k ^ 2) * (V k ^ (t' - 2) * V k ^ 2) := by ring
          _ = (t' : ℝ) ^ 2 * (ovl / V k ^ 2) * V k ^ t' := by rw [← hV_split]
      have h2 : ovl / V k ^ 2 ≤ (C_ovl / (c_pair ^ 2 * c_lb)) * (ψ k : ℝ)⁻¹ := by
        have hV2_lb : c_pair ^ 2 * (#(S₂ k) : ℝ) ^ 2 ≤ V k ^ 2 :=
          (mul_pow _ _ _).symm.le.trans
            (pow_le_pow_left₀ (mul_nonneg hc_pair_pos.le (Nat.cast_nonneg _)) hlo 2)
        have hdiv1 : ovl / V k ^ 2 ≤
            (C_ovl * (#(S₂ k) : ℝ) * (ψ k : ℝ) ^ (2 * (m - intRank A - 1))) /
              (c_pair ^ 2 * (#(S₂ k) : ℝ) ^ 2) :=
          div_le_div₀ (by positivity) (hovl_bound (ψ k) (p (ψ k)))
            (mul_pos (pow_pos hc_pair_pos 2) (pow_pos hpos 2)) hV2_lb
        have hdiv2 : (C_ovl * (#(S₂ k) : ℝ) * (ψ k : ℝ) ^ (2 * (m - intRank A - 1))) /
              (c_pair ^ 2 * (#(S₂ k) : ℝ) ^ 2) =
            (C_ovl / c_pair ^ 2) * ((ψ k : ℝ) ^ (2 * (m - intRank A - 1)) / (#(S₂ k) : ℝ)) := by
          field_simp [hpos.ne', hc_pair_pos.ne']
        have hdiv3 : (ψ k : ℝ) ^ (2 * (m - intRank A - 1)) / (#(S₂ k) : ℝ) ≤
            c_lb⁻¹ * (ψ k : ℝ)⁻¹ := by
          have hden : 0 < c_lb * (ψ k : ℝ) ^ (2 * (m - intRank A - 1) + 1) :=
            mul_pos hc_lb (pow_pos hψ_pos _)
          calc (ψ k : ℝ) ^ (2 * (m - intRank A - 1)) / (#(S₂ k) : ℝ)
              ≤ (ψ k : ℝ) ^ (2 * (m - intRank A - 1)) /
                  (c_lb * (ψ k : ℝ) ^ (2 * (m - intRank A - 1) + 1)) :=
                div_le_div_of_nonneg_left (pow_nonneg hψ_pos.le _) hden hS₂_k
            _ = c_lb⁻¹ * (ψ k : ℝ)⁻¹ := by
                rw [pow_succ]; field_simp [hc_lb.ne', hψ_pos.ne']
        calc ovl / V k ^ 2
            ≤ (C_ovl / c_pair ^ 2) *
                ((ψ k : ℝ) ^ (2 * (m - intRank A - 1)) / (#(S₂ k) : ℝ)) := hdiv1.trans_eq hdiv2
          _ ≤ (C_ovl / c_pair ^ 2) * (c_lb⁻¹ * (ψ k : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left hdiv3 (by positivity)
          _ = (C_ovl / (c_pair ^ 2 * c_lb)) * (ψ k : ℝ)⁻¹ := by
              field_simp [hc_pair_pos.ne', hc_lb.ne', hψ_pos.ne']
      calc 1 - D k / V k ^ t' ≤ (t' : ℝ) ^ 2 * (ovl / V k ^ 2) := h1
        _ ≤ (t' : ℝ) ^ 2 * ((C_ovl / (c_pair ^ 2 * c_lb)) * (ψ k : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = ((t' : ℝ) ^ 2 * (C_ovl / (c_pair ^ 2 * c_lb))) * (ψ k : ℝ)⁻¹ := by ring
  have h1_sub : (fun k ↦ D k / V k ^ t') = fun k ↦ 1 - (1 - D k / V k ^ t') := by ext k; ring
  rw [show (fun k ↦ disjointPairProdSum (goodTupleFinset A Pset b (ψ k) 2)
      (fun y ↦ solImg (y 0) ∪ solImg (y 1))
      (fun y ↦ pairCov (p (ψ k)) (solImg (y 0)) (solImg (y 1))) (t + 2) /
      Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))] ^ (t + 2)) =
    fun k ↦ D k / V k ^ t' from rfl, h1_sub]
  simpa only [sub_zero] using tendsto_const_nhds.sub hdiff_tend

private lemma tendsto_even_moment_div_variance {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    (p : ℕ → unitInterval) {ψ : ℕ → ℕ} {c_pair c_lb : ℝ}
    (hA : IsPositive A) (hAb : IsAbundant A) (hb : (solSet A b).Nonempty)
    (hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin m))) ∈ Pset) (hP : Pset ⊆ posPartSet A)
    (hψ : StrictMono ψ) (hc_pair_pos : 0 < c_pair) (hc_lb : 0 < c_lb)
    (hS₂_lb : ∀ᶠ k in atTop,
      c_lb * (ψ k : ℝ) ^ (2 * (m - intRank A - 1) + 1) ≤
        (#(goodTupleFinset A Pset b (ψ k) 2) : ℝ))
    (hVar_cmp : ∀ᶠ k in atTop,
      c_pair * (#(goodTupleFinset A Pset b (ψ k) 2) : ℝ) ≤
        Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]) (t : ℕ) :
    Tendsto (fun k ↦
      centralMoment (typeSolCount A Pset b (ψ k)) (2 * t) (randIntSet (ψ k) (p (ψ k))) /
        Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))] ^ t)
      atTop (𝓝 (((2 * t)! : ℝ) / ((2 : ℝ) ^ t * (t ! : ℝ)))) := by
  have hS₂_pos : ∀ᶠ k in atTop, (0 : ℝ) < (#(goodTupleFinset A Pset b (ψ k) 2) : ℝ) := by
    filter_upwards [hS₂_lb, hψ.tendsto_atTop.eventually (eventually_ge_atTop 1)] with k hlb hk1
    exact (mul_pos hc_lb (pow_pos (Nat.cast_pos.mpr hk1) _)).trans_le hlb
  have hVar_pos : ∀ᶠ k in atTop,
      0 < Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))] := by
    filter_upwards [hVar_cmp, hS₂_pos] with k hlo hpos
    exact (mul_pos hc_pair_pos hpos).trans_le hlo
  rcases t with _ | _ | t
  · simp only [mul_zero, centralMoment, pow_zero, Pi.one_apply, integral_const, probReal_univ,
      smul_eq_mul, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    exact tendsto_const_nhds
  · have hconst : (1 : ℝ) = ((2 * 1)! : ℝ) / ((2 : ℝ) ^ 1 * ((1 : ℕ)! : ℝ)) := by norm_num
    rw [← hconst]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hVar_pos] with k hk
    rw [show 2 * (0 + 1) = 2 by omega, show (0 + 1 : ℕ) = 1 by rfl,
      centralMoment_two_eq_variance (measurable_typeSolCount A Pset b (ψ k)).aemeasurable,
      pow_one, div_self hk.ne']
  · let t' : ℕ := t + 2
    let S₂ (k : ℕ) := goodTupleFinset A Pset b (ψ k) 2
    let M (k : ℕ) : ℝ :=
      centralMoment (typeSolCount A Pset b (ψ k)) (2 * t') (randIntSet (ψ k) (p (ψ k)))
    let P_sum (k : ℕ) : ℝ := ∑ χ ∈ pairedTupleFinset A Pset b (ψ k) (2 * t'),
      ∫ S, (∏ i : Fin (2 * t'), solSetCentered (p (ψ k)) (χ i) S) ∂randIntSet (ψ k) (p (ψ k))
    let V (k : ℕ) : ℝ := Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]
    let D (k : ℕ) : ℝ := disjointPairProdSum (S₂ k) (fun y ↦ solImg (y 0) ∪ solImg (y 1))
      (fun y ↦ pairCov (p (ψ k)) (solImg (y 0)) (solImg (y 1))) t'
    have hrem_tend : Tendsto (fun k ↦ (M k - P_sum k) / V k ^ t') atTop (𝓝 0) := by
      have hsdiff_sub : Tendsto (fun k ↦
          (#(goodTupleFinset A Pset b (ψ k) (2 * t') \
              pairedTupleFinset A Pset b (ψ k) (2 * t')) : ℝ) /
            (#(S₂ k) : ℝ) ^ (((2 * t' : ℕ) : ℝ) / 2)) atTop (𝓝 0) :=
        (goodTupleFinset_bound_and_sdiff_tendsto hA hAb hb hbot hP (2 * t')).2.comp
          hψ.tendsto_atTop
      have hscaled : Tendsto (fun k ↦ (c_pair ^ t')⁻¹ *
          ((#(goodTupleFinset A Pset b (ψ k) (2 * t') \
              pairedTupleFinset A Pset b (ψ k) (2 * t')) : ℝ) /
            (#(S₂ k) : ℝ) ^ (((2 * t' : ℕ) : ℝ) / 2))) atTop (𝓝 0) := by
        simpa only [mul_zero] using hsdiff_sub.const_mul (c_pair ^ t')⁻¹
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscaled
          (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      simp_rw [Real.norm_eq_abs]
      filter_upwards [hVar_cmp, hS₂_pos] with k hlo hpos
      have hc_pow : 0 < c_pair ^ t' := pow_pos hc_pair_pos t'
      have hV_lb : c_pair ^ t' * (#(S₂ k) : ℝ) ^ t' ≤ V k ^ t' :=
        (mul_pow _ _ _).symm.le.trans
          (pow_le_pow_left₀ (mul_nonneg hc_pair_pos.le (Nat.cast_nonneg _)) hlo t')
      have hV_pos_pow : 0 < c_pair ^ t' * (#(S₂ k) : ℝ) ^ t' := mul_pos hc_pow (pow_pos hpos t')
      have hrpow_nat : (#(S₂ k) : ℝ) ^ (((2 * t' : ℕ) : ℝ) / 2) = (#(S₂ k) : ℝ) ^ t' := by
        have hexp : ((2 * t' : ℕ) : ℝ) / 2 = (t' : ℝ) := by push_cast; ring
        rw [hexp, Real.rpow_natCast]
      rw [abs_div, abs_of_pos (hV_pos_pow.trans_le hV_lb), hrpow_nat]
      calc |M k - P_sum k| / V k ^ t'
          ≤ (#(goodTupleFinset A Pset b (ψ k) (2 * t') \
              pairedTupleFinset A Pset b (ψ k) (2 * t')) : ℝ) / V k ^ t' :=
            div_le_div_of_nonneg_right
              (abs_centralMoment_sub_paired_le A Pset b (ψ k) (2 * t') (p (ψ k)))
              (hV_pos_pow.trans_le hV_lb).le
        _ ≤ (#(goodTupleFinset A Pset b (ψ k) (2 * t') \
              pairedTupleFinset A Pset b (ψ k) (2 * t')) : ℝ) /
              (c_pair ^ t' * (#(S₂ k) : ℝ) ^ t') :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hV_pos_pow hV_lb
        _ = (c_pair ^ t')⁻¹ *
              ((#(goodTupleFinset A Pset b (ψ k) (2 * t') \
                  pairedTupleFinset A Pset b (ψ k) (2 * t')) : ℝ) / (#(S₂ k) : ℝ) ^ t') := by
            field_simp [hc_pow.ne', (pow_pos hpos t').ne']
    have hD_tend : Tendsto (fun k ↦ D k / V k ^ t') atTop (𝓝 1) :=
      tendsto_disjointPairProdSum_div_variance p hP hψ hc_pair_pos hc_lb hS₂_lb hVar_cmp t
    have hP_eq (k : ℕ) : P_sum k = (#(fpfInvolutionFinset (2 * t')) : ℝ) * D k :=
      sum_pairedTupleFinset_integral_eq A Pset b (ψ k) t' (p (ψ k))
    have hM_split (k : ℕ) : M k / V k ^ t' =
        (M k - P_sum k) / V k ^ t' +
          (#(fpfInvolutionFinset (2 * t')) : ℝ) * (D k / V k ^ t') := by
      rw [hP_eq k]; ring
    change Tendsto (fun k ↦ M k / V k ^ t') atTop
      (𝓝 (((2 * t')! : ℝ) / ((2 : ℝ) ^ t' * (t' ! : ℝ))))
    simp_rw [hM_split]
    rw [← card_fpfInvolutionFinset_two_mul_real t']
    simpa only [zero_add, mul_one] using
      hrem_tend.add (hD_tend.const_mul (#(fpfInvolutionFinset (2 * t')) : ℝ))

private lemma tendsto_odd_moment_div_sqrt_variance {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    (p : ℕ → unitInterval) {ψ : ℕ → ℕ} {c_pair c_lb : ℝ}
    (hA : IsPositive A) (hAb : IsAbundant A) (hb : (solSet A b).Nonempty)
    (hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin m))) ∈ Pset) (hP : Pset ⊆ posPartSet A)
    (hψ : StrictMono ψ) (hc_pair_pos : 0 < c_pair) (hc_lb : 0 < c_lb)
    (hS₂_lb : ∀ᶠ k in atTop,
      c_lb * (ψ k : ℝ) ^ (2 * (m - intRank A - 1) + 1) ≤
        (#(goodTupleFinset A Pset b (ψ k) 2) : ℝ))
    (hVar_cmp : ∀ᶠ k in atTop,
      c_pair * (#(goodTupleFinset A Pset b (ψ k) 2) : ℝ) ≤
        Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]) (t : ℕ) :
    Tendsto (fun k ↦
      centralMoment (typeSolCount A Pset b (ψ k)) (2 * t + 1) (randIntSet (ψ k) (p (ψ k))) /
        (Real.sqrt Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]) ^ (2 * t + 1))
      atTop (𝓝 0) := by
  have hS₂_pos : ∀ᶠ k in atTop, (0 : ℝ) < (#(goodTupleFinset A Pset b (ψ k) 2) : ℝ) := by
    filter_upwards [hS₂_lb, hψ.tendsto_atTop.eventually (eventually_ge_atTop 1)] with k hlb hk1
    exact (mul_pos hc_lb (pow_pos (Nat.cast_pos.mpr hk1) _)).trans_le hlb
  have hodd_sub : Tendsto (fun k ↦
      (#(goodTupleFinset A Pset b (ψ k) (2 * t + 1) \
          pairedTupleFinset A Pset b (ψ k) (2 * t + 1)) : ℝ) /
        (#(goodTupleFinset A Pset b (ψ k) 2) : ℝ) ^ (((2 * t + 1 : ℕ) : ℝ) / 2))
      atTop (𝓝 0) :=
    (goodTupleFinset_bound_and_sdiff_tendsto hA hAb hb hbot hP (2 * t + 1)).2.comp
      hψ.tendsto_atTop
  have hscaled : Tendsto (fun k ↦ (c_pair ^ (((2 * t + 1 : ℕ) : ℝ) / 2))⁻¹ *
      ((#(goodTupleFinset A Pset b (ψ k) (2 * t + 1) \
          pairedTupleFinset A Pset b (ψ k) (2 * t + 1)) : ℝ) /
        (#(goodTupleFinset A Pset b (ψ k) 2) : ℝ) ^ (((2 * t + 1 : ℕ) : ℝ) / 2)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hodd_sub.const_mul _
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscaled
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  simp_rw [Real.norm_eq_abs]
  filter_upwards [hVar_cmp, hS₂_pos] with k hlo hpos
  have hc_rpow : 0 < c_pair ^ (((2 * t + 1 : ℕ) : ℝ) / 2) := Real.rpow_pos_of_pos hc_pair_pos _
  have hS_rpow : 0 < (#(goodTupleFinset A Pset b (ψ k) 2) : ℝ) ^ (((2 * t + 1 : ℕ) : ℝ) / 2) :=
    Real.rpow_pos_of_pos hpos _
  have hvar_pos : 0 < Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))] :=
    (mul_pos hc_pair_pos hpos).trans_le hlo
  have hsqrt_eq : (Real.sqrt Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]) ^
      (2 * t + 1) =
      (Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]) ^
        (((2 * t + 1 : ℕ) : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul hvar_pos.le, one_div_mul_eq_div]
  have hden_lb : c_pair ^ (((2 * t + 1 : ℕ) : ℝ) / 2) *
      (#(goodTupleFinset A Pset b (ψ k) 2) : ℝ) ^ (((2 * t + 1 : ℕ) : ℝ) / 2) ≤
      (Real.sqrt Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]) ^ (2 * t + 1) := by
    rw [hsqrt_eq, ← Real.mul_rpow hc_pair_pos.le (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (mul_nonneg hc_pair_pos.le (Nat.cast_nonneg _)) hlo (by positivity)
  have hden_pos : 0 < c_pair ^ (((2 * t + 1 : ℕ) : ℝ) / 2) *
      (#(goodTupleFinset A Pset b (ψ k) 2) : ℝ) ^ (((2 * t + 1 : ℕ) : ℝ) / 2) :=
    mul_pos hc_rpow hS_rpow
  have hmom_le : |centralMoment (typeSolCount A Pset b (ψ k)) (2 * t + 1)
        (randIntSet (ψ k) (p (ψ k)))| ≤
      (#(goodTupleFinset A Pset b (ψ k) (2 * t + 1) \
          pairedTupleFinset A Pset b (ψ k) (2 * t + 1)) : ℝ) := by
    have h := abs_centralMoment_sub_paired_le A Pset b (ψ k) (2 * t + 1) (p (ψ k))
    rw [pairedTupleFinset_odd, Finset.sum_empty, sub_zero] at h
    rw [pairedTupleFinset_odd]
    exact h
  rw [abs_div, abs_of_pos (hden_pos.trans_le hden_lb)]
  calc |centralMoment (typeSolCount A Pset b (ψ k)) (2 * t + 1) (randIntSet (ψ k) (p (ψ k)))| /
        (Real.sqrt Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]) ^ (2 * t + 1)
      ≤ (#(goodTupleFinset A Pset b (ψ k) (2 * t + 1) \
            pairedTupleFinset A Pset b (ψ k) (2 * t + 1)) : ℝ) /
          (Real.sqrt
            Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]) ^ (2 * t + 1) :=
        div_le_div_of_nonneg_right hmom_le (hden_pos.trans_le hden_lb).le
    _ ≤ (#(goodTupleFinset A Pset b (ψ k) (2 * t + 1) \
            pairedTupleFinset A Pset b (ψ k) (2 * t + 1)) : ℝ) /
          (c_pair ^ (((2 * t + 1 : ℕ) : ℝ) / 2) *
            (#(goodTupleFinset A Pset b (ψ k) 2) : ℝ) ^ (((2 * t + 1 : ℕ) : ℝ) / 2)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden_lb
    _ = (c_pair ^ (((2 * t + 1 : ℕ) : ℝ) / 2))⁻¹ *
          ((#(goodTupleFinset A Pset b (ψ k) (2 * t + 1) \
              pairedTupleFinset A Pset b (ψ k) (2 * t + 1)) : ℝ) /
            (#(goodTupleFinset A Pset b (ψ k) 2) : ℝ) ^ (((2 * t + 1 : ℕ) : ℝ) / 2)) := by
        field_simp [hc_rpow.ne', hS_rpow.ne']

private theorem tendstoInDistribution_stdRV_typeSolCount_of_subset_posPartSet_of_tendsto_Ioo
    {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    (p : ℕ → unitInterval) {ψ : ℕ → ℕ} {a : ℝ}
    (hA : IsPositive A) (hAb : IsAbundant A) (hb : (solSet A b).Nonempty)
    (hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin m))) ∈ Pset)
    (hP : Pset ⊆ posPartSet A)
    (hψ : StrictMono ψ) (ha0 : 0 < a) (ha1 : a < 1)
    (hp : Tendsto (fun k ↦ (p (ψ k) : ℝ)) atTop (𝓝 a)) :
    TendstoInDistribution
      (fun k ↦ stdRV (typeSolCount A Pset b (ψ k)) (randIntSet (ψ k) (p (ψ k))))
      atTop id (fun k ↦ randIntSet (ψ k) (p (ψ k))) (gaussianReal 0 1) := by
  let c_pair : ℝ := a ^ (2 * m) * (1 - a) / 2
  have hc_pair_pos : 0 < c_pair := by
    have h1a : 0 < 1 - a := sub_pos.mpr ha1
    positivity
  have hp_pow : Tendsto (fun k ↦ (p (ψ k) : ℝ) ^ (2 * m) * (1 - (p (ψ k) : ℝ))) atTop
      (𝓝 (a ^ (2 * m) * (1 - a))) :=
    (hp.pow (2 * m)).mul (tendsto_const_nhds.sub hp)
  have hc_pair_ev : ∀ᶠ k in atTop,
      c_pair ≤ (p (ψ k) : ℝ) ^ (2 * m) * (1 - (p (ψ k) : ℝ)) := by
    have ha_prod : 0 < a ^ (2 * m) * (1 - a) := mul_pos (pow_pos ha0 _) (sub_pos.mpr ha1)
    have hlt : c_pair < a ^ (2 * m) * (1 - a) := by dsimp [c_pair]; linarith
    filter_upwards [hp_pow.eventually (Ioi_mem_nhds hlt)] with k hk
    exact hk.le
  obtain ⟨c_lb, hc_lb, N₀, hN₀⟩ :=
    exists_pos_mul_pow_le_card_goodTupleFinset_two hA hAb hb hbot
  have hS₂_lb : ∀ᶠ k in atTop,
      c_lb * (ψ k : ℝ) ^ (2 * (m - intRank A - 1) + 1) ≤
        (#(goodTupleFinset A Pset b (ψ k) 2) : ℝ) := by
    filter_upwards [hψ.tendsto_atTop.eventually (eventually_ge_atTop N₀)] with k hk
    exact hN₀ (ψ k) hk
  have hS₂_pos : ∀ᶠ k in atTop, (0 : ℝ) < (#(goodTupleFinset A Pset b (ψ k) 2) : ℝ) := by
    filter_upwards [hS₂_lb, hψ.tendsto_atTop.eventually (eventually_ge_atTop 1)] with k hk_lb hk1
    exact (mul_pos hc_lb (pow_pos (Nat.cast_pos.mpr hk1) _)).trans_le hk_lb
  have hVar_cmp : ∀ᶠ k in atTop,
      c_pair * (#(goodTupleFinset A Pset b (ψ k) 2) : ℝ) ≤
        Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))] := by
    filter_upwards [hc_pair_ev] with k hk
    have hmul := mul_card_goodTupleFinset_le_variance_typeSolCount A Pset b (ψ k) (p (ψ k))
    exact (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)).trans hmul
  have hVar_pos : ∀ᶠ k in atTop,
      0 < Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))] := by
    filter_upwards [hVar_cmp, hS₂_pos] with k hlo hpos
    exact (mul_pos hc_pair_pos hpos).trans_le hlo
  refine tendstoInDistribution_gaussianReal_of_moment_goal
    (fun k ↦ (measurable_typeSolCount A Pset b (ψ k)).aemeasurable)
    (fun m' ↦ Eventually.of_forall fun k ↦
      integrable_typeSolCount_sub_pow A Pset b (ψ k) m' (p (ψ k)))
    hVar_pos
    (tendsto_even_moment_div_variance p hA hAb hb hbot hP hψ hc_pair_pos hc_lb hS₂_lb hVar_cmp)
    (tendsto_odd_moment_div_sqrt_variance p hA hAb hb hbot hP hψ hc_pair_pos hc_lb hS₂_lb
      hVar_cmp)

/-- **Case 1 (`0 < a < 1`) central limit theorem (`\label{proof: case0<a<1}`):**
if `A` is positive and abundant, `(solSet A b).Nonempty`, `⊥ ∈ Pset`, every `P ∈ Pset` with
nonempty contracted proper solution set lies in `(posPartSet A)`, and `(p (ψ k) : ℝ) → a ∈ (0, 1)`
along a strictly increasing subsequence `ψ`, then the standardized type-`Pset` solution count
`stdRV (typeSolCount A Pset b (ψ k)) (randIntSet (ψ k) (p (ψ k)))` converges in distribution to the
standard normal distribution `gaussianReal 0 1`. -/
theorem tendstoInDistribution_stdRV_typeSolCount_of_tendsto_Ioo
    {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    (p : ℕ → unitInterval) {ψ : ℕ → ℕ} {a : ℝ}
    (hA : IsPositive A) (hAb : IsAbundant A) (hb : (solSet A b).Nonempty)
    (hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin m))) ∈ Pset)
    (hpos : ∀ P ∈ Pset, (properSolSet (contractedMatrix A P) b).Nonempty → P ∈ posPartSet A)
    (hψ : StrictMono ψ) (ha0 : 0 < a) (ha1 : a < 1)
    (hp : Tendsto (fun k ↦ (p (ψ k) : ℝ)) atTop (𝓝 a)) :
    TendstoInDistribution
      (fun k ↦ stdRV (typeSolCount A Pset b (ψ k)) (randIntSet (ψ k) (p (ψ k))))
      atTop id (fun k ↦ randIntSet (ψ k) (p (ψ k))) (gaussianReal 0 1) := by
  let Pset' := filterNonemptyPartSet A Pset b
  have hbot' : (⊥ : Finpartition (Finset.univ : Finset (Fin m))) ∈ Pset' :=
    bot_mem_filterNonemptyPartSet hA hb hbot
  have hP' : Pset' ⊆ posPartSet A := fun P hP ↦ by
    obtain ⟨hP_in, hne⟩ := mem_filterNonemptyPartSet.mp hP
    exact hpos P hP_in hne
  have hmain := tendstoInDistribution_stdRV_typeSolCount_of_subset_posPartSet_of_tendsto_Ioo
    p hA hAb hb hbot' hP' hψ ha0 ha1 hp
  have hcongr : (fun k ↦ stdRV (typeSolCount A Pset' b (ψ k)) (randIntSet (ψ k) (p (ψ k)))) =
      (fun k ↦ stdRV (typeSolCount A Pset b (ψ k)) (randIntSet (ψ k) (p (ψ k)))) := by
    ext k S
    rw [← typeSolCount_filterNonemptyPartSet A Pset b (ψ k)]
  rw [← hcongr]
  exact hmain

end Papers.arxiv_2111_03526
