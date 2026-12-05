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

public import Papers.arxiv_2111_03526.MilkyWay

import Papers.arxiv_2111_03526.BlockDiag

/-!
# Milky-Way and Component-Tree Counting Bounds for Case 2

Formalizes the constructive milky-way lower bound and spanning-forest component-tree upper bounds
for Case 2 (`a = 1`, `\label{proof: casea=1}`) in Section 3 (`\label{sec:mainProofIf}`) of
`solutions-systems-draft_06.tex`:

1. **Milky-way lower bound (`exists_pos_mul_pow_le_card_milkyWayFinset`)**: for `1 ≤ s`,
   `2 * s ≤ k`, positive abundant `A`, and `⊥ ∈ Pset`, gluing `s` iterated star-compounded blocks
   via `blockDiagonal'` and `milkyWayCompMat` yields `Ω(n ^ (k * (m - rk(A) - 1) + s))`
   `s`-milky ways in `milkyWayFinset A Pset b n k s`.
2. **Spanning-forest component ordering (`overlapAdj`, `overlapComponents`)**: connected
   components of the solution-overlap graph, exact additivity of `tupleCoverNum` across
   components, and a constructive spanning-forest ordering plan allowing a prescribed first edge.
3. **Component-tree counting bounds**: prefix-product bounds bounding `milkyWayFinset` by
   `O(n ^ (k * (m - rk(A) - 1) + s))`, `coverTupleFinset` uniformly by
   `O(n ^ (k * (m - rk(A) - 1) + k / 2))`, `coverTupleFinset \ milkyWayFinset` by
   `O(n ^ (k * (m - rk(A) - 1) + (s - 1)))`, and bounded-component `goodTupleFinset` tuples.

## Main declarations

* `exists_pos_mul_pow_le_card_milkyWayFinset`: `Ω(n ^ (k * (m - intRank A - 1) + s))` lower bound
  on `#(milkyWayFinset A Pset b n k s)`.
* `overlapAdj`, `overlapComponents`: solution-overlap adjacency relation and component partition.
* `exists_card_filter_goodTupleFinset_components_le`: `O(n ^ (k * (m - intRank A - 1) + cMax))`
  upper bound on tuples in `goodTupleFinset` with at most `cMax` overlap components.
* `exists_card_milkyWayFinset_le`, `exists_card_coverTupleFinset_le`,
  `exists_card_coverTupleFinset_sdiff_milkyWayFinset_le`: exact Case 2 cardinality upper bounds.

## Source correspondence

Corresponds to `solutions-systems-draft_06.tex`,
Section `\label{sec:mainProofIf}`, Subsection `\label{proof: casea=1}`:
* Milky-way lower bound via `\label{lemma:milkyWayCompMat}`:
  `exists_pos_mul_pow_le_card_milkyWayFinset`.
* Case 2 non-milky-way and cover-set cardinality bounds:
  `exists_card_milkyWayFinset_le`, `exists_card_coverTupleFinset_le`,
  `exists_card_coverTupleFinset_sdiff_milkyWayFinset_le`.

## Source notes

* In Case 2 (`\label{proof: casea=1}`, `.tex:675, 686`), the component-tree argument proved here
  establishes the full moment bounds directly without using the single-solution deletion subclaim
  disproved by `erratum_case2_four_path_counterexample` in `CaseDenseP.lean`.
-/

public section

namespace Papers.arxiv_2111_03526

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Finset Nat ProbabilityTheory Topology

/-! ### 1. Lower bound on `milkyWayFinset` (`\label{lemma:milkyWayCompMat}`) -/

section MilkyWayLowerBound

private lemma intRank_add_two_le_of_isAbundant {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    (hAb : IsAbundant A) : intRank A + 2 ≤ m := by
  have hm3 : 3 ≤ m := hAb.three_le_cols
  have hle := hAb.intRank_le_compl_add_sub_two (Q := Finset.univ)
    (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  rw [Finset.compl_univ, intRank_colSubmatrix_empty, Finset.card_univ, Fintype.card_fin,
    zero_add] at hle
  omega

private lemma intRank_add_one_le_of_posPartSet {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {P : Finpartition (Finset.univ : Finset (Fin m))} (hP : P ∈ posPartSet A) (hm : 0 < m) :
    intRank A + 1 ≤ m := by
  obtain ⟨hval, hpos⟩ := mem_posPartSet.mp hP
  obtain ⟨y, hy0, hypos⟩ := hpos.1
  have hne_univ : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hP_pos : 0 < #P.parts := (P.parts_nonempty hne_univ.ne_empty).card_pos
  have hlt : intRank (contractedMatrix A P) < #P.parts := by
    by_contra hge
    have heq : intRank (contractedMatrix A P) = #P.parts :=
      le_antisymm (by simpa [Fintype.card_fin] using intRank_le_card_cols (contractedMatrix A P))
        (by omega)
    let Mℚ : Matrix (Fin r) (Fin #P.parts) ℚ := (contractedMatrix A P).map ((↑) : ℤ → ℚ)
    have hinj : LinearMap.ker Mℚ.mulVecLin = ⊥ := by
      have hfin : Module.finrank ℚ (LinearMap.range Mℚ.mulVecLin) = #P.parts := heq
      have hrn := LinearMap.finrank_range_add_finrank_ker Mℚ.mulVecLin
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hfin] at hrn
      exact Submodule.finrank_eq_zero.mp (by omega)
    let yℚ : Fin #P.parts → ℚ := fun k ↦ (y k : ℚ)
    have hyℚ : yℚ ∈ LinearMap.ker Mℚ.mulVecLin := by
      rw [LinearMap.mem_ker]
      ext i
      have hi := congrFun hy0 i
      have hsum : (∑ k : Fin #P.parts, (contractedMatrix A P i k : ℚ) * (y k : ℚ)) =
          ((∑ k : Fin #P.parts, contractedMatrix A P i k * y k : ℤ) : ℚ) := by
        push_cast; rfl
      simpa [Mℚ, mulVec, dotProduct, map_apply, yℚ, hsum] using congrArg ((↑) : ℤ → ℚ) hi
    rw [hinj, Submodule.mem_bot] at hyℚ
    have h0' : y ⟨0, hP_pos⟩ = 0 := Int.cast_eq_zero.mp (congrFun hyℚ ⟨0, hP_pos⟩)
    have := hypos ⟨0, hP_pos⟩
    omega
  have hPm : #P.parts ≤ m := by
    rw [← card_partReps P]
    exact (Finset.card_le_univ _).trans_eq (Finset.card_fin m)
  rw [mem_validPartSet.mp hval] at hlt
  omega

/-- Constructive lower bound on `s`-milky ways: if `A` is positive and abundant,
`(solSet A b).Nonempty`, `⊥ ∈ Pset`, `1 ≤ s`, and `2 * s ≤ k`, then
`#(milkyWayFinset A Pset b n k s) ≥ c * n ^ (k * (m - intRank A - 1) + s)` eventually. -/
theorem exists_pos_mul_pow_le_card_milkyWayFinset {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    (hA : IsPositive A) (hAb : IsAbundant A) (hb : (solSet A b).Nonempty)
    (hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin m))) ∈ Pset)
    {k s : ℕ} (hs : 1 ≤ s) (hsk : 2 * s ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      c * (n : ℝ) ^ (k * (m - intRank A - 1) + s) ≤
        (#(milkyWayFinset A Pset b n k s) : ℝ) := by
  classical
  have hm3 : 3 ≤ m := hAb.three_le_cols
  have hrk2 : intRank A + 2 ≤ m := intRank_add_two_le_of_isAbundant hAb
  let q₀ : Fin m := ⟨0, by omega⟩
  let Q : Finset (Fin m) := {q₀}
  have hQ1 : #Q = 1 := Finset.card_singleton q₀
  let t : Fin s → ℕ := fun a ↦ if a.1 + 1 = s then k - 2 * s else 0
  let aLast : Fin s := ⟨s - 1, by omega⟩
  have ht_last : t aLast = k - 2 * s :=
    ite_eq_left_iff.mpr fun h ↦ absurd (by omega : s - 1 + 1 = s) h
  have ht_other {a : Fin s} (ha : a ≠ aLast) : t a = 0 :=
    ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp [aLast]; omega)) ha
  have ht_sum : (∑ a : Fin s, (t a + 2)) = k := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ aLast), ht_last]
    have hrest : ∑ a ∈ Finset.univ.erase aLast, (t a + 2) = (s - 1) * 2 := by
      calc ∑ a ∈ Finset.univ.erase aLast, (t a + 2)
          = ∑ _a ∈ Finset.univ.erase aLast, 2 :=
            Finset.sum_congr rfl fun a ha ↦ by rw [ht_other (Finset.mem_erase.mp ha).1]
        _ = (s - 1) * 2 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]
    rw [hrest]; omega
  let B (a : Fin s) := iterCompoundedSelf A Q (t a)
  have hM_pos : IsPositive (blockDiagonal' B) :=
    isPositive_blockDiagonal' fun a ↦ (milkyWayCompMat (t a) hA hAb hQ1).1
  let bDiag : (Σ a : Fin s, Fin (iterCompRows r (t a))) → ℤ :=
    fun p ↦ iterRepeatVec b (t p.1) p.2
  have hstar_proj_eq (x₀ : Fin m → ℤ) (a : Fin s) (c : Fin (t a + 2)) :
      starGluedProj c
        (Sum.elim (fun q : ↥Q ↦ x₀ q.1) (fun p : Fin (t a + 2) × ↥Qᶜ ↦ x₀ p.2.1)) = x₀ := by
    ext j
    by_cases hj : j ∈ Q
    · rw [starGluedProj_of_mem c _ hj]; rfl
    · rw [starGluedProj_of_notMem c _ hj]; rfl
  have hiter_mulVec (a : Fin s) (w : Fin (iterCompCols m #Q (t a)) → ℤ) (c : Fin (t a + 2))
      (i : Fin r) :
      (B a *ᵥ w) (iterRowEquiv r (t a) ⟨c, i⟩) =
        (A *ᵥ starGluedProj c (fun col ↦ w (iterColEquiv Q (t a) col))) i := by
    have hsum : (B a *ᵥ w) (iterRowEquiv r (t a) ⟨c, i⟩) =
        (starGluedMat A Q (t a + 2) *ᵥ (fun col ↦ w (iterColEquiv Q (t a) col))) ⟨c, i⟩ := by
      simp only [mulVec, dotProduct]
      rw [← Equiv.sum_comp (iterColEquiv Q (t a))]
      refine Finset.sum_congr rfl fun col _ ↦ ?_
      dsimp only [B]
      rw [iterCompoundedSelf_eq_reindex_starGluedMat, reindex_apply, submatrix_apply,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hsum.trans (mulVec_starGluedMat A Q (t a + 2) _ c i)
  have hbDiag : (solSet (blockDiagonal' B) bDiag).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hb
    let yStar (a : Fin s) : ↥Q ⊕ (Fin (t a + 2) × ↥Qᶜ) → ℤ :=
      Sum.elim (fun q ↦ x₀ q.1) (fun p ↦ x₀ p.2.1)
    let z₀ : (Σ a : Fin s, Fin (iterCompCols m #Q (t a))) → ℤ :=
      fun ⟨a, col⟩ ↦ yStar a ((iterColEquiv Q (t a)).symm col)
    refine ⟨z₀, mem_solSet.mpr ?_⟩
    ext ⟨a, row⟩
    obtain ⟨⟨c, i⟩, rfl⟩ := (iterRowEquiv r (t a)).surjective row
    rw [mulVec_blockDiagonal']
    have hz_eq : (fun col ↦ z₀ ⟨a, iterColEquiv Q (t a) col⟩) = yStar a := by
      ext col; simp [z₀]
    rw [hiter_mulVec a (fun j ↦ z₀ ⟨a, j⟩) c i, hz_eq, hstar_proj_eq x₀ a c]
    calc (A *ᵥ x₀) i = b i := congrFun (mem_solSet.mp hx₀) i
      _ = bDiag ⟨a, iterRowEquiv r (t a) ⟨c, i⟩⟩ :=
          (iterRepeatVec_apply_iterRowEquiv b (t a) c i).symm
  obtain ⟨c, hc0, N₀, hN₀⟩ := exists_pos_mul_pow_le_card_properSolFinset hM_pos hbDiag
  have hrk_compl : intRank (colSubmatrix A Qᶜ) = intRank A := by
    have hcompl : Qᶜ = Finset.univ.erase q₀ := by ext j; simp [Q]
    rw [hcompl, hA.intRank_erase_eq q₀]
  have hcol_card :
      Fintype.card (Σ a : Fin s, Fin (iterCompCols m #Q (t a))) = k * (m - 1) + s := by
    rw [Fintype.card_sigma]
    have hterm (a : Fin s) :
        Fintype.card (Fin (iterCompCols m #Q (t a))) = (t a + 2) * (m - 1) + 1 := by
      rw [Fintype.card_fin, iterCompCols_eq (card_le_cols Q), hQ1]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ht_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hrk_total : intRank (blockDiagonal' B) = k * intRank A := by
    rw [intRank_blockDiagonal']
    have hterm (a : Fin s) : intRank (B a) = (t a + 2) * intRank A := by
      dsimp only [B]
      rw [intRank_iterCompoundedSelf, hrk_compl]; ring
    simp_rw [hterm, ← Finset.sum_mul, ht_sum]
  have hexp :
      Fintype.card (Σ a : Fin s, Fin (iterCompCols m #Q (t a))) - intRank (blockDiagonal' B) =
        k * (m - intRank A - 1) + s := by
    rw [hcol_card, hrk_total]
    have hm1 : intRank A ≤ m - 1 := by omega
    have hmul : k * intRank A ≤ k * (m - 1) := Nat.mul_le_mul_left k hm1
    have hsub : m - 1 - intRank A = m - intRank A - 1 := by omega
    rw [Nat.add_comm (k * (m - 1)) s, Nat.add_sub_assoc hmul s, Nat.add_comm s _,
      ← Nat.mul_sub_left_distrib, hsub]
  rw [hexp] at hN₀
  refine ⟨c, hc0, N₀, fun n hn ↦ (hN₀ n hn).trans ?_⟩
  let eIdx : (Σ a : Fin s, Fin (t a + 2)) ≃ Fin k :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, ht_sum])
  let solOf (z : (Σ a : Fin s, Fin (iterCompCols m #Q (t a))) → ℤ)
      (p : Σ a : Fin s, Fin (t a + 2)) : Fin m → ℤ :=
    starGluedProj p.2 (fun col ↦ z ⟨p.1, iterColEquiv Q (t p.1) col⟩)
  let toTuple (z : (Σ a : Fin s, Fin (iterCompCols m #Q (t a))) → ℤ) (i : Fin k) : Fin m → ℤ :=
    solOf z (eIdx.symm i)
  have hmaps : Set.MapsTo toTuple (properSolFinset (blockDiagonal' B) bDiag n)
      (milkyWayFinset A Pset b n k s) := by
    intro z hz
    rw [Finset.mem_coe, mem_properSolFinset] at hz
    have hsol_eq_iff (p₁ p₂ : Σ a : Fin s, Fin (t a + 2)) (j₁ j₂ : Fin m) :
        solOf z p₁ j₁ = solOf z p₂ j₂ ↔
          p₁.1 = p₂.1 ∧
            ((j₁ ∈ Q ∧ j₂ ∈ Q ∧ j₁ = j₂) ∨
              (j₁ ∉ Q ∧ j₂ ∉ Q ∧ HEq p₁.2 p₂.2 ∧ j₁ = j₂)) := by
      rcases p₁ with ⟨a₁, c₁⟩
      rcases p₂ with ⟨a₂, c₂⟩
      dsimp only [solOf]
      constructor
      · intro h
        by_cases hj1 : j₁ ∈ Q <;> by_cases hj2 : j₂ ∈ Q
        · rw [starGluedProj_of_mem _ _ hj1, starGluedProj_of_mem _ _ hj2] at h
          rcases Sigma.ext_iff.mp (hz.2.1 h) with ⟨ha, hk⟩; subst ha
          have hq := Sum.inl.inj ((iterColEquiv Q (t a₁)).injective (eq_of_heq hk))
          exact ⟨rfl, Or.inl ⟨hj1, hj2, congrArg Subtype.val hq⟩⟩
        · rw [starGluedProj_of_mem _ _ hj1, starGluedProj_of_notMem _ _ hj2] at h
          rcases Sigma.ext_iff.mp (hz.2.1 h) with ⟨ha, hk⟩; subst ha
          exact absurd ((iterColEquiv Q (t a₁)).injective (eq_of_heq hk)) (by simp)
        · rw [starGluedProj_of_notMem _ _ hj1, starGluedProj_of_mem _ _ hj2] at h
          rcases Sigma.ext_iff.mp (hz.2.1 h) with ⟨ha, hk⟩; subst ha
          exact absurd ((iterColEquiv Q (t a₁)).injective (eq_of_heq hk)) (by simp)
        · rw [starGluedProj_of_notMem _ _ hj1, starGluedProj_of_notMem _ _ hj2] at h
          rcases Sigma.ext_iff.mp (hz.2.1 h) with ⟨ha, hk⟩; subst ha
          have hp := Prod.ext_iff.mp
            (Sum.inr.inj ((iterColEquiv Q (t a₁)).injective (eq_of_heq hk)))
          exact ⟨rfl, Or.inr ⟨hj1, hj2, heq_of_eq hp.1, congrArg Subtype.val hp.2⟩⟩
      · rintro ⟨ha, ⟨hj1, hj2, hj⟩ | ⟨hj1, hj2, hc, hj⟩⟩
        · subst ha; subst hj; simp [starGluedProj_of_mem _ _ hj1]
        · subst ha; cases eq_of_heq hc; subst hj; simp [starGluedProj_of_notMem _ _ hj1]
    have hsol_mem (p : Σ a : Fin s, Fin (t a + 2)) : solOf z p ∈ typeSolFinset A Pset b n := by
      rw [mem_typeSolFinset]
      refine ⟨?_, ?_, ?_⟩
      · ext i
        calc (A *ᵥ solOf z p) i
            = (B p.1 *ᵥ fun j ↦ z ⟨p.1, j⟩) (iterRowEquiv r (t p.1) ⟨p.2, i⟩) :=
              (hiter_mulVec p.1 (fun j ↦ z ⟨p.1, j⟩) p.2 i).symm
          _ = (blockDiagonal' B *ᵥ z) ⟨p.1, iterRowEquiv r (t p.1) ⟨p.2, i⟩⟩ := by
              rw [mulVec_blockDiagonal']
          _ = bDiag ⟨p.1, iterRowEquiv r (t p.1) ⟨p.2, i⟩⟩ := congrFun hz.1 _
          _ = b i := iterRepeatVec_apply_iterRowEquiv b (t p.1) p.2 i
      · have hinj : Function.Injective (solOf z p) := fun j₁ j₂ hj ↦ by
          rcases (hsol_eq_iff p p j₁ j₂).mp hj with ⟨_, ⟨_, _, hjj⟩ | ⟨_, _, _, hjj⟩⟩ <;> exact hjj
        rwa [solFinpartition_eq_bot_iff_injective.mpr hinj]
      · intro j; dsimp only [solOf]
        by_cases hj : j ∈ Q
        · rw [starGluedProj_of_mem _ _ hj]; exact hz.2.2 _
        · rw [starGluedProj_of_notMem _ _ hj]; exact hz.2.2 _
    have hgood : toTuple z ∈ goodTupleFinset A Pset b n k := by
      rw [mem_goodTupleFinset]
      refine ⟨fun i ↦ hsol_mem (eIdx.symm i), fun i ↦ ?_⟩
      rcases heq_i : eIdx.symm i with ⟨a, c⟩
      let c' : Fin (t a + 2) := ⟨(c.1 + 1) % (t a + 2), Nat.mod_lt _ (by omega)⟩
      have hcc' : c' ≠ c := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [c'] at hv
        have hlt : c.1 < t a + 2 := c.2
        rcases eq_or_ne (c.1 + 1) (t a + 2) with h1 | h1
        · rw [h1, Nat.mod_self] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      let j : Fin k := eIdx ⟨a, c'⟩
      have hji : j ≠ i := fun h ↦ hcc' <| eq_of_heq <| (Sigma.ext_iff.mp
        ((eIdx.symm_apply_apply ⟨a, c'⟩).symm.trans ((congrArg eIdx.symm h).trans heq_i))).2
      refine ⟨j, hji, Finset.not_disjoint_iff.mpr ⟨toTuple z i q₀, mem_solImg.mpr ⟨q₀, rfl⟩,
        mem_solImg.mpr ⟨q₀, ?_⟩⟩⟩
      dsimp only [toTuple]
      rw [eIdx.symm_apply_apply, heq_i, hsol_eq_iff]
      exact ⟨rfl, Or.inl ⟨Finset.mem_singleton_self q₀, Finset.mem_singleton_self q₀, rfl⟩⟩
    rw [Finset.mem_coe, mem_milkyWayFinset]
    refine ⟨hgood, ?_⟩
    let rel : Setoid (Fin k) := Setoid.ker fun i ↦ (eIdx.symm i).1
    have hrel_dec : DecidableRel rel :=
      fun i₁ i₂ ↦ inferInstanceAs (Decidable ((eIdx.symm i₁).1 = (eIdx.symm i₂).1))
    let C : Finpartition (Finset.univ : Finset (Fin k)) := @Finpartition.ofSetoid _ _ _ rel hrel_dec
    have hC_mem_part {i₁ i₂ : Fin k} :
        i₂ ∈ C.part i₁ ↔ (eIdx.symm i₁).1 = (eIdx.symm i₂).1 :=
      @Finpartition.mem_part_ofSetoid_iff_rel _ _ i₁ _ rel hrel_dec i₂
    have hC_card : #C.parts = s := by
      let partOf (a : Fin s) : Finset (Fin k) := C.part (eIdx ⟨a, ⟨0, by omega⟩⟩)
      have hpart_inj : Function.Injective partOf := fun a₁ a₂ h ↦ by
        have hmem : eIdx ⟨a₁, ⟨0, by omega⟩⟩ ∈ partOf a₂ := by
          rw [← h]; exact C.mem_part (Finset.mem_univ _)
        rw [hC_mem_part, eIdx.symm_apply_apply, eIdx.symm_apply_apply] at hmem
        exact hmem.symm
      have hpart_img : (Finset.univ : Finset (Fin s)).image partOf = C.parts := by
        ext B; rw [Finset.mem_image]
        refine ⟨by rintro ⟨a, -, rfl⟩; exact C.part_mem.2 (Finset.mem_univ _), fun hB ↦ ?_⟩
        obtain ⟨i, hiB⟩ := C.nonempty_of_mem_parts hB
        refine ⟨(eIdx.symm i).1, Finset.mem_univ _, C.part_eq_of_mem hB ?_⟩
        rw [← C.part_eq_of_mem hB hiB, hC_mem_part, eIdx.symm_apply_apply]
      rw [← hpart_img, Finset.card_image_of_injective _ hpart_inj, Finset.card_univ,
        Fintype.card_fin]
    have hC_ge2 : ∀ B ∈ C.parts, 2 ≤ #B := fun B hB ↦ by
      obtain ⟨i₀, hi₀B⟩ := C.nonempty_of_mem_parts hB
      let a := (eIdx.symm i₀).1
      let i1 := eIdx ⟨a, ⟨0, by omega⟩⟩
      let i2 := eIdx ⟨a, ⟨1, by omega⟩⟩
      have h12 : i1 ≠ i2 := fun h ↦ by
        have h' := congrArg eIdx.symm h
        simp only [i1, i2, eIdx.symm_apply_apply] at h'
        have hval := congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp h').2)
        change (0 : ℕ) = 1 at hval; omega
      have hi1B : i1 ∈ B := by rw [← C.part_eq_of_mem hB hi₀B, hC_mem_part, eIdx.symm_apply_apply]
      have hi2B : i2 ∈ B := by rw [← C.part_eq_of_mem hB hi₀B, hC_mem_part, eIdx.symm_apply_apply]
      exact Finset.one_lt_card.mpr ⟨i1, hi1B, i2, hi2B, h12⟩
    let hub (B : ↥C.parts) : ℤ :=
      z ⟨(eIdx.symm (B.1.min' (C.nonempty_of_mem_parts B.2))).1,
        iterColEquiv Q (t _) (Sum.inl ⟨q₀, Finset.mem_singleton_self q₀⟩)⟩
    have hhub_eq (B : ↥C.parts) {i : Fin k} (hi : i ∈ B.1) : toTuple z i q₀ = hub B := by
      let i₀ := B.1.min' (C.nonempty_of_mem_parts B.2)
      have ha_eq : (eIdx.symm i).1 = (eIdx.symm i₀).1 := by
        rw [← C.part_eq_of_mem B.2 (Finset.min'_mem _ _)] at hi
        exact (hC_mem_part.mp hi).symm
      dsimp only [toTuple, solOf, hub]
      rw [starGluedProj_of_mem _ _ (Finset.mem_singleton_self q₀)]
      congr 1; rw [ha_eq]
    rw [isMilkyWay_iff]
    refine ⟨C, hub, hC_card, hC_ge2,
      fun B i hi ↦ hhub_eq B hi ▸ mem_solImg.mpr ⟨q₀, rfl⟩,
      fun B i hi j hj hij ↦ ?_, fun B₁ hB₁ B₂ hB₂ hB_ne ↦ ?_⟩
    · ext w; rw [Finset.mem_inter, Finset.mem_singleton, mem_solImg, mem_solImg]
      constructor
      · rintro ⟨⟨j₁, rfl⟩, ⟨j₂, hj₂⟩⟩
        have hsame_a : (eIdx.symm i).1 = (eIdx.symm j).1 := by
          obtain ⟨k₀, hk₀⟩ := C.nonempty_of_mem_parts B.2
          rw [← C.part_eq_of_mem B.2 hk₀] at hi hj
          exact (hC_mem_part.mp hi).symm.trans (hC_mem_part.mp hj)
        have hne_c : ¬ HEq (eIdx.symm i).2 (eIdx.symm j).2 := fun hc ↦
          hij (eIdx.symm.injective (Sigma.ext hsame_a hc))
        rcases ((hsol_eq_iff (eIdx.symm j) (eIdx.symm i) j₂ j₁).mp hj₂).2 with
          ⟨_, hj1Q, _⟩ | ⟨_, _, hc, _⟩
        · rw [Finset.mem_singleton.mp hj1Q]; exact hhub_eq B hi
        · exact absurd hc.symm hne_c
      · rintro rfl; rw [← hhub_eq B hi]
        exact ⟨⟨q₀, rfl⟩, ⟨q₀, (hhub_eq B hj).trans (hhub_eq B hi).symm⟩⟩
    · rw [Finset.disjoint_left]
      intro w hw₁ hw₂; rw [Finset.mem_biUnion] at hw₁ hw₂
      obtain ⟨i₁, hi₁B, hwi₁⟩ := hw₁; obtain ⟨i₂, hi₂B, hwi₂⟩ := hw₂
      obtain ⟨j₁, rfl⟩ := mem_solImg.mp hwi₁; obtain ⟨j₂, hj₂⟩ := mem_solImg.mp hwi₂
      have ha_eq : (eIdx.symm i₁).1 = (eIdx.symm i₂).1 :=
        ((hsol_eq_iff (eIdx.symm i₂) (eIdx.symm i₁) j₂ j₁).mp hj₂).1.symm
      have hi2_part : i₂ ∈ C.part i₁ := hC_mem_part.mpr ha_eq
      rw [C.part_eq_of_mem hB₁ hi₁B] at hi2_part
      exact hB_ne ((C.part_eq_of_mem hB₁ hi2_part).symm.trans (C.part_eq_of_mem hB₂ hi₂B))
  have hinj : Set.InjOn toTuple (properSolFinset (blockDiagonal' B) bDiag n) := fun z₁ _ z₂ _ h ↦ by
    ext ⟨a, colIdx⟩
    obtain ⟨col, rfl⟩ := (iterColEquiv Q (t a)).surjective colIdx
    rcases col with q | ⟨c, j⟩
    · have hq_sub : q = ⟨q₀, Finset.mem_singleton_self q₀⟩ :=
        Subtype.ext (Finset.mem_singleton.mp q.2)
      have hz := congrFun (congrFun h (eIdx ⟨a, ⟨0, by omega⟩⟩)) q₀
      dsimp only [toTuple, solOf] at hz
      rw [eIdx.symm_apply_apply, starGluedProj_of_mem _ _ (Finset.mem_singleton_self q₀),
        starGluedProj_of_mem _ _ (Finset.mem_singleton_self q₀)] at hz
      simpa [hq_sub] using hz
    · have hj : j.1 ∉ Q := Finset.mem_compl.mp j.2
      have hz := congrFun (congrFun h (eIdx ⟨a, c⟩)) j.1
      dsimp only [toTuple, solOf] at hz
      rw [eIdx.symm_apply_apply, starGluedProj_of_notMem _ _ hj, starGluedProj_of_notMem _ _ hj]
        at hz
      simpa using hz
  exact_mod_cast Finset.card_le_card_of_injOn toTuple hmaps hinj

end MilkyWayLowerBound

/-! ### 2. Overlap components, cover additivity, and spanning-forest ordering -/

section OverlapComponents

/-- Adjacency on `Fin k` induced by non-disjoint solution images `solImg (χ i) ∩ solImg (χ j)`. -/
def overlapAdj {m k : ℕ} (χ : Fin k → Fin m → ℤ) (i j : Fin k) : Prop :=
  i ≠ j ∧ ¬ Disjoint (solImg (χ i)) (solImg (χ j))

theorem overlapAdj_def {m k : ℕ} (χ : Fin k → Fin m → ℤ) (i j : Fin k) :
    overlapAdj χ i j = (i ≠ j ∧ ¬ Disjoint (solImg (χ i)) (solImg (χ j))) := by rfl

private lemma overlapAdj_symm {m k : ℕ} {χ : Fin k → Fin m → ℤ} {i j : Fin k}
    (h : overlapAdj χ i j) : overlapAdj χ j i :=
  ⟨h.1.symm, fun hdj ↦ h.2 hdj.symm⟩

private def overlapSetoid {m k : ℕ} (χ : Fin k → Fin m → ℤ) : Setoid (Fin k) where
  r := Relation.ReflTransGen (overlapAdj χ)
  iseqv :=
    { refl := fun _ ↦ Relation.ReflTransGen.refl
      symm := fun h ↦ by
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hbc ih => exact (Relation.ReflTransGen.single (overlapAdj_symm hbc)).trans ih
      trans := fun h1 h2 ↦ h1.trans h2 }

/-- Partition of `Fin k` into connected components of the overlap relation `overlapAdj χ`. -/
noncomputable def overlapComponents {m k : ℕ} (χ : Fin k → Fin m → ℤ) :
    Finpartition (Finset.univ : Finset (Fin k)) := by
  classical
  exact Finpartition.ofSetoid (overlapSetoid χ)

theorem mem_part_overlapComponents {m k : ℕ} {χ : Fin k → Fin m → ℤ} {i j : Fin k} :
    j ∈ (overlapComponents χ).part i ↔ Relation.ReflTransGen (overlapAdj χ) i j := by
  classical
  rw [overlapComponents]
  exact Finpartition.mem_part_ofSetoid_iff_rel

theorem disjoint_biUnion_overlapComponents {m k : ℕ} {χ : Fin k → Fin m → ℤ}
    {B₁ B₂ : Finset (Fin k)} (hB₁ : B₁ ∈ (overlapComponents χ).parts)
    (hB₂ : B₂ ∈ (overlapComponents χ).parts) (hne : B₁ ≠ B₂) :
    Disjoint (B₁.biUnion fun i ↦ solImg (χ i)) (B₂.biUnion fun i ↦ solImg (χ i)) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨i₁, hi₁, hzi₁⟩ := Finset.mem_biUnion.mp hz₁
  obtain ⟨i₂, hi₂, hzi₂⟩ := Finset.mem_biUnion.mp hz₂
  have hij : i₁ ≠ i₂ := fun heq ↦ by
    subst heq
    exact hne (((overlapComponents χ).part_eq_of_mem hB₁ hi₁).symm.trans
      ((overlapComponents χ).part_eq_of_mem hB₂ hi₂))
  have hi₂_part : i₂ ∈ (overlapComponents χ).part i₁ :=
    mem_part_overlapComponents.mpr
      (Relation.ReflTransGen.single ⟨hij, Finset.not_disjoint_iff.mpr ⟨z, hzi₁, hzi₂⟩⟩)
  rw [(overlapComponents χ).part_eq_of_mem hB₁ hi₁] at hi₂_part
  exact hne (((overlapComponents χ).part_eq_of_mem hB₁ hi₂_part).symm.trans
    ((overlapComponents χ).part_eq_of_mem hB₂ hi₂))

theorem tupleCoverNum_eq_sum_overlapComponents {m k : ℕ} (χ : Fin k → Fin m → ℤ)
    (hm : 0 < m) :
    tupleCoverNum χ =
      ∑ B ∈ (overlapComponents χ).parts, minHitSetCard (fun i ↦ solImg (χ i)) B := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let C := overlapComponents χ
  let E := fun i : Fin k ↦ solImg (χ i)
  have hE : ∀ i, (E i).Nonempty := fun i ↦ solImg_nonempty (χ i)
  have hle : tupleCoverNum χ ≤ ∑ B ∈ C.parts, minHitSetCard E B := by
    choose H_B hH_mem hH_card using fun B : ↥C.parts ↦
      exists_card_eq_minHitSetCard (nonempty_hitSetFinset fun i _ ↦ hE i)
    let H : Finset ℤ := Finset.univ.biUnion H_B
    have hH : H ∈ hitSetFinset E Finset.univ := by
      rw [mem_hitSetFinset]
      refine ⟨Finset.biUnion_subset.mpr fun B _ ↦ (mem_hitSetFinset.mp (hH_mem B)).1.trans
        (Finset.biUnion_subset_biUnion_of_subset_left E (Finset.subset_univ B.1)),
        fun i _ ↦ ?_⟩
      obtain ⟨B, hBC, hiB⟩ := C.exists_mem (Finset.mem_univ i)
      let bSub : ↥C.parts := ⟨B, hBC⟩
      exact fun hdj ↦ (mem_hitSetFinset.mp (hH_mem bSub)).2 i hiB
        (hdj.mono_left (Finset.subset_biUnion_of_mem H_B (Finset.mem_univ bSub)))
    calc tupleCoverNum χ ≤ #H := by rw [tupleCoverNum_def]; exact minHitSetCard_le_card hH
      _ ≤ ∑ B : ↥C.parts, #(H_B B) := Finset.card_biUnion_le
      _ = ∑ B : ↥C.parts, minHitSetCard E B.1 := Finset.sum_congr rfl fun B _ ↦ hH_card B
      _ = ∑ B ∈ C.parts, minHitSetCard E B := Finset.sum_coe_sort C.parts _
  have hge : ∑ B ∈ C.parts, minHitSetCard E B ≤ tupleCoverNum χ := by
    obtain ⟨H, hH_mem, hH_card⟩ :=
      exists_card_eq_minHitSetCard (nonempty_hitSetFinset fun i _ ↦ hE i)
    rw [tupleCoverNum_def, ← hH_card]
    let U : Finset (Fin k) → Finset ℤ := fun B ↦ B.biUnion E
    have hdisj : (C.parts : Set (Finset (Fin k))).PairwiseDisjoint fun B ↦ H ∩ U B :=
      fun B₁ hB₁ B₂ hB₂ hne ↦ (disjoint_biUnion_overlapComponents hB₁ hB₂ hne).mono
        Finset.inter_subset_right Finset.inter_subset_right
    calc ∑ B ∈ C.parts, minHitSetCard E B
        ≤ ∑ B ∈ C.parts, #(H ∩ U B) := Finset.sum_le_sum fun B _ ↦ minHitSetCard_le_card <| by
          rw [mem_hitSetFinset]
          refine ⟨Finset.inter_subset_right, fun i hi ↦ ?_⟩
          obtain ⟨z, hzH, hzE⟩ :=
            Finset.not_disjoint_iff.mp ((mem_hitSetFinset.mp hH_mem).2 i (Finset.mem_univ i))
          exact Finset.not_disjoint_iff.mpr ⟨z,
            Finset.mem_inter.mpr ⟨hzH, Finset.mem_biUnion.mpr ⟨i, hi, hzE⟩⟩, hzE⟩
      _ = #(C.parts.biUnion fun B ↦ H ∩ U B) := (Finset.card_biUnion hdisj).symm
      _ ≤ #H := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left)
  exact le_antisymm hle hge

theorem card_overlapComponents_le_tupleCoverNum {m k : ℕ} (χ : Fin k → Fin m → ℤ) (hm : 0 < m) :
    #(overlapComponents χ).parts ≤ tupleCoverNum χ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [tupleCoverNum_eq_sum_overlapComponents χ hm]
  calc #(overlapComponents χ).parts
      = ∑ _B ∈ (overlapComponents χ).parts, 1 := by simp
    _ ≤ ∑ B ∈ (overlapComponents χ).parts, minHitSetCard (fun i ↦ solImg (χ i)) B :=
        Finset.sum_le_sum fun B hB ↦
          minHitSetCard_pos ((overlapComponents χ).nonempty_of_mem_parts hB)
            fun i _ ↦ solImg_nonempty (χ i)

theorem two_le_card_overlapComponents_of_mem_goodTupleFinset {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    {n k : ℕ} {χ : Fin k → Fin m → ℤ} (hχ : χ ∈ goodTupleFinset A Pset b n k) :
    ∀ B ∈ (overlapComponents χ).parts, 2 ≤ #B := fun B hB ↦ by
  obtain ⟨i, hiB⟩ := (overlapComponents χ).nonempty_of_mem_parts hB
  obtain ⟨j, hji, hdj⟩ := (mem_goodTupleFinset.mp hχ).2 i
  have hjB : j ∈ B := by
    rw [← (overlapComponents χ).part_eq_of_mem hB hiB, mem_part_overlapComponents]
    exact Relation.ReflTransGen.single ⟨hji.symm, hdj⟩
  exact Finset.one_lt_card.mpr ⟨i, hiB, j, hjB, hji.symm⟩

theorem card_overlapComponents_le_half_of_mem_goodTupleFinset {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    {n k : ℕ} {χ : Fin k → Fin m → ℤ} (hχ : χ ∈ goodTupleFinset A Pset b n k) :
    #(overlapComponents χ).parts ≤ k / 2 := by
  have hsum : 2 * #(overlapComponents χ).parts ≤ ∑ B ∈ (overlapComponents χ).parts, #B :=
    calc 2 * #(overlapComponents χ).parts
        = ∑ _B ∈ (overlapComponents χ).parts, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ B ∈ (overlapComponents χ).parts, #B :=
          Finset.sum_le_sum (two_le_card_overlapComponents_of_mem_goodTupleFinset hχ)
  have htot : ∑ B ∈ (overlapComponents χ).parts, #B = k := by
    simpa [Finset.card_univ, Fintype.card_fin] using (overlapComponents χ).sum_card_parts
  omega

private lemma exists_edge_leaving_of_reach {V : Type*} (Adj : V → V → Prop) (S : Finset V)
    {u v : V} (hu : u ∈ S) (hv : v ∉ S) (hr : Relation.ReflTransGen Adj u v) :
    ∃ a ∈ S, ∃ b ∉ S, Adj a b := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd hu hv
  | @head a c hac _ ih =>
    by_cases hc : c ∈ S
    · exact ih hc
    · exact ⟨a, hu, c, hc, hac⟩

private lemma build_forest_step {m k : ℕ} (χ : Fin k → Fin m → ℤ) :
    ∀ (d : ℕ) (L : List (Fin k)) (roots : Finset ℕ) (par : ℕ → ℕ),
      #(Finset.univ \ L.toFinset) = d →
      L.Nodup →
      roots ⊆ Finset.range L.length →
      #roots = #((overlapComponents χ).parts.filter fun B ↦ ¬ Disjoint B L.toFinset) →
      (∀ t : ℕ, ∀ ht : t < L.length, t ∉ roots →
        ∃ hp : par t < t, overlapAdj χ L[t] (L[par t]'(hp.trans ht))) →
      ∃ (L' : List (Fin k)) (roots' : Finset ℕ) (par' : ℕ → ℕ),
        L <+: L' ∧ L'.Nodup ∧ L'.toFinset = Finset.univ ∧
        roots' ⊆ Finset.range L'.length ∧ #roots' = #(overlapComponents χ).parts ∧
        (∀ t : ℕ, t < L.length → (t ∈ roots ↔ t ∈ roots') ∧ par' t = par t) ∧
        (∀ t : ℕ, ∀ ht : t < L'.length, t ∉ roots' →
          ∃ hp : par' t < t, overlapAdj χ L'[t] (L'[par' t]'(hp.trans ht))) := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro L roots par hd hnod hroots hcount hpar
    rcases (Finset.univ \ L.toFinset).eq_empty_or_nonempty with hemp | ⟨y, hy⟩
    · have huniv : L.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun z ↦ by
        by_contra hz
        exact Finset.notMem_empty z (hemp ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩)
      have hfilt : (overlapComponents χ).parts.filter (fun B ↦ ¬ Disjoint B L.toFinset) =
          (overlapComponents χ).parts := Finset.filter_true_of_mem fun B hB hdj ↦ by
        obtain ⟨z, hzB⟩ := (overlapComponents χ).nonempty_of_mem_parts hB
        exact Finset.disjoint_left.mp hdj hzB (huniv ▸ Finset.mem_univ z)
      rw [hfilt] at hcount
      exact ⟨L, roots, par, List.prefix_rfl, hnod, huniv, hroots, hcount,
        fun _ _ ↦ ⟨Iff.rfl, rfl⟩, hpar⟩
    · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset] at hy
      by_cases hedge : ∃ a ∈ L, ∃ b ∉ L, overlapAdj χ a b
      · obtain ⟨a, haL, b, hbL, hadj⟩ := hedge
        obtain ⟨pa, hpa_lt, hpa_eq⟩ := List.mem_iff_getElem.mp haL
        let L₁ : List (Fin k) := L ++ [b]
        let par₁ : ℕ → ℕ := fun t ↦ if t = L.length then pa else par t
        have hnod₁ : L₁.Nodup := List.nodup_append.mpr ⟨hnod, List.nodup_singleton b,
          fun u hu v hv ↦ by rw [List.mem_singleton.mp hv]; rintro rfl; exact hbL hu⟩
        have hlen₁ : L₁.length = L.length + 1 := by simp [L₁]
        have htoFin₁ : L₁.toFinset = insert b L.toFinset := by
          ext z; simp [L₁]
        have hsub_lt : #(Finset.univ \ L₁.toFinset) < d := by
          rw [← hd]
          refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz ↦ by
            rw [Finset.mem_sdiff, htoFin₁, Finset.mem_insert, not_or] at hz
            rw [Finset.mem_sdiff]
            exact ⟨hz.1, hz.2.2⟩).mpr ⟨b, Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ _, List.mem_toFinset.not.mpr hbL⟩, by simp [htoFin₁]⟩)
        have hfilt_eq : (overlapComponents χ).parts.filter (fun B ↦ ¬ Disjoint B L₁.toFinset) =
            (overlapComponents χ).parts.filter (fun B ↦ ¬ Disjoint B L.toFinset) := by
          ext B; rw [Finset.mem_filter, Finset.mem_filter, htoFin₁, Finset.disjoint_insert_right]
          refine and_congr_right fun hB ↦ not_congr ⟨fun ⟨_, h⟩ ↦ h, fun hdj ↦ ⟨?_, hdj⟩⟩
          intro hbB
          have haB : a ∈ B := by
            rw [← (overlapComponents χ).part_eq_of_mem hB hbB, mem_part_overlapComponents]
            exact Relation.ReflTransGen.single (overlapAdj_symm hadj)
          exact Finset.disjoint_left.mp hdj haB (List.mem_toFinset.mpr haL)
        have hpar₁ : ∀ t : ℕ, ∀ ht : t < L₁.length, t ∉ roots →
            ∃ hp : par₁ t < t, overlapAdj χ L₁[t] (L₁[par₁ t]'(hp.trans ht)) := fun t ht htnr ↦ by
          by_cases htl : t = L.length
          · subst htl
            have hpe : par₁ L.length = pa := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
            refine ⟨by rw [hpe]; exact hpa_lt, ?_⟩
            simp_rw [hpe]
            have h1 : L₁[L.length] = b := by simp [L₁]
            have h2 : L₁[pa] = a := by rw [List.getElem_append_left hpa_lt, hpa_eq]
            rw [h1, h2]; exact overlapAdj_symm hadj
          · have ht_lt : t < L.length := by rw [hlen₁] at ht; omega
            have hpe : par₁ t = par t := ite_eq_right_iff.mpr fun h ↦ absurd h htl
            obtain ⟨hp_lt, hp_adj⟩ := hpar t ht_lt htnr
            refine ⟨by rw [hpe]; exact hp_lt, ?_⟩
            simp only [hpe, L₁, List.getElem_append_left ht_lt,
              List.getElem_append_left (hp_lt.trans ht_lt)]
            exact hp_adj
        obtain ⟨L', roots', par', hpref', hnod', huniv', hrange', hcard', hagr', hpar'⟩ :=
          ih #(Finset.univ \ L₁.toFinset) hsub_lt L₁ roots par₁ rfl hnod₁
            (hroots.trans (Finset.range_mono (by omega))) (hfilt_eq ▸ hcount) hpar₁
        refine ⟨L', roots', par', (List.prefix_append L [b]).trans hpref', hnod', huniv', hrange',
          hcard', fun t ht ↦ ?_, hpar'⟩
        have hlt1 : t < L₁.length := by rw [hlen₁]; omega
        obtain ⟨hiff, hpeq⟩ := hagr' t hlt1
        exact ⟨hiff, hpeq.trans (ite_eq_right_iff.mpr fun h ↦ absurd h (by omega))⟩
      · push Not at hedge
        let L₁ : List (Fin k) := L ++ [y]
        let roots₁ : Finset ℕ := insert L.length roots
        have hnod₁ : L₁.Nodup := List.nodup_append.mpr ⟨hnod, List.nodup_singleton y,
          fun u hu v hv ↦ by rw [List.mem_singleton.mp hv]; rintro rfl; exact hy hu⟩
        have hlen₁ : L₁.length = L.length + 1 := by simp [L₁]
        have htoFin₁ : L₁.toFinset = insert y L.toFinset := by
          ext z; simp [L₁]
        have hsub_lt : #(Finset.univ \ L₁.toFinset) < d := by
          rw [← hd]
          refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz ↦ by
            rw [Finset.mem_sdiff, htoFin₁, Finset.mem_insert, not_or] at hz
            rw [Finset.mem_sdiff]
            exact ⟨hz.1, hz.2.2⟩).mpr ⟨y, Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ _, List.mem_toFinset.not.mpr hy⟩, by simp [htoFin₁]⟩)
        have hL_not : L.length ∉ roots := fun h ↦ by
          have := Finset.mem_range.mp (hroots h); omega
        have hroots₁ : roots₁ ⊆ Finset.range L₁.length := fun t ht ↦ by
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact Finset.mem_range.mpr (by omega)
          · exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (hroots ht'); omega)
        let B₀ := (overlapComponents χ).part y
        have hB₀ : B₀ ∈ (overlapComponents χ).parts :=
          (overlapComponents χ).part_mem.2 (Finset.mem_univ y)
        have hyB₀ : y ∈ B₀ := (overlapComponents χ).mem_part (Finset.mem_univ y)
        have hB₀_disj : Disjoint B₀ L.toFinset := by
          rw [Finset.disjoint_left]
          intro a haB haL
          have hreach : Relation.ReflTransGen (overlapAdj χ) a y := by
            rw [← mem_part_overlapComponents, (overlapComponents χ).part_eq_of_mem hB₀ haB]
            exact hyB₀
          obtain ⟨a', ha'L, b', hb'L, hadj'⟩ := exists_edge_leaving_of_reach (overlapAdj χ)
            L.toFinset haL (List.mem_toFinset.not.mpr hy) hreach
          exact hedge a' (List.mem_toFinset.mp ha'L) b' (List.mem_toFinset.not.mp hb'L) hadj'
        have hfilt_eq : (overlapComponents χ).parts.filter (fun B ↦ ¬ Disjoint B L₁.toFinset) =
            insert B₀ ((overlapComponents χ).parts.filter fun B ↦ ¬ Disjoint B L.toFinset) := by
          ext B
          rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter, htoFin₁,
            Finset.disjoint_insert_right, not_and_or, not_not]
          refine ⟨fun ⟨hB, hor⟩ ↦ hor.elim
            (fun hyB ↦ Or.inl ((overlapComponents χ).part_eq_of_mem hB hyB).symm)
            (fun hdj ↦ Or.inr ⟨hB, hdj⟩), ?_⟩
          · rintro (rfl | ⟨hB, hdj⟩)
            · exact ⟨hB₀, Or.inl hyB₀⟩
            · exact ⟨hB, Or.inr hdj⟩
        have hB₀_nmem : B₀ ∉ (overlapComponents χ).parts.filter fun B ↦ ¬ Disjoint B L.toFinset :=
          fun h ↦ (Finset.mem_filter.mp h).2 hB₀_disj
        have hcount₁ :
            #roots₁ = #((overlapComponents χ).parts.filter fun B ↦ ¬ Disjoint B L₁.toFinset) := by
          rw [hfilt_eq, Finset.card_insert_of_notMem hB₀_nmem,
            Finset.card_insert_of_notMem hL_not, hcount]
        have hpar₁ : ∀ t : ℕ, ∀ ht : t < L₁.length, t ∉ roots₁ →
            ∃ hp : par t < t, overlapAdj χ L₁[t] (L₁[par t]'(hp.trans ht)) := fun t ht htnr ↦ by
          have htl : t ≠ L.length := fun h ↦ htnr (h ▸ Finset.mem_insert_self _ _)
          have ht_lt : t < L.length := by rw [hlen₁] at ht; omega
          have htnr' : t ∉ roots := fun h ↦ htnr (Finset.mem_insert_of_mem h)
          obtain ⟨hp_lt, hp_adj⟩ := hpar t ht_lt htnr'
          refine ⟨hp_lt, ?_⟩
          rw [List.getElem_append_left ht_lt, List.getElem_append_left (hp_lt.trans ht_lt)]
          exact hp_adj
        obtain ⟨L', roots', par', hpref', hnod', huniv', hrange', hcard', hagr', hpar'⟩ :=
          ih #(Finset.univ \ L₁.toFinset) hsub_lt L₁ roots₁ par rfl hnod₁ hroots₁ hcount₁ hpar₁
        refine ⟨L', roots', par', (List.prefix_append L [y]).trans hpref', hnod', huniv', hrange',
          hcard', fun t ht ↦ ?_, hpar'⟩
        have hlt1 : t < L₁.length := by rw [hlen₁]; omega
        obtain ⟨hiff, hpeq⟩ := hagr' t hlt1
        exact ⟨⟨fun h ↦ hiff.mp (Finset.mem_insert_of_mem h), fun h ↦
          (Finset.mem_insert.mp (hiff.mpr h)).resolve_left (by omega)⟩, hpeq⟩

private lemma exists_comp_order_plan {m k : ℕ} (χ : Fin k → Fin m → ℤ)
    (start : Option (Fin k × Fin k))
    (hstart : ∀ p, start = some p → overlapAdj χ p.1 p.2) :
    ∃ (σ : Equiv.Perm (Fin k)) (roots : Finset (Fin k)) (par : Fin k → Fin k),
      #roots = #(overlapComponents χ).parts ∧
      (∀ t : Fin k, t ∉ roots → (par t).1 < t.1 ∧ overlapAdj χ (σ t) (σ (par t))) ∧
      (∀ p, start = some p → ∃ hk : 1 < k,
        ⟨0, by omega⟩ ∈ roots ∧ ⟨1, hk⟩ ∉ roots ∧
        par ⟨1, hk⟩ = ⟨0, by omega⟩ ∧
        σ ⟨0, by omega⟩ = p.1 ∧ σ ⟨1, hk⟩ = p.2) := by
  classical
  have hforest : ∃ (L : List (Fin k)) (rootsN : Finset ℕ) (parN : ℕ → ℕ),
      L.Nodup ∧ L.toFinset = Finset.univ ∧ rootsN ⊆ Finset.range L.length ∧
      #rootsN = #(overlapComponents χ).parts ∧
      (∀ t : ℕ, ∀ ht : t < L.length, t ∉ rootsN →
        ∃ hp : parN t < t, overlapAdj χ L[t] (L[parN t]'(hp.trans ht))) ∧
      (∀ p, start = some p → ∃ hlen : 2 ≤ L.length,
        0 ∈ rootsN ∧ 1 ∉ rootsN ∧ parN 1 = 0 ∧
        L[0]'(by omega) = p.1 ∧ L[1]'(by omega) = p.2) := by
    rcases start with _ | ⟨i₀, j₀⟩
    · have hfilt : (overlapComponents χ).parts.filter
          (fun B ↦ ¬ Disjoint B ([] : List (Fin k)).toFinset) = ∅ := by simp
      obtain ⟨L, rootsN, parN, _, hnod, huniv, hrange, hcard, _, hpar⟩ :=
        build_forest_step χ k [] ∅ (fun _ ↦ 0) (by simp) List.nodup_nil (by simp)
          (by rw [hfilt]; simp) (fun t ht ↦ by simp at ht)
      exact ⟨L, rootsN, parN, hnod, huniv, hrange, hcard, hpar, fun p h ↦ by cases h⟩
    · have hadj := hstart (i₀, j₀) rfl
      let L₀ : List (Fin k) := [i₀, j₀]
      have hnod₀ : L₀.Nodup := by simp [L₀, hadj.1]
      let B₀ := (overlapComponents χ).part i₀
      have hB₀ : B₀ ∈ (overlapComponents χ).parts :=
        (overlapComponents χ).part_mem.2 (Finset.mem_univ i₀)
      have hi₀B : i₀ ∈ B₀ := (overlapComponents χ).mem_part (Finset.mem_univ i₀)
      have hj₀B : j₀ ∈ B₀ := by
        dsimp only [B₀]; rw [mem_part_overlapComponents]; exact Relation.ReflTransGen.single hadj
      have hfilt₀ : (overlapComponents χ).parts.filter (fun B ↦ ¬ Disjoint B L₀.toFinset) =
          {B₀} := by
        ext B
        rw [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨hB, hnd⟩ ↦ ?_, by rintro rfl; exact ⟨hB₀, Finset.not_disjoint_iff.mpr
          ⟨i₀, hi₀B, List.mem_toFinset.mpr (by simp [L₀])⟩⟩⟩
        obtain ⟨z, hzB, hzL⟩ := Finset.not_disjoint_iff.mp hnd
        rw [List.mem_toFinset] at hzL
        rcases (by simpa [L₀] using hzL : z = i₀ ∨ z = j₀) with rfl | rfl
        · exact ((overlapComponents χ).part_eq_of_mem hB hzB).symm
        · exact (((overlapComponents χ).part_eq_of_mem hB hzB).symm.trans
            ((overlapComponents χ).part_eq_of_mem hB₀ hj₀B))
      have hpar₀ : ∀ t : ℕ, ∀ ht : t < L₀.length, t ∉ ({0} : Finset ℕ) →
          ∃ hp : 0 < t, overlapAdj χ L₀[t] (L₀[0]'(hp.trans ht)) := fun t ht htnr ↦ by
        have ht1 : t = 1 := by
          have : t < 2 := ht
          have ht0 : t ≠ 0 := fun h ↦ htnr (Finset.mem_singleton.mpr h)
          omega
        subst ht1; exact ⟨Nat.zero_lt_one, overlapAdj_symm hadj⟩
      obtain ⟨L', roots', par', hpref', hnod', huniv', hrange', hcard', hagr', hpar'⟩ :=
        build_forest_step χ #(Finset.univ \ L₀.toFinset) L₀ {0} (fun _ ↦ 0) rfl hnod₀
          (by simp [L₀]) (by rw [hfilt₀, Finset.card_singleton, Finset.card_singleton]) hpar₀
      refine ⟨L', roots', par', hnod', huniv', hrange', hcard', hpar', fun p hp ↦ ?_⟩
      obtain rfl : p = (i₀, j₀) := Option.some.inj hp.symm
      exact ⟨hpref'.length_le, (hagr' 0 (by simp [L₀])).1.mp (Finset.mem_singleton_self 0),
        fun h ↦ (by simp : 1 ∉ ({0} : Finset ℕ)) ((hagr' 1 (by simp [L₀])).1.mpr h),
        (hagr' 1 (by simp [L₀])).2, (hpref'.getElem (by simp [L₀])).symm,
        (hpref'.getElem (by simp [L₀])).symm⟩
  obtain ⟨L, rootsN, parN, hnod, huniv, hrange, hcardN, hparN, hstartN⟩ := hforest
  have hlen : L.length = k := by
    rw [← List.toFinset_card_of_nodup hnod, huniv, Finset.card_univ, Fintype.card_fin]
  have hL_inj : Function.Injective (fun i : Fin k ↦ L[i.1]) := fun i₁ i₂ h ↦
    Fin.ext ((hnod.getElem_inj_iff).mp h)
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective (fun i : Fin k ↦ L[i.1])
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hL_inj, rfl⟩)
  let roots : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ i.1 ∈ rootsN
  let par : Fin k → Fin k := fun i ↦ if hi : parN i.1 < k then ⟨parN i.1, hi⟩ else i
  have hroots_card : #roots = #rootsN :=
    Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun t ht ↦
        ⟨⟨t, hlen ▸ Finset.mem_range.mp (hrange ht)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩,
          rfl⟩
  refine ⟨σ, roots, par, hroots_card.trans hcardN, fun t ht ↦ ?_, fun p hp ↦ ?_⟩
  · have htnr : t.1 ∉ rootsN := fun h ↦ ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    obtain ⟨hp_lt, hp_adj⟩ := hparN t.1 (hlen.symm ▸ t.2) htnr
    have hpk : parN t.1 < k := hp_lt.trans t.2
    rw [show par t = ⟨parN t.1, hpk⟩ from dite_eq_left hpk]
    exact ⟨hp_lt, hp_adj⟩
  · obtain ⟨hlen2, h0in, h1notin, hpar1, hL0, hL1⟩ := hstartN p hp
    have hk1 : 1 < k := by rw [← hlen]; omega
    have hpar_eq : par ⟨1, hk1⟩ = ⟨0, by omega⟩ := by
      have hpk : parN 1 < k := by rw [hpar1]; omega
      dsimp only [par]; rw [dite_eq_left hpk]; exact Fin.ext hpar1
    refine ⟨hk1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0in⟩,
      fun h ↦ h1notin (Finset.mem_filter.mp h).2, hpar_eq, hL0, hL1⟩

end OverlapComponents

/-! ### 3. Component-tree prefix bounds and Case 2 cardinalities -/

section ComponentTreeBounds

private lemma card_typeSolFinset_le_of_posPartSet {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} (hP : Pset ⊆ posPartSet A)
    (b : Fin r → ℤ) (n : ℕ) :
    #(typeSolFinset A Pset b n) ≤ #Pset * n ^ (m - intRank A) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.zero_sub, pow_zero, mul_one]
    rcases Pset.eq_empty_or_nonempty with rfl | ⟨P, hPin⟩
    · simp [typeSolFinset_def]
    · have hle := (Finset.card_le_univ (typeSolFinset A Pset b n)).trans_eq
        (by simp : #(Finset.univ : Finset (Fin 0 → ℤ)) = 1)
      have hpos : 1 ≤ #Pset := Finset.card_pos.mpr ⟨P, hPin⟩
      omega
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hemp : typeSolFinset A Pset b 0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx; have := (mem_typeSolFinset.mp hx).2.2 ⟨0, hm⟩; omega
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · rw [card_typeSolFinset_eq_sum]
      calc ∑ P ∈ Pset, #(typeSolFinset A {P} b n)
          = ∑ P ∈ Pset, #(properSolFinset (contractedMatrix A P) b n) :=
            Finset.sum_congr rfl fun P _ ↦ card_typeSolFinset_singleton_eq A P b n
        _ ≤ ∑ _P ∈ Pset, n ^ (m - intRank A) := Finset.sum_le_sum fun P hPin ↦ by
            have hle := card_properSolFinset_le (contractedMatrix A P) b n
            have hrk : intRank (contractedMatrix A P) = intRank A :=
              mem_validPartSet.mp (mem_posPartSet.mp (hP hPin)).1
            have hPm : #P.parts ≤ m :=
              (card_partReps P).symm.trans_le ((Finset.card_le_univ _).trans_eq (Finset.card_fin m))
            rw [Fintype.card_fin, hrk] at hle
            exact hle.trans (Nat.pow_le_pow_right hn (by omega))
        _ = #Pset * n ^ (m - intRank A) := by rw [Finset.sum_const, smul_eq_mul]

private noncomputable def PrefixFinset {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ)
    (k : ℕ) (roots : Finset (Fin k)) (par : Fin k → Fin k) (hasTwo : Bool) (n : ℕ)
    (t : ℕ) (ht : t ≤ k) : Finset (Fin t → Fin m → ℤ) :=
  @Finset.filter (Fin t → Fin m → ℤ)
    (fun υ ↦
      (∀ i : Fin t, Fin.castLE ht i ∉ roots →
        ∃ p : Fin t, p.1 = (par (Fin.castLE ht i)).1 ∧ p.1 < i.1 ∧
          ¬ Disjoint (solImg (υ i)) (solImg (υ p))) ∧
      (hasTwo = true → ∀ h1 : 1 < t,
        2 ≤ #(solImg (υ ⟨1, h1⟩) ∩ solImg (υ ⟨0, Nat.zero_lt_of_lt h1⟩))))
    (Classical.decPred _) (Fintype.piFinset fun _ : Fin t ↦ typeSolFinset A Pset b n)

private lemma mem_PrefixFinset {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    {k : ℕ} {roots : Finset (Fin k)} {par : Fin k → Fin k} {hasTwo : Bool} {n t : ℕ}
    {ht : t ≤ k} {υ : Fin t → Fin m → ℤ} :
    υ ∈ PrefixFinset A Pset b k roots par hasTwo n t ht ↔
      (∀ i : Fin t, υ i ∈ typeSolFinset A Pset b n) ∧
      (∀ i : Fin t, Fin.castLE ht i ∉ roots →
        ∃ p : Fin t, p.1 = (par (Fin.castLE ht i)).1 ∧ p.1 < i.1 ∧
          ¬ Disjoint (solImg (υ i)) (solImg (υ p))) ∧
      (hasTwo = true → ∀ h1 : 1 < t,
        2 ≤ #(solImg (υ ⟨1, h1⟩) ∩ solImg (υ ⟨0, Nat.zero_lt_of_lt h1⟩))) := by
  classical
  rw [PrefixFinset, @Finset.mem_filter _ _ (Classical.decPred _), Fintype.mem_piFinset]

private noncomputable def prefixStepExp (m rk k : ℕ) (roots : Finset (Fin k))
    (hasTwo : Bool) (i : Fin k) : ℕ :=
  if i ∈ roots then m - rk
  else if hasTwo = true ∧ i.1 = 1 then m - rk - 2
  else m - rk - 1

private lemma prefix_step_bound {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} (hP : Pset ⊆ posPartSet A)
    (b : Fin r → ℤ) (k : ℕ) (roots : Finset (Fin k)) (par : Fin k → Fin k)
    (hasTwo : Bool) (hAb_if : hasTwo = true → IsAbundant A) :
    ∃ C_step : ℝ, 1 ≤ C_step ∧ ∀ n : ℕ, ∀ t : ℕ, ∀ ht : t ≤ k,
      (#(PrefixFinset A Pset b k roots par hasTwo n t ht) : ℝ) ≤
        C_step ^ t * (n : ℝ) ^ (∑ i : Fin t, prefixStepExp m (intRank A) k roots hasTwo
          (Fin.castLE ht i)) := by
  classical
  obtain ⟨C₁, hC₁0, hbound₁⟩ := exists_card_filter_typeSolFinset_inter_nonempty_le hP b m
  have hex₂ : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ (hasTwo = true → ∀ n : ℕ, ∀ Z : Finset ℤ, #Z ≤ m →
      (#(Finset.filter (fun x ↦ 2 ≤ #(Finset.univ.image x ∩ Z)) (typeSolFinset A Pset b n)) : ℝ) ≤
        C₂ * (n : ℝ) ^ (m - intRank A - 2)) := by
    by_cases h2 : hasTwo = true
    · obtain ⟨C₂, hC₂0, hb₂⟩ := exists_card_filter_typeSolFinset_inter_two_le (hAb_if h2) hP b m
      exact ⟨C₂, hC₂0, fun _ ↦ hb₂⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h h2⟩
  obtain ⟨C₂, _, hbound₂⟩ := hex₂
  let C_step : ℝ := max 1 (max (#Pset : ℝ) (max C₁ C₂))
  have hC1 : 1 ≤ C_step := le_max_left _ _
  have hCP : (#Pset : ℝ) ≤ C_step := (le_max_left _ _).trans (le_max_right _ _)
  have hCC₁ : C₁ ≤ C_step :=
    ((le_max_left C₁ C₂).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCC₂ : C₂ ≤ C_step :=
    ((le_max_right C₁ C₂).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨C_step, hC1, fun n t ht ↦ ?_⟩
  induction t with
  | zero =>
    have hcard : #(PrefixFinset A Pset b k roots par hasTwo n 0 ht) ≤ 1 := by
      simpa using Finset.card_le_univ (PrefixFinset A Pset b k roots par hasTwo n 0 ht)
    simpa using
      (by exact_mod_cast hcard : (#(PrefixFinset A Pset b k roots par hasTwo n 0 ht) : ℝ) ≤ 1)
  | @succ t ih =>
    have ht0 : t ≤ k := Nat.le_of_succ_le ht
    let S₁ := PrefixFinset A Pset b k roots par hasTwo n (t + 1) ht
    let S₀ := PrefixFinset A Pset b k roots par hasTwo n t ht0
    let iLast : Fin k := Fin.castLE ht (Fin.last t)
    have hiLast_val : iLast.1 = t := Fin.val_last t
    have hinit_mem : ∀ υ ∈ S₁, Fin.init υ ∈ S₀ := fun υ hυ ↦ by
      rw [mem_PrefixFinset] at hυ ⊢
      refine ⟨fun i ↦ hυ.1 i.castSucc, fun i hi ↦ ?_, fun h2 h1 ↦ hυ.2.2 h2 (Nat.lt_succ_of_lt h1)⟩
      obtain ⟨p, hp_eq, hp_lt, hndj⟩ :=
        hυ.2.1 i.castSucc (by simpa only [Fin.castLE_castSucc] using hi)
      refine ⟨⟨p.1, hp_lt.trans i.2⟩, by simpa only [Fin.castLE_castSucc] using hp_eq, hp_lt, ?_⟩
      have hp_cs : (⟨p.1, hp_lt.trans i.2⟩ : Fin t).castSucc = p := Fin.ext rfl
      simpa only [Fin.init, hp_cs] using hndj
    let fiber (υ₀ : Fin t → Fin m → ℤ) : Finset (Fin m → ℤ) :=
      @Finset.filter (Fin m → ℤ) (fun x ↦ Fin.snoc υ₀ x ∈ S₁)
        (Classical.decPred _) (typeSolFinset A Pset b n)
    have mem_fiber {υ₀ : Fin t → Fin m → ℤ} {x : Fin m → ℤ} :
        x ∈ fiber υ₀ ↔ x ∈ typeSolFinset A Pset b n ∧ Fin.snoc υ₀ x ∈ S₁ := by
      dsimp only [fiber]; exact @Finset.mem_filter _ _ (Classical.decPred _) _ _
    have hcard_eq : #S₁ = ∑ υ₀ ∈ S₀, #(fiber υ₀) := by
      have hmaps : Set.MapsTo Fin.init S₁ S₀ := fun υ hυ ↦ hinit_mem υ hυ
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun υ₀ _ ↦ ?_
      refine Finset.card_bij (fun υ _ ↦ υ (Fin.last t))
        (fun υ hυ ↦ by
          rw [Finset.mem_filter] at hυ
          refine mem_fiber.mpr ⟨(mem_PrefixFinset.mp hυ.1).1 (Fin.last t), ?_⟩
          have hsn : Fin.snoc υ₀ (υ (Fin.last t)) = υ := by
            rw [← hυ.2]; exact Fin.snoc_init_self υ
          rw [hsn]; exact hυ.1)
        (fun υ₁ h₁ υ₂ h₂ h ↦ by
          rw [Finset.mem_filter] at h₁ h₂
          calc υ₁ = Fin.snoc (Fin.init υ₁) (υ₁ (Fin.last t)) := (Fin.snoc_init_self υ₁).symm
            _ = Fin.snoc υ₀ (υ₁ (Fin.last t)) := by rw [h₁.2]
            _ = Fin.snoc υ₀ (υ₂ (Fin.last t)) := by rw [h]
            _ = Fin.snoc (Fin.init υ₂) (υ₂ (Fin.last t)) := by rw [h₂.2]
            _ = υ₂ := Fin.snoc_init_self υ₂)
        (fun x hx ↦ by
          rw [mem_fiber] at hx
          exact ⟨Fin.snoc υ₀ x, Finset.mem_filter.mpr ⟨hx.2, by simp⟩,
            Fin.snoc_last (α := fun _ ↦ Fin m → ℤ) x υ₀⟩)
    have hfib_le (υ₀ : Fin t → Fin m → ℤ) :
        (#(fiber υ₀) : ℝ) ≤
          C_step * (n : ℝ) ^ (prefixStepExp m (intRank A) k roots hasTwo iLast) := by
      by_cases hroot : iLast ∈ roots
      · have hexp_eq : prefixStepExp m (intRank A) k roots hasTwo iLast = m - intRank A :=
          ite_eq_left_iff.mpr fun h ↦ absurd hroot h
        rw [hexp_eq]
        have hle : (#(fiber υ₀) : ℝ) ≤ ((#Pset * n ^ (m - intRank A) : ℕ) : ℝ) :=
          Nat.cast_le.mpr ((Finset.card_le_card fun x hx ↦ (mem_fiber.mp hx).1).trans
            (card_typeSolFinset_le_of_posPartSet hP b n))
        push_cast at hle
        exact hle.trans (mul_le_mul_of_nonneg_right hCP (pow_nonneg (Nat.cast_nonneg n) _))
      · by_cases htwo : hasTwo = true ∧ iLast.1 = 1
        · have hexp_eq : prefixStepExp m (intRank A) k roots hasTwo iLast = m - intRank A - 2 := by
            dsimp only [prefixStepExp]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hroot),
              ite_eq_left_iff.mpr (fun h ↦ absurd htwo h)]
          rw [hexp_eq]
          have ht1 : t = 1 := hiLast_val ▸ htwo.2
          have h1_lt : 1 < t + 1 := by omega
          have h0_lt : 0 < t := by omega
          have hZ_card : #(solImg (υ₀ ⟨0, h0_lt⟩)) ≤ m := by
            simpa [Fintype.card_fin] using card_solImg_le (υ₀ ⟨0, h0_lt⟩)
          have hsub : fiber υ₀ ⊆
              Finset.filter (fun x ↦ 2 ≤ #(Finset.univ.image x ∩ solImg (υ₀ ⟨0, h0_lt⟩)))
                (typeSolFinset A Pset b n) := fun x hx ↦ by
            rw [mem_fiber] at hx
            have h2 := (mem_PrefixFinset.mp hx.2).2.2 htwo.1 h1_lt
            have hx_last : Fin.snoc (α := fun _ ↦ Fin m → ℤ) υ₀ x ⟨1, h1_lt⟩ = x := by
              rw [show (⟨1, h1_lt⟩ : Fin (t + 1)) = Fin.last t from Fin.ext (by simp [ht1]),
                Fin.snoc_last]
            have h0_last : Fin.snoc (α := fun _ ↦ Fin m → ℤ) υ₀ x
                ⟨0, Nat.zero_lt_of_lt h1_lt⟩ = υ₀ ⟨0, h0_lt⟩ := by
              rw [show (⟨0, Nat.zero_lt_of_lt h1_lt⟩ : Fin (t + 1)) =
                (⟨0, h0_lt⟩ : Fin t).castSucc from Fin.ext rfl, Fin.snoc_castSucc]
            rw [hx_last, h0_last] at h2
            refine Finset.mem_filter.mpr ⟨hx.1, ?_⟩
            simpa [solImg_def] using h2
          exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
            ((hbound₂ htwo.1 n _ hZ_card).trans
              (mul_le_mul_of_nonneg_right hCC₂ (pow_nonneg (Nat.cast_nonneg n) _)))
        · have hexp_eq : prefixStepExp m (intRank A) k roots hasTwo iLast = m - intRank A - 1 := by
            dsimp only [prefixStepExp]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hroot),
              ite_eq_right_iff.mpr (fun h ↦ absurd h htwo)]
          rw [hexp_eq]
          by_cases hpar_lt : (par iLast).1 < t
          · let p' : Fin t := ⟨(par iLast).1, hpar_lt⟩
            have hZ_card : #(solImg (υ₀ p')) ≤ m := by
              simpa [Fintype.card_fin] using card_solImg_le (υ₀ p')
            have hsub : fiber υ₀ ⊆
                Finset.filter (fun x ↦ ∃ j : Fin m, x j ∈ solImg (υ₀ p'))
                  (typeSolFinset A Pset b n) := fun x hx ↦ by
              rw [mem_fiber] at hx
              obtain ⟨p, hp_eq, _, hndj⟩ := (mem_PrefixFinset.mp hx.2).2.1 (Fin.last t) hroot
              rw [Fin.snoc_last, show p = p'.castSucc from Fin.ext hp_eq, Fin.snoc_castSucc] at hndj
              obtain ⟨z, hzx, hzp⟩ := Finset.not_disjoint_iff.mp hndj
              obtain ⟨j, rfl⟩ := mem_solImg.mp hzx
              exact Finset.mem_filter.mpr ⟨hx.1, j, hzp⟩
            exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
              ((hbound₁ n _ hZ_card).trans
                (mul_le_mul_of_nonneg_right hCC₁ (pow_nonneg (Nat.cast_nonneg n) _)))
          · have hemp : fiber υ₀ = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro x hx; rw [mem_fiber] at hx
              obtain ⟨_, hp_eq, hp_lt, _⟩ := (mem_PrefixFinset.mp hx.2).2.1 (Fin.last t) hroot
              have hlt : (par iLast).1 < t := by
                rw [← hp_eq]; simpa only [Fin.val_last] using hp_lt
              exact hpar_lt hlt
            rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
    have hsum_cast : (#S₁ : ℝ) = ∑ υ₀ ∈ S₀, (#(fiber υ₀) : ℝ) := by exact_mod_cast hcard_eq
    have hsum_exp :
        (∑ i : Fin (t + 1), prefixStepExp m (intRank A) k roots hasTwo (Fin.castLE ht i)) =
          (∑ i : Fin t, prefixStepExp m (intRank A) k roots hasTwo (Fin.castLE ht0 i)) +
            prefixStepExp m (intRank A) k roots hasTwo iLast := by
      rw [Fin.sum_univ_castSucc]; rfl
    calc (#S₁ : ℝ) = ∑ υ₀ ∈ S₀, (#(fiber υ₀) : ℝ) := hsum_cast
      _ ≤ ∑ _υ₀ ∈ S₀, (C_step * (n : ℝ) ^ (prefixStepExp m (intRank A) k roots hasTwo iLast)) :=
          Finset.sum_le_sum fun υ₀ _ ↦ hfib_le υ₀
      _ = (#S₀ : ℝ) * (C_step * (n : ℝ) ^ (prefixStepExp m (intRank A) k roots hasTwo iLast)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ (C_step ^ t * (n : ℝ) ^
            (∑ i : Fin t, prefixStepExp m (intRank A) k roots hasTwo (Fin.castLE ht0 i))) *
            (C_step * (n : ℝ) ^ (prefixStepExp m (intRank A) k roots hasTwo iLast)) :=
          mul_le_mul_of_nonneg_right (ih ht0) (by positivity)
      _ = C_step ^ (t + 1) * (n : ℝ) ^ (∑ i : Fin (t + 1),
            prefixStepExp m (intRank A) k roots hasTwo (Fin.castLE ht i)) := by
          rw [hsum_exp, pow_add, pow_succ]; ring

private lemma sum_prefixStepExp_false {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {P : Finpartition (Finset.univ : Finset (Fin m))} (hP : P ∈ posPartSet A) (hm : 0 < m)
    (k : ℕ) (roots : Finset (Fin k)) :
    (∑ i : Fin k, prefixStepExp m (intRank A) k roots false i) =
      k * (m - intRank A - 1) + #roots := by
  have hrk1 : intRank A + 1 ≤ m := intRank_add_one_le_of_posPartSet hP hm
  have hterm (i : Fin k) :
      prefixStepExp m (intRank A) k roots false i =
        (m - intRank A - 1) + (if i ∈ roots then 1 else 0) := by
    simp only [prefixStepExp, Bool.false_eq_true, false_and, ↓reduceIte]
    split_ifs <;> omega
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Finset.sum_boole, Nat.cast_id]
  congr 1; simp

private lemma sum_prefixStepExp_true {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    (hAb : IsAbundant A) (k : ℕ) (hk : 1 < k) (roots : Finset (Fin k))
    (h0 : ⟨0, by omega⟩ ∈ roots) (h1 : ⟨1, hk⟩ ∉ roots) :
    (∑ i : Fin k, prefixStepExp m (intRank A) k roots true i) =
      k * (m - intRank A - 1) + (#roots - 1) := by
  have hrk2 : intRank A + 2 ≤ m := intRank_add_two_le_of_isAbundant hAb
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, hk⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h1_erase : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
  let rest := (Finset.univ.erase i0).erase i1
  have hsplit : ∑ i : Fin k, prefixStepExp m (intRank A) k roots true i =
      prefixStepExp m (intRank A) k roots true i0 +
        prefixStepExp m (intRank A) k roots true i1 +
        ∑ i ∈ rest, prefixStepExp m (intRank A) k roots true i := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase (Finset.univ.erase i0) _ h1_erase]; ring
  have he0 : prefixStepExp m (intRank A) k roots true i0 = m - intRank A :=
    ite_eq_left_iff.mpr fun h ↦ absurd h0 h
  have he1 : prefixStepExp m (intRank A) k roots true i1 = m - intRank A - 2 := by
    dsimp only [prefixStepExp]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h)]
  have hrest_term (i : Fin k) (hi : i ∈ rest) :
      prefixStepExp m (intRank A) k roots true i =
        (m - intRank A - 1) + (if i ∈ roots then 1 else 0) := by
    have hval1 : i.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    dsimp only [prefixStepExp]
    by_cases hir : i ∈ roots
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hir h), ite_eq_left_iff.mpr (fun h ↦ absurd hir h)]
      omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hir),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hval1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hir), add_zero]
  have hrest_sum : ∑ i ∈ rest, prefixStepExp m (intRank A) k roots true i =
      (k - 2) * (m - intRank A - 1) + (#roots - 1) := by
    calc ∑ i ∈ rest, prefixStepExp m (intRank A) k roots true i
        = ∑ i ∈ rest, ((m - intRank A - 1) + (if i ∈ roots then 1 else 0)) :=
          Finset.sum_congr rfl hrest_term
      _ = #rest * (m - intRank A - 1) + #(rest.filter (· ∈ roots)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_boole, Nat.cast_id]
      _ = (k - 2) * (m - intRank A - 1) + (#roots - 1) := by
          have hcard_rest : #rest = k - 2 := by
            rw [Finset.card_erase_of_mem h1_erase,
              Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
            omega
          have hfilt_eq : rest.filter (· ∈ roots) = roots.erase i0 := by
            ext i; simp only [rest, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun ⟨⟨_, hi0⟩, hir⟩ ↦ ⟨hi0, hir⟩,
              fun ⟨hi0, hir⟩ ↦ ⟨⟨by rintro rfl; exact h1 hir, hi0⟩, hir⟩⟩
          rw [hcard_rest, hfilt_eq, Finset.card_erase_of_mem h0]
  rw [hsplit, he0, he1, hrest_sum]
  have hmul : k * (m - intRank A - 1) =
      2 * (m - intRank A - 1) + (k - 2) * (m - intRank A - 1) := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
  omega

/-- Upper bound `O(n ^ (k * (m - intRank A - 1) + cMax))` on tuples in `goodTupleFinset` with
`1 ≤ k` and at most `cMax` connected components in the overlap graph. -/
theorem exists_card_filter_goodTupleFinset_components_le {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))}
    (hP : Pset ⊆ posPartSet A) (b : Fin r → ℤ) {k : ℕ} (hk : 1 ≤ k) (cMax : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (#(@Finset.filter (Fin k → Fin m → ℤ)
          (fun χ ↦ #(overlapComponents χ).parts ≤ cMax)
          (Classical.decPred _) (goodTupleFinset A Pset b n k)) : ℝ) ≤
        C * (n : ℝ) ^ (k * (m - intRank A - 1) + cMax) := by
  classical
  let T (n : ℕ) := @Finset.filter (Fin k → Fin m → ℤ)
    (fun χ ↦ #(overlapComponents χ).parts ≤ cMax) (Classical.decPred _)
    (goodTupleFinset A Pset b n k)
  have mem_T {n : ℕ} {χ : Fin k → Fin m → ℤ} :
      χ ∈ T n ↔ χ ∈ goodTupleFinset A Pset b n k ∧ #(overlapComponents χ).parts ≤ cMax := by
    dsimp only [T]; exact @Finset.mem_filter _ _ (Classical.decPred _) _ _
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, le_rfl, fun n ↦ ?_⟩
    have hemp : T n = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro χ hχ
      obtain ⟨j, _, hnd⟩ := (mem_goodTupleFinset.mp (mem_T.mp hχ).1).2 ⟨0, hk⟩
      have h0 : solImg (χ ⟨0, hk⟩) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz; obtain ⟨a, _⟩ := mem_solImg.mp hz; exact Fin.elim0 a
      rw [h0] at hnd; exact hnd (Finset.disjoint_empty_left _)
    change (#(T n) : ℝ) ≤ 0 * (n : ℝ) ^ (k * (0 - intRank A - 1) + cMax)
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]
  · rcases Pset.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
    · refine ⟨0, le_rfl, fun n ↦ ?_⟩
      have hemp : T n = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro χ hχ
        have hmem := (mem_goodTupleFinset.mp (mem_T.mp hχ).1).1 ⟨0, hk⟩
        simp [mem_typeSolFinset] at hmem
      change (#(T n) : ℝ) ≤ 0 * (n : ℝ) ^ (k * (m - intRank A - 1) + cMax)
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]
    · let Plans : Finset (Equiv.Perm (Fin k) × Finset (Fin k) × (Fin k → Fin k)) :=
        Finset.univ.filter fun pl ↦ pl.2.1.card ≤ cMax
      have hplan_le (pl : Equiv.Perm (Fin k) × Finset (Fin k) × (Fin k → Fin k))
          (hpl : pl ∈ Plans) :
          ∃ C_pl : ℝ, 0 ≤ C_pl ∧ ∀ n : ℕ,
            (#(PrefixFinset A Pset b k pl.2.1 pl.2.2 false n k le_rfl) : ℝ) ≤
              C_pl * (n : ℝ) ^ (k * (m - intRank A - 1) + cMax) := by
        obtain ⟨C_step, hC1, hstep⟩ := prefix_step_bound hP b k pl.2.1 pl.2.2 false
          (fun h ↦ absurd h Bool.false_ne_true)
        refine ⟨C_step ^ k, pow_nonneg (zero_le_one.trans hC1) k, fun n ↦ ?_⟩
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · have hemp : PrefixFinset A Pset b k pl.2.1 pl.2.2 false 0 k le_rfl = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro υ hυ
            have h0' := (mem_typeSolFinset.mp ((mem_PrefixFinset.mp hυ).1 ⟨0, hk⟩)).2.2 ⟨0, hm⟩
            omega
          rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
        · have hle := hstep n k le_rfl
          simp only [Fin.castLE_refl, sum_prefixStepExp_false (hP hP₀) hm k pl.2.1] at hle
          have hpow_le : (n : ℝ) ^ (k * (m - intRank A - 1) + #pl.2.1) ≤
              (n : ℝ) ^ (k * (m - intRank A - 1) + cMax) :=
            pow_le_pow_right₀ (by exact_mod_cast hn)
              (by have := (Finset.mem_filter.mp hpl).2; omega)
          exact hle.trans (mul_le_mul_of_nonneg_left hpow_le (pow_nonneg (zero_le_one.trans hC1) k))
      choose C_pl hC_pl0 hC_pl using hplan_le
      refine ⟨∑ pl : ↥Plans, C_pl pl.1 pl.2, Finset.sum_nonneg fun pl _ ↦ hC_pl0 pl.1 pl.2,
        fun n ↦ ?_⟩
      let imgOf (pl : ↥Plans) : Finset (Fin k → Fin m → ℤ) :=
        (PrefixFinset A Pset b k pl.1.2.1 pl.1.2.2 false n k le_rfl).image
          fun υ i ↦ υ (pl.1.1.symm i)
      have hsub : T n ⊆ Finset.univ.biUnion imgOf := fun χ hχ ↦ by
        rw [mem_T] at hχ
        obtain ⟨σ, roots, par, hroots_c, hpar, _⟩ :=
          exists_comp_order_plan χ none (fun _ h ↦ by cases h)
        have hpl : (σ, roots, par) ∈ Plans :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroots_c ▸ hχ.2⟩
        refine Finset.mem_biUnion.mpr ⟨⟨(σ, roots, par), hpl⟩, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨fun i ↦ χ (σ i), ?_, by ext i c; simp⟩⟩
        rw [mem_PrefixFinset]
        refine ⟨fun i ↦ (mem_goodTupleFinset.mp hχ.1).1 (σ i), fun i hi ↦ ?_,
          fun h ↦ absurd h Bool.false_ne_true⟩
        obtain ⟨hp_lt, hp_adj⟩ := hpar i (by simpa only [Fin.castLE_refl] using hi)
        exact ⟨par i, rfl, hp_lt, hp_adj.2⟩
      have hcard_le : (#(T n) : ℝ) ≤ ∑ pl : ↥Plans, (#(imgOf pl) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      refine hcard_le.trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun pl _ ↦ (Nat.cast_le.mpr Finset.card_image_le).trans
        (hC_pl pl.1 pl.2 n)

/-- Upper bound `O(n ^ (k * (m - intRank A - 1) + s))` on `#(milkyWayFinset A Pset b n k s)`. -/
theorem exists_card_milkyWayFinset_le {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))}
    (hP : Pset ⊆ posPartSet A) (b : Fin r → ℤ) (k s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (#(milkyWayFinset A Pset b n k s) : ℝ) ≤ C * (n : ℝ) ^ (k * (m - intRank A - 1) + s) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · refine ⟨1, zero_le_one, fun n ↦ ?_⟩
      have hle : (#(milkyWayFinset A Pset b n 0 0) : ℝ) ≤ 1 := by
        exact_mod_cast (Finset.card_le_univ _).trans (by simp)
      simpa using hle
    · refine ⟨0, le_rfl, fun n ↦ ?_⟩
      rw [milkyWayFinset_eq_empty_of_lt A Pset b n 0 s (by omega), Finset.card_empty,
        Nat.cast_zero, zero_mul]
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨0, le_rfl, fun n ↦ ?_⟩
      have hemp : milkyWayFinset A Pset b n k s = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro χ hχ
        have hgood :=
          (mem_coverTupleFinset.mp (milkyWayFinset_subset_coverTupleFinset A Pset b n k s hχ)).1
        obtain ⟨j, _, hnd⟩ := (mem_goodTupleFinset.mp hgood).2 ⟨0, hk⟩
        have h0 : solImg (χ ⟨0, hk⟩) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro z hz
          obtain ⟨a, _⟩ := mem_solImg.mp hz; exact Fin.elim0 a
        rw [h0] at hnd; exact hnd (Finset.disjoint_empty_left _)
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]
    · obtain ⟨C, hC0, hbound⟩ := exists_card_filter_goodTupleFinset_components_le hP b hk s
      refine ⟨C, hC0, fun n ↦ ?_⟩
      have hsub : milkyWayFinset A Pset b n k s ⊆
          @Finset.filter (Fin k → Fin m → ℤ) (fun χ ↦ #(overlapComponents χ).parts ≤ s)
            (Classical.decPred _) (goodTupleFinset A Pset b n k) := fun χ hχ ↦ by
        have hcov := mem_coverTupleFinset.mp
          (milkyWayFinset_subset_coverTupleFinset A Pset b n k s hχ)
        rw [@Finset.mem_filter _ _ (Classical.decPred _)]
        exact ⟨hcov.1, (card_overlapComponents_le_tupleCoverNum χ hm).trans_eq hcov.2⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hbound n)

/-- Uniform upper bound `O(n ^ (k * (m - intRank A - 1) + k / 2))` on
`#(coverTupleFinset A Pset b n k s)` independent of `n` and `s`. -/
theorem exists_card_coverTupleFinset_le {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))}
    (hP : Pset ⊆ posPartSet A) (b : Fin r → ℤ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n s : ℕ,
      (#(coverTupleFinset A Pset b n k s) : ℝ) ≤
        C * (n : ℝ) ^ (k * (m - intRank A - 1) + k / 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, zero_le_one, fun n s ↦ ?_⟩
    have hle : (#(coverTupleFinset A Pset b n 0 s) : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_univ _).trans (by simp)
    simpa using hle
  · obtain ⟨C, hC0, hbound⟩ := exists_card_filter_goodTupleFinset_components_le hP b hk (k / 2)
    refine ⟨C, hC0, fun n s ↦ ?_⟩
    have hsub : coverTupleFinset A Pset b n k s ⊆
        @Finset.filter (Fin k → Fin m → ℤ) (fun χ ↦ #(overlapComponents χ).parts ≤ k / 2)
          (Classical.decPred _) (goodTupleFinset A Pset b n k) := fun χ hχ ↦ by
      have hgood := (mem_coverTupleFinset.mp hχ).1
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨hgood, card_overlapComponents_le_half_of_mem_goodTupleFinset hgood⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hbound n)

private lemma exists_double_overlap_of_sdiff_milkyWay {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    {n k s : ℕ} {χ : Fin k → Fin m → ℤ} (hm : 0 < m)
    (hmem : χ ∈ coverTupleFinset A Pset b n k s \ milkyWayFinset A Pset b n k s)
    (hc : #(overlapComponents χ).parts = s) :
    ∃ i₀ j₀ : Fin k, i₀ ≠ j₀ ∧ 2 ≤ #(solImg (χ i₀) ∩ solImg (χ j₀)) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [Finset.mem_sdiff, mem_coverTupleFinset, mem_milkyWayFinset] at hmem
  obtain ⟨⟨hgood, hcov⟩, hnot_mw⟩ := hmem
  let C := overlapComponents χ
  let E := fun i : Fin k ↦ solImg (χ i)
  have hmin1 (B : Finset (Fin k)) (hB : B ∈ C.parts) : minHitSetCard E B = 1 := by
    have hpos := minHitSetCard_pos (C.nonempty_of_mem_parts hB) fun i _ ↦ solImg_nonempty (χ i)
    have hsum_all : ∑ B' ∈ C.parts, minHitSetCard E B' = s := by
      rw [← tupleCoverNum_eq_sum_overlapComponents χ hm, hcov]
    have hsum_rest : #C.parts - 1 ≤ ∑ B' ∈ C.parts.erase B, minHitSetCard E B' := by
      calc #C.parts - 1 = #(C.parts.erase B) := (Finset.card_erase_of_mem hB).symm
        _ = ∑ _B' ∈ C.parts.erase B, 1 := by simp
        _ ≤ ∑ B' ∈ C.parts.erase B, minHitSetCard E B' := Finset.sum_le_sum fun B' hB' ↦
            minHitSetCard_pos (C.nonempty_of_mem_parts (Finset.mem_erase.mp hB').2)
              fun i _ ↦ solImg_nonempty (χ i)
    have hc' : #C.parts = s := hc
    have hpos' : 0 < minHitSetCard E B := hpos
    rw [← Finset.add_sum_erase C.parts _ hB] at hsum_all
    rw [hc'] at hsum_rest; omega
  have hhub : ∃ v : ↥C.parts → ℤ, ∀ B : ↥C.parts, ∀ i ∈ B.1, v B ∈ solImg (χ i) := by
    have hfor (B : ↥C.parts) : ∃ z : ℤ, ∀ i ∈ B.1, z ∈ solImg (χ i) := by
      obtain ⟨H, hH_mem, hH_card⟩ := exists_card_eq_minHitSetCard
        (nonempty_hitSetFinset fun i (_ : i ∈ B.1) ↦ solImg_nonempty (χ i))
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hmin1 B.1 B.2 ▸ hH_card)
      refine ⟨z, fun i hi ↦ ?_⟩
      obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp (hz ▸ (mem_hitSetFinset.mp hH_mem).2 i hi)
      rwa [Finset.mem_singleton.mp hw1] at hw2
    exact ⟨fun B ↦ (hfor B).choose, fun B ↦ (hfor B).choose_spec⟩
  obtain ⟨v, hv_mem⟩ := hhub
  have hnot_inter : ¬ ∀ B : ↥C.parts, ∀ i ∈ B.1, ∀ j ∈ B.1, i ≠ j →
      solImg (χ i) ∩ solImg (χ j) = {v B} := fun hinter ↦
    hnot_mw ⟨hgood, isMilkyWay_iff.mpr ⟨C, v, hc,
      two_le_card_overlapComponents_of_mem_goodTupleFinset hgood, hv_mem, hinter,
      fun B₁ hB₁ B₂ hB₂ hne ↦ disjoint_biUnion_overlapComponents hB₁ hB₂ hne⟩⟩
  push Not at hnot_inter
  obtain ⟨B₀, i₀, hi₀, j₀, hj₀, hij, hne⟩ := hnot_inter
  refine ⟨i₀, j₀, hij, ?_⟩
  have hsub : {v B₀} ⊆ solImg (χ i₀) ∩ solImg (χ j₀) :=
    Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hv_mem B₀ i₀ hi₀, hv_mem B₀ j₀ hj₀⟩)
  have hlt := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩)
  rwa [Finset.card_singleton] at hlt

/-- **Component-tree bound for non-milky-way tuples (`s ≥ 1`):**
when `A` is abundant, `Pset ⊆ posPartSet A`, and `1 ≤ s`,
`#(coverTupleFinset A Pset b n k s \ milkyWayFinset A Pset b n k s) ≤`
`C * n ^ (k * (m - rk(A) - 1) + (s - 1))`. -/
theorem exists_card_coverTupleFinset_sdiff_milkyWayFinset_le {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))}
    (hAb : IsAbundant A) (hP : Pset ⊆ posPartSet A) (b : Fin r → ℤ)
    (k : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (#(coverTupleFinset A Pset b n k s \ milkyWayFinset A Pset b n k s) : ℝ) ≤
        C * (n : ℝ) ^ (k * (m - intRank A - 1) + (s - 1)) := by
  classical
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 3) hAb.three_le_cols
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨0, le_rfl, fun n ↦ ?_⟩
    have hemp : coverTupleFinset A Pset b n 0 s = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro χ hχ
      have hcov := (mem_coverTupleFinset.mp hχ).2
      have hle := tupleCoverNum_le_k χ hm; omega
    rw [hemp, Finset.empty_sdiff, Finset.card_empty, Nat.cast_zero, zero_mul]
  · obtain ⟨C_lt, hC_lt0, hbound_lt⟩ :=
      exists_card_filter_goodTupleFinset_components_le hP b hk (s - 1)
    let S_eq (n : ℕ) := @Finset.filter (Fin k → Fin m → ℤ)
      (fun χ ↦ #(overlapComponents χ).parts = s) (Classical.decPred _)
      (coverTupleFinset A Pset b n k s \ milkyWayFinset A Pset b n k s)
    have mem_S_eq {n : ℕ} {χ : Fin k → Fin m → ℤ} :
        χ ∈ S_eq n ↔
          χ ∈ coverTupleFinset A Pset b n k s \ milkyWayFinset A Pset b n k s ∧
            #(overlapComponents χ).parts = s := by
      dsimp only [S_eq]; exact @Finset.mem_filter _ _ (Classical.decPred _) _ _
    let Plans₂ : Finset (Equiv.Perm (Fin k) × Finset (Fin k) × (Fin k → Fin k)) :=
      Finset.univ.filter fun pl ↦
        pl.2.1.card = s ∧ ∃ hk1 : 1 < k,
          ⟨0, hk⟩ ∈ pl.2.1 ∧ ⟨1, hk1⟩ ∉ pl.2.1 ∧ pl.2.2 ⟨1, hk1⟩ = ⟨0, hk⟩
    have hplan_le (pl : Equiv.Perm (Fin k) × Finset (Fin k) × (Fin k → Fin k))
        (hpl : pl ∈ Plans₂) :
        ∃ C_pl : ℝ, 0 ≤ C_pl ∧ ∀ n : ℕ,
          (#(PrefixFinset A Pset b k pl.2.1 pl.2.2 true n k le_rfl) : ℝ) ≤
            C_pl * (n : ℝ) ^ (k * (m - intRank A - 1) + (s - 1)) := by
      have hpl_spec := (Finset.mem_filter.mp hpl).2
      obtain ⟨C_step, hC1, hstep⟩ := prefix_step_bound hP b k pl.2.1 pl.2.2 true (fun _ ↦ hAb)
      refine ⟨C_step ^ k, pow_nonneg (zero_le_one.trans hC1) k, fun n ↦ ?_⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hemp : PrefixFinset A Pset b k pl.2.1 pl.2.2 true 0 k le_rfl = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro υ hυ
          have h0' := (mem_typeSolFinset.mp ((mem_PrefixFinset.mp hυ).1 ⟨0, hk⟩)).2.2 ⟨0, hm⟩
          omega
        rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
      · have hle := hstep n k le_rfl
        obtain ⟨hk1, h0, h1, _⟩ := hpl_spec.2
        simp only [Fin.castLE_refl, sum_prefixStepExp_true hAb k hk1 pl.2.1 h0 h1, hpl_spec.1]
          at hle
        exact hle
    choose C_pl hC_pl0 hC_pl using hplan_le
    let C_eq := ∑ pl : ↥Plans₂, C_pl pl.1 pl.2
    refine ⟨C_lt + C_eq, add_nonneg hC_lt0
      (Finset.sum_nonneg fun pl _ ↦ hC_pl0 pl.1 pl.2), fun n ↦ ?_⟩
    have hsplit : coverTupleFinset A Pset b n k s \ milkyWayFinset A Pset b n k s ⊆
        @Finset.filter (Fin k → Fin m → ℤ) (fun χ ↦ #(overlapComponents χ).parts ≤ s - 1)
          (Classical.decPred _) (goodTupleFinset A Pset b n k) ∪ S_eq n := fun χ hχ ↦ by
      rw [Finset.mem_union]
      have hcov := mem_coverTupleFinset.mp (Finset.sdiff_subset hχ)
      have hc_le : #(overlapComponents χ).parts ≤ s :=
        (card_overlapComponents_le_tupleCoverNum χ hm).trans_eq hcov.2
      rcases eq_or_lt_of_le hc_le with hc_eq | hc_lt
      · right; exact mem_S_eq.mpr ⟨hχ, hc_eq⟩
      · left; rw [@Finset.mem_filter _ _ (Classical.decPred _)]; exact ⟨hcov.1, by omega⟩
    let imgOf (pl : ↥Plans₂) : Finset (Fin k → Fin m → ℤ) :=
      (PrefixFinset A Pset b k pl.1.2.1 pl.1.2.2 true n k le_rfl).image
        fun υ i ↦ υ (pl.1.1.symm i)
    have hsub_eq : S_eq n ⊆ Finset.univ.biUnion imgOf := fun χ hχ ↦ by
      rw [mem_S_eq] at hχ
      obtain ⟨i₀, j₀, hij, h2⟩ := exists_double_overlap_of_sdiff_milkyWay hm hχ.1 hχ.2
      have hadj : overlapAdj χ i₀ j₀ := ⟨hij, by
        rw [Finset.not_disjoint_iff_nonempty_inter, ← Finset.card_pos]; omega⟩
      obtain ⟨σ, roots, par, hroots_c, hpar, hstart⟩ :=
        exists_comp_order_plan χ (some (i₀, j₀)) fun p hp ↦ by
          obtain rfl : p = (i₀, j₀) := Option.some.inj hp.symm; exact hadj
      obtain ⟨hk1, h0, h1, hp1, hσ0, hσ1⟩ := hstart (i₀, j₀) rfl
      have hpl : (σ, roots, par) ∈ Plans₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroots_c.trans hχ.2, hk1, h0, h1, hp1⟩
      refine Finset.mem_biUnion.mpr ⟨⟨(σ, roots, par), hpl⟩, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨fun i ↦ χ (σ i), ?_, by ext i c; simp⟩⟩
      have hgood := (mem_coverTupleFinset.mp (Finset.sdiff_subset hχ.1)).1
      rw [mem_PrefixFinset]
      refine ⟨fun i ↦ (mem_goodTupleFinset.mp hgood).1 (σ i), fun i hi ↦ ?_, fun _ h1_lt ↦ ?_⟩
      · obtain ⟨hp_lt, hp_adj⟩ := hpar i (by simpa only [Fin.castLE_refl] using hi)
        exact ⟨par i, rfl, hp_lt, hp_adj.2⟩
      · rw [show (⟨1, h1_lt⟩ : Fin k) = ⟨1, hk1⟩ from rfl,
          show (⟨0, Nat.zero_lt_of_lt h1_lt⟩ : Fin k) = ⟨0, hk⟩ from rfl, hσ1, hσ0]
        simpa only [Finset.inter_comm] using h2
    have hSeq_le : (#(S_eq n) : ℝ) ≤ C_eq * (n : ℝ) ^ (k * (m - intRank A - 1) + (s - 1)) := by
      have hcard_le : (#(S_eq n) : ℝ) ≤ ∑ pl : ↥Plans₂, (#(imgOf pl) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub_eq).trans Finset.card_biUnion_le
      refine hcard_le.trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun pl _ ↦ (Nat.cast_le.mpr Finset.card_image_le).trans
        (hC_pl pl.1 pl.2 n)
    have hsplit_card :
        (#(coverTupleFinset A Pset b n k s \ milkyWayFinset A Pset b n k s) : ℝ) ≤
          (#(@Finset.filter (Fin k → Fin m → ℤ) (fun χ ↦ #(overlapComponents χ).parts ≤ s - 1)
            (Classical.decPred _) (goodTupleFinset A Pset b n k)) : ℝ) + (#(S_eq n) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    calc (#(coverTupleFinset A Pset b n k s \ milkyWayFinset A Pset b n k s) : ℝ)
        ≤ _ := hsplit_card
      _ ≤ C_lt * (n : ℝ) ^ (k * (m - intRank A - 1) + (s - 1)) +
            C_eq * (n : ℝ) ^ (k * (m - intRank A - 1) + (s - 1)) :=
          add_le_add (hbound_lt n) hSeq_le
      _ = (C_lt + C_eq) * (n : ℝ) ^ (k * (m - intRank A - 1) + (s - 1)) := by ring

end ComponentTreeBounds

end Papers.arxiv_2111_03526
