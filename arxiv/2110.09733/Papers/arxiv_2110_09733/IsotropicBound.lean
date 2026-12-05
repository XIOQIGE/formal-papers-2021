module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhaskar Roberts, Mark Zhandry, "Franchised
   Quantum Money", arXiv:2110.09733, https://arxiv.org/abs/2110.09733. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09733.Stabilizer
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Isotropic Intersection Tail Bound for Random Half-Dimensional Subspaces

Proves `prob_isotropic_intersection_ge`: for a uniformly random `m`-dimensional subspace
`A ≤ ℤ₂^{2m}`, the probability that `dim(A ⊓ A⊥) ≥ r` is at most `64 * 2^{-(r(r-1)/2)}`.
This closes the gap needed to repair Lemma `good` and Lemma `f` in Section 6 of arXiv:2110.09733.
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Matrix Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

/-! ### Step 3 of Lemma `good`: isotropic intersection bound for random `m`-subspaces -/

/-- Auxiliary product lower bound `∏_{i=1}^k (1 - 2^{-i}) ≥ 1 / 4` (for all `k : ℕ`). -/
private theorem prod_one_sub_inv_two_pow_ge (k : ℕ) :
    (1 / 4 : ℝ) ≤ ∏ i ∈ Finset.range k, (1 - (2 : ℝ)⁻¹ ^ (i + 1)) := by
  cases k with
  | zero => norm_num
  | succ k =>
    rw [Finset.prod_range_succ']
    have htail : ∀ j : ℕ, (1 / 2 : ℝ) + (2 : ℝ)⁻¹ ^ (j + 1) ≤
        ∏ i ∈ Finset.range j, (1 - (2 : ℝ)⁻¹ ^ (i + 2)) := by
      intro j
      induction j with
      | zero => norm_num
      | succ j ih =>
        rw [Finset.prod_range_succ]
        have hpos : (0 : ℝ) ≤ 1 - (2 : ℝ)⁻¹ ^ (j + 2) := by
          have : (2 : ℝ)⁻¹ ^ (j + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith
        calc (1 / 2 : ℝ) + (2 : ℝ)⁻¹ ^ (j + 2)
            ≤ ((1 / 2 : ℝ) + (2 : ℝ)⁻¹ ^ (j + 1)) * (1 - (2 : ℝ)⁻¹ ^ (j + 2)) := by
              have hp2 : (2 : ℝ)⁻¹ ^ (j + 1) = 2 * (2 : ℝ)⁻¹ ^ (j + 2) := by
                rw [pow_succ]; ring
              have hsq : (2 : ℝ)⁻¹ ^ (j + 2) * (2 : ℝ)⁻¹ ^ (j + 2) ≤
                  (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (j + 2) := by
                have hle4 : (2 : ℝ)⁻¹ ^ (j + 2) ≤ (2 : ℝ)⁻¹ ^ 2 :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
                have h14 : (2 : ℝ)⁻¹ ^ 2 = (1 / 4 : ℝ) := by norm_num
                rw [h14] at hle4
                exact mul_le_mul_of_nonneg_right hle4 (by positivity)
              nlinarith
          _ ≤ (∏ i ∈ Finset.range j, (1 - (2 : ℝ)⁻¹ ^ (i + 2))) * (1 - (2 : ℝ)⁻¹ ^ (j + 2)) :=
              mul_le_mul_of_nonneg_right ih hpos
    have h1 : (1 / 2 : ℝ) ≤ ∏ i ∈ Finset.range k, (1 - (2 : ℝ)⁻¹ ^ (i + 2)) := by
      have := htail k
      have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
      linarith
    have h0 : (1 - (2 : ℝ)⁻¹ ^ (0 + 1)) = 1 / 2 := by norm_num
    rw [h0]
    nlinarith

/-- Number of linearly independent `k`-tuples inside an `m`-dimensional subspace `U` of `ℤ₂ⁿ`. -/
private theorem card_linIndep_in_subspace {n : ℕ} (U : SubspaceZ2 n) (k : ℕ)
    [DecidablePred (fun u : Fin k → Vec n =>
      (∀ i, u i ∈ U) ∧ LinearIndependent (ZMod 2) u)] :
    (#(Finset.univ.filter (fun u : Fin k → Vec n =>
      (∀ i, u i ∈ U) ∧ LinearIndependent (ZMod 2) u)) : ℝ) =
      ∏ i ∈ Finset.range k, ((2 : ℝ) ^ Module.finrank (ZMod 2) U - (2 : ℝ) ^ i) := by
  classical
  suffices hmain : ∀ m : ℕ,
      (#(Finset.univ.filter (fun u : Fin m → Vec n =>
        (∀ i, u i ∈ U) ∧ LinearIndependent (ZMod 2) u)) : ℝ) =
        ∏ i ∈ Finset.range m, ((2 : ℝ) ^ Module.finrank (ZMod 2) U - (2 : ℝ) ^ i) by
    convert hmain k using 2
    exact congrArg Finset.card (by ext u; simp)
  intro k
  induction k with
  | zero =>
    have h1 : (Finset.univ.filter (fun u : Fin 0 → Vec n =>
        (∀ i, u i ∈ U) ∧ LinearIndependent (ZMod 2) u)) = Finset.univ := by
      ext u
      simp
    rw [h1]
    simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    let e : (Fin (k + 1) → Vec n) ≃ (Fin k → Vec n) × Vec n :=
      { toFun := fun u => (fun i => u i.castSucc, u (Fin.last k))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun u => by
          ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        right_inv := fun ⟨g, x⟩ => by ext <;> simp }
    set S_k : Finset (Fin k → Vec n) :=
      Finset.univ.filter (fun g => (∀ i, g i ∈ U) ∧ LinearIndependent (ZMod 2) g)
    have hbij : #(Finset.univ.filter (fun u : Fin (k + 1) → Vec n =>
          (∀ i, u i ∈ U) ∧ LinearIndependent (ZMod 2) u)) =
        ∑ g ∈ S_k, #(Finset.univ.filter (fun x : Vec n =>
          x ∈ U ∧ x ∉ Submodule.span (ZMod 2) (Set.range g))) := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun u _ => ⟨fun i => u i.castSucc, u (Fin.last k)⟩) ?_ ?_ ?_
      · intro u hu
        rcases (mem_filter.mp hu).2 with ⟨huU, hli⟩
        have hli_k : LinearIndependent (ZMod 2) (fun i : Fin k => u i.castSucc) :=
          hli.comp Fin.castSucc (Fin.castSucc_injective _)
        have hnot : u (Fin.last k) ∉ Submodule.span (ZMod 2)
          (Set.range fun i : Fin k => u i.castSucc) := by
          intro hmem
          rw [Submodule.mem_span_range_iff_exists_fun] at hmem
          rcases hmem with ⟨c, hc⟩
          let d : Fin (k + 1) → ZMod 2 := Fin.snoc c 1
          have hd0 : ∑ i : Fin (k + 1), d i • u i = 0 := by
            rw [Fin.sum_univ_castSucc]
            simp only [d, Fin.snoc_castSucc, Fin.snoc_last, one_smul, hc]
            ext r; exact CharTwo.add_self_eq_zero (u (Fin.last k) r)
          have h0 := Fintype.linearIndependent_iff.mp hli d hd0 (Fin.last k)
          simp [d] at h0
        exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun i => huU i.castSucc, hli_k⟩,
          mem_filter.mpr ⟨mem_univ _, huU (Fin.last k), hnot⟩⟩
      · intro u₁ _ u₂ _ h
        have h1 : (fun i : Fin k => u₁ i.castSucc) = (fun i : Fin k => u₂ i.castSucc) :=
          congrArg Sigma.fst h
        have h2 : u₁ (Fin.last k) = u₂ (Fin.last k) := by
          simpa using eq_of_heq (Sigma.mk.inj h).2
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact congrFun h2 _
        · exact congrFun (congrFun h1 j) _
      · intro ⟨g, x⟩ hgx
        rcases mem_sigma.mp hgx with ⟨hg, hx⟩
        rcases (mem_filter.mp hg).2 with ⟨hgU, hgli⟩
        rcases (mem_filter.mp hx).2 with ⟨hxU, hxnot⟩
        refine ⟨Fin.snoc g x, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa using hxU
          · simpa using hgU j
        · rw [Fintype.linearIndependent_iff]
          intro c hc
          rw [Fin.sum_univ_castSucc] at hc
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
          have hlast0 : c (Fin.last k) = 0 := by
            have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
              fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]
            have hz2 := hz2 (c (Fin.last k))
            rcases hz2 with h0 | h1
            · exact h0
            · exfalso
              apply hxnot
              rw [Submodule.mem_span_range_iff_exists_fun]
              refine ⟨fun i => c i.castSucc, ?_⟩
              rw [h1, one_smul] at hc
              ext r
              have hr := congrFun hc r
              exact CharTwo.add_eq_zero.mp hr
          rw [hlast0, zero_smul, add_zero] at hc
          intro i
          refine Fin.lastCases hlast0 (fun j => ?_) i
          exact Fintype.linearIndependent_iff.mp hgli (fun j => c j.castSucc) hc j
        · apply Sigma.ext
          · funext i; simp
          · simp
    rw [hbij, Nat.cast_sum]
    have hconst : ∀ g ∈ S_k,
        (#(Finset.univ.filter (fun x : Vec n =>
          x ∈ U ∧ x ∉ Submodule.span (ZMod 2) (Set.range g))) : ℝ) =
          (2 : ℝ) ^ Module.finrank (ZMod 2) U - (2 : ℝ) ^ k := by
      intro g hg
      rcases (mem_filter.mp hg).2 with ⟨hgU, hgli⟩
      set W := Submodule.span (ZMod 2) (Set.range g)
      have hWU : W ≤ U := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hgU i)
      have hdimW : Module.finrank (ZMod 2) W = k := by
        rw [finrank_span_eq_card hgli, Fintype.card_fin]
      have hsdiff : Finset.univ.filter (fun x : Vec n => x ∈ U ∧ x ∉ W) =
          Finset.univ.filter (· ∈ U) \ Finset.univ.filter (· ∈ W) := by
        ext x; simp
      have hsub : Finset.univ.filter (· ∈ W) ⊆ Finset.univ.filter (· ∈ U) := by
        intro x hx; exact mem_filter.mpr ⟨mem_univ _, hWU (mem_filter.mp hx).2⟩
      rw [hsdiff, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub),
        card_filter_mem_subspaceZ2 U, card_filter_mem_subspaceZ2 W, hdimW]
      push_cast
      rfl
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]

/-- Lower bound on the product `∏_{i=0}^{k-1} (2^m - 2^i) ≥ 2^(m*k) / 4` when `k ≤ m`. -/
private theorem prod_two_pow_sub_ge {m k : ℕ} (hk : k ≤ m) :
    (2 : ℝ) ^ (m * k) / 4 ≤ ∏ i ∈ Finset.range k, ((2 : ℝ) ^ m - (2 : ℝ) ^ i) := by
  have hfact : ∏ i ∈ Finset.range k, ((2 : ℝ) ^ m - (2 : ℝ) ^ i) =
      (2 : ℝ) ^ (m * k) * ∏ i ∈ Finset.range k, (1 - (2 : ℝ)⁻¹ ^ (m - i)) := by
    have hpow : (2 : ℝ) ^ (m * k) = ∏ _i ∈ Finset.range k, (2 : ℝ) ^ m := by
      rw [prod_const, card_range, ← pow_mul]
    rw [hpow, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have him : i < m := lt_of_lt_of_le (mem_range.mp hi) hk
    rw [mul_sub, mul_one, inv_pow,
      ← pow_sub₀ (2 : ℝ) (by norm_num) (Nat.sub_le m i), Nat.sub_sub_self him.le]
  rw [hfact, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hle : ∏ i ∈ Finset.range k, (1 - (2 : ℝ)⁻¹ ^ (i + 1)) ≤
      ∏ i ∈ Finset.range k, (1 - (2 : ℝ)⁻¹ ^ (m - i)) := by
    let rev : ℕ → ℕ := fun i => k - 1 - i
    have hrev : ∏ i ∈ Finset.range k, (1 - (2 : ℝ)⁻¹ ^ (i + 1)) =
        ∏ i ∈ Finset.range k, (1 - (2 : ℝ)⁻¹ ^ (k - i)) := by
      refine Finset.prod_bij (fun i _ => k - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; exact mem_range.mpr (by have := mem_range.mp hi; omega)
      · intro i₁ hi₁ i₂ hi₂ h
        have := mem_range.mp hi₁; have := mem_range.mp hi₂; omega
      · intro j hj
        refine ⟨k - 1 - j, mem_range.mpr (by have := mem_range.mp hj; omega), by
          have := mem_range.mp hj; omega⟩
      · intro i hi
        have := mem_range.mp hi
        congr 3; omega
    rw [hrev]
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro i hi
      have : (2 : ℝ)⁻¹ ^ (k - i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    · intro i hi
      have : (2 : ℝ)⁻¹ ^ (m - i) ≤ (2 : ℝ)⁻¹ ^ (k - i) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
  exact (show (4 : ℝ)⁻¹ = 1 / 4 by norm_num).trans_le
    ((prod_one_sub_inv_two_pow_ge k).trans hle)

/-- Upper bound on the probability that a uniformly random `m`-subspace `A ≤ ℤ₂^{2m}` has
`dim(A ⊓ A⊥) ≥ r`: at most `64 * 2 ^ (-(r * (r - 1) / 2))`. -/
theorem prob_isotropic_intersection_ge (m r : ℕ) :
    ((uniformSubspacePMF (2 * m) m (by omega)).toOuterMeasure
      {A : SubspaceZ2 (2 * m) | r ≤ Module.finrank (ZMod 2) ↥(A ⊓ orthComplement A)}).toReal ≤
      64 * (2 : ℝ)⁻¹ ^ (r * (r - 1) / 2) := by
  classical
  by_cases hrm : m < r
  · have hempty : {A : SubspaceZ2 (2 * m) |
        r ≤ Module.finrank (ZMod 2) ↥(A ⊓ orthComplement A)} ∩
        (uniformSubspacePMF (2 * m) m (by omega)).support = ∅ := by
      ext A
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_support_uniformSubspacePMF,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hr hA
      have hle : Module.finrank (ZMod 2) ↥(A ⊓ orthComplement A) ≤ m := by
        calc Module.finrank (ZMod 2) ↥(A ⊓ orthComplement A)
            ≤ Module.finrank (ZMod 2) A := Submodule.finrank_mono inf_le_left
          _ = m := hA
      omega
    have h0 : (uniformSubspacePMF (2 * m) m (by omega)).toOuterMeasure
        {A : SubspaceZ2 (2 * m) | r ≤ Module.finrank (ZMod 2) ↥(A ⊓ orthComplement A)} = 0 := by
      rw [PMF.toOuterMeasure_apply]
      refine tsum_eq_zero_iff.mpr fun A => ?_
      by_cases hA : r ≤ Module.finrank (ZMod 2) ↥(A ⊓ orthComplement A)
      · have hnot : A ∉ (uniformSubspacePMF (2 * m) m (by omega)).support := by
          intro hsupp
          have : A ∈ ({A : SubspaceZ2 (2 * m) |
              r ≤ Module.finrank (ZMod 2) ↥(A ⊓ orthComplement A)} ∩
              (uniformSubspacePMF (2 * m) m (by omega)).support) := ⟨hA, hsupp⟩
          rw [hempty] at this
          exact this
        rw [PMF.mem_support_iff, not_not] at hnot
        simp [Set.indicator, hA, hnot]
      · simp [Set.indicator, hA]
    rw [h0, ENNReal.toReal_zero]
    positivity
  push Not at hrm
  set Sm : Finset (SubspaceZ2 (2 * m)) := subspacesOfDim (2 * m) m
  set Bad : Finset (SubspaceZ2 (2 * m)) :=
    Sm.filter (fun A => r ≤ Module.finrank (ZMod 2) ↥(A ⊓ orthComplement A))
  have hprob_eq :
      ((uniformSubspacePMF (2 * m) m (by omega)).toOuterMeasure
        {A : SubspaceZ2 (2 * m) | r ≤ Module.finrank (ZMod 2) ↥(A ⊓ orthComplement A)}).toReal =
      (#Bad : ℝ) / (#Sm : ℝ) := by
    have hto : (uniformSubspacePMF (2 * m) m (by omega)).toOuterMeasure
        {A : SubspaceZ2 (2 * m) | r ≤ Module.finrank (ZMod 2) ↥(A ⊓ orthComplement A)} =
        ∑ A ∈ Bad, uniformSubspacePMF (2 * m) m (by omega) A := by
      rw [PMF.toOuterMeasure_apply, tsum_eq_sum (s := Bad)]
      · refine sum_congr rfl fun A hA => ?_
        have hBad : r ≤ Module.finrank (ZMod 2) ↥(A ⊓ orthComplement A) := (mem_filter.mp hA).2
        simp [Set.indicator, hBad]
      · intro A hA
        by_cases hr : r ≤ Module.finrank (ZMod 2) ↥(A ⊓ orthComplement A)
        · have hnotSm : A ∉ Sm := fun hSm => hA (mem_filter.mpr ⟨hSm, hr⟩)
          have h0 : uniformSubspacePMF (2 * m) m (by omega) A = 0 := by
            rw [uniformSubspacePMF_apply]
            simp [Sm, hnotSm]
          simp [Set.indicator, hr, h0]
        · simp [Set.indicator, hr]
    rw [hto]
    have hconst : ∀ A ∈ Bad, uniformSubspacePMF (2 * m) m (by omega) A = (#Sm : ℝ≥0∞)⁻¹ := by
      intro A hA
      have hSm : A ∈ Sm := (mem_filter.mp hA).1
      rw [uniformSubspacePMF_apply]
      simp [Sm, hSm]
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]
  rw [hprob_eq]
  -- Count ordered linearly independent `m`-tuples
  -- Step A: `|Sm| ≥ 2^(m^2) / 4`
  have hSm_lb : (2 : ℝ) ^ (m * m) / 4 ≤ (#Sm : ℝ) := by
    let T_all : Finset (Fin m → Vec (2 * m)) :=
      Finset.univ.filter (fun u => LinearIndependent (ZMod 2) u)
    have hcard_Tall : (#T_all : ℝ) =
        ∏ i ∈ Finset.range m, ((2 : ℝ) ^ (2 * m) - (2 : ℝ) ^ i) := by
      have h := card_linIndep_in_subspace (⊤ : SubspaceZ2 (2 * m)) m
      have hfilt : Finset.univ.filter (fun u : Fin m → Vec (2 * m) =>
          (∀ i, u i ∈ (⊤ : SubspaceZ2 (2 * m))) ∧ LinearIndependent (ZMod 2) u) = T_all := by
        ext u; simp [T_all]
      rw [hfilt, finrank_top, Module.finrank_fin_fun] at h
      exact h
    have hfiber : (#T_all : ℝ) =
        (#Sm : ℝ) * ∏ i ∈ Finset.range m, ((2 : ℝ) ^ m - (2 : ℝ) ^ i) := by
      have hsum_nat : #T_all = ∑ A ∈ Sm,
          #(Finset.univ.filter (fun u : Fin m → Vec (2 * m) =>
            (∀ i, u i ∈ A) ∧ LinearIndependent (ZMod 2) u)) := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext u
          simp only [T_all, mem_filter, mem_univ, true_and, mem_biUnion, Sm, mem_subspacesOfDim]
          constructor
          · intro hli
            refine ⟨Submodule.span (ZMod 2) (Set.range u), ?_, fun i => Submodule.subset_span ⟨i,
              rfl⟩, hli⟩
            rw [finrank_span_eq_card hli, Fintype.card_fin]
          · rintro ⟨_, _, _, hli⟩; exact hli
        · intro A₁ hA₁ A₂ hA₂ hne
          change Disjoint _ _
          rw [Finset.disjoint_filter]
          intro u _ ⟨h1, hli⟩ ⟨h2, _⟩
          have hspan1 : Submodule.span (ZMod 2) (Set.range u) = A₁ :=
            Submodule.eq_of_le_of_finrank_eq
              (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h1 i))
              (by rw [finrank_span_eq_card hli, Fintype.card_fin, mem_subspacesOfDim.mp hA₁])
          have hspan2 : Submodule.span (ZMod 2) (Set.range u) = A₂ :=
            Submodule.eq_of_le_of_finrank_eq
              (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h2 i))
              (by rw [finrank_span_eq_card hli, Fintype.card_fin, mem_subspacesOfDim.mp hA₂])
          exact hne (hspan1.symm.trans hspan2)
      rw [hsum_nat, Nat.cast_sum]
      have hterm : ∀ A ∈ Sm,
          (#(Finset.univ.filter (fun u : Fin m → Vec (2 * m) =>
            (∀ i, u i ∈ A) ∧ LinearIndependent (ZMod 2) u)) : ℝ) =
            ∏ i ∈ Finset.range m, ((2 : ℝ) ^ m - (2 : ℝ) ^ i) := by
        intro A hA
        rw [card_linIndep_in_subspace A m, mem_subspacesOfDim.mp hA]
      rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
    have hGL_ub : ∏ i ∈ Finset.range m, ((2 : ℝ) ^ m - (2 : ℝ) ^ i) ≤ (2 : ℝ) ^ (m * m) := by
      calc ∏ i ∈ Finset.range m, ((2 : ℝ) ^ m - (2 : ℝ) ^ i)
          ≤ ∏ _i ∈ Finset.range m, (2 : ℝ) ^ m := by
            refine Finset.prod_le_prod₀ ?_ ?_
            · intro i hi
              have : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ m :=
                pow_le_pow_right₀ (by norm_num) (mem_range.mp hi).le
              linarith
            · intro i _; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ i by positivity]
        _ = (2 : ℝ) ^ (m * m) := by rw [prod_const, card_range, ← pow_mul]
    have hGL_pos : 0 < ∏ i ∈ Finset.range m, ((2 : ℝ) ^ m - (2 : ℝ) ^ i) := by
      refine prod_pos fun i hi => ?_
      have : (2 : ℝ) ^ i < (2 : ℝ) ^ m :=
        pow_lt_pow_right₀ (by norm_num) (mem_range.mp hi)
      linarith
    have hTall_lb : (2 : ℝ) ^ (2 * m * m) / 4 ≤ (#T_all : ℝ) := by
      rw [hcard_Tall]
      exact prod_two_pow_sub_ge (by omega)
    have hmul : (2 : ℝ) ^ (m * m) / 4 * (2 : ℝ) ^ (m * m) ≤ (#Sm : ℝ) * (2 : ℝ) ^ (m * m) := by
      calc (2 : ℝ) ^ (m * m) / 4 * (2 : ℝ) ^ (m * m)
          = (2 : ℝ) ^ (2 * m * m) / 4 := by
            rw [show 2 * m * m = m * m + m * m by ring, pow_add]; ring
        _ ≤ (#T_all : ℝ) := hTall_lb
        _ = (#Sm : ℝ) * ∏ i ∈ Finset.range m, ((2 : ℝ) ^ m - (2 : ℝ) ^ i) := hfiber
        _ ≤ (#Sm : ℝ) * (2 : ℝ) ^ (m * m) :=
            mul_le_mul_of_nonneg_left hGL_ub (Nat.cast_nonneg _)
    exact le_of_mul_le_mul_right hmul (by positivity)
  -- Step B: Count GoodTuples: ordered `m`-tuples `(u_0..u_{m-1})` with `u` lin. indep. and
  -- `u_i ⊥ u_j` for all `i < r`, `j < m`.
  let GoodTuples : Finset (Fin m → Vec (2 * m)) :=
    Finset.univ.filter (fun u =>
      LinearIndependent (ZMod 2) u ∧
      ∀ i j : Fin m, i.1 < r → dotProduct (u i) (u j) = 0)
  -- Every `A ∈ Bad` contains an `r`-dim subspace `I ≤ A ⊓ A⊥`, hence generates at least
  -- `|P_{r,m}| ≥ 2^(m^2 - r*m + r^2) / 16` tuples in `GoodTuples` (disjoint across distinct `A`!).
  have hBad_mul_le :
      (#Bad : ℝ) * ((2 : ℝ) ^ (r * r) / 4 * ((2 : ℝ) ^ (m * (m - r)) / 4)) ≤ (#GoodTuples : ℝ) := by
    have hfib : ∀ A ∈ Bad,
        (2 : ℝ) ^ (r * r) / 4 * ((2 : ℝ) ^ (m * (m - r)) / 4) ≤
          (#(GoodTuples.filter (fun u => Submodule.span (ZMod 2) (Set.range u) = A)) : ℝ) := by
      intro A hA
      have hAm : Module.finrank (ZMod 2) A = m := mem_subspacesOfDim.mp (mem_filter.mp hA).1
      have hrle : r ≤ Module.finrank (ZMod 2) ↥(A ⊓ orthComplement A) := (mem_filter.mp hA).2
      -- Pick an `r`-dimensional subspace `I ≤ A ⊓ A⊥`
      -- Use `Module.finBasis` on `A ⊓ A⊥`
      let fb := Module.finBasis (ZMod 2) ↥(A ⊓ orthComplement A)
      let I : SubspaceZ2 (2 * m) := Submodule.span (ZMod 2)
        (Set.range fun i : Fin r => (fb ⟨i.1, lt_of_lt_of_le i.2 hrle⟩ : Vec (2 * m)))
      have hI_le_inf : I ≤ A ⊓ orthComplement A := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        exact (fb ⟨i.1, lt_of_lt_of_le i.2 hrle⟩).2
      have hI_le_A : I ≤ A := hI_le_inf.trans inf_le_left
      have hI_le_Ap : I ≤ orthComplement A := hI_le_inf.trans inf_le_right
      have hdimI : Module.finrank (ZMod 2) I = r := by
        have hli : LinearIndependent (ZMod 2)
            (fun i : Fin r => (fb ⟨i.1, lt_of_lt_of_le i.2 hrle⟩ : Vec (2 * m))) := by
          have h1 : LinearIndependent (ZMod 2)
              (fun i : Fin r => fb ⟨i.1, lt_of_lt_of_le i.2 hrle⟩) :=
            fb.linearIndependent.comp (fun i : Fin r => ⟨i.1, lt_of_lt_of_le i.2 hrle⟩)
              (fun i j h => Fin.ext (by simpa using congrArg Fin.val h))
          exact h1.map' (A ⊓ orthComplement A).subtype (Submodule.ker_subtype _)
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      -- Count pairs `(u₁, u₂)` where `u₁` is a basis of `I` and `u₂ : Fin (m - r) → A` extends it
      set B_I : Finset (Fin r → Vec (2 * m)) :=
        Finset.univ.filter (fun u => (∀ i, u i ∈ I) ∧ LinearIndependent (ZMod 2) u)
      have hcard_BI : (#B_I : ℝ) = ∏ i ∈ Finset.range r, ((2 : ℝ) ^ r - (2 : ℝ) ^ i) := by
        rw [card_linIndep_in_subspace I r, hdimI]
      -- Count `k`-tuples in `A` linearly independent modulo `I` for `k = m - r`
      have hcard_ext : ∀ k : ℕ, k ≤ m - r →
          (#(Finset.univ.filter (fun u₂ : Fin k → Vec (2 * m) =>
            (∀ j, u₂ j ∈ A) ∧
            LinearIndependent (ZMod 2) u₂ ∧
            I ⊓ Submodule.span (ZMod 2) (Set.range u₂) = ⊥)) : ℝ) =
            ∏ j ∈ Finset.range k, ((2 : ℝ) ^ m - (2 : ℝ) ^ (r + j)) := by
        intro k hk
        induction k with
        | zero =>
          have h1 : Finset.univ.filter (fun u₂ : Fin 0 → Vec (2 * m) =>
              (∀ j, u₂ j ∈ A) ∧ LinearIndependent (ZMod 2) u₂ ∧
              I ⊓ Submodule.span (ZMod 2) (Set.range u₂) = ⊥) = Finset.univ := by
            ext u₂; simp
          rw [h1]; simp
        | succ k ihk =>
          rw [Finset.prod_range_succ, ← ihk (Nat.le_of_succ_le hk)]
          set E_k : Finset (Fin k → Vec (2 * m)) :=
            Finset.univ.filter (fun g =>
              (∀ j, g j ∈ A) ∧ LinearIndependent (ZMod 2) g ∧
              I ⊓ Submodule.span (ZMod 2) (Set.range g) = ⊥)
          have hbij : #(Finset.univ.filter (fun u₂ : Fin (k + 1) → Vec (2 * m) =>
                (∀ j, u₂ j ∈ A) ∧ LinearIndependent (ZMod 2) u₂ ∧
                I ⊓ Submodule.span (ZMod 2) (Set.range u₂) = ⊥)) =
              ∑ g ∈ E_k, #(Finset.univ.filter (fun x : Vec (2 * m) =>
                x ∈ A ∧ x ∉ I ⊔ Submodule.span (ZMod 2) (Set.range g))) := by
            rw [← Finset.card_sigma]
            refine Finset.card_bij (fun u _ => ⟨fun j => u j.castSucc, u (Fin.last k)⟩) ?_ ?_ ?_
            · intro u hu
              rcases (mem_filter.mp hu).2 with ⟨huA, hli, hinf⟩
              have hli_k : LinearIndependent (ZMod 2) (fun j : Fin k => u j.castSucc) :=
                hli.comp Fin.castSucc (Fin.castSucc_injective _)
              have hinf_k : I ⊓ Submodule.span (ZMod 2) (Set.range fun j : Fin k => u j.castSucc) =
                ⊥ := by
                refine eq_bot_iff.mpr (le_trans (inf_le_inf_left I ?_) hinf.le)
                exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.castSucc, rfl⟩)
              have hxnot : u (Fin.last k) ∉ I ⊔ Submodule.span (ZMod 2)
                (Set.range fun j : Fin k => u j.castSucc) := by
                intro hmem
                rcases Submodule.mem_sup.mp hmem with ⟨a, haI, b, hb, hab⟩
                have ha_in_span : a ∈ Submodule.span (ZMod 2) (Set.range u) := by
                  have hlast : u (Fin.last k) ∈ Submodule.span (ZMod 2) (Set.range u) :=
                    Submodule.subset_span ⟨Fin.last k, rfl⟩
                  have hb' : b ∈ Submodule.span (ZMod 2) (Set.range u) :=
                    Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.castSucc, rfl⟩) hb
                  have ha_eq : a = u (Fin.last k) + b := by
                    ext idx
                    have h : a idx + b idx = u (Fin.last k) idx := congrFun hab idx
                    have hbb : b idx + b idx = 0 := CharTwo.add_self_eq_zero (b idx)
                    calc a idx = a idx + (b idx + b idx) := by rw [hbb, add_zero]
                      _ = (a idx + b idx) + b idx := (add_assoc _ _ _).symm
                      _ = u (Fin.last k) idx + b idx := by rw [h]
                  rw [ha_eq]
                  exact Submodule.add_mem _ hlast hb'
                have ha0 : a = 0 := by
                  have : a ∈ I ⊓ Submodule.span (ZMod 2) (Set.range u) := ⟨haI, ha_in_span⟩
                  rwa [hinf, Submodule.mem_bot] at this
                rw [ha0, zero_add] at hab
                rw [hab, Submodule.mem_span_range_iff_exists_fun] at hb
                rcases hb with ⟨c, hc⟩
                let d : Fin (k + 1) → ZMod 2 := Fin.snoc c 1
                have hd0 : ∑ j : Fin (k + 1), d j • u j = 0 := by
                  rw [Fin.sum_univ_castSucc]
                  simp only [d, Fin.snoc_castSucc, Fin.snoc_last, one_smul, hc]
                  ext idx; exact CharTwo.add_self_eq_zero (u (Fin.last k) idx)
                have h0 := Fintype.linearIndependent_iff.mp hli d hd0 (Fin.last k)
                simp [d] at h0
              exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun j => huA j.castSucc, hli_k,
                hinf_k⟩,
                mem_filter.mpr ⟨mem_univ _, huA (Fin.last k), hxnot⟩⟩
            · intro u₁ _ u₂ _ h
              have h1 := congrArg Sigma.fst h
              have h2 : u₁ (Fin.last k) = u₂ (Fin.last k) := by
                simpa using eq_of_heq (Sigma.mk.inj h).2
              ext j
              refine Fin.lastCases (congrFun h2 _) (fun i => congrFun (congrFun h1 i) _) j
            · intro ⟨g, x⟩ hgx
              rcases mem_sigma.mp hgx with ⟨hg, hx⟩
              rcases (mem_filter.mp hg).2 with ⟨hgA, hgli, hginf⟩
              rcases (mem_filter.mp hx).2 with ⟨hxA, hxnot⟩
              refine ⟨Fin.snoc g x, mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, ?_⟩
              · intro j; refine Fin.lastCases (by simpa using hxA) (fun i => by simpa using hgA i) j
              · rw [Fintype.linearIndependent_iff]
                intro c hc
                rw [Fin.sum_univ_castSucc] at hc
                simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
                have hlast0 : c (Fin.last k) = 0 := by
                  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
                    fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]
                  have hz2 := hz2 (c (Fin.last k))
                  rcases hz2 with h0 | h1
                  · exact h0
                  · exfalso; apply hxnot
                    refine Submodule.mem_sup_right ?_
                    rw [Submodule.mem_span_range_iff_exists_fun]
                    refine ⟨fun i => c i.castSucc, ?_⟩
                    rw [h1, one_smul] at hc
                    ext idx; exact CharTwo.add_eq_zero.mp (congrFun hc idx)
                rw [hlast0, zero_smul, add_zero] at hc
                intro j
                refine Fin.lastCases hlast0 (fun i =>
                  Fintype.linearIndependent_iff.mp hgli (fun i => c i.castSucc) hc i) j
              · rw [eq_bot_iff]
                intro y hy
                rcases hy with ⟨hyI, hyspan⟩
                change y ∈ Submodule.span (ZMod 2) (Set.range (Fin.snoc g x)) at hyspan
                rw [Submodule.mem_span_range_iff_exists_fun] at hyspan
                rcases hyspan with ⟨c, hc⟩
                rw [Fin.sum_univ_castSucc] at hc
                simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
                have hlast0 : c (Fin.last k) = 0 := by
                  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
                    fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]
                  have hz2 := hz2 (c (Fin.last k))
                  rcases hz2 with h0 | h1
                  · exact h0
                  · exfalso; apply hxnot
                    rw [h1, one_smul] at hc
                    have hx_eq : x = y + ∑ i : Fin k, c i.castSucc • g i := by
                      ext idx
                      have h : (∑ i : Fin k, c i.castSucc • g i) idx + x idx = y idx :=
                        congrFun hc idx
                      have hs : (∑ i : Fin k, c i.castSucc • g i) idx +
                          (∑ i : Fin k, c i.castSucc • g i) idx = 0 := CharTwo.add_self_eq_zero _
                      calc x idx = (∑ i : Fin k, c i.castSucc • g i) idx +
                              (∑ i : Fin k, c i.castSucc • g i) idx + x idx := by rw [hs, zero_add]
                        _ = (∑ i : Fin k, c i.castSucc • g i) idx + x idx +
                              (∑ i : Fin k, c i.castSucc • g i) idx := by ring
                        _ = y idx + (∑ i : Fin k, c i.castSucc • g i) idx := by rw [h]
                    rw [hx_eq]
                    exact Submodule.add_mem _ (Submodule.mem_sup_left hyI)
                      (Submodule.mem_sup_right (Submodule.sum_mem _ fun i _ =>
                        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
                rw [hlast0, zero_smul, add_zero] at hc
                have hyG : y ∈ Submodule.span (ZMod 2) (Set.range g) := by
                  rw [← hc]
                  exact Submodule.sum_mem _ fun i _ =>
                    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
                have : y ∈ I ⊓ Submodule.span (ZMod 2) (Set.range g) := ⟨hyI, hyG⟩
                rwa [hginf] at this
              · apply Sigma.ext
                · funext i; simp
                · simp
          rw [hbij, Nat.cast_sum]
          have hconst : ∀ g ∈ E_k,
              (#(Finset.univ.filter (fun x : Vec (2 * m) =>
                x ∈ A ∧ x ∉ I ⊔ Submodule.span (ZMod 2) (Set.range g))) : ℝ) =
                (2 : ℝ) ^ m - (2 : ℝ) ^ (r + k) := by
            intro g hg
            rcases (mem_filter.mp hg).2 with ⟨hgA, hgli, hginf⟩
            set W := I ⊔ Submodule.span (ZMod 2) (Set.range g)
            have hWA : W ≤ A :=
              sup_le hI_le_A (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hgA j))
            have hdimW : Module.finrank (ZMod 2) W = r + k := by
              have hmod := Submodule.finrank_sup_add_finrank_inf_eq I
                (Submodule.span (ZMod 2) (Set.range g))
              rw [hginf, finrank_bot, add_zero, hdimI, finrank_span_eq_card hgli,
                Fintype.card_fin] at hmod
              exact hmod
            have hsdiff : Finset.univ.filter (fun x : Vec (2 * m) => x ∈ A ∧ x ∉ W) =
                Finset.univ.filter (· ∈ A) \ Finset.univ.filter (· ∈ W) := by
              ext x; simp
            have hsub : Finset.univ.filter (· ∈ W) ⊆ Finset.univ.filter (· ∈ A) := by
              intro x hx; exact mem_filter.mpr ⟨mem_univ _, hWA (mem_filter.mp hx).2⟩
            rw [hsdiff, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub),
              card_filter_mem_subspaceZ2 A, card_filter_mem_subspaceZ2 W, hAm, hdimW]
            push_cast; rfl
          rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
      -- Inject `B_I × E_{m-r}` into `GoodTuples.filter (span = A)`
      set E_mr : Finset (Fin (m - r) → Vec (2 * m)) :=
        Finset.univ.filter (fun u₂ =>
          (∀ j, u₂ j ∈ A) ∧ LinearIndependent (ZMod 2) u₂ ∧
          I ⊓ Submodule.span (ZMod 2) (Set.range u₂) = ⊥)
      let concat : (Fin r → Vec (2 * m)) × (Fin (m - r) → Vec (2 * m)) → (Fin m → Vec (2 * m)) :=
        fun p i => if h : i.1 < r then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - r, by omega⟩
      have hinj : Set.InjOn concat ((B_I ×ˢ E_mr : Finset _) : Set _) := by
        rintro ⟨u₁, u₂⟩ _ ⟨v₁, v₂⟩ _ h
        ext i
        · have hi := congrFun h ⟨i.1, lt_of_lt_of_le i.2 hrm⟩
          simp only [concat, i.2, ↓reduceDIte] at hi; exact congrFun hi _
        · have hi := congrFun h ⟨r + i.1, by omega⟩
          have hnot : ¬ (r + i.1 < r) := by omega
          simp only [concat, hnot, ↓reduceDIte, Nat.add_sub_cancel_left] at hi
          exact congrFun hi _
      have hmaps : Set.MapsTo concat ((B_I ×ˢ E_mr : Finset _) : Set _)
          (GoodTuples.filter (fun u => Submodule.span (ZMod 2) (Set.range u) = A) : Set _) := by
        rintro ⟨u₁, u₂⟩ hp
        rcases mem_product.mp hp with ⟨hu₁, hu₂⟩
        rcases (mem_filter.mp hu₁).2 with ⟨hu₁I, hli₁⟩
        rcases (mem_filter.mp hu₂).2 with ⟨hu₂A, hli₂, hinf₂⟩
        have hli : LinearIndependent (ZMod 2) (concat (u₁, u₂)) := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have hsplit : ∑ i : Fin m, c i • concat (u₁, u₂) i =
              (∑ j : Fin r, c ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ • u₁ j) +
              (∑ j : Fin (m - r), c ⟨r + j.1, by omega⟩ • u₂ j) := by
            let s1 : Finset (Fin m) := Finset.univ.filter (fun i => i.1 < r)
            let s2 : Finset (Fin m) := Finset.univ.filter (fun i => ¬ i.1 < r)
            rw [← sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.1 < r)]
            congr 1
            · refine Finset.sum_bij (fun i hi => ⟨i.1, (mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact mem_univ _
              · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)
              · intro j _; exact ⟨⟨j.1, lt_of_lt_of_le j.2 hrm⟩, mem_filter.mpr ⟨mem_univ _, j.2⟩,
                rfl⟩
              · intro i hi; simp [concat, (mem_filter.mp hi).2]
            · refine Finset.sum_bij (fun i hi => ⟨i.1 - r, by have := (mem_filter.mp hi).2; omega⟩)
                ?_ ?_ ?_ ?_
              · intro _ _; exact mem_univ _
              · intro i₁ hi₁ i₂ hi₂ h
                have h1 := (mem_filter.mp hi₁).2; have h2 := (mem_filter.mp hi₂).2
                have hv := congrArg (Fin.val : Fin (m - r) → ℕ) h
                dsimp only at hv; exact Fin.ext (by omega)
              · intro j _
                exact ⟨⟨r + j.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩,
                  Fin.ext (by simp)⟩
              · intro i hi
                have hnot := (mem_filter.mp hi).2
                have heq : (⟨r + (i.1 - r), by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
                simp [concat, hnot, heq]
          rw [hsplit] at hc
          set y₁ := ∑ j : Fin r, c ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ • u₁ j
          set y₂ := ∑ j : Fin (m - r), c ⟨r + j.1, by omega⟩ • u₂ j
          have hy12 : y₁ = y₂ := by
            ext idx; exact CharTwo.add_eq_zero.mp (congrFun hc idx)
          have hy₁I : y₁ ∈ I := Submodule.sum_mem I fun j _ => Submodule.smul_mem I _ (hu₁I j)
          have hy₂S : y₂ ∈ Submodule.span (ZMod 2) (Set.range u₂) :=
            Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
          have hy₁0 : y₁ = 0 := by
            have : y₁ ∈ I ⊓ Submodule.span (ZMod 2) (Set.range u₂) := ⟨hy₁I, hy12 ▸ hy₂S⟩
            rwa [hinf₂, Submodule.mem_bot] at this
          have hy₂0 : y₂ = 0 := hy12.symm.trans hy₁0
          have hc₁ := Fintype.linearIndependent_iff.mp hli₁ _ hy₁0
          have hc₂ := Fintype.linearIndependent_iff.mp hli₂ _ hy₂0
          intro i
          by_cases hi : i.1 < r
          · exact hc₁ ⟨i.1, hi⟩
          · have heq : (⟨r + (i.1 - r), by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
            simpa [heq] using hc₂ ⟨i.1 - r, by omega⟩
        have hmemA : ∀ i : Fin m, concat (u₁, u₂) i ∈ A := fun i => by
          dsimp only [concat]
          split_ifs with hi
          · exact hI_le_A (hu₁I ⟨i.1, hi⟩)
          · exact hu₂A ⟨i.1 - r, by omega⟩
        have hspanA : Submodule.span (ZMod 2) (Set.range (concat (u₁, u₂))) = A :=
          Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hmemA i))
            (by rw [finrank_span_eq_card hli, Fintype.card_fin, hAm])
        have horth : ∀ i j : Fin m, i.1 < r →
          dotProduct (concat (u₁, u₂) i) (concat (u₁, u₂) j) = 0 := by
          intro i j hi
          have hiI : concat (u₁, u₂) i ∈ orthComplement A := by
            simp only [concat, hi, ↓reduceDIte]
            exact hI_le_Ap (hu₁I ⟨i.1, hi⟩)
          exact mem_orthComplement_iff.mp hiI (concat (u₁, u₂) j) (hmemA j)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hli, horth⟩, hspanA⟩
      have hcard_le : #(B_I ×ˢ E_mr) ≤
          #(GoodTuples.filter (fun u => Submodule.span (ZMod 2) (Set.range u) = A)) :=
        Finset.card_le_card_of_injOn concat hmaps hinj
      have hEmr_lb : (2 : ℝ) ^ (m * (m - r)) / 4 ≤ (#E_mr : ℝ) := by
        rw [hcard_ext (m - r) le_rfl]
        have hshift : ∏ j ∈ Finset.range (m - r), ((2 : ℝ) ^ m - (2 : ℝ) ^ (r + j)) =
            (2 : ℝ) ^ (r * (m - r)) * ∏ j ∈ Finset.range (m - r), ((2 : ℝ) ^ (m - r) -
              (2 : ℝ) ^ j) := by
          have hp : (2 : ℝ) ^ (r * (m - r)) = ∏ _j ∈ Finset.range (m - r), (2 : ℝ) ^ r := by
            rw [prod_const, card_range, ← pow_mul]
          rw [hp, ← prod_mul_distrib]
          refine prod_congr rfl fun j _ => ?_
          rw [mul_sub, ← pow_add, ← pow_add, Nat.add_sub_of_le hrm]
        rw [hshift]
        have hsub := prod_two_pow_sub_ge (m := m - r) (k := m - r) le_rfl
        calc (2 : ℝ) ^ (m * (m - r)) / 4
            = (2 : ℝ) ^ (r * (m - r)) * ((2 : ℝ) ^ ((m - r) * (m - r)) / 4) := by
              rw [show m * (m - r) = r * (m - r) + (m - r) * (m - r) by
                have := Nat.add_sub_of_le hrm; nlinarith]
              rw [pow_add]; ring
          _ ≤ (2 : ℝ) ^ (r * (m - r)) *
                ∏ j ∈ Finset.range (m - r), ((2 : ℝ) ^ (m - r) - (2 : ℝ) ^ j) :=
              mul_le_mul_of_nonneg_left hsub (by positivity)
      have hBI_lb : (2 : ℝ) ^ (r * r) / 4 ≤ (#B_I : ℝ) := by
        rw [hcard_BI]; exact prod_two_pow_sub_ge le_rfl
      calc (2 : ℝ) ^ (r * r) / 4 * ((2 : ℝ) ^ (m * (m - r)) / 4)
          ≤ (#B_I : ℝ) * (#E_mr : ℝ) :=
            mul_le_mul hBI_lb hEmr_lb (by positivity) (Nat.cast_nonneg _)
        _ = (#(B_I ×ˢ E_mr) : ℝ) := by rw [card_product, Nat.cast_mul]
        _ ≤ (#(GoodTuples.filter (fun u => Submodule.span (ZMod 2) (Set.range u) = A)) : ℝ) := by
            exact_mod_cast hcard_le
    calc (#Bad : ℝ) * ((2 : ℝ) ^ (r * r) / 4 * ((2 : ℝ) ^ (m * (m - r)) / 4))
        = ∑ _A ∈ Bad, ((2 : ℝ) ^ (r * r) / 4 * ((2 : ℝ) ^ (m * (m - r)) / 4)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ A ∈ Bad, (#(GoodTuples.filter (fun u => Submodule.span (ZMod 2) (Set.range u) =
        A)) : ℝ) :=
          sum_le_sum hfib
      _ = (#(Bad.biUnion fun A =>
            GoodTuples.filter (fun u => Submodule.span (ZMod 2) (Set.range u) = A)) : ℝ) := by
          rw [Finset.card_biUnion]
          · rw [Nat.cast_sum]
          · intro A₁ _ A₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_filter]
            intro u _ h1 h2; exact hne (h1.symm.trans h2)
      _ ≤ (#GoodTuples : ℝ) := by
          exact_mod_cast card_le_card
            (Finset.biUnion_subset.mpr fun A _ => Finset.filter_subset _ _)
  -- Step C: Upper bound `#GoodTuples` sequentially:
  -- First `r` vectors (each orthogonal to previous ones): `≤ ∏_{i=0}^{r-1} 2^(2m - i) = 2^(2mr -
  -- r(r-1)/2)`.
  -- Last `m - r` vectors (each in `I⊥` of dim `2m - r`): `≤ 2^((2m - r) * (m - r))`.
  have hGood_ub : (#GoodTuples : ℝ) ≤
      (2 : ℝ) ^ (2 * m * r - r * (r - 1) / 2) * (2 : ℝ) ^ ((2 * m - r) * (m - r)) := by
    let S_iso : Finset (Fin r → Vec (2 * m)) :=
      Finset.univ.filter (fun u₁ =>
        LinearIndependent (ZMod 2) u₁ ∧
        ∀ i j : Fin r, dotProduct (u₁ i) (u₁ j) = 0)
    have hcard_Siso : ∀ k : ℕ, k ≤ m →
        (#(Finset.univ.filter (fun u₁ : Fin k → Vec (2 * m) =>
          LinearIndependent (ZMod 2) u₁ ∧
          ∀ i j : Fin k, dotProduct (u₁ i) (u₁ j) = 0)) : ℝ) ≤
          (2 : ℝ) ^ (2 * m * k - k * (k - 1) / 2) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ihk =>
        set Prev : Finset (Fin k → Vec (2 * m)) :=
          Finset.univ.filter (fun g =>
            LinearIndependent (ZMod 2) g ∧ ∀ i j : Fin k, dotProduct (g i) (g j) = 0)
        have hle : #(Finset.univ.filter (fun u₁ : Fin (k + 1) → Vec (2 * m) =>
              LinearIndependent (ZMod 2) u₁ ∧ ∀ i j : Fin (k + 1), dotProduct (u₁ i) (u₁ j) = 0)) ≤
            ∑ g ∈ Prev, #(Finset.univ.filter (fun x : Vec (2 * m) =>
              x ∈ orthComplement (Submodule.span (ZMod 2) (Set.range g)))) := by
          rw [← Finset.card_sigma]
          refine Finset.card_le_card_of_injOn (fun u => ⟨fun i => u i.castSucc,
            u (Fin.last k)⟩) ?_ ?_
          · intro u hu
            rcases (mem_filter.mp hu).2 with ⟨hli, horth⟩
            refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,
              hli.comp Fin.castSucc (Fin.castSucc_injective _),
              fun i j => horth i.castSucc j.castSucc⟩,
              mem_filter.mpr ⟨mem_univ _, mem_orthComplement_iff.mpr fun a ha => ?_⟩⟩
            refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
            · rintro _ ⟨i, rfl⟩; exact horth (Fin.last k) i.castSucc
            · exact dotProduct_zero _
            · intro a b _ _ ha hb; rw [dotProduct_add, ha, hb, add_zero]
            · intro c a _ ha; rw [dotProduct_smul, ha, smul_eq_mul, mul_zero]
          · intro u₁ _ u₂ _ h
            have h1 := congrArg Sigma.fst h
            have h2 : u₁ (Fin.last k) = u₂ (Fin.last k) := by
              simpa using eq_of_heq (Sigma.mk.inj h).2
            ext i
            refine Fin.lastCases (congrFun h2 _) (fun j => congrFun (congrFun h1 j) _) i
        have hcard_orth : ∀ g ∈ Prev,
            (#(Finset.univ.filter (fun x : Vec (2 * m) =>
              x ∈ orthComplement (Submodule.span (ZMod 2) (Set.range g)))) : ℝ) =
              (2 : ℝ) ^ (2 * m - k) := by
          intro g hg
          rw [card_filter_mem_subspaceZ2, finrank_orthComplement,
            finrank_span_eq_card (mem_filter.mp hg).2.1, Fintype.card_fin]
          norm_cast
        set Cur := Finset.univ.filter (fun u₁ : Fin (k + 1) → Vec (2 * m) =>
          LinearIndependent (ZMod 2) u₁ ∧ ∀ i j : Fin (k + 1), dotProduct (u₁ i) (u₁ j) = 0)
        have hstep1 : (#Cur : ℝ) ≤ (#Prev : ℝ) * (2 : ℝ) ^ (2 * m - k) := by
          calc (#Cur : ℝ)
              ≤ (∑ g ∈ Prev, (#(Finset.univ.filter (fun x : Vec (2 * m) =>
                  x ∈ orthComplement (Submodule.span (ZMod 2) (Set.range g)))) : ℝ)) := by
                exact_mod_cast hle
            _ = (#Prev : ℝ) * (2 : ℝ) ^ (2 * m - k) := by
                rw [sum_congr rfl hcard_orth, sum_const, nsmul_eq_mul]
        calc (#Cur : ℝ) ≤ (#Prev : ℝ) * (2 : ℝ) ^ (2 * m - k) := hstep1
          _ ≤ (2 : ℝ) ^ (2 * m * k - k * (k - 1) / 2) * (2 : ℝ) ^ (2 * m - k) :=
              mul_le_mul_of_nonneg_right (ihk (Nat.le_of_succ_le hk)) (by positivity)
          _ = (2 : ℝ) ^ (2 * m * (k + 1) - (k + 1) * k / 2) := by
              rw [← pow_add]
              congr 1
              have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
                cases k with
                | zero => simp
                | succ j =>
                  have h1 : (j + 2) * (j + 1) = (j + 1) * j + 2 * (j + 1) := by ring
                  rw [h1, Nat.add_mul_div_left _ _ (by omega)]; simp
              have hle1 : k * (k - 1) / 2 ≤ 2 * m * k := by
                have hkk : k * (k - 1) ≤ 2 * (2 * m * k) := by
                  calc k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
                    _ ≤ m * k := Nat.mul_le_mul_right k (by omega)
                    _ ≤ 2 * (2 * m * k) := by rw [mul_assoc]; omega
                omega
              have hle2 : k ≤ 2 * m := by omega
              have hm1 : 2 * m * (k + 1) = 2 * m * k + 2 * m := by ring
              rw [hm1, htri]
              omega
    have hgood_split : #GoodTuples ≤
        ∑ u₁ ∈ S_iso, #(Finset.univ.filter (fun u₂ : Fin (m - r) → Vec (2 * m) =>
          ∀ j, u₂ j ∈ orthComplement (Submodule.span (ZMod 2) (Set.range u₁)))) := by
      rw [← Finset.card_sigma]
      refine Finset.card_le_card_of_injOn
        (fun u => ⟨fun i : Fin r => u ⟨i.1, lt_of_lt_of_le i.2 hrm⟩,
          fun j : Fin (m - r) => u ⟨r + j.1, by omega⟩⟩) ?_ ?_
      · intro u hu
        rcases (mem_filter.mp hu).2 with ⟨hli, horth⟩
        refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,
          hli.comp (fun i : Fin r => ⟨i.1, lt_of_lt_of_le i.2 hrm⟩)
            (fun i₁ i₂ h => Fin.ext (by simpa using congrArg Fin.val h)),
          fun i j => horth ⟨i.1, lt_of_lt_of_le i.2 hrm⟩ ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ i.2⟩,
          mem_filter.mpr ⟨mem_univ _, fun j => mem_orthComplement_iff.mpr fun a ha => ?_⟩⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
        · rintro _ ⟨i, rfl⟩
          rw [dotProduct_comm]
          exact horth ⟨i.1, lt_of_lt_of_le i.2 hrm⟩ ⟨r + j.1, by omega⟩ i.2
        · exact dotProduct_zero _
        · intro a b _ _ ha hb; rw [dotProduct_add, ha, hb, add_zero]
        · intro c a _ ha; rw [dotProduct_smul, ha, smul_eq_mul, mul_zero]
      · intro u₁ _ u₂ _ h
        have h1 := congrArg Sigma.fst h
        have h2 : (fun j : Fin (m - r) => u₁ ⟨r + j.1, by omega⟩) =
            (fun j : Fin (m - r) => u₂ ⟨r + j.1, by omega⟩) := by
          simpa using eq_of_heq (Sigma.mk.inj h).2
        ext i
        by_cases hi : i.1 < r
        · exact congrFun (congrFun h1 ⟨i.1, hi⟩) _
        · have heq : (⟨r + (i.1 - r), by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
          have := congrFun (congrFun h2 ⟨i.1 - r, by omega⟩)
          simpa [heq] using this _
    have hcard_u2 : ∀ u₁ ∈ S_iso,
        (#(Finset.univ.filter (fun u₂ : Fin (m - r) → Vec (2 * m) =>
          ∀ j, u₂ j ∈ orthComplement (Submodule.span (ZMod 2) (Set.range u₁)))) : ℝ) =
          (2 : ℝ) ^ ((2 * m - r) * (m - r)) := by
      intro u₁ hu₁
      set U := orthComplement (Submodule.span (ZMod 2) (Set.range u₁))
      have hcard_pi : #(Finset.univ.filter (fun u₂ : Fin (m - r) → Vec (2 * m) =>
          ∀ j, u₂ j ∈ U)) = (#(Finset.univ.filter (· ∈ U))) ^ (m - r) := by
        have hpi : Finset.univ.filter (fun u₂ : Fin (m - r) → Vec (2 * m) => ∀ j, u₂ j ∈ U) =
            Fintype.piFinset (fun _ : Fin (m - r) => Finset.univ.filter (· ∈ U)) := by
          ext u₂; simp [Fintype.mem_piFinset]
        rw [hpi, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      rw [hcard_pi, card_filter_mem_subspaceZ2 U, finrank_orthComplement,
        finrank_span_eq_card (mem_filter.mp hu₁).2.1, Fintype.card_fin, ← pow_mul]
      norm_cast
    calc (#GoodTuples : ℝ)
        ≤ ∑ u₁ ∈ S_iso, (#(Finset.univ.filter (fun u₂ : Fin (m - r) → Vec (2 * m) =>
            ∀ j, u₂ j ∈ orthComplement (Submodule.span (ZMod 2) (Set.range u₁)))) : ℝ) := by
          exact_mod_cast hgood_split
      _ = (#S_iso : ℝ) * (2 : ℝ) ^ ((2 * m - r) * (m - r)) := by
          rw [sum_congr rfl hcard_u2, sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (2 * m * r - r * (r - 1) / 2) * (2 : ℝ) ^ ((2 * m - r) * (m - r)) :=
          mul_le_mul_of_nonneg_right (hcard_Siso r hrm) (by positivity)
  -- Step D: Combine Steps A, B, C!
  have hSm_pos : (0 : ℝ) < (#Sm : ℝ) := lt_of_lt_of_le (by positivity) hSm_lb
  have hBad_ub : (#Bad : ℝ) ≤ 16 * (2 : ℝ) ^ (m * m) * (2 : ℝ)⁻¹ ^ (r * (r - 1) / 2) := by
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (r * r) / 4 * ((2 : ℝ) ^ (m * (m - r)) / 4) := by positivity
    have hcomb := hBad_mul_le.trans hGood_ub
    have hexp_eq :
        (2 : ℝ) ^ (2 * m * r - r * (r - 1) / 2) * (2 : ℝ) ^ ((2 * m - r) * (m - r)) =
        (2 : ℝ) ^ (r * r) * (2 : ℝ) ^ (m * (m - r)) * (2 : ℝ) ^ (m * m) *
          (2 : ℝ)⁻¹ ^ (r * (r - 1) / 2) := by
      have htri_le : r * (r - 1) / 2 ≤ 2 * m * r := by
        have hrr : r * (r - 1) ≤ 2 * (2 * m * r) := by
          calc r * (r - 1) ≤ r * r := Nat.mul_le_mul_left r (Nat.sub_le r 1)
            _ ≤ m * r := Nat.mul_le_mul_right r hrm
            _ ≤ 2 * (2 * m * r) := by rw [mul_assoc]; omega
        omega
      have hsum_exp : (2 * m * r - r * (r - 1) / 2) + (2 * m - r) * (m - r) + r * (r - 1) / 2 =
          r * r + m * (m - r) + m * m := by
        rw [add_right_comm, Nat.sub_add_cancel htri_le]
        have hr2m : r ≤ 2 * m := by omega
        have h1 : 2 * m * r + (2 * m - r) * (m - r) + r * (m - r) =
            2 * m * r + 2 * m * (m - r) := by
          rw [add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hr2m]
        have h2 : 2 * m * r + 2 * m * (m - r) = 2 * m * m := by
          rw [← Nat.mul_add, Nat.add_sub_cancel' hrm]
        have h3 : (r * r + m * (m - r) + m * m) + r * (m - r) = 2 * m * m := by
          have h4 : m * (m - r) + r * (m - r) = (m + r) * (m - r) := (Nat.add_mul m r (m - r)).symm
          have h5 : r * r + r * (m - r) = r * m := by
            rw [← Nat.mul_add, Nat.add_sub_cancel' hrm]
          have h6 : m * (m - r) + m * r = m * m := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hrm]
          have h7 : r * m = m * r := Nat.mul_comm r m
          have h8 : 2 * m * m = 2 * (m * m) := by ring
          omega
        omega
      have hpos_tri : (2 : ℝ) ^ (r * (r - 1) / 2) ≠ 0 := by positivity
      rw [inv_pow]
      apply mul_right_cancel₀ hpos_tri
      calc (2 : ℝ) ^ (2 * m * r - r * (r - 1) / 2) * (2 : ℝ) ^ ((2 * m - r) * (m - r)) *
              (2 : ℝ) ^ (r * (r - 1) / 2)
          = (2 : ℝ) ^ ((2 * m * r - r * (r - 1) / 2) + (2 * m - r) * (m - r) +
              r * (r - 1) / 2) := by rw [pow_add, pow_add]
        _ = (2 : ℝ) ^ (r * r + m * (m - r) + m * m) := by rw [hsum_exp]
        _ = (2 : ℝ) ^ (r * r) * (2 : ℝ) ^ (m * (m - r)) * (2 : ℝ) ^ (m * m) * 1 := by
            rw [pow_add, pow_add, mul_one]
        _ = (2 : ℝ) ^ (r * r) * (2 : ℝ) ^ (m * (m - r)) * (2 : ℝ) ^ (m * m) *
              (((2 : ℝ) ^ (r * (r - 1) / 2))⁻¹ * (2 : ℝ) ^ (r * (r - 1) / 2)) := by
            rw [inv_mul_cancel₀ hpos_tri]
        _ = (2 : ℝ) ^ (r * r) * (2 : ℝ) ^ (m * (m - r)) * (2 : ℝ) ^ (m * m) *
              ((2 : ℝ) ^ (r * (r - 1) / 2))⁻¹ * (2 : ℝ) ^ (r * (r - 1) / 2) := by ring
    rw [hexp_eq] at hcomb
    have hfactor : (#Bad : ℝ) * ((2 : ℝ) ^ (r * r) * (2 : ℝ) ^ (m * (m - r))) ≤
        (16 * (2 : ℝ) ^ (m * m) * (2 : ℝ)⁻¹ ^ (r * (r - 1) / 2)) *
          ((2 : ℝ) ^ (r * r) * (2 : ℝ) ^ (m * (m - r))) := by
      linarith
    exact le_of_mul_le_mul_right hfactor (by positivity)
  calc (#Bad : ℝ) / (#Sm : ℝ)
      ≤ (16 * (2 : ℝ) ^ (m * m) * (2 : ℝ)⁻¹ ^ (r * (r - 1) / 2)) / ((2 : ℝ) ^ (m * m) / 4) :=
        div_le_div₀ (by positivity) hBad_ub (by positivity) hSm_lb
    _ = 64 * (2 : ℝ)⁻¹ ^ (r * (r - 1) / 2) := by
        have hne : (2 : ℝ) ^ (m * m) ≠ 0 := by positivity
        field_simp
        ring


end Papers.arxiv_2110_09733
