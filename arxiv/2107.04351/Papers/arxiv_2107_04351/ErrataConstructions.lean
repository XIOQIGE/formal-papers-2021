module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank den Hollander, Maarten Markering,
   "Breaking of ensemble equivalence for dense random graphs under a single constraint",
   arXiv:2107.04351, https://arxiv.org/abs/2107.04351, DOI:
   https://doi.org/10.1017/jpr.2022.127. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_04351.Ensembles
public import Papers.arxiv_2107_04351.PhaseCurve

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Combinatorics.DenseGraphLimits.Graphon.OfMatrix
import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Finite
import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.SmallGraphs

/-!
# Explicit Counterexample Constructions for Replica Symmetry and Microcanonical Regularity

Self-contained genuine-carrier graphon and finite-graph constructions backing two sharp
discrepancies in `arXiv:2107.04351`, all proved under standard Lean axioms:

1. **Planted half-clique graphon on `Fin 2`** for `K_8` (`k = 28` edges, `d = 7` max degree):
   a non-constant graphon whose `K_8`-density lies strictly inside `(t_1(28), t_1(7)) ⊂
   (t_1(28), t_2(28))` and whose graphon entropy is strictly below `J_28(T)`.
2. **Prime-count graph sequence for `K_2 ⊕g K_3`** (`k = 4` edges, `d = 2` max degree) at target
   density `T = 32 / 243`: an explicit graphical sequence `T_n → 32 / 243` whose microcanonical
   support forces unique prime edge and triangle counts `(p_n, q_n)`, driving
   `(1 / n^2) * log |M_n|` to `0` and keeping every microcanonical graph bounded away from the
   constant graphon `T ^ (1/4)`.

## Main declarations

- `plantedHalfCliqueMatrix`, `plantedHalfCliqueGraphon`, `erratum2Density`,
  `erratum2Density_ge`, `erratum2Density_lt`, `erratum2Density_mem_paper_rs_interval`,
  `graphonEntropy_plantedHalfClique`, `graphonEntropy_plantedHalfClique_lt_const`,
  `erratum2_not_replicaSymmetric`
- `erratum4Graph`, `erratum4Target`, `erratum4Graph_edgeCard`, `erratum4Graph_maxDegree`,
  `homDensityFin_erratum4Graph`, `exists_prime_le_asymptotic`, `exists_prime_ge_asymptotic`,
  `erratum4Q`, `erratum4P`, `primeCountGraph`, `erratum4Seq`, `erratum4Seq_graphical`,
  `tendsto_erratum4Seq`, `erratum4_prime_rigidity`, `erratum4_graphon_entropy_zero`,
  `tendsto_erratum4_microcanonical_log_card`, `erratum4_microcanonical_bounded_away`
-/

public section

namespace Papers.arxiv_2107_04351

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.DenseGraphLimits
open scoped ENNReal NNReal Topology unitInterval

/-! ### Part A: Planted Half-Clique Counterexample for `K_8` -/

/-- Symmetric `2 × 2` block matrix with `b 0 0 = 1` and `b 0 1 = b 1 0 = b 1 1 = 1 / 2`. -/
noncomputable def plantedHalfCliqueMatrix (i j : Fin 2) : Set.Icc (0 : ℝ) 1 :=
  if i = 0 ∧ j = 0 then ⟨1, by norm_num, le_rfl⟩ else ⟨1 / 2, by norm_num, by norm_num⟩

/-- Definitional unfolding of `plantedHalfCliqueMatrix`. -/
theorem plantedHalfCliqueMatrix_def (i j : Fin 2) :
    plantedHalfCliqueMatrix i j =
      if i = 0 ∧ j = 0 then ⟨1, by norm_num, le_rfl⟩
      else ⟨1 / 2, by norm_num, by norm_num⟩ := by
  rfl

/-- Symmetry of `plantedHalfCliqueMatrix`. -/
theorem plantedHalfCliqueMatrix_symm (i j : Fin 2) :
    plantedHalfCliqueMatrix i j = plantedHalfCliqueMatrix j i := by
  fin_cases i <;> fin_cases j <;> rfl

private noncomputable def uniformFin2 : Measure (Fin 2) :=
  ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))

private local instance instIsProbUniformFin2 : IsProbabilityMeasure uniformFin2 :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

private theorem uniformFin2_singleton (a : Fin 2) : uniformFin2 {a} = (2 : ℝ≥0∞)⁻¹ := by
  have h := ProbabilityTheory.uniformOn_apply_finset (s := (Finset.univ : Finset (Fin 2)))
    (t := {a})
  simpa [uniformFin2, one_div] using h

private noncomputable def plantedHalfCliqueRaw : Graphon (Fin 2) uniformFin2 :=
  Graphon.ofMatrix uniformFin2 plantedHalfCliqueMatrix plantedHalfCliqueMatrix_symm

/-- The planted half-clique graphon in `GraphonSpaceI`. -/
noncomputable def plantedHalfCliqueGraphon : GraphonSpaceI :=
  toGraphonSpaceI (SeparationQuotient.mk plantedHalfCliqueRaw)

/-- The `K_8` homomorphism density of `plantedHalfCliqueGraphon`. -/
noncomputable def erratum2Density : ℝ :=
  homDensityOnSpace (⊤ : SimpleGraph (Fin 8)) plantedHalfCliqueGraphon

/-- Definitional unfolding of `erratum2Density`. -/
theorem erratum2Density_def :
    erratum2Density = homDensityOnSpace (⊤ : SimpleGraph (Fin 8)) plantedHalfCliqueGraphon := by
  rfl

private theorem erratum2Density_eq_sum :
    erratum2Density = (1 / 256 : ℝ) *
      ∑ x : Fin 8 → Fin 2,
        ∏ e ∈ (⊤ : SimpleGraph (Fin 8)).edgeFinset, edgeFactor plantedHalfCliqueRaw x e := by
  rw [erratum2Density_def, plantedHalfCliqueGraphon, homDensityOnSpace_toGraphonSpaceI,
    homDensityOnSpace_mk, homDensity_def, integral_fintype Integrable.of_finite]
  have hmeas : ∀ x : Fin 8 → Fin 2,
      (Measure.pi fun _ : Fin 8 ↦ uniformFin2).real {x} = 1 / 256 := fun x ↦ by
    rw [Measure.real, Measure.pi_singleton]
    simp only [uniformFin2_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
  simp only [smul_eq_mul, hmeas, ← Finset.mul_sum]

private theorem edgeFactor_plantedHalfClique_mk (x : Fin 8 → Fin 2) (u v : Fin 8) :
    edgeFactor plantedHalfCliqueRaw x s(u, v) = if x u = 0 ∧ x v = 0 then 1 else 1 / 2 := by
  rw [edgeFactor_mk, plantedHalfCliqueRaw, Graphon.ofMatrix_apply, plantedHalfCliqueMatrix_def]
  split_ifs <;> rfl

/-- Lower bound `1 / 256 ≤ erratum2Density` from the all-zeros assignment. -/
theorem erratum2Density_ge : (1 / 256 : ℝ) ≤ erratum2Density := by
  rw [erratum2Density_eq_sum]
  have hzero : ∏ e ∈ (⊤ : SimpleGraph (Fin 8)).edgeFinset,
      edgeFactor plantedHalfCliqueRaw (fun _ ↦ 0) e = 1 :=
    Finset.prod_eq_one fun e _ ↦ by
      induction e using Sym2.ind with | _ u v => rw [edgeFactor_plantedHalfClique_mk]; simp
  have h1 := Finset.single_le_sum (f := fun x : Fin 8 → Fin 2 ↦
      ∏ e ∈ (⊤ : SimpleGraph (Fin 8)).edgeFinset, edgeFactor plantedHalfCliqueRaw x e)
    (fun x _ ↦ homDensity_integrand_nonneg _ _ x) (Finset.mem_univ (fun _ ↦ 0))
  linarith

private theorem prod_edgeFactor_le_of_subset (x : Fin 8 → Fin 2) (S : Finset (Sym2 (Fin 8)))
    (hS : S ⊆ (⊤ : SimpleGraph (Fin 8)).edgeFinset)
    (hval : ∀ e ∈ S, edgeFactor plantedHalfCliqueRaw x e = 1 / 2) :
    ∏ e ∈ (⊤ : SimpleGraph (Fin 8)).edgeFinset, edgeFactor plantedHalfCliqueRaw x e ≤
      (1 / 2 : ℝ) ^ S.card := by
  rw [← Finset.prod_sdiff hS, Finset.prod_congr rfl hval, Finset.prod_const]
  have hle1 : ∏ e ∈ (⊤ : SimpleGraph (Fin 8)).edgeFinset \ S,
      edgeFactor plantedHalfCliqueRaw x e ≤ 1 :=
    Finset.prod_le_one₀ (fun e _ ↦ edgeFactor_nonneg _ _ _) fun e _ ↦ edgeFactor_le_one _ _ _
  nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) S.card]

private theorem sym2_mk_injOn (a : Fin 8) (s : Finset (Fin 8)) :
    Set.InjOn (fun v ↦ s(a, v)) (s : Set (Fin 8)) := fun _ _ _ _ huv ↦ by
  rcases Sym2.eq_iff.mp huv with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private theorem prod_edgeFactor_le_of_one (x : Fin 8 → Fin 2) {a : Fin 8} (ha : x a = 1) :
    ∏ e ∈ (⊤ : SimpleGraph (Fin 8)).edgeFinset, edgeFactor plantedHalfCliqueRaw x e ≤
      (1 / 2 : ℝ) ^ 7 := by
  let S : Finset (Sym2 (Fin 8)) := (Finset.univ.erase a).image fun v ↦ s(a, v)
  have hcard : S.card = 7 := by rw [Finset.card_image_of_injOn (sym2_mk_injOn a _)]; simp
  rw [← hcard]
  refine prod_edgeFactor_le_of_subset x S (fun e he ↦ ?_) (fun e he ↦ ?_)
  · rcases Finset.mem_image.mp he with ⟨v, hv, rfl⟩
    exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_erase.mp hv).1.symm
  · rcases Finset.mem_image.mp he with ⟨v, _, rfl⟩
    rw [edgeFactor_plantedHalfClique_mk, ha]; simp

private theorem prod_edgeFactor_le_of_two (x : Fin 8 → Fin 2) {a b : Fin 8}
    (hab : a ≠ b) (ha : x a = 1) (hb : x b = 1) :
    ∏ e ∈ (⊤ : SimpleGraph (Fin 8)).edgeFinset, edgeFactor plantedHalfCliqueRaw x e ≤
      (1 / 2 : ℝ) ^ 13 := by
  let Sa : Finset (Sym2 (Fin 8)) := (Finset.univ.erase a).image fun v ↦ s(a, v)
  let Sb : Finset (Sym2 (Fin 8)) := ((Finset.univ.erase b).erase a).image fun v ↦ s(b, v)
  have hdisj : Disjoint Sa Sb := Finset.disjoint_left.mpr fun e hea heb ↦ by
    rcases Finset.mem_image.mp hea with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp heb with ⟨v, hv, hEq⟩
    rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hab h1.symm
    · exact (Finset.mem_erase.mp hv).1 h2
  have hcard : (Sa ∪ Sb).card = 13 := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn (sym2_mk_injOn a _),
      Finset.card_image_of_injOn (sym2_mk_injOn b _)]
    simp [Finset.card_erase_of_mem, hab]
  rw [← hcard]
  refine prod_edgeFactor_le_of_subset x (Sa ∪ Sb) (fun e he ↦ ?_) (fun e he ↦ ?_)
  · rcases Finset.mem_union.mp he with hea | heb
    · rcases Finset.mem_image.mp hea with ⟨v, hv, rfl⟩
      exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_erase.mp hv).1.symm
    · rcases Finset.mem_image.mp heb with ⟨v, hv, rfl⟩
      exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1.symm
  · rcases Finset.mem_union.mp he with hea | heb
    · rcases Finset.mem_image.mp hea with ⟨v, _, rfl⟩
      rw [edgeFactor_plantedHalfClique_mk, ha]; simp
    · rcases Finset.mem_image.mp heb with ⟨v, _, rfl⟩
      rw [edgeFactor_plantedHalfClique_mk, hb]; simp

/-- Upper bound `erratum2Density < 1 / 128` by partitioning assignments by the number of `1`s. -/
theorem erratum2Density_lt : erratum2Density < (1 / 128 : ℝ) := by
  rw [erratum2Density_eq_sum]
  let f : (Fin 8 → Fin 2) → ℝ := fun x ↦
    ∏ e ∈ (⊤ : SimpleGraph (Fin 8)).edgeFinset, edgeFactor plantedHalfCliqueRaw x e
  let cnt : (Fin 8 → Fin 2) → ℕ := fun x ↦ (Finset.univ.filter (x · = 1)).card
  let S0 := Finset.univ.filter fun x ↦ cnt x = 0
  let S1 := Finset.univ.filter fun x ↦ cnt x = 1
  let S2 := Finset.univ.filter fun x ↦ 2 ≤ cnt x
  have huniv : ∑ x : Fin 8 → Fin 2, f x =
      (∑ x ∈ S0, f x) + (∑ x ∈ S1, f x) + (∑ x ∈ S2, f x) := by
    have hcov : S0 ∪ S1 ∪ S2 = Finset.univ := by
      ext x; simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; omega
    rw [← hcov, Finset.sum_union (Finset.disjoint_left.mpr fun x h01 h2 ↦ by
        simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter] at h01 h2; omega),
      Finset.sum_union (Finset.disjoint_left.mpr fun x h0 h1 ↦ by
        simp only [S0, S1, Finset.mem_filter] at h0 h1; omega)]
  have hfin2 : ∀ z : Fin 2, z ≠ 1 → z = 0 := fun z hz ↦ by
    have := z.2; ext; change z.1 = 0; have : z.1 ≠ 1 := fun h ↦ hz (Fin.ext h); omega
  have hS0_card : S0.card ≤ 1 := by
    refine (Finset.card_le_card (t := {fun _ ↦ 0}) fun x hx ↦ ?_).trans (by simp)
    simp only [S0, cnt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_zero] at hx
    rw [Finset.mem_singleton]; funext i
    exact hfin2 (x i) fun h1 ↦ Finset.notMem_empty i (hx ▸ Finset.mem_filter.mpr ⟨by simp, h1⟩)
  have hS1_card : S1.card ≤ 8 := by
    refine (Finset.card_le_card (t := Finset.univ.image
        (fun a : Fin 8 ↦ Function.update (fun _ : Fin 8 ↦ (0 : Fin 2)) a 1)) fun x hx ↦ ?_).trans
      (Finset.card_image_le.trans (by simp))
    simp only [S1, cnt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one] at hx
    rcases hx with ⟨a, ha⟩
    refine Finset.mem_image.mpr ⟨a, Finset.mem_univ a, funext fun i ↦ ?_⟩
    by_cases hia : i = a
    · subst hia
      have : i ∈ Finset.univ.filter (x · = 1) := by rw [ha]; simp
      simp [(Finset.mem_filter.mp this).2]
    · rw [Function.update_of_ne hia]
      exact (hfin2 (x i) fun h1 ↦ hia (Finset.mem_singleton.mp
        (ha ▸ Finset.mem_filter.mpr ⟨by simp, h1⟩))).symm
  have hsum0 : ∑ x ∈ S0, f x ≤ 1 :=
    (Finset.sum_le_sum fun x _ ↦ homDensity_integrand_le_one _ _ x).trans (by
      simpa using (by exact_mod_cast hS0_card : (S0.card : ℝ) ≤ 1))
  have hsum1 : ∑ x ∈ S1, f x ≤ 8 * (1 / 2 : ℝ) ^ 7 := by
    refine (Finset.sum_le_sum fun x hx ↦ ?_).trans (by
      rw [Finset.sum_const, nsmul_eq_mul]; gcongr; exact_mod_cast hS1_card)
    simp only [S1, cnt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one] at hx
    rcases hx with ⟨a, ha⟩
    have : a ∈ Finset.univ.filter (x · = 1) := by rw [ha]; simp
    exact prod_edgeFactor_le_of_one x (Finset.mem_filter.mp this).2
  have hsum2 : ∑ x ∈ S2, f x ≤ 256 * (1 / 2 : ℝ) ^ 13 := by
    refine (Finset.sum_le_sum fun x hx ↦ ?_).trans (by
      rw [Finset.sum_const, nsmul_eq_mul]; gcongr
      exact_mod_cast (Finset.card_le_univ S2).trans (by simp))
    simp only [S2, cnt, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter (x · = 1)).card) with
      ⟨a, ha, b, hb, hab⟩
    exact prod_edgeFactor_le_of_two x hab (Finset.mem_filter.mp ha).2
      (Finset.mem_filter.mp hb).2
  linarith [huniv,
    show (1 / 256 : ℝ) * (1 + 8 * (1 / 2 : ℝ) ^ 7 + 256 * (1 / 2 : ℝ) ^ 13) < 1 / 128 by norm_num]

/-- `erratum2Density` lies strictly inside `(t_1(28), t_1(7))`, with `t_1(7) < t_2(28)`. -/
theorem erratum2Density_mem_paper_rs_interval :
    tOne 28 < erratum2Density ∧ erratum2Density < tOne 7 ∧ tOne 7 < tTwo 28 := by
  have hk7 : kZero < 7 := lt_trans kZero_bounds.2 (by norm_num)
  have hk28 : kZero < 28 := lt_trans hk7 (by norm_num)
  have hq28 : qOne 28 < 3 / 5 := by
    have hlog32 : (2 / 5 : ℝ) < Real.log (3 / 2) := by
      have hexp : Real.exp 2 < (3 / 2 : ℝ) ^ (5 : ℕ) := by
        rw [show Real.exp 2 = (Real.exp 1) ^ (2 : ℕ) by rw [← Real.exp_nat_mul]; norm_num]
        calc (Real.exp 1) ^ (2 : ℕ) < (2.72 : ℝ) ^ (2 : ℕ) :=
              pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le
                (by norm_num)
          _ < (3 / 2 : ℝ) ^ (5 : ℕ) := by norm_num
      have h := Real.log_lt_log (Real.exp_pos 2) hexp
      rw [Real.log_exp, Real.log_pow] at h; push_cast at h; linarith
    have hw35 : wFun 28 (3 / 5) < 0 := by
      rw [wFun_def, show (1 : ℝ) - 3 / 5 = 2 / 5 by norm_num,
        show (3 / 5 : ℝ) / (2 / 5) = 3 / 2 by norm_num,
        show (1 : ℝ) / (2 / 5) = 5 / 2 by norm_num]
      nlinarith
    have ha1 : aOne 28 < 3 / 5 := by
      by_contra hle; push Not at hle
      rcases hle.eq_or_lt with heq | hlt
      · rw [heq, wFun_aOne hk28] at hw35; linarith
      · linarith [wFun_pos_of_lt_aOne hk28 ⟨by norm_num, hlt⟩]
    exact (qOne_qTwo_chain hk28).2.1.trans ha1
  have ht1_28 : tOne 28 < erratum2Density := by
    have h1 : tOne 28 < 1 / 256 := by
      rw [tOne_def]
      calc qOne 28 ^ (28 : ℝ) < (3 / 5 : ℝ) ^ (28 : ℝ) :=
            Real.rpow_lt_rpow (by linarith [(qOne_qTwo_chain hk28).1]) hq28 (by norm_num)
        _ = (3 / 5 : ℝ) ^ (28 : ℕ) := Real.rpow_natCast _ 28
        _ < 1 / 256 := by norm_num
    exact lt_of_lt_of_le h1 erratum2Density_ge
  have ht1_7 : erratum2Density < tOne 7 := by
    have h7 := (tOne_tTwo_chain hk7).1
    have hpow : (1 / 2 : ℝ) ^ (7 : ℝ) = 1 / 128 := by
      rw [show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    linarith [erratum2Density_lt]
  exact ⟨ht1_28, ht1_7,
    (tOne_tTwo_chain hk7).2.1.trans (strictMonoOn_tTwo hk7 hk28 (by norm_num))⟩

/-- Exact graphon entropy of the planted half-clique graphon: `I(W) = -(3 / 8) * log 2`. -/
theorem graphonEntropy_plantedHalfClique :
    graphonEntropy plantedHalfCliqueGraphon = -(3 / 8 : ℝ) * Real.log 2 := by
  rw [graphonEntropy_def, plantedHalfCliqueGraphon, graphonRateOnSpace_toGraphonSpaceI,
    graphonRateOnSpace_mk, graphonRate_def, integral_fintype Integrable.of_finite]
  have hmeas : ∀ z : Fin 2 × Fin 2, (uniformFin2.prod uniformFin2).real {z} = 1 / 4 := fun z ↦ by
    rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, uniformFin2_singleton,
      uniformFin2_singleton, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have hval : ∀ i j : Fin 2, plantedHalfCliqueRaw i j = if i = 0 ∧ j = 0 then 1 else 1 / 2 :=
    fun i j ↦ by
      rw [plantedHalfCliqueRaw, Graphon.ofMatrix_apply, plantedHalfCliqueMatrix_def]
      split_ifs <;> rfl
  have hrate : ∑ z : Fin 2 × Fin 2, (uniformFin2.prod uniformFin2).real {z} •
      bernoulliRate (1 / 2) (plantedHalfCliqueRaw z.1 z.2) = Real.log 2 / 8 := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [smul_eq_mul, hmeas, ← Finset.mul_sum, Fintype.sum_prod_type, Fin.sum_univ_two, hval,
      h10, true_and, false_and, ↓reduceIte, bernoulliRate_one_right,
      bernoulliRate_self (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1),
      show Real.log (1 / 2) = -Real.log 2 by rw [one_div, Real.log_inv]]
    ring
  rw [hrate]; ring

/-- The planted half-clique graphon has strictly smaller entropy than the constant graphon with
the same `K_8` density `erratum2Density`. -/
theorem graphonEntropy_plantedHalfClique_lt_const :
    graphonEntropy plantedHalfCliqueGraphon < jFun 28 erratum2Density := by
  have hT_pos : 0 < erratum2Density := lt_of_lt_of_le (by norm_num) erratum2Density_ge
  have hu_gt : (4 / 5 : ℝ) < erratum2Density ^ (1 / (28 : ℝ)) := by
    have hpow : (4 / 5 : ℝ) ^ (28 : ℝ) < erratum2Density := by
      calc (4 / 5 : ℝ) ^ (28 : ℝ) = (4 / 5 : ℝ) ^ (28 : ℕ) := Real.rpow_natCast _ 28
        _ < 1 / 256 := by norm_num
        _ ≤ erratum2Density := erratum2Density_ge
    have hr := Real.rpow_lt_rpow (Real.rpow_nonneg (by norm_num) _) hpow
      (by norm_num : (0 : ℝ) < 1 / 28)
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4 / 5),
      show (28 : ℝ) * (1 / 28) = 1 by norm_num, Real.rpow_one] at hr
  have hstep2 : bernoulliEntropy (4 / 5) < jFun 28 erratum2Density := by
    rw [jFun_def]
    exact strictMonoOn_bernoulliEntropy (by norm_num)
      ⟨by linarith, Real.rpow_le_one hT_pos.le (erratum2Density_lt.trans (by norm_num)).le
        (by norm_num)⟩ hu_gt
  have hstep1 : -(3 / 8 : ℝ) * Real.log 2 < bernoulliEntropy (4 / 5) := by
    rw [bernoulliEntropy_def, show (1 : ℝ) - 4 / 5 = 1 / 5 by norm_num,
      Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow,
      show (1 / 5 : ℝ) = (5 : ℝ)⁻¹ by norm_num, Real.log_inv]
    have hcmp : Real.log ((5 : ℝ) ^ (20 : ℕ)) < Real.log ((2 : ℝ) ^ (47 : ℕ)) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hcmp; push_cast at hcmp ⊢; linarith
  rw [graphonEntropy_plantedHalfClique]; exact hstep1.trans hstep2

/-- The constrained slice for `(K_8, erratum2Density)` is not replica symmetric. -/
theorem erratum2_not_replicaSymmetric :
    ∃ x ∈ constrainedGraphons (⊤ : SimpleGraph (Fin 8)) erratum2Density,
      graphonEntropy x < jFun 28 erratum2Density :=
  ⟨plantedHalfCliqueGraphon, (mem_constrainedGraphons _).mpr rfl,
    graphonEntropy_plantedHalfClique_lt_const⟩

/-! ### Part B: Prime-Count `K_2 ⊕g K_3` Sequence for Microcanonical Irregularity -/

/-- The disconnected 5-vertex test graph `K_2 ⊕g K_3` (`k = 4` edges, `d = 2` max degree). -/
abbrev erratum4Graph : SimpleGraph (Fin 2 ⊕ Fin 3) :=
  (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))

/-- Definitional unfolding of `erratum4Graph`. -/
theorem erratum4Graph_def :
    erratum4Graph = (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3)) := by
  rfl

/-- Target density `T = 32 / 243 = (4 / 9) * (8 / 27) ∈ ((1 / 2) ^ 4, 1)` for `K_2 ⊕g K_3`. -/
noncomputable def erratum4Target : ℝ := 32 / 243

/-- Definitional unfolding of `erratum4Target`. -/
theorem erratum4Target_def : erratum4Target = 32 / 243 := by
  rfl

/-- `erratum4Graph` has `4` edges. -/
theorem erratum4Graph_edgeCard : erratum4Graph.edgeFinset.card = 4 := by decide

/-- `erratum4Graph` has maximum degree `2`. -/
theorem erratum4Graph_maxDegree : erratum4Graph.maxDegree = 2 := by decide

/-- Exact finite-graph homomorphism density formula for `K_2 ⊕g K_3`. -/
theorem homDensityFin_erratum4Graph {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    homDensityFin erratum4Graph G =
      (12 * (#G.edgeFinset : ℝ) * (#(G.cliqueFinset 3) : ℝ)) / (n : ℝ) ^ 5 := by
  rw [← homDensity_finiteGraphGraphon erratum4Graph hn G, ← homDensityOnSpace_mk,
    homDensityOnSpace_sum, homDensityOnSpace_mk, homDensityOnSpace_mk,
    homDensity_finiteGraphGraphon _ hn G, homDensity_finiteGraphGraphon _ hn G,
    homDensityFin_top_fin_two, homDensityFin_top_fin_three]
  simp only [Fintype.card_fin]; ring

/-! #### Prime Asymptotics from the Prime Number Theorem -/

private theorem exists_prime_in_ratio {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ (1 + δ) * x := by
  set c : ℝ := 1 + δ
  have hc : 1 < c := by linarith
  have h1 := Nat.tendsto_primeCounting_floor_div_div_log
  have h2 : Tendsto (fun x : ℝ ↦
      (Nat.primeCounting ⌊c * x⌋₊ : ℝ) / (c * x / Real.log (c * x))) atTop (𝓝 1) :=
    h1.comp (tendsto_id.const_mul_atTop (by linarith))
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (c * x) / Real.log x) atTop (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ ↦ Real.log c / Real.log x + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
    rw [zero_add] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    rw [Real.log_mul (by linarith) (by linarith), add_div, div_self (Real.log_pos hx).ne']
  have hratio : Tendsto (fun x : ℝ ↦
      (Nat.primeCounting ⌊c * x⌋₊ : ℝ) / (Nat.primeCounting ⌊x⌋₊ : ℝ)) atTop (𝓝 c) := by
    have hlim : Tendsto (fun x : ℝ ↦
        ((Nat.primeCounting ⌊c * x⌋₊ : ℝ) / (c * x / Real.log (c * x))) /
          ((Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) *
          (c / (Real.log (c * x) / Real.log x))) atTop (𝓝 (1 / 1 * (c / 1))) :=
      (h2.div h1 one_ne_zero).mul (tendsto_const_nhds.div hlog one_ne_zero)
    rw [div_one, div_one, one_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ),
      h1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with x hx hpi
    have hpos : 0 < x / Real.log x := div_pos (by linarith) (Real.log_pos (by linarith))
    have hpi0 : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≠ 0 :=
      ((div_pos_iff_of_pos_right hpos).mp (lt_trans (by norm_num) hpi)).ne'
    have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlogcx : Real.log (c * x) ≠ 0 := (Real.log_pos (by nlinarith)).ne'
    field_simp [show x ≠ 0 by linarith, show c * x ≠ 0 by positivity, hlogx, hlogcx, hpi0]
  filter_upwards [eventually_gt_atTop (2 : ℝ),
    h1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hratio.eventually (Ioi_mem_nhds hc)] with x hx hpi hr
  have hpi_pos : 0 < (Nat.primeCounting ⌊x⌋₊ : ℝ) :=
    (div_pos_iff_of_pos_right (div_pos (by linarith) (Real.log_pos (by linarith)))).mp
      (lt_trans (by norm_num) hpi)
  have hlt_nat : Nat.primeCounting ⌊x⌋₊ < Nat.primeCounting ⌊c * x⌋₊ := by
    exact_mod_cast (one_lt_div hpi_pos).mp hr
  have hcard : 0 < ((Finset.Ioc ⌊x⌋₊ ⌊x + δ * x⌋₊).filter Nat.Prime).card := by
    rw [Nat.card_primes_Ioc_floor_eq_primeCounting_sub x (mul_nonneg hδ.le (by linarith)),
      show x + δ * x = c * x by dsimp only [c]; ring]
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard
  have hmem := (Nat.mem_primes_Ioc_floor_iff (by linarith) (mul_nonneg hδ.le (by linarith))).mp hp
  exact ⟨p, hmem.1, hmem.2.1, by linarith [hmem.2.2]⟩

/-- Largest prime at most `N` (defaulting to `2` when `N < 2`). -/
noncomputable def largestPrimeLe (N : ℕ) : ℕ :=
  if h : ((Finset.Icc 2 N).filter Nat.Prime).Nonempty then
    ((Finset.Icc 2 N).filter Nat.Prime).max' h else 2

/-- `largestPrimeLe N` is always prime. -/
theorem prime_largestPrimeLe (N : ℕ) : Nat.Prime (largestPrimeLe N) := by
  unfold largestPrimeLe; split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.max'_mem _ h)).2
  · exact Nat.prime_two

/-- Whenever `2 ≤ N`, `largestPrimeLe N ≤ N`. -/
theorem largestPrimeLe_le {N : ℕ} (hN : 2 ≤ N) : largestPrimeLe N ≤ N := by
  have hne : ((Finset.Icc 2 N).filter Nat.Prime).Nonempty :=
    ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, Nat.prime_two⟩⟩
  unfold largestPrimeLe; split_ifs
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1).2

/-- Maximality of `largestPrimeLe N` among primes at most `N`. -/
theorem le_largestPrimeLe {N p : ℕ} (hp : Nat.Prime p) (hpN : p ≤ N) : p ≤ largestPrimeLe N := by
  have hmem : p ∈ (Finset.Icc 2 N).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hpN⟩, hp⟩
  have hne : ((Finset.Icc 2 N).filter Nat.Prime).Nonempty := ⟨p, hmem⟩
  unfold largestPrimeLe; split_ifs
  exact Finset.le_max' _ p hmem

/-- Smallest prime at least `N`. -/
noncomputable def smallestPrimeGe (N : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes N)

/-- `smallestPrimeGe N` is always prime. -/
theorem prime_smallestPrimeGe (N : ℕ) : Nat.Prime (smallestPrimeGe N) :=
  (Nat.find_spec (Nat.exists_infinite_primes N)).2

/-- `N ≤ smallestPrimeGe N`. -/
theorem le_smallestPrimeGe (N : ℕ) : N ≤ smallestPrimeGe N :=
  (Nat.find_spec (Nat.exists_infinite_primes N)).1

/-- Minimality of `smallestPrimeGe N` among primes at least `N`. -/
theorem smallestPrimeGe_le {N p : ℕ} (hp : Nat.Prime p) (hNp : N ≤ p) : smallestPrimeGe N ≤ p :=
  Nat.find_min' (Nat.exists_infinite_primes N) ⟨hNp, hp⟩

/-- Asymptotic prime approximation from below: for `a n → +∞`,
`largestPrimeLe ⌊a n⌋₊ / a n → 1`. -/
theorem tendsto_largestPrimeLe_div {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun n ↦ (largestPrimeLe ⌊a n⌋₊ : ℝ) / a n) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set η : ℝ := min (ε / 2) (1 / 2)
  have hη : 0 < η := lt_min (half_pos hε) (by norm_num)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨N, hN⟩ := (((ha.const_mul_atTop (sub_pos.mpr hη1)).eventually
    (exists_prime_in_ratio (div_pos hη (sub_pos.mpr hη1)))).and
    (ha.eventually (eventually_ge_atTop (2 : ℝ)))).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨⟨p, hp, hlo, hhi⟩, ha2⟩
  have hhi' : (p : ℝ) ≤ a n := by
    have : (1 + η / (1 - η)) * ((1 - η) * a n) = a n := by
      field_simp [(sub_pos.mpr hη1).ne']; ring
    linarith
  have hlo_q : (1 - η) * a n < (largestPrimeLe ⌊a n⌋₊ : ℝ) :=
    lt_of_lt_of_le hlo (by exact_mod_cast le_largestPrimeLe hp (Nat.le_floor hhi'))
  have hhi_q : (largestPrimeLe ⌊a n⌋₊ : ℝ) ≤ a n :=
    le_trans (by exact_mod_cast largestPrimeLe_le (Nat.le_floor ha2)) (Nat.floor_le (by linarith))
  have ha_pos : 0 < a n := by linarith
  rw [Real.dist_eq, abs_lt]
  have h1 := (lt_div_iff₀ ha_pos).mpr hlo_q
  have h2 := (div_le_one ha_pos).mpr hhi_q
  constructor <;> linarith [min_le_left (ε / 2) (1 / 2)]

/-- Existence of an asymptotic prime sequence from below for any `a n → +∞`. -/
theorem exists_prime_le_asymptotic {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    ∃ p : ℕ → ℕ, (∀ᶠ n in atTop, Nat.Prime (p n) ∧ (p n : ℝ) ≤ a n) ∧
      Tendsto (fun n ↦ (p n : ℝ) / a n) atTop (𝓝 1) := by
  refine ⟨fun n ↦ largestPrimeLe ⌊a n⌋₊, ?_, tendsto_largestPrimeLe_div ha⟩
  filter_upwards [ha.eventually (eventually_ge_atTop (2 : ℝ))] with n hn
  exact ⟨prime_largestPrimeLe _,
    le_trans (by exact_mod_cast largestPrimeLe_le (Nat.le_floor hn)) (Nat.floor_le (by linarith))⟩

/-- Asymptotic prime approximation from above: for `a n → +∞`,
`smallestPrimeGe ⌈a n⌉₊ / a n → 1`. -/
theorem tendsto_smallestPrimeGe_div {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun n ↦ (smallestPrimeGe ⌈a n⌉₊ : ℝ) / a n) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := (((ha.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).eventually
    (exists_prime_in_ratio (by linarith : (0 : ℝ) < ε / 4))).and
    (ha.eventually (eventually_gt_atTop (max 2 (4 / ε + 1))))).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨⟨p, hp, hlo, hhi⟩, ha_big⟩
  have ha_pos : 0 < a n := lt_of_le_of_lt (by norm_num) (lt_of_le_of_lt (le_max_left _ _) ha_big)
  have hceil_le : (⌈a n⌉₊ : ℝ) ≤ (p : ℝ) := by linarith [Nat.ceil_lt_add_one ha_pos.le]
  have hlo_q : a n ≤ (smallestPrimeGe ⌈a n⌉₊ : ℝ) :=
    le_trans (Nat.le_ceil (a n)) (by exact_mod_cast le_smallestPrimeGe ⌈a n⌉₊)
  have hhi_q : (smallestPrimeGe ⌈a n⌉₊ : ℝ) ≤ (1 + ε / 4) * (a n + 1) :=
    le_trans (by exact_mod_cast smallestPrimeGe_le hp (by exact_mod_cast hceil_le)) hhi
  have hsmall : (1 + ε / 4) * (a n + 1) < (1 + ε) * a n := by
    have h2 : 2 < a n := lt_of_le_of_lt (le_max_left _ _) ha_big
    have h4 : 4 < a n * ε := (div_lt_iff₀ hε).mp
      (lt_of_lt_of_le (by linarith [le_max_right (2 : ℝ) (4 / ε + 1)]) ha_big.le)
    nlinarith
  rw [Real.dist_eq, abs_lt]
  have h1 := (one_le_div ha_pos).mpr hlo_q
  have h2 := (div_lt_iff₀ ha_pos).mpr (lt_of_le_of_lt hhi_q hsmall)
  constructor <;> linarith

/-- Existence of an asymptotic prime sequence from above for any `a n → +∞`. -/
theorem exists_prime_ge_asymptotic {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    ∃ p : ℕ → ℕ, (∀ᶠ n in atTop, Nat.Prime (p n) ∧ a n ≤ (p n : ℝ)) ∧
      Tendsto (fun n ↦ (p n : ℝ) / a n) atTop (𝓝 1) := by
  refine ⟨fun n ↦ smallestPrimeGe ⌈a n⌉₊, ?_, tendsto_smallestPrimeGe_div ha⟩
  filter_upwards with n
  exact ⟨prime_smallestPrimeGe _,
    le_trans (Nat.le_ceil (a n)) (by exact_mod_cast le_smallestPrimeGe ⌈a n⌉₊)⟩

/-! #### Explicit Prime-Count Graph Construction -/

private theorem six_mul_choose_three (k : ℕ) : 6 * k.choose 3 = k * (k - 1) * (k - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose k 3
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at h
  have hf : (3 : ℕ).factorial = 6 := by decide
  rw [hf] at h; linarith

private theorem exists_lt_choose3 (q : ℕ) : ∃ k : ℕ, q < (k + 1).choose 3 := by
  refine ⟨q + 2, ?_⟩
  have h := six_mul_choose_three (q + 3)
  have hmul : 6 * (q + 1) ≤ (q + 3) * (q + 3 - 1) * (q + 3 - 2) := by
    simpa only [show q + 3 - 1 = q + 2 by omega, show q + 3 - 2 = q + 1 by omega] using
      Nat.mul_le_mul_right (q + 1) (show 6 ≤ (q + 3) * (q + 2) by nlinarith)
  change q < (q + 3).choose 3; omega

private noncomputable def choose3Floor (q : ℕ) : ℕ := Nat.find (exists_lt_choose3 q)

private theorem choose3Floor_le (q : ℕ) : (choose3Floor q).choose 3 ≤ q := by
  rcases h : choose3Floor q with _ | k
  · simp
  · have := Nat.find_min (exists_lt_choose3 q) (m := k) (by change k < choose3Floor q; omega)
    omega

private theorem lt_succ_choose3Floor (q : ℕ) : q < (choose3Floor q + 1).choose 3 :=
  Nat.find_spec (exists_lt_choose3 q)

private theorem exists_lt_choose2 (a : ℕ) : ∃ k : ℕ, a < (k + 1).choose 2 := by
  refine ⟨a + 1, ?_⟩
  have h : 2 * (a + 2).choose 2 = (a + 2) * (a + 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (a + 2)).two_dvd]; simp
  have : 2 * (a + 1) ≤ (a + 2) * (a + 1) := by nlinarith
  change a < (a + 2).choose 2; omega

private noncomputable def choose2Floor (a : ℕ) : ℕ := Nat.find (exists_lt_choose2 a)

private theorem choose2Floor_le (a : ℕ) : (choose2Floor a).choose 2 ≤ a := by
  rcases h : choose2Floor a with _ | k
  · simp
  · have := Nat.find_min (exists_lt_choose2 a) (m := k) (by change k < choose2Floor a; omega)
    omega

private theorem lt_succ_choose2Floor (a : ℕ) : a < (choose2Floor a + 1).choose 2 :=
  Nat.find_spec (exists_lt_choose2 a)

/-- Prime triangle count `q_n` for the `K_2 ⊕g K_3` counterexample sequence. -/
noncomputable def erratum4Q (n : ℕ) : ℕ := largestPrimeLe ⌊(4 / 81 : ℝ) * (n : ℝ) ^ 3⌋₊

private noncomputable def erratum4M (n : ℕ) : ℕ := choose3Floor (erratum4Q n)
private noncomputable def erratum4D0 (n : ℕ) : ℕ := erratum4Q n - (erratum4M n).choose 3
private noncomputable def erratum4R1 (n : ℕ) : ℕ := choose2Floor (erratum4D0 n)
private noncomputable def erratum4D1 (n : ℕ) : ℕ := erratum4D0 n - (erratum4R1 n).choose 2
private noncomputable def erratum4R2 (n : ℕ) : ℕ := choose2Floor (erratum4D1 n)
private noncomputable def erratum4D2 (n : ℕ) : ℕ := erratum4D1 n - (erratum4R2 n).choose 2
private noncomputable def erratum4E0 (n : ℕ) : ℕ :=
  (erratum4M n).choose 2 + erratum4R1 n + erratum4R2 n + 2 * erratum4D2 n

/-- Prime edge count `p_n` for the `K_2 ⊕g K_3` counterexample sequence. -/
noncomputable def erratum4P (n : ℕ) : ℕ := smallestPrimeGe (erratum4E0 n)

private def directedBlockAdj (m r₁ r₂ d₂ h b : ℕ) (i j : ℕ) : Prop :=
  let s := m + 2 + d₂
  (i < j ∧ j < m) ∨ (i < r₁ ∧ i < j ∧ j = m) ∨ (i < r₂ ∧ i < j ∧ j = m + 1) ∨
  (i < 2 ∧ m + 2 ≤ j ∧ j < s) ∨
  (s ≤ i ∧ i < s + h ∧ s + h ≤ j ∧ j < s + 2 * h ∧ (i - s) * h + (j - (s + h)) < b)

private def blockGraph (n m r₁ r₂ d₂ h b : ℕ) : SimpleGraph (Fin n) where
  Adj u v := directedBlockAdj m r₁ r₂ d₂ h b u.1 v.1 ∨ directedBlockAdj m r₁ r₂ d₂ h b v.1 u.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with h | h <;> (simp only [directedBlockAdj] at h; omega)⟩

private theorem blockGraph_adj_iff_of_lt {n m r₁ r₂ d₂ h b : ℕ}
    {u v : Fin n} (huv : u.1 < v.1) :
    (blockGraph n m r₁ r₂ d₂ h b).Adj u v ↔ directedBlockAdj m r₁ r₂ d₂ h b u.1 v.1 :=
  ⟨fun h ↦ h.elim id fun h2 ↦ by simp only [directedBlockAdj] at h2; omega, Or.inl⟩

private theorem card_lt_const (n r c : ℕ) (hr : r ≤ n) (hc : c < n) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 < r ∧ p.2.1 = c).card = r := by
  refine Eq.trans ?_ (Finset.card_range r)
  exact Finset.card_bij (fun p _ ↦ p.1.1)
    (fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2.1)
    (fun p hp q hq hEq ↦ by
      simp only [Finset.mem_filter] at hp hq; exact Prod.ext (Fin.ext hEq) (Fin.ext (by omega)))
    (fun a ha ↦ ⟨(⟨a, by have := Finset.mem_range.mp ha; omega⟩, ⟨c, hc⟩),
      by simp [Finset.mem_range.mp ha], rfl⟩)

private theorem card_lt_pairs (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 < p.2.1 ∧ p.2.1 < k).card = k.choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let A := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 < p.2.1 ∧ p.2.1 < k
    let B := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 < k ∧ p.2.1 = k
    have hcov : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 < p.2.1 ∧ p.2.1 < k + 1) =
        A ∪ B := by
      ext p; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hcov, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p hA hB ↦ by
        simp only [A, B, Finset.mem_filter] at hA hB; omega),
      ih (by omega), card_lt_const n k k (by omega) (by omega), Nat.choose_succ_succ,
      Nat.choose_one_right, add_comm]

private theorem card_lt_pairs_const (n r c : ℕ) (hr : r ≤ n) (hc : c < n) :
    (Finset.univ.filter fun p : Fin n × Fin n × Fin n ↦
        p.1.1 < p.2.1.1 ∧ p.2.1.1 < r ∧ p.2.2.1 = c).card = r.choose 2 := by
  rw [← card_lt_pairs n r hr]
  exact Finset.card_bij (fun p _ ↦ (p.1, p.2.1))
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact ⟨hp.1, hp.2.1⟩)
    (fun p hp q hq hEq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      simp only [Prod.mk.injEq] at hEq
      exact Prod.ext hEq.1 (Prod.ext hEq.2 (Fin.ext (by omega))))
    (fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨(x.1, x.2, ⟨c, hc⟩), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hx.1, hx.2, trivial⟩)

private theorem card_lt_triples (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun p : Fin n × Fin n × Fin n ↦
        p.1.1 < p.2.1.1 ∧ p.2.1.1 < p.2.2.1 ∧ p.2.2.1 < k).card = k.choose 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let A := Finset.univ.filter fun p : Fin n × Fin n × Fin n ↦
      p.1.1 < p.2.1.1 ∧ p.2.1.1 < p.2.2.1 ∧ p.2.2.1 < k
    let B := Finset.univ.filter fun p : Fin n × Fin n × Fin n ↦
      p.1.1 < p.2.1.1 ∧ p.2.1.1 < k ∧ p.2.2.1 = k
    have hcov : (Finset.univ.filter fun p : Fin n × Fin n × Fin n ↦
        p.1.1 < p.2.1.1 ∧ p.2.1.1 < p.2.2.1 ∧ p.2.2.1 < k + 1) = A ∪ B := by
      ext p; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hcov, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p hA hB ↦ by
        simp only [A, B, Finset.mem_filter] at hA hB; omega),
      ih (by omega), card_lt_pairs_const n k k (by omega) (by omega), Nat.choose_succ_succ,
      add_comm]

private theorem blockGraph_edgeCard {n m r₁ r₂ d₂ h b : ℕ}
    [DecidableRel (blockGraph n m r₁ r₂ d₂ h b).Adj]
    (hr₁ : r₁ ≤ m) (hr₂ : r₂ ≤ m) (hn : m + 2 + d₂ + 2 * h ≤ n) (hb : b ≤ h * h) :
    #(blockGraph n m r₁ r₂ d₂ h b).edgeFinset = m.choose 2 + r₁ + r₂ + 2 * d₂ + b := by
  let G := blockGraph n m r₁ r₂ d₂ h b
  let s := m + 2 + d₂
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1.1 < p.2.1 ∧ G.Adj p.1 p.2
  have hcard_eq : #G.edgeFinset = P.card :=
    (Finset.card_bij (fun p _ ↦ s(p.1, p.2))
      (fun p hp ↦ SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2.2)
      (fun p hp q hq hEq ↦ by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
        rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exfalso; have := congrArg Fin.val h1; have := congrArg Fin.val h2; omega)
      (fun e he ↦ by
        induction e using Sym2.ind with | _ u v =>
          have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
          rcases lt_or_gt_of_ne (fun hEq ↦ huv.ne (Fin.ext hEq)) with hlt | hgt
          · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, huv⟩, rfl⟩
          · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, huv.symm⟩,
              Sym2.eq_swap⟩)).symm
  rw [hcard_eq]
  let P1 := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 < p.2.1 ∧ p.2.1 < m
  let P2 := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 < r₁ ∧ p.2.1 = m
  let P3 := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 < r₂ ∧ p.2.1 = m + 1
  let P4 := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 < 2 ∧ m + 2 ≤ p.2.1 ∧ p.2.1 < s
  let P5 := Finset.univ.filter fun p : Fin n × Fin n ↦
    s ≤ p.1.1 ∧ p.1.1 < s + h ∧ s + h ≤ p.2.1 ∧ p.2.1 < s + 2 * h ∧
      (p.1.1 - s) * h + (p.2.1 - (s + h)) < b
  have hP_eq : P = P1 ∪ P2 ∪ P3 ∪ P4 ∪ P5 := by
    ext ⟨u, v⟩
    simp only [P, P1, P2, P3, P4, P5, G, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hlt, hadj⟩
      rw [blockGraph_adj_iff_of_lt hlt, directedBlockAdj] at hadj
      rcases hadj with h1 | h2 | h3 | h4 | h5
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hlt, h1.2⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h2.1, h2.2.2⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨h3.1, h3.2.2⟩))
      · exact Or.inl (Or.inr h4)
      · exact Or.inr h5
    · intro h
      have hlt : u.1 < v.1 := by
        rcases h with ((((h | h) | h) | h) | h) <;> omega
      refine ⟨hlt, ?_⟩
      rw [blockGraph_adj_iff_of_lt hlt, directedBlockAdj]
      rcases h with ((((h1 | h2) | h3) | h4) | h5)
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨h2.1, hlt, h2.2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h3.1, hlt, h3.2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  have hd12 : Disjoint P1 P2 := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hd12_3 : Disjoint (P1 ∪ P2) P3 := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    have h2' := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
  have hd123_4 : Disjoint (P1 ∪ P2 ∪ P3) P4 := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    have h2' := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
    · have := (Finset.mem_filter.mp h3).2; omega
  have hd1234_5 : Disjoint (P1 ∪ P2 ∪ P3 ∪ P4) P5 := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    have h2' := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h123 | h4
    · rcases Finset.mem_union.mp h123 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
      · have := (Finset.mem_filter.mp h3).2; omega
    · have := (Finset.mem_filter.mp h4).2; omega
  rw [hP_eq, Finset.card_union_of_disjoint hd1234_5, Finset.card_union_of_disjoint hd123_4,
    Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
    card_lt_pairs n m (by omega), card_lt_const n r₁ m (by omega) (by omega),
    card_lt_const n r₂ (m + 1) (by omega) (by omega)]
  have h4 : P4.card = 2 * d₂ := by
    rw [show 2 * d₂ = (Finset.range 2 ×ˢ Finset.range d₂).card by simp]
    exact Finset.card_bij (fun p _ ↦ (p.1.1, p.2.1 - (m + 2)))
      (fun p hp ↦ by
        simp only [P4, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega)
      (fun p hp q hq hEq ↦ by
        simp only [P4, Finset.mem_filter, Prod.mk.injEq] at hp hq hEq
        exact Prod.ext (Fin.ext hEq.1) (Fin.ext (by omega)))
      (fun x hx ↦ by
        simp only [Finset.mem_product, Finset.mem_range] at hx
        exact ⟨(⟨x.1, by omega⟩, ⟨m + 2 + x.2, by omega⟩),
          by simp only [P4, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
          by ext <;> simp⟩)
  have h5 : P5.card = b := by
    rw [← Finset.card_range b]
    refine Finset.card_bij (fun p _ ↦ (p.1.1 - s) * h + (p.2.1 - (s + h)))
      (fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2.2.2.2.2)
      (fun p hp q hq hEq ↦ by
        simp only [P5, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
        have hp2 : p.2.1 - (s + h) < h := by omega
        have hq2 : q.2.1 - (s + h) < h := by omega
        have h1 : p.1.1 - s = q.1.1 - s := by
          rcases lt_trichotomy (p.1.1 - s) (q.1.1 - s) with hlt | h1 | hgt
          · have : (p.1.1 - s + 1) * h ≤ (q.1.1 - s) * h := Nat.mul_le_mul_right h hlt
            nlinarith
          · exact h1
          · have : (q.1.1 - s + 1) * h ≤ (p.1.1 - s) * h := Nat.mul_le_mul_right h hgt
            nlinarith
        rw [h1] at hEq
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      (fun k hk ↦ by
        have hk' := Finset.mem_range.mp hk
        have hh : 0 < h := by
          by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0] at hb; simp at hb; omega
        have hq : k / h < h := (Nat.div_lt_iff_lt_mul hh).mpr (lt_of_lt_of_le hk' hb)
        have hr : k % h < h := Nat.mod_lt k hh
        refine ⟨(⟨s + k / h, by omega⟩, ⟨s + h + k % h, by omega⟩), ?_, ?_⟩
        · simp only [P5, Finset.mem_filter, Finset.mem_univ, true_and, Nat.add_sub_cancel_left]
          exact ⟨Nat.le_add_right s _, Nat.add_lt_add_left hq s, Nat.le_add_right (s + h) _,
            by omega, by rwa [mul_comm, Nat.div_add_mod]⟩
        · rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, mul_comm, Nat.div_add_mod])
  rw [h4, h5]

private theorem blockGraph_triangleCard {n m r₁ r₂ d₂ h b : ℕ}
    [DecidableRel (blockGraph n m r₁ r₂ d₂ h b).Adj]
    (hm : 2 ≤ m) (hr₁ : r₁ ≤ m) (hr₂ : r₂ ≤ m) (hn : m + 2 + d₂ + 2 * h ≤ n) :
    #((blockGraph n m r₁ r₂ d₂ h b).cliqueFinset 3) =
      m.choose 3 + r₁.choose 2 + r₂.choose 2 + d₂ := by
  let G := blockGraph n m r₁ r₂ d₂ h b
  let s := m + 2 + d₂
  let T : Finset (Fin n × Fin n × Fin n) := Finset.univ.filter fun p ↦
    p.1.1 < p.2.1.1 ∧ p.2.1.1 < p.2.2.1 ∧ G.Adj p.1 p.2.1 ∧ G.Adj p.1 p.2.2 ∧ G.Adj p.2.1 p.2.2
  have hcard_eq : #(G.cliqueFinset 3) = T.card := by
    refine (Finset.card_bij (fun p _ ↦ ({p.1, p.2.1, p.2.2} : Finset (Fin n))) ?_ ?_ ?_).symm
    · intro p hp
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
      refine ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
      · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | exact absurd rfl hxy | exact hp.2.2.1 | exact hp.2.2.1.symm |
            exact hp.2.2.2.1 | exact hp.2.2.2.1.symm | exact hp.2.2.2.2 | exact hp.2.2.2.2.symm
      · rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
          Finset.card_pair (by simp [Fin.ext_iff]; omega)]
    · intro p hp q hq hEq
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      have hmem : ∀ x ∈ ({p.1, p.2.1, p.2.2} : Finset (Fin n)),
          x = q.1 ∨ x = q.2.1 ∨ x = q.2.2 := fun x hx ↦ by simpa [hEq] using hx
      have hmem' : ∀ x ∈ ({q.1, q.2.1, q.2.2} : Finset (Fin n)),
          x = p.1 ∨ x = p.2.1 ∨ x = p.2.2 := fun x hx ↦ by simpa [← hEq] using hx
      have h1 : p.1.1 = q.1.1 := by
        rcases hmem p.1 (by simp) with h | h | h <;>
          rcases hmem' q.1 (by simp) with h' | h' | h' <;>
        · have := congrArg Fin.val h; have := congrArg Fin.val h'; omega
      have h3 : p.2.2.1 = q.2.2.1 := by
        rcases hmem p.2.2 (by simp) with h | h | h <;>
          rcases hmem' q.2.2 (by simp) with h' | h' | h' <;>
        · have := congrArg Fin.val h; have := congrArg Fin.val h'; omega
      have h2 : p.2.1.1 = q.2.1.1 := by
        rcases hmem p.2.1 (by simp) with h | h | h <;> (have := congrArg Fin.val h; omega)
      exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))
    · intro t ht
      rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at ht
      rcases Finset.card_eq_three.mp ht.2 with ⟨a, c, d, hac, had, hcd, rfl⟩
      have hmk : ∀ x y z : Fin n, ({x, y, z} : Finset (Fin n)) = {a, c, d} →
          x.1 < y.1 → y.1 < z.1 →
          ∃ p, ∃ _ : p ∈ T, ({p.1, p.2.1, p.2.2} : Finset (Fin n)) = {a, c, d} :=
        fun x y z hset hxy hyz ↦ ⟨(x, y, z), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hyz,
          ht.1 (hset ▸ by simp) (hset ▸ by simp) (by simp [Fin.ext_iff]; omega),
          ht.1 (hset ▸ by simp) (hset ▸ by simp) (by simp [Fin.ext_iff]; omega),
          ht.1 (hset ▸ by simp) (hset ▸ by simp) (by simp [Fin.ext_iff]; omega)⟩, hset⟩
      rcases lt_or_gt_of_ne (fun h ↦ hac (Fin.ext h)) with h1 | h1 <;>
        rcases lt_or_gt_of_ne (fun h ↦ had (Fin.ext h)) with h2 | h2 <;>
        rcases lt_or_gt_of_ne (fun h ↦ hcd (Fin.ext h)) with h3 | h3
      · exact hmk a c d rfl h1 h3
      · exact hmk a d c (by ext x; simp; tauto) h2 h3
      · omega
      · exact hmk d a c (by ext x; simp; tauto) h2 h1
      · exact hmk c a d (by ext x; simp; tauto) h1 h2
      · omega
      · exact hmk c d a (by ext x; simp; tauto) h3 h2
      · exact hmk d c a (by ext x; simp; tauto) h3 h1
  rw [hcard_eq]
  let T1 := Finset.univ.filter fun p : Fin n × Fin n × Fin n ↦
    p.1.1 < p.2.1.1 ∧ p.2.1.1 < p.2.2.1 ∧ p.2.2.1 < m
  let T2 := Finset.univ.filter fun p : Fin n × Fin n × Fin n ↦
    p.1.1 < p.2.1.1 ∧ p.2.1.1 < r₁ ∧ p.2.2.1 = m
  let T3 := Finset.univ.filter fun p : Fin n × Fin n × Fin n ↦
    p.1.1 < p.2.1.1 ∧ p.2.1.1 < r₂ ∧ p.2.2.1 = m + 1
  let T4 := Finset.univ.filter fun p : Fin n × Fin n × Fin n ↦
    p.1.1 = 0 ∧ p.2.1.1 = 1 ∧ m + 2 ≤ p.2.2.1 ∧ p.2.2.1 < s
  have hT_eq : T = T1 ∪ T2 ∪ T3 ∪ T4 := by
    ext ⟨u, v, w⟩
    simp only [T, T1, T2, T3, T4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨huv, hvw, h1, h2, h3⟩
      rw [blockGraph_adj_iff_of_lt huv, directedBlockAdj] at h1
      rw [blockGraph_adj_iff_of_lt (lt_trans huv hvw), directedBlockAdj] at h2
      rw [blockGraph_adj_iff_of_lt hvw, directedBlockAdj] at h3; omega
    · intro hmem
      have huv : u.1 < v.1 := by rcases hmem with (((h | h) | h) | h) <;> omega
      have hvw : v.1 < w.1 := by rcases hmem with (((h | h) | h) | h) <;> omega
      refine ⟨huv, hvw, (blockGraph_adj_iff_of_lt huv).mpr ?_,
        (blockGraph_adj_iff_of_lt (lt_trans huv hvw)).mpr ?_,
        (blockGraph_adj_iff_of_lt hvw).mpr ?_⟩ <;>
      · simp only [directedBlockAdj]; rcases hmem with (((h | h) | h) | h) <;> omega
  rw [hT_eq,
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [T1, T2, T3, T4, Finset.mem_union, Finset.mem_filter] at h1 h2; omega),
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [T1, T2, T3, Finset.mem_union, Finset.mem_filter] at h1 h2; omega),
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [T1, T2, Finset.mem_filter] at h1 h2; omega),
    card_lt_triples n m (by omega), card_lt_pairs_const n r₁ m (by omega) (by omega),
    card_lt_pairs_const n r₂ (m + 1) (by omega) (by omega)]
  have h4 : T4.card = d₂ := by
    rw [← Finset.card_range d₂]
    exact Finset.card_bij (fun p _ ↦ p.2.2.1 - (m + 2))
      (fun p hp ↦ Finset.mem_range.mpr (by simp only [T4, Finset.mem_filter] at hp; omega))
      (fun p hp q hq hEq ↦ by
        simp only [T4, Finset.mem_filter] at hp hq
        exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
      (fun k hk ↦ ⟨(⟨0, by omega⟩, ⟨1, by omega⟩,
        ⟨m + 2 + k, by have := Finset.mem_range.mp hk; omega⟩),
        by simp only [T4, Finset.mem_filter, Finset.mem_univ, true_and]
           have := Finset.mem_range.mp hk; omega,
        Nat.add_sub_cancel_left (m + 2) k⟩)
  rw [h4]

/-- Explicit `n`-vertex simple graph realizing prime edge count `erratum4P n` and prime triangle
count `erratum4Q n` for all sufficiently large `n`. -/
noncomputable def primeCountGraph (n : ℕ) : SimpleGraph (Fin n) :=
  blockGraph n (erratum4M n) (erratum4R1 n) (erratum4R2 n) (erratum4D2 n)
    ((n - (erratum4M n + 2 + erratum4D2 n)) / 2) (erratum4P n - erratum4E0 n)

/-- The graphical density sequence `T_n = t(K_2 ⊕g K_3, primeCountGraph n)`. -/
noncomputable def erratum4Seq (n : ℕ) : ℝ :=
  homDensityFin erratum4Graph (primeCountGraph n)

/-- Definitional unfolding of `erratum4Seq`. -/
theorem erratum4Seq_def (n : ℕ) :
    erratum4Seq n = homDensityFin erratum4Graph (primeCountGraph n) := by
  rfl

/-- Every term `erratum4Seq n` is graphical for `erratum4Graph`. -/
theorem erratum4Seq_graphical (n : ℕ) : IsGraphical erratum4Graph n (erratum4Seq n) :=
  (isGraphical_def _ _ _).mpr ⟨primeCountGraph n, (mem_microcanonicalSet _).mpr rfl⟩

/-! #### Asymptotic Analysis of `primeCountGraph n` -/

private theorem tendsto_erratum4Q_div_cube :
    Tendsto (fun n : ℕ ↦ 6 * (erratum4Q n : ℝ) / (n : ℝ) ^ 3) atTop (𝓝 (8 / 27 : ℝ)) := by
  have hcube : Tendsto (fun n : ℕ ↦ (4 / 81 : ℝ) * (n : ℝ) ^ 3) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num)
  have hlim : Tendsto
      (fun n : ℕ ↦ (8 / 27 : ℝ) * ((erratum4Q n : ℝ) / ((4 / 81 : ℝ) * (n : ℝ) ^ 3)))
      atTop (𝓝 ((8 / 27 : ℝ) * 1)) :=
    tendsto_const_nhds.mul (tendsto_largestPrimeLe_div hcube)
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp [Nat.cast_ne_zero.mpr hn.ne']; ring

private theorem erratum4M_ge_three (n : ℕ) : 3 ≤ erratum4M n := by
  have hq2 : 2 ≤ erratum4Q n := (prime_largestPrimeLe _).two_le
  have hltq : erratum4Q n < (erratum4M n + 1).choose 3 := lt_succ_choose3Floor _
  by_contra hlt; push Not at hlt
  have : erratum4M n + 1 ≤ 3 := by omega
  have : (erratum4M n + 1).choose 3 ≤ 1 := by interval_cases (erratum4M n + 1) <;> decide
  omega

private theorem tendsto_erratum4M_div :
    Tendsto (fun n : ℕ ↦ (erratum4M n : ℝ) / (n : ℝ)) atTop (𝓝 (2 / 3 : ℝ)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set η : ℝ := min (ε / 2) (1 / 3)
  have hη : 0 < η := lt_min (half_pos hε) (by norm_num)
  have hlo_lt : (2 / 3 - η) ^ 3 < (8 / 27 : ℝ) := by
    linarith [pow_lt_pow_left₀ (show 2 / 3 - η < 2 / 3 by linarith)
      (by linarith [min_le_right (ε / 2) (1 / 3)]) (by norm_num : 3 ≠ 0),
      show (2 / 3 : ℝ) ^ 3 = 8 / 27 by norm_num]
  have hhi_gt : (8 / 27 : ℝ) < (2 / 3 + η) ^ 3 := by
    linarith [pow_lt_pow_left₀ (show (2 / 3 : ℝ) < 2 / 3 + η by linarith) (by norm_num)
      (by norm_num : 3 ≠ 0), show (2 / 3 : ℝ) ^ 3 = 8 / 27 by norm_num]
  obtain ⟨N, hN⟩ := ((tendsto_erratum4Q_div_cube.eventually (Ioo_mem_nhds hlo_lt hhi_gt)).and
    (eventually_gt_atTop (⌈2 / η⌉₊ + 1))).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨⟨hq_lo, hq_hi⟩, hn_big⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h2n : 2 / (n : ℝ) < η := (div_lt_iff₀ hn_pos).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hη).mp (lt_of_le_of_lt (Nat.le_ceil _)
      (by exact_mod_cast (show ⌈2 / η⌉₊ < n by omega))))
  have hm3 : 3 ≤ erratum4M n := erratum4M_ge_three n
  have h6_lo : ((erratum4M n : ℝ) - 2) ^ 3 ≤ 6 * (erratum4Q n : ℝ) := by
    have hnat : erratum4M n * (erratum4M n - 1) * (erratum4M n - 2) ≤ 6 * erratum4Q n := by
      rw [← six_mul_choose_three]; exact Nat.mul_le_mul_left 6 (choose3Floor_le _)
    have hreal : (erratum4M n : ℝ) * ((erratum4M n : ℝ) - 1) * ((erratum4M n : ℝ) - 2) ≤
        6 * (erratum4Q n : ℝ) := by
      rw [← show ((erratum4M n - 1 : ℕ) : ℝ) = (erratum4M n : ℝ) - 1 by
            rw [Nat.cast_sub (by omega)]; simp,
          ← show ((erratum4M n - 2 : ℕ) : ℝ) = (erratum4M n : ℝ) - 2 by
            rw [Nat.cast_sub (by omega)]; simp]
      exact_mod_cast hnat
    have hm_r : (2 : ℝ) ≤ (erratum4M n : ℝ) := by exact_mod_cast (show 2 ≤ erratum4M n by omega)
    nlinarith [sq_nonneg ((erratum4M n : ℝ) - 2)]
  have h6_hi : 6 * (erratum4Q n : ℝ) ≤ ((erratum4M n : ℝ) + 1) ^ 3 := by
    have hnat : 6 * erratum4Q n ≤ (erratum4M n + 1) ^ 3 :=
      (Nat.mul_le_mul_left 6 (lt_succ_choose3Floor _).le).trans (by
        rw [six_mul_choose_three]; simp only [Nat.add_sub_cancel]
        calc (erratum4M n + 1) * erratum4M n * (erratum4M n + 1 - 2)
            ≤ (erratum4M n + 1) * (erratum4M n + 1) * (erratum4M n + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ _)) (by omega)
          _ = (erratum4M n + 1) ^ 3 := by ring)
    exact_mod_cast hnat
  have hpow_lo : ((erratum4M n : ℝ) / (n : ℝ) - 2 / (n : ℝ)) ^ 3 < (2 / 3 + η) ^ 3 :=
    lt_of_le_of_lt (by
      rw [← sub_div, div_pow]; exact div_le_div_of_nonneg_right h6_lo (by positivity)) hq_hi
  have hpow_hi : (2 / 3 - η) ^ 3 < ((erratum4M n : ℝ) / (n : ℝ) + 1 / (n : ℝ)) ^ 3 :=
    lt_of_lt_of_le hq_lo (by
      rw [← add_div, div_pow]; exact div_le_div_of_nonneg_right h6_hi (by positivity))
  have hupper : (erratum4M n : ℝ) / (n : ℝ) - 2 / (n : ℝ) < 2 / 3 + η := by
    by_contra hge; push Not at hge; linarith [pow_le_pow_left₀ (by linarith) hge 3]
  have hlower : 2 / 3 - η < (erratum4M n : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by
    by_contra hle; push Not at hle; linarith [pow_le_pow_left₀ (by positivity) hle 3]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [min_le_left (ε / 2) (1 / 3),
    div_lt_div_of_pos_right (show (1 : ℝ) < 2 by norm_num) hn_pos]

private theorem erratum4_decomp_props (n : ℕ) :
    2 ≤ erratum4M n ∧ erratum4R1 n ≤ erratum4M n ∧ erratum4R2 n ≤ erratum4M n ∧
      (erratum4M n).choose 3 + (erratum4R1 n).choose 2 + (erratum4R2 n).choose 2 +
        erratum4D2 n = erratum4Q n ∧
      (erratum4R2 n - 1) ^ 2 ≤ 2 * erratum4M n ∧ erratum4D2 n ≤ erratum4R2 n := by
  have hm3 : 3 ≤ erratum4M n := erratum4M_ge_three n
  have hM_le : (erratum4M n).choose 3 ≤ erratum4Q n := choose3Floor_le _
  have hM_lt : erratum4Q n < (erratum4M n + 1).choose 3 := lt_succ_choose3Floor _
  have hD0_lt : erratum4D0 n < (erratum4M n).choose 2 := by
    have hpas : (erratum4M n + 1).choose 3 = (erratum4M n).choose 2 + (erratum4M n).choose 3 :=
      Nat.choose_succ_succ (erratum4M n) 2
    dsimp only [erratum4D0]; omega
  have hR1_le : (erratum4R1 n).choose 2 ≤ erratum4D0 n := choose2Floor_le _
  have hR1_lt : erratum4D0 n < (erratum4R1 n + 1).choose 2 := lt_succ_choose2Floor _
  have hr1_lt : erratum4R1 n < erratum4M n := by
    by_contra hge; push Not at hge; have := Nat.choose_le_choose 2 hge; omega
  have hD1_lt : erratum4D1 n < erratum4R1 n := by
    have hpas : (erratum4R1 n + 1).choose 2 = erratum4R1 n + (erratum4R1 n).choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    dsimp only [erratum4D1]; omega
  have hR2_le : (erratum4R2 n).choose 2 ≤ erratum4D1 n := choose2Floor_le _
  have hR2_lt : erratum4D1 n < (erratum4R2 n + 1).choose 2 := lt_succ_choose2Floor _
  have hD2_le : erratum4D2 n ≤ erratum4R2 n := by
    have hpas : (erratum4R2 n + 1).choose 2 = erratum4R2 n + (erratum4R2 n).choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    dsimp only [erratum4D2]; omega
  have hr2_sq : (erratum4R2 n - 1) ^ 2 ≤ 2 * erratum4M n := by
    have h2c : (erratum4R2 n - 1) ^ 2 ≤ 2 * (erratum4R2 n).choose 2 := by
      rw [Nat.choose_two_right,
        Nat.mul_div_cancel' (Nat.even_mul_pred_self (erratum4R2 n)).two_dvd, sq]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ 1)
    omega
  have hr2_le : erratum4R2 n ≤ erratum4M n := by
    by_contra hgt; push Not at hgt
    have h2 : (erratum4M n) ^ 2 ≤ (erratum4R2 n - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : 3 * erratum4M n ≤ (erratum4M n) ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hm3
    omega
  refine ⟨by omega, hr1_lt.le, hr2_le, ?_, hr2_sq, hD2_le⟩
  dsimp only [erratum4D2, erratum4D1, erratum4D0] at hR1_le hR2_le ⊢; omega

private theorem tendsto_erratum4R2_div :
    Tendsto (fun n : ℕ ↦ (erratum4R2 n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hm_bdd : ∀ᶠ n : ℕ in atTop, (erratum4M n : ℝ) ≤ (n : ℝ) := by
    filter_upwards [tendsto_erratum4M_div.eventually
      (Iio_mem_nhds (by norm_num : (2 / 3 : ℝ) < 1)), eventually_gt_atTop 0] with n hmn hn
    exact ((div_lt_one (by exact_mod_cast hn)).mp hmn).le
  have hbound_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) + 2 * (Real.sqrt (2 * (n : ℝ)))⁻¹)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ 2 * (Real.sqrt (2 * (n : ℝ)))⁻¹) atTop (𝓝 (2 * 0)) :=
      ((Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
        (by norm_num : (0 : ℝ) < 2))).inv_tendsto_atTop).const_mul 2
    simpa using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ hbound_lim
  filter_upwards [hm_bdd, eventually_gt_atTop 0] with n hm hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsq : ((erratum4R2 n : ℝ) - 1) ^ 2 ≤ 2 * (n : ℝ) := by
    rcases eq_or_ne (erratum4R2 n) 0 with h0 | hne
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [h0]; simp; linarith
    · have hsub : ((erratum4R2 n - 1 : ℕ) : ℝ) = (erratum4R2 n : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.pos_of_ne_zero hne)]; simp
      have hreal : ((erratum4R2 n : ℝ) - 1) ^ 2 ≤ 2 * (erratum4M n : ℝ) := by
        rw [← hsub]; exact_mod_cast (erratum4_decomp_props n).2.2.2.2.1
      linarith
  have hsub_le : (erratum4R2 n : ℝ) - 1 ≤ Real.sqrt (2 * (n : ℝ)) :=
    le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)
  have hsqrt_div : Real.sqrt (2 * (n : ℝ)) / (n : ℝ) = 2 * (Real.sqrt (2 * (n : ℝ)))⁻¹ := by
    have hs : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hn_pos.ne', hs.ne']; rw [Real.sq_sqrt (by positivity)]
  rw [← hsqrt_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hn_pos.le

private theorem tendsto_erratum4D2_div :
    Tendsto (fun n : ℕ ↦ (erratum4D2 n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ by positivity)
    (fun n ↦ div_le_div_of_nonneg_right (by exact_mod_cast (erratum4_decomp_props n).2.2.2.2.2)
      (Nat.cast_nonneg n))
    tendsto_erratum4R2_div

private theorem tendsto_div_sq_of_div {f : ℕ → ℝ} {c : ℝ}
    (hf : Tendsto (fun n : ℕ ↦ f n / (n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ f n / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have h := hf.mul (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0))
  rw [mul_zero] at h; exact h.congr fun n ↦ by ring

private theorem tendsto_erratum4E0_div_sq :
    Tendsto (fun n : ℕ ↦ 2 * (erratum4E0 n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (4 / 9 : ℝ)) := by
  have hm := tendsto_erratum4M_div
  have h1n : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hr1 : Tendsto (fun n : ℕ ↦ (erratum4R1 n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity)
      (fun n ↦ div_le_div_of_nonneg_right (by exact_mod_cast (erratum4_decomp_props n).2.1)
        (sq_nonneg _)) (tendsto_div_sq_of_div hm)
  have hlim : Tendsto (fun n : ℕ ↦
      ((erratum4M n : ℝ) / (n : ℝ)) * ((erratum4M n : ℝ) / (n : ℝ) - 1 / (n : ℝ)) +
        2 * ((erratum4R1 n : ℝ) / (n : ℝ) ^ 2) + 2 * ((erratum4R2 n : ℝ) / (n : ℝ) ^ 2) +
        4 * ((erratum4D2 n : ℝ) / (n : ℝ) ^ 2)) atTop
      (𝓝 ((2 / 3 : ℝ) * (2 / 3 - 0) + 2 * 0 + 2 * 0 + 4 * 0)) :=
    (((hm.mul (hm.sub h1n)).add (hr1.const_mul 2)).add
      ((tendsto_div_sq_of_div tendsto_erratum4R2_div).const_mul 2)).add
      ((tendsto_div_sq_of_div tendsto_erratum4D2_div).const_mul 4)
  rw [show (2 / 3 : ℝ) * (2 / 3 - 0) + 2 * 0 + 2 * 0 + 4 * 0 = 4 / 9 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h2c : (2 * (erratum4M n).choose 2 : ℝ) = (erratum4M n : ℝ) * ((erratum4M n : ℝ) - 1) := by
    have hnat : 2 * (erratum4M n).choose 2 = erratum4M n * (erratum4M n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (erratum4M n)).two_dvd
    rw [← show ((erratum4M n - 1 : ℕ) : ℝ) = (erratum4M n : ℝ) - 1 by
      rw [Nat.cast_sub (by linarith [(erratum4_decomp_props n).1])]; simp]
    exact_mod_cast hnat
  dsimp only [erratum4E0]; push_cast
  rw [show 2 * (((erratum4M n).choose 2 : ℝ) + (erratum4R1 n : ℝ) + (erratum4R2 n : ℝ) +
      2 * (erratum4D2 n : ℝ)) = 2 * ((erratum4M n).choose 2 : ℝ) + 2 * (erratum4R1 n : ℝ) +
      2 * (erratum4R2 n : ℝ) + 4 * (erratum4D2 n : ℝ) by ring, h2c]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

private theorem tendsto_erratum4P_div_sq :
    Tendsto (fun n : ℕ ↦ 2 * (erratum4P n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (4 / 9 : ℝ)) := by
  have he0_top : Tendsto (fun n : ℕ ↦ (erratum4E0 n : ℝ)) atTop atTop := by
    have hsq : Tendsto (fun n : ℕ ↦ (1 / 9 : ℝ) * (n : ℝ) ^ 2) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num)
    refine tendsto_atTop_mono' atTop ?_ hsq
    filter_upwards [tendsto_erratum4E0_div_sq.eventually
      (Ioi_mem_nhds (by norm_num : (2 / 9 : ℝ) < 4 / 9)), eventually_gt_atTop 0] with n hlt hn
    linarith [(lt_div_iff₀ (show (0 : ℝ) < (n : ℝ) ^ 2 by positivity)).mp hlt]
  have hp' : Tendsto (fun n : ℕ ↦ (erratum4P n : ℝ) / (erratum4E0 n : ℝ)) atTop (𝓝 1) :=
    (tendsto_smallestPrimeGe_div he0_top).congr fun n ↦ by simp [erratum4P]
  have hmul := tendsto_erratum4E0_div_sq.mul hp'
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [he0_top.eventually (eventually_gt_atTop (0 : ℝ))] with n he0
  field_simp [he0.ne']

private theorem eventually_primeCountGraph_counts :
    ∀ᶠ n : ℕ in atTop, ∀ [DecidableRel (primeCountGraph n).Adj],
      #(primeCountGraph n).edgeFinset = erratum4P n ∧
        #((primeCountGraph n).cliqueFinset 3) = erratum4Q n := by
  have hs_lim : Tendsto (fun n : ℕ ↦ ((erratum4M n + 2 + erratum4D2 n : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 (2 / 3 : ℝ)) := by
    have h := (tendsto_erratum4M_div.add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) atTop (𝓝 0))).add tendsto_erratum4D2_div
    rw [add_zero, add_zero] at h; exact h.congr fun n ↦ by push_cast; ring
  have hdiff : Tendsto (fun n : ℕ ↦ ((erratum4P n : ℝ) - (erratum4E0 n : ℝ)) / (n : ℝ) ^ 2)
      atTop (𝓝 0) := by
    have h := (tendsto_erratum4P_div_sq.sub tendsto_erratum4E0_div_sq).const_mul (1 / 2 : ℝ)
    rw [sub_self, mul_zero] at h; exact h.congr fun n ↦ by ring
  filter_upwards [hs_lim.eventually (Iio_mem_nhds (by norm_num : (2 / 3 : ℝ) < 3 / 4)),
    hdiff.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 256)),
    eventually_gt_atTop 32] with n hs hd hn32 hdecRel
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let s := erratum4M n + 2 + erratum4D2 n
  let h := (n - s) / 2
  have hs_lt : (s : ℝ) < (3 / 4 : ℝ) * (n : ℝ) := by
    simpa [s] using (div_lt_iff₀ hn_pos).mp hs
  have hs_le_n : s ≤ n := by exact_mod_cast (show (s : ℝ) ≤ (n : ℝ) by linarith)
  have hh_lb : (n : ℝ) / 16 ≤ (h : ℝ) := by
    have : (n : ℝ) / 4 < (n - s : ℕ) := by rw [Nat.cast_sub hs_le_n]; linarith
    have : ((n - s : ℕ) : ℝ) ≤ 2 * (h : ℝ) + 1 := by
      exact_mod_cast (show n - s ≤ 2 * h + 1 by omega)
    have : (32 : ℝ) < (n : ℝ) := by exact_mod_cast hn32
    linarith
  have he0_le : erratum4E0 n ≤ erratum4P n := le_smallestPrimeGe _
  have hb_le : erratum4P n - erratum4E0 n ≤ h * h := by
    have hreal : ((erratum4P n - erratum4E0 n : ℕ) : ℝ) < (1 / 256 : ℝ) * (n : ℝ) ^ 2 := by
      rw [Nat.cast_sub he0_le]; exact (div_lt_iff₀ (by positivity)).mp hd
    have hsq : (1 / 256 : ℝ) * (n : ℝ) ^ 2 ≤ ((h * h : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast (lt_of_lt_of_le hreal hsq).le
  have hdec := erratum4_decomp_props n
  have hedge := @blockGraph_edgeCard n (erratum4M n) (erratum4R1 n) (erratum4R2 n) (erratum4D2 n)
    h (erratum4P n - erratum4E0 n) hdecRel hdec.2.1 hdec.2.2.1 (by omega) hb_le
  have htri := @blockGraph_triangleCard n (erratum4M n) (erratum4R1 n) (erratum4R2 n)
    (erratum4D2 n) h (erratum4P n - erratum4E0 n) hdecRel hdec.1 hdec.2.1 hdec.2.2.1 (by omega)
  refine ⟨?_, ?_⟩
  · rw [show #(primeCountGraph n).edgeFinset = _ from hedge]
    dsimp only [erratum4E0] at he0_le ⊢; omega
  · rw [show #((primeCountGraph n).cliqueFinset 3) = _ from htri, hdec.2.2.2.1]

/-- The graphical density sequence `erratum4Seq` converges to `erratum4Target = 32 / 243`. -/
theorem tendsto_erratum4Seq : Tendsto erratum4Seq atTop (𝓝 erratum4Target) := by
  have hmul := tendsto_erratum4P_div_sq.mul tendsto_erratum4Q_div_cube
  rw [show (4 / 9 : ℝ) * (8 / 27) = erratum4Target by rw [erratum4Target_def]; norm_num] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_primeCountGraph_counts, eventually_gt_atTop 0] with n hcnt hn
  classical
  obtain ⟨he, ht⟩ := hcnt
  rw [erratum4Seq_def, homDensityFin_erratum4Graph hn, he, ht]; ring

/-- Prime rigidity: eventually, every graph in the microcanonical support for
`(K_2 ⊕g K_3, erratum4Seq n)` has exact edge count `erratum4P n` and exact triangle count
`erratum4Q n`. -/
theorem erratum4_prime_rigidity :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G ∈ microcanonicalSet erratum4Graph n (erratum4Seq n) →
        #G.edgeFinset = erratum4P n ∧ #(G.cliqueFinset 3) = erratum4Q n := by
  have hq_gt_sq : ∀ᶠ n : ℕ in atTop, n ^ 2 < erratum4Q n := by
    filter_upwards [tendsto_erratum4Q_div_cube.eventually
      (Ioi_mem_nhds (by norm_num : (1 / 6 : ℝ) < 8 / 27)), eventually_gt_atTop 36] with n hq hn
    have h1 := (lt_div_iff₀ (show (0 : ℝ) < (n : ℝ) ^ 3 by positivity)).mp hq
    have : (36 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact_mod_cast (show (n : ℝ) ^ 2 < (erratum4Q n : ℝ) by nlinarith)
  filter_upwards [eventually_primeCountGraph_counts, hq_gt_sq, eventually_gt_atTop 0] with
      n hcnt hq_sq hn G hdecG hG
  have href : homDensityFin erratum4Graph (primeCountGraph n) =
      (12 * (erratum4P n : ℝ) * (erratum4Q n : ℝ)) / (n : ℝ) ^ 5 := by
    classical
    obtain ⟨he_ref, ht_ref⟩ := hcnt; rw [homDensityFin_erratum4Graph hn, he_ref, ht_ref]
  rw [mem_microcanonicalSet, erratum4Seq_def, homDensityFin_erratum4Graph hn, href] at hG
  have hprod : #G.edgeFinset * #(G.cliqueFinset 3) = erratum4P n * erratum4Q n := by
    have h1 := (div_left_inj₀ (show (0 : ℝ) < (n : ℝ) ^ 5 by positivity).ne').mp hG
    exact_mod_cast (show (#G.edgeFinset : ℝ) * (#(G.cliqueFinset 3) : ℝ) =
      (erratum4P n : ℝ) * (erratum4Q n : ℝ) by linarith)
  have hp_prime : Nat.Prime (erratum4P n) := prime_smallestPrimeGe _
  have hq_prime : Nat.Prime (erratum4Q n) := prime_largestPrimeLe _
  have he_lt_q : #G.edgeFinset < erratum4Q n :=
    lt_of_le_of_lt ((Finset.card_le_card (SimpleGraph.edgeFinset_mono le_top)).trans (by
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
        Nat.choose_two_right, sq]
      exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1)))) hq_sq
  have hq_dvd_t : erratum4Q n ∣ #(G.cliqueFinset 3) := by
    have hdvd : erratum4Q n ∣ #G.edgeFinset * #(G.cliqueFinset 3) := ⟨erratum4P n, by linarith⟩
    rcases hq_prime.dvd_mul.mp hdvd with hqe | hqt
    · rcases eq_or_ne #G.edgeFinset 0 with he0 | hene
      · rw [he0, zero_mul] at hprod
        exact absurd hprod.symm (Nat.mul_pos hp_prime.pos hq_prime.pos).ne'
      · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hene) hqe) (not_le.mpr he_lt_q)
    · exact hqt
  rcases hq_dvd_t with ⟨c, hc⟩
  have hec : #G.edgeFinset * c = erratum4P n :=
    Nat.eq_of_mul_eq_mul_right hq_prime.pos (by rw [mul_assoc, mul_comm c, ← hc]; exact hprod)
  rcases (Nat.dvd_prime hp_prime).mp ⟨c, hec.symm⟩ with he1 | hep
  · exfalso
    have ht0 : #(G.cliqueFinset 3) = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro t ht
      rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at ht
      rcases Finset.card_eq_three.mp ht.2 with ⟨a, b, d, hab, had, hbd, rfl⟩
      have hsub : ({s(a, b), s(a, d), s(b, d)} : Finset (Sym2 (Fin n))) ⊆ G.edgeFinset := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> exact SimpleGraph.mem_edgeFinset.mpr
          (ht.1 (by simp) (by simp) (by assumption))
      have h3 : ({s(a, b), s(a, d), s(b, d)} : Finset (Sym2 (Fin n))).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hab.symm, had, hbd]),
          Finset.card_pair (by simp [hab, had])]
      have := (h3 ▸ Finset.card_le_card hsub : 3 ≤ #G.edgeFinset); omega
    rw [ht0, mul_zero] at hprod
    exact (Nat.mul_pos hp_prime.pos hq_prime.pos).ne' hprod.symm
  · have hc1 : c = 1 :=
      Nat.eq_of_mul_eq_mul_left hp_prime.pos (by rw [hep] at hec; rw [hec, mul_one])
    exact ⟨hep, by rw [hc, hc1, mul_one]⟩

/-- Any graphon with `t(K_2, x) = 4 / 9` and `t(K_3, x) = 8 / 27` is `{0, 1}`-valued a.e. and
therefore has zero graphon entropy `I(x) = 0`. -/
theorem erratum4_graphon_entropy_zero {x : GraphonSpaceI}
    (he : homDensityOnSpace (⊤ : SimpleGraph (Fin 2)) x = 4 / 9)
    (ht : homDensityOnSpace (⊤ : SimpleGraph (Fin 3)) x = 8 / 27) :
    graphonEntropy x = 0 := by
  obtain ⟨W, rfl⟩ := SeparationQuotient.surjective_mk x
  rw [homDensityOnSpace_mk] at he ht
  let μ : Measure (I × I) := (volume : Measure I).prod volume
  have hbound := (DenseGraphLimits.homDensity_top_fin_three_bounds W).1
  rw [ht] at hbound
  have hint1 : Integrable (fun p : I × I ↦ W p.1 p.2) μ := W.integrable_uncurry
  have hint2 : Integrable (fun p : I × I ↦ (W p.1 p.2) ^ 2) μ :=
    Integrable.mono' (integrable_const (1 : ℝ)) (W.measurable.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [(W.mem_Icc p.1 p.2).1, (W.mem_Icc p.1 p.2).2])
  have hsq_le : ∫ p : I × I, (W p.1 p.2) ^ 2 ∂μ ≤ 4 / 9 := by
    rw [← he, homDensity_top_fin_two]
    exact integral_mono hint2 hint1 fun p ↦ by
      nlinarith [(W.mem_Icc p.1 p.2).1, (W.mem_Icc p.1 p.2).2]
  have hpow49 : (4 / 9 : ℝ) ^ ((3 : ℝ) / 2) = 8 / 27 := by
    have hsq : ((4 / 9 : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = (8 / 27 : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4 / 9)]; norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 9) ((3 : ℝ) / 2)]
  have hsq_eq : ∫ p : I × I, (W p.1 p.2) ^ 2 ∂μ = 4 / 9 := by
    refine le_antisymm hsq_le (le_of_not_gt fun hlt ↦ ?_)
    have := Real.rpow_lt_rpow (integral_nonneg fun p ↦ sq_nonneg _) hlt
      (by norm_num : (0 : ℝ) < 3 / 2)
    rw [hpow49] at this; linarith
  have hae0 : (fun p : I × I ↦ W p.1 p.2 - (W p.1 p.2) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun (p : I × I) ↦ show (0 : ℝ) ≤ W p.1 p.2 - (W p.1 p.2) ^ 2 by
        nlinarith [(W.mem_Icc p.1 p.2).1, (W.mem_Icc p.1 p.2).2])
      (hint1.sub hint2)).mp (by
        rw [integral_sub hint1 hint2, ← homDensity_top_fin_two, he, hsq_eq, sub_self])
  have hae_rate : (fun p : I × I ↦ bernoulliRate (1 / 2) (W p.1 p.2)) =ᵐ[μ]
      fun _ ↦ Real.log 2 / 2 := by
    filter_upwards [hae0] with p hp
    have hfac : W p.1 p.2 * (1 - W p.1 p.2) = 0 := by
      change W p.1 p.2 - (W p.1 p.2) ^ 2 = 0 at hp; linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · rw [h0, bernoulliRate_zero_right, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]
      ring
    · rw [show W p.1 p.2 = 1 by linarith, bernoulliRate_one_right, one_div, Real.log_inv]; ring
  rw [graphonEntropy_def, graphonRateOnSpace_mk, graphonRate_def, integral_congr_ae hae_rate]; simp

/-- The microcanonical exponential growth rate along `erratum4Seq` converges to `0`. -/
theorem tendsto_erratum4_microcanonical_log_card :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) *
        Real.log ((microcanonicalSet erratum4Graph n (erratum4Seq n)).ncard : ℝ))
      atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun n ↦
    (1 / (n : ℝ) ^ 2) * Real.log ((microcanonicalSet erratum4Graph n (erratum4Seq n)).ncard : ℝ)
  have ha_eq : a = fun n : ℕ ↦
      Real.log (Nat.card (microcanonicalSet erratum4Graph n (erratum4Seq n)) : ℝ) /
        (n : ℝ) ^ 2 := by
    funext n; simp only [a, Set.ncard_def, Nat.card_coe_set_eq]; ring
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun n ↦ mul_nonneg (by positivity) (Real.log_nonneg (by
    exact_mod_cast Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr
      ((isGraphical_def _ _ _).mp (erratum4Seq_graphical n)))))
  have ha_le_log2 : ∀ n : ℕ, a n ≤ Real.log 2 := fun n ↦ by
    classical
    rw [ha_eq]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]
      exact Real.log_nonneg (by norm_num)
    · have hcard_le :
          Nat.card (microcanonicalSet erratum4Graph n (erratum4Seq n)) ≤ 2 ^ (n ^ 2) :=
        (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans (by
          rw [Nat.card_eq_fintype_card]
          simpa [Fintype.card_pi, sq, pow_mul, mul_comm] using
            (Fintype.card_le_of_injective (fun (G : SimpleGraph (Fin n)) i j ↦ decide (G.Adj i j))
              fun G₁ G₂ h ↦ by
                ext i j; simpa [decide_eq_decide] using congrFun (congrFun h i) j))
      have : Nonempty (microcanonicalSet erratum4Graph n (erratum4Seq n)) :=
        ((isGraphical_def _ _ _).mp (erratum4Seq_graphical n)).to_subtype
      have hlog_le := Real.log_le_log (by exact_mod_cast (Nat.card_pos :
          0 < Nat.card (microcanonicalSet erratum4Graph n (erratum4Seq n))))
        (by exact_mod_cast hcard_le :
          (Nat.card (microcanonicalSet erratum4Graph n (erratum4Seq n)) : ℝ) ≤ (2 : ℝ) ^ (n ^ 2))
      rw [Real.log_pow, Nat.cast_pow] at hlog_le
      exact (div_le_iff₀ (show (0 : ℝ) < (n : ℝ) ^ 2 by positivity)).mpr (by linarith)
  have hlim_le : ∀ η : ℝ, 0 < η → limsup a atTop ≤ η := fun η hη ↦ by
    let K : ℝ → Set GraphonSpaceI := fun ε ↦
      {x : GraphonSpaceI | |homDensityOnSpace (⊤ : SimpleGraph (Fin 2)) x - 4 / 9| ≤ ε ∧
        |homDensityOnSpace (⊤ : SimpleGraph (Fin 3)) x - 8 / 27| ≤ ε}
    have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K ε, -η ≤ graphonEntropy x := by
      by_contra hall; push Not at hall
      choose xs hxsK hxsI using fun k : ℕ ↦ hall (1 / (k + 1 : ℝ)) (by positivity)
      obtain ⟨x₀, _, φ, hφ_mono, hφ_lim⟩ :=
        isCompact_univ.tendsto_subseq (fun k ↦ Set.mem_univ (xs k))
      have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      have hdens : ∀ {m : ℕ} {c : ℝ},
          (∀ k, |homDensityOnSpace (⊤ : SimpleGraph (Fin m)) (xs (φ k)) - c| ≤
            1 / ((φ k : ℝ) + 1)) →
          homDensityOnSpace (⊤ : SimpleGraph (Fin m)) x₀ = c := fun hle ↦ by
        have hEq := tendsto_nhds_unique
          (((continuous_homDensityOnSpace (⊤ : SimpleGraph (Fin _))).continuousAt.tendsto.comp
            hφ_lim).sub tendsto_const_nhds).abs
          (squeeze_zero (fun _ ↦ abs_nonneg _) hle hinv)
        rw [abs_eq_zero] at hEq; linarith
      have hgt : -η < graphonEntropy x₀ := by
        rw [erratum4_graphon_entropy_zero (hdens fun k ↦ (hxsK (φ k)).1)
          (hdens fun k ↦ (hxsK (φ k)).2)]
        linarith
      obtain ⟨k, hk⟩ :=
        (hφ_lim.eventually (lowerSemicontinuous_graphonEntropy x₀ (-η) hgt)).exists
      linarith [hxsI (φ k), show -η < graphonEntropy (xs (φ k)) from hk]
    obtain ⟨ε, hε, hK_ent⟩ := hex_eps
    have hK_closed : IsClosed (K ε) :=
      (isClosed_le ((continuous_homDensityOnSpace _).sub continuous_const).abs
        continuous_const).inter
        (isClosed_le ((continuous_homDensityOnSpace _).sub continuous_const).abs continuous_const)
    have hsub : ∀ᶠ n : ℕ in atTop,
        microcanonicalSet erratum4Graph n (erratum4Seq n) ⊆
          {G : SimpleGraph (Fin n) | SeparationQuotient.mk (finiteGraphGraphon G) ∈ K ε} := by
      filter_upwards [erratum4_prime_rigidity,
        tendsto_erratum4P_div_sq.eventually (Metric.ball_mem_nhds (4 / 9 : ℝ) hε),
        tendsto_erratum4Q_div_cube.eventually (Metric.ball_mem_nhds (8 / 27 : ℝ) hε),
        eventually_gt_atTop 0] with n hrig hp hq hn G hG
      classical
      obtain ⟨hGe, hGt⟩ := hrig G hG
      change |homDensityOnSpace (⊤ : SimpleGraph (Fin 2))
            (SeparationQuotient.mk (finiteGraphGraphon G)) - 4 / 9| ≤ ε ∧
          |homDensityOnSpace (⊤ : SimpleGraph (Fin 3))
            (SeparationQuotient.mk (finiteGraphGraphon G)) - 8 / 27| ≤ ε
      rw [homDensityOnSpace_mk, homDensityOnSpace_mk, homDensity_finiteGraphGraphon _ hn G,
        homDensity_finiteGraphGraphon _ hn G, homDensityFin_top_fin_two,
        homDensityFin_top_fin_three, Fintype.card_fin, hGe, hGt]
      exact ⟨(Real.dist_eq _ _ ▸ Metric.mem_ball.mp hp).le,
        (Real.dist_eq _ _ ▸ Metric.mem_ball.mp hq).le⟩
    have hK_ne : (K ε).Nonempty := by
      obtain ⟨n, hn⟩ := hsub.exists
      exact ⟨SeparationQuotient.mk (finiteGraphGraphon (primeCountGraph n)),
        hn ((mem_microcanonicalSet _).mpr rfl)⟩
    have hup := limsup_div_sq_log_card_le_of_isClosed hK_closed hK_ne
      (fun n ↦ microcanonicalSet erratum4Graph n (erratum4Seq n)) hsub
    rw [← ha_eq] at hup
    let halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩
    have hhp : (halfI : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by dsimp [halfI]; norm_num
    have hinf_lb : ENNReal.ofReal (Real.log 2 / 2 - η) ≤ ⨅ x ∈ K ε, graphonRateENNReal halfI x :=
      le_iInf₂ fun x hx ↦ by
        rw [graphonRateENNReal_of_mem_Ioo hhp]; refine ENNReal.ofReal_le_ofReal ?_
        have := hK_ent x hx; rw [graphonEntropy_def] at this
        change Real.log 2 / 2 - η ≤ graphonRateOnSpace (1 / 2) x; linarith
    obtain ⟨x₀, hx₀⟩ := hK_ne
    have hinf_ne_top : (⨅ x ∈ K ε, graphonRateENNReal halfI x) ≠ ⊤ :=
      ne_top_of_le_ne_top
        (by rw [graphonRateENNReal_of_mem_Ioo hhp]; exact ENNReal.ofReal_ne_top) (iInf₂_le x₀ hx₀)
    have htoReal : Real.log 2 / 2 - η ≤ (⨅ x ∈ K ε, graphonRateENNReal halfI x).toReal := by
      by_cases hpos : 0 ≤ Real.log 2 / 2 - η
      · have h := ENNReal.toReal_mono hinf_ne_top hinf_lb; rwa [ENNReal.toReal_ofReal hpos] at h
      · linarith [ENNReal.toReal_nonneg (a := ⨅ x ∈ K ε, graphonRateENNReal halfI x)]
    linarith
  rw [Metric.tendsto_atTop]; intro ε hε
  have hls : limsup a atTop < ε := lt_of_le_of_lt (hlim_le (ε / 2) (half_pos hε)) (by linarith)
  obtain ⟨N, hN⟩ := (eventually_lt_of_limsup_lt hls
    (isBoundedUnder_of ⟨Real.log 2, ha_le_log2⟩)).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nonneg n)]; exact hN n hn

/-- Every graph in the microcanonical support for `(K_2 ⊕g K_3, erratum4Seq n)` stays uniformly
bounded away in cut distance from the constant graphon `T ^ (1 / 4)`. -/
theorem erratum4_microcanonical_bounded_away :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ G ∈ microcanonicalSet erratum4Graph n (erratum4Seq n),
        c₀ ≤ dist (SeparationQuotient.mk (finiteGraphGraphon G) : GraphonSpaceI)
          (SeparationQuotient.mk (Graphon.const (volume : Measure I)
            ⟨erratum4Target ^ (1 / 4 : ℝ),
              Real.rpow_nonneg (by rw [erratum4Target_def]; norm_num) _,
              Real.rpow_le_one (by rw [erratum4Target_def]; norm_num)
                (by rw [erratum4Target_def]; norm_num) (by norm_num)⟩)) := by
  let pStar : I := ⟨erratum4Target ^ (1 / 4 : ℝ),
    Real.rpow_nonneg (by rw [erratum4Target_def]; norm_num) _,
    Real.rpow_le_one (by rw [erratum4Target_def]; norm_num)
      (by rw [erratum4Target_def]; norm_num) (by norm_num)⟩
  have hpStar_gt : (4 / 9 : ℝ) < (pStar : ℝ) := by
    have hpow : (4 / 9 : ℝ) ^ (4 : ℝ) < erratum4Target := by
      rw [erratum4Target_def, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg (by norm_num) _) hpow
      (by norm_num : (0 : ℝ) < 1 / 4)
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4 / 9),
      show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at h
  set c₀ : ℝ := ((pStar : ℝ) - 4 / 9) / 2
  refine ⟨c₀, by dsimp only [c₀]; linarith, ?_⟩
  filter_upwards [erratum4_prime_rigidity,
    tendsto_erratum4P_div_sq.eventually (Iio_mem_nhds (by dsimp only [c₀]; linarith :
      (4 / 9 : ℝ) < 4 / 9 + c₀)),
    eventually_gt_atTop 0] with n hrig hp hn G hG
  classical
  have hlip := (lipschitzWith_homDensityOnSpace (μ := (volume : Measure I))
    (⊤ : SimpleGraph (Fin 2))).dist_le_mul
    (SeparationQuotient.mk (finiteGraphGraphon G))
    (SeparationQuotient.mk (Graphon.const (volume : Measure I) pStar))
  have hcard2 : ((⊤ : SimpleGraph (Fin 2)).edgeFinset.card : ℝ) = 1 := by
    exact_mod_cast (by decide : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1)
  rw [NNReal.coe_natCast, hcard2, one_mul, Real.dist_eq, homDensityOnSpace_mk,
    homDensityOnSpace_mk, homDensity_finiteGraphGraphon _ hn G, homDensityFin_top_fin_two,
    Fintype.card_fin, (hrig G hG).1, homDensity_const,
    show (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 by decide, pow_one] at hlip
  exact (show c₀ ≤ |2 * (erratum4P n : ℝ) / (n : ℝ) ^ 2 - (pStar : ℝ)| by
    rw [abs_of_neg (by dsimp only [c₀] at *; linarith)]; dsimp only [c₀] at *; linarith).trans hlip

end Papers.arxiv_2107_04351
