module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liangang Ma, "Sequential convergence on the
   space of Borel measures", arXiv:2102.05840, https://arxiv.org/abs/2102.05840. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Metrizable.Basic
public import Papers.arxiv_2102_05840.Defs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Topological Obstructions and Non-Metrizable Convergence Phenomena

This module formalizes in Lean under standard Lean axioms the non-metrizability criteria and
non-metrizable counterexample constructions from Sections 2 and 4 of Liangang Ma,
*Sequential convergence on the space of Borel measures* (`arXiv:2102.05840`).

## Main declarations

- `not_metrizable_of_infinite_disjoint_closed` and `not_metrizable_of_infinite_disjoint_open`:
  Non-metrizability criterion for spaces admitting infinitely many pairwise disjoint nonempty
  closed (or open) sets such that every proper closed (or open) subset meets at most finitely many.
- `exists_not_tendstoSetwise_of_point_outside_proper_closed`: Sharp repaired version of Theorem 2.10
  (`\label{thm5}`), adding the missing point-exclusion hypothesis used in its proof.
- `exists_optionNat_excluded_closed_witness`: Concrete topological witness on `Option ℕ` showing
  the hypotheses of `exists_not_tendstoSetwise_of_point_outside_proper_closed` are jointly
  inhabited.

## Source correspondence

Source: `main.tex` (`arXiv:2102.05840`).

- Theorem 2.10 (`\label{thm5}`, `main.tex:280-286` & `741-770`):
  `exists_not_tendstoSetwise_of_point_outside_proper_closed`,
  `exists_not_tendstoSetwise_of_excluded_closed_subsets`,
  `false_of_infinite_disjoint_open_subsets`,
  `exists_not_tendstoSetwise_of_infinite_disjoint_open`,
  `exists_optionNat_excluded_closed_witness`.
- Corollary 4.6 (`main.tex:774-776`): `not_metrizable_of_infinite_disjoint_closed`,
  `not_metrizable_of_infinite_disjoint_open`,
  `not_metrizable_of_infinite_disjoint_closed_subsets`.

## Formalization notes

See `Papers/arxiv-2102.05840/README.md` (`## Formalization Notes`), `AttainabilityAndErrata.lean`,
and `ZariskiMeasures.lean` for the cofinite topology counterexample to the unguarded statement of
Theorem 2.10 (`\label{thm5}`), the countable algebraically closed field counterexamples to
Corollary 4.7 (`\label{cor1}`), and the formal disproofs of Proposition 4.8 (`\label{pro1}`) and
Proposition 5.8.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2102_05840

section NonMetrizableObstructions

private lemma exists_strictMono_of_not_bddAbove (κ : ℕ → ℕ) (h : ¬ ∃ B : ℕ, ∀ m, κ m ≤ B) :
    ∃ η : ℕ → ℕ, StrictMono η ∧ StrictMono (κ ∘ η) := by
  have hstep : ∀ (n b : ℕ), ∃ m > n, b < κ m := by
    intro n b
    let B := max b ((Finset.range (n + 1)).sup κ)
    have hex : ∃ m, B < κ m := by
      by_contra hall; push Not at hall; exact h ⟨B, hall⟩
    obtain ⟨m, hm⟩ := hex
    refine ⟨m, ?_, (le_max_left b _).trans_lt hm⟩
    by_contra hmn; push Not at hmn
    have hle : κ m ≤ (Finset.range (n + 1)).sup κ :=
      Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn))
    exact not_lt.mpr (hle.trans (le_max_right b _)) hm
  choose next hnext_gt hnext_κ using hstep
  let η : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ next prev (κ prev)
  have hη : StrictMono η := strictMono_nat_of_lt_succ fun j ↦ hnext_gt _ _
  have hκη : StrictMono (κ ∘ η) := strictMono_nat_of_lt_succ fun j ↦ hnext_κ _ _
  exact ⟨η, hη, hκη⟩

/-- Closed-set non-metrizability criterion: a topological space admitting an infinite sequence of
nonempty pairwise disjoint closed sets such that every proper closed subset meets at most finitely
many of them cannot be metrizable. -/
theorem not_metrizable_of_infinite_disjoint_closed {X : Type*} [TopologicalSpace X]
    (A : ℕ → Set X) (hne : ∀ i, (A i).Nonempty) (hcl : ∀ i, IsClosed (A i))
    (hdisj : ∀ ⦃i j⦄, i ≠ j → Disjoint (A i) (A j))
    (hfin : ∀ F : Set X, IsClosed F → F ≠ univ → {i : ℕ | (F ∩ A i).Nonempty}.Finite) :
    ¬ TopologicalSpace.MetrizableSpace X := by
  intro hm
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  choose a ha using hne
  have ha_inj : Function.Injective a := by
    intro i j hij
    by_contra hne_ij
    exact Set.disjoint_left.mp (hdisj hne_ij) (ha i) (hij ▸ ha j)
  by_cases hconv : ∃ (x : X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 x)
  · obtain ⟨x, φ, hφ, hlim⟩ := hconv
    let R : Set X := range fun k ↦ a (φ (k + 2))
    let K : Set X := closure R
    have hne01 : a (φ 0) ≠ a (φ 1) := ha_inj.ne (hφ.injective.ne (by omega))
    obtain ⟨j, hjx⟩ : ∃ j : Fin 2, a (φ j) ≠ x := by
      by_cases h0 : a (φ 0) = x
      · exact ⟨1, fun h1 ↦ hne01 (h0.trans h1.symm)⟩
      · exact ⟨0, h0⟩
    let j' : Fin 2 := 1 - j
    have hjj' : (j : ℕ) ≠ (j' : ℕ) := by fin_cases j <;> simp [j']
    let F : Set X := K ∪ A (φ j')
    have hF_closed : IsClosed F := isClosed_closure.union (hcl (φ j'))
    have hne_univ : F ≠ univ := by
      intro huniv
      have hnotAj' : a (φ j) ∉ A (φ j') :=
        Set.disjoint_left.mp (hdisj (hφ.injective.ne hjj')) (ha (φ j))
      have hmem_F : a (φ j) ∈ F := by rw [huniv]; exact mem_univ _
      have hmem_K : a (φ j) ∈ K := Or.resolve_right hmem_F hnotAj'
      have hnotR : a (φ j) ∉ R := by
        rintro ⟨k, h2⟩
        have hjeq := hφ.injective (ha_inj h2)
        have hj_lt : (j : ℕ) < 2 := j.2
        omega
      rw [Metric.mem_closure_iff] at hmem_K
      have h_choice' : ∀ m : ℕ, ∃ y ∈ R, dist (a (φ j)) y < 1 / ((m : ℝ) + 1) := fun m ↦
        hmem_K (1 / ((m : ℝ) + 1)) (by positivity)
      choose y hyR hydist using h_choice'
      choose κ hκ using fun m ↦ mem_range.mp (hyR m)
      have hdist_κ : Tendsto (fun m ↦ a (φ (κ m + 2))) atTop (𝓝 (a (φ j))) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
        filter_upwards [Filter.eventually_ge_atTop M] with m hm
        have hκm : a (φ (κ m + 2)) = y m := hκ m
        rw [dist_comm, hκm]
        refine lt_trans (hydist m) ?_
        have hpos : 0 < (m : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hpos]
        have : 1 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
        have hMm : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        nlinarith
      by_cases hκ_bdd : ∃ B : ℕ, ∀ m, κ m ≤ B
      · obtain ⟨B, hB⟩ := hκ_bdd
        let T : Set X := (fun k ↦ a (φ (k + 2))) '' (Iic B : Set ℕ)
        have hT_fin : T.Finite := (finite_Iic B).image _
        have hmem_T : a (φ j) ∈ T :=
          hT_fin.isClosed.mem_of_tendsto hdist_κ
            (Eventually.of_forall fun m ↦ ⟨κ m, mem_Iic.mpr (hB m), rfl⟩)
        obtain ⟨k, _, hkeq⟩ := hmem_T
        exact hnotR ⟨k, hkeq⟩
      · obtain ⟨η, hη, hκη⟩ := exists_strictMono_of_not_bddAbove κ hκ_bdd
        have hψ : StrictMono (fun r ↦ κ (η r) + 2) := fun a b hab ↦ by
          dsimp only
          have h1 : κ (η a) < κ (η b) := hκη hab
          omega
        have hlim_x : Tendsto (fun r ↦ a (φ (κ (η r) + 2))) atTop (𝓝 x) :=
          hlim.comp hψ.tendsto_atTop
        have hlim_aj : Tendsto (fun r ↦ a (φ (κ (η r) + 2))) atTop (𝓝 (a (φ j))) :=
          hdist_κ.comp hη.tendsto_atTop
        exact hjx (tendsto_nhds_unique hlim_aj hlim_x)
    have hinf : ¬ {i : ℕ | (F ∩ A i).Nonempty}.Finite := by
      intro hfinF
      have hsub : range (fun k ↦ φ (k + 2)) ⊆ {i : ℕ | (F ∩ A i).Nonempty} := by
        rintro _ ⟨k, rfl⟩
        exact ⟨a (φ (k + 2)), Or.inl (subset_closure ⟨k, rfl⟩), ha (φ (k + 2))⟩
      have hφ2 : StrictMono (fun k ↦ φ (k + 2)) := fun a b hab ↦ hφ (by omega)
      exact (Set.infinite_range_of_injective hφ2.injective) (hfinF.subset hsub)
    exact hinf (hfin F hF_closed hne_univ)
  · let F : Set X := closure (range fun k ↦ a (2 * k))
    have hne_univ : F ≠ univ := by
      intro huniv
      have hmem : a 1 ∈ F := by rw [huniv]; exact mem_univ _
      rw [Metric.mem_closure_iff] at hmem
      have h_choice : ∀ m : ℕ, ∃ y ∈ range (fun k ↦ a (2 * k)),
          dist (a 1) y < 1 / ((m : ℝ) + 1) := fun m ↦
        hmem (1 / ((m : ℝ) + 1)) (by positivity)
      choose y hyR hydist using h_choice
      choose κ hκ using fun m ↦ hyR m
      have hdist_κ : Tendsto (fun m ↦ a (2 * κ m)) atTop (𝓝 (a 1)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
        filter_upwards [Filter.eventually_ge_atTop M] with m hm
        have hκm : a (2 * κ m) = y m := hκ m
        rw [dist_comm, hκm]
        refine lt_trans (hydist m) ?_
        have hpos : 0 < (m : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hpos]
        have : 1 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
        have hMm : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        nlinarith
      by_cases hκ_bdd : ∃ B : ℕ, ∀ m, κ m ≤ B
      · obtain ⟨B, hB⟩ := hκ_bdd
        let T : Set X := (fun k ↦ a (2 * k)) '' (Iic B : Set ℕ)
        have hT_fin : T.Finite := (finite_Iic B).image _
        have hmem_T : a 1 ∈ T :=
          hT_fin.isClosed.mem_of_tendsto hdist_κ
            (Eventually.of_forall fun m ↦ ⟨κ m, mem_Iic.mpr (hB m), rfl⟩)
        obtain ⟨k, _, hkeq⟩ := hmem_T
        have h1eq := ha_inj hkeq
        omega
      · obtain ⟨η, hη, hκη⟩ := exists_strictMono_of_not_bddAbove κ hκ_bdd
        exact hconv ⟨a 1, fun j ↦ 2 * κ (η j),
          (strictMono_mul_left_of_pos zero_lt_two).comp hκη, hdist_κ.comp hη.tendsto_atTop⟩
    have hinf : ¬ {i : ℕ | (F ∩ A i).Nonempty}.Finite := by
      intro hfinF
      have hsub : range (fun k ↦ 2 * k) ⊆ {i : ℕ | (F ∩ A i).Nonempty} := by
        rintro _ ⟨k, rfl⟩
        exact ⟨a (2 * k), subset_closure ⟨k, rfl⟩, ha (2 * k)⟩
      exact (Set.infinite_range_of_injective (strictMono_mul_left_of_pos zero_lt_two).injective)
        (hfinF.subset hsub)
    exact hinf (hfin F isClosed_closure hne_univ)

/-- Open-set non-metrizability criterion: no topological space can admit an infinite sequence of
   nonempty
pairwise disjoint open sets such that every proper open subset meets at most finitely many of them
(hence the hypothesis vacuously implies non-metrizability). -/
theorem not_metrizable_of_infinite_disjoint_open {X : Type*} [TopologicalSpace X]
    (U : ℕ → Set X) (hne : ∀ i, (U i).Nonempty) (hop : ∀ i, IsOpen (U i))
    (hdisj : ∀ ⦃i j⦄, i ≠ j → Disjoint (U i) (U j))
    (hfin : ∀ G : Set X, IsOpen G → G ≠ univ → {i : ℕ | (G ∩ U i).Nonempty}.Finite) :
    ¬ TopologicalSpace.MetrizableSpace X := by
  intro _
  let G : Set X := ⋃ i : ℕ, U (i + 1)
  have hG_open : IsOpen G := isOpen_iUnion fun i ↦ hop (i + 1)
  have hG_ne : G ≠ univ := by
    intro huniv
    obtain ⟨x₀, hx₀⟩ := hne 0
    have hx₀G : x₀ ∈ G := huniv ▸ mem_univ x₀
    rw [mem_iUnion] at hx₀G
    obtain ⟨i, hi⟩ := hx₀G
    exact Set.disjoint_left.mp (hdisj (Nat.succ_ne_zero i).symm) hx₀ hi
  have hinf : ¬ {i : ℕ | (G ∩ U i).Nonempty}.Finite := by
    intro hfinG
    have hsub : range (fun i : ℕ ↦ i + 1) ⊆ {i : ℕ | (G ∩ U i).Nonempty} := by
      rintro _ ⟨i, rfl⟩
      obtain ⟨x, hx⟩ := hne (i + 1)
      exact ⟨x, mem_iUnion.mpr ⟨i, hx⟩, hx⟩
    exact (Set.infinite_range_of_injective (add_left_injective 1)) (hfinG.subset hsub)
  exact hinf (hfin G hG_open hG_ne)

/-- If a topological space `X` admits an infinite sequence of
nonempty pairwise disjoint closed sets `A i`, every proper closed subset meets at most finitely many
`A i`, and there exists a point `a₀` outside every proper closed subset, then there exist Borel
probability measures `ν n` and `μ` converging on every open and every closed set while failing to
converge setwisely. -/
theorem exists_not_tendstoSetwise_of_point_outside_proper_closed {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : ℕ → Set X) (hne : ∀ i, (A i).Nonempty) (hcl : ∀ i, IsClosed (A i))
    (hdisj : ∀ ⦃i j⦄, i ≠ j → Disjoint (A i) (A j))
    (hfin : ∀ F : Set X, IsClosed F → F ≠ univ → {i : ℕ | (F ∩ A i).Nonempty}.Finite)
    (a₀ : X) (ha₀ : ∀ F : Set X, IsClosed F → F ≠ univ → a₀ ∉ F) :
    ∃ (ν : ℕ → Measure X) (μ : Measure X),
      (∀ n, IsProbabilityMeasure (ν n)) ∧ IsProbabilityMeasure μ ∧
      (∀ B : Set X, IsOpen B → Tendsto (fun n ↦ ν n B) atTop (𝓝 (μ B))) ∧
      (∀ F : Set X, IsClosed F → Tendsto (fun n ↦ ν n F) atTop (𝓝 (μ F))) ∧
      ¬ TendstoSetwise ν μ := by
  choose a ha using hne
  let ν : ℕ → Measure X := fun n ↦
    ENNReal.ofReal ((n : ℝ) / ((n : ℝ) + 1)) • Measure.dirac (a n) +
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) • Measure.dirac a₀
  let μ : Measure X := Measure.dirac a₀
  have hprob_ν : ∀ n : ℕ, IsProbabilityMeasure (ν n) := fun n ↦ by
    constructor
    have h1 : (n : ℝ) / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) = 1 := by
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    simp only [ν, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, indicator_of_mem,
      Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), h1, ENNReal.ofReal_one]
  have hclosed_lim : ∀ F : Set X, IsClosed F → Tendsto (fun n ↦ ν n F) atTop (𝓝 (μ F)) := by
    intro F hF
    by_cases hFuniv : F = univ
    · subst hFuniv
      have h1 : ∀ n, ν n univ = 1 := fun n ↦ (hprob_ν n).measure_univ
      simp_rw [h1]
      simp [μ]
    · have ha₀F : a₀ ∉ F := ha₀ F hF hFuniv
      have hfinF : {i : ℕ | (F ∩ A i).Nonempty}.Finite := hfin F hF hFuniv
      obtain ⟨N, hN⟩ := hfinF.bddAbove
      refine tendsto_atTop_of_eventually_const (i₀ := N + 1) fun n hn ↦ ?_
      have hanF : a n ∉ F := by
        intro haF
        have hle := hN ⟨a n, haF, ha n⟩
        omega
      simp [ν, μ, add_apply, Measure.dirac_apply' _ hF.measurableSet, hanF, ha₀F]
  have hopen_lim : ∀ B : Set X, IsOpen B → Tendsto (fun n ↦ ν n B) atTop (𝓝 (μ B)) := by
    intro B hB
    have hcl_compl := hclosed_lim Bᶜ hB.isClosed_compl
    have hcompl_eq : ∀ (ρ : Measure X) [IsProbabilityMeasure ρ],
        ρ B = 1 - ρ Bᶜ := fun ρ _ ↦ by
      have hadd := measure_add_measure_compl (μ := ρ) hB.measurableSet
      rw [measure_univ] at hadd
      exact ENNReal.eq_sub_of_add_eq (measure_ne_top ρ Bᶜ) hadd
    have hcompl_real := (tendsto_measure_iff_tendsto_measureReal Bᶜ).mp hcl_compl
    refine (tendsto_measure_iff_tendsto_measureReal B).mpr ?_
    have hreal_eq : ∀ (ρ : Measure X) [IsProbabilityMeasure ρ],
        ρ.real B = 1 - ρ.real Bᶜ := fun ρ _ ↦ by
      have hadd := measureReal_add_measureReal_compl (μ := ρ) hB.measurableSet
      rw [probReal_univ] at hadd
      linarith
    simp_rw [hreal_eq]
    exact tendsto_const_nhds.sub hcompl_real
  have hnot_set : ¬ TendstoSetwise ν μ := by
    intro hset
    let U : Set X := ⋃ i : ℕ, A i
    have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun i ↦ (hcl i).measurableSet
    have ha₀U : a₀ ∉ U := by
      rw [mem_iUnion]; rintro ⟨i, hi⟩
      have hAi_ne : A i ≠ univ := by
        intro huniv
        have hdisj' := hdisj (Nat.succ_ne_zero i).symm
        by_cases hi0 : i = 0
        · subst hi0
          rw [huniv, univ_disjoint] at hdisj'
          have h1 := ha 1
          rw [hdisj'] at h1; exact h1
        · have hdisj'' := hdisj hi0
          rw [huniv, univ_disjoint] at hdisj''
          have h0 := ha 0
          rw [hdisj''] at h0; exact h0
      exact ha₀ (A i) (hcl i) hAi_ne hi
    have hanU : ∀ n : ℕ, a n ∈ U := fun n ↦ mem_iUnion.mpr ⟨n, ha n⟩
    have hlimU := tendstoSetwise_iff_forall_measurableSet_ennreal.mp hset U hU_meas
    have hval : ∀ n : ℕ, ν n U = ENNReal.ofReal ((n : ℝ) / ((n : ℝ) + 1)) := fun n ↦ by
      simp [ν, add_apply, Measure.dirac_apply' _ hU_meas, hanU n, ha₀U]
    have hlim1 : Tendsto (fun n : ℕ ↦ ν n U) atTop (𝓝 1) := by
      simp_rw [hval]
      have hr : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        have heq : ∀ n : ℕ, (n : ℝ) / ((n : ℝ) + 1) = 1 - 1 / ((n : ℝ) + 1) := fun n ↦ by
          have hn : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hn]; ring
        simp_rw [heq]
        have hsub0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub
            (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        simpa using hsub0
      simpa only [Function.comp_def, ENNReal.ofReal_one] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
    have hμU : μ U = 0 := by simp [μ, Measure.dirac_apply' _ hU_meas, ha₀U]
    rw [hμU] at hlimU
    exact zero_ne_one (tendsto_nhds_unique hlimU hlim1)
  exact ⟨ν, μ, hprob_ν, inferInstance, hopen_lim, hclosed_lim, hnot_set⟩

/-- Concrete topological witness on `Option ℕ` equipped with the
topology whose closed sets are `Set.univ` and finite subsets of `Set.range some` satisfies all
hypotheses with closed singletons `{some i}` and excluded point `none`. -/
theorem exists_optionNat_excluded_closed_witness :
    ∃ (τ : TopologicalSpace (Option ℕ)),
      let _ := τ
      (∃ A : ℕ → Set (Option ℕ), (∀ i, (A i).Nonempty) ∧ (∀ i, IsClosed (A i)) ∧
        ∀ ⦃i j⦄, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ F : Set (Option ℕ), IsClosed F → F ≠ univ →
        {i : ℕ | (F ∩ (fun i ↦ ({some i} : Set (Option ℕ))) i).Nonempty}.Finite) ∧
      (∀ F : Set (Option ℕ), IsClosed F → F ≠ univ → (none : Option ℕ) ∉ F) := by
  let τ : TopologicalSpace (Option ℕ) :=
    { IsOpen := fun U ↦ U = ∅ ∨ ∃ s : Set ℕ, s.Finite ∧ U = (some '' s)ᶜ
      isOpen_univ := Or.inr ⟨∅, finite_empty, by simp⟩
      isOpen_inter := by
        rintro U₁ U₂ (rfl | ⟨s₁, hs₁, rfl⟩) (rfl | ⟨s₂, hs₂, rfl⟩)
        · left; exact empty_inter _
        · left; exact empty_inter _
        · left; exact inter_empty _
        · right; exact ⟨s₁ ∪ s₂, hs₁.union hs₂, by rw [image_union, compl_union]⟩
      isOpen_sUnion := by
        intro K hK
        by_cases hne : ∃ U ∈ K, U ≠ ∅
        · obtain ⟨U₀, hU₀K, hU₀ne⟩ := hne
          rcases hK U₀ hU₀K with rfl | ⟨s₀, hs₀, rfl⟩
          · exact absurd rfl hU₀ne
          · right
            refine ⟨{n : ℕ | ∀ U ∈ K, U ≠ ∅ → some n ∉ U}, hs₀.subset fun n hn ↦ ?_, ?_⟩
            · by_contra hns₀
              exact hn _ hU₀K hU₀ne (by simp [hns₀])
            · ext x; cases x with
              | none =>
                simp only [mem_sUnion, mem_compl_iff, mem_image, reduceCtorEq, and_false,
                  exists_false, not_false_eq_true, iff_true]
                refine ⟨(some '' s₀)ᶜ, hU₀K, by simp⟩
              | some n =>
                simp only [mem_sUnion, mem_compl_iff, mem_image, Option.some.injEq,
                  exists_eq_right, mem_ofPred_eq, not_forall, not_not]
                exact ⟨fun ⟨U, hUK, hnx⟩ ↦ ⟨U, hUK, fun he ↦ by simp [he] at hnx, hnx⟩,
                  fun ⟨U, hUK, _, hnx⟩ ↦ ⟨U, hUK, hnx⟩⟩
        · push Not at hne; left; ext x; simp only [mem_sUnion, mem_empty_iff_false, iff_false]
          rintro ⟨U, hUK, hxU⟩; exact absurd (hne U hUK ▸ hxU) (notMem_empty x) }
  let _ := τ
  have hcl_iff : ∀ F : Set (Option ℕ), IsClosed F ↔
      F = univ ∨ ∃ s : Set ℕ, s.Finite ∧ F = some '' s := fun F ↦ by
    rw [← isOpen_compl_iff]
    change Fᶜ = ∅ ∨ (∃ s : Set ℕ, s.Finite ∧ Fᶜ = (some '' s)ᶜ) ↔ _
    simp only [compl_empty_iff, compl_inj_iff]
  refine ⟨τ, ⟨fun i ↦ {some i}, fun i ↦ singleton_nonempty _, fun i ↦ (hcl_iff _).mpr
    (Or.inr ⟨{i}, finite_singleton i, image_singleton.symm⟩),
    fun i j hij ↦ disjoint_singleton.mpr ((Option.some_injective ℕ).ne hij)⟩,
    fun F hF hFne ↦ ?_, fun F hF hFne ↦ ?_⟩
  · rcases (hcl_iff F).mp hF with rfl | ⟨s, hs, rfl⟩
    · exact absurd rfl hFne
    · refine hs.subset fun i ⟨x, ⟨m, hm, hmx⟩, hxi⟩ ↦ ?_
      rw [mem_singleton_iff] at hxi
      exact (Option.some.inj (hmx.trans hxi)) ▸ hm
  · rcases (hcl_iff F).mp hF with rfl | ⟨s, _, rfl⟩
    · exact absurd rfl hFne
    · simp

private lemma finite_inter_of_no_infinite_disjoint_closed_subsets {X : Type*} [TopologicalSpace X]
    {A : ℕ → Set X} (hcl : ∀ i, IsClosed (A i))
    (hdisj : ∀ ⦃i j⦄, i ≠ j → Disjoint (A i) (A j))
    {F : Set X} (hF : IsClosed F)
    (hno : ¬ ∃ B : ℕ → Set X, (∀ i, B i ⊆ F) ∧ (∀ i, (B i).Nonempty) ∧
      (∀ i, IsClosed (B i)) ∧ (∀ ⦃i j⦄, i ≠ j → Disjoint (B i) (B j))) :
    {i : ℕ | (F ∩ A i).Nonempty}.Finite := by
  by_contra hinf
  have : Infinite {i : ℕ | (F ∩ A i).Nonempty} := Set.infinite_coe_iff.mpr hinf
  let φ : ℕ ↪ {i : ℕ | (F ∩ A i).Nonempty} := Infinite.natEmbedding _
  refine hno ⟨fun k ↦ F ∩ A (φ k).1, fun _ ↦ inter_subset_left, fun k ↦ (φ k).2,
    fun k ↦ hF.inter (hcl (φ k).1), fun j k hjk ↦ ?_⟩
  have hne : (φ j).1 ≠ (φ k).1 := fun h ↦ hjk (φ.injective (Subtype.ext h))
  exact (hdisj hne).mono inter_subset_right inter_subset_right

/-- Corollary 4.6 (`main.tex:774-776`): a topological space admitting an infinite sequence of
nonempty pairwise disjoint closed sets such that no proper closed subset contains infinitely
many pairwise disjoint nonempty closed subsets cannot be metrizable. -/
theorem not_metrizable_of_infinite_disjoint_closed_subsets {X : Type*} [TopologicalSpace X]
    (A : ℕ → Set X) (hne : ∀ i, (A i).Nonempty) (hcl : ∀ i, IsClosed (A i))
    (hdisj : ∀ ⦃i j⦄, i ≠ j → Disjoint (A i) (A j))
    (hfin : ∀ F : Set X, IsClosed F → F ≠ univ →
      ¬ ∃ B : ℕ → Set X, (∀ i, B i ⊆ F) ∧ (∀ i, (B i).Nonempty) ∧
        (∀ i, IsClosed (B i)) ∧ (∀ ⦃i j⦄, i ≠ j → Disjoint (B i) (B j))) :
    ¬ TopologicalSpace.MetrizableSpace X :=
  not_metrizable_of_infinite_disjoint_closed A hne hcl hdisj fun F hF hFne ↦
    finite_inter_of_no_infinite_disjoint_closed_subsets hcl hdisj hF (hfin F hF hFne)

/-- Open-set parenthetical vacuity in Theorem 2.10 (`\label{thm5}`, `main.tex:280-286`): any
topological space admitting infinitely many pairwise disjoint nonempty open sets `U i` has a
proper open subset `⋃ i, U (i + 1)` containing infinitely many pairwise disjoint nonempty open
subsets. -/
theorem false_of_infinite_disjoint_open_subsets {X : Type*} [TopologicalSpace X]
    (U : ℕ → Set X) (hne : ∀ i, (U i).Nonempty) (hop : ∀ i, IsOpen (U i))
    (hdisj : ∀ ⦃i j⦄, i ≠ j → Disjoint (U i) (U j))
    (hfin : ∀ G : Set X, IsOpen G → G ≠ univ →
      ¬ ∃ B : ℕ → Set X, (∀ i, B i ⊆ G) ∧ (∀ i, (B i).Nonempty) ∧
        (∀ i, IsOpen (B i)) ∧ (∀ ⦃i j⦄, i ≠ j → Disjoint (B i) (B j))) :
    False := by
  let G : Set X := ⋃ i : ℕ, U (i + 1)
  have hG_open : IsOpen G := isOpen_iUnion fun i ↦ hop (i + 1)
  have hG_ne : G ≠ univ := by
    intro huniv
    obtain ⟨x₀, hx₀⟩ := hne 0
    have hx₀G : x₀ ∈ G := huniv ▸ mem_univ x₀
    rw [mem_iUnion] at hx₀G
    obtain ⟨i, hi⟩ := hx₀G
    exact Set.disjoint_left.mp (hdisj (Nat.succ_ne_zero i).symm) hx₀ hi
  exact hfin G hG_open hG_ne ⟨fun i ↦ U (i + 1), fun i ↦ subset_iUnion (fun k ↦ U (k + 1)) i,
    fun i ↦ hne (i + 1), fun i ↦ hop (i + 1),
    fun i j hij ↦ hdisj (Nat.succ_injective.ne hij)⟩

/-- Open-set parenthetical case of Theorem 2.10 (`\label{thm5}`, `main.tex:280-286`), deduced
vacuously from `false_of_infinite_disjoint_open_subsets`. -/
theorem exists_not_tendstoSetwise_of_infinite_disjoint_open {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X]
    (U : ℕ → Set X) (hne : ∀ i, (U i).Nonempty) (hop : ∀ i, IsOpen (U i))
    (hdisj : ∀ ⦃i j⦄, i ≠ j → Disjoint (U i) (U j))
    (hfin : ∀ G : Set X, IsOpen G → G ≠ univ →
      ¬ ∃ B : ℕ → Set X, (∀ i, B i ⊆ G) ∧ (∀ i, (B i).Nonempty) ∧
        (∀ i, IsOpen (B i)) ∧ (∀ ⦃i j⦄, i ≠ j → Disjoint (B i) (B j))) :
    ∃ (ν : ℕ → Measure X) (μ : Measure X),
      (∀ n, IsProbabilityMeasure (ν n)) ∧ IsProbabilityMeasure μ ∧
      (∀ B : Set X, IsOpen B → Tendsto (fun n ↦ ν n B) atTop (𝓝 (μ B))) ∧
      (∀ F : Set X, IsClosed F → Tendsto (fun n ↦ ν n F) atTop (𝓝 (μ F))) ∧
      ¬ TendstoSetwise ν μ :=
  False.elim (false_of_infinite_disjoint_open_subsets U hne hop hdisj hfin)

/-- Theorem 2.10 (`\label{thm5}`, `main.tex:280-286`) with the literal proper-closed-subset
disjoint-family exclusion hypothesis and the point-exclusion hypothesis `a₀ ∉ F`. -/
theorem exists_not_tendstoSetwise_of_excluded_closed_subsets {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : ℕ → Set X) (hne : ∀ i, (A i).Nonempty) (hcl : ∀ i, IsClosed (A i))
    (hdisj : ∀ ⦃i j⦄, i ≠ j → Disjoint (A i) (A j))
    (hfin : ∀ F : Set X, IsClosed F → F ≠ univ →
      ¬ ∃ B : ℕ → Set X, (∀ i, B i ⊆ F) ∧ (∀ i, (B i).Nonempty) ∧
        (∀ i, IsClosed (B i)) ∧ (∀ ⦃i j⦄, i ≠ j → Disjoint (B i) (B j)))
    (a₀ : X) (ha₀ : ∀ F : Set X, IsClosed F → F ≠ univ → a₀ ∉ F) :
    ∃ (ν : ℕ → Measure X) (μ : Measure X),
      (∀ n, IsProbabilityMeasure (ν n)) ∧ IsProbabilityMeasure μ ∧
      (∀ B : Set X, IsOpen B → Tendsto (fun n ↦ ν n B) atTop (𝓝 (μ B))) ∧
      (∀ F : Set X, IsClosed F → Tendsto (fun n ↦ ν n F) atTop (𝓝 (μ F))) ∧
      ¬ TendstoSetwise ν μ :=
  exists_not_tendstoSetwise_of_point_outside_proper_closed A hne hcl hdisj
    (fun F hF hFne ↦
      finite_inter_of_no_infinite_disjoint_closed_subsets hcl hdisj hF (hfin F hF hFne))
    a₀ ha₀

end NonMetrizableObstructions

end Papers.arxiv_2102_05840
