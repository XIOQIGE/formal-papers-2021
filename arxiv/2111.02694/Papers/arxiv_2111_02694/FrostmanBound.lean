module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hiroki Takahasi, "Hausdorff dimension of sets with restricted, slowly growing partial quotients",
arXiv:2111.02694v1, https://arxiv.org/abs/2111.02694v1, Proc. Amer. Math. Soc. (2023),
DOI: https://doi.org/10.1090/proc/15579. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2111_02694.MoranFractal
public import PaperLib.MeasureTheory.Geometric.MeasureDimension

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.UniformOn

/-!
# Frostman Measure and Hausdorff Dimension Lower Bound for $G(B, f)$

Formalizes the mass-distribution argument in Section 4 of Takahasi (`arXiv:2111.02694v1`):
extracts a weak* accumulation point $\nu$ of uniform discrete measures on the Moran cylinders
$\Omega_M$ supported on $\Lambda \subseteq G(B, f)$, proves the cylinder and Euclidean ball mass
upper bounds (Eqs. (4.10)–(4.11)) at the target radius scale $r_M$
(Eq. (4.8)), deduces the lower pointwise dimension bound
$\underline{d}_\nu(x) \ge \tau(B)/2 - \varepsilon$ (Eq. (4.7)), and concludes
$\dim_{\mathrm{H}} G(B, f) \ge \tau(B)/2$.

## Main declarations

- `moranFrostmanMeasure`, `isProbabilityMeasure_moranFrostmanMeasure`,
  `moranFrostmanMeasure_limitSet_eq_one`, `moranFrostmanMeasure_cylinder_le`:
  weak* limit probability measure $\nu$ on $\Lambda$ and cylinder mass bound Eq. (4.11).
- `moranRadius`, `moranRadius_le_diam_cylinder`, `moranFrostmanMeasure_ball_le_four_mul`:
  target radius scale $r_M$ (Eq. (4.8)) and ball covering bound Eq. (4.10).
- `moranFrostmanMeasure_le_lowerPointwiseDim`,
  `dimH_slowlyGrowingPartialQuotientSet_ge_sub`, `dimH_slowlyGrowingPartialQuotientSet_ge`:
  pointwise dimension bound Eq. (4.7) and Hausdorff dimension lower bound
  $\dim_{\mathrm{H}} G(B, f) \ge \tau(B)/2$.

## Source correspondence

In `main.tex` (`arXiv:2111.02694v1`):
- Section 4 (*Proof of Theorem 1*, Eq. (4.1) and Eqs. (4.7)–(4.11)): `moranFrostmanMeasure`,
  `moranRadius`, `moranFrostmanMeasure_ball_le_four_mul`,
  `moranFrostmanMeasure_le_lowerPointwiseDim`,
  `dimH_slowlyGrowingPartialQuotientSet_ge_sub`, `dimH_slowlyGrowingPartialQuotientSet_ge`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory NNReal Topology

namespace Papers.arxiv_2111_02694

open GenContFract PaperLib.GenContFract

/-! ### Frostman Weak* Limit Measure, Covering Bound, and Pointwise Dimension -/

section FrostmanMeasure

private noncomputable def moranCodeWitness {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {f : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2)
    {M : ℕ} (hM : moranMult B f ε 0 ≤ M) (ω : moranCodeFinset B f ε M) :
    Set.Icc (0 : ℝ) 1 :=
  let h := exists_mem_closedCylinder_inter_moranLimitSet hτ hε0 hε hM ω.2
  ⟨Classical.choose h, moranLimitSet_subset_Icc hτ hε0 hε (Classical.choose_spec h).2⟩

private lemma moranCodeWitness_mem_closedCylinder {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {f : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2)
    {M : ℕ} (hM : moranMult B f ε 0 ≤ M) (ω : moranCodeFinset B f ε M) :
    (moranCodeWitness hτ hε0 hε hM ω : ℝ) ∈
      closedCylinder (moranDigitSeq (moranMult B f ε) (moranWordLen B ε) ω.1)
        (cumLen (moranMult B f ε) (moranWordLen B ε) M) :=
  (Classical.choose_spec (exists_mem_closedCylinder_inter_moranLimitSet hτ hε0 hε hM ω.2)).1

private lemma moranCodeWitness_mem_moranLimitSet {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {f : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2)
    {M : ℕ} (hM : moranMult B f ε 0 ≤ M) (ω : moranCodeFinset B f ε M) :
    (moranCodeWitness hτ hε0 hε hM ω : ℝ) ∈ moranLimitSet B f ε :=
  (Classical.choose_spec (exists_mem_closedCylinder_inter_moranLimitSet hτ hε0 hε hM ω.2)).2

private noncomputable def moranApproxProbMeasure {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    (f : ℕ → ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) (n : ℕ) :
    ProbabilityMeasure (Set.Icc (0 : ℝ) 1) := by
  classical
  let M := moranMult B f ε 0 + n
  have : Nonempty (moranCodeFinset B f ε M) :=
    Finset.Nonempty.coe_sort (nonempty_moranCodeFinset hτ hε0 hε M)
  let p : Measure (moranCodeFinset B f ε M) := ProbabilityTheory.uniformOn Set.univ
  have : IsProbabilityMeasure p :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let φ : moranCodeFinset B f ε M → Set.Icc (0 : ℝ) 1 :=
    moranCodeWitness hτ hε0 hε (Nat.le_add_right _ n)
  refine ⟨p.map φ, ⟨?_⟩⟩
  rw [Measure.map_apply (measurable_of_countable φ) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]

private noncomputable def moranFrostmanSubData {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    (f : ℕ → ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) :
    Σ' (ν₀ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) (ψ : ℕ → ℕ),
      StrictMono ψ ∧
        Tendsto (fun n ↦ moranApproxProbMeasure hτ f hε0 hε (ψ n)) atTop (𝓝 ν₀) := by
  have hcomp : IsCompact (Set.univ : Set (ProbabilityMeasure (Set.Icc (0 : ℝ) 1))) :=
    isCompact_univ
  have hex := hcomp.tendsto_subseq (fun n ↦ Set.mem_univ (moranApproxProbMeasure hτ f hε0 hε n))
  exact ⟨Classical.choose hex, Classical.choose (Classical.choose_spec hex).2,
    (Classical.choose_spec (Classical.choose_spec hex).2).1,
    (Classical.choose_spec (Classical.choose_spec hex).2).2⟩

/-- Weak* accumulation point $\nu$ of the discrete uniform distributions $\nu_M$ pushed forward to
$\mathbb{R}$ (Eq. (4.7)). -/
noncomputable def moranFrostmanMeasure {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    (f : ℕ → ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) :
    Measure ℝ :=
  ((moranFrostmanSubData hτ f hε0 hε).1 : Measure (Set.Icc (0 : ℝ) 1)).map Subtype.val

private lemma blockNormSum_pos_local {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) (m : ℕ) :
    0 < blockNormSum B ε m := by
  rw [blockNormSum_def]
  exact lt_of_lt_of_le zero_lt_one (one_le_sum_measureBlockFinset_rpow hτ hε0 hε m)

lemma isProbabilityMeasure_moranFrostmanMeasure {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    (f : ℕ → ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) :
    IsProbabilityMeasure (moranFrostmanMeasure hτ f hε0 hε) := by
  dsimp only [moranFrostmanMeasure]
  have : IsProbabilityMeasure
      ((moranFrostmanSubData hτ f hε0 hε).1 : Measure (Set.Icc (0 : ℝ) 1)) :=
    (moranFrostmanSubData hτ f hε0 hε).1.2
  refine ⟨?_⟩
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- Full measure $\nu(\Lambda) = 1$ on the compact Moran fractal $\Lambda$. -/
theorem moranFrostmanMeasure_limitSet_eq_one {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    (f : ℕ → ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) :
    moranFrostmanMeasure hτ f hε0 hε (moranLimitSet B f ε) = 1 := by
  have := isProbabilityMeasure_moranFrostmanMeasure hτ f hε0 hε
  let ν₀ := (moranFrostmanSubData hτ f hε0 hε).1
  let ψ := (moranFrostmanSubData hτ f hε0 hε).2.1
  have htend := (moranFrostmanSubData hτ f hε0 hε).2.2.2
  let Λ_sub : Set (Set.Icc (0 : ℝ) 1) := Subtype.val ⁻¹' moranLimitSet B f ε
  have hΛ_closed : IsClosed Λ_sub :=
    (isCompact_moranLimitSet B f ε).isClosed.preimage continuous_subtype_val
  have happrox_one :
      ∀ n : ℕ, (moranApproxProbMeasure hτ f hε0 hε (ψ n) : Measure _) Λ_sub = 1 := by
    intro n
    let M := moranMult B f ε 0 + ψ n
    have : Nonempty (moranCodeFinset B f ε M) :=
      Finset.Nonempty.coe_sort (nonempty_moranCodeFinset hτ hε0 hε M)
    let p : Measure (moranCodeFinset B f ε M) := ProbabilityTheory.uniformOn Set.univ
    have : IsProbabilityMeasure p :=
      ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    let φ : moranCodeFinset B f ε M → Set.Icc (0 : ℝ) 1 :=
      moranCodeWitness hτ hε0 hε (Nat.le_add_right _ (ψ n))
    have hpre : φ ⁻¹' Λ_sub = Set.univ := by
      ext ω
      simp only [Set.mem_preimage, Λ_sub, φ, Set.mem_univ, iff_true]
      exact moranCodeWitness_mem_moranLimitSet hτ hε0 hε _ ω
    change (p.map φ) Λ_sub = 1
    rw [Measure.map_apply (measurable_of_countable φ) hΛ_closed.measurableSet, hpre, measure_univ]
  have hlimsup : atTop.limsup
      (fun n ↦ (moranApproxProbMeasure hτ f hε0 hε (ψ n) : Measure _) Λ_sub) ≤
      (ν₀ : Measure _) Λ_sub :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto htend hΛ_closed
  simp_rw [happrox_one, limsup_const] at hlimsup
  have hmap_eq : moranFrostmanMeasure hτ f hε0 hε (moranLimitSet B f ε) = (ν₀ : Measure _) Λ_sub :=
    Measure.map_apply measurable_subtype_coe (isCompact_moranLimitSet B f ε).measurableSet
  rw [hmap_eq]
  exact le_antisymm (prob_le_one) hlimsup

/-- Cylinder mass upper bound (Eq. (4.11)): for $M \ge t_0$ and $\omega \in \Omega_M$,
$\nu(I(\omega)) \le (\#\Omega_M)^{-1}$. -/
theorem moranFrostmanMeasure_cylinder_le {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    (f : ℕ → ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2)
    {M : ℕ} (hM : moranMult B f ε 0 ≤ M)
    {ω : MoranCode (moranMult B f ε) (moranWordLen B ε) M}
    (hω : ω ∈ moranCodeFinset B f ε M) :
    moranFrostmanMeasure hτ f hε0 hε
      (cylinder (moranDigitSeq (moranMult B f ε) (moranWordLen B ε) ω)
        (cumLen (moranMult B f ε) (moranWordLen B ε) M)) ≤
      ENNReal.ofReal (((moranCodeFinset B f ε M).card : ℝ)⁻¹) := by
  classical
  have := isProbabilityMeasure_moranFrostmanMeasure hτ f hε0 hε
  let t := moranMult B f ε
  let ℓ := moranWordLen B ε
  let C := cylinder (moranDigitSeq t ℓ ω) (cumLen t ℓ M)
  let O := openCylinder (moranDigitSeq t ℓ ω) (cumLen t ℓ M)
  have hΛ_inter_sub : moranLimitSet B f ε ∩ C ⊆ O := by
    intro y ⟨hyΛ, hyC⟩
    have hyM2 : y ∈ moranLevelSet B f ε (M + 2) :=
      mem_moranLimitSet_iff.mp hyΛ (M + 2) (by omega)
    obtain ⟨ω', hω', hyω'⟩ := mem_moranLevelSet_iff.mp hyM2
    have hM2 : M ≤ M + 2 := by omega
    have hrest : restrictMoranCode hM2 ω' = ω := by
      by_contra hne
      exact Set.disjoint_left.mp
        (disjoint_closedCylinder_moranCode hτ hε0 hε le_rfl hω hω' hne)
        (cylinder_subset_closedCylinder _ _ hyC) hyω'
    have hlen : cumLen t ℓ M + 2 ≤ cumLen t ℓ (M + 2) := by
      have h1 := cumLen_succ t ℓ M
      have h2 := cumLen_succ t ℓ (M + 1)
      have hM11 : M + 1 + 1 = M + 2 := rfl
      simp only [hM11] at h2
      have := one_le_moranWordLen hτ hε0 hε (blockIndex t M)
      have := one_le_moranWordLen hτ hε0 hε (blockIndex t (M + 1))
      dsimp only [t, ℓ] at *
      omega
    have hsub : closedCylinder (moranDigitSeq t ℓ ω') (cumLen t ℓ (M + 2)) ⊆ O := by
      dsimp only [O]
      rw [← hrest]
      dsimp only [t, ℓ]
      rw [openCylinder_congr fun j hj1 hjM ↦
        moranDigitSeq_congr_restrict (one_le_moranWordLen hτ hε0 hε) hM2 ω' hj1 hjM]
      exact closedCylinder_subset_openCylinder_of_add_two_le hlen
        (fun j _ _ ↦ moranDigitSeq_pos hτ hε0 hε hω' j)
    exact hsub hyω'
  have hC_le_O : moranFrostmanMeasure hτ f hε0 hε C ≤ moranFrostmanMeasure hτ f hε0 hε O := by
    have hcompl0 : moranFrostmanMeasure hτ f hε0 hε (moranLimitSet B f ε)ᶜ = 0 := by
      rw [measure_compl (isCompact_moranLimitSet B f ε).measurableSet (measure_ne_top _ _),
        measure_univ, moranFrostmanMeasure_limitSet_eq_one hτ f hε0 hε, tsub_self]
    calc moranFrostmanMeasure hτ f hε0 hε C
        ≤ moranFrostmanMeasure hτ f hε0 hε (moranLimitSet B f ε ∩ C ∪ (moranLimitSet B f ε)ᶜ) :=
          measure_mono fun y hy ↦ by
            by_cases hyΛ : y ∈ moranLimitSet B f ε
            · exact Or.inl ⟨hyΛ, hy⟩
            · exact Or.inr hyΛ
      _ ≤ moranFrostmanMeasure hτ f hε0 hε (moranLimitSet B f ε ∩ C) +
            moranFrostmanMeasure hτ f hε0 hε (moranLimitSet B f ε)ᶜ := measure_union_le _ _
      _ ≤ moranFrostmanMeasure hτ f hε0 hε O + 0 :=
          add_le_add (measure_mono hΛ_inter_sub) hcompl0.le
      _ = moranFrostmanMeasure hτ f hε0 hε O := add_zero _
  let ν₀ := (moranFrostmanSubData hτ f hε0 hε).1
  let ψ := (moranFrostmanSubData hτ f hε0 hε).2.1
  have hψ_mono := (moranFrostmanSubData hτ f hε0 hε).2.2.1
  have htend := (moranFrostmanSubData hτ f hε0 hε).2.2.2
  let O_sub : Set (Set.Icc (0 : ℝ) 1) := Subtype.val ⁻¹' O
  have hO_open : IsOpen O_sub :=
    (isOpen_openCylinder _ _).preimage continuous_subtype_val
  have hliminf : (ν₀ : Measure _) O_sub ≤
      atTop.liminf (fun n ↦ (moranApproxProbMeasure hτ f hε0 hε (ψ n) : Measure _) O_sub) :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto htend hO_open
  have hev_ub : ∀ᶠ n : ℕ in atTop,
      (moranApproxProbMeasure hτ f hε0 hε (ψ n) : Measure _) O_sub ≤
        ENNReal.ofReal (((moranCodeFinset B f ε M).card : ℝ)⁻¹) := by
    refine (eventually_ge_atTop (M + 2)).mono fun n hn ↦ ?_
    let q := t 0 + ψ n
    have hMq2 : M + 2 ≤ q := by
      have hψn : n ≤ ψ n := hψ_mono.id_le n
      have := one_le_moranMult B f ε 0
      dsimp only [q, t]
      omega
    have hMq : M ≤ q := by omega
    have : Nonempty (moranCodeFinset B f ε q) :=
      Finset.Nonempty.coe_sort (nonempty_moranCodeFinset hτ hε0 hε q)
    let p : Measure (moranCodeFinset B f ε q) := ProbabilityTheory.uniformOn Set.univ
    have : IsProbabilityMeasure p :=
      ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    let φ : moranCodeFinset B f ε q → Set.Icc (0 : ℝ) 1 :=
      moranCodeWitness hτ hε0 hε (Nat.le_add_right _ (ψ n))
    let F_sub : Finset (moranCodeFinset B f ε q) :=
      Finset.univ.filter fun ω' ↦ restrictMoranCode hMq ω'.1 = ω
    have hpre_sub : φ ⁻¹' O_sub ⊆ (F_sub : Set (moranCodeFinset B f ε q)) := by
      intro ω' hω'O
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, F_sub]
      by_contra hne
      have hdisj := disjoint_closedCylinder_moranCode hτ hε0 hε hMq2 hω ω'.2 hne
      have hwit_O : (φ ω' : ℝ) ∈ O := hω'O
      have hwit_C : (φ ω' : ℝ) ∈ closedCylinder (moranDigitSeq t ℓ ω) (cumLen t ℓ M) :=
        cylinder_subset_closedCylinder _ _ (openCylinder_subset_cylinder _ _ hwit_O)
      have hwit_q : (φ ω' : ℝ) ∈ closedCylinder (moranDigitSeq t ℓ ω'.1) (cumLen t ℓ q) :=
        moranCodeWitness_mem_closedCylinder hτ hε0 hε (Nat.le_add_right _ (ψ n)) ω'
      exact Set.disjoint_left.mp hdisj hwit_C hwit_q
    have hF_card : F_sub.card * (moranCodeFinset B f ε M).card =
        (moranCodeFinset B f ε q).card := by
      have hcard_eq : F_sub.card =
          ((moranCodeFinset B f ε q).filter fun ω' ↦ restrictMoranCode hMq ω' = ω).card := by
        refine Finset.card_bij (fun ω' _ ↦ ω'.1)
          (fun ω' hω' ↦ Finset.mem_filter.mpr ⟨ω'.2, (Finset.mem_filter.mp hω').2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun ω' hω' ↦ ⟨⟨ω', (Finset.mem_filter.mp hω').1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω').2⟩, rfl⟩)
      rw [hcard_eq]
      exact card_filter_restrictMoranCode B f ε hMq hω
    have hp_eval : p (F_sub : Set (moranCodeFinset B f ε q)) ≤
        ENNReal.ofReal (((moranCodeFinset B f ε M).card : ℝ)⁻¹) := by
      rw [ProbabilityTheory.uniformOn_univ, Measure.count_apply_finite _ F_sub.finite_toSet]
      have hcard_fsub : F_sub.finite_toSet.toFinset.card = F_sub.card := by
        simp only [Set.Finite.toFinset_ofPred]
        refine Finset.card_bij (fun x _ ↦ x)
          (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
          (fun _ _ _ _ h ↦ h)
          (fun x hx ↦ ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_attach _ x, hx⟩, rfl⟩)
      rw [hcard_fsub, Fintype.card_coe]
      have hM_pos : (0 : ℝ) < (moranCodeFinset B f ε M).card := by
        exact_mod_cast (nonempty_moranCodeFinset hτ hε0 hε M).card_pos
      have hq_pos : (0 : ℝ) < (moranCodeFinset B f ε q).card := by
        exact_mod_cast (nonempty_moranCodeFinset hτ hε0 hε q).card_pos
      have hdiv_eq : ((F_sub.card : ℝ) / (moranCodeFinset B f ε q).card) =
          ((moranCodeFinset B f ε M).card : ℝ)⁻¹ := by
        have hF_real : (F_sub.card : ℝ) * (moranCodeFinset B f ε M).card =
            (moranCodeFinset B f ε q).card := by exact_mod_cast hF_card
        field_simp [hq_pos.ne', hM_pos.ne']
        linarith
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_div_of_pos hq_pos, hdiv_eq]
    change (p.map φ) O_sub ≤ _
    rw [Measure.map_apply (measurable_of_countable φ) hO_open.measurableSet]
    exact (measure_mono hpre_sub).trans hp_eval
  have hO_le : moranFrostmanMeasure hτ f hε0 hε O ≤
      ENNReal.ofReal (((moranCodeFinset B f ε M).card : ℝ)⁻¹) := by
    have hmap_O : moranFrostmanMeasure hτ f hε0 hε O = (ν₀ : Measure _) O_sub :=
      Measure.map_apply measurable_subtype_coe (isOpen_openCylinder _ _).measurableSet
    rw [hmap_O]
    refine hliminf.trans (liminf_le_of_le (h := fun b hb ↦ ?_))
    obtain ⟨_, hbn, hn_ub⟩ := (hb.and hev_ub).exists
    exact hbn.trans hn_ub
  exact hC_le_O.trans hO_le

private noncomputable abbrev moranBlockLyap (B : Set ℕ) (ε : ℝ) (j : ℕ) : ℝ :=
  (gaussLyapunovExponent (blockBernoulliMeasure B ε j)).toReal

private lemma moranBlock_decomp {t : ℕ → ℕ} (ht : ∀ j : ℕ, 1 ≤ t j) {M m s : ℕ}
    (hM : t 0 ≤ M) (hm : m = blockIndex t M) (hs : s = M - blockPrefixCount t m) :
    1 ≤ m ∧ s < t m ∧ M = blockPrefixCount t m + s := by
  have hm1 : 1 ≤ m := hm ▸ one_le_blockIndex_of_t_zero_le ht hM
  have hlo : blockPrefixCount t m ≤ M := hm ▸ blockPrefixCount_le_blockIndex ht M
  have hhi : M < blockPrefixCount t (m + 1) := hm ▸ lt_blockPrefixCount_blockIndex_succ ht M
  rw [blockPrefixCount_succ] at hhi
  exact ⟨hm1, by omega, by omega⟩

/-- Target radius scale $r_M$ (Eq. (4.8)) for $M \ge t_0$. -/
noncomputable def moranRadius (B : Set ℕ) (f : ℕ → ℝ) (ε : ℝ) (M : ℕ) : ℝ :=
  let t := moranMult B f ε
  let ℓ := moranWordLen B ε
  let χ := moranBlockLyap B ε
  let m := blockIndex t M
  let s := M - blockPrefixCount t m
  Real.exp
    (-((t (m - 1) * ℓ (m - 1) : ℝ) * (χ (m - 1) + 3 / (((m - 1 : ℕ) : ℝ) + 1))) -
      (s * ℓ m : ℝ) * (χ m + 2 / ((m : ℝ) + 1)))

lemma moranRadius_pos (B : Set ℕ) (f : ℕ → ℝ) (ε : ℝ) (M : ℕ) :
    0 < moranRadius B f ε M :=
  Real.exp_pos _

lemma moranRadius_succ_lt {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {f : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2)
    {M : ℕ} (hM : moranMult B f ε 0 ≤ M) :
    moranRadius B f ε (M + 1) < moranRadius B f ε M := by
  let t := moranMult B f ε
  let ℓ := moranWordLen B ε
  let χ := moranBlockLyap B ε
  let m := blockIndex t M; let s := M - blockPrefixCount t m
  have ht : ∀ j : ℕ, 1 ≤ t j := one_le_moranMult B f ε
  obtain ⟨hm1, hs_lt, hM_eq⟩ := moranBlock_decomp ht hM (m := m) (s := s) rfl rfl
  dsimp only [moranRadius]
  rw [Real.exp_lt_exp]
  by_cases hs_step : s + 1 < t m
  · have hM1_eq : M + 1 = blockPrefixCount t m + (s + 1) := by omega
    have hidx1 : blockIndex t (M + 1) = m := by
      rw [hM1_eq]; exact blockIndex_add_of_lt ht hs_step
    have hrem1 : M + 1 - blockPrefixCount t m = s + 1 := by omega
    change -((t (blockIndex t (M + 1) - 1) * ℓ (blockIndex t (M + 1) - 1) : ℝ) *
        (χ (blockIndex t (M + 1) - 1) + 3 / (((blockIndex t (M + 1) - 1 : ℕ) : ℝ) + 1))) -
      ((M + 1 - blockPrefixCount t (blockIndex t (M + 1)) : ℕ) * ℓ (blockIndex t (M + 1)) : ℝ) *
        (χ (blockIndex t (M + 1)) + 2 / ((blockIndex t (M + 1) : ℝ) + 1)) <
      -((t (m - 1) * ℓ (m - 1) : ℝ) * (χ (m - 1) + 3 / (((m - 1 : ℕ) : ℝ) + 1))) -
        (s * ℓ m : ℝ) * (χ m + 2 / ((m : ℝ) + 1))
    rw [hidx1, hrem1]
    push_cast
    have hℓm_pos : (0 : ℝ) < ℓ m := by exact_mod_cast one_le_moranWordLen hτ hε0 hε m
    have hχm_nn : 0 ≤ χ m := ENNReal.toReal_nonneg
    have hterm_pos : 0 < (ℓ m : ℝ) * (χ m + 2 / ((m : ℝ) + 1)) := by positivity
    linarith
  · have hs_eq : s = t m - 1 := by omega
    have hM1_eq : M + 1 = blockPrefixCount t (m + 1) + 0 := by
      rw [blockPrefixCount_succ]; omega
    have hidx1 : blockIndex t (M + 1) = m + 1 := by
      rw [hM1_eq]; exact blockIndex_add_of_lt ht (one_le_moranMult B f ε (m + 1))
    have hrem1 : M + 1 - blockPrefixCount t (m + 1) = 0 := by omega
    change -((t (blockIndex t (M + 1) - 1) * ℓ (blockIndex t (M + 1) - 1) : ℝ) *
        (χ (blockIndex t (M + 1) - 1) + 3 / (((blockIndex t (M + 1) - 1 : ℕ) : ℝ) + 1))) -
      ((M + 1 - blockPrefixCount t (blockIndex t (M + 1)) : ℕ) * ℓ (blockIndex t (M + 1)) : ℝ) *
        (χ (blockIndex t (M + 1)) + 2 / ((blockIndex t (M + 1) : ℝ) + 1)) <
      -((t (m - 1) * ℓ (m - 1) : ℝ) * (χ (m - 1) + 3 / (((m - 1 : ℕ) : ℝ) + 1))) -
        (s * ℓ m : ℝ) * (χ m + 2 / ((m : ℝ) + 1))
    rw [hidx1, hrem1, Nat.add_sub_cancel, Nat.cast_zero, zero_mul, zero_mul, sub_zero, hs_eq]
    have hpref_dom := moran_prefix_deriv_dom hτ (f := f) hε0 hε (m - 1)
    have hm_sub : m - 1 + 1 = m := by omega
    have hm_cast2 : ((m - 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 1 := by
      exact_mod_cast (by omega : m - 1 + 2 = m + 1)
    rw [hm_sub, hm_cast2] at hpref_dom
    have hterm_dom : (t (m - 1) * ℓ (m - 1) : ℝ) *
        (χ (m - 1) + 3 / (((m - 1 : ℕ) : ℝ) + 1)) ≤
        (t m * ℓ m : ℝ) / ((m : ℝ) + 1) := by
      have hmem : m - 1 ∈ Finset.range (m - 1 + 1) := Finset.mem_range.mpr (by omega)
      have hsingle := Finset.single_le_sum
        (f := fun j ↦ (t j * ℓ j : ℝ) * (χ j + 3 / ((j : ℝ) + 1)))
        (fun j _ ↦ by
          have : 0 ≤ χ j := ENNReal.toReal_nonneg
          positivity) hmem
      rw [hm_sub] at hsingle
      exact hsingle.trans hpref_dom
    have htm_sub : ((t m - 1 : ℕ) : ℝ) = (t m : ℝ) - 1 := by
      rw [Nat.cast_sub (ht m), Nat.cast_one]
    have hℓm_pos : (0 : ℝ) < ℓ m := by exact_mod_cast one_le_moranWordLen hτ hε0 hε m
    have hχm_nn : 0 ≤ χ m := ENNReal.toReal_nonneg
    have hmargin : 0 < (ℓ m : ℝ) * (χ m + 2 / ((m : ℝ) + 1)) := by positivity
    have hdiff_id : (t m * ℓ m : ℝ) * (χ m + 3 / ((m : ℝ) + 1)) -
        ((t m - 1 : ℕ) : ℝ) * (ℓ m : ℝ) * (χ m + 2 / ((m : ℝ) + 1)) =
        (t m * ℓ m : ℝ) / ((m : ℝ) + 1) + (ℓ m : ℝ) * (χ m + 2 / ((m : ℝ) + 1)) := by
      rw [htm_sub]
      ring
    linarith

lemma strictAntiOn_moranRadius {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {f : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) :
    StrictAntiOn (moranRadius B f ε) (Set.Ici (moranMult B f ε 0)) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction k with
  | zero => exact moranRadius_succ_lt hτ hε0 hε ha
  | succ k ih =>
    exact (moranRadius_succ_lt hτ hε0 hε (le_trans ha (by omega))).trans
      (ih (Set.mem_Ici.mpr (by omega)) (by omega))

lemma tendsto_moranRadius {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {f : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) :
    Tendsto (moranRadius B f ε) atTop (𝓝 0) := by
  let t := moranMult B f ε
  let ℓ := moranWordLen B ε
  let χ : ℕ → ℝ := fun j ↦ (gaussLyapunovExponent (blockBernoulliMeasure B ε j)).toReal
  have ht : ∀ j : ℕ, 1 ≤ t j := one_le_moranMult B f ε
  have hsub_tendsto : Tendsto (fun M : ℕ ↦ blockIndex t M - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun K ↦ by
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (tendsto_blockIndex ht) (K + 1)
      exact ⟨N, fun M hM ↦ by have := hN M hM; omega⟩
  have hexp_tendsto : Tendsto (fun M : ℕ ↦ Real.exp (-3 * (((blockIndex t M - 1 : ℕ) : ℝ) + 1)))
      atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    refine Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-3 : ℝ) < 0) ?_
    exact (tendsto_natCast_atTop_atTop.comp hsub_tendsto).atTop_add tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tendsto
    (Eventually.of_forall fun M ↦ (moranRadius_pos B f ε M).le) ?_
  refine (eventually_ge_atTop (t 0)).mono fun M hM ↦ ?_
  dsimp only [moranRadius]
  rw [Real.exp_le_exp]
  let m := blockIndex t M
  let k := m - 1
  have hk_sq : (k + 1) ^ 2 ≤ t k := by
    cases k with
    | zero => simpa using one_le_moranMult B f ε 0
    | succ j => exact sq_succ_le_moranMult_succ B f ε j
  have hk_sq_r : (((k : ℝ) + 1) ^ 2) ≤ (t k : ℝ) := by exact_mod_cast hk_sq
  have hℓk : (1 : ℝ) ≤ ℓ k := by exact_mod_cast one_le_moranWordLen hτ hε0 hε k
  have hχk : 0 ≤ χ k := ENNReal.toReal_nonneg
  have hℓm : (0 : ℝ) ≤ ℓ m := Nat.cast_nonneg _
  have hχm : 0 ≤ χ m := ENNReal.toReal_nonneg
  have hs_nn : (0 : ℝ) ≤ ((M - blockPrefixCount t m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsecond_nn : 0 ≤ ((M - blockPrefixCount t m : ℕ) : ℝ) * (ℓ m : ℝ) *
      (χ m + 2 / ((m : ℝ) + 1)) := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hfirst_ge : 3 * ((k : ℝ) + 1) ≤
      (t k * ℓ k : ℝ) * (χ k + 3 / ((k : ℝ) + 1)) := by
    calc 3 * ((k : ℝ) + 1)
        = (((k : ℝ) + 1) ^ 2) * (3 / ((k : ℝ) + 1)) := by
          field_simp [hk1_pos.ne']
      _ ≤ (t k * ℓ k : ℝ) * (3 / ((k : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith
      _ ≤ (t k * ℓ k : ℝ) * (χ k + 3 / ((k : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

private lemma mem_moranWordSet_of_eq {B : Set ℕ} {ε : ℝ} {a b : ℕ} (h : a = b)
    {w : Fin (moranWordLen B ε a) → ℕ} (hw : w ∈ moranWordSet B ε a) :
    (congrArg (fun r ↦ Fin (moranWordLen B ε r) → ℕ) h ▸ w) ∈ moranWordSet B ε b := by
  subst h; exact hw

private lemma mem_openCylinder_extendFinWord_of_eq {B : Set ℕ} {ε : ℝ} {a b : ℕ} (h : a = b)
    {w : Fin (moranWordLen B ε a) → ℕ} {y : ℝ}
    (hy : y ∈ openCylinder (extendFinWord w) (moranWordLen B ε a)) :
    y ∈ openCylinder
      (extendFinWord (congrArg (fun r ↦ Fin (moranWordLen B ε r) → ℕ) h ▸ w))
      (moranWordLen B ε b) := by
  subst h; exact hy

private lemma mem_openCylinder_of_len_eq {a b : ℕ} (h : a = b)
    {f : ℕ → ℕ} {y : ℝ} (hy : y ∈ openCylinder f a) :
    y ∈ openCylinder f b := by
  subst h; exact hy

private lemma sum_log_abs_deriv_cumLen {t ℓ : ℕ → ℕ} (hℓ : ∀ j : ℕ, 1 ≤ ℓ j)
    {a : ℕ → ℕ} {y : ℝ} :
    ∀ M : ℕ,
      (∀ j, 1 ≤ j → j ≤ cumLen t ℓ M → 1 ≤ a j) →
      y ∈ openCylinder a (cumLen t ℓ M) →
      (∑ j ∈ Finset.range (cumLen t ℓ M), Real.log |deriv gaussMap (gaussMap^[j] y)|) =
        ∑ k ∈ Finset.range M,
          Real.log |deriv (gaussMap^[ℓ (blockIndex t k)]) (gaussMap^[cumLen t ℓ k] y)|
  | 0, _, _ => by simp
  | M + 1, hpos, hy => by
    have hpos_M : ∀ j, 1 ≤ j → j ≤ cumLen t ℓ M → 1 ≤ a j :=
      fun j h1 h2 ↦ hpos j h1 (h2.trans ((strictMono_cumLen hℓ).monotone (Nat.le_succ M)))
    have hy_M : y ∈ openCylinder a (cumLen t ℓ M) :=
      openCylinder_mono_subset ((strictMono_cumLen hℓ).monotone (Nat.le_succ M)) hpos hy
    rw [cumLen_succ, Finset.sum_range_add, sum_log_abs_deriv_cumLen hℓ M hpos_M hy_M,
      Finset.sum_range_succ]
    congr 1
    have hshift_open : gaussMap^[cumLen t ℓ M] y ∈
        openCylinder (fun i ↦ a (cumLen t ℓ M + i)) (ℓ (blockIndex t M)) := by
      have hsub := iterate_gaussMap_mem_openCylinder_of_le
        (j := cumLen t ℓ M) (n := cumLen t ℓ (M + 1))
        (by rw [cumLen_succ]; omega) hpos hy
      rwa [cumLen_succ, Nat.add_sub_cancel_left] at hsub
    have hshift_pos : ∀ i, 1 ≤ i → i ≤ ℓ (blockIndex t M) → 1 ≤ a (cumLen t ℓ M + i) :=
      fun i h1 h2 ↦ hpos _ (by omega) (by rw [cumLen_succ]; omega)
    rw [log_abs_deriv_iterate_gaussMap_eq_sum hshift_pos hshift_open]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Function.iterate_add_apply, add_comm i]

/-- Derivative and Euclidean diameter lower bound (Eq. (4.8)) on level-$M$ Moran
cylinders for $M \ge t_0$. -/
lemma moranRadius_le_diam_cylinder {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {f : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2)
    {M : ℕ} (hM : moranMult B f ε 0 ≤ M)
    {ω : MoranCode (moranMult B f ε) (moranWordLen B ε) M}
    (hω : ω ∈ moranCodeFinset B f ε M) :
    moranRadius B f ε M ≤
      Metric.diam (cylinder (moranDigitSeq (moranMult B f ε) (moranWordLen B ε) ω)
        (cumLen (moranMult B f ε) (moranWordLen B ε) M)) := by
  let _ := hM
  let t := moranMult B f ε
  let ℓ := moranWordLen B ε
  let χ : ℕ → ℝ := fun j ↦ (gaussLyapunovExponent (blockBernoulliMeasure B ε j)).toReal
  have ht : ∀ j : ℕ, 1 ≤ t j := one_le_moranMult B f ε
  have hℓ : ∀ j : ℕ, 1 ≤ ℓ j := one_le_moranWordLen hτ hε0 hε
  have hpos_seq : ∀ j, 1 ≤ j → j ≤ cumLen t ℓ M → 1 ≤ moranDigitSeq t ℓ ω j :=
    fun j _ _ ↦ moranDigitSeq_pos hτ hε0 hε hω j
  rw [← inv_inv (moranRadius B f ε M), ← one_div]
  refine inv_le_diam_cylinder_of_abs_deriv_le hpos_seq (inv_pos.mpr (moranRadius_pos B f ε M))
    fun y hy ↦ ?_
  have hderiv_pos : 0 < |deriv (gaussMap^[cumLen t ℓ M]) y| := by
    have hq1 : (1 : ℝ) ≤ (cfDenSeq (moranDigitSeq t ℓ ω) (cumLen t ℓ M) : ℝ) ^ 2 := by
      exact_mod_cast Nat.one_le_pow 2 _ (one_le_cfDenSeq hpos_seq)
    exact lt_of_lt_of_le zero_lt_one
      (hq1.trans (sq_cfDenSeq_le_abs_deriv_iterate_gaussMap hpos_seq hy))
  rw [← Real.log_le_log_iff hderiv_pos (inv_pos.mpr (moranRadius_pos B f ε M)),
    Real.log_inv, log_abs_deriv_iterate_gaussMap_eq_sum hpos_seq hy,
    sum_log_abs_deriv_cumLen hℓ M hpos_seq hy]
  have hstep_le : ∀ k ∈ Finset.range M,
      Real.log |deriv (gaussMap^[ℓ (blockIndex t k)]) (gaussMap^[cumLen t ℓ k] y)| ≤
        (ℓ (blockIndex t k) : ℝ) *
          (χ (blockIndex t k) + 2 / ((blockIndex t k : ℝ) + 1)) := by
    intro k hk
    have hkM : k < M := Finset.mem_range.mp hk
    have hshift_open : gaussMap^[cumLen t ℓ k] y ∈
        openCylinder (fun i ↦ moranDigitSeq t ℓ ω (cumLen t ℓ k + i)) (ℓ (blockIndex t k)) := by
      have hk_le : cumLen t ℓ k ≤ cumLen t ℓ M := (strictMono_cumLen hℓ).monotone hkM.le
      have hsub := iterate_gaussMap_mem_openCylinder_of_le
        (j := cumLen t ℓ k) (n := cumLen t ℓ M) hk_le hpos_seq hy
      have hdiff : cumLen t ℓ M - cumLen t ℓ k =
          ℓ (blockIndex t k) + (cumLen t ℓ M - cumLen t ℓ (k + 1)) := by
        have := (strictMono_cumLen (t := t) hℓ).monotone (Nat.succ_le_of_lt hkM)
        rw [cumLen_succ] at this ⊢; omega
      rw [hdiff] at hsub
      exact openCylinder_mono_subset (Nat.le_add_right _ _)
        (fun i h1 h2 ↦ hpos_seq _ (by omega) (by omega)) hsub
    have hcongr_w : ∀ i, 1 ≤ i → i ≤ ℓ (blockIndex t k) →
        moranDigitSeq t ℓ ω (cumLen t ℓ k + i) =
          extendFinWord (ω ⟨k, hkM⟩) i := by
      intro i hi1 hi2
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi1
      have hr_lt : r < moranWordLen B ε (blockIndex (moranMult B f ε) k) := by
        change r + 1 ≤ moranWordLen B ε (blockIndex (moranMult B f ε) k) at hi2
        omega
      rw [← add_assoc, moranDigitSeq_cumLen_add hℓ ω hkM hr_lt,
        extendFinWord_apply _ ⟨r, hr_lt⟩]
    have hshift_w : gaussMap^[cumLen t ℓ k] y ∈
        openCylinder (extendFinWord (ω ⟨k, hkM⟩)) (ℓ (blockIndex t k)) := by
      rwa [openCylinder_congr hcongr_w] at hshift_open
    have hω_mem : ∀ j : Fin M, ω j ∈ moranWordSet B ε (blockIndex t j.1) :=
      mem_moranCodeFinset_iff.mp hω
    have hw_k : ω ⟨k, hkM⟩ ∈ moranWordSet B ε (blockIndex t k) := hω_mem ⟨k, hkM⟩
    cases hj : blockIndex t k with
    | zero =>
      let w0 : Fin (ℓ 0) → ℕ := congrArg (fun r ↦ Fin (ℓ r) → ℕ) hj ▸ ω ⟨k, hkM⟩
      have hw0 : w0 ∈ moranWordSet B ε 0 := mem_moranWordSet_of_eq hj hw_k
      have hshift0 : gaussMap^[cumLen t ℓ k] y ∈ openCylinder (extendFinWord w0) (ℓ 0) :=
        mem_openCylinder_extendFinWord_of_eq hj hshift_w
      have hℓ0 : ℓ 0 = 1 := moranWordLen_zero B ε
      have hw0_val : extendFinWord w0 1 = blockBoundarySeq B ε 0 := by
        have h01 : (0 : ℕ) < ℓ 0 := by omega
        simpa [extendFinWord_apply _ ⟨0, h01⟩] using moranWordSet_zero_spec hw0 ⟨0, h01⟩
      have hy0_mem : gaussMap^[cumLen t ℓ k] y ∈
          openCylinder (fun _ ↦ blockBoundarySeq B ε 0) 1 := by
        have h1 := mem_openCylinder_of_len_eq hℓ0 hshift0
        rwa [openCylinder_congr (b := fun _ ↦ blockBoundarySeq B ε 0) fun i hi1 hi2 ↦ by
          have : i = 1 := by omega
          subst this; exact hw0_val] at h1
      have hb0_pos : 1 ≤ blockBoundarySeq B ε 0 := one_le_blockBoundarySeq hτ hε0 hε 0
      have hy0_Ioo := openCylinder_subset_Ioo_zero_one (fun _ _ _ ↦ hb0_pos) hy0_mem
      have hy0_lb : ((blockBoundarySeq B ε 0 + 1 : ℝ))⁻¹ < gaussMap^[cumLen t ℓ k] y := by
        rw [openCylinder_def, cylinderLeft_of_odd _ (by decide),
          cfNumSeqInt_one, cfNumZeroPrev_one, cfDenSeq_one, cfDenPrev_one] at hy0_mem
        simpa [one_div] using hy0_mem.1
      rw [hℓ0, Function.iterate_one, abs_deriv_gaussMap_of_mem_openCylinder hb0_pos hy0_mem,
        Real.log_inv, Real.log_pow, Nat.cast_one, one_mul, Nat.cast_zero, zero_add, div_one]
      have hlog_y : Real.log ((blockBoundarySeq B ε 0 + 1 : ℝ)⁻¹) ≤
          Real.log (gaussMap^[cumLen t ℓ k] y) :=
        Real.log_le_log (by positivity) hy0_lb.le
      rw [Real.log_inv] at hlog_y
      have hχ0_ge : 2 * Real.log (blockBoundarySeq B ε 0 : ℝ) ≤ χ 0 := by
        have := isProbabilityMeasure_blockBernoulliMeasure hτ hε0 hε 0
        have hsupp0 := blockBernoulliMeasure_supp_eq_one hτ hε0 hε 0
        have hlo := two_mul_sum_log_le_gaussLyapunovExponent
          (fun _ hmem ↦ one_le_of_mem_measureBlockFinset hτ hε0 hε hmem) hsupp0
        have htot : (∑ r ∈ measureBlockFinset B ε 0,
            (blockBernoulliMeasure B ε 0).real (cylinder (fun _ ↦ r) 1)) = 1 := by
          rw [Finset.sum_congr rfl fun r hr ↦
            blockBernoulliMeasure_real_cylinder_one hτ hε0 hε 0 hr,
            ← Finset.mul_sum, ← blockNormSum_def,
            inv_mul_cancel₀ (blockNormSum_pos_local hτ hε0 hε 0).ne']
        have hsum_ge : Real.log (blockBoundarySeq B ε 0 : ℝ) ≤
            ∑ r ∈ measureBlockFinset B ε 0,
              (blockBernoulliMeasure B ε 0).real (cylinder (fun _ ↦ r) 1) * Real.log (r : ℝ) := by
          calc Real.log (blockBoundarySeq B ε 0 : ℝ)
              = (∑ r ∈ measureBlockFinset B ε 0,
                  (blockBernoulliMeasure B ε 0).real (cylinder (fun _ ↦ r) 1)) *
                  Real.log (blockBoundarySeq B ε 0 : ℝ) := by rw [htot, one_mul]
            _ = ∑ r ∈ measureBlockFinset B ε 0,
                  (blockBernoulliMeasure B ε 0).real (cylinder (fun _ ↦ r) 1) *
                    Real.log (blockBoundarySeq B ε 0 : ℝ) := Finset.sum_mul _ _ _
            _ ≤ ∑ r ∈ measureBlockFinset B ε 0,
                  (blockBernoulliMeasure B ε 0).real (cylinder (fun _ ↦ r) 1) *
                    Real.log (r : ℝ) := by
                refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
                exact Real.log_le_log (by positivity)
                  (by exact_mod_cast (mem_measureBlockFinset_iff.mp hr).1)
        linarith
      have hlog_b0_add : Real.log ((blockBoundarySeq B ε 0 : ℝ) + 1) ≤
          Real.log (blockBoundarySeq B ε 0 : ℝ) + 1 := by
        have hb0_r : (1 : ℝ) ≤ blockBoundarySeq B ε 0 := by exact_mod_cast hb0_pos
        have hdiv : ((blockBoundarySeq B ε 0 : ℝ) + 1) / (blockBoundarySeq B ε 0 : ℝ) ≤ 2 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        have h1 : Real.log (((blockBoundarySeq B ε 0 : ℝ) + 1) / (blockBoundarySeq B ε 0 : ℝ)) ≤
            Real.log 2 := Real.log_le_log (by positivity) hdiv
        rw [Real.log_div (by positivity) (by positivity)] at h1
        have hlog2_le : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        linarith
      push_cast
      linarith
    | succ j =>
      let wj : Fin (ℓ (j + 1)) → ℕ := congrArg (fun r ↦ Fin (ℓ r) → ℕ) hj ▸ ω ⟨k, hkM⟩
      have hwj : wj ∈ moranWordSet B ε (j + 1) := mem_moranWordSet_of_eq hj hw_k
      have hshiftj : gaussMap^[cumLen t ℓ k] y ∈ openCylinder (extendFinWord wj) (ℓ (j + 1)) :=
        mem_openCylinder_extendFinWord_of_eq hj hshift_w
      have hrate := (abs_le.mp (moranWordSet_deriv_rate hτ hε0 hε j hwj hshiftj)).2
      have hℓj : (0 : ℝ) < ℓ (j + 1) := by exact_mod_cast one_le_moranWordLen hτ hε0 hε (j + 1)
      rw [sub_le_iff_le_add, one_div_mul_eq_div, div_le_iff₀ hℓj] at hrate
      set L : ℝ := Real.log |deriv (gaussMap^[ℓ (j + 1)]) (gaussMap^[cumLen t ℓ k] y)|
      have hrate' : L ≤ (1 / ((j : ℝ) + 2) + χ (j + 1)) * (ℓ (j + 1) : ℝ) := hrate
      have h12 : (1 : ℝ) / ((j : ℝ) + 2) ≤ 2 / ((j : ℝ) + 1 + 1) := by
        have : ((j : ℝ) + 1 + 1) = (j : ℝ) + 2 := by ring
        rw [this]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left h12 hℓj.le
      have h_id1 : (1 / ((j : ℝ) + 2) + χ (j + 1)) * (ℓ (j + 1) : ℝ) =
          (ℓ (j + 1) : ℝ) * χ (j + 1) + (ℓ (j + 1) : ℝ) * (1 / ((j : ℝ) + 2)) := by ring
      have h_id2 : (ℓ (j + 1) : ℝ) * (χ (j + 1) + 2 / (((j + 1 : ℕ) : ℝ) + 1)) =
          (ℓ (j + 1) : ℝ) * χ (j + 1) + (ℓ (j + 1) : ℝ) * (2 / ((j : ℝ) + 1 + 1)) := by
        push_cast; ring
      linarith
  let m := blockIndex t M
  let s := M - blockPrefixCount t m
  obtain ⟨hm1, hs_lt, hM_eq⟩ := moranBlock_decomp ht hM (m := m) (s := s) rfl rfl
  have hm_sub : m - 1 + 1 = m := by omega
  have hm_sub2 : m - 1 + 1 - 1 = m - 1 := by omega
  have hinit_dom : (∑ j ∈ Finset.range (m - 1), (t j * ℓ j : ℝ) * (χ j + 2 / ((j : ℝ) + 1))) ≤
      (t (m - 1) * ℓ (m - 1) : ℝ) / (((m - 1 : ℕ) : ℝ) + 1) := by
    rcases Nat.eq_zero_or_pos (m - 1) with hm1_0 | hm1_pos
    · rw [hm1_0, Finset.range_zero, Finset.sum_empty]
      positivity
    · have hpref := moran_prefix_deriv_dom hτ (f := f) hε0 hε (m - 2)
      have hm2_1 : m - 2 + 1 = m - 1 := by omega
      have hm2_2 : ((m - 2 : ℕ) : ℝ) + 2 = ((m - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : m - 2 + 2 = m - 1 + 1)
      rw [hm2_1, hm2_2] at hpref
      calc (∑ j ∈ Finset.range (m - 1), (t j * ℓ j : ℝ) * (χ j + 2 / ((j : ℝ) + 1)))
          ≤ ∑ j ∈ Finset.range (m - 1), (t j * ℓ j : ℝ) * (χ j + 3 / ((j : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ (t j * ℓ j : ℝ))
            exact add_le_add_right
              (div_le_div_of_nonneg_right (by norm_num) (by positivity)) _
        _ ≤ (t (m - 1) * ℓ (m - 1) : ℝ) / (((m - 1 : ℕ) : ℝ) + 1) := hpref
  calc ∑ k ∈ Finset.range M,
        Real.log |deriv (gaussMap^[ℓ (blockIndex t k)]) (gaussMap^[cumLen t ℓ k] y)|
      ≤ ∑ k ∈ Finset.range M,
          (ℓ (blockIndex t k) : ℝ) * (χ (blockIndex t k) + 2 / ((blockIndex t k : ℝ) + 1)) :=
        Finset.sum_le_sum hstep_le
    _ = (∑ j ∈ Finset.range m, (t j * ℓ j : ℝ) * (χ j + 2 / ((j : ℝ) + 1))) +
          (s * ℓ m : ℝ) * (χ m + 2 / ((m : ℝ) + 1)) := by
        rw [hM_eq, sum_range_blockPrefixCount_add ht
          (fun j ↦ (ℓ j : ℝ) * (χ j + 2 / ((j : ℝ) + 1))) m s hs_lt]
        simp only [mul_assoc]
    _ = (∑ j ∈ Finset.range (m - 1), (t j * ℓ j : ℝ) * (χ j + 2 / ((j : ℝ) + 1))) +
          (t (m - 1) * ℓ (m - 1) : ℝ) * (χ (m - 1) + 2 / (((m - 1 : ℕ) : ℝ) + 1)) +
          (s * ℓ m : ℝ) * (χ m + 2 / ((m : ℝ) + 1)) := by
        rw [← hm_sub, Finset.sum_range_succ, hm_sub2]
    _ ≤ (t (m - 1) * ℓ (m - 1) : ℝ) / (((m - 1 : ℕ) : ℝ) + 1) +
          (t (m - 1) * ℓ (m - 1) : ℝ) * (χ (m - 1) + 2 / (((m - 1 : ℕ) : ℝ) + 1)) +
          (s * ℓ m : ℝ) * (χ m + 2 / ((m : ℝ) + 1)) := by
        linarith
    _ = (t (m - 1) * ℓ (m - 1) : ℝ) * (χ (m - 1) + 3 / (((m - 1 : ℕ) : ℝ) + 1)) +
          (s * ℓ m : ℝ) * (χ m + 2 / ((m : ℝ) + 1)) := by
        ring
    _ = -Real.log (moranRadius B f ε M) := by
        dsimp only [moranRadius]
        rw [Real.log_exp]
        ring

/-- Ball covering mass upper bound (Eqs. (4.10)–(4.11)): for $M \ge t_0$,
$0 < r \le r_M$, and $x \in \Lambda$,
$\nu(B(x, r)) \le 4 \cdot (\#\Omega_M)^{-1}$. -/
theorem moranFrostmanMeasure_ball_le_four_mul {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    (f : ℕ → ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2)
    {M : ℕ} (hM : moranMult B f ε 0 ≤ M) {r : ℝ} (hr : r ≤ moranRadius B f ε M)
    {x : ℝ} (hx : x ∈ moranLimitSet B f ε) :
    moranFrostmanMeasure hτ f hε0 hε (Metric.ball x r) ≤
      ENNReal.ofReal (4 * (((moranCodeFinset B f ε M).card : ℝ)⁻¹)) := by
  classical
  have _ := moranLimitSet_subset_Icc hτ hε0 hε hx
  have := isProbabilityMeasure_moranFrostmanMeasure hτ f hε0 hε
  let t := moranMult B f ε
  let ℓ := moranWordLen B ε
  let Ω := moranCodeFinset B f ε M
  let F := Ω.filter fun ω ↦
    (cylinder (moranDigitSeq t ℓ ω) (cumLen t ℓ M) ∩ Metric.ball x r).Nonempty
  have hdisj : (Ω : Set (MoranCode (moranMult B f ε) (moranWordLen B ε) M)).PairwiseDisjoint
      (fun ω ↦ cylinder (moranDigitSeq t ℓ ω) (cumLen t ℓ M)) := by
    intro ω₁ hω₁ ω₂ hω₂ hne
    refine disjoint_cylinder_of_exists_ne
      (fun j _ _ ↦ moranDigitSeq_pos hτ hε0 hε hω₁ j)
      (fun j _ _ ↦ moranDigitSeq_pos hτ hε0 hε hω₂ j) ?_
    by_contra! hall
    apply hne
    funext k i
    have hj_le := cumLen_add_lt_le_cumLen (one_le_moranWordLen hτ hε0 hε) k.2 i.2
    have heq := hall (cumLen t ℓ k.1 + i.1 + 1) (by omega) hj_le
    rw [moranDigitSeq_cumLen_add (one_le_moranWordLen hτ hε0 hε) ω₁ k.2 i.2,
      moranDigitSeq_cumLen_add (one_le_moranWordLen hτ hε0 hε) ω₂ k.2 i.2] at heq
    exact heq
  have hF_card : F.card ≤ 4 := by
    dsimp only [F, Ω]
    exact card_filter_cylinder_inter_ball_le_four (moranCodeFinset B f ε M)
      (moranDigitSeq (moranMult B f ε) (moranWordLen B ε))
      (fun _ ↦ cumLen (moranMult B f ε) (moranWordLen B ε) M)
      (moranRadius_pos B f ε M) hr x (by exact hdisj)
      (fun ω hω ↦ moranRadius_le_diam_cylinder hτ hε0 hε hM hω)
  have hΛ_inter_cov : moranLimitSet B f ε ∩ Metric.ball x r ⊆
      ⋃ ω ∈ F, cylinder (moranDigitSeq t ℓ ω) (cumLen t ℓ M) := by
    intro y ⟨hyΛ, hyB⟩
    have hyM2 : y ∈ moranLevelSet B f ε (M + 2) :=
      mem_moranLimitSet_iff.mp hyΛ (M + 2) (by omega)
    obtain ⟨ω', hω', hyω'⟩ := mem_moranLevelSet_iff.mp hyM2
    have hM2 : M ≤ M + 2 := by omega
    let ω := restrictMoranCode hM2 ω'
    have hω_mem : ω ∈ Ω := restrictMoranCode_mem hM2 hω'
    have hlen : cumLen t ℓ M + 2 ≤ cumLen t ℓ (M + 2) := by
      have h1 := cumLen_succ t ℓ M
      have h2 := cumLen_succ t ℓ (M + 1)
      have hM11 : M + 1 + 1 = M + 2 := rfl
      simp only [hM11] at h2
      have := one_le_moranWordLen hτ hε0 hε (blockIndex t M)
      have := one_le_moranWordLen hτ hε0 hε (blockIndex t (M + 1))
      dsimp only [t, ℓ] at *
      omega
    have hy_cyl : y ∈ cylinder (moranDigitSeq t ℓ ω) (cumLen t ℓ M) := by
      apply openCylinder_subset_cylinder
      dsimp only [t, ℓ, ω]
      rw [openCylinder_congr fun j hj1 hjM ↦
        moranDigitSeq_congr_restrict (one_le_moranWordLen hτ hε0 hε) hM2 ω' hj1 hjM]
      exact closedCylinder_subset_openCylinder_of_add_two_le hlen
        (fun j _ _ ↦ moranDigitSeq_pos hτ hε0 hε hω' j) hyω'
    refine Set.mem_iUnion₂.mpr ⟨ω, Finset.mem_filter.mpr ⟨hω_mem, ⟨y, hy_cyl, hyB⟩⟩, hy_cyl⟩
  have hcompl0 : moranFrostmanMeasure hτ f hε0 hε (moranLimitSet B f ε)ᶜ = 0 := by
    rw [measure_compl (isCompact_moranLimitSet B f ε).measurableSet (measure_ne_top _ _),
      measure_univ, moranFrostmanMeasure_limitSet_eq_one hτ f hε0 hε, tsub_self]
  calc moranFrostmanMeasure hτ f hε0 hε (Metric.ball x r)
      ≤ moranFrostmanMeasure hτ f hε0 hε
          (moranLimitSet B f ε ∩ Metric.ball x r ∪ (moranLimitSet B f ε)ᶜ) :=
        measure_mono fun y hy ↦ by
          by_cases hyΛ : y ∈ moranLimitSet B f ε
          · exact Or.inl ⟨hyΛ, hy⟩
          · exact Or.inr hyΛ
    _ ≤ moranFrostmanMeasure hτ f hε0 hε (moranLimitSet B f ε ∩ Metric.ball x r) +
          moranFrostmanMeasure hτ f hε0 hε (moranLimitSet B f ε)ᶜ := measure_union_le _ _
    _ ≤ moranFrostmanMeasure hτ f hε0 hε
          (⋃ ω ∈ F, cylinder (moranDigitSeq t ℓ ω) (cumLen t ℓ M)) + 0 :=
        add_le_add (measure_mono hΛ_inter_cov) hcompl0.le
    _ = moranFrostmanMeasure hτ f hε0 hε
          (⋃ ω ∈ F, cylinder (moranDigitSeq t ℓ ω) (cumLen t ℓ M)) := add_zero _
    _ ≤ ∑ ω ∈ F, moranFrostmanMeasure hτ f hε0 hε
          (cylinder (moranDigitSeq t ℓ ω) (cumLen t ℓ M)) := measure_biUnion_finset_le F _
    _ ≤ ∑ _ω ∈ F, ENNReal.ofReal ((Ω.card : ℝ)⁻¹) :=
        Finset.sum_le_sum fun ω hω ↦
          moranFrostmanMeasure_cylinder_le hτ f hε0 hε hM (Finset.mem_filter.mp hω).1
    _ = (F.card : ℝ≥0∞) * ENNReal.ofReal ((Ω.card : ℝ)⁻¹) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal 4 * ENNReal.ofReal ((Ω.card : ℝ)⁻¹) := by
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hF_card)
    _ = ENNReal.ofReal (4 * ((Ω.card : ℝ)⁻¹)) :=
        (ENNReal.ofReal_mul (by norm_num)).symm

private lemma lyapunov_blockBernoulliMeasure_ge_one {B : Set ℕ}
    (hτ : 0 < exponentOfConvergence B) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < exponentOfConvergence B / 2) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ (gaussLyapunovExponent (blockBernoulliMeasure B ε k)).toReal := by
  have := isProbabilityMeasure_blockBernoulliMeasure hτ hε0 hε k
  have hsupp := blockBernoulliMeasure_supp_eq_one hτ hε0 hε k
  have hlo := two_mul_sum_log_le_gaussLyapunovExponent
    (fun _ hm ↦ one_le_of_mem_measureBlockFinset hτ hε0 hε hm) hsupp
  have htot : (∑ r ∈ measureBlockFinset B ε k,
      (blockBernoulliMeasure B ε k).real (cylinder (fun _ ↦ r) 1)) = 1 := by
    rw [Finset.sum_congr rfl fun r hr ↦
      blockBernoulliMeasure_real_cylinder_one hτ hε0 hε k hr,
      ← Finset.mul_sum, ← blockNormSum_def,
      inv_mul_cancel₀ (blockNormSum_pos_local hτ hε0 hε k).ne']
  have hbk2 : 2 ≤ blockBoundarySeq B ε k := by
    have h1 : 1 ≤ blockBoundarySeq B ε 0 := one_le_blockBoundarySeq hτ hε0 hε 0
    have hlt : blockBoundarySeq B ε 0 < blockBoundarySeq B ε k :=
      strictMono_blockBoundarySeq hτ hε0 hε hk
    omega
  have hsum_ge : Real.log 2 ≤
      ∑ r ∈ measureBlockFinset B ε k,
        (blockBernoulliMeasure B ε k).real (cylinder (fun _ ↦ r) 1) * Real.log (r : ℝ) := by
    calc Real.log 2
        = (∑ r ∈ measureBlockFinset B ε k,
            (blockBernoulliMeasure B ε k).real (cylinder (fun _ ↦ r) 1)) * Real.log 2 := by
          rw [htot, one_mul]
      _ = ∑ r ∈ measureBlockFinset B ε k,
            (blockBernoulliMeasure B ε k).real (cylinder (fun _ ↦ r) 1) * Real.log 2 :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ r ∈ measureBlockFinset B ε k,
            (blockBernoulliMeasure B ε k).real (cylinder (fun _ ↦ r) 1) * Real.log (r : ℝ) := by
          refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
          exact Real.log_le_log (by norm_num)
            (by exact_mod_cast hbk2.trans (mem_measureBlockFinset_iff.mp hr).1)
  have hlog2 : 1 ≤ 2 * Real.log 2 := by
    have hhalf : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      rw [one_div] at hhalf ⊢
      exact (inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) (Real.exp_pos _)).mp hhalf
    have hexp4 : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by
      have h1 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h := Real.log_le_log (Real.exp_pos 1) hexp4
    rwa [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at h
  linarith

private lemma eventually_entropy_ge_mul_lyapunov {B : Set ℕ}
    (hτ : 0 < exponentOfConvergence B) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < exponentOfConvergence B / 2) {s₀ : ℝ} (hs₀_pos : 0 < s₀)
    (hs₀ : s₀ < exponentOfConvergence B / 2 - ε) :
    ∀ᶠ m : ℕ in atTop,
      s₀ * (gaussLyapunovExponent (blockBernoulliMeasure B ε m)).toReal ≤
        (kolmogorovSinaiEntropy gaussMap (blockBernoulliMeasure B ε m)).toReal := by
  let s : ℝ := exponentOfConvergence B - ε
  have hs_pos : 0 < s := by linarith
  let c : ℝ := 2 * s₀ / s
  have hc_lt_one : c < 1 := by
    rw [div_lt_one hs_pos]
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / ((1 - c) * Real.log 2))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    ((tendsto_blockBoundarySeq hτ hε0 hε).eventually_ge_atTop (max K₀ 2))
  refine (eventually_ge_atTop (max M₀ 1)).mono fun m hm ↦ ?_
  have hbm_ge : max K₀ 2 ≤ blockBoundarySeq B ε m := hM₀ m (le_trans (le_max_left M₀ 1) hm)
  let Bₘ := measureBlockFinset B ε m
  let Z : ℝ := (blockNormSum B ε m)⁻¹
  have hZ_pos : 0 < Z := inv_pos.mpr (blockNormSum_pos_local hτ hε0 hε m)
  have hterm_le : ∀ k ∈ Bₘ,
      c * ((k : ℝ) ^ (-s) * Real.log ((k : ℝ) + 1)) ≤ (k : ℝ) ^ (-s) * Real.log (k : ℝ) := by
    intro k hk
    have hk_ge_bm : blockBoundarySeq B ε m ≤ k := (mem_measureBlockFinset_iff.mp hk).1
    have hk_ge_K₀ : K₀ ≤ k := (le_max_left K₀ 2).trans (hbm_ge.trans hk_ge_bm)
    have hk_ge_2 : 2 ≤ k := (le_max_right K₀ 2).trans (hbm_ge.trans hk_ge_bm)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hlog_k1_ge : Real.log 2 ≤ Real.log ((k : ℝ) + 1) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ k + 1))
    have hlog_diff : Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) ≤ (1 - c) * Real.log 2 := by
      have hadd_eq : (k : ℝ) + 1 = (k : ℝ) * (1 + (k : ℝ)⁻¹) := by
        rw [mul_add, mul_one, mul_inv_cancel₀ hk_pos.ne']
      have hlog_eq : Real.log ((k : ℝ) + 1) = Real.log (k : ℝ) + Real.log (1 + (k : ℝ)⁻¹) := by
        rw [hadd_eq, Real.log_mul hk_pos.ne' (by positivity)]
      have hlog_inv : Real.log (1 + (k : ℝ)⁻¹) ≤ (k : ℝ)⁻¹ := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (k : ℝ)⁻¹)
        linarith
      have hk_r : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_K₀
      have hinv_le : (k : ℝ)⁻¹ ≤ (1 - c) * Real.log 2 := by
        rw [← one_div, div_le_iff₀ hk_pos]
        have h1 : 1 ≤ (K₀ : ℝ) * ((1 - c) * Real.log 2) :=
          (div_le_iff₀ (mul_pos (sub_pos.mpr hc_lt_one) hlog2_pos)).mp hK₀.le
        nlinarith [mul_pos (sub_pos.mpr hc_lt_one) hlog2_pos]
      linarith
    have hmul_le : (1 - c) * Real.log 2 ≤ (1 - c) * Real.log ((k : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hlog_k1_ge (sub_nonneg.mpr hc_lt_one.le)
    have hclog : c * Real.log ((k : ℝ) + 1) ≤ Real.log (k : ℝ) := by linarith
    have hrpow_nn : 0 ≤ (k : ℝ) ^ (-s) := Real.rpow_nonneg hk_pos.le (-s)
    calc c * ((k : ℝ) ^ (-s) * Real.log ((k : ℝ) + 1))
        = (k : ℝ) ^ (-s) * (c * Real.log ((k : ℝ) + 1)) := by ring
      _ ≤ (k : ℝ) ^ (-s) * Real.log (k : ℝ) := mul_le_mul_of_nonneg_left hclog hrpow_nn
  have hsum_ineq : c * (∑ k ∈ Bₘ, (k : ℝ) ^ (-s) * Real.log ((k : ℝ) + 1)) ≤
      ∑ k ∈ Bₘ, (k : ℝ) ^ (-s) * Real.log (k : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm_le
  have h1 := entropy_blockBernoulliMeasure_ge hτ hε0 hε m
  have h2 := lyapunov_blockBernoulliMeasure_le hτ hε0 hε m
  have hc_id : s₀ * 2 = s * c := by
    dsimp only [c]
    rw [mul_div_cancel₀ _ hs_pos.ne']
    ring
  calc s₀ * (gaussLyapunovExponent (blockBernoulliMeasure B ε m)).toReal
      ≤ s₀ * (2 * Z * ∑ k ∈ Bₘ, (k : ℝ) ^ (-s) * Real.log ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h2 hs₀_pos.le
    _ = (s * c) * (Z * ∑ k ∈ Bₘ, (k : ℝ) ^ (-s) * Real.log ((k : ℝ) + 1)) := by
        rw [← hc_id]; ring
    _ = s * Z * (c * ∑ k ∈ Bₘ, (k : ℝ) ^ (-s) * Real.log ((k : ℝ) + 1)) := by ring
    _ ≤ s * Z * ∑ k ∈ Bₘ, (k : ℝ) ^ (-s) * Real.log (k : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_ineq (mul_nonneg hs_pos.le hZ_pos.le)
    _ ≤ (kolmogorovSinaiEntropy gaussMap (blockBernoulliMeasure B ε m)).toReal := h1

private noncomputable def moranCardLogTarget (B : Set ℕ) (f : ℕ → ℝ) (ε s₀ : ℝ) (M : ℕ) : ℝ :=
  let t := moranMult B f ε
  let ℓ := moranWordLen B ε
  let χ := moranBlockLyap B ε
  let m := blockIndex t M
  let s := M - blockPrefixCount t m
  (t (m - 1) * ℓ (m - 1) : ℝ) * (s₀ * χ (m - 1) - 1 / (m : ℝ)) +
    (s * ℓ m : ℝ) * (s₀ * χ m - 1 / ((m : ℝ) + 1))

private lemma log_card_moranCodeFinset_ge {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {f : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2)
    {s₀ : ℝ} {M₀ M : ℕ}
    (h_ent : ∀ j : ℕ, M₀ ≤ j →
      s₀ * (gaussLyapunovExponent (blockBernoulliMeasure B ε j)).toReal ≤
        (kolmogorovSinaiEntropy gaussMap (blockBernoulliMeasure B ε j)).toReal)
    (hm_ge : M₀ + 2 ≤ blockIndex (moranMult B f ε) M) :
    moranCardLogTarget B f ε s₀ M ≤ Real.log ((moranCodeFinset B f ε M).card : ℝ) := by
  dsimp only [moranCardLogTarget]
  let t := moranMult B f ε; let ℓ := moranWordLen B ε
  let χ := moranBlockLyap B ε
  let m := blockIndex t M; let s := M - blockPrefixCount t m
  change M₀ + 2 ≤ m at hm_ge
  have ht : ∀ j : ℕ, 1 ≤ t j := one_le_moranMult B f ε
  have hℓ : ∀ j : ℕ, 1 ≤ ℓ j := one_le_moranWordLen hτ hε0 hε
  have hm1_ge : M₀ ≤ m - 1 := by omega
  have hm0_ge : M₀ ≤ m := by omega
  have hm_pos : 1 ≤ m := by omega
  have hm_sub : m - 1 + 1 = m := by omega
  have hM_ge_t0 : t 0 ≤ M := by
    have h1 : blockPrefixCount t 1 ≤ blockPrefixCount t m :=
      (strictMono_blockPrefixCount ht).monotone hm_pos
    rw [blockPrefixCount_succ, blockPrefixCount_zero, zero_add] at h1
    exact h1.trans (blockPrefixCount_le_blockIndex ht M)
  obtain ⟨_, hs_lt, hM_eq⟩ := moranBlock_decomp ht hM_ge_t0 (m := m) (s := s) rfl rfl
  have hcard_eq := card_moranCodeFinset_blockPrefixCount_add B f ε m s hs_lt
  rw [← hM_eq] at hcard_eq
  have hw_m1_pos : (0 : ℝ) < (moranWordSet B ε (m - 1)).card := by
    exact_mod_cast one_le_card_moranWordSet hτ hε0 hε (m - 1)
  have hw_m_pos : (0 : ℝ) < (moranWordSet B ε m).card := by
    exact_mod_cast one_le_card_moranWordSet hτ hε0 hε m
  have hprod_ge : ((moranWordSet B ε (m - 1)).card : ℝ) ^ t (m - 1) *
      ((moranWordSet B ε m).card : ℝ) ^ s ≤ ((moranCodeFinset B f ε M).card : ℝ) := by
    have hnat : (moranWordSet B ε (m - 1)).card ^ t (m - 1) *
        (moranWordSet B ε m).card ^ s ≤ (moranCodeFinset B f ε M).card := by
      rw [hcard_eq, ← hm_sub, Finset.prod_range_succ]
      have hpref_pos : 1 ≤ ∏ j ∈ Finset.range (m - 1), (moranWordSet B ε j).card ^ t j :=
        Finset.one_le_prod fun j _ ↦ Nat.one_le_pow _ _ (one_le_card_moranWordSet hτ hε0 hε j)
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hpref_pos)
    exact_mod_cast hnat
  have hlog_mono := Real.log_le_log (mul_pos (pow_pos hw_m1_pos _) (pow_pos hw_m_pos _)) hprod_ge
  rw [Real.log_mul (pow_pos hw_m1_pos _).ne' (pow_pos hw_m_pos _).ne',
    Real.log_pow, Real.log_pow] at hlog_mono
  have hr1 : (ℓ (m - 1) : ℝ) * (s₀ * χ (m - 1) - 1 / (m : ℝ)) ≤
      Real.log ((moranWordSet B ε (m - 1)).card : ℝ) := by
    have hq := (abs_le.mp (moranWordSet_card_rate hτ hε0 hε (m - 2))).1
    have h21 : m - 2 + 1 = m - 1 := by omega
    have h22 : ((m - 2 : ℕ) : ℝ) + 2 = (m : ℝ) := by exact_mod_cast (by omega : m - 2 + 2 = m)
    rw [h21, h22] at hq
    change -(1 / (m : ℝ)) ≤
      1 / (ℓ (m - 1) : ℝ) * Real.log ((moranWordSet B ε (m - 1)).card : ℝ) -
        (kolmogorovSinaiEntropy gaussMap (blockBernoulliMeasure B ε (m - 1))).toReal at hq
    rw [one_div_mul_eq_div, neg_le_sub_iff_le_add] at hq
    have hq' : (kolmogorovSinaiEntropy gaussMap (blockBernoulliMeasure B ε (m - 1))).toReal -
        1 / (m : ℝ) ≤ Real.log ((moranWordSet B ε (m - 1)).card : ℝ) / (ℓ (m - 1) : ℝ) :=
      sub_le_iff_le_add.mpr hq
    rw [le_div_iff₀ (by exact_mod_cast hℓ (m - 1) : (0 : ℝ) < ℓ (m - 1))] at hq'
    have hent1 := h_ent (m - 1) hm1_ge
    nlinarith
  have hr2 : (ℓ m : ℝ) * (s₀ * χ m - 1 / ((m : ℝ) + 1)) ≤
      Real.log ((moranWordSet B ε m).card : ℝ) := by
    have hq := (abs_le.mp (moranWordSet_card_rate hτ hε0 hε (m - 1))).1
    have h12 : ((m - 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 1 := by
      exact_mod_cast (by omega : m - 1 + 2 = m + 1)
    rw [hm_sub, h12] at hq
    change -(1 / ((m : ℝ) + 1)) ≤
      1 / (ℓ m : ℝ) * Real.log ((moranWordSet B ε m).card : ℝ) -
        (kolmogorovSinaiEntropy gaussMap (blockBernoulliMeasure B ε m)).toReal at hq
    rw [one_div_mul_eq_div, neg_le_sub_iff_le_add] at hq
    have hq' : (kolmogorovSinaiEntropy gaussMap (blockBernoulliMeasure B ε m)).toReal -
        1 / ((m : ℝ) + 1) ≤ Real.log ((moranWordSet B ε m).card : ℝ) / (ℓ m : ℝ) :=
      sub_le_iff_le_add.mpr hq
    rw [le_div_iff₀ (by exact_mod_cast hℓ m : (0 : ℝ) < ℓ m)] at hq'
    have hent2 := h_ent m hm0_ge
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left hr1 (Nat.cast_nonneg (t (m - 1)))
  have h2 := mul_le_mul_of_nonneg_left hr2 (Nat.cast_nonneg s)
  linarith

private lemma moran_radius_exp_bound_step {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {f : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2)
    {u s₀ : ℝ} (hu0 : 0 < u) (hus₀ : u < s₀) {M : ℕ}
    (hm_ge3 : 3 ≤ blockIndex (moranMult B f ε) M)
    (hM_rate : 6 * u + 5 ≤ ((s₀ - u) / 2) * ((blockIndex (moranMult B f ε) M - 1 : ℕ) : ℝ))
    (hs_step : M - blockPrefixCount (moranMult B f ε) (blockIndex (moranMult B f ε) M) + 1 <
      moranMult B f ε (blockIndex (moranMult B f ε) M)) :
    u * (-Real.log (moranRadius B f ε (M + 1))) ≤ moranCardLogTarget B f ε s₀ M := by
  dsimp only [moranCardLogTarget]
  let t := moranMult B f ε; let ℓ := moranWordLen B ε
  let χ := moranBlockLyap B ε
  let m := blockIndex t M; let s := M - blockPrefixCount t m
  change 3 ≤ m at hm_ge3
  change s + 1 < t m at hs_step
  have ht : ∀ j : ℕ, 1 ≤ t j := one_le_moranMult B f ε
  have hℓ : ∀ j : ℕ, 1 ≤ ℓ j := one_le_moranWordLen hτ hε0 hε
  have hm_pos : 1 ≤ m := by omega
  have hm_sub : m - 1 + 1 = m := by omega
  have hlo : blockPrefixCount t m ≤ M := blockPrefixCount_le_blockIndex ht M
  have hχ_m1 : 1 ≤ χ (m - 1) := lyapunov_blockBernoulliMeasure_ge_one hτ hε0 hε (by omega)
  have hχ_m : 1 ≤ χ m := lyapunov_blockBernoulliMeasure_ge_one hτ hε0 hε hm_pos
  have hℓ_m1 : (1 : ℝ) ≤ ℓ (m - 1) := by exact_mod_cast hℓ (m - 1)
  have hℓ_m : (1 : ℝ) ≤ ℓ m := by exact_mod_cast hℓ m
  have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm_sub
  have hrate_m1 : 6 * u + 5 ≤ ((s₀ - u) / 2) * (m : ℝ) := by
    have hle : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    nlinarith
  have hM1_eq : M + 1 = blockPrefixCount t m + (s + 1) := by omega
  have hidx1 : blockIndex t (M + 1) = m := by
    rw [hM1_eq]; exact blockIndex_add_of_lt ht hs_step
  have hrem1 : M + 1 - blockPrefixCount t m = s + 1 := by omega
  have hrad_log : -Real.log (moranRadius B f ε (M + 1)) =
      (t (m - 1) * ℓ (m - 1) : ℝ) * (χ (m - 1) + 3 / (m : ℝ)) +
        ((s + 1 : ℝ) * ℓ m) * (χ m + 2 / ((m : ℝ) + 1)) := by
    rw [moranRadius, Real.log_exp]
    dsimp only [t, ℓ, χ]
    rw [hidx1, hrem1, hm_cast]
    push_cast
    ring
  rw [hrad_log]
  by_cases hsm : s < m
  · have hsmall := moran_small_s_dom hτ (f := f) hε0 hε (m - 2)
    have h21 : m - 2 + 1 = m - 1 := by omega
    have h22 : m - 2 + 2 = m := by omega
    have h23 : ((m - 2 : ℕ) : ℝ) + 1 = (m : ℝ) - 1 := by
      have : (m - 2) + 1 = m - 1 := by omega
      have hcast : (((m - 2 + 1 : ℕ) : ℝ)) = (m : ℝ) - 1 := by
        rw [this, Nat.cast_sub hm_pos, Nat.cast_one]
      push_cast at hcast
      linarith
    have h24 : ((m - 2 : ℕ) : ℝ) + 2 = (m : ℝ) := by exact_mod_cast h22
    have h25 : ((m - 2 : ℕ) : ℝ) + 3 = (m : ℝ) + 1 := by
      exact_mod_cast (by omega : m - 2 + 3 = m + 1)
    rw [h21, h22, h23, h24, h25] at hsmall
    have hm_ge3_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge3
    have hs_le_m : (s : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast (by omega : s ≤ m - 1)
    have h_s1_term : ((s + 1 : ℝ) * ℓ m) * (χ m + 2 / ((m : ℝ) + 1)) ≤
        2 * ((t (m - 1) * ℓ (m - 1) : ℝ) / (m : ℝ)) := by
      have h1 : (s + 1 : ℝ) ≤ 2 * ((m : ℝ) - 1) := by linarith
      have h2 : ((s + 1 : ℝ) * ℓ m) * (χ m + 2 / ((m : ℝ) + 1)) ≤
          2 * (((m : ℝ) - 1) * (ℓ m : ℝ) * (χ m + 2 / ((m : ℝ) + 1))) := by
        nlinarith [show (0 : ℝ) ≤ (ℓ m : ℝ) * (χ m + 2 / ((m : ℝ) + 1)) by positivity]
      linarith
    have h_s_term : -((t (m - 1) * ℓ (m - 1) : ℝ) / (m : ℝ)) ≤
        (s * ℓ m : ℝ) * (s₀ * χ m - 1 / ((m : ℝ) + 1)) := by
      have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
      have hχm_nn : 0 ≤ χ m := ENNReal.toReal_nonneg
      have hs₀_nn : 0 ≤ s₀ := by linarith
      have hχ_nn : 0 ≤ ((m : ℝ) - 1) * (ℓ m : ℝ) * χ m := by positivity
      have h1 : ((m : ℝ) - 1) * (ℓ m : ℝ) * (2 / ((m : ℝ) + 1)) ≤
          (t (m - 1) * ℓ (m - 1) : ℝ) / (m : ℝ) := by linarith
      have h2a : (s : ℝ) * (ℓ m : ℝ) ≤ ((m : ℝ) - 1) * (ℓ m : ℝ) :=
        mul_le_mul_of_nonneg_right hs_le_m (Nat.cast_nonneg _)
      have hfrac : (1 : ℝ) / ((m : ℝ) + 1) ≤ 2 / ((m : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      have h2 : (s * ℓ m : ℝ) * (1 / ((m : ℝ) + 1)) ≤
          ((m : ℝ) - 1) * (ℓ m : ℝ) * (2 / ((m : ℝ) + 1)) :=
        mul_le_mul h2a hfrac (by positivity) (by positivity)
      have h3 : 0 ≤ (s * ℓ m : ℝ) * (s₀ * χ m) := by positivity
      linarith
    have h_inner : u * (χ (m - 1) + 5 / (m : ℝ)) ≤ s₀ * χ (m - 1) - 2 / (m : ℝ) := by
      have hdiv_le : (5 * u + 2) / (m : ℝ) ≤ s₀ - u := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < m)]
        linarith
      have hχ_scale : s₀ - u ≤ (s₀ - u) * χ (m - 1) :=
        le_mul_of_one_le_right (by linarith) hχ_m1
      have hid : (5 * u + 2) / (m : ℝ) = u * (5 / (m : ℝ)) + 2 / (m : ℝ) := by ring
      linarith
    have h_main : u * ((t (m - 1) * ℓ (m - 1) : ℝ) * (χ (m - 1) + 5 / (m : ℝ))) ≤
        (t (m - 1) * ℓ (m - 1) : ℝ) * (s₀ * χ (m - 1) - 2 / (m : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left h_inner
        (by positivity : 0 ≤ (t (m - 1) * ℓ (m - 1) : ℝ))
      linarith [show u * ((t (m - 1) * ℓ (m - 1) : ℝ) * (χ (m - 1) + 5 / (m : ℝ))) =
        (t (m - 1) * ℓ (m - 1) : ℝ) * (u * (χ (m - 1) + 5 / (m : ℝ))) by ring]
    have h_lhs_le :
        u * ((t (m - 1) * ℓ (m - 1) : ℝ) * (χ (m - 1) + 3 / (m : ℝ)) +
          ((s + 1 : ℝ) * ℓ m) * (χ m + 2 / ((m : ℝ) + 1))) ≤
        u * ((t (m - 1) * ℓ (m - 1) : ℝ) * (χ (m - 1) + 5 / (m : ℝ))) := by
      have hsum : (t (m - 1) * ℓ (m - 1) : ℝ) * (χ (m - 1) + 3 / (m : ℝ)) +
          2 * ((t (m - 1) * ℓ (m - 1) : ℝ) / (m : ℝ)) =
          (t (m - 1) * ℓ (m - 1) : ℝ) * (χ (m - 1) + 5 / (m : ℝ)) := by ring
      have h1 : (t (m - 1) * ℓ (m - 1) : ℝ) * (χ (m - 1) + 3 / (m : ℝ)) +
          ((s + 1 : ℝ) * ℓ m) * (χ m + 2 / ((m : ℝ) + 1)) ≤
          (t (m - 1) * ℓ (m - 1) : ℝ) * (χ (m - 1) + 5 / (m : ℝ)) := by linarith
      exact mul_le_mul_of_nonneg_left h1 hu0.le
    have h_rhs_ge :
        (t (m - 1) * ℓ (m - 1) : ℝ) * (s₀ * χ (m - 1) - 2 / (m : ℝ)) ≤
        (t (m - 1) * ℓ (m - 1) : ℝ) * (s₀ * χ (m - 1) - 1 / (m : ℝ)) +
          (s * ℓ m : ℝ) * (s₀ * χ m - 1 / ((m : ℝ) + 1)) := by
      have hsub_id : (t (m - 1) * ℓ (m - 1) : ℝ) * (s₀ * χ (m - 1) - 2 / (m : ℝ)) =
          (t (m - 1) * ℓ (m - 1) : ℝ) * (s₀ * χ (m - 1) - 1 / (m : ℝ)) -
            (t (m - 1) * ℓ (m - 1) : ℝ) / (m : ℝ) := by ring
      linarith
    exact h_lhs_le.trans (h_main.trans h_rhs_ge)
  · have hs_ge_m : (m : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : m ≤ s)
    have hpart1 : u * ((t (m - 1) * ℓ (m - 1) : ℝ) * (χ (m - 1) + 3 / (m : ℝ))) ≤
        (t (m - 1) * ℓ (m - 1) : ℝ) * (s₀ * χ (m - 1) - 1 / (m : ℝ)) := by
      have h_inner1 : u * (χ (m - 1) + 3 / (m : ℝ)) ≤ s₀ * χ (m - 1) - 1 / (m : ℝ) := by
        have hdiv_le : (3 * u + 1) / (m : ℝ) ≤ s₀ - u := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < m)]
          linarith
        have hχ_scale : s₀ - u ≤ (s₀ - u) * χ (m - 1) :=
          le_mul_of_one_le_right (by linarith) hχ_m1
        have hid : (3 * u + 1) / (m : ℝ) = u * (3 / (m : ℝ)) + 1 / (m : ℝ) := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left h_inner1
        (by positivity : 0 ≤ (t (m - 1) * ℓ (m - 1) : ℝ))
      linarith [show u * ((t (m - 1) * ℓ (m - 1) : ℝ) * (χ (m - 1) + 3 / (m : ℝ))) =
        (t (m - 1) * ℓ (m - 1) : ℝ) * (u * (χ (m - 1) + 3 / (m : ℝ))) by ring]
    have hpart2 : u * (((s + 1 : ℝ) * ℓ m) * (χ m + 2 / ((m : ℝ) + 1))) ≤
        (s * ℓ m : ℝ) * (s₀ * χ m - 1 / ((m : ℝ) + 1)) := by
      have hu_s1 : u * (s + 1 : ℝ) ≤ ((u + s₀) / 2) * (s : ℝ) := by
        have h1 : 2 * u ≤ (s₀ - u) * (s : ℝ) := by nlinarith
        linarith
      have hs_div_le : (4 * u + 1) * ((s : ℝ) / ((m : ℝ) + 1)) ≤
          ((s₀ - u) / 2) * (s : ℝ) := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
        nlinarith
      have h_inner : u * (s + 1 : ℝ) * (χ m + 2 / ((m : ℝ) + 1)) ≤
          (s : ℝ) * (s₀ * χ m - 1 / ((m : ℝ) + 1)) := by
        have hχm_nn : 0 ≤ χ m := ENNReal.toReal_nonneg
        have hχ_part : u * (s + 1 : ℝ) * χ m ≤ ((u + s₀) / 2) * (s : ℝ) * χ m :=
          mul_le_mul_of_nonneg_right hu_s1 hχm_nn
        have hs1_le_2s : (s + 1 : ℝ) ≤ 2 * (s : ℝ) := by linarith
        have h2u_part : u * (s + 1 : ℝ) * (2 / ((m : ℝ) + 1)) ≤
            (4 * u) * ((s : ℝ) / ((m : ℝ) + 1)) := by
          have h1 : u * (s + 1 : ℝ) ≤ 2 * u * (s : ℝ) := by nlinarith
          have h2 := mul_le_mul_of_nonneg_right h1
            (by positivity : 0 ≤ 2 / ((m : ℝ) + 1))
          linarith [show 2 * u * (s : ℝ) * (2 / ((m : ℝ) + 1)) =
            (4 * u) * ((s : ℝ) / ((m : ℝ) + 1)) by ring]
        have hs_part : ((s₀ - u) / 2) * (s : ℝ) ≤ ((s₀ - u) / 2) * (s : ℝ) * χ m :=
          le_mul_of_one_le_right (mul_nonneg (by linarith) (Nat.cast_nonneg s)) hχ_m
        have hdiv1 : (s : ℝ) * (1 / ((m : ℝ) + 1)) = (s : ℝ) / ((m : ℝ) + 1) := by ring
        have h4u1 : (4 * u + 1) * ((s : ℝ) / ((m : ℝ) + 1)) =
            4 * u * ((s : ℝ) / ((m : ℝ) + 1)) + (s : ℝ) / ((m : ℝ) + 1) := by ring
        have hs0_id : ((u + s₀) / 2) * (s : ℝ) * χ m + ((s₀ - u) / 2) * (s : ℝ) * χ m =
            (s : ℝ) * (s₀ * χ m) := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_right h_inner (Nat.cast_nonneg (ℓ m))
      have h_id1 : u * (((s + 1 : ℝ) * ℓ m) * (χ m + 2 / ((m : ℝ) + 1))) =
          u * (s + 1 : ℝ) * (χ m + 2 / ((m : ℝ) + 1)) * (ℓ m : ℝ) := by ring
      have h_id2 : (s * ℓ m : ℝ) * (s₀ * χ m - 1 / ((m : ℝ) + 1)) =
          (s : ℝ) * (s₀ * χ m - 1 / ((m : ℝ) + 1)) * (ℓ m : ℝ) := by ring
      linarith
    linarith

private lemma moran_radius_exp_bound_wrap {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {f : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2)
    {u s₀ : ℝ} (hu0 : 0 < u) (hus₀ : u < s₀) {M : ℕ}
    (hm_ge3 : 3 ≤ blockIndex (moranMult B f ε) M)
    (hM_rate : 6 * u + 5 ≤ ((s₀ - u) / 2) * ((blockIndex (moranMult B f ε) M - 1 : ℕ) : ℝ))
    (hs_not : ¬ (M - blockPrefixCount (moranMult B f ε) (blockIndex (moranMult B f ε) M) + 1 <
      moranMult B f ε (blockIndex (moranMult B f ε) M))) :
    u * (-Real.log (moranRadius B f ε (M + 1))) ≤ moranCardLogTarget B f ε s₀ M := by
  dsimp only [moranCardLogTarget]
  let t := moranMult B f ε; let ℓ := moranWordLen B ε
  let χ := moranBlockLyap B ε
  let m := blockIndex t M; let s := M - blockPrefixCount t m
  change 3 ≤ m at hm_ge3
  change ¬ (s + 1 < t m) at hs_not
  have ht : ∀ j : ℕ, 1 ≤ t j := one_le_moranMult B f ε
  have hℓ : ∀ j : ℕ, 1 ≤ ℓ j := one_le_moranWordLen hτ hε0 hε
  have hm_pos : 1 ≤ m := by omega
  have hm_sub : m - 1 + 1 = m := by omega
  have hM_ge_t0 : t 0 ≤ M := by
    have h1 : blockPrefixCount t 1 ≤ blockPrefixCount t m :=
      (strictMono_blockPrefixCount ht).monotone hm_pos
    rw [blockPrefixCount_succ, blockPrefixCount_zero, zero_add] at h1
    exact h1.trans (blockPrefixCount_le_blockIndex ht M)
  obtain ⟨_, hs_lt, hM_eq⟩ := moranBlock_decomp ht hM_ge_t0 (m := m) (s := s) rfl rfl
  have hχ_m1 : 1 ≤ χ (m - 1) := lyapunov_blockBernoulliMeasure_ge_one hτ hε0 hε (by omega)
  have hχ_m : 1 ≤ χ m := lyapunov_blockBernoulliMeasure_ge_one hτ hε0 hε hm_pos
  have hℓ_m1 : (1 : ℝ) ≤ ℓ (m - 1) := by exact_mod_cast hℓ (m - 1)
  have hℓ_m : (1 : ℝ) ≤ ℓ m := by exact_mod_cast hℓ m
  have ht_m : (m : ℝ) + 2 ≤ t m := by
    have h1 := add_three_le_moranMult_succ B f ε (m - 1)
    have h2 : m - 1 + 3 = m + 2 := by omega
    rw [hm_sub, h2] at h1; exact_mod_cast h1
  have hrate_m1 : 6 * u + 5 ≤ ((s₀ - u) / 2) * (m : ℝ) := by
    have hle : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    nlinarith
  have hrate_m : 6 * u + 5 ≤ ((s₀ - u) / 2) * ((m : ℝ) + 1) := by linarith
  have hs_eq : s = t m - 1 := by omega
  have hM1_eq : M + 1 = blockPrefixCount t (m + 1) + 0 := by
    rw [blockPrefixCount_succ]; omega
  have hidx1 : blockIndex t (M + 1) = m + 1 := by
    rw [hM1_eq]; exact blockIndex_add_of_lt ht (one_le_moranMult B f ε (m + 1))
  have hrem1 : M + 1 - blockPrefixCount t (m + 1) = 0 := by omega
  have hrad_log : -Real.log (moranRadius B f ε (M + 1)) =
      (t m * ℓ m : ℝ) * (χ m + 3 / ((m : ℝ) + 1)) := by
    rw [moranRadius, Real.log_exp]
    dsimp only [t, ℓ, χ]
    rw [hidx1, hrem1, Nat.add_sub_cancel, Nat.cast_zero, zero_mul, zero_mul, sub_zero, neg_neg]
  rw [hrad_log]
  have htm_eq_s1 : (t m : ℝ) = (s : ℝ) + 1 := by
    have : t m = s + 1 := by omega
    exact_mod_cast this
  have hs_ge_m1 : (m : ℝ) + 1 ≤ (s : ℝ) := by linarith
  have hfirst_nn : 0 ≤ (t (m - 1) * ℓ (m - 1) : ℝ) * (s₀ * χ (m - 1) - 1 / (m : ℝ)) := by
    have hpos1 : 0 ≤ s₀ * χ (m - 1) - 1 / (m : ℝ) := by
      have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
      have h1 : 1 ≤ ((s₀ - u) / 2) * (m : ℝ) := by linarith
      have h2 : 1 / (m : ℝ) ≤ (s₀ - u) / 2 := (div_le_iff₀ (by positivity)).mpr h1
      nlinarith
    positivity
  have hu_s1 : u * ((s : ℝ) + 1) ≤ ((u + s₀) / 2) * (s : ℝ) := by
    have h1 : 2 * u ≤ (s₀ - u) * (s : ℝ) := by nlinarith
    linarith
  have hs_div_le : (6 * u + 1) * ((s : ℝ) / ((m : ℝ) + 1)) ≤ ((s₀ - u) / 2) * (s : ℝ) := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    nlinarith
  have h_inner : u * ((s : ℝ) + 1) * (χ m + 3 / ((m : ℝ) + 1)) ≤
      (s : ℝ) * (s₀ * χ m - 1 / ((m : ℝ) + 1)) := by
    have hχm_nn : 0 ≤ χ m := ENNReal.toReal_nonneg
    have hχ_part : u * ((s : ℝ) + 1) * χ m ≤ ((u + s₀) / 2) * (s : ℝ) * χ m :=
      mul_le_mul_of_nonneg_right hu_s1 hχm_nn
    have hs1_le_2s : (s + 1 : ℝ) ≤ 2 * (s : ℝ) := by linarith
    have h3u_part : u * ((s : ℝ) + 1) * (3 / ((m : ℝ) + 1)) ≤
        (6 * u) * ((s : ℝ) / ((m : ℝ) + 1)) := by
      have h1 : u * ((s : ℝ) + 1) ≤ 2 * u * (s : ℝ) := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1
        (by positivity : 0 ≤ 3 / ((m : ℝ) + 1))
      linarith [show 2 * u * (s : ℝ) * (3 / ((m : ℝ) + 1)) =
        (6 * u) * ((s : ℝ) / ((m : ℝ) + 1)) by ring]
    have hs_part : ((s₀ - u) / 2) * (s : ℝ) ≤ ((s₀ - u) / 2) * (s : ℝ) * χ m :=
      le_mul_of_one_le_right (mul_nonneg (by linarith) (Nat.cast_nonneg s)) hχ_m
    have hdiv1 : (s : ℝ) * (1 / ((m : ℝ) + 1)) = (s : ℝ) / ((m : ℝ) + 1) := by ring
    have h6u1 : (6 * u + 1) * ((s : ℝ) / ((m : ℝ) + 1)) =
        6 * u * ((s : ℝ) / ((m : ℝ) + 1)) + (s : ℝ) / ((m : ℝ) + 1) := by ring
    have hs0_id : ((u + s₀) / 2) * (s : ℝ) * χ m + ((s₀ - u) / 2) * (s : ℝ) * χ m =
        (s : ℝ) * (s₀ * χ m) := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_right h_inner (Nat.cast_nonneg (ℓ m))
  have h_id1 : u * (((s : ℝ) + 1) * ℓ m) * (χ m + 3 / ((m : ℝ) + 1)) =
      (u * ((s : ℝ) + 1) * (χ m + 3 / ((m : ℝ) + 1))) * (ℓ m : ℝ) := by ring
  have h_id2 : (s * ℓ m : ℝ) * (s₀ * χ m - 1 / ((m : ℝ) + 1)) =
      ((s : ℝ) * (s₀ * χ m - 1 / ((m : ℝ) + 1))) * (ℓ m : ℝ) := by ring
  rw [htm_eq_s1]
  linarith

private lemma moran_radius_rpow_ge {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {f : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2)
    {u s₀ : ℝ} (hu0 : 0 < u) (hus₀ : u < s₀)
    {M₀ M : ℕ}
    (h_ent : ∀ j : ℕ, M₀ ≤ j →
      s₀ * (gaussLyapunovExponent (blockBernoulliMeasure B ε j)).toReal ≤
        (kolmogorovSinaiEntropy gaussMap (blockBernoulliMeasure B ε j)).toReal)
    (hM_lo : blockPrefixCount (moranMult B f ε) (M₀ + 2) ≤ M)
    (hm_ge3 : 3 ≤ blockIndex (moranMult B f ε) M)
    (hM_rate : 6 * u + 5 ≤ ((s₀ - u) / 2) * ((blockIndex (moranMult B f ε) M - 1 : ℕ) : ℝ)) :
    4 * (((moranCodeFinset B f ε M).card : ℝ)⁻¹) ≤ 4 * (moranRadius B f ε (M + 1)) ^ u := by
  let t := moranMult B f ε
  have ht : ∀ j : ℕ, 1 ≤ t j := one_le_moranMult B f ε
  let m := blockIndex t M
  have hm_ge : M₀ + 2 ≤ m := by
    change blockPrefixCount t (M₀ + 2) ≤ M at hM_lo
    by_contra! hlt
    have h1 : blockPrefixCount t (m + 1) ≤ blockPrefixCount t (M₀ + 2) :=
      (strictMono_blockPrefixCount ht).monotone (Nat.succ_le_of_lt hlt)
    have h2 : M < blockPrefixCount t (m + 1) := lt_blockPrefixCount_blockIndex_succ ht M
    have h3 : M < blockPrefixCount t (M₀ + 2) := lt_of_lt_of_le h2 h1
    exact not_lt_of_ge hM_lo h3
  have hcard_pos : (0 : ℝ) < (moranCodeFinset B f ε M).card := by
    exact_mod_cast (nonempty_moranCodeFinset hτ hε0 hε M).card_pos
  have hcard_lb := log_card_moranCodeFinset_ge hτ (f := f) hε0 hε h_ent hm_ge
  have hexp_goal : u * (-Real.log (moranRadius B f ε (M + 1))) ≤
      Real.log ((moranCodeFinset B f ε M).card : ℝ) := by
    by_cases hs_step : M - blockPrefixCount t (blockIndex t M) + 1 < t (blockIndex t M)
    · exact (moran_radius_exp_bound_step hτ (f := f) hε0 hε hu0 hus₀ hm_ge3 hM_rate hs_step).trans
        hcard_lb
    · exact (moran_radius_exp_bound_wrap hτ (f := f) hε0 hε hu0 hus₀ hm_ge3 hM_rate hs_step).trans
        hcard_lb
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ((moranCodeFinset B f ε M).card : ℝ)⁻¹
      = Real.exp (-Real.log ((moranCodeFinset B f ε M).card : ℝ)) := by
        rw [Real.exp_neg, Real.exp_log hcard_pos]
    _ ≤ Real.exp (u * Real.log (moranRadius B f ε (M + 1))) := by
        rw [Real.exp_le_exp]
        linarith
    _ = (moranRadius B f ε (M + 1)) ^ u := by
        rw [mul_comm u, ← Real.rpow_def_of_pos (moranRadius_pos B f ε (M + 1)) u]

/-- Pointwise dimension lower bound (Eq. (4.7)): for every $x \in \Lambda$,
$\underline{d}_\nu(x) \ge \tau(B)/2 - \varepsilon$. -/
theorem moranFrostmanMeasure_le_lowerPointwiseDim {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    (f : ℕ → ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2)
    {x : ℝ} (hx : x ∈ moranLimitSet B f ε) :
    ENNReal.ofReal (exponentOfConvergence B / 2 - ε) ≤
      lowerPointwiseDim (moranFrostmanMeasure hτ f hε0 hε) x := by
  have := isProbabilityMeasure_moranFrostmanMeasure hτ f hε0 hε
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  set s_lim : ℝ := exponentOfConvergence B / 2 - ε
  have hs_lim_pos : 0 < s_lim := sub_pos.mpr hε
  set u : ℝ := s_lim - min (δ : ℝ) (s_lim / 2)
  have hu0 : 0 < u := by
    have : min (δ : ℝ) (s_lim / 2) ≤ s_lim / 2 := min_le_right _ _
    dsimp only [u]; linarith
  have hus_lim : u < s_lim := by
    have : 0 < min (δ : ℝ) (s_lim / 2) := lt_min (NNReal.coe_pos.mpr hδ) (by linarith)
    dsimp only [u]; linarith
  have hu_add : ENNReal.ofReal s_lim ≤ ENNReal.ofReal u + δ := by
    have hle : s_lim ≤ u + (δ : ℝ) := by
      have : min (δ : ℝ) (s_lim / 2) ≤ (δ : ℝ) := min_le_left _ _
      dsimp only [u]; linarith
    refine (ENNReal.ofReal_le_ofReal hle).trans ?_
    rw [ENNReal.ofReal_add hu0.le (NNReal.coe_nonneg δ), ENNReal.ofReal_coe_nnreal]
  refine hu_add.trans (add_le_add_left ?_ _)
  refine ofReal_le_lowerPointwiseDim_of_eventually_le_mul_rpow (C := 4) ?_
  let s₀ : ℝ := (u + s_lim) / 2
  have hus₀ : u < s₀ := by dsimp [s₀]; linarith
  have hs₀ : s₀ < exponentOfConvergence B / 2 - ε := by
    have hlt : s₀ < s_lim := by dsimp [s₀]; linarith
    exact hlt
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (eventually_entropy_ge_mul_lyapunov hτ hε0 hε (hu0.trans hus₀) hs₀)
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt ((6 * u + 5) / ((s₀ - u) / 2))
  let t := moranMult B f ε
  have ht : ∀ j : ℕ, 1 ≤ t j := one_le_moranMult B f ε
  let M_base := max M₀ (K₁ + 1)
  let M_min := blockPrefixCount t (M_base + 2)
  have hM_min_t0 : t 0 ≤ M_min := by
    have h1 : blockPrefixCount t 1 ≤ M_min :=
      (strictMono_blockPrefixCount ht).monotone (by omega : 1 ≤ M_base + 2)
    simpa [blockPrefixCount_succ] using h1
  refine Filter.Eventually.mono (Ioo_mem_nhdsGT (moranRadius_pos B f ε M_min)) fun r hr ↦ ?_
  have hex_M : ∃ M : ℕ, M_min ≤ M ∧ moranRadius B f ε (M + 1) < r := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_moranRadius hτ hε0 hε).eventually (Iio_mem_nhds hr.1))
    exact ⟨max M_min N, le_max_left _ _, hN (max M_min N + 1) (by omega)⟩
  classical
  let M := Nat.find hex_M
  have hM_spec := Nat.find_spec hex_M
  have hM_ge_min : M_min ≤ M := hM_spec.1
  have hM_t0 : t 0 ≤ M := hM_min_t0.trans hM_ge_min
  have hrad_lt : moranRadius B f ε (M + 1) < r := hM_spec.2
  have hrad_ge : r ≤ moranRadius B f ε M := by
    by_cases hMeq : M = M_min
    · rw [hMeq]; exact hr.2.le
    · obtain ⟨M', hM'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
      have hM'_ge : M_min ≤ M' := by omega
      have hnot : ¬ (M_min ≤ M' ∧ moranRadius B f ε (M' + 1) < r) :=
        Nat.find_min hex_M (m := M') (by omega)
      rw [hM']
      by_contra! hlt
      exact hnot ⟨hM'_ge, hlt⟩
  have hidx_ge : M_base + 2 ≤ blockIndex t M := by
    by_contra! hlt
    have h1 : blockPrefixCount t (blockIndex t M + 1) ≤ M_min :=
      (strictMono_blockPrefixCount ht).monotone (Nat.succ_le_of_lt hlt)
    have h2 := lt_blockPrefixCount_blockIndex_succ ht M
    omega
  have hM_rate : 6 * u + 5 ≤ ((s₀ - u) / 2) * ((blockIndex t M - 1 : ℕ) : ℝ) := by
    have hK₁_le : (K₁ : ℝ) ≤ ((blockIndex t M - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : K₁ ≤ blockIndex t M - 1)
    have h1 : 6 * u + 5 ≤ (K₁ : ℝ) * ((s₀ - u) / 2) :=
      (div_lt_iff₀ (by linarith : (0 : ℝ) < (s₀ - u) / 2)).mp hK₁ |>.le
    nlinarith
  have hball := moranFrostmanMeasure_ball_le_four_mul hτ f hε0 hε hM_t0 hrad_ge hx
  have hrpow := moran_radius_rpow_ge hτ (f := f) hε0 hε hu0 hus₀
    (fun j hj ↦ hM₀ j (le_trans (le_max_left _ _) hj)) hM_ge_min
    (by dsimp only [t] at hidx_ge; omega) hM_rate
  have hr_mono : 4 * (moranRadius B f ε (M + 1)) ^ u ≤ 4 * r ^ u :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (moranRadius_pos B f ε (M + 1)).le hrad_lt.le hu0.le) (by norm_num)
  exact hball.trans (ENNReal.ofReal_le_ofReal (hrpow.trans hr_mono))

/-- Fixed-$\varepsilon$ Hausdorff dimension lower bound (Eq. (4.1)):
$\dim_{\mathrm{H}} G(B, f) \ge \tau(B)/2 - \varepsilon$. -/
theorem dimH_slowlyGrowingPartialQuotientSet_ge_sub {B : Set ℕ}
    (hτ : 0 < exponentOfConvergence B) {f : ℕ → ℝ}
    (hf_ge : ∀ n : ℕ, 1 ≤ n → ((sInf (B ∩ Set.Ici 1) : ℕ) : ℝ) ≤ f n)
    (hf_tendsto : Tendsto f atTop atTop)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) :
    ENNReal.ofReal (exponentOfConvergence B / 2 - ε) ≤
      dimH (slowlyGrowingPartialQuotientSet B f) := by
  have := isProbabilityMeasure_moranFrostmanMeasure hτ f hε0 hε
  have hμΛ : 0 < moranFrostmanMeasure hτ f hε0 hε (moranLimitSet B f ε) := by
    rw [moranFrostmanMeasure_limitSet_eq_one hτ f hε0 hε]
    exact zero_lt_one
  have hdim_Λ : ENNReal.ofReal (exponentOfConvergence B / 2 - ε) ≤
      dimH (moranLimitSet B f ε) :=
    ofReal_le_dimH_of_forall_le_lowerPointwiseDim hμΛ fun x hx ↦
      moranFrostmanMeasure_le_lowerPointwiseDim hτ f hε0 hε hx
  exact hdim_Λ.trans (dimH_mono
    (moranLimitSet_subset_slowlyGrowingPartialQuotientSet hτ hf_ge hf_tendsto hε0 hε))

/-- Universal Hausdorff dimension lower bound (Eq. (4.1)):
$\dim_{\mathrm{H}} G(B, f) \ge \tau(B)/2$. -/
theorem dimH_slowlyGrowingPartialQuotientSet_ge {B : Set ℕ} {f : ℕ → ℝ}
    (hf_ge : ∀ n : ℕ, 1 ≤ n → ((sInf (B ∩ Set.Ici 1) : ℕ) : ℝ) ≤ f n)
    (hf_tendsto : Tendsto f atTop atTop) :
    ENNReal.ofReal (exponentOfConvergence B / 2) ≤
      dimH (slowlyGrowingPartialQuotientSet B f) := by
  by_cases hτ : 0 < exponentOfConvergence B
  · let ε : ℕ → ℝ := fun n ↦ (exponentOfConvergence B / 2) / ((n : ℝ) + 2)
    have htend_ε : Tendsto ε atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (exponentOfConvergence B / 2) * (((n + 1 : ℕ) : ℝ) + 1)⁻¹)
          atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).const_mul
            (exponentOfConvergence B / 2)
      refine h1.congr fun n ↦ ?_
      dsimp [ε]; rw [Nat.cast_add, Nat.cast_one, add_assoc, div_eq_mul_inv]; ring
    have htend_sub : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (exponentOfConvergence B / 2 - ε n))
        atTop (𝓝 (ENNReal.ofReal (exponentOfConvergence B / 2))) :=
      (ENNReal.continuous_ofReal.tendsto (exponentOfConvergence B / 2)).comp
        (by simpa [sub_zero] using
          (tendsto_const_nhds (x := exponentOfConvergence B / 2)).sub htend_ε)
    refine le_of_tendsto htend_sub (Eventually.of_forall fun n ↦ ?_)
    have hε0 : 0 < ε n := by dsimp [ε]; positivity
    have hε : ε n < exponentOfConvergence B / 2 := by
      dsimp [ε]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]; nlinarith
    exact dimH_slowlyGrowingPartialQuotientSet_ge_sub hτ hf_ge hf_tendsto hε0 hε
  · push Not at hτ; rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]; exact zero_le

end FrostmanMeasure

end Papers.arxiv_2111_02694
