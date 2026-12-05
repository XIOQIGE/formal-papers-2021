module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Carlos Cantero, Joan Orobitg,
   "Skeleton for the one-dimensional aggregation equation", arXiv:2112.14095v2,
   https://arxiv.org/abs/2112.14095v2. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14095.Flow

/-!
# Blow-Up Skeleton of Bounded Open Initial Sets

This module formalizes Section 2 (`\label{skeopen}`) of Cantero and Orobitg:

1. **Forward evolution (`thm_skeleton_open`, `\label{thmskeleton1}`)**: For any bounded open
   initial set $\Omega_0 = \bigcup_{i} (\alpha_i, \beta_i)$ decomposed into pairwise disjoint
   open intervals, every point in $[\alpha_i, \beta_i]$ converges as $t \to 1^-$ to
   $x_i := \alpha_i + v_0(\alpha_i)$, the skeleton is $\Omega_1 = \bigcup_{i} \{x_i\}$, and the
   evolving patch measures $\mathrm{d}\mu_t = \rho(\cdot, t)\,\mathrm{d}x$ converge weakly as
   $t \to 1^-$ to $\mu_1 = \sum_i |I_i|\delta_{x_i}$.
2. **Inverse construction (`thm_skeleton_open_inverse`, `\label{thmskeleton2}`)**: Given any
   bounded countable family of distinct points $\{x_j\}$ contained in a closed interval
   $[c, d]$ and positive weights $c_j > 0$ summing to $2L$, setting $l_i = \sum_{x_j < x_i} c_j$,
   $a_i = x_i + l_i - L$, and $b_i = a_i + c_i$ produces a bounded open set
   $\Omega_0 = \bigcup_i (a_i, b_i) \subseteq [c - L, d + L]$ whose skeleton is
   $\bigcup_i \{x_i\}$ and whose evolving measures converge weakly to $\sum_i c_i \delta_{x_i}$.
3. **Non-uniqueness (`remark_nonuniqueness_open`)**: Replacing $\Omega_0$ by any measurable
   intermediate set $\Omega_0 \subseteq \tilde{\Omega}_0 \subseteq \bigcup_i [\alpha_i, \beta_i]$
   leaves the velocity field, trajectories, and weak limit measure unchanged.

## Main declarations

- `Papers.arxiv_2112_14095.limitPoint`: the collapse point $x_i = \alpha_i + v_0(\alpha_i)$
  of an interval $(\alpha_i, \beta_i)$.
- `Papers.arxiv_2112_14095.openSetLimitMeasure`: the atomic limit measure
  $\sum_i (\beta_i - \alpha_i)\delta_{x_i}$ as a `FiniteMeasure ℝ`.
- `Papers.arxiv_2112_14095.thm_skeleton_open`: forward skeleton and weak convergence theorem
  for bounded open initial sets (`\label{thmskeleton1}`).
- `Papers.arxiv_2112_14095.skeleton_subset_Icc`: localization $\Omega_1 \subseteq [a+L, b-L]$
  when $\Omega_0 \subseteq [a, b]$ and $|\Omega_0| = 2L$.
- `Papers.arxiv_2112_14095.thm_skeleton_open_inverse`: inverse realization of an arbitrary
  bounded countable atomic measure by an open patch (`\label{thmskeleton2}`).
- `Papers.arxiv_2112_14095.remark_nonuniqueness_open`: invariance under endpoint-filling
  modifications $\Omega_0 \subseteq \tilde{\Omega}_0 \subseteq \bigcup_i [\alpha_i, \beta_i]$.

## Source correspondence

- Section 2:
  - Theorem (`\label{thmskeleton1}`): `limitPoint`, `openSetLimitMeasure`, `thm_skeleton_open`,
    `skeleton_subset_Icc`.
  - Theorem (`\label{thmskeleton2}`): `leftMass`, `leftEndpoint`, `rightEndpoint`,
    `reconstructedOpenSet`, `thm_skeleton_open_inverse`.
  - Remark (Section 2, end): `remark_nonuniqueness_open`.
-/

@[expose] public section

namespace Papers.arxiv_2112_14095

open MeasureTheory Set Filter Topology

/-- The blow-up collapse point $x_i := \alpha_i + v_0(\alpha_i)$ associated with the left
endpoint $\alpha_i$ of a component interval $(\alpha_i, \beta_i)$. -/
noncomputable def limitPoint (Ω₀ : Set ℝ) (αᵢ : ℝ) : ℝ :=
  αᵢ + initialVelocity Ω₀ αᵢ

/-- Unfolding lemma for `limitPoint`. -/
theorem limitPoint_def (Ω₀ : Set ℝ) (αᵢ : ℝ) :
    limitPoint Ω₀ αᵢ = αᵢ + initialVelocity Ω₀ αᵢ := rfl

/-- Every point $x \in [\alpha_i, \beta_i]$ of an open interval $(\alpha_i, \beta_i) \subseteq
\Omega_0$ has the exact same blow-up limit point $X_1(x) = x_i = \alpha_i + v_0(\alpha_i)$. -/
theorem limitFlowMap_eq_limitPoint_of_mem_Icc {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) {αᵢ βᵢ : ℝ} (hsub : Ioo αᵢ βᵢ ⊆ Ω₀) {x : ℝ}
    (hx : x ∈ Icc αᵢ βᵢ) :
    limitFlowMap Ω₀ x = limitPoint Ω₀ αᵢ := by
  rw [limitFlowMap_def, initialVelocity_eq_sub_on_Ioo hΩ₀_meas hΩ₀_fin hsub hx, limitPoint_def]
  ring

/-- Trajectory convergence $X(x, t) \to x_i$ as $t \to 1^-$ for every
$x \in [\alpha_i, \beta_i]$ whenever $(\alpha_i, \beta_i) \subseteq \Omega_0$. -/
theorem tendsto_flowMap_limitPoint {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_fin : volume Ω₀ ≠ ⊤) {αᵢ βᵢ : ℝ} (hsub : Ioo αᵢ βᵢ ⊆ Ω₀) {x : ℝ}
    (hx : x ∈ Icc αᵢ βᵢ) :
    Tendsto (fun t ↦ flowMap Ω₀ t x) (nhdsWithin 1 (Iio 1)) (𝓝 (limitPoint Ω₀ αᵢ)) := by
  rw [← limitFlowMap_eq_limitPoint_of_mem_Icc hΩ₀_meas hΩ₀_fin hsub hx]
  exact (tendsto_flowMap_limitFlowMap Ω₀ x).mono_left nhdsWithin_le_nhds

/-- The atomic limit measure $\mu_1 = \sum_i (\beta_i - \alpha_i)\delta_{x_i}$ as a
`FiniteMeasure ℝ` for a bounded countable disjoint union $\Omega_0 = \bigcup_i (\alpha_i, \beta_i)$.
-/
noncomputable def openSetLimitMeasure {ι : Type*} [Countable ι] (α β : ι → ℝ)
    (hdisj : Pairwise fun i j ↦ Disjoint (Ioo (α i) (β i)) (Ioo (α j) (β j)))
    {Ω₀ : Set ℝ} (hΩ₀_eq : Ω₀ = ⋃ i, Ioo (α i) (β i)) (hΩ₀_bdd : Bornology.IsBounded Ω₀) :
    FiniteMeasure ℝ :=
  ⟨Measure.sum fun i ↦
    ENNReal.ofReal (β i - α i) • Measure.dirac (limitPoint Ω₀ (α i)), ⟨by
      rw [Measure.sum_apply _ MeasurableSet.univ]
      have hterm : ∀ i, (ENNReal.ofReal (β i - α i) •
          Measure.dirac (limitPoint Ω₀ (α i))) univ = volume (Ioo (α i) (β i)) := by
        intro i
        simp [Real.volume_Ioo]
      simp_rw [hterm]
      rw [← measure_iUnion hdisj (fun _ ↦ measurableSet_Ioo), ← hΩ₀_eq]
      exact hΩ₀_bdd.measure_lt_top⟩⟩

/-- Localization of the skeleton (`\label{thmskeleton1}`, proof): if $\Omega_0 \subseteq [a, b]$
is measurable and $|\Omega_0| = 2L$, then $\Omega_1 \subseteq [a + L, b - L]$. -/
theorem skeleton_subset_Icc {Ω₀ : Set ℝ} (hΩ₀_meas : MeasurableSet Ω₀)
    {a b L : ℝ} (hsub : Ω₀ ⊆ Icc a b) (hmass : volume.real Ω₀ = 2 * L) :
    skeleton Ω₀ ⊆ Icc (a + L) (b - L) := by
  have hfin : volume Ω₀ ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hsub)
  have hmono := limitFlowMap_monotone hΩ₀_meas hfin
  rintro _ ⟨x, hx, rfl⟩
  have hxa : a ≤ x := (hsub hx).1
  have hxb : x ≤ b := (hsub hx).2
  have ha : limitFlowMap Ω₀ a = a + L := by
    rw [limitFlowMap_def, initialVelocity_of_le_left hsub hmass le_rfl]
  have hb : limitFlowMap Ω₀ b = b - L := by
    rw [limitFlowMap_def, initialVelocity_of_ge_right hsub hmass le_rfl]
    ring
  exact ⟨ha ▸ hmono hxa, hb ▸ hmono hxb⟩

/-- **Theorem 2.1 (`\label{thmskeleton1}`)**: Let $\Omega_0 = \bigcup_i I_i \subset \mathbb{R}$,
with $I_i = (\alpha_i, \beta_i)$ pairwise disjoint open intervals, be a bounded open set.
Then the skeleton is $\Omega_1 = \bigcup_i \{x_i\}$ with $x_i = \alpha_i + v_0(\alpha_i)$,
and the evolving measures $\mathrm{d}\mu_t = \rho(\cdot, t)\,\mathrm{d}x$ converge weakly as
$t \to 1^-$ to $\mu_1 = \sum_i |I_i|\delta_{x_i}$. -/
theorem thm_skeleton_open {ι : Type*} [Countable ι] (α β : ι → ℝ)
    (hαβ : ∀ i, α i < β i) (hdisj : Pairwise fun i j ↦ Disjoint (Ioo (α i) (β i)) (Ioo (α j) (β j)))
    {Ω₀ : Set ℝ} (hΩ₀_eq : Ω₀ = ⋃ i, Ioo (α i) (β i)) (hΩ₀_bdd : Bornology.IsBounded Ω₀) :
    let hmeas : MeasurableSet Ω₀ := hΩ₀_eq ▸ MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo
    let hfin : volume Ω₀ ≠ ⊤ := hΩ₀_bdd.measure_lt_top.ne
    skeleton Ω₀ = ⋃ i, {limitPoint Ω₀ (α i)} ∧
      Tendsto (evolvingFiniteMeasure Ω₀ hmeas hfin) (nhdsWithin 1 (Iio 1))
        (nhds (openSetLimitMeasure α β hdisj hΩ₀_eq hΩ₀_bdd)) := by
  intro hmeas hfin
  constructor
  · rw [skeleton_def, hΩ₀_eq, image_iUnion]
    refine iUnion_congr fun i ↦ ?_
    have hsub_i : Ioo (α i) (β i) ⊆ Ω₀ := hΩ₀_eq ▸ subset_iUnion (fun j ↦ Ioo (α j) (β j)) i
    have hconst : EqOn (limitFlowMap Ω₀) (fun _ ↦ limitPoint Ω₀ (α i)) (Ioo (α i) (β i)) :=
      fun x hx ↦ limitFlowMap_eq_limitPoint_of_mem_Icc hmeas hfin hsub_i (Ioo_subset_Icc_self hx)
    rw [← hΩ₀_eq, image_congr hconst, (nonempty_Ioo.mpr (hαβ i)).image_const]
  · have hlim_eq : openSetLimitMeasure α β hdisj hΩ₀_eq hΩ₀_bdd =
        limitFiniteMeasure Ω₀ hmeas hfin := by
      apply FiniteMeasure.toMeasure_injective
      simp only [openSetLimitMeasure, FiniteMeasure.toMeasure_mk, limitFiniteMeasure_toMeasure]
      have hrest : volume.restrict Ω₀ = Measure.sum fun i ↦ volume.restrict (Ioo (α i) (β i)) := by
        rw [hΩ₀_eq, Measure.restrict_iUnion hdisj (fun _ ↦ measurableSet_Ioo)]
      rw [hrest, Measure.map_sum (limitFlowMap_continuous hmeas hfin).aemeasurable]
      refine congrArg Measure.sum (funext fun i ↦ ?_)
      have hsub_i : Ioo (α i) (β i) ⊆ Ω₀ := hΩ₀_eq ▸ subset_iUnion (fun j ↦ Ioo (α j) (β j)) i
      have hae : limitFlowMap Ω₀ =ᵐ[volume.restrict (Ioo (α i) (β i))]
          fun _ ↦ limitPoint Ω₀ (α i) := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
        exact ae_of_all _ fun x hx ↦
          limitFlowMap_eq_limitPoint_of_mem_Icc hmeas hfin hsub_i (Ioo_subset_Icc_self hx)
      rw [Measure.map_congr hae, Measure.map_const]
      simp [Real.volume_Ioo]
    rw [hlim_eq]
    exact tendsto_evolvingFiniteMeasure hmeas hfin

/-- Cumulative mass to the left of $x_i$: $l_i := \sum_{x_j < x_i} c_j$. -/
noncomputable def leftMass {ι : Type*} (x w : ι → ℝ) (i : ι) : ℝ :=
  ∑' j : {j : ι // x j < x i}, w j.1

/-- Left endpoint $a_i := x_i + l_i - L$ in the inverse open-set construction. -/
noncomputable def leftEndpoint {ι : Type*} (x w : ι → ℝ) (L : ℝ) (i : ι) : ℝ :=
  x i + leftMass x w i - L

/-- Right endpoint $b_i := a_i + c_i$ in the inverse open-set construction. -/
noncomputable def rightEndpoint {ι : Type*} (x w : ι → ℝ) (L : ℝ) (i : ι) : ℝ :=
  leftEndpoint x w L i + w i

/-- The reconstructed open set $\Omega_0 := \bigcup_i (a_i, b_i)$ realizing a countable
atomic target measure $\mu_1 = \sum_i c_i \delta_{x_i}$. -/
noncomputable def reconstructedOpenSet {ι : Type*} (x w : ι → ℝ) (L : ℝ) : Set ℝ :=
  ⋃ i, Ioo (leftEndpoint x w L i) (rightEndpoint x w L i)

private lemma leftMass_lt_sub_of_lt {ι : Type*} {x w : ι → ℝ}
    (hw_pos : ∀ j, 0 < w j) (hw_sum : Summable w) {i k : ι} (hik : x i < x k) :
    leftMass x w i + w i ≤ leftMass x w k := by
  have hsub_k : Summable (fun j : {j : ι // x j < x k} ↦ w j.1) :=
    hw_sum.subtype _
  let f : Unit ⊕ {j : ι // x j < x i} → {j : ι // x j < x k}
    | .inl () => ⟨i, hik⟩
    | .inr j => ⟨j.1, j.2.trans hik⟩
  have hf_inj : Function.Injective f := by
    rintro (⟨⟩ | a) (⟨⟩ | b) h
    · rfl
    · have h1 : i = b.1 := congrArg Subtype.val h
      have h2 := b.2
      rw [← h1] at h2
      exact (lt_irrefl _ h2).elim
    · have h1 : a.1 = i := congrArg Subtype.val h
      have h2 := a.2
      rw [h1] at h2
      exact (lt_irrefl _ h2).elim
    · dsimp only [f] at h
      exact congrArg Sum.inr
        (Subtype.ext (congrArg (Subtype.val : {j : ι // x j < x k} → ι) h))
  have hsum_sum : Summable (fun u : Unit ⊕ {j : ι // x j < x i} ↦ w (f u).1) :=
    hsub_k.comp_injective hf_inj
  have hle : (∑' u : Unit ⊕ {j : ι // x j < x i}, w (f u).1) ≤
      ∑' j : {j : ι // x j < x k}, w j.1 :=
    hsum_sum.tsum_le_tsum_of_inj f hf_inj (fun _ _ ↦ (hw_pos _).le)
      (fun _ ↦ le_rfl) hsub_k
  rw [Summable.tsum_sum (hsum_sum.comp_injective Sum.inl_injective)
    (hsum_sum.comp_injective Sum.inr_injective)] at hle
  simpa only [f, leftMass, tsum_fintype, Fintype.univ_punit, Finset.sum_singleton, add_comm]
    using hle

private lemma leftMass_nonneg {ι : Type*} {x w : ι → ℝ} (hw_pos : ∀ j, 0 < w j) (i : ι) :
    0 ≤ leftMass x w i :=
  tsum_nonneg fun _ ↦ (hw_pos _).le

private lemma leftMass_add_le_total {ι : Type*} {x w : ι → ℝ} {L : ℝ}
    (hw_pos : ∀ j, 0 < w j) (hw_sum : HasSum w (2 * L)) (i : ι) :
    leftMass x w i + w i ≤ 2 * L := by
  let f : Unit ⊕ {j : ι // x j < x i} → ι
    | .inl () => i
    | .inr j => j.1
  have hf_inj : Function.Injective f := by
    rintro (⟨⟩ | a) (⟨⟩ | b) h
    · rfl
    · have h1 : i = b.1 := h
      have h2 := b.2
      rw [← h1] at h2
      exact (lt_irrefl _ h2).elim
    · have h1 : a.1 = i := h
      have h2 := a.2
      rw [h1] at h2
      exact (lt_irrefl _ h2).elim
    · dsimp only [f] at h
      exact congrArg Sum.inr (Subtype.ext h)
  have hsum_sum : Summable (fun u : Unit ⊕ {j : ι // x j < x i} ↦ w (f u)) :=
    hw_sum.summable.comp_injective hf_inj
  have hle : (∑' u : Unit ⊕ {j : ι // x j < x i}, w (f u)) ≤ ∑' j : ι, w j :=
    hsum_sum.tsum_le_tsum_of_inj f hf_inj (fun _ _ ↦ (hw_pos _).le)
      (fun _ ↦ le_rfl) hw_sum.summable
  rw [Summable.tsum_sum (hsum_sum.comp_injective Sum.inl_injective)
    (hsum_sum.comp_injective Sum.inr_injective), hw_sum.tsum_eq] at hle
  simpa only [f, leftMass, tsum_fintype, Fintype.univ_punit, Finset.sum_singleton, add_comm]
    using hle

/-- **Theorem 2.2 (`\label{thmskeleton2}`)**: Given any bounded countable collection of
distinct points $\{x_j\}$ contained in a closed interval $[c, d]$ and positive weights
$c_j > 0$ summing to $2L$, there exists a bounded open set $\Omega_0 \subseteq [c - L, d + L]$
such that the skeleton is $\Omega_1 = \bigcup_i \{x_i\}$ and the evolving measures
$\mathrm{d}\mu_t = \rho(\cdot, t)\,\mathrm{d}x$ converge weakly as $t \to 1^-$ to
$\mu_1 = \sum_j c_j \delta_{x_j}$. -/
theorem thm_skeleton_open_inverse {ι : Type*} [Countable ι] (x : ι → ℝ)
    (hx_inj : Function.Injective x) {c d L : ℝ} (hx_mem : ∀ j, x j ∈ Icc c d)
    (w : ι → ℝ) (hw_pos : ∀ j, 0 < w j) (hw_sum : HasSum w (2 * L)) :
    let Ω₀ := reconstructedOpenSet x w L
    IsOpen Ω₀ ∧ Bornology.IsBounded Ω₀ ∧ Ω₀ ⊆ Icc (c - L) (d + L) ∧
      ∃ (hmeas : MeasurableSet Ω₀) (hfin : volume Ω₀ ≠ ⊤),
        skeleton Ω₀ = range x ∧
        Tendsto (evolvingFiniteMeasure Ω₀ hmeas hfin) (nhdsWithin 1 (Iio 1))
          (nhds ⟨Measure.sum fun j ↦ ENNReal.ofReal (w j) • Measure.dirac (x j), ⟨by
            rw [Measure.sum_apply _ MeasurableSet.univ]
            have hterm : ∀ j, (ENNReal.ofReal (w j) • Measure.dirac (x j)) univ =
                ENNReal.ofReal (w j) := fun j ↦ by simp
            simp_rw [hterm]
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (hw_pos j).le) hw_sum.summable,
              hw_sum.tsum_eq]
            exact ENNReal.ofReal_lt_top⟩⟩) := by
  intro Ω₀
  let a : ι → ℝ := leftEndpoint x w L
  let b : ι → ℝ := rightEndpoint x w L
  have hab : ∀ i, a i < b i := fun i ↦ by
    simp only [a, b, rightEndpoint]
    linarith [hw_pos i]
  have horder : ∀ {i k : ι}, x i < x k → b i < a k := by
    intro i k hik
    have hlm := leftMass_lt_sub_of_lt hw_pos hw_sum.summable hik
    simp only [a, b, leftEndpoint, rightEndpoint]
    linarith
  have hdisj : Pairwise fun i k ↦ Disjoint (Ioo (a i) (b i)) (Ioo (a k) (b k)) := by
    intro i k hik
    rw [Set.disjoint_left]
    intro z hzi hzk
    rcases lt_trichotomy (x i) (x k) with hlt | heq | hgt
    · exact not_lt.mpr (horder hlt).le (hzk.1.trans hzi.2)
    · exact hik (hx_inj heq)
    · exact not_lt.mpr (horder hgt).le (hzi.1.trans hzk.2)
  have hsub_Icc : Ω₀ ⊆ Icc (c - L) (d + L) := by
    rintro z ⟨_, ⟨i, rfl⟩, hzi⟩
    have hlm0 : 0 ≤ leftMass x w i := leftMass_nonneg hw_pos i
    have hlm1 : leftMass x w i + w i ≤ 2 * L := leftMass_add_le_total hw_pos hw_sum i
    have hai : c - L ≤ a i := by
      simp only [a, leftEndpoint]
      linarith [(hx_mem i).1]
    have hbi : b i ≤ d + L := by
      simp only [b, rightEndpoint, leftEndpoint]
      linarith [(hx_mem i).2]
    exact ⟨hai.trans hzi.1.le, hzi.2.le.trans hbi⟩
  have hΩ₀_open : IsOpen Ω₀ := isOpen_iUnion fun _ ↦ isOpen_Ioo
  have hΩ₀_bdd : Bornology.IsBounded Ω₀ :=
    (Metric.isBounded_Icc (c - L) (d + L)).subset hsub_Icc
  have hΩ₀_eq : Ω₀ = ⋃ i, Ioo (a i) (b i) := rfl
  have hlimit_eq : ∀ i, limitPoint Ω₀ (a i) = x i := by
    intro i
    have hIio_eq : Ω₀ ∩ Iio (a i) = ⋃ j : {j : ι // x j < x i}, Ioo (a j.1) (b j.1) := by
      ext z
      simp only [Ω₀, reconstructedOpenSet, mem_inter_iff, mem_iUnion, mem_Ioo, mem_Iio,
        Subtype.exists]
      constructor
      · rintro ⟨⟨j, hza, hzb⟩, hzai⟩
        rcases lt_trichotomy (x j) (x i) with hlt | heq | hgt
        · exact ⟨j, hlt, hza, hzb⟩
        · obtain rfl := hx_inj heq
          exact (lt_irrefl _ (hza.trans hzai)).elim
        · exact (lt_irrefl (a i) ((hab i).trans ((horder hgt).trans (hza.trans hzai)))).elim
      · rintro ⟨j, hlt, hza, hzb⟩
        exact ⟨⟨j, hza, hzb⟩, hzb.trans (horder hlt)⟩
    have hdisj_left : Pairwise fun j₁ j₂ : {j : ι // x j < x i} ↦
        Disjoint (Ioo (a j₁.1) (b j₁.1)) (Ioo (a j₂.1) (b j₂.1)) :=
      fun j₁ j₂ hne ↦ hdisj (Subtype.coe_ne_coe.mpr hne)
    have hvol_left : volume.real (Ω₀ ∩ Iio (a i)) = leftMass x w i := by
      rw [hIio_eq, measureReal_def, measure_iUnion hdisj_left (fun _ ↦ measurableSet_Ioo)]
      have hterm : ∀ j : {j : ι // x j < x i},
          volume (Ioo (a j.1) (b j.1)) = ENNReal.ofReal (w j.1) := by
        intro j
        have hlen : b j.1 - a j.1 = w j.1 := by simp only [a, b, rightEndpoint]; ring
        rw [Real.volume_Ioo, hlen]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun j : {j : ι // x j < x i} ↦ w j.1)
        (fun j ↦ (hw_pos j.1).le) (hw_sum.summable.subtype _), ← leftMass,
        ENNReal.toReal_ofReal (leftMass_nonneg hw_pos i)]
    have hvol_total : volume.real Ω₀ = 2 * L := by
      rw [hΩ₀_eq, measureReal_def, measure_iUnion hdisj (fun _ ↦ measurableSet_Ioo)]
      have hterm : ∀ j, volume (Ioo (a j) (b j)) = ENNReal.ofReal (w j) := by
        intro j
        have hlen : b j - a j = w j := by simp only [a, b, rightEndpoint]; ring
        rw [Real.volume_Ioo, hlen]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (hw_pos j).le) hw_sum.summable,
        hw_sum.tsum_eq, ENNReal.toReal_ofReal (hw_sum.nonneg fun j ↦ (hw_pos j).le)]
    have hvol_right : volume.real (Ω₀ ∩ Ioi (a i)) = 2 * L - leftMass x w i := by
      have hfin : volume Ω₀ ≠ ⊤ := hΩ₀_bdd.measure_lt_top.ne
      have hunion : (Ω₀ ∩ Iio (a i)) ∪ (Ω₀ ∩ Ioi (a i)) = Ω₀ \ {a i} := by
        ext z
        simp only [mem_union, mem_inter_iff, mem_Iio, mem_Ioi, Set.mem_sdiff]
        constructor
        · rintro (⟨hz, hlt⟩ | ⟨hz, hgt⟩)
          · exact ⟨hz, hlt.ne⟩
          · exact ⟨hz, hgt.ne'⟩
        · rintro ⟨hz, hne⟩
          rcases lt_trichotomy z (a i) with hlt | rfl | hgt
          · exact Or.inl ⟨hz, hlt⟩
          · exact (hne rfl).elim
          · exact Or.inr ⟨hz, hgt⟩
      have hd : Disjoint (Ω₀ ∩ Iio (a i)) (Ω₀ ∩ Ioi (a i)) := by
        rw [Set.disjoint_left]; intro z h1 h2; exact not_lt.mpr h1.2.le h2.2
      have h1_fin : volume (Ω₀ ∩ Iio (a i)) ≠ ⊤ :=
        ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
      have h2_fin : volume (Ω₀ ∩ Ioi (a i)) ≠ ⊤ :=
        ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
      have hsum : volume.real ((Ω₀ ∩ Iio (a i)) ∪ (Ω₀ ∩ Ioi (a i))) =
          volume.real (Ω₀ ∩ Iio (a i)) + volume.real (Ω₀ ∩ Ioi (a i)) :=
        measureReal_union (h₁ := h1_fin) (h₂ := h2_fin) hd
          (hΩ₀_open.measurableSet.inter measurableSet_Ioi)
      rw [hunion, measureReal_def, measure_sdiff_null (measure_singleton _),
        ← measureReal_def, hvol_total, hvol_left] at hsum
      linarith
    have hv : initialVelocity Ω₀ (a i) = L - leftMass x w i := by
      rw [initialVelocity_def, hvol_right, hvol_left]
      ring
    rw [limitPoint_def, hv]
    simp only [a, leftEndpoint]
    ring
  obtain ⟨hskel, htend⟩ := thm_skeleton_open a b hab hdisj hΩ₀_eq hΩ₀_bdd
  refine ⟨hΩ₀_open, hΩ₀_bdd, hsub_Icc, hΩ₀_open.measurableSet, hΩ₀_bdd.measure_lt_top.ne, ?_, ?_⟩
  · rw [hskel]
    simp_rw [hlimit_eq]
    ext z
    simp [eq_comm]
  · have hlim_meas : openSetLimitMeasure a b hdisj hΩ₀_eq hΩ₀_bdd =
        ⟨Measure.sum fun j ↦ ENNReal.ofReal (w j) • Measure.dirac (x j), ⟨by
          rw [Measure.sum_apply _ MeasurableSet.univ]
          have hterm : ∀ j, (ENNReal.ofReal (w j) • Measure.dirac (x j)) univ =
              ENNReal.ofReal (w j) := fun j ↦ by simp
          simp_rw [hterm]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (hw_pos j).le) hw_sum.summable,
            hw_sum.tsum_eq]
          exact ENNReal.ofReal_lt_top⟩⟩ := by
      apply FiniteMeasure.toMeasure_injective
      simp only [openSetLimitMeasure, FiniteMeasure.toMeasure_mk]
      refine congrArg Measure.sum (funext fun i ↦ ?_)
      have hlen : b i - a i = w i := by simp only [a, b, rightEndpoint]; ring
      rw [hlen, hlimit_eq]
    rwa [hlim_meas] at htend

/-- **Remark 2.3 (Non-uniqueness of the initial set)**: If
$\Omega_0 = \bigcup_i (\alpha_i, \beta_i)$ is a bounded open set as in `thm_skeleton_open` and
$\tilde{\Omega}_0$ is any measurable set satisfying
$\Omega_0 \subseteq \tilde{\Omega}_0 \subseteq \bigcup_i [\alpha_i, \beta_i]$, then
$\tilde{\Omega}_0$ has the same initial velocity, flow, and weak limit measure as $\Omega_0$. -/
theorem remark_nonuniqueness_open {ι : Type*} [Countable ι] (α β : ι → ℝ)
    (hαβ : ∀ i, α i < β i) (hdisj : Pairwise fun i j ↦ Disjoint (Ioo (α i) (β i)) (Ioo (α j) (β j)))
    {Ω₀ Ω₀' : Set ℝ} (hΩ₀_eq : Ω₀ = ⋃ i, Ioo (α i) (β i)) (hΩ₀_bdd : Bornology.IsBounded Ω₀)
    (hΩ₀'_meas : MeasurableSet Ω₀') (hsub_lo : Ω₀ ⊆ Ω₀')
    (hsub_hi : Ω₀' ⊆ ⋃ i, Icc (α i) (β i)) :
    ∃ hfin' : volume Ω₀' ≠ ⊤,
      initialVelocity Ω₀' = initialVelocity Ω₀ ∧
      flowMap Ω₀' = flowMap Ω₀ ∧
      Tendsto (evolvingFiniteMeasure Ω₀' hΩ₀'_meas hfin') (nhdsWithin 1 (Iio 1))
        (nhds (openSetLimitMeasure α β hdisj hΩ₀_eq hΩ₀_bdd)) := by
  have hmeas : MeasurableSet Ω₀ := hΩ₀_eq ▸ MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo
  have hfin : volume Ω₀ ≠ ⊤ := hΩ₀_bdd.measure_lt_top.ne
  have hnull_diff : volume (Ω₀' \ Ω₀) = 0 := by
    have hdiff_sub : Ω₀' \ Ω₀ ⊆ ⋃ i, ({α i, β i} : Set ℝ) := by
      rintro x ⟨hx', hx⟩
      obtain ⟨_, ⟨i, rfl⟩, hxi⟩ := hsub_hi hx'
      refine mem_iUnion.mpr ⟨i, ?_⟩
      rcases eq_or_lt_of_le hxi.1 with rfl | hgt
      · exact mem_insert _ _
      · rcases eq_or_lt_of_le hxi.2 with rfl | hlt
        · exact mem_insert_of_mem _ (mem_singleton _)
        · exact (hx (hΩ₀_eq ▸ mem_iUnion.mpr ⟨i, hgt, hlt⟩)).elim
    refine measure_mono_null hdiff_sub (measure_iUnion_null fun i ↦ ?_)
    exact measure_union_null (measure_singleton _) (measure_singleton _)
  have hae : Ω₀' =ᵐ[volume] Ω₀ := by
    rw [ae_eq_set]
    exact ⟨hnull_diff, measure_mono_null (Set.sdiff_eq_empty.mpr hsub_lo).subset measure_empty⟩
  have hfin' : volume Ω₀' ≠ ⊤ := by
    rw [measure_congr hae]; exact hfin
  have hvel : initialVelocity Ω₀' = initialVelocity Ω₀ := by
    ext x
    simp only [initialVelocity_def, measureReal_def]
    rw [measure_congr (hae.inter (by rfl : Ioi x =ᵐ[volume] Ioi x)),
      measure_congr (hae.inter (by rfl : Iio x =ᵐ[volume] Iio x))]
  have hflow : flowMap Ω₀' = flowMap Ω₀ := by
    ext t α₀; simp only [flowMap_def, hvel]
  have hlimf : limitFlowMap Ω₀' = limitFlowMap Ω₀ := by
    ext z; simp only [limitFlowMap_def, hvel]
  refine ⟨hfin', hvel, hflow, ?_⟩
  have hlim_eq : limitFiniteMeasure Ω₀' hΩ₀'_meas hfin' =
      openSetLimitMeasure α β hdisj hΩ₀_eq hΩ₀_bdd := by
    apply FiniteMeasure.toMeasure_injective
    have h1 := (thm_skeleton_open α β hαβ hdisj hΩ₀_eq hΩ₀_bdd).2
    have h2 := tendsto_evolvingFiniteMeasure hmeas hfin
    have hmeas_eq : limitFiniteMeasure Ω₀ hmeas hfin =
        openSetLimitMeasure α β hdisj hΩ₀_eq hΩ₀_bdd :=
      tendsto_nhds_unique h2 h1
    rw [← hmeas_eq]
    simp only [limitFiniteMeasure_toMeasure, hlimf]
    rw [Measure.restrict_congr_set hae]
  rw [← hlim_eq]
  exact tendsto_evolvingFiniteMeasure hΩ₀'_meas hfin'

/-- Intended-domain instantiation of `thm_skeleton_open_inverse` on the two-point target
$\{1, 2\}$ with unit weights $w_0 = w_1 = 1$ ($L = 1$), confirming joint hypothesis satisfaction
and recovering $\Omega_0 = (0, 1) \cup (2, 3)$ with skeleton $\{1, 2\}$. -/
theorem nonvacuity_two_point_open :
    let x : Fin 2 → ℝ := ![1, 2]
    let w : Fin 2 → ℝ := ![1, 1]
    reconstructedOpenSet x w 1 = Ioo 0 1 ∪ Ioo 2 3 ∧
      skeleton (reconstructedOpenSet x w 1) = {1, 2} := by
  intro x w
  have hx_inj : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  have hx_mem : ∀ j, x j ∈ Icc (1 : ℝ) 2 := by
    intro j; fin_cases j <;> simp [x]
  have hw_pos : ∀ j, 0 < w j := by
    intro j; fin_cases j <;> simp [w]
  have hw_sum : HasSum w (2 * (1 : ℝ)) := by
    convert hasSum_fintype w
    rw [Fin.sum_univ_two]
    norm_num [w]
  obtain ⟨_, _, _, _, _, hskel, _⟩ :=
    thm_skeleton_open_inverse x hx_inj hx_mem w hw_pos hw_sum
  have hlm0 : leftMass x w 0 = 0 := by
    have hempty : IsEmpty {j : Fin 2 // x j < x 0} := ⟨by
      rintro ⟨j, hj⟩
      fin_cases j <;> norm_num [x] at hj⟩
    simp [leftMass]
  have hlm1 : leftMass x w 1 = 1 := by
    rw [leftMass, tsum_eq_single ⟨0, by norm_num [x]⟩]
    · simp [w]
    · rintro ⟨j, hj⟩ hne
      fin_cases j
      · exact (hne rfl).elim
      · norm_num [x] at hj
  have hrecon : reconstructedOpenSet x w 1 = Ioo 0 1 ∪ Ioo 2 3 := by
    ext z
    simp only [reconstructedOpenSet, mem_iUnion, Fin.exists_fin_two, leftEndpoint, rightEndpoint,
      hlm0, hlm1, mem_union]
    norm_num [x, w]
  refine ⟨hrecon, ?_⟩
  rw [hskel]
  ext z
  simp only [mem_range, Fin.exists_fin_two, mem_insert_iff, mem_singleton_iff]
  simp [x, eq_comm]

end Papers.arxiv_2112_14095
