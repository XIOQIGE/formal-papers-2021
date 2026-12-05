module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demi Allen, Baowei Wang, "A note on
   weighted simultaneous Diophantine approximation on manifolds", arXiv:2103.06822
   (arXiv:2103.06822v1), https://arxiv.org/abs/2103.06822, DOI:
   https://doi.org/10.5802/jtnb.1263. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff

import PaperLib.MeasureTheory.Geometric.MassTransference
import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Mass Transference Principle for Euclidean Balls

Formalization under standard Lean axioms of the Beresnevich--Velani Mass Transference Principle
for open Euclidean balls in $\mathbb{R}^n$, together with the proportionality between the
$n$-dimensional Hausdorff measure $\mathcal{H}^n$ and Lebesgue measure on $\mathbb{R}^n$.

For a dimension parameter $s > 0$ and an open ball $B = B(x, r) \subset \mathbb{R}^n$, the scaled
ball is $B^s := B(x, r^{s/n})$ (`Papers.«arxiv-2103.06822».scaledEuclideanBall`), satisfying
$B^n = B$ for $n \ge 1$ and $r \ge 0$. Whenever a sequence of balls $B_j = B(x_j, r_j)$ in
$\mathbb{R}^n$ ($n \ge 1$) has radii $r_j > 0$ tending to $0$ and $\limsup_{j \to \infty} B_j^s$
has full $\mathcal{H}^n$-measure in every open ball inside an ambient ball
$\Omega \subset \mathbb{R}^n$, the original $\limsup$ set $\limsup_{j \to \infty} B_j^n$ has full
$\mathcal{H}^s$-measure in every open ball inside $\Omega$.

## Main declarations

- `Papers.«arxiv-2103.06822».scaledEuclideanBall`,
  `Papers.«arxiv-2103.06822».scaledEuclideanBall_def`,
  `Papers.«arxiv-2103.06822».mem_scaledEuclideanBall_iff`,
  `Papers.«arxiv-2103.06822».scaledEuclideanBall_dim`
- `Papers.«arxiv-2103.06822».exists_pos_hausdorffMeasure_euclideanSpace_eq_smul_volume`
- `Papers.«arxiv-2103.06822».hausdorffMeasure_ball_inter_limsup_scaledEuclideanBall_eq`

## Source correspondence

- Demi Allen and Baowei Wang, *A note on weighted simultaneous Diophantine approximation on
  manifolds* (`arXiv:2103.06822v1`, `main.tex`, Section 2,
  lines 252--269, `\label{mtp theorem}` and the following remark).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_06822

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

/-! ### Scaled Euclidean Balls -/

/-- For a real exponent $s$, center $x \in \mathbb{R}^n$, and radius parameter $r \in \mathbb{R}$,
`scaledEuclideanBall s x r` is the open Euclidean ball $B^s := B(x, r^{s/n})$ in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def scaledEuclideanBall {n : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.ball x (r ^ (s / (n : ℝ)))

/-- Definitional unfolding of `scaledEuclideanBall`. -/
theorem scaledEuclideanBall_def {n : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    scaledEuclideanBall s x r = Metric.ball x (r ^ (s / (n : ℝ))) :=
  rfl

/-- Membership in `scaledEuclideanBall s x r` is equivalent to `dist y x < r ^ (s / n)`. -/
@[simp, grind =]
theorem mem_scaledEuclideanBall_iff {n : ℕ} {s : ℝ} {x y : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    y ∈ scaledEuclideanBall s x r ↔ dist y x < r ^ (s / (n : ℝ)) :=
  Metric.mem_ball

/-- When $s = n$ with $n \ge 1$ and $r \ge 0$, the scaled ball $B^n$ coincides with $B(x, r)$. -/
@[simp]
theorem scaledEuclideanBall_dim {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 ≤ r) :
    scaledEuclideanBall (n : ℝ) x r = Metric.ball x r := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [scaledEuclideanBall_def, div_self hn_ne]
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  · rw [Real.rpow_def_of_pos hr_pos, mul_one, Real.exp_log hr_pos]

/-! ### Proportionality of $\mathcal{H}^n$ and Lebesgue Measure on $\mathbb{R}^n$ -/

/-- On `EuclideanSpace ℝ (Fin n)`, the $n$-dimensional Hausdorff measure $\mathcal{H}^n$ is a
strictly positive scalar multiple of Lebesgue `volume`. -/
theorem exists_pos_hausdorffMeasure_euclideanSpace_eq_smul_volume (n : ℕ) :
    ∃ c : ℝ≥0, 0 < c ∧ (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))) = c • volume := by
  have hHaar : (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))).IsAddHaarMeasure := by
    simpa [finrank_euclideanSpace_fin] using
      (inferInstance :
        (μH[(finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)] :
          Measure (EuclideanSpace ℝ (Fin n))).IsAddHaarMeasure)
  refine ⟨Measure.addHaarScalarFactor (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))) volume,
    Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _,
    Measure.isAddLeftInvariant_eq_smul _ _⟩

/-! ### Auxiliary Lemmas for the Mass Transference Principle on $\mathbb{R}^n$ -/

private lemma hausdorffMeasure_euclideanSpace_eq_zero_of_lt {n : ℕ} {s : ℝ}
    (hns : (n : ℝ) < s) :
    (μH[s] : Measure (EuclideanSpace ℝ (Fin n))) = 0 := by
  obtain ⟨c, -, hHn⟩ := exists_pos_hausdorffMeasure_euclideanSpace_eq_smul_volume n
  have hball : ∀ k : ℕ,
      μH[s] (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)) = 0 := fun k ↦ by
    have hfin : μH[(n : ℝ)] (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)) < ⊤ := by
      rw [hHn, smul_apply, ENNReal.smul_def, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)).measure_lt_top
    rcases Measure.hausdorffMeasure_zero_or_top hns
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)) with h0 | htop
    · exact h0
    · exact absurd htop hfin.ne
  have huniv : (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ⊆
      ⋃ k : ℕ, Metric.closedBall 0 (k : ℝ) := fun y _ ↦ by
    obtain ⟨k, hk⟩ := exists_nat_ge (dist y 0)
    exact mem_iUnion.mpr ⟨k, Metric.mem_closedBall.mpr hk⟩
  refine Measure.measure_univ_eq_zero.mp (le_antisymm ?_ zero_le)
  exact (measure_mono huniv).trans_eq (measure_iUnion_null hball)

private lemma hausdorffMeasure_ball_eq_top_of_lt {n : ℕ} {s : ℝ} (hsn : s < (n : ℝ))
    (z : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    μH[s] (Metric.ball z r) = ⊤ := by
  obtain ⟨c, hc_pos, hHn⟩ := exists_pos_hausdorffMeasure_euclideanSpace_eq_smul_volume n
  have hvol_pos : 0 < volume (Metric.ball z r) :=
    Metric.isOpen_ball.measure_pos volume ⟨z, Metric.mem_ball_self hr⟩
  have hHn_pos : 0 < μH[(n : ℝ)] (Metric.ball z r) := by
    rw [hHn, smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.coe_pos.mpr hc_pos).ne' hvol_pos.ne'
  rcases Measure.hausdorffMeasure_zero_or_top hsn (Metric.ball z r) with h0 | htop
  · exact absurd h0 hHn_pos.ne'
  · exact htop

private lemma exists_gaugeAhlforsRegularUpTo_volume_restrict_ball {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) {R₁ : ℝ} (hR₁ : 0 < R₁) :
    ∃ c₁ c₂ : ℝ, IsGaugeAhlforsRegularUpTo
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.ball z R₁))
      (fun t : ℝ ↦ t ^ (n : ℝ)) c₁ c₂ R₁ (Metric.ball z R₁) := by
  let E := EuclideanSpace ℝ (Fin n)
  let U : Set E := Metric.ball 0 1
  have hU_pos : 0 < volume U :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hU_lt_top : volume U < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : E) 1).measure_lt_top
  let ω : ℝ := (volume U).toReal
  have hω_pos : 0 < ω := ENNReal.toReal_pos hU_pos.ne' hU_lt_top.ne
  have hω_eq : ENNReal.ofReal ω = volume U := ENNReal.ofReal_toReal hU_lt_top.ne
  let c₁ : ℝ := ω / (2 : ℝ) ^ n
  have hc₁_pos : 0 < c₁ := div_pos hω_pos (by positivity)
  refine ⟨c₁, ω, hc₁_pos, hω_pos, hR₁, ?_, fun w hw t ht htR₁ ↦ ⟨?_, ?_⟩⟩
  · rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet.compl,
      compl_inter_self, measure_empty]
  · rw [Measure.restrict_apply measurableSet_closedBall]
    let α : ℝ := t / (2 * R₁)
    have hα_pos : 0 < α := div_pos ht (by positivity)
    have h1α_pos : 0 < 1 - α := by
      have hle : α ≤ 1 / 2 := by
        dsimp only [α]
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]
        linarith
      linarith
    let w' : E := (1 - α) • w + α • z
    have hsub : Metric.ball w' (t / 2) ⊆ Metric.closedBall w t ∩ Metric.ball z R₁ := by
      intro u hu
      rw [Metric.mem_ball] at hu hw
      have hw'w : w' - w = α • (z - w) := by
        simp only [w', sub_smul, one_smul, smul_sub]
        abel
      have hw'z : w' - z = (1 - α) • (w - z) := by
        simp only [w', sub_smul, one_smul, smul_sub]
        abel
      have hdist_w'w : dist w' w < t / 2 := by
        rw [dist_eq_norm, hw'w, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos,
          ← dist_eq_norm, dist_comm z w]
        calc α * dist w z < α * R₁ := mul_lt_mul_of_pos_left hw hα_pos
          _ = t / 2 := by dsimp only [α]; field_simp [hR₁.ne']
      have hdist_w'z : dist w' z < R₁ - t / 2 := by
        rw [dist_eq_norm, hw'z, norm_smul, Real.norm_eq_abs, abs_of_pos h1α_pos, ← dist_eq_norm]
        calc (1 - α) * dist w z < (1 - α) * R₁ := mul_lt_mul_of_pos_left hw h1α_pos
          _ = R₁ - t / 2 := by dsimp only [α]; field_simp [hR₁.ne']
      refine ⟨Metric.mem_closedBall.mpr ?_, Metric.mem_ball.mpr ?_⟩
      · have htri := dist_triangle u w' w
        linarith
      · have htri := dist_triangle u w' z
        linarith
    have hvol_w' : volume (Metric.ball w' (t / 2)) =
        ENNReal.ofReal (c₁ * t ^ (n : ℝ)) := by
      rw [volume.addHaar_ball_of_pos w' (half_pos ht), finrank_euclideanSpace_fin,
        ← hω_eq, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.rpow_natCast, div_pow]
      dsimp only [c₁]
      ring
    exact hvol_w' ▸ measure_mono hsub
  · dsimp only
    rw [Measure.restrict_apply measurableSet_closedBall]
    refine (measure_mono inter_subset_left).trans ?_
    rw [volume.addHaar_closedBall w ht.le, finrank_euclideanSpace_fin,
      ← hω_eq, ← ENNReal.ofReal_mul (pow_nonneg ht.le n), Real.rpow_natCast, mul_comm]

private lemma exists_subseq_ball_mem_of_volume_diff_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs : 0 < s) {x : ℕ → EuclideanSpace ℝ (Fin n)} {r : ℕ → ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    {z : EuclideanSpace ℝ (Fin n)} {R₁ : ℝ} (hR₁_pos : 0 < R₁)
    (hK_diff : volume (Metric.ball z R₁ \
      Filter.limsup (fun j ↦ scaledEuclideanBall s (x j) (r j)) Filter.atTop) = 0) :
    ∃ (x' : ℕ → EuclideanSpace ℝ (Fin n)) (r' : ℕ → ℝ),
      (∀ k, x' k ∈ Metric.ball z R₁) ∧
      (∀ k, 0 < r' k) ∧
      Filter.Tendsto r' Filter.atTop (𝓝 0) ∧
      volume (Metric.ball z R₁ \
        Filter.limsup (fun k ↦ scaledEuclideanBall s (x' k) (r' k)) Filter.atTop) = 0 ∧
      Filter.limsup (fun k ↦ Metric.ball (x' k) (r' k)) Filter.atTop ⊆
        Filter.limsup (fun j ↦ scaledEuclideanBall (n : ℝ) (x j) (r j)) Filter.atTop := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball z R₁
  let Ef : Set (EuclideanSpace ℝ (Fin n)) :=
    Filter.limsup (fun j ↦ scaledEuclideanBall s (x j) (r j)) Filter.atTop
  have hrs_tend : Filter.Tendsto (fun j ↦ r j ^ (s / (n : ℝ))) Filter.atTop (𝓝 0) := by
    have hexp_pos : 0 < s / (n : ℝ) := div_pos hs hn_pos
    have h0 : Filter.Tendsto (fun t : ℝ ↦ t ^ (s / (n : ℝ))) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hexp_pos.ne'] using
        (Real.continuous_rpow_const hexp_pos.le).tendsto 0
    exact h0.comp hr_tend
  let p : ℕ → Prop := fun j ↦ x j ∈ K
  have hev_in_K : ∀ y ∈ K, ∃ J₀ : ℕ, ∀ j ≥ J₀,
      y ∈ scaledEuclideanBall s (x j) (r j) → p j := by
    intro y hyK
    have hδ : 0 < R₁ - dist y z := sub_pos.mpr (Metric.mem_ball.mp hyK)
    obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp (hrs_tend.eventually (gt_mem_nhds hδ))
    refine ⟨J₀, fun j hj hyj ↦ Metric.mem_ball.mpr ?_⟩
    have hlt : dist y (x j) < R₁ - dist y z :=
      (mem_scaledEuclideanBall_iff.mp hyj).trans (hJ₀ j hj)
    have htri := dist_triangle (x j) y z
    rw [dist_comm (x j) y] at htri
    linarith
  have hKEf_ne : (K ∩ Ef).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub_sdiff : K ⊆ K \ Ef := fun y hy ↦ ⟨hy, fun hyEf ↦ hemp.subset ⟨hy, hyEf⟩⟩
    have hK_pos : 0 < volume K :=
      Metric.isOpen_ball.measure_pos volume ⟨z, Metric.mem_ball_self hR₁_pos⟩
    exact hK_pos.ne' (measure_mono_null hsub_sdiff hK_diff)
  have hinf : (Set.ofPred p).Infinite := by
    intro hfin
    obtain ⟨y₀, hy₀K, hy₀Ef⟩ := hKEf_ne
    obtain ⟨J₀, hJ₀⟩ := hev_in_K y₀ hy₀K
    obtain ⟨M, hM⟩ := hfin.bddAbove
    dsimp only [Ef] at hy₀Ef
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hy₀Ef
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion] at hy₀Ef
    obtain ⟨j, hj_ge, hy₀j⟩ := hy₀Ef (max J₀ (M + 1))
    have hpj : j ∈ Set.ofPred p := hJ₀ j ((le_max_left _ _).trans hj_ge) hy₀j
    have hj_le : j ≤ M := hM hpj
    have hj_gt : M + 1 ≤ j := (le_max_right _ _).trans hj_ge
    omega
  let idx : ℕ → ℕ := Nat.nth p
  have hstrict : StrictMono idx := Nat.nth_strictMono hinf
  let x' : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ x (idx k)
  let r' : ℕ → ℝ := fun k ↦ r (idx k)
  let Ef' : Set (EuclideanSpace ℝ (Fin n)) :=
    Filter.limsup (fun k ↦ scaledEuclideanBall s (x' k) (r' k)) Filter.atTop
  have hKEf_sub : K ∩ Ef ⊆ Ef' := by
    intro y ⟨hyK, hyEf⟩
    obtain ⟨J₀, hJ₀⟩ := hev_in_K y hyK
    dsimp only [Ef, Ef'] at hyEf ⊢
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hyEf ⊢
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion] at hyEf ⊢
    intro k₀
    obtain ⟨j, hj_ge, hyj⟩ := hyEf (max J₀ (idx k₀))
    have hpj : j ∈ Set.ofPred p := hJ₀ j ((le_max_left _ _).trans hj_ge) hyj
    rw [← Nat.range_nth_of_infinite hinf] at hpj
    obtain ⟨k, rfl⟩ := hpj
    exact ⟨k, (Nat.nth_le_nth hinf).mp ((le_max_right _ _).trans hj_ge), hyj⟩
  have hK_diff' : volume (K \ Ef') = 0 := by
    have hsub_diff : K \ Ef' ⊆ K \ Ef := fun y ⟨hyK, hyEf'⟩ ↦
      ⟨hyK, fun hyEf ↦ hyEf' (hKEf_sub ⟨hyK, hyEf⟩)⟩
    exact measure_mono_null hsub_diff hK_diff
  have hlimsup_sub :
      Filter.limsup (fun k ↦ Metric.ball (x' k) (r' k)) Filter.atTop ⊆
        Filter.limsup (fun j ↦ scaledEuclideanBall (n : ℝ) (x j) (r j)) Filter.atTop := by
    intro y hy
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hy ⊢
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion] at hy ⊢
    intro N
    obtain ⟨k, hk_ge, hyk⟩ := hy N
    refine ⟨idx k, hk_ge.trans (hstrict.id_le k), ?_⟩
    rwa [scaledEuclideanBall_dim hn (x (idx k)) (hr_pos (idx k)).le]
  exact ⟨x', r', fun k ↦ Nat.nth_mem_of_infinite hinf k, fun k ↦ hr_pos (idx k),
    hr_tend.comp hstrict.tendsto_atTop, hK_diff', hlimsup_sub⟩

/-! ### Beresnevich--Velani Mass Transference Principle for Balls -/

/-- **Beresnevich--Velani Mass Transference Principle for Euclidean balls**.
Let $\{B_j\}_{j \in \mathbb{N}}$ be a sequence of open balls $B_j = B(x_j, r_j)$ in
$\mathbb{R}^n$ ($n \ge 1$) with $r_j > 0$ and $r_j \to 0$ as $j \to \infty$. Let $s > 0$ and let
$\Omega = B(x_\Omega, r_\Omega)$ ($r_\Omega > 0$) be an open ball in $\mathbb{R}^n$. If
$\mathcal{H}^n(B \cap \limsup_{j \to \infty} B_j^s) = \mathcal{H}^n(B)$ for every open ball
$B \subseteq \Omega$, then
$\mathcal{H}^s(B \cap \limsup_{j \to \infty} B_j^n) = \mathcal{H}^s(B)$ for every open ball
$B \subseteq \Omega$. -/
theorem hausdorffMeasure_ball_inter_limsup_scaledEuclideanBall_eq {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs : 0 < s) {x : ℕ → EuclideanSpace ℝ (Fin n)} {r : ℕ → ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    {xΩ : EuclideanSpace ℝ (Fin n)} {rΩ : ℝ} (hrΩ : 0 < rΩ)
    (hfull : ∀ (z : EuclideanSpace ℝ (Fin n)) (ρ : ℝ), 0 < ρ →
      Metric.ball z ρ ⊆ Metric.ball xΩ rΩ →
      μH[(n : ℝ)] (Metric.ball z ρ ∩
        Filter.limsup (fun j ↦ scaledEuclideanBall s (x j) (r j)) Filter.atTop) =
        μH[(n : ℝ)] (Metric.ball z ρ))
    {z : EuclideanSpace ℝ (Fin n)} {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : Metric.ball z ρ ⊆ Metric.ball xΩ rΩ) :
    μH[s] (Metric.ball z ρ ∩
      Filter.limsup (fun j ↦ scaledEuclideanBall (n : ℝ) (x j) (r j)) Filter.atTop) =
      μH[s] (Metric.ball z ρ) := by
  rcases lt_trichotomy s (n : ℝ) with hsn | rfl | hns
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let Ef : Set (EuclideanSpace ℝ (Fin n)) :=
      Filter.limsup (fun j ↦ scaledEuclideanBall s (x j) (r j)) Filter.atTop
    have hEf_meas : MeasurableSet Ef := by
      dsimp only [Ef]
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
        MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet
    obtain ⟨c, hc_pos, hHn⟩ := exists_pos_hausdorffMeasure_euclideanSpace_eq_smul_volume n
    have hvol_diff : volume (Metric.ball z ρ \ Ef) = 0 := by
      have hEq := hfull z ρ hρ hsub
      rw [hHn, smul_apply, smul_apply, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul,
        smul_eq_mul] at hEq
      have hvol_eq : volume (Metric.ball z ρ ∩ Ef) = volume (Metric.ball z ρ) :=
        (ENNReal.mul_right_inj (ENNReal.coe_pos.mpr hc_pos).ne' ENNReal.coe_ne_top).mp hEq
      have hsdiff_eq : Metric.ball z ρ \ Ef = Metric.ball z ρ \ (Metric.ball z ρ ∩ Ef) := by
        ext y; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
      rw [hsdiff_eq, measure_sdiff inter_subset_left
        (Metric.isOpen_ball.measurableSet.inter hEf_meas).nullMeasurableSet
        (hvol_eq.trans_lt measure_ball_lt_top).ne, hvol_eq, tsub_self]
    let R₁ : ℝ := min (3 * ρ / 4) rΩ
    have hR₁_pos : 0 < R₁ := lt_min (by positivity) hrΩ
    have hR₁_lt_ρ : R₁ < ρ := (min_le_left _ _).trans_lt (by linarith)
    let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball z R₁
    have hK_sub_B : K ⊆ Metric.ball z ρ := Metric.ball_subset_ball hR₁_lt_ρ.le
    have hK_diff : volume (K \ Ef) = 0 :=
      measure_mono_null (sdiff_subset_sdiff_left hK_sub_B) hvol_diff
    obtain ⟨x', r', hx', hr'_pos, hr'_tend, hK_diff', hlimsup_sub⟩ :=
      exists_subseq_ball_mem_of_volume_diff_eq_zero hn hs hr_pos hr_tend hR₁_pos hK_diff
    let Ef' : Set (EuclideanSpace ℝ (Fin n)) :=
      Filter.limsup (fun k ↦ scaledEuclideanBall s (x' k) (r' k)) Filter.atTop
    have hEf'_meas : MeasurableSet Ef' := by
      dsimp only [Ef']
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
        MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet
    let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict K
    obtain ⟨c₁, c₂, hreg⟩ := exists_gaugeAhlforsRegularUpTo_volume_restrict_ball z hR₁_pos
    let g : ℝ → ℝ := fun t ↦ t ^ (n : ℝ)
    let f : ℝ → ℝ := fun t ↦ t ^ s
    have hg : IsDoublingDimensionFunction g := isDoublingDimensionFunction_rpow hn_pos
    have hf : IsDimensionFunction f := isDimensionFunction_rpow hs
    have hanti : AntitoneOn (fun t : ℝ ↦ f t / g t) (Set.Ioi 0) := by
      intro a ha b hb hab
      have heq : ∀ t : ℝ, 0 < t → f t / g t = (t ^ ((n : ℝ) - s))⁻¹ := fun t ht ↦ by
        dsimp only [f, g]
        rw [Real.rpow_sub ht, inv_div]
      dsimp only
      rw [heq a ha, heq b hb]
      exact inv_anti₀ (Real.rpow_pos_of_pos ha _)
        (Real.rpow_le_rpow ha.le hab (sub_nonneg.mpr hsn.le))
    have hK_loc : ∀ w ∈ K, ∃ η > 0, IsCompact (K ∩ Metric.closedBall w η) := by
      intro w hwK
      let η : ℝ := (R₁ - dist w z) / 2
      have hη_pos : 0 < η := half_pos (sub_pos.mpr (Metric.mem_ball.mp hwK))
      have hsub_cb : Metric.closedBall w η ⊆ K := fun u hu ↦ Metric.mem_ball.mpr <| by
        have hu_le : dist u w ≤ η := Metric.mem_closedBall.mp hu
        have htri := dist_triangle u w z
        have hw_lt : dist w z < R₁ := Metric.mem_ball.mp hwK
        dsimp only [η] at hu_le
        linarith
      exact ⟨η, hη_pos, (inter_eq_right.mpr hsub_cb).symm ▸ isCompact_closedBall w η⟩
    have htr_eq : (fun k ↦ transformedBall g f (x' k) (r' k)) =
        fun k ↦ scaledEuclideanBall s (x' k) (r' k) := by
      funext k
      rw [transformedBall_rpow hn_pos f (x' k) (Real.rpow_pos_of_pos (hr'_pos k) s)]
      dsimp only [f]
      rw [← Real.rpow_mul (hr'_pos k).le, mul_one_div, scaledEuclideanBall_def]
    have hfull_μ : ∀ w ∈ K, ∀ η : ℝ, 0 < η →
        μ (Metric.ball w η ∩
          Filter.limsup (fun k ↦ transformedBall g f (x' k) (r' k)) Filter.atTop) =
          μ (Metric.ball w η) := by
      intro w _ η _
      rw [htr_eq]
      have hnull : μ (Metric.ball w η \ Ef') = 0 := by
        dsimp only [μ]
        rw [Measure.restrict_apply' Metric.isOpen_ball.measurableSet]
        have hsub_K : (Metric.ball w η \ Ef') ∩ K ⊆ K \ Ef' := fun y ⟨⟨_, hyEf'⟩, hyK⟩ ↦
          ⟨hyK, hyEf'⟩
        exact measure_mono_null hsub_K hK_diff'
      have hadd := measure_inter_add_sdiff (Metric.ball w η) hEf'_meas (μ := μ)
      rw [hnull, add_zero] at hadd
      exact hadd
    have hmtp := gaugeHausdorffMeasure_inter_limsup_eq_of_antitoneOn_div hreg hg hf hanti hK_loc
      hx' hr'_pos hr'_tend hfull_μ (Metric.mem_ball_self hR₁_pos) (half_pos hR₁_pos)
    have hgf_rpow : (gaugeHausdorffMeasure f : Measure (EuclideanSpace ℝ (Fin n))) = μH[s] :=
      gaugeHausdorffMeasure_rpow hs
    have hsub_half : Metric.ball z (R₁ / 2) ⊆ K := Metric.ball_subset_ball (by linarith)
    rw [hgf_rpow, inter_eq_left.mpr hsub_half] at hmtp
    have htop_half : μH[s] (Metric.ball z (R₁ / 2)) = ⊤ :=
      hausdorffMeasure_ball_eq_top_of_lt hsn z (half_pos hR₁_pos)
    rw [htop_half] at hmtp
    have hsub_inter :
        Metric.ball z (R₁ / 2) ∩
          Filter.limsup (fun k ↦ Metric.ball (x' k) (r' k)) Filter.atTop ⊆
          Metric.ball z ρ ∩
            Filter.limsup (fun j ↦ scaledEuclideanBall (n : ℝ) (x j) (r j)) Filter.atTop :=
      inter_subset_inter (hsub_half.trans hK_sub_B) hlimsup_sub
    have htop_lhs : μH[s] (Metric.ball z ρ ∩
        Filter.limsup (fun j ↦ scaledEuclideanBall (n : ℝ) (x j) (r j)) Filter.atTop) = ⊤ :=
      eq_top_iff.mpr (hmtp.ge.trans (measure_mono hsub_inter))
    have htop_rhs : μH[s] (Metric.ball z ρ) = ⊤ :=
      eq_top_iff.mpr (htop_lhs.ge.trans (measure_mono inter_subset_left))
    rw [htop_lhs, htop_rhs]
  · exact hfull z ρ hρ hsub
  · have hzero : (μH[s] : Measure (EuclideanSpace ℝ (Fin n))) = 0 :=
      hausdorffMeasure_euclideanSpace_eq_zero_of_lt hns
    simp [hzero]

end Papers.arxiv_2103_06822
