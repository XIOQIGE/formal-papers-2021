module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Farhat, Anouar Ben Mabrouk, "A mixed
   multifractal analysis for quasi Ahlfors vector-valued measures", arXiv:2103.05466,
   https://arxiv.org/abs/2103.05466. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2103_05466.ErrataDimensions
public import Papers.arxiv_2103_05466.Spectrum
public import Papers.arxiv_2103_05466.SpectrumBounds

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Discrepancy Counterexamples: Convexity, Doubling, and Disjoint-Support Spectrum

Explicit counterexamples under standard Lean axioms on genuine Borel probability measures in
`EuclideanSpace ℝ (Fin 1)` for three mathematical discrepancies in `arXiv:2103.05466v1`:

1. **Split-support convexity failure (Theorem 3.2(c) and Proposition 3.2)**:
   `erratum_theorem3_2c_prop3_2_split_support_counterexample` constructs two Ahlfors $1$-regular
   (hence doubling) Borel probability measures $\mu = (\mu_0, \mu_1)$ and $\nu_0$ in
   $\mathbb{R}^1$ with $S_{\mu_0} = S_{\nu_0} = \overline{B}(0, 1/2)$ and
   $S_{\mu_1} = \overline{B}(0, 1/2) \cup \overline{B}(5/2, 1/2)$ (so
   $S_\mu \not\subseteq S_{\nu_0}$ and $S_\xi \not\subseteq \mathrm{commonSupport}(\mu, \nu_0)$).
   At $p = (2, 0)$, $q = (-1, 3)$, and $a = 1/3$, all three dimensions equal $-1$ at $p$, $0$ at
   $q$, and $0$ at $ap + (1 - a)q = (0, 2)$, refuting both global convexity of $B_\xi$ and
   $\Delta_\xi$ on $S_\xi$ and the pseudo-convexity inequality when
   $E \not\subseteq \mathrm{commonSupport}(\mu, \nu_0)$.
2. **Failure of local doubling exhaustion without $\mu \in P_D(\mathbb{R}^d)$ (Proposition 3.2)**:
   `erratum_prop3_2_union_em_counterexample` proves that `superpolyDecayMeasure` violates
   `IsDoublingOn` on $\{0\} \subseteq \mathrm{commonSupport}(\mu, \nu_0)$ and hence $0$ lies
   outside $\bigcup_{m \ge 1} E_m$ in the Proposition 3.2 exhaustion argument.
3. **Failure of the multifractal formalism when $S_\mu \not\subseteq S_\nu$ (Theorem 5.1)**:
   `erratum_theorem5_1_counterexample` constructs Ahlfors $1$-regular probability measures $\mu_0$
   on $\overline{B}(5/2, 1/2)$ and $\nu_0$ on $\overline{B}(0, 1/2)$ where $B_\xi \equiv 0$ near
   $q = 1/2$, $-\nabla B_\xi(q) = 0$, $\mathcal{H}_\xi^{q, B_\xi(q)}(S_\xi) = \infty$, and
   $B_\xi^*(0) = 0$, while $E_\xi(0) = \emptyset$ and
   $\dim_\nu(E_\xi(0)) = \mathrm{Dim}_\nu(E_\xi(0)) = \bot \ne 0$.

## Main declarations

- `erratum_theorem3_2c_prop3_2_split_support_counterexample`
- `erratum_prop3_2_union_em_counterexample`
- `erratum_theorem5_1_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2103.05466v1`): Theorem 3.2(c) (line 370),
  Proposition 3.2 (lines 548--635), and Theorem 5.1 (lines 1079--1085).
-/

@[expose] public section

open Filter Function Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_05466

/-! ### Private Measure, Support, Union-Dimension, and Scaling Helpers -/

private lemma gamma_fin1 : √Real.pi / Real.Gamma ((1 : ℝ) / 2 + 1) = 2 := by
  rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

private lemma volume_closedBall_fin1 (x : EuclideanSpace ℝ (Fin 1)) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) = ENNReal.ofReal (2 * r) := by
  rw [EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin, pow_one, Nat.cast_one, gamma_fin1, ← ENNReal.ofReal_mul hr,
    mul_comm]

private lemma volume_ball_fin1 (x : EuclideanSpace ℝ (Fin 1)) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball x r) = ENNReal.ofReal (2 * r) := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, pow_one, Nat.cast_one, gamma_fin1, ← ENNReal.ofReal_mul hr,
    mul_comm]

private lemma isProbabilityMeasure_volume_restrict_closedBall_fin1
    (c : EuclideanSpace ℝ (Fin 1)) :
    IsProbabilityMeasure (volume.restrict (closedBall c (1 / 2))) := ⟨by
  rw [Measure.restrict_apply_univ, volume_closedBall_fin1 c (by norm_num)]
  norm_num⟩

private lemma support_smul_eq {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    (μ : Measure α) {c : ℝ≥0∞} (hc0 : c ≠ 0) : (c • μ).support = μ.support := by
  ext x; simp [Measure.mem_support_iff_forall, pos_iff_ne_zero.mpr hc0]

private lemma support_add_eq {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    (μ₁ μ₂ : Measure α) : (μ₁ + μ₂).support = μ₁.support ∪ μ₂.support := by
  ext x
  simp only [mem_union, Measure.mem_support_iff_forall]
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨⟨U₁, hU₁, hμ₁⟩, ⟨U₂, hU₂, hμ₂⟩⟩
    have h0 : (μ₁ + μ₂) (U₁ ∩ U₂) = 0 := by
      simp [measure_mono_null inter_subset_left (nonpos_iff_eq_zero.mp hμ₁),
        measure_mono_null inter_subset_right (nonpos_iff_eq_zero.mp hμ₂)]
    exact (h (U₁ ∩ U₂) (inter_mem hU₁ hU₂)).ne' h0
  · rintro (h | h) U hU
    · exact (h U hU).trans_le (by simp)
    · exact (h U hU).trans_le (by simp)

private lemma isAhlforsMeasure_volume_restrict_closedBall_fin1
    (c₀ : EuclideanSpace ℝ (Fin 1)) {R : ℝ} (hR : 0 < R) :
    IsAhlforsMeasure (volume.restrict (closedBall c₀ R)) 1 := by
  let ν := volume.restrict (closedBall c₀ R)
  have hqa : IsQuasiAhlforsMeasure ν 1 := by
    refine ⟨zero_lt_one, 2, zero_lt_two, 1, zero_lt_one, fun U hU ↦ ?_⟩
    rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    have hU_top : Metric.ediam U ≠ ⊤ := (hU.trans ENNReal.ofReal_lt_top).ne
    let r : ℝ := (Metric.ediam U).toReal
    have hU_sub : U ⊆ closedBall x₀ r := fun y hy ↦ by
      rw [mem_closedBall, dist_edist]
      exact ENNReal.toReal_mono hU_top (Metric.edist_le_ediam_of_mem hy hx₀)
    calc ν U ≤ volume (closedBall x₀ r) :=
          (Measure.restrict_apply_le _ _).trans (measure_mono hU_sub)
      _ = ENNReal.ofReal (2 * r) := volume_closedBall_fin1 x₀ ENNReal.toReal_nonneg
      _ = ENNReal.ofReal 2 * (Metric.ediam U) ^ (1 : ℝ) := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_toReal hU_top, ENNReal.rpow_one]
  refine ⟨hqa, 1 / 2, by norm_num, R, hR, fun x hx r hr hrR ↦ ?_⟩
  have hxK : x ∈ closedBall c₀ R := by
    rwa [support_volume_restrict_closedBall_fin1 c₀ hR] at hx
  have hx0 : x.ofLp 0 ∈ Icc (c₀.ofLp 0 - R) (c₀.ofLp 0 + R) := by
    rw [mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq] at hxK
    have habs : |x.ofLp 0 - c₀.ofLp 0| ≤ R := by
      simpa [Fin.sum_univ_one, Real.sqrt_sq_eq_abs, PiLp.sub_apply] using hxK
    rcases abs_le.mp habs with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  let a : ℝ := min (x.ofLp 0) (c₀.ofLp 0 + R - r / 2)
  let box_pi : Set (Fin 1 → ℝ) := univ.pi fun _ ↦ Icc a (a + r / 2)
  let box_L2 : Set (EuclideanSpace ℝ (Fin 1)) := (@WithLp.ofLp 2 (Fin 1 → ℝ)) ⁻¹' box_pi
  have hbox_sub : box_L2 ⊆ ball x r ∩ closedBall c₀ R := fun y hy ↦ by
    have hy0 : y.ofLp 0 ∈ Icc a (a + r / 2) := hy 0 (mem_univ 0)
    have ha_ge : c₀.ofLp 0 - R ≤ a := le_min hx0.1 (by linarith)
    have ha_le : a + r / 2 ≤ c₀.ofLp 0 + R := by
      linarith [min_le_right (x.ofLp 0) (c₀.ofLp 0 + R - r / 2)]
    have hy_in : |y.ofLp 0 - c₀.ofLp 0| ≤ R :=
      abs_le.mpr ⟨by linarith [hy0.1], by linarith [hy0.2]⟩
    have hx_sub_lt : x.ofLp 0 - r < a := lt_min (by linarith) (by linarith [hx0.2])
    have hy_dist : |y.ofLp 0 - x.ofLp 0| < r := abs_lt.mpr
      ⟨by linarith [hy0.1], by linarith [hy0.2, min_le_left (x.ofLp 0) (c₀.ofLp 0 + R - r / 2)]⟩
    refine ⟨?_, ?_⟩
    · rw [mem_ball, EuclideanSpace.dist_eq]
      simpa [Fin.sum_univ_one, Real.dist_eq, Real.sqrt_sq_eq_abs] using hy_dist
    · rw [mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
      simpa [Fin.sum_univ_one, Real.sqrt_sq_eq_abs, PiLp.sub_apply] using hy_in
  have hvol_box : volume box_L2 = ENNReal.ofReal ((1 / 2 : ℝ) * r ^ (1 : ℝ)) := by
    rw [(PiLp.volume_preserving_ofLp (Fin 1)).measure_preimage
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
    simp only [Fin.prod_univ_one, Real.volume_Icc, add_sub_cancel_left, Real.rpow_one]
    congr 1; ring
  rw [Measure.restrict_apply measurableSet_ball]
  exact hvol_box.symm.trans_le (measure_mono hbox_sub)

private lemma mem_closedBall_fin1_iff {x c : EuclideanSpace ℝ (Fin 1)} {R : ℝ} :
    x ∈ closedBall c R ↔ |x.ofLp 0 - c.ofLp 0| ≤ R := by
  rw [mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs, PiLp.sub_apply]

private lemma mem_ball_fin1_iff {x c : EuclideanSpace ℝ (Fin 1)} {R : ℝ} :
    x ∈ ball c R ↔ |x.ofLp 0 - c.ofLp 0| < R := by
  rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs, PiLp.sub_apply]

private lemma disjoint_ball_closedBall_c1_of_mem_B0 {x : EuclideanSpace ℝ (Fin 1)} {r : ℝ}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)) (hr : r < 1) :
    Disjoint (ball x r) (closedBall (EuclideanSpace.single 0 (5 / 2 : ℝ)) (1 / 2)) :=
  disjoint_left.mpr fun y hyb hyc ↦ by
    rw [mem_ball_fin1_iff] at hyb
    rw [mem_closedBall_fin1_iff] at hx hyc
    simp only [PiLp.zero_apply, sub_zero, PiLp.single_apply, ↓reduceIte] at hx hyc
    rcases abs_le.mp hx with ⟨_, hx2⟩
    rcases abs_le.mp hyc with ⟨hy1, _⟩
    linarith [(abs_lt.mp hyb).2]

private lemma disjoint_ball_closedBall_zero_of_mem_B1 {x : EuclideanSpace ℝ (Fin 1)} {r : ℝ}
    (hx : x ∈ closedBall (EuclideanSpace.single 0 (5 / 2 : ℝ)) (1 / 2)) (hr : r < 1) :
    Disjoint (ball x r) (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)) :=
  disjoint_left.mpr fun y hyb hyc ↦ by
    rw [mem_ball_fin1_iff] at hyb
    rw [mem_closedBall_fin1_iff] at hx hyc
    simp only [PiLp.zero_apply, sub_zero, PiLp.single_apply, ↓reduceIte] at hx hyc
    rcases abs_le.mp hx with ⟨hx1, _⟩
    rcases abs_le.mp hyc with ⟨_, hy2⟩
    linarith [(abs_lt.mp hyb).1]

private lemma exists_real_btwn_ereal {a b : EReal} (hab : a < b) :
    ∃ t : ℝ, a < (t : EReal) ∧ (t : EReal) < b := by
  induction a using EReal.rec with
  | bot =>
    induction b using EReal.rec with
    | bot => exact (lt_irrefl ⊥ hab).elim
    | coe y => exact ⟨y - 1, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨0, EReal.bot_lt_coe 0, EReal.coe_lt_top 0⟩
  | coe x =>
    induction b using EReal.rec with
    | bot => exact (not_lt_bot hab).elim
    | coe y =>
      have hxy : x < y := EReal.coe_lt_coe_iff.mp hab
      exact ⟨(x + y) / 2, EReal.coe_lt_coe_iff.mpr (by linarith),
        EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨x + 1, EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_top _⟩
  | top => exact (not_top_lt hab).elim

private lemma mixedHausdorffDim_union {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α) (q : EuclideanSpace ℝ (Fin k))
    (E₁ E₂ : Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffDim μ ν q (E₁ ∪ E₂) =
      max (mixedHausdorffDim μ ν q E₁) (mixedHausdorffDim μ ν q E₂) := by
  let E : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ match n with
    | 0 => E₁ | 1 => E₂ | _ + 2 => ∅
  have hu : E₁ ∪ E₂ = ⋃ n, E n := by
    ext x; simp only [mem_union, mem_iUnion]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨0, h1⟩) (fun h2 ↦ ⟨1, h2⟩),
      fun ⟨n, hn⟩ ↦ match n with | 0 => Or.inl hn | 1 => Or.inr hn | _ + 2 => False.elim hn⟩
  rw [hu, mixedHausdorffDim_iUnion μ ν hν]
  refine le_antisymm (iSup_le fun n ↦ ?_) (max_le
    (le_iSup (fun m ↦ mixedHausdorffDim μ ν q (E m)) 0)
    (le_iSup (fun m ↦ mixedHausdorffDim μ ν q (E m)) 1))
  rcases n with _ | _ | _
  · exact le_max_left _ _
  · exact le_max_right _ _
  · simp [E]

private lemma mixedPackingDim_union {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α) (q : EuclideanSpace ℝ (Fin k))
    (E₁ E₂ : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingDim μ ν q (E₁ ∪ E₂) =
      max (mixedPackingDim μ ν q E₁) (mixedPackingDim μ ν q E₂) := by
  let E : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ match n with
    | 0 => E₁ | 1 => E₂ | _ + 2 => ∅
  have hu : E₁ ∪ E₂ = ⋃ n, E n := by
    ext x; simp only [mem_union, mem_iUnion]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨0, h1⟩) (fun h2 ↦ ⟨1, h2⟩),
      fun ⟨n, hn⟩ ↦ match n with | 0 => Or.inl hn | 1 => Or.inr hn | _ + 2 => False.elim hn⟩
  rw [hu, mixedPackingDim_iUnion μ ν hν]
  refine le_antisymm (iSup_le fun n ↦ ?_) (max_le
    (le_iSup (fun m ↦ mixedPackingDim μ ν q (E m)) 0)
    (le_iSup (fun m ↦ mixedPackingDim μ ν q (E m)) 1))
  rcases n with _ | _ | _
  · exact le_max_left _ _
  · exact le_max_right _ _
  · simp [E]

private lemma mixedPackingPreAux_union_le {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin k)) (t ε : ℝ) (E₁ E₂ : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingPreAux μ ν q t ε (E₁ ∪ E₂) ≤
      mixedPackingPreAux μ ν q t ε E₁ + mixedPackingPreAux μ ν q t ε E₂ := by
  classical
  refine iSup₂_le fun S x ↦ iSup₂_le fun r hp ↦ ?_
  let S₁ : Set ℕ := {i ∈ S | x i ∈ E₁}
  let S₂ : Set ℕ := {i ∈ S | x i ∉ E₁}
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hS_eq : S = S₁ ∪ S₂ := by
    ext i; simp only [S₁, S₂, mem_union, mem_sep_iff]
    exact ⟨fun hi ↦ by by_cases h1 : x i ∈ E₁ <;> [exact Or.inl ⟨hi, h1⟩; exact Or.inr ⟨hi, h1⟩],
      fun h ↦ h.elim And.left And.left⟩
  have hp₁ : IsCenteredPacking ε E₁ S₁ x r :=
    ⟨fun i hi ↦ ⟨hi.2, (hp.1 i hi.1).2⟩, hp.2.subset fun _ hi ↦ hi.1⟩
  have hp₂ : IsCenteredPacking ε E₂ S₂ x r :=
    ⟨fun i hi ↦ ⟨((hp.1 i hi.1).1).resolve_left hi.2, (hp.1 i hi.1).2⟩,
      hp.2.subset fun _ hi ↦ hi.1⟩
  have hsum : (∑' i : S, mixedBallWeight μ ν q t (x i) (r i)) =
      (∑' i : S₁, mixedBallWeight μ ν q t (x i) (r i)) +
        (∑' i : S₂, mixedBallWeight μ ν q t (x i) (r i)) := by
    have hu := tsum_union_of_disjoint (f := fun i ↦ mixedBallWeight μ ν q t (x i) (r i)) hdisj
    let e : ↥S ≃ ↥(S₁ ∪ S₂) :=
      ⟨fun i ↦ ⟨i.1, hS_eq ▸ i.2⟩, fun i ↦ ⟨i.1, hS_eq.symm ▸ i.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact (e.tsum_eq
      (fun i : ↥(S₁ ∪ S₂) ↦ mixedBallWeight μ ν q t (x i.1) (r i.1))).trans hu
  rw [hsum]
  exact add_le_add (le_iSup₂_of_le S₁ x (le_iSup₂_of_le r hp₁ le_rfl))
    (le_iSup₂_of_le S₂ x (le_iSup₂_of_le r hp₂ le_rfl))

private lemma mixedPackingPre_union_le {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin k)) (t : ℝ) (E₁ E₂ : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingPre μ ν q t (E₁ ∪ E₂) ≤
      mixedPackingPre μ ν q t E₁ + mixedPackingPre μ ν q t E₂ :=
  le_of_tendsto_of_tendsto' (tendsto_mixedPackingPreAux μ ν q t (E₁ ∪ E₂))
    ((tendsto_mixedPackingPreAux μ ν q t E₁).add (tendsto_mixedPackingPreAux μ ν q t E₂))
    fun ε ↦ mixedPackingPreAux_union_le μ ν q t ε E₁ E₂

private lemma mixedPackingPreDim_union {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α) (q : EuclideanSpace ℝ (Fin k))
    (E₁ E₂ : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingPreDim μ ν q (E₁ ∪ E₂) =
      max (mixedPackingPreDim μ ν q E₁) (mixedPackingPreDim μ ν q E₂) := by
  refine le_antisymm (le_of_not_gt fun hgt ↦ ?_) (max_le
    (mixedPackingPreDim_mono_set μ ν q subset_union_left)
    (mixedPackingPreDim_mono_set μ ν q subset_union_right))
  obtain ⟨t, hm_lt, ht_lt⟩ := exists_real_btwn_ereal hgt
  have h1 : mixedPackingPre μ ν q t E₁ = 0 :=
    mixedPackingPre_eq_zero_of_mixedPackingPreDim_lt μ ν q hν ((le_max_left _ _).trans_lt hm_lt)
  have h2 : mixedPackingPre μ ν q t E₂ = 0 :=
    mixedPackingPre_eq_zero_of_mixedPackingPreDim_lt μ ν q hν ((le_max_right _ _).trans_lt hm_lt)
  have hu0 : mixedPackingPre μ ν q t (E₁ ∪ E₂) = 0 := nonpos_iff_eq_zero.mp
    ((mixedPackingPre_union_le μ ν q t E₁ E₂).trans_eq (by rw [h1, h2, add_zero]))
  exact ht_lt.not_ge (sInf_le ⟨t, hu0, rfl⟩)

private lemma ennreal_mul_rpow_of_pos_ne_top {a b : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤)
    (hb0 : b ≠ 0) (hbt : b ≠ ⊤) (p : ℝ) : (a * b) ^ p = a ^ p * b ^ p := by
  have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha0 hat
  have hb_pos : 0 < b.toReal := ENNReal.toReal_pos hb0 hbt
  rw [← ENNReal.ofReal_toReal hat, ← ENNReal.ofReal_toReal hbt,
    ← ENNReal.ofReal_mul ha_pos.le, ENNReal.ofReal_rpow_of_pos (mul_pos ha_pos hb_pos),
    ENNReal.ofReal_rpow_of_pos ha_pos, ENNReal.ofReal_rpow_of_pos hb_pos,
    Real.mul_rpow ha_pos.le hb_pos.le, ENNReal.ofReal_mul (Real.rpow_nonneg ha_pos.le _)]

private lemma mixedBallWeight_B0_eq {ν₀ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hν₀ : ν₀ = volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)))
    (μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin 1)))
    (hμ₀ : μ 0 = ν₀) (hμ₁ : ∃ ν₁, (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2),
      ∀ r, 0 < r → r < 1 → ν₁ (ball x r) = 0) ∧
      μ 1 = (1 / 2 : ℝ≥0∞) • ν₀ + (1 / 2 : ℝ≥0∞) • ν₁)
    (rvec : EuclideanSpace ℝ (Fin 2)) (t : ℝ) {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) :
    mixedBallWeight μ ν₀ rvec t x r =
      (1 / 2 : ℝ≥0∞) ^ (rvec.ofLp 1) *
        mixedBallWeight Fin.elim0 ν₀ 0 (rvec.ofLp 0 + rvec.ofLp 1 + t) x r := by
  obtain ⟨ν₁, hν₁_zero, hμ₁_eq⟩ := hμ₁
  have _ : IsProbabilityMeasure ν₀ := hν₀ ▸ isProbabilityMeasure_volume_restrict_closedBall_fin1 0
  have hx_sup : x ∈ ν₀.support := by
    rw [hν₀, support_volume_restrict_closedBall_fin1 0 (by norm_num)]; exact hx
  have hv_ne0 : ν₀ (ball x r) ≠ 0 :=
    ((Measure.mem_support_iff_forall x).mp hx_sup (ball x r) (Metric.ball_mem_nhds x hr)).ne'
  have hv_netop : ν₀ (ball x r) ≠ ⊤ := (prob_le_one.trans_lt ENNReal.one_lt_top).ne
  have hμ1_val : μ 1 (ball x r) = (1 / 2 : ℝ≥0∞) * ν₀ (ball x r) := by
    rw [hμ₁_eq]; simp [hν₁_zero x hx r hr hr1]
  have hhalf_ne0 : (1 / 2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hhalf_netop : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [mixedBallWeight_def, mixedBallWeight_zero_q, Fin.prod_univ_two, hμ₀, hμ1_val,
    ennreal_mul_rpow_of_pos_ne_top hhalf_ne0 hhalf_netop hv_ne0 hv_netop]
  calc (ν₀ (ball x r)) ^ (rvec.ofLp 0) *
        ((1 / 2 : ℝ≥0∞) ^ (rvec.ofLp 1) * (ν₀ (ball x r)) ^ (rvec.ofLp 1)) *
        (ν₀ (ball x r)) ^ t
      = (1 / 2 : ℝ≥0∞) ^ (rvec.ofLp 1) *
          ((ν₀ (ball x r)) ^ (rvec.ofLp 0) * (ν₀ (ball x r)) ^ (rvec.ofLp 1) *
            (ν₀ (ball x r)) ^ t) := by ring
    _ = (1 / 2 : ℝ≥0∞) ^ (rvec.ofLp 1) *
          (ν₀ (ball x r)) ^ (rvec.ofLp 0 + rvec.ofLp 1 + t) := by
        rw [← ENNReal.rpow_add _ _ hv_ne0 hv_netop, ← ENNReal.rpow_add _ _ hv_ne0 hv_netop]

private lemma ennreal_half_eq : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
  rw [show (1 / 2 : ℝ≥0∞) = (ENNReal.ofReal 2)⁻¹ by norm_num,
    ← ENNReal.ofReal_inv_of_pos zero_lt_two]
  norm_num

private lemma mixedDims_B0_eq {ν₀ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hν₀ : ν₀ = volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)))
    (μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin 1)))
    (hμ₀ : μ 0 = ν₀) (hμ₁ : ∃ ν₁, (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2),
      ∀ r, 0 < r → r < 1 → ν₁ (ball x r) = 0) ∧
      μ 1 = (1 / 2 : ℝ≥0∞) • ν₀ + (1 / 2 : ℝ≥0∞) • ν₁)
    (rvec : EuclideanSpace ℝ (Fin 2)) :
    let B₀ := closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)
    mixedHausdorffDim μ ν₀ rvec B₀ = ((1 - rvec.ofLp 0 - rvec.ofLp 1 : ℝ) : EReal) ∧
    mixedPackingDim μ ν₀ rvec B₀ = ((1 - rvec.ofLp 0 - rvec.ofLp 1 : ℝ) : EReal) ∧
    mixedPackingPreDim μ ν₀ rvec B₀ = ((1 - rvec.ofLp 0 - rvec.ofLp 1 : ℝ) : EReal) := by
  let B₀ := closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)
  have _ : IsProbabilityMeasure ν₀ := hν₀ ▸ isProbabilityMeasure_volume_restrict_closedBall_fin1 0
  have hqa : IsQuasiAhlforsMeasure ν₀ 1 :=
    hν₀ ▸ isQuasiAhlforsMeasure_volume_restrict_closedBall
  have hsup : ν₀.support = B₀ := hν₀ ▸ support_volume_restrict_closedBall_fin1 0 (by norm_num)
  let c : ℝ≥0∞ := (1 / 2 : ℝ≥0∞) ^ (rvec.ofLp 1)
  have hc_eq : c = ENNReal.ofReal ((1 / 2 : ℝ) ^ (rvec.ofLp 1)) := by
    dsimp [c]
    rw [ennreal_half_eq, ENNReal.ofReal_rpow_of_pos (by norm_num)]
  have hc0 : c ≠ 0 := by
    rw [hc_eq]; exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)).ne'
  have hctop : c ≠ ⊤ := by rw [hc_eq]; exact ENNReal.ofReal_ne_top
  let σ : ℝ := rvec.ofLp 0 + rvec.ofLp 1
  have hw_eq : ∀ (t : ℝ) {x : EuclideanSpace ℝ (Fin 1)}, x ∈ B₀ → ∀ {r : ℝ},
      0 < r → r < 1 →
      mixedBallWeight μ ν₀ rvec t x r = c * mixedBallWeight Fin.elim0 ν₀ 0 (σ + t) x r :=
    fun t _ hx _ hr hr1 ↦ mixedBallWeight_B0_eq hν₀ μ hμ₀ hμ₁ rvec t hx hr hr1
  have hHPreAux_eq : ∀ (t ε : ℝ), 0 < ε → ε < 1 → ∀ F, F ⊆ B₀ →
      mixedHausdorffPreAux μ ν₀ rvec t ε F =
        c * mixedHausdorffPreAux Fin.elim0 ν₀ 0 (σ + t) ε F := fun t ε _ hε1 F hFB ↦ by
    refine le_antisymm ?_ ?_
    · have hinv : c⁻¹ * mixedHausdorffPreAux μ ν₀ rvec t ε F ≤
          mixedHausdorffPreAux Fin.elim0 ν₀ 0 (σ + t) ε F := by
        refine le_iInf₂ fun S x ↦ le_iInf₂ fun r hc ↦ ?_
        have hsum : (∑' i : S, mixedBallWeight μ ν₀ rvec t (x i) (r i)) =
            c * ∑' i : S, mixedBallWeight Fin.elim0 ν₀ 0 (σ + t) (x i) (r i) := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun i ↦ hw_eq t (hFB (hc.1 i.1 i.2).1) (hc.1 i.1 i.2).2.1
            (by linarith [(hc.1 i.1 i.2).2.2, hε1])
        calc c⁻¹ * mixedHausdorffPreAux μ ν₀ rvec t ε F
            ≤ c⁻¹ * ∑' i : S, mixedBallWeight μ ν₀ rvec t (x i) (r i) :=
              mul_le_mul' le_rfl ((iInf₂_le S x).trans (iInf₂_le r hc))
          _ = c⁻¹ * (c * ∑' i : S, mixedBallWeight Fin.elim0 ν₀ 0 (σ + t) (x i) (r i)) := by
              rw [hsum]
          _ = ∑' i : S, mixedBallWeight Fin.elim0 ν₀ 0 (σ + t) (x i) (r i) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
      simpa only [← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul] using
        mul_le_mul' (le_refl c) hinv
    · refine le_iInf₂ fun S x ↦ le_iInf₂ fun r hc ↦ ?_
      refine (mul_le_mul' le_rfl ((iInf₂_le S x).trans (iInf₂_le r hc))).trans_eq ?_
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun i ↦ (hw_eq t (hFB (hc.1 i.1 i.2).1) (hc.1 i.1 i.2).2.1
        (by linarith [(hc.1 i.1 i.2).2.2, hε1])).symm
  have hHPre_eq : ∀ (t : ℝ) (F : Set (EuclideanSpace ℝ (Fin 1))), F ⊆ B₀ →
      mixedHausdorffPre μ ν₀ rvec t F =
        c * mixedHausdorffPre Fin.elim0 ν₀ 0 (σ + t) F := fun t F hFB ↦ by
    refine le_antisymm (iSup₂_le fun ε hε ↦ ?_) ?_
    · let ε' : ℝ := min ε (1 / 2)
      have hε' : 0 < ε' := lt_min hε (by norm_num)
      calc mixedHausdorffPreAux μ ν₀ rvec t ε F
          ≤ mixedHausdorffPreAux μ ν₀ rvec t ε' F :=
            mixedHausdorffPreAux_anti_eps μ ν₀ rvec t (min_le_left _ _) F
        _ = c * mixedHausdorffPreAux Fin.elim0 ν₀ 0 (σ + t) ε' F :=
            hHPreAux_eq t ε' hε' ((min_le_right _ _).trans_lt (by norm_num)) F hFB
        _ ≤ c * mixedHausdorffPre Fin.elim0 ν₀ 0 (σ + t) F :=
            mul_le_mul' le_rfl (mixedHausdorffPreAux_le_mixedHausdorffPre _ _ _ _ hε' F)
    · have hinv : mixedHausdorffPre Fin.elim0 ν₀ 0 (σ + t) F ≤
          c⁻¹ * mixedHausdorffPre μ ν₀ rvec t F := iSup₂_le fun ε hε ↦ by
        let ε' : ℝ := min ε (1 / 2)
        have hε' : 0 < ε' := lt_min hε (by norm_num)
        calc mixedHausdorffPreAux Fin.elim0 ν₀ 0 (σ + t) ε F
            ≤ mixedHausdorffPreAux Fin.elim0 ν₀ 0 (σ + t) ε' F :=
              mixedHausdorffPreAux_anti_eps _ _ _ _ (min_le_left _ _) F
          _ = c⁻¹ * mixedHausdorffPreAux μ ν₀ rvec t ε' F := by
              rw [hHPreAux_eq t ε' hε' ((min_le_right _ _).trans_lt (by norm_num)) F hFB,
                ← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
          _ ≤ c⁻¹ * mixedHausdorffPre μ ν₀ rvec t F :=
              mul_le_mul' le_rfl (mixedHausdorffPreAux_le_mixedHausdorffPre _ _ _ _ hε' F)
      simpa only [← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul] using
        mul_le_mul' (le_refl c) hinv
  have hH_eq : ∀ t : ℝ, mixedHausdorffMeasure μ ν₀ rvec t B₀ =
      c * mixedHausdorffMeasure Fin.elim0 ν₀ 0 (σ + t) B₀ := fun t ↦ by
    refine le_antisymm (iSup₂_le fun F hF ↦ (hHPre_eq t F hF).le.trans
      (mul_le_mul' le_rfl (le_iSup₂_of_le F hF le_rfl))) ?_
    have hinv : mixedHausdorffMeasure Fin.elim0 ν₀ 0 (σ + t) B₀ ≤
        c⁻¹ * mixedHausdorffMeasure μ ν₀ rvec t B₀ := iSup₂_le fun F hF ↦ by
      calc mixedHausdorffPre Fin.elim0 ν₀ 0 (σ + t) F
          = c⁻¹ * mixedHausdorffPre μ ν₀ rvec t F := by
            rw [hHPre_eq t F hF, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
        _ ≤ c⁻¹ * mixedHausdorffMeasure μ ν₀ rvec t B₀ :=
            mul_le_mul' le_rfl (le_iSup₂_of_le F hF le_rfl)
    simpa only [← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul] using
      mul_le_mul' (le_refl c) hinv
  have hPAux_eq : ∀ (t ε : ℝ), 0 < ε → ε < 1 → ∀ F, F ⊆ B₀ →
      mixedPackingPreAux μ ν₀ rvec t ε F =
        c * mixedPackingPreAux Fin.elim0 ν₀ 0 (σ + t) ε F := fun t ε _ hε1 F hFB ↦ by
    refine le_antisymm (iSup₂_le fun S x ↦ iSup₂_le fun r hp ↦ ?_) ?_
    · have hsum : (∑' i : S, mixedBallWeight μ ν₀ rvec t (x i) (r i)) =
          c * ∑' i : S, mixedBallWeight Fin.elim0 ν₀ 0 (σ + t) (x i) (r i) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun i ↦ hw_eq t (hFB (hp.1 i.1 i.2).1) (hp.1 i.1 i.2).2.1
          (by linarith [(hp.1 i.1 i.2).2.2, hε1])
      exact hsum.le.trans (mul_le_mul' le_rfl (le_iSup₂_of_le S x (le_iSup₂_of_le r hp le_rfl)))
    · have hinv : mixedPackingPreAux Fin.elim0 ν₀ 0 (σ + t) ε F ≤
          c⁻¹ * mixedPackingPreAux μ ν₀ rvec t ε F := iSup₂_le fun S x ↦ iSup₂_le fun r hp ↦ by
        have hsum : (∑' i : S, mixedBallWeight Fin.elim0 ν₀ 0 (σ + t) (x i) (r i)) =
            c⁻¹ * ∑' i : S, mixedBallWeight μ ν₀ rvec t (x i) (r i) := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun i ↦ by
            rw [hw_eq t (hFB (hp.1 i.1 i.2).1) (hp.1 i.1 i.2).2.1
              (by linarith [(hp.1 i.1 i.2).2.2, hε1]),
              ← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
        exact hsum.le.trans
          (mul_le_mul' le_rfl (le_iSup₂_of_le S x (le_iSup₂_of_le r hp le_rfl)))
      simpa only [← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul] using
        mul_le_mul' (le_refl c) hinv
  have hPPre_eq : ∀ (t : ℝ) (F : Set (EuclideanSpace ℝ (Fin 1))), F ⊆ B₀ →
      mixedPackingPre μ ν₀ rvec t F =
        c * mixedPackingPre Fin.elim0 ν₀ 0 (σ + t) F := fun t F hFB ↦ by
    refine le_antisymm ?_ (le_iInf₂ fun ε hε ↦ ?_)
    · have hinv : c⁻¹ * mixedPackingPre μ ν₀ rvec t F ≤
          mixedPackingPre Fin.elim0 ν₀ 0 (σ + t) F := le_iInf₂ fun ε hε ↦ by
        let ε' : ℝ := min ε (1 / 2)
        have hε' : 0 < ε' := lt_min hε (by norm_num)
        calc c⁻¹ * mixedPackingPre μ ν₀ rvec t F
            ≤ c⁻¹ * mixedPackingPreAux μ ν₀ rvec t ε' F :=
              mul_le_mul' le_rfl (mixedPackingPre_le_mixedPackingPreAux _ _ _ _ hε' F)
          _ = mixedPackingPreAux Fin.elim0 ν₀ 0 (σ + t) ε' F := by
              rw [hPAux_eq t ε' hε' ((min_le_right _ _).trans_lt (by norm_num)) F hFB,
                ← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
          _ ≤ mixedPackingPreAux Fin.elim0 ν₀ 0 (σ + t) ε F :=
              mixedPackingPreAux_mono_eps _ _ _ _ (min_le_left _ _) F
      simpa only [← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul] using
        mul_le_mul' (le_refl c) hinv
    · let ε' : ℝ := min ε (1 / 2)
      have hε' : 0 < ε' := lt_min hε (by norm_num)
      calc c * mixedPackingPre Fin.elim0 ν₀ 0 (σ + t) F
          ≤ c * mixedPackingPreAux Fin.elim0 ν₀ 0 (σ + t) ε' F :=
            mul_le_mul' le_rfl (mixedPackingPre_le_mixedPackingPreAux _ _ _ _ hε' F)
        _ = mixedPackingPreAux μ ν₀ rvec t ε' F :=
            (hPAux_eq t ε' hε' ((min_le_right _ _).trans_lt (by norm_num)) F hFB).symm
        _ ≤ mixedPackingPreAux μ ν₀ rvec t ε F :=
            mixedPackingPreAux_mono_eps μ ν₀ rvec t (min_le_left _ _) F
  have hPMeas_eq : ∀ t : ℝ, mixedPackingMeasure μ ν₀ rvec t B₀ =
      c * mixedPackingMeasure Fin.elim0 ν₀ 0 (σ + t) B₀ := fun t ↦ by
    refine le_antisymm ?_ ?_
    · have hinv : c⁻¹ * mixedPackingMeasure μ ν₀ rvec t B₀ ≤
          mixedPackingMeasure Fin.elim0 ν₀ 0 (σ + t) B₀ := by
        rw [mixedPackingMeasure_def]
        refine le_iInf₂ fun u hu ↦ ?_
        let u' : ℕ → Set (EuclideanSpace ℝ (Fin 1)) := fun n ↦ u n ∩ B₀
        have hu' : B₀ ⊆ ⋃ n, u' n := fun x hx ↦
          let ⟨n, hn⟩ := mem_iUnion.mp (hu hx); mem_iUnion.mpr ⟨n, hn, hx⟩
        calc c⁻¹ * mixedPackingMeasure μ ν₀ rvec t B₀
            ≤ c⁻¹ * ∑' n, mixedPackingPre μ ν₀ rvec t (u' n) := by
              rw [mixedPackingMeasure_def]
              exact mul_le_mul' le_rfl (iInf₂_le u' hu')
          _ = ∑' n, c⁻¹ * mixedPackingPre μ ν₀ rvec t (u' n) := ENNReal.tsum_mul_left.symm
          _ = ∑' n, mixedPackingPre Fin.elim0 ν₀ 0 (σ + t) (u' n) :=
              tsum_congr fun n ↦ by
                rw [hPPre_eq t (u' n) inter_subset_right, ← mul_assoc,
                  ENNReal.inv_mul_cancel hc0 hctop, one_mul]
          _ ≤ ∑' n, mixedPackingPre Fin.elim0 ν₀ 0 (σ + t) (u n) :=
              tsum_le_tsum fun n ↦ mixedPackingPre_mono _ _ _ _ inter_subset_left
      simpa only [← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul] using
        mul_le_mul' (le_refl c) hinv
    · rw [mixedPackingMeasure_def]
      refine le_iInf₂ fun u hu ↦ ?_
      let u' : ℕ → Set (EuclideanSpace ℝ (Fin 1)) := fun n ↦ u n ∩ B₀
      have hu' : B₀ ⊆ ⋃ n, u' n := fun x hx ↦
        let ⟨n, hn⟩ := mem_iUnion.mp (hu hx); mem_iUnion.mpr ⟨n, hn, hx⟩
      calc c * mixedPackingMeasure Fin.elim0 ν₀ 0 (σ + t) B₀
          ≤ c * ∑' n, mixedPackingPre Fin.elim0 ν₀ 0 (σ + t) (u' n) := by
            rw [mixedPackingMeasure_def]
            exact mul_le_mul' le_rfl (iInf₂_le u' hu')
        _ = ∑' n, c * mixedPackingPre Fin.elim0 ν₀ 0 (σ + t) (u' n) := ENNReal.tsum_mul_left.symm
        _ = ∑' n, mixedPackingPre μ ν₀ rvec t (u' n) :=
            tsum_congr fun n ↦ (hPPre_eq t (u' n) inter_subset_right).symm
        _ ≤ ∑' n, mixedPackingPre μ ν₀ rvec t (u n) :=
            tsum_le_tsum fun n ↦ mixedPackingPre_mono _ _ _ _ inter_subset_left
  have hshift : ((1 - rvec.ofLp 0 - rvec.ofLp 1 : ℝ) : EReal) = ((1 - σ : ℝ) : EReal) := by
    congr 1; dsimp [σ]; ring
  have hnuH : nuHausdorffDim ν₀ B₀ = 1 := hsup ▸ nuHausdorffDim_support ν₀ hqa
  have hnuP : nuPackingDim ν₀ B₀ = 1 := hsup ▸ nuPackingDim_support ν₀ hqa
  have hnuPP : nuPackingPreDim ν₀ B₀ = 1 := hsup ▸ nuPackingPreDim_support ν₀ hqa
  refine ⟨?_, ?_, ?_⟩
  · rw [hshift]; refine (eq_mixedHausdorffDim_of_cutoff μ ν₀ rvec (fun t ht ↦ ?_)
        fun t ht ↦ ?_).symm
    · rw [hH_eq, mixedHausdorffMeasure_eq_top_of_lt_mixedHausdorffDim Fin.elim0 ν₀ 0 hqa
        (by rw [← nuHausdorffDim_def, hnuH, ← EReal.coe_one, EReal.coe_lt_coe_iff]
            linarith [EReal.coe_lt_coe_iff.mp ht]), ENNReal.mul_top hc0]
    · rw [hH_eq, mixedHausdorffMeasure_eq_zero_of_mixedHausdorffDim_lt Fin.elim0 ν₀ 0 hqa
        (by rw [← nuHausdorffDim_def, hnuH, ← EReal.coe_one, EReal.coe_lt_coe_iff]
            linarith [EReal.coe_lt_coe_iff.mp ht]), mul_zero]
  · rw [hshift]; refine (eq_mixedPackingDim_of_cutoff μ ν₀ rvec (fun t ht ↦ ?_)
        fun t ht ↦ ?_).symm
    · rw [hPMeas_eq, mixedPackingMeasure_eq_top_of_lt_mixedPackingDim Fin.elim0 ν₀ 0 hqa
        (by rw [← nuPackingDim_def, hnuP, ← EReal.coe_one, EReal.coe_lt_coe_iff]
            linarith [EReal.coe_lt_coe_iff.mp ht]), ENNReal.mul_top hc0]
    · rw [hPMeas_eq, mixedPackingMeasure_eq_zero_of_mixedPackingDim_lt Fin.elim0 ν₀ 0 hqa
        (by rw [← nuPackingDim_def, hnuP, ← EReal.coe_one, EReal.coe_lt_coe_iff]
            linarith [EReal.coe_lt_coe_iff.mp ht]), mul_zero]
  · rw [hshift]; refine (eq_mixedPackingPreDim_of_cutoff μ ν₀ rvec (fun t ht ↦ ?_)
        fun t ht ↦ ?_).symm
    · rw [hPPre_eq t B₀ Subset.rfl,
        mixedPackingPre_eq_top_of_lt_mixedPackingPreDim Fin.elim0 ν₀ 0 hqa
          (by rw [← nuPackingPreDim_def, hnuPP, ← EReal.coe_one, EReal.coe_lt_coe_iff]
              linarith [EReal.coe_lt_coe_iff.mp ht]), ENNReal.mul_top hc0]
    · rw [hPPre_eq t B₀ Subset.rfl,
        mixedPackingPre_eq_zero_of_mixedPackingPreDim_lt Fin.elim0 ν₀ 0 hqa
          (by rw [← nuPackingPreDim_def, hnuPP, ← EReal.coe_one, EReal.coe_lt_coe_iff]
              linarith [EReal.coe_lt_coe_iff.mp ht]), mul_zero]

/-! ### Counterexample to Theorem 3.2(c) and Proposition 3.2 on Split Supports -/

section SplitSupportConvexity

private lemma ennreal_eq_top_of_forall_ofReal_le {a : ℝ≥0∞}
    (h : ∀ M : ℝ, 0 < M → ENNReal.ofReal M ≤ a) : a = ⊤ := by
  by_contra hne
  have hM := h (a.toReal + 1) (by positivity)
  conv_rhs at hM => rw [← ENNReal.ofReal_toReal hne]
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hM
  linarith

private lemma zero_le_mixedHausdorffDim_of_forall_neg_top {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α) (q : EuclideanSpace ℝ (Fin k))
    (E : Set (EuclideanSpace ℝ (Fin d)))
    (htop : ∀ t : ℝ, t < 0 → mixedHausdorffMeasure μ ν q t E = ⊤) :
    (0 : EReal) ≤ mixedHausdorffDim μ ν q E := by
  rw [← EReal.coe_zero]
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨t, ht_lt, ht0⟩ := exists_real_btwn_ereal hlt
  have h0 := mixedHausdorffMeasure_eq_zero_of_mixedHausdorffDim_lt μ ν q hν ht_lt
  rw [htop t (EReal.coe_lt_coe_iff.mp ht0)] at h0
  exact ENNReal.top_ne_zero h0

private lemma mixedDims_B1_eq_zero_of_nonpos
    {ν₀ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hν₀ : ν₀ = volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)))
    (μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin 1)))
    (hμ₀ : μ 0 = ν₀)
    (c₁ : EuclideanSpace ℝ (Fin 1)) (hc₁ : c₁ = EuclideanSpace.single 0 (5 / 2 : ℝ))
    (hμ₁ : μ 1 = (1 / 2 : ℝ≥0∞) • ν₀ +
      (1 / 2 : ℝ≥0∞) • volume.restrict (closedBall c₁ (1 / 2)))
    {rvec : EuclideanSpace ℝ (Fin 2)} (hr0 : rvec.ofLp 0 ≤ 0) :
    let B₁ := closedBall c₁ (1 / 2)
    mixedHausdorffDim μ ν₀ rvec B₁ = (0 : EReal) ∧
    mixedPackingDim μ ν₀ rvec B₁ = (0 : EReal) ∧
    mixedPackingPreDim μ ν₀ rvec B₁ = (0 : EReal) := by
  let B₁ := closedBall c₁ (1 / 2)
  let ν₁ := volume.restrict B₁
  have _ : IsProbabilityMeasure ν₀ := hν₀ ▸ isProbabilityMeasure_volume_restrict_closedBall_fin1 0
  have hqa : IsQuasiAhlforsMeasure ν₀ 1 := hν₀ ▸ isQuasiAhlforsMeasure_volume_restrict_closedBall
  have _ : IsProbabilityMeasure ν₁ := isProbabilityMeasure_volume_restrict_closedBall_fin1 c₁
  have hsup₁ : ν₁.support = B₁ := support_volume_restrict_closedBall_fin1 c₁ (by norm_num)
  have hν₀_zero : ∀ x ∈ B₁, ∀ r : ℝ, 0 < r → r < 1 → ν₀ (ball x r) = 0 := fun x hx r _ hr1 ↦ by
    rw [hν₀, Measure.restrict_apply' measurableSet_closedBall,
      (disjoint_ball_closedBall_zero_of_mem_B1 (hc₁ ▸ hx) hr1).inter_eq, measure_empty]
  have hPre_le0 : mixedPackingPreDim μ ν₀ rvec B₁ ≤ (0 : EReal) := by
    refine le_of_not_gt fun hgt ↦ ?_
    obtain ⟨t, h0t, ht_lt⟩ := exists_real_btwn_ereal hgt
    have ht_pos : 0 < t := by rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at h0t; exact h0t
    have haux0 : mixedPackingPreAux μ ν₀ rvec t (1 / 2) B₁ = 0 := by
      refine le_antisymm (iSup₂_le fun S x ↦ iSup₂_le fun r hp ↦ ?_) zero_le
      have hterm0 : ∀ i : ↥S, mixedBallWeight μ ν₀ rvec t (x i) (r i) = 0 := fun i ↦ by
        obtain ⟨hxi, _, h2ri⟩ := hp.1 i.1 i.2
        have hr1 : r i < 1 := by linarith
        rw [mixedBallWeight_def, hν₀_zero (x i) hxi (r i) (hp.1 i.1 i.2).2.1 hr1,
          ENNReal.zero_rpow_of_pos ht_pos, mul_zero]
      simp [hterm0]
    have hpre0 : mixedPackingPre μ ν₀ rvec t B₁ = 0 :=
      nonpos_iff_eq_zero.mp ((mixedPackingPre_le_mixedPackingPreAux μ ν₀ rvec t (by norm_num)
        B₁).trans_eq haux0)
    exact ht_lt.not_ge (sInf_le ⟨t, hpre0, rfl⟩)
  have hHaus_ge0 : (0 : EReal) ≤ mixedHausdorffDim μ ν₀ rvec B₁ := by
    refine zero_le_mixedHausdorffDim_of_forall_neg_top μ ν₀ hqa rvec B₁ fun t ht_neg ↦ ?_
    have hc₁_mem : c₁ ∈ B₁ := Metric.mem_closedBall_self (by norm_num)
    rw [eq_top_iff]
    refine le_trans ?_ (mixedHausdorffMeasure_mono μ ν₀ rvec t (singleton_subset_iff.mpr hc₁_mem))
    refine le_trans ?_ (mixedHausdorffPre_le_mixedHausdorffMeasure μ ν₀ rvec t {c₁})
    refine le_trans ?_ (mixedHausdorffPreAux_le_mixedHausdorffPre μ ν₀ rvec t
      (by norm_num : (0 : ℝ) < 1 / 2) {c₁})
    refine le_iInf₂ fun S x ↦ le_iInf₂ fun r hc ↦ ?_
    obtain ⟨m, hmS, _⟩ := mem_iUnion₂.mp (hc.2 (mem_singleton c₁))
    obtain ⟨hxm, hrm_pos, h2rm⟩ := hc.1 m hmS
    have hxm_eq : x m = c₁ := mem_singleton_iff.mp hxm
    have hrm1 : r m < 1 := by linarith
    have hν₁_pos : 0 < ν₁ (ball c₁ (r m)) :=
      (Measure.mem_support_iff_forall c₁).mp (hsup₁ ▸ hc₁_mem) (ball c₁ (r m))
        (Metric.ball_mem_nhds c₁ hrm_pos)
    have hν₁_top : ν₁ (ball c₁ (r m)) ≠ ⊤ := (prob_le_one.trans_lt ENNReal.one_lt_top).ne
    have hμ1_pos : 0 < μ 1 (ball c₁ (r m)) := by
      rw [hμ₁]; simp only [add_apply, smul_apply, smul_eq_mul]
      exact lt_of_lt_of_le (ENNReal.mul_pos (by norm_num) hν₁_pos.ne') le_add_self
    have hμ1_top : μ 1 (ball c₁ (r m)) ≠ ⊤ := by
      rw [hμ₁]; simp only [add_apply, smul_apply, smul_eq_mul]
      exact (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num)
        (prob_le_one.trans_lt ENNReal.one_lt_top),
        ENNReal.mul_lt_top (by norm_num) hν₁_top.lt_top⟩).ne
    have hμ1_pow_ne : (μ 1 (ball c₁ (r m))) ^ (rvec.ofLp 1) ≠ 0 := fun h0 ↦
      (ENNReal.rpow_eq_zero_iff.mp h0).elim (fun h ↦ hμ1_pos.ne' h.1) (fun h ↦ hμ1_top h.1)
    have hμ0_pow_ne : (μ 0 (ball c₁ (r m))) ^ (rvec.ofLp 0) ≠ 0 := by
      rw [hμ₀, hν₀_zero c₁ hc₁_mem (r m) hrm_pos hrm1]
      rcases eq_or_lt_of_le hr0 with hr0_eq | hr0_neg
      · simp [hr0_eq]
      · rw [ENNReal.zero_rpow_of_neg hr0_neg]; exact ENNReal.top_ne_zero
    have hprod_ne : (∏ j : Fin 2, (μ j (ball c₁ (r m))) ^ (rvec.ofLp j)) ≠ 0 := by
      rw [Fin.prod_univ_two]; exact mul_ne_zero hμ0_pow_ne hμ1_pow_ne
    have hwt_top : mixedBallWeight μ ν₀ rvec t (x m) (r m) = ⊤ := by
      rw [hxm_eq, mixedBallWeight_def, hν₀_zero c₁ hc₁_mem (r m) hrm_pos hrm1,
        ENNReal.zero_rpow_of_neg ht_neg, ENNReal.mul_top hprod_ne]
    exact hwt_top ▸ le_tsum
      (fun j : ↥S ↦ mixedBallWeight μ ν₀ rvec t (x j.1) (r j.1)) ⟨m, hmS⟩
  have hH := le_antisymm
    ((mixedHausdorffDim_le_mixedPackingPreDim μ ν₀ rvec B₁).trans hPre_le0) hHaus_ge0
  have hP := le_antisymm ((mixedPackingDim_le_mixedPackingPreDim μ ν₀ rvec B₁).trans hPre_le0)
    (hHaus_ge0.trans (mixedHausdorffDim_le_mixedPackingDim μ ν₀ rvec B₁))
  have hPP := le_antisymm hPre_le0
    (hHaus_ge0.trans (mixedHausdorffDim_le_mixedPackingPreDim μ ν₀ rvec B₁))
  exact ⟨hH, hP, hPP⟩

/-- Explicit $d = 1, k = 2$ Ahlfors $1$-regular (hence doubling) Borel probability construction on
split intervals $[-1/2, 1/2]$ and $[2, 3]$ refuting both global `ConvexOn` of `mixedPackingDim` and
`mixedPackingPreDim` on $S_\xi = \mathrm{jointSupport}(\mu, \nu_0)$ and the mixed Hausdorff–packing
pseudo-convexity inequality without $E \subseteq \mathrm{commonSupport}(\mu, \nu_0)$. -/
theorem erratum_theorem3_2c_prop3_2_split_support_counterexample :
    let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
    let c₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (5 / 2 : ℝ)
    let ν₁ : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict (closedBall c₁ (1 / 2))
    let μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin 1)) := fun j ↦
      if j = 0 then ν₀ else (1 / 2 : ℝ≥0∞) • ν₀ + (1 / 2 : ℝ≥0∞) • ν₁
    let p : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    let q : EuclideanSpace ℝ (Fin 2) :=
      (-1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) + (3 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)
    let a : ℝ := 1 / 3
    let S : Set (EuclideanSpace ℝ (Fin 1)) := jointSupport μ ν₀
    (∀ j, IsProbabilityMeasure (μ j)) ∧ IsProbabilityMeasure ν₀ ∧
      (∀ j, IsAhlforsMeasure (μ j) 1) ∧ IsAhlforsMeasure ν₀ 1 ∧
      (∀ j, IsDoublingMeasure (μ j)) ∧ IsDoublingMeasure ν₀ ∧
      mixedHausdorffDim μ ν₀ p S = (-1 : EReal) ∧
      mixedPackingDim μ ν₀ p S = (-1 : EReal) ∧
      mixedPackingPreDim μ ν₀ p S = (-1 : EReal) ∧
      mixedHausdorffDim μ ν₀ q S = (0 : EReal) ∧
      mixedPackingDim μ ν₀ q S = (0 : EReal) ∧
      mixedPackingPreDim μ ν₀ q S = (0 : EReal) ∧
      mixedHausdorffDim μ ν₀ (a • p + (1 - a) • q) S = (0 : EReal) ∧
      mixedPackingDim μ ν₀ (a • p + (1 - a) • q) S = (0 : EReal) ∧
      mixedPackingPreDim μ ν₀ (a • p + (1 - a) • q) S = (0 : EReal) ∧
      ¬ ConvexOn ℝ Set.univ (fun r ↦ (mixedPackingDim μ ν₀ r S).toReal) ∧
      ¬ ConvexOn ℝ Set.univ (fun r ↦ (mixedPackingPreDim μ ν₀ r S).toReal) ∧
      a * (mixedPackingDim μ ν₀ p S).toReal +
        (1 - a) * (mixedHausdorffDim μ ν₀ q S).toReal <
        (mixedHausdorffDim μ ν₀ (a • p + (1 - a) • q) S).toReal := by
  let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
  let c₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (5 / 2 : ℝ)
  let ν₁ : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict (closedBall c₁ (1 / 2))
  let μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin 1)) := fun j ↦
    if j = 0 then ν₀ else (1 / 2 : ℝ≥0∞) • ν₀ + (1 / 2 : ℝ≥0∞) • ν₁
  let p : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  let q : EuclideanSpace ℝ (Fin 2) :=
    (-1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) + (3 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)
  let a : ℝ := 1 / 3
  let S : Set (EuclideanSpace ℝ (Fin 1)) := jointSupport μ ν₀
  let B₀ : Set (EuclideanSpace ℝ (Fin 1)) := closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)
  let B₁ : Set (EuclideanSpace ℝ (Fin 1)) := closedBall c₁ (1 / 2)
  have hν₀_prob : IsProbabilityMeasure ν₀ := isProbabilityMeasure_volume_restrict_closedBall_fin1 0
  have hν₁_prob : IsProbabilityMeasure ν₁ := isProbabilityMeasure_volume_restrict_closedBall_fin1 c₁
  have hμ_prob : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ by
    fin_cases j
    · exact hν₀_prob
    · refine ⟨?_⟩
      dsimp [μ]
      simp [ENNReal.inv_two_add_inv_two]
  have hν₀_ahl : IsAhlforsMeasure ν₀ 1 :=
    isAhlforsMeasure_volume_restrict_closedBall_fin1 0 (by norm_num)
  have hν₁_ahl : IsAhlforsMeasure ν₁ 1 :=
    isAhlforsMeasure_volume_restrict_closedBall_fin1 c₁ (by norm_num)
  have hsup₀ : ν₀.support = B₀ := support_volume_restrict_closedBall_fin1 0 (by norm_num)
  have hsup₁ : ν₁.support = B₁ := support_volume_restrict_closedBall_fin1 c₁ (by norm_num)
  have hsupμ1 : (μ 1).support = B₀ ∪ B₁ := by
    dsimp [μ]
    rw [support_add_eq, support_smul_eq _ (by norm_num),
      support_smul_eq _ (by norm_num), hsup₀, hsup₁]
  have hμ_ahl : ∀ j, IsAhlforsMeasure (μ j) 1 := fun j ↦ by
    fin_cases j
    · exact hν₀_ahl
    · obtain ⟨⟨_, M₀, hM₀, δ₀, hδ₀, hup₀⟩, l₀, hl₀, r₀, hr₀, hlow₀⟩ := hν₀_ahl
      obtain ⟨⟨_, M₁, hM₁, δ₁, hδ₁, hup₁⟩, l₁, hl₁, r₁, hr₁, hlow₁⟩ := hν₁_ahl
      have hqa : IsQuasiAhlforsMeasure (μ 1) 1 := by
        refine ⟨zero_lt_one, (M₀ + M₁) / 2, by positivity, min δ₀ δ₁, lt_min hδ₀ hδ₁,
          fun U hU ↦ ?_⟩
        have hU₀ := hup₀ U (hU.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
        have hU₁ := hup₁ U (hU.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
        have hμU : μ 1 U = (1 / 2 : ℝ≥0∞) * ν₀ U + (1 / 2 : ℝ≥0∞) * ν₁ U := by
          dsimp [μ]; simp
        rw [hμU]
        calc (1 / 2 : ℝ≥0∞) * ν₀ U + (1 / 2 : ℝ≥0∞) * ν₁ U
            ≤ (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal M₀ * (Metric.ediam U) ^ (1 : ℝ)) +
                (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal M₁ * (Metric.ediam U) ^ (1 : ℝ)) :=
              add_le_add (mul_le_mul' le_rfl hU₀) (mul_le_mul' le_rfl hU₁)
          _ = ENNReal.ofReal ((M₀ + M₁) / 2) * (Metric.ediam U) ^ (1 : ℝ) := by
              rw [ennreal_half_eq, ← mul_assoc, ← mul_assoc, ← add_mul,
                ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 2; ring
      refine ⟨hqa, min (l₀ / 2) (l₁ / 2), lt_min (half_pos hl₀) (half_pos hl₁),
        min r₀ r₁, lt_min hr₀ hr₁, fun x hx r hr hrr ↦ ?_⟩
      change x ∈ (μ 1).support at hx
      change ENNReal.ofReal (min (l₀ / 2) (l₁ / 2) * r ^ (1 : ℝ)) ≤ (μ 1) (ball x r)
      rw [hsupμ1] at hx
      rcases hx with hx₀ | hx₁
      · have hlow := hlow₀ x (hsup₀ ▸ hx₀) r hr (hrr.trans_le (min_le_left _ _))
        have hle : ENNReal.ofReal (min (l₀ / 2) (l₁ / 2) * r ^ (1 : ℝ)) ≤
            (1 / 2 : ℝ≥0∞) * ν₀ (ball x r) := by
          calc ENNReal.ofReal (min (l₀ / 2) (l₁ / 2) * r ^ (1 : ℝ))
              ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (l₀ * r ^ (1 : ℝ))) := by
                apply ENNReal.ofReal_le_ofReal
                rw [← mul_assoc]
                exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans_eq (by ring))
                  (Real.rpow_nonneg hr.le _)
            _ = (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (l₀ * r ^ (1 : ℝ)) := by
                rw [ENNReal.ofReal_mul (by norm_num), ← ennreal_half_eq]
            _ ≤ (1 / 2 : ℝ≥0∞) * ν₀ (ball x r) := mul_le_mul' le_rfl hlow
        exact hle.trans (by dsimp [μ]; simp)
      · have hlow := hlow₁ x (hsup₁ ▸ hx₁) r hr (hrr.trans_le (min_le_right _ _))
        have hle : ENNReal.ofReal (min (l₀ / 2) (l₁ / 2) * r ^ (1 : ℝ)) ≤
            (1 / 2 : ℝ≥0∞) * ν₁ (ball x r) := by
          calc ENNReal.ofReal (min (l₀ / 2) (l₁ / 2) * r ^ (1 : ℝ))
              ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (l₁ * r ^ (1 : ℝ))) := by
                apply ENNReal.ofReal_le_ofReal
                rw [← mul_assoc]
                exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans_eq (by ring))
                  (Real.rpow_nonneg hr.le _)
            _ = (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (l₁ * r ^ (1 : ℝ)) := by
                rw [ENNReal.ofReal_mul (by norm_num), ← ennreal_half_eq]
            _ ≤ (1 / 2 : ℝ≥0∞) * ν₁ (ball x r) := mul_le_mul' le_rfl hlow
        exact hle.trans (by dsimp [μ]; simp)
  have hS_eq : S = B₀ ∪ B₁ := by
    dsimp [S]
    rw [jointSupport_def, vectorSupport_eq_iUnion]
    ext x
    simp only [mem_union, mem_iUnion, Fin.exists_fin_two, show (μ 0).support = B₀ from hsup₀,
      hsupμ1, hsup₀]
    tauto
  have hμ₀_eq : μ 0 = ν₀ := rfl
  have hμ₁_ex : ∃ ν₁', (∀ x ∈ B₀, ∀ r, 0 < r → r < 1 → ν₁' (ball x r) = 0) ∧
      μ 1 = (1 / 2 : ℝ≥0∞) • ν₀ + (1 / 2 : ℝ≥0∞) • ν₁' :=
    ⟨ν₁, fun x hx r _ hr1 ↦ by
      dsimp [ν₁]
      rw [Measure.restrict_apply' measurableSet_closedBall,
        (disjoint_ball_closedBall_c1_of_mem_B0 hx hr1).inter_eq, measure_empty], rfl⟩
  have hB0_dim : ∀ rvec : EuclideanSpace ℝ (Fin 2),
      mixedHausdorffDim μ ν₀ rvec B₀ = ((1 - rvec.ofLp 0 - rvec.ofLp 1 : ℝ) : EReal) ∧
      mixedPackingDim μ ν₀ rvec B₀ = ((1 - rvec.ofLp 0 - rvec.ofLp 1 : ℝ) : EReal) ∧
      mixedPackingPreDim μ ν₀ rvec B₀ = ((1 - rvec.ofLp 0 - rvec.ofLp 1 : ℝ) : EReal) :=
    fun rvec ↦ mixedDims_B0_eq rfl μ hμ₀_eq hμ₁_ex rvec
  have hr₀_eq : a • p + (1 - a) • q = (2 : ℝ) • EuclideanSpace.single 1 (1 : ℝ) := by
    ext j; fin_cases j <;> simp [a, p, q] <;> norm_num
  have hp_B1 : mixedPackingPreDim μ ν₀ p B₁ = ⊥ := by
    refine (eq_mixedPackingPreDim_of_cutoff μ ν₀ p (fun _ h ↦ (not_lt_bot h).elim)
      fun t _ ↦ ?_).symm
    refine nonpos_iff_eq_zero.mp ((mixedPackingPre_le_mixedPackingPreAux μ ν₀ p t
      (by norm_num : (0 : ℝ) < 1 / 2) B₁).trans (iSup₂_le fun T x ↦ iSup₂_le fun r hp ↦ ?_))
    have hterm0 : ∀ i : ↥T, mixedBallWeight μ ν₀ p t (x i) (r i) = 0 := fun i ↦ by
      obtain ⟨hxi, _, h2ri⟩ := hp.1 i.1 i.2
      have hμ0_zero : μ 0 (ball (x i) (r i)) = 0 := by
        rw [hμ₀_eq]; dsimp [ν₀]
        rw [Measure.restrict_apply' measurableSet_closedBall,
          (disjoint_ball_closedBall_zero_of_mem_B1 hxi (by linarith)).inter_eq, measure_empty]
      have hp0 : p.ofLp 0 = 2 := by simp [p]
      rw [mixedBallWeight_def, Fin.prod_univ_two, hμ0_zero, hp0,
        ENNReal.zero_rpow_of_pos (by norm_num), zero_mul, zero_mul]
    simp [hterm0]
  have hp0_val : p.ofLp 0 = 2 := by simp [p]
  have hp1_val : p.ofLp 1 = 0 := by simp [p]
  have hB0_p : mixedHausdorffDim μ ν₀ p B₀ = (-1 : EReal) ∧
      mixedPackingDim μ ν₀ p B₀ = (-1 : EReal) ∧
      mixedPackingPreDim μ ν₀ p B₀ = (-1 : EReal) := by
    have h := hB0_dim p
    rw [hp0_val, hp1_val, show ((1 - 2 - 0 : ℝ) : EReal) = (-1 : EReal) by norm_num] at h
    exact h
  have hq0_val : q.ofLp 0 = -1 := by simp [q]
  have hq1_val : q.ofLp 1 = 3 := by simp [q]
  have hB0_q : mixedHausdorffDim μ ν₀ q B₀ = (-1 : EReal) ∧
      mixedPackingDim μ ν₀ q B₀ = (-1 : EReal) ∧
      mixedPackingPreDim μ ν₀ q B₀ = (-1 : EReal) := by
    have h := hB0_dim q
    rw [hq0_val, hq1_val, show ((1 - -1 - 3 : ℝ) : EReal) = (-1 : EReal) by norm_num] at h
    exact h
  have hr0_val : (a • p + (1 - a) • q).ofLp 0 = 0 := by rw [hr₀_eq]; simp
  have hr1_val : (a • p + (1 - a) • q).ofLp 1 = 2 := by rw [hr₀_eq]; simp
  have hB0_r : mixedHausdorffDim μ ν₀ (a • p + (1 - a) • q) B₀ = (-1 : EReal) ∧
      mixedPackingDim μ ν₀ (a • p + (1 - a) • q) B₀ = (-1 : EReal) ∧
      mixedPackingPreDim μ ν₀ (a • p + (1 - a) • q) B₀ = (-1 : EReal) := by
    have h := hB0_dim (a • p + (1 - a) • q)
    rw [hr0_val, hr1_val, show ((1 - 0 - 2 : ℝ) : EReal) = (-1 : EReal) by norm_num] at h
    exact h
  have hB1_q := mixedDims_B1_eq_zero_of_nonpos rfl μ hμ₀_eq c₁ rfl rfl
    (by rw [hq0_val]; norm_num)
  have hB1_r := mixedDims_B1_eq_zero_of_nonpos rfl μ hμ₀_eq c₁ rfl rfl (by rw [hr0_val])
  have hp_H : mixedHausdorffDim μ ν₀ p S = (-1 : EReal) := by
    rw [hS_eq, mixedHausdorffDim_union μ ν₀ hν₀_ahl.isQuasiAhlforsMeasure p B₀ B₁, hB0_p.1,
      max_eq_left ((mixedHausdorffDim_le_mixedPackingPreDim μ ν₀ p B₁).trans_eq hp_B1 |>.trans
        bot_le)]
  have hp_P : mixedPackingDim μ ν₀ p S = (-1 : EReal) := by
    rw [hS_eq, mixedPackingDim_union μ ν₀ hν₀_ahl.isQuasiAhlforsMeasure p B₀ B₁, hB0_p.2.1,
      max_eq_left ((mixedPackingDim_le_mixedPackingPreDim μ ν₀ p B₁).trans_eq hp_B1 |>.trans
        bot_le)]
  have hp_PP : mixedPackingPreDim μ ν₀ p S = (-1 : EReal) := by
    rw [hS_eq, mixedPackingPreDim_union μ ν₀ hν₀_ahl.isQuasiAhlforsMeasure p B₀ B₁, hB0_p.2.2,
      hp_B1, max_eq_left bot_le]
  have hm1_lt0 : (-1 : EReal) < (0 : EReal) := by
    rw [show (-1 : EReal) = ((-1 : ℝ) : EReal) by norm_num, ← EReal.coe_zero,
      EReal.coe_lt_coe_iff]
    norm_num
  have hq_H : mixedHausdorffDim μ ν₀ q S = (0 : EReal) := by
    rw [hS_eq, mixedHausdorffDim_union μ ν₀ hν₀_ahl.isQuasiAhlforsMeasure q B₀ B₁, hB0_q.1,
      hB1_q.1, max_eq_right hm1_lt0.le]
  have hq_P : mixedPackingDim μ ν₀ q S = (0 : EReal) := by
    rw [hS_eq, mixedPackingDim_union μ ν₀ hν₀_ahl.isQuasiAhlforsMeasure q B₀ B₁, hB0_q.2.1,
      hB1_q.2.1, max_eq_right hm1_lt0.le]
  have hq_PP : mixedPackingPreDim μ ν₀ q S = (0 : EReal) := by
    rw [hS_eq, mixedPackingPreDim_union μ ν₀ hν₀_ahl.isQuasiAhlforsMeasure q B₀ B₁, hB0_q.2.2,
      hB1_q.2.2, max_eq_right hm1_lt0.le]
  have hr_H : mixedHausdorffDim μ ν₀ (a • p + (1 - a) • q) S = (0 : EReal) := by
    rw [hS_eq, mixedHausdorffDim_union μ ν₀ hν₀_ahl.isQuasiAhlforsMeasure _ B₀ B₁, hB0_r.1,
      hB1_r.1, max_eq_right hm1_lt0.le]
  have hr_P : mixedPackingDim μ ν₀ (a • p + (1 - a) • q) S = (0 : EReal) := by
    rw [hS_eq, mixedPackingDim_union μ ν₀ hν₀_ahl.isQuasiAhlforsMeasure _ B₀ B₁, hB0_r.2.1,
      hB1_r.2.1, max_eq_right hm1_lt0.le]
  have hr_PP : mixedPackingPreDim μ ν₀ (a • p + (1 - a) • q) S = (0 : EReal) := by
    rw [hS_eq, mixedPackingPreDim_union μ ν₀ hν₀_ahl.isQuasiAhlforsMeasure _ B₀ B₁, hB0_r.2.2,
      hB1_r.2.2, max_eq_right hm1_lt0.le]
  have hm1_toReal : (-1 : EReal).toReal = -1 := by
    rw [show (-1 : EReal) = ((-1 : ℝ) : EReal) by norm_num, EReal.toReal_coe]
  have hnot_conv_P : ¬ ConvexOn ℝ Set.univ (fun r ↦ (mixedPackingDim μ ν₀ r S).toReal) := by
    intro hconv
    have hle := hconv.2 (mem_univ p) (mem_univ q) (by norm_num : (0 : ℝ) ≤ a)
      (by norm_num : (0 : ℝ) ≤ 1 - a) (by norm_num : a + (1 - a) = 1)
    dsimp only at hle
    rw [hr_P, hp_P, hq_P, hm1_toReal, EReal.toReal_zero] at hle
    simp only [smul_eq_mul] at hle
    dsimp [a] at hle
    norm_num at hle
  have hnot_conv_PP : ¬ ConvexOn ℝ Set.univ (fun r ↦ (mixedPackingPreDim μ ν₀ r S).toReal) := by
    intro hconv
    have hle := hconv.2 (mem_univ p) (mem_univ q) (by norm_num : (0 : ℝ) ≤ a)
      (by norm_num : (0 : ℝ) ≤ 1 - a) (by norm_num : a + (1 - a) = 1)
    dsimp only at hle
    rw [hr_PP, hp_PP, hq_PP, hm1_toReal, EReal.toReal_zero] at hle
    simp only [smul_eq_mul] at hle
    dsimp [a] at hle
    norm_num at hle
  have hprop3_2_fail : a * (mixedPackingDim μ ν₀ p S).toReal +
      (1 - a) * (mixedHausdorffDim μ ν₀ q S).toReal <
      (mixedHausdorffDim μ ν₀ (a • p + (1 - a) • q) S).toReal := by
    rw [hp_P, hq_H, hr_H, hm1_toReal, EReal.toReal_zero]
    dsimp [a]
    norm_num
  exact ⟨hμ_prob, hν₀_prob, hμ_ahl, hν₀_ahl, fun j ↦ (hμ_ahl j).isDoublingMeasure,
    hν₀_ahl.isDoublingMeasure, hp_H, hp_P, hp_PP, hq_H, hq_P, hq_PP, hr_H, hr_P, hr_PP,
    hnot_conv_P, hnot_conv_PP, hprop3_2_fail⟩

end SplitSupportConvexity

/-! ### Counterexample to Local Doubling Exhaustion Without $\mu \in P_D(\mathbb{R}^d)$ -/

section DoublingExhaustion

/-- Without uniform local ball-doubling of $\mu$, local doubling exhaustion fails even on
`commonSupport`: `superpolyDecayMeasure` is a Borel probability measure whose support contains
$\{0\} \subseteq \mathrm{commonSupport}(\mu, \nu_0)$, yet it fails `IsDoublingOn` on $\{0\}$ and
$0$ lies outside every scale-$5$ ratio sublevel set $E_m$ ($m \ge 1$). -/
theorem erratum_prop3_2_union_em_counterexample :
    let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
    IsProbabilityMeasure superpolyDecayMeasure ∧
      IsAhlforsMeasure ν₀ 1 ∧ IsDoublingMeasure ν₀ ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈
        commonSupport (fun _ : Fin 1 ↦ superpolyDecayMeasure) ν₀ ∧
      ¬ IsDoublingOn superpolyDecayMeasure {(0 : EuclideanSpace ℝ (Fin 1))} ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∉
        ⋃ (m : ℕ) (_ : 1 ≤ m),
          {x ∈ ({(0 : EuclideanSpace ℝ (Fin 1))} : Set (EuclideanSpace ℝ (Fin 1))) |
            ∀ r : ℝ, 0 < r → r < 1 / (m : ℝ) →
              superpolyDecayMeasure (ball x (5 * r)) ≤
                ENNReal.ofReal (m : ℝ) * superpolyDecayMeasure (ball x r)} := by
  let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
  let Z : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (superpolyDecayWeight x) ∂ν₀
  have hZ_eq1 : Z⁻¹ * Z = 1 := by
    have h1 : superpolyDecayMeasure univ = 1 := measure_univ
    rw [superpolyDecayMeasure_def] at h1
    dsimp only at h1
    rwa [smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
  have hZ_ne0 : Z ≠ 0 := by intro h0; simp [h0] at hZ_eq1
  have hZ_netop : Z ≠ ⊤ := by intro htop; simp [htop] at hZ_eq1
  have hratio : ∀ (C r₀ : ℝ), 1 ≤ C → 0 < r₀ → ∃ r : ℝ, 0 < r ∧ r < r₀ ∧
      ENNReal.ofReal C * superpolyDecayMeasure (ball 0 r) <
        superpolyDecayMeasure (ball 0 (5 * r)) := fun C r₀ hC hr₀ ↦ by
    let r : ℝ := min (r₀ / 2) (min (1 / 20) (1 / (2 * C)))
    have hC_pos : 0 < C := zero_lt_one.trans_le hC
    have hr_pos : 0 < r := lt_min (half_pos hr₀) (lt_min (by norm_num) (by positivity))
    have hrr₀ : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
    have hr20 : r ≤ 1 / 20 := (min_le_right _ _).trans (min_le_left _ _)
    have hrC : r ≤ 1 / (2 * C) := (min_le_right _ _).trans (min_le_right _ _)
    have hC_lt_exp : C < Real.exp (1 / (2 * r)) := by
      have h1 : 2 * r * C ≤ 1 := by
        calc 2 * r * C ≤ 2 * (1 / (2 * C)) * C := by gcongr
          _ = 1 := by field_simp [hC_pos.ne']
      have h2 : C ≤ 1 / (2 * r) := (le_div_iff₀' (by positivity)).mpr h1
      linarith [Real.add_one_le_exp (1 / (2 * r))]
    have h_upper : superpolyDecayMeasure (ball (0 : EuclideanSpace ℝ (Fin 1)) r) ≤
        Z⁻¹ * ENNReal.ofReal (2 * r * Real.exp (-1 / r)) := by
      have hw : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) r,
          ENNReal.ofReal (superpolyDecayWeight y) ≤ ENNReal.ofReal (Real.exp (-1 / r)) :=
        fun y hy ↦ ENNReal.ofReal_le_ofReal (by
          rw [superpolyDecayWeight_def]
          split_ifs with h0
          · positivity
          · rw [mem_ball, dist_zero_right] at hy
            rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
            exact one_div_le_one_div_of_le (norm_pos_iff.mpr h0) hy.le)
      have hlint : (∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin 1)) r,
          ENNReal.ofReal (superpolyDecayWeight y) ∂ν₀) ≤
          ENNReal.ofReal (2 * r * Real.exp (-1 / r)) := by
        calc ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin 1)) r,
              ENNReal.ofReal (superpolyDecayWeight y) ∂ν₀
            ≤ ∫⁻ _ in ball (0 : EuclideanSpace ℝ (Fin 1)) r,
                ENNReal.ofReal (Real.exp (-1 / r)) ∂ν₀ :=
              setLIntegral_mono' measurableSet_ball hw
          _ = ENNReal.ofReal (Real.exp (-1 / r)) * ν₀ (ball 0 r) := setLIntegral_const _ _
          _ ≤ ENNReal.ofReal (Real.exp (-1 / r)) * volume (ball (0 : EuclideanSpace ℝ (Fin 1)) r) :=
              mul_le_mul' le_rfl (Measure.restrict_apply_le _ _)
          _ = ENNReal.ofReal (2 * r * Real.exp (-1 / r)) := by
              rw [volume_ball_fin1 0 hr_pos.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
              congr 1; ring
      rw [superpolyDecayMeasure_def]; dsimp only
      rw [smul_apply, smul_eq_mul, withDensity_apply _ measurableSet_ball]
      exact mul_le_mul' le_rfl hlint
    have h_lower : Z⁻¹ * ENNReal.ofReal (2 * r * Real.exp (-1 / (2 * r))) ≤
        superpolyDecayMeasure (ball (0 : EuclideanSpace ℝ (Fin 1)) (5 * r)) := by
      let box_pi : Set (Fin 1 → ℝ) := univ.pi fun _ ↦ Icc (2 * r) (4 * r)
      let A : Set (EuclideanSpace ℝ (Fin 1)) := (@WithLp.ofLp 2 (Fin 1 → ℝ)) ⁻¹' box_pi
      have hA_meas : MeasurableSet A := (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage
        (PiLp.continuous_ofLp 2 _).measurable
      have hA_sub_ball : A ⊆ ball (0 : EuclideanSpace ℝ (Fin 1)) (5 * r) := fun y hy ↦ by
        have hy0 : y.ofLp 0 ∈ Icc (2 * r) (4 * r) := hy 0 (mem_univ 0)
        rw [mem_ball_fin1_iff]
        simp only [PiLp.zero_apply, sub_zero]
        rw [abs_of_nonneg (by linarith [hy0.1])]
        linarith [hy0.2]
      have hA_sub_B0 : A ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) := fun y hy ↦ by
        have hy0 : y.ofLp 0 ∈ Icc (2 * r) (4 * r) := hy 0 (mem_univ 0)
        rw [mem_closedBall_fin1_iff]
        simp only [PiLp.zero_apply, sub_zero]
        rw [abs_of_nonneg (by linarith [hy0.1])]
        linarith [hy0.2, hr20]
      have hA_val : ∀ y ∈ A, ENNReal.ofReal (Real.exp (-1 / (2 * r))) ≤
          ENNReal.ofReal (superpolyDecayWeight y) := fun y hy ↦ by
        have hy0 : y.ofLp 0 ∈ Icc (2 * r) (4 * r) := hy 0 (mem_univ 0)
        have hnorm : ‖y‖ = |y.ofLp 0| := by
          rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
        have hy_ne0 : y ≠ 0 := fun h0 ↦ by subst h0; simp at hy0; linarith [hy0.1]
        have h2r_le : 2 * r ≤ ‖y‖ := by
          rw [hnorm, abs_of_nonneg (by linarith [hy0.1])]; exact hy0.1
        refine ENNReal.ofReal_le_ofReal ?_
        rw [superpolyDecayWeight_def, ite_eq_right hy_ne0, Real.exp_le_exp, neg_div, neg_div,
          neg_le_neg_iff]
        exact one_div_le_one_div_of_le (by positivity) h2r_le
      have hν_A : ν₀ A = ENNReal.ofReal (2 * r) := by
        have hvol : volume A = ENNReal.ofReal (2 * r) := by
          rw [(PiLp.volume_preserving_ofLp (Fin 1)).measure_preimage
              (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
          simp only [Fin.prod_univ_one, Real.volume_Icc]
          congr 1; ring
        dsimp [ν₀]
        rw [Measure.restrict_apply hA_meas, inter_eq_self_of_subset_left hA_sub_B0, hvol]
      have hlint_ge : ENNReal.ofReal (2 * r * Real.exp (-1 / (2 * r))) ≤
          ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin 1)) (5 * r),
            ENNReal.ofReal (superpolyDecayWeight y) ∂ν₀ := by
        calc ENNReal.ofReal (2 * r * Real.exp (-1 / (2 * r)))
            = ENNReal.ofReal (Real.exp (-1 / (2 * r))) * ν₀ A := by
              rw [hν_A, ← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; ring
          _ = ∫⁻ _ in A, ENNReal.ofReal (Real.exp (-1 / (2 * r))) ∂ν₀ :=
              (setLIntegral_const A _).symm
          _ ≤ ∫⁻ y in A, ENNReal.ofReal (superpolyDecayWeight y) ∂ν₀ :=
              setLIntegral_mono' hA_meas hA_val
          _ ≤ ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin 1)) (5 * r),
                ENNReal.ofReal (superpolyDecayWeight y) ∂ν₀ :=
              lintegral_mono_set hA_sub_ball
      rw [superpolyDecayMeasure_def]; dsimp only
      rw [smul_apply, smul_eq_mul, withDensity_apply _ measurableSet_ball]
      exact mul_le_mul' le_rfl hlint_ge
    have hprod_lt : C * (2 * r * Real.exp (-1 / r)) < 2 * r * Real.exp (-1 / (2 * r)) := by
      have hexp_eq : Real.exp (1 / (2 * r)) * (2 * r * Real.exp (-1 / r)) =
          2 * r * Real.exp (-1 / (2 * r)) := by
        rw [show Real.exp (1 / (2 * r)) * (2 * r * Real.exp (-1 / r)) =
            2 * r * (Real.exp (1 / (2 * r)) * Real.exp (-1 / r)) by ring,
          ← Real.exp_add]
        congr 2; field_simp [hr_pos.ne']; ring
      rw [← hexp_eq]
      exact mul_lt_mul_of_pos_right hC_lt_exp (mul_pos (by positivity) (Real.exp_pos _))
    refine ⟨r, hr_pos, hrr₀, ?_⟩
    calc ENNReal.ofReal C * superpolyDecayMeasure (ball 0 r)
        ≤ ENNReal.ofReal C * (Z⁻¹ * ENNReal.ofReal (2 * r * Real.exp (-1 / r))) :=
          mul_le_mul' le_rfl h_upper
      _ = Z⁻¹ * ENNReal.ofReal (C * (2 * r * Real.exp (-1 / r))) := by
          rw [← mul_assoc, mul_comm (ENNReal.ofReal C) Z⁻¹, mul_assoc,
            ← ENNReal.ofReal_mul hC_pos.le]
      _ < Z⁻¹ * ENNReal.ofReal (2 * r * Real.exp (-1 / (2 * r))) :=
          ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr hZ_netop)
            (ENNReal.inv_ne_top.mpr hZ_ne0)
            ((ENNReal.ofReal_lt_ofReal_iff (mul_pos (by positivity) (Real.exp_pos _))).mpr hprod_lt)
      _ ≤ superpolyDecayMeasure (ball 0 (5 * r)) := h_lower
  have h0_common : (0 : EuclideanSpace ℝ (Fin 1)) ∈
      commonSupport (fun _ : Fin 1 ↦ superpolyDecayMeasure) ν₀ := by
    have h0_ν : (0 : EuclideanSpace ℝ (Fin 1)) ∈ ν₀.support := by
      rw [show ν₀.support = closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) from
        support_volume_restrict_closedBall_fin1 0 (by norm_num)]
      exact Metric.mem_closedBall_self (by norm_num)
    rw [mem_commonSupport_iff]
    exact ⟨fun _ ↦ superpolyDecayMeasure_atomless_and_support.1 ▸ h0_ν, h0_ν⟩
  have hnot_dbl : ¬ IsDoublingOn superpolyDecayMeasure {(0 : EuclideanSpace ℝ (Fin 1))} := by
    intro hdbl
    obtain ⟨C, hC, r₀, hr₀, hball⟩ := hdbl 0 (mem_singleton 0)
    obtain ⟨r, hr, hrr₀, hlt⟩ := hratio C r₀ hC hr₀
    exact hlt.not_ge (hball r hr hrr₀)
  have hnot_union : (0 : EuclideanSpace ℝ (Fin 1)) ∉
      ⋃ (m : ℕ) (_ : 1 ≤ m),
        {x ∈ ({(0 : EuclideanSpace ℝ (Fin 1))} : Set (EuclideanSpace ℝ (Fin 1))) |
          ∀ r : ℝ, 0 < r → r < 1 / (m : ℝ) →
            superpolyDecayMeasure (ball x (5 * r)) ≤
              ENNReal.ofReal (m : ℝ) * superpolyDecayMeasure (ball x r)} := by
    simp only [mem_iUnion, mem_singleton_iff]
    rintro ⟨m, hm1, _, hm_ball⟩
    have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    obtain ⟨r, hr, hrm, hlt⟩ := hratio m (1 / (m : ℝ)) hm_ge1 (by positivity)
    exact hlt.not_ge (hm_ball r hr hrm)
  exact ⟨instIsProbabilityMeasureSuperpolyDecayMeasure,
    isAhlforsMeasure_volume_restrict_closedBall,
    isDoublingMeasure_volume_restrict_closedBall, h0_common, hnot_dbl, hnot_union⟩

end DoublingExhaustion

/-! ### Counterexample to Theorem 5.1 When $S_\mu \not\subseteq S_\nu$ -/

section MultifractalFormalismDisjoint

/-- Disjoint-support counterexample to the mixed multifractal formalism when
$S_\mu \not\subseteq S_\nu$: for $d = 1, k = 1$ with Ahlfors $1$-regular Borel probability measures
$\mu_0$ on $[2, 3]$ and $\nu_0$ on $[-1/2, 1/2]$, at $q = 1/2$ the spectrum $B_\xi$ vanishes
locally near $q$ (so $-\nabla B_\xi(q) = 0$), $\mathcal{H}_\xi^{q, B_\xi(q)}(S_\xi) = \infty$, and
$B_\xi^*(0) = 0$, whereas $E_\xi(0) = \emptyset$ and
$\dim_{\nu_0}(E_\xi(0)) = \mathrm{Dim}_{\nu_0}(E_\xi(0)) = \bot \ne 0$. -/
theorem erratum_theorem5_1_counterexample :
    let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
    let c₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (5 / 2 : ℝ)
    let μ : Fin 1 → Measure (EuclideanSpace ℝ (Fin 1)) :=
      fun _ ↦ volume.restrict (closedBall c₁ (1 / 2))
    let q : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    let S : Set (EuclideanSpace ℝ (Fin 1)) := jointSupport μ ν₀
    IsProbabilityMeasure (μ 0) ∧ IsProbabilityMeasure ν₀ ∧
      IsAhlforsMeasure (μ 0) 1 ∧ IsAhlforsMeasure ν₀ 1 ∧
      IsDoublingMeasure (μ 0) ∧ IsDoublingMeasure ν₀ ∧
      IsCompact S ∧ (∀ j, IsCompact (μ j).support) ∧ IsCompact ν₀.support ∧
      0 < mixedHausdorffMeasure μ ν₀ q (mixedPackingDim μ ν₀ q S).toReal S ∧
      mixedPackingDim μ ν₀ q S < 1 ∧
      (∀ᶠ p in 𝓝 q, mixedPackingDim μ ν₀ p S = (0 : EReal)) ∧
      DifferentiableAt ℝ (fun p ↦ (mixedPackingDim μ ν₀ p S).toReal) q ∧
      -gradient (fun p ↦ (mixedPackingDim μ ν₀ p S).toReal) q = 0 ∧
      mixedHausdorffMeasure μ ν₀ q (mixedPackingDim μ ν₀ q S).toReal S = ⊤ ∧
      legendreConj (fun p ↦ mixedPackingDim μ ν₀ p S)
        (-gradient (fun p ↦ (mixedPackingDim μ ν₀ p S).toReal) q) = (0 : EReal) ∧
      exactLevelSet μ ν₀ (-gradient (fun p ↦ (mixedPackingDim μ ν₀ p S).toReal) q) = ∅ ∧
      nuHausdorffDim ν₀
        (exactLevelSet μ ν₀ (-gradient (fun p ↦ (mixedPackingDim μ ν₀ p S).toReal) q)) = ⊥ ∧
      nuPackingDim ν₀
        (exactLevelSet μ ν₀ (-gradient (fun p ↦ (mixedPackingDim μ ν₀ p S).toReal) q)) = ⊥ ∧
      nuHausdorffDim ν₀
        (exactLevelSet μ ν₀ (-gradient (fun p ↦ (mixedPackingDim μ ν₀ p S).toReal) q)) ≠
        legendreConj (fun p ↦ mixedPackingDim μ ν₀ p S)
          (-gradient (fun p ↦ (mixedPackingDim μ ν₀ p S).toReal) q) ∧
      nuPackingDim ν₀
        (exactLevelSet μ ν₀ (-gradient (fun p ↦ (mixedPackingDim μ ν₀ p S).toReal) q)) ≠
        legendreConj (fun p ↦ mixedPackingDim μ ν₀ p S)
          (-gradient (fun p ↦ (mixedPackingDim μ ν₀ p S).toReal) q) := by
  let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
  let c₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (5 / 2 : ℝ)
  let μ : Fin 1 → Measure (EuclideanSpace ℝ (Fin 1)) :=
    fun _ ↦ volume.restrict (closedBall c₁ (1 / 2))
  let q : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  let S : Set (EuclideanSpace ℝ (Fin 1)) := jointSupport μ ν₀
  let B₀ : Set (EuclideanSpace ℝ (Fin 1)) := closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)
  let B₁ : Set (EuclideanSpace ℝ (Fin 1)) := closedBall c₁ (1 / 2)
  have hμ_prob : IsProbabilityMeasure (μ 0) :=
    isProbabilityMeasure_volume_restrict_closedBall_fin1 c₁
  have hν_prob : IsProbabilityMeasure ν₀ :=
    isProbabilityMeasure_volume_restrict_closedBall_fin1 0
  have hμ_ahl : IsAhlforsMeasure (μ 0) 1 :=
    isAhlforsMeasure_volume_restrict_closedBall_fin1 c₁ (by norm_num)
  have hν_ahl : IsAhlforsMeasure ν₀ 1 :=
    isAhlforsMeasure_volume_restrict_closedBall_fin1 0 (by norm_num)
  have hμ_dbl : IsDoublingMeasure (μ 0) := hμ_ahl.isDoublingMeasure
  have hν_dbl : IsDoublingMeasure ν₀ := hν_ahl.isDoublingMeasure
  have hqa : IsQuasiAhlforsMeasure ν₀ 1 := hν_ahl.isQuasiAhlforsMeasure
  have hsup_ν : ν₀.support = B₀ := support_volume_restrict_closedBall_fin1 0 (by norm_num)
  have hsup_μ : (μ 0).support = B₁ := support_volume_restrict_closedBall_fin1 c₁ (by norm_num)
  have hcomp_ν : IsCompact ν₀.support := hsup_ν ▸ isCompact_closedBall 0 (1 / 2)
  have hcomp_μ : ∀ j : Fin 1, IsCompact (μ j).support := fun j ↦ by
    fin_cases j
    exact hsup_μ ▸ isCompact_closedBall c₁ (1 / 2)
  have hS_eq : S = B₀ ∪ B₁ := by
    dsimp [S]
    rw [jointSupport_def, vectorSupport_eq_iUnion]
    ext x
    simp only [mem_union, mem_iUnion, Fin.exists_fin_one, hsup_μ, hsup_ν]
    exact or_comm
  have hcomp_S : IsCompact S :=
    hS_eq ▸ (isCompact_closedBall 0 (1 / 2)).union (isCompact_closedBall c₁ (1 / 2))
  have hDim_pos : ∀ p : EuclideanSpace ℝ (Fin 1), 0 < p.ofLp 0 →
      mixedPackingDim μ ν₀ p S = (0 : EReal) := fun p hp ↦ by
    have hB0_bot : mixedPackingDim μ ν₀ p B₀ = ⊥ := by
      refine le_bot_iff.mp ((mixedPackingDim_le_mixedPackingPreDim μ ν₀ p B₀).trans_eq ?_)
      refine (eq_mixedPackingPreDim_of_cutoff μ ν₀ p (fun _ h ↦ (not_lt_bot h).elim)
        fun t _ ↦ ?_).symm
      refine nonpos_iff_eq_zero.mp ((mixedPackingPre_le_mixedPackingPreAux μ ν₀ p t
        (by norm_num : (0 : ℝ) < 1 / 2) B₀).trans (iSup₂_le fun T x ↦ iSup₂_le fun r hpck ↦ ?_))
      have hterm0 : ∀ i : ↥T, mixedBallWeight μ ν₀ p t (x i) (r i) = 0 := fun i ↦ by
        obtain ⟨hxi, _, h2ri⟩ := hpck.1 i.1 i.2
        have hμ_zero : μ 0 (ball (x i) (r i)) = 0 := by
          dsimp [μ]
          rw [Measure.restrict_apply' measurableSet_closedBall,
            (disjoint_ball_closedBall_c1_of_mem_B0 hxi (by linarith)).inter_eq, measure_empty]
        rw [mixedBallWeight_def, Fin.prod_univ_one, hμ_zero, ENNReal.zero_rpow_of_pos hp,
          zero_mul]
      simp [hterm0]
    have hB1_le0 : mixedPackingDim μ ν₀ p B₁ ≤ (0 : EReal) := by
      refine (mixedPackingDim_le_mixedPackingPreDim μ ν₀ p B₁).trans ?_
      refine le_of_not_gt fun hgt ↦ ?_
      obtain ⟨t, h0t, ht_lt⟩ := exists_real_btwn_ereal hgt
      have ht_pos : 0 < t := by rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at h0t; exact h0t
      have haux0 : mixedPackingPreAux μ ν₀ p t (1 / 2) B₁ = 0 := by
        refine le_antisymm (iSup₂_le fun T x ↦ iSup₂_le fun r hpck ↦ ?_) zero_le
        have hterm0 : ∀ i : ↥T, mixedBallWeight μ ν₀ p t (x i) (r i) = 0 := fun i ↦ by
          obtain ⟨hxi, _, h2ri⟩ := hpck.1 i.1 i.2
          have hν_zero : ν₀ (ball (x i) (r i)) = 0 := by
            dsimp [ν₀]
            rw [Measure.restrict_apply' measurableSet_closedBall,
              (disjoint_ball_closedBall_zero_of_mem_B1 hxi (by linarith)).inter_eq, measure_empty]
          rw [mixedBallWeight_def, hν_zero, ENNReal.zero_rpow_of_pos ht_pos, mul_zero]
        simp [hterm0]
      exact ht_lt.not_ge (sInf_le ⟨t, nonpos_iff_eq_zero.mp
        ((mixedPackingPre_le_mixedPackingPreAux μ ν₀ p t (by norm_num) B₁).trans_eq haux0), rfl⟩)
    have hB1_ge0 : (0 : EReal) ≤ mixedPackingDim μ ν₀ p B₁ := by
      refine le_trans ?_ (mixedHausdorffDim_le_mixedPackingDim μ ν₀ p B₁)
      refine zero_le_mixedHausdorffDim_of_forall_neg_top μ ν₀ hqa p B₁ fun t ht_neg ↦ ?_
      have hc₁_mem : c₁ ∈ B₁ := Metric.mem_closedBall_self (by norm_num)
      rw [eq_top_iff]
      refine le_trans ?_ (mixedHausdorffMeasure_mono μ ν₀ p t (singleton_subset_iff.mpr hc₁_mem))
      refine le_trans ?_ (mixedHausdorffPre_le_mixedHausdorffMeasure μ ν₀ p t {c₁})
      refine le_trans ?_
        (mixedHausdorffPreAux_le_mixedHausdorffPre μ ν₀ p t (by norm_num : (0 : ℝ) < 1 / 2) {c₁})
      refine le_iInf₂ fun T x ↦ le_iInf₂ fun r hc ↦ ?_
      obtain ⟨m, hmT, _⟩ := mem_iUnion₂.mp (hc.2 (mem_singleton c₁))
      obtain ⟨hxm, hrm_pos, h2rm⟩ := hc.1 m hmT
      have hxm_eq : x m = c₁ := mem_singleton_iff.mp hxm
      have hμ_pos : 0 < μ 0 (ball c₁ (r m)) :=
        (Measure.mem_support_iff_forall c₁).mp (hsup_μ ▸ hc₁_mem) (ball c₁ (r m))
          (Metric.ball_mem_nhds c₁ hrm_pos)
      have hμ_top : μ 0 (ball c₁ (r m)) ≠ ⊤ := (prob_le_one.trans_lt ENNReal.one_lt_top).ne
      have hμ_pow_ne : (μ 0 (ball c₁ (r m))) ^ (p.ofLp 0) ≠ 0 := fun h0 ↦
        (ENNReal.rpow_eq_zero_iff.mp h0).elim (fun h ↦ hμ_pos.ne' h.1) (fun h ↦ hμ_top h.1)
      have hν_zero : ν₀ (ball c₁ (r m)) = 0 := by
        dsimp [ν₀]
        rw [Measure.restrict_apply' measurableSet_closedBall,
          (disjoint_ball_closedBall_zero_of_mem_B1 hc₁_mem (by linarith)).inter_eq, measure_empty]
      have hwt_top : mixedBallWeight μ ν₀ p t (x m) (r m) = ⊤ := by
        rw [hxm_eq, mixedBallWeight_def, Fin.prod_univ_one, hν_zero,
          ENNReal.zero_rpow_of_neg ht_neg, ENNReal.mul_top hμ_pow_ne]
      exact hwt_top ▸ le_tsum
        (fun j : ↥T ↦ mixedBallWeight μ ν₀ p t (x j.1) (r j.1)) ⟨m, hmT⟩
    have hB1_eq0 : mixedPackingDim μ ν₀ p B₁ = (0 : EReal) := le_antisymm hB1_le0 hB1_ge0
    rw [hS_eq, mixedPackingDim_union μ ν₀ hqa p B₀ B₁, hB0_bot, hB1_eq0, max_eq_right bot_le]
  have hev : ∀ᶠ p in 𝓝 q, mixedPackingDim μ ν₀ p S = (0 : EReal) := by
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {p | 0 < p.ofLp 0}
    have hU_open : IsOpen U :=
      isOpen_Ioi.preimage ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))
    have hq_mem : q ∈ U := by change 0 < q.ofLp 0; simp [q]
    exact Filter.eventually_of_mem (hU_open.mem_nhds hq_mem) fun p hp ↦ hDim_pos p hp
  have hev_real : (fun p ↦ (mixedPackingDim μ ν₀ p S).toReal) =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) :=
    hev.mono fun p hp ↦ by simp [hp]
  have hgrad : HasGradientAt (fun p ↦ (mixedPackingDim μ ν₀ p S).toReal) 0 q :=
    (hasGradientAt_const q (0 : ℝ)).congr_of_eventuallyEq hev_real
  have hdiff : DifferentiableAt ℝ (fun p ↦ (mixedPackingDim μ ν₀ p S).toReal) q :=
    hgrad.differentiableAt
  have hneg_grad : -gradient (fun p ↦ (mixedPackingDim μ ν₀ p S).toReal) q = 0 := by
    rw [hgrad.gradient, neg_zero]
  have hq_dim : mixedPackingDim μ ν₀ q S = (0 : EReal) := hDim_pos q (by simp [q])
  have hq_lt1 : mixedPackingDim μ ν₀ q S < 1 := hq_dim ▸ zero_lt_one
  have hmeas_top : mixedHausdorffMeasure μ ν₀ q (mixedPackingDim μ ν₀ q S).toReal S = ⊤ := by
    rw [hq_dim, EReal.toReal_zero, eq_top_iff]
    refine le_trans ?_ (mixedHausdorffMeasure_mono μ ν₀ q 0 (hS_eq ▸ subset_union_right : B₁ ⊆ S))
    refine le_trans ?_ (mixedHausdorffPre_le_mixedHausdorffMeasure μ ν₀ q 0 B₁)
    rw [← eq_top_iff]
    refine ennreal_eq_top_of_forall_ofReal_le fun M hM ↦ ?_
    let ε : ℝ := 1 / (M + 1) ^ 2
    have hε : 0 < ε := by positivity
    refine le_trans ?_ (mixedHausdorffPreAux_le_mixedHausdorffPre μ ν₀ q 0 hε B₁)
    refine le_iInf₂ fun T x ↦ le_iInf₂ fun r hc ↦ ?_
    have : Countable ↥T := T.to_countable
    have hcov : B₁ ⊆ ⋃ i : ↥T, ball (x i.1) (r i.1) := fun z hz ↦
      let ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hc.2 hz); mem_iUnion.mpr ⟨⟨i, hi⟩, hzi⟩
    have hμB₁ : μ 0 B₁ = 1 := by
      dsimp [μ, B₁]
      rw [Measure.restrict_apply' measurableSet_closedBall, inter_self,
        volume_closedBall_fin1 c₁ (by norm_num)]
      norm_num
    have hsum_ge1 : (1 : ℝ≥0∞) ≤ ∑' i : ↥T, μ 0 (ball (x i.1) (r i.1)) :=
      hμB₁.symm.le.trans ((measure_mono hcov).trans (measure_iUnion_le _))
    have hterm_le : ∀ i : ↥T, μ 0 (ball (x i.1) (r i.1)) ≤
        ENNReal.ofReal (1 / (M + 1)) * mixedBallWeight μ ν₀ q 0 (x i.1) (r i.1) := fun i ↦ by
      obtain ⟨_, hri_pos, h2ri⟩ := hc.1 i.1 i.2
      have hμ_le_ε : μ 0 (ball (x i.1) (r i.1)) ≤ ENNReal.ofReal ε := by
        calc μ 0 (ball (x i.1) (r i.1))
            ≤ volume (ball (x i.1) (r i.1)) := Measure.restrict_apply_le _ _
          _ = ENNReal.ofReal (2 * r i.1) := volume_ball_fin1 _ hri_pos.le
          _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal h2ri.le
      have hε_sqrt : (ENNReal.ofReal ε) ^ (1 / 2 : ℝ) = ENNReal.ofReal (1 / (M + 1)) := by
        have hε_eq : ε = (1 / (M + 1)) ^ 2 := by dsimp [ε]; rw [one_div_pow]
        rw [hε_eq, ENNReal.ofReal_rpow_of_pos (by positivity),
          ← Real.rpow_natCast (1 / (M + 1)) 2, ← Real.rpow_mul (by positivity)]
        norm_num
      have hwt_eq : mixedBallWeight μ ν₀ q 0 (x i.1) (r i.1) =
          (μ 0 (ball (x i.1) (r i.1))) ^ (1 / 2 : ℝ) := by
        rw [mixedBallWeight_def, Fin.prod_univ_one, ENNReal.rpow_zero, mul_one]
        simp [q]
      rw [hwt_eq]
      calc μ 0 (ball (x i.1) (r i.1))
          = (μ 0 (ball (x i.1) (r i.1))) ^ ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by norm_num
        _ = (μ 0 (ball (x i.1) (r i.1))) ^ (1 / 2 : ℝ) *
              (μ 0 (ball (x i.1) (r i.1))) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)
        _ ≤ (ENNReal.ofReal ε) ^ (1 / 2 : ℝ) *
              (μ 0 (ball (x i.1) (r i.1))) ^ (1 / 2 : ℝ) :=
            mul_le_mul' (ENNReal.rpow_le_rpow hμ_le_ε (by norm_num)) le_rfl
        _ = ENNReal.ofReal (1 / (M + 1)) * (μ 0 (ball (x i.1) (r i.1))) ^ (1 / 2 : ℝ) := by
            rw [hε_sqrt]
    have hmul_sum : (1 : ℝ≥0∞) ≤
        ENNReal.ofReal (1 / (M + 1)) * ∑' i : ↥T, mixedBallWeight μ ν₀ q 0 (x i.1) (r i.1) := by
      rw [← ENNReal.tsum_mul_left]
      exact hsum_ge1.trans (tsum_le_tsum hterm_le)
    calc ENNReal.ofReal M
        ≤ ENNReal.ofReal (M + 1) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal (M + 1) * 1 := (mul_one _).symm
      _ ≤ ENNReal.ofReal (M + 1) * (ENNReal.ofReal (1 / (M + 1)) *
            ∑' i : ↥T, mixedBallWeight μ ν₀ q 0 (x i.1) (r i.1)) :=
          mul_le_mul' le_rfl hmul_sum
      _ = ∑' i : ↥T, mixedBallWeight μ ν₀ q 0 (x i.1) (r i.1) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            mul_one_div_cancel (by positivity : M + 1 ≠ 0), ENNReal.ofReal_one, one_mul]
  have hmeas_pos : 0 < mixedHausdorffMeasure μ ν₀ q (mixedPackingDim μ ν₀ q S).toReal S :=
    hmeas_top ▸ ENNReal.zero_lt_top
  have hleg : legendreConj (fun p ↦ mixedPackingDim μ ν₀ p S)
      (-gradient (fun p ↦ (mixedPackingDim μ ν₀ p S).toReal) q) = (0 : EReal) := by
    rw [hneg_grad, legendreConj_def]
    refine le_antisymm ?_ (le_iInf fun p ↦ ?_)
    · refine (iInf_le (fun p ↦ ((inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) p : ℝ) : EReal) +
          mixedPackingDim μ ν₀ p S) q).trans_eq ?_
      simp [hq_dim]
    · simp only [inner_zero_left, EReal.coe_zero, zero_add]
      rcases lt_or_ge 0 (p.ofLp 0) with hp | hp
      · rw [hDim_pos p hp]
      · exact (zero_le_mixedHausdorffDim_of_le_single μ ν₀ hqa
          ⟨0, fun j ↦ by fin_cases j; simp; linarith⟩).trans
          (mixedHausdorffDim_le_mixedPackingDim μ ν₀ p S)
  have hlevel_empty :
      exactLevelSet μ ν₀ (-gradient (fun p ↦ (mixedPackingDim μ ν₀ p S).toReal) q) = ∅ := by
    rw [exactLevelSet_eq_relLevelSet]
    refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have hx_com := mem_commonSupport_iff.mp (relLevelSet_subset_commonSupport μ ν₀ _ hx)
    have h0 : x ∈ B₀ := hsup_ν ▸ hx_com.2
    have h1 : x ∈ B₁ := hsup_μ ▸ hx_com.1 0
    rw [mem_closedBall_fin1_iff] at h0 h1
    simp only [PiLp.zero_apply, sub_zero, c₁, PiLp.single_apply, ↓reduceIte] at h0 h1
    rcases abs_le.mp h0 with ⟨_, h0u⟩
    rcases abs_le.mp h1 with ⟨h1l, _⟩
    linarith
  have hnuH_bot : nuHausdorffDim ν₀
      (exactLevelSet μ ν₀ (-gradient (fun p ↦ (mixedPackingDim μ ν₀ p S).toReal) q)) = ⊥ := by
    rw [hlevel_empty, nuHausdorffDim_def, mixedHausdorffDim_empty]
  have hnuP_bot : nuPackingDim ν₀
      (exactLevelSet μ ν₀ (-gradient (fun p ↦ (mixedPackingDim μ ν₀ p S).toReal) q)) = ⊥ := by
    rw [hlevel_empty, nuPackingDim_def, mixedPackingDim_empty]
  have hnuH_ne_leg : nuHausdorffDim ν₀
      (exactLevelSet μ ν₀ (-gradient (fun p ↦ (mixedPackingDim μ ν₀ p S).toReal) q)) ≠
      legendreConj (fun p ↦ mixedPackingDim μ ν₀ p S)
        (-gradient (fun p ↦ (mixedPackingDim μ ν₀ p S).toReal) q) := by
    rw [hnuH_bot, hleg]
    simp
  have hnuP_ne_leg : nuPackingDim ν₀
      (exactLevelSet μ ν₀ (-gradient (fun p ↦ (mixedPackingDim μ ν₀ p S).toReal) q)) ≠
      legendreConj (fun p ↦ mixedPackingDim μ ν₀ p S)
        (-gradient (fun p ↦ (mixedPackingDim μ ν₀ p S).toReal) q) := by
    rw [hnuP_bot, hleg]
    simp
  exact ⟨hμ_prob, hν_prob, hμ_ahl, hν_ahl, hμ_dbl, hν_dbl, hcomp_S, hcomp_μ, hcomp_ν,
    hmeas_pos, hq_lt1, hev, hdiff, hneg_grad, hmeas_top, hleg, hlevel_empty, hnuH_bot,
    hnuP_bot, hnuH_ne_leg, hnuP_ne_leg⟩

end MultifractalFormalismDisjoint

end Papers.arxiv_2103_05466
