module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Amal Nathan, "$\pi$ and Arc-Length",
   arXiv:2104.09788 (v1), https://arxiv.org/abs/2104.09788. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09788.ArchimedesPolygons
public import Papers.arxiv_2104_09788.ArcLengthRectification

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Arc-Length Integral, Nested Cavex Curves, and Circle Circumference

Formalizes the remaining corollaries of Section 4 of Joseph Amal Nathan,
*"$\pi$ and Arc-Length"* (`arXiv:2104.09788v1`, `pi-rnl-rev_3.tex:166-212`):

- **Corollary 6** (Eqs. (10)–(11), `pi-rnl-rev_3.tex:179-199`):
  `tendsto_mvt_riemann_sum_arcLength` and `cavex_arcLength_integral_eq` prove that on a cavex
  segment $[c, d]$, the regular-partition Mean-Value-Theorem Riemann sums
  $\sum_{j=1}^n \sqrt{1 + [f'(\bar{x}_j)]^2}\,\Delta x_n$ converge to
  $\int_c^d \sqrt{1 + [f'(x)]^2}\,dx = \mathcal{L}$.
- **Corollary 5** (`Fig-5.pdf`, `pi-rnl-rev_3.tex:166-178`):
  `concave_inner_curve_shorter`, `concave_inner_curve_strictly_shorter`,
  `convex_inner_curve_shorter`, and `convex_inner_curve_strictly_shorter` prove that between two
  common endpoints, a concave or convex curve contained inside the region bounded by another
  concave/convex curve and their common chord has smaller (and strictly smaller when distinct)
  arc-length.
- **Corollary 7** (`pi-rnl-rev_3.tex:200-205`):
  `circleCircumference`, `quarterCircle_arcLength_eq`, `circle_circumference_formula`, and
  `circle_circumference_eq_sSup_sInf_perimeters` establish $\mathcal{C} = 2\pi r$ and connect it
  to the polygon perimeter bounds of Theorem 1.
- **Corollary 8** (`pi-rnl-rev_3.tex:206-211`):
  `area_ratio_const_iff_circumference_ratio_const` and `area_ratio_eq_circumference_ratio_eq_pi`
  prove the equivalence of the two classical definitions $\pi = \mathcal{A}/r^2$ and
  $\pi = \mathcal{C}/(2r)$.
-/

public section

namespace Papers.arxiv_2104_09788

open Real MeasureTheory Filter Topology Set intervalIntegral

/-! ### Corollary 6: MVT Riemann Sums and the Arc-Length Integral -/

/-- `HasDerivAt f (slopeAt f c d x) x` for any interior point $x \in (c, d)$ of a cavex segment. -/
lemma hasDerivAt_slopeAt_of_cavex {f : ℝ → ℝ} {c d : ℝ} (hf : IsCavexOn f c d)
    {x : ℝ} (hx : x ∈ Set.Ioo c d) :
    HasDerivAt f (slopeAt f c d x) x :=
  ((hf.2.2 x (Set.Ioo_subset_Icc_self hx)).hasDerivWithinAt).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

/-- Helper: splitting an interval integral $\int_c^d g(x)\,dx$ over a partition $\Omega$. -/
private lemma intervalIntegral_sum_partition {c d : ℝ} (Ω : IntervalPartition c d)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume c d) :
    ∫ x in c..d, g x =
      ∑ j : Fin Ω.steps, ∫ x in Ω.pts j.castSucc..Ω.pts j.succ, g x := by
  let ptsNat : ℕ → ℝ := fun k ↦ if hk : k < Ω.steps + 1 then Ω.pts ⟨k, hk⟩ else d
  have hsum_nat :
      ∑ k ∈ Finset.range Ω.steps, ∫ x in ptsNat k..ptsNat (k + 1), g x =
        ∫ x in ptsNat 0..ptsNat Ω.steps, g x := by
    refine intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ ?_
    have hk0 : k < Ω.steps + 1 := Nat.lt_succ_of_lt hk
    have hk1 : k + 1 < Ω.steps + 1 := Nat.succ_lt_succ hk
    simp only [ptsNat, dite_eq_left hk0, dite_eq_left hk1]
    have hle : Ω.pts ⟨k, hk0⟩ ≤ Ω.pts ⟨k + 1, hk1⟩ :=
      (Ω.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))).le
    refine hg.mono_set ?_
    rw [Set.uIcc_of_le hle, Set.uIcc_of_le Ω.left_lt_right.le]
    exact Set.Icc_subset_Icc (Ω.pts_mem_Icc _).1 (Ω.pts_mem_Icc _).2
  have h0 : ptsNat 0 = c := by
    simp only [ptsNat, dite_eq_left (Nat.zero_lt_succ Ω.steps)]
    exact Ω.left_eq
  have hlast : ptsNat Ω.steps = d := by
    simp only [ptsNat, dite_eq_left (Nat.lt_succ_self Ω.steps)]
    exact Ω.right_eq
  rw [h0, hlast] at hsum_nat
  rw [← hsum_nat, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj0 : (j : ℕ) < Ω.steps + 1 := Nat.lt_succ_of_lt j.2
  have hj1 : (j : ℕ) + 1 < Ω.steps + 1 := Nat.succ_lt_succ j.2
  simp only [ptsNat, dite_eq_left hj0, dite_eq_left hj1]
  rfl

/-- Helper: uniform continuity of $x \mapsto \sqrt{1 + f'(x)^2}$ on $[c, d]$ for a cavex segment. -/
private lemma uniformContinuousOn_arcIntegrand {f : ℝ → ℝ} {c d : ℝ} (hf : IsCavexOn f c d) :
    UniformContinuousOn (fun x ↦ Real.sqrt (1 + slopeAt f c d x ^ 2)) (Set.Icc c d) := by
  have hcont : ContinuousOn (fun x ↦ Real.sqrt (1 + slopeAt f c d x ^ 2)) (Set.Icc c d) :=
    ((continuousOn_const.add ((slopeAt_continuousOn_of_cavex hf).pow 2)).sqrt)
  exact isCompact_Icc.uniformContinuousOn_of_continuous hcont

/-- Corollary 6: for any cavex segment $f$ on $[c, d]$, choosing Mean-Value-Theorem points
$\bar{x}_{n,j} \in (x_{n,j}, x_{n,j+1})$ (via `Classical.choose (exists_hasDerivAt_eq_slope ...)`;
every valid MVT point yields the same slope) on the regular $(n + 1)$-subinterval partitions
satisfies
$\lim_{n \to \infty} \sum_{j=0}^{n} \sqrt{1 + [f'(\bar{x}_{n,j})]^2}\,\frac{d - c}{n + 1} =
\int_c^d \sqrt{1 + [f'(x)]^2}\,dx$, and both equal the arc-length $\mathcal{L}$. -/
theorem tendsto_mvt_riemann_sum_arcLength {f : ℝ → ℝ} {c d : ℝ} (hf : IsCavexOn f c d) :
    Tendsto
      (fun n : ℕ ↦
        let Ω := regularPartition c d hf.1 (n + 1) (Nat.succ_pos n)
        ∑ j : Fin Ω.steps,
          Real.sqrt (1 + slopeAt f c d
            (Classical.choose (exists_hasDerivAt_eq_slope f (f' := slopeAt f c d)
              (Ω.strictMono (@Fin.castSucc_lt_succ _ j))
              (hf.2.2.mono (Set.Icc_subset_Icc (Ω.pts_mem_Icc j.castSucc).1
                (Ω.pts_mem_Icc j.succ).2)).continuousOn
              (fun _ hx ↦ hasDerivAt_slopeAt_of_cavex hf
                ⟨lt_of_le_of_lt (Ω.pts_mem_Icc j.castSucc).1 hx.1,
                 lt_of_lt_of_le hx.2 (Ω.pts_mem_Icc j.succ).2⟩))) ^ 2) *
            ((d - c) / ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 (∫ x in c..d, Real.sqrt (1 + slopeAt f c d x ^ 2))) ∧
    (∫ x in c..d, Real.sqrt (1 + slopeAt f c d x ^ 2)) = graphArcLength f c d := by
  set g : ℝ → ℝ := fun x ↦ Real.sqrt (1 + slopeAt f c d x ^ 2)
  have hg_cont : ContinuousOn g (Set.Icc c d) :=
    (continuousOn_const.add ((slopeAt_continuousOn_of_cavex hf).pow 2)).sqrt
  have hg_int : IntervalIntegrable g volume c d := hg_cont.intervalIntegrable_of_Icc hf.1.le
  have hsum_eq : ∀ n : ℕ,
      let Ω := regularPartition c d hf.1 (n + 1) (Nat.succ_pos n)
      (∑ j : Fin Ω.steps,
        g (Classical.choose (exists_hasDerivAt_eq_slope f (f' := slopeAt f c d)
          (Ω.strictMono (@Fin.castSucc_lt_succ _ j))
          (hf.2.2.mono (Set.Icc_subset_Icc (Ω.pts_mem_Icc j.castSucc).1
            (Ω.pts_mem_Icc j.succ).2)).continuousOn
          (fun _ hx ↦ hasDerivAt_slopeAt_of_cavex hf
            ⟨lt_of_le_of_lt (Ω.pts_mem_Icc j.castSucc).1 hx.1,
             lt_of_lt_of_le hx.2 (Ω.pts_mem_Icc j.succ).2⟩))) *
        ((d - c) / ((n + 1 : ℕ) : ℝ))) =
      secantMeasure f (regularPartition c d hf.1 (n + 1) (Nat.succ_pos n)) := by
    intro n
    set Ω := regularPartition c d hf.1 (n + 1) (Nat.succ_pos n)
    dsimp only
    rw [secantMeasure_def, polygonalLength_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    set a := Ω.pts j.castSucc
    set b := Ω.pts j.succ
    have hab : a < b := Ω.strictMono (@Fin.castSucc_lt_succ _ j)
    have hdx_eq : b - a = (d - c) / ((n + 1 : ℕ) : ℝ) := by
      dsimp only [a, b, Ω]
      rw [regularPartition_pts, regularPartition_pts]
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      ring
    have hdx_pos : 0 < b - a := sub_pos.mpr hab
    set hspec := Classical.choose_spec (exists_hasDerivAt_eq_slope f (f' := slopeAt f c d) hab
      (hf.2.2.mono (Set.Icc_subset_Icc (Ω.pts_mem_Icc j.castSucc).1
        (Ω.pts_mem_Icc j.succ).2)).continuousOn
      (fun _ hx ↦ hasDerivAt_slopeAt_of_cavex hf
        ⟨lt_of_le_of_lt (Ω.pts_mem_Icc j.castSucc).1 hx.1,
         lt_of_lt_of_le hx.2 (Ω.pts_mem_Icc j.succ).2⟩))
    set xbar := Classical.choose (exists_hasDerivAt_eq_slope f (f' := slopeAt f c d) hab
      (hf.2.2.mono (Set.Icc_subset_Icc (Ω.pts_mem_Icc j.castSucc).1
        (Ω.pts_mem_Icc j.succ).2)).continuousOn
      (fun _ hx ↦ hasDerivAt_slopeAt_of_cavex hf
        ⟨lt_of_le_of_lt (Ω.pts_mem_Icc j.castSucc).1 hx.1,
         lt_of_lt_of_le hx.2 (Ω.pts_mem_Icc j.succ).2⟩))
    have hfb : f b - f a = slopeAt f c d xbar * (b - a) := (div_eq_iff hdx_pos.ne').mp hspec.2.symm
    rw [dist_graphCurve, ← hdx_eq]
    have hsq : (a - b) ^ 2 + (f a - f b) ^ 2 =
        (b - a) ^ 2 * (1 + slopeAt f c d xbar ^ 2) := by
      have h1 : a - b = -(b - a) := by ring
      have h2 : f a - f b = -(f b - f a) := by ring
      rw [h1, h2, hfb]
      ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hdx_pos.le, mul_comm]
  have hlim_sec : Tendsto
      (fun n : ℕ ↦ secantMeasure f (regularPartition c d hf.1 (n + 1) (Nat.succ_pos n)))
      atTop (𝓝 (graphArcLength f c d)) := by
    have hmesh : Tendsto
        (fun n : ℕ ↦ partitionMesh (regularPartition c d hf.1 (n + 1) (Nat.succ_pos n)))
        atTop (𝓝 0) := by
      simp_rw [partitionMesh_regularPartition]
      have hpow : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      exact tendsto_const_nhds.div_atTop hpow
    exact (cavex_tendsto_measures_of_mesh_zero hf _ hmesh).1
  have hlim_riem : Tendsto
      (fun n : ℕ ↦ secantMeasure f (regularPartition c d hf.1 (n + 1) (Nat.succ_pos n)))
      atTop (𝓝 (∫ x in c..d, g x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcd_pos : 0 < d - c := sub_pos.mpr hf.1
    have huc := Metric.uniformContinuousOn_iff.mp (uniformContinuousOn_arcIntegrand hf)
      (ε / (2 * (d - c))) (div_pos hε (by linarith))
    obtain ⟨δ, hδ, hδ_spec⟩ := huc
    obtain ⟨N, hN⟩ := exists_nat_gt ((d - c) / δ)
    refine ⟨N, fun n hn ↦ ?_⟩
    set Ω := regularPartition c d hf.1 (n + 1) (Nat.succ_pos n)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hstep_lt : (d - c) / ((n + 1 : ℕ) : ℝ) < δ := by
      rw [div_lt_iff₀ hn1_pos]
      have hN_lt : (d - c) / δ < ((n + 1 : ℕ) : ℝ) := by
        have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have h2 : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        linarith
      rw [div_lt_iff₀ hδ] at hN_lt
      linarith
    have hint_split : ∫ x in c..d, g x =
        ∑ j : Fin Ω.steps, ∫ x in Ω.pts j.castSucc..Ω.pts j.succ, g x :=
      intervalIntegral_sum_partition Ω hg_int
    rw [← hsum_eq n, hint_split, Real.dist_eq, ← Finset.sum_sub_distrib]
    have hterm_le : ∀ j : Fin Ω.steps,
        |g (Classical.choose (exists_hasDerivAt_eq_slope f (f' := slopeAt f c d)
            (Ω.strictMono (@Fin.castSucc_lt_succ _ j))
            (hf.2.2.mono (Set.Icc_subset_Icc (Ω.pts_mem_Icc j.castSucc).1
              (Ω.pts_mem_Icc j.succ).2)).continuousOn
            (fun _ hx ↦ hasDerivAt_slopeAt_of_cavex hf
              ⟨lt_of_le_of_lt (Ω.pts_mem_Icc j.castSucc).1 hx.1,
               lt_of_lt_of_le hx.2 (Ω.pts_mem_Icc j.succ).2⟩))) *
          ((d - c) / ((n + 1 : ℕ) : ℝ)) -
          ∫ x in Ω.pts j.castSucc..Ω.pts j.succ, g x| ≤
          (ε / (2 * (d - c))) * ((d - c) / ((n + 1 : ℕ) : ℝ)) := by
      intro j
      set a := Ω.pts j.castSucc
      set b := Ω.pts j.succ
      have hab : a < b := Ω.strictMono (@Fin.castSucc_lt_succ _ j)
      have hdx_eq : b - a = (d - c) / ((n + 1 : ℕ) : ℝ) := by
        dsimp only [a, b, Ω]
        rw [regularPartition_pts, regularPartition_pts]
        simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        ring
      set hspec := Classical.choose_spec (exists_hasDerivAt_eq_slope f (f' := slopeAt f c d) hab
        (hf.2.2.mono (Set.Icc_subset_Icc (Ω.pts_mem_Icc j.castSucc).1
          (Ω.pts_mem_Icc j.succ).2)).continuousOn
        (fun _ hx ↦ hasDerivAt_slopeAt_of_cavex hf
          ⟨lt_of_le_of_lt (Ω.pts_mem_Icc j.castSucc).1 hx.1,
           lt_of_lt_of_le hx.2 (Ω.pts_mem_Icc j.succ).2⟩))
      set xbar := Classical.choose (exists_hasDerivAt_eq_slope f (f' := slopeAt f c d) hab
        (hf.2.2.mono (Set.Icc_subset_Icc (Ω.pts_mem_Icc j.castSucc).1
          (Ω.pts_mem_Icc j.succ).2)).continuousOn
        (fun _ hx ↦ hasDerivAt_slopeAt_of_cavex hf
          ⟨lt_of_le_of_lt (Ω.pts_mem_Icc j.castSucc).1 hx.1,
           lt_of_lt_of_le hx.2 (Ω.pts_mem_Icc j.succ).2⟩))
      have hxbar_mem : xbar ∈ Set.Icc c d :=
        ⟨(Ω.pts_mem_Icc j.castSucc).1.trans hspec.1.1.le,
         hspec.1.2.le.trans (Ω.pts_mem_Icc j.succ).2⟩
      have hconst_int : g xbar * ((d - c) / ((n + 1 : ℕ) : ℝ)) =
          ∫ _ in a..b, g xbar := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm, hdx_eq]
      rw [hconst_int, ← intervalIntegral.integral_sub intervalIntegrable_const
        (hg_int.mono_set (by
          rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hf.1.le]
          exact Set.Icc_subset_Icc (Ω.pts_mem_Icc j.castSucc).1 (Ω.pts_mem_Icc j.succ).2))]
      have hbound_pt : ∀ x ∈ Set.uIoc a b, ‖g xbar - g x‖ ≤ ε / (2 * (d - c)) := by
        intro x hx
        rw [Set.uIoc_of_le hab.le] at hx
        have hx_mem : x ∈ Set.Icc c d :=
          ⟨(Ω.pts_mem_Icc j.castSucc).1.trans hx.1.le, hx.2.trans (Ω.pts_mem_Icc j.succ).2⟩
        have hdist_x : dist xbar x < δ := by
          rw [Real.dist_eq, abs_lt]
          have h1 : a < xbar := hspec.1.1
          have h2 : xbar < b := hspec.1.2
          constructor <;> linarith [hx.1, hx.2, hdx_eq]
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact (hδ_spec xbar hxbar_mem x hx_mem hdist_x).le
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound_pt
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab), hdx_eq] at hnorm
      exact hnorm
    have hsum_bound : |∑ j : Fin Ω.steps,
        (g (Classical.choose (exists_hasDerivAt_eq_slope f (f' := slopeAt f c d)
            (Ω.strictMono (@Fin.castSucc_lt_succ _ j))
            (hf.2.2.mono (Set.Icc_subset_Icc (Ω.pts_mem_Icc j.castSucc).1
              (Ω.pts_mem_Icc j.succ).2)).continuousOn
            (fun _ hx ↦ hasDerivAt_slopeAt_of_cavex hf
              ⟨lt_of_le_of_lt (Ω.pts_mem_Icc j.castSucc).1 hx.1,
               lt_of_lt_of_le hx.2 (Ω.pts_mem_Icc j.succ).2⟩))) *
          ((d - c) / ((n + 1 : ℕ) : ℝ)) -
          ∫ x in Ω.pts j.castSucc..Ω.pts j.succ, g x)| ≤ ε / 2 := by
      calc
        |∑ j : Fin Ω.steps, _| ≤
            ∑ j : Fin Ω.steps,
              |g (Classical.choose (exists_hasDerivAt_eq_slope f (f' := slopeAt f c d)
                  (Ω.strictMono (@Fin.castSucc_lt_succ _ j))
                  (hf.2.2.mono (Set.Icc_subset_Icc (Ω.pts_mem_Icc j.castSucc).1
                    (Ω.pts_mem_Icc j.succ).2)).continuousOn
                  (fun _ hx ↦ hasDerivAt_slopeAt_of_cavex hf
                    ⟨lt_of_le_of_lt (Ω.pts_mem_Icc j.castSucc).1 hx.1,
                     lt_of_lt_of_le hx.2 (Ω.pts_mem_Icc j.succ).2⟩))) *
                ((d - c) / ((n + 1 : ℕ) : ℝ)) -
                ∫ x in Ω.pts j.castSucc..Ω.pts j.succ, g x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin Ω.steps, (ε / (2 * (d - c))) * ((d - c) / ((n + 1 : ℕ) : ℝ)) :=
              Finset.sum_le_sum fun j _ ↦ hterm_le j
        _ = ((n + 1 : ℕ) : ℝ) * ((ε / (2 * (d - c))) * ((d - c) / ((n + 1 : ℕ) : ℝ))) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; rfl
        _ = ε / 2 := by field_simp [hn1_pos.ne', hcd_pos.ne']
    linarith
  have heq : (∫ x in c..d, g x) = graphArcLength f c d := tendsto_nhds_unique hlim_riem hlim_sec
  exact ⟨hlim_riem.congr fun n ↦ (hsum_eq n).symm, heq⟩

/-- Corollary 6: for any cavex segment $f$ on $[c, d]$, the arc-length equals
$\int_c^d \sqrt{1 + [f'(x)]^2}\,dx$. -/
theorem cavex_arcLength_integral_eq {f : ℝ → ℝ} {c d : ℝ} (hf : IsCavexOn f c d) :
    graphArcLength f c d = ∫ x in c..d, Real.sqrt (1 + slopeAt f c d x ^ 2) :=
  (tendsto_mvt_riemann_sum_arcLength hf).2.symm

/-! ### Corollary 5: Nested Cavex Curves Between Two Endpoints -/

/-- Helper: strict convexity inequality for $m \mapsto \sqrt{1 + m^2}$. -/
private lemma sqrt_one_add_sq_tangent_bound (m₁ m₂ : ℝ) :
    0 ≤ Real.sqrt (1 + m₂ ^ 2) - Real.sqrt (1 + m₁ ^ 2) -
      (m₁ / Real.sqrt (1 + m₁ ^ 2)) * (m₂ - m₁) ∧
    (m₁ ≠ m₂ → 0 < Real.sqrt (1 + m₂ ^ 2) - Real.sqrt (1 + m₁ ^ 2) -
      (m₁ / Real.sqrt (1 + m₁ ^ 2)) * (m₂ - m₁)) := by
  set s₁ := Real.sqrt (1 + m₁ ^ 2)
  set s₂ := Real.sqrt (1 + m₂ ^ 2)
  have hs1 : 0 < s₁ := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < s₂ := Real.sqrt_pos.mpr (by positivity)
  have hsq1 : s₁ ^ 2 = 1 + m₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hsq2 : s₂ ^ 2 = 1 + m₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hid :
      (s₂ - s₁ - (m₁ / s₁) * (m₂ - m₁)) * (s₁ * (s₁ * s₂ + (1 + m₁ * m₂))) =
      (m₂ - m₁) ^ 2 := by
    have h1 : (s₂ - s₁ - (m₁ / s₁) * (m₂ - m₁)) * s₁ =
        s₁ * s₂ - s₁ ^ 2 - m₁ * (m₂ - m₁) := by
      field_simp [hs1.ne']
    calc
      (s₂ - s₁ - (m₁ / s₁) * (m₂ - m₁)) * (s₁ * (s₁ * s₂ + (1 + m₁ * m₂))) =
          ((s₂ - s₁ - (m₁ / s₁) * (m₂ - m₁)) * s₁) * (s₁ * s₂ + (1 + m₁ * m₂)) := by ring
      _ = (s₁ * s₂ - (1 + m₁ ^ 2) - m₁ * (m₂ - m₁)) * (s₁ * s₂ + (1 + m₁ * m₂)) := by
          rw [h1, hsq1]
      _ = (s₁ * s₂) ^ 2 - (1 + m₁ * m₂) ^ 2 := by ring
      _ = (1 + m₁ ^ 2) * (1 + m₂ ^ 2) - (1 + m₁ * m₂) ^ 2 := by rw [mul_pow, hsq1, hsq2]
      _ = (m₂ - m₁) ^ 2 := by ring
  have hpos_factor : 0 < s₁ * (s₁ * s₂ + (1 + m₁ * m₂)) := by
    have hsum_pos : 0 < s₁ * s₂ + (1 + m₁ * m₂) := by
      by_cases heq : m₁ = m₂
      · subst heq; nlinarith [hsq1]
      · have hstrict : (1 + m₁ * m₂) ^ 2 < (1 + m₁ ^ 2) * (1 + m₂ ^ 2) := by
          nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr heq)]
        have habs_lt : |1 + m₁ * m₂| < s₁ * s₂ := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) hstrict
        linarith [(abs_lt.mp habs_lt).1]
    exact mul_pos hs1 hsum_pos
  refine ⟨?_, fun hne ↦ ?_⟩
  · nlinarith [sq_nonneg (m₂ - m₁)]
  · have hsq_pos : 0 < (m₂ - m₁) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
    nlinarith

/-- Helper: $m \mapsto m / \sqrt{1 + m^2}$ is monotone and 1-Lipschitz on $\mathbb{R}$. -/
private lemma slope_unit_weight_props (a b : ℝ) :
    (a ≤ b → a / Real.sqrt (1 + a ^ 2) ≤ b / Real.sqrt (1 + b ^ 2)) ∧
    |a / Real.sqrt (1 + a ^ 2) - b / Real.sqrt (1 + b ^ 2)| ≤ |a - b| := by
  have hsa : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsb : 0 < Real.sqrt (1 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsqa : Real.sqrt (1 + a ^ 2) ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hsqb : Real.sqrt (1 + b ^ 2) ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hge1a : 1 ≤ Real.sqrt (1 + a ^ 2) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg a]))
  have hge1b : 1 ≤ Real.sqrt (1 + b ^ 2) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg b]))
  refine ⟨fun hab ↦ ?_, ?_⟩
  · rw [div_le_div_iff₀ hsa hsb]
    by_cases hneg : a * Real.sqrt (1 + b ^ 2) ≤ 0
    · by_cases hb0 : 0 ≤ b
      · exact hneg.trans (mul_nonneg hb0 hsa.le)
      · push Not at hb0
        have ha0 : a < 0 := lt_of_le_of_lt hab hb0
        have hsq_le : (b * Real.sqrt (1 + a ^ 2)) ^ 2 ≤ (a * Real.sqrt (1 + b ^ 2)) ^ 2 := by
          calc
            (b * Real.sqrt (1 + a ^ 2)) ^ 2 = b ^ 2 * (1 + a ^ 2) := by
              rw [mul_pow, hsqa]
            _ ≤ a ^ 2 * (1 + b ^ 2) := by nlinarith
            _ = (a * Real.sqrt (1 + b ^ 2)) ^ 2 := by rw [mul_pow, hsqb]
        nlinarith [mul_nonpos_of_nonpos_of_nonneg ha0.le hsb.le,
          mul_nonpos_of_nonpos_of_nonneg hb0.le hsa.le]
    · push Not at hneg
      have ha0 : 0 < a := pos_of_mul_pos_left hneg hsb.le
      have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
      have hsq_le : (a * Real.sqrt (1 + b ^ 2)) ^ 2 ≤ (b * Real.sqrt (1 + a ^ 2)) ^ 2 := by
        calc
          (a * Real.sqrt (1 + b ^ 2)) ^ 2 = a ^ 2 * (1 + b ^ 2) := by
            rw [mul_pow, hsqb]
          _ ≤ b ^ 2 * (1 + a ^ 2) := by nlinarith
          _ = (b * Real.sqrt (1 + a ^ 2)) ^ 2 := by rw [mul_pow, hsqa]
      nlinarith [mul_nonneg hb0.le hsa.le]
  · by_cases hab_sign : a * b ≤ 0
    · have ha_le : |a / Real.sqrt (1 + a ^ 2)| ≤ |a| := by
        rw [abs_div, abs_of_pos hsa]; exact div_le_self (abs_nonneg a) hge1a
      have hb_le : |b / Real.sqrt (1 + b ^ 2)| ≤ |b| := by
        rw [abs_div, abs_of_pos hsb]; exact div_le_self (abs_nonneg b) hge1b
      have hab_eq : |a - b| = |a| + |b| := by
        rcases le_total 0 a with ha0 | ha0
        · rcases lt_or_eq_of_le ha0 with ha_pos | rfl
          · have hb0 : b ≤ 0 := nonpos_of_mul_nonpos_right hab_sign ha_pos
            rw [abs_of_pos ha_pos, abs_of_nonpos hb0, abs_of_nonneg (by linarith)]; ring
          · simp
        · rcases le_or_gt 0 b with hb0 | hb_neg
          · rw [abs_of_nonpos ha0, abs_of_nonneg hb0, abs_of_nonpos (by linarith)]; ring
          · rcases lt_or_eq_of_le ha0 with ha_neg | rfl
            · exact absurd (mul_pos_of_neg_of_neg ha_neg hb_neg) (not_lt.mpr hab_sign)
            · simp
      exact (abs_sub _ _).trans ((add_le_add ha_le hb_le).trans_eq hab_eq.symm)
    · push Not at hab_sign
      have hnz : a * Real.sqrt (1 + b ^ 2) + b * Real.sqrt (1 + a ^ 2) ≠ 0 := by
        rcases lt_or_gt_of_ne (left_ne_zero_of_mul hab_sign.ne') with ha0 | ha0
        · have hb0 : b < 0 := neg_of_mul_pos_right hab_sign ha0.le
          nlinarith [mul_neg_of_neg_of_pos ha0 hsb, mul_neg_of_neg_of_pos hb0 hsa]
        · have hb0 : 0 < b := pos_of_mul_pos_right hab_sign ha0.le
          nlinarith [mul_pos ha0 hsb, mul_pos hb0 hsa]
      have hdiff : a / Real.sqrt (1 + a ^ 2) - b / Real.sqrt (1 + b ^ 2) =
          (a - b) * (a + b) /
            ((Real.sqrt (1 + a ^ 2) * Real.sqrt (1 + b ^ 2)) *
              (a * Real.sqrt (1 + b ^ 2) + b * Real.sqrt (1 + a ^ 2))) := by
        rw [div_sub_div _ _ hsa.ne' hsb.ne', div_eq_div_iff (mul_pos hsa hsb).ne'
          (mul_ne_zero (mul_pos hsa hsb).ne' hnz)]
        have hsqa' : Real.sqrt (1 + a ^ 2) ^ 3 = (1 + a ^ 2) * Real.sqrt (1 + a ^ 2) := by
          rw [pow_succ, hsqa]
        have hsqb' : Real.sqrt (1 + b ^ 2) ^ 3 = (1 + b ^ 2) * Real.sqrt (1 + b ^ 2) := by
          rw [pow_succ, hsqb]
        ring_nf
        rw [hsqa', hsqb']
        ring
      have hden_ge : |a + b| ≤
          (Real.sqrt (1 + a ^ 2) * Real.sqrt (1 + b ^ 2)) *
            |a * Real.sqrt (1 + b ^ 2) + b * Real.sqrt (1 + a ^ 2)| := by
        have hsum_ge : |a + b| ≤ |a * Real.sqrt (1 + b ^ 2) + b * Real.sqrt (1 + a ^ 2)| := by
          rcases lt_or_gt_of_ne (left_ne_zero_of_mul hab_sign.ne') with ha0 | ha0
          · have hb0 : b < 0 := neg_of_mul_pos_right hab_sign ha0.le
            have hneg_sum : a * Real.sqrt (1 + b ^ 2) + b * Real.sqrt (1 + a ^ 2) < 0 := by
              nlinarith [mul_neg_of_neg_of_pos ha0 hsb, mul_neg_of_neg_of_pos hb0 hsa]
            rw [abs_of_neg (by linarith), abs_of_neg hneg_sum]
            nlinarith
          · have hb0 : 0 < b := pos_of_mul_pos_right hab_sign ha0.le
            rw [abs_of_pos (by linarith),
              abs_of_pos (by nlinarith [mul_pos ha0 hsb, mul_pos hb0 hsa])]
            nlinarith
        exact hsum_ge.trans (le_mul_of_one_le_left (abs_nonneg _)
          (one_le_mul_of_one_le_of_one_le hge1a hge1b))
      rw [hdiff, abs_div, abs_mul, abs_mul,
        abs_of_pos (mul_pos hsa hsb), div_le_iff₀ (mul_pos (mul_pos hsa hsb) (abs_pos.mpr hnz))]
      exact mul_le_mul_of_nonneg_left hden_ge (abs_nonneg _)

/-- Helper: continuity of the unit slope weight $x \mapsto m(x)/\sqrt{1 + m(x)^2}$ for a cavex
function on $[c, d]$. -/
private lemma unitSlopeWeight_continuousOn {f : ℝ → ℝ} {c d : ℝ} (hcav : IsCavexOn f c d) :
    ContinuousOn (fun x ↦ slopeAt f c d x / Real.sqrt (1 + slopeAt f c d x ^ 2)) (Set.Icc c d) :=
  (slopeAt_continuousOn_of_cavex hcav).div
    ((continuousOn_const.add ((slopeAt_continuousOn_of_cavex hcav).pow 2)).sqrt)
    (fun x _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')

/-- Helper: for two concave differentiable functions $f_1 \le f_2$ on $[c, d]$ agreeing at
endpoints, $\int_c^d \frac{f_1'(x)}{\sqrt{1 + f_1'(x)^2}}(f_2'(x) - f_1'(x))\,dx \ge 0$. -/
private lemma concave_slope_weight_integral_nonneg {f₁ f₂ : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (hconc₁ : ConcaveOn ℝ (Set.Icc c d) f₁) (hdiff₁ : DifferentiableOn ℝ f₁ (Set.Icc c d))
    (hconc₂ : ConcaveOn ℝ (Set.Icc c d) f₂) (hdiff₂ : DifferentiableOn ℝ f₂ (Set.Icc c d))
    (hc : f₁ c = f₂ c) (hd : f₁ d = f₂ d) (hle : ∀ x ∈ Set.Icc c d, f₁ x ≤ f₂ x) :
    0 ≤ ∫ x in c..d,
      (slopeAt f₁ c d x / Real.sqrt (1 + slopeAt f₁ c d x ^ 2)) *
        (slopeAt f₂ c d x - slopeAt f₁ c d x) := by
  have hcav₁ : IsCavexOn f₁ c d := ⟨hcd, Or.inr hconc₁, hdiff₁⟩
  have hcav₂ : IsCavexOn f₂ c d := ⟨hcd, Or.inr hconc₂, hdiff₂⟩
  set m₁ := slopeAt f₁ c d
  set m₂ := slopeAt f₂ c d
  set w : ℝ → ℝ := fun x ↦ m₁ x / Real.sqrt (1 + m₁ x ^ 2)
  have hm₁_cont : ContinuousOn m₁ (Set.Icc c d) := slopeAt_continuousOn_of_cavex hcav₁
  have hm₂_cont : ContinuousOn m₂ (Set.Icc c d) := slopeAt_continuousOn_of_cavex hcav₂
  have hw_cont : ContinuousOn w (Set.Icc c d) := unitSlopeWeight_continuousOn hcav₁
  have hm₁_anti : AntitoneOn m₁ (Set.Icc c d) := by
    intro u hu v hv huv
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact le_rfl
    · obtain ⟨h1, h2⟩ := concave_slope_bounds hconc₁ hdiff₁ hu hv hlt
      exact h1.trans h2
  have hw_anti : AntitoneOn w (Set.Icc c d) := fun u hu v hv huv ↦
    (slope_unit_weight_props (m₁ v) (m₁ u)).1 (hm₁_anti hu hv huv)
  by_contra hlt0
  push Not at hlt0
  set η := -(∫ x in c..d, w x * (m₂ x - m₁ x))
  have hη : 0 < η := neg_pos.mpr hlt0
  have hmdiff_cont : ContinuousOn (fun x ↦ |m₂ x - m₁ x|) (Set.Icc c d) :=
    (hm₂_cont.sub hm₁_cont).abs
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hmdiff_cont
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM c ⟨le_rfl, hcd.le⟩)
  set C := (m₁ c - m₁ d) * (M + 1) * (d - c)
  have hC_nn : 0 ≤ C := by
    have h1 : 0 ≤ m₁ c - m₁ d := sub_nonneg.mpr (hm₁_anti ⟨le_rfl, hcd.le⟩ ⟨hcd.le, le_rfl⟩ hcd.le)
    have h2 : 0 ≤ d - c := sub_nonneg.mpr hcd.le
    positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (C / η)
  set Ω := regularPartition c d hcd (N + 1) (Nat.succ_pos N)
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  have hint_w : IntervalIntegrable (fun x ↦ w x * (m₂ x - m₁ x)) volume c d :=
    (hw_cont.mul (hm₂_cont.sub hm₁_cont)).intervalIntegrable_of_Icc hcd.le
  have hsplit : ∫ x in c..d, w x * (m₂ x - m₁ x) =
      ∑ j : Fin Ω.steps, ∫ x in Ω.pts j.castSucc..Ω.pts j.succ, w x * (m₂ x - m₁ x) :=
    intervalIntegral_sum_partition Ω hint_w
  have hftc : ∀ j : Fin Ω.steps,
      ∫ x in Ω.pts j.castSucc..Ω.pts j.succ, (m₂ x - m₁ x) =
        (f₂ (Ω.pts j.succ) - f₁ (Ω.pts j.succ)) -
          (f₂ (Ω.pts j.castSucc) - f₁ (Ω.pts j.castSucc)) := by
    intro j
    have hab_le := (Ω.strictMono (@Fin.castSucc_lt_succ _ j)).le
    have hm_sub_cont : ContinuousOn (fun x ↦ m₂ x - m₁ x)
        (Set.Icc (Ω.pts j.castSucc) (Ω.pts j.succ)) :=
      (hm₂_cont.sub hm₁_cont).mono (Set.Icc_subset_Icc (Ω.pts_mem_Icc j.castSucc).1
        (Ω.pts_mem_Icc j.succ).2)
    have hsub_int : IntervalIntegrable (fun x ↦ m₂ x - m₁ x) volume
        (Ω.pts j.castSucc) (Ω.pts j.succ) :=
      hm_sub_cont.intervalIntegrable_of_Icc hab_le
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab_le
      ((hdiff₂.sub hdiff₁).mono (Set.Icc_subset_Icc (Ω.pts_mem_Icc j.castSucc).1
        (Ω.pts_mem_Icc j.succ).2)).continuousOn
      (fun x hx ↦ by
        have hx_oo : x ∈ Set.Ioo c d :=
          ⟨lt_of_le_of_lt (Ω.pts_mem_Icc j.castSucc).1 hx.1,
           lt_of_lt_of_le hx.2 (Ω.pts_mem_Icc j.succ).2⟩
        exact (hasDerivAt_slopeAt_of_cavex hcav₂ hx_oo).sub
          (hasDerivAt_slopeAt_of_cavex hcav₁ hx_oo))
      hsub_int
  set Δ : Fin (Ω.steps + 1) → ℝ := fun i ↦ f₂ (Ω.pts i) - f₁ (Ω.pts i)
  have hΔ_nn : ∀ i, 0 ≤ Δ i := fun i ↦ sub_nonneg.mpr (hle _ (Ω.pts_mem_Icc i))
  have habel : 0 ≤ ∑ j : Fin Ω.steps, w (Ω.pts j.castSucc) * (Δ j.succ - Δ j.castSucc) := by
    have htel : ∑ j : Fin Ω.steps,
        (w (Ω.pts j.succ) * Δ j.succ - w (Ω.pts j.castSucc) * Δ j.castSucc) = 0 := by
      rw [Ω.sum_sub_eq (fun x ↦ w x * (f₂ x - f₁ x))]
      simp [hc, hd]
    have hdiff_id : ∑ j : Fin Ω.steps, w (Ω.pts j.castSucc) * (Δ j.succ - Δ j.castSucc) =
        ∑ j : Fin Ω.steps, (w (Ω.pts j.castSucc) - w (Ω.pts j.succ)) * Δ j.succ := by
      have h1 : ∀ j : Fin Ω.steps,
          w (Ω.pts j.castSucc) * (Δ j.succ - Δ j.castSucc) -
            (w (Ω.pts j.succ) * Δ j.succ - w (Ω.pts j.castSucc) * Δ j.castSucc) =
            (w (Ω.pts j.castSucc) - w (Ω.pts j.succ)) * Δ j.succ := fun j ↦ by ring
      calc
        ∑ j : Fin Ω.steps, w (Ω.pts j.castSucc) * (Δ j.succ - Δ j.castSucc) =
            ∑ j : Fin Ω.steps, (w (Ω.pts j.castSucc) * (Δ j.succ - Δ j.castSucc) -
              (w (Ω.pts j.succ) * Δ j.succ - w (Ω.pts j.castSucc) * Δ j.castSucc)) := by
            rw [Finset.sum_sub_distrib, htel, sub_zero]
        _ = _ := Finset.sum_congr rfl fun j _ ↦ h1 j
    rw [hdiff_id]
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (hΔ_nn j.succ)
    exact sub_nonneg.mpr (hw_anti (Ω.pts_mem_Icc j.castSucc) (Ω.pts_mem_Icc j.succ)
      (Ω.strictMono (@Fin.castSucc_lt_succ _ j)).le)
  have herr : ∀ j : Fin Ω.steps,
      -(m₁ (Ω.pts j.castSucc) - m₁ (Ω.pts j.succ)) * (M + 1) *
          ((d - c) / ((N + 1 : ℕ) : ℝ)) ≤
        (∫ x in Ω.pts j.castSucc..Ω.pts j.succ, w x * (m₂ x - m₁ x)) -
          w (Ω.pts j.castSucc) * (Δ j.succ - Δ j.castSucc) := by
    intro j
    set a := Ω.pts j.castSucc
    set b := Ω.pts j.succ
    have hab : a < b := Ω.strictMono (@Fin.castSucc_lt_succ _ j)
    have hdx_eq : b - a = (d - c) / ((N + 1 : ℕ) : ℝ) := by
      dsimp only [a, b, Ω]
      rw [regularPartition_pts, regularPartition_pts]
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      ring
    have hm_sub_cont : ContinuousOn (fun x ↦ m₂ x - m₁ x) (Set.Icc a b) :=
      (hm₂_cont.sub hm₁_cont).mono (Set.Icc_subset_Icc (Ω.pts_mem_Icc j.castSucc).1
        (Ω.pts_mem_Icc j.succ).2)
    have hsub_int : IntervalIntegrable (fun x ↦ m₂ x - m₁ x) volume a b :=
      hm_sub_cont.intervalIntegrable_of_Icc hab.le
    have hw_mul : w a * (Δ j.succ - Δ j.castSucc) = ∫ x in a..b, w a * (m₂ x - m₁ x) := by
      rw [intervalIntegral.integral_const_mul, hftc j]
    rw [hw_mul, ← intervalIntegral.integral_sub
      (hint_w.mono_set (by
        rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hcd.le]
        exact Set.Icc_subset_Icc (Ω.pts_mem_Icc j.castSucc).1 (Ω.pts_mem_Icc j.succ).2))
      (hsub_int.const_mul (w a))]
    have hpt : ∀ x ∈ Set.uIoc a b,
        ‖w x * (m₂ x - m₁ x) - w a * (m₂ x - m₁ x)‖ ≤ (m₁ a - m₁ b) * (M + 1) := by
      intro x hx
      rw [Set.uIoc_of_le hab.le] at hx
      have hx_mem : x ∈ Set.Icc c d :=
        ⟨(Ω.pts_mem_Icc j.castSucc).1.trans hx.1.le, hx.2.trans (Ω.pts_mem_Icc j.succ).2⟩
      have hw_le : |w x - w a| ≤ m₁ a - m₁ b := by
        have h1 := (slope_unit_weight_props (m₁ x) (m₁ a)).2
        have h2 : m₁ b ≤ m₁ x := hm₁_anti hx_mem (Ω.pts_mem_Icc j.succ) hx.2
        have h3 : m₁ x ≤ m₁ a := hm₁_anti (Ω.pts_mem_Icc j.castSucc) hx_mem hx.1.le
        rw [abs_of_nonpos (sub_nonpos.mpr h3)] at h1
        linarith
      have hmd_le : |m₂ x - m₁ x| ≤ M + 1 := by
        have := hM x hx_mem; rw [Real.norm_eq_abs, abs_abs] at this; linarith
      have hfac : w x * (m₂ x - m₁ x) - w a * (m₂ x - m₁ x) =
          (w x - w a) * (m₂ x - m₁ x) := by ring
      rw [Real.norm_eq_abs, hfac, abs_mul]
      exact mul_le_mul hw_le hmd_le (abs_nonneg _)
        (sub_nonneg.mpr (hm₁_anti (Ω.pts_mem_Icc j.castSucc) (Ω.pts_mem_Icc j.succ) hab.le))
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab), hdx_eq] at hnorm
    linarith [(abs_le.mp hnorm).1]
  have hsum_err : -C / ((N + 1 : ℕ) : ℝ) ≤ ∫ x in c..d, w x * (m₂ x - m₁ x) := by
    rw [hsplit]
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ herr j
    rw [Finset.sum_sub_distrib] at h1
    have htel_m : ∑ j : Fin Ω.steps,
        -(m₁ (Ω.pts j.castSucc) - m₁ (Ω.pts j.succ)) * (M + 1) *
          ((d - c) / ((N + 1 : ℕ) : ℝ)) = -C / ((N + 1 : ℕ) : ℝ) := by
      have hfac : ∀ j : Fin Ω.steps,
          -(m₁ (Ω.pts j.castSucc) - m₁ (Ω.pts j.succ)) * (M + 1) *
            ((d - c) / ((N + 1 : ℕ) : ℝ)) =
          (m₁ (Ω.pts j.succ) - m₁ (Ω.pts j.castSucc)) *
            ((M + 1) * ((d - c) / ((N + 1 : ℕ) : ℝ))) := fun j ↦ by ring
      simp_rw [hfac, ← Finset.sum_mul, Ω.sum_sub_eq m₁]
      dsimp only [C]; field_simp [hN1_pos.ne']; ring
    linarith
  have hlt_eta : -η < -C / ((N + 1 : ℕ) : ℝ) := by
    rw [neg_div, neg_lt_neg_iff, div_lt_iff₀ hN1_pos]
    have hN_lt : C < ((N + 1 : ℕ) : ℝ) * η := by
      have h1 : C / η < ((N + 1 : ℕ) : ℝ) := lt_of_lt_of_le hN (by push_cast; linarith)
      exact (div_lt_iff₀ hη).mp h1
    linarith
  linarith

/-- Helper: pointwise tangent-line lower bound integrated on $[c, d]$ for two cavex functions. -/
private lemma concave_slope_weight_le_arcLength_diff {f₁ f₂ : ℝ → ℝ} {c d : ℝ}
    (hcav₁ : IsCavexOn f₁ c d) (hcav₂ : IsCavexOn f₂ c d) :
    (∫ x in c..d,
        (slopeAt f₁ c d x / Real.sqrt (1 + slopeAt f₁ c d x ^ 2)) *
          (slopeAt f₂ c d x - slopeAt f₁ c d x)) ≤
      (∫ x in c..d, Real.sqrt (1 + slopeAt f₂ c d x ^ 2)) -
        (∫ x in c..d, Real.sqrt (1 + slopeAt f₁ c d x ^ 2)) := by
  have hcd := hcav₁.1
  have hm₁_cont := slopeAt_continuousOn_of_cavex hcav₁
  have hm₂_cont := slopeAt_continuousOn_of_cavex hcav₂
  have hw_cont := unitSlopeWeight_continuousOn hcav₁
  set m₁ := slopeAt f₁ c d
  set m₂ := slopeAt f₂ c d
  set w : ℝ → ℝ := fun x ↦ m₁ x / Real.sqrt (1 + m₁ x ^ 2)
  have hpoint : ∀ x ∈ Set.Icc c d,
      w x * (m₂ x - m₁ x) ≤ Real.sqrt (1 + m₂ x ^ 2) - Real.sqrt (1 + m₁ x ^ 2) := fun x _ ↦ by
    linarith [(sqrt_one_add_sq_tangent_bound (m₁ x) (m₂ x)).1]
  have hint_le : ∫ x in c..d, w x * (m₂ x - m₁ x) ≤
      ∫ x in c..d, (Real.sqrt (1 + m₂ x ^ 2) - Real.sqrt (1 + m₁ x ^ 2)) := by
    refine intervalIntegral.integral_mono_on hcd.le
      ((hw_cont.mul (hm₂_cont.sub hm₁_cont)).intervalIntegrable_of_Icc hcd.le)
      (((continuousOn_const.add (hm₂_cont.pow 2)).sqrt.sub
        (continuousOn_const.add (hm₁_cont.pow 2)).sqrt).intervalIntegrable_of_Icc hcd.le)
      hpoint
  have hint_sub : (∫ x in c..d, Real.sqrt (1 + m₂ x ^ 2)) -
      (∫ x in c..d, Real.sqrt (1 + m₁ x ^ 2)) =
      ∫ x in c..d, (Real.sqrt (1 + m₂ x ^ 2) - Real.sqrt (1 + m₁ x ^ 2)) :=
    (intervalIntegral.integral_sub
      ((continuousOn_const.add (hm₂_cont.pow 2)).sqrt.intervalIntegrable_of_Icc hcd.le)
      ((continuousOn_const.add (hm₁_cont.pow 2)).sqrt.intervalIntegrable_of_Icc hcd.le)).symm
  linarith

/-- Corollary 5 (`Fig-5.pdf`, concave case): if $f_1, f_2$ are differentiable concave functions on
$[c, d]$ sharing endpoints $f_1(c) = f_2(c)$, $f_1(d) = f_2(d)$ with $f_1(x) \le f_2(x)$ on
$[c, d]$ (so the graph of $f_1$ lies inside the region bounded by the graph of $f_2$ and the
common chord), then $\mathcal{L}(f_1) \le \mathcal{L}(f_2)$. -/
theorem concave_inner_curve_shorter {f₁ f₂ : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (hconc₁ : ConcaveOn ℝ (Set.Icc c d) f₁) (hdiff₁ : DifferentiableOn ℝ f₁ (Set.Icc c d))
    (hconc₂ : ConcaveOn ℝ (Set.Icc c d) f₂) (hdiff₂ : DifferentiableOn ℝ f₂ (Set.Icc c d))
    (hc : f₁ c = f₂ c) (hd : f₁ d = f₂ d) (hle : ∀ x ∈ Set.Icc c d, f₁ x ≤ f₂ x) :
    graphArcLength f₁ c d ≤ graphArcLength f₂ c d := by
  have hcav₁ : IsCavexOn f₁ c d := ⟨hcd, Or.inr hconc₁, hdiff₁⟩
  have hcav₂ : IsCavexOn f₂ c d := ⟨hcd, Or.inr hconc₂, hdiff₂⟩
  rw [cavex_arcLength_integral_eq hcav₁, cavex_arcLength_integral_eq hcav₂]
  have h1 := concave_slope_weight_integral_nonneg hcd hconc₁ hdiff₁ hconc₂ hdiff₂ hc hd hle
  have h2 := concave_slope_weight_le_arcLength_diff hcav₁ hcav₂
  linarith

/-- Corollary 5 (`Fig-5.pdf`, strict concave case): if in addition $f_1(x_*) < f_2(x_*)$ for some
$x_* \in [c, d]$, then $\mathcal{L}(f_1) < \mathcal{L}(f_2)$. -/
theorem concave_inner_curve_strictly_shorter {f₁ f₂ : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (hconc₁ : ConcaveOn ℝ (Set.Icc c d) f₁) (hdiff₁ : DifferentiableOn ℝ f₁ (Set.Icc c d))
    (hconc₂ : ConcaveOn ℝ (Set.Icc c d) f₂) (hdiff₂ : DifferentiableOn ℝ f₂ (Set.Icc c d))
    (hc : f₁ c = f₂ c) (hd : f₁ d = f₂ d) (hle : ∀ x ∈ Set.Icc c d, f₁ x ≤ f₂ x)
    {x_star : ℝ} (hx_mem : x_star ∈ Set.Icc c d) (hstrict : f₁ x_star < f₂ x_star) :
    graphArcLength f₁ c d < graphArcLength f₂ c d := by
  have hle_len := concave_inner_curve_shorter hcd hconc₁ hdiff₁ hconc₂ hdiff₂ hc hd hle
  refine lt_of_le_of_ne hle_len fun heq ↦ ?_
  have hcav₁ : IsCavexOn f₁ c d := ⟨hcd, Or.inr hconc₁, hdiff₁⟩
  have hcav₂ : IsCavexOn f₂ c d := ⟨hcd, Or.inr hconc₂, hdiff₂⟩
  rw [cavex_arcLength_integral_eq hcav₁, cavex_arcLength_integral_eq hcav₂] at heq
  set m₁ := slopeAt f₁ c d
  set m₂ := slopeAt f₂ c d
  set w : ℝ → ℝ := fun x ↦ m₁ x / Real.sqrt (1 + m₁ x ^ 2)
  have hm₁_cont : ContinuousOn m₁ (Set.Icc c d) := slopeAt_continuousOn_of_cavex hcav₁
  have hm₂_cont : ContinuousOn m₂ (Set.Icc c d) := slopeAt_continuousOn_of_cavex hcav₂
  have hne_slope : ∃ x₀ ∈ Set.Icc c d, m₁ x₀ ≠ m₂ x₀ := by
    by_contra hall
    push Not at hall
    have hcx : c < x_star := lt_of_le_of_ne hx_mem.1 (by rintro rfl; linarith)
    have hm_sub_cont : ContinuousOn (fun x ↦ m₂ x - m₁ x) (Set.Icc c x_star) :=
      (hm₂_cont.sub hm₁_cont).mono (Set.Icc_subset_Icc le_rfl hx_mem.2)
    have hsub_int : IntervalIntegrable (fun x ↦ m₂ x - m₁ x) volume c x_star :=
      hm_sub_cont.intervalIntegrable_of_Icc hcx.le
    have hftc : ∫ x in c..x_star, (m₂ x - m₁ x) = (f₂ x_star - f₁ x_star) - (f₂ c - f₁ c) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcx.le
        ((hdiff₂.sub hdiff₁).mono (Set.Icc_subset_Icc le_rfl hx_mem.2)).continuousOn
        (fun x hx ↦ by
          have hx_oo : x ∈ Set.Ioo c d := ⟨hx.1, lt_of_lt_of_le hx.2 hx_mem.2⟩
          exact (hasDerivAt_slopeAt_of_cavex hcav₂ hx_oo).sub
            (hasDerivAt_slopeAt_of_cavex hcav₁ hx_oo))
        hsub_int
    have hzero : ∫ x in c..x_star, (m₂ x - m₁ x) = 0 := by
      have hcongr : Set.EqOn (fun x ↦ m₂ x - m₁ x) (fun _ ↦ 0) (Set.uIcc c x_star) := by
        intro x hx
        rw [Set.uIcc_of_le hcx.le] at hx
        have hx_ccd : x ∈ Set.Icc c d := ⟨hx.1, hx.2.trans hx_mem.2⟩
        simp [hall x hx_ccd]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    linarith
  obtain ⟨x₀, hx₀, hne₀⟩ := hne_slope
  have hw_cont : ContinuousOn w (Set.Icc c d) := unitSlopeWeight_continuousOn hcav₁
  set φ : ℝ → ℝ := fun x ↦
    Real.sqrt (1 + m₂ x ^ 2) - Real.sqrt (1 + m₁ x ^ 2) - w x * (m₂ x - m₁ x)
  have hφ_cont : ContinuousOn φ (Set.Icc c d) :=
    ((continuousOn_const.add (hm₂_cont.pow 2)).sqrt.sub
      (continuousOn_const.add (hm₁_cont.pow 2)).sqrt).sub (hw_cont.mul (hm₂_cont.sub hm₁_cont))
  have hφ_nn : ∀ x ∈ Set.Ioc c d, 0 ≤ φ x := fun x _ ↦
    (sqrt_one_add_sq_tangent_bound (m₁ x) (m₂ x)).1
  have hφ_pos0 : 0 < φ x₀ := (sqrt_one_add_sq_tangent_bound (m₁ x₀) (m₂ x₀)).2 hne₀
  have hφ_int_pos : 0 < ∫ x in c..d, φ x :=
    intervalIntegral.integral_pos hcd hφ_cont hφ_nn ⟨x₀, hx₀, hφ_pos0⟩
  have hint_w : 0 ≤ ∫ x in c..d, w x * (m₂ x - m₁ x) :=
    concave_slope_weight_integral_nonneg hcd hconc₁ hdiff₁ hconc₂ hdiff₂ hc hd hle
  have hsplit_φ : (∫ x in c..d, Real.sqrt (1 + m₂ x ^ 2)) -
      (∫ x in c..d, Real.sqrt (1 + m₁ x ^ 2)) =
      (∫ x in c..d, φ x) + (∫ x in c..d, w x * (m₂ x - m₁ x)) := by
    have hi1 : IntervalIntegrable (fun x ↦ Real.sqrt (1 + m₂ x ^ 2)) volume c d :=
      (continuousOn_const.add (hm₂_cont.pow 2)).sqrt.intervalIntegrable_of_Icc hcd.le
    have hi2 : IntervalIntegrable (fun x ↦ Real.sqrt (1 + m₁ x ^ 2)) volume c d :=
      (continuousOn_const.add (hm₁_cont.pow 2)).sqrt.intervalIntegrable_of_Icc hcd.le
    have hiw : IntervalIntegrable (fun x ↦ w x * (m₂ x - m₁ x)) volume c d :=
      (hw_cont.mul (hm₂_cont.sub hm₁_cont)).intervalIntegrable_of_Icc hcd.le
    rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_add
      ((hi1.sub hi2).sub hiw) hiw]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    change Real.sqrt (1 + m₂ x ^ 2) - Real.sqrt (1 + m₁ x ^ 2) =
      (Real.sqrt (1 + m₂ x ^ 2) - Real.sqrt (1 + m₁ x ^ 2) - w x * (m₂ x - m₁ x)) +
        w x * (m₂ x - m₁ x)
    ring
  linarith

/-- Helper: negating $f$ preserves `graphArcLength f c d`. -/
private lemma graphArcLength_neg (f : ℝ → ℝ) (c d : ℝ) :
    graphArcLength (-f) c d = graphArcLength f c d := by
  rw [graphArcLength_def, graphArcLength_def]
  congr 1
  simp only [eVariationOn, edist_dist, dist_graphCurve, Pi.neg_apply]
  congr 1 with p
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  ring

/-- Corollary 5 (`Fig-5.pdf`, convex case): if $f_1, f_2$ are differentiable convex functions on
$[c, d]$ sharing endpoints $f_1(c) = f_2(c)$, $f_1(d) = f_2(d)$ with $f_2(x) \le f_1(x)$ on
$[c, d]$ (so the graph of $f_1$ lies inside the region bounded by the graph of $f_2$ and the
common chord), then $\mathcal{L}(f_1) \le \mathcal{L}(f_2)$. -/
theorem convex_inner_curve_shorter {f₁ f₂ : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (hconv₁ : ConvexOn ℝ (Set.Icc c d) f₁) (hdiff₁ : DifferentiableOn ℝ f₁ (Set.Icc c d))
    (hconv₂ : ConvexOn ℝ (Set.Icc c d) f₂) (hdiff₂ : DifferentiableOn ℝ f₂ (Set.Icc c d))
    (hc : f₁ c = f₂ c) (hd : f₁ d = f₂ d) (hle : ∀ x ∈ Set.Icc c d, f₂ x ≤ f₁ x) :
    graphArcLength f₁ c d ≤ graphArcLength f₂ c d := by
  rw [← graphArcLength_neg f₁ c d, ← graphArcLength_neg f₂ c d]
  exact concave_inner_curve_shorter hcd hconv₁.neg hdiff₁.neg hconv₂.neg hdiff₂.neg
    (by simp [hc]) (by simp [hd]) (fun x hx ↦ neg_le_neg (hle x hx))

/-- Corollary 5 (`Fig-5.pdf`, strict convex case): if in addition $f_2(x_*) < f_1(x_*)$ for some
$x_* \in [c, d]$, then $\mathcal{L}(f_1) < \mathcal{L}(f_2)$. -/
theorem convex_inner_curve_strictly_shorter {f₁ f₂ : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (hconv₁ : ConvexOn ℝ (Set.Icc c d) f₁) (hdiff₁ : DifferentiableOn ℝ f₁ (Set.Icc c d))
    (hconv₂ : ConvexOn ℝ (Set.Icc c d) f₂) (hdiff₂ : DifferentiableOn ℝ f₂ (Set.Icc c d))
    (hc : f₁ c = f₂ c) (hd : f₁ d = f₂ d) (hle : ∀ x ∈ Set.Icc c d, f₂ x ≤ f₁ x)
    {x_star : ℝ} (hx_mem : x_star ∈ Set.Icc c d) (hstrict : f₂ x_star < f₁ x_star) :
    graphArcLength f₁ c d < graphArcLength f₂ c d := by
  rw [← graphArcLength_neg f₁ c d, ← graphArcLength_neg f₂ c d]
  exact concave_inner_curve_strictly_shorter hcd hconv₁.neg hdiff₁.neg hconv₂.neg hdiff₂.neg
    (by simp [hc]) (by simp [hd]) (fun x hx ↦ neg_le_neg (hle x hx)) hx_mem (neg_lt_neg hstrict)

/-! ### Corollaries 7 and 8: Circle Circumference $\mathcal{C} = 2\pi r$ and Equivalence of $\pi$ -/

/-- Circumference $\mathcal{C}$ of a Euclidean circle of radius $r$, defined as four times the
arc-length of the symmetric quarter-circle graph $y = \sqrt{r^2 - x^2}$ on
$[-r/\sqrt{2}, r/\sqrt{2}]$. -/
@[expose] noncomputable def circleCircumference (r : ℝ) : ℝ :=
  4 * graphArcLength (fun x ↦ Real.sqrt (r ^ 2 - x ^ 2)) (-r / Real.sqrt 2) (r / Real.sqrt 2)

/-- Helper: on $[-r/\sqrt{2}, r/\sqrt{2}]$ ($r > 0$), $r^2 - x^2 \ge r^2 / 2 > 0$. -/
private lemma quarterCircle_radicand_pos {r : ℝ} (hr : 0 < r) {x : ℝ}
    (hx : x ∈ Set.Icc (-r / Real.sqrt 2) (r / Real.sqrt 2)) :
    0 < r ^ 2 - x ^ 2 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have h1 : -r ≤ x * Real.sqrt 2 := (div_le_iff₀ hs2).mp hx.1
  have h2 : x * Real.sqrt 2 ≤ r := (le_div_iff₀ hs2).mp hx.2
  have hsq_le : (x * Real.sqrt 2) ^ 2 ≤ r ^ 2 := by nlinarith
  have hx2 : 2 * x ^ 2 ≤ r ^ 2 := by
    calc
      2 * x ^ 2 = (x * Real.sqrt 2) ^ 2 := by rw [mul_pow, hsq2]; ring
      _ ≤ r ^ 2 := hsq_le
  nlinarith [sq_pos_of_pos hr]

/-- Helper: derivative of $x \mapsto \sqrt{r^2 - x^2}$ at $x \in [-r/\sqrt{2}, r/\sqrt{2}]$. -/
private lemma hasDerivAt_quarterCircle {r : ℝ} (hr : 0 < r) {x : ℝ}
    (hx : x ∈ Set.Icc (-r / Real.sqrt 2) (r / Real.sqrt 2)) :
    HasDerivAt (fun t ↦ Real.sqrt (r ^ 2 - t ^ 2)) (-x / Real.sqrt (r ^ 2 - x ^ 2)) x := by
  have hpos := quarterCircle_radicand_pos hr hx
  have hinner : HasDerivAt (fun t : ℝ ↦ r ^ 2 - t ^ 2) (-2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_sub (r ^ 2)
  have hsqrt := hinner.sqrt hpos.ne'
  convert hsqrt using 1
  have hs : Real.sqrt (r ^ 2 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hs]

/-- The quarter-circle graph $y = \sqrt{r^2 - x^2}$ on $[-r/\sqrt{2}, r/\sqrt{2}]$ is a strictly
cavex segment. -/
theorem quarterCircle_strictCavex {r : ℝ} (hr : 0 < r) :
    IsStrictCavexOn (fun x ↦ Real.sqrt (r ^ 2 - x ^ 2)) (-r / Real.sqrt 2) (r / Real.sqrt 2) := by
  set c := -r / Real.sqrt 2
  set d := r / Real.sqrt 2
  set f : ℝ → ℝ := fun x ↦ Real.sqrt (r ^ 2 - x ^ 2)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hcd : c < d := div_lt_div_of_pos_right (by linarith) hs2
  have hdiff : DifferentiableOn ℝ f (Set.Icc c d) := fun x hx ↦
    (hasDerivAt_quarterCircle hr hx).differentiableAt.differentiableWithinAt
  have hm_anti : StrictAntiOn (fun x ↦ -x / Real.sqrt (r ^ 2 - x ^ 2)) (Set.Icc c d) := by
    intro u hu v hv huv
    have hpu := Real.sqrt_pos.mpr (quarterCircle_radicand_pos hr hu)
    have hpv := Real.sqrt_pos.mpr (quarterCircle_radicand_pos hr hv)
    have hsqu : Real.sqrt (r ^ 2 - u ^ 2) ^ 2 = r ^ 2 - u ^ 2 :=
      Real.sq_sqrt (quarterCircle_radicand_pos hr hu).le
    have hsqv : Real.sqrt (r ^ 2 - v ^ 2) ^ 2 = r ^ 2 - v ^ 2 :=
      Real.sq_sqrt (quarterCircle_radicand_pos hr hv).le
    dsimp only
    rw [div_lt_div_iff₀ hpv hpu]
    suffices h : u * Real.sqrt (r ^ 2 - v ^ 2) < v * Real.sqrt (r ^ 2 - u ^ 2) by linarith
    by_cases hneg : v * Real.sqrt (r ^ 2 - u ^ 2) ≤ 0
    · have hv0 : v ≤ 0 := nonpos_of_mul_nonpos_left hneg hpu
      have hu0 : u < 0 := lt_of_lt_of_le huv hv0
      have hsq_lt : (v * Real.sqrt (r ^ 2 - u ^ 2)) ^ 2 < (u * Real.sqrt (r ^ 2 - v ^ 2)) ^ 2 := by
        calc
          (v * Real.sqrt (r ^ 2 - u ^ 2)) ^ 2 = v ^ 2 * (r ^ 2 - u ^ 2) := by
            rw [mul_pow, hsqu]
          _ < u ^ 2 * (r ^ 2 - v ^ 2) := by
            have : v ^ 2 < u ^ 2 := by nlinarith
            nlinarith [sq_pos_of_pos hr]
          _ = (u * Real.sqrt (r ^ 2 - v ^ 2)) ^ 2 := by rw [mul_pow, hsqv]
      nlinarith [mul_neg_of_neg_of_pos hu0 hpv, mul_nonpos_of_nonpos_of_nonneg hv0 hpu.le]
    · push Not at hneg
      have hv0 : 0 < v := pos_of_mul_pos_left hneg hpu.le
      by_cases hu0 : u ≤ 0
      · exact (mul_nonpos_of_nonpos_of_nonneg hu0 hpv.le).trans_lt hneg
      · push Not at hu0
        have hsq_lt : (u * Real.sqrt (r ^ 2 - v ^ 2)) ^ 2 <
            (v * Real.sqrt (r ^ 2 - u ^ 2)) ^ 2 := by
          calc
            (u * Real.sqrt (r ^ 2 - v ^ 2)) ^ 2 = u ^ 2 * (r ^ 2 - v ^ 2) := by
              rw [mul_pow, hsqv]
            _ < v ^ 2 * (r ^ 2 - u ^ 2) := by
              have : u ^ 2 < v ^ 2 := by nlinarith
              nlinarith [sq_pos_of_pos hr]
            _ = (v * Real.sqrt (r ^ 2 - u ^ 2)) ^ 2 := by rw [mul_pow, hsqu]
        nlinarith [mul_pos hu0 hpv]
  have hconc_lt : ∀ u ∈ Set.Icc c d, ∀ v ∈ Set.Icc c d, u < v →
      ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
        a • f u + b • f v < f (a * u + b * v) := by
    intro u hu v hv huv a b ha hb hab
    let t := a * u + b * v
    have ht : t = a * u + b * v := rfl
    have hut_eq : t - u = b * (v - u) := by rw [ht]; linear_combination u * hab
    have htv_eq : v - t = a * (v - u) := by rw [ht]; linear_combination -v * hab
    have htc_eq : t - c = a * (u - c) + b * (v - c) := by rw [ht]; linear_combination c * hab
    have htd_eq : d - t = a * (d - u) + b * (d - v) := by rw [ht]; linear_combination -d * hab
    have hut : u < t := by linarith [mul_pos hb (sub_pos.mpr huv)]
    have htv : t < v := by linarith [mul_pos ha (sub_pos.mpr huv)]
    have ht_mem : t ∈ Set.Icc c d :=
      ⟨by nlinarith [hu.1, hv.1], by nlinarith [hu.2, hv.2]⟩
    obtain ⟨ξ₁, hξ₁, hm1⟩ := exists_hasDerivAt_eq_slope f
      (f' := fun x ↦ -x / Real.sqrt (r ^ 2 - x ^ 2)) hut
      (hdiff.mono (Set.Icc_subset_Icc hu.1 ht_mem.2)).continuousOn
      (fun x hx ↦ hasDerivAt_quarterCircle hr
        ⟨hu.1.trans hx.1.le, hx.2.le.trans ht_mem.2⟩)
    obtain ⟨ξ₂, hξ₂, hm2⟩ := exists_hasDerivAt_eq_slope f
      (f' := fun x ↦ -x / Real.sqrt (r ^ 2 - x ^ 2)) htv
      (hdiff.mono (Set.Icc_subset_Icc ht_mem.1 hv.2)).continuousOn
      (fun x hx ↦ hasDerivAt_quarterCircle hr
        ⟨ht_mem.1.trans hx.1.le, hx.2.le.trans hv.2⟩)
    have hξ₁_mem : ξ₁ ∈ Set.Icc c d := ⟨hu.1.trans hξ₁.1.le, hξ₁.2.le.trans ht_mem.2⟩
    have hξ₂_mem : ξ₂ ∈ Set.Icc c d := ⟨ht_mem.1.trans hξ₂.1.le, hξ₂.2.le.trans hv.2⟩
    have hslope_gt : (f v - f t) / (v - t) < (f t - f u) / (t - u) := by
      rw [← hm1, ← hm2]
      exact hm_anti hξ₁_mem hξ₂_mem (hξ₁.2.trans hξ₂.1)
    rw [div_lt_div_iff₀ (sub_pos.mpr htv) (sub_pos.mpr hut)] at hslope_gt
    have ha_eq : a = (v - t) / (v - u) :=
      (eq_div_iff (sub_pos.mpr huv).ne').mpr htv_eq.symm
    have hb_eq : b = (t - u) / (v - u) :=
      (eq_div_iff (sub_pos.mpr huv).ne').mpr hut_eq.symm
    have hcomb : (v - t) / (v - u) * u + (t - u) / (v - u) * v = t := by
      rw [← ha_eq, ← hb_eq, ← ht]
    rw [ha_eq, hb_eq, smul_eq_mul, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_lt_iff₀ (sub_pos.mpr huv)]
    rw [hcomb]
    nlinarith
  have hconc : StrictConcaveOn ℝ (Set.Icc c d) f := by
    refine ⟨convex_Icc c d, fun u hu v hv huv a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul] at hconc_lt ⊢
    rcases lt_or_gt_of_ne huv with huv_lt | hvu_lt
    · exact hconc_lt u hu v hv huv_lt a b ha hb hab
    · have hsym := hconc_lt v hv u hu hvu_lt b a hb ha (by linarith)
      have hcomm1 : b * f v + a * f u = a * f u + b * f v := add_comm _ _
      have hcomm2 : b * v + a * u = a * u + b * v := add_comm _ _
      rw [hcomm1, hcomm2] at hsym
      linarith
  exact ⟨hcd, Or.inr hconc, hdiff⟩

/-- The arc-length of the symmetric quarter-circle graph $y = \sqrt{r^2 - x^2}$ on
$[-r/\sqrt{2}, r/\sqrt{2}]$ equals $\pi r / 2$. -/
theorem quarterCircle_arcLength_eq {r : ℝ} (hr : 0 < r) :
    graphArcLength (fun x ↦ Real.sqrt (r ^ 2 - x ^ 2)) (-r / Real.sqrt 2) (r / Real.sqrt 2) =
      Real.pi * r / 2 := by
  have hcav := (quarterCircle_strictCavex hr).isCavexOn
  rw [cavex_arcLength_integral_eq hcav]
  set c := -r / Real.sqrt 2
  set d := r / Real.sqrt 2
  set f : ℝ → ℝ := fun x ↦ Real.sqrt (r ^ 2 - x ^ 2)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hcd : c < d := div_lt_div_of_pos_right (by linarith) hs2
  have hcongr : Set.EqOn (fun x ↦ Real.sqrt (1 + slopeAt f c d x ^ 2))
      (fun x ↦ r / Real.sqrt (r ^ 2 - x ^ 2)) (Set.uIcc c d) := by
    intro x hx
    rw [Set.uIcc_of_le hcd.le] at hx
    have hsl : slopeAt f c d x = -x / Real.sqrt (r ^ 2 - x ^ 2) :=
      (hasDerivAt_quarterCircle hr hx).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hcd x hx)
    have hpos := quarterCircle_radicand_pos hr hx
    have hsq : Real.sqrt (r ^ 2 - x ^ 2) ^ 2 = r ^ 2 - x ^ 2 := Real.sq_sqrt hpos.le
    dsimp only
    rw [hsl]
    have h1 : 1 + (-x / Real.sqrt (r ^ 2 - x ^ 2)) ^ 2 = r ^ 2 / (r ^ 2 - x ^ 2) := by
      rw [div_pow, hsq]; field_simp [hpos.ne']; ring
    rw [h1, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le]
  rw [intervalIntegral.integral_congr hcongr]
  have hprim : ∀ x ∈ Set.Ioo c d,
      HasDerivAt (fun t ↦ r * Real.arcsin (t / r)) (r / Real.sqrt (r ^ 2 - x ^ 2)) x := by
    intro x hx
    have hx_mem : x ∈ Set.Icc c d := ⟨hx.1.le, hx.2.le⟩
    have hpos := quarterCircle_radicand_pos hr hx_mem
    have hlt1 : x / r < 1 := by
      rw [div_lt_one hr]
      have : x ≤ r / Real.sqrt 2 := hx.2.le
      have h1 : r / Real.sqrt 2 < r := by
        rw [div_lt_iff₀ hs2]
        have hs2_gt : (1 : ℝ) < Real.sqrt 2 :=
          Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one one_lt_two)
        nlinarith
      linarith
    have hgt1 : -1 < x / r := by
      rw [lt_div_iff₀ hr]
      have : -r / Real.sqrt 2 ≤ x := hx.1.le
      have h1 : -r < -r / Real.sqrt 2 := by
        rw [lt_div_iff₀ hs2]
        have hs2_gt : (1 : ℝ) < Real.sqrt 2 :=
          Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one one_lt_two)
        nlinarith
      linarith
    have hdiv : HasDerivAt (fun t ↦ t / r) (1 / r) x := by
      simpa using (hasDerivAt_id x).div_const r
    have hcomp := ((Real.hasDerivAt_arcsin hgt1.ne' hlt1.ne).comp x hdiv).const_mul r
    dsimp only [Function.comp_def] at hcomp
    convert hcomp using 1
    have h1 : 1 - (x / r) ^ 2 = (r ^ 2 - x ^ 2) / r ^ 2 := by field_simp [hr.ne']
    rw [h1, Real.sqrt_div hpos.le, Real.sqrt_sq hr.le]
    have hs : Real.sqrt (r ^ 2 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hr.ne', hs]
  have hint_r : IntervalIntegrable (fun x ↦ r / Real.sqrt (r ^ 2 - x ^ 2)) volume c d := by
    have hcont : ContinuousOn (fun x ↦ r / Real.sqrt (r ^ 2 - x ^ 2)) (Set.Icc c d) :=
      continuousOn_const.div ((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt)
        (fun x hx ↦ (Real.sqrt_pos.mpr (quarterCircle_radicand_pos hr hx)).ne')
    exact hcont.intervalIntegrable_of_Icc hcd.le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd.le
    ((continuous_const.mul (Real.continuous_arcsin.comp (continuous_id.div_const r))).continuousOn)
    hprim hint_r]
  dsimp only [Pi.mul_apply, Function.comp_def, id_eq]
  have hd_div : d / r = 1 / Real.sqrt 2 := by dsimp only [d]; field_simp [hr.ne']
  have hc_div : c / r = -(1 / Real.sqrt 2) := by dsimp only [c]; field_simp [hr.ne']
  have hasin_pos : Real.arcsin (1 / Real.sqrt 2) = Real.pi / 4 := by
    have h12 : (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      rw [div_eq_div_iff hs2.ne' two_ne_zero]; nlinarith [hsq2]
    rw [h12, ← Real.sin_pi_div_four]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [hd_div, hc_div, Real.arcsin_neg, hasin_pos]
  ring

/-- Corollary 7: the circumference of a circle of radius $r > 0$ is
$\mathcal{C} = 2\pi r$. -/
theorem circle_circumference_formula {r : ℝ} (hr : 0 < r) :
    circleCircumference r = 2 * Real.pi * r := by
  rw [circleCircumference, quarterCircle_arcLength_eq hr]
  ring

/-- Corollary 7 (polygon characterization): for any $k \ge 3$ and $r > 0$,
$\mathrm{LUB}(\{P_n^L\}) = \mathrm{GLB}(\{P_n^U\}) = \mathcal{C} = 2\pi r$. -/
theorem circle_circumference_eq_sSup_sInf_perimeters {k : ℕ} (hk : 3 ≤ k) {r : ℝ} (hr : 0 < r) :
    sSup (Set.range (inscribedPerimeter k r)) = circleCircumference r ∧
      sInf (Set.range (circumscribedPerimeter k r)) = circleCircumference r := by
  obtain ⟨hAL, hAU, _⟩ := tendsto_areas_and_nested_unique hk hr
  have hmonoP := (inscribedPerimeter_and_area_strictMono hk hr).1.monotone
  have hantiP := (circumscribedPerimeter_and_area_strictAnti hk hr).1.antitone
  have hPL_lim : Tendsto (inscribedPerimeter k r) atTop (𝓝 (2 * Real.pi * r)) := by
    have hAL_shift : Tendsto (fun n ↦ inscribedArea k r (n + 1)) atTop (𝓝 (circleArea r)) :=
      hAL.comp (tendsto_add_atTop_nat 1)
    have h1 : Tendsto (fun n ↦ 2 * inscribedArea k r (n + 1) / r) atTop
        (𝓝 (2 * circleArea r / r)) :=
      (tendsto_const_nhds.mul hAL_shift).div_const r
    have h2 : (fun n ↦ 2 * inscribedArea k r (n + 1) / r) = inscribedPerimeter k r := by
      ext n; rw [inscribedArea_succ_eq]; field_simp [hr.ne']
    rw [h2, circleArea_eq_pi_mul_sq hr.le] at h1
    have h3 : 2 * (Real.pi * r ^ 2) / r = 2 * Real.pi * r := by field_simp [hr.ne']
    rwa [h3] at h1
  have hPU_lim : Tendsto (circumscribedPerimeter k r) atTop (𝓝 (2 * Real.pi * r)) := by
    have h1 : Tendsto (fun n ↦ 2 * circumscribedArea k r n / r) atTop (𝓝 (2 * circleArea r / r)) :=
      (tendsto_const_nhds.mul hAU).div_const r
    have h2 : (fun n ↦ 2 * circumscribedArea k r n / r) = circumscribedPerimeter k r := by
      ext n; rw [circumscribedArea_def]; field_simp [hr.ne']
    rw [h2, circleArea_eq_pi_mul_sq hr.le] at h1
    have h3 : 2 * (Real.pi * r ^ 2) / r = 2 * Real.pi * r := by field_simp [hr.ne']
    rwa [h3] at h1
  have hbddL : BddAbove (Set.range (inscribedPerimeter k r)) := by
    refine ⟨2 * Real.pi * r, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hA := (area_sandwich_bounds hk hr (n + 1)).1.le
    rw [inscribedArea_succ_eq, circleArea_eq_pi_mul_sq hr.le] at hA
    nlinarith
  have hbddU : BddBelow (Set.range (circumscribedPerimeter k r)) := by
    refine ⟨2 * Real.pi * r, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hA := (area_sandwich_bounds hk hr n).2.1.le
    rw [circumscribedArea_def, circleArea_eq_pi_mul_sq hr.le] at hA
    nlinarith
  rw [circle_circumference_formula hr]
  exact ⟨tendsto_nhds_unique (tendsto_atTop_ciSup hmonoP hbddL) hPL_lim,
    tendsto_nhds_unique (tendsto_atTop_ciInf hantiP hbddU) hPU_lim⟩

/-! ### Corollary 8: Equivalence of the Two Classical Definitions of $\pi$ -/

/-- Corollary 8 (exact equality): for every radius $r > 0$,
$\pi = \mathcal{A}/r^2 = \mathcal{C}/(2r)$. -/
theorem area_ratio_eq_circumference_ratio_eq_pi {r : ℝ} (hr : 0 < r) :
    circleArea r / r ^ 2 = Real.pi ∧ circleCircumference r / (2 * r) = Real.pi := by
  refine ⟨(circleArea_div_radius_sq_eq (le_refl 3) hr).2.2, ?_⟩
  rw [circle_circumference_formula hr]
  field_simp [hr.ne']

/-- Corollary 8 (equivalence): the statements "the ratio $\mathcal{A}/r^2$ is a constant
independent of $r > 0$" and "the ratio $\mathcal{C}/(2r)$ is a constant independent of $r > 0$"
are logically equivalent (both hold with the common constant $\pi$). -/
theorem area_ratio_const_iff_circumference_ratio_const :
    (∃ c₁ : ℝ, ∀ r : ℝ, 0 < r → circleArea r / r ^ 2 = c₁) ↔
      (∃ c₂ : ℝ, ∀ r : ℝ, 0 < r → circleCircumference r / (2 * r) = c₂) :=
  ⟨fun _ ↦ ⟨Real.pi, fun _ hr ↦ (area_ratio_eq_circumference_ratio_eq_pi hr).2⟩,
   fun _ ↦ ⟨Real.pi, fun _ hr ↦ (area_ratio_eq_circumference_ratio_eq_pi hr).1⟩⟩

end Papers.arxiv_2104_09788
