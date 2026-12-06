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

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Counterexamples for Compiled-Source Discrepancies (`README.md#formalization-notes`)

Provides compiling, `sorry`-free counterexamples on the canonical carriers of
`Papers.arxiv_2104_09788` demonstrating the four minor omissions/discrepancies in the compiled
LaTeX manuscript (`pi-rnl-rev_3.tex`, `arXiv:2104.09788v1`):

1. `erratum_eq_A_missing_sector_factor`: Eq. (8) (`pi-rnl-rev_3.tex:82`) states
   $\delta_n^L, \delta_n^U \le \frac{1}{2}(a_n + b_n) L_n$, omitting the sector-count factor $2^n k$
   (since $2^n k \cdot \frac{1}{2}(a_n + b_n) L_n = \frac{1}{2}(a_n + b_n) P_n^L$). For $k = 4$,
   $r = 1$, $n = 0$, $\delta_0^U = A_0^U - \mathcal{A} = 4 - \pi > 0.85 > 0.5 =
   \frac{1}{2}(a_0 + b_0) L_0$.
2. `erratum_inscribedArea_stage_index`: Lines 73 and 84 of `pi-rnl-rev_3.tex` identify
   $r P_n^L / 2$ with the stage-$n$ inscribed area $A_n^L$ (and $A_n^L / r^2$ with $P_n^L / (2r)$),
   whereas $r P_n^L / 2$ is the stage-$(n+1)$ inscribed area $A_{n+1}^L$ and the true stage-$n$
   inscribed area is $A_n^L = \frac{1}{2}(r - b_n) P_n^L$ (e.g., for $k = 4$, $r = 1$, $n = 0$,
   $A_0^L = 2 \ne 2\sqrt{2} = r P_0^L / 2 = A_1^L$).
3. `erratum_affine_cavex_non_strict`: Lemma 2, Corollary 2, and Corollary 4 assert strict
   inequalities for general "cavex" (convex or concave) segments, whereas the affine cavex segment
   $f(x) = 0$ on $[0, 1]$ (explicitly noted in Theorem 2 at line 145) satisfies
   $S(\Omega) = T(\Omega) = \mathcal{L} = 1$ for every partition $\Omega$.
4. `erratum_theorem2_requires_mesh_zero`: Theorem 2 (`pi-rnl-rev_3.tex:141-146`)
   assumes only an infinite strictly nested chain $\Omega_1 \subset \Omega_2 \subset \cdots$
   without $\mathrm{mesh}(\Omega_n) \to 0$. On the strictly convex segment $f(x) = x^2$ on $[0, 1]$
   with $\Omega_n = \{0 < 2^{-(n+1)} < 2^{-n} < \dots < 1/2 < 1\}$, $\Omega_n$ refines strictly
   at every step while keeping $\mathrm{mesh}(\Omega_n) = 1/2$, and
   $\lim_{n \to \infty} S(\Omega_n) < \mathcal{L}(x^2; [0, 1])$.
-/

public section

namespace Papers.arxiv_2104_09788

open Real Filter Topology Set

/-! ### Erratum 1: Missing Sector-Count Factor $2^n k$ in Eq. (8) -/

/-- Counterexample to the literal inequality $\delta_n^U \le \frac{1}{2}(a_n + b_n) L_n$ in
Eq. (8) (`pi-rnl-rev_3.tex:82`): for $k = 4$, $r = 1$, $n = 0$, the upper area
deficit is $\delta_0^U = 4 - \pi > 0.85$, whereas $\frac{1}{2}(a_0 + b_0) L_0 = 1/2$. -/
theorem erratum_eq_A_missing_sector_factor :
    ¬ (circumscribedArea 4 1 0 - circleArea 1 ≤
        (1 / 2) * (tangentHeight 4 1 0 + apothemDeficit 4 1 0) * inscribedSide 4 1 0) := by
  have hang : polyHalfAngle 4 0 = Real.pi / 4 := by
    rw [polyHalfAngle_def]; norm_num
  have hcos : Real.cos (polyHalfAngle 4 0) = Real.sqrt 2 / 2 := by
    rw [hang, Real.cos_pi_div_four]
  have hsin : Real.sin (polyHalfAngle 4 0) = Real.sqrt 2 / 2 := by
    rw [hang, Real.sin_pi_div_four]
  have htan : Real.tan (polyHalfAngle 4 0) = 1 := by
    rw [hang, Real.tan_pi_div_four]
  have hAU : circumscribedArea 4 1 0 = 4 := by
    rw [circumscribedArea_def, circumscribedPerimeter_def, circumscribedSide_def, htan]
    norm_num
  have hA : circleArea 1 = Real.pi := by
    rw [circleArea_eq_pi_mul_sq zero_le_one]; ring
  have hL : inscribedSide 4 1 0 = Real.sqrt 2 := by
    rw [inscribedSide_def, hsin]; ring
  have hb : apothemDeficit 4 1 0 = 1 - Real.sqrt 2 / 2 := by
    rw [apothemDeficit_def, hcos]; ring
  have ha : tangentHeight 4 1 0 = Real.sqrt 2 - 1 := by
    rw [tangentHeight_def, hcos]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hs2]
    nlinarith
  have hrhs : (1 / 2) * (tangentHeight 4 1 0 + apothemDeficit 4 1 0) * inscribedSide 4 1 0 =
      1 / 2 := by
    rw [ha, hb, hL]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    nlinarith
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  rw [hAU, hA, hrhs]
  linarith

/-! ### Erratum 2: Stage-Index Shift in Inscribed Polygon Area (`pi-rnl-rev_3.tex:73,84`) -/

/-- Counterexample to the stage-index identification $A_n^L = r P_n^L / 2$
(`pi-rnl-rev_3.tex:73,84`): for $k = 4$, $r = 1$, $n = 0$ (the unit-circle inscribed square),
$A_0^L = 2$, whereas $r P_0^L / 2 = 2\sqrt{2} = A_1^L$ (the inscribed regular octagon). -/
theorem erratum_inscribedArea_stage_index :
    inscribedArea 4 1 0 = 2 ∧
      1 * inscribedPerimeter 4 1 0 / 2 = 2 * Real.sqrt 2 ∧
      inscribedArea 4 1 0 ≠ 1 * inscribedPerimeter 4 1 0 / 2 ∧
      inscribedArea 4 1 1 = 1 * inscribedPerimeter 4 1 0 / 2 := by
  have hang : polyHalfAngle 4 0 = Real.pi / 4 := by
    rw [polyHalfAngle_def]; norm_num
  have hcos : Real.cos (polyHalfAngle 4 0) = Real.sqrt 2 / 2 := by
    rw [hang, Real.cos_pi_div_four]
  have hsin : Real.sin (polyHalfAngle 4 0) = Real.sqrt 2 / 2 := by
    rw [hang, Real.sin_pi_div_four]
  have hP0 : inscribedPerimeter 4 1 0 = 4 * Real.sqrt 2 := by
    rw [inscribedPerimeter_def, inscribedSide_def, hsin]; ring
  have hb0 : apothemDeficit 4 1 0 = 1 - Real.sqrt 2 / 2 := by
    rw [apothemDeficit_def, hcos]; ring
  have hA0 : inscribedArea 4 1 0 = 2 := by
    rw [inscribedArea_def, hb0, hP0]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    linarith
  have hrP : 1 * inscribedPerimeter 4 1 0 / 2 = 2 * Real.sqrt 2 := by
    rw [hP0]; ring
  have hne : inscribedArea 4 1 0 ≠ 1 * inscribedPerimeter 4 1 0 / 2 := by
    rw [hA0, hrP]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    intro h
    have h2 : (2 : ℝ) ^ 2 = (2 * Real.sqrt 2) ^ 2 := congrArg (· ^ 2) h
    nlinarith
  exact ⟨hA0, hrP, hne, inscribedArea_succ_eq 4 1 0⟩

/-! ### Erratum 3: Non-Strict Inequalities on Affine Cavex Segments -/

/-- The zero function $f(x) = 0$ on $[0, 1]$ is a cavex segment (`IsCavexOn`) with derivative $0$
everywhere, and satisfies $S(\Omega) = T(\Omega) = \mathcal{L} = 1$ for every partition $\Omega$
(refuting strictness in Lemma 2, Corollary 2, and Corollary 4 without strict
convexity/concavity). -/
theorem erratum_affine_cavex_non_strict :
    IsCavexOn (fun _ : ℝ ↦ (0 : ℝ)) 0 1 ∧
      ∀ Ω : IntervalPartition 0 1,
        secantMeasure (fun _ : ℝ ↦ (0 : ℝ)) Ω = 1 ∧
          tangentMeasure (fun _ : ℝ ↦ (0 : ℝ)) Ω = 1 ∧
          graphArcLength (fun _ : ℝ ↦ (0 : ℝ)) 0 1 = 1 := by
  let f : ℝ → ℝ := fun _ ↦ 0
  have hf : IsCavexOn f 0 1 :=
    ⟨zero_lt_one, Or.inl (convexOn_const 0 (convex_Icc 0 1)), differentiableOn_const 0⟩
  have hS : ∀ Ω : IntervalPartition 0 1, secantMeasure f Ω = 1 := by
    intro Ω
    rw [secantMeasure_def, polygonalLength_def]
    have hterm : ∀ j : Fin Ω.steps,
        dist (graphCurve f (Ω.pts j.castSucc)) (graphCurve f (Ω.pts j.succ)) =
          Ω.pts j.succ - Ω.pts j.castSucc := by
      intro j
      rw [dist_graphCurve]
      have hle := (Ω.strictMono (@Fin.castSucc_lt_succ _ j)).le
      have hsq : (Ω.pts j.castSucc - Ω.pts j.succ) ^ 2 +
          (f (Ω.pts j.castSucc) - f (Ω.pts j.succ)) ^ 2 =
          (Ω.pts j.succ - Ω.pts j.castSucc) ^ 2 := by
        dsimp only [f]; ring
      rw [hsq, Real.sqrt_sq (sub_nonneg.mpr hle)]
    simp_rw [hterm]
    rw [Ω.sum_sub_eq (fun x ↦ x)]
    norm_num
  have hT : ∀ Ω : IntervalPartition 0 1, tangentMeasure f Ω = 1 := by
    intro Ω
    have hsub := (tangentMeasure_sub_secantMeasure_le hf Ω).2
    have hge := secantMeasure_le_tangentMeasure f Ω
    have hsl0 : slopeAt f 0 1 0 = 0 := by
      rw [slopeAt_def]
      exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)
    have hsl1 : slopeAt f 0 1 1 = 0 := by
      rw [slopeAt_def]
      exact (hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩)
    rw [hsl0, hsl1, hS Ω] at hsub
    rw [hS Ω] at hge
    simp only [sub_self, abs_zero, mul_zero] at hsub
    linarith
  have hL : graphArcLength f 0 1 = 1 := by
    let Ω₀ := trivialPartition 0 1 zero_lt_one
    obtain ⟨h1, h2⟩ := (cavex_rectifiable_and_sandwich hf).2 Ω₀
    rw [hS Ω₀] at h1
    rw [hT Ω₀] at h2
    linarith
  exact ⟨hf, fun Ω ↦ ⟨hS Ω, hT Ω, hL⟩⟩

/-! ### Erratum 4: Strictly Nested Partitions Without $\mathrm{mesh}(\Omega_n) \to 0$ -/

/-- Counterexample partition sequence $\Omega_n = \{0 < 2^{-(n+1)} < \dots < 1/2 < 1\}$ of
$[0, 1]$: strictly nested (`strictRefines (Ω n) (Ω (n + 1))`), yet
$\mathrm{mesh}(\Omega_n) = 1/2 \not\to 0$. -/
noncomputable def nonVanishingMeshPartition (n : ℕ) : IntervalPartition 0 1 where
  steps := n + 2
  steps_pos := by omega
  pts := fun i : Fin (n + 3) ↦
    if i.1 = 0 then 0 else if i.1 = n + 2 then 1 else (1 / 2 : ℝ) ^ (n + 2 - i.1)
  strictMono := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    by_cases h0 : i.1 = 0
    · simp only [Fin.val_castSucc, h0, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
        and_false]
      split_ifs with h1
      · norm_num
      · positivity
    · by_cases hlast : i.1 = n + 1
      · simp only [Fin.val_castSucc, hlast, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, Fin.val_succ]
        have hne : n + 1 ≠ n + 2 := by omega
        simp only [hne, ↓reduceIte, show n + 2 - (n + 1) = 1 by omega, pow_one]
        norm_num
      · have hne1 : i.1 ≠ n + 2 := by omega
        have hne2 : i.1 + 1 ≠ 0 := by omega
        have hne3 : i.1 + 1 ≠ n + 2 := by omega
        simp only [Fin.val_castSucc, h0, hne1, ↓reduceIte, Fin.val_succ, hne2, hne3]
        exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  left_eq := rfl
  right_eq := by simp

/-- Left sub-partition of `nonVanishingMeshPartition n` on $[0, 1 / 2]$. -/
private noncomputable def nonVanishingLeftPartition (n : ℕ) : IntervalPartition 0 (1 / 2) where
  steps := n + 1
  steps_pos := Nat.succ_pos n
  pts := fun i : Fin (n + 2) ↦ (nonVanishingMeshPartition n).pts i.castSucc
  strictMono := fun _ _ hij ↦
    (nonVanishingMeshPartition n).strictMono (Fin.castSucc_lt_castSucc_iff.mpr hij)
  left_eq := (nonVanishingMeshPartition n).left_eq
  right_eq := by
    have h1 : (Fin.last (n + 1)).castSucc.1 ≠ 0 := by simp
    have h2 : (Fin.last (n + 1)).castSucc.1 ≠ n + 2 := by simp
    simp only [nonVanishingMeshPartition, h1, h2, ↓reduceIte]
    simp [show n + 2 - (n + 1) = 1 by omega]

/-- Counterexample to Theorem 2 (`pi-rnl-rev_3.tex:141-146`) without the hypothesis
$\mathrm{mesh}(\Omega_n) \to 0$: on the strictly convex segment $f(x) = x^2$ on $[0, 1]$, the
strictly nested chain $\Omega_n = \{0 < 2^{-(n+1)} < \dots < 1/2 < 1\}$ has
$\lim_{n \to \infty} S(\Omega_n) < \mathcal{L}(x^2; [0, 1])$. -/
theorem erratum_theorem2_requires_mesh_zero :
    IsStrictCavexOn (fun x : ℝ ↦ x ^ 2) 0 1 ∧
      (∀ n : ℕ, strictRefines (nonVanishingMeshPartition n) (nonVanishingMeshPartition (n + 1))) ∧
      ∃ L_lim : ℝ,
        Tendsto (fun n ↦ secantMeasure (fun x : ℝ ↦ x ^ 2) (nonVanishingMeshPartition n))
          atTop (𝓝 L_lim) ∧
        L_lim < graphArcLength (fun x : ℝ ↦ x ^ 2) 0 1 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2
  have hstrict_sq : ∀ {c d : ℝ}, StrictConvexOn ℝ (Set.Icc c d) f := by
    intro c d
    refine ⟨convex_Icc c d, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    simp only [f, smul_eq_mul]
    have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 =
        a * b * (x - y) ^ 2 + (1 - (a + b)) * (a * x ^ 2 + b * y ^ 2) := by ring
    rw [hab, sub_self, zero_mul, add_zero] at hid
    have hpos : 0 < a * b * (x - y) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    linarith
  have hf_strict : IsStrictCavexOn f 0 1 :=
    ⟨zero_lt_one, Or.inl hstrict_sq, (differentiable_pow 2).differentiableOn⟩
  have href : ∀ n : ℕ,
      strictRefines (nonVanishingMeshPartition n) (nonVanishingMeshPartition (n + 1)) := by
    intro n
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      dsimp only [nonVanishingMeshPartition] at i ⊢
      by_cases h0 : i.1 = 0
      · refine ⟨⟨0, by omega⟩, ?_⟩
        simp [h0]
      · by_cases hlast : i.1 = n + 2
        · refine ⟨⟨n + 3, by omega⟩, ?_⟩
          simp [hlast]
        · refine ⟨⟨i.1 + 1, by omega⟩, ?_⟩
          have h1 : i.1 + 1 ≠ 0 := by omega
          have h2 : i.1 + 1 ≠ n + 3 := by omega
          simp only [h0, hlast, h1, h2, ↓reduceIte]
          congr 1; omega
    · dsimp only [nonVanishingMeshPartition]
      omega
  have hf_left : IsCavexOn f 0 (1 / 2) :=
    ⟨by norm_num, Or.inl hstrict_sq.convexOn, (differentiable_pow 2).differentiableOn⟩
  have hf_right : IsStrictCavexOn f (1 / 2) 1 :=
    ⟨by norm_num, Or.inl hstrict_sq, (differentiable_pow 2).differentiableOn⟩
  have hsplit_len :
      graphArcLength f 0 1 = graphArcLength f 0 (1 / 2) + graphArcLength f (1 / 2) 1 := by
    have hrectL := (cavex_rectifiable_and_sandwich hf_left).1
    have hrectR := (cavex_rectifiable_and_sandwich hf_right.isCavexOn).1
    rw [graphArcLength_def, graphArcLength_def, graphArcLength_def]
    have hadd := eVariationOn.Icc_add_Icc (graphCurve f) (s := Set.univ)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (Set.mem_univ _)
    simp only [Set.univ_inter] at hadd
    rw [← hadd]
    exact ENNReal.toReal_add hrectL hrectR
  have hchord_lt : dist (graphCurve f (1 / 2)) (graphCurve f 1) < graphArcLength f (1 / 2) 1 :=
    chord_lt_strictCavex_arcLength hf_right
  set B : ℝ := graphArcLength f 0 (1 / 2) + dist (graphCurve f (1 / 2)) (graphCurve f 1)
  have hB_lt : B < graphArcLength f 0 1 := by linarith
  have hle_B : ∀ n : ℕ, secantMeasure f (nonVanishingMeshPartition n) ≤ B := by
    intro n
    have hsum_split : secantMeasure f (nonVanishingMeshPartition n) =
        secantMeasure f (nonVanishingLeftPartition n) +
          dist (graphCurve f (1 / 2)) (graphCurve f 1) := by
      rw [secantMeasure_def, secantMeasure_def, polygonalLength_def, polygonalLength_def]
      change ∑ j : Fin ((n + 1) + 1), _ = _
      rw [Fin.sum_univ_castSucc]
      congr 1
      have hpen : (nonVanishingMeshPartition n).pts (Fin.last (n + 1)).castSucc = 1 / 2 :=
        (nonVanishingLeftPartition n).right_eq
      have hfin : (nonVanishingMeshPartition n).pts (Fin.last (n + 1)).succ = 1 :=
        (nonVanishingMeshPartition n).right_eq
      dsimp only [nonVanishingMeshPartition] at hpen hfin ⊢
      rw [hpen, hfin]
    have hleft_le : secantMeasure f (nonVanishingLeftPartition n) ≤ graphArcLength f 0 (1 / 2) :=
      polygonalLength_le_graphArcLength (cavex_rectifiable_and_sandwich hf_left).1
        (nonVanishingLeftPartition n)
    linarith
  have hmono : Monotone (fun n ↦ secantMeasure f (nonVanishingMeshPartition n)) :=
    monotone_nat_of_le_succ fun n ↦ (measures_mono_of_refines hf_strict.isCavexOn (href n).1).1
  refine ⟨hf_strict, href, ⨆ n, secantMeasure f (nonVanishingMeshPartition n),
    tendsto_atTop_ciSup hmono ⟨B, by rintro _ ⟨n, rfl⟩; exact hle_B n⟩,
    (ciSup_le hle_B).trans_lt hB_lt⟩

end Papers.arxiv_2104_09788
