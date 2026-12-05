module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov, "$p$-adic dynamical systems
   of the function $a x^{-2}$", arXiv:2101.05750 (v1), https://arxiv.org/abs/2101.05750.
   Original paper copyright (c) 2021 U. A. Rozikov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2101_05750.AnalyticSiegel
public import Papers.arxiv_2101_05750.Preliminaries

/-!
# Dynamics of $f(x) = a / x^2$ on the Invariant Sphere $S_\alpha(0)$

This module formalizes the fixed-point classification and invariant-sphere dynamics of
$f(x) = a / x^2$ (`PadicComplex.invSqMap a`) on $S_\alpha(0) \subset \mathbb{C}_p$
($\alpha = |a|_p^{1/3}$, `PadicComplex.scaleRadius a`) from Section 2 (lines 259–264 and
Subsection 2.2, lines 363–565) of U. A. Rozikov, *"$p$-adic dynamical systems of the function
$a x^{-2}$"*, arXiv:2101.05750v1, under standard Lean axioms.

## Main declarations

- `PadicComplex.isAttractiveFixedPt_fixedPt_two`,
  `PadicComplex.isIndifferentFixedPt_fixedPt_of_three_le`,
  `PadicComplex.not_isRepellingFixedPt_fixedPt`, `PadicComplex.not_isRepellerOn_sphere_fixedPt`,
  `PadicComplex.not_isRepeller_fixedPt`: multiplier and metric non-repeller classification.
- `PadicComplex.norm_invSqMap_sub_fixedPt`, `PadicComplex.norm_iterate_invSqMap_sub_fixedPt`:
  single-step and $n$-step distance identities from `fixedPt a k` on $S_\alpha(0)$.
- `PadicComplex.iterate_mem_sphereShell_of_three_le`, `PadicComplex.mapsTo_sphereShell_of_three_le`,
  `PadicComplex.iterate_mem_sphereShell_two_of_lt_half`,
  `PadicComplex.invSqMap_mem_sphereShell_sq_two`,
  `PadicComplex.norm_invSqMap_sub_fixedPt_le_quarter_two`: shell dynamics on
  $\mathcal{S}_{\rho, x_k}$ for $p \ge 3$ and across all three $2$-adic regimes.
- `PadicComplex.mem_sphereShell_other_of_lt`, `PadicComplex.mem_sphereShell_other_three_of_gt`,
  `PadicComplex.mem_sphereBall_union_sphereShell_other_three_of_eq`: cross-fixed-point transfers.
- `PadicComplex.sphere_eq_equidistantLocus_union_iUnion_sphereBall`,
  `PadicComplex.pairwise_disjoint_sphereBall_of_ne_three`,
  `PadicComplex.mapsTo_equidistantLocus_two`,
  `PadicComplex.equidistantLocus_orbit_dichotomy_of_three_le`,
  `PadicComplex.fixedPt_not_mem_sphereBall_iff`, `PadicComplex.sphereBall_inter_eq_empty_two`:
  partition of $S_\alpha(0)$ and orbit dichotomy on $\mathcal{U}_\alpha$.
- `PadicComplex.tendsto_iterate_invSqMap_fixedPt_two`, `PadicComplex.basinOn_sphere_fixedPt_two`,
  `PadicComplex.basin_fixedPt_two`, `PadicComplex.basinOn_compl_zero_fixedPt_two`,
  `PadicComplex.maxSiegelDiskOn_sphere_fixedPt_eq_sphereBall`,
  `PadicComplex.maxSiegelDisk_fixedPt_eq_sphereBall`, `PadicComplex.maxSiegelDisk_fixedPt_eq_three`,
  `PadicComplex.maxSiegelDisk_fixedPt_inter_eq_empty_of_three_lt`,
  `PadicComplex.sphereDynamics_main`: basins ($p = 2$) and maximum Siegel disks ($p \ge 3$).

## Source correspondence

- Fixed-point multipliers and non-repellers (Section 2, lines 259–264):
  `PadicComplex.isAttractiveFixedPt_fixedPt_two`,
  `PadicComplex.isIndifferentFixedPt_fixedPt_of_three_le`,
  `PadicComplex.not_isRepellingFixedPt_fixedPt`, `PadicComplex.not_isRepellerOn_sphere_fixedPt`,
  `PadicComplex.not_isRepeller_fixedPt`.
- Equations ``, ``–``, ``, and shell dynamics
  (``): `PadicComplex.norm_invSqMap_sub_fixedPt`,
  `PadicComplex.norm_iterate_invSqMap_sub_fixedPt`,
  `PadicComplex.iterate_mem_sphereShell_of_three_le`, `PadicComplex.mapsTo_sphereShell_of_three_le`,
  `PadicComplex.iterate_mem_sphereShell_two_of_lt_half`,
  `PadicComplex.invSqMap_mem_sphereShell_sq_two`,
  `PadicComplex.norm_invSqMap_sub_fixedPt_le_quarter_two`.
- Cross-fixed-point shell transfer (``): `PadicComplex.mem_sphereShell_other_of_lt`,
  `PadicComplex.mem_sphereShell_other_three_of_gt`,
  `PadicComplex.mem_sphereBall_union_sphereShell_other_three_of_eq`.
- Partition of $S_\alpha(0)$, $\mathcal{U}_\alpha$ dynamics, and ball separation (lines 486–540):
  `PadicComplex.sphere_eq_equidistantLocus_union_iUnion_sphereBall`,
  `PadicComplex.disjoint_equidistantLocus_sphereBall`,
  `PadicComplex.pairwise_disjoint_sphereBall_of_ne_three`,
  `PadicComplex.mapsTo_equidistantLocus_two`, `PadicComplex.iterate_mem_equidistantLocus_two`,
  `PadicComplex.equidistantLocus_orbit_dichotomy_of_three_le`,
  `PadicComplex.fixedPt_not_mem_sphereBall_iff`, `PadicComplex.sphereBall_inter_eq_empty_two`.
- Main sphere dynamics theorem (``): `PadicComplex.tendsto_iterate_invSqMap_fixedPt_two`,
  `PadicComplex.basinOn_sphere_fixedPt_two`, `PadicComplex.basin_fixedPt_two`,
  `PadicComplex.basinOn_compl_zero_fixedPt_two`, `PadicComplex.isAttractorOn_sphere_fixedPt_two`,
  `PadicComplex.isAttractor_fixedPt_two`,
  `PadicComplex.isSiegelDiskRadiusOn_sphere_fixedPt_of_three_le`,
  `PadicComplex.isSiegelDiskRadius_fixedPt_of_three_le`,
  `PadicComplex.maxSiegelDiskOn_sphere_fixedPt_eq_sphereBall`,
  `PadicComplex.maxSiegelDisk_fixedPt_eq_sphereBall`, `PadicComplex.maxSiegelDisk_fixedPt_eq_three`,
  `PadicComplex.maxSiegelDisk_fixedPt_inter_eq_empty_of_three_lt`,
  `PadicComplex.sphereDynamics_main`.

## Formalization notes

Two localized boundary-regime statement refinements in Section 2.2 of `arXiv:2101.05750v1` (neither
of which affects the main sphere dynamics theorem ``) are documented with explicit
counterexamples and sharp repaired statements:

1. **$2$-adic shell halving threshold (``, line 446)**:
   For $p = 2$, the identity $f^n(x) \in \mathcal{S}_{2^{-n} \rho, x_i}$ holds sharply for
   $\rho < \alpha / 2$ (`PadicComplex.iterate_mem_sphereShell_two_of_lt_half`), whereas in
   equation (``) the final binomial term $s = 2^j$ has $\binom{2^j}{2^j} = 1$ of
   $2$-adic norm $1$ rather than $\le 1/2$. For $\alpha / 2 < \rho < \alpha$, a single step lands on
   $\mathcal{S}_{\rho^2 / \alpha, x_i}$ (`PadicComplex.invSqMap_mem_sphereShell_sq_two`), and for
   $\rho = \alpha / 2$ one has $|f(x) - x_i|_2 \le \alpha / 4$
   (`PadicComplex.norm_invSqMap_sub_fixedPt_le_quarter_two`); see
   `PadicComplex.errata_lemma_sw_counterexample_half`,
   `PadicComplex.errata_lemma_sw_counterexample_gt_half`,
   `PadicComplex.errata_lemma_sw_not_forall_two`, and
   `PadicComplex.errata_eq_2na_at_alpha_counterexample_two`. Because $\rho^2 / \alpha < \rho$,
   orbits in $\mathcal{V}_{\alpha, x_i}$ still contract into the $\rho < \alpha / 2$ regime and
   converge to $x_i$, so `` Part 1 holds verbatim.
2. **Critical radius $\rho = \alpha / \sqrt{3}$ for $p = 3$ (`` Part ii, line 471)**:
   When $p = 3$ and $\rho = \alpha / \sqrt{3}$, the proof on line 480 establishes the non-strict
   bound $|x - x_j|_3 \le \rho$, which places $x$ in
   $\mathcal{V}_{\rho, x_j} \cup \mathcal{S}_{\rho, x_j}$
   (`PadicComplex.mem_sphereBall_union_sphereShell_other_three_of_eq`) rather than strictly inside
   $\mathcal{V}_{\rho, x_j}$; taking $x = x_3$ gives $|x_3 - x_1|_3 = |x_3 - x_2|_3 = \rho$
   (`PadicComplex.errata_lemma_3d_counterexample`, `PadicComplex.errata_lemma_3d_not_forall_three`).
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2101_05750

namespace PadicComplex

/-! ### Private sphere-invariance helpers -/

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma invSqMap_mem_sphere_scaleRadius {a x : ℂ_[p]} (ha : a ≠ 0)
    (hx : x ∈ Metric.sphere (0 : ℂ_[p]) (scaleRadius a)) :
    invSqMap a x ∈ Metric.sphere (0 : ℂ_[p]) (scaleRadius a) := by
  have hnorm : ‖x‖ = scaleRadius a := by simpa using hx
  have hα : scaleRadius a ≠ 0 := (scaleRadius_pos ha).ne'
  rw [Metric.mem_sphere, dist_zero_right, invSqMap_apply, norm_div, norm_pow, hnorm,
    ← scaleRadius_pow_three a]
  field_simp

private lemma iterate_mem_sphere_scaleRadius {a x : ℂ_[p]} (ha : a ≠ 0)
    (hx : x ∈ Metric.sphere (0 : ℂ_[p]) (scaleRadius a)) (n : ℕ) :
    (invSqMap a)^[n] x ∈ Metric.sphere (0 : ℂ_[p]) (scaleRadius a) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact invSqMap_mem_sphere_scaleRadius ha ih

private lemma scaleRadius_one : scaleRadius (1 : ℂ_[p]) = 1 := by
  rw [scaleRadius_def, norm_one, Real.one_rpow]

private lemma norm_two_of_ne_two (hp : p ≠ 2) : ‖(2 : ℂ_[p])‖ = 1 := by simpa [hp] using norm_two p

end Helpers

private lemma norm_two_two : ‖(2 : ℂ_[2])‖ = 2⁻¹ := by simpa using norm_two 2

private lemma norm_two_mul_fixedPt_two (a : ℂ_[2]) (k : Fin 3) :
    ‖(2 : ℂ_[2]) * fixedPt a k‖ = scaleRadius a / 2 := by
  rw [norm_mul, norm_two_two, norm_fixedPt]; ring

/-! ### Single-step and multi-step distance identities on $S_\alpha(0)$ -/

section DistanceIdentities

variable {p : ℕ} [Fact p.Prime]

/-- Single-step distance formula on $S_\alpha(0)$: for `a ≠ 0` and `x ∈ S_\alpha(0)`,
`‖invSqMap a x - fixedPt a k‖ = ‖x - fixedPt a k‖ * ‖x + fixedPt a k‖ / scaleRadius a`. -/
theorem norm_invSqMap_sub_fixedPt {a x : ℂ_[p]} (ha : a ≠ 0)
    (hx : x ∈ Metric.sphere (0 : ℂ_[p]) (scaleRadius a)) (k : Fin 3) :
    ‖invSqMap a x - fixedPt a k‖ = ‖x - fixedPt a k‖ * ‖x + fixedPt a k‖ / scaleRadius a := by
  have hnorm_x : ‖x‖ = scaleRadius a := by simpa using hx
  have hα_pos : 0 < scaleRadius a := scaleRadius_pos ha
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (hnorm_x ▸ hα_pos.ne')
  have hxk0 : fixedPt a k ≠ 0 := fixedPt_ne_zero ha k
  have halg : invSqMap a x - fixedPt a k =
      a * ((fixedPt a k - x) * (fixedPt a k + x)) / (x ^ 2 * (fixedPt a k) ^ 2) := by
    conv_lhs => rw [invSqMap_apply, ← div_fixedPt_sq ha k]
    field_simp; ring
  rw [halg, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_sub_rev,
    add_comm (fixedPt a k) x, ← scaleRadius_pow_three a, hnorm_x, norm_fixedPt]
  have hα_ne : scaleRadius a ≠ 0 := hα_pos.ne'
  field_simp

/-- On $S_\alpha(0)$, `invSqMap a` is non-expanding around every fixed point:
`‖invSqMap a x - fixedPt a k‖ ≤ ‖x - fixedPt a k‖`. -/
theorem norm_invSqMap_sub_fixedPt_le {a x : ℂ_[p]} (ha : a ≠ 0)
    (hx : x ∈ Metric.sphere (0 : ℂ_[p]) (scaleRadius a)) (k : Fin 3) :
    ‖invSqMap a x - fixedPt a k‖ ≤ ‖x - fixedPt a k‖ := by
  have hnorm_x : ‖x‖ = scaleRadius a := by simpa using hx
  have hsum : ‖x + fixedPt a k‖ ≤ scaleRadius a :=
    (IsUltrametricDist.norm_add_le_max x (fixedPt a k)).trans
      (by rw [hnorm_x, norm_fixedPt, max_self])
  rw [norm_invSqMap_sub_fixedPt ha hx k, div_le_iff₀ (scaleRadius_pos ha)]
  exact mul_le_mul_of_nonneg_left hsum (norm_nonneg _)

/-- Multi-step distance identity on $S_\alpha(0)$ for `a ≠ 0` and `x ∈ S_\alpha(0)`. -/
theorem norm_iterate_invSqMap_sub_fixedPt {a x : ℂ_[p]} (ha : a ≠ 0)
    (hx : x ∈ Metric.sphere (0 : ℂ_[p]) (scaleRadius a)) (k : Fin 3) (n : ℕ) :
    ‖(invSqMap a)^[n] x - fixedPt a k‖ =
      (scaleRadius a) ^ (1 - (-2 : ℤ) ^ n) *
        ‖x ^ ((-2 : ℤ) ^ n) - (fixedPt a k) ^ ((-2 : ℤ) ^ n)‖ := by
  have hnorm_x : ‖x‖ = scaleRadius a := by simpa using hx
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (hnorm_x ▸ (scaleRadius_pos ha).ne')
  conv_lhs => rw [← ((isFixedPt_fixedPt ha k).iterate n).eq]
  rw [iterate_invSqMap_eq_of_pow_three ha (cubeRoot_pow_three a) hx0 n,
    iterate_invSqMap_eq_of_pow_three ha (cubeRoot_pow_three a) (fixedPt_ne_zero ha k) n,
    ← mul_sub, norm_mul, norm_zpow, norm_cubeRoot]

end DistanceIdentities

/-! ### Multiplier and metric non-repeller classification of fixed points -/

section MultiplierClassification

/-- For `p = 2` and `a ≠ 0`, each `fixedPt a k` is an attractive fixed point of `invSqMap a`. -/
theorem isAttractiveFixedPt_fixedPt_two {a : ℂ_[2]} (ha : a ≠ 0) (k : Fin 3) :
    Dynamics.IsAttractiveFixedPt (invSqMap a) (fixedPt a k) := by
  rw [Dynamics.isAttractiveFixedPt_iff, norm_deriv_invSqMap_fixedPt ha k]
  exact ⟨isFixedPt_fixedPt ha k, by norm_num, by norm_num⟩

/-- For `p ≥ 3` and `a ≠ 0`, each `fixedPt a k` is an indifferent fixed point of `invSqMap a`. -/
theorem isIndifferentFixedPt_fixedPt_of_three_le {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {a : ℂ_[p]} (ha : a ≠ 0) (k : Fin 3) :
    Dynamics.IsIndifferentFixedPt (invSqMap a) (fixedPt a k) := by
  have hp2 : p ≠ 2 := by omega
  rw [Dynamics.isIndifferentFixedPt_iff, norm_deriv_invSqMap_fixedPt ha k]
  exact ⟨isFixedPt_fixedPt ha k, by simp [hp2]⟩

/-- For any prime `p` and `a ≠ 0`, `fixedPt a k` is never a repelling fixed point of `invSqMap a`.
-/
theorem not_isRepellingFixedPt_fixedPt {p : ℕ} [Fact p.Prime] {a : ℂ_[p]} (ha : a ≠ 0)
    (k : Fin 3) : ¬ Dynamics.IsRepellingFixedPt (invSqMap a) (fixedPt a k) := by
  rw [Dynamics.isRepellingFixedPt_iff, norm_deriv_invSqMap_fixedPt ha k]
  rintro ⟨-, hgt⟩; split_ifs at hgt <;> norm_num at hgt

/-- For any prime `p` and `a ≠ 0`, `fixedPt a k` is not a metric repeller of `invSqMap a` relative
to the invariant sphere `Metric.sphere 0 (scaleRadius a)`. -/
theorem not_isRepellerOn_sphere_fixedPt {p : ℕ} [Fact p.Prime] {a : ℂ_[p]} (ha : a ≠ 0)
    (k : Fin 3) :
    ¬ Dynamics.IsRepellerOn (invSqMap a) (Metric.sphere (0 : ℂ_[p]) (scaleRadius a))
      (fixedPt a k) := by
  rw [Dynamics.isRepellerOn_iff_norm]
  rintro ⟨-, -, V, hV, hrep⟩
  obtain ⟨ε, hε, hballV⟩ := Metric.mem_nhdsWithin_iff.mp hV
  set r : ℝ := min ε (scaleRadius a)
  have hr_pos : 0 < r := lt_min hε (scaleRadius_pos ha)
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
  have hinv_nn : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have htend : Filter.Tendsto (fun n : ℕ ↦ scaleRadius a * ((p : ℝ)⁻¹) ^ n)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nn hinv_lt).const_mul (scaleRadius a)
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hr_pos)).exists
  let δ : ℂ_[p] := fixedPt a k * (p : ℂ_[p]) ^ N
  have hnorm_δ : ‖δ‖ = scaleRadius a * ((p : ℝ)⁻¹) ^ N := by
    rw [norm_mul, norm_fixedPt, norm_pow, norm_p_eq_inv]
  have hδ_ne : δ ≠ 0 :=
    mul_ne_zero (fixedPt_ne_zero ha k)
      (pow_ne_zero N (norm_ne_zero_iff.mp (by rw [norm_p_eq_inv]; positivity)))
  let x : ℂ_[p] := fixedPt a k + δ
  have hx_sub : x - fixedPt a k = δ := add_sub_cancel_left _ _
  have hx_ne : x ≠ fixedPt a k := fun h ↦ hδ_ne (by rw [← hx_sub, h, sub_self])
  have hx_ball_r : x ∈ Metric.ball (fixedPt a k) r := by
    rw [Metric.mem_ball, dist_eq_norm, hx_sub, hnorm_δ]; exact hN
  have hx_sph : x ∈ Metric.sphere (0 : ℂ_[p]) (scaleRadius a) :=
    ball_subset_sphere_of_le (norm_fixedPt a k) (min_le_right ε (scaleRadius a)) hx_ball_r
  have hx_memV : x ∈ V :=
    hballV ⟨Metric.ball_subset_ball (min_le_left ε (scaleRadius a)) hx_ball_r, hx_sph⟩
  exact (hrep x hx_memV hx_ne).not_ge (norm_invSqMap_sub_fixedPt_le ha hx_sph k)

/-- For any prime `p` and `a ≠ 0`, `fixedPt a k` is never a metric repeller of `invSqMap a`. -/
theorem not_isRepeller_fixedPt {p : ℕ} [Fact p.Prime] {a : ℂ_[p]} (ha : a ≠ 0) (k : Fin 3) :
    ¬ Dynamics.IsRepeller (invSqMap a) (fixedPt a k) :=
  fun h ↦ not_isRepellerOn_sphere_fixedPt ha k (h.isRepellerOn (fixedPt_mem_sphere a k))

end MultiplierClassification

/-! ### Shell dynamics on $\mathcal{S}_{\rho, x_k}$ ($p \ge 3$ and $p = 2$, plus Erratum #1) -/

section ShellDynamics

/-- For `p ≥ 3`, `a ≠ 0`, and `ρ < scaleRadius a`, `sphereShell a ρ (fixedPt a k)` is invariant. -/
theorem mapsTo_sphereShell_of_three_le {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) {a : ℂ_[p]}
    (ha : a ≠ 0) {ρ : ℝ} (hρ : ρ < scaleRadius a) (k : Fin 3) :
    Set.MapsTo (invSqMap a) (sphereShell a ρ (fixedPt a k)) (sphereShell a ρ (fixedPt a k)) := by
  intro x hx
  obtain ⟨hx_norm, hx_dist⟩ := mem_sphereShell_iff.mp hx
  have hx_sph : x ∈ Metric.sphere (0 : ℂ_[p]) (scaleRadius a) := by simpa using hx_norm
  have h2xk : ‖(2 : ℂ_[p]) * fixedPt a k‖ = scaleRadius a := by
    rw [norm_mul, norm_two_of_ne_two (by omega), one_mul, norm_fixedPt]
  have hsum : ‖x + fixedPt a k‖ = scaleRadius a := by
    rw [show x + fixedPt a k = (x - fixedPt a k) + 2 * fixedPt a k by ring,
      norm_add_eq_max_of_ne (by rw [hx_dist, h2xk]; exact hρ.ne), hx_dist, h2xk, max_eq_right hρ.le]
  rw [mem_sphereShell_iff]
  refine ⟨by simpa using invSqMap_mem_sphere_scaleRadius ha hx_sph, ?_⟩
  rw [norm_invSqMap_sub_fixedPt ha hx_sph k, hx_dist, hsum,
    mul_div_cancel_right₀ _ (scaleRadius_pos ha).ne']

/-- For `p ≥ 3` and `ρ < scaleRadius a`, iterates stay in `sphereShell a ρ (fixedPt a k)`. -/
theorem iterate_mem_sphereShell_of_three_le {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) {a x : ℂ_[p]}
    {ρ : ℝ} {k : Fin 3} (ha : a ≠ 0) (hρ : ρ < scaleRadius a)
    (hx : x ∈ sphereShell a ρ (fixedPt a k)) (n : ℕ) :
    (invSqMap a)^[n] x ∈ sphereShell a ρ (fixedPt a k) :=
  (mapsTo_sphereShell_of_three_le hp ha hρ k).iterate n hx

private lemma invSqMap_mem_sphereShell_two_of_lt_half {a x : ℂ_[2]} {ρ : ℝ} {k : Fin 3}
    (ha : a ≠ 0) (hρ : ρ < scaleRadius a / 2) (hx : x ∈ sphereShell a ρ (fixedPt a k)) :
    invSqMap a x ∈ sphereShell a ((2 : ℝ)⁻¹ * ρ) (fixedPt a k) := by
  obtain ⟨hx_norm, hx_dist⟩ := mem_sphereShell_iff.mp hx
  have hx_sph : x ∈ Metric.sphere (0 : ℂ_[2]) (scaleRadius a) := by simpa using hx_norm
  have h2xk := norm_two_mul_fixedPt_two a k
  have hsum : ‖x + fixedPt a k‖ = scaleRadius a / 2 := by
    rw [show x + fixedPt a k = (x - fixedPt a k) + 2 * fixedPt a k by ring,
      norm_add_eq_max_of_ne (by rw [hx_dist, h2xk]; exact hρ.ne), hx_dist, h2xk, max_eq_right hρ.le]
  rw [mem_sphereShell_iff]
  refine ⟨by simpa using invSqMap_mem_sphere_scaleRadius ha hx_sph, ?_⟩
  have hα : scaleRadius a ≠ 0 := (scaleRadius_pos ha).ne'
  rw [norm_invSqMap_sub_fixedPt ha hx_sph k, hx_dist, hsum]; field_simp

/-- Sharp $2$-adic shell contraction for `ρ < scaleRadius a / 2` and `a ≠ 0`. -/
theorem iterate_mem_sphereShell_two_of_lt_half {a x : ℂ_[2]} {ρ : ℝ} {k : Fin 3}
    (ha : a ≠ 0) (hρ : ρ < scaleRadius a / 2) (hx : x ∈ sphereShell a ρ (fixedPt a k)) (n : ℕ) :
    (invSqMap a)^[n] x ∈ sphereShell a ((2 : ℝ)⁻¹ ^ n * ρ) (fixedPt a k) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    have hρ0 : 0 ≤ ρ := (mem_sphereShell_iff.mp hx).2 ▸ norm_nonneg _
    have hlt : (2 : ℝ)⁻¹ ^ n * ρ < scaleRadius a / 2 :=
      (mul_le_of_le_one_left hρ0 (pow_le_one₀ (by positivity) (by norm_num))).trans_lt hρ
    exact invSqMap_mem_sphereShell_two_of_lt_half ha hlt ih

/-- Upper $2$-adic shell transition (`scaleRadius a / 2 < ρ`) to radius `ρ ^ 2 / scaleRadius a`. -/
theorem invSqMap_mem_sphereShell_sq_two {a x : ℂ_[2]} {ρ : ℝ} {k : Fin 3}
    (ha : a ≠ 0) (hρ : scaleRadius a / 2 < ρ) (hx : x ∈ sphereShell a ρ (fixedPt a k)) :
    invSqMap a x ∈ sphereShell a (ρ ^ 2 / scaleRadius a) (fixedPt a k) := by
  obtain ⟨hx_norm, hx_dist⟩ := mem_sphereShell_iff.mp hx
  have hx_sph : x ∈ Metric.sphere (0 : ℂ_[2]) (scaleRadius a) := by simpa using hx_norm
  have h2xk := norm_two_mul_fixedPt_two a k
  have hsum : ‖x + fixedPt a k‖ = ρ := by
    rw [show x + fixedPt a k = (x - fixedPt a k) + 2 * fixedPt a k by ring,
      norm_add_eq_max_of_ne (by rw [hx_dist, h2xk]; exact hρ.ne'), hx_dist, h2xk, max_eq_left hρ.le]
  rw [mem_sphereShell_iff]
  refine ⟨by simpa using invSqMap_mem_sphere_scaleRadius ha hx_sph, ?_⟩
  rw [norm_invSqMap_sub_fixedPt ha hx_sph k, hx_dist, hsum, sq]

/-- Boundary $2$-adic shell bound at `ρ = scaleRadius a / 2`: for `x ∈ sphereShell a
(scaleRadius a / 2) (fixedPt a k)`, `‖invSqMap a x - fixedPt a k‖ ≤ scaleRadius a / 4`. -/
theorem norm_invSqMap_sub_fixedPt_le_quarter_two {a x : ℂ_[2]} {k : Fin 3}
    (ha : a ≠ 0) (hx : x ∈ sphereShell a (scaleRadius a / 2) (fixedPt a k)) :
    ‖invSqMap a x - fixedPt a k‖ ≤ scaleRadius a / 4 := by
  obtain ⟨hx_norm, hx_dist⟩ := mem_sphereShell_iff.mp hx
  have hx_sph : x ∈ Metric.sphere (0 : ℂ_[2]) (scaleRadius a) := by simpa using hx_norm
  have hsum : ‖x + fixedPt a k‖ ≤ scaleRadius a / 2 := by
    rw [show x + fixedPt a k = (x - fixedPt a k) + 2 * fixedPt a k by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (by rw [hx_dist, norm_two_mul_fixedPt_two, max_self])
  rw [norm_invSqMap_sub_fixedPt ha hx_sph k, hx_dist, div_le_iff₀ (scaleRadius_pos ha)]
  calc
    scaleRadius a / 2 * ‖x + fixedPt a k‖ ≤ scaleRadius a / 2 * (scaleRadius a / 2) :=
      mul_le_mul_of_nonneg_left hsum (div_nonneg (scaleRadius_nonneg a) zero_le_two)
    _ = scaleRadius a / 4 * scaleRadius a := by ring

/-- Counterexample at the critical radius `ρ = scaleRadius a / 2` in `ℂ_[2]`: for `a = 1`, `x = -1`,
and `fixedPt 1 k = 1`, `x ∈ sphereShell 1 (1 / 2) (fixedPt 1 k)` with `0 < 1 / 2 < scaleRadius 1`,
yet `(invSqMap 1)^[n] x = 1 ∉ sphereShell 1 ((2⁻¹)^n * (1 / 2)) (fixedPt 1 k)` for all `n ≥ 1`. -/
theorem errata_lemma_sw_counterexample_half :
    ∃ (a x : ℂ_[2]) (ρ : ℝ) (k : Fin 3),
      a ≠ 0 ∧ 0 < ρ ∧ ρ < scaleRadius a ∧
      x ∈ sphereShell a ρ (fixedPt a k) ∧
      ∀ n ≥ 1, (invSqMap a)^[n] x ∉ sphereShell a ((2 : ℝ)⁻¹ ^ n * ρ) (fixedPt a k) := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, fixedPt (1 : ℂ_[2]) k = 1 := by
    rw [← Set.mem_range, range_fixedPt one_ne_zero]; exact one_pow 3
  refine ⟨1, -1, 1 / 2, k, one_ne_zero, by norm_num, by rw [scaleRadius_one]; norm_num, ?_, ?_⟩
  · rw [mem_sphereShell_iff, hk, scaleRadius_one, norm_neg, norm_one]
    refine ⟨rfl, ?_⟩
    rw [show (-1 : ℂ_[2]) - 1 = -(2 : ℂ_[2]) by ring, norm_neg, norm_two_two]; norm_num
  · intro n hn hmem_n
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hstep1 : invSqMap (1 : ℂ_[2]) (-1) = 1 := by simp [invSqMap_apply]
    have hfix1 : Function.IsFixedPt (invSqMap (1 : ℂ_[2])) 1 := by
      simp [Function.IsFixedPt, invSqMap_apply]
    have hiter : (invSqMap (1 : ℂ_[2]))^[m + 1] (-1) = 1 := by
      rw [Function.iterate_succ_apply, hstep1, (hfix1.iterate m).eq]
    have hdist := (mem_sphereShell_iff.mp hmem_n).2
    rw [hiter, hk, sub_self, norm_zero] at hdist
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (m + 1) * (1 / 2) := by positivity
    linarith

/-- Counterexample in `scaleRadius a / 2 < ρ < scaleRadius a` in `ℂ_[2]`: for `a = 1`, `ρ = 1 / √2`,
and `x = 1 + γ` (`γ ^ 2 = 2`), `x ∈ sphereShell 1 ρ (fixedPt 1 k)` while `invSqMap 1 x` has
distance `1 / 2 ≠ 2⁻¹ * ρ` from `fixedPt 1 k`. -/
theorem errata_lemma_sw_counterexample_gt_half :
    ∃ (a x : ℂ_[2]) (ρ : ℝ) (k : Fin 3),
      a ≠ 0 ∧ scaleRadius a / 2 < ρ ∧ ρ < scaleRadius a ∧
      x ∈ sphereShell a ρ (fixedPt a k) ∧
      invSqMap a x ∉ sphereShell a ((2 : ℝ)⁻¹ * ρ) (fixedPt a k) := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, fixedPt (1 : ℂ_[2]) k = 1 := by
    rw [← Set.mem_range, range_fixedPt one_ne_zero]; exact one_pow 3
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (2 : ℂ_[2]) (by decide : 0 < 2)
  set ρ : ℝ := 1 / Real.sqrt 2
  have hsqrt_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hρ_gt : 1 / 2 < ρ := one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr zero_lt_two) hsqrt_lt
  have hρ_lt : ρ < 1 := (div_lt_one (Real.sqrt_pos.mpr zero_lt_two)).mpr hsqrt_gt
  have hnorm_γ : ‖γ‖ = ρ := by
    refine (sq_eq_sq₀ (norm_nonneg γ) (by positivity)).mp ?_
    rw [← norm_pow, hγ, norm_two_two, div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hx_shell : 1 + γ ∈ sphereShell (1 : ℂ_[2]) ρ (fixedPt (1 : ℂ_[2]) k) := by
    rw [mem_sphereShell_iff, scaleRadius_one, hk, add_sub_cancel_left]
    refine ⟨?_, hnorm_γ⟩
    rw [norm_add_eq_max_of_ne (by rw [norm_one, hnorm_γ]; exact hρ_lt.ne'), norm_one, hnorm_γ,
      max_eq_left hρ_lt.le]
  refine ⟨1, 1 + γ, ρ, k, one_ne_zero, by simpa [scaleRadius_one] using hρ_gt,
    by simpa [scaleRadius_one] using hρ_lt, hx_shell, fun hbad ↦ ?_⟩
  have hsq := invSqMap_mem_sphereShell_sq_two one_ne_zero (by simpa [scaleRadius_one] using hρ_gt)
    hx_shell
  have heq : ρ ^ 2 / scaleRadius (1 : ℂ_[2]) = (2 : ℝ)⁻¹ * ρ :=
    (mem_sphereShell_iff.mp hsq).2.symm.trans (mem_sphereShell_iff.mp hbad).2
  rw [scaleRadius_one, div_one] at heq
  have hρ_pos : 0 < ρ := by linarith
  have hρ_half : ρ = (2 : ℝ)⁻¹ := mul_right_cancel₀ hρ_pos.ne' (by linear_combination heq)
  linarith

/-- Negation of the universal $2$-adic shell halving claim across all `0 ≤ ρ < scaleRadius a`. -/
theorem errata_lemma_sw_not_forall_two :
    ¬ (∀ (a : ℂ_[2]), a ≠ 0 → ∀ (ρ : ℝ), 0 ≤ ρ → ρ < scaleRadius a →
      ∀ (i : Fin 3) (x : ℂ_[2]), x ∈ sphereShell a ρ (fixedPt a i) →
        ∀ n ≥ 1,
          (invSqMap a)^[n] x ∈ sphereShell a ((2 : ℝ)⁻¹ ^ n * ρ) (fixedPt a i)) := by
  intro h
  obtain ⟨a, x, ρ, k, ha, hρ0, hρα, hx, hn⟩ := errata_lemma_sw_counterexample_half
  exact hn 1 le_rfl (h a ha ρ hρ0.le hρα k x hx 1 le_rfl)

/-- Counterexample at the boundary radius `ρ = scaleRadius a` for the $2$-adic distance formula.
-/
theorem errata_eq_2na_at_alpha_counterexample_two :
    ∃ (a x : ℂ_[2]) (k : Fin 3),
      a ≠ 0 ∧ x ∈ sphereShell a (scaleRadius a) (fixedPt a k) ∧
      ∀ n ≥ 1, scaleRadius a * ‖(2 : ℂ_[2])‖ ^ n < ‖(invSqMap a)^[n] x - fixedPt a k‖ := by
  refine ⟨1, fixedPt 1 1, 0, one_ne_zero, ?_, fun n hn ↦ ?_⟩
  · rw [mem_sphereShell_iff]
    refine ⟨norm_fixedPt 1 1, ?_⟩
    simpa using norm_fixedPt_sub_fixedPt (a := (1 : ℂ_[2])) one_ne_zero
      (by decide : (1 : Fin 3) ≠ 0)
  · have hfix : (invSqMap (1 : ℂ_[2]))^[n] (fixedPt 1 1) = fixedPt 1 1 :=
      ((isFixedPt_fixedPt one_ne_zero 1).iterate n).eq
    have hdist : ‖fixedPt (1 : ℂ_[2]) 1 - fixedPt (1 : ℂ_[2]) 0‖ = 1 := by
      simpa [scaleRadius_one] using norm_fixedPt_sub_fixedPt (a := (1 : ℂ_[2])) one_ne_zero
        (by decide : (1 : Fin 3) ≠ 0)
    rw [hfix, hdist, scaleRadius_one, norm_two_two, one_mul]
    exact (pow_le_pow_of_le_one (by positivity) (by norm_num) hn).trans_lt (by norm_num)

end ShellDynamics

/-! ### Cross-fixed-point shell and ball transfer (including Erratum #2) -/

section CrossShellTransfer

/-- If `x ∈ sphereShell a ρ (fixedPt a i)` with `ρ` strictly below the inter-fixed-point distance
(`scaleRadius a / √3` for `p = 3`, `scaleRadius a` for `p ≠ 3`) and `j ≠ i`, then `x` lies on the
shell of radius equal to that inter-fixed-point distance around `fixedPt a j`. -/
theorem mem_sphereShell_other_of_lt {p : ℕ} [Fact p.Prime] {a x : ℂ_[p]} {ρ : ℝ} {i j : Fin 3}
    (ha : a ≠ 0) (hij : j ≠ i)
    (hρ : ρ < if p = 3 then scaleRadius a / Real.sqrt 3 else scaleRadius a)
    (hx : x ∈ sphereShell a ρ (fixedPt a i)) :
    x ∈ sphereShell a (if p = 3 then scaleRadius a / Real.sqrt 3 else scaleRadius a)
      (fixedPt a j) := by
  obtain ⟨hx_norm, hx_dist⟩ := mem_sphereShell_iff.mp hx
  rw [mem_sphereShell_iff]
  refine ⟨hx_norm, ?_⟩
  have hdiff := norm_fixedPt_sub_fixedPt ha hij.symm
  rw [show x - fixedPt a j = (x - fixedPt a i) + (fixedPt a i - fixedPt a j) by ring,
    norm_add_eq_max_of_ne (by rw [hx_dist, hdiff]; exact hρ.ne), hx_dist, hdiff,
    max_eq_right hρ.le]

/-- In `ℂ_[3]`, if `x ∈ sphereShell a ρ (fixedPt a i)` with `scaleRadius a / √3 < ρ` and `j ≠ i`,
then `x ∈ sphereShell a ρ (fixedPt a j)`. -/
theorem mem_sphereShell_other_three_of_gt {a x : ℂ_[3]} {ρ : ℝ} {i j : Fin 3}
    (ha : a ≠ 0) (hij : j ≠ i) (hρ : scaleRadius a / Real.sqrt 3 < ρ)
    (hx : x ∈ sphereShell a ρ (fixedPt a i)) :
    x ∈ sphereShell a ρ (fixedPt a j) := by
  obtain ⟨hx_norm, hx_dist⟩ := mem_sphereShell_iff.mp hx
  rw [mem_sphereShell_iff]
  refine ⟨hx_norm, ?_⟩
  have hdiff : ‖fixedPt a i - fixedPt a j‖ = scaleRadius a / Real.sqrt 3 := by
    simpa using norm_fixedPt_sub_fixedPt ha hij.symm
  rw [show x - fixedPt a j = (x - fixedPt a i) + (fixedPt a i - fixedPt a j) by ring,
    norm_add_eq_max_of_ne (by rw [hx_dist, hdiff]; exact hρ.ne'), hx_dist, hdiff,
    max_eq_left hρ.le]

/-- Sharp critical-radius transfer in `ℂ_[3]`: if `x ∈ sphereShell a ρ (fixedPt a i)` with
`ρ = scaleRadius a / √3` and `j ≠ i`, then `x ∈ sphereBall a ρ (fixedPt a j) ∪
sphereShell a ρ (fixedPt a j)` (`‖x - fixedPt a j‖ ≤ ρ`). -/
theorem mem_sphereBall_union_sphereShell_other_three_of_eq {a x : ℂ_[3]} {ρ : ℝ} {i j : Fin 3}
    (ha : a ≠ 0) (hij : j ≠ i) (hρ : ρ = scaleRadius a / Real.sqrt 3)
    (hx : x ∈ sphereShell a ρ (fixedPt a i)) :
    x ∈ sphereBall a ρ (fixedPt a j) ∪ sphereShell a ρ (fixedPt a j) := by
  obtain ⟨hx_norm, hx_dist⟩ := mem_sphereShell_iff.mp hx
  have hdiff : ‖fixedPt a i - fixedPt a j‖ = ρ := by
    rw [hρ]
    simpa using norm_fixedPt_sub_fixedPt ha hij.symm
  have hle : ‖x - fixedPt a j‖ ≤ ρ := by
    rw [show x - fixedPt a j = (x - fixedPt a i) + (fixedPt a i - fixedPt a j) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [hx_dist, hdiff, max_self])
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl (mem_sphereBall_iff.mpr ⟨hx_norm, hlt⟩)
  · exact Or.inr (mem_sphereShell_iff.mpr ⟨hx_norm, heq⟩)

/-- Counterexample in `ℂ_[3]` at the critical radius `ρ = scaleRadius a / √3`: taking `i = 0`,
`j = 1`, and `x = fixedPt a 2` (`a = 1`) gives `x ∈ sphereShell a ρ (fixedPt a i)` and `j ≠ i`,
while `‖x - fixedPt a j‖ = ρ`, so `x ∉ sphereBall a ρ (fixedPt a j)`. -/
theorem errata_lemma_3d_counterexample :
    ∃ (a x : ℂ_[3]) (ρ : ℝ) (i j : Fin 3),
      a ≠ 0 ∧ j ≠ i ∧ ρ = scaleRadius a / Real.sqrt 3 ∧
      x ∈ sphereShell a ρ (fixedPt a i) ∧
      x ∉ sphereBall a ρ (fixedPt a j) := by
  refine ⟨1, fixedPt 1 2, scaleRadius (1 : ℂ_[3]) / Real.sqrt 3, 0, 1, one_ne_zero, by decide,
    rfl, ?_, ?_⟩
  · rw [mem_sphereShell_iff]
    refine ⟨norm_fixedPt 1 2, ?_⟩
    simpa using norm_fixedPt_sub_fixedPt (a := (1 : ℂ_[3])) one_ne_zero
      (by decide : (2 : Fin 3) ≠ 0)
  · rw [mem_sphereBall_iff]
    rintro ⟨-, hlt⟩
    have heq : ‖fixedPt (1 : ℂ_[3]) 2 - fixedPt (1 : ℂ_[3]) 1‖ =
        scaleRadius (1 : ℂ_[3]) / Real.sqrt 3 := by
      simpa using norm_fixedPt_sub_fixedPt (a := (1 : ℂ_[3])) one_ne_zero
        (by decide : (2 : Fin 3) ≠ 1)
    exact (heq ▸ hlt).false

/-- Negation of the strict critical-radius transfer claim at `ρ = scaleRadius a / √3` in `ℂ_[3]`.
-/
theorem errata_lemma_3d_not_forall_three :
    ¬ (∀ (a : ℂ_[3]), a ≠ 0 → ∀ (i j : Fin 3), j ≠ i →
      ∀ (x : ℂ_[3]), x ∈ sphereShell a (scaleRadius a / Real.sqrt 3) (fixedPt a i) →
        x ∈ sphereBall a (scaleRadius a / Real.sqrt 3) (fixedPt a j)) := by
  intro h
  obtain ⟨a, x, ρ, i, j, ha, hij, rfl, hx, hnot⟩ := errata_lemma_3d_counterexample
  exact hnot (h a ha i j hij x hx)

end CrossShellTransfer

/-! ### Partition of $S_\alpha(0)$, orbit dichotomy on $\mathcal{U}_\alpha$, and ball separation -/

section PartitionAndEquidistantLocus

/-- Decomposition $S_\alpha(0) = \mathcal{U}_\alpha \cup \bigcup_{i=1}^3 \mathcal{V}_{\alpha, x_i}$
of the invariant sphere into `equidistantLocus a` and the three relative balls around `fixedPt a i`.
-/
theorem sphere_eq_equidistantLocus_union_iUnion_sphereBall {p : ℕ} [Fact p.Prime] {a : ℂ_[p]} :
    Metric.sphere (0 : ℂ_[p]) (scaleRadius a) =
      equidistantLocus a ∪ ⋃ i : Fin 3, sphereBall a (scaleRadius a) (fixedPt a i) := by
  ext x
  simp only [Set.mem_union, Set.mem_iUnion, mem_equidistantLocus_iff, mem_sphereBall_iff,
    Metric.mem_sphere, dist_zero_right]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · by_cases hall : ∀ k : Fin 3, ‖x - fixedPt a k‖ = scaleRadius a
    · exact Or.inl ⟨hx, hall⟩
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hle : ‖x - fixedPt a i‖ ≤ scaleRadius a := by
        simpa [sub_eq_add_neg, hx, norm_fixedPt] using
          IsUltrametricDist.norm_add_le_max x (-fixedPt a i)
      exact Or.inr ⟨i, hx, lt_of_le_of_ne hle hi⟩
  · rintro (⟨hx, -⟩ | ⟨_, hx, -⟩) <;> exact hx

/-- `equidistantLocus a` is disjoint from each relative ball `sphereBall a (scaleRadius a)
(fixedPt a i)`. -/
theorem disjoint_equidistantLocus_sphereBall {p : ℕ} [Fact p.Prime] {a : ℂ_[p]} (i : Fin 3) :
    Disjoint (equidistantLocus a) (sphereBall a (scaleRadius a) (fixedPt a i)) :=
  Set.disjoint_left.mpr fun _ hx hy ↦
    (mem_sphereBall_iff.mp hy).2.ne ((mem_equidistantLocus_iff.mp hx).2 i)

/-- For `p ≠ 3` and `a ≠ 0`, the three relative balls `sphereBall a (scaleRadius a) (fixedPt a i)`
are pairwise disjoint, making $S_\alpha(0) = \mathcal{U}_\alpha \sqcup \bigsqcup_i
\mathcal{V}_{\alpha, x_i}$ a genuine partition. -/
theorem pairwise_disjoint_sphereBall_of_ne_three {p : ℕ} [Fact p.Prime] (hp : p ≠ 3)
    {a : ℂ_[p]} (ha : a ≠ 0) :
    Pairwise fun i j : Fin 3 ↦
      Disjoint (sphereBall a (scaleRadius a) (fixedPt a i))
        (sphereBall a (scaleRadius a) (fixedPt a j)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
  have hlt : ‖fixedPt a i - fixedPt a j‖ < scaleRadius a := by
    rw [show fixedPt a i - fixedPt a j = (fixedPt a i - x) + (x - fixedPt a j) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt ?_
    rw [norm_sub_rev]
    exact max_lt (mem_sphereBall_iff.mp hxi).2 (mem_sphereBall_iff.mp hxj).2
  have heq : ‖fixedPt a i - fixedPt a j‖ = scaleRadius a := by
    simpa [hp] using norm_fixedPt_sub_fixedPt ha hij
  exact (heq ▸ hlt).false

/-- For `p = 2` and `a ≠ 0`, the equidistant locus `equidistantLocus a` is forward-invariant under
`invSqMap a`. -/
theorem mapsTo_equidistantLocus_two {a : ℂ_[2]} (ha : a ≠ 0) :
    Set.MapsTo (invSqMap a) (equidistantLocus a) (equidistantLocus a) := by
  intro x hx
  obtain ⟨hx_norm, hx_eq⟩ := mem_equidistantLocus_iff.mp hx
  have hx_sph : x ∈ Metric.sphere (0 : ℂ_[2]) (scaleRadius a) := by simpa using hx_norm
  have h2xk : ∀ k : Fin 3, ‖(2 : ℂ_[2]) * fixedPt a k‖ = scaleRadius a / 2 :=
    norm_two_mul_fixedPt_two a
  have hhalf_lt : scaleRadius a / 2 < scaleRadius a := half_lt_self (scaleRadius_pos ha)
  rw [mem_equidistantLocus_iff]
  refine ⟨by simpa using invSqMap_mem_sphere_scaleRadius ha hx_sph, fun k ↦ ?_⟩
  have hsum : ‖x + fixedPt a k‖ = scaleRadius a := by
    rw [show x + fixedPt a k = (x - fixedPt a k) + 2 * fixedPt a k by ring,
      norm_add_eq_max_of_ne (by rw [hx_eq k, h2xk k]; exact hhalf_lt.ne'), hx_eq k, h2xk k,
      max_eq_left hhalf_lt.le]
  rw [norm_invSqMap_sub_fixedPt ha hx_sph k, hx_eq k, hsum,
    mul_div_cancel_right₀ _ (scaleRadius_pos ha).ne']

/-- For `p = 2`, `a ≠ 0`, and `x ∈ equidistantLocus a`, all iterates `(invSqMap a)^[n] x` belong to
`equidistantLocus a`. -/
theorem iterate_mem_equidistantLocus_two {a x : ℂ_[2]} (ha : a ≠ 0) (hx : x ∈ equidistantLocus a)
    (n : ℕ) :
    (invSqMap a)^[n] x ∈ equidistantLocus a :=
  (mapsTo_equidistantLocus_two ha).iterate n hx

/-- Orbit dichotomy on `equidistantLocus a` for `p ≥ 3` and `a ≠ 0`: either the trajectory exits
`equidistantLocus a` at some step `n₀ + 1` and remains in a single invariant shell
`sphereShell a μ (fixedPt a i)` (`μ < scaleRadius a`) for all `n > n₀`, or it stays in
`equidistantLocus a` for all `n ≥ 1`. -/
theorem equidistantLocus_orbit_dichotomy_of_three_le {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {a x : ℂ_[p]} (ha : a ≠ 0) (hx : x ∈ equidistantLocus a) :
    (∃ n₀ : ℕ, ∃ μ < scaleRadius a,
        (∀ n ≤ n₀, (invSqMap a)^[n] x ∈ equidistantLocus a) ∧
          ∃ i : Fin 3, ∀ n > n₀, (invSqMap a)^[n] x ∈ sphereShell a μ (fixedPt a i)) ∨
      (∀ n ≥ 1, (invSqMap a)^[n] x ∈ equidistantLocus a) := by
  classical
  by_cases hall : ∀ n ≥ 1, (invSqMap a)^[n] x ∈ equidistantLocus a
  · exact Or.inr hall
  · left
    push Not at hall
    obtain ⟨m₀, -, hm₀⟩ := hall
    have hex : ∃ m : ℕ, (invSqMap a)^[m] x ∉ equidistantLocus a := ⟨m₀, hm₀⟩
    set M : ℕ := Nat.find hex
    have hM_spec : (invSqMap a)^[M] x ∉ equidistantLocus a := Nat.find_spec hex
    have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ hM_spec (by simpa [h0] using hx)
    set n₀ : ℕ := M - 1
    have hx_sph : x ∈ Metric.sphere (0 : ℂ_[p]) (scaleRadius a) := by
      simpa using (mem_equidistantLocus_iff.mp hx).1
    have hiter_sph : (invSqMap a)^[M] x ∈ Metric.sphere (0 : ℂ_[p]) (scaleRadius a) :=
      iterate_mem_sphere_scaleRadius ha hx_sph M
    rw [sphere_eq_equidistantLocus_union_iUnion_sphereBall] at hiter_sph
    obtain ⟨i, hi⟩ : ∃ i : Fin 3,
        (invSqMap a)^[M] x ∈ sphereBall a (scaleRadius a) (fixedPt a i) := by
      simpa using hiter_sph.resolve_left hM_spec
    obtain ⟨hM_norm, hμ_lt⟩ := mem_sphereBall_iff.mp hi
    set μ : ℝ := ‖(invSqMap a)^[M] x - fixedPt a i‖
    have hM_shell : (invSqMap a)^[M] x ∈ sphereShell a μ (fixedPt a i) :=
      mem_sphereShell_iff.mpr ⟨hM_norm, rfl⟩
    refine ⟨n₀, μ, hμ_lt, fun n hn ↦ not_not.mp (Nat.find_min hex (by omega)), i, fun n hn ↦ ?_⟩
    have hn_split : n = (n - M) + M := (Nat.sub_add_cancel (by omega : M ≤ n)).symm
    rw [hn_split, Function.iterate_add_apply]
    exact iterate_mem_sphereShell_of_three_le hp ha hμ_lt hM_shell (n - M)

/-- For distinct fixed points `j ≠ k` and `a ≠ 0`, `fixedPt a j ∉ sphereBall a ρ (fixedPt a k)` iff
`ρ ≤ if p = 3 then scaleRadius a / √3 else scaleRadius a`. -/
theorem fixedPt_not_mem_sphereBall_iff {p : ℕ} [Fact p.Prime] {a : ℂ_[p]} (ha : a ≠ 0)
    {j k : Fin 3} (hjk : j ≠ k) {ρ : ℝ} :
    fixedPt a j ∉ sphereBall a ρ (fixedPt a k) ↔
      ρ ≤ (if p = 3 then scaleRadius a / Real.sqrt 3 else scaleRadius a) := by
  simp [mem_sphereBall_iff, norm_fixedPt, norm_fixedPt_sub_fixedPt ha hjk]

/-- For `p = 2` and distinct `j ≠ k` (`a ≠ 0`), `sphereBall a (scaleRadius a) (fixedPt a j)` and
`sphereBall a (scaleRadius a) (fixedPt a k)` have empty intersection. -/
theorem sphereBall_inter_eq_empty_two {a : ℂ_[2]} (ha : a ≠ 0) {j k : Fin 3} (hjk : j ≠ k) :
    sphereBall a (scaleRadius a) (fixedPt a j) ∩ sphereBall a (scaleRadius a) (fixedPt a k) = ∅ :=
  Set.disjoint_iff_inter_eq_empty.mp
    (pairwise_disjoint_sphereBall_of_ne_three (by decide : 2 ≠ 3) ha hjk)

end PartitionAndEquidistantLocus

/-! ### Basins of attraction ($p = 2$), maximum Siegel disks ($p \ge 3$), and main theorem -/

section MainSphereDynamics

/-- In `ℂ_[2]` (`a ≠ 0`), forward iterates `(invSqMap a)^[n] x` of every point
`x ∈ sphereBall a (scaleRadius a) (fixedPt a j)` converge to `fixedPt a j`. -/
theorem tendsto_iterate_invSqMap_fixedPt_two {a x : ℂ_[2]} {j : Fin 3} (ha : a ≠ 0)
    (hx : x ∈ sphereBall a (scaleRadius a) (fixedPt a j)) :
    Filter.Tendsto (fun n ↦ (invSqMap a)^[n] x) Filter.atTop (nhds (fixedPt a j)) := by
  obtain ⟨hx_norm, hx_lt⟩ := mem_sphereBall_iff.mp hx
  have hα_pos : 0 < scaleRadius a := scaleRadius_pos ha
  set d₀ : ℝ := ‖x - fixedPt a j‖
  set q : ℝ := max (d₀ / scaleRadius a) (1 / 2)
  have hq0 : 0 ≤ q := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (le_max_right _ _)
  have hq1 : q < 1 := max_lt ((div_lt_one hα_pos).mpr hx_lt) (by norm_num)
  have hiter : ∀ n : ℕ, ‖(invSqMap a)^[n] x‖ = scaleRadius a ∧
      ‖(invSqMap a)^[n] x - fixedPt a j‖ ≤ q ^ n * d₀ := by
    intro n
    induction n with
    | zero => simp [hx_norm, d₀]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set y : ℂ_[2] := (invSqMap a)^[n] x
      have hy_sph : y ∈ Metric.sphere (0 : ℂ_[2]) (scaleRadius a) := by simpa using ih.1
      have hfy_sph := invSqMap_mem_sphere_scaleRadius ha hy_sph
      refine ⟨by simpa using hfy_sph, ?_⟩
      have hd_le_d₀ : ‖y - fixedPt a j‖ ≤ d₀ :=
        ih.2.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hq0 hq1.le))
      have hsum_div : ‖y + fixedPt a j‖ / scaleRadius a ≤ q := by
        rw [div_le_iff₀ hα_pos, show y + fixedPt a j = (y - fixedPt a j) + 2 * fixedPt a j by ring]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
        rw [norm_two_mul_fixedPt_two]
        refine max_le ?_ ?_
        · calc
            ‖y - fixedPt a j‖ ≤ d₀ := hd_le_d₀
            _ = (d₀ / scaleRadius a) * scaleRadius a := (div_mul_cancel₀ _ hα_pos.ne').symm
            _ ≤ q * scaleRadius a := mul_le_mul_of_nonneg_right (le_max_left _ _) hα_pos.le
        · calc
            scaleRadius a / 2 = (1 / 2) * scaleRadius a := by ring
            _ ≤ q * scaleRadius a := mul_le_mul_of_nonneg_right (le_max_right _ _) hα_pos.le
      rw [norm_invSqMap_sub_fixedPt ha hy_sph j, mul_div_assoc]
      calc
        ‖y - fixedPt a j‖ * (‖y + fixedPt a j‖ / scaleRadius a)
          ≤ (q ^ n * d₀) * q := mul_le_mul ih.2 hsum_div (by positivity) (by positivity)
        _ = q ^ (n + 1) * d₀ := by rw [pow_succ']; ring
  rw [Metric.tendsto_atTop]
  have hpow : Filter.Tendsto (fun n : ℕ ↦ q ^ n * d₀) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const d₀
  have hd0 : Filter.Tendsto (fun n ↦ dist ((invSqMap a)^[n] x) (fixedPt a j))
      Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ by rw [dist_eq_norm]; exact (hiter n).2) hpow
  exact fun ε hε ↦ Filter.eventually_atTop.mp (hd0.eventually (gt_mem_nhds hε))

/-- In `ℂ_[2]` (`a ≠ 0`), the basin of attraction of `fixedPt a j` restricted to $S_\alpha(0)$ is
`sphereBall a (scaleRadius a) (fixedPt a j)`. -/
theorem basinOn_sphere_fixedPt_two {a : ℂ_[2]} (ha : a ≠ 0) (j : Fin 3) :
    Dynamics.basinOn (invSqMap a) (Metric.sphere (0 : ℂ_[2]) (scaleRadius a)) (fixedPt a j) =
      sphereBall a (scaleRadius a) (fixedPt a j) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨hx_sph, htend⟩ := Dynamics.mem_basinOn_iff.mp hx
    rw [sphere_eq_equidistantLocus_union_iUnion_sphereBall] at hx_sph
    rcases hx_sph with hx_eq | hx_un
    · exfalso
      have hnorm_tend : Filter.Tendsto (fun n ↦ ‖(invSqMap a)^[n] x - fixedPt a j‖)
          Filter.atTop (nhds 0) := by
        simpa [Function.comp_def] using
          continuous_norm.continuousAt.tendsto.comp (htend.sub_const (fixedPt a j))
      have hconst : (fun n ↦ ‖(invSqMap a)^[n] x - fixedPt a j‖) = fun _ ↦ scaleRadius a :=
        funext fun n ↦
          (mem_equidistantLocus_iff.mp (iterate_mem_equidistantLocus_two ha hx_eq n)).2 j
      rw [hconst] at hnorm_tend
      exact (scaleRadius_pos ha).ne' (tendsto_nhds_unique hnorm_tend tendsto_const_nhds).symm
    · obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx_un
      have htend_i := tendsto_iterate_invSqMap_fixedPt_two ha hxi
      have hij : i = j := fixedPt_injective ha (tendsto_nhds_unique htend_i htend)
      exact hij ▸ hxi
  · exact Dynamics.mem_basinOn_iff.mpr
      ⟨by simpa using (mem_sphereBall_iff.mp hx).1, tendsto_iterate_invSqMap_fixedPt_two ha hx⟩

/-- In `ℂ_[2]` (`a ≠ 0`), the global basin of attraction of `fixedPt a j` in `ℂ_[2]` is also
`sphereBall a (scaleRadius a) (fixedPt a j)`. -/
theorem basin_fixedPt_two {a : ℂ_[2]} (ha : a ≠ 0) (j : Fin 3) :
    Dynamics.basin (invSqMap a) (fixedPt a j) = sphereBall a (scaleRadius a) (fixedPt a j) := by
  rw [← basinOn_sphere_fixedPt_two ha j]
  refine Set.Subset.antisymm (fun x hx ↦ ?_) Dynamics.basinOn_subset_basin
  rw [Dynamics.mem_basin_iff] at hx
  refine Dynamics.mem_basinOn_iff.mpr ⟨?_, hx⟩
  rw [Metric.mem_sphere, dist_zero_right]
  obtain rfl | hx0 := eq_or_ne x 0
  · exfalso
    have hfix0 : Function.IsFixedPt (invSqMap a) 0 := by simp [Function.IsFixedPt, invSqMap_apply]
    have ht0 : Filter.Tendsto (fun n ↦ (invSqMap a)^[n] (0 : ℂ_[2])) Filter.atTop (nhds 0) := by
      simp_rw [fun n ↦ (hfix0.iterate n).eq]
      exact tendsto_const_nhds
    exact fixedPt_ne_zero ha j (tendsto_nhds_unique hx ht0)
  · have hα_pos : 0 < scaleRadius a := scaleRadius_pos ha
    have hnorm_tend : Filter.Tendsto (fun k : ℕ ↦ ‖(invSqMap a)^[2 * (k + 1)] x‖)
        Filter.atTop (nhds (scaleRadius a)) := by
      have h1 : Filter.Tendsto (fun n ↦ ‖(invSqMap a)^[n] x‖) Filter.atTop (nhds (scaleRadius a)) :=
        norm_fixedPt a j ▸ continuous_norm.continuousAt.tendsto.comp hx
      exact h1.comp (Filter.tendsto_atTop_mono (fun k : ℕ ↦ by dsimp only [id]; omega)
        Filter.tendsto_id)
    set r : ℝ := ‖x‖ / scaleRadius a
    have hr_pos : 0 < r := div_pos (norm_pos_iff.mpr hx0) hα_pos
    have heven : ∀ k : ℕ, ‖(invSqMap a)^[2 * (k + 1)] x‖ = scaleRadius a * r ^ (4 ^ (k + 1)) := by
      intro k
      have hexp : (-2 : ℤ) ^ (2 * (k + 1)) = ((4 ^ (k + 1) : ℕ) : ℤ) := by
        rw [pow_mul, show (-2 : ℤ) ^ 2 = (4 : ℕ) by norm_num, Nat.cast_pow]
      rw [norm_iterate_invSqMap_div ha hx0 (2 * (k + 1)), hexp, zpow_natCast]
    simp_rw [heven] at hnorm_tend
    rcases lt_trichotomy r 1 with hlt | heq | hgt
    · exfalso
      have hbound : ∀ k : ℕ, scaleRadius a * r ^ (4 ^ (k + 1)) ≤ scaleRadius a * r := fun k ↦ by
        gcongr
        simpa using pow_le_pow_of_le_one hr_pos.le hlt.le (Nat.one_le_pow (k + 1) 4 (by decide))
      have hle := le_of_tendsto hnorm_tend (Filter.Eventually.of_forall hbound)
      nlinarith
    · exact (div_eq_one_iff_eq hα_pos.ne').mp heq
    · exfalso
      have hbound : ∀ k : ℕ, scaleRadius a * r ≤ scaleRadius a * r ^ (4 ^ (k + 1)) := fun k ↦ by
        gcongr
        simpa using pow_le_pow_right₀ hgt.le (Nat.one_le_pow (k + 1) 4 (by decide))
      have hge := ge_of_tendsto hnorm_tend (Filter.Eventually.of_forall hbound)
      nlinarith

/-- In `ℂ_[2]` (`a ≠ 0`), the basin of attraction of `fixedPt a j` relative to `{0}ᶜ` is
`sphereBall a (scaleRadius a) (fixedPt a j)`. -/
theorem basinOn_compl_zero_fixedPt_two {a : ℂ_[2]} (ha : a ≠ 0) (j : Fin 3) :
    Dynamics.basinOn (invSqMap a) ({0}ᶜ) (fixedPt a j) =
      sphereBall a (scaleRadius a) (fixedPt a j) := by
  rw [Dynamics.basinOn_eq_inter_basin, basin_fixedPt_two ha j, Set.inter_eq_right]
  intro x hx
  exact Set.mem_compl_singleton_iff.mpr <| norm_ne_zero_iff.mp <|
    (mem_sphereBall_iff.mp hx).1 ▸ (scaleRadius_pos ha).ne'

/-- In `ℂ_[2]` (`a ≠ 0`), each `fixedPt a j` is a global topological attractor of `invSqMap a`. -/
theorem isAttractor_fixedPt_two {a : ℂ_[2]} (ha : a ≠ 0) (j : Fin 3) :
    Dynamics.IsAttractor (invSqMap a) (fixedPt a j) := by
  rw [Dynamics.isAttractor_iff_basin_mem_nhds, basin_fixedPt_two ha j,
    sphereBall_eq_ball_of_le (norm_fixedPt a j) le_rfl]
  exact ⟨isFixedPt_fixedPt ha j, Metric.ball_mem_nhds (fixedPt a j) (scaleRadius_pos ha)⟩

/-- In `ℂ_[2]` (`a ≠ 0`), each `fixedPt a j` is a topological attractor relative to $S_\alpha(0)$.
-/
theorem isAttractorOn_sphere_fixedPt_two {a : ℂ_[2]} (ha : a ≠ 0) (j : Fin 3) :
    Dynamics.IsAttractorOn (invSqMap a) (Metric.sphere (0 : ℂ_[2]) (scaleRadius a))
      (fixedPt a j) :=
  (isAttractor_fixedPt_two ha j).isAttractorOn (fixedPt_mem_sphere a j)

/-- For `p ≥ 3` and `a ≠ 0`, `scaleRadius a` is a Siegel disk radius of `invSqMap a` around
`fixedPt a j` inside $S_\alpha(0)$. -/
theorem isSiegelDiskRadiusOn_sphere_fixedPt_of_three_le {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {a : ℂ_[p]} (ha : a ≠ 0) (j : Fin 3) :
    Dynamics.IsSiegelDiskRadiusOn (invSqMap a) (Metric.sphere (0 : ℂ_[p]) (scaleRadius a))
      (fixedPt a j) (scaleRadius a) := by
  rw [Dynamics.isSiegelDiskRadiusOn_iff_mapsTo_sphere]
  refine ⟨scaleRadius_pos ha, ball_subset_sphere_of_le (norm_fixedPt a j) le_rfl, fun ρ hρ ↦ ?_⟩
  rw [← sphereShell_eq_sphere_of_lt (norm_fixedPt a j) hρ]
  exact mapsTo_sphereShell_of_three_le hp ha hρ j

/-- For `p ≥ 3` and `a ≠ 0`, `scaleRadius a` is a global Siegel disk radius of `invSqMap a` around
`fixedPt a j`. -/
theorem isSiegelDiskRadius_fixedPt_of_three_le {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {a : ℂ_[p]} (ha : a ≠ 0) (j : Fin 3) :
    Dynamics.IsSiegelDiskRadius (invSqMap a) (fixedPt a j) (scaleRadius a) :=
  (isSiegelDiskRadiusOn_sphere_fixedPt_of_three_le hp ha j).isSiegelDiskRadius

/-- For `p ≥ 3`, `a ≠ 0`, and `r > scaleRadius a`, `r` is not a Siegel disk radius of `invSqMap a`
around `fixedPt a j` (witnessed by `-fixedPt a j`, which lies at distance `scaleRadius a` from
`fixedPt a j` and maps in one step to `fixedPt a j`). -/
theorem not_isSiegelDiskRadius_fixedPt_of_lt {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {a : ℂ_[p]} (ha : a ≠ 0) (j : Fin 3) {r : ℝ} (hr : scaleRadius a < r) :
    ¬ Dynamics.IsSiegelDiskRadius (invSqMap a) (fixedPt a j) r := by
  intro hS
  have hmem : -fixedPt a j ∈ Metric.sphere (fixedPt a j) (scaleRadius a) := by
    rw [Metric.mem_sphere, dist_eq_norm, show -fixedPt a j - fixedPt a j = -(2 * fixedPt a j) by
      ring, norm_neg, norm_mul, norm_two_of_ne_two (by omega), one_mul, norm_fixedPt]
  have hstep := hS.iterate_mem_sphere hr hmem (n := 1) le_rfl
  simp only [Function.iterate_one, Metric.mem_sphere, dist_eq_norm, invSqMap_apply, neg_sq,
    div_fixedPt_sq ha j, sub_self, norm_zero] at hstep
  exact (scaleRadius_pos ha).ne hstep

/-- For `p ≥ 3` and `a ≠ 0`, the maximum Siegel disk of `fixedPt a j` inside $S_\alpha(0)$ equals
`sphereBall a (scaleRadius a) (fixedPt a j)`. -/
theorem maxSiegelDiskOn_sphere_fixedPt_eq_sphereBall {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {a : ℂ_[p]} (ha : a ≠ 0) (j : Fin 3) :
    Dynamics.maxSiegelDiskOn (invSqMap a) (Metric.sphere (0 : ℂ_[p]) (scaleRadius a))
      (fixedPt a j) = sphereBall a (scaleRadius a) (fixedPt a j) := by
  rw [Dynamics.maxSiegelDiskOn_eq_ball (isSiegelDiskRadiusOn_sphere_fixedPt_of_three_le hp ha j)
    (fun r hr h ↦ not_isSiegelDiskRadius_fixedPt_of_lt hp ha j hr h.isSiegelDiskRadius),
    sphereBall_eq_ball_of_le (norm_fixedPt a j) le_rfl]

/-- For `p ≥ 3` and `a ≠ 0`, the global maximum Siegel disk of `fixedPt a j` in `ℂ_[p]` equals
`sphereBall a (scaleRadius a) (fixedPt a j)`. -/
theorem maxSiegelDisk_fixedPt_eq_sphereBall {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {a : ℂ_[p]} (ha : a ≠ 0) (j : Fin 3) :
    Dynamics.maxSiegelDisk (invSqMap a) (fixedPt a j) =
      sphereBall a (scaleRadius a) (fixedPt a j) := by
  rw [Dynamics.maxSiegelDisk_eq_ball (isSiegelDiskRadius_fixedPt_of_three_le hp ha j)
    (fun r hr ↦ not_isSiegelDiskRadius_fixedPt_of_lt hp ha j hr),
    sphereBall_eq_ball_of_le (norm_fixedPt a j) le_rfl]

/-- For `p ≥ 3` and `a ≠ 0`, the maximum Siegel disk of `fixedPt a j` inside `{0}ᶜ` equals
`sphereBall a (scaleRadius a) (fixedPt a j)`. -/
theorem maxSiegelDiskOn_compl_zero_fixedPt_eq_sphereBall {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {a : ℂ_[p]} (ha : a ≠ 0) (j : Fin 3) :
    Dynamics.maxSiegelDiskOn (invSqMap a) ({0}ᶜ) (fixedPt a j) =
      sphereBall a (scaleRadius a) (fixedPt a j) := by
  have hsub : Metric.sphere (0 : ℂ_[p]) (scaleRadius a) ⊆ ({0}ᶜ) := fun x hx ↦
    Set.mem_compl_singleton_iff.mpr <| norm_ne_zero_iff.mp <| by
      have hnorm : ‖x‖ = scaleRadius a := by simpa using hx
      exact hnorm ▸ (scaleRadius_pos ha).ne'
  rw [Dynamics.maxSiegelDiskOn_eq_ball
    ((isSiegelDiskRadiusOn_sphere_fixedPt_of_three_le hp ha j).mono_set hsub)
    (fun r hr h ↦ not_isSiegelDiskRadius_fixedPt_of_lt hp ha j hr h.isSiegelDiskRadius),
    sphereBall_eq_ball_of_le (norm_fixedPt a j) le_rfl]

/-- In `ℂ_[3]` (`a ≠ 0`), all three relative balls `sphereBall a (scaleRadius a) (fixedPt a i)`
coincide because `‖fixedPt a i - fixedPt a j‖ = scaleRadius a / √3 < scaleRadius a`. -/
theorem sphereBall_fixedPt_eq_three {a : ℂ_[3]} (ha : a ≠ 0) (i j : Fin 3) :
    sphereBall a (scaleRadius a) (fixedPt a i) = sphereBall a (scaleRadius a) (fixedPt a j) := by
  have hsub : ∀ u v : Fin 3,
      sphereBall a (scaleRadius a) (fixedPt a u) ⊆ sphereBall a (scaleRadius a) (fixedPt a v) := by
    intro u v x hx
    obtain rfl | huv := eq_or_ne u v
    · exact hx
    · obtain ⟨hx_norm, hx_lt⟩ := mem_sphereBall_iff.mp hx
      rw [mem_sphereBall_iff]
      refine ⟨hx_norm, ?_⟩
      have hdiff : ‖fixedPt a u - fixedPt a v‖ = scaleRadius a / Real.sqrt 3 := by
        simpa using norm_fixedPt_sub_fixedPt ha huv
      have hsqrt : 1 < Real.sqrt 3 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      have hdiff_lt : ‖fixedPt a u - fixedPt a v‖ < scaleRadius a :=
        hdiff ▸ div_lt_self (scaleRadius_pos ha) hsqrt
      rw [show x - fixedPt a v = (x - fixedPt a u) + (fixedPt a u - fixedPt a v) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx_lt hdiff_lt)
  exact Set.Subset.antisymm (hsub i j) (hsub j i)

/-- In `ℂ_[3]` (`a ≠ 0`), all three maximum Siegel disks `maxSiegelDisk (invSqMap a) (fixedPt a i)`
coincide (`SI(x_1) = SI(x_2) = SI(x_3)`). -/
theorem maxSiegelDisk_fixedPt_eq_three {a : ℂ_[3]} (ha : a ≠ 0) (i j : Fin 3) :
    Dynamics.maxSiegelDisk (invSqMap a) (fixedPt a i) =
      Dynamics.maxSiegelDisk (invSqMap a) (fixedPt a j) := by
  rw [maxSiegelDisk_fixedPt_eq_sphereBall le_rfl ha i,
    maxSiegelDisk_fixedPt_eq_sphereBall le_rfl ha j, sphereBall_fixedPt_eq_three ha i j]

/-- In `ℂ_[3]` (`a ≠ 0`), all three sphere-relative maximum Siegel disks coincide. -/
theorem maxSiegelDiskOn_sphere_fixedPt_eq_three {a : ℂ_[3]} (ha : a ≠ 0) (i j : Fin 3) :
    Dynamics.maxSiegelDiskOn (invSqMap a) (Metric.sphere (0 : ℂ_[3]) (scaleRadius a))
        (fixedPt a i) =
      Dynamics.maxSiegelDiskOn (invSqMap a) (Metric.sphere (0 : ℂ_[3]) (scaleRadius a))
        (fixedPt a j) := by
  rw [maxSiegelDiskOn_sphere_fixedPt_eq_sphereBall le_rfl ha i,
    maxSiegelDiskOn_sphere_fixedPt_eq_sphereBall le_rfl ha j, sphereBall_fixedPt_eq_three ha i j]

/-- For `p > 3`, `a ≠ 0`, and `j ≠ k`, the maximum Siegel disks of `fixedPt a j` and `fixedPt a k`
are disjoint (`SI(x_j) ∩ SI(x_k) = ∅`). -/
theorem maxSiegelDisk_fixedPt_inter_eq_empty_of_three_lt {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    {a : ℂ_[p]} (ha : a ≠ 0) {j k : Fin 3} (hjk : j ≠ k) :
    Dynamics.maxSiegelDisk (invSqMap a) (fixedPt a j) ∩
      Dynamics.maxSiegelDisk (invSqMap a) (fixedPt a k) = ∅ := by
  rw [maxSiegelDisk_fixedPt_eq_sphereBall hp.le ha j,
    maxSiegelDisk_fixedPt_eq_sphereBall hp.le ha k]
  exact Set.disjoint_iff_inter_eq_empty.mp (pairwise_disjoint_sphereBall_of_ne_three hp.ne' ha hjk)

/-- For `p > 3`, `a ≠ 0`, and `j ≠ k`, the sphere-relative maximum Siegel disks of `fixedPt a j`
and `fixedPt a k` have empty intersection. -/
theorem maxSiegelDiskOn_sphere_fixedPt_inter_eq_empty_of_three_lt {p : ℕ} [Fact p.Prime]
    (hp : 3 < p) {a : ℂ_[p]} (ha : a ≠ 0) {j k : Fin 3} (hjk : j ≠ k) :
    Dynamics.maxSiegelDiskOn (invSqMap a) (Metric.sphere (0 : ℂ_[p]) (scaleRadius a))
        (fixedPt a j) ∩
      Dynamics.maxSiegelDiskOn (invSqMap a) (Metric.sphere (0 : ℂ_[p]) (scaleRadius a))
        (fixedPt a k) = ∅ := by
  rw [maxSiegelDiskOn_sphere_fixedPt_eq_sphereBall hp.le ha j,
    maxSiegelDiskOn_sphere_fixedPt_eq_sphereBall hp.le ha k]
  exact Set.disjoint_iff_inter_eq_empty.mp (pairwise_disjoint_sphereBall_of_ne_three hp.ne' ha hjk)

/-- Complete summary of the dynamics of `invSqMap a` on $S_\alpha(0)$ for `a ≠ 0`:
(1) for `p = 2`, the sphere-relative basin of each `fixedPt a j` is `sphereBall a (scaleRadius a)
(fixedPt a j)` and `equidistantLocus a` is forward-invariant; (2) for `p ≥ 3`, the maximum Siegel
disk of each `fixedPt a j` inside $S_\alpha(0)$ is `sphereBall a (scaleRadius a) (fixedPt a j)`
(all three equal for `p = 3`, pairwise disjoint for `p > 3`); (3) for `p ≥ 3`, any orbit in
`equidistantLocus a` either enters an invariant shell `sphereShell a μ (fixedPt a i)`
(`μ < scaleRadius a`) or stays in `equidistantLocus a`. -/
theorem sphereDynamics_main {p : ℕ} [Fact p.Prime] {a : ℂ_[p]} (ha : a ≠ 0) :
    (p = 2 →
      (∀ j : Fin 3,
        Dynamics.basinOn (invSqMap a) (Metric.sphere (0 : ℂ_[p]) (scaleRadius a))
          (fixedPt a j) = sphereBall a (scaleRadius a) (fixedPt a j)) ∧
      (∀ x ∈ equidistantLocus a, ∀ n ≥ 1, (invSqMap a)^[n] x ∈ equidistantLocus a)) ∧
    (3 ≤ p →
      (∀ j : Fin 3,
        Dynamics.maxSiegelDiskOn (invSqMap a) (Metric.sphere (0 : ℂ_[p]) (scaleRadius a))
          (fixedPt a j) = sphereBall a (scaleRadius a) (fixedPt a j)) ∧
      (p = 3 → ∀ i j : Fin 3,
        Dynamics.maxSiegelDiskOn (invSqMap a) (Metric.sphere (0 : ℂ_[p]) (scaleRadius a))
            (fixedPt a i) =
          Dynamics.maxSiegelDiskOn (invSqMap a) (Metric.sphere (0 : ℂ_[p]) (scaleRadius a))
            (fixedPt a j)) ∧
      (3 < p → ∀ j k : Fin 3, j ≠ k →
        Dynamics.maxSiegelDiskOn (invSqMap a) (Metric.sphere (0 : ℂ_[p]) (scaleRadius a))
            (fixedPt a j) ∩
          Dynamics.maxSiegelDiskOn (invSqMap a) (Metric.sphere (0 : ℂ_[p]) (scaleRadius a))
            (fixedPt a k) = ∅) ∧
      (∀ x ∈ equidistantLocus a,
        (∃ n₀ : ℕ, ∃ μ < scaleRadius a,
            (∀ n ≤ n₀, (invSqMap a)^[n] x ∈ equidistantLocus a) ∧
              ∃ i : Fin 3, ∀ n > n₀, (invSqMap a)^[n] x ∈ sphereShell a μ (fixedPt a i)) ∨
          (∀ n ≥ 1, (invSqMap a)^[n] x ∈ equidistantLocus a))) := by
  refine ⟨fun hp2 ↦ ?_, fun hp3_le ↦ ⟨fun j ↦
      maxSiegelDiskOn_sphere_fixedPt_eq_sphereBall hp3_le ha j,
    fun hp3 i j ↦ ?_,
    fun hp3_lt j k hjk ↦
      maxSiegelDiskOn_sphere_fixedPt_inter_eq_empty_of_three_lt hp3_lt ha hjk,
    fun x hx ↦ equidistantLocus_orbit_dichotomy_of_three_le hp3_le ha hx⟩⟩
  · subst hp2
    exact ⟨fun j ↦ basinOn_sphere_fixedPt_two ha j,
      fun x hx n _ ↦ iterate_mem_equidistantLocus_two ha hx n⟩
  · subst hp3; exact maxSiegelDiskOn_sphere_fixedPt_eq_three ha i j

end MainSphereDynamics

end PadicComplex

end Papers.arxiv_2101_05750
