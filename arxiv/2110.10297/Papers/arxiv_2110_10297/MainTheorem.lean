module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Danielyan, Spyros Pasias, "On a
   boundary property of Blaschke products", arXiv:2110.10297, https://arxiv.org/abs/2110.10297.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_10297.AuxiliaryResults
public import Papers.arxiv_2110_10297.DanielyanHInfty
public import Papers.arxiv_2110_10297.Defs

/-!
# Section 3: Main Theorem (Theorem 1) and Necessity/Sufficiency Steps

This module formalizes Section 3 of Arthur A. Danielyan and Spyros Pasias, *On a boundary property
of Blaschke products* (`arXiv:2110.10297`), proving **Theorem 1** faithfully along the paper's
exact reasoning chain:

* `Papers.arxiv_2110_10297.proof_step_1_unimodular_limit` (**Step 1**, `main.tex:215–220`): if
  a Blaschke product `B` has unrestricted limit `d` at `z₀ ∈ T`, then `‖d‖ = 1` (via Theorem B,
  under standard Lean axioms).
* `Papers.arxiv_2110_10297.proof_step_2_compl_isOpen` (**Step 2**, `main.tex:222–230`): under
  the standing assumption `HasBoundaryBehaviorOn B E` (`B` has no radial limits on `E` and
  unrestricted limits on `T \ E`), `T \ E` is open (and hence `E` is closed), via Step 1,
  zero-closure exclusion, and Hoffman's analytic continuation theorem (under standard Lean axioms).
* `Papers.arxiv_2110_10297.theorem_1_necessity`: necessity direction of Theorem 1 (`main.tex`,
  lines 205–230) via Theorem A, Step 1, and Step 2 (under standard Lean axioms).
* `Papers.arxiv_2110_10297.theorem_1_sufficiency`: sufficiency direction of Theorem 1 (`main.tex`,
  lines 232–256) via closed nullity $\implies F_\sigma \cap G_\delta$, Theorem D, Theorem C
  rescaled to the unit ball, and Theorem E (under standard Lean axioms).
* `Papers.arxiv_2110_10297.theorem_1`: full equivalence of **Theorem 1** (`main.tex:133–135`),
  proved unconditionally under standard Lean axioms.

## Source correspondence

Corresponds to `main.tex`:
- Section 3, lines 215–220: `proof_step_1_unimodular_limit`.
- Section 3, lines 222–230: `proof_step_2_compl_isOpen`.
- Section 3, lines 205–230: `theorem_1_necessity`.
- Section 3, lines 232–256: `theorem_1_sufficiency`.
- Section 1, lines 133–134 & Section 3, line 258: `theorem_1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_10297

open Complex Filter MeasureTheory Metric PaperLib Set Topology

/-- **Step 1** (`arXiv:2110.10297`, Section 3, lines 215–220): if a Blaschke product `B` has
unrestricted limit `d` at `z₀ ∈ T`, then `‖d‖ = 1`.

Follows the paper's proof directly via Theorem B (`theorem_B`): every neighborhood of `z₀` on `T`
contains a point `w` where `B` has radial limit of modulus `1`, forcing `‖d‖ = 1`. -/
theorem proof_step_1_unimodular_limit
    {B : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    (hB : Complex.IsBlaschkeElement B) {z₀ : Circle} {d : ℂ}
    (hd : HasCircleUnrestrictedLimitAt B z₀ d) : ‖d‖ = 1 := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasCircleUnrestrictedLimitAt_tendsto_iff.mp hd) (ε / 2) (half_pos hε)
  have hB_ae := theorem_B hB
  have hpos : 0 < circleLebesgueMeasure (Metric.ball z₀ (δ / 2)) :=
    circleLebesgueMeasure_nhds_pos z₀ (Metric.ball_mem_nhds z₀ (half_pos hδ))
  have hne : (Metric.ball z₀ (δ / 2) ∩
      {w : Circle | ∃ L : ℂ, HasCircleRadialLimitAt B w L ∧ ‖L‖ = 1}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hpos.ne' (measure_mono_null
      ((Set.disjoint_iff_inter_eq_empty.mpr hemp).subset_compl_right) (ae_iff.mp hB_ae))
  rcases hne with ⟨w, hw_ball, L, hL_rad, hL_norm⟩
  have hlt1 : max (0 : ℝ) (1 - δ / 2) < 1 := max_lt zero_lt_one (by linarith)
  have hev : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      |‖Complex.bcfZeroExtend B.1 ((r : ℂ) * (w : ℂ))‖ - ‖d‖| ≤ ε / 2 := by
    filter_upwards [Ioo_mem_nhdsLT hlt1] with r hr
    have hr0 : 0 < r := (le_max_left 0 _).trans_lt hr.1
    have hr_sub : 1 - r < δ / 2 := by linarith [(le_max_right 0 (1 - δ / 2)).trans_lt hr.1]
    have hmem_ball : (r : ℂ) * (w : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        Circle.norm_coe, mul_one]
      exact hr.2
    have hdist_z₀ : dist ((r : ℂ) * (w : ℂ)) (z₀ : ℂ) < δ := by
      calc dist ((r : ℂ) * (w : ℂ)) (z₀ : ℂ)
          ≤ dist ((r : ℂ) * (w : ℂ)) (w : ℂ) + dist (w : ℂ) (z₀ : ℂ) := dist_triangle _ _ _
        _ = ‖((r : ℂ) - 1) * (w : ℂ)‖ + dist w z₀ := by rw [dist_eq_norm]; ring_nf; rfl
        _ = (1 - r) + dist w z₀ := by
            rw [norm_mul, Circle.norm_coe, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
              Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr.2), neg_sub]
        _ < δ / 2 + δ / 2 := add_lt_add hr_sub (Metric.mem_ball.mp hw_ball)
        _ = δ := add_halves δ
    exact (abs_norm_sub_norm_le _ _).trans
      (by rw [← dist_eq_norm]; exact (hclose hmem_ball hdist_z₀).le)
  have hnorm_lim :
      Tendsto (fun r : ℝ ↦ ‖Complex.bcfZeroExtend B.1 ((r : ℂ) * (w : ℂ))‖)
        (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    simpa [hL_norm] using (hasCircleRadialLimitAt_tendsto_iff.mp hL_rad).norm
  have hle : |1 - ‖d‖| ≤ ε / 2 := le_of_tendsto ((hnorm_lim.sub tendsto_const_nhds).abs) hev
  rw [Real.dist_eq, abs_sub_comm]; linarith

/-- **Step 2** (`arXiv:2110.10297`, Section 3, lines 222–230): under the standing assumption
`HasBoundaryBehaviorOn B E` (`B` has no radial limits on `E` and unrestricted limits on `T \ E`),
the set `T \ E` is open in `T` (and hence `E` is closed).

Follows the paper's proof via Step 1 (`proof_step_1_unimodular_limit`), zero-closure exclusion,
and Hoffman's Blaschke analytic continuation theorem. -/
theorem proof_step_2_compl_isOpen
    {B : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    (hB : Complex.IsBlaschkeElement B) {E : Set Circle}
    (hbeh : HasBoundaryBehaviorOn B E) :
    IsOpen (Eᶜ : Set Circle) := by
  have hno_rad := (hasBoundaryBehaviorOn_iff.mp hbeh).1
  have hunr := (hasBoundaryBehaviorOn_iff.mp hbeh).2
  rw [isOpen_iff_forall_mem_open]
  intro z₀ hz₀
  obtain ⟨d, hd⟩ := hasSomeCircleUnrestrictedLimitAt_iff.mp (hunr z₀ hz₀)
  have hd_norm : ‖d‖ = 1 := proof_step_1_unimodular_limit hB hd
  have hz₀_notMem : (z₀ : ℂ) ∉ closure (Complex.blaschkeElementZeros B) := by
    intro hmem
    have hne : (𝓝[Complex.blaschkeElementZeros B] (z₀ : ℂ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hmem
    have hlim_d :
        Tendsto (Complex.bcfZeroExtend B.1)
          (𝓝[Complex.blaschkeElementZeros B] (z₀ : ℂ)) (𝓝 d) :=
      (hasCircleUnrestrictedLimitAt_tendsto_iff.mp hd).mono_left
        (nhdsWithin_mono (z₀ : ℂ) (Complex.blaschkeElementZeros_subset_ball B))
    have hlim_0 :
        Tendsto (Complex.bcfZeroExtend B.1)
          (𝓝[Complex.blaschkeElementZeros B] (z₀ : ℂ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_iff.mpr (Filter.Eventually.of_forall
        fun _ hz ↦ (Complex.bcfZeroExtend_eq_zero_of_mem_blaschkeElementZeros hz).symm))
    have hd0 : d = 0 := tendsto_nhds_unique hlim_d hlim_0
    rw [hd0, norm_zero] at hd_norm
    exact zero_ne_one hd_norm
  let I : Set Circle :=
    (((↑) : Circle → ℂ) ⁻¹' (closure (Complex.blaschkeElementZeros B))ᶜ)
  have hI_open : IsOpen I := isClosed_closure.isOpen_compl.preimage continuous_subtype_val
  have hz₀_I : z₀ ∈ I := hz₀_notMem
  have hI_ext : ExtendsAnalyticallyToCircleSet B I := by
    refine extendsAnalyticallyToCircleSet_iff.mpr
      (hB.extendsAnalyticallyAcross_of_disjoint_closure_zeros
        (fun _ ⟨w, _, hEq⟩ ↦ hEq ▸ w.2) ?_)
    rw [Set.disjoint_left]
    rintro _ ⟨w, hwI, rfl⟩ hcl
    exact hwI hcl
  have hI_sub : I ⊆ Eᶜ := by
    intro w hwI hwE
    exact hno_rad w hwE (hI_ext.hasSomeCircleUnrestrictedLimitAt hwI).hasSomeCircleRadialLimitAt
  exact ⟨I, hI_sub, hI_open, hz₀_I⟩

/-- **Necessity of Theorem 1** (`arXiv:2110.10297`, Section 3, lines 205–230): if there exists a
Blaschke product `B` with no radial limits on `E ⊆ T` and unrestricted limits on `T \ E`, then `E`
is a closed subset of `T` of Lebesgue measure zero. -/
theorem theorem_1_necessity {E : Set Circle}
    (h : ∃ B : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1),
      Complex.IsBlaschkeElement B ∧ HasBoundaryBehaviorOn B E) :
    IsClosed E ∧ circleLebesgueMeasure E = 0 := by
  obtain ⟨B, hB, hbeh⟩ := h
  have hclosed : IsClosed E := by
    rw [← isOpen_compl_iff]
    exact proof_step_2_compl_isOpen hB hbeh
  have hnull : circleLebesgueMeasure E = 0 := by
    obtain ⟨E₀, hE₀_null, hE₀_rad⟩ := theorem_A B
    have hno_rad := (hasBoundaryBehaviorOn_iff.mp hbeh).1
    refine measure_mono_null (fun z₀ hz₀E ↦ ?_) hE₀_null
    by_contra hz₀_not
    exact hno_rad z₀ hz₀E (hE₀_rad z₀ hz₀_not)
  exact ⟨hclosed, hnull⟩

/-- **Sufficiency of Theorem 1** (`arXiv:2110.10297`, Section 3, lines 232–256): if `E ⊆ T` is a
closed set of Lebesgue measure zero, then there exists a Blaschke product `I` having no radial
limits on `E` and possessing an unrestricted limit at every point of `T \ E`. -/
theorem theorem_1_sufficiency {E : Set Circle}
    (hE_closed : IsClosed E) (hE_null : circleLebesgueMeasure E = 0) :
    ∃ I : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1),
      Complex.IsBlaschkeElement I ∧ HasBoundaryBehaviorOn I E := by
  have hE_fsigma : Descriptive.IsBoldfaceSigma0 2 E :=
    (Descriptive.isBoldfacePi0_one_iff.mpr hE_closed).isBoldfaceSigma0_succ
  have hE_gdelta : IsGδ E := hE_closed.isGδ
  obtain ⟨B₀, f₁, hB₀, hB₀_ext, hB₀_rad, hf₁_norm, hf₁_ne, hf₁_rad⟩ :=
    theorem_D_implies_hypotheses_of_theorem_E hE_null hE_fsigma hE_gdelta
  obtain ⟨g₀, hg₀_norm, hg₀_beh⟩ := danielyan_hInfty_sufficiency hE_fsigma hE_null
  obtain ⟨I, hI, hI_ext, hI_diff⟩ :=
    theorem_E hB₀ hB₀_ext hB₀_rad hf₁_norm hf₁_ne hf₁_rad hg₀_norm
  have hI_ext' : ExtendsAnalyticallyToCircleSet I Eᶜ := by
    rwa [hE_closed.closure_eq] at hI_ext
  refine ⟨I, hI, hasBoundaryBehaviorOn_iff.mpr ⟨?_, ?_⟩⟩
  · intro ζ hζE
    exact not_hasSomeCircleRadialLimitAt_of_sub_zero (hI_diff ζ hζE)
      ((hasBoundaryBehaviorOn_iff.mp hg₀_beh).1 ζ hζE)
  · intro ζ hζ_compl
    exact hI_ext'.hasSomeCircleUnrestrictedLimitAt hζ_compl

/-- **Theorem 1** (`arXiv:2110.10297`, Abstract & Section 1, lines 133–134; Section 3, line 258):
for a subset `E` of the unit circle `T`, there exists a Blaschke product which has no radial limits
on `E` and has an unrestricted limit at each point of `T \ E` if and only if `E` is a closed set of
Lebesgue measure zero. -/
theorem theorem_1 (E : Set Circle) :
    (∃ B : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1),
      Complex.IsBlaschkeElement B ∧ HasBoundaryBehaviorOn B E) ↔
    IsClosed E ∧ circleLebesgueMeasure E = 0 :=
  ⟨theorem_1_necessity, fun ⟨hc, hn⟩ ↦ theorem_1_sufficiency hc hn⟩

end Papers.arxiv_2110_10297

end
