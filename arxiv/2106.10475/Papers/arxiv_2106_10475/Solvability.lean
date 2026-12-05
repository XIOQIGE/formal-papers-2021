module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessia E. Kogoj, Ermanno Lanconelli, "On
   the Perron solution of the caloric Dirichlet problem: an elementary approach",
   arXiv:2106.10475, https://arxiv.org/abs/2106.10475, DOI:
   https://doi.org/10.1007/s00028-022-00795-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10475.Polynomials
public import Papers.arxiv_2106_10475.DirectedSup
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UniformSpace.Dini

/-!
# Solvability of the Caloric Dirichlet Problem on Caloric Bowls

This module formalizes Section 2 and the final subsection of Appendix A of `arXiv:2106.10475v1`:
1. Uniform polynomial approximation on the compact normal boundary $\partial_n B(0, r)$ via the
   Stone–Weierstrass theorem (`exists_mvPoly_near_of_continuousOn_normalBoundary`).
2. Unique solvability of the caloric Dirichlet problem on any caloric bowl $B(z_0, r)$ for
   continuous boundary data $\varphi \in C(\partial_n B(z_0, r), \mathbb{R})$ (`Theorem 2.1`,
   `existsUnique_caloricBowl_dirichlet`), continuity of the solution $u_\varphi^B$ up to
   $\overline{B(z_0, r)}$ (`Remark 2.2`, `continuousOn_closure_caloricBowlSolution`), and order,
   bound, and linearity properties of `caloricBowlSolution`.
3. The monotone extension operator $f \mapsto h_f^B = \sup \{u_\varphi^B : \varphi \in
   C(\partial_n B, \mathbb{R}),\; \varphi \le f\}$ for bounded-above lower semicontinuous data
   $f$ on $\partial_n B$ (`Appendix A`, `caloricBowlLscExtension`), including its caloricity on $B$,
   coincidence with $f$ on $\partial_n B$, continuity on $\hat{B}$, and lower semicontinuity on
   $\overline{B}$.

## Main declarations

* `Papers.arxiv_2106_10475.exists_mvPoly_near_of_continuousOn_normalBoundary`: uniform polynomial
  approximation on $\partial_n B(0, r)$ via Stone–Weierstrass.
* `Papers.arxiv_2106_10475.caloricBowlSolution`,
  `Papers.arxiv_2106_10475.existsUnique_caloricBowl_dirichlet`,
  `Papers.arxiv_2106_10475.continuousOn_closure_caloricBowlSolution`: unique solution
  $u_\varphi^B$ to the caloric Dirichlet problem on $B(z_0, r)$ (`Theorem 2.1` and `Remark 2.2`).
* `Papers.arxiv_2106_10475.caloricBowlLscFamily`,
  `Papers.arxiv_2106_10475.caloricBowlLscExtension`,
  `Papers.arxiv_2106_10475.isCaloricOn_caloricBowlLscExtension`,
  `Papers.arxiv_2106_10475.eqOn_normalBoundary_caloricBowlLscExtension`,
  `Papers.arxiv_2106_10475.continuousOn_caloricBowlHat_caloricBowlLscExtension`,
  `Papers.arxiv_2106_10475.lowerSemicontinuousOn_closure_caloricBowlLscExtension`: the operator
  $f \mapsto h_f^B$ on bounded-above lower semicontinuous boundary functions (`Appendix A`).

## Source correspondence

* Section 2 (`dirichlet.tex`, Theorem `\ref{casamia}` / `\eqref{dueuno}`, lines 168–194): unique
  solvability of the Dirichlet problem on $B(z_0, r)$ and positivity for nonnegative data.
* Section 2 (`dirichlet.tex`, Remark 2.2, lines 196–198): continuity of $u_\varphi^B$ up to
  $\overline{B(z_0, r)}$.
* Appendix A (`dirichlet.tex`, lines 311–331): the operator $f \mapsto h_f^B$ for bounded-above
  lower semicontinuous functions on $\partial_n B$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_10475

open Filter InnerProductSpace Metric MvPolynomial Set Topology

/-! ### 1. Polynomial Approximation on $\partial_n B(0, r)$ -/

private def polyRestrictAlgHom {N : ℕ} (r : ℝ) :
    MvPolynomial (Fin N ⊕ Unit) ℝ →ₐ[ℝ] C(caloricNormalBoundary (0 : SpaceTime N) r, ℝ) where
  toFun p := ⟨fun z ↦ polyEvalSpaceTime p z.1,
    (continuous_polyEvalSpaceTime p).comp continuous_subtype_val⟩
  map_one' := by ext z; simp
  map_mul' p q := by ext z; simp
  map_zero' := by ext z; simp
  map_add' p q := by ext z; simp
  commutes' c := by ext z; simp

private theorem separatesPoints_polyRestrictAlgHom_range {N : ℕ} (r : ℝ) :
    (polyRestrictAlgHom (N := N) r).range.SeparatesPoints := by
  intro z₁ z₂ hne
  have hz : z₁.1 ≠ z₂.1 := fun h ↦ hne (Subtype.ext h)
  by_cases hx : z₁.1.1 ≠ z₂.1.1
  · have hi : ∃ i : Fin N, z₁.1.1 i ≠ z₂.1.1 i := by
      by_contra hall; push Not at hall; exact hx (PiLp.ext hall)
    obtain ⟨i, hi⟩ := hi
    refine ⟨⇑(polyRestrictAlgHom (N := N) r (MvPolynomial.X (Sum.inl i))),
      ⟨polyRestrictAlgHom (N := N) r (MvPolynomial.X (Sum.inl i)),
        ⟨MvPolynomial.X (Sum.inl i), rfl⟩, rfl⟩, ?_⟩
    simpa [polyRestrictAlgHom] using hi
  · push Not at hx
    have ht : z₁.1.2 ≠ z₂.1.2 := fun ht ↦ hz (Prod.ext hx ht)
    refine ⟨⇑(polyRestrictAlgHom (N := N) r (MvPolynomial.X (Sum.inr ()))),
      ⟨polyRestrictAlgHom (N := N) r (MvPolynomial.X (Sum.inr ())),
        ⟨MvPolynomial.X (Sum.inr ()), rfl⟩, rfl⟩, ?_⟩
    simpa [polyRestrictAlgHom] using ht

/-- Uniform polynomial approximation on the compact normal boundary $\partial_n B(0, r)$ via the
Stone–Weierstrass theorem (`dirichlet.tex`, lines 184–185). -/
theorem exists_mvPoly_near_of_continuousOn_normalBoundary {N : ℕ} {r ε : ℝ}
    (hr : 0 < r) {φ : SpaceTime N → ℝ}
    (hφ : ContinuousOn φ (caloricNormalBoundary (0 : SpaceTime N) r)) (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin N ⊕ Unit) ℝ,
      ∀ z ∈ caloricNormalBoundary (0 : SpaceTime N) r, |polyEvalSpaceTime p z - φ z| < ε := by
  have _ := nonempty_caloricNormalBoundary (0 : SpaceTime N) hr.le
  have : CompactSpace (caloricNormalBoundary (0 : SpaceTime N) r) :=
    isCompact_iff_compactSpace.mp (isCompact_caloricNormalBoundary 0 r)
  obtain ⟨⟨g, p, rfl⟩, happrox⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      (polyRestrictAlgHom (N := N) r).range (separatesPoints_polyRestrictAlgHom_range r)
      (fun z : caloricNormalBoundary (0 : SpaceTime N) r ↦ φ z.1)
      (continuousOn_iff_continuous_domRestrict.mp hφ) ε hε
  refine ⟨p, fun z hz ↦ ?_⟩
  simpa [polyRestrictAlgHom, Real.norm_eq_abs] using happrox ⟨z, hz⟩

/-! ### 2. Caloric Dirichlet Problem on $B(z_0, r)$ (Theorem 2.1 and Remark 2.2) -/

private theorem closure_caloricBowl_eq_image_add {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) :
    closure (caloricBowl z₀ r) = (fun z ↦ z₀ + z) '' closure (caloricBowl 0 r) := by
  rw [caloricBowl_eq_image_add z₀ r, ← Homeomorph.coe_addLeft z₀,
    ← (Homeomorph.addLeft z₀).image_closure]

private theorem sub_mem_closure_caloricBowl_iff {N : ℕ} {z₀ z : SpaceTime N} {r : ℝ} :
    z - z₀ ∈ closure (caloricBowl 0 r) ↔ z ∈ closure (caloricBowl z₀ r) := by
  rw [closure_caloricBowl_eq_image_add z₀ r]
  refine ⟨fun hz ↦ ⟨z - z₀, hz, add_sub_cancel z₀ z⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩
  rwa [add_sub_cancel_left]

private theorem exists_caloricBowl_dirichlet_zero {N : ℕ} {r : ℝ} (hr : 0 < r)
    {φ : SpaceTime N → ℝ} (hφ : ContinuousOn φ (caloricNormalBoundary (0 : SpaceTime N) r)) :
    ∃ u : SpaceTime N → ℝ,
      IsCaloricOn u (caloricBowl (0 : SpaceTime N) r) ∧
      ContinuousOn u (closure (caloricBowl (0 : SpaceTime N) r)) ∧
      Set.EqOn u φ (caloricNormalBoundary (0 : SpaceTime N) r) := by
  classical
  choose p hp using fun k : ℕ ↦
    exists_mvPoly_near_of_continuousOn_normalBoundary hr hφ (by positivity : (0 : ℝ) < 1 / (k + 1))
  let u_seq : ℕ → SpaceTime N → ℝ :=
    fun k ↦ polyEvalSpaceTime (caloricPolyHarmonicExtension (p k))
  have hu_cal : ∀ k : ℕ, IsCaloricOn (u_seq k) (caloricBowl (0 : SpaceTime N) r) := fun k ↦
    (isCaloricOn_caloricPolyHarmonicExtension (p k)).mono (Set.subset_univ _)
  have hu_cont : ∀ k : ℕ, ContinuousOn (u_seq k) (closure (caloricBowl (0 : SpaceTime N) r)) :=
    fun k ↦ (continuous_polyEvalSpaceTime _).continuousOn
  have hu_near : ∀ k : ℕ, ∀ z ∈ caloricNormalBoundary (0 : SpaceTime N) r,
      |u_seq k z - φ z| < 1 / ((k : ℝ) + 1) := fun k z hz ↦ by
    have hbdry := eqOn_caloricPolyHarmonicExtension_paraboloidBoundary (p k)
      (caloricNormalBoundary_zero_subset_paraboloidBoundary r hz)
    dsimp only [u_seq]; rw [hbdry]; exact hp k z hz
  have hinv_le : ∀ {K k : ℕ}, K ≤ k → 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := fun hk ↦
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  have hcauchy : UniformCauchySeqOn u_seq atTop (closure (caloricBowl (0 : SpaceTime N) r)) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
    refine ⟨K, fun k hk h hh z hz ↦ ?_⟩
    have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have h2K : 2 / ((K : ℝ) + 1) < ε := by
      have hK_gt : 2 / ε < (K : ℝ) + 1 := hK.trans (by linarith)
      rw [div_lt_iff₀ hK_pos]; rw [div_lt_iff₀ hε] at hK_gt; linarith
    have hbdry_kh : ∀ w ∈ caloricNormalBoundary (0 : SpaceTime N) r,
        |(u_seq k - u_seq h) w| ≤ 2 / ((K : ℝ) + 1) := by
      intro w hw
      have htri : |u_seq k w - u_seq h w| ≤ |u_seq k w - φ w| + |u_seq h w - φ w| := by
        simpa [sub_sub_sub_cancel_right, abs_sub_comm] using
          abs_sub_le (u_seq k w) (φ w) (u_seq h w)
      simp only [Pi.sub_apply]
      linarith [(hu_near k w hw).le, (hu_near h w hw).le, hinv_le hk, hinv_le hh,
        show 1 / ((K : ℝ) + 1) + 1 / ((K : ℝ) + 1) = 2 / ((K : ℝ) + 1) by ring]
    have hcl_kh := abs_le_on_closure_caloricBowl_of_isCaloricOn hr ((hu_cont k).sub (hu_cont h))
      ((hu_cal k).sub (hu_cal h) (isOpen_caloricBowl 0 r)) hbdry_kh z hz
    rw [Real.dist_eq]
    exact lt_of_le_of_lt hcl_kh h2K
  have hpt_conv : ∀ z ∈ closure (caloricBowl (0 : SpaceTime N) r),
      ∃ y : ℝ, Tendsto (fun k ↦ u_seq k z) atTop (𝓝 y) := fun z hz ↦
    cauchySeq_tendsto_of_complete (hcauchy.cauchySeq hz)
  let u : SpaceTime N → ℝ := fun z ↦
    if hz : z ∈ closure (caloricBowl (0 : SpaceTime N) r) then
      Classical.choose (hpt_conv z hz)
    else 0
  have hunif : TendstoUniformlyOn u_seq u atTop (closure (caloricBowl (0 : SpaceTime N) r)) := by
    refine hcauchy.tendstoUniformlyOn_of_tendsto fun z hz ↦ ?_
    simp only [u, hz, ↓reduceDIte]
    exact Classical.choose_spec (hpt_conv z hz)
  refine ⟨u,
    isCaloricOn_of_tendstoUniformlyOn_compact (isOpen_caloricBowl 0 r) hu_cal
      (fun _ _ hK ↦ hunif.mono (hK.trans subset_closure)),
    hunif.continuousOn (.of_forall hu_cont), fun z hz ↦ ?_⟩
  have hlim_u := hunif.tendsto_at (caloricNormalBoundary_subset_closure 0 hr hz)
  have hlim_φ : Tendsto (fun k ↦ u_seq k z) atTop (𝓝 (φ z)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    filter_upwards [eventually_ge_atTop K] with k hk
    have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have h2 : 1 / ((K : ℝ) + 1) < ε := by
      have hlt : 1 / ε < (K : ℝ) + 1 := hK.trans (by linarith)
      rw [div_lt_iff₀ hK_pos]; rw [div_lt_iff₀ hε] at hlt; linarith
    rw [Real.dist_eq]
    exact (hu_near k z hz).trans ((hinv_le hk).trans_lt h2)
  exact tendsto_nhds_unique hlim_u hlim_φ

/-- Existence of a caloric solution on $B(z_0, r)$ continuous on the full closure
$\overline{B(z_0, r)}$ and matching continuous data $\varphi$ on $\partial_n B(z_0, r)$. -/
theorem exists_caloricBowl_dirichlet_closure {N : ℕ} (z₀ : SpaceTime N) {r : ℝ}
    (hr : 0 < r) {φ : SpaceTime N → ℝ}
    (hφ : ContinuousOn φ (caloricNormalBoundary z₀ r)) :
    ∃ u : SpaceTime N → ℝ,
      IsCaloricOn u (caloricBowl z₀ r) ∧
      ContinuousOn u (closure (caloricBowl z₀ r)) ∧
      Set.EqOn u φ (caloricNormalBoundary z₀ r) := by
  have hφ₀ : ContinuousOn (fun w ↦ φ (z₀ + w)) (caloricNormalBoundary (0 : SpaceTime N) r) := by
    refine hφ.comp (continuous_const.add continuous_id).continuousOn fun w hw ↦ ?_
    rw [caloricNormalBoundary_eq_image_add z₀ r]
    exact ⟨w, hw, rfl⟩
  obtain ⟨u₀, hu₀_cal, hu₀_cont, hu₀_bdry⟩ := exists_caloricBowl_dirichlet_zero hr hφ₀
  refine ⟨fun z ↦ u₀ (z - z₀), ?_,
    hu₀_cont.comp (continuous_id.sub continuous_const).continuousOn
      (fun _ hz ↦ sub_mem_closure_caloricBowl_iff.mpr hz),
    fun z hz ↦ by simp only [hu₀_bdry (mem_caloricNormalBoundary_iff_sub.mp hz), add_sub_cancel]⟩
  have hpre : ((fun z ↦ z - z₀) ⁻¹' caloricBowl (0 : SpaceTime N) r) = caloricBowl z₀ r := by
    ext z; simp
  simpa [hpre] using hu₀_cal.comp_sub_right z₀

/-- The unique caloric Dirichlet solution $u_\varphi^B$ on $B = B(z_0, r)$ with boundary data
$\varphi \in C(\partial_n B, \mathbb{R})$ (`Theorem 2.1`), extended by $0$ outside
$\overline{B}$. -/
def caloricBowlSolution {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) (φ : SpaceTime N → ℝ)
    (z : SpaceTime N) : ℝ :=
  ⨆ h : 0 < r ∧ ContinuousOn φ (caloricNormalBoundary z₀ r) ∧
      z ∈ closure (caloricBowl z₀ r),
    Classical.choose (exists_caloricBowl_dirichlet_closure z₀ h.1 h.2.1) z

/-- Pointwise unfolding of `caloricBowlSolution`. -/
theorem caloricBowlSolution_def {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) (φ : SpaceTime N → ℝ)
    (z : SpaceTime N) :
    caloricBowlSolution z₀ r φ z =
      ⨆ h : 0 < r ∧ ContinuousOn φ (caloricNormalBoundary z₀ r) ∧
          z ∈ closure (caloricBowl z₀ r),
        Classical.choose (exists_caloricBowl_dirichlet_closure z₀ h.1 h.2.1) z := by
  rw [caloricBowlSolution]

/-- Outside $\overline{B(z_0, r)}$, `caloricBowlSolution` vanishes identically. -/
theorem caloricBowlSolution_eq_zero_of_notMem_closure {N : ℕ} (z₀ : SpaceTime N) (r : ℝ)
    (φ : SpaceTime N → ℝ) {z : SpaceTime N} (hz : z ∉ closure (caloricBowl z₀ r)) :
    caloricBowlSolution z₀ r φ z = 0 := by
  rw [caloricBowlSolution_def, ciSup_neg fun h ↦ hz h.2.2, Real.sSup_empty]

/-- The solution $u_\varphi^B = \mathrm{caloricBowlSolution}\,z_0\,r\,\varphi$ is caloric in
$B(z_0, r)$. -/
theorem isCaloricOn_caloricBowlSolution {N : ℕ} {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    {φ : SpaceTime N → ℝ} (hφ : ContinuousOn φ (caloricNormalBoundary z₀ r)) :
    IsCaloricOn (caloricBowlSolution z₀ r φ) (caloricBowl z₀ r) := by
  have hspec := Classical.choose_spec (exists_caloricBowl_dirichlet_closure z₀ hr hφ)
  refine hspec.1.congr (isOpen_caloricBowl z₀ r) fun z hz ↦ ?_
  rw [caloricBowlSolution_def, ciSup_pos ⟨hr, hφ, subset_closure hz⟩]

/-- **Remark 2.2** (`dirichlet.tex`, lines 196–198): the solution $u_\varphi^B$ of the caloric
Dirichlet problem on $B(z_0, r)$ is continuous up to the entire closure $\overline{B(z_0, r)}$. -/
theorem continuousOn_closure_caloricBowlSolution {N : ℕ} {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    {φ : SpaceTime N → ℝ} (hφ : ContinuousOn φ (caloricNormalBoundary z₀ r)) :
    ContinuousOn (caloricBowlSolution z₀ r φ) (closure (caloricBowl z₀ r)) := by
  have hspec := Classical.choose_spec (exists_caloricBowl_dirichlet_closure z₀ hr hφ)
  refine hspec.2.1.congr fun z hz ↦ ?_
  rw [caloricBowlSolution_def, ciSup_pos ⟨hr, hφ, hz⟩]

/-- The solution $u_\varphi^B$ is continuous on $B(z_0, r) \cup \partial_n B(z_0, r)$. -/
theorem continuousOn_caloricBowlSolution {N : ℕ} {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    {φ : SpaceTime N → ℝ} (hφ : ContinuousOn φ (caloricNormalBoundary z₀ r)) :
    ContinuousOn (caloricBowlSolution z₀ r φ) (caloricBowl z₀ r ∪ caloricNormalBoundary z₀ r) :=
  (continuousOn_closure_caloricBowlSolution hr hφ).mono
    (union_subset subset_closure (caloricNormalBoundary_subset_closure z₀ hr))

/-- The solution $u_\varphi^B$ attains the boundary values $\varphi$ on $\partial_n B(z_0, r)$. -/
theorem eqOn_normalBoundary_caloricBowlSolution {N : ℕ} {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    {φ : SpaceTime N → ℝ} (hφ : ContinuousOn φ (caloricNormalBoundary z₀ r)) :
    Set.EqOn (caloricBowlSolution z₀ r φ) φ (caloricNormalBoundary z₀ r) := by
  have hspec := Classical.choose_spec (exists_caloricBowl_dirichlet_closure z₀ hr hφ)
  intro z hz
  rw [caloricBowlSolution_def, ciSup_pos ⟨hr, hφ, caloricNormalBoundary_subset_closure z₀ hr hz⟩]
  exact hspec.2.2 hz

/-- **Theorem 2.1 (`casamia` / `\eqref{dueuno}`).** For every $z_0 \in \mathbb{R}^{N+1}$, $r > 0$,
and $\varphi \in C(\partial_n B(z_0, r), \mathbb{R})$, there exists a unique function $u_\varphi^B$
caloric in $B(z_0, r)$ and continuous up to $B(z_0, r) \cup \partial_n B(z_0, r)$ such that
$u_\varphi^B(z) = \varphi(z)$ for all $z \in \partial_n B(z_0, r)$. -/
theorem existsUnique_caloricBowl_dirichlet {N : ℕ} (z₀ : SpaceTime N) {r : ℝ} (hr : 0 < r)
    {φ : SpaceTime N → ℝ} (hφ : ContinuousOn φ (caloricNormalBoundary z₀ r)) :
    ∃ u : SpaceTime N → ℝ,
      IsCaloricOn u (caloricBowl z₀ r) ∧
      ContinuousOn u (caloricBowl z₀ r ∪ caloricNormalBoundary z₀ r) ∧
      Set.EqOn u φ (caloricNormalBoundary z₀ r) ∧
      ∀ v : SpaceTime N → ℝ,
        IsCaloricOn v (caloricBowl z₀ r) →
        ContinuousOn v (caloricBowl z₀ r ∪ caloricNormalBoundary z₀ r) →
        Set.EqOn v φ (caloricNormalBoundary z₀ r) →
        Set.EqOn v u (caloricBowl z₀ r ∪ caloricNormalBoundary z₀ r) := by
  refine ⟨caloricBowlSolution z₀ r φ, isCaloricOn_caloricBowlSolution hr hφ,
    continuousOn_caloricBowlSolution hr hφ, eqOn_normalBoundary_caloricBowlSolution hr hφ, ?_⟩
  intro v hv_cal hv_cont hv_bdry
  exact eqOn_caloricBowl_of_isCaloricOn_eqOn_normalBoundary hr hv_cont
    (continuousOn_caloricBowlSolution hr hφ) hv_cal (isCaloricOn_caloricBowlSolution hr hφ)
    fun z hz ↦ (hv_bdry hz).trans (eqOn_normalBoundary_caloricBowlSolution hr hφ hz).symm

private theorem eqOn_closure_of_continuousOn {N : ℕ} {s : Set (SpaceTime N)}
    {u v : SpaceTime N → ℝ} (heq : Set.EqOn u v s)
    (hu : ContinuousOn u (closure s)) (hv : ContinuousOn v (closure s)) :
    Set.EqOn u v (closure s) := by
  intro z hz
  obtain ⟨x, hx_mem, hx_lim⟩ := mem_closure_iff_seq_limit.mp hz
  have hx_within : Tendsto x atTop (𝓝[closure s] z) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x hx_lim
      (.of_forall fun n ↦ subset_closure (hx_mem n))
  exact tendsto_nhds_unique ((hu z hz).tendsto.comp hx_within)
    (((hv z hz).tendsto.comp hx_within).congr fun n ↦ (heq (hx_mem n)).symm)

/-- Uniqueness of `caloricBowlSolution` on the closure $\overline{B(z_0, r)}$. -/
theorem caloricBowlSolution_unique_on_closure {N : ℕ} {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    {φ v : SpaceTime N → ℝ} (hφ : ContinuousOn φ (caloricNormalBoundary z₀ r))
    (hv_cal : IsCaloricOn v (caloricBowl z₀ r))
    (hv_cont : ContinuousOn v (closure (caloricBowl z₀ r)))
    (hv_bdry : Set.EqOn v φ (caloricNormalBoundary z₀ r)) :
    Set.EqOn v (caloricBowlSolution z₀ r φ) (closure (caloricBowl z₀ r)) := by
  have heq_open : Set.EqOn v (caloricBowlSolution z₀ r φ) (caloricBowl z₀ r) := fun z hz ↦
    eqOn_caloricBowl_of_isCaloricOn_eqOn_normalBoundary hr
      (hv_cont.mono (union_subset subset_closure (caloricNormalBoundary_subset_closure z₀ hr)))
      (continuousOn_caloricBowlSolution hr hφ) hv_cal (isCaloricOn_caloricBowlSolution hr hφ)
      (fun w hw ↦ (hv_bdry hw).trans (eqOn_normalBoundary_caloricBowlSolution hr hφ hw).symm)
      (Or.inl hz)
  exact eqOn_closure_of_continuousOn heq_open hv_cont
    (continuousOn_closure_caloricBowlSolution hr hφ)

/-- Upper constant bound for `caloricBowlSolution` on $\overline{B(z_0, r)}$. -/
theorem caloricBowlSolution_le_of_le {N : ℕ} {z₀ : SpaceTime N} {r m : ℝ} (hr : 0 < r)
    {φ : SpaceTime N → ℝ} (hφ : ContinuousOn φ (caloricNormalBoundary z₀ r))
    (hle : ∀ z ∈ caloricNormalBoundary z₀ r, φ z ≤ m) :
    ∀ z ∈ closure (caloricBowl z₀ r), caloricBowlSolution z₀ r φ z ≤ m :=
  le_on_closure_caloricBowl_of_heatOp_nonneg hr
    (continuousOn_closure_caloricBowlSolution hr hφ)
    (isCaloricOn_caloricBowlSolution hr hφ).contDiffOn_two
    (fun _ hz ↦ ((isCaloricOn_caloricBowlSolution hr hφ).heatOp_eq_zero hz).ge)
    fun z hz ↦ by rw [eqOn_normalBoundary_caloricBowlSolution hr hφ hz]; exact hle z hz

/-- Lower constant bound for `caloricBowlSolution` on $\overline{B(z_0, r)}$. -/
theorem le_caloricBowlSolution_of_le {N : ℕ} {z₀ : SpaceTime N} {r m : ℝ} (hr : 0 < r)
    {φ : SpaceTime N → ℝ} (hφ : ContinuousOn φ (caloricNormalBoundary z₀ r))
    (hle : ∀ z ∈ caloricNormalBoundary z₀ r, m ≤ φ z) :
    ∀ z ∈ closure (caloricBowl z₀ r), m ≤ caloricBowlSolution z₀ r φ z :=
  ge_on_closure_caloricBowl_of_heatOp_nonpos hr
    (continuousOn_closure_caloricBowlSolution hr hφ)
    (isCaloricOn_caloricBowlSolution hr hφ).contDiffOn_two
    (fun _ hz ↦ ((isCaloricOn_caloricBowlSolution hr hφ).heatOp_eq_zero hz).le)
    fun z hz ↦ by rw [eqOn_normalBoundary_caloricBowlSolution hr hφ hz]; exact hle z hz

/-- Positivity of `caloricBowlSolution`: if $\varphi \ge 0$ on $\partial_n B(z_0, r)$, then
$u_\varphi^B \ge 0$ on $\overline{B(z_0, r)}$ (`dirichlet.tex`, line 179). -/
theorem caloricBowlSolution_nonneg {N : ℕ} {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    {φ : SpaceTime N → ℝ} (hφ : ContinuousOn φ (caloricNormalBoundary z₀ r))
    (hnonneg : ∀ z ∈ caloricNormalBoundary z₀ r, 0 ≤ φ z) :
    ∀ z ∈ closure (caloricBowl z₀ r), 0 ≤ caloricBowlSolution z₀ r φ z :=
  le_caloricBowlSolution_of_le hr hφ hnonneg

/-- Monotonicity of `caloricBowlSolution` on $\overline{B(z_0, r)}$ with respect to boundary
data. -/
theorem caloricBowlSolution_mono {N : ℕ} {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    {φ₁ φ₂ : SpaceTime N → ℝ}
    (hφ₁ : ContinuousOn φ₁ (caloricNormalBoundary z₀ r))
    (hφ₂ : ContinuousOn φ₂ (caloricNormalBoundary z₀ r))
    (hle : ∀ z ∈ caloricNormalBoundary z₀ r, φ₁ z ≤ φ₂ z) :
    ∀ z ∈ closure (caloricBowl z₀ r),
      caloricBowlSolution z₀ r φ₁ z ≤ caloricBowlSolution z₀ r φ₂ z := by
  intro z hz
  have hdiff := caloricBowlSolution_nonneg hr (hφ₂.sub hφ₁)
    (fun w hw ↦ sub_nonneg.mpr (hle w hw)) z hz
  have huniq : Set.EqOn (caloricBowlSolution z₀ r φ₂ - caloricBowlSolution z₀ r φ₁)
      (caloricBowlSolution z₀ r (φ₂ - φ₁)) (closure (caloricBowl z₀ r)) :=
    caloricBowlSolution_unique_on_closure hr (hφ₂.sub hφ₁)
      ((isCaloricOn_caloricBowlSolution hr hφ₂).sub (isCaloricOn_caloricBowlSolution hr hφ₁)
        (isOpen_caloricBowl z₀ r))
      ((continuousOn_closure_caloricBowlSolution hr hφ₂).sub
        (continuousOn_closure_caloricBowlSolution hr hφ₁))
      fun w hw ↦ by
        simp [eqOn_normalBoundary_caloricBowlSolution hr hφ₂ hw,
          eqOn_normalBoundary_caloricBowlSolution hr hφ₁ hw]
  have hsub := huniq hz
  simp only [Pi.sub_apply] at hsub
  linarith

/-- Constant boundary data $\varphi \equiv c$ has solution $u_c^B = c$ on $\overline{B(z_0, r)}$. -/
theorem caloricBowlSolution_const {N : ℕ} (z₀ : SpaceTime N) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    ∀ z ∈ closure (caloricBowl z₀ r), caloricBowlSolution z₀ r (fun _ ↦ c) z = c := fun _ hz ↦
  (caloricBowlSolution_unique_on_closure hr continuousOn_const (isCaloricOn_const c _)
    continuousOn_const fun _ _ ↦ rfl).symm hz

/-- Additivity of `caloricBowlSolution` in the boundary datum $\varphi$. -/
theorem caloricBowlSolution_add {N : ℕ} (z₀ : SpaceTime N) {r : ℝ} (hr : 0 < r)
    {φ₁ φ₂ : SpaceTime N → ℝ}
    (hφ₁ : ContinuousOn φ₁ (caloricNormalBoundary z₀ r))
    (hφ₂ : ContinuousOn φ₂ (caloricNormalBoundary z₀ r)) :
    caloricBowlSolution z₀ r (φ₁ + φ₂) =
      caloricBowlSolution z₀ r φ₁ + caloricBowlSolution z₀ r φ₂ := by
  ext z
  by_cases hz : z ∈ closure (caloricBowl z₀ r)
  · refine (caloricBowlSolution_unique_on_closure hr (hφ₁.add hφ₂)
      ((isCaloricOn_caloricBowlSolution hr hφ₁).add (isCaloricOn_caloricBowlSolution hr hφ₂)
        (isOpen_caloricBowl z₀ r))
      ((continuousOn_closure_caloricBowlSolution hr hφ₁).add
        (continuousOn_closure_caloricBowlSolution hr hφ₂))
      fun w hw ↦ ?_).symm hz
    simp [eqOn_normalBoundary_caloricBowlSolution hr hφ₁ hw,
      eqOn_normalBoundary_caloricBowlSolution hr hφ₂ hw]
  · simp [caloricBowlSolution_eq_zero_of_notMem_closure _ _ _ hz]

/-- Scalar homogeneity of `caloricBowlSolution` in the boundary datum $\varphi$. -/
theorem caloricBowlSolution_smul {N : ℕ} (z₀ : SpaceTime N) {r : ℝ} (hr : 0 < r) (c : ℝ)
    {φ : SpaceTime N → ℝ} (hφ : ContinuousOn φ (caloricNormalBoundary z₀ r)) :
    caloricBowlSolution z₀ r (c • φ) = c • caloricBowlSolution z₀ r φ := by
  ext z
  by_cases hz : z ∈ closure (caloricBowl z₀ r)
  · refine (caloricBowlSolution_unique_on_closure hr (continuousOn_const.mul hφ)
      ((isCaloricOn_caloricBowlSolution hr hφ).smul c)
      (continuousOn_const.mul (continuousOn_closure_caloricBowlSolution hr hφ))
      fun w hw ↦ ?_).symm hz
    simp [eqOn_normalBoundary_caloricBowlSolution hr hφ hw]
  · simp [caloricBowlSolution_eq_zero_of_notMem_closure _ _ _ hz]

/-! ### 3. The Extension Operator $f \mapsto h_f^B$ for Lower Semicontinuous Data (Appendix A) -/

/-- The family $\mathscr{F}(B, f) = \{u_\varphi^B : \varphi \in C(\partial_n B, \mathbb{R}),\;
\varphi \le f\}$ of caloric bowl solutions with continuous boundary data dominated by $f$
(`dirichlet.tex`, line 324). -/
def caloricBowlLscFamily {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) (f : SpaceTime N → ℝ) :
    Set (SpaceTime N → ℝ) :=
  {u | ∃ φ : SpaceTime N → ℝ,
    ContinuousOn φ (caloricNormalBoundary z₀ r) ∧
    (∀ z ∈ caloricNormalBoundary z₀ r, φ z ≤ f z) ∧
    u = caloricBowlSolution z₀ r φ}

/-- Set-level unfolding of `caloricBowlLscFamily`. -/
theorem caloricBowlLscFamily_def {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) (f : SpaceTime N → ℝ) :
    caloricBowlLscFamily z₀ r f =
      {u | ∃ φ : SpaceTime N → ℝ,
        ContinuousOn φ (caloricNormalBoundary z₀ r) ∧
        (∀ z ∈ caloricNormalBoundary z₀ r, φ z ≤ f z) ∧
        u = caloricBowlSolution z₀ r φ} := by
  rw [caloricBowlLscFamily]

@[simp, grind =]
theorem mem_caloricBowlLscFamily_iff {N : ℕ} {z₀ : SpaceTime N} {r : ℝ}
    {f u : SpaceTime N → ℝ} :
    u ∈ caloricBowlLscFamily z₀ r f ↔
      ∃ φ : SpaceTime N → ℝ,
        ContinuousOn φ (caloricNormalBoundary z₀ r) ∧
        (∀ z ∈ caloricNormalBoundary z₀ r, φ z ≤ f z) ∧
        u = caloricBowlSolution z₀ r φ := by
  rw [caloricBowlLscFamily, mem_ofPred_eq]

/-- The caloric extension operator $h_f^B = \sup \mathscr{F}(B, f)$ for bounded-above lower
semicontinuous functions $f$ on $\partial_n B(z_0, r)$ (`dirichlet.tex`, line 325). -/
def caloricBowlLscExtension {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) (f : SpaceTime N → ℝ)
    (z : SpaceTime N) : ℝ :=
  ⨆ u : caloricBowlLscFamily z₀ r f, (u : SpaceTime N → ℝ) z

/-- Pointwise unfolding of `caloricBowlLscExtension`. -/
theorem caloricBowlLscExtension_def {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) (f : SpaceTime N → ℝ)
    (z : SpaceTime N) :
    caloricBowlLscExtension z₀ r f z =
      ⨆ u : caloricBowlLscFamily z₀ r f, (u : SpaceTime N → ℝ) z := by
  rw [caloricBowlLscExtension]

@[simp, grind =]
theorem caloricBowlLscExtension_apply {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) (f : SpaceTime N → ℝ)
    (z : SpaceTime N) :
    caloricBowlLscExtension z₀ r f z =
      ⨆ u : caloricBowlLscFamily z₀ r f, (u : SpaceTime N → ℝ) z := by
  rw [caloricBowlLscExtension]

private theorem bddAbove_caloricBowlLscFamily_apply {N : ℕ} {z₀ : SpaceTime N} {r M : ℝ}
    (hr : 0 < r) {f : SpaceTime N → ℝ}
    (hM : ∀ w ∈ caloricNormalBoundary z₀ r, f w ≤ M)
    {z : SpaceTime N} (hz : z ∈ closure (caloricBowl z₀ r)) :
    BddAbove (Set.range fun u : caloricBowlLscFamily z₀ r f ↦ (u : SpaceTime N → ℝ) z) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨⟨u, hu⟩, rfl⟩
  obtain ⟨φ, hφ, hle, rfl⟩ := mem_caloricBowlLscFamily_iff.mp hu
  exact caloricBowlSolution_le_of_le hr hφ (fun w hw ↦ (hle w hw).trans (hM w hw)) z hz

/-- Nonemptiness of $\mathscr{F}(B, f)$ for any lower semicontinuous function $f$ on the compact
normal boundary $\partial_n B(z_0, r)$. -/
theorem nonempty_caloricBowlLscFamily {N : ℕ} {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    {f : SpaceTime N → ℝ} (hf_lsc : LowerSemicontinuousOn f (caloricNormalBoundary z₀ r)) :
    (caloricBowlLscFamily z₀ r f).Nonempty := by
  obtain ⟨z_min, _, hz_min⟩ :=
    hf_lsc.exists_isMinOn (nonempty_caloricNormalBoundary z₀ hr.le)
      (isCompact_caloricNormalBoundary z₀ r)
  exact ⟨caloricBowlSolution z₀ r (fun _ ↦ f z_min), mem_caloricBowlLscFamily_iff.mpr
    ⟨fun _ ↦ f z_min, continuousOn_const, fun z hz ↦ isMinOn_iff.mp hz_min z hz, rfl⟩⟩

/-- The family $\mathscr{F}(B, f)$ is up-directed (`dirichlet.tex`, line 327). -/
theorem directedOn_caloricBowlLscFamily {N : ℕ} (z₀ : SpaceTime N) {r : ℝ} (hr : 0 < r)
    (f : SpaceTime N → ℝ) :
    DirectedOn (· ≤ ·) (caloricBowlLscFamily z₀ r f) := by
  rintro u₁ hu₁ u₂ hu₂
  obtain ⟨φ₁, hφ₁, hle₁, rfl⟩ := mem_caloricBowlLscFamily_iff.mp hu₁
  obtain ⟨φ₂, hφ₂, hle₂, rfl⟩ := mem_caloricBowlLscFamily_iff.mp hu₂
  let φ : SpaceTime N → ℝ := fun z ↦ max (φ₁ z) (φ₂ z)
  have hφ : ContinuousOn φ (caloricNormalBoundary z₀ r) := hφ₁.sup hφ₂
  refine ⟨caloricBowlSolution z₀ r φ,
    mem_caloricBowlLscFamily_iff.mpr ⟨φ, hφ, fun z hz ↦ max_le (hle₁ z hz) (hle₂ z hz), rfl⟩,
    fun z ↦ ?_, fun z ↦ ?_⟩
  · by_cases hz : z ∈ closure (caloricBowl z₀ r)
    · exact caloricBowlSolution_mono hr hφ₁ hφ (fun w _ ↦ le_max_left _ _) z hz
    · simp [caloricBowlSolution_eq_zero_of_notMem_closure _ _ _ hz]
  · by_cases hz : z ∈ closure (caloricBowl z₀ r)
    · exact caloricBowlSolution_mono hr hφ₂ hφ (fun w _ ↦ le_max_right _ _) z hz
    · simp [caloricBowlSolution_eq_zero_of_notMem_closure _ _ _ hz]

/-- Upper constant bound: if $f \le m$ on $\partial_n B(z_0, r)$, then $h_f^B \le m$ on
$\overline{B(z_0, r)}$ (`dirichlet.tex`, line 328). -/
theorem caloricBowlLscExtension_le_of_le {N : ℕ} {z₀ : SpaceTime N} {r m : ℝ} (hr : 0 < r)
    {f : SpaceTime N → ℝ} (hf_lsc : LowerSemicontinuousOn f (caloricNormalBoundary z₀ r))
    (hm : ∀ z ∈ caloricNormalBoundary z₀ r, f z ≤ m) :
    ∀ z ∈ closure (caloricBowl z₀ r), caloricBowlLscExtension z₀ r f z ≤ m := by
  have hne : Nonempty (caloricBowlLscFamily z₀ r f) :=
    (nonempty_caloricBowlLscFamily hr hf_lsc).to_subtype
  intro z hz
  rw [caloricBowlLscExtension_apply]
  refine @ciSup_le ℝ _ _ hne _ _ fun ⟨u, hu⟩ ↦ ?_
  obtain ⟨φ, hφ, hle, rfl⟩ := mem_caloricBowlLscFamily_iff.mp hu
  exact caloricBowlSolution_le_of_le hr hφ (fun w hw ↦ (hle w hw).trans (hm w hw)) z hz

/-- **Appendix A** (`dirichlet.tex`, line 330): if $f$ is bounded above and lower semicontinuous on
$\partial_n B(z_0, r)$, then $h_f^B$ is caloric on $B(z_0, r)$. -/
theorem isCaloricOn_caloricBowlLscExtension {N : ℕ} {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    {f : SpaceTime N → ℝ} (hf_lsc : LowerSemicontinuousOn f (caloricNormalBoundary z₀ r))
    (hf_bdd : BddAbove (f '' caloricNormalBoundary z₀ r)) :
    IsCaloricOn (caloricBowlLscExtension z₀ r f) (caloricBowl z₀ r) := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hM' : ∀ z ∈ caloricNormalBoundary z₀ r, f z ≤ M := fun z hz ↦ hM (mem_image_of_mem f hz)
  have heq : (fun z ↦ ⨆ u : caloricBowlLscFamily z₀ r f, (u : SpaceTime N → ℝ) z) =
      caloricBowlLscExtension z₀ r f := by ext z; rfl
  rw [← heq]
  refine isCaloricOn_iSup_of_directed (isOpen_caloricBowl z₀ r)
    (nonempty_caloricBowlLscFamily hr hf_lsc)
    (by
      rintro u₁ hu₁ u₂ hu₂
      obtain ⟨u, hu, h1, h2⟩ := directedOn_caloricBowlLscFamily z₀ hr f u₁ hu₁ u₂ hu₂
      exact ⟨u, hu, fun z _ ↦ h1 z, fun z _ ↦ h2 z⟩)
    (fun u hu ↦ ?_) (fun K _ hK ↦ ⟨M, fun u hu z hz ↦ ?_⟩)
  · obtain ⟨φ, hφ, _, rfl⟩ := mem_caloricBowlLscFamily_iff.mp hu
    exact isCaloricOn_caloricBowlSolution hr hφ
  · obtain ⟨φ, hφ, hle, rfl⟩ := mem_caloricBowlLscFamily_iff.mp hu
    exact caloricBowlSolution_le_of_le hr hφ (fun w hw ↦ (hle w hw).trans (hM' w hw)) z
      (subset_closure (hK hz))

/-- Consistency on continuous boundary data: if $f \in C(\partial_n B(z_0, r), \mathbb{R})$, then
$h_f^B = u_f^B$ on $\overline{B(z_0, r)}$ (`dirichlet.tex`, line 326). -/
theorem eqOn_closure_caloricBowlLscExtension_of_continuousOn {N : ℕ} {z₀ : SpaceTime N}
    {r : ℝ} (hr : 0 < r) {f : SpaceTime N → ℝ}
    (hf : ContinuousOn f (caloricNormalBoundary z₀ r)) :
    Set.EqOn (caloricBowlLscExtension z₀ r f) (caloricBowlSolution z₀ r f)
      (closure (caloricBowl z₀ r)) := by
  have hne : Nonempty (caloricBowlLscFamily z₀ r f) :=
    (nonempty_caloricBowlLscFamily hr hf.lowerSemicontinuousOn).to_subtype
  intro z hz
  have hbdd_z : BddAbove (Set.range fun u : caloricBowlLscFamily z₀ r f ↦
      (u : SpaceTime N → ℝ) z) := by
    refine ⟨caloricBowlSolution z₀ r f z, ?_⟩
    rintro _ ⟨⟨u, hu⟩, rfl⟩
    obtain ⟨φ, hφ, hle, rfl⟩ := mem_caloricBowlLscFamily_iff.mp hu
    exact caloricBowlSolution_mono hr hφ hf hle z hz
  refine le_antisymm ?_ ?_
  · rw [caloricBowlLscExtension_apply]
    refine @ciSup_le ℝ _ _ hne _ _ fun ⟨u, hu⟩ ↦ ?_
    obtain ⟨φ, hφ, hle, rfl⟩ := mem_caloricBowlLscFamily_iff.mp hu
    exact caloricBowlSolution_mono hr hφ hf hle z hz
  · have hmem : caloricBowlSolution z₀ r f ∈ caloricBowlLscFamily z₀ r f :=
      mem_caloricBowlLscFamily_iff.mpr ⟨f, hf, fun _ _ ↦ le_rfl, rfl⟩
    rw [caloricBowlLscExtension_apply]
    exact le_ciSup hbdd_z ⟨caloricBowlSolution z₀ r f, hmem⟩

/-- Monotonicity of $f \mapsto h_f^B$ on $\overline{B(z_0, r)}$. -/
theorem caloricBowlLscExtension_mono {N : ℕ} {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    {f₁ f₂ : SpaceTime N → ℝ}
    (hf₁_lsc : LowerSemicontinuousOn f₁ (caloricNormalBoundary z₀ r))
    (hf₂_bdd : BddAbove (f₂ '' caloricNormalBoundary z₀ r))
    (hle : ∀ z ∈ caloricNormalBoundary z₀ r, f₁ z ≤ f₂ z) :
    ∀ z ∈ closure (caloricBowl z₀ r),
      caloricBowlLscExtension z₀ r f₁ z ≤ caloricBowlLscExtension z₀ r f₂ z := by
  obtain ⟨M₂, hM₂⟩ := hf₂_bdd
  have hM₂' : ∀ z ∈ caloricNormalBoundary z₀ r, f₂ z ≤ M₂ :=
    fun z hz ↦ hM₂ (mem_image_of_mem f₂ hz)
  have hne₁ : Nonempty (caloricBowlLscFamily z₀ r f₁) :=
    (nonempty_caloricBowlLscFamily hr hf₁_lsc).to_subtype
  intro z hz
  rw [caloricBowlLscExtension_apply, caloricBowlLscExtension_apply]
  refine @ciSup_le ℝ _ _ hne₁ _ _ fun ⟨u, hu⟩ ↦ ?_
  obtain ⟨φ, hφ, hle₁, rfl⟩ := mem_caloricBowlLscFamily_iff.mp hu
  have hu₂ : caloricBowlSolution z₀ r φ ∈ caloricBowlLscFamily z₀ r f₂ :=
    mem_caloricBowlLscFamily_iff.mpr ⟨φ, hφ, fun w hw ↦ (hle₁ w hw).trans (hle w hw), rfl⟩
  exact le_ciSup (bddAbove_caloricBowlLscFamily_apply hr hM₂' hz)
    ⟨caloricBowlSolution z₀ r φ, hu₂⟩

private def lscApproxSet {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) (f : SpaceTime N → ℝ)
    (k : ℕ) (x : SpaceTime N) : Set ℝ :=
  {v : ℝ | ∃ y ∈ caloricNormalBoundary z₀ r, v = f y + ((k : ℝ) + 1) * dist x y}

private def lscApproxSeq {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) (f : SpaceTime N → ℝ)
    (k : ℕ) (x : SpaceTime N) : ℝ :=
  sInf (lscApproxSet z₀ r f k x)

private theorem nonempty_lscApproxSet {N : ℕ} {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    (f : SpaceTime N → ℝ) (k : ℕ) (x : SpaceTime N) :
    (lscApproxSet z₀ r f k x).Nonempty := by
  obtain ⟨y₀, hy₀⟩ := nonempty_caloricNormalBoundary z₀ hr.le
  exact ⟨f y₀ + ((k : ℝ) + 1) * dist x y₀, y₀, hy₀, rfl⟩

private theorem bddBelow_lscApproxSet {N : ℕ} {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    {f : SpaceTime N → ℝ} (hf_lsc : LowerSemicontinuousOn f (caloricNormalBoundary z₀ r))
    (k : ℕ) (x : SpaceTime N) :
    BddBelow (lscApproxSet z₀ r f k x) := by
  obtain ⟨z_min, _, hz_min⟩ :=
    hf_lsc.exists_isMinOn (nonempty_caloricNormalBoundary z₀ hr.le)
      (isCompact_caloricNormalBoundary z₀ r)
  refine ⟨f z_min, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have h1 : f z_min ≤ f y := isMinOn_iff.mp hz_min y hy
  have h2 : 0 ≤ ((k : ℝ) + 1) * dist x y := by positivity
  linarith

private theorem lscApproxSeq_le_self {N : ℕ} {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    {f : SpaceTime N → ℝ} (hf_lsc : LowerSemicontinuousOn f (caloricNormalBoundary z₀ r))
    (k : ℕ) {x : SpaceTime N} (hx : x ∈ caloricNormalBoundary z₀ r) :
    lscApproxSeq z₀ r f k x ≤ f x :=
  csInf_le (bddBelow_lscApproxSet hr hf_lsc k x) ⟨x, hx, by simp⟩

private theorem continuous_lscApproxSeq {N : ℕ} {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    {f : SpaceTime N → ℝ} (hf_lsc : LowerSemicontinuousOn f (caloricNormalBoundary z₀ r))
    (k : ℕ) :
    Continuous (lscApproxSeq z₀ r f k) := by
  rw [Metric.continuous_iff]
  intro x₁ ε hε
  let L : ℝ := (k : ℝ) + 1
  have hL : 0 < L := by positivity
  refine ⟨ε / L, div_pos hε hL, fun x₂ hx₂ ↦ ?_⟩
  have hle : ∀ a b : SpaceTime N,
      lscApproxSeq z₀ r f k a ≤ lscApproxSeq z₀ r f k b + L * dist a b := by
    intro a b
    have h1 : lscApproxSeq z₀ r f k a - L * dist a b ≤ lscApproxSeq z₀ r f k b := by
      refine le_csInf (nonempty_lscApproxSet hr f k b) ?_
      rintro _ ⟨y, hy, rfl⟩
      have hcs : lscApproxSeq z₀ r f k a ≤ f y + L * dist a y :=
        csInf_le (bddBelow_lscApproxSet hr hf_lsc k a) ⟨y, hy, rfl⟩
      have hmul : L * dist a y ≤ L * dist a b + L * dist b y := by
        nlinarith [mul_le_mul_of_nonneg_left (dist_triangle a b y) hL.le]
      linarith
    linarith
  have h12 := hle x₁ x₂
  have h21 := hle x₂ x₁
  have hLdist : L * dist x₂ x₁ < ε := by rw [mul_comm]; exact (lt_div_iff₀ hL).mp hx₂
  have hLdist' : L * dist x₁ x₂ < ε := by rwa [dist_comm]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private theorem monotone_lscApproxSeq {N : ℕ} {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    {f : SpaceTime N → ℝ} (hf_lsc : LowerSemicontinuousOn f (caloricNormalBoundary z₀ r)) :
    Monotone (lscApproxSeq z₀ r f) := by
  intro k m hkm x
  refine le_csInf (nonempty_lscApproxSet hr f m x) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hcs : lscApproxSeq z₀ r f k x ≤ f y + ((k : ℝ) + 1) * dist x y :=
    csInf_le (bddBelow_lscApproxSet hr hf_lsc k x) ⟨y, hy, rfl⟩
  have hkm' : (k : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkm 1
  have hmul : ((k : ℝ) + 1) * dist x y ≤ ((m : ℝ) + 1) * dist x y :=
    mul_le_mul_of_nonneg_right hkm' dist_nonneg
  linarith

private theorem tendsto_lscApproxSeq {N : ℕ} {z₀ : SpaceTime N} {r : ℝ} (hr : 0 < r)
    {f : SpaceTime N → ℝ} (hf_lsc : LowerSemicontinuousOn f (caloricNormalBoundary z₀ r))
    {x : SpaceTime N} (hx : x ∈ caloricNormalBoundary z₀ r) :
    Tendsto (fun k ↦ lscApproxSeq z₀ r f k x) atTop (𝓝 (f x)) := by
  obtain ⟨z_min, _, hz_min⟩ :=
    hf_lsc.exists_isMinOn (nonempty_caloricNormalBoundary z₀ hr.le)
      (isCompact_caloricNormalBoundary z₀ r)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
    (hf_lsc x hx (f x - ε / 2) (by linarith))
  obtain ⟨K, hK⟩ := exists_nat_gt ((f x - f z_min) / δ)
  filter_upwards [eventually_ge_atTop K] with k hk
  have hupper : lscApproxSeq z₀ r f k x ≤ f x := lscApproxSeq_le_self hr hf_lsc k hx
  have hlower : f x - ε / 2 ≤ lscApproxSeq z₀ r f k x := by
    refine le_csInf (nonempty_lscApproxSet hr f k x) ?_
    rintro _ ⟨y, hy, rfl⟩
    by_cases hyd : dist y x < δ
    · have hfy := hδ_lt ⟨Metric.mem_ball.mpr hyd, hy⟩
      have hpos : 0 ≤ ((k : ℝ) + 1) * dist x y := by positivity
      linarith
    · push Not at hyd
      have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      have hK_gt : f x - f z_min < ((K : ℝ) + 1) * δ := by
        have h1 : (f x - f z_min) / δ < (K : ℝ) + 1 := hK.trans (by linarith)
        exact (div_lt_iff₀ hδ).mp h1
      have hkm' : (K : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
      have hmul : ((K : ℝ) + 1) * δ ≤ ((k : ℝ) + 1) * dist x y :=
        mul_le_mul hkm' (by rwa [dist_comm]) hδ.le (by positivity)
      have hmin : f z_min ≤ f y := isMinOn_iff.mp hz_min y hy
      linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private theorem iSup_caloricBowlSolution_lscApproxSeq_eq {N : ℕ} {z₀ : SpaceTime N} {r : ℝ}
    (hr : 0 < r) {f : SpaceTime N → ℝ}
    (hf_lsc : LowerSemicontinuousOn f (caloricNormalBoundary z₀ r))
    (hf_bdd : BddAbove (f '' caloricNormalBoundary z₀ r))
    {z : SpaceTime N} (hz : z ∈ closure (caloricBowl z₀ r)) :
    (⨆ k : ℕ, caloricBowlSolution z₀ r (lscApproxSeq z₀ r f k) z) =
      caloricBowlLscExtension z₀ r f z := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hM' : ∀ w ∈ caloricNormalBoundary z₀ r, f w ≤ M := fun w hw ↦ hM (mem_image_of_mem f hw)
  have hne : Nonempty (caloricBowlLscFamily z₀ r f) :=
    (nonempty_caloricBowlLscFamily hr hf_lsc).to_subtype
  have hbdd_k : BddAbove (Set.range fun k : ℕ ↦
      caloricBowlSolution z₀ r (lscApproxSeq z₀ r f k) z) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact caloricBowlSolution_le_of_le hr (continuous_lscApproxSeq hr hf_lsc k).continuousOn
      (fun w hw ↦ (lscApproxSeq_le_self hr hf_lsc k hw).trans (hM' w hw)) z hz
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun k ↦ ?_
    rw [caloricBowlLscExtension_apply]
    exact le_ciSup (bddAbove_caloricBowlLscFamily_apply hr hM' hz)
      ⟨caloricBowlSolution z₀ r (lscApproxSeq z₀ r f k), mem_caloricBowlLscFamily_iff.mpr
        ⟨lscApproxSeq z₀ r f k, (continuous_lscApproxSeq hr hf_lsc k).continuousOn,
          fun w hw ↦ lscApproxSeq_le_self hr hf_lsc k hw, rfl⟩⟩
  · rw [caloricBowlLscExtension_apply]
    refine @ciSup_le ℝ _ _ hne _ _ fun ⟨u, hu⟩ ↦ ?_
    obtain ⟨φ, hφ, hle_f, rfl⟩ := mem_caloricBowlLscFamily_iff.mp hu
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let ψ : ℕ → SpaceTime N → ℝ := fun k w ↦ min (lscApproxSeq z₀ r f k w) (φ w)
    have hunif_ψ : TendstoUniformlyOn ψ φ atTop (caloricNormalBoundary z₀ r) := by
      refine Monotone.tendstoUniformlyOn_of_forall_tendsto (isCompact_caloricNormalBoundary z₀ r)
        (fun k ↦ ((continuous_lscApproxSeq hr hf_lsc k).continuousOn).inf hφ)
        (fun w _ k m hkm ↦ min_le_min_right _ (monotone_lscApproxSeq hr hf_lsc hkm w))
        hφ (fun w hw ↦ ?_)
      have hmin := (tendsto_lscApproxSeq hr hf_lsc hw).min (tendsto_const_nhds (x := φ w))
      rwa [min_eq_right (hle_f w hw)] at hmin
    obtain ⟨K, hK⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif_ψ ε hε).exists
    have hbdry_K : ∀ w ∈ caloricNormalBoundary z₀ r,
        φ w - ε ≤ lscApproxSeq z₀ r f K w := by
      intro w hw
      have hdist : |φ w - ψ K w| < ε := by simpa [Real.dist_eq] using hK w hw
      have hle_min : ψ K w ≤ lscApproxSeq z₀ r f K w := min_le_left _ _
      linarith [(abs_lt.mp hdist).2]
    have hsol_le := caloricBowlSolution_mono hr (hφ.sub continuousOn_const)
      (continuous_lscApproxSeq hr hf_lsc K).continuousOn hbdry_K z hz
    have hsub_eq : caloricBowlSolution z₀ r (φ - fun _ ↦ ε) z =
        caloricBowlSolution z₀ r φ z - ε := by
      have hfn : (φ - fun _ ↦ ε) = φ + fun _ ↦ -ε := by ext w; simp [sub_eq_add_neg]
      rw [hfn, caloricBowlSolution_add z₀ hr hφ continuousOn_const, Pi.add_apply,
        caloricBowlSolution_const z₀ hr (-ε) z hz]
      ring
    calc (⟨caloricBowlSolution z₀ r φ, hu⟩ : caloricBowlLscFamily z₀ r f).1 z
        = caloricBowlSolution z₀ r (φ - fun _ ↦ ε) z + ε := by dsimp only; linarith [hsub_eq]
      _ ≤ caloricBowlSolution z₀ r (lscApproxSeq z₀ r f K) z + ε := add_le_add_left hsol_le ε
      _ ≤ (⨆ k : ℕ, caloricBowlSolution z₀ r (lscApproxSeq z₀ r f k) z) + ε :=
          add_le_add_left (le_ciSup hbdd_k K) ε

/-- On the normal boundary $\partial_n B(z_0, r)$, the extension $h_f^B$ agrees with $f$. -/
theorem eqOn_normalBoundary_caloricBowlLscExtension {N : ℕ} {z₀ : SpaceTime N} {r : ℝ}
    (hr : 0 < r) {f : SpaceTime N → ℝ}
    (hf_lsc : LowerSemicontinuousOn f (caloricNormalBoundary z₀ r))
    (hf_bdd : BddAbove (f '' caloricNormalBoundary z₀ r)) :
    Set.EqOn (caloricBowlLscExtension z₀ r f) f (caloricNormalBoundary z₀ r) := by
  intro x hx
  rw [← iSup_caloricBowlSolution_lscApproxSeq_eq hr hf_lsc hf_bdd
    (caloricNormalBoundary_subset_closure z₀ hr hx)]
  have hseq_eq : ∀ k : ℕ,
      caloricBowlSolution z₀ r (lscApproxSeq z₀ r f k) x = lscApproxSeq z₀ r f k x := fun k ↦
    eqOn_normalBoundary_caloricBowlSolution hr (continuous_lscApproxSeq hr hf_lsc k).continuousOn hx
  simp_rw [hseq_eq]
  exact tendsto_nhds_unique
    (tendsto_atTop_ciSup (fun k m hkm ↦ monotone_lscApproxSeq hr hf_lsc hkm x)
      ⟨f x, by rintro _ ⟨k, rfl⟩; exact lscApproxSeq_le_self hr hf_lsc k hx⟩)
    (tendsto_lscApproxSeq hr hf_lsc hx)

/-- On $\hat{B}(z_0, r) = \overline{B(z_0, r)} \setminus \partial_n B(z_0, r)$, the extension
$h_f^B$ is continuous (since $h_f^B$ extends to a caloric function on $B(z_0, 2r) \supseteq
\hat{B}(z_0, r)$). -/
theorem continuousOn_caloricBowlHat_caloricBowlLscExtension {N : ℕ} {z₀ : SpaceTime N} {r : ℝ}
    (hr : 0 < r) {f : SpaceTime N → ℝ}
    (hf_lsc : LowerSemicontinuousOn f (caloricNormalBoundary z₀ r))
    (hf_bdd : BddAbove (f '' caloricNormalBoundary z₀ r)) :
    ContinuousOn (caloricBowlLscExtension z₀ r f) (caloricBowlHat z₀ r) := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hM' : ∀ w ∈ caloricNormalBoundary z₀ r, f w ≤ M := fun w hw ↦ hM (mem_image_of_mem f hw)
  have hr2 : 0 < 2 * r := by positivity
  let ψ : ℕ → SpaceTime N → ℝ := fun k w ↦ min (lscApproxSeq z₀ r f k w) M
  have hψ_cont : ∀ k : ℕ, Continuous (ψ k) := fun k ↦
    (continuous_lscApproxSeq hr hf_lsc k).min continuous_const
  let w_seq : ℕ → SpaceTime N → ℝ := fun k ↦ caloricBowlSolution z₀ (2 * r) (ψ k)
  let 𝓕 : Set (SpaceTime N → ℝ) := Set.range w_seq
  have hw_cal : ∀ k : ℕ, IsCaloricOn (w_seq k) (caloricBowl z₀ (2 * r)) := fun k ↦
    isCaloricOn_caloricBowlSolution hr2 (hψ_cont k).continuousOn
  have hw_mono : Monotone w_seq := by
    intro k m hkm z
    by_cases hz : z ∈ closure (caloricBowl z₀ (2 * r))
    · exact caloricBowlSolution_mono hr2 (hψ_cont k).continuousOn (hψ_cont m).continuousOn
        (fun x _ ↦ min_le_min_right M (monotone_lscApproxSeq hr hf_lsc hkm x)) z hz
    · simp [w_seq, caloricBowlSolution_eq_zero_of_notMem_closure _ _ _ hz]
  have hW_cal : IsCaloricOn (fun z ↦ ⨆ g : 𝓕, (g : SpaceTime N → ℝ) z)
      (caloricBowl z₀ (2 * r)) := by
    refine isCaloricOn_iSup_of_directed (isOpen_caloricBowl z₀ (2 * r)) ⟨w_seq 0, 0, rfl⟩
      (by rintro _ ⟨k, rfl⟩ _ ⟨m, rfl⟩
          exact ⟨w_seq (max k m), ⟨max k m, rfl⟩,
            fun z _ ↦ hw_mono (le_max_left k m) z, fun z _ ↦ hw_mono (le_max_right k m) z⟩)
      (by rintro _ ⟨k, rfl⟩; exact hw_cal k)
      (fun K _ hK ↦ ⟨M, by
        rintro _ ⟨k, rfl⟩ z hz
        exact caloricBowlSolution_le_of_le hr2 (hψ_cont k).continuousOn
          (fun x _ ↦ min_le_right _ _) z (subset_closure (hK hz))⟩)
  have hw_eq_u : ∀ k : ℕ, ∀ z ∈ closure (caloricBowl z₀ r),
      w_seq k z = caloricBowlSolution z₀ r (lscApproxSeq z₀ r f k) z := by
    intro k z hz
    refine caloricBowlSolution_unique_on_closure hr
      (continuous_lscApproxSeq hr hf_lsc k).continuousOn
      ((hw_cal k).mono (caloricBowl_mono z₀ hr.le (by linarith)))
      ((continuousOn_closure_caloricBowlSolution hr2 (hψ_cont k).continuousOn).mono
        (closure_mono (caloricBowl_mono z₀ hr.le (by linarith))))
      (fun x hx ↦ ?_) hz
    dsimp only [w_seq]
    rw [eqOn_normalBoundary_caloricBowlSolution hr2 (hψ_cont k).continuousOn
      (caloricNormalBoundary_mono z₀ hr.le (by linarith) hx)]
    exact min_eq_left ((lscApproxSeq_le_self hr hf_lsc k hx).trans (hM' x hx))
  have hW_eq_ext : Set.EqOn (fun z ↦ ⨆ g : 𝓕, (g : SpaceTime N → ℝ) z)
      (caloricBowlLscExtension z₀ r f) (closure (caloricBowl z₀ r)) := by
    intro z hz
    rw [← iSup_caloricBowlSolution_lscApproxSeq_eq hr hf_lsc ⟨M, hM⟩ hz]
    simp_rw [← hw_eq_u _ z hz]
    have hbdd_w : ∀ k : ℕ, w_seq k z ≤ M := fun k ↦ by
      rw [hw_eq_u k z hz]
      exact caloricBowlSolution_le_of_le hr (continuous_lscApproxSeq hr hf_lsc k).continuousOn
        (fun x hx ↦ (lscApproxSeq_le_self hr hf_lsc k hx).trans (hM' x hx)) z hz
    have hbdd_w' : BddAbove (Set.range fun k : ℕ ↦ w_seq k z) :=
      ⟨M, by rintro _ ⟨k, rfl⟩; exact hbdd_w k⟩
    have hbdd_F : BddAbove (Set.range fun g : 𝓕 ↦ (g : SpaceTime N → ℝ) z) :=
      ⟨M, by rintro _ ⟨⟨_, k, rfl⟩, rfl⟩; exact hbdd_w k⟩
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun ⟨_, k, rfl⟩ ↦ le_ciSup hbdd_w' k
    · refine ciSup_le fun k ↦ le_ciSup hbdd_F ⟨w_seq k, k, rfl⟩
  have hhat_sub_cl : caloricBowlHat z₀ r ⊆ closure (caloricBowl z₀ r) := by
    rw [caloricBowlHat_def]; exact Set.sdiff_subset
  exact (hW_cal.continuousOn.mono (caloricBowlHat_subset_caloricBowl_two z₀ hr)).congr
    fun z hz ↦ (hW_eq_ext (hhat_sub_cl hz)).symm

/-- On the closure $\overline{B(z_0, r)}$, the extension $h_f^B$ is lower semicontinuous as a
pointwise supremum of continuous functions (`dirichlet.tex`, lines 324–325). -/
theorem lowerSemicontinuousOn_closure_caloricBowlLscExtension {N : ℕ} {z₀ : SpaceTime N}
    {r : ℝ} (hr : 0 < r) {f : SpaceTime N → ℝ}
    (hf_bdd : BddAbove (f '' caloricNormalBoundary z₀ r)) :
    LowerSemicontinuousOn (caloricBowlLscExtension z₀ r f) (closure (caloricBowl z₀ r)) := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hM' : ∀ w ∈ caloricNormalBoundary z₀ r, f w ≤ M := fun w hw ↦ hM (mem_image_of_mem f hw)
  have heq : caloricBowlLscExtension z₀ r f =
      fun z ↦ ⨆ u : caloricBowlLscFamily z₀ r f, (u : SpaceTime N → ℝ) z := by ext z; rfl
  rw [heq]
  refine lowerSemicontinuousOn_ciSup (fun z hz ↦ bddAbove_caloricBowlLscFamily_apply hr hM' hz)
    fun ⟨u, hu⟩ ↦ ?_
  obtain ⟨φ, hφ, _, rfl⟩ := mem_caloricBowlLscFamily_iff.mp hu
  exact (continuousOn_closure_caloricBowlSolution hr hφ).lowerSemicontinuousOn

end Papers.arxiv_2106_10475

end
