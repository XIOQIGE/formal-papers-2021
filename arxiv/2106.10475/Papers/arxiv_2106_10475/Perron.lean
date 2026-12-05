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

public import Papers.arxiv_2106_10475.MeanValue
public import Papers.arxiv_2106_10475.Regularization
import Papers.arxiv_2106_10475.SmoothSupercaloric
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# The Caloric Perron Solution and Perron–Wiener Resolutivity Theorem

This module formalizes the final subsection of Appendix B of `arXiv:2106.10475v1`
(`dirichlet.tex`, lines 420–448): the upper Perron class $\overline{\mathcal{U}}_\varphi^\Omega$,
the upper and lower caloric Perron solutions $\overline{H}_\varphi^\Omega$ and
$\underline{H}_\varphi^\Omega$, the comparison and constant bounds
$m \le \underline{H}_\varphi^\Omega \le \overline{H}_\varphi^\Omega \le M$, and the caloric
Perron–Wiener theorem (`Theorem A2.3`) asserting that $\overline{H}_\varphi^\Omega \in
\mathscr{C}(\Omega)$ and $\overline{H}_\varphi^\Omega = \underline{H}_\varphi^\Omega$ on
$\Omega$ for every continuous boundary datum $\varphi \in C(\partial\Omega, \mathbb{R})$ on a
bounded open set $\Omega \subseteq \mathbb{R}^{N+1}$ ($N \ge 1$).

## Main declarations

* `Papers.arxiv_2106_10475.upperPerronClass`: the upper Perron class
  $\overline{\mathcal{U}}_\varphi^\Omega$ of bounded-above supercaloric functions on $\Omega$
  satisfying $\liminf_{\Omega \ni z \to \zeta} u(z) \ge \varphi(\zeta)$ for all
  $\zeta \in \partial\Omega$.
* `Papers.arxiv_2106_10475.upperPerronSolution`,
  `Papers.arxiv_2106_10475.lowerPerronSolution`: the upper and lower caloric Perron solutions
  $\overline{H}_\varphi^\Omega = \inf \overline{\mathcal{U}}_\varphi^\Omega$ and
  $\underline{H}_\varphi^\Omega = -\overline{H}_{-\varphi}^\Omega$.
* `Papers.arxiv_2106_10475.upperPerronSolution_bounds_of_bounds`,
  `Papers.arxiv_2106_10475.upperPerronSolution_bounds`: constant bounds
  $m \le \underline{H}_\varphi^\Omega \le \overline{H}_\varphi^\Omega \le M$ on $\Omega$
  (`dirichlet.tex`, lines 432–435).
* `Papers.arxiv_2106_10475.isCaloricOn_upperPerronSolution`,
  `Papers.arxiv_2106_10475.isCaloricOn_lowerPerronSolution`: Theorem `A2.3 (i)`:
  $\overline{H}_\varphi^\Omega, \underline{H}_\varphi^\Omega \in \mathscr{C}(\Omega)$.
* `Papers.arxiv_2106_10475.upperPerronSolution_eqOn_lowerPerronSolution`,
  `Papers.arxiv_2106_10475.perronSolution_spec`: Theorem `A2.3 (ii)` and combined summary of the
  caloric Perron–Wiener Theorem.

## Source correspondence

* Appendix B (`dirichlet.tex`, lines 422–435): definitions of
  $\overline{\mathcal{U}}_\varphi^\Omega$, $\overline{H}_\varphi^\Omega$,
  $\underline{H}_\varphi^\Omega$, and bounds
  $m \le \underline{H}_\varphi^\Omega \le \overline{H}_\varphi^\Omega \le M$.
* Appendix B (`dirichlet.tex`, lines 437–446, Theorem `\ref{A2.3}`): caloric Perron–Wiener
  theorem $\overline{H}_\varphi^\Omega \in \mathscr{C}(\Omega)$ and
  $\overline{H}_\varphi^\Omega = \underline{H}_\varphi^\Omega$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_10475

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

/-! ### 1. Perron Classes and Upper/Lower Caloric Perron Solutions -/

/-- The upper Perron class $\overline{\mathcal{U}}_\varphi^\Omega$ (`arXiv:2106.10475v1`,
Appendix B, line 424): supercaloric functions $u \in \overline{\mathscr{C}}(\Omega)$ that are
bounded above on $\Omega$ and satisfy $\liminf_{\Omega \ni z \to \zeta} u(z) \ge \varphi(\zeta)$
at every frontier point $\zeta \in \partial\Omega$. -/
def upperPerronClass {N : ℕ} (Ω : Set (SpaceTime N)) (φ : SpaceTime N → ℝ) :
    Set (SpaceTime N → ℝ) :=
  {u | IsSupercaloricOn u Ω ∧ (∃ C : ℝ, ∀ z ∈ Ω, u z ≤ C) ∧
    ∀ ζ ∈ frontier Ω, ∀ ε > 0, ∃ U ∈ 𝓝 ζ, ∀ z ∈ U ∩ Ω, φ ζ - ε ≤ u z}

/-- Set-level unfolding of `upperPerronClass`. -/
theorem upperPerronClass_def {N : ℕ} (Ω : Set (SpaceTime N)) (φ : SpaceTime N → ℝ) :
    upperPerronClass Ω φ =
      {u | IsSupercaloricOn u Ω ∧ (∃ C : ℝ, ∀ z ∈ Ω, u z ≤ C) ∧
        ∀ ζ ∈ frontier Ω, ∀ ε > 0, ∃ U ∈ 𝓝 ζ, ∀ z ∈ U ∩ Ω, φ ζ - ε ≤ u z} := by
  rw [upperPerronClass]

@[simp, grind =]
theorem mem_upperPerronClass_iff {N : ℕ} {Ω : Set (SpaceTime N)} {φ u : SpaceTime N → ℝ} :
    u ∈ upperPerronClass Ω φ ↔
      IsSupercaloricOn u Ω ∧ (∃ C : ℝ, ∀ z ∈ Ω, u z ≤ C) ∧
        ∀ ζ ∈ frontier Ω, ∀ ε > 0, ∃ U ∈ 𝓝 ζ, ∀ z ∈ U ∩ Ω, φ ζ - ε ≤ u z := by
  rw [upperPerronClass, mem_ofPred_eq]

/-- The upper caloric Perron solution $\overline{H}_\varphi^\Omega := \inf
\overline{\mathcal{U}}_\varphi^\Omega$ (`arXiv:2106.10475v1`, Appendix B, line 426). -/
def upperPerronSolution {N : ℕ} (Ω : Set (SpaceTime N)) (φ : SpaceTime N → ℝ)
    (z : SpaceTime N) : ℝ :=
  ⨅ u : upperPerronClass Ω φ, (u : SpaceTime N → ℝ) z

/-- Pointwise unfolding of `upperPerronSolution`. -/
theorem upperPerronSolution_def {N : ℕ} (Ω : Set (SpaceTime N)) (φ : SpaceTime N → ℝ)
    (z : SpaceTime N) :
    upperPerronSolution Ω φ z = ⨅ u : upperPerronClass Ω φ, (u : SpaceTime N → ℝ) z := by
  rw [upperPerronSolution]

/-- Pointwise evaluation of `upperPerronSolution`. -/
theorem upperPerronSolution_apply {N : ℕ} (Ω : Set (SpaceTime N)) (φ : SpaceTime N → ℝ)
    (z : SpaceTime N) :
    upperPerronSolution Ω φ z = ⨅ u : upperPerronClass Ω φ, (u : SpaceTime N → ℝ) z := by
  rw [upperPerronSolution]

/-- The lower caloric Perron solution $\underline{H}_\varphi^\Omega :=
-\overline{H}_{-\varphi}^\Omega$ (`arXiv:2106.10475v1`, Appendix B, line 430). -/
def lowerPerronSolution {N : ℕ} (Ω : Set (SpaceTime N)) (φ : SpaceTime N → ℝ)
    (z : SpaceTime N) : ℝ :=
  -upperPerronSolution Ω (-φ) z

/-- Pointwise unfolding of `lowerPerronSolution`. -/
theorem lowerPerronSolution_def {N : ℕ} (Ω : Set (SpaceTime N)) (φ : SpaceTime N → ℝ)
    (z : SpaceTime N) :
    lowerPerronSolution Ω φ z = -upperPerronSolution Ω (-φ) z := by
  rw [lowerPerronSolution]

/-- Pointwise evaluation of `lowerPerronSolution`. -/
theorem lowerPerronSolution_apply {N : ℕ} (Ω : Set (SpaceTime N)) (φ : SpaceTime N → ℝ)
    (z : SpaceTime N) :
    lowerPerronSolution Ω φ z = -upperPerronSolution Ω (-φ) z := by
  rw [lowerPerronSolution]

/-! ### 2. Structural Properties of `upperPerronClass` and Constant Bounds -/

private lemma nonempty_frontier_of_isOpen_isBounded {N : ℕ} {Ω : Set (SpaceTime N)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) :
    (frontier Ω).Nonempty := by
  obtain ⟨z₀, hz₀⟩ := hΩ_ne
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
  let S : ℝ := |z₀.2| + max C 0 + 1
  have hS_pos : 0 < S := by positivity
  let γ : ℝ → SpaceTime N := fun s ↦ (z₀.1, z₀.2 + s)
  have hγ_cont : Continuous γ := continuous_const.prodMk (continuous_const.add continuous_id)
  have hγS_notMem : γ S ∉ Ω := by
    intro hmem
    have hnorm : ‖γ S‖ ≤ C := hC (γ S) hmem
    have h2 : |z₀.2 + S| ≤ ‖γ S‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs]
      exact le_max_right _ _
    have h3 : S - |z₀.2| ≤ |z₀.2 + S| := by
      have hsub : |(z₀.2 + S) - z₀.2| ≤ |z₀.2 + S| + |z₀.2| := abs_sub (z₀.2 + S) z₀.2
      rw [add_sub_cancel_left] at hsub
      linarith [le_abs_self S]
    linarith [le_max_left C (0 : ℝ)]
  let A : Set ℝ := {s ∈ Icc 0 S | γ s ∈ Ω}
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hS_pos.le⟩, by simpa [γ] using hz₀⟩
  have hAbdd : BddAbove A := ⟨S, fun _ hs ↦ hs.1.2⟩
  let s₀ : ℝ := sSup A
  have hs₀_nonneg : 0 ≤ s₀ := le_csSup hAbdd h0A
  have hs₀_le : s₀ ≤ S := csSup_le ⟨0, h0A⟩ fun _ hs ↦ hs.1.2
  have hs₀_notMem : γ s₀ ∉ Ω := by
    intro hmem
    have hs₀_lt : s₀ < S := lt_of_le_of_ne hs₀_le fun heq ↦ hγS_notMem (heq ▸ hmem)
    obtain ⟨δ, hδ, hsub_ball⟩ := Metric.mem_nhds_iff.mp
      (hγ_cont.continuousAt.preimage_mem_nhds (hΩ.mem_nhds hmem))
    let s₁ : ℝ := min (s₀ + δ / 2) S
    have hs₁_gt : s₀ < s₁ := lt_min (by linarith) hs₀_lt
    have hs₁_in : s₁ ∈ Metric.ball s₀ δ := by
      rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs₁_gt)]
      have : s₁ ≤ s₀ + δ / 2 := min_le_left _ _
      linarith
    have hs₁_A : s₁ ∈ A :=
      ⟨⟨hs₀_nonneg.trans hs₁_gt.le, min_le_right _ _⟩, hsub_ball hs₁_in⟩
    exact not_le_of_gt hs₁_gt (le_csSup hAbdd hs₁_A)
  have hs₀_cl : γ s₀ ∈ closure Ω := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hγ_cont.continuousAt ε hε
    rcases eq_or_lt_of_le hs₀_nonneg with h0 | hs₀_pos
    · refine ⟨γ 0, h0A.2, ?_⟩
      rw [← h0, dist_self]
      exact hε
    · obtain ⟨s, hsA, hlt⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩
        (show s₀ - min δ s₀ < s₀ by linarith [lt_min hδ hs₀_pos])
      have hs_le : s ≤ s₀ := le_csSup hAbdd hsA
      have hdist : dist s s₀ < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs_le), neg_sub]
        linarith [min_le_left δ s₀]
      exact ⟨γ s, hsA.2, by simpa [dist_comm] using hball hdist⟩
  refine ⟨γ s₀, ?_⟩
  rw [frontier, hΩ.interior_eq]
  exact ⟨hs₀_cl, hs₀_notMem⟩

private lemma const_mem_upperPerronClass {N : ℕ} (hN : 1 ≤ N) (Ω : Set (SpaceTime N))
    {φ : SpaceTime N → ℝ} (M : ℝ) (hM : ∀ ζ ∈ frontier Ω, φ ζ ≤ M) :
    (fun _ : SpaceTime N ↦ M) ∈ upperPerronClass Ω φ := by
  rw [mem_upperPerronClass_iff]
  refine ⟨isSupercaloricOn_const hN M Ω, ⟨M, fun _ _ ↦ le_rfl⟩, fun ζ hζ ε hε ↦ ?_⟩
  exact ⟨univ, Filter.univ_mem, fun _ _ ↦ by linarith [hM ζ hζ]⟩

private lemma bddBelow_upperPerronClass_apply {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {φ : SpaceTime N → ℝ} {m : ℝ} (hm : ∀ ζ ∈ frontier Ω, m ≤ φ ζ)
    {z : SpaceTime N} (hz : z ∈ Ω) :
    BddBelow (Set.range fun u : upperPerronClass Ω φ ↦ (u : SpaceTime N → ℝ) z) := by
  refine ⟨m, ?_⟩
  rintro _ ⟨⟨u, hu⟩, rfl⟩
  obtain ⟨hu_super, _, hu_bdry⟩ := mem_upperPerronClass_iff.mp hu
  refine le_of_isSupercaloricOn_of_liminf_frontier_ge hN hΩ hb hu_super m ?_ z hz
  intro ζ hζ ε hε
  obtain ⟨U, hU, hU_bound⟩ := hu_bdry ζ hζ ε hε
  exact ⟨U, hU, fun w hw ↦ by linarith [hm ζ hζ, hU_bound w hw]⟩

private lemma upperPerronClass_inf {N : ℕ} (hN : 1 ≤ N) {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω)
    {φ u v : SpaceTime N → ℝ}
    (hu : u ∈ upperPerronClass Ω φ) (hv : v ∈ upperPerronClass Ω φ) :
    u ⊓ v ∈ upperPerronClass Ω φ := by
  obtain ⟨hu_super, ⟨Cu, hCu⟩, hu_bdry⟩ := mem_upperPerronClass_iff.mp hu
  obtain ⟨hv_super, _, hv_bdry⟩ := mem_upperPerronClass_iff.mp hv
  rw [mem_upperPerronClass_iff]
  refine ⟨hu_super.inf hN hΩ hv_super, ⟨Cu, fun z hz ↦ (inf_le_left).trans (hCu z hz)⟩, ?_⟩
  intro ζ hζ ε hε
  obtain ⟨U₁, hU₁, h1⟩ := hu_bdry ζ hζ ε hε
  obtain ⟨U₂, hU₂, h2⟩ := hv_bdry ζ hζ ε hε
  exact ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, fun z hz ↦
    le_inf (h1 z ⟨hz.1.1, hz.2⟩) (h2 z ⟨hz.1.2, hz.2⟩)⟩

private lemma upperPerronClass_add {N : ℕ} {Ω : Set (SpaceTime N)}
    {φ₁ φ₂ u₁ u₂ : SpaceTime N → ℝ}
    (hu₁ : u₁ ∈ upperPerronClass Ω φ₁) (hu₂ : u₂ ∈ upperPerronClass Ω φ₂) :
    u₁ + u₂ ∈ upperPerronClass Ω (φ₁ + φ₂) := by
  obtain ⟨hu₁_super, ⟨C₁, hC₁⟩, hu₁_bdry⟩ := mem_upperPerronClass_iff.mp hu₁
  obtain ⟨hu₂_super, ⟨C₂, hC₂⟩, hu₂_bdry⟩ := mem_upperPerronClass_iff.mp hu₂
  rw [mem_upperPerronClass_iff]
  refine ⟨hu₁_super.add hu₂_super, ⟨C₁ + C₂, fun z hz ↦ add_le_add (hC₁ z hz) (hC₂ z hz)⟩, ?_⟩
  intro ζ hζ ε hε
  obtain ⟨U₁, hU₁, h1⟩ := hu₁_bdry ζ hζ (ε / 2) (half_pos hε)
  obtain ⟨U₂, hU₂, h2⟩ := hu₂_bdry ζ hζ (ε / 2) (half_pos hε)
  refine ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, fun z hz ↦ ?_⟩
  have h1z := h1 z ⟨hz.1.1, hz.2⟩
  have h2z := h2 z ⟨hz.1.2, hz.2⟩
  simp only [Pi.add_apply] at *
  linarith

private lemma caloricPerronReg_mem_upperPerronClass {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω) {φ u : SpaceTime N → ℝ}
    (hu : u ∈ upperPerronClass Ω φ)
    {z_b : SpaceTime N} {r : ℝ} (hr : 0 < r)
    (h2B : closure (caloricBowl z_b (2 * r)) ⊆ Ω) :
    caloricPerronReg z_b r u ∈ upperPerronClass Ω φ := by
  have h2B' : caloricBowl z_b (2 * r) ∪ caloricNormalBoundary z_b (2 * r) ⊆ Ω :=
    (union_subset subset_closure (caloricNormalBoundary_subset_closure z_b (by positivity))).trans
      h2B
  obtain ⟨hu_super, ⟨C, hC⟩, hu_bdry⟩ := mem_upperPerronClass_iff.mp hu
  have hreg_super := isSupercaloricOn_caloricPerronReg hN hΩ hu_super ⟨C, hC⟩ hr h2B'
  have hreg_le := caloricPerronReg_le hN hu_super hr h2B'
  rw [mem_upperPerronClass_iff]
  refine ⟨hreg_super, ⟨C, fun z hz ↦ (hreg_le z hz).trans (hC z hz)⟩, ?_⟩
  have hcl_sub : closure (caloricBowl z_b r) ⊆ Ω :=
    (closure_mono (caloricBowl_mono z_b hr.le (by linarith))).trans h2B
  intro ζ hζ ε hε
  obtain ⟨U, hU, hU_bound⟩ := hu_bdry ζ hζ ε hε
  have hζ_notMem_Ω : ζ ∉ Ω := by
    rw [frontier, hΩ.interior_eq] at hζ
    exact hζ.2
  have hζ_notMem_cl : ζ ∉ closure (caloricBowl z_b r) := fun h ↦ hζ_notMem_Ω (hcl_sub h)
  have hW : (closure (caloricBowl z_b r))ᶜ ∈ 𝓝 ζ :=
    isClosed_closure.isOpen_compl.mem_nhds hζ_notMem_cl
  refine ⟨U ∩ (closure (caloricBowl z_b r))ᶜ, inter_mem hU hW, fun z hz ↦ ?_⟩
  have hz_not_hat : z ∉ caloricBowlHat z_b r := fun h ↦ by
    rw [caloricBowlHat_def] at h
    exact hz.1.2 h.1
  rw [caloricPerronReg_eq_of_notMem_caloricBowlHat u hz_not_hat]
  exact hU_bound z ⟨hz.1.1, hz.2⟩

private lemma caloricPerronReg_le_everywhere {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (SpaceTime N)} {u : SpaceTime N → ℝ} (hu_super : IsSupercaloricOn u Ω)
    {z_b : SpaceTime N} {r : ℝ} (hr : 0 < r)
    (h2B : closure (caloricBowl z_b (2 * r)) ⊆ Ω) :
    ∀ z : SpaceTime N, caloricPerronReg z_b r u z ≤ u z := by
  have h2B' : caloricBowl z_b (2 * r) ∪ caloricNormalBoundary z_b (2 * r) ⊆ Ω :=
    (union_subset subset_closure (caloricNormalBoundary_subset_closure z_b (by positivity))).trans
      h2B
  intro z
  by_cases hz : z ∈ Ω
  · exact caloricPerronReg_le hN hu_super hr h2B' z hz
  · have hnot : z ∉ caloricBowlHat z_b r := fun h ↦
      hz (h2B (subset_closure (caloricBowlHat_subset_caloricBowl_two z_b hr h)))
    rw [caloricPerronReg_eq_of_notMem_caloricBowlHat u hnot]

/-- Constant bounds for the lower and upper caloric Perron solutions (`arXiv:2106.10475v1`,
Appendix B, lines 432–435): if $m \le \varphi \le M$ on $\partial\Omega$, then
$m \le \underline{H}_\varphi^\Omega(z) \le \overline{H}_\varphi^\Omega(z) \le M$ on $\Omega$. -/
theorem upperPerronSolution_bounds_of_bounds {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {φ : SpaceTime N → ℝ} {m M : ℝ}
    (hm : ∀ ζ ∈ frontier Ω, m ≤ φ ζ) (hM : ∀ ζ ∈ frontier Ω, φ ζ ≤ M) :
    ∀ z ∈ Ω,
      m ≤ lowerPerronSolution Ω φ z ∧
      lowerPerronSolution Ω φ z ≤ upperPerronSolution Ω φ z ∧
      upperPerronSolution Ω φ z ≤ M := by
  intro z hz
  have hne_pos : Nonempty (upperPerronClass Ω φ) :=
    ⟨⟨fun _ ↦ M, const_mem_upperPerronClass hN Ω M hM⟩⟩
  have hne_neg : Nonempty (upperPerronClass Ω (-φ)) :=
    ⟨⟨fun _ ↦ -m, const_mem_upperPerronClass hN Ω (-m) fun ζ hζ ↦ neg_le_neg (hm ζ hζ)⟩⟩
  have hbdd_pos : BddBelow (Set.range fun u : upperPerronClass Ω φ ↦ (u : SpaceTime N → ℝ) z) :=
    bddBelow_upperPerronClass_apply hN hΩ hb hm hz
  have hbdd_neg :
      BddBelow (Set.range fun v : upperPerronClass Ω (-φ) ↦ (v : SpaceTime N → ℝ) z) :=
    bddBelow_upperPerronClass_apply hN hΩ hb (fun ζ hζ ↦ neg_le_neg (hM ζ hζ)) hz
  have hupper_le : upperPerronSolution Ω φ z ≤ M := by
    rw [upperPerronSolution_apply]
    exact ciInf_le hbdd_pos ⟨fun _ ↦ M, const_mem_upperPerronClass hN Ω M hM⟩
  have hlower_ge : m ≤ lowerPerronSolution Ω φ z := by
    rw [lowerPerronSolution_apply, upperPerronSolution_apply]
    have hle : (⨅ v : upperPerronClass Ω (-φ), (v : SpaceTime N → ℝ) z) ≤ -m := by
      have hneg_le : ∀ ζ ∈ frontier Ω, (-φ) ζ ≤ -m := fun ζ hζ ↦ neg_le_neg (hm ζ hζ)
      exact ciInf_le hbdd_neg ⟨fun _ ↦ -m, const_mem_upperPerronClass hN Ω (-m) hneg_le⟩
    linarith
  have hlower_le_upper : lowerPerronSolution Ω φ z ≤ upperPerronSolution Ω φ z := by
    rw [lowerPerronSolution_apply, upperPerronSolution_apply, upperPerronSolution_apply]
    have hneg_le_u : ∀ u : upperPerronClass Ω φ,
        -(⨅ v : upperPerronClass Ω (-φ), (v : SpaceTime N → ℝ) z) ≤ (u : SpaceTime N → ℝ) z := by
      intro u
      have h_le_v : ∀ v : upperPerronClass Ω (-φ),
          -(u : SpaceTime N → ℝ) z ≤ (v : SpaceTime N → ℝ) z := by
        intro v
        have huv : (u : SpaceTime N → ℝ) + (v : SpaceTime N → ℝ) ∈
            upperPerronClass Ω (φ + (-φ)) :=
          upperPerronClass_add u.2 v.2
        obtain ⟨huv_super, _, huv_bdry⟩ := mem_upperPerronClass_iff.mp huv
        have hnonneg : ∀ w ∈ Ω, 0 ≤ ((u : SpaceTime N → ℝ) + (v : SpaceTime N → ℝ)) w := by
          refine isSupercaloricOn_nonneg_of_liminf_frontier_nonneg hN hΩ hb huv_super ?_
          intro ζ hζ ε hε
          obtain ⟨U, hU, hU_bound⟩ := huv_bdry ζ hζ ε hε
          refine ⟨U, hU, fun w hw ↦ ?_⟩
          have hge := hU_bound w hw
          simp only [Pi.add_apply, Pi.neg_apply, add_neg_cancel, zero_sub] at hge
          exact hge
        have h0 := hnonneg z hz
        simp only [Pi.add_apply] at h0
        linarith
      have hle_inf := @le_ciInf ℝ _ _ hne_neg _ _ h_le_v
      linarith
    exact @le_ciInf ℝ _ _ hne_pos _ _ hneg_le_u
  exact ⟨hlower_ge, hlower_le_upper, hupper_le⟩

/-- **Constant bounds with attained minimum and maximum on $\partial\Omega$**
(`arXiv:2106.10475v1`, Appendix B, lines 432–435): if $\Omega$ is bounded, open, and nonempty and
$\varphi \in C(\partial\Omega, \mathbb{R})$, then $\varphi$ attains its minimum $m$ and maximum
$M$ on $\partial\Omega$, and $m \le \underline{H}_\varphi^\Omega \le \overline{H}_\varphi^\Omega
\le M$ on $\Omega$. -/
theorem upperPerronSolution_bounds {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty) {φ : SpaceTime N → ℝ} (hφ : ContinuousOn φ (frontier Ω)) :
    ∃ ζ_min ∈ frontier Ω, ∃ ζ_max ∈ frontier Ω,
      (∀ ζ ∈ frontier Ω, φ ζ_min ≤ φ ζ ∧ φ ζ ≤ φ ζ_max) ∧
      ∀ z ∈ Ω,
        φ ζ_min ≤ lowerPerronSolution Ω φ z ∧
        lowerPerronSolution Ω φ z ≤ upperPerronSolution Ω φ z ∧
        upperPerronSolution Ω φ z ≤ φ ζ_max := by
  have hfr_ne : (frontier Ω).Nonempty := nonempty_frontier_of_isOpen_isBounded hΩ hb hΩ_ne
  have hfr_cpt : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨ζ_min, hζ_min, hmin⟩ := hfr_cpt.exists_isMinOn hfr_ne hφ
  obtain ⟨ζ_max, hζ_max, hmax⟩ := hfr_cpt.exists_isMaxOn hfr_ne hφ
  have hm : ∀ ζ ∈ frontier Ω, φ ζ_min ≤ φ ζ := fun ζ hζ ↦ isMinOn_iff.mp hmin ζ hζ
  have hM : ∀ ζ ∈ frontier Ω, φ ζ ≤ φ ζ_max := fun ζ hζ ↦ isMaxOn_iff.mp hmax ζ hζ
  refine ⟨ζ_min, hζ_min, ζ_max, hζ_max, fun ζ hζ ↦ ⟨hm ζ hζ, hM ζ hζ⟩, ?_⟩
  exact upperPerronSolution_bounds_of_bounds hN hΩ hb hm hM

/-! ### 3. Caloricity of $\overline{H}_\varphi^\Omega$ and $\underline{H}_\varphi^\Omega$
(Theorem `A2.3 (i)`) -/

private lemma exists_caloricBowl_double_closure_subset {N : ℕ} {Ω : Set (SpaceTime N)}
    (hΩ : IsOpen Ω) {z₀ : SpaceTime N} (hz₀ : z₀ ∈ Ω) :
    ∃ (z_b : SpaceTime N) (r : ℝ),
      0 < r ∧ z₀ ∈ caloricBowl z_b r ∧ closure (caloricBowl z_b (2 * r)) ⊆ Ω := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ z₀ hz₀
  let r : ℝ := min (1 / 4) (δ / 8)
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hr2_pos : 0 < 2 * r := by positivity
  have hr_le : 2 * r ≤ 1 / 2 := by nlinarith [min_le_left (1 / 4 : ℝ) (δ / 8)]
  have hr_lt : 2 * r < δ / 2 := by nlinarith [min_le_right (1 / 4 : ℝ) (δ / 8)]
  let z_b : SpaceTime N := (z₀.1, z₀.2 - r ^ 2 / 2)
  refine ⟨z_b, r, hr_pos, ?_, ?_⟩
  · simp only [z_b, mem_caloricBowl_iff, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_sub_cancel]
    exact ⟨by positivity, by nlinarith [sq_pos_of_pos hr_pos]⟩
  · intro z hz
    rw [closure_caloricBowl_eq z_b hr2_pos] at hz
    apply hball
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    have h1 : ‖z.1 - z₀.1‖ ≤ 2 * r := by
      change ‖z.1 - z_b.1‖ ≤ 2 * r
      nlinarith [norm_nonneg (z.1 - z_b.1), hz.1, hz.2]
    have h2 : |z.2 - z₀.2| ≤ (2 * r) ^ 2 := by
      rw [abs_le]
      have hz2 : z.2 - z₀.2 = (z.2 - z_b.2) - r ^ 2 / 2 := by simp [z_b]; ring
      constructor <;> nlinarith [sq_nonneg ‖z.1 - z_b.1‖, hz.1, hz.2, sq_pos_of_pos hr_pos]
    have h4r2 : (2 * r) ^ 2 ≤ 2 * r := by nlinarith
    refine ⟨?_, ?_⟩
    · rw [dist_eq_norm]; linarith
    · rw [Real.dist_eq]; linarith

private lemma isCaloricOn_iInf_antitone {N : ℕ} {B : Set (SpaceTime N)} (hB : IsOpen B)
    {v : ℕ → SpaceTime N → ℝ} (hv_anti : Antitone v)
    (hv_cal : ∀ n : ℕ, IsCaloricOn (v n) B)
    (hv_bdd : ∃ m : ℝ, ∀ n : ℕ, ∀ z ∈ B, m ≤ v n z) :
    IsCaloricOn (fun z ↦ ⨅ n : ℕ, v n z) B := by
  rcases B.eq_empty_or_nonempty with rfl | hB_ne
  · exact isCaloricOn_empty _
  obtain ⟨m, hm⟩ := hv_bdd
  let 𝓕 : Set (SpaceTime N → ℝ) := Set.range fun n ↦ -v n
  have hne : 𝓕.Nonempty := ⟨-v 0, 0, rfl⟩
  have hdir : DirectedOn (fun f g ↦ ∀ z ∈ B, f z ≤ g z) 𝓕 := by
    rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
    exact ⟨-v (max k l), ⟨max k l, rfl⟩,
      fun z _ ↦ neg_le_neg (hv_anti (le_max_left k l) z),
      fun z _ ↦ neg_le_neg (hv_anti (le_max_right k l) z)⟩
  have hcal_F : ∀ f ∈ 𝓕, IsCaloricOn f B := by
    rintro _ ⟨n, rfl⟩
    exact (hv_cal n).neg
  have hbdd_F : ∀ K : Set (SpaceTime N), IsCompact K → K ⊆ B →
      ∃ M : ℝ, ∀ f ∈ 𝓕, ∀ z ∈ K, f z ≤ M := by
    intro K _ hK
    refine ⟨-m, ?_⟩
    rintro _ ⟨n, rfl⟩ z hz
    exact neg_le_neg (hm n z (hK hz))
  have hsup_cal := isCaloricOn_iSup_of_directed hB hne hdir hcal_F hbdd_F
  refine hsup_cal.neg.congr hB fun z hz ↦ ?_
  simp only [Pi.neg_apply]
  have hbdd_neg : BddAbove (Set.range fun f : 𝓕 ↦ (f : SpaceTime N → ℝ) z) := by
    refine ⟨-m, ?_⟩
    rintro _ ⟨⟨_, n, rfl⟩, rfl⟩
    exact neg_le_neg (hm n z hz)
  have hbdd_pos : BddBelow (Set.range fun n : ℕ ↦ v n z) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hm n z hz
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun n ↦ ?_
    have h1 : (-v n) z ≤ ⨆ f : 𝓕, (f : SpaceTime N → ℝ) z := le_ciSup hbdd_neg ⟨-v n, n, rfl⟩
    linarith [show (-v n) z = -v n z from rfl]
  · rw [le_neg]
    refine ciSup_le fun ⟨_, n, rfl⟩ ↦ ?_
    have h1 : (⨅ k : ℕ, v k z) ≤ v n z := ciInf_le hbdd_pos n
    linarith [show (-v n) z = -v n z from rfl]

private lemma isCaloricOn_caloricBowl_upperPerronSolution {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {φ : SpaceTime N → ℝ} {m M : ℝ}
    (hm : ∀ ζ ∈ frontier Ω, m ≤ φ ζ) (hM : ∀ ζ ∈ frontier Ω, φ ζ ≤ M)
    {z_b : SpaceTime N} {r : ℝ} (hr : 0 < r)
    (h2B : closure (caloricBowl z_b (2 * r)) ⊆ Ω) :
    IsCaloricOn (upperPerronSolution Ω φ) (caloricBowl z_b r) := by
  classical
  let B : Set (SpaceTime N) := caloricBowl z_b r
  have hB_open : IsOpen B := isOpen_caloricBowl z_b r
  have hB_ne : B.Nonempty := nonempty_caloricBowl z_b hr
  have hB_sub_Ω : B ⊆ Ω :=
    (caloricBowl_mono z_b hr.le (by linarith)).trans (subset_closure.trans h2B)
  have h2B' : caloricBowl z_b (2 * r) ∪ caloricNormalBoundary z_b (2 * r) ⊆ Ω :=
    (union_subset subset_closure (caloricNormalBoundary_subset_closure z_b (by positivity))).trans
      h2B
  have hne_pos : Nonempty (upperPerronClass Ω φ) :=
    ⟨⟨fun _ ↦ M, const_mem_upperPerronClass hN Ω M hM⟩⟩
  have hm_mem : ∀ u ∈ upperPerronClass Ω φ, ∀ z ∈ Ω, m ≤ u z := by
    intro u hu z hz
    obtain ⟨hu_super, _, hu_bdry⟩ := mem_upperPerronClass_iff.mp hu
    refine le_of_isSupercaloricOn_of_liminf_frontier_ge hN hΩ hb hu_super m ?_ z hz
    intro ζ hζ ε hε
    obtain ⟨U, hU, hU_bound⟩ := hu_bdry ζ hζ ε hε
    exact ⟨U, hU, fun w hw ↦ by linarith [hm ζ hζ, hU_bound w hw]⟩
  have hle_sol : ∀ u ∈ upperPerronClass Ω φ, ∀ z ∈ Ω, upperPerronSolution Ω φ z ≤ u z := by
    intro u hu z hz
    rw [upperPerronSolution_apply]
    exact ciInf_le (bddBelow_upperPerronClass_apply hN hΩ hb hm hz) ⟨u, hu⟩
  obtain ⟨S, hS_cnt, hS_dense⟩ := TopologicalSpace.exists_countable_dense B
  let Q : Set (SpaceTime N) := Subtype.val '' S
  have hQ_sub : Q ⊆ B := Subtype.coe_image_subset B S
  have hQ_dense : ∀ z ∈ B, z ∈ closure Q := by
    intro z hz
    have hmem : (⟨z, hz⟩ : B) ∈ closure S := hS_dense ⟨z, hz⟩
    exact image_closure_subset_closure_image continuous_subtype_val ⟨⟨z, hz⟩, hmem, rfl⟩
  have hQ_ne : Q.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hB_ne
    obtain ⟨y, hyQ, _⟩ := Metric.mem_closure_iff.mp (hQ_dense z₀ hz₀) 1 one_pos
    exact ⟨y, hyQ⟩
  obtain ⟨q, hq_range⟩ := (hS_cnt.image Subtype.val).exists_eq_range hQ_ne
  have hq_mem : ∀ i : ℕ, q i ∈ B := fun i ↦ by
    apply hQ_sub
    dsimp only [Q]
    rw [hq_range]
    exact mem_range_self i
  have hg_ex : ∀ (i k : ℕ), ∃ g ∈ upperPerronClass Ω φ,
      g (q i) < upperPerronSolution Ω φ (q i) + 1 / ((k : ℝ) + 1) := by
    intro i k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    by_contra hnot
    push Not at hnot
    have hle_inf : upperPerronSolution Ω φ (q i) + 1 / ((k : ℝ) + 1) ≤
        upperPerronSolution Ω φ (q i) := by
      rw [upperPerronSolution_apply]
      exact @le_ciInf ℝ _ _ hne_pos _ _ fun u ↦ hnot u.1 u.2
    linarith
  let g : ℕ → ℕ → SpaceTime N → ℝ := fun i k ↦ Classical.choose (hg_ex i k)
  have hg_mem : ∀ i k, g i k ∈ upperPerronClass Ω φ :=
    fun i k ↦ (Classical.choose_spec (hg_ex i k)).1
  have hg_lt : ∀ i k, g i k (q i) < upperPerronSolution Ω φ (q i) + 1 / ((k : ℝ) + 1) :=
    fun i k ↦ (Classical.choose_spec (hg_ex i k)).2
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  let v : ℕ → SpaceTime N → ℝ :=
    Nat.rec (caloricPerronReg z_b r (g (e 0).1 (e 0).2))
      fun n prev ↦ caloricPerronReg z_b r (prev ⊓ g (e (n + 1)).1 (e (n + 1)).2)
  have hv_mem : ∀ n : ℕ, v n ∈ upperPerronClass Ω φ := by
    intro n
    induction n with
    | zero => exact caloricPerronReg_mem_upperPerronClass hN hΩ (hg_mem _ _) hr h2B
    | succ n ih =>
      exact caloricPerronReg_mem_upperPerronClass hN hΩ
        (upperPerronClass_inf hN hΩ ih (hg_mem _ _)) hr h2B
  have hv_succ_le : ∀ n : ℕ, v (n + 1) ≤ v n := by
    intro n z
    have hinf_mem := upperPerronClass_inf hN hΩ (hv_mem n) (hg_mem (e (n + 1)).1 (e (n + 1)).2)
    have hle_reg := caloricPerronReg_le_everywhere hN
      (mem_upperPerronClass_iff.mp hinf_mem).1 hr h2B z
    exact hle_reg.trans inf_le_left
  have hv_anti : Antitone v := antitone_nat_of_succ_le hv_succ_le
  have hv_le_g : ∀ n : ℕ, v n ≤ g (e n).1 (e n).2 := by
    intro n z
    cases n with
    | zero =>
      exact caloricPerronReg_le_everywhere hN
        (mem_upperPerronClass_iff.mp (hg_mem _ _)).1 hr h2B z
    | succ n =>
      have hinf_mem := upperPerronClass_inf hN hΩ (hv_mem n) (hg_mem (e (n + 1)).1 (e (n + 1)).2)
      have hle_reg := caloricPerronReg_le_everywhere hN
        (mem_upperPerronClass_iff.mp hinf_mem).1 hr h2B z
      exact hle_reg.trans inf_le_right
  have hv_cal : ∀ n : ℕ, IsCaloricOn (v n) B := by
    intro n
    cases n with
    | zero =>
      obtain ⟨hu_super, hu_bdd, _⟩ := mem_upperPerronClass_iff.mp (hg_mem (e 0).1 (e 0).2)
      exact isCaloricOn_caloricPerronReg hu_super hu_bdd hr h2B'
    | succ n =>
      obtain ⟨hu_super, hu_bdd, _⟩ := mem_upperPerronClass_iff.mp
        (upperPerronClass_inf hN hΩ (hv_mem n) (hg_mem (e (n + 1)).1 (e (n + 1)).2))
      exact isCaloricOn_caloricPerronReg hu_super hu_bdd hr h2B'
  let V : SpaceTime N → ℝ := fun z ↦ ⨅ n : ℕ, v n z
  have hV_cal : IsCaloricOn V B :=
    isCaloricOn_iInf_antitone hB_open hv_anti hv_cal
      ⟨m, fun n z hz ↦ hm_mem (v n) (hv_mem n) z (hB_sub_Ω hz)⟩
  have hV_bdd_range : ∀ z ∈ B, BddBelow (Set.range fun n : ℕ ↦ v n z) := fun z hz ↦
    ⟨m, by rintro _ ⟨n, rfl⟩; exact hm_mem (v n) (hv_mem n) z (hB_sub_Ω hz)⟩
  have hsol_le_V : ∀ z ∈ B, upperPerronSolution Ω φ z ≤ V z := by
    intro z hz
    exact le_ciInf fun n ↦ hle_sol (v n) (hv_mem n) z (hB_sub_Ω hz)
  have hV_eq_Q : ∀ i : ℕ, V (q i) = upperPerronSolution Ω φ (q i) := by
    intro i
    refine le_antisymm ?_ (hsol_le_V (q i) (hq_mem i))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1k : 1 / ((k : ℝ) + 1) < ε := by
      have hk_gt : 1 / ε < (k : ℝ) + 1 := hk.trans (by linarith)
      rw [div_lt_iff₀ hk_pos]
      rw [div_lt_iff₀ hε] at hk_gt
      linarith
    let n : ℕ := e.symm (i, k)
    have hen : e n = (i, k) := e.apply_symm_apply (i, k)
    have hV_le_vn : V (q i) ≤ v n (q i) := ciInf_le (hV_bdd_range (q i) (hq_mem i)) n
    have hvn_le_g : v n (q i) ≤ g i k (q i) := by
      have := hv_le_g n (q i)
      simpa [hen] using this
    linarith [hg_lt i k]
  have hV_le_any : ∀ w ∈ upperPerronClass Ω φ, ∀ z₁ ∈ B, V z₁ ≤ w z₁ := by
    intro w hw z₁ hz₁
    let v' : ℕ → SpaceTime N → ℝ :=
      Nat.rec (caloricPerronReg z_b r (v 0 ⊓ w))
        fun n prev ↦ caloricPerronReg z_b r (prev ⊓ v (n + 1))
    have hv'_mem : ∀ n : ℕ, v' n ∈ upperPerronClass Ω φ := by
      intro n
      induction n with
      | zero =>
        exact caloricPerronReg_mem_upperPerronClass hN hΩ
          (upperPerronClass_inf hN hΩ (hv_mem 0) hw) hr h2B
      | succ n ih =>
        exact caloricPerronReg_mem_upperPerronClass hN hΩ
          (upperPerronClass_inf hN hΩ ih (hv_mem (n + 1))) hr h2B
    have hv'_succ_le : ∀ n : ℕ, v' (n + 1) ≤ v' n := by
      intro n z
      have hinf_mem := upperPerronClass_inf hN hΩ (hv'_mem n) (hv_mem (n + 1))
      exact (caloricPerronReg_le_everywhere hN
        (mem_upperPerronClass_iff.mp hinf_mem).1 hr h2B z).trans inf_le_left
    have hv'_anti : Antitone v' := antitone_nat_of_succ_le hv'_succ_le
    have hv'_le_v : ∀ n : ℕ, v' n ≤ v n := by
      intro n z
      cases n with
      | zero =>
        have hinf_mem := upperPerronClass_inf hN hΩ (hv_mem 0) hw
        exact (caloricPerronReg_le_everywhere hN
          (mem_upperPerronClass_iff.mp hinf_mem).1 hr h2B z).trans inf_le_left
      | succ n =>
        have hinf_mem := upperPerronClass_inf hN hΩ (hv'_mem n) (hv_mem (n + 1))
        exact (caloricPerronReg_le_everywhere hN
          (mem_upperPerronClass_iff.mp hinf_mem).1 hr h2B z).trans inf_le_right
    have hv'_cal : ∀ n : ℕ, IsCaloricOn (v' n) B := by
      intro n
      cases n with
      | zero =>
        obtain ⟨hu_super, hu_bdd, _⟩ :=
          mem_upperPerronClass_iff.mp (upperPerronClass_inf hN hΩ (hv_mem 0) hw)
        exact isCaloricOn_caloricPerronReg hu_super hu_bdd hr h2B'
      | succ n =>
        obtain ⟨hu_super, hu_bdd, _⟩ :=
          mem_upperPerronClass_iff.mp (upperPerronClass_inf hN hΩ (hv'_mem n) (hv_mem (n + 1)))
        exact isCaloricOn_caloricPerronReg hu_super hu_bdd hr h2B'
    let V' : SpaceTime N → ℝ := fun z ↦ ⨅ n : ℕ, v' n z
    have hV'_cal : IsCaloricOn V' B :=
      isCaloricOn_iInf_antitone hB_open hv'_anti hv'_cal
        ⟨m, fun n z hz ↦ hm_mem (v' n) (hv'_mem n) z (hB_sub_Ω hz)⟩
    have hV'_bdd : ∀ z ∈ B, BddBelow (Set.range fun n : ℕ ↦ v' n z) := fun z hz ↦
      ⟨m, by rintro _ ⟨n, rfl⟩; exact hm_mem (v' n) (hv'_mem n) z (hB_sub_Ω hz)⟩
    have hV'_le_V : ∀ z ∈ B, V' z ≤ V z := fun z hz ↦
      le_ciInf fun n ↦ (ciInf_le (hV'_bdd z hz) n).trans (hv'_le_v n z)
    have hsol_le_V' : ∀ z ∈ B, upperPerronSolution Ω φ z ≤ V' z := fun z hz ↦
      le_ciInf fun n ↦ hle_sol (v' n) (hv'_mem n) z (hB_sub_Ω hz)
    have hV'_eq_Q : ∀ i : ℕ, V' (q i) = V (q i) := fun i ↦
      le_antisymm (hV'_le_V (q i) (hq_mem i))
        ((hV_eq_Q i).symm ▸ hsol_le_V' (q i) (hq_mem i))
    have hV'_eq_V : V' z₁ = V z₁ := by
      by_contra hne
      let ε : ℝ := |V' z₁ - V z₁| / 3
      have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
      have hc1 : ContinuousAt V' z₁ := hV'_cal.continuousOn.continuousAt (hB_open.mem_nhds hz₁)
      have hc2 : ContinuousAt V z₁ := hV_cal.continuousOn.continuousAt (hB_open.mem_nhds hz₁)
      obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hc1 ε hε
      obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp hc2 ε hε
      obtain ⟨y, hyQ, hy_dist⟩ := Metric.mem_closure_iff.mp (hQ_dense z₁ hz₁) (min δ₁ δ₂)
        (lt_min hδ₁ hδ₂)
      dsimp only [Q] at hyQ
      rw [hq_range] at hyQ
      obtain ⟨i, rfl⟩ := hyQ
      rw [dist_comm] at hy_dist
      have h1 : |V' (q i) - V' z₁| < ε := by
        simpa [Real.dist_eq] using hball₁ (hy_dist.trans_le (min_le_left _ _))
      have h2 : |V (q i) - V z₁| < ε := by
        simpa [Real.dist_eq] using hball₂ (hy_dist.trans_le (min_le_right _ _))
      have heq_y : V' (q i) = V (q i) := hV'_eq_Q i
      have htri : |V' z₁ - V z₁| ≤ |V' (q i) - V' z₁| + |V (q i) - V z₁| := by
        calc |V' z₁ - V z₁| = |-(V' (q i) - V' z₁) + (V (q i) - V z₁)| := by
              rw [heq_y]; ring_nf
          _ ≤ |-(V' (q i) - V' z₁)| + |V (q i) - V z₁| := abs_add_le _ _
          _ = |V' (q i) - V' z₁| + |V (q i) - V z₁| := by rw [abs_neg]
      linarith [show |V' z₁ - V z₁| = 3 * ε by dsimp [ε]; ring]
    have hv'0_le_w : v' 0 z₁ ≤ w z₁ := by
      have hinf_mem := upperPerronClass_inf hN hΩ (hv_mem 0) hw
      exact (caloricPerronReg_le_everywhere hN
        (mem_upperPerronClass_iff.mp hinf_mem).1 hr h2B z₁).trans inf_le_right
    have hV'_le_0 : V' z₁ ≤ v' 0 z₁ := ciInf_le (hV'_bdd z₁ hz₁) 0
    linarith
  refine hV_cal.congr hB_open fun z hz ↦ ?_
  refine le_antisymm ?_ (hsol_le_V z hz)
  rw [upperPerronSolution_apply]
  exact @le_ciInf ℝ _ _ hne_pos _ _ fun w ↦ hV_le_any w.1 w.2 z hz

/-- **Theorem `A2.3 (i)` (upper Perron solution)** (`arXiv:2106.10475v1`, Appendix B, line 440):
for every continuous boundary datum $\varphi \in C(\partial\Omega, \mathbb{R})$ on a bounded
open set $\Omega \subseteq \mathbb{R}^{N+1}$ ($N \ge 1$), the upper Perron solution
$\overline{H}_\varphi^\Omega$ is smooth ($C^\infty$) and caloric on $\Omega$. -/
theorem isCaloricOn_upperPerronSolution {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {φ : SpaceTime N → ℝ} (hφ : ContinuousOn φ (frontier Ω)) :
    IsCaloricOn (upperPerronSolution Ω φ) Ω := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · exact isCaloricOn_empty _
  have hfr_ne : (frontier Ω).Nonempty := nonempty_frontier_of_isOpen_isBounded hΩ hb hΩ_ne
  have hfr_cpt : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨ζ_min, _, hmin⟩ := hfr_cpt.exists_isMinOn hfr_ne hφ
  obtain ⟨ζ_max, _, hmax⟩ := hfr_cpt.exists_isMaxOn hfr_ne hφ
  have hm : ∀ ζ ∈ frontier Ω, φ ζ_min ≤ φ ζ := fun ζ hζ ↦ isMinOn_iff.mp hmin ζ hζ
  have hM : ∀ ζ ∈ frontier Ω, φ ζ ≤ φ ζ_max := fun ζ hζ ↦ isMaxOn_iff.mp hmax ζ hζ
  refine isCaloricOn_of_forall_open_nhds fun z₀ hz₀ ↦ ?_
  obtain ⟨z_b, r, hr, hz₀B, h2B⟩ := exists_caloricBowl_double_closure_subset hΩ hz₀
  exact ⟨caloricBowl z_b r, isOpen_caloricBowl z_b r, hz₀B,
    isCaloricOn_caloricBowl_upperPerronSolution hN hΩ hb hm hM hr h2B⟩

/-- **Theorem `A2.3 (i)` (lower Perron solution)** (`arXiv:2106.10475v1`, Appendix B, line 440):
for every continuous boundary datum $\varphi \in C(\partial\Omega, \mathbb{R})$ on a bounded
open set $\Omega \subseteq \mathbb{R}^{N+1}$ ($N \ge 1$), the lower Perron solution
$\underline{H}_\varphi^\Omega$ is smooth ($C^\infty$) and caloric on $\Omega$. -/
theorem isCaloricOn_lowerPerronSolution {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {φ : SpaceTime N → ℝ} (hφ : ContinuousOn φ (frontier Ω)) :
    IsCaloricOn (lowerPerronSolution Ω φ) Ω := by
  have hcal : IsCaloricOn (upperPerronSolution Ω (-φ)) Ω :=
    isCaloricOn_upperPerronSolution hN hΩ hb hφ.neg
  exact hcal.neg

/-! ### 4. Caloric Perron–Wiener Resolutivity Theorem (Theorem `A2.3 (ii)`) -/

private def frontierPolyAlgHom {N : ℕ} (Ω : Set (SpaceTime N)) :
    MvPolynomial (Fin N ⊕ Unit) ℝ →ₐ[ℝ] C(frontier Ω, ℝ) where
  toFun p := ⟨fun z ↦ polyEvalSpaceTime p z.1,
    (continuous_polyEvalSpaceTime p).comp continuous_subtype_val⟩
  map_one' := by ext z; simp
  map_mul' p q := by ext z; simp
  map_zero' := by ext z; simp
  map_add' p q := by ext z; simp
  commutes' c := by ext z; simp

private theorem separatesPoints_frontierPolyAlgHom_range {N : ℕ} (Ω : Set (SpaceTime N)) :
    (frontierPolyAlgHom (N := N) Ω).range.SeparatesPoints := by
  intro z₁ z₂ hne
  have hz : z₁.1 ≠ z₂.1 := fun h ↦ hne (Subtype.ext h)
  by_cases hx : z₁.1.1 ≠ z₂.1.1
  · have hi : ∃ i : Fin N, z₁.1.1 i ≠ z₂.1.1 i := by
      by_contra hall
      push Not at hall
      exact hx (PiLp.ext hall)
    obtain ⟨i, hi⟩ := hi
    refine ⟨⇑(frontierPolyAlgHom (N := N) Ω (MvPolynomial.X (Sum.inl i))),
      ⟨frontierPolyAlgHom (N := N) Ω (MvPolynomial.X (Sum.inl i)),
        ⟨MvPolynomial.X (Sum.inl i), rfl⟩, rfl⟩, ?_⟩
    simpa [frontierPolyAlgHom] using hi
  · push Not at hx
    have ht : z₁.1.2 ≠ z₂.1.2 := fun ht ↦ hz (Prod.ext hx ht)
    refine ⟨⇑(frontierPolyAlgHom (N := N) Ω (MvPolynomial.X (Sum.inr ()))),
      ⟨frontierPolyAlgHom (N := N) Ω (MvPolynomial.X (Sum.inr ())),
        ⟨MvPolynomial.X (Sum.inr ()), rfl⟩, rfl⟩, ?_⟩
    simpa [frontierPolyAlgHom] using ht

private lemma exists_mvPoly_near_of_continuousOn_frontier {N : ℕ} {Ω : Set (SpaceTime N)}
    (hb : Bornology.IsBounded Ω) (hfr_ne : (frontier Ω).Nonempty)
    {φ : SpaceTime N → ℝ} (hφ : ContinuousOn φ (frontier Ω)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin N ⊕ Unit) ℝ,
      ∀ ζ ∈ frontier Ω, |polyEvalSpaceTime p ζ - φ ζ| < ε := by
  have _ := hfr_ne.to_subtype
  have hfr_cpt : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp hfr_cpt
  obtain ⟨⟨g, p, rfl⟩, happrox⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      (frontierPolyAlgHom (N := N) Ω).range (separatesPoints_frontierPolyAlgHom_range Ω)
      (fun z : frontier Ω ↦ φ z.1)
      (continuousOn_iff_continuous_domRestrict.mp hφ) ε hε
  refine ⟨p, fun z hz ↦ ?_⟩
  simpa [frontierPolyAlgHom, Real.norm_eq_abs] using happrox ⟨z, hz⟩

private lemma upperPerronSolution_eq_lowerPerronSolution_of_supercaloric {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {s : SpaceTime N → ℝ} (hs_cont : ContinuousOn s (closure Ω))
    (hs_super : IsSupercaloricOn s Ω) :
    ∀ z ∈ Ω, upperPerronSolution Ω s z = lowerPerronSolution Ω s z := by
  intro z hz
  have hs_fr_cont : ContinuousOn s (frontier Ω) := hs_cont.mono frontier_subset_closure
  have hcl_ne : (closure Ω).Nonempty := ⟨z, subset_closure hz⟩
  obtain ⟨z_min, _, hz_min⟩ := hb.isCompact_closure.exists_isMinOn hcl_ne hs_cont
  obtain ⟨z_max, _, hz_max⟩ := hb.isCompact_closure.exists_isMaxOn hcl_ne hs_cont
  have hm : ∀ ζ ∈ frontier Ω, s z_min ≤ s ζ := fun ζ hζ ↦
    isMinOn_iff.mp hz_min ζ (frontier_subset_closure hζ)
  have hM : ∀ ζ ∈ frontier Ω, s ζ ≤ s z_max := fun ζ hζ ↦
    isMaxOn_iff.mp hz_max ζ (frontier_subset_closure hζ)
  have hs_mem : s ∈ upperPerronClass Ω s := by
    rw [mem_upperPerronClass_iff]
    refine ⟨hs_super, ⟨s z_max, fun w hw ↦ isMaxOn_iff.mp hz_max w (subset_closure hw)⟩,
      fun ζ hζ ε hε ↦ ?_⟩
    have hev : ∀ᶠ w in 𝓝 ζ, w ∈ closure Ω → s ζ - ε < s w := by
      have h1 := hs_cont.lowerSemicontinuousOn ζ (frontier_subset_closure hζ) (s ζ - ε)
        (by linarith)
      rwa [eventually_nhdsWithin_iff] at h1
    refine ⟨{w | w ∈ closure Ω → s ζ - ε < s w}, hev, fun w hw ↦ ?_⟩
    exact (hw.1 (subset_closure hw.2)).le
  have hbar_le_s : ∀ w ∈ Ω, upperPerronSolution Ω s w ≤ s w := fun w hw ↦ by
    rw [upperPerronSolution_apply]
    exact ciInf_le (bddBelow_upperPerronClass_apply hN hΩ hb hm hw) ⟨s, hs_mem⟩
  have hbar_cal : IsCaloricOn (upperPerronSolution Ω s) Ω :=
    isCaloricOn_upperPerronSolution hN hΩ hb hs_fr_cont
  have hneg_bar_mem : -(upperPerronSolution Ω s) ∈ upperPerronClass Ω (-s) := by
    rw [mem_upperPerronClass_iff]
    refine ⟨hbar_cal.neg.isSupercaloricOn hN hΩ, ?_, ?_⟩
    · refine ⟨-s z_min, fun w hw ↦ ?_⟩
      have hbnds := (upperPerronSolution_bounds_of_bounds hN hΩ hb hm hM w hw).2.1
      have hlow := (upperPerronSolution_bounds_of_bounds hN hΩ hb hm hM w hw).1
      simp only [Pi.neg_apply]
      linarith
    · intro ζ hζ ε hε
      have h1 : ∀ᶠ w in 𝓝[closure Ω] ζ, s w < s ζ + ε :=
        (hs_cont.upperSemicontinuousOn ζ (frontier_subset_closure hζ)) (s ζ + ε) (by linarith)
      rw [eventually_nhdsWithin_iff] at h1
      refine ⟨{w | w ∈ closure Ω → s w < s ζ + ε}, h1, fun w hw ↦ ?_⟩
      have hsw : s w < s ζ + ε := hw.1 (subset_closure hw.2)
      have hle := hbar_le_s w hw.2
      simp only [Pi.neg_apply]
      linarith
  have hbar_le_lower : upperPerronSolution Ω s z ≤ lowerPerronSolution Ω s z := by
    rw [lowerPerronSolution_apply, upperPerronSolution_apply Ω (-s) z]
    have hle : (⨅ v : upperPerronClass Ω (-s), (v : SpaceTime N → ℝ) z) ≤
        (-(upperPerronSolution Ω s)) z :=
      ciInf_le (bddBelow_upperPerronClass_apply hN hΩ hb
        (fun ζ hζ ↦ neg_le_neg (hM ζ hζ)) hz) ⟨-(upperPerronSolution Ω s), hneg_bar_mem⟩
    simp only [Pi.neg_apply] at hle
    linarith
  exact le_antisymm hbar_le_lower
    (upperPerronSolution_bounds_of_bounds hN hΩ hb hm hM z hz).2.1

private lemma upperPerronSolution_add_le {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {φ₁ φ₂ : SpaceTime N → ℝ}
    {m₁ M₁ m₂ M₂ : ℝ}
    (hm₁ : ∀ ζ ∈ frontier Ω, m₁ ≤ φ₁ ζ) (hM₁ : ∀ ζ ∈ frontier Ω, φ₁ ζ ≤ M₁)
    (hm₂ : ∀ ζ ∈ frontier Ω, m₂ ≤ φ₂ ζ) (hM₂ : ∀ ζ ∈ frontier Ω, φ₂ ζ ≤ M₂)
    {z : SpaceTime N} (hz : z ∈ Ω) :
    upperPerronSolution Ω (φ₁ + φ₂) z ≤
      upperPerronSolution Ω φ₁ z + upperPerronSolution Ω φ₂ z := by
  have hne₁ : Nonempty (upperPerronClass Ω φ₁) :=
    ⟨⟨fun _ ↦ M₁, const_mem_upperPerronClass hN Ω M₁ hM₁⟩⟩
  have hne₂ : Nonempty (upperPerronClass Ω φ₂) :=
    ⟨⟨fun _ ↦ M₂, const_mem_upperPerronClass hN Ω M₂ hM₂⟩⟩
  have hm₁₂ : ∀ ζ ∈ frontier Ω, m₁ + m₂ ≤ (φ₁ + φ₂) ζ :=
    fun ζ hζ ↦ add_le_add (hm₁ ζ hζ) (hm₂ ζ hζ)
  have hbdd : BddBelow
      (Set.range fun u : upperPerronClass Ω (φ₁ + φ₂) ↦ (u : SpaceTime N → ℝ) z) :=
    bddBelow_upperPerronClass_apply hN hΩ hb hm₁₂ hz
  have hstep1 : ∀ u₁ : upperPerronClass Ω φ₁,
      upperPerronSolution Ω (φ₁ + φ₂) z - (u₁ : SpaceTime N → ℝ) z ≤
        upperPerronSolution Ω φ₂ z := by
    intro u₁
    rw [upperPerronSolution_apply Ω φ₂ z]
    refine @le_ciInf ℝ _ _ hne₂ _ _ fun u₂ ↦ ?_
    have hmem : (u₁ : SpaceTime N → ℝ) + (u₂ : SpaceTime N → ℝ) ∈
        upperPerronClass Ω (φ₁ + φ₂) :=
      upperPerronClass_add u₁.2 u₂.2
    rw [upperPerronSolution_apply]
    have hci := ciInf_le hbdd ⟨_, hmem⟩
    simp only [Pi.add_apply] at hci
    linarith
  have hstep2 : upperPerronSolution Ω (φ₁ + φ₂) z - upperPerronSolution Ω φ₂ z ≤
      upperPerronSolution Ω φ₁ z := by
    rw [upperPerronSolution_apply Ω φ₁ z]
    exact @le_ciInf ℝ _ _ hne₁ _ _ fun u₁ ↦ by linarith [hstep1 u₁]
  linarith

private lemma upperPerronSolution_eq_lowerPerronSolution_sub {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {s₁ s₂ : SpaceTime N → ℝ}
    {m₁ M₁ m₂ M₂ : ℝ}
    (hm₁ : ∀ ζ ∈ frontier Ω, m₁ ≤ s₁ ζ) (hM₁ : ∀ ζ ∈ frontier Ω, s₁ ζ ≤ M₁)
    (hm₂ : ∀ ζ ∈ frontier Ω, m₂ ≤ s₂ ζ) (hM₂ : ∀ ζ ∈ frontier Ω, s₂ ζ ≤ M₂)
    (hs₁ : ∀ z ∈ Ω, upperPerronSolution Ω s₁ z = lowerPerronSolution Ω s₁ z)
    (hs₂ : ∀ z ∈ Ω, upperPerronSolution Ω s₂ z = lowerPerronSolution Ω s₂ z) :
    ∀ z ∈ Ω, upperPerronSolution Ω (s₁ - s₂) z = lowerPerronSolution Ω (s₁ - s₂) z := by
  intro z hz
  have hsub_eq : s₁ - s₂ = s₁ + (-s₂) := by ext w; simp [sub_eq_add_neg]
  have hneg_sub_eq : -(s₁ - s₂) = (-s₁) + s₂ := by ext w; simp [sub_eq_add_neg]; ring
  have hm_neg₁ : ∀ ζ ∈ frontier Ω, -M₁ ≤ (-s₁) ζ := fun ζ hζ ↦ neg_le_neg (hM₁ ζ hζ)
  have hM_neg₁ : ∀ ζ ∈ frontier Ω, (-s₁) ζ ≤ -m₁ := fun ζ hζ ↦ neg_le_neg (hm₁ ζ hζ)
  have hm_neg₂ : ∀ ζ ∈ frontier Ω, -M₂ ≤ (-s₂) ζ := fun ζ hζ ↦ neg_le_neg (hM₂ ζ hζ)
  have hM_neg₂ : ∀ ζ ∈ frontier Ω, (-s₂) ζ ≤ -m₂ := fun ζ hζ ↦ neg_le_neg (hm₂ ζ hζ)
  have hup_add := upperPerronSolution_add_le hN hΩ hb hm₁ hM₁ hm_neg₂ hM_neg₂ hz
  have hup_neg := upperPerronSolution_add_le hN hΩ hb hm_neg₁ hM_neg₁ hm₂ hM₂ hz
  have h_low1 : -upperPerronSolution Ω (-s₁) z = upperPerronSolution Ω s₁ z := by
    rw [← lowerPerronSolution_apply, hs₁ z hz]
  have h_up2 : upperPerronSolution Ω (-s₂) z = -upperPerronSolution Ω s₂ z := by
    have := hs₂ z hz
    rw [lowerPerronSolution_apply] at this
    linarith
  have hle : upperPerronSolution Ω (s₁ - s₂) z ≤ lowerPerronSolution Ω (s₁ - s₂) z := by
    rw [lowerPerronSolution_apply, hneg_sub_eq, hsub_eq]
    linarith
  have hge := (upperPerronSolution_bounds_of_bounds hN hΩ hb
    (fun ζ hζ ↦ sub_le_sub (hm₁ ζ hζ) (hM₂ ζ hζ))
    (fun ζ hζ ↦ sub_le_sub (hM₁ ζ hζ) (hm₂ ζ hζ)) z hz).2.1
  exact le_antisymm hle hge

private lemma upperPerronSolution_eq_lowerPerronSolution_mvPoly {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (p : MvPolynomial (Fin N ⊕ Unit) ℝ) :
    ∀ z ∈ Ω,
      upperPerronSolution Ω (polyEvalSpaceTime p) z =
        lowerPerronSolution Ω (polyEvalSpaceTime p) z := by
  intro z hz
  have hcl_ne : (closure Ω).Nonempty := ⟨z, subset_closure hz⟩
  have hp_cd : ContDiff ℝ (⊤ : ℕ∞) (polyEvalSpaceTime p) := contDiff_polyEvalSpaceTime p
  have hp_H_cont : Continuous (heatOp (polyEvalSpaceTime p)) :=
    continuous_heatOp_of_contDiff (hp_cd.of_le (by simp))
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hp_H_cont.continuousOn
  let K : ℝ := max C 0
  have hK_nonneg : 0 ≤ K := le_max_right _ _
  let s₁ : SpaceTime N → ℝ := fun w ↦ polyEvalSpaceTime p w + K * w.2
  let s₂ : SpaceTime N → ℝ := fun w ↦ K * w.2
  have hs₁_cd : ContDiffOn ℝ 2 s₁ Ω :=
    ((hp_cd.of_le (by simp)).add (contDiff_const.mul contDiff_snd)).contDiffOn
  have hs₂_cd : ContDiffOn ℝ 2 s₂ Ω := (contDiff_const.mul contDiff_snd).contDiffOn
  have hs₁_H : ∀ w ∈ Ω, heatOp s₁ w ≤ 0 := by
    intro w hw
    have hp2 : ContDiffAt ℝ 2 (polyEvalSpaceTime p) w := (hp_cd.of_le (by simp)).contDiffAt
    have ht2 : ContDiffAt ℝ 2 s₂ w := (contDiff_const.mul contDiff_snd).contDiffAt
    rw [show s₁ = fun y ↦ polyEvalSpaceTime p y + s₂ y from rfl, heatOp_fun_add hp2 ht2]
    have hs₂_H : heatOp s₂ w = -K := by
      rw [show s₂ = fun y ↦ K * y.2 from rfl, heatOp_const_mul, heatOp_snd]
      ring
    have hpw : heatOp (polyEvalSpaceTime p) w ≤ K :=
      (le_abs_self _).trans ((hC w (subset_closure hw)).trans (le_max_left _ _))
    linarith
  have hs₂_H : ∀ w ∈ Ω, heatOp s₂ w ≤ 0 := by
    intro w _
    rw [show s₂ = fun y ↦ K * y.2 from rfl, heatOp_const_mul, heatOp_snd]
    linarith
  have hs₁_super : IsSupercaloricOn s₁ Ω :=
    (isSupercaloricOn_iff_heatOp_nonpos hN hΩ hs₁_cd).mpr hs₁_H
  have hs₂_super : IsSupercaloricOn s₂ Ω :=
    (isSupercaloricOn_iff_heatOp_nonpos hN hΩ hs₂_cd).mpr hs₂_H
  have hs₁_cont : ContinuousOn s₁ (closure Ω) :=
    ((continuous_polyEvalSpaceTime p).add (continuous_const.mul continuous_snd)).continuousOn
  have hs₂_cont : ContinuousOn s₂ (closure Ω) :=
    (continuous_const.mul continuous_snd).continuousOn
  obtain ⟨w₁_min, _, hw₁_min⟩ := hb.isCompact_closure.exists_isMinOn hcl_ne hs₁_cont
  obtain ⟨w₁_max, _, hw₁_max⟩ := hb.isCompact_closure.exists_isMaxOn hcl_ne hs₁_cont
  obtain ⟨w₂_min, _, hw₂_min⟩ := hb.isCompact_closure.exists_isMinOn hcl_ne hs₂_cont
  obtain ⟨w₂_max, _, hw₂_max⟩ := hb.isCompact_closure.exists_isMaxOn hcl_ne hs₂_cont
  have hpol_eq : polyEvalSpaceTime p = s₁ - s₂ := by
    ext w
    simp [s₁, s₂]
  rw [hpol_eq]
  exact upperPerronSolution_eq_lowerPerronSolution_sub hN hΩ hb
    (fun ζ hζ ↦ isMinOn_iff.mp hw₁_min ζ (frontier_subset_closure hζ))
    (fun ζ hζ ↦ isMaxOn_iff.mp hw₁_max ζ (frontier_subset_closure hζ))
    (fun ζ hζ ↦ isMinOn_iff.mp hw₂_min ζ (frontier_subset_closure hζ))
    (fun ζ hζ ↦ isMaxOn_iff.mp hw₂_max ζ (frontier_subset_closure hζ))
    (upperPerronSolution_eq_lowerPerronSolution_of_supercaloric hN hΩ hb hs₁_cont hs₁_super)
    (upperPerronSolution_eq_lowerPerronSolution_of_supercaloric hN hΩ hb hs₂_cont hs₂_super)
    z hz

private lemma upperPerronSolution_abs_sub_le {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {φ ψ : SpaceTime N → ℝ} {mφ Mφ mψ Mψ δ : ℝ}
    (hmφ : ∀ ζ ∈ frontier Ω, mφ ≤ φ ζ) (hMφ : ∀ ζ ∈ frontier Ω, φ ζ ≤ Mφ)
    (hmψ : ∀ ζ ∈ frontier Ω, mψ ≤ ψ ζ) (hMψ : ∀ ζ ∈ frontier Ω, ψ ζ ≤ Mψ)
    (hdist : ∀ ζ ∈ frontier Ω, |φ ζ - ψ ζ| ≤ δ) {z : SpaceTime N} (hz : z ∈ Ω) :
    |upperPerronSolution Ω φ z - upperPerronSolution Ω ψ z| ≤ δ := by
  have h1 : upperPerronSolution Ω φ z ≤ upperPerronSolution Ω ψ z + δ := by
    have hadd := upperPerronSolution_add_le hN hΩ hb hmψ hMψ
      (fun _ _ ↦ le_refl δ) (fun _ _ ↦ le_refl δ) hz
    have hconst : upperPerronSolution Ω (fun _ ↦ δ) z ≤ δ :=
      (upperPerronSolution_bounds_of_bounds hN hΩ hb
        (fun _ _ ↦ le_refl δ) (fun _ _ ↦ le_refl δ) z hz).2.2
    have hle_φ : upperPerronSolution Ω φ z ≤ upperPerronSolution Ω (ψ + fun _ ↦ δ) z := by
      have hne : Nonempty (upperPerronClass Ω (ψ + fun _ ↦ δ)) :=
        ⟨⟨fun _ ↦ Mψ + δ, const_mem_upperPerronClass hN Ω (Mψ + δ) fun ζ hζ ↦
          by simp only [Pi.add_apply]; linarith [hMψ ζ hζ]⟩⟩
      rw [upperPerronSolution_apply Ω (ψ + fun _ ↦ δ) z]
      refine @le_ciInf ℝ _ _ hne _ _ fun ⟨u, hu⟩ ↦ ?_
      have hu_mem : u ∈ upperPerronClass Ω φ := by
        obtain ⟨hu_super, hu_bdd, hu_bdry⟩ := mem_upperPerronClass_iff.mp hu
        refine ⟨hu_super, hu_bdd, fun ζ hζ ε hε ↦ ?_⟩
        obtain ⟨U, hU, hU_bound⟩ := hu_bdry ζ hζ ε hε
        refine ⟨U, hU, fun w hw ↦ ?_⟩
        have h_u := hU_bound w hw
        have h_d := (abs_le.mp (hdist ζ hζ)).2
        simp only [Pi.add_apply] at h_u
        linarith
      rw [upperPerronSolution_apply]
      exact ciInf_le (bddBelow_upperPerronClass_apply hN hΩ hb hmφ hz) ⟨u, hu_mem⟩
    linarith
  have h2 : upperPerronSolution Ω ψ z ≤ upperPerronSolution Ω φ z + δ := by
    have hadd := upperPerronSolution_add_le hN hΩ hb hmφ hMφ
      (fun _ _ ↦ le_refl δ) (fun _ _ ↦ le_refl δ) hz
    have hconst : upperPerronSolution Ω (fun _ ↦ δ) z ≤ δ :=
      (upperPerronSolution_bounds_of_bounds hN hΩ hb
        (fun _ _ ↦ le_refl δ) (fun _ _ ↦ le_refl δ) z hz).2.2
    have hle_ψ : upperPerronSolution Ω ψ z ≤ upperPerronSolution Ω (φ + fun _ ↦ δ) z := by
      have hne : Nonempty (upperPerronClass Ω (φ + fun _ ↦ δ)) :=
        ⟨⟨fun _ ↦ Mφ + δ, const_mem_upperPerronClass hN Ω (Mφ + δ) fun ζ hζ ↦
          by simp only [Pi.add_apply]; linarith [hMφ ζ hζ]⟩⟩
      rw [upperPerronSolution_apply Ω (φ + fun _ ↦ δ) z]
      refine @le_ciInf ℝ _ _ hne _ _ fun ⟨u, hu⟩ ↦ ?_
      have hu_mem : u ∈ upperPerronClass Ω ψ := by
        obtain ⟨hu_super, hu_bdd, hu_bdry⟩ := mem_upperPerronClass_iff.mp hu
        refine ⟨hu_super, hu_bdd, fun ζ hζ ε hε ↦ ?_⟩
        obtain ⟨U, hU, hU_bound⟩ := hu_bdry ζ hζ ε hε
        refine ⟨U, hU, fun w hw ↦ ?_⟩
        have h_u := hU_bound w hw
        have h_d := (abs_le.mp (hdist ζ hζ)).1
        simp only [Pi.add_apply] at h_u
        linarith
      rw [upperPerronSolution_apply]
      exact ciInf_le (bddBelow_upperPerronClass_apply hN hΩ hb hmψ hz) ⟨u, hu_mem⟩
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Theorem `A2.3 (ii)`** (`arXiv:2106.10475v1`, Appendix B, line 442): for every continuous
boundary datum $\varphi \in C(\partial\Omega, \mathbb{R})$ on a bounded open set
$\Omega \subseteq \mathbb{R}^{N+1}$ ($N \ge 1$), the upper and lower caloric Perron solutions
coincide throughout $\Omega$: $\overline{H}_\varphi^\Omega = \underline{H}_\varphi^\Omega$. -/
theorem upperPerronSolution_eqOn_lowerPerronSolution {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {φ : SpaceTime N → ℝ} (hφ : ContinuousOn φ (frontier Ω)) :
    Set.EqOn (upperPerronSolution Ω φ) (lowerPerronSolution Ω φ) Ω := by
  intro z hz
  have hΩ_ne : Ω.Nonempty := ⟨z, hz⟩
  have hfr_ne : (frontier Ω).Nonempty := nonempty_frontier_of_isOpen_isBounded hΩ hb hΩ_ne
  have hfr_cpt : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨ζ_min, _, hmin⟩ := hfr_cpt.exists_isMinOn hfr_ne hφ
  obtain ⟨ζ_max, _, hmax⟩ := hfr_cpt.exists_isMaxOn hfr_ne hφ
  have hmφ : ∀ ζ ∈ frontier Ω, φ ζ_min ≤ φ ζ := fun ζ hζ ↦ isMinOn_iff.mp hmin ζ hζ
  have hMφ : ∀ ζ ∈ frontier Ω, φ ζ ≤ φ ζ_max := fun ζ hζ ↦ isMaxOn_iff.mp hmax ζ hζ
  have hle : upperPerronSolution Ω φ z ≤ lowerPerronSolution Ω φ z := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨p, hp⟩ :=
      exists_mvPoly_near_of_continuousOn_frontier hb hfr_ne hφ (by positivity : (0 : ℝ) < ε / 3)
    have hp_cont : ContinuousOn (polyEvalSpaceTime p) (frontier Ω) :=
      (continuous_polyEvalSpaceTime p).continuousOn
    obtain ⟨w_min, _, hw_min⟩ := hfr_cpt.exists_isMinOn hfr_ne hp_cont
    obtain ⟨w_max, _, hw_max⟩ := hfr_cpt.exists_isMaxOn hfr_ne hp_cont
    have hmp : ∀ ζ ∈ frontier Ω, polyEvalSpaceTime p w_min ≤ polyEvalSpaceTime p ζ :=
      fun ζ hζ ↦ isMinOn_iff.mp hw_min ζ hζ
    have hMp : ∀ ζ ∈ frontier Ω, polyEvalSpaceTime p ζ ≤ polyEvalSpaceTime p w_max :=
      fun ζ hζ ↦ isMaxOn_iff.mp hw_max ζ hζ
    have hdist_pos : ∀ ζ ∈ frontier Ω, |φ ζ - polyEvalSpaceTime p ζ| ≤ ε / 3 := fun ζ hζ ↦ by
      rw [abs_sub_comm]
      exact (hp ζ hζ).le
    have hdist_neg : ∀ ζ ∈ frontier Ω, |(-φ) ζ - (-polyEvalSpaceTime p) ζ| ≤ ε / 3 := by
      intro ζ hζ
      have heq : |(-φ) ζ - (-polyEvalSpaceTime p) ζ| = |φ ζ - polyEvalSpaceTime p ζ| := by
        simp only [Pi.neg_apply]
        rw [show -φ ζ - -polyEvalSpaceTime p ζ = -(φ ζ - polyEvalSpaceTime p ζ) by ring, abs_neg]
      rw [heq]
      exact hdist_pos ζ hζ
    have hup := upperPerronSolution_abs_sub_le hN hΩ hb hmφ hMφ hmp hMp hdist_pos hz
    have hlo := upperPerronSolution_abs_sub_le hN hΩ hb
      (fun ζ hζ ↦ neg_le_neg (hMφ ζ hζ)) (fun ζ hζ ↦ neg_le_neg (hmφ ζ hζ))
      (fun ζ hζ ↦ neg_le_neg (hMp ζ hζ)) (fun ζ hζ ↦ neg_le_neg (hmp ζ hζ))
      hdist_neg hz
    have hp_eq := upperPerronSolution_eq_lowerPerronSolution_mvPoly hN hΩ hb p z hz
    rw [lowerPerronSolution_apply] at hp_eq ⊢
    change |upperPerronSolution Ω (-φ) z - upperPerronSolution Ω (-polyEvalSpaceTime p) z| ≤
        ε / 3 at hlo
    linarith [(abs_le.mp hup).2, (abs_le.mp hlo).2]
  have hge := (upperPerronSolution_bounds_of_bounds hN hΩ hb hmφ hMφ z hz).2.1
  exact le_antisymm hle hge

/-- **Caloric Perron–Wiener Theorem** (`arXiv:2106.10475v1`, Appendix B, Theorem `A2.3`, lines
437–446): for every continuous boundary datum $\varphi \in C(\partial\Omega, \mathbb{R})$ on
a bounded open set $\Omega \subseteq \mathbb{R}^{N+1}$ ($N \ge 1$),
$\overline{H}_\varphi^\Omega$ and $\underline{H}_\varphi^\Omega$ are caloric on $\Omega$ and
coincide throughout $\Omega$. -/
theorem perronSolution_spec {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {φ : SpaceTime N → ℝ} (hφ : ContinuousOn φ (frontier Ω)) :
    IsCaloricOn (upperPerronSolution Ω φ) Ω ∧
    IsCaloricOn (lowerPerronSolution Ω φ) Ω ∧
    Set.EqOn (upperPerronSolution Ω φ) (lowerPerronSolution Ω φ) Ω :=
  ⟨isCaloricOn_upperPerronSolution hN hΩ hb hφ,
   isCaloricOn_lowerPerronSolution hN hΩ hb hφ,
   upperPerronSolution_eqOn_lowerPerronSolution hN hΩ hb hφ⟩

end Papers.arxiv_2106_10475

end
