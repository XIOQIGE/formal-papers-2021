module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyungjun Choi, Seung-Yeal Ha, Hansol Park,
   "Emergent behaviors of discrete Lohe aggregation flows", arXiv:2110.12366 (v3),
   https://arxiv.org/abs/2110.12366. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import Papers.arxiv_2110_12366.GradientFlow
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Semialgebraic Kurdyka–Łojasiewicz Convergence on `\mathbb{S}^{d-1}` (Proposition 2.8(ii))

Formalizes the abstract semialgebraic Kurdyka–Łojasiewicz gradient-flow convergence principle
`tendsto_of_semialgebraic_kl_flow` and Proposition 2.8(ii) of
`arXiv:2110.12366v3`: full-trajectory convergence of `e^{-t \Omega} x_i(t)` on
`(\mathbb{S}^{d-1})^N` as `t \to \infty` for arbitrary initial configurations, proved under
standard Lean axioms.

## Main declarations

- `coordDual`, `coordDual_apply`, `tendsto_of_semialgebraic_kl_flow`.
- Proposition 2.8(ii): `tendsto_homog_continuousLoheSphereSol`,
  `tendsto_exp_neg_smul_continuousLoheSphereSol`.

## Source correspondence

Corresponds to Section 2.2 of `main.tex` (`arXiv:2110.12366v3`):
- Proposition 2.8(ii) (`\label{P2.5}`, lines 374–385).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_12366

open Filter Set Topology VariationalAnalysis
open scoped Matrix

/-! ### Abstract Semialgebraic KL Gradient-Flow Convergence Principle -/

section AbstractSemialgebraicKL

/-- Dual linear functional on `Fin n → ℝ` represented by a Euclidean vector `v`. -/
noncomputable def coordDual {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i

theorem coordDual_def {n : ℕ} (v : Fin n → ℝ) :
    coordDual v =
      ∑ i : Fin n, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i := by rfl

@[simp]
theorem coordDual_apply {n : ℕ} (v y : Fin n → ℝ) :
    coordDual v y = ∑ i : Fin n, v i * y i := by
  simp [coordDual_def, smul_eq_mul]

private lemma norm_coordDual_le_sqrt_mul {n : ℕ} (v : Fin n → ℝ) :
    ‖coordDual v‖ ≤ √(n : ℝ) * √(∑ i : Fin n, (v i) ^ 2) := by
  have hbound : ‖coordDual v‖ ≤ ∑ i : Fin n, |v i| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      fun y ↦ ?_
    rw [coordDual_apply, Real.norm_eq_abs, Finset.sum_mul]
    calc |∑ i : Fin n, v i * y i|
        ≤ ∑ i : Fin n, |v i * y i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |v i| * |y i| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ i : Fin n, |v i| * ‖y‖ := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ norm_le_pi_norm y i) (abs_nonneg _)
  have hcs : (∑ i : Fin n, |v i|) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (v i) ^ 2 := by
    simpa [sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ ↦ (1 : ℝ))
        (fun i ↦ |v i|)
  refine hbound.trans ?_
  rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
  exact Real.le_sqrt_of_sq_le hcs

private lemma pi_norm_le_sqrt_sum_sq {n : ℕ} (v : Fin n → ℝ) :
    ‖v‖ ≤ √(∑ i : Fin n, (v i) ^ 2) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦ ?_
  rw [Real.norm_eq_abs]
  exact Real.le_sqrt_of_sq_le
    (by simpa [sq_abs] using Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i))

private lemma hasDerivAt_const_sub_of_pos {g : ℝ → ℝ} {a c : ℝ} {ψ : ℝ → ℝ} {η t : ℝ}
    (hψ : TauCeti.IsDesingularizingOn η ψ) (hg_d : HasDerivAt g (-a) t)
    (hmem : g t - c ∈ Ioo 0 η) :
    HasDerivAt (fun s ↦ ψ (g s - c)) (deriv ψ (g t - c) * (-a)) t :=
  (hψ.differentiableAt hmem).hasDerivAt.comp t (hg_d.sub_const c)

/-- General semialgebraic Kurdyka–Łojasiewicz convergence criterion for bounded gradient-like flows
on a closed semialgebraic manifold `M ⊆ ℝⁿ`. -/
theorem tendsto_of_semialgebraic_kl_flow {n : ℕ}
    {M : Set (Fin n → ℝ)} (hM_closed : IsClosed M) (hM_sa : TauCeti.IsSemialgebraic M)
    {R : ℝ} (hM_bdd : M ⊆ Metric.closedBall 0 R)
    (P : MvPolynomial (Fin n) ℝ)
    {u : ℝ → Fin n → ℝ} (hu_cont : ContinuousOn u (Ici 0))
    (hu_mem : ∀ t ≥ 0, u t ∈ M)
    {u' : ℝ → Fin n → ℝ} (hu_deriv : ∀ t > 0, HasDerivAt u (u' t) t)
    (hV_deriv : ∀ t > 0, HasDerivAt (fun s ↦ MvPolynomial.eval (u s) P)
      (-∑ i : Fin n, (u' t i) ^ 2) t)
    {g' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ}
    (hg_fderiv : ∀ x, HasFDerivAt (fun y ↦ MvPolynomial.eval y P) (g' x) x)
    (hnormal : ∀ t > 0, coordDual (-u' t) - g' (u t) ∈ frechetNormalCone M (u t)) :
    ∃ L : Fin n → ℝ, Tendsto u atTop (𝓝 L) := by
  let V : (Fin n → ℝ) → ℝ := fun x ↦ MvPolynomial.eval x P
  let φ : (Fin n → ℝ) → EReal := fun x ↦ charIndicator M x + (V x : EReal)
  have hV_cont : Continuous V := MvPolynomial.continuous_eval P
  have hV_anti : AntitoneOn (V ∘ u) (Ici 0) :=
    antitoneOn_Ici_of_hasDerivAt_nonpos (hV_cont.comp_continuousOn hu_cont) fun t ht ↦
      ⟨_, hV_deriv t ht, neg_nonpos.2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩
  obtain ⟨c_low, hc_low⟩ :=
    ((isCompact_closedBall (0 : Fin n → ℝ) R).image hV_cont).bddBelow
  have hV_anti_atTop : Antitone (fun t : ℝ ↦ V (u (max t 0))) := fun a b hab ↦
    hV_anti (le_max_right _ _) (le_max_right _ _) (max_le_max hab le_rfl)
  have hV_bdd : BddBelow (range fun t : ℝ ↦ V (u (max t 0))) :=
    ⟨c_low, by
      rintro _ ⟨t, rfl⟩
      exact hc_low ⟨u (max t 0), hM_bdd (hu_mem _ (le_max_right _ _)), rfl⟩⟩
  let c_star : ℝ := ⨅ t : ℝ, V (u (max t 0))
  have hV_lim : Tendsto (fun t ↦ V (u t)) atTop (𝓝 c_star) :=
    (tendsto_atTop_ciInf hV_anti_atTop hV_bdd).congr'
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ by simp [max_eq_left ht])
  have hV_ge : ∀ t ≥ 0, c_star ≤ V (u t) := fun t ht ↦ by
    simpa [max_eq_left ht] using ciInf_le hV_bdd t
  let Ω : Set (Fin n → ℝ) := {z ∈ Metric.closedBall 0 R | MapClusterPt z atTop u}
  have hΩ_ne : Ω.Nonempty :=
    (isCompact_closedBall 0 R).exists_mapClusterPt_of_frequently
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hM_bdd (hu_mem t ht)).frequently
  have hΩ_closed : IsClosed Ω := by
    have heq : Ω = Metric.closedBall (0 : Fin n → ℝ) R ∩
        ⋂ (N : ℕ), closure (u '' Ici (N : ℝ)) := by
      ext z
      simp only [Ω, mem_sep_iff, mem_inter_iff, mem_iInter,
        mapClusterPt_atTop_iff_forall_mem_closure]
      refine and_congr_right' ⟨fun hz N ↦ hz (N : ℝ), fun hz r ↦ ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_ge r
      exact closure_mono (image_mono (Ici_subset_Ici.2 hN)) (hz N)
    rw [heq]
    exact Metric.isClosed_closedBall.inter (isClosed_iInter fun _ ↦ isClosed_closure)
  have hΩ_comp : IsCompact Ω :=
    (isCompact_closedBall (0 : Fin n → ℝ) R).of_isClosed_subset hΩ_closed (fun _ hz ↦ hz.1)
  have hΩ_mem : ∀ z ∈ Ω, z ∈ M := fun z hz ↦
    hM_closed.mem_of_mapClusterPt hz.2 ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hu_mem t ht)
  have hΩ_val : ∀ z ∈ Ω, V z = c_star := fun z hz ↦ by
    have hclus : MapClusterPt (V z) atTop (fun t ↦ V (u t)) :=
      hz.2.continuousAt_comp hV_cont.continuousAt
    exact eq_of_nhds_neBot (hclus.clusterPt.mono hV_lim)
  have hφ_sa : IsSemialgebraicEReal φ :=
    isSemialgebraicEReal_add (isSemialgebraicEReal_charIndicator hM_sa)
      (isSemialgebraicEReal_mvPolynomial P)
  have hΩ_const : ∀ z ∈ Ω, φ z = (c_star : EReal) := fun z hz ↦ by
    simp [φ, charIndicator_of_mem (hΩ_mem z hz), hΩ_val z hz]
  have hΩ_kl : ∀ z ∈ Ω, HasLocalSubdiffKLAt φ z := fun z hz ↦
    hasLocalSubdiffKLAt_of_isSemialgebraicEReal hφ_sa (by simp [hΩ_const z hz])
  obtain ⟨ε, hε_pos, η, ψ, hψ_des, hkl⟩ :=
    exists_uniform_subdiffKL_of_isCompact hΩ_comp hΩ_ne hΩ_const hΩ_kl
  have hev_dist : ∀ᶠ t in atTop, Metric.infDist (u t) Ω < ε := by
    by_contra hnot
    have hfreq : ∃ᶠ t in atTop, ε ≤ Metric.infDist (u t) Ω := by
      simpa only [not_eventually, not_lt] using hnot
    have h_all : ∀ k : ℕ, ∃ t ≥ max (k : ℝ) 0, ε ≤ Metric.infDist (u t) Ω := fun k ↦
      (hfreq.and_eventually (eventually_ge_atTop (max (k : ℝ) 0))).exists.imp fun t ht ↦
        ⟨ht.2, ht.1⟩
    choose s hs_ge hs_dist using h_all
    obtain ⟨z, hz_ball, φ_sub, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : Fin n → ℝ) R).tendsto_subseq
        fun k ↦ hM_bdd (hu_mem (s k) ((le_max_right _ _).trans (hs_ge k)))
    have hz_clus : MapClusterPt z atTop u :=
      (hφ_lim.mapClusterPt).of_comp <| tendsto_atTop_mono
        (fun k ↦ (le_max_left _ _).trans (hs_ge (φ_sub k)))
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
    have hinf_lim : Tendsto (fun k ↦ Metric.infDist (u (s (φ_sub k))) Ω) atTop (𝓝 0) := by
      rw [← Metric.infDist_zero_of_mem (show z ∈ Ω from ⟨hz_ball, hz_clus⟩)]
      exact (Metric.continuous_infDist_pt Ω).continuousAt.tendsto.comp hφ_lim
    have hge_lim : ε ≤ 0 :=
      ge_of_tendsto hinf_lim (Eventually.of_forall fun k ↦ hs_dist (φ_sub k))
    linarith
  have hev_V : ∀ᶠ t in atTop, V (u t) < c_star + η :=
    hV_lim.eventually (gt_mem_nhds (lt_add_of_pos_right c_star hψ_des.eta_pos))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((eventually_gt_atTop (0 : ℝ)).and (hev_dist.and hev_V))
  by_cases hreach : ∃ T₁ ≥ T₀, V (u T₁) = c_star
  · obtain ⟨T₁, hT₁_ge, hT₁_eq⟩ := hreach
    have hT₁_pos : 0 < T₁ := lt_of_lt_of_le (hT₀ T₀ le_rfl).1 hT₁_ge
    have hV_const : ∀ s ∈ Ici T₁, V (u s) = c_star := fun s hs ↦ le_antisymm
      (hT₁_eq ▸ hV_anti hT₁_pos.le (hT₁_pos.le.trans hs) hs)
      (hV_ge s (hT₁_pos.le.trans hs))
    have hu'_zero : ∀ s > T₁, u' s = 0 := fun s hs ↦ by
      have hhd := hV_deriv s (hT₁_pos.trans hs)
      have hev : (fun τ ↦ V (u τ)) =ᶠ[𝓝 s] fun _ ↦ c_star :=
        Filter.mem_of_superset (Ioi_mem_nhds hs) fun τ hτ ↦ hV_const τ hτ.le
      have hd0 : HasDerivAt (fun τ ↦ V (u τ)) 0 s :=
        (hasDerivAt_const s c_star).congr_of_eventuallyEq hev
      have hsum0 : (-∑ i : Fin n, (u' s i) ^ 2) = 0 := hhd.unique hd0
      rw [neg_eq_zero, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsum0
      ext i; exact sq_eq_zero_iff.1 (hsum0 i (Finset.mem_univ i))
    have hu_const : ∀ t ≥ T₁, u t = u T₁ := fun t ht ↦ by
      let w : ℝ → Fin n → ℝ := fun τ ↦ u (τ + T₁)
      have hw_cont : ContinuousOn w (Ici 0) :=
        hu_cont.comp (continuous_id.add continuous_const).continuousOn
          fun τ hτ ↦ mem_Ici.2 (add_nonneg hτ hT₁_pos.le)
      have hw_deriv : ∀ τ > 0, HasDerivAt w 0 τ := fun τ hτ ↦ by
        have h1 : HasDerivAt (fun s ↦ s + T₁) 1 τ := (hasDerivAt_id τ).add_const T₁
        have h2 := (hu_deriv (τ + T₁) (by linarith)).scomp τ h1
        have h0 : u' (τ + T₁) = 0 := hu'_zero (τ + T₁) (by linarith)
        rw [h0, smul_zero] at h2
        exact h2
      simpa [w, sub_add_cancel] using
        eq_on_Ici_of_hasDerivAt_zero hw_cont hw_deriv (sub_nonneg.2 ht)
    exact ⟨u T₁, tendsto_const_nhds.congr'
      ((eventually_ge_atTop T₁).mono fun t ht ↦ (hu_const t ht).symm)⟩
  · push Not at hreach
    have hV_gt : ∀ t ≥ T₀, c_star < V (u t) := fun t ht ↦
      lt_of_le_of_ne (hV_ge t ((hT₀ T₀ le_rfl).1.le.trans ht)) (Ne.symm (hreach t ht))
    have hkl_step : ∀ t ≥ T₀,
        1 ≤ (√(n : ℝ) + 1) * deriv ψ (V (u t) - c_star) * √(∑ i : Fin n, (u' t i) ^ 2) := by
      intro t ht
      obtain ⟨ht_pos, ht_dist, ht_lt⟩ := hT₀ t ht
      have hsub_mem : coordDual (-u' t) ∈ frechetSubdiff φ (u t) :=
        (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt (hg_fderiv (u t))).2
          ((mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone).2 (hnormal t ht_pos))
      have hφ_eq : φ (u t) = (V (u t) : EReal) := by
        simp [φ, charIndicator_of_mem (hu_mem t ht_pos.le)]
      have hkl_t := hkl (u t) ht_dist (by simp [hφ_eq]) (by simp [hφ_eq])
        (by simp [hφ_eq, hV_gt t ht, ht_lt]) _ (frechetSubdiff_subset_limitingSubdiff _ _ hsub_mem)
      rw [hφ_eq, EReal.toReal_coe] at hkl_t
      have hnorm_le : ‖coordDual (-u' t)‖ ≤ (√(n : ℝ) + 1) * √(∑ i : Fin n, (u' t i) ^ 2) :=
        (norm_coordDual_le_sqrt_mul (-u' t)).trans <| by
          simp only [Pi.neg_apply, neg_sq]
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      have hd_pos : 0 < deriv ψ (V (u t) - c_star) :=
        hψ_des.deriv_pos ⟨sub_pos.2 (hV_gt t ht), by linarith⟩
      calc 1 ≤ deriv ψ (V (u t) - c_star) * ‖coordDual (-u' t)‖ := hkl_t
        _ ≤ deriv ψ (V (u t) - c_star) *
            ((√(n : ℝ) + 1) * √(∑ i : Fin n, (u' t i) ^ 2)) :=
            mul_le_mul_of_nonneg_left hnorm_le hd_pos.le
        _ = (√(n : ℝ) + 1) * deriv ψ (V (u t) - c_star) * √(∑ i : Fin n, (u' t i) ^ 2) := by ring
    have hstep : ∀ a b : ℝ, T₀ ≤ a → a ≤ b →
        ‖u b - u a‖ ≤ (√(n : ℝ) + 1) * (ψ (V (u a) - c_star) - ψ (V (u b) - c_star)) := by
      intro a b ha hab
      have ha_pos : 0 < a := lt_of_lt_of_le (hT₀ T₀ le_rfl).1 ha
      let f : ℝ → Fin n → ℝ := fun s ↦ u s - u a
      let B : ℝ → ℝ := fun s ↦ (√(n : ℝ) + 1) * (ψ (V (u a) - c_star) - ψ (V (u s) - c_star))
      let B' : ℝ → ℝ := fun s ↦
        (√(n : ℝ) + 1) * deriv ψ (V (u s) - c_star) * ∑ i : Fin n, (u' s i) ^ 2
      have hf_cont : ContinuousOn f (Icc a b) :=
        (hu_cont.mono fun s (hs : s ∈ Icc a b) ↦ (ha_pos.le.trans hs.1)).sub continuousOn_const
      have hf_deriv : ∀ s ∈ Ico a b, HasDerivWithinAt f (u' s) (Ici s) s :=
        fun s (hs : s ∈ Ico a b) ↦
          ((hu_deriv s (ha_pos.trans_le hs.1)).sub_const (u a)).hasDerivWithinAt
      have hB_cont : ContinuousOn B (Icc a b) := by
        refine continuousOn_const.mul (continuousOn_const.sub (hψ_des.continuousOn.comp ?_ ?_))
        · exact (hV_cont.comp_continuousOn
            (hu_cont.mono fun s (hs : s ∈ Icc a b) ↦ ha_pos.le.trans hs.1)).sub continuousOn_const
        · intro s (hs : s ∈ Icc a b)
          have hsT : T₀ ≤ s := ha.trans hs.1
          exact ⟨(sub_pos.2 (hV_gt s hsT)).le, by linarith [(hT₀ s hsT).2.2]⟩
      have hB_deriv : ∀ s ∈ Ico a b, HasDerivWithinAt B (B' s) (Ici s) s :=
        fun s (hs : s ∈ Ico a b) ↦ by
          have hsT : T₀ ≤ s := ha.trans hs.1
          have hmem : V (u s) - c_star ∈ Ioo 0 η :=
            ⟨sub_pos.2 (hV_gt s hsT), by linarith [(hT₀ s hsT).2.2]⟩
          have hdψ := hasDerivAt_const_sub_of_pos hψ_des (hV_deriv s (ha_pos.trans_le hs.1)) hmem
          have hdB := (hdψ.const_sub (ψ (V (u a) - c_star))).const_mul (√(n : ℝ) + 1)
          exact hdB.hasDerivWithinAt.congr_deriv (by dsimp [B']; ring)
      have hbound : ∀ s ∈ Ico a b, ‖u' s‖ ≤ B' s := fun s (hs : s ∈ Ico a b) ↦ by
        have hkl_s := hkl_step s (ha.trans hs.1)
        have hu'_le := pi_norm_le_sqrt_sum_sq (u' s)
        have hsq_eq : √(∑ i : Fin n, (u' s i) ^ 2) * √(∑ i : Fin n, (u' s i) ^ 2) =
            ∑ i : Fin n, (u' s i) ^ 2 :=
          Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        calc ‖u' s‖
            ≤ 1 * √(∑ i : Fin n, (u' s i) ^ 2) := by rwa [one_mul]
          _ ≤ ((√(n : ℝ) + 1) * deriv ψ (V (u s) - c_star) * √(∑ i : Fin n, (u' s i) ^ 2)) *
              √(∑ i : Fin n, (u' s i) ^ 2) :=
              mul_le_mul_of_nonneg_right hkl_s (Real.sqrt_nonneg _)
          _ = B' s := by dsimp [B']; rw [mul_assoc, hsq_eq]
      exact image_norm_le_of_norm_deriv_right_le_deriv_boundary' hf_cont hf_deriv
        (by simp [f, B]) hB_cont hB_deriv hbound ⟨hab, le_rfl⟩
    have hstep_psi : ∀ a b : ℝ, T₀ ≤ a → a ≤ b →
        dist (u a) (u b) ≤ (√(n : ℝ) + 1) * ψ (V (u a) - c_star) := fun a b ha hab ↦ by
      rw [dist_comm, dist_eq_norm]
      refine (hstep a b ha hab).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hb := ha.trans hab
      have hnn : 0 ≤ ψ (V (u b) - c_star) :=
        hψ_des.nonneg ⟨(sub_pos.2 (hV_gt b hb)).le, by linarith [(hT₀ b hb).2.2]⟩
      linarith
    have hψ_lim : Tendsto (fun k : ℕ ↦ (√(n : ℝ) + 1) * ψ (V (u (T₀ + k)) - c_star))
        atTop (𝓝 0) := by
      have h0 : (√(n : ℝ) + 1) * ψ 0 = 0 := by simp [hψ_des.map_zero]
      rw [← h0]
      refine tendsto_const_nhds.mul ?_
      have hcont0 : ContinuousWithinAt ψ (Ico 0 η) 0 :=
        hψ_des.continuousOn 0 ⟨le_rfl, hψ_des.eta_pos⟩
      have harg_lim : Tendsto (fun k : ℕ ↦ V (u (T₀ + k)) - c_star) atTop (𝓝 0) := by
        have ht_lim : Tendsto (fun k : ℕ ↦ T₀ + (k : ℝ)) atTop atTop :=
          tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
        simpa using (hV_lim.comp ht_lim).sub_const c_star
      have harg_mem : ∀ k : ℕ, V (u (T₀ + k)) - c_star ∈ Ico 0 η := fun k ↦ by
        have hk : T₀ ≤ T₀ + (k : ℝ) := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        exact ⟨(sub_pos.2 (hV_gt _ hk)).le, by linarith [(hT₀ _ hk).2.2]⟩
      exact hcont0.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg_lim
        (Eventually.of_forall harg_mem))
    have hcauchy_nat : CauchySeq (fun k : ℕ ↦ u (T₀ + k)) :=
      cauchySeq_of_le_tendsto_0' _ (fun m k hmk ↦
        hstep_psi _ _ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) (by gcongr)) hψ_lim
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy_nat
    refine ⟨L, Metric.tendsto_atTop.2 fun δ hδ ↦ ?_⟩
    obtain ⟨K₁, hK₁⟩ := (hψ_lim.eventually (gt_mem_nhds (half_pos hδ))).exists
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.1 hL (δ / 2) (half_pos hδ)
    refine ⟨T₀ + (max K₁ K₂ : ℕ), fun t ht ↦ ?_⟩
    let k : ℕ := max K₁ K₂
    have h1 := hstep_psi (T₀ + k) t (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) ht
    have h2 : dist (u (T₀ + k)) L < δ / 2 := hK₂ k (le_max_right K₁ K₂)
    have hψ_anti : ψ (V (u (T₀ + k)) - c_star) ≤ ψ (V (u (T₀ + K₁)) - c_star) := by
      have hk1 : T₀ + (K₁ : ℝ) ≤ T₀ + (k : ℝ) := by gcongr; exact le_max_left K₁ K₂
      have hK1_nn : T₀ ≤ T₀ + (K₁ : ℝ) := by linarith [(Nat.cast_nonneg K₁ : (0 : ℝ) ≤ K₁)]
      have hk_nn : T₀ ≤ T₀ + (k : ℝ) := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      exact hψ_des.strictMonoOn.monotoneOn
        ⟨(sub_pos.2 (hV_gt _ hk_nn)).le, by linarith [(hT₀ _ hk_nn).2.2]⟩
        ⟨(sub_pos.2 (hV_gt _ hK1_nn)).le, by linarith [(hT₀ _ hK1_nn).2.2]⟩
        (sub_le_sub_right (hV_anti ((hT₀ T₀ le_rfl).1.le.trans hK1_nn)
          ((hT₀ T₀ le_rfl).1.le.trans hk_nn) hk1) c_star)
    have h4 : dist (u (T₀ + k)) (u t) < δ / 2 :=
      h1.trans_lt ((mul_le_mul_of_nonneg_left hψ_anti (by positivity)).trans_lt hK₁)
    calc dist (u t) L ≤ dist (u t) (u (T₀ + k)) + dist (u (T₀ + k)) L := dist_triangle _ _ _
      _ = dist (u (T₀ + k)) (u t) + dist (u (T₀ + k)) L := by rw [dist_comm (u t)]
      _ < δ / 2 + δ / 2 := add_lt_add h4 h2
      _ = δ := add_halves δ

end AbstractSemialgebraicKL

/-! ### Section 2.2: Proposition 2.8(ii) — KL on `\mathbb{S}^{d-1}` -/

section SphereKLConvergence

variable {N d : ℕ}

private noncomputable def sphereConfigEquiv (N d : ℕ) :
    (Fin N → EuclideanSpace ℝ (Fin d)) ≃L[ℝ] (Fin (N * d) → ℝ) where
  toFun x k := x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun y i := (EuclideanSpace.equiv (Fin d) ℝ).symm (fun a ↦ y (finProdFinEquiv (i, a)))
  left_inv x := by ext i a; simp
  right_inv y := by
    ext k
    change y (finProdFinEquiv (finProdFinEquiv.symm k)) = y k
    rw [finProdFinEquiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun k ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) (finProdFinEquiv.symm k).2).comp
      (continuous_apply (finProdFinEquiv.symm k).1)
  continuous_invFun := continuous_pi fun i ↦
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
      (continuous_pi fun a ↦ continuous_apply (finProdFinEquiv (i, a)))

private lemma sphereConfigEquiv_apply (N d : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (k : Fin (N * d)) :
    sphereConfigEquiv N d x k = x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

private lemma sphereConfigEquiv_symm_apply (N d : ℕ) (y : Fin (N * d) → ℝ)
    (i : Fin N) (a : Fin d) :
    (sphereConfigEquiv N d).symm y i a = y (finProdFinEquiv (i, a)) := rfl

private lemma sum_sq_sphereConfigEquiv (N d : ℕ) (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin (N * d), (sphereConfigEquiv N d v k) ^ 2 = ∑ i : Fin N, ‖v i‖ ^ 2 := by
  rw [← finProdFinEquiv.sum_comp]
  simp only [sphereConfigEquiv_apply, finProdFinEquiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

private lemma sum_mul_sphereConfigEquiv (N d : ℕ) (u v : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin (N * d), sphereConfigEquiv N d u k * sphereConfigEquiv N d v k =
      ∑ i : Fin N, inner ℝ (u i) (v i) := by
  rw [← finProdFinEquiv.sum_comp]
  simp only [sphereConfigEquiv_apply, finProdFinEquiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [PiLp.inner_apply, mul_comm]

/-- **Proposition 2.8(ii)** (`\label{P2.5}`, zero-skew convergence on `\mathbb{S}^{d-1}`): any
unit-sphere solution `x` to `(B-6)` (`\Omega_i = 0`) converges as `t \to \infty` for arbitrary `κ`
and initial data `x(0) \in (\mathbb{S}^{d-1})^N`. -/
theorem tendsto_homog_continuousLoheSphereSol {κ : ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsContinuousLoheSphereSol (fun _ ↦ 0) κ x) (hx₀ : ∀ i, ‖x i 0‖ = 1) :
    ∀ i : Fin N, ∃ x_inf : EuclideanSpace ℝ (Fin d), Tendsto (x i) atTop (𝓝 x_inf) := by
  by_cases hN0 : N = 0
  · subst hN0; intro i; exact Fin.elim0 i
  have : NeZero N := ⟨hN0⟩
  by_cases hκ0 : κ = 0
  · subst hκ0
    obtain ⟨hx_cont, hx_deriv⟩ := isContinuousLoheSphereSol_iff.1 hx
    intro i
    have hconst : ∀ t ≥ (0 : ℝ), x i t = x i 0 := fun t ht ↦
      eq_on_Ici_of_hasDerivAt_zero (hx_cont i) (fun s hs ↦ by simpa using hx_deriv i s hs) ht
    exact ⟨x i 0, tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      (hconst t ht).symm)⟩
  let e := sphereConfigEquiv N d
  let u : ℝ → Fin (N * d) → ℝ := fun t ↦ e (fun i ↦ x i t)
  let u' : ℝ → Fin (N * d) → ℝ := fun t ↦
    e (fun i ↦ κ • sphereTangentProj (x i t) (sphereMean (fun k ↦ x k t)))
  let M : Set (Fin (N * d) → ℝ) :=
    ⋂ i : Fin N, {z : Fin (N * d) → ℝ |
      MvPolynomial.eval z (∑ a : Fin d, MvPolynomial.X (finProdFinEquiv (i, a)) ^ 2 - 1) = 0}
  have hM_eq : ∀ z : Fin (N * d) → ℝ, z ∈ M ↔ ∀ i : Fin N, ‖e.symm z i‖ = 1 := fun z ↦ by
    simp only [M, mem_iInter, mem_ofPred_eq, map_sub, map_sum, map_pow, MvPolynomial.eval_X,
      map_one, sub_eq_zero]
    refine forall_congr' fun i ↦ ?_
    have hsq : ∑ a : Fin d, z (finProdFinEquiv (i, a)) ^ 2 = ‖e.symm z i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [sphereConfigEquiv_symm_apply, Real.norm_eq_abs, sq_abs]
    rw [hsq]
    exact ⟨fun h ↦ (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h, one_pow]),
      fun h ↦ by rw [h, one_pow]⟩
  have hM_closed : IsClosed M :=
    isClosed_iInter fun i ↦ isClosed_singleton.preimage (MvPolynomial.continuous_eval _)
  have hM_sa : TauCeti.IsSemialgebraic M :=
    TauCeti.IsSemialgebraic.iInter fun i ↦ TauCeti.isSemialgebraic_eval_eq_zero _
  have hM_bdd : M ⊆ Metric.closedBall 0 1 := by
    intro z hz
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    have hnorm := (hM_eq z).1 hz (finProdFinEquiv.symm k).1
    have hk : |z k| ≤ ‖e.symm z (finProdFinEquiv.symm k).1‖ := by
      have h1 := PiLp.norm_apply_le (e.symm z (finProdFinEquiv.symm k).1)
        (finProdFinEquiv.symm k).2
      rw [Real.norm_eq_abs, sphereConfigEquiv_symm_apply, finProdFinEquiv.apply_symm_apply] at h1
      exact h1
    simpa [Real.norm_eq_abs] using hk.trans hnorm.le
  let P : MvPolynomial (Fin (N * d)) ℝ :=
    -(MvPolynomial.C (κ / (2 * (N : ℝ)))) *
      ∑ i : Fin N, ∑ j : Fin N, ∑ a : Fin d,
        MvPolynomial.X (finProdFinEquiv (i, a)) * MvPolynomial.X (finProdFinEquiv (j, a))
  have hP_eval : ∀ z : Fin (N * d) → ℝ, MvPolynomial.eval z P = spherePotential κ (e.symm z) := by
    intro z
    rw [spherePotential_eq_sum]
    simp only [P, map_mul, map_neg, MvPolynomial.eval_C, map_sum, MvPolynomial.eval_X]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rfl
  obtain ⟨hx_cont, hx_deriv⟩ := isContinuousLoheSphereSol_iff.1 hx
  have hu_cont : ContinuousOn u (Ici 0) :=
    e.continuous.comp_continuousOn (continuousOn_pi.2 hx_cont)
  have hu_mem : ∀ t ≥ (0 : ℝ), u t ∈ M := fun t ht ↦
    (hM_eq (u t)).2 fun i ↦ by
      simpa [u, e] using hx.norm_eq_one (fun _ ↦ by simp) hx₀ i ht
  have hu_deriv : ∀ t > (0 : ℝ), HasDerivAt u (u' t) t := fun t ht ↦ by
    have hpi : HasDerivAt (fun s i ↦ x i s)
        (fun i ↦ κ • sphereTangentProj (x i t) (sphereMean (fun k ↦ x k t))) t :=
      hasDerivAt_pi.2 fun i ↦ by simpa using hx_deriv i t ht
    exact e.hasFDerivAt.comp_hasDerivAt t hpi
  have hV_deriv : ∀ t > (0 : ℝ), HasDerivAt (fun s ↦ MvPolynomial.eval (u s) P)
      (-∑ k : Fin (N * d), (u' t k) ^ 2) t := fun t ht ↦ by
    have heq1 : (fun s ↦ MvPolynomial.eval (u s) P) =
        fun s ↦ spherePotential κ (fun i ↦ x i s) :=
      funext fun s ↦ by simpa [u, e] using hP_eval (u s)
    rw [heq1, sum_sq_sphereConfigEquiv N d _]
    exact hasDerivAt_spherePotential_along_sol hx hx₀ ht
  let g' : (Fin (N * d) → ℝ) → (Fin (N * d) → ℝ) →L[ℝ] ℝ :=
    fun z ↦ (spherePotentialGradCLM κ (e.symm z)).comp (e.symm : (Fin (N * d) → ℝ) →L[ℝ] _)
  have hg_fderiv : ∀ z, HasFDerivAt (fun y ↦ MvPolynomial.eval y P) (g' z) z := fun z ↦ by
    rw [show (fun y ↦ MvPolynomial.eval y P) = spherePotential κ ∘ e.symm from funext hP_eval]
    exact (hasFDerivAt_spherePotential κ (e.symm z)).comp z e.symm.hasFDerivAt
  have hnormal : ∀ t > (0 : ℝ), coordDual (-u' t) - g' (u t) ∈ frechetNormalCone M (u t) := by
    intro t ht
    rw [mem_frechetNormalCone_iff_exists_pos]
    refine ⟨hu_mem t ht.le, fun ε hε ↦ ?_⟩
    let c : Fin N → ℝ := fun i ↦ κ * inner ℝ (x i t) (sphereMean (fun k ↦ x k t))
    let C : ℝ := (∑ i : Fin N, |c i|) * (d : ℝ) + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨(2 * ε) / C, div_pos (by positivity) hC_pos, fun y hyM hy_dist ↦ ?_⟩
    have hy_norm : ∀ i : Fin N, ‖e.symm y i‖ = 1 := (hM_eq y).1 hyM
    have hx_norm : ∀ i : Fin N, ‖x i t‖ = 1 :=
      fun i ↦ hx.norm_eq_one (fun _ ↦ by simp) hx₀ i ht.le
    have hdiff_val : (coordDual (-u' t) - g' (u t)) (y - u t) =
        ∑ i : Fin N, c i * inner ℝ (x i t) (e.symm y i - x i t) := by
      have hu'_eq : ∑ k : Fin (N * d), u' t k * (y k - u t k) =
          ∑ i : Fin N, inner ℝ (κ • sphereTangentProj (x i t) (sphereMean (fun k ↦ x k t)))
            (e.symm y i - x i t) := by
        have hy_sub : (fun k ↦ y k - u t k) = e (fun i ↦ e.symm y i - x i t) := by
          ext k
          change y k - e (fun i ↦ x i t) k =
            (e.symm y (finProdFinEquiv.symm k).1 - x (finProdFinEquiv.symm k).1 t)
              (finProdFinEquiv.symm k).2
          rw [PiLp.sub_apply, sphereConfigEquiv_symm_apply, finProdFinEquiv.apply_symm_apply]; rfl
        calc ∑ k : Fin (N * d), u' t k * (y k - u t k)
            = ∑ k : Fin (N * d),
                e (fun i ↦ κ • sphereTangentProj (x i t) (sphereMean (fun k ↦ x k t))) k *
                  e (fun i ↦ e.symm y i - x i t) k :=
                Finset.sum_congr rfl fun k _ ↦ by rw [congrFun hy_sub k]
          _ = _ := sum_mul_sphereConfigEquiv N d _ _
      rw [sub_apply, coordDual_apply, show g' (u t) (y - u t) =
          spherePotentialGradCLM κ (fun i ↦ x i t) (fun i ↦ e.symm y i - x i t) from by
        change spherePotentialGradCLM κ (e.symm (u t)) (e.symm (y - u t)) = _
        rw [show e.symm (u t) = fun i ↦ x i t from e.symm_apply_apply _,
          show e.symm (y - u t) = fun i ↦ e.symm y i - x i t from
            funext fun i ↦ by simp [u]],
        spherePotentialGradCLM_apply,
        show (∑ k : Fin (N * d), (-u' t) k * (y - u t) k) = -∑ k, u' t k * (y k - u t k) by
          simp_rw [Pi.neg_apply, Pi.sub_apply, neg_mul, Finset.sum_neg_distrib],
        hu'_eq]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sphereTangentProj_def, smul_sub, inner_sub_left]
      simp only [inner_smul_left, RCLike.conj_to_real]
      dsimp [c]; ring
    have hquad : ∀ i : Fin N,
        2 * inner ℝ (x i t) (e.symm y i - x i t) = -‖e.symm y i - x i t‖ ^ 2 := fun i ↦ by
      have h1 : ‖e.symm y i‖ ^ 2 = ‖x i t‖ ^ 2 := by rw [hy_norm i, hx_norm i]
      have h2 : e.symm y i = x i t + (e.symm y i - x i t) := by abel
      conv_lhs at h1 => rw [h2, norm_add_sq_real]
      linarith
    have hnorm_coord : ∀ i : Fin N, ‖e.symm y i - x i t‖ ^ 2 ≤ (d : ℝ) * ‖y - u t‖ ^ 2 := by
      intro i
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ a : Fin d, ‖(e.symm y i - x i t) a‖ ^ 2
          ≤ ∑ _a : Fin d, ‖y - u t‖ ^ 2 := Finset.sum_le_sum fun a _ ↦ by
              have hcomp : |(y - u t) (finProdFinEquiv (i, a))| ≤ ‖y - u t‖ := by
                simpa [Real.norm_eq_abs] using norm_le_pi_norm (y - u t) (finProdFinEquiv (i, a))
              have hca : ‖(e.symm y i - x i t) a‖ = |(y - u t) (finProdFinEquiv (i, a))| := by
                change |(e.symm y i - x i t) a| = _
                rw [PiLp.sub_apply, sphereConfigEquiv_symm_apply, Pi.sub_apply,
                  show u t (finProdFinEquiv (i, a)) = x i t a from by
                    simp [u, e, sphereConfigEquiv_apply]]
              rw [hca]; exact pow_le_pow_left₀ (abs_nonneg _) hcomp 2
        _ = (d : ℝ) * ‖y - u t‖ ^ 2 := by simp
    have hsum_le : (coordDual (-u' t) - g' (u t)) (y - u t) ≤ (C / 2) * ‖y - u t‖ ^ 2 := by
      rw [hdiff_val]
      calc ∑ i : Fin N, c i * inner ℝ (x i t) (e.symm y i - x i t)
          ≤ ∑ i : Fin N, |c i * inner ℝ (x i t) (e.symm y i - x i t)| :=
            Finset.sum_le_sum fun i _ ↦ le_abs_self _
        _ = ∑ i : Fin N, |c i| * (‖e.symm y i - x i t‖ ^ 2 / 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hi : inner ℝ (x i t) (e.symm y i - x i t) = -(‖e.symm y i - x i t‖ ^ 2 / 2) := by
              linarith [hquad i]
            rw [abs_mul, hi, abs_neg]
            congr 1; exact abs_of_nonneg (div_nonneg (sq_nonneg _) zero_le_two)
        _ ≤ ∑ i : Fin N, |c i| * ((d : ℝ) * ‖y - u t‖ ^ 2 / 2) := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (hnorm_coord i) zero_le_two) (abs_nonneg _)
        _ = ((∑ i : Fin N, |c i|) * (d : ℝ) / 2) * ‖y - u t‖ ^ 2 := by
            rw [← Finset.sum_mul]; ring
        _ ≤ (C / 2) * ‖y - u t‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ zero_le_two)
              (sq_nonneg _)
            dsimp [C]; linarith
    calc (coordDual (-u' t) - g' (u t)) (y - u t)
        ≤ (C / 2) * ‖y - u t‖ ^ 2 := hsum_le
      _ = ((C / 2) * ‖y - u t‖) * ‖y - u t‖ := by ring
      _ ≤ ε * ‖y - u t‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc (C / 2) * ‖y - u t‖ ≤ (C / 2) * (2 * ε / C) :=
                mul_le_mul_of_nonneg_left hy_dist.le (half_pos hC_pos).le
            _ = ε := by field_simp [hC_pos.ne']
  obtain ⟨L, hL⟩ :=
    tendsto_of_semialgebraic_kl_flow hM_closed hM_sa hM_bdd P hu_cont hu_mem hu_deriv hV_deriv
      hg_fderiv hnormal
  intro i
  refine ⟨e.symm L i, ?_⟩
  have hcont_i : Continuous (fun z : Fin (N * d) → ℝ ↦ e.symm z i) :=
    (continuous_apply i).comp e.symm.continuous
  have hlim : Tendsto (fun t ↦ e.symm (u t) i) atTop (𝓝 (e.symm L i)) :=
    hcont_i.continuousAt.tendsto.comp hL
  simpa [u] using hlim

/-- **Proposition 2.8(ii)** (`\label{P2.5}`, homogeneous rotating-frame convergence on
`\mathbb{S}^{d-1}`): if `x` solves `(B-5)` with identical skew-symmetric `\Omega_i = \Omega` and
initial data on `\mathbb{S}^{d-1}`, then `e^{-t \Omega} x_i(t)` converges as `t \to \infty` for
every `i`. -/
theorem tendsto_exp_neg_smul_continuousLoheSphereSol
    {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ωᵀ = -Ω) {κ : ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsContinuousLoheSphereSol (fun _ ↦ Ω) κ x) (hx₀ : ∀ i, ‖x i 0‖ = 1) :
    ∀ i : Fin N, ∃ y_inf : EuclideanSpace ℝ (Fin d),
      Tendsto (fun t ↦ Matrix.toEuclideanLin (NormedSpace.exp ((-t) • Ω)) (x i t))
        atTop (𝓝 y_inf) := by
  obtain ⟨hy_sol, hy₀, _⟩ := isContinuousLoheSphereSol_exp_neg_smul hΩ hx hx₀
  exact tendsto_homog_continuousLoheSphereSol hy_sol (fun i ↦ by rw [hy₀ i, hx₀ i])

end SphereKLConvergence

end Papers.arxiv_2110_12366
