module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Felipe Suarez, "Riemannian
   Perspective on Matrix Factorization", arXiv:2102.00937 (v1), https://arxiv.org/abs/2102.00937.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00937.AffineChartODE

/-!
# Geodesic Convexity of Principal-Angle Balls (Lemma 2 and Remark 2)

This module proves Lemma 2 and Remark 2 from Section 2.2 of Kwangjun Ahn and Felipe Suarez,
*Riemannian Perspective on Matrix Factorization* (`arXiv:2102.00937v1`), under standard Lean
axioms:

## Main declarations

1. **Geodesic convexity for $\phi \in [0, \pi / 4)$ (`Lemma 2`)**:
   `geodesicBall_isGeodesicallyConvex` shows that for any $u, p, q \in \mathrm{Gr}(m, r)$ in
   $\mathcal{N}_u(\phi)$ with $0 \le \phi < \pi / 4$, the unique shortest geodesic segment
   $t \mapsto \mathrm{shortestGeodesic}(p, q, t)$ ($t \in [0, 1]$) remains in
   $\mathcal{N}_u(\phi)$. The proof uses a homotopy reduction to a critical interior angle
   maximum on $[0, 1]$, the affine chart ODE
   $T'' = 2 T' (I_r + T^\top T)^{-1} T^\top T'$, and a second-order Rayleigh-quotient
   perturbation test at an SVD basis of $T(t_*)$ with spectral norm $< 1$.
2. **Boundary and sharpness remarks (`Remark 2`)**:
   `exists_shortestGeodesic_subset_geodesicBall_pi_div_four` shows that at $\phi = \pi / 4$,
   every pair $p, q \in \mathcal{N}_u(\pi / 4)$ admits a minimizing geodesic lying inside
   $\mathcal{N}_u(\pi / 4)$ via compact limiting of interior approximations;
   `exists_not_geodesicallyConvex_three_pi_div_eight` constructs the $\mathrm{Gr}(2, 1)$
   counterexample showing that geodesic convexity fails at $\phi = 3\pi / 8$.

## Source correspondence

- `main.tex`, lines 215–283 (Section 2.2, Lemma 2, and Remark 2).

## Formalization notes

None in the statements of Lemma 2 or Remark 2 (see `GeodesicBalls.lean` and
`README.md#formalization-notes` Item 1
regarding intermediate steps in the source proof of Lemma 2).
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2102_00937


/-! ### 3. Main Theorems: Lemma 2 and Remark 2 -/

section Lemma2AndRemark2

private lemma continuous_grassmannQuot_mk {m r : ℕ} :
    Continuous (fun X : StiefelElem m r ↦ (⟦X⟧ : GrassmannQuot m r)) :=
  continuous_quotient_mk'

private lemma tendsto_comp_triple {α β₁ β₂ β₃ γ : Type*}
    [TopologicalSpace β₁] [TopologicalSpace β₂] [TopologicalSpace β₃] [TopologicalSpace γ]
    (F : β₁ × β₂ × β₃ → γ) {f₁ : α → β₁} {f₂ : α → β₂} {f₃ : α → β₃}
    {l : Filter α} {b₁ : β₁} {b₂ : β₂} {b₃ : β₃} {D : Set (β₁ × β₂ × β₃)}
    (hF : ContinuousWithinAt F D (b₁, b₂, b₃))
    (hw : Filter.Tendsto (fun x ↦ (f₁ x, f₂ x, f₃ x)) l (nhdsWithin (b₁, b₂, b₃) D)) :
    Filter.Tendsto (fun x ↦ F (f₁ x, f₂ x, f₃ x)) l (nhds (F (b₁, b₂, b₃))) :=
  hF.tendsto.comp hw

private lemma shortestGeodesic_prod_eq {m r : ℕ}
    (z : GrassmannQuot m r × GrassmannQuot m r × ℝ)
    {a b : GrassmannQuot m r} {c : ℝ}
    (h1 : z.1 = a) (h2 : z.2.1 = b) (h3 : z.2.2 = c) :
    shortestGeodesic z.1 z.2.1 z.2.2 = shortestGeodesic a b c := by
  rw [h1, h2, h3]

private lemma continuousOn_homotopy_angle {m r : ℕ} (u : GrassmannQuot m r) (last : Fin r)
    (γ₁ γ₂ : ℝ → GrassmannQuot m r) (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hdom : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ i : Fin r, principalAngle (γ₁ s) (γ₂ s) i < Real.pi / 2) :
    ContinuousOn
      (fun st : ℝ × ℝ ↦ principalAngle u (shortestGeodesic (γ₁ st.1) (γ₂ st.1) st.2) last)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have htrip_cont : Continuous (fun st : ℝ × ℝ ↦ (γ₁ st.1, γ₂ st.1, st.2)) :=
    (hγ₁.comp continuous_fst).prodMk ((hγ₂.comp continuous_fst).prodMk continuous_snd)
  intro st hst
  have hdom_mem : ∀ x ∈ S, (γ₁ x.1, γ₂ x.1, x.2) ∈
      {z : GrassmannQuot m r × GrassmannQuot m r × ℝ |
        (∀ i : Fin r, principalAngle z.1 z.2.1 i < Real.pi / 2) ∧ z.2.2 ∈ Set.Icc 0 1} :=
    fun x hx ↦ ⟨hdom x.1 hx.1, hx.2⟩
  have hwithin : Filter.Tendsto (fun x : ℝ × ℝ ↦ (γ₁ x.1, γ₂ x.1, x.2)) (nhdsWithin st S)
      (nhdsWithin (γ₁ st.1, γ₂ st.1, st.2)
        {z : GrassmannQuot m r × GrassmannQuot m r × ℝ |
          (∀ i : Fin r, principalAngle z.1 z.2.1 i < Real.pi / 2) ∧ z.2.2 ∈ Set.Icc 0 1}) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨htrip_cont.continuousAt.continuousWithinAt,
        Filter.eventually_of_mem self_mem_nhdsWithin hdom_mem⟩
  have hshort0 := tendsto_comp_triple
    (fun z : GrassmannQuot m r × GrassmannQuot m r × ℝ ↦ shortestGeodesic z.1 z.2.1 z.2.2)
    ((continuousOn_shortestGeodesic m r) (γ₁ st.1, γ₂ st.1, st.2) (hdom_mem st hst)) hwithin
  have hshort : Filter.Tendsto
      (fun x : ℝ × ℝ ↦ shortestGeodesic (γ₁ x.1) (γ₂ x.1) x.2) (nhdsWithin st S)
      (nhds (shortestGeodesic (γ₁ st.1) (γ₂ st.1) st.2)) := by
    rw [shortestGeodesic_prod_eq (γ₁ st.1, γ₂ st.1, st.2) rfl rfl rfl] at hshort0
    exact hshort0.congr fun x ↦ shortestGeodesic_prod_eq (γ₁ x.1, γ₂ x.1, x.2) rfl rfl rfl
  exact ((continuous_principalAngle last).continuousAt.tendsto).comp
    (tendsto_const_nhds.prodMk_nhds hshort)

/-- For any $u \in \mathrm{Gr}(m, r)$ and $0 \le \phi < \pi / 4$, the principal-angle ball
$\mathcal{N}_u(\phi)$ is geodesically convex: if $p, q \in \mathcal{N}_u(\phi)$ and $t \in [0, 1]$,
then $\mathrm{shortestGeodesic}(p, q, t) \in \mathcal{N}_u(\phi)$. -/
theorem geodesicBall_isGeodesicallyConvex {m r : ℕ} (u : GrassmannQuot m r) {φ : ℝ}
    (hφ0 : 0 ≤ φ) (hφ1 : φ < Real.pi / 4) {p q : GrassmannQuot m r}
    (hp : p ∈ geodesicBall u φ) (hq : q ∈ geodesicBall u φ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    shortestGeodesic p q t ∈ geodesicBall u φ := by
  by_cases hr0 : r = 0
  · subst hr0; intro i; exact i.elim0
  have hr : 0 < r := Nat.pos_of_ne_zero hr0
  have hrm : r ≤ m := Quotient.inductionOn u StiefelElem.le_dim
  by_cases hrm_eq : r = m
  · subst hrm_eq
    intro i
    obtain ⟨X, hX⟩ := Quotient.exists_rep (shortestGeodesic p q t)
    obtain ⟨U, hU⟩ := Quotient.exists_rep u
    rw [← hX, ← hU, principalAngle_mk]
    have hX_orth : X.1 * X.1ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp
        ((Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mpr X.2)
    have hUX_orth : (X.1ᵀ * U.1)ᵀ * (X.1ᵀ * U.1) = 1 := by
      calc (X.1ᵀ * U.1)ᵀ * (X.1ᵀ * U.1) = U.1ᵀ * (X.1 * X.1ᵀ) * U.1 := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = 1 := by rw [hX_orth, Matrix.mul_one, U.2]
    have hsv1 : (X.1ᵀ * U.1).singularValue i = 1 := by
      let C := Matrix.CompactSVD.mk (X.1ᵀ * U.1) (fun _ ↦ (1 : ℝ)) (1 : Matrix (Fin r) (Fin r) ℝ)
      have hsvd : C.IsCompactSVD (X.1ᵀ * U.1) :=
        ⟨Matrix.isOrthonormalCols_iff.mpr hUX_orth, Matrix.isOrthonormalCols_one,
          fun _ ↦ zero_le_one, by simp [C, Matrix.CompactSVD.eval_def]⟩
      have hord : (C.castRank (min_self r).symm).IsOrderedThinSVD (X.1ᵀ * U.1) :=
        ⟨hsvd.castRank (min_self r).symm, fun _ _ _ ↦ le_rfl⟩
      simpa [Matrix.singularValue_def, C] using
        (hord.singularValues_eq ⟨i.1, (min_self r).symm ▸ i.2⟩).symm
    rw [hsv1, Real.arccos_one]
    exact hφ0
  have hm : r < m := lt_of_le_of_ne hrm hrm_eq
  by_contra hnot
  let last : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
  have hnot_last : φ < principalAngle u (shortestGeodesic p q t) last := by
    rwa [mem_geodesicBall_iff_last hr, not_le, principalAngle_comm] at hnot
  obtain ⟨Gp⟩ := nonempty_geodesicAlignment u p
  obtain ⟨Gq⟩ := nonempty_geodesicAlignment u q
  have hup_lt : ∀ j : Fin r, principalAngle u p j < Real.pi / 2 := fun j ↦ by
    rw [principalAngle_comm]; exact (hp j).trans_lt (by linarith)
  have huq_lt : ∀ j : Fin r, principalAngle u q j < Real.pi / 2 := fun j ↦ by
    rw [principalAngle_comm]; exact (hq j).trans_lt (by linarith)
  let γ₁ : ℝ → GrassmannQuot m r := fun s ↦ (⟦Gp.curve s⟧ : GrassmannQuot m r)
  let γ₂ : ℝ → GrassmannQuot m r := fun s ↦ (⟦Gq.curve s⟧ : GrassmannQuot m r)
  have hγ₁_eq : ∀ s : ℝ, γ₁ s = shortestGeodesic u p s := fun s ↦
    (shortestGeodesic_eq_mk_curve_of_lt_pi_div_two hup_lt Gp s).symm
  have hγ₂_eq : ∀ s : ℝ, γ₂ s = shortestGeodesic u q s := fun s ↦
    (shortestGeodesic_eq_mk_curve_of_lt_pi_div_two huq_lt Gq s).symm
  have hγ₁_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ₁ s ∈ geodesicBall u φ := fun s hs i ↦ by
    rw [principalAngle_comm (γ₁ s) u i]
    dsimp only [γ₁]
    rw [Gp.arcDist_curve_and_speed.1 s hs i]
    have hpi : principalAngle u p i ≤ φ := by rw [principalAngle_comm]; exact hp i
    nlinarith [hs.1, hs.2]
  have hγ₂_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ₂ s ∈ geodesicBall u φ := fun s hs i ↦ by
    rw [principalAngle_comm (γ₂ s) u i]
    dsimp only [γ₂]
    rw [Gq.arcDist_curve_and_speed.1 s hs i]
    have hqi : principalAngle u q i ≤ φ := by rw [principalAngle_comm]; exact hq i
    nlinarith [hs.1, hs.2]
  let g : ℝ × ℝ → ℝ := fun st ↦
    principalAngle u (shortestGeodesic (γ₁ st.1) (γ₂ st.1) st.2) last
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hg_cont : ContinuousOn g S :=
    continuousOn_homotopy_angle u last γ₁ γ₂
      (continuous_grassmannQuot_mk.comp
        (continuous_iff_continuousAt.mpr fun s ↦
          tendsto_subtype_rng.mpr (Gp.hasDerivAt_curve s).continuousAt))
      (continuous_grassmannQuot_mk.comp
        (continuous_iff_continuousAt.mpr fun s ↦
          tendsto_subtype_rng.mpr (Gq.hasDerivAt_curve s).continuousAt))
      (fun s hs ↦ (forall_principalAngle_lt_pi_div_two_of_mem_geodesicBall hφ0 hφ1
        (hγ₁_mem s hs) (hγ₂_mem s hs)).2)
  let M_sup : ℝ → ℝ := fun s ↦ sSup ((fun t' ↦ g (s, t')) '' Set.Icc 0 1)
  have hM_cont : ContinuousOn M_sup (Set.Icc 0 1) := by
    have hunif := hS_comp.uniformContinuousOn_of_continuous hg_cont
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ, hδ, hδ_prop⟩ := hunif (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun s' hs' hdist ↦ ?_⟩
    have hle_dir : ∀ a b, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → dist a b < δ →
        M_sup a ≤ M_sup b + ε / 2 := fun a b ha hb hab ↦ by
      refine csSup_le (Set.Nonempty.image _ ⟨0, le_rfl, zero_le_one⟩) ?_
      rintro _ ⟨t', ht', rfl⟩
      have hpt : dist (a, t') (b, t') < δ := by simpa [Prod.dist_eq] using hab
      have hgap := hδ_prop (a, t') ⟨ha, ht'⟩ (b, t') ⟨hb, ht'⟩ hpt
      have hmem : g (b, t') ≤ M_sup b := le_csSup
        ⟨Real.pi / 2, by rintro _ ⟨s', _, rfl⟩; exact principalAngle_le_pi_div_two _ _ _⟩
        ⟨t', ht', rfl⟩
      linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hgap)).2]
    have h1 := hle_dir s' s hs' hs hdist
    have h2 := hle_dir s s' hs hs' (dist_comm s' s ▸ hdist)
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  have hM0 : M_sup 0 = 0 := by
    have hγ0_1 : γ₁ 0 = u := (hγ₁_eq 0).trans (shortestGeodesic_zero u p)
    have hγ0_2 : γ₂ 0 = u := (hγ₂_eq 0).trans (shortestGeodesic_zero u q)
    obtain ⟨Gu⟩ := nonempty_geodesicAlignment u u
    have huu_lt : ∀ i : Fin r, principalAngle u u i < Real.pi / 2 := fun i ↦ by
      rw [principalAngle_self]; positivity
    have hconst : ∀ t' ∈ Set.Icc (0 : ℝ) 1, g (0, t') = 0 := fun t' ht' ↦ by
      dsimp only [g]
      rw [hγ0_1, hγ0_2, shortestGeodesic_eq_mk_curve_of_lt_pi_div_two huu_lt Gu t',
        Gu.arcDist_curve_and_speed.1 t' ht' last, principalAngle_self, mul_zero]
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.Nonempty.image _ ⟨0, le_rfl, zero_le_one⟩) ?_
      rintro _ ⟨t', ht', rfl⟩; dsimp only; rw [hconst t' ht']
    · exact le_csSup ⟨0, by rintro _ ⟨t', ht', rfl⟩; dsimp only; rw [hconst t' ht']⟩
        ⟨0, ⟨le_rfl, zero_le_one⟩, hconst 0 ⟨le_rfl, zero_le_one⟩⟩
  have hM1 : φ < M_sup 1 := by
    have hγ1_1 : γ₁ 1 = p := (hγ₁_eq 1).trans (shortestGeodesic_one u p)
    have hγ1_2 : γ₂ 1 = q := (hγ₂_eq 1).trans (shortestGeodesic_one u q)
    have hgt : φ < g (1, t) := by
      simpa [g, hγ1_1, hγ1_2] using hnot_last
    have hbdd : BddAbove ((fun t' ↦ g (1, t')) '' Set.Icc 0 1) := by
      refine ⟨Real.pi / 2, ?_⟩
      rintro _ ⟨t', _, rfl⟩; exact principalAngle_le_pi_div_two _ _ _
    exact hgt.trans_le (le_csSup hbdd ⟨t, ht, rfl⟩)
  let ψ : ℝ := (φ + min (M_sup 1) (Real.pi / 4)) / 2
  have hφψ : φ < ψ := by
    have hmin : φ < min (M_sup 1) (Real.pi / 4) := lt_min hM1 hφ1
    dsimp only [ψ]; linarith
  have hψ_lt : ψ < Real.pi / 4 := by
    have hmin : min (M_sup 1) (Real.pi / 4) ≤ Real.pi / 4 := min_le_right _ _
    dsimp only [ψ]; linarith
  have hψ_lt_M1 : ψ < M_sup 1 := by
    have hmin : min (M_sup 1) (Real.pi / 4) ≤ M_sup 1 := min_le_left _ _
    dsimp only [ψ]; linarith
  have hψ_mem : ψ ∈ Set.Icc (M_sup 0) (M_sup 1) := ⟨by linarith [hM0], hψ_lt_M1.le⟩
  obtain ⟨s₀, hs₀, hMs₀⟩ := intermediate_value_Icc zero_le_one hM_cont hψ_mem
  have hg_s0_cont : ContinuousOn (fun t' ↦ g (s₀, t')) (Set.Icc 0 1) :=
    fun t' ht' ↦
      (hg_cont (s₀, t') ⟨hs₀, ht'⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr
          ⟨(continuous_const.prodMk continuous_id).continuousAt.continuousWithinAt,
            Filter.eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ ⟨hs₀, hx⟩⟩)
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ hg_s0_cont
  have hgt₀ : g (s₀, t₀) = ψ := by
    have hsup : sSup ((fun t' ↦ g (s₀, t')) '' Set.Icc 0 1) = g (s₀, t₀) := by
      refine le_antisymm ?_ ?_
      · exact csSup_le (Set.Nonempty.image _ ⟨0, le_rfl, zero_le_one⟩) fun y hy ↦ by
          rcases hy with ⟨t', ht', rfl⟩; exact ht₀_max ht'
      · exact le_csSup ⟨Real.pi / 2, fun y hy ↦ by
          rcases hy with ⟨t', _, rfl⟩; exact principalAngle_le_pi_div_two _ _ _⟩ ⟨t₀, ht₀_mem, rfl⟩
    rw [← hsup]; exact hMs₀
  have ht₀_Ioo : t₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    have hne0 : t₀ ≠ 0 := fun h0 ↦ by
      have hle : g (s₀, 0) ≤ φ := by
        dsimp only [g]; rw [shortestGeodesic_zero, principalAngle_comm]
        exact hγ₁_mem s₀ hs₀ last
      linarith [h0 ▸ hgt₀]
    have hne1 : t₀ ≠ 1 := fun h1 ↦ by
      have hle : g (s₀, 1) ≤ φ := by
        dsimp only [g]; rw [shortestGeodesic_one, principalAngle_comm]
        exact hγ₂_mem s₀ hs₀ last
      linarith [h1 ▸ hgt₀]
    exact ⟨lt_of_le_of_ne ht₀_mem.1 hne0.symm, lt_of_le_of_ne ht₀_mem.2 hne1⟩
  obtain ⟨G⟩ := nonempty_geodesicAlignment (γ₁ s₀) (γ₂ s₀)
  have hlt_s0 : ∀ i : Fin r, principalAngle (γ₁ s₀) (γ₂ s₀) i < Real.pi / 2 :=
    (forall_principalAngle_lt_pi_div_two_of_mem_geodesicBall hφ0 hφ1
      (hγ₁_mem s₀ hs₀) (hγ₂_mem s₀ hs₀)).2
  have hmax_all : ∀ t' ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin r,
      principalAngle u ⟦G.curve t'⟧ i ≤ ψ := fun t' ht' i ↦ by
    have hcurve : (⟦G.curve t'⟧ : GrassmannQuot m r) = shortestGeodesic (γ₁ s₀) (γ₂ s₀) t' :=
      (shortestGeodesic_eq_mk_curve_of_lt_pi_div_two hlt_s0 G t').symm
    rw [hcurve]
    have hle_ψ : principalAngle u (shortestGeodesic (γ₁ s₀) (γ₂ s₀) t') last ≤ ψ :=
      (ht₀_max ht').trans_eq hgt₀
    exact (monotone_principalAngle u (shortestGeodesic (γ₁ s₀) (γ₂ s₀) t')
      (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt i.2) : i ≤ last)).trans hle_ψ
  have hatt_last : principalAngle u ⟦G.curve t₀⟧ last = ψ := by
    have hcurve : (⟦G.curve t₀⟧ : GrassmannQuot m r) = shortestGeodesic (γ₁ s₀) (γ₂ s₀) t₀ :=
      (shortestGeodesic_eq_mk_curve_of_lt_pi_div_two hlt_s0 G t₀).symm
    rw [hcurve]; exact hgt₀
  exact affineChart_ode_and_contradiction hr hm hφ0 hφψ hψ_lt
    (hγ₁_mem s₀ hs₀) G ht₀_Ioo hmax_all hatt_last

private lemma tendsto_comp_pair {α β₁ β₂ γ : Type*}
    [TopologicalSpace β₁] [TopologicalSpace β₂] [TopologicalSpace γ]
    (F : β₁ × β₂ → γ) {f₁ : α → β₁} {f₂ : α → β₂}
    {l : Filter α} {b₁ : β₁} {b₂ : β₂} {D : Set (β₁ × β₂)}
    (hF : ContinuousWithinAt F D (b₁, b₂))
    (hw : Filter.Tendsto (fun x ↦ (f₁ x, f₂ x)) l (nhdsWithin (b₁, b₂) D)) :
    Filter.Tendsto (fun x ↦ F (f₁ x, f₂ x)) l (nhds (F (b₁, b₂))) :=
  hF.tendsto.comp hw

private lemma principalAngle_prod_eq {m r : ℕ} (z : GrassmannQuot m r × GrassmannQuot m r)
    {a b : GrassmannQuot m r} (h1 : z.1 = a) (h2 : z.2 = b) (i : Fin r) :
    principalAngle z.1 z.2 i = principalAngle a b i := by
  rw [h1, h2]

private lemma tendsto_principalAngle_seq {m r : ℕ} (i : Fin r)
    {f₁ f₂ : ℕ → GrassmannQuot m r} {a b : GrassmannQuot m r}
    (hf₁ : Filter.Tendsto f₁ Filter.atTop (nhds a))
    (hf₂ : Filter.Tendsto f₂ Filter.atTop (nhds b)) :
    Filter.Tendsto (fun k ↦ principalAngle (f₁ k) (f₂ k) i)
      Filter.atTop (nhds (principalAngle a b i)) := by
  have hwithin : Filter.Tendsto (fun k ↦ (f₁ k, f₂ k)) Filter.atTop
      (nhdsWithin (a, b) Set.univ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hf₁.prodMk_nhds hf₂,
      Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _⟩
  have h0 := tendsto_comp_pair
    (fun z : GrassmannQuot m r × GrassmannQuot m r ↦ principalAngle z.1 z.2 i)
    (continuous_principalAngle i).continuousAt.continuousWithinAt hwithin
  rw [principalAngle_prod_eq (a, b) rfl rfl i] at h0
  exact h0.congr fun k ↦ principalAngle_prod_eq (f₁ k, f₂ k) rfl rfl i

private lemma sincRatio_prod_eq (z : ℝ × ℝ) {a b : ℝ} (h1 : z.1 = a) (h2 : z.2 = b) :
    sincRatio z.1 z.2 = sincRatio a b := by
  rw [h1, h2]

private lemma tendsto_sincRatio_const_left (t : ℝ) {θseq : ℕ → ℝ} {θ₀ : ℝ}
    (hθ : Filter.Tendsto θseq Filter.atTop (nhds θ₀))
    (hmem : ∀ k, θseq k ∈ Set.Icc 0 (Real.pi / 2))
    (hmem₀ : θ₀ ∈ Set.Icc 0 (Real.pi / 2)) :
    Filter.Tendsto (fun k ↦ sincRatio t (θseq k)) Filter.atTop (nhds (sincRatio t θ₀)) := by
  have hwithin : Filter.Tendsto (fun k ↦ (t, θseq k)) Filter.atTop
      (nhdsWithin (t, θ₀) (Set.univ ×ˢ Set.Icc 0 (Real.pi / 2))) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds hθ,
      Filter.Eventually.of_forall fun k ↦ ⟨trivial, hmem k⟩⟩
  have h0 := tendsto_comp_pair (fun p : ℝ × ℝ ↦ sincRatio p.1 p.2)
    (continuousOn_sincRatio (t, θ₀) ⟨trivial, hmem₀⟩) hwithin
  rw [sincRatio_prod_eq (t, θ₀) rfl rfl] at h0
  exact h0.congr fun k ↦ sincRatio_prod_eq (t, θseq k) rfl rfl

/-- Boundary geodesic at $\phi = \pi / 4$: for any $u \in \mathrm{Gr}(m, r)$ and any
$p, q \in \mathcal{N}_u(\pi / 4)$, there exists a minimizing geodesic $G$ joining $p$ to $q$
whose entire segment $\{[G_{\mathrm{p}}(t)] \mid t \in [0, 1]\}$ lies in
$\mathcal{N}_u(\pi / 4)$. -/
theorem exists_shortestGeodesic_subset_geodesicBall_pi_div_four {m r : ℕ} (u : GrassmannQuot m r)
    {p q : GrassmannQuot m r} (hp : p ∈ geodesicBall u (Real.pi / 4))
    (hq : q ∈ geodesicBall u (Real.pi / 4)) :
    ∃ G : GeodesicAlignment p q, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (⟦G.curve t⟧ : GrassmannQuot m r) ∈ geodesicBall u (Real.pi / 4) := by
  let s : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hs_mem : ∀ n : ℕ, s n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv1 : 1 / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hdiv0 : 0 ≤ 1 / ((n : ℝ) + 2) := by positivity
    exact ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
  have hs_lt : ∀ n : ℕ, s n < 1 := fun n ↦ by
    dsimp [s]
    have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hs_lim : Filter.Tendsto s Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((↑(n + 1) : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun n : ℕ ↦ 1 - 1 / ((↑(n + 1) : ℝ) + 1))
        Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub h1
    rw [sub_zero] at h2
    refine h2.congr fun n ↦ ?_
    simp only [s, Nat.cast_add, Nat.cast_one]; ring
  obtain ⟨Gp⟩ := nonempty_geodesicAlignment u p
  obtain ⟨Gq⟩ := nonempty_geodesicAlignment u q
  let pseq : ℕ → GrassmannQuot m r := fun n ↦ (⟦Gp.curve (s n)⟧ : GrassmannQuot m r)
  let qseq : ℕ → GrassmannQuot m r := fun n ↦ (⟦Gq.curve (s n)⟧ : GrassmannQuot m r)
  have hp_mem : ∀ n : ℕ, pseq n ∈ geodesicBall u (s n * (Real.pi / 4)) := fun n i ↦ by
    rw [principalAngle_comm (pseq n) u i]
    dsimp only [pseq]
    rw [Gp.arcDist_curve_and_speed.1 (s n) (hs_mem n) i]
    have hpi : principalAngle u p i ≤ Real.pi / 4 := by rw [principalAngle_comm]; exact hp i
    exact mul_le_mul_of_nonneg_left hpi (hs_mem n).1
  have hq_mem : ∀ n : ℕ, qseq n ∈ geodesicBall u (s n * (Real.pi / 4)) := fun n i ↦ by
    rw [principalAngle_comm (qseq n) u i]
    dsimp only [qseq]
    rw [Gq.arcDist_curve_and_speed.1 (s n) (hs_mem n) i]
    have hqi : principalAngle u q i ≤ Real.pi / 4 := by rw [principalAngle_comm]; exact hq i
    exact mul_le_mul_of_nonneg_left hqi (hs_mem n).1
  have hp_lim : Filter.Tendsto pseq Filter.atTop (nhds p) := by
    have hcurve_lim : Filter.Tendsto (fun n ↦ Gp.curve (s n)) Filter.atTop (nhds (Gp.curve 1)) :=
      tendsto_subtype_rng.mpr ((Gp.hasDerivAt_curve 1).continuousAt.tendsto.comp hs_lim)
    have hmk_lim : Filter.Tendsto pseq Filter.atTop (nhds (⟦Gp.curve 1⟧ : GrassmannQuot m r)) :=
      continuous_grassmannQuot_mk.continuousAt.tendsto.comp hcurve_lim
    rwa [GeodesicAlignment.curve_one, Gp.mk_Yp] at hmk_lim
  have hq_lim : Filter.Tendsto qseq Filter.atTop (nhds q) := by
    have hcurve_lim : Filter.Tendsto (fun n ↦ Gq.curve (s n)) Filter.atTop (nhds (Gq.curve 1)) :=
      tendsto_subtype_rng.mpr ((Gq.hasDerivAt_curve 1).continuousAt.tendsto.comp hs_lim)
    have hmk_lim : Filter.Tendsto qseq Filter.atTop (nhds (⟦Gq.curve 1⟧ : GrassmannQuot m r)) :=
      continuous_grassmannQuot_mk.continuousAt.tendsto.comp hcurve_lim
    rwa [GeodesicAlignment.curve_one, Gq.mk_Yp] at hmk_lim
  let Gseq : ∀ n : ℕ, GeodesicAlignment (pseq n) (qseq n) :=
    fun n ↦ (nonempty_geodesicAlignment (pseq n) (qseq n)).some
  have hcomp : IsCompact (Set.univ : Set (StiefelElem m r × StiefelElem m r)) := isCompact_univ
  obtain ⟨⟨Xinf, Yinf⟩, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq (x := fun n ↦ ((Gseq n).Xp, (Gseq n).Yp)) (fun _ ↦ Set.mem_univ _)
  have hp_sub : Filter.Tendsto (pseq ∘ φ) Filter.atTop (nhds p) :=
    hp_lim.comp hφ_mono.tendsto_atTop
  have hq_sub : Filter.Tendsto (qseq ∘ φ) Filter.atTop (nhds q) :=
    hq_lim.comp hφ_mono.tendsto_atTop
  have hXinf_lim : Filter.Tendsto (fun k ↦ (Gseq (φ k)).Xp) Filter.atTop (nhds Xinf) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hYinf_lim : Filter.Tendsto (fun k ↦ (Gseq (φ k)).Yp) Filter.atTop (nhds Yinf) :=
    continuous_snd.continuousAt.tendsto.comp hφ_lim
  have hXinf_mk : (⟦Xinf⟧ : GrassmannQuot m r) = p := by
    have h1 : Filter.Tendsto (fun k ↦ projMat (⟦(Gseq (φ k)).Xp⟧ : GrassmannQuot m r))
        Filter.atTop (nhds (projMat (⟦Xinf⟧ : GrassmannQuot m r))) :=
      (continuous_projMat (m := m) (r := r)).continuousAt.tendsto.comp
        (continuous_grassmannQuot_mk.continuousAt.tendsto.comp hXinf_lim)
    have h2 : Filter.Tendsto (fun k ↦ projMat (pseq (φ k))) Filter.atTop (nhds (projMat p)) :=
      (continuous_projMat (m := m) (r := r)).continuousAt.tendsto.comp hp_sub
    have heq : (fun k ↦ projMat (⟦(Gseq (φ k)).Xp⟧ : GrassmannQuot m r)) =
        fun k ↦ projMat (pseq (φ k)) := funext fun k ↦ congrArg projMat (Gseq (φ k)).mk_Xp
    rw [heq] at h1
    exact projMat_injective (tendsto_nhds_unique h1 h2)
  have hYinf_mk : (⟦Yinf⟧ : GrassmannQuot m r) = q := by
    have h1 : Filter.Tendsto (fun k ↦ projMat (⟦(Gseq (φ k)).Yp⟧ : GrassmannQuot m r))
        Filter.atTop (nhds (projMat (⟦Yinf⟧ : GrassmannQuot m r))) :=
      (continuous_projMat (m := m) (r := r)).continuousAt.tendsto.comp
        (continuous_grassmannQuot_mk.continuousAt.tendsto.comp hYinf_lim)
    have h2 : Filter.Tendsto (fun k ↦ projMat (qseq (φ k))) Filter.atTop (nhds (projMat q)) :=
      (continuous_projMat (m := m) (r := r)).continuousAt.tendsto.comp hq_sub
    have heq : (fun k ↦ projMat (⟦(Gseq (φ k)).Yp⟧ : GrassmannQuot m r)) =
        fun k ↦ projMat (qseq (φ k)) := funext fun k ↦ congrArg projMat (Gseq (φ k)).mk_Yp
    rw [heq] at h1
    exact projMat_injective (tendsto_nhds_unique h1 h2)
  have hθ_lim : ∀ i : Fin r,
      Filter.Tendsto (fun k ↦ principalAngle (pseq (φ k)) (qseq (φ k)) i)
        Filter.atTop (nhds (principalAngle p q i)) :=
    fun i ↦ tendsto_principalAngle_seq i hp_sub hq_sub
  have halign_inf : Xinf.1ᵀ * Yinf.1 =
      Matrix.diagonal (fun i ↦ Real.cos (principalAngle p q i)) := by
    have hcont_mul : Continuous fun z : StiefelElem m r × StiefelElem m r ↦ z.1.1ᵀ * z.2.1 :=
      (continuous_subtype_val.comp continuous_fst).matrix_transpose.matrix_mul
        (continuous_subtype_val.comp continuous_snd)
    have hl : Filter.Tendsto (fun k ↦ (Gseq (φ k)).Xp.1ᵀ * (Gseq (φ k)).Yp.1)
        Filter.atTop (nhds (Xinf.1ᵀ * Yinf.1)) :=
      hcont_mul.continuousAt.tendsto.comp (hXinf_lim.prodMk_nhds hYinf_lim)
    have hr' : Filter.Tendsto
        (fun k ↦ Matrix.diagonal (fun i ↦ Real.cos (principalAngle (pseq (φ k)) (qseq (φ k)) i)))
        Filter.atTop
        (nhds (Matrix.diagonal (fun i ↦ Real.cos (principalAngle p q i)))) := by
      refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]
        exact Real.continuous_cos.continuousAt.tendsto.comp (hθ_lim i)
      · simp [hij]
    have heq : (fun k ↦ (Gseq (φ k)).Xp.1ᵀ * (Gseq (φ k)).Yp.1) =
        fun k ↦ Matrix.diagonal (fun i ↦ Real.cos (principalAngle (pseq (φ k)) (qseq (φ k)) i)) :=
      funext fun k ↦ (Gseq (φ k)).align
    rw [heq] at hl
    exact tendsto_nhds_unique hl hr'
  let Ginf : GeodesicAlignment p q :=
    geodesicAlignmentOfLimit Xinf Yinf hXinf_mk hYinf_mk halign_inf
  refine ⟨Ginf, fun t ht i ↦ ?_⟩
  have hsinc_lim : ∀ j : Fin r,
      Filter.Tendsto
        (fun k ↦ sincRatio t (principalAngle (pseq (φ k)) (qseq (φ k)) j))
        Filter.atTop (nhds (sincRatio t (principalAngle p q j))) := fun j ↦
    tendsto_sincRatio_const_left t (hθ_lim j)
      (fun k ↦ ⟨principalAngle_nonneg _ _ j, principalAngle_le_pi_div_two _ _ j⟩)
      ⟨principalAngle_nonneg p q j, principalAngle_le_pi_div_two p q j⟩
  have hcurve_lim : Filter.Tendsto (fun k ↦ ((Gseq (φ k)).curve t).1)
      Filter.atTop (nhds (Ginf.curve t).1) := by
    have hXp_val : Filter.Tendsto (fun k ↦ (Gseq (φ k)).Xp.1) Filter.atTop (nhds Xinf.1) :=
      continuous_subtype_val.continuousAt.tendsto.comp hXinf_lim
    have hYp_val : Filter.Tendsto (fun k ↦ (Gseq (φ k)).Yp.1) Filter.atTop (nhds Yinf.1) :=
      continuous_subtype_val.continuousAt.tendsto.comp hYinf_lim
    have hXp_ij : ∀ a b, Filter.Tendsto (fun k ↦ (Gseq (φ k)).Xp.1 a b)
        Filter.atTop (nhds (Xinf.1 a b)) := fun a b ↦
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hXp_val a) b)
    have hYp_ij : ∀ a b, Filter.Tendsto (fun k ↦ (Gseq (φ k)).Yp.1 a b)
        Filter.atTop (nhds (Yinf.1 a b)) := fun a b ↦
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hYp_val a) b)
    refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
    have heq_k : ∀ k, ((Gseq (φ k)).curve t).1 a b =
        (Gseq (φ k)).Xp.1 a b * Real.cos (t * principalAngle (pseq (φ k)) (qseq (φ k)) b) +
          (((1 : Matrix (Fin m) (Fin m) ℝ) - (Gseq (φ k)).Xp.1 * (Gseq (φ k)).Xp.1ᵀ) *
            (Gseq (φ k)).Yp.1) a b *
            sincRatio t (principalAngle (pseq (φ k)) (qseq (φ k)) b) := fun k ↦ by
      rw [geodesicAlignment_curve_val_sinc]
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
    have heq_inf : (Ginf.curve t).1 a b =
        Xinf.1 a b * Real.cos (t * principalAngle p q b) +
          (((1 : Matrix (Fin m) (Fin m) ℝ) - Xinf.1 * Xinf.1ᵀ) * Yinf.1) a b *
            sincRatio t (principalAngle p q b) := by
      rw [geodesicAlignment_curve_val_sinc]
      simp [Ginf, Matrix.mul_apply, Matrix.diagonal_apply]
    simp_rw [heq_k, heq_inf]
    have hcos_b : Filter.Tendsto
        (fun k ↦ Real.cos (t * principalAngle (pseq (φ k)) (qseq (φ k)) b))
        Filter.atTop (nhds (Real.cos (t * principalAngle p q b))) :=
      Real.continuous_cos.continuousAt.tendsto.comp (tendsto_const_nhds.mul (hθ_lim b))
    have hproj_ab : Filter.Tendsto
        (fun k ↦ (((1 : Matrix (Fin m) (Fin m) ℝ) - (Gseq (φ k)).Xp.1 * (Gseq (φ k)).Xp.1ᵀ) *
          (Gseq (φ k)).Yp.1) a b)
        Filter.atTop
        (nhds ((((1 : Matrix (Fin m) (Fin m) ℝ) - Xinf.1 * Xinf.1ᵀ) * Yinf.1) a b)) := by
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply]
      refine tendsto_finsetSum _ fun x _ ↦ (tendsto_const_nhds.sub ?_).mul (hYp_ij x b)
      exact tendsto_finsetSum _ fun y _ ↦ (hXp_ij a y).mul (hXp_ij x y)
    exact ((hXp_ij a b).mul hcos_b).add (hproj_ab.mul (hsinc_lim b))
  have hst_lim : Filter.Tendsto (fun k ↦ (Gseq (φ k)).curve t)
      Filter.atTop (nhds (Ginf.curve t)) :=
    tendsto_subtype_rng.mpr hcurve_lim
  have hq_lim' : Filter.Tendsto (fun k ↦ (⟦(Gseq (φ k)).curve t⟧ : GrassmannQuot m r))
      Filter.atTop (nhds (⟦Ginf.curve t⟧ : GrassmannQuot m r)) :=
    continuous_grassmannQuot_mk.continuousAt.tendsto.comp hst_lim
  have hang_lim : Filter.Tendsto
      (fun k ↦ principalAngle (⟦(Gseq (φ k)).curve t⟧ : GrassmannQuot m r) u i)
      Filter.atTop (nhds (principalAngle (⟦Ginf.curve t⟧ : GrassmannQuot m r) u i)) := by
    have hcont_l : Continuous (fun x : GrassmannQuot m r ↦ principalAngle x u i) :=
      (continuous_principalAngle i).comp (continuous_id.prodMk continuous_const)
    exact hcont_l.continuousAt.tendsto.comp hq_lim'
  have hang_le : ∀ k : ℕ, principalAngle (⟦(Gseq (φ k)).curve t⟧ : GrassmannQuot m r) u i ≤
      Real.pi / 4 := fun k ↦ by
    have hφ1 : s (φ k) * (Real.pi / 4) < Real.pi / 4 := by
      nlinarith [hs_lt (φ k), Real.pi_pos]
    have hφ0 : 0 ≤ s (φ k) * (Real.pi / 4) := by
      nlinarith [(hs_mem (φ k)).1, Real.pi_pos]
    have hlt_n : ∀ j : Fin r, principalAngle (pseq (φ k)) (qseq (φ k)) j < Real.pi / 2 :=
      (forall_principalAngle_lt_pi_div_two_of_mem_geodesicBall hφ0 hφ1
        (hp_mem (φ k)) (hq_mem (φ k))).2
    have hshort : (⟦(Gseq (φ k)).curve t⟧ : GrassmannQuot m r) =
        shortestGeodesic (pseq (φ k)) (qseq (φ k)) t :=
      (shortestGeodesic_eq_mk_curve_of_lt_pi_div_two hlt_n (Gseq (φ k)) t).symm
    have hcv := geodesicBall_isGeodesicallyConvex u hφ0 hφ1 (hp_mem (φ k)) (hq_mem (φ k)) ht i
    rw [← hshort] at hcv
    exact hcv.trans hφ1.le
  exact le_of_tendsto hang_lim (Filter.Eventually.of_forall hang_le)

private lemma singularValue_one_by_one (a : ℝ) :
    (Matrix.of (fun _ _ : Fin 1 ↦ a)).singularValue 0 = |a| := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ a
  let sg : ℝ := if 0 ≤ a then 1 else -1
  let U1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ sg
  have hU1_orth : U1ᵀ * U1 = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [U1, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_one,
      Matrix.one_apply_eq]
    by_cases ha : 0 ≤ a <;> simp [sg, ha]
  let C := Matrix.CompactSVD.mk U1 (fun _ ↦ |a|) (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hsvd : C.IsCompactSVD A :=
    ⟨Matrix.isOrthonormalCols_iff.mpr hU1_orth, Matrix.isOrthonormalCols_one,
      fun _ ↦ abs_nonneg a, by
      ext i j; fin_cases i; fin_cases j
      simp only [C, Matrix.CompactSVD.eval_def, U1, A, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_one, ↓reduceIte]
      by_cases ha : 0 ≤ a
      · simp [sg, ha, abs_of_nonneg ha]
      · simp [sg, ha, abs_of_neg (lt_of_not_ge ha)]⟩
  have hord : (C.castRank (min_self 1).symm).IsOrderedThinSVD A :=
    ⟨hsvd.castRank (min_self 1).symm, fun i j _ ↦ by
      fin_cases i; fin_cases j; exact le_rfl⟩
  simpa [Matrix.singularValue_def, C] using
    (hord.singularValues_eq ⟨0, by simp⟩).symm

/-- Counterexample at $\phi = 3\pi / 8$: geodesic convexity of
$\mathcal{N}_u(\phi)$ fails for $\phi = 3\pi / 8$, witnessed explicitly on $\mathrm{Gr}(2, 1)$
with $u = [0, 1]^\top$, $x = [\cos(\pi / 8), \sin(\pi / 8)]^\top$,
$y = [\cos(\pi / 8), -\sin(\pi / 8)]^\top$, and midpoint
$\mathrm{shortestGeodesic}([x], [y], 1/2) = [[1, 0]^\top] \notin \mathcal{N}_{[u]}(3\pi / 8)$. -/
theorem exists_not_geodesicallyConvex_three_pi_div_eight :
    ∃ (u p q : GrassmannQuot 2 1),
      p ∈ geodesicBall u (3 * Real.pi / 8) ∧
      q ∈ geodesicBall u (3 * Real.pi / 8) ∧
      shortestGeodesic p q (1 / 2) ∉ geodesicBall u (3 * Real.pi / 8) := by
  let c : ℝ := Real.cos (Real.pi / 8)
  let s : ℝ := Real.sin (Real.pi / 8)
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (Real.pi / 8)
  have hcos_2 : c ^ 2 - s ^ 2 = Real.cos (Real.pi / 4) := by
    have h := Real.cos_two_mul (Real.pi / 8)
    have h1 : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
    have hsc := Real.sin_sq_add_cos_sq (Real.pi / 8)
    rw [h1] at h; dsimp only [c, s]; linarith
  have hsin_nonneg : 0 ≤ s :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hs_eq_cos : s = Real.cos (3 * Real.pi / 8) := by
    have h := Real.cos_pi_div_two_sub (Real.pi / 8)
    have h1 : Real.pi / 2 - Real.pi / 8 = 3 * Real.pi / 8 := by ring
    rw [h1] at h; exact h.symm
  let Um : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 0 else 1
  let Xm : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then c else s
  let Ym : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then c else -s
  let Δm : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then s else -c
  have hU_st : Umᵀ * Um = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [Um, Matrix.mul_apply, Fin.sum_univ_two]
  have hX_st : Xmᵀ * Xm = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [Xm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, h10]; nlinarith [hcs]
  have hY_st : Ymᵀ * Ym = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [Ym, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, h10]; nlinarith [hcs]
  let U : StiefelElem 2 1 := ⟨Um, hU_st⟩
  let X : StiefelElem 2 1 := ⟨Xm, hX_st⟩
  let Y : StiefelElem 2 1 := ⟨Ym, hY_st⟩
  have hXtU : X.1ᵀ * U.1 = Matrix.of fun _ _ ↦ s := by
    ext i j; fin_cases i; fin_cases j
    simp [X, U, Xm, Um, Matrix.mul_apply, Fin.sum_univ_two]
  have hYtU : Y.1ᵀ * U.1 = Matrix.of fun _ _ ↦ -s := by
    ext i j; fin_cases i; fin_cases j
    simp [Y, U, Ym, Um, Matrix.mul_apply, Fin.sum_univ_two]
  have hmem_p : (⟦X⟧ : GrassmannQuot 2 1) ∈ geodesicBall ⟦U⟧ (3 * Real.pi / 8) := by
    intro i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
    rw [principalAngle_mk, Fin.val_zero, hXtU, singularValue_one_by_one, abs_of_nonneg hsin_nonneg,
      hs_eq_cos, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hmem_q : (⟦Y⟧ : GrassmannQuot 2 1) ∈ geodesicBall ⟦U⟧ (3 * Real.pi / 8) := by
    intro i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
    rw [principalAngle_mk, Fin.val_zero, hYtU, singularValue_one_by_one, abs_neg,
      abs_of_nonneg hsin_nonneg, hs_eq_cos,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hXtY : X.1ᵀ * Y.1 = Matrix.of fun _ _ ↦ Real.cos (Real.pi / 4) := by
    ext i j; fin_cases i; fin_cases j
    simp only [X, Y, Xm, Ym, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, h10]; linarith [hcos_2]
  have hang_pq : principalAngle (⟦X⟧ : GrassmannQuot 2 1) ⟦Y⟧ 0 = Real.pi / 4 := by
    rw [principalAngle_mk, Fin.val_zero, hXtY, singularValue_one_by_one]
    have hcos_pos : 0 ≤ Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
    rw [abs_of_nonneg hcos_pos, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hang_all : ∀ i : Fin 1, principalAngle (⟦X⟧ : GrassmannQuot 2 1) ⟦Y⟧ i = Real.pi / 4 :=
    fun i ↦ by fin_cases i; exact hang_pq
  have hΔ_orth : X.1ᵀ * Δm = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp only [X, Xm, Δm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_two, Matrix.zero_apply]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, h10]; ring
  have hΔ_norm : Δmᵀ * Δm = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [Δm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, h10]; nlinarith [hcs]
  have hY_comb : Y.1 = X.1 * Matrix.diagonal (fun _ ↦ Real.cos (Real.pi / 4)) +
      Δm * Matrix.diagonal (fun _ ↦ Real.sin (Real.pi / 4)) := by
    have hadd1 : Real.cos (Real.pi / 4) * c + Real.sin (Real.pi / 4) * s = c := by
      have hsub := Real.cos_sub (Real.pi / 4) (Real.pi / 8)
      have h1 : Real.pi / 4 - Real.pi / 8 = Real.pi / 8 := by ring
      rw [h1] at hsub; exact hsub.symm
    have hadd2 : Real.cos (Real.pi / 4) * s - Real.sin (Real.pi / 4) * c = -s := by
      have hsub := Real.sin_sub (Real.pi / 4) (Real.pi / 8)
      have h1 : Real.pi / 4 - Real.pi / 8 = Real.pi / 8 := by ring
      rw [h1] at hsub; dsimp only [c, s]; linarith
    ext i j; fin_cases j; fin_cases i
    · simp only [Y, X, Ym, Xm, Δm, Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.of_apply, Fin.sum_univ_one]
      change c = c * (if (0 : Fin 1) = 0 then Real.cos (Real.pi / 4) else 0) +
        s * (if (0 : Fin 1) = 0 then Real.sin (Real.pi / 4) else 0)
      simp only [↓reduceIte]; linarith [hadd1]
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Y, X, Ym, Xm, Δm, Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.of_apply, Fin.sum_univ_one]
      change (if (1 : Fin 2) = 0 then c else -s) =
        (if (1 : Fin 2) = 0 then c else s) *
          (if (0 : Fin 1) = 0 then Real.cos (Real.pi / 4) else 0) +
        (if (1 : Fin 2) = 0 then s else -c) *
          (if (0 : Fin 1) = 0 then Real.sin (Real.pi / 4) else 0)
      simp only [h10, ↓reduceIte]; linarith [hadd2]
  let G : GeodesicAlignment (⟦X⟧ : GrassmannQuot 2 1) ⟦Y⟧ :=
    { Xp := X
      Yp := Y
      Δp := Δm
      mk_Xp := rfl
      mk_Yp := rfl
      align := by
        ext i j
        have hi : i = 0 := Subsingleton.elim i 0
        have hj : j = 0 := Subsingleton.elim j 0
        subst hi; subst hj
        rw [hXtY, Matrix.of_apply, Matrix.diagonal_apply_eq, hang_all 0]
      tangent := hΔ_orth
      residual := by
        rw [hY_comb, Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul,
          ← Matrix.mul_assoc (X.1 * X.1ᵀ) X.1, Matrix.mul_assoc X.1 X.1ᵀ X.1, X.2, Matrix.mul_one,
          sub_self, zero_add, Matrix.sub_mul, Matrix.one_mul,
          ← Matrix.mul_assoc (X.1 * X.1ᵀ) Δm, Matrix.mul_assoc X.1 X.1ᵀ Δm, hΔ_orth,
          Matrix.mul_zero, Matrix.zero_mul, sub_zero]
        congr 2; ext x; rw [hang_all x]
      gram_sin := by
        rw [hΔ_norm, Matrix.one_mul] }
  have hlt_pq : ∀ i : Fin 1, principalAngle (⟦X⟧ : GrassmannQuot 2 1) ⟦Y⟧ i < Real.pi / 2 :=
    fun i ↦ by rw [hang_all i]; linarith [Real.pi_pos]
  have hmid : shortestGeodesic (⟦X⟧ : GrassmannQuot 2 1) ⟦Y⟧ (1 / 2) = ⟦G.curve (1 / 2)⟧ :=
    shortestGeodesic_eq_mk_curve_of_lt_pi_div_two hlt_pq G (1 / 2)
  have hcurve_mid : (G.curve (1 / 2)).1 = Matrix.of fun i _ ↦ if i = 0 then 1 else 0 := by
    rw [G.curve_val]
    ext i j; fin_cases j; fin_cases i
    · have h12 : (1 / 2 : ℝ) * principalAngle ⟦X⟧ ⟦Y⟧ 0 = Real.pi / 8 := by
        rw [hang_all 0]; ring
      simp only [G, X, Xm, Δm, Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.of_apply, Fin.sum_univ_one, h12]
      change c * c + s * s = 1
      nlinarith [hcs]
    · have h12 : (1 / 2 : ℝ) * principalAngle ⟦X⟧ ⟦Y⟧ 0 = Real.pi / 8 := by
        rw [hang_all 0]; ring
      simp only [G, X, Xm, Δm, Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.of_apply, Fin.sum_univ_one, h12]
      change s * c + (-c) * s = 0
      ring
  have hmid_orth : (G.curve (1 / 2)).1ᵀ * U.1 = 0 := by
    ext i j; fin_cases i; fin_cases j
    rw [hcurve_mid]
    simp [U, Um, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟦U⟧, ⟦X⟧, ⟦Y⟧, hmem_p, hmem_q, fun hnot ↦ ?_⟩
  have h0 := hnot 0
  have hsv0 : (0 : Matrix (Fin 1) (Fin 1) ℝ).singularValue 0 = 0 := by
    simpa [show (0 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.of fun _ _ ↦ 0 by ext; rfl]
      using singularValue_one_by_one 0
  rw [hmid, principalAngle_mk, Fin.val_zero, hmid_orth, hsv0, Real.arccos_zero] at h0
  linarith [Real.pi_pos]

end Lemma2AndRemark2

end Papers.arxiv_2102_00937

