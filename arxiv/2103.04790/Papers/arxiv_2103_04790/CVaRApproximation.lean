module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yining Gu, Yanjun Wang, "Distributionally
   Robust Joint Chance-Constrained Programming with Wasserstein Metric", arXiv:2103.04790,
   https://arxiv.org/abs/2103.04790. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04790.CVaRBasic

/-!
# Section 3 CVaR Approximation: Biconvexity, Scaling Bounds, and Convex Relaxation

Formalization of the second part of Section 3 of Yining Gu and Yanjun Wang, *Distributionally
Robust Joint Chance-Constrained Programming with Wasserstein Metric* (`arXiv:2103.04790`),
building on `Papers.«arxiv-2103.04790».CVaRBasic`:

- Remarks 3 and 4: disjunctive minimization over `S ∩ (Z_{C_1} ∪ Z_{C_2})` and biconvexity of the
  constraint system (14) defining `Z_{C_2}`.
- Corollary 2 (repaired form): uniform positive upper bound `M ∈ ℝ_{++}^T` on the scaling weights
  `α_t` over a compact decision set `S` on which every constraint is active (`activeIdx Ξ f x =
  Set.univ` for all `x ∈ S`); see `Papers/arxiv-2103.04790/Errata.lean` for a counterexample when
  this condition is only imposed on `Z_{C_2}`.
- Theorem 2: the convex outer relaxation `Z_C2 ⊆ Z_C2_tilde` and convexity of `Z_C2_tilde`.
- Remark 5: exactness `Z_C2_tilde = Z_C2` for a single uncertain constraint (`T = 1`).
- A concrete non-degenerate joint witness with `n = m = T = N = 2`, `δ = 1 / 4`, and `ε = 1 / 2`.

## Main declarations

- `Papers.«arxiv-2103.04790».remark3_disjunctive_inf`
- `Papers.«arxiv-2103.04790».remark4_biconvex_ZC2_fixed_alpha`
- `Papers.«arxiv-2103.04790».remark4_biconvex_ZC2_fixed_primal`
- `Papers.«arxiv-2103.04790».corollary2_alpha_bounded`
- `Papers.«arxiv-2103.04790».theorem2_Z_C2_subset_tilde`
- `Papers.«arxiv-2103.04790».theorem2_convex_Z_C2_tilde`
- `Papers.«arxiv-2103.04790».remark5_single_constraint_exact`
- `Papers.«arxiv-2103.04790».cvarApproximation_nondegenerate_witness`

## Source correspondence

Anchored to `Manuscript.tex` (`arXiv:2103.04790`), Section 3:
- Remark 3 (lines 323–324): `remark3_disjunctive_inf`.
- Remark 4 (lines 325–326): `remark4_biconvex_ZC2_fixed_alpha`,
  `remark4_biconvex_ZC2_fixed_primal`.
- Corollary 2 (`\label{6}`, lines 361–380): `corollary2_alpha_bounded` (repaired).
- Theorem 2 (`\label{10077}`, eqs. (24a)–(24c), lines 382–445): `theorem2_Z_C2_subset_tilde`,
  `theorem2_convex_Z_C2_tilde`.
- Remark 5 (lines 446–447): `remark5_single_constraint_exact`.

## Axiom profile

All results in this module are proved under standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_04790

open Set Filter Topology
open scoped Matrix

/-! ### Remarks 3 and 4: Disjunctive minimization and biconvexity of `Z_{C_2}` -/

section Remarks3And4

variable {n m T N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Remark 3**: minimizing the linear objective `cᵀ x` over `S ∩ (Z_{C_1} ∪ Z_{C_2})` reduces
to solving the two subproblems over `S ∩ Z_{C_1}` and `S ∩ Z_{C_2}` separately and taking the
minimum of their optimal values. -/
theorem remark3_disjunctive_inf (c : Fin n → ℝ) (S : Set (Fin n → ℝ))
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (Ξ : Set (Fin m → ℝ)) (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (ε : ℝ)
    (hne₁ : (S ∩ Z_C1 Ξ f).Nonempty)
    (hne₂ : (S ∩ Z_C2 e Ξ ζ δ f ε).Nonempty)
    (hbdd₁ : BddBelow ((fun x ↦ c ⬝ᵥ x) '' (S ∩ Z_C1 Ξ f)))
    (hbdd₂ : BddBelow ((fun x ↦ c ⬝ᵥ x) '' (S ∩ Z_C2 e Ξ ζ δ f ε))) :
    sInf ((fun x ↦ c ⬝ᵥ x) '' (S ∩ (Z_C1 Ξ f ∪ Z_C2 e Ξ ζ δ f ε))) =
      min (sInf ((fun x ↦ c ⬝ᵥ x) '' (S ∩ Z_C1 Ξ f)))
        (sInf ((fun x ↦ c ⬝ᵥ x) '' (S ∩ Z_C2 e Ξ ζ δ f ε))) := by
  rw [Set.inter_union_distrib_left, Set.image_union]
  exact csInf_union hbdd₁ (hne₁.image _) hbdd₂ (hne₂.image _)

/-- **Remark 4 (fixed `α ≥ 0`)**: under Assumption (A1) (concavity of `x ↦ f_t(x, ξ)` on `ℝ^n`
for every `ξ ∈ Ξ`), for any fixed `α : Fin T → ℝ` with `∀ t, 0 ≤ α t`, the feasible set of
`(x, lam, s, z)` satisfying system (14) is convex. -/
theorem remark4_biconvex_ZC2_fixed_alpha (e : E ≃ₗ[ℝ] (Fin m → ℝ))
    {Ξ : Set (Fin m → ℝ)} (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    (hf_conc : ∀ t : Fin T, ∀ ξ ∈ Ξ, ConcaveOn ℝ Set.univ (fun x ↦ f t x ξ))
    (ε : ℝ) (α : Fin T → ℝ) :
    Convex ℝ {p : (Fin n → ℝ) × ℝ × (Fin N → ℝ) × (Fin N → Fin T → Fin m → ℝ) |
      IsZC2Feasible e Ξ ζ δ f ε p.1 p.2.1 p.2.2.1 p.2.2.2 α} := by
  rintro ⟨x₁, lam₁, s₁, z₁⟩ h₁ ⟨x₂, lam₂, s₂, z₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, isZC2Feasible_iff] at h₁ h₂ ⊢
  obtain ⟨hobj₁, hGf₁, hnorm₁, hlam₁, hα₁, hs₁⟩ := h₁
  obtain ⟨hobj₂, hGf₂, hnorm₂, hlam₂, _, hs₂⟩ := h₂
  refine ⟨?_, ?_, ?_, ?_, hα₁, fun i ↦ ?_⟩
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ i : Fin N, (a * s₁ i + b * s₂ i) =
        a * ∑ i : Fin N, s₁ i + b * ∑ i : Fin N, s₂ i := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum]
    have h1 := mul_le_mul_of_nonneg_left hobj₁ ha
    have h2 := mul_le_mul_of_nonneg_left hobj₂ hb
    have heq : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
    linarith
  · intro i t
    rw [G_f_add_coe_le_zero_iff]
    intro ξ hξ
    have hp₁ := G_f_add_coe_le_zero_iff.mp (hGf₁ i t) ξ hξ
    have hp₂ := G_f_add_coe_le_zero_iff.mp (hGf₂ i t) ξ hξ
    have hconc := (hf_conc t ξ hξ).2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
    simp only [smul_eq_mul] at hconc
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, add_dotProduct, smul_dotProduct]
    have hmul := mul_le_mul_of_nonneg_left hconc (hα₁ t)
    have h1 := mul_le_mul_of_nonneg_left hp₁ ha
    have h2 := mul_le_mul_of_nonneg_left hp₂ hb
    linarith
  · intro i t
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have htri : dualNorm e (a • z₁ i t + b • z₂ i t) ≤
        a * dualNorm e (z₁ i t) + b * dualNorm e (z₂ i t) := by
      calc dualNorm e (a • z₁ i t + b • z₂ i t)
          ≤ dualNorm e (a • z₁ i t) + dualNorm e (b • z₂ i t) := dualNorm_add_le e _ _
        _ = |a| * dualNorm e (z₁ i t) + |b| * dualNorm e (z₂ i t) := by
            rw [dualNorm_smul, dualNorm_smul]
        _ = a * dualNorm e (z₁ i t) + b * dualNorm e (z₂ i t) := by
            rw [abs_of_nonneg ha, abs_of_nonneg hb]
    have h1 := mul_le_mul_of_nonneg_left (hnorm₁ i t) ha
    have h2 := mul_le_mul_of_nonneg_left (hnorm₂ i t) hb
    linarith
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
    nlinarith
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    nlinarith [hs₁ i, hs₂ i]

/-- **Remark 4 (fixed primal variables)**: for any fixed `(x, lam, s, z)`, the set of scaling
vectors `α : Fin T → ℝ` satisfying system (14) is convex. -/
theorem remark4_biconvex_ZC2_fixed_primal (e : E ≃ₗ[ℝ] (Fin m → ℝ))
    (Ξ : Set (Fin m → ℝ)) (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (ε : ℝ)
    (x : Fin n → ℝ) (lam : ℝ) (s : Fin N → ℝ) (z : Fin N → Fin T → Fin m → ℝ) :
    Convex ℝ {α : Fin T → ℝ | IsZC2Feasible e Ξ ζ δ f ε x lam s z α} := by
  rintro α₁ h₁ α₂ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, isZC2Feasible_iff] at h₁ h₂ ⊢
  obtain ⟨hobj₁, hGf₁, hnorm₁, hlam₁, hα₁, hs₁⟩ := h₁
  obtain ⟨_, hGf₂, _, _, hα₂, _⟩ := h₂
  refine ⟨hobj₁, ?_, hnorm₁, hlam₁, fun t ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hα₁ t, hα₂ t], hs₁⟩
  intro i t
  rw [G_f_add_coe_le_zero_iff]
  intro ξ hξ
  have hp₁ := G_f_add_coe_le_zero_iff.mp (hGf₁ i t) ξ hξ
  have hp₂ := G_f_add_coe_le_zero_iff.mp (hGf₂ i t) ξ hξ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left hp₁ ha
  have h2 := mul_le_mul_of_nonneg_left hp₂ hb
  have hcomb : (a + b) * (z i t ⬝ᵥ ξ + (1 - z i t ⬝ᵥ ζ i - s i)) =
      z i t ⬝ᵥ ξ + (1 - z i t ⬝ᵥ ζ i - s i) := by rw [hab, one_mul]
  linarith

end Remarks3And4

/-! ### Corollary 2 (repaired): Uniform upper bound on scaling weights `α_t` -/

section Corollary2

variable {n m T N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If the average of `s : Fin N → ℝ` is at most `ε`, then at least one coordinate satisfies
`s i ≤ ε`. -/
private lemma exists_coord_le_of_avg_le [NeZero N] {s : Fin N → ℝ} {ε : ℝ}
    (havg : (N : ℝ)⁻¹ * ∑ i : Fin N, s i ≤ ε) :
    ∃ i : Fin N, s i ≤ ε := by
  by_contra h
  push Not at h
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hsum_gt : ∑ _i : Fin N, ε < ∑ i : Fin N, s i :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ h i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_gt
  have hmul := mul_lt_mul_of_pos_left hsum_gt (inv_pos.mpr hN_pos)
  rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul] at hmul
  linarith

/-- Uniform single-coordinate bound for Corollary 2 via a finite open cover of compact `S`. -/
private lemma corollary2_alpha_bounded_single [NeZero N] (e : E ≃ₗ[ℝ] (Fin m → ℝ))
    {S : Set (Fin n → ℝ)} (hS_comp : IsCompact S)
    {Ξ : Set (Fin m → ℝ)} {ζ : Fin N → (Fin m → ℝ)}
    {δ : ℝ} (hδ : 0 < δ)
    {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    (t : Fin T)
    (hf_cont : ∀ ξ ∈ Ξ, ContinuousOn (fun x ↦ f t x ξ) S)
    (hactive : ∀ x ∈ S, t ∈ activeIdx Ξ f x)
    {ε : ℝ} (hε0 : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧
      ∀ x ∈ S, ∀ lam s z α, IsZC2Feasible e Ξ ζ δ f ε x lam s z α → α t ≤ M := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · exact ⟨1, zero_lt_one, fun x hx ↦ (Set.notMem_empty x hx).elim⟩
  have hlocal : ∀ x : S, ∃ (ξ : Fin m → ℝ) (U : Set (Fin n → ℝ)),
      ξ ∈ Ξ ∧ f t x.1 ξ < 0 ∧ IsOpen U ∧ x.1 ∈ U ∧
      ∀ y ∈ S ∩ U, f t y ξ < f t x.1 ξ / 2 := by
    intro x
    obtain ⟨ξ, hξ_mem, hξ_neg⟩ := mem_activeIdx_iff.mp (hactive x.1 x.2)
    have hcont_at : ContinuousWithinAt (fun y ↦ f t y ξ) S x.1 := hf_cont ξ hξ_mem x.1 x.2
    have hIio : Set.Iio (f t x.1 ξ / 2) ∈ nhds (f t x.1 ξ) :=
      Iio_mem_nhds (by linarith)
    have hmem_nhds : (fun y ↦ f t y ξ) ⁻¹' Set.Iio (f t x.1 ξ / 2) ∈ nhdsWithin x.1 S :=
      hcont_at hIio
    rw [mem_nhdsWithin] at hmem_nhds
    obtain ⟨U, hU_open, hxU, hU_sub⟩ := hmem_nhds
    refine ⟨ξ, U, hξ_mem, hξ_neg, hU_open, hxU, fun y ⟨hyS, hyU⟩ ↦ ?_⟩
    exact hU_sub ⟨hyU, hyS⟩
  choose ξ U hξ_mem hξ_neg hU_open hxU hU_bound using hlocal
  have hcover : S ⊆ ⋃ x : S, U x := fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxU ⟨y, hy⟩⟩
  obtain ⟨F, hF_cover⟩ := hS_comp.elim_finite_subcover U hU_open hcover
  have hF_ne : F.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hS_ne
    have hmem := hF_cover hy₀
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨x₀, hx₀F, _⟩ := hmem
    exact ⟨x₀, hx₀F⟩
  let c_min : ℝ := F.inf' hF_ne (fun x ↦ -f t x.1 (ξ x) / 2)
  have hc_pos : 0 < c_min := by
    rw [Finset.lt_inf'_iff]
    intro x _
    linarith [hξ_neg x]
  let R_max : ℝ := F.sup' hF_ne (fun x ↦
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ ‖e.symm (ξ x) - e.symm (ζ i)‖))
  have hR_nn : 0 ≤ R_max := by
    obtain ⟨x₀, hx₀⟩ := hF_ne
    let i₀ : Fin N := ⟨0, NeZero.pos N⟩
    have h1 : 0 ≤ ‖e.symm (ξ x₀) - e.symm (ζ i₀)‖ := norm_nonneg _
    have h2 : ‖e.symm (ξ x₀) - e.symm (ζ i₀)‖ ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ ‖e.symm (ξ x₀) - e.symm (ζ i)‖) :=
      Finset.le_sup' (fun i : Fin N ↦ ‖e.symm (ξ x₀) - e.symm (ζ i)‖) (Finset.mem_univ i₀)
    have h3 : Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin N ↦ ‖e.symm (ξ x₀) - e.symm (ζ i)‖) ≤ R_max :=
      Finset.le_sup' (fun x ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin N ↦ ‖e.symm (ξ x) - e.symm (ζ i)‖)) hx₀
    linarith
  let M : ℝ := (ε + (ε / δ) * R_max) / c_min
  have hM_pos : 0 < M := by
    refine div_pos ?_ hc_pos
    have h1 : 0 ≤ (ε / δ) * R_max := mul_nonneg (div_nonneg hε0.le hδ.le) hR_nn
    linarith
  refine ⟨M, hM_pos, ?_⟩
  intro y hyS lam s z α hfeas
  obtain ⟨hobj, hGf, hnorm, hlam, hα_nn, hs_nn⟩ := isZC2Feasible_iff.mp hfeas
  have hmem_F := hF_cover hyS
  simp only [Set.mem_iUnion] at hmem_F
  obtain ⟨x, hxF, hyU⟩ := hmem_F
  have hfy_neg : c_min ≤ -f t y (ξ x) := by
    have h1 : c_min ≤ -f t x.1 (ξ x) / 2 :=
      Finset.inf'_le (fun a ↦ -f t a.1 (ξ a) / 2) hxF
    have h2 : f t y (ξ x) < f t x.1 (ξ x) / 2 := hU_bound x y ⟨hyS, hyU⟩
    linarith
  have havg_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, s i :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun i _ ↦ hs_nn i)
  have hlam_le : lam ≤ ε / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  have havg_le : (N : ℝ)⁻¹ * ∑ i : Fin N, s i ≤ ε := by
    have hld : 0 ≤ lam * δ := mul_nonneg hlam hδ.le
    linarith
  obtain ⟨i₀, hi₀⟩ := exists_coord_le_of_avg_le havg_le
  have hGf_pt := G_f_add_coe_le_zero_iff.mp (hGf i₀ t) (ξ x) (hξ_mem x)
  have hdot : (-z i₀ t) ⬝ᵥ (ξ x - ζ i₀) ≤ dualNorm e (z i₀ t) * ‖e.symm (ξ x) - e.symm (ζ i₀)‖ := by
    have h1 := dotProduct_sub_le_dualNorm_mul e (-z i₀ t) (ξ x) (ζ i₀)
    rwa [dualNorm_neg] at h1
  have hdot_expand : (-z i₀ t) ⬝ᵥ (ξ x - ζ i₀) = z i₀ t ⬝ᵥ ζ i₀ - z i₀ t ⬝ᵥ ξ x := by
    rw [neg_dotProduct, dotProduct_sub]
    ring
  have hnorm_i₀ : ‖e.symm (ξ x) - e.symm (ζ i₀)‖ ≤ R_max := by
    have h1 : ‖e.symm (ξ x) - e.symm (ζ i₀)‖ ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ ‖e.symm (ξ x) - e.symm (ζ i)‖) :=
      Finset.le_sup' (fun i : Fin N ↦ ‖e.symm (ξ x) - e.symm (ζ i)‖) (Finset.mem_univ i₀)
    have h2 : Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin N ↦ ‖e.symm (ξ x) - e.symm (ζ i)‖) ≤ R_max :=
      Finset.le_sup' (fun a ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin N ↦ ‖e.symm (ξ a) - e.symm (ζ i)‖)) hxF
    exact h1.trans h2
  have hdual_le : dualNorm e (z i₀ t) ≤ ε / δ := by
    have h1 := hnorm i₀ t
    linarith
  have hprod_le : dualNorm e (z i₀ t) * ‖e.symm (ξ x) - e.symm (ζ i₀)‖ ≤ (ε / δ) * R_max :=
    mul_le_mul hdual_le hnorm_i₀ (norm_nonneg _) (div_nonneg hε0.le hδ.le)
  have hα_mul : α t * c_min ≤ ε + (ε / δ) * R_max := by
    have h1 : α t * c_min ≤ α t * (-f t y (ξ x)) :=
      mul_le_mul_of_nonneg_left hfy_neg (hα_nn t)
    linarith
  exact (le_div_iff₀ hc_pos).mpr hα_mul

/-- **Corollary 2 (repaired)**: if `S ⊆ ℝ^n` is compact, each `x ↦ f_t(x, ξ)` is continuous on
`S` for every `ξ ∈ Ξ`, and every uncertain constraint is active at every point of `S`
(`activeIdx Ξ f x = Set.univ` for all `x ∈ S`), then under `N ≥ 1`, `δ > 0`, and `ε > 0`, there
exists a uniform vector `M : Fin T → ℝ` with `0 < M t` such that every solution `(lam, s, z, α)`
of system (14) at any `x ∈ S` satisfies `α t ≤ M t` for all `t : Fin T`.

See `Papers/arxiv-2103.04790/Errata.lean` (`corollary2_counterexample`) for a concrete
counterexample showing that requiring `activeIdx Ξ f x = Set.univ` only on `Z_{C_2}` (rather than
on all of compact `S`) does not yield a uniform bound. -/
theorem corollary2_alpha_bounded [NeZero N] (e : E ≃ₗ[ℝ] (Fin m → ℝ))
    {S : Set (Fin n → ℝ)} (hS_comp : IsCompact S)
    {Ξ : Set (Fin m → ℝ)} {ζ : Fin N → (Fin m → ℝ)}
    {δ : ℝ} (hδ : 0 < δ)
    {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    (hf_cont : ∀ t : Fin T, ∀ ξ ∈ Ξ, ContinuousOn (fun x ↦ f t x ξ) S)
    (hactive : ∀ x ∈ S, activeIdx Ξ f x = Set.univ)
    {ε : ℝ} (hε0 : 0 < ε) :
    ∃ M : Fin T → ℝ, (∀ t : Fin T, 0 < M t) ∧
      ∀ x ∈ S, ∀ lam s z α, IsZC2Feasible e Ξ ζ δ f ε x lam s z α →
        ∀ t : Fin T, α t ≤ M t := by
  have hsingle : ∀ t : Fin T, ∃ M : ℝ, 0 < M ∧
      ∀ x ∈ S, ∀ lam s z α, IsZC2Feasible e Ξ ζ δ f ε x lam s z α → α t ≤ M := fun t ↦
    corollary2_alpha_bounded_single e hS_comp hδ t (hf_cont t)
      (fun x hx ↦ by rw [hactive x hx]; trivial) hε0
  choose M hM_pos hM_le using hsingle
  exact ⟨M, hM_pos, fun x hx lam s z α hfeas t ↦ hM_le t x hx lam s z α hfeas⟩

end Corollary2

/-! ### Theorem 2 and Remark 5: Convex outer relaxation `Z̃_{C_2}` and `T = 1` exactness -/

section Theorem2AndRemark5

variable {n m T N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem 2 (outer approximation)**: under `N ≥ 1`, `ζ i ∈ Ξ`, `0 ≤ δ`, and `ε < 1`, the
convex relaxation `Z̃_{C_2}` defined by system (24a)–(24c) outer-approximates `Z_{C_2}`:
`Z_C2 e Ξ ζ δ f ε ⊆ Z_C2_tilde e Ξ ζ δ f ε`. -/
theorem theorem2_Z_C2_subset_tilde [NeZero N] (e : E ≃ₗ[ℝ] (Fin m → ℝ))
    {Ξ : Set (Fin m → ℝ)} {ζ : Fin N → (Fin m → ℝ)} (hζ : ∀ i : Fin N, ζ i ∈ Ξ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    {ε : ℝ} (hε1 : ε < 1) :
    Z_C2 e Ξ ζ δ f ε ⊆ Z_C2_tilde e Ξ ζ δ f ε := by
  intro x hx
  obtain ⟨lam, s, z, α, hfeas⟩ := mem_Z_C2_iff.mp hx
  have hα_pos : ∀ t : Fin T, 0 < α t := corollary1_alpha_pos e hζ hδ hε1 hfeas
  obtain ⟨hobj, hGf, hnorm, _, _, hs_nn⟩ := isZC2Feasible_iff.mp hfeas
  rw [mem_Z_C2_tilde_iff]
  refine ⟨fun i t ↦ (α t)⁻¹ • z i t, fun i t ↦ (α t)⁻¹ * s i, fun t ↦ (α t)⁻¹,
    isZC2TildeFeasible_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i t
    have hinv_pos : 0 < (α t)⁻¹ := inv_pos.mpr (hα_pos t)
    rw [dualNorm_smul, abs_of_pos hinv_pos]
    have hsum : ∑ j : Fin N, (α t)⁻¹ * s j = (α t)⁻¹ * ∑ j : Fin N, s j :=
      (Finset.mul_sum _ _ _).symm
    rw [hsum]
    have hdual_mul : dualNorm e (z i t) * δ ≤ lam * δ :=
      mul_le_mul_of_nonneg_right (by linarith [hnorm i t]) hδ
    have hcomb : dualNorm e (z i t) * δ + (N : ℝ)⁻¹ * ∑ j : Fin N, s j ≤ ε := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb hinv_pos.le
    linarith
  · intro i t
    rw [G_f_add_coe_le_zero_iff]
    intro ξ hξ
    have hpt := G_f_add_coe_le_zero_iff.mp (hGf i t) ξ hξ
    have hinv_pos : 0 < (α t)⁻¹ := inv_pos.mpr (hα_pos t)
    have hmul := mul_le_mul_of_nonneg_left hpt hinv_pos.le
    rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hcancel : (α t)⁻¹ * (α t * f t x ξ) = f t x ξ := by
      rw [← mul_assoc, inv_mul_cancel₀ (hα_pos t).ne', one_mul]
    linarith
  · intro t
    exact inv_pos.mpr (hα_pos t)
  · intro i t
    exact mul_nonneg (inv_nonneg.mpr (hα_pos t).le) (hs_nn i)

/-- **Theorem 2 (convexity)**: under Assumption (A1) (`x ↦ f_t(x, ξ)` concave on `ℝ^n` for every
`ξ ∈ Ξ`) and `0 ≤ δ`, the outer relaxation `Z̃_{C_2}` is a convex subset of `ℝ^n`. -/
theorem theorem2_convex_Z_C2_tilde (e : E ≃ₗ[ℝ] (Fin m → ℝ))
    {Ξ : Set (Fin m → ℝ)} (ζ : Fin N → (Fin m → ℝ))
    {δ : ℝ} (hδ : 0 ≤ δ)
    {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    (hf_conc : ∀ t : Fin T, ∀ ξ ∈ Ξ, ConcaveOn ℝ Set.univ (fun x ↦ f t x ξ))
    (ε : ℝ) :
    Convex ℝ (Z_C2_tilde e Ξ ζ δ f ε) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  obtain ⟨v₁, q₁, α₁, hfeas₁⟩ := mem_Z_C2_tilde_iff.mp hx₁
  obtain ⟨v₂, q₂, α₂, hfeas₂⟩ := mem_Z_C2_tilde_iff.mp hx₂
  obtain ⟨hobj₁, hGf₁, hα₁, hq₁⟩ := isZC2TildeFeasible_iff.mp hfeas₁
  obtain ⟨hobj₂, hGf₂, hα₂, hq₂⟩ := isZC2TildeFeasible_iff.mp hfeas₂
  rw [mem_Z_C2_tilde_iff]
  refine ⟨fun i t ↦ a • v₁ i t + b • v₂ i t,
    fun i t ↦ a * q₁ i t + b * q₂ i t,
    fun t ↦ a * α₁ t + b * α₂ t,
    isZC2TildeFeasible_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i t
    have htri : dualNorm e (a • v₁ i t + b • v₂ i t) ≤
        a * dualNorm e (v₁ i t) + b * dualNorm e (v₂ i t) := by
      calc dualNorm e (a • v₁ i t + b • v₂ i t)
          ≤ dualNorm e (a • v₁ i t) + dualNorm e (b • v₂ i t) := dualNorm_add_le e _ _
        _ = |a| * dualNorm e (v₁ i t) + |b| * dualNorm e (v₂ i t) := by
            rw [dualNorm_smul, dualNorm_smul]
        _ = a * dualNorm e (v₁ i t) + b * dualNorm e (v₂ i t) := by
            rw [abs_of_nonneg ha, abs_of_nonneg hb]
    have htri_mul := mul_le_mul_of_nonneg_right htri hδ
    have hsum : ∑ j : Fin N, (a * q₁ j t + b * q₂ j t) =
        a * ∑ j : Fin N, q₁ j t + b * ∑ j : Fin N, q₂ j t := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum]
    have h1 := mul_le_mul_of_nonneg_left (hobj₁ i t) ha
    have h2 := mul_le_mul_of_nonneg_left (hobj₂ i t) hb
    linarith
  · intro i t
    rw [G_f_add_coe_le_zero_iff]
    intro ξ hξ
    have hp₁ := G_f_add_coe_le_zero_iff.mp (hGf₁ i t) ξ hξ
    have hp₂ := G_f_add_coe_le_zero_iff.mp (hGf₂ i t) ξ hξ
    have hconc := (hf_conc t ξ hξ).2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
    simp only [smul_eq_mul] at hconc
    rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hp₁ ha
    have h2 := mul_le_mul_of_nonneg_left hp₂ hb
    linarith
  · intro t
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, one_mul, zero_add]
      exact hα₂ t
    · have h1 : 0 < a * α₁ t := mul_pos ha_pos (hα₁ t)
      have h2 : 0 ≤ b * α₂ t := mul_nonneg hb (hα₂ t).le
      linarith
  · intro i t
    nlinarith [hq₁ i t, hq₂ i t]

/-- **Remark 5**: for a single uncertain constraint (`T = 1`), under `N ≥ 1`, `ζ i ∈ Ξ`, `0 ≤ δ`,
and `ε < 1`, the convex relaxation `Z̃_{C_2}` is exact: `Z_C2_tilde e Ξ ζ δ f ε = Z_C2 e Ξ ζ δ f ε`.
-/
theorem remark5_single_constraint_exact [NeZero N] (e : E ≃ₗ[ℝ] (Fin m → ℝ))
    {Ξ : Set (Fin m → ℝ)} {ζ : Fin N → (Fin m → ℝ)} (hζ : ∀ i : Fin N, ζ i ∈ Ξ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (f : Fin 1 → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    {ε : ℝ} (hε1 : ε < 1) :
    Z_C2_tilde e Ξ ζ δ f ε = Z_C2 e Ξ ζ δ f ε := by
  refine Set.Subset.antisymm ?_ (theorem2_Z_C2_subset_tilde e hζ hδ f hε1)
  intro x hx
  obtain ⟨v, q, α, hfeas⟩ := mem_Z_C2_tilde_iff.mp hx
  obtain ⟨hobj, hGf, hα_pos, hq_nn⟩ := isZC2TildeFeasible_iff.mp hfeas
  let a₀ : ℝ := α 0
  have ha₀_pos : 0 < a₀ := hα_pos 0
  have ha₀_inv_pos : 0 < a₀⁻¹ := inv_pos.mpr ha₀_pos
  let z : Fin N → Fin 1 → Fin m → ℝ := fun i _ ↦ a₀⁻¹ • v i 0
  let s : Fin N → ℝ := fun i ↦ a₀⁻¹ * q i 0
  let α' : Fin 1 → ℝ := fun _ ↦ a₀⁻¹
  let lam : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ dualNorm e (z i 0))
  rw [mem_Z_C2_iff]
  refine ⟨lam, s, z, α', isZC2Feasible_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin N ↦ dualNorm e (z i 0))
    have hlam_eq : lam = a₀⁻¹ * dualNorm e (v i₀ 0) := by
      dsimp only [lam]
      rw [hi₀]
      dsimp only [z]
      rw [dualNorm_smul, abs_of_pos ha₀_inv_pos]
    rw [hlam_eq]
    have hsum : ∑ j : Fin N, s j = a₀⁻¹ * ∑ j : Fin N, q j 0 :=
      (Finset.mul_sum _ _ _).symm
    rw [hsum]
    have hmul := mul_le_mul_of_nonneg_left (hobj i₀ 0) ha₀_inv_pos.le
    have hcancel : a₀⁻¹ * (ε * a₀) = ε := by
      rw [mul_comm ε a₀, ← mul_assoc, inv_mul_cancel₀ ha₀_pos.ne', one_mul]
    linarith
  · intro i t
    have ht : t = 0 := Fin.eq_zero t
    subst ht
    rw [G_f_add_coe_le_zero_iff]
    intro ξ hξ
    have hpt := G_f_add_coe_le_zero_iff.mp (hGf i 0) ξ hξ
    have hmul := mul_le_mul_of_nonneg_left hpt ha₀_inv_pos.le
    dsimp only [z, s, α']
    rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hcancel : a₀⁻¹ * a₀ = 1 := inv_mul_cancel₀ ha₀_pos.ne'
    linarith
  · intro i t
    have ht : t = 0 := Fin.eq_zero t
    subst ht
    have hle : dualNorm e (z i 0) ≤ lam :=
      Finset.le_sup' (fun j : Fin N ↦ dualNorm e (z j 0)) (Finset.mem_univ i)
    linarith
  · let i₀ : Fin N := ⟨0, NeZero.pos N⟩
    have h1 : 0 ≤ dualNorm e (z i₀ 0) := dualNorm_nonneg e (z i₀ 0)
    have h2 : dualNorm e (z i₀ 0) ≤ lam :=
      Finset.le_sup' (fun j : Fin N ↦ dualNorm e (z j 0)) (Finset.mem_univ i₀)
    linarith
  · intro _
    exact ha₀_inv_pos.le
  · intro i
    exact mul_nonneg ha₀_inv_pos.le (hq_nn i 0)

end Theorem2AndRemark5

/-! ### Non-degenerate joint witness (`n = m = T = N = 2`, `δ = 1 / 4`, `ε = 1 / 2`) -/

section Witness

/-- Non-degenerate joint witness on `n = 2, m = 2, T = 2, N = 2, δ = 1 / 4, ε = 1 / 2` with the
`ℓ∞` norm on `ℝ²`, compact decision box `S = [0, 1 / 2]²`, support box `Ξ = [0, 2]²`, two
quadratic-in-`ξ` affine-in-`x` uncertain constraints, and decision point `x₀ = (0, 0) ∈ S`:
simultaneously exhibits `x₀ ∉ Z_{C_1}`, `x₀ ∈ Z_{C_2}`, `x₀ ∈ Z_C`, `x₀ ∈ Z_D`,
`x₀ ∈ Z̃_{C_2}`, convexity of `Z̃_{C_2}`, and the uniform scaling bound of Corollary 2 over `S`. -/
theorem cvarApproximation_nondegenerate_witness :
    let e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := LinearEquiv.refl ℝ (Fin 2 → ℝ)
    let S : Set (Fin 2 → ℝ) := {x | ∀ k : Fin 2, 0 ≤ x k ∧ x k ≤ 1 / 2}
    let Ξ : Set (Fin 2 → ℝ) := {ξ | ∀ k : Fin 2, 0 ≤ ξ k ∧ ξ k ≤ 2}
    let ζ : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![1 / 2, 1 / 2]]
    let f : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ :=
      ![fun x ξ ↦ (ξ 0 - 2) ^ 2 + x 0 - 1, fun x ξ ↦ (ξ 1 - 2) ^ 2 + x 1 - 1]
    let x₀ : Fin 2 → ℝ := ![0, 0]
    x₀ ∈ S ∧
      x₀ ∉ Z_C1 Ξ f ∧
      x₀ ∈ Z_C2 e Ξ ζ (1 / 4) f (1 / 2) ∧
      x₀ ∈ Z_C e Ξ ζ (1 / 4) f (1 / 2) ∧
      x₀ ∈ Z_D e Ξ ζ (1 / 4) f (1 / 2) ∧
      x₀ ∈ Z_C2_tilde e Ξ ζ (1 / 4) f (1 / 2) ∧
      Convex ℝ (Z_C2_tilde e Ξ ζ (1 / 4) f (1 / 2)) ∧
      ∃ M : Fin 2 → ℝ, (∀ t : Fin 2, 0 < M t) ∧
        ∀ x ∈ S, ∀ lam s z α, IsZC2Feasible e Ξ ζ (1 / 4) f (1 / 2) x lam s z α →
          ∀ t : Fin 2, α t ≤ M t := by
  intro e S Ξ ζ f x₀
  have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> simp
  have hS_eq : S = Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) (1 / 2)) := by
    ext x; simp only [S, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]
  have hS_comp : IsCompact S := by
    rw [hS_eq]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hΞ_eq : Ξ = Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 2) := by
    ext ξ; simp only [Ξ, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]
  have hΞ_ne : Ξ.Nonempty := ⟨![0, 0], fun k ↦ by rcases hfin2 k with rfl | rfl <;> norm_num⟩
  have hΞ_closed : IsClosed Ξ := by
    rw [hΞ_eq]
    exact isClosed_set_pi fun _ _ ↦ isClosed_Icc
  have hΞ_conv : Convex ℝ Ξ := by
    rw [hΞ_eq]
    exact convex_pi fun _ _ ↦ convex_Icc 0 2
  have hζ : ∀ i : Fin 2, ζ i ∈ Ξ := fun i k ↦ by
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 k with rfl | rfl <;>
      simp [ζ] <;> norm_num
  have hsq_conv : ∀ a b u v : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (a * u + b * v - 2) ^ 2 ≤ a * (u - 2) ^ 2 + b * (v - 2) ^ 2 := by
    intro a b u v ha hb hab
    have hdiff : a * (u - 2) ^ 2 + b * (v - 2) ^ 2 - (a * u + b * v - 2) ^ 2 =
        a * b * (u - v) ^ 2 := by
      have hlin : a * u + b * v - 2 = a * (u - 2) + b * (v - 2) := by nlinarith
      rw [hlin]
      have h1 : a * (u - 2) ^ 2 + b * (v - 2) ^ 2 =
          (a + b) * (a * (u - 2) ^ 2 + b * (v - 2) ^ 2) := by rw [hab, one_mul]
      nlinarith [sq_nonneg (u - v)]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]
  have hf_conv : ∀ t : Fin 2, ∀ x : Fin 2 → ℝ, ConvexOn ℝ Ξ (f t x) := by
    intro t x
    refine ⟨hΞ_conv, fun ξ₁ _ ξ₂ _ a b ha hb hab ↦ ?_⟩
    rcases hfin2 t with rfl | rfl
    · simp only [f, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : a * (x 0 - 1) + b * (x 0 - 1) = x 0 - 1 := by rw [← add_mul, hab, one_mul]
      linarith [hsq_conv a b (ξ₁ 0) (ξ₂ 0) ha hb hab]
    · simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      have h1 : a * (x 1 - 1) + b * (x 1 - 1) = x 1 - 1 := by rw [← add_mul, hab, one_mul]
      linarith [hsq_conv a b (ξ₁ 1) (ξ₂ 1) ha hb hab]
  have hf_cont_ξ : ∀ t : Fin 2, ∀ x : Fin 2 → ℝ, ContinuousOn (f t x) Ξ := by
    intro t x
    rcases hfin2 t with rfl | rfl
    · exact (((continuous_apply 0).sub continuous_const).pow 2
        |>.add continuous_const |>.sub continuous_const).continuousOn
    · exact (((continuous_apply 1).sub continuous_const).pow 2
        |>.add continuous_const |>.sub continuous_const).continuousOn
  have hf_cont_x : ∀ t : Fin 2, ∀ ξ ∈ Ξ, ContinuousOn (fun x ↦ f t x ξ) S := by
    intro t ξ _
    rcases hfin2 t with rfl | rfl
    · exact ((continuous_const.add (continuous_apply 0)).sub continuous_const).continuousOn
    · exact ((continuous_const.add (continuous_apply 1)).sub continuous_const).continuousOn
  have hf_conc_x : ∀ t : Fin 2, ∀ ξ ∈ Ξ, ConcaveOn ℝ Set.univ (fun x ↦ f t x ξ) := by
    intro t ξ _
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b _ _ hab ↦ ?_⟩
    rcases hfin2 t with rfl | rfl
    · simp only [f, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    · simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      nlinarith
  have hactive : ∀ x ∈ S, activeIdx Ξ f x = Set.univ := by
    intro x hx
    ext t
    simp only [mem_activeIdx_iff, Set.mem_univ, iff_true]
    rcases hfin2 t with rfl | rfl
    · refine ⟨![2, 0], fun k ↦ by rcases hfin2 k with rfl | rfl <;> norm_num, ?_⟩
      simp only [f, Matrix.cons_val_zero]
      linarith [(hx 0).2]
    · refine ⟨![0, 2], fun k ↦ by rcases hfin2 k with rfl | rfl <;> norm_num, ?_⟩
      simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith [(hx 1).2]
  have hx₀_S : x₀ ∈ S := fun k ↦ by rcases hfin2 k with rfl | rfl <;> norm_num [x₀]
  have hx₀_not_C1 : x₀ ∉ Z_C1 Ξ f := by
    rw [mem_Z_C1_iff]
    push Not
    refine ⟨![2, 0], fun k ↦ by rcases hfin2 k with rfl | rfl <;> norm_num, 0, ?_⟩
    norm_num [f, x₀]
  have hdual_e0 : dualNorm e ![-1, 0] ≤ 1 := by
    rw [dualNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [Optimization.coordDotFunctional_apply, one_mul, Real.norm_eq_abs]
    have hdot : ![-1, 0] ⬝ᵥ e v = -(v 0) := by
      simp [e, dotProduct, Fin.sum_univ_two]
    rw [hdot, abs_neg]
    exact (Real.norm_eq_abs (v 0)).symm.trans_le (norm_le_pi_norm v 0)
  have hdual_e1 : dualNorm e ![0, -1] ≤ 1 := by
    rw [dualNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [Optimization.coordDotFunctional_apply, one_mul, Real.norm_eq_abs]
    have hdot : ![0, -1] ⬝ᵥ e v = -(v 1) := by
      simp [e, dotProduct, Fin.sum_univ_two]
    rw [hdot, abs_neg]
    exact (Real.norm_eq_abs (v 1)).symm.trans_le (norm_le_pi_norm v 1)
  have hx₀_C2 : x₀ ∈ Z_C2 e Ξ ζ (1 / 4) f (1 / 2) := by
    rw [mem_Z_C2_iff]
    refine ⟨1, ![0, 1 / 2], fun _ ↦ ![![-1, 0], ![0, -1]], ![1 / 2, 1 / 2],
      isZC2Feasible_iff.mpr ⟨?_, ?_, ?_, by norm_num, ?_, ?_⟩⟩
    · norm_num [Fin.sum_univ_two]
    · intro i t
      rw [G_f_add_coe_le_zero_iff]
      intro ξ _
      rcases hfin2 i with rfl | rfl <;> rcases hfin2 t with rfl | rfl
      · simp only [f, x₀, ζ, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        nlinarith [sq_nonneg (ξ 0 - 1)]
      · simp only [f, x₀, ζ, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        nlinarith [sq_nonneg (ξ 1 - 1)]
      · simp only [f, x₀, ζ, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        nlinarith [sq_nonneg (ξ 0 - 1)]
      · simp only [f, x₀, ζ, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        nlinarith [sq_nonneg (ξ 1 - 1)]
    · intro i t
      rcases hfin2 t with rfl | rfl
      · simp only [Matrix.cons_val_zero]; linarith [hdual_e0]
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [hdual_e1]
    · intro t; rcases hfin2 t with rfl | rfl <;> norm_num
    · intro i; rcases hfin2 i with rfl | rfl <;> norm_num
  have hZC_eq : Z_C e Ξ ζ (1 / 4) f (1 / 2) =
      Z_C1 Ξ f ∪ Z_C2 e Ξ ζ (1 / 4) f (1 / 2) :=
    proposition1_Z_C_eq_union e hΞ_ne hΞ_closed hΞ_conv hζ (by norm_num) hf_conv hf_cont_ξ
      (by norm_num) (by norm_num)
  have hx₀_C : x₀ ∈ Z_C e Ξ ζ (1 / 4) f (1 / 2) := by
    rw [hZC_eq]
    exact Or.inr hx₀_C2
  have hx₀_D : x₀ ∈ Z_D e Ξ ζ (1 / 4) f (1 / 2) :=
    Z_C_subset_Z_D e hΞ_ne hΞ_closed hΞ_conv ζ (1 / 4) hf_conv hf_cont_ξ (by norm_num) hx₀_C
  have hx₀_tilde : x₀ ∈ Z_C2_tilde e Ξ ζ (1 / 4) f (1 / 2) :=
    theorem2_Z_C2_subset_tilde e hζ (by norm_num) f (by norm_num) hx₀_C2
  have hconv_tilde : Convex ℝ (Z_C2_tilde e Ξ ζ (1 / 4) f (1 / 2)) :=
    theorem2_convex_Z_C2_tilde e ζ (by norm_num) hf_conc_x (1 / 2)
  have hcor2 := corollary2_alpha_bounded (ζ := ζ) (δ := 1 / 4) (ε := 1 / 2)
    e hS_comp (by norm_num) hf_cont_x hactive (by norm_num)
  exact ⟨hx₀_S, hx₀_not_C1, hx₀_C2, hx₀_C, hx₀_D, hx₀_tilde, hconv_tilde, hcor2⟩

end Witness

end Papers.arxiv_2103_04790

end
