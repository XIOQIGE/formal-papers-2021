module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "A continuous version of
   multiple zeta functions and multiple zeta values", arXiv:2111.15062,
   https://arxiv.org/abs/2111.15062, DOI: https://doi.org/10.5802/crmath.440. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_15062.MeromorphicExpansion

/-!
# Global Meromorphic Continuation of Continuous Multiple Zeta Functions

This module completes the proof of the repaired Proposition `\label{ac}` and Theorem `\label{cmzv}`
of Jiangtao Li's paper `"A continuous version of multiple zeta functions and multiple zeta values"`
(`arXiv:2111.15062v2`, `main.tex`, v2 lines 120–125 and 267–313)
under standard Lean axioms.

Starting from the finite pole-term expansions `exists_sigma_poleExpansion` and complex analytic
uniqueness `eqOn_sigmaHalfSpace_sdiff_poles` in `Papers/arxiv_2111_15062/MeromorphicExpansion.lean`,
we glue truncations across all half-spaces `sigmaHalfSpace σ N`, establish local quotient
representations with only simple poles along `sigmaPoleHyperplanesAt σ s₀`, and sum over
$\sigma \in S_r$ to obtain the global meromorphic continuation of $\zeta^{\mathcal{C}}$ with only
simple poles along `cmzvPoleSet r`.

## Main declarations

- `Papers.arxiv_2111_15062.contMZVSimplexCont`: global meromorphic continuation of each
  permutation-chamber integral $I_\sigma$.
- `Papers.arxiv_2111_15062.contMZVSimplexCont_eq_of_mem_cmzvConvRegion`: agreement with
  `contMZVSimplexIntegral σ` on `cmzvConvRegion r`.
- `Papers.arxiv_2111_15062.analyticOnNhd_contMZVSimplexCont`: holomorphicity on
  `(sigmaTruePoleSet σ)ᶜ`.
- `Papers.arxiv_2111_15062.contMZVSimplexCont_meromorphic_simplePoles`: local quotient
  representation with only simple poles along `sigmaPoleHyperplanesAt σ s₀`.
- `Papers.arxiv_2111_15062.contMZVCont`: global meromorphic continuation of $\zeta^{\mathcal{C}}$.
- `Papers.arxiv_2111_15062.contMZVCont_eq_contMZV`: agreement with `contMZV` on
  `cmzvConvRegion r`.
- `Papers.arxiv_2111_15062.analyticOnNhd_contMZVCont`: holomorphicity on `(cmzvPoleSet r)ᶜ`.
- `Papers.arxiv_2111_15062.contMZVCont_meromorphic_simplePoles`: local quotient representation
  with only simple poles along `cmzvPoleHyperplanesAt s₀`.
- `Papers.arxiv_2111_15062.contMZVCont_unique`, `Papers.arxiv_2111_15062.contMZVCont_singleton`:
  uniqueness of analytic continuation and depth-$1$ exact evaluation $(s - 1)^{-1}$.

## Source correspondence

- Repaired Proposition `\label{ac}` (`v2 lines 267–308`): `contMZVSimplexCont`,
  `contMZVSimplexCont_eq_of_mem_cmzvConvRegion`, `analyticOnNhd_contMZVSimplexCont`,
  `contMZVSimplexCont_meromorphic_simplePoles`.
- Theorem `\label{cmzv}` (`v2 lines 120–125`, `310`): `contMZVCont`, `contMZVCont_eq_contMZV`,
  `analyticOnNhd_contMZVCont`, `contMZVCont_meromorphic_simplePoles`, `contMZVCont_unique`.

## Formalization Notes

See `Papers/arxiv_2111_15062/README.md` and `prop_ac_literal_counterexample` in
`Papers/arxiv_2111_15062/MeromorphicContinuation.lean` regarding the pole-set formula in
Proposition `\label{ac}`.
-/

public section

namespace Papers.arxiv_2111_15062

open Filter MeasureTheory Metric Set Topology

/-! ### Global Meromorphic Continuations (Proposition `\label{ac}` and Theorem `\label{cmzv}`) -/

section GlobalContinuation

private lemma list_mul_sum' {α : Type*} [NonUnitalNonAssocSemiring α] (c : α) (l : List α) :
    c * l.sum = (l.map (c * ·)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [mul_add, ih]

private noncomputable def sigmaApprox {r : ℕ} (σ : Equiv.Perm (Fin r)) (N : ℕ)
    (s : Fin r → ℂ) : ℂ :=
  evalPoleTerms (exists_sigma_poleExpansion σ N).choose s 0

private lemma sigmaApprox_eq_on_conv {r : ℕ} (σ : Equiv.Perm (Fin r)) (N : ℕ)
    {s : Fin r → ℂ} (hs : s ∈ cmzvConvRegion r) :
    sigmaApprox σ N s = contMZVSimplexIntegral σ s :=
  ((exists_sigma_poleExpansion σ N).choose_spec.2.2 s hs).symm

private lemma analyticOnNhd_sigmaApprox {r : ℕ} (σ : Equiv.Perm (Fin r)) (N : ℕ) :
    AnalyticOnNhd ℂ (sigmaApprox σ N) (sigmaHalfSpace σ N \ sigmaTruePoleSet σ) := by
  intro s hs
  have hspec := (exists_sigma_poleExpansion σ N).choose_spec
  let terms := (exists_sigma_poleExpansion σ N).choose
  rw [show sigmaApprox σ N =
      fun z ↦ (terms.map fun t ↦ t.num (z, 0) * ∏ h ∈ t.poles, (tailLinear h.1 h.2 z)⁻¹).sum from
    funext fun z ↦ evalPoleTerms_def terms z 0]
  have hlist : ∀ l : List (PoleTerm r),
      (∀ t ∈ l, AnalyticAt ℂ (fun z ↦ t.num (z, 0)) s) →
      (∀ t ∈ l, ∀ h ∈ t.poles, tailLinear h.1 h.2 s ≠ 0) →
      AnalyticAt ℂ
        (fun z ↦ (l.map fun t ↦ t.num (z, 0) * ∏ h ∈ t.poles, (tailLinear h.1 h.2 z)⁻¹).sum) s := by
    intro l
    induction l with
    | nil => intro _ _; simpa using analyticAt_const
    | cons t ts ih =>
      intro han hne
      simp only [List.map_cons, List.sum_cons]
      refine ((han t List.mem_cons_self).mul ?_).add
        (ih (fun x hx ↦ han x (List.mem_cons_of_mem _ hx))
          (fun x hx ↦ hne x (List.mem_cons_of_mem _ hx)))
      exact Finset.analyticAt_fun_prod _ fun h hh ↦
        (analyticAt_tailLinear h.1 h.2 s).inv (hne t List.mem_cons_self h hh)
  refine hlist terms (fun t ht ↦ hspec.1 t ht s hs.1) fun t ht h hh hzero ↦ ?_
  rcases hspec.2.1 t ht h hh with ⟨q, k, h1, h2⟩
  apply hs.2
  refine mem_sigmaTruePoleSet_iff.mpr ⟨q, k, ?_⟩
  rw [← tailLinear_eq_sigmaYExponent_add σ q k s, h1, h2]
  exact hzero

private lemma sigmaApprox_congr {r : ℕ} (σ : Equiv.Perm (Fin r)) {N₁ N₂ : ℕ} (hle : N₁ ≤ N₂) :
    Set.EqOn (sigmaApprox σ N₁) (sigmaApprox σ N₂) (sigmaHalfSpace σ N₁ \ sigmaTruePoleSet σ) := by
  have hsub : sigmaHalfSpace σ N₁ \ sigmaTruePoleSet σ ⊆
      sigmaHalfSpace σ N₂ \ sigmaTruePoleSet σ := by
    intro s hs
    refine ⟨mem_sigmaHalfSpace_iff.mpr fun p ↦ ?_, hs.2⟩
    have hcast : (N₁ : ℝ) ≤ (N₂ : ℝ) := Nat.cast_le.mpr hle
    linarith [mem_sigmaHalfSpace_iff.mp hs.1 p]
  exact eqOn_sigmaHalfSpace_sdiff_poles σ N₁ (analyticOnNhd_sigmaApprox σ N₁)
    ((analyticOnNhd_sigmaApprox σ N₂).mono hsub)
    (fun s hs ↦ (sigmaApprox_eq_on_conv σ N₁ hs).trans (sigmaApprox_eq_on_conv σ N₂ hs).symm)

private noncomputable def sigmaTruncOrder {r : ℕ} (σ : Equiv.Perm (Fin r))
    (s : Fin r → ℂ) : ℕ :=
  Finset.univ.fold max 0 fun p : Fin r ↦ Nat.floor (max 0 (-(sigmaYExponent σ p s).re)) + 1

private lemma mem_sigmaHalfSpace_truncOrder {r : ℕ} (σ : Equiv.Perm (Fin r))
    (s : Fin r → ℂ) : s ∈ sigmaHalfSpace σ (sigmaTruncOrder σ s) :=
  mem_sigmaHalfSpace_iff.mpr fun p ↦ by
    have hle : Nat.floor (max 0 (-(sigmaYExponent σ p s).re)) + 1 ≤ sigmaTruncOrder σ s :=
      (Finset.le_fold_max (s := (Finset.univ : Finset (Fin r))) (b := 0)
        (f := fun q : Fin r ↦ Nat.floor (max 0 (-(sigmaYExponent σ q s).re)) + 1) _).mpr
        (Or.inr ⟨p, Finset.mem_univ p, le_rfl⟩)
    have hlt : max 0 (-(sigmaYExponent σ p s).re) <
        ((Nat.floor (max 0 (-(sigmaYExponent σ p s).re)) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_floor_add_one _
    have hcast :
        ((Nat.floor (max 0 (-(sigmaYExponent σ p s).re)) + 1 : ℕ) : ℝ) ≤
          (sigmaTruncOrder σ s : ℝ) := Nat.cast_le.mpr hle
    linarith [le_max_right 0 (-(sigmaYExponent σ p s).re)]

/-- Global meromorphic continuation of the permutation-chamber integral $I_\sigma(s)$ to
$\mathbb{C}^r$ (repaired Proposition `\label{ac}`). -/
noncomputable def contMZVSimplexCont {r : ℕ} (σ : Equiv.Perm (Fin r)) (s : Fin r → ℂ) : ℂ :=
  sigmaApprox σ (sigmaTruncOrder σ s) s

private lemma contMZVSimplexCont_eq_sigmaApprox {r : ℕ} (σ : Equiv.Perm (Fin r)) (N : ℕ)
    {s : Fin r → ℂ} (hs : s ∈ sigmaHalfSpace σ N \ sigmaTruePoleSet σ) :
    contMZVSimplexCont σ s = sigmaApprox σ N s := by
  let M : ℕ := max N (sigmaTruncOrder σ s)
  have h1 : sigmaApprox σ (sigmaTruncOrder σ s) s = sigmaApprox σ M s :=
    sigmaApprox_congr σ (le_max_right N _) ⟨mem_sigmaHalfSpace_truncOrder σ s, hs.2⟩
  have h2 : sigmaApprox σ N s = sigmaApprox σ M s :=
    sigmaApprox_congr σ (le_max_left N _) hs
  exact h1.trans h2.symm

/-- Agreement of `contMZVSimplexCont σ` with the chamber integral `contMZVSimplexIntegral σ` on
the convergence region `cmzvConvRegion r`. -/
theorem contMZVSimplexCont_eq_of_mem_cmzvConvRegion {r : ℕ} (σ : Equiv.Perm (Fin r))
    {s : Fin r → ℂ} (hs : s ∈ cmzvConvRegion r) :
    contMZVSimplexCont σ s = contMZVSimplexIntegral σ s :=
  sigmaApprox_eq_on_conv σ (sigmaTruncOrder σ s) hs

/-- Holomorphicity of `contMZVSimplexCont σ` away from the true chamber pole locus
`sigmaTruePoleSet σ` (repaired Proposition `\label{ac}`). -/
theorem analyticOnNhd_contMZVSimplexCont {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    AnalyticOnNhd ℂ (contMZVSimplexCont σ) (sigmaTruePoleSet σ)ᶜ := by
  intro s₀ hs₀
  let N := sigmaTruncOrder σ s₀
  have hmem : s₀ ∈ sigmaHalfSpace σ N \ sigmaTruePoleSet σ :=
    ⟨mem_sigmaHalfSpace_truncOrder σ s₀, hs₀⟩
  have hopen : IsOpen (sigmaHalfSpace σ N \ sigmaTruePoleSet σ) :=
    (isOpen_sigmaHalfSpace σ N).sdiff (isClosed_sigmaTruePoleSet σ)
  refine (analyticOnNhd_sigmaApprox σ N s₀ hmem).congr ?_
  filter_upwards [hopen.mem_nhds hmem] with s hs
  exact (contMZVSimplexCont_eq_sigmaApprox σ N hs).symm

/-- Local meromorphic representation with only simple poles for `contMZVSimplexCont σ` at every
point $s_0 \in \mathbb{C}^r$ (repaired Proposition `\label{ac}`). -/
theorem contMZVSimplexCont_meromorphic_simplePoles {r : ℕ} (σ : Equiv.Perm (Fin r))
    (s₀ : Fin r → ℂ) :
    ∃ (U : Set (Fin r → ℂ)) (g : (Fin r → ℂ) → ℂ),
      IsOpen U ∧ s₀ ∈ U ∧ AnalyticAt ℂ g s₀ ∧
      ∀ s ∈ U,
        (∏ h ∈ sigmaPoleHyperplanesAt σ s₀,
          ((∑ j ∈ Finset.Ici h.1, s j) - (h.2 : ℂ))) ≠ 0 →
        contMZVSimplexCont σ s =
          g s / ∏ h ∈ sigmaPoleHyperplanesAt σ s₀,
            ((∑ j ∈ Finset.Ici h.1, s j) - (h.2 : ℂ)) := by
  let N := sigmaTruncOrder σ s₀
  let H₀ := sigmaPoleHyperplanesAt σ s₀
  obtain ⟨ρ, hρ_pos, hball_iff⟩ := exists_ball_sigmaTruePoleSet_iff σ s₀
  let U : Set (Fin r → ℂ) := sigmaHalfSpace σ N ∩ ball s₀ ρ
  have hU_open : IsOpen U := (isOpen_sigmaHalfSpace σ N).inter isOpen_ball
  have hs₀_U : s₀ ∈ U := ⟨mem_sigmaHalfSpace_truncOrder σ s₀, mem_ball_self hρ_pos⟩
  let terms := (exists_sigma_poleExpansion σ N).choose
  have hspec := (exists_sigma_poleExpansion σ N).choose_spec
  let gTerm : PoleTerm r → (Fin r → ℂ) → ℂ := fun t s ↦
    (∏ h ∈ H₀ \ (t.poles ∩ H₀), tailLinear h.1 h.2 s) *
      t.num (s, 0) *
      (∏ h ∈ t.poles \ H₀, (tailLinear h.1 h.2 s)⁻¹)
  let g : (Fin r → ℂ) → ℂ := fun s ↦ (terms.map fun t ↦ gTerm t s).sum
  have hg_an : AnalyticAt ℂ g s₀ := by
    have hlist : ∀ l : List (PoleTerm r),
        (∀ t ∈ l, AnalyticAt ℂ (gTerm t) s₀) →
        AnalyticAt ℂ (fun s ↦ (l.map fun t ↦ gTerm t s).sum) s₀ := by
      intro l
      induction l with
      | nil => intro _; simpa using analyticAt_const
      | cons t ts ih =>
        intro hl
        simp only [List.map_cons, List.sum_cons]
        exact (hl t List.mem_cons_self).add (ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
    refine hlist terms fun t ht ↦ ?_
    refine ((Finset.analyticAt_fun_prod _ fun h _ ↦ analyticAt_tailLinear h.1 h.2 s₀).mul
      (hspec.1 t ht s₀ (mem_sigmaHalfSpace_truncOrder σ s₀))).mul ?_
    refine Finset.analyticAt_fun_prod _ fun h hh ↦ (analyticAt_tailLinear h.1 h.2 s₀).inv ?_
    intro hzero
    rcases Finset.mem_sdiff.mp hh with ⟨hh_t, hh_not⟩
    rcases hspec.2.1 t ht h hh_t with ⟨q, k, h1, h2⟩
    exact hh_not (mem_sigmaPoleHyperplanesAt_iff.mpr
      ⟨⟨q, k, h1, h2⟩, sub_eq_zero.mp ((tailLinear_def h.1 h.2 s₀).symm.trans hzero)⟩)
  refine ⟨U, g, hU_open, hs₀_U, hg_an, fun s hs hP_ne ↦ ?_⟩
  have hs_not_pole : s ∉ sigmaTruePoleSet σ := by
    intro hmem
    rcases (hball_iff s hs.2).mp hmem with ⟨h, hh, hzero⟩
    exact hP_ne (Finset.prod_eq_zero hh ((tailLinear_def h.1 h.2 s).symm.trans hzero))
  rw [contMZVSimplexCont_eq_sigmaApprox σ N ⟨hs.1, hs_not_pole⟩, eq_div_iff hP_ne]
  have hP_eq : (∏ h ∈ H₀, ((∑ j ∈ Finset.Ici h.1, s j) - (h.2 : ℂ))) =
      ∏ h ∈ H₀, tailLinear h.1 h.2 s :=
    Finset.prod_congr rfl fun h _ ↦ (tailLinear_def h.1 h.2 s).symm
  rw [hP_eq]
  simp only [sigmaApprox, evalPoleTerms_def, g, terms]
  rw [mul_comm, list_mul_sum', List.map_map]
  congr 1
  refine List.map_congr_left fun t _ ↦ ?_
  have hH₀_split :
      (∏ h ∈ H₀, tailLinear h.1 h.2 s) =
      (∏ h ∈ H₀ \ (t.poles ∩ H₀), tailLinear h.1 h.2 s) *
        (∏ h ∈ t.poles ∩ H₀, tailLinear h.1 h.2 s) := by
    rw [← Finset.prod_union disjoint_sdiff_self_left,
      Finset.sdiff_union_of_subset Finset.inter_subset_right]
  have ht_split :
      (∏ h ∈ t.poles, (tailLinear h.1 h.2 s)⁻¹) =
      (∏ h ∈ t.poles \ H₀, (tailLinear h.1 h.2 s)⁻¹) *
        (∏ h ∈ t.poles ∩ H₀, (tailLinear h.1 h.2 s)⁻¹) := by
    rw [← Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2), Finset.sdiff_union_inter]
  have hcancel :
      (∏ h ∈ t.poles ∩ H₀, (tailLinear h.1 h.2 s)⁻¹) *
        (∏ h ∈ t.poles ∩ H₀, tailLinear h.1 h.2 s) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun h hh ↦ inv_mul_cancel₀ fun hzero ↦ ?_
    exact hP_ne (Finset.prod_eq_zero (Finset.mem_inter.mp hh).2
      ((tailLinear_def h.1 h.2 s).symm.trans hzero))
  dsimp only [Function.comp_apply, gTerm]
  rw [hH₀_split, ht_split]
  linear_combination (t.num (s, 0) * (∏ h ∈ H₀ \ (t.poles ∩ H₀), tailLinear h.1 h.2 s) *
    (∏ h ∈ t.poles \ H₀, (tailLinear h.1 h.2 s)⁻¹)) * hcancel

/-- Global meromorphic continuation of the continuous multiple zeta function
$\zeta^{\mathcal{C}}(s_1, \dots, s_r)$ to $\mathbb{C}^r$ (Theorem `\label{cmzv}`). -/
noncomputable def contMZVCont {r : ℕ} (s : Fin r → ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin r), contMZVSimplexCont σ s

/-- Definitional characterization of `contMZVCont`. -/
lemma contMZVCont_def {r : ℕ} (s : Fin r → ℂ) :
    contMZVCont s = ∑ σ : Equiv.Perm (Fin r), contMZVSimplexCont σ s := by rfl

/-- Agreement of `contMZVCont` with `contMZV` on the convergence region `cmzvConvRegion r`
(Theorem `\label{cmzv}`). -/
theorem contMZVCont_eq_contMZV {r : ℕ} {s : Fin r → ℂ} (hs : s ∈ cmzvConvRegion r) :
    contMZVCont s = contMZV s := by
  rw [contMZVCont_def, contMZV_eq_sum_contMZVSimplexIntegral hs]
  exact Finset.sum_congr rfl fun σ _ ↦ contMZVSimplexCont_eq_of_mem_cmzvConvRegion σ hs

/-- Holomorphicity of `contMZVCont` on `(cmzvPoleSet r)ᶜ` (Theorem `\label{cmzv}`). -/
theorem analyticOnNhd_contMZVCont (r : ℕ) :
    AnalyticOnNhd ℂ (contMZVCont (r := r)) (cmzvPoleSet r)ᶜ := by
  intro s hs
  rw [show (contMZVCont (r := r)) = fun z ↦ ∑ σ : Equiv.Perm (Fin r), contMZVSimplexCont σ z
    from funext contMZVCont_def]
  refine Finset.analyticAt_fun_sum _ fun σ _ ↦ ?_
  exact analyticOnNhd_contMZVSimplexCont σ s fun hmem ↦
    hs (sigmaTruePoleSet_subset_cmzvPoleSet σ hmem)

/-- Global meromorphic continuation of $\zeta^{\mathcal{C}}$ with only simple poles along
`cmzvPoleHyperplanesAt s₀` at every $s_0 \in \mathbb{C}^r$ (Theorem `\label{cmzv}`). -/
theorem contMZVCont_meromorphic_simplePoles {r : ℕ} (s₀ : Fin r → ℂ) :
    ∃ (U : Set (Fin r → ℂ)) (g : (Fin r → ℂ) → ℂ),
      IsOpen U ∧ s₀ ∈ U ∧ AnalyticAt ℂ g s₀ ∧
      ∀ s ∈ U,
        (∏ h ∈ cmzvPoleHyperplanesAt s₀,
          ((∑ j ∈ Finset.Ici h.1, s j) - (h.2 : ℂ))) ≠ 0 →
        contMZVCont s =
          g s / ∏ h ∈ cmzvPoleHyperplanesAt s₀,
            ((∑ j ∈ Finset.Ici h.1, s j) - (h.2 : ℂ)) := by
  choose Uσ gσ hUσ_open hs₀_Uσ hgσ_an hσ_eq using
    fun σ : Equiv.Perm (Fin r) ↦ contMZVSimplexCont_meromorphic_simplePoles σ s₀
  let U : Set (Fin r → ℂ) := ⋂ σ : Equiv.Perm (Fin r), Uσ σ
  have hU_open : IsOpen U := isOpen_iInter_of_finite hUσ_open
  have hs₀_U : s₀ ∈ U := Set.mem_iInter.mpr hs₀_Uσ
  let H := cmzvPoleHyperplanesAt s₀
  let g : (Fin r → ℂ) → ℂ := fun s ↦
    ∑ σ : Equiv.Perm (Fin r),
      gσ σ s * ∏ h ∈ H \ sigmaPoleHyperplanesAt σ s₀, tailLinear h.1 h.2 s
  have hg_an : AnalyticAt ℂ g s₀ :=
    Finset.analyticAt_fun_sum _ fun σ _ ↦
      (hgσ_an σ).mul (Finset.analyticAt_fun_prod _ fun h _ ↦ analyticAt_tailLinear h.1 h.2 s₀)
  refine ⟨U, g, hU_open, hs₀_U, hg_an, fun s hs hP_ne ↦ ?_⟩
  rw [contMZVCont_def, eq_div_iff hP_ne, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsub : sigmaPoleHyperplanesAt σ s₀ ⊆ H :=
    sigmaPoleHyperplanesAt_subset_cmzvPoleHyperplanesAt σ s₀
  have hsplit :
      (∏ h ∈ H, ((∑ j ∈ Finset.Ici h.1, s j) - (h.2 : ℂ))) =
      (∏ h ∈ sigmaPoleHyperplanesAt σ s₀, ((∑ j ∈ Finset.Ici h.1, s j) - (h.2 : ℂ))) *
        ∏ h ∈ H \ sigmaPoleHyperplanesAt σ s₀, tailLinear h.1 h.2 s := by
    have htl :
        (∏ h ∈ H \ sigmaPoleHyperplanesAt σ s₀, tailLinear h.1 h.2 s) =
        ∏ h ∈ H \ sigmaPoleHyperplanesAt σ s₀, ((∑ j ∈ Finset.Ici h.1, s j) - (h.2 : ℂ)) :=
      Finset.prod_congr rfl fun h _ ↦ tailLinear_def h.1 h.2 s
    rw [htl, ← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
  have hPσ_ne :
      (∏ h ∈ sigmaPoleHyperplanesAt σ s₀, ((∑ j ∈ Finset.Ici h.1, s j) - (h.2 : ℂ))) ≠ 0 :=
    fun h0 ↦ hP_ne (by rw [hsplit, h0, zero_mul])
  rw [hσ_eq σ s (Set.mem_iInter.mp hs σ) hPσ_ne, hsplit]
  field_simp [hPσ_ne]

/-- Uniqueness of the analytic continuation of $\zeta^{\mathcal{C}}$ on `(cmzvPoleSet r)ᶜ`. -/
theorem contMZVCont_unique {r : ℕ} {F : (Fin r → ℂ) → ℂ}
    (hF_an : AnalyticOnNhd ℂ F (cmzvPoleSet r)ᶜ)
    (hF_eq : Set.EqOn F (contMZV (r := r)) (cmzvConvRegion r)) :
    Set.EqOn F (contMZVCont (r := r)) (cmzvPoleSet r)ᶜ := by
  have hcompl : (cmzvPoleSet r)ᶜ = Set.univ \ cmzvPoleSet r := by ext; simp
  rw [hcompl] at hF_an ⊢
  have hx₀_conv : (fun _ : Fin r ↦ (2 : ℂ)) ∈ cmzvConvRegion r := two_mem_cmzvConvRegion r
  have hx₀_not_pole : (fun _ : Fin r ↦ (2 : ℂ)) ∉ cmzvPoleSet r := by
    intro hmem
    rcases mem_cmzvPoleSet_iff.mp hmem with ⟨a, n, han⟩
    have hre := congrArg Complex.re han
    simp only [Finset.sum_const, Fin.card_Ici, nsmul_eq_mul, Complex.mul_re,
      Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.sub_re] at hre
    have hpos : (0 : ℝ) < ((r - a.1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt a.isLt
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have heq : F =ᶠ[𝓝 (fun _ : Fin r ↦ (2 : ℂ))] contMZVCont := by
    filter_upwards [(isOpen_cmzvConvRegion r).mem_nhds hx₀_conv] with s hs
    exact (hF_eq hs).trans (contMZVCont_eq_contMZV hs).symm
  exact eqOn_of_convex_sdiff_countable_hyperplanes isOpen_univ convex_univ
    (isClosed_cmzvPoleSet r) line_inter_cmzvPoleSet_countable hF_an
    (by simpa [← hcompl] using analyticOnNhd_contMZVCont r) ⟨trivial, hx₀_not_pole⟩ heq

/-- Depth-$1$ exact evaluation of `contMZVCont`: for every $s \in \mathbb{C}$ away from
`cmzvPoleSet 1` (i.e. $s \notin \{1, 0, -1, \dots\}$), $\zeta^{\mathcal{C}}(s) = (s - 1)^{-1}$. -/
theorem contMZVCont_singleton {s : ℂ} (hs : (fun _ : Fin 1 ↦ s) ∉ cmzvPoleSet 1) :
    contMZVCont (fun _ : Fin 1 ↦ s) = (s - 1)⁻¹ := by
  let F : (Fin 1 → ℂ) → ℂ := fun z ↦ (z 0 - 1)⁻¹
  have hF_an : AnalyticOnNhd ℂ F (cmzvPoleSet 1)ᶜ := fun z hz ↦ by
    have hne : z 0 - 1 ≠ 0 := fun h0 ↦ by
      apply hz
      refine mem_cmzvPoleSet_iff.mpr ⟨0, 0, ?_⟩
      simp [sub_eq_zero.mp h0]
    exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).analyticAt z).sub
      analyticAt_const).inv hne
  have hF_eq : Set.EqOn F (contMZV (r := 1)) (cmzvConvRegion 1) := fun z hz ↦ by
    have hz1 : 1 < (z 0).re := by
      have h0 := (mem_cmzvConvRegion_iff.mp hz) 0
      simpa using h0
    have hz_eq : z = fun _ : Fin 1 ↦ z 0 := funext fun i ↦ by fin_cases i; rfl
    conv_rhs => rw [hz_eq]
    rw [contMZV_singleton hz1]
  exact (contMZVCont_unique hF_an hF_eq hs).symm

end GlobalContinuation

end Papers.arxiv_2111_15062
