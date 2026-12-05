module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Liwei Zhang, "Stability for
   Constrained Minimax Optimization", arXiv:2111.05680v1, https://arxiv.org/abs/2111.05680.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05680.KojimaGenEq

import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Directional Linearization of the Kojima Map and Converse `(c) ⟹ (d)`

Formalizes the positively homogeneous directional derivative `kojimaDirDeriv` (`DF₀`) of the
Kojima map and completes the equivalence `(c) \iff (d)` of Theorem `\label{th:sR}` in Dai and
Zhang (2021, `arXiv:2111.05680v1`) under $C^2$ regularity.

## Main declarations

- `posDirDeriv`, `negDirDeriv`, `dirPosPart`, `kojimaDirDeriv`: directional linearization `DF₀`.
- `isStronglyRegular_of_isLocalLipschitzHomeoAt_kojimaMap`: `(c) \implies (d)` of `\label{th:sR}`.
- `isLocalLipschitzHomeoAt_kojimaMap_iff_isStronglyRegular`: `(c) \iff (d)` of `\label{th:sR}`.
-/

public section

open Filter Set
open scoped Topology BigOperators NNReal Pointwise ContDiff

namespace Papers.arxiv_2111_05680

/-! ### 1. Directional Linearization `DF₀` -/

section DirectionalDerivative

/-- Coordinatewise directional derivative of `posPart` at `wStar` in direction `dw`. -/
noncomputable def posDirDeriv {ι : Type*} (wStar dw : ι → ℝ) : ι → ℝ :=
  fun i ↦ if 0 < wStar i then dw i else if wStar i < 0 then 0 else max 0 (dw i)

/-- Definitional unfolding of `posDirDeriv`. -/
theorem posDirDeriv_def {ι : Type*} (wStar dw : ι → ℝ) : posDirDeriv wStar dw =
    fun i ↦ if 0 < wStar i then dw i else if wStar i < 0 then 0 else max 0 (dw i) := by rfl

@[simp, grind =] theorem posDirDeriv_apply {ι : Type*} (wStar dw : ι → ℝ) (i : ι) :
    posDirDeriv wStar dw i =
      if 0 < wStar i then dw i else if wStar i < 0 then 0 else max 0 (dw i) := by rfl

/-- Coordinatewise directional derivative of `negPart` at `wStar` in direction `dw`. -/
noncomputable def negDirDeriv {ι : Type*} (wStar dw : ι → ℝ) : ι → ℝ := dw - posDirDeriv wStar dw

/-- Definitional unfolding of `negDirDeriv`. -/
theorem negDirDeriv_def {ι : Type*} (wStar dw : ι → ℝ) :
    negDirDeriv wStar dw = dw - posDirDeriv wStar dw := by rfl

@[simp, grind =] theorem negDirDeriv_apply {ι : Type*} (wStar dw : ι → ℝ) (i : ι) :
    negDirDeriv wStar dw i = dw i - posDirDeriv wStar dw i := by rfl

/-- Decomposition `posDirDeriv wStar dw + negDirDeriv wStar dw = dw`. -/
theorem posDirDeriv_add_negDirDeriv {ι : Type*} (wStar dw : ι → ℝ) :
    posDirDeriv wStar dw + negDirDeriv wStar dw = dw := by ext i; simp [negDirDeriv_apply]

/-- `posDirDeriv wStar` is positively homogeneous. -/
theorem posDirDeriv_smul_nonneg {ι : Type*} (wStar dw : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    posDirDeriv wStar (t • dw) = t • posDirDeriv wStar dw := by
  ext i; simp only [posDirDeriv_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp [mul_max_of_nonneg _ _ ht]

/-- `negDirDeriv wStar` is positively homogeneous. -/
theorem negDirDeriv_smul_nonneg {ι : Type*} (wStar dw : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    negDirDeriv wStar (t • dw) = t • negDirDeriv wStar dw := by
  ext i
  simp only [negDirDeriv_apply, posDirDeriv_smul_nonneg _ _ ht, Pi.smul_apply, smul_eq_mul]; ring

private lemma lipschitzWith_posDirDeriv {ι : Type*} [Fintype ι] (wStar : ι → ℝ) :
    LipschitzWith 1 (posDirDeriv wStar) := lipschitzWith_pi_one fun _ _ i ↦ by
  simp only [posDirDeriv_apply]
  split_ifs <;> [exact le_rfl; simp; simpa using abs_max_sub_max_le_max (0 : ℝ) _ 0 _]

private lemma exists_pos_lt_abs_of_ne_zero {ι : Type*} [Finite ι] (wStar : ι → ℝ) :
    ∃ r > (0 : ℝ), ∀ i, wStar i ≠ 0 → r < |wStar i| := by
  classical
  let inst : Fintype ι := Fintype.ofFinite ι
  let S : Finset ι := (@Finset.univ ι inst).filter fun i ↦ wStar i ≠ 0
  by_cases hS : S.Nonempty
  · obtain ⟨i₀, hi₀, hmin⟩ := S.exists_min_image (fun i ↦ |wStar i|) hS
    have hpos : 0 < |wStar i₀| := abs_pos.2 (Finset.mem_filter.1 hi₀).2
    exact ⟨|wStar i₀| / 2, half_pos hpos, fun i hi ↦
      (half_lt_self hpos).trans_le (hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩))⟩
  · exact ⟨1, zero_lt_one, fun i hi ↦
      False.elim (hS ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩)⟩

private lemma posPart_add_sub_posPart_eq_posDirDeriv {ι : Type*} (wStar dw : ι → ℝ)
    (hgap : ∀ i, wStar i ≠ 0 → |dw i| ≤ |wStar i|) :
    posPart (wStar + dw) - posPart wStar = posDirDeriv wStar dw := by
  ext i; rw [Pi.sub_apply, posPart_apply, posPart_apply, Pi.add_apply, posDirDeriv_apply]
  rcases lt_trichotomy (wStar i) 0 with hlt | heq | hgt
  · have hle : |dw i| ≤ -wStar i := (abs_of_neg hlt) ▸ hgap i hlt.ne
    simp [hlt, hlt.not_gt, hlt.le, (by linarith [(abs_le.1 hle).2] : wStar i + dw i ≤ 0)]
  · simp [heq]
  · have hle : |dw i| ≤ wStar i := (abs_of_pos hgt) ▸ hgap i hgt.ne'
    simp [hgt, (by linarith [(abs_le.1 hle).1] : 0 ≤ wStar i + dw i), hgt.le]

private lemma negPart_add_sub_negPart_eq_negDirDeriv {ι : Type*} (wStar dw : ι → ℝ)
    (hgap : ∀ i, wStar i ≠ 0 → |dw i| ≤ |wStar i|) :
    negPart (wStar + dw) - negPart wStar = negDirDeriv wStar dw := by
  have hp := posPart_add_sub_posPart_eq_posDirDeriv wStar dw hgap
  have h1 := posPart_add_negPart (wStar + dw); have h2 := posPart_add_negPart wStar
  ext i; have hpi := congr_fun hp i; have h1i := congr_fun h1 i; have h2i := congr_fun h2 i
  simp only [Pi.sub_apply, Pi.add_apply, negDirDeriv_apply] at hpi h1i h2i ⊢; linarith

/-- Directional positive-part selector replacing inequality directions by `posDirDeriv`. -/
noncomputable def dirPosPart {X Y ιH ιG ιh ιg : Type*} (wStar : ιG → ℝ) (ξStar : ιg → ℝ)
    (d : PrimalDual X Y ιH ιG ιh ιg) : PrimalDual X Y ιH ιG ιh ιg :=
  ((d.1.1, d.1.2.1, posDirDeriv wStar d.1.2.2), (d.2.1, d.2.2.1, posDirDeriv ξStar d.2.2.2))

/-- Definitional unfolding of `dirPosPart`. -/
theorem dirPosPart_def {X Y ιH ιG ιh ιg : Type*} (wStar : ιG → ℝ) (ξStar : ιg → ℝ)
    (d : PrimalDual X Y ιH ιG ιh ιg) : dirPosPart wStar ξStar d =
    ((d.1.1, d.1.2.1, posDirDeriv wStar d.1.2.2),
      (d.2.1, d.2.2.1, posDirDeriv ξStar d.2.2.2)) := by rfl

private lemma dirPosPart_zero {X Y ιH ιG ιh ιg : Type*} [Zero X] [Zero Y] (wStar : ιG → ℝ)
    (ξStar : ιg → ℝ) :
    dirPosPart (X := X) (Y := Y) (ιH := ιH) (ιh := ιh) wStar ξStar 0 = 0 := by
  ext i <;> simp [dirPosPart_def, posDirDeriv_apply]

private lemma dirPosPart_smul_nonneg {X Y ιH ιG ιh ιg : Type*} [SMul ℝ X] [SMul ℝ Y]
    (wStar : ιG → ℝ) (ξStar : ιg → ℝ) {t : ℝ} (ht : 0 ≤ t) (d : PrimalDual X Y ιH ιG ιh ιg) :
    dirPosPart wStar ξStar (t • d) = t • dirPosPart wStar ξStar d := by
  simp only [dirPosPart_def, Prod.smul_fst, Prod.smul_snd, posDirDeriv_smul_nonneg _ _ ht]; rfl

private lemma lipschitzWith_dirPosPart {X Y ιH ιG ιh ιg : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (wStar : ιG → ℝ) (ξStar : ιg → ℝ) : LipschitzWith 1
      (dirPosPart (X := X) (Y := Y) (ιH := ιH) (ιh := ιh) wStar ξStar) :=
  lipschitzWith_primalDual_ineq
    (lipschitzWith_posDirDeriv wStar) (lipschitzWith_posDirDeriv ξStar)
end DirectionalDerivative

/-! ### 2. Converse `(c) ⟹ (d)` and Equivalence `(c) ⟺ (d)` -/

section Converse

private lemma exists_global_biLipschitz_inv_of_posHomog {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] {G D : Z → Z} (hG0 : G 0 = 0)
    (hD_hom : ∀ t : ℝ, 0 ≤ t → ∀ d, D (t • d) = t • D d) (hhomeo : IsLocalLipschitzHomeoAt G 0)
    (herr : ∀ K : ℝ≥0, 0 < K →
      ∃ r > (0 : ℝ), LipschitzOnWith K (fun d ↦ G d - D d) (Metric.closedBall 0 r)) :
    ∃ (L_inv : ℝ≥0) (D_inv : Z → Z),
      (∀ y, D (D_inv y) = y) ∧ (∀ d, D_inv (D d) = d) ∧ LipschitzWith L_inv D_inv := by
  rw [isLocalLipschitzHomeoAt_def] at hhomeo
  rcases hhomeo with ⟨r₀, hr₀, r'₀, hr'₀, H, L, L', _, _, _, hright, hleft, hH_lip⟩
  rw [hG0] at hright hleft hH_lip
  have hH0 : H 0 = 0 := by
    simpa [hG0] using
      hleft 0 (Metric.mem_ball_self hr₀) (by rw [hG0]; exact Metric.mem_ball_self hr'₀)
  let K_E : ℝ≥0 := ⟨1 / (2 * ((L' : ℝ) + 1)), by positivity⟩
  obtain ⟨r_E, hr_E, hlip_E⟩ :=
    herr K_E (by change (0 : ℝ) < 1 / (2 * ((L' : ℝ) + 1)); positivity)
  let E : Z → Z := fun d ↦ G d - D d; let negE : Z → Z := fun d ↦ -(G d - D d)
  have hnegE0 : negE 0 = 0 := by
    simp [negE, hG0, show D 0 = 0 by simpa using hD_hom 0 le_rfl 0]
  have hlip_negE : LipschitzOnWith K_E negE (Metric.closedBall 0 r_E) :=
    lipschitzOnWith_iff_dist_le_mul.2 fun x hx y hy ↦ by
      simpa only [negE, dist_neg_neg] using hlip_E.dist_le_mul x hx y hy
  obtain ⟨r₁, hr₁, r₂, hr₂, ψ, hr₁_le, -, hyE_mem, hψ_eq, hψ_uniq, hψ_lip⟩ :=
    exists_lipschitzOnWith_fixedPoint_pert (half_pos hr'₀) (half_pos hr₀) hr_E hH0
      (hH_lip.mono (Metric.closedBall_subset_ball (half_lt_self hr'₀))) hnegE0 hlip_negE
  have hψ_solves : ∀ y ∈ Metric.closedBall (0 : Z) r₂, D (ψ y) = y := fun y hy ↦ by
    have hy_e : y - negE (ψ y) = y + E (ψ y) := by dsimp [negE, E]; rw [sub_neg_eq_add]
    have hr := (hright (y + E (ψ y)) (Metric.closedBall_subset_ball (half_lt_self hr'₀)
      (hy_e ▸ hyE_mem y hy _ (hψ_eq y hy).1))).2
    rw [show H (y + E (ψ y)) = ψ y from by rw [← hy_e]; exact (hψ_eq y hy).2.symm] at hr
    rw [show D (ψ y) = G (ψ y) - E (ψ y) by dsimp [E]; abel, hr]; abel
  have hψ_unique : ∀ y ∈ Metric.closedBall (0 : Z) r₂, ∀ d ∈ Metric.closedBall (0 : Z) r₁,
      D d = y → d = ψ y := fun y hy d hd hDd ↦ by
    have hGd : y - negE d = G d := by dsimp [negE]; rw [← hDd]; abel
    have hy_ball : G d ∈ Metric.ball (0 : Z) r'₀ :=
      hGd ▸ Metric.closedBall_subset_ball (half_lt_self hr'₀) (hyE_mem y hy d hd)
    exact hψ_uniq y hy d hd (by rw [hGd]; exact (hleft d
      (Metric.closedBall_subset_ball (hr₁_le.trans_lt (half_lt_self hr₀)) hd) hy_ball).symm)
  have hscale : ∀ (v : Z) (s t : ℝ), 0 < t → 0 < s → t ≤ s / (1 + ‖v‖) →
      t • v ∈ Metric.closedBall (0 : Z) s := fun v s t ht hs hts ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
    refine (mul_le_mul_of_nonneg_right hts (norm_nonneg _)).trans ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_of_le_one_right hs.le ((div_le_one (by positivity)).2 (by linarith))
  have hD_bij : Function.Bijective D := ⟨fun d₁ d₂ heq ↦ by
      let t := min 1 (min (r₁ / (1 + ‖d₁‖)) (min (r₁ / (1 + ‖d₂‖)) (r₂ / (1 + ‖D d₁‖))))
      have ht : 0 < t := lt_min zero_lt_one (lt_min (by positivity)
        (lt_min (by positivity) (by positivity)))
      have hy_m := hscale (D d₁) r₂ t ht hr₂
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have h1 := hψ_unique _ hy_m _
        (hscale d₁ r₁ t ht hr₁ ((min_le_right _ _).trans (min_le_left _ _))) (hD_hom t ht.le d₁)
      have h2 := hψ_unique _ hy_m _ (hscale d₂ r₁ t ht hr₁ ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))) (by rw [hD_hom t ht.le d₂, heq])
      simpa [inv_smul_smul₀ ht.ne'] using congr_arg (t⁻¹ • ·) (h1.trans h2.symm),
    fun y ↦ let t := r₂ / (1 + ‖y‖); have ht : 0 < t := by positivity
      ⟨t⁻¹ • ψ (t • y), by rw [hD_hom t⁻¹ (inv_nonneg.2 ht.le),
        hψ_solves _ (hscale y r₂ t ht hr₂ le_rfl), inv_smul_smul₀ ht.ne']⟩⟩
  let e := Equiv.ofBijective D hD_bij; let D_inv : Z → Z := e.symm
  have hDr : ∀ y, D (D_inv y) = y := e.apply_symm_apply
  have hD_inv_hom : ∀ t : ℝ, 0 ≤ t → ∀ y, D_inv (t • y) = t • D_inv y := fun t ht y ↦
    e.injective <| by change D (D_inv (t • y)) = D (t • D_inv y); rw [hDr, hD_hom t ht, hDr]
  have hD_inv_eq : ∀ y ∈ Metric.closedBall (0 : Z) r₂, D_inv y = ψ y := fun y hy ↦
    e.injective <| by change D (D_inv y) = D (ψ y); rw [hDr, hψ_solves y hy]
  refine ⟨2 * L', D_inv, hDr, e.symm_apply_apply, lipschitzWith_iff_dist_le_mul.2 fun y₁ y₂ ↦ ?_⟩
  let t := r₂ / (1 + max ‖y₁‖ ‖y₂‖); have ht : 0 < t := by positivity
  have hm1 := hscale y₁ r₂ t ht hr₂
    (div_le_div_of_nonneg_left hr₂.le (by positivity) (by linarith [le_max_left ‖y₁‖ ‖y₂‖]))
  have hm2 := hscale y₂ r₂ t ht hr₂
    (div_le_div_of_nonneg_left hr₂.le (by positivity) (by linarith [le_max_right ‖y₁‖ ‖y₂‖]))
  have hlip_t := hψ_lip.dist_le_mul (t • y₁) hm1 (t • y₂) hm2
  rw [← hD_inv_eq _ hm1, ← hD_inv_eq _ hm2, hD_inv_hom t ht.le y₁, hD_inv_hom t ht.le y₂,
    dist_eq_norm, dist_eq_norm, ← smul_sub, ← smul_sub, norm_smul, norm_smul,
    Real.norm_of_nonneg ht.le, ← dist_eq_norm, ← dist_eq_norm] at hlip_t
  exact (mul_le_mul_iff_right₀ ht).1 (hlip_t.trans_eq (by ring))

private lemma isLocalLipschitzHomeoAt_translate {Z : Type*} [NormedAddCommGroup Z]
    {F : Z → Z} {z₀ : Z} (h : IsLocalLipschitzHomeoAt F z₀) :
    IsLocalLipschitzHomeoAt (fun d ↦ F (z₀ + d) - F z₀) 0 := by
  rw [isLocalLipschitzHomeoAt_def] at h ⊢
  rcases h with ⟨r, hr, r', hr', H, L, L', hsub, hinj, hflip, hright, hleft, hHlip⟩
  let G : Z → Z := fun d ↦ F (z₀ + d) - F z₀; let H' : Z → Z := fun y ↦ H (F z₀ + y) - z₀
  have hG0 : G 0 = 0 := by simp [G]
  have hz : ∀ d, d ∈ Metric.ball (0 : Z) r ↔ z₀ + d ∈ Metric.ball z₀ r := fun _ ↦ by
    simp [Metric.mem_ball, dist_eq_norm]
  have hy : ∀ y, y ∈ Metric.ball (G 0) r' ↔ F z₀ + y ∈ Metric.ball (F z₀) r' := fun _ ↦ by
    simp [hG0, Metric.mem_ball, dist_eq_norm]
  refine ⟨r, hr, r', hr', H', L, L', ?_, fun d₁ h1 d₂ h2 eq ↦ add_left_cancel
    (hinj ((hz d₁).1 h1) ((hz d₂).1 h2) (sub_left_inj.1 eq)),
    lipschitzOnWith_iff_dist_le_mul.2 fun d₁ h1 d₂ h2 ↦ by
      simpa [G, dist_eq_norm] using hflip.dist_le_mul _ ((hz d₁).1 h1) _ ((hz d₂).1 h2),
    fun y hy' ↦ by
      have hr' := hright _ ((hy y).1 hy')
      exact ⟨by simpa [H', Metric.mem_ball, dist_eq_norm] using hr'.1, by simp [H', hr'.2]⟩,
    fun d hd hGd ↦ by simp [H', hleft _ ((hz d).1 hd)
      (by simpa [G, Metric.mem_ball, dist_eq_norm, hG0] using hGd)],
    lipschitzOnWith_iff_dist_le_mul.2 fun y₁ h1 y₂ h2 ↦ by
      simpa [H', dist_eq_norm] using hHlip.dist_le_mul _ ((hy y₁).1 h1) _ ((hy y₂).1 h2)⟩
  · intro y hy'; obtain ⟨z, hzm, hFz⟩ := hsub ((hy y).1 hy')
    exact ⟨z - z₀, by simpa [Metric.mem_ball, dist_eq_norm] using hzm, by simp [hFz]⟩

private lemma mem_kktNormalCone_dirPosPart {X Y ιH ιG ιh ιg : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [Fintype ιH]
    [Fintype ιG] [Fintype ιh] [Fintype ιg] {vStar gStar : ιG → ℝ} {lamStar glStar : ιg → ℝ}
    (hv0 : ∀ i, 0 ≤ vStar i) (hg0 : ∀ i, gStar i ≤ 0) (hvcomp : ∀ i, vStar i * gStar i = 0)
    (hlam0 : ∀ j, 0 ≤ lamStar j) (hgl0 : ∀ j, glStar j ≤ 0)
    (hlamcomp : ∀ j, lamStar j * glStar j = 0) {dw : ιG → ℝ} {dξ : ιg → ℝ}
    (hgap_w : ∀ i, vStar i + gStar i ≠ 0 → |dw i| ≤ |vStar i + gStar i|)
    (hgap_ξ : ∀ j, lamStar j + glStar j ≠ 0 → |dξ j| ≤ |lamStar j + glStar j|)
    (x' : X) (u' : ιH → ℝ) (y' : Y) (μ' : ιh → ℝ) :
    (((0 : X), (0 : ιH → ℝ), gStar + negDirDeriv (vStar + gStar) dw),
     ((0 : Y), (0 : ιh → ℝ), glStar + negDirDeriv (lamStar + glStar) dξ)) ∈
      kktNormalCone (X := X) (Y := Y) (ιH := ιH) (ιG := ιG) (ιh := ιh) (ιg := ιg)
        ((x', u', vStar + posDirDeriv (vStar + gStar) dw),
         (y', μ', lamStar + posDirDeriv (lamStar + glStar) dξ)) := by
  have hsc : ∀ a b c : ℝ, 0 ≤ a → b ≤ 0 → a * b = 0 → (a + b ≠ 0 → |c| ≤ |a + b|) →
      0 ≤ a + posDirDeriv (fun _ : Unit ↦ a + b) (fun _ ↦ c) () ∧
      b + negDirDeriv (fun _ : Unit ↦ a + b) (fun _ ↦ c) () ≤ 0 ∧
      (b + negDirDeriv (fun _ : Unit ↦ a + b) (fun _ ↦ c) ()) *
        (a + posDirDeriv (fun _ : Unit ↦ a + b) (fun _ ↦ c) ()) = 0 := by
    intro a b c ha hb hab hgc; simp only [posDirDeriv_apply, negDirDeriv_apply]
    rcases mul_eq_zero.1 hab with rfl | rfl
    · rcases eq_or_lt_of_le hb with rfl | hblt
      · simp only [add_zero, lt_self_iff_false, ↓reduceIte, zero_add]
        rcases le_total 0 c with hc | hc <;> simp [hc]
      · have hle := hgc (by simpa using hblt.ne); rw [zero_add, abs_of_neg hblt] at hle
        simp [hblt, hblt.not_gt, (by linarith [(abs_le.1 hle).2] : b + c ≤ 0)]
    · rcases eq_or_lt_of_le ha with rfl | halt
      · simp only [add_zero, lt_self_iff_false, ↓reduceIte, zero_add]
        rcases le_total 0 c with hc | hc <;> simp [hc]
      · have hle := hgc (by simpa using halt.ne'); rw [add_zero, abs_of_pos halt] at hle
        simp [halt, (by linarith [(abs_le.1 hle).1] : 0 ≤ a + c)]
  rw [mem_kktNormalCone_iff, mem_kktCone_iff]
  refine ⟨⟨fun i ↦ (hsc _ _ _ (hv0 i) (hg0 i) (hvcomp i) (hgap_w i)).1,
      fun j ↦ (hsc _ _ _ (hlam0 j) (hgl0 j) (hlamcomp j) (hgap_ξ j)).1⟩,
    rfl, rfl, fun i ↦ (hsc _ _ _ (hv0 i) (hg0 i) (hvcomp i) (hgap_w i)).2,
    rfl, rfl, fun j ↦ (hsc _ _ _ (hlam0 j) (hgl0 j) (hlamcomp j) (hgap_ξ j)).2⟩

private lemma dirDeriv_match_pi {ι : Type*} [Fintype ι] {a b dv κ : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, b i ≤ 0) (hab : ∀ i, a i * b i = 0) (hz : ∀ i, 0 ≤ a i + dv i)
    (hκ : ∀ i, κ i ≤ 0) (hcomp : ∀ i, κ i * (a i + dv i) = 0) {r : ℝ}
    (hgap : ∀ i, a i + b i ≠ 0 → r < |a i + b i|) (hdv : ‖dv‖ < r) (hκb : ‖κ - b‖ < r) :
    posDirDeriv (a + b) (dv + (κ - b)) = dv ∧ negDirDeriv (a + b) (dv + (κ - b)) = κ - b := by
  have h1 : ∀ i, posDirDeriv (a + b) (dv + (κ - b)) i = dv i ∧
      negDirDeriv (a + b) (dv + (κ - b)) i = κ i - b i := fun i ↦ by
    simp only [posDirDeriv_apply, negDirDeriv_apply, Pi.add_apply, Pi.sub_apply]
    rcases lt_trichotomy (a i + b i) 0 with hlt | heq | hgt
    · have ha0 : a i = 0 := by rcases mul_eq_zero.1 (hab i) with h | h <;> linarith [ha i, hb i]
      have hkb : |κ i - b i| < -(a i + b i) := (abs_of_neg hlt) ▸
        ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (κ - b) i).trans_lt hκb).trans (hgap i hlt.ne)
      have hlt' : κ i < 0 := by linarith [(abs_lt.1 hkb).2, ha0]
      have hdv0 : dv i = 0 := by linarith [(mul_eq_zero.1 (hcomp i)).resolve_left hlt'.ne, ha0]
      simp [hlt, hlt.not_gt, hdv0]
    · have ha0 : a i = 0 := by rcases mul_eq_zero.1 (hab i) with h | h <;> linarith [ha i, hb i]
      have hb0 : b i = 0 := by linarith
      have hk_eq : max 0 (dv i + κ i) = dv i := by
        rcases (by simpa [ha0] using hcomp i : κ i = 0 ∨ dv i = 0) with h0 | h0
        · simp [h0, (by linarith [hz i] : 0 ≤ dv i)]
        · rw [h0, zero_add, max_eq_left (hκ i)]
      simp [ha0, hb0, hk_eq]
    · have hb0 : b i = 0 := by rcases mul_eq_zero.1 (hab i) with h | h <;> linarith [ha i, hb i]
      have hdv_lt : |dv i| < a i + b i := (abs_of_pos hgt) ▸
        ((Real.norm_eq_abs _ ▸ norm_le_pi_norm dv i).trans_lt hdv).trans (hgap i hgt.ne')
      have hz_pos : 0 < a i + dv i := by linarith [(abs_lt.1 hdv_lt).1, hb0]
      have hk0 : κ i = 0 := (mul_eq_zero.1 (hcomp i)).resolve_right hz_pos.ne'
      simp [hb0, hk0, (by linarith : 0 < a i)]
  exact ⟨funext fun i ↦ (h1 i).1, funext fun i ↦ (h1 i).2⟩

variable {X Y ιH ιG ιh ιg : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]

/-- Positively homogeneous directional derivative `DF₀` of `P.kojimaMap` at `zStar`. -/
noncomputable def kojimaDirDeriv (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (z'_Star : PrimalDual X Y ιH ιG ιh ιg) (wStar : ιG → ℝ) (ξStar : ιg → ℝ)
    (d : PrimalDual X Y ιH ιG ιh ιg) : PrimalDual X Y ιH ιG ιh ιg :=
  flipUpperIneq (fderiv ℝ P.genEqMap z'_Star (dirPosPart wStar ξStar d)) +
    (((0 : X), (0 : ιH → ℝ), -negDirDeriv wStar d.1.2.2),
     ((0 : Y), (0 : ιh → ℝ), negDirDeriv ξStar d.2.2.2))

/-- Definitional unfolding of `kojimaDirDeriv`. -/
theorem kojimaDirDeriv_def (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (z'_Star : PrimalDual X Y ιH ιG ιh ιg) (wStar : ιG → ℝ) (ξStar : ιg → ℝ)
    (d : PrimalDual X Y ιH ιG ιh ιg) : kojimaDirDeriv P z'_Star wStar ξStar d =
    flipUpperIneq (fderiv ℝ P.genEqMap z'_Star (dirPosPart wStar ξStar d)) +
      (((0 : X), (0 : ιH → ℝ), -negDirDeriv wStar d.1.2.2),
       ((0 : Y), (0 : ιh → ℝ), negDirDeriv ξStar d.2.2.2)) := by rfl

private lemma kojimaDirDeriv_zero (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (z'_Star : PrimalDual X Y ιH ιG ιh ιg) (wStar : ιG → ℝ) (ξStar : ιg → ℝ) :
    kojimaDirDeriv P z'_Star wStar ξStar 0 = 0 := by
  rw [kojimaDirDeriv_def, dirPosPart_zero, map_zero, map_zero]
  ext i <;> simp [negDirDeriv_apply, posDirDeriv_apply]

private lemma kojimaDirDeriv_smul_nonneg (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (z'_Star : PrimalDual X Y ιH ιG ιh ιg) (wStar : ιG → ℝ) (ξStar : ιg → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (d : PrimalDual X Y ιH ιG ιh ιg) :
    kojimaDirDeriv P z'_Star wStar ξStar (t • d) =
      t • kojimaDirDeriv P z'_Star wStar ξStar d := by
  rw [kojimaDirDeriv_def, kojimaDirDeriv_def, dirPosPart_smul_nonneg _ _ ht, map_smul, map_smul,
    show (t • d).1.2.2 = t • d.1.2.2 from rfl, show (t • d).2.2.2 = t • d.2.2.2 from rfl,
    negDirDeriv_smul_nonneg _ _ ht, negDirDeriv_smul_nonneg _ _ ht, smul_add]
  ext <;> simp [smul_neg]

private lemma kojimaDirDeriv_remainder_lip (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {z'_Star zStar : PrimalDual X Y ιH ιG ιh ιg} {wStar : ιG → ℝ} {ξStar : ιg → ℝ}
    (hpwStar : posPart wStar = z'_Star.1.2.2) (hpξStar : posPart ξStar = z'_Star.2.2.2)
    (hzStar_eq : zStar = ((z'_Star.1.1, z'_Star.1.2.1, wStar),
      (z'_Star.2.1, z'_Star.2.2.1, ξStar)))
    (hstrict : HasStrictFDerivAt P.genEqMap (fderiv ℝ P.genEqMap z'_Star) z'_Star)
    {r_gap : ℝ} (hr_gap : 0 < r_gap) (hgap_w : ∀ i, wStar i ≠ 0 → r_gap < |wStar i|)
    (hgap_ξ : ∀ j, ξStar j ≠ 0 → r_gap < |ξStar j|) :
    ∀ K : ℝ≥0, 0 < K → ∃ r > (0 : ℝ), LipschitzOnWith K (fun d ↦
      (P.kojimaMap (zStar + d) - P.kojimaMap zStar) - kojimaDirDeriv P z'_Star wStar ξStar d)
      (Metric.closedBall 0 r) := by
  intro K hK; obtain ⟨r_R, hr_R, hlip_R⟩ := exists_closedBall_lipschitzOnWith_remainder hstrict hK
  let r := min r_gap r_R
  have herr_eq : ∀ d ∈ Metric.closedBall (0 : PrimalDual X Y ιH ιG ιh ιg) r,
      (P.kojimaMap (zStar + d) - P.kojimaMap zStar) - kojimaDirDeriv P z'_Star wStar ξStar d =
        flipUpperIneq (P.genEqMap (z'_Star + dirPosPart wStar ξStar d) -
          P.genEqMap z'_Star - fderiv ℝ P.genEqMap z'_Star (dirPosPart wStar ξStar d)) := by
    intro d hd; rw [Metric.mem_closedBall, dist_zero_right] at hd
    have hdw : ∀ i, wStar i ≠ 0 → |d.1.2.2 i| ≤ |wStar i| := fun i hi ↦
      ((abs_ineq1_le d i).trans (hd.trans (min_le_left _ _))).trans (hgap_w i hi).le
    have hdξ : ∀ j, ξStar j ≠ 0 → |d.2.2.2 j| ≤ |ξStar j| := fun j hj ↦
      ((abs_ineq2_le d j).trans (hd.trans (min_le_left _ _))).trans (hgap_ξ j hj).le
    have hproj_d : projPos (zStar + d) = z'_Star + dirPosPart wStar ξStar d := by
      rw [hzStar_eq]; exact Prod.ext
        (Prod.ext rfl (Prod.ext rfl ((eq_add_of_sub_eq (hpwStar ▸
          posPart_add_sub_posPart_eq_posDirDeriv wStar d.1.2.2 hdw)).trans (add_comm _ _))))
        (Prod.ext rfl (Prod.ext rfl ((eq_add_of_sub_eq (hpξStar ▸
          posPart_add_sub_posPart_eq_posDirDeriv ξStar d.2.2.2 hdξ)).trans (add_comm _ _))))
    have hproj0 : projPos zStar = z'_Star := hzStar_eq ▸
      Prod.ext (Prod.ext rfl (Prod.ext rfl hpwStar)) (Prod.ext rfl (Prod.ext rfl hpξStar))
    have hneg_zero : ineqPad (X := X) (Y := Y) (ιH := ιH) (ιh := ιh)
        (-negPart (zStar + d).1.2.2) (negPart (zStar + d).2.2.2) -
        ineqPad (-negPart zStar.1.2.2) (negPart zStar.2.2.2) -
        ineqPad (-negDirDeriv wStar d.1.2.2) (negDirDeriv ξStar d.2.2.2) = 0 := by
      have hn1 := negPart_add_sub_negPart_eq_negDirDeriv wStar d.1.2.2 hdw
      have hn2 := negPart_add_sub_negPart_eq_negDirDeriv ξStar d.2.2.2 hdξ
      rw [hzStar_eq, ineqPad_sub, ineqPad_sub]
      change _ = ineqPad (X := X) (Y := Y) (ιH := ιH) (ιh := ιh) (0 : ιG → ℝ) (0 : ιg → ℝ)
      dsimp only; rw [ineqPad_def, ineqPad_def]
      refine Prod.ext (Prod.ext (by simp) (Prod.ext (by simp) (funext
        fun i ↦ ?_))) (Prod.ext (by simp) (Prod.ext (by simp) (funext fun j ↦ ?_)))
      · have hi := congr_fun hn1 i; dsimp only [Pi.sub_apply] at hi
        change -negPart (wStar + d.1.2.2) i - -negPart wStar i - -negDirDeriv wStar d.1.2.2 i = 0
        linarith
      · have hj := congr_fun hn2 j; dsimp only [Pi.sub_apply] at hj
        change negPart (ξStar + d.2.2.2) j - negPart ξStar j - negDirDeriv ξStar d.2.2.2 j = 0
        linarith
    rw [kojimaMap_eq_flipUpperIneq_genEqMap_add P (zStar + d),
      kojimaMap_eq_flipUpperIneq_genEqMap_add P zStar, hproj_d, hproj0, kojimaDirDeriv_def]
    change (flipUpperIneq _ + ineqPad _ _) - (flipUpperIneq _ + ineqPad _ _) -
      (flipUpperIneq _ + ineqPad _ _) = _
    rw [add_sub_add_comm, add_sub_add_comm, hneg_zero, add_zero, ← map_sub, ← map_sub]
  have hmem_R : ∀ d ∈ Metric.closedBall (0 : PrimalDual X Y ιH ιG ιh ιg) r,
      z'_Star + dirPosPart wStar ξStar d ∈ Metric.closedBall z'_Star r_R := fun d hd ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    have h1 := (lipschitzWith_dirPosPart (X := X) (Y := Y) (ιH := ιH) (ιh := ιh)
      wStar ξStar).dist_le_mul d 0
    rw [dirPosPart_zero, dist_zero_right, dist_zero_right, NNReal.coe_one, one_mul] at h1
    exact h1.trans ((by simpa only [Metric.mem_closedBall, dist_zero_right] using hd :
      ‖d‖ ≤ r).trans (min_le_right _ _))
  refine ⟨r, lt_min hr_gap hr_R, lipschitzOnWith_iff_dist_le_mul.2 fun d₁ hd₁ d₂ hd₂ ↦ ?_⟩
  rw [herr_eq d₁ hd₁, herr_eq d₂ hd₂, dist_flipUpperIneq]
  have hR := hlip_R.dist_le_mul _ (hmem_R d₁ hd₁) _ (hmem_R d₂ hd₂)
  simp only [add_sub_cancel_left, dist_add_left] at hR
  have hd_lip := (lipschitzWith_dirPosPart (X := X) (Y := Y) (ιH := ιH) (ιh := ιh)
    wStar ξStar).dist_le_mul d₁ d₂; rw [NNReal.coe_one, one_mul] at hd_lip
  exact hR.trans (mul_le_mul_of_nonneg_left hd_lip K.coe_nonneg)

private lemma isStronglyRegular_of_dirInv (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {xStar : X} {uStar : ιH → ℝ} {vStar : ιG → ℝ} {yStar : Y} {μStar : ιh → ℝ} {lamStar : ιg → ℝ}
    (hkkt : P.HasFullKKT xStar uStar vStar yStar μStar lamStar) {r_gap : ℝ} (hr_gap : 0 < r_gap)
    (hgw : ∀ i, (vStar + fun i ↦ P.upperIneq i xStar) i ≠ 0 →
      r_gap < |(vStar + fun i ↦ P.upperIneq i xStar) i|)
    (hgp : ∀ j, (lamStar + fun j ↦ P.lowerIneq j xStar yStar) j ≠ 0 →
      r_gap < |(lamStar + fun j ↦ P.lowerIneq j xStar yStar) j|)
    {L_inv : ℝ≥0} {D_inv : PrimalDual X Y ιH ιG ιh ιg → PrimalDual X Y ιH ιG ιh ιg}
    (hD_right : ∀ y, kojimaDirDeriv P ((xStar, uStar, vStar), (yStar, μStar, lamStar))
      (vStar + fun i ↦ P.upperIneq i xStar) (lamStar + fun j ↦ P.lowerIneq j xStar yStar)
      (D_inv y) = y)
    (hD_left : ∀ d, D_inv (kojimaDirDeriv P ((xStar, uStar, vStar), (yStar, μStar, lamStar))
      (vStar + fun i ↦ P.upperIneq i xStar) (lamStar + fun j ↦ P.lowerIneq j xStar yStar) d) = d)
    (hD_lip : LipschitzWith L_inv D_inv) :
    P.IsStronglyRegular ((xStar, uStar, vStar), (yStar, μStar, lamStar)) := by
  let z'_Star : PrimalDual X Y ιH ιG ιh ιg := ((xStar, uStar, vStar), (yStar, μStar, lamStar))
  let wStar := vStar + fun i ↦ P.upperIneq i xStar
  let ξStar := lamStar + fun j ↦ P.lowerIneq j xStar yStar
  obtain ⟨hpwStar, _, hpξStar, _, hkoj0⟩ := kojimaMap_eq_zero_of_hasFullKKT P hkkt
  have hkkt' := hkkt; rw [ConstrainedMinimax.hasFullKKT_iff, ConstrainedMinimax.hasUpperKKT_iff,
    ConstrainedMinimax.hasLowerKKT_iff, ConstrainedMinimax.upperFeasible_iff,
    ConstrainedMinimax.lowerFeasible_iff] at hkkt'
  rcases hkkt' with ⟨⟨⟨hHeq, hGineq⟩, hv0, hvcomp, hstatX⟩,
    ⟨⟨hheq, hgineq⟩, hlam0, hlamcomp, hstatY⟩⟩
  have hgen0 : P.genEqMap z'_Star =
      ineqPad (fun i ↦ -P.upperIneq i xStar) (fun j ↦ -P.lowerIneq j xStar yStar) := by
    rw [ConstrainedMinimax.genEqMap_def, ineqPad_def]
    exact Prod.ext (Prod.ext (by dsimp only; rw [hstatX, map_zero]) (Prod.ext (funext hHeq) rfl))
      (Prod.ext (by dsimp only; rw [hstatY, map_zero]) (Prod.ext (funext hheq) rfl))
  have h0mem :
      (0 : PrimalDual X Y ιH ιG ιh ιg) ∈ P.genEqMap z'_Star +ᵥ kktNormalCone z'_Star := by
    have h :=
      mem_genEq_add_kktNormalCone_of_kojimaMap_eq P (η := 0) (by rw [map_zero]; exact hkoj0)
    rwa [hpwStar, hpξStar] at h
  let L₀ := fderiv ℝ P.genEqMap z'_Star
  let ε := r_gap / (2 * (‖L₀‖ + 1)); have hε : 0 < ε := by positivity
  let δ := min (r_gap / 4) (ε / ((L_inv : ℝ) + 1))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  let zHat : PrimalDual X Y ιH ιG ιh ιg → PrimalDual X Y ιH ιG ιh ιg :=
    fun η ↦ z'_Star + dirPosPart wStar ξStar (D_inv (flipUpperIneq η))
  have hD_inv0 : D_inv 0 = 0 := by
    have := hD_left 0; rwa [kojimaDirDeriv_zero P z'_Star wStar ξStar] at this
  have heps_lt_gap : ε < r_gap := div_lt_self hr_gap (by linarith [norm_nonneg L₀])
  have hεL : ‖L₀‖ * ε ≤ r_gap / 2 := by
    change ‖L₀‖ * (r_gap / (2 * (‖L₀‖ + 1))) ≤ r_gap / 2
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [hr_gap]
  have hzHat_lip : LipschitzOnWith L_inv zHat (Metric.closedBall 0 δ) :=
    lipschitzOnWith_iff_dist_le_mul.2 fun η₁ _ η₂ _ ↦ by
      simp only [zHat, dist_eq_norm, add_sub_add_left_eq_sub]
      have h1 := (lipschitzWith_dirPosPart (X := X) (Y := Y) (ιH := ιH) (ιh := ιh)
        wStar ξStar).dist_le_mul (D_inv (flipUpperIneq η₁)) (D_inv (flipUpperIneq η₂))
      have h2 := hD_lip.dist_le_mul (flipUpperIneq η₁) (flipUpperIneq η₂)
      rw [← dist_eq_norm, ← dist_eq_norm]; rw [NNReal.coe_one, one_mul] at h1
      rw [dist_flipUpperIneq] at h2; exact h1.trans h2
  rw [ConstrainedMinimax.isStronglyRegular_def]
  refine ⟨h0mem, δ, hδ, ε, hε, L_inv, zHat, fun η hη ↦ ?_, hzHat_lip⟩
  have hη_norm : ‖η‖ ≤ δ := by rwa [Metric.mem_closedBall, dist_zero_right] at hη
  let d := D_inv (flipUpperIneq η)
  have hd_lt_eps : ‖d‖ < ε := by
    have h := hD_lip.dist_le_mul (flipUpperIneq η) 0
    rw [hD_inv0, dist_zero_right, dist_zero_right, norm_flipUpperIneq] at h
    exact (h.trans (mul_le_mul_of_nonneg_left hη_norm L_inv.coe_nonneg)).trans_lt
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) L_inv.coe_nonneg).trans_lt
        ((mul_lt_mul_of_pos_right (by linarith) (by positivity)).trans_eq
          (mul_div_cancel₀ _ (by positivity))))
  have hzHat_mem : zHat η ∈ Metric.closedBall z'_Star ε := by
    rw [Metric.mem_closedBall, dist_eq_norm,
      show zHat η - z'_Star = dirPosPart wStar ξStar d by simp [zHat, d]]
    have h1 := (lipschitzWith_dirPosPart (X := X) (Y := Y) (ιH := ιH) (ιh := ιh)
      wStar ξStar).dist_le_mul d 0
    rw [dirPosPart_zero, dist_zero_right, dist_zero_right, NNReal.coe_one, one_mul] at h1
    exact h1.trans hd_lt_eps.le
  have hzHat_sol :
      η ∈ (P.genEqMap z'_Star + L₀ (zHat η - z'_Star)) +ᵥ kktNormalCone (zHat η) := by
    have hdw_gap : ∀ i, vStar i + P.upperIneq i xStar ≠ 0 →
        |d.1.2.2 i| ≤ |vStar i + P.upperIneq i xStar| := fun i hi ↦
      ((abs_ineq1_le d i).trans hd_lt_eps.le).trans (heps_lt_gap.le.trans (hgw i hi).le)
    have hdξ_gap : ∀ j, lamStar j + P.lowerIneq j xStar yStar ≠ 0 →
        |d.2.2.2 j| ≤ |lamStar j + P.lowerIneq j xStar yStar| := fun j hj ↦
      ((abs_ineq2_le d j).trans hd_lt_eps.le).trans (heps_lt_gap.le.trans (hgp j hj).le)
    have hL0_eq : L₀ (dirPosPart wStar ξStar d) + ineqPad (X := X) (Y := Y) (ιH := ιH) (ιh := ιh)
        (negDirDeriv wStar d.1.2.2) (negDirDeriv ξStar d.2.2.2) = η := by
      have hflip := congr_arg flipUpperIneq (hD_right (flipUpperIneq η))
      change flipUpperIneq (kojimaDirDeriv P z'_Star wStar ξStar d) = _ at hflip
      rw [flipUpperIneq_flipUpperIneq, kojimaDirDeriv_def, map_add,
        flipUpperIneq_flipUpperIneq] at hflip
      rwa [show flipUpperIneq (((0 : X), (0 : ιH → ℝ), -negDirDeriv wStar d.1.2.2),
        ((0 : Y), (0 : ιh → ℝ), negDirDeriv ξStar d.2.2.2)) = ineqPad (negDirDeriv wStar d.1.2.2)
        (negDirDeriv ξStar d.2.2.2) by rw [flipUpperIneq_def, neg_neg]; rfl] at hflip
    rw [mem_vadd_set_iff_sub_mem]
    have hsub : η - (P.genEqMap z'_Star + L₀ (zHat η - z'_Star)) =
        (((0 : X), (0 : ιH → ℝ), (fun i ↦ P.upperIneq i xStar) + negDirDeriv wStar d.1.2.2),
         ((0 : Y), (0 : ιh → ℝ), (fun j ↦ P.lowerIneq j xStar yStar) +
           negDirDeriv ξStar d.2.2.2)) := by
      rw [show zHat η - z'_Star = dirPosPart wStar ξStar d by simp [zHat, d], ← hL0_eq,
        add_comm (L₀ (dirPosPart wStar ξStar d)), add_sub_add_right_eq_sub, hgen0]
      change ineqPad _ _ - ineqPad (-fun i ↦ P.upperIneq i xStar)
        (-fun j ↦ P.lowerIneq j xStar yStar) = ineqPad _ _
      rw [ineqPad_sub, sub_neg_eq_add, sub_neg_eq_add, add_comm (negDirDeriv wStar _),
        add_comm (negDirDeriv ξStar _)]
    rw [hsub, show zHat η = ((xStar + d.1.1, uStar + d.1.2.1, vStar + posDirDeriv wStar d.1.2.2),
        (yStar + d.2.1, μStar + d.2.2.1, lamStar + posDirDeriv ξStar d.2.2.2)) by
      simp [zHat, d, z'_Star, dirPosPart_def]]
    exact mem_kktNormalCone_dirPosPart hv0 hGineq hvcomp hlam0 hgineq hlamcomp
      hdw_gap hdξ_gap _ _ _ _
  refine ⟨hzHat_mem, hzHat_sol, fun z' hz' hge ↦ ?_⟩
  let dz' := z' - z'_Star; let κ := η - (P.genEqMap z'_Star + L₀ dz')
  have hdz_norm : ‖dz'‖ ≤ ε := by simpa [dz', Metric.mem_closedBall, dist_eq_norm] using hz'
  rw [mem_vadd_set_iff_sub_mem, mem_kktNormalCone_iff, mem_kktCone_iff] at hge
  rcases hge with ⟨⟨hz1, hz2⟩, hκ11, hκ121, hκ122, hκ21, hκ221, hκ222⟩
  have hκ_bd : ‖κ + P.genEqMap z'_Star‖ < r_gap := by
    rw [show κ + P.genEqMap z'_Star = η - L₀ dz' by dsimp [κ]; abel]
    have hLdz : ‖L₀ dz'‖ ≤ r_gap / 2 :=
      (L₀.le_opNorm dz').trans ((mul_le_mul_of_nonneg_left hdz_norm (norm_nonneg _)).trans hεL)
    exact (norm_sub_le η (L₀ dz')).trans_lt
      (by linarith [hη_norm, hLdz, min_le_left (r_gap / 4) (ε / ((L_inv : ℝ) + 1)), hr_gap])
  let dw := dz'.1.2.2 + (κ.1.2.2 - fun i ↦ P.upperIneq i xStar)
  let dξ := dz'.2.2.2 + (κ.2.2.2 - fun j ↦ P.lowerIneq j xStar yStar)
  have hmw := dirDeriv_match_pi hv0 hGineq hvcomp (fun i ↦ by simpa [dz', z'_Star] using hz1 i)
    (fun i ↦ (hκ122 i).1) (fun i ↦ by simpa [dz', z'_Star] using (hκ122 i).2) hgw
    ((norm_ineq1_le dz').trans_lt (hdz_norm.trans_lt heps_lt_gap)) (by
      rw [show κ.1.2.2 - (fun i ↦ P.upperIneq i xStar) = (κ + P.genEqMap z'_Star).1.2.2 by
        rw [hgen0, ineqPad_def]; ext i; simp [sub_eq_add_neg]]
      exact (norm_ineq1_le (κ + P.genEqMap z'_Star)).trans_lt hκ_bd)
  have hmξ := dirDeriv_match_pi hlam0 hgineq hlamcomp
    (fun j ↦ by simpa [dz', z'_Star] using hz2 j) (fun j ↦ (hκ222 j).1)
    (fun j ↦ by simpa [dz', z'_Star] using (hκ222 j).2) hgp
    ((norm_ineq2_le dz').trans_lt (hdz_norm.trans_lt heps_lt_gap)) (by
      rw [show κ.2.2.2 - (fun j ↦ P.lowerIneq j xStar yStar) = (κ + P.genEqMap z'_Star).2.2.2 by
        rw [hgen0, ineqPad_def]; ext j; simp [sub_eq_add_neg]]
      exact (norm_ineq2_le (κ + P.genEqMap z'_Star)).trans_lt hκ_bd)
  let d' : PrimalDual X Y ιH ιG ιh ιg := ((dz'.1.1, dz'.1.2.1, dw), (dz'.2.1, dz'.2.2.1, dξ))
  have hd'_pos : dirPosPart wStar ξStar d' = dz' := by
    rw [dirPosPart_def]
    exact Prod.ext (Prod.ext rfl (Prod.ext rfl hmw.1)) (Prod.ext rfl (Prod.ext rfl hmξ.1))
  have hDd' : kojimaDirDeriv P z'_Star wStar ξStar d' = flipUpperIneq η := by
    have hκ_sum : κ + P.genEqMap z'_Star = ineqPad (κ.1.2.2 - fun i ↦ P.upperIneq i xStar)
        (κ.2.2.2 - fun j ↦ P.lowerIneq j xStar yStar) := by
      rw [hgen0]; exact Prod.ext (Prod.ext (by change κ.1.1 + 0 = 0; rw [add_zero]; exact hκ11)
        (Prod.ext (by change κ.1.2.1 + 0 = 0; rw [add_zero]; exact hκ121)
          (sub_eq_add_neg _ _).symm))
        (Prod.ext (by change κ.2.1 + 0 = 0; rw [add_zero]; exact hκ21)
          (Prod.ext (by change κ.2.2.1 + 0 = 0; rw [add_zero]; exact hκ221)
            (sub_eq_add_neg _ _).symm))
    have hκ_flip : (((0 : X), (0 : ιH → ℝ), -negDirDeriv wStar dw), ((0 : Y), (0 : ιh → ℝ),
        negDirDeriv ξStar dξ)) = flipUpperIneq (κ + P.genEqMap z'_Star) := by
      rw [hκ_sum, flipUpperIneq_ineqPad, hmw.2, hmξ.2]; rfl
    rw [kojimaDirDeriv_def, hd'_pos, show d'.1.2.2 = dw from rfl, show d'.2.2.2 = dξ from rfl,
      hκ_flip, ← map_add, show L₀ dz' + (κ + P.genEqMap z'_Star) = η by dsimp [κ]; abel]
  have hd'_eq : d' = D_inv (flipUpperIneq η) := by rw [← hDd', hD_left]
  rw [show z' = z'_Star + dz' by dsimp [dz']; abel, ← hd'_pos, hd'_eq]

/-- **Local bi-Lipschitz homeomorphism of the Kojima map implies strong regularity**
(`(c) \implies (d)` of Theorem `\label{th:sR}` in `arXiv:2111.05680v1`, under $C^2$ regularity). -/
theorem isStronglyRegular_of_isLocalLipschitzHomeoAt_kojimaMap
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {xStar : X} {uStar : ιH → ℝ} {vStar : ιG → ℝ} {yStar : Y} {μStar : ιh → ℝ} {lamStar : ιg → ℝ}
    (hobj : ContDiffAt ℝ 2 (fun p : X × Y ↦ P.obj p.1 p.2) (xStar, yStar))
    (hlowerEq : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (xStar, yStar))
    (hlowerIneq : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (xStar, yStar))
    (hupperEq : ∀ j : ιH, ContDiffAt ℝ 2 (P.upperEq j) xStar)
    (hupperIneq : ∀ i : ιG, ContDiffAt ℝ 2 (P.upperIneq i) xStar)
    (hkkt : P.HasFullKKT xStar uStar vStar yStar μStar lamStar)
    (hhomeo : IsLocalLipschitzHomeoAt P.kojimaMap
      ((xStar, uStar, vStar + fun i ↦ P.upperIneq i xStar),
       (yStar, μStar, lamStar + fun j ↦ P.lowerIneq j xStar yStar))) :
    P.IsStronglyRegular ((xStar, uStar, vStar), (yStar, μStar, lamStar)) := by
  classical
  let z'_Star : PrimalDual X Y ιH ιG ιh ιg := ((xStar, uStar, vStar), (yStar, μStar, lamStar))
  let wStar := vStar + fun i ↦ P.upperIneq i xStar
  let ξStar := lamStar + fun j ↦ P.lowerIneq j xStar yStar
  let zStar : PrimalDual X Y ιH ιG ιh ιg := ((xStar, uStar, wStar), (yStar, μStar, ξStar))
  obtain ⟨hpwStar, _, hpξStar, _, -⟩ := kojimaMap_eq_zero_of_hasFullKKT P hkkt
  have hstrict : HasStrictFDerivAt P.genEqMap (fderiv ℝ P.genEqMap z'_Star) z'_Star :=
    ContDiffAt.hasStrictFDerivAt_fderiv (contDiffAt_genEqMap P (u := uStar) (v := vStar)
      (μ := μStar) (lam := lamStar) hobj hlowerEq hlowerIneq hupperEq hupperIneq) one_ne_zero
  obtain ⟨r_w, hr_w, hgap_w⟩ := exists_pos_lt_abs_of_ne_zero wStar
  obtain ⟨r_ξ, hr_ξ, hgap_ξ⟩ := exists_pos_lt_abs_of_ne_zero ξStar
  let r_gap := min r_w r_ξ; have hr_gap : 0 < r_gap := lt_min hr_w hr_ξ
  have hgw : ∀ i, wStar i ≠ 0 → r_gap < |wStar i| :=
    fun i hi ↦ (min_le_left _ _).trans_lt (hgap_w i hi)
  have hgξ : ∀ j, ξStar j ≠ 0 → r_gap < |ξStar j| :=
    fun j hj ↦ (min_le_right _ _).trans_lt (hgap_ξ j hj)
  obtain ⟨L_inv, D_inv, hD_right, hD_left, hD_lip⟩ := exists_global_biLipschitz_inv_of_posHomog
    (show (fun d ↦ P.kojimaMap (zStar + d) - P.kojimaMap zStar) 0 = 0 by
      dsimp only; rw [add_zero, sub_self])
    (fun t ht d ↦ kojimaDirDeriv_smul_nonneg P z'_Star wStar ξStar ht d)
    (isLocalLipschitzHomeoAt_translate hhomeo)
    (kojimaDirDeriv_remainder_lip P hpwStar hpξStar rfl hstrict hr_gap hgw hgξ)
  exact isStronglyRegular_of_dirInv P hkkt hr_gap hgw hgξ hD_right hD_left hD_lip

/-- **Characterization `(c) \iff (d)` of Theorem `\label{th:sR}`** in `arXiv:2111.05680v1`:
under $C^2$ regularity at a full KKT point, local bi-Lipschitz homeomorphism of `kojimaMap`
holds if and only if strong regularity holds for the generalized equation. -/
theorem isLocalLipschitzHomeoAt_kojimaMap_iff_isStronglyRegular
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {xStar : X} {uStar : ιH → ℝ} {vStar : ιG → ℝ} {yStar : Y} {μStar : ιh → ℝ} {lamStar : ιg → ℝ}
    (hobj : ContDiffAt ℝ 2 (fun p : X × Y ↦ P.obj p.1 p.2) (xStar, yStar))
    (hlowerEq : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (xStar, yStar))
    (hlowerIneq : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (xStar, yStar))
    (hupperEq : ∀ j : ιH, ContDiffAt ℝ 2 (P.upperEq j) xStar)
    (hupperIneq : ∀ i : ιG, ContDiffAt ℝ 2 (P.upperIneq i) xStar)
    (hkkt : P.HasFullKKT xStar uStar vStar yStar μStar lamStar) :
    IsLocalLipschitzHomeoAt P.kojimaMap ((xStar, uStar, vStar + fun i ↦ P.upperIneq i xStar),
        (yStar, μStar, lamStar + fun j ↦ P.lowerIneq j xStar yStar)) ↔
      P.IsStronglyRegular ((xStar, uStar, vStar), (yStar, μStar, lamStar)) :=
  ⟨isStronglyRegular_of_isLocalLipschitzHomeoAt_kojimaMap P hobj hlowerEq hlowerIneq
      hupperEq hupperIneq hkkt,
   isLocalLipschitzHomeoAt_kojimaMap_of_isStronglyRegular P hobj hlowerEq hlowerIneq
      hupperEq hupperIneq hkkt⟩

end Converse
end Papers.arxiv_2111_05680
