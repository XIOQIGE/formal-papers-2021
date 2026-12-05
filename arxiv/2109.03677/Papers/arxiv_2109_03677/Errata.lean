module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nunes da Silva, Keti Tenenblat,
   "Self-Similar Solutions to the Curvature Flow and its Inverse on the 2-dimensional Light
   Cone", arXiv:2109.03677, https://arxiv.org/abs/2109.03677, DOI:
   https://doi.org/10.1007/s10231-022-01240-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03677.HomothetyFlows
public import Papers.arxiv_2109_03677.LightlikeSolitons

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Counterexamples for Source Statement Discrepancies

Compiling counterexamples on genuine geometric and ODE carriers satisfying all standing assumptions
of `Self_similar_cone2021.tex` (`arXiv:2109.03677v1`, compiled lines `1–1490`) for the four
statement discrepancies documented in `Papers/arxiv-2109.03677/README.md`.

## Main declarations

- `erratum_remark_c3t0`: disproves `-\hat{Y}(\cdot, -t)` solving ICF in `Remark c3t0`
  (`lines 131–137`) via `periodicEllipse (-1 / 2)` on `Set.univ × Ioo (-1 / 2) (1 / 2)`.
- `erratum_prop_c4p2_and_setC`: disproves `Proposition c4p2` (`lines 439–445`) without sign bounds
  on $\alpha(0)$ and $\eta(0)$ and disproves `\eqref{s2}`-invariance of `setC_orig` (`line 461`).
- `erratum_lem_c41ld1`: disproves the eigenvalue sign pairing `\eqref{la}` in `Lemma c41ld1`
  (`lines 932–938`) at `a = 1, c = 1 / 2`.
- `erratum_prop_c4ld1`: disproves the `-τ` sign in `y₃` (`line 1041`) on
  `explicitLightlikeSoliton` and the missing `-a` factor in `\eqref{D}` (`lines 1041, 1045–1055`).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2109_03677

/-- **Counterexample to Remark `c3t0`** (`Self_similar_cone2021.tex`, lines 131–137):
on `I = Set.univ` and `J = Ioo (-1/2) (1/2) ∋ 0`, the homothety ellipse
`Xhat u t = √(1 - t) • periodicEllipse (-1/2) u` satisfies every standing and local hypothesis of
Remark `c3t0`, yet `(u, t) ↦ -assocCurve (fun v ↦ Xhat v (-t)) u` violates the inverse curvature
flow equation at `(0, 0)`. (The repaired equivalence holds with `+t` in `remark_c3t0`.) -/
theorem erratum_remark_c3t0 :
    let X : ℝ → Fin 3 → ℝ := periodicEllipse (-1 / 2)
    let I : Set ℝ := Set.univ
    let J : Set ℝ := Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)
    let Xhat : ℝ → ℝ → Fin 3 → ℝ := fun u t ↦ Real.sqrt (1 - t) • X u
    (IsOpen I ∧ I.OrdConnected ∧ I.Nonempty ∧
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ (∀ t ∈ J, -t ∈ J) ∧
      (∀ t ∈ J, IsSpacelikeCurveOn (fun v ↦ Xhat v t) I) ∧
      (∀ u ∈ I, Xhat u 0 = X u) ∧
      (∀ u ∈ I, ∀ t ∈ J, curvature (fun v ↦ Xhat v t) u ≠ 0) ∧
      (∀ u ∈ I, ∀ t ∈ J, DifferentiableAt ℝ (Xhat u) t) ∧
      (∀ u ∈ I, ∀ t ∈ J,
        DifferentiableAt ℝ (fun τ ↦ assocCurve (fun v ↦ Xhat v τ) u) t) ∧
      IsCurvatureFlow Xhat X I J) ∧
    ¬ IsInverseCurvatureFlow (fun u t ↦ -assocCurve (fun v ↦ Xhat v (-t)) u)
        (fun u ↦ -assocCurve X u) I J := by
  intro X I J Xhat
  have hk0 : (-1 / 2 : ℝ) < 0 := by norm_num
  obtain ⟨hE, hcurv, _, _, _⟩ := periodicEllipse_properties hk0
  have hXsp : IsSpacelikeCurveOn X I := (isEllipseOn_iff.mp hE).1
  obtain ⟨_, hCF_max⟩ := thm_c3t1_maximal hXsp hk0.ne hcurv
  have hXhat_eq : (fun u t ↦ Real.sqrt (2 * (-1 / 2 : ℝ) * t + 1) • X u) = Xhat := by
    funext u t; simp only [Xhat]; congr 2; ring
  have hJmax : J ⊆ {t | 0 < 2 * (-1 / 2 : ℝ) * t + 1} := fun t ht ↦ by
    change 0 < 2 * (-1 / 2 : ℝ) * t + 1
    linarith [ht.1, ht.2]
  have hCF_Jmax : IsCurvatureFlow Xhat X I {t | 0 < 2 * (-1 / 2 : ℝ) * t + 1} := by
    rw [hXhat_eq] at hCF_max; exact hCF_max
  have hJ_open : IsOpen J := isOpen_Ioo
  have hJ_ord : J.OrdConnected := ordConnected_Ioo
  have h0J : (0 : ℝ) ∈ J := by norm_num [J]
  have hJ_symm : ∀ t ∈ J, -t ∈ J := fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hpos_of_J : ∀ t ∈ J, 0 < 1 - t := fun t ht ↦ by linarith [ht.2]
  have hY_eq : ∀ u : ℝ, ∀ t ∈ J,
      assocCurve (fun v ↦ Xhat v t) u = (Real.sqrt (1 - t))⁻¹ • assocCurve X u :=
    fun u t ht ↦ by
      have hs := (frame_smul_o13 hXsp (Real.sqrt_pos.mpr (hpos_of_J t ht)) 1
        (mem_univ u)).2.2.2
      simpa [Xhat, o13_one_apply] using hs
  have hk_eq : ∀ u ∈ I, ∀ t ∈ J,
      curvature (fun v ↦ Xhat v t) u = (-1 / 2 : ℝ) / (Real.sqrt (1 - t)) ^ 2 :=
    fun u hu t ht ↦ by
      have hs := (frame_smul_o13 hXsp (Real.sqrt_pos.mpr (hpos_of_J t ht)) 1 hu).2.2.1
      rw [hcurv u hu] at hs
      simpa [Xhat, o13_one_apply] using hs
  have hCF_J : IsCurvatureFlow Xhat X I J :=
    IsCurvatureFlow.mk hXsp.isOpen hXsp.ordConnected hXsp.nonempty hJ_open hJ_ord h0J
      (fun t ht ↦ hCF_Jmax.spacelike (hJmax ht)) (fun u hu ↦ hCF_Jmax.init hu)
      (fun u hu t ht ↦ hCF_Jmax.differentiableAt hu (hJmax ht))
      (fun u hu t ht ↦ hCF_Jmax.eq hu (hJmax ht))
  refine ⟨⟨hXsp.isOpen, hXsp.ordConnected, hXsp.nonempty, hJ_open, hJ_ord, h0J, hJ_symm,
      fun t ht ↦ hCF_Jmax.spacelike (hJmax ht), fun u hu ↦ hCF_Jmax.init hu,
      fun u hu t ht ↦ ?_, fun u hu t ht ↦ hCF_Jmax.differentiableAt hu (hJmax ht),
      fun u _ t ht ↦ ?_, hCF_J⟩, ?_⟩
  · rw [hk_eq u hu t ht]
    exact div_ne_zero (by norm_num) (pow_ne_zero 2 (Real.sqrt_pos.mpr (hpos_of_J t ht)).ne')
  · have hpos := hpos_of_J t ht
    have hlin : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hsq : HasDerivAt (fun τ ↦ Real.sqrt (1 - τ)) (-1 / (2 * Real.sqrt (1 - t))) t :=
      hlin.sqrt hpos.ne'
    have hinv := hsq.inv (Real.sqrt_pos.mpr hpos).ne'
    have hev : (fun τ ↦ assocCurve (fun v ↦ Xhat v τ) u) =ᶠ[𝓝 t]
        fun τ ↦ (Real.sqrt (1 - τ))⁻¹ • assocCurve X u := by
      filter_upwards [hJ_open.mem_nhds ht] with τ hτ
      exact hY_eq u τ hτ
    exact (hinv.smul_const (assocCurve X u)).differentiableAt.congr_of_eventuallyEq hev
  · intro hICF
    have heq := hICF.eq (mem_univ (0 : ℝ)) h0J
    have hZ0 : (fun v ↦ -assocCurve (fun w ↦ Xhat w (-0)) v) = fun v ↦ -assocCurve X v := by
      funext v
      have h1 : (fun w ↦ Xhat w (-0)) = X := by
        funext w; simp [Xhat]
      rw [h1]
    have hkne : ∀ v ∈ I, curvature X v ≠ 0 := fun v hv ↦ by
      rw [hcurv v hv]; norm_num
    have hcurv0 : curvature (fun v ↦ -assocCurve (fun w ↦ Xhat w (-0)) v) 0 = -2 := by
      rw [hZ0, negAssoc_curvature_eq_inv hXsp hkne (mem_univ 0), hcurv 0 (mem_univ 0)]
      norm_num
    have hassoc0 : assocCurve (fun v ↦ -assocCurve (fun w ↦ Xhat w (-0)) v) 0 = -X 0 := by
      rw [hZ0, negAssoc_assocCurve_eq_neg hXsp hkne (mem_univ 0)]
    have hev_Z : (fun τ ↦ -assocCurve (fun v ↦ Xhat v (-τ)) 0) =ᶠ[𝓝 0]
        fun τ ↦ -(Real.sqrt (1 + τ))⁻¹ • assocCurve X 0 := by
      filter_upwards [hJ_open.mem_nhds h0J] with τ hτ
      have hneg := hJ_symm τ hτ
      have hY := hY_eq 0 (-τ) hneg
      rw [show (1 : ℝ) - -τ = 1 + τ by ring] at hY
      rw [hY, neg_smul]
    have hlin : HasDerivAt (fun τ : ℝ ↦ 1 + τ) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
    have hsq : HasDerivAt (fun τ ↦ Real.sqrt (1 + τ)) (1 / 2) 0 := by
      refine (hlin.sqrt (by norm_num)).congr_deriv ?_
      norm_num
    have hinv : HasDerivAt (fun τ ↦ -(Real.sqrt (1 + τ))⁻¹) (1 / 2) 0 := by
      refine (hsq.inv (by norm_num)).neg.congr_deriv ?_
      norm_num
    have hderiv0 : deriv (fun τ ↦ -assocCurve (fun v ↦ Xhat v (-τ)) 0) 0 =
        (1 / 2 : ℝ) • assocCurve X 0 := by
      have hd := (hinv.smul_const (assocCurve X 0)).congr_of_eventuallyEq hev_Z
      exact hd.deriv
    rw [hcurv0, hassoc0, hderiv0, minkowski3Inner_smul_left, minkowski3Inner_neg_right,
      minkowski3Inner_comm (assocCurve X 0) (X 0), minkowski3Inner_X_assocCurve hXsp (mem_univ 0)]
      at heq
    norm_num at heq

/-- **Counterexample to `Proposition c4p2` and `\eqref{h}`** (`Self_similar_cone2021.tex`,
lines 439–445, 461):
1. Without $\alpha(0) < 0$, `(1, 0, -1/2)` solves `\eqref{s2}` (`a = 1, c = -1/2`) with
   `2α₀η₀ + τ₀² = -1` and `≠ 0`, yet no $Q_+^2$-curve satisfies `⟨X 0, e₁⟩ = 1`.
2. Without $\alpha(0) \le 0$, `(1, 0, 0)` solves `\eqref{s2}` (`a = 1, c = 0`) with
   `2α₀η₀ + τ₀² = 0` and `≠ 0`, yet no $Q_+^2$-curve satisfies `⟨X 0, e₂⟩ = 1`.
3. Omitting $\eta \ge 0$ in `setC_orig` (`line 461`), `(0, 0, -1) ∈ setC_orig \ setC`: the
   maximal `\eqref{s2}` solution (`a = 1, c = 0`) leaves `setC_orig` immediately for `s > 0`, and
   no $Q_+^2$-curve satisfies `⟨Y 0, e₂⟩ = -1`. -/
theorem erratum_prop_c4p2_and_setC :
    let ψ₁ : ℝ → ℝ × ℝ × ℝ := fun _ ↦ (1, 0, -1 / 2)
    let ψ₂ : ℝ → ℝ × ℝ × ℝ := fun _ ↦ (1, 0, 0)
    let q₀ : ℝ × ℝ × ℝ := (0, 0, -1)
    (IsSsSolOn 1 (-1 / 2) ψ₁ Set.univ ∧ ψ₁ 0 ≠ 0 ∧ ssInvariant (ψ₁ 0) = -1 ∧
      ¬ ∃ (X : ℝ → Fin 3 → ℝ) (I : Set ℝ), (0 : ℝ) ∈ I ∧ IsSpacelikeCurveOn X I ∧
        minkowski3Inner (X 0) e1Vec = (ψ₁ 0).1) ∧
    (IsSsSolOn 1 0 ψ₂ Set.univ ∧ ψ₂ 0 ≠ 0 ∧ ssInvariant (ψ₂ 0) = 0 ∧
      ¬ ∃ (X : ℝ → Fin 3 → ℝ) (I : Set ℝ), (0 : ℝ) ∈ I ∧ IsSpacelikeCurveOn X I ∧
        minkowski3Inner (X 0) e2Vec = (ψ₂ 0).1) ∧
    (q₀ ∈ setC_orig ∧ q₀ ∉ setC ∧
      (∃ (I : Set ℝ) (ψ : ℝ → ℝ × ℝ × ℝ), IsMaximalSsSol 1 0 ψ I ∧ ψ 0 = q₀ ∧
        ∃ s ∈ I, 0 < s ∧ ψ s ∉ setC_orig) ∧
      ¬ ∃ (X : ℝ → Fin 3 → ℝ) (I : Set ℝ), (0 : ℝ) ∈ I ∧ IsSpacelikeCurveOn X I ∧
        minkowski3Inner (assocCurve X 0) e2Vec = q₀.2.2) := by
  intro ψ₁ ψ₂ q₀
  have he2 : e2Vec ∈ posLightCone := by rw [posLightCone_eq_coord, e2Vec_def]; norm_num
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · refine isSsSolOn_iff.mpr ⟨isOpen_univ, ordConnected_univ, mem_univ 0, fun s _ ↦ ?_⟩
    rw [show ssVecField 1 (-1 / 2) (ψ₁ s) = 0 by
      ext <;> simp [ψ₁, ssVecField_def]]
    exact hasDerivAt_const s _
  · intro h; have := congrArg Prod.fst h; norm_num [ψ₁] at this
  · norm_num [ψ₁, ssInvariant_mk]
  · rintro ⟨X, I, h0I, hX, heq⟩
    have hp := (mem_posLightCone_iff.mp (hX.mem_posLightCone h0I)).2.2
    have hα : minkowski3Inner (X 0) e1Vec = -(X 0 0) := by
      simp [e1Vec_def, minkowski3Inner_apply]
    dsimp [ψ₁] at heq
    linarith
  · refine isSsSolOn_iff.mpr ⟨isOpen_univ, ordConnected_univ, mem_univ 0, fun s _ ↦ ?_⟩
    rw [show ssVecField 1 0 (ψ₂ s) = 0 by ext <;> simp [ψ₂, ssVecField_def]]
    exact hasDerivAt_const s _
  · intro h; have := congrArg Prod.fst h; norm_num [ψ₂] at this
  · norm_num [ψ₂, ssInvariant_mk]
  · rintro ⟨X, I, h0I, hX, heq⟩
    have hle := minkowski3Inner_nonpos_of_mem_posLightCone (hX.mem_posLightCone h0I) he2
    dsimp [ψ₂] at heq
    linarith
  · rw [mem_setC_orig_iff, ssInvariant_mk]
    refine ⟨fun h ↦ by have := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) h; norm_num [q₀] at this,
      by norm_num [q₀], by norm_num [q₀]⟩
  · intro hC
    have := (mem_setC_iff.mp hC).2.2.2
    norm_num [q₀] at this
  · obtain ⟨I, ψ, hψ0, hmax⟩ := exists_maximalSsSol 1 0 q₀
    have hsol := hmax.isSsSolOn
    have h0I := hsol.zero_mem
    let α : ℝ → ℝ := fun t ↦ (ψ t).1
    have hc : ContinuousAt α 0 :=
      (hasDerivAt_alpha hsol h0I).continuousAt
    have hd1 : deriv α 0 = 0 := by
      rw [deriv_alpha_eq hsol h0I, hψ0]
    have hd2 : HasDerivAt (deriv α) 1 0 := by
      have h2 := hasDerivAt2_alpha hsol h0I
      rw [hψ0] at h2
      simpa [α, q₀] using h2
    have hmin := strictLocalMin_of_hasDerivAt2_pos hc hd1 hd2 one_pos
    have hI_ev : ∀ᶠ s in 𝓝[>] 0, s ∈ I := nhdsWithin_le_nhds (hsol.isOpen.mem_nhds h0I)
    have hpos_ev : ∀ᶠ s in 𝓝[>] 0, s ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    have hgt : ∀ᶠ s in 𝓝[>] 0, s ∈ I ∧ 0 < s ∧ α 0 < α s :=
      hI_ev.and (hpos_ev.and ((nhdsGT_le_nhdsNE 0) hmin))
    obtain ⟨s, hsI, hspos, hlt⟩ := hgt.exists
    have hα0 : α 0 = 0 := by dsimp only [α]; rw [hψ0]
    refine ⟨I, ψ, hmax, hψ0, s, hsI, hspos, fun hC ↦ ?_⟩
    have := (mem_setC_orig_iff.mp hC).2.2
    linarith
  · rintro ⟨X, I, h0I, hX, heq⟩
    have hY : -assocCurve X 0 ∈ posLightCone :=
      neg_mem_posLightCone_iff.mpr (assocCurve_mem_negLightCone hX h0I)
    have hle := minkowski3Inner_nonpos_of_mem_posLightCone hY he2
    rw [minkowski3Inner_neg_left] at hle
    dsimp [q₀] at heq
    linarith

/-- **Counterexample to `\eqref{la}` in `Lemma c41ld1`** (`Self_similar_cone2021.tex`,
lines 932–938): at `a = 1, c = 1 / 2`, `p = posRatioSaddlePt (1 / 2) = (-1, 0, -1 / 2) ∈ setS`,
and the source formulas `(1 ± √5) / 2` (stated for `p`) and `(-1 ± √5) / 2` (stated for `-p`)
are NOT eigenvalues of `dΦ_p|_{T_p S}` and `dΦ_{-p}|_{T_{-p} S}` respectively. (The repaired
eigenvalues are proved in `lem_c41ld1`.) -/
theorem erratum_lem_c41ld1 :
    let p := posRatioSaddlePt (1 / 2)
    p ∈ setS ∧ (-p) ∈ setS ∧ ssVecField 1 (1 / 2) p = 0 ∧ ssVecField 1 (1 / 2) (-p) = 0 ∧
    (¬ ∃ w ∈ tangentS (1 / 2), w ≠ 0 ∧
      fderiv ℝ (ssVecField 1 (1 / 2)) p w = ((1 + Real.sqrt 5) / 2) • w) ∧
    (¬ ∃ w ∈ tangentS (1 / 2), w ≠ 0 ∧
      fderiv ℝ (ssVecField 1 (1 / 2)) p w = ((1 - Real.sqrt 5) / 2) • w) ∧
    (¬ ∃ w ∈ tangentS (1 / 2), w ≠ 0 ∧
      fderiv ℝ (ssVecField 1 (1 / 2)) (-p) w = ((-1 + Real.sqrt 5) / 2) • w) ∧
    (¬ ∃ w ∈ tangentS (1 / 2), w ≠ 0 ∧
      fderiv ℝ (ssVecField 1 (1 / 2)) (-p) w = ((-1 - Real.sqrt 5) / 2) • w) := by
  intro p
  obtain ⟨hpS, hnpS, hpz, hnpz, _, _, _, _, heig_p, heig_np⟩ :=
    lem_c41ld1 (a := 1) (c := 1 / 2) one_pos (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_ne_1 : Real.sqrt 5 ≠ 1 := fun h ↦ by nlinarith [hsq5]
  have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have heq_a : (1 : ℝ) ^ 2 + 16 * (1 / 2 : ℝ) ^ 2 = 5 := by norm_num
  have heq_c : 2 * Real.sqrt (2 * (1 / 2 : ℝ)) = 2 := by norm_num
  refine ⟨hpS, hnpS, hpz, hnpz, ?_, ?_, ?_, ?_⟩
  · rw [heig_p, heq_a, heq_c]
    rintro (h | h) <;> linarith
  · rw [heig_p, heq_a, heq_c]
    rintro (h | h) <;> [exact h5_ne_1 (by linarith); linarith]
  · rw [heig_np, heq_a, heq_c]
    rintro (h | h) <;> [linarith; exact h5_ne_1 (by linarith)]
  · rw [heig_np, heq_a, heq_c]
    rintro (h | h) <;> linarith

/-- **Counterexample to `Proposition c4ld1` and `\eqref{D}`** (`Self_similar_cone2021.tex`,
lines 1041, 1045–1055):
1. Along the explicit $D = 0$ lightlike soliton `explicitLightlikeSoliton` (`a = 1, c = 0`)
   satisfying the orientation $\tilde{T} = \tilde{X} \times \tilde{Y}$ (`line 1106`), the source
   formula `(η x₃ - τ) / α` equals `-3 / 2 ≠ -15 / 2 = assocCurve X₀ 0 2`.
2. Differentiating `icfLightlikeAntideriv 1 (-(s / 2) + 1)` at `s = 0` gives `-1 / 8` rather than
   `(1^(3/2) + 1)^(-2) = 1 / 4`, missing the `-a` factor from `dr/ds = -1/a`.
3. Even at `a = 1, c = 0, D = 1`, substituting `-\text{RHS}(\eqref{D})` into `\tilde{x}_3`
   violates `\tilde{x}_3'(0) + (2\tilde{\eta}(0)/\tilde{\tau}(0))\tilde{x}_3(0) = -1` for every
   constant `C` (its LHS evaluates to `+1`). -/
theorem erratum_prop_c4ld1 :
    let X₀ := explicitLightlikeSoliton
    let I := Iio (1 : ℝ)
    let ψ₀ : ℝ → ℝ × ℝ × ℝ := fun s ↦ (-(2 / 9 : ℝ) * (1 - s) ^ 3, (2 / 3 : ℝ) * (1 - s) ^ 2, 1 - s)
    (IsSpacelikeCurveOn X₀ I ∧ IsUnitSpeedOn X₀ I ∧ IsIcfSsSolOn 1 0 ψ₀ I ∧
      ψ₀ 0 ∈ setC ∧ (∀ s ∈ I, minkowski3Cross (X₀ s) (assocCurve X₀ s) = unitTangent X₀ s) ∧
      ((ψ₀ 0).2.2 * X₀ 0 2 - (ψ₀ 0).2.1) / (ψ₀ 0).1 ≠ assocCurve X₀ 0 2) ∧
    (HasDerivAt (fun s ↦ icfLightlikeAntideriv 1 (-(s / 2) + 1)) (-(1 / 8 : ℝ)) 0 ∧
      ((1 : ℝ) ^ ((3 : ℝ) / 2) + 1) ^ (-2 : ℤ) = (1 / 4 : ℝ)) ∧
    (∀ C : ℝ,
      let x₃_src : ℝ → ℝ := fun s ↦
        ((1 - s) ^ ((3 : ℝ) / 2) + 1) ^ 2 * (-icfLightlikeAntideriv 1 (1 - s) + C)
      HasDerivAt x₃_src (1 - 6 * (-icfLightlikeAntideriv 1 1 + C)) 0 ∧
      deriv x₃_src 0 + (2 * (1 : ℝ) / (4 / 3)) * x₃_src 0 = 1) := by
  intro X₀ I ψ₀
  have hp := explicitLightlikeSoliton_properties
  have h0I : (0 : ℝ) ∈ I := hp.1
  have hcross := hp.2.2.2.2.2.2.2.2.1
  have hy3 := hp.2.2.2.2.2.2.2.2.2.1 0 h0I
  have hX0 := hp.2.2.2.2.2.1
  refine ⟨⟨hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.1, hp.2.1, hcross, ?_⟩, ⟨?_, ?_⟩, fun C ↦ ?_⟩
  · have hX02 : X₀ 0 2 = 1 := by dsimp only [X₀]; rw [hX0]; simp
    rw [hy3, hX02]
    norm_num [ψ₀]
  · have harg : HasDerivAt (fun s : ℝ ↦ -(s / 2) + 1) (-(1 / 2 : ℝ)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).div_const 2).neg).add_const 1
    have hd0 : HasDerivAt (icfLightlikeAntideriv 1)
        (((-(0 / 2 : ℝ) + 1) ^ ((3 : ℝ) / 2) + 1) ^ (-2 : ℤ)) (-(0 / 2 : ℝ) + 1) := by
      have h := hasDerivAt_icfLightlikeAntideriv (D := 1) (r := 1) one_pos one_pos
      simpa using h
    have hd := hd0.comp 0 harg
    refine hd.congr_deriv ?_
    norm_num
  · norm_num
  · intro x₃_src
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).congr_deriv (by ring)
    have hrpow : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ ((3 : ℝ) / 2) + 1) (-(3 / 2 : ℝ)) 0 := by
      have h := (h1.rpow_const (p := (3 : ℝ) / 2)
        (Or.inl (by norm_num : (1 - (0 : ℝ)) ≠ 0))).add_const 1
      refine h.congr_deriv ?_
      norm_num
    have hsq : HasDerivAt (fun s : ℝ ↦ ((1 - s) ^ ((3 : ℝ) / 2) + 1) ^ 2) (-6) 0 := by
      have h := hrpow.pow 2
      refine h.congr_deriv ?_
      norm_num
    have hanti : HasDerivAt (fun s : ℝ ↦ -icfLightlikeAntideriv 1 (1 - s) + C) (1 / 4) 0 := by
      have hd0 : HasDerivAt (icfLightlikeAntideriv 1)
          ((((1 - (0 : ℝ)) ^ ((3 : ℝ) / 2) + 1) ^ (-2 : ℤ))) (1 - (0 : ℝ)) := by
        have h := hasDerivAt_icfLightlikeAntideriv (D := 1) (r := 1) one_pos one_pos
        simpa using h
      have hcomp := hd0.comp 0 h1
      refine (hcomp.neg.add_const C).congr_deriv ?_
      norm_num
    have hprod : HasDerivAt x₃_src (1 - 6 * (-icfLightlikeAntideriv 1 1 + C)) 0 := by
      refine (hsq.mul hanti).congr_deriv ?_
      norm_num
      ring
    refine ⟨hprod, ?_⟩
    rw [hprod.deriv]
    dsimp only [x₃_src]
    norm_num
    ring

end Papers.arxiv_2109_03677
