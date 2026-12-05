module

/- Source paper attribution (adapted work):
Adapted by AI-generated Lean 4 formalization from: Ryo Ikehata,
"$L^{2}$-blowup estimates of the plate equation", arXiv:2112.07142
(https://arxiv.org/abs/2112.07142). Copyright © 2021 Ryo Ikehata.
Source distributed under Creative Commons Attribution 4.0 International
(CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
This adapted formalization is provided without warranties of any kind
(Section 5, Disclaimer of Warranties, CC BY 4.0) and does not imply
endorsement by the original author. -/

public import PaperLib.Analysis.PDE.BiharmonicWave.Basic
public import PaperLib.Analysis.PDE.BiharmonicWave.Energy
public import PaperLib.Analysis.PDE.BiharmonicWave.Multiplier
public import PaperLib.Analysis.PDE.BiharmonicWave.Solution

import PaperLib.Analysis.Fourier.WeightedMoment.Oscillatory
import PaperLib.Analysis.Fourier.WeightedMoment.Witnesses
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Higher-Dimensional $L^{2}$-Upper Bound Estimates for the Plate Equation

Formalization of Section 2 and Section 4 (Proposition 4.1) of Ryo Ikehata,
*$L^{2}$-blowup estimates of the plate equation*, `arXiv:2112.07142` (`main.tex`),
for the whole-space biharmonic plate equation
$u_{tt} + \Delta^{2} u = 0$ on $\mathbb{R}^{n}$ in higher dimensions $n \ge 5$ (and the
counterexample remark for $n \ge 4$).

1. **Second-order Rellich inequality and primitive energy bound**:
   specializes the Davies–Hinz multidimensional second-order Rellich inequality on
   `EuclideanSpace ℝ (Fin n)` (`n ≥ 5`) and the temporal primitive energy identity, and deduces
   the global $L^{2}$-bound $\|u(t)\|_{L^{2}}^{2} \le C(\|u_{0}\|_{L^{2}}^{2}
   + \int_{\mathbb{R}^{n}} |x|^{4} |u_{1}(x)|^{2}\,dx)$ for $t \ge 0$ when
   $|x|^{2} u_{1} \in L^{2}(\mathbb{R}^{n})$.
2. **Critical counterexample and second-order Sobolev embedding**:
   records for $n \ge 4$ an explicit radial function $u_{1} \in L^{2}(\mathbb{R}^{n})$ with
   $|x|^{2} u_{1} \in L^{2}(\mathbb{R}^{n})$ and $u_{1} \notin L^{1}(\mathbb{R}^{n})$, together
   with the whole-space Sobolev embedding $H^{2}(\mathbb{R}^{n}) \hookrightarrow
   L^{2n/(n-4)}(\mathbb{R}^{n})$ for $n \ge 5$.
3. **Fourier-analytic $L^{2}$-upper bound without Hardy inequality**:
   proves for $n \ge 5$ and $u_{1} \in L^{2}(\mathbb{R}^{n}) \cap L^{1}(\mathbb{R}^{n})$ the
   uniform estimate $\|u(t)\|_{L^{2}} \le C(\|u_{0}\|_{L^{2}} + \|u_{1}\|_{L^{2}}
   + \|u_{1}\|_{L^{1}})$ for $t \ge 0$ via Plancherel and the low- and high-frequency split
   $\{|\xi| \le 1\} \cup \{|\xi| > 1\}$.
4. **Active non-vacuity witness**:
   constructs a 5D Gaussian Cauchy pair $(u_{0}, u_{1})$ satisfying all hypotheses of both
   upper-bound propositions with strictly positive plate energy and positive weighted/unweighted
   velocity moments.

## Main declarations

* `Papers.arxiv_2112_07142.lemma_two_one`, `Papers.arxiv_2112_07142.primitive_energy_identity`,
  `Papers.arxiv_2112_07142.proposition_two_one`, `Papers.arxiv_2112_07142.remark_two_two`,
  `Papers.arxiv_2112_07142.lemma_two_two`, `Papers.arxiv_2112_07142.proposition_two_two`,
  `Papers.arxiv_2112_07142.exists_fin_five_gaussian_higherDim_witness`.

## Source correspondence

* `main.tex` (`arXiv:2112.07142`):
  * Section 2, Lemma 2.1: `Papers.arxiv_2112_07142.lemma_two_one`.
  * Section 2, Eq. (2.3): `Papers.arxiv_2112_07142.primitive_energy_identity`.
  * Section 2, Proposition 2.1: `Papers.arxiv_2112_07142.proposition_two_one`.
  * Section 2, Remark 2.2: `Papers.arxiv_2112_07142.remark_two_two`.
  * Section 2, Lemma 2.2: `Papers.arxiv_2112_07142.lemma_two_two`.
  * Section 4, Proposition 4.1: `Papers.arxiv_2112_07142.proposition_two_two`.
  * Section 2 & 4 intended-domain witness: `exists_fin_five_gaussian_higherDim_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_07142

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real RealInnerProductSpace
open TauCeti

section Helpers

private lemma volume_restrict_top_eq (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma ae_volume_eq_restrict_top (n : ℕ) :
    ae (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      ae ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) := by
  rw [volume_restrict_top_eq]

private lemma integral_sq_lp_eq_norm_sq {n : ℕ}
    (f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))) :
    ∫ x, (f x) ^ 2 = ‖f‖ ^ 2 := by
  let f' : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (volume_restrict_top_eq n) f
  have hnorm : ‖f‖ = ‖f'‖ :=
    ((castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (volume_restrict_top_eq n)).norm_map f).symm
  rw [hnorm, ← Lp.integral_norm_sq_eq_norm_sq f']
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only [f']
  rw [coeFn_castLpₗᵢ, Real.norm_eq_abs, sq_abs]

private lemma inner_lp_eq_integral_mul {n : ℕ}
    (f g : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))) :
    ⟪f, g⟫_ℝ = ∫ x, f x * g x := by
  rw [L2.inner_def]
  have hcon :
      ∫ x : EuclideanSpace ℝ (Fin n),
          ⟪(f : EuclideanSpace ℝ (Fin n) → ℝ) x, (g : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ
          ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
            ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) :
              Set (EuclideanSpace ℝ (Fin n)))) =
        ∫ x : EuclideanSpace ℝ (Fin n),
          ⟪(f : EuclideanSpace ℝ (Fin n) → ℝ) x, (g : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    congr 1
    exact volume_restrict_top_eq n
  rw [hcon]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma nontrivial_euclideanSpace_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by simp⟩⟩

end Helpers

/-! ### Section 2: Hardy–Rellich Inequality, Energy Method, and Sobolev Embedding -/

section SectionTwo

/-- **Davies–Hinz second-order Rellich inequality** on `EuclideanSpace ℝ (Fin n)` for `5 ≤ n`:
there exists `Cstar > 0` depending only on `n` such that for every `w ∈ W^{2,2}(ℝⁿ)`,
`x ↦ (Wkp.value 2 w x) ^ 2 / ‖x‖ ^ 4` is integrable and
`∫ x, (Wkp.value 2 w x) ^ 2 / ‖x‖ ^ 4 ≤ Cstar * ∫ x, (Wkp.weakLaplacianCLM w x) ^ 2`. -/
theorem lemma_two_one {n : ℕ} (hn : 5 ≤ n) :
    ∃ Cstar > 0,
      ∀ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2,
        Integrable (fun x ↦ (Wkp.value 2 w x) ^ 2 / ‖x‖ ^ 4) volume ∧
          ∫ x, (Wkp.value 2 w x) ^ 2 / ‖x‖ ^ 4 ≤
            Cstar * ∫ x, (Wkp.weakLaplacianCLM w x) ^ 2 := by
  have hn' : 5 ≤ finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace_fin] using hn
  obtain ⟨Cstar, hCpos, hle⟩ :=
    Wkp.exists_const_integral_value_sq_div_norm_pow_four_le
      (E := EuclideanSpace ℝ (Fin n)) hn'
  exact ⟨Cstar, hCpos, fun w ↦
    ⟨Wkp.integrable_value_sq_div_norm_pow_four hn' w, hle w⟩⟩

/-- **Temporal primitive energy identity** on `EuclideanSpace ℝ (Fin n)`:
for any biharmonic plate energy solution `u` with Cauchy data `(u₀, u₁)` and temporal primitive
`U(t) = ∫₀ᵗ u(s) ds`,
`(1 / 2) * (‖u(t)‖² + ‖Δ_w U(t)‖²) = (1 / 2) * ‖u₀‖² + ⟪u₁, U(t)⟫_{L²}` for all `t : ℝ`. -/
theorem primitive_energy_identity {n : ℕ}
    {u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2}
    {u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2}
    {u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : TauCeti.PDE.IsPlateEnergySolution u u₀ u₁) (t : ℝ) :
    (1 / 2 : ℝ) *
        (‖Wkp.value 2 (u t)‖ ^ 2 +
          ‖Wkp.weakLaplacianCLM (TauCeti.PDE.platePrimitive u t)‖ ^ 2) =
      (1 / 2 : ℝ) * ‖Wkp.value 2 u₀‖ ^ 2 +
        ⟪u₁, Wkp.value 2 (TauCeti.PDE.platePrimitive u t)⟫_ℝ :=
  TauCeti.PDE.platePrimitive_energy_identity hu t

/-- **Higher-dimensional $L^{2}$-upper bound via the Rellich inequality** (`5 ≤ n`):
there exists `C > 0` depending only on `n` such that every biharmonic plate energy solution `u`
with Cauchy data `(u₀, u₁)` satisfying `Integrable (fun x ↦ ‖x‖ ^ 4 * (u₁ x) ^ 2) volume` obeys
`‖Wkp.value 2 (u t)‖ ^ 2 ≤ C * (‖Wkp.value 2 u₀‖ ^ 2 + ∫ x, ‖x‖ ^ 4 * (u₁ x) ^ 2)`
for all `t ≥ 0`. -/
theorem proposition_two_one {n : ℕ} (hn : 5 ≤ n) :
    ∃ C > 0,
      ∀ (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2)
        (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))))
        {u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2},
        TauCeti.PDE.IsPlateEnergySolution u u₀ u₁ →
          Integrable (fun x ↦ ‖x‖ ^ 4 * (u₁ x) ^ 2) volume →
          ∀ t : ℝ, 0 ≤ t →
            ‖Wkp.value 2 (u t)‖ ^ 2 ≤
              C * (‖Wkp.value 2 u₀‖ ^ 2 + ∫ x, ‖x‖ ^ 4 * (u₁ x) ^ 2) := by
  obtain ⟨Cstar, hCpos, hrellich⟩ := lemma_two_one hn
  refine ⟨max 1 Cstar, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro u₀ u₁ u hu hu₁_int t _
  let E := EuclideanSpace ℝ (Fin n)
  let v : Wkp (volume : Measure E) ⊤ 2 2 := TauCeti.PDE.platePrimitive u t
  obtain ⟨hint_v, hv_le⟩ := hrellich v
  have hlap_sq : ∫ x : E, (Wkp.weakLaplacianCLM v x) ^ 2 = ‖Wkp.weakLaplacianCLM v‖ ^ 2 :=
    integral_sq_lp_eq_norm_sq (Wkp.weakLaplacianCLM v)
  rw [hlap_sq] at hv_le
  have hmeas_u₁ : AEStronglyMeasurable (u₁ : E → ℝ) volume := by
    have hae := ae_volume_eq_restrict_top n
    rw [AEStronglyMeasurable, hae]
    exact Lp.aestronglyMeasurable u₁
  have hmeas_v : AEStronglyMeasurable (Wkp.value 2 v : E → ℝ) volume := by
    have hae := ae_volume_eq_restrict_top n
    rw [AEStronglyMeasurable, hae]
    exact Lp.aestronglyMeasurable (Wkp.value 2 v)
  let f : E → ℝ := fun x ↦ ‖x‖ ^ 2 * |(u₁ : E → ℝ) x|
  let g : E → ℝ := fun x ↦ |(Wkp.value 2 v : E → ℝ) x| / ‖x‖ ^ 2
  have hf_mem : MemLp f 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm
      ((continuous_norm.pow 2).aestronglyMeasurable.mul
        (continuous_abs.comp_aestronglyMeasurable hmeas_u₁))).2 ?_
    refine hu₁_int.congr (.of_forall fun x ↦ ?_)
    dsimp only [f, Pi.mul_apply, Pi.pow_apply]
    rw [Real.norm_eq_abs, sq_abs, mul_pow, sq_abs, ← pow_mul]
  have hg_mem : MemLp g 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm
      ((continuous_abs.comp_aestronglyMeasurable hmeas_v).mul
        ((continuous_norm.pow 2).measurable.inv.aestronglyMeasurable))).2 ?_
    refine hint_v.congr (.of_forall fun x ↦ ?_)
    dsimp only [g, Pi.mul_apply, Pi.pow_apply, Pi.inv_apply]
    rw [Real.norm_eq_abs, sq_abs, div_eq_mul_inv, mul_pow, inv_pow, sq_abs, ← pow_mul]
  let F : Lp ℝ 2 (volume : Measure E) := hf_mem.toLp f
  let G : Lp ℝ 2 (volume : Measure E) := hg_mem.toLp g
  have hF_sq : ‖F‖ ^ 2 = ∫ x : E, ‖x‖ ^ 4 * (u₁ x) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq F]
    refine integral_congr_ae (hf_mem.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only
    rw [show (F : E → ℝ) x = f x from hx, Real.norm_eq_abs, sq_abs]
    dsimp only [f]
    rw [mul_pow, sq_abs, ← pow_mul]
  have hG_sq : ‖G‖ ^ 2 = ∫ x : E, (Wkp.value 2 v x) ^ 2 / ‖x‖ ^ 4 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq G]
    refine integral_congr_ae (hg_mem.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only
    rw [show (G : E → ℝ) x = g x from hx, Real.norm_eq_abs, sq_abs]
    dsimp only [g]
    rw [div_pow, sq_abs, ← pow_mul]
  have hnt := nontrivial_euclideanSpace_of_one_le (by omega : 1 ≤ n)
  have hnull : ∀ᵐ x ∂(volume : Measure E), x ≠ 0 := by rw [ae_iff]; simp [measure_singleton]
  have hint_prod : Integrable (fun x : E ↦ (u₁ : E → ℝ) x * (Wkp.value 2 v : E → ℝ) x) volume := by
    let u₁' := castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (volume_restrict_top_eq n) u₁
    let v' := castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (volume_restrict_top_eq n) (Wkp.value 2 v)
    refine (L2.integrable_inner (𝕜 := ℝ) u₁' v').congr (.of_forall fun x ↦ ?_)
    dsimp only [u₁', v']
    simp only [RCLike.inner_apply, conj_trivial, coeFn_castLpₗᵢ]
    rw [mul_comm]
  have hint_FG : Integrable (fun x : E ↦ f x * g x) volume := by
    refine (L2.integrable_inner (𝕜 := ℝ) F G).congr ?_
    filter_upwards [hf_mem.coeFn_toLp, hg_mem.coeFn_toLp] with x hx1 hx2
    simp only [RCLike.inner_apply, conj_trivial]
    rw [show (F : E → ℝ) x = f x from hx1, show (G : E → ℝ) x = g x from hx2, mul_comm]
  have hinner_le : ⟪u₁, Wkp.value 2 v⟫_ℝ ≤ ‖F‖ * ‖G‖ := by
    have h1 : ⟪u₁, Wkp.value 2 v⟫_ℝ ≤ ∫ x : E, f x * g x := by
      rw [inner_lp_eq_integral_mul u₁ (Wkp.value 2 v)]
      refine integral_mono_ae hint_prod hint_FG (hnull.mono fun x hx ↦ ?_)
      have hnorm2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
      calc (u₁ : E → ℝ) x * (Wkp.value 2 v : E → ℝ) x
          ≤ |(u₁ : E → ℝ) x| * |(Wkp.value 2 v : E → ℝ) x| :=
            (le_abs_self _).trans_eq (abs_mul _ _)
        _ = f x * g x := by
            dsimp only [f, g]
            field_simp [hnorm2]
    have h2 : ∫ x : E, f x * g x = ⟪F, G⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf_mem.coeFn_toLp, hg_mem.coeFn_toLp] with x hx1 hx2
      simp only [RCLike.inner_apply, conj_trivial]
      rw [show (F : E → ℝ) x = f x from hx1, show (G : E → ℝ) x = g x from hx2, mul_comm]
    exact h1.trans (h2.symm ▸ (le_abs_self _).trans (abs_real_inner_le_norm F G))
  have hamgm : ‖F‖ * ‖G‖ ≤ (Cstar / 2) * ‖F‖ ^ 2 + (1 / (2 * Cstar)) * ‖G‖ ^ 2 := by
    have hsq0 : 0 ≤ (Cstar * ‖F‖ - ‖G‖) ^ 2 := sq_nonneg _
    have h2C : 0 < 2 * Cstar := by positivity
    have hmul : (2 * Cstar) * (‖F‖ * ‖G‖) ≤
        (2 * Cstar) * ((Cstar / 2) * ‖F‖ ^ 2 + (1 / (2 * Cstar)) * ‖G‖ ^ 2) := by
      have hid : (2 * Cstar) * ((Cstar / 2) * ‖F‖ ^ 2 + (1 / (2 * Cstar)) * ‖G‖ ^ 2) =
          Cstar ^ 2 * ‖F‖ ^ 2 + ‖G‖ ^ 2 := by
        field_simp [hCpos.ne']
      rw [hid]
      nlinarith [hsq0]
    exact le_of_mul_le_mul_left hmul h2C
  have hG_bound : (1 / (2 * Cstar)) * ‖G‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖Wkp.weakLaplacianCLM v‖ ^ 2 := by
    rw [hG_sq]
    calc (1 / (2 * Cstar)) * ∫ x : E, (Wkp.value 2 v x) ^ 2 / ‖x‖ ^ 4
        ≤ (1 / (2 * Cstar)) * (Cstar * ‖Wkp.weakLaplacianCLM v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hv_le (by positivity)
      _ = (1 / 2 : ℝ) * ‖Wkp.weakLaplacianCLM v‖ ^ 2 := by field_simp [hCpos.ne']
  have hid := primitive_energy_identity hu t
  change (1 / 2 : ℝ) * (‖Wkp.value 2 (u t)‖ ^ 2 + ‖Wkp.weakLaplacianCLM v‖ ^ 2) =
    (1 / 2 : ℝ) * ‖Wkp.value 2 u₀‖ ^ 2 + ⟪u₁, Wkp.value 2 v⟫_ℝ at hid
  rw [hF_sq] at hamgm
  have hmain : ‖Wkp.value 2 (u t)‖ ^ 2 ≤
      ‖Wkp.value 2 u₀‖ ^ 2 + Cstar * ∫ x : E, ‖x‖ ^ 4 * (u₁ x) ^ 2 := by
    linarith [hid, hinner_le, hamgm, hG_bound]
  have hA_nn : 0 ≤ ∫ x : E, ‖x‖ ^ 4 * (u₁ x) ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg (pow_nonneg (norm_nonneg x) 4) (sq_nonneg _)
  calc ‖Wkp.value 2 (u t)‖ ^ 2
      ≤ 1 * ‖Wkp.value 2 u₀‖ ^ 2 + Cstar * ∫ x : E, ‖x‖ ^ 4 * (u₁ x) ^ 2 := by
        simpa only [one_mul] using hmain
    _ ≤ max 1 Cstar * ‖Wkp.value 2 u₀‖ ^ 2 +
          max 1 Cstar * ∫ x : E, ‖x‖ ^ 4 * (u₁ x) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hA_nn)
    _ = max 1 Cstar * (‖Wkp.value 2 u₀‖ ^ 2 + ∫ x : E, ‖x‖ ^ 4 * (u₁ x) ^ 2) := by ring

/-- **Critical weighted-$L^2$ vs. $L^1$ counterexample** for `4 ≤ n`:
there exists `u₁ ∈ L²(ℝⁿ)` with `∫ x, ‖x‖ ^ 4 * (u₁ x) ^ 2 < ∞` that is not in `L¹(ℝⁿ)`. -/
theorem remark_two_two {n : ℕ} (hn : 4 ≤ n) :
    ∃ u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))),
      Integrable (fun x ↦ ‖x‖ ^ 4 * (u₁ x) ^ 2) volume ∧
        ¬ Integrable (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) volume := by
  have hmem : MemLp (ikehataCriticalFun n) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [volume_restrict_top_eq]
    exact memLp_two_ikehataCriticalFun hn
  let u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n)))) := hmem.toLp (ikehataCriticalFun n)
  have hu₁_ae : (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] ikehataCriticalFun n := by
    have hae := hmem.coeFn_toLp
    rw [Filter.EventuallyEq, ← ae_volume_eq_restrict_top n] at hae
    exact hae
  refine ⟨u₁, ?_, ?_⟩
  · refine (integrable_norm_pow_four_mul_ikehataCriticalFun_sq hn).congr ?_
    filter_upwards [hu₁_ae] with x hx
    rw [hx]
  · intro hint
    exact not_integrable_ikehataCriticalFun (by omega : 1 ≤ n) (hint.congr hu₁_ae)

/-- **Second-order whole-space Sobolev embedding** on `EuclideanSpace ℝ (Fin n)` for `5 ≤ n`:
there exists `Cstar > 0` depending only on `n` such that every `w ∈ W^{2,2}(ℝⁿ)` lies in
`L^{2n/(n-4)}(ℝⁿ)` with `‖w‖_{L^{2n/(n-4)}} ≤ Cstar * ‖Δ_w w‖_{L²}`. -/
theorem lemma_two_two {n : ℕ} (hn : 5 ≤ n) :
    ∃ Cstar > 0,
      ∀ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2,
        MemLp (Wkp.value 2 w) (ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) - 4)))
            ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
              ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) :
                Set (EuclideanSpace ℝ (Fin n)))) ∧
          (eLpNorm (Wkp.value 2 w) (ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) - 4)))
            ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
              ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) :
                Set (EuclideanSpace ℝ (Fin n))))).toReal ≤
            Cstar * ‖Wkp.weakLaplacianCLM w‖ := by
  have hn' : 5 ≤ finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace_fin] using hn
  obtain ⟨Cstar, hCpos, hbound⟩ :=
    Wkp.exists_const_eLpNorm_le_enorm_weakLaplacianCLM (E := EuclideanSpace ℝ (Fin n)) hn'
  have hmem := fun w ↦ Wkp.memLp_sobolevTwo_of_five_le (E := EuclideanSpace ℝ (Fin n)) hn' w
  simp only [finrank_euclideanSpace_fin] at hbound hmem
  refine ⟨Cstar, hCpos, fun w ↦ ⟨hmem w, ?_⟩⟩
  have hne : ENNReal.ofReal Cstar * ‖Wkp.weakLaplacianCLM w‖ₑ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_lt_top.ne
  have htr := ENNReal.toReal_mono hne (hbound w)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCpos.le, toReal_eNorm] at htr

end SectionTwo

/-! ### Section 4: Fourier-Analytic $L^{2}$-Upper Bound (`5 ≤ n`) -/

section SectionFour

private lemma integral_norm_sq_angFourierL2_real {n : ℕ}
    (f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))) :
    ∫ ξ : EuclideanSpace ℝ (Fin n),
        ‖(angFourierL2 (toComplexLp f) : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 =
      (2 * π) ^ n * ‖f‖ ^ 2 := by
  rw [Lp.integral_norm_sq_eq_norm_sq (angFourierL2 (toComplexLp f))]
  exact (norm_sq_angFourierL2 (toComplexLp f)).trans (by
    rw [finrank_euclideanSpace_fin, norm_toComplexLp])

private lemma norm_angFourierL2_toComplexLp_ae_le {n : ℕ}
    {f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))}
    (hf : Integrable (f : EuclideanSpace ℝ (Fin n) → ℝ) volume) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ‖(angFourierL2 (toComplexLp f) : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ≤
        ∫ x, |(f : EuclideanSpace ℝ (Fin n) → ℝ) x| := by
  let E := EuclideanSpace ℝ (Fin n)
  have hf_c : Integrable (fun x : E ↦ ((f : E → ℝ) x : ℂ)) volume := hf.ofReal
  have hf_mem2 : MemLp (fun x : E ↦ ((f : E → ℝ) x : ℂ)) 2 volume :=
    (Lp.memLp (toComplexLp f)).ae_eq (coeFn_toComplexLp f)
  have hf_toLp : hf_mem2.toLp _ = toComplexLp f := Lp.ext (by
    filter_upwards [hf_mem2.coeFn_toLp, coeFn_toComplexLp f] with x h1 h2
    rw [h1, h2])
  have hae : (angFourierL2 (toComplexLp f) : E → ℂ) =ᵐ[volume]
      angFourier (fun x : E ↦ ((f : E → ℝ) x : ℂ)) := by
    simpa [hf_toLp] using angFourierL2_toLp_ae_eq hf_c hf_mem2
  refine hae.mono fun ξ hξ ↦ ?_
  rw [hξ]
  refine (norm_angFourier_le _ ξ).trans_eq (integral_congr_ae (.of_forall fun x ↦ ?_))
  dsimp only
  rw [Complex.norm_real, Real.norm_eq_abs]

private lemma fourier_plate_pointwise_sq_le {n : ℕ} (hn : 1 ≤ n)
    {u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2}
    {u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))}
    {u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2}
    (hu : TauCeti.PDE.IsPlateEnergySolution u u₀ u₁)
    (hu₁_int : Integrable (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) volume) (t : ℝ) :
    (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ‖(angFourierL2 (toComplexLp (Wkp.value 2 (u t))) :
          EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2) ≤ᵐ[volume]
      fun ξ : EuclideanSpace ℝ (Fin n) ↦
        2 * ‖(angFourierL2 (toComplexLp (Wkp.value 2 u₀)) :
          EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 +
          2 * ((closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).indicator
            (fun ξ ↦ (∫ x, |(u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x|) ^ 2 * ‖ξ‖ ^ (-4 : ℝ)) ξ +
            ‖(angFourierL2 (toComplexLp u₁) : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let U₀ := angFourierL2 (toComplexLp (Wkp.value 2 u₀))
  let U₁ := angFourierL2 (toComplexLp u₁)
  let Ut := angFourierL2 (toComplexLp (Wkp.value 2 (u t)))
  let M₁ : ℝ := ∫ x : E, |(u₁ : E → ℝ) x|
  let B : Set E := closedBall 0 1
  have hnt := nontrivial_euclideanSpace_of_one_le hn
  have hnull : ∀ᵐ ξ ∂(volume : Measure E), ξ ≠ 0 := by rw [ae_iff]; simp [measure_singleton]
  filter_upwards [TauCeti.PDE.angFourierL2_plateSolution_ae_eq hu t,
    norm_angFourierL2_toComplexLp_ae_le hu₁_int, hnull] with ξ hUt hU₁_le hξ0
  have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
  have hUt_le : ‖(Ut : E → ℂ) ξ‖ ^ 2 ≤
      2 * ‖((Real.cos (t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * (U₀ : E → ℂ) ξ‖ ^ 2 +
        2 * ‖((t * Real.sinc (t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * (U₁ : E → ℂ) ξ‖ ^ 2 := by
    rw [show (Ut : E → ℂ) ξ = _ from hUt]
    have htri : ‖((Real.cos (t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * (U₀ : E → ℂ) ξ +
          ((t * Real.sinc (t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * (U₁ : E → ℂ) ξ‖ ≤
        ‖((Real.cos (t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * (U₀ : E → ℂ) ξ‖ +
          ‖((t * Real.sinc (t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * (U₁ : E → ℂ) ξ‖ := norm_add_le _ _
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖((Real.cos (t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * (U₀ : E → ℂ) ξ‖ -
      ‖((t * Real.sinc (t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * (U₁ : E → ℂ) ξ‖)]
  have hcos_le : ‖((Real.cos (t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * (U₀ : E → ℂ) ξ‖ ^ 2 ≤
      ‖(U₀ : E → ℂ) ξ‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hsq : |Real.cos (t * ‖ξ‖ ^ 2)| ^ 2 ≤ 1 := by rw [sq_abs]; exact Real.cos_sq_le_one _
    exact mul_le_of_le_one_left (sq_nonneg _) hsq
  have hsinc_eq : t * Real.sinc (t * ‖ξ‖ ^ 2) = Real.sin (t * ‖ξ‖ ^ 2) / ‖ξ‖ ^ 2 :=
    TauCeti.PDE.mul_sinc_mul_norm_sq_eq_sin_div_norm_sq hξ0
  have hsinc_le : ‖((t * Real.sinc (t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * (U₁ : E → ℂ) ξ‖ ^ 2 ≤
      ‖ξ‖ ^ (-4 : ℝ) * ‖(U₁ : E → ℂ) ξ‖ ^ 2 := by
    rw [hsinc_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, abs_div, div_pow,
      sq_abs, sq_abs, show (‖ξ‖ ^ 2) ^ 2 = ‖ξ‖ ^ (4 : ℕ) by ring,
      ← Real.rpow_natCast ‖ξ‖ 4, div_eq_mul_inv, ← Real.rpow_neg hnorm_pos.le,
      show (-(4 : ℕ) : ℝ) = (-4 : ℝ) by norm_num]
    have hsin1 : Real.sin (t * ‖ξ‖ ^ 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    calc Real.sin (t * ‖ξ‖ ^ 2) ^ 2 * ‖ξ‖ ^ (-4 : ℝ) * ‖(U₁ : E → ℂ) ξ‖ ^ 2
        ≤ 1 * ‖ξ‖ ^ (-4 : ℝ) * ‖(U₁ : E → ℂ) ξ‖ ^ 2 := by gcongr
      _ = ‖ξ‖ ^ (-4 : ℝ) * ‖(U₁ : E → ℂ) ξ‖ ^ 2 := by rw [one_mul]
  have hsplit : ‖ξ‖ ^ (-4 : ℝ) * ‖(U₁ : E → ℂ) ξ‖ ^ 2 ≤
      B.indicator (fun ξ ↦ M₁ ^ 2 * ‖ξ‖ ^ (-4 : ℝ)) ξ + ‖(U₁ : E → ℂ) ξ‖ ^ 2 := by
    by_cases hxB : ξ ∈ B
    · rw [indicator_of_mem hxB]
      have hsq : ‖(U₁ : E → ℂ) ξ‖ ^ 2 ≤ M₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hU₁_le 2
      have h1 : ‖ξ‖ ^ (-4 : ℝ) * ‖(U₁ : E → ℂ) ξ‖ ^ 2 ≤ M₁ ^ 2 * ‖ξ‖ ^ (-4 : ℝ) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hnorm_pos.le _)
      linarith [sq_nonneg ‖(U₁ : E → ℂ) ξ‖]
    · rw [indicator_of_notMem hxB, zero_add]
      have hgt : 1 < ‖ξ‖ := by simpa [B, mem_closedBall_zero_iff] using hxB
      have hle1 : ‖ξ‖ ^ (-4 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hgt.le (by norm_num)
      exact mul_le_of_le_one_left (sq_nonneg _) hle1
  linarith [hUt_le, hcos_le, hsinc_le, hsplit]

/-- **Fourier-analytic $L^{2}$-upper bound without Hardy inequality** (`5 ≤ n`):
there exists `C > 0` depending only on `n` such that every biharmonic plate energy solution `u`
with Cauchy data `(u₀, u₁)` satisfying `Integrable (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) volume`
obeys `‖Wkp.value 2 (u t)‖ ≤ C * (‖Wkp.value 2 u₀‖ + ‖u₁‖ + ∫ x, |u₁ x|)` for all `t ≥ 0`. -/
theorem proposition_two_two {n : ℕ} (hn : 5 ≤ n) :
    ∃ C > 0,
      ∀ (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2)
        (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))))
        {u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2},
        TauCeti.PDE.IsPlateEnergySolution u u₀ u₁ →
          Integrable (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) volume →
          ∀ t : ℝ, 0 ≤ t →
            ‖Wkp.value 2 (u t)‖ ≤
              C * (‖Wkp.value 2 u₀‖ + ‖u₁‖ +
                ∫ x, |(u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x|) := by
  let E := EuclideanSpace ℝ (Fin n)
  let ω : ℝ := (volume : Measure E).toSphere.real Set.univ
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn4 : (0 : ℝ) < (n : ℝ) - 4 := by linarith
  have hpi_pow : 0 < (2 * π) ^ n := pow_pos Real.two_pi_pos n
  let K : ℝ := max 2 (2 * ω / (((n : ℝ) - 4) * (2 * π) ^ n))
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  refine ⟨√K, Real.sqrt_pos.mpr hK_pos, ?_⟩
  intro u₀ u₁ u hu hu₁_int t _
  let U₀ : Lp ℂ 2 (volume : Measure E) := angFourierL2 (toComplexLp (Wkp.value 2 u₀))
  let U₁ : Lp ℂ 2 (volume : Measure E) := angFourierL2 (toComplexLp u₁)
  let Ut : Lp ℂ 2 (volume : Measure E) := angFourierL2 (toComplexLp (Wkp.value 2 (u t)))
  let M₁ : ℝ := ∫ x : E, |(u₁ : E → ℝ) x|
  have hM₁_nn : 0 ≤ M₁ := integral_nonneg fun _ ↦ abs_nonneg _
  let B : Set E := closedBall 0 1
  have hB_int : IntegrableOn (fun ξ : E ↦ ‖ξ‖ ^ (-4 : ℝ)) B volume :=
    integrableOn_closedBall_norm_rpow (n := n) (by omega : 1 ≤ n) (α := -4)
      (by linarith : -(n : ℝ) < -4) 1
  have hB_eval : ∫ ξ in B, ‖ξ‖ ^ (-4 : ℝ) = ω / ((n : ℝ) - 4) := by
    have h := integral_closedBall_norm_rpow (n := n) (by omega : 1 ≤ n) (R := 1) (α := -4)
      one_pos (by linarith : -(n : ℝ) < -4)
    rw [Real.one_rpow, mul_one, ← sub_eq_add_neg] at h
    exact h
  let dom : E → ℝ := fun ξ ↦
    2 * ‖(U₀ : E → ℂ) ξ‖ ^ 2 +
      2 * (B.indicator (fun ξ ↦ M₁ ^ 2 * ‖ξ‖ ^ (-4 : ℝ)) ξ + ‖(U₁ : E → ℂ) ξ‖ ^ 2)
  have hU0_int : Integrable (fun ξ : E ↦ ‖(U₀ : E → ℂ) ξ‖ ^ 2) volume :=
    (Lp.memLp U₀).integrable_norm_pow two_ne_zero
  have hU1_int : Integrable (fun ξ : E ↦ ‖(U₁ : E → ℂ) ξ‖ ^ 2) volume :=
    (Lp.memLp U₁).integrable_norm_pow two_ne_zero
  have hB_ind : Integrable (B.indicator fun ξ : E ↦ M₁ ^ 2 * ‖ξ‖ ^ (-4 : ℝ)) volume :=
    IntegrableOn.integrable_indicator (hB_int.const_mul (M₁ ^ 2)) measurableSet_closedBall
  have hB_add : Integrable
      (fun ξ : E ↦ B.indicator (fun ξ ↦ M₁ ^ 2 * ‖ξ‖ ^ (-4 : ℝ)) ξ + ‖(U₁ : E → ℂ) ξ‖ ^ 2)
      volume :=
    hB_ind.add hU1_int
  have hdom_int : Integrable dom volume := (hU0_int.const_mul 2).add (hB_add.const_mul 2)
  have hUt_int : Integrable (fun ξ : E ↦ ‖(Ut : E → ℂ) ξ‖ ^ 2) volume :=
    (Lp.memLp Ut).integrable_norm_pow two_ne_zero
  have hint_mono := integral_mono_ae hUt_int hdom_int
    (fourier_plate_pointwise_sq_le (by omega : 1 ≤ n) hu hu₁_int t)
  have hint_dom_eval : ∫ ξ : E, dom ξ =
      2 * (∫ ξ : E, ‖(U₀ : E → ℂ) ξ‖ ^ 2) +
        2 * (M₁ ^ 2 * (ω / ((n : ℝ) - 4)) + ∫ ξ : E, ‖(U₁ : E → ℂ) ξ‖ ^ 2) := by
    have hB_ind_eval : ∫ ξ : E, B.indicator (fun ξ ↦ M₁ ^ 2 * ‖ξ‖ ^ (-4 : ℝ)) ξ =
        M₁ ^ 2 * (ω / ((n : ℝ) - 4)) := by
      rw [integral_indicator measurableSet_closedBall, integral_const_mul, hB_eval]
    have hadd_eval : ∫ ξ : E,
        (B.indicator (fun ξ ↦ M₁ ^ 2 * ‖ξ‖ ^ (-4 : ℝ)) ξ + ‖(U₁ : E → ℂ) ξ‖ ^ 2) =
        M₁ ^ 2 * (ω / ((n : ℝ) - 4)) + ∫ ξ : E, ‖(U₁ : E → ℂ) ξ‖ ^ 2 := by
      rw [integral_add hB_ind hU1_int, hB_ind_eval]
    dsimp only [dom]
    rw [integral_add (hU0_int.const_mul 2) (hB_add.const_mul 2),
      integral_const_mul, integral_const_mul, hadd_eval]
  have hbound_pow : (2 * π) ^ n * ‖Wkp.value 2 (u t)‖ ^ 2 ≤
      2 * ((2 * π) ^ n * ‖Wkp.value 2 u₀‖ ^ 2) +
        2 * (M₁ ^ 2 * (ω / ((n : ℝ) - 4)) + (2 * π) ^ n * ‖u₁‖ ^ 2) := by
    calc (2 * π) ^ n * ‖Wkp.value 2 (u t)‖ ^ 2
        = ∫ ξ : E, ‖(Ut : E → ℂ) ξ‖ ^ 2 :=
          (integral_norm_sq_angFourierL2_real (Wkp.value 2 (u t))).symm
      _ ≤ ∫ ξ : E, dom ξ := hint_mono
      _ = 2 * (∫ ξ : E, ‖(U₀ : E → ℂ) ξ‖ ^ 2) +
            2 * (M₁ ^ 2 * (ω / ((n : ℝ) - 4)) + ∫ ξ : E, ‖(U₁ : E → ℂ) ξ‖ ^ 2) := hint_dom_eval
      _ = 2 * ((2 * π) ^ n * ‖Wkp.value 2 u₀‖ ^ 2) +
            2 * (M₁ ^ 2 * (ω / ((n : ℝ) - 4)) + (2 * π) ^ n * ‖u₁‖ ^ 2) := by
          rw [integral_norm_sq_angFourierL2_real (Wkp.value 2 u₀),
            integral_norm_sq_angFourierL2_real u₁]
  have hdiv : ‖Wkp.value 2 (u t)‖ ^ 2 ≤
      2 * ‖Wkp.value 2 u₀‖ ^ 2 + 2 * ‖u₁‖ ^ 2 +
        (2 * ω / (((n : ℝ) - 4) * (2 * π) ^ n)) * M₁ ^ 2 := by
    have hmul : (2 * π) ^ n * ‖Wkp.value 2 (u t)‖ ^ 2 ≤
        (2 * π) ^ n * (2 * ‖Wkp.value 2 u₀‖ ^ 2 + 2 * ‖u₁‖ ^ 2 +
          (2 * ω / (((n : ℝ) - 4) * (2 * π) ^ n)) * M₁ ^ 2) := by
      have hid : (2 * π) ^ n * (2 * ‖Wkp.value 2 u₀‖ ^ 2 + 2 * ‖u₁‖ ^ 2 +
            (2 * ω / (((n : ℝ) - 4) * (2 * π) ^ n)) * M₁ ^ 2) =
          2 * ((2 * π) ^ n * ‖Wkp.value 2 u₀‖ ^ 2) +
            2 * (M₁ ^ 2 * (ω / ((n : ℝ) - 4)) + (2 * π) ^ n * ‖u₁‖ ^ 2) := by
        field_simp [hpi_pow.ne', hn4.ne']
        ring
      exact hbound_pow.trans_eq hid.symm
    exact le_of_mul_le_mul_left hmul hpi_pow
  have hK_bound : ‖Wkp.value 2 (u t)‖ ^ 2 ≤
      K * (‖Wkp.value 2 u₀‖ + ‖u₁‖ + M₁) ^ 2 := by
    have hsq_sum : ‖Wkp.value 2 u₀‖ ^ 2 + ‖u₁‖ ^ 2 + M₁ ^ 2 ≤
        (‖Wkp.value 2 u₀‖ + ‖u₁‖ + M₁) ^ 2 := by
      nlinarith [norm_nonneg (Wkp.value 2 u₀), norm_nonneg u₁, hM₁_nn]
    calc ‖Wkp.value 2 (u t)‖ ^ 2
        ≤ 2 * ‖Wkp.value 2 u₀‖ ^ 2 + 2 * ‖u₁‖ ^ 2 +
            (2 * ω / (((n : ℝ) - 4) * (2 * π) ^ n)) * M₁ ^ 2 := hdiv
      _ ≤ K * ‖Wkp.value 2 u₀‖ ^ 2 + K * ‖u₁‖ ^ 2 + K * M₁ ^ 2 := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = K * (‖Wkp.value 2 u₀‖ ^ 2 + ‖u₁‖ ^ 2 + M₁ ^ 2) := by ring
      _ ≤ K * (‖Wkp.value 2 u₀‖ + ‖u₁‖ + M₁) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_sum hK_pos.le
  rw [← Real.sq_sqrt hK_pos.le, ← mul_pow] at hK_bound
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg K)
    (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hM₁_nn))).1 hK_bound

end SectionFour

/-! ### Active Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 5)` -/

section Witness

/-- **Active non-vacuity witness** on `EuclideanSpace ℝ (Fin 5)`:
the 5D Gaussian pair `(u₀, u₁)` with `u₀ =ᵐ u₁ =ᵐ x ↦ exp (-‖x‖²)` generates a global plate
energy solution satisfying all hypotheses of both higher-dimensional upper-bound estimates with
strictly positive plate energy `plateEnergy u 0`, positive weighted moment
`∫ x, ‖x‖ ^ 4 * (u₁ x) ^ 2`, and positive $L^{1}$ norm `∫ x, |u₁ x|`. -/
theorem exists_fin_five_gaussian_higherDim_witness :
    ∃ (u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin 5))) ⊤ 2 2)
      (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 5))) ⊤ 2 2)
      (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 5))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 5))) : Set (EuclideanSpace ℝ (Fin 5))))),
      ((Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin 5) → ℝ) =ᵐ[volume]
        fun x ↦ Real.exp (-‖x‖ ^ 2)) ∧
      ((u₁ : EuclideanSpace ℝ (Fin 5) → ℝ) =ᵐ[volume]
        fun x ↦ Real.exp (-‖x‖ ^ 2)) ∧
      TauCeti.PDE.IsPlateEnergySolution u u₀ u₁ ∧
      Integrable (fun x ↦ ‖x‖ ^ 4 * (u₁ x) ^ 2) volume ∧
      Integrable (u₁ : EuclideanSpace ℝ (Fin 5) → ℝ) volume ∧
      0 < TauCeti.PDE.plateEnergy u 0 ∧
      0 < (∫ x, ‖x‖ ^ 4 * (u₁ x) ^ 2) ∧
      0 < ∫ x, |(u₁ : EuclideanSpace ℝ (Fin 5) → ℝ) x| := by
  obtain ⟨u₀, hu₀_ae, _, hpos_lap, _, _⟩ := exists_wkp_fin_five_gaussian_witness
  let E := EuclideanSpace ℝ (Fin 5)
  let u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) := Wkp.value 2 u₀
  let u := TauCeti.PDE.plateSolution u₀ u₁
  let g : E → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2)
  have hu_sol : TauCeti.PDE.IsPlateEnergySolution u u₀ u₁ :=
    TauCeti.PDE.plateSolution_isPlateEnergySolution u₀ u₁
  have hg_w4 : MemWeightedL1 4 g volume :=
    memWeightedL1_gaussian_euclideanSpace 5 (by norm_num)
  have hg_int4_abs : Integrable (fun x : E ↦ ‖x‖ ^ (4 : ℝ) * ‖g x‖) volume :=
    hg_w4.integrable_norm_rpow_mul
  have hg_cont : Continuous g := Real.continuous_exp.comp (continuous_norm.pow 2).neg
  have hg_int4_sq : Integrable (fun x : E ↦ ‖x‖ ^ 4 * (g x) ^ 2) volume := by
    refine hg_int4_abs.mono'
      (((continuous_norm.pow 4).mul (hg_cont.pow 2)).aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    have hnn : 0 ≤ ‖x‖ ^ 4 * (g x) ^ 2 := by positivity
    have hge1 : g x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.rpow_natCast ‖x‖ 4, Nat.cast_ofNat]
    calc ‖x‖ ^ (4 : ℝ) * (g x) ^ 2 = ‖x‖ ^ (4 : ℝ) * (g x * g x) := by ring
      _ ≤ ‖x‖ ^ (4 : ℝ) * (1 * g x) := by gcongr
      _ = ‖x‖ ^ (4 : ℝ) * g x := by ring
  have hu₁_int4 : Integrable (fun x : E ↦ ‖x‖ ^ 4 * (u₁ x) ^ 2) volume := by
    refine hg_int4_sq.congr ?_
    filter_upwards [hu₀_ae] with x hx
    dsimp only [u₁, g] at hx ⊢
    rw [hx]
  have hu₁_int1 : Integrable (u₁ : E → ℝ) volume :=
    hg_w4.integrable.congr (hu₀_ae.mono fun x hx ↦ hx.symm)
  have hpos_energy : 0 < TauCeti.PDE.plateEnergy u 0 := by
    rw [TauCeti.PDE.plateEnergy_zero_of_isPlateEnergySolution hu_sol]
    have hlap_norm : ‖Wkp.weakLaplacianCLM u₀‖ ^ 2 =
        ∫ x : E, (Wkp.weakLaplacianCLM u₀ x) ^ 2 :=
      (integral_sq_lp_eq_norm_sq (Wkp.weakLaplacianCLM u₀)).symm
    have hlap_pos : 0 < ‖Wkp.weakLaplacianCLM u₀‖ ^ 2 := hlap_norm ▸ hpos_lap
    have hu₁_nn : 0 ≤ ‖u₁‖ ^ 2 := sq_nonneg _
    linarith
  have hpos_m4 : 0 < ∫ x : E, ‖x‖ ^ 4 * (u₁ x) ^ 2 := by
    have heq : ∫ x : E, ‖x‖ ^ 4 * (u₁ x) ^ 2 = ∫ x : E, ‖x‖ ^ 4 * (g x) ^ 2 :=
      integral_congr_ae (hu₀_ae.mono fun x hx ↦ by dsimp only [u₁, g]; rw [hx])
    rw [heq, integral_pos_iff_support_of_nonneg (fun _ ↦ by positivity) hg_int4_sq]
    have hsub : ball (EuclideanSpace.single (0 : Fin 5) 1) (1 / 2) ⊆
        Function.support (fun x : E ↦ ‖x‖ ^ 4 * (g x) ^ 2) := fun x hx ↦ by
      have hx1 : ‖EuclideanSpace.single (0 : Fin 5) (1 : ℝ)‖ = 1 := by simp
      have hx_pos : 0 < ‖x‖ := by
        have hsub := norm_le_norm_sub_add (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) x
        rw [norm_sub_rev] at hsub
        linarith [mem_ball_iff_norm.1 hx, hx1]
      exact (mul_pos (pow_pos hx_pos 4) (pow_pos (Real.exp_pos _) 2)).ne'
    have hmeas_ball :
        0 < (volume : Measure E) (ball (EuclideanSpace.single (0 : Fin 5) 1) (1 / 2)) :=
      isOpen_ball.measure_pos volume ⟨_, mem_ball_self (by norm_num)⟩
    exact hmeas_ball.trans_le (measure_mono hsub)
  have hpos_m1 : 0 < ∫ x : E, |(u₁ : E → ℝ) x| := by
    have heq : ∫ x : E, |(u₁ : E → ℝ) x| = ∫ x : E, g x :=
      integral_congr_ae (hu₀_ae.mono fun x hx ↦ by
        dsimp only [u₁, g]
        rw [hx, abs_of_pos (Real.exp_pos _)])
    rw [heq, integral_pos_iff_support_of_nonneg (fun x ↦ (Real.exp_pos _).le) hg_w4.integrable]
    have hsupp : Function.support g = Set.univ := by
      ext x
      simp [g, (Real.exp_pos _).ne']
    rw [hsupp]
    exact (isOpen_univ.measure_ne_zero (volume : Measure E) Set.univ_nonempty).bot_lt
  exact ⟨u, u₀, u₁, hu₀_ae, hu₀_ae, hu_sol, hu₁_int4, hu₁_int1, hpos_energy, hpos_m4, hpos_m1⟩

end Witness

end Papers.arxiv_2112_07142
