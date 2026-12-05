module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Kohl, Eduardo Corona, Vani Cheruvu,
   Shravan Veerapaneni, "Fast and accurate solvers for simulating Janus particle suspensions in
   Stokes flow", arXiv:2104.14068 (v1), https://arxiv.org/abs/2104.14068. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14068.StokesEvaluations
public import Papers.arxiv_2104_14068.SurfaceJumps

import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Stokes Double-Layer Off-Surface Smoothness and Continuous-Density Jump Relations

Proves `C^∞` off-surface smoothness and continuity for `sphereStokesDL`, `shellStokesDL`, and
`stokesDL`, together with continuous-density radial jump relations across the unit sphere,
arbitrary spheres `S(c₀, r₀)`, the confining shell `Γ_∞` (`𝓝[<] 1` limit `+ (1/2) μ_∞ + D_∞`),
and particle surfaces `Γ_k` (`𝓝[>] 1` limit `- (1/2) μ_RB + D`), matching the fluid-side limits
in `phoreticStokesBIEOp` (`arXiv:2104.14068v1`, Section 6.2).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14068

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti TauCeti.PDE
open scoped ContDiff Real RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private lemma integrable_toSphere_of_continuous {F : Type*} [NormedAddCommGroup F]
    {f : S² → F} (hf : Continuous f) : Integrable f (volume : Measure ℝ³).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma continuous_particleNormal_unit :
    Continuous fun y : S² ↦ particleNormal 0 1 (y : ℝ³) := by
  have heq : (fun y : S² ↦ particleNormal 0 1 (y : ℝ³)) = fun y : S² ↦ (y : ℝ³) :=
    funext fun y ↦ by rw [particleNormal_def, sub_zero, inv_one, one_smul]
  rw [heq]; exact continuous_subtype_val

private lemma vec3_eq_sum_single (v : ℝ³) :
    v = ∑ j : Fin 3, (v j) • EuclideanSpace.single j (1 : ℝ) := by
  ext k; fin_cases k <;> simp [Fin.sum_univ_three]

private lemma stressletKernel_sum_single (x y a b : ℝ³) :
    stressletKernel x y a b =
      ∑ j : Fin 3, (b j) • stressletKernel x y a (EuclideanSpace.single j (1 : ℝ)) := by
  conv_lhs => rw [vec3_eq_sum_single b]
  simp_rw [stressletKernel_def, inner_sum, real_inner_smul_right, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul]; congr 1; ring

private lemma integrable_and_integral_finset_sum_vec {α ι F : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) {f : ι → α → F}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨ih_int, ih_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    exact ⟨ha_int.add ih_int, by rw [integral_add ha_int ih_int, ih_eq]⟩

private lemma integral_finset_sum_vec {α ι F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) {f : ι → α → F}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ :=
  (integrable_and_integral_finset_sum_vec s hf).2

private lemma tendsto_finset_sum_vec {ι α F : Type*} [AddCommMonoid F] [TopologicalSpace F]
    [ContinuousAdd F] (s : Finset ι) {f : ι → α → F} {l : Filter α} {b : ι → F}
    (hf : ∀ i ∈ s, Tendsto (fun x ↦ f i x) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Off-Surface Smoothness and Continuity of Stokes Double-Layer Potentials -/

section StokesDLSmoothness

private def stokesOffDiagPairs : Set (ℝ³ × ℝ³) := {p : ℝ³ × ℝ³ | p.1 ≠ p.2}

private lemma isOpen_stokesOffDiagPairs : IsOpen stokesOffDiagPairs := by
  rw [show stokesOffDiagPairs = (fun p : ℝ³ × ℝ³ ↦ p.1 - p.2) ⁻¹' ({0}ᶜ : Set ℝ³) from by
    ext p; simp [stokesOffDiagPairs, sub_ne_zero]]
  exact isOpen_ne.preimage (continuous_fst.sub continuous_snd)

private def stokesSphereMap (c : ℝ³) (r : ℝ) (z : S²) : ℝ³ := c + r • (z : ℝ³)

private lemma continuous_stokesSphereMap (c : ℝ³) (r : ℝ) :
    Continuous (stokesSphereMap c r) :=
  continuous_const.add (continuous_subtype_val.const_smul r)

private lemma stokesSphereMap_mem_sphere (c : ℝ³) {r : ℝ} (hr : 0 ≤ r) (z : S²) :
    stokesSphereMap c r z ∈ Metric.sphere c r := by
  rw [Metric.mem_sphere, dist_eq_norm, stokesSphereMap, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hr, norm_eq_of_mem_sphere z, mul_one]

private lemma contDiffOn_stressletKernel_prod (c : ℝ³) (r : ℝ) (b : ℝ³) :
    ContDiffOn ℝ ∞
      (fun p : ℝ³ × ℝ³ ↦ stressletKernel p.1 p.2 (particleNormal c r p.2) b)
      stokesOffDiagPairs := by
  refine isOpen_stokesOffDiagPairs.contDiffOn_iff.mpr fun p (hp : p.1 ≠ p.2) ↦ ?_
  have hsub : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hp
  have hn : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ ‖q.1 - q.2‖) p :=
    (contDiffAt_norm ℝ hsub).comp p (contDiff_fst.sub contDiff_snd).contDiffAt
  have hrp : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ ‖q.1 - q.2‖ ^ (-5 : ℝ)) p :=
    hn.rpow_const_of_ne (norm_ne_zero_iff.mpr hsub)
  have hnormVec : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ r⁻¹ • (q.2 - c)) p :=
    ((contDiff_snd.sub contDiff_const).const_smul r⁻¹).contDiffAt
  have ha : ContDiffAt ℝ ∞
      (fun q : ℝ³ × ℝ³ ↦ ⟪q.1 - q.2, particleNormal c r q.2⟫_ℝ) p := by
    simpa [particleNormal_def] using (contDiff_fst.sub contDiff_snd).contDiffAt.inner ℝ hnormVec
  have hb : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ ⟪q.1 - q.2, b⟫_ℝ) p :=
    (contDiff_fst.sub contDiff_snd).contDiffAt.inner ℝ contDiffAt_const
  have hsc : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ -(3 / (4 * Real.pi)) *
      ‖q.1 - q.2‖ ^ (-5 : ℝ) * ⟪q.1 - q.2, particleNormal c r q.2⟫_ℝ * ⟪q.1 - q.2, b⟫_ℝ) p :=
    (((contDiffAt_const.mul hrp).mul ha).mul hb)
  have heq : (fun q : ℝ³ × ℝ³ ↦ stressletKernel q.1 q.2 (particleNormal c r q.2) b) =
      fun q ↦ (-(3 / (4 * Real.pi)) * ‖q.1 - q.2‖ ^ (-5 : ℝ) *
        ⟪q.1 - q.2, particleNormal c r q.2⟫_ℝ * ⟪q.1 - q.2, b⟫_ℝ) • (q.1 - q.2) :=
    funext fun q ↦ stressletKernel_def _ _ _ _
  rw [heq]
  exact hsc.smul (contDiff_fst.sub contDiff_snd).contDiffAt

/-- Off-surface `C^∞` smoothness of `sphereStokesDL c r μ` on `(Metric.sphere c r)ᶜ`. -/
theorem contDiffOn_sphereStokesDL (c : ℝ³) {r : ℝ} (hr : 0 ≤ r) {μ : ℝ³ → ℝ³}
    (hμ : ContinuousOn μ (Metric.sphere c r)) :
    ContDiffOn ℝ ∞ (sphereStokesDL c r μ) (Metric.sphere c r)ᶜ := by
  have hm : Continuous (stokesSphereMap c r) := continuous_stokesSphereMap c r
  have hmem : ∀ z : S², stokesSphereMap c r z ∈ Metric.sphere c r :=
    stokesSphereMap_mem_sphere c hr
  let term : Fin 3 → ℝ³ → ℝ³ := fun j x ↦
    r ^ 2 • ∫ z : S², μ (stokesSphereMap c r z) j •
      stressletKernel x (stokesSphereMap c r z)
        (particleNormal c r (stokesSphereMap c r z)) (EuclideanSpace.single j 1)
      ∂(volume : Measure ℝ³).toSphere
  have hcd : ContDiffOn ℝ ∞ (fun x ↦ ∑ j : Fin 3, term j x) (Metric.sphere c r)ᶜ := by
    refine ContDiffOn.sum fun j _ ↦ ?_
    have hg : Integrable (fun z : S² ↦ μ (stokesSphereMap c r z) j)
        (volume : Measure ℝ³).toSphere :=
      integrable_toSphere_of_continuous
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hμ.comp_continuous hm hmem))
    exact (TauCeti.contDiffOn_integral_smul_of_contDiffOn (U := (Metric.sphere c r)ᶜ)
      hg hm isOpen_stokesOffDiagPairs
      (contDiffOn_stressletKernel_prod c r (EuclideanSpace.single j 1))
      fun x hx z (hEq : x = stokesSphereMap c r z) ↦ hx (hEq ▸ hmem z)).const_smul (r ^ 2)
  refine hcd.congr fun x hx ↦ ?_
  have hK_int (j : Fin 3) : Integrable (fun z : S² ↦ μ (stokesSphereMap c r z) j •
      stressletKernel x (stokesSphereMap c r z)
        (particleNormal c r (stokesSphereMap c r z)) (EuclideanSpace.single j 1))
      (volume : Measure ℝ³).toSphere := by
    have hμc : Continuous fun z : S² ↦ μ (stokesSphereMap c r z) j :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hμ.comp_continuous hm hmem)
    have hK_off : Continuous fun z : S² ↦ stressletKernel x (stokesSphereMap c r z)
        (particleNormal c r (stokesSphereMap c r z)) (EuclideanSpace.single j 1) :=
      (contDiffOn_stressletKernel_prod c r (EuclideanSpace.single j 1)).continuousOn.comp_continuous
        (continuous_const.prodMk hm) fun z (hEq : x = stokesSphereMap c r z) ↦ hx (hEq ▸ hmem z)
    exact integrable_toSphere_of_continuous (hμc.smul hK_off)
  rw [sphereStokesDL_def, sphereIntegral_def]
  have hid : (∑ j : Fin 3, term j x) = r ^ 2 • ∑ j : Fin 3, ∫ z : S²,
      μ (stokesSphereMap c r z) j • stressletKernel x (stokesSphereMap c r z)
        (particleNormal c r (stokesSphereMap c r z)) (EuclideanSpace.single j 1)
      ∂(volume : Measure ℝ³).toSphere := by
    dsimp [term]; rw [← Finset.smul_sum]
  rw [hid, ← integral_finset_sum_vec Finset.univ fun j _ ↦ hK_int j]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only [stokesSphereMap]
  exact stressletKernel_sum_single x (c + r • (z : ℝ³))
    (particleNormal c r (c + r • (z : ℝ³))) (μ (c + r • (z : ℝ³)))

/-- Off-surface continuity of `sphereStokesDL`. -/
theorem tendsto_sphereStokesDL_of_notMem (c₀ : ℝ³) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {μ : ℝ³ → ℝ³}
    (hμ : ContinuousOn μ (Metric.sphere c₀ r₀)) {x₀ : ℝ³} (hx₀ : x₀ ∉ Metric.sphere c₀ r₀) :
    Tendsto (sphereStokesDL c₀ r₀ μ) (𝓝 x₀) (𝓝 (sphereStokesDL c₀ r₀ μ x₀)) :=
  ((contDiffOn_sphereStokesDL c₀ hr₀ hμ).continuousOn.continuousAt
    (isClosed_sphere.isOpen_compl.mem_nhds hx₀)).tendsto

/-- Off-surface continuity of `shellStokesDL`. -/
theorem tendsto_shellStokesDL_of_notMem {RInf : ℝ} (hRInf : 0 ≤ RInf) {μInf : ℝ³ → ℝ³}
    (hμInf : ContinuousOn μInf (confiningShell (some RInf))) {x₀ : ℝ³}
    (hx₀ : x₀ ∉ confiningShell (some RInf)) :
    Tendsto (shellStokesDL RInf μInf) (𝓝 x₀) (𝓝 (shellStokesDL RInf μInf x₀)) := by
  have hμ' : ContinuousOn μInf (Metric.sphere 0 RInf) := by
    simpa [confiningShell_some] using hμInf
  have hx' : x₀ ∉ Metric.sphere (0 : ℝ³) RInf := by simpa [confiningShell_some] using hx₀
  have heq : shellStokesDL RInf μInf = sphereStokesDL 0 RInf μInf :=
    funext fun x ↦ shellStokesDL_eq_sphereStokesDL RInf μInf x
  rw [heq]
  exact tendsto_sphereStokesDL_of_notMem 0 hRInf hμ' hx'

end StokesDLSmoothness

/-! ### Continuous-Density Stokes Double-Layer Jump Relations -/

section StokesDLJumps

private lemma stresslet_kernel_coord_abs_le_of_ne {r : ℝ} (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2)
    {u y : S²} (hy : y ≠ u) (i j : Fin 3) :
    |stressletKernel (r • (u : ℝ³)) (y : ℝ³) (particleNormal 0 1 (y : ℝ³))
        (EuclideanSpace.single j 1) i| ≤
      (3 / (4 * Real.pi)) * (|r - 1| / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3) +
        (3 * Real.sqrt 2 / (8 * Real.pi)) * ‖(u : ℝ³) - (y : ℝ³)‖⁻¹ := by
  set d₁ : ℝ := ‖(u : ℝ³) - (y : ℝ³)‖
  set dᵣ : ℝ := ‖r • (u : ℝ³) - (y : ℝ³)‖
  have hdᵣ_pos : 0 < dᵣ := norm_smul_sub_pos_of_ne (by linarith [hr.1]) hy
  have hn : particleNormal 0 1 (y : ℝ³) = (y : ℝ³) := by
    rw [particleNormal_def, sub_zero, inv_one, one_smul]
  have hin : ⟪(y : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ = (r - 1) - (r / 2) * d₁ ^ 2 := by
    have hq := norm_sub_sq_real (u : ℝ³) (y : ℝ³)
    rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere y] at hq
    have hc : ⟪(y : ℝ³), (u : ℝ³)⟫_ℝ = ⟪(u : ℝ³), (y : ℝ³)⟫_ℝ := real_inner_comm _ _
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere y, hc]
    dsimp [d₁]; rw [hq]; ring
  have hle_in : |⟪r • (u : ℝ³) - (y : ℝ³), (y : ℝ³)⟫_ℝ| ≤ |r - 1| + (r / 2) * d₁ ^ 2 := by
    rw [real_inner_comm, hin]
    exact (abs_sub _ _).trans (add_le_add le_rfl (by
      rw [abs_mul, abs_pow, abs_of_nonneg (by linarith [hr.1] : 0 ≤ r / 2), abs_norm]))
  have hej_norm : ‖(EuclideanSpace.single j (1 : ℝ) : ℝ³)‖ = 1 := by simp
  have hinner_j : |⟪r • (u : ℝ³) - (y : ℝ³), EuclideanSpace.single j 1⟫_ℝ| ≤ dᵣ := by
    simpa [hej_norm] using abs_real_inner_le_norm (r • (u : ℝ³) - (y : ℝ³))
      (EuclideanSpace.single j 1)
  have hrp : dᵣ ^ (-5 : ℝ) * dᵣ * dᵣ = (dᵣ ^ 3)⁻¹ := by
    rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hdᵣ_pos.le, Real.rpow_natCast]
    field_simp [hdᵣ_pos.ne']
  have hcoord_le : |(r • (u : ℝ³) - (y : ℝ³)) i| ≤ dᵣ :=
    (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le _ i)
  have hmain : |stressletKernel (r • (u : ℝ³)) (y : ℝ³) (y : ℝ³) (EuclideanSpace.single j 1) i| ≤
      (3 / (4 * Real.pi)) * ((|r - 1| + (r / 2) * d₁ ^ 2) / dᵣ ^ 3) := by
    rw [stressletKernel_def, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 3 / (4 * Real.pi)),
      abs_of_pos (Real.rpow_pos_of_pos hdᵣ_pos (-5 : ℝ))]
    have hr2 : 0 ≤ r / 2 := by linarith [hr.1]
    calc (3 / (4 * Real.pi)) * dᵣ ^ (-5 : ℝ) * |⟪r • (u : ℝ³) - (y : ℝ³), (y : ℝ³)⟫_ℝ| *
          |⟪r • (u : ℝ³) - (y : ℝ³), EuclideanSpace.single j 1⟫_ℝ| *
          |(r • (u : ℝ³) - (y : ℝ³)) i|
        ≤ (3 / (4 * Real.pi)) * dᵣ ^ (-5 : ℝ) * (|r - 1| + (r / 2) * d₁ ^ 2) * dᵣ * dᵣ := by
          gcongr
      _ = (3 / (4 * Real.pi)) * ((|r - 1| + (r / 2) * d₁ ^ 2) * (dᵣ ^ (-5 : ℝ) * dᵣ * dᵣ)) := by
          ring
      _ = (3 / (4 * Real.pi)) * ((|r - 1| + (r / 2) * d₁ ^ 2) / dᵣ ^ 3) := by
          rw [hrp, ← div_eq_mul_inv]
  have hr_sq : r * d₁ ^ 2 ≤ dᵣ ^ 2 := by
    dsimp [dᵣ, d₁]; rw [norm_smul_sub_unit_sq]; linarith [sq_nonneg (r - 1)]
  have hd_ratio : (r / 2) * d₁ ^ 2 / dᵣ ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hdᵣ_pos)]; linarith
  have ht3 : (r / 2) * d₁ ^ 2 / dᵣ ^ 3 ≤ (Real.sqrt 2 / 2) * d₁⁻¹ := by
    have hinv := inv_norm_smul_sub_le_of_ne hr.1 hy
    calc (r / 2) * d₁ ^ 2 / dᵣ ^ 3 = ((r / 2) * d₁ ^ 2 / dᵣ ^ 2) * dᵣ⁻¹ := by
          field_simp [hdᵣ_pos.ne']
      _ ≤ (1 / 2) * (Real.sqrt 2 * d₁⁻¹) :=
          mul_le_mul hd_ratio hinv (inv_nonneg.mpr hdᵣ_pos.le) (by norm_num)
      _ = (Real.sqrt 2 / 2) * d₁⁻¹ := by ring
  rw [hn]
  refine hmain.trans ?_
  rw [add_div]
  calc (3 / (4 * Real.pi)) * (|r - 1| / dᵣ ^ 3 + (r / 2) * d₁ ^ 2 / dᵣ ^ 3)
      ≤ (3 / (4 * Real.pi)) * (|r - 1| / dᵣ ^ 3 + (Real.sqrt 2 / 2) * d₁⁻¹) := by gcongr
    _ = (3 / (4 * Real.pi)) * (|r - 1| / dᵣ ^ 3) + (3 * Real.sqrt 2 / (8 * Real.pi)) * d₁⁻¹ := by
        ring

private lemma tendsto_unitStokesDL_of_zero {u : S²} {μ : ℝ³ → ℝ³}
    (hμ : ContinuousOn μ (Metric.sphere (0 : ℝ³) 1)) (hμu : μ (u : ℝ³) = 0) :
    Tendsto (fun r : ℝ ↦ sphereStokesDL 0 1 μ (r • (u : ℝ³))) (𝓝 1)
      (𝓝 (sphereStokesDL 0 1 μ (u : ℝ³))) := by
  have hμc : Continuous fun y : S² ↦ μ (y : ℝ³) :=
    continuousOn_iff_continuous_domRestrict.mp hμ
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hcomp_lim : ∀ i j : Fin 3,
      Tendsto (fun r : ℝ ↦ ∫ y : S²,
        stressletKernel (r • (u : ℝ³)) (y : ℝ³) (particleNormal 0 1 (y : ℝ³))
          (EuclideanSpace.single j 1) i * (μ (y : ℝ³) j) ∂(volume : Measure ℝ³).toSphere) (𝓝 1)
      (𝓝 (∫ y : S²,
        stressletKernel (u : ℝ³) (y : ℝ³) (particleNormal 0 1 (y : ℝ³))
          (EuclideanSpace.single j 1) i * (μ (y : ℝ³) j) ∂(volume : Measure ℝ³).toSphere)) := by
    intro i j
    let K : ℝ → S² → ℝ := fun r y ↦
      stressletKernel (r • (u : ℝ³)) (y : ℝ³) (particleNormal 0 1 (y : ℝ³))
        (EuclideanSpace.single j 1) i
    have hKm : ∀ r ∈ Set.Icc (1 / 2 : ℝ) 2, Measurable (K r) := fun r _ ↦ by
      have hd : Measurable fun y : S² ↦ ‖r • (u : ℝ³) - (y : ℝ³)‖ :=
        (continuous_const.sub continuous_subtype_val).norm.measurable
      have ha : Measurable fun y : S² ↦
          ⟪r • (u : ℝ³) - (y : ℝ³), particleNormal 0 1 (y : ℝ³)⟫_ℝ :=
        ((continuous_const.sub continuous_subtype_val).inner
          continuous_particleNormal_unit).measurable
      have hb : Measurable fun y : S² ↦ ⟪r • (u : ℝ³) - (y : ℝ³), EuclideanSpace.single j 1⟫_ℝ :=
        ((continuous_const.sub continuous_subtype_val).inner continuous_const).measurable
      have hc : Measurable fun y : S² ↦ (r • (u : ℝ³) - (y : ℝ³)) i :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          (continuous_const.sub continuous_subtype_val)).measurable
      have heq : K r = fun y : S² ↦ (-(3 / (4 * Real.pi)) * ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ (-5 : ℝ) *
          ⟪r • (u : ℝ³) - (y : ℝ³), particleNormal 0 1 (y : ℝ³)⟫_ℝ *
          ⟪r • (u : ℝ³) - (y : ℝ³), EuclideanSpace.single j 1⟫_ℝ) *
          (r • (u : ℝ³) - (y : ℝ³)) i := funext fun y ↦ by simp [K, stressletKernel_def]
      rw [heq]
      exact ((((measurable_const.mul (hd.pow_const (-5 : ℝ))).mul ha).mul hb).mul hc)
    let M : ℝ := (3 / (4 * Real.pi)) * (4 * Real.pi) +
      (3 * Real.sqrt 2 / (8 * Real.pi)) *
        ∫ y : S², ‖(u : ℝ³) - (y : ℝ³)‖⁻¹ ∂(volume : Measure ℝ³).toSphere
    have hKL1 : ∀ r ∈ Set.Icc (1 / 2 : ℝ) 2,
        Integrable (fun y : S² ↦ |K r y|) (volume : Measure ℝ³).toSphere ∧
          ∫ y : S², |K r y| ∂(volume : Measure ℝ³).toSphere ≤ M := fun r hr ↦ by
      obtain ⟨hP_int, hP_le⟩ := integral_toSphere_abs_r_sub_one_div_cube_le hr u
      let G₁ : S² → ℝ := fun y ↦ (3 / (4 * Real.pi)) * (|r - 1| / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3)
      let G₂ : S² → ℝ := fun y ↦ (3 * Real.sqrt 2 / (8 * Real.pi)) * ‖(u : ℝ³) - (y : ℝ³)‖⁻¹
      have hG₁ : Integrable G₁ (volume : Measure ℝ³).toSphere := hP_int.const_mul _
      have hG₂ : Integrable G₂ (volume : Measure ℝ³).toSphere :=
        (MvPolynomial.integrable_toSphere_inv_norm_sub u).const_mul _
      have hint : Integrable (fun y : S² ↦ |K r y|) (volume : Measure ℝ³).toSphere :=
        (hG₁.add hG₂).mono' (continuous_abs.measurable.comp (hKm r hr)).aestronglyMeasurable (by
          filter_upwards [ae_ne_toSphere u] with y hy
          rw [Real.norm_eq_abs, abs_abs]
          exact stresslet_kernel_coord_abs_le_of_ne hr hy i j)
      have hle : ∫ y : S², |K r y| ∂(volume : Measure ℝ³).toSphere ≤ M := by
        refine (integral_mono_ae hint (hG₁.add hG₂) ?_).trans ?_
        · filter_upwards [ae_ne_toSphere u] with y hy
          exact stresslet_kernel_coord_abs_le_of_ne hr hy i j
        · change ∫ y : S², G₁ y + G₂ y ∂(volume : Measure ℝ³).toSphere ≤ M
          rw [integral_add hG₁ hG₂, integral_const_mul, integral_const_mul]; dsimp [M]; gcongr
      exact ⟨hint, hle⟩
    have hK_away : ∀ η > (0 : ℝ), ∃ B : ℝ, ∀ r ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ y : S²,
        η ≤ ‖(u : ℝ³) - (y : ℝ³)‖ → |K r y| ≤ B := fun η hη ↦ by
      let d_min : ℝ := η / Real.sqrt 2
      refine ⟨(3 / (4 * Real.pi)) / d_min ^ 2, fun r hr y hy ↦ ?_⟩
      have hdy : d_min ≤ ‖r • (u : ℝ³) - (y : ℝ³)‖ := by
        dsimp [d_min]; rw [div_le_iff₀ (by positivity), mul_comm]
        exact hy.trans (norm_unit_sub_le_sqrt_two_mul_smul_sub hr.1 u y)
      have hdp : 0 < ‖r • (u : ℝ³) - (y : ℝ³)‖ := lt_of_lt_of_le (by positivity) hdy
      have hn1 : ‖particleNormal 0 1 (y : ℝ³)‖ = 1 := by
        rw [particleNormal_def, sub_zero, inv_one, one_smul, norm_eq_of_mem_sphere y]
      have hej1 : ‖(EuclideanSpace.single j (1 : ℝ) : ℝ³)‖ = 1 := by simp
      have hc1 : |⟪r • (u : ℝ³) - (y : ℝ³), particleNormal 0 1 (y : ℝ³)⟫_ℝ| ≤
          ‖r • (u : ℝ³) - (y : ℝ³)‖ := by
        simpa [hn1] using abs_real_inner_le_norm (r • (u : ℝ³) - (y : ℝ³))
          (particleNormal 0 1 (y : ℝ³))
      have hc2 : |⟪r • (u : ℝ³) - (y : ℝ³), EuclideanSpace.single j 1⟫_ℝ| ≤
          ‖r • (u : ℝ³) - (y : ℝ³)‖ := by
        simpa [hej1] using abs_real_inner_le_norm (r • (u : ℝ³) - (y : ℝ³))
          (EuclideanSpace.single j 1)
      have hc3 : |(r • (u : ℝ³) - (y : ℝ³)) i| ≤ ‖r • (u : ℝ³) - (y : ℝ³)‖ :=
        (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le _ i)
      have hrp : ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ (-5 : ℝ) * ‖r • (u : ℝ³) - (y : ℝ³)‖ *
          ‖r • (u : ℝ³) - (y : ℝ³)‖ * ‖r • (u : ℝ³) - (y : ℝ³)‖ =
          (‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 2)⁻¹ := by
        rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hdp.le, Real.rpow_natCast]
        field_simp [hdp.ne']
      dsimp [K]
      rw [stressletKernel_def, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 3 / (4 * Real.pi)),
        abs_of_pos (Real.rpow_pos_of_pos hdp (-5 : ℝ))]
      calc (3 / (4 * Real.pi)) * ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ (-5 : ℝ) *
            |⟪r • (u : ℝ³) - (y : ℝ³), particleNormal 0 1 (y : ℝ³)⟫_ℝ| *
            |⟪r • (u : ℝ³) - (y : ℝ³), EuclideanSpace.single j 1⟫_ℝ| *
            |(r • (u : ℝ³) - (y : ℝ³)) i|
          ≤ (3 / (4 * Real.pi)) * ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ (-5 : ℝ) *
              ‖r • (u : ℝ³) - (y : ℝ³)‖ * ‖r • (u : ℝ³) - (y : ℝ³)‖ *
              ‖r • (u : ℝ³) - (y : ℝ³)‖ := by gcongr
        _ = (3 / (4 * Real.pi)) * (‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 2)⁻¹ := by rw [← hrp]; ring
        _ ≤ (3 / (4 * Real.pi)) / d_min ^ 2 := by
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left
              (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hdy 2)) (by positivity)
    have hK_pt : ∀ y : S², y ≠ u → Tendsto (fun r : ℝ ↦ K r y) (𝓝 1) (𝓝 (K 1 y)) := fun y hy ↦ by
      have hnz : ‖(1 : ℝ) • (u : ℝ³) - (y : ℝ³)‖ ≠ 0 := by
        simpa using sub_ne_zero.mpr (fun h ↦ hy (Subtype.ext h.symm))
      have hdiff : Continuous (fun r : ℝ ↦ r • (u : ℝ³) - (y : ℝ³)) :=
        (continuous_id.smul continuous_const).sub continuous_const
      have hca : ContinuousAt (fun r : ℝ ↦ K r y) 1 := by
        dsimp [K]; simp_rw [stressletKernel_def, PiLp.smul_apply, smul_eq_mul]
        exact (((continuousAt_const.mul ((hdiff.norm.continuousAt).rpow_const
          (Or.inl hnz))).mul ((hdiff.inner continuous_const).continuousAt)).mul
          ((hdiff.inner continuous_const).continuousAt)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp hdiff.continuousAt)
      exact hca.tendsto
    have hδc : Continuous (fun y : S² ↦ μ (y : ℝ³) j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hμc
    have hδu : μ (u : ℝ³) j = 0 := by rw [hμu]; simp
    simpa only [K, one_smul] using
      tendsto_toSphere_kernel_mul_of_zero hKm hKL1 hK_away hK_pt hδc hδu
  have hsplit_eq : ∀ x : ℝ³,
      sphereStokesDL 0 1 μ x = ∑ i : Fin 3, (∑ j : Fin 3, ∫ y : S²,
        stressletKernel x (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) (EuclideanSpace.single j 1) i *
          (μ (y : ℝ³) j) ∂(volume : Measure ℝ³).toSphere) • b i := fun x ↦ by
    have hint := integrable_unitStokesDL_of_continuous hμ x
    rw [sphereStokesDL_def, sphereIntegral_def]
    simp only [zero_add, one_pow, one_smul]
    rw [← b.sum_repr (∫ y : S²,
      stressletKernel x (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) (μ (y : ℝ³))
        ∂(volume : Measure ℝ³).toSphere)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [b.repr_apply_apply]
    have hbi : b i = EuclideanSpace.single i 1 := by ext k; simp [b, EuclideanSpace.basisFun_apply]
    have hi : ⟪b i, ∫ y : S², stressletKernel x (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) (μ (y : ℝ³))
        ∂(volume : Measure ℝ³).toSphere⟫_ℝ =
        ∫ y : S², stressletKernel x (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) (μ (y : ℝ³)) i
        ∂(volume : Measure ℝ³).toSphere := by
      rw [← innerSL_apply_apply (𝕜 := ℝ) (b i), ← (innerSL ℝ (b i)).integral_comp_comm hint]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp [hbi, EuclideanSpace.inner_single_left]
    rw [hi]
    have hdecomp : ∀ y : S²,
        stressletKernel x (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) (μ (y : ℝ³)) i =
        ∑ j : Fin 3, stressletKernel x (y : ℝ³) (particleNormal 0 1 (y : ℝ³))
          (EuclideanSpace.single j 1) i * (μ (y : ℝ³) j) := fun y ↦ by
      rw [stressletKernel_sum_single x (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) (μ (y : ℝ³))]
      change (EuclideanSpace.proj (𝕜 := ℝ) i) (∑ j : Fin 3, (μ (y : ℝ³) j) •
        stressletKernel x (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) (EuclideanSpace.single j 1)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
    simp_rw [hdecomp]
    refine integral_finset_sum_vec Finset.univ fun j _ ↦ ?_
    have hin := (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
      (integrable_unitStokesDL_of_continuous
        (continuousOn_const : ContinuousOn
          (fun _ : ℝ³ ↦ (EuclideanSpace.single j (1 : ℝ) : ℝ³)) (Metric.sphere 0 1)) x)
    have hμj : Continuous fun y : S² ↦ μ (y : ℝ³) j :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hμc
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hμj.continuousOn
    refine ((hin.norm).const_mul (max B 0)).mono'
      (hin.aestronglyMeasurable.mul hμj.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      ((hB y (mem_univ y)).trans (le_max_left _ _)) (abs_nonneg _)
  have hsum_lim : Tendsto (fun r : ℝ ↦ ∑ i : Fin 3, (∑ j : Fin 3, ∫ y : S²,
      stressletKernel (r • (u : ℝ³)) (y : ℝ³) (particleNormal 0 1 (y : ℝ³))
        (EuclideanSpace.single j 1) i * (μ (y : ℝ³) j) ∂(volume : Measure ℝ³).toSphere) • b i)
      (𝓝 1) (𝓝 (∑ i : Fin 3, (∑ j : Fin 3, ∫ y : S²,
      stressletKernel (u : ℝ³) (y : ℝ³) (particleNormal 0 1 (y : ℝ³))
        (EuclideanSpace.single j 1) i * (μ (y : ℝ³) j) ∂(volume : Measure ℝ³).toSphere) • b i)) :=
    tendsto_finset_sum_vec Finset.univ fun i _ ↦
      (tendsto_finset_sum_vec Finset.univ fun j _ ↦ hcomp_lim i j).smul tendsto_const_nhds
  rw [hsplit_eq (u : ℝ³)]
  exact hsum_lim.congr fun r ↦ (hsplit_eq (r • (u : ℝ³))).symm

private lemma tendsto_unitStokesDL_within {μ : ℝ³ → ℝ³}
    (hμ : ContinuousOn μ (Metric.sphere (0 : ℝ³) 1)) (u : S²) {s : Set ℝ}
    (hs_le : 𝓝[s] (1 : ℝ) ≤ 𝓝 1) {jump : ℝ}
    (hs_const : ∀ᶠ r in 𝓝[s] (1 : ℝ),
      sphereStokesDL 0 1 (fun _ ↦ μ (u : ℝ³)) (r • (u : ℝ³)) =
        (1 / 2 : ℝ) • μ (u : ℝ³) + jump • μ (u : ℝ³)) :
    Tendsto (fun r : ℝ ↦ sphereStokesDL 0 1 μ (r • (u : ℝ³))) (𝓝[s] 1)
      (𝓝 (sphereStokesDL 0 1 μ (u : ℝ³) + jump • μ (u : ℝ³))) := by
  let δ : ℝ³ → ℝ³ := fun y ↦ μ y - μ (u : ℝ³)
  have hδ : ContinuousOn δ (Metric.sphere (0 : ℝ³) 1) := hμ.sub continuousOn_const
  have hδu : δ (u : ℝ³) = 0 := sub_self _
  have hrem := (tendsto_unitStokesDL_of_zero hδ hδu).mono_left hs_le
  have hc_lim : Tendsto (fun r : ℝ ↦ sphereStokesDL 0 1 (fun _ ↦ μ (u : ℝ³)) (r • (u : ℝ³)))
      (𝓝[s] 1) (𝓝 (sphereStokesDL 0 1 (fun _ ↦ μ (u : ℝ³)) (u : ℝ³) + jump • μ (u : ℝ³))) := by
    have h1 : sphereStokesDL 0 1 (fun _ ↦ μ (u : ℝ³)) (u : ℝ³) =
        (1 / 2 : ℝ) • μ (u : ℝ³) := by
      refine sphereStokesDL_const_of_eq 0 one_pos (μ (u : ℝ³)) ?_
      simp [norm_eq_of_mem_sphere u]
    rw [h1]
    exact tendsto_const_nhds.congr' (hs_const.mono fun r hr ↦ hr.symm)
  have hsplit (x : ℝ³) : sphereStokesDL 0 1 μ x =
      sphereStokesDL 0 1 δ x + sphereStokesDL 0 1 (fun _ ↦ μ (u : ℝ³)) x := by
    have heq : μ = fun y ↦ δ y + (fun _ : ℝ³ ↦ μ (u : ℝ³)) y := by ext y i; simp [δ]
    conv_lhs => rw [heq]
    exact sphereStokesDL_add 0 one_pos hδ continuousOn_const x
  have hcomb := hrem.add hc_lim
  rw [← add_assoc, ← hsplit (u : ℝ³)] at hcomb
  exact hcomb.congr fun r ↦ (hsplit (r • (u : ℝ³))).symm

/-- Exterior jump limit of `sphereStokesDL` on `S²`: `r → 1⁺` gives `D[μ](u) - (1/2) μ(u)`. -/
theorem tendsto_unitStokesDL_nhdsGT {μ : ℝ³ → ℝ³}
    (hμ : ContinuousOn μ (Metric.sphere (0 : ℝ³) 1)) (u : S²) :
    Tendsto (fun r : ℝ ↦ sphereStokesDL 0 1 μ (r • (u : ℝ³))) (𝓝[>] 1)
      (𝓝 (sphereStokesDL 0 1 μ (u : ℝ³) - (1 / 2 : ℝ) • μ (u : ℝ³))) := by
  have hconst : ∀ᶠ r in 𝓝[>] (1 : ℝ),
      sphereStokesDL 0 1 (fun _ ↦ μ (u : ℝ³)) (r • (u : ℝ³)) =
        (1 / 2 : ℝ) • μ (u : ℝ³) + (-(1 / 2 : ℝ)) • μ (u : ℝ³) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
    have hnorm : 1 < ‖r • (u : ℝ³) - 0‖ := by
      rw [sub_zero, norm_smul, Real.norm_of_nonneg (zero_lt_one.trans hr).le,
        norm_eq_of_mem_sphere u, mul_one]; exact hr
    rw [sphereStokesDL_const_of_gt 0 one_pos _ hnorm, neg_smul, add_neg_cancel]
  have h := tendsto_unitStokesDL_within hμ u nhdsWithin_le_nhds hconst
  simpa only [neg_smul, ← sub_eq_add_neg] using h

/-- Interior jump limit of `sphereStokesDL` on `S²`: `r → 1⁻` gives `D[μ](u) + (1/2) μ(u)`. -/
theorem tendsto_unitStokesDL_nhdsLT {μ : ℝ³ → ℝ³}
    (hμ : ContinuousOn μ (Metric.sphere (0 : ℝ³) 1)) (u : S²) :
    Tendsto (fun r : ℝ ↦ sphereStokesDL 0 1 μ (r • (u : ℝ³))) (𝓝[<] 1)
      (𝓝 (sphereStokesDL 0 1 μ (u : ℝ³) + (1 / 2 : ℝ) • μ (u : ℝ³))) := by
  have hconst : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      sphereStokesDL 0 1 (fun _ ↦ μ (u : ℝ³)) (r • (u : ℝ³)) =
        (1 / 2 : ℝ) • μ (u : ℝ³) + (1 / 2 : ℝ) • μ (u : ℝ³) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hnorm : ‖r • (u : ℝ³) - 0‖ < 1 := by
      rw [sub_zero, norm_smul, Real.norm_of_nonneg hr.1.le, norm_eq_of_mem_sphere u, mul_one]
      exact hr.2
    rw [sphereStokesDL_const_of_lt 0 one_pos _ hnorm, ← add_smul]
    norm_num
  exact tendsto_unitStokesDL_within hμ u nhdsWithin_le_nhds hconst

private lemma continuousOn_rescaled_sphere_vec (c₀ : ℝ³) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {μ : ℝ³ → ℝ³}
    (hμ : ContinuousOn μ (Metric.sphere c₀ r₀)) :
    ContinuousOn (fun z : ℝ³ ↦ μ (c₀ + r₀ • z)) (Metric.sphere (0 : ℝ³) 1) :=
  hμ.comp (continuous_const.add (continuous_id.const_smul r₀)).continuousOn fun z hz ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hz
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr₀, hz, mul_one]

private lemma ray_scale_cancel_sj (c₀ : ℝ³) {r₀ : ℝ} (hr₀ : r₀ ≠ 0) (t : ℝ) (u : ℝ³) :
    r₀⁻¹ • ((c₀ + (t * r₀) • u) - c₀) = t • u := by
  rw [add_sub_cancel_left, smul_smul, mul_comm t r₀, ← mul_assoc, inv_mul_cancel₀ hr₀, one_mul]

/-- Exterior jump limit of `sphereStokesDL` across `S(c₀, r₀)`: `D - (1/2) μ`. -/
theorem tendsto_sphereStokesDL_nhdsGT (c₀ : ℝ³) {r₀ : ℝ} (hr₀ : 0 < r₀) {μ : ℝ³ → ℝ³}
    (hμ : ContinuousOn μ (Metric.sphere c₀ r₀)) (u : S²) :
    Tendsto (fun t : ℝ ↦ sphereStokesDL c₀ r₀ μ (c₀ + (t * r₀) • (u : ℝ³))) (𝓝[>] 1)
      (𝓝 (sphereStokesDL c₀ r₀ μ (c₀ + r₀ • (u : ℝ³)) -
        (1 / 2 : ℝ) • μ (c₀ + r₀ • (u : ℝ³)))) := by
  have hlim := tendsto_unitStokesDL_nhdsGT (continuousOn_rescaled_sphere_vec c₀ hr₀.le hμ) u
  have hev : (fun t : ℝ ↦ sphereStokesDL 0 1 (fun z ↦ μ (c₀ + r₀ • z)) (t • (u : ℝ³))) =
      fun t ↦ sphereStokesDL c₀ r₀ μ (c₀ + (t * r₀) • (u : ℝ³)) := by
    ext t; rw [← ray_scale_cancel_sj c₀ hr₀.ne' t (u : ℝ³), ← sphereStokesDL_eq_unit c₀ hr₀]
  have h1 : sphereStokesDL 0 1 (fun z ↦ μ (c₀ + r₀ • z)) (u : ℝ³) =
      sphereStokesDL c₀ r₀ μ (c₀ + r₀ • (u : ℝ³)) := by
    simpa only [one_smul, one_mul] using congrFun hev 1
  rwa [hev, h1] at hlim

/-- Interior jump limit of `sphereStokesDL` across `S(c₀, r₀)`: `D + (1/2) μ`. -/
theorem tendsto_sphereStokesDL_nhdsLT (c₀ : ℝ³) {r₀ : ℝ} (hr₀ : 0 < r₀) {μ : ℝ³ → ℝ³}
    (hμ : ContinuousOn μ (Metric.sphere c₀ r₀)) (u : S²) :
    Tendsto (fun t : ℝ ↦ sphereStokesDL c₀ r₀ μ (c₀ + (t * r₀) • (u : ℝ³))) (𝓝[<] 1)
      (𝓝 (sphereStokesDL c₀ r₀ μ (c₀ + r₀ • (u : ℝ³)) +
        (1 / 2 : ℝ) • μ (c₀ + r₀ • (u : ℝ³)))) := by
  have hlim := tendsto_unitStokesDL_nhdsLT (continuousOn_rescaled_sphere_vec c₀ hr₀.le hμ) u
  have hev : (fun t : ℝ ↦ sphereStokesDL 0 1 (fun z ↦ μ (c₀ + r₀ • z)) (t • (u : ℝ³))) =
      fun t ↦ sphereStokesDL c₀ r₀ μ (c₀ + (t * r₀) • (u : ℝ³)) := by
    ext t; rw [← ray_scale_cancel_sj c₀ hr₀.ne' t (u : ℝ³), ← sphereStokesDL_eq_unit c₀ hr₀]
  have h1 : sphereStokesDL 0 1 (fun z ↦ μ (c₀ + r₀ • z)) (u : ℝ³) =
      sphereStokesDL c₀ r₀ μ (c₀ + r₀ • (u : ℝ³)) := by
    simpa only [one_smul, one_mul] using congrFun hev 1
  rwa [hev, h1] at hlim

/-- Fluid-side (interior) jump limit of `shellStokesDL` approaching `Γ_∞`:
`+(1/2) μ_∞ + D_∞[μ_∞]`. -/
theorem tendsto_shellStokesDL_nhdsLT {RInf : ℝ} (hRInf : 0 < RInf) {μInf : ℝ³ → ℝ³}
    (hμInf : ContinuousOn μInf (confiningShell (some RInf))) (u : S²) :
    Tendsto (fun t : ℝ ↦ shellStokesDL RInf μInf ((t * RInf) • (u : ℝ³))) (𝓝[<] 1)
      (𝓝 (shellStokesDL RInf μInf (RInf • (u : ℝ³)) +
        (1 / 2 : ℝ) • μInf (RInf • (u : ℝ³)))) := by
  have hμ' : ContinuousOn μInf (Metric.sphere 0 RInf) := by simpa [confiningShell_some] using hμInf
  simpa only [shellStokesDL_eq_sphereStokesDL, zero_add] using
    tendsto_sphereStokesDL_nhdsLT 0 hRInf hμ' u

private lemma notMem_sphere_of_isDisjoint_sj {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ}
    (hdisj : IsDisjointParticles c r) {i k : Fin M} (hik : i ≠ k) (u : S²) :
    c k + r k • (u : ℝ³) ∉ Metric.sphere (c i) (r i) := by
  intro hmem
  rw [Metric.mem_sphere, dist_eq_norm] at hmem
  have h1 := (isDisjointParticles_iff.mp hdisj).2 hik
  have htri : ‖c k - c i‖ ≤ ‖c k + r k • (u : ℝ³) - c i‖ + ‖-(r k • (u : ℝ³))‖ := by
    simpa [sub_eq_add_neg, add_assoc] using
      norm_add_le (c k + r k • (u : ℝ³) - c i) (-(r k • (u : ℝ³)))
  rw [norm_neg, norm_smul, Real.norm_of_nonneg ((isDisjointParticles_iff.mp hdisj).1 k).le,
    norm_eq_of_mem_sphere u, mul_one, hmem, norm_sub_rev] at htri
  linarith

/-- Fluid-side (exterior) jump limit of multi-particle `stokesDL` approaching `Γ_k`:
`-(1/2) μ_RB + D[μ_RB]`. -/
theorem tendsto_stokesDL_nhdsGT {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ}
    (hdisj : IsDisjointParticles c r) {μ : ℝ³ → ℝ³}
    (hμ : ∀ i, ContinuousOn μ (particleSurface (c i) (r i))) (k : Fin M) (u : S²) :
    Tendsto (fun t : ℝ ↦ stokesDL c r μ (c k + (t * r k) • (u : ℝ³))) (𝓝[>] 1)
      (𝓝 (stokesDL c r μ (c k + r k • (u : ℝ³)) -
        (1 / 2 : ℝ) • μ (c k + r k • (u : ℝ³)))) := by
  have hk := tendsto_sphereStokesDL_nhdsGT (c k) ((isDisjointParticles_iff.mp hdisj).1 k)
    (by simpa only [particleSurface_def] using hμ k) u
  have hcont_ray : ContinuousAt (fun t : ℝ ↦ c k + (t * r k) • (u : ℝ³)) 1 :=
    (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)).continuousAt
  have hrest : Tendsto (fun t : ℝ ↦ ∑ i ∈ Finset.univ.erase k,
        sphereStokesDL (c i) (r i) μ (c k + (t * r k) • (u : ℝ³))) (𝓝[>] 1)
      (𝓝 (∑ i ∈ Finset.univ.erase k,
        sphereStokesDL (c i) (r i) μ (c k + r k • (u : ℝ³)))) := by
    refine tendsto_finset_sum_vec _ fun i hi ↦ ?_
    have hnot := notMem_sphere_of_isDisjoint_sj hdisj (Finset.ne_of_mem_erase hi) u
    have hci := tendsto_sphereStokesDL_of_notMem (c i)
      ((isDisjointParticles_iff.mp hdisj).1 i).le
      (by simpa only [particleSurface_def] using hμ i) hnot
    exact (hci.comp (by simpa only [one_mul] using hcont_ray.tendsto)).mono_left
      nhdsWithin_le_nhds
  have hcomb := hk.add hrest
  have hfun : (fun t : ℝ ↦ sphereStokesDL (c k) (r k) μ (c k + (t * r k) • (u : ℝ³)) +
      ∑ i ∈ Finset.univ.erase k, sphereStokesDL (c i) (r i) μ (c k + (t * r k) • (u : ℝ³))) =
      fun t ↦ stokesDL c r μ (c k + (t * r k) • (u : ℝ³)) := funext fun t ↦ by
    rw [Finset.add_sum_erase Finset.univ
      (fun i ↦ sphereStokesDL (c i) (r i) μ (c k + (t * r k) • (u : ℝ³))) (Finset.mem_univ k),
      stokesDL_eq_sum_sphereStokesDL]
  have hlim : (sphereStokesDL (c k) (r k) μ (c k + r k • (u : ℝ³)) -
        (1 / 2 : ℝ) • μ (c k + r k • (u : ℝ³))) +
      ∑ i ∈ Finset.univ.erase k, sphereStokesDL (c i) (r i) μ (c k + r k • (u : ℝ³)) =
      stokesDL c r μ (c k + r k • (u : ℝ³)) - (1 / 2 : ℝ) • μ (c k + r k • (u : ℝ³)) := by
    have hsum := Finset.add_sum_erase Finset.univ
      (fun i ↦ sphereStokesDL (c i) (r i) μ (c k + r k • (u : ℝ³))) (Finset.mem_univ k)
    rw [stokesDL_eq_sum_sphereStokesDL, ← hsum]
    abel
  rwa [hfun, hlim] at hcomb

end StokesDLJumps

end Papers.arxiv_2104_14068

end
