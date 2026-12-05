module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Morales-Amaya, J. Jerónimo-Castro, D.
   J. Verdusco-Hernández, "A characterization of centrally symmetric convex bodies in terms of
   visual cones", arXiv:2108.01732, https://arxiv.org/abs/2108.01732, DOI:
   https://doi.org/10.1515/advgeom-2022-0006. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01732.SupportDoubleCone

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Cone Frontier Sphere Homeomorphisms and Opposite-Nappe Duality

Dual visual cones, spherical section homeomorphisms and uniqueness for pointed closed convex
cones, instantiations for `forwardVisualCone` and `dualVisualCone`, and opposite-nappe normal
duality and partner uniqueness in dimension $n \ge 3$ (`conos_simetricos.tex`,
`arXiv:2108.01732v1`).
-/

public section

namespace Papers.arxiv_2108_01732

open Convex InnerProductSpace Metric Set Topology
open scoped Pointwise RealInnerProductSpace

/-! ### 1. Dual visual cone -/

/-- Dual visual cone $\{u \in E \mid \forall z \in K,\; \langle u, z - x \rangle \le 0\}$ of $K$
at $x$. -/
def dualVisualCone {E : Type*} [AddCommGroup E] [Inner ℝ E] (K : Set E) (x : E) :
    Set E := {u : E | ∀ z ∈ K, ⟪u, z - x⟫ ≤ 0}

theorem dualVisualCone_def {E : Type*} [AddCommGroup E] [Inner ℝ E] (K : Set E)
    (x : E) : dualVisualCone K x = {u : E | ∀ z ∈ K, ⟪u, z - x⟫ ≤ 0} := by rw [dualVisualCone]

@[simp, grind =]
theorem mem_dualVisualCone_iff {E : Type*} [AddCommGroup E] [Inner ℝ E] {K : Set E}
    {x u : E} : u ∈ dualVisualCone K x ↔ ∀ z ∈ K, ⟪u, z - x⟫ ≤ 0 := by rw [dualVisualCone]; rfl

/-! ### 2. Pointed closed convex cone frontier sphere homeomorphism and uniqueness -/

private lemma norm_inv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
    (hv : 0 < ‖v‖) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hv.ne']

private lemma add_half_smul_mem_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v w : E} {r : ℝ} (hr : 0 < r) (hw : ‖w‖ ≠ 0) :
    v + (r / (2 * ‖w‖)) • w ∈ ball v r := by
  rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity),
    show r / (2 * ‖w‖) * ‖w‖ = r / 2 by field_simp]; linarith

private lemma zero_notMem_interior_of_pointed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {D : Set E} {e : E} {c₀ : ℝ} (hc₀ : 0 < c₀) (he : ‖e‖ = 1)
    (hD_pt : ∀ v ∈ D, c₀ * ‖v‖ ≤ ⟪e, v⟫) : (0 : E) ∉ interior D := fun h0 ↦ by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  have hle := hD_pt ((-(r / 2)) • e) (interior_subset (hball (by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonpos (by linarith), he, mul_one]; linarith)))
  rw [norm_smul, Real.norm_of_nonpos (by linarith), real_inner_smul_right,
    real_inner_self_eq_norm_sq, he, one_pow, mul_one, mul_one] at hle
  linarith [mul_pos hc₀ (half_pos hr)]

private lemma smul_mem_frontier_iff_of_cone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD_cone : ∀ t : ℝ, 0 ≤ t → ∀ v ∈ D, t • v ∈ D) {c : ℝ} (hc : 0 < c) {v : E} :
    c • v ∈ frontier D ↔ v ∈ frontier D := by
  let e : E ≃ₜ E :=
    { toFun := (c • ·), invFun := (c⁻¹ • ·),
      left_inv := fun _ ↦ by simp [smul_smul, inv_mul_cancel₀ hc.ne'],
      right_inv := fun _ ↦ by simp [smul_smul, mul_inv_cancel₀ hc.ne'],
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have he_eq : e '' D = D := Set.ext fun w ↦ ⟨fun ⟨u, hu, hwu⟩ ↦ hwu ▸ hD_cone c hc.le u hu,
    fun hw ↦ ⟨c⁻¹ • w, hD_cone c⁻¹ (inv_nonneg.mpr hc.le) w hw, e.right_inv w⟩⟩
  have hfr : e '' frontier D = frontier D := (e.image_frontier D).trans (congrArg frontier he_eq)
  exact ⟨fun h ↦ let ⟨u, hu, huv⟩ := hfr ▸ h; (smul_right_injective E hc.ne' huv) ▸ hu,
    fun h ↦ hfr ▸ ⟨v, h, rfl⟩⟩

private lemma unit_mem_frontier_inter_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD_cone : ∀ t : ℝ, 0 ≤ t → ∀ v ∈ D, t • v ∈ D) {y : E} (hy_fr : y ∈ frontier D)
    (hy_pos : 0 < ‖y‖) : ‖y‖⁻¹ • y ∈ frontier D ∩ sphere (0 : E) 1 :=
  ⟨(smul_mem_frontier_iff_of_cone hD_cone (inv_pos.mpr hy_pos)).mpr hy_fr,
    mem_sphere_zero_iff_norm.mpr (norm_inv_smul hy_pos)⟩

private lemma one_add_finrank_orthogonal_singleton_eq {n : ℕ} {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) :
    1 + Module.finrank ℝ (Submodule.span ℝ ({e} : Set (EuclideanSpace ℝ (Fin n))))ᗮ = n := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({e} : Set _))
  rwa [finrank_euclideanSpace_fin, finrank_span_singleton fun h0 ↦ by simp [h0] at he] at hsum

private lemma exists_pos_smul_mem_frontier_of_mem_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {D : Set E} (hD_cl : IsClosed D) {e : E} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hD_pt : ∀ v ∈ D, c₀ * ‖v‖ ≤ ⟪e, v⟫) {v₀ w : E} (hv₀ : v₀ ∈ interior D) (hw_ne : w ≠ 0)
    (hew : ⟪e, w⟫ = 0) : ∃ t : ℝ, 0 < t ∧ v₀ + t • w ∈ frontier D := by
  let T := {t : ℝ | 0 ≤ t ∧ v₀ + t • w ∈ D}; have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hT_bdd : BddAbove T := ⟨(⟪e, v₀⟫ / c₀ + ‖v₀‖) / ‖w‖, fun t ht ↦ by
    have hpt := hD_pt (v₀ + t • w) ht.2
    rw [inner_add_right, real_inner_smul_right, hew, mul_zero, add_zero] at hpt
    have hbd1 : ‖v₀ + t • w‖ ≤ ⟪e, v₀⟫ / c₀ := (le_div_iff₀ hc₀).mpr (by linarith)
    have hbd2 := norm_sub_le (v₀ + t • w) v₀
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at hbd2
    exact (le_div_iff₀ hw_pos).mpr (by linarith)⟩
  let t := sSup T
  have ht_pos : 0 < t := let ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isOpen_interior v₀ hv₀
    lt_of_lt_of_le (by positivity : 0 < r / (2 * ‖w‖))
      (le_csSup hT_bdd ⟨by positivity, interior_subset (hb (add_half_smul_mem_ball hr hw_pos.ne'))⟩)
  have hv_mem : v₀ + t • w ∈ D := hD_cl.closure_eq ▸ ((by fun_prop : Continuous fun s : ℝ ↦
    v₀ + s • w).closure_preimage_subset D) (closure_mono (fun _ (hs : _ ∈ T) ↦ hs.2)
      (csSup_mem_closure ⟨0, le_rfl, by simpa using interior_subset hv₀⟩ hT_bdd))
  have hv_not_int : v₀ + t • w ∉ interior D := fun hint ↦ by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp isOpen_interior (v₀ + t • w) hint
    have hmem : t + ε / (2 * ‖w‖) ∈ T := ⟨by positivity, interior_subset (hb (by
      rw [show v₀ + (t + ε / (2 * ‖w‖)) • w = (v₀ + t • w) + (ε / (2 * ‖w‖)) • w by module]
      exact add_half_smul_mem_ball hε hw_pos.ne'))⟩
    linarith [le_csSup hT_bdd hmem, show 0 < ε / (2 * ‖w‖) by positivity]
  exact ⟨t, ht_pos, hD_cl.frontier_eq ▸ ⟨hv_mem, hv_not_int⟩⟩

/-- For a pointed closed convex cone $D \subseteq \mathbb{R}^n$ ($n \ge 2$) with nonempty interior,
$\mathrm{frontier}(D) \cap \mathbb{S}^{n-1}$ is homeomorphic to $\mathbb{S}^{n-2}$. -/
theorem pointedCone_frontier_inter_sphere_homeomorph {n : ℕ} (hn : 2 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_cl : IsClosed D) (hD_conv : Convex ℝ D)
    (hD_cone : ∀ t : ℝ, 0 ≤ t → ∀ v ∈ D, t • v ∈ D) (hD_int : (interior D).Nonempty)
    (hD_pt : ∃ e : EuclideanSpace ℝ (Fin n), ∃ c₀ : ℝ,
      0 < c₀ ∧ ‖e‖ = 1 ∧ ∀ v ∈ D, c₀ * ‖v‖ ≤ ⟪e, v⟫) :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 ≃ₜ
      ↥(frontier D ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  obtain ⟨e, c₀, hc₀, he_norm, hD_pt⟩ := hD_pt; obtain ⟨v₀, hv₀⟩ := hD_int
  have hev₀_pos : 0 < ⟪e, v₀⟫ := lt_of_lt_of_le (mul_pos hc₀ (norm_pos_iff.mpr fun h0 ↦
    zero_notMem_interior_of_pointed hc₀ he_norm hD_pt (h0 ▸ hv₀))) (hD_pt v₀ (interior_subset hv₀))
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (Submodule.span ℝ ({e} : Set _))ᗮ
  let eV : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 1)) := ((stdOrthonormalBasis ℝ V).reindex (finCongr
    (add_left_cancel ((one_add_finrank_orthogonal_singleton_eq he_norm).trans
      (Nat.add_sub_of_le (Nat.le_of_succ_le hn)).symm)))).repr
  let Sfr := frontier D ∩ sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have : CompactSpace Sfr :=
    isCompact_iff_compactSpace.mp ((isCompact_sphere _ 1).inter_left isClosed_frontier)
  have hu_pos : ∀ {u}, u ∈ Sfr → c₀ ≤ ⟪e, u⟫ := fun {u} hu ↦ by
    have h1 := hD_pt u (hD_cl.closure_eq ▸ frontier_subset_closure hu.1)
    rwa [mem_sphere_zero_iff_norm.mp hu.2, mul_one] at h1
  have ht_pos : ∀ {u}, u ∈ Sfr → 0 < ⟪e, v₀⟫ / ⟪e, u⟫ :=
    fun hu ↦ div_pos hev₀_pos (lt_of_lt_of_le hc₀ (hu_pos hu))
  let w (u : EuclideanSpace ℝ (Fin n)) := (⟪e, v₀⟫ / ⟪e, u⟫) • u - v₀
  have hw_V : ∀ {u}, u ∈ Sfr → w u ∈ V := fun hu ↦
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by dsimp [w]; rw [inner_sub_right,
      real_inner_smul_right, div_mul_cancel₀ _ (lt_of_lt_of_le hc₀ (hu_pos hu)).ne', sub_self])
  have hw_ne : ∀ {u}, u ∈ Sfr → w u ≠ 0 := fun hu h0 ↦
    ((sub_eq_zero.mp h0) ▸ (smul_mem_frontier_iff_of_cone hD_cone (ht_pos hu)).mpr hu.1).2 hv₀
  let Φ : Sfr → sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 := fun u ↦
    ⟨eV ⟨‖w u.1‖⁻¹ • w u.1, V.smul_mem _ (hw_V u.2)⟩, mem_sphere_zero_iff_norm.mpr (by
      rw [eV.norm_map]; change ‖‖w u.1‖⁻¹ • w u.1‖ = 1
      exact norm_inv_smul (norm_pos_iff.mpr (hw_ne u.2)))⟩
  have hw_cont : Continuous (fun u : Sfr ↦ w u.1) := ((continuous_const.div ((innerSL ℝ
    e).continuous.comp continuous_subtype_val) (fun u ↦ (lt_of_lt_of_le hc₀
      (hu_pos u.2)).ne')).smul continuous_subtype_val).sub continuous_const
  have hΦ_cont : Continuous Φ := (eV.continuous.comp (((hw_cont.norm.inv₀ fun u ↦
    norm_ne_zero_iff.mpr (hw_ne u.2)).smul hw_cont).subtype_mk _)).subtype_mk _
  have hΦ_inj : Function.Injective Φ := fun u₁ u₂ hEq ↦ by
    have hw₁_p : 0 < ‖w u₁.1‖ := norm_pos_iff.mpr (hw_ne u₁.2); let c := ‖w u₁.1‖ / ‖w u₂.1‖
    have hc_pos : 0 < c := div_pos hw₁_p (norm_pos_iff.mpr (hw_ne u₂.2))
    have hw_rel : w u₁.1 = c • w u₂.1 := by
      simpa [c, div_eq_mul_inv, smul_smul, mul_inv_cancel₀ hw₁_p.ne'] using congrArg
        (‖w u₁.1‖ • ·) (congrArg Subtype.val (eV.injective (congrArg Subtype.val hEq)))
    have hfr_pt : ∀ u ∈ Sfr, v₀ + w u ∈ frontier D := fun u hu ↦
      (show v₀ + w u = (⟪e, v₀⟫ / ⟪e, u⟫) • u by dsimp [w]; module) ▸
        (smul_mem_frontier_iff_of_cone hD_cone (ht_pos hu)).mpr hu.1
    have hnot_lt {a b : Sfr} {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (hwab : w a.1 = r • w b.1) :
        False := (hfr_pt a.1 a.2).2 ((show (v₀ + w b.1) + (1 - r) • (-w b.1) = v₀ + w a.1 by
      rw [hwab]; module) ▸ hD_conv.add_smul_mem_interior
        (hD_cl.closure_eq ▸ frontier_subset_closure (hfr_pt b.1 b.2))
        (by simpa [add_assoc] using hv₀) ⟨sub_pos.mpr hr1, sub_le_self 1 hr.le⟩)
    have hc_eq : c = 1 := by_contra fun hc1 ↦ (lt_or_gt_of_ne hc1).elim
      (fun hlt ↦ hnot_lt hc_pos hlt hw_rel) (fun hgt ↦ hnot_lt (inv_pos.mpr hc_pos)
        (inv_lt_one_of_one_lt₀ hgt) (show w u₂.1 = c⁻¹ • w u₁.1 by
          rw [hw_rel, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]))
    have hsmul : (⟪e, v₀⟫ / ⟪e, u₁.1⟫) • u₁.1 = (⟪e, v₀⟫ / ⟪e, u₂.1⟫) • u₂.1 := by
      simpa [w] using congrArg (v₀ + ·) (by rw [hw_rel, hc_eq, one_smul] : w u₁.1 = w u₂.1)
    exact Subtype.ext (smul_right_injective _ (ht_pos u₂.2).ne' ((by
      simpa [norm_smul, Real.norm_of_nonneg (ht_pos u₁.2).le,
        Real.norm_of_nonneg (ht_pos u₂.2).le, mem_sphere_zero_iff_norm.mp u₁.2.2,
        mem_sphere_zero_iff_norm.mp u₂.2.2] using congrArg norm hsmul) ▸ hsmul))
  have hΦ_surj : Function.Surjective Φ := fun θ ↦ by
    let wV := eV.symm θ.1
    have hwV_norm : ‖(wV : EuclideanSpace ℝ (Fin n))‖ = 1 := by
      change ‖wV‖ = 1; rw [eV.symm.norm_map, mem_sphere_zero_iff_norm.mp θ.2]
    have hew : ⟪e, (wV : EuclideanSpace ℝ (Fin n))⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp wV.2
    obtain ⟨t, ht_pos, hy_fr⟩ := exists_pos_smul_mem_frontier_of_mem_interior hD_cl hc₀ hD_pt hv₀
      (fun h0 ↦ by simp [h0] at hwV_norm) hew
    let y := v₀ + t • (wV : EuclideanSpace ℝ (Fin n))
    have hy_in : ⟪e, y⟫ = ⟪e, v₀⟫ := by simp [y, inner_add_right, real_inner_smul_right, hew]
    have hy_pos : 0 < ‖y‖ :=
      norm_pos_iff.mpr fun h0 ↦ by rw [h0, inner_zero_right] at hy_in; linarith
    let u := ‖y‖⁻¹ • y
    have hdiv : ⟪e, v₀⟫ / ⟪e, u⟫ = ‖y‖ := by
      dsimp [u]; rw [real_inner_smul_right, hy_in]; field_simp [hev₀_pos.ne', hy_pos.ne']
    have hwu_eq : w u = t • (wV : EuclideanSpace ℝ (Fin n)) := by
      rw [show w u = (⟪e, v₀⟫ / ⟪e, u⟫) • u - v₀ from rfl, hdiv]
      simp [u, y, smul_smul, mul_inv_cancel₀ hy_pos.ne', mul_inv_cancel_left₀ hy_pos.ne']
    exact ⟨⟨u, unit_mem_frontier_inter_sphere hD_cone hy_fr hy_pos⟩, Subtype.ext (by
      dsimp [Φ]; rw [show (⟨‖w u‖⁻¹ • w u, _⟩ : V) = wV from Subtype.ext (by
        simp [hwu_eq, norm_smul, Real.norm_of_nonneg ht_pos.le, hwV_norm, smul_smul,
          inv_mul_cancel₀ ht_pos.ne'])]
      exact eV.apply_symm_apply θ.1)⟩
  exact ⟨((hΦ_cont.isClosedEmbedding hΦ_inj).isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr (Set.range_eq_univ.mpr hΦ_surj)).trans (Homeomorph.Set.univ _))).symm⟩

/-- $\mathrm{frontier}(D) \cap \mathbb{S}^{n-1}$ is an embedded $(n - 2)$-sphere for a pointed
closed convex cone $D \subseteq \mathbb{R}^n$ ($n \ge 2$) with nonempty interior. -/
theorem isEmbeddedSphereOfDim_pointedCone_frontier_inter_sphere {n : ℕ} (hn : 2 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_cl : IsClosed D) (hD_conv : Convex ℝ D)
    (hD_cone : ∀ t : ℝ, 0 ≤ t → ∀ v ∈ D, t • v ∈ D) (hD_int : (interior D).Nonempty)
    (hD_pt : ∃ e : EuclideanSpace ℝ (Fin n), ∃ c₀ : ℝ,
      0 < c₀ ∧ ‖e‖ = 1 ∧ ∀ v ∈ D, c₀ * ‖v‖ ≤ ⟪e, v⟫) :
    IsEmbeddedSphereOfDim (n - 1)
      (frontier D ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  isEmbeddedSphereOfDim_iff_nonempty_homeomorph.mpr
    (pointedCone_frontier_inter_sphere_homeomorph hn hD_cl hD_conv hD_cone hD_int hD_pt)

/-- $\mathrm{frontier}(D) \cap \mathbb{S}^{n-1}$ is connected for a pointed closed convex cone
$D \subseteq \mathbb{R}^n$ ($n \ge 3$) with nonempty interior. -/
theorem isConnected_pointedCone_frontier_inter_sphere {n : ℕ} (hn : 3 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_cl : IsClosed D) (hD_conv : Convex ℝ D)
    (hD_cone : ∀ t : ℝ, 0 ≤ t → ∀ v ∈ D, t • v ∈ D) (hD_int : (interior D).Nonempty)
    (hD_pt : ∃ e : EuclideanSpace ℝ (Fin n), ∃ c₀ : ℝ,
      0 < c₀ ∧ ‖e‖ = 1 ∧ ∀ v ∈ D, c₀ * ‖v‖ ≤ ⟪e, v⟫) :
    IsConnected (frontier D ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (isEmbeddedSphereOfDim_pointedCone_frontier_inter_sphere (by omega) hD_cl hD_conv hD_cone
    hD_int hD_pt).isConnected (by omega : 2 ≤ n - 1)

private lemma pointedCone_subset_of_frontier_inter_sphere_eq {n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin n))} (hD₁_cl : IsClosed D₁) (hD₁_conv : Convex ℝ D₁)
    (hD₁_cone : ∀ t : ℝ, 0 ≤ t → ∀ v ∈ D₁, t • v ∈ D₁) (hD₁_int : (interior D₁).Nonempty)
    (hD₁_pt : ∃ e : EuclideanSpace ℝ (Fin n), ∃ c₀ : ℝ,
      0 < c₀ ∧ ‖e‖ = 1 ∧ ∀ v ∈ D₁, c₀ * ‖v‖ ≤ ⟪e, v⟫)
    (hD₂_cl : IsClosed D₂) (hD₂_conv : Convex ℝ D₂)
    (hD₂_cone : ∀ t : ℝ, 0 ≤ t → ∀ v ∈ D₂, t • v ∈ D₂)
    (hfr : frontier D₁ ∩ sphere 0 1 = frontier D₂ ∩ sphere 0 1) : D₁ ⊆ D₂ := by
  obtain ⟨e, c₀, hc₀, he_norm, hpt⟩ := hD₁_pt
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (Submodule.span ℝ ({e} : Set _))ᗮ
  have : Nontrivial V := (@Module.finrank_pos_iff ℝ _ _ _ _ _).mp (by
    have := one_add_finrank_orthogonal_singleton_eq he_norm
    change 1 + Module.finrank ℝ V = n at this; omega)
  obtain ⟨wV, hwV_ne⟩ := exists_ne (0 : V); let w : EuclideanSpace ℝ (Fin n) := wV
  have hw_ne : w ≠ 0 := fun h0 ↦ hwV_ne (Subtype.ext h0)
  have hew : ⟪e, w⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp wV.2
  have hint_sub : interior D₁ ⊆ D₂ := fun v₀ hv₀ ↦ by
    have hev₀_pos : 0 < ⟪e, v₀⟫ := lt_of_lt_of_le (mul_pos hc₀ (norm_pos_iff.mpr fun h0 ↦
      zero_notMem_interior_of_pointed hc₀ he_norm hpt (h0 ▸ hv₀))) (hpt v₀ (interior_subset hv₀))
    obtain ⟨tP, _, hfrP⟩ :=
      exists_pos_smul_mem_frontier_of_mem_interior hD₁_cl hc₀ hpt hv₀ hw_ne hew
    obtain ⟨tN, _, hfrN⟩ := exists_pos_smul_mem_frontier_of_mem_interior hD₁_cl hc₀ hpt hv₀
      (neg_ne_zero.mpr hw_ne) (by rw [inner_neg_right, hew, neg_zero])
    have hmem_D₂ : ∀ {y}, y ∈ frontier D₁ → ⟪e, y⟫ = ⟪e, v₀⟫ → y ∈ D₂ := fun {y} hy_fr hy_in ↦ by
      have hy_pos : 0 < ‖y‖ :=
        norm_pos_iff.mpr fun h0 ↦ by rw [h0, inner_zero_right] at hy_in; linarith
      have hu := hfr ▸ unit_mem_frontier_inter_sphere hD₁_cone hy_fr hy_pos
      exact (show ‖y‖ • (‖y‖⁻¹ • y) = y by rw [smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]) ▸
        hD₂_cone ‖y‖ hy_pos.le _ (hD₂_cl.closure_eq ▸ frontier_subset_closure hu.1)
    have h1 : tP / (tP + tN) + tN / (tP + tN) = 1 := by rw [← add_div, div_self (by positivity)]
    have h0 : tN / (tP + tN) * tP - tP / (tP + tN) * tN = 0 := by ring
    have hcomb : (tP / (tP + tN)) • (v₀ + tN • (-w)) + (tN / (tP + tN)) • (v₀ + tP • w) = v₀ :=
      calc _ = (tP / (tP + tN) + tN / (tP + tN)) • v₀ +
          (tN / (tP + tN) * tP - tP / (tP + tN) * tN) • w := by module
        _ = v₀ := by rw [h1, h0, one_smul, zero_smul, add_zero]
    exact hcomb ▸ hD₂_conv (hmem_D₂ hfrN (by simp [inner_add_right, real_inner_smul_right, hew]))
      (hmem_D₂ hfrP (by simp [inner_add_right, real_inner_smul_right, hew]))
      (by positivity) (by positivity) h1
  exact fun x hx ↦ (closure_minimal hint_sub hD₂_cl)
    (((hD₁_conv.closure_interior_eq_closure_of_nonempty_interior hD₁_int).trans
      hD₁_cl.closure_eq).symm ▸ hx)

/-- A pointed closed convex cone $D \subseteq \mathbb{R}^n$ ($n \ge 2$) with nonempty interior is
uniquely determined by $\mathrm{frontier}(D) \cap \mathbb{S}^{n-1}$. -/
theorem pointedCone_eq_of_frontier_inter_sphere_eq {n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hD₁_cl : IsClosed D₁) (hD₁_conv : Convex ℝ D₁)
    (hD₁_cone : ∀ t : ℝ, 0 ≤ t → ∀ v ∈ D₁, t • v ∈ D₁) (hD₁_int : (interior D₁).Nonempty)
    (hD₁_pt : ∃ e : EuclideanSpace ℝ (Fin n), ∃ c₀ : ℝ,
      0 < c₀ ∧ ‖e‖ = 1 ∧ ∀ v ∈ D₁, c₀ * ‖v‖ ≤ ⟪e, v⟫)
    (hD₂_cl : IsClosed D₂) (hD₂_conv : Convex ℝ D₂)
    (hD₂_cone : ∀ t : ℝ, 0 ≤ t → ∀ v ∈ D₂, t • v ∈ D₂) (hD₂_int : (interior D₂).Nonempty)
    (hD₂_pt : ∃ e : EuclideanSpace ℝ (Fin n), ∃ c₀ : ℝ,
      0 < c₀ ∧ ‖e‖ = 1 ∧ ∀ v ∈ D₂, c₀ * ‖v‖ ≤ ⟪e, v⟫)
    (hfr : frontier D₁ ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =
      frontier D₂ ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : D₁ = D₂ :=
  Subset.antisymm
    (pointedCone_subset_of_frontier_inter_sphere_eq hn hD₁_cl hD₁_conv hD₁_cone hD₁_int hD₁_pt
      hD₂_cl hD₂_conv hD₂_cone hfr)
    (pointedCone_subset_of_frontier_inter_sphere_eq hn hD₂_cl hD₂_conv hD₂_cone hD₂_int hD₂_pt
      hD₁_cl hD₁_conv hD₁_cone hfr.symm)

/-! ### 3. Instantiations for `forwardVisualCone` and `dualVisualCone` -/

private lemma smul_mem_forwardVisualCone {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E}
    {x v : E} (hv : v ∈ forwardVisualCone K x) {s : ℝ} (hs : 0 ≤ s) :
    s • v ∈ forwardVisualCone K x := by
  obtain ⟨t, ht, z, hz, rfl⟩ := mem_forwardVisualCone_iff.mp hv
  exact mem_forwardVisualCone_iff.mpr ⟨s * t, mul_nonneg hs ht, z, hz, (mul_smul s t (z - x)).symm⟩

private lemma interior_forwardVisualCone_nonempty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsConvexBody K) (x : E) :
    (interior (forwardVisualCone K x)).Nonempty :=
  let ⟨p₀, hp₀⟩ := hK.nonempty_interior
  ⟨p₀ - x, (interior_forwardVisualCone_eq hK x).symm ▸
    ⟨1, zero_lt_one, p₀, hp₀, (one_smul _ _).symm⟩⟩

private lemma forwardVisualCone_pointed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : Set E} (hK : IsConvexBody K) {x : E}
    (hx : x ∉ K) :
    ∃ e : E, ∃ c₀ : ℝ, 0 < c₀ ∧ ‖e‖ = 1 ∧ ∀ v ∈ forwardVisualCone K x, c₀ * ‖v‖ ≤ ⟪e, v⟫ := by
  obtain ⟨φ, α, hφK, hφx⟩ := geometric_hahn_banach_closed_point hK.convex hK.isClosed hx
  let q := (InnerProductSpace.toDual ℝ E).symm φ
  have hq : ∀ w : E, ⟪q, w⟫ = φ w := fun _ ↦ InnerProductSpace.toDual_symm_apply
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr fun h0 ↦ by
    obtain ⟨k₀, hk₀⟩ := hK.nonempty
    have h2 := hq k₀; have h3 := hq x; rw [h0, inner_zero_left] at h2 h3; linarith [hφK k₀ hk₀]
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall x
  let M := max R 0 + 1; have hM : 0 < M := by positivity
  refine ⟨-(‖q‖⁻¹ • q), (φ x - α) / (‖q‖ * M), div_pos (sub_pos.mpr hφx) (by positivity),
    by rw [norm_neg]; exact norm_inv_smul hq_pos, fun v hv ↦ ?_⟩
  obtain ⟨t, ht, z, hz, rfl⟩ := mem_forwardVisualCone_iff.mp hv
  have hzx : ‖z - x‖ ≤ M := (dist_eq_norm z x ▸ mem_closedBall.mp (hR hz)).trans
    (by dsimp [M]; linarith [le_max_left R 0])
  have hinner : (φ x - α) / ‖q‖ ≤ ⟪-(‖q‖⁻¹ • q), z - x⟫ := by
    rw [inner_neg_left, real_inner_smul_left, hq, map_sub, neg_mul_eq_mul_neg, mul_comm,
      ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith [hφK z hz]) hq_pos.le
  rw [norm_smul, Real.norm_of_nonneg ht, real_inner_smul_right]
  calc ((φ x - α) / (‖q‖ * M)) * (t * ‖z - x‖) ≤ ((φ x - α) / (‖q‖ * M)) * (t * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzx ht) (by positivity)
    _ = t * ((φ x - α) / ‖q‖) := by field_simp
    _ ≤ t * ⟪-(‖q‖⁻¹ • q), z - x⟫ := mul_le_mul_of_nonneg_left hinner ht

/-- Spherical frontier section homeomorphism for `forwardVisualCone K x` ($n \ge 2$). -/
theorem frontier_forwardVisualCone_inter_sphere_homeomorph {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ K) :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 ≃ₜ
      ↥(frontier (forwardVisualCone K x) ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
  pointedCone_frontier_inter_sphere_homeomorph hn (isClosed_forwardVisualCone hK hx)
    (convex_forwardVisualCone hK.convex x) (fun _ ht _ hv ↦ smul_mem_forwardVisualCone hv ht)
    (interior_forwardVisualCone_nonempty hK x) (forwardVisualCone_pointed hK hx)

/-- $\mathrm{frontier}(\mathrm{forwardVisualCone}\;K\;x) \cap \mathbb{S}^{n-1}$ is an embedded
$(n - 2)$-sphere for $K \subseteq \mathbb{R}^n$ ($n \ge 2$) and $x \notin K$. -/
theorem isEmbeddedSphereOfDim_frontier_forwardVisualCone_inter_sphere {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ K) :
    IsEmbeddedSphereOfDim (n - 1)
      (frontier (forwardVisualCone K x) ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  isEmbeddedSphereOfDim_iff_nonempty_homeomorph.mpr
    (frontier_forwardVisualCone_inter_sphere_homeomorph hn hK hx)

/-- $\mathrm{frontier}(\mathrm{forwardVisualCone}\;K\;x) \cap \mathbb{S}^{n-1}$ is connected
for a convex body $K \subseteq \mathbb{R}^n$ ($n \ge 3$) and $x \notin K$. -/
theorem isConnected_frontier_forwardVisualCone_inter_sphere {n : ℕ} (hn : 3 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ K) :
    IsConnected
      (frontier (forwardVisualCone K x) ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (isEmbeddedSphereOfDim_frontier_forwardVisualCone_inter_sphere (by omega) hK hx).isConnected
    (by omega : 2 ≤ n - 1)

private lemma isClosed_dualVisualCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (x : E) : IsClosed (dualVisualCone K x) := by
  rw [show dualVisualCone K x = ⋂ z ∈ K, {u : E | ⟪u, z - x⟫ ≤ 0} by ext; simp]
  exact isClosed_biInter fun _ _ ↦
    isClosed_le (continuous_id.inner continuous_const) continuous_const

private lemma convex_dualVisualCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (x : E) : Convex ℝ (dualVisualCone K x) :=
  fun u₁ hu₁ u₂ hu₂ a b ha hb _ ↦ mem_dualVisualCone_iff.mpr fun z hz ↦ by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (mem_dualVisualCone_iff.mp hu₁ z hz))
      (mul_nonpos_of_nonneg_of_nonpos hb (mem_dualVisualCone_iff.mp hu₂ z hz))

private lemma smul_mem_dualVisualCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {x u : E} (hu : u ∈ dualVisualCone K x) {t : ℝ} (ht : 0 ≤ t) :
    t • u ∈ dualVisualCone K x := mem_dualVisualCone_iff.mpr fun z hz ↦ by
  rw [real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos ht (mem_dualVisualCone_iff.mp hu z hz)

private lemma mem_interior_dualVisualCone_of_forall_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hK : IsConvexBody K) {x u : E}
    (hu : ∀ z ∈ K, ⟪u, z - x⟫ < 0) : u ∈ interior (dualVisualCone K x) := by
  obtain ⟨k₀, hk₀, hk₀_max⟩ := hK.isCompact.exists_isMaxOn hK.nonempty
    (by fun_prop : ContinuousOn (fun z : E ↦ ⟪u, z - x⟫) K)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall x
  let B := max R 0 + 1; let r := (-⟪u, k₀ - x⟫) / (2 * B)
  have hM : 0 < -⟪u, k₀ - x⟫ := neg_pos.mpr (hu k₀ hk₀); have hB : 0 < B := by positivity
  refine mem_interior.mpr ⟨ball u r, fun v hv ↦ mem_dualVisualCone_iff.mpr fun z hz ↦ ?_,
    isOpen_ball, mem_ball_self (by positivity : 0 < r)⟩
  have hzx : ‖z - x‖ ≤ B := (dist_eq_norm z x ▸ mem_closedBall.mp (hR hz)).trans
    (by dsimp [B]; linarith [le_max_left R 0])
  have h1 : ⟪v, z - x⟫ = ⟪u, z - x⟫ + ⟪v - u, z - x⟫ := by rw [← inner_add_left, add_sub_cancel]
  have h2 : ⟪v - u, z - x⟫ ≤ r * B := (real_inner_le_norm _ _).trans (mul_le_mul
    (by rwa [mem_ball, dist_eq_norm] at hv : ‖v - u‖ < r).le hzx (norm_nonneg _) (by positivity))
  have h3 : ⟪u, z - x⟫ ≤ ⟪u, k₀ - x⟫ := hk₀_max hz
  linarith [h3, show r * B = (-⟪u, k₀ - x⟫) / 2 by dsimp [r]; field_simp]

private lemma interior_dualVisualCone_nonempty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : Set E} (hK : IsConvexBody K) {x : E}
    (hx : x ∉ K) : (interior (dualVisualCone K x)).Nonempty := by
  obtain ⟨φ, _, hφK, hφx⟩ := geometric_hahn_banach_closed_point hK.convex hK.isClosed hx
  exact ⟨(InnerProductSpace.toDual ℝ E).symm φ, mem_interior_dualVisualCone_of_forall_lt hK
    fun z hz ↦ by rw [InnerProductSpace.toDual_symm_apply, map_sub]; linarith [hφK z hz]⟩

private lemma dualVisualCone_pointed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : IsConvexBody K) {x : E} (hx : x ∉ K) :
    ∃ e : E, ∃ c₀ : ℝ, 0 < c₀ ∧ ‖e‖ = 1 ∧ ∀ u ∈ dualVisualCone K x, c₀ * ‖u‖ ≤ ⟪e, u⟫ := by
  obtain ⟨p₀, hp₀⟩ := hK.nonempty_interior
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀
  have hxp₀ : 0 < ‖x - p₀‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun hEq ↦ hx (hEq ▸ interior_subset hp₀))
  refine ⟨‖x - p₀‖⁻¹ • (x - p₀), (r / 2) / ‖x - p₀‖, by positivity,
    norm_inv_smul hxp₀, fun u hu ↦ ?_⟩
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hle := mem_dualVisualCone_iff.mp hu (p₀ + (r / (2 * ‖u‖)) • u)
      (interior_subset (hball (add_half_smul_mem_ball hr hu_pos.ne')))
    rw [show p₀ + (r / (2 * ‖u‖)) • u - x = -(x - p₀) + (r / (2 * ‖u‖)) • u by module,
      inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      show r / (2 * ‖u‖) * ‖u‖ ^ 2 = (r / 2) * ‖u‖ by field_simp, real_inner_comm] at hle
    rw [real_inner_smul_left, div_mul_eq_mul_div, div_le_iff₀ hxp₀]
    linarith [show ‖x - p₀‖ * (‖x - p₀‖⁻¹ * ⟪x - p₀, u⟫) = ⟪x - p₀, u⟫ by field_simp]

/-- Characterization of $\mathrm{frontier}(\mathrm{dualVisualCone}\;K\;x) \cap \mathbb{S}^{n-1}$ as
unit outward supporting normals of $K$ at $x$. -/
theorem frontier_dualVisualCone_inter_sphere_eq {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsConvexBody K) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ K) :
    frontier (dualVisualCone K x) ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =
      {u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        (∀ z ∈ K, ⟪u, z - x⟫ ≤ 0) ∧ ∃ k ∈ K, ⟪u, k - x⟫ = 0} := by
  ext u; simp only [mem_inter_iff, (isClosed_dualVisualCone K x).frontier_eq, mem_sdiff,
    mem_dualVisualCone_iff, mem_ofPred_eq]
  refine ⟨fun ⟨⟨hle, hnot⟩, hus⟩ ↦ ⟨hus, hle, ?_⟩,
    fun ⟨hus, hle, k, hkK, hkeq⟩ ↦ ⟨⟨hle, fun hint ↦ ?_⟩, hus⟩⟩
  · by_contra hno; push Not at hno
    exact hnot (mem_interior_dualVisualCone_of_forall_lt hK fun z hz ↦
      lt_of_le_of_ne (hle z hz) (hno z hz))
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hint
    have hkx_pos : 0 < ‖k - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun hEq ↦ hx (hEq ▸ hkK))
    have hv_le := mem_dualVisualCone_iff.mp
      (interior_subset (hball (add_half_smul_mem_ball hr hkx_pos.ne'))) k hkK
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hkeq, zero_add] at hv_le
    linarith [show 0 < (r / (2 * ‖k - x‖)) * ‖k - x‖ ^ 2 by positivity]

/-- $\mathrm{frontier}(\mathrm{dualVisualCone}\;K\;x) \cap \mathbb{S}^{n-1}$ is an embedded
$(n - 2)$-sphere for $K \subseteq \mathbb{R}^n$ ($n \ge 2$) and $x \notin K$. -/
theorem isEmbeddedSphereOfDim_frontier_dualVisualCone_inter_sphere {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ K) :
    IsEmbeddedSphereOfDim (n - 1)
      (frontier (dualVisualCone K x) ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  isEmbeddedSphereOfDim_pointedCone_frontier_inter_sphere hn (isClosed_dualVisualCone K x)
    (convex_dualVisualCone K x) (fun _ ht _ hu ↦ smul_mem_dualVisualCone hu ht)
    (interior_dualVisualCone_nonempty hK hx) (dualVisualCone_pointed hK hx)

/-- $\mathrm{frontier}(\mathrm{dualVisualCone}\;K\;x) \cap \mathbb{S}^{n-1}$ is connected
for a convex body $K \subseteq \mathbb{R}^n$ ($n \ge 3$) and $x \notin K$. -/
theorem isConnected_frontier_dualVisualCone_inter_sphere {n : ℕ} (hn : 3 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ K) :
    IsConnected
      (frontier (dualVisualCone K x) ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (isEmbeddedSphereOfDim_frontier_dualVisualCone_inter_sphere (by omega) hK hx).isConnected
    (by omega : 2 ≤ n - 1)

/-! ### 4. Opposite-nappe normal duality and partner uniqueness -/

private lemma frontier_neg_eq {E : Type*} [NormedAddCommGroup E] (s : Set E) :
    frontier (-s) = -(frontier s) := by
  simpa [Homeomorph.neg, image_neg_eq_neg] using ((Homeomorph.neg E).image_frontier s).symm

/-- **Opposite-nappe duality**: in dimension $n \ge 3$, if $x, y \notin K$ with $y \ne x$ satisfy
`supportDoubleCone K y = p +ᵥ supportDoubleCone K x`, then
`forwardVisualCone K y = -forwardVisualCone K x`. -/
theorem forwardVisualCone_eq_neg_of_supportDoubleCone_eq_vadd {n : ℕ} (hn : 3 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) {x y p : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ K) (hy : y ∉ K) (hyx : y ≠ x)
    (hC : supportDoubleCone K y = p +ᵥ supportDoubleCone K x) :
    forwardVisualCone K y = -forwardVisualCone K x := by
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; omega
  have hp_eq : p = y - x := eq_sub_of_supportDoubleCone_eq_vadd hdim hK hy hC
  let Dx := forwardVisualCone K x; let Dy := forwardVisualCone K y
  let S : Set (EuclideanSpace ℝ (Fin n)) := sphere 0 1; let Sx := frontier Dx ∩ S
  let Sy := frontier Dy ∩ S
  have hneg_inter : ∀ A : Set _, -(A ∩ S) = -A ∩ S := fun A ↦ by ext; simp [S]
  have hS_union : Sy ∪ -Sy = Sx ∪ -Sx := by
    have hm : ∀ {z}, z ∉ K → ∀ v, v ∈ frontier (forwardVisualCone K z) ∪
        -(frontier (forwardVisualCone K z)) ↔ z + v ∈ supportDoubleCone K z := fun hz v ↦ by
      rw [supportDoubleCone_eq_vadd_frontier hdim hK hz, mem_image]
      exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨w, hw, hwv⟩ ↦ (add_left_cancel hwv) ▸ hw⟩
    have hfr : frontier Dy ∪ -(frontier Dy) = frontier Dx ∪ -(frontier Dx) := by
      ext v; rw [hm hy, hm hx, hC, hp_eq, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
        show -(y - x) + (y + v) = x + v by module]
    simp only [Sy, Sx, hneg_inter, ← union_inter_distrib_right, hfr]
  obtain ⟨ex, c₀x, hc₀x, he_norm, hptx⟩ := forwardVisualCone_pointed hK hx
  have hDx_cl : IsClosed Dx := isClosed_forwardVisualCone hK hx
  have hdisj : Disjoint Sx (-Sx) := Set.disjoint_left.mpr fun u hu hnu ↦ by
    have hnorm := mem_sphere_zero_iff_norm.mp hu.2
    have h1 := hptx u (show u ∈ Dx from hDx_cl.closure_eq ▸ frontier_subset_closure hu.1)
    have h2 := hptx (-u)
      (show -u ∈ Dx from hDx_cl.closure_eq ▸ frontier_subset_closure (mem_neg.mp hnu).1)
    rw [hnorm, mul_one] at h1; rw [norm_neg, hnorm, mul_one, inner_neg_right] at h2; linarith
  have hcl (D : Set _) : IsClosed (frontier D ∩ S) := isClosed_frontier.inter isClosed_sphere
  have hanti {A : Set _} (hDis : Disjoint A (-A)) (hU : Sy ∪ -Sy = A ∪ -A) (hSub : Sy ⊆ A) :
      Sy = A := Subset.antisymm hSub fun u hu ↦ (hU ▸ Or.inl hu : u ∈ Sy ∪ -Sy).elim id
    fun huN ↦ (Set.disjoint_left.mp hDis hu (mem_neg.mpr (hSub (mem_neg.mp huN)))).elim
  have hEqCone {D₂ : Set (EuclideanSpace ℝ (Fin n))} (h2c : IsClosed D₂) (h2v : Convex ℝ D₂)
      (h2k : ∀ t : ℝ, 0 ≤ t → ∀ v ∈ D₂, t • v ∈ D₂) (h2i : (interior D₂).Nonempty)
      (h2p : ∃ e, ∃ c₀ : ℝ, 0 < c₀ ∧ ‖e‖ = 1 ∧ ∀ v ∈ D₂, c₀ * ‖v‖ ≤ ⟪e, v⟫)
      (hfr : Sy = frontier D₂ ∩ S) : Dy = D₂ :=
    pointedCone_eq_of_frontier_inter_sphere_eq (by omega) (isClosed_forwardVisualCone hK hy)
      (convex_forwardVisualCone hK.convex y) (fun _ ht _ hv ↦ smul_mem_forwardVisualCone hv ht)
      (interior_forwardVisualCone_nonempty hK y) (forwardVisualCone_pointed hK hy)
      h2c h2v h2k h2i h2p hfr
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed (hcl Dy)).mp
      (isConnected_frontier_forwardVisualCone_inter_sphere hn hK hy).isPreconnected
      Sx (-Sx) (hcl Dx) (hcl Dx).neg (hS_union ▸ subset_union_left) hdisj with hpos | hneg
  · exact absurd (eq_of_forwardVisualCone_eq hdim hK hx (hEqCone hDx_cl
      (convex_forwardVisualCone hK.convex x) (fun _ ht _ hv ↦ smul_mem_forwardVisualCone hv ht)
      (interior_forwardVisualCone_nonempty hK x) ⟨ex, c₀x, hc₀x, he_norm, hptx⟩
      (hanti hdisj hS_union hpos))) hyx
  · have hSy_eq : Sy = frontier (-Dx) ∩ S := by
      rw [frontier_neg_eq, show -(frontier Dx) ∩ S = -Sx from (hneg_inter _).symm]
      exact hanti (by simpa using hdisj.symm)
        (by simpa [neg_neg, union_comm] using hS_union) hneg
    have hneg_int : (interior (-Dx)).Nonempty :=
      let ⟨v₀, hv₀⟩ := interior_forwardVisualCone_nonempty hK x
      have h' : -(interior Dx) = interior (-Dx) := by
        simpa [Homeomorph.neg, image_neg_eq_neg] using (Homeomorph.neg _).image_interior Dx
      ⟨-v₀, by rw [← h', mem_neg, neg_neg]; exact hv₀⟩
    exact hEqCone hDx_cl.neg (convex_forwardVisualCone hK.convex x).neg (fun t ht v hv ↦ by
      rw [mem_neg, show -(t • v) = t • (-v) by module]
      exact smul_mem_forwardVisualCone (mem_neg.mp hv) ht) hneg_int
      ⟨-ex, c₀x, hc₀x, by simpa using he_norm, fun v hv ↦ by
        simpa [inner_neg_left, inner_neg_right, norm_neg] using hptx (-v) (mem_neg.mp hv)⟩ hSy_eq

/-- In dimension $n \ge 3$, an exterior point $x \notin K$ admits at most one distinct partner
$y \notin K$ whose support double-cone is a translate of `supportDoubleCone K x`. -/
theorem eq_of_supportDoubleCone_eq_vadd_of_ne {n : ℕ} (hn : 3 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K)
    {x y₁ y₂ p₁ p₂ : EuclideanSpace ℝ (Fin n)} (hx : x ∉ K) (hy₁ : y₁ ∉ K) (hy₂ : y₂ ∉ K)
    (hy₁x : y₁ ≠ x) (hy₂x : y₂ ≠ x)
    (hC₁ : supportDoubleCone K y₁ = p₁ +ᵥ supportDoubleCone K x)
    (hC₂ : supportDoubleCone K y₂ = p₂ +ᵥ supportDoubleCone K x) : y₁ = y₂ :=
  eq_of_forwardVisualCone_eq (by rw [finrank_euclideanSpace_fin]; omega) hK hy₂
    ((forwardVisualCone_eq_neg_of_supportDoubleCone_eq_vadd hn hK hx hy₁ hy₁x hC₁).trans
      (forwardVisualCone_eq_neg_of_supportDoubleCone_eq_vadd hn hK hx hy₂ hy₂x hC₂).symm)

/-- When $K$ is symmetric about $c$ in dimension $n \ge 3$, the unique distinct partner $y \notin K$
of $x \notin K$ under `supportDoubleCone K y = p +ᵥ supportDoubleCone K x` is $2c - x$. -/
theorem eq_sub_of_isSymmetricAbout_of_supportDoubleCone_eq_vadd {n : ℕ} (hn : 3 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K)
    {c x y p : EuclideanSpace ℝ (Fin n)} (hsym : IsSymmetricAbout c K) (hx : x ∉ K) (hy : y ∉ K)
    (hyx : y ≠ x) (hC : supportDoubleCone K y = p +ᵥ supportDoubleCone K x) : y = 2 • c - x := by
  have hsym' := isSymmetricAbout_iff_forall.mp hsym; obtain ⟨z, hz⟩ := hK.nonempty
  have hc_mem : c ∈ K := (show (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • (2 • c - z) = c by
      rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]; module) ▸
    hK.convex hz (hsym' z hz) (by norm_num) (by norm_num) (by norm_num)
  have hy₂_ne : 2 • c - x ≠ x := fun hEq ↦ hx ((smul_right_injective _ two_ne_zero (by
    rw [two_smul, show x + x = (2 • c - x) + x by nth_rw 1 [← hEq], sub_add_cancel,
      ← Nat.cast_smul_eq_nsmul ℝ]; norm_num : (2 : ℝ) • x = (2 : ℝ) • c)) ▸ hc_mem)
  exact eq_of_supportDoubleCone_eq_vadd_of_ne hn hK hx hy
    (fun hmem ↦ hx (by simpa using hsym' _ hmem)) hyx hy₂_ne hC
    (supportDoubleCone_isSymmetricAbout hsym x)

/-- Reflection across $\frac{x + y}{2}$ maps `supportDoubleCone K x` onto
`supportDoubleCone K y` when `supportDoubleCone K y = p +ᵥ supportDoubleCone K x` ($n \ge 3$). -/
theorem supportDoubleCone_eq_reflection_of_eq_vadd {n : ℕ} (hn : 3 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) {x y p : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ K) (hy : y ∉ K) (hyx : y ≠ x)
    (hC : supportDoubleCone K y = p +ᵥ supportDoubleCone K x) :
    (fun z ↦ (x + y) - z) '' supportDoubleCone K x = supportDoubleCone K y ∧
      (x + y = 0 → -supportDoubleCone K x = supportDoubleCone K y) := by
  have hneg := forwardVisualCone_eq_neg_of_supportDoubleCone_eq_vadd hn hK hx hy hyx hC
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; omega
  let F := frontier (forwardVisualCone K x) ∪ -(frontier (forwardVisualCone K x))
  have hF_neg : ∀ {v : EuclideanSpace ℝ (Fin n)}, v ∈ F → -v ∈ F := fun hv ↦
    hv.elim (fun h ↦ Or.inr (by simpa using h)) (fun h ↦ Or.inl (by simpa using h))
  have hCy : supportDoubleCone K y = (fun v ↦ y + v) '' F := by
    rw [supportDoubleCone_eq_vadd_frontier hdim hK hy, hneg, frontier_neg_eq, neg_neg, union_comm]
  have hrefl : (fun z ↦ (x + y) - z) '' supportDoubleCone K x = supportDoubleCone K y := by
    rw [supportDoubleCone_eq_vadd_frontier hdim hK hx, hCy]; ext w; simp only [mem_image]
    exact ⟨fun ⟨_, ⟨v, hvF, rfl⟩, hvw⟩ ↦ ⟨-v, hF_neg hvF, by rw [← hvw]; module⟩,
      fun ⟨v, hvF, hvw⟩ ↦ ⟨x + (-v), ⟨-v, hF_neg hvF, rfl⟩, by rw [← hvw]; module⟩⟩
  exact ⟨hrefl, fun hxy ↦ by simpa [hxy, image_neg_eq_neg] using hrefl⟩

end Papers.arxiv_2108_01732
