module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Roy, Satya Bagchi, Debmalya Sain,
   "Birkhoff-James orthogonality in complex Banach spaces and Bhatia-\v{S}emrl Theorem
   revisited", arXiv:2109.12775, https://arxiv.org/abs/2109.12775. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_12775.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Directional Orthogonality, Supporting Functionals, and Smoothness

This module formalizes Section 3 of Roy, Bagchi, and Sain, *Birkhoff-James orthogonality in
complex Banach spaces and Bhatia-Šemrl Theorem revisited* (`arXiv:2109.12775`), characterizing
directional orthogonality via norming functionals and characterizing smooth points and smooth
complex Banach spaces via orthogonality pairs $\mathcal{O}(x, y)$.

## Main declarations

* `Papers.arxiv_2109_12775.birkhoffOrthogonal_iff_exists_supportFunctional`: James's functional
  characterization of Birkhoff-James orthogonality over $\mathbb{C}$.
* `Papers.arxiv_2109_12775.dirOrthogonal_iff_exists_dirSupportFunctional`: Theorem 3.1.
* `Papers.arxiv_2109_12775.orthogonalityPairs_nonempty` and
  `neg_mem_orthogonalityPairs`: Remark 3.3.
* `Papers.arxiv_2109_12775.isSmoothPoint_iff_orthogonalityPairs`: Theorem 3.4.
* `Papers.arxiv_2109_12775.isSmoothSpace_iff_orthogonalityPairs`: Corollary 3.5.
* `Papers.arxiv_2109_12775.dirOrthogonal_set_smoothPoint`: Corollary 3.6.
* `Papers.arxiv_2109_12775.isSmoothSpace_of_innerProductSpace` and
  `dirOrthogonal_set_hilbert`: Corollary 3.7.

## Source correspondence

* Section 1.1 (`main.tex`, line 126): functional characterization of $x \perp_B y$.
* Section 3 (`main.tex`, lines 371–380): nonemptiness, convexity, and weak$^*$ compactness of
  $\mathsf{J}_\mu(x)$.
* Theorem 3.1 (`\label{functional Characterization}`, `main.tex`, lines 385–387).
* Definition 3.2 & Remark 3.3 (`\label{Orthogonality pair}`, `main.tex`, lines 448–459).
* Theorem 3.4 (`\label{smoothness characterization}`, `main.tex`, lines 463–465).
* Corollary 3.5 (`\label{smooth space}`, `main.tex`, lines 492–494).
* Corollary 3.6 (`\label{direction and smoothness}`, `main.tex`, lines 498–500).
* Corollary 3.7 (`\label{direction and Hilbert space}`, `main.tex`, lines 504–506).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_12775

open Complex Filter InnerProductSpace Metric Set Topology

section SupportingFunctionals

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- For nonzero `x`, `supportFunctionals x` (`\mathbb{J}(x)`) is nonempty. -/
theorem supportFunctionals_nonempty {x : X} (hx : x ≠ 0) :
    (supportFunctionals x).Nonempty := by
  obtain ⟨g, hg1, hgx⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.mpr hx)
  exact ⟨g, mem_supportFunctionals_iff.mpr ⟨hg1, hgx⟩⟩

/-- For nonzero `x` and any `μ : Circle`, `dirSupportFunctionals μ x` (`\mathsf{J}_\mu(x)`)
is nonempty. -/
theorem dirSupportFunctionals_nonempty (μ : Circle) {x : X} (hx : x ≠ 0) :
    (dirSupportFunctionals μ x).Nonempty := by
  obtain ⟨g, hg⟩ := supportFunctionals_nonempty hx
  rw [mem_supportFunctionals_iff] at hg
  refine ⟨(μ : ℂ) • g, mem_dirSupportFunctionals_iff.mpr ⟨?_, ?_⟩⟩
  · rw [norm_smul, Circle.norm_coe, one_mul, hg.1]
  · simp [hg.2]

/-- For nonzero `x` and `μ : Circle`, `dirSupportFunctionals μ x` is convex over `ℝ`. -/
theorem dirSupportFunctionals_convex (μ : Circle) {x : X} (hx : x ≠ 0) :
    Convex ℝ (dirSupportFunctionals μ x) := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  intro f₁ hf₁ f₂ hf₂ a b ha hb hab
  rw [mem_dirSupportFunctionals_iff] at hf₁ hf₂ ⊢
  have hval : (a • f₁ + b • f₂) x = (μ : ℂ) * (‖x‖ : ℂ) := by
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, Complex.real_smul, hf₁.2, hf₂.2]
    calc
      (a : ℂ) * ((μ : ℂ) * (‖x‖ : ℂ)) + (b : ℂ) * ((μ : ℂ) * (‖x‖ : ℂ))
        = ((a + b : ℝ) : ℂ) * ((μ : ℂ) * (‖x‖ : ℂ)) := by
            push_cast
            ring
      _ = (μ : ℂ) * (‖x‖ : ℂ) := by rw [hab, Complex.ofReal_one, one_mul]
  refine ⟨le_antisymm ?_ ?_, hval⟩
  · calc
      ‖a • f₁ + b • f₂‖ ≤ ‖a • f₁‖ + ‖b • f₂‖ := norm_add_le _ _
      _ = a * ‖f₁‖ + b * ‖f₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ = 1 := by rw [hf₁.1, hf₂.1]; linarith
  · have hle : ‖(a • f₁ + b • f₂) x‖ ≤ ‖a • f₁ + b • f₂‖ * ‖x‖ :=
      ContinuousLinearMap.le_opNorm _ x
    rw [hval, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hxpos)] at hle
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using hle) hxpos

/-- For nonzero `x` and `μ : Circle`, the weak$^*$ image of `dirSupportFunctionals μ x` in
`WeakDual ℂ X` is compact and connected. -/
theorem isCompact_and_isConnected_weakDual_dirSupportFunctionals (μ : Circle) {x : X}
    (hx : x ≠ 0) :
    IsCompact (StrongDual.toWeakDual '' dirSupportFunctionals μ x) ∧
      IsConnected (StrongDual.toWeakDual '' dirSupportFunctionals μ x) := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let K : Set (WeakDual ℂ X) := StrongDual.toWeakDual '' dirSupportFunctionals μ x
  have hK_eq :
      K = (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ X) 1) ∩
        {g : WeakDual ℂ X | g x = (μ : ℂ) * (‖x‖ : ℂ)} := by
    ext g
    simp only [K, mem_image, mem_dirSupportFunctionals_iff, mem_inter_iff, mem_preimage,
      mem_closedBall, dist_zero_right, mem_ofPred_eq]
    constructor
    · rintro ⟨f, ⟨hf1, hfx⟩, rfl⟩
      exact ⟨le_of_eq hf1, hfx⟩
    · rintro ⟨hg1, hgx⟩
      refine ⟨g.toStrongDual, ⟨le_antisymm hg1 ?_, hgx⟩, rfl⟩
      have hle : ‖g.toStrongDual x‖ ≤ ‖g.toStrongDual‖ * ‖x‖ :=
        ContinuousLinearMap.le_opNorm _ x
      change ‖g x‖ ≤ ‖g.toStrongDual‖ * ‖x‖ at hle
      rw [hgx, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hxpos)] at hle
      exact le_of_mul_le_mul_right (by simpa only [one_mul] using hle) hxpos
  have hK_cpt : IsCompact K := by
    rw [hK_eq]
    refine (WeakDual.isCompact_closedBall (0 : StrongDual ℂ X) 1).inter_right ?_
    exact isClosed_singleton.preimage (WeakDual.eval_continuous x)
  have hK_ne : K.Nonempty := (dirSupportFunctionals_nonempty μ hx).image _
  have hK_conv : Convex ℝ K := by
    simpa [K] using (dirSupportFunctionals_convex μ hx).linear_image
      (f := (StrongDual.toWeakDual (𝕜 := ℂ) (E := X)).toLinearMap.restrictScalars ℝ)
  exact ⟨hK_cpt, hK_conv.isConnected hK_ne⟩

/-- James's functional characterization of Birkhoff-James orthogonality (`main.tex`, line 126):
for $x \ne 0$, $x \perp_B y$ if and only if there exists $u^* \in \mathbb{J}(x)$ with
$u^*(y) = 0$. -/
theorem birkhoffOrthogonal_iff_exists_supportFunctional {x : X} (hx : x ≠ 0) (y : X) :
    BirkhoffOrthogonal x y ↔ ∃ u ∈ supportFunctionals x, u y = 0 := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  constructor
  · intro hB
    by_cases hy : y ∈ Submodule.span ℂ ({x} : Set X)
    · rw [Submodule.mem_span_singleton] at hy
      obtain ⟨c, rfl⟩ := hy
      have hc0 : c = 0 := by
        by_contra hc
        have h1 := birkhoffOrthogonal_iff.mp hB (-c⁻¹)
        have hvec : x + (-c⁻¹) • (c • x) = 0 := by
          rw [smul_smul, neg_mul, inv_mul_cancel₀ hc, neg_one_smul, add_neg_cancel]
        rw [hvec, norm_zero] at h1
        linarith
      subst hc0
      obtain ⟨u, hu⟩ := supportFunctionals_nonempty hx
      exact ⟨u, hu, by simp⟩
    · let p : Submodule ℂ X := Submodule.span ℂ ({x, y} : Set X)
      have hlin : LinearIndependent ℂ (![x, y] : Fin 2 → X) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at hg
        have hg1 : g 1 = 0 := by
          by_contra h1
          apply hy
          rw [Submodule.mem_span_singleton]
          refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
          have hsolve : y = (-(g 1)⁻¹ * g 0) • x := by
            calc
              y = (g 1)⁻¹ • (g 1 • y) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
              _ = (g 1)⁻¹ • (-(g 0 • x)) := by
                  congr 1
                  exact eq_neg_of_add_eq_zero_right hg
              _ = (-(g 1)⁻¹ * g 0) • x := by rw [smul_neg, smul_smul, neg_mul, ← neg_smul]
          exact hsolve.symm
        rw [hg1, zero_smul, add_zero] at hg
        have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hx
        intro i
        fin_cases i <;> assumption
      have hp_eq : p = Submodule.span ℂ (Set.range (![x, y] : Fin 2 → X)) := by
        simp [p, Matrix.range_cons, Matrix.range_empty, Set.pair_comm]
      let b : Module.Basis (Fin 2) ℂ (Submodule.span ℂ (Set.range (![x, y] : Fin 2 → X))) :=
        Module.Basis.span hlin
      let f₀ : p →ₗ[ℂ] ℂ :=
        (b.constr ℂ ![((‖x‖ : ℂ)), 0]).comp (LinearEquiv.ofEq p _ hp_eq).toLinearMap
      have hf₀_x : f₀ ⟨x, Submodule.subset_span (by simp)⟩ = (‖x‖ : ℂ) := by
        have h0 :
            (LinearEquiv.ofEq p _ hp_eq) ⟨x, Submodule.subset_span (by simp)⟩ = b 0 := by
          apply Subtype.ext
          simp [b, Module.Basis.span_apply]
        simp [f₀, h0]
      have hf₀_y : f₀ ⟨y, Submodule.subset_span (by simp)⟩ = 0 := by
        have h1 :
            (LinearEquiv.ofEq p _ hp_eq) ⟨y, Submodule.subset_span (by simp)⟩ = b 1 := by
          apply Subtype.ext
          simp [b, Module.Basis.span_apply]
        simp [f₀, h1]
      have hf₀_bound : ∀ z : p, ‖f₀ z‖ ≤ 1 * ‖z‖ := by
        intro z
        have hz_mem : (z : X) ∈ Submodule.span ℂ ({x, y} : Set X) := z.2
        rw [Submodule.mem_span_pair] at hz_mem
        obtain ⟨a, c, hac⟩ := hz_mem
        have hz_eq :
            z = a • ⟨x, Submodule.subset_span (by simp)⟩ +
              c • ⟨y, Submodule.subset_span (by simp)⟩ :=
          Subtype.ext hac.symm
        rw [hz_eq, map_add, map_smul, map_smul, hf₀_x, hf₀_y, smul_eq_mul, smul_eq_mul,
          mul_zero, add_zero, one_mul]
        by_cases ha : a = 0
        · simp [ha]
        · calc
            ‖a * (‖x‖ : ℂ)‖ = ‖a‖ * ‖x‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hxpos)]
            _ ≤ ‖a‖ * ‖x + (c / a) • y‖ :=
              mul_le_mul_of_nonneg_left (birkhoffOrthogonal_iff.mp hB (c / a)) (norm_nonneg a)
            _ = ‖a • (x + (c / a) • y)‖ := (norm_smul a _).symm
            _ = ‖a • x + c • y‖ := by
              rw [smul_add, smul_smul, mul_div_cancel₀ c ha]
            _ = ‖(a • (⟨x, Submodule.subset_span (by simp)⟩ : p) +
                  c • (⟨y, Submodule.subset_span (by simp)⟩ : p) : p)‖ := rfl
      let g₀ : StrongDual ℂ p := f₀.mkContinuous 1 hf₀_bound
      obtain ⟨u, hu_ext, hu_norm⟩ := exists_extension_norm_eq p g₀
      have hu_x : u x = (‖x‖ : ℂ) := by
        simpa [g₀, hf₀_x] using hu_ext ⟨x, Submodule.subset_span (by simp)⟩
      have hu_y : u y = 0 := by
        simpa [g₀, hf₀_y] using hu_ext ⟨y, Submodule.subset_span (by simp)⟩
      have hu1 : ‖u‖ = 1 := by
        refine le_antisymm ?_ ?_
        · rw [hu_norm]
          exact LinearMap.mkContinuous_norm_le _ zero_le_one _
        · have hle := ContinuousLinearMap.le_opNorm u x
          rw [hu_x, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hxpos)] at hle
          exact le_of_mul_le_mul_right (by simpa only [one_mul] using hle) hxpos
      exact ⟨u, mem_supportFunctionals_iff.mpr ⟨hu1, hu_x⟩, hu_y⟩
  · rintro ⟨u, hu, huy⟩
    rw [birkhoffOrthogonal_iff]
    intro c
    rw [mem_supportFunctionals_iff] at hu
    calc
      ‖x‖ = ‖(‖x‖ : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hxpos)]
      _ = ‖u (x + c • y)‖ := by simp [hu.2, huy]
      _ ≤ ‖u‖ * ‖x + c • y‖ := ContinuousLinearMap.le_opNorm u _
      _ = ‖x + c • y‖ := by rw [hu.1, one_mul]

end SupportingFunctionals

section Theorem3_1

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma dirOrthogonal_unit_iff_exists_dirSupportFunctional
    {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (μ : Circle) :
    DirOrthogonal μ x y ↔ ∃ u ∈ dirSupportFunctionals μ x, (u y).re = 0 := by
  have hx_ne : x ≠ 0 := by
    rintro rfl
    simp at hx
  constructor
  · intro hdir
    by_contra hnone
    push Not at hnone
    let K : Set (WeakDual ℂ X) := StrongDual.toWeakDual '' dirSupportFunctionals μ x
    obtain ⟨hK_cpt, hK_conn⟩ := isCompact_and_isConnected_weakDual_dirSupportFunctionals μ hx_ne
    let φ : WeakDual ℂ X → ℝ := fun g ↦ (g y).re
    have hφ_cont : Continuous φ := Complex.continuous_re.comp (WeakDual.eval_continuous y)
    let W : Set ℝ := φ '' K
    have hW_cpt : IsCompact W := hK_cpt.image hφ_cont
    have hW_conn : IsConnected W := IsConnected.image hK_conn φ hφ_cont.continuousOn
    have h0_not_W : (0 : ℝ) ∉ W := by
      rintro ⟨g, ⟨u, hu, rfl⟩, h0⟩
      exact hnone u hu h0
    have hsign : (∀ w ∈ W, 0 < w) ∨ (∀ w ∈ W, w < 0) := by
      by_contra hmixed
      push Not at hmixed
      obtain ⟨⟨w₁, hw₁, hw₁_le⟩, ⟨w₂, hw₂, hw₂_ge⟩⟩ := hmixed
      have hw₁_lt : w₁ < 0 := lt_of_le_of_ne hw₁_le (fun h ↦ h0_not_W (h ▸ hw₁))
      have hw₂_gt : 0 < w₂ := lt_of_le_of_ne hw₂_ge (fun h ↦ h0_not_W (h.symm ▸ hw₂))
      have h0_mem : (0 : ℝ) ∈ W :=
        hW_conn.isPreconnected.Icc_subset hw₁ hw₂ ⟨le_of_lt hw₁_lt, le_of_lt hw₂_gt⟩
      exact h0_not_W h0_mem
    suffices hpos_case :
        ∀ (y' : X), ‖y'‖ = 1 → DirOrthogonal μ x y' →
          (∀ p ∈ dirSupportFunctionals μ x, 0 < (p y').re) → False by
      rcases hsign with hpos | hneg
      · exact hpos_case y hy hdir (fun p hp ↦ hpos (φ (StrongDual.toWeakDual p))
          ⟨StrongDual.toWeakDual p, ⟨p, hp, rfl⟩, rfl⟩)
      · refine hpos_case (-y) (by simpa using hy) (dirOrthogonal_neg_right_iff.mpr hdir) ?_
        intro p hp
        have hlt := hneg (φ (StrongDual.toWeakDual p))
          ⟨StrongDual.toWeakDual p, ⟨p, hp, rfl⟩, rfl⟩
        change (p y).re < 0 at hlt
        simp [hlt]
    intro y' hy' hdir' hpos'
    let W' : Set ℝ := (fun g : WeakDual ℂ X ↦ (g y').re) '' K
    have hW'_cpt : IsCompact W' :=
      hK_cpt.image (Complex.continuous_re.comp (WeakDual.eval_continuous y'))
    have hW'_ne : W'.Nonempty := hK_conn.nonempty.image _
    set m : ℝ := sInf W'
    have hm_mem : m ∈ W' := hW'_cpt.sInf_mem hW'_ne
    obtain ⟨g_m, ⟨p_m, hp_m, rfl⟩, hm_eq⟩ := hm_mem
    have hm_pos : 0 < m := hm_eq ▸ hpos' p_m hp_m
    set lam : ℝ := min (1 / 2) (m / 2)
    have hlam_pos : 0 < lam := lt_min (by norm_num) (half_pos hm_pos)
    have hlam_lt1 : lam < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hlam_bound : ∀ p ∈ dirSupportFunctionals μ x, lam < (p y').re := by
      intro p hp
      have hmem : (p y').re ∈ W' := ⟨StrongDual.toWeakDual p, ⟨p, hp, rfl⟩, rfl⟩
      have hm_le : m ≤ (p y').re := csInf_le hW'_cpt.bddBelow hmem
      have hlam_lt_m : lam < m := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hm_pos)
      exact lt_of_lt_of_le hlam_lt_m hm_le
    let G : Set (StrongDual ℂ X) :=
      {f : StrongDual ℂ X | f ∈ Metric.sphere (0 : StrongDual ℂ X) 1 ∧
        ((μ : ℂ) * star (f x) * f y').re ≤ lam / 2}
    have hex_eps : ∃ eps : ℝ, 0 < eps ∧ eps < 1 / 2 ∧ ∀ f ∈ G, ‖f x‖ < 1 - 2 * eps := by
      by_contra hno_eps
      push Not at hno_eps
      let B : Set (WeakDual ℂ X) :=
        WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ X) 1
      have hB_cpt : IsCompact B := WeakDual.isCompact_closedBall (0 : StrongDual ℂ X) 1
      let F : ℕ → Set (WeakDual ℂ X) := fun n ↦
        {g : WeakDual ℂ X | 1 - 1 / ((n : ℝ) + 2) ≤ ‖g x‖ ∧
          ((μ : ℂ) * star (g x) * g y').re ≤ lam / 2}
      have hF_closed : ∀ n : ℕ, IsClosed (F n) := by
        intro n
        change IsClosed ({g : WeakDual ℂ X | 1 - 1 / ((n : ℝ) + 2) ≤ ‖g x‖} ∩
          {g : WeakDual ℂ X | ((μ : ℂ) * star (g x) * g y').re ≤ lam / 2})
        refine (isClosed_le continuous_const
          (continuous_norm.comp (WeakDual.eval_continuous (𝕜 := ℂ) x))).inter ?_
        refine isClosed_le ?_ continuous_const
        refine Complex.continuous_re.comp ?_
        exact (continuous_const.mul (Complex.continuous_conj.comp
          (WeakDual.eval_continuous (𝕜 := ℂ) x))).mul (WeakDual.eval_continuous (𝕜 := ℂ) y')
      have hF_inter_ne : ∀ s : Finset ℕ, (B ∩ ⋂ i ∈ s, F i).Nonempty := by
        intro s
        set N : ℕ := s.sup id
        set eps_N : ℝ := 1 / (2 * ((N : ℝ) + 2))
        have heps_pos : 0 < eps_N := by positivity
        have heps_lt : eps_N < 1 / 2 := by
          dsimp [eps_N]
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith
        obtain ⟨f, hfG, hf_norm⟩ := hno_eps eps_N heps_pos heps_lt
        refine ⟨StrongDual.toWeakDual f, ?_, ?_⟩
        · simp [B, mem_sphere_zero_iff_norm.mp hfG.1]
        · simp only [mem_iInter]
          intro i hi
          have hi_le : (i : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.le_sup (f := id) hi)
          have hstep : 1 - 1 / ((i : ℝ) + 2) ≤ 1 - 2 * eps_N := by
            have h2eps : 2 * eps_N = 1 / ((N : ℝ) + 2) := by
              dsimp [eps_N]
              field_simp
            rw [h2eps]
            have hdiv : 1 / ((N : ℝ) + 2) ≤ 1 / ((i : ℝ) + 2) :=
              one_div_le_one_div_of_le (by positivity) (by linarith)
            linarith
          exact ⟨le_trans hstep hf_norm, hfG.2⟩
      obtain ⟨g₀, hg₀B, hg₀F⟩ := hB_cpt.inter_iInter_nonempty F hF_closed hF_inter_ne
      set f₀ : StrongDual ℂ X := g₀.toStrongDual
      have hf₀_le1 : ‖f₀‖ ≤ 1 := by
        simpa [B, f₀] using hg₀B
      have hf₀x_le1 : ‖f₀ x‖ ≤ 1 := by
        calc
          ‖f₀ x‖ ≤ ‖f₀‖ * ‖x‖ := ContinuousLinearMap.le_opNorm f₀ x
          _ ≤ 1 * 1 := mul_le_mul hf₀_le1 (le_of_eq hx) (norm_nonneg x) zero_le_one
          _ = 1 := mul_one 1
      have hf₀x_norm : ‖f₀ x‖ = 1 := by
        refine le_antisymm hf₀x_le1 ?_
        by_contra hlt1
        push Not at hlt1
        have hgap : 0 < 1 - ‖f₀ x‖ := sub_pos.mpr hlt1
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ‖f₀ x‖))
        have hn_pos : 0 < (n : ℝ) + 2 := by positivity
        have h1 : 1 / ((n : ℝ) + 2) < 1 - ‖f₀ x‖ := by
          rw [div_lt_iff₀ hn_pos]
          have hmul : 1 < ((n : ℝ)) * (1 - ‖f₀ x‖) := (div_lt_iff₀ hgap).mp hn
          nlinarith
        have hmem_n := (mem_iInter.mp hg₀F n).1
        change 1 - 1 / ((n : ℝ) + 2) ≤ ‖f₀ x‖ at hmem_n
        linarith
      have hf₀_norm : ‖f₀‖ = 1 := by
        refine le_antisymm hf₀_le1 ?_
        have hle := ContinuousLinearMap.le_opNorm f₀ x
        rw [hf₀x_norm, hx, mul_one] at hle
        exact hle
      let p₀ : StrongDual ℂ X := ((μ : ℂ) * star (f₀ x)) • f₀
      have hp₀_mem : p₀ ∈ dirSupportFunctionals μ x := by
        rw [mem_dirSupportFunctionals_iff]
        refine ⟨?_, ?_⟩
        · rw [norm_smul, norm_mul, Circle.norm_coe, norm_star, hf₀x_norm, hf₀_norm]
          norm_num
        · simp only [p₀, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hx,
            Complex.ofReal_one, mul_one]
          calc
            (μ : ℂ) * star (f₀ x) * f₀ x = (μ : ℂ) * (f₀ x * star (f₀ x)) := by ring
            _ = (μ : ℂ) * ((Complex.normSq (f₀ x) : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.mul_conj]
            _ = (μ : ℂ) := by
              rw [← Complex.sq_norm, hf₀x_norm]
              norm_num
      have hp₀_le : (p₀ y').re ≤ lam / 2 := by
        have hmem0 := (mem_iInter.mp hg₀F 0).2
        simpa [p₀, f₀, mul_assoc] using hmem0
      linarith [hlam_bound p₀ hp₀_mem]
    obtain ⟨eps, heps_pos, heps_lt, hG_bound⟩ := hex_eps
    set eps₀ : ℝ := min (lam / 4) (eps / 2)
    have heps₀_pos : 0 < eps₀ := lt_min (by linarith) (half_pos heps_pos)
    have heps₀_lt_eps : eps₀ < eps := lt_of_le_of_lt (min_le_right _ _) (half_lt_self heps_pos)
    have heps₀_lt_lam : eps₀ < lam := by
      have : eps₀ ≤ lam / 4 := min_le_left _ _
      linarith
    set delta₀ : ℝ := min (eps / 2) (eps₀ * (lam - eps₀) / 2)
    have hdelta₀_pos : 0 < delta₀ :=
      lt_min (half_pos heps_pos) (half_pos (mul_pos heps₀_pos (sub_pos.mpr heps₀_lt_lam)))
    have hdelta₀_lt_eps : delta₀ < eps := lt_of_le_of_lt (min_le_left _ _) (half_lt_self heps_pos)
    have hdelta₀_lt1 : delta₀ < 1 := by linarith
    let z : X := x - ((eps₀ : ℂ) * (μ : ℂ)) • y'
    have hdual_bound : ∀ f ∈ Metric.sphere (0 : StrongDual ℂ X) 1, ‖f z‖ ≤ 1 - delta₀ := by
      intro f hf1
      rw [mem_sphere_zero_iff_norm] at hf1
      by_cases hfG : f ∈ G
      · have hfx_lt := hG_bound f hfG
        have hfy_le : ‖f y'‖ ≤ 1 := by
          calc
            ‖f y'‖ ≤ ‖f‖ * ‖y'‖ := ContinuousLinearMap.le_opNorm f y'
            _ = 1 := by rw [hf1, hy', mul_one]
        refine le_of_lt ?_
        calc
          ‖f z‖ = ‖f x - ((eps₀ : ℂ) * (μ : ℂ)) * f y'‖ := by simp [z]
          _ ≤ ‖f x‖ + ‖((eps₀ : ℂ) * (μ : ℂ)) * f y'‖ := norm_sub_le _ _
          _ = ‖f x‖ + eps₀ * ‖f y'‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (le_of_lt heps₀_pos), Circle.norm_coe, mul_one]
          _ ≤ ‖f x‖ + eps₀ * 1 := by gcongr
          _ < (1 - 2 * eps) + eps := by linarith
          _ ≤ 1 - delta₀ := by linarith
      · have hnot_re : lam / 2 < ((μ : ℂ) * star (f x) * f y').re := by
          by_contra hle
          push Not at hle
          exact hfG ⟨mem_sphere_zero_iff_norm.mpr hf1, hle⟩
        have hfx_le : ‖f x‖ ≤ 1 := by
          calc
            ‖f x‖ ≤ ‖f‖ * ‖x‖ := ContinuousLinearMap.le_opNorm f x
            _ = 1 := by rw [hf1, hx, mul_one]
        have hfy_le : ‖f y'‖ ≤ 1 := by
          calc
            ‖f y'‖ ≤ ‖f‖ * ‖y'‖ := ContinuousLinearMap.le_opNorm f y'
            _ = 1 := by rw [hf1, hy', mul_one]
        have hsq_expand :
            ‖f z‖ ^ 2 =
              ‖f x‖ ^ 2 + eps₀ ^ 2 * ‖f y'‖ ^ 2 -
                2 * eps₀ * ((μ : ℂ) * star (f x) * f y').re := by
          have hfz : f z = f x - ((eps₀ : ℂ) * (μ : ℂ)) * f y' := by simp [z]
          rw [hfz, Complex.sq_norm, Complex.normSq_sub]
          have h1 : Complex.normSq (((eps₀ : ℂ) * (μ : ℂ)) * f y') = eps₀ ^ 2 * ‖f y'‖ ^ 2 := by
            rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, ← Complex.sq_norm,
              Circle.norm_coe, ← Complex.sq_norm]
            ring
          have h2 :
              2 * (f x * (starRingEnd ℂ) (((eps₀ : ℂ) * (μ : ℂ)) * f y')).re =
                2 * eps₀ * ((μ : ℂ) * star (f x) * f y').re := by
            have hconj_eq :
                (f x * (starRingEnd ℂ) (((eps₀ : ℂ) * (μ : ℂ)) * f y')).re =
                  (((eps₀ : ℂ) * (μ : ℂ)) * f y' * (starRingEnd ℂ) (f x)).re := by
              rw [← Complex.conj_re]
              simp [mul_comm, mul_left_comm]
            rw [hconj_eq]
            have hmul_eq :
                ((eps₀ : ℂ) * (μ : ℂ)) * f y' * (starRingEnd ℂ) (f x) =
                  (eps₀ : ℂ) * ((μ : ℂ) * star (f x) * f y') := by
              rw [Complex.star_def]
              ring
            rw [hmul_eq, Complex.re_ofReal_mul]
            ring
          rw [← Complex.sq_norm, h1, h2]
        have hsq_lt : ‖f z‖ ^ 2 ≤ (1 - delta₀) ^ 2 := by
          have hfx_sq : ‖f x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (f x)]
          have hfy_sq : ‖f y'‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (f y')]
          have hquad : ‖f z‖ ^ 2 < 1 + eps₀ ^ 2 - lam * eps₀ := by
            nlinarith
          have hdelta_bound : 1 + eps₀ ^ 2 - lam * eps₀ ≤ (1 - delta₀) ^ 2 := by
            have h1 : delta₀ ≤ eps₀ * (lam - eps₀) / 2 := min_le_right _ _
            have h2 : delta₀ ^ 2 ≥ 0 := sq_nonneg delta₀
            nlinarith
          linarith
        nlinarith [norm_nonneg (f z)]
    obtain ⟨g_z, hg_z_norm, hg_z_val⟩ := exists_dual_vector'' ℂ z
    have hz_lt1 : ‖z‖ < 1 := by
      by_cases hg0 : ‖g_z‖ = 0
      · have hg_zero : g_z = 0 := norm_eq_zero.mp hg0
        rw [hg_zero, zero_apply] at hg_z_val
        have hre0 : (0 : ℝ) = ‖z‖ := by simpa using congrArg Complex.re hg_z_val
        linarith
      · have hg_pos : 0 < ‖g_z‖ := lt_of_le_of_ne (norm_nonneg g_z) (Ne.symm hg0)
        set f_unit : StrongDual ℂ X := ‖g_z‖⁻¹ • g_z
        have hf_unit_norm : f_unit ∈ Metric.sphere (0 : StrongDual ℂ X) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos hg_pos, inv_mul_cancel₀ hg0]
        have hle := hdual_bound f_unit hf_unit_norm
        have hf_val : ‖f_unit z‖ = ‖g_z‖⁻¹ * ‖z‖ := by
          simp [f_unit, hg_z_val]
        rw [hf_val] at hle
        have hz_le : ‖z‖ ≤ ‖g_z‖ * (1 - delta₀) := by
          rw [inv_mul_le_iff₀ hg_pos] at hle
          exact hle
        have : ‖g_z‖ * (1 - delta₀) ≤ 1 * (1 - delta₀) :=
          mul_le_mul_of_nonneg_right hg_z_norm (by linarith)
        linarith
    have hcontra := dirOrthogonal_iff.mp hdir' (-eps₀)
    have hz_eq : x + (((-eps₀ : ℝ) : ℂ) * (μ : ℂ)) • y' = z := by
      simp [z, sub_eq_add_neg, neg_mul]
    rw [hz_eq, hx] at hcontra
    linarith
  · rintro ⟨u, hu, huy⟩
    rw [dirOrthogonal_iff]
    intro t
    rw [mem_dirSupportFunctionals_iff] at hu
    have hre_le : ‖x‖ ≤ ‖(‖x‖ : ℂ) + (t : ℂ) * u y‖ := by
      calc
        ‖x‖ = ‖x‖ + t * (u y).re := by rw [huy, mul_zero, add_zero]
        _ = ((‖x‖ : ℂ) + (t : ℂ) * u y).re := by simp
        _ ≤ ‖(‖x‖ : ℂ) + (t : ℂ) * u y‖ := Complex.re_le_norm _
    have hnorm_eq : ‖u (x + ((t : ℂ) * (μ : ℂ)) • y)‖ = ‖(‖x‖ : ℂ) + (t : ℂ) * u y‖ := by
      have hu_apply :
          u (x + ((t : ℂ) * (μ : ℂ)) • y) = (μ : ℂ) * ((‖x‖ : ℂ) + (t : ℂ) * u y) := by
        simp only [map_add, map_smul, hu.2, smul_eq_mul]
        ring
      rw [hu_apply, norm_mul, Circle.norm_coe, one_mul]
    calc
      ‖x‖ ≤ ‖u (x + ((t : ℂ) * (μ : ℂ)) • y)‖ := hnorm_eq ▸ hre_le
      _ ≤ ‖u‖ * ‖x + ((t : ℂ) * (μ : ℂ)) • y‖ := ContinuousLinearMap.le_opNorm u _
      _ = ‖x + ((t : ℂ) * (μ : ℂ)) • y‖ := by rw [hu.1, one_mul]

/-- **Theorem 3.1**: let $X$ be a complex Banach space,
$x, y \in X$ be nonzero vectors, and $\mu \in S^1$. Then $x \perp_\mu y$ if and only if there
exists $u^* \in \mathsf{J}_\mu(x)$ such that $\mathrm{Re}\, u^*(y) = 0$. -/
theorem dirOrthogonal_iff_exists_dirSupportFunctional {x y : X} (hx : x ≠ 0) (hy : y ≠ 0)
    (μ : Circle) :
    DirOrthogonal μ x y ↔ ∃ u ∈ dirSupportFunctionals μ x, (u y).re = 0 := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set x₁ : X := ‖x‖⁻¹ • x
  set y₁ : X := ‖y‖⁻¹ • y
  have hx₁ : ‖x₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hxpos, inv_mul_cancel₀ (ne_of_gt hxpos)]
  have hy₁ : ‖y₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hypos, inv_mul_cancel₀ (ne_of_gt hypos)]
  have hdir_iff : DirOrthogonal μ x y ↔ DirOrthogonal μ x₁ y₁ :=
    (dirOrthogonal_smul_real_iff (inv_ne_zero (ne_of_gt hxpos))
      (inv_ne_zero (ne_of_gt hypos))).symm
  rw [hdir_iff, dirOrthogonal_unit_iff_exists_dirSupportFunctional hx₁ hy₁ μ]
  refine exists_congr fun u ↦ and_congr ?_ ?_
  · simp only [mem_dirSupportFunctionals_iff, hx₁, Complex.ofReal_one, mul_one]
    refine and_congr_right fun _ ↦ ?_
    have hux₁ : u x₁ = ((‖x‖⁻¹ : ℝ) : ℂ) * u x := by
      rw [show x₁ = ‖x‖⁻¹ • x from rfl, u.map_smul_of_tower, Complex.real_smul]
    rw [hux₁]
    constructor
    · intro h
      have hmul : (‖x‖ : ℂ) * (((‖x‖⁻¹ : ℝ) : ℂ) * u x) = (‖x‖ : ℂ) * (μ : ℂ) :=
        congrArg (fun z : ℂ ↦ (‖x‖ : ℂ) * z) h
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hxpos),
        Complex.ofReal_one, one_mul, mul_comm (‖x‖ : ℂ) (μ : ℂ)] at hmul
      exact hmul
    · intro h
      rw [h, mul_comm (μ : ℂ) (‖x‖ : ℂ), ← mul_assoc, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (ne_of_gt hxpos), Complex.ofReal_one, one_mul]
  · have huy₁ : (u y₁).re = ‖y‖⁻¹ * (u y).re := by
      rw [show y₁ = ‖y‖⁻¹ • y from rfl, u.map_smul_of_tower, Complex.real_smul,
        Complex.re_ofReal_mul]
    rw [huy₁]
    exact mul_eq_zero_iff_left (inv_ne_zero (ne_of_gt hypos))

end Theorem3_1

section SmoothnessCharacterization

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- **Remark 3.3 (Symmetry)** (`main.tex`, line 458): if $(\mu, x^*) \in \mathcal{O}(x, y)$,
then $(-\mu, -x^*) \in \mathcal{O}(x, y)$. -/
theorem neg_mem_orthogonalityPairs {x y : X} {μ : Circle} {f : StrongDual ℂ X}
    (h : (μ, f) ∈ orthogonalityPairs x y) :
    (-μ, -f) ∈ orthogonalityPairs x y := by
  rw [mem_orthogonalityPairs_iff] at h ⊢
  simp [h.1, h.2.1, h.2.2]

/-- **Remark 3.3 (Nonemptiness)** (`main.tex`, line 458): for any nonzero $x \in X$ and any
$y \in X$, $\mathcal{O}(x, y)$ is nonempty (and has at least two elements). -/
theorem orthogonalityPairs_nonempty {x : X} (hx : x ≠ 0) (y : X) :
    (orthogonalityPairs x y).Nonempty := by
  by_cases hy : y = 0
  · subst hy
    obtain ⟨f, hf⟩ := supportFunctionals_nonempty hx
    rw [mem_supportFunctionals_iff] at hf
    refine ⟨(1, f), mem_orthogonalityPairs_iff.mpr ⟨hf.1, by simp [hf.2], by simp⟩⟩
  · obtain ⟨μ, hdir⟩ := exists_dirOrthogonal x y
    obtain ⟨u, hu, huy⟩ := (dirOrthogonal_iff_exists_dirSupportFunctional hx hy μ).mp hdir
    rw [mem_dirSupportFunctionals_iff] at hu
    exact ⟨(μ, u), mem_orthogonalityPairs_iff.mpr ⟨hu.1, hu.2, huy⟩⟩

private lemma exists_circle_re_mul_eq_zero (z : ℂ) : ∃ α : Circle, ((α : ℂ) * z).re = 0 := by
  by_cases hz : z = 0
  · exact ⟨1, by simp [hz]⟩
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    refine ⟨⟨Complex.I * star z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul,
        norm_star, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hpos),
        div_self (ne_of_gt hpos)])⟩, ?_⟩
    · change (Complex.I * star z / (‖z‖ : ℂ) * z).re = 0
      have hmul : Complex.I * star z / (‖z‖ : ℂ) * z =
          (((‖z‖)⁻¹ : ℝ) : ℂ) * (Complex.I * ((Complex.normSq z : ℝ) : ℂ)) := by
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.star_def, ← Complex.mul_conj]
        ring
      rw [hmul, Complex.re_ofReal_mul]
      simp

private lemma star_circle_mul_self_smul (β : Circle) (f : StrongDual ℂ X) :
    (star (β : ℂ) * (β : ℂ)) • f = f := by
  have h1 : star (β : ℂ) * (β : ℂ) = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, ← Complex.sq_norm, Circle.norm_coe]
    norm_num
  rw [h1, one_smul]

private lemma circle_mul_star_self_smul (β : Circle) (f : StrongDual ℂ X) :
    ((β : ℂ) * star (β : ℂ)) • f = f := by
  rw [mul_comm, star_circle_mul_self_smul]

/-- **Theorem 3.4**: let $X$ be a complex Banach space
and let $x \in X$ be nonzero. Then $x$ is smooth if and only if for every $y \in X$ with
$x \not\perp_B y$, there exists $(\mu, u^*) \in S^1 \times S_{X^*}$ such that
$\mathcal{O}(x, y) = \{(\mu, u^*), (-\mu, -u^*)\}$. -/
theorem isSmoothPoint_iff_orthogonalityPairs {x : X} (hx : x ≠ 0) :
    IsSmoothPoint x ↔
      ∀ y : X, ¬ BirkhoffOrthogonal x y →
        ∃ (μ : Circle) (u : StrongDual ℂ X),
          orthogonalityPairs x y = {(μ, u), (-μ, -u)} := by
  constructor
  · intro hsmooth y hnotB
    have hsub := (isSmoothPoint_iff.mp hsmooth).2
    obtain ⟨⟨μ, u⟩, hmem⟩ := orthogonalityPairs_nonempty hx y
    refine ⟨μ, u, ?_⟩
    ext ⟨β, g⟩
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro hbg
      rw [mem_orthogonalityPairs_iff] at hmem hbg
      have hu_in_J : (star (μ : ℂ)) • u ∈ supportFunctionals x := by
        rw [mem_supportFunctionals_iff]
        refine ⟨?_, ?_⟩
        · rw [norm_smul, norm_star, Circle.norm_coe, one_mul, hmem.1]
        · simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hmem.2.1]
          have h1 : star (μ : ℂ) * (μ : ℂ) = 1 := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, ← Complex.sq_norm, Circle.norm_coe]
            norm_num
          rw [← mul_assoc, h1, one_mul]
      have hg_in_J : (star (β : ℂ)) • g ∈ supportFunctionals x := by
        rw [mem_supportFunctionals_iff]
        refine ⟨?_, ?_⟩
        · rw [norm_smul, norm_star, Circle.norm_coe, one_mul, hbg.1]
        · simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hbg.2.1]
          have h1 : star (β : ℂ) * (β : ℂ) = 1 := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, ← Complex.sq_norm, Circle.norm_coe]
            norm_num
          rw [← mul_assoc, h1, one_mul]
      have heq_v : (star (β : ℂ)) • g = (star (μ : ℂ)) • u := hsub hg_in_J hu_in_J
      have hg_eq : g = ((β : ℂ) * star (μ : ℂ)) • u := by
        calc
          g = ((β : ℂ) * star (β : ℂ)) • g := (circle_mul_star_self_smul β g).symm
          _ = (β : ℂ) • ((star (β : ℂ)) • g) := mul_smul _ _ _
          _ = (β : ℂ) • ((star (μ : ℂ)) • u) := by rw [heq_v]
          _ = ((β : ℂ) * star (μ : ℂ)) • u := (mul_smul (β : ℂ) (star (μ : ℂ)) u).symm
      set σ : Circle := β * μ⁻¹
      have hσ_coe : (σ : ℂ) = (β : ℂ) * star (μ : ℂ) := by
        rw [Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.star_def]
      have hσ_re : ((σ : ℂ) * u y).re = 0 := by
        have hgy := hbg.2.2
        rw [hg_eq, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← hσ_coe] at hgy
        exact hgy
      have hσ_cases : σ = 1 ∨ σ = -1 := by
        by_contra hnot_pm
        push Not at hnot_pm
        have him_ne : (σ : ℂ).im ≠ 0 := by
          intro him
          have hsq : (σ : ℂ).re ^ 2 = 1 := by
            have hnsq : Complex.normSq (σ : ℂ) = 1 := by
              rw [← Complex.sq_norm, Circle.norm_coe]
              norm_num
            rw [Complex.normSq_apply, him] at hnsq
            linarith
          rcases sq_eq_one_iff.mp hsq with hre1 | hrem1
          · exact hnot_pm.1 (Circle.ext (Complex.ext hre1 him))
          · exact hnot_pm.2 (Circle.ext (Complex.ext hrem1 (by simpa using him)))
        have huy_im : (u y).im = 0 := by
          have hmul_re : (σ : ℂ).re * (u y).re - (σ : ℂ).im * (u y).im = 0 := by
            simpa [Complex.mul_re] using hσ_re
          rw [hmem.2.2, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at hmul_re
          exact hmul_re.resolve_left him_ne
        have huy_zero : u y = 0 := Complex.ext hmem.2.2 huy_im
        exact hnotB ((birkhoffOrthogonal_iff_exists_supportFunctional hx y).mpr
          ⟨(star (μ : ℂ)) • u, hu_in_J, by simp [huy_zero]⟩)
      rcases hσ_cases with h1 | hm1
      · left
        have hβμ : β = μ := mul_inv_eq_one.mp h1
        refine ⟨hβμ, ?_⟩
        rw [hg_eq, ← hσ_coe, h1, Circle.coe_one, one_smul]
      · right
        have hβμ : β = -μ := by
          have h := congrArg (fun c : Circle ↦ c * μ) hm1
          simpa [σ, inv_mul_cancel_right] using h
        refine ⟨hβμ, ?_⟩
        rw [hg_eq, ← hσ_coe, hm1, Circle.coe_neg, Circle.coe_one, neg_one_smul]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hmem
      · exact neg_mem_orthogonalityPairs hmem
  · intro hall
    rw [isSmoothPoint_iff]
    refine ⟨hx, fun f₁ hf₁ f₂ hf₂ ↦ ?_⟩
    rw [mem_supportFunctionals_iff] at hf₁ hf₂
    obtain ⟨α, hα⟩ := exists_circle_re_mul_eq_zero (f₁ x)
    obtain ⟨β, hβ⟩ := exists_circle_re_mul_eq_zero (f₂ x)
    obtain ⟨μ, u, heq⟩ := hall x (birkhoffOrthogonal_not_self hx)
    have hp₁ : (α, (α : ℂ) • f₁) ∈ orthogonalityPairs x x := by
      rw [mem_orthogonalityPairs_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [norm_smul, Circle.norm_coe, one_mul, hf₁.1]
      · simp [hf₁.2]
      · simpa using hα
    have hp₂ : (β, (β : ℂ) • f₂) ∈ orthogonalityPairs x x := by
      rw [mem_orthogonalityPairs_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [norm_smul, Circle.norm_coe, one_mul, hf₂.1]
      · simp [hf₂.2]
      · simpa using hβ
    rw [heq, mem_insert_iff, mem_singleton_iff] at hp₁ hp₂
    have h₁ : f₁ = (star (μ : ℂ)) • u := by
      rcases hp₁ with hp1_a | hp1_b
      · have hα_eq : α = μ := congrArg Prod.fst hp1_a
        have hu1 : (α : ℂ) • f₁ = u := congrArg Prod.snd hp1_a
        calc
          f₁ = ((star (α : ℂ)) * (α : ℂ)) • f₁ := (star_circle_mul_self_smul α f₁).symm
          _ = (star (α : ℂ)) • ((α : ℂ) • f₁) := mul_smul _ _ _
          _ = (star (α : ℂ)) • u := by rw [hu1]
          _ = (star (μ : ℂ)) • u := by rw [hα_eq]
      · have hα_eq : α = -μ := congrArg Prod.fst hp1_b
        have hu1 : (α : ℂ) • f₁ = -u := congrArg Prod.snd hp1_b
        calc
          f₁ = ((star (α : ℂ)) * (α : ℂ)) • f₁ := (star_circle_mul_self_smul α f₁).symm
          _ = (star (α : ℂ)) • ((α : ℂ) • f₁) := mul_smul _ _ _
          _ = (star (α : ℂ)) • (-u) := by rw [hu1]
          _ = (star ((-μ : Circle) : ℂ)) • (-u) := by rw [hα_eq]
          _ = (star (μ : ℂ)) • u := by simp [smul_neg, neg_smul]
    have h₂ : f₂ = (star (μ : ℂ)) • u := by
      rcases hp₂ with hp2_a | hp2_b
      · have hβ_eq : β = μ := congrArg Prod.fst hp2_a
        have hu2 : (β : ℂ) • f₂ = u := congrArg Prod.snd hp2_a
        calc
          f₂ = ((star (β : ℂ)) * (β : ℂ)) • f₂ := (star_circle_mul_self_smul β f₂).symm
          _ = (star (β : ℂ)) • ((β : ℂ) • f₂) := mul_smul _ _ _
          _ = (star (β : ℂ)) • u := by rw [hu2]
          _ = (star (μ : ℂ)) • u := by rw [hβ_eq]
      · have hβ_eq : β = -μ := congrArg Prod.fst hp2_b
        have hu2 : (β : ℂ) • f₂ = -u := congrArg Prod.snd hp2_b
        calc
          f₂ = ((star (β : ℂ)) * (β : ℂ)) • f₂ := (star_circle_mul_self_smul β f₂).symm
          _ = (star (β : ℂ)) • ((β : ℂ) • f₂) := mul_smul _ _ _
          _ = (star (β : ℂ)) • (-u) := by rw [hu2]
          _ = (star ((-μ : Circle) : ℂ)) • (-u) := by rw [hβ_eq]
          _ = (star (μ : ℂ)) • u := by simp [smul_neg, neg_smul]
    exact h₁.trans h₂.symm

/-- **Corollary 3.5**: a complex Banach space $X$ is smooth if and
only if for every pair $(x, y) \in X \times X$ with $x \not\perp_B y$,
$\mathcal{O}(x, y) = \{(\mu, u^*), (-\mu, -u^*)\}$ for some $(\mu, u^*) \in S^1 \times S_{X^*}$. -/
theorem isSmoothSpace_iff_orthogonalityPairs :
    IsSmoothSpace X ↔
      ∀ x y : X, ¬ BirkhoffOrthogonal x y →
        ∃ (μ : Circle) (u : StrongDual ℂ X),
          orthogonalityPairs x y = {(μ, u), (-μ, -u)} := by
  rw [isSmoothSpace_iff]
  constructor
  · intro hs x y hnotB
    have hx : x ≠ 0 := by
      rintro rfl
      exact hnotB (birkhoffOrthogonal_zero_left y)
    exact (isSmoothPoint_iff_orthogonalityPairs hx).mp (hs x hx) y hnotB
  · intro hall x hx
    exact (isSmoothPoint_iff_orthogonalityPairs hx).mpr (hall x)

/-- **Corollary 3.6**: let $X$ be a complex Banach space and
let $x, y \in X$ be nonzero with $x$ smooth. Then for
$\mathsf{S} := \{\gamma \in S^1 : x \perp_\gamma y\}$, either $|\mathsf{S}| = 2$ (specifically
$\mathsf{S} = \{\mu, -\mu\}$) or $\mathsf{S} = S^1$. -/
theorem dirOrthogonal_set_smoothPoint {x y : X} (hx : x ≠ 0) (hy : y ≠ 0)
    (hsmooth : IsSmoothPoint x) :
    let S : Set Circle := {γ : Circle | DirOrthogonal γ x y}
    S.ncard = 2 ∨ S = Set.univ := by
  dsimp only
  by_cases hB : BirkhoffOrthogonal x y
  · right
    ext γ
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact birkhoffOrthogonal_imp_dirOrthogonal hB γ
  · left
    obtain ⟨μ, u, heq⟩ := (isSmoothPoint_iff_orthogonalityPairs hx).mp hsmooth y hB
    have hS_eq : {γ : Circle | DirOrthogonal γ x y} = {μ, -μ} := by
      ext γ
      rw [mem_ofPred_eq, dirOrthogonal_iff_exists_dirSupportFunctional hx hy γ]
      simp only [mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨v, hv, hvy⟩
        rw [mem_dirSupportFunctionals_iff] at hv
        have hp : (γ, v) ∈ orthogonalityPairs x y :=
          mem_orthogonalityPairs_iff.mpr ⟨hv.1, hv.2, hvy⟩
        rw [heq, mem_insert_iff, mem_singleton_iff] at hp
        rcases hp with hp_a | hp_b
        · exact Or.inl (congrArg Prod.fst hp_a)
        · exact Or.inr (congrArg Prod.fst hp_b)
      · rintro (h1 | h2)
        · subst h1
          have hm : (γ, u) ∈ orthogonalityPairs x y := by simp [heq]
          rw [mem_orthogonalityPairs_iff] at hm
          exact ⟨u, mem_dirSupportFunctionals_iff.mpr ⟨hm.1, hm.2.1⟩, hm.2.2⟩
        · subst h2
          have hm : (-μ, -u) ∈ orthogonalityPairs x y := by simp [heq]
          rw [mem_orthogonalityPairs_iff] at hm
          exact ⟨-u, mem_dirSupportFunctionals_iff.mpr ⟨hm.1, hm.2.1⟩, hm.2.2⟩
    rw [hS_eq]
    exact Set.ncard_pair (Circle.neg_ne_self μ).symm

/-- Every complex inner product space is smooth (`main.tex`, line 502). -/
theorem isSmoothSpace_of_innerProductSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : IsSmoothSpace H := by
  rw [isSmoothSpace_iff]
  intro x hx
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [isSmoothPoint_iff]
  refine ⟨hx, fun f₁ hf₁ f₂ hf₂ ↦ ?_⟩
  have hunique : ∀ f ∈ supportFunctionals x, f = ((‖x‖⁻¹ : ℝ) : ℂ) • innerSL ℂ x := by
    intro f hf
    rw [mem_supportFunctionals_iff] at hf
    have hre_eq : ∀ z : H, (f z).re = (inner ℂ x z).re / ‖x‖ := by
      intro z
      have hquad : ∀ t : ℝ,
          2 * t * (‖x‖ * (f z).re - (inner ℂ x z).re) ≤ t ^ 2 * ‖z‖ ^ 2 := by
        intro t
        have h1 : (‖x‖ + t * (f z).re) ^ 2 ≤ ‖f (x + (t : ℂ) • z)‖ ^ 2 := by
          have hre_val : (f (x + (t : ℂ) • z)).re = ‖x‖ + t * (f z).re := by
            simp [hf.2]
          rw [← hre_val]
          have habs : |(f (x + (t : ℂ) • z)).re| ≤ ‖f (x + (t : ℂ) • z)‖ :=
            Complex.abs_re_le_norm _
          have hsq_abs := sq_abs (f (x + (t : ℂ) • z)).re
          nlinarith [abs_nonneg (f (x + (t : ℂ) • z)).re, norm_nonneg (f (x + (t : ℂ) • z))]
        have h2 : ‖f (x + (t : ℂ) • z)‖ ^ 2 ≤ ‖x + (t : ℂ) • z‖ ^ 2 := by
          have hle := ContinuousLinearMap.le_opNorm f (x + (t : ℂ) • z)
          rw [hf.1, one_mul] at hle
          nlinarith [norm_nonneg (f (x + (t : ℂ) • z))]
        have h3 : ‖x + (t : ℂ) • z‖ ^ 2 =
            ‖x‖ ^ 2 + 2 * t * (inner ℂ x z).re + t ^ 2 * ‖z‖ ^ 2 := by
          rw [@norm_add_sq ℂ, inner_smul_right, norm_smul, Complex.norm_real,
            Real.norm_eq_abs, RCLike.re_to_complex, Complex.re_ofReal_mul]
          have hsq : (|t| * ‖z‖) ^ 2 = t ^ 2 * ‖z‖ ^ 2 := by
            calc
              (|t| * ‖z‖) ^ 2 = |t| ^ 2 * ‖z‖ ^ 2 := by ring
              _ = t ^ 2 * ‖z‖ ^ 2 := by rw [sq_abs]
          linarith
        nlinarith [sq_nonneg (t * (f z).re)]
      have hdiff_zero : ‖x‖ * (f z).re - (inner ℂ x z).re = 0 := by
        set d : ℝ := ‖x‖ * (f z).re - (inner ℂ x z).re
        by_cases hz0 : ‖z‖ = 0
        · have h1 := hquad 1
          have hm1 := hquad (-1)
          rw [hz0] at h1 hm1
          linarith
        · have hzpos : 0 < ‖z‖ ^ 2 := sq_pos_of_ne_zero hz0
          by_contra hd
          rcases lt_trichotomy d 0 with hd_neg | hzero | hd_pos
          · set t : ℝ := d / ‖z‖ ^ 2
            have hq := hquad t
            have hcalc : 2 * t * d - t ^ 2 * ‖z‖ ^ 2 = d ^ 2 / ‖z‖ ^ 2 := by
              dsimp [t]
              field_simp [ne_of_gt hzpos]
              ring
            have hpos : 0 < d ^ 2 / ‖z‖ ^ 2 := div_pos (sq_pos_of_ne_zero hd) hzpos
            linarith
          · exact hd hzero
          · set t : ℝ := d / ‖z‖ ^ 2
            have hq := hquad t
            have hcalc : 2 * t * d - t ^ 2 * ‖z‖ ^ 2 = d ^ 2 / ‖z‖ ^ 2 := by
              dsimp [t]
              field_simp [ne_of_gt hzpos]
              ring
            have hpos : 0 < d ^ 2 / ‖z‖ ^ 2 := div_pos (sq_pos_of_ne_zero hd) hzpos
            linarith
      exact (eq_div_iff_mul_eq (ne_of_gt hxpos)).mpr (by linarith)
    ext z
    have him_eq : (f z).im = (inner ℂ x z).im / ‖x‖ := by
      have hre_I := hre_eq (-Complex.I • z)
      simp only [map_smul, smul_eq_mul, neg_mul, Complex.I_mul, Complex.neg_re,
        neg_neg, inner_smul_right] at hre_I
      linarith
    have hval : f z = ((‖x‖⁻¹ : ℝ) : ℂ) * inner ℂ x z := by
      apply Complex.ext
      · rw [Complex.re_ofReal_mul, hre_eq z, div_eq_inv_mul]
      · rw [Complex.im_ofReal_mul, him_eq, div_eq_inv_mul]
    simpa [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using hval
  exact (hunique f₁ hf₁).trans (hunique f₂ hf₂).symm

/-- **Corollary 3.7**: let $H$ be a complex Hilbert space
(or any complex inner product space) and let $x, y \in H$ be nonzero. Then for
$\mathsf{S} := \{\gamma \in S^1 : x \perp_\gamma y\}$, either $|\mathsf{S}| = 2$ or
$\mathsf{S} = S^1$. -/
theorem dirOrthogonal_set_hilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y : H} (hx : x ≠ 0) (hy : y ≠ 0) :
    let S : Set Circle := {γ : Circle | DirOrthogonal γ x y}
    S.ncard = 2 ∨ S = Set.univ :=
  dirOrthogonal_set_smoothPoint hx hy (isSmoothSpace_iff.mp isSmoothSpace_of_innerProductSpace x hx)

end SmoothnessCharacterization

end Papers.arxiv_2109_12775
