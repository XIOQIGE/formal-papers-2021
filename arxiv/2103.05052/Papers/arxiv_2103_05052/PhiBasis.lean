module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eftekhar Asgharzadeh, Morteza Faghfouri,
   "$\eta-$Ricci solitons on contact pseudo-metric manifolds", arXiv:2103.05052 (v1),
   https://arxiv.org/abs/2103.05052. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05052.Defs

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Adapted Pseudo-Orthonormal `φ`-Bases on Contact Pseudo-Metric Manifolds

Constructs at every point `x` of a `(2n + 1)`-dimensional almost contact pseudo-metric manifold an
adapted pseudo-orthonormal `φ`-basis `(e₁, φ e₁, ..., eₙ, φ eₙ, ξ)` with signs `σ i ∈ {±1}`
satisfying `g(b i, b j) = δ_{ij} σ i`, `σ_{2k+1} = σ_{2k}`, and `σ_{2n} = ε`.

## Main declarations

- `AlmostContactPseudoMetricStructure.exists_pseudoOrthonormalPhiBasis`: existence of an adapted
  pseudo-orthonormal `φ`-basis at any point of a `(2n + 1)`-manifold.

## Source correspondence

- Eftekhar Asgharzadeh and Morteza Faghfouri, *$\eta$-Ricci solitons on contact pseudo-metric
  manifolds*, `arXiv:2103.05052v1`, Section 2 (pseudo-orthonormal `φ`-basis contractions).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_05052

open TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace AlmostContactPseudoMetricStructure

section PseudoOrthonormalBasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

private theorem nondegenerate_of_symm_separatingLeft {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (hleft : B.SeparatingLeft) :
    B.Nondegenerate :=
  ⟨hleft, fun v hv ↦ hleft v fun u ↦ by rw [hB.eq]; exact hv u⟩

omit [FiniteDimensional ℝ E] in
private theorem ker_η_nondegenerate (S : AlmostContactPseudoMetricStructure g) (x : M) :
    ((g x).toBilinForm.restrict (LinearMap.ker (S.η x))).Nondegenerate := by
  refine nondegenerate_of_symm_separatingLeft ((g.symm x).restrict _) ?_
  intro ⟨u, hu⟩ horth
  apply Subtype.ext
  apply (g.nondegenerate x).1 u
  intro w
  let w' : TangentSpace I x := w - S.η x w • S.ξ x
  have hw' : w' ∈ LinearMap.ker (S.η x) := by
    simp [w', LinearMap.mem_ker]
  have h1 : g x u w' = 0 := horth ⟨w', hw'⟩
  simp only [w', map_sub, map_smul, smul_eq_mul, S.metric_ξ_right, LinearMap.mem_ker.mp hu,
    mul_zero, sub_zero] at h1
  exact h1

private theorem finrank_ker_η (S : AlmostContactPseudoMetricStructure g) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) :
    Module.finrank ℝ (LinearMap.ker (S.η x)) = 2 * n := by
  have h := LinearMap.finrank_range_add_finrank_ker (S.η x)
  have hrange : LinearMap.range (S.η x) = ⊤ :=
    eq_top_iff.mpr fun c _ ↦ ⟨c • S.ξ x, by simp⟩
  have htx : Module.finrank ℝ (TangentSpace I x) = 2 * n + 1 := hdim
  rw [hrange, finrank_top, Module.finrank_self, htx] at h
  omega

private theorem exists_nonnull_in_submodule {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (W : Submodule ℝ V) (hnd : (B.restrict W).Nondegenerate) (hpos : 0 < Module.finrank ℝ W) :
    ∃ u ∈ W, B u u ≠ 0 := by
  by_contra hall
  push Not at hall
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) hpos
  obtain ⟨⟨u, hu⟩, hu0⟩ := exists_ne (0 : W)
  apply hu0
  apply hnd.1 ⟨u, hu⟩
  intro ⟨v, hv⟩
  have huv : u + v ∈ W := W.add_mem hu hv
  have h1 := hall (u + v) huv
  have h2 := hall u hu
  have h3 := hall v hv
  simp only [map_add, LinearMap.add_apply, hB.eq v u] at h1
  change B u v = 0
  linarith

private theorem exists_phi_pairs_in_submodule (S : AlmostContactPseudoMetricStructure g) (x : M) :
    ∀ (k : ℕ) (W : Submodule ℝ (TangentSpace I x)),
      Module.finrank ℝ W = 2 * k →
      (∀ u ∈ W, S.η x u = 0) →
      (∀ u ∈ W, S.φ x u ∈ W) →
      ((g x).toBilinForm.restrict W).Nondegenerate →
      ∃ (v : Fin (2 * k) → TangentSpace I x) (σ : Fin (2 * k) → ℝ),
        (∀ i, v i ∈ W) ∧
        (∀ i, σ i ^ 2 = 1) ∧
        (∀ i j, g x (v i) (v j) = if i = j then σ i else 0) ∧
        (∀ j : Fin k,
          S.φ x (v ⟨2 * j.1, by omega⟩) = v ⟨2 * j.1 + 1, by omega⟩ ∧
          S.φ x (v ⟨2 * j.1 + 1, by omega⟩) = -v ⟨2 * j.1, by omega⟩ ∧
          σ ⟨2 * j.1 + 1, by omega⟩ = σ ⟨2 * j.1, by omega⟩) := by
  intro k
  induction k with
  | zero =>
    intro W _ _ _ _
    exact ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
  | succ k ih =>
    intro W hdimW hηW hφW hndW
    obtain ⟨u, huW, hu_nn⟩ := exists_nonnull_in_submodule (g.symm x) W hndW (by omega)
    let c : ℝ := (Real.sqrt |g x u u|)⁻¹
    have hc_sq : c ^ 2 * |g x u u| = 1 := by
      simp only [c, inv_pow, Real.sq_sqrt (abs_nonneg _)]
      exact inv_mul_cancel₀ (abs_ne_zero.mpr hu_nn)
    let e₀ : TangentSpace I x := c • u
    let s₀ : ℝ := if 0 < g x u u then 1 else -1
    have hs₀_sq : s₀ ^ 2 = 1 := by
      dsimp only [s₀]; split_ifs <;> norm_num
    have he₀W : e₀ ∈ W := W.smul_mem c huW
    have he₀_η : S.η x e₀ = 0 := hηW e₀ he₀W
    have he₀_g : g x e₀ e₀ = s₀ := by
      simp only [e₀, map_smul, smul_apply, smul_eq_mul]
      have hmul : c * (c * g x u u) = c ^ 2 * g x u u := by ring
      rw [hmul]
      dsimp only [s₀]
      split_ifs with hp
      · rwa [abs_of_pos hp] at hc_sq
      · have hneg : g x u u < 0 := lt_of_le_of_ne (not_lt.mp hp) hu_nn
        rw [abs_of_neg hneg] at hc_sq
        linarith
    let e₁ : TangentSpace I x := S.φ x e₀
    have he₁W : e₁ ∈ W := hφW e₀ he₀W
    have he₁_g : g x e₁ e₁ = s₀ := by
      dsimp only [e₁]
      rw [S.metric_φ_φ', he₀_η, mul_zero, sub_zero, he₀_g]
    have he₀e₁_g : g x e₀ e₁ = 0 := by
      dsimp only [e₁]; rw [S.metric_φ_right, S.metric_φ_self, neg_zero]
    have hφe₁ : S.φ x e₁ = -e₀ := by
      dsimp only [e₁]; rw [S.φ_apply_φ, he₀_η, zero_smul, add_zero]
    let P : Submodule ℝ W := Submodule.span ℝ ({⟨e₀, he₀W⟩, ⟨e₁, he₁W⟩} : Set W)
    let W'sub : Submodule ℝ W := ((g x).toBilinForm.restrict W).orthogonal P
    let W' : Submodule ℝ (TangentSpace I x) := W'sub.map W.subtype
    have hP_nondeg : (((g x).toBilinForm.restrict W).restrict P).Nondegenerate := by
      refine nondegenerate_of_symm_separatingLeft (((g.symm x).restrict W).restrict P) ?_
      intro ⟨⟨p, hpW⟩, hpP⟩ horth
      apply Subtype.ext; apply Subtype.ext
      rw [Submodule.mem_span_pair] at hpP
      rcases hpP with ⟨a, b, hab⟩
      have hp_eq : p = a • e₀ + b • e₁ := by
        have := congrArg Subtype.val hab
        simpa [P] using this.symm
      have h0 : g x p e₀ = 0 := horth ⟨⟨e₀, he₀W⟩, Submodule.subset_span (by simp)⟩
      have h1 : g x p e₁ = 0 := horth ⟨⟨e₁, he₁W⟩, Submodule.subset_span (by simp)⟩
      rw [hp_eq] at h0 h1
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        he₀_g, he₁_g, he₀e₁_g, g.apply_comm x e₁ e₀] at h0 h1
      have ha0 : a = 0 := by
        have : a * s₀ ^ 2 = 0 := by linear_combination s₀ * h0
        rw [hs₀_sq, mul_one] at this; exact this
      have hb0 : b = 0 := by
        have : b * s₀ ^ 2 = 0 := by linear_combination s₀ * h1
        rw [hs₀_sq, mul_one] at this; exact this
      simp [hp_eq, ha0, hb0]
    have hcompl : IsCompl P W'sub :=
      LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
        ((g.symm x).restrict W).isRefl hP_nondeg
    have hdim_sum := Submodule.finrank_add_eq_of_isCompl hcompl
    have hP_dim : Module.finrank ℝ P = 2 := by
      have hli : LinearIndependent ℝ (![⟨e₀, he₀W⟩, ⟨e₁, he₁W⟩] : Fin 2 → W) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h0 := congrArg (fun z : W ↦ g x z.1 e₀) hc
        have h1 := congrArg (fun z : W ↦ g x z.1 e₁) hc
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_zero, map_add, map_smul,
          add_apply, smul_apply, smul_eq_mul, map_zero, zero_apply] at h0 h1
        rw [he₀_g, g.apply_comm x e₁ e₀, he₀e₁_g] at h0
        rw [he₁_g, he₀e₁_g] at h1
        intro i; fin_cases i
        · have : c 0 * s₀ ^ 2 = 0 := by linear_combination s₀ * h0
          rw [hs₀_sq, mul_one] at this; exact this
        · have : c 1 * s₀ ^ 2 = 0 := by linear_combination s₀ * h1
          rw [hs₀_sq, mul_one] at this; exact this
      have hspan : Submodule.span ℝ (Set.range (![⟨e₀, he₀W⟩, ⟨e₁, he₁W⟩] : Fin 2 → W)) = P := by
        dsimp only [P]
        congr 1; ext z
        simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
    have hW'sub_dim : Module.finrank ℝ W'sub = 2 * k := by omega
    have hW'_dim : Module.finrank ℝ W' = 2 * k := by
      dsimp only [W']
      rw [Submodule.finrank_map_subtype_eq, hW'sub_dim]
    have hW'_le : W' ≤ W := by
      rintro w ⟨⟨w', hw'W⟩, _, rfl⟩
      exact hw'W
    have hW'_orth : ∀ w ∈ W', g x e₀ w = 0 ∧ g x e₁ w = 0 := by
      dsimp only [W']
      rintro w ⟨⟨w', hw'W⟩, hw'sub, rfl⟩
      rw [SetLike.mem_coe] at hw'sub
      dsimp only [W'sub] at hw'sub
      rw [LinearMap.BilinForm.mem_orthogonal_iff] at hw'sub
      have h0 : g x e₀ w' = 0 := hw'sub ⟨e₀, he₀W⟩ (Submodule.subset_span (by simp))
      have h1 : g x e₁ w' = 0 := hw'sub ⟨e₁, he₁W⟩ (Submodule.subset_span (by simp))
      exact ⟨h0, h1⟩
    have hφW' : ∀ w ∈ W', S.φ x w ∈ W' := by
      intro w hw
      refine ⟨⟨S.φ x w, hφW w (hW'_le hw)⟩, ?_, rfl⟩
      rw [SetLike.mem_coe]
      dsimp only [W'sub]
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro ⟨p, hpW⟩ hpP
      rw [Submodule.mem_span_pair] at hpP
      rcases hpP with ⟨a, b, hab⟩
      have hp_eq : p = a • e₀ + b • e₁ := by
        have := congrArg Subtype.val hab; simpa [P] using this.symm
      obtain ⟨h0, h1⟩ := hW'_orth w hw
      change g x p (S.φ x w) = 0
      rw [hp_eq]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        S.metric_φ_right x e₀ w, S.metric_φ_right x e₁ w, hφe₁, map_neg, neg_apply, neg_neg]
      change a * -g x e₁ w + b * g x e₀ w = 0
      rw [h0, h1]; ring
    have hndW' : ((g x).toBilinForm.restrict W').Nondegenerate := by
      refine nondegenerate_of_symm_separatingLeft ((g.symm x).restrict W') ?_
      intro ⟨w, hw⟩ horth
      apply Subtype.ext
      have hw0 : (⟨w, hW'_le hw⟩ : W) = 0 := by
        refine hndW.1 ⟨w, hW'_le hw⟩ fun ⟨z, hzW⟩ ↦ ?_
        have hz_mem : (⟨z, hzW⟩ : W) ∈ P ⊔ W'sub := by
          rw [hcompl.codisjoint.eq_top]; trivial
        rw [Submodule.mem_sup] at hz_mem
        rcases hz_mem with ⟨⟨p, hpW⟩, hpP, ⟨y, hyW⟩, hyW'sub, hpy⟩
        have hy_mem : y ∈ W' := ⟨⟨y, hyW⟩, hyW'sub, rfl⟩
        have hz_eq : z = p + y := (congrArg Subtype.val hpy).symm
        have hp_orth : g x w p = 0 := by
          rw [Submodule.mem_span_pair] at hpP
          rcases hpP with ⟨a, b, hab⟩
          have hp_eq : p = a • e₀ + b • e₁ := by
            have := congrArg Subtype.val hab; simpa [P] using this.symm
          obtain ⟨h0, h1⟩ := hW'_orth w hw
          simp only [hp_eq, map_add, map_smul, smul_eq_mul, g.apply_comm x w e₀,
            g.apply_comm x w e₁, h0, h1, mul_zero, add_zero]
        have hy_orth : g x w y = 0 := horth ⟨y, hy_mem⟩
        change g x w z = 0
        rw [hz_eq, map_add, hp_orth, hy_orth, add_zero]
      exact congrArg (Subtype.val : W → TangentSpace I x) hw0
    obtain ⟨v', σ', hv'W', hσ'_sq, hv'_g, hv'_φ⟩ :=
      ih W' hW'_dim (fun w hw ↦ hηW w (hW'_le hw)) hφW' hndW'
    let v : Fin (2 * (k + 1)) → TangentSpace I x := fun i ↦
      if h0 : i.1 = 0 then e₀
      else if h1 : i.1 = 1 then e₁
      else v' ⟨i.1 - 2, by omega⟩
    let σ : Fin (2 * (k + 1)) → ℝ := fun i ↦
      if h0 : i.1 = 0 then s₀
      else if h1 : i.1 = 1 then s₀
      else σ' ⟨i.1 - 2, by omega⟩
    refine ⟨v, σ, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only [v]
      split_ifs
      · exact he₀W
      · exact he₁W
      · exact hW'_le (hv'W' _)
    · intro i
      dsimp only [σ]
      split_ifs
      · exact hs₀_sq
      · exact hs₀_sq
      · exact hσ'_sq _
    · intro i j
      by_cases hij : i = j
      · subst hij
        simp only [v, σ, ↓reduceIte]
        split_ifs
        · exact he₀_g
        · exact he₁_g
        · rw [hv'_g]; simp
      · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        simp only [v, σ, hij, ↓reduceIte]
        split_ifs with hi0 hj0 hj1 hi1 hj0' hj1' hj0'' hj1''
        · exact False.elim (hval (by omega))
        · exact he₀e₁_g
        · exact (hW'_orth _ (hv'W' _)).1
        · rw [g.apply_comm]; exact he₀e₁_g
        · exact False.elim (hval (by omega))
        · exact (hW'_orth _ (hv'W' _)).2
        · rw [g.apply_comm]; exact (hW'_orth _ (hv'W' _)).1
        · rw [g.apply_comm]; exact (hW'_orth _ (hv'W' _)).2
        · have hsub : (⟨i.1 - 2, by omega⟩ : Fin (2 * k)) ≠ ⟨j.1 - 2, by omega⟩ := by
            intro h; apply hval; have := congrArg Fin.val h; dsimp at this; omega
          simp [hv'_g, hsub]
    · intro j
      rcases j with ⟨_ | m, hm⟩
      · have hv0 : v ⟨2 * 0, by omega⟩ = e₀ := by
          simp only [v, mul_zero, ↓reduceDIte]
        have hv1 : v ⟨2 * 0 + 1, by omega⟩ = e₁ := by
          simp only [v, mul_zero, zero_add, Nat.one_ne_zero, ↓reduceDIte]
        have hσ0 : σ ⟨2 * 0, by omega⟩ = s₀ := by
          simp only [σ, mul_zero, ↓reduceDIte]
        have hσ1 : σ ⟨2 * 0 + 1, by omega⟩ = s₀ := by
          simp only [σ, mul_zero, zero_add, Nat.one_ne_zero, ↓reduceDIte]
        exact ⟨by rw [hv0, hv1], by rw [hv1, hv0]; exact hφe₁, by rw [hσ1, hσ0]⟩
      · obtain ⟨hφ1, hφ2, hσm⟩ := hv'_φ ⟨m, by omega⟩
        have hidx1 : (⟨2 * (m + 1) - 2, by omega⟩ : Fin (2 * k)) = ⟨2 * m, by omega⟩ := by
          ext; dsimp; omega
        have hidx2 : (⟨2 * (m + 1) + 1 - 2, by omega⟩ : Fin (2 * k)) = ⟨2 * m + 1, by omega⟩ := by
          ext; dsimp; omega
        have hne0e : 2 * (m + 1) ≠ 0 := by omega
        have hne1e : 2 * (m + 1) ≠ 1 := by omega
        have hne0o : 2 * (m + 1) + 1 ≠ 0 := by omega
        have hne1o : 2 * (m + 1) + 1 ≠ 1 := by omega
        have hv_even : v ⟨2 * (m + 1), by omega⟩ = v' ⟨2 * m, by omega⟩ := by
          simp only [v, hne0e, hne1e, ↓reduceDIte, hidx1]
        have hv_odd : v ⟨2 * (m + 1) + 1, by omega⟩ = v' ⟨2 * m + 1, by omega⟩ := by
          simp only [v, hne0o, hne1o, ↓reduceDIte, hidx2]
        have hσ_even : σ ⟨2 * (m + 1), by omega⟩ = σ' ⟨2 * m, by omega⟩ := by
          simp only [σ, hne0e, hne1e, ↓reduceDIte, hidx1]
        have hσ_odd : σ ⟨2 * (m + 1) + 1, by omega⟩ = σ' ⟨2 * m + 1, by omega⟩ := by
          simp only [σ, hne0o, hne1o, ↓reduceDIte, hidx2]
        refine ⟨?_, ?_, ?_⟩
        · rw [hv_even, hv_odd]; exact hφ1
        · rw [hv_odd, hv_even]; exact hφ2
        · rw [hσ_odd, hσ_even]; exact hσm

/-- **Adapted pseudo-orthonormal `φ`-basis**: at any point `x` of a `(2n + 1)`-dimensional
almost contact pseudo-metric manifold, there exists a basis `b : Fin (2n + 1) → T_x M` and
signs `σ : Fin (2n + 1) → ℝ` (`σ i ^ 2 = 1`) such that `g(b i, b j) = δ_{ij} σ i`,
`b (2n) = ξ`, `σ (2n) = ε`, and `φ(b_{2k}) = b_{2k+1}`, `φ(b_{2k+1}) = -b_{2k}`,
`σ_{2k+1} = σ_{2k}` for `0 ≤ k < n`. -/
theorem exists_pseudoOrthonormalPhiBasis (S : AlmostContactPseudoMetricStructure g) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) :
    ∃ (b : Module.Basis (Fin (2 * n + 1)) ℝ (TangentSpace I x))
      (σ : Fin (2 * n + 1) → ℝ),
      (∀ i, σ i ^ 2 = 1) ∧
      (∀ i j, g x (b i) (b j) = if i = j then σ i else 0) ∧
      b ⟨2 * n, by omega⟩ = S.ξ x ∧
      σ ⟨2 * n, by omega⟩ = S.eps ∧
      ∀ k : Fin n,
        S.φ x (b ⟨2 * k.1, by omega⟩) = b ⟨2 * k.1 + 1, by omega⟩ ∧
        S.φ x (b ⟨2 * k.1 + 1, by omega⟩) = -b ⟨2 * k.1, by omega⟩ ∧
        σ ⟨2 * k.1 + 1, by omega⟩ = σ ⟨2 * k.1, by omega⟩ := by
  have hφker : ∀ u ∈ LinearMap.ker (S.η x), S.φ x u ∈ LinearMap.ker (S.η x) := by
    intro u _; simp [LinearMap.mem_ker]
  obtain ⟨v', σ', hv'ker, hσ'_sq, hv'_g, hv'_φ⟩ :=
    S.exists_phi_pairs_in_submodule x n (LinearMap.ker (S.η x))
      (S.finrank_ker_η hdim x) (fun _ hu ↦ LinearMap.mem_ker.mp hu) hφker (S.ker_η_nondegenerate x)
  let v : Fin (2 * n + 1) → TangentSpace I x := fun i ↦
    if h : i.1 < 2 * n then v' ⟨i.1, h⟩ else S.ξ x
  let σ : Fin (2 * n + 1) → ℝ := fun i ↦
    if h : i.1 < 2 * n then σ' ⟨i.1, h⟩ else S.eps
  have hσ_sq : ∀ i, σ i ^ 2 = 1 := by
    intro i; dsimp only [σ]; split_ifs
    · exact hσ'_sq _
    · exact S.eps_sq
  have hv_g : ∀ i j, g x (v i) (v j) = if i = j then σ i else 0 := by
    intro i j
    by_cases hi : i.1 < 2 * n <;> by_cases hj : j.1 < 2 * n
    · simp only [v, σ, hi, hj, ↓reduceDIte]
      have hij_iff : i = j ↔ (⟨i.1, hi⟩ : Fin (2 * n)) = ⟨j.1, hj⟩ := by
        simp only [Fin.ext_iff]
      rw [hv'_g]
      by_cases hij : i = j
      · simp [hij]
      · have hij' : (⟨i.1, hi⟩ : Fin (2 * n)) ≠ ⟨j.1, hj⟩ := fun h ↦ hij (hij_iff.mpr h)
        simp [hij, hij']
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp [v, hi, hj, hij, S.metric_ξ_right, LinearMap.mem_ker.mp (hv'ker _)]
    · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp [v, hi, hj, hij, S.metric_ξ_left, LinearMap.mem_ker.mp (hv'ker _)]
    · have hij : i = j := Fin.ext (by omega)
      simp [v, σ, hj, hij]
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hgi := congrArg (fun w ↦ g x w (v i)) hc
    simp only [map_sum, map_smul, sum_apply, smul_apply, zero_apply,
      smul_eq_mul, hv_g, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, map_zero] at hgi
    have : c i * σ i ^ 2 = 0 := by linear_combination σ i * hgi
    rw [hσ_sq i, mul_one] at this
    exact this
  have hcard : Fintype.card (Fin (2 * n + 1)) = Module.finrank ℝ (TangentSpace I x) := by
    have htx : Module.finrank ℝ (TangentSpace I x) = 2 * n + 1 := hdim
    simp [htx]
  let bas : Module.Basis (Fin (2 * n + 1)) ℝ (TangentSpace I x) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hbas : (bas : Fin (2 * n + 1) → TangentSpace I x) = v := by
    ext i; simp [bas]
  refine ⟨bas, σ, hσ_sq, ?_, ?_, ?_, ?_⟩
  · intro i j; rw [hbas]; exact hv_g i j
  · rw [hbas]; simp [v]
  · simp [σ]
  · intro k
    obtain ⟨h1, h2, h3⟩ := hv'_φ k
    refine ⟨?_, ?_, ?_⟩
    · simp only [hbas, v, show 2 * k.1 < 2 * n by omega, ↓reduceDIte,
        show 2 * k.1 + 1 < 2 * n by omega]
      exact h1
    · simp only [hbas, v, show 2 * k.1 < 2 * n by omega, ↓reduceDIte,
        show 2 * k.1 + 1 < 2 * n by omega]
      exact h2
    · simp only [σ, show 2 * k.1 < 2 * n by omega, ↓reduceDIte,
        show 2 * k.1 + 1 < 2 * n by omega]
      exact h3

end PseudoOrthonormalBasis

end AlmostContactPseudoMetricStructure

end

end Papers.arxiv_2103_05052
