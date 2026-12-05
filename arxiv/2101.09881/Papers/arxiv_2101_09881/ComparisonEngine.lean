module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingzhai Fan, Xiaochun Fang, "Comparison
   properties of asymptotically tracially approximation C*-algebras", arXiv:2101.09881v1,
   https://arxiv.org/abs/2101.09881v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09881.ComparisonCaseII

/-!
# Unified Comparison Engine (Case III and Matrix Stabilization)

Formalization of Case III (with subcases III.I, III.II, and III.III), the unified level-$1$
comparison pullback `levelOne_cutDown_le_sum_of_inATAClass`, and the matrix-stabilized Cuntz
semigroup comparison theorem `cuntzSemigroup_le_sum_of_inATAClass` shared by Theorems 3.1 and 3.2
of `arXiv:2101.09881v1`, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.09881».levelOne_proj_le_sum_caseIII`: Case III ($p$ and all $q_i$
  $*$-projections, covering subcases III.I, III.II, and III.III).
- `Papers.«arxiv-2101.09881».levelOne_cutDown_le_sum_of_inATAClass`: unified level-$1$ comparison
  pullback on contractive positive elements in $A \in \mathrm{ATA}\mathcal{P}'$.
- `Papers.«arxiv-2101.09881».cuntzSemigroup_le_sum_of_inATAClass`: full matrix-stabilized
  $(r, k, l)$-comparison pullback on $\mathrm{W}(A)$ for $A \in \mathrm{ATA}\mathcal{P}'$.

## Source correspondence

Source: Qingzhai Fan and Xiaochun Fang, `arXiv:2101.09881v1`
(`main.tex`).
- Section 3, Theorem 3.1 (`\label{thm:3.1}`, lines 363--591) and Theorem 3.2 (`\label{thm:3.2}`,
  lines 815--1115).
-/

public section
noncomputable section

open Filter
open scoped CStarAlgebra ComplexOrder Matrix Topology

universe u

namespace Papers.arxiv_2101_09881

section CaseIII

/-- Projection-level comparison pullback: if $p$ and all $q_i$ ($i < r$) are $*$-projections in a
simple unital $A \in \mathrm{ATA}\mathcal{P}'$ with $k \langle p \rangle \le l \langle q_i \rangle$
($l < k$), then $\langle p \rangle \le \sum_{i < r} \langle q_i \rangle$. -/
theorem levelOne_proj_le_sum_caseIII
    {P' : CStarProperty.{u}}
    (hP'_her : ∀ (B D : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Nontrivial D]
      (ι : D →⋆ₙₐ[ℂ] B), Function.Injective ι → (NonUnitalStarAlgHom.range ι).IsHereditary →
      P' B → P' D)
    (hP'_sf : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      P' B → StarProjection.IsStablyFinite B)
    {r k l : ℕ} (hr : 1 ≤ r) (hlk : l < k)
    (hP'_comp : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B], P' B →
      ∀ (x : CuntzSemigroup B) (y : Fin r → CuntzSemigroup B),
        (∀ i, k • x ≤ l • y i) → x ≤ ∑ i, y i)
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hA : InATAClass P' A)
    {p : A} (hp : IsStarProjection p)
    {q : Fin r → A} (hq : ∀ i, IsStarProjection (q i))
    (hle : ∀ i : Fin r,
      k • CuntzSemigroup.ofLevelOne p hp.nonneg ≤
        l • CuntzSemigroup.ofLevelOne (q i) (hq i).nonneg) :
    CuntzSemigroup.ofLevelOne p hp.nonneg ≤
      ∑ i : Fin r, CuntzSemigroup.ofLevelOne (q i) (hq i).nonneg := by
  classical
  by_cases hp0 : p = 0
  · rw [(CuntzSemigroup.ofLevelOne_eq_zero_iff hp.nonneg).mpr hp0]
    exact CuntzSemigroup.zero_le _
  have hA_sf : StarProjection.IsStablyFinite A := hA.isStablyFinite hP'_sf
  have hk : 1 ≤ k := by omega
  have hp_norm : ‖p‖ = 1 := by
    refine le_antisymm hp.norm_le ?_
    by_contra hlt; push Not at hlt
    have hsq : ‖p‖ ^ 2 < ‖p‖ := by nlinarith [norm_nonneg p, norm_pos_iff.mpr hp0]
    have heq : ‖p‖ ^ 2 = ‖p‖ := by
      rw [sq, ← CStarRing.norm_self_mul_star, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
    linarith
  let δ₀ : ℝ := 1 / 200
  have hδ₀ : 0 < δ₀ := by norm_num
  choose V hV using fun i : Fin r ↦
    exists_diag_compression_of_nsmul_ofLevelOne_le hlk.le hp.nonneg (hq i).nonneg (hle i) hδ₀
  let MV_τ : ℝ := Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i ↦
    max (3 * ((k : ℝ) * (k : ℝ) * ‖V i‖) ^ 2 * (k : ℝ))
      (5 * ((k : ℝ) ^ 2 * ‖V i‖) ^ 2 * (k : ℝ))
  have hMV_τ_ge : ∀ i : Fin r,
      max (3 * ((k : ℝ) * (k : ℝ) * ‖V i‖) ^ 2 * (k : ℝ))
        (5 * ((k : ℝ) ^ 2 * ‖V i‖) ^ 2 * (k : ℝ)) ≤ MV_τ := fun i ↦
    Finset.le_sup'
      (fun j ↦ max (3 * ((k : ℝ) * (k : ℝ) * ‖V j‖) ^ 2 * (k : ℝ))
        (5 * ((k : ℝ) ^ 2 * ‖V j‖) ^ 2 * (k : ℝ))) (Finset.mem_univ i)
  have hMV_τ_nn : 0 ≤ MV_τ := le_trans (le_max_of_le_left (by positivity)) (hMV_τ_ge ⟨0, hr⟩)
  let τ : ℝ := min δ₀ (δ₀ / (MV_τ + 1))
  have hτ : 0 < τ := lt_min hδ₀ (div_pos hδ₀ (by positivity))
  have hτ_3 : ∀ i : Fin r, ((k : ℝ) * (k : ℝ) * ‖V i‖) ^ 2 * (k : ℝ) * (3 * τ) ≤ 2 * δ₀ :=
    fun i ↦ by
      have h1 : 3 * ((k : ℝ) * (k : ℝ) * ‖V i‖) ^ 2 * (k : ℝ) ≤ MV_τ :=
        (le_max_left _ _).trans (hMV_τ_ge i)
      have h2 : τ ≤ δ₀ / (MV_τ + 1) := min_le_right _ _
      have h3 : (3 * ((k : ℝ) * (k : ℝ) * ‖V i‖) ^ 2 * (k : ℝ)) * τ ≤ δ₀ := by
        calc (3 * ((k : ℝ) * (k : ℝ) * ‖V i‖) ^ 2 * (k : ℝ)) * τ
            ≤ (MV_τ + 1) * (δ₀ / (MV_τ + 1)) :=
              mul_le_mul (by linarith) h2 hτ.le (by positivity)
          _ = δ₀ := by field_simp
      linarith
  have hτ_V : ∀ i : Fin r, 5 * ((k : ℝ) ^ 2 * ‖V i‖) ^ 2 * (k : ℝ) * (2 * τ) ≤ 8 * δ₀ :=
    fun i ↦ by
      have h1 : 5 * ((k : ℝ) ^ 2 * ‖V i‖) ^ 2 * (k : ℝ) ≤ MV_τ :=
        (le_max_right _ _).trans (hMV_τ_ge i)
      have h2 : τ ≤ δ₀ / (MV_τ + 1) := min_le_right _ _
      have h3 : 5 * ((k : ℝ) ^ 2 * ‖V i‖) ^ 2 * (k : ℝ) * τ ≤ δ₀ := by
        calc 5 * ((k : ℝ) ^ 2 * ‖V i‖) ^ 2 * (k : ℝ) * τ
            ≤ (MV_τ + 1) * (δ₀ / (MV_τ + 1)) :=
              mul_le_mul (by linarith) h2 hτ.le (by positivity)
          _ = δ₀ := by field_simp
      linarith
  let MV_η : ℝ := Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i ↦
    8 * (k : ℝ) ^ 3 * (‖V i‖ + 1) ^ 2
  have hMV_η_ge : ∀ i : Fin r, 8 * (k : ℝ) ^ 3 * (‖V i‖ + 1) ^ 2 ≤ MV_η := fun i ↦
    Finset.le_sup' (fun j ↦ 8 * (k : ℝ) ^ 3 * (‖V j‖ + 1) ^ 2) (Finset.mem_univ i)
  have hMV_η_nn : 0 ≤ MV_η := le_trans (by positivity) (hMV_η_ge ⟨0, hr⟩)
  let η : ℝ := min τ (δ₀ / (MV_η + 1))
  have hη : 0 < η := lt_min hτ (div_pos hδ₀ (by positivity))
  have hη_le_τ : η ≤ τ := min_le_left _ _
  have hη_le_δ₀ : η ≤ δ₀ := hη_le_τ.trans (min_le_left _ _)
  have hη_V8 : ∀ i : Fin r, 8 * (k : ℝ) ^ 3 * (‖V i‖ + 1) ^ 2 * η ≤ δ₀ := fun i ↦ by
    calc 8 * (k : ℝ) ^ 3 * (‖V i‖ + 1) ^ 2 * η
        ≤ (MV_η + 1) * (δ₀ / (MV_η + 1)) :=
          mul_le_mul (by linarith [hMV_η_ge i]) (min_le_right _ _) hη.le (by positivity)
      _ = δ₀ := by field_simp
  have hη_V2 : ∀ i : Fin r, 2 * (k : ℝ) ^ 2 * (k : ℝ) * (‖V i‖ + 1) ^ 2 * η ≤ δ₀ := fun i ↦ by
    have hle2 : 2 * (k : ℝ) ^ 2 * (k : ℝ) * (‖V i‖ + 1) ^ 2 ≤
        8 * (k : ℝ) ^ 3 * (‖V i‖ + 1) ^ 2 := by
      have hk3 : 0 ≤ (k : ℝ) ^ 3 * (‖V i‖ + 1) ^ 2 := by positivity
      have hrew : 2 * (k : ℝ) ^ 2 * (k : ℝ) = 2 * (k : ℝ) ^ 3 := by ring
      rw [hrew]; linarith
    exact (mul_le_mul_of_nonneg_right hle2 hη.le).trans (hη_V8 i)
  let F₀ : Finset A := insert 0 {p}
  let F₁ : Finset A := Finset.univ.image q
  let F₂ : Finset A := cstarMatrixEntryFinset V (fun _ x ↦ x)
  let F₃ : Finset A := cstarMatrixEntryFinset V (fun _ x ↦ star x)
  let F₄ : Finset A := cstarMatrixEntryFinset V (fun i x ↦ x * q i)
  let F : Finset A := F₀ ∪ (F₁ ∪ (F₂ ∪ (F₃ ∪ F₄)))
  have h0F : (0 : A) ∈ F := Finset.mem_union_left _ (Finset.mem_insert_self 0 _)
  have hpF : p ∈ F := Finset.mem_union_left _
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self p))
  have hqF (i : Fin r) : q i ∈ F := Finset.mem_union_right _ <| Finset.mem_union_left _ <|
    Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hVF (i : Fin r) (a b : Fin k) : V i a b ∈ F :=
    Finset.mem_union_right _ <| Finset.mem_union_right _ <| Finset.mem_union_left _ <|
      mem_cstarMatrixEntryFinset V (fun _ x ↦ x) i a b
  have hVstarF (i : Fin r) (a b : Fin k) : star (V i a b) ∈ F :=
    Finset.mem_union_right _ <| Finset.mem_union_right _ <| Finset.mem_union_right _ <|
      Finset.mem_union_left _ <| mem_cstarMatrixEntryFinset V (fun _ x ↦ star x) i a b
  have hVqF (i : Fin r) (a b : Fin k) : V i a b * q i ∈ F :=
    Finset.mem_union_right _ <| Finset.mem_union_right _ <| Finset.mem_union_right _ <|
      Finset.mem_union_right _ <| mem_cstarMatrixEntryFinset V (fun j x ↦ x * q j) i a b
  have _ : Nontrivial A := hA.1.1
  obtain ⟨B, iCS, iPO, iSOR, hPB, α, β, γ, hβc, hγc, horth, ⟨hα1, hproj⟩, hrem, hαemb,
    ⟨hβmul, hβnorm⟩, _⟩ := hA.2 η hη F 1 zero_le_one one_ne_zero
  let _ : CStarAlgebra B := iCS; let _ : PartialOrder B := iPO; let _ : StarOrderedRing B := iSOR
  have hαc : IsContractiveCP α := isContractiveCP_of_map_one hα1
  have hq1 : ∀ i, ‖q i‖ ≤ 1 := fun i ↦ (hq i).norm_le
  have hev1 := eventually_stageOne_cutDown_le_sum (hP'_comp B hPB)
    hp.nonneg (fun i ↦ (hq i).nonneg) hq1 V hδ₀ hη (by positivity : 0 ≤ 3 * τ)
    hη_V2 hτ_3 hV h0F hqF hVF hVqF hVstarF α β hαc hαemb hβc hβmul
  let i₀ : Fin r := ⟨0, hr⟩
  have hVα_i₀ := norm_map_cstarMatrix_diag_compression_lt (V i₀) (fun _ : Fin k ↦ p)
    (fun j : Fin k ↦ if j.val < l then q i₀ else 0)
    (fun j ↦ by
      split_ifs
      · exact hq1 i₀
      · simp)
    (fun a b ↦ hVF i₀ a b)
    (fun j ↦ by
      split_ifs
      · exact hqF i₀
      · exact h0F)
    (fun a b ↦ by
      split_ifs
      · exact hVqF i₀ a b
      · simp only [mul_zero]; exact h0F)
    (fun a b ↦ hVstarF i₀ a b)
    hη (hη_V2 i₀) α hαc hαemb (hV i₀)
  have hτ_map_i₀ :
      ((k : ℝ) * (k : ℝ) * ‖(V i₀).map α‖) ^ 2 * (k : ℝ) * (2 * τ) ≤ 2 * δ₀ := by
    have hnorm_map : ‖(V i₀).map α‖ ≤ ‖V i₀‖ := hαc.norm_map_cstarMatrix_le k (V i₀)
    have hle1 : ((k : ℝ) * (k : ℝ) * ‖(V i₀).map α‖) ^ 2 * (k : ℝ) * (2 * τ) ≤
        ((k : ℝ) * (k : ℝ) * ‖V i₀‖) ^ 2 * (k : ℝ) * (2 * τ) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)) (by positivity)
      exact mul_le_mul_of_nonneg_left hnorm_map (by positivity)
    have hle2 : ((k : ℝ) * (k : ℝ) * ‖V i₀‖) ^ 2 * (k : ℝ) * (2 * τ) ≤
        ((k : ℝ) * (k : ℝ) * ‖V i₀‖) ^ 2 * (k : ℝ) * (3 * τ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact hle1.trans (hle2.trans (hτ_3 i₀))
  have hev2 := eventually_sum_ofLevelOne_cutDown_map_le_sum_cutDown β hβc hβmul ((V i₀).map α)
    (fun _ : Fin k ↦ map_nonneg α hp.nonneg)
    (fun j : Fin k ↦ map_nonneg α (by
      split_ifs
      · exact (hq i₀).nonneg
      · exact le_rfl))
    (by positivity : 0 < 2 * δ₀) (by positivity : 0 ≤ 2 * τ) hVα_i₀ hτ_map_i₀
  have hαp_gt : (1 / 2 : ℝ) < ‖α p‖ := by
    have hgt := hαemb.2 p hpF
    rw [hp_norm] at hgt
    dsimp [δ₀] at hη_le_δ₀; linarith
  have hev3 : ∀ᶠ n in atTop, (1 / 2 : ℝ) < ‖β n (α p)‖ :=
    (tendsto_order.mp (hβnorm (α p))).1 (1 / 2) hαp_gt
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := ((hev1.and hev2).and hev3).exists
  let x₀ : A := CStarAlgebra.cutDown (10 * δ₀) (β n (α p))
  let x₁ : A := CStarAlgebra.cutDown (11 * δ₀) (β n (α p))
  let y_mid : Fin r → A := fun i ↦ CStarAlgebra.cutDown (2 * τ) (β n (α (q i)))
  let y_deep : Fin r → A := fun i ↦ CStarAlgebra.cutDown (3 * τ) (β n (α (q i)))
  have hx₀_nn : 0 ≤ x₀ := CStarAlgebra.cutDown_nonneg _ _
  have hx₁_nn : 0 ≤ x₁ := CStarAlgebra.cutDown_nonneg _ _
  have hy_mid_nn : ∀ i, 0 ≤ y_mid i := fun _ ↦ CStarAlgebra.cutDown_nonneg _ _
  have hy_deep_nn : ∀ i, 0 ≤ y_deep i := fun _ ↦ CStarAlgebra.cutDown_nonneg _ _
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have hle_n := (CStarAlgebra.cutDown_eq_zero_iff (map_nonneg (β n) (map_nonneg α hp.nonneg))
      (by positivity)).mp h0
    dsimp [δ₀] at hle_n; linarith
  have hx₁_le_x₀ : CuntzSemigroup.ofLevelOne x₁ hx₁_nn ≤ CuntzSemigroup.ofLevelOne x₀ hx₀_nn :=
    ofLevelOne_cutDown_mono (by positivity) (by linarith)
  have hy_deep_le_mid : ∀ i : Fin r,
      CuntzSemigroup.ofLevelOne (y_deep i) (hy_deep_nn i) ≤
        CuntzSemigroup.ofLevelOne (y_mid i) (hy_mid_nn i) := fun _ ↦
    ofLevelOne_cutDown_mono (by positivity) (by linarith)
  have h_i₀_rel :
      k • CuntzSemigroup.ofLevelOne x₀ hx₀_nn ≤
        l • CuntzSemigroup.ofLevelOne (y_mid i₀) (hy_mid_nn i₀) := by
    have hlhs : k • CuntzSemigroup.ofLevelOne x₀ hx₀_nn ≤
        ∑ _ : Fin k, CuntzSemigroup.ofLevelOne
          (CStarAlgebra.cutDown (3 * (2 * δ₀)) (β n (α p)))
          (CStarAlgebra.cutDown_nonneg _ _) := by
      have hmono : CuntzSemigroup.ofLevelOne x₀ hx₀_nn ≤
          CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (3 * (2 * δ₀)) (β n (α p)))
            (CStarAlgebra.cutDown_nonneg _ _) :=
        ofLevelOne_cutDown_mono (by positivity) (by linarith)
      simpa [Finset.sum_const, Finset.card_univ] using nsmul_le_nsmul_right hmono k
    have hcut0 : CStarAlgebra.cutDown (2 * τ) (0 : A) = 0 :=
      (CStarAlgebra.cutDown_eq_zero_iff le_rfl (by positivity)).mpr (by rw [norm_zero]; positivity)
    have hrhs : (∑ j : Fin k, CuntzSemigroup.ofLevelOne
        (CStarAlgebra.cutDown (2 * τ) (β n (α (if j.val < l then q i₀ else 0))))
        (CStarAlgebra.cutDown_nonneg _ _)) ≤
        l • CuntzSemigroup.ofLevelOne (y_mid i₀) (hy_mid_nn i₀) := by
      have hsplit : (∑ j : Fin k, CuntzSemigroup.ofLevelOne
          (CStarAlgebra.cutDown (2 * τ) (β n (α (if j.val < l then q i₀ else 0))))
          (CStarAlgebra.cutDown_nonneg _ _)) =
          ∑ j : Fin k, if j.val < l then
            CuntzSemigroup.ofLevelOne (y_mid i₀) (hy_mid_nn i₀) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by
          split_ifs
          · rfl
          · exact (CuntzSemigroup.ofLevelOne_eq_zero_iff _).mpr (by simp [hcut0])
      rw [hsplit, ← Finset.sum_filter, Finset.sum_const]
      have hcard : (Finset.univ.filter fun j : Fin k ↦ j.val < l).card ≤ l := by
        calc (Finset.univ.filter fun j : Fin k ↦ j.val < l).card
            ≤ (Finset.image Fin.val (Finset.univ.filter fun j : Fin k ↦ j.val < l)).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).ge
          _ ≤ (Finset.range l).card := Finset.card_le_card fun x hx ↦ by
              rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          _ = l := Finset.card_range l
      exact nsmul_le_nsmul_left (CuntzSemigroup.zero_le _) hcard
    exact hlhs.trans (hn2.trans hrhs)
  obtain ⟨d, hd, hd0, hd_ineq⟩ : ∃ (d : A) (hd : 0 ≤ d), d ≠ 0 ∧
      CuntzSemigroup.ofLevelOne x₁ hx₁_nn + CuntzSemigroup.ofLevelOne d hd ≤
        ∑ i : Fin r, CuntzSemigroup.ofLevelOne (y_mid i) (hy_mid_nn i) := by
    by_cases hx₀_pp : IsPurelyPositive x₀
    · -- Subcase III.II: `x₀` is purely positive
      obtain ⟨d, hd, hd0, _, _, _, hd_sum⟩ :=
        exists_pos_orthog_cutDown_of_isPurelyPositive hx₀_pp hδ₀
      have hcut_x₁ : CStarAlgebra.cutDown δ₀ x₀ = x₁ := by
        dsimp [x₀, x₁]
        rw [CStarAlgebra.cutDown_cutDown _ (by positivity) hδ₀.le]; congr 1; ring
      have hsub : (⟨x₁, hx₁_nn⟩ : {w : A // 0 ≤ w}) =
          ⟨CStarAlgebra.cutDown δ₀ x₀, CStarAlgebra.cutDown_nonneg δ₀ x₀⟩ :=
        Subtype.ext hcut_x₁.symm
      have heq1 := congrArg (fun z : {w : A // 0 ≤ w} ↦ CuntzSemigroup.ofLevelOne z.1 z.2) hsub
      refine ⟨d, hd, hd0, ?_⟩
      rw [heq1]
      exact hd_sum.trans (hn1.trans (Finset.sum_le_sum fun i _ ↦ hy_deep_le_mid i))
    · by_cases hy_pp : ∃ i₁ : Fin r, IsPurelyPositive (y_mid i₁)
      · -- Subcase III.III: some `y_mid i₁` is purely positive
        obtain ⟨i₁, hi₁⟩ := hy_pp
        obtain ⟨d, hd, hd0, _, _, _, hd_sum⟩ :=
          exists_pos_orthog_cutDown_of_isPurelyPositive hi₁ hτ
        have hcut_y : CStarAlgebra.cutDown τ (y_mid i₁) = y_deep i₁ := by
          dsimp [y_mid, y_deep]
          rw [CStarAlgebra.cutDown_cutDown _ (by positivity) hτ.le]; congr 1; ring
        have hsub : (⟨y_deep i₁, hy_deep_nn i₁⟩ : {w : A // 0 ≤ w}) =
            ⟨CStarAlgebra.cutDown τ (y_mid i₁), CStarAlgebra.cutDown_nonneg τ (y_mid i₁)⟩ :=
          Subtype.ext hcut_y.symm
        have heq_y := congrArg (fun z : {w : A // 0 ≤ w} ↦ CuntzSemigroup.ofLevelOne z.1 z.2) hsub
        refine ⟨d, hd, hd0, ?_⟩
        calc CuntzSemigroup.ofLevelOne x₁ hx₁_nn + CuntzSemigroup.ofLevelOne d hd
            ≤ (∑ i : Fin r, CuntzSemigroup.ofLevelOne (y_deep i) (hy_deep_nn i)) +
                CuntzSemigroup.ofLevelOne d hd :=
              add_le_add_left (hx₁_le_x₀.trans hn1) _
          _ = (CuntzSemigroup.ofLevelOne (y_deep i₁) (hy_deep_nn i₁) +
                CuntzSemigroup.ofLevelOne d hd) +
              ∑ i ∈ Finset.univ.erase i₁,
                CuntzSemigroup.ofLevelOne (y_deep i) (hy_deep_nn i) := by
              rw [← Finset.add_sum_erase Finset.univ
                (fun i ↦ CuntzSemigroup.ofLevelOne (y_deep i) (hy_deep_nn i))
                (Finset.mem_univ i₁)]; abel
          _ ≤ CuntzSemigroup.ofLevelOne (y_mid i₁) (hy_mid_nn i₁) +
              ∑ i ∈ Finset.univ.erase i₁,
                CuntzSemigroup.ofLevelOne (y_mid i) (hy_mid_nn i) := by
              refine add_le_add ?_ (Finset.sum_le_sum fun i _ ↦ hy_deep_le_mid i)
              rw [heq_y]; exact hd_sum
          _ = ∑ i : Fin r, CuntzSemigroup.ofLevelOne (y_mid i) (hy_mid_nn i) :=
              Finset.add_sum_erase Finset.univ
                (fun i ↦ CuntzSemigroup.ofLevelOne (y_mid i) (hy_mid_nn i))
                (Finset.mem_univ i₁)
      · -- Subcase III.I: `x₀` and all `y_mid i` are Cuntz equivalent to projections
        push Not at hy_pp
        obtain ⟨p', hp', hxp'⟩ :=
          (not_isPurelyPositive_iff_exists_isStarProjection hx₀_nn).mp hx₀_pp
        choose q' hq' hyq' using fun i : Fin r ↦
          (not_isPurelyPositive_iff_exists_isStarProjection (hy_mid_nn i)).mp (hy_pp i)
        have hxp'_eq : CuntzSemigroup.ofLevelOne x₀ hx₀_nn =
            CuntzSemigroup.ofLevelOne p' hp'.nonneg :=
          (CuntzSemigroup.ofLevelOne_eq_ofLevelOne_iff hx₀_nn hp'.nonneg).mpr hxp'
        have hyq'_eq : ∀ i : Fin r,
            CuntzSemigroup.ofLevelOne (y_mid i) (hy_mid_nn i) =
              CuntzSemigroup.ofLevelOne (q' i) (hq' i).nonneg := fun i ↦
          (CuntzSemigroup.ofLevelOne_eq_ofLevelOne_iff (hy_mid_nn i) (hq' i).nonneg).mpr (hyq' i)
        have hp'_ne : p' ≠ 0 := fun h0 ↦ hx₀_ne <|
          (CuntzSemigroup.ofLevelOne_eq_zero_iff hx₀_nn).mp
            (hxp'_eq.trans ((CuntzSemigroup.ofLevelOne_eq_zero_iff hp'.nonneg).mpr h0))
        have hle_sum_q' :
            CuntzSemigroup.ofLevelOne p' hp'.nonneg ≤
              ∑ i : Fin r, CuntzSemigroup.ofLevelOne (q' i) (hq' i).nonneg := by
          rw [← hxp'_eq]
          exact hn1.trans (Finset.sum_le_sum fun i _ ↦ (hy_deep_le_mid i).trans_eq (hyq'_eq i))
        have hne_sum_q' :
            (∑ i : Fin r, CuntzSemigroup.ofLevelOne (q' i) (hq' i).nonneg) ≠
              CuntzSemigroup.ofLevelOne p' hp'.nonneg := fun heq ↦ hp'_ne <| by
          have hq'0_le : CuntzSemigroup.ofLevelOne (q' i₀) (hq' i₀).nonneg ≤
              CuntzSemigroup.ofLevelOne p' hp'.nonneg := by
            rw [← heq]
            exact Finset.single_le_sum (fun j _ ↦ CuntzSemigroup.zero_le _) (Finset.mem_univ i₀)
          have hl1_le_k : l + 1 ≤ k := Nat.succ_le_of_lt hlk
          have hsmul1 : (l + 1) • CuntzSemigroup.ofLevelOne p' hp'.nonneg ≤
              k • CuntzSemigroup.ofLevelOne p' hp'.nonneg := by
            obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hl1_le_k
            rw [add_smul (l + 1) c]; exact le_add_of_nonneg_right (CuntzSemigroup.zero_le _)
          have hcanc : (l + 1) • CuntzSemigroup.ofLevelOne p' hp'.nonneg ≤
              l • CuntzSemigroup.ofLevelOne p' hp'.nonneg := by
            refine hsmul1.trans ?_
            rw [← hxp'_eq]
            exact h_i₀_rel.trans (by
              rw [hyq'_eq i₀, hxp'_eq]
              exact nsmul_le_nsmul_right hq'0_le l)
          exact eq_zero_of_succ_nsmul_ofLevelOne_proj_le hA_sf hp' l hcanc
        obtain ⟨d, hd, hd0, hd_le⟩ :=
          exists_pos_orthog_add_le_of_ofLevelOne_le_sum hr hp' hq' hle_sum_q' hne_sum_q'
        refine ⟨d, hd, hd0, ?_⟩
        calc CuntzSemigroup.ofLevelOne x₁ hx₁_nn + CuntzSemigroup.ofLevelOne d hd
            ≤ CuntzSemigroup.ofLevelOne p' hp'.nonneg + CuntzSemigroup.ofLevelOne d hd :=
              add_le_add_left (hx₁_le_x₀.trans_eq hxp'_eq) _
          _ ≤ ∑ i : Fin r, CuntzSemigroup.ofLevelOne (q' i) (hq' i).nonneg := hd_le
          _ = ∑ i : Fin r, CuntzSemigroup.ofLevelOne (y_mid i) (hy_mid_nn i) :=
              Finset.sum_congr rfl fun i _ ↦ (hyq'_eq i).symm
  have hnested := exists_nested_corner_cutDown_bound hP'_her hr hk hP'_comp hA hp.nonneg hp.norm_le
    (fun i ↦ (hq i).nonneg) hq1 V hδ₀ hη (by positivity : 0 < 2 * τ) hη_V8 hτ_V hV
    α (β n) (γ n) hαc (hβc n) (hγc n) (hproj n).2.1 (hproj n).2.2 (horth n)
    (hrem p hpF n) (fun i ↦ hrem (q i) (hqF i) n)
    (fun i a b ↦ hrem (V i a b) (hVF i a b) n)
    (fun i a b ↦ hrem (star (V i a b)) (hVstarF i a b) n)
    (CuntzSemigroup.ofLevelOne d hd)
    (fun he0 ↦ by
      obtain ⟨d_E, hd_E, hd_E0, hd_sub⟩ :=
        exists_corner_pos_cuntzSubequiv hA.1 (hproj n).2.1 he0 hd hd0
      exact ⟨d_E, hd_E, hd_E0,
        (CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff _ hd).mpr hd_sub⟩)
  have hp_eq_cut :
      CuntzSemigroup.ofLevelOne p hp.nonneg =
        CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (δ₀ + 24 * δ₀ + 11 * δ₀) p)
          (CStarAlgebra.cutDown_nonneg _ p) := by
    have hμ0 : 0 ≤ δ₀ + 24 * δ₀ + 11 * δ₀ := by positivity
    have hμ1 : δ₀ + 24 * δ₀ + 11 * δ₀ < 1 := by dsimp [δ₀]; norm_num
    have hproj_cut := cutDown_proj_eq_smul hp hμ0 hμ1
    have hsub : (⟨CStarAlgebra.cutDown (δ₀ + 24 * δ₀ + 11 * δ₀) p,
        CStarAlgebra.cutDown_nonneg _ p⟩ : {w : A // 0 ≤ w}) =
        ⟨(1 - (δ₀ + 24 * δ₀ + 11 * δ₀)) • p, smul_nonneg (by linarith) hp.nonneg⟩ :=
      Subtype.ext hproj_cut
    exact ((ofLevelOne_smul_eq (by linarith) hp.nonneg).symm).trans
      (congrArg (fun z : {w : A // 0 ≤ w} ↦ CuntzSemigroup.ofLevelOne z.1 z.2) hsub.symm)
  have hp_split :
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (δ₀ + 24 * δ₀ + 11 * δ₀) p)
        (CStarAlgebra.cutDown_nonneg _ p) ≤
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (24 * δ₀) (γ n p))
        (CStarAlgebra.cutDown_nonneg _ (γ n p)) +
      CuntzSemigroup.ofLevelOne x₁ hx₁_nn := by
    refine CuntzSemigroup.ofLevelOne_cutDown_le_add_of_norm_sub_le
      hp.nonneg (map_nonneg (γ n) hp.nonneg) (map_nonneg (β n) (map_nonneg α hp.nonneg))
      hδ₀.le (by positivity) (by positivity) ?_
    rw [← sub_sub]; exact (hrem p hpF n).le.trans hη_le_δ₀
  rw [hp_eq_cut]
  refine hp_split.trans ?_
  calc CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (24 * δ₀) (γ n p))
          (CStarAlgebra.cutDown_nonneg _ (γ n p)) +
        CuntzSemigroup.ofLevelOne x₁ hx₁_nn
      ≤ (CuntzSemigroup.ofLevelOne d hd +
          ∑ i : Fin r, CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (2 * τ) (γ n (q i)))
            (CStarAlgebra.cutDown_nonneg _ _)) +
        CuntzSemigroup.ofLevelOne x₁ hx₁_nn := add_le_add_left hnested _
    _ = (CuntzSemigroup.ofLevelOne x₁ hx₁_nn + CuntzSemigroup.ofLevelOne d hd) +
        ∑ i : Fin r, CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (2 * τ) (γ n (q i)))
          (CStarAlgebra.cutDown_nonneg _ _) := by abel
    _ ≤ (∑ i : Fin r, CuntzSemigroup.ofLevelOne (y_mid i) (hy_mid_nn i)) +
        ∑ i : Fin r, CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (2 * τ) (γ n (q i)))
          (CStarAlgebra.cutDown_nonneg _ _) := add_le_add_left hd_ineq _
    _ = ∑ i : Fin r,
          (CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (2 * τ) (γ n (q i)))
            (CStarAlgebra.cutDown_nonneg _ _) +
           CuntzSemigroup.ofLevelOne (y_mid i) (hy_mid_nn i)) := by
        rw [add_comm, Finset.sum_add_distrib]
    _ ≤ ∑ i : Fin r, CuntzSemigroup.ofLevelOne (q i) (hq i).nonneg :=
        Finset.sum_le_sum fun i _ ↦ ofLevelOne_cutDown_orthog_recombine α (β n) (γ n) hαc
          (hproj n).2.1 (hproj n).1 (horth n 1 1).1 (hq i).nonneg (hq1 i) hτ
          ((hrem (q i) (hqF i) n).le.trans hη_le_τ)

end CaseIII

section UnifiedComparisonEngine

/-- Unified level-$1$ comparison pullback across Cases I, II, and III: for contractive positive
elements $a, b_0, \dots, b_{r-1} \in A_+$ ($r \ge 1$) satisfying
$k \langle a \rangle \le l \langle b_i \rangle$ ($l < k$) in a simple unital
$A \in \mathrm{ATA}\mathcal{P}'$, one has
$\langle (a - \varepsilon)_+ \rangle \le \sum_{i < r} \langle b_i \rangle$ for every
$\varepsilon > 0$. -/
theorem levelOne_cutDown_le_sum_of_inATAClass
    {P' : CStarProperty.{u}}
    (hP'_her : ∀ (B D : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Nontrivial D]
      (ι : D →⋆ₙₐ[ℂ] B), Function.Injective ι → (NonUnitalStarAlgHom.range ι).IsHereditary →
      P' B → P' D)
    (hP'_sf : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      P' B → StarProjection.IsStablyFinite B)
    {r k l : ℕ} (hr : 1 ≤ r) (hlk : l < k)
    (hP'_comp : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B], P' B →
      ∀ (x : CuntzSemigroup B) (y : Fin r → CuntzSemigroup B),
        (∀ i, k • x ≤ l • y i) → x ≤ ∑ i, y i)
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hA : InATAClass P' A)
    {a : A} (ha : 0 ≤ a) (ha1 : ‖a‖ ≤ 1)
    {b : Fin r → A} (hb : ∀ i, 0 ≤ b i) (hb1 : ∀ i, ‖b i‖ ≤ 1)
    (hle : ∀ i : Fin r,
      k • CuntzSemigroup.ofLevelOne a ha ≤ l • CuntzSemigroup.ofLevelOne (b i) (hb i))
    {ε : ℝ} (hε : 0 < ε) :
    CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown ε a)
        (CStarAlgebra.cutDown_nonneg ε a) ≤
      ∑ i : Fin r, CuntzSemigroup.ofLevelOne (b i) (hb i) := by
  classical
  have hk : 1 ≤ k := by omega
  rcases Nat.eq_zero_or_pos l with rfl | _hl
  · have ha_le_k : CuntzSemigroup.ofLevelOne a ha ≤ k • CuntzSemigroup.ofLevelOne a ha := by
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [add_smul, one_smul]; exact le_add_of_nonneg_right (CuntzSemigroup.zero_le _)
    have ha0 : CuntzSemigroup.ofLevelOne a ha ≤ 0 := by
      simpa using ha_le_k.trans (hle ⟨0, hr⟩)
    have hcut_le : CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown ε a)
        (CStarAlgebra.cutDown_nonneg ε a) ≤ CuntzSemigroup.ofLevelOne a ha :=
      (CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff _ ha).mpr
        (CStarAlgebra.cuntzSubequiv_cutDown ha hε.le)
    exact (hcut_le.trans ha0).trans (CuntzSemigroup.zero_le _)
  · by_cases hCaseI : ∃ i₀ : Fin r, IsPurelyPositive (b i₀)
    · obtain ⟨i₀, hi₀⟩ := hCaseI
      exact levelOne_cutDown_le_sum_caseI hr hlk hP'_comp hA ha ha1 hb hb1 hle hi₀ hε
    · push Not at hCaseI
      choose q hq hbeq using fun i : Fin r ↦
        (not_isPurelyPositive_iff_exists_isStarProjection (hb i)).mp (hCaseI i)
      have hbq_eq : ∀ i : Fin r,
          CuntzSemigroup.ofLevelOne (b i) (hb i) =
            CuntzSemigroup.ofLevelOne (q i) (hq i).nonneg := fun i ↦
        (CuntzSemigroup.ofLevelOne_eq_ofLevelOne_iff (hb i) (hq i).nonneg).mpr (hbeq i)
      have hle_q : ∀ i : Fin r,
          k • CuntzSemigroup.ofLevelOne a ha ≤
            l • CuntzSemigroup.ofLevelOne (q i) (hq i).nonneg := fun i ↦ by
        rw [← hbq_eq i]; exact hle i
      have hsum_eq :
          (∑ i : Fin r, CuntzSemigroup.ofLevelOne (q i) (hq i).nonneg) =
            ∑ i : Fin r, CuntzSemigroup.ofLevelOne (b i) (hb i) :=
        Finset.sum_congr rfl fun i _ ↦ (hbq_eq i).symm
      rw [← hsum_eq]
      by_cases hCaseII : IsPurelyPositive a
      · exact levelOne_cutDown_le_sum_caseII hP'_her hr hlk hP'_comp hA ha ha1 hCaseII hq hle_q hε
      · obtain ⟨p, hp, hap⟩ :=
          (not_isPurelyPositive_iff_exists_isStarProjection ha).mp hCaseII
        have hap_eq : CuntzSemigroup.ofLevelOne a ha = CuntzSemigroup.ofLevelOne p hp.nonneg :=
          (CuntzSemigroup.ofLevelOne_eq_ofLevelOne_iff ha hp.nonneg).mpr hap
        have hle_p : ∀ i : Fin r,
            k • CuntzSemigroup.ofLevelOne p hp.nonneg ≤
              l • CuntzSemigroup.ofLevelOne (q i) (hq i).nonneg := fun i ↦ by
          rw [← hap_eq]; exact hle_q i
        have hcut_le : CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown ε a)
            (CStarAlgebra.cutDown_nonneg ε a) ≤ CuntzSemigroup.ofLevelOne p hp.nonneg :=
          ((CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff _ ha).mpr
            (CStarAlgebra.cuntzSubequiv_cutDown ha hε.le)).trans_eq hap_eq
        exact hcut_le.trans
          (levelOne_proj_le_sum_caseIII hP'_her hP'_sf hr hlk hP'_comp hA hp hq hle_p)

private lemma cuntzSemigroupMatrixOrderIso_symm_ofMatrixPos
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {m : ℕ} (hm : 1 ≤ m) (M : CStarMatrix (Fin m) (Fin m) A) (hM : 0 ≤ M) :
    (cuntzSemigroupMatrixOrderIso (A := A) hm).symm (CuntzSemigroup.ofMatrixPos M hM) =
      CuntzSemigroup.ofLevelOne M hM := by
  rw [cuntzSemigroupMatrixOrderIso_symm_apply hm, CuntzSemigroup.map_ofMatrixPos,
    CuntzSemigroup.ofMatrixPos_def, CuntzSemigroup.ofLevelOne_def, CuntzSemigroup.mk_eq_mk_iff]
  let z0 : Fin m := ⟨0, hm⟩
  let N : CStarMatrix (Fin m) (Fin m) (CStarMatrix (Fin m) (Fin m) A) :=
    CStarMatrix.mapₙₐ (singleDiagHom z0) M
  let M₁ : CStarMatrix (Fin 1) (Fin 1) (CStarMatrix (Fin m) (Fin m) A) :=
    (MatrixPositive.ofLevelOne M hM).mat
  let U : CStarMatrix (Fin 1) (Fin m) (CStarMatrix (Fin m) (Fin m) A) :=
    CStarMatrix.ofMatrix (Matrix.of fun _ j ↦ CStarMatrix.ofMatrix (Matrix.single j z0 (1 : A)))
  refine ⟨fun ε hε ↦ ⟨U.conjTranspose, ?_⟩, fun ε hε ↦ ⟨U, ?_⟩⟩
  · change ‖U.conjTranspose * M₁ * U.conjTranspose.conjTranspose - N‖ < ε
    have hz : U.conjTranspose * M₁ * U.conjTranspose.conjTranspose - N = 0 := by
      refine CStarMatrix.ext fun i j ↦ ?_
      rw [CStarMatrix.sub_apply, CStarMatrix.zero_apply, sub_eq_zero,
        CStarMatrix.mul_apply, Fin.sum_univ_one, CStarMatrix.mul_apply, Fin.sum_univ_one,
        CStarMatrix.conjTranspose_conjTranspose, CStarMatrix.conjTranspose_apply]
      change star (U 0 i) * M * U 0 j = singleDiagHom z0 (M i j)
      refine CStarMatrix.ext fun r s ↦ ?_
      have hU (a b c : Fin m) : U 0 a b c = if a = b ∧ z0 = c then (1 : A) else 0 := by
        simp [U, Matrix.single_apply]
      have hUs (a b c : Fin m) : (star (U 0 a)) b c = if a = c ∧ z0 = b then (1 : A) else 0 := by
        simp [U, CStarMatrix.star_apply, Matrix.single_apply, apply_ite star]
      have hR : singleDiagHom z0 (M i j) r s = if z0 = r ∧ z0 = s then M i j else 0 := by
        change Matrix.single z0 z0 (M i j) r s = _; simp [Matrix.single_apply]
      rw [CStarMatrix.mul_apply, hR]
      simp_rw [CStarMatrix.mul_apply, hUs, hU]
      rw [Finset.sum_eq_single j (fun b _ hbj ↦ by simp [hbj.symm]) (by simp)]
      rw [Finset.sum_eq_single i (fun a _ hai ↦ by simp [hai.symm]) (by simp)]
      by_cases hr : z0 = r <;> by_cases hs : z0 = s <;> simp [hr, hs]
    rw [hz, norm_zero]; exact hε
  · change ‖U * N * U.conjTranspose - M₁‖ < ε
    have hz : U * N * U.conjTranspose - M₁ = 0 := by
      refine CStarMatrix.ext fun i₁ j₁ ↦ ?_
      rw [Subsingleton.elim i₁ 0, Subsingleton.elim j₁ 0,
        CStarMatrix.sub_apply, CStarMatrix.zero_apply, sub_eq_zero, CStarMatrix.mul_apply]
      change (∑ k : Fin m, (∑ l : Fin m, U 0 l * singleDiagHom z0 (M l k)) * star (U 0 k)) = M
      refine CStarMatrix.ext fun r s ↦ ?_
      have hU (a b c : Fin m) : U 0 a b c = if a = b ∧ z0 = c then (1 : A) else 0 := by
        simp [U, Matrix.single_apply]
      have hUs (a b c : Fin m) : (star (U 0 a)) b c = if a = c ∧ z0 = b then (1 : A) else 0 := by
        simp [U, CStarMatrix.star_apply, Matrix.single_apply, apply_ite star]
      have hN_app (l k a b : Fin m) :
          singleDiagHom z0 (M l k) a b = if z0 = a ∧ z0 = b then M l k else 0 := by
        change Matrix.single z0 z0 (M l k) a b = _; simp [Matrix.single_apply]
      rw [CStarMatrix.sum_apply]
      have hterm (k : Fin m) :
          ((∑ l : Fin m, U 0 l * singleDiagHom z0 (M l k)) * star (U 0 k)) r s =
            if k = s then M r k else 0 := by
        rw [CStarMatrix.mul_apply]
        simp_rw [CStarMatrix.sum_apply, CStarMatrix.mul_apply, hU, hUs, hN_app]
        rw [Finset.sum_eq_single z0 (fun b _ hbz ↦ by simp [hbz.symm]) (by simp)]
        rw [Finset.sum_eq_single r (fun l _ hlr ↦ by simp [hlr]) (by simp)]
        rw [Finset.sum_eq_single z0 (fun a _ haz ↦ by simp [haz.symm]) (by simp)]
        by_cases hks : k = s <;> simp [hks]
      simp_rw [hterm]
      rw [Finset.sum_eq_single s (fun k _ hks ↦ by simp [hks]) (by simp)]
      simp
    rw [hz, norm_zero]; exact hε

/-- Full matrix-stabilized $(r, k, l)$-comparison pullback on $\mathrm{W}(A)$: if $\mathcal{P}'$
is closed under matrix amplifications and unital hereditary embeddings, consists of stably finite
unital $C^*$-algebras, and satisfies $(r, k, l)$-comparison ($1 \le r$, $l < k$), then every
simple unital $A \in \mathrm{ATA}\mathcal{P}'$ satisfies $(r, k, l)$-comparison on
$\mathrm{W}(A)$. -/
theorem cuntzSemigroup_le_sum_of_inATAClass
    {P' : CStarProperty.{u}}
    (hP'_mat : ∀ (m : ℕ) (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      1 ≤ m → P' B → P' (CStarMatrix (Fin m) (Fin m) B))
    (hP'_her : ∀ (B D : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Nontrivial D]
      (ι : D →⋆ₙₐ[ℂ] B), Function.Injective ι → (NonUnitalStarAlgHom.range ι).IsHereditary →
      P' B → P' D)
    (hP'_sf : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      P' B → StarProjection.IsStablyFinite B)
    {r k l : ℕ} (hr : 1 ≤ r) (hlk : l < k)
    (hP'_comp : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B], P' B →
      ∀ (x : CuntzSemigroup B) (y : Fin r → CuntzSemigroup B),
        (∀ i, k • x ≤ l • y i) → x ≤ ∑ i, y i)
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hA : InATAClass P' A)
    (x : CuntzSemigroup A) (y : Fin r → CuntzSemigroup A)
    (hle : ∀ i : Fin r, k • x ≤ l • y i) :
    x ≤ ∑ i : Fin r, y i := by
  classical
  obtain ⟨X, rfl⟩ := CuntzSemigroup.mk_surjective x
  choose Y hY using fun i : Fin r ↦ CuntzSemigroup.mk_surjective (y i)
  let m : ℕ := max 1 (max X.size (Finset.univ.sup fun i : Fin r ↦ (Y i).size))
  have hm : 1 ≤ m := le_max_left _ _
  have hX_m : X.size ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hY_m : ∀ i : Fin r, (Y i).size ≤ m := fun i ↦
    ((Finset.le_sup (f := fun j : Fin r ↦ (Y j).size) (Finset.mem_univ i)).trans
      (le_max_right _ _)).trans (le_max_right _ _)
  let a₀ : CStarMatrix (Fin m) (Fin m) A := (X.padTo m hX_m).mat
  have ha₀ : 0 ≤ a₀ := (X.padTo m hX_m).nonneg
  let b₀ : Fin r → CStarMatrix (Fin m) (Fin m) A := fun i ↦ ((Y i).padTo m (hY_m i)).mat
  have hb₀ : ∀ i, 0 ≤ b₀ i := fun i ↦ ((Y i).padTo m (hY_m i)).nonneg
  have hx_eq : CuntzSemigroup.mk X = CuntzSemigroup.ofMatrixPos a₀ ha₀ :=
    (CuntzSemigroup.mk_padTo X m hX_m).symm
  have hy_eq : ∀ i : Fin r, y i = CuntzSemigroup.ofMatrixPos (b₀ i) (hb₀ i) := fun i ↦ by
    rw [← hY i]; exact (CuntzSemigroup.mk_padTo (Y i) m (hY_m i)).symm
  let e := cuntzSemigroupMatrixOrderIso (A := A) hm
  have he_x : e.symm (CuntzSemigroup.mk X) = CuntzSemigroup.ofLevelOne a₀ ha₀ := by
    rw [hx_eq]; exact cuntzSemigroupMatrixOrderIso_symm_ofMatrixPos hm a₀ ha₀
  have he_y : ∀ i : Fin r, e.symm (y i) = CuntzSemigroup.ofLevelOne (b₀ i) (hb₀ i) := fun i ↦ by
    rw [hy_eq i]; exact cuntzSemigroupMatrixOrderIso_symm_ofMatrixPos hm (b₀ i) (hb₀ i)
  let M_norm : ℝ := max 1 (max ‖a₀‖ (Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i ↦ ‖b₀ i‖))
  have hM_ge1 : 1 ≤ M_norm := le_max_left _ _
  have hM_pos : 0 < M_norm := lt_of_lt_of_le zero_lt_one hM_ge1
  let c : ℝ := M_norm⁻¹
  have hc : 0 < c := inv_pos.mpr hM_pos
  have hcoe_smul (Z : CStarMatrix (Fin m) (Fin m) A) : c • Z = (c : ℂ) • Z :=
    CStarMatrix.ext fun i j ↦ (Complex.coe_smul c (Z i j)).symm
  let a : CStarMatrix (Fin m) (Fin m) A := c • a₀
  have ha : 0 ≤ a := smul_nonneg hc.le ha₀
  have ha1 : ‖a‖ ≤ 1 := by
    dsimp [a]; rw [hcoe_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    dsimp [c]; rw [inv_mul_le_iff₀ hM_pos, mul_one]
    exact (le_max_left _ _).trans (le_max_right _ _)
  let b : Fin r → CStarMatrix (Fin m) (Fin m) A := fun i ↦ c • b₀ i
  have hb : ∀ i, 0 ≤ b i := fun i ↦ smul_nonneg hc.le (hb₀ i)
  have hb1 : ∀ i, ‖b i‖ ≤ 1 := fun i ↦ by
    dsimp [b]; rw [hcoe_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    dsimp [c]; rw [inv_mul_le_iff₀ hM_pos, mul_one]
    exact ((Finset.le_sup' (fun j : Fin r ↦ ‖b₀ j‖) (Finset.mem_univ i)).trans
      (le_max_right _ _)).trans (le_max_right _ _)
  have ha_cuntz : CuntzSemigroup.ofLevelOne a ha = CuntzSemigroup.ofLevelOne a₀ ha₀ :=
    ofLevelOne_smul_eq hc ha₀
  have hb_cuntz : ∀ i : Fin r,
      CuntzSemigroup.ofLevelOne (b i) (hb i) = CuntzSemigroup.ofLevelOne (b₀ i) (hb₀ i) :=
    fun i ↦ ofLevelOne_smul_eq hc (hb₀ i)
  have hle_mat : ∀ i : Fin r,
      k • CuntzSemigroup.ofLevelOne a ha ≤ l • CuntzSemigroup.ofLevelOne (b i) (hb i) :=
    fun i ↦ by
      rw [ha_cuntz, hb_cuntz, ← he_x, ← he_y]
      simpa only [map_nsmul] using (OrderIsoClass.map_le_map_iff e.symm).mpr (hle i)
  have hATA_mat : InATAClass P' (CStarMatrix (Fin m) (Fin m) A) :=
    hA.cstarMatrix (fun B _ _ _ h ↦ hP'_mat m B hm h) hm
  have hmat_sum : CuntzSemigroup.ofLevelOne a ha ≤
      ∑ i : Fin r, CuntzSemigroup.ofLevelOne (b i) (hb i) :=
    CuntzSemigroup.ofLevelOne_le_of_forall_cutDown ha fun ε hε ↦
      levelOne_cutDown_le_sum_of_inATAClass hP'_her hP'_sf hr hlk hP'_comp hATA_mat
        ha ha1 hb hb1 hle_mat hε
  have he_le : e.symm (CuntzSemigroup.mk X) ≤ e.symm (∑ i : Fin r, y i) := by
    rw [map_sum, he_x, ← ha_cuntz]
    refine hmat_sum.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [hb_cuntz, he_y]
  exact (OrderIsoClass.map_le_map_iff e.symm).mp he_le

end UnifiedComparisonEngine

end Papers.arxiv_2101_09881
