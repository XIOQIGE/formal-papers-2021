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

public import Papers.arxiv_2101_09881.ComparisonCases

/-!
# Purely Positive Source Comparison Case (Case II)

Formalization of Case II of Theorems 3.1 and 3.2 in `arXiv:2101.09881v1`, where $a \in A_+$
($\|a\| \le 1$) is purely positive and each $q_i \in A$ ($i < r$) is a $*$-projection satisfying
$k \langle a \rangle \le l \langle q_i \rangle$ ($l < k$), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.09881».levelOne_cutDown_le_sum_caseII`: proves
  $\langle (a - \varepsilon)_+ \rangle \le \sum_{i < r} \langle q_i \rangle$ in Case II by
  splitting off a nonzero bump $d_0 \perp (a - \delta)_+$ inside $(a A a)_+$, transporting its
  nontrivial cut-down along $(\alpha, \beta_n)$ to bound the nested-corner cut-down on
  $(1 - e_n) A (1 - e_n)$, and recombining orthogonal cut-downs across $\gamma_n$ and
  $\beta_n \circ \alpha$.

## Source correspondence

Source: Qingzhai Fan and Xiaochun Fang, `arXiv:2101.09881v1`
(`main.tex`).
- Section 3, Theorem 3.1 Case II (`\label{thm:3.1}`, lines 273--362) and Theorem 3.2 Case II
  (`\label{thm:3.2}`, lines 696--814).
-/

public section
noncomputable section

open Filter
open scoped CStarAlgebra ComplexOrder Matrix Topology

universe u

namespace Papers.arxiv_2101_09881

/-- Purely positive source comparison pullback: if $a \in A_+$ ($\|a\| \le 1$) is purely positive,
each $q_i \in A$ ($i < r$) is a $*$-projection, and $k \langle a \rangle \le l \langle q_i \rangle$
($l < k$) in $A \in \mathrm{ATA}\mathcal{P}'$, then
$\langle (a - \varepsilon)_+ \rangle \le \sum_{i < r} \langle q_i \rangle$. -/
theorem levelOne_cutDown_le_sum_caseII
    {P' : CStarProperty.{u}}
    (hP'_her : ∀ (B D : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Nontrivial D]
      (ι : D →⋆ₙₐ[ℂ] B), Function.Injective ι → (NonUnitalStarAlgHom.range ι).IsHereditary →
      P' B → P' D)
    {r k l : ℕ} (hr : 1 ≤ r) (hlk : l < k)
    (hP'_comp : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B], P' B →
      ∀ (x : CuntzSemigroup B) (y : Fin r → CuntzSemigroup B),
        (∀ i, k • x ≤ l • y i) → x ≤ ∑ i, y i)
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hA : InATAClass P' A)
    {a : A} (ha : 0 ≤ a) (ha1 : ‖a‖ ≤ 1) (ha_pp : IsPurelyPositive a)
    {q : Fin r → A} (hq : ∀ i, IsStarProjection (q i))
    (hle : ∀ i : Fin r,
      k • CuntzSemigroup.ofLevelOne a ha ≤
        l • CuntzSemigroup.ofLevelOne (q i) (hq i).nonneg)
    {ε : ℝ} (hε : 0 < ε) :
    CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown ε a)
        (CStarAlgebra.cutDown_nonneg ε a) ≤
      ∑ i : Fin r, CuntzSemigroup.ofLevelOne (q i) (hq i).nonneg := by
  classical
  have hk : 1 ≤ k := by omega
  let δ : ℝ := min (ε / 4) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_eps4 : δ ≤ ε / 4 := min_le_left _ _
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
  let f : ℝ → ℝ := fun t ↦ max (min t (δ - t)) 0
  have hf_c : Continuous f :=
    (continuous_id.min (continuous_const.sub continuous_id)).max continuous_const
  have hpp_bump := cfcₙ_ne_zero_and_cutDown_add_cuntzSubequiv_of_isPurelyPositive ha_pp ha1 hδ
    hf_c (by simp [f]) (fun _ _ ↦ le_max_right _ _)
    (fun t ht ↦ max_le ((min_le_right t (δ - t)).trans (by linarith [ht.1])) zero_le_one)
    (fun t ht ↦ max_eq_right ((min_le_right t (δ - t)).trans (by linarith [ht.1])))
    (fun t ht ↦ lt_max_of_lt_left (lt_min ht.1 (by linarith [ht.2, min_le_left δ 1])))
  rcases hpp_bump with ⟨hd₀_ne, horth_ad, hd₀1, hcuntz_a'⟩
  let a₁ : A := CStarAlgebra.cutDown δ a
  let d₀ : A := cfcₙ f a
  let a' : A := a₁ + d₀
  have ha₁ : 0 ≤ a₁ := CStarAlgebra.cutDown_nonneg δ a
  have hd₀ : 0 ≤ d₀ := cfcₙ_nonneg fun _ _ ↦ le_max_right _ _
  have ha' : 0 ≤ a' := add_nonneg ha₁ hd₀
  have hspec_Icc : ∀ t ∈ quasispectrum ℝ a, t ∈ Set.Icc (0 : ℝ) 1 := fun t ht ↦ by
    have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg a ha t ht
    have hqn : t ≤ ‖a‖ := by
      simpa [Real.norm_of_nonneg ht0] using
        NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le a ht ha.isSelfAdjoint
    exact ⟨ht0, hqn.trans ha1⟩
  have ha₁1 : ‖a₁‖ ≤ 1 := by
    dsimp [a₁]; rw [CStarAlgebra.cutDown_def]
    refine norm_cfcₙ_le fun t ht ↦ ?_
    have hI := hspec_Icc t ht
    rw [Real.norm_of_nonneg (CStarAlgebra.cutFun_nonneg δ t), CStarAlgebra.cutFun_apply]
    exact max_le (by linarith [hI.2]) zero_le_one
  have ha'1 : ‖a'‖ ≤ 1 := by
    have hsum_cfc : a' = cfcₙ (fun t ↦ CStarAlgebra.cutFun δ t + f t) a := by
      dsimp [a', a₁, d₀]; rw [CStarAlgebra.cutDown_def,
        cfcₙ_add (CStarAlgebra.cutFun δ) f a (CStarAlgebra.continuous_cutFun δ).continuousOn
          (CStarAlgebra.cutFun_zero_of_nonneg hδ.le) hf_c.continuousOn (by simp [f])]
    rw [hsum_cfc]
    refine norm_cfcₙ_le fun t ht ↦ ?_
    have hI := hspec_Icc t ht
    have hnn : 0 ≤ CStarAlgebra.cutFun δ t + f t :=
      add_nonneg (CStarAlgebra.cutFun_nonneg δ t) (le_max_right _ _)
    rw [Real.norm_of_nonneg hnn]
    by_cases htδ : t ≤ δ
    · have hc0 : CStarAlgebra.cutFun δ t = 0 := by
        rw [CStarAlgebra.cutFun_apply]; exact max_eq_right (by linarith)
      rw [hc0, zero_add]; exact max_le ((min_le_left _ _).trans hI.2) zero_le_one
    · push Not at htδ
      have hf0' : f t = 0 := max_eq_right ((min_le_right _ _).trans (by linarith))
      rw [hf0', add_zero, CStarAlgebra.cutFun_apply]
      exact max_le (by linarith [hI.2]) zero_le_one
  have ha'_le_a : CuntzSemigroup.ofLevelOne a' ha' ≤ CuntzSemigroup.ofLevelOne a ha :=
    (CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff ha' ha).mpr hcuntz_a'
  have ha₁_le_a' : CuntzSemigroup.ofLevelOne a₁ ha₁ ≤ CuntzSemigroup.ofLevelOne a' ha' :=
    (CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff ha₁ ha').mpr
      (CStarAlgebra.CuntzSubequiv.of_le ha₁ (le_add_of_nonneg_right hd₀))
  have hle_a' : ∀ i : Fin r,
      k • CuntzSemigroup.ofLevelOne a' ha' ≤ l • CuntzSemigroup.ofLevelOne (q i) (hq i).nonneg :=
    fun i ↦ (nsmul_le_nsmul_right ha'_le_a k).trans (hle i)
  have hle_a₁ : ∀ i : Fin r,
      k • CuntzSemigroup.ofLevelOne a₁ ha₁ ≤ l • CuntzSemigroup.ofLevelOne (q i) (hq i).nonneg :=
    fun i ↦ (nsmul_le_nsmul_right ha₁_le_a' k).trans (hle_a' i)
  have hd₀_norm_pos : 0 < ‖d₀‖ := norm_pos_iff.mpr hd₀_ne
  let θ : ℝ := min (δ / 2) (‖d₀‖ / 4)
  have hθ : 0 < θ := lt_min (half_pos hδ) (by positivity)
  have hθ_le_δ2 : θ ≤ δ / 2 := min_le_left _ _
  have hθ_le_d4 : θ ≤ ‖d₀‖ / 4 := min_le_right _ _
  let δ₀ : ℝ := θ ^ 3 / 64
  have hδ₀ : 0 < δ₀ := by positivity
  have hθ_le_eighth : θ ≤ 1 / 8 := hθ_le_δ2.trans (by linarith)
  have hδ₀_le_θ64 : δ₀ ≤ θ / 64 := by
    dsimp [δ₀]
    have hsq : θ ^ 2 ≤ 1 := by nlinarith [hθ.le, hθ_le_eighth]
    have hcube : θ ^ 3 ≤ θ := by nlinarith [hθ.le, hsq]
    linarith
  choose V' hV' using fun i : Fin r ↦
    exists_diag_compression_of_nsmul_ofLevelOne_le hlk.le ha' (hq i).nonneg (hle_a' i) hδ₀
  choose V₁ hV₁ using fun i : Fin r ↦
    exists_diag_compression_of_nsmul_ofLevelOne_le hlk.le ha₁ (hq i).nonneg (hle_a₁ i) hδ₀
  let MV_τ : ℝ := Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i ↦
    max (((k : ℝ) * (k : ℝ) * ‖V' i‖) ^ 2 * (k : ℝ))
      (5 * ((k : ℝ) ^ 2 * ‖V₁ i‖) ^ 2 * (k : ℝ))
  have hMV_τ_ge : ∀ i : Fin r,
      max (((k : ℝ) * (k : ℝ) * ‖V' i‖) ^ 2 * (k : ℝ))
        (5 * ((k : ℝ) ^ 2 * ‖V₁ i‖) ^ 2 * (k : ℝ)) ≤ MV_τ := fun i ↦
    Finset.le_sup'
      (fun j ↦ max (((k : ℝ) * (k : ℝ) * ‖V' j‖) ^ 2 * (k : ℝ))
        (5 * ((k : ℝ) ^ 2 * ‖V₁ j‖) ^ 2 * (k : ℝ))) (Finset.mem_univ i)
  have hMV_τ_nn : 0 ≤ MV_τ := le_trans (le_max_of_le_left (by positivity)) (hMV_τ_ge ⟨0, hr⟩)
  let τ : ℝ := min δ₀ (δ₀ / (MV_τ + 1))
  have hτ : 0 < τ := lt_min hδ₀ (div_pos hδ₀ (by positivity))
  have hτ_V' : ∀ i : Fin r, ((k : ℝ) * (k : ℝ) * ‖V' i‖) ^ 2 * (k : ℝ) * (2 * τ) ≤ 2 * δ₀ :=
    fun i ↦ by
      have h1 : ((k : ℝ) * (k : ℝ) * ‖V' i‖) ^ 2 * (k : ℝ) ≤ MV_τ :=
        (le_max_left _ _).trans (hMV_τ_ge i)
      have h2 : τ ≤ δ₀ / (MV_τ + 1) := min_le_right _ _
      have h3 : ((k : ℝ) * (k : ℝ) * ‖V' i‖) ^ 2 * (k : ℝ) * τ ≤ δ₀ := by
        calc ((k : ℝ) * (k : ℝ) * ‖V' i‖) ^ 2 * (k : ℝ) * τ
            ≤ (MV_τ + 1) * (δ₀ / (MV_τ + 1)) :=
              mul_le_mul (by linarith) h2 hτ.le (by positivity)
          _ = δ₀ := by field_simp
      linarith
  have hτ_V₁ : ∀ i : Fin r, 5 * ((k : ℝ) ^ 2 * ‖V₁ i‖) ^ 2 * (k : ℝ) * (2 * τ) ≤ 8 * δ₀ :=
    fun i ↦ by
      have h1 : 5 * ((k : ℝ) ^ 2 * ‖V₁ i‖) ^ 2 * (k : ℝ) ≤ MV_τ :=
        (le_max_right _ _).trans (hMV_τ_ge i)
      have h2 : τ ≤ δ₀ / (MV_τ + 1) := min_le_right _ _
      have h3 : 5 * ((k : ℝ) ^ 2 * ‖V₁ i‖) ^ 2 * (k : ℝ) * τ ≤ δ₀ := by
        calc 5 * ((k : ℝ) ^ 2 * ‖V₁ i‖) ^ 2 * (k : ℝ) * τ
            ≤ (MV_τ + 1) * (δ₀ / (MV_τ + 1)) :=
              mul_le_mul (by linarith) h2 hτ.le (by positivity)
          _ = δ₀ := by field_simp
      linarith
  let MV_η : ℝ := Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i ↦
    8 * (k : ℝ) ^ 3 * (max ‖V' i‖ ‖V₁ i‖ + 1) ^ 2
  have hMV_η_ge : ∀ i : Fin r, 8 * (k : ℝ) ^ 3 * (max ‖V' i‖ ‖V₁ i‖ + 1) ^ 2 ≤ MV_η := fun i ↦
    Finset.le_sup' (fun j ↦ 8 * (k : ℝ) ^ 3 * (max ‖V' j‖ ‖V₁ j‖ + 1) ^ 2) (Finset.mem_univ i)
  have hMV_η_nn : 0 ≤ MV_η := le_trans (by positivity) (hMV_η_ge ⟨0, hr⟩)
  let η : ℝ := min τ (δ₀ / (MV_η + 1))
  have hη : 0 < η := lt_min hτ (div_pos hδ₀ (by positivity))
  have hη_le_τ : η ≤ τ := min_le_left _ _
  have hη_le_δ₀ : η ≤ δ₀ := hη_le_τ.trans (min_le_left _ _)
  have hη_V' : ∀ i : Fin r, 2 * (k : ℝ) ^ 2 * (k : ℝ) * (‖V' i‖ + 1) ^ 2 * η ≤ δ₀ := fun i ↦ by
    have h1 : 2 * (k : ℝ) ^ 2 * (k : ℝ) * (‖V' i‖ + 1) ^ 2 ≤ MV_η := by
      have hle_m : (‖V' i‖ + 1) ^ 2 ≤ (max ‖V' i‖ ‖V₁ i‖ + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith [le_max_left ‖V' i‖ ‖V₁ i‖]) 2
      have hk3 : 0 ≤ (k : ℝ) ^ 3 := by positivity
      have hrew : 2 * (k : ℝ) ^ 2 * (k : ℝ) = 2 * (k : ℝ) ^ 3 := by ring
      rw [hrew]; nlinarith [hMV_η_ge i]
    calc 2 * (k : ℝ) ^ 2 * (k : ℝ) * (‖V' i‖ + 1) ^ 2 * η
        ≤ (MV_η + 1) * (δ₀ / (MV_η + 1)) :=
          mul_le_mul (by linarith) (min_le_right _ _) hη.le (by positivity)
      _ = δ₀ := by field_simp
  have hη_V₁ : ∀ i : Fin r, 8 * (k : ℝ) ^ 3 * (‖V₁ i‖ + 1) ^ 2 * η ≤ δ₀ := fun i ↦ by
    have h1 : 8 * (k : ℝ) ^ 3 * (‖V₁ i‖ + 1) ^ 2 ≤ MV_η := by
      have hle_m : (‖V₁ i‖ + 1) ^ 2 ≤ (max ‖V' i‖ ‖V₁ i‖ + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith [le_max_right ‖V' i‖ ‖V₁ i‖]) 2
      have hk3 : 0 ≤ (k : ℝ) ^ 3 := by positivity
      nlinarith [hMV_η_ge i]
    calc 8 * (k : ℝ) ^ 3 * (‖V₁ i‖ + 1) ^ 2 * η
        ≤ (MV_η + 1) * (δ₀ / (MV_η + 1)) :=
          mul_le_mul (by linarith) (min_le_right _ _) hη.le (by positivity)
      _ = δ₀ := by field_simp
  let F₀ : Finset A := insert 0 (insert a₁ {d₀})
  let F₁ : Finset A := Finset.univ.image q
  let F₂ : Finset A := cstarMatrixEntryFinset V' (fun _ x ↦ x)
  let F₃ : Finset A := cstarMatrixEntryFinset V' (fun _ x ↦ star x)
  let F₄ : Finset A := cstarMatrixEntryFinset V' (fun i x ↦ x * q i)
  let F₅ : Finset A := cstarMatrixEntryFinset V₁ (fun _ x ↦ x)
  let F₆ : Finset A := cstarMatrixEntryFinset V₁ (fun _ x ↦ star x)
  let F : Finset A := F₀ ∪ (F₁ ∪ (F₂ ∪ (F₃ ∪ (F₄ ∪ (F₅ ∪ F₆)))))
  have h0F : (0 : A) ∈ F := Finset.mem_union_left _ (Finset.mem_insert_self 0 _)
  have ha₁F : a₁ ∈ F := Finset.mem_union_left _
    (Finset.mem_insert_of_mem (Finset.mem_insert_self a₁ _))
  have hd₀F : d₀ ∈ F := Finset.mem_union_left _
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self d₀)))
  have hqF (i : Fin r) : q i ∈ F := Finset.mem_union_right _ <| Finset.mem_union_left _ <|
    Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hV'F (i : Fin r) (p q_ : Fin k) : V' i p q_ ∈ F :=
    Finset.mem_union_right _ <| Finset.mem_union_right _ <| Finset.mem_union_left _ <|
      mem_cstarMatrixEntryFinset V' (fun _ x ↦ x) i p q_
  have hV'starF (i : Fin r) (p q_ : Fin k) : star (V' i p q_) ∈ F :=
    Finset.mem_union_right _ <| Finset.mem_union_right _ <| Finset.mem_union_right _ <|
      Finset.mem_union_left _ <| mem_cstarMatrixEntryFinset V' (fun _ x ↦ star x) i p q_
  have hV'qF (i : Fin r) (p q_ : Fin k) : V' i p q_ * q i ∈ F :=
    Finset.mem_union_right _ <| Finset.mem_union_right _ <| Finset.mem_union_right _ <|
      Finset.mem_union_right _ <| Finset.mem_union_left _ <|
        mem_cstarMatrixEntryFinset V' (fun j x ↦ x * q j) i p q_
  have hV₁F (i : Fin r) (p q_ : Fin k) : V₁ i p q_ ∈ F :=
    Finset.mem_union_right _ <| Finset.mem_union_right _ <| Finset.mem_union_right _ <|
      Finset.mem_union_right _ <| Finset.mem_union_right _ <| Finset.mem_union_left _ <|
        mem_cstarMatrixEntryFinset V₁ (fun _ x ↦ x) i p q_
  have hV₁starF (i : Fin r) (p q_ : Fin k) : star (V₁ i p q_) ∈ F :=
    Finset.mem_union_right _ <| Finset.mem_union_right _ <| Finset.mem_union_right _ <|
      Finset.mem_union_right _ <| Finset.mem_union_right _ <| Finset.mem_union_right _ <|
        mem_cstarMatrixEntryFinset V₁ (fun _ x ↦ star x) i p q_
  have _ : Nontrivial A := hA.1.1
  obtain ⟨B, iCS, iPO, iSOR, hPB, α, β, γ, hβc, hγc, horth, ⟨hα1, hproj⟩, hrem, hαemb,
    ⟨hβmul, hβnorm⟩, _⟩ := hA.2 η hη F 1 zero_le_one one_ne_zero
  let _ : CStarAlgebra B := iCS; let _ : PartialOrder B := iPO; let _ : StarOrderedRing B := iSOR
  have hαc : IsContractiveCP α := isContractiveCP_of_map_one hα1
  have hq1 : ∀ i, ‖q i‖ ≤ 1 := fun i ↦ (hq i).norm_le
  have hev1 := eventually_stageOne_cutDown_le_sum (hP'_comp B hPB)
    ha' (fun i ↦ (hq i).nonneg) hq1 V' hδ₀ hη (by positivity : 0 ≤ 2 * τ)
    hη_V' hτ_V' hV' h0F hqF hV'F hV'qF hV'starF α β hαc hαemb hβc hβmul
  have hev2 : ∀ᶠ n in atTop, ‖β n (α a₁ * α d₀) - β n (α a₁) * β n (α d₀)‖ < η :=
    (tendsto_order.mp (hβmul (α a₁) (α d₀))).2 η hη
  have hαd₀_gt : 2 * θ < ‖α d₀‖ := by
    have hgt := hαemb.2 d₀ hd₀F
    linarith
  have hev3 : ∀ᶠ n in atTop, 2 * θ < ‖β n (α d₀)‖ :=
    (tendsto_order.mp (hβnorm (α d₀))).1 (2 * θ) hαd₀_gt
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := ((hev1.and hev2).and hev3).exists
  let c_d : A := CStarAlgebra.cutDown θ (β n (α d₀))
  have hc_d_nn : 0 ≤ c_d := CStarAlgebra.cutDown_nonneg θ (β n (α d₀))
  have hc_d_ne : c_d ≠ 0 := fun h0 ↦ by
    have hle := (CStarAlgebra.cutDown_eq_zero_iff (map_nonneg (β n) (map_nonneg α hd₀))
      hθ.le).mp h0
    linarith
  have hmul_β : ‖β n (α a₁) * β n (α d₀)‖ ≤ 2 * δ₀ := by
    have hmul_α : ‖α a₁ * α d₀‖ < η := by
      have h := hαemb.1 a₁ ha₁F d₀ hd₀F
      rwa [horth_ad, map_zero, zero_sub, norm_neg] at h
    have h1 : ‖β n (α a₁ * α d₀)‖ < η := (hβc n _).trans_lt hmul_α
    have htri : ‖β n (α a₁) * β n (α d₀)‖ ≤
        ‖β n (α a₁ * α d₀)‖ + ‖β n (α a₁ * α d₀) - β n (α a₁) * β n (α d₀)‖ := by
      have heq : β n (α a₁) * β n (α d₀) =
          β n (α a₁ * α d₀) - (β n (α a₁ * α d₀) - β n (α a₁) * β n (α d₀)) := by abel
      nth_rw 1 [heq]
      exact norm_sub_le (β n (α a₁ * α d₀)) (β n (α a₁ * α d₀) - β n (α a₁) * β n (α d₀))
    linarith
  have hsuper :
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown θ (β n (α a₁)))
        (CStarAlgebra.cutDown_nonneg θ (β n (α a₁))) +
      CuntzSemigroup.ofLevelOne c_d hc_d_nn ≤
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (10 * δ₀) (β n (α a')))
        (CStarAlgebra.cutDown_nonneg (10 * δ₀) (β n (α a'))) := by
    have hsum_eq : β n (α a₁) + β n (α d₀) = β n (α a') := by dsimp [a']; rw [map_add, map_add]
    have hsub : (⟨CStarAlgebra.cutDown (10 * δ₀) (β n (α a₁) + β n (α d₀)),
        CStarAlgebra.cutDown_nonneg (10 * δ₀) _⟩ : {w : A // 0 ≤ w}) =
        ⟨CStarAlgebra.cutDown (10 * δ₀) (β n (α a')),
          CStarAlgebra.cutDown_nonneg (10 * δ₀) _⟩ :=
      Subtype.ext (by rw [hsum_eq])
    have h1 := CuntzSemigroup.ofLevelOne_cutDown_add_le_of_norm_mul_le
      (map_nonneg (β n) (map_nonneg α ha₁)) (map_nonneg (β n) (map_nonneg α hd₀))
      ((hβc n _).trans ((hαc a₁).trans ha₁1)) ((hβc n _).trans ((hαc d₀).trans hd₀1))
      (by positivity : 0 ≤ 10 * δ₀) hθ
      (by have hθ3 : 0 < θ ^ 3 := pow_pos hθ 3; dsimp [δ₀] at hmul_β ⊢; linarith)
    exact h1.trans_eq (congrArg
      (fun z : {w : A // 0 ≤ w} ↦ CuntzSemigroup.ofLevelOne z.1 z.2) hsub)
  have hnested := exists_nested_corner_cutDown_bound hP'_her hr hk hP'_comp hA ha₁ ha₁1
    (fun i ↦ (hq i).nonneg) hq1 V₁ hδ₀ hη (by positivity : 0 < 2 * τ) hη_V₁ hτ_V₁ hV₁
    α (β n) (γ n) hαc (hβc n) (hγc n) (hproj n).2.1 (hproj n).2.2 (horth n)
    (hrem a₁ ha₁F n) (fun i ↦ hrem (q i) (hqF i) n)
    (fun i p q_ ↦ hrem (V₁ i p q_) (hV₁F i p q_) n)
    (fun i p q_ ↦ hrem (star (V₁ i p q_)) (hV₁starF i p q_) n)
    (CuntzSemigroup.ofLevelOne c_d hc_d_nn)
    (fun he0 ↦ by
      obtain ⟨d_E, hd_E, hd_E0, hd_sub⟩ :=
        exists_corner_pos_cuntzSubequiv hA.1 (hproj n).2.1 he0 hc_d_nn hc_d_ne
      exact ⟨d_E, hd_E, hd_E0,
        (CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff _ hc_d_nn).mpr hd_sub⟩)
  have ha₁_split :
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (δ₀ + 24 * δ₀ + θ) a₁)
        (CStarAlgebra.cutDown_nonneg _ a₁) ≤
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (24 * δ₀) (γ n a₁))
        (CStarAlgebra.cutDown_nonneg _ (γ n a₁)) +
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown θ (β n (α a₁)))
        (CStarAlgebra.cutDown_nonneg θ (β n (α a₁))) := by
    refine CuntzSemigroup.ofLevelOne_cutDown_le_add_of_norm_sub_le
      ha₁ (map_nonneg (γ n) ha₁) (map_nonneg (β n) (map_nonneg α ha₁))
      hδ₀.le (by positivity) hθ.le ?_
    rw [← sub_sub]; exact (hrem a₁ ha₁F n).le.trans hη_le_δ₀
  have hcut_a :
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown ε a)
        (CStarAlgebra.cutDown_nonneg ε a) ≤
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (δ₀ + 24 * δ₀ + θ) a₁)
        (CStarAlgebra.cutDown_nonneg _ a₁) := by
    have heq : CStarAlgebra.cutDown (δ₀ + 24 * δ₀ + θ) a₁ =
        CStarAlgebra.cutDown (δ + (δ₀ + 24 * δ₀ + θ)) a := by
      dsimp [a₁]
      rw [CStarAlgebra.cutDown_cutDown a hδ.le (by positivity)]
    have hsub : (⟨CStarAlgebra.cutDown (δ + (δ₀ + 24 * δ₀ + θ)) a,
        CStarAlgebra.cutDown_nonneg _ a⟩ : {w : A // 0 ≤ w}) =
        ⟨CStarAlgebra.cutDown (δ₀ + 24 * δ₀ + θ) a₁,
          CStarAlgebra.cutDown_nonneg _ a₁⟩ :=
      Subtype.ext heq.symm
    have hle_eps : δ + (δ₀ + 24 * δ₀ + θ) ≤ ε := by linarith
    exact (ofLevelOne_cutDown_mono (by positivity) hle_eps).trans_eq
      (congrArg (fun z : {w : A // 0 ≤ w} ↦ CuntzSemigroup.ofLevelOne z.1 z.2) hsub)
  have hcomb :
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (24 * δ₀) (γ n a₁))
        (CStarAlgebra.cutDown_nonneg _ (γ n a₁)) +
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown θ (β n (α a₁)))
        (CStarAlgebra.cutDown_nonneg θ (β n (α a₁))) ≤
      ∑ i : Fin r, CuntzSemigroup.ofLevelOne (q i) (hq i).nonneg := by
    calc CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (24 * δ₀) (γ n a₁))
            (CStarAlgebra.cutDown_nonneg _ (γ n a₁)) +
          CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown θ (β n (α a₁)))
            (CStarAlgebra.cutDown_nonneg θ (β n (α a₁)))
        ≤ (CuntzSemigroup.ofLevelOne c_d hc_d_nn +
            ∑ i : Fin r, CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (2 * τ) (γ n (q i)))
              (CStarAlgebra.cutDown_nonneg _ _)) +
          CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown θ (β n (α a₁)))
            (CStarAlgebra.cutDown_nonneg θ (β n (α a₁))) := add_le_add_left hnested _
      _ = (CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown θ (β n (α a₁)))
            (CStarAlgebra.cutDown_nonneg θ (β n (α a₁))) +
          CuntzSemigroup.ofLevelOne c_d hc_d_nn) +
          ∑ i : Fin r, CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (2 * τ) (γ n (q i)))
            (CStarAlgebra.cutDown_nonneg _ _) := by abel
      _ ≤ (∑ i : Fin r, CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (2 * τ) (β n (α (q i))))
            (CStarAlgebra.cutDown_nonneg _ _)) +
          ∑ i : Fin r, CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (2 * τ) (γ n (q i)))
            (CStarAlgebra.cutDown_nonneg _ _) :=
          add_le_add_left (hsuper.trans hn1) _
      _ = ∑ i : Fin r,
            (CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (2 * τ) (γ n (q i)))
              (CStarAlgebra.cutDown_nonneg _ _) +
             CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (2 * τ) (β n (α (q i))))
              (CStarAlgebra.cutDown_nonneg _ _)) := by
          rw [add_comm, Finset.sum_add_distrib]
      _ ≤ ∑ i : Fin r, CuntzSemigroup.ofLevelOne (q i) (hq i).nonneg :=
          Finset.sum_le_sum fun i _ ↦ ofLevelOne_cutDown_orthog_recombine α (β n) (γ n) hαc
            (hproj n).2.1 (hproj n).1 (horth n 1 1).1 (hq i).nonneg (hq1 i) hτ
            ((hrem (q i) (hqF i) n).le.trans hη_le_τ)
  exact hcut_a.trans (ha₁_split.trans hcomb)

end Papers.arxiv_2101_09881
