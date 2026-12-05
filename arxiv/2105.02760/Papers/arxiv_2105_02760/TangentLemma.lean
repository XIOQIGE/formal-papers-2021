module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Eberhard, "Sharply transitive sets in
   $\mathrm{PGL}_2(K)$", arXiv:2105.02760, https://arxiv.org/abs/2105.02760, DOI:
   https://doi.org/10.1515/advgeom-2021-0029. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GroupAction.SharplyTransitive
public import Papers.arxiv_2105_02760.ProjectiveLineOps

/-!
# Eberhard's Key Lemma on Sharply Transitive Subsets of $\mathrm{PGL}(2, K)$

Formalization of Eberhard's finite-field analog of Segre's "lemma of the tangents" for sharply
transitive subsets $S \subseteq \mathrm{PGL}(2, K)$ acting on $\mathbb{P}_K(K^2)$, proved
unconditionally for all finite fields $K$ including any coincidences $g_1 = g_4$ or $g_2 = g_3$.

## Main declarations

* `Papers.arxiv_2105_02760.eberhard_key_lemma`: product relation
  $b_1 d_2 a_3 c_4 = c_1 a_2 d_3 b_4$ for four elements of a sharply transitive subset
  $S \subseteq \mathrm{PGL}(2, K)$ having vanishing $(0,0)$-, $(0,1)$-, $(1,0)$-, and
  $(1,1)$-entries respectively.

## Source correspondence

* `P1.tex` (the key lemma on sharply transitive subsets of
  $\mathrm{PGL}(2, K)$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_02760

open scoped LinearAlgebra.Projectivization MatrixGroups Matrix
open Matrix Matrix.ProjGenLinGroup CircleGeometry PaperLib

private lemma inv_smul_bijective {G X : Type*} [Group G] [MulAction G X] {S : Set G}
    (hS : MulAction.IsSharplyTransitive X S) (x₀ : X) :
    Function.Bijective (fun g : S ↦ (g : G)⁻¹ • x₀) := by
  refine ⟨fun g h hgh ↦ Subtype.ext ?_, fun y ↦ ?_⟩
  · have hgh' : (g : G)⁻¹ • x₀ = (h : G)⁻¹ • x₀ := hgh
    have hg : (g : G) • ((h : G)⁻¹ • x₀) = x₀ := by rw [← hgh', smul_inv_smul]
    exact hS.eq_of_mem_of_smul_eq g.2 h.2 hg (smul_inv_smul _ _)
  · obtain ⟨g, hg, hgy⟩ := hS.exists_mem_smul_eq y x₀
    exact ⟨⟨g, hg⟩, inv_smul_eq_iff.mpr hgy.symm⟩

private lemma prod_filter_eq_neg_one {K α : Type*} [Field K] [Finite K] [Fintype α]
    [DecidableEq α] (a₀ a₁ : α) (φ : α → ℙ K (Fin 2 → K)) (hφ : Function.Bijective φ)
    (ha₀ : φ a₀ = projZero K) (ha₁ : φ a₁ = projInfty K) (val : α → K) (ψ : Kˣ ≃ Kˣ)
    (hval : ∀ (a : α) (u : Kˣ), φ a = projChart (u : K) → val a = (ψ u : K)) :
    (∏ a : α, if a = a₀ ∨ a = a₁ then (1 : K) else val a) = -1 := by
  classical
  let _ := Fintype.ofFinite Kˣ
  let e : α ≃ ℙ K (Fin 2 → K) := Equiv.ofBijective φ hφ
  have he (a : α) : e a = φ a := rfl
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
  have hbij : (∏ u : Kˣ, (ψ u : K)) =
      ∏ a ∈ Finset.univ with ¬(a = a₀ ∨ a = a₁), val a := by
    refine Finset.prod_bij (fun u _ ↦ e.symm (projChart (u : K))) (fun u _ ↦ ?_)
      (fun u₁ _ u₂ _ h ↦ ?_) (fun a ha ↦ ?_) (fun u _ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      refine ⟨fun h0 ↦ u.ne_zero (projChart_injective ?_), fun h1 ↦ ?_⟩
      · calc projChart (u : K) = e (e.symm (projChart (u : K))) := (e.apply_symm_apply _).symm
        _ = φ a₀ := by rw [h0, he]
        _ = projChart 0 := ha₀.trans projChart_zero.symm
      · exact projChart_ne_projInfty (u : K) <|
          calc projChart (u : K) = e (e.symm (projChart (u : K))) := (e.apply_symm_apply _).symm
          _ = φ a₁ := by rw [h1, he]
          _ = projInfty K := ha₁
    · exact Units.ext <| projChart_injective <| by simpa using congrArg e h
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at ha
      have hInf : φ a ≠ projInfty K := fun h ↦ ha.2 (hφ.injective (h.trans ha₁.symm))
      have h0 : φ a ≠ projZero K := fun h ↦ ha.1 (hφ.injective (h.trans ha₀.symm))
      rcases projLine_eq_projInfty_or_exists_projChart (φ a) with hInf' | ⟨r, hr⟩
      · exact (hInf hInf').elim
      · have hr0 : r ≠ 0 := fun hr0 ↦ h0 (by rw [hr, hr0, projChart_zero])
        refine ⟨Units.mk0 r hr0, Finset.mem_univ _, ?_⟩
        exact e.symm_apply_eq.mpr hr.symm
    · exact (hval _ u (e.apply_symm_apply (projChart (u : K)))).symm
  rw [← hbij, Equiv.prod_comp ψ (fun u : Kˣ ↦ (u : K)), ← Units.coe_prod,
    FiniteField.prod_univ_units_id_eq_neg_one, Units.val_neg, Units.val_one]

private lemma mul_entry_eq_of_mk_eq {K : Type*} [Field K] {M N : GL (Fin 2) K}
    (h : (mk M : PGL(2, K)) = mk N) (i₁ j₁ i₂ j₂ : Fin 2) :
    M i₁ j₁ * N i₂ j₂ = M i₂ j₂ * N i₁ j₁ := by
  obtain ⟨u, rfl⟩ := mk_eq_mk_iff.mp h
  simp [Matrix.mul_diagonal]
  ring

/-- Analog of Segre's "lemma of the tangents" in $\mathrm{PGL}(2, K)$: for any finite field
$K$ and any sharply transitive subset $S \subseteq \mathrm{PGL}(2, K)$ on $\mathbb{P}_K(K^2)$
containing elements $g_1, g_2, g_3, g_4$ represented by $M_1, M_2, M_3, M_4 \in \mathrm{GL}(2, K)$
with vanishing $(0, 0)$-, $(0, 1)$-, $(1, 0)$-, and $(1, 1)$-entries respectively, their remaining
entries satisfy $b_1 d_2 a_3 c_4 = c_1 a_2 d_3 b_4$ (unconditionally, including any coincidences
$g_1 = g_4$ or $g_2 = g_3$). -/
theorem eberhard_key_lemma {K : Type*} [Field K] [Finite K] {S : Set PGL(2, K)}
    (hS : MulAction.IsSharplyTransitive (ℙ K (Fin 2 → K)) S)
    {M₁ M₂ M₃ M₄ : GL (Fin 2) K}
    (hMem₁ : (mk M₁ : PGL(2, K)) ∈ S) (hMem₂ : (mk M₂ : PGL(2, K)) ∈ S)
    (hMem₃ : (mk M₃ : PGL(2, K)) ∈ S) (hMem₄ : (mk M₄ : PGL(2, K)) ∈ S)
    (hM₁ : M₁ 0 0 = 0) (hM₂ : M₂ 0 1 = 0) (hM₃ : M₃ 1 0 = 0) (hM₄ : M₄ 1 1 = 0) :
    M₁ 0 1 * M₂ 1 1 * M₃ 0 0 * M₄ 1 0 = M₁ 1 0 * M₂ 0 0 * M₃ 1 1 * M₄ 0 1 := by
  classical
  have hP_fin : Finite (ℙ K (Fin 2 → K)) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_projLine]; omega)
  have hS_fin : Finite S := Finite.of_equiv _ (MulAction.equivOfBasepoint hS (projInfty K)).symm
  let _ := Fintype.ofFinite S
  let g₁ : PGL(2, K) := mk M₁
  let g₂ : PGL(2, K) := mk M₂
  let g₃ : PGL(2, K) := mk M₃
  let g₄ : PGL(2, K) := mk M₄
  let s₁ : S := ⟨g₁, hMem₁⟩
  let s₂ : S := ⟨g₂, hMem₂⟩
  let s₃ : S := ⟨g₃, hMem₃⟩
  let s₄ : S := ⟨g₄, hMem₄⟩
  have hg₁ : g₁ • projInfty K = projZero K := mk_smul_projInfty_eq_projZero_iff.mpr hM₁
  have hg₂ : g₂ • projZero K = projZero K := mk_smul_projZero_eq_projZero_iff.mpr hM₂
  have hg₃ : g₃ • projInfty K = projInfty K := mk_smul_projInfty_eq_projInfty_iff.mpr hM₃
  have hg₄ : g₄ • projZero K = projInfty K := mk_smul_projZero_eq_projInfty_iff.mpr hM₄
  have hg₁₂ : g₁ ≠ g₂ := fun h ↦ projInfty_ne_projZero (F := K) <|
    MulAction.injective g₁ (hg₁.trans (h ▸ hg₂).symm)
  have hg₁₃ : g₁ ≠ g₃ := fun h ↦ projInfty_ne_projZero (F := K) <| hg₃.symm.trans (h ▸ hg₁)
  have hg₂₄ : g₂ ≠ g₄ := fun h ↦ projInfty_ne_projZero (F := K) <| hg₄.symm.trans (h ▸ hg₂)
  have hg₃₄ : g₃ ≠ g₄ := fun h ↦ projInfty_ne_projZero (F := K) <|
    MulAction.injective g₃ (hg₃.trans (h ▸ hg₄).symm)
  have hs₁₂ : s₁ ≠ s₂ := fun h ↦ hg₁₂ (congrArg Subtype.val h)
  have hs₁₃ : s₁ ≠ s₃ := fun h ↦ hg₁₃ (congrArg Subtype.val h)
  have hs₂₄ : s₂ ≠ s₄ := fun h ↦ hg₂₄ (congrArg Subtype.val h)
  have hs₃₄ : s₃ ≠ s₄ := fun h ↦ hg₃₄ (congrArg Subtype.val h)
  let f₁ : S → K := fun g ↦ if g = s₁ ∨ g = s₃ then 1 else entryRatioCA g.1
  let f₂ : S → K := fun g ↦ if g = s₂ ∨ g = s₄ then 1 else entryRatioBD g.1
  let f₃ : S → K := fun g ↦ if g = s₂ ∨ g = s₁ then 1 else entryRatioAB g.1
  let f₄ : S → K := fun g ↦ if g = s₄ ∨ g = s₃ then 1 else entryRatioDC g.1
  have hf₁ : (∏ g : S, f₁ g) = -1 :=
    prod_filter_eq_neg_one s₁ s₃ (fun g : S ↦ g.1 • projInfty K)
      (hS.smul_bijective (projInfty K)) hg₁ hg₃ (fun g : S ↦ entryRatioCA g.1) (Equiv.inv Kˣ)
      fun g u hg ↦ by simpa using entryRatioCA_eq_inv_of_smul_projInfty u.ne_zero hg
  have hf₂ : (∏ g : S, f₂ g) = -1 :=
    prod_filter_eq_neg_one s₂ s₄ (fun g : S ↦ g.1 • projZero K)
      (hS.smul_bijective (projZero K)) hg₂ hg₄ (fun g : S ↦ entryRatioBD g.1) (Equiv.refl Kˣ)
      fun g u hg ↦ by simpa using entryRatioBD_eq_of_smul_projZero hg
  have hf₃ : (∏ g : S, f₃ g) = -1 :=
    prod_filter_eq_neg_one s₂ s₁ (fun g : S ↦ g.1⁻¹ • projZero K)
      (inv_smul_bijective hS (projZero K)) (inv_smul_eq_iff.mpr hg₂.symm)
      (inv_smul_eq_iff.mpr hg₁.symm) (fun g : S ↦ entryRatioAB g.1)
      ((Equiv.neg Kˣ).trans (Equiv.inv Kˣ)) fun g u hg ↦ by
        simpa using entryRatioAB_eq_neg_inv_of_inv_smul_projZero u.ne_zero hg
  have hf₄ : (∏ g : S, f₄ g) = -1 :=
    prod_filter_eq_neg_one s₄ s₃ (fun g : S ↦ g.1⁻¹ • projInfty K)
      (inv_smul_bijective hS (projInfty K)) (inv_smul_eq_iff.mpr hg₄.symm)
      (inv_smul_eq_iff.mpr hg₃.symm) (fun g : S ↦ entryRatioDC g.1) (Equiv.neg Kˣ)
      fun g u hg ↦ by simpa using entryRatioDC_eq_neg_of_inv_smul_projInfty hg
  let F : S → K := fun g ↦ f₃ g * f₂ g * f₄ g * f₁ g
  have hprod_univ : (∏ g : S, F g) = 1 := by
    simp only [F, Finset.prod_mul_distrib, hf₁, hf₂, hf₃, hf₄]
    ring
  let T₁ : Finset S := {s₁, s₄}
  let T₂ : Finset S := {s₂, s₃}
  let T : Finset S := T₁ ∪ T₂
  have hdisj : Disjoint T₁ T₂ := by
    simp only [T₁, T₂, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨hs₁₂, hs₁₃⟩, hs₂₄.symm, hs₃₄.symm⟩
  have hT_prod : (∏ g ∈ T, F g) = 1 := by
    rw [← hprod_univ]
    refine Finset.prod_subset (Finset.subset_univ T) fun g _ hgT ↦ ?_
    simp only [T, T₁, T₂, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hgT
    rcases hgT with ⟨⟨hne1, hne4⟩, hne2, hne3⟩
    have hF : F g = entryRatioAB g.1 * entryRatioBD g.1 * entryRatioDC g.1 * entryRatioCA g.1 := by
      simp [F, f₁, f₂, f₃, f₄, hne1, hne2, hne3, hne4]
    rw [hF]
    exact entryRatio_prod_eq_one
      (fun h ↦ hne1 (Subtype.ext (hS.eq_of_mem_of_smul_eq g.2 hMem₁ h hg₁)))
      (fun h ↦ hne2 (Subtype.ext (hS.eq_of_mem_of_smul_eq g.2 hMem₂ h hg₂)))
      (fun h ↦ hne3 (Subtype.ext (hS.eq_of_mem_of_smul_eq g.2 hMem₃ h hg₃)))
      (fun h ↦ hne4 (Subtype.ext (hS.eq_of_mem_of_smul_eq g.2 hMem₄ h hg₄)))
  have hc₁ : M₁ 1 0 ≠ 0 := (gl_ne_zero_of_zero_zero_eq_zero hM₁).2
  have hb₄ : M₄ 0 1 ≠ 0 := (gl_ne_zero_of_one_one_eq_zero hM₄).1
  have ha₂ : M₂ 0 0 ≠ 0 := (gl_ne_zero_of_zero_one_eq_zero hM₂).1
  have hd₃ : M₃ 1 1 ≠ 0 := (gl_ne_zero_of_one_zero_eq_zero hM₃).2
  have hT₁_prod : (∏ g ∈ T₁, F g) = (M₁ 0 1 * M₄ 1 0) / (M₁ 1 0 * M₄ 0 1) := by
    by_cases h14 : s₁ = s₄
    · have hT₁_eq : T₁ = {s₁} := by simp [T₁, h14]
      have hF1 : F s₁ = 1 := by simp [F, f₁, f₂, f₃, f₄, h14]
      have hmul : M₁ 0 1 * M₄ 1 0 = M₁ 1 0 * M₄ 0 1 :=
        mul_entry_eq_of_mk_eq (congrArg Subtype.val h14) 0 1 1 0
      rw [hT₁_eq, Finset.prod_singleton, hF1, hmul, div_self (mul_ne_zero hc₁ hb₄)]
    · have hd₁ : M₁ 1 1 ≠ 0 := fun hd ↦ h14 <| Subtype.ext <|
        hS.eq_of_mem_of_smul_eq hMem₁ hMem₄ (mk_smul_projZero_eq_projInfty_iff.mpr hd) hg₄
      have ha₄ : M₄ 0 0 ≠ 0 := fun ha ↦ h14 <| Subtype.ext <|
        (hS.eq_of_mem_of_smul_eq hMem₁ hMem₄ hg₁ (mk_smul_projInfty_eq_projZero_iff.mpr ha))
      have hF1 : F s₁ = M₁ 0 1 / M₁ 1 0 := by
        simp only [F, f₁, f₂, f₃, f₄, true_or, or_true, ↓reduceIte, hs₁₂, h14, hs₁₃,
          or_self, one_mul, mul_one, s₁, g₁, entryRatioBD_mk, entryRatioDC_mk]
        field_simp
      have hF4 : F s₄ = M₄ 1 0 / M₄ 0 1 := by
        simp only [F, f₁, f₂, f₃, f₄, Ne.symm h14, hs₃₄.symm, or_self, ↓reduceIte, or_true,
          hs₂₄.symm, true_or, mul_one, s₄, g₄, entryRatioAB_mk, entryRatioCA_mk]
        field_simp
      rw [Finset.prod_pair h14, hF1, hF4, div_mul_div_comm]
  have hT₂_prod : (∏ g ∈ T₂, F g) = (M₂ 1 1 * M₃ 0 0) / (M₂ 0 0 * M₃ 1 1) := by
    by_cases h23 : s₂ = s₃
    · have hT₂_eq : T₂ = {s₂} := by simp [T₂, h23]
      have hF2 : F s₂ = 1 := by simp [F, f₁, f₂, f₃, f₄, h23]
      have hmul : M₂ 1 1 * M₃ 0 0 = M₂ 0 0 * M₃ 1 1 :=
        mul_entry_eq_of_mk_eq (congrArg Subtype.val h23) 1 1 0 0
      rw [hT₂_eq, Finset.prod_singleton, hF2, hmul, div_self (mul_ne_zero ha₂ hd₃)]
    · have hc₂ : M₂ 1 0 ≠ 0 := fun hc ↦ h23 <| Subtype.ext <|
        hS.eq_of_mem_of_smul_eq hMem₂ hMem₃ (mk_smul_projInfty_eq_projInfty_iff.mpr hc) hg₃
      have hb₃ : M₃ 0 1 ≠ 0 := fun hb ↦ h23 <| Subtype.ext <|
        hS.eq_of_mem_of_smul_eq hMem₂ hMem₃ hg₂ (mk_smul_projZero_eq_projZero_iff.mpr hb)
      have hF2 : F s₂ = M₂ 1 1 / M₂ 0 0 := by
        simp only [F, f₁, f₂, f₃, f₄, hs₁₂.symm, h23, or_self, ↓reduceIte, true_or,
          hs₂₄, one_mul, mul_one, s₂, g₂, entryRatioDC_mk, entryRatioCA_mk]
        field_simp
      have hF3 : F s₃ = M₃ 0 0 / M₃ 1 1 := by
        simp only [F, f₁, f₂, f₃, f₄, or_true, ↓reduceIte, Ne.symm h23, hs₃₄, or_self,
          hs₁₃.symm, mul_one, s₃, g₃, entryRatioAB_mk, entryRatioBD_mk]
        field_simp
      rw [Finset.prod_pair h23, hF2, hF3, div_mul_div_comm]
  rw [Finset.prod_union hdisj, hT₁_prod, hT₂_prod] at hT_prod
  have hdiv : ((M₁ 0 1 * M₄ 1 0) * (M₂ 1 1 * M₃ 0 0)) /
      ((M₁ 1 0 * M₄ 0 1) * (M₂ 0 0 * M₃ 1 1)) = 1 := by
    simpa [div_mul_div_comm] using hT_prod
  have hden : (M₁ 1 0 * M₄ 0 1) * (M₂ 0 0 * M₃ 1 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc₁ hb₄) (mul_ne_zero ha₂ hd₃)
  have hmul_eq : (M₁ 0 1 * M₄ 1 0) * (M₂ 1 1 * M₃ 0 0) =
      (M₁ 1 0 * M₄ 0 1) * (M₂ 0 0 * M₃ 1 1) := by
    simpa [one_mul] using (div_eq_iff hden).mp hdiv
  calc M₁ 0 1 * M₂ 1 1 * M₃ 0 0 * M₄ 1 0
    _ = (M₁ 0 1 * M₄ 1 0) * (M₂ 1 1 * M₃ 0 0) := by ring
    _ = (M₁ 1 0 * M₄ 0 1) * (M₂ 0 0 * M₃ 1 1) := hmul_eq
    _ = M₁ 1 0 * M₂ 0 0 * M₃ 1 1 * M₄ 0 1 := by ring

end Papers.arxiv_2105_02760
