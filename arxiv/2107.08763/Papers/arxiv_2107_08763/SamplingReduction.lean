module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonious M. Girgis, Deepesh Data, Suhas
   Diggavi, "Renyi Differential Privacy of the Subsampled Shuffle Model in Distributed
   Learning", arXiv:2107.08763 (v1), https://arxiv.org/abs/2107.08763. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_08763.ShuffleMech
public import PaperLib.Analysis.Convex.PerspectiveRecession
import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
import Mathlib.Analysis.Convex.Jensen

/-!
# Subsampling Amplification from Ternary $|\chi|^\alpha$-DP to RDP

This module formalizes subsampling privacy amplification without replacement via ternary
$|\chi|^\alpha$-differential privacy for Girgis, Data, and Diggavi, *Renyi Differential Privacy
of the Subsampled Shuffle Model in Distributed Learning* (`arXiv:2107.08763v1`): if the $k$-client
shuffle mechanism $\mathcal{M}_{\mathrm{sh}}$ satisfies $\zeta$-ternary $|\chi|^\alpha$-DP, then
the $(n, k)$-subsampled shuffle mechanism $\mathcal{M}$ with sampling ratio $\gamma = k / n$
satisfies $(\lambda, \varepsilon(\lambda))$-RDP for every integer $\lambda \ge 2$ with
$$
\varepsilon(\lambda) \le
\frac{1}{\lambda - 1}\log\!\left(1 + \sum_{j=2}^{\lambda}\binom{\lambda}{j}\gamma^j
\zeta(j)^j\right).
$$

## Main declarations

- `Papers.arxiv_2107_08763.subsampled_rdp_of_isTernaryChiDP`:
  subsampling amplification from $\zeta$-ternary $|\chi|^\alpha$-DP of `shuffleMech R` to
  $(\lambda, \varepsilon(\lambda))$-RDP of `subsampledShuffleMech n k R`.

## Source correspondence

From `arXiv:2107.08763v1`:
- `general_case.tex:28-31`, `app_sampling.tex:1-58` (``, Lemma 2 / Appendix C):
  `subsampled_rdp_of_isTernaryChiDP`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_08763

open InformationTheory ProbabilityTheory
open scoped BigOperators ENNReal Finset

section SamplingReduction

variable {X : Type*}

/-- Permutation invariance of `prodShuffleDist`: reordering the $k$ input distributions by
`σ : Equiv.Perm (Fin k)` leaves the output histogram distribution unchanged. -/
private lemma prodShuffleDist_comp_perm {B k : ℕ} (P : Fin k → Fin B → ℝ)
    (σ : Equiv.Perm (Fin k)) (h : histogramSet B k) :
    prodShuffleDist (P ∘ σ) h = prodShuffleDist P h := by
  simp only [prodShuffleDist_def, Function.comp_apply]
  refine Finset.sum_bij
    (fun y _ ↦ y ∘ σ.symm)
    (fun y hy ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [msgHistogram_comp_perm, hy])
    (fun y₁ _ y₂ _ heq ↦ by
      funext i
      have hi := congrFun heq (σ i)
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hi)
    (fun y hy ↦ ⟨y ∘ σ, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [msgHistogram_comp_perm, hy], by
      funext i
      simp⟩)
    (fun y _ ↦ by
      rw [← Equiv.prod_comp σ (fun i ↦ P i ((y ∘ σ.symm) i))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp)

/-- The Wang–Balle–Kasiviswanathan dummy-index swap subset `g(S, r)`: if `i₀ ∈ S`, keep `S`;
otherwise replace the `r`-th element of `S` by `i₀`. -/
private def swapSubset {n k : ℕ} (i₀ : Fin n) (S : Finset (Fin n)) (hS : #S = k)
    (r : Fin k) : Finset (Fin n) :=
  if i₀ ∈ S then S else insert i₀ (S.erase (S.orderEmbOfFin hS r))

private lemma card_swapSubset {n k : ℕ} (i₀ : Fin n) (S : Finset (Fin n)) (hS : #S = k)
    (r : Fin k) : #(swapSubset i₀ S hS r) = k := by
  unfold swapSubset
  split_ifs with hi
  · exact hS
  · have hmem : S.orderEmbOfFin hS r ∈ S := S.orderEmbOfFin_mem hS r
    have hnot : i₀ ∉ S.erase (S.orderEmbOfFin hS r) :=
      fun h ↦ hi (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hmem, hS]
    have hk : 1 ≤ k := Nat.one_le_of_lt r.isLt
    omega

private lemma mem_swapSubset {n k : ℕ} (i₀ : Fin n) (S : Finset (Fin n)) (hS : #S = k)
    (r : Fin k) : i₀ ∈ swapSubset i₀ S hS r := by
  unfold swapSubset
  split_ifs with hi
  · exact hi
  · exact Finset.mem_insert_self i₀ _

/-- Every $k$-subset `T` containing `i₀` has exact fiber cardinality `n` under
`(S, r) ↦ swapSubset i₀ S r` over all $k$-subsets `S` of `Fin n` and dummy indices `r : Fin k`. -/
private lemma card_filter_swapSubset_eq {n k : ℕ} (i₀ : Fin n) (T : Finset (Fin n))
    (hT : #T = k) (hiT : i₀ ∈ T) :
    #((Finset.powersetCard k (Finset.univ : Finset (Fin n)) ×ˢ
        (Finset.univ : Finset (Fin k))).filter
      (fun sr ↦ ∃ hS : #sr.1 = k, swapSubset i₀ sr.1 hS sr.2 = T)) = n := by
  have hcard_n : n = #(Finset.univ : Finset (Fin n)) := by rw [Finset.card_univ, Fintype.card_fin]
  conv_rhs => rw [hcard_n]
  refine Finset.card_bij
    (fun sr hsr ↦
      have hS : #sr.1 = k :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hsr).1).1).2
      sr.1.orderEmbOfFin hS sr.2)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun sr₁ hsr₁ sr₂ hsr₂ heq ↦ by
      obtain ⟨hprod₁, ⟨hS₁, hswap₁⟩⟩ := Finset.mem_filter.mp hsr₁
      obtain ⟨hprod₂, ⟨hS₂, hswap₂⟩⟩ := Finset.mem_filter.mp hsr₂
      have hS₁' : #sr₁.1 = k := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hprod₁).1).2
      have hS₂' : #sr₂.1 = k := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hprod₂).1).2
      have hswap₁' : swapSubset i₀ sr₁.1 hS₁' sr₁.2 = T := hswap₁
      have hswap₂' : swapSubset i₀ sr₂.1 hS₂' sr₂.2 = T := hswap₂
      set x : Fin n := sr₁.1.orderEmbOfFin hS₁' sr₁.2
      have hx₂ : sr₂.1.orderEmbOfFin hS₂' sr₂.2 = x := heq.symm
      have hx_mem₂ : x ∈ sr₂.1 := hx₂ ▸ sr₂.1.orderEmbOfFin_mem hS₂' sr₂.2
      by_cases hxT : x ∈ T
      · have hi₁ : i₀ ∈ sr₁.1 := by
          by_contra hnot
          have hsub : T = insert i₀ (sr₁.1.erase x) := by
            simpa [swapSubset, hnot, x] using hswap₁'.symm
          rw [hsub] at hxT
          rcases Finset.mem_insert.mp hxT with rfl | hmem
          · exact hnot (sr₁.1.orderEmbOfFin_mem hS₁' sr₁.2)
          · exact Finset.notMem_erase x sr₁.1 hmem
        have hi₂ : i₀ ∈ sr₂.1 := by
          by_contra hnot
          have hsub : T = insert i₀ (sr₂.1.erase x) := by
            simpa [swapSubset, hnot, hx₂] using hswap₂'.symm
          rw [hsub] at hxT
          rcases Finset.mem_insert.mp hxT with rfl | hmem
          · exact hnot hx_mem₂
          · exact Finset.notMem_erase x sr₂.1 hmem
        have hS1T : sr₁.1 = T := by simpa [swapSubset, hi₁] using hswap₁'
        have hS2T : sr₂.1 = T := by simpa [swapSubset, hi₂] using hswap₂'
        have hSeq : sr₁.1 = sr₂.1 := hS1T.trans hS2T.symm
        rcases sr₁ with ⟨S₁, r₁⟩
        rcases sr₂ with ⟨S₂, r₂⟩
        dsimp at hSeq heq
        subst hSeq
        exact Prod.ext rfl ((S₁.orderEmbOfFin hS₁').injective heq)
      · have hi₁ : i₀ ∉ sr₁.1 := by
          intro hi
          have hS1T : sr₁.1 = T := by simpa [swapSubset, hi] using hswap₁'
          exact hxT (hS1T ▸ sr₁.1.orderEmbOfFin_mem hS₁' sr₁.2)
        have hi₂ : i₀ ∉ sr₂.1 := by
          intro hi
          have hS2T : sr₂.1 = T := by simpa [swapSubset, hi] using hswap₂'
          exact hxT (hS2T ▸ hx_mem₂)
        have hins₁ : insert i₀ (sr₁.1.erase x) = T := by
          simpa [swapSubset, hi₁, x] using hswap₁'
        have hins₂ : insert i₀ (sr₂.1.erase x) = T := by
          simpa [swapSubset, hi₂, hx₂] using hswap₂'
        have herase₁ : sr₁.1.erase x = T.erase i₀ := by
          rw [← hins₁, Finset.erase_insert (fun h ↦ hi₁ (Finset.mem_of_mem_erase h))]
        have herase₂ : sr₂.1.erase x = T.erase i₀ := by
          rw [← hins₂, Finset.erase_insert (fun h ↦ hi₂ (Finset.mem_of_mem_erase h))]
        have hSeq : sr₁.1 = sr₂.1 := by
          rw [← Finset.insert_erase (sr₁.1.orderEmbOfFin_mem hS₁' sr₁.2),
            ← Finset.insert_erase hx_mem₂, herase₁, herase₂]
        rcases sr₁ with ⟨S₁, r₁⟩
        rcases sr₂ with ⟨S₂, r₂⟩
        dsimp at hSeq heq
        subst hSeq
        exact Prod.ext rfl ((S₁.orderEmbOfFin hS₁').injective heq))
    (fun x _ ↦ by
      by_cases hxT : x ∈ T
      · let r : Fin k := ⟨((T.orderIsoOfFin hT).symm ⟨x, hxT⟩).1, by simp⟩
        have hr : T.orderEmbOfFin hT r = x :=
          congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply ⟨x, hxT⟩)
        refine ⟨(T, r), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩, Finset.mem_univ _⟩,
          ⟨hT, by simp [swapSubset, hiT]⟩⟩, hr⟩
      · have hne : x ≠ i₀ := fun h ↦ hxT (h ▸ hiT)
        let S : Finset (Fin n) := insert x (T.erase i₀)
        have hnotS : x ∉ T.erase i₀ := fun h ↦ hxT (Finset.mem_of_mem_erase h)
        have hS : #S = k := by
          rw [Finset.card_insert_of_notMem hnotS, Finset.card_erase_of_mem hiT, hT]
          have hk : 1 ≤ k := Nat.one_le_of_lt (hT ▸ Finset.card_pos.mpr ⟨i₀, hiT⟩)
          omega
        have hiS : i₀ ∉ S := by
          simp [S, hne.symm]
        have hxS : x ∈ S := Finset.mem_insert_self x _
        let r : Fin k := ⟨((S.orderIsoOfFin hS).symm ⟨x, hxS⟩).1, by simp⟩
        have hr : S.orderEmbOfFin hS r = x :=
          congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨x, hxS⟩)
        have hswap : swapSubset i₀ S hS r = T := by
          simp only [swapSubset, hiS, ↓reduceIte, hr, S, Finset.erase_insert hnotS,
            Finset.insert_erase hiT]
        refine ⟨(S, r), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩, Finset.mem_univ _⟩,
          ⟨hS, hswap⟩⟩, hr⟩)

/-- Summing a function of `swapSubset i₀ S hS r` over `(S, r) ∈ powersetCard k univ ×ˢ univ` equals
`n` times the sum over `T ∈ powersetCard k univ` with `i₀ ∈ T`. -/
private lemma sum_swapSubset_eq {n k : ℕ} (i₀ : Fin n) (F : Finset (Fin n) → ℝ) :
    ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      ∑ r : Fin k,
        (if hS : #S = k then F (swapSubset i₀ S hS r) else 0) =
    (n : ℝ) *
      ∑ T ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (fun T ↦ i₀ ∈ T),
        F T := by
  let allSubs := Finset.powersetCard k (Finset.univ : Finset (Fin n))
  let dom := allSubs ×ˢ (Finset.univ : Finset (Fin k))
  let cod := allSubs.filter (fun T ↦ i₀ ∈ T)
  have hlhs :
      ∑ S ∈ allSubs, ∑ r : Fin k, (if hS : #S = k then F (swapSubset i₀ S hS r) else 0) =
        ∑ sr ∈ dom, if hS : #sr.1 = k then F (swapSubset i₀ sr.1 hS sr.2) else 0 := by
    rw [Finset.sum_product]
  rw [hlhs]
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := dom) (t := cod)
    (g := fun sr ↦
      if hS : #sr.1 = k then swapSubset i₀ sr.1 hS sr.2 else Finset.univ)
    (fun sr hsr ↦ by
      have hS : #sr.1 = k := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hsr).1).2
      simp only [hS, ↓reduceDIte, cod, allSubs, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      exact ⟨card_swapSubset i₀ sr.1 hS sr.2, mem_swapSubset i₀ sr.1 hS sr.2⟩)
    (fun sr ↦ if hS : #sr.1 = k then F (swapSubset i₀ sr.1 hS sr.2) else 0)
  rw [← hfiber, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  obtain ⟨hTall, hiT⟩ := Finset.mem_filter.mp hT
  have hTcard : #T = k := (Finset.mem_powersetCard.mp hTall).2
  have hinner :
      ∑ sr ∈ dom.filter (fun sr ↦
          (if hS : #sr.1 = k then swapSubset i₀ sr.1 hS sr.2 else Finset.univ) = T),
        (if hS : #sr.1 = k then F (swapSubset i₀ sr.1 hS sr.2) else 0) =
      ∑ _sr ∈ dom.filter (fun sr ↦ ∃ hS : #sr.1 = k, swapSubset i₀ sr.1 hS sr.2 = T),
        F T := by
    refine Finset.sum_bij
      (fun sr _ ↦ sr)
      (fun sr hsr ↦ by
        obtain ⟨hsr_dom, hmap⟩ := Finset.mem_filter.mp hsr
        have hS : #sr.1 = k := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hsr_dom).1).2
        simp only [hS, ↓reduceDIte] at hmap
        exact Finset.mem_filter.mpr ⟨hsr_dom, ⟨hS, hmap⟩⟩)
      (fun _ _ _ _ h ↦ h)
      (fun sr hsr ↦ by
        obtain ⟨hsr_dom, ⟨hS, hmap⟩⟩ := Finset.mem_filter.mp hsr
        refine ⟨sr, Finset.mem_filter.mpr ⟨hsr_dom, ?_⟩, rfl⟩
        simp only [hS, ↓reduceDIte, hmap])
      (fun sr hsr ↦ by
        obtain ⟨hsr_dom, hmap⟩ := Finset.mem_filter.mp hsr
        have hS : #sr.1 = k :=
          (Finset.mem_powersetCard.mp (Finset.mem_product.mp hsr_dom).1).2
        simp only [hS, ↓reduceDIte] at hmap
        simp only [hS, ↓reduceDIte, hmap])
  rw [hinner, Finset.sum_const, card_filter_swapSubset_eq i₀ T hTcard hiT, nsmul_eq_mul]

/-- For `S` of cardinality `k` and `r : Fin k`, the datasets induced by `S` and
`T := swapSubset i₀ S r` under adjacent `D, D'` form a `MutuallyAdjacentTriple` after permuting
`T` by a suitable `σ : Equiv.Perm (Fin k)`. -/
private lemma exists_perm_swapSubset {n k : ℕ} {D D' : Fin n → X} {i₀ : Fin n}
    (hi₀ : ∀ i : Fin n, i ≠ i₀ → D i = D' i)
    (S : Finset (Fin n)) (hS : #S = k) (r : Fin k) :
    ∃ σ : Equiv.Perm (Fin k),
      let T := swapSubset i₀ S hS r
      have hT : #T = k := card_swapSubset i₀ S hS r
      MutuallyAdjacentTriple
        (fun u : Fin k ↦ D (T.orderEmbOfFin hT (σ u)))
        (fun u : Fin k ↦ D' (T.orderEmbOfFin hT (σ u)))
        (fun u : Fin k ↦ D' (S.orderEmbOfFin hS u)) := by
  by_cases hiS : i₀ ∈ S
  · have hTS : swapSubset i₀ S hS r = S := by simp [swapSubset, hiS]
    refine ⟨Equiv.refl (Fin k), ?_⟩
    dsimp only
    simp only [hTS, Equiv.refl_apply]
    let u₀ : Fin k := ⟨((S.orderIsoOfFin hS).symm ⟨i₀, hiS⟩).1, by simp⟩
    have hu₀ : S.orderEmbOfFin hS u₀ = i₀ :=
      congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨i₀, hiS⟩)
    refine ⟨u₀, fun u hu ↦ ?_⟩
    have hne : S.orderEmbOfFin hS u ≠ i₀ := by
      rw [← hu₀]
      exact fun h ↦ hu ((S.orderEmbOfFin hS).injective h)
    exact ⟨hi₀ _ hne, hi₀ _ hne⟩
  · let T := swapSubset i₀ S hS r
    have hT : #T = k := card_swapSubset i₀ S hS r
    have hiT : i₀ ∈ T := mem_swapSubset i₀ S hS r
    let v₀ : Fin k := ⟨((T.orderIsoOfFin hT).symm ⟨i₀, hiT⟩).1, by simp⟩
    have hv₀ : T.orderEmbOfFin hT v₀ = i₀ :=
      congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply ⟨i₀, hiT⟩)
    set x_r : Fin n := S.orderEmbOfFin hS r
    have herase_eq : S.erase x_r = T.erase i₀ := by
      have hT_def : T = insert i₀ (S.erase x_r) := by simp [T, swapSubset, hiS, x_r]
      rw [hT_def, Finset.erase_insert (fun h ↦ hiS (Finset.mem_of_mem_erase h))]
    let f : Fin k → Fin k := fun u ↦
      if hu : u = r then v₀
      else
        have hmemT : S.orderEmbOfFin hS u ∈ T := by
          have hmem_er : S.orderEmbOfFin hS u ∈ S.erase x_r :=
            Finset.mem_erase.mpr
              ⟨fun h ↦ hu ((S.orderEmbOfFin hS).injective h), S.orderEmbOfFin_mem hS u⟩
          rw [herase_eq] at hmem_er
          exact Finset.mem_of_mem_erase hmem_er
        ⟨((T.orderIsoOfFin hT).symm ⟨S.orderEmbOfFin hS u, hmemT⟩).1, by simp⟩
    have hf_inj : Function.Injective f := by
      intro u₁ u₂ heq
      by_cases hu₁ : u₁ = r <;> by_cases hu₂ : u₂ = r
      · exact hu₁.trans hu₂.symm
      · exfalso
        have hmem₂ : S.orderEmbOfFin hS u₂ ∈ T := by
          have hmem_er : S.orderEmbOfFin hS u₂ ∈ S.erase x_r :=
            Finset.mem_erase.mpr
              ⟨fun h ↦ hu₂ ((S.orderEmbOfFin hS).injective h), S.orderEmbOfFin_mem hS u₂⟩
          rw [herase_eq] at hmem_er
          exact Finset.mem_of_mem_erase hmem_er
        have h1 : T.orderEmbOfFin hT (f u₂) = S.orderEmbOfFin hS u₂ := by
          simp only [f, hu₂, ↓reduceDIte]
          exact congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply ⟨_, hmem₂⟩)
        have h2 : T.orderEmbOfFin hT (f u₁) = i₀ := by simp [f, hu₁, hv₀]
        rw [heq] at h2
        have hmem_er : S.orderEmbOfFin hS u₂ ∈ T.erase i₀ := by
          rw [← herase_eq]
          exact Finset.mem_erase.mpr
            ⟨fun h ↦ hu₂ ((S.orderEmbOfFin hS).injective h), S.orderEmbOfFin_mem hS u₂⟩
        exact Finset.ne_of_mem_erase hmem_er (h1.symm.trans h2)
      · exfalso
        have hmem₁ : S.orderEmbOfFin hS u₁ ∈ T := by
          have hmem_er : S.orderEmbOfFin hS u₁ ∈ S.erase x_r :=
            Finset.mem_erase.mpr
              ⟨fun h ↦ hu₁ ((S.orderEmbOfFin hS).injective h), S.orderEmbOfFin_mem hS u₁⟩
          rw [herase_eq] at hmem_er
          exact Finset.mem_of_mem_erase hmem_er
        have h1 : T.orderEmbOfFin hT (f u₁) = S.orderEmbOfFin hS u₁ := by
          simp only [f, hu₁, ↓reduceDIte]
          exact congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply ⟨_, hmem₁⟩)
        have h2 : T.orderEmbOfFin hT (f u₂) = i₀ := by simp [f, hu₂, hv₀]
        rw [← heq] at h2
        have hmem_er : S.orderEmbOfFin hS u₁ ∈ T.erase i₀ := by
          rw [← herase_eq]
          exact Finset.mem_erase.mpr
            ⟨fun h ↦ hu₁ ((S.orderEmbOfFin hS).injective h), S.orderEmbOfFin_mem hS u₁⟩
        exact Finset.ne_of_mem_erase hmem_er (h1.symm.trans h2)
      · have hmem₁ : S.orderEmbOfFin hS u₁ ∈ T := by
          have hmem_er : S.orderEmbOfFin hS u₁ ∈ S.erase x_r :=
            Finset.mem_erase.mpr
              ⟨fun h ↦ hu₁ ((S.orderEmbOfFin hS).injective h), S.orderEmbOfFin_mem hS u₁⟩
          rw [herase_eq] at hmem_er
          exact Finset.mem_of_mem_erase hmem_er
        have hmem₂ : S.orderEmbOfFin hS u₂ ∈ T := by
          have hmem_er : S.orderEmbOfFin hS u₂ ∈ S.erase x_r :=
            Finset.mem_erase.mpr
              ⟨fun h ↦ hu₂ ((S.orderEmbOfFin hS).injective h), S.orderEmbOfFin_mem hS u₂⟩
          rw [herase_eq] at hmem_er
          exact Finset.mem_of_mem_erase hmem_er
        have h1 : T.orderEmbOfFin hT (f u₁) = S.orderEmbOfFin hS u₁ := by
          simp only [f, hu₁, ↓reduceDIte]
          exact congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply ⟨_, hmem₁⟩)
        have h2 : T.orderEmbOfFin hT (f u₂) = S.orderEmbOfFin hS u₂ := by
          simp only [f, hu₂, ↓reduceDIte]
          exact congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply ⟨_, hmem₂⟩)
        rw [heq, h2] at h1
        exact (S.orderEmbOfFin hS).injective h1.symm
    let σ : Equiv.Perm (Fin k) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
    refine ⟨σ, r, fun u hu ↦ ?_⟩
    have hmem : S.orderEmbOfFin hS u ∈ T := by
      have hmem_er : S.orderEmbOfFin hS u ∈ S.erase x_r :=
        Finset.mem_erase.mpr
          ⟨fun h ↦ hu ((S.orderEmbOfFin hS).injective h), S.orderEmbOfFin_mem hS u⟩
      rw [herase_eq] at hmem_er
      exact Finset.mem_of_mem_erase hmem_er
    have hmap : T.orderEmbOfFin hT (σ u) = S.orderEmbOfFin hS u := by
      change T.orderEmbOfFin hT (f u) = S.orderEmbOfFin hS u
      simp only [f, hu, ↓reduceDIte]
      exact congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply ⟨_, hmem⟩)
    have hne : S.orderEmbOfFin hS u ≠ i₀ := fun h ↦ hiS (h ▸ S.orderEmbOfFin_mem hS u)
    dsimp only [T]
    rw [hmap]
    exact ⟨hi₀ _ hne, hi₀ _ hne⟩

/-- Jensen's inequality for the perspective power kernel `perspectiveRpow j` (`2 ≤ j`) over a
uniform average of pairs `(x sr, y sr)` with `y sr ≥ 0` and `(y sr = 0 → x sr = 0)`. -/
private lemma abs_sum_rpow_div_le {ι : Type*} (s : Finset ι) {w : ℝ} (hw : 0 < w)
    {j : ℕ} (hj : 2 ≤ j) (x y : ι → ℝ)
    (hy_nn : ∀ i ∈ s, 0 ≤ y i) (hdom : ∀ i ∈ s, y i = 0 → x i = 0)
    (hden_pos : 0 < ∑ i ∈ s, w * y i) :
    |∑ i ∈ s, w * x i| ^ (j : ℝ) / (∑ i ∈ s, w * y i) ^ ((j : ℝ) - 1) ≤
      ∑ i ∈ s.filter (fun i ↦ 0 < y i), w * (|x i| ^ (j : ℝ) / y i ^ ((j : ℝ) - 1)) := by
  let act := s.filter (fun i ↦ 0 < y i)
  have hsum_x : ∑ i ∈ s, w * x i = ∑ i ∈ act, w * x i := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot ↦ ?_
    have hle : y i ≤ 0 := by simpa [act, hi] using hnot
    have hy0 : y i = 0 := le_antisymm hle (hy_nn i hi)
    simp [hdom i hi hy0]
  have hsum_y : ∑ i ∈ s, w * y i = ∑ i ∈ act, w * y i := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot ↦ ?_
    have hle : y i ≤ 0 := by simpa [act, hi] using hnot
    have hy0 : y i = 0 := le_antisymm hle (hy_nn i hi)
    simp [hy0]
  have hact_ne : act.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hsum_y, hemp, Finset.sum_empty] at hden_pos
    exact lt_irrefl 0 hden_pos
  set W : ℝ := ∑ _i ∈ act, w
  have hW_pos : 0 < W := Finset.sum_pos (fun _ _ ↦ hw) hact_ne
  let w' : ι → ℝ := fun _ ↦ w / W
  have hw'_nn : ∀ i ∈ act, 0 ≤ w' i := fun _ _ ↦ div_nonneg hw.le hW_pos.le
  have hw'_sum : ∑ i ∈ act, w' i = 1 := by
    simp only [w', ← Finset.sum_div]
    exact div_self hW_pos.ne'
  set A : ℝ := ∑ i ∈ act, w' i * x i
  set B : ℝ := ∑ i ∈ act, w' i * y i
  have hA : ∑ i ∈ act, w * x i = W * A := by
    simp only [A, w', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hW_pos.ne']
  have hB : ∑ i ∈ act, w * y i = W * B := by
    simp only [B, w', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hW_pos.ne']
  have hB_pos : 0 < B := by
    rw [hsum_y, hB] at hden_pos
    exact pos_of_mul_pos_right hden_pos hW_pos.le
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_trans (by omega : 1 ≤ 2) hj)
  have hconv := (convexOn_perspectiveRpow hj1).map_sum_le
    (t := act) (w := w') (p := fun i ↦ (x i, y i))
    hw'_nn hw'_sum
    (fun i hi ↦ (Finset.mem_filter.mp hi).2)
  have hsum_pair :
      ∑ i ∈ act, w' i • (x i, y i) = (A, B) := by
    ext <;> simp [A, B, Prod.fst_sum, Prod.snd_sum, smul_eq_mul]
  rw [hsum_pair, perspectiveRpow_eq_div hB_pos] at hconv
  have h_eq :
      |∑ i ∈ s, w * x i| ^ (j : ℝ) / (∑ i ∈ s, w * y i) ^ ((j : ℝ) - 1) =
        W * (|A| ^ (j : ℝ) / B ^ ((j : ℝ) - 1)) := by
    rw [hsum_x, hsum_y, hA, hB, abs_mul, abs_of_pos hW_pos,
      Real.mul_rpow hW_pos.le (abs_nonneg A),
      Real.mul_rpow hW_pos.le hB_pos.le]
    have hW_pow : W ^ (j : ℝ) = W * W ^ ((j : ℝ) - 1) := by
      have hsub : (j : ℝ) = 1 + ((j : ℝ) - 1) := by ring
      conv_lhs => rw [hsub, Real.rpow_add hW_pos, Real.rpow_one]
    rw [hW_pow]
    field_simp [hW_pos.ne', (Real.rpow_pos_of_pos hW_pos ((j : ℝ) - 1)).ne',
      (Real.rpow_pos_of_pos hB_pos ((j : ℝ) - 1)).ne']
  rw [h_eq]
  calc
    W * (|A| ^ (j : ℝ) / B ^ ((j : ℝ) - 1))
        ≤ W * ∑ i ∈ act, w' i * perspectiveRpow (j : ℝ) (x i, y i) :=
          mul_le_mul_of_nonneg_left hconv hW_pos.le
    _ = ∑ i ∈ act, w * (|x i| ^ (j : ℝ) / y i ^ ((j : ℝ) - 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hyi : 0 < y i := (Finset.mem_filter.mp hi).2
          rw [perspectiveRpow_eq_div hyi]
          simp only [w']
          field_simp [hW_pos.ne']

private lemma subsampledShuffleMech_eq_sum {n k B : ℕ} (R : X → Fin B → ℝ)
    (D : Fin n → X) (h : histogramSet B k) :
    subsampledShuffleMech n k R D h =
      ((n.choose k : ℝ)⁻¹) *
        ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          if hS : #S = k then
            shuffleMech R (fun i : Fin k ↦ D (S.orderEmbOfFin hS i)) h
          else 0 := by
  rw [subsampledShuffleMech_def]
  congr 1
  refine Finset.sum_bij (fun S _ ↦ S.1)
    (fun S _ ↦ S.2)
    (fun S₁ _ S₂ _ h ↦ Subtype.ext h)
    (fun S hS ↦ ⟨⟨S, hS⟩, Finset.mem_attach _ _, rfl⟩)
    (fun S _ ↦ ?_)
  have hS : #S.1 = k := (Finset.mem_powersetCard.mp S.2).2
  simp [hS]

/-- Subsampling privacy amplification from ternary $|\chi|^\alpha$-DP to RDP: if `shuffleMech R`
satisfies `isTernaryChiDP (shuffleMech R) ζ`, then for all `1 ≤ n`, `1 ≤ k ≤ n` (`γ = k / n`),
and integers `lam ≥ 2`, `subsampledShuffleMech n k R` satisfies `(lam, ε(lam))`-RDP with
$\varepsilon(\lambda) = \frac{1}{\lambda - 1}
  \log\!\left(1 + \sum_{j=2}^{\lambda}\binom{\lambda}{j}\gamma^j \zeta(j)^j\right)$. -/
theorem subsampled_rdp_of_isTernaryChiDP {B n k : ℕ} {R : X → Fin B → ℝ}
    (hR : IsDiscreteMarkovKernel R) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {ζ : ℝ → ℝ} (hTern : isTernaryChiDP (shuffleMech (k := k) R) ζ)
    {lam : ℕ} (hlam : 2 ≤ lam) :
    isRenyiDP (isDiscreteMarkovKernel_subsampledShuffleMech hkn hR) (lam : ℝ)
      ((1 / ((lam : ℝ) - 1)) *
        Real.log (1 + ∑ j ∈ Finset.Icc 2 lam,
          (lam.choose j : ℝ) * ((k : ℝ) / (n : ℝ)) ^ j * ζ j ^ j)) := by
  have hζ_nn : ∀ j : ℕ, 2 ≤ j → 0 ≤ ζ j := fun j hj ↦
    (hTern (j : ℝ) (by exact_mod_cast (le_trans (by omega : 1 ≤ 2) hj))).1
  have hlam_gt1 : (1 : ℝ) < (lam : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 1 < 2) hlam)
  have hlam1_pos : 0 < (lam : ℝ) - 1 := sub_pos.mpr hlam_gt1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set γ : ℝ := (k : ℝ) / (n : ℝ)
  have hγ_nn : 0 ≤ γ := div_nonneg hk_pos.le hn_pos.le
  have hsum_terms_nn :
      0 ≤ ∑ j ∈ Finset.Icc 2 lam, (lam.choose j : ℝ) * γ ^ j * ζ j ^ j := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ_nn j))
      (pow_nonneg (hζ_nn j hj2) j)
  rw [isRenyiDP_iff_sum_pow_le (isDiscreteMarkovKernel_subsampledShuffleMech hkn hR) hlam_gt1]
  intro D D' hAdj
  obtain ⟨i₀, _, hi₀⟩ := (InformationTheory.hammingDistOne_iff D D').mp hAdj
  let allSubs := Finset.powersetCard k (Finset.univ : Finset (Fin n))
  let dom := allSubs ×ˢ (Finset.univ : Finset (Fin k))
  have hall_pos : 0 < (n.choose k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hdom_card : (#dom : ℝ) = (n.choose k : ℝ) * (k : ℝ) := by
    simp [dom, allSubs, Finset.card_product, Finset.card_powersetCard, Nat.cast_mul]
  have hdom_pos : 0 < (#dom : ℝ) := by
    rw [hdom_card]
    exact mul_pos hall_pos hk_pos
  set w : ℝ := 1 / ((#dom : ℝ))
  have hw_pos : 0 < w := one_div_pos.mpr hdom_pos
  have hw_sum : (#dom : ℝ) * w = 1 := mul_one_div_cancel hdom_pos.ne'
  let fD : Finset (Fin n) × Fin k → histogramSet B k → ℝ := fun sr h ↦
    if hS : #sr.1 = k then
      let T := swapSubset i₀ sr.1 hS sr.2
      have hT : #T = k := card_swapSubset i₀ sr.1 hS sr.2
      shuffleMech R (fun u : Fin k ↦ D (T.orderEmbOfFin hT u)) h
    else 0
  let fD' : Finset (Fin n) × Fin k → histogramSet B k → ℝ := fun sr h ↦
    if hS : #sr.1 = k then
      let T := swapSubset i₀ sr.1 hS sr.2
      have hT : #T = k := card_swapSubset i₀ sr.1 hS sr.2
      shuffleMech R (fun u : Fin k ↦ D' (T.orderEmbOfFin hT u)) h
    else 0
  let gD' : Finset (Fin n) × Fin k → histogramSet B k → ℝ := fun sr h ↦
    if hS : #sr.1 = k then
      shuffleMech R (fun u : Fin k ↦ D' (sr.1.orderEmbOfFin hS u)) h
    else 0
  have hM'_eq : ∀ h : histogramSet B k,
      subsampledShuffleMech n k R D' h = ∑ sr ∈ dom, w * gD' sr h := by
    intro h
    rw [subsampledShuffleMech_eq_sum]
    simp only [dom, allSubs, Finset.sum_product, gD', w, hdom_card]
    have hinner :
        ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          ∑ _r : Fin k,
              (1 / ((n.choose k : ℝ) * (k : ℝ))) *
                (if hS : #S = k then shuffleMech R (fun u ↦ D' (S.orderEmbOfFin hS u)) h else 0) =
            ((n.choose k : ℝ)⁻¹) *
              (if hS : #S = k then shuffleMech R (fun u ↦ D' (S.orderEmbOfFin hS u)) h else 0) := by
      intro S _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hall_pos.ne', hk_pos.ne']
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hdiff_eq : ∀ h : histogramSet B k,
      subsampledShuffleMech n k R D h - subsampledShuffleMech n k R D' h =
        γ * ∑ sr ∈ dom, w * (fD sr h - fD' sr h) := by
    intro h
    rw [subsampledShuffleMech_eq_sum, subsampledShuffleMech_eq_sum, ← mul_sub,
      ← Finset.sum_sub_distrib]
    have hsplit := Finset.sum_filter_add_sum_filter_not allSubs (fun S ↦ i₀ ∈ S)
      (fun S ↦
        (if hS : #S = k then shuffleMech R (fun u ↦ D (S.orderEmbOfFin hS u)) h else 0) -
        (if hS : #S = k then shuffleMech R (fun u ↦ D' (S.orderEmbOfFin hS u)) h else 0))
    have hnot_zero :
        ∑ S ∈ allSubs.filter (fun S ↦ i₀ ∉ S),
          ((if hS : #S = k then shuffleMech R (fun u ↦ D (S.orderEmbOfFin hS u)) h else 0) -
           (if hS : #S = k then
             shuffleMech R (fun u ↦ D' (S.orderEmbOfFin hS u)) h else 0)) = 0 := by
      refine Finset.sum_eq_zero fun S hSmem ↦ ?_
      obtain ⟨hSall, hiS⟩ := Finset.mem_filter.mp hSmem
      have hS : #S = k := (Finset.mem_powersetCard.mp hSall).2
      simp only [hS, ↓reduceDIte, sub_eq_zero]
      congr 1
      funext u
      exact hi₀ _ (fun heq ↦ hiS (heq ▸ S.orderEmbOfFin_mem hS u))
    rw [← hsplit, hnot_zero, add_zero]
    have hswap_sum := sum_swapSubset_eq (k := k) i₀
      (fun T ↦
        (if hT : #T = k then shuffleMech R (fun u ↦ D (T.orderEmbOfFin hT u)) h else 0) -
        (if hT : #T = k then shuffleMech R (fun u ↦ D' (T.orderEmbOfFin hT u)) h else 0))
    have hswap_lhs :
        ∑ S ∈ allSubs, ∑ r : Fin k,
          (if hS : #S = k then
            let T := swapSubset i₀ S hS r
            (if hT : #T = k then shuffleMech R (fun u ↦ D (T.orderEmbOfFin hT u)) h else 0) -
            (if hT : #T = k then shuffleMech R (fun u ↦ D' (T.orderEmbOfFin hT u)) h else 0)
          else 0) =
        ∑ sr ∈ dom, (fD sr h - fD' sr h) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hS : #S = k
      · have hT : #(swapSubset i₀ S hS r) = k := card_swapSubset i₀ S hS r
        simp [fD, fD', hS, hT]
      · simp [fD, fD', hS]
    rw [hswap_lhs] at hswap_sum
    have hT_simp :
        ∑ T ∈ allSubs.filter (fun T ↦ i₀ ∈ T),
          ((if hT : #T = k then shuffleMech R (fun u ↦ D (T.orderEmbOfFin hT u)) h else 0) -
           (if hT : #T = k then shuffleMech R (fun u ↦ D' (T.orderEmbOfFin hT u)) h else 0)) =
        ∑ T ∈ allSubs.filter (fun T ↦ i₀ ∈ T),
          (if hT : #T = k then shuffleMech R (fun u ↦ D (T.orderEmbOfFin hT u)) h else 0) -
        ∑ T ∈ allSubs.filter (fun T ↦ i₀ ∈ T),
          (if hT : #T = k then shuffleMech R (fun u ↦ D' (T.orderEmbOfFin hT u)) h else 0) := by
      rw [Finset.sum_sub_distrib]
    rw [hT_simp] at hswap_sum
    simp only [γ, w, hdom_card, ← Finset.mul_sum]
    have htot :
        ((n.choose k : ℝ)⁻¹) *
            (∑ T ∈ allSubs.filter (fun T ↦ i₀ ∈ T),
              (if hT : #T = k then shuffleMech R (fun u ↦ D (T.orderEmbOfFin hT u)) h else 0) -
            ∑ T ∈ allSubs.filter (fun T ↦ i₀ ∈ T),
              (if hT : #T = k then shuffleMech R (fun u ↦ D' (T.orderEmbOfFin hT u)) h else 0)) =
          ((k : ℝ) / (n : ℝ)) *
            ((1 / ((n.choose k : ℝ) * (k : ℝ))) * ∑ sr ∈ dom, (fD sr h - fD' sr h)) := by
      have hdiv :
          ∑ T ∈ allSubs.filter (fun T ↦ i₀ ∈ T),
              (if hT : #T = k then shuffleMech R (fun u ↦ D (T.orderEmbOfFin hT u)) h else 0) -
            ∑ T ∈ allSubs.filter (fun T ↦ i₀ ∈ T),
              (if hT : #T = k then shuffleMech R (fun u ↦ D' (T.orderEmbOfFin hT u)) h else 0) =
            (∑ sr ∈ dom, (fD sr h - fD' sr h)) / (n : ℝ) := by
        rw [hswap_sum]
        field_simp [hn_pos.ne']
      rw [hdiv]
      field_simp [hn_pos.ne', hk_pos.ne', hall_pos.ne']
    simpa using htot
  have htern_sr :
      ∀ j : ℕ, 2 ≤ j → ∀ sr ∈ dom,
        (∀ h : histogramSet B k, gD' sr h = 0 → fD sr h = fD' sr h) ∧
        ∑ h ∈ Finset.univ.filter (fun h : histogramSet B k ↦ 0 < gD' sr h),
          |fD sr h - fD' sr h| ^ (j : ℝ) / gD' sr h ^ ((j : ℝ) - 1) ≤ ζ j ^ j := by
    intro j hj sr hsr
    have hS : #sr.1 = k := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hsr).1).2
    let T := swapSubset i₀ sr.1 hS sr.2
    have hT : #T = k := card_swapSubset i₀ sr.1 hS sr.2
    obtain ⟨σ, hAdj_perm⟩ := exists_perm_swapSubset hi₀ sr.1 hS sr.2
    have hσ_eq_D :
        shuffleMech R (fun u : Fin k ↦ D (T.orderEmbOfFin hT (σ u))) =
          shuffleMech R (fun u : Fin k ↦ D (T.orderEmbOfFin hT u)) := by
      simp only [shuffleMech_eq_prodShuffleDist]
      ext h
      exact prodShuffleDist_comp_perm (fun u ↦ R (D (T.orderEmbOfFin hT u))) σ h
    have hσ_eq_D' :
        shuffleMech R (fun u : Fin k ↦ D' (T.orderEmbOfFin hT (σ u))) =
          shuffleMech R (fun u : Fin k ↦ D' (T.orderEmbOfFin hT u)) := by
      simp only [shuffleMech_eq_prodShuffleDist]
      ext h
      exact prodShuffleDist_comp_perm (fun u ↦ R (D' (T.orderEmbOfFin hT u))) σ h
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_trans (by omega : 1 ≤ 2) hj)
    have hbound := (hTern (j : ℝ) hj1).2 hAdj_perm
    rw [hσ_eq_D, hσ_eq_D'] at hbound
    have hfd_eq : fD sr = shuffleMech R (fun u : Fin k ↦ D (T.orderEmbOfFin hT u)) := by
      ext h; simp [fD, hS, T]
    have hfd'_eq : fD' sr = shuffleMech R (fun u : Fin k ↦ D' (T.orderEmbOfFin hT u)) := by
      ext h; simp [fD', hS, T]
    have hgd'_eq : gD' sr = shuffleMech R (fun u : Fin k ↦ D' (sr.1.orderEmbOfFin hS u)) := by
      ext h; simp [gD', hS]
    rw [← hfd_eq, ← hfd'_eq, ← hgd'_eq] at hbound
    have hdom_sr : ∀ h : histogramSet B k, gD' sr h = 0 → fD sr h = fD' sr h := by
      intro h hg0
      by_contra hne
      have hterm_top :
          @ite ℝ≥0∞ (gD' sr h = 0) (Classical.propDecidable _)
            (@ite ℝ≥0∞ (fD sr h = fD' sr h) (Classical.propDecidable _) 0 ⊤)
            (ENNReal.ofReal (|fD sr h - fD' sr h| ^ (j : ℝ) / gD' sr h ^ ((j : ℝ) - 1))) = ⊤ := by
        simp [hg0, hne]
      have hle_top :
          (⊤ : ℝ≥0∞) ≤ ternaryChiDiv (j : ℝ) (fD sr) (fD' sr) (gD' sr) := by
        rw [← hterm_top, ternaryChiDiv_def]
        exact Finset.single_le_sum
          (f := fun y : histogramSet B k ↦
            if gD' sr y = 0 then if fD sr y = fD' sr y then 0 else ∞
            else ENNReal.ofReal (|fD sr y - fD' sr y| ^ (j : ℝ) / gD' sr y ^ ((j : ℝ) - 1)))
          (fun _ _ ↦ zero_le) (Finset.mem_univ h)
      exact absurd (le_trans hle_top hbound) (by simp)
    refine ⟨hdom_sr, ?_⟩
    have hg_nn : ∀ h : histogramSet B k, 0 ≤ gD' sr h := by
      intro h
      rw [hgd'_eq]
      exact (isDiscreteMarkovKernel_shuffleMech hR).nonneg _ h
    rw [ternaryChiDiv_eq_ofReal_sum hg_nn hdom_sr] at hbound
    have hbound' :
        ENNReal.ofReal
          (∑ h ∈ Finset.univ.filter (fun h : histogramSet B k ↦ gD' sr h ≠ 0),
            |fD sr h - fD' sr h| ^ (j : ℝ) / gD' sr h ^ ((j : ℝ) - 1)) ≤
        ENNReal.ofReal (ζ j ^ j) := by
      simpa [Real.rpow_natCast] using hbound
    have hreal := (ENNReal.ofReal_le_ofReal_iff (pow_nonneg (hζ_nn j hj) j)).mp hbound'
    have hfilt_eq :
        Finset.univ.filter (fun h : histogramSet B k ↦ 0 < gD' sr h) =
          Finset.univ.filter (fun h : histogramSet B k ↦ gD' sr h ≠ 0) := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (hg_nn h) hne.symm⟩
    rw [hfilt_eq]
    exact hreal
  have hM_sub := isDiscreteMarkovKernel_subsampledShuffleMech hkn hR
  have hsupp : ∀ h : histogramSet B k,
      subsampledShuffleMech n k R D' h = 0 → subsampledShuffleMech n k R D h = 0 := by
    intro h hM'0
    have hsum0 : ∑ sr ∈ dom, w * gD' sr h = 0 := by rwa [← hM'_eq h]
    have hg_all0 : ∀ sr ∈ dom, gD' sr h = 0 := by
      intro sr hsr
      have hnonneg : ∀ sr ∈ dom, 0 ≤ w * gD' sr h := by
        intro sr' hsr'
        have hS' : #sr'.1 = k := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hsr').1).2
        refine mul_nonneg hw_pos.le ?_
        simp only [gD', hS', ↓reduceDIte]
        exact (isDiscreteMarkovKernel_shuffleMech hR).nonneg _ h
      have hmul0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 sr hsr
      exact (mul_eq_zero.mp hmul0).resolve_left hw_pos.ne'
    have hdiff0 : subsampledShuffleMech n k R D h - subsampledShuffleMech n k R D' h = 0 := by
      rw [hdiff_eq h]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun sr hsr ↦ ?_)
      rw [(htern_sr 2 le_rfl sr hsr).1 h (hg_all0 sr hsr), sub_self, mul_zero]
    linarith
  refine ⟨hsupp, ?_⟩
  let posH := Finset.univ.filter (fun h : histogramSet B k ↦ 0 < subsampledShuffleMech n k R D' h)
  have hterm_expand : ∀ h ∈ posH,
      subsampledShuffleMech n k R D h ^ (lam : ℝ) *
        subsampledShuffleMech n k R D' h ^ (1 - (lam : ℝ)) =
      subsampledShuffleMech n k R D' h +
        (lam : ℝ) * (subsampledShuffleMech n k R D h - subsampledShuffleMech n k R D' h) +
        ∑ j ∈ Finset.Icc 2 lam,
          (lam.choose j : ℝ) *
            ((subsampledShuffleMech n k R D h - subsampledShuffleMech n k R D' h) ^ j /
              subsampledShuffleMech n k R D' h ^ (j - 1)) := by
    intro h hh
    have hq_pos : 0 < subsampledShuffleMech n k R D' h := (Finset.mem_filter.mp hh).2
    set p : ℝ := subsampledShuffleMech n k R D h
    set q : ℝ := subsampledShuffleMech n k R D' h
    have hp_eq : p = q * ((p - q) / q + 1) := by field_simp [hq_pos.ne']; ring
    conv_lhs => rw [Real.rpow_natCast, hp_eq, mul_pow, add_pow]
    have hsplit_range :
        ∑ j ∈ Finset.range (lam + 1),
          ((p - q) / q) ^ j * 1 ^ (lam - j) * (lam.choose j : ℝ) =
        1 + (lam : ℝ) * ((p - q) / q) +
          ∑ j ∈ Finset.Icc 2 lam,
            (lam.choose j : ℝ) * (((p - q) / q) ^ j) := by
      have h01 : Finset.range (lam + 1) = insert 0 (insert 1 (Finset.Icc 2 lam)) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [h01, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [pow_zero, pow_one, one_pow, mul_one, Nat.choose_zero_right,
        Nat.choose_one_right, Nat.cast_one]
      have hcomm :
          ∑ j ∈ Finset.Icc 2 lam, ((p - q) / q) ^ j * (lam.choose j : ℝ) =
            ∑ j ∈ Finset.Icc 2 lam, (lam.choose j : ℝ) * (((p - q) / q) ^ j) :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hcomm]
      ring
    conv_lhs => rw [hsplit_range]
    have hrpow_q : q ^ (1 - (lam : ℝ)) = (q ^ (lam - 1))⁻¹ := by
      have hsub : (1 : ℝ) - (lam : ℝ) = -(((lam - 1 : ℕ) : ℝ)) := by
        rw [Nat.cast_sub (by omega : 1 ≤ lam), Nat.cast_one]
        ring
      rw [hsub, Real.rpow_neg hq_pos.le, Real.rpow_natCast]
    rw [hrpow_q]
    have hqlam : q ^ lam = q * q ^ (lam - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ lam), pow_succ']
    conv_lhs =>
      rw [hqlam, mul_add, mul_add, add_mul, add_mul, Finset.mul_sum, Finset.sum_mul]
    have ht0 : q * q ^ (lam - 1) * 1 * (q ^ (lam - 1))⁻¹ = q := by
      field_simp [hq_pos.ne', (pow_ne_zero (lam - 1) hq_pos.ne')]
    have ht1 : q * q ^ (lam - 1) * ((lam : ℝ) * ((p - q) / q)) * (q ^ (lam - 1))⁻¹ =
        (lam : ℝ) * (p - q) := by
      field_simp [hq_pos.ne', (pow_ne_zero (lam - 1) hq_pos.ne')]
    rw [ht0, ht1]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_ge : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_le : j ≤ lam := (Finset.mem_Icc.mp hj).2
    have hj1 : 1 ≤ j := by omega
    rw [div_pow]
    have hq_split : q ^ (lam - 1) = q ^ (j - 1) * q ^ (lam - j) := by
      rw [← pow_add]
      congr 1
      omega
    have hq_j : q ^ j = q * q ^ (j - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ']
    rw [hq_split, hq_j]
    field_simp [hq_pos.ne', (pow_ne_zero (j - 1) hq_pos.ne'),
      (pow_ne_zero (lam - j) hq_pos.ne')]
  rw [Finset.sum_congr rfl hterm_expand, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsum_q : ∑ h ∈ posH, subsampledShuffleMech n k R D' h = 1 := by
    rw [← (hM_sub D').sum_eq_one]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun h _ hnot ↦ ?_
    have hle : subsampledShuffleMech n k R D' h ≤ 0 := by simpa [posH] using hnot
    exact le_antisymm hle (hM_sub.nonneg D' h)
  have hsum_p : ∑ h ∈ posH, subsampledShuffleMech n k R D h = 1 := by
    rw [← (hM_sub D).sum_eq_one]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun h _ hnot ↦ ?_
    have hle : subsampledShuffleMech n k R D' h ≤ 0 := by simpa [posH] using hnot
    exact hsupp h (le_antisymm hle (hM_sub.nonneg D' h))
  have hsum_diff0 :
      ∑ h ∈ posH, (lam : ℝ) * (subsampledShuffleMech n k R D h - subsampledShuffleMech n k R D' h) =
        0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum_p, hsum_q, sub_self, mul_zero]
  rw [hsum_q, hsum_diff0, add_zero, Finset.sum_comm]
  have hlog_le :
      ∑ j ∈ Finset.Icc 2 lam,
        ∑ h ∈ posH,
          (lam.choose j : ℝ) *
            ((subsampledShuffleMech n k R D h - subsampledShuffleMech n k R D' h) ^ j /
              subsampledShuffleMech n k R D' h ^ (j - 1)) ≤
      ∑ j ∈ Finset.Icc 2 lam, (lam.choose j : ℝ) * γ ^ j * ζ j ^ j := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [← Finset.mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hpoint :
        ∀ h ∈ posH,
          (subsampledShuffleMech n k R D h - subsampledShuffleMech n k R D' h) ^ j /
            subsampledShuffleMech n k R D' h ^ (j - 1) ≤
          γ ^ j *
            ∑ sr ∈ dom.filter (fun sr ↦ 0 < gD' sr h),
              w * (|fD sr h - fD' sr h| ^ (j : ℝ) / gD' sr h ^ ((j : ℝ) - 1)) := by
      intro h hh
      have hq_pos : 0 < subsampledShuffleMech n k R D' h := (Finset.mem_filter.mp hh).2
      have hden_pos : 0 < ∑ sr ∈ dom, w * gD' sr h := by rwa [← hM'_eq h]
      have hy_nn : ∀ sr ∈ dom, 0 ≤ gD' sr h := by
        intro sr hsr
        have hS : #sr.1 = k := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hsr).1).2
        simp only [gD', hS, ↓reduceDIte]
        exact (isDiscreteMarkovKernel_shuffleMech hR).nonneg _ h
      have hdom_h : ∀ sr ∈ dom, gD' sr h = 0 → fD sr h - fD' sr h = 0 :=
        fun sr hsr hg0 ↦ sub_eq_zero.mpr ((htern_sr j hj2 sr hsr).1 h hg0)
      have hjens := abs_sum_rpow_div_le dom hw_pos hj2
        (fun sr ↦ fD sr h - fD' sr h) (fun sr ↦ gD' sr h) hy_nn hdom_h hden_pos
      have hnum_le :
          (subsampledShuffleMech n k R D h - subsampledShuffleMech n k R D' h) ^ j ≤
            γ ^ j * |∑ sr ∈ dom, w * (fD sr h - fD' sr h)| ^ (j : ℝ) := by
        rw [hdiff_eq h, mul_pow, Real.rpow_natCast]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ_nn j)
        exact le_trans (le_abs_self _) (by rw [abs_pow])
      have hden_eq :
          subsampledShuffleMech n k R D' h ^ (j - 1) =
            (∑ sr ∈ dom, w * gD' sr h) ^ ((j : ℝ) - 1) := by
        rw [hM'_eq h, ← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
      calc
        (subsampledShuffleMech n k R D h - subsampledShuffleMech n k R D' h) ^ j /
            subsampledShuffleMech n k R D' h ^ (j - 1)
            ≤ (γ ^ j * |∑ sr ∈ dom, w * (fD sr h - fD' sr h)| ^ (j : ℝ)) /
                (∑ sr ∈ dom, w * gD' sr h) ^ ((j : ℝ) - 1) := by
              rw [hden_eq]
              exact div_le_div_of_nonneg_right hnum_le (Real.rpow_nonneg hden_pos.le _)
        _ = γ ^ j *
              (|∑ sr ∈ dom, w * (fD sr h - fD' sr h)| ^ (j : ℝ) /
                (∑ sr ∈ dom, w * gD' sr h) ^ ((j : ℝ) - 1)) := by ring
        _ ≤ γ ^ j *
              ∑ sr ∈ dom.filter (fun sr ↦ 0 < gD' sr h),
                w * (|fD sr h - fD' sr h| ^ (j : ℝ) / gD' sr h ^ ((j : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left hjens (pow_nonneg hγ_nn j)
    calc
      ∑ h ∈ posH,
          (subsampledShuffleMech n k R D h - subsampledShuffleMech n k R D' h) ^ j /
            subsampledShuffleMech n k R D' h ^ (j - 1)
          ≤ ∑ h ∈ posH,
              γ ^ j *
                ∑ sr ∈ dom.filter (fun sr ↦ 0 < gD' sr h),
                  w * (|fD sr h - fD' sr h| ^ (j : ℝ) / gD' sr h ^ ((j : ℝ) - 1)) :=
            Finset.sum_le_sum hpoint
      _ ≤ ∑ h : histogramSet B k,
              γ ^ j *
                ∑ sr ∈ dom.filter (fun sr ↦ 0 < gD' sr h),
                  w * (|fD sr h - fD' sr h| ^ (j : ℝ) / gD' sr h ^ ((j : ℝ) - 1)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun h _ _ ↦ ?_
            refine mul_nonneg (pow_nonneg hγ_nn j) (Finset.sum_nonneg fun sr hsr ↦ ?_)
            have hgsr : 0 < gD' sr h := (Finset.mem_filter.mp hsr).2
            exact mul_nonneg hw_pos.le
              (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hgsr.le _))
      _ = γ ^ j *
            ∑ sr ∈ dom, w *
              ∑ h ∈ Finset.univ.filter (fun h : histogramSet B k ↦ 0 < gD' sr h),
                |fD sr h - fD' sr h| ^ (j : ℝ) / gD' sr h ^ ((j : ℝ) - 1) := by
            rw [← Finset.mul_sum]
            congr 1
            simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun sr _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            split_ifs <;> ring
      _ ≤ γ ^ j * ∑ sr ∈ dom, w * (ζ j ^ j) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun sr hsr ↦ ?_)
              (pow_nonneg hγ_nn j)
            exact mul_le_mul_of_nonneg_left (htern_sr j hj2 sr hsr).2 hw_pos.le
      _ = γ ^ j * ζ j ^ j := by
            rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, hw_sum, one_mul]
  have hexp_pos :
      0 < 1 + ∑ j ∈ Finset.Icc 2 lam, (lam.choose j : ℝ) * γ ^ j * ζ j ^ j := by linarith
  calc
    1 + ∑ j ∈ Finset.Icc 2 lam, ∑ h ∈ posH,
          (lam.choose j : ℝ) *
            ((subsampledShuffleMech n k R D h - subsampledShuffleMech n k R D' h) ^ j /
              subsampledShuffleMech n k R D' h ^ (j - 1))
        ≤ 1 + ∑ j ∈ Finset.Icc 2 lam, (lam.choose j : ℝ) * γ ^ j * ζ j ^ j :=
          add_le_add_right hlog_le 1
    _ = Real.exp ((lam - 1) *
          ((1 / ((lam : ℝ) - 1)) *
            Real.log (1 + ∑ j ∈ Finset.Icc 2 lam, (lam.choose j : ℝ) * γ ^ j * ζ j ^ j))) := by
          have hcancel :
              ((lam : ℝ) - 1) *
                  ((1 / ((lam : ℝ) - 1)) *
                    Real.log (1 + ∑ j ∈ Finset.Icc 2 lam, (lam.choose j : ℝ) * γ ^ j * ζ j ^ j)) =
                Real.log (1 + ∑ j ∈ Finset.Icc 2 lam, (lam.choose j : ℝ) * γ ^ j * ζ j ^ j) := by
            field_simp [hlam1_pos.ne']
          rw [hcancel, Real.exp_log hexp_pos]

end SamplingReduction

end Papers.arxiv_2107_08763
