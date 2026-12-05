module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Sanitt, John Talbot, "The density
   Tur\'an problem for hypergraphs", arXiv:2108.13709, https://arxiv.org/abs/2108.13709.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Component
public import Papers.arxiv_2108_13709.Defs

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Pi

/-!
# Blow-Up Reduction, Component Supremum, and Maximum-Degree Lower Bound (`arXiv:2108.13709`)

Formalization of the blow-up density upper bound (`blowUpDensity_le_criticalEdgeDensity`),
equitable blow-up inflation (`exists_equitable_blowup_same_density`), the connected-component
reduction (`criticalEdgeDensity_eq_sup_components`), and Proposition `finite:prop`
(`1 - 1 / Δ(H) ≤ d_crit(H)`) from Sections 1 and 2 of Adam Sanitt and John Talbot,
*"The density Turán problem for hypergraphs"* (`arXiv:2108.13709`).

## Main declarations

- **Critical edge density bounds and equitable reduction**:
  `Papers.arxiv_2108_13709.blowUpDensity_le_criticalEdgeDensity`,
  `Papers.arxiv_2108_13709.exists_equitable_blowup_same_density`.
- **Connected-component reduction**:
  `Papers.arxiv_2108_13709.induceSubtype`,
  `Papers.arxiv_2108_13709.criticalEdgeDensity_eq_sup_components`.
- **Proposition `finite:prop`**:
  `Papers.arxiv_2108_13709.criticalEdgeDensity_ge_one_sub_inv_maxDegree`.

## Source correspondence

- `arxiv.tex`:
  - Section 1 (`sec:introduction`, lines 72–75): `blowUpDensity_le_criticalEdgeDensity`,
    `criticalEdgeDensity_eq_sup_components`.
  - Section 2, Proposition `finite:prop` (lines 126–132):
    `criticalEdgeDensity_ge_one_sub_inv_maxDegree`.
  - Section 4 (`proof:sec`, lines 214–215): `exists_equitable_blowup_same_density`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_13709

open Finset Function
open TauCeti (UniformHypergraph)
open TauCeti.UniformHypergraph

/-! ### Blow-up density invariance and critical edge density -/

section Invariance

variable {k : ℕ} {V : Type*}

private lemma image_fst_map_of_fst_eq [DecidableEq V] {A B : V → Type*}
    (g : (Σ v, A v) ↪ (Σ v, B v)) (hg : ∀ x, (g x).1 = x.1) (f : Finset (Σ v, A v)) :
    (f.map g).image Sigma.fst = f.image Sigma.fst := by
  ext v; simp only [mem_image, mem_map]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxv⟩ ↦ ⟨x, hx, (hg x).symm.trans hxv⟩,
    fun ⟨x, hx, hxv⟩ ↦ ⟨g x, ⟨x, hx, rfl⟩, (hg x).trans hxv⟩⟩

private lemma edgeDensityAt_mapEquiv_sigmaCongrRight {H : UniformHypergraph k V}
    {A B : V → Type*} [∀ v, Fintype (A v)] [∀ v, Fintype (B v)]
    (ψ : ∀ v, A v ≃ B v) (G : UniformHypergraph k (Σ v, A v)) (e : Finset V) :
    edgeDensityAt H B (G.mapEquiv (Equiv.sigmaCongrRight ψ)) e = edgeDensityAt H A G e := by
  classical
  rw [edgeDensityAt_eq, edgeDensityAt_eq]
  have hcard : #((G.mapEquiv (Equiv.sigmaCongrRight ψ)).edges.filter (·.image Sigma.fst = e)) =
      #(G.edges.filter (·.image Sigma.fst = e)) := by
    refine card_bij (fun f _ ↦ f.map (Equiv.sigmaCongrRight ψ).symm.toEmbedding) ?_
      (fun _ _ _ _ h ↦ (Finset.mapEmbedding _).injective h) ?_
    · intro f hf; rcases mem_filter.mp hf with ⟨hfG, hfimg⟩; rw [mem_mapEquiv_edges_iff] at hfG
      exact mem_filter.mpr ⟨hfG, by rw [image_fst_map_of_fst_eq _ (fun _ ↦ rfl) f, hfimg]⟩
    · intro f hf; rcases mem_filter.mp hf with ⟨hfG, hfimg⟩
      refine ⟨f.map (Equiv.sigmaCongrRight ψ).toEmbedding, mem_filter.mpr
        ⟨map_mem_mapEquiv_edges_iff.mpr hfG,
          (image_fst_map_of_fst_eq _ (fun _ ↦ rfl) f).trans hfimg⟩, ?_⟩
      ext x; simp only [mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hzx⟩ ↦
        ((Equiv.symm_apply_apply (Equiv.sigmaCongrRight ψ) z).symm.trans hzx) ▸ hz,
        fun hx ↦ ⟨Equiv.sigmaCongrRight ψ x, ⟨x, hx, rfl⟩,
          Equiv.symm_apply_apply (Equiv.sigmaCongrRight ψ) x⟩⟩
  have hprod : (∏ v ∈ e, (Fintype.card (B v) : ℝ)) = ∏ v ∈ e, (Fintype.card (A v) : ℝ) :=
    prod_congr rfl fun v _ ↦ by rw [Fintype.card_congr (ψ v)]
  rw [hcard, hprod]

private lemma isBlowUp_mapEquiv_sigmaCongrRight_iff {H : UniformHypergraph k V}
    {A B : V → Type*} [∀ v, Fintype (A v)] [∀ v, Fintype (B v)]
    (ψ : ∀ v, A v ≃ B v) {G : UniformHypergraph k (Σ v, A v)} :
    IsBlowUp H B (G.mapEquiv (Equiv.sigmaCongrRight ψ)) ↔ IsBlowUp H A G := by
  classical
  rw [isBlowUp_iff, isBlowUp_iff]
  refine ⟨fun h f hf ↦ ?_, fun h f hf ↦ ?_⟩
  · have h' := h (map_mem_mapEquiv_edges_iff.mpr hf); rw [mem_completeBlowUp_edges_iff] at h' ⊢
    rwa [card_map, image_fst_map_of_fst_eq _ (fun _ ↦ rfl) f] at h'
  · rw [mem_mapEquiv_edges_iff] at hf; have h' := h hf
    rw [mem_completeBlowUp_edges_iff] at h' ⊢
    rwa [card_map, image_fst_map_of_fst_eq _ (fun _ ↦ rfl) f] at h'

private lemma hasTransversal_mapEquiv_sigmaCongrRight {H : UniformHypergraph k V}
    {A B : V → Type*} (ψ : ∀ v, A v ≃ B v) {G : UniformHypergraph k (Σ v, A v)}
    (h : HasTransversal H A G) :
    HasTransversal H B (G.mapEquiv (Equiv.sigmaCongrRight ψ)) := by
  rw [hasTransversal_def] at h
  rcases h with ⟨X, K, hTK⟩
  rw [isTransversal_def] at hTK
  rcases hTK with ⟨hX, hKsub, hKiso⟩
  let Φ := Equiv.sigmaCongrRight ψ
  let X' : Finset (Σ v, B v) := X.map Φ.toEmbedding
  let eX : X ≃ X' :=
    { toFun := fun x ↦ ⟨Φ x.1, mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨Φ.symm y.1, by
        rcases mem_map.mp y.2 with ⟨x, hx, hxy⟩; rw [← hxy]; simpa using hx⟩
      left_inv := fun _ ↦ Subtype.ext (by simp), right_inv := fun _ ↦ Subtype.ext (by simp) }
  rw [hasTransversal_def]
  refine ⟨X', K.mapEquiv eX, ?_⟩
  rw [isTransversal_def]
  refine ⟨fun v ↦ ?_, fun f hf ↦ ?_, (isIso_iff.mpr ⟨(K.isoMapEquiv eX).symm⟩).trans hKiso⟩
  · obtain ⟨x, ⟨hxX, hx1⟩, huniq⟩ := hX v
    refine ⟨Φ x, ⟨mem_map.mpr ⟨x, hxX, rfl⟩, by simpa [Φ] using hx1⟩, fun y ⟨hyX', hy1⟩ ↦ ?_⟩
    rcases mem_map.mp hyX' with ⟨x', hx'X, rfl⟩; rw [huniq x' ⟨hx'X, by simpa [Φ] using hy1⟩]; rfl
  · rw [mem_mapEquiv_edges_iff] at hf
    have heq : f.map ⟨Subtype.val, Subtype.val_injective⟩ =
        ((f.map eX.symm.toEmbedding).map ⟨Subtype.val, Subtype.val_injective⟩).map
          Φ.toEmbedding := by
      ext y; simp only [mem_map, Function.Embedding.coeFn_mk]; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨(eX.symm z).1, ⟨eX.symm z, ⟨z, hz, rfl⟩, rfl⟩, Equiv.apply_symm_apply Φ z.1⟩
      · rintro ⟨_, ⟨w, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
        exact ⟨z, hz, (Equiv.apply_symm_apply Φ z.1).symm⟩
    rw [heq, map_mem_mapEquiv_edges_iff]; exact hKsub _ hf

private lemma hasTransversal_mapEquiv_sigmaCongrRight_iff {H : UniformHypergraph k V}
    {A B : V → Type*} (ψ : ∀ v, A v ≃ B v) {G : UniformHypergraph k (Σ v, A v)} :
    HasTransversal H B (G.mapEquiv (Equiv.sigmaCongrRight ψ)) ↔ HasTransversal H A G := by
  refine ⟨fun h ↦ ?_, hasTransversal_mapEquiv_sigmaCongrRight ψ⟩
  have h' := hasTransversal_mapEquiv_sigmaCongrRight (fun v ↦ (ψ v).symm) h
  have hΦ : Equiv.sigmaCongrRight (fun v ↦ (ψ v).symm) = (Equiv.sigmaCongrRight ψ).symm := by
    ext ⟨v, b⟩ <;> rfl
  rw [hΦ, mapEquiv_trans, Equiv.self_trans_symm, mapEquiv_id] at h'; exact h'

/-- Any `H`-free blow-up `G` with nonempty finite vertex classes has blow-up density at most
`criticalEdgeDensity H`. -/
theorem blowUpDensity_le_criticalEdgeDensity {H : UniformHypergraph k V} {A : V → Type*}
    [∀ v, Fintype (A v)] [∀ v, Nonempty (A v)] {G : UniformHypergraph k (Σ v, A v)}
    (hG : IsBlowUp H A G) (hfree : ¬ HasTransversal H A G) :
    blowUpDensity H A G ≤ criticalEdgeDensity H := by
  let a : V → ℕ := fun v ↦ Fintype.card (A v)
  let ψ : ∀ v, A v ≃ Fin (a v) := fun v ↦ Fintype.equivFin (A v)
  let G' : UniformHypergraph k (Σ v, Fin (a v)) := G.mapEquiv (Equiv.sigmaCongrRight ψ)
  have hdens : blowUpDensity H (fun v ↦ Fin (a v)) G' = blowUpDensity H A G := by
    simp only [blowUpDensity_def]; congr 1; ext d; simp only [Set.mem_image]
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦
      by rw [edgeDensityAt_mapEquiv_sigmaCongrRight]
  exact criticalEdgeDensity_def H ▸ le_csSup (bddAbove_criticalEdgeDensity_set H)
    ⟨a, fun _ ↦ Fintype.card_pos, G', (isBlowUp_mapEquiv_sigmaCongrRight_iff ψ).mpr hG,
      fun htr ↦ hfree ((hasTransversal_mapEquiv_sigmaCongrRight_iff ψ).mp htr), hdens.symm⟩

end Invariance

/-! ### Equitable blow-up reduction -/

section EquitableBlowUp

variable {k : ℕ} {V : Type*}

/-- **Equitable blow-up reduction**: any `H`-free blow-up `G` with nonempty finite vertex classes
`A v` can be inflated into an `H`-free uniform blow-up `G'` with common class size
`n = ∏ v, |A v|` and identical edge densities and blow-up density. -/
theorem exists_equitable_blowup_same_density [Fintype V]
    (H : UniformHypergraph k V) (A : V → Type*) [∀ v, Fintype (A v)] [∀ v, Nonempty (A v)]
    (G : UniformHypergraph k (Σ v, A v)) (hG : IsBlowUp H A G) (hfree : ¬ HasTransversal H A G) :
    let n := ∏ v : V, Fintype.card (A v)
    0 < n ∧ ∃ G' : UniformHypergraph k (Σ _ : V, Fin n),
      IsBlowUp H (fun _ ↦ Fin n) G' ∧
      ¬ HasTransversal H (fun _ ↦ Fin n) G' ∧
      (∀ e ∈ H.edges, edgeDensityAt H (fun _ ↦ Fin n) G' e = edgeDensityAt H A G e) ∧
      blowUpDensity H (fun _ ↦ Fin n) G' = blowUpDensity H A G := by
  classical
  intro n
  have hn : 0 < n := prod_pos fun _ _ ↦ Fintype.card_pos
  let m : V → ℕ := fun v ↦ ∏ u ∈ univ.erase v, Fintype.card (A u)
  have hm_pos : ∀ v, 0 < m v := fun _ ↦ prod_pos fun _ _ ↦ Fintype.card_pos
  have hprod_v : ∀ v : V, Fintype.card (A v) * m v = n := fun v ↦
    mul_prod_erase univ (fun u ↦ Fintype.card (A u)) (mem_univ v)
  let ψ : ∀ v : V, Fin n ≃ A v × Fin (m v) := fun v ↦
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, hprod_v v])).symm
  let π : (Σ _ : V, Fin n) → (Σ v, A v) := fun x ↦ ⟨x.1, (ψ x.1 x.2).1⟩
  let G' : UniformHypergraph k (Σ _ : V, Fin n) :=
    { edges := (uniformCompleteBlowUp H n).edges.filter (fun f' ↦ f'.image π ∈ G.edges)
      edge_card := fun f' hf' ↦ (uniformCompleteBlowUp H n).edge_card f' (mem_filter.mp hf').1 }
  have hG' : IsBlowUp H (fun _ ↦ Fin n) G' :=
    isBlowUp_iff.mpr (uniformCompleteBlowUp_def H n ▸ filter_subset _ _)
  have hfree' : ¬ HasTransversal H (fun _ ↦ Fin n) G' := fun htr ↦ by
    rcases (hasTransversal_iff_exists_section hG').mp htr with ⟨s', hs'⟩
    refine hfree ((hasTransversal_iff_exists_section hG).mpr
      ⟨fun v ↦ (ψ v (s' v)).1, fun e he ↦ ?_⟩)
    have himg : (e.image (fun v : V ↦ (⟨v, s' v⟩ : Σ _ : V, Fin n))).image π =
        e.image (fun v ↦ ⟨v, (ψ v (s' v)).1⟩) := by ext x; simp [π]
    exact himg ▸ (mem_filter.mp (hs' e he)).2
  have hdens : ∀ e ∈ H.edges, edgeDensityAt H (fun _ ↦ Fin n) G' e = edgeDensityAt H A G e := by
    intro e he; rw [edgeDensityAt_eq, edgeDensityAt_eq]
    let S := G.edges.filter (·.image Sigma.fst = e)
    let S' := G'.edges.filter (·.image Sigma.fst = e)
    have hmaps : ∀ f' ∈ S', f'.image π ∈ S := fun f' hf' ↦ by
      rcases mem_filter.mp hf' with ⟨hf'G, hf'img⟩
      refine mem_filter.mpr ⟨(mem_filter.mp hf'G).2, ?_⟩
      rw [← hf'img]; ext v; simp only [mem_image]
      exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hzv⟩ ↦ ⟨z, hz, hzv⟩,
        fun ⟨z, hz, hzv⟩ ↦ ⟨π z, ⟨z, hz, rfl⟩, hzv⟩⟩
    have hfib_card : ∀ f ∈ S, #(S'.filter (·.image π = f)) = ∏ v ∈ e, m v := fun f hf ↦ by
      rcases mem_filter.mp hf with ⟨hfG, hfimg⟩
      have hf_comp := mem_completeBlowUp_edges_iff.mp (isBlowUp_iff.mp hG hfG)
      let lift : (∀ v ∈ e, Fin (m v)) → Finset (Σ _ : V, Fin n) := fun t ↦
        f.attach.image fun x ↦ ⟨x.1.1, (ψ x.1.1).symm
          ⟨x.1.2, t x.1.1 (hfimg ▸ mem_image_of_mem Sigma.fst x.2)⟩⟩
      have hlift_pi : ∀ t, (lift t).image π = f := fun t ↦ by
        ext y; simp only [lift, mem_image, mem_attach, true_and, Subtype.exists]
        exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ by
          simp only [π, Equiv.apply_symm_apply] at hxy; exact hxy ▸ hx,
          fun hy ↦ ⟨_, ⟨y, hy, rfl⟩, by simp [π]⟩⟩
      have hlift_fst : ∀ t, (lift t).image Sigma.fst = e := fun t ↦ by
        rw [← hfimg]; ext v; simp only [lift, mem_image, mem_attach, true_and, Subtype.exists]
        exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxv⟩ ↦ ⟨x, hx, hxv⟩,
          fun ⟨x, hx, hxv⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, hxv⟩⟩
      have hcard_bij :
          #(e.pi fun v ↦ (univ : Finset (Fin (m v)))) = #(S'.filter (·.image π = f)) := by
        refine card_bij (fun t _ ↦ lift t) (fun t _ ↦ ?_) (fun t₁ _ t₂ _ hEq ↦ ?_)
          (fun f' hf' ↦ ?_)
        · have hinj : Set.InjOn (fun x : {y // y ∈ f} ↦ (⟨x.1.1, (ψ x.1.1).symm
              ⟨x.1.2, t x.1.1 (hfimg ▸ mem_image_of_mem Sigma.fst x.2)⟩⟩ : Σ _ : V, Fin n))
              (f.attach : Finset {y // y ∈ f}) := fun ⟨x₁, _⟩ _ ⟨x₂, _⟩ _ hEq ↦ by
            have hπ : π ⟨x₁.1, _⟩ = π ⟨x₂.1, _⟩ := congrArg π hEq
            simp only [π, Equiv.apply_symm_apply] at hπ; exact Subtype.ext hπ
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨?_, ?_⟩, hlift_fst t⟩, hlift_pi t⟩
          · rw [uniformCompleteBlowUp_def, mem_completeBlowUp_edges_iff]
            exact ⟨by dsimp only [lift]; rw [card_image_of_injOn hinj, card_attach, hf_comp.1],
              by rw [hlift_fst t, H.edge_card e he], (hlift_fst t) ▸ he⟩
          · rwa [hlift_pi t]
        · funext v hv
          rcases mem_image.mp (hfimg.symm ▸ hv : v ∈ f.image Sigma.fst) with ⟨x, hx, rfl⟩
          have hmem : (⟨x.1, (ψ x.1).symm
              ⟨x.2, t₁ x.1 (hfimg ▸ mem_image_of_mem Sigma.fst hx)⟩⟩ : Σ _ : V, Fin n) ∈
              lift t₂ := hEq ▸ mem_image.mpr ⟨⟨x, hx⟩, mem_attach _ _, rfl⟩
          rcases mem_image.mp hmem with ⟨⟨y, _⟩, -, hyEq⟩
          have hπy : π ⟨y.1, _⟩ = π ⟨x.1, _⟩ := congrArg π hyEq
          simp only [π, Equiv.apply_symm_apply] at hπy
          have hyx : y = x := Sigma.ext (congrArg Sigma.fst hπy) (Sigma.ext_iff.mp hπy).2; subst hyx
          simpa using (congrArg (fun j ↦ (ψ y.1 j).2) (eq_of_heq (Sigma.ext_iff.mp hyEq).2)).symm
        · rcases mem_filter.mp hf' with ⟨hf'S, hf'pi⟩; rcases mem_filter.mp hf'S with ⟨hf'G, hf'img⟩
          have hinj := injOn_fst_of_mem_completeBlowUp (isBlowUp_iff.mp hG' hf'G)
          have hch : ∀ v ∈ e, ∃ z ∈ f', z.1 = v := fun v hv ↦ mem_image.mp (hf'img.symm ▸ hv)
          let t : ∀ v ∈ e, Fin (m v) := fun v hv ↦ (ψ v (hch v hv).choose.2).2
          refine ⟨t, mem_pi.mpr fun _ _ ↦ mem_univ _, ?_⟩
          ext z; simp only [lift, mem_image, mem_attach, true_and, Subtype.exists]; constructor
          · rintro ⟨y, hy, hyz⟩; rcases mem_image.mp (hf'pi ▸ hy) with ⟨z', hz', rfl⟩
            have hz'1 : z'.1 ∈ e := hf'img ▸ mem_image_of_mem Sigma.fst hz'
            have heqz := hinj hz' (hch z'.1 hz'1).choose_spec.1 (hch z'.1 hz'1).choose_spec.2.symm
            have hzz' : z = z' := hyz.symm.trans (Sigma.ext rfl (heq_of_eq (by
              dsimp only [t, π]; rw [← heqz]; exact (ψ z'.1).left_inv z'.2)))
            exact hzz' ▸ hz'
          · intro hz; have hz1 : z.1 ∈ e := hf'img ▸ mem_image_of_mem Sigma.fst hz
            have heqz := hinj hz (hch z.1 hz1).choose_spec.1 (hch z.1 hz1).choose_spec.2.symm
            refine ⟨π z, hf'pi ▸ mem_image_of_mem π hz, Sigma.ext rfl (heq_of_eq ?_)⟩
            dsimp only [t, π]; rw [← heqz]; exact (ψ z.1).left_inv z.2
      rw [← hcard_bij, card_pi]; exact prod_congr rfl fun _ _ ↦ by simp
    have hcard_mul : (#S' : ℝ) = (#S : ℝ) * ∏ v ∈ e, (m v : ℝ) := by
      exact_mod_cast (by rw [card_eq_sum_card_fiberwise hmaps, sum_congr rfl hfib_card,
        sum_const, smul_eq_mul] : #S' = #S * ∏ v ∈ e, m v)
    have hden_mul : (∏ v ∈ e, (Fintype.card (Fin n) : ℝ)) =
        (∏ v ∈ e, (Fintype.card (A v) : ℝ)) * ∏ v ∈ e, (m v : ℝ) := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun v _ ↦ by rw [Fintype.card_fin, ← hprod_v v, Nat.cast_mul]
    rw [hcard_mul, hden_mul, mul_div_mul_right _ _
      (prod_ne_zero_iff.mpr fun v _ ↦ by exact_mod_cast (hm_pos v).ne')]
  refine ⟨hn, G', hG', hfree', hdens, ?_⟩
  simp only [blowUpDensity_def]; congr 1; ext d; simp only [Set.mem_image]
  exact exists_congr fun _ ↦ and_congr_right fun he ↦ by rw [hdens _ he]

end EquitableBlowUp

/-! ### Connected-component reduction -/

section Components

variable {k : ℕ} {V : Type*}

/-- Subhypergraph of `H` induced on a subset `S : Set V`. -/
noncomputable def induceSubtype [Fintype V] [DecidableEq V] (H : UniformHypergraph k V)
    (S : Set V) : UniformHypergraph k S where
  edges := by
    classical
    exact Finset.univ.filter fun e : Finset S ↦ e.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ H.edges
  edge_card e he := by
    classical
    rw [mem_filter] at he
    simpa [card_map] using H.edge_card _ he.2

/-- Membership characterization for `(induceSubtype H S).edges`. -/
@[simp]
lemma mem_induceSubtype_edges_iff [Fintype V] [DecidableEq V] {H : UniformHypergraph k V}
    {S : Set V} {e : Finset S} :
    e ∈ (induceSubtype H S).edges ↔ e.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ H.edges := by
  classical
  simp [induceSubtype]

private lemma map_val_attach_image {V : Type*} [DecidableEq V] {e : Finset V} {S : Set V}
    (heS : (e : Set V) ⊆ S) :
    (e.attach.image fun x ↦ (⟨x.1, heS x.2⟩ : S)).map ⟨Subtype.val, Subtype.val_injective⟩ = e := by
  ext w; simp only [mem_map, mem_image, mem_attach, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨⟨v, hv⟩, rfl⟩, h⟩; exact h ▸ hv
  · intro hw; exact ⟨⟨w, heS hw⟩, ⟨⟨w, hw⟩, rfl⟩, rfl⟩

private lemma image_fst_map_emb {V : Type*} [DecidableEq V] {C : Set V} {B : C → Type*}
    {A : V → Type*} (g : (Σ u : C, B u) ↪ (Σ v, A v)) (hg : ∀ x, (g x).1 = x.1.1)
    (f : Finset (Σ u : C, B u)) :
    (f.map g).image Sigma.fst = (f.image Sigma.fst).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext v; simp only [mem_image, mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hxv⟩; exact ⟨x.1, ⟨x, hx, rfl⟩, (hg x).symm.trans hxv⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, hxv⟩; exact ⟨g x, ⟨x, hx, rfl⟩, (hg x).trans hxv⟩

private lemma criticalEdgeDensity_eq_zero_of_edges_empty [Finite V] {H : UniformHypergraph k V}
    (hempty : H.edges = ∅) : criticalEdgeDensity H = 0 := by
  classical
  rw [criticalEdgeDensity_def]
  have hS : { d : ℝ | ∃ (a : V → ℕ), (∀ v, 0 < a v) ∧
      ∃ G : UniformHypergraph k (Σ v, Fin (a v)), IsBlowUp H (fun v ↦ Fin (a v)) G ∧
        ¬ HasTransversal H (fun v ↦ Fin (a v)) G ∧
        d = blowUpDensity H (fun v ↦ Fin (a v)) G } = ∅ := by
    ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨a, ha, G, hG, hfree, -⟩
    have : ∀ v, Nonempty (Fin (a v)) := fun v ↦ ⟨⟨0, ha v⟩⟩
    exact hfree ((hasTransversal_iff_exists_section hG).mpr
      ⟨fun v ↦ ⟨0, ha v⟩, fun e he ↦ by rw [hempty] at he; simp at he⟩)
  rw [hS, Real.sSup_empty]

private lemma criticalEdgeDensity_le_sup_components [Fintype V] [DecidableEq V]
    (hk : 1 ≤ k) (H : UniformHypergraph k V) :
    criticalEdgeDensity H ≤
      sSup { d : ℝ | ∃ C ∈ H.toHypergraph.components,
        d = criticalEdgeDensity (induceSubtype H C) } := by
  classical
  have hbdd : BddAbove { d : ℝ | ∃ C ∈ H.toHypergraph.components,
      d = criticalEdgeDensity (induceSubtype H C) } :=
    ⟨1, by rintro d ⟨C, -, rfl⟩; exact criticalEdgeDensity_le_one _⟩
  by_cases hS_ne : { d : ℝ | ∃ (a : V → ℕ), (∀ v, 0 < a v) ∧
      ∃ G : UniformHypergraph k (Σ v, Fin (a v)), IsBlowUp H (fun v ↦ Fin (a v)) G ∧
        ¬ HasTransversal H (fun v ↦ Fin (a v)) G ∧
        d = blowUpDensity H (fun v ↦ Fin (a v)) G }.Nonempty
  · rw [criticalEdgeDensity_def]
    refine csSup_le hS_ne ?_
    rintro _ ⟨a, ha, G, hG, hfree, rfl⟩
    let embC (C : Set V) : (Σ u : C, Fin (a u.1)) ↪ (Σ v, Fin (a v)) :=
      ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun x y hEq ↦ by
        cases x with | mk u₁ j₁ =>
        cases y with | mk u₂ j₂ =>
        simp only [Sigma.mk.inj_iff] at hEq
        rcases hEq with ⟨h1, h2⟩
        obtain rfl : u₁ = u₂ := Subtype.ext h1
        exact Sigma.ext rfl h2⟩
    let restrictG (C : Set V) : UniformHypergraph k (Σ u : C, Fin (a u.1)) :=
      { edges := Finset.univ.filter fun f ↦ f.map (embC C) ∈ G.edges
        edge_card := fun f hf ↦ by
          rw [mem_filter] at hf; simpa [card_map] using G.edge_card _ hf.2 }
    have hGC_blow : ∀ C : Set V,
        IsBlowUp (induceSubtype H C) (fun u ↦ Fin (a u.1)) (restrictG C) := by
      intro C
      rw [isBlowUp_iff]
      intro f hf
      rw [mem_filter] at hf
      have hcomp := mem_completeBlowUp_edges_iff.mp (isBlowUp_iff.mp hG hf.2)
      rw [mem_completeBlowUp_edges_iff]
      have hfc : #f = k := by simpa [card_map] using hcomp.1
      have himg_fst : (f.image Sigma.fst).map ⟨Subtype.val, Subtype.val_injective⟩ =
          (f.map (embC C)).image Sigma.fst :=
        (image_fst_map_emb (embC C) (fun _ ↦ rfl) f).symm
      have hinj_fst : #(f.image Sigma.fst) = k := by
        rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, himg_fst, hcomp.2.1]
      exact ⟨hfc, hinj_fst, mem_induceSubtype_edges_iff.mpr (himg_fst ▸ hcomp.2.2)⟩
    have hexC : ∃ C ∈ H.toHypergraph.components,
        ¬ HasTransversal (induceSubtype H C) (fun u ↦ Fin (a u.1)) (restrictG C) := by
      by_contra hall
      push Not at hall
      have hsec : ∀ C : H.toHypergraph.components,
          ∃ s : (u : C.1) → Fin (a u.1), ∀ e ∈ (induceSubtype H C.1).edges,
            e.image (fun u ↦ ⟨u, s u⟩) ∈ (restrictG C.1).edges := by
        intro ⟨C, hC⟩
        have : ∀ u : C, Nonempty (Fin (a u.1)) := fun u ↦ ⟨⟨0, ha u.1⟩⟩
        exact (hasTransversal_iff_exists_section (hGC_blow C)).mp (hall C hC)
      have hchoose_eq : ∀ C₁ hC₁ C₂ hC₂ (_hEq : C₁ = C₂) (u : V) (h₁ : u ∈ C₁) (h₂ : u ∈ C₂),
          (hsec ⟨C₁, hC₁⟩).choose ⟨u, h₁⟩ = (hsec ⟨C₂, hC₂⟩).choose ⟨u, h₂⟩ := by
        rintro _ _ _ _ rfl _ _ _; rfl
      let s : ∀ v : V, Fin (a v) := fun v ↦
        let C := H.toHypergraph.componentOf v
        have hvC : v ∈ C := H.toHypergraph.mem_componentOf_self
          (H.toHypergraph_vertexSet ▸ Set.mem_univ v)
        have hC : C ∈ H.toHypergraph.components := H.toHypergraph.componentOf_mem_components
          (H.toHypergraph_vertexSet ▸ Set.mem_univ v)
        (hsec ⟨C, hC⟩).choose ⟨v, hvC⟩
      have hs_ok : ∀ e ∈ H.edges, e.image (fun v ↦ ⟨v, s v⟩) ∈ G.edges := by
        intro e he
        obtain ⟨v₀, hv₀⟩ := card_pos.mp (by rw [H.edge_card e he]; omega)
        let C := H.toHypergraph.componentOf v₀
        have hC : C ∈ H.toHypergraph.components := H.toHypergraph.componentOf_mem_components
          (H.toHypergraph_vertexSet ▸ Set.mem_univ v₀)
        have he_sub : (e : Set V) ⊆ C :=
          H.toHypergraph.subset_componentOf_of_mem_edgeSet
            (coe_mem_toHypergraph_edgeSet.mpr he) hv₀
        let eC : Finset C := e.attach.image fun x ↦ ⟨x.1, he_sub x.2⟩
        have heC_map : eC.map ⟨Subtype.val, Subtype.val_injective⟩ = e :=
          map_val_attach_image he_sub
        have heC_mem : eC ∈ (induceSubtype H C).edges :=
          mem_induceSubtype_edges_iff.mpr (heC_map ▸ he)
        have hmemGC := (hsec ⟨C, hC⟩).choose_spec eC heC_mem
        rw [mem_filter] at hmemGC
        convert hmemGC.2 using 1
        ext ⟨w, j⟩
        simp only [mem_map, mem_image, eC, mem_attach, true_and]
        constructor
        · rintro ⟨v, hv, hEq⟩
          obtain rfl : v = w := congrArg Sigma.fst hEq
          have hj : s v = j := eq_of_heq (Sigma.ext_iff.mp hEq).2
          have hCv : H.toHypergraph.componentOf v = C :=
            H.toHypergraph.componentOf_eq_of_mem_components hC (he_sub hv)
          refine ⟨⟨⟨v, he_sub hv⟩, (hsec ⟨C, hC⟩).choose ⟨v, he_sub hv⟩⟩,
            ⟨⟨v, he_sub hv⟩, ⟨⟨v, hv⟩, rfl⟩, rfl⟩, Sigma.ext rfl (heq_of_eq ?_)⟩
          exact (hchoose_eq C hC _ _ hCv.symm v _ _).trans hj
        · rintro ⟨_, ⟨u, ⟨⟨v, hv⟩, huv⟩, rfl⟩, hEq⟩
          have huv' : v = u.1 := congrArg Subtype.val huv
          have hCv : H.toHypergraph.componentOf u.1 = C :=
            H.toHypergraph.componentOf_eq_of_mem_components hC u.2
          refine ⟨u.1, huv' ▸ hv, ?_⟩
          simp only [embC] at hEq
          rw [← hEq]; refine Sigma.ext rfl (heq_of_eq ?_)
          exact hchoose_eq _ _ C hC hCv u.1 _ _
      have : ∀ v, Nonempty (Fin (a v)) := fun v ↦ ⟨⟨0, ha v⟩⟩
      exact hfree ((hasTransversal_iff_exists_section hG).mpr ⟨s, hs_ok⟩)
    rcases hexC with ⟨C, hC, hfreeC⟩
    have hC_edge_ne : (induceSubtype H C).edges.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have : ∀ u : C, Nonempty (Fin (a u.1)) := fun u ↦ ⟨⟨0, ha u.1⟩⟩
      exact hfreeC ((hasTransversal_iff_exists_section (hGC_blow C)).mpr
        ⟨fun u ↦ ⟨0, ha u.1⟩, fun e he ↦ by rw [hempty] at he; simp at he⟩)
    have hdens_le : blowUpDensity H (fun v ↦ Fin (a v)) G ≤
        blowUpDensity (induceSubtype H C) (fun u ↦ Fin (a u.1)) (restrictG C) := by
      rw [blowUpDensity_eq_min' hC_edge_ne, le_inf'_iff]
      intro eC heC
      have he : eC.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ H.edges :=
        mem_induceSubtype_edges_iff.mp heC
      have hdens_eq :
          edgeDensityAt (induceSubtype H C) (fun u ↦ Fin (a u.1)) (restrictG C) eC =
            edgeDensityAt H (fun v ↦ Fin (a v)) G
              (eC.map ⟨Subtype.val, Subtype.val_injective⟩) := by
        rw [edgeDensityAt_eq, edgeDensityAt_eq]
        have hcard : #((restrictG C).edges.filter (·.image Sigma.fst = eC)) =
            #(G.edges.filter (·.image Sigma.fst =
              eC.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
          refine card_bij (fun f _ ↦ f.map (embC C)) (fun f hf ↦ ?_)
            (fun _ _ _ _ h ↦ (Finset.mapEmbedding _).injective h) (fun f' hf' ↦ ?_)
          · rcases mem_filter.mp hf with ⟨hfGC, hfimg⟩
            refine mem_filter.mpr ⟨(mem_filter.mp hfGC).2, ?_⟩
            rw [image_fst_map_emb (embC C) (fun _ ↦ rfl) f, hfimg]
          · rcases mem_filter.mp hf' with ⟨hf'G, hf'img⟩
            have hf'sub : ∀ x ∈ f', x.1 ∈ C := fun x hx ↦ by
              have h1 : x.1 ∈ eC.map ⟨Subtype.val, Subtype.val_injective⟩ :=
                hf'img ▸ mem_image_of_mem Sigma.fst hx
              rcases mem_map.mp h1 with ⟨u, _, hu_eq⟩; exact hu_eq ▸ u.2
            let f : Finset (Σ u : C, Fin (a u.1)) :=
              f'.attach.image fun x ↦ ⟨⟨x.1.1, hf'sub x.1 x.2⟩, x.1.2⟩
            have hfmap : f.map (embC C) = f' := by
              ext ⟨v, j⟩
              simp only [f, mem_map, mem_image, mem_attach, true_and]
              constructor
              · rintro ⟨_, ⟨⟨x, hx⟩, rfl⟩, hEq⟩; exact hEq ▸ hx
              · intro hx
                exact ⟨⟨⟨v, hf'sub ⟨v, j⟩ hx⟩, j⟩, ⟨⟨⟨v, j⟩, hx⟩, rfl⟩, rfl⟩
            refine ⟨f, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hfmap.symm ▸ hf'G⟩, ?_⟩,
              hfmap⟩
            apply Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩
            rw [← image_fst_map_emb (embC C) (fun _ ↦ rfl) f, hfmap, hf'img]
        have hprod : (∏ u ∈ eC, (Fintype.card (Fin (a u.1)) : ℝ)) =
            ∏ v ∈ eC.map ⟨Subtype.val, Subtype.val_injective⟩,
              (Fintype.card (Fin (a v)) : ℝ) := by
          rw [Finset.prod_map]; rfl
        rw [hcard, hprod]
      exact hdens_eq ▸ blowUpDensity_le_edgeDensityAt he
    have : ∀ u : C, Nonempty (Fin (a u.1)) := fun u ↦ ⟨⟨0, ha u.1⟩⟩
    exact hdens_le.trans ((blowUpDensity_le_criticalEdgeDensity (hGC_blow C) hfreeC).trans
      (le_csSup hbdd ⟨C, hC, rfl⟩))
  · rw [criticalEdgeDensity_def, Set.not_nonempty_iff_eq_empty.mp hS_ne, Real.sSup_empty]
    exact Real.sSup_nonneg fun d ⟨C, _, hCd⟩ ↦ hCd ▸ criticalEdgeDensity_nonneg _

private lemma criticalEdgeDensity_induceSubtype_le [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (hne : H.edges.Nonempty) (C : Set V) :
    criticalEdgeDensity (induceSubtype H C) ≤ criticalEdgeDensity H := by
  classical
  by_cases hCE : (induceSubtype H C).edges.Nonempty
  · by_cases hSC : { d : ℝ | ∃ (a : C → ℕ), (∀ u, 0 < a u) ∧
        ∃ G : UniformHypergraph k (Σ u, Fin (a u)),
          IsBlowUp (induceSubtype H C) (fun u ↦ Fin (a u)) G ∧
          ¬ HasTransversal (induceSubtype H C) (fun u ↦ Fin (a u)) G ∧
          d = blowUpDensity (induceSubtype H C) (fun u ↦ Fin (a u)) G }.Nonempty
    · rw [criticalEdgeDensity_def]
      refine csSup_le hSC ?_
      rintro _ ⟨aC, haC, GC, hGC, hfreeC, rfl⟩
      let a : V → ℕ := fun v ↦ if hv : v ∈ C then aC ⟨v, hv⟩ else 1
      have ha : ∀ v, 0 < a v := fun v ↦ by
        dsimp only [a]; split_ifs <;> [exact haC _; exact Nat.one_pos]
      have : ∀ v, Nonempty (Fin (a v)) := fun v ↦ ⟨⟨0, ha v⟩⟩
      have : ∀ u : C, Nonempty (Fin (aC u)) := fun u ↦ ⟨⟨0, haC u⟩⟩
      let embC : (Σ u : C, Fin (aC u)) ↪ (Σ v, Fin (a v)) :=
        ⟨fun x ↦ ⟨x.1.1, Fin.cast (by simp [a, x.1.2]) x.2⟩, fun x y hEq ↦ by
          cases x with | mk u₁ j₁ =>
          cases y with | mk u₂ j₂ =>
          simp only [Sigma.mk.inj_iff] at hEq
          rcases hEq with ⟨hu, hj⟩
          have hu' : u₁ = u₂ := Subtype.ext hu; subst hu'
          exact Sigma.ext rfl (heq_of_eq (Fin.cast_injective _ (eq_of_heq hj)))⟩
      let G : UniformHypergraph k (Σ v, Fin (a v)) :=
        { edges := (completeBlowUp H (fun v ↦ Fin (a v))).edges.filter fun f ↦
            ((f.image Sigma.fst : Set V) ⊆ C) → ∃ fC ∈ GC.edges, fC.map embC = f
          edge_card := fun f hf ↦
            (completeBlowUp H (fun v ↦ Fin (a v))).edge_card f (mem_filter.mp hf).1 }
      have hG : IsBlowUp H (fun v ↦ Fin (a v)) G := isBlowUp_iff.mpr (filter_subset _ _)
      have hfree : ¬ HasTransversal H (fun v ↦ Fin (a v)) G := fun htr ↦ by
        rcases (hasTransversal_iff_exists_section hG).mp htr with ⟨s, hs⟩
        let sC : ∀ u : C, Fin (aC u) := fun u ↦ Fin.cast (by simp [a, u.2]) (s u.1)
        refine hfreeC ((hasTransversal_iff_exists_section hGC).mpr ⟨sC, fun eC heC ↦ ?_⟩)
        have heH : eC.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ H.edges :=
          mem_induceSubtype_edges_iff.mp heC
        have hs_e := mem_filter.mp (hs _ heH)
        have hsub : (((eC.map ⟨Subtype.val, Subtype.val_injective⟩).image
            (fun v ↦ (⟨v, s v⟩ : Σ v, Fin (a v)))).image Sigma.fst : Set V) ⊆ C := by
          intro v hv
          simp only [Finset.mem_coe, mem_image, mem_map, Function.Embedding.coeFn_mk] at hv
          rcases hv with ⟨_, ⟨w, ⟨u, _, rfl⟩, rfl⟩, rfl⟩; exact u.2
        obtain ⟨fC, hfC_mem, hfC_eq⟩ := hs_e.2 hsub
        convert hfC_mem using 1
        apply Finset.map_injective embC
        rw [hfC_eq]
        have hemb_sC : ∀ u : C, embC ⟨u, sC u⟩ = ⟨u.1, s u.1⟩ :=
          fun u ↦ Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
        ext ⟨v, j⟩
        simp only [mem_map, mem_image, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, hEq⟩
          exact ⟨u.1, ⟨u, hu, rfl⟩, (hemb_sC u).symm.trans hEq⟩
        · rintro ⟨w, ⟨u, hu, huv⟩, hEq⟩
          exact ⟨⟨u, sC u⟩, ⟨u, hu, rfl⟩, (hemb_sC u).trans (huv ▸ hEq)⟩
      have hdens : blowUpDensity (induceSubtype H C) (fun u ↦ Fin (aC u)) GC ≤
          blowUpDensity H (fun v ↦ Fin (a v)) G := by
        rw [blowUpDensity_eq_min' hne, le_inf'_iff]
        intro e he
        by_cases heC : (e : Set V) ⊆ C
        · let eC : Finset C := e.attach.image fun x ↦ ⟨x.1, heC x.2⟩
          have heC_map : eC.map ⟨Subtype.val, Subtype.val_injective⟩ = e :=
            map_val_attach_image heC
          have heC_mem : eC ∈ (induceSubtype H C).edges :=
            mem_induceSubtype_edges_iff.mpr (heC_map ▸ he)
          have hdens_eq : edgeDensityAt H (fun v ↦ Fin (a v)) G e =
              edgeDensityAt (induceSubtype H C) (fun u ↦ Fin (aC u)) GC eC := by
            rw [edgeDensityAt_eq, edgeDensityAt_eq]
            have hcard : #(G.edges.filter (·.image Sigma.fst = e)) =
                #(GC.edges.filter (·.image Sigma.fst = eC)) := by
              refine card_bij (fun f hf ↦ ?_) ?_ ?_ ?_
              · have hf' := mem_filter.mp hf
                have hf'' := mem_filter.mp hf'.1
                exact (hf''.2 (by rw [hf'.2]; exact heC)).choose
              · intro f hf
                have hf' := mem_filter.mp hf
                have hf'' := mem_filter.mp hf'.1
                have hspec := (hf''.2 (by rw [hf'.2]; exact heC)).choose_spec
                refine mem_filter.mpr ⟨hspec.1, ?_⟩
                apply Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩
                rw [← image_fst_map_emb embC (fun _ ↦ rfl) _, hspec.2, hf'.2, heC_map]
              · intro f₁ hf₁ f₂ hf₂ hEq
                have h1 := (mem_filter.mp (mem_filter.mp hf₁).1).2
                  (by rw [(mem_filter.mp hf₁).2]; exact heC)
                have h2 := (mem_filter.mp (mem_filter.mp hf₂).1).2
                  (by rw [(mem_filter.mp hf₂).2]; exact heC)
                rw [← h1.choose_spec.2, hEq, h2.choose_spec.2]
              · intro fC hfC
                rcases mem_filter.mp hfC with ⟨hfCG, hfCimg⟩
                have hfC_comp := mem_completeBlowUp_edges_iff.mp (isBlowUp_iff.mp hGC hfCG)
                let f := fC.map embC
                have himg : f.image Sigma.fst = e := by
                  rw [image_fst_map_emb embC (fun _ ↦ rfl) fC, hfCimg, heC_map]
                have hfG : f ∈ G.edges := by
                  refine mem_filter.mpr ⟨mem_completeBlowUp_edges_iff.mpr
                    ⟨by simp [f, hfC_comp.1], by rw [himg, H.edge_card e he], himg ▸ he⟩,
                    fun _ ↦ ⟨fC, hfCG, rfl⟩⟩
                refine ⟨f, mem_filter.mpr ⟨hfG, himg⟩, ?_⟩
                have hex := (mem_filter.mp hfG).2 (by rw [himg]; exact heC)
                exact Finset.map_injective embC hex.choose_spec.2
            have hprod : (∏ v ∈ e, (Fintype.card (Fin (a v)) : ℝ)) =
                ∏ u ∈ eC, (Fintype.card (Fin (aC u)) : ℝ) := by
              rw [← heC_map, Finset.prod_map]
              refine Finset.prod_congr rfl fun u _ ↦ ?_
              simp [a, u.2]
            rw [hcard, hprod]
          rw [hdens_eq]
          exact blowUpDensity_le_edgeDensityAt heC_mem
        · have hed : edgeDensityAt H (fun v ↦ Fin (a v)) G e = 1 := by
            rw [edgeDensityAt_eq]
            have hfilt : G.edges.filter (·.image Sigma.fst = e) =
                (completeBlowUp H (fun v ↦ Fin (a v))).edges.filter
                  (·.image Sigma.fst = e) := by
              ext f; simp only [mem_filter, G]; constructor
              · rintro ⟨⟨hfcomp, _⟩, himg⟩; exact ⟨hfcomp, himg⟩
              · rintro ⟨hfcomp, himg⟩
                exact ⟨⟨hfcomp, fun hsub ↦ False.elim (heC (himg ▸ hsub))⟩, himg⟩
            rw [hfilt, card_completeBlowUp_filter_eq (fun v ↦ Fin (a v)) he]
            have hpos : (0 : ℝ) < ∏ v ∈ e, (Fintype.card (Fin (a v)) : ℝ) :=
              Finset.prod_pos fun v _ ↦ by simpa using ha v
            push_cast; exact div_self hpos.ne'
          rw [hed]; exact blowUpDensity_le_one hGC
      exact hdens.trans (blowUpDensity_le_criticalEdgeDensity hG hfree)
    · rw [criticalEdgeDensity_def, Set.not_nonempty_iff_eq_empty.mp hSC, Real.sSup_empty]
      exact criticalEdgeDensity_nonneg H
  · rw [not_nonempty_iff_eq_empty] at hCE
    rw [criticalEdgeDensity_eq_zero_of_edges_empty hCE]
    exact criticalEdgeDensity_nonneg H

/-- For any `k`-uniform hypergraph `H` (`1 ≤ k`) on a finite nonempty vertex set, the critical edge
density of `H` equals the supremum of the critical edge densities of its connected components. -/
theorem criticalEdgeDensity_eq_sup_components [Fintype V] [Nonempty V] [DecidableEq V]
    (hk : 1 ≤ k) (H : UniformHypergraph k V) :
    criticalEdgeDensity H =
      sSup { d : ℝ | ∃ C ∈ H.toHypergraph.components,
        d = criticalEdgeDensity (induceSubtype H C) } := by
  classical
  by_cases hne : H.edges.Nonempty
  · have hcomp_ne : { d : ℝ | ∃ C ∈ H.toHypergraph.components,
        d = criticalEdgeDensity (induceSubtype H C) }.Nonempty := by
      obtain ⟨v⟩ := ‹Nonempty V›
      exact ⟨_, H.toHypergraph.componentOf v, H.toHypergraph.componentOf_mem_components
        (H.toHypergraph_vertexSet ▸ Set.mem_univ v), rfl⟩
    exact le_antisymm (criticalEdgeDensity_le_sup_components hk H)
      (csSup_le hcomp_ne fun _ ⟨C, _, hCd⟩ ↦
        hCd ▸ criticalEdgeDensity_induceSubtype_le H hne C)
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [criticalEdgeDensity_eq_zero_of_edges_empty hne]
    obtain ⟨v⟩ := ‹Nonempty V›
    have hvC : H.toHypergraph.componentOf v ∈ H.toHypergraph.components :=
      H.toHypergraph.componentOf_mem_components (H.toHypergraph_vertexSet ▸ Set.mem_univ v)
    refine le_antisymm (le_csSup
        ⟨1, by rintro d ⟨C, -, rfl⟩; exact criticalEdgeDensity_le_one _⟩
        ⟨H.toHypergraph.componentOf v, hvC, (criticalEdgeDensity_eq_zero_of_edges_empty (by
          ext e; simp only [mem_induceSubtype_edges_iff, hne, notMem_empty])).symm⟩)
      (csSup_le ⟨_, H.toHypergraph.componentOf v, hvC, rfl⟩ fun _ ⟨C, _, hCd⟩ ↦ by
        rw [hCd, criticalEdgeDensity_eq_zero_of_edges_empty (by
          ext e; simp only [mem_induceSubtype_edges_iff, hne, notMem_empty])])

end Components

/-! ### Proposition `finite:prop`: maximum-degree lower bound -/

section MaxDegreeLowerBound

variable {k : ℕ} {V : Type*}

/-- **Proposition (`finite:prop`)**: for every `k`-uniform hypergraph `H` on a finite nonempty
vertex type `V` with `1 ≤ k` and `H.edges.Nonempty`, `1 - 1 / Δ(H) ≤ d_crit(H)`. -/
theorem criticalEdgeDensity_ge_one_sub_inv_maxDegree [Fintype V] [Nonempty V] [DecidableEq V]
    (H : UniformHypergraph k V) (hk : 1 ≤ k) (hne : H.edges.Nonempty) :
    1 - 1 / (H.maxDegree : ℝ) ≤ criticalEdgeDensity H := by
  have hne' : H.edges.Nonempty := hne; rcases hne' with ⟨e₀, he₀⟩
  rcases card_pos.mp (by rw [H.edge_card e₀ he₀]; omega) with ⟨w, hw⟩
  have hΔ_pos : 0 < H.maxDegree := lt_of_lt_of_le
    (by rw [degree_def]; exact card_pos.mpr ⟨e₀, mem_incEdges_iff.mpr ⟨he₀, hw⟩⟩)
    (H.degree_le_maxDegree w)
  rcases mem_image.mp (maxDegree_def H ▸ max'_mem _ (univ_nonempty.image H.degree)) with
    ⟨v₀, -, hv₀_deg⟩
  let Δ := H.maxDegree; let a : V → ℕ := fun v ↦ if v = v₀ then Δ else 1
  have ha_pos : ∀ v : V, 0 < a v := fun v ↦ by dsimp only [a]; split_ifs <;> omega
  have : ∀ v : V, Nonempty (Fin (a v)) := fun v ↦ ⟨⟨0, ha_pos v⟩⟩
  let enum : H.incEdges v₀ ≃ Fin Δ :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, ← degree_def, hv₀_deg])
  let G : UniformHypergraph k (Σ v, Fin (a v)) :=
    { edges := (completeBlowUp H (fun v ↦ Fin (a v))).edges.filter fun f ↦
        ¬ ∃ (e : H.incEdges v₀) (j : Fin (a v₀)),
          f.image Sigma.fst = e.1 ∧ ⟨v₀, j⟩ ∈ f ∧ (j : ℕ) = (enum e : ℕ)
      edge_card := fun f hf ↦
        (completeBlowUp H (fun v ↦ Fin (a v))).edge_card f (mem_filter.mp hf).1 }
  have hG : IsBlowUp H (fun v ↦ Fin (a v)) G := isBlowUp_iff.mpr (filter_subset _ _)
  have hfree : ¬ HasTransversal H (fun v ↦ Fin (a v)) G := fun htr ↦ by
    rcases (hasTransversal_iff_exists_section hG).mp htr with ⟨s, hs⟩
    let j₀ : Fin Δ := ⟨(s v₀).1, by
      have hlt := (s v₀).2; dsimp only [a] at hlt; split_ifs at hlt <;> [exact hlt; contradiction]⟩
    let e := enum.symm j₀; have he_inc := mem_incEdges_iff.mp e.2
    exact (mem_filter.mp (hs e.1 he_inc.1)).2 ⟨e, s v₀, by ext v; simp [mem_image],
      mem_image_of_mem _ he_inc.2, congrArg Fin.val (enum.apply_symm_apply j₀).symm⟩
  have hdens : ∀ e ∈ H.edges, 1 - 1 / (Δ : ℝ) ≤ edgeDensityAt H (fun v ↦ Fin (a v)) G e := by
    intro e he; rw [edgeDensityAt_eq]
    by_cases hv₀ : v₀ ∈ e
    · have hprod_nat : ∏ v ∈ e, Fintype.card (Fin (a v)) = Δ := by
        simp_rw [Fintype.card_fin]; rw [← mul_prod_erase e a hv₀]
        rw [prod_eq_one fun v hv ↦ by simp [a, (mem_erase.mp hv).1], mul_one]; simp [a]
      let e' : H.incEdges v₀ := ⟨e, mem_incEdges_iff.mpr ⟨he, hv₀⟩⟩
      let j₀ : Fin (a v₀) := ⟨(enum e' : ℕ), by simp [a]⟩
      let C := (completeBlowUp H (fun v ↦ Fin (a v))).edges.filter (·.image Sigma.fst = e)
      let D := G.edges.filter (·.image Sigma.fst = e)
      have hCcard : #C = Δ :=
        (card_completeBlowUp_filter_eq (fun v ↦ Fin (a v)) he).trans hprod_nat
      have hmem_j : ∀ f ∈ C \ D, ⟨v₀, j₀⟩ ∈ f := fun f hf ↦ by
        rcases mem_sdiff.mp hf with ⟨hfC, hfD⟩; rcases mem_filter.mp hfC with ⟨hfcomp, hfimg⟩
        have hfnot : ¬ (¬ ∃ (e'' : H.incEdges v₀) (j : Fin (a v₀)),
            f.image Sigma.fst = e''.1 ∧ ⟨v₀, j⟩ ∈ f ∧ (j : ℕ) = (enum e'' : ℕ)) :=
          fun hok ↦ hfD (mem_filter.mpr ⟨mem_filter.mpr ⟨hfcomp, hok⟩, hfimg⟩)
        push Not at hfnot; rcases hfnot with ⟨e'', j, he''img, hjmem, hjval⟩
        obtain rfl : e'' = e' := Subtype.ext (he''img.symm.trans hfimg)
        exact (Fin.ext hjval : j = j₀) ▸ hjmem
      have hsub_eq : ∀ fA fB : Finset (Σ v, Fin (a v)), fA ∈ C \ D → fB ∈ C \ D → fA ⊆ fB :=
        fun fA fB hfA hfB x hx ↦ by
          have hinjA := injOn_fst_of_mem_completeBlowUp (mem_filter.mp (mem_sdiff.mp hfA).1).1
          have hinjB := injOn_fst_of_mem_completeBlowUp (mem_filter.mp (mem_sdiff.mp hfB).1).1
          have hximg : x.1 ∈ fB.image Sigma.fst := by
            rw [(mem_filter.mp (mem_sdiff.mp hfB).1).2, ← (mem_filter.mp (mem_sdiff.mp hfA).1).2]
            exact mem_image_of_mem Sigma.fst hx
          rcases mem_image.mp hximg with ⟨y, hy, hy1⟩
          by_cases hxv₀ : x.1 = v₀
          · exact ((hinjA hx (hmem_j fA hfA) hxv₀).trans
              (hinjB hy (hmem_j fB hfB) (hy1.trans hxv₀)).symm) ▸ hy
          · rcases x with ⟨vx, ax⟩; rcases y with ⟨vy, ay⟩
            dsimp only at hy1 hxv₀; subst hy1; have ha1 : a vy = 1 := by simp [a, hxv₀]
            exact (Fin.ext (by have h1 : ax.1 < 1 := ha1 ▸ ax.2
                               have h2 : ay.1 < 1 := ha1 ▸ ay.2; omega) : ax = ay) ▸ hy
      have hsdiff : #(C \ D) ≤ 1 := card_le_one.mpr fun f₁ hf₁ f₂ hf₂ ↦
        Subset.antisymm (hsub_eq f₁ f₂ hf₁ hf₂) (hsub_eq f₂ f₁ hf₂ hf₁)
      have hD_real : (Δ : ℝ) - 1 ≤ (#D : ℝ) := by
        have h1 : ((Δ - 1 : ℕ) : ℝ) ≤ (#D : ℝ) := by
          exact_mod_cast (by have hle := card_le_card_sdiff_add_card (s := C) (t := D); omega :
            Δ - 1 ≤ #D)
        rwa [Nat.cast_sub (show 1 ≤ Δ from hΔ_pos), Nat.cast_one] at h1
      have hΔR_ne : (Δ : ℝ) ≠ 0 := by exact_mod_cast hΔ_pos.ne'
      rw [show (∏ v ∈ e, (Fintype.card (Fin (a v)) : ℝ)) = (Δ : ℝ) by exact_mod_cast hprod_nat]
      calc 1 - 1 / (Δ : ℝ) = ((Δ : ℝ) - 1) / (Δ : ℝ) := by field_simp
        _ ≤ (#D : ℝ) / (Δ : ℝ) := div_le_div_of_nonneg_right hD_real (by exact_mod_cast hΔ_pos.le)
    · have hprod_nat : ∏ v ∈ e, Fintype.card (Fin (a v)) = 1 := by
        simp_rw [Fintype.card_fin]
        exact prod_eq_one fun v hv ↦ by simp [a, ne_of_mem_of_not_mem hv hv₀]
      have hfilt_eq : G.edges.filter (·.image Sigma.fst = e) =
          (completeBlowUp H (fun v ↦ Fin (a v))).edges.filter (·.image Sigma.fst = e) := by
        ext f; simp only [mem_filter, G]; constructor
        · rintro ⟨⟨hfcomp, _⟩, hfimg⟩; exact ⟨hfcomp, hfimg⟩
        · rintro ⟨hfcomp, hfimg⟩; exact ⟨⟨hfcomp, fun ⟨e', _, he'img, _, _⟩ ↦
            hv₀ (hfimg ▸ he'img ▸ (mem_incEdges_iff.mp e'.2).2)⟩, hfimg⟩
      have hCcard : #(G.edges.filter (·.image Sigma.fst = e)) = 1 := by
        rw [hfilt_eq, card_completeBlowUp_filter_eq (fun v ↦ Fin (a v)) he, hprod_nat]
      rw [hCcard, show (∏ v ∈ e, (Fintype.card (Fin (a v)) : ℝ)) = 1 by exact_mod_cast hprod_nat,
        Nat.cast_one, div_one]
      have hinv_nn : (0 : ℝ) ≤ 1 / (Δ : ℝ) := by positivity
      linarith
  have hblow : 1 - 1 / (Δ : ℝ) ≤ blowUpDensity H (fun v ↦ Fin (a v)) G := by
    rw [blowUpDensity_eq_min' hne]; exact le_inf' hne _ hdens
  exact hblow.trans (blowUpDensity_le_criticalEdgeDensity hG hfree)

end MaxDegreeLowerBound

end Papers.arxiv_2108_13709
