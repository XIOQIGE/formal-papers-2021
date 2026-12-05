module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Ryba,
   "Kronecker Comultiplication of Stable Characters and Restriction From S_{mn} to S_m x S_n",
   arXiv:2112.01456, https://arxiv.org/abs/2112.01456. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01456.RowPrependRimHook
public import Papers.arxiv_2112_01456.StableCharDiffOps

import PaperLib.Combinatorics.SymmetricFunction.Plethysm
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.MurnaghanNakayama

/-!
# Stable Row-Prepended Basis Transition Matrix $M_{\lambda, \mu}^{(i)}(n)$ (Proposition 5.1)

Formalization of Proposition 5.1 from Section 5
of Christopher Ryba, *Kronecker Comultiplication of Stable Characters and Restriction From $S_{mn}$
to $S_m \times S_n$* (`arXiv:2112.01456`):

- `stableToSchurRowCoeff lam mu i n` ($M_{\lambda, \mu}^{(i)}(n)$) and
  `stableToSchurRowLimit lam mu i` ($M_{\lambda, \mu}^{(i)}$) via
  $\tilde{s}_{\lambda[n]} = \sum_{i, \mu} M_{\lambda, \mu}^{(i)}(n) s_{\mu[n-i]}$, with
  vanishing for $i < 0$, $M_{\lambda, \mu}^{(0)}(n) = \delta_{\lambda, \mu}$ for
  $n \ge 2|\lambda|$, stabilization for $n \ge 2|\lambda| + 3i$, and off-diagonal support
  $\lvert |\mu| - |\lambda| \rvert \le 2i$.

## Source correspondence

- Proposition 5.1 (`kron_comult.tex`, lines 461–480): `stableToSchurRowCoeff`,
  `stableToSchurRowLimit`, `stableCharSymm_prependRowPartition_eq_sum`,
  `stableToSchurRowCoeff_of_neg`, `stableToSchurRowCoeff_zero`,
  `stableToSchurRowCoeff_eq_limit_of_le`, `stableToSchurRowLimit_eq_zero_of_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_01456

open DirectSum Finset MvPolynomial TauCeti TauCeti.SymmetricFunction TensorProduct YoungDiagram

private theorem multiset_pmap_prod_coe {α β : Type*} [CommMonoid β] (l : List α)
    (p : α → Prop) (f : ∀ a, p a → β) (h : ∀ a ∈ (l : Multiset α), p a) :
    (Multiset.pmap f (l : Multiset α) h).prod =
      (l.pmap f fun a ha ↦ h a (Multiset.mem_coe.mpr ha)).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h' : ∀ x ∈ a ::ₘ (t : Multiset α), p x :=
      fun x hx ↦ h x (Multiset.mem_coe.mpr (List.mem_cons.mpr (Multiset.mem_cons.mp hx)))
    change (Multiset.pmap f (a ::ₘ (t : Multiset α)) h').prod = _
    rw [Multiset.pmap_cons, Multiset.prod_cons, List.pmap_cons, List.prod_cons, ih]

private theorem hallInner_of_stableSchur_prependRow_eq_of {n : ℕ} {lam mu : YoungDiagram}
    [DecidableEq YoungDiagram] (hlam : CanPrependRow lam n) (hmu : CanPrependRow mu n) :
    hallInner ℚ (DirectSum.of _ n (stableSchur ℚ (prependRowPartition lam n hlam)))
        (DirectSum.of _ n (stableSchur ℚ (prependRowPartition mu n hmu))) =
      if lam = mu then 1 else 0 := by
  classical
  rw [hallInner_of_same, stableHallInner_stableSchur]
  split_ifs with hp hlam₁ hlam₂
  · rfl
  · have hdrop := congrArg (fun p : n.Partition ↦ dropTopRow (ofPartition p)) hp
    rw [ofPartition_prependRowPartition, ofPartition_prependRowPartition,
      dropTopRow_prependRow, dropTopRow_prependRow] at hdrop
    exact absurd hdrop hlam₁
  · subst hlam₂; exact absurd rfl hp
  · rfl

private def prependRowPartitionEmb (d m : ℕ) (hd : 2 * d ≤ m) : d.Partition ↪ m.Partition where
  toFun p := prependRowPartition (ofPartition p) m
    (canPrependRow_of_two_mul_le (by rw [card_ofPartition]; exact hd))
  inj' p₁ p₂ heq := by
    have h1 := congrArg (fun q : m.Partition ↦ dropTopRow (ofPartition q)) heq
    rw [ofPartition_prependRowPartition, ofPartition_prependRowPartition,
      dropTopRow_prependRow, dropTopRow_prependRow] at h1
    exact YoungDiagram.ofPartition_injective h1

private theorem ofPartition_prependRowPartitionEmb {d m : ℕ} (hd : 2 * d ≤ m) (p : d.Partition) :
    ofPartition (prependRowPartitionEmb d m hd p) = prependRow (ofPartition p) m
      (canPrependRow_of_two_mul_le (by rw [card_ofPartition]; exact hd)) :=
  ofPartition_prependRowPartition _ _ _

private theorem rowLen_zero_prependRowPartitionEmb {d m : ℕ} (hd : 2 * d ≤ m) (p : d.Partition) :
    (ofPartition (prependRowPartitionEmb d m hd p)).rowLen 0 = m - d := by
  rw [ofPartition_prependRowPartitionEmb, rowLen_zero_prependRow, card_ofPartition]

private theorem dropTopRow_prependRowPartitionEmb {d m : ℕ} (hd : 2 * d ≤ m) (p : d.Partition) :
    dropTopRow (ofPartition (prependRowPartitionEmb d m hd p)) = ofPartition p := by
  rw [ofPartition_prependRowPartitionEmb, dropTopRow_prependRow]

/-! ### 1. Differential operator action on row-prepended Schur functions -/

section DiffOpPrependRow

private theorem psumDerivOp_of_stableSchur_prependRow_diagram {n r : ℕ} (hr : 0 < r)
    (lam : YoungDiagram) (hn : 2 * lam.card + r ≤ n) :
    psumDerivOp (⟨r, hr⟩ : ℕ+)
        (DirectSum.of _ n (stableSchur ℚ (prependRowPartition lam n
          (canPrependRow_of_two_mul_le (by omega))))) =
      (r : ℚ)⁻¹ • DirectSum.of _ (n - r)
        (stableSchur ℚ (prependRowPartition lam (n - r)
          (canPrependRow_of_two_mul_le (by omega)))) +
      ∑ γ ∈ diagramsOfCardLE lam.card,
        @dite _ (r ≤ lam.card ∧ γ.card = lam.card - r ∧ lam.IsRimHook γ)
          (Classical.propDecidable _)
          (fun _ ↦ ((r : ℚ)⁻¹ * (-1 : ℚ) ^ lam.rimHookHeight γ) •
            DirectSum.of _ (n - r)
              (stableSchur ℚ (prependRowPartition γ (n - r)
                (canPrependRow_of_two_mul_le (by omega)))))
          (fun _ ↦ 0) := by
  classical
  let hlam : CanPrependRow lam n := canPrependRow_of_two_mul_le (by omega)
  let hlam' : CanPrependRow lam (n - r) := canPrependRow_of_two_mul_le (by omega)
  let topPart : (n - r).Partition := prependRowPartition lam (n - r) hlam'
  rw [psumDerivOp_def (⟨r, hr⟩ : ℕ+), LinearMap.smul_apply,
    psumAdjOp_of_stableSchur (R := ℚ) (⟨r, hr⟩ : ℕ+)
      (by simp only [PNat.mk_coe]; omega) (prependRowPartition lam n hlam),
    Finset.smul_sum]
  set S_all : Finset (n - r).Partition :=
    Finset.univ.filter fun τ : (n - r).Partition ↦
      (ofPartition (prependRowPartition lam n hlam)).IsRimHook (ofPartition τ)
  have htop_pair : (prependRow lam n hlam).IsRimHook (ofPartition topPart) ∧
      (prependRow lam n hlam).rimHookRows (ofPartition topPart) = {0} ∧
      (prependRow lam n hlam).rimHookHeight (ofPartition topPart) = 0 := by
    refine isRimHook_of_dropTopRow_eq ?_ ?_
    · rw [ofPartition_prependRowPartition, dropTopRow_prependRow, dropTopRow_prependRow]
    · rw [ofPartition_prependRowPartition, rowLen_zero_prependRow, rowLen_zero_prependRow]; omega
  have htop_mem : topPart ∈ S_all := by
    rw [Finset.mem_filter, ofPartition_prependRowPartition]; exact ⟨Finset.mem_univ _, htop_pair.1⟩
  have htop_ht : (ofPartition (prependRowPartition lam n hlam)).rimHookHeight
      (ofPartition topPart) = 0 := by
    rw [ofPartition_prependRowPartition]; exact htop_pair.2.2
  change ∑ τ ∈ S_all,
      (r : ℚ)⁻¹ • (-1 : ℚ) ^ (ofPartition (prependRowPartition lam n hlam)).rimHookHeight
          (ofPartition τ) •
        DirectSum.of (fun i ↦ stableSymmetricSubmodule ℚ i) (n - r) (stableSchur ℚ τ) = _
  rw [← Finset.add_sum_erase S_all _ htop_mem, htop_ht, pow_zero, one_smul]
  congr 1
  by_cases hrd : r ≤ lam.card
  · let emb := prependRowPartitionEmb (lam.card - r) (n - r) (by omega)
    have hrim_emb : ∀ mu : (lam.card - r).Partition, lam.IsRimHook (ofPartition mu) →
        (prependRow lam n hlam).rowLen 0 = (ofPartition (emb mu)).rowLen 0 ∧
        (prependRow lam n hlam).IsRimHook (ofPartition (emb mu)) := by
      intro mu hmu
      have hrow0 : (prependRow lam n hlam).rowLen 0 = (ofPartition (emb mu)).rowLen 0 := by
        rw [rowLen_zero_prependRow, rowLen_zero_prependRowPartitionEmb]; omega
      refine ⟨hrow0, (isRimHook_iff_dropTopRow_of_rowLen_zero_eq hrow0.symm).mpr ?_⟩
      rwa [dropTopRow_prependRow, dropTopRow_prependRowPartitionEmb]
    have hmap : (Finset.univ.filter fun mu : (lam.card - r).Partition ↦
        lam.IsRimHook (ofPartition mu)).map emb = S_all.erase topPart := by
      ext τ; rw [Finset.mem_map, Finset.mem_erase, Finset.mem_filter]; constructor
      · rintro ⟨mu, hmu_mem, rfl⟩
        have hrim := (hrim_emb mu (Finset.mem_filter.mp hmu_mem).2).2
        refine ⟨fun heq_top ↦ ?_, Finset.mem_univ _, by rwa [ofPartition_prependRowPartition]⟩
        have hdrop := congrArg (fun ν : (n - r).Partition ↦ dropTopRow (ofPartition ν)) heq_top
        rw [dropTopRow_prependRowPartitionEmb, ofPartition_prependRowPartition,
          dropTopRow_prependRow] at hdrop
        have hcard := congrArg YoungDiagram.card hdrop; rw [card_ofPartition] at hcard; omega
      · rintro ⟨hne_top, _, hrim⟩; rw [ofPartition_prependRowPartition] at hrim
        rcases (isRimHook_prependRow_iff_of_two_mul hr (by omega)
          (by rw [card_ofPartition]; omega) hlam hlam').mp hrim with
            ⟨_, hτ_eq, _⟩ | ⟨_, diag, ⟨_, hcard_diag, hrim_diag, hτ_eq, _⟩, _⟩
        · exact absurd (YoungDiagram.ofPartition_injective
            (hτ_eq.trans (ofPartition_prependRowPartition lam (n - r) hlam').symm)) hne_top
        · refine ⟨diag.toPartition (by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            YoungDiagram.ofPartition_injective ?_⟩
          · rwa [YoungDiagram.ofPartition_toPartition]
          · rw [ofPartition_prependRowPartitionEmb, hτ_eq]
            congr 1; exact YoungDiagram.ofPartition_toPartition _
    let embDiag : (lam.card - r).Partition ↪ YoungDiagram :=
      ⟨ofPartition, YoungDiagram.ofPartition_injective⟩
    have hmapDiag : (Finset.univ.filter fun mu : (lam.card - r).Partition ↦
        lam.IsRimHook (ofPartition mu)).map embDiag = (diagramsOfCardLE lam.card).filter
          (fun γ ↦ r ≤ lam.card ∧ γ.card = lam.card - r ∧ lam.IsRimHook γ) := by
      ext γ; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_diagramsOfCardLE, embDiag, Function.Embedding.coeFn_mk]; constructor
      · rintro ⟨mu, hmu, rfl⟩; rw [card_ofPartition]; exact ⟨by omega, hrd, rfl, hmu⟩
      · rintro ⟨_, _, hcard_γ, hrim_γ⟩; exact ⟨γ.toPartition hcard_γ,
          by rwa [YoungDiagram.ofPartition_toPartition],
          YoungDiagram.ofPartition_toPartition hcard_γ⟩
    rw [← hmap, Finset.sum_map,
      ← Finset.sum_subset (Finset.filter_subset _ (diagramsOfCardLE lam.card))
        (fun γ hγ hnot ↦ dite_eq_right fun hx ↦ hnot (Finset.mem_filter.mpr ⟨hγ, hx⟩)),
      ← hmapDiag, Finset.sum_map]
    refine Finset.sum_congr rfl fun mu hmu ↦ ?_
    have hmu' := (Finset.mem_filter.mp hmu).2
    rw [dite_eq_left ⟨hrd, card_ofPartition mu, hmu'⟩, smul_smul]
    obtain ⟨hrow0, hrim⟩ := hrim_emb mu hmu'
    have hht : (ofPartition (prependRowPartition lam n hlam)).rimHookHeight
        (ofPartition (emb mu)) = lam.rimHookHeight (ofPartition mu) := by
      rw [ofPartition_prependRowPartition]
      have h1 := rimHookHeight_eq_dropTopRow_of_rowLen_zero_eq hrim hrow0.symm
      rwa [dropTopRow_prependRow, dropTopRow_prependRowPartitionEmb] at h1
    rw [hht]; rfl
  · have hemp : S_all.erase topPart = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro τ hτ
      rw [Finset.mem_erase, Finset.mem_filter, ofPartition_prependRowPartition] at hτ
      rcases (isRimHook_prependRow_iff_of_two_mul hr (by omega)
        (by rw [card_ofPartition]; omega) hlam hlam').mp hτ.2.2 with
          ⟨_, hτ_eq, _⟩ | ⟨_, _, ⟨_, hcard_diag, _, _, _⟩, _⟩
      · exact hτ.1 (YoungDiagram.ofPartition_injective
          (hτ_eq.trans (ofPartition_prependRowPartition lam (n - r) hlam').symm))
      · omega
    rw [hemp, Finset.sum_empty]; symm
    exact Finset.sum_eq_zero fun γ _ ↦ dite_eq_right (fun h ↦ hrd h.1)

private theorem exists_coeff_list_psumDerivOp_prependRow (w : List ℕ) (hw : ∀ r ∈ w, 0 < r)
    (lam : YoungDiagram) :
    ∃ c : YoungDiagram → ℚ,
      (∀ δ, c δ ≠ 0 → δ.card ≤ lam.card ∧ lam.card ≤ δ.card + w.sum) ∧
      ∀ (n : ℕ) (hn : 2 * lam.card + w.sum ≤ n),
        (w.pmap (fun r hr ↦ psumDerivOp (⟨r, hr⟩ : ℕ+)) hw).prod
            (DirectSum.of _ n (stableSchur ℚ (prependRowPartition lam n
              (canPrependRow_of_two_mul_le (by omega))))) =
          ∑ δ ∈ diagramsOfCardLE lam.card,
            if hδ : δ.card ≤ lam.card then
              c δ • DirectSum.of _ (n - w.sum)
                (stableSchur ℚ (prependRowPartition δ (n - w.sum)
                  (canPrependRow_of_two_mul_le (by omega))))
            else 0 := by
  classical
  induction w with
  | nil =>
    refine ⟨fun δ ↦ if δ = lam then 1 else 0, fun δ hδ ↦ ?_, fun n hn ↦ ?_⟩
    · dsimp only at hδ
      split_ifs at hδ with heq
      · subst heq; exact ⟨le_rfl, le_rfl⟩
      · exact absurd rfl hδ
    · simp only [List.pmap_nil, List.prod_nil, one_apply_eq_self]
      rw [Finset.sum_eq_single lam]
      · rw [dite_eq_left le_rfl, ite_eq_left rfl, one_smul]; congr 1
      · intro δ _ hne; by_cases h : δ = lam
        · exact absurd h hne
        · rw [ite_eq_right h]; split_ifs <;> simp
      · intro hnot; exact absurd (mem_diagramsOfCardLE.mpr le_rfl) hnot
  | cons r t ih =>
    have hr : 0 < r := hw r List.mem_cons_self
    obtain ⟨c_t, hsupp_t, heq_t⟩ := ih (fun k hk ↦ hw k (List.mem_cons_of_mem r hk))
    let c : YoungDiagram → ℚ := fun γ ↦
      (r : ℚ)⁻¹ * c_t γ + ∑ δ ∈ diagramsOfCardLE lam.card,
        if _ : r ≤ δ.card ∧ γ.card = δ.card - r ∧ δ.IsRimHook γ then
          c_t δ * ((r : ℚ)⁻¹ * (-1 : ℚ) ^ δ.rimHookHeight γ)
        else 0
    refine ⟨c, fun γ hγ ↦ ?_, fun n hn ↦ ?_⟩
    · dsimp only [c] at hγ
      have hsum_cons : (r :: t).sum = r + t.sum := List.sum_cons
      by_cases h1 : (r : ℚ)⁻¹ * c_t γ ≠ 0
      · obtain ⟨h1', h2'⟩ := hsupp_t γ (right_ne_zero_of_mul h1); exact ⟨h1', by omega⟩
      · rw [not_ne_iff.mp h1, zero_add] at hγ
        obtain ⟨δ, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
        split_ifs at hterm with hcond
        · obtain ⟨h1', h2'⟩ := hsupp_t δ (left_ne_zero_of_mul hterm); exact ⟨by omega, by omega⟩
        · exact absurd rfl hterm
    · simp only [List.pmap_cons, List.prod_cons, mul_apply_eq_comp] at hn ⊢
      have hsum_cons : (r :: t).sum = r + t.sum := List.sum_cons
      rw [heq_t n (by omega), map_sum]
      trans (∑ δ ∈ diagramsOfCardLE lam.card,
          (if hδ : δ.card ≤ lam.card then
            ((r : ℚ)⁻¹ * c_t δ) • DirectSum.of _ (n - (r :: t).sum)
              (stableSchur ℚ (prependRowPartition δ (n - (r :: t).sum)
                (canPrependRow_of_two_mul_le (by omega))))
          else 0) +
        ∑ δ ∈ diagramsOfCardLE lam.card, ∑ γ ∈ diagramsOfCardLE lam.card,
          if hγ : γ.card ≤ lam.card then
            if hcond : r ≤ δ.card ∧ γ.card = δ.card - r ∧ δ.IsRimHook γ then
              (c_t δ * ((r : ℚ)⁻¹ * (-1 : ℚ) ^ δ.rimHookHeight γ)) •
                DirectSum.of _ (n - (r :: t).sum)
                  (stableSchur ℚ (prependRowPartition γ (n - (r :: t).sum)
                    (canPrependRow_of_two_mul_le (by omega))))
            else 0
          else 0)
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun δ hδ_mem ↦ ?_
        have hδ : δ.card ≤ lam.card := mem_diagramsOfCardLE.mp hδ_mem
        rw [dite_eq_left hδ, dite_eq_left hδ, map_smul,
          psumDerivOp_of_stableSchur_prependRow_diagram hr δ (by omega),
          smul_add, smul_smul, Finset.smul_sum]
        have hsub : n - t.sum - r = n - (r :: t).sum := by omega
        congr 1
        · rw [mul_comm]; generalize_proofs hp1 hp2; revert hp1 hp2; rw [hsub]; intro _ _; rfl
        · rw [← Finset.sum_subset (s₁ := diagramsOfCardLE δ.card) (s₂ := diagramsOfCardLE lam.card)
            (fun γ hγ ↦ mem_diagramsOfCardLE.mpr ((mem_diagramsOfCardLE.mp hγ).trans hδ))]
          · refine Finset.sum_congr rfl fun γ hγ_mem ↦ ?_
            have hγ_le : γ.card ≤ lam.card := (mem_diagramsOfCardLE.mp hγ_mem).trans hδ
            rw [dite_eq_left hγ_le]
            split_ifs with hcond
            · rw [smul_smul]; generalize_proofs hp1 hp2; revert hp1 hp2; rw [hsub]; intro _ _; rfl
            · rw [smul_zero]
          · intro γ _ hnot
            by_cases hγ : γ.card ≤ lam.card
            · rw [dite_eq_left hγ,
                dite_eq_right (fun hcond ↦ hnot (mem_diagramsOfCardLE.mpr (by omega)))]
            · rw [dite_eq_right hγ]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun γ hγ_mem ↦ ?_
      have hγ : γ.card ≤ lam.card := mem_diagramsOfCardLE.mp hγ_mem
      rw [dite_eq_left hγ, dite_eq_left hγ]
      dsimp only [c]
      rw [add_smul, Finset.sum_smul]
      congr 1
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      rw [dite_eq_left hγ]
      by_cases hcond : r ≤ δ.card ∧ γ.card = δ.card - r ∧ δ.IsRimHook γ
      · rw [dite_eq_left hcond, dite_eq_left hcond]
      · rw [dite_eq_right hcond, dite_eq_right hcond, zero_smul]

private theorem exists_coeff_psumPartDerivOp_prependRow (β lam : YoungDiagram) :
    ∃ c : YoungDiagram → ℚ,
      (∀ δ, c δ ≠ 0 → δ.card ≤ lam.card ∧ lam.card ≤ δ.card + β.card) ∧
      ∀ (n : ℕ) (hn : 2 * lam.card + β.card ≤ n),
        psumPartDerivOp β
            (DirectSum.of _ n (stableSchur ℚ (prependRowPartition lam n
              (canPrependRow_of_two_mul_le (by omega))))) =
          ∑ δ ∈ diagramsOfCardLE lam.card,
            if hδ : δ.card ≤ lam.card then
              c δ • DirectSum.of _ (n - β.card)
                (stableSchur ℚ (prependRowPartition δ (n - β.card)
                  (canPrependRow_of_two_mul_le (by omega))))
            else 0 := by
  obtain ⟨c, hsupp, heq⟩ := exists_coeff_list_psumDerivOp_prependRow β.rowLens
    (fun r hr ↦ β.pos_of_mem_rowLens r hr) lam
  have hs : β.rowLens.sum = β.card := YoungDiagram.sum_rowLens_eq_card β
  refine ⟨c, fun δ hδ ↦ by obtain ⟨h1, h2⟩ := hsupp δ hδ; exact ⟨h1, by omega⟩, fun n hn ↦ ?_⟩
  rw [psumPartDerivOp_def, heq n (by omega)]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  split_ifs with hδ
  · generalize_proofs hp1 hp2; revert hp1 hp2; rw [hs]; intro _ _; rfl
  · rfl

private theorem psumMulOp_of_stableSchur_prependRow {a m : ℕ} (ha : 0 < a)
    (δ : YoungDiagram) (hm : 2 * δ.card + a ≤ m) :
    (DirectSum.of _ a (stablePsum ℚ ha.ne') : SymmetricFunction ℚ) *
        DirectSum.of _ m (stableSchur ℚ (prependRowPartition δ m
          (canPrependRow_of_two_mul_le (by omega)))) =
      DirectSum.of _ (m + a)
        (stableSchur ℚ (prependRowPartition δ (m + a)
          (canPrependRow_of_two_mul_le (by omega)))) +
      ∑ η ∈ diagramsOfCardLE (δ.card + a),
        @dite _ (η.card = δ.card + a ∧ η.IsRimHook δ) (Classical.propDecidable _)
          (fun _ ↦ ((-1 : ℚ) ^ η.rimHookHeight δ) •
            DirectSum.of _ (m + a)
              (stableSchur ℚ (prependRowPartition η (m + a)
                (canPrependRow_of_two_mul_le (by omega)))))
          (fun _ ↦ 0) := by
  classical
  let hδ : CanPrependRow δ m := canPrependRow_of_two_mul_le (by omega)
  let topPart : (m + a).Partition := prependRowPartition δ (m + a)
    (canPrependRow_of_two_mul_le (by omega))
  rw [stablePsum_mul_stableSchur (R := ℚ) ha (prependRowPartition δ m hδ)]
  set S_all : Finset (m + a).Partition :=
    Finset.univ.filter fun τ : (m + a).Partition ↦
      (ofPartition τ).IsRimHook (ofPartition (prependRowPartition δ m hδ))
  have htop_pair : (ofPartition topPart).IsRimHook (prependRow δ m hδ) ∧
      (ofPartition topPart).rimHookRows (prependRow δ m hδ) = {0} ∧
      (ofPartition topPart).rimHookHeight (prependRow δ m hδ) = 0 := by
    refine isRimHook_of_dropTopRow_eq ?_ ?_
    · rw [ofPartition_prependRowPartition, dropTopRow_prependRow, dropTopRow_prependRow]
    · rw [ofPartition_prependRowPartition, rowLen_zero_prependRow, rowLen_zero_prependRow]; omega
  have htop_mem : topPart ∈ S_all := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa [ofPartition_prependRowPartition] using htop_pair.1⟩
  have htop_ht : (ofPartition topPart).rimHookHeight
      (ofPartition (prependRowPartition δ m hδ)) = 0 := by
    rw [ofPartition_prependRowPartition δ m hδ]; exact htop_pair.2.2
  change ∑ τ ∈ S_all, _ = _
  rw [← Finset.add_sum_erase S_all _ htop_mem, htop_ht, pow_zero, one_smul]
  congr 1
  let emb := prependRowPartitionEmb (δ.card + a) (m + a) (by omega)
  have hrim_emb : ∀ η : (δ.card + a).Partition, (ofPartition η).IsRimHook δ →
      (ofPartition (emb η)).rowLen 0 = (prependRow δ m hδ).rowLen 0 ∧
      (ofPartition (emb η)).IsRimHook (prependRow δ m hδ) := by
    intro η hη
    have hrow0 : (ofPartition (emb η)).rowLen 0 = (prependRow δ m hδ).rowLen 0 := by
      rw [rowLen_zero_prependRowPartitionEmb, rowLen_zero_prependRow]; omega
    refine ⟨hrow0, (isRimHook_iff_dropTopRow_of_rowLen_zero_eq hrow0.symm).mpr ?_⟩
    rwa [dropTopRow_prependRowPartitionEmb, dropTopRow_prependRow]
  have hmap : (Finset.univ.filter fun η : (δ.card + a).Partition ↦
      (ofPartition η).IsRimHook δ).map emb = S_all.erase topPart := by
    ext τ
    rw [Finset.mem_map, Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨η, hη_mem, rfl⟩
      have hrim := (hrim_emb η (Finset.mem_filter.mp hη_mem).2).2
      refine ⟨fun heq_top ↦ ?_, Finset.mem_univ _, by rwa [ofPartition_prependRowPartition]⟩
      have hdrop := congrArg (fun ν : (m + a).Partition ↦ dropTopRow (ofPartition ν)) heq_top
      rw [dropTopRow_prependRowPartitionEmb, ofPartition_prependRowPartition,
        dropTopRow_prependRow] at hdrop
      have hcard := congrArg YoungDiagram.card hdrop
      rw [card_ofPartition] at hcard; omega
    · rintro ⟨hne_top, _, hrim⟩
      rw [ofPartition_prependRowPartition] at hrim
      rcases (isRimHook_right_prependRow_iff_of_two_mul ha hm (card_ofPartition τ) hδ).mp
        hrim with ⟨_, hτ_eq, _⟩ | ⟨_, diag, ⟨_, hcard_diag, hrim_diag, hτ_eq, _⟩, _⟩
      · exact absurd (YoungDiagram.ofPartition_injective
          (hτ_eq.trans (ofPartition_prependRowPartition δ (m + a) _).symm)) hne_top
      · refine ⟨diag.toPartition hcard_diag, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          YoungDiagram.ofPartition_injective ?_⟩
        · rwa [YoungDiagram.ofPartition_toPartition]
        · rw [ofPartition_prependRowPartitionEmb, hτ_eq]
          have hdiag_eq : ofPartition (diag.toPartition hcard_diag) = diag :=
            YoungDiagram.ofPartition_toPartition hcard_diag
          generalize_proofs hp1; revert hp1; rw [hdiag_eq]; intro _; rfl
  let embDiag : (δ.card + a).Partition ↪ YoungDiagram :=
    ⟨ofPartition, YoungDiagram.ofPartition_injective⟩
  have hmapDiag : (Finset.univ.filter fun η : (δ.card + a).Partition ↦
      (ofPartition η).IsRimHook δ).map embDiag =
      (diagramsOfCardLE (δ.card + a)).filter (fun η ↦ η.card = δ.card + a ∧ η.IsRimHook δ) := by
    ext η
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, mem_diagramsOfCardLE,
      embDiag, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨p, hp, rfl⟩; rw [card_ofPartition]; exact ⟨le_rfl, rfl, hp⟩
    · rintro ⟨_, hcard_η, hrim_η⟩
      exact ⟨η.toPartition hcard_η, by rwa [YoungDiagram.ofPartition_toPartition],
        YoungDiagram.ofPartition_toPartition hcard_η⟩
  rw [← hmap, Finset.sum_map,
    ← Finset.sum_subset (Finset.filter_subset _ (diagramsOfCardLE (δ.card + a)))
      (fun η hη hnot ↦ dite_eq_right fun hx ↦ hnot (Finset.mem_filter.mpr ⟨hη, hx⟩)),
    ← hmapDiag, Finset.sum_map]
  refine Finset.sum_congr rfl fun η hη ↦ ?_
  have hη' := (Finset.mem_filter.mp hη).2
  rw [dite_eq_left ⟨card_ofPartition η, hη'⟩]
  obtain ⟨hrow0, hrim⟩ := hrim_emb η hη'
  have hht : (ofPartition (emb η)).rimHookHeight
      (ofPartition (prependRowPartition δ m hδ)) = (ofPartition η).rimHookHeight δ := by
    rw [ofPartition_prependRowPartition]
    have h1 := rimHookHeight_eq_dropTopRow_of_rowLen_zero_eq hrim hrow0.symm
    rwa [dropTopRow_prependRowPartitionEmb, dropTopRow_prependRow] at h1
  rw [hht]; rfl

private theorem exists_coeff_list_psumMulOp_prependRow (w : List ℕ) (hw : ∀ a ∈ w, 0 < a)
    (δ : YoungDiagram) :
    ∃ d : YoungDiagram → ℚ,
      (∀ mu, d mu ≠ 0 → δ.card ≤ mu.card ∧ mu.card ≤ δ.card + w.sum) ∧
      ∀ (m : ℕ) (hm : 2 * δ.card + w.sum ≤ m),
        ((w.pmap (fun a ha ↦ (DirectSum.of _ a (stablePsum ℚ ha.ne') : SymmetricFunction ℚ))
            hw).prod) *
            DirectSum.of _ m (stableSchur ℚ (prependRowPartition δ m
              (canPrependRow_of_two_mul_le (by omega)))) =
          ∑ mu ∈ diagramsOfCardLE (δ.card + w.sum),
            if hmu : mu.card ≤ δ.card + w.sum then
              d mu • DirectSum.of _ (m + w.sum)
                (stableSchur ℚ (prependRowPartition mu (m + w.sum)
                  (canPrependRow_of_two_mul_le (by omega))))
            else 0 := by
  classical
  induction w with
  | nil =>
    refine ⟨fun mu ↦ if mu = δ then 1 else 0, fun mu hmu ↦ ?_, fun m hm ↦ ?_⟩
    · dsimp only at hmu
      split_ifs at hmu with heq
      · subst heq; exact ⟨le_rfl, le_rfl⟩
      · exact absurd rfl hmu
    · simp only [List.pmap_nil, List.prod_nil, one_mul]
      rw [Finset.sum_eq_single δ]
      · rw [dite_eq_left (by simp), ite_eq_left rfl, one_smul]
        simp only [List.sum_nil, Nat.add_zero]; rfl
      · intro mu _ hne; by_cases h : mu = δ
        · exact absurd h hne
        · rw [ite_eq_right h]; split_ifs <;> simp
      · intro hnot; exact absurd (mem_diagramsOfCardLE.mpr (by simp)) hnot
  | cons a t ih =>
    have ha : 0 < a := hw a List.mem_cons_self
    obtain ⟨d_t, hsupp_t, heq_t⟩ := ih (fun k hk ↦ hw k (List.mem_cons_of_mem a hk))
    let d : YoungDiagram → ℚ := fun mu ↦
      d_t mu + ∑ η ∈ diagramsOfCardLE (δ.card + t.sum),
        if _ : mu.card = η.card + a ∧ mu.IsRimHook η then
          d_t η * (-1 : ℚ) ^ mu.rimHookHeight η
        else 0
    refine ⟨d, fun mu hmu ↦ ?_, fun m hm ↦ ?_⟩
    · dsimp only [d] at hmu
      have hsum_cons : (a :: t).sum = a + t.sum := List.sum_cons
      by_cases h1 : d_t mu ≠ 0
      · obtain ⟨h1', h2'⟩ := hsupp_t mu h1; exact ⟨h1', by omega⟩
      · rw [not_ne_iff.mp h1, zero_add] at hmu
        obtain ⟨η, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmu
        split_ifs at hterm with hcond
        · obtain ⟨h1', h2'⟩ := hsupp_t η (left_ne_zero_of_mul hterm); exact ⟨by omega, by omega⟩
        · exact absurd rfl hterm
    · simp only [List.pmap_cons, List.prod_cons, mul_assoc] at hm ⊢
      have hsum_cons : (a :: t).sum = a + t.sum := List.sum_cons
      rw [heq_t m (by omega), Finset.mul_sum]
      trans (∑ η ∈ diagramsOfCardLE (δ.card + (a :: t).sum),
          (if hη : η.card ≤ δ.card + (a :: t).sum then
            d_t η • DirectSum.of _ (m + (a :: t).sum)
              (stableSchur ℚ (prependRowPartition η (m + (a :: t).sum)
                (canPrependRow_of_two_mul_le (by omega))))
          else 0) +
        ∑ η ∈ diagramsOfCardLE (δ.card + t.sum),
          ∑ mu ∈ diagramsOfCardLE (δ.card + (a :: t).sum),
            if hmu : mu.card ≤ δ.card + (a :: t).sum then
              if hcond : mu.card = η.card + a ∧ mu.IsRimHook η then
                (d_t η * (-1 : ℚ) ^ mu.rimHookHeight η) •
                  DirectSum.of _ (m + (a :: t).sum)
                    (stableSchur ℚ (prependRowPartition mu (m + (a :: t).sum)
                      (canPrependRow_of_two_mul_le (by omega))))
              else 0
            else 0)
      · rw [← Finset.sum_subset (s₁ := diagramsOfCardLE (δ.card + t.sum))
          (s₂ := diagramsOfCardLE (δ.card + (a :: t).sum))
          (fun η hη ↦ mem_diagramsOfCardLE.mpr (by have := mem_diagramsOfCardLE.mp hη; omega))]
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun η hη_mem ↦ ?_
          have hη : η.card ≤ δ.card + t.sum := mem_diagramsOfCardLE.mp hη_mem
          rw [dite_eq_left hη, dite_eq_left (show η.card ≤ δ.card + (a :: t).sum by omega),
            mul_smul_comm, psumMulOp_of_stableSchur_prependRow ha η (by omega),
            smul_add, Finset.smul_sum]
          have hadd : m + t.sum + a = m + (a :: t).sum := by omega
          congr 1
          · congr 1; generalize_proofs hp1 hp2; revert hp1 hp2; rw [hadd]; intro _ _; rfl
          · rw [← Finset.sum_subset (s₁ := diagramsOfCardLE (η.card + a))
              (s₂ := diagramsOfCardLE (δ.card + (a :: t).sum))
              (fun mu hmu ↦ mem_diagramsOfCardLE.mpr
                (by have := mem_diagramsOfCardLE.mp hmu; omega))]
            · refine Finset.sum_congr rfl fun mu hmu_mem ↦ ?_
              have hmu_card := mem_diagramsOfCardLE.mp hmu_mem
              rw [dite_eq_left (show mu.card ≤ δ.card + (a :: t).sum by omega)]
              split_ifs with hcond
              · rw [smul_smul]; generalize_proofs hp1 hp2; revert hp1 hp2; rw [hadd]; intro _ _; rfl
              · rw [smul_zero]
            · intro mu hmu_mem hnot
              have hmu_card := mem_diagramsOfCardLE.mp hmu_mem
              by_cases hmu : mu.card ≤ δ.card + (a :: t).sum
              · rw [dite_eq_left hmu,
                  dite_eq_right (fun hcond ↦ hnot (mem_diagramsOfCardLE.mpr (by omega)))]
              · rw [dite_eq_right hmu]
        · intro η hη_mem hnot
          rw [dite_eq_left (mem_diagramsOfCardLE.mp hη_mem)]
          have hdt0 : d_t η = 0 := by
            by_contra hne; exact hnot (mem_diagramsOfCardLE.mpr (hsupp_t η hne).2)
          rw [hdt0, zero_smul]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun mu hmu_mem ↦ ?_
      have hmu : mu.card ≤ δ.card + (a :: t).sum := mem_diagramsOfCardLE.mp hmu_mem
      rw [dite_eq_left hmu, dite_eq_left hmu]
      dsimp only [d]
      rw [add_smul, Finset.sum_smul]
      congr 1
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [dite_eq_left hmu]
      by_cases hcond : mu.card = η.card + a ∧ mu.IsRimHook η
      · rw [dite_eq_left hcond, dite_eq_left hcond]
      · rw [dite_eq_right hcond, dite_eq_right hcond, zero_smul]

private theorem exists_coeff_psumPartMulOp_prependRow (α δ : YoungDiagram) :
    ∃ d : YoungDiagram → ℚ,
      (∀ mu, d mu ≠ 0 → δ.card ≤ mu.card ∧ mu.card ≤ δ.card + α.card) ∧
      ∀ (m : ℕ) (hm : 2 * δ.card + α.card ≤ m),
        psumPartMulOp ℚ α
            (DirectSum.of _ m (stableSchur ℚ (prependRowPartition δ m
              (canPrependRow_of_two_mul_le (by omega))))) =
          ∑ mu ∈ diagramsOfCardLE (δ.card + α.card),
            if hmu : mu.card ≤ δ.card + α.card then
              d mu • DirectSum.of _ (m + α.card)
                (stableSchur ℚ (prependRowPartition mu (m + α.card)
                  (canPrependRow_of_two_mul_le (by omega))))
            else 0 := by
  obtain ⟨d, hsupp, heq⟩ := exists_coeff_list_psumMulOp_prependRow α.rowLens
    (fun a ha ↦ α.pos_of_mem_rowLens a ha) δ
  have hs : α.rowLens.sum = α.card := YoungDiagram.sum_rowLens_eq_card α
  refine ⟨d, fun mu hmu ↦ by obtain ⟨h1, h2⟩ := hsupp mu hmu; exact ⟨h1, by omega⟩, fun m hm ↦ ?_⟩
  rw [psumPartMulOp_apply, of_stablePsumPart_bases]
  simp only [shapePartition_parts, multiset_pmap_prod_coe]
  rw [heq m (by omega)]
  refine Finset.sum_congr (by rw [hs]) fun mu _ ↦ ?_
  by_cases hmu : mu.card ≤ δ.card + α.card
  · have hmu' : mu.card ≤ δ.card + α.rowLens.sum := by omega
    rw [dite_eq_left hmu', dite_eq_left hmu]
    generalize_proofs hp1 hp2; revert hp1 hp2; rw [hs]; intro _ _; rfl
  · have hmu' : ¬ mu.card ≤ δ.card + α.rowLens.sum := by omega
    rw [dite_eq_right hmu', dite_eq_right hmu]

private theorem exists_coeff_stableCharDiffOp_prependRow (i : ℕ) (lam : YoungDiagram) :
    ∃ c : YoungDiagram → ℚ,
      (∀ mu, c mu ≠ 0 → mu.card ≤ lam.card + i ∧ lam.card ≤ mu.card + 2 * i) ∧
      ∀ (n : ℕ) (hn : 2 * lam.card + 3 * i ≤ n),
        stableCharDiffOp i
            (DirectSum.of _ n (stableSchur ℚ (prependRowPartition lam n
              (canPrependRow_of_two_mul_le (by omega))))) =
          ∑ mu ∈ diagramsOfCardLE (lam.card + i),
            if hmu : mu.card ≤ lam.card + i then
              c mu • DirectSum.of _ (n - i)
                (stableSchur ℚ (prependRowPartition mu (n - i)
                  (canPrependRow_of_two_mul_le (by omega))))
            else 0 := by
  classical
  refine Submodule.span_induction
    (p := fun T _ ↦ ∃ c : YoungDiagram → ℚ,
      (∀ mu, c mu ≠ 0 → mu.card ≤ lam.card + i ∧ lam.card ≤ mu.card + 2 * i) ∧
      ∀ (n : ℕ) (hn : 2 * lam.card + 3 * i ≤ n),
        T (DirectSum.of _ n (stableSchur ℚ (prependRowPartition lam n
            (canPrependRow_of_two_mul_le (by omega))))) =
          ∑ mu ∈ diagramsOfCardLE (lam.card + i),
            if hmu : mu.card ≤ lam.card + i then
              c mu • DirectSum.of _ (n - i)
                (stableSchur ℚ (prependRowPartition mu (n - i)
                  (canPrependRow_of_two_mul_le (by omega))))
            else 0)
    ?_ ?_ ?_ ?_ (stableCharDiffOp_mem_span_diffOpTerm i)
  · rintro _ ⟨α, β, hβ, hαβ, rfl⟩
    obtain ⟨cβ, hsuppβ, heqβ⟩ := exists_coeff_psumPartDerivOp_prependRow β lam
    choose dα hsuppd heqd using exists_coeff_psumPartMulOp_prependRow α
    let c : YoungDiagram → ℚ := fun mu ↦ ∑ δ ∈ diagramsOfCardLE lam.card, cβ δ * dα δ mu
    refine ⟨c, fun mu hmu ↦ ?_, fun n hn ↦ ?_⟩
    · dsimp only [c] at hmu
      obtain ⟨δ, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmu
      obtain ⟨hδ1, hδ2⟩ := hsuppβ δ (left_ne_zero_of_mul hterm)
      obtain ⟨hmu1, hmu2⟩ := hsuppd δ mu (right_ne_zero_of_mul hterm)
      exact ⟨by omega, by omega⟩
    · rw [diffOpTerm_def, mul_apply_eq_comp, heqβ n (by omega), map_sum]
      trans (∑ δ ∈ diagramsOfCardLE lam.card, ∑ mu ∈ diagramsOfCardLE (lam.card + i),
          if hmu : mu.card ≤ lam.card + i then
            (cβ δ * dα δ mu) • DirectSum.of _ (n - i)
              (stableSchur ℚ (prependRowPartition mu (n - i)
                (canPrependRow_of_two_mul_le (by omega))))
          else 0)
      · refine Finset.sum_congr rfl fun δ hδ_mem ↦ ?_
        have hδ : δ.card ≤ lam.card := mem_diagramsOfCardLE.mp hδ_mem
        rw [dite_eq_left hδ, map_smul, heqd δ (n - β.card) (by omega), Finset.smul_sum]
        have hsub_add : n - β.card + α.card = n - i := by omega
        rw [← Finset.sum_subset (s₁ := diagramsOfCardLE (δ.card + α.card))
          (s₂ := diagramsOfCardLE (lam.card + i))
          (fun mu hmu ↦ mem_diagramsOfCardLE.mpr (by have := mem_diagramsOfCardLE.mp hmu; omega))]
        · refine Finset.sum_congr rfl fun mu hmu_mem ↦ ?_
          have hmu_δ := mem_diagramsOfCardLE.mp hmu_mem
          rw [dite_eq_left hmu_δ, dite_eq_left (show mu.card ≤ lam.card + i by omega), smul_smul]
          congr 1; generalize_proofs hp1 hp2; revert hp1 hp2; rw [hsub_add]; intro _ _; rfl
        · intro mu hmu_mem hnot
          rw [dite_eq_left (mem_diagramsOfCardLE.mp hmu_mem)]
          have hd0 : dα δ mu = 0 := by
            by_contra hne; exact hnot (mem_diagramsOfCardLE.mpr (hsuppd δ mu hne).2)
          rw [hd0, mul_zero, zero_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun mu hmu_mem ↦ ?_
      dsimp only [c]
      simp only [dite_eq_left (mem_diagramsOfCardLE.mp hmu_mem), Finset.sum_smul]
  · exact ⟨fun _ ↦ 0, fun _ h0 ↦ absurd rfl h0, fun n _ ↦ by simp⟩
  · rintro T₁ T₂ _ _ ⟨c₁, hsupp₁, heq₁⟩ ⟨c₂, hsupp₂, heq₂⟩
    refine ⟨fun mu ↦ c₁ mu + c₂ mu, fun mu hmu ↦ ?_, fun n hn ↦ ?_⟩
    · dsimp only at hmu
      by_cases h1 : c₁ mu ≠ 0
      · exact hsupp₁ mu h1
      · rw [not_ne_iff.mp h1, zero_add] at hmu; exact hsupp₂ mu hmu
    · rw [LinearMap.add_apply, heq₁ n hn, heq₂ n hn, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun mu _ ↦ by split_ifs <;> simp [add_smul]
  · rintro a T _ ⟨c₁, hsupp₁, heq₁⟩
    refine ⟨fun mu ↦ a * c₁ mu, fun mu hmu ↦ hsupp₁ mu (right_ne_zero_of_mul hmu), fun n hn ↦ ?_⟩
    rw [LinearMap.smul_apply, heq₁ n hn, Finset.smul_sum]
    exact Finset.sum_congr rfl fun mu _ ↦ by split_ifs <;> simp [smul_smul]

private theorem mem_span_list_psumDerivOp_of_partition (w : List ℕ) (hw : ∀ r ∈ w, 0 < r)
    {m : ℕ} (p : m.Partition) :
    (w.pmap (fun r hr ↦ psumDerivOp (⟨r, hr⟩ : ℕ+)) hw).prod
        (DirectSum.of _ m (stableSchur ℚ p)) ∈
      Submodule.span ℚ
        {v : SymmetricFunction ℚ | ∃ (k : ℕ) (q : k.Partition),
          (dropTopRow (ofPartition q)).card ≤ (dropTopRow (ofPartition p)).card ∧
          (dropTopRow (ofPartition p)).card ≤ (dropTopRow (ofPartition q)).card + w.sum ∧
          v = DirectSum.of _ k (stableSchur ℚ q)} := by
  classical
  induction w generalizing m p with
  | nil =>
    simp only [List.pmap_nil, List.prod_nil, one_apply_eq_self, List.sum_nil, Nat.add_zero]
    exact Submodule.subset_span ⟨m, p, le_rfl, le_rfl, rfl⟩
  | cons r t ih =>
    have hr : 0 < r := hw r List.mem_cons_self
    simp only [List.pmap_cons, List.prod_cons, mul_apply_eq_comp, List.sum_cons]
    refine Submodule.span_induction (p := fun u _ ↦
      psumDerivOp (⟨r, hr⟩ : ℕ+) u ∈ Submodule.span ℚ
        {v : SymmetricFunction ℚ | ∃ (k : ℕ) (q : k.Partition),
          (dropTopRow (ofPartition q)).card ≤ (dropTopRow (ofPartition p)).card ∧
          (dropTopRow (ofPartition p)).card ≤ (dropTopRow (ofPartition q)).card + (r + t.sum) ∧
          v = DirectSum.of _ k (stableSchur ℚ q)}) ?_ ?_ ?_ ?_
      (ih (fun k hk ↦ hw k (List.mem_cons_of_mem r hk)) p)
    · rintro _ ⟨k, q, hq1, hq2, rfl⟩
      by_cases hrk : r ≤ k
      · rw [psumDerivOp_def (⟨r, hr⟩ : ℕ+), LinearMap.smul_apply,
          psumAdjOp_of_stableSchur (R := ℚ) (⟨r, hr⟩ : ℕ+) hrk q, Finset.smul_sum]
        refine Submodule.sum_mem _ fun τ hτ ↦
          Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
        have hrim : (ofPartition q).IsRimHook (ofPartition τ) := (Finset.mem_filter.mp hτ).2
        have h1 : (dropTopRow (ofPartition q)).card + (ofPartition q).rowLen 0 = k := by
          simpa only [card_ofPartition] using card_dropTopRow_add_rowLen_zero (ofPartition q)
        have h2 : (dropTopRow (ofPartition τ)).card + (ofPartition τ).rowLen 0 = k - r := by
          have hc := card_dropTopRow_add_rowLen_zero (ofPartition τ)
          rw [card_ofPartition τ] at hc
          simpa only [PNat.mk_coe] using hc
        have h3 : (ofPartition τ).rowLen 0 ≤ (ofPartition q).rowLen 0 :=
          (isRimHook_rowLen_zero_le_add (r := r) hrim
            (by rw [card_ofPartition q, card_ofPartition τ]; simp only [PNat.mk_coe]; omega)).1
        have hdrop_le : (dropTopRow (ofPartition τ)).card ≤ (dropTopRow (ofPartition q)).card :=
          Finset.card_le_card (YoungDiagram.le_iff_forall_rowLen_le.mpr fun i ↦ by
            simp only [rowLen_dropTopRow]
            exact YoungDiagram.le_iff_forall_rowLen_le.mp hrim.le (i + 1))
        have h2' : (dropTopRow (ofPartition τ)).card + (ofPartition τ).rowLen 0 + r = k := by omega
        have hbound : (dropTopRow (ofPartition p)).card ≤
            (dropTopRow (ofPartition τ)).card + (r + t.sum) := by
          have hstep1 : (dropTopRow (ofPartition q)).card + (ofPartition τ).rowLen 0 ≤
              (dropTopRow (ofPartition τ)).card + r + (ofPartition τ).rowLen 0 := by
            rw [Nat.add_right_comm, h2']
            exact (Nat.add_le_add_left h3 _).trans h1.le
          have hstep2 : (dropTopRow (ofPartition q)).card ≤ (dropTopRow (ofPartition τ)).card + r :=
            Nat.le_of_add_le_add_right hstep1
          exact le_trans hq2 (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right hstep2 _)
        exact Submodule.subset_span ⟨k - r, τ, le_trans hdrop_le hq1, hbound, rfl⟩
      · rw [psumDerivOp_def (⟨r, hr⟩ : ℕ+), LinearMap.smul_apply,
          ← symmAdjOp_of_stablePsum (⟨r, hr⟩ : ℕ+),
          symmAdjOp_of_eq_zero_of_lt (by simp only [PNat.mk_coe]; omega), smul_zero]
        exact Submodule.zero_mem _
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro u v _ _ ihu ihv; rw [map_add]; exact Submodule.add_mem _ ihu ihv
    · intro c u _ ihu; rw [map_smul]; exact Submodule.smul_mem _ c ihu

private theorem mem_span_list_psumMulOp_of_partition (w : List ℕ) (hw : ∀ a ∈ w, 0 < a)
    {m : ℕ} (q : m.Partition) :
    ((w.pmap (fun a ha ↦ (DirectSum.of _ a (stablePsum ℚ ha.ne') : SymmetricFunction ℚ))
        hw).prod) * DirectSum.of _ m (stableSchur ℚ q) ∈
      Submodule.span ℚ
        {v : SymmetricFunction ℚ | ∃ (k : ℕ) (τ : k.Partition),
          (dropTopRow (ofPartition q)).card ≤ (dropTopRow (ofPartition τ)).card ∧
          (dropTopRow (ofPartition τ)).card ≤ (dropTopRow (ofPartition q)).card + w.sum ∧
          v = DirectSum.of _ k (stableSchur ℚ τ)} := by
  classical
  induction w generalizing m q with
  | nil =>
    simp only [List.pmap_nil, List.prod_nil, one_mul, List.sum_nil, Nat.add_zero]
    exact Submodule.subset_span ⟨m, q, le_rfl, le_rfl, rfl⟩
  | cons a t ih =>
    have ha : 0 < a := hw a List.mem_cons_self
    simp only [List.pmap_cons, List.prod_cons, mul_assoc, List.sum_cons]
    refine Submodule.span_induction (p := fun u _ ↦
      (DirectSum.of _ a (stablePsum ℚ ha.ne') : SymmetricFunction ℚ) * u ∈ Submodule.span ℚ
        {v : SymmetricFunction ℚ | ∃ (k : ℕ) (τ : k.Partition),
          (dropTopRow (ofPartition q)).card ≤ (dropTopRow (ofPartition τ)).card ∧
          (dropTopRow (ofPartition τ)).card ≤ (dropTopRow (ofPartition q)).card + (a + t.sum) ∧
          v = DirectSum.of _ k (stableSchur ℚ τ)}) ?_ ?_ ?_ ?_
      (ih (fun k hk ↦ hw k (List.mem_cons_of_mem a hk)) q)
    · rintro _ ⟨k, τ, hτ1, hτ2, rfl⟩
      rw [stablePsum_mul_stableSchur (R := ℚ) ha τ]
      refine Submodule.sum_mem _ fun ρ hρ ↦ Submodule.smul_mem _ _ ?_
      have hrim : (ofPartition ρ).IsRimHook (ofPartition τ) := (Finset.mem_filter.mp hρ).2
      have hrow0 := isRimHook_rowLen_zero_le_add hrim (by rw [card_ofPartition, card_ofPartition])
      have hdrop_τ := card_dropTopRow_add_rowLen_zero (ofPartition τ)
      have hdrop_ρ := card_dropTopRow_add_rowLen_zero (ofPartition ρ)
      rw [card_ofPartition τ] at hdrop_τ; rw [card_ofPartition ρ] at hdrop_ρ
      exact Submodule.subset_span ⟨k + a, ρ, by omega, by omega, rfl⟩
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro u v _ _ ihu ihv; rw [mul_add]; exact Submodule.add_mem _ ihu ihv
    · intro c u _ ihu; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ihu

private theorem hallInner_stableCharDiffOp_prependRow_eq_zero_of_lt {n i : ℕ}
    {lam mu : YoungDiagram} (hlam : CanPrependRow lam n) (hmu : CanPrependRow mu (n - i))
    (hlt : 2 * i < Int.natAbs ((mu.card : ℤ) - (lam.card : ℤ))) :
    hallInner ℚ
      (stableCharDiffOp i (DirectSum.of _ n (stableSchur ℚ (prependRowPartition lam n hlam))))
      (DirectSum.of _ (n - i) (stableSchur ℚ (prependRowPartition mu (n - i) hmu))) = 0 := by
  classical
  let spanSet : Set (SymmetricFunction ℚ) := {v | ∃ (k : ℕ) (τ : k.Partition),
    lam.card ≤ (dropTopRow (ofPartition τ)).card + 2 * i ∧
    (dropTopRow (ofPartition τ)).card ≤ lam.card + 2 * i ∧ v = DirectSum.of _ k (stableSchur ℚ τ)}
  have hmem : stableCharDiffOp i
      (DirectSum.of _ n (stableSchur ℚ (prependRowPartition lam n hlam))) ∈
      Submodule.span ℚ spanSet := by
    refine Submodule.span_induction (p := fun T _ ↦
      T (DirectSum.of _ n (stableSchur ℚ (prependRowPartition lam n hlam))) ∈
        Submodule.span ℚ spanSet) ?_ ?_ ?_ ?_ (stableCharDiffOp_mem_span_diffOpTerm i)
    · rintro _ ⟨α, β, hβ, hαβ, rfl⟩
      rw [diffOpTerm_def, mul_apply_eq_comp, psumPartDerivOp_def]
      have h1 := mem_span_list_psumDerivOp_of_partition β.rowLens
        (fun r hr ↦ β.pos_of_mem_rowLens r hr) (prependRowPartition lam n hlam)
      rw [YoungDiagram.sum_rowLens_eq_card, ofPartition_prependRowPartition,
        dropTopRow_prependRow] at h1
      refine Submodule.span_induction (p := fun u _ ↦
        psumPartMulOp ℚ α u ∈ Submodule.span ℚ spanSet) ?_ ?_ ?_ ?_ h1
      · rintro _ ⟨k, q, hq1, hq2, rfl⟩
        rw [psumPartMulOp_apply, of_stablePsumPart_bases]; simp only [shapePartition_parts]
        have h2 := mem_span_list_psumMulOp_of_partition α.rowLens
          (fun a ha ↦ α.pos_of_mem_rowLens a ha) q
        rw [YoungDiagram.sum_rowLens_eq_card] at h2
        refine Submodule.span_mono ?_ h2
        rintro w ⟨m, τ, hτ1, hτ2, rfl⟩; exact ⟨m, τ, by omega, by omega, rfl⟩
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro u v _ _ ihu ihv; rw [map_add]; exact Submodule.add_mem _ ihu ihv
      · intro c u _ ihu; rw [map_smul]; exact Submodule.smul_mem _ c ihu
    · rw [LinearMap.zero_apply]; exact Submodule.zero_mem _
    · intro T₁ T₂ _ _ ih₁ ih₂; rw [LinearMap.add_apply]; exact Submodule.add_mem _ ih₁ ih₂
    · intro c T _ ih; rw [LinearMap.smul_apply]; exact Submodule.smul_mem _ c ih
  refine Submodule.span_induction (p := fun u _ ↦ hallInner ℚ u
    (DirectSum.of _ (n - i) (stableSchur ℚ (prependRowPartition mu (n - i) hmu))) = 0)
    ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨k, τ, hτ1, hτ2, rfl⟩
    obtain hkne | rfl := ne_or_eq k (n - i)
    · exact hallInner_of_ne hkne _ _
    · rw [hallInner_of_same, stableHallInner_stableSchur, ite_eq_right_iff]; intro heq
      have hdrop := congrArg (fun p : (n - i).Partition ↦ dropTopRow (ofPartition p)) heq
      rw [ofPartition_prependRowPartition, dropTopRow_prependRow] at hdrop
      rw [hdrop] at hτ1 hτ2; omega
  · rw [map_zero, LinearMap.zero_apply]
  · intro u v _ _ ihu ihv; rw [map_add, LinearMap.add_apply, ihu, ihv, add_zero]
  · intro c u _ ihu; rw [map_smul, LinearMap.smul_apply, ihu, smul_zero]

end DiffOpPrependRow

/-! ### 2. Proposition 5.1: Transition from $\tilde{s}_{\lambda[n]}$ to $s_{\mu[n - i]}$ -/

section Proposition51

/-- Transition coefficient $M_{\lambda, \mu}^{(i)}(n)$ expressing $\tilde{s}_{\lambda[n]}$ in
the row-prepended Schur basis $\{s_{\mu[n - i]}\}$ (`kron_comult.tex`, line 464). -/
noncomputable def stableToSchurRowCoeff (lam mu : YoungDiagram) (i : ℤ) (n : ℕ) : ℚ :=
  if hlam : CanPrependRow lam n then
    if _ : 0 ≤ i then
      if _ : i.toNat ≤ n then
        if hmu : CanPrependRow mu (n - i.toNat) then
          hallInner ℚ (stableCharSymm ℚ (prependRowPartition lam n hlam))
            (DirectSum.of _ (n - i.toNat)
              (stableSchur ℚ (prependRowPartition mu (n - i.toNat) hmu)))
        else 0
      else 0
    else 0
  else 0

/-- Definitional expansion of `stableToSchurRowCoeff`. -/
theorem stableToSchurRowCoeff_def (lam mu : YoungDiagram) (i : ℤ) (n : ℕ) :
    stableToSchurRowCoeff lam mu i n =
      if hlam : CanPrependRow lam n then
        if _ : 0 ≤ i then
          if _ : i.toNat ≤ n then
            if hmu : CanPrependRow mu (n - i.toNat) then
              hallInner ℚ (stableCharSymm ℚ (prependRowPartition lam n hlam))
                (DirectSum.of _ (n - i.toNat)
                  (stableSchur ℚ (prependRowPartition mu (n - i.toNat) hmu)))
            else 0
          else 0
        else 0
      else 0 := by rfl

/-- Limiting transition coefficient $M_{\lambda, \mu}^{(i)} = \lim_{n \to \infty}
M_{\lambda, \mu}^{(i)}(n)$, evaluated at the stabilization threshold $n = 2|\lambda| + 3i$
(`kron_comult.tex`, line 466). -/
noncomputable def stableToSchurRowLimit (lam mu : YoungDiagram) (i : ℤ) : ℚ :=
  if 0 ≤ i then stableToSchurRowCoeff lam mu i (2 * lam.card + 3 * i.toNat) else 0

/-- Definitional expansion of `stableToSchurRowLimit`. -/
theorem stableToSchurRowLimit_def (lam mu : YoungDiagram) (i : ℤ) :
    stableToSchurRowLimit lam mu i =
      if 0 ≤ i then stableToSchurRowCoeff lam mu i (2 * lam.card + 3 * i.toNat) else 0 := by rfl

/-- Vanishing of $M_{\lambda, \mu}^{(i)}(n)$ for $i < 0$ (Proposition 5.1). -/
@[simp] theorem stableToSchurRowCoeff_of_neg (lam mu : YoungDiagram) {i : ℤ} (hi : i < 0)
    (n : ℕ) : stableToSchurRowCoeff lam mu i n = 0 := by
  rw [stableToSchurRowCoeff_def]; split_ifs <;> first | rfl | omega

/-- Vanishing of the limiting coefficient $M_{\lambda, \mu}^{(i)}$ for $i < 0$
(Proposition 5.1). -/
@[simp] theorem stableToSchurRowLimit_of_neg (lam mu : YoungDiagram) {i : ℤ} (hi : i < 0) :
    stableToSchurRowLimit lam mu i = 0 := by
  rw [stableToSchurRowLimit_def, ite_eq_right (not_le.mpr hi)]

/-- Vanishing of $M_{\lambda, \mu}^{(i)}(n)$ when $\lambda[n]$ is undefined. -/
theorem stableToSchurRowCoeff_of_not_canPrependRow_left {lam : YoungDiagram} (mu : YoungDiagram)
    (i : ℤ) {n : ℕ} (hlam : ¬ CanPrependRow lam n) : stableToSchurRowCoeff lam mu i n = 0 := by
  rw [stableToSchurRowCoeff_def, dite_eq_right hlam]

/-- Vanishing of $M_{\lambda, \mu}^{(i)}(n)$ when $n < i$. -/
theorem stableToSchurRowCoeff_of_lt (lam mu : YoungDiagram) {i : ℤ} (hi : 0 ≤ i) {n : ℕ}
    (hin : n < i.toNat) : stableToSchurRowCoeff lam mu i n = 0 := by
  rw [stableToSchurRowCoeff_def]; split_ifs <;> first | rfl | omega

/-- Vanishing of $M_{\lambda, \mu}^{(i)}(n)$ when $\mu[n - i]$ is undefined. -/
theorem stableToSchurRowCoeff_of_not_canPrependRow_right (lam : YoungDiagram)
    {mu : YoungDiagram} {i : ℤ} (hi : 0 ≤ i) {n : ℕ} (hin : i.toNat ≤ n)
    (hmu : ¬ CanPrependRow mu (n - i.toNat)) : stableToSchurRowCoeff lam mu i n = 0 := by
  rw [stableToSchurRowCoeff_def]; split_ifs <;> rfl

/-- Evaluation of $M_{\lambda, \mu}^{(k)}(n)$ for $k \in \mathbb{N}$ when $\lambda[n]$ and
$\mu[n - k]$ are both defined. -/
theorem stableToSchurRowCoeff_of_nat {lam mu : YoungDiagram} {k n : ℕ}
    (hlam : CanPrependRow lam n) (hkn : k ≤ n) (hmu : CanPrependRow mu (n - k)) :
    stableToSchurRowCoeff lam mu (k : ℤ) n =
      hallInner ℚ (stableCharSymm ℚ (prependRowPartition lam n hlam))
        (DirectSum.of _ (n - k) (stableSchur ℚ (prependRowPartition mu (n - k) hmu))) := by
  rw [stableToSchurRowCoeff_def, dite_eq_left hlam, dite_eq_left (Int.natCast_nonneg k)]
  simp only [Int.toNat_natCast]; rw [dite_eq_left hkn, dite_eq_left hmu]

/-- Differential-operator inner-product formula for $M_{\lambda, \mu}^{(k)}(n)$:
$M_{\lambda, \mu}^{(k)}(n) = \langle D_k(s_{\lambda[n]}), s_{\mu[n - k]} \rangle$. -/
theorem stableToSchurRowCoeff_eq_hallInner_stableCharDiffOp {lam mu : YoungDiagram} {k n : ℕ}
    (hlam : CanPrependRow lam n) (hkn : k ≤ n) (hmu : CanPrependRow mu (n - k)) :
    stableToSchurRowCoeff lam mu (k : ℤ) n =
      hallInner ℚ
        (stableCharDiffOp k (DirectSum.of _ n (stableSchur ℚ (prependRowPartition lam n hlam))))
        (DirectSum.of _ (n - k) (stableSchur ℚ (prependRowPartition mu (n - k) hmu))) := by
  rw [stableToSchurRowCoeff_of_nat hlam hkn hmu, stableCharSymm_eq_sum_stableCharDiffOp,
    map_sum, LinearMap.sum_apply, Finset.sum_eq_single k]
  · intro j _ hjk
    rw [hallInner_of_right, stableCharDiffOp_apply_of_apply_ne j n _ (by omega), map_zero,
      LinearMap.zero_apply]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hnot

/-- **Basis expansion of $\tilde{s}_{\lambda[n]}$ in $\{s_{\mu[n - i]}\}$ (Proposition 5.1,
)**: for any $\lambda[n]$,
$\tilde{s}_{\lambda[n]} = \sum_{i = 0}^n \sum_{\mu} M_{\lambda, \mu}^{(i)}(n) s_{\mu[n - i]}$. -/
theorem stableCharSymm_prependRowPartition_eq_sum {lam : YoungDiagram} {n : ℕ}
    (hlam : CanPrependRow lam n) :
    stableCharSymm ℚ (prependRowPartition lam n hlam) =
      ∑ i ∈ Finset.range (n + 1), ∑ mu ∈ diagramsOfCardLE (n - i),
        if hmu : CanPrependRow mu (n - i) then
          stableToSchurRowCoeff lam mu (i : ℤ) n •
            DirectSum.of _ (n - i) (stableSchur ℚ (prependRowPartition mu (n - i) hmu))
        else 0 := by
  classical
  set F : SymmetricFunction ℚ := stableCharSymm ℚ (prependRowPartition lam n hlam)
  have hsub : F.support ⊆ Finset.range (n + 1) := fun m hm ↦ by
    rw [Finset.mem_range]; by_contra hle
    exact DFinsupp.mem_support_iff.mp hm (stableCharSymm_apply_eq_zero_of_lt _ (by omega))
  conv_lhs => rw [← DirectSum.sum_support_of F]
  rw [Finset.sum_subset hsub]
  · rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show n + 1 - 1 - i = n - i by omega]
    let S := (diagramsOfCardLE (n - i)).filter (fun mu ↦ CanPrependRow mu (n - i))
    have hbij : (∑ p : Nat.Partition (n - i),
        (stableSchurBasis ℚ (n - i)).repr (F (n - i)) p •
          DirectSum.of (fun k ↦ stableSymmetricSubmodule ℚ k) (n - i) (stableSchur ℚ p)) =
        ∑ mu ∈ S, if hmu : CanPrependRow mu (n - i) then
          stableToSchurRowCoeff lam mu (i : ℤ) n •
            DirectSum.of _ (n - i) (stableSchur ℚ (prependRowPartition mu (n - i) hmu))
        else 0 := by
      refine Finset.sum_nbij (fun p : Nat.Partition (n - i) ↦
          ((prependRowPartitionEquiv (n - i)).symm p).1)
        (fun p _ ↦ Finset.mem_filter.mpr
          ⟨mem_diagramsOfCardLE.mpr ((prependRowPartitionEquiv (n - i)).symm p).2.card_le,
            ((prependRowPartitionEquiv (n - i)).symm p).2⟩)
        (fun p₁ _ p₂ _ heq ↦ (prependRowPartitionEquiv (n - i)).symm.injective (Subtype.ext heq))
        (fun mu hmu_mem ↦ ⟨prependRowPartitionEquiv (n - i) ⟨mu, (Finset.mem_filter.mp hmu_mem).2⟩,
          Finset.mem_univ _, by dsimp only; rw [Equiv.symm_apply_apply]⟩)
        (fun p _ ↦ ?_)
      dsimp only
      set x := (prependRowPartitionEquiv (n - i)).symm p
      have hp : prependRowPartition x.1 (n - i) x.2 = p := by
        rw [← prependRowPartitionEquiv_apply]
        exact (prependRowPartitionEquiv (n - i)).apply_symm_apply p
      rw [dite_eq_left x.2, hp]; congr 1
      rw [stableToSchurRowCoeff_of_nat hlam hin x.2, hp, hallInner_of_right]
      conv_rhs => rw [← (stableSchurBasis ℚ (n - i)).sum_repr (F (n - i)),
        map_sum, LinearMap.sum_apply]
      rw [Finset.sum_eq_single p]
      · rw [map_smul, LinearMap.smul_apply, stableSchurBasis_apply,
          stableHallInner_stableSchur, ite_eq_left rfl, smul_eq_mul, mul_one]
      · intro q _ hne
        rw [map_smul, LinearMap.smul_apply, stableSchurBasis_apply,
          stableHallInner_stableSchur, ite_eq_right hne, smul_eq_mul, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hlhs : DirectSum.of (fun k ↦ stableSymmetricSubmodule ℚ k) (n - i) (F (n - i)) =
        ∑ p : Nat.Partition (n - i), (stableSchurBasis ℚ (n - i)).repr (F (n - i)) p •
          DirectSum.of (fun k ↦ stableSymmetricSubmodule ℚ k) (n - i) (stableSchur ℚ p) := by
      conv_lhs => rw [← (stableSchurBasis ℚ (n - i)).sum_repr (F (n - i)),
        ← DirectSum.lof_eq_of ℚ, map_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [map_smul, stableSchurBasis_apply, DirectSum.lof_eq_of]
    rw [hlhs, hbij, Finset.sum_filter]
    exact Finset.sum_congr rfl fun mu _ ↦ by split_ifs <;> rfl
  · intro m _ hm_not; rw [DFinsupp.notMem_support_iff.mp hm_not, map_zero]

/-- Degree-$0$ specialization $M_{\lambda, \mu}^{(0)}(n) = \delta_{\lambda, \mu}$ whenever
$\lambda[n]$ is defined. -/
theorem stableToSchurRowCoeff_zero_of_canPrependRow
    {lam : YoungDiagram} (mu : YoungDiagram) {n : ℕ} (hlam : CanPrependRow lam n) :
    stableToSchurRowCoeff lam mu 0 n = @ite ℚ (lam = mu) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases hmu : CanPrependRow mu n
  · have h0 := stableToSchurRowCoeff_of_nat (k := 0) hlam (Nat.zero_le n) hmu
    simp only [Nat.cast_zero, Nat.sub_zero] at h0
    rw [h0, hallInner_of_right, stableCharSymm_apply_self, ← hallInner_of_same,
      hallInner_of_stableSchur_prependRow_eq_of hlam hmu]
  · rw [stableToSchurRowCoeff_of_not_canPrependRow_right lam le_rfl (Nat.zero_le n) hmu,
      ite_eq_right]
    rintro rfl; exact hmu hlam

/-- Degree-$0$ specialization $M_{\lambda, \mu}^{(0)}(n) = \delta_{\lambda, \mu}$ for
$n \ge 2|\lambda|$ (Proposition 5.1). -/
theorem stableToSchurRowCoeff_zero
    {lam : YoungDiagram} (mu : YoungDiagram) {n : ℕ} (hn : 2 * lam.card ≤ n) :
    stableToSchurRowCoeff lam mu 0 n = @ite ℚ (lam = mu) (Classical.propDecidable _) 1 0 :=
  stableToSchurRowCoeff_zero_of_canPrependRow mu (canPrependRow_of_two_mul_le hn)

/-- Degree-$0$ specialization of the limiting coefficient:
$M_{\lambda, \mu}^{(0)} = \delta_{\lambda, \mu}$ (Proposition 5.1). -/
@[simp] theorem stableToSchurRowLimit_zero (lam mu : YoungDiagram) :
    stableToSchurRowLimit lam mu 0 = @ite ℚ (lam = mu) (Classical.propDecidable _) 1 0 := by
  rw [stableToSchurRowLimit_def, ite_eq_left le_rfl, Int.toNat_zero, mul_zero, add_zero]
  exact stableToSchurRowCoeff_zero mu le_rfl

/-- Off-diagonal support bound for $M_{\lambda, \mu}^{(i)}(n)$ (Proposition 5.1): for $i \ge 0$,
$M_{\lambda, \mu}^{(i)}(n) = 0$ unless $\lvert |\mu| - |\lambda| \rvert \le 2i$. -/
theorem stableToSchurRowCoeff_eq_zero_of_lt {lam mu : YoungDiagram} {i : ℤ} (hi : 0 ≤ i)
    (n : ℕ) (hlt : 2 * i.toNat < Int.natAbs ((mu.card : ℤ) - (lam.card : ℤ))) :
    stableToSchurRowCoeff lam mu i n = 0 := by
  rw [← Int.toNat_of_nonneg hi]
  by_cases hlam : CanPrependRow lam n
  · by_cases hin : i.toNat ≤ n
    · by_cases hmu : CanPrependRow mu (n - i.toNat)
      · rw [stableToSchurRowCoeff_eq_hallInner_stableCharDiffOp hlam hin hmu]
        exact hallInner_stableCharDiffOp_prependRow_eq_zero_of_lt hlam hmu hlt
      · exact stableToSchurRowCoeff_of_not_canPrependRow_right lam (Int.natCast_nonneg _) hin hmu
    · exact stableToSchurRowCoeff_of_lt lam mu (Int.natCast_nonneg _) (by omega)
  · exact stableToSchurRowCoeff_of_not_canPrependRow_left mu (i.toNat : ℤ) hlam

/-- Off-diagonal support bound for the limiting coefficient $M_{\lambda, \mu}^{(i)}$
(Proposition 5.1): $M_{\lambda, \mu}^{(i)} = 0$ unless $\lvert |\mu| - |\lambda| \rvert \le 2i$. -/
theorem stableToSchurRowLimit_eq_zero_of_lt {lam mu : YoungDiagram} {i : ℤ}
    (hlt : 2 * i.toNat < Int.natAbs ((mu.card : ℤ) - (lam.card : ℤ))) :
    stableToSchurRowLimit lam mu i = 0 := by
  by_cases hi : 0 ≤ i
  · rw [stableToSchurRowLimit_def, ite_eq_left hi]
    exact stableToSchurRowCoeff_eq_zero_of_lt hi _ hlt
  · exact stableToSchurRowLimit_of_neg lam mu (not_le.mp hi)

/-- **Stabilization of $M_{\lambda, \mu}^{(i)}(n)$ (Proposition 5.1,
)**: for $i \ge 0$ and $n \ge 2|\lambda| + 3i$,
$M_{\lambda, \mu}^{(i)}(n) = M_{\lambda, \mu}^{(i)}$. -/
theorem stableToSchurRowCoeff_eq_limit_of_le {lam mu : YoungDiagram} {i : ℤ} (hi : 0 ≤ i)
    {n : ℕ} (hn : 2 * lam.card + 3 * i.toNat ≤ n) :
    stableToSchurRowCoeff lam mu i n = stableToSchurRowLimit lam mu i := by
  classical
  rw [stableToSchurRowLimit_def, ite_eq_left hi, ← Int.toNat_of_nonneg hi]
  set k := i.toNat
  obtain ⟨c, _, heq⟩ := exists_coeff_stableCharDiffOp_prependRow k lam
  have hval : ∀ (m : ℕ), 2 * lam.card + 3 * k ≤ m →
      stableToSchurRowCoeff lam mu (k : ℤ) m = if mu.card ≤ lam.card + k then c mu else 0 := by
    intro m hm
    have hlam : CanPrependRow lam m := canPrependRow_of_two_mul_le (by omega)
    by_cases hmu_le : mu.card ≤ lam.card + k
    · have hmu : CanPrependRow mu (m - k) := canPrependRow_of_two_mul_le (by omega)
      rw [ite_eq_left hmu_le,
        stableToSchurRowCoeff_eq_hallInner_stableCharDiffOp hlam (by omega) hmu,
        heq m hm, map_sum, LinearMap.sum_apply, Finset.sum_eq_single mu]
      · rw [dite_eq_left hmu_le, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hallInner_of_stableSchur_prependRow_eq_of _ hmu, ite_eq_left rfl, mul_one]
      · intro δ hδ_mem hne
        rw [dite_eq_left (mem_diagramsOfCardLE.mp hδ_mem), map_smul, LinearMap.smul_apply,
          smul_eq_mul, hallInner_of_stableSchur_prependRow_eq_of _ hmu, ite_eq_right hne, mul_zero]
      · intro hnot; exact absurd (mem_diagramsOfCardLE.mpr hmu_le) hnot
    · rw [ite_eq_right hmu_le]
      by_cases hmu : CanPrependRow mu (m - k)
      · rw [stableToSchurRowCoeff_eq_hallInner_stableCharDiffOp hlam (by omega) hmu,
          heq m hm, map_sum, LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun δ hδ_mem ↦ ?_
        have hδ : δ.card ≤ lam.card + k := mem_diagramsOfCardLE.mp hδ_mem
        rw [dite_eq_left hδ, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hallInner_of_stableSchur_prependRow_eq_of _ hmu,
          ite_eq_right (fun h ↦ hmu_le (by subst h; exact hδ)), mul_zero]
      · exact stableToSchurRowCoeff_of_not_canPrependRow_right lam (Int.natCast_nonneg k)
          (by omega) hmu
  simp only [Int.toNat_natCast]
  rw [hval n hn, hval (2 * lam.card + 3 * k) le_rfl]

/-- Integral transition coefficient $M_{\lambda, \mu}^{(i)}(n) \in \mathbb{Z}$ expressing
$\tilde{s}_{\lambda[n]}$ in the row-prepended Schur basis $\{s_{\mu[n - i]}\}$ over
$\mathbb{Z}$ (`kron_comult.tex`, line 464). -/
noncomputable def stableToSchurRowCoeffInt (lam mu : YoungDiagram) (i : ℤ) (n : ℕ) : ℤ :=
  if hlam : CanPrependRow lam n then
    if _ : 0 ≤ i then
      if _ : i.toNat ≤ n then
        if hmu : CanPrependRow mu (n - i.toNat) then
          hallInner ℤ (stableCharSymm ℤ (prependRowPartition lam n hlam))
            (DirectSum.of _ (n - i.toNat)
              (stableSchur ℤ (prependRowPartition mu (n - i.toNat) hmu)))
        else 0
      else 0
    else 0
  else 0

/-- Casting `stableToSchurRowCoeffInt` to `ℚ` recovers `stableToSchurRowCoeff`. -/
@[simp] theorem intCast_stableToSchurRowCoeffInt (lam mu : YoungDiagram) (i : ℤ) (n : ℕ) :
    (stableToSchurRowCoeffInt lam mu i n : ℚ) = stableToSchurRowCoeff lam mu i n := by
  rw [stableToSchurRowCoeffInt, stableToSchurRowCoeff_def]
  split_ifs with hlam hi hin hmu
  · change Int.castRingHom ℚ (hallInner ℤ _ _) = _
    rw [← hallInner_symBaseChange (Int.castRingHom ℚ), symBaseChange_stableCharSymm,
      symBaseChange_of_stableSchur]
  all_goals simp

/-- Integral limiting transition coefficient $M_{\lambda, \mu}^{(i)} \in \mathbb{Z}$
(`kron_comult.tex`, line 466). -/
noncomputable def stableToSchurRowLimitInt (lam mu : YoungDiagram) (i : ℤ) : ℤ :=
  if 0 ≤ i then stableToSchurRowCoeffInt lam mu i (2 * lam.card + 3 * i.toNat) else 0

/-- Casting `stableToSchurRowLimitInt` to `ℚ` recovers `stableToSchurRowLimit`. -/
@[simp] theorem intCast_stableToSchurRowLimitInt (lam mu : YoungDiagram) (i : ℤ) :
    (stableToSchurRowLimitInt lam mu i : ℚ) = stableToSchurRowLimit lam mu i := by
  rw [stableToSchurRowLimitInt, stableToSchurRowLimit_def]
  split_ifs with hi
  · exact intCast_stableToSchurRowCoeffInt _ _ _ _
  · simp

/-- Degree-$0$ specialization of `stableToSchurRowLimitInt`:
$M_{\lambda, \mu}^{(0)} = \delta_{\lambda, \mu}$ in $\mathbb{Z}$. -/
@[simp] theorem stableToSchurRowLimitInt_zero (lam mu : YoungDiagram) :
    stableToSchurRowLimitInt lam mu 0 = @ite ℤ (lam = mu) (Classical.propDecidable _) 1 0 := by
  refine Int.cast_injective (α := ℚ) ?_
  rw [intCast_stableToSchurRowLimitInt, stableToSchurRowLimit_zero]
  split_ifs <;> simp

/-- Stabilization of `stableToSchurRowCoeffInt` for $i \ge 0$ and
$n \ge 2|\lambda| + 3i$. -/
theorem stableToSchurRowCoeffInt_eq_limit_of_le {lam mu : YoungDiagram} {i : ℤ} (hi : 0 ≤ i)
    {n : ℕ} (hn : 2 * lam.card + 3 * i.toNat ≤ n) :
    stableToSchurRowCoeffInt lam mu i n = stableToSchurRowLimitInt lam mu i :=
  Int.cast_injective (α := ℚ) (by
    rw [intCast_stableToSchurRowCoeffInt, intCast_stableToSchurRowLimitInt]
    exact stableToSchurRowCoeff_eq_limit_of_le hi hn)

/-- Off-diagonal support bound for `stableToSchurRowLimitInt`. -/
theorem stableToSchurRowLimitInt_eq_zero_of_lt {lam mu : YoungDiagram} {i : ℤ}
    (hlt : 2 * i.toNat < Int.natAbs ((mu.card : ℤ) - (lam.card : ℤ))) :
    stableToSchurRowLimitInt lam mu i = 0 :=
  Int.cast_injective (α := ℚ) (by
    rw [intCast_stableToSchurRowLimitInt, Int.cast_zero]
    exact stableToSchurRowLimit_eq_zero_of_lt hlt)

end Proposition51


end Papers.arxiv_2112_01456
